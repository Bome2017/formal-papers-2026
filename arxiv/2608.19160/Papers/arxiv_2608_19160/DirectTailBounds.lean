module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, Patrick Solé, "Second-Level
   Concavity of the Riemann Ξ Kernel", arXiv:2608.19160, https://arxiv.org/abs/2608.19160.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2608_19160.DirectTailPoly

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2608_19160.IntervalCert

/-!
# Section 4.2 (Part 2): Certified $L$-Derivative Tail Envelopes (Shared with Proof II)

This module proves certified $L$-derivative bounds for the relative theta tail `tailEpsL` and its
logarithm `tailLogL` at $y = \pi e^L \ge 5.68$, $y \ge 8$, $y \ge 20$, and $L \ge 4$:

- Split bound separating the $m = 2$ leading tail term from a geometric majorant over $m \ge 3$.
- Certified envelopes `tailEpsL_deriv_bounds_568`, `tailEpsL_deriv_bounds_8`,
  `tailEpsL_deriv_bounds_20`, and `tailEpsL_deriv_bounds_large`.
- Exact Faà di Bruno identities up to order 5 for $\ell(L) = \log(1 + \varepsilon(L))$, yielding
  `tailLogL_abs_bounds_of_eps`, `tailLogL_deriv_bounds_568`, and `tailLogL_deriv_bounds_20`.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_19160

open Filter Set Topology

private lemma contDiffOn_iteratedDeriv_of_isOpen {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ContDiffOn ℝ ⊤ f s) (hs : IsOpen s) (k : ℕ) :
    ContDiffOn ℝ ⊤ (iteratedDeriv k f) s := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    have hEq : iteratedDeriv (k + 1) f = deriv (iteratedDeriv k f) := by
      ext x; simp [iteratedDeriv_succ]
    rw [hEq]
    exact ih.deriv_of_isOpen (m := ⊤) hs (by simp)

private lemma isOpen_epsDomain : IsOpen {L : ℝ | 3 / 2 < Real.pi * Real.exp L} :=
  isOpen_lt continuous_const (continuous_const.mul Real.continuous_exp)

/-- For $a \ge 0$ with $n \le 3 a$, the function $x \mapsto x^n e^{-3 x}$ is antitone on
$[a, \infty)$. -/
theorem antitoneOn_pow_mul_exp_neg_three (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha : (n : ℝ) ≤ 3 * a) :
    AntitoneOn (fun x : ℝ ↦ x ^ n * Real.exp (-3 * x)) (Set.Ici a) := by
  have hcd : ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ n * Real.exp (-3 * x)) :=
    (contDiff_id.pow n).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  refine antitoneOn_of_deriv_nonpos (convex_Ici a) hcd.continuous.continuousOn
    (hcd.differentiable (by simp)).differentiableOn fun x hx ↦ ?_
  have hxa : a ≤ x := interior_subset hx
  have hx0 : 0 ≤ x := le_trans ha0 hxa
  have h1 : HasDerivAt (fun z : ℝ ↦ z ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
    simpa using hasDerivAt_pow n x
  have h2 : HasDerivAt (fun z : ℝ ↦ Real.exp (-3 * z)) (Real.exp (-3 * x) * (-3)) x :=
    (((hasDerivAt_id' x).const_mul (-3 : ℝ)).exp).congr_deriv (by ring)
  rw [(h1.fun_mul h2).deriv]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul, zero_add]
    have hexp : 0 ≤ Real.exp (-3 * x) := (Real.exp_pos _).le
    linarith
  | succ m =>
    have hpow : x ^ (m + 1) = x ^ m * x := pow_succ x m
    have hxp : 0 ≤ x ^ m * Real.exp (-3 * x) := by positivity
    have hle : ((m + 1 : ℕ) : ℝ) ≤ 3 * x := by linarith
    have heq : ((m + 1 : ℕ) : ℝ) * x ^ (m + 1 - 1) * Real.exp (-3 * x) +
        x ^ (m + 1) * (Real.exp (-3 * x) * -3) =
        (((m + 1 : ℕ) : ℝ) - 3 * x) * (x ^ m * Real.exp (-3 * x)) := by
      simp only [Nat.add_sub_cancel]; rw [hpow]; ring
    rw [heq]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hxp

/-! ### 1. Split Tail Bound and Certified Envelopes for `tailEpsL` -/

private lemma abs_iteratedDeriv_tailEpsL_split {k : ℕ} (hk : k ≤ 5) {L : ℝ}
    (hy : 11 / 2 < Real.pi * Real.exp L) :
    |iteratedDeriv k tailEpsL L| ≤
      4 * Real.exp (-3 * (Real.pi * Real.exp L)) / (2 * (Real.pi * Real.exp L) - 3) ^ (k + 1) *
        tailNumPoly k 4 (Real.pi * Real.exp L) +
      64 * (8 : ℝ) ^ k * ((k + 2).factorial : ℝ) / (Real.pi * Real.exp L) ^ 2 *
        Real.exp (-11 * (Real.pi * Real.exp L) / 2) := by
  set y : ℝ := Real.pi * Real.exp L
  have hpos := alternating_sign_iteratedDeriv_tailEpsL (k := k) (by omega) hy
  have habs_eq : |iteratedDeriv k tailEpsL L| = (-1 : ℝ) ^ k * iteratedDeriv k tailEpsL L := by
    have h1 : |(-1 : ℝ) ^ k * iteratedDeriv k tailEpsL L| = |iteratedDeriv k tailEpsL L| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← h1, abs_of_pos hpos]
  rw [habs_eq, iteratedDeriv_tailEpsL (by omega) hy, ← tsum_mul_left]
  have hs : Summable fun m : ℕ ↦ (-1 : ℝ) ^ k * iteratedDeriv k (tailRatioL m) L :=
    (summable_iteratedDeriv_tailRatioL (by omega) hy.le).mul_left _
  rw [hs.tsum_eq_zero_add]
  have hm0 : (-1 : ℝ) ^ k * iteratedDeriv k (tailRatioL 0) L =
      4 * Real.exp (-3 * y) / (2 * y - 3) ^ (k + 1) * tailNumPoly k 4 y := by
    rw [iteratedDeriv_tailRatioL k 0 (by linarith)]
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    set T0 : ℝ := 4 * Real.exp (-3 * y) / (2 * y - 3) ^ (k + 1) * tailNumPoly k 4 y
    have h4 : (((0 + 2 : ℕ) : ℝ) ^ 2) = 4 := by norm_num
    have h3 : -(4 - 1 : ℝ) * y = -3 * y := by ring
    rw [h4, h3]
    calc (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * 4 * Real.exp (-3 * y) / (2 * y - 3) ^ (k + 1) *
            tailNumPoly k 4 y)
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * T0 := by dsimp [T0]; ring
      _ = T0 := by rw [hsq, one_mul]
  rw [hm0]; gcongr
  have hs_rest : Summable fun n : ℕ ↦ (-1 : ℝ) ^ k * iteratedDeriv k (tailRatioL (n + 1)) L :=
    hs.comp_injective Nat.succ_injective
  have hr_lt : Real.exp (-3 * y) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hs_geom : Summable fun n : ℕ ↦
      (32 * (8 : ℝ) ^ k * ((k + 2).factorial : ℝ) / y ^ 2 * Real.exp (-11 * y / 2)) *
        (Real.exp (-3 * y)) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt).mul_left _
  have hle_sum : ∑' n : ℕ, (-1 : ℝ) ^ k * iteratedDeriv k (tailRatioL (n + 1)) L ≤
      ∑' n : ℕ, (32 * (8 : ℝ) ^ k * ((k + 2).factorial : ℝ) / y ^ 2 * Real.exp (-11 * y / 2)) *
        (Real.exp (-3 * y)) ^ n := by
    refine hs_rest.tsum_le_tsum (fun n ↦ ?_) hs_geom
    have hnorm := abs_iteratedDeriv_tailRatioL_le (k := k) (by omega) (n + 1) hy.le
    rw [Real.norm_eq_abs] at hnorm
    have hsign_le : (-1 : ℝ) ^ k * iteratedDeriv k (tailRatioL (n + 1)) L ≤
        |iteratedDeriv k (tailRatioL (n + 1)) L| := by
      have h1 : |(-1 : ℝ) ^ k * iteratedDeriv k (tailRatioL (n + 1)) L| =
          |iteratedDeriv k (tailRatioL (n + 1)) L| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact h1 ▸ le_abs_self _
    refine le_trans hsign_le (le_trans hnorm ?_)
    set M : ℝ := (((n + 1) + 2 : ℕ) : ℝ) ^ 2
    have hM9 : 9 ≤ M := by
      have hn : (3 : ℝ) ≤ (((n + 1) + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ n + 1 + 2)
      dsimp [M]; nlinarith
    have hM4_pos : 0 < M - 4 := by linarith
    have hM_le : M ≤ 2 * (M - 4) := by linarith
    have hMp1_le : M + 1 ≤ 4 * (M - 4) := by linarith
    have hM4_n : 5 + 6 * (n : ℝ) ≤ M - 4 := by
      have hn : (((n + 1) + 2 : ℕ) : ℝ) = (n : ℝ) + 3 := by push_cast; ring
      dsimp [M]; rw [hn]; nlinarith
    have hpow_abs : ((M - 4) * (y / 2)) ^ (k + 2) ≤
        ((k + 2).factorial : ℝ) * Real.exp ((M - 4) * (y / 2)) := by
      have h1 := Real.pow_div_factorial_le_exp ((M - 4) * (y / 2)) (by positivity) (k + 2)
      have hf : (0 : ℝ) < (k + 2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [div_le_iff₀ hf] at h1; linarith
    have hpow_le : (M - 4) ^ (k + 2) * Real.exp (-(M - 4) * (y / 2)) ≤
        ((k + 2).factorial : ℝ) * (2 / y) ^ (k + 2) := by
      rw [mul_pow] at hpow_abs
      have hy2 : (0 : ℝ) < (y / 2) ^ (k + 2) := by positivity
      have h1 : (M - 4) ^ (k + 2) ≤
          ((k + 2).factorial : ℝ) * (2 / y) ^ (k + 2) * Real.exp ((M - 4) * (y / 2)) := by
        rw [show (2 / y) ^ (k + 2) = ((y / 2) ^ (k + 2))⁻¹ by rw [← inv_pow, inv_div]]
        have h2 := (le_div_iff₀ hy2).mpr (by linarith :
          (M - 4) ^ (k + 2) * (y / 2) ^ (k + 2) ≤
            ((k + 2).factorial : ℝ) * Real.exp ((M - 4) * (y / 2)))
        rwa [div_eq_mul_inv, mul_right_comm] at h2
      rw [show -(M - 4) * (y / 2) = -((M - 4) * (y / 2)) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr h1
    have hexp_n : Real.exp (-3 * y) * Real.exp (-(M - 4) * (y / 2)) ≤
        Real.exp (-11 * y / 2) * (Real.exp (-3 * y)) ^ n := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hexp_s : Real.exp (-(M - 1) * y) =
        Real.exp (-3 * y) * Real.exp (-(M - 4) * (y / 2)) * Real.exp (-(M - 4) * (y / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc 2 * M ^ 2 * ((M + 1) * y) ^ k * Real.exp (-(M - 1) * y)
        ≤ 2 * (2 * (M - 4)) ^ 2 * (4 * (M - 4) * y) ^ k * Real.exp (-(M - 1) * y) := by gcongr
      _ = 8 * (4 : ℝ) ^ k * y ^ k * ((M - 4) ^ (k + 2) * Real.exp (-(M - 4) * (y / 2))) *
            (Real.exp (-3 * y) * Real.exp (-(M - 4) * (y / 2))) := by
          rw [hexp_s, mul_pow, mul_pow, mul_pow, pow_add]; ring
      _ ≤ 8 * (4 : ℝ) ^ k * y ^ k * (((k + 2).factorial : ℝ) * (2 / y) ^ (k + 2)) *
            (Real.exp (-11 * y / 2) * (Real.exp (-3 * y)) ^ n) := by gcongr
      _ = (32 * (8 : ℝ) ^ k * ((k + 2).factorial : ℝ) / y ^ 2 * Real.exp (-11 * y / 2)) *
            (Real.exp (-3 * y)) ^ n := by
          have hy0 : y ≠ 0 := by linarith
          have hyk : y ^ k ≠ 0 := pow_ne_zero k hy0
          rw [div_pow, pow_add, pow_add, show (8 : ℝ) ^ k = 4 ^ k * 2 ^ k by
            rw [← mul_pow]; norm_num]
          field_simp [hy0, hyk]
          ring
  refine le_trans hle_sum ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt]
  have hhalf : Real.exp (-3 * y) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp (3 * y) := by linarith [Real.add_one_le_exp (3 * y)]
    rw [show -3 * y = -(3 * y) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hinv : (1 - Real.exp (-3 * y))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hC : 0 ≤ 32 * (8 : ℝ) ^ k * ((k + 2).factorial : ℝ) / y ^ 2 * Real.exp (-11 * y / 2) := by
    positivity
  calc _ ≤ (32 * (8 : ℝ) ^ k * ((k + 2).factorial : ℝ) / y ^ 2 * Real.exp (-11 * y / 2)) * 2 :=
        mul_le_mul_of_nonneg_left hinv hC
    _ = _ := by ring

private lemma exp_neg_le_of_pow_le {x b : ℝ} (hb : 0 < b) (n : ℕ) (hn : (n : ℝ) ≤ x)
    (hpow : b⁻¹ ≤ (2718 / 1000 : ℝ) ^ n) : Real.exp (-x) ≤ b := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : (2718 / 1000 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
    simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) he n
  have h2 : b⁻¹ ≤ Real.exp x := le_trans hpow (le_trans h1 (Real.exp_le_exp.mpr hn))
  rw [Real.exp_neg]
  exact (inv_le_comm₀ (Real.exp_pos _) hb).mpr h2

private lemma exp_neg_mul_568_le :
    Real.exp (-3 * (568 / 100 : ℝ)) ≤ 399 / 10 ^ 10 ∧
      Real.exp (-11 * (568 / 100 : ℝ) / 2) ≤ 4 / 10 ^ 14 := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  constructor
  · have h17 : (2718 / 1000 : ℝ) ^ 17 * (104 / 100 : ℝ) ≤ Real.exp (3 * (568 / 100 : ℝ)) := by
      have h1 : (2718 / 1000 : ℝ) ^ 17 ≤ Real.exp 17 := by
        simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) he 17
      have h2 : (104 / 100 : ℝ) ≤ Real.exp (4 / 100) := by
        linarith [Real.add_one_le_exp (4 / 100 : ℝ)]
      have h3 : Real.exp 17 * Real.exp (4 / 100) = Real.exp (3 * (568 / 100 : ℝ)) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [← h3]; exact mul_le_mul h1 h2 (by norm_num) (Real.exp_pos _).le
    rw [show -3 * (568 / 100 : ℝ) = -(3 * (568 / 100 : ℝ)) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (le_trans (by norm_num) h17)
  · rw [show -11 * (568 / 100 : ℝ) / 2 = -(11 * (568 / 100 : ℝ) / 2) by ring]
    exact exp_neg_le_of_pow_le (by norm_num) 31 (by norm_num) (by norm_num)

private lemma exp_neg_mul_8_le :
    Real.exp (-3 * (8 : ℝ)) ≤ 38 / 10 ^ 12 ∧
      Real.exp (-11 * (8 : ℝ) / 2) ≤ 1 / 10 ^ 19 := by
  constructor
  · rw [show -3 * (8 : ℝ) = -(24 : ℝ) by ring]
    exact exp_neg_le_of_pow_le (by norm_num) 24 (by norm_num) (by norm_num)
  · rw [show -11 * (8 : ℝ) / 2 = -(44 : ℝ) by ring]
    exact exp_neg_le_of_pow_le (by norm_num) 44 (by norm_num) (by norm_num)

private lemma abs_iteratedDeriv_tailEpsL_le_of_anchor {k : ℕ} (hk : k ≤ 5) {y0 NHi e3Hi e55Hi : ℝ}
    (hy0 : 11 / 2 < y0) (hN : tailNumPoly k 4 y0 ≤ NHi)
    (he3 : Real.exp (-3 * y0) ≤ e3Hi) (he55 : Real.exp (-11 * y0 / 2) ≤ e55Hi)
    {L : ℝ} (hy : y0 ≤ Real.pi * Real.exp L) :
    |iteratedDeriv k tailEpsL L| ≤
      4 * e3Hi / (2 * y0 - 3) ^ (k + 1) * NHi +
        64 * (8 : ℝ) ^ k * ((k + 2).factorial : ℝ) / y0 ^ 2 * e55Hi := by
  set L0 : ℝ := Real.log (y0 / Real.pi)
  have hy_L0 : Real.pi * Real.exp L0 = y0 := by
    rw [Real.exp_log (by positivity), mul_div_cancel₀ _ Real.pi_pos.ne']
  have hL0_le : L0 ≤ L := by
    rw [← Real.exp_le_exp]
    exact le_of_mul_le_mul_left (by rw [hy_L0]; exact hy) Real.pi_pos
  have hanti := antitoneOn_abs_iteratedDeriv_tailEpsL hk
    (by change 11 / 2 < _; rw [hy_L0]; exact hy0) (by change 11 / 2 < _; linarith) hL0_le
  refine le_trans hanti ?_
  have hsplit := abs_iteratedDeriv_tailEpsL_split hk (L := L0) (by rw [hy_L0]; exact hy0)
  rw [hy_L0] at hsplit
  have hN_nn : 0 ≤ tailNumPoly k 4 y0 := (tailNumPoly_pos (by omega) le_rfl hy0.le).le
  have he3_nn : 0 ≤ e3Hi := le_trans (Real.exp_pos _).le he3
  have hd0 : 0 < 2 * y0 - 3 := by linarith
  refine le_trans hsplit ?_
  gcongr

/-- Certified $L$-derivative envelopes for `tailEpsL` at $y = \pi e^L \ge 5.68$. -/
theorem tailEpsL_deriv_bounds_568 {L : ℝ} (hy : 568 / 100 ≤ Real.pi * Real.exp L) :
    0 < tailEpsL L ∧ tailEpsL L < 1 / 10 ^ 6 ∧
      |iteratedDeriv 1 tailEpsL L| < 15 / 10 ^ 6 ∧
      |iteratedDeriv 2 tailEpsL L| < 25 / 10 ^ 5 ∧
      |iteratedDeriv 3 tailEpsL L| < 4 / 10 ^ 3 ∧
      |iteratedDeriv 4 tailEpsL L| < 55 / 10 ^ 3 ∧
      |iteratedDeriv 5 tailEpsL L| < 7 / 10 := by
  have he := exp_neg_mul_568_le
  have hN := tailNumPoly_four_568_lt
  have hpos : 0 < tailEpsL L := tailEpsL_pos_of_gt (by linarith)
  have h0 : tailEpsL L < 1 / 10 ^ 6 := by
    have h := abs_iteratedDeriv_tailEpsL_le_of_anchor (k := 0) (by omega) (by norm_num)
      hN.1.le he.1 he.2 hy
    rw [iteratedDeriv_zero, abs_of_pos hpos] at h
    exact lt_of_le_of_lt h (by norm_num [Nat.factorial])
  refine ⟨hpos, h0, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt
      (abs_iteratedDeriv_tailEpsL_le_of_anchor (k := 1) (by omega) (by norm_num)
        hN.2.1.le he.1 he.2 hy) (by norm_num [Nat.factorial])
  · exact lt_of_le_of_lt
      (abs_iteratedDeriv_tailEpsL_le_of_anchor (k := 2) (by omega) (by norm_num)
        hN.2.2.1.le he.1 he.2 hy) (by norm_num [Nat.factorial])
  · exact lt_of_le_of_lt
      (abs_iteratedDeriv_tailEpsL_le_of_anchor (k := 3) (by omega) (by norm_num)
        hN.2.2.2.1.le he.1 he.2 hy) (by norm_num [Nat.factorial])
  · exact lt_of_le_of_lt
      (abs_iteratedDeriv_tailEpsL_le_of_anchor (k := 4) (by omega) (by norm_num)
        hN.2.2.2.2.1.le he.1 he.2 hy) (by norm_num [Nat.factorial])
  · exact lt_of_le_of_lt
      (abs_iteratedDeriv_tailEpsL_le_of_anchor (k := 5) (by omega) (by norm_num)
        hN.2.2.2.2.2.le he.1 he.2 hy) (by norm_num [Nat.factorial])

/-- Certified $L$-derivative envelopes for `tailEpsL` at $y = \pi e^L \ge 8$. -/
theorem tailEpsL_deriv_bounds_8 {L : ℝ} (hy : 8 ≤ Real.pi * Real.exp L) :
    0 < tailEpsL L ∧ tailEpsL L < 1 / 10 ^ 9 ∧
      |iteratedDeriv 1 tailEpsL L| < 1 / 10 ^ 7 ∧
      |iteratedDeriv 2 tailEpsL L| < 1 / 10 ^ 6 ∧
      |iteratedDeriv 3 tailEpsL L| < 1 / 10 ^ 5 ∧
      |iteratedDeriv 4 tailEpsL L| < 3 / 10 ^ 4 := by
  have he := exp_neg_mul_8_le
  have hN := tailNumPoly_four_8_eq
  have hpos : 0 < tailEpsL L := tailEpsL_pos_of_gt (by linarith)
  have h0 : tailEpsL L < 1 / 10 ^ 9 := by
    have h := abs_iteratedDeriv_tailEpsL_le_of_anchor (k := 0) (by omega) (by norm_num)
      hN.1.le he.1 he.2 hy
    rw [iteratedDeriv_zero, abs_of_pos hpos] at h
    exact lt_of_le_of_lt h (by norm_num [Nat.factorial])
  refine ⟨hpos, h0, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt
      (abs_iteratedDeriv_tailEpsL_le_of_anchor (k := 1) (by omega) (by norm_num)
        hN.2.1.le he.1 he.2 hy) (by norm_num [Nat.factorial])
  · exact lt_of_le_of_lt
      (abs_iteratedDeriv_tailEpsL_le_of_anchor (k := 2) (by omega) (by norm_num)
        hN.2.2.1.le he.1 he.2 hy) (by norm_num [Nat.factorial])
  · exact lt_of_le_of_lt
      (abs_iteratedDeriv_tailEpsL_le_of_anchor (k := 3) (by omega) (by norm_num)
        hN.2.2.2.1.le he.1 he.2 hy) (by norm_num [Nat.factorial])
  · exact lt_of_le_of_lt
      (abs_iteratedDeriv_tailEpsL_le_of_anchor (k := 4) (by omega) (by norm_num)
        hN.2.2.2.2.le he.1 he.2 hy) (by norm_num [Nat.factorial])

/-- Asymptotic $L$-derivative envelope for `tailEpsL` at $y = \pi e^L \ge 20$ and $0 \le k \le 5$:
$|\varepsilon_L^{(k)}(L)| \le 31 (3 y)^k e^{-3 y} < y^{-5}$. -/
theorem tailEpsL_deriv_bounds_20 {L : ℝ} (hy : 20 ≤ Real.pi * Real.exp L) {k : ℕ} (hk : k ≤ 5) :
    |iteratedDeriv k tailEpsL L| ≤
        31 * (3 * (Real.pi * Real.exp L)) ^ k * Real.exp (-3 * (Real.pi * Real.exp L)) ∧
      |iteratedDeriv k tailEpsL L| < (Real.pi * Real.exp L) ^ (-(5 : ℤ)) := by
  set y : ℝ := Real.pi * Real.exp L
  have hsplit := abs_iteratedDeriv_tailEpsL_split hk (L := L) (by linarith)
  have hm2 : 4 * Real.exp (-3 * y) / (2 * y - 3) ^ (k + 1) * tailNumPoly k 4 y ≤
      30 * (3 * y) ^ k * Real.exp (-3 * y) := by
    have hrec : ∀ j ≤ 5, tailNumPoly j 4 y / (2 * y - 3) ^ (j + 1) ≤
        (160 / 37 : ℝ) * (121 / 111 : ℝ) ^ j * (3 * y) ^ j := by
      intro j hj
      induction j with
      | zero =>
        rw [tailNumPoly_zero, pow_one, pow_zero, pow_zero, mul_one, mul_one,
          div_le_iff₀ (by linarith : 0 < 2 * y - 3)]
        linarith
      | succ j ih =>
        have hst := tailNumPoly_step_le (k := j) (by omega) (M := 4) (y := y) le_rfl (by linarith)
        have hfac : (4 - 1) * y + 2 * ((j + 1 : ℕ) : ℝ) * y / (2 * y - 3) ≤
            (121 / 111 : ℝ) * (3 * y) := by
          have hj5 : ((j + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : j + 1 ≤ 5)
          have hdiv : 2 * ((j + 1 : ℕ) : ℝ) * y / (2 * y - 3) ≤ 10 * y / 37 := by
            rw [div_le_div_iff₀ (by linarith : 0 < 2 * y - 3) (by norm_num)]
            nlinarith
          linarith
        have hN_nn : 0 ≤ tailNumPoly j 4 y / (2 * y - 3) ^ (j + 1) :=
          div_nonneg (tailNumPoly_pos (by omega) le_rfl (by linarith)).le
            (pow_pos (by linarith : 0 < 2 * y - 3) _).le
        calc tailNumPoly (j + 1) 4 y / (2 * y - 3) ^ (j + 2)
            ≤ ((4 - 1) * y + 2 * ((j + 1 : ℕ) : ℝ) * y / (2 * y - 3)) *
                (tailNumPoly j 4 y / (2 * y - 3) ^ (j + 1)) := hst
          _ ≤ ((121 / 111 : ℝ) * (3 * y)) *
                ((160 / 37 : ℝ) * (121 / 111 : ℝ) ^ j * (3 * y) ^ j) :=
              mul_le_mul hfac (ih (by omega)) hN_nn (by positivity)
          _ = (160 / 37 : ℝ) * (121 / 111 : ℝ) ^ (j + 1) * (3 * y) ^ (j + 1) := by
              rw [pow_succ, pow_succ]; ring
    have hpow : (121 / 111 : ℝ) ^ k ≤ (121 / 111 : ℝ) ^ 5 :=
      pow_le_pow_right₀ (by norm_num) hk
    have h30 : 4 * ((160 / 37 : ℝ) * (121 / 111 : ℝ) ^ k) ≤ 30 := by
      have : 4 * ((160 / 37 : ℝ) * (121 / 111 : ℝ) ^ 5) ≤ 30 := by norm_num
      nlinarith
    calc 4 * Real.exp (-3 * y) / (2 * y - 3) ^ (k + 1) * tailNumPoly k 4 y
        = 4 * (tailNumPoly k 4 y / (2 * y - 3) ^ (k + 1)) * Real.exp (-3 * y) := by ring
      _ ≤ 4 * ((160 / 37 : ℝ) * (121 / 111 : ℝ) ^ k * (3 * y) ^ k) * Real.exp (-3 * y) := by
          gcongr; exact hrec k hk
      _ = (4 * ((160 / 37 : ℝ) * (121 / 111 : ℝ) ^ k)) * (3 * y) ^ k * Real.exp (-3 * y) := by
          ring
      _ ≤ 30 * (3 * y) ^ k * Real.exp (-3 * y) := by gcongr
  have htail : 64 * (8 : ℝ) ^ k * ((k + 2).factorial : ℝ) / y ^ 2 * Real.exp (-11 * y / 2) ≤
      (3 * y) ^ k * Real.exp (-3 * y) := by
    have h8k : (8 : ℝ) ^ k ≤ (8 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) hk
    have hfac : ((k + 2).factorial : ℝ) ≤ (Nat.factorial 7 : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have h3yk : (1 : ℝ) ≤ (3 * y) ^ k := one_le_pow₀ (by linarith)
    have hexp50 : Real.exp (-5 * y / 2) ≤ (2 : ℝ) ^ (-50 : ℤ) := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h50 : (2 : ℝ) ^ 50 ≤ Real.exp (5 * y / 2) := by
        have h1 : (2 : ℝ) ^ 50 ≤ Real.exp 50 := by
          simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) he2 50
        exact le_trans h1 (Real.exp_le_exp.mpr (by linarith))
      rw [show -5 * y / 2 = -(5 * y / 2) by ring, Real.exp_neg, zpow_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h50
    have hsplit_e : Real.exp (-11 * y / 2) = Real.exp (-5 * y / 2) * Real.exp (-3 * y) := by
      rw [← Real.exp_add]; congr 1; ring
    have hy2 : (400 : ℝ) ≤ y ^ 2 := by nlinarith
    have hC : 64 * (8 : ℝ) ^ k * ((k + 2).factorial : ℝ) / y ^ 2 * Real.exp (-5 * y / 2) ≤ 1 := by
      calc 64 * (8 : ℝ) ^ k * ((k + 2).factorial : ℝ) / y ^ 2 * Real.exp (-5 * y / 2)
          ≤ 64 * (8 : ℝ) ^ 5 * (Nat.factorial 7 : ℝ) / 400 * (2 : ℝ) ^ (-50 : ℤ) := by gcongr
        _ ≤ 1 := by norm_num [Nat.factorial]
    rw [hsplit_e, ← mul_assoc]
    calc _ ≤ 1 * Real.exp (-3 * y) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
      _ ≤ (3 * y) ^ k * Real.exp (-3 * y) := by gcongr
  have h31 : |iteratedDeriv k tailEpsL L| ≤ 31 * (3 * y) ^ k * Real.exp (-3 * y) := by linarith
  refine ⟨h31, lt_of_le_of_lt h31 ?_⟩
  rw [zpow_neg, ← one_div, lt_div_iff₀ (by positivity)]
  have h10 : y ^ 10 * Real.exp (-3 * y) ≤ 20 ^ 10 * Real.exp (-3 * 20) :=
    antitoneOn_pow_mul_exp_neg_three 10 (by norm_num) (by norm_num)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  have h3yk : (3 * y) ^ k ≤ (3 * y) ^ 5 := pow_le_pow_right₀ (by linarith) hk
  have he2 : (2 : ℝ) ^ 60 ≤ Real.exp 60 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa [Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h1 60
  have he60 : Real.exp (-3 * 20) ≤ ((2 : ℝ) ^ 60)⁻¹ := by
    rw [show (-3 : ℝ) * 20 = -(60 : ℝ) by ring, Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr he2
  calc 31 * (3 * y) ^ k * Real.exp (-3 * y) * y ^ 5
      ≤ 31 * (3 * y) ^ 5 * Real.exp (-3 * y) * y ^ 5 := by gcongr
    _ = 7533 * (y ^ 10 * Real.exp (-3 * y)) := by ring
    _ ≤ 7533 * (20 ^ 10 * Real.exp (-3 * 20)) := mul_le_mul_of_nonneg_left h10 (by norm_num)
    _ ≤ 7533 * (20 ^ 10 * ((2 : ℝ) ^ 60)⁻¹) := by gcongr
    _ < 1 := by norm_num

/-- Large-$L$ tail derivative envelope for $L \ge 4$ and $0 \le k \le 5$. -/
theorem tailEpsL_deriv_bounds_large {L : ℝ} (hL : 4 ≤ L) {k : ℕ} (hk : k ≤ 5) :
    |iteratedDeriv k tailEpsL L| ≤
      31 * (3 * (Real.pi * Real.exp L)) ^ k * Real.exp (-3 * (Real.pi * Real.exp L)) :=
  (tailEpsL_deriv_bounds_20 (le_trans (by norm_num)
    (le_trans pi_mul_exp_four_ge
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL) Real.pi_pos.le))) hk).1

/-! ### 2. Exact Faà di Bruno Bounds for `tailLogL` (Shared with Proof II) -/

private lemma hasDerivAt_inv_one_add_tailEpsL {L : ℝ} (hL : 3 / 2 < Real.pi * Real.exp L) :
    HasDerivAt (fun x ↦ (1 + tailEpsL x)⁻¹)
      (-((1 + tailEpsL L)⁻¹ ^ 2) * iteratedDeriv 1 tailEpsL L) L := by
  have hd : DifferentiableAt ℝ tailEpsL L :=
    (contDiffOn_tailEpsL_of_gt.differentiableOn (by simp)).differentiableAt
      (isOpen_epsDomain.mem_nhds hL)
  have h1 : HasDerivAt (fun x ↦ 1 + tailEpsL x) (iteratedDeriv 1 tailEpsL L) L := by
    simpa [iteratedDeriv_one] using (hasDerivAt_const L (1 : ℝ)).fun_add hd.hasDerivAt
  have hne : 1 + tailEpsL L ≠ 0 := by linarith [tailEpsL_pos_of_gt hL]
  exact (h1.inv hne).congr_deriv (by rw [inv_pow]; ring)

private lemma hasDerivAt_iteratedDeriv_tailEpsL (k : ℕ) {L : ℝ}
    (hL : 3 / 2 < Real.pi * Real.exp L) :
    HasDerivAt (iteratedDeriv k tailEpsL) (iteratedDeriv (k + 1) tailEpsL L) L := by
  have hcd := contDiffOn_iteratedDeriv_of_isOpen contDiffOn_tailEpsL_of_gt isOpen_epsDomain k
  rw [iteratedDeriv_succ]
  exact ((hcd.differentiableOn (by simp)).differentiableAt
    (isOpen_epsDomain.mem_nhds hL)).hasDerivAt

private lemma faaDiBruno_tailLogL {L : ℝ} (hL : 3 / 2 < Real.pi * Real.exp L) :
    let u := (1 + tailEpsL L)⁻¹
    let g1 := iteratedDeriv 1 tailEpsL L
    let g2 := iteratedDeriv 2 tailEpsL L
    let g3 := iteratedDeriv 3 tailEpsL L
    let g4 := iteratedDeriv 4 tailEpsL L
    let g5 := iteratedDeriv 5 tailEpsL L
    iteratedDeriv 1 tailLogL L = u * g1 ∧
    iteratedDeriv 2 tailLogL L = u * g2 - u ^ 2 * g1 ^ 2 ∧
    iteratedDeriv 3 tailLogL L = u * g3 - 3 * u ^ 2 * g1 * g2 + 2 * u ^ 3 * g1 ^ 3 ∧
    iteratedDeriv 4 tailLogL L =
      u * g4 - 4 * u ^ 2 * g1 * g3 - 3 * u ^ 2 * g2 ^ 2 +
        12 * u ^ 3 * g1 ^ 2 * g2 - 6 * u ^ 4 * g1 ^ 4 ∧
    iteratedDeriv 5 tailLogL L =
      u * g5 - 5 * u ^ 2 * g1 * g4 - 10 * u ^ 2 * g2 * g3 +
        20 * u ^ 3 * g1 ^ 2 * g3 + 30 * u ^ 3 * g1 * g2 ^ 2 -
        60 * u ^ 4 * g1 ^ 3 * g2 + 24 * u ^ 5 * g1 ^ 5 := by
  have hL1 : ∀ x, 3 / 2 < Real.pi * Real.exp x → iteratedDeriv 1 tailLogL x =
      (1 + tailEpsL x)⁻¹ * iteratedDeriv 1 tailEpsL x := fun x hx ↦ by
    have hd : DifferentiableAt ℝ tailEpsL x :=
      (contDiffOn_tailEpsL_of_gt.differentiableOn (by simp)).differentiableAt
        (isOpen_epsDomain.mem_nhds hx)
    have h1 : HasDerivAt (fun z ↦ 1 + tailEpsL z) (iteratedDeriv 1 tailEpsL x) x := by
      simpa [iteratedDeriv_one] using (hasDerivAt_const x (1 : ℝ)).fun_add hd.hasDerivAt
    rw [iteratedDeriv_one,
      show tailLogL = fun z ↦ Real.log (1 + tailEpsL z) from funext tailLogL_def,
      (h1.log (by linarith [tailEpsL_pos_of_gt hx])).deriv, div_eq_inv_mul]
  have hL2 : ∀ x, 3 / 2 < Real.pi * Real.exp x → iteratedDeriv 2 tailLogL x =
      (1 + tailEpsL x)⁻¹ * iteratedDeriv 2 tailEpsL x -
        (1 + tailEpsL x)⁻¹ ^ 2 * iteratedDeriv 1 tailEpsL x ^ 2 := fun x hx ↦ by
    have heq : iteratedDeriv 1 tailLogL =ᶠ[𝓝 x]
        fun z ↦ (1 + tailEpsL z)⁻¹ * iteratedDeriv 1 tailEpsL z :=
      Filter.eventually_of_mem (isOpen_epsDomain.mem_nhds hx) hL1
    rw [iteratedDeriv_succ, heq.deriv_eq,
      ((hasDerivAt_inv_one_add_tailEpsL hx).fun_mul
        (hasDerivAt_iteratedDeriv_tailEpsL 1 hx)).deriv]
    ring
  have hL3 : ∀ x, 3 / 2 < Real.pi * Real.exp x → iteratedDeriv 3 tailLogL x =
      (1 + tailEpsL x)⁻¹ * iteratedDeriv 3 tailEpsL x -
        3 * (1 + tailEpsL x)⁻¹ ^ 2 * iteratedDeriv 1 tailEpsL x * iteratedDeriv 2 tailEpsL x +
        2 * (1 + tailEpsL x)⁻¹ ^ 3 * iteratedDeriv 1 tailEpsL x ^ 3 := fun x hx ↦ by
    have heq : iteratedDeriv 2 tailLogL =ᶠ[𝓝 x] fun z ↦
        (1 + tailEpsL z)⁻¹ * iteratedDeriv 2 tailEpsL z -
          (1 + tailEpsL z)⁻¹ ^ 2 * iteratedDeriv 1 tailEpsL z ^ 2 :=
      Filter.eventually_of_mem (isOpen_epsDomain.mem_nhds hx) hL2
    have hu := hasDerivAt_inv_one_add_tailEpsL hx
    have hg1 := hasDerivAt_iteratedDeriv_tailEpsL 1 hx
    have hg2 := hasDerivAt_iteratedDeriv_tailEpsL 2 hx
    rw [iteratedDeriv_succ, heq.deriv_eq,
      ((hu.fun_mul hg2).fun_sub ((hu.fun_pow 2).fun_mul (hg1.fun_pow 2))).deriv]
    ring
  have hL4 : ∀ x, 3 / 2 < Real.pi * Real.exp x → iteratedDeriv 4 tailLogL x =
      (1 + tailEpsL x)⁻¹ * iteratedDeriv 4 tailEpsL x -
        4 * (1 + tailEpsL x)⁻¹ ^ 2 * iteratedDeriv 1 tailEpsL x * iteratedDeriv 3 tailEpsL x -
        3 * (1 + tailEpsL x)⁻¹ ^ 2 * iteratedDeriv 2 tailEpsL x ^ 2 +
        12 * (1 + tailEpsL x)⁻¹ ^ 3 * iteratedDeriv 1 tailEpsL x ^ 2 * iteratedDeriv 2 tailEpsL x -
        6 * (1 + tailEpsL x)⁻¹ ^ 4 * iteratedDeriv 1 tailEpsL x ^ 4 := fun x hx ↦ by
    have heq : iteratedDeriv 3 tailLogL =ᶠ[𝓝 x] fun z ↦
        (1 + tailEpsL z)⁻¹ * iteratedDeriv 3 tailEpsL z -
          3 * (1 + tailEpsL z)⁻¹ ^ 2 * iteratedDeriv 1 tailEpsL z * iteratedDeriv 2 tailEpsL z +
          2 * (1 + tailEpsL z)⁻¹ ^ 3 * iteratedDeriv 1 tailEpsL z ^ 3 :=
      Filter.eventually_of_mem (isOpen_epsDomain.mem_nhds hx) hL3
    have hu := hasDerivAt_inv_one_add_tailEpsL hx
    have hg1 := hasDerivAt_iteratedDeriv_tailEpsL 1 hx
    have hg2 := hasDerivAt_iteratedDeriv_tailEpsL 2 hx
    have hg3 := hasDerivAt_iteratedDeriv_tailEpsL 3 hx
    have hd := (((hu.fun_mul hg3).fun_sub
      ((((hu.fun_pow 2).const_mul 3).fun_mul hg1).fun_mul hg2)).fun_add
      (((hu.fun_pow 3).const_mul 2).fun_mul (hg1.fun_pow 3)))
    rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv]; ring
  have hL5 : iteratedDeriv 5 tailLogL L =
      (1 + tailEpsL L)⁻¹ * iteratedDeriv 5 tailEpsL L -
        5 * (1 + tailEpsL L)⁻¹ ^ 2 * iteratedDeriv 1 tailEpsL L * iteratedDeriv 4 tailEpsL L -
        10 * (1 + tailEpsL L)⁻¹ ^ 2 * iteratedDeriv 2 tailEpsL L * iteratedDeriv 3 tailEpsL L +
        20 * (1 + tailEpsL L)⁻¹ ^ 3 * iteratedDeriv 1 tailEpsL L ^ 2 * iteratedDeriv 3 tailEpsL L +
        30 * (1 + tailEpsL L)⁻¹ ^ 3 * iteratedDeriv 1 tailEpsL L * iteratedDeriv 2 tailEpsL L ^ 2 -
        60 * (1 + tailEpsL L)⁻¹ ^ 4 * iteratedDeriv 1 tailEpsL L ^ 3 * iteratedDeriv 2 tailEpsL L +
        24 * (1 + tailEpsL L)⁻¹ ^ 5 * iteratedDeriv 1 tailEpsL L ^ 5 := by
    have heq : iteratedDeriv 4 tailLogL =ᶠ[𝓝 L] fun z ↦
        (1 + tailEpsL z)⁻¹ * iteratedDeriv 4 tailEpsL z -
          4 * (1 + tailEpsL z)⁻¹ ^ 2 * iteratedDeriv 1 tailEpsL z * iteratedDeriv 3 tailEpsL z -
          3 * (1 + tailEpsL z)⁻¹ ^ 2 * iteratedDeriv 2 tailEpsL z ^ 2 +
          12 * (1 + tailEpsL z)⁻¹ ^ 3 * iteratedDeriv 1 tailEpsL z ^ 2 *
            iteratedDeriv 2 tailEpsL z -
          6 * (1 + tailEpsL z)⁻¹ ^ 4 * iteratedDeriv 1 tailEpsL z ^ 4 :=
      Filter.eventually_of_mem (isOpen_epsDomain.mem_nhds hL) hL4
    have hu := hasDerivAt_inv_one_add_tailEpsL hL
    have hg1 := hasDerivAt_iteratedDeriv_tailEpsL 1 hL
    have hg2 := hasDerivAt_iteratedDeriv_tailEpsL 2 hL
    have hg3 := hasDerivAt_iteratedDeriv_tailEpsL 3 hL
    have hg4 := hasDerivAt_iteratedDeriv_tailEpsL 4 hL
    have hd := ((((hu.fun_mul hg4).fun_sub
      ((((hu.fun_pow 2).const_mul 4).fun_mul hg1).fun_mul hg3)).fun_sub
      (((hu.fun_pow 2).const_mul 3).fun_mul (hg2.fun_pow 2))).fun_add
      ((((hu.fun_pow 3).const_mul 12).fun_mul (hg1.fun_pow 2)).fun_mul hg2)).fun_sub
      (((hu.fun_pow 4).const_mul 6).fun_mul (hg1.fun_pow 4))
    rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv]; ring
  exact ⟨hL1 L hL, hL2 L hL, hL3 L hL, hL4 L hL, hL5⟩

/-- Faà di Bruno propagation of `tailEpsL` derivative upper bounds to `tailLogL` up to order 5
whenever $\pi e^L > 3 / 2$. -/
theorem tailLogL_abs_bounds_of_eps {L : ℝ} (hL : 3 / 2 < Real.pi * Real.exp L)
    {e1 e2 e3 e4 e5 : ℝ} (h1 : |iteratedDeriv 1 tailEpsL L| ≤ e1)
    (h2 : |iteratedDeriv 2 tailEpsL L| ≤ e2) (h3 : |iteratedDeriv 3 tailEpsL L| ≤ e3)
    (h4 : |iteratedDeriv 4 tailEpsL L| ≤ e4) (h5 : |iteratedDeriv 5 tailEpsL L| ≤ e5) :
    |iteratedDeriv 1 tailLogL L| ≤ e1 ∧
    |iteratedDeriv 2 tailLogL L| ≤ e2 + e1 ^ 2 ∧
    |iteratedDeriv 3 tailLogL L| ≤ e3 + 3 * e1 * e2 + 2 * e1 ^ 3 ∧
    |iteratedDeriv 4 tailLogL L| ≤
      e4 + 4 * e1 * e3 + 3 * e2 ^ 2 + 12 * e1 ^ 2 * e2 + 6 * e1 ^ 4 ∧
    |iteratedDeriv 5 tailLogL L| ≤
      e5 + 5 * e1 * e4 + 10 * e2 * e3 + 20 * e1 ^ 2 * e3 + 30 * e1 * e2 ^ 2 +
        60 * e1 ^ 3 * e2 + 24 * e1 ^ 5 := by
  have hfb := faaDiBruno_tailLogL hL
  set u := (1 + tailEpsL L)⁻¹
  have hu0 : 0 < u := inv_pos.mpr (by linarith [tailEpsL_pos_of_gt hL])
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith [tailEpsL_pos_of_gt hL])
  have hup : ∀ n : ℕ, |u| ^ n ≤ 1 := fun n ↦ by
    rw [abs_of_pos hu0]; exact pow_le_one₀ hu0.le hu1
  have he1 : 0 ≤ e1 := le_trans (abs_nonneg _) h1
  have he2 : 0 ≤ e2 := le_trans (abs_nonneg _) h2
  have he3 : 0 ≤ e3 := le_trans (abs_nonneg _) h3
  have he4 : 0 ≤ e4 := le_trans (abs_nonneg _) h4
  have he5 : 0 ≤ e5 := le_trans (abs_nonneg _) h5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfb.1, abs_mul, abs_of_pos hu0]
    exact le_trans (mul_le_mul hu1 h1 (abs_nonneg _) zero_le_one) (by linarith)
  · rw [hfb.2.1]
    calc _ ≤ |u * iteratedDeriv 2 tailEpsL L| + |u ^ 2 * iteratedDeriv 1 tailEpsL L ^ 2| :=
          abs_sub _ _
      _ = |u| * |iteratedDeriv 2 tailEpsL L| + |u| ^ 2 * |iteratedDeriv 1 tailEpsL L| ^ 2 := by
          simp only [abs_mul, abs_pow]
      _ ≤ 1 * e2 + 1 * e1 ^ 2 := by
          have h1' : |u| ≤ 1 := by simpa using hup 1
          have h2' := hup 2
          gcongr
      _ = _ := by ring
  · rw [hfb.2.2.1]
    calc _ ≤ |u * iteratedDeriv 3 tailEpsL L - 3 * u ^ 2 * iteratedDeriv 1 tailEpsL L *
            iteratedDeriv 2 tailEpsL L| + |2 * u ^ 3 * iteratedDeriv 1 tailEpsL L ^ 3| :=
          abs_add_le _ _
      _ ≤ |u * iteratedDeriv 3 tailEpsL L| + |3 * u ^ 2 * iteratedDeriv 1 tailEpsL L *
            iteratedDeriv 2 tailEpsL L| + |2 * u ^ 3 * iteratedDeriv 1 tailEpsL L ^ 3| := by
          gcongr; exact abs_sub _ _
      _ = |u| * |iteratedDeriv 3 tailEpsL L| + 3 * |u| ^ 2 * |iteratedDeriv 1 tailEpsL L| *
            |iteratedDeriv 2 tailEpsL L| + 2 * |u| ^ 3 * |iteratedDeriv 1 tailEpsL L| ^ 3 := by
          simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 * e3 + 3 * 1 * e1 * e2 + 2 * 1 * e1 ^ 3 := by
          have h1' : |u| ≤ 1 := by simpa using hup 1
          have h2' := hup 2; have h3' := hup 3; gcongr
      _ = _ := by ring
  · rw [hfb.2.2.2.1]
    have ht : ∀ a b c d e : ℝ, |a - b - c + d - e| ≤ |a| + |b| + |c| + |d| + |e| :=
      fun a b c d e ↦ by
        linarith [abs_sub (a - b - c + d) e, abs_add_le (a - b - c) d,
          abs_sub (a - b) c, abs_sub a b]
    refine (ht _ _ _ _ _).trans ?_
    simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 12),
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h1' : |u| ≤ 1 := by simpa using hup 1
    have h2' := hup 2; have h3' := hup 3; have h4' := hup 4
    calc _ ≤ 1 * e4 + 4 * 1 * e1 * e3 + 3 * 1 * e2 ^ 2 + 12 * 1 * e1 ^ 2 * e2 + 6 * 1 * e1 ^ 4 :=
          by gcongr
      _ = _ := by ring
  · rw [hfb.2.2.2.2]
    have ht : ∀ a b c d e f g : ℝ,
        |a - b - c + d + e - f + g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| :=
      fun a b c d e f g ↦ by
        linarith [abs_add_le (a - b - c + d + e - f) g, abs_sub (a - b - c + d + e) f,
          abs_add_le (a - b - c + d) e, abs_add_le (a - b - c) d, abs_sub (a - b) c, abs_sub a b]
    refine (ht _ _ _ _ _ _ _).trans ?_
    simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 5),
      abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_of_pos (by norm_num : (0 : ℝ) < 20),
      abs_of_pos (by norm_num : (0 : ℝ) < 30), abs_of_pos (by norm_num : (0 : ℝ) < 60),
      abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    have h1' : |u| ≤ 1 := by simpa using hup 1
    have h2' := hup 2; have h3' := hup 3; have h4' := hup 4; have h5' := hup 5
    calc _ ≤ 1 * e5 + 5 * 1 * e1 * e4 + 10 * 1 * e2 * e3 + 20 * 1 * e1 ^ 2 * e3 +
            30 * 1 * e1 * e2 ^ 2 + 60 * 1 * e1 ^ 3 * e2 + 24 * 1 * e1 ^ 5 := by gcongr
      _ = _ := by ring

/-- Certified $L$-derivative envelopes for `tailLogL` at $y = \pi e^L \ge 5.68$
(shared with Proof II). -/
theorem tailLogL_deriv_bounds_568 {L : ℝ} (hy : 568 / 100 ≤ Real.pi * Real.exp L) :
    |iteratedDeriv 1 tailLogL L| < 151 / 10 ^ 7 ∧
      |iteratedDeriv 2 tailLogL L| < 251 / 10 ^ 6 ∧
      |iteratedDeriv 3 tailLogL L| < 4001 / 10 ^ 6 ∧
      |iteratedDeriv 4 tailLogL L| < 5501 / 10 ^ 5 ∧
      |iteratedDeriv 5 tailLogL L| < 701 / 10 ^ 3 := by
  obtain ⟨_, _, h1, h2, h3, h4, h5⟩ := tailEpsL_deriv_bounds_568 hy
  have hb := tailLogL_abs_bounds_of_eps (by linarith) h1.le h2.le h3.le h4.le h5.le
  refine ⟨by linarith [hb.1], by linarith [hb.2.1], by linarith [hb.2.2.1],
    by linarith [hb.2.2.2.1], by linarith [hb.2.2.2.2]⟩

/-- Asymptotic $L$-derivative envelopes for `tailLogL` at $y = \pi e^L \ge 20$
(shared with Proof II). -/
theorem tailLogL_deriv_bounds_20 {L : ℝ} (hy : 20 ≤ Real.pi * Real.exp L) {k : ℕ}
    (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    |iteratedDeriv k tailLogL L| < 2 * (Real.pi * Real.exp L) ^ (-(5 : ℤ)) := by
  set h : ℝ := (Real.pi * Real.exp L) ^ (-(5 : ℤ))
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ (20 : ℝ) ^ (-(5 : ℤ)) := by
    dsimp [h]; rw [zpow_neg, zpow_neg]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hy 5)
  have hh1 : h ≤ 1 / 10 ^ 6 := le_trans hh_le (by norm_num)
  have hb := tailLogL_abs_bounds_of_eps (by linarith)
    (tailEpsL_deriv_bounds_20 hy (k := 1) (by omega)).2.le
    (tailEpsL_deriv_bounds_20 hy (k := 2) (by omega)).2.le
    (tailEpsL_deriv_bounds_20 hy (k := 3) (by omega)).2.le
    (tailEpsL_deriv_bounds_20 hy (k := 4) (by omega)).2.le
    (tailEpsL_deriv_bounds_20 hy (k := 5) (by omega)).2.le
  interval_cases k
  · linarith [hb.1]
  · nlinarith [hb.2.1]
  · nlinarith [hb.2.2.1, sq_nonneg h]
  · nlinarith [hb.2.2.2.1, sq_nonneg h, pow_nonneg hh_pos.le 3]
  · nlinarith [hb.2.2.2.2, sq_nonneg h, pow_nonneg hh_pos.le 3, pow_nonneg hh_pos.le 4]

end Papers.arxiv_2608_19160
