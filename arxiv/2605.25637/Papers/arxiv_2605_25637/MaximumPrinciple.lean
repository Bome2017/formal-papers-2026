module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25637.RolleZeros

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Green Representation, Maximum Principle, and Comparison

This module establishes the 1D Boggio Green kernel representation for `IsPolyharmonicBVP`,
nonnegativity and strict interior positivity for nonnegative right-hand sides, and the
comparison principle.

## Main declarations

* `Papers.arxiv_2605_25637.boggioLeftPoly`, `boggioRightPoly`, and
  `Papers.arxiv_2605_25637.polyharmonic_green_repr`: polynomial branch identities and `2k`-fold
  integration by parts yielding `w(y) = ∫_0^1 boggioGreenKernel k x y * f(x) dx`.
* `Papers.arxiv_2605_25637.polyharmonic_nonneg_of_nonneg`,
  `Papers.arxiv_2605_25637.lemma1_polyharmonic_pos_or_zero`,
  `Papers.arxiv_2605_25637.polyharmonic_comparison`, and
  `Papers.arxiv_2605_25637.polyharmonic_pos_of_pos_rhs`: BVP algebra, strong maximum
  principle (`w > 0` on `(0, 1)` or `w ≡ 0` on `[0, 1]`), and comparison.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - Section 2, `\label{lemma}` (lines 266–277, formalized by `lemma1_polyharmonic_pos_or_zero`)
    and comparison applications (lines 281–293, `polyharmonic_comparison`).

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff Polynomial

private lemma zero_le_one_m : (0 : ℝ) ≤ 1 := zero_le_one

private lemma zero_mem_uIcc_m : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_m]
  exact left_mem_Icc.mpr zero_le_one_m

private lemma mem_uIcc_m {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_m]
  exact hx

private lemma ac_const_mul_m {c : ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x => c * g x) a b := by
  refine LipschitzWith.comp_absolutelyContinuousOnInterval (K := ‖c‖₊) ?_ hg
  intro x y
  simp only [edist_dist, Real.dist_eq, ← mul_sub, abs_mul]
  have hc : (‖c‖₊ : ℝ) = |c| := Real.norm_eq_abs c
  rw [ENNReal.ofReal_mul (abs_nonneg _), ← hc, ENNReal.ofReal_coe_nnreal]

private lemma intervalIntegral_sum_range (f : ℕ → ℝ → ℝ) (n : ℕ) (a b : ℝ)
    (hf : ∀ j < n, IntervalIntegrable (f j) volume a b) :
    ∫ t in a..b, (∑ j ∈ Finset.range n, f j t) =
      ∑ j ∈ Finset.range n, ∫ t in a..b, f j t := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    have hsum_int : IntervalIntegrable (fun t => ∑ j ∈ Finset.range n, f j t) volume a b := by
      clear ih
      induction n with
      | zero => simp
      | succ m ihm =>
        simp_rw [Finset.sum_range_succ]
        exact (ihm fun j hj => hf j (Nat.lt_succ_of_lt hj)).add
          (hf m (Nat.lt_succ_of_lt (Nat.lt_succ_self m)))
    rw [intervalIntegral.integral_add hsum_int (hf n (Nat.lt_succ_self n)),
      ih fun j hj => hf j (Nat.lt_succ_of_lt hj)]

private lemma poly_contDiff (P : ℝ[X]) (n : ℕ∞ω) : ContDiff ℝ n (fun x => P.eval x) := by
  have heq : (fun x => P.eval x) =
      fun x => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i := by
    ext x
    exact Polynomial.eval_eq_sum_range (p := P) x
  rw [heq]
  fun_prop

private lemma poly_continuous (P : ℝ[X]) : Continuous (fun x => P.eval x) :=
  (poly_contDiff P 0).continuous

/-! ### Jump identity and polynomial representation of `boggioGreenKernel` -/

/-- Exact jump identity for `boggioLeft` across `x = y` (for all `x, y : ℝ`):
`boggioLeft k x y - boggioLeft k y x = (-1)^k / (2k-1)! * (y - x)^(2k-1)`. -/
theorem boggioLeft_sub_swap {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    boggioLeft k x y - boggioLeft k y x =
      (-1 : ℝ) ^ k / ((2 * k - 1).factorial : ℝ) * (y - x) ^ (2 * k - 1) := by
  by_cases hxy : x = y
  · subst hxy
    have hpos : 2 * k - 1 ≠ 0 := by omega
    simp [zero_pow hpos]
  · let F : ℝ → ℝ := fun t => t ^ (k - 1) * (t + y - x) ^ (k - 1)
    let G : ℝ → ℝ := fun s => s ^ (k - 1) * (s + x - y) ^ (k - 1)
    have hG_shift : (fun s : ℝ => F (s + (x - y))) = G := by
      ext s
      dsimp only [F, G]
      have h1 : s + (x - y) + y - x = s := by ring
      rw [h1, mul_comm]
      ring_nf
    have hshift : ∫ s in (0 : ℝ)..(y * (1 - x)), G s =
        ∫ t in (x - y)..(x * (1 - y)), F t := by
      have hc := intervalIntegral.integral_comp_add_right F (x - y)
        (a := (0 : ℝ)) (b := y * (1 - x))
      have h0 : (0 : ℝ) + (x - y) = x - y := zero_add _
      have h1 : y * (1 - x) + (x - y) = x * (1 - y) := by ring
      rw [hG_shift, h0, h1] at hc
      exact hc
    have hF_cont : Continuous F := by unfold F; fun_prop
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) (0 : ℝ) (x - y))
      (hF_cont.intervalIntegrable (μ := volume) (x - y) (x * (1 - y)))
    have hsub_int : (∫ t in (0 : ℝ)..(x * (1 - y)), F t) - ∫ s in (0 : ℝ)..(y * (1 - x)), G s =
        ∫ t in (0 : ℝ)..(x - y), F t := by
      rw [hshift, ← hadj]
      ring
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hscale : ∫ t in (0 : ℝ)..(x - y), F t =
        (x - y) * ∫ u in (0 : ℝ)..1, F ((x - y) * u) := by
      have hm := intervalIntegral.integral_comp_mul_left F hne (a := (0 : ℝ)) (b := 1)
      rw [mul_zero, mul_one, smul_eq_mul] at hm
      have hmul := congrArg ((x - y) * ·) hm.symm
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
      exact hmul
    have hF_u : (fun u : ℝ => F ((x - y) * u)) =
        fun u : ℝ => (-1 : ℝ) ^ (k - 1) * (x - y) ^ (2 * k - 2) *
          (u ^ (k - 1) * (1 - u) ^ (k - 1)) := by
      ext u
      dsimp only [F]
      have h2 : (x - y) * u + y - x = (-(x - y)) * (1 - u) := by ring
      rw [h2, mul_pow, mul_pow, neg_eq_neg_one_mul (x - y), mul_pow]
      have hpow : (x - y) ^ (k - 1) * (x - y) ^ (k - 1) = (x - y) ^ (2 * k - 2) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        (x - y) ^ (k - 1) * u ^ (k - 1) *
            ((-1 : ℝ) ^ (k - 1) * (x - y) ^ (k - 1) * (1 - u) ^ (k - 1))
          = (-1 : ℝ) ^ (k - 1) * ((x - y) ^ (k - 1) * (x - y) ^ (k - 1)) *
              (u ^ (k - 1) * (1 - u) ^ (k - 1)) := by ring
        _ = _ := by rw [hpow]
    have hbeta := beta_integral_nat (k - 1) (k - 1)
    have hsum_k : k - 1 + (k - 1) + 1 = 2 * k - 1 := by omega
    rw [hsum_k] at hbeta
    rw [boggioLeft_def, boggioLeft_def]
    rw [← mul_sub, show (∫ t in (0 : ℝ)..(x * (1 - y)), t ^ (k - 1) * (t + y - x) ^ (k - 1)) -
        ∫ s in (0 : ℝ)..(y * (1 - x)), s ^ (k - 1) * (s + x - y) ^ (k - 1) =
        (∫ t in (0 : ℝ)..(x * (1 - y)), F t) - ∫ s in (0 : ℝ)..(y * (1 - x)), G s from rfl,
      hsub_int, hscale, hF_u, intervalIntegral.integral_const_mul, hbeta]
    have hfac_ne : (((k - 1).factorial : ℝ) ^ 2) ≠ 0 := by positivity
    have hpow_tot : (x - y) * ((-1 : ℝ) ^ (k - 1) * (x - y) ^ (2 * k - 2)) =
        (-1 : ℝ) ^ k * (y - x) ^ (2 * k - 1) := by
      have h2k : (x - y) * (x - y) ^ (2 * k - 2) = (x - y) ^ (2 * k - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have hswap : (x - y) ^ (2 * k - 1) = (-1 : ℝ) * (y - x) ^ (2 * k - 1) := by
        rw [show x - y = (-1 : ℝ) * (y - x) by ring, mul_pow,
          neg_one_pow_eq_pow_mod_two, show (2 * k - 1) % 2 = 1 by omega, pow_one]
      have hsign : (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) = (-1 : ℝ) ^ k := by
        rw [← pow_succ]
        congr 1
        omega
      calc
        (x - y) * ((-1 : ℝ) ^ (k - 1) * (x - y) ^ (2 * k - 2))
          = (-1 : ℝ) ^ (k - 1) * ((x - y) * (x - y) ^ (2 * k - 2)) := by ring
        _ = (-1 : ℝ) ^ (k - 1) * (x - y) ^ (2 * k - 1) := by rw [h2k]
        _ = ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ)) * (y - x) ^ (2 * k - 1) := by rw [hswap]; ring
        _ = (-1 : ℝ) ^ k * (y - x) ^ (2 * k - 1) := by rw [hsign]
    push_cast
    calc
      ((k - 1).factorial ^ 2 : ℝ)⁻¹ *
          ((x - y) * ((-1 : ℝ) ^ (k - 1) * (x - y) ^ (2 * k - 2) *
            ((k - 1).factorial * (k - 1).factorial / ((2 * k - 1).factorial : ℝ))))
        = ((k - 1).factorial ^ 2 : ℝ)⁻¹ * (((k - 1).factorial : ℝ) ^ 2) *
            (((x - y) * ((-1 : ℝ) ^ (k - 1) * (x - y) ^ (2 * k - 2))) /
              ((2 * k - 1).factorial : ℝ)) := by ring
      _ = (-1 : ℝ) ^ k / ((2 * k - 1).factorial : ℝ) * (y - x) ^ (2 * k - 1) := by
          rw [inv_mul_cancel₀ hfac_ne, one_mul, hpow_tot]
          ring

/-- Polynomial representation of the left Boggio branch `x ↦ boggioLeft k x y`. -/
noncomputable def boggioLeftPoly (k : ℕ) (y : ℝ) : ℝ[X] :=
  Polynomial.C (((k - 1).factorial ^ 2 : ℝ)⁻¹) *
    ∑ j ∈ Finset.range k,
      Polynomial.C (((k - 1).choose j : ℝ) / ((2 * k - 1 - j : ℕ) : ℝ) *
        (1 - y) ^ (2 * k - 1 - j)) *
        (Polynomial.C y - Polynomial.X) ^ j * Polynomial.X ^ (2 * k - 1 - j)

/-- Polynomial representation of the right Boggio branch `x ↦ boggioLeft k y x`. -/
noncomputable def boggioRightPoly (k : ℕ) (y : ℝ) : ℝ[X] :=
  (boggioLeftPoly k (1 - y)).comp (1 - Polynomial.X)

/-- Evaluation identity `(boggioLeftPoly k y).eval x = boggioLeft k x y` for `k ≥ 1`. -/
theorem boggioLeftPoly_eval {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    (boggioLeftPoly k y).eval x = boggioLeft k x y := by
  have heq : ∀ t : ℝ, t ^ (k - 1) * (t + y - x) ^ (k - 1) =
      ∑ j ∈ Finset.range k,
        ((k - 1).choose j : ℝ) * (y - x) ^ j * t ^ (2 * k - 2 - j) := by
    intro t
    have hbin : (t + y - x) ^ (k - 1) =
        ∑ j ∈ Finset.range k, (y - x) ^ j * t ^ (k - 1 - j) * ((k - 1).choose j : ℝ) := by
      rw [show t + y - x = (y - x) + t by ring, add_pow, show k - 1 + 1 = k by omega]
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hpow : t ^ (k - 1) * t ^ (k - 1 - j) = t ^ (2 * k - 2 - j) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      t ^ (k - 1) * ((y - x) ^ j * t ^ (k - 1 - j) * ((k - 1).choose j : ℝ))
        = ((k - 1).choose j : ℝ) * (y - x) ^ j * (t ^ (k - 1) * t ^ (k - 1 - j)) := by ring
      _ = _ := by rw [hpow]
  have hint_sum :
      ∫ t in (0 : ℝ)..(x * (1 - y)), t ^ (k - 1) * (t + y - x) ^ (k - 1) =
        ∑ j ∈ Finset.range k,
          ((k - 1).choose j : ℝ) / ((2 * k - 1 - j : ℕ) : ℝ) *
            (1 - y) ^ (2 * k - 1 - j) * (y - x) ^ j * x ^ (2 * k - 1 - j) := by
    simp_rw [heq]
    have hf_int : ∀ j < k, IntervalIntegrable
        (fun t : ℝ => ((k - 1).choose j : ℝ) * (y - x) ^ j * t ^ (2 * k - 2 - j))
        volume 0 (x * (1 - y)) := fun j _ =>
      (by fun_prop : Continuous _).intervalIntegrable (0 : ℝ) (x * (1 - y))
    rw [intervalIntegral_sum_range _ k 0 (x * (1 - y)) hf_int]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    have hexp : 2 * k - 2 - j + 1 = 2 * k - 1 - j := by omega
    rw [hexp, mul_pow]
    have hcast : ((2 * k - 2 - j : ℕ) : ℝ) + 1 = ((2 * k - 1 - j : ℕ) : ℝ) := by
      norm_cast
    rw [hcast]
    ring
  rw [boggioLeft_def]
  dsimp only [boggioLeftPoly]
  rw [hint_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X]

/-- Evaluation identity `(boggioRightPoly k y).eval x = boggioLeft k y x` for `k ≥ 1`. -/
theorem boggioRightPoly_eval {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    (boggioRightPoly k y).eval x = boggioLeft k y x := by
  dsimp only [boggioRightPoly]
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    boggioLeftPoly_eval hk, boggioLeft_refl_endpoints]

/-- `X ^ k` divides `boggioLeftPoly k y` in `ℝ[X]`. -/
theorem X_pow_dvd_boggioLeftPoly (k : ℕ) (y : ℝ) : Polynomial.X ^ k ∣ boggioLeftPoly k y := by
  dsimp only [boggioLeftPoly]
  refine dvd_mul_of_dvd_right (Finset.dvd_sum fun j hj => ?_) _
  rw [Finset.mem_range] at hj
  exact dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X (by omega)) _

/-- Degree bound `(boggioLeftPoly k y).natDegree ≤ 2 * k - 1`. -/
theorem boggioLeftPoly_natDegree_le (k : ℕ) (y : ℝ) :
    (boggioLeftPoly k y).natDegree ≤ 2 * k - 1 := by
  dsimp only [boggioLeftPoly]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h1 : (Polynomial.C (((k - 1).choose j : ℝ) / ((2 * k - 1 - j : ℕ) : ℝ) *
      (1 - y) ^ (2 * k - 1 - j)) * (Polynomial.C y - Polynomial.X) ^ j).natDegree ≤ j := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hsub : (Polynomial.C y - Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left j hsub).trans (by omega)
  have h2 : (Polynomial.X ^ (2 * k - 1 - j) : ℝ[X]).natDegree ≤ 2 * k - 1 - j :=
    Polynomial.natDegree_X_pow_le _
  exact (Polynomial.natDegree_mul_le).trans ((add_le_add h1 h2).trans (by omega))

/-- Degree bound `(boggioRightPoly k y).natDegree ≤ 2 * k - 1`. -/
theorem boggioRightPoly_natDegree_le (k : ℕ) (y : ℝ) :
    (boggioRightPoly k y).natDegree ≤ 2 * k - 1 := by
  dsimp only [boggioRightPoly]
  refine Polynomial.natDegree_comp_le.trans ?_
  have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_right _ (boggioLeftPoly_natDegree_le k (1 - y))).trans
    ((Nat.mul_le_mul_left _ h1).trans (by omega))

private lemma iteratedDeriv_poly_comp_const_sub (P : ℝ[X]) (c : ℝ) :
    ∀ r x, iteratedDeriv r (fun t => P.eval (c - t)) x =
      (-1 : ℝ) ^ r * iteratedDeriv r (fun t => P.eval t) (c - x) := by
  intro r
  induction r with
  | zero => intro x; simp
  | succ r ih =>
    intro x
    have heq : iteratedDeriv r (fun t => P.eval (c - t)) =
        fun t => (-1 : ℝ) ^ r * (Polynomial.derivative^[r] P).eval (c - t) := by
      ext t
      rw [ih t, Polynomial.iteratedDeriv]
    have hcomp : HasDerivAt (fun t => (-1 : ℝ) ^ r * (Polynomial.derivative^[r] P).eval (c - t))
        ((-1 : ℝ) ^ (r + 1) * (Polynomial.derivative^[r + 1] P).eval (c - x)) x := by
      have hd1 : HasDerivAt (fun t => c - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub c
      have hd2 := ((Polynomial.derivative^[r] P).hasDerivAt (c - x)).comp x hd1
      have hd3 := hd2.const_mul ((-1 : ℝ) ^ r)
      have heq_rhs : (-1 : ℝ) ^ r *
          ((Polynomial.derivative (Polynomial.derivative^[r] P)).eval (c - x) * (-1)) =
          (-1 : ℝ) ^ (r + 1) * (Polynomial.derivative^[r + 1] P).eval (c - x) := by
        rw [Function.iterate_succ_apply', pow_succ]
        ring
      rwa [heq_rhs] at hd3
    rw [iteratedDeriv_succ, heq, hcomp.deriv, Polynomial.iteratedDeriv]

private lemma iteratedDeriv_poly_eq_zero_of_natDegree_lt {P : ℝ[X]} {n : ℕ}
    (hn : P.natDegree < n) (x : ℝ) :
    iteratedDeriv n (fun t => P.eval t) x = 0 := by
  rw [Polynomial.iteratedDeriv, Polynomial.iterate_derivative_eq_zero hn]
  simp

/-- Left boundary vanishing of derivatives of order `r < k` of `boggioLeftPoly k y` at `x = 0`. -/
theorem iteratedDeriv_boggioLeftPoly_zero {k r : ℕ} (hr : r < k) (y : ℝ) :
    iteratedDeriv r (fun x => (boggioLeftPoly k y).eval x) 0 = 0 := by
  obtain ⟨Q, hQ⟩ := X_pow_dvd_boggioLeftPoly k y
  have heq : (fun x => (boggioLeftPoly k y).eval x) =
      (fun x : ℝ => x ^ k) * fun x => Q.eval x := by
    ext x
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rfl
  have hpow_cd : ContDiffAt ℝ r (fun x : ℝ => x ^ k) 0 := by fun_prop
  rw [heq, iteratedDeriv_mul hpow_cd (poly_contDiff Q r).contDiffAt]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  have hik : i < k := lt_of_le_of_lt hi hr
  have hpow : iteratedDeriv i (fun x : ℝ => x ^ k) 0 = 0 := by
    rw [iteratedDeriv_pow, zero_pow (by omega), mul_zero]
  rw [hpow, mul_zero, zero_mul]

/-- Right boundary vanishing of derivatives of order `r < k` of `boggioRightPoly k y` at `x = 1`.
-/
theorem iteratedDeriv_boggioRightPoly_one {k r : ℕ} (hr : r < k) (y : ℝ) :
    iteratedDeriv r (fun x => (boggioRightPoly k y).eval x) 1 = 0 := by
  have heq : (fun x => (boggioRightPoly k y).eval x) =
      fun x => (boggioLeftPoly k (1 - y)).eval (1 - x) := by
    ext x
    dsimp only [boggioRightPoly]
    simp
  rw [heq, iteratedDeriv_poly_comp_const_sub (boggioLeftPoly k (1 - y)) 1 r 1, sub_self,
    iteratedDeriv_boggioLeftPoly_zero hr (1 - y), mul_zero]

/-- Jump condition at `x = y` between `boggioLeftPoly k y` and `boggioRightPoly k y` for all
derivative orders `r ≤ 2k - 1`. -/
theorem iteratedDeriv_boggioLeft_sub_right_at {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ 2 * k - 1)
    (y : ℝ) :
    iteratedDeriv r (fun x => (boggioLeftPoly k y).eval x) y -
        iteratedDeriv r (fun x => (boggioRightPoly k y).eval x) y =
      if r = 2 * k - 1 then (-1 : ℝ) ^ (k + 1) else 0 := by
  have hdiff : (fun x => (boggioLeftPoly k y).eval x) -
      (fun x => (boggioRightPoly k y).eval x) =
      fun x => ((-1 : ℝ) ^ k / ((2 * k - 1).factorial : ℝ)) * (y - x) ^ (2 * k - 1) := by
    ext x
    simp only [Pi.sub_apply, boggioLeftPoly_eval hk, boggioRightPoly_eval hk]
    exact boggioLeft_sub_swap hk x y
  have h_sub_deriv :
      iteratedDeriv r (fun x => (boggioLeftPoly k y).eval x) y -
        iteratedDeriv r (fun x => (boggioRightPoly k y).eval x) y =
      iteratedDeriv r ((fun x => (boggioLeftPoly k y).eval x) -
        (fun x => (boggioRightPoly k y).eval x)) y :=
    (iteratedDeriv_sub (poly_contDiff (boggioLeftPoly k y) r).contDiffAt
      (poly_contDiff (boggioRightPoly k y) r).contDiffAt).symm
  rw [h_sub_deriv, hdiff]
  have hsmul :
      (fun x => ((-1 : ℝ) ^ k / ((2 * k - 1).factorial : ℝ)) * (y - x) ^ (2 * k - 1)) =
        ((-1 : ℝ) ^ k / ((2 * k - 1).factorial : ℝ)) •
          (fun x => (Polynomial.X ^ (2 * k - 1) : ℝ[X]).eval (y - x)) := by
    ext x
    simp [smul_eq_mul]
  rw [hsmul, iteratedDeriv_const_smul_field,
    iteratedDeriv_poly_comp_const_sub (Polynomial.X ^ (2 * k - 1) : ℝ[X]) y r y, sub_self,
    show (fun t : ℝ => (Polynomial.X ^ (2 * k - 1) : ℝ[X]).eval t) =
      fun t : ℝ => t ^ (2 * k - 1) by ext t; simp,
    iteratedDeriv_pow, smul_eq_mul]
  split_ifs with htop
  · subst htop
    rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
    have hfac_ne : ((2 * k - 1).factorial : ℝ) ≠ 0 := by positivity
    have hodd : (-1 : ℝ) ^ (2 * k - 1) = -1 := by
      rw [neg_one_pow_eq_pow_mod_two, show (2 * k - 1) % 2 = 1 by omega, pow_one]
    rw [hodd, pow_succ]
    field_simp [hfac_ne]
  · have hlt : r < 2 * k - 1 := lt_of_le_of_ne hr htop
    rw [zero_pow (by omega), mul_zero, mul_zero, mul_zero]

private lemma integral_poly_mul_iteratedDeriv {k : ℕ} {w f : ℝ → ℝ}
    (hw : IsPolyharmonicBVP k w f) (P : ℝ[X]) (hdeg : P.natDegree ≤ 2 * k - 1)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    ∫ x in a..b, P.eval x * iteratedDerivWithin (2 * k) w (Icc (0 : ℝ) 1) x =
      ∑ r ∈ Finset.range (2 * k), (-1 : ℝ) ^ r *
        (iteratedDeriv r (fun t => P.eval t) b *
            iteratedDerivWithin (2 * k - 1 - r) w (Icc (0 : ℝ) 1) b -
          iteratedDeriv r (fun t => P.eval t) a *
            iteratedDerivWithin (2 * k - 1 - r) w (Icc (0 : ℝ) 1) a) := by
  have hk1 : 1 ≤ k := hw.hk
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := uIcc_subset_uIcc (mem_uIcc_m ha) (mem_uIcc_m hb)
  have hgen : ∀ m : ℕ, m ≤ 2 * k →
      ∫ x in a..b, P.eval x * iteratedDerivWithin (2 * k) w (Icc (0 : ℝ) 1) x =
        (∑ r ∈ Finset.range m, (-1 : ℝ) ^ r *
          (iteratedDeriv r (fun t => P.eval t) b *
              iteratedDerivWithin (2 * k - 1 - r) w (Icc (0 : ℝ) 1) b -
            iteratedDeriv r (fun t => P.eval t) a *
              iteratedDerivWithin (2 * k - 1 - r) w (Icc (0 : ℝ) 1) a)) +
        (-1 : ℝ) ^ m * ∫ x in a..b,
          iteratedDeriv m (fun t => P.eval t) x *
            iteratedDerivWithin (2 * k - m) w (Icc (0 : ℝ) 1) x := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_le : m ≤ 2 * k := Nat.le_of_succ_le hm
      have h_ih := ih hm_le
      have hj_le : 2 * k - 1 - m ≤ 2 * k - 1 := Nat.sub_le _ _
      have hac_P : AbsolutelyContinuousOnInterval (iteratedDeriv m (fun t => P.eval t)) a b := by
        rw [Polynomial.iteratedDeriv]
        exact (poly_contDiff _ 1).contDiffOn.absolutelyContinuousOnInterval
      have hac_w : AbsolutelyContinuousOnInterval
          (iteratedDerivWithin (2 * k - 1 - m) w (Icc (0 : ℝ) 1)) a b :=
        (hw.absolutelyContinuousOnInterval_iteratedDeriv hj_le).mono hsub
      have hd_P : ∀ᵐ x ∂volume, x ∈ uIoc a b →
          HasDerivAt (iteratedDeriv m (fun t => P.eval t))
            (iteratedDeriv (m + 1) (fun t => P.eval t) x) x := by
        refine Filter.Eventually.of_forall fun x _ => ?_
        rw [Polynomial.iteratedDeriv, Polynomial.iteratedDeriv, Function.iterate_succ_apply']
        exact (Polynomial.derivative^[m] P).hasDerivAt x
      have hd_w : ∀ᵐ x ∂volume, x ∈ uIoc a b →
          HasDerivAt (iteratedDerivWithin (2 * k - 1 - m) w (Icc (0 : ℝ) 1))
            (iteratedDerivWithin (2 * k - m) w (Icc (0 : ℝ) 1) x) x := by
        have hbase := hw.ae_hasDerivAt_iteratedDeriv hj_le
        filter_upwards [hbase] with x hx hmem
        rw [uIoc_of_le hab] at hmem
        have hx01 : x ∈ uIoc (0 : ℝ) 1 := by
          rw [uIoc_of_le zero_le_one_m]
          exact ⟨ha.1.trans_lt hmem.1, hmem.2.trans hb.2⟩
        have heq_ord : 2 * k - 1 - m + 1 = 2 * k - m := by omega
        simpa only [heq_ord] using hx hx01
      have hibp := hac_P.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hac_w hd_P hd_w
      rw [h_ih, Finset.sum_range_succ, hibp]
      have heq_ord2 : 2 * k - (m + 1) = 2 * k - 1 - m := by omega
      rw [heq_ord2, pow_succ]
      ring
  have hfull := hgen (2 * k) le_rfl
  have hzero : ∫ x in a..b, iteratedDeriv (2 * k) (fun t => P.eval t) x *
      iteratedDerivWithin (2 * k - 2 * k) w (Icc (0 : ℝ) 1) x = 0 := by
    have hfn : (fun x => iteratedDeriv (2 * k) (fun t => P.eval t) x *
        iteratedDerivWithin (2 * k - 2 * k) w (Icc (0 : ℝ) 1) x) = fun _ => (0 : ℝ) := by
      ext x
      rw [iteratedDeriv_poly_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)) x, zero_mul]
    rw [hfn, intervalIntegral.integral_zero]
  rw [hzero, mul_zero, add_zero] at hfull
  exact hfull

private lemma boggioGreenKernel_continuous {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    Continuous (fun x => boggioGreenKernel k x y) := by
  have heq : (fun x => boggioGreenKernel k x y) = fun x =>
      if x ≤ y then (boggioLeftPoly k y).eval x else (boggioRightPoly k y).eval x := by
    ext x
    rw [boggioGreenKernel_def]
    split_ifs
    · rw [boggioLeftPoly_eval hk]
    · rw [boggioRightPoly_eval hk]
  rw [heq]
  refine Continuous.if_le (poly_continuous (boggioLeftPoly k y))
    (poly_continuous (boggioRightPoly k y)) continuous_id continuous_const fun x hxy => ?_
  rw [hxy, boggioLeftPoly_eval hk, boggioRightPoly_eval hk]

/-! ### Green representation, Lemma 1, and comparison -/

/-- Exact Green representation for any `IsPolyharmonicBVP k w f`:
`w(y) = ∫_0^1 boggioGreenKernel k x y * f x dx` for all `y ∈ [0, 1]`. -/
theorem polyharmonic_green_repr {k : ℕ} {w f : ℝ → ℝ} (hw : IsPolyharmonicBVP k w f)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    w y = ∫ x in (0 : ℝ)..1, boggioGreenKernel k x y * f x := by
  have hk1 : 1 ≤ k := hw.hk
  have h_all_int : IntervalIntegrable (fun x => boggioGreenKernel k x y * f x) volume 0 1 :=
    hw.f_int.continuousOn_mul (boggioGreenKernel_continuous hk1 y).continuousOn
  have h_prod_int_L : IntervalIntegrable (fun x => boggioGreenKernel k x y * f x) volume 0 y :=
    h_all_int.mono_set (uIcc_subset_uIcc zero_mem_uIcc_m (mem_uIcc_m hy))
  have h_prod_int_R : IntervalIntegrable (fun x => boggioGreenKernel k x y * f x) volume y 1 :=
    h_all_int.mono_set
      (uIcc_subset_uIcc (mem_uIcc_m hy) (mem_uIcc_m (right_mem_Icc.mpr zero_le_one_m)))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals h_prod_int_L h_prod_int_R).symm
  have hL_ode : ∫ x in (0 : ℝ)..y, boggioGreenKernel k x y * f x =
      (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..y,
        (boggioLeftPoly k y).eval x * iteratedDerivWithin (2 * k) w (Icc (0 : ℝ) 1) x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hw.ode, volume.ae_ne 1] with x hx hx1 hmem
    rw [uIoc_of_le hy.1] at hmem
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne (hmem.2.trans hy.2) hx1⟩
    simp only [boggioGreenKernel_def, hmem.2, ↓reduceIte, ← boggioLeftPoly_eval hk1, ← hx hx_oo]
    ring
  have hR_ode : ∫ x in y..1, boggioGreenKernel k x y * f x =
      (-1 : ℝ) ^ k * ∫ x in y..1,
        (boggioRightPoly k y).eval x * iteratedDerivWithin (2 * k) w (Icc (0 : ℝ) 1) x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hw.ode, volume.ae_ne 1] with x hx hx1 hmem
    rw [uIoc_of_le hy.2] at hmem
    have hnot : ¬ (x ≤ y) := not_le.mpr hmem.1
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hy.1.trans_lt hmem.1, lt_of_le_of_ne hmem.2 hx1⟩
    simp only [boggioGreenKernel_def, hnot, ↓reduceIte, ← boggioRightPoly_eval hk1, ← hx hx_oo]
    ring
  have hL_ibp := integral_poly_mul_iteratedDeriv hw (boggioLeftPoly k y)
    (boggioLeftPoly_natDegree_le k y) (left_mem_Icc.mpr zero_le_one_m) hy hy.1
  have hR_ibp := integral_poly_mul_iteratedDeriv hw (boggioRightPoly k y)
    (boggioRightPoly_natDegree_le k y) hy (right_mem_Icc.mpr zero_le_one_m) hy.2
  have hL_zero : ∀ r ∈ Finset.range (2 * k),
      iteratedDeriv r (fun t => (boggioLeftPoly k y).eval t) 0 *
        iteratedDerivWithin (2 * k - 1 - r) w (Icc (0 : ℝ) 1) 0 = 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    by_cases hrk : r < k
    · rw [iteratedDeriv_boggioLeftPoly_zero hrk y, zero_mul]
    · have hbc : 2 * k - 1 - r < k := by omega
      rw [(hw.bc _ hbc).1, mul_zero]
  have hR_one : ∀ r ∈ Finset.range (2 * k),
      iteratedDeriv r (fun t => (boggioRightPoly k y).eval t) 1 *
        iteratedDerivWithin (2 * k - 1 - r) w (Icc (0 : ℝ) 1) 1 = 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    by_cases hrk : r < k
    · rw [iteratedDeriv_boggioRightPoly_one hrk y, zero_mul]
    · have hbc : 2 * k - 1 - r < k := by omega
      rw [(hw.bc _ hbc).2, mul_zero]
  rw [hsplit, hL_ode, hR_ode, hL_ibp, hR_ibp, ← mul_add, ← Finset.sum_add_distrib]
  have hsum_term : ∀ r ∈ Finset.range (2 * k),
      (-1 : ℝ) ^ r *
          (iteratedDeriv r (fun t => (boggioLeftPoly k y).eval t) y *
              iteratedDerivWithin (2 * k - 1 - r) w (Icc (0 : ℝ) 1) y -
            iteratedDeriv r (fun t => (boggioLeftPoly k y).eval t) 0 *
              iteratedDerivWithin (2 * k - 1 - r) w (Icc (0 : ℝ) 1) 0) +
        (-1 : ℝ) ^ r *
          (iteratedDeriv r (fun t => (boggioRightPoly k y).eval t) 1 *
              iteratedDerivWithin (2 * k - 1 - r) w (Icc (0 : ℝ) 1) 1 -
            iteratedDeriv r (fun t => (boggioRightPoly k y).eval t) y *
              iteratedDerivWithin (2 * k - 1 - r) w (Icc (0 : ℝ) 1) y) =
        if r = 2 * k - 1 then (-1 : ℝ) ^ k * w y else 0 := by
    intro r hr
    have hr' : r ∈ Finset.range (2 * k) := hr
    rw [Finset.mem_range] at hr
    rw [hL_zero r hr', hR_one r hr', sub_zero, zero_sub, mul_neg, ← sub_eq_add_neg, ← mul_sub,
      ← sub_mul, iteratedDeriv_boggioLeft_sub_right_at hk1 (by omega) y]
    split_ifs with htop
    · subst htop
      rw [Nat.sub_self, iteratedDerivWithin_zero]
      have hodd1 : (-1 : ℝ) ^ (2 * k - 1) = -1 := by
        rw [neg_one_pow_eq_pow_mod_two, show (2 * k - 1) % 2 = 1 by omega, pow_one]
      rw [hodd1, pow_succ]
      ring
    · ring
  rw [Finset.sum_congr rfl hsum_term, Finset.sum_ite_eq']
  simp only [Finset.mem_range.mpr (by omega : 2 * k - 1 < 2 * k), ↓reduceIte, ← mul_assoc,
    ← mul_pow]
  norm_num

/-- Nonnegativity of `w` on `[0, 1]` whenever `(-1)^k w^{(2k)} = f ≥ 0` a.e. on `(0, 1)`. -/
theorem polyharmonic_nonneg_of_nonneg {k : ℕ} {w f : ℝ → ℝ} (hw : IsPolyharmonicBVP k w f)
    (hf : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ f x) :
    ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ w x := by
  intro y hy
  rw [polyharmonic_green_repr hw hy]
  refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one_m ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hf, volume.ae_ne 0, volume.ae_ne 1] with x hfx hx0 hx1 hmem
  have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hmem.1 hx0.symm, lt_of_le_of_ne hmem.2 hx1⟩
  exact mul_nonneg (boggioGreenKernel_nonneg hw.hk hmem hy) (hfx hx_oo)

/-- The zero function satisfies `IsPolyharmonicBVP k 0 0` for any `k ≥ 1`. -/
theorem isPolyharmonicBVP_zero {k : ℕ} (hk : 1 ≤ k) : IsPolyharmonicBVP k 0 0 :=
  isPolyharmonicBVP_of_contDiffOn hk
    ((continuous_const : Continuous (fun _ => (0 : ℝ))).intervalIntegrable 0 1)
    contDiffOn_const (dirichletBC_zero_fun k) fun _ _ => by simp

/-- Scalar multiple of a polyharmonic BVP solution. -/
theorem IsPolyharmonicBVP.smul {k : ℕ} {w f : ℝ → ℝ} (hw : IsPolyharmonicBVP k w f) (c : ℝ) :
    IsPolyharmonicBVP k (c • w) (c • f) where
  hk := hw.hk
  f_int := hw.f_int.const_mul c
  contDiff := hw.contDiff.const_smul c
  ac_top := by
    have heq : iteratedDerivWithin (2 * k - 1) (c • w) (Icc (0 : ℝ) 1) =
        fun x => c * iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1) x := by
      ext x
      rw [iteratedDerivWithin_const_smul_field, smul_eq_mul]
    rw [heq]
    exact ac_const_mul_m hw.ac_top
  ae_deriv_top := by
    have heq : iteratedDerivWithin (2 * k - 1) (c • w) (Icc (0 : ℝ) 1) =
        fun x => c * iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1) x := by
      ext x
      rw [iteratedDerivWithin_const_smul_field, smul_eq_mul]
    filter_upwards [hw.ae_deriv_top] with x hx hmem
    rw [heq, iteratedDerivWithin_const_smul_field, smul_eq_mul]
    exact (hx hmem).const_mul c
  bc := hw.bc.smul c
  ode := by
    filter_upwards [hw.ode] with x hx hmem
    rw [iteratedDerivWithin_const_smul_field, smul_eq_mul, Pi.smul_apply, smul_eq_mul, ← hx hmem]
    ring

/-- Difference of two polyharmonic BVP solutions. -/
theorem IsPolyharmonicBVP.sub {k : ℕ} {w₁ w₂ f₁ f₂ : ℝ → ℝ}
    (hw₁ : IsPolyharmonicBVP k w₁ f₁) (hw₂ : IsPolyharmonicBVP k w₂ f₂) :
    IsPolyharmonicBVP k (w₁ - w₂) (f₁ - f₂) where
  hk := hw₁.hk
  f_int := hw₁.f_int.sub hw₂.f_int
  contDiff := hw₁.contDiff.sub hw₂.contDiff
  ac_top := by
    have heq : EqOn (iteratedDerivWithin (2 * k - 1) (w₁ - w₂) (Icc (0 : ℝ) 1))
        (iteratedDerivWithin (2 * k - 1) w₁ (Icc (0 : ℝ) 1) -
          iteratedDerivWithin (2 * k - 1) w₂ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := fun x hx =>
      iteratedDerivWithin_Icc_sub le_rfl hw₁.contDiff hw₂.contDiff hx
    have hsub : AbsolutelyContinuousOnInterval
        (iteratedDerivWithin (2 * k - 1) w₁ (Icc (0 : ℝ) 1) -
          iteratedDerivWithin (2 * k - 1) w₂ (Icc (0 : ℝ) 1)) 0 1 :=
      hw₁.ac_top.sub hw₂.ac_top
    exact hsub.congr fun x hx => by
      rw [uIcc_of_le zero_le_one_m] at hx
      exact (heq hx).symm
  ae_deriv_top := by
    have heq_oo : EqOn (iteratedDerivWithin (2 * k - 1) (w₁ - w₂) (Icc (0 : ℝ) 1))
        (fun x => iteratedDerivWithin (2 * k - 1) w₁ (Icc (0 : ℝ) 1) x -
          iteratedDerivWithin (2 * k - 1) w₂ (Icc (0 : ℝ) 1) x) (Ioo (0 : ℝ) 1) := fun x hx =>
      iteratedDerivWithin_Icc_sub le_rfl hw₁.contDiff hw₂.contDiff (Ioo_subset_Icc_self hx)
    filter_upwards [hw₁.ae_deriv_top, hw₂.ae_deriv_top, volume.ae_ne 1] with x hx1 hx2 hne1 hmem
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one_m] at hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne1⟩
    have hd := (hx1 hmem).sub (hx2 hmem)
    have hnhds : (fun y => iteratedDerivWithin (2 * k - 1) w₁ (Icc (0 : ℝ) 1) y -
        iteratedDerivWithin (2 * k - 1) w₂ (Icc (0 : ℝ) 1) y) =ᶠ[𝓝 x]
        iteratedDerivWithin (2 * k - 1) (w₁ - w₂) (Icc (0 : ℝ) 1) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx_oo.1 hx_oo.2) (fun y hy => (heq_oo hy).symm)
    have hd_sub := hd.congr_of_eventuallyEq hnhds.symm
    have h_succ : iteratedDerivWithin (2 * k) (w₁ - w₂) (Icc (0 : ℝ) 1) x =
        iteratedDerivWithin (2 * k) w₁ (Icc (0 : ℝ) 1) x -
          iteratedDerivWithin (2 * k) w₂ (Icc (0 : ℝ) 1) x := by
      have hk1 : 1 ≤ k := hw₁.hk
      have h2k : 2 * k - 1 + 1 = 2 * k := by omega
      conv_lhs => rw [← h2k, iteratedDerivWithin_succ]
      exact hd_sub.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc_zero_one x (Ioo_subset_Icc_self hx_oo))
    rwa [h_succ]
  bc := hw₁.bc.sub hw₂.bc (hw₁.contDiff.of_le (by exact_mod_cast (by omega : k - 1 ≤ 2 * k - 1)))
    (hw₂.contDiff.of_le (by exact_mod_cast (by omega : k - 1 ≤ 2 * k - 1)))
  ode := by
    have heq_oo : EqOn (iteratedDerivWithin (2 * k - 1) (w₁ - w₂) (Icc (0 : ℝ) 1))
        (fun x => iteratedDerivWithin (2 * k - 1) w₁ (Icc (0 : ℝ) 1) x -
          iteratedDerivWithin (2 * k - 1) w₂ (Icc (0 : ℝ) 1) x) (Ioo (0 : ℝ) 1) := fun x hx =>
      iteratedDerivWithin_Icc_sub le_rfl hw₁.contDiff hw₂.contDiff (Ioo_subset_Icc_self hx)
    filter_upwards [hw₁.ae_deriv_top, hw₂.ae_deriv_top, hw₁.ode, hw₂.ode] with
        x hd1 hd2 ho1 ho2 hx_oo
    have hmem : x ∈ uIoc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one_m]
      exact ⟨hx_oo.1, hx_oo.2.le⟩
    have hd := (hd1 hmem).sub (hd2 hmem)
    have hnhds : (fun y => iteratedDerivWithin (2 * k - 1) w₁ (Icc (0 : ℝ) 1) y -
        iteratedDerivWithin (2 * k - 1) w₂ (Icc (0 : ℝ) 1) y) =ᶠ[𝓝 x]
        iteratedDerivWithin (2 * k - 1) (w₁ - w₂) (Icc (0 : ℝ) 1) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx_oo.1 hx_oo.2) (fun y hy => (heq_oo hy).symm)
    have hd_sub := hd.congr_of_eventuallyEq hnhds.symm
    have h_succ : iteratedDerivWithin (2 * k) (w₁ - w₂) (Icc (0 : ℝ) 1) x =
        iteratedDerivWithin (2 * k) w₁ (Icc (0 : ℝ) 1) x -
          iteratedDerivWithin (2 * k) w₂ (Icc (0 : ℝ) 1) x := by
      have hk1 : 1 ≤ k := hw₁.hk
      have h2k : 2 * k - 1 + 1 = 2 * k := by omega
      conv_lhs => rw [← h2k, iteratedDerivWithin_succ]
      exact hd_sub.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc_zero_one x (Ioo_subset_Icc_self hx_oo))
    rw [h_succ, mul_sub, ho1 hx_oo, ho2 hx_oo]
    rfl

/-- Sum of two polyharmonic BVP solutions. -/
theorem IsPolyharmonicBVP.add {k : ℕ} {w₁ w₂ f₁ f₂ : ℝ → ℝ}
    (hw₁ : IsPolyharmonicBVP k w₁ f₁) (hw₂ : IsPolyharmonicBVP k w₂ f₂) :
    IsPolyharmonicBVP k (w₁ + w₂) (f₁ + f₂) := by
  have h1 : w₁ + w₂ = w₁ - ((-1 : ℝ) • w₂) := by
    ext x
    simp [sub_neg_eq_add]
  have h2 : f₁ + f₂ = f₁ - ((-1 : ℝ) • f₂) := by
    ext x
    simp [sub_neg_eq_add]
  rw [h1, h2]
  exact hw₁.sub (hw₂.smul (-1))

/-- Polyharmonic maximum principle: if `w` solves `(-1)^k w^{(2k)} = f` with homogeneous
Dirichlet boundary conditions and `f ≥ 0` a.e. on `(0, 1)`, then either `w > 0` everywhere on
`(0, 1)`, or `w ≡ 0` on `[0, 1]`. -/
theorem lemma1_polyharmonic_pos_or_zero {k : ℕ} {w f : ℝ → ℝ} (hw : IsPolyharmonicBVP k w f)
    (hf : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ f x) :
    (∀ x ∈ Ioo (0 : ℝ) 1, 0 < w x) ∨ EqOn w 0 (Icc (0 : ℝ) 1) := by
  by_cases hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w x
  · exact Or.inl hpos
  · right
    push Not at hpos
    obtain ⟨x₀, hx₀, hx₀_le⟩ := hpos
    have hx₀_ge := polyharmonic_nonneg_of_nonneg hw hf x₀ (Ioo_subset_Icc_self hx₀)
    have hx₀_zero : w x₀ = 0 := le_antisymm hx₀_le hx₀_ge
    rw [polyharmonic_green_repr hw (Ioo_subset_Icc_self hx₀),
      intervalIntegral.integral_of_le zero_le_one_m] at hx₀_zero
    have hg_int : IntegrableOn (fun x => boggioGreenKernel k x x₀ * f x) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_m).mp
        (hw.f_int.continuousOn_mul (boggioGreenKernel_continuous hw.hk x₀).continuousOn)
    have hg_nn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun x => boggioGreenKernel k x x₀ * f x := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hf, volume.ae_ne 1] with x hfx hx1 hmem
      exact mul_nonneg (boggioGreenKernel_nonneg hw.hk ⟨hmem.1.le, hmem.2⟩
        (Ioo_subset_Icc_self hx₀)) (hfx ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩)
    have hae_zero : (fun x => boggioGreenKernel k x x₀ * f x) =ᵐ[volume.restrict (Ioc 0 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hx₀_zero
    have hae_f0 : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → f x = 0 := by
      have hae' := (ae_restrict_iff' measurableSet_Ioc).mp hae_zero
      filter_upwards [hae'] with x hx hx_oo
      have hmul := hx ⟨hx_oo.1, hx_oo.2.le⟩
      exact (mul_eq_zero.mp hmul).resolve_left
        (boggioGreenKernel_pos hw.hk hx_oo hx₀).ne'
    have hw0 : IsPolyharmonicBVP k w 0 :=
      ⟨hw.hk, (continuous_const : Continuous (fun _ => (0 : ℝ))).intervalIntegrable 0 1,
        hw.contDiff, hw.ac_top, hw.ae_deriv_top, hw.bc, by
          filter_upwards [hw.ode, hae_f0] with x hx1 hx2 hx_oo
          exact (hx1 hx_oo).trans (hx2 hx_oo)⟩
    exact isPolyharmonicBVP_unique hw0 (isPolyharmonicBVP_zero hw.hk)

/-- Polyharmonic comparison principle: if `(-1)^k w₁^{(2k)} = f₁ ≤ f₂ = (-1)^k w₂^{(2k)}` a.e.
on `(0, 1)` with `dirichletBC`, then either `w₁ < w₂` everywhere on `(0, 1)` or `w₁ ≡ w₂` on
`[0, 1]`. -/
theorem polyharmonic_comparison {k : ℕ} {w₁ w₂ f₁ f₂ : ℝ → ℝ}
    (hw₁ : IsPolyharmonicBVP k w₁ f₁) (hw₂ : IsPolyharmonicBVP k w₂ f₂)
    (hle : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → f₁ x ≤ f₂ x) :
    (∀ x ∈ Ioo (0 : ℝ) 1, w₁ x < w₂ x) ∨ EqOn w₁ w₂ (Icc (0 : ℝ) 1) := by
  have hsub := hw₂.sub hw₁
  have hnn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ (f₂ - f₁) x := by
    filter_upwards [hle] with x hx hx_oo
    exact sub_nonneg.mpr (hx hx_oo)
  rcases lemma1_polyharmonic_pos_or_zero hsub hnn with hpos | heq
  · exact Or.inl fun x hx => sub_pos.mp (hpos x hx)
  · exact Or.inr fun x hx => (sub_eq_zero.mp (heq hx)).symm

/-- Strict interior positivity when `f ≥ 0` a.e. and `∫_0^1 f > 0`. -/
theorem polyharmonic_pos_of_pos_rhs {k : ℕ} {w f : ℝ → ℝ} (hw : IsPolyharmonicBVP k w f)
    (hf_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ f x)
    (hf_pos : 0 < ∫ x in (0 : ℝ)..1, f x) :
    ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w x := by
  rcases lemma1_polyharmonic_pos_or_zero hw hf_nn with hpos | heq
  · exact hpos
  · exfalso
    have h_int0 : ∫ x in (0 : ℝ)..1, f x = 0 := by
      have h_top_eq : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
          iteratedDerivWithin (2 * k) w (Icc (0 : ℝ) 1) x = 0 := by
        have hk1 : 1 ≤ k := hw.hk
        have hm := iteratedDerivWithin_congr (n := 2 * k - 1) heq
        filter_upwards [volume.ae_ne 0, volume.ae_ne 1] with x _ hx1 hmem
        rw [uIoc_of_le zero_le_one_m] at hmem
        have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩
        have hnhds : iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1) =ᶠ[𝓝 x]
            iteratedDerivWithin (2 * k - 1) 0 (Icc (0 : ℝ) 1) :=
          Filter.eventuallyEq_of_mem (Icc_mem_nhds hx_oo.1 hx_oo.2) hm
        have h2k : 2 * k - 1 + 1 = 2 * k := by omega
        rw [← h2k, iteratedDerivWithin_succ, hnhds.derivWithin_eq_of_nhds,
          ← iteratedDerivWithin_succ, iteratedDerivWithin_const_zero]
      have h_uoc : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → f x = 0 := by
        filter_upwards [hw.ode, h_top_eq, volume.ae_ne 1] with x hode h0 hx1 hmem
        rw [uIoc_of_le zero_le_one_m] at hmem
        have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩
        rw [← hode hx_oo, h0 (by rw [uIoc_of_le zero_le_one_m]; exact hmem), mul_zero]
      rw [intervalIntegral.integral_congr_ae h_uoc, intervalIntegral.integral_zero]
    linarith

end Papers.arxiv_2605_25637
