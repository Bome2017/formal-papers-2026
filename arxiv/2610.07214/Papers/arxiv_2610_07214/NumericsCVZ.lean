module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07214.NumericsBridges
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Cohen--Villegas--Zagier Acceleration for `arXiv:2610.07214`

Internal helper module for `Papers.arxiv_2610_07214.Numerics`, proving the
Cohen--Villegas--Zagier (CVZ) Chebyshev polynomial identity, quotient polynomial recurrence, and
alternating-series approximation error bound for Dirichlet eta (`arXiv:2610.07214`).
-/

namespace Papers.arxiv_2610_07214.NumericsCVZ

public section

/-! ### CVZ Polynomials, Quotient Polynomial, and Integral-Operator Error Bound -/

open Polynomial in
private noncomputable def cvzPolyR (N : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (N + 1),
    Polynomial.C (Nat.choose (2 * N) (2 * k) : ℝ) * (1 - X) ^ (N - k) * (-X) ^ k

open Polynomial in
private lemma cvzPolyR_eq_sum (N : ℕ) :
    cvzPolyR N = ∑ m ∈ Finset.range (N + 1), Polynomial.C (cvzCoeffZ N m : ℝ) * X ^ m := by
  ext m
  simp only [cvzPolyR, finset_sum_coeff]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      (Polynomial.C (Nat.choose (2 * N) (2 * k) : ℝ) * (1 - X) ^ (N - k) * (-X) ^ k).coeff m =
      if k ≤ m then
        (-1 : ℝ) ^ m * (Nat.choose (2 * N) (2 * k) : ℝ) * (Nat.choose (N - k) (m - k) : ℝ)
      else 0 := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rw [mul_assoc, coeff_C_mul]
    have hpow : (1 - X : ℝ[X]) ^ (N - k) * (-X) ^ k =
        ∑ j ∈ Finset.range (N - k + 1),
          Polynomial.C ((Nat.choose (N - k) j : ℝ) * (-1 : ℝ) ^ (j + k)) * X ^ (j + k) := by
      rw [sub_eq_add_neg, add_comm 1 (-X), add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [one_pow, mul_one, show (-X : ℝ[X]) = Polynomial.C (-1 : ℝ) * X by simp,
        mul_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul, Polynomial.C_pow, pow_add]
      ring
    rw [hpow, finset_sum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hkm : k ≤ m
    · by_cases hmN : m ≤ N
      · rw [Finset.sum_eq_single (m - k)
          (fun j _ hj ↦ ite_eq_right fun h ↦ absurd (by omega : j = m - k) hj)
          (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
          ite_eq_left (by omega)]
        simp [hkm, show m - k + k = m by omega]; ring
      · rw [Finset.sum_eq_zero (fun j hj ↦
          ite_eq_right fun h ↦ by have := Finset.mem_range.mp hj; omega)]
        simp [hkm, Nat.choose_eq_zero_of_lt (by omega : N - k < m - k)]
    · rw [Finset.sum_eq_zero (fun j _ ↦ ite_eq_right fun h ↦ by omega)]
      simp [hkm]
  rw [Finset.sum_congr rfl hterm]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hmN : m ≤ N
  · conv_rhs =>
      rw [Finset.sum_eq_single m (fun j _ hj ↦ ite_eq_right (Ne.symm hj))
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), ite_eq_left rfl]
    have hcvz : (cvzCoeffZ N m : ℝ) = (-1 : ℝ) ^ m * ∑ k ∈ Finset.range (min (N + 1) (m + 1)),
        (Nat.choose (2 * N) (2 * k) : ℝ) * (Nat.choose (N - k) (m - k) : ℝ) := by
      change (((-1 : ℤ) ^ m * sumInt
        (fun k ↦ (chooseFast (2 * N) (2 * k) : ℤ) * (chooseFast (N - k) (m - k) : ℤ))
        (min (N + 1) (m + 1)) : ℤ) : ℝ) = _
      simp only [sumInt_eq, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_sum, Int.cast_natCast, chooseFast_eq]
    rw [hcvz, Finset.mul_sum, show min (N + 1) (m + 1) = m + 1 by omega, ← Finset.sum_filter]
    have hfilt : (Finset.range (N + 1)).filter (· ≤ m) = Finset.range (m + 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  · have hL : (∑ k ∈ Finset.range (N + 1),
        if k ≤ m then (-1 : ℝ) ^ m * (Nat.choose (2 * N) (2 * k) : ℝ) *
          (Nat.choose (N - k) (m - k) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkN := Finset.mem_range.mp hk
      split_ifs with hkm
      · simp [Nat.choose_eq_zero_of_lt (by omega : N - k < m - k)]
      · rfl
    have hR : (∑ j ∈ Finset.range (N + 1),
        if m = j then (cvzCoeffZ N j : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        ite_eq_right fun h ↦ by have := Finset.mem_range.mp hj; omega
    rw [hL, hR]

open Polynomial in
private lemma abs_eval_cvzPolyR_le_one (N : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(cvzPolyR N).eval x| ≤ 1 := by
  have ha : √(1 - x) ^ 2 = 1 - x := Real.sq_sqrt (by linarith [hx.2])
  have hb : √x ^ 2 = x := Real.sq_sqrt hx.1
  have hznorm : ∀ sgn : ℂ, sgn ^ 2 = -1 → ‖(√(1 - x) : ℂ) + sgn * (√x : ℂ)‖ = 1 := by
    intro sgn hsgn
    have hsq : ‖(√(1 - x) : ℂ) + sgn * (√x : ℂ)‖ ^ 2 = 1 := by
      have hre : ((√(1 - x) : ℂ) + sgn * (√x : ℂ)).re = √(1 - x) + sgn.re * √x := by simp
      have him : ((√(1 - x) : ℂ) + sgn * (√x : ℂ)).im = sgn.im * √x := by simp
      have hsre : sgn.re ^ 2 - sgn.im ^ 2 = -1 := by
        have := congrArg Complex.re hsgn; simp [sq, Complex.mul_re] at this; linarith
      have hsim : 2 * sgn.re * sgn.im = 0 := by
        have := congrArg Complex.im hsgn; simp [sq, Complex.mul_im] at this; linarith
      have ha' : √(1 - x) * √(1 - x) = 1 - x := Real.mul_self_sqrt (by linarith [hx.2])
      have hb' : √x * √x = x := Real.mul_self_sqrt hx.1
      have hsre' : sgn.re * sgn.re - sgn.im * sgn.im = -1 := by simpa [sq] using hsre
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      rcases mul_eq_zero.mp (by linarith [hsim] : sgn.re * sgn.im = 0) with h0 | h0
      · have him1 : sgn.im * sgn.im = 1 := by nlinarith
        have him_sq : (sgn.im * √x) * (sgn.im * √x) = (sgn.im * sgn.im) * (√x * √x) := by ring
        rw [h0, zero_mul, add_zero, ha', him_sq, him1, one_mul, hb']
        ring
      · have hre_neg : sgn.re * sgn.re = -1 := by nlinarith
        have hsq_nonneg : 0 ≤ sgn.re * sgn.re := mul_self_nonneg sgn.re
        linarith
    nlinarith [norm_nonneg ((√(1 - x) : ℂ) + sgn * (√x : ℂ))]
  let z1 : ℂ := (√(1 - x) : ℂ) + Complex.I * (√x : ℂ)
  let z2 : ℂ := (√(1 - x) : ℂ) + (-Complex.I) * (√x : ℂ)
  have hz1 : ‖z1‖ = 1 := hznorm Complex.I Complex.I_sq
  have hz2 : ‖z2‖ = 1 := hznorm (-Complex.I) (by rw [neg_sq, Complex.I_sq])
  have hpow_sum : z1 ^ (2 * N) + z2 ^ (2 * N) = (2 : ℂ) * (((cvzPolyR N).eval x : ℝ) : ℂ) := by
    dsimp only [z1, z2]
    rw [add_comm (√(1 - x) : ℂ) (Complex.I * (√x : ℂ)),
      add_comm (√(1 - x) : ℂ) ((-Complex.I) * (√x : ℂ)),
      add_pow, add_pow, ← Finset.sum_add_distrib]
    have hpair : ∑ j ∈ Finset.range (2 * N + 1),
        ((Complex.I * (√x : ℂ)) ^ j * (√(1 - x) : ℂ) ^ (2 * N - j) *
          (Nat.choose (2 * N) j : ℂ) +
         ((-Complex.I) * (√x : ℂ)) ^ j * (√(1 - x) : ℂ) ^ (2 * N - j) *
          (Nat.choose (2 * N) j : ℂ)) =
        ∑ j ∈ Finset.range (2 * N + 1),
          if Even j then
            (2 : ℂ) *
              ((Nat.choose (2 * N) j : ℝ) * (1 - x) ^ (N - j / 2) * (-x) ^ (j / 2) : ℝ)
          else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hev : Even (k + k) := ⟨k, rfl⟩
        simp only [hev, ↓reduceIte]
        rw [show (k + k) / 2 = k by omega, show 2 * N - (k + k) = 2 * (N - k) by omega,
          show k + k = 2 * k by omega]
        have ha' : (√(1 - x) : ℂ) ^ (2 * (N - k)) = ((1 - x : ℝ) : ℂ) ^ (N - k) := by
          rw [pow_mul, show (√(1 - x) : ℂ) ^ 2 = ((1 - x : ℝ) : ℂ) by exact_mod_cast ha]
        have hb' : (√x : ℂ) ^ 2 = ((x : ℝ) : ℂ) := by exact_mod_cast hb
        have hi1 : (Complex.I * (√x : ℂ)) ^ (2 * k) = ((-x : ℝ) : ℂ) ^ k := by
          rw [mul_pow, pow_mul, Complex.I_sq, pow_mul, hb']
          push_cast; rw [← mul_pow]; ring_nf
        have hi2 : ((-Complex.I) * (√x : ℂ)) ^ (2 * k) = ((-x : ℝ) : ℂ) ^ k := by
          rw [mul_pow, pow_mul, neg_sq, Complex.I_sq, pow_mul, hb']
          push_cast; rw [← mul_pow]; ring_nf
        rw [ha', hi1, hi2]
        push_cast; ring
      · have hodd : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
        simp only [hodd, ↓reduceIte]
        rw [show (-Complex.I : ℂ) * (√x : ℂ) = -(Complex.I * (√x : ℂ)) by ring,
          Odd.neg_pow ⟨k, rfl⟩]
        ring
    rw [hpair, ← Finset.sum_filter]
    have hbij : ∑ j ∈ (Finset.range (2 * N + 1)).filter Even,
        (2 : ℂ) * ((Nat.choose (2 * N) j : ℝ) * (1 - x) ^ (N - j / 2) * (-x) ^ (j / 2) : ℝ) =
        ∑ k ∈ Finset.range (N + 1),
          (2 : ℂ) * ((Nat.choose (2 * N) (2 * k) : ℝ) * (1 - x) ^ (N - k) * (-x) ^ k : ℝ) := by
      refine Finset.sum_bij (fun j _ ↦ j / 2)
        (fun j hj ↦ Finset.mem_range.mpr
          (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega))
        (fun j₁ hj₁ j₂ hj₂ hab ↦ by
          obtain ⟨k₁, rfl⟩ := even_iff_two_dvd.mp (Finset.mem_filter.mp hj₁).2
          obtain ⟨k₂, rfl⟩ := even_iff_two_dvd.mp (Finset.mem_filter.mp hj₂).2
          omega)
        (fun k hk ↦ ⟨2 * k, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), ⟨k, by omega⟩⟩,
          by omega⟩)
        (fun j hj ↦ by
          obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp (Finset.mem_filter.mp hj).2
          rw [show 2 * k / 2 = k by omega])
    rw [hbij, ← Finset.mul_sum]
    congr 1
    have heval_sum : ∀ (s : Finset ℕ) (g : ℕ → ℝ[X]),
        (∑ k ∈ s, g k).eval x = ∑ k ∈ s, (g k).eval x := by
      classical
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hreal : (cvzPolyR N).eval x =
        ∑ k ∈ Finset.range (N + 1),
          (Nat.choose (2 * N) (2 * k) : ℝ) * (1 - x) ^ (N - k) * (-x) ^ k := by
      rw [cvzPolyR, heval_sum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_neg]
    rw [hreal, Complex.ofReal_sum]
  have hnorm : 2 * |(cvzPolyR N).eval x| ≤ 2 := by
    calc 2 * |(cvzPolyR N).eval x|
        = ‖(2 : ℂ) * (((cvzPolyR N).eval x : ℝ) : ℂ)‖ := by
          rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖z1 ^ (2 * N) + z2 ^ (2 * N)‖ := by rw [hpow_sum]
      _ ≤ ‖z1 ^ (2 * N)‖ + ‖z2 ^ (2 * N)‖ := norm_add_le _ _
      _ = ‖z1‖ ^ (2 * N) + ‖z2‖ ^ (2 * N) := by rw [norm_pow, norm_pow]
      _ = 2 := by rw [hz1, hz2]; norm_num
  linarith

private lemma checkQuotAux_spec (P : ℕ → ℤ) :
    ∀ fuel k : ℕ, ∀ cs : List ℤ,
      checkQuotAux P fuel k cs = true →
      ∀ i : ℕ, i < fuel → i + 1 < cs.length → cs[i]! + cs[i + 1]! = -P (k + i + 1)
  | 0, _, _, _, i, hi, _ => by omega
  | _ + 1, _, [], _, _, _, hlen => by simp at hlen
  | _ + 1, _, [_], _, _, _, hlen => by simp at hlen
  | fuel + 1, k, c1 :: c2 :: rest, h, i, hi, hlen => by
    change (if c1 == -P (k + 1) - c2 then
      checkQuotAux P fuel (k + 1) (c2 :: rest) else false) = true at h
    split_ifs at h with hc
    rcases i with _ | j
    · have hc' : c1 = -P (k + 1) - c2 := beq_iff_eq.mp hc
      have h0 : (c1 :: c2 :: rest)[0]! = c1 := rfl
      have h1 : (c1 :: c2 :: rest)[1]! = c2 := rfl
      rw [h0, h1, hc']; ring
    · have hlen' : j + 1 < (c2 :: rest).length := by simpa using hlen
      have ih := checkQuotAux_spec P fuel (k + 1) (c2 :: rest) h j (by omega) hlen'
      simpa [show k + 1 + j + 1 = k + (j + 1) + 1 by omega] using ih

private lemma checkQuotAux_last (P : ℕ → ℤ) :
    ∀ fuel k : ℕ, ∀ cs : List ℤ,
      checkQuotAux P fuel k cs = true → cs.length ≤ fuel → 0 < cs.length →
      cs[cs.length - 1]! = -P (k + cs.length)
  | 0, _, _, _, hle, hpos => by omega
  | _ + 1, _, [], _, _, hpos => by simp at hpos
  | _ + 1, k, [c], h, _, _ => by
    change (c == -P (k + 1)) = true at h; exact beq_iff_eq.mp h
  | fuel + 1, k, c1 :: c2 :: rest, h, hle, _ => by
    change (if c1 == -P (k + 1) - c2 then
      checkQuotAux P fuel (k + 1) (c2 :: rest) else false) = true at h
    split_ifs at h
    have hle' : (c2 :: rest).length ≤ fuel := by simpa using hle
    have ih := checkQuotAux_last P fuel (k + 1) (c2 :: rest) h hle' (by simp)
    simpa [show k + 1 + (rest.length + 1) = k + (rest.length + 2) by omega] using ih

open Polynomial in
/-- Real quotient polynomial whose coefficients come from `cs`. -/
noncomputable def cvzQuotR (N : ℕ) (cs : List ℤ) : ℝ[X] :=
  ∑ k ∈ Finset.range N, Polynomial.C (cs[k]?.getD 0 : ℝ) * X ^ k

open Polynomial in
lemma cvzQuotR_coeff (N : ℕ) (cs : List ℤ) (i : ℕ) :
    (cvzQuotR N cs).coeff i = if i < N then (cs[i]?.getD 0 : ℝ) else 0 := by
  simp only [cvzQuotR, finset_sum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hi : i < N
  · rw [Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right (Ne.symm hj))
      (fun h ↦ absurd (Finset.mem_range.mpr hi) h), ite_eq_left rfl, ite_eq_left hi]
  · rw [Finset.sum_eq_zero (fun j hj ↦
      ite_eq_right fun h ↦ by have := Finset.mem_range.mp hj; omega), ite_eq_right hi]

open Polynomial in
lemma cvzQuotR_natDegree_lt {N : ℕ} (hN : 0 < N) (cs : List ℤ) :
    (cvzQuotR N cs).natDegree < N := by
  have hle : (cvzQuotR N cs).natDegree ≤ N - 1 :=
    natDegree_finset_sum_le (Finset.range N)
      (fun k ↦ Polynomial.C (cs[k]?.getD 0 : ℝ) * X ^ k) (N - 1) fun k hk ↦
      le_trans (natDegree_C_mul_X_pow_le _ _) (by have := Finset.mem_range.mp hk; omega)
  omega

open Polynomial in
private lemma X_add_one_mul_cvzQuotR (N : ℕ) (hN : 0 < N) (cs : List ℤ)
    (hlen : cs.length = N) (hchk : checkQuotAux (cvzCoeffZ N) N 0 cs = true) :
    (X + 1) * cvzQuotR N cs = Polynomial.C (cvzDenomZ N : ℝ) - cvzPolyR N := by
  let P : ℕ → ℝ := fun m ↦ (cvzCoeffZ N m : ℝ)
  let q : ℕ → ℝ := fun k ↦ (cs[k]?.getD 0 : ℝ)
  have hrel : ∀ k : ℕ, k + 1 < N → q k + q (k + 1) = -P (k + 1) := fun k hk ↦ by
    have h : (cs[k]! : ℝ) + (cs[k + 1]! : ℝ) = -(cvzCoeffZ N (0 + k + 1) : ℝ) := by
      exact_mod_cast checkQuotAux_spec (cvzCoeffZ N) N 0 cs hchk k (by omega) (by omega)
    simpa [q, P, List.getElem!_eq_getElem?_getD] using h
  have hlast : q (N - 1) = -P N := by
    have h : (cs[cs.length - 1]! : ℝ) = -(cvzCoeffZ N (0 + cs.length) : ℝ) := by
      exact_mod_cast checkQuotAux_last (cvzCoeffZ N) N 0 cs hchk (by omega) (by omega)
    simpa [q, P, hlen, List.getElem!_eq_getElem?_getD] using h
  have hq0 : q 0 = (cvzDenomZ N : ℝ) - P 0 := by
    have htele := Finset.sum_range_sub' (fun k ↦ (-1 : ℝ) ^ k * q k) (N - 1)
    have hterm : ∑ k ∈ Finset.range (N - 1),
        ((-1 : ℝ) ^ k * q k - (-1 : ℝ) ^ (k + 1) * q (k + 1)) =
        ∑ k ∈ Finset.range (N - 1), (-1 : ℝ) ^ (k + 1) * P (k + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hr := hrel k (by have := Finset.mem_range.mp hk; omega)
      calc (-1 : ℝ) ^ k * q k - (-1 : ℝ) ^ (k + 1) * q (k + 1)
          = (-1 : ℝ) ^ k * (q k + q (k + 1)) := by ring
        _ = (-1 : ℝ) ^ (k + 1) * P (k + 1) := by rw [hr]; ring
    rw [hterm, pow_zero, one_mul] at htele
    have hlast' : -((-1 : ℝ) ^ (N - 1) * q (N - 1)) = -((-1 : ℝ) ^ N * P N) := by
      rw [hlast, show (-1 : ℝ) ^ N = (-1 : ℝ) ^ ((N - 1) + 1) by congr 1; omega, pow_succ']; ring
    have hdenom : (cvzDenomZ N : ℝ) = P 0 +
        (∑ k ∈ Finset.range (N - 1), (-1 : ℝ) ^ (k + 1) * P (k + 1)) + (-1 : ℝ) ^ N * P N := by
      have hcd : (cvzDenomZ N : ℝ) =
          ∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m * (cvzCoeffZ N m : ℝ) := by
        change ((sumInt (fun m ↦ (-1 : ℤ) ^ m * cvzCoeffZ N m) (N + 1) : ℤ) : ℝ) = _
        simp only [sumInt_eq, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [hcd, Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hN,
        Finset.sum_Ico_eq_sum_range]
      have hshift :
          (∑ x ∈ Finset.range (N - 1), (-1 : ℝ) ^ (1 + x) * (cvzCoeffZ N (1 + x) : ℝ)) =
            ∑ k ∈ Finset.range (N - 1), (-1 : ℝ) ^ (k + 1) * P (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ by simp only [P, add_comm 1 k]
      rw [hshift]
      simp only [P, pow_zero, one_mul]
    linarith
  rw [cvzPolyR_eq_sum]
  ext m
  have hmul_coeff : ((X + 1) * cvzQuotR N cs).coeff m =
      if m = 0 then (cvzQuotR N cs).coeff 0
      else (cvzQuotR N cs).coeff (m - 1) + (cvzQuotR N cs).coeff m := by
    rw [show (X + 1) * cvzQuotR N cs = X * cvzQuotR N cs + cvzQuotR N cs by ring, coeff_add]
    rcases m with _ | k <;> simp [coeff_X_mul]
  have hq_coeff : ∀ i : ℕ, (cvzQuotR N cs).coeff i = if i < N then q i else 0 :=
    cvzQuotR_coeff N cs
  have hrhs_coeff : (Polynomial.C (cvzDenomZ N : ℝ) -
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (P k) * X ^ k).coeff m =
      (if m = 0 then (cvzDenomZ N : ℝ) else 0) - (if m ≤ N then P m else 0) := by
    rw [coeff_sub, coeff_C, finset_sum_coeff]
    congr 1
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm : m ≤ N
    · rw [Finset.sum_eq_single m (fun j _ hj ↦ ite_eq_right (Ne.symm hj))
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), ite_eq_left rfl, ite_eq_left hm]
    · rw [Finset.sum_eq_zero (fun j hj ↦
        ite_eq_right fun h ↦ by have := Finset.mem_range.mp hj; omega), ite_eq_right hm]
  rw [hmul_coeff, hrhs_coeff]
  rcases m with _ | k
  · simp [hq_coeff 0, hN, hq0]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      hq_coeff k, hq_coeff (k + 1), zero_sub]
    by_cases hk1 : k + 1 < N
    · simp [show k < N by omega, hk1, show k + 1 ≤ N by omega, hrel k hk1]
    · by_cases hkN : k + 1 = N
      · have hkeq : k = N - 1 := by omega
        subst hkeq
        have hltN : N - 1 < N := by omega
        have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
        simp [hltN, hN1, hlast]
      · simp [show ¬ (k < N) by omega, hk1, show ¬ (k + 1 ≤ N) by omega]

private noncomputable def T (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, f (t * x)

private lemma abs_T_le {f : ℝ → ℝ} {M : ℝ} (hf : Continuous f)
    (hbound : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f u| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |T f x| ≤ M := by
  calc |∫ t in (0 : ℝ)..1, f (t * x)|
      ≤ ∫ t in (0 : ℝ)..1, |f (t * x)| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _t in (0 : ℝ)..1, M := intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) 0 1) intervalIntegrable_const fun t ht ↦
        hbound (t * x) ⟨mul_nonneg ht.1 hx.1, (mul_le_of_le_one_left hx.1 ht.2).trans hx.2⟩
    _ = M := by simp

private lemma abs_iterate_T_le :
    ∀ s : ℕ, ∀ {f : ℝ → ℝ} {M : ℝ}, Continuous f →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, |f u| ≤ M) →
      Continuous (T^[s] f) ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, |T^[s] f u| ≤ M
  | 0, _, _, hf, hb => ⟨hf, hb⟩
  | s + 1, f, M, hf, hb => by
    obtain ⟨ihc, ihb⟩ := abs_iterate_T_le s hf hb
    rw [Function.iterate_succ_apply']
    refine ⟨?_, fun u hu ↦ abs_T_le ihc ihb hu⟩
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

private lemma continuous_iterate_T :
    ∀ s : ℕ, ∀ {f : ℝ → ℝ}, Continuous f → Continuous (T^[s] f)
  | 0, _, hf => hf
  | s + 1, f, hf => by
    have ih := continuous_iterate_T s hf
    rw [Function.iterate_succ_apply']
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

private lemma iterate_T_add :
    ∀ s : ℕ, ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
      ∀ x : ℝ, T^[s] (fun u ↦ f u + g u) x = T^[s] f x + T^[s] g x
  | 0, _, _, _, _, _ => rfl
  | s + 1, f, g, hf, hg, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      show T^[s] (fun u ↦ f u + g u) = fun u ↦ T^[s] f u + T^[s] g u from
        funext (iterate_T_add s hf hg)]
    exact intervalIntegral.integral_add
      ((continuous_iterate_T s hf).comp (by fun_prop) |>.intervalIntegrable 0 1)
      ((continuous_iterate_T s hg).comp (by fun_prop) |>.intervalIntegrable 0 1)

private lemma iterate_T_smul :
    ∀ s : ℕ, ∀ (c : ℝ) (f : ℝ → ℝ) (x : ℝ), T^[s] (fun u ↦ c * f u) x = c * T^[s] f x
  | 0, _, _, _ => rfl
  | s + 1, c, f, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show T^[s] (fun u ↦ c * f u) = fun u ↦ c * T^[s] f u from funext (iterate_T_smul s c f)]
    exact intervalIntegral.integral_const_mul c _

private lemma iterate_T_finset_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ t, Continuous (f i)) (s : ℕ) (x : ℝ) :
    T^[s] (fun u ↦ ∑ i ∈ t, f i u) x = ∑ i ∈ t, T^[s] (f i) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction s generalizing x with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply',
        show T^[s] (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext ih]
      simp [T]
  | insert a t ha ih =>
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Continuous (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun u ↦ ∑ i ∈ insert a t, f i u) = fun u ↦ f a u + ∑ i ∈ t, f i u from
        funext fun u ↦ Finset.sum_insert ha,
      iterate_T_add s hfa (continuous_finset_sum t f hft) x, ih hft, Finset.sum_insert ha]

private lemma iterate_T_pow :
    ∀ s n : ℕ, ∀ x : ℝ, T^[s] (fun u ↦ u ^ n) x = x ^ n / ((n + 1 : ℝ) ^ s)
  | 0, _, _ => by simp
  | s + 1, n, x => by
    rw [Function.iterate_succ_apply',
      show T^[s] (fun u ↦ u ^ n) = fun u ↦ (((n + 1 : ℝ) ^ s)⁻¹) * u ^ n from
        funext fun u ↦ by rw [iterate_T_pow s n u]; ring,
      T, intervalIntegral.integral_const_mul]
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_mul_const, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, pow_succ]
    field_simp

open Polynomial in
/-- Closed-form iterated integral `\sum_{k=0}^{\deg R} R_k / (k + 1)^s` on `[0, 1]`. -/
noncomputable def iterInt (s : ℕ) (R : ℝ[X]) : ℝ :=
  ∑ k ∈ Finset.range (R.natDegree + 1), R.coeff k / ((k + 1 : ℝ) ^ s)

open Polynomial in
lemma iterInt_eq_sum_of_natDegree_lt {s M : ℕ} {R : ℝ[X]} (hM : R.natDegree < M) :
    iterInt s R = ∑ k ∈ Finset.range M, R.coeff k / ((k + 1 : ℝ) ^ s) := by
  refine Finset.sum_subset (Finset.range_mono hM) fun k _ hk ↦ ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.not_lt.mp (Finset.mem_range.not.mp hk)),
    zero_div]

open Polynomial in
private lemma iterate_T_poly (s : ℕ) (R : ℝ[X]) :
    T^[s] (fun u ↦ R.eval u) 1 = iterInt s R := by
  have hev : (fun u ↦ R.eval u) = fun u ↦ ∑ k ∈ Finset.range (R.natDegree + 1),
      R.coeff k * u ^ k := funext R.eval_eq_sum_range
  rw [hev, iterate_T_finset_sum _ _ (fun _ _ ↦ by fun_prop) s 1]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iterate_T_smul, iterate_T_pow, one_pow, mul_one_div]

lemma abs_etaReal_sub_iterInt_le {N s : ℕ} (hN : 0 < N) (hs : 2 ≤ s) (cs : List ℤ)
    (hlen : cs.length = N) (hchk : checkQuotAux (cvzCoeffZ N) N 0 cs = true) :
    |etaReal s - iterInt s (cvzQuotR N cs) / (cvzDenomZ N : ℝ)| ≤ 1 / (cvzDenomZ N : ℝ) := by
  have hdenom_pos : (0 : ℝ) < (cvzDenomZ N : ℝ) := by
    have h0 : 0 < cvzDenomZ N := by
      have hcd : cvzDenomZ N = ∑ m ∈ Finset.range (N + 1), (-1 : ℤ) ^ m * cvzCoeffZ N m := by
        change sumInt (fun m ↦ (-1 : ℤ) ^ m * cvzCoeffZ N m) (N + 1) = _
        rw [sumInt_eq]
      rw [hcd]
      have hpos : ∀ m ∈ Finset.range (N + 1), (0 : ℤ) ≤ (-1 : ℤ) ^ m * cvzCoeffZ N m := by
        intro m _
        change 0 ≤ (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m * sumInt
          (fun k ↦ (chooseFast (2 * N) (2 * k) : ℤ) * (chooseFast (N - k) (m - k) : ℤ))
          (min (N + 1) (m + 1)))
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
          one_mul, sumInt_eq]
        exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have h0_pos : (1 : ℤ) ≤ (-1 : ℤ) ^ 0 * cvzCoeffZ N 0 := by
        change 1 ≤ (-1 : ℤ) ^ 0 * ((-1 : ℤ) ^ 0 * sumInt
          (fun k ↦ (chooseFast (2 * N) (2 * k) : ℤ) * (chooseFast (N - k) (0 - k) : ℤ))
          (min (N + 1) 1))
        simp [sumInt_eq, chooseFast_eq]
      have := Finset.single_le_sum hpos (Finset.mem_range.mpr (Nat.succ_pos N))
      omega
    exact Int.cast_pos.mpr h0
  set Q := cvzQuotR N cs
  have hpoly := X_add_one_mul_cvzQuotR N hN cs hlen hchk
  let f : ℕ → ℝ → ℝ := fun M u ↦ ∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n * u ^ n
  have hf_id : ∀ M u, (1 + u) * f M u = 1 + (-1 : ℝ) ^ M * u ^ (M + 1) := by
    intro M u
    induction M with
    | zero => simp [f]
    | succ M ih => simp only [f, Finset.sum_range_succ] at ih ⊢; rw [mul_add, ih]; ring
  have hf_bd : ∀ M : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) 1, |f M u| ≤ 1 := by
    intro M u hu
    have hu1 : (0 : ℝ) < 1 + u := by linarith [hu.1]
    have hdiv_eq : |f M u| = |(1 + u) * f M u| / (1 + u) := by
      rw [abs_mul, abs_of_pos hu1, mul_div_cancel_left₀ _ hu1.ne']
    rw [hdiv_eq, hf_id]
    have hpow : u ^ (M + 1) ≤ u := by
      rcases eq_or_lt_of_le hu.1 with rfl | _
      · simp
      · simpa using pow_le_pow_of_le_one hu.1 hu.2 (Nat.succ_pos M)
    calc |1 + (-1 : ℝ) ^ M * u ^ (M + 1)| / (1 + u)
        ≤ (|1| + |(-1 : ℝ) ^ M * u ^ (M + 1)|) / (1 + u) :=
          div_le_div_of_nonneg_right (abs_add_le _ _) hu1.le
      _ = (1 + u ^ (M + 1)) / (1 + u) := by simp [abs_mul, abs_of_nonneg hu.1]
      _ ≤ (1 + u) / (1 + u) := div_le_div_of_nonneg_right (add_le_add le_rfl hpow) hu1.le
      _ = 1 := div_self hu1.ne'
  have hQ_deg : Q.natDegree < N := cvzQuotR_natDegree_lt hN cs
  let CQ : ℝ := ∑ k ∈ Finset.range N, |Q.coeff k|
  have hmain_M : ∀ M : ℕ,
      |(cvzDenomZ N : ℝ) * (∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ s)) -
        iterInt s Q| ≤ 1 + CQ / ((M + 2 : ℝ) ^ s) := by
    intro M
    have heval_eq : (fun u : ℝ ↦ (cvzDenomZ N : ℝ) * f M u - (cvzPolyR N).eval u * f M u) =
        fun u : ℝ ↦ Q.eval u + (-1 : ℝ) ^ M * (Q.eval u * u ^ (M + 1)) := by
      ext u
      have hp := congrArg (Polynomial.eval u) hpoly
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_sub, Polynomial.eval_C] at hp
      calc (cvzDenomZ N : ℝ) * f M u - (cvzPolyR N).eval u * f M u
          = ((cvzDenomZ N : ℝ) - (cvzPolyR N).eval u) * f M u := by ring
        _ = ((u + 1) * Q.eval u) * f M u := by rw [hp]
        _ = Q.eval u * ((1 + u) * f M u) := by ring
        _ = Q.eval u + (-1 : ℝ) ^ M * (Q.eval u * u ^ (M + 1)) := by rw [hf_id]; ring
    have hT_lhs :
        T^[s] (fun u : ℝ ↦ (cvzDenomZ N : ℝ) * f M u - (cvzPolyR N).eval u * f M u) 1 =
        (cvzDenomZ N : ℝ) * (∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ s)) -
          T^[s] (fun u ↦ (cvzPolyR N).eval u * f M u) 1 := by
      have hfun : (fun u : ℝ ↦ (cvzDenomZ N : ℝ) * f M u - (cvzPolyR N).eval u * f M u) =
          fun u ↦ (cvzDenomZ N : ℝ) * f M u + (-(1 : ℝ)) * ((cvzPolyR N).eval u * f M u) :=
        funext fun u ↦ by ring
      rw [hfun, iterate_T_add s (by fun_prop) (by fun_prop) 1, iterate_T_smul, iterate_T_smul]
      have hf_sum : T^[s] (f M) 1 = ∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n / ((n +
        1 : ℝ) ^ s) := by
        rw [iterate_T_finset_sum _ _ (fun _ _ ↦ by fun_prop) s 1]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [iterate_T_smul, iterate_T_pow, one_pow,
          mul_one_div]
      rw [hf_sum]; ring
    have hT_rhs : T^[s] (fun u ↦ Q.eval u + (-1 : ℝ) ^ M * (Q.eval u * u ^ (M + 1))) 1 =
        iterInt s Q + (-1 : ℝ) ^ M * T^[s] (fun u ↦ Q.eval u * u ^ (M + 1)) 1 := by
      rw [iterate_T_add s (by fun_prop) (by fun_prop) 1, iterate_T_smul, iterate_T_poly]
    have hT_eq : (cvzDenomZ N : ℝ) *
      (∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ s)) -
        iterInt s Q =
        T^[s] (fun u ↦ (cvzPolyR N).eval u * f M u) 1 +
          (-1 : ℝ) ^ M * T^[s] (fun u ↦ Q.eval u * u ^ (M + 1)) 1 := by
      have h := congrArg (fun g : ℝ → ℝ ↦ T^[s] g 1) heval_eq
      rw [hT_lhs, hT_rhs] at h; linarith
    have hb1 : |T^[s] (fun u ↦ (cvzPolyR N).eval u * f M u) 1| ≤ 1 := by
      refine (abs_iterate_T_le s (by fun_prop) fun u hu ↦ ?_).2 1 ⟨zero_le_one, le_rfl⟩
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (abs_eval_cvzPolyR_le_one N hu)).trans (hf_bd M u hu)
    have hb2 : |T^[s] (fun u ↦ Q.eval u * u ^ (M + 1)) 1| ≤ CQ / ((M + 2 : ℝ) ^ s) := by
      have hQ_exp : (fun u : ℝ ↦ Q.eval u * u ^ (M + 1)) =
          fun u ↦ ∑ k ∈ Finset.range N, Q.coeff k * u ^ (k + M + 1) := by
        ext u
        have h1 : Q.eval u = ∑ k ∈ Finset.range N, Q.coeff k * u ^ k := by
          rw [Q.eval_eq_sum_range]
          refine Finset.sum_subset (Finset.range_mono hQ_deg) fun k _ hk ↦ ?_
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (Nat.not_lt.mp (Finset.mem_range.not.mp hk)), zero_mul]
        rw [h1, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hQ_exp, iterate_T_finset_sum _ _ (fun _ _ ↦ by fun_prop) s 1]
      calc |∑ k ∈ Finset.range N, T^[s] (fun u ↦ Q.coeff k * u ^ (k + M + 1)) 1|
          ≤ ∑ k ∈ Finset.range N, |T^[s] (fun u ↦ Q.coeff k * u ^ (k + M + 1)) 1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, |Q.coeff k| / ((M + 2 : ℝ) ^ s) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [iterate_T_smul, iterate_T_pow, one_pow, mul_one_div, abs_div,
              abs_of_pos (by positivity : (0 : ℝ) < ((k + M + 1 : ℕ) + 1 : ℝ) ^ s)]
            have hle_exp : M + 2 ≤ (k + M + 1) + 1 := by omega
            have hle_r : (M + 2 : ℝ) ≤ ((k + M + 1 : ℕ) + 1 : ℝ) := by exact_mod_cast hle_exp
            exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
              (pow_le_pow_left₀ (by positivity) hle_r s)
        _ = CQ / ((M + 2 : ℝ) ^ s) := by rw [← Finset.sum_div]
    rw [hT_eq]
    calc |T^[s] (fun u ↦ (cvzPolyR N).eval u * f M u) 1 +
            (-1 : ℝ) ^ M * T^[s] (fun u ↦ Q.eval u * u ^ (M + 1)) 1|
        ≤ |T^[s] (fun u ↦ (cvzPolyR N).eval u * f M u) 1| +
            |(-1 : ℝ) ^ M * T^[s] (fun u ↦ Q.eval u * u ^ (M + 1)) 1| := abs_add_le _ _
      _ = |T^[s] (fun u ↦ (cvzPolyR N).eval u * f M u) 1| +
            |T^[s] (fun u ↦ Q.eval u * u ^ (M + 1)) 1| := by simp [abs_mul]
      _ ≤ 1 + CQ / ((M + 2 : ℝ) ^ s) := add_le_add hb1 hb2
  have hlim_lhs : Filter.Tendsto
      (fun M : ℕ ↦ |(cvzDenomZ N : ℝ) *
        (∑ n ∈ Finset.range (M + 1), (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ s)) - iterInt s Q|)
      Filter.atTop (nhds |(cvzDenomZ N : ℝ) * etaReal s - iterInt s Q|) :=
    ((tendsto_const_nhds.mul ((summable_etaReal hs).hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1))).sub_const _).abs
  have hlim_rhs : Filter.Tendsto (fun M : ℕ ↦ 1 + CQ / ((M + 2 : ℝ) ^ s))
      Filter.atTop (nhds (1 + 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (Filter.tendsto_pow_atTop (by omega : s ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
  have hle : |(cvzDenomZ N : ℝ) * etaReal s - iterInt s Q| ≤ 1 := by
    simpa using le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Filter.Eventually.of_forall hmain_M)
  rw [show etaReal s - iterInt s Q / (cvzDenomZ N : ℝ) =
      ((cvzDenomZ N : ℝ) * etaReal s - iterInt s Q) / (cvzDenomZ N : ℝ) by field_simp,
    abs_div, abs_of_pos hdenom_pos]
  exact div_le_div_of_nonneg_right hle hdenom_pos.le

end

end Papers.arxiv_2610_07214.NumericsCVZ
