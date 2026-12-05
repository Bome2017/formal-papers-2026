module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Pietro Antonio Grassi, Helmuth
   Robert Malonek, "Arithmetic triangular structures in the transfer-matrix of finite
   Kronig-Penney models", arXiv:2609.08523 (v1), https://arxiv.org/abs/2609.08523v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2609_08523.GeneratingFunction
public import TauCeti.RingTheory.MvPolynomial.Finrank

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hypercomplex Appell Generated Numbers and Triangular Arrays (Section 4 & Appendices A–B)

This module formalizes the combinatorial and triangular-array results of Aceto–Grassi–Malonek
(`arXiv:2609.08523v1`):
* The Chu–Vandermonde convolution identity `(a + b)_k = ∑_{s=0}^k C(k, s) (a)_{k-s} (b)_s`
  for the ascending Pochhammer symbol `(a)_s` (Appendix A, Eq. 20).
* The Hypercomplex Appell Generated Numbers (HAGN)
  `T_s^k(m) = C(k, s) ((m+1)/2)_{k-s} ((m-1)/2)_s / (m)_k` (Appendix A, Eq. 24; Appendix B,
  Eq. 26), their partition-of-unity property `∑_{s=0}^k T_s^k(m) = 1` (Appendix B, Eq. 28),
  and their complex specialization `T_0^k(1) = 1`, `T_s^k(1) = 0` for `1 ≤ s ≤ k` (Appendix B).
* The Pochhammer-to-binomial identity `(m)_k / k! = C(m + k - 1, k) = dim 𝓗_k(ℝ^m)` (Appendix B,
  Eq. 29).
* The odd-parameter formula `T_s^k(2n + 1)` and Scaled HAGN (SHAGN) integer triangles
  `C(k + 2n, 2n) T_s^k(2n + 1) = C(n + k - s, n) C(n + s - 1, n - 1)` (Appendix B, Eqs. 30–32),
  the SHAGN reformulation of `M_{11}^{(N)}` (Section 4, Remark 1, Eqs. 18–19), Table 1 entries,
  and the submultinomial index correspondence `2 ≤ m ≤ ⌊N/2⌋ + 1` with Figueroa–Gonzalez–
  Salinas-Arizmendi (2025).
-/

namespace Papers.arxiv_2609_08523

@[expose] public section

section PochhammerAndVandermonde

/-- Chu–Vandermonde convolution identity for the ascending Pochhammer symbol (Appendix A, Eq. 20):
for any elements `a, b` of a commutative ring `R` and any `k : ℕ`,
`(a + b)_k = ∑_{s=0}^k C(k, s) (a)_{k-s} (b)_s`. -/
theorem ascPochhammer_add_eval {R : Type*} [CommRing R] (a b : R) (k : ℕ) :
    (ascPochhammer R k).eval (a + b) =
      ∑ s ∈ Finset.range (k + 1),
        ((k.choose s : ℕ) : R) * (ascPochhammer R (k - s)).eval a *
          (ascPochhammer R s).eval b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Finset.sum_mul]
    have hsplit :
        ∑ s ∈ Finset.range (k + 1),
          ((k.choose s : ℕ) : R) * (ascPochhammer R (k - s)).eval a *
            (ascPochhammer R s).eval b * (a + b + (k : R)) =
        (∑ s ∈ Finset.range (k + 1),
          ((k.choose s : ℕ) : R) * (ascPochhammer R (k + 1 - s)).eval a *
            (ascPochhammer R s).eval b) +
        (∑ s ∈ Finset.range (k + 1),
          ((k.choose s : ℕ) : R) * (ascPochhammer R (k - s)).eval a *
            (ascPochhammer R (s + 1)).eval b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hsub : k + 1 - s = (k - s) + 1 := by omega
      have hcast : ((k - s : ℕ) : R) + (s : R) = (k : R) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hsk]
      rw [hsub, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      linear_combination
        -(((k.choose s : ℕ) : R) * (ascPochhammer R (k - s)).eval a *
          (ascPochhammer R s).eval b * hcast)
    rw [hsplit]
    have hfirst :
        ∑ s ∈ Finset.range (k + 1),
          ((k.choose s : ℕ) : R) * (ascPochhammer R (k + 1 - s)).eval a *
            (ascPochhammer R s).eval b =
        (ascPochhammer R (k + 1)).eval a +
          ∑ s ∈ Finset.range k,
            ((k.choose (s + 1) : ℕ) : R) * (ascPochhammer R (k - s)).eval a *
              (ascPochhammer R (s + 1)).eval b := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, ascPochhammer_zero,
        Polynomial.eval_one, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsub : k + 1 - (s + 1) = k - s := by omega
      rw [hsub]
    have hlast :
        ∑ s ∈ Finset.range (k + 1),
          ((k.choose s : ℕ) : R) * (ascPochhammer R (k - s)).eval a *
            (ascPochhammer R (s + 1)).eval b =
        (∑ s ∈ Finset.range k,
          ((k.choose s : ℕ) : R) * (ascPochhammer R (k - s)).eval a *
            (ascPochhammer R (s + 1)).eval b) +
          (ascPochhammer R (k + 1)).eval b := by
      rw [Finset.sum_range_succ]
      simp
    have hrhs :
        ∑ s ∈ Finset.range (k + 2),
          (((k + 1).choose s : ℕ) : R) * (ascPochhammer R (k + 1 - s)).eval a *
            (ascPochhammer R s).eval b =
        (ascPochhammer R (k + 1)).eval a +
          (∑ s ∈ Finset.range k,
            (((k + 1).choose (s + 1) : ℕ) : R) * (ascPochhammer R (k - s)).eval a *
              (ascPochhammer R (s + 1)).eval b) +
          (ascPochhammer R (k + 1)).eval b := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, ascPochhammer_zero,
        Polynomial.eval_one, mul_one, Nat.sub_self, Nat.choose_self]
      rw [add_comm ((ascPochhammer R (k + 1)).eval a)]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hsub : k + 1 - (s + 1) = k - s := by omega
      rw [hsub]
    rw [hfirst, hlast, hrhs]
    have hsum_pas :
        (∑ s ∈ Finset.range k,
          ((k.choose (s + 1) : ℕ) : R) * (ascPochhammer R (k - s)).eval a *
            (ascPochhammer R (s + 1)).eval b) +
        (∑ s ∈ Finset.range k,
          ((k.choose s : ℕ) : R) * (ascPochhammer R (k - s)).eval a *
            (ascPochhammer R (s + 1)).eval b) =
        ∑ s ∈ Finset.range k,
          (((k + 1).choose (s + 1) : ℕ) : R) * (ascPochhammer R (k - s)).eval a *
            (ascPochhammer R (s + 1)).eval b := by
      rw [← Finset.sum_add_distrib (M := R)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    linear_combination hsum_pas

/-- Pochhammer-to-binomial identity for positive integers `m ≥ 1` and `k ≥ 0` (Appendix B,
Eq. 29): `(m)_k = k! * C(m + k - 1, k)`. -/
theorem ascPochhammer_nat_eq_factorial_mul_choose {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (ascPochhammer ℚ k).eval (m : ℚ) =
      (k.factorial : ℚ) * (((m + k - 1).choose k : ℕ) : ℚ) := by
  rcases m with _ | m
  · omega
  · have hnat : (ascPochhammer ℕ k).eval (m + 1) = k.factorial * (m + 1 + k - 1).choose k := by
      rw [ascPochhammer_nat_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hcast := congrArg (fun n : ℕ ↦ (n : ℚ)) hnat
    simpa [ascPochhammer_eval_cast] using hcast

/-- Divided Pochhammer identity (Appendix B, Eq. 29): for `m ≥ 1` and `k ≥ 0`,
`(m)_k / k! = C(m + k - 1, k)`. -/
theorem ascPochhammer_div_factorial {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (ascPochhammer ℚ k).eval (m : ℚ) / (k.factorial : ℚ) =
      (((m + k - 1).choose k : ℕ) : ℚ) := by
  have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [ascPochhammer_nat_eq_factorial_mul_choose hm k, mul_div_cancel_left₀ _ hfac]

/-- Combinatorial interpretation of `(m)_k / k!` as the dimension of the space `𝓗_k(ℝ^m)` of
homogeneous polynomials of degree `k` in `m` variables (Appendix B, line 852):
`dim_ℝ 𝓗_k(ℝ^m) = C(m + k - 1, k) = (m)_k / k!`. -/
theorem finrank_homogeneousSubmodule_eq_ascPochhammer_div_factorial {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ((Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin m) ℝ k) : ℕ) : ℚ) =
      (ascPochhammer ℚ k).eval (m : ℚ) / (k.factorial : ℚ) := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose (Fin m) ℝ k, Fintype.card_fin,
    Nat.multichoose_eq, ascPochhammer_div_factorial hm k]

end PochhammerAndVandermonde

section HypercomplexAppellGeneratedNumbers

/-- Hypercomplex Appell Generated Numbers (HAGN) `T_s^k(m)` (Appendix A, Eq. 24; Appendix B,
Eq. 26):
`T_s^k(m) = C(k, s) * ((m + 1)/2)_{k - s} * ((m - 1)/2)_s / (m)_k`. -/
noncomputable def hagn (m k s : ℕ) : ℚ :=
  ((k.choose s : ℕ) : ℚ) *
    ((ascPochhammer ℚ (k - s)).eval (((m : ℚ) + 1) / 2) *
      (ascPochhammer ℚ s).eval (((m : ℚ) - 1) / 2)) /
    (ascPochhammer ℚ k).eval (m : ℚ)

/-- Defining equation for `hagn m k s` (`T_s^k(m)`). -/
theorem hagn_def (m k s : ℕ) :
    hagn m k s =
      ((k.choose s : ℕ) : ℚ) *
        ((ascPochhammer ℚ (k - s)).eval (((m : ℚ) + 1) / 2) *
          (ascPochhammer ℚ s).eval (((m : ℚ) - 1) / 2)) /
        (ascPochhammer ℚ k).eval (m : ℚ) :=
  rfl

/-- Partition-of-unity property of the HAGN coefficients (Appendix B, Eq. 28):
for every `m ≥ 1` and `k ≥ 0`, `∑_{s=0}^k T_s^k(m) = 1`. -/
theorem sum_hagn_eq_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1), hagn m k s = 1 := by
  have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  have hden : (ascPochhammer ℚ k).eval (m : ℚ) ≠ 0 :=
    ne_of_gt (ascPochhammer_pos k (m : ℚ) hmpos)
  dsimp only [hagn]
  conv_lhs =>
    arg 2
    ext s
    rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_eq_one₀ hden]
  have hsum :
      ∑ s ∈ Finset.range (k + 1),
        ((k.choose s : ℕ) : ℚ) *
          ((ascPochhammer ℚ (k - s)).eval (((m : ℚ) + 1) / 2) *
            (ascPochhammer ℚ s).eval (((m : ℚ) - 1) / 2)) =
      ∑ s ∈ Finset.range (k + 1),
        ((k.choose s : ℕ) : ℚ) *
          (ascPochhammer ℚ (k - s)).eval (((m : ℚ) + 1) / 2) *
          (ascPochhammer ℚ s).eval (((m : ℚ) - 1) / 2) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hsum, ← ascPochhammer_add_eval]
  have hadd : ((m : ℚ) + 1) / 2 + ((m : ℚ) - 1) / 2 = (m : ℚ) := by ring
  rw [hadd]

/-- Complex specialization `m = 1` at `s = 0` (Appendix B, line 823): `T_0^k(1) = 1`. -/
theorem hagn_one_zero (k : ℕ) : hagn 1 k 0 = 1 := by
  dsimp only [hagn]
  have hhalf : ((1 : ℚ) + 1) / 2 = 1 := by norm_num
  simp [hhalf, Nat.factorial_ne_zero]

/-- Complex specialization `m = 1` for `s ≥ 1` (Appendix B, line 825): `T_s^k(1) = 0`. -/
theorem hagn_one_of_pos (k : ℕ) {s : ℕ} (hs : 1 ≤ s) : hagn 1 k s = 0 := by
  dsimp only [hagn]
  have hsne : s ≠ 0 := by omega
  simp [hsne]

/-- Explicit binomial-ratio formula for HAGN at odd parameters `m = 2n + 1` with `n ≥ 1` and
`s ≤ k` (Appendix B, Eq. 30):
`T_s^k(2n + 1) = C(n + k - s, n) * C(n + s - 1, n - 1) / C(k + 2n, 2n)`. -/
theorem hagn_odd {n k s : ℕ} (hn : 1 ≤ n) (hsk : s ≤ k) :
    hagn (2 * n + 1) k s =
      ((((n + k - s).choose n * (n + s - 1).choose (n - 1) : ℕ) : ℚ)) /
        (((k + 2 * n).choose (2 * n) : ℕ) : ℚ) := by
  dsimp only [hagn]
  have ha : (((2 * n + 1 : ℕ) : ℚ) + 1) / 2 = ((n + 1 : ℕ) : ℚ) := by push_cast; ring
  have hb : (((2 * n + 1 : ℕ) : ℚ) - 1) / 2 = (n : ℚ) := by push_cast; ring
  rw [ha, hb, ascPochhammer_nat_eq_factorial_mul_choose (by omega) (k - s),
    ascPochhammer_nat_eq_factorial_mul_choose hn s,
    ascPochhammer_nat_eq_factorial_mul_choose (by omega) k]
  have hch1 : (n + 1 + (k - s) - 1).choose (k - s) = (n + k - s).choose n := by
    have e1 : n + 1 + (k - s) - 1 = n + k - s := by omega
    have e2 : n + k - s - (k - s) = n := by omega
    rw [e1, ← Nat.choose_symm (by omega : k - s ≤ n + k - s), e2]
  have hch2 : (n + s - 1).choose s = (n + s - 1).choose (n - 1) := by
    have e1 : n + s - 1 - s = n - 1 := by omega
    rw [← Nat.choose_symm (by omega : s ≤ n + s - 1), e1]
  have hch3 : (2 * n + 1 + k - 1).choose k = (k + 2 * n).choose (2 * n) := by
    have e1 : 2 * n + 1 + k - 1 = k + 2 * n := by omega
    have e2 : k + 2 * n - k = 2 * n := by omega
    rw [e1, ← Nat.choose_symm (by omega : k ≤ k + 2 * n), e2]
  rw [hch1, hch2, hch3]
  have hchoose_fac :
      ((k.choose s : ℕ) : ℚ) * (((k - s).factorial : ℚ) * (s.factorial : ℚ)) =
        (k.factorial : ℚ) := by
    have hnat : k.choose s * s.factorial * (k - s).factorial = k.factorial :=
      Nat.choose_mul_factorial_mul_factorial hsk
    have hcast := congrArg (fun m : ℕ ↦ (m : ℚ)) hnat
    push_cast at hcast
    linear_combination hcast
  have hkfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hden_ne : (((k + 2 * n).choose (2 * n) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [Nat.cast_mul, div_eq_div_iff (mul_ne_zero hkfac hden_ne) hden_ne]
  calc
    ((k.choose s : ℕ) : ℚ) *
        (((k - s).factorial : ℚ) * (((n + k - s).choose n : ℕ) : ℚ) *
          ((s.factorial : ℚ) * (((n + s - 1).choose (n - 1) : ℕ) : ℚ))) *
        (((k + 2 * n).choose (2 * n) : ℕ) : ℚ)
      = (((k.choose s : ℕ) : ℚ) * (((k - s).factorial : ℚ) * (s.factorial : ℚ))) *
          (((n + k - s).choose n : ℕ) : ℚ) *
          (((n + s - 1).choose (n - 1) : ℕ) : ℚ) *
          (((k + 2 * n).choose (2 * n) : ℕ) : ℚ) := by ring
    _ = (((n + k - s).choose n : ℕ) : ℚ) * (((n + s - 1).choose (n - 1) : ℕ) : ℚ) *
          ((k.factorial : ℚ) * (((k + 2 * n).choose (2 * n) : ℕ) : ℚ)) := by
          rw [hchoose_fac]
          ring

/-- Scaled Hypercomplex Appell Generated Numbers (SHAGN) for odd parameters `m = 2n + 1`
(Appendix B, Eq. 31): multiplying `T_s^k(2n + 1)` by `C(k + 2n, 2n)` yields an integer:
`C(k + 2n, 2n) * T_s^k(2n + 1) = C(n + k - s, n) * C(n + s - 1, n - 1)`. -/
theorem shagn_odd {n k s : ℕ} (hn : 1 ≤ n) (hsk : s ≤ k) :
    (((k + 2 * n).choose (2 * n) : ℕ) : ℚ) * hagn (2 * n + 1) k s =
      ((((n + k - s).choose n * (n + s - 1).choose (n - 1) : ℕ) : ℚ)) := by
  have hden_ne : (((k + 2 * n).choose (2 * n) : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hagn_odd hn hsk, mul_div_cancel₀ _ hden_ne]

/-- SHAGN identity at `k = N - 2n` (Section 4, Eq. 18; Appendix B, Eq. 32):
`C(N, 2n) * T_s^{N - 2n}(2n + 1) = C(N - n - s, n) * C(n + s - 1, n - 1)`. -/
theorem shagn_N {N n s : ℕ} (hn : 1 ≤ n) (hNn : 2 * n ≤ N) (hs : s ≤ N - 2 * n) :
    (((N.choose (2 * n) : ℕ) : ℚ)) * hagn (2 * n + 1) (N - 2 * n) s =
      ((((N - n - s).choose n * (n + s - 1).choose (n - 1) : ℕ) : ℚ)) := by
  have h1 : N - 2 * n + 2 * n = N := Nat.sub_add_cancel hNn
  have h2 : n + (N - 2 * n) - s = N - n - s := by omega
  have h := shagn_odd (k := N - 2 * n) hn hs
  rwa [h1, h2] at h

/-- Triangular-array representation of `M_{11}^{(N)}` in terms of the integer-valued SHAGN
arrays `C(N, 2n) T_s^{N - 2n}(2n + 1)` (Section 4, Remark 1, Eq. 19): for `N ≥ 2` and any
`ℚ`-algebra `A`,
`M_{11}^{(N)} = α^N + ∑_{n=1}^{⌊N/2⌋} (-1)^n ∑_{s=0}^{N-2n} C(N, 2n) T_s^{N-2n}(2n+1)`
`α^{N-2n-s} β^s`. -/
theorem transferMatrixEntry11_bivariate_shagn {A : Type*} [CommRing A] [Algebra ℚ A] (α β : A)
    {N : ℕ} (hN : 2 ≤ N) :
    transferMatrixEntry11 α β N =
      α ^ N + ∑ n ∈ Finset.Icc 1 (N / 2), (-1 : A) ^ n *
        ∑ s ∈ Finset.range (N - 2 * n + 1),
          algebraMap ℚ A ((((N.choose (2 * n) : ℕ) : ℚ)) * hagn (2 * n + 1) (N - 2 * n) s) *
            α ^ (N - 2 * n - s) * β ^ s := by
  rw [transferMatrixEntry11_bivariate α β hN]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn2 : n ≤ N / 2 := (Finset.mem_Icc.mp hn).2
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsle : s ≤ N - 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [shagn_N hn1 (by omega) hsle, Nat.cast_mul, map_mul, map_natCast, map_natCast]

/-- Table 1 entries for `n = 1` (`m = 3`, OEIS A004736):
`C(k + 2, 2) * T_s^k(3) = k + 1 - s`. -/
theorem table1_row_n1 {k s : ℕ} (hsk : s ≤ k) :
    (((k + 2).choose 2 : ℕ) : ℚ) * hagn 3 k s = ((k + 1 - s : ℕ) : ℚ) := by
  have h := shagn_odd (n := 1) (k := k) (s := s) le_rfl hsk
  simpa [Nat.choose_one_right, add_comm 1 k] using h

/-- Table 1 sample entries for `n = 2` (`m = 5`, OEIS A104633) and
`n = 3` (`m = 7`, OEIS A103252). -/
theorem table1_sample_entries :
    (((3 + 2).choose 2 : ℕ) : ℚ) * hagn 3 3 1 = 3 ∧
      (((2 + 4).choose 4 : ℕ) : ℚ) * hagn 5 2 1 = 6 ∧
      (((2 + 6).choose 6 : ℕ) : ℚ) * hagn 7 2 1 = 12 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [table1_row_n1 (by omega)]
    norm_num
  · rw [shagn_odd (n := 2) (k := 2) (s := 1) (by omega) (by omega)]
    norm_num
  · rw [shagn_odd (n := 3) (k := 2) (s := 1) (by omega) (by omega)]
    norm_num

/-- Submultinomial polynomial
`P_m^g(α, β) = ∑_{k=0}^g C(m - 1 + g - k, m - 1) C(m - 2 + k, m - 2) α^{g - k} β^k`
from Figueroa–Gonzalez–Salinas-Arizmendi (2025, Eqs. 27–28) for `m ≥ 2`. -/
def submultinomialPoly {R : Type*} [CommRing R] (m g : ℕ) (α β : R) : R :=
  ∑ k ∈ Finset.range (g + 1),
    (((m - 1 + g - k).choose (m - 1) : ℕ) : R) *
      (((m - 2 + k).choose (m - 2) : ℕ) : R) *
      α ^ (g - k) * β ^ k

/-- Exact index-relabeling correspondence with Figueroa–Gonzalez–Salinas-Arizmendi (2025,
Eqs. 27–29; Section 4, lines 542–585): under `m = n + 1` and `g = N - 2n`, the `n`-th inner sum
in Proposition 3 equals `P_{n+1}^{N-2n}(α, β)`, and the outer index `1 ≤ n ≤ ⌊N/2⌋` ranges over
`2 ≤ m ≤ ⌊N/2⌋ + 1` (excluding `m = 1`, which corresponds to the leading term `α^N`). -/
theorem transferMatrixEntry11_submultinomial {R : Type*} [CommRing R] (α β : R)
    {N : ℕ} (hN : 2 ≤ N) :
    transferMatrixEntry11 α β N =
      α ^ N + ∑ m ∈ Finset.Icc 2 (N / 2 + 1),
        (-1 : R) ^ (m - 1) * submultinomialPoly m (N - 2 * (m - 1)) α β := by
  rw [transferMatrixEntry11_bivariate α β hN]
  congr 1
  have hIcc1 : Finset.Icc 1 (N / 2) = Finset.Ico 1 (N / 2 + 1) := rfl
  have hIcc2 : Finset.Icc 2 (N / 2 + 1) = Finset.Ico 2 (N / 2 + 2) := rfl
  rw [hIcc1, hIcc2,
    ← Finset.sum_Ico_add' (fun m ↦ (-1 : R) ^ (m - 1) * submultinomialPoly m (N - 2 * (m - 1)) α β)
      1 (N / 2 + 1) 1]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
  have hn2 : n ≤ N / 2 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hsub]
  congr 1
  dsimp only [submultinomialPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have e1 : n + 1 - 1 + (N - 2 * n) - k = N - n - k := by omega
  have e2 : n + 1 - 2 + k = n + k - 1 := by omega
  have e3 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have e4 : n + 1 - 2 = n - 1 := by omega
  rw [e1, e2, e3, e4]

end HypercomplexAppellGeneratedNumbers

end

end Papers.arxiv_2609_08523
