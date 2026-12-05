module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anier Soria-Lorente and Junior Michel,
   "Mehler--Heine asymptotics for finite differences of mass-modified Charlier and Meixner
   polynomials", arXiv:2608.27495 (MHMP_full.tex), https://arxiv.org/abs/2608.27495.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Charlier.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2608_27495.DifferenceOperators

import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Classical Monic Charlier and Meixner Polynomials and Structural Identities

This module defines the monic Meixner polynomials `monicMeixner` alongside `PaperLib`'s
`Polynomial.monicCharlier`, records their recurrence, difference-equation, and norm-squared data,
and proves the classical structural identities: origin values, forward and backward shift laws,
convolution formulas, three-term recurrence relations, and second-order difference equations.

## Main declarations

* `Papers.arxiv_2608_27495.monicMeixner`,
  `Papers.arxiv_2608_27495.eval_monicCharlier_ofReal`,
  `Papers.arxiv_2608_27495.eval_monicCharlier_convolution`,
  `Papers.arxiv_2608_27495.eval_monicMeixner_hypergeometric`,
  `Papers.arxiv_2608_27495.eval_monicMeixner_convolution`: Meixner definition, real-to-complex
  bridge, hypergeometric, and convolution laws.
* `Papers.arxiv_2608_27495.charlierAlpha`–`Papers.arxiv_2608_27495.meixnerNormSq`: classical
  recurrence, difference-equation, and squared-norm coefficients.
* `Papers.arxiv_2608_27495.monicCharlier_ttrr`, `Papers.arxiv_2608_27495.monicMeixner_ttrr`,
  `Papers.arxiv_2608_27495.monicCharlier_sode`, `Papers.arxiv_2608_27495.monicMeixner_sode`,
  `Papers.arxiv_2608_27495.eval_zero_monicMeixner`,
  `Papers.arxiv_2608_27495.fwdDiff_iter_eval_monicCharlier`,
  `Papers.arxiv_2608_27495.fwdDiff_iter_eval_monicMeixner`,
  `Papers.arxiv_2608_27495.backwardDiff_iter_eval_monicCharlier`,
  `Papers.arxiv_2608_27495.backwardDiff_iter_eval_monicMeixner`: classical structural
  identities.

## Source correspondence

* `MHMP_full.tex`:
  - `\label{tab:families}`: `charlierAlpha`–`meixnerNormSq`.
  - `\label{prop:classical}`: `monicCharlier_ttrr`, `monicMeixner_ttrr`, `monicCharlier_sode`,
    `monicMeixner_sode`, `eval_zero_monicMeixner`,
    `fwdDiff_iter_eval_monicCharlier`–`backwardDiff_iter_eval_monicMeixner`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27495

open Finset Polynomial PaperLib.Polynomial
open scoped Nat

/-! ### Private Helpers -/

private lemma natCast_eq {R : Type*} [NatCast R] {a b : ℕ} (h : a = b) : (a : R) = (b : R) :=
  congrArg Nat.cast h

private lemma descPochhammer_mul_X {R : Type*} [CommRing R] (k : ℕ) :
    X * descPochhammer R k = descPochhammer R (k + 1) + C (k : R) * descPochhammer R k := by
  rw [descPochhammer_succ_right, map_natCast]; ring

private lemma ascPochhammer_eval_add_eq_mul {R : Type*} [CommRing R] (a : R) (k m : ℕ) :
    (ascPochhammer R (k + m)).eval a =
      (ascPochhammer R k).eval a * (ascPochhammer R m).eval (a + (k : R)) := by
  rw [← ascPochhammer_mul R k m, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]

private lemma choose_mul_sub_eq (n k : ℕ) :
    n.choose k * (n - k) = n.choose (k + 1) * (k + 1) := by
  by_cases hkn : k < n
  · have h1 := Nat.choose_mul_factorial_mul_factorial (le_of_lt hkn)
    have h2 := Nat.choose_mul_factorial_mul_factorial hkn
    have hfac1 : (n - k)! = (n - k) * (n - (k + 1))! := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]
    apply Nat.mul_right_cancel (by positivity : k ! * (n - (k + 1))! > 0)
    calc n.choose k * (n - k) * (k ! * (n - (k + 1))!)
        = n.choose k * k ! * ((n - k) * (n - (k + 1))!) := by ring
      _ = n ! := by rw [← hfac1]; linear_combination h1
      _ = n.choose (k + 1) * (k + 1)! * (n - (k + 1))! := h2.symm
      _ = n.choose (k + 1) * (k + 1) * (k ! * (n - (k + 1))!) := by
          rw [Nat.factorial_succ]; ring
  · have hle : n ≤ k := not_lt.mp hkn
    rw [Nat.sub_eq_zero_of_le hle, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hle),
      mul_zero, zero_mul]

private lemma choose_succ_succ_mul (n k : ℕ) :
    (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkn)
    rw [Nat.succ_sub_succ] at h2
    apply Nat.mul_right_cancel (by positivity : k ! * (n - k)! > 0)
    calc (n + 1).choose (k + 1) * (k + 1) * (k ! * (n - k)!)
        = (n + 1).choose (k + 1) * ((k + 1) * k !) * (n - k)! := by ring
      _ = (n + 1).choose (k + 1) * (k + 1)! * (n - k)! := by rw [Nat.factorial_succ]
      _ = (n + 1)! := h2
      _ = (n + 1) * (n.choose k * k ! * (n - k)!) := by rw [Nat.factorial_succ, h1]
      _ = (n + 1) * n.choose k * (k ! * (n - k)!) := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
      zero_mul, mul_zero]

private lemma eq_of_fwdDiff_eq_of_eval_zero_eq {K : Type*} [Field K] [CharZero K]
    {P Q : K[X]} (h0 : P.eval 0 = Q.eval 0) (hΔ : fwdDiffPoly P = fwdDiffPoly Q) : P = Q := by
  have hnat : ∀ n : ℕ, P.eval (n : K) = Q.eval (n : K) := by
    intro n; induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hstep := congrArg (eval (n : K)) hΔ
      simp only [eval_fwdDiffPoly, fwdDiff] at hstep
      rw [Nat.cast_succ]; linear_combination ih + hstep
  exact eq_of_infinite_eval_eq P Q (Set.infinite_of_injective_forall_mem
    (f := (Nat.cast : ℕ → K)) Nat.cast_injective hnat)

private lemma sum_descPochhammer_monic {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R)
    (ha : a n = 1) :
    (∑ k ∈ range (n + 1), C (a k) * descPochhammer R k).Monic := by
  nontriviality R
  rw [sum_range_succ, ha, map_one, one_mul]
  refine (TauCeti.monic_descPochhammer (R := R) n).add_of_right ?_
  rw [TauCeti.descPochhammer_degree]
  refine (degree_sum_le (range n) _).trans_lt ((Finset.sup_lt_iff (by simp)).mpr fun k hk ↦ ?_)
  refine (degree_mul_le _ _).trans_lt ?_
  rw [TauCeti.descPochhammer_degree]
  exact (add_le_add degree_C_le le_rfl).trans_lt
    (by simpa using WithBot.coe_lt_coe.mpr (mem_range.mp hk))

private lemma sum_descPochhammer_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    (n : ℕ) (a : ℕ → R) (ha : a n = 1) :
    (∑ k ∈ range (n + 1), C (a k) * descPochhammer R k).natDegree = n := by
  have hle : (∑ k ∈ range (n + 1), C (a k) * descPochhammer R k).natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_le _ _).trans
      ((TauCeti.descPochhammer_natDegree k).le.trans (Nat.lt_succ_iff.mp (mem_range.mp hk)))
  have hcoeff : (∑ k ∈ range (n + 1), C (a k) * descPochhammer R k).coeff n = 1 := by
    rw [finsetSum_coeff, sum_eq_single n]
    · rw [coeff_C_mul, ha, one_mul]
      have hlc := (TauCeti.monic_descPochhammer (R := R) n).leadingCoeff
      rwa [leadingCoeff, TauCeti.descPochhammer_natDegree] at hlc
    · intro k hk hkn
      have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hkn
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rwa [TauCeti.descPochhammer_natDegree]),
        mul_zero]
    · simp
  exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))

private lemma ttrr_descPochhammer_of_coeff {R : Type*} [CommRing R] (n : ℕ) (α β : R)
    (c : ℕ → ℕ → R)
    (hstep : ∀ j ∈ range (n + 3),
      (if j = 0 then 0 else if j - 1 ≤ n + 1 then c (n + 1) (j - 1) else 0) +
        (if j ≤ n + 1 then (j : R) * c (n + 1) j else 0) =
      c (n + 2) j + α * (if j ≤ n + 1 then c (n + 1) j else 0) +
        β * (if j ≤ n then c n j else 0)) :
    X * (∑ k ∈ range (n + 2), C (c (n + 1) k) * descPochhammer R k) =
      (∑ k ∈ range (n + 3), C (c (n + 2) k) * descPochhammer R k) +
        C α * (∑ k ∈ range (n + 2), C (c (n + 1) k) * descPochhammer R k) +
        C β * (∑ k ∈ range (n + 1), C (c n k) * descPochhammer R k) := by
  have hpad : ∀ (m : ℕ) (hm : m ≤ n + 2),
      (∑ k ∈ range (m + 1), C (c m k) * descPochhammer R k) =
        ∑ j ∈ range (n + 3), C (if j ≤ m then c m j else 0) * descPochhammer R j := by
    intro m hm
    have hsub : m + 1 ≤ n + 3 := by omega
    rw [← sum_subset (range_mono hsub)]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hle : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
      simp [hle]
    · intro j _ hnot
      have hgt : ¬ j ≤ m := fun hle ↦ hnot (mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [hgt]
  have hX : X * (∑ k ∈ range (n + 2), C (c (n + 1) k) * descPochhammer R k) =
      ∑ j ∈ range (n + 3),
        C ((if j = 0 then 0 else if j - 1 ≤ n + 1 then c (n + 1) (j - 1) else 0) +
          (if j ≤ n + 1 then (j : R) * c (n + 1) j else 0)) * descPochhammer R j := by
    rw [Finset.mul_sum]
    have hsplit : ∑ k ∈ range (n + 2), X * (C (c (n + 1) k) * descPochhammer R k) =
        (∑ k ∈ range (n + 2), C (c (n + 1) k) * descPochhammer R (k + 1)) +
        (∑ k ∈ range (n + 2), C ((k : R) * c (n + 1) k) * descPochhammer R k) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [mul_left_comm, descPochhammer_mul_X, mul_add, ← mul_assoc, ← map_mul, mul_comm (C _)]
      simp only [map_mul]; ring
    rw [hsplit]
    have h1 : (∑ k ∈ range (n + 2), C (c (n + 1) k) * descPochhammer R (k + 1)) =
        ∑ j ∈ range (n + 3),
          C (if j = 0 then 0 else if j - 1 ≤ n + 1 then c (n + 1) (j - 1) else 0) *
            descPochhammer R j := by
      conv_rhs => rw [sum_range_succ']
      simp only [↓reduceIte, map_zero, zero_mul, add_zero]
      exact sum_congr rfl fun k hk ↦ by
        have hle : k ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
        simp [hle]
    have h2 : (∑ k ∈ range (n + 2), C ((k : R) * c (n + 1) k) * descPochhammer R k) =
        ∑ j ∈ range (n + 3),
          C (if j ≤ n + 1 then (j : R) * c (n + 1) j else 0) * descPochhammer R j := by
      conv_rhs => rw [sum_range_succ]
      simp only [Nat.not_succ_le_self, ↓reduceIte, map_zero, zero_mul, add_zero]
      exact sum_congr rfl fun k hk ↦ by
        have hle : k ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
        simp [hle]
    rw [h1, h2, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [← add_mul, ← map_add]
  rw [hX, hpad (n + 1) (by omega), hpad n (by omega), Finset.mul_sum, Finset.mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  simp only [← mul_assoc, ← map_mul, ← add_mul, ← map_add, hstep j hj]

private lemma sode_descPochhammer_sum {R : Type*} [CommRing R] (n : ℕ) (a b c : R)
    (hc : a * (n : R) + c = 0) (coeff : ℕ → R) :
    X * fwdDiffPoly (bwdDiffPoly (∑ k ∈ range (n + 1), C (coeff k) * descPochhammer R k)) +
      (C a * X + C b) * fwdDiffPoly (∑ k ∈ range (n + 1), C (coeff k) * descPochhammer R k) +
      C c * (∑ k ∈ range (n + 1), C (coeff k) * descPochhammer R k) =
    ∑ k ∈ range n,
      C (coeff k * (a * (k : R) + c) +
          coeff (k + 1) * (((k + 1 : ℕ) : R) * (a * (k : R) + (k : R) + b))) *
        descPochhammer R k := by
  have hterm : ∀ k : ℕ,
      X * fwdDiffPoly (bwdDiffPoly (descPochhammer R k)) +
        (C a * X + C b) * fwdDiffPoly (descPochhammer R k) + C c * descPochhammer R k =
      C (a * (k : R) + c) * descPochhammer R k +
        (if k = 0 then 0
          else C ((k : R) * (a * ((k - 1 : ℕ) : R) + ((k - 1 : ℕ) : R) + b)) *
            descPochhammer R (k - 1)) := by
    intro k; cases k with
    | zero => simp [bwdDiffPoly_def, fwdDiffPoly_def]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [fwdDiffPoly_bwdDiffPoly_comm, fwdDiffPoly_descPochhammer_succ, bwdDiffPoly_C_mul]
      cases k with
      | zero => simp [bwdDiffPoly_def]; ring
      | succ k =>
        rw [bwdDiffPoly_descPochhammer_succ]
        conv_rhs => lhs; rw [map_add, add_mul]
        conv_rhs => lhs; lhs; rw [descPochhammer_succ_right]
        rw [descPochhammer_succ_left R k]
        simp only [Nat.cast_succ, map_add, map_mul, map_one, map_natCast]; ring
  rw [bwdDiffPoly_finsetSum, fwdDiffPoly_finsetSum, fwdDiffPoly_finsetSum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  have h1 :
      (∑ k ∈ range (n + 1),
          (X * fwdDiffPoly (bwdDiffPoly (C (coeff k) * descPochhammer R k)) +
            (C a * X + C b) * fwdDiffPoly (C (coeff k) * descPochhammer R k) +
            C c * (C (coeff k) * descPochhammer R k))) =
      (∑ k ∈ range (n + 1), C (coeff k * (a * (k : R) + c)) * descPochhammer R k) +
      (∑ k ∈ range (n + 1), if k = 0 then 0
          else C (coeff k * ((k : R) * (a * ((k - 1 : ℕ) : R) + ((k - 1 : ℕ) : R) + b))) *
            descPochhammer R (k - 1)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [bwdDiffPoly_C_mul, fwdDiffPoly_C_mul, fwdDiffPoly_C_mul]
    have hfac : X * (C (coeff k) * fwdDiffPoly (bwdDiffPoly (descPochhammer R k))) +
        (C a * X + C b) * (C (coeff k) * fwdDiffPoly (descPochhammer R k)) +
        C c * (C (coeff k) * descPochhammer R k) =
        C (coeff k) * (X * fwdDiffPoly (bwdDiffPoly (descPochhammer R k)) +
          (C a * X + C b) * fwdDiffPoly (descPochhammer R k) + C c * descPochhammer R k) := by
      ring
    rw [hfac, hterm, mul_add, ← mul_assoc, ← map_mul]
    cases k <;> simp [← mul_assoc, ← map_mul]
  rw [h1, sum_range_succ, sum_range_succ', hc]
  simp only [mul_zero, map_zero, zero_mul, add_zero, ↓reduceIte, Nat.succ_ne_zero,
    Nat.add_sub_cancel, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ by rw [← add_mul, ← map_add]

/-! ### Monic Charlier Bridge, Convolution, and Monic Meixner Polynomials -/

section MonicCharlierHelpers

private lemma monicCharlier_eq_sum_choose_neg {R : Type*} [CommRing R] (μ : R) (n : ℕ) :
    (monicCharlier μ n : R[X]) =
      ∑ k ∈ range (n + 1), C ((n.choose k : R) * (-μ) ^ (n - k)) * descPochhammer R k := by
  rw [monicCharlier_eq_sum_C_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [neg_eq_neg_one_mul μ, mul_pow]
  ring

theorem eval_monicCharlier_ofReal (μ x : ℝ) (n : ℕ) :
    (((monicCharlier μ n).eval x : ℝ) : ℂ) = (monicCharlier (μ : ℂ) n).eval (x : ℂ) := by
  have h := congrArg (eval (x : ℂ)) (map_monicCharlier (algebraMap ℝ ℂ) μ n)
  rw [← Complex.coe_algebraMap, eval_map_apply] at h
  simpa [Complex.coe_algebraMap] using h

/-- Convolution identity for monic Charlier polynomials over characteristic-zero fields:
`((-1)^n / n!) C_n^μ(z) = ∑_{m=0}^n (μ^m / m!) ((-z)_{n-m} / (n-m)!)`. -/
theorem eval_monicCharlier_convolution {K : Type*} [Field K] [CharZero K]
    (μ z : K) (n : ℕ) :
    ((-1 : K) ^ n / (n.factorial : K)) * (monicCharlier μ n).eval z =
      ∑ m ∈ range (n + 1),
        (μ ^ m / (m.factorial : K)) *
          ((ascPochhammer K (n - m)).eval (-z) / ((n - m).factorial : K)) := by
  rw [eval_monicCharlier, mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hnf : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hnmf : ((n - m).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
  have hchoose : (n.choose m : K) * (m.factorial : K) * ((n - m).factorial : K) =
      (n.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hsign : (-1 : K) ^ n * (-1 : K) ^ m = (-1 : K) ^ (n - m) := by
    rw [← pow_add, show n + m = 2 * m + (n - m) by omega, pow_add, pow_mul]; simp
  rw [show n + 1 - 1 - m = n - m by omega, Nat.sub_sub_self hmn, Nat.choose_symm hmn,
    ascPochhammer_eval_neg_eq_descPochhammer]
  field_simp [hnf, hmf, hnmf]
  calc (-1 : K) ^ n * (-1 : K) ^ m * (n.choose m : K) * μ ^ m *
          (descPochhammer K (n - m)).eval z * (m.factorial : K) * ((n - m).factorial : K)
      = ((-1 : K) ^ n * (-1 : K) ^ m) *
          ((n.choose m : K) * (m.factorial : K) * ((n - m).factorial : K)) *
          μ ^ m * (descPochhammer K (n - m)).eval z := by ring
    _ = (n.factorial : K) * μ ^ m * (descPochhammer K (n - m)).eval z * (-1 : K) ^ (n - m) := by
          rw [hsign, hchoose]; ring

end MonicCharlierHelpers

section MonicMeixner

variable (K : Type*) [Field K]

/-- The `n`-th monic Meixner polynomial:
`M_n^{γ,μ}(X) = ∑_{k=0}^n C(n, k) (γ + k)_{n - k} (μ / (μ - 1))^{n - k} [X]_k`. -/
noncomputable def monicMeixner (γ μ : K) (n : ℕ) : K[X] :=
  ∑ k ∈ range (n + 1),
    C ((n.choose k : K) * (ascPochhammer K (n - k)).eval (γ + (k : K)) *
      (μ / (μ - 1)) ^ (n - k)) * descPochhammer K k

theorem monicMeixner_def (γ μ : K) (n : ℕ) :
    monicMeixner K γ μ n =
      ∑ k ∈ range (n + 1),
        C ((n.choose k : K) * (ascPochhammer K (n - k)).eval (γ + (k : K)) *
          (μ / (μ - 1)) ^ (n - k)) * descPochhammer K k := by rfl

@[simp, grind =] theorem monicMeixner_zero (γ μ : K) : monicMeixner K γ μ 0 = 1 := by
  rw [monicMeixner_def, range_one, sum_singleton]; simp

theorem monicMeixner_one (γ μ : K) : monicMeixner K γ μ 1 = X + C (γ * (μ / (μ - 1))) := by
  rw [monicMeixner_def, sum_range_succ, sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, Nat.cast_one, add_zero,
    Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul, ascPochhammer_zero,
    ascPochhammer_one, descPochhammer_zero, descPochhammer_one, eval_one, eval_X, map_one]; ring

theorem eval_monicMeixner (γ μ x : K) (n : ℕ) :
    (monicMeixner K γ μ n).eval x =
      ∑ k ∈ range (n + 1),
        (n.choose k : K) * (ascPochhammer K (n - k)).eval (γ + (k : K)) *
          (μ / (μ - 1)) ^ (n - k) * (descPochhammer K k).eval x := by
  rw [monicMeixner_def, ← coe_evalRingHom, map_sum]
  exact sum_congr rfl fun k _ ↦ by rw [coe_evalRingHom, eval_mul, eval_C]

/-- Every monic Meixner polynomial is monic of degree `n`. -/
theorem monic_monicMeixner (γ μ : K) (n : ℕ) : (monicMeixner K γ μ n).Monic :=
  sum_descPochhammer_monic n _ (by simp)

@[simp] theorem natDegree_monicMeixner (γ μ : K) (n : ℕ) : (monicMeixner K γ μ n).natDegree = n :=
  sum_descPochhammer_natDegree n _ (by simp)

/-- Origin value of the monic Meixner polynomial: `M_n^{γ,μ}(0) = (μ / (μ - 1))^n (γ)_n`. -/
@[simp] theorem eval_zero_monicMeixner (γ μ : K) (n : ℕ) :
    (monicMeixner K γ μ n).eval 0 = (μ / (μ - 1)) ^ n * (ascPochhammer K n).eval γ := by
  rw [eval_monicMeixner, sum_eq_single 0]
  · simp [mul_comm]
  · intro k _ hk; rw [descPochhammer_ne_zero_eval_zero K hk, mul_zero]
  · simp

/-- Hypergeometric/falling-factorial evaluation of `monicMeixner` away from poles. -/
theorem eval_monicMeixner_hypergeometric {γ μ : K} (n : ℕ) (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (hγ : ∀ j < n, γ + (j : K) ≠ 0) (z : K) :
    (monicMeixner K γ μ n).eval z =
      (ascPochhammer K n).eval γ * (μ / (μ - 1)) ^ n *
        ∑ k ∈ range (n + 1),
          ((n.choose k : K) / (ascPochhammer K k).eval γ) *
            ((μ - 1) / μ) ^ k * (descPochhammer K k).eval z := by
  rw [eval_monicMeixner, Finset.mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsub1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  have hasc_ne : (ascPochhammer K k).eval γ ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, hj, hzero⟩; exact hγ j (lt_of_lt_of_le hj hkn) (by linear_combination hzero)
  have hpoch : (ascPochhammer K n).eval γ =
      (ascPochhammer K k).eval γ * (ascPochhammer K (n - k)).eval (γ + (k : K)) := by
    rw [← ascPochhammer_eval_add_eq_mul, Nat.add_sub_of_le hkn]
  have hpow : (μ / (μ - 1)) ^ n * ((μ - 1) / μ) ^ k = (μ / (μ - 1)) ^ (n - k) := by
    rw [show (μ / (μ - 1)) ^ n = (μ / (μ - 1)) ^ (n - k) * (μ / (μ - 1)) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hkn], mul_assoc, ← mul_pow,
      show μ / (μ - 1) * ((μ - 1) / μ) = 1 by field_simp [hμ0, hsub1], one_pow, mul_one]
  rw [← hpow, hpoch]; field_simp [hasc_ne]

end MonicMeixner

@[simp] theorem map_monicMeixner {K L : Type*} [Field K] [Field L] (f : K →+* L) (γ μ : K)
    (n : ℕ) : (monicMeixner K γ μ n).map f = monicMeixner L (f γ) (f μ) n := by
  rw [monicMeixner_def, monicMeixner_def, Polynomial.map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hasc : f ((ascPochhammer K (n - k)).eval (γ + (k : K))) =
      (ascPochhammer L (n - k)).eval (f γ + (k : L)) := by
    rw [← eval_map_apply, ascPochhammer_map, map_add, map_natCast]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_natCast, Polynomial.map_pow,
    descPochhammer_map, map_mul, map_natCast, hasc, map_pow, map_div₀, map_sub, map_one]

theorem eval_monicMeixner_ofReal (γ μ x : ℝ) (n : ℕ) :
    (((monicMeixner ℝ γ μ n).eval x : ℝ) : ℂ) =
      (monicMeixner ℂ (γ : ℂ) (μ : ℂ) n).eval (x : ℂ) := by
  have h := congrArg (eval (x : ℂ)) (map_monicMeixner (algebraMap ℝ ℂ) γ μ n)
  rw [← Complex.coe_algebraMap, eval_map_apply] at h
  simpa [Complex.coe_algebraMap] using h

/-- Real Gamma-function form of the Meixner origin value for `0 < γ`. -/
theorem eval_zero_monicMeixner_real_gamma {γ : ℝ} (hγ : 0 < γ) (μ : ℝ) (n : ℕ) :
    (monicMeixner ℝ γ μ n).eval 0 =
      (μ ^ n / (μ - 1) ^ n) * (Real.Gamma ((n : ℝ) + γ) / Real.Gamma γ) := by
  rw [eval_zero_monicMeixner, div_pow, ascPochhammer_eval_eq_gamma_div_real hγ, add_comm]

/-- Complex Gamma-function form of the Meixner origin value away from nonpositive integers. -/
theorem eval_zero_monicMeixner_complex_gamma {γ : ℂ} (hγ : ∀ m : ℕ, γ ≠ -(m : ℂ)) (μ : ℂ)
    (n : ℕ) :
    (monicMeixner ℂ γ μ n).eval 0 =
      (μ ^ n / (μ - 1) ^ n) * (Complex.Gamma ((n : ℂ) + γ) / Complex.Gamma γ) := by
  rw [eval_zero_monicMeixner, div_pow, ascPochhammer_eval_eq_gamma_div_complex hγ, add_comm]

section ClassicalData

/-- Recurrence coefficient `α_n = n + μ` for the monic Charlier family. -/
def charlierAlpha {R : Type*} [Add R] [NatCast R] (μ : R) (n : ℕ) : R := (n : R) + μ
/-- Recurrence coefficient `β_n = n μ` for the monic Charlier family. -/
def charlierBeta {R : Type*} [Mul R] [NatCast R] (μ : R) (n : ℕ) : R := (n : R) * μ
/-- Leading polynomial coefficient `σ(X) = X` of the Charlier difference equation. -/
noncomputable def charlierSigma (R : Type*) [Semiring R] : R[X] := X
/-- First-order polynomial coefficient `τ(X) = μ - X` of the Charlier difference equation. -/
noncomputable def charlierTau {R : Type*} [CommRing R] (μ : R) : R[X] := C μ - X
/-- Eigenvalue `λ_n = n` of the Charlier difference equation. -/
def charlierLambda (R : Type*) [NatCast R] (n : ℕ) : R := (n : R)
/-- Squared discrete norm `d_n^2 = n! μ^n` of the monic Charlier polynomial. -/
def charlierNormSq {R : Type*} [CommSemiring R] (μ : R) (n : ℕ) : R := (n.factorial : R) * μ ^ n

/-- Recurrence coefficient `α_n = (n (1 + μ) + μ γ) / (1 - μ)` for the monic Meixner family. -/
def meixnerAlpha {K : Type*} [Field K] (γ μ : K) (n : ℕ) : K :=
  ((n : K) * (1 + μ) + μ * γ) / (1 - μ)
/-- Recurrence coefficient `β_n = n μ (n - 1 + γ) / (μ - 1)^2` for the monic Meixner family. -/
def meixnerBeta {K : Type*} [Field K] (γ μ : K) (n : ℕ) : K :=
  (n : K) * μ * ((n : K) - 1 + γ) / (μ - 1) ^ 2
/-- Leading polynomial coefficient `σ(X) = X` of the Meixner difference equation. -/
noncomputable def meixnerSigma (K : Type*) [Semiring K] : K[X] := X
/-- First-order polynomial coefficient `τ(X) = (μ - 1) X + μ γ` of the Meixner difference
equation. -/
noncomputable def meixnerTau {K : Type*} [CommRing K] (γ μ : K) : K[X] :=
  C (μ - 1) * X + C (μ * γ)
/-- Eigenvalue `λ_n = (1 - μ) n` of the Meixner difference equation. -/
def meixnerLambda {K : Type*} [CommRing K] (μ : K) (n : ℕ) : K := (1 - μ) * (n : K)
/-- Squared discrete norm `d_n^2 = n! (γ)_n μ^n / (1 - μ)^{γ + 2 n}` of the monic Meixner
polynomial on `ℝ`. -/
noncomputable def meixnerNormSq (γ μ : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (ascPochhammer ℝ n).eval γ * μ ^ n / (1 - μ) ^ (γ + 2 * (n : ℝ))

theorem charlierAlpha_def {R : Type*} [Add R] [NatCast R] (μ : R) (n : ℕ) :
    charlierAlpha μ n = (n : R) + μ := by rfl
theorem charlierBeta_def {R : Type*} [Mul R] [NatCast R] (μ : R) (n : ℕ) :
    charlierBeta μ n = (n : R) * μ := by rfl
theorem charlierSigma_def (R : Type*) [Semiring R] : charlierSigma R = X := by rfl
theorem charlierTau_def {R : Type*} [CommRing R] (μ : R) : charlierTau μ = C μ - X := by rfl
theorem charlierLambda_def (R : Type*) [NatCast R] (n : ℕ) : charlierLambda R n = (n : R) := by rfl
theorem charlierNormSq_def {R : Type*} [CommSemiring R] (μ : R) (n : ℕ) :
    charlierNormSq μ n = (n.factorial : R) * μ ^ n := by rfl
theorem meixnerAlpha_def {K : Type*} [Field K] (γ μ : K) (n : ℕ) :
    meixnerAlpha γ μ n = ((n : K) * (1 + μ) + μ * γ) / (1 - μ) := by rfl
theorem meixnerBeta_def {K : Type*} [Field K] (γ μ : K) (n : ℕ) :
    meixnerBeta γ μ n = (n : K) * μ * ((n : K) - 1 + γ) / (μ - 1) ^ 2 := by rfl
theorem meixnerSigma_def (K : Type*) [Semiring K] : meixnerSigma K = X := by rfl
theorem meixnerTau_def {K : Type*} [CommRing K] (γ μ : K) :
    meixnerTau γ μ = C (μ - 1) * X + C (μ * γ) := by rfl
theorem meixnerLambda_def {K : Type*} [CommRing K] (μ : K) (n : ℕ) :
    meixnerLambda μ n = (1 - μ) * (n : K) := by rfl
theorem meixnerNormSq_def (γ μ : ℝ) (n : ℕ) :
    meixnerNormSq γ μ n =
      (n.factorial : ℝ) * (ascPochhammer ℝ n).eval γ * μ ^ n /
        (1 - μ) ^ (γ + 2 * (n : ℝ)) := by rfl

@[simp] theorem charlierNormSq_pos {μ : ℝ} (hμ : 0 < μ) (n : ℕ) : 0 < charlierNormSq μ n := by
  rw [charlierNormSq_def]; positivity

theorem meixnerNormSq_pos {γ μ : ℝ} (hγ : 0 < γ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (n : ℕ) :
    0 < meixnerNormSq γ μ n := by
  rw [meixnerNormSq_def]
  have h1 : 0 < (ascPochhammer ℝ n).eval γ := ascPochhammer_pos n γ hγ
  have h2 : 0 < 1 - μ := sub_pos.mpr hμ1
  positivity

end ClassicalData

/-! ### Structural Properties (Shift Identities, Recurrences, SODE, Convolution) -/

section StructuralProperties

/-- Forward-shift identity (polynomial level) for monic Charlier polynomials. -/
theorem fwdDiffPoly_monicCharlier_succ {R : Type*} [CommRing R] (μ : R) (n : ℕ) :
    fwdDiffPoly (monicCharlier μ (n + 1)) = C ((n + 1 : ℕ) : R) * monicCharlier μ n := by
  rw [fwdDiffPoly_def, monicCharlier_comp_X_add_one_sub, smul_eq_C_mul, C_eq_natCast]

/-- Iterated forward-shift identity (polynomial level) for monic Charlier polynomials. -/
theorem fwdDiffPoly_iter_monicCharlier {R : Type*} [CommRing R] (μ : R) (k n : ℕ) :
    fwdDiffPoly^[k] (monicCharlier μ n) =
      C (n.descFactorial k : R) * monicCharlier μ (n - k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases n with
    | zero =>
      rw [monicCharlier_zero, ← C_1, fwdDiffPoly_C]
      simp only [Nat.descFactorial_of_lt (Nat.succ_pos k), Nat.cast_zero, map_zero, zero_mul]
      exact Function.iterate_fixed (fwdDiffPoly_zero (R := R)) k
    | succ n =>
      rw [fwdDiffPoly_monicCharlier_succ, fwdDiffPoly_iter_C_mul, ih, ← mul_assoc, ← map_mul,
        Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.add_sub_add_right]

/-- Pointwise iterated forward-shift identity for monic Charlier polynomials. -/
theorem fwdDiff_iter_eval_monicCharlier {R : Type*} [CommRing R] (μ : R) (k n : ℕ) (z : R) :
    (fwdDiff (1 : R))^[k] (fun x ↦ (monicCharlier μ n).eval x) z =
      (n.descFactorial k : R) * (monicCharlier μ (n - k)).eval z := by
  rw [← eval_fwdDiffPoly_iter, fwdDiffPoly_iter_monicCharlier, eval_mul, eval_C]

/-- Iterated backward-shift identity (polynomial level) for monic Charlier polynomials. -/
theorem bwdDiffPoly_iter_monicCharlier {R : Type*} [CommRing R] (μ : R) (k n : ℕ) :
    bwdDiffPoly^[k] (monicCharlier μ n) =
      C (n.descFactorial k : R) * (monicCharlier μ (n - k)).comp (X - C (k : R)) := by
  rw [bwdDiffPoly_iter_eq_fwdDiffPoly_iter_comp, fwdDiffPoly_iter_monicCharlier, mul_comp, C_comp]

/-- Pointwise iterated backward-shift identity for monic Charlier polynomials. -/
theorem backwardDiff_iter_eval_monicCharlier {R : Type*} [CommRing R] (μ : R) (k n : ℕ) (z : R) :
    (backwardDiff (1 : R))^[k] (fun x ↦ (monicCharlier μ n).eval x) z =
      (n.descFactorial k : R) * (monicCharlier μ (n - k)).eval (z - (k : R)) := by
  rw [← eval_bwdDiffPoly_iter, bwdDiffPoly_iter_monicCharlier, eval_mul, eval_C, eval_comp,
    eval_sub, eval_X, eval_C]

/-- Forward-shift identity (polynomial level) for monic Meixner polynomials. -/
theorem fwdDiffPoly_monicMeixner_succ {K : Type*} [Field K] (γ μ : K) (n : ℕ) :
    fwdDiffPoly (monicMeixner K γ μ (n + 1)) =
      C ((n + 1 : ℕ) : K) * monicMeixner K (γ + 1) μ n := by
  rw [monicMeixner_def, fwdDiffPoly_finsetSum, sum_range_succ']
  simp only [descPochhammer_zero, mul_one, fwdDiffPoly_C, add_zero]
  rw [monicMeixner_def, Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [fwdDiffPoly_C_mul, fwdDiffPoly_descPochhammer_succ, ← mul_assoc, ← mul_assoc, ← map_mul,
    ← map_mul, Nat.add_sub_add_right]
  congr 2
  have hch : ((n + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K) =
      ((n + 1 : ℕ) : K) * (n.choose k : K) := by
    simpa only [Nat.cast_mul] using natCast_eq (R := K) (choose_succ_succ_mul n k)
  rw [show γ + ((k + 1 : ℕ) : K) = γ + 1 + (k : K) by push_cast; ring]
  calc ((n + 1).choose (k + 1) : K) * (ascPochhammer K (n - k)).eval (γ + 1 + (k : K)) *
          (μ / (μ - 1)) ^ (n - k) * ((k + 1 : ℕ) : K)
      = ((n + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K) *
          (ascPochhammer K (n - k)).eval (γ + 1 + (k : K)) * (μ / (μ - 1)) ^ (n - k) := by ring
    _ = ((n + 1 : ℕ) : K) * ((n.choose k : K) *
          (ascPochhammer K (n - k)).eval (γ + 1 + (k : K)) * (μ / (μ - 1)) ^ (n - k)) := by
          rw [hch]; ring

/-- Iterated forward-shift identity (polynomial level) for monic Meixner polynomials. -/
theorem fwdDiffPoly_iter_monicMeixner {K : Type*} [Field K] (γ μ : K) (k n : ℕ) :
    fwdDiffPoly^[k] (monicMeixner K γ μ n) =
      C (n.descFactorial k : K) * monicMeixner K (γ + (k : K)) μ (n - k) := by
  induction k generalizing γ n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases n with
    | zero =>
      rw [monicMeixner_zero, ← C_1, fwdDiffPoly_C]
      simp only [Nat.descFactorial_of_lt (Nat.succ_pos k), Nat.cast_zero, map_zero, zero_mul]
      exact Function.iterate_fixed (fwdDiffPoly_zero (R := K)) k
    | succ n =>
      rw [fwdDiffPoly_monicMeixner_succ, fwdDiffPoly_iter_C_mul, ih, ← mul_assoc, ← map_mul,
        Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.add_sub_add_right,
        show γ + 1 + (k : K) = γ + ((k + 1 : ℕ) : K) by push_cast; ring]

/-- Pointwise iterated forward-shift identity for monic Meixner polynomials. -/
theorem fwdDiff_iter_eval_monicMeixner {K : Type*} [Field K] (γ μ : K) (k n : ℕ) (z : K) :
    (fwdDiff (1 : K))^[k] (fun x ↦ (monicMeixner K γ μ n).eval x) z =
      (n.descFactorial k : K) * (monicMeixner K (γ + (k : K)) μ (n - k)).eval z := by
  rw [← eval_fwdDiffPoly_iter, fwdDiffPoly_iter_monicMeixner, eval_mul, eval_C]

/-- Iterated backward-shift identity (polynomial level) for monic Meixner polynomials. -/
theorem bwdDiffPoly_iter_monicMeixner {K : Type*} [Field K] (γ μ : K) (k n : ℕ) :
    bwdDiffPoly^[k] (monicMeixner K γ μ n) =
      C (n.descFactorial k : K) *
        (monicMeixner K (γ + (k : K)) μ (n - k)).comp (X - C (k : K)) := by
  rw [bwdDiffPoly_iter_eq_fwdDiffPoly_iter_comp, fwdDiffPoly_iter_monicMeixner, mul_comp, C_comp]

/-- Pointwise iterated backward-shift identity for monic Meixner polynomials. -/
theorem backwardDiff_iter_eval_monicMeixner {K : Type*} [Field K] (γ μ : K) (k n : ℕ) (z : K) :
    (backwardDiff (1 : K))^[k] (fun x ↦ (monicMeixner K γ μ n).eval x) z =
      (n.descFactorial k : K) *
        (monicMeixner K (γ + (k : K)) μ (n - k)).eval (z - (k : K)) := by
  rw [← eval_bwdDiffPoly_iter, bwdDiffPoly_iter_monicMeixner, eval_mul, eval_C, eval_comp,
    eval_sub, eval_X, eval_C]

/-- Convolution identity for monic Meixner polynomials over characteristic-zero fields (`μ ≠ 1`):
`((μ - 1)^n / n!) M_n^{γ,μ}(z) = ∑_{m=0}^n ((z + γ)_m / m!) μ^m ((-z)_{n-m} / (n-m)!)`. -/
theorem eval_monicMeixner_convolution {K : Type*} [Field K] [CharZero K]
    {μ : K} (hμ1 : μ ≠ 1) (γ z : K) (n : ℕ) :
    ((μ - 1) ^ n / (n.factorial : K)) * (monicMeixner K γ μ n).eval z =
      ∑ m ∈ range (n + 1),
        ((ascPochhammer K m).eval (z + γ) / (m.factorial : K)) * μ ^ m *
          ((ascPochhammer K (n - m)).eval (-z) / ((n - m).factorial : K)) := by
  let Rpoly : K → ℕ → K[X] := fun γ' n' ↦ ∑ m ∈ range (n' + 1),
    C (μ ^ m / ((m.factorial : K) * ((n' - m).factorial : K))) *
      ((ascPochhammer K m).comp (X + C γ') * (ascPochhammer K (n' - m)).comp (-X))
  have hReval : ∀ (γ' x : K) (n' : ℕ), (Rpoly γ' n').eval x = ∑ m ∈ range (n' + 1),
      ((ascPochhammer K m).eval (x + γ') / (m.factorial : K)) * μ ^ m *
        ((ascPochhammer K (n' - m)).eval (-x) / ((n' - m).factorial : K)) := fun γ' x n' ↦ by
    simp only [Rpoly, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_neg]
    exact sum_congr rfl fun m _ ↦ by ring
  suffices hpoly : ∀ (n' : ℕ) (γ' : K),
      C ((μ - 1) ^ n' / (n'.factorial : K)) * monicMeixner K γ' μ n' = Rpoly γ' n' by
    simpa only [eval_mul, eval_C, hReval] using congrArg (eval z) (hpoly n γ)
  intro n'; induction n' with
  | zero => intro γ'; simp [Rpoly]
  | succ n' ih =>
    intro γ'; refine eq_of_fwdDiff_eq_of_eval_zero_eq ?_ ?_
    · rw [eval_mul, eval_C, eval_zero_monicMeixner, hReval, sum_eq_single (n' + 1)]
      · have hsub1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
        have hnf : ((n' + 1).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n' + 1).factorial_ne_zero
        simp only [zero_add, neg_zero, Nat.sub_self, ascPochhammer_zero, eval_one,
          Nat.factorial_zero, Nat.cast_one, div_one, mul_one, div_pow]
        field_simp [hsub1, hnf]
      · intro m hm hne
        have hlt : m < n' + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hm)) hne
        rw [neg_zero, ascPochhammer_ne_zero_eval_zero K (by omega), zero_div, mul_zero]
      · simp
    · have hLHS : fwdDiffPoly (C ((μ - 1) ^ (n' + 1) / ((n' + 1).factorial : K)) *
          monicMeixner K γ' μ (n' + 1)) = C (μ - 1) * Rpoly (γ' + 1) n' := by
        rw [fwdDiffPoly_C_mul, fwdDiffPoly_monicMeixner_succ, ← mul_assoc, ← map_mul, ← ih (γ' + 1),
          ← mul_assoc, ← map_mul]; congr 2
        have hnf : (n'.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n'.factorial_ne_zero
        have hn1 : ((n' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]; field_simp [hnf, hn1]
      rw [hLHS]
      refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
        (f := (Nat.cast : ℕ → K)) Nat.cast_injective fun k ↦ ?_)
      simp only [Set.mem_ofPred_eq, eval_fwdDiffPoly, fwdDiff, eval_mul, eval_C, hReval]
      have hf_diff : ∀ (m : ℕ) (w : K),
          (ascPochhammer K (m + 1)).eval (w + 1) / ((m + 1).factorial : K) -
            (ascPochhammer K (m + 1)).eval w / ((m + 1).factorial : K) =
          (ascPochhammer K m).eval (w + 1) / (m.factorial : K) := fun m w ↦ by
        have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        conv_lhs => lhs; rw [ascPochhammer_succ_right]
        conv_lhs => rhs; rw [ascPochhammer_succ_left]
        rw [eval_mul, eval_mul, eval_add, eval_X, eval_natCast, eval_comp, eval_add, eval_X,
          eval_one, Nat.factorial_succ, Nat.cast_mul]
        field_simp [hmf, hm1]; push_cast; ring
      have hg_diff : ∀ (j : ℕ) (x : K),
          (ascPochhammer K (j + 1)).eval (-(x + 1)) / ((j + 1).factorial : K) -
            (ascPochhammer K (j + 1)).eval (-x) / ((j + 1).factorial : K) =
          -((ascPochhammer K j).eval (-x) / (j.factorial : K)) := fun j x ↦ by
        have hjf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
        have hj1 : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        conv_lhs => lhs; rw [ascPochhammer_succ_left]
        conv_lhs => rhs; rw [ascPochhammer_succ_right]
        rw [eval_mul, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one, eval_add, eval_X,
          eval_natCast, show -(x + 1) + 1 = -x by ring, Nat.factorial_succ, Nat.cast_mul]
        field_simp [hjf, hj1]; push_cast; ring
      set x : K := (k : K)
      let f : ℕ → K → K := fun m w ↦ (ascPochhammer K m).eval (w + γ') / (m.factorial : K)
      let g : ℕ → K → K := fun j w ↦ (ascPochhammer K j).eval (-w) / (j.factorial : K)
      have hsplit : (∑ m ∈ range (n' + 2), f m (x + 1) * μ ^ m * g (n' + 1 - m) (x + 1)) -
          (∑ m ∈ range (n' + 2), f m x * μ ^ m * g (n' + 1 - m) x) =
          (∑ m ∈ range (n' + 2),
            f m (x + 1) * μ ^ m * (g (n' + 1 - m) (x + 1) - g (n' + 1 - m) x)) +
          (∑ m ∈ range (n' + 2), (f m (x + 1) - f m x) * μ ^ m * g (n' + 1 - m) x) := by
        rw [← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun m _ ↦ by ring
      have hLHS_eq : (μ - 1) * ∑ m ∈ range (n' + 1),
          (ascPochhammer K m).eval (x + (γ' + 1)) / (m.factorial : K) * μ ^ m *
            ((ascPochhammer K (n' - m)).eval (-x) / ((n' - m).factorial : K)) =
          (μ - 1) * ∑ m ∈ range (n' + 1), f m (x + 1) * μ ^ m * g (n' - m) x := by
        refine congrArg ((μ - 1) * ·) (sum_congr rfl fun m _ ↦ ?_)
        simp only [f, g, show x + (γ' + 1) = x + 1 + γ' by ring]
      have hRHS_eq :
          (∑ m ∈ range (n' + 1 + 1),
            (ascPochhammer K m).eval (x + 1 + γ') / (m.factorial : K) * μ ^ m *
              ((ascPochhammer K (n' + 1 - m)).eval (-(x + 1)) / ((n' + 1 - m).factorial : K))) -
          (∑ m ∈ range (n' + 1 + 1),
            (ascPochhammer K m).eval (x + γ') / (m.factorial : K) * μ ^ m *
              ((ascPochhammer K (n' + 1 - m)).eval (-x) / ((n' + 1 - m).factorial : K))) =
          (∑ m ∈ range (n' + 2), f m (x + 1) * μ ^ m * g (n' + 1 - m) (x + 1)) -
          (∑ m ∈ range (n' + 2), f m x * μ ^ m * g (n' + 1 - m) x) := rfl
      rw [hLHS_eq, hRHS_eq, hsplit]
      have hs1 : (∑ m ∈ range (n' + 2), f m (x + 1) * μ ^ m *
            (g (n' + 1 - m) (x + 1) - g (n' + 1 - m) x)) =
          -(∑ m ∈ range (n' + 1), f m (x + 1) * μ ^ m * g (n' - m) x) := by
        rw [sum_range_succ]; simp only [g, Nat.sub_self, ascPochhammer_zero, eval_one, sub_self,
          mul_zero, add_zero, ← sum_neg_distrib]
        refine sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≤ n' := Nat.lt_succ_iff.mp (mem_range.mp hm)
        rw [show n' + 1 - m = (n' - m) + 1 by omega, hg_diff]; ring
      have hs2 : (∑ m ∈ range (n' + 2), (f m (x + 1) - f m x) * μ ^ m * g (n' + 1 - m) x) =
          μ * (∑ m ∈ range (n' + 1), f m (x + 1) * μ ^ m * g (n' - m) x) := by
        rw [sum_range_succ']; simp only [f, ascPochhammer_zero, eval_one, Nat.factorial_zero,
          Nat.cast_one, div_one, sub_self, zero_mul, add_zero, mul_sum]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [Nat.add_sub_add_right, show x + 1 + γ' = (x + γ') + 1 by ring, hf_diff, pow_succ]; ring
      rw [hs1, hs2]; ring

/-- Three-term recurrence for the monic Charlier polynomials (unified for all `n : ℕ`). -/
theorem monicCharlier_ttrr {R : Type*} [CommRing R] (μ : R) (n : ℕ) :
    X * monicCharlier μ n =
      monicCharlier μ (n + 1) + C (charlierAlpha μ n) * monicCharlier μ n +
        C (charlierBeta μ n) * (if n = 0 then 0 else monicCharlier μ (n - 1)) := by
  cases n with
  | zero => simp [charlierAlpha_def, charlierBeta_def, monicCharlier_one]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, monicCharlier_eq_sum_choose_neg]
    refine ttrr_descPochhammer_of_coeff n (charlierAlpha μ (n + 1)) (charlierBeta μ (n + 1))
      (fun m j ↦ (m.choose j : R) * (-μ) ^ (m - j)) fun j _ ↦ ?_
    rw [charlierAlpha_def, charlierBeta_def]
    rcases j with _ | j
    · simp only [↓reduceIte, Nat.zero_le, Nat.cast_zero, zero_mul, add_zero,
        Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, pow_succ]; push_cast; ring
    · by_cases hj2 : j + 1 ≤ n
      · have hj1 : j ≤ n + 1 := by omega
        have hj1' : j + 1 ≤ n + 1 := by omega
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hj1, hj1', hj2]
        have hch1 : ((n + 2).choose (j + 1) : R) =
            ((n + 1).choose j : R) + ((n + 1).choose (j + 1) : R) := by
          simpa only [Nat.cast_add] using
            natCast_eq (R := R) (Nat.choose_succ_succ (n + 1) j)
        have hch2 : ((n + 1).choose (j + 1) : R) * ((n + 1 - (j + 1) : ℕ) : R) =
            ((n + 1 : ℕ) : R) * (n.choose (j + 1) : R) := by
          simpa only [Nat.cast_mul] using natCast_eq (R := R)
            ((choose_mul_sub_eq (n + 1) (j + 1)).trans (choose_succ_succ_mul n (j + 1)))
        rw [hch1, show n + 1 - j = (n - j) + 1 by omega,
          show n + 2 - (j + 1) = (n - j) + 1 by omega, show n + 1 - (j + 1) = n - j by omega,
          show n - j = (n - (j + 1)) + 1 by omega, pow_succ]
        have hcast : ((n - (j + 1) + 1 : ℕ) : R) = ((n + 1 : ℕ) : R) - ((j + 1 : ℕ) : R) := by
          rw [show n - (j + 1) + 1 = n + 1 - (j + 1) by omega, Nat.cast_sub hj1']
        have hstep : ((n + 1 : ℕ) : R) * μ * ((n.choose (j + 1) : R) * (-μ) ^ (n - (j + 1))) =
            -(((n + 1).choose (j + 1) : R) * ((n - (j + 1) + 1 : ℕ) : R) *
              ((-μ) ^ (n - (j + 1)) * -μ)) := by
          have hch2' : ((n + 1).choose (j + 1) : R) * ((n - (j + 1) + 1 : ℕ) : R) =
              ((n + 1 : ℕ) : R) * (n.choose (j + 1) : R) := by
            simpa [show n + 1 - (j + 1) = n - (j + 1) + 1 by omega] using hch2
          rw [hch2']; ring
        rw [hstep, hcast]; ring
      · have hor : j = n ∨ j = n + 1 ∨ n + 2 ≤ j := by omega
        rcases hor with hjn | hjn1 | hjgt
        · rw [hjn]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.le_succ, le_refl,
            Nat.not_succ_le_self, Nat.choose_self, Nat.sub_self, pow_zero, mul_one, mul_zero,
            add_zero]
          have hch1 : ((n + 2).choose (n + 1) : R) = ((n + 1 : ℕ) : R) + 1 := by
            rw [Nat.choose_symm_add (a := n + 1) (b := 1), Nat.choose_one_right]; push_cast; ring
          have hch2 : ((n + 1).choose n : R) = ((n + 1 : ℕ) : R) := by
            rw [Nat.choose_symm_add (a := n) (b := 1), Nat.choose_one_right]
          rw [hch1, hch2, show n + 1 - n = 1 by omega, show n + 2 - (n + 1) = 1 by omega, pow_one]
          push_cast; ring
        · rw [hjn1]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, le_refl,
            Nat.not_succ_le_self, show ¬ n + 2 ≤ n by omega, Nat.choose_self, Nat.sub_self,
            pow_zero, mul_one, mul_zero, add_zero]
        · simp [show ¬ j ≤ n + 1 by omega, show ¬ j + 1 ≤ n + 1 by omega,
            show ¬ j + 1 ≤ n by omega, Nat.choose_eq_zero_of_lt (by omega : n + 2 < j + 1)]

/-- Unified three-term recurrence for the monic Charlier polynomials (using truncated `n - 1`). -/
theorem monicCharlier_ttrr_nat {R : Type*} [CommRing R] (μ : R) (n : ℕ) :
    X * monicCharlier μ n =
      monicCharlier μ (n + 1) + C (charlierAlpha μ n) * monicCharlier μ n +
        C (charlierBeta μ n) * monicCharlier μ (n - 1) := by
  have h := monicCharlier_ttrr μ n
  cases n with | zero => simpa [charlierBeta_def] using h | succ n => simpa using h

/-- Three-term recurrence for the monic Meixner polynomials (for `μ ≠ 1`). -/
theorem monicMeixner_ttrr {K : Type*} [Field K] {μ : K} (hμ1 : μ ≠ 1) (γ : K) (n : ℕ) :
    X * monicMeixner K γ μ n =
      monicMeixner K γ μ (n + 1) + C (meixnerAlpha γ μ n) * monicMeixner K γ μ n +
        C (meixnerBeta γ μ n) * (if n = 0 then 0 else monicMeixner K γ μ (n - 1)) := by
  have h1m : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.symm
  have hm1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  cases n with
  | zero =>
    rw [monicMeixner_zero, monicMeixner_one, meixnerAlpha_def, meixnerBeta_def]
    simp only [↓reduceIte, Nat.cast_zero, zero_mul, zero_add, zero_div, map_zero, mul_zero,
      add_zero, mul_one]
    rw [add_assoc, ← map_add, show γ * (μ / (μ - 1)) + μ * γ / (1 - μ) = 0 by
      field_simp [hm1, h1m]; ring, map_zero, add_zero]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, monicMeixner_def]
    set t : K := μ / (μ - 1)
    refine ttrr_descPochhammer_of_coeff n (meixnerAlpha γ μ (n + 1)) (meixnerBeta γ μ (n + 1))
      (fun m j ↦ (m.choose j : K) * (ascPochhammer K (m - j)).eval (γ + (j : K)) * t ^ (m - j))
      fun j _ ↦ ?_
    have hα : meixnerAlpha γ μ (n + 1) =
        ((n + 1 : ℕ) : K) - t * (2 * ((n + 1 : ℕ) : K) + γ) := by
      rw [meixnerAlpha_def]; simp [t]; field_simp [h1m, hm1]; ring
    have hβ : meixnerBeta γ μ (n + 1) =
        ((n + 1 : ℕ) : K) * (((n + 1 : ℕ) : K) - 1 + γ) * t * (t - 1) := by
      rw [meixnerBeta_def]; simp [t]; field_simp [hm1]; ring
    rw [hα, hβ]
    rcases j with _ | j
    · simp only [↓reduceIte, Nat.zero_le, Nat.cast_zero, zero_mul, add_zero,
        Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul]
      rw [ascPochhammer_succ_right (S := K) (n := n + 1), eval_mul, eval_add, eval_X, eval_natCast,
        ascPochhammer_succ_right (S := K) (n := n), eval_mul, eval_add, eval_X, eval_natCast,
        pow_succ t (n + 1), pow_succ t n]; push_cast; ring
    · by_cases hj2 : j + 1 ≤ n
      · have hj1 : j ≤ n + 1 := by omega
        have hj1' : j + 1 ≤ n + 1 := by omega
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hj1, hj1', hj2]
        set r : ℕ := n - (j + 1)
        rw [show n + 1 - j = r + 2 by omega, show n + 1 - (j + 1) = r + 1 by omega,
          show n + 2 - (j + 1) = r + 2 by omega]
        set P : K := (ascPochhammer K r).eval (γ + ((j + 1 : ℕ) : K))
        have hA1 : (ascPochhammer K (r + 2)).eval (γ + (j : K)) =
            (γ + (j : K)) * (P * (γ + ((j + 1 : ℕ) : K) + (r : K))) := by
          rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
            ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast,
            show γ + (j : K) + 1 = γ + ((j + 1 : ℕ) : K) by push_cast; ring]
        have hA2 : (ascPochhammer K (r + 1)).eval (γ + ((j + 1 : ℕ) : K)) =
            P * (γ + ((j + 1 : ℕ) : K) + (r : K)) := by
          rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
        have hA3 : (ascPochhammer K (r + 2)).eval (γ + ((j + 1 : ℕ) : K)) =
            P * (γ + ((j + 1 : ℕ) : K) + (r : K)) *
              (γ + ((j + 1 : ℕ) : K) + ((r + 1 : ℕ) : K)) := by
          rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, hA2]
        have hch1 : ((n + 2).choose (j + 1) : K) =
            ((n + 1).choose j : K) + ((n + 1).choose (j + 1) : K) := by
          simpa only [Nat.cast_add] using
            natCast_eq (R := K) (Nat.choose_succ_succ (n + 1) j)
        have hB1 : ((n + 1).choose j : K) * ((r + 2 : ℕ) : K) =
            ((n + 1).choose (j + 1) : K) * ((j + 1 : ℕ) : K) := by
          have h := choose_mul_sub_eq (n + 1) j
          rw [show n + 1 - j = r + 2 by omega] at h
          simpa only [Nat.cast_mul] using natCast_eq (R := K) h
        have hB2 : ((n + 1).choose (j + 1) : K) * ((r + 1 : ℕ) : K) =
            ((n + 1 : ℕ) : K) * (n.choose (j + 1) : K) := by
          have h1 := choose_mul_sub_eq (n + 1) (j + 1)
          rw [show n + 1 - (j + 1) = r + 1 by omega] at h1
          simpa only [Nat.cast_mul] using
            natCast_eq (R := K) (h1.trans (choose_succ_succ_mul n (j + 1)))
        have hnr : ((n : ℕ) : K) = ((j + 1 : ℕ) : K) + (r : K) := by
          simpa only [Nat.cast_add] using natCast_eq (R := K) (show n = (j + 1) + r by omega)
        have h1 : (((n + 1).choose j : K) *
            ((γ + (j : K)) - (γ + ((j + 1 : ℕ) : K) + ((r + 1 : ℕ) : K)))) =
            -((n + 1).choose (j + 1) : K) * ((j + 1 : ℕ) : K) := by
          rw [show (γ + (j : K)) - (γ + ((j + 1 : ℕ) : K) + ((r + 1 : ℕ) : K)) =
            -((r + 2 : ℕ) : K) by push_cast; ring, mul_neg, hB1]; ring
        rw [hA1, hA2, hA3, hch1, pow_succ t (r + 1), pow_succ t r]
        apply eq_of_sub_eq_zero
        calc _ = P * (t ^ r * t) * (
              t * (γ + ((j + 1 : ℕ) : K) + (r : K)) *
                (((n + 1).choose j : K) *
                  ((γ + (j : K)) - (γ + ((j + 1 : ℕ) : K) + ((r + 1 : ℕ) : K)))) +
              ((n + 1).choose (j + 1) : K) * (γ + ((j + 1 : ℕ) : K) + (r : K)) *
                (((j + 1 : ℕ) : K) - t * (γ + ((j + 1 : ℕ) : K) + ((r + 1 : ℕ) : K)) -
                  (((n + 1 : ℕ) : K) - t * (2 * ((n + 1 : ℕ) : K) + γ))) -
              ((n + 1 : ℕ) : K) * (n.choose (j + 1) : K) *
                (((n + 1 : ℕ) : K) - 1 + γ) * (t - 1)) := by ring
          _ = P * (t ^ r * t) * (
              t * (γ + ((j + 1 : ℕ) : K) + (r : K)) *
                (-((n + 1).choose (j + 1) : K) * ((j + 1 : ℕ) : K)) +
              ((n + 1).choose (j + 1) : K) * (γ + ((j + 1 : ℕ) : K) + (r : K)) *
                (((j + 1 : ℕ) : K) - t * (γ + ((j + 1 : ℕ) : K) + ((r + 1 : ℕ) : K)) -
                  (((n + 1 : ℕ) : K) - t * (2 * ((n + 1 : ℕ) : K) + γ))) -
              ((n + 1).choose (j + 1) : K) * ((r + 1 : ℕ) : K) *
                (((n + 1 : ℕ) : K) - 1 + γ) * (t - 1)) := by rw [h1, ← hB2]
          _ = 0 := by rw [Nat.cast_add_one n, hnr]; push_cast; ring
      · have hor : j = n ∨ j = n + 1 ∨ n + 2 ≤ j := by omega
        rcases hor with hjn | hjn1 | hjgt
        · rw [hjn]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.le_succ, le_refl,
            Nat.not_succ_le_self, Nat.choose_self, Nat.sub_self, ascPochhammer_zero, eval_one,
            pow_zero, mul_one, mul_zero, add_zero]
          have hch1 : ((n + 2).choose (n + 1) : K) = ((n + 1 : ℕ) : K) + 1 := by
            rw [Nat.choose_symm_add (a := n + 1) (b := 1), Nat.choose_one_right]; push_cast; ring
          have hch2 : ((n + 1).choose n : K) = ((n + 1 : ℕ) : K) := by
            rw [Nat.choose_symm_add (a := n) (b := 1), Nat.choose_one_right]
          rw [hch1, hch2, show n + 1 - n = 1 by omega, show n + 2 - (n + 1) = 1 by omega,
            ascPochhammer_one, pow_one]
          simp only [eval_X]; push_cast; ring
        · rw [hjn1]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, le_refl,
            Nat.not_succ_le_self, show ¬ n + 2 ≤ n by omega, Nat.choose_self, Nat.sub_self,
            ascPochhammer_zero, eval_one, pow_zero, mul_one, mul_zero, add_zero]
        · simp [show ¬ j ≤ n + 1 by omega, show ¬ j + 1 ≤ n + 1 by omega,
            show ¬ j + 1 ≤ n by omega, Nat.choose_eq_zero_of_lt (by omega : n + 2 < j + 1)]

/-- Unified three-term recurrence for the monic Meixner polynomials (for `μ ≠ 1`). -/
theorem monicMeixner_ttrr_nat {K : Type*} [Field K] {μ : K} (hμ1 : μ ≠ 1) (γ : K) (n : ℕ) :
    X * monicMeixner K γ μ n =
      monicMeixner K γ μ (n + 1) + C (meixnerAlpha γ μ n) * monicMeixner K γ μ n +
        C (meixnerBeta γ μ n) * monicMeixner K γ μ (n - 1) := by
  have h := monicMeixner_ttrr hμ1 γ n
  cases n with | zero => simpa [meixnerBeta_def] using h | succ n => simpa using h

/-- Second-order difference equation for monic Charlier polynomials. -/
theorem monicCharlier_sode {R : Type*} [CommRing R] (μ : R) (n : ℕ) :
    charlierSigma R * fwdDiffPoly (bwdDiffPoly (monicCharlier μ n)) +
      charlierTau μ * fwdDiffPoly (monicCharlier μ n) +
      C (charlierLambda R n) * monicCharlier μ n = 0 := by
  rw [charlierSigma_def, charlierTau_def, charlierLambda_def, monicCharlier_eq_sum_choose_neg,
    show (C μ - X : R[X]) = C (-1 : R) * X + C μ by simp only [map_neg, map_one]; ring,
    sode_descPochhammer_sum n (-1) μ (n : R) (by ring)]
  refine sum_eq_zero fun k hk ↦ ?_
  have hlt : k < n := mem_range.mp hk
  have hch : (n.choose k : R) * ((n - k : ℕ) : R) =
      (n.choose (k + 1) : R) * ((k + 1 : ℕ) : R) := by
    simpa only [Nat.cast_mul] using natCast_eq (R := R) (choose_mul_sub_eq n k)
  have hcast : ((n - k : ℕ) : R) = (n : R) - (k : R) := Nat.cast_sub (le_of_lt hlt)
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hcoeff : (n.choose k : R) * (-μ) ^ (n - k) * (-1 * (k : R) + (n : R)) +
      (n.choose (k + 1) : R) * (-μ) ^ (n - (k + 1)) *
        (((k + 1 : ℕ) : R) * (-1 * (k : R) + (k : R) + μ)) = 0 := by
    rw [show (-1 * (k : R) + (n : R)) = ((n - k : ℕ) : R) by rw [hcast]; ring, hsub, pow_succ]
    calc (n.choose k : R) * ((-μ) ^ (n - (k + 1)) * -μ) * ((n - (k + 1) + 1 : ℕ) : R) +
          (n.choose (k + 1) : R) * (-μ) ^ (n - (k + 1)) *
            (((k + 1 : ℕ) : R) * (-1 * (k : R) + (k : R) + μ))
        = (-μ) ^ (n - (k + 1)) * μ *
            ((n.choose (k + 1) : R) * ((k + 1 : ℕ) : R) -
              (n.choose k : R) * ((n - (k + 1) + 1 : ℕ) : R)) := by ring
      _ = 0 := by rw [← hsub, hch, sub_self, mul_zero]
  rw [hcoeff, map_zero, zero_mul]

/-- Second-order difference equation for monic Meixner polynomials (for `μ ≠ 1`). -/
theorem monicMeixner_sode {K : Type*} [Field K] {μ : K} (hμ1 : μ ≠ 1) (γ : K) (n : ℕ) :
    meixnerSigma K * fwdDiffPoly (bwdDiffPoly (monicMeixner K γ μ n)) +
      meixnerTau γ μ * fwdDiffPoly (monicMeixner K γ μ n) +
      C (meixnerLambda μ n) * monicMeixner K γ μ n = 0 := by
  have hm1 : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  rw [meixnerSigma_def, meixnerTau_def, meixnerLambda_def, monicMeixner_def,
    sode_descPochhammer_sum n (μ - 1) (μ * γ) ((1 - μ) * (n : K)) (by ring)]
  refine sum_eq_zero fun k hk ↦ ?_
  have hlt : k < n := mem_range.mp hk
  have hch : (n.choose k : K) * ((n - k : ℕ) : K) =
      (n.choose (k + 1) : K) * ((k + 1 : ℕ) : K) := by
    simpa only [Nat.cast_mul] using natCast_eq (R := K) (choose_mul_sub_eq n k)
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hcast : ((n - k : ℕ) : K) = (n : K) - (k : K) := Nat.cast_sub (le_of_lt hlt)
  have hasc : (ascPochhammer K (n - k)).eval (γ + (k : K)) =
      (γ + (k : K)) * (ascPochhammer K (n - (k + 1))).eval (γ + ((k + 1 : ℕ) : K)) := by
    rw [hsub, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
      show γ + (k : K) + 1 = γ + ((k + 1 : ℕ) : K) by push_cast; ring]
  have hcancel : (μ / (μ - 1)) * (1 - μ) = -μ := by field_simp [hm1]; ring
  have hcoeff :
      ((n.choose k : K) * (ascPochhammer K (n - k)).eval (γ + (k : K)) *
          (μ / (μ - 1)) ^ (n - k)) * ((μ - 1) * (k : K) + (1 - μ) * (n : K)) +
        ((n.choose (k + 1) : K) * (ascPochhammer K (n - (k + 1))).eval (γ + ((k + 1 : ℕ) : K)) *
          (μ / (μ - 1)) ^ (n - (k + 1))) *
          (((k + 1 : ℕ) : K) * ((μ - 1) * (k : K) + (k : K) + μ * γ)) = 0 := by
    rw [show (μ - 1) * (k : K) + (1 - μ) * (n : K) = (1 - μ) * ((n - k : ℕ) : K) by
      rw [hcast]; ring, hasc, hsub, pow_succ]
    calc _ = (ascPochhammer K (n - (k + 1))).eval (γ + ((k + 1 : ℕ) : K)) *
            (μ / (μ - 1)) ^ (n - (k + 1)) * (γ + (k : K)) *
            ((n.choose k : K) * ((n - (k + 1) + 1 : ℕ) : K) * ((μ / (μ - 1)) * (1 - μ)) +
              (n.choose (k + 1) : K) * ((k + 1 : ℕ) : K) * μ) := by ring
      _ = 0 := by rw [← hsub, hch, hcancel]; ring
  rw [hcoeff, map_zero, zero_mul]

end StructuralProperties

end Papers.arxiv_2608_27495
