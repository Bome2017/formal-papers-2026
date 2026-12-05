/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxuan Chen, Chance Crigler, Shengtao
   Ding, Dana Paquin, Julian Schennach, "On the magic positivity of the Ehrhart polynomials of
   dilated base polytope of minimal matroid", arXiv:2610.32050,
   https://arxiv.org/abs/2610.32050. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32050.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Rank Sharpness Verification ($3 \le n \le 20$) and Explicit $n = 3$ Examples

This module formalizes the symbolic magic-basis verification for $3 \le n \le 20$ and the explicit
$n = 3$ magic-basis expansions from `Magic_Positivity.tex`
(`arXiv:2610.32050v1`, `arXiv:2610.32050`), verified entirely under standard Lean axioms using
kernel computation on denominator-cleared integer polynomial lists.

## Main declarations

- `Papers.«arxiv-2610.32050».Dpoly_sharp_half_isMagicPositive`,
  `Papers.«arxiv-2610.32050».Dpoly_sharp_half_succ_not_isMagicPositive`,
  `Papers.«arxiv-2610.32050».Dpoly_sharp_three_to_twenty`: for every $3 \le n \le 20$,
  $D_{k,n}((n - k)x)$ is magic positive at $k = \lfloor n / 2 \rfloor$ and fails to be magic
  positive at $k = \lfloor n / 2 \rfloor + 1$.
- `Papers.«arxiv-2610.32050».minimalMatroid_sharp_three_to_twenty`,
  `Papers.«arxiv-2610.32050».minimalMatroid_mIndex_sharp_three_to_twenty`: corresponding dilated
  base-polytope magic positivity and $m$-index bounds for $T_{\lfloor n/2 \rfloor, n}$ and
  $T_{\lfloor n/2 \rfloor + 1, n}$ over $3 \le n \le 20$.
- `Papers.«arxiv-2610.32050».Dpoly_two_three_dilate_one_eq`,
  `Papers.«arxiv-2610.32050».Dpoly_two_three_dilate_one`,
  `Papers.«arxiv-2610.32050».Dpoly_one_three_dilate_two_eq`,
  `Papers.«arxiv-2610.32050».Dpoly_one_three_dilate_two`: explicit magic-basis expansions and
  $m$-index evaluations for $(k, n) = (2, 3)$ and $(k, n) = (1, 3)$.
- `Papers.«arxiv-2610.32050».not_forall_minimalMatroid_isDilateMagicPositive_sub`,
  `Papers.«arxiv-2610.32050».not_forall_minimalMatroid_mIndex_eq_sub`: sharpness of the upper
  rank bound $k \le \lfloor n / 2 \rfloor$ in Konoike's minimal matroid $m$-index conjecture.

## Source correspondence

In `Magic_Positivity.tex` (`arXiv:2610.32050v1`):
- Theorem 3 (`\label{thm: sharp}`, lines 259–263) and Section 4 symbolic expansion
  (lines 733–738): `Dpoly_sharp_half_isMagicPositive`,
  `Dpoly_sharp_half_succ_not_isMagicPositive`, `Dpoly_sharp_three_to_twenty`,
  `minimalMatroid_sharp_three_to_twenty`, `minimalMatroid_mIndex_sharp_three_to_twenty`.
- Section 4, Example 1 (lines 739–769): `Dpoly_two_three_dilate_one_eq`,
  `Dpoly_two_three_dilate_one`, `Dpoly_one_three_dilate_two_eq`, `Dpoly_one_three_dilate_two`,
  `not_forall_minimalMatroid_isDilateMagicPositive_sub`,
  `not_forall_minimalMatroid_mIndex_eq_sub`.
-/

public section

namespace Papers.arxiv_2610_32050

open Polynomial Matroid

/-! ### 1. Magic-Basis Lift of Critical-Dilate Generating Polynomials -/

/-- Maps a polynomial `P` of degree at most `d` to $\sum_{i=0}^d [X^i]P \cdot X^i(X+1)^{d-i}$. -/
private noncomputable def magicLift (d : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (d + 1), C (P.coeff i) * Polynomial.magicBasis ℝ d i

private lemma natDegree_magicLift_le (d : ℕ) (P : ℝ[X]) :
    (magicLift d P).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  exact (natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_magicBasis_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private lemma magicCoeff_magicLift_of_le (d : ℕ) (P : ℝ[X]) {i : ℕ} (hi : i ≤ d) :
    (magicLift d P).magicCoeff d i = P.coeff i :=
  Polynomial.magicCoeff_eq_of_eq_sum P.coeff rfl hi

private lemma magicCoeff_magicLift_eq_coeff {d : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ d) (i : ℕ) :
    (magicLift d P).magicCoeff d i = P.coeff i := by
  by_cases hi : i ≤ d
  · exact magicCoeff_magicLift_of_le d P hi
  · have hgt : d < i := Nat.lt_of_not_ge hi
    rw [Polynomial.magicCoeff_of_gt hgt, coeff_eq_zero_of_natDegree_lt (hP.trans_lt hgt)]

private lemma magicLift_zero_deg_one : magicLift 0 1 = 1 := by
  simp [magicLift]

private lemma magicLift_zero (d : ℕ) : magicLift d 0 = 0 := by
  simp [magicLift]

private lemma magicLift_add (d : ℕ) (P Q : ℝ[X]) :
    magicLift d (P + Q) = magicLift d P + magicLift d Q := by
  simp only [magicLift, coeff_add, map_add, add_mul, Finset.sum_add_distrib]

private lemma magicLift_C_mul (d : ℕ) (c : ℝ) (P : ℝ[X]) :
    magicLift d (C c * P) = C c * magicLift d P := by
  simp only [magicLift, coeff_C_mul, map_mul, mul_assoc, Finset.mul_sum]

private lemma magicLift_sum_range (f : ℕ → ℝ[X]) (m d : ℕ) :
    magicLift d (∑ j ∈ Finset.range m, f j) = ∑ j ∈ Finset.range m, magicLift d (f j) := by
  induction m with
  | zero => simp [magicLift_zero]
  | succ m ih => rw [Finset.sum_range_succ, magicLift_add, ih, Finset.sum_range_succ]

private lemma magicLift_mul {d₁ d₂ : ℕ} {P Q : ℝ[X]} (hP : P.natDegree ≤ d₁)
    (hQ : Q.natDegree ≤ d₂) :
    magicLift (d₁ + d₂) (P * Q) = magicLift d₁ P * magicLift d₂ Q := by
  have hL : (magicLift (d₁ + d₂) (P * Q)).natDegree ≤ d₁ + d₂ :=
    natDegree_magicLift_le (d₁ + d₂) (P * Q)
  have hR : (magicLift d₁ P * magicLift d₂ Q).natDegree ≤ d₁ + d₂ :=
    natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_magicLift_le d₁ P) (natDegree_magicLift_le d₂ Q))
  rw [← Polynomial.magicCoeff_sum_magicBasis hL, ← Polynomial.magicCoeff_sum_magicBasis hR]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ d₁ + d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 2
  rw [magicCoeff_magicLift_of_le (d₁ + d₂) (P * Q) hkle, coeff_mul,
    Polynomial.magicCoeff_mul (natDegree_magicLift_le d₁ P) (natDegree_magicLift_le d₂ Q) hkle]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [magicCoeff_magicLift_eq_coeff hP, magicCoeff_magicLift_eq_coeff hQ]

private lemma natDegree_linear_le (a b : ℝ) : (C a + C b * X : ℝ[X]).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le b X).trans natDegree_X_le

private lemma magicLift_linear (a b : ℝ) :
    magicLift 1 (C a + C b * X) = C a * (X + 1) + C b * X := by
  have hC1 : (C a : ℝ[X]).coeff 1 = 0 := coeff_C_of_ne_zero one_ne_zero
  simp only [magicLift, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Polynomial.magicBasis_def, pow_zero, pow_one, Nat.sub_self, Nat.sub_zero,
    coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, coeff_X_one, hC1,
    mul_zero, add_zero, mul_one]
  ring

private lemma natDegree_pow_le_of_le_one {P : ℝ[X]} (hP : P.natDegree ≤ 1) (m : ℕ) :
    (P ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans (by simpa [Nat.mul_one] using Nat.mul_le_mul_left m hP)

private lemma magicLift_pow {P : ℝ[X]} (hP : P.natDegree ≤ 1) (m : ℕ) :
    magicLift m (P ^ m) = (magicLift 1 P) ^ m := by
  induction m with
  | zero => simp [magicLift_zero_deg_one]
  | succ m ih =>
    rw [pow_succ, show m + 1 = m + 1 from rfl,
      magicLift_mul (natDegree_pow_le_of_le_one hP m) hP, ih, pow_succ]

private lemma natDegree_prod_range_le_of_le_one {m : ℕ} {f : ℕ → ℝ[X]}
    (hf : ∀ i < m, (f i).natDegree ≤ 1) :
    (∏ i ∈ Finset.range m, f i).natDegree ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    exact natDegree_mul_le.trans
      (Nat.add_le_add (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)) (hf m (Nat.lt_succ_self m)))

private lemma magicLift_prod_range {m : ℕ} {f : ℕ → ℝ[X]}
    (hf : ∀ i < m, (f i).natDegree ≤ 1) :
    magicLift m (∏ i ∈ Finset.range m, f i) = ∏ i ∈ Finset.range m, magicLift 1 (f i) := by
  induction m with
  | zero => simp [magicLift_zero_deg_one]
  | succ m ih =>
    have hfm : ∀ i < m, (f i).natDegree ≤ 1 := fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
    rw [Finset.prod_range_succ,
      magicLift_mul (natDegree_prod_range_le_of_le_one hfm) (hf m (Nat.lt_succ_self m)),
      ih hfm, Finset.prod_range_succ]

private lemma prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∏ p ∈ Finset.Icc 1 m, f p = ∏ i ∈ Finset.range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih]

private lemma C_factorial_eq_prod_range (m : ℕ) :
    (C ((m.factorial : ℕ) : ℝ) : ℝ[X]) =
      ∏ i ∈ Finset.range m, (C ((i + 1 : ℕ) : ℝ) : ℝ[X]) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul, mul_comm, ih, Finset.prod_range_succ]

private lemma factorial_mul_Apoly {k n : ℕ} (hkn : k ≤ n) :
    C (((n - k).factorial : ℕ) : ℝ) * Apoly k n =
      ∏ i ∈ Finset.range (n - k),
        (C ((i + 1 : ℕ) : ℝ) + C (((n - k - (i + 1) : ℕ) : ℝ)) * X) := by
  set m := n - k
  rw [Apoly_def, show n - k = m from rfl, prod_Icc_one_eq_prod_range, C_factorial_eq_prod_range,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have him : i + 1 ≤ m := Finset.mem_range.mp hi
  have hsub : (n : ℝ) - (k : ℝ) = (m : ℝ) := (Nat.cast_sub hkn).symm
  have hne : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have hcoeff : ((i + 1 : ℕ) : ℝ) * (((m : ℝ) / ((i + 1 : ℕ) : ℝ)) - 1) =
      (((m - (i + 1) : ℕ) : ℝ)) := by
    rw [mul_sub, mul_div_cancel₀ _ hne, mul_one, Nat.cast_sub him]
  rw [hsub, mul_add, mul_one, ← mul_assoc, ← C_mul, hcoeff]

private lemma natDegree_Apoly_le {k n : ℕ} (hkn : k ≤ n) :
    (Apoly k n).natDegree ≤ n - k := by
  have hne : (((n - k).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← natDegree_C_mul hne, factorial_mul_Apoly hkn]
  exact natDegree_prod_range_le_of_le_one fun _ _ ↦ natDegree_linear_le _ _

private lemma magicLift_Apoly {k n : ℕ} (hkn : k ≤ n) :
    magicLift (n - k) (Apoly k n) = (Qpoly k n).comp (C ((n - k : ℕ) : ℝ) * X) := by
  set m := n - k
  have hfac : C ((m.factorial : ℕ) : ℝ) * magicLift m (Apoly k n) =
      ∏ i ∈ Finset.range m, (C (m : ℝ) * X + C ((i + 1 : ℕ) : ℝ)) := by
    rw [← magicLift_C_mul, factorial_mul_Apoly hkn,
      magicLift_prod_range (fun _ _ ↦ natDegree_linear_le _ _)]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have him : i + 1 ≤ m := Finset.mem_range.mp hi
    rw [magicLift_linear, show (((m - (i + 1) : ℕ) : ℝ)) = (m : ℝ) - ((i + 1 : ℕ) : ℝ) from
      Nat.cast_sub him, map_sub]
    ring
  have hQ : (Qpoly k n).comp (C (m : ℝ) * X) =
      C (((m.factorial : ℝ))⁻¹) *
        ∏ i ∈ Finset.range m, (C (m : ℝ) * X + C ((i + 1 : ℕ) : ℝ)) := by
    rw [Qpoly_def, show n - k = m from rfl, mul_comp, C_comp, prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [add_comp, X_comp, C_comp]
  have hne : ((m.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hQ, ← hfac, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, C_1, one_mul]

private lemma natDegree_Bpoly_le {k n : ℕ} (hk : 1 ≤ k) :
    (Bpoly k n).natDegree ≤ k - 1 := by
  rw [Bpoly_def]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have h1x : (1 - X : ℝ[X]) = C 1 + C (-1) * X := by simp [sub_eq_add_neg]
  have hd1 : ((1 - X : ℝ[X]) ^ (k - 1 - j)).natDegree ≤ k - 1 - j := by
    rw [h1x]
    exact natDegree_pow_le_of_le_one (natDegree_linear_le _ _) (k - 1 - j)
  have hd2 :
      (∏ i ∈ Finset.range j,
        (C ((j - i : ℕ) : ℝ) + C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X)).natDegree ≤ j :=
    natDegree_prod_range_le_of_le_one fun _ _ ↦ natDegree_linear_le _ _
  rw [mul_assoc]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le.trans (Nat.add_le_add hd1 hd2)).trans
    (by omega))

private lemma magicLift_Bpoly {k n : ℕ} (hk : 1 ≤ k) :
    magicLift (k - 1) (Bpoly k n) = (Spoly k n).comp (C ((n - k : ℕ) : ℝ) * X) := by
  have h1x : (1 - X : ℝ[X]) = C 1 + C (-1) * X := by simp [sub_eq_add_neg]
  have h1x_deg : (1 - X : ℝ[X]).natDegree ≤ 1 := h1x ▸ natDegree_linear_le 1 (-1)
  have h1x_lift : magicLift 1 (1 - X) = 1 := by
    rw [h1x, magicLift_linear, map_one, map_neg, map_one]
    ring
  rw [Bpoly_def, Spoly_def, sum_comp, magicLift_sum_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  rw [mul_assoc, magicLift_C_mul, mul_comp, C_comp, prod_comp]
  congr 1
  have hsplit : k - 1 = (k - 1 - j) + j := by omega
  have hd1 : ((1 - X : ℝ[X]) ^ (k - 1 - j)).natDegree ≤ k - 1 - j :=
    natDegree_pow_le_of_le_one h1x_deg (k - 1 - j)
  have hd2 :
      (∏ i ∈ Finset.range j,
        (C ((j - i : ℕ) : ℝ) + C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X)).natDegree ≤ j :=
    natDegree_prod_range_le_of_le_one fun _ _ ↦ natDegree_linear_le _ _
  nth_rw 1 [hsplit]
  rw [magicLift_mul hd1 hd2, magicLift_pow h1x_deg, h1x_lift, one_pow, one_mul,
    magicLift_prod_range (fun _ _ ↦ natDegree_linear_le _ _)]
  have hfactors :
      (∏ i ∈ Finset.range j,
        magicLift 1 (C ((j - i : ℕ) : ℝ) + C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X)) =
      ∏ i ∈ Finset.range j, (C ((n - k : ℕ) : ℝ) * X + C ((j - i : ℕ) : ℝ)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := (Finset.mem_range.mp hi).le
    rw [magicLift_linear]
    have hji : ((j - i : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub hij
    have hlin : C ((j : ℝ) - (i : ℝ)) * (X + 1) + C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X =
        C ((n - k : ℕ) : ℝ) * X + C ((j : ℝ) - (i : ℝ)) := by
      simp only [map_sub, map_add]
      ring
    rw [hji, hlin]
  rw [hfactors,
    ← Finset.prod_range_reflect
      (fun i ↦ (X + C ((i + 1 : ℕ) : ℝ) : ℝ[X]).comp (C ((n - k : ℕ) : ℝ) * X)) j]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hij : i < j := Finset.mem_range.mp hi
  rw [add_comp, X_comp, C_comp, show j - 1 - i + 1 = j - i by omega]

private lemma Dpoly_critical_eq_magicLift {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (Dpoly k n).comp (C ((n - k : ℕ) : ℝ) * X) =
      C (((n - 1).choose (k - 1) : ℝ)⁻¹) * magicLift (n - 1) (Apoly k n * Bpoly k n) := by
  have hdeg : n - 1 = (n - k) + (k - 1) := by omega
  rw [Dpoly_eq_mul, mul_comp, C_comp, mul_comp, hdeg,
    magicLift_mul (natDegree_Apoly_le hkn.le) (natDegree_Bpoly_le hk),
    magicLift_Apoly hkn.le, magicLift_Bpoly hk]

private lemma Dpoly_critical_natDegree {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ((Dpoly k n).comp (C ((n - k : ℕ) : ℝ) * X)).natDegree = n - 1 := by
  have hσ : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlin : (C ((n - k : ℕ) : ℝ) * X : ℝ[X]).natDegree = 1 := by
    rw [natDegree_C_mul hσ, natDegree_X]
  rw [natDegree_comp, hlin, mul_one, natDegree_Dpoly hk hkn]

private lemma Dpoly_critical_isMagicPositive_iff_coeff {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ((Dpoly k n).comp (C ((n - k : ℕ) : ℝ) * X)).IsMagicPositive ↔
      ∀ u ≤ n - 1, 0 ≤ (Apoly k n * Bpoly k n).coeff u := by
  have hc : 0 < (((n - 1).choose (k - 1) : ℝ)⁻¹) := by
    have := Nat.choose_pos (by omega : k - 1 ≤ n - 1)
    positivity
  rw [Polynomial.isMagicPositive_iff_of_natDegree_eq (Dpoly_critical_natDegree hk hkn),
    Polynomial.isMagicPositiveAt_def,
    and_iff_right (Dpoly_critical_natDegree hk hkn).le]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · have hmul := h u hu
    rw [Dpoly_critical_eq_magicLift hk hkn, Polynomial.magicCoeff_C_mul,
      magicCoeff_magicLift_of_le _ _ hu] at hmul
    exact nonneg_of_mul_nonneg_right hmul hc
  · rw [Dpoly_critical_eq_magicLift hk hkn, Polynomial.magicCoeff_C_mul,
      magicCoeff_magicLift_of_le _ _ hu]
    exact mul_nonneg hc.le (h u hu)

/-! ### 2. Computable Integer Polynomial Arithmetic for Kernel Verification -/

private def polyAddZ : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: polyAddZ as bs

private def polySmulZ (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (c * a) :: polySmulZ c as

private def polyMulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => polyAddZ (polySmulZ a bs) (0 :: polyMulZ as bs)

private def polyPowZ (as : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | m + 1 => polyMulZ (polyPowZ as m) as

private def polyProdRangeZ (f : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | m + 1 => polyMulZ (polyProdRangeZ f m) (f m)

private def polySumRangeZ (f : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => []
  | m + 1 => polyAddZ (polySumRangeZ f m) (f m)

private noncomputable def toPolyR : List ℤ → ℝ[X]
  | [] => 0
  | a :: as => C (a : ℝ) + X * toPolyR as

private lemma toPolyR_polyAddZ (as bs : List ℤ) :
    toPolyR (polyAddZ as bs) = toPolyR as + toPolyR bs := by
  induction as generalizing bs with
  | nil => simp [polyAddZ, toPolyR]
  | cons a as ih =>
    cases bs with
    | nil => simp [polyAddZ, toPolyR]
    | cons b bs =>
      simp only [polyAddZ, toPolyR, ih bs, Int.cast_add, map_add]
      ring

private lemma toPolyR_polySmulZ (c : ℤ) (as : List ℤ) :
    toPolyR (polySmulZ c as) = C (c : ℝ) * toPolyR as := by
  induction as with
  | nil => simp [polySmulZ, toPolyR]
  | cons a as ih =>
    simp only [polySmulZ, toPolyR, ih, Int.cast_mul, map_mul]
    ring

private lemma toPolyR_polyMulZ (as bs : List ℤ) :
    toPolyR (polyMulZ as bs) = toPolyR as * toPolyR bs := by
  induction as with
  | nil => simp [polyMulZ, toPolyR]
  | cons a as ih =>
    simp only [polyMulZ, toPolyR_polyAddZ, toPolyR_polySmulZ, toPolyR, ih, Int.cast_zero,
      map_zero]
    ring

private lemma toPolyR_polyPowZ (as : List ℤ) (m : ℕ) :
    toPolyR (polyPowZ as m) = (toPolyR as) ^ m := by
  induction m with
  | zero => simp [polyPowZ, toPolyR]
  | succ m ih => rw [polyPowZ, toPolyR_polyMulZ, ih, pow_succ]

private lemma toPolyR_polyProdRangeZ (f : ℕ → List ℤ) (m : ℕ) :
    toPolyR (polyProdRangeZ f m) = ∏ i ∈ Finset.range m, toPolyR (f i) := by
  induction m with
  | zero => simp [polyProdRangeZ, toPolyR]
  | succ m ih => rw [polyProdRangeZ, toPolyR_polyMulZ, ih, Finset.prod_range_succ]

private lemma toPolyR_polySumRangeZ (f : ℕ → List ℤ) (m : ℕ) :
    toPolyR (polySumRangeZ f m) = ∑ i ∈ Finset.range m, toPolyR (f i) := by
  induction m with
  | zero => simp [polySumRangeZ, toPolyR]
  | succ m ih => rw [polySumRangeZ, toPolyR_polyAddZ, ih, Finset.sum_range_succ]

private lemma toPolyR_pair (a b : ℤ) :
    toPolyR [a, b] = C (a : ℝ) + C (b : ℝ) * X := by
  simp only [toPolyR, mul_zero, add_zero]
  ring

private lemma coeff_toPolyR (as : List ℤ) (u : ℕ) :
    (toPolyR as).coeff u = ((as[u]?.getD 0 : ℤ) : ℝ) := by
  induction as generalizing u with
  | nil => simp [toPolyR]
  | cons a as ih =>
    cases u with
    | zero => simp [toPolyR]
    | succ u =>
      simp only [toPolyR, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih u,
        List.getElem?_cons_succ]

/-! ### 3. Pascal-Row Binomials and Integer-Cleared Critical Polynomials -/

private def pascalNext : List ℕ → ℕ → List ℕ
  | [], prev => [prev]
  | x :: xs, prev => (prev + x) :: pascalNext xs x

private def pascalRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => pascalNext (pascalRow n) 0

private lemma getD_pascalNext_zero (xs : List ℕ) (prev : ℕ) :
    (pascalNext xs prev)[0]?.getD 0 = prev + xs[0]?.getD 0 := by
  cases xs <;> simp [pascalNext]

private lemma getD_pascalNext_succ (xs : List ℕ) (prev j : ℕ) :
    (pascalNext xs prev)[j + 1]?.getD 0 = xs[j]?.getD 0 + xs[j + 1]?.getD 0 := by
  induction xs generalizing prev j with
  | nil => simp [pascalNext]
  | cons x xs ih =>
    cases j with
    | zero => simp [pascalNext, getD_pascalNext_zero]
    | succ j => simp [pascalNext, ih x j]

private lemma getD_pascalRow (n j : ℕ) :
    (pascalRow n)[j]?.getD 0 = n.choose j := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [pascalRow]
  | succ n ih =>
    cases j with
    | zero => simp [pascalRow, getD_pascalNext_zero, ih 0]
    | succ j => rw [pascalRow, getD_pascalNext_succ, ih j, ih (j + 1), Nat.choose_succ_succ']

private def fastChoose (n j : ℕ) : ℕ :=
  (pascalRow n)[j]?.getD 0

private lemma fastChoose_eq (n j : ℕ) : fastChoose n j = n.choose j :=
  getD_pascalRow n j

private def risingFactFrom (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => risingFactFrom a d * (a + d)

private lemma factorial_mul_risingFactFrom (j d : ℕ) :
    j.factorial * risingFactFrom (j + 1) d = (j + d).factorial := by
  induction d with
  | zero => simp [risingFactFrom]
  | succ d ih =>
    rw [risingFactFrom, ← mul_assoc, ih, show j + (d + 1) = j + d + 1 by omega,
      Nat.factorial_succ, show j + 1 + d = j + d + 1 by omega, mul_comm]

private def intApolyList (m : ℕ) : List ℤ :=
  polyProdRangeZ (fun i ↦ [((i + 1 : ℕ) : ℤ), ((m - (i + 1) : ℕ) : ℤ)]) m

private def intBpolyTerm (k m j : ℕ) : List ℤ :=
  polySmulZ
    (((fastChoose (m - 1 + j) j * risingFactFrom (j + 1) (k - 1 - j) : ℕ) : ℤ))
    (polyMulZ
      (polyPowZ [1, -1] (k - 1 - j))
      (polyProdRangeZ (fun i ↦ [((j - i : ℕ) : ℤ), (i : ℤ) - (j : ℤ) + (m : ℤ)]) j))

private def intBpolyList (k m : ℕ) : List ℤ :=
  polySumRangeZ (intBpolyTerm k m) k

private def intCriticalList (k n : ℕ) : List ℤ :=
  polyMulZ (intApolyList (n - k)) (intBpolyList k (n - k))

private lemma toPolyR_intApolyList {k n : ℕ} (hkn : k ≤ n) :
    toPolyR (intApolyList (n - k)) = C (((n - k).factorial : ℕ) : ℝ) * Apoly k n := by
  rw [intApolyList, toPolyR_polyProdRangeZ, factorial_mul_Apoly hkn]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [toPolyR_pair, Int.cast_natCast, Int.cast_natCast]

private lemma toPolyR_intBpolyList {k n : ℕ} (hk : 1 ≤ k) :
    toPolyR (intBpolyList k (n - k)) = C (((k - 1).factorial : ℕ) : ℝ) * Bpoly k n := by
  rw [intBpolyList, toPolyR_polySumRangeZ, Bpoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have hrf : ((risingFactFrom (j + 1) (k - 1 - j) : ℕ) : ℝ) =
      (((k - 1).factorial : ℕ) : ℝ) * (j.factorial : ℝ)⁻¹ := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (factorial_mul_risingFactFrom j (k - 1 - j))
    rw [Nat.cast_mul, show j + (k - 1 - j) = k - 1 by omega] at hnat
    have hjne : (j.factorial : ℝ) ≠ 0 := by positivity
    calc ((risingFactFrom (j + 1) (k - 1 - j) : ℕ) : ℝ)
        = (((risingFactFrom (j + 1) (k - 1 - j) : ℕ) : ℝ) * (j.factorial : ℝ)) *
            (j.factorial : ℝ)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hjne, mul_one]
      _ = (((k - 1).factorial : ℕ) : ℝ) * (j.factorial : ℝ)⁻¹ := by rw [← hnat]; ring
  have h1x : toPolyR [1, -1] = (1 - X : ℝ[X]) := by
    rw [toPolyR_pair, Int.cast_one, Int.cast_neg, Int.cast_one, map_one, map_neg, map_one]
    ring
  have hprod :
      (∏ i ∈ Finset.range j, toPolyR [((j - i : ℕ) : ℤ), (i : ℤ) - (j : ℤ) + ((n - k : ℕ) : ℤ)]) =
      ∏ i ∈ Finset.range j,
        (C ((j - i : ℕ) : ℝ) + C ((i : ℝ) - (j : ℝ) + ((n - k : ℕ) : ℝ)) * X) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [toPolyR_pair]
    push_cast
    rfl
  rw [intBpolyTerm, toPolyR_polySmulZ, toPolyR_polyMulZ, toPolyR_polyPowZ, toPolyR_polyProdRangeZ,
    h1x, hprod, fastChoose_eq, Int.cast_natCast, Nat.cast_mul, hrf]
  simp only [map_mul]
  ring

private lemma coeff_intCriticalList {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (u : ℕ) :
    (((intCriticalList k n)[u]?.getD 0 : ℤ) : ℝ) =
      ((((n - k).factorial * (k - 1).factorial : ℕ) : ℝ)) * (Apoly k n * Bpoly k n).coeff u := by
  rw [← coeff_toPolyR, intCriticalList, toPolyR_polyMulZ, toPolyR_intApolyList hkn,
    toPolyR_intBpolyList hk]
  have hmul :
      (C (((n - k).factorial : ℕ) : ℝ) * Apoly k n) *
        (C (((k - 1).factorial : ℕ) : ℝ) * Bpoly k n) =
      C ((((n - k).factorial * (k - 1).factorial : ℕ) : ℝ)) * (Apoly k n * Bpoly k n) := by
    rw [Nat.cast_mul, map_mul]
    ring
  rw [hmul, coeff_C_mul]

private def checkMagicPos (k n : ℕ) : Bool :=
  (List.range n).all fun u ↦ decide (0 ≤ (intCriticalList k n)[u]?.getD 0)

private def checkNotMagicPos (k n : ℕ) : Bool :=
  (List.range n).any fun u ↦ decide ((intCriticalList k n)[u]?.getD 0 < 0)

private lemma isMagicPositive_of_checkMagicPos {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (h : checkMagicPos k n = true) :
    ((Dpoly k n).comp (C ((n - k : ℕ) : ℝ) * X)).IsMagicPositive := by
  rw [Dpoly_critical_isMagicPositive_iff_coeff hk hkn]
  intro u hu
  have hun : u ∈ List.range n := List.mem_range.mpr (by omega)
  have hdec : (0 : ℤ) ≤ (intCriticalList k n)[u]?.getD 0 :=
    of_decide_eq_true (List.all_eq_true.mp h u hun)
  have hR : (0 : ℝ) ≤ (((intCriticalList k n)[u]?.getD 0 : ℤ) : ℝ) := by exact_mod_cast hdec
  rw [coeff_intCriticalList hk hkn.le u] at hR
  have hpos : (0 : ℝ) < ((((n - k).factorial * (k - 1).factorial : ℕ) : ℝ)) := by
    have h1 : 0 < (n - k).factorial := Nat.factorial_pos _
    have h2 : 0 < (k - 1).factorial := Nat.factorial_pos _
    positivity
  exact nonneg_of_mul_nonneg_right hR hpos

private lemma not_isMagicPositive_of_checkNotMagicPos {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (h : checkNotMagicPos k n = true) :
    ¬ ((Dpoly k n).comp (C ((n - k : ℕ) : ℝ) * X)).IsMagicPositive := by
  rw [Dpoly_critical_isMagicPositive_iff_coeff hk hkn]
  obtain ⟨u, hun, hdec⟩ := List.any_eq_true.mp h
  have hlt : (intCriticalList k n)[u]?.getD 0 < 0 := of_decide_eq_true hdec
  have hR : (((intCriticalList k n)[u]?.getD 0 : ℤ) : ℝ) < 0 := by exact_mod_cast hlt
  rw [coeff_intCriticalList hk hkn.le u] at hR
  have hpos : (0 : ℝ) < ((((n - k).factorial * (k - 1).factorial : ℕ) : ℝ)) := by
    have h1 : 0 < (n - k).factorial := Nat.factorial_pos _
    have h2 : 0 < (k - 1).factorial := Nat.factorial_pos _
    positivity
  have hneg : (Apoly k n * Bpoly k n).coeff u < 0 := by
    by_contra hge
    have hnn : 0 ≤ (Apoly k n * Bpoly k n).coeff u := not_lt.mp hge
    exact (mul_nonneg hpos.le hnn).not_gt hR
  have hle : u ≤ n - 1 := by
    have := List.mem_range.mp hun
    omega
  exact fun hall ↦ hneg.not_ge (hall u hle)

/-! ### 4. Sharpness Verification for $3 \le n \le 20$ -/

private def checkSharpUpTo20 : Bool :=
  (List.range 21).all fun n ↦
    if n < 3 then true
    else checkMagicPos (n / 2) n && checkNotMagicPos (n / 2 + 1) n

private lemma checkSharpUpTo20_true : checkSharpUpTo20 = true := by decide

private lemma checkSharp_at {n : ℕ} (hn3 : 3 ≤ n) (hn20 : n ≤ 20) :
    checkMagicPos (n / 2) n = true ∧ checkNotMagicPos (n / 2 + 1) n = true := by
  have hmem : n ∈ List.range 21 := List.mem_range.mpr (by omega)
  have hall := List.all_eq_true.mp checkSharpUpTo20_true n hmem
  rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)] at hall
  exact Bool.and_eq_true _ _ |>.mp hall

/-- For every $n \in \{3, \ldots, 20\}$, the dilated Ehrhart polynomial $D_{k,n}((n - k)x)$ is
magic positive at the threshold rank $k = \lfloor n / 2 \rfloor$. -/
theorem Dpoly_sharp_half_isMagicPositive {n : ℕ} (hn3 : 3 ≤ n) (hn20 : n ≤ 20) :
    ((Dpoly (n / 2) n).comp (C ((n - n / 2 : ℕ) : ℝ) * X)).IsMagicPositive :=
  isMagicPositive_of_checkMagicPos (by omega) (by omega) (checkSharp_at hn3 hn20).1

/-- For every $n \in \{3, \ldots, 20\}$, the dilated Ehrhart polynomial $D_{k,n}((n - k)x)$ fails
to be magic positive immediately above the threshold at $k = \lfloor n / 2 \rfloor + 1$. -/
theorem Dpoly_sharp_half_succ_not_isMagicPositive {n : ℕ} (hn3 : 3 ≤ n) (hn20 : n ≤ 20) :
    ¬ ((Dpoly (n / 2 + 1) n).comp (C ((n - (n / 2 + 1) : ℕ) : ℝ) * X)).IsMagicPositive :=
  not_isMagicPositive_of_checkNotMagicPos (by omega) (by omega) (checkSharp_at hn3 hn20).2

/-- Sharpness of the middle-rank threshold for $3 \le n \le 20$: $D_{k,n}((n - k)x)$ is magic
positive when $k = \lfloor n / 2 \rfloor$, and fails to be magic positive when
$k = \lfloor n / 2 \rfloor + 1$. -/
theorem Dpoly_sharp_three_to_twenty {n : ℕ} (hn3 : 3 ≤ n) (hn20 : n ≤ 20) :
    ((Dpoly (n / 2) n).comp (C ((n - n / 2 : ℕ) : ℝ) * X)).IsMagicPositive ∧
      ¬ ((Dpoly (n / 2 + 1) n).comp (C ((n - (n / 2 + 1) : ℕ) : ℝ) * X)).IsMagicPositive :=
  ⟨Dpoly_sharp_half_isMagicPositive hn3 hn20,
    Dpoly_sharp_half_succ_not_isMagicPositive hn3 hn20⟩

/-- Geometric base-polytope formulation for $3 \le n \le 20$: the $(n - k)$-th dilate of
`minimalMatroid k n` is magic positive at $k = \lfloor n / 2 \rfloor$ and fails magic positivity
at $k = \lfloor n / 2 \rfloor + 1$. -/
theorem minimalMatroid_sharp_three_to_twenty {n : ℕ} (hn3 : 3 ≤ n) (hn20 : n ≤ 20) :
    (minimalMatroid (n / 2) n).IsDilateMagicPositive (n - n / 2) ∧
      ¬ (minimalMatroid (n / 2 + 1) n).IsDilateMagicPositive (n - (n / 2 + 1)) := by
  rw [minimalMatroid_isDilateMagicPositive_iff_Dpoly (by omega) (by omega),
    minimalMatroid_isDilateMagicPositive_iff_Dpoly (by omega) (by omega)]
  exact Dpoly_sharp_three_to_twenty hn3 hn20

/-- Resulting $m$-index bounds for $3 \le n \le 20$: `mIndex` is at most
$n - \lfloor n / 2 \rfloor$ at $k = \lfloor n / 2 \rfloor$, and strictly exceeds
$n - (\lfloor n / 2 \rfloor + 1)$ at $k = \lfloor n / 2 \rfloor + 1$. -/
theorem minimalMatroid_mIndex_sharp_three_to_twenty {n : ℕ} (hn3 : 3 ≤ n) (hn20 : n ≤ 20) :
    (minimalMatroid (n / 2) n).mIndex ≤ n - n / 2 ∧
      n - (n / 2 + 1) < (minimalMatroid (n / 2 + 1) n).mIndex := by
  obtain ⟨hpos, hneg⟩ := minimalMatroid_sharp_three_to_twenty hn3 hn20
  refine ⟨Matroid.mIndex_le_of_isDilateMagicPositive (by omega) hpos, ?_⟩
  have hle := Matroid.le_mIndex_of_not_isDilateMagicPositive
    (isEhrhartPositive_minimalMatroid (by omega) (by omega)) hneg
  omega

/-! ### 5. Explicit $n = 3$ Magic-Basis Expansions and Conjecture Sharpness -/

private lemma Dpoly_two_three_eq :
    Dpoly 2 3 = C (1 / 2 : ℝ) * ((X + 1) * (X + 2)) := by
  rw [Dpoly_eq_mul, Qpoly_def, Spoly_def]
  simp only [show (3 : ℕ) - 1 = 2 by decide, show (2 : ℕ) - 1 = 1 by decide,
    show (2 : ℕ).choose 1 = 2 by decide,
    Nat.factorial_one, Nat.cast_one, inv_one, C_1, one_mul, Finset.prod_range_one,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, show (1 : ℕ) - 1 = 0 by decide,
    Nat.choose_self, Nat.factorial_zero, mul_one, Finset.prod_range_zero, Nat.cast_ofNat]
  rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
  ring

private lemma Dpoly_one_three_eq :
    Dpoly 1 3 = C (1 / 2 : ℝ) * ((X + 1) * (X + 2)) := by
  rw [Dpoly_eq_mul, Qpoly_def, Spoly_def]
  simp only [show (3 : ℕ) - 1 = 2 by decide, show (1 : ℕ) - 1 = 0 by decide,
    Nat.choose_zero_right, Nat.cast_one, inv_one, C_1, one_mul,
    show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat, Finset.prod_range_succ,
    Finset.prod_range_zero, Finset.sum_range_one, Nat.add_zero, Nat.factorial_zero, mul_one,
    Nat.zero_add, show (1 : ℕ) + 1 = 2 by decide]
  rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num, show (C 2 : ℝ[X]) = 2 by rfl]

/-- Explicit degree-$2$ magic-basis identity for $D_{2,3}((3 - 2)x)$:
$D_{2,3}(x) = \frac{1}{2}\bigl(2(x + 1)^2 - x(x + 1)\bigr)$. -/
theorem Dpoly_two_three_dilate_one_eq :
    (Dpoly 2 3).comp (C ((3 - 2 : ℕ) : ℝ) * X) =
      C (1 / 2 : ℝ) * (C 2 * Polynomial.magicBasis ℝ 2 0 - Polynomial.magicBasis ℝ 2 1) := by
  have hcomp : (Dpoly 2 3).comp (C ((3 - 2 : ℕ) : ℝ) * X) = Dpoly 2 3 := by
    rw [show (3 - 2 : ℕ) = 1 by decide, Nat.cast_one, C_1, one_mul, comp_X]
  rw [hcomp, Dpoly_two_three_eq, Polynomial.magicBasis_def, Polynomial.magicBasis_def]
  simp only [pow_zero, one_mul, pow_one, Nat.sub_zero, show (2 : ℕ) - 1 = 1 by decide]
  rw [show (C (2 : ℝ) : ℝ[X]) = 2 by rfl]
  ring

/-- Explicit degree-$2$ magic-basis identity for $D_{1,3}((3 - 1)x)$:
$D_{1,3}(2x) = (x + 1)^2 + x(x + 1)$. -/
theorem Dpoly_one_three_dilate_two_eq :
    (Dpoly 1 3).comp (C ((3 - 1 : ℕ) : ℝ) * X) =
      Polynomial.magicBasis ℝ 2 0 + Polynomial.magicBasis ℝ 2 1 := by
  rw [show (3 - 1 : ℕ) = 2 by decide, Dpoly_one_three_eq, Polynomial.magicBasis_def,
    Polynomial.magicBasis_def, show (2 : ℝ[X]) = C 2 by rfl]
  simp only [pow_zero, one_mul, pow_one, Nat.sub_zero, show (2 : ℕ) - 1 = 1 by decide,
    mul_comp, C_comp, add_comp, X_comp, one_comp, Nat.cast_ofNat]
  have hfact : (C (2 : ℝ) * X + 1) * (C (2 : ℝ) * X + C (2 : ℝ)) =
      C (2 : ℝ) * ((X + 1) ^ 2 + X * (X + 1)) := by
    rw [show (C (2 : ℝ) : ℝ[X]) = 2 by rfl]
    ring
  rw [hfact, ← mul_assoc, ← C_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, C_1, one_mul]

/-- Complete analysis of the lowest-order supercritical case $(k, n) = (2, 3)$: explicit
magic-basis expansion with a negative $x(x + 1)$ coordinate, failure of magic positivity at the
$(3 - 2)$-th dilate, and $m$-index equal to $2$. -/
theorem Dpoly_two_three_dilate_one :
    (Dpoly 2 3).comp (C ((3 - 2 : ℕ) : ℝ) * X) =
        C (1 / 2 : ℝ) * (C 2 * Polynomial.magicBasis ℝ 2 0 - Polynomial.magicBasis ℝ 2 1) ∧
      ¬ ((Dpoly 2 3).comp (C ((3 - 2 : ℕ) : ℝ) * X)).IsMagicPositive ∧
      ¬ (minimalMatroid 2 3).IsDilateMagicPositive (3 - 2) ∧
      (minimalMatroid 2 3).mIndex = 2 := by
  have hdeg : ((Dpoly 2 3).comp (C ((3 - 2 : ℕ) : ℝ) * X)).natDegree = 2 :=
    Dpoly_critical_natDegree (by omega) (by omega)
  have hmc : ((Dpoly 2 3).comp (C ((3 - 2 : ℕ) : ℝ) * X)).magicCoeff 2 1 = -(1 / 2 : ℝ) := by
    rw [Dpoly_two_three_dilate_one_eq, Polynomial.magicCoeff_C_mul, Polynomial.magicCoeff_sub,
      Polynomial.magicCoeff_C_mul, Polynomial.magicCoeff_magicBasis (by omega),
      Polynomial.magicCoeff_magicBasis (by omega)]
    norm_num
  have hnot_poly : ¬ ((Dpoly 2 3).comp (C ((3 - 2 : ℕ) : ℝ) * X)).IsMagicPositive :=
    Polynomial.not_isMagicPositive_of_magicCoeff_neg (i := 1) hdeg (by omega)
      (by rw [hmc]; norm_num)
  have hnot_mat : ¬ (minimalMatroid 2 3).IsDilateMagicPositive (3 - 2) := by
    rwa [minimalMatroid_isDilateMagicPositive_iff_Dpoly (by omega) (by omega)]
  have hpos_two : (minimalMatroid 2 3).IsDilateMagicPositive 2 := by
    rw [minimalMatroid_isDilateMagicPositive_iff_Dpoly (by omega) (by omega),
      show Dpoly 2 3 = Dpoly 1 3 from Dpoly_two_three_eq.trans Dpoly_one_three_eq.symm]
    exact Dpoly_sharp_half_isMagicPositive (n := 3) le_rfl (by omega)
  have hm : (minimalMatroid 2 3).mIndex = 2 :=
    Matroid.mIndex_eq_of_isDilateMagicPositive (Dpoly_isEhrhartPoly (by omega) (by omega))
      (by omega) hpos_two fun _ ↦ hnot_mat
  exact ⟨Dpoly_two_three_dilate_one_eq, hnot_poly, hnot_mat, hm⟩

/-- Complete analysis of the lowest-order subcritical/critical case $(k, n) = (1, 3)$: explicit
magic-basis expansion with positive coordinates, magic positivity at the $(3 - 1)$-th dilate, and
$m$-index equal to $2 = 3 - 1$. -/
theorem Dpoly_one_three_dilate_two :
    (Dpoly 1 3).comp (C ((3 - 1 : ℕ) : ℝ) * X) =
        Polynomial.magicBasis ℝ 2 0 + Polynomial.magicBasis ℝ 2 1 ∧
      ((Dpoly 1 3).comp (C ((3 - 1 : ℕ) : ℝ) * X)).IsMagicPositive ∧
      (minimalMatroid 1 3).IsDilateMagicPositive (3 - 1) ∧
      (minimalMatroid 1 3).mIndex = 2 := by
  have hpos_poly : ((Dpoly 1 3).comp (C ((3 - 1 : ℕ) : ℝ) * X)).IsMagicPositive :=
    Dpoly_sharp_half_isMagicPositive (n := 3) le_rfl (by omega)
  have hpos_mat : (minimalMatroid 1 3).IsDilateMagicPositive (3 - 1) :=
    (minimalMatroid_isDilateMagicPositive_iff_Dpoly le_rfl (by omega) (3 - 1)).mpr hpos_poly
  have hnot_one : ¬ (minimalMatroid 1 3).IsDilateMagicPositive 1 := by
    rw [minimalMatroid_isDilateMagicPositive_iff_Dpoly le_rfl (by omega),
      show Dpoly 1 3 = Dpoly 2 3 from Dpoly_one_three_eq.trans Dpoly_two_three_eq.symm]
    exact Dpoly_two_three_dilate_one.2.1
  have hm : (minimalMatroid 1 3).mIndex = 2 :=
    Matroid.mIndex_eq_of_isDilateMagicPositive (Dpoly_isEhrhartPoly le_rfl (by omega))
      (by omega) hpos_mat fun _ ↦ hnot_one
  exact ⟨Dpoly_one_three_dilate_two_eq, hpos_poly, hpos_mat, hm⟩

/-- Magic positivity at the $(n - k)$-th dilate does not hold across the full nontrivial rank
range $1 \le k < n$, showing that the bound $k \le \lfloor n / 2 \rfloor$ is necessary. -/
theorem not_forall_minimalMatroid_isDilateMagicPositive_sub :
    ¬ ∀ k n : ℕ, 1 ≤ k → k < n → (minimalMatroid k n).IsDilateMagicPositive (n - k) :=
  fun h ↦ Dpoly_two_three_dilate_one.2.2.1 (h 2 3 (by omega) (by omega))

/-- Konoike's identity $m\text{-index}(B(T_{k,n})) = n - k$ does not extend to all $1 \le k < n$:
the rank bound $k \le \lfloor n / 2 \rfloor$ in `Matroid.MinimalMatroidMIndexConjecture` is sharp,
as witnessed at $(k, n) = (2, 3)$ where $m\text{-index}(B(T_{2,3})) = 2 \neq 3 - 2$. -/
theorem not_forall_minimalMatroid_mIndex_eq_sub :
    ¬ ∀ k n : ℕ, 1 ≤ k → k < n → (minimalMatroid k n).mIndex = n - k := by
  intro h
  have h23 := h 2 3 (by omega) (by omega)
  rw [Dpoly_two_three_dilate_one.2.2.2] at h23
  omega

end Papers.arxiv_2610_32050
