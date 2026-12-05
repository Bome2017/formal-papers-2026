module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, "Logarithms and
   Stirling numbers associated with delta series", arXiv:2602.00467,
   https://arxiv.org/abs/2602.00467. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00467.DeltaSeries
public import PaperLib.Combinatorics.Enumerative.ExponentialBell

import Mathlib.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Orthogonality, Inversion Relations, Lagrange Inversion, and Bell Polynomial Formulas

Formalization of Proposition 2.1, the Lagrange inversion formulas `(A)`–`(C)`, equations
`(26)`–`(32)`, and Theorem 2.2 from Dae San Kim and Taekyun Kim, *Logarithms and Stirling numbers
associated with delta series* (`arXiv:2602.00467`, Sections 1 and 2).
-/

@[expose] public section

namespace Papers.arxiv_2602_00467

open Finset
open PowerSeries (constantCoeff subst HasSubst)

/-! ### Private algebraic and polynomial helpers -/

section Helpers

private lemma coeff_pow_lt {R : Type*} [CommRing R] {h : PowerSeries R}
    (hh : constantCoeff h = 0) {n k : ℕ} (hnk : n < k) : PowerSeries.coeff n (h ^ k) = 0 :=
  PowerSeries.coeff_of_lt_order n
    ((Nat.cast_lt.mpr hnk).trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hh))

private lemma natDegree_descPochhammer_le {R : Type*} [CommRing R] (k : ℕ) :
    (descPochhammer R k).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, ← Polynomial.C_eq_natCast]
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    exact (Polynomial.natDegree_sub_le Polynomial.X (Polynomial.C (k : R))).trans
      (by simp [Polynomial.natDegree_X_le])

private lemma coeff_self_descPochhammer {R : Type*} [CommRing R] (k : ℕ) :
    (descPochhammer R k).coeff k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : (descPochhammer R k).natDegree < k + 1 :=
      (natDegree_descPochhammer_le k).trans_lt (Nat.lt_succ_self k)
    rw [descPochhammer_succ_right, ← Polynomial.C_eq_natCast, sub_eq_add_neg, mul_add,
      Polynomial.coeff_add, Polynomial.coeff_mul_X, ih, ← Polynomial.C_neg,
      Polynomial.coeff_mul_C, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul, add_zero]

private lemma polynomial_triangular_eq_zero {R : Type*} [CommRing R] (P : ℕ → Polynomial R)
    (hdeg : ∀ k, (P k).natDegree ≤ k) (hunit : ∀ k, IsUnit ((P k).coeff k))
    (n : ℕ) (d : ℕ → R) (hsum : ∑ r ∈ Finset.range (n + 1), d r • P r = 0) :
    ∀ l ≤ n, d l = 0 := by
  suffices h : ∀ j ≤ n, ∀ l ≤ n, n - l ≤ j → d l = 0 from fun l hl ↦ h n le_rfl l hl (by omega)
  intro j hj
  induction j with
  | zero =>
    intro l hl hnl
    have hln : l = n := by omega
    subst hln
    have hc := congrArg (fun p : Polynomial R ↦ p.coeff l) hsum
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single l] at hc
    · simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hc
      exact (hunit l).mul_left_eq_zero.mp hc
    · intro r hr hrl
      rw [Finset.mem_range] at hr
      simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg r).trans_lt (by omega)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hnot
  | succ j ih =>
    intro l hl hnl
    by_cases hle : n - l ≤ j
    · exact ih (by omega) l hl hle
    · have hc := congrArg (fun p : Polynomial R ↦ p.coeff l) hsum
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single l] at hc
      · simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hc
        exact (hunit l).mul_left_eq_zero.mp hc
      · intro r hr hrl
        rw [Finset.mem_range] at hr
        simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        by_cases hrl_lt : r < l
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg r).trans_lt hrl_lt), mul_zero]
        · rw [ih (by omega) r (by omega) (by omega), zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hnot

private lemma natDegree_associatedPoly_le {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (hf : IsDeltaSeries f) (k : ℕ) :
    (associatedPoly f hf k).natDegree ≤ k := by
  rw [associatedPoly_eq_sum_deltaStirlingSecond]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le k, fun j hj ↦ ?_⟩
  rw [Finset.mem_range] at hj
  exact (Polynomial.natDegree_smul_le _ _).trans
    ((natDegree_descPochhammer_le j).trans (by omega))

private lemma coeff_self_associatedPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (hf : IsDeltaSeries f) (k : ℕ) :
    (associatedPoly f hf k).coeff k = PowerSeries.coeff 1 (deltaInv f hf) ^ k := by
  rw [associatedPoly_eq_sum_deltaStirlingSecond, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single k]
  · simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, deltaStirlingSecond_self,
      coeff_self_descPochhammer, mul_one]
  · intro j hj hjk
    rw [Finset.mem_range] at hj
    have hlt : (descPochhammer R j).natDegree < k :=
      (natDegree_descPochhammer_le j).trans_lt (by omega)
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot

private lemma sum_range_sum_range_eq_sum_Icc {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : ℕ → ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1), g k l =
      ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc l n, g k l := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega
  · intro p₁ _ p₂ _ heq; cases p₁; cases p₂; cases heq; rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
    exact ⟨⟨q.2, q.1⟩, by simp [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
  · intro _ _; rfl

private lemma sum_Icc_sum_Icc_eq_sum_Icc {M : Type*} [AddCommMonoid M] (n m : ℕ)
    (g : ℕ → ℕ → M) :
    ∑ k ∈ Finset.Icc n m, ∑ l ∈ Finset.Icc k m, g k l =
      ∑ l ∈ Finset.Icc n m, ∑ k ∈ Finset.Icc n l, g k l := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
  · intro p₁ _ p₂ _ heq; cases p₁; cases p₂; cases heq; rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    exact ⟨⟨q.2, q.1⟩, by simp [Finset.mem_sigma, Finset.mem_Icc]; omega, rfl⟩
  · intro _ _; rfl

private lemma rat_inv_mul_pred_fac {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (hn : 1 ≤ n) :
    algebraMap ℚ R (1 / (n : ℚ)) * algebraMap ℚ R (((n - 1).factorial : ℚ)⁻¹) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) := by
  rw [← map_mul]; congr 1
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : ((n - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  have hfac : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  rw [hfac]; field_simp

private lemma rat_div_mul_sub_fac {R : Type*} [CommRing R] [Algebra ℚ R] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    algebraMap ℚ R ((k : ℚ) / (n : ℚ)) * algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ) * ((n - 1).choose (k - 1) : ℚ)) := by
  rw [← map_mul]; congr 1
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnf0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf0 : ((k - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  have hnkf0 : ((n - k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hnfac : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  have hkfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
  have hch : ((n - 1).choose (k - 1) : ℚ) * ((k - 1).factorial : ℚ) * ((n - k).factorial : ℚ) =
      ((n - 1).factorial : ℚ) := by
    have hsub : n - 1 - (k - 1) = n - k := by omega
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ n - 1)
    rw [hsub] at hnat; exact_mod_cast hnat
  have hch0 : ((n - 1).choose (k - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [hnfac, hkfac, ← hch]; field_simp [hch0]

private lemma subst_finset_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (g : ι → PowerSeries R) {a : PowerSeries R} (ha : HasSubst a) :
    (∑ i ∈ s, g i).subst a = ∑ i ∈ s, (g i).subst a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.subst_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PowerSeries.subst_add ha, ih]

end Helpers

/-! ### Proposition 2.1: Orthogonality and inverse relations -/

section OrthogonalityAndInversion

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- First orthogonality relation (Proposition 2.1(a)):
$\sum_{k = l}^{n} S_2(n, k; f(t)) S_1(k, l; f(t)) = \delta_{n, l}$. -/
theorem sum_deltaStirlingSecond_mul_deltaStirlingFirst (f : PowerSeries R) (hf : IsDeltaSeries f)
    (n l : ℕ) :
    ∑ k ∈ Finset.Icc l n, deltaStirlingSecond f hf n k * deltaStirlingFirst f hf k l =
      if n = l then 1 else 0 := by
  by_cases hln : l ≤ n
  · have hpoly :
        ∑ r ∈ Finset.range (n + 1),
          ((∑ k ∈ Finset.Icc r n, deltaStirlingSecond f hf n k * deltaStirlingFirst f hf k r) -
            (if n = r then (1 : R) else 0)) • associatedPoly f hf r = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul,
        ← sum_range_sum_range_eq_sum_Icc]
      have h1 :
          ∑ k ∈ Finset.range (n + 1),
            ∑ r ∈ Finset.range (k + 1),
              (deltaStirlingSecond f hf n k * deltaStirlingFirst f hf k r) •
                associatedPoly f hf r =
            associatedPoly f hf n := by
        rw [associatedPoly_eq_sum_deltaStirlingSecond f hf n]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [descPochhammer_eq_sum_deltaStirlingFirst f hf k, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul]
      have h2 :
          ∑ r ∈ Finset.range (n + 1), (if n = r then (1 : R) else 0) • associatedPoly f hf r =
            associatedPoly f hf n := by
        rw [Finset.sum_eq_single n]
        · rw [ite_eq_left (rfl : n = n), one_smul]
        · intro r _ hrn; rw [ite_eq_right (Ne.symm hrn), zero_smul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
      rw [h1, h2, sub_self]
    have hzero := polynomial_triangular_eq_zero (associatedPoly f hf)
      (natDegree_associatedPoly_le f hf)
      (fun k ↦ by
        rw [coeff_self_associatedPoly]
        exact ((isDeltaSeries_deltaInv f hf).isUnit_coeff_one).pow k)
      n _ hpoly l hln
    exact sub_eq_zero.mp hzero
  · rw [Finset.Icc_eq_empty hln, Finset.sum_empty, ite_eq_right (by omega)]

/-- Second orthogonality relation (Proposition 2.1(a)):
$\sum_{k = l}^{n} S_1(n, k; f(t)) S_2(k, l; f(t)) = \delta_{n, l}$. -/
theorem sum_deltaStirlingFirst_mul_deltaStirlingSecond (f : PowerSeries R) (hf : IsDeltaSeries f)
    (n l : ℕ) :
    ∑ k ∈ Finset.Icc l n, deltaStirlingFirst f hf n k * deltaStirlingSecond f hf k l =
      if n = l then 1 else 0 := by
  by_cases hln : l ≤ n
  · have hpoly :
        ∑ r ∈ Finset.range (n + 1),
          ((∑ k ∈ Finset.Icc r n, deltaStirlingFirst f hf n k * deltaStirlingSecond f hf k r) -
            (if n = r then (1 : R) else 0)) • descPochhammer R r = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul,
        ← sum_range_sum_range_eq_sum_Icc]
      have h1 :
          ∑ k ∈ Finset.range (n + 1),
            ∑ r ∈ Finset.range (k + 1),
              (deltaStirlingFirst f hf n k * deltaStirlingSecond f hf k r) •
                descPochhammer R r =
            descPochhammer R n := by
        rw [descPochhammer_eq_sum_deltaStirlingFirst f hf n]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [associatedPoly_eq_sum_deltaStirlingSecond f hf k, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul]
      have h2 :
          ∑ r ∈ Finset.range (n + 1), (if n = r then (1 : R) else 0) • descPochhammer R r =
            descPochhammer R n := by
        rw [Finset.sum_eq_single n]
        · rw [ite_eq_left (rfl : n = n), one_smul]
        · intro r _ hrn; rw [ite_eq_right (Ne.symm hrn), zero_smul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
      rw [h1, h2, sub_self]
    have hzero := polynomial_triangular_eq_zero (descPochhammer R)
      natDegree_descPochhammer_le
      (fun k ↦ by rw [coeff_self_descPochhammer]; exact isUnit_one)
      n _ hpoly l hln
    exact sub_eq_zero.mp hzero
  · rw [Finset.Icc_eq_empty hln, Finset.sum_empty, ite_eq_right (by omega)]

/-- Lower-triangular Stirling inversion equivalence (Proposition 2.1(b)). -/
theorem deltaStirling_inversion_iff (f : PowerSeries R) (hf : IsDeltaSeries f)
    {M : Type*} [AddCommGroup M] [Module R M] (a b : ℕ → M) :
    (∀ n, a n = ∑ k ∈ Finset.range (n + 1), deltaStirlingSecond f hf n k • b k) ↔
      (∀ n, b n = ∑ k ∈ Finset.range (n + 1), deltaStirlingFirst f hf n k • a k) := by
  constructor
  · intro ha n
    have hsub :
        ∑ k ∈ Finset.range (n + 1), deltaStirlingFirst f hf n k • a k =
          ∑ k ∈ Finset.range (n + 1),
            ∑ l ∈ Finset.range (k + 1),
              (deltaStirlingFirst f hf n k * deltaStirlingSecond f hf k l) • b l := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ha k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul]
    rw [hsub, sum_range_sum_range_eq_sum_Icc]
    simp_rw [← Finset.sum_smul, sum_deltaStirlingFirst_mul_deltaStirlingSecond]
    rw [Finset.sum_eq_single n]
    · simp only [ite_true, one_smul]
    · intro l _ hln; simp [Ne.symm hln]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  · intro hb n
    have hsub :
        ∑ k ∈ Finset.range (n + 1), deltaStirlingSecond f hf n k • b k =
          ∑ k ∈ Finset.range (n + 1),
            ∑ l ∈ Finset.range (k + 1),
              (deltaStirlingSecond f hf n k * deltaStirlingFirst f hf k l) • a l := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hb k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul]
    rw [hsub, sum_range_sum_range_eq_sum_Icc]
    simp_rw [← Finset.sum_smul, sum_deltaStirlingSecond_mul_deltaStirlingFirst]
    rw [Finset.sum_eq_single n]
    · simp only [ite_true, one_smul]
    · intro l _ hln; simp [Ne.symm hln]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

/-- Upper-triangular Stirling inversion equivalence (Proposition 2.1(c)). -/
theorem deltaStirling_upper_inversion_iff (f : PowerSeries R) (hf : IsDeltaSeries f)
    {M : Type*} [AddCommGroup M] [Module R M] (m : ℕ) (a b : ℕ → M) :
    (∀ n ≤ m, a n = ∑ k ∈ Finset.Icc n m, deltaStirlingSecond f hf k n • b k) ↔
      (∀ n ≤ m, b n = ∑ k ∈ Finset.Icc n m, deltaStirlingFirst f hf k n • a k) := by
  constructor
  · intro ha n hnm
    have hsub :
        ∑ k ∈ Finset.Icc n m, deltaStirlingFirst f hf k n • a k =
          ∑ k ∈ Finset.Icc n m,
            ∑ l ∈ Finset.Icc k m,
              (deltaStirlingSecond f hf l k * deltaStirlingFirst f hf k n) • b l := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ha k (Finset.mem_Icc.mp hk).2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul, mul_comm]
    rw [hsub, sum_Icc_sum_Icc_eq_sum_Icc]
    simp_rw [← Finset.sum_smul, sum_deltaStirlingSecond_mul_deltaStirlingFirst]
    rw [Finset.sum_eq_single n]
    · simp only [ite_true, one_smul]
    · intro l _ hln; simp [hln]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hnm⟩) hnot
  · intro hb n hnm
    have hsub :
        ∑ k ∈ Finset.Icc n m, deltaStirlingSecond f hf k n • b k =
          ∑ k ∈ Finset.Icc n m,
            ∑ l ∈ Finset.Icc k m,
              (deltaStirlingFirst f hf l k * deltaStirlingSecond f hf k n) • a l := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hb k (Finset.mem_Icc.mp hk).2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul, mul_comm]
    rw [hsub, sum_Icc_sum_Icc_eq_sum_Icc]
    simp_rw [← Finset.sum_smul, sum_deltaStirlingFirst_mul_deltaStirlingSecond]
    rw [Finset.sum_eq_single n]
    · simp only [ite_true, one_smul]
    · intro l _ hln; simp [hln]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hnm⟩) hnot

end OrthogonalityAndInversion

/-! ### Lagrange inversion formulas `(A)`, `(B)`, `(C)` -/

section LagrangeInversion

variable {R : Type*} [CommRing R]

/-- Coefficient-shifted quotient $f(t)/t = \sum_{n=0}^{\infty} [t^{n+1}]f(t) \, t^n$. -/
noncomputable def shiftDivX (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f

/-- Definitional unfolding of `shiftDivX`. -/
theorem shiftDivX_def (f : PowerSeries R) :
    shiftDivX f = PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) f := rfl

/-- Coefficient extraction `[t^n] shiftDivX f = [t^{n+1}] f`. -/
@[simp, grind =]
theorem coeff_shiftDivX (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (shiftDivX f) = PowerSeries.coeff (n + 1) f :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `shiftDivX f` equals $[t^1] f$. -/
theorem constantCoeff_shiftDivX (f : PowerSeries R) :
    constantCoeff (shiftDivX f) = PowerSeries.coeff 1 f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_shiftDivX, zero_add]

/-- Multiplication identity $t \cdot \mathrm{shiftDivX}(f) = f(t)$ when $f(0) = 0$. -/
theorem X_mul_shiftDivX {f : PowerSeries R} (hf0 : constantCoeff f = 0) :
    PowerSeries.X * shiftDivX f = f := by
  ext n
  cases n with
  | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hf0.symm
  | succ n => rw [PowerSeries.coeff_succ_X_mul, coeff_shiftDivX]

/-- `shiftDivX f` is a unit in $R\llbracket t \rrbracket$ for every delta series $f(t)$. -/
theorem isUnit_shiftDivX {f : PowerSeries R} (hf : IsDeltaSeries f) :
    IsUnit (shiftDivX f) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_shiftDivX]; exact hf.isUnit_coeff_one)

/-- Multiplicative inverse $t / f(t)$ of `shiftDivX f` for a delta series $f(t)$. -/
noncomputable def invShiftDivX (f : PowerSeries R) (hf : IsDeltaSeries f) : PowerSeries R :=
  ↑((isUnit_shiftDivX hf).unit⁻¹)

/-- Definitional unfolding of `invShiftDivX`. -/
theorem invShiftDivX_def (f : PowerSeries R) (hf : IsDeltaSeries f) :
    invShiftDivX f hf = ↑((isUnit_shiftDivX hf).unit⁻¹) := rfl

/-- Right inverse law `invShiftDivX f hf * shiftDivX f = 1`. -/
theorem invShiftDivX_mul_shiftDivX (f : PowerSeries R) (hf : IsDeltaSeries f) :
    invShiftDivX f hf * shiftDivX f = 1 := by
  rw [invShiftDivX_def]; exact (isUnit_shiftDivX hf).unit.inv_mul

/-- Left inverse law `shiftDivX f * invShiftDivX f hf = 1`. -/
theorem shiftDivX_mul_invShiftDivX (f : PowerSeries R) (hf : IsDeltaSeries f) :
    shiftDivX f * invShiftDivX f hf = 1 := by
  rw [mul_comm, invShiftDivX_mul_shiftDivX]

/-- Cancellation identity $(t / f(t)) \cdot f(t) = t$. -/
theorem invShiftDivX_mul_f (f : PowerSeries R) (hf : IsDeltaSeries f) :
    invShiftDivX f hf * f = PowerSeries.X := by
  calc
    invShiftDivX f hf * f = invShiftDivX f hf * (PowerSeries.X * shiftDivX f) := by
      rw [X_mul_shiftDivX hf.constantCoeff_eq_zero]
    _ = PowerSeries.X * (invShiftDivX f hf * shiftDivX f) := by ring
    _ = PowerSeries.X := by rw [invShiftDivX_mul_shiftDivX, mul_one]

section FormalLagrange

variable [Algebra ℚ R]

private lemma lagrange_inversion_f_pow (f : PowerSeries R) (hf : IsDeltaSeries f)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    PowerSeries.coeff n ((f ^ m).subst (deltaInv f hf)) =
      algebraMap ℚ R (1 / (n : ℚ)) *
        PowerSeries.coeff (n - 1) (PowerSeries.derivative (f ^ m) * (invShiftDivX f hf) ^ n) := by
  have hsub : (f ^ m).subst (deltaInv f hf) = PowerSeries.X ^ m := by
    rw [PowerSeries.subst_pow (hasSubst_deltaInv f hf), subst_deltaInv_right f hf]
  rw [hsub, PowerSeries.coeff_X_pow]
  set u := shiftDivX f
  set v := invShiftDivX f hf
  have hvu : v * u = 1 := invShiftDivX_mul_shiftDivX f hf
  have huv : u * v = 1 := shiftDivX_mul_invShiftDivX f hf
  have hf_eq : f = PowerSeries.X * u := (X_mul_shiftDivX hf.constantCoeff_eq_zero).symm
  have hderiv_f : PowerSeries.derivative f = u + PowerSeries.X * PowerSeries.derivative u := by
    rw [hf_eq, Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one,
      add_comm]
  by_cases hm0 : m = 0
  · subst hm0; simp [Nat.ne_of_gt hn]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, PowerSeries.derivative_pow]
    have hprod :
        ((m : PowerSeries R) * f ^ (m - 1) * PowerSeries.derivative f) * v ^ m =
          (m : PowerSeries R) * PowerSeries.X ^ (m - 1) +
            PowerSeries.X ^ m * ((m : PowerSeries R) * PowerSeries.derivative u * v) := by
      have hv_split : v ^ m = v ^ (m - 1) * v := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      have hX_split : (PowerSeries.X : PowerSeries R) ^ m =
          (PowerSeries.X : PowerSeries R) ^ (m - 1) * PowerSeries.X := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      rw [hderiv_f, hf_eq, mul_pow, hv_split]
      calc
        (m : PowerSeries R) * (PowerSeries.X ^ (m - 1) * u ^ (m - 1)) *
            (u + PowerSeries.X * PowerSeries.derivative u) * (v ^ (m - 1) * v)
          = (m : PowerSeries R) * PowerSeries.X ^ (m - 1) * ((u * v) ^ (m - 1) * (u * v)) +
              (PowerSeries.X ^ (m - 1) * PowerSeries.X) *
                ((m : PowerSeries R) * PowerSeries.derivative u * ((u * v) ^ (m - 1) * v)) := by
              rw [mul_pow]; ring
        _ = (m : PowerSeries R) * PowerSeries.X ^ (m - 1) +
              PowerSeries.X ^ m * ((m : PowerSeries R) * PowerSeries.derivative u * v) := by
              rw [huv, one_pow, mul_one, one_mul, hX_split]; ring
    rw [hprod, map_add, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega : ¬ (m ≤ m - 1)), add_zero, PowerSeries.coeff_natCast_mul,
      PowerSeries.coeff_X_pow, ite_eq_left (rfl : (m - 1 : ℕ) = m - 1), mul_one,
      ← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), map_one]
  by_cases hgt : n < m
  · rw [ite_eq_right (by omega), PowerSeries.derivative_pow]
    have hprod :
        ((m : PowerSeries R) * f ^ (m - 1) * PowerSeries.derivative f) * v ^ n =
          PowerSeries.X ^ (m - 1) *
            ((m : PowerSeries R) * u ^ (m - 1) * PowerSeries.derivative f * v ^ n) := by
      rw [hf_eq, mul_pow]; ring
    rw [hprod, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]
  have hlt : m < n := by omega
  rw [ite_eq_right (by omega)]
  set k := n - m
  have hk1 : 1 ≤ k := by omega
  have hmk : m + k = n := by omega
  set P : PowerSeries R := PowerSeries.X ^ (m - 1) * v ^ k
  have hXP : PowerSeries.X * P = PowerSeries.X ^ m * v ^ k := by
    have hXm : (PowerSeries.X : PowerSeries R) * (PowerSeries.X : PowerSeries R) ^ (m - 1) =
        (PowerSeries.X : PowerSeries R) ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    dsimp only [P]; rw [← mul_assoc, hXm]
  have hXP_uk : (PowerSeries.X * P) * u ^ k = PowerSeries.X ^ m := by
    rw [hXP, mul_assoc, ← mul_pow, hvu, one_pow, mul_one]
  have hderiv_XP_uk := congrArg PowerSeries.derivative hXP_uk
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_pow,
    PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one] at hderiv_XP_uk
  have h_eq1 : PowerSeries.derivative (PowerSeries.X * P) =
      (m : PowerSeries R) * P -
        (k : PowerSeries R) * (PowerSeries.X ^ m * v ^ (k + 1) * PowerSeries.derivative u) := by
    have hmul_vk := congrArg (· * v ^ k) hderiv_XP_uk
    have huk_vk : u ^ k * v ^ k = 1 := by rw [← mul_pow, huv, one_pow]
    have huk1_vk : u ^ (k - 1) * v ^ k = v := by
      have : v ^ k = v ^ (k - 1) * v := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
      rw [this, ← mul_assoc, ← mul_pow, huv, one_pow, one_mul]
    have h_expand :
        PowerSeries.derivative (PowerSeries.X * P) +
            (k : PowerSeries R) * (PowerSeries.X ^ m * v ^ (k + 1) * PowerSeries.derivative u) =
          (m : PowerSeries R) * P := by
      calc
        PowerSeries.derivative (PowerSeries.X * P) +
            (k : PowerSeries R) * (PowerSeries.X ^ m * v ^ (k + 1) * PowerSeries.derivative u)
          = PowerSeries.derivative (PowerSeries.X * P) * (u ^ k * v ^ k) +
              (PowerSeries.X * P) *
                ((k : PowerSeries R) * (u ^ (k - 1) * v ^ k) * PowerSeries.derivative u) := by
              rw [huk_vk, mul_one, huk1_vk, hXP, pow_succ']; ring
        _ = (PowerSeries.X * P * ((k : PowerSeries R) * u ^ (k - 1) * PowerSeries.derivative u) +
              u ^ k * PowerSeries.derivative (PowerSeries.X * P)) * v ^ k := by ring
        _ = ((m : PowerSeries R) * PowerSeries.X ^ (m - 1)) * v ^ k := hmul_vk
        _ = (m : PowerSeries R) * P := by dsimp only [P]; ring
    exact eq_sub_of_add_eq h_expand
  have h_eq2 : PowerSeries.derivative (f ^ m) * v ^ n =
      (m : PowerSeries R) * P +
        (m : PowerSeries R) * (PowerSeries.X ^ m * v ^ (k + 1) * PowerSeries.derivative u) := by
    have hvn : v ^ n = v ^ (m - 1) * v ^ (k + 1) := by rw [← pow_add]; congr 1; omega
    have hXm : (PowerSeries.X : PowerSeries R) ^ (m - 1) * (PowerSeries.X : PowerSeries R) =
        (PowerSeries.X : PowerSeries R) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rw [PowerSeries.derivative_pow, hderiv_f, hf_eq, mul_pow, hvn]
    calc
      (m : PowerSeries R) * (PowerSeries.X ^ (m - 1) * u ^ (m - 1)) *
          (u + PowerSeries.X * PowerSeries.derivative u) * (v ^ (m - 1) * v ^ (k + 1))
        = (m : PowerSeries R) * (PowerSeries.X ^ (m - 1) * v ^ k) *
            ((u * v) ^ (m - 1) * (u * v)) +
            (m : PowerSeries R) * ((PowerSeries.X ^ (m - 1) * PowerSeries.X) * v ^ (k + 1) *
              PowerSeries.derivative u) * (u * v) ^ (m - 1) := by
            rw [pow_succ v k, mul_pow]; ring
      _ = (m : PowerSeries R) * P +
            (m : PowerSeries R) * (PowerSeries.X ^ m * v ^ (k + 1) * PowerSeries.derivative u) := by
            rw [huv, one_pow, mul_one, mul_one, mul_one, hXm]
  have hcomb :
      (m : PowerSeries R) * PowerSeries.derivative (PowerSeries.X * P) +
        (k : PowerSeries R) * (PowerSeries.derivative (f ^ m) * v ^ n) =
      (n : PowerSeries R) * (m : PowerSeries R) * P := by
    rw [h_eq1, h_eq2, ← hmk, Nat.cast_add]; ring
  have hcoeff := congrArg (PowerSeries.coeff (n - 1)) hcomb
  have hXn : PowerSeries.coeff n (PowerSeries.X * P) = PowerSeries.coeff (n - 1) P := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    exact PowerSeries.coeff_succ_X_mul (n - 1) P
  simp only [map_add, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_derivative,
    Nat.sub_add_cancel hn, hXn] at hcoeff
  rw [mul_assoc (n : PowerSeries R), PowerSeries.coeff_natCast_mul,
    PowerSeries.coeff_natCast_mul] at hcoeff
  have hn_cast : ((n - 1 : ℕ) : R) + 1 = (n : R) := by
    rw [Nat.cast_pred hn, sub_add_cancel]
  rw [hn_cast] at hcoeff
  have hterm :
      (k : R) * PowerSeries.coeff (n - 1) (PowerSeries.derivative (f ^ m) * v ^ n) = 0 := by
    linear_combination hcoeff
  have hres : PowerSeries.coeff (n - 1) (PowerSeries.derivative (f ^ m) * v ^ n) = 0 := by
    have hmul := congrArg (algebraMap ℚ R (1 / (k : ℚ)) * ·) hterm
    rw [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), map_one, one_mul, mul_zero] at hmul
    exact hmul
  rw [hres, mul_zero]

/-- Lagrange inversion formula `(A)` for an arbitrary formal power series $g(t)$ and delta series
$f(t)$: $[t^n] g(\bar{f}(t)) = \frac{1}{n} [t^{n-1}] g'(t) \bigl(\frac{t}{f(t)}\bigr)^n$
for all $n \ge 1$. -/
theorem lagrange_inversion_coeff (f : PowerSeries R) (hf : IsDeltaSeries f)
    (g : PowerSeries R) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (g.subst (deltaInv f hf)) =
      algebraMap ℚ R (1 / (n : ℚ)) *
        PowerSeries.coeff (n - 1) (PowerSeries.derivative g * (invShiftDivX f hf) ^ n) := by
  let h : PowerSeries R := g.subst (deltaInv f hf)
  let gApprox : PowerSeries R :=
    ∑ m ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff m h) * f ^ m
  have hgApprox_subst :
      gApprox.subst (deltaInv f hf) =
        ∑ m ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff m h) * PowerSeries.X ^ m := by
    dsimp only [gApprox]
    rw [subst_finset_sum _ _ (hasSubst_deltaInv f hf)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.subst_mul (hasSubst_deltaInv f hf), PowerSeries.subst_C,
      PowerSeries.subst_pow (hasSubst_deltaInv f hf), subst_deltaInv_right f hf]; rfl
  have hcoeff_h : PowerSeries.coeff n (gApprox.subst (deltaInv f hf)) = PowerSeries.coeff n h := by
    rw [hgApprox_subst, map_sum, Finset.sum_eq_single n]
    · simp
    · intro m _ hmn; simp [Ne.symm hmn]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  have hcoeff_g : ∀ j ≤ n, PowerSeries.coeff j g = PowerSeries.coeff j gApprox := by
    intro j hj
    have hdiff_subst : (g - gApprox).subst (deltaInv f hf) = h - gApprox.subst (deltaInv f hf) :=
      PowerSeries.subst_sub (hasSubst_deltaInv f hf) g gApprox
    have hdiff : g - gApprox = (h - gApprox.subst (deltaInv f hf)).subst f := by
      rw [← hdiff_subst, PowerSeries.subst_comp_subst_apply (hasSubst_deltaInv f hf) hf.hasSubst,
        subst_deltaInv_left f hf, PowerSeries.X_subst]
    have hzero : PowerSeries.coeff j (g - gApprox) = 0 := by
      rw [hdiff, PowerSeries.coeff_subst_eq_sum_range _ hf.constantCoeff_eq_zero j]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hck : PowerSeries.coeff k (h - gApprox.subst (deltaInv f hf)) = 0 := by
        rw [map_sub, hgApprox_subst, map_sum, Finset.sum_eq_single k]
        · simp
        · intro m _ hmk; simp [Ne.symm hmk]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [hck, zero_smul]
    exact sub_eq_zero.mp (by simpa using hzero)
  have hcoeff_deriv :
      PowerSeries.coeff (n - 1) (PowerSeries.derivative g * (invShiftDivX f hf) ^ n) =
        PowerSeries.coeff (n - 1) (PowerSeries.derivative gApprox * (invShiftDivX f hf) ^ n) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    simp only [PowerSeries.coeff_derivative]
    rw [hcoeff_g (j + 1) (by omega)]
  have happrox_thm :
      PowerSeries.coeff n (gApprox.subst (deltaInv f hf)) =
        algebraMap ℚ R (1 / (n : ℚ)) *
          PowerSeries.coeff (n - 1) (PowerSeries.derivative gApprox * (invShiftDivX f hf) ^ n) := by
    dsimp only [gApprox]
    rw [subst_finset_sum _ _ (hasSubst_deltaInv f hf), map_sum (PowerSeries.derivative (R := R)),
      Finset.sum_mul, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.subst_mul (hasSubst_deltaInv f hf), PowerSeries.subst_C]
    change PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff m h) *
        (f ^ m).subst (deltaInv f hf)) =
      algebraMap ℚ R (1 / (n : ℚ)) *
        PowerSeries.coeff (n - 1)
          (PowerSeries.derivative (PowerSeries.C (PowerSeries.coeff m h) * f ^ m) *
            (invShiftDivX f hf) ^ n)
    rw [PowerSeries.coeff_C_mul, ← PowerSeries.smul_eq_C_mul, Derivation.map_smul_of_tower,
      PowerSeries.smul_eq_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
      lagrange_inversion_f_pow f hf hn m]
    ring
  rw [← hcoeff_h, hcoeff_deriv]
  exact happrox_thm

/-- Lagrange inversion formula `(B)` for powers $(\bar{f}(t))^k$:
$[t^n] (\bar{f}(t))^k = \frac{k}{n} [t^{n-k}] \bigl(\frac{t}{f(t)}\bigr)^n$
for $1 \le k \le n$. -/
theorem lagrange_inversion_pow_coeff (f : PowerSeries R) (hf : IsDeltaSeries f)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    PowerSeries.coeff n ((deltaInv f hf) ^ k) =
      algebraMap ℚ R ((k : ℚ) / (n : ℚ)) *
        PowerSeries.coeff (n - k) ((invShiftDivX f hf) ^ n) := by
  have hn : 1 ≤ n := hk.trans hkn
  have hA := lagrange_inversion_coeff f hf (PowerSeries.X ^ k) hn
  rw [PowerSeries.subst_pow (hasSubst_deltaInv f hf),
    PowerSeries.subst_X (hasSubst_deltaInv f hf), PowerSeries.derivative_pow,
    PowerSeries.derivative_X, mul_one] at hA
  rw [hA, mul_assoc, PowerSeries.coeff_natCast_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by omega : k - 1 ≤ n - 1)]
  have hsub : n - 1 - (k - 1) = n - k := by omega
  rw [hsub, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Lagrange inversion formula `(C)` for the compositional inverse $\bar{f}(t)$:
$[t^n] \bar{f}(t) = \frac{1}{n} [t^{n-1}] \bigl(\frac{t}{f(t)}\bigr)^n$ for all $n \ge 1$. -/
theorem lagrange_inversion_inv_coeff (f : PowerSeries R) (hf : IsDeltaSeries f)
    {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (deltaInv f hf) =
      algebraMap ℚ R (1 / (n : ℚ)) *
        PowerSeries.coeff (n - 1) ((invShiftDivX f hf) ^ n) := by
  simpa using lagrange_inversion_pow_coeff f hf (k := 1) le_rfl hn

end FormalLagrange

end LagrangeInversion

/-! ### Equations `(26)`–`(32)` and Theorem 2.2 -/

section TheoremTwoTwo

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Identity $e_{f(t)}(t)/t = (e^{\bar{f}(t)} - 1)/t$. -/
theorem shiftDivX_deltaExpSubOne_eq_expShift_deltaInv (f : PowerSeries R) (hf : IsDeltaSeries f) :
    shiftDivX (deltaExpSubOne f hf) = expShift (deltaInv f hf) := by
  ext n
  rw [coeff_shiftDivX, deltaExpSubOne_def, coeff_expShift, map_sub, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero n), sub_zero]

/-- Power bridge $(t / (e^{\bar{f}(t)} - 1))^n = \mathrm{invExpShiftZPow}(\bar{f}, n)$
for $n \in \mathbb{N}$. -/
theorem invShiftDivX_deltaExpSubOne_pow_eq_invExpShiftZPow (f : PowerSeries R)
    (hf : IsDeltaSeries f) (n : ℕ) :
    (invShiftDivX (deltaExpSubOne f hf) (isDeltaSeries_deltaExpSubOne f hf)) ^ n =
      invExpShiftZPow (deltaInv f hf) (isDeltaSeries_deltaInv f hf) (n : ℤ) := by
  have hu :
      (isUnit_shiftDivX (isDeltaSeries_deltaExpSubOne f hf)).unit =
        (isUnit_expShift (isDeltaSeries_deltaInv f hf)).unit := by
    ext m
    exact congrArg (PowerSeries.coeff m) (shiftDivX_deltaExpSubOne_eq_expShift_deltaInv f hf)
  rw [invShiftDivX_def, invExpShiftZPow_def, hu, ← Units.val_pow_eq_pow_val, inv_pow,
    ← zpow_natCast, zpow_neg]

/-- Coefficient formula `(26)`–`(27)`:
$[t^n] \log_{f(t)}(1 + t) = \frac{1}{n!} B_{n-1, \bar{f}(t)}^{(n)}$ for all $n \ge 1$. -/
theorem coeff_deltaLog_eq_deltaBernoulliNumZ (f : PowerSeries R) (hf : IsDeltaSeries f)
    {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (deltaLog f hf) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        deltaBernoulliNumZ (deltaInv f hf) (isDeltaSeries_deltaInv f hf) (n : ℤ) (n - 1) := by
  rw [← deltaInv_deltaExpSubOne f hf,
    lagrange_inversion_inv_coeff (deltaExpSubOne f hf) (isDeltaSeries_deltaExpSubOne f hf) hn,
    invShiftDivX_deltaExpSubOne_pow_eq_invExpShiftZPow, coeff_invExpShiftZPow, ← mul_assoc,
    rat_inv_mul_pred_fac hn]

/-- Power-series identity `(27)` and `(31)`:
$\log_{f(t)}(1 + t) = \sum_{n=1}^{\infty} B_{n-1, \bar{f}(t)}^{(n)} \frac{t^n}{n!}$. -/
theorem deltaLog_eq_expGenSeries_deltaBernoulliNumZ (f : PowerSeries R) (hf : IsDeltaSeries f) :
    deltaLog f hf =
      PowerSeries.expGenSeries
        (fun m ↦
          deltaBernoulliNumZ (deltaInv f hf) (isDeltaSeries_deltaInv f hf) (m : ℤ) (m - 1)) := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_deltaLog,
      PowerSeries.coeff_expGenSeries_zero]
  | succ n =>
    rw [PowerSeries.coeff_expGenSeries_succ, coeff_deltaLog_eq_deltaBernoulliNumZ f hf (by omega),
      Nat.add_sub_cancel]

/-- Power coefficient formula `(28)`–`(29)`:
$[t^n] (\log_{f(t)}(1 + t))^k = \frac{k!}{n!} \binom{n - 1}{k - 1} B_{n-k, \bar{f}(t)}^{(n)}$
for $1 \le k \le n$. -/
theorem coeff_deltaLog_pow_eq_deltaBernoulliNumZ (f : PowerSeries R) (hf : IsDeltaSeries f)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    PowerSeries.coeff n ((deltaLog f hf) ^ k) =
      algebraMap ℚ R ((k.factorial : ℚ) / (n.factorial : ℚ) * ((n - 1).choose (k - 1) : ℚ)) *
        deltaBernoulliNumZ (deltaInv f hf) (isDeltaSeries_deltaInv f hf) (n : ℤ) (n - k) := by
  rw [← deltaInv_deltaExpSubOne f hf,
    lagrange_inversion_pow_coeff (deltaExpSubOne f hf) (isDeltaSeries_deltaExpSubOne f hf) hk hkn,
    invShiftDivX_deltaExpSubOne_pow_eq_invExpShiftZPow, coeff_invExpShiftZPow, ← mul_assoc,
    rat_div_mul_sub_fac hk hkn]

/-- Exponential generating identity `(29)`:
$\frac{1}{k!} (\log_{f(t)}(1 + t))^k =
\sum_{n=k}^{\infty} \binom{n - 1}{k - 1} B_{n-k, \bar{f}(t)}^{(n)} \frac{t^n}{n!}$
for $k \ge 1$. -/
theorem inv_factorial_smul_deltaLog_pow_eq_deltaBernoulliNumZ (f : PowerSeries R)
    (hf : IsDeltaSeries f) {k : ℕ} (hk : 1 ≤ k) :
    algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (deltaLog f hf) ^ k =
      PowerSeries.mk fun n ↦
        if k ≤ n then
          algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
            (((n - 1).choose (k - 1) : R) *
              deltaBernoulliNumZ (deltaInv f hf) (isDeltaSeries_deltaInv f hf) (n : ℤ) (n - k))
        else 0 := by
  ext n
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mk]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, coeff_deltaLog_pow_eq_deltaBernoulliNumZ f hf hk hkn,
      ← map_natCast (algebraMap ℚ R), ← mul_assoc, ← map_mul,
      ← mul_assoc (algebraMap ℚ R ((n.factorial : ℚ)⁻¹)), ← map_mul]
    congr 2
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
  · rw [ite_eq_right hkn, coeff_pow_lt (constantCoeff_deltaLog f hf) (by omega), mul_zero]

/-- Exponential generating series identity `(31)`:
$\log_{f(t)}(1 + t) = \sum_{n=1}^{\infty} S_1(n, 1; f(t)) \frac{t^n}{n!}$. -/
theorem expGenSeries_deltaStirlingFirst_one (f : PowerSeries R) (hf : IsDeltaSeries f) :
    PowerSeries.expGenSeries (fun m ↦ deltaStirlingFirst f hf m 1) = deltaLog f hf := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_expGenSeries_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_deltaLog]
  | succ n =>
    rw [PowerSeries.coeff_expGenSeries_succ, coeff_deltaLog_succ]

/-- Incomplete Bell generating identity `(32)`:
$\frac{1}{k!} (\log_{f(t)}(1 + t))^k =
\sum_{n=0}^{\infty} B_{n, k}(S_1(1, 1; f(t)), \dots) \frac{t^n}{n!}$. -/
theorem inv_factorial_smul_deltaLog_pow_eq_incompleteBellPoly (f : PowerSeries R)
    (hf : IsDeltaSeries f) (k : ℕ) :
    algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (deltaLog f hf) ^ k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          Combinatorics.incompleteBellPoly n k (fun m ↦ deltaStirlingFirst f hf m 1) := by
  rw [← expGenSeries_deltaStirlingFirst_one f hf, PowerSeries.inv_factorial_smul_expGenSeries_pow]

/-- **Theorem 2.2(i)**: For $1 \le k \le n$,
$S_1(n, k; f(t)) = \binom{n - 1}{k - 1} B_{n-k, \bar{f}(t)}^{(n)}$. -/
theorem deltaStirlingFirst_eq_choose_mul_deltaBernoulliNumZ (f : PowerSeries R)
    (hf : IsDeltaSeries f) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    deltaStirlingFirst f hf n k =
      ((n - 1).choose (k - 1) : R) *
        deltaBernoulliNumZ (deltaInv f hf) (isDeltaSeries_deltaInv f hf) (n : ℤ) (n - k) := by
  rw [deltaStirlingFirst_def, coeff_deltaLog_pow_eq_deltaBernoulliNumZ f hf hk hkn,
    ← mul_assoc, ← map_mul]
  congr 1
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [show (n.factorial : ℚ) / (k.factorial : ℚ) *
      ((k.factorial : ℚ) / (n.factorial : ℚ) * ((n - 1).choose (k - 1) : ℚ)) =
      ((n - 1).choose (k - 1) : ℚ) by field_simp, map_natCast]

/-- **Theorem 2.2(ii)**: For all $n, k \in \mathbb{N}$,
$S_1(n, k; f(t)) = B_{n, k}(S_1(1, 1; f(t)), S_1(2, 1; f(t)), \dots, S_1(n - k + 1, 1; f(t)))$. -/
theorem deltaStirlingFirst_eq_incompleteBellPoly_deltaStirlingFirst (f : PowerSeries R)
    (hf : IsDeltaSeries f) (n k : ℕ) :
    deltaStirlingFirst f hf n k =
      Combinatorics.incompleteBellPoly n k (fun m ↦ deltaStirlingFirst f hf m 1) := by
  have hcoeff :=
    PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k (fun m ↦ deltaStirlingFirst f hf m 1)
  rw [expGenSeries_deltaStirlingFirst_one f hf, PowerSeries.coeff_smul, smul_eq_mul] at hcoeff
  have hmul := congrArg (algebraMap ℚ R (n.factorial : ℚ) * ·) hcoeff
  rw [← mul_assoc, ← map_mul, ← div_eq_mul_inv, ← deltaStirlingFirst_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul] at hmul
  exact hmul

/-- **Theorem 2.2(iii)**: For all $n, k \in \mathbb{N}$,
$S_1(n, k; f(t)) = B_{n, k}(B_{0, \bar{f}(t)}^{(1)}, \dots, B_{n-k, \bar{f}(t)}^{(n-k+1)})$. -/
theorem deltaStirlingFirst_eq_incompleteBellPoly_deltaBernoulliNumZ (f : PowerSeries R)
    (hf : IsDeltaSeries f) (n k : ℕ) :
    deltaStirlingFirst f hf n k =
      Combinatorics.incompleteBellPoly n k
        (fun m ↦
          deltaBernoulliNumZ (deltaInv f hf) (isDeltaSeries_deltaInv f hf) (m : ℤ) (m - 1)) := by
  rw [deltaStirlingFirst_eq_incompleteBellPoly_deltaStirlingFirst f hf n k]
  refine Combinatorics.incompleteBellPoly_congr fun m hm _ ↦ ?_
  simpa using deltaStirlingFirst_eq_choose_mul_deltaBernoulliNumZ f hf (k := 1) (n := m) le_rfl hm

end TheoremTwoTwo

end Papers.arxiv_2602_00467
