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
public import Papers.arxiv_2602_00467.InversionAndBell
public import PaperLib.Combinatorics.Enumerative.ExponentialBell

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Schlömilch-Type Formula and Associated Logarithm Series

Formalization of Section 2 (Lemmas 2.3–2.4, Theorem 2.5, Corollary 2.6, Equation `(33)`,
Theorem 2.7 Schlömilch-type formula, and Theorem 2.8) from Dae San Kim and Taekyun Kim,
*Logarithms and Stirling numbers associated with delta series* (`arXiv:2602.00467`).
-/

@[expose] public section

namespace Papers.arxiv_2602_00467

open Finset
open PowerSeries (constantCoeff exp subst HasSubst)

/-! ### Private combinatorial, polynomial, and power-series helpers -/

section Helpers

private lemma sum_range_sum_range_eq_sum_Icc {M : Type*} [AddCommMonoid M] (n : ℕ)
    (g : ℕ → ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (k + 1), g k l =
      ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc l n, g k l := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    omega
  · intro p₁ _ p₂ _ heq
    cases p₁; cases p₂; cases heq; rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq
    exact ⟨⟨q.2, q.1⟩, by simp [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
  · intro _ _; rfl

private lemma sum_Icc_choose (j m : ℕ) :
    ∑ i ∈ Finset.Icc j m, i.choose j = (m + 1).choose (j + 1) := by
  induction m with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        (Nat.choose_eq_zero_of_lt (by omega) : Nat.choose 1 (j + 1 + 1) = 0)]
  | succ m ih =>
    by_cases hjm : j ≤ m + 1
    · rw [Finset.sum_Icc_succ_top hjm, ih, add_comm, ← Nat.choose_succ_succ]
    · rw [Finset.Icc_eq_empty hjm, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]

private lemma sum_Icc_choose_cast {R : Type*} [AddCommMonoidWithOne R] (j m : ℕ) :
    ∑ i ∈ Finset.Icc j m, (i.choose j : R) = ((m + 1).choose (j + 1) : R) := by
  rw [← Nat.cast_sum, sum_Icc_choose]

private lemma coeff_one_subst_exp_ps {R : Type*} [CommRing R] [Algebra ℚ R] {g : PowerSeries R}
    (hg : constantCoeff g = 0) :
    PowerSeries.coeff 1 ((exp R).subst g) = PowerSeries.coeff 1 g := by
  rw [PowerSeries.coeff_one_subst hg, PowerSeries.coeff_exp, Nat.factorial_one, Nat.cast_one,
    div_one, map_one, map_one, one_mul]

private lemma constantCoeff_subst_exp_ps {R : Type*} [CommRing R] [Algebra ℚ R]
    {g : PowerSeries R} (hg : constantCoeff g = 0) : constantCoeff ((exp R).subst g) = 1 := by
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (by simpa [PowerSeries.constantCoeff_eq] using hg), PowerSeries.constantCoeff_exp,
    Algebra.algebraMap_self (R := R), RingHom.id_apply]

private lemma rat_fac_ne_zero (m : ℕ) : (m.factorial : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)

private lemma rat_choose_eq_fac_div {a b : ℕ} (hab : b ≤ a) :
    (a.choose b : ℚ) = (a.factorial : ℚ) / ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) := by
  have h1 : (a.choose b : ℚ) * (b.factorial : ℚ) * ((a - b).factorial : ℚ) =
      (a.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hab
  rw [← h1]; field_simp [rat_fac_ne_zero]

private lemma rat_fac_eq_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
  exact_mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm

private lemma neg_one_pow_mul_descPochhammer_neg {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (-1 : R) ^ k * (descPochhammer R k).eval (-x) =
      (descPochhammer R k).eval (x + (k : R) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [descPochhammer_succ_right]
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      pow_succ, mul_assoc, mul_left_comm (-1 : R), ← mul_assoc ((-1 : R) ^ k), ih,
      descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    have hshift : x + ((k + 1 : ℕ) : R) - 1 = x + (k : R) := by push_cast; ring
    rw [hshift]
    ring

private lemma neg_one_pow_add_sub {R : Type*} [CommRing R] {j k : ℕ} (hjk : j ≤ k) :
    (-1 : R) ^ k * (-1 : R) ^ (k - j) = (-1 : R) ^ j := by
  have h2k : (-1 : R) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have hsum : k + (k - j) + j = 2 * k := by omega
  calc
    (-1 : R) ^ k * (-1 : R) ^ (k - j) =
        ((-1 : R) ^ k * (-1 : R) ^ (k - j)) * ((-1 : R) ^ j * (-1 : R) ^ j) := by
      rw [← sq, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (-1 : R) ^ (k + (k - j) + j) * (-1 : R) ^ j := by rw [pow_add, pow_add]; ring
    _ = (-1 : R) ^ j := by rw [hsum, h2k, one_mul]

private lemma rat_choose_mul_fac_div {n k j : ℕ} (hjk : j ≤ k) :
    ((n + k).choose (k - j) : ℚ) * ((n.factorial : ℚ) / ((n + k).factorial : ℚ)) =
      ((k.factorial : ℚ)⁻¹) * (k.choose j : ℚ) * (((n + j).choose j : ℚ))⁻¹ := by
  rw [rat_choose_eq_fac_div (by omega : k - j ≤ n + k), rat_choose_eq_fac_div hjk,
    rat_choose_eq_fac_div (by omega : j ≤ n + j)]
  have hsub1 : n + k - (k - j) = n + j := by omega
  have hsub2 : n + j - j = n := by omega
  rw [hsub1, hsub2]
  have hnkf : ((n + k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnjf : ((n + j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkjf : ((k - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

private lemma coeff_exp_deltaInv_sub_one_sub_X {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (hf : IsDeltaSeries f) :
    (exp R).subst (deltaInv f hf) - 1 - PowerSeries.C (associatedNum f hf 1) * PowerSeries.X =
      PowerSeries.X *
        PowerSeries.expGenSeries
          (fun m ↦ algebraMap ℚ R (((m + 1 : ℚ)⁻¹)) * associatedNum f hf (m + 1)) := by
  ext r
  cases r with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_sub,
      constantCoeff_subst_exp_ps (constantCoeff_deltaInv f hf), map_one, map_mul,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero, sub_self, sub_zero,
      map_mul, PowerSeries.constantCoeff_X, zero_mul]
  | succ r =>
    rw [PowerSeries.coeff_succ_X_mul]
    cases r with
    | zero =>
      rw [map_sub, map_sub, coeff_one_subst_exp_ps (constantCoeff_deltaInv f hf),
        associatedNum_one, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero 0), sub_zero,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_left rfl, mul_one, sub_self,
        PowerSeries.coeff_expGenSeries_zero]
    | succ m =>
      rw [map_sub, map_sub, coeff_exp_deltaInv, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero (m + 1)), sub_zero, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X, ite_eq_right (by omega : m + 1 + 1 ≠ 1), mul_zero, sub_zero,
        PowerSeries.coeff_expGenSeries_succ, ← mul_assoc, ← map_mul]
      congr 2
      have hm1 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.factorial_succ (m + 1)]
      push_cast
      field_simp

private lemma expShift_deltaInv_eq_C_mul_one_add_expGenSeries
    {R : Type*} [CommRing R] [Algebra ℚ R] (f : PowerSeries R) (hf : IsDeltaSeries f) :
    expShift (deltaInv f hf) =
      PowerSeries.C ((isDeltaSeries_deltaInv f hf).2.unit : R) *
        (1 + PowerSeries.expGenSeries
          (fun r ↦
            ↑((isDeltaSeries_deltaInv f hf).2.unit⁻¹) *
              algebraMap ℚ R (((r + 1 : ℚ)⁻¹)) * associatedNum f hf (r + 1))) := by
  set u := (isDeltaSeries_deltaInv f hf).2.unit
  ext r
  rw [PowerSeries.coeff_C_mul]
  cases r with
  | zero =>
    rw [coeff_expShift, zero_add, coeff_one_subst_exp_ps (constantCoeff_deltaInv f hf), map_add,
      PowerSeries.coeff_one, ite_eq_left rfl, PowerSeries.coeff_expGenSeries_zero, add_zero,
      mul_one]
    rfl
  | succ s =>
    rw [coeff_expShift, coeff_exp_deltaInv, map_add, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero s), zero_add, PowerSeries.coeff_expGenSeries_succ]
    have hfac : algebraMap ℚ R (((s + 1 + 1).factorial : ℚ)⁻¹) =
        algebraMap ℚ R (((s + 1).factorial : ℚ)⁻¹) *
          algebraMap ℚ R (((s + 1 + 1 : ℕ) : ℚ)⁻¹) := by
      rw [← map_mul]; congr 1
      have hs1 : ((s + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hs2 : ((s + 1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.factorial_succ (s + 1), Nat.cast_mul]
      field_simp
    calc
      algebraMap ℚ R (((s + 1 + 1).factorial : ℚ)⁻¹) * associatedNum f hf (s + 1 + 1)
        = ((u : R) * ↑(u⁻¹)) * (algebraMap ℚ R (((s + 1).factorial : ℚ)⁻¹) *
            algebraMap ℚ R (((s + 1 + 1 : ℕ) : ℚ)⁻¹)) * associatedNum f hf (s + 1 + 1) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, hfac]
      _ = (u : R) * (algebraMap ℚ R (((s + 1).factorial : ℚ)⁻¹) *
            (↑(u⁻¹) * algebraMap ℚ R (((s + 1 + 1 : ℕ) : ℚ)⁻¹) *
              associatedNum f hf (s + 1 + 1))) := by ring
      _ = (u : R) * (algebraMap ℚ R (((s + 1).factorial : ℚ)⁻¹) *
            (↑(u⁻¹) * algebraMap ℚ R ((((s + 1 : ℕ) : ℚ) + 1)⁻¹) *
              associatedNum f hf (s + 1 + 1))) :=
          congrArg (fun x : ℚ => (u : R) * (algebraMap ℚ R (((s + 1).factorial : ℚ)⁻¹) *
            (↑(u⁻¹) * algebraMap ℚ R x⁻¹ * associatedNum f hf (s + 1 + 1))))
            (by push_cast; ring)

private lemma one_add_expGenSeries_unit_zpow_eq_subst_binomialSeries {R : Type*} [CommRing R]
    [Algebra ℚ R] (y : ℕ → R) (m : ℤ) :
    let u₁ : (PowerSeries R)ˣ :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr
        (by simp : IsUnit (constantCoeff (1 + PowerSeries.expGenSeries y)))).unit
    (↑(u₁ ^ (-m)) : PowerSeries R) =
      ((PowerSeries.binomialSeries ℚ (-(m : ℚ))).map (algebraMap ℚ R)).subst
        (PowerSeries.expGenSeries y) := by
  intro u₁
  let E : PowerSeries R := PowerSeries.expGenSeries y
  have hEs : HasSubst E := PowerSeries.hasSubst_expGenSeries y
  let B : ℤ → PowerSeries R := fun z ↦
    (PowerSeries.binomialSeries ℚ (-(z : ℚ))).map (algebraMap ℚ R)
  have hB_mul : ∀ z : ℤ, B z * B (-z) = 1 := by
    intro z
    dsimp only [B]
    rw [← map_mul, ← PowerSeries.binomialSeries_add, Int.cast_neg, neg_neg, neg_add_cancel,
      PowerSeries.binomialSeries_zero, map_one]
  have hB_neg_nat : ∀ d : ℕ, (B (-(d : ℤ))).subst E = (1 + E) ^ d := by
    intro d
    dsimp only [B]
    rw [Int.cast_neg, Int.cast_natCast, neg_neg, PowerSeries.binomialSeries_nat, map_pow, map_add,
      map_one, PowerSeries.map_X, PowerSeries.subst_pow hEs, PowerSeries.subst_add hEs,
      PowerSeries.subst_one, PowerSeries.subst_X hEs]
  rcases m with d | d
  · have hmul1 : (B (d : ℤ)).subst E * (1 + E) ^ d = 1 := by
      rw [← hB_neg_nat d, ← PowerSeries.subst_mul hEs, hB_mul, PowerSeries.subst_one]
    have hu1d : (1 + E) ^ d = ↑(u₁ ^ (d : ℤ)) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      rfl
    have hmul2 : (↑(u₁ ^ (-(d : ℤ))) : PowerSeries R) * (1 + E) ^ d = 1 := by
      rw [hu1d, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    rw [hu1d] at hmul1 hmul2
    exact (u₁ ^ (d : ℤ)).isUnit.mul_right_cancel (hmul2.trans hmul1.symm)
  · rw [Int.negSucc_eq, neg_neg, ← Nat.cast_one, ← Nat.cast_add, zpow_natCast,
      Units.val_pow_eq_pow_val]
    exact (hB_neg_nat (d + 1)).symm

end Helpers

/-! ### Lemma 2.3: Incomplete Bell polynomials of normalized associated numbers -/

section LemmaTwoThree

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Lemma 2.3**: For any delta series $f(t)$ and integers $0 \le k \le n$,
$$B_{n, k}\!\left(\frac{p_2}{2}, \frac{p_3}{3}, \dots, \frac{p_{n-k+2}}{n-k+2}\right) =
\sum_{j=0}^{k} \binom{n + k}{k - j} \frac{n!}{(n + k)!} (-p_1)^{k - j} S_2(n + j, j; f(t)).$$ -/
theorem incompleteBellPoly_associatedNum_div (f : PowerSeries R) (hf : IsDeltaSeries f)
    {k n : ℕ} (_hkn : k ≤ n) :
    Combinatorics.incompleteBellPoly n k
        (fun m ↦ algebraMap ℚ R (((m + 1 : ℚ)⁻¹)) * associatedNum f hf (m + 1)) =
      ∑ j ∈ Finset.range (k + 1),
        ((n + k).choose (k - j) : R) *
          algebraMap ℚ R ((n.factorial : ℚ) / ((n + k).factorial : ℚ)) *
          (-associatedNum f hf 1) ^ (k - j) * deltaStirlingSecond f hf (n + j) j := by
  let x : ℕ → R := fun m ↦ algebraMap ℚ R (((m + 1 : ℚ)⁻¹)) * associatedNum f hf (m + 1)
  let p₁ : R := associatedNum f hf 1
  let A : PowerSeries R := (exp R).subst (deltaInv f hf) - 1
  let B : PowerSeries R := -PowerSeries.C p₁ * PowerSeries.X
  have hAB : A + B = PowerSeries.X * PowerSeries.expGenSeries x := by
    simpa [A, B, p₁, x, sub_eq_add_neg] using coeff_exp_deltaInv_sub_one_sub_X f hf
  have hLHS :
      PowerSeries.coeff (n + k) (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (A + B) ^ k) =
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * Combinatorics.incompleteBellPoly n k x := by
    rw [hAB, mul_pow, PowerSeries.smul_eq_C_mul, mul_left_comm, ← PowerSeries.smul_eq_C_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left k n), Nat.add_sub_cancel,
      PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow]
  have hRHS :
      PowerSeries.coeff (n + k) (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) • (A + B) ^ k) =
        ∑ j ∈ Finset.range (k + 1),
          algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
            (algebraMap ℚ R ((j.factorial : ℚ) / ((n + j).factorial : ℚ)) *
              deltaStirlingSecond f hf (n + j) j * (-p₁) ^ (k - j) * (k.choose j : R)) := by
    rw [add_pow, PowerSeries.coeff_smul, smul_eq_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hBpow : B ^ (k - j) = PowerSeries.X ^ (k - j) * PowerSeries.C ((-p₁) ^ (k - j)) := by
      dsimp only [B]
      rw [mul_pow, ← map_neg PowerSeries.C p₁, ← map_pow PowerSeries.C (-p₁) (k - j), mul_comm]
    have hrearr :
        A ^ j * B ^ (k - j) * (k.choose j : PowerSeries R) =
          PowerSeries.X ^ (k - j) *
            (PowerSeries.C ((-p₁) ^ (k - j)) * (A ^ j * (k.choose j : PowerSeries R))) := by
      rw [hBpow]
      ring
    have hsub : n + k - (k - j) = n + j := by omega
    rw [hrearr, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : k - j ≤ n + k), hsub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_natCast, coeff_exp_deltaInv_sub_one_pow]
    ring
  have hcoeff := hLHS.symm.trans hRHS
  have hmul := congrArg (algebraMap ℚ R (n.factorial : ℚ) * ·) hcoeff
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hnf, map_one, one_mul, Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hq : (n.factorial : ℚ) * ((k.factorial : ℚ)⁻¹ *
        ((j.factorial : ℚ) / ((n + j).factorial : ℚ)) * (k.choose j : ℚ)) =
      ((n + k).choose (k - j) : ℚ) * ((n.factorial : ℚ) / ((n + k).factorial : ℚ)) := by
    rw [rat_choose_mul_fac_div hjk, rat_choose_eq_fac_div (by omega : j ≤ n + j)]
    have hsub : n + j - j = n := by omega
    rw [hsub]
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnjf : ((n + j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  calc
    algebraMap ℚ R (n.factorial : ℚ) *
        (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
          (algebraMap ℚ R ((j.factorial : ℚ) / ((n + j).factorial : ℚ)) *
            deltaStirlingSecond f hf (n + j) j * (-p₁) ^ (k - j) * (k.choose j : R)))
      = algebraMap ℚ R ((n.factorial : ℚ) * ((k.factorial : ℚ)⁻¹ *
            ((j.factorial : ℚ) / ((n + j).factorial : ℚ)) * (k.choose j : ℚ))) *
          (-p₁) ^ (k - j) * deltaStirlingSecond f hf (n + j) j := by
      rw [← map_natCast (algebraMap ℚ R) (k.choose j), map_mul, map_mul, map_mul]
      ring
    _ = ((n + k).choose (k - j) : R) *
          algebraMap ℚ R ((n.factorial : ℚ) / ((n + k).factorial : ℚ)) *
          (-p₁) ^ (k - j) * deltaStirlingSecond f hf (n + j) j := by
      rw [hq, map_mul, map_natCast]

end LemmaTwoThree

/-! ### Lemma 2.4: Associated Bernoulli numbers via incomplete Bell polynomials -/

section LemmaTwoFour

/-- **Lemma 2.4** (complex order $\alpha \in \mathbb{C}$):
$$B_{n, \bar{f}(t)}^{(\alpha)} = \sum_{k=0}^{n} (-\alpha)_k p_1^{-\alpha - k}
B_{n, k}\!\left(\frac{p_2}{2}, \frac{p_3}{3}, \dots, \frac{p_{n-k+2}}{n-k+2}\right).$$ -/
theorem deltaBernoulliNum_deltaInv_eq_sum_incompleteBellPoly
    (f : PowerSeries ℂ) (hf : IsDeltaSeries f) (α : ℂ) (n : ℕ) :
    deltaBernoulliNum (deltaInv f hf) (isDeltaSeries_deltaInv f hf) α n =
      ∑ k ∈ Finset.range (n + 1),
        (descPochhammer ℂ k).eval (-α) *
          (PowerSeries.coeff 1 (deltaInv f hf)) ^ (-α - (k : ℂ)) *
          Combinatorics.incompleteBellPoly n k
            (fun r ↦ ((r + 1 : ℂ)⁻¹) * associatedNum f hf (r + 1)) := by
  let c₁ : ℂ := PowerSeries.coeff 1 (deltaInv f hf)
  have hc₁ : c₁ ≠ 0 := (isDeltaSeries_deltaInv f hf).isUnit_coeff_one.ne_zero
  let x : ℕ → ℂ := fun r ↦ ((r + 1 : ℂ)⁻¹) * associatedNum f hf (r + 1)
  let y : ℕ → ℂ := fun r ↦ c₁⁻¹ * x r
  have hexpShift :
      expShift (deltaInv f hf) = PowerSeries.C c₁ * (1 + PowerSeries.expGenSeries y) := by
    rw [expShift_deltaInv_eq_C_mul_one_add_expGenSeries f hf]
    congr 1; congr 1; ext r; simp [y, x, c₁, mul_assoc]
  have hsub_eq :
      PowerSeries.C c₁⁻¹ * expShift (deltaInv f hf) - 1 = PowerSeries.expGenSeries y := by
    rw [hexpShift, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₁, map_one, one_mul,
      add_sub_cancel_left]
  have h0 : (exp ℂ).subst (PowerSeries.C 0 * deltaInv f hf) = 1 := by
    simp [PowerSeries.subst_zero_eq_C_constantCoeff]
  rw [deltaBernoulliNum_def, eval_deltaBernoulliPoly, h0, mul_one, invExpShiftPow_def, hsub_eq,
    PowerSeries.coeff_C_mul,
    PowerSeries.coeff_subst_eq_sum_range _ (PowerSeries.constantCoeff_expGenSeries y) n,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_binomialSeries_eq_descPochhammer, map_div₀, map_one, map_natCast,
    smul_eq_mul]
  have hbell := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k y
  rw [PowerSeries.coeff_smul, smul_eq_mul] at hbell
  simp only [map_inv₀, map_natCast] at hbell
  have hsmul : Combinatorics.incompleteBellPoly n k y = c₁ ^ (-(k : ℂ)) *
      Combinatorics.incompleteBellPoly n k x := by
    rw [Combinatorics.incompleteBellPoly_smul, inv_pow, ← Complex.cpow_natCast,
      ← Complex.cpow_neg]
  calc
    (n.factorial : ℂ) *
        (c₁ ^ (-α) * ((1 / (k.factorial : ℂ) * (descPochhammer ℂ k).eval (-α)) *
          PowerSeries.coeff n ((PowerSeries.expGenSeries y) ^ k)))
      = (n.factorial : ℂ) *
          (c₁ ^ (-α) * ((descPochhammer ℂ k).eval (-α) *
            ((k.factorial : ℂ)⁻¹ * PowerSeries.coeff n ((PowerSeries.expGenSeries y) ^ k)))) := by
      ring
    _ = ((n.factorial : ℂ) * (n.factorial : ℂ)⁻¹) * (descPochhammer ℂ k).eval (-α) *
          (c₁ ^ (-α) * c₁ ^ (-(k : ℂ))) * Combinatorics.incompleteBellPoly n k x := by
      rw [hbell, hsmul]; ring
    _ = (descPochhammer ℂ k).eval (-α) * c₁ ^ (-α - (k : ℂ)) *
          Combinatorics.incompleteBellPoly n k x := by
      rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul,
        ← Complex.cpow_add _ _ hc₁, sub_eq_add_neg]

/-- **Lemma 2.4** (integer order $m \in \mathbb{Z}$ over a commutative $\mathbb{Q}$-algebra):
$$B_{n, \bar{f}(t)}^{(m)} = \sum_{k=0}^{n} (-m)_k p_1^{-m - k}
B_{n, k}\!\left(\frac{p_2}{2}, \frac{p_3}{3}, \dots, \frac{p_{n-k+2}}{n-k+2}\right).$$ -/
theorem deltaBernoulliNumZ_deltaInv_eq_sum_incompleteBellPoly
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (hf : IsDeltaSeries f) (m : ℤ) (n : ℕ) :
    deltaBernoulliNumZ (deltaInv f hf) (isDeltaSeries_deltaInv f hf) m n =
      ∑ k ∈ Finset.range (n + 1),
        (descPochhammer R k).eval (-(m : R)) *
          ↑((isDeltaSeries_deltaInv f hf).2.unit ^ (-m - (k : ℤ))) *
          Combinatorics.incompleteBellPoly n k
            (fun r ↦ algebraMap ℚ R (((r + 1 : ℚ)⁻¹)) * associatedNum f hf (r + 1)) := by
  set u := (isDeltaSeries_deltaInv f hf).2.unit
  let x : ℕ → R := fun r ↦ algebraMap ℚ R (((r + 1 : ℚ)⁻¹)) * associatedNum f hf (r + 1)
  let y : ℕ → R := fun r ↦ ↑(u⁻¹) * x r
  let E : PowerSeries R := PowerSeries.expGenSeries y
  let u₁ : (PowerSeries R)ˣ :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr
      (by simp [E] : IsUnit (constantCoeff (1 + E)))).unit
  have hexpShift : expShift (deltaInv f hf) = PowerSeries.C (u : R) * (1 + E) := by
    simpa [u, E, y, x, mul_assoc] using expShift_deltaInv_eq_C_mul_one_add_expGenSeries f hf
  have hu_prod :
      (isUnit_expShift (isDeltaSeries_deltaInv f hf)).unit =
        Units.map PowerSeries.C.toMonoidHom u * u₁ := by
    ext r
    exact congrArg (PowerSeries.coeff r) hexpShift
  have hinv_eq :
      invExpShiftZPow (deltaInv f hf) (isDeltaSeries_deltaInv f hf) m =
        PowerSeries.C (↑(u ^ (-m)) : R) * (↑(u₁ ^ (-m)) : PowerSeries R) := by
    rw [invExpShiftZPow_def, hu_prod, mul_zpow, Units.val_mul, ← map_zpow]
    rfl
  have hu1_zpow := one_add_expGenSeries_unit_zpow_eq_subst_binomialSeries y m
  dsimp only at hu1_zpow
  rw [deltaBernoulliNumZ_def, hinv_eq, hu1_zpow, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_subst_eq_sum_range _ (PowerSeries.constantCoeff_expGenSeries y) n,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  clear hk
  have heval_map : algebraMap ℚ R ((descPochhammer ℚ k).eval (-(m : ℚ))) =
      (descPochhammer R k).eval (-(m : R)) := by
    induction k with
    | zero => simp
    | succ k ih => simp [descPochhammer_succ_right, ih]
  rw [PowerSeries.coeff_map, PowerSeries.coeff_binomialSeries_eq_descPochhammer, map_mul,
    RingHom.map_rat_algebraMap, heval_map, smul_eq_mul]
  have hbell := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n k y
  rw [PowerSeries.coeff_smul, smul_eq_mul] at hbell
  have hsmul : Combinatorics.incompleteBellPoly n k y =
      ↑(u ^ (-(k : ℤ))) * Combinatorics.incompleteBellPoly n k x := by
    rw [Combinatorics.incompleteBellPoly_smul, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val]
  calc
    algebraMap ℚ R (n.factorial : ℚ) *
        (↑(u ^ (-m)) * ((algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            (descPochhammer R k).eval (-(m : R))) * PowerSeries.coeff n (E ^ k)))
      = algebraMap ℚ R (n.factorial : ℚ) *
          (↑(u ^ (-m)) * ((descPochhammer R k).eval (-(m : R)) *
            (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * PowerSeries.coeff n (E ^ k)))) := by
      rw [one_div]; ring
    _ = (algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) *
          (descPochhammer R k).eval (-(m : R)) * (↑(u ^ (-m)) * ↑(u ^ (-(k : ℤ)))) *
          Combinatorics.incompleteBellPoly n k x := by
      rw [hbell, hsmul]
      ring
    _ = (descPochhammer R k).eval (-(m : R)) * ↑(u ^ (-m - (k : ℤ))) *
          Combinatorics.incompleteBellPoly n k x := by
      rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one,
        one_mul, ← Units.val_mul, ← zpow_add, sub_eq_add_neg]

end LemmaTwoFour

/-! ### Theorem 2.5 and Corollary 2.6 -/

section TheoremTwoFiveAndCorollaryTwoSix

/-- **Theorem 2.5** (complex order $\alpha \in \mathbb{C}$):
$$B_{n, \bar{f}(t)}^{(\alpha)} = \sum_{k=0}^{n} \sum_{j=0}^{k}
\binom{\alpha + k - 1}{k} \binom{k}{j} \binom{n + j}{j}^{-1} (-1)^j
\bigl(\bar{f}'(0)\bigr)^{-\alpha - j} S_2(n + j, j; f(t)).$$ -/
theorem deltaBernoulliNum_deltaInv_eq_sum_deltaStirlingSecond
    (f : PowerSeries ℂ) (hf : IsDeltaSeries f) (α : ℂ) (n : ℕ) :
    deltaBernoulliNum (deltaInv f hf) (isDeltaSeries_deltaInv f hf) α n =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        ((k.factorial : ℂ)⁻¹ * (descPochhammer ℂ k).eval (α + (k : ℂ) - 1)) *
          (k.choose j : ℂ) * (((n + j).choose j : ℂ))⁻¹ *
          (-1 : ℂ) ^ j * (PowerSeries.coeff 1 (deltaInv f hf)) ^ (-α - (j : ℂ)) *
          deltaStirlingSecond f hf (n + j) j := by
  let c₁ : ℂ := PowerSeries.coeff 1 (deltaInv f hf)
  have hc₁ : c₁ ≠ 0 := (isDeltaSeries_deltaInv f hf).isUnit_coeff_one.ne_zero
  rw [deltaBernoulliNum_deltaInv_eq_sum_incompleteBellPoly]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hbell_eq :
      Combinatorics.incompleteBellPoly n k
          (fun r ↦ ((r + 1 : ℂ)⁻¹) * associatedNum f hf (r + 1)) =
        Combinatorics.incompleteBellPoly n k
          (fun m ↦ algebraMap ℚ ℂ (((m + 1 : ℚ)⁻¹)) * associatedNum f hf (m + 1)) := by
    refine Combinatorics.incompleteBellPoly_congr fun r _ _ ↦ ?_
    simp
  rw [hbell_eq, incompleteBellPoly_associatedNum_div f hf hkn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hq : ((n + k).choose (k - j) : ℂ) *
        algebraMap ℚ ℂ ((n.factorial : ℚ) / ((n + k).factorial : ℚ)) =
      ((k.factorial : ℂ)⁻¹) * (k.choose j : ℂ) * (((n + j).choose j : ℂ))⁻¹ := by
    rw [← map_natCast (algebraMap ℚ ℂ) ((n + k).choose (k - j)), ← map_mul,
      rat_choose_mul_fac_div (n := n) hjk, map_mul, map_mul, map_natCast]
    simp
  have hp1_neg : (-associatedNum f hf 1) ^ (k - j) = (-1 : ℂ) ^ (k - j) * c₁ ^ (k - j) := by
    rw [associatedNum_one, neg_eq_neg_one_mul, mul_pow]
  have hcpow : c₁ ^ (-α - (k : ℂ)) * c₁ ^ (k - j) = c₁ ^ (-α - (j : ℂ)) := by
    rw [← Complex.cpow_natCast c₁ (k - j), ← Complex.cpow_add _ _ hc₁]
    congr 1
    have hcast : ((k - j : ℕ) : ℂ) = (k : ℂ) - (j : ℂ) := Nat.cast_sub hjk
    rw [hcast]
    ring
  have hpoch := neg_one_pow_mul_descPochhammer_neg α k
  have hsign := neg_one_pow_add_sub (R := ℂ) hjk
  have h2k : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    (descPochhammer ℂ k).eval (-α) * c₁ ^ (-α - (k : ℂ)) *
        (((n + k).choose (k - j) : ℂ) *
          algebraMap ℚ ℂ ((n.factorial : ℚ) / ((n + k).factorial : ℚ)) *
          (-associatedNum f hf 1) ^ (k - j) * deltaStirlingSecond f hf (n + j) j)
      = (((n + k).choose (k - j) : ℂ) *
            algebraMap ℚ ℂ ((n.factorial : ℚ) / ((n + k).factorial : ℚ))) *
          (((-1 : ℂ) ^ k * (-1 : ℂ) ^ (k - j)) *
            ((-1 : ℂ) ^ k * (descPochhammer ℂ k).eval (-α))) *
          (c₁ ^ (-α - (k : ℂ)) * c₁ ^ (k - j)) * deltaStirlingSecond f hf (n + j) j := by
      rw [hp1_neg]
      calc
        (descPochhammer ℂ k).eval (-α) * c₁ ^ (-α - (k : ℂ)) *
            (((n + k).choose (k - j) : ℂ) *
              algebraMap ℚ ℂ ((n.factorial : ℚ) / ((n + k).factorial : ℚ)) *
              ((-1 : ℂ) ^ (k - j) * c₁ ^ (k - j)) * deltaStirlingSecond f hf (n + j) j)
          = (((n + k).choose (k - j) : ℂ) *
                algebraMap ℚ ℂ ((n.factorial : ℚ) / ((n + k).factorial : ℚ))) *
              (((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ (k - j) *
                (descPochhammer ℂ k).eval (-α)) *
              (c₁ ^ (-α - (k : ℂ)) * c₁ ^ (k - j)) * deltaStirlingSecond f hf (n + j) j := by
          rw [h2k]
          ring
        _ = _ := by ring
    _ = ((k.factorial : ℂ)⁻¹ * (descPochhammer ℂ k).eval (α + (k : ℂ) - 1)) *
          (k.choose j : ℂ) * (((n + j).choose j : ℂ))⁻¹ *
          (-1 : ℂ) ^ j * c₁ ^ (-α - (j : ℂ)) * deltaStirlingSecond f hf (n + j) j := by
      rw [hq, hsign, hpoch, hcpow]
      ring

/-- **Theorem 2.5** (integer order $m \in \mathbb{Z}$ over a commutative $\mathbb{Q}$-algebra):
$$B_{n, \bar{f}(t)}^{(m)} = \sum_{k=0}^{n} \sum_{j=0}^{k}
\binom{m + k - 1}{k} \binom{k}{j} \binom{n + j}{j}^{-1} (-1)^j
\bigl(\bar{f}'(0)\bigr)^{-m - j} S_2(n + j, j; f(t)).$$ -/
theorem deltaBernoulliNumZ_deltaInv_eq_sum_deltaStirlingSecond
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (hf : IsDeltaSeries f) (m : ℤ) (n : ℕ) :
    deltaBernoulliNumZ (deltaInv f hf) (isDeltaSeries_deltaInv f hf) m n =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
            (descPochhammer R k).eval ((m : R) + (k : R) - 1)) *
          (k.choose j : R) * algebraMap ℚ R ((((n + j).choose j : ℚ))⁻¹) *
          (-1 : R) ^ j * ↑((isDeltaSeries_deltaInv f hf).2.unit ^ (-m - (j : ℤ))) *
          deltaStirlingSecond f hf (n + j) j := by
  set u := (isDeltaSeries_deltaInv f hf).2.unit
  rw [deltaBernoulliNumZ_deltaInv_eq_sum_incompleteBellPoly]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [incompleteBellPoly_associatedNum_div f hf hkn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hq : ((n + k).choose (k - j) : R) *
        algebraMap ℚ R ((n.factorial : ℚ) / ((n + k).factorial : ℚ)) =
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) * (k.choose j : R) *
        algebraMap ℚ R ((((n + j).choose j : ℚ))⁻¹) := by
    rw [← map_natCast (algebraMap ℚ R) ((n + k).choose (k - j)), ← map_mul,
      rat_choose_mul_fac_div (n := n) hjk, map_mul, map_mul, map_natCast]
  have hp1_neg : (-associatedNum f hf 1) ^ (k - j) = (-1 : R) ^ (k - j) * (u : R) ^ (k - j) := by
    rw [associatedNum_one, neg_eq_neg_one_mul, mul_pow]
    rfl
  have hupow : (↑(u ^ (-m - (k : ℤ))) : R) * (u : R) ^ (k - j) = ↑(u ^ (-m - (j : ℤ))) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast u (k - j), ← Units.val_mul, ← zpow_add]
    congr 2
    omega
  have hpoch := neg_one_pow_mul_descPochhammer_neg (m : R) k
  have hsign := neg_one_pow_add_sub (R := R) hjk
  have h2k : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    (descPochhammer R k).eval (-(m : R)) * ↑(u ^ (-m - (k : ℤ))) *
        (((n + k).choose (k - j) : R) *
          algebraMap ℚ R ((n.factorial : ℚ) / ((n + k).factorial : ℚ)) *
          (-associatedNum f hf 1) ^ (k - j) * deltaStirlingSecond f hf (n + j) j)
      = (((n + k).choose (k - j) : R) *
            algebraMap ℚ R ((n.factorial : ℚ) / ((n + k).factorial : ℚ))) *
          (((-1 : R) ^ k * (-1 : R) ^ (k - j)) *
            ((-1 : R) ^ k * (descPochhammer R k).eval (-(m : R)))) *
          (↑(u ^ (-m - (k : ℤ))) * (u : R) ^ (k - j)) * deltaStirlingSecond f hf (n + j) j := by
      rw [hp1_neg]
      calc
        (descPochhammer R k).eval (-(m : R)) * ↑(u ^ (-m - (k : ℤ))) *
            (((n + k).choose (k - j) : R) *
              algebraMap ℚ R ((n.factorial : ℚ) / ((n + k).factorial : ℚ)) *
              ((-1 : R) ^ (k - j) * (u : R) ^ (k - j)) * deltaStirlingSecond f hf (n + j) j)
          = (((n + k).choose (k - j) : R) *
                algebraMap ℚ R ((n.factorial : ℚ) / ((n + k).factorial : ℚ))) *
              (((-1 : R) ^ k * (-1 : R) ^ k) * (-1 : R) ^ (k - j) *
                (descPochhammer R k).eval (-(m : R))) *
              (↑(u ^ (-m - (k : ℤ))) * (u : R) ^ (k - j)) *
              deltaStirlingSecond f hf (n + j) j := by
          rw [h2k]
          ring
        _ = _ := by ring
    _ = (algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
            (descPochhammer R k).eval ((m : R) + (k : R) - 1)) *
          (k.choose j : R) * algebraMap ℚ R ((((n + j).choose j : ℚ))⁻¹) *
          (-1 : R) ^ j * ↑(u ^ (-m - (j : ℤ))) * deltaStirlingSecond f hf (n + j) j := by
      rw [hq, hsign, hpoch, hupow]
      ring

/-- **Corollary 2.6** (order $\alpha = 1$ over $\mathbb{C}$):
$$B_{n, \bar{f}(t)} = \sum_{j=0}^{n} \binom{n + 1}{j + 1} \binom{n + j}{j}^{-1} (-1)^j
\bigl(\bar{f}'(0)\bigr)^{-1 - j} S_2(n + j, j; f(t)).$$ -/
theorem deltaBernoulliNum_deltaInv_one
    (f : PowerSeries ℂ) (hf : IsDeltaSeries f) (n : ℕ) :
    deltaBernoulliNum (deltaInv f hf) (isDeltaSeries_deltaInv f hf) 1 n =
      ∑ j ∈ Finset.range (n + 1),
        ((n + 1).choose (j + 1) : ℂ) * (((n + j).choose j : ℂ))⁻¹ *
          (-1 : ℂ) ^ j * (PowerSeries.coeff 1 (deltaInv f hf)) ^ (-(1 : ℂ) - (j : ℂ)) *
          deltaStirlingSecond f hf (n + j) j := by
  rw [deltaBernoulliNum_deltaInv_eq_sum_deltaStirlingSecond]
  have hpoch : ∀ k : ℕ,
      (k.factorial : ℂ)⁻¹ * (descPochhammer ℂ k).eval ((1 : ℂ) + (k : ℂ) - 1) = 1 := by
    intro k
    rw [add_sub_cancel_left, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  simp_rw [hpoch, one_mul]
  rw [sum_range_sum_range_eq_sum_Icc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_assoc]
  rw [← Finset.sum_mul, sum_Icc_choose_cast]

/-- **Corollary 2.6** (order $m = 1$ over a commutative $\mathbb{Q}$-algebra):
$$B_{n, \bar{f}(t)} = \sum_{j=0}^{n} \binom{n + 1}{j + 1} \binom{n + j}{j}^{-1} (-1)^j
\bigl(\bar{f}'(0)\bigr)^{-1 - j} S_2(n + j, j; f(t)).$$ -/
theorem deltaBernoulliNumZ_deltaInv_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (hf : IsDeltaSeries f) (n : ℕ) :
    deltaBernoulliNumZ (deltaInv f hf) (isDeltaSeries_deltaInv f hf) 1 n =
      ∑ j ∈ Finset.range (n + 1),
        ((n + 1).choose (j + 1) : R) *
          algebraMap ℚ R ((((n + j).choose j : ℚ))⁻¹) *
          (-1 : R) ^ j * ↑((isDeltaSeries_deltaInv f hf).2.unit ^ (-(1 : ℤ) - (j : ℤ))) *
          deltaStirlingSecond f hf (n + j) j := by
  rw [deltaBernoulliNumZ_deltaInv_eq_sum_deltaStirlingSecond]
  have hpoch : ∀ k : ℕ,
      algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
        (descPochhammer R k).eval (((1 : ℤ) : R) + (k : R) - 1) = 1 := by
    intro k
    rw [Int.cast_one, add_sub_cancel_left, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_self, ← map_natCast (algebraMap ℚ R), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]
  simp_rw [hpoch, one_mul]
  rw [sum_range_sum_range_eq_sum_Icc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_assoc]
  rw [← Finset.sum_mul, sum_Icc_choose_cast]

end TheoremTwoFiveAndCorollaryTwoSix

/-! ### Equation `(33)` and Theorems 2.7–2.8 (Schlömilch-type formula and logarithm) -/

section SchlomilchAndLog

/-- **Equation `(33)(i)`**: For $1 \le k \le n$ and $0 \le j \le n - k$,
$$(n + j) \sum_{i = j}^{n - k} \binom{n + i - 1}{i} \binom{i}{j} =
n \binom{2n - k}{n} \binom{n - k}{j}.$$ -/
theorem sum_choose_mul_choose_Icc {k n j : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hj : j ≤ n - k) :
    ((n + j : ℕ) : ℚ) *
        ∑ i ∈ Finset.Icc j (n - k), (((n + i - 1).choose i : ℚ) * (i.choose j : ℚ)) =
      (n : ℚ) * (((2 * n - k).choose n : ℚ) * ((n - k).choose j : ℚ)) := by
  have hn1 : 1 ≤ n := hk.trans hkn
  have hterm : ∀ i ∈ Finset.Icc j (n - k),
      ((n + j : ℕ) : ℚ) * (((n + i - 1).choose i : ℚ) * (i.choose j : ℚ)) =
        (n : ℚ) * ((n + j).choose j : ℚ) * ((n + i - 1).choose (n + j - 1) : ℚ) := by
    intro i hi
    have hji : j ≤ i := (Finset.mem_Icc.mp hi).1
    rw [rat_choose_eq_fac_div (by omega : i ≤ n + i - 1), rat_choose_eq_fac_div hji,
      rat_choose_eq_fac_div (by omega : j ≤ n + j),
      rat_choose_eq_fac_div (by omega : n + j - 1 ≤ n + i - 1)]
    have hs1 : n + i - 1 - i = n - 1 := by omega
    have hs2 : n + j - j = n := by omega
    have hs3 : n + i - 1 - (n + j - 1) = i - j := by omega
    rw [hs1, hs2, hs3, rat_fac_eq_mul_pred hn1, rat_fac_eq_mul_pred (by omega : 1 ≤ n + j)]
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnj0 : ((n + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [rat_fac_ne_zero]
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hshift :
      ∑ i ∈ Finset.Icc j (n - k), ((n + i - 1).choose (n + j - 1) : ℚ) =
        ∑ m ∈ Finset.Icc (n + j - 1) (2 * n - k - 1), (m.choose (n + j - 1) : ℚ) := by
    refine Finset.sum_bij (fun i _ ↦ n + i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm
      exact ⟨m + 1 - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hshift, sum_Icc_choose_cast]
  have htop : 2 * n - k - 1 + 1 = 2 * n - k := by omega
  have hbot : n + j - 1 + 1 = n + j := by omega
  rw [htop, hbot]
  have hbin : ((n + j).choose j : ℚ) * ((2 * n - k).choose (n + j) : ℚ) =
      ((2 * n - k).choose n : ℚ) * ((n - k).choose j : ℚ) := by
    rw [rat_choose_eq_fac_div (by omega : j ≤ n + j),
      rat_choose_eq_fac_div (by omega : n + j ≤ 2 * n - k),
      rat_choose_eq_fac_div (by omega : n ≤ 2 * n - k), rat_choose_eq_fac_div hj]
    have hs1 : n + j - j = n := by omega
    have hs2 : 2 * n - k - (n + j) = n - k - j := by omega
    have hs3 : 2 * n - k - n = n - k := by omega
    rw [hs1, hs2, hs3]
    field_simp [rat_fac_ne_zero]
  rw [mul_assoc (n : ℚ), hbin]

/-- **Equation `(33)(ii)`**: For $1 \le k \le n$ and $0 \le j \le n - k$,
$$\binom{n - 1}{k - 1} \binom{2n - k}{n} \frac{n}{n + j} \binom{n - k}{j}
\binom{n - k + j}{j}^{-1} =
\binom{n + j - 1}{n + j - k} \binom{2n - k}{n - k - j}.$$ -/
theorem choose_schlomilch_coeff {k n j : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hj : j ≤ n - k) :
    (((n - 1).choose (k - 1) : ℚ) * ((2 * n - k).choose n : ℚ) *
        ((n : ℚ) / ((n + j : ℕ) : ℚ)) * ((n - k).choose j : ℚ) *
        (((n - k + j).choose j : ℚ))⁻¹) =
      (((n + j - 1).choose (n + j - k) : ℚ) * ((2 * n - k).choose (n - k - j) : ℚ)) := by
  have hn1 : 1 ≤ n := hk.trans hkn
  rw [rat_choose_eq_fac_div (by omega : k - 1 ≤ n - 1),
    rat_choose_eq_fac_div (by omega : n ≤ 2 * n - k), rat_choose_eq_fac_div hj,
    rat_choose_eq_fac_div (by omega : j ≤ n - k + j),
    rat_choose_eq_fac_div (by omega : n + j - k ≤ n + j - 1),
    rat_choose_eq_fac_div (by omega : n - k - j ≤ 2 * n - k)]
  have hs1 : n - 1 - (k - 1) = n - k := by omega
  have hs2 : 2 * n - k - n = n - k := by omega
  have hs3 : n - k + j - j = n - k := by omega
  have hs4 : n + j - 1 - (n + j - k) = k - 1 := by omega
  have hs5 : 2 * n - k - (n - k - j) = n + j := by omega
  have hnkj_eq : n - k + j = n + j - k := by omega
  rw [hs1, hs2, hs3, hs4, hs5, hnkj_eq, rat_fac_eq_mul_pred hn1,
    rat_fac_eq_mul_pred (by omega : 1 ≤ n + j)]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnj0 : ((n + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [rat_fac_ne_zero]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Theorem 2.7 (Schlömilch-type formula)**: For any delta series $f(t)$ and integers
$0 \le k \le n$,
$$S_1(n, k; f(t)) = \sum_{j=0}^{n - k} \binom{n + j - 1}{n + j - k} \binom{2n - k}{n - k - j}
(-1)^j \bigl(\bar{f}'(0)\bigr)^{-n - j} S_2(n - k + j, j; f(t)).$$ -/
theorem deltaStirlingFirst_eq_sum_deltaStirlingSecond
    (f : PowerSeries R) (hf : IsDeltaSeries f) {k n : ℕ} (hkn : k ≤ n) :
    deltaStirlingFirst f hf n k =
      ∑ j ∈ Finset.range (n - k + 1),
        (((n + j - 1).choose (n + j - k) : R) * ((2 * n - k).choose (n - k - j) : R) *
          (-1 : R) ^ j * ↑((isDeltaSeries_deltaInv f hf).2.unit ^ (-((n + j : ℕ) : ℤ))) *
          deltaStirlingSecond f hf (n - k + j) j) := by
  set u := (isDeltaSeries_deltaInv f hf).2.unit
  cases k with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      rw [deltaStirlingFirst_succ_zero]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hlt : n + 1 + j - 1 < n + 1 + j - 0 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
  | succ k =>
    have hk : 1 ≤ k + 1 := Nat.succ_pos k
    rw [deltaStirlingFirst_eq_choose_mul_deltaBernoulliNumZ f hf hk hkn,
      deltaBernoulliNumZ_deltaInv_eq_sum_deltaStirlingSecond,
      sum_range_sum_range_eq_sum_Icc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjnk : j ≤ n - (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpoch : ∀ i : ℕ,
        algebraMap ℚ R ((i.factorial : ℚ)⁻¹) *
          (descPochhammer R i).eval ((((k + 1 + (n - (k + 1)) : ℕ) : ℤ) : R) + (i : R) - 1) =
        ((n + i - 1).choose i : R) := by
      intro i
      have harg : ((((k + 1 + (n - (k + 1)) : ℕ) : ℤ) : R) + (i : R) - 1) =
          ((n + i - 1 : ℕ) : R) := by
        have hnat : k + 1 + (n - (k + 1)) + i - 1 = n + i - 1 := by omega
        rw [← hnat, Nat.cast_sub (by omega : 1 ≤ k + 1 + (n - (k + 1)) + i)]
        push_cast
        ring
      rw [harg, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)), map_one, one_mul]
    have harg_n : ((n : ℤ) : R) = (((k + 1 + (n - (k + 1)) : ℕ) : ℤ) : R) := by
      congr 2; omega
    have hinner :
        ∑ i ∈ Finset.Icc j (n - (k + 1)),
          (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) *
              (descPochhammer R i).eval (((n : ℤ) : R) + (i : R) - 1)) *
            (i.choose j : R) * algebraMap ℚ R ((((n - (k + 1) + j).choose j : ℚ))⁻¹) *
            (-1 : R) ^ j * ↑(u ^ (-(n : ℤ) - (j : ℤ))) *
            deltaStirlingSecond f hf (n - (k + 1) + j) j =
        ((∑ i ∈ Finset.Icc j (n - (k + 1)), (((n + i - 1).choose i : R) * (i.choose j : R))) *
          algebraMap ℚ R ((((n - (k + 1) + j).choose j : ℚ))⁻¹)) *
          (-1 : R) ^ j * ↑(u ^ (-((n + j : ℕ) : ℤ))) *
          deltaStirlingSecond f hf (n - (k + 1) + j) j := by
      have hcongr :
          ∑ i ∈ Finset.Icc j (n - (k + 1)),
            (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) *
                (descPochhammer R i).eval (((n : ℤ) : R) + (i : R) - 1)) *
              (i.choose j : R) * algebraMap ℚ R ((((n - (k + 1) + j).choose j : ℚ))⁻¹) *
              (-1 : R) ^ j * ↑(u ^ (-(n : ℤ) - (j : ℤ))) *
              deltaStirlingSecond f hf (n - (k + 1) + j) j =
          ∑ i ∈ Finset.Icc j (n - (k + 1)),
            (((n + i - 1).choose i : R) * (i.choose j : R)) *
              (algebraMap ℚ R ((((n - (k + 1) + j).choose j : ℚ))⁻¹) *
                (-1 : R) ^ j * ↑(u ^ (-((n + j : ℕ) : ℤ))) *
                deltaStirlingSecond f hf (n - (k + 1) + j) j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [harg_n, hpoch i]
        have hz : -(n : ℤ) - (j : ℤ) = -((n + j : ℕ) : ℤ) := by push_cast; ring
        rw [hz]
        ring
      rw [hcongr, ← Finset.sum_mul]
      ring
    rw [hinner, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    congr 3
    have hq1 :
        ∑ i ∈ Finset.Icc j (n - (k + 1)), (((n + i - 1).choose i : R) * (i.choose j : R)) =
          algebraMap ℚ R
            (∑ i ∈ Finset.Icc j (n - (k + 1)),
              (((n + i - 1).choose i : ℚ) * (i.choose j : ℚ))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_natCast, map_natCast]
    have hq2 :
        ((n - 1).choose (k + 1 - 1) : R) *
          algebraMap ℚ R
            (∑ i ∈ Finset.Icc j (n - (k + 1)), (((n + i - 1).choose i : ℚ) * (i.choose j : ℚ))) *
          algebraMap ℚ R ((((n - (k + 1) + j).choose j : ℚ))⁻¹) =
        algebraMap ℚ R
          ((((n - 1).choose (k + 1 - 1) : ℚ) * ((2 * n - (k + 1)).choose n : ℚ) *
            ((n : ℚ) / ((n + j : ℕ) : ℚ)) * ((n - (k + 1)).choose j : ℚ) *
            (((n - (k + 1) + j).choose j : ℚ))⁻¹)) := by
      have hsum := sum_choose_mul_choose_Icc hk hkn hjnk
      have hnj0 : ((n + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum_div :
          ∑ i ∈ Finset.Icc j (n - (k + 1)), (((n + i - 1).choose i : ℚ) * (i.choose j : ℚ)) =
            ((n : ℚ) / ((n + j : ℕ) : ℚ)) *
              (((2 * n - (k + 1)).choose n : ℚ) * ((n - (k + 1)).choose j : ℚ)) := by
        rw [div_mul_eq_mul_div, eq_div_iff hnj0, mul_comm _ ((n + j : ℕ) : ℚ)]
        exact hsum
      rw [hsum_div, ← map_natCast (algebraMap ℚ R) ((n - 1).choose (k + 1 - 1)), ← map_mul,
        ← map_mul]
      congr 1
      ring
    rw [hq1, hq2, choose_schlomilch_coeff hk hkn hjnk, map_mul, map_natCast, map_natCast]

/-- **Theorem 2.8** (coefficient form): For any delta series $f(t)$ and $n \ge 1$,
$$[t^n] \log_{f(t)}(1 + t) = \frac{1}{n!} \sum_{j=0}^{n - 1} \binom{2n - 1}{n - 1 - j}
(-1)^j \bigl(\bar{f}'(0)\bigr)^{-n - j} S_2(n - 1 + j, j; f(t)).$$ -/
theorem coeff_deltaLog_eq_sum_deltaStirlingSecond
    (f : PowerSeries R) (hf : IsDeltaSeries f) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (deltaLog f hf) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        ∑ j ∈ Finset.range n,
          (((2 * n - 1).choose (n - 1 - j) : R) * (-1 : R) ^ j *
            ↑((isDeltaSeries_deltaInv f hf).2.unit ^ (-((n + j : ℕ) : ℤ))) *
            deltaStirlingSecond f hf (n - 1 + j) j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coeff_deltaLog_succ, deltaStirlingFirst_eq_sum_deltaStirlingSecond f hf (k := 1) hn]
  congr 1
  have hrange : m + 1 - 1 + 1 = m + 1 := by omega
  rw [hrange]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub1 : m + 1 + j - 1 = m + j := by omega
  rw [hsub1, Nat.choose_self, Nat.cast_one, one_mul]

/-- **Theorem 2.8** (generating series form): For any delta series $f(t)$,
$$\log_{f(t)}(1 + t) = \sum_{n=1}^{\infty} \left(\sum_{j=0}^{n - 1} \binom{2n - 1}{n - 1 - j}
(-1)^j \bigl(\bar{f}'(0)\bigr)^{-n - j} S_2(n - 1 + j, j; f(t))\right) \frac{t^n}{n!}.$$ -/
theorem deltaLog_eq_expGenSeries_deltaStirlingSecond (f : PowerSeries R) (hf : IsDeltaSeries f) :
    deltaLog f hf = PowerSeries.expGenSeries
        (fun n ↦
          ∑ j ∈ Finset.range n,
            (((2 * n - 1).choose (n - 1 - j) : R) * (-1 : R) ^ j *
              ↑((isDeltaSeries_deltaInv f hf).2.unit ^ (-((n + j : ℕ) : ℤ))) *
              deltaStirlingSecond f hf (n - 1 + j) j)) := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_deltaLog,
      PowerSeries.coeff_expGenSeries_zero]
  | succ n =>
    rw [PowerSeries.coeff_expGenSeries_succ,
      coeff_deltaLog_eq_sum_deltaStirlingSecond f hf (by omega)]

end SchlomilchAndLog

end Papers.arxiv_2602_00467
