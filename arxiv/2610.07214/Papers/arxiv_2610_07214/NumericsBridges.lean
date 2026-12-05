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

public import Papers.arxiv_2610_07214.NumericsTables
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial, Möbius, Fixed-Point, and Euler-Product Bridges for `arXiv:2610.07214`

Internal helper module for `Papers.arxiv_2610_07214.Numerics`, proving soundness bridges for
fast binomials, Möbius function, fixed-point multiplication/polynomial evaluation, and Dirichlet
eta/zeta Euler products (`arXiv:2610.07214`).
-/

namespace Papers.arxiv_2610_07214.NumericsCVZ

public section

/-! ### Combinatorial, Möbius, and Fixed-Point Error Bridges -/

private lemma chooseAux_eq (n : ℕ) :
    ∀ fuel j acc : ℕ, acc = Nat.choose n j → j + fuel ≤ n →
      chooseAux fuel (n - j) (j + 1) acc = Nat.choose n (j + fuel)
  | 0, _, acc, hacc, _ => by simp [chooseAux, hacc]
  | fuel + 1, j, acc, hacc, hle => by
    simp only [chooseAux, strictN_eq]
    have hmul : (acc * (n - j)) / (j + 1) = Nat.choose n (j + 1) := by
      rw [hacc, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos j)]
    rw [hmul, show n - j - 1 = n - (j + 1) by omega]
    convert chooseAux_eq n fuel (j + 1) (Nat.choose n (j + 1)) rfl (by omega) using 2
    omega

lemma chooseFast_eq (n k : ℕ) : chooseFast n k = Nat.choose n k := by
  change (if k > n then 0 else chooseAux (min k (n - k)) n 1 1) = Nat.choose n k
  split_ifs with hk
  · exact (Nat.choose_eq_zero_of_lt hk).symm
  · have hkn : k ≤ n := Nat.le_of_not_gt hk
    have h := chooseAux_eq n (min k (n - k)) 0 1 (by simp) (by omega)
    simp only [Nat.sub_zero, zero_add] at h; rw [h]
    rcases le_total k (n - k) with h1 | h2
    · rw [min_eq_left h1]
    · rw [min_eq_right h2, Nat.choose_symm hkn]

private lemma moebiusAux_eq :
    ∀ fuel d n : ℕ, ∀ acc : ℤ,
      2 ≤ d → 1 ≤ n → d ≤ 2 * n → 2 * n < fuel + d →
      (∀ p : ℕ, Nat.Prime p → p ∣ n → d ≤ p) →
      moebiusAux fuel d n acc = acc * ArithmeticFunction.moebius n
  | 0, _, _, _, _, _, hdle, hlt, _ => by omega
  | _ + 1, _, 0, _, _, hn, _, _, _ => by omega
  | _ + 1, _, 1, acc, _, _, _, _, _ => by simp [moebiusAux]
  | fuel + 1, d, n + 2, acc, hd2, _, hdle, hlt, hmin => by
    change (if d * d > n + 2 then -acc
      else if (n + 2) % d == 0 then
        if (n + 2) % (d * d) == 0 then 0 else moebiusAux fuel (d + 1) ((n + 2) / d) (-acc)
      else moebiusAux fuel (d + 1) (n + 2) acc) = acc * ArithmeticFunction.moebius (n + 2)
    split_ifs with hgt hdvd hsq
    · have hp : Nat.Prime (n + 2) := Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m hm2 hmsq mdvd ↦ by
        rw [Nat.le_sqrt] at hmsq
        have hdmf := hmin m.minFac (Nat.minFac_prime (by omega)) (dvd_trans (Nat.minFac_dvd m) mdvd)
        have := Nat.mul_le_mul (le_trans hdmf (Nat.minFac_le (by omega)))
          (le_trans hdmf (Nat.minFac_le (by omega))); omega⟩
      rw [ArithmeticFunction.moebius_apply_prime hp]; ring
    · have hnsq : ¬ Squarefree (n + 2) := fun hsf ↦ absurd
        (hsf d (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hsq))) (Nat.isUnit_iff.not.mpr (by omega))
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, mul_zero]
    · have hd_dvd : d ∣ n + 2 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdvd)
      have hdsq_ndvd : ¬ d * d ∣ n + 2 := fun h ↦
        absurd (Nat.mod_eq_zero_of_dvd h) (beq_iff_eq.not.mp hsq)
      have hminfac_p : Nat.Prime d.minFac := Nat.minFac_prime (by omega)
      have hd_prime : Nat.Prime d := by
        have h1 := hmin d.minFac hminfac_p (dvd_trans (Nat.minFac_dvd d) hd_dvd)
        have : d = d.minFac := le_antisymm h1 (Nat.minFac_le (by omega))
        rw [this]; exact hminfac_p
      set q := (n + 2) / d
      have hdq : d * q = n + 2 := Nat.mul_div_cancel' hd_dvd
      have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (by omega)
      have hq_ndvd : ¬ d ∣ q := by
        rintro ⟨k, hk⟩; rw [hk, ← mul_assoc] at hdq; exact hdsq_ndvd ⟨k, hdq.symm⟩
      have hd_le_q : d ≤ q :=
        Nat.le_of_mul_le_mul_left (by rw [hdq]; exact Nat.le_of_not_lt hgt) (by omega)
      have ih := moebiusAux_eq fuel (d + 1) q (-acc) (by omega) hq_pos (by omega)
        (by have := Nat.mul_le_mul_right q hd2; omega) fun p hp hpq ↦ by
          have hdp := hmin p hp (dvd_trans hpq ⟨d, by rw [mul_comm, hdq]⟩)
          rcases eq_or_lt_of_le hdp with rfl | hltp
          · exact absurd hpq hq_ndvd
          · exact hltp
      rw [ih, ← hdq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (hd_prime.coprime_iff_not_dvd.mpr hq_ndvd), ArithmeticFunction.moebius_apply_prime hd_prime]
      ring
    · have hd_ndvd : ¬ d ∣ n + 2 := fun h ↦
        absurd (Nat.mod_eq_zero_of_dvd h) (beq_iff_eq.not.mp hdvd)
      have hdn : d ≤ n + 2 := le_trans (Nat.le_mul_self d) (Nat.le_of_not_lt hgt)
      exact moebiusAux_eq fuel (d + 1) (n + 2) acc (by omega) (by omega) (by omega) (by omega)
        fun p hp hpn ↦ by
          have hdp := hmin p hp hpn
          rcases eq_or_lt_of_le hdp with rfl | hltp
          · exact absurd hpn hd_ndvd
          · exact hltp

lemma moebiusNat_eq (n : ℕ) : moebiusNat n = ArithmeticFunction.moebius n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ArithmeticFunction.map_zero]; rfl
  · have h := moebiusAux_eq (2 * n + 1) 2 n 1 le_rfl
      (Nat.pos_of_ne_zero hn) (by omega) (by omega) (fun p hp _ ↦ hp.two_le)
    rw [one_mul] at h
    exact h

lemma abs_div_sub_intCast_ediv_le (a b : ℤ) (hb : 0 < b) :
    |(a : ℝ) / b - ((a / b : ℤ) : ℝ)| ≤ 1 := by
  have hb_real : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hdiv : (b : ℝ) * ((a / b : ℤ) : ℝ) + ((a % b : ℤ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.mul_ediv_add_emod a b
  have h0 : (0 : ℝ) ≤ ((a % b : ℤ) : ℝ) := Int.cast_nonneg (Int.emod_nonneg a hb.ne')
  have h1 : ((a % b : ℤ) : ℝ) < (b : ℝ) := Int.cast_lt.mpr (Int.emod_lt_of_pos a hb)
  rw [show (a : ℝ) / b - ((a / b : ℤ) : ℝ) = ((a % b : ℤ) : ℝ) / b by field_simp; linarith,
    abs_of_nonneg (div_nonneg h0 hb_real.le)]
  exact (div_le_one hb_real).mpr h1.le

lemma abs_fpMul_sub_le {D : ℤ} (hD : 0 < D) {x y : ℝ} {X Y : ℤ}
    {ε₁ ε₂ Bx By : ℝ} (hx : |x - (X : ℝ) / D| ≤ ε₁) (hy : |y - (Y : ℝ) / D| ≤ ε₂)
    (hBx : |(X : ℝ) / D| ≤ Bx) (hBy : |y| ≤ By) :
    |x * y - ((fpMul D X Y : ℤ) : ℝ) / D| ≤ ε₁ * By + Bx * ε₂ + 1 / D := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have h1 : |x * y - ((X : ℝ) / D) * y| ≤ ε₁ * By := by
    rw [← sub_mul, abs_mul]; exact mul_le_mul hx hBy (abs_nonneg _) (le_trans (abs_nonneg _) hx)
  have h2 : |((X : ℝ) / D) * y - ((X : ℝ) / D) * ((Y : ℝ) / D)| ≤ Bx * ε₂ := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hBx hy (abs_nonneg _) (le_trans (abs_nonneg _) hBx)
  have h3 : |((X : ℝ) / D) * ((Y : ℝ) / D) - ((fpMul D X Y : ℤ) : ℝ) / D| ≤ 1 / D := by
    rw [show ((X : ℝ) / D) * ((Y : ℝ) / D) - ((fpMul D X Y : ℤ) : ℝ) / D =
        (((X * Y : ℤ) : ℝ) / D - (((X * Y) / D : ℤ) : ℝ)) / D by
        simp only [fpMul, Int.cast_mul]; ring,
      abs_div, abs_of_pos hD_pos]
    exact div_le_div_of_nonneg_right (abs_div_sub_intCast_ediv_le (X * Y) D hD) hD_pos.le
  calc |x * y - ((fpMul D X Y : ℤ) : ℝ) / D|
      = |(x * y - ((X : ℝ) / D) * y) + (((X : ℝ) / D) * y - ((X : ℝ) / D) * ((Y : ℝ) / D)) +
          (((X : ℝ) / D) * ((Y : ℝ) / D) - ((fpMul D X Y : ℤ) : ℝ) / D)| := by ring_nf
    _ ≤ |x * y - ((X : ℝ) / D) * y| + |((X : ℝ) / D) * y - ((X : ℝ) / D) * ((Y : ℝ) / D)| +
          |((X : ℝ) / D) * ((Y : ℝ) / D) - ((fpMul D X Y : ℤ) : ℝ) / D| :=
        le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ε₁ * By + Bx * ε₂ + 1 / D := add_le_add (add_le_add h1 h2) h3

private lemma fpPolyAux_bound {D : ℤ} (hD : 4 ≤ D) {c : ℕ → ℤ} {C : ℕ → ℝ}
    (hc : ∀ k : ℕ, |(c k : ℝ) / D - C k| ≤ 1 / D) (hC : ∀ k : ℕ, |C k| ≤ 1)
    {x : ℝ} {u : ℤ} {ε : ℝ} (hε : 0 ≤ ε) (hu : |x - (u : ℝ) / D| ≤ ε)
    (hx : |x| ≤ 1 / 2) (hu_bd : |(u : ℝ) / D| ≤ 1 / 2) :
    ∀ fuel m : ℕ, ∀ p acc : ℤ,
      |(p : ℝ) / D - x ^ m| ≤ 2 * (ε + 1 / D) → |(p : ℝ) / D| ≤ 1 →
      |(fpPolyAux D c u fuel m p acc : ℝ) / D -
        ((acc : ℝ) / D + ∑ k ∈ Finset.Ico m (m + fuel), C k * x ^ k)| ≤
        fuel * (2 * ε + 4 / D)
  | 0, _, _, _, _, _ => by simp [fpPolyAux]
  | fuel + 1, m, p, acc, hp_err, hp_bd => by
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hD
    have hD4 : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    simp only [fpPolyAux, strictZ_eq]
    set p1 := fpMul D p u; set acc1 := acc + fpMul D (c m) p
    have hp_err' : |x ^ m - (p : ℝ) / D| ≤ 2 * (ε + 1 / D) := by rwa [abs_sub_comm]
    have hp1_bd : |(p1 : ℝ) / D| ≤ 1 := by
      have h0 := abs_fpMul_sub_le (by omega : 0 < D)
        (by simp : |(p : ℝ) / D - (p : ℝ) / D| ≤ 0)
        (by simp : |(u : ℝ) / D - (u : ℝ) / D| ≤ 0) hp_bd hu_bd
      have hpu : |((p : ℝ) / D) * ((u : ℝ) / D)| ≤ 1 / 2 := by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hp_bd).trans hu_bd
      have htri := abs_sub_abs_le_abs_sub ((p1 : ℝ) / D) (((p : ℝ) / D) * ((u : ℝ) / D))
      rw [abs_sub_comm ((p1 : ℝ) / D)] at htri
      have hinv4 : (1 : ℝ) / D ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hD4
      linarith
    have hp1_err : |(p1 : ℝ) / D - x ^ (m + 1)| ≤ 2 * (ε + 1 / D) := by
      rw [abs_sub_comm, pow_succ]
      have h := abs_fpMul_sub_le (by omega : 0 < D) hp_err' hu hp_bd hx
      linarith
    have hstep : |((acc1 : ℝ) / D + ∑ k ∈ Finset.Ico (m + 1) (m + 1 + fuel), C k * x ^ k) -
        ((acc : ℝ) / D + ∑ k ∈ Finset.Ico m (m + 1 + fuel), C k * x ^ k)| ≤ 2 * ε + 4 / D := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m < m + 1 + fuel),
        show ((acc1 : ℝ) / D + ∑ k ∈ Finset.Ico (m + 1) (m + 1 + fuel), C k * x ^ k) -
          ((acc : ℝ) / D + (C m * x ^ m + ∑ k ∈ Finset.Ico (m + 1) (m + 1 + fuel), C k * x ^ k)) =
          ((fpMul D (c m) p : ℝ) / D - C m * x ^ m) by simp only [acc1, Int.cast_add]; ring]
      have h1 : |(fpMul D (c m) p : ℝ) / D - ((c m : ℝ) / D) * ((p : ℝ) / D)| ≤ 1 / D := by
        rw [abs_sub_comm]
        simpa using abs_fpMul_sub_le (by omega : 0 < D)
          (by simp : |(c m : ℝ) / D - (c m : ℝ) / D| ≤ 0)
          (by simp : |(p : ℝ) / D - (p : ℝ) / D| ≤ 0) (le_refl _) hp_bd
      have h2 : |((c m : ℝ) / D - C m) * ((p : ℝ) / D)| ≤ 1 / D := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) hp_bd).trans (hc m)
      have h3 : |C m * ((p : ℝ) / D - x ^ m)| ≤ 2 * (ε + 1 / D) := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hC m)).trans hp_err
      calc |(fpMul D (c m) p : ℝ) / D - C m * x ^ m|
          = |((fpMul D (c m) p : ℝ) / D - ((c m : ℝ) / D) * ((p : ℝ) / D)) +
              (((c m : ℝ) / D - C m) * ((p : ℝ) / D) + C m * ((p : ℝ) / D - x ^ m))| := by
              congr 1; ring
        _ ≤ |(fpMul D (c m) p : ℝ) / D - ((c m : ℝ) / D) * ((p : ℝ) / D)| +
              (|((c m : ℝ) / D - C m) * ((p : ℝ) / D)| + |C m * ((p : ℝ) / D - x ^ m)|) :=
            le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ 1 / D + (1 / D + 2 * (ε + 1 / D)) := add_le_add h1 (add_le_add h2 h3)
        _ = 2 * ε + 4 / D := by ring
    have ih := fpPolyAux_bound hD hc hC hε hu hx hu_bd fuel (m + 1) p1 acc1 hp1_err hp1_bd
    rw [show m + (fuel + 1) = m + 1 + fuel by omega]
    calc |(fpPolyAux D c u fuel (m + 1) p1 acc1 : ℝ) / D -
            ((acc : ℝ) / D + ∑ k ∈ Finset.Ico m (m + 1 + fuel), C k * x ^ k)|
        = |((fpPolyAux D c u fuel (m + 1) p1 acc1 : ℝ) / D -
              ((acc1 : ℝ) / D + ∑ k ∈ Finset.Ico (m + 1) (m + 1 + fuel), C k * x ^ k)) +
            (((acc1 : ℝ) / D + ∑ k ∈ Finset.Ico (m + 1) (m + 1 + fuel), C k * x ^ k) -
              ((acc : ℝ) / D + ∑ k ∈ Finset.Ico m (m + 1 + fuel), C k * x ^ k))| := by
            rw [sub_add_sub_cancel]
      _ ≤ |(fpPolyAux D c u fuel (m + 1) p1 acc1 : ℝ) / D -
              ((acc1 : ℝ) / D + ∑ k ∈ Finset.Ico (m + 1) (m + 1 + fuel), C k * x ^ k)| +
            |((acc1 : ℝ) / D + ∑ k ∈ Finset.Ico (m + 1) (m + 1 + fuel), C k * x ^ k) -
              ((acc : ℝ) / D + ∑ k ∈ Finset.Ico m (m + 1 + fuel), C k * x ^ k)| := abs_add_le _ _
      _ ≤ (fuel : ℝ) * (2 * ε + 4 / D) + (2 * ε + 4 / D) := add_le_add ih hstep
      _ = ((fuel + 1 : ℕ) : ℝ) * (2 * ε + 4 / D) := by push_cast; ring

lemma abs_fpPoly_sub_le {D : ℤ} (hD : 4 ≤ D) {c : ℕ → ℤ} {C : ℕ → ℝ}
    (hc : ∀ k : ℕ, |(c k : ℝ) / D - C k| ≤ 1 / D) (hC : ∀ k : ℕ, |C k| ≤ 1)
    {x : ℝ} {u : ℤ} {ε : ℝ} (hε : 0 ≤ ε) (hu : |x - (u : ℝ) / D| ≤ ε)
    (hx : |x| ≤ 1 / 2) (hu_bd : |(u : ℝ) / D| ≤ 1 / 2) (M : ℕ) :
    |(fpPoly D c u M : ℝ) / D - ∑ k ∈ Finset.range M, C k * x ^ k| ≤ M * (2 * ε + 4 / D) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega) hD
  have hp0_err : |(D : ℝ) / D - x ^ 0| ≤ 2 * (ε + 1 / D) := by
    rw [div_self hD_pos.ne', pow_zero, sub_self, abs_zero]
    positivity
  have hp0_bd : |(D : ℝ) / D| ≤ 1 := by
    rw [div_self hD_pos.ne', abs_one]
  simpa [fpPoly, Nat.Ico_zero_eq_range] using
    fpPolyAux_bound hD hc hC hε hu hx hu_bd M 0 D 0 hp0_err hp0_bd

lemma prodSubDiv_step {D : ℤ} (hD : 0 < D) {accReal : ℝ} {accInt : ℤ}
    {g : ℤ} (hg : 0 < g) {num : ℤ} (hnum0 : 0 ≤ num) (hnumg : num ≤ g)
    {ε : ℝ} (hacc0 : 0 ≤ accInt) (herr : |accReal - (accInt : ℝ) / D| ≤ ε) :
    let accInt' := accInt - (accInt * num) / g
    0 ≤ accInt' ∧ accInt' ≤ accInt ∧
      |accReal * (1 - (num : ℝ) / g) - (accInt' : ℝ) / D| ≤ ε + 1 / D := by
  intro accInt'
  have hD_pos : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hg_pos : (0 : ℝ) < (g : ℝ) := Int.cast_pos.mpr hg
  have hdiv_nonneg : 0 ≤ (accInt * num) / g := Int.ediv_nonneg (mul_nonneg hacc0 hnum0) hg.le
  have hdiv_le : (accInt * num) / g ≤ accInt :=
    Int.ediv_le_of_le_mul hg (mul_le_mul_of_nonneg_left hnumg hacc0)
  refine ⟨by omega, by omega, ?_⟩
  have hfactor : |1 - (num : ℝ) / g| ≤ 1 := by
    have h0 : (0 : ℝ) ≤ (num : ℝ) / g := div_nonneg (Int.cast_nonneg hnum0) hg_pos.le
    have h1 : (num : ℝ) / g ≤ 1 := (div_le_one hg_pos).mpr (Int.cast_le.mpr hnumg)
    rw [abs_of_nonneg (by linarith)]; linarith
  have h1 : |accReal * (1 - (num : ℝ) / g) - ((accInt : ℝ) / D) * (1 - (num : ℝ) / g)| ≤ ε := by
    rw [← sub_mul, abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hfactor).trans herr
  have h2 : |((accInt : ℝ) / D) * (1 - (num : ℝ) / g) - (accInt' : ℝ) / D| ≤ 1 / D := by
    rw [show ((accInt : ℝ) / D) * (1 - (num : ℝ) / g) - (accInt' : ℝ) / D =
        ((((accInt * num) / g : ℤ) : ℝ) - ((accInt * num : ℤ) : ℝ) / g) / D by
        simp only [accInt', Int.cast_sub, Int.cast_mul]; field_simp; ring,
      abs_div, abs_of_pos hD_pos, abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_div_sub_intCast_ediv_le (accInt * num) g hg) hD_pos.le
  calc |accReal * (1 - (num : ℝ) / g) - (accInt' : ℝ) / D|
      = |(accReal * (1 - (num : ℝ) / g) - ((accInt : ℝ) / D) * (1 - (num : ℝ) / g)) +
          (((accInt : ℝ) / D) * (1 - (num : ℝ) / g) - (accInt' : ℝ) / D)| := by ring_nf
    _ ≤ |accReal * (1 - (num : ℝ) / g) - ((accInt : ℝ) / D) * (1 - (num : ℝ) / g)| +
          |((accInt : ℝ) / D) * (1 - (num : ℝ) / g) - (accInt' : ℝ) / D| := abs_add_le _ _
    _ ≤ ε + 1 / D := add_le_add h1 h2

/-! ### Polynomial Helpers, Zeta Series, and Euler Product Splitting -/

open Polynomial in
lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

lemma continuous_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

open Polynomial in
lemma natDegree_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (B : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ B) : (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- Dirichlet eta series `\sum_{n=0}^{\infty} (-1)^n / (n + 1)^s` for `s ≥ 2`. -/
@[expose] noncomputable def etaReal (s : ℕ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ s)

lemma etaReal_def (s : ℕ) :
    etaReal s = ∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ s) := rfl

/-- Riemann zeta series `\sum_{n=0}^{\infty} (n + 1)^{-s}` for `s ≥ 2`. -/
@[expose] noncomputable def zetaReal (s : ℕ) : ℝ :=
  ∑' n : ℕ, ((n + 1 : ℝ) ^ s)⁻¹

lemma zetaReal_def (s : ℕ) :
    zetaReal s = ∑' n : ℕ, ((n + 1 : ℝ) ^ s)⁻¹ := rfl

lemma summable_zetaReal {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ s)⁻¹) := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (s : ℝ))⁻¹) := Real.summable_nat_rpow_inv.mpr hs1
  have h' : Summable (fun n : ℕ ↦ ((n : ℝ) ^ s)⁻¹) := by simpa [Real.rpow_natCast] using h
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h'

lemma summable_etaReal {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ s)) := by
  refine .of_norm ?_
  convert summable_zetaReal hs using 1
  ext n; have hpos : (0 : ℝ) < (n + 1 : ℝ) ^ s := by positivity
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg hpos.le, one_div]

lemma one_le_zetaReal {s : ℕ} (hs : 2 ≤ s) : 1 ≤ zetaReal s := by
  simpa [zetaReal] using (summable_zetaReal hs).le_tsum 0 (fun _ _ ↦ by positivity)

lemma zetaReal_two : zetaReal 2 = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two.tsum_eq
  rw [hasSum_zeta_two.summable.tsum_eq_zero_add] at h
  simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    div_zero, zero_add, Nat.cast_add, Nat.cast_one, one_div] at h
  exact h

lemma one_sub_two_inv_mul_zetaReal {s : ℕ} (hs : 2 ≤ s) :
    (1 - ((2 : ℝ) ^ (s - 1))⁻¹) * zetaReal s = etaReal s := by
  let fz : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) ^ s)⁻¹
  let fe : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / ((n + 1 : ℝ) ^ s)
  have hsz : Summable fz := summable_zetaReal hs
  have hse : Summable fe := summable_etaReal hs
  have hinjE : Function.Injective (fun k : ℕ ↦ 2 * k) := mul_right_injective₀ two_ne_zero
  have hinjO : Function.Injective (fun k : ℕ ↦ 2 * k + 1) :=
    (add_left_injective 1).comp hinjE
  have he2 : Summable (fun k : ℕ ↦ fz (2 * k)) := hsz.comp_injective hinjE
  have ho2 : Summable (fun k : ℕ ↦ fz (2 * k + 1)) := hsz.comp_injective hinjO
  have he1 : Summable (fun k : ℕ ↦ fe (2 * k)) := hse.comp_injective hinjE
  have ho1 : Summable (fun k : ℕ ↦ fe (2 * k + 1)) := hse.comp_injective hinjO
  have hodd_eq : (fun k : ℕ ↦ fz (2 * k + 1)) = fun k : ℕ ↦ ((2 : ℝ) ^ s)⁻¹ * fz k := by
    ext k
    dsimp [fz]
    rw [show ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) by push_cast; ring, mul_pow, mul_inv]
  have hodd_sum : ∑' k : ℕ, fz (2 * k + 1) = ((2 : ℝ) ^ s)⁻¹ * zetaReal s := by
    rw [hodd_eq, tsum_mul_left, zetaReal]
  have hzeta_split : (∑' k : ℕ, fz (2 * k)) + ((2 : ℝ) ^ s)⁻¹ * zetaReal s = zetaReal s := by
    rw [← hodd_sum]
    exact tsum_even_add_odd he2 ho2
  have he1_eq : (fun k : ℕ ↦ fe (2 * k)) = fun k : ℕ ↦ fz (2 * k) := by
    ext k
    dsimp [fe, fz]
    rw [pow_mul, neg_one_sq, one_pow, one_div]
  have ho1_eq : (fun k : ℕ ↦ fe (2 * k + 1)) = fun k : ℕ ↦ -(fz (2 * k + 1)) := by
    ext k
    dsimp [fe, fz]
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_div, one_div]
  have heta_split : etaReal s = (∑' k : ℕ, fz (2 * k)) - ((2 : ℝ) ^ s)⁻¹ * zetaReal s := by
    have h := (tsum_even_add_odd he1 ho1).symm
    rw [he1_eq, ho1_eq, tsum_neg, hodd_sum] at h
    exact h.trans (sub_eq_add_neg _ _).symm
  have hpow : 2 * ((2 : ℝ) ^ s)⁻¹ = ((2 : ℝ) ^ (s - 1))⁻¹ := by
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    rw [Nat.add_sub_cancel, pow_succ']; field_simp
  rw [heta_split, ← hpow]
  have heq : (1 - 2 * ((2 : ℝ) ^ s)⁻¹) * zetaReal s =
      zetaReal s - 2 * (((2 : ℝ) ^ s)⁻¹ * zetaReal s) := by ring
  rw [heq]; linarith

private noncomputable def invPowHom (s : ℕ) (hs : s ≠ 0) : ℕ →*₀ ℝ where
  toFun n := (n : ℝ)⁻¹ ^ s
  map_zero' := by simp [hs]
  map_one' := by simp
  map_mul' m n := by simp [mul_pow]; ring

lemma hasProd_one_sub_inv_pow {s : ℕ} (hs : 2 ≤ s) :
    HasProd (fun p : Nat.Primes ↦ 1 - (p : ℝ)⁻¹ ^ s) (zetaReal s)⁻¹ := by
  have hs0 : s ≠ 0 := by omega
  have hsum_shift : Summable (fun n : ℕ ↦ ‖invPowHom s hs0 (n + 1)‖) := by
    have heq : (fun n : ℕ ↦ ‖invPowHom s hs0 (n + 1)‖) = fun n : ℕ ↦ ((n + 1 : ℝ) ^ s)⁻¹ := by
      ext n
      have hpos : (0 : ℝ) ≤ ((n + 1 : ℝ) ^ s)⁻¹ := by positivity
      simp only [invPowHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, Nat.cast_add, Nat.cast_one,
        inv_pow, Real.norm_of_nonneg hpos]
    rw [heq]
    exact summable_zetaReal hs
  have hsum : Summable (fun n : ℕ ↦ ‖invPowHom s hs0 n‖) :=
    (summable_nat_add_iff 1).mp hsum_shift
  have hep :=
    EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := invPowHom s hs0) hsum
  have htsum : ∑' n : ℕ, invPowHom s hs0 n = zetaReal s := by
    rw [hsum.of_norm.tsum_eq_zero_add]
    simp [invPowHom, hs0, zetaReal]
  rw [htsum] at hep
  simpa [invPowHom] using hep.inv₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_zetaReal hs)))

private lemma finset_primes_ge_split_exists {f : ℕ → ℝ} (minP Q : ℕ)
    (ps : List ℕ) (hnodup : ps.Nodup) (hiff : ∀ p : ℕ, p ∈ ps ↔ Nat.Prime p ∧ p < Q) :
    ∃ s : Finset {q : Nat.Primes // minP ≤ (q : ℕ)},
      (∀ q, q ∈ s ↔ (q : ℕ) < Q) ∧ (∏ q ∈ s, f (q : ℕ)) = ((ps.filter (minP ≤ ·)).map f).prod := by
  let psF := ps.filter (minP ≤ ·)
  have hpsF_mem : ∀ p : ℕ, p ∈ psF ↔ Nat.Prime p ∧ minP ≤ p ∧ p < Q := fun p ↦ by
    simp only [psF, List.mem_filter, decide_eq_true_eq, hiff]; tauto
  let psSub : List {q : Nat.Primes // minP ≤ (q : ℕ)} :=
    psF.attach.map fun ⟨p, hp⟩ ↦ ⟨⟨p, (hpsF_mem p |>.mp hp).1⟩, (hpsF_mem p |>.mp hp).2.1⟩
  have hpsSub_nodup : psSub.Nodup := List.Nodup.map
    (fun a b hab ↦ Subtype.ext
      (congrArg (fun x : {q : Nat.Primes // minP ≤ (q : ℕ)} ↦ (x.1 : ℕ)) hab))
    (hnodup.filter _).attach
  refine ⟨psSub.toFinset, fun q ↦ ?_, ?_⟩
  · simp only [List.mem_toFinset, psSub, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ ↦ by subst h; exact (hpsF_mem a |>.mp ha).2.2,
      fun hlt ↦ ⟨q, (hpsF_mem q).mpr ⟨q.1.2, q.2, hlt⟩, Subtype.ext (Subtype.ext rfl)⟩⟩
  · rw [List.prod_toFinset _ hpsSub_nodup]
    congr 1
    have h1 : psSub.map (fun q : {q : Nat.Primes // minP ≤ (q : ℕ)} ↦ f (q : ℕ)) =
        psF.attach.map (fun x : {p // p ∈ psF} ↦ f x.1) := by
      dsimp only [psSub]
      rw [List.map_map]
      exact List.map_congr_left fun x _ ↦ by rcases x with ⟨p, hp⟩; rfl
    have h2 : psF.attach.map (fun x : {p // p ∈ psF} ↦ f x.1) = psF.map f := by
      simp
    rw [h1, h2]

private lemma tprod_primes_ge_split_aux {f : ℕ → ℝ} (minP Q : ℕ) (hPQ : minP ≤ Q)
    (hpos : ∀ q : {q : Nat.Primes // minP ≤ (q : ℕ)}, 0 < f (q : ℕ))
    (hlog : Summable (fun q : {q : Nat.Primes // minP ≤ (q : ℕ)} ↦ Real.log (f (q : ℕ))))
    (s : Finset {q : Nat.Primes // minP ≤ (q : ℕ)})
    (hs_mem : ∀ q, q ∈ s ↔ (q : ℕ) < Q) :
    (∏' q : {q : Nat.Primes // minP ≤ (q : ℕ)}, f (q : ℕ)) =
      (∏ q ∈ s, f (q : ℕ)) * ∏' q : {q : Nat.Primes // Q ≤ (q : ℕ)}, f (q : ℕ) := by
  let e : {x : {q : Nat.Primes // minP ≤ (q : ℕ)} // x ∉ s} ≃
      {q : Nat.Primes // Q ≤ (q : ℕ)} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, not_lt.mp ((hs_mem x).not.mp hx)⟩
      invFun := fun q ↦ ⟨⟨q.1, le_trans hPQ q.2⟩,
        (hs_mem ⟨q.1, le_trans hPQ q.2⟩).not.mpr (not_lt.mpr q.2)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have htsum_eq :
      (∑' x : {x : {q : Nat.Primes // minP ≤ (q : ℕ)} // x ∉ s}, Real.log (f (x : ℕ))) =
        ∑' q : {q : Nat.Primes // Q ≤ (q : ℕ)}, Real.log (f (q : ℕ)) := by
    have hfun : (fun x : {x : {q : Nat.Primes // minP ≤ (q : ℕ)} // x ∉ s} ↦
        Real.log (f (x : ℕ))) =
        (fun q : {q : Nat.Primes // Q ≤ (q : ℕ)} ↦ Real.log (f (q : ℕ))) ∘ e := by
      ext x; rfl
    rw [hfun]
    exact e.tsum_eq (fun q : {q : Nat.Primes // Q ≤ (q : ℕ)} ↦ Real.log (f (q : ℕ)))
  have hlogQ : Summable (fun q : {q : Nat.Primes // Q ≤ (q : ℕ)} ↦ Real.log (f (q : ℕ))) := by
    have hfun : (fun q : {q : Nat.Primes // Q ≤ (q : ℕ)} ↦ Real.log (f (q : ℕ))) =
        ((fun q : {q : Nat.Primes // minP ≤ (q : ℕ)} ↦ Real.log (f (q : ℕ))) ∘ Subtype.val) ∘
          e.symm := by
      ext q; rfl
    rw [hfun]
    exact (hlog.subtype (· ∉ s)).comp_injective e.symm.injective
  have hprod1 : Real.exp (∑' q : {q : Nat.Primes // minP ≤ (q : ℕ)}, Real.log (f (q : ℕ))) =
      ∏' q : {q : Nat.Primes // minP ≤ (q : ℕ)}, f (q : ℕ) :=
    Real.rexp_tsum_eq_tprod (f := fun q : {q : Nat.Primes // minP ≤ (q : ℕ)} ↦ f (q : ℕ))
      hpos hlog
  have hposQ : ∀ q : {q : Nat.Primes // Q ≤ (q : ℕ)}, 0 < f (q : ℕ) :=
    fun q ↦ hpos ⟨q.1, le_trans hPQ q.2⟩
  have hprodQ : Real.exp (∑' q : {q : Nat.Primes // Q ≤ (q : ℕ)}, Real.log (f (q : ℕ))) =
      ∏' q : {q : Nat.Primes // Q ≤ (q : ℕ)}, f (q : ℕ) :=
    Real.rexp_tsum_eq_tprod (f := fun q : {q : Nat.Primes // Q ≤ (q : ℕ)} ↦ f (q : ℕ))
      hposQ hlogQ
  calc (∏' q : {q : Nat.Primes // minP ≤ (q : ℕ)}, f (q : ℕ))
      = Real.exp (∑' q : {q : Nat.Primes // minP ≤ (q : ℕ)}, Real.log (f (q : ℕ))) :=
          hprod1.symm
    _ = Real.exp ((∑ q ∈ s, Real.log (f (q : ℕ))) +
          ∑' x : {x : {q : Nat.Primes // minP ≤ (q : ℕ)} // x ∉ s}, Real.log (f (x : ℕ))) := by
          rw [hlog.sum_add_tsum_subtype_compl s]
    _ = Real.exp (∑ q ∈ s, Real.log (f (q : ℕ))) *
          Real.exp (∑' q : {q : Nat.Primes // Q ≤ (q : ℕ)}, Real.log (f (q : ℕ))) := by
          rw [Real.exp_add, htsum_eq]
    _ = (∏ q ∈ s, Real.exp (Real.log (f (q : ℕ)))) *
          ∏' q : {q : Nat.Primes // Q ≤ (q : ℕ)}, f (q : ℕ) := by
          rw [Real.exp_sum, hprodQ]
    _ = (∏ q ∈ s, f (q : ℕ)) * ∏' q : {q : Nat.Primes // Q ≤ (q : ℕ)}, f (q : ℕ) := by
          congr 1; exact Finset.prod_congr rfl fun q _ ↦ Real.exp_log (hpos q)

lemma tprod_primes_ge_eq_list_prod_mul_tprod {f : ℕ → ℝ} (minP Q : ℕ) (hPQ : minP ≤ Q)
    (hpos : ∀ q : {q : Nat.Primes // minP ≤ (q : ℕ)}, 0 < f (q : ℕ))
    (hlog : Summable (fun q : {q : Nat.Primes // minP ≤ (q : ℕ)} ↦ Real.log (f (q : ℕ))))
    (ps : List ℕ) (hnodup : ps.Nodup)
    (hiff : ∀ p : ℕ, p ∈ ps ↔ Nat.Prime p ∧ p < Q) :
    (∏' q : {q : Nat.Primes // minP ≤ (q : ℕ)}, f (q : ℕ)) =
      ((ps.filter (minP ≤ ·)).map f).prod *
        ∏' q : {q : Nat.Primes // Q ≤ (q : ℕ)}, f (q : ℕ) := by
  obtain ⟨s, hs_mem, hprod_eq⟩ := finset_primes_ge_split_exists (f := f) minP Q ps hnodup hiff
  rw [tprod_primes_ge_split_aux minP Q hPQ hpos hlog s hs_mem, hprod_eq]

end

end Papers.arxiv_2610_07214.NumericsCVZ
