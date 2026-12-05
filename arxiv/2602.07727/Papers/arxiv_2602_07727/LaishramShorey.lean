module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Bachman, "On Heights and Diameters
   of Ternary Cyclotomic and Inclusion-Exclusion Polynomials", arXiv:2602.07727,
   https://arxiv.org/abs/2602.07727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial

/-!
# Laishram–Shorey Special Case (Lemma 1)

This module proves Lemma 1 from Section 3.4 of Gennady Bachman's *On Heights and Diameters of
Ternary Cyclotomic and Inclusion-Exclusion Polynomials* (`arXiv:2602.07727`): for every
$n \ge 4$, the product $F(n) = \prod_{i=1}^n (1 + in)$ has a prime divisor $p > 2n + 1$.

## Main declarations

- `laishramShoreyF`, `laishramShoreyF_def`: the product $F(n) = \prod_{i=1}^n (1 + in)$.
- `laishramShorey_exists_prime_gt`: Lemma 1: existence of a prime $p > 2n + 1$
  dividing $F(n)$ for all $n \ge 4$.
- `laishramShorey_exists_witness`: witness form giving $i \in [1, n]$ and a prime $p > 2n + 1$
  with $p \mid 1 + in$ for all $n \ge 4$.

## Source correspondence

- `main.tex` (`arXiv:2602.07727`):
  - Section 3.4 (`main.tex:327-330`), Lemma 1: `laishramShoreyF`,
    `laishramShoreyF_def`, `laishramShorey_exists_prime_gt`, `laishramShorey_exists_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_07727

/-- The Laishram–Shorey product $F(n) = \prod_{i = 1}^n (1 + i n)$. -/
def laishramShoreyF (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, (1 + i * n)

/-- Unfolding identity for `laishramShoreyF`. -/
theorem laishramShoreyF_def (n : ℕ) :
    laishramShoreyF n = ∏ i ∈ Finset.Icc 1 n, (1 + i * n) := by
  rfl

private lemma laishramShoreyF_ne_zero (n : ℕ) : laishramShoreyF n ≠ 0 := by
  rw [laishramShoreyF_def, Finset.prod_ne_zero_iff]
  intro i _
  omega

private lemma factorial_mul_pow_lt_prod_Icc {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → k.factorial * n ^ k < ∏ i ∈ Finset.Icc 1 k, (1 + i * n)
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := factorial_mul_pow_lt_prod_Icc hn (k + 1) (by omega)
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 2)]
    have h_eq : (k + 2).factorial * n ^ (k + 2) =
        ((k + 1).factorial * n ^ (k + 1)) * ((k + 2) * n) := by
      rw [Nat.factorial_succ, pow_succ]
      ring
    rw [h_eq]
    have hpos_prod : 0 < ∏ i ∈ Finset.Icc 1 (k + 1), (1 + i * n) :=
      Finset.prod_pos fun _ _ ↦ by positivity
    have hpos_kn : 0 < (k + 2) * n := by positivity
    calc
      ((k + 1).factorial * n ^ (k + 1)) * ((k + 2) * n)
          < (∏ i ∈ Finset.Icc 1 (k + 1), (1 + i * n)) * ((k + 2) * n) :=
        Nat.mul_lt_mul_of_pos_right ih hpos_kn
      _ < (∏ i ∈ Finset.Icc 1 (k + 1), (1 + i * n)) * (1 + (k + 2) * n) :=
        Nat.mul_lt_mul_of_pos_left (by omega : (k + 2) * n < 1 + (k + 2) * n) hpos_prod

private lemma factorial_mul_pow_lt_laishramShoreyF {n : ℕ} (hn : 1 ≤ n) :
    n.factorial * n ^ n < laishramShoreyF n := by
  rw [laishramShoreyF_def]
  exact factorial_mul_pow_lt_prod_Icc hn n hn

private def smallPrimeCheck (p : ℕ) : Bool :=
  Nat.ble 2 p &&
    (p == 2 || p % 2 != 0) && (p == 3 || p % 3 != 0) &&
    (p == 5 || p % 5 != 0) && (p == 7 || p % 7 != 0) &&
    (p == 11 || p % 11 != 0) && (p == 13 || p % 13 != 0) &&
    (p == 17 || p % 17 != 0) && (p == 19 || p % 19 != 0)

private lemma prime_of_smallPrimeCheck {p : ℕ} (hp : p < 529)
    (hok : smallPrimeCheck p = true) : p.Prime := by
  simp only [smallPrimeCheck, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hp2, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩
  by_contra hnp
  have hmin_p : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hmin_lt : p.minFac < 23 := by nlinarith
  have hdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmem : p.minFac ∈ [2, 3, 5, 7, 11, 13, 17, 19] :=
    (by decide : ∀ q < 23, q.Prime → q ∈ [2, 3, 5, 7, 11, 13, 17, 19]) p.minFac hmin_lt hmin_p
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h <;> rw [h] at hdvd hmin_p <;>
    [rcases h2 with rfl | hnd; rcases h3 with rfl | hnd; rcases h5 with rfl | hnd;
     rcases h7 with rfl | hnd; rcases h11 with rfl | hnd; rcases h13 with rfl | hnd;
     rcases h17 with rfl | hnd; rcases h19 with rfl | hnd] <;>
    first | exact hnp hmin_p | exact hnd (Nat.mod_eq_zero_of_dvd hdvd)

private def witnessPairs0 : List (ℕ × ℕ) :=
  [(3, 13), (5, 13), (3, 19), (4, 29), (7, 19), (5, 23), (3, 31), (10, 37), (12, 29), (4, 53),
   (11, 31), (7, 53), (8, 43), (13, 37), (13, 47), (9, 43), (15, 43), (5, 53), (12, 53), (23, 53),
   (11, 53), (8, 67), (7, 61), (24, 59), (13, 73), (21, 61), (29, 67), (16, 71), (23, 67),
   (5, 83), (15, 73), (25, 73), (35, 97), (32, 79), (27, 79), (17, 83), (20, 89)]

private def witnessPairs1 : List (ℕ × ℕ) :=
  [(13, 89), (36, 89), (9, 97), (11, 97), (28, 97), (45, 109), (33, 97), (15, 103), (21, 103),
   (35, 103), (47, 109), (44, 109), (37, 109), (23, 113), (30, 127), (34, 127), (49, 127),
   (13, 151), (58, 163), (24, 131), (41, 139), (43, 127), (50, 137), (28, 163), (59, 137),
   (40, 139), (56, 139), (47, 139), (35, 151), (31, 167), (17, 151), (60, 149), (43, 157),
   (51, 151), (28, 191), (15, 163), (53, 157)]

private def witnessPairs2 : List (ℕ × ℕ) :=
  [(51, 173), (33, 163), (55, 163), (33, 191), (24, 179), (25, 173), (35, 173), (40, 179),
   (77, 179), (72, 179), (47, 197), (61, 181), (87, 191), (51, 211), (86, 193), (83, 193),
   (39, 193), (65, 193), (72, 223), (80, 199), (67, 199), (9, 223), (71, 263), (94, 211),
   (94, 223), (20, 229), (71, 211), (71, 233), (61, 223), (25, 223), (64, 223), (45, 223),
   (75, 223), (33, 229), (92, 229), (77, 229), (47, 233)]

private def witnessPairs3 : List (ℕ × ℕ) :=
  [(44, 241), (27, 241), (96, 239), (98, 257), (81, 241), (23, 251), (56, 251), (72, 251),
   (117, 257), (59, 271), (37, 257), (48, 263), (36, 269), (113, 263), (53, 263), (60, 269),
   (74, 277), (108, 269), (100, 283), (91, 271), (119, 277), (28, 293), (93, 277), (138, 293),
   (57, 283), (95, 283), (99, 349), (108, 313), (84, 293), (59, 293), (94, 317), (82, 307),
   (71, 307), (56, 307), (48, 311)]

private def witnessPairs : List (ℕ × ℕ) :=
  witnessPairs0 ++ witnessPairs1 ++ witnessPairs2 ++ witnessPairs3

private def witnessEntryOk (n : ℕ) (entry : ℕ × ℕ) : Bool :=
  Nat.ble 1 entry.1 && Nat.ble entry.1 n && Nat.ble (2 * n + 2) entry.2 &&
    Nat.ble entry.2 528 && (1 + entry.1 * n) % entry.2 == 0 && smallPrimeCheck entry.2

private def checkWitnessList (m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | e :: es => witnessEntryOk m e && checkWitnessList (m + 1) es

private lemma checkWitnessList_append (m : ℕ) (xs ys : List (ℕ × ℕ)) :
    checkWitnessList m (xs ++ ys) =
      (checkWitnessList m xs && checkWitnessList (m + xs.length) ys) := by
  induction xs generalizing m with
  | nil => simp [checkWitnessList]
  | cons e es ih =>
    simp only [List.cons_append, checkWitnessList, List.length_cons, ih, Bool.and_assoc,
      show m + (es.length + 1) = m + 1 + es.length by omega]

private lemma witnessPairs0_len : witnessPairs0.length = 37 := by decide
private lemma witnessPairs1_len : witnessPairs1.length = 37 := by decide
private lemma witnessPairs2_len : witnessPairs2.length = 37 := by decide
private lemma witnessPairs3_len : witnessPairs3.length = 35 := by decide

private lemma witnessPairs_length : witnessPairs.length = 146 := by
  simp only [witnessPairs, List.length_append, witnessPairs0_len, witnessPairs1_len,
    witnessPairs2_len, witnessPairs3_len]

private lemma checkWitnessList_ok0 : checkWitnessList 4 witnessPairs0 = true := by decide
private lemma checkWitnessList_ok1 : checkWitnessList 41 witnessPairs1 = true := by decide
private lemma checkWitnessList_ok2 : checkWitnessList 78 witnessPairs2 = true := by decide
private lemma checkWitnessList_ok3 : checkWitnessList 115 witnessPairs3 = true := by decide

private lemma checkWitnessList_ok : checkWitnessList 4 witnessPairs = true := by
  simp only [witnessPairs, checkWitnessList_append, List.length_append, witnessPairs0_len,
    witnessPairs1_len, witnessPairs2_len]
  rw [checkWitnessList_ok0, checkWitnessList_ok1, checkWitnessList_ok2, checkWitnessList_ok3]
  rfl

private lemma checkWitnessList_get :
    ∀ (xs : List (ℕ × ℕ)) (m k : ℕ) (hk : k < xs.length),
      checkWitnessList m xs = true → witnessEntryOk (m + k) xs[k] = true
  | [], _, k, hk, _ => by simp at hk
  | e :: es, m, 0, _, hok => by
    simp only [checkWitnessList, Bool.and_eq_true] at hok
    simpa using hok.1
  | e :: es, m, k + 1, hk, hok => by
    simp only [checkWitnessList, Bool.and_eq_true] at hok
    have ih := checkWitnessList_get es (m + 1) k (by simpa using hk) hok.2
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih

private lemma exists_prime_gt_small {n : ℕ} (hn4 : 4 ≤ n) (hn149 : n ≤ 149) :
    ∃ p : ℕ, p.Prime ∧ 2 * n + 1 < p ∧ p ∣ laishramShoreyF n := by
  have hk : n - 4 < witnessPairs.length := by rw [witnessPairs_length]; omega
  have hok := checkWitnessList_get witnessPairs 4 (n - 4) hk checkWitnessList_ok
  rw [show 4 + (n - 4) = n by omega] at hok
  set e := witnessPairs[n - 4]
  simp only [witnessEntryOk, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hi1, hin⟩, hgt⟩, hle528⟩, hmod⟩, hprime⟩
  refine ⟨e.2, prime_of_smallPrimeCheck (by omega) hprime, by omega, ?_⟩
  rw [laishramShoreyF_def]
  exact dvd_trans (Nat.dvd_of_mod_eq_zero hmod)
    (Finset.dvd_prod_of_mem (fun i ↦ 1 + i * n) (Finset.mem_Icc.mpr ⟨hi1, hin⟩))

private lemma not_dvd_of_prime_dvd_laishramShoreyF {n p : ℕ} (hp : p.Prime)
    (hF : p ∣ laishramShoreyF n) : ¬ p ∣ n := by
  rw [laishramShoreyF_def, hp.prime.dvd_finsetProd_iff] at hF
  obtain ⟨i, _, hi⟩ := hF
  intro hpn
  exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right hpn i)).mp hi)

private lemma factorization_laishramShoreyF_eq (n p : ℕ) :
    (laishramShoreyF n).factorization p =
      ∑ i ∈ Finset.Icc 1 n, (1 + i * n).factorization p := by
  rw [laishramShoreyF_def, Nat.factorization_prod_apply (fun _ _ ↦ by omega)]

private lemma factorization_laishramShoreyF_le_one {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hnp : n < p) (hdvd : p ∣ laishramShoreyF n) :
    (laishramShoreyF n).factorization p ≤ 1 := by
  have hndvd : ¬ p ∣ n := not_dvd_of_prime_dvd_laishramShoreyF hp hdvd
  rw [factorization_laishramShoreyF_eq, Finset.sum_le_one_iff]
  intro i₁ i₂ hi₁ hi₂ hf₁ hf₂
  have hi₁_le : i₁ ≤ n := (Finset.mem_Icc.mp hi₁).2
  have hi₂_le : i₂ ≤ n := (Finset.mem_Icc.mp hi₂).2
  have hdvd₁ : p ∣ 1 + i₁ * n :=
    (hp.dvd_iff_one_le_factorization (by positivity)).mpr (Nat.pos_of_ne_zero hf₁)
  have hdvd₂ : p ∣ 1 + i₂ * n :=
    (hp.dvd_iff_one_le_factorization (by positivity)).mpr (Nat.pos_of_ne_zero hf₂)
  have hdiff_eq : ∀ a b : ℕ, a ≤ b → b ≤ n → p ∣ 1 + a * n → p ∣ 1 + b * n → a = b := by
    intro a b hab hbn ha hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hmul : p ∣ d * n := by
      have hsub : (1 + (a + d) * n) - (1 + a * n) = d * n := by
        have hle : 1 + a * n ≤ 1 + (a + d) * n := by nlinarith
        zify [hle]; ring
      rw [← hsub]
      exact Nat.dvd_sub hb ha
    have hpd : p ∣ d := (hp.dvd_mul.mp hmul).resolve_right hndvd
    have hd_zero : d = 0 := Nat.eq_zero_of_dvd_of_lt hpd (by omega)
    omega
  have heq : i₁ = i₂ := by
    rcases le_total i₁ i₂ with h12 | h21
    · exact hdiff_eq i₁ i₂ h12 hi₂_le hdvd₁ hdvd₂
    · exact (hdiff_eq i₂ i₁ h21 hi₁_le hdvd₂ hdvd₁).symm
  refine ⟨heq, ?_⟩
  have h1_lt : 1 + i₁ * n < p ^ 2 := by nlinarith
  have hndvd_sq : ¬ p ^ 2 ∣ 1 + i₁ * n := Nat.not_dvd_of_pos_of_lt (by positivity) h1_lt
  have hle1 : (1 + i₁ * n).factorization p ≤ 1 := by
    by_contra hgt
    exact hndvd_sq ((hp.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega))
  omega

private lemma card_filter_Icc_pow_dvd_le {n p a : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ n) :
    ((Finset.Icc 1 n).filter fun i ↦ p ^ a ∣ 1 + i * n).card ≤ n / p ^ a + 1 := by
  let S : Finset ℕ := (Finset.Icc 1 n).filter fun i ↦ p ^ a ∣ 1 + i * n
  change S.card ≤ n / p ^ a + 1
  by_cases hS : S.Nonempty
  · let i₀ : ℕ := S.min' hS
    have hi₀ : i₀ ∈ S := S.min'_mem hS
    have hi₀_dvd : p ^ a ∣ 1 + i₀ * n := (Finset.mem_filter.mp hi₀).2
    have hcop : (p ^ a).Coprime n := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left a
    have hsub : S ⊆ (Finset.range (n / p ^ a + 1)).image (fun k ↦ i₀ + p ^ a * k) := by
      intro i hi
      have hi_mem := Finset.mem_filter.mp hi
      have hi_le : i ≤ n := (Finset.mem_Icc.mp hi_mem.1).2
      have hi₀_le : i₀ ≤ i := S.min'_le i hi
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi₀_le
      have hmul : p ^ a ∣ d * n := by
        have hadd : 1 + i * n = (1 + i₀ * n) + d * n := by rw [hd]; ring
        rw [hadd] at hi_mem
        exact (Nat.dvd_add_right hi₀_dvd).mp hi_mem.2
      have hpa_dvd : p ^ a ∣ d := hcop.dvd_of_dvd_mul_right hmul
      let k : ℕ := d / p ^ a
      have hk_eq : p ^ a * k = d := Nat.mul_div_cancel' hpa_dvd
      have hk_le : k ≤ n / p ^ a :=
        (Nat.le_div_iff_mul_le (pow_pos hp.pos a)).mpr (by linarith [mul_comm (p ^ a) k])
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    calc
      S.card ≤ ((Finset.range (n / p ^ a + 1)).image (fun k ↦ i₀ + p ^ a * k)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.range (n / p ^ a + 1)).card := Finset.card_image_le
      _ = n / p ^ a + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

private lemma factorization_laishramShoreyF_le_factorial_add_log {n p : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (hdvd : p ∣ laishramShoreyF n) :
    (laishramShoreyF n).factorization p ≤
      n.factorial.factorization p + Nat.log p (1 + n ^ 2) := by
  have hndvd : ¬ p ∣ n := not_dvd_of_prime_dvd_laishramShoreyF hp hdvd
  set b : ℕ := Nat.log p (1 + n ^ 2) + 1
  have hlt_pow : ∀ i ∈ Finset.Icc 1 n, 1 + i * n < p ^ b := by
    intro i hi
    have hi_le : i ≤ n := (Finset.mem_Icc.mp hi).2
    have h1 : 1 + i * n ≤ 1 + n ^ 2 := by nlinarith
    exact lt_of_le_of_lt h1 (Nat.lt_pow_succ_log_self hp.one_lt (1 + n ^ 2))
  have hfact_i : ∀ i ∈ Finset.Icc 1 n,
      (1 + i * n).factorization p = ∑ a ∈ Finset.Ico 1 b, if p ^ a ∣ 1 + i * n then 1 else 0 := by
    intro i hi
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (by positivity) (hlt_pow i hi),
      Finset.card_filter]
  rw [factorization_laishramShoreyF_eq, Finset.sum_congr rfl hfact_i, Finset.sum_comm]
  have hterm : ∀ a ∈ Finset.Ico 1 b,
      (∑ i ∈ Finset.Icc 1 n, if p ^ a ∣ 1 + i * n then 1 else 0) ≤ n / p ^ a + 1 := by
    intro a _
    rw [← Finset.card_filter]
    exact card_filter_Icc_pow_dvd_le hp hndvd
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico] at hsum_le
  have hlog_lt : Nat.log p n < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by nlinarith : n ≤ 1 + n ^ 2))
  rw [← Nat.factorization_factorial hp hlog_lt] at hsum_le
  rwa [show b - 1 = Nat.log p (1 + n ^ 2) by omega] at hsum_le

private lemma pow_lt_of_all_prime_dvd_le {n : ℕ} (hn : 1 ≤ n)
    (h_all_le : ∀ p : ℕ, p.Prime → p ∣ laishramShoreyF n → p ≤ 2 * n + 1) :
    n ^ n < (1 + n ^ 2) ^ n.primeCounting * 3 ^ (2 * n + 1) := by
  set P : Finset ℕ := (laishramShoreyF n).primeFactors
  set P₁ : Finset ℕ := P.filter (· ≤ n)
  set P₂ : Finset ℕ := P.filter (fun p ↦ ¬ p ≤ n)
  have hP_eq : laishramShoreyF n =
      (∏ p ∈ P₁, p ^ ((laishramShoreyF n).factorization p)) *
      (∏ p ∈ P₂, p ^ ((laishramShoreyF n).factorization p)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (laishramShoreyF_ne_zero n),
      Nat.prod_factorization_eq_prod_primeFactors]
    exact (Finset.prod_filter_mul_prod_filter_not P (· ≤ n) _).symm
  have hP₁_sub_fac : P₁ ⊆ n.factorial.primeFactors := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpf.1
    exact Nat.mem_primeFactors.mpr
      ⟨hprime, Nat.dvd_factorial hprime.pos hpf.2, Nat.factorial_ne_zero n⟩
  have hP₁_sub_primes : P₁ ⊆ Nat.primesLE n := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpf.2, Nat.prime_of_mem_primeFactors hpf.1⟩
  have hP₁_bound : ∏ p ∈ P₁, p ^ ((laishramShoreyF n).factorization p) ≤
      n.factorial * (1 + n ^ 2) ^ n.primeCounting := by
    have hle1 : ∏ p ∈ P₁, p ^ ((laishramShoreyF n).factorization p) ≤
        ∏ p ∈ P₁, (p ^ (n.factorial.factorization p) * (1 + n ^ 2)) := by
      refine Finset.prod_le_prod fun p hp ↦ ?_
      have hpf := Finset.mem_filter.mp hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpf.1
      have hdvd : p ∣ laishramShoreyF n := Nat.dvd_of_mem_primeFactors hpf.1
      have hexp := factorization_laishramShoreyF_le_factorial_add_log hn hprime hdvd
      calc
        p ^ ((laishramShoreyF n).factorization p)
            ≤ p ^ (n.factorial.factorization p + Nat.log p (1 + n ^ 2)) :=
          Nat.pow_le_pow_right hprime.pos hexp
        _ = p ^ (n.factorial.factorization p) * p ^ (Nat.log p (1 + n ^ 2)) := pow_add _ _ _
        _ ≤ p ^ (n.factorial.factorization p) * (1 + n ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_log_le_self p (by positivity))
    rw [Finset.prod_mul_distrib] at hle1
    have hfac_le : ∏ p ∈ P₁, p ^ (n.factorial.factorization p) ≤ n.factorial := by
      calc
        ∏ p ∈ P₁, p ^ (n.factorial.factorization p)
            ≤ ∏ p ∈ n.factorial.primeFactors, p ^ (n.factorial.factorization p) :=
          Finset.prod_le_prod_of_subset_of_one_le hP₁_sub_fac fun p hp _ ↦
            Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
        _ = n.factorial := by
          rw [← Nat.prod_factorization_eq_prod_primeFactors,
            Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)]
    have hpow_le : ∏ _p ∈ P₁, (1 + n ^ 2) ≤ (1 + n ^ 2) ^ n.primeCounting := by
      rw [Finset.prod_const]
      have hcard : P₁.card ≤ n.primeCounting := by
        rw [← Nat.primesLE_card_eq_primeCounting]
        exact Finset.card_le_card hP₁_sub_primes
      exact Nat.pow_le_pow_right (by positivity) hcard
    exact hle1.trans (Nat.mul_le_mul hfac_le hpow_le)
  have hP₂_sub_primes : P₂ ⊆ Nat.primesLE (2 * n + 1) := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpf.1
    exact Nat.mem_primesLE.mpr ⟨h_all_le p hprime (Nat.dvd_of_mem_primeFactors hpf.1), hprime⟩
  have hP₂_bound : ∏ p ∈ P₂, p ^ ((laishramShoreyF n).factorization p) ≤ 3 ^ (2 * n + 1) := by
    have hle1 : ∏ p ∈ P₂, p ^ ((laishramShoreyF n).factorization p) ≤ ∏ p ∈ P₂, p := by
      refine Finset.prod_le_prod fun p hp ↦ ?_
      have hpf := Finset.mem_filter.mp hp
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpf.1
      have hdvd : p ∣ laishramShoreyF n := Nat.dvd_of_mem_primeFactors hpf.1
      have hle_one := factorization_laishramShoreyF_le_one hn hprime (by omega) hdvd
      simpa only [pow_one] using Nat.pow_le_pow_right hprime.pos hle_one
    have hle_prim : ∏ p ∈ P₂, p ≤ primorial (2 * n + 1) := by
      rw [primorial_eq_prod_primesLE]
      exact Finset.prod_le_prod_of_subset_of_one_le hP₂_sub_primes fun p hp _ ↦
        (Nat.prime_of_mem_primesLE hp).one_le
    have hprim_lcm : primorial (2 * n + 1) ≤ Nat.lcmUpto (2 * n + 1) :=
      Nat.le_of_dvd (Nat.lcmUpto_pos _) (Nat.primorial_dvd_lcmUpto _)
    exact hle1.trans (hle_prim.trans (hprim_lcm.trans (Nat.lcmUpto_le_three_pow _)))
  have hF_le : laishramShoreyF n ≤
      n.factorial * ((1 + n ^ 2) ^ n.primeCounting * 3 ^ (2 * n + 1)) := by
    rw [hP_eq, ← mul_assoc]
    exact Nat.mul_le_mul hP₁_bound hP₂_bound
  have hlt := lt_of_lt_of_le (factorial_mul_pow_lt_laishramShoreyF hn) hF_le
  exact Nat.lt_of_mul_lt_mul_left hlt

private lemma exists_prime_gt_large {n : ℕ} (hn : 150 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2 * n + 1 < p ∧ p ∣ laishramShoreyF n := by
  by_contra h_none
  push Not at h_none
  have h_all_le : ∀ p : ℕ, p.Prime → p ∣ laishramShoreyF n → p ≤ 2 * n + 1 := by
    intro p hp hdvd
    by_contra! hgt
    exact h_none p hp hgt hdvd
  have hnat := pow_lt_of_all_prime_dvd_le (by omega) h_all_le
  have h1n2 : 1 + n ^ 2 ≤ 2 * n ^ 2 := by nlinarith
  have hnat' : n ^ n < (2 * n ^ 2) ^ n.primeCounting * 3 ^ (2 * n + 1) :=
    lt_of_lt_of_le hnat (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1n2 _))
  have hreal : (n : ℝ) ^ n < (2 * (n : ℝ) ^ 2) ^ n.primeCounting * (3 : ℝ) ^ (2 * n + 1) := by
    exact_mod_cast hnat'
  have hlog_lt := Real.log_lt_log (by positivity) hreal
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  have hexp5 : Real.exp 5 < (n : ℝ) := by
    have hpow : Real.exp (5 : ℝ) = (Real.exp 1) ^ (5 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlt1 : (Real.exp 1) ^ (5 : ℕ) < (2.7182818286 : ℝ) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide : (5 : ℕ) ≠ 0)
    have h150 : (150 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [show (2.7182818286 : ℝ) ^ (5 : ℕ) < 150 by norm_num]
  have hlog5 : (5 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < n)).mpr hexp5.le
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hpi := Nat.primeCounting_le_125506_mul_div_log (by omega : 2 ≤ n)
  have hterm1 : (n.primeCounting : ℝ) * (Real.log 2 + 2 * Real.log (n : ℝ)) ≤
      (27 / 10 : ℝ) * n := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hpi (by positivity : 0 ≤ Real.log 2 + 2 * Real.log n)
    have hrw : (125506 / 100000 : ℝ) * n / Real.log n * (Real.log 2 + 2 * Real.log n) =
        (125506 / 100000 : ℝ) * n * (2 + Real.log 2 / Real.log n) := by
      field_simp [hlogn_pos.ne']; ring
    have hdiv : Real.log 2 / Real.log (n : ℝ) ≤ 69315 / 500000 := by
      rw [div_le_iff₀ hlogn_pos]
      nlinarith [Real.log_two_lt_d9]
    have hcoeff : (125506 / 100000 : ℝ) * (2 + Real.log 2 / Real.log (n : ℝ)) ≤ 27 / 10 := by
      linarith
    have hnn : (0 : ℝ) ≤ (125506 / 100000 : ℝ) * n := by positivity
    nlinarith
  have hterm2 : (2 * (n : ℝ) + 1) * Real.log 3 ≤ (3311 / 1500 : ℝ) * n := by
    have hn150 : (150 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hlog3_lt : Real.log 3 ≤ 11 / 10 := by linarith [Real.log_three_lt_d9]
    nlinarith
  nlinarith

/-- **Lemma 1 (`\label{L1}`, Laishram–Shorey special case)**: for every $n \ge 4$, the product
$F(n) = \prod_{i = 1}^n (1 + i n)$ has a prime divisor $p > 2n + 1$. -/
theorem laishramShorey_exists_prime_gt {n : ℕ} (hn : 4 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2 * n + 1 < p ∧ p ∣ laishramShoreyF n := by
  by_cases h150 : n < 150
  · exact exists_prime_gt_small hn (by omega)
  · exact exists_prime_gt_large (by omega)

/-- **Witness form of Lemma 1**: for every $n \ge 4$, there exist $i \in [1, n]$
and a prime $p > 2n + 1$ such that $p \mid 1 + i n$. -/
theorem laishramShorey_exists_witness {n : ℕ} (hn : 4 ≤ n) :
    ∃ i ∈ Finset.Icc 1 n, ∃ p : ℕ, p.Prime ∧ 2 * n + 1 < p ∧ p ∣ 1 + i * n := by
  obtain ⟨p, hp, hgt, hdvd⟩ := laishramShorey_exists_prime_gt hn
  rw [laishramShoreyF_def, hp.prime.dvd_finsetProd_iff] at hdvd
  obtain ⟨i, hi, hidvd⟩ := hdvd
  exact ⟨i, hi, p, hp, hgt, hidvd⟩

end Papers.arxiv_2602_07727
