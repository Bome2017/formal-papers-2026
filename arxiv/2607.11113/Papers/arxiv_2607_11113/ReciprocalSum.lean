module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenming Tang and Hao Zhong,
   "Higher-Order Congruence for Reciprocal Power Sums and Generalized Lehmer-Type Products",
   arXiv:2607.11113 (dated 2026-07-13), https://arxiv.org/abs/2607.11113.
   Original paper copyright (c) 2026 Zhenming Tang and Hao Zhong, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_11113.BellProducts
public import Papers.arxiv_2607_11113.Defs
public import Papers.arxiv_2607_11113.KummerSun
public import Papers.arxiv_2607_11113.LocalBernoulli

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd-Order Reciprocal Power Sum Congruences and Main Theorem 1.3

This module completes Section 2 and proves Main Theorem 1.3 of Zhenming Tang
and Hao Zhong, *Higher-Order Congruence for Reciprocal Power Sums and Generalized Lehmer-Type
Products* (`arXiv:2607.11113`, dated `2026-07-13`), together with intended-domain composite
witnesses and compiling counterexamples documenting the compiled-source discrepancies.

## Main declarations

- `recipPowerSum_prime_pow_odd_modEq_bernoulli_sub`: Theorem 2.2, expressing $S_m(p^l) \bmod
  p^l$ for odd $m \ge 3$ as a difference of
  Bernoulli evaluations at $1/e$ and $0$.
- `recipPowerSum_one_prime_pow_modEq_zero`: Lemma 2.3, proving $\sum_{1 \le i < p^l,\, p \nmid
  i} i^{-m} \equiv 0 \pmod{p^l}$
  whenever $(p - 1) \nmid m$.
- `recipPowerSum_mul_prime_pow_modEq`: lifting relation relating $\sum_{1 \le r \le \lfloor c
  p^l / e \rfloor,\, p \nmid r} r^{-m}$ to
  $J_e(c)^{m-1} S_m(p^l) \pmod{p^l}$.
- `Papers.arxiv_2607_11113.recipPowerSum_not_prime_dvd_modEq` and
  `Papers.arxiv_2607_11113.recipPowerSum_modEq_prime_pow`: prime-power lifting
  and inclusion-exclusion reduction to $n^{\varphi(n)-m}
  \varphi_1^{(m-\varphi(n))}(n)$.
- `Papers.arxiv_2607_11113.bernoulli_eval_one_div_div_sun_totient_modEq`,
  `Papers.arxiv_2607_11113.bernoulli_eval_one_div_div_prime_pow_modEq_totient`, and
  `Papers.arxiv_2607_11113.bernoulli_div_prime_pow_modEq_totient`: index shifting from
  $\varphi(p^l) - m + 1$ to $\varphi(n) - m + 1$ (`\label{eq:44}`, `(45')`).
- `recipPowerSum_odd_modEq_bernoulli`: Main Theorem 1.3, the composite-modulus odd-order
  reciprocal power sum congruence modulo $n$.

## Formalization Notes

See `README.md#formalization-notes` and Section 5 below for compiling counterexamples to
missing boundary/divisibility guards in the preprint.
-/

@[expose] public section

namespace Papers.arxiv_2607_11113

open Finset

/-! ### 1. Prime-Power Odd-Order Theorem (Theorem 2.2, `eq:32`) -/

private lemma coprime_of_ge_five_of_mem {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : e ∈ ({2, 3, 4, 6} : Finset ℕ)) : p.Coprime e := by
  have hp2 : ¬ p ∣ 2 := fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
  have hp3 : ¬ p ∣ 3 := fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
  have hp6 : p.Coprime 6 := by
    have h2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr hp2
    have h3 : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr hp3
    simpa [show (6 : ℕ) = 2 * 3 by rfl] using h2.mul_right h3
  exact coprime_of_coprime_six he hp6

private lemma isModIntegral_one_div_of_mem {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : e ∈ ({2, 3, 4, 6} : Finset ℕ)) : Rat.IsModIntegral p (1 / (e : ℚ)) := by
  have hcop : e.Coprime p := (coprime_of_ge_five_of_mem hp hp5 he).symm
  have he0 : e ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  simpa [one_div] using (Rat.isModIntegral_one p).div_natCast he0 hcop

private lemma totient_prime_pow_even {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    Even (p ^ k).totient := by
  rw [Nat.totient_prime_pow hp hk]
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_right (Nat.Odd.sub_odd hp_odd odd_one).two_dvd _)

private lemma four_le_totient_prime_pow {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    4 ≤ (p ^ k).totient := by
  rw [Nat.totient_prime_pow hp hk]
  have hp1 : 1 ≤ p ^ (k - 1) := Nat.one_le_pow (k - 1) p hp.pos
  have hp4 : 4 ≤ p - 1 := by omega
  nlinarith

private lemma totient_prime_pow_add_eq {p l h : ℕ} (hp : p.Prime) (hl : 1 ≤ l) :
    (p ^ (l + h)).totient = p ^ h * (p ^ l).totient := by
  rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp hl,
    show l + h - 1 = h + (l - 1) by omega, pow_add, mul_assoc]

/-- Odd-order prime-power reciprocal sum congruence (Theorem 2.2 / `eq:32`):
for prime $p \ge 5$, $l \ge 1$, odd $m \ge 3$ satisfying $m \le \varphi(p^l) - l$ and
$m \not\equiv 1 \pmod{p - 1}$, $e \in \{2, 3, 4, 6\}$, and any $h \in \mathbb{N}$ (note
$\varphi(p^{l+h}) - m \ge \varphi(p^l) - m \ge l \ge 1$),
$$S_m(p^l) \equiv \frac{B_{\varphi(p^l) - m + 1}(1/e)}{\varphi(p^l) - m + 1} -
  \frac{B_{\varphi(p^{l+h}) - m + 1}}{\varphi(p^{l+h}) - m + 1} \pmod{p^l}.$$ -/
theorem recipPowerSum_prime_pow_odd_modEq_bernoulli_sub {p l m e : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 1 ≤ l) (he : e ∈ ({2, 3, 4, 6} : Finset ℕ)) (hm3 : 3 ≤ m)
    (hm_odd : Odd m) (hm_le : m ≤ (p ^ l).totient - l) (hm_mod : ¬ p - 1 ∣ m - 1) (h : ℕ) :
    Rat.QModEq (p ^ l) (recipPowerSum e m (p ^ l))
      ((Polynomial.bernoulli ((p ^ l).totient - m + 1)).eval (1 / (e : ℚ)) /
          (((p ^ l).totient - m + 1 : ℕ) : ℚ) -
        bernoulli ((p ^ (l + h)).totient - m + 1) /
          (((p ^ (l + h)).totient - m + 1 : ℕ) : ℚ)) := by
  have he2 : 2 ≤ e := by
    rcases Finset.mem_insert.mp he with rfl | he
    · omega
    rcases Finset.mem_insert.mp he with rfl | he
    · omega
    rcases Finset.mem_insert.mp he with rfl | he
    · omega
    · rw [Finset.mem_singleton] at he; omega
  have hpe : ¬ p ∣ e := by
    have hcop := coprime_of_ge_five_of_mem hp hp5 he
    exact fun hd ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd)
  let h' := max h 1
  have hh'1 : 1 ≤ h' := le_max_right h 1
  have htot_l4 : 4 ≤ (p ^ l).totient := four_le_totient_prime_pow hp hp5 hl
  have hm_lt_tot_l : m + l ≤ (p ^ l).totient := by omega
  have htot_h' : (p ^ (l + h')).totient = p ^ h' * (p ^ l).totient :=
    totient_prime_pow_add_eq hp hl
  have htot_h : (p ^ (l + h)).totient = p ^ h * (p ^ l).totient :=
    totient_prime_pow_add_eq hp hl
  have hph'5 : 5 ≤ p ^ h' := le_trans hp5 (Nat.le_self_pow (by omega) p)
  have htot_h'_ge : 5 * (p ^ l).totient ≤ (p ^ (l + h')).totient := by
    rw [htot_h']; exact Nat.mul_le_mul_right _ hph'5
  have htot_h_ge : (p ^ l).totient ≤ (p ^ (l + h)).totient := by
    rw [htot_h]
    exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow h p hp.pos)
  set M' := (p ^ (l + h')).totient - m
  have hMl : l ≤ M' := by omega
  have hM3 : 3 ≤ M' := by omega
  have hm_le' : m ≤ (p ^ (l + h')).totient := by omega
  have hbase := recipPowerSum_prime_pow_odd_modEq_bernoulli_diff hp hp5 hl (by omega) hpe
    hm_odd hMl hM3 hm_le'
  set N1 := M' + 1
  set N0 := (p ^ l).totient - m + 1
  set Nh := (p ^ (l + h)).totient - m + 1
  have hN1_even : Even N1 := by
    rcases totient_prime_pow_even hp hp5 (show 1 ≤ l + h' by omega) with ⟨a, ha⟩
    rcases hm_odd with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  have hN0_even : Even N0 := by
    rcases totient_prime_pow_even hp hp5 hl with ⟨a, ha⟩
    rcases hm_odd with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  have hNh_even : Even Nh := by
    rcases totient_prime_pow_even hp hp5 (show 1 ≤ l + h by omega) with ⟨a, ha⟩
    rcases hm_odd with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  have hs_eval : (Polynomial.bernoulli N1).eval ((leastPosRes (p ^ l) e : ℚ) / (e : ℚ)) =
      (Polynomial.bernoulli N1).eval (1 / (e : ℚ)) := by
    have hcop_pl : (p ^ l).Coprime e := (coprime_of_ge_five_of_mem hp hp5 he).pow_left l
    have hmod_ne0 : (p ^ l) % e ≠ 0 := fun h0 ↦ by
      have hdvd : e ∣ p ^ l := Nat.dvd_of_mod_eq_zero h0
      have h1 : e ∣ 1 := hcop_pl.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl
      have := Nat.le_of_dvd (by decide) h1
      omega
    have hs_eq : leastPosRes (p ^ l) e = (p ^ l) % e := by
      rw [leastPosRes_def, ite_eq_right]
      exact fun h ↦ absurd h hmod_ne0
    rw [hs_eq]
    rcases emod_eq_one_or_sub_one_of_mem he hcop_pl with h1 | hsub1
    · rw [h1, Nat.cast_one]
    · rw [hsub1]
      have heQ : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (((e - 1 : ℕ) : ℚ) / (e : ℚ)) = 1 - 1 / (e : ℚ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        field_simp [heQ]
      rw [harg, Polynomial.bernoulli_eval_one_sub, hN1_even.neg_one_pow, one_mul]
  have htot_dvd_N1_N0 : (p ^ l).totient ∣ N1 - N0 := by
    refine ⟨p ^ h' - 1, ?_⟩
    have hdiff : N1 - N0 = (p ^ (l + h')).totient - (p ^ l).totient := by omega
    rw [hdiff, htot_h', Nat.mul_sub_left_distrib, mul_comm (p ^ h'), mul_one]
  have htot_dvd_N1_Nh : (p ^ l).totient ∣ N1 - Nh := by
    refine ⟨p ^ h' - p ^ h, ?_⟩
    have hdiff : N1 - Nh = (p ^ (l + h')).totient - (p ^ (l + h)).totient := by omega
    rw [hdiff, htot_h', htot_h, Nat.mul_sub_left_distrib, mul_comm (p ^ h'), mul_comm (p ^ h)]
  have hNh_le_N1 : Nh ≤ N1 := by
    have hle_tot : (p ^ (l + h)).totient ≤ (p ^ (l + h')).totient := by
      rw [htot_h, htot_h']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (le_max_left h 1))
    omega
  have hp1_dvd_tot : ∀ k : ℕ, 1 ≤ k → p - 1 ∣ (p ^ k).totient := fun k hk ↦ by
    rw [Nat.totient_prime_pow hp hk]
    exact dvd_mul_left (p - 1) (p ^ (k - 1))
  have hndvd_sub : ∀ T : ℕ, p - 1 ∣ T → m ≤ T → ¬ p - 1 ∣ T - m + 1 := by
    intro T hT hmT hdvd
    obtain ⟨a, ha⟩ := hT
    obtain ⟨b, hb⟩ := hdvd
    have hsub : m - 1 = (p - 1) * (a - b) := by
      have : (p - 1) * b ≤ (p - 1) * a := by omega
      rw [Nat.mul_sub_left_distrib]
      omega
    exact hm_mod ⟨a - b, hsub⟩
  have hk1 := bernoulli_div_kummer_modEq hp (by omega : 2 < p) hl hN1_even hN0_even
    (by omega : l < N1) (by omega : l < N0)
    ((Nat.modEq_iff_dvd' (by omega : N0 ≤ N1)).mpr htot_dvd_N1_N0).symm
    (hndvd_sub _ (hp1_dvd_tot _ (by omega)) (by omega))
    (hndvd_sub _ (hp1_dvd_tot _ hl) (by omega))
    (isModIntegral_one_div_of_mem hp hp5 he)
  have hk2 := bernoulli_div_kummer_modEq hp (by omega : 2 < p) hl hN1_even hNh_even
    (by omega : l < N1) (by omega : l < Nh)
    ((Nat.modEq_iff_dvd' hNh_le_N1).mpr htot_dvd_N1_Nh).symm
    (hndvd_sub _ (hp1_dvd_tot _ (by omega)) (by omega))
    (hndvd_sub _ (hp1_dvd_tot _ (by omega)) (by omega))
    (Rat.isModIntegral_zero p)
  simp only [Polynomial.bernoulli_eval_zero] at hk2
  have hbase' : Rat.QModEq (p ^ l) (recipPowerSum e m (p ^ l))
      ((Polynomial.bernoulli N1).eval (1 / (e : ℚ)) / (N1 : ℚ) - bernoulli N1 / (N1 : ℚ)) := by
    refine hbase.congr rfl ?_
    dsimp only [N1]
    rw [hs_eval]
    ring
  exact hbase'.trans (hk1.sub hk2)

/-! ### 2. Vanishing of Complete Reciprocal Sums (Lemma 2.3, `eq:34`) -/

private lemma isModIntegral_inv_natCast_zpow {q r : ℕ} (hr : r.Coprime q) (m : ℤ) :
    Rat.IsModIntegral q (((r : ℚ) ^ m)⁻¹) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [Nat.coprime_zero_left] at hr
    subst hr
    simp
  · have hinv : Rat.IsModIntegral q ((r : ℚ)⁻¹) := by
      simpa only [one_div] using (Rat.isModIntegral_one q).div_natCast hr0 hr
    cases m with
    | ofNat n =>
      simpa only [Int.ofNat_eq_natCast, zpow_natCast, inv_pow] using hinv.pow n
    | negSucc n =>
      rw [zpow_negSucc, inv_inv]
      exact (Rat.isModIntegral_natCast q r).pow (n + 1)

private lemma qModEq_sum_bij {q : ℕ} {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → ℚ) (g : β → ℚ) (i : ∀ a ∈ s, β)
    (hi : ∀ a ha, i a ha ∈ t)
    (i_inj : ∀ a₁ ha₁ a₂ ha₂, i a₁ ha₁ = i a₂ ha₂ → a₁ = a₂)
    (i_surj : ∀ b ∈ t, ∃ a, ∃ ha : a ∈ s, i a ha = b)
    (h : ∀ a ha, Rat.QModEq q (f a) (g (i a ha))) :
    Rat.QModEq q (∑ a ∈ s, f a) (∑ b ∈ t, g b) := by
  have hsum_t : ∑ b ∈ t, g b = ∑ a ∈ s.attach, g (i a.1 a.2) :=
    (Finset.sum_bij (fun (a : {x // x ∈ s}) (_ : a ∈ s.attach) ↦ i a.1 a.2)
      (fun a _ ↦ hi a.1 a.2)
      (fun a₁ _ a₂ _ hEq ↦ Subtype.ext (i_inj a₁.1 a₁.2 a₂.1 a₂.2 hEq))
      (fun b hb ↦ let ⟨a, ha, hEq⟩ := i_surj b hb; ⟨⟨a, ha⟩, Finset.mem_attach _ _, hEq⟩)
      (fun _ _ ↦ rfl)).symm
  rw [← Finset.sum_attach s f, hsum_t]
  exact Rat.QModEq.sum s.attach fun a _ ↦ h a.1 a.2

private lemma qModEq_inv_natCast_zpow_unit {q r : ℕ} [NeZero q] (hr : r.Coprime q) (m : ℤ) :
    Rat.QModEq q (((r : ℚ) ^ m)⁻¹)
      ((((ZMod.unitOfCoprime r hr : (ZMod q)ˣ) ^ (-m) : (ZMod q)ˣ) : ZMod q).val : ℚ) := by
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime r hr
  let b : ℕ := ((u ^ (-m) : (ZMod q)ˣ) : ZMod q).val
  have hinv : Rat.IsModIntegral q (((r : ℚ) ^ m)⁻¹) := isModIntegral_inv_natCast_zpow hr m
  rcases le_or_gt 0 m with hm0 | hm_neg
  · have hm_eq : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm0
    have hu_z : ((r ^ m.natAbs * b : ℕ) : ZMod q) = (1 : ZMod q) := by
      have h1 : ((r ^ m.natAbs : ℕ) : ZMod q) = ((u ^ m : (ZMod q)ˣ) : ZMod q) := by
        rw [← hm_eq, zpow_natCast, Int.natAbs_natCast, Units.val_pow_eq_pow_val,
          ZMod.coe_unitOfCoprime, Nat.cast_pow]
      have h2 : (b : ZMod q) = ((u ^ (-m) : (ZMod q)ˣ) : ZMod q) := ZMod.natCast_zmod_val _
      rw [Nat.cast_mul, h1, h2, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one]
    have hmod : r ^ m.natAbs * b ≡ 1 [MOD q] :=
      (ZMod.natCast_eq_natCast_iff _ 1 q).mp (by simpa using hu_z)
    have hq1 : Rat.QModEq q (((r : ℚ) ^ m.natAbs) * (b : ℚ)) 1 := by
      have hZ : Rat.QModEq q (((r ^ m.natAbs * b : ℕ) : ℤ) : ℚ) ((1 : ℤ) : ℚ) :=
        Rat.qModEq_intCast_iff.mpr (by exact_mod_cast hmod)
      simpa using hZ
    have hmul := (hq1.mul_left hinv).symm
    have hL : ((r : ℚ) ^ m)⁻¹ * ((r : ℚ) ^ m.natAbs * (b : ℚ)) = (b : ℚ) := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp only [Nat.coprime_zero_left] at hr
        subst hr
        have hb0 : b = 0 := by
          dsimp only [b]
          rw [Subsingleton.elim ((u ^ (-m) : (ZMod 1)ˣ) : ZMod 1) 0, ZMod.val_zero]
        rw [hb0]
        simp
      · have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
        rw [← hm_eq, zpow_natCast, Int.natAbs_natCast]
        field_simp [pow_ne_zero m.natAbs hrQ]
    rwa [mul_one, hL] at hmul
  · have hm_eq : -m = (m.natAbs : ℤ) := by omega
    have hu_z : ((r ^ m.natAbs : ℕ) : ZMod q) = (b : ZMod q) := by
      have h1 : ((r ^ m.natAbs : ℕ) : ZMod q) = ((u ^ (-m) : (ZMod q)ˣ) : ZMod q) := by
        rw [hm_eq, zpow_natCast, Units.val_pow_eq_pow_val,
          ZMod.coe_unitOfCoprime, Nat.cast_pow]
      have h2 : (b : ZMod q) = ((u ^ (-m) : (ZMod q)ˣ) : ZMod q) := ZMod.natCast_zmod_val _
      exact h1.trans h2.symm
    have hmod : r ^ m.natAbs ≡ b [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ q).mp hu_z
    have hq1 : Rat.QModEq q ((r : ℚ) ^ m.natAbs) (b : ℚ) := by
      have hZ : Rat.QModEq q (((r ^ m.natAbs : ℕ) : ℤ) : ℚ) ((b : ℤ) : ℚ) :=
        Rat.qModEq_intCast_iff.mpr (by exact_mod_cast hmod)
      simpa using hZ
    have hLHS : ((r : ℚ) ^ m)⁻¹ = (r : ℚ) ^ m.natAbs := by
      have hm_neg_eq : m = -(m.natAbs : ℤ) := by omega
      conv_lhs => rw [hm_neg_eq]
      rw [zpow_neg, inv_inv, zpow_natCast]
    rwa [hLHS]

/-- Vanishing of complete coprime reciprocal power sums modulo $p^l$ (Lemma 2.3 / `eq:34`):
for prime $p \ge 5$, $l \ge 1$, and any integer $m \in \mathbb{Z}$ with $(p - 1) \nmid m$,
$$\sum_{\substack{i = 1 \\ (i, p^l) = 1}}^{p^l - 1} \frac{1}{i^m} \equiv 0 \pmod{p^l}.$$ -/
theorem recipPowerSum_one_prime_pow_modEq_zero {p l : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 1 ≤ l) {m : ℤ} (hm : ¬ ((p - 1 : ℕ) : ℤ) ∣ m) :
    Rat.QModEq (p ^ l) (recipPowerSum 1 m (p ^ l)) 0 := by
  have hpl1 : 1 ≤ p ^ l := pow_pos hp.pos l
  have : NeZero (p ^ l) := ⟨by omega⟩
  have hS_int : Rat.IsModIntegral (p ^ l) (recipPowerSum 1 m (p ^ l)) :=
    isModIntegral_recipPowerSum 1 m dvd_rfl
  rw [Rat.qModEq_iff_zmodOf_eq hS_int (Rat.isModIntegral_zero (p ^ l)),
    show Rat.zmodOf (p ^ l) 0 = 0 by rw [Rat.zmodOf_def]; simp,
    recipPowerSum_def, Nat.div_one, Rat.zmodOf_sum _ _ (fun r hr ↦ by
      rw [Finset.mem_filter] at hr
      exact isModIntegral_inv_natCast_zpow hr.2 m)]
  let S : ZMod (p ^ l) := ∑ x : (ZMod (p ^ l))ˣ, (((x ^ (-m) : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)))
  have hsum_eq_S : (∑ r ∈ (Finset.Icc 1 (p ^ l)).filter (fun r ↦ r.Coprime (p ^ l)),
      Rat.zmodOf (p ^ l) (((r : ℚ) ^ m)⁻¹)) = S := by
    refine Finset.sum_bij (fun r hr ↦ ZMod.unitOfCoprime r (Finset.mem_filter.mp hr).2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
      have hval := congrArg (fun u : (ZMod (p ^ l))ˣ ↦ (u : ZMod (p ^ l)).val) hab
      simp only [ZMod.coe_unitOfCoprime] at hval
      have ha_lt : a < p ^ l := by
        rcases eq_or_lt_of_le ha.1.2 with rfl | hlt
        · exfalso
          have hp_dvd : p ∣ p ^ l := dvd_pow_self p (by omega)
          exact hp.not_dvd_one (ha.2.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd hp_dvd)
        · exact hlt
      have hb_lt : b < p ^ l := by
        rcases eq_or_lt_of_le hb.1.2 with rfl | hlt
        · exfalso
          have hp_dvd : p ∣ p ^ l := dvd_pow_self p (by omega)
          exact hp.not_dvd_one (hb.2.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd hp_dvd)
        · exact hlt
      rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
    · intro x _
      have hxu : IsUnit ((x.val.val : ℕ) : ZMod (p ^ l)) := by
        rw [ZMod.natCast_zmod_val]
        exact x.isUnit
      refine ⟨x.val.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.le_of_lt x.val.val_lt⟩,
        (ZMod.isUnit_iff_coprime x.val.val (p ^ l)).mp hxu⟩, ?_⟩
      · by_contra h0
        have hv0 : x.val = 0 := (ZMod.val_eq_zero x.val).mp (by omega)
        have hcop0 := (ZMod.isUnit_iff_coprime x.val.val (p ^ l)).mp hxu
        rw [hv0, ZMod.val_zero, Nat.coprime_zero_left] at hcop0
        have : 5 ≤ p ^ l := le_trans hp5 (Nat.le_self_pow (by omega) p)
        omega
      · ext
        simp [ZMod.coe_unitOfCoprime]
    · intro r hr
      have hr_cop := (Finset.mem_filter.mp hr).2
      have hq := qModEq_inv_natCast_zpow_unit hr_cop m
      have h1 := isModIntegral_inv_natCast_zpow hr_cop m
      have h2 := Rat.isModIntegral_natCast (p ^ l)
        (((ZMod.unitOfCoprime r hr_cop : (ZMod (p ^ l))ˣ) ^ (-m) : (ZMod (p ^ l))ˣ) :
          ZMod (p ^ l)).val
      rw [(Rat.qModEq_iff_zmodOf_eq h1 h2).mp hq, Rat.zmodOf_natCast]
      exact ZMod.natCast_zmod_val _
  rw [hsum_eq_S]
  obtain ⟨g, hg2, hgp, hgn⟩ := exists_primitiveRoot_zmod_prime hp (by omega : 2 < p)
  have hg_cop : g.Coprime (p ^ l) :=
    ((hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega).symm).pow_right l
  let u : (ZMod (p ^ l))ˣ := ZMod.unitOfCoprime g hg_cop
  have hS_shift : S = (((u ^ (-m) : (ZMod (p ^ l))ˣ) : ZMod (p ^ l))) * S := by
    have hbij : S = ∑ x : (ZMod (p ^ l))ˣ,
        (((u * x) ^ (-m) : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)) :=
      (Equiv.sum_comp (Equiv.mulLeft u)
        (fun x : (ZMod (p ^ l))ˣ ↦ (((x ^ (-m) : (ZMod (p ^ l))ˣ) : ZMod (p ^ l))))).symm
    conv_lhs => rw [hbij]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [mul_zpow, Units.val_mul]
  have hS_mul : (((u ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)) - 1) * S = 0 := by
    have h1 := congrArg
      (fun z : ZMod (p ^ l) ↦ (((u ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l))) * z) hS_shift
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, one_mul] at h1
    rw [sub_mul, one_mul, h1, sub_self]
  have hunit : IsUnit (((u ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)) - 1) := by
    let : Fact p.Prime := ⟨hp⟩
    have hval_cast : ((((u ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)) - 1).val : ZMod (p ^ l)) =
        ((u ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)) - 1 := ZMod.natCast_zmod_val _
    rw [← hval_cast, ZMod.isUnit_iff_coprime]
    refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm.pow_right l
    let k : ℕ := (m % ((p - 1 : ℕ) : ℤ)).toNat
    have hp1_pos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by omega
    have hk_Z : (k : ℤ) = m % ((p - 1 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg m hp1_pos.ne')
    have hk_lt : k < p - 1 := by
      have hlt := Int.emod_lt_of_pos m hp1_pos
      exact_mod_cast hk_Z.symm ▸ hlt
    have hk_ne0 : k ≠ 0 := fun hk0 ↦ by
      have hmod0 : m % ((p - 1 : ℕ) : ℤ) = 0 := by
        rw [← hk_Z, hk0, Nat.cast_zero]
      exact hm (Int.dvd_of_emod_eq_zero hmod0)
    have hndvd_k : ¬ p - 1 ∣ k := fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hcast_eq : (ZMod.castHom (dvd_pow_self p (by omega : l ≠ 0)) (ZMod p))
        (((u ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)) - 1) = ((g ^ k - 1 : ℕ) : ZMod p) := by
      let f := ZMod.castHom (dvd_pow_self p (by omega : l ≠ 0)) (ZMod p)
      let ug : (ZMod p)ˣ := ZMod.unitOfCoprime g
        (hp.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega).symm
      have hf_u : Units.map f.toMonoidHom u = ug := by
        ext
        simp [f, u, ug, ZMod.coe_unitOfCoprime]
      rw [map_sub, map_one, show f (((u ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l))) =
        ((Units.map f.toMonoidHom (u ^ m) : (ZMod p)ˣ) : ZMod p) by rfl,
        map_zpow, hf_u]
      have hord : orderOf ug ∣ p - 1 := by
        have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
          rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
        exact hcard ▸ orderOf_dvd_natCard ug
      have hm_mod_k : m ≡ (k : ℤ) [ZMOD ((p - 1 : ℕ) : ℤ)] := by
        rw [Int.ModEq, hk_Z, Int.emod_emod]
      obtain ⟨q₀, hq₀⟩ := Int.modEq_iff_dvd.mp hm_mod_k
      have hupow : ug ^ m = ug ^ k := by
        have hm_eq : m = (k : ℤ) - ((p - 1 : ℕ) : ℤ) * q₀ := by linarith
        rw [hm_eq, zpow_sub, zpow_natCast, zpow_mul, zpow_natCast]
        have hug_p1 : ug ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
        rw [hug_p1, one_zpow, inv_one, mul_one]
      rw [hupow, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow,
        Nat.cast_sub (Nat.one_le_pow k g (by omega)), Nat.cast_one]
    have hval_mod : (((u ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)) - 1).val % p =
        (g ^ k - 1) % p := by
      have h1 : (((((u ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)) - 1).val : ℕ) : ZMod p) =
          ((g ^ k - 1 : ℕ) : ZMod p) := by
        rw [← hcast_eq, ZMod.castHom_apply, ZMod.cast_eq_val]
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mp h1
    have hmod_ne0 : (g ^ k - 1) % p ≠ 0 := fun h0 ↦ hgn k hndvd_k (Nat.dvd_of_mod_eq_zero h0)
    exact hmod_ne0 (by
      rw [← hval_mod]
      exact Nat.mod_eq_zero_of_dvd hdvd)
  exact hunit.mul_right_eq_zero.mp hS_mul

/-! ### 3. Lifting Relation (`eq:33`) and Prime-Power Reduction (`eq:41`, `eq:42`) -/

private lemma coprime_mul_prime_pow_add {p l a i : ℕ} (hp : p.Prime) (hl : 1 ≤ l) :
    (a * p ^ l + i).Coprime p ↔ i.Coprime p := by
  have hp_dvd : p ∣ a * p ^ l := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) a
  rw [Nat.coprime_comm, Nat.coprime_comm (n := i), hp.coprime_iff_not_dvd, hp.coprime_iff_not_dvd]
  exact ⟨fun h hd ↦ h (dvd_add hp_dvd hd), fun h hd ↦ h ((Nat.dvd_add_right hp_dvd).mp hd)⟩

private lemma qModEq_inv_pow_of_modEq {p l r₁ r₂ : ℕ} (hp : p.Prime) (hl : 1 ≤ l)
    (hr₁ : r₁.Coprime p) (hmod : r₁ ≡ r₂ [MOD p ^ l]) (m : ℤ) :
    Rat.QModEq (p ^ l) (((r₁ : ℚ) ^ m)⁻¹) (((r₂ : ℚ) ^ m)⁻¹) := by
  have hpl1 : 1 ≤ p ^ l := pow_pos hp.pos l
  have : NeZero (p ^ l) := ⟨by omega⟩
  have hr₂ : r₂.Coprime p := by
    refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    have hdvd_pl : p ∣ p ^ l := dvd_pow_self p (by omega)
    have hmod_p : r₁ % p = r₂ % p := hmod.of_dvd hdvd_pl
    have hp_r₁ : p ∣ r₁ := Nat.dvd_of_mod_eq_zero (hmod_p.trans (Nat.mod_eq_zero_of_dvd hdvd))
    exact hp.not_dvd_one (hr₁.gcd_eq_one ▸ Nat.dvd_gcd hp_r₁ dvd_rfl)
  have hu_eq :
      ZMod.unitOfCoprime r₁ (hr₁.pow_right l) = ZMod.unitOfCoprime r₂ (hr₂.pow_right l) := by
    ext
    simp only [ZMod.coe_unitOfCoprime]
    exact (ZMod.natCast_eq_natCast_iff r₁ r₂ (p ^ l)).mpr hmod
  exact (qModEq_inv_natCast_zpow_unit (hr₁.pow_right l) m).trans
    (hu_eq ▸ (qModEq_inv_natCast_zpow_unit (hr₂.pow_right l) m).symm)

private lemma sum_block_prime_pow_modEq_zero {p l : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 1 ≤ l) {m : ℤ} (hm : ¬ ((p - 1 : ℕ) : ℤ) ∣ m) (a : ℕ) :
    Rat.QModEq (p ^ l)
      (∑ b ∈ (Finset.Ico (a * p ^ l) ((a + 1) * p ^ l)).filter (fun r ↦ r.Coprime p),
        ((b : ℚ) ^ m)⁻¹) 0 := by
  have hshift : Rat.QModEq (p ^ l)
      (∑ b ∈ (Finset.Ico (a * p ^ l) ((a + 1) * p ^ l)).filter (fun r ↦ r.Coprime p),
        ((b : ℚ) ^ m)⁻¹)
      (∑ i ∈ (Finset.range (p ^ l)).filter (fun r ↦ r.Coprime p), ((i : ℚ) ^ m)⁻¹) := by
    refine (qModEq_sum_bij _ _ _ _ (fun i _ ↦ a * p ^ l + i) ?_ ?_ ?_ ?_).symm
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by nlinarith⟩, (coprime_mul_prime_pow_add hp hl).mpr hi.2⟩
    · intro i₁ _ i₂ _ hEq
      exact Nat.add_left_cancel hEq
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Ico] at hb
      have hsub_lt : b - a * p ^ l < p ^ l := by
        have h1 : (a + 1) * p ^ l = a * p ^ l + p ^ l := by ring
        omega
      refine ⟨b - a * p ^ l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsub_lt, ?_⟩,
        Nat.add_sub_of_le hb.1.1⟩
      have hcop := hb.2
      rw [← Nat.add_sub_of_le hb.1.1] at hcop
      exact (coprime_mul_prime_pow_add hp hl).mp hcop
    · intro i hi
      have hmod : i ≡ a * p ^ l + i [MOD p ^ l] := by
        rw [Nat.ModEq, Nat.mul_add_mod_self_right]
      exact qModEq_inv_pow_of_modEq hp hl (Finset.mem_filter.mp hi).2 hmod m
  have hrange_eq : (Finset.range (p ^ l)).filter (fun r ↦ r.Coprime p) =
      (Finset.Icc 1 (p ^ l / 1)).filter (fun r ↦ r.Coprime (p ^ l)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.div_one]
    constructor
    · rintro ⟨hr, hcop⟩
      have hr0 : r ≠ 0 := by rintro rfl; simp at hcop; omega
      exact ⟨⟨by omega, by omega⟩, hcop.pow_right l⟩
    · rintro ⟨⟨hr1, hr2⟩, hcop⟩
      have hr_ne : r ≠ p ^ l := by
        rintro rfl
        have hp_dvd : p ∣ p ^ l := dvd_pow_self p (by omega)
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd hp_dvd)
      exact ⟨by omega, hcop.coprime_dvd_right (dvd_pow_self p (by omega))⟩
  refine hshift.trans ?_
  rw [hrange_eq, ← recipPowerSum_def]
  exact recipPowerSum_one_prime_pow_modEq_zero hp hp5 hl hm

private lemma sum_range_mul_prime_pow_modEq_zero {p l : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 1 ≤ l) {m : ℤ} (hm : ¬ ((p - 1 : ℕ) : ℤ) ∣ m) (k : ℕ) :
    Rat.QModEq (p ^ l)
      (∑ b ∈ (Finset.range (k * p ^ l)).filter (fun r ↦ r.Coprime p), ((b : ℚ) ^ m)⁻¹) 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (Finset.range ((k + 1) * p ^ l)).filter (fun r ↦ r.Coprime p) =
        (Finset.range (k * p ^ l)).filter (fun r ↦ r.Coprime p) ∪
          (Finset.Ico (k * p ^ l) ((k + 1) * p ^ l)).filter (fun r ↦ r.Coprime p) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_union]
      have hpos : 0 < p ^ l := pow_pos hp.pos l
      constructor
      · rintro ⟨hr, hcop⟩
        by_cases hlt : r < k * p ^ l
        · exact Or.inl ⟨hlt, hcop⟩
        · exact Or.inr ⟨⟨by omega, hr⟩, hcop⟩
      · rintro (⟨hr, hcop⟩ | ⟨⟨_, hr⟩, hcop⟩)
        · exact ⟨by nlinarith, hcop⟩
        · exact ⟨hr, hcop⟩
    have hdisj : Disjoint
        ((Finset.range (k * p ^ l)).filter (fun r ↦ r.Coprime p))
        ((Finset.Ico (k * p ^ l) ((k + 1) * p ^ l)).filter (fun r ↦ r.Coprime p)) := by
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hr₁ hr₂
      omega
    rw [hsplit, Finset.sum_union hdisj]
    exact (ih.add (sum_block_prime_pow_modEq_zero hp hp5 hl hm k)).congr rfl (add_zero _)

/-- Lifting relation for truncated reciprocal power sums (`eq:33`):
for prime $p \ge 5$, $l \ge 1$, $e \in \{2, 3, 4, 6\}$, $c \ge 1$ with $\gcd(c, e) = 1$, and
$m \in \mathbb{Z}$ with $(p - 1) \nmid m$,
$$\sum_{\substack{r = 1 \\ p \nmid r}}^{\lfloor c p^l / e \rfloor} \frac{1}{r^m}
  \equiv J_e(c)^{m - 1} S_m(p^l) \pmod{p^l}.$$ -/
theorem recipPowerSum_mul_prime_pow_modEq {p l e c : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 1 ≤ l) (he : e ∈ ({2, 3, 4, 6} : Finset ℕ)) (hc1 : 1 ≤ c) (hce : c.Coprime e)
    {m : ℤ} (hm : ¬ ((p - 1 : ℕ) : ℤ) ∣ m) :
    Rat.QModEq (p ^ l)
      (∑ r ∈ (Finset.Icc 1 (c * p ^ l / e)).filter (fun r ↦ r.Coprime p), ((r : ℚ) ^ m)⁻¹)
      ((jacobiModSign e c : ℚ) ^ (m - 1) * recipPowerSum e m (p ^ l)) := by
  have he2 : 2 ≤ e := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  have hcop_pl_e : (p ^ l).Coprime e := (coprime_of_ge_five_of_mem hp hp5 he).pow_left l
  have hfilter_pl : ∀ S : Finset ℕ, S.filter (fun r ↦ r.Coprime p) =
      S.filter (fun r ↦ r.Coprime (p ^ l)) := fun S ↦ by
    ext r
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1, h.2.pow_right l⟩,
      fun h ↦ ⟨h.1, h.2.coprime_dvd_right (dvd_pow_self p (by omega))⟩⟩
  have htail_add : ∀ (e' k : ℕ), e' ∈ ({2, 3, 4, 6} : Finset ℕ) →
      Rat.QModEq (p ^ l)
        (∑ r ∈ (Finset.Icc 1 (k * p ^ l + p ^ l / e')).filter (fun r ↦ r.Coprime p),
          ((r : ℚ) ^ m)⁻¹)
        (recipPowerSum e' m (p ^ l)) := by
    intro e' k _
    have hsplit : (Finset.Icc 1 (k * p ^ l + p ^ l / e')).filter (fun r ↦ r.Coprime p) =
        (Finset.range (k * p ^ l)).filter (fun r ↦ r.Coprime p) ∪
          (Finset.Icc (k * p ^ l + 1) (k * p ^ l + p ^ l / e')).filter (fun r ↦ r.Coprime p) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Finset.mem_union]
      constructor
      · rintro ⟨⟨hr1, hr2⟩, hcop⟩
        by_cases hlt : r < k * p ^ l
        · exact Or.inl ⟨hlt, hcop⟩
        · have hne : r ≠ k * p ^ l := by
            rintro rfl
            have hp_dvd : p ∣ k * p ^ l := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) k
            exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd dvd_rfl)
          exact Or.inr ⟨⟨by omega, hr2⟩, hcop⟩
      · rintro (⟨hr, hcop⟩ | ⟨⟨hr1, hr2⟩, hcop⟩)
        · have hr0 : r ≠ 0 := by rintro rfl; simp at hcop; omega
          have hnonneg : 0 ≤ p ^ l / e' := Nat.zero_le _
          exact ⟨⟨by omega, by omega⟩, hcop⟩
        · exact ⟨⟨by omega, hr2⟩, hcop⟩
    have hdisj : Disjoint
        ((Finset.range (k * p ^ l)).filter (fun r ↦ r.Coprime p))
        ((Finset.Icc (k * p ^ l + 1) (k * p ^ l + p ^ l / e')).filter (fun r ↦ r.Coprime p)) := by
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hr₁ hr₂
      omega
    have htail_mod : Rat.QModEq (p ^ l)
        (∑ r ∈ (Finset.Icc (k * p ^ l + 1) (k * p ^ l + p ^ l / e')).filter (fun r ↦ r.Coprime p),
          ((r : ℚ) ^ m)⁻¹)
        (recipPowerSum e' m (p ^ l)) := by
      rw [recipPowerSum_def, ← hfilter_pl]
      refine (qModEq_sum_bij _ _ _ _ (fun i _ ↦ k * p ^ l + i) ?_ ?_ ?_ ?_).symm
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_Icc] at hi
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, (coprime_mul_prime_pow_add hp hl).mpr hi.2⟩
      · intro i₁ _ i₂ _ hEq
        exact Nat.add_left_cancel hEq
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_Icc] at hr
        refine ⟨r - k * p ^ l, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩,
          Nat.add_sub_of_le (by omega)⟩
        have hcop := hr.2
        rw [← Nat.add_sub_of_le (show k * p ^ l ≤ r by omega)] at hcop
        exact (coprime_mul_prime_pow_add hp hl).mp hcop
      · intro i hi
        have hmod : i ≡ k * p ^ l + i [MOD p ^ l] := by
          rw [Nat.ModEq, Nat.mul_add_mod_self_right]
        exact qModEq_inv_pow_of_modEq hp hl (Finset.mem_filter.mp hi).2 hmod m
    rw [hsplit, Finset.sum_union hdisj]
    exact ((sum_range_mul_prime_pow_modEq_zero hp hp5 hl hm k).add htail_mod).congr
      rfl (zero_add _)
  rcases emod_eq_one_or_sub_one_of_mem he hce with hmod1 | hmod_sub1
  · let k := c / e
    have hc_eq : c = e * k + 1 := by
      have hdiv := Nat.div_add_mod c e
      dsimp only [k]
      omega
    have hdiv_eq : c * p ^ l / e = k * p ^ l + p ^ l / e := by
      rw [hc_eq, Nat.add_mul, one_mul, mul_assoc, Nat.mul_add_div (by omega : 0 < e)]
    have hj_eq : jacobiModSign e c = 1 := by
      rw [jacobiModSign_def, ite_eq_left hmod1]
    rw [hdiv_eq, hj_eq, Int.cast_one, one_zpow, one_mul]
    exact htail_add e k he
  · by_cases hmod1' : c % e = 1
    · have he_eq2 : e = 2 := by omega
      subst he_eq2
      obtain ⟨k, rfl⟩ := Nat.odd_iff.mpr hmod1'
      have hdiv_eq : (2 * k + 1) * p ^ l / 2 = k * p ^ l + p ^ l / 2 := by
        rw [Nat.add_mul, one_mul, mul_assoc, Nat.mul_add_div (by decide : 0 < 2)]
      have hj_eq : jacobiModSign 2 (2 * k + 1) = 1 := by
        rw [jacobiModSign_def, ite_eq_left hmod1']
      rw [hdiv_eq, hj_eq, Int.cast_one, one_zpow, one_mul]
      exact htail_add 2 k he
    · have he3 : 3 ≤ e := by omega
      set q := c / e
      set k := q + 1
      have hk1 : 1 ≤ k := Nat.succ_pos q
      have hc_eq : c + 1 = e * k := by
        have hdiv : e * q + c % e = c := Nat.div_add_mod c e
        have hexp : e * k = e * q + e := by dsimp only [k]; ring
        omega
      have hq0_lt : p ^ l / e < p ^ l := Nat.div_lt_self (pow_pos hp.pos l) (by omega)
      have hs_pos : 1 ≤ p ^ l % e := by
        by_contra h0
        have hdvd : e ∣ p ^ l := Nat.dvd_of_mod_eq_zero (by omega)
        have h1 : e ∣ 1 := hcop_pl_e.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl
        have := Nat.le_of_dvd (by decide) h1
        omega
      have hs_lt : p ^ l % e < e := Nat.mod_lt (p ^ l) (by omega)
      set M := k * p ^ l
      set Q := p ^ l / e
      have hQM : Q < M :=
        lt_of_lt_of_le hq0_lt (by dsimp only [M]; exact Nat.le_mul_of_pos_left _ (by omega))
      have hdiv_eq : c * p ^ l / e = M - Q - 1 := by
        have hmul_eq : c * p ^ l = e * (M - Q - 1) + (e - p ^ l % e) := by
          have h1 : (c + 1) * p ^ l = e * M := by dsimp only [M]; rw [hc_eq, mul_assoc]
          have h2 : e * Q + p ^ l % e = p ^ l := Nat.div_add_mod (p ^ l) e
          have h3 : e * (M - Q - 1) + e * Q + e = e * M := by
            calc e * (M - Q - 1) + e * Q + e
                = e * ((M - Q - 1) + Q + 1) := by ring
              _ = e * M := by congr 1; omega
          have h4 : (c + 1) * p ^ l = c * p ^ l + p ^ l := by ring
          omega
        have hsub_e : e - p ^ l % e < e := Nat.sub_lt (by omega) hs_pos
        rw [hmul_eq, Nat.mul_add_div (by omega : 0 < e), Nat.div_eq_of_lt hsub_e, add_zero]
      rw [hdiv_eq]
      have hsub_lt : M - Q - 1 < M :=
        lt_of_lt_of_le (Nat.sub_lt (Nat.sub_pos_of_lt hQM) Nat.zero_lt_one) (Nat.sub_le M Q)
      have hsplit : (Finset.range M).filter (fun r ↦ r.Coprime p) =
          (Finset.Icc 1 (M - Q - 1)).filter (fun r ↦ r.Coprime p) ∪
            (Finset.Ico (M - Q) M).filter (fun r ↦ r.Coprime p) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_Ico,
          Finset.mem_union]
        constructor
        · rintro ⟨hr, hcop⟩
          have hr0 : r ≠ 0 := by rintro rfl; simp at hcop; omega
          by_cases hlt : r ≤ M - Q - 1
          · exact Or.inl ⟨⟨by omega, hlt⟩, hcop⟩
          · exact Or.inr ⟨⟨by omega, hr⟩, hcop⟩
        · rintro (⟨⟨_, hr2⟩, hcop⟩ | ⟨⟨_, hr2⟩, hcop⟩)
          · exact ⟨by omega, hcop⟩
          · exact ⟨hr2, hcop⟩
      have hdisj : Disjoint
          ((Finset.Icc 1 (M - Q - 1)).filter (fun r ↦ r.Coprime p))
          ((Finset.Ico (M - Q) M).filter (fun r ↦ r.Coprime p)) := by
        rw [Finset.disjoint_left]
        intro r hr₁ hr₂
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hr₁ hr₂
        omega
      have htot0 : Rat.QModEq (p ^ l)
          (∑ b ∈ (Finset.range M).filter (fun r ↦ r.Coprime p), ((b : ℚ) ^ m)⁻¹) 0 :=
        sum_range_mul_prime_pow_modEq_zero hp hp5 hl hm k
      rw [hsplit, Finset.sum_union hdisj] at htot0
      have hdvd_M : p ∣ M := by
        dsimp only [M]
        exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) k
      have hsub_cop_p : ∀ x ≤ M, x.Coprime p → (M - x).Coprime p := fun x hx hxc ↦ by
        refine (hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_).symm
        have hpx : p ∣ x := by
          have hM' : p ∣ M - x + x := by rwa [Nat.sub_add_cancel hx]
          exact (Nat.dvd_add_right hd).mp hM'
        exact hp.not_dvd_one (hxc.gcd_eq_one ▸ Nat.dvd_gcd hpx dvd_rfl)
      have htail_mod : Rat.QModEq (p ^ l)
          (∑ r ∈ (Finset.Ico (M - Q) M).filter (fun r ↦ r.Coprime p), ((r : ℚ) ^ m)⁻¹)
          ((-1 : ℚ) ^ m * recipPowerSum e m (p ^ l)) := by
        rw [recipPowerSum_def, ← hfilter_pl, Finset.mul_sum]
        refine (qModEq_sum_bij _ _ _ _ (fun i _ ↦ M - i) ?_ ?_ ?_ ?_).symm
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
          exact ⟨⟨by omega, by omega⟩, hsub_cop_p i (by omega) hi.2⟩
        · intro i₁ hi₁ i₂ hi₂ hEq
          simp only [Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂
          omega
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hr ⊢
          exact ⟨M - r, ⟨⟨by omega, by omega⟩, hsub_cop_p r (by omega) hr.2⟩,
            Nat.sub_sub_self (by omega : r ≤ M)⟩
        · intro i hi
          have : NeZero (p ^ l) := ⟨by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Icc] at hi
          have hr_cop := hi.2
          have hle_i : i ≤ M := by omega
          have hsub_cop : (M - i).Coprime p := hsub_cop_p i hle_i hr_cop
          have hunit_base :
              ZMod.unitOfCoprime (M - i) (hsub_cop.pow_right l) =
                (-1 : (ZMod (p ^ l))ˣ) * ZMod.unitOfCoprime i (hr_cop.pow_right l) := by
            ext
            simp only [ZMod.coe_unitOfCoprime, Units.val_neg, Nat.cast_sub hle_i, neg_one_mul]
            have hM_zero : (M : ZMod (p ^ l)) = 0 := by
              dsimp only [M]
              rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
            rw [hM_zero, zero_sub]
          have hunit_rel :
              ZMod.unitOfCoprime (M - i) (hsub_cop.pow_right l) ^ (-m) =
                (-1 : (ZMod (p ^ l))ˣ) ^ m *
                  ZMod.unitOfCoprime i (hr_cop.pow_right l) ^ (-m) := by
            have hneg1_inv : (-1 : (ZMod (p ^ l))ˣ)⁻¹ = -1 :=
              inv_eq_of_mul_eq_one_right (by simp)
            have hneg1_pow_neg : (-1 : (ZMod (p ^ l))ˣ) ^ (-m) = (-1 : (ZMod (p ^ l))ˣ) ^ m := by
              rcases Int.even_or_odd m with hev | hodd
              · rw [hev.neg.neg_one_zpow, hev.neg_one_zpow]
              · rw [hodd.neg.neg_one_zpow, hodd.neg_one_zpow]
            rw [hunit_base, mul_zpow, hneg1_pow_neg]
          have hq_u₁ := qModEq_inv_natCast_zpow_unit (hsub_cop.pow_right l) m
          have hq_u₂ := qModEq_inv_natCast_zpow_unit (hr_cop.pow_right l) m
          have hneg1_int : Rat.IsModIntegral (p ^ l) ((-1 : ℚ) ^ m) := by
            rcases Int.even_or_odd m with hev | hodd
            · rw [hev.neg_one_zpow]; exact Rat.isModIntegral_one _
            · rw [hodd.neg_one_zpow]; exact (Rat.isModIntegral_one _).neg
          have hu2_val_int : Rat.IsModIntegral (p ^ l)
              ((((ZMod.unitOfCoprime i (hr_cop.pow_right l) : (ZMod (p ^ l))ˣ) ^ (-m) :
                (ZMod (p ^ l))ˣ) : ZMod (p ^ l)).val : ℚ) :=
            Rat.isModIntegral_natCast (p ^ l) _
          have hneg1_q : Rat.QModEq (p ^ l) ((-1 : ℚ) ^ m)
              ((((-1 : (ZMod (p ^ l))ˣ) ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)).val : ℚ) := by
            have hpl5 : 5 ≤ p ^ l := le_trans hp5 (Nat.le_self_pow (by omega) p)
            have : Fact (1 < p ^ l) := ⟨by omega⟩
            have h10 : (1 : ZMod (p ^ l)) ≠ 0 := fun h10 ↦ by
              have hv := congrArg ZMod.val h10
              rw [ZMod.val_one, ZMod.val_zero] at hv
              exact Nat.one_ne_zero hv
            rcases Int.even_or_odd m with hev | hodd
            · rw [hev.neg_one_zpow, hev.neg_one_zpow, Units.val_one, ZMod.val_one]
              exact Rat.QModEq.refl (p ^ l) 1
            · rw [hodd.neg_one_zpow, hodd.neg_one_zpow, Units.val_neg, Units.val_one, ZMod.neg_val,
                ZMod.val_one, ite_eq_right h10]
              rw [show (-1 : ℚ) = ((-1 : ℤ) : ℚ) by rfl,
                show ((p ^ l - 1 : ℕ) : ℚ) = (((p ^ l - 1 : ℕ) : ℤ) : ℚ) by rfl,
                Rat.qModEq_intCast_iff, Int.modEq_iff_dvd]
              refine ⟨1, ?_⟩
              have : 1 ≤ p ^ l := by omega
              omega
          have hq_pair : Rat.QModEq (p ^ l)
              (((((-1 : (ZMod (p ^ l))ˣ) ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)).val : ℚ) *
                ((((ZMod.unitOfCoprime i (hr_cop.pow_right l) : (ZMod (p ^ l))ˣ) ^ (-m) :
                  (ZMod (p ^ l))ˣ) : ZMod (p ^ l)).val : ℚ))
              ((((ZMod.unitOfCoprime (M - i) (hsub_cop.pow_right l) :
                (ZMod (p ^ l))ˣ) ^ (-m) : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)).val : ℚ) := by
            have hzv : ((((-1 : (ZMod (p ^ l))ˣ) ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)) *
                (((ZMod.unitOfCoprime i (hr_cop.pow_right l) : (ZMod (p ^ l))ˣ) ^ (-m) :
                  (ZMod (p ^ l))ˣ) : ZMod (p ^ l))).val =
                (((((-1 : (ZMod (p ^ l))ˣ) ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)).val) *
                  (((ZMod.unitOfCoprime i (hr_cop.pow_right l) : (ZMod (p ^ l))ˣ) ^ (-m) :
                    (ZMod (p ^ l))ˣ) : ZMod (p ^ l)).val) % (p ^ l) := ZMod.val_mul _ _
            rw [← Units.val_mul] at hzv
            rw [← hunit_rel] at hzv
            have hmod_v : (((ZMod.unitOfCoprime (M - i) (hsub_cop.pow_right l) :
                (ZMod (p ^ l))ˣ) ^ (-m) : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)).val ≡
                (((((-1 : (ZMod (p ^ l))ˣ) ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)).val) *
                  (((ZMod.unitOfCoprime i (hr_cop.pow_right l) : (ZMod (p ^ l))ˣ) ^ (-m) :
                    (ZMod (p ^ l))ˣ) : ZMod (p ^ l)).val) [MOD p ^ l] := by
              rw [Nat.ModEq, hzv, Nat.mod_mod]
            have hq_int : Rat.QModEq (p ^ l)
                (((((((-1 : (ZMod (p ^ l))ˣ) ^ m : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)).val) *
                  (((ZMod.unitOfCoprime i (hr_cop.pow_right l) : (ZMod (p ^ l))ˣ) ^ (-m) :
                    (ZMod (p ^ l))ˣ) : ZMod (p ^ l)).val : ℕ) : ℤ) : ℚ)
                ((((((ZMod.unitOfCoprime (M - i) (hsub_cop.pow_right l) :
                  (ZMod (p ^ l))ˣ) ^ (-m) : (ZMod (p ^ l))ˣ) : ZMod (p ^ l)).val : ℕ) : ℤ) : ℚ) :=
              Rat.qModEq_intCast_iff.mpr (by exact_mod_cast hmod_v.symm)
            simpa using hq_int
          have hmul_q := (hneg1_q.mul hneg1_int hu2_val_int hq_u₂).trans hq_pair
          exact hmul_q.trans hq_u₁.symm
      have hj_eq : jacobiModSign e c = -1 := by
        rw [jacobiModSign_def, ite_eq_right hmod1', ite_eq_left hmod_sub1]
      rw [hj_eq, Int.cast_neg, Int.cast_one]
      have hneg_tot := htot0.sub htail_mod
      refine hneg_tot.congr (by ring) ?_
      have hpow : (-1 : ℚ) ^ (m - 1) = -((-1 : ℚ) ^ m) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_rhs => rw [hm_eq, zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_one]
        ring
      rw [hpow]
      ring

/-- Prime-power lifting specialization (`eq:41`): when $p \ge 5$ is prime, $l \ge 1$ with
$p^l \parallel n$, $\gcd(n, 6) = 1$, $e \in \{2, 3, 4, 6\}$, odd $m \ge 3$ with
$m \le \varphi(p^l) - l$ and $m \not\equiv 1 \pmod{p - 1}$, and $h \in \mathbb{N}$,
$$\sum_{\substack{r = 1 \\ p \nmid r}}^{\lfloor n / e \rfloor} \frac{1}{r^m} \equiv
  \frac{B_{\varphi(p^l) - m + 1}(1/e)}{\varphi(p^l) - m + 1} -
  \frac{B_{\varphi(p^{l+h}) - m + 1}}{\varphi(p^{l+h}) - m + 1} \pmod{p^l}.$$ -/
theorem recipPowerSum_not_prime_dvd_modEq {n p l e m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 1 ≤ l) (hpl_dvd : p ^ l ∣ n) (hpl_ndvd : ¬ p ^ (l + 1) ∣ n) (hn6 : n.Coprime 6)
    (he : e ∈ ({2, 3, 4, 6} : Finset ℕ)) (hm3 : 3 ≤ m) (hm_odd : Odd m)
    (hm_le : m ≤ (p ^ l).totient - l) (hm_mod : ¬ p - 1 ∣ m - 1) (h : ℕ) :
    Rat.QModEq (p ^ l)
      (∑ r ∈ (Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime p), ((r : ℚ) ^ m)⁻¹)
      ((Polynomial.bernoulli ((p ^ l).totient - m + 1)).eval (1 / (e : ℚ)) /
          (((p ^ l).totient - m + 1 : ℕ) : ℚ) -
        bernoulli ((p ^ (l + h)).totient - m + 1) /
          (((p ^ (l + h)).totient - m + 1 : ℕ) : ℚ)) := by
  obtain ⟨c, hc⟩ := hpl_dvd
  have hc1 : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hc
    exact hpl_ndvd (hc ▸ dvd_zero _)
  have hpc : ¬ p ∣ c := fun hd ↦ hpl_ndvd (hc ▸ (pow_succ p l ▸ mul_dvd_mul_left (p ^ l) hd))
  have hc6 : c.Coprime 6 := hn6.coprime_dvd_left ⟨p ^ l, by rw [hc, mul_comm]⟩
  have hce : c.Coprime e := coprime_of_coprime_six he hc6
  have hp1_ndvd : ¬ ((p - 1 : ℕ) : ℤ) ∣ (m : ℤ) := by
    intro hd
    have hnat : p - 1 ∣ m := Int.natCast_dvd_natCast.mp hd
    rcases hm_odd with ⟨b, hb⟩
    have hp_even : Even (p - 1) := by
      rcases hp.odd_of_ne_two (by omega) with ⟨a, ha⟩
      exact ⟨a, by omega⟩
    rcases hp_even with ⟨a, ha⟩
    obtain ⟨q, hq⟩ := hnat
    let aq := a * q
    have hm_even : m = 2 * aq := by dsimp only [aq]; rw [hq, ha]; ring
    omega
  have hlift := recipPowerSum_mul_prime_pow_modEq hp hp5 hl he hc1 hce hp1_ndvd
  have hber := recipPowerSum_prime_pow_odd_modEq_bernoulli_sub hp hp5 hl he hm3 hm_odd hm_le
    hm_mod h
  have hn_eq : n = c * p ^ l := by rw [hc, mul_comm]
  rw [hn_eq]
  have hj_pow : (jacobiModSign e c : ℚ) ^ ((m : ℤ) - 1) = 1 := by
    have hm1_even : Even (m - 1) := by rcases hm_odd with ⟨b, hb⟩; exact ⟨b, by omega⟩
    have hm1Z : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
    rw [hm1Z, zpow_natCast]
    rcases emod_eq_one_or_sub_one_of_mem he hce with h1 | hsub1
    · have hj1 : jacobiModSign e c = 1 := by rw [jacobiModSign_def, ite_eq_left h1]
      rw [hj1, Int.cast_one, one_pow]
    · by_cases h1 : c % e = 1
      · have hj1 : jacobiModSign e c = 1 := by rw [jacobiModSign_def, ite_eq_left h1]
        rw [hj1, Int.cast_one, one_pow]
      · have hj_neg : jacobiModSign e c = -1 := by
          rw [jacobiModSign_def, ite_eq_right h1, ite_eq_left hsub1]
        rw [hj_neg, Int.cast_neg, Int.cast_one, hm1_even.neg_one_pow]
  rw [hj_pow, one_mul] at hlift
  simpa only [zpow_natCast] using hlift.trans hber

private lemma prime_ge_five_of_mem_primeFactors {n p : ℕ} (hn6 : n.Coprime 6)
    (hp_mem : p ∈ n.primeFactors) : 5 ≤ p := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hp2 : p ≠ 2 := fun h2 ↦
    (by decide : ¬ (2 : ℕ).Coprime 6) (hn6.coprime_dvd_left (h2 ▸ hpdvd))
  have hp3 : p ≠ 3 := fun h3 ↦
    (by decide : ¬ (3 : ℕ).Coprime 6) (hn6.coprime_dvd_left (h3 ▸ hpdvd))
  rcases lt_or_eq_of_le hp.two_le with h3 | rfl
  · rcases lt_or_eq_of_le (Nat.succ_le_of_lt h3) with h4 | rfl
    · rcases lt_or_eq_of_le (Nat.succ_le_of_lt h4) with h5 | rfl
      · exact h5
      · contradiction
    · exact absurd rfl hp3
  · exact absurd rfl hp2

private lemma coprime_iff_forall_primeFactors {r n : ℕ} (hn0 : n ≠ 0) :
    r.Coprime n ↔ ∀ q ∈ n.primeFactors, ¬ q ∣ r := by
  constructor
  · intro hcop q hq hdvd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    exact hq_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd (Nat.dvd_of_mem_primeFactors hq))
  · intro hforall
    refine Nat.coprime_of_dvd fun q hq hqr hqn ↦ ?_
    exact hforall q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩) hqr

/-! ### 4. Inclusion-Exclusion Reduction (`eq:42`), Index Shifting (`eq:44`–`(45')`),
and Main Theorem 1.3 (`eq:5`) -/

private lemma recipPowerSum_filter_erase_modEq {p l e m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 1 ≤ l) (he : e ∈ ({2, 3, 4, 6} : Finset ℕ)) (hm3 : 3 ≤ m) (hm_odd : Odd m)
    (hm_le : m ≤ (p ^ l).totient - l) (hm_mod : ¬ p - 1 ∣ m - 1) (h : ℕ) (S : Finset ℕ) :
    ∀ {n : ℕ}, p ^ l ∣ n → ¬ p ^ (l + 1) ∣ n → n.Coprime 6 → S ⊆ n.primeFactors.erase p →
      Rat.QModEq (p ^ l)
        (∑ r ∈ (Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime p ∧ ∀ q ∈ S, ¬ q ∣ r),
          ((r : ℚ) ^ m)⁻¹)
        ((∏ q ∈ S, (1 - ((q : ℚ) ^ m)⁻¹)) *
          ((Polynomial.bernoulli ((p ^ l).totient - m + 1)).eval (1 / (e : ℚ)) /
              (((p ^ l).totient - m + 1 : ℕ) : ℚ) -
            bernoulli ((p ^ (l + h)).totient - m + 1) /
              (((p ^ (l + h)).totient - m + 1 : ℕ) : ℚ))) := by
  induction S using Finset.induction_on with
  | empty =>
    intro n hpl_dvd hpl_ndvd hn6 _
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
      Finset.prod_empty, one_mul]
    exact recipPowerSum_not_prime_dvd_modEq hp hp5 hl hpl_dvd hpl_ndvd hn6 he hm3 hm_odd hm_le
      hm_mod h
  | @insert a S ha_not ih =>
    intro n hpl_dvd hpl_ndvd hn6 hsub
    have ha_mem : a ∈ n.primeFactors.erase p := hsub (Finset.mem_insert_self a S)
    have hS_sub : S ⊆ n.primeFactors.erase p := fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)
    rw [Finset.mem_erase] at ha_mem
    obtain ⟨hap, ha_pf⟩ := ha_mem
    have ha_prime : a.Prime := Nat.prime_of_mem_primeFactors ha_pf
    have ha_dvd : a ∣ n := Nat.dvd_of_mem_primeFactors ha_pf
    have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp ha_pf).2.2
    have ha_cop_p : a.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr fun hd ↦
        hap ((Nat.dvd_prime ha_prime).mp hd |>.resolve_left hp.ne_one).symm).symm
    have ha_cop_pl : a.Coprime (p ^ l) := ha_cop_p.pow_right l
    have he_pos : 0 < e := by
      rcases Finset.mem_insert.mp he with rfl | he
      · decide
      rcases Finset.mem_insert.mp he with rfl | he
      · decide
      rcases Finset.mem_insert.mp he with rfl | he
      · decide
      · rw [Finset.mem_singleton] at he; omega
    let C := (Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime p ∧ ∀ q ∈ S, ¬ q ∣ r)
    let A := (Finset.Icc 1 (n / e)).filter (fun r ↦ r.Coprime p ∧ ∀ q ∈ insert a S, ¬ q ∣ r)
    let B := (Finset.Icc 1 (n / e)).filter (fun r ↦ a ∣ r ∧ r.Coprime p ∧ ∀ q ∈ S, ¬ q ∣ r)
    have hunion : C = A ∪ B := by
      ext r
      simp only [C, A, B, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
        forall_eq_or_imp]
      tauto
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro r hrA hrB
      simp only [A, B, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp] at hrA hrB
      exact hrA.2.2.1 hrB.2.1
    let D := (Finset.Icc 1 ((n / a) / e)).filter (fun u ↦ u.Coprime p ∧ ∀ q ∈ S, ¬ q ∣ u)
    have hB_eq : ∑ r ∈ B, ((r : ℚ) ^ m)⁻¹ = ((a : ℚ) ^ m)⁻¹ * ∑ u ∈ D, ((u : ℚ) ^ m)⁻¹ := by
      rw [Finset.mul_sum]
      refine (Finset.sum_bij (fun u _ ↦ a * u) ?_ ?_ ?_ ?_).symm
      · intro u hu
        simp only [D, B, Finset.mem_filter, Finset.mem_Icc] at hu ⊢
        have hau_le : a * u ≤ n / e := by
          have hdiv : (n / a) / e = (n / e) / a := by
            rw [Nat.div_div_eq_div_mul, mul_comm a e, ← Nat.div_div_eq_div_mul]
          rw [hdiv] at hu
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le ha_prime.pos).mp hu.1.2
        refine ⟨⟨Nat.mul_pos ha_prime.pos hu.1.1, hau_le⟩, dvd_mul_right a u,
          ha_cop_p.mul_left hu.2.1, fun q hq hqdvd ↦ ?_⟩
        have hq_mem : q ∈ n.primeFactors.erase p := hS_sub hq
        rw [Finset.mem_erase] at hq_mem
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.2
        have hqa : q ≠ a := fun h ↦ ha_not (h ▸ hq)
        rcases hq_prime.dvd_mul.mp hqdvd with hqa_dvd | hqu_dvd
        · exact hqa ((Nat.dvd_prime ha_prime).mp hqa_dvd |>.resolve_left hq_prime.ne_one)
        · exact hu.2.2 q hq hqu_dvd
      · intro u₁ _ u₂ _ hEq
        exact mul_left_cancel₀ ha_prime.ne_zero hEq
      · intro r hr
        simp only [B, D, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
        obtain ⟨u, rfl⟩ := hr.2.1
        have hu1 : 1 ≤ u := by
          by_contra h0
          have hu0 : u = 0 := by omega
          rw [hu0, mul_zero] at hr
          omega
        have hu_le : u ≤ (n / a) / e := by
          have hdiv : (n / a) / e = (n / e) / a := by
            rw [Nat.div_div_eq_div_mul, mul_comm a e, ← Nat.div_div_eq_div_mul]
          rw [hdiv]
          exact (Nat.le_div_iff_mul_le ha_prime.pos).mpr (by rw [mul_comm]; exact hr.1.2)
        refine ⟨u, ⟨⟨hu1, hu_le⟩, Nat.coprime_mul_iff_left.mp hr.2.2.1 |>.2,
          fun q hq hqu ↦ hr.2.2.2 q hq (dvd_mul_of_dvd_right hqu a)⟩, rfl⟩
      · intro u _
        push_cast
        rw [mul_pow, mul_inv]
    have hna_pl : p ^ l ∣ n / a :=
      ha_cop_pl.symm.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' ha_dvd])
    have hna_ndvd : ¬ p ^ (l + 1) ∣ n / a := fun hd ↦
      hpl_ndvd (Nat.mul_div_cancel' ha_dvd ▸ dvd_mul_of_dvd_right hd a)
    have hna_cop6 : (n / a).Coprime 6 := hn6.coprime_dvd_left (Nat.div_dvd_of_dvd ha_dvd)
    have hna_sub : S ⊆ (n / a).primeFactors.erase p := by
      intro q hq
      have hq_mem := hS_sub hq
      rw [Finset.mem_erase] at hq_mem ⊢
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.2
      have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem.2
      have hqa : q ≠ a := fun h ↦ ha_not (h ▸ hq)
      have hq_cop_a : q.Coprime a :=
        hq_prime.coprime_iff_not_dvd.mpr fun hd ↦
          hqa ((Nat.dvd_prime ha_prime).mp hd |>.resolve_left hq_prime.ne_one)
      have hq_dvd_na : q ∣ n / a :=
        hq_cop_a.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' ha_dvd])
      have hna0 : n / a ≠ 0 := fun h0 ↦ hn0 (by rw [← Nat.mul_div_cancel' ha_dvd, h0, mul_zero])
      exact ⟨hq_mem.1, Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_na, hna0⟩⟩
    have hC_mod := ih hpl_dvd hpl_ndvd hn6 hS_sub
    have hD_mod := ih hna_pl hna_ndvd hna_cop6 hna_sub
    have ha_inv_int : Rat.IsModIntegral (p ^ l) (((a : ℚ) ^ m)⁻¹) := by
      simpa [zpow_natCast] using isModIntegral_inv_natCast_zpow ha_cop_pl (m : ℤ)
    have hB_mod := (hD_mod.mul_left ha_inv_int).congr hB_eq.symm rfl
    have hA_eq : ∑ r ∈ A, ((r : ℚ) ^ m)⁻¹ =
        (∑ r ∈ C, ((r : ℚ) ^ m)⁻¹) - ∑ r ∈ B, ((r : ℚ) ^ m)⁻¹ := by
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_right]
    rw [hA_eq, Finset.prod_insert ha_not]
    refine (hC_mod.sub hB_mod).congr rfl ?_
    ring

private lemma primeFactor_factorization_props {n p l : ℕ} (hn : 1 < n) (hn6 : n.Coprime 6)
    (hp_mem : p ∈ n.primeFactors) (hl_eq : l = n.factorization p) :
    p.Prime ∧ 5 ≤ p ∧ 1 ≤ l ∧ p ^ l ∣ n ∧ (p ^ l).totient ∣ n.totient ∧
      (p ^ l).totient ≤ n.totient := by
  subst hl_eq
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp5 : 5 ≤ p := prime_ge_five_of_mem_primeFactors hn6 hp_mem
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hl : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hpdvd
  have hpl_dvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
  have htot_dvd : (p ^ (n.factorization p)).totient ∣ n.totient := Nat.totient_dvd_of_dvd hpl_dvd
  have htot_le : (p ^ (n.factorization p)).totient ≤ n.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) htot_dvd
  exact ⟨hp, hp5, hl, hpl_dvd, htot_dvd, htot_le⟩

/-- Inclusion-exclusion reduction of `recipPowerSum e m n` modulo $p^l$ (`eq:42`):
for $n > 1$ with $\gcd(n, 6) = 1$, $p \in n.\text{primeFactors}$ with $l = n.\text{factorization}\ p
\ge 1$, $e \in \{2, 3, 4, 6\}$, odd $m \ge 3$ with $m \le \varphi(p^l) - l$ and
$m \not\equiv 1 \pmod{p - 1}$, and any $h \in \mathbb{N}$,
$$S_m(n) \equiv n^{\varphi(n) - m} \varphi_1^{(m - \varphi(n))}(n)
  \left(\frac{B_{\varphi(p^l) - m + 1}(1/e)}{\varphi(p^l) - m + 1} -
    \frac{B_{\varphi(p^{l+h}) - m + 1}}{\varphi(p^{l+h}) - m + 1}\right) \pmod{p^l}.$$ -/
theorem recipPowerSum_modEq_prime_pow {n p e m : ℕ} (hn : 1 < n) (hn6 : n.Coprime 6)
    (hp_mem : p ∈ n.primeFactors) (he : e ∈ ({2, 3, 4, 6} : Finset ℕ)) (hm3 : 3 ≤ m)
    (hm_odd : Odd m)
    (hm_le : m ≤ (p ^ (n.factorization p)).totient - n.factorization p)
    (hm_mod : ¬ p - 1 ∣ m - 1) (h : ℕ) :
    let l := n.factorization p
    Rat.QModEq (p ^ l) (recipPowerSum e m n)
      ((n : ℚ) ^ (n.totient - m) *
        genTotient (fun _ ↦ 1) ((m : ℤ) - (n.totient : ℤ)) n *
        ((Polynomial.bernoulli ((p ^ l).totient - m + 1)).eval (1 / (e : ℚ)) /
            (((p ^ l).totient - m + 1 : ℕ) : ℚ) -
          bernoulli ((p ^ (l + h)).totient - m + 1) /
            (((p ^ (l + h)).totient - m + 1 : ℕ) : ℚ))) := by
  dsimp only
  set l := n.factorization p
  obtain ⟨hp, hp5, hl, hpl_dvd, htot_dvd, htot_le⟩ :=
    primeFactor_factorization_props (l := l) hn hn6 hp_mem rfl
  have hpl_ndvd : ¬ p ^ (l + 1) ∣ n := fun hd ↦ by
    have hle := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega)).mp hd
    rw [← Nat.factorization_def n hp] at hle
    omega
  have hsum_eq : recipPowerSum e m n =
      ∑ r ∈ (Finset.Icc 1 (n / e)).filter
        (fun r ↦ r.Coprime p ∧ ∀ q ∈ n.primeFactors.erase p, ¬ q ∣ r), ((r : ℚ) ^ m)⁻¹ := by
    rw [recipPowerSum_def]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_erase,
      coprime_iff_forall_primeFactors (by omega : n ≠ 0)]
    constructor
    · rintro ⟨hr, hforall⟩
      refine ⟨hr, ?_, fun q ⟨_, hq⟩ ↦ hforall q hq⟩
      exact (hp.coprime_iff_not_dvd.mpr (hforall p hp_mem)).symm
    · rintro ⟨hr, hcop_p, herase⟩
      refine ⟨hr, fun q hq ↦ ?_⟩
      by_cases hqp : q = p
      · subst hqp
        exact fun hd ↦ hp.not_dvd_one (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
      · exact herase q ⟨hqp, hq⟩
  have hfilt := recipPowerSum_filter_erase_modEq hp hp5 hl he hm3 hm_odd hm_le hm_mod h
    (n.primeFactors.erase p) hpl_dvd hpl_ndvd hn6 (Finset.Subset.refl _)
  rw [hsum_eq]
  set B_diff : ℚ :=
    (Polynomial.bernoulli ((p ^ l).totient - m + 1)).eval (1 / (e : ℚ)) /
        (((p ^ l).totient - m + 1 : ℕ) : ℚ) -
      bernoulli ((p ^ (l + h)).totient - m + 1) /
        (((p ^ (l + h)).totient - m + 1 : ℕ) : ℚ)
  have hB_int : Rat.IsModIntegral (p ^ l) B_diff := by
    have h32 := recipPowerSum_prime_pow_odd_modEq_bernoulli_sub hp hp5 hl he hm3 hm_odd hm_le
      hm_mod h
    exact h32.isModIntegral_right (isModIntegral_recipPowerSum e m dvd_rfl)
  have hl_le_diff : l ≤ n.totient - m := by omega
  have hq_cop_of : ∀ q ∈ n.primeFactors.erase p, q.Coprime (p ^ l) := fun q hq ↦ by
    rw [Finset.mem_erase] at hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq.2
    exact ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hq.1 (((Nat.dvd_prime hq_prime).mp hd
      |>.resolve_left hp.ne_one).symm)).symm).pow_right l
  have hq_inv_of : ∀ q ∈ n.primeFactors.erase p, Rat.IsModIntegral (p ^ l) (((q : ℚ) ^ m)⁻¹) :=
    fun q hq ↦ by
      simpa [zpow_natCast] using isModIntegral_inv_natCast_zpow (hq_cop_of q hq) (m : ℤ)
  have hprod_erase : Rat.QModEq (p ^ l)
      (∏ q ∈ n.primeFactors.erase p, (1 - ((q : ℚ) ^ m)⁻¹))
      (∏ q ∈ n.primeFactors.erase p, (1 - (q : ℚ) ^ (n.totient - m))) := by
    refine Rat.QModEq.prod (n.primeFactors.erase p)
      (fun q hq ↦ (Rat.isModIntegral_one (p ^ l)).sub (hq_inv_of q hq)) (fun q hq ↦ ?_)
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2
    have hq_tot : q ^ n.totient ≡ 1 [MOD p ^ l] := by
      obtain ⟨c, hc⟩ := htot_dvd
      rw [hc, pow_mul]
      simpa only [one_pow] using (Nat.ModEq.pow_totient (hq_cop_of q hq)).pow c
    have hq_totQ : Rat.QModEq (p ^ l) ((q : ℚ) ^ n.totient) 1 := by
      have hqZ : Rat.QModEq (p ^ l) (((q ^ n.totient : ℕ) : ℤ) : ℚ) ((1 : ℤ) : ℚ) :=
        Rat.qModEq_intCast_iff.mpr (by exact_mod_cast hq_tot)
      simpa using hqZ
    have hq_pow_mod : Rat.QModEq (p ^ l) (((q : ℚ) ^ m)⁻¹) ((q : ℚ) ^ (n.totient - m)) := by
      have hmul := Rat.QModEq.mul_left (hq_inv_of q hq) hq_totQ
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
      have hsub_add : (n.totient - m) + m = n.totient := by omega
      have hL : ((q : ℚ) ^ m)⁻¹ * (q : ℚ) ^ n.totient = (q : ℚ) ^ (n.totient - m) := by
        rw [← hsub_add, pow_add]
        field_simp [pow_ne_zero m hq0]
        rw [Nat.add_sub_cancel]
      rw [hL, mul_one] at hmul
      exact hmul.symm
    exact (Rat.QModEq.refl (p ^ l) 1).sub hq_pow_mod
  have hp_fac : Rat.QModEq (p ^ l) 1 (1 - (p : ℚ) ^ (n.totient - m)) := by
    have hdvd : p ^ l ∣ p ^ (n.totient - m) := Nat.pow_dvd_pow p hl_le_diff
    have h0 : Rat.QModEq (p ^ l) ((p : ℚ) ^ (n.totient - m)) 0 := by
      have hZ : Rat.QModEq (p ^ l) (((p ^ (n.totient - m) : ℕ) : ℤ) : ℚ) ((0 : ℤ) : ℚ) :=
        Rat.qModEq_intCast_iff.mpr
          (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hdvd))
      simpa using hZ
    exact (((Rat.QModEq.refl (p ^ l) 1).sub h0).symm).congr (sub_zero _) rfl
  have hprod_rhs_int : Rat.IsModIntegral (p ^ l)
      (∏ q ∈ n.primeFactors.erase p, (1 - (q : ℚ) ^ (n.totient - m))) := by
    induction (n.primeFactors.erase p) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact ((Rat.isModIntegral_one (p ^ l)).sub
        ((Rat.isModIntegral_natCast (p ^ l) a).pow _)).mul ih
  have hprod_all : Rat.QModEq (p ^ l)
      (∏ q ∈ n.primeFactors.erase p, (1 - ((q : ℚ) ^ m)⁻¹))
      (∏ q ∈ n.primeFactors, (1 - (q : ℚ) ^ (n.totient - m))) := by
    have hmul := hp_fac.mul (Rat.isModIntegral_one (p ^ l)) hprod_rhs_int hprod_erase
    rw [one_mul, Finset.mul_prod_erase n.primeFactors
      (fun q ↦ 1 - (q : ℚ) ^ (n.totient - m)) hp_mem] at hmul
    exact hmul
  have hgen_eq : (∏ q ∈ n.primeFactors, (1 - (q : ℚ) ^ (n.totient - m))) =
      (n : ℚ) ^ (n.totient - m) * genTotient (fun _ ↦ 1) ((m : ℤ) - (n.totient : ℤ)) n := by
    have h1 := pow_mul_genTotient_one (k := ((n.totient - m : ℕ) : ℤ)) (by omega : n ≠ 0)
    have hneg : -((n.totient - m : ℕ) : ℤ) = (m : ℤ) - (n.totient : ℤ) := by omega
    rw [hneg] at h1
    simpa only [zpow_natCast] using h1.symm
  rw [← hgen_eq]
  exact hfilt.trans (hprod_all.mul_right hB_int)

private lemma bernoulli_eval_div_prime_pow_modEq_totient {n p m : ℕ} (hn : 1 < n)
    (hn6 : n.Coprime 6) (hp_mem : p ∈ n.primeFactors) (hm3 : 3 ≤ m) (hm_odd : Odd m)
    (hm_le : m ≤ (p ^ (n.factorization p)).totient - n.factorization p)
    (hm_mod : ¬ p - 1 ∣ m - 1) (x : ℚ) (hx : Rat.IsModIntegral p x) :
    let l := n.factorization p
    Rat.QModEq (p ^ l)
      ((Polynomial.bernoulli ((p ^ l).totient - m + 1)).eval x /
        (((p ^ l).totient - m + 1 : ℕ) : ℚ))
      ((Polynomial.bernoulli (n.totient - m + 1)).eval x /
        ((n.totient - m + 1 : ℕ) : ℚ)) := by
  dsimp only
  set l := n.factorization p
  obtain ⟨hp, hp5, hl, _, htot_dvd, htot_le⟩ :=
    primeFactor_factorization_props (l := l) hn hn6 hp_mem rfl
  set N := (p ^ l).totient - m + 1
  set N' := n.totient - m + 1
  have hN_even : Even N := by
    rcases totient_prime_pow_even hp hp5 hl with ⟨a, ha⟩
    rcases hm_odd with ⟨b, hb⟩
    exact ⟨a - b, by omega⟩
  have hN'_even : Even N' := by
    obtain ⟨c, hc⟩ := htot_dvd
    rcases totient_prime_pow_even hp hp5 hl with ⟨a, ha⟩
    rcases hm_odd with ⟨b, hb⟩
    exact ⟨a * c - b, by
      have : n.totient = 2 * (a * c) := by rw [hc, ha]; ring
      omega⟩
  have hNN' : N ≡ N' [MOD (p ^ l).totient] := by
    refine (Nat.modEq_iff_dvd' (by omega : N ≤ N')).mpr ?_
    have hdiff : N' - N = n.totient - (p ^ l).totient := by omega
    rw [hdiff]
    exact Nat.dvd_sub htot_dvd (dvd_refl _)
  have hp1_dvd_pl : p - 1 ∣ (p ^ l).totient := by
    rw [Nat.totient_prime_pow hp hl]
    exact dvd_mul_left (p - 1) (p ^ (l - 1))
  have hp1_dvd_n : p - 1 ∣ n.totient := hp1_dvd_pl.trans htot_dvd
  have hndvd : ∀ T : ℕ, p - 1 ∣ T → m ≤ T → ¬ p - 1 ∣ T - m + 1 := by
    intro T hT hmT hdvd
    obtain ⟨a, ha⟩ := hT
    obtain ⟨b, hb⟩ := hdvd
    have : (p - 1) * b ≤ (p - 1) * a := by omega
    exact hm_mod ⟨a - b, by rw [Nat.mul_sub_left_distrib]; omega⟩
  exact bernoulli_div_kummer_modEq hp (by omega : 2 < p) hl hN_even hN'_even
    (by omega : l < N) (by omega : l < N') hNN'
    (hndvd _ hp1_dvd_pl (by omega)) (hndvd _ hp1_dvd_n (by omega)) hx

/-- Kummer index-shifting congruence for $B_k(1/e)/k$ (`eq:45`):
under the hypotheses of Theorem 1.3 for $p^l \parallel n$,
$$\frac{B_{\varphi(p^l) - m + 1}(1/e)}{\varphi(p^l) - m + 1} \equiv
  \frac{B_{\varphi(n) - m + 1}(1/e)}{\varphi(n) - m + 1} \pmod{p^l}.$$ -/
theorem bernoulli_eval_one_div_div_prime_pow_modEq_totient {n p e m : ℕ} (hn : 1 < n)
    (hn6 : n.Coprime 6) (hp_mem : p ∈ n.primeFactors)
    (he : e ∈ ({2, 3, 4, 6} : Finset ℕ)) (hm3 : 3 ≤ m) (hm_odd : Odd m)
    (hm_le : m ≤ (p ^ (n.factorization p)).totient - n.factorization p)
    (hm_mod : ¬ p - 1 ∣ m - 1) :
    let l := n.factorization p
    Rat.QModEq (p ^ l)
      ((Polynomial.bernoulli ((p ^ l).totient - m + 1)).eval (1 / (e : ℚ)) /
        (((p ^ l).totient - m + 1 : ℕ) : ℚ))
      ((Polynomial.bernoulli (n.totient - m + 1)).eval (1 / (e : ℚ)) /
        ((n.totient - m + 1 : ℕ) : ℚ)) :=
  bernoulli_eval_div_prime_pow_modEq_totient hn hn6 hp_mem hm3 hm_odd hm_le hm_mod
    (1 / (e : ℚ)) (isModIntegral_one_div_of_mem (Nat.prime_of_mem_primeFactors hp_mem)
      (prime_ge_five_of_mem_primeFactors hn6 hp_mem) he)

/-- Kummer index-shifting congruence for $B_k / k$ (`(45')`):
under the hypotheses of Theorem 1.3 for $p^l \parallel n$,
$$\frac{B_{\varphi(p^l) - m + 1}}{\varphi(p^l) - m + 1} \equiv
  \frac{B_{\varphi(n) - m + 1}}{\varphi(n) - m + 1} \pmod{p^l}.$$ -/
theorem bernoulli_div_prime_pow_modEq_totient {n p m : ℕ} (hn : 1 < n) (hn6 : n.Coprime 6)
    (hp_mem : p ∈ n.primeFactors) (hm3 : 3 ≤ m) (hm_odd : Odd m)
    (hm_le : m ≤ (p ^ (n.factorization p)).totient - n.factorization p)
    (hm_mod : ¬ p - 1 ∣ m - 1) :
    let l := n.factorization p
    Rat.QModEq (p ^ l)
      (bernoulli ((p ^ l).totient - m + 1) / (((p ^ l).totient - m + 1 : ℕ) : ℚ))
      (bernoulli (n.totient - m + 1) / ((n.totient - m + 1 : ℕ) : ℚ)) := by
  simpa only [Polynomial.bernoulli_eval_zero] using
    bernoulli_eval_div_prime_pow_modEq_totient hn hn6 hp_mem hm3 hm_odd hm_le hm_mod
      0 (Rat.isModIntegral_zero p)

/-- Sun-congruence representation of $\frac{B_{\varphi(n) - m + 1}(1/e)}{\varphi(n) - m + 1}$
modulo $p^l$ (`eq:44`, with the exact $e^{m - 1}$ multipliers on both right-hand terms): under the
hypotheses of Theorem 1.3 for $p^l \parallel n$,
$$\frac{B_{\varphi(n) - m + 1}(1/e)}{\varphi(n) - m + 1} \equiv
  e^{m - 1} \sum_{\substack{j = 0 \\ p \nmid 1 + j e}}^{p^l - 1}
    \left(\left\lfloor \frac{1 + j e}{p^l} \right\rfloor + \frac{1 - e}{2}\right)
    (1 + j e)^{-m} + e^{m - 1} \frac{B_{\varphi(n) - m + 1}}{\varphi(n) - m + 1} \pmod{p^l}$$
whenever $\frac{B_{\varphi(n) - m + 1}(1/e)}{\varphi(n) - m + 1}$ is $p^l$-integral (for
instance when $p \nmid \varphi(n) - m + 1$). -/
theorem bernoulli_eval_one_div_div_sun_totient_modEq {n p e m : ℕ} (hn : 1 < n) (hn6 : n.Coprime 6)
    (hp_mem : p ∈ n.primeFactors) (he : e ∈ ({2, 3, 4, 6} : Finset ℕ)) (hm3 : 3 ≤ m)
    (hm_le : m ≤ (p ^ (n.factorization p)).totient - n.factorization p)
    (hB_int : Rat.IsModIntegral (p ^ (n.factorization p))
      ((Polynomial.bernoulli (n.totient - m + 1)).eval (1 / (e : ℚ)) /
        ((n.totient - m + 1 : ℕ) : ℚ))) :
    let l := n.factorization p
    Rat.QModEq (p ^ l)
      ((Polynomial.bernoulli (n.totient - m + 1)).eval (1 / (e : ℚ)) /
        ((n.totient - m + 1 : ℕ) : ℚ))
      ((e : ℚ) ^ (m - 1) *
          ∑ j ∈ (Finset.range (p ^ l)).filter (fun j ↦ (1 + j * e).Coprime p),
            ((((1 + (j : ℤ) * (e : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (e : ℚ)) / 2) *
              (((1 + j * e : ℕ) : ℚ) ^ (m : ℤ))⁻¹ +
        (e : ℚ) ^ (m - 1) * (bernoulli (n.totient - m + 1) / ((n.totient - m + 1 : ℕ) : ℚ))) := by
  dsimp only
  set l := n.factorization p
  obtain ⟨hp, hp5, hl, _, htot_dvd, htot_le⟩ :=
    primeFactor_factorization_props (l := l) hn hn6 hp_mem rfl
  have he1 : 1 ≤ e := by
    rcases Finset.mem_insert.mp he with rfl | he
    · decide
    rcases Finset.mem_insert.mp he with rfl | he
    · decide
    rcases Finset.mem_insert.mp he with rfl | he
    · decide
    · rw [Finset.mem_singleton] at he; omega
  have he_cop_pl : e.Coprime (p ^ l) := (coprime_of_ge_five_of_mem hp hp5 he).symm.pow_right l
  have hpl1 : 1 ≤ p ^ l := pow_pos hp.pos l
  have h2p_pl : (2 : ℕ).Coprime (p ^ l) :=
    ((hp.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by decide) hd; omega).symm).pow_right l
  set k := n.totient - m + 1
  have hsun := bernoulli_div_sub_modEq_sun hpl1 he1 (by omega : 1 ≤ k) he_cop_pl 1
    (Rat.isModIntegral_zero (p ^ l))
  simp only [zero_add, Int.cast_one, Polynomial.bernoulli_eval_zero] at hsun
  have hem1_int : Rat.IsModIntegral (p ^ l) ((e : ℚ) ^ (m - 1)) :=
    (Rat.isModIntegral_natCast (p ^ l) e).pow (m - 1)
  have hmul_sun := hsun.mul_left hem1_int
  have he_tot : e ^ n.totient ≡ 1 [MOD p ^ l] := by
    obtain ⟨c, hc⟩ := htot_dvd
    rw [hc, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient he_cop_pl).pow c
  have he_totQ : Rat.QModEq (p ^ l) ((e : ℚ) ^ n.totient) 1 := by
    have hZ : Rat.QModEq (p ^ l) (((e ^ n.totient : ℕ) : ℤ) : ℚ) ((1 : ℤ) : ℚ) :=
      Rat.qModEq_intCast_iff.mpr (by exact_mod_cast he_tot)
    simpa using hZ
  have hLHS_rew : (e : ℚ) ^ (m - 1) *
      (((e : ℚ) ^ k * (Polynomial.bernoulli k).eval ((1 : ℚ) / (e : ℚ)) - bernoulli k) / (k : ℚ)) =
      (e : ℚ) ^ n.totient * ((Polynomial.bernoulli k).eval (1 / (e : ℚ)) / (k : ℚ)) -
        (e : ℚ) ^ (m - 1) * (bernoulli k / (k : ℚ)) := by
    have hk_add : (m - 1) + k = n.totient := by omega
    calc (e : ℚ) ^ (m - 1) *
          (((e : ℚ) ^ k * (Polynomial.bernoulli k).eval ((1 : ℚ) / (e : ℚ)) - bernoulli k) /
            (k : ℚ))
        = ((e : ℚ) ^ (m - 1) * (e : ℚ) ^ k) *
            ((Polynomial.bernoulli k).eval (1 / (e : ℚ)) / (k : ℚ)) -
            (e : ℚ) ^ (m - 1) * (bernoulli k / (k : ℚ)) := by ring
      _ = (e : ℚ) ^ n.totient * ((Polynomial.bernoulli k).eval (1 / (e : ℚ)) / (k : ℚ)) -
            (e : ℚ) ^ (m - 1) * (bernoulli k / (k : ℚ)) := by
          rw [← pow_add, hk_add]
  have hB_first : Rat.QModEq (p ^ l)
      ((Polynomial.bernoulli k).eval (1 / (e : ℚ)) / (k : ℚ))
      ((e : ℚ) ^ n.totient * ((Polynomial.bernoulli k).eval (1 / (e : ℚ)) / (k : ℚ))) :=
    (he_totQ.mul_right hB_int).symm.congr (one_mul _) rfl
  have hsum_split : (∑ j ∈ Finset.range (p ^ l),
      ((((1 + (j : ℤ) * (e : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (e : ℚ)) / 2) *
        (1 + (j : ℚ) * (e : ℚ)) ^ (k - 1)) =
      (∑ j ∈ (Finset.range (p ^ l)).filter (fun j ↦ (1 + j * e).Coprime p),
        ((((1 + (j : ℤ) * (e : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (e : ℚ)) / 2) *
          (1 + (j : ℚ) * (e : ℚ)) ^ (k - 1)) +
      ∑ j ∈ (Finset.range (p ^ l)).filter (fun j ↦ ¬ (1 + j * e).Coprime p),
        ((((1 + (j : ℤ) * (e : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (e : ℚ)) / 2) *
          (1 + (j : ℚ) * (e : ℚ)) ^ (k - 1) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsum_noncop0 : Rat.QModEq (p ^ l)
      (∑ j ∈ (Finset.range (p ^ l)).filter (fun j ↦ ¬ (1 + j * e).Coprime p),
        ((((1 + (j : ℤ) * (e : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (e : ℚ)) / 2) *
          (1 + (j : ℚ) * (e : ℚ)) ^ (k - 1)) 0 := by
    rw [← Finset.sum_const_zero]
    refine Rat.QModEq.sum _ fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hpdvd_je : p ∣ 1 + j * e := by
      by_contra hndvd
      exact hj.2 (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hpl_dvd_pow : p ^ l ∣ (1 + j * e) ^ (k - 1) :=
      (Nat.pow_dvd_pow p (by omega : l ≤ k - 1)).trans (pow_dvd_pow_of_dvd hpdvd_je (k - 1))
    have hcoef_int : Rat.IsModIntegral (p ^ l)
        ((((1 + (j : ℤ) * (e : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (e : ℚ)) / 2) := by
      refine (Rat.isModIntegral_intCast _ _).add ?_
      have hEq : (1 - (e : ℚ)) / 2 = ((1 - (e : ℤ) : ℤ) : ℚ) / (2 : ℚ) := by push_cast; rfl
      rw [hEq]
      exact (Rat.isModIntegral_intCast _ (1 - e)).div_natCast two_ne_zero h2p_pl
    have hpow0 : Rat.QModEq (p ^ l) ((1 + (j : ℚ) * (e : ℚ)) ^ (k - 1)) 0 := by
      have hZ : Rat.QModEq (p ^ l) ((((1 + j * e) ^ (k - 1) : ℕ) : ℤ) : ℚ) ((0 : ℤ) : ℚ) :=
        Rat.qModEq_intCast_iff.mpr
          (Int.modEq_zero_iff_dvd.mpr (Int.natCast_dvd_natCast.mpr hpl_dvd_pow))
      simpa using hZ
    exact (hpow0.mul_left hcoef_int).congr rfl (mul_zero _)
  have hsum_cop : Rat.QModEq (p ^ l)
      (∑ j ∈ (Finset.range (p ^ l)).filter (fun j ↦ (1 + j * e).Coprime p),
        ((((1 + (j : ℤ) * (e : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (e : ℚ)) / 2) *
          (1 + (j : ℚ) * (e : ℚ)) ^ (k - 1))
      (∑ j ∈ (Finset.range (p ^ l)).filter (fun j ↦ (1 + j * e).Coprime p),
        ((((1 + (j : ℤ) * (e : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (e : ℚ)) / 2) *
          (((1 + j * e : ℕ) : ℚ) ^ (m : ℤ))⁻¹) := by
    refine Rat.QModEq.sum _ fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hcoef_int : Rat.IsModIntegral (p ^ l)
        ((((1 + (j : ℤ) * (e : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (e : ℚ)) / 2) := by
      refine (Rat.isModIntegral_intCast _ _).add ?_
      have hEq : (1 - (e : ℚ)) / 2 = ((1 - (e : ℤ) : ℤ) : ℚ) / (2 : ℚ) := by push_cast; rfl
      rw [hEq]
      exact (Rat.isModIntegral_intCast _ (1 - e)).div_natCast two_ne_zero h2p_pl
    refine Rat.QModEq.mul_left hcoef_int ?_
    have hj_cop_pl : (1 + j * e).Coprime (p ^ l) := hj.2.pow_right l
    have htot_je : (1 + j * e) ^ n.totient ≡ 1 [MOD p ^ l] := by
      obtain ⟨c, hc⟩ := htot_dvd
      rw [hc, pow_mul]
      simpa only [one_pow] using (Nat.ModEq.pow_totient hj_cop_pl).pow c
    have htot_jeQ : Rat.QModEq (p ^ l) (((1 + j * e : ℕ) : ℚ) ^ n.totient) 1 := by
      have hZ : Rat.QModEq (p ^ l) ((((1 + j * e) ^ n.totient : ℕ) : ℤ) : ℚ) ((1 : ℤ) : ℚ) :=
        Rat.qModEq_intCast_iff.mpr (by exact_mod_cast htot_je)
      simpa using hZ
    have hinv_int : Rat.IsModIntegral (p ^ l) ((((1 + j * e : ℕ) : ℚ) ^ (m : ℤ))⁻¹) :=
      isModIntegral_inv_natCast_zpow hj_cop_pl (m : ℤ)
    have hmul := htot_jeQ.mul_right hinv_int
    have h0 : ((1 + j * e : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL : ((1 + j * e : ℕ) : ℚ) ^ n.totient * (((1 + j * e : ℕ) : ℚ) ^ (m : ℤ))⁻¹ =
        (1 + (j : ℚ) * (e : ℚ)) ^ (k - 1) := by
      have hk1 : k - 1 = n.totient - m := rfl
      have hsub_add : (n.totient - m) + m = n.totient := by omega
      rw [hk1, zpow_natCast]
      conv_lhs => rw [← hsub_add, pow_add]
      push_cast
      field_simp [pow_ne_zero m h0]
    rw [hL, one_mul] at hmul
    exact hmul
  have hcomb : Rat.QModEq (p ^ l)
      ((e : ℚ) ^ n.totient * ((Polynomial.bernoulli k).eval (1 / (e : ℚ)) / (k : ℚ)))
      ((e : ℚ) ^ (m - 1) *
        (∑ j ∈ (Finset.range (p ^ l)).filter (fun j ↦ (1 + j * e).Coprime p),
          ((((1 + (j : ℤ) * (e : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (e : ℚ)) / 2) *
            (((1 + j * e : ℕ) : ℚ) ^ (m : ℤ))⁻¹) +
        (e : ℚ) ^ (m - 1) * (bernoulli k / (k : ℚ))) := by
    have hstep1 : Rat.QModEq (p ^ l)
        ((e : ℚ) ^ n.totient * ((Polynomial.bernoulli k).eval (1 / (e : ℚ)) / (k : ℚ)) -
          (e : ℚ) ^ (m - 1) * (bernoulli k / (k : ℚ)))
        ((e : ℚ) ^ (m - 1) *
          (∑ j ∈ (Finset.range (p ^ l)).filter (fun j ↦ (1 + j * e).Coprime p),
            ((((1 + (j : ℤ) * (e : ℤ)) / ((p ^ l : ℕ) : ℤ) : ℤ) : ℚ) + (1 - (e : ℚ)) / 2) *
              (((1 + j * e : ℕ) : ℚ) ^ (m : ℤ))⁻¹)) := by
      refine (hmul_sun.congr hLHS_rew rfl).trans ?_
      rw [hsum_split]
      exact ((hsum_cop.add hsum_noncop0).congr rfl (add_zero _)).mul_left hem1_int
    exact (hstep1.add (Rat.QModEq.refl (p ^ l) ((e : ℚ) ^ (m - 1) * (bernoulli k / (k : ℚ))))).congr
      (sub_add_cancel _ _) rfl
  exact hB_first.trans hcomb

/-- Main Theorem 1.3 (`eq:5`): let $n > 1$ satisfy $\gcd(n, 6) = 1$, $e \in \{2, 3, 4, 6\}$, and
let $m \ge 3$ be an odd integer such that $m \le \min_{p^l \parallel n}(\varphi(p^l) - l)$ and
$m \not\equiv 1 \pmod{p - 1}$ for every prime divisor $p \mid n$. Then
$$\sum_{\substack{r = 1 \\ (r, n) = 1}}^{\lfloor n / e \rfloor} \frac{1}{r^m} \equiv
  n^{\varphi(n) - m} \varphi_1^{(m - \varphi(n))}(n)
  \left(\frac{B_{\varphi(n) - m + 1}(1/e)}{\varphi(n) - m + 1} -
    \frac{B_{\varphi(n) - m + 1}}{\varphi(n) - m + 1}\right) \pmod{n}.$$ -/
theorem recipPowerSum_odd_modEq_bernoulli {n e m : ℕ} (hn : 1 < n) (hn6 : n.Coprime 6)
    (he : e ∈ ({2, 3, 4, 6} : Finset ℕ)) (hm3 : 3 ≤ m) (hm_odd : Odd m)
    (hm_le : ∀ p ∈ n.primeFactors, m ≤ (p ^ (n.factorization p)).totient - n.factorization p)
    (hm_mod : ∀ p ∈ n.primeFactors, ¬ p - 1 ∣ m - 1) :
    Rat.QModEq n (recipPowerSum e m n)
      ((n : ℚ) ^ (n.totient - m) *
        genTotient (fun _ ↦ 1) ((m : ℤ) - (n.totient : ℤ)) n *
        (((Polynomial.bernoulli (n.totient - m + 1)).eval (1 / (e : ℚ)) -
          bernoulli (n.totient - m + 1)) /
          ((n.totient - m + 1 : ℕ) : ℚ))) := by
  refine qModEq_of_forall_mem_primeFactors (by omega : n ≠ 0) fun p hp_mem ↦ ?_
  set l := n.factorization p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hl : 1 ≤ l := (hp.dvd_iff_one_le_factorization (by omega)).mp hpdvd
  have hpl_dvd : p ^ l ∣ n := Nat.ordProj_dvd n p
  have htot_dvd : (p ^ l).totient ∣ n.totient := Nat.totient_dvd_of_dvd hpl_dvd
  have htot_le : (p ^ l).totient ≤ n.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) htot_dvd
  have hm_le_p : m ≤ (p ^ l).totient - l := hm_le p hp_mem
  have h42 := recipPowerSum_modEq_prime_pow hn hn6 hp_mem he hm3 hm_odd hm_le_p
    (hm_mod p hp_mem) 0
  simp only [add_zero] at h42
  have h45 := bernoulli_eval_one_div_div_prime_pow_modEq_totient hn hn6 hp_mem he hm3 hm_odd
    hm_le_p (hm_mod p hp_mem)
  have h45' := bernoulli_div_prime_pow_modEq_totient hn hn6 hp_mem hm3 hm_odd
    hm_le_p (hm_mod p hp_mem)
  have hgen_int : Rat.IsModIntegral (p ^ l)
      ((n : ℚ) ^ (n.totient - m) * genTotient (fun _ ↦ 1) ((m : ℤ) - (n.totient : ℤ)) n) := by
    have h1 := pow_mul_genTotient_one (k := ((n.totient - m : ℕ) : ℤ)) (by omega : n ≠ 0)
    have hneg : -((n.totient - m : ℕ) : ℤ) = (m : ℤ) - (n.totient : ℤ) := by omega
    rw [hneg] at h1
    have hEq : (n : ℚ) ^ (n.totient - m) *
        genTotient (fun _ ↦ 1) ((m : ℤ) - (n.totient : ℤ)) n =
        ∏ q ∈ n.primeFactors, (1 - (q : ℚ) ^ (n.totient - m)) := by
      simpa only [zpow_natCast] using h1
    rw [hEq]
    refine Rat.isModIntegral_prod _ _ fun q _ ↦ ?_
    exact (Rat.isModIntegral_one _).sub ((Rat.isModIntegral_natCast _ q).pow _)
  refine h42.trans (((h45.sub h45').mul_left hgen_int).congr rfl ?_)
  ring

end Papers.arxiv_2607_11113
