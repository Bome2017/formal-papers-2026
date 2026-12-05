module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Wang, He-Xia Ni, "A supercongruence
   related to Whipple's ${}_5F_4$ formula and Dwork's dash operation", arXiv:2602.13001,
   https://arxiv.org/abs/2602.13001. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13001.Supercongruences

/-!
# Specializations of Theorem 1.1 and Proof of Guo–Zhao Conjecture 7.2

Formalization of Equation (1.10), Equation (3.8),
Corollary 1.1 (`\label{cor}`, confirming Conjecture 7.2 `\label{GuoZhaoconj7.2}` of Guo and
Zhao, *Forum Math.* 38 (2026), 1099–1109, for all primes $p \equiv 3 \pmod 4$ — both $p \ge 5$
and $p = 3$ — and all odd integers $r \ge 1$), and a joint non-vacuity witness for Theorem 1.1
from Chen Wang and He-Xia Ni, *A supercongruence related to Whipple's ${}_5F_4$ formula and
Dwork's dash operation* (`arXiv:2602.13001`).

## Main declarations

* `Papers.arxiv_2602_13001.sum_half_fourth_pow_modEq`: Equation (1.10).
* `Papers.arxiv_2602_13001.sum_quarter_three_quarter_modEq_unreduced`: Equation (3.8).
* `Papers.arxiv_2602_13001.guo_zhao_conjecture_7_2`: Corollary 1.1.
* `Papers.arxiv_2602_13001.exists_theorem_one_witness`: non-vacuity witness verifying all
  hypotheses of Theorem 1.1 on $(c, d, s, p, r) = (1, 4, 3, 7, 1)$.

## Formalization Notes

None in this module (Section 2 errata on Lemmas 2.3 and 2.4 are documented in `DworkDash.lean`
and `PochhammerAndHarmonic.lean`).
-/

public section

namespace Papers.arxiv_2602_13001

/-! ### Equation (1.10) -/

/-- **Equation (1.10)**: specializing Theorem 1.1 to $(c, d, s) = (1, 2, 1)$
($\alpha = 1/2$) gives, for every prime $p \ge 5$ and $r \ge 1$,
$$\sum_{k=0}^{p^r - 1} (4k + 1) \frac{(\frac{1}{2})_k^4}{(1)_k^4} \equiv p^r \pmod{p^{r+3}}.$$ -/
theorem sum_half_fourth_pow_modEq {p r : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (hr : 1 ≤ r) :
    Rat.QModEq (p ^ (r + 3))
      (∑ k ∈ Finset.range (p ^ r),
        (4 * (k : ℚ) + 1) *
          (NumberTheory.ratPochhammer (1 / 2) k ^ 4 / NumberTheory.ratPochhammer 1 k ^ 4))
      ((p : ℚ) ^ r) := by
  have hp2 : p ≠ 2 := by omega
  have hpOdd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hps : p ≡ 1 [MOD 2] := hpOdd
  have halpha : ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = 1 / 2 := by norm_num
  have hhalf_alpha : 1 / 2 + ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = 1 := by norm_num
  have hnondeg : ¬ Rat.QModEq p
      (dworkDashRatIter p r (1 / 2 + ((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)) *
        (1 / 2 + dworkDashRatIter p r (((1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ)))) 0 := by
    rw [hhalf_alpha, halpha, dworkDashRatIter_one_eq p r, dworkDashRatIter_half_eq hp2 r]
    norm_num [Rat.qModEq_iff]
    intro hd
    have : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hd
    omega
  have hmain := sum_wzF_modEq (c := 1) (d := 2) (s := 1) (p := p) (r := r)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp5 hps hr hnondeg
  dsimp only at hmain
  rw [hhalf_alpha, halpha, dworkDashRatIter_one_eq p r, dworkDashRatIter_half_eq hp2 r] at hmain
  have hsum_eq : (∑ k ∈ Finset.range (p ^ r),
      (4 * (k : ℚ) + 1) *
        (NumberTheory.ratPochhammer (1 / 2) k ^ 4 / NumberTheory.ratPochhammer 1 k ^ 4)) =
      2 * ∑ k ∈ Finset.range (p ^ r), wzF (1 / 2) k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [wzF_def]
    rw [show (1 : ℚ) / 2 + 1 / 2 = 1 by norm_num]
    have h1_ne : NumberTheory.ratPochhammer 1 k ≠ 0 := ratPochhammer_one_ne_zero k
    field_simp [h1_ne]
    ring
  have hdiff_eq : dashShiftDiff 1 2 1 p r (r - 1) = (p - 1) / 2 := by
    have hq := natCast_dashShiftDiff (c := 1) (d := 2) (s := 1) (p := p)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hps (r := r)
      (j := r - 1) (by omega)
    rw [show r - (r - 1) = 1 by omega, pow_one, halpha,
      dworkDashRatIter_half_eq hp2 r, dworkDashRatIter_half_eq hp2 (r - 1)] at hq
    have hdiv2 : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hcast : (2 : ℚ) * (((p - 1) / 2 : ℕ) : ℚ) = (p : ℚ) - 1 := by
      have h1 : ((2 * ((p - 1) / 2) : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hdiv2
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp.out.pos, Nat.cast_one] at h1
      exact h1
    have hcast_eq : (dashShiftDiff 1 2 1 p r (r - 1) : ℚ) = (((p - 1) / 2 : ℕ) : ℚ) := by
      linarith
    exact_mod_cast hcast_eq
  have hharm0 : Rat.QModEq (p ^ (r + 3))
      (((1 / 2 : ℚ) ^ 3 / 1) * (p : ℚ) ^ (r + 2) *
        NumberTheory.quadraticHarmonic (dashShiftDiff 1 2 1 p r (r - 1))) 0 := by
    rw [hdiff_eq]
    have hh1 : Rat.QModEq (p ^ 1) (NumberTheory.quadraticHarmonic ((p - 1) / 2)) 0 := by
      rw [pow_one]
      exact (quadraticHarmonic_prime_modEq_zero hp5).2
    have hh_pr := hh1.mul_prime_pow_modulus (k := r + 2) (m := 1) le_rfl
    have hc : Rat.IsModIntegral (p ^ (r + 3)) ((1 / 2 : ℚ) ^ 3 / 1) := by
      have hcop : Nat.Coprime 8 (p ^ (r + 3)) :=
        ((hp.out.coprime_iff_not_dvd.mpr fun h2 ↦ by
          have hp2' : p ∣ 2 := hp.out.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h2)
          have : p ≤ 2 := Nat.le_of_dvd (by decide) hp2'; omega).symm).pow_right _
      exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by decide) hcop
        (show ((1 / 2 : ℚ) ^ 3 / 1) = ((1 : ℤ) : ℚ) / ((8 : ℕ) : ℚ) by norm_num)).1
    have hm := Rat.QModEq.mul_left hc hh_pr
    exact hm.congr (by ring) (by ring)
  have hscaled := Rat.QModEq.mul_left (Rat.isModIntegral_natCast (p ^ (r + 3)) 2) hmain
  rw [hsum_eq]
  refine hscaled.trans ?_
  have hsub := (Rat.QModEq.refl (p ^ (r + 3)) ((1 / 2 : ℚ) * (p : ℚ) ^ r)).sub hharm0
  rw [sub_zero] at hsub
  have hm2 := Rat.QModEq.mul_left (Rat.isModIntegral_natCast (p ^ (r + 3)) 2) hsub
  exact hm2.congr rfl (by ring)

/-! ### Equation (3.8) and Corollary 1.1 -/

private lemma zmod_inv_three_mod_four_pow_odd {r : ℕ} (hr : Odd r) :
    (((3 : ℕ) : ZMod 4)⁻¹) ^ r = 3 := by
  have hinv : (((3 : ℕ) : ZMod 4)⁻¹) = 3 := by
    have hu : IsUnit ((3 : ℕ) : ZMod 4) := (ZMod.isUnit_iff_coprime 3 4).mpr (by decide)
    apply hu.mul_left_cancel
    rw [ZMod.mul_inv_of_unit _ hu]
    decide
  rcases hr with ⟨k, rfl⟩
  rw [hinv, pow_succ', pow_mul, show (3 : ZMod 4) ^ 2 = 1 by decide, one_pow, mul_one]

private lemma zmod_inv_three_mod_four_pow_even {r : ℕ} (hr : Even r) :
    (((3 : ℕ) : ZMod 4)⁻¹) ^ r = 1 := by
  have hinv : (((3 : ℕ) : ZMod 4)⁻¹) = 3 := by
    have hu : IsUnit ((3 : ℕ) : ZMod 4) := (ZMod.isUnit_iff_coprime 3 4).mpr (by decide)
    apply hu.mul_left_cancel
    rw [ZMod.mul_inv_of_unit _ hu]
    decide
  rcases hr with ⟨k, rfl⟩
  rw [hinv, ← two_mul, pow_mul, show (3 : ZMod 4) ^ 2 = 1 by decide, one_pow]

private lemma dworkDashRatIter_quarter_odd {p r : ℕ} [Fact p.Prime]
    (hp3 : p ≡ 3 [MOD 4]) (hr : Odd r) :
    dworkDashRatIter p r (1 / 4 : ℚ) = 3 / 4 := by
  have h := dworkDashRatIter_div_eq (p := p) (c := 1) (d := 4) (s := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3 r
  rw [zmod_inv_three_mod_four_pow_odd hr, leastNonnegRes_def] at h
  norm_num [Int.natMod] at h ⊢
  exact h

private lemma dworkDashRatIter_quarter_even {p r : ℕ} [Fact p.Prime]
    (hp3 : p ≡ 3 [MOD 4]) (hr : Even r) :
    dworkDashRatIter p r (1 / 4 : ℚ) = 1 / 4 := by
  have h := dworkDashRatIter_div_eq (p := p) (c := 1) (d := 4) (s := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3 r
  rw [zmod_inv_three_mod_four_pow_even hr, leastNonnegRes_def] at h
  norm_num [Int.natMod] at h ⊢
  exact h

private lemma dworkDashRatIter_three_quarter_odd {p r : ℕ} [Fact p.Prime]
    (hp3 : p ≡ 3 [MOD 4]) (hr : Odd r) :
    dworkDashRatIter p r (3 / 4 : ℚ) = 1 / 4 := by
  have h := dworkDashRatIter_div_eq (p := p) (c := 3) (d := 4) (s := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3 r
  rw [zmod_inv_three_mod_four_pow_odd hr, leastNonnegRes_def] at h
  norm_num [Int.natMod] at h ⊢
  exact h

/-- **Equation (3.8)**: specializing Theorem 1.1 to $(c, d, s) = (1, 4, 3)$ and
odd $r \ge 1$ gives, for every prime $p \ge 5$ with $p \equiv 3 \pmod 4$,
$$\sum_{k=0}^{p^r - 1} (8k + 1)
\frac{(\frac{1}{4})_k^3 (\frac{1}{2})_k}{(1)_k^3 (\frac{3}{4})_k}
\equiv 3 p^r - \frac{27}{4} p^{r+2} H_{(3p - 1)/4}^{(2)} \pmod{p^{r+3}}.$$ -/
theorem sum_quarter_three_quarter_modEq_unreduced {p r : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hp3 : p ≡ 3 [MOD 4]) (hr_odd : Odd r) :
    Rat.QModEq (p ^ (r + 3))
      (∑ k ∈ Finset.range (p ^ r),
        (8 * (k : ℚ) + 1) *
          (NumberTheory.ratPochhammer (1 / 4) k ^ 3 * NumberTheory.ratPochhammer (1 / 2) k) /
          (NumberTheory.ratPochhammer 1 k ^ 3 * NumberTheory.ratPochhammer (3 / 4) k))
      (3 * (p : ℚ) ^ r - (27 / 4 : ℚ) * (p : ℚ) ^ (r + 2) *
        NumberTheory.quadraticHarmonic ((3 * p - 1) / 4)) := by
  have hr1 : 1 ≤ r := hr_odd.pos
  have hr_even : Even (r - 1) := by
    rcases hr_odd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hmod4 : p % 4 = 3 := hp3
  have halpha : ((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = 1 / 4 := by norm_num
  have hhalf_alpha : 1 / 2 + ((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = 3 / 4 := by norm_num
  have hnondeg : ¬ Rat.QModEq p
      (dworkDashRatIter p r (1 / 2 + ((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) *
        (1 / 2 + dworkDashRatIter p r (((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)))) 0 := by
    rw [hhalf_alpha, halpha, dworkDashRatIter_three_quarter_odd hp3 hr_odd,
      dworkDashRatIter_quarter_odd hp3 hr_odd]
    have hval : (1 / 4 : ℚ) * (1 / 2 + 3 / 4) = ((5 : ℤ) : ℚ) / ((16 : ℕ) : ℚ) := by norm_num
    rw [hval]
    intro hz
    have hp_not_dvd_5 : ¬ p ∣ 5 := fun h5 ↦ by
      have : p ≤ 5 := Nat.le_of_dvd (by decide) h5
      omega
    obtain ⟨_, hdvd⟩ := hz
    rw [sub_zero] at hdvd
    have hnum5 : (((5 : ℤ) : ℚ) / ((16 : ℕ) : ℚ)).num = 5 := by norm_num
    rw [hnum5] at hdvd
    exact hp_not_dvd_5 (Int.natCast_dvd.mp hdvd)
  have hmain := sum_wzF_modEq (c := 1) (d := 4) (s := 3) (p := p) (r := r)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp5 hp3 hr1 hnondeg
  dsimp only at hmain
  rw [hhalf_alpha, halpha, dworkDashRatIter_three_quarter_odd hp3 hr_odd,
    dworkDashRatIter_quarter_odd hp3 hr_odd] at hmain
  have hdiff_eq : dashShiftDiff 1 4 3 p r (r - 1) = (3 * p - 1) / 4 := by
    have hq := natCast_dashShiftDiff (c := 1) (d := 4) (s := 3) (p := p)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3 (r := r)
      (j := r - 1) (by omega)
    rw [show r - (r - 1) = 1 by omega, pow_one, halpha,
      dworkDashRatIter_quarter_odd hp3 hr_odd, dworkDashRatIter_quarter_even hp3 hr_even] at hq
    have hdiv4 : 4 * ((3 * p - 1) / 4) = 3 * p - 1 := by omega
    have hcast : (4 : ℚ) * (((3 * p - 1) / 4 : ℕ) : ℚ) = 3 * (p : ℚ) - 1 := by
      have h1 : ((4 * ((3 * p - 1) / 4) : ℕ) : ℚ) = ((3 * p - 1 : ℕ) : ℚ) := by
        exact_mod_cast hdiv4
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one] at h1
      exact h1
    have hcast_eq : (dashShiftDiff 1 4 3 p r (r - 1) : ℚ) = (((3 * p - 1) / 4 : ℕ) : ℚ) := by
      linarith
    exact_mod_cast hcast_eq
  rw [hdiff_eq] at hmain
  have hsum_eq : (∑ k ∈ Finset.range (p ^ r),
      (8 * (k : ℚ) + 1) *
        (NumberTheory.ratPochhammer (1 / 4) k ^ 3 * NumberTheory.ratPochhammer (1 / 2) k) /
        (NumberTheory.ratPochhammer 1 k ^ 3 * NumberTheory.ratPochhammer (3 / 4) k)) =
      4 * ∑ k ∈ Finset.range (p ^ r), wzF (1 / 4) k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [wzF_def]
    rw [show (1 : ℚ) / 2 + 1 / 4 = 3 / 4 by norm_num]
    have h1_ne : NumberTheory.ratPochhammer 1 k ≠ 0 := ratPochhammer_one_ne_zero k
    have h34_ne : NumberTheory.ratPochhammer (3 / 4) k ≠ 0 := by
      rw [show (3 : ℚ) / 4 = 1 / 2 + 1 / 4 by norm_num]
      exact ratPochhammer_half_add_ne_zero (fun n ↦ by positivity) k
    field_simp [h1_ne, h34_ne]
    ring
  rw [hsum_eq]
  have hscaled := Rat.QModEq.mul_left (Rat.isModIntegral_natCast (p ^ (r + 3)) 4) hmain
  refine hscaled.congr rfl ?_
  ring

private lemma sum_Icc_split_dvd_prime' {p : ℕ} (hp : 0 < p) (N : ℕ) (f : ℕ → ℚ) :
    ∑ l ∈ Finset.Icc 1 N, f l =
      (∑ l ∈ (Finset.Icc 1 N).filter (fun l ↦ ¬ p ∣ l), f l) +
      ∑ k ∈ Finset.Icc 1 (N / p), f (p * k) := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun l ↦ p ∣ l) f).symm
  rw [hpart, add_comm]
  congr 1
  refine (Finset.sum_nbij (fun k ↦ p * k) ?_ ?_ ?_ ?_).symm
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hk2⟩,
      dvd_mul_right p k⟩
  · intro k₁ _ k₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hp h
  · intro l hl
    rcases Finset.mem_filter.mp hl with ⟨hl12, k, hk_eq⟩
    obtain ⟨hl1, hle⟩ := Finset.mem_Icc.mp hl12
    subst hk_eq
    exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl1,
      (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hle)⟩, rfl⟩
  · intro _ _; rfl

private lemma harmonic_quarter_prime_pow_reduce {p : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hp3 : p ≡ 3 [MOD 4]) (m : ℕ) :
    Rat.QModEq (p ^ 3)
      ((p : ℚ) ^ (2 * (2 * m + 1)) * NumberTheory.quadraticHarmonic ((p ^ (2 * m + 1) - 3) / 4))
      ((p : ℚ) ^ 2 * NumberTheory.quadraticHarmonic ((p - 3) / 4)) := by
  have hmod4 : p % 4 = 3 := hp3
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  induction m with
  | zero => simp
  | succ m ih =>
    set r₁ := 2 * m + 1
    have hr_eq : 2 * (m + 1) + 1 = r₁ + 2 := by dsimp only [r₁]; omega
    rw [hr_eq, quadraticHarmonic_eq_sum_Icc']
    have h2 : p ^ 2 % 4 = 1 := by
      rw [sq, Nat.mul_mod, hmod4]
    have hdiv1 : ((p ^ (r₁ + 2) - 3) / 4) / p = (p ^ (r₁ + 1) - 1) / 4 := by
      have hp1_odd : p ^ (r₁ + 1) % 4 = 1 := by
        have hr1_even : Even (r₁ + 1) := ⟨m + 1, by dsimp only [r₁]; omega⟩
        rcases hr1_even with ⟨t, ht⟩
        rw [ht, ← two_mul, pow_mul, Nat.pow_mod, h2, one_pow]
        decide
      have hp_pos : 1 ≤ p ^ (r₁ + 1) := Nat.one_le_pow _ p hp.out.pos
      set q := (p ^ (r₁ + 1) - 1) / 4
      have hq : p ^ (r₁ + 1) = 4 * q + 1 := by omega
      have hsub : (p ^ (r₁ + 2) - 3) / 4 = (p - 3) / 4 + p * q := by
        rw [pow_succ', hq]
        have hmul : p * (4 * q + 1) = 4 * (p * q) + p := by ring
        omega
      rw [hsub, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hdiv2 : ((p ^ (r₁ + 1) - 1) / 4) / p = (p ^ r₁ - 3) / 4 := by
      have hpr1_mod4 : p ^ r₁ % 4 = 3 := by
        dsimp only [r₁]
        rw [pow_succ', pow_mul, Nat.mul_mod, Nat.pow_mod, h2, one_pow, hmod4]
        decide
      have hp_pos : 3 ≤ p ^ r₁ := by
        have : p ≤ p ^ r₁ := Nat.le_self_pow (by dsimp only [r₁]; omega) p
        omega
      set q := (p ^ r₁ - 3) / 4
      have hq : p ^ r₁ = 4 * q + 3 := by omega
      have hsub : (p ^ (r₁ + 1) - 1) / 4 = (3 * p - 1) / 4 + p * q := by
        rw [pow_succ', hq]
        have hmul : p * (4 * q + 3) = 4 * (p * q) + 3 * p := by ring
        omega
      rw [hsub, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (by omega), zero_add]
    rw [sum_Icc_split_dvd_prime' hp.out.pos ((p ^ (r₁ + 2) - 3) / 4), hdiv1]
    have hnon_dvd1 : Rat.IsModIntegral p
        (∑ l ∈ (Finset.Icc 1 ((p ^ (r₁ + 2) - 3) / 4)).filter (fun l ↦ ¬ p ∣ l),
          (1 : ℚ) / (l : ℚ) ^ 2) := by
      refine Rat.isModIntegral_sum _ _ fun l hl ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hl
      have hcop : (l ^ 2).Coprime p :=
        ((hp.out.coprime_iff_not_dvd.mpr hl.2).symm).pow_left 2
      exact (Rat.isModIntegral_and_dvd_num_of_eq_div (pow_ne_zero 2 (by omega)) hcop
        (show (1 : ℚ) / (l : ℚ) ^ 2 = ((1 : ℤ) : ℚ) / ((l ^ 2 : ℕ) : ℚ) by push_cast; rfl)).1
    have ht1 : Rat.QModEq (p ^ 3)
        ((p : ℚ) ^ (2 * (r₁ + 2)) *
          ∑ l ∈ (Finset.Icc 1 ((p ^ (r₁ + 2) - 3) / 4)).filter (fun l ↦ ¬ p ∣ l),
            (1 : ℚ) / (l : ℚ) ^ 2) 0 :=
      Rat.qModEq_mul_prime_pow_zero hnon_dvd1 (by dsimp only [r₁]; omega)
    have hstep1_eq : (p : ℚ) ^ (2 * (r₁ + 2)) *
        ∑ k ∈ Finset.Icc 1 ((p ^ (r₁ + 1) - 1) / 4), (1 : ℚ) / ((p * k : ℕ) : ℚ) ^ 2 =
        (p : ℚ) ^ (2 * (r₁ + 1)) *
          ∑ k ∈ Finset.Icc 1 ((p ^ (r₁ + 1) - 1) / 4), (1 : ℚ) / (k : ℚ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      rw [show 2 * (r₁ + 2) = 2 * (r₁ + 1) + 2 by ring, pow_add]
      field_simp [hp0]
    rw [mul_add, hstep1_eq, sum_Icc_split_dvd_prime' hp.out.pos ((p ^ (r₁ + 1) - 1) / 4), hdiv2]
    have hnon_dvd2 : Rat.IsModIntegral p
        (∑ l ∈ (Finset.Icc 1 ((p ^ (r₁ + 1) - 1) / 4)).filter (fun l ↦ ¬ p ∣ l),
          (1 : ℚ) / (l : ℚ) ^ 2) := by
      refine Rat.isModIntegral_sum _ _ fun l hl ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hl
      have hcop : (l ^ 2).Coprime p :=
        ((hp.out.coprime_iff_not_dvd.mpr hl.2).symm).pow_left 2
      exact (Rat.isModIntegral_and_dvd_num_of_eq_div (pow_ne_zero 2 (by omega)) hcop
        (show (1 : ℚ) / (l : ℚ) ^ 2 = ((1 : ℤ) : ℚ) / ((l ^ 2 : ℕ) : ℚ) by push_cast; rfl)).1
    have ht2 : Rat.QModEq (p ^ 3)
        ((p : ℚ) ^ (2 * (r₁ + 1)) *
          ∑ l ∈ (Finset.Icc 1 ((p ^ (r₁ + 1) - 1) / 4)).filter (fun l ↦ ¬ p ∣ l),
            (1 : ℚ) / (l : ℚ) ^ 2) 0 :=
      Rat.qModEq_mul_prime_pow_zero hnon_dvd2 (by dsimp only [r₁]; omega)
    have hstep2_eq : (p : ℚ) ^ (2 * (r₁ + 1)) *
        ∑ u ∈ Finset.Icc 1 ((p ^ r₁ - 3) / 4), (1 : ℚ) / ((p * u : ℕ) : ℚ) ^ 2 =
        (p : ℚ) ^ (2 * r₁) * NumberTheory.quadraticHarmonic ((p ^ r₁ - 3) / 4) := by
      rw [quadraticHarmonic_eq_sum_Icc', Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      push_cast
      rw [show 2 * (r₁ + 1) = 2 * r₁ + 2 by ring, pow_add]
      field_simp [hp0]
    conv_lhs =>
      enter [2]
      rw [mul_add, hstep2_eq]
    exact (ht1.add (ht2.add ih)).congr rfl (by ring)

private lemma harmonic_quarter_add_three_quarter_modEq_zero {p : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hp3 : p ≡ 3 [MOD 4]) :
    Rat.QModEq p
      (NumberTheory.quadraticHarmonic ((p - 3) / 4) +
        NumberTheory.quadraticHarmonic ((3 * p - 1) / 4)) 0 := by
  have hmod4 : p % 4 = 3 := hp3
  have hhalf := (quadraticHarmonic_prime_modEq_zero hp5).2
  rw [quadraticHarmonic_eq_sum_Icc'] at hhalf
  rw [quadraticHarmonic_eq_sum_Icc', quadraticHarmonic_eq_sum_Icc']
  have hsplit1 : Finset.Icc 1 ((p - 1) / 2) =
      Finset.Icc 1 ((p - 3) / 4) ∪ Finset.Icc ((p + 1) / 4) ((p - 1) / 2) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj1 : Disjoint (Finset.Icc 1 ((p - 3) / 4)) (Finset.Icc ((p + 1) / 4) ((p - 1) / 2)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2
    omega
  have hsplit2 : Finset.Icc 1 ((3 * p - 1) / 4) =
      Finset.Icc 1 ((p - 1) / 2) ∪ Finset.Icc ((p + 1) / 2) ((3 * p - 1) / 4) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj2 : Disjoint (Finset.Icc 1 ((p - 1) / 2))
      (Finset.Icc ((p + 1) / 2) ((3 * p - 1) / 4)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2
    omega
  have hreindex : Rat.QModEq p
      (∑ j ∈ Finset.Icc ((p + 1) / 2) ((3 * p - 1) / 4), (1 : ℚ) / (j : ℚ) ^ 2)
      (∑ j ∈ Finset.Icc ((p + 1) / 4) ((p - 1) / 2), (1 : ℚ) / (j : ℚ) ^ 2) := by
    have hbij : ∑ j ∈ Finset.Icc ((p + 1) / 2) ((3 * p - 1) / 4), (1 : ℚ) / (j : ℚ) ^ 2 =
        ∑ j ∈ Finset.Icc ((p + 1) / 4) ((p - 1) / 2), (1 : ℚ) / ((p - j : ℕ) : ℚ) ^ 2 := by
      refine (Finset.sum_nbij (fun j ↦ p - j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
        dsimp only at h
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨p - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hbij]
    refine Rat.QModEq.sum (Finset.Icc ((p + 1) / 4) ((p - 1) / 2)) fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have hjp : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hpjp : ¬ p ∣ p - j := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hcop_den : ((p - j) ^ 2 * j ^ 2).Coprime p :=
      (((hp.out.coprime_iff_not_dvd.mpr hpjp).symm).pow_left 2).mul_left
        (((hp.out.coprime_iff_not_dvd.mpr hjp).symm).pow_left 2)
    have hpair := Rat.isModIntegral_and_dvd_num_of_eq_div
      (mul_ne_zero (pow_ne_zero 2 (by omega)) (pow_ne_zero 2 (by omega))) hcop_den
      (show (1 : ℚ) / ((p - j : ℕ) : ℚ) ^ 2 - (1 : ℚ) / (j : ℚ) ^ 2 =
          (((p : ℤ) * ((2 * (j : ℤ) - (p : ℤ)) : ℤ) : ℤ) : ℚ) /
            (((p - j) ^ 2 * j ^ 2 : ℕ) : ℚ) by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega)]
        push_cast
        have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpj0 : (p : ℚ) - (j : ℚ) ≠ 0 := by
          have : (j : ℚ) < (p : ℚ) := Nat.cast_lt.mpr (by omega)
          linarith
        field_simp [hj0, hpj0]
        ring)
    exact ⟨hpair.1, hpair.2 (dvd_mul_right _ _)⟩
  rw [hsplit2, Finset.sum_union hdisj2]
  rw [hsplit1, Finset.sum_union hdisj1] at hhalf ⊢
  have h1 := hhalf.add ((Rat.QModEq.refl p
    (∑ j ∈ Finset.Icc 1 ((p - 3) / 4), (1 : ℚ) / (j : ℚ) ^ 2)).add hreindex)
  have h2 := h1.trans ((Rat.QModEq.refl p 0).add hhalf)
  exact h2.congr (by ring) (by ring)

/-- **Corollary 1.1 — Guo and Zhao's Conjecture 7.2**:
for every prime $p \equiv 3 \pmod 4$ (including both $p \ge 5$ and $p = 3$) and every odd
integer $r \ge 1$,
$$\sum_{k=0}^{p^r - 1} (8k + 1)
\frac{(\frac{1}{4})_k^3 (\frac{1}{2})_k}{(1)_k^3 (\frac{3}{4})_k}
\equiv 3 p^r + \frac{27}{4} p^{3r} \sum_{j=1}^{(p^r - 3)/4} \frac{1}{j^2} \pmod{p^{r+3}}.$$ -/
theorem guo_zhao_conjecture_7_2 {p r : ℕ} [hp : Fact p.Prime]
    (hp3 : p ≡ 3 [MOD 4]) (hr_odd : Odd r) :
    Rat.QModEq (p ^ (r + 3))
      (∑ k ∈ Finset.range (p ^ r),
        (8 * (k : ℚ) + 1) *
          (NumberTheory.ratPochhammer (1 / 4) k ^ 3 * NumberTheory.ratPochhammer (1 / 2) k) /
          (NumberTheory.ratPochhammer 1 k ^ 3 * NumberTheory.ratPochhammer (3 / 4) k))
      (3 * (p : ℚ) ^ r + (27 / 4 : ℚ) * (p : ℚ) ^ (3 * r) *
        NumberTheory.quadraticHarmonic ((p ^ r - 3) / 4)) := by
  by_cases hp_eq_3 : p = 3
  · subst hp_eq_3
    have hr1 : 1 ≤ r := hr_odd.pos
    have halpha : ((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = 1 / 4 := by norm_num
    have hhalf_alpha : 1 / 2 + ((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = 3 / 4 := by norm_num
    have hnondeg : ¬ Rat.QModEq 3
        (dworkDashRatIter 3 r (1 / 2 + ((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) *
          (1 / 2 + dworkDashRatIter 3 r (((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)))) 0 := by
      rw [hhalf_alpha, halpha, dworkDashRatIter_three_quarter_odd hp3 hr_odd,
        dworkDashRatIter_quarter_odd hp3 hr_odd]
      norm_num [Rat.qModEq_iff]
    have hF_aux := sum_wzF_dworkDash_mul_prime_pow_modEq_aux (c := 1) (d := 4) (s := 3) (p := 3)
      (r := r) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp3 hr1 hnondeg
    dsimp only at hF_aux
    rw [halpha, dworkDashRatIter_quarter_odd hp3 hr_odd] at hF_aux
    have hG_aux := sum_wzG_prime_pow_modEq_aux (c := 1) (d := 4) (s := 3) (p := 3) (r := r)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hp3 hr1 hnondeg
    dsimp only at hG_aux
    rw [hhalf_alpha, halpha, dworkDashRatIter_three_quarter_odd hp3 hr_odd,
      dworkDashRatIter_quarter_odd hp3 hr_odd] at hG_aux
    have h3_fact : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hv_harm : ∀ m : ℕ, m < 3 ^ r →
        Rat.QModEq (3 ^ (r + 3))
          ((27 / 4 : ℚ) * (3 : ℚ) ^ (3 * r) * NumberTheory.quadraticHarmonic m) 0 := by
      intro m hm
      rw [quadraticHarmonic_eq_sum_Icc', Finset.mul_sum]
      refine (Rat.QModEq.sum (Finset.Icc 1 m) (g := fun _ ↦ (0 : ℚ)) fun j hj ↦ ?_).trans
        (by simp)
      simp only [Finset.mem_Icc] at hj
      have hnot_dvd_j : ¬ 3 ^ r ∣ j := fun hd ↦ by
        have : 3 ^ r ≤ j := Nat.le_of_dvd hj.1 hd
        omega
      have hv_j : multiplicity 3 j ≤ r - 1 := by
        have hlt : multiplicity 3 j < r := by
          by_contra hge
          exact hnot_dvd_j (dvd_trans (Nat.pow_dvd_pow 3 (by omega : r ≤ multiplicity 3 j))
            (pow_multiplicity_dvd 3 j))
        omega
      refine qModEq_prime_pow_zero_of_le_padicValRat (p := 3) (Or.inr ?_)
      have heq : (27 / 4 : ℚ) * (3 : ℚ) ^ (3 * r) * ((1 : ℚ) / (j : ℚ) ^ 2) =
          (((3 ^ (3 * r + 3) : ℕ) : ℚ) / (((4 * j ^ 2 : ℕ) : ℚ))) := by
        rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, pow_add]
        norm_num
        ring
      have hnum0 : (((3 ^ (3 * r + 3) : ℕ) : ℚ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
      have hden0 : (((4 * j ^ 2 : ℕ) : ℚ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_ne_zero (by decide) (pow_ne_zero 2 (by omega)))
      rw [heq, padicValRat.div hnum0 hden0, padicValRat.of_nat, padicValRat.of_nat,
        Nat.multiplicity_prime_pow (3 * r + 3),
        Nat.multiplicity_mul (by decide) (pow_ne_zero 2 (by omega)),
        multiplicity_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4), zero_add,
        Nat.multiplicity_pow j]
      omega
    have hF_mod : Rat.QModEq (3 ^ (r + 3))
        (∑ k ∈ Finset.range (3 ^ r), wzF ((3 / 4 : ℚ) * (3 : ℚ) ^ r) k)
        ((3 / 4 : ℚ) * (3 : ℚ) ^ r) := by
      have hp3_pos : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
      have h1 := hv_harm ((3 ^ r - 1) / 2) (by omega)
      have h2 := hv_harm (3 ^ r - 1) (by omega)
      have h1' : Rat.QModEq (3 ^ (r + 3))
          (2 * (3 / 4 : ℚ) ^ 3 * (3 : ℚ) ^ (3 * r) *
            NumberTheory.quadraticHarmonic ((3 ^ r - 1) / 2)) 0 := by
        have hc := isModIntegral_prime_pow_of_prime (p := 3)
          (show Rat.IsModIntegral 3 (1 / 8 : ℚ) by
            exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by decide) (by decide)
              (show (1 / 8 : ℚ) = ((1 : ℤ) : ℚ) / ((8 : ℕ) : ℚ) by norm_num)).1) (r + 3)
        have hm := Rat.QModEq.mul_left hc h1
        rw [mul_zero] at hm
        exact hm.congr (by ring) rfl
      have h2' : Rat.QModEq (3 ^ (r + 3))
          ((2 * (3 / 4 : ℚ) ^ 3 * (3 : ℚ) ^ (3 * r) / (2 * (3 / 4 : ℚ) + 1)) *
            (NumberTheory.quadraticHarmonic (3 ^ r - 1) -
              NumberTheory.quadraticHarmonic ((3 ^ r - 1) / 2))) 0 := by
        have hc := isModIntegral_prime_pow_of_prime (p := 3)
          (show Rat.IsModIntegral 3 (1 / 20 : ℚ) by
            exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by decide) (by decide)
              (show (1 / 20 : ℚ) = ((1 : ℤ) : ℚ) / ((20 : ℕ) : ℚ) by norm_num)).1) (r + 3)
        have hm := Rat.QModEq.mul_left hc (h2.sub h1)
        rw [sub_zero, mul_zero] at hm
        exact hm.congr (by ring) rfl
      refine hF_aux.trans ?_
      have hz := ((Rat.QModEq.refl (3 ^ (r + 3)) ((3 / 4 : ℚ) * (3 : ℚ) ^ r)).add h1').add h2'
      exact hz.congr rfl (by ring)
    have hG_mod : Rat.QModEq (3 ^ (r + 3))
        (∑ l ∈ Finset.range ((-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r),
          wzG ((1 / 4 : ℚ) + (l : ℚ)) (3 ^ r)) 0 := by
      refine hG_aux.trans ((Rat.QModEq.sum _ (g := fun _ ↦ (0 : ℚ)) fun l hl ↦ ?_).trans (by simp))
      have hl' : l < (-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r := Finset.mem_range.mp hl
      have ha_lt : (-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r < 3 ^ r :=
        (-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr_lt r
      have hnot_dvd_4l : ¬ 3 ^ r ∣ 1 + 4 * l := by
        intro hdvd
        have hα_a : (1 / 4 : ℚ) + ((-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r : ℚ) =
            (3 / 4 : ℚ) * (3 : ℚ) ^ r := by
          have h := dworkDashRatIter_eq_add_appr_div_pow (c := 1) (d := 4) (s := 3) (p := 3)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3 hr1
          rw [halpha, dworkDashRatIter_quarter_odd hp3 hr_odd] at h
          have hmul := congrArg (· * (3 : ℚ) ^ r) h
          push_cast at hmul
          rw [div_mul_cancel₀ _ (by positivity)] at hmul
          exact hmul.symm
        have ha_eq : 1 + 4 * ((-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r) = 3 * 3 ^ r := by
          have hq : (1 : ℚ) + 4 * ((-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r : ℚ) =
              3 * (3 : ℚ) ^ r := by linarith
          exact_mod_cast hq
        have hsub_mul : 4 * ((-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r - l) =
            4 * (-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r - 4 * l := Nat.mul_sub_left_distrib _ _ _
        have hle_mul : 4 * l ≤ 4 * (-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r :=
          Nat.mul_le_mul_left 4 (by omega)
        have hdvd_4 : 3 ^ r ∣ 4 * ((-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r - l) := by
          have : 4 * ((-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r - l) =
              3 * 3 ^ r - (1 + 4 * l) := by omega
          rw [this]
          exact Nat.dvd_sub (dvd_mul_left _ _) hdvd
        have hdvd_al : 3 ^ r ∣ (-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r - l :=
          (Nat.Coprime.pow_left r (by decide : Nat.Coprime 3 4)).dvd_of_dvd_mul_left hdvd_4
        exact Nat.not_lt_of_ge (Nat.le_of_dvd (by omega) hdvd_al) (by omega)
      have hv_4l : multiplicity 3 (1 + 4 * l) ≤ r - 1 := by
        have hlt : multiplicity 3 (1 + 4 * l) < r := by
          by_contra hge
          exact hnot_dvd_4l (dvd_trans
            (Nat.pow_dvd_pow 3 (by omega : r ≤ multiplicity 3 (1 + 4 * l)))
            (pow_multiplicity_dvd 3 (1 + 4 * l)))
        omega
      have hterm_zero : Rat.QModEq (3 ^ (r + 3))
          (((3 / 4 : ℚ) ^ 3 / (1 / 4 : ℚ)) * ((3 : ℚ) ^ (3 * r) / (1 / 4 + (l : ℚ)) ^ 2)) 0 := by
        refine qModEq_prime_pow_zero_of_le_padicValRat (p := 3) (Or.inr ?_)
        have heq : ((3 / 4 : ℚ) ^ 3 / (1 / 4 : ℚ)) * ((3 : ℚ) ^ (3 * r) / (1 / 4 + (l : ℚ)) ^ 2) =
            (((3 ^ (3 * r + 3) : ℕ) : ℚ) / ((((1 + 4 * l) ^ 2 : ℕ) : ℚ))) := by
          rw [Nat.cast_pow, Nat.cast_pow, pow_add]
          push_cast
          have hne4l : (1 : ℚ) + 4 * (l : ℚ) ≠ 0 := by positivity
          field_simp [hne4l]
        have hnum0 : (((3 ^ (3 * r + 3) : ℕ) : ℚ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
        have hden0 : ((((1 + 4 * l) ^ 2 : ℕ) : ℚ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (pow_ne_zero 2 (by omega))
        rw [heq, padicValRat.div hnum0 hden0, padicValRat.of_nat, padicValRat.of_nat,
          Nat.multiplicity_prime_pow (3 * r + 3),
          Nat.multiplicity_pow (1 + 4 * l)]
        omega
      have hC_int : Rat.IsModIntegral (3 ^ (r + 3))
          (if (-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r < (3 ^ r + 1) / 2 ∨
              l < (-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r - (3 ^ r - 1) / 2 then 1
           else (2 * (3 / 4 : ℚ) - 1) / (2 * (3 / 4 : ℚ) + 1)) := by
        split_ifs
        · exact Rat.isModIntegral_one _
        · exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by decide)
            (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 5 3))
            (show (2 * (3 / 4 : ℚ) - 1) / (2 * (3 / 4 : ℚ) + 1) =
              ((1 : ℤ) : ℚ) / ((5 : ℕ) : ℚ) by norm_num)).1
      have hm := Rat.QModEq.mul_left hC_int hterm_zero
      rw [mul_zero] at hm
      exact hm.congr (by ring) rfl
    set a := (-PadicInt.ofRat 3 (1 / 4 : ℚ)).appr r
    have hα_a : (1 / 4 : ℚ) + (a : ℚ) = (3 / 4 : ℚ) * (3 : ℚ) ^ r := by
      have h := dworkDashRatIter_eq_add_appr_div_pow (c := 1) (d := 4) (s := 3) (p := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hp3 hr1
      rw [halpha, dworkDashRatIter_quarter_odd hp3 hr_odd] at h
      have hmul := congrArg (· * (3 : ℚ) ^ r) h
      dsimp only [a] at hmul ⊢
      push_cast at hmul
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      exact hmul.symm
    have htele : (∑ k ∈ Finset.range (3 ^ r), wzF (1 / 4) k) =
        (∑ k ∈ Finset.range (3 ^ r), wzF ((3 / 4 : ℚ) * (3 : ℚ) ^ r) k) -
          ∑ l ∈ Finset.range a, wzG ((1 / 4 : ℚ) + (l : ℚ)) (3 ^ r) := by
      have hwz : ∑ l ∈ Finset.range a, ∑ k ∈ Finset.range (3 ^ r),
            (wzF ((1 / 4 : ℚ) + (l : ℚ) + 1) k - wzF ((1 / 4 : ℚ) + (l : ℚ)) k) =
          ∑ l ∈ Finset.range a, ∑ k ∈ Finset.range (3 ^ r),
            (wzG ((1 / 4 : ℚ) + (l : ℚ)) (k + 1) - wzG ((1 / 4 : ℚ) + (l : ℚ)) k) := by
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        refine wzF_sub_eq_wzG_sub (by positivity) (fun n ↦ by positivity) k
      have hlhs : ∑ l ∈ Finset.range a, ∑ k ∈ Finset.range (3 ^ r),
            (wzF ((1 / 4 : ℚ) + (l : ℚ) + 1) k - wzF ((1 / 4 : ℚ) + (l : ℚ)) k) =
          (∑ k ∈ Finset.range (3 ^ r), wzF ((3 / 4 : ℚ) * (3 : ℚ) ^ r) k) -
            ∑ k ∈ Finset.range (3 ^ r), wzF (1 / 4) k := by
        rw [Finset.sum_comm]
        have hinner : ∀ k ∈ Finset.range (3 ^ r),
            ∑ l ∈ Finset.range a,
              (wzF ((1 / 4 : ℚ) + (l : ℚ) + 1) k - wzF ((1 / 4 : ℚ) + (l : ℚ)) k) =
              wzF ((3 / 4 : ℚ) * (3 : ℚ) ^ r) k - wzF (1 / 4) k := by
          intro k _
          have ht := Finset.sum_range_sub (fun l ↦ wzF ((1 / 4 : ℚ) + (l : ℚ)) k) a
          simp only [Nat.cast_add, Nat.cast_one, ← add_assoc, Nat.cast_zero, add_zero] at ht
          rw [ht, hα_a]
        rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
      have hrhs : ∑ l ∈ Finset.range a, ∑ k ∈ Finset.range (3 ^ r),
            (wzG ((1 / 4 : ℚ) + (l : ℚ)) (k + 1) - wzG ((1 / 4 : ℚ) + (l : ℚ)) k) =
          ∑ l ∈ Finset.range a, wzG ((1 / 4 : ℚ) + (l : ℚ)) (3 ^ r) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_range_sub (fun k ↦ wzG ((1 / 4 : ℚ) + (l : ℚ)) k) (3 ^ r), wzG_zero,
          sub_zero]
      rw [hlhs, hrhs] at hwz
      linarith
    have hF14 : Rat.QModEq (3 ^ (r + 3))
        (∑ k ∈ Finset.range (3 ^ r), wzF (1 / 4) k) ((3 / 4 : ℚ) * (3 : ℚ) ^ r) := by
      rw [htele]
      have hsub := hF_mod.sub hG_mod
      simpa only [sub_zero] using hsub
    have hsum_eq : (∑ k ∈ Finset.range (3 ^ r),
        (8 * (k : ℚ) + 1) *
          (NumberTheory.ratPochhammer (1 / 4) k ^ 3 * NumberTheory.ratPochhammer (1 / 2) k) /
          (NumberTheory.ratPochhammer 1 k ^ 3 * NumberTheory.ratPochhammer (3 / 4) k)) =
        4 * ∑ k ∈ Finset.range (3 ^ r), wzF (1 / 4) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [wzF_def]
      rw [show (1 : ℚ) / 2 + 1 / 4 = 3 / 4 by norm_num]
      have h1_ne : NumberTheory.ratPochhammer 1 k ≠ 0 := ratPochhammer_one_ne_zero k
      have h34_ne : NumberTheory.ratPochhammer (3 / 4) k ≠ 0 := by
        rw [show (3 : ℚ) / 4 = 1 / 2 + 1 / 4 by norm_num]
        exact ratPochhammer_half_add_ne_zero (fun n ↦ by positivity) k
      field_simp [h1_ne, h34_ne]
      ring
    have hmain3 := Rat.QModEq.mul_left (Rat.isModIntegral_natCast (3 ^ (r + 3)) 4) hF14
    rw [hsum_eq]
    have htail3 := hv_harm ((3 ^ r - 3) / 4) (by
      have : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
      omega)
    have hcomb := hmain3.add htail3.symm
    refine hcomb.congr (by ring) (by ring)
  · have hmod4 : p % 4 = 3 := hp3
    have hp5 : 5 ≤ p := by
      have := hp.out.two_le
      omega
    have hunred := sum_quarter_three_quarter_modEq_unreduced hp5 hp3 hr_odd
    rcases hr_odd with ⟨m, rfl⟩
    have hred1 := (harmonic_quarter_prime_pow_reduce hp5 hp3 m).mul_prime_pow_modulus
      (k := 2 * m + 1) (m := 3) (by omega)
    have h0_sum : Rat.QModEq (p ^ 1)
        (NumberTheory.quadraticHarmonic ((p - 3) / 4) +
          NumberTheory.quadraticHarmonic ((3 * p - 1) / 4)) 0 := by
      rw [pow_one]
      exact harmonic_quarter_add_three_quarter_modEq_zero hp5 hp3
    have hred2 := h0_sum.mul_prime_pow_modulus (k := 2 * m + 3) (m := 1) le_rfl
    have hc27 : Rat.IsModIntegral (p ^ ((2 * m + 1) + 3)) (27 / 4 : ℚ) := by
      have hcop : Nat.Coprime 4 (p ^ ((2 * m + 1) + 3)) :=
        ((hp.out.coprime_iff_not_dvd.mpr fun h4 ↦ by
          have : p ≤ 4 := Nat.le_of_dvd (by decide) h4; omega).symm).pow_right _
      exact (Rat.isModIntegral_and_dvd_num_of_eq_div (by decide) hcop
        (show (27 / 4 : ℚ) = ((27 : ℤ) : ℚ) / ((4 : ℕ) : ℚ) by norm_num)).1
    have hstep1 : Rat.QModEq (p ^ ((2 * m + 1) + 3))
        ((27 / 4 : ℚ) * (p : ℚ) ^ (3 * (2 * m + 1)) *
          NumberTheory.quadraticHarmonic ((p ^ (2 * m + 1) - 3) / 4))
        ((27 / 4 : ℚ) * (p : ℚ) ^ ((2 * m + 1) + 2) *
          NumberTheory.quadraticHarmonic ((p - 3) / 4)) := by
      have hm := Rat.QModEq.mul_left hc27 hred1
      refine hm.congr ?_ ?_
      · have hpow : (p : ℚ) ^ (2 * m + 1) * (p : ℚ) ^ (2 * (2 * m + 1)) =
            (p : ℚ) ^ (3 * (2 * m + 1)) := by
          rw [← pow_add]; congr 1; omega
        linear_combination (27 / 4 : ℚ) *
          NumberTheory.quadraticHarmonic ((p ^ (2 * m + 1) - 3) / 4) * hpow
      · have hpow : (p : ℚ) ^ (2 * m + 1) * (p : ℚ) ^ 2 = (p : ℚ) ^ ((2 * m + 1) + 2) := by
          rw [← pow_add]
        linear_combination (27 / 4 : ℚ) * NumberTheory.quadraticHarmonic ((p - 3) / 4) * hpow
    have hstep2 : Rat.QModEq (p ^ ((2 * m + 1) + 3))
        ((27 / 4 : ℚ) * (p : ℚ) ^ ((2 * m + 1) + 2) *
          NumberTheory.quadraticHarmonic ((p - 3) / 4))
        (-(27 / 4 : ℚ) * (p : ℚ) ^ ((2 * m + 1) + 2) *
          NumberTheory.quadraticHarmonic ((3 * p - 1) / 4)) := by
      have hm := Rat.QModEq.mul_left hc27 hred2
      simp only [mul_zero] at hm
      have h0 : Rat.QModEq (p ^ ((2 * m + 1) + 3))
          ((27 / 4 : ℚ) * (p : ℚ) ^ ((2 * m + 1) + 2) *
            NumberTheory.quadraticHarmonic ((p - 3) / 4) +
          (27 / 4 : ℚ) * (p : ℚ) ^ ((2 * m + 1) + 2) *
            NumberTheory.quadraticHarmonic ((3 * p - 1) / 4)) 0 := by
        refine hm.congr ?_ rfl
        have hpow : (p : ℚ) ^ (2 * m + 3) = (p : ℚ) ^ ((2 * m + 1) + 2) := by congr 1
        linear_combination (27 / 4 : ℚ) *
          (NumberTheory.quadraticHarmonic ((p - 3) / 4) +
            NumberTheory.quadraticHarmonic ((3 * p - 1) / 4)) * hpow
      have hsub := h0.sub (Rat.QModEq.refl (p ^ ((2 * m + 1) + 3))
        ((27 / 4 : ℚ) * (p : ℚ) ^ ((2 * m + 1) + 2) *
          NumberTheory.quadraticHarmonic ((3 * p - 1) / 4)))
      exact hsub.congr (by ring) (by ring)
    have htail_eq := hstep1.trans hstep2
    refine hunred.trans ?_
    have hcomb := (Rat.QModEq.refl (p ^ ((2 * m + 1) + 3))
      (3 * (p : ℚ) ^ (2 * m + 1))).add htail_eq.symm
    exact hcomb.congr (by ring) (by ring)

/-! ### Joint Non-Vacuity Witness for Theorem 1.1 -/

/-- **Joint Non-Vacuity Witness for Theorem 1.1**: the parameters
$(c, d, s, p, r) = (1, 4, 3, 7, 1)$ satisfy every hypothesis of `sum_wzF_modEq` (including
primality of $p = 7 \ge 5$, $7 \equiv 3 \pmod 4$, $\gcd(1 \cdot 3, 4) = 1$, and
$(1/2 + 1/4)^{*_1}(1/2 + (1/4)^{*_1}) = 5/16 \not\equiv 0 \pmod 7$), and Theorem 1.1 yields
$$\sum_{k=0}^6 (2k + \tfrac{1}{4})
\frac{(\frac{1}{4})_k^3 (\frac{1}{2})_k}{(1)_k^3 (\frac{3}{4})_k}
\equiv \frac{21}{4} - \frac{27}{16} \cdot 343 \cdot H_5^{(2)} \pmod{7^4}.$$ -/
theorem exists_theorem_one_witness :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let c : ℕ := 1; let d : ℕ := 4; let s : ℕ := 3; let p : ℕ := 7; let r : ℕ := 1
    let α := (c : ℚ) / (d : ℚ)
    2 ≤ d ∧ 1 ≤ c ∧ c ≤ d ∧ 1 ≤ s ∧ s ≤ d ∧ Nat.Coprime (c * s) d ∧
    5 ≤ p ∧ p ≡ s [MOD d] ∧ 1 ≤ r ∧
    ¬ Rat.QModEq p
      (dworkDashRatIter p r (1 / 2 + α) * (1 / 2 + dworkDashRatIter p r α)) 0 ∧
    Rat.QModEq (p ^ (r + 3))
      (∑ k ∈ Finset.range (p ^ r), wzF α k)
      (dworkDashRatIter p r α * (p : ℚ) ^ r -
        (dworkDashRatIter p r α ^ 3 / dworkDashRatIter p r (1 / 2 + α)) * (p : ℚ) ^ (r + 2) *
          NumberTheory.quadraticHarmonic (dashShiftDiff c d s p r (r - 1))) := by
  let h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hnondeg : ¬ Rat.QModEq 7
      (dworkDashRatIter 7 1 (1 / 2 + ((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)) *
        (1 / 2 + dworkDashRatIter 7 1 (((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ)))) 0 := by
    rw [show 1 / 2 + ((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = 3 / 4 by norm_num,
      show ((1 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = 1 / 4 by norm_num,
      dworkDashRatIter_three_quarter_odd (by decide : 7 ≡ 3 [MOD 4]) (by decide : Odd 1),
      dworkDashRatIter_quarter_odd (by decide : 7 ≡ 3 [MOD 4]) (by decide : Odd 1)]
    norm_num [Rat.qModEq_iff]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, hnondeg, ?_⟩
  exact sum_wzF_modEq (c := 1) (d := 4) (s := 3) (p := 7) (r := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hnondeg

end Papers.arxiv_2602_13001
