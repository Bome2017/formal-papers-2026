module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. P. Thejitha, S. N. Fathima, "Overcolored
   Partition Restricted by Parity of the Parts", arXiv:2603.01669 (v3),
   https://arxiv.org/abs/2603.01669. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01669.Defs
import Papers.arxiv_2603_01669.ThetaDissection
import Papers.arxiv_2603_01669.ModFourEight
import Papers.arxiv_2603_01669.TwoPowerFamilies

/-!
# Congruences Modulo $2$, $4$, and $8$ for Parity-Restricted Overcolored Partitions

Formalizes all nine congruences of Theorem 1.5 (`\label{t1}`) and their Section 4 proofs from
`Paper_4.tex` (`arXiv:2603.01669v3`) on canonical carriers under
standard Lean axioms:

- Modulo $2$ parity for all $n \ge 1$ (`\eqref{e1.151}`), proved from Lemma 3.1 (`\label{cai}`).
- Infinite families modulo $4$ in progressions $4n + 2$ and $4n + 3$ (`\eqref{e1.52}`,
  `\eqref{e1.53}`), proved via the $2$-dissections `\eqref{e2n}` and `\eqref{e21n}`.
- Infinite families modulo $4$ in progressions $3n + 1$, $3n + 2$, $9n + 3$, and $9n + 6$
  (`\eqref{e3n1m4}`–`\eqref{e9n6m4}`), proved from Theorem 1.3 (`\label{tmod4}`).
- Infinite families modulo $8$ in progressions $9n + 3$ and $9n + 6$ (`\eqref{e9n3m8}`,
  `\eqref{e9n6m8}`), proved from repaired Theorem 1.4 (`\label{tmod8}`).

## Main declarations

- `Papers.«arxiv-2603.01669».overcoloredCount_mod_two`: $\bar{a}_{r,s}(n) \equiv 0 \pmod 2$ for
  $n \ge 1$.
- `Papers.«arxiv-2603.01669».overcoloredCount_four_mul_add_two_mod_four`,
  `Papers.«arxiv-2603.01669».overcoloredCount_four_mul_add_two_mod_four_of_int`:
  $\bar{a}_{r,s}(4n+2) \equiv 0 \pmod 4$ when $r + s$ is even.
- `Papers.«arxiv-2603.01669».overcoloredCount_even_odd_four_mul_add_three_mod_four`:
  $\bar{a}_{2j, 2i+1}(4n+3) \equiv 0 \pmod 4$.
- `Papers.«arxiv-2603.01669».overcoloredCount_three_mul_add_one_mod_four`:
  $\bar{a}_{r, 2i}(3n+1) \equiv 0 \pmod 4$.
- `Papers.«arxiv-2603.01669».overcoloredCount_three_mul_add_two_mod_four`,
  `Papers.«arxiv-2603.01669».overcoloredCount_three_mul_add_two_mod_four_of_int`:
  $\bar{a}_{r,s}(3n+2) \equiv 0 \pmod 4$ when $r + s$ is even.
- `Papers.«arxiv-2603.01669».overcoloredCount_nine_mul_add_three_mod_four`,
  `Papers.«arxiv-2603.01669».overcoloredCount_nine_mul_add_six_mod_four`:
  $\bar{a}_{r,s}(9n+3) \equiv 0 \pmod 4$ and $\bar{a}_{r,s}(9n+6) \equiv 0 \pmod 4$.
- `Papers.«arxiv-2603.01669».overcoloredCount_odd_nine_mul_add_three_mod_eight`,
  `Papers.«arxiv-2603.01669».overcoloredCount_odd_nine_mul_add_six_mod_eight`:
  $\bar{a}_{2j+1, s}(9n+3) \equiv 0 \pmod 8$ and $\bar{a}_{2j+1, s}(9n+6) \equiv 0 \pmod 8$.

## Source correspondence

Corresponds to Theorem 1.5 (`\label{t1}`, `L210–223`) and its Section 4 proof (`L360–414`) in
`Paper_4.tex` (`arXiv:2603.01669v3`):
- `L213` (`\eqref{e1.151}`), `L361`: `overcoloredCount_mod_two` (retaining the sharp `1 ≤ n`
  hypothesis because `overcoloredCount r s 0 = 1`).
- `L214` (`\eqref{e1.52}`), `L383–391`: `overcoloredCount_four_mul_add_two_mod_four`,
  `overcoloredCount_four_mul_add_two_mod_four_of_int` (generalizing `1 ≤ n, r, s` to `ℕ`).
- `L215` (`\eqref{e1.53}`), `L392–405`: `overcoloredCount_even_odd_four_mul_add_three_mod_four`
  (generalizing `1 ≤ n, i, j` to `ℕ`).
- `L216` (`\eqref{e3n1m4}`), `L407`: `overcoloredCount_three_mul_add_one_mod_four` (generalizing
  `1 ≤ n, r, i` to `ℕ`).
- `L217` (`\eqref{e3n2m4}`), `L408`: `overcoloredCount_three_mul_add_two_mod_four`,
  `overcoloredCount_three_mul_add_two_mod_four_of_int` (generalizing `1 ≤ n, r, s` to `ℕ`).
- `L218–219` (`\eqref{e9n3m4}`, `\eqref{e9n6m4}`), `L409–410`:
  `overcoloredCount_nine_mul_add_three_mod_four`, `overcoloredCount_nine_mul_add_six_mod_four`
  (generalizing `1 ≤ n, r, s` to `ℕ`).
- `L220–221` (`\eqref{e9n3m8}`, `\eqref{e9n6m8}`), `L411–413`:
  `overcoloredCount_odd_nine_mul_add_three_mod_eight`,
  `overcoloredCount_odd_nine_mul_add_six_mod_eight` (generalizing `1 ≤ n, j, s` to `ℕ`).

## Formalization notes

All nine congruences of Theorem 1.5 (`\label{t1}`) hold as stated (and generalize to `0` where
indicated). In Section 4 (`v3`), `L394` and `L403` now match `\eqref{e21n}`, `L410` still prints
`3(3n+4)` and `3(6n+2)` instead of `3(3n+2)` and `3(6n+4)`, and `L411–413` appeal to
Theorem 1.4 (`\label{tmod8}`), whose `v3` statement (`L204`) omits `s` from `4 s (r + s)` (needed
for even `s` in `\eqref{e9n3m8}` and `\eqref{e9n6m8}`); our Lean proofs use the exact modulo-8
identity `overcoloredCount_mod8` in `ModFourEight`.
-/

public section

namespace Papers.arxiv_2603_01669

open PowerSeries

/-! ### Private Dissection, Binomial, and Modular Arithmetic Helpers -/

section Helpers

private lemma eulerPow_two_mul_eq_expand_two {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : b = 2 * a) (z : ℤ) :
    eulerPow R b hb z = expand 2 (NeZero.ne 2) (eulerPow R a ha z) := by
  rw [expand_eulerPow]
  exact eulerPow_congr_index (R := R) hb (mul_ne_zero (NeZero.ne 2) ha) hab z

private lemma expand_two_four_eulerPow {R : Type*} [CommRing R] (a b c d : ℤ) :
    eulerPow R 4 (NeZero.ne 4) a * eulerPow R 8 (NeZero.ne 8) b *
        eulerPow R 2 (NeZero.ne 2) c * eulerPow R 16 (NeZero.ne 16) d =
      expand 2 (NeZero.ne 2)
        (eulerPow R 2 (NeZero.ne 2) a * eulerPow R 4 (NeZero.ne 4) b *
          eulerPow R 1 one_ne_zero c * eulerPow R 8 (NeZero.ne 8) d) := by
  simp only [map_mul]
  rw [← eulerPow_two_mul_eq_expand_two (NeZero.ne 2) (NeZero.ne 4) rfl,
    ← eulerPow_two_mul_eq_expand_two (NeZero.ne 4) (NeZero.ne 8) rfl,
    ← eulerPow_two_mul_eq_expand_two one_ne_zero (NeZero.ne 2) rfl,
    ← eulerPow_two_mul_eq_expand_two (NeZero.ne 8) (NeZero.ne 16) rfl]

private lemma sum_range_succ_nsmul_zmod_eq {d N : ℕ} (c : ℕ → ℕ)
    (f : ℕ → (ZMod d)⟦X⟧) (hc : ∀ m, 1 ≤ m → d ∣ c m) :
    ∑ m ∈ Finset.range (N + 1), (c m : ℕ) • f m = (c 0 : ℕ) • f 0 := by
  rw [Finset.sum_range_succ']
  have hzero : ∑ m ∈ Finset.range N, (c (m + 1) : ℕ) • f (m + 1) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    obtain ⟨q, hq⟩ := hc (m + 1) (Nat.succ_pos m)
    rw [hq, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul (ZMod d) d, ZMod.natCast_self,
      zero_smul, smul_zero]
  rw [hzero, zero_add]

private lemma sum_range_succ_two_nsmul_zmod_eq {d N : ℕ} (c : ℕ → ℕ)
    (f : ℕ → (ZMod d)⟦X⟧) (hc : ∀ m, 1 ≤ m → d ∣ 2 * c m) :
    (2 : ℕ) • ∑ m ∈ Finset.range (N + 1), (c m : ℕ) • f m = (2 * c 0 : ℕ) • f 0 := by
  rw [Finset.smul_sum]
  simp_rw [← mul_smul]
  exact sum_range_succ_nsmul_zmod_eq (fun m ↦ 2 * c m) f hc

private lemma two_smul_mul_mul_eq_two_smul {R : Type*} [CommRing R] (P S₁ S₂ : R⟦X⟧)
    (h1 : (2 : ℕ) • S₁ = (2 : ℕ) • (1 : R⟦X⟧))
    (h2 : (2 : ℕ) • S₂ = (2 : ℕ) • (1 : R⟦X⟧)) :
    (2 : ℕ) • (P * S₁ * S₂) = (2 : ℕ) • P := by
  calc (2 : ℕ) • (P * S₁ * S₂)
      = P * ((2 : ℕ) • S₁) * S₂ := by simp only [nsmul_eq_mul]; ring
    _ = P * ((2 : ℕ) • 1) * S₂ := by rw [h1]
    _ = P * ((2 : ℕ) • S₂) := by simp only [nsmul_eq_mul]; ring
    _ = P * ((2 : ℕ) • 1) := by rw [h2]
    _ = (2 : ℕ) • P := by simp only [nsmul_eq_mul]; ring

private lemma modEq_zero_of_coeff_map_eq_zero {d m : ℕ} {f : ℤ⟦X⟧}
    (h : coeff m (PowerSeries.map (Int.castRingHom (ZMod d)) f) = 0) :
    coeff m f ≡ 0 [ZMOD (d : ℕ)] := by
  rw [coeff_map, Int.coe_castRingHom] at h
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  exact h

private lemma modEq_zero_of_dissect_two_zero_one {d : ℕ} {f : ℤ⟦X⟧}
    (h : dissect 2 1 (dissect 2 0 (PowerSeries.map (Int.castRingHom (ZMod d)) f)) = 0)
    (n : ℕ) : coeff (4 * n + 2) f ≡ 0 [ZMOD (d : ℕ)] :=
  modEq_zero_of_coeff_map_eq_zero (by
    simpa only [coeff_dissect, map_zero, show 2 * (2 * n + 1) + 0 = 4 * n + 2 by ring] using
      congrArg (coeff n) h)

private lemma modEq_zero_of_dissect_two_one_one {d : ℕ} {f : ℤ⟦X⟧}
    (h : dissect 2 1 (dissect 2 1 (PowerSeries.map (Int.castRingHom (ZMod d)) f)) = 0)
    (n : ℕ) : coeff (4 * n + 3) f ≡ 0 [ZMOD (d : ℕ)] :=
  modEq_zero_of_coeff_map_eq_zero (by
    simpa only [coeff_dissect, map_zero, show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring] using
      congrArg (coeff n) h)

private lemma three_mul_add_one_ne_two_mul_sq (n : ℕ) (k : ℤ) :
    ((3 * n + 1 : ℕ) : ℤ) ≠ 2 * k ^ 2 := by
  intro h
  have hz := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at hz
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_add] at hz
  have hne : ∀ x : ZMod 3, (1 : ZMod 3) ≠ 2 * x ^ 2 := by decide
  exact hne (k : ZMod 3) hz

private lemma three_mul_add_two_ne_sq (n : ℕ) (k : ℤ) :
    ((3 * n + 2 : ℕ) : ℤ) ≠ k ^ 2 := by
  intro h
  have hz := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at hz
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_add] at hz
  have hne : ∀ x : ZMod 3, (2 : ZMod 3) ≠ x ^ 2 := by decide
  exact hne (k : ZMod 3) hz

private lemma not_mul_sq_of_three_dvd_not_nine_dvd {m c : ℕ}
    (hc : c = 1 ∨ c = 2 ∨ c = 4) (h3 : 3 ∣ m) (h9 : ¬ 9 ∣ m) :
    ¬ ∃ k : ℤ, (m : ℤ) = (c : ℤ) * k ^ 2 := by
  rintro ⟨k, hk⟩
  have hm9 : m % 9 = 3 ∨ m % 9 = 6 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h3 h9
    omega
  have hz : ((m : ℕ) : ZMod 9) = ((c : ℕ) : ZMod 9) * (k : ZMod 9) ^ 2 := by
    have h := congrArg (Int.cast : ℤ → ZMod 9) hk
    simpa using h
  have hmod : ((m : ℕ) : ZMod 9) = ((m % 9 : ℕ) : ZMod 9) := by
    conv_lhs => rw [← Nat.div_add_mod m 9]
    push_cast
    rw [show (9 : ZMod 9) = 0 by decide, zero_mul, zero_add]
  rw [hmod] at hz
  have hbad : ∀ x : ZMod 9,
      (3 : ZMod 9) ≠ 1 * x ^ 2 ∧ (6 : ZMod 9) ≠ 1 * x ^ 2 ∧
      (3 : ZMod 9) ≠ 2 * x ^ 2 ∧ (6 : ZMod 9) ≠ 2 * x ^ 2 ∧
      (3 : ZMod 9) ≠ 4 * x ^ 2 ∧ (6 : ZMod 9) ≠ 4 * x ^ 2 := by decide
  rcases hm9 with hm3 | hm6 <;> rcases hc with rfl | rfl | rfl
  · exact (hbad (k : ZMod 9)).1 (by simpa [hm3] using hz)
  · exact (hbad (k : ZMod 9)).2.2.1 (by simpa [hm3] using hz)
  · exact (hbad (k : ZMod 9)).2.2.2.2.1 (by simpa [hm3] using hz)
  · exact (hbad (k : ZMod 9)).2.1 (by simpa [hm6] using hz)
  · exact (hbad (k : ZMod 9)).2.2.2.1 (by simpa [hm6] using hz)
  · exact (hbad (k : ZMod 9)).2.2.2.2.2 (by simpa [hm6] using hz)

private lemma overcoloredCount_mod4_of_three_dvd_not_nine_dvd (r s : ℕ) {m : ℕ}
    (hm : 1 ≤ m) (h3 : 3 ∣ m) (h9 : ¬ 9 ∣ m) :
    (overcoloredCount r s m : ℤ) ≡ 0 [ZMOD 4] :=
  (overcoloredCount_mod4 (r := r) (s := s) hm).2.2
    (by simpa using not_mul_sq_of_three_dvd_not_nine_dvd (Or.inl rfl) h3 h9)
    (not_mul_sq_of_three_dvd_not_nine_dvd (Or.inr (Or.inl rfl)) h3 h9)

private lemma overcoloredCount_odd_mod8_of_three_dvd_not_nine_dvd (j s : ℕ) {m : ℕ}
    (hm : 1 ≤ m) (h3 : 3 ∣ m) (h9 : ¬ 9 ∣ m) :
    (overcoloredCount (2 * j + 1) s m : ℤ) ≡ 0 [ZMOD 8] := by
  classical
  have hmod := overcoloredCount_mod8 (r := 2 * j + 1) (s := s) hm
  have h1 : ¬ ∃ k : ℤ, (m : ℤ) = k ^ 2 := by
    simpa using not_mul_sq_of_three_dvd_not_nine_dvd (Or.inl rfl) h3 h9
  have h2 : ¬ ∃ k : ℤ, (m : ℤ) = 2 * (2 * k) ^ 2 := by
    rintro ⟨k, hk⟩
    exact not_mul_sq_of_three_dvd_not_nine_dvd (Or.inr (Or.inl rfl)) h3 h9 ⟨2 * k, hk⟩
  have h3' : ¬ ∃ k : ℤ, (m : ℤ) = 2 * (2 * k - 1) ^ 2 := by
    rintro ⟨k, hk⟩
    exact not_mul_sq_of_three_dvd_not_nine_dvd (Or.inr (Or.inl rfl)) h3 h9 ⟨2 * k - 1, hk⟩
  have h4 : ¬ ∃ k : ℤ, (m : ℤ) = 4 * k ^ 2 :=
    not_mul_sq_of_three_dvd_not_nine_dvd (Or.inr (Or.inr rfl)) h3 h9
  simp only [h1, h2, h3', h4, ↓reduceIte, zero_add] at hmod
  have hev : Even (s * ((2 * j + 1) + s)) := by
    rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (2 * j + 1 + (t + t)), by ring⟩
    · exact ⟨(2 * t + 1) * (j + t + 1), by ring⟩
  obtain ⟨t, ht⟩ := hev
  refine hmod.trans (Int.modEq_zero_iff_dvd.mpr ⟨(t : ℤ) * (sqAddTwoSqRepCount m : ℤ), ?_⟩)
  have hmul : (s : ℤ) * ((2 * j + 1 : ℕ) + s) = 2 * (t : ℤ) := by
    exact_mod_cast (by rw [ht]; ring : s * (2 * j + 1 + s) = 2 * t)
  calc 4 * (s : ℤ) * ((2 * j + 1 : ℕ) + s) * (sqAddTwoSqRepCount m : ℤ)
      = 4 * ((s : ℤ) * ((2 * j + 1 : ℕ) + s)) * (sqAddTwoSqRepCount m : ℤ) := by ring
    _ = 4 * (2 * (t : ℤ)) * (sqAddTwoSqRepCount m : ℤ) := by rw [hmul]
    _ = 8 * ((t : ℤ) * (sqAddTwoSqRepCount m : ℤ)) := by ring

end Helpers

/-! ### Congruences Modulo $2$, $4$, and $8$ -/

section TheoremOneFive

/-- For all $r, s \in \mathbb{N}$ and $n \ge 1$, $\bar{a}_{r,s}(n) \equiv 0 \pmod 2$. -/
theorem overcoloredCount_mod_two (r s n : ℕ) (hn : 1 ≤ n) :
    (overcoloredCount r s n : ℤ) ≡ 0 [ZMOD 2] := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  have hcoeff := coeff_overcoloredSeries_eq_coeff_partial_prod (ZMod 2) r s (n + 1) n
    (by omega) (lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_self Nat.one_lt_two))
  have hphi : ramanujanPhi (ZMod 2) = 1 := by
    have h := ramanujanPhi_pow_two_pow_zmod 0
    simp only [pow_zero, pow_one] at h
    exact h
  have hprod : (∏ i ∈ Finset.Ico 1 (n + 1),
      expand (2 ^ i) (pow_ne_zero i (NeZero.ne 2))
        (ramanujanPhiPow (ZMod 2) (((r : ℤ) + s) * (2 ^ (i - 1) : ℕ)))) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hz : ramanujanPhiPow (ZMod 2) (((r : ℤ) + s) * (2 ^ (i - 1) : ℕ)) = 1 := by
      have h := ramanujanPhiPow_mul_two_pow_zmod 0 (((r : ℤ) + s) * (2 ^ (i - 1) : ℕ))
      simp only [pow_zero, Nat.cast_one, mul_one] at h
      exact h
    rw [hz, map_one]
  rw [coeff_overcoloredSeries, hphi, one_pow, hprod, mul_one, coeff_one,
    ite_eq_right_iff.mpr (by omega)] at hcoeff
  simpa using hcoeff

/-- For all $r, s, n \in \mathbb{N}$ with $r + s$ even,
$\bar{a}_{r,s}(4n + 2) \equiv 0 \pmod 4$. -/
theorem overcoloredCount_four_mul_add_two_mod_four (r s : ℕ) (hrs : Even (r + s)) (n : ℕ) :
    (overcoloredCount r s (4 * n + 2) : ℤ) ≡ 0 [ZMOD 4] := by
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_two_zero_one ?_ n
  rw [map_overcoloredSeries, dissect_two_zero_overcoloredSeries_eq]
  have hs1 :
      (∑ m ∈ Finset.range (s / 2 + 1),
        (s.choose (2 * m) * 2 ^ (2 * m) : ℕ) •
          (X ^ m * eulerPow (ZMod 4) 2 (NeZero.ne 2) (4 * (m : ℤ)) *
            eulerPow (ZMod 4) 8 (NeZero.ne 8) (8 * (m : ℤ)) *
            eulerPow (ZMod 4) 4 (NeZero.ne 4) (-12 * (m : ℤ)))) = 1 := by
    rw [sum_range_succ_nsmul_zmod_eq]
    · simp
    · intro m hm
      have h4 : 4 ∣ 2 ^ (2 * m) := by
        simpa only [show 2 ^ 2 = 4 by decide] using Nat.pow_dvd_pow 2 (by omega : 2 ≤ 2 * m)
      exact dvd_mul_of_dvd_right h4 _
  have hsr : 2 ^ 1 ∣ s + r := by
    rw [pow_one, add_comm]
    exact even_iff_two_dvd.mp hrs
  have hs2 :
      (∑ l ∈ Finset.range (s + r + 1),
        ((s + r).choose l * 2 ^ l : ℕ) •
          (X ^ l * eulerPow (ZMod 4) 4 (NeZero.ne 4) (2 * (l : ℤ)) *
            eulerPow (ZMod 4) 16 (NeZero.ne 16) (4 * (l : ℤ)) *
            eulerPow (ZMod 4) 8 (NeZero.ne 8) (-6 * (l : ℤ)))) = 1 := by
    rw [sum_range_succ_nsmul_zmod_eq]
    · simp
    · intro l hl
      simpa only [show 2 ^ (1 + 1) = 4 by decide] using two_pow_dvd_choose_mul_two_pow hsr hl
  rw [hs1, hs2, mul_one, mul_one, expand_two_four_eulerPow]
  exact dissect_expand_of_pos_of_lt (NeZero.ne 2) one_pos (by decide) _

/-- Integer-parameter form: if $(r : \mathbb{Z}) + s = 2 k$, then
$\bar{a}_{r,s}(4n + 2) \equiv 0 \pmod 4$. -/
theorem overcoloredCount_four_mul_add_two_mod_four_of_int (r s : ℕ) (k : ℤ)
    (hrs : (r : ℤ) + s = 2 * k) (n : ℕ) :
    (overcoloredCount r s (4 * n + 2) : ℤ) ≡ 0 [ZMOD 4] :=
  overcoloredCount_four_mul_add_two_mod_four r s
    (even_iff_two_dvd.mpr ⟨k.natAbs, by omega⟩) n

/-- For all $j, i, n \in \mathbb{N}$, $\bar{a}_{2j, 2i+1}(4n + 3) \equiv 0 \pmod 4$. -/
theorem overcoloredCount_even_odd_four_mul_add_three_mod_four (j i n : ℕ) :
    (overcoloredCount (2 * j) (2 * i + 1) (4 * n + 3) : ℤ) ≡ 0 [ZMOD 4] := by
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_two_one_one ?_ n
  rw [map_overcoloredSeries, dissect_two_one_overcoloredSeries_eq]
  have hs1 :
      (2 : ℕ) • ∑ m ∈ Finset.range ((2 * i + 1 + 1) / 2),
        ((2 * i + 1).choose (2 * m + 1) * 2 ^ (2 * m) : ℕ) •
          (X ^ m * eulerPow (ZMod 4) 2 (NeZero.ne 2) (4 * (m : ℤ)) *
            eulerPow (ZMod 4) 8 (NeZero.ne 8) (8 * (m : ℤ)) *
            eulerPow (ZMod 4) 4 (NeZero.ne 4) (-12 * (m : ℤ))) =
        (2 : ℕ) • (1 : (ZMod 4)⟦X⟧) := by
    rw [show (2 * i + 1 + 1) / 2 = i + 1 by omega, sum_range_succ_two_nsmul_zmod_eq]
    · have h2 : (2 * (2 * i + 1) : ℕ) • (1 : (ZMod 4)⟦X⟧) = (2 : ℕ) • (1 : (ZMod 4)⟦X⟧) := by
        rw [show 2 * (2 * i + 1) = 4 * i + 2 by ring, add_nsmul, mul_nsmul,
          ← Nat.cast_smul_eq_nsmul (ZMod 4) 4, ZMod.natCast_self, zero_smul, smul_zero, zero_add]
      simpa only [mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one,
        Nat.cast_zero, eulerPow_zero, pow_zero] using h2
    · intro m hm
      have h2 : 2 ∣ 2 ^ (2 * m) := Nat.pow_dvd_pow 2 (by omega : 1 ≤ 2 * m)
      have h4 : 4 ∣ 2 * 2 ^ (2 * m) := by
        obtain ⟨q, hq⟩ := h2
        exact ⟨q, by rw [hq]; ring⟩
      rw [show 2 * ((2 * i + 1).choose (2 * m + 1) * 2 ^ (2 * m)) =
        (2 * i + 1).choose (2 * m + 1) * (2 * 2 ^ (2 * m)) by ring]
      exact dvd_mul_of_dvd_right h4 _
  have hs2 :
      (2 : ℕ) • ∑ l ∈ Finset.range (2 * i + 1 + 2 * j + 1),
        ((2 * i + 1 + 2 * j).choose l * 2 ^ l : ℕ) •
          (X ^ l * eulerPow (ZMod 4) 4 (NeZero.ne 4) (2 * (l : ℤ)) *
            eulerPow (ZMod 4) 16 (NeZero.ne 16) (4 * (l : ℤ)) *
            eulerPow (ZMod 4) 8 (NeZero.ne 8) (-6 * (l : ℤ))) =
        (2 : ℕ) • (1 : (ZMod 4)⟦X⟧) := by
    rw [sum_range_succ_two_nsmul_zmod_eq]
    · simp
    · intro l hl
      have h2 : 2 ∣ 2 ^ l := Nat.pow_dvd_pow 2 hl
      have h4 : 4 ∣ 2 * 2 ^ l := by
        obtain ⟨q, hq⟩ := h2
        exact ⟨q, by rw [hq]; ring⟩
      rw [show 2 * ((2 * i + 1 + 2 * j).choose l * 2 ^ l) =
        (2 * i + 1 + 2 * j).choose l * (2 * 2 ^ l) by ring]
      exact dvd_mul_of_dvd_right h4 _
  rw [two_smul_mul_mul_eq_two_smul _ _ _ hs1 hs2, expand_two_four_eulerPow, dissect_nsmul,
    dissect_expand_of_pos_of_lt (NeZero.ne 2) one_pos (by decide), smul_zero]

/-- For all $r, i, n \in \mathbb{N}$, $\bar{a}_{r, 2i}(3n + 1) \equiv 0 \pmod 4$. -/
theorem overcoloredCount_three_mul_add_one_mod_four (r i n : ℕ) :
    (overcoloredCount r (2 * i) (3 * n + 1) : ℤ) ≡ 0 [ZMOD 4] := by
  have hmod := overcoloredCount_mod4 (r := r) (s := 2 * i) (n := 3 * n + 1) (by omega)
  by_cases hsq : ∃ k : ℤ, ((3 * n + 1 : ℕ) : ℤ) = k ^ 2
  · refine (hmod.1 hsq).trans (Int.modEq_zero_iff_dvd.mpr ⟨(i : ℤ), ?_⟩)
    push_cast
    ring
  · exact hmod.2.2 hsq fun ⟨k, hk⟩ ↦ three_mul_add_one_ne_two_mul_sq n k hk

/-- For all $r, s, n \in \mathbb{N}$ with $r + s$ even,
$\bar{a}_{r,s}(3n + 2) \equiv 0 \pmod 4$. -/
theorem overcoloredCount_three_mul_add_two_mod_four (r s : ℕ) (hrs : Even (r + s)) (n : ℕ) :
    (overcoloredCount r s (3 * n + 2) : ℤ) ≡ 0 [ZMOD 4] := by
  have hmod := overcoloredCount_mod4 (r := r) (s := s) (n := 3 * n + 2) (by omega)
  by_cases h2sq : ∃ k : ℤ, ((3 * n + 2 : ℕ) : ℤ) = 2 * k ^ 2
  · obtain ⟨m, hm⟩ := hrs
    refine (hmod.2.1 h2sq).trans (Int.modEq_zero_iff_dvd.mpr ⟨(m : ℤ), ?_⟩)
    have hrs' : (r : ℤ) + s = 2 * (m : ℤ) := by
      exact_mod_cast (by omega : r + s = 2 * m)
    rw [hrs']
    ring
  · exact hmod.2.2 (fun ⟨k, hk⟩ ↦ three_mul_add_two_ne_sq n k hk) h2sq

/-- Integer-parameter form: if $(r : \mathbb{Z}) + s = 2 k$, then
$\bar{a}_{r,s}(3n + 2) \equiv 0 \pmod 4$. -/
theorem overcoloredCount_three_mul_add_two_mod_four_of_int (r s : ℕ) (k : ℤ)
    (hrs : (r : ℤ) + s = 2 * k) (n : ℕ) :
    (overcoloredCount r s (3 * n + 2) : ℤ) ≡ 0 [ZMOD 4] :=
  overcoloredCount_three_mul_add_two_mod_four r s
    (even_iff_two_dvd.mpr ⟨k.natAbs, by omega⟩) n

/-- For all $r, s, n \in \mathbb{N}$, $\bar{a}_{r,s}(9n + 3) \equiv 0 \pmod 4$. -/
theorem overcoloredCount_nine_mul_add_three_mod_four (r s n : ℕ) :
    (overcoloredCount r s (9 * n + 3) : ℤ) ≡ 0 [ZMOD 4] :=
  overcoloredCount_mod4_of_three_dvd_not_nine_dvd r s (by omega)
    ⟨3 * n + 1, by ring⟩ (fun ⟨_, h⟩ ↦ by omega)

/-- For all $r, s, n \in \mathbb{N}$, $\bar{a}_{r,s}(9n + 6) \equiv 0 \pmod 4$. -/
theorem overcoloredCount_nine_mul_add_six_mod_four (r s n : ℕ) :
    (overcoloredCount r s (9 * n + 6) : ℤ) ≡ 0 [ZMOD 4] :=
  overcoloredCount_mod4_of_three_dvd_not_nine_dvd r s (by omega)
    ⟨3 * n + 2, by ring⟩ (fun ⟨_, h⟩ ↦ by omega)

/-- For all $j, s, n \in \mathbb{N}$, $\bar{a}_{2j+1, s}(9n + 3) \equiv 0 \pmod 8$. -/
theorem overcoloredCount_odd_nine_mul_add_three_mod_eight (j s n : ℕ) :
    (overcoloredCount (2 * j + 1) s (9 * n + 3) : ℤ) ≡ 0 [ZMOD 8] :=
  overcoloredCount_odd_mod8_of_three_dvd_not_nine_dvd j s (by omega)
    ⟨3 * n + 1, by ring⟩ (fun ⟨_, h⟩ ↦ by omega)

/-- For all $j, s, n \in \mathbb{N}$, $\bar{a}_{2j+1, s}(9n + 6) \equiv 0 \pmod 8$. -/
theorem overcoloredCount_odd_nine_mul_add_six_mod_eight (j s n : ℕ) :
    (overcoloredCount (2 * j + 1) s (9 * n + 6) : ℤ) ≡ 0 [ZMOD 8] :=
  overcoloredCount_odd_mod8_of_three_dvd_not_nine_dvd j s (by omega)
    ⟨3 * n + 2, by ring⟩ (fun ⟨_, h⟩ ↦ by omega)

end TheoremOneFive

end Papers.arxiv_2603_01669
