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

public import Papers.arxiv_2603_01669.GeneratingFunctions
public import Papers.arxiv_2603_01669.ThetaDissection

/-!
# Section 4 Dissections and Infinite 2-Power Congruence Families

Formalizes the Section 4 $2$-dissection identities (`\eqref{en}`, `\eqref{e2n}`, and
`\eqref{e21n}`) and all eight infinite $2$-power congruence families of Theorem 1.6
(`\label{t1.8}`) from `Paper_4.tex` (`arXiv:2603.01669v3`) on
canonical `PaperLib` and `Papers.«arxiv-2603.01669»` carriers under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.01669».eulerPow_one_neg_two_mul_natCast`: exact binomial expansion of
  $f_1^{-2M}$ ($M \in \mathbb{N}$) via Hirschhorn's $2$-dissection `\label{ld}`.
- `Papers.«arxiv-2603.01669».overcoloredSeries_two_dissect_binom`: $2$-dissection binomial
  expansion `\eqref{en}` for $\bar{A}_{r,s}(q)$.
- `Papers.«arxiv-2603.01669».dissect_two_zero_overcoloredSeries`,
  `Papers.«arxiv-2603.01669».dissect_two_zero_overcoloredSeries_eq`: even $2$-dissection
  components of $\bar{A}_{r,s}(q)$ (`L371`, `\eqref{e2n}`).
- `Papers.«arxiv-2603.01669».dissect_two_one_overcoloredSeries`,
  `Papers.«arxiv-2603.01669».dissect_two_one_overcoloredSeries_eq`: odd $2$-dissection
  components of $\bar{A}_{r,s}(q)$ (`L372`, `\eqref{e21n}`).
- `Papers.«arxiv-2603.01669».overcoloredCount_two_pow_odd_modEq`,
  `Papers.«arxiv-2603.01669».overcoloredCount_two_pow_half_shift_odd_modEq`,
  `Papers.«arxiv-2603.01669».overcoloredCount_two_pow_sub_one_four_mul_add_two_modEq`,
  `Papers.«arxiv-2603.01669».overcoloredCount_two_pow_four_mul_add_two_modEq`,
  `Papers.«arxiv-2603.01669».overcoloredCount_two_pow_sub_one_four_mul_add_three_modEq`,
  `Papers.«arxiv-2603.01669».overcoloredCount_two_pow_four_mul_add_three_modEq`,
  `Papers.«arxiv-2603.01669».overcoloredCount_two_pow_eight_mul_add_four_modEq`,
  `Papers.«arxiv-2603.01669».overcoloredCount_two_pow_sub_one_eight_mul_add_five_modEq`: all
  eight infinite families `\eqref{e1.61}`–`\eqref{e1.69}` of Theorem 1.6 (`\label{t1.8}`).

## Source correspondence

Corresponds to Theorem 1.6 (`L225–237`) and Section 4 (`L362–488`) of
`Paper_4.tex` (`arXiv:2603.01669v3`):
- `L363–367` (`\eqref{en}`): `overcoloredSeries_two_dissect_binom`.
- `L371`, `L377–378` (`\eqref{e2n}`): `dissect_two_zero_overcoloredSeries`,
  `dissect_two_zero_overcoloredSeries_eq`.
- `L372`, `L379–380` (`\eqref{e21n}`): `dissect_two_one_overcoloredSeries`,
  `dissect_two_one_overcoloredSeries_eq`.
- `L228–235`, `L416–488` (`\eqref{e1.61}`–`\eqref{e1.69}`): the eight `overcoloredCount_*_modEq`
  theorems. Note that `\eqref{e1.61}` and `\eqref{e1.63}`–`\eqref{e1.69}` hold unconditionally
  for all `k : ℕ` (including `k = 0`) and all `r, i, j : ℕ`, while `\eqref{e1.62}` retains
  `1 ≤ k` because `2 ^ (k - 1)` is intended for `k ≥ 1`.

## Formalization notes

- In `L477` (proof of `\eqref{e1.68}`), the LHS prints $\bar{a}_{2^{k+1}j+2^k, 2^k i}(4n+2)$
  while the proof appeals to `q^{2n+1}` from `\bar{a}_{...}(2n)` (to reach `8n+4` from `4n`,
  extracting `q^{2n}` first gives `\bar{a}_{...}(4n)`, disproved literally at `L477` in
  `Counterexamples.lean`); the theorem `\eqref{e1.68}` itself holds as stated.
-/

public section

namespace Papers.arxiv_2603_01669

open PowerSeries

/-! ### Dissection, Binomial, and Index-Reindexing Helpers -/

section Helpers

private lemma dissect_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι) (m r : ℕ)
    (f : ι → R⟦X⟧) : dissect m r (∑ i ∈ s, f i) = ∑ i ∈ s, dissect m r (f i) := by
  ext n
  simp only [coeff_dissect, map_sum]

private lemma eulerPow_two_mul_eq_expand_two {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : b = 2 * a) (z : ℤ) :
    eulerPow R b hb z = expand 2 (NeZero.ne 2) (eulerPow R a ha z) := by
  rw [expand_eulerPow]
  exact eulerPow_congr_index (R := R) hb (mul_ne_zero (NeZero.ne 2) ha) hab z

private lemma sum_range_filter_even {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → M) :
    ∑ m ∈ Finset.range (s + 1), (if Even m then f m else 0) =
      ∑ k ∈ Finset.range (s / 2 + 1), f (2 * k) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun k ↦ 2 * k) (fun m ↦ m / 2)
    (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega), ⟨k, two_mul k⟩⟩)
    (fun m hm ↦ by
      obtain ⟨h1, k, hk⟩ := Finset.mem_filter.mp hm
      rw [Finset.mem_range] at h1 ⊢; omega)
    (fun _ _ ↦ by omega)
    (fun m hm ↦ by obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp hm; omega)
    (fun _ _ ↦ rfl)

private lemma sum_range_filter_not_even {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → M) :
    ∑ m ∈ Finset.range (s + 1), (if Even m then 0 else f m) =
      ∑ k ∈ Finset.range ((s + 1) / 2), f (2 * k + 1) := by
  have hite : (fun m ↦ if Even m then (0 : M) else f m) =
      fun m ↦ if ¬ Even m then f m else 0 := by
    ext m; by_cases h : Even m <;> simp [h]
  rw [hite, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun k ↦ 2 * k + 1) (fun m ↦ m / 2)
    (fun k hk ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega), by rintro ⟨t, ht⟩; omega⟩)
    (fun m hm ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hm
      rw [Nat.not_even_iff_odd] at h2
      obtain ⟨k, hk⟩ := h2
      rw [Finset.mem_range] at h1 ⊢; omega)
    (fun _ _ ↦ by omega)
    (fun m hm ↦ by
      obtain ⟨_, h2⟩ := Finset.mem_filter.mp hm
      rw [Nat.not_even_iff_odd] at h2
      obtain ⟨k, hk⟩ := h2; omega)
    (fun _ _ ↦ rfl)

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

private lemma binom_sum_zmod_eq_nsmul {d N : ℕ} (c : ℕ → ℕ) (hc : ∀ m, 1 ≤ m → d ∣ c m) :
    ∑ l ∈ Finset.range (N + 1),
      (c l : ℕ) •
        (X ^ l * eulerPow (ZMod d) 4 (NeZero.ne 4) (2 * (l : ℤ)) *
          eulerPow (ZMod d) 16 (NeZero.ne 16) (4 * (l : ℤ)) *
          eulerPow (ZMod d) 8 (NeZero.ne 8) (-6 * (l : ℤ))) =
      (c 0 : ℕ) • (1 : (ZMod d)⟦X⟧) := by
  rw [sum_range_succ_nsmul_zmod_eq _ _ hc]
  simp

private lemma two_smul_binom_sum_zmod_eq {d N : ℕ} (c : ℕ → ℕ)
    (hc : ∀ m, 1 ≤ m → d ∣ 2 * c m) :
    (2 : ℕ) • ∑ l ∈ Finset.range (N + 1),
      (c l : ℕ) •
        (X ^ l * eulerPow (ZMod d) 4 (NeZero.ne 4) (2 * (l : ℤ)) *
          eulerPow (ZMod d) 16 (NeZero.ne 16) (4 * (l : ℤ)) *
          eulerPow (ZMod d) 8 (NeZero.ne 8) (-6 * (l : ℤ))) =
      (2 * c 0 : ℕ) • (1 : (ZMod d)⟦X⟧) := by
  rw [sum_range_succ_two_nsmul_zmod_eq _ _ hc]
  simp

private lemma mul_mul_eq_of_eq_one {M : Type*} [Monoid M] {P S₁ S₂ : M}
    (h1 : S₁ = 1) (h2 : S₂ = 1) : P * S₁ * S₂ = P := by
  rw [h1, h2, mul_one, mul_one]

private lemma two_smul_mul_mul_eq {R : Type*} [CommRing R] {s : ℕ} (P S₁ S₂ : R⟦X⟧)
    (h1 : (2 : ℕ) • S₁ = (2 * s : ℕ) • (1 : R⟦X⟧))
    (h2 : (2 : ℕ) • S₂ = (2 : ℕ) • (1 : R⟦X⟧)) :
    (2 : ℕ) • (P * S₁ * S₂) = (2 * s : ℕ) • P := by
  calc (2 : ℕ) • (P * S₁ * S₂)
      = P * ((2 : ℕ) • S₁) * S₂ := by simp only [nsmul_eq_mul]; ring
    _ = P * ((2 * s : ℕ) • 1) * S₂ := by rw [h1]
    _ = (s : ℕ) • (P * ((2 : ℕ) • S₂)) := by simp only [nsmul_eq_mul, Nat.cast_mul]; ring
    _ = (s : ℕ) • (P * ((2 : ℕ) • 1)) := by rw [h2]
    _ = (2 * s : ℕ) • P := by simp only [nsmul_eq_mul, Nat.cast_mul, mul_one]; ring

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

private lemma modEq_zero_of_dissect_two_zero_zero_one {d : ℕ} {f : ℤ⟦X⟧}
    (h : dissect 2 1
      (dissect 2 0 (dissect 2 0 (PowerSeries.map (Int.castRingHom (ZMod d)) f))) = 0)
    (n : ℕ) : coeff (8 * n + 4) f ≡ 0 [ZMOD (d : ℕ)] :=
  modEq_zero_of_coeff_map_eq_zero (by
    simpa only [coeff_dissect, map_zero,
      show 2 * (2 * (2 * n + 1) + 0) + 0 = 8 * n + 4 by ring] using congrArg (coeff n) h)

private lemma modEq_zero_of_dissect_two_one_zero_one {d : ℕ} {f : ℤ⟦X⟧}
    (h : dissect 2 1
      (dissect 2 0 (dissect 2 1 (PowerSeries.map (Int.castRingHom (ZMod d)) f))) = 0)
    (n : ℕ) : coeff (8 * n + 5) f ≡ 0 [ZMOD (d : ℕ)] :=
  modEq_zero_of_coeff_map_eq_zero (by
    simpa only [coeff_dissect, map_zero,
      show 2 * (2 * (2 * n + 1) + 0) + 1 = 8 * n + 5 by ring] using congrArg (coeff n) h)

end Helpers

/-! ### Section 4 Dissection Identities (`\eqref{en}`, `\eqref{e2n}`, Repaired `\eqref{e21n}`) -/

section Section4Dissections

/-- Exact binomial expansion of $f_1^{-2M}$ ($M \in \mathbb{N}$) obtained by raising
Hirschhorn's $2$-dissection `\label{ld}` to the $M$-th power. -/
theorem eulerPow_one_neg_two_mul_natCast (R : Type*) [CommRing R] (M : ℕ) :
    eulerPow R 1 one_ne_zero (-2 * (M : ℤ)) =
      eulerPow R 8 (NeZero.ne 8) (5 * (M : ℤ)) *
        eulerPow R 2 (NeZero.ne 2) (-5 * (M : ℤ)) *
        eulerPow R 16 (NeZero.ne 16) (-2 * (M : ℤ)) *
        ∑ m ∈ Finset.range (M + 1),
          (M.choose m * 2 ^ m : ℕ) •
            (X ^ m * eulerPow R 4 (NeZero.ne 4) (2 * (m : ℤ)) *
              eulerPow R 16 (NeZero.ne 16) (4 * (m : ℤ)) *
              eulerPow R 8 (NeZero.ne 8) (-6 * (m : ℤ))) := by
  set A : R⟦X⟧ := eulerPow R 8 (NeZero.ne 8) 5 * eulerPow R 2 (NeZero.ne 2) (-5) *
    eulerPow R 16 (NeZero.ne 16) (-2)
  set T : R⟦X⟧ := X * eulerPow R 4 (NeZero.ne 4) 2 * eulerPow R 16 (NeZero.ne 16) 4 *
    eulerPow R 8 (NeZero.ne 8) (-6)
  have hAT : A * T = X * eulerPow R 4 (NeZero.ne 4) 2 * eulerPow R 16 (NeZero.ne 16) 2 *
      eulerPow R 2 (NeZero.ne 2) (-5) * eulerPow R 8 (NeZero.ne 8) (-1) := by
    dsimp only [A, T]
    have hrearr : ∀ b1 c d1 x a d2 b2 : R⟦X⟧,
        (b1 * c * d1) * (x * a * d2 * b2) = x * a * (d1 * d2) * c * (b1 * b2) :=
      fun _ _ _ _ _ _ _ ↦ by ring
    rw [hrearr, ← eulerPow_add, ← eulerPow_add]
    norm_num
  have hbase : eulerPow R 1 one_ne_zero (-2) = A * (1 + (2 : ℕ) • T) := by
    rw [eulerPow_one_neg_two_two_dissect, ← hAT, mul_add, mul_one, mul_smul_comm]
  rw [← eulerPow_pow, hbase, mul_pow]
  have hAM : A ^ M = eulerPow R 8 (NeZero.ne 8) (5 * (M : ℤ)) *
      eulerPow R 2 (NeZero.ne 2) (-5 * (M : ℤ)) *
      eulerPow R 16 (NeZero.ne 16) (-2 * (M : ℤ)) := by
    dsimp only [A]
    simp only [mul_pow, eulerPow_pow]
  rw [hAM]
  congr 1
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hTm : T ^ m = X ^ m * eulerPow R 4 (NeZero.ne 4) (2 * (m : ℤ)) *
      eulerPow R 16 (NeZero.ne 16) (4 * (m : ℤ)) * eulerPow R 8 (NeZero.ne 8) (-6 * (m : ℤ)) := by
    dsimp only [T]
    simp only [mul_pow, eulerPow_pow]
  rw [one_pow, mul_one, nsmul_eq_mul, mul_pow, ← Nat.cast_pow, nsmul_eq_mul, Nat.cast_mul, hTm]
  ring

/-- Binomial $2$-dissection identity `\eqref{en}` (`Paper_4.tex:366`) for $\bar{A}_{r,s}(q)$ over
any commutative ring `R`. -/
theorem overcoloredSeries_two_dissect_binom (R : Type*) [CommRing R] (r s : ℕ) :
    overcoloredSeries R r s =
      eulerPow R 8 (NeZero.ne 8) (5 * (s : ℤ)) *
        eulerPow R 2 (NeZero.ne 2) (-2 * ((s : ℤ) + (r : ℤ))) *
        eulerPow R 4 (NeZero.ne 4) ((r : ℤ) - (s : ℤ)) *
        eulerPow R 16 (NeZero.ne 16) (-2 * (s : ℤ)) *
        ∑ m ∈ Finset.range (s + 1),
          (s.choose m * 2 ^ m : ℕ) •
            (X ^ m * eulerPow R 4 (NeZero.ne 4) (2 * (m : ℤ)) *
              eulerPow R 16 (NeZero.ne 16) (4 * (m : ℤ)) *
              eulerPow R 8 (NeZero.ne 8) (-6 * (m : ℤ))) := by
  rw [overcoloredSeries_eq_eulerPow, eulerPow_one_neg_two_mul_natCast R s]
  have hrearr : ∀ c1 b c2 d s0 a : R⟦X⟧,
      c1 * (b * c2 * d * s0) * a = b * (c1 * c2) * a * d * s0 := fun _ _ _ _ _ _ ↦ by ring
  rw [hrearr, ← eulerPow_add,
    show 3 * (s : ℤ) - 2 * (r : ℤ) + -5 * (s : ℤ) = -2 * ((s : ℤ) + (r : ℤ)) by ring]

private lemma overcoloredSeries_two_dissect_expand_form (R : Type*) [CommRing R] (r s : ℕ) :
    overcoloredSeries R r s =
      expand 2 (NeZero.ne 2)
        (eulerPow R 4 (NeZero.ne 4) (5 * (s : ℤ)) *
          eulerPow R 1 one_ne_zero (-2 * ((s : ℤ) + (r : ℤ))) *
          eulerPow R 2 (NeZero.ne 2) ((r : ℤ) - (s : ℤ)) *
          eulerPow R 8 (NeZero.ne 8) (-2 * (s : ℤ))) *
      ∑ m ∈ Finset.range (s + 1),
        (s.choose m * 2 ^ m : ℕ) •
          (X ^ m * expand 2 (NeZero.ne 2)
            (eulerPow R 2 (NeZero.ne 2) (2 * (m : ℤ)) *
              eulerPow R 8 (NeZero.ne 8) (4 * (m : ℤ)) *
              eulerPow R 4 (NeZero.ne 4) (-6 * (m : ℤ)))) := by
  rw [overcoloredSeries_two_dissect_binom]
  congr 1
  · simp only [map_mul]
    rw [← eulerPow_two_mul_eq_expand_two (NeZero.ne 4) (NeZero.ne 8) rfl,
      ← eulerPow_two_mul_eq_expand_two one_ne_zero (NeZero.ne 2) rfl,
      ← eulerPow_two_mul_eq_expand_two (NeZero.ne 2) (NeZero.ne 4) rfl,
      ← eulerPow_two_mul_eq_expand_two (NeZero.ne 8) (NeZero.ne 16) rfl]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    simp only [map_mul, mul_assoc]
    rw [← eulerPow_two_mul_eq_expand_two (NeZero.ne 2) (NeZero.ne 4) rfl,
      ← eulerPow_two_mul_eq_expand_two (NeZero.ne 8) (NeZero.ne 16) rfl,
      ← eulerPow_two_mul_eq_expand_two (NeZero.ne 4) (NeZero.ne 8) rfl]

/-- Even $2$-dissection of $\bar{A}_{r,s}(q)$ before expanding $f_1^{-2(s+r)}$
(`Paper_4.tex:371`). -/
theorem dissect_two_zero_overcoloredSeries (R : Type*) [CommRing R] (r s : ℕ) :
    dissect 2 0 (overcoloredSeries R r s) =
      eulerPow R 4 (NeZero.ne 4) (5 * (s : ℤ)) *
        eulerPow R 1 one_ne_zero (-2 * ((s : ℤ) + (r : ℤ))) *
        eulerPow R 2 (NeZero.ne 2) ((r : ℤ) - (s : ℤ)) *
        eulerPow R 8 (NeZero.ne 8) (-2 * (s : ℤ)) *
        ∑ m ∈ Finset.range (s / 2 + 1),
          (s.choose (2 * m) * 2 ^ (2 * m) : ℕ) •
            (X ^ m * eulerPow R 2 (NeZero.ne 2) (4 * (m : ℤ)) *
              eulerPow R 8 (NeZero.ne 8) (8 * (m : ℤ)) *
              eulerPow R 4 (NeZero.ne 4) (-12 * (m : ℤ))) := by
  rw [overcoloredSeries_two_dissect_expand_form, dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_sum]
  congr 1
  simp_rw [dissect_nsmul, dissect_two_zero_X_pow_mul_expand_two, smul_ite, smul_zero,
    sum_range_filter_even]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Nat.mul_div_cancel_left m two_pos]
  push_cast
  ring_nf

/-- Even $2$-dissection identity `\eqref{e2n}` (`Paper_4.tex:377-378`). -/
theorem dissect_two_zero_overcoloredSeries_eq (R : Type*) [CommRing R] (r s : ℕ) :
    dissect 2 0 (overcoloredSeries R r s) =
      eulerPow R 4 (NeZero.ne 4) (5 * (s : ℤ)) *
        eulerPow R 8 (NeZero.ne 8) (3 * (s : ℤ) + 5 * (r : ℤ)) *
        eulerPow R 2 (NeZero.ne 2) (-2 * (3 * (s : ℤ) + 2 * (r : ℤ))) *
        eulerPow R 16 (NeZero.ne 16) (-2 * ((s : ℤ) + (r : ℤ))) *
        (∑ m ∈ Finset.range (s / 2 + 1),
          (s.choose (2 * m) * 2 ^ (2 * m) : ℕ) •
            (X ^ m * eulerPow R 2 (NeZero.ne 2) (4 * (m : ℤ)) *
              eulerPow R 8 (NeZero.ne 8) (8 * (m : ℤ)) *
              eulerPow R 4 (NeZero.ne 4) (-12 * (m : ℤ)))) *
        (∑ l ∈ Finset.range (s + r + 1),
          ((s + r).choose l * 2 ^ l : ℕ) •
            (X ^ l * eulerPow R 4 (NeZero.ne 4) (2 * (l : ℤ)) *
              eulerPow R 16 (NeZero.ne 16) (4 * (l : ℤ)) *
              eulerPow R 8 (NeZero.ne 8) (-6 * (l : ℤ)))) := by
  rw [dissect_two_zero_overcoloredSeries]
  have hf1 : eulerPow R 1 one_ne_zero (-2 * ((s : ℤ) + (r : ℤ))) =
      eulerPow R 1 one_ne_zero (-2 * ((s + r : ℕ) : ℤ)) := by
    push_cast; rfl
  have hrearr : ∀ a b1 c1 d s2 c2 b2 s1 : R⟦X⟧,
      a * (b1 * c1 * d * s2) * c2 * b2 * s1 = a * (b2 * b1) * (c2 * c1) * d * s1 * s2 :=
    fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hf1, eulerPow_one_neg_two_mul_natCast R (s + r), hrearr, ← eulerPow_add, ← eulerPow_add]
  simp only [Nat.cast_add]
  rw [show -2 * (s : ℤ) + 5 * ((s : ℤ) + (r : ℤ)) = 3 * (s : ℤ) + 5 * (r : ℤ) by ring,
    show (r : ℤ) - (s : ℤ) + -5 * ((s : ℤ) + (r : ℤ)) = -2 * (3 * (s : ℤ) + 2 * (r : ℤ)) by ring]

/-- Odd $2$-dissection of $\bar{A}_{r,s}(q)$ before expanding $f_1^{-2(s+r)}$
(`Paper_4.tex:372`). -/
theorem dissect_two_one_overcoloredSeries (R : Type*) [CommRing R] (r s : ℕ) :
    dissect 2 1 (overcoloredSeries R r s) =
      (2 : ℕ) •
        (eulerPow R 4 (NeZero.ne 4) (5 * (s : ℤ) - 6) *
          eulerPow R 2 (NeZero.ne 2) (2 - (s : ℤ) + (r : ℤ)) *
          eulerPow R 1 one_ne_zero (-2 * ((s : ℤ) + (r : ℤ))) *
          eulerPow R 8 (NeZero.ne 8) (4 - 2 * (s : ℤ)) *
          ∑ m ∈ Finset.range ((s + 1) / 2),
            (s.choose (2 * m + 1) * 2 ^ (2 * m) : ℕ) •
              (X ^ m * eulerPow R 2 (NeZero.ne 2) (4 * (m : ℤ)) *
                eulerPow R 8 (NeZero.ne 8) (8 * (m : ℤ)) *
                eulerPow R 4 (NeZero.ne 4) (-12 * (m : ℤ)))) := by
  rw [overcoloredSeries_two_dissect_expand_form, dissect_expand_mul (NeZero.ne 2) (by decide),
    dissect_sum]
  simp_rw [dissect_nsmul, dissect_two_one_X_pow_mul_expand_two, smul_ite, smul_zero,
    sum_range_filter_not_even]
  set C0 : R⟦X⟧ := eulerPow R 2 (NeZero.ne 2) 2 * eulerPow R 8 (NeZero.ne 8) 4 *
    eulerPow R 4 (NeZero.ne 4) (-6)
  have hterm : ∀ m : ℕ,
      (s.choose (2 * m + 1) * 2 ^ (2 * m + 1) : ℕ) •
        (X ^ ((2 * m + 1) / 2) * (eulerPow R 2 (NeZero.ne 2) (2 * ((2 * m + 1 : ℕ) : ℤ)) *
          eulerPow R 8 (NeZero.ne 8) (4 * ((2 * m + 1 : ℕ) : ℤ)) *
          eulerPow R 4 (NeZero.ne 4) (-6 * ((2 * m + 1 : ℕ) : ℤ)))) =
      (2 : ℕ) • (C0 * ((s.choose (2 * m + 1) * 2 ^ (2 * m) : ℕ) •
        (X ^ m * eulerPow R 2 (NeZero.ne 2) (4 * (m : ℤ)) *
          eulerPow R 8 (NeZero.ne 8) (8 * (m : ℤ)) *
          eulerPow R 4 (NeZero.ne 4) (-12 * (m : ℤ))))) := fun m ↦ by
    rw [show (2 * m + 1) / 2 = m by omega]
    dsimp only [C0]
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    push_cast
    rw [show 2 * (2 * (m : ℤ) + 1) = 2 + 4 * (m : ℤ) by ring,
      show 4 * (2 * (m : ℤ) + 1) = 4 + 8 * (m : ℤ) by ring,
      show -6 * (2 * (m : ℤ) + 1) = -6 + -12 * (m : ℤ) by ring,
      eulerPow_add, eulerPow_add, eulerPow_add]
    ring
  simp_rw [hterm, ← Finset.smul_sum, ← Finset.mul_sum]
  rw [mul_smul_comm]
  congr 1
  dsimp only [C0]
  have hrearr : ∀ a b1 c1 d1 c2 d2 b2 s0 : R⟦X⟧,
      a * b1 * c1 * d1 * ((c2 * d2 * b2) * s0) = (a * b2) * (c1 * c2) * b1 * (d1 * d2) * s0 :=
    fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hrearr, ← eulerPow_add, ← eulerPow_add, ← eulerPow_add,
    show 5 * (s : ℤ) + -6 = 5 * (s : ℤ) - 6 by ring,
    show (r : ℤ) - (s : ℤ) + 2 = 2 - (s : ℤ) + (r : ℤ) by ring,
    show -2 * (s : ℤ) + 4 = 4 - 2 * (s : ℤ) by ring]

/-- Odd $2$-dissection identity `\eqref{e21n}` (`Paper_4.tex:379-380`). -/
theorem dissect_two_one_overcoloredSeries_eq (R : Type*) [CommRing R] (r s : ℕ) :
    dissect 2 1 (overcoloredSeries R r s) =
      (2 : ℕ) •
        (eulerPow R 4 (NeZero.ne 4) (5 * (s : ℤ) - 6) *
          eulerPow R 8 (NeZero.ne 8) (3 * (s : ℤ) + 5 * (r : ℤ) + 4) *
          eulerPow R 2 (NeZero.ne 2) (-2 * (3 * (s : ℤ) + 2 * (r : ℤ) - 1)) *
          eulerPow R 16 (NeZero.ne 16) (-2 * ((s : ℤ) + (r : ℤ))) *
          (∑ m ∈ Finset.range ((s + 1) / 2),
            (s.choose (2 * m + 1) * 2 ^ (2 * m) : ℕ) •
              (X ^ m * eulerPow R 2 (NeZero.ne 2) (4 * (m : ℤ)) *
                eulerPow R 8 (NeZero.ne 8) (8 * (m : ℤ)) *
                eulerPow R 4 (NeZero.ne 4) (-12 * (m : ℤ)))) *
          (∑ l ∈ Finset.range (s + r + 1),
            ((s + r).choose l * 2 ^ l : ℕ) •
              (X ^ l * eulerPow R 4 (NeZero.ne 4) (2 * (l : ℤ)) *
                eulerPow R 16 (NeZero.ne 16) (4 * (l : ℤ)) *
                eulerPow R 8 (NeZero.ne 8) (-6 * (l : ℤ))))) := by
  rw [dissect_two_one_overcoloredSeries]
  congr 1
  have hf1 : eulerPow R 1 one_ne_zero (-2 * ((s : ℤ) + (r : ℤ))) =
      eulerPow R 1 one_ne_zero (-2 * ((s + r : ℕ) : ℤ)) := by
    push_cast; rfl
  have hrearr : ∀ a c2 b1 c1 d s2 b2 s1 : R⟦X⟧,
      a * c2 * (b1 * c1 * d * s2) * b2 * s1 = a * (b2 * b1) * (c2 * c1) * d * s1 * s2 :=
    fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hf1, eulerPow_one_neg_two_mul_natCast R (s + r), hrearr, ← eulerPow_add, ← eulerPow_add]
  simp only [Nat.cast_add]
  rw [show 4 - 2 * (s : ℤ) + 5 * ((s : ℤ) + (r : ℤ)) = 3 * (s : ℤ) + 5 * (r : ℤ) + 4 by ring,
    show 2 - (s : ℤ) + (r : ℤ) + -5 * ((s : ℤ) + (r : ℤ)) =
      -2 * (3 * (s : ℤ) + 2 * (r : ℤ) - 1) by ring]

end Section4Dissections

/-! ### Theorem 1.6 (`\label{t1.8}`): Infinite 2-Power Congruence Families -/

section Theorem16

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

private lemma dissect_two_zero_overcoloredSeries_zmod_eq {k r s : ℕ}
    (hs : ∀ m, 1 ≤ m → 2 ^ (k + 1) ∣ s.choose (2 * m) * 2 ^ (2 * m))
    (hsr : 2 ^ k ∣ s + r) :
    dissect 2 0 (overcoloredSeries (ZMod (2 ^ (k + 1))) r s) =
      expand 2 (NeZero.ne 2)
        (eulerPow (ZMod (2 ^ (k + 1))) 2 (NeZero.ne 2) (5 * (s : ℤ)) *
          eulerPow (ZMod (2 ^ (k + 1))) 4 (NeZero.ne 4) (3 * (s : ℤ) + 5 * (r : ℤ)) *
          eulerPow (ZMod (2 ^ (k + 1))) 1 one_ne_zero (-2 * (3 * (s : ℤ) + 2 * (r : ℤ))) *
          eulerPow (ZMod (2 ^ (k + 1))) 8 (NeZero.ne 8) (-2 * ((s : ℤ) + (r : ℤ)))) := by
  rw [dissect_two_zero_overcoloredSeries_eq, mul_mul_eq_of_eq_one]
  · exact expand_two_four_eulerPow _ _ _ _
  · rw [sum_range_succ_nsmul_zmod_eq _ _ hs]
    simp
  · have hS2 := binom_sum_zmod_eq_nsmul (d := 2 ^ (k + 1)) (N := s + r)
      (fun l ↦ (s + r).choose l * 2 ^ l) fun _ hl ↦ two_pow_dvd_choose_mul_two_pow hsr hl
    simpa only [Nat.choose_zero_right, pow_zero, mul_one, one_nsmul] using hS2

private lemma dissect_two_one_overcoloredSeries_zmod_eq {k r s : ℕ}
    (hs : ∀ m, 1 ≤ m → 2 ^ (k + 1) ∣ s.choose (2 * m + 1) * 2 ^ (2 * m))
    (hsr : 2 ^ k ∣ s + r) :
    dissect 2 1 (overcoloredSeries (ZMod (2 ^ (k + 2))) r s) =
      (2 * s : ℕ) •
        expand 2 (NeZero.ne 2)
          (eulerPow (ZMod (2 ^ (k + 2))) 2 (NeZero.ne 2) (5 * (s : ℤ) - 6) *
            eulerPow (ZMod (2 ^ (k + 2))) 4 (NeZero.ne 4) (3 * (s : ℤ) + 5 * (r : ℤ) + 4) *
            eulerPow (ZMod (2 ^ (k + 2))) 1 one_ne_zero (-2 * (3 * (s : ℤ) + 2 * (r : ℤ) - 1)) *
            eulerPow (ZMod (2 ^ (k + 2))) 8 (NeZero.ne 8) (-2 * ((s : ℤ) + (r : ℤ)))) := by
  rw [dissect_two_one_overcoloredSeries_eq, ← expand_two_four_eulerPow]
  refine two_smul_mul_mul_eq _ _ _ ?_ ?_
  · rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · rw [show (s + 1) / 2 = (s - 1) / 2 + 1 by omega, sum_range_succ_two_nsmul_zmod_eq]
      · simp
      · intro m hm
        rw [pow_succ']
        exact mul_dvd_mul_left 2 (hs m hm)
  · have hS2 := two_smul_binom_sum_zmod_eq (d := 2 ^ (k + 2)) (N := s + r)
      (fun l ↦ (s + r).choose l * 2 ^ l) fun _ hl ↦ by
        rw [pow_succ']
        exact mul_dvd_mul_left 2 (two_pow_dvd_choose_mul_two_pow hsr hl)
    simpa only [Nat.choose_zero_right, pow_zero, mul_one] using hS2

private lemma two_pow_dvd_add_sub_one (k j i : ℕ) :
    2 ^ k ∣ (2 ^ k * i + 1) + (2 ^ (k + 1) * j + 2 ^ k - 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsub : 2 ^ (k + 1) * j + 2 ^ k - 1 + 1 = 2 ^ (k + 1) * j + 2 ^ k := by omega
  refine ⟨i + 2 * j + 1, ?_⟩
  calc (2 ^ k * i + 1) + (2 ^ (k + 1) * j + 2 ^ k - 1)
      = 2 ^ k * i + (2 ^ (k + 1) * j + 2 ^ k - 1 + 1) := by ring
    _ = 2 ^ k * i + (2 ^ (k + 1) * j + 2 ^ k) := by rw [hsub]
    _ = 2 ^ k * (i + 2 * j + 1) := by rw [pow_succ']; ring

private lemma two_pow_dvd_add_two_pow (k j i : ℕ) :
    2 ^ k ∣ 2 ^ k * i + (2 ^ (k + 1) * j + 2 ^ k) := by
  rw [pow_succ']
  exact ⟨i + 2 * j + 1, by ring⟩

private lemma dissect_two_one_mul_four_even_eulerPow {R : Type*} [CommRing R]
    {a1 a2 a3 a4 b1 b2 b3 b4 : ℕ}
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0) (ha4 : a4 ≠ 0)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hb3 : b3 ≠ 0) (hb4 : b4 ≠ 0)
    (h1 : b1 = 2 * a1) (h2 : b2 = 2 * a2) (h3 : b3 = 2 * a3) (h4 : b4 = 2 * a4)
    (z1 z2 z3 z4 : ℤ) :
    dissect 2 1 (eulerPow R b1 hb1 z1 * eulerPow R b2 hb2 z2 *
      eulerPow R b3 hb3 z3 * eulerPow R b4 hb4 z4) = 0 := by
  rw [eulerPow_two_mul_eq_expand_two ha1 hb1 h1, eulerPow_two_mul_eq_expand_two ha2 hb2 h2,
    eulerPow_two_mul_eq_expand_two ha3 hb3 h3, eulerPow_two_mul_eq_expand_two ha4 hb4 h4,
    ← map_mul, ← map_mul, ← map_mul]
  exact dissect_expand_of_pos_of_lt (NeZero.ne 2) one_pos (by decide) _

private lemma dissect_two_one_even_eulerPow_prod {R : Type*} [CommRing R]
    (x2 x4 x8 x2' x16 x8' : ℤ) :
    dissect 2 1
      (eulerPow R 2 (NeZero.ne 2) x2 * eulerPow R 4 (NeZero.ne 4) x4 *
        (eulerPow R 8 (NeZero.ne 8) x8 * eulerPow R 2 (NeZero.ne 2) x2' *
          eulerPow R 16 (NeZero.ne 16) x16) *
        eulerPow R 8 (NeZero.ne 8) x8') = 0 := by
  simp_rw [eulerPow_two_mul_eq_expand_two one_ne_zero (NeZero.ne 2) rfl]
  simp_rw [eulerPow_two_mul_eq_expand_two (NeZero.ne 2) (NeZero.ne 4) rfl]
  simp_rw [eulerPow_two_mul_eq_expand_two (NeZero.ne 4) (NeZero.ne 8) rfl]
  simp_rw [eulerPow_two_mul_eq_expand_two (NeZero.ne 8) (NeZero.ne 16) rfl]
  simp only [← map_mul]
  exact dissect_expand_of_pos_of_lt (NeZero.ne 2) one_pos (by decide) _

/-- Infinite family `\eqref{e1.61}` (`Paper_4.tex:228`):
$\bar{a}_{r, 2^k}(2n + 1) \equiv 0 \pmod{2^{k+1}}$ for all $r, k, n \in \mathbb{N}$. -/
theorem overcoloredCount_two_pow_odd_modEq (r k n : ℕ) :
    (overcoloredCount r (2 ^ k) (2 * n + 1) : ℤ) ≡ 0 [ZMOD (2 ^ (k + 1) : ℕ)] := by
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_zmod_eq_zero (m := 2) (r := 1) ?_ n
  rw [map_overcoloredSeries, overcoloredSeries_two_dissect_binom]
  have hsum := binom_sum_zmod_eq_nsmul (d := 2 ^ (k + 1)) (N := 2 ^ k)
    (fun m ↦ (2 ^ k).choose m * 2 ^ m)
    (fun _ hm ↦ two_pow_dvd_choose_mul_two_pow (dvd_refl _) hm)
  simp only [Nat.choose_zero_right, pow_zero, mul_one, one_nsmul] at hsum
  rw [hsum, mul_one]
  exact dissect_two_one_mul_four_even_eulerPow (NeZero.ne 4) one_ne_zero (NeZero.ne 2)
    (NeZero.ne 8) (NeZero.ne 8) (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 16) rfl rfl rfl rfl
    _ _ _ _

/-- Infinite family `\eqref{e1.62}` (`Paper_4.tex:229`):
for $k \ge 1$ and all $r, i, n \in \mathbb{N}$,
$\bar{a}_{r, 2^k i + 2^{k-1}}(2n + 1) \equiv 0 \pmod{2^k}$. -/
theorem overcoloredCount_two_pow_half_shift_odd_modEq {k : ℕ} (hk : 1 ≤ k) (r i n : ℕ) :
    (overcoloredCount r (2 ^ k * i + 2 ^ (k - 1)) (2 * n + 1) : ℤ) ≡ 0 [ZMOD (2 ^ k : ℕ)] := by
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_zmod_eq_zero (m := 2) (r := 1) ?_ n
  rw [map_overcoloredSeries, overcoloredSeries_two_dissect_binom]
  have hdvd : 2 ^ (k - 1) ∣ 2 ^ k * i + 2 ^ (k - 1) := by
    have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
      nth_rw 1 [← Nat.sub_add_cancel hk, pow_succ]
    rw [hpow, mul_assoc]
    exact dvd_add (dvd_mul_right _ _) (dvd_refl _)
  have hsum := binom_sum_zmod_eq_nsmul (d := 2 ^ k) (N := 2 ^ k * i + 2 ^ (k - 1))
    (fun m ↦ (2 ^ k * i + 2 ^ (k - 1)).choose m * 2 ^ m) fun _ hm ↦ by
      have h := two_pow_dvd_choose_mul_two_pow hdvd hm
      rwa [Nat.sub_add_cancel hk] at h
  simp only [Nat.choose_zero_right, pow_zero, mul_one, one_nsmul] at hsum
  rw [hsum, mul_one]
  exact dissect_two_one_mul_four_even_eulerPow (NeZero.ne 4) one_ne_zero (NeZero.ne 2)
    (NeZero.ne 8) (NeZero.ne 8) (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 16) rfl rfl rfl rfl
    _ _ _ _

/-- Infinite family `\eqref{e1.63}` (`Paper_4.tex:230`):
$\bar{a}_{2^{k+1} j + 2^k - 1, 2^k i + 1}(4n + 2) \equiv 0 \pmod{2^{k+1}}$ for all
$k, j, i, n \in \mathbb{N}$. -/
theorem overcoloredCount_two_pow_sub_one_four_mul_add_two_modEq (k j i n : ℕ) :
    (overcoloredCount (2 ^ (k + 1) * j + 2 ^ k - 1) (2 ^ k * i + 1) (4 * n + 2) : ℤ) ≡
      0 [ZMOD (2 ^ (k + 1) : ℕ)] := by
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_two_zero_one ?_ n
  rw [map_overcoloredSeries, dissect_two_zero_overcoloredSeries_zmod_eq
    (fun _ hm ↦ two_pow_dvd_choose_succ_two_mul_mul_pow (dvd_mul_right _ _) hm)
    (two_pow_dvd_add_sub_one k j i)]
  exact dissect_expand_of_pos_of_lt (NeZero.ne 2) one_pos (by decide) _

/-- Infinite family `\eqref{e1.64}` (`Paper_4.tex:231`):
$\bar{a}_{2^{k+1} j + 2^k, 2^k i}(4n + 2) \equiv 0 \pmod{2^{k+1}}$ for all
$k, j, i, n \in \mathbb{N}$. -/
theorem overcoloredCount_two_pow_four_mul_add_two_modEq (k j i n : ℕ) :
    (overcoloredCount (2 ^ (k + 1) * j + 2 ^ k) (2 ^ k * i) (4 * n + 2) : ℤ) ≡
      0 [ZMOD (2 ^ (k + 1) : ℕ)] := by
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_two_zero_one ?_ n
  rw [map_overcoloredSeries, dissect_two_zero_overcoloredSeries_zmod_eq
    (fun _ hm ↦ two_pow_dvd_choose_two_mul_mul_pow (dvd_mul_right _ _) hm)
    (two_pow_dvd_add_two_pow k j i)]
  exact dissect_expand_of_pos_of_lt (NeZero.ne 2) one_pos (by decide) _

/-- Infinite family `\eqref{e1.65}` (`Paper_4.tex:232`):
$\bar{a}_{2^{k+1} j + 2^k - 1, 2^k i + 1}(4n + 3) \equiv 0 \pmod{2^{k+2}}$ for all
$k, j, i, n \in \mathbb{N}$. -/
theorem overcoloredCount_two_pow_sub_one_four_mul_add_three_modEq (k j i n : ℕ) :
    (overcoloredCount (2 ^ (k + 1) * j + 2 ^ k - 1) (2 ^ k * i + 1) (4 * n + 3) : ℤ) ≡
      0 [ZMOD (2 ^ (k + 2) : ℕ)] := by
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_two_one_one ?_ n
  rw [map_overcoloredSeries, dissect_two_one_overcoloredSeries_zmod_eq
    (fun _ hm ↦ two_pow_dvd_choose_succ_two_mul_succ_mul_pow (dvd_mul_right _ _) hm)
    (two_pow_dvd_add_sub_one k j i), dissect_nsmul,
    dissect_expand_of_pos_of_lt (NeZero.ne 2) one_pos (by decide), smul_zero]

/-- Infinite family `\eqref{e1.66}` (`Paper_4.tex:233`):
$\bar{a}_{2^{k+1} j + 2^k, 2^k i}(4n + 3) \equiv 0 \pmod{2^{k+2}}$ for all
$k, j, i, n \in \mathbb{N}$. -/
theorem overcoloredCount_two_pow_four_mul_add_three_modEq (k j i n : ℕ) :
    (overcoloredCount (2 ^ (k + 1) * j + 2 ^ k) (2 ^ k * i) (4 * n + 3) : ℤ) ≡
      0 [ZMOD (2 ^ (k + 2) : ℕ)] := by
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_two_one_one ?_ n
  rw [map_overcoloredSeries, dissect_two_one_overcoloredSeries_zmod_eq
    (fun _ hm ↦ two_pow_dvd_choose_two_mul_succ_mul_pow (dvd_mul_right _ _) hm)
    (two_pow_dvd_add_two_pow k j i), dissect_nsmul,
    dissect_expand_of_pos_of_lt (NeZero.ne 2) one_pos (by decide), smul_zero]

/-- Infinite family `\eqref{e1.68}` (`Paper_4.tex:234`):
$\bar{a}_{2^{k+1} j + 2^k, 2^k i}(8n + 4) \equiv 0 \pmod{2^{k+1}}$ for all
$k, j, i, n \in \mathbb{N}$. -/
theorem overcoloredCount_two_pow_eight_mul_add_four_modEq (k j i n : ℕ) :
    (overcoloredCount (2 ^ (k + 1) * j + 2 ^ k) (2 ^ k * i) (8 * n + 4) : ℤ) ≡
      0 [ZMOD (2 ^ (k + 1) : ℕ)] := by
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_two_zero_zero_one ?_ n
  rw [map_overcoloredSeries]
  set r : ℕ := 2 ^ (k + 1) * j + 2 ^ k
  set s : ℕ := 2 ^ k * i
  rw [dissect_two_zero_overcoloredSeries_zmod_eq
    (fun _ hm ↦ two_pow_dvd_choose_two_mul_mul_pow (dvd_mul_right _ _) hm)
    (two_pow_dvd_add_two_pow k j i), dissect_expand_zero]
  have hf1 : eulerPow (ZMod (2 ^ (k + 1))) 1 one_ne_zero (-2 * (3 * (s : ℤ) + 2 * (r : ℤ))) =
      eulerPow (ZMod (2 ^ (k + 1))) 1 one_ne_zero (-2 * ((3 * s + 2 * r : ℕ) : ℤ)) := by
    push_cast; rfl
  rw [hf1, eulerPow_one_neg_two_mul_natCast]
  have hM : 2 ^ k ∣ 3 * s + 2 * r := by
    dsimp only [r, s]
    rw [pow_succ']
    exact ⟨3 * i + 4 * j + 2, by ring⟩
  have hsum := binom_sum_zmod_eq_nsmul (d := 2 ^ (k + 1)) (N := 3 * s + 2 * r)
    (fun m ↦ (3 * s + 2 * r).choose m * 2 ^ m) fun _ hm ↦ two_pow_dvd_choose_mul_two_pow hM hm
  simp only [Nat.choose_zero_right, pow_zero, mul_one, one_nsmul] at hsum
  rw [hsum, mul_one]
  exact dissect_two_one_even_eulerPow_prod _ _ _ _ _ _

/-- Infinite family `\eqref{e1.69}` (`Paper_4.tex:235`):
$\bar{a}_{2^{k+1} j + 2^k - 1, 2^k i + 1}(8n + 5) \equiv 0 \pmod{2^{k+2}}$ for all
$k, j, i, n \in \mathbb{N}$. -/
theorem overcoloredCount_two_pow_sub_one_eight_mul_add_five_modEq (k j i n : ℕ) :
    (overcoloredCount (2 ^ (k + 1) * j + 2 ^ k - 1) (2 ^ k * i + 1) (8 * n + 5) : ℤ) ≡
      0 [ZMOD (2 ^ (k + 2) : ℕ)] := by
  rw [← coeff_overcoloredSeries ℤ]
  refine modEq_zero_of_dissect_two_one_zero_one ?_ n
  rw [map_overcoloredSeries]
  set r : ℕ := 2 ^ (k + 1) * j + 2 ^ k - 1
  set s : ℕ := 2 ^ k * i + 1
  rw [dissect_two_one_overcoloredSeries_zmod_eq
    (fun _ hm ↦ two_pow_dvd_choose_succ_two_mul_succ_mul_pow (dvd_mul_right _ _) hm)
    (two_pow_dvd_add_sub_one k j i), dissect_nsmul, dissect_expand_zero]
  have hf1 : eulerPow (ZMod (2 ^ (k + 2))) 1 one_ne_zero (-2 * (3 * (s : ℤ) + 2 * (r : ℤ) - 1)) =
      eulerPow (ZMod (2 ^ (k + 2))) 1 one_ne_zero (-2 * ((3 * s + 2 * r - 1 : ℕ) : ℤ)) := by
    have hs1 : 1 ≤ 3 * s + 2 * r := by dsimp only [s]; omega
    push_cast [hs1]
    rfl
  rw [hf1, eulerPow_one_neg_two_mul_natCast]
  have hM : 2 ^ k ∣ 3 * s + 2 * r - 1 := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsub : 2 * (2 ^ (k + 1) * j + 2 ^ k - 1) + 2 = 2 * (2 ^ (k + 1) * j + 2 ^ k) := by
      omega
    refine ⟨3 * i + 4 * j + 2, ?_⟩
    calc 3 * s + 2 * r - 1
        = 3 * (2 ^ k * i) + (2 * (2 ^ (k + 1) * j + 2 ^ k - 1) + 2) := by
          dsimp only [r, s]; omega
      _ = 3 * (2 ^ k * i) + 2 * (2 ^ (k + 1) * j + 2 ^ k) := by rw [hsub]
      _ = 2 ^ k * (3 * i + 4 * j + 2) := by rw [pow_succ']; ring
  have hS := two_smul_binom_sum_zmod_eq (d := 2 ^ (k + 2)) (N := 3 * s + 2 * r - 1)
    (fun m ↦ (3 * s + 2 * r - 1).choose m * 2 ^ m) fun _ hm ↦ by
      rw [pow_succ']
      exact mul_dvd_mul_left 2 (two_pow_dvd_choose_mul_two_pow hM hm)
  simp only [Nat.choose_zero_right, pow_zero, mul_one] at hS
  have hpull : ∀ (p1 p2 q s0 p3 : (ZMod (2 ^ (k + 2)))⟦X⟧),
      (2 : ℕ) • s0 = (2 : ℕ) • 1 →
      (2 * s : ℕ) • (p1 * p2 * (q * s0) * p3) = (2 * s : ℕ) • (p1 * p2 * q * p3) := by
    intro p1 p2 q s0 p3 hs0
    calc (2 * s : ℕ) • (p1 * p2 * (q * s0) * p3)
        = (s : ℕ) • (p1 * p2 * q * ((2 : ℕ) • s0) * p3) := by
          simp only [nsmul_eq_mul, Nat.cast_mul]; ring
      _ = (s : ℕ) • (p1 * p2 * q * ((2 : ℕ) • 1) * p3) := by rw [hs0]
      _ = (2 * s : ℕ) • (p1 * p2 * q * p3) := by
          simp only [nsmul_eq_mul, Nat.cast_mul, mul_one]; ring
  rw [hpull _ _ _ _ _ hS, dissect_nsmul, dissect_two_one_even_eulerPow_prod, smul_zero]

end Theorem16

end Papers.arxiv_2603_01669
