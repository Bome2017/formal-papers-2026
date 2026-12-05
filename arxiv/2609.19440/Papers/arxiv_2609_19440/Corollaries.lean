module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Jameson, James A. Sellers, "A uniform
   proof approach for congruences modulo 3 for partitions with $k$-colored odd parts",
   arXiv:2609.19440, https://arxiv.org/abs/2609.19440. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19440.MainTheorem

import Mathlib.Data.ZMod.Basic

/-!
# Shifted Internal Congruences and Infinite Families Modulo $3$ for $a_k(n)$

This module formalizes Section 4 and the corollary families of Section 1 of Marie Jameson and
James A. Sellers, *A uniform proof approach for congruences modulo 3 for partitions with
$k$-colored odd parts* (`arXiv:2609.19440`), under standard Lean axioms:

- **Shifted generating-series identity and $3$-dissection**:
  Proves `oddColoredPartitionSeries_sub_eq_bigFInvSeries_pow_mul` ($\phi_{3\alpha+2-24a}(q) =
  F(q)^{-3a} \phi_{3\alpha+2}(q)$) over any commutative ring `R`, its $3$-dissection
  `dissect_three_oddColoredPartitionSeries_sub` in `(ZMod 3)⟦X⟧`, and the coefficientwise
  shifted internal congruences `shifted_internal_congruence_zero` and
  `shifted_internal_congruence_one` linking $a_{3\alpha+2}$ and $a_{3\alpha+2-24a}$ modulo $3$.
- **Infinite family of infinite families**:
  Establishes the exact $8$-divisibility `eight_dvd_three_pow_mul_sixteen_add_sub` ($8 \mid
  3^{2m+2}(16 + b) - b$) and proves `infinite_family_congruences_mod_three`: for every
  $\alpha = 9a + b$ ($0 \le b < 9$) and all $m, n \in \mathbb{N}$,
  $a_{3^{2m+3}a + 3b + 2}(3^{2m+3}n + (3^{2m+2}(16 + b) - b) / 8) \equiv 0 \pmod{3}$,
  by induction on $m$ split by the residue $b \bmod 3$.
- **Specialization to $a_5(n)$ and concrete sanity checks**:
  Derives the classical $a_5(n)$ base congruence, internal congruence, and infinite family
  `a5_infinite_divisibility_mod_three` ($a_5(3^{2m+3}n + (153 \cdot 3^{2m} - 1)/8) \equiv 0
  \pmod{3}$), together with small-value non-vacuity checks.

## Main declarations

- `Papers.arxiv_2609_19440.oddColoredPartitionSeries_sub_eq_bigFInvSeries_pow_mul`:
  characteristic-free pairing $\phi_{3\alpha+2-24a}(q) = F(q)^{-3a} \phi_{3\alpha+2}(q)$.
- `Papers.arxiv_2609_19440.shifted_internal_congruence_zero`,
  `Papers.arxiv_2609_19440.shifted_internal_congruence_one`,
  `Papers.arxiv_2609_19440.shifted_internal_congruences_mod_three`: shifted internal congruences
  relating $a_{3\alpha+2}$ and $a_{3\alpha+2-24a}$ modulo $3$.
- `Papers.arxiv_2609_19440.eight_dvd_three_pow_mul_sixteen_add_sub`: exact divisibility
  $8 \mid 3^{2m+2}(16 + b) - b$.
- `Papers.arxiv_2609_19440.infinite_family_congruences_mod_three`: doubly infinite family of
  congruences modulo $3$ for all $a, m, n \in \mathbb{N}$ and $b < 9$.
- `Papers.arxiv_2609_19440.a5_infinite_divisibility_mod_three`: specialization at $k = 5$.

## Source correspondence

Source file: `Jameson_Sellers_ak_RamJ_16Sept2026.tex`:

- Section `\label{section:intro}`, and Section `\label{sec:proofofcors}`:
  `oddColoredPartitionSeries_sub_eq_bigFInvSeries_pow_mul`,
  `dissect_three_oddColoredPartitionSeries_sub`,
  `dissect_twentyseven_add_b_eq_neg_one_pow_mul_dissect_three_zero_sub`,
  `dissect_twentyseven_add_nine_add_b_eq_neg_one_pow_mul_dissect_three_one_sub`,
  `shifted_internal_congruence_zero`, `shifted_internal_congruence_one`,
  `shifted_internal_congruences_mod_three`.
- Section `\label{section:intro}`, and Section `\label{sec:proofofcors}`:
  `eight_dvd_three_pow_mul_sixteen_add_sub`, `infinite_family_congruences_mod_three`,
  `three_dvd_infinite_family_oddColoredPartitionCount`.
- Section `\label{section:intro}`, `\label{eqn:a5}` and $a_5(n)$ congruences:
  `eight_dvd_153_mul_three_pow_sub_one`, `a5_divisibility_twentyseven_add_nineteen`,
  `a5_internal_congruence_twentyseven_add_ten`, `a5_infinite_divisibility_mod_three`,
  `three_dvd_a5_infinite_divisibility`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_19440

open PowerSeries (X expand)
open scoped Finset PowerSeries

/-! ### Private Arithmetic and Power-Series Helpers -/

private theorem coeff_neg_one_pow_mul (k n : ℕ) (f : (ZMod 3)⟦X⟧) :
    ((-1 : (ZMod 3)⟦X⟧) ^ k * f).coeff n = (((-1 : ℤ) ^ k : ℤ) : ZMod 3) * f.coeff n := by
  have hC : (-1 : (ZMod 3)⟦X⟧) ^ k = PowerSeries.C ((((-1 : ℤ) ^ k : ℤ) : ZMod 3)) := by
    rw [← map_one (PowerSeries.C : ZMod 3 →+* (ZMod 3)⟦X⟧), ← map_neg, ← map_pow]
    simp
  rw [hC, PowerSeries.coeff_C_mul]

private theorem int_modEq_three_of_zmod_eq {a b : ℤ} (h : (a : ZMod 3) = (b : ZMod 3)) :
    a ≡ b [ZMOD 3] :=
  (ZMod.intCast_eq_intCast_iff a b 3).mp h

private theorem neg_one_pow_mul_neg_one_pow_eq_one (b : ℕ) :
    (-1 : (ZMod 3)⟦X⟧) ^ b * (-1 : (ZMod 3)⟦X⟧) ^ b = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_sq, one_pow, one_pow]

private theorem three_mul_add_two_sub_twentyfour_mul (α a b : ℕ) (hα : α = 9 * a + b) :
    3 * α + 2 - 24 * a = 3 * a + 3 * b + 2 := by
  omega

/-! ### Shifted Generating-Function Identity and Shifted Internal Congruences -/

section ShiftedInternalCongruences

/-- Characteristic-free pairing identity over any commutative ring `R`:
$\phi_{3a + 3b + 2}(q) = F(q)^{-3a} \phi_{27a + 3b + 2}(q)$. -/
theorem oddColoredPartitionSeries_three_mul_add_three_mul_add_two (R : Type*) [CommRing R]
    (a b : ℕ) :
    oddColoredPartitionSeries R (3 * a + 3 * b + 2) =
      bigFInvSeries R ^ (3 * a) * oddColoredPartitionSeries R (27 * a + 3 * b + 2) := by
  rw [oddColoredPartitionSeries_eq_fSeries_pow_mul_fInvSeries_pow R (by omega : 1 ≤ _),
    oddColoredPartitionSeries_eq_fSeries_pow_mul_fInvSeries_pow R (by omega : 1 ≤ _),
    bigFInvSeries_def,
    show 3 * a + 3 * b + 2 - 1 = 3 * a + 3 * b + 1 by omega,
    show 27 * a + 3 * b + 2 - 1 = 27 * a + 3 * b + 1 by omega]
  have hpow1 : (fSeries R 1 one_ne_zero ^ 8 * fInvSeries R 2 (NeZero.ne 2) ^ 8) ^ (3 * a) =
      fSeries R 1 one_ne_zero ^ (24 * a) * fInvSeries R 2 (NeZero.ne 2) ^ (24 * a) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    congr 2 <;> omega
  have h27a : fSeries R 2 (NeZero.ne 2) ^ (27 * a + 3 * b + 1) =
      fSeries R 2 (NeZero.ne 2) ^ (3 * a + 3 * b + 1) *
        fSeries R 2 (NeZero.ne 2) ^ (24 * a) := by
    rw [show 27 * a + 3 * b + 1 = (3 * a + 3 * b + 1) + 24 * a by omega, pow_add]
  have h27b : fInvSeries R 1 one_ne_zero ^ (27 * a + 3 * b + 2) =
      fInvSeries R 1 one_ne_zero ^ (3 * a + 3 * b + 2) *
        fInvSeries R 1 one_ne_zero ^ (24 * a) := by
    rw [show 27 * a + 3 * b + 2 = (3 * a + 3 * b + 2) + 24 * a by omega, pow_add]
  rw [hpow1, h27a, h27b]
  calc fSeries R 2 (NeZero.ne 2) ^ (3 * a + 3 * b + 1) *
        fInvSeries R 1 one_ne_zero ^ (3 * a + 3 * b + 2)
      = (fSeries R 2 (NeZero.ne 2) ^ (3 * a + 3 * b + 1) *
          fInvSeries R 1 one_ne_zero ^ (3 * a + 3 * b + 2)) *
          ((fSeries R 1 one_ne_zero * fInvSeries R 1 one_ne_zero) ^ (24 * a) *
            (fInvSeries R 2 (NeZero.ne 2) * fSeries R 2 (NeZero.ne 2)) ^ (24 * a)) := by
          rw [fSeries_mul_fInvSeries, fInvSeries_mul_fSeries, one_pow, mul_one, mul_one]
    _ = fSeries R 1 one_ne_zero ^ (24 * a) * fInvSeries R 2 (NeZero.ne 2) ^ (24 * a) *
          (fSeries R 2 (NeZero.ne 2) ^ (3 * a + 3 * b + 1) *
            fSeries R 2 (NeZero.ne 2) ^ (24 * a) *
            (fInvSeries R 1 one_ne_zero ^ (3 * a + 3 * b + 2) *
              fInvSeries R 1 one_ne_zero ^ (24 * a))) := by
          rw [mul_pow, mul_pow]
          ring

/-- Characteristic-free shifted generating-series pairing identity: when $\alpha = 9a + b$,
$\phi_{3\alpha+2-24a}(q) = F(q)^{-3a} \phi_{3\alpha+2}(q)$ in $R\llbracket X \rrbracket$. -/
theorem oddColoredPartitionSeries_sub_eq_bigFInvSeries_pow_mul (R : Type*) [CommRing R]
    (α a b : ℕ) (hα : α = 9 * a + b) :
    oddColoredPartitionSeries R (3 * α + 2 - 24 * a) =
      bigFInvSeries R ^ (3 * a) * oddColoredPartitionSeries R (3 * α + 2) := by
  rw [three_mul_add_two_sub_twentyfour_mul α a b hα,
    show 3 * α + 2 = 27 * a + 3 * b + 2 by omega]
  exact oddColoredPartitionSeries_three_mul_add_three_mul_add_two R a b

/-- General $3$-dissection shift modulo $3$: for $\alpha = 9a + b$ and $r < 3$,
$\mathrm{dissect}_{3, r}(\phi_{3\alpha+2-24a}(q)) =
F(q)^{-a} \mathrm{dissect}_{3, r}(\phi_{3\alpha+2}(q))$ in `(ZMod 3)⟦X⟧`. -/
theorem dissect_three_oddColoredPartitionSeries_sub (α a b r : ℕ) (hα : α = 9 * a + b)
    (hr : r < 3) :
    PowerSeries.dissect 3 r (oddColoredPartitionSeries (ZMod 3) (3 * α + 2 - 24 * a)) =
      bigFInvSeries (ZMod 3) ^ a *
        PowerSeries.dissect 3 r (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) := by
  rw [oddColoredPartitionSeries_sub_eq_bigFInvSeries_pow_mul (ZMod 3) α a b hα]
  have hF : bigFInvSeries (ZMod 3) ^ (3 * a) =
      expand 3 (NeZero.ne 3) (bigFInvSeries (ZMod 3) ^ a) := by
    rw [mul_comm 3 a, pow_mul, ← expand_three_eq_pow_three]
  rw [hF, PowerSeries.dissect_expand_mul (NeZero.ne 3) hr]

/-- First shifted $27$-dissection identity in `(ZMod 3)⟦X⟧`: when $\alpha = 9a + b$ with $b < 9$,
$\mathrm{dissect}_{27, b}(\phi_{3\alpha+2}(q)) =
(-1)^b \mathrm{dissect}_{3, 0}(\phi_{3\alpha+2-24a}(q))$. -/
theorem dissect_twentyseven_add_b_eq_neg_one_pow_mul_dissect_three_zero_sub (α a b : ℕ)
    (hα : α = 9 * a + b) (hb : b < 9) :
    PowerSeries.dissect 27 b (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      (-1 : (ZMod 3)⟦X⟧) ^ b *
        PowerSeries.dissect 3 0 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2 - 24 * a)) := by
  rw [dissect_twentyseven_add_b_oddColoredPartitionSeries α a b hα hb, mul_assoc,
    ← dissect_three_oddColoredPartitionSeries_sub α a b 0 hα (by decide)]

/-- Symmetric residue-$0$ dissection form of the first shifted internal congruence in
`(ZMod 3)⟦X⟧`. -/
theorem dissect_three_zero_oddColoredPartitionSeries_sub (α a b : ℕ) (hα : α = 9 * a + b)
    (hb : b < 9) :
    PowerSeries.dissect 3 0 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2 - 24 * a)) =
      (-1 : (ZMod 3)⟦X⟧) ^ b *
        PowerSeries.dissect 27 b (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) := by
  rw [dissect_twentyseven_add_b_eq_neg_one_pow_mul_dissect_three_zero_sub α a b hα hb, ← mul_assoc,
    neg_one_pow_mul_neg_one_pow_eq_one, one_mul]

/-- Second shifted $27$-dissection identity in `(ZMod 3)⟦X⟧`: when $\alpha = 9a + b$ with
$b < 9$, $\mathrm{dissect}_{27, 9+b}(\phi_{3\alpha+2}(q)) =
(-1)^{b+1} \mathrm{dissect}_{3, 1}(\phi_{3\alpha+2-24a}(q))$. -/
theorem dissect_twentyseven_add_nine_add_b_eq_neg_one_pow_mul_dissect_three_one_sub (α a b : ℕ)
    (hα : α = 9 * a + b) (hb : b < 9) :
    PowerSeries.dissect 27 (9 + b) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) =
      (-1 : (ZMod 3)⟦X⟧) ^ (b + 1) *
        PowerSeries.dissect 3 1 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2 - 24 * a)) := by
  rw [dissect_twentyseven_add_nine_add_b_oddColoredPartitionSeries α a b hα hb, mul_assoc,
    ← dissect_three_oddColoredPartitionSeries_sub α a b 1 hα (by decide)]

/-- Symmetric residue-$1$ dissection form of the second shifted internal congruence in
`(ZMod 3)⟦X⟧`. -/
theorem dissect_three_one_oddColoredPartitionSeries_sub (α a b : ℕ) (hα : α = 9 * a + b)
    (hb : b < 9) :
    PowerSeries.dissect 3 1 (oddColoredPartitionSeries (ZMod 3) (3 * α + 2 - 24 * a)) =
      (-1 : (ZMod 3)⟦X⟧) ^ (b + 1) *
        PowerSeries.dissect 27 (9 + b) (oddColoredPartitionSeries (ZMod 3) (3 * α + 2)) := by
  rw [dissect_twentyseven_add_nine_add_b_eq_neg_one_pow_mul_dissect_three_one_sub α a b hα hb,
    ← mul_assoc, neg_one_pow_mul_neg_one_pow_eq_one, one_mul]

/-- First shifted internal congruence modulo $3$: if $\alpha = 9a + b$ with $b < 9$, then
$a_{3\alpha+2}(27n + b) \equiv (-1)^b a_{3\alpha+2-24a}(3n) \pmod{3}$ for all $n \in \mathbb{N}$.
-/
theorem shifted_internal_congruence_zero (α a b n : ℕ) (hα : α = 9 * a + b) (hb : b < 9) :
    (oddColoredPartitionCount (3 * α + 2) (27 * n + b) : ℤ) ≡
      (-1 : ℤ) ^ b * oddColoredPartitionCount (3 * α + 2 - 24 * a) (3 * n) [ZMOD 3] := by
  refine int_modEq_three_of_zmod_eq ?_
  have h := congrArg (PowerSeries.coeff n)
    (dissect_twentyseven_add_b_eq_neg_one_pow_mul_dissect_three_zero_sub α a b hα hb)
  rw [PowerSeries.coeff_dissect, coeff_oddColoredPartitionSeries, coeff_neg_one_pow_mul,
    PowerSeries.coeff_dissect, add_zero, coeff_oddColoredPartitionSeries] at h
  simpa only [Int.cast_natCast, Int.cast_mul] using h

/-- Second shifted internal congruence modulo $3$: if $\alpha = 9a + b$ with $b < 9$, then
$a_{3\alpha+2}(27n + 9 + b) \equiv (-1)^{b+1} a_{3\alpha+2-24a}(3n + 1) \pmod{3}$ for all
$n \in \mathbb{N}$. -/
theorem shifted_internal_congruence_one (α a b n : ℕ) (hα : α = 9 * a + b) (hb : b < 9) :
    (oddColoredPartitionCount (3 * α + 2) (27 * n + 9 + b) : ℤ) ≡
      (-1 : ℤ) ^ (b + 1) * oddColoredPartitionCount (3 * α + 2 - 24 * a) (3 * n + 1) [ZMOD 3] := by
  refine int_modEq_three_of_zmod_eq ?_
  have h := congrArg (PowerSeries.coeff n)
    (dissect_twentyseven_add_nine_add_b_eq_neg_one_pow_mul_dissect_three_one_sub α a b hα hb)
  rw [PowerSeries.coeff_dissect, coeff_oddColoredPartitionSeries, coeff_neg_one_pow_mul,
    PowerSeries.coeff_dissect, coeff_oddColoredPartitionSeries, ← add_assoc] at h
  simpa only [Int.cast_natCast, Int.cast_mul] using h

/-- Combined shifted internal congruences modulo $3$ for $\alpha = 9a + b$ with $b < 9$. -/
theorem shifted_internal_congruences_mod_three (α a b n : ℕ) (hα : α = 9 * a + b) (hb : b < 9) :
    ((oddColoredPartitionCount (3 * α + 2) (27 * n + b) : ℤ) ≡
        (-1 : ℤ) ^ b * oddColoredPartitionCount (3 * α + 2 - 24 * a) (3 * n) [ZMOD 3]) ∧
      ((oddColoredPartitionCount (3 * α + 2) (27 * n + 9 + b) : ℤ) ≡
        (-1 : ℤ) ^ (b + 1) * oddColoredPartitionCount (3 * α + 2 - 24 * a) (3 * n + 1)
          [ZMOD 3]) :=
  ⟨shifted_internal_congruence_zero α a b n hα hb,
   shifted_internal_congruence_one α a b n hα hb⟩

/-- Algebraic form of the first shifted internal congruence modulo $3$ for $b < 9$:
$a_{27a+3b+2}(27n + b) \equiv (-1)^b a_{3a+3b+2}(3n) \pmod{3}$. -/
theorem shifted_internal_congruence_zero_eq (a b n : ℕ) (hb : b < 9) :
    (oddColoredPartitionCount (27 * a + 3 * b + 2) (27 * n + b) : ℤ) ≡
      (-1 : ℤ) ^ b * oddColoredPartitionCount (3 * a + 3 * b + 2) (3 * n) [ZMOD 3] := by
  have h := shifted_internal_congruence_zero (9 * a + b) a b n rfl hb
  rw [three_mul_add_two_sub_twentyfour_mul (9 * a + b) a b rfl,
    show 3 * (9 * a + b) + 2 = 27 * a + 3 * b + 2 by omega] at h
  exact h

/-- Algebraic form of the second shifted internal congruence modulo $3$ for $b < 9$:
$a_{27a+3b+2}(27n + 9 + b) \equiv (-1)^{b+1} a_{3a+3b+2}(3n + 1) \pmod{3}$. -/
theorem shifted_internal_congruence_one_eq (a b n : ℕ) (hb : b < 9) :
    (oddColoredPartitionCount (27 * a + 3 * b + 2) (27 * n + 9 + b) : ℤ) ≡
      (-1 : ℤ) ^ (b + 1) * oddColoredPartitionCount (3 * a + 3 * b + 2) (3 * n + 1) [ZMOD 3] := by
  have h := shifted_internal_congruence_one (9 * a + b) a b n rfl hb
  rw [three_mul_add_two_sub_twentyfour_mul (9 * a + b) a b rfl,
    show 3 * (9 * a + b) + 2 = 27 * a + 3 * b + 2 by omega] at h
  exact h

end ShiftedInternalCongruences

/-! ### Infinite Family of Infinite Families Modulo $3$ -/

section InfiniteFamilies

private theorem three_pow_two_mul_add_two_mod_eight (m : ℕ) :
    3 ^ (2 * m + 2) ≡ 1 [MOD 8] := by
  have h9 : 9 ≡ 1 [MOD 8] := by decide
  rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]
  simpa using h9.pow (m + 1)

private theorem le_three_pow_mul_sixteen_add (b m : ℕ) :
    b ≤ 3 ^ (2 * m + 2) * (16 + b) := by
  have h1 : 1 ≤ 3 ^ (2 * m + 2) := Nat.one_le_pow _ _ (by decide)
  calc b ≤ 1 * (16 + b) := by omega
    _ ≤ 3 ^ (2 * m + 2) * (16 + b) := Nat.mul_le_mul_right (16 + b) h1

/-- Exact divisibility $8 \mid 3^{2m+2}(16 + b) - b$ for all $b, m \in \mathbb{N}$. -/
theorem eight_dvd_three_pow_mul_sixteen_add_sub (b m : ℕ) :
    8 ∣ 3 ^ (2 * m + 2) * (16 + b) - b := by
  have hmod : 3 ^ (2 * m + 2) * (16 + b) ≡ b [MOD 8] := by
    have hb16 : 16 + b ≡ b [MOD 8] := by
      change (16 + b) % 8 = b % 8
      omega
    simpa [one_mul] using (three_pow_two_mul_add_two_mod_eight m).mul hb16
  change (3 ^ (2 * m + 2) * (16 + b)) % 8 = b % 8 at hmod
  have hle : b ≤ 3 ^ (2 * m + 2) * (16 + b) := le_three_pow_mul_sixteen_add b m
  refine ⟨(3 ^ (2 * m + 2) * (16 + b) - b) / 8, ?_⟩
  omega

private theorem three_pow_mul_sixteen_add_sub_div_eight_zero (b : ℕ) :
    (3 ^ (2 * 0 + 2) * (16 + b) - b) / 8 = 18 + b := by
  norm_num
  omega

private theorem nine_mul_shift_add_eq_shift_succ (b m : ℕ) :
    9 * ((3 ^ (2 * m + 2) * (16 + b) - b) / 8) + b =
      (3 ^ (2 * (m + 1) + 2) * (16 + b) - b) / 8 := by
  have hdvd : 8 ∣ 3 ^ (2 * m + 2) * (16 + b) - b :=
    eight_dvd_three_pow_mul_sixteen_add_sub b m
  have h8 : 8 * ((3 ^ (2 * m + 2) * (16 + b) - b) / 8) = 3 ^ (2 * m + 2) * (16 + b) - b :=
    Nat.mul_div_cancel' hdvd
  have hle : b ≤ 3 ^ (2 * m + 2) * (16 + b) := le_three_pow_mul_sixteen_add b m
  have hpow : 3 ^ (2 * (m + 1) + 2) = 9 * 3 ^ (2 * m + 2) := by
    rw [show 2 * (m + 1) + 2 = 2 + (2 * m + 2) by omega, pow_add]
    norm_num
  have hmul : 8 * (9 * ((3 ^ (2 * m + 2) * (16 + b) - b) / 8) + b) =
      3 ^ (2 * (m + 1) + 2) * (16 + b) - b := by
    rw [hpow, mul_assoc 9 (3 ^ (2 * m + 2)) (16 + b)]
    omega
  rw [← hmul, Nat.mul_div_cancel_left _ (by decide)]

private theorem three_dvd_eight_mul_shift_add (b m : ℕ) :
    3 ∣ 8 * ((3 ^ (2 * m + 2) * (16 + b) - b) / 8) + b := by
  have h8 : 8 * ((3 ^ (2 * m + 2) * (16 + b) - b) / 8) = 3 ^ (2 * m + 2) * (16 + b) - b :=
    Nat.mul_div_cancel' (eight_dvd_three_pow_mul_sixteen_add_sub b m)
  have hle : b ≤ 3 ^ (2 * m + 2) * (16 + b) := le_three_pow_mul_sixteen_add b m
  rw [h8, Nat.sub_add_cancel hle]
  exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) (16 + b)

private theorem shift_mod_three_of_mod_three_eq_zero (b m : ℕ) (hb : b % 3 = 0) :
    ((3 ^ (2 * m + 2) * (16 + b) - b) / 8) % 3 = 0 := by
  have hdvd := three_dvd_eight_mul_shift_add b m
  omega

private theorem shift_mod_three_of_mod_three_eq_one (b m : ℕ) (hb : b % 3 = 1) :
    ((3 ^ (2 * m + 2) * (16 + b) - b) / 8) % 3 = 1 := by
  have hdvd := three_dvd_eight_mul_shift_add b m
  omega

private theorem shift_mod_twentyseven_of_mod_three_eq_two (b m : ℕ) (hb9 : b < 9)
    (hb : b % 3 = 2) :
    ((3 ^ (2 * m + 2) * (16 + b) - b) / 8) % 27 = 18 + b := by
  induction m with
  | zero =>
    rw [three_pow_mul_sixteen_add_sub_div_eight_zero]
    omega
  | succ m ih =>
    rw [← nine_mul_shift_add_eq_shift_succ b m]
    omega

/-- Infinite family of infinite families of congruences modulo $3$:
for every $\alpha = 9a + b$ with $0 \le b < 9$ and all $m, n \in \mathbb{N}$,
$a_{3^{2m+3}a + 3b + 2}(3^{2m+3}n + (3^{2m+2}(16 + b) - b) / 8) \equiv 0 \pmod{3}$. -/
theorem infinite_family_congruences_mod_three (a b m n : ℕ) (hb : b < 9) :
    oddColoredPartitionCount (3 ^ (2 * m + 3) * a + 3 * b + 2)
        (3 ^ (2 * m + 3) * n + (3 ^ (2 * m + 2) * (16 + b) - b) / 8) ≡ 0 [MOD 3] := by
  induction m generalizing n with
  | zero =>
    have hk : 3 ^ (2 * 0 + 3) * a + 3 * b + 2 = 3 * (9 * a + b) + 2 := by
      norm_num
      ring
    have hn : 3 ^ (2 * 0 + 3) * n + (3 ^ (2 * 0 + 2) * (16 + b) - b) / 8 = 27 * n + (18 + b) := by
      rw [three_pow_mul_sixteen_add_sub_div_eight_zero]
      norm_num
    rw [hk, hn]
    exact sellers_divisibility_mod_three (9 * a + b) a b n rfl hb
  | succ m ih =>
    have hmod : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases hmod with hb0 | hb1 | hb2
    · set s : ℕ := (3 ^ (2 * m + 2) * (16 + b) - b) / 8
      have hs0 : s % 3 = 0 := shift_mod_three_of_mod_three_eq_zero b m hb0
      let a' : ℕ := 3 ^ (2 * m + 2) * a
      let α' : ℕ := 9 * a' + b
      let n' : ℕ := 3 ^ (2 * m + 2) * n + s / 3
      have hpow_succ : 3 ^ (2 * (m + 1) + 3) = 27 * 3 ^ (2 * m + 2) := by
        rw [show 2 * (m + 1) + 3 = 3 + (2 * m + 2) by omega, pow_add]
        norm_num
      have hpow_cur : 3 ^ (2 * m + 3) = 3 * 3 ^ (2 * m + 2) := by
        rw [show 2 * m + 3 = 1 + (2 * m + 2) by omega, pow_add]
        norm_num
      have hk1 : 3 * α' + 2 = 3 ^ (2 * (m + 1) + 3) * a + 3 * b + 2 := by
        dsimp [α', a']
        rw [hpow_succ]
        ring
      have hk2 : 3 * α' + 2 - 24 * a' = 3 ^ (2 * m + 3) * a + 3 * b + 2 := by
        rw [three_mul_add_two_sub_twentyfour_mul α' a' b rfl]
        dsimp [a']
        rw [hpow_cur]
        ring
      have hs_eq : s = 3 * (s / 3) := by omega
      have harg1 : 27 * n' + b = 3 ^ (2 * (m + 1) + 3) * n +
          (3 ^ (2 * (m + 1) + 2) * (16 + b) - b) / 8 := by
        rw [← nine_mul_shift_add_eq_shift_succ b m]
        change 27 * (3 ^ (2 * m + 2) * n + s / 3) + b = 3 ^ (2 * (m + 1) + 3) * n + (9 * s + b)
        rw [hpow_succ]
        nth_rw 2 [hs_eq]
        ring
      have harg2 : 3 * n' = 3 ^ (2 * m + 3) * n + s := by
        dsimp [n']
        rw [hpow_cur]
        conv_rhs => rw [hs_eq]
        ring
      have hcong := shifted_internal_congruence_zero α' a' b n' rfl hb
      rw [hk2, hk1, harg1, harg2] at hcong
      have hih : (oddColoredPartitionCount (3 ^ (2 * m + 3) * a + 3 * b + 2)
          (3 ^ (2 * m + 3) * n + s) : ℤ) ≡ 0 [ZMOD 3] :=
        Int.natCast_modEq_iff.mpr (ih n)
      have hmul : (-1 : ℤ) ^ b * oddColoredPartitionCount (3 ^ (2 * m + 3) * a + 3 * b + 2)
          (3 ^ (2 * m + 3) * n + s) ≡ (-1 : ℤ) ^ b * 0 [ZMOD 3] :=
        Int.ModEq.mul_left _ hih
      rw [mul_zero] at hmul
      exact Int.natCast_modEq_iff.mp (hcong.trans hmul)
    · set s : ℕ := (3 ^ (2 * m + 2) * (16 + b) - b) / 8
      have hs1 : s % 3 = 1 := shift_mod_three_of_mod_three_eq_one b m hb1
      let a' : ℕ := 3 ^ (2 * m + 2) * a
      let α' : ℕ := 9 * a' + b
      let n' : ℕ := 3 ^ (2 * m + 2) * n + s / 3
      have hpow_succ : 3 ^ (2 * (m + 1) + 3) = 27 * 3 ^ (2 * m + 2) := by
        rw [show 2 * (m + 1) + 3 = 3 + (2 * m + 2) by omega, pow_add]
        norm_num
      have hpow_cur : 3 ^ (2 * m + 3) = 3 * 3 ^ (2 * m + 2) := by
        rw [show 2 * m + 3 = 1 + (2 * m + 2) by omega, pow_add]
        norm_num
      have hk1 : 3 * α' + 2 = 3 ^ (2 * (m + 1) + 3) * a + 3 * b + 2 := by
        dsimp [α', a']
        rw [hpow_succ]
        ring
      have hk2 : 3 * α' + 2 - 24 * a' = 3 ^ (2 * m + 3) * a + 3 * b + 2 := by
        rw [three_mul_add_two_sub_twentyfour_mul α' a' b rfl]
        dsimp [a']
        rw [hpow_cur]
        ring
      have hs_eq : s = 3 * (s / 3) + 1 := by omega
      have harg1 : 27 * n' + 9 + b = 3 ^ (2 * (m + 1) + 3) * n +
          (3 ^ (2 * (m + 1) + 2) * (16 + b) - b) / 8 := by
        rw [← nine_mul_shift_add_eq_shift_succ b m]
        change 27 * (3 ^ (2 * m + 2) * n + s / 3) + 9 + b =
          3 ^ (2 * (m + 1) + 3) * n + (9 * s + b)
        rw [hpow_succ]
        nth_rw 2 [hs_eq]
        ring
      have harg2 : 3 * n' + 1 = 3 ^ (2 * m + 3) * n + s := by
        dsimp [n']
        rw [hpow_cur]
        conv_rhs => rw [hs_eq]
        ring
      have hcong := shifted_internal_congruence_one α' a' b n' rfl hb
      rw [hk2, hk1, harg1, harg2] at hcong
      have hih : (oddColoredPartitionCount (3 ^ (2 * m + 3) * a + 3 * b + 2)
          (3 ^ (2 * m + 3) * n + s) : ℤ) ≡ 0 [ZMOD 3] :=
        Int.natCast_modEq_iff.mpr (ih n)
      have hmul : (-1 : ℤ) ^ (b + 1) * oddColoredPartitionCount (3 ^ (2 * m + 3) * a + 3 * b + 2)
          (3 ^ (2 * m + 3) * n + s) ≡ (-1 : ℤ) ^ (b + 1) * 0 [ZMOD 3] :=
        Int.ModEq.mul_left _ hih
      rw [mul_zero] at hmul
      exact Int.natCast_modEq_iff.mp (hcong.trans hmul)
    · set s : ℕ := (3 ^ (2 * (m + 1) + 2) * (16 + b) - b) / 8
      have hs27 : s % 27 = 18 + b := shift_mod_twentyseven_of_mod_three_eq_two b (m + 1) hb hb2
      let a' : ℕ := 3 ^ (2 * (m + 1)) * a
      let α' : ℕ := 9 * a' + b
      let n' : ℕ := 3 ^ (2 * (m + 1)) * n + s / 27
      have hpow_succ : 3 ^ (2 * (m + 1) + 3) = 27 * 3 ^ (2 * (m + 1)) := by
        rw [show 2 * (m + 1) + 3 = 3 + 2 * (m + 1) by omega, pow_add]
        norm_num
      have hk : 3 * α' + 2 = 3 ^ (2 * (m + 1) + 3) * a + 3 * b + 2 := by
        dsimp [α', a']
        rw [hpow_succ]
        ring
      have hs_eq : s = 27 * (s / 27) + (18 + b) := by omega
      have harg : 27 * n' + (18 + b) = 3 ^ (2 * (m + 1) + 3) * n + s := by
        dsimp [n']
        rw [hpow_succ]
        nth_rw 2 [hs_eq]
        ring
      rw [← hk, ← harg]
      exact sellers_divisibility_mod_three α' a' b n' rfl hb

/-- Divisibility-by-$3$ form of the infinite family of congruences for $0 \le b < 9$. -/
theorem three_dvd_infinite_family_oddColoredPartitionCount (a b m n : ℕ) (hb : b < 9) :
    3 ∣ oddColoredPartitionCount (3 ^ (2 * m + 3) * a + 3 * b + 2)
      (3 ^ (2 * m + 3) * n + (3 ^ (2 * m + 2) * (16 + b) - b) / 8) :=
  Nat.dvd_of_mod_eq_zero (infinite_family_congruences_mod_three a b m n hb)

end InfiniteFamilies

/-! ### Specialization to $a_5(n)$ and Concrete Intended-Domain Checks -/

section A5AndConcreteChecks

/-- Exact divisibility $8 \mid 153 \cdot 3^{2m} - 1$ for all $m \in \mathbb{N}$. -/
theorem eight_dvd_153_mul_three_pow_sub_one (m : ℕ) :
    8 ∣ 153 * 3 ^ (2 * m) - 1 := by
  have h : 3 ^ (2 * m + 2) * (16 + 1) - 1 = 153 * 3 ^ (2 * m) - 1 := by
    congr 1
    rw [pow_add]
    ring
  rw [← h]
  exact eight_dvd_three_pow_mul_sixteen_add_sub 1 m

/-- Initial divisibility congruence for $a_5(n)$: $a_5(27n + 19) \equiv 0 \pmod{3}$. -/
theorem a5_divisibility_twentyseven_add_nineteen (n : ℕ) :
    oddColoredPartitionCount 5 (27 * n + 19) ≡ 0 [MOD 3] :=
  sellers_divisibility_mod_three 1 0 1 n rfl (by decide)

/-- Internal congruence for $a_5(n)$: $a_5(27n + 10) \equiv a_5(3n + 1) \pmod{3}$ in
`ℤ`. -/
theorem a5_internal_congruence_twentyseven_add_ten (n : ℕ) :
    (oddColoredPartitionCount 5 (27 * n + 10) : ℤ) ≡
      (oddColoredPartitionCount 5 (3 * n + 1) : ℤ) [ZMOD 3] := by
  have h := internal_congruence_setB 1 n (by decide)
  simpa using h

/-- Natural-number congruence form $a_5(27n + 10) \equiv a_5(3n + 1) \pmod{3}$. -/
theorem a5_internal_congruence_twentyseven_add_ten_nat (n : ℕ) :
    oddColoredPartitionCount 5 (27 * n + 10) ≡ oddColoredPartitionCount 5 (3 * n + 1) [MOD 3] :=
  Int.natCast_modEq_iff.mp (a5_internal_congruence_twentyseven_add_ten n)

/-- Infinite family of divisibility properties modulo $3$ for $a_5(n)$:
$a_5(3^{2m+3}n + (153 \cdot 3^{2m} - 1) / 8) \equiv 0 \pmod{3}$ for all $m, n \in \mathbb{N}$. -/
theorem a5_infinite_divisibility_mod_three (m n : ℕ) :
    oddColoredPartitionCount 5 (3 ^ (2 * m + 3) * n + (153 * 3 ^ (2 * m) - 1) / 8) ≡ 0 [MOD 3] := by
  have h := infinite_family_congruences_mod_three 0 1 m n (by decide)
  have hk : 3 ^ (2 * m + 3) * 0 + 3 * 1 + 2 = 5 := by ring
  have hnum : 3 ^ (2 * m + 2) * (16 + 1) - 1 = 153 * 3 ^ (2 * m) - 1 := by
    congr 1
    rw [pow_add]
    ring
  rwa [hk, hnum] at h

/-- Divisibility-by-$3$ form for $a_5(n)$:
$3 \mid a_5(3^{2m+3}n + (153 \cdot 3^{2m} - 1) / 8)$. -/
theorem three_dvd_a5_infinite_divisibility (m n : ℕ) :
    3 ∣ oddColoredPartitionCount 5 (3 ^ (2 * m + 3) * n + (153 * 3 ^ (2 * m) - 1) / 8) :=
  Nat.dvd_of_mod_eq_zero (a5_infinite_divisibility_mod_three m n)

/-- Concrete specialization of the $a_5(n)$ infinite family at $m = 1$:
$a_5(243n + 172) \equiv 0 \pmod{3}$. -/
theorem a5_infinite_divisibility_m_one (n : ℕ) :
    oddColoredPartitionCount 5 (243 * n + 172) ≡ 0 [MOD 3] := by
  have h := a5_infinite_divisibility_mod_three 1 n
  norm_num at h
  exact h

/-- Concrete specialization for $a_8(n)$ ($a = 0, b = 2$) at $m = 0$:
$a_8(27n + 20) \equiv 0 \pmod{3}$. -/
theorem a8_divisibility_twentyseven_add_twenty (n : ℕ) :
    oddColoredPartitionCount 8 (27 * n + 20) ≡ 0 [MOD 3] := by
  have h := infinite_family_congruences_mod_three 0 2 0 n (by decide)
  norm_num at h
  exact h

/-- Concrete specialization for $a_8(n)$ ($a = 0, b = 2$) at $m = 1$:
$a_8(243n + 182) \equiv 0 \pmod{3}$. -/
theorem a8_infinite_divisibility_m_one (n : ℕ) :
    oddColoredPartitionCount 8 (243 * n + 182) ≡ 0 [MOD 3] := by
  have h := infinite_family_congruences_mod_three 0 2 1 n (by decide)
  norm_num at h
  exact h

/-- Concrete non-vacuity check for the shifted internal congruence at
$\alpha = 10 = 9 \cdot 1 + 1$ and $n = 0$: $a_{32}(1) = 32 \equiv -a_8(0) = -1 \pmod{3}$. -/
theorem shifted_internal_congruence_witness_alpha_ten :
    (oddColoredPartitionCount (3 * 10 + 2) (27 * 0 + 1) : ℤ) = 32 ∧
      (oddColoredPartitionCount (3 * 10 + 2 - 24 * 1) (3 * 0) : ℤ) = 1 ∧
      ((oddColoredPartitionCount (3 * 10 + 2) (27 * 0 + 1) : ℤ) ≡
        (-1 : ℤ) ^ 1 * oddColoredPartitionCount (3 * 10 + 2 - 24 * 1) (3 * 0) [ZMOD 3]) := by
  refine ⟨?_, ?_, shifted_internal_congruence_zero 10 1 1 0 rfl (by decide)⟩
  · simp [oddColoredPartitionCount_one_right]
  · simp [coeff_oddColoredPartitionCount_zero]

/-- Concrete non-vacuity check for the shifted internal congruence at
$\alpha = 9 = 9 \cdot 1 + 0$ and $n = 0$: $a_{29}(0) = 1 \equiv a_5(0) = 1 \pmod{3}$. -/
theorem shifted_internal_congruence_witness_alpha_nine :
    (oddColoredPartitionCount (3 * 9 + 2) (27 * 0 + 0) : ℤ) = 1 ∧
      (oddColoredPartitionCount (3 * 9 + 2 - 24 * 1) (3 * 0) : ℤ) = 1 ∧
      ((oddColoredPartitionCount (3 * 9 + 2) (27 * 0 + 0) : ℤ) ≡
        (-1 : ℤ) ^ 0 * oddColoredPartitionCount (3 * 9 + 2 - 24 * 1) (3 * 0) [ZMOD 3]) := by
  refine ⟨?_, ?_, shifted_internal_congruence_zero 9 1 0 0 rfl (by decide)⟩
  · simp [coeff_oddColoredPartitionCount_zero]
  · simp [coeff_oddColoredPartitionCount_zero]

end A5AndConcreteChecks

end Papers.arxiv_2609_19440
