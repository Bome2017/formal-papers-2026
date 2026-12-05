module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robson da Silva and James A. Sellers,
   "Arithmetic Properties Satisfied by a Recent Integer Partition Function of Dombos",
   arXiv:2606.17440, https://arxiv.org/abs/2606.17440. Original paper copyright (c) 2026
   Robson da Silva and James A. Sellers, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2606_17440.DombosPartition

import PaperLib.NumberTheory.QSeries.ThetaCubicDissection
import Mathlib.Algebra.Field.ZMod

/-!
# Modulo-3 Congruences for Dombos Partitions

Modulo-$3$ generating-function chain, isolated congruence $dp(27n + 16) \equiv 0 \pmod{3}$,
internal congruence $dp(27n + 7) \equiv dp(3n + 1) \pmod{3}$, and the infinite family
$dp(3^{2\alpha + 1} n + (7 \cdot 9^\alpha + 1)/4) \equiv 0 \pmod{3}$ for all $\alpha \ge 1$ and
$n \ge 0$, from Robson da Silva and James A. Sellers (`arXiv:2606.17440`, Section 1 and Section 5).

## Main declarations

* `Papers.arxiv_2606_17440.dissect_three_one_dombosPartitionSeries_zmod_three`: modulo-$3$ form of
  the $3n+1$ generating series.
* `Papers.arxiv_2606_17440.X_sq_mul_expand_three_dissect_nine_seven_zmod_three`,
  `Papers.arxiv_2606_17440.dissect_nine_seven_dombosPartitionSeries_zmod_three`: modulo-$3$
  generating function for $dp(9n + 7)$.
* `Papers.arxiv_2606_17440.coeff_zero_X_mul_dissect_nine_seven_ne_dissect_nine_seven_zmod_three`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_seven_zmod_three`: witnesses for the exposition
  typo on line 394 of Section 5.
* `Papers.arxiv_2606_17440.dissect_nine_seven_dombosPartitionSeries_zmod_three_dissect`:
  $3$-dissection of the modulo-$3$ generating function for $dp(9n + 7)$.
* `Papers.arxiv_2606_17440.dissect_twenty_seven_sixteen_dombosPartitionSeries_zmod_three`,
  `Papers.arxiv_2606_17440.three_dvd_dombosPartitionCount_twenty_seven_mul_add_sixteen`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_twenty_seven_mul_add_sixteen_modEq_zero`:
  congruence $dp(27n + 16) \equiv 0 \pmod{3}$.
* `Papers.arxiv_2606_17440.dissect_twenty_seven_seven_eq_dissect_three_one_zmod_three`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_twenty_seven_mul_add_seven_modEq`: internal
  congruence $dp(27n + 7) \equiv dp(3n + 1) \pmod{3}$.
* `Papers.arxiv_2606_17440.four_dvd_seven_mul_nine_pow_add_one`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_three_pow_odd_family`,
  `Papers.arxiv_2606_17440.three_dvd_dombosPartitionCount_three_pow_odd_family`: infinite
  modulo-$3$ congruence family for $\alpha \ge 1$ and $n \ge 0$.
* `Papers.arxiv_2606_17440.not_three_dvd_dombosPartitionCount_at_alpha_zero`,
  `Papers.arxiv_2606_17440.not_three_dvd_dombosPartitionCount_seven`,
  `Papers.arxiv_2606_17440.three_dvd_dombosPartitionCount_sixteen`,
  `Papers.arxiv_2606_17440.three_dvd_dombosPartitionCount_one_hundred_forty_two`: sharpness and
  non-vacuity witnesses.

## Source correspondence

Source file:
`DombosPartitionCongruences_daSilvaSellers_BSMM_15June2026.tex`:

* **Section 5, modulo-$3$ form of `\eqref{eq3n+1}`** (lines 387–389):
  `Papers.arxiv_2606_17440.dissect_three_one_dombosPartitionSeries_zmod_three`.
* **Section 5, extraction of $9n + 7$ modulo $3$** (lines 390–397):
  `Papers.arxiv_2606_17440.X_sq_mul_expand_three_dissect_nine_seven_zmod_three`,
  `Papers.arxiv_2606_17440.dissect_nine_seven_dombosPartitionSeries_zmod_three`.
* **Section 5, `\eqref{eq29.5.1}`** (lines 398–402):
  `Papers.arxiv_2606_17440.dissect_nine_seven_dombosPartitionSeries_zmod_three_dissect`.
* **Theorem `\ref{Th3}` / `\eqref{c2}`** (lines 115–121, 403):
  `Papers.arxiv_2606_17440.dissect_twenty_seven_sixteen_dombosPartitionSeries_zmod_three`,
  `Papers.arxiv_2606_17440.three_dvd_dombosPartitionCount_twenty_seven_mul_add_sixteen`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_twenty_seven_mul_add_sixteen_modEq_zero`.
* **Theorem `\ref{internal_cong}`** (lines 124–130, 405–418):
  `Papers.arxiv_2606_17440.dissect_twenty_seven_seven_eq_dissect_three_one_zmod_three`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_twenty_seven_mul_add_seven_modEq`.
* **Theorem `\ref{Th4}` and Abstract** (lines 56–61, 132–138, 420–444):
  `Papers.arxiv_2606_17440.four_dvd_seven_mul_nine_pow_add_one`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_three_pow_odd_family`,
  `Papers.arxiv_2606_17440.three_dvd_dombosPartitionCount_three_pow_odd_family`,
  `Papers.arxiv_2606_17440.not_three_dvd_dombosPartitionCount_at_alpha_zero`,
  `Papers.arxiv_2606_17440.three_dvd_dombosPartitionCount_one_hundred_forty_two`.

## Formalization Notes

* **Section 5, line 394** (division by $q$ vs. $q^2$): when passing from
  $\sum_{n=0}^{\infty} dp(9n+7)q^{3n+2} \equiv 4q^2 f_6^5 f_{18}^3 / (f_3^6 f_{12}) \pmod{3}$
  (line 392) to $\sum_{n=0}^{\infty} dp(9n+7)q^n \equiv f_2^5 f_6^3 / (f_1^6 f_4) \pmod{3}$
  (line 396), the prose states *"Dividing by $q$ and replacing $q^3$ by $q$ yields"*. Dividing by
  $q^2$ (rather than $q$) is what cancels the prefactor $q^2$ and yields constant term
  $dp(7) = 4 \equiv 1 \pmod{3}$; dividing by $q$ leaves an unmatched factor of $q$ with constant
  term $0$. This is witnessed formally by
  `Papers.arxiv_2606_17440.coeff_zero_X_mul_dissect_nine_seven_ne_dissect_nine_seven_zmod_three`
  and `Papers.arxiv_2606_17440.dombosPartitionCount_seven_zmod_three`.
-/

@[expose] public section

namespace Papers.arxiv_2606_17440

open Nat.Partition PowerSeries
open scoped PowerSeries

/-! ### 1. Helpers for Dissections and Frobenius Expansion in `ZMod 3` -/

private lemma dissect_mul_add {R : Type*} [Semiring R] (a r b s : ℕ) (f : R⟦X⟧) :
    dissect a r (dissect b s f) = dissect (b * a) (b * r + s) f := by
  ext n
  simp only [coeff_dissect]
  exact congrArg (fun k ↦ coeff k f) (by ring)

private lemma expand_three_eq_cube_zmod_three (f : (ZMod 3)⟦X⟧) :
    expand 3 (NeZero.ne 3) f = f ^ 3 := by
  have hp : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  simpa only [hcard] using FiniteField.PowerSeries.expand_card (K := ZMod 3) f

private lemma expand_three_mul_pentagonal_zmod_three (k : ℕ) (hk : k ≠ 0) (hk3 : 3 * k ≠ 0) :
    expand (3 * k) hk3 (pentagonalSeries (ZMod 3)) =
      expand k hk (pentagonalSeries (ZMod 3)) ^ 3 := by
  rw [show expand (3 * k) hk3 (pentagonalSeries (ZMod 3)) =
      expand 3 (NeZero.ne 3) (expand k hk (pentagonalSeries (ZMod 3))) from
        expand_mul 3 (NeZero.ne 3) k hk _,
    expand_three_eq_cube_zmod_three]

private lemma invOfUnit_expand_three_mul_pentagonal_zmod_three
    (k : ℕ) (hk : k ≠ 0) (hk3 : 3 * k ≠ 0) :
    invOfUnit (expand (3 * k) hk3 (pentagonalSeries (ZMod 3))) 1 =
      invOfUnit (expand k hk (pentagonalSeries (ZMod 3))) 1 ^ 3 := by
  rw [expand_three_mul_pentagonal_zmod_three k hk hk3,
    ← invOfUnit_pow (constantCoeff_expand_pentagonalSeries k hk) 3]

private lemma dissect_three_one_dombosPartitionSeries (R : Type*) [CommRing R] :
    dissect 3 1 (dombosPartitionSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        invOfUnit (pentagonalSeries R) 1 ^ 2 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 3 := by
  have hc1 : constantCoeff (pentagonalSeries R) = 1 := constantCoeff_pentagonalSeries R
  have hc2 : constantCoeff (expand 2 (NeZero.ne 2) (pentagonalSeries R)) = 1 :=
    constantCoeff_expand_pentagonalSeries 2 (NeZero.ne 2)
  have he6 : expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    expand_mul 3 (NeZero.ne 3) 2 (NeZero.ne 2) _
  have hi6 : invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 =
      expand 3 (NeZero.ne 3) (invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1) := by
    rw [he6, expand_invOfUnit (NeZero.ne 3) hc2]
  have he3 : expand 3 (NeZero.ne 3) (pentagonalSeries R *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) *
        invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries R)) 1 := by
    rw [map_mul, ← hi6]
  have hprod : dombosPartitionSeries R =
      expand 3 (NeZero.ne 3) (pentagonalSeries R *
          invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1) *
        (expand 2 (NeZero.ne 2) (pentagonalSeries R) * invOfUnit (pentagonalSeries R) 1 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) := by
    rw [dombosPartitionSeries_eq_gf2 R, he3]
    ring
  rw [hprod, dissect_expand_mul (NeZero.ne 3) (by decide : 1 < 3),
    dissect_three_one_expand_two_mul_inv_pentagonalSeries_expand_four R]
  have u1 : pentagonalSeries R * invOfUnit (pentagonalSeries R) 1 = 1 := mul_invOfUnit _ 1 hc1
  have u2 : invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 *
      expand 2 (NeZero.ne 2) (pentagonalSeries R) = 1 := invOfUnit_mul _ 1 hc2
  calc (pentagonalSeries R * invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1) *
        (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          invOfUnit (pentagonalSeries R) 1 ^ 3 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 3)
      = (pentagonalSeries R * invOfUnit (pentagonalSeries R) 1) *
          (invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 *
            expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
            invOfUnit (pentagonalSeries R) 1 ^ 2 *
            invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 3) := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          invOfUnit (pentagonalSeries R) 1 ^ 2 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 3 := by
        rw [u1, u2]; ring

/-! ### 2. Modulo-3 Generating-Function Chain -/

/-- Modulo-$3$ generating-function identity for $dp(3n + 1)$:
$\sum_{n=0}^{\infty} dp(3n+1) X^n = f_2 f_6^3 f_1^{-2} f_{12}^{-1}$ in `(ZMod 3)⟦X⟧`. -/
theorem dissect_three_one_dombosPartitionSeries_zmod_three :
    dissect 3 1 (dombosPartitionSeries (ZMod 3)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3 *
        invOfUnit (pentagonalSeries (ZMod 3)) 1 ^ 2 *
        invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3))) 1 := by
  rw [dissect_three_one_dombosPartitionSeries (ZMod 3),
    invOfUnit_expand_three_mul_pentagonal_zmod_three 4 (NeZero.ne 4) (NeZero.ne 12)]

private lemma dissect_three_two_dissect_three_one_zmod_three :
    dissect 9 7 (dombosPartitionSeries (ZMod 3)) =
      4 • (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 5 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3 *
        invOfUnit (pentagonalSeries (ZMod 3)) 1 ^ 6 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) 1) := by
  have hc4 : constantCoeff (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) = 1 :=
    constantCoeff_expand_pentagonalSeries 4 (NeZero.ne 4)
  have he6 : expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3))) :=
    expand_mul 3 (NeZero.ne 3) 2 (NeZero.ne 2) _
  have he12 : expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3)) =
      expand 3 (NeZero.ne 3) (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) :=
    expand_mul 3 (NeZero.ne 3) 4 (NeZero.ne 4) _
  have hi12 : invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3))) 1 =
      expand 3 (NeZero.ne 3)
        (invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) 1) := by
    rw [he12, expand_invOfUnit (NeZero.ne 3) hc4]
  have hrew : dissect 3 1 (dombosPartitionSeries (ZMod 3)) =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 3 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) 1) *
        (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
          invOfUnit (pentagonalSeries (ZMod 3)) 1 ^ 2) := by
    rw [dissect_three_one_dombosPartitionSeries_zmod_three, map_mul, map_pow, ← he6, ← hi12]
    ring
  have hcomp : dissect 9 7 (dombosPartitionSeries (ZMod 3)) =
      dissect 3 2 (dissect 3 1 (dombosPartitionSeries (ZMod 3))) :=
    (dissect_mul_add 3 2 3 1 _).symm
  rw [hcomp, hrew, dissect_expand_mul (NeZero.ne 3) (by decide : 2 < 3),
    dissect_three_two_expand_two_mul_inv_pentagonalSeries_sq (R := ZMod 3), mul_smul_comm]
  exact congrArg ((4 : ℕ) • ·) (by ring)

/-- Pre-substitution modulo-$3$ identity for $\sum_{n=0}^{\infty} dp(9n + 7) X^{3n + 2}$:
$X^2 (\mathrm{dissect}_{9, 7}\, G(X)) = 4 \cdot X^2 f_6^5 f_{18}^3 f_3^{-6} f_{12}^{-1}$ in
`(ZMod 3)⟦X⟧`. -/
theorem X_sq_mul_expand_three_dissect_nine_seven_zmod_three :
    X ^ 2 * expand 3 (NeZero.ne 3) (dissect 9 7 (dombosPartitionSeries (ZMod 3))) =
      4 • (X ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 5 *
        expand 18 (NeZero.ne 18) (pentagonalSeries (ZMod 3)) ^ 3 *
        invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3))) 1 ^ 6 *
        invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3))) 1) := by
  have hc1 := constantCoeff_pentagonalSeries (ZMod 3)
  have hc4 := constantCoeff_expand_pentagonalSeries (R := ZMod 3) 4 (NeZero.ne 4)
  rw [dissect_three_two_dissect_three_one_zmod_three, map_nsmul, map_mul, map_mul, map_mul,
    map_pow, map_pow, map_pow, expand_invOfUnit (NeZero.ne 3) hc1,
    expand_invOfUnit (NeZero.ne 3) hc4]
  have e6 : expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3))) =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) :=
    (expand_mul 3 (NeZero.ne 3) 2 (NeZero.ne 2) _).symm
  have e12 : expand 3 (NeZero.ne 3) (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) =
      expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3)) :=
    (expand_mul 3 (NeZero.ne 3) 4 (NeZero.ne 4) _).symm
  have e18 : expand 3 (NeZero.ne 3) (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3))) =
      expand 18 (NeZero.ne 18) (pentagonalSeries (ZMod 3)) :=
    (expand_mul 3 (NeZero.ne 3) 6 (NeZero.ne 6) _).symm
  rw [e6, e12, e18, mul_smul_comm]
  exact congrArg ((4 : ℕ) • ·) (by ring)

/-- Modulo-$3$ generating-function identity for $dp(9n + 7)$:
$\sum_{n=0}^{\infty} dp(9n+7) X^n = f_6^4 f_2^2 f_3^{-2} f_4^{-1}$ in `(ZMod 3)⟦X⟧`. -/
theorem dissect_nine_seven_dombosPartitionSeries_zmod_three :
    dissect 9 7 (dombosPartitionSeries (ZMod 3)) =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 4 *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 2 *
        invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3))) 1 ^ 2 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) 1 := by
  rw [dissect_three_two_dissect_three_one_zmod_three]
  have hfour : ∀ g : (ZMod 3)⟦X⟧, (4 : ℕ) • g = g := fun g ↦ by
    rw [nsmul_eq_mul, ← map_natCast C 4, show ((4 : ℕ) : ZMod 3) = 1 by decide, map_one, one_mul]
  rw [hfour]
  have hf2 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 3 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) :=
    (expand_three_mul_pentagonal_zmod_three 2 (NeZero.ne 2) (NeZero.ne 6)).symm
  have hf1 : invOfUnit (pentagonalSeries (ZMod 3)) 1 ^ 3 =
      invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3))) 1 := by
    rw [invOfUnit_pow (constantCoeff_pentagonalSeries (ZMod 3)) 3,
      ← expand_three_eq_cube_zmod_three]
  calc expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 5 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3 *
        invOfUnit (pentagonalSeries (ZMod 3)) 1 ^ 6 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) 1
      = (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 3) *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3 *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 2 *
          (invOfUnit (pentagonalSeries (ZMod 3)) 1 ^ 3) ^ 2 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) 1 := by ring
    _ = expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3 *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 2 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3))) 1 ^ 2 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) 1 := by rw [hf2, hf1]
    _ = expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 4 *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 2 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3))) 1 ^ 2 *
          invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) 1 := by ring

/-- Exact value of $dp(7)$ modulo $3$: $(dp(7) : \mathrm{ZMod}\ 3) = 1 \ne 0$. -/
theorem dombosPartitionCount_seven_zmod_three :
    (dombosPartitionCount 7 : ZMod 3) = 1 ∧ (dombosPartitionCount 7 : ZMod 3) ≠ 0 := by
  rw [dombosPartitionCount_seven]
  decide

/-- Errata witness for dividing by $q$ instead of $q^2$: multiplying the modulo-$3$ generating
series of $dp(9n + 7)$ by $X$ changes its constant term from $1$ to $0$, hence yields a strictly
distinct series in `(ZMod 3)⟦X⟧`. -/
theorem coeff_zero_X_mul_dissect_nine_seven_ne_dissect_nine_seven_zmod_three :
    X * dissect 9 7 (dombosPartitionSeries (ZMod 3)) ≠
      dissect 9 7 (dombosPartitionSeries (ZMod 3)) := by
  intro heq
  have hc := congrArg PowerSeries.constantCoeff heq
  rw [map_mul, PowerSeries.constantCoeff_X, zero_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_dissect,
    mul_zero, zero_add, coeff_dombosPartitionSeries] at hc
  exact dombosPartitionCount_seven_zmod_three.2 hc.symm

/-- Dissected form of the modulo-$3$ generating function for $dp(9n + 7)$ in `(ZMod 3)⟦X⟧`:
$\sum_{n=0}^{\infty} dp(9n+7) X^n = f_6^4 f_3^{-2} (f_{18}^2 f_{36}^{-1} -
2 X^2 f_6 f_{36}^2 f_{12}^{-1} f_{18}^{-1})$. -/
theorem dissect_nine_seven_dombosPartitionSeries_zmod_three_dissect :
    dissect 9 7 (dombosPartitionSeries (ZMod 3)) =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 4 *
        invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3))) 1 ^ 2 *
        (expand 18 (NeZero.ne 18) (pentagonalSeries (ZMod 3)) ^ 2 *
            invOfUnit (expand 36 (NeZero.ne 36) (pentagonalSeries (ZMod 3))) 1 -
          2 • (X ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) *
            expand 36 (NeZero.ne 36) (pentagonalSeries (ZMod 3)) ^ 2 *
            invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3))) 1 *
            invOfUnit (expand 18 (NeZero.ne 18) (pentagonalSeries (ZMod 3))) 1)) := by
  have hphi := congrArg (expand 2 (NeZero.ne 2))
    ((ramanujanPhi_rescale_neg_one_eq_mul_invOfUnit (ZMod 3)).symm.trans
      (rescale_neg_one_ramanujanPhi_eq_invOfUnit (ZMod 3)))
  have hc2 := constantCoeff_expand_pentagonalSeries (R := ZMod 3) 2 (NeZero.ne 2)
  have hc6 := constantCoeff_expand_pentagonalSeries (R := ZMod 3) 6 (NeZero.ne 6)
  have hc9 := constantCoeff_expand_pentagonalSeries (R := ZMod 3) 9 (NeZero.ne 9)
  have hc18 := constantCoeff_expand_pentagonalSeries (R := ZMod 3) 18 (NeZero.ne 18)
  simp only [map_sub, map_nsmul, map_mul, map_pow, expand_X,
    expand_invOfUnit (NeZero.ne 2) hc2, expand_invOfUnit (NeZero.ne 2) hc6,
    expand_invOfUnit (NeZero.ne 2) hc9, expand_invOfUnit (NeZero.ne 2) hc18,
    ← expand_mul] at hphi
  rw [dissect_nine_seven_dombosPartitionSeries_zmod_three]
  calc expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 4 *
        expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 2 *
        invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3))) 1 ^ 2 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) 1
      = expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 4 *
          invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3))) 1 ^ 2 *
          (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 2 *
            invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) 1) := by ring
    _ = _ := by rw [hphi]

/-! ### 3. The Isolated Congruence `dp(27n + 16) ≡ 0 (mod 3)` and Internal Congruence -/

private lemma dissect_nine_seven_three_form_zmod_three :
    dissect 9 7 (dombosPartitionSeries (ZMod 3)) =
      expand 3 (NeZero.ne 3)
          (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 2 *
            invOfUnit (pentagonalSeries (ZMod 3)) 1 ^ 2 *
            invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3))) 1) +
        X * expand 3 (NeZero.ne 3) 0 +
        X ^ 2 * expand 3 (NeZero.ne 3)
          (-(2 • (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 5 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3)) ^ 2 *
            invOfUnit (pentagonalSeries (ZMod 3)) 1 ^ 2 *
            invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3))) 1 *
            invOfUnit (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3))) 1))) := by
  have hc1 := constantCoeff_pentagonalSeries (ZMod 3)
  have hc4 := constantCoeff_expand_pentagonalSeries (R := ZMod 3) 4 (NeZero.ne 4)
  have hc6 := constantCoeff_expand_pentagonalSeries (R := ZMod 3) 6 (NeZero.ne 6)
  have hc12 := constantCoeff_expand_pentagonalSeries (R := ZMod 3) 12 (NeZero.ne 12)
  rw [dissect_nine_seven_dombosPartitionSeries_zmod_three_dissect, map_zero, mul_zero, add_zero]
  simp only [map_neg, map_nsmul, map_mul, map_pow,
    expand_invOfUnit (NeZero.ne 3) hc1, expand_invOfUnit (NeZero.ne 3) hc4,
    expand_invOfUnit (NeZero.ne 3) hc6, expand_invOfUnit (NeZero.ne 3) hc12,
    ← expand_mul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- Vanishing of the residue-$16$ modulo-$27$ dissection of $G(X)$ in `(ZMod 3)⟦X⟧`:
$\mathrm{dissect}_{27, 16}\, G(X) = 0$. -/
theorem dissect_twenty_seven_sixteen_dombosPartitionSeries_zmod_three :
    dissect 27 16 (dombosPartitionSeries (ZMod 3)) = 0 := by
  rw [show dissect 27 16 (dombosPartitionSeries (ZMod 3)) =
      dissect 3 1 (dissect 9 7 (dombosPartitionSeries (ZMod 3))) from
        (dissect_mul_add 3 1 9 7 _).symm]
  exact dissect_three_one_of_eq dissect_nine_seven_three_form_zmod_three

/-- Divisibility $3 \mid dp(27n + 16)$ for all $n \ge 0$. -/
theorem three_dvd_dombosPartitionCount_twenty_seven_mul_add_sixteen (n : ℕ) :
    3 ∣ dombosPartitionCount (27 * n + 16) := by
  have hc := congrArg (PowerSeries.coeff n)
    dissect_twenty_seven_sixteen_dombosPartitionSeries_zmod_three
  rw [PowerSeries.coeff_dissect, coeff_dombosPartitionSeries, map_zero] at hc
  exact (ZMod.natCast_eq_zero_iff (dombosPartitionCount (27 * n + 16)) 3).mp hc

/-- Congruence $dp(27n + 16) \equiv 0 \pmod{3}$ for all $n \ge 0$. -/
theorem dombosPartitionCount_twenty_seven_mul_add_sixteen_modEq_zero (n : ℕ) :
    dombosPartitionCount (27 * n + 16) ≡ 0 [MOD 3] :=
  Nat.modEq_zero_iff_dvd.mpr (three_dvd_dombosPartitionCount_twenty_seven_mul_add_sixteen n)

/-- Modulo-$3$ generating-series identity for the internal congruence:
$\mathrm{dissect}_{27, 7}\, G(X) = \mathrm{dissect}_{3, 1}\, G(X)$ in `(ZMod 3)⟦X⟧`. -/
theorem dissect_twenty_seven_seven_eq_dissect_three_one_zmod_three :
    dissect 27 7 (dombosPartitionSeries (ZMod 3)) =
      dissect 3 1 (dombosPartitionSeries (ZMod 3)) := by
  rw [show dissect 27 7 (dombosPartitionSeries (ZMod 3)) =
      dissect 3 0 (dissect 9 7 (dombosPartitionSeries (ZMod 3))) from
        (dissect_mul_add 3 0 9 7 _).symm,
    dissect_three_zero_of_eq dissect_nine_seven_three_form_zmod_three,
    dissect_three_one_dombosPartitionSeries_zmod_three]
  have hf2 : expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 3 =
      expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) :=
    (expand_three_mul_pentagonal_zmod_three 2 (NeZero.ne 2) (NeZero.ne 6)).symm
  calc expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 4 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 2 *
        invOfUnit (pentagonalSeries (ZMod 3)) 1 ^ 2 *
        invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3))) 1
      = expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
          (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 3) *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 2 *
          invOfUnit (pentagonalSeries (ZMod 3)) 1 ^ 2 *
          invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3))) 1 := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 2 *
          invOfUnit (pentagonalSeries (ZMod 3)) 1 ^ 2 *
          invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3))) 1 := by rw [hf2]
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3 *
          invOfUnit (pentagonalSeries (ZMod 3)) 1 ^ 2 *
          invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3))) 1 := by ring

/-- Internal congruence $dp(27n + 7) \equiv dp(3n + 1) \pmod{3}$ for all $n \ge 0$. -/
theorem dombosPartitionCount_twenty_seven_mul_add_seven_modEq (n : ℕ) :
    dombosPartitionCount (27 * n + 7) ≡ dombosPartitionCount (3 * n + 1) [MOD 3] := by
  have hc := congrArg (PowerSeries.coeff n)
    dissect_twenty_seven_seven_eq_dissect_three_one_zmod_three
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_dissect,
    coeff_dombosPartitionSeries, coeff_dombosPartitionSeries] at hc
  exact (ZMod.natCast_eq_natCast_iff _ _ 3).mp hc

/-! ### 4. Infinite Modulo-3 Congruence Family and Sharpness Witnesses -/

/-- Exact divisibility $4 \mid 7 \cdot 9^\alpha + 1$ for all $\alpha \in \mathbb{N}$, guarding the
totalized natural-number quotient $(7 \cdot 9^\alpha + 1)/4$. -/
theorem four_dvd_seven_mul_nine_pow_add_one (α : ℕ) : 4 ∣ 7 * 9 ^ α + 1 := by
  induction α with
  | zero => decide
  | succ α ih =>
    have hstep : 7 * 9 ^ (α + 1) + 1 = (7 * 9 ^ α + 1) + 4 * (14 * 9 ^ α) := by ring
    rw [hstep]
    exact dvd_add ih (dvd_mul_right 4 _)

private lemma four_dvd_twenty_one_mul_nine_pow_sub_one (k : ℕ) : 4 ∣ 21 * 9 ^ k - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 1 ≤ 21 * 9 ^ k := Nat.mul_pos (by decide) (pow_pos (by decide) _)
    have hstep : 21 * 9 ^ (k + 1) - 1 = 9 * (21 * 9 ^ k - 1) + 4 * 2 := by omega
    rw [hstep]
    exact dvd_add (dvd_mul_of_dvd_right ih 9) (dvd_mul_right 4 2)

/-- Infinite family of modulo-$3$ congruences:
$dp(3^{2\alpha + 1} n + (7 \cdot 9^\alpha + 1)/4) \equiv 0 \pmod{3}$ for all $\alpha \ge 1$ and
all $n \ge 0$. -/
theorem dombosPartitionCount_three_pow_odd_family {α : ℕ} (hα : 1 ≤ α) (n : ℕ) :
    dombosPartitionCount (3 ^ (2 * α + 1) * n + (7 * 9 ^ α + 1) / 4) ≡ 0 [MOD 3] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hα
  clear hα
  induction k generalizing n with
  | zero =>
    simpa only [zero_add, mul_one, pow_one, show 2 * 1 + 1 = 3 by decide,
      show (3 ^ 3 : ℕ) = 27 by decide, show (7 * 9 + 1) / 4 = 16 by decide] using
      dombosPartitionCount_twenty_seven_mul_add_sixteen_modEq_zero n
  | succ k ih =>
    set d : ℕ := (21 * 9 ^ k - 1) / 4
    have hpos : 1 ≤ 21 * 9 ^ k := Nat.mul_pos (by decide) (pow_pos (by decide) _)
    have hd_mul : 4 * d + 1 = 21 * 9 ^ k := by
      have hdvd := Nat.mul_div_cancel' (four_dvd_twenty_one_mul_nine_pow_sub_one k)
      change 4 * d = 21 * 9 ^ k - 1 at hdvd
      omega
    have hc1 : (7 * 9 ^ (k + 1) + 1) / 4 = 3 * d + 1 := by
      refine Nat.div_eq_of_eq_mul_left (by decide) ?_
      calc 7 * 9 ^ (k + 1) + 1 = 3 * (21 * 9 ^ k) + 1 := by ring
        _ = 3 * (4 * d + 1) + 1 := by rw [hd_mul]
        _ = (3 * d + 1) * 4 := by ring
    have hc2 : (7 * 9 ^ (k + 2) + 1) / 4 = 27 * d + 7 := by
      refine Nat.div_eq_of_eq_mul_left (by decide) ?_
      calc 7 * 9 ^ (k + 2) + 1 = 27 * (21 * 9 ^ k) + 1 := by ring
        _ = 27 * (4 * d + 1) + 1 := by rw [hd_mul]
        _ = (27 * d + 7) * 4 := by ring
    set m : ℕ := 3 ^ (2 * (k + 1)) * n + d
    have hid1 : 3 * m + 1 = 3 ^ (2 * (k + 1) + 1) * n + (7 * 9 ^ (k + 1) + 1) / 4 := by
      rw [hc1]; dsimp only [m]; ring
    have hid2 : 27 * m + 7 = 3 ^ (2 * (k + 2) + 1) * n + (7 * 9 ^ (k + 2) + 1) / 4 := by
      rw [hc2]; dsimp only [m]; ring
    have hstep : dombosPartitionCount (27 * m + 7) ≡ dombosPartitionCount (3 * m + 1) [MOD 3] :=
      dombosPartitionCount_twenty_seven_mul_add_seven_modEq m
    rw [hid2] at hstep
    rw [hid1] at hstep
    exact hstep.trans (ih n)

/-- Divisibility form of the infinite modulo-$3$ congruence family:
$3 \mid dp(3^{2\alpha + 1} n + (7 \cdot 9^\alpha + 1)/4)$ for all $\alpha \ge 1$ and $n \ge 0$. -/
theorem three_dvd_dombosPartitionCount_three_pow_odd_family {α : ℕ} (hα : 1 ≤ α) (n : ℕ) :
    3 ∣ dombosPartitionCount (3 ^ (2 * α + 1) * n + (7 * 9 ^ α + 1) / 4) :=
  Nat.modEq_zero_iff_dvd.mp (dombosPartitionCount_three_pow_odd_family hα n)

/-- Sharpness witness for $\alpha \ge 1$: at $\alpha = 0$ and $n = 0$, the expression evaluates to
$2$ and $3 \nmid dp(2) = 1$. -/
theorem not_three_dvd_dombosPartitionCount_at_alpha_zero :
    ¬ 3 ∣ dombosPartitionCount (3 ^ (2 * 0 + 1) * 0 + (7 * 9 ^ 0 + 1) / 4) := by
  norm_num [dombosPartitionCount_two]

/-- Non-vanishing witness for the internal congruence: $3 \nmid dp(7) = 4$, so $dp(27n + 7)$ is
not identically divisible by $3$. -/
theorem not_three_dvd_dombosPartitionCount_seven : ¬ 3 ∣ dombosPartitionCount 7 := by
  rw [dombosPartitionCount_seven]
  decide

/-- Concrete base-case check ($\alpha = 1$, $n = 0$): $3 \mid dp(16) = 30$. -/
theorem three_dvd_dombosPartitionCount_sixteen : 3 ∣ dombosPartitionCount 16 := by
  rw [dombosPartitionCount_sixteen]
  decide

/-- Concrete second-case witness ($\alpha = 2$, $n = 0$): $3 \mid dp(142)$. -/
theorem three_dvd_dombosPartitionCount_one_hundred_forty_two :
    3 ∣ dombosPartitionCount 142 := by
  have h := three_dvd_dombosPartitionCount_three_pow_odd_family (by decide : 1 ≤ 2) 0
  norm_num at h
  exact h

end Papers.arxiv_2606_17440
