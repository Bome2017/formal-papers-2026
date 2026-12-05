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

public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2606_17440.DombosPartition

import PaperLib.NumberTheory.QSeries.ThetaCubicDissection
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Modulo-4 Prime-Family Congruences for Dombos Partitions

Generating-function dissections, modulo-$4$ congruence criterion via the binary quadratic form
$6 x^2 + y^2$, Legendre-symbol $p$-adic valuation parity, and the infinite prime-indexed congruence
family modulo $4$ from Robson da Silva and James A. Sellers (`arXiv:2606.17440`, Theorem `\ref{Th2}`
and Section 4).

## Main declarations

* `Nat.Partition.dissect_three_one_dombosPartitionSeries`,
  `Nat.Partition.dissect_three_one_dombosPartitionSeries_mul`,
  `Nat.Partition.dissect_six_four_dombosPartitionSeries`,
  `Nat.Partition.dissect_six_four_dombosPartitionSeries_mul`: exact characteristic-free dissections
  of $\sum_{n \ge 0} dp(3n+1) X^n$ and $\sum_{n \ge 0} dp(6n+4) X^n$ over any `[CommRing R]`.
* `Nat.Partition.dissect_six_four_dombosPartitionSeries_zmod_four`,
  `Nat.Partition.dissect_six_four_dombosPartitionSeries_zmod_four_eq_mul_jacobiCubeSeries`,
  `Nat.Partition.dissect_six_four_dombosPartitionSeries_zmod_four_eq_mul_ramanujanPsi`:
  modulo-$4$ generating-function congruence $2 f_2^3 f_3^3$ and its expansion in terms of
  `PowerSeries.jacobiCubeSeries` and `PowerSeries.ramanujanPsi`.
* `Nat.Partition.coeff_zero_dissect_six_four_dombosPartitionSeries_zmod_four_ne_zero`,
  `Nat.Partition.dombosPartitionCount_four_mod_four`,
  `Nat.Partition.errata_lower_limit_one_exponent_pos`,
  `Nat.Partition.coeff_zero_errata_partial_sum_zmod_four`: counterexample witness documenting the
  lower summation index typo in Section 4 (lines 371--376).
* `Nat.Partition.exists_six_sq_add_sq_of_not_modEq_zero_four`,
  `Nat.Partition.dombosPartitionCount_six_mul_add_four_modEq_zero_of_not_six_sq_add_sq`,
  `Nat.Partition.dombosPartitionCount_six_mul_add_four_modEq_zero_of_not_six_sq_add_sq_nat`:
  vanishing criterion for $dp(6n+4) \pmod 4$ when $24n+15$ is not represented by $6x^2+y^2$.
* `Nat.Partition.legendreSym_neg_six_of_mod_twenty_four`,
  `Nat.Partition.even_multiplicity_six_sq_add_sq`,
  `Nat.Partition.four_dvd_fifteen_mul_pow_even_add_one`,
  `Nat.Partition.eight_dvd_five_mul_pow_even_sub_one`,
  `Nat.Partition.mod_four_family_index_eq`: quadratic-reciprocity evaluation of $(-6 / p)$,
  evenness of $\nu_p(6x^2 + y^2)$, and divisibility/index identities.
* `Nat.Partition.dombosPartitionCount_mod_four_prime_family`,
  `Nat.Partition.four_dvd_dombosPartitionCount_prime_family`,
  `Nat.Partition.dombosPartitionCount_mod_four_prime_family_witnesses`: the prime-family congruence
  modulo $4$ for $p \equiv 17, 23 \pmod{24}$ and concrete witnesses at $p = 17$ and $p = 23$.

## Source correspondence

Source file:
`DombosPartitionCongruences_daSilvaSellers_BSMM_15June2026.tex`
(Theorem `\ref{Th2}`, lines 108--113, and Section 4, lines 353--384):

* **Section 4, Equation `\eqref{eq3n+1}`** (lines 355--360):
  `Nat.Partition.dissect_three_one_dombosPartitionSeries`,
  `Nat.Partition.dissect_three_one_dombosPartitionSeries_mul`.
* **Section 4, line 364**: `Nat.Partition.dissect_six_four_dombosPartitionSeries`,
  `Nat.Partition.dissect_six_four_dombosPartitionSeries_mul`.
* **Section 4, Equation `\eqref{eq28.5.1}`** (lines 365--366):
  `Nat.Partition.dissect_six_four_dombosPartitionSeries_zmod_four`.
* **Section 4, repaired `k, l ≥ 0` theta expansion and $6x^2 + y^2$ criterion** (lines 368--378):
  `Nat.Partition.dissect_six_four_dombosPartitionSeries_zmod_four_eq_mul_jacobiCubeSeries`,
  `Nat.Partition.dissect_six_four_dombosPartitionSeries_zmod_four_eq_mul_ramanujanPsi`,
  `Nat.Partition.dombosPartitionCount_six_mul_add_four_modEq_zero_of_not_six_sq_add_sq`,
  `Nat.Partition.dombosPartitionCount_six_mul_add_four_modEq_zero_of_not_six_sq_add_sq_nat`.
* **Section 4, Legendre symbol, $p$-adic valuation parity, and index arithmetic** (lines 380--383):
  `Nat.Partition.legendreSym_neg_six_of_mod_twenty_four`,
  `Nat.Partition.even_multiplicity_six_sq_add_sq`,
  `Nat.Partition.four_dvd_fifteen_mul_pow_even_add_one`,
  `Nat.Partition.eight_dvd_five_mul_pow_even_sub_one`,
  `Nat.Partition.mod_four_family_index_eq`.
* **Section 1, Theorem `\ref{Th2}`** (lines 108--113, proved lines 380--384):
  `Nat.Partition.dombosPartitionCount_mod_four_prime_family`,
  `Nat.Partition.four_dvd_dombosPartitionCount_prime_family`,
  `Nat.Partition.dombosPartitionCount_mod_four_prime_family_witnesses`.

## Formalization Notes

* **Section 4, lines 371--376 (`arXiv:2606.17440`, 15 June 2026)**: The double sums following
  `\eqref{Jacobi}` are typeset with lower summation index $k, l = 1$ instead of $k, l = 0$.
  With $k, l \ge 1$, every exponent $k(k + 1) + 3 l(l + 1)/2$ is at least $5$, giving constant
  coefficient $0 \pmod 4$, whereas $dp(4) = 2 \not\equiv 0 \pmod 4$
  (`Papers.arxiv_2606_17440.coeff_zero_dissect_six_four_dombosPartitionSeries_zmod_four_ne_zero`,
  `Papers.arxiv_2606_17440.errata_lower_limit_one_exponent_pos`,
  `Papers.arxiv_2606_17440.coeff_zero_errata_partial_sum_zmod_four`). Starting both indices at
  $k, l \ge 0$
  (`Papers.arxiv_2606_17440.dissect_six_four_dombosPartitionSeries_zmod_four_eq_mul_ramanujanPsi`)
  yields the stated binary-quadratic-form criterion and Theorem `\ref{Th2}` without further change.
-/

@[expose] public section

namespace Papers.arxiv_2606_17440

open Nat.Partition PowerSeries
open scoped Finset

/-! ### 1. Exact Generating-Function Dissections (`\eqref{eq3n+1}` and line 364) -/

private lemma expand_mul_eq {R : Type*} [CommRing R] {p q k : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hk : k ≠ 0) (hk_eq : k = p * q) (f : R⟦X⟧) :
    expand k hk f = expand p hp (expand q hq f) := by
  subst hk_eq; exact expand_mul p hp q hq f

section ExactDissections
variable (R : Type*) [CommRing R]

private lemma cc_expand_pentagonal (k : ℕ) (hk : k ≠ 0) :
    constantCoeff (expand k hk (pentagonalSeries R)) = 1 :=
  constantCoeff_expand_pentagonalSeries (R := R) k hk

/-- Exact $3$-dissection of $\sum_{n \ge 0} dp(3n+1) X^n$ over any commutative ring `R`:
$\mathrm{dissect}_{3, 1}(G(X)) = f_2 f_6^3 f_1^{-2} f_4^{-3}$. -/
theorem dissect_three_one_dombosPartitionSeries :
    dissect 3 1 (dombosPartitionSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        invOfUnit (pentagonalSeries R) 1 ^ 2 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 3 := by
  set f₁ := pentagonalSeries R
  set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁
  set f₄ := expand 4 (NeZero.ne 4) f₁
  set f₆ := expand 6 (NeZero.ne 6) f₁
  set i₁ := invOfUnit f₁ 1
  set i₂ := invOfUnit f₂ 1
  set i₄ := invOfUnit f₄ 1
  set i₆ := invOfUnit f₆ 1
  have hf6 : f₆ = expand 3 (NeZero.ne 3) f₂ :=
    expand_mul 3 (NeZero.ne 3) 2 (NeZero.ne 2) f₁
  have hi6 : i₆ = expand 3 (NeZero.ne 3) i₂ := by
    dsimp only [i₆, i₂]; rw [hf6, expand_invOfUnit _ (cc_expand_pentagonal R 2 (NeZero.ne 2))]
  have hgf : dombosPartitionSeries R =
      (f₂ * i₁ * i₄) * expand 3 (NeZero.ne 3) (f₁ * i₂) := by
    rw [dombosPartitionSeries_eq_gf2 R, map_mul, ← hi6]
    change f₂ * f₃ * i₁ * i₄ * i₆ = (f₂ * i₁ * i₄) * (f₃ * i₆)
    ring
  rw [hgf, dissect_mul_expand (NeZero.ne 3) (by decide : 1 < 3),
    dissect_three_one_expand_two_mul_inv_pentagonalSeries_expand_four]
  have u1 : i₁ * f₁ = 1 := invOfUnit_mul f₁ 1 (constantCoeff_pentagonalSeries R)
  have u2 : f₂ * i₂ = 1 := mul_invOfUnit f₂ 1 (cc_expand_pentagonal R 2 (NeZero.ne 2))
  calc (f₂ ^ 2 * f₆ ^ 3 * i₁ ^ 3 * i₄ ^ 3) * (f₁ * i₂)
      = f₂ * (f₂ * i₂) * f₆ ^ 3 * i₁ ^ 2 * (i₁ * f₁) * i₄ ^ 3 := by ring
    _ = f₂ * f₆ ^ 3 * i₁ ^ 2 * i₄ ^ 3 := by rw [u1, u2]; ring

/-- Denominator-cleared form of `dissect_three_one_dombosPartitionSeries`:
$\mathrm{dissect}_{3, 1}(G(X)) f_1^2 f_4^3 = f_2 f_6^3$. -/
theorem dissect_three_one_dombosPartitionSeries_mul :
    dissect 3 1 (dombosPartitionSeries R) * pentagonalSeries R ^ 2 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 := by
  rw [dissect_three_one_dombosPartitionSeries]
  set f₁ := pentagonalSeries R
  set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₄ := expand 4 (NeZero.ne 4) f₁
  set f₆ := expand 6 (NeZero.ne 6) f₁
  have u1 : invOfUnit f₁ 1 * f₁ = 1 := invOfUnit_mul f₁ 1 (constantCoeff_pentagonalSeries R)
  have u4 : invOfUnit f₄ 1 * f₄ = 1 :=
    invOfUnit_mul f₄ 1 (cc_expand_pentagonal R 4 (NeZero.ne 4))
  calc f₂ * f₆ ^ 3 * invOfUnit f₁ 1 ^ 2 * invOfUnit f₄ 1 ^ 3 * f₁ ^ 2 * f₄ ^ 3
      = f₂ * f₆ ^ 3 * (invOfUnit f₁ 1 * f₁) ^ 2 * (invOfUnit f₄ 1 * f₄) ^ 3 := by ring
    _ = f₂ * f₆ ^ 3 := by rw [u1, u4, one_pow, one_pow]; ring

private lemma dissect_six_four_eq (f : R⟦X⟧) :
    dissect 6 4 f = dissect 2 1 (dissect 3 1 f) := by
  ext n
  simp only [coeff_dissect]
  rw [show 6 * n + 4 = 3 * (2 * n + 1) + 1 by ring]

/-- Exact $6$-dissection of $\sum_{n \ge 0} dp(6n+4) X^n$ over any commutative ring `R`:
$\mathrm{dissect}_{6, 4}(G(X)) = 2 f_3^3 f_8^2 f_1^{-4} f_2^{-1} f_4^{-1}$. -/
theorem dissect_six_four_dombosPartitionSeries :
    dissect 6 4 (dombosPartitionSeries R) =
      2 • (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
        invOfUnit (pentagonalSeries R) 1 ^ 4 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) := by
  rw [dissect_six_four_eq, dissect_three_one_dombosPartitionSeries]
  have hc1 := constantCoeff_pentagonalSeries R
  have hc2 := cc_expand_pentagonal R 2 (NeZero.ne 2)
  have hf6 : expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) (pentagonalSeries R)) :=
    expand_mul_eq (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl _
  have hi4 : invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 =
      expand 2 (NeZero.ne 2) (invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1) := by
    rw [expand_mul_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl _, expand_invOfUnit _ hc2]
  have hfac : expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        invOfUnit (pentagonalSeries R) 1 ^ 2 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 ^ 3 =
      invOfUnit (pentagonalSeries R) 1 ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries R *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 3) := by
    rw [map_mul, map_mul, map_pow, map_pow, ← hf6, ← hi4]
    ring
  rw [hfac, dissect_mul_expand (NeZero.ne 2) (by decide : 1 < 2),
    dissect_two_one_invOfUnit_pentagonalSeries_sq, smul_mul_assoc]
  refine congrArg ((2 : ℕ) • ·) ?_
  set f₁ := pentagonalSeries R
  set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁
  set f₄ := expand 4 (NeZero.ne 4) f₁
  set f₈ := expand 8 (NeZero.ne 8) f₁
  set i₁ := invOfUnit f₁ 1
  set i₂ := invOfUnit f₂ 1
  set i₄ := invOfUnit f₄ 1
  have u1 : i₁ * f₁ = 1 := invOfUnit_mul f₁ 1 hc1
  have u2 : f₂ * i₂ = 1 := mul_invOfUnit f₂ 1 hc2
  calc f₂ ^ 2 * f₈ ^ 2 * i₁ ^ 5 * i₄ * (f₁ * f₃ ^ 3 * i₂ ^ 3)
      = f₃ ^ 3 * f₈ ^ 2 * i₁ ^ 4 * (i₁ * f₁) * (f₂ * i₂) ^ 2 * i₂ * i₄ := by ring
    _ = f₃ ^ 3 * f₈ ^ 2 * i₁ ^ 4 * i₂ * i₄ := by rw [u1, u2, one_pow]; ring

/-- Denominator-cleared form of `dissect_six_four_dombosPartitionSeries`:
$\mathrm{dissect}_{6, 4}(G(X)) f_1^4 f_2 f_4 = 2 f_3^3 f_8^2$. -/
theorem dissect_six_four_dombosPartitionSeries_mul :
    dissect 6 4 (dombosPartitionSeries R) * pentagonalSeries R ^ 4 *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      2 • (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2) := by
  rw [dissect_six_four_dombosPartitionSeries, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  congr 1
  set f₁ := pentagonalSeries R
  set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁
  set f₄ := expand 4 (NeZero.ne 4) f₁
  set f₈ := expand 8 (NeZero.ne 8) f₁
  have u1 : invOfUnit f₁ 1 * f₁ = 1 := invOfUnit_mul f₁ 1 (constantCoeff_pentagonalSeries R)
  have u2 : invOfUnit f₂ 1 * f₂ = 1 :=
    invOfUnit_mul f₂ 1 (cc_expand_pentagonal R 2 (NeZero.ne 2))
  have u4 : invOfUnit f₄ 1 * f₄ = 1 :=
    invOfUnit_mul f₄ 1 (cc_expand_pentagonal R 4 (NeZero.ne 4))
  calc f₃ ^ 3 * f₈ ^ 2 * invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 * invOfUnit f₄ 1 * f₁ ^ 4 * f₂ * f₄
      = f₃ ^ 3 * f₈ ^ 2 * (invOfUnit f₁ 1 * f₁) ^ 4 * (invOfUnit f₂ 1 * f₂) *
          (invOfUnit f₄ 1 * f₄) := by ring
    _ = f₃ ^ 3 * f₈ ^ 2 := by rw [u1, u2, u4, one_pow]; ring

end ExactDissections

/-! ### 2. Modulo-4 Congruence `\eqref{eq28.5.1}`, Errata Witness, and Vanishing Criterion -/

section ModFourReduction

private lemma two_nsmul_eq_of_cast_zmod2 {a b : ZMod 4}
    (h : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a =
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) b) : (2 : ℕ) • a = (2 : ℕ) • b := by
  revert h; fin_cases a <;> fin_cases b <;> decide

private lemma two_nsmul_series_eq_of_map_zmod2 {A B : (ZMod 4)⟦X⟧}
    (h : PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) A =
      PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) B) :
    (2 : ℕ) • A = (2 : ℕ) • B := by
  ext n
  rw [map_nsmul (coeff n), map_nsmul (coeff n)]
  exact two_nsmul_eq_of_cast_zmod2 (by simpa only [coeff_map] using congrArg (coeff n) h)

private lemma expand_two_zmod_two (f : (ZMod 2)⟦X⟧) : expand 2 (NeZero.ne 2) f = f ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  simpa [ZMod.card 2] using FiniteField.PowerSeries.expand_card f

private lemma expand_four_zmod_two (f : (ZMod 2)⟦X⟧) : expand 4 (NeZero.ne 4) f = f ^ 4 := by
  rw [expand_mul_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl f,
    expand_two_zmod_two, expand_two_zmod_two]
  ring

private lemma expand_eight_zmod_two (f : (ZMod 2)⟦X⟧) : expand 8 (NeZero.ne 8) f = f ^ 8 := by
  rw [expand_mul_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl f,
    expand_two_zmod_two, expand_four_zmod_two]
  ring

/-- Modulo-$4$ generating-function congruence:
$\sum_{n \ge 0} dp(6n+4) X^n \equiv 2 f_2^3 f_3^3 \pmod{4}$
in $(\mathbb{Z}/4\mathbb{Z})[\![X]\!]$. -/
theorem dissect_six_four_dombosPartitionSeries_zmod_four :
    dissect 6 4 (dombosPartitionSeries (ZMod 4)) =
      2 • (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) ^ 3) := by
  rw [dissect_six_four_dombosPartitionSeries]
  refine two_nsmul_series_eq_of_map_zmod2 ?_
  simp only [map_mul, map_pow, map_expand, map_pentagonalSeries, map_invOfUnit_ringHom, map_one]
  set f₁ := pentagonalSeries (ZMod 2)
  set f₂ := expand 2 (NeZero.ne 2) f₁
  set f₃ := expand 3 (NeZero.ne 3) f₁
  set f₄ := expand 4 (NeZero.ne 4) f₁
  set f₈ := expand 8 (NeZero.ne 8) f₁
  have hsq : f₈ ^ 2 = f₂ ^ 3 * (f₁ ^ 4 * f₂ * f₄) := by
    dsimp only [f₂, f₄, f₈]
    rw [expand_two_zmod_two, expand_four_zmod_two, expand_eight_zmod_two]
    ring
  have u1 : f₁ * invOfUnit f₁ 1 = 1 := mul_invOfUnit f₁ 1 (constantCoeff_pentagonalSeries (ZMod 2))
  have u2 : f₂ * invOfUnit f₂ 1 = 1 :=
    mul_invOfUnit f₂ 1 (cc_expand_pentagonal (ZMod 2) 2 (NeZero.ne 2))
  have u4 : f₄ * invOfUnit f₄ 1 = 1 :=
    mul_invOfUnit f₄ 1 (cc_expand_pentagonal (ZMod 2) 4 (NeZero.ne 4))
  calc f₃ ^ 3 * f₈ ^ 2 * invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 * invOfUnit f₄ 1
      = f₃ ^ 3 * (f₂ ^ 3 * (f₁ ^ 4 * f₂ * f₄)) *
          invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 * invOfUnit f₄ 1 := by rw [hsq]
    _ = f₂ ^ 3 * f₃ ^ 3 * (f₁ * invOfUnit f₁ 1) ^ 4 * (f₂ * invOfUnit f₂ 1) *
          (f₄ * invOfUnit f₄ 1) := by ring
    _ = f₂ ^ 3 * f₃ ^ 3 := by rw [u1, u2, u4, one_pow]; ring

private lemma jacobiCubeSeries_zmod_two :
    jacobiCubeSeries (ZMod 2) = ramanujanPsi (ZMod 2) := by
  ext n
  rw [coeff_jacobiCubeSeries, coeff_ramanujanPsi]
  dsimp only
  split_ifs with h
  · have h2 : (2 : ZMod 2) = 0 := by decide
    have hm1 : (-1 : ZMod 2) = 1 := by decide
    simp [h2, hm1]
  · rfl

/-- Intermediate modulo-$4$ Jacobi-cube expansion of $\sum_{n \ge 0} dp(6n+4) X^n$ in
$(\mathbb{Z}/4\mathbb{Z})[\![X]\!]$: $2 f_2^3 f_3^3 = 2 J(X^2) J(X^3)$ where
$J(X) = \sum_{k \ge 0} (-1)^k (2k+1) X^{k(k+1)/2}$. -/
theorem dissect_six_four_dombosPartitionSeries_zmod_four_eq_mul_jacobiCubeSeries :
    dissect 6 4 (dombosPartitionSeries (ZMod 4)) =
      2 • (expand 2 (NeZero.ne 2) (jacobiCubeSeries (ZMod 4)) *
        expand 3 (NeZero.ne 3) (jacobiCubeSeries (ZMod 4))) := by
  rw [dissect_six_four_dombosPartitionSeries_zmod_four,
    ← map_pow (expand 2 (NeZero.ne 2)) _ 3, ← map_pow (expand 3 (NeZero.ne 3)) _ 3,
    pentagonalSeries_cube_eq_jacobiCubeSeries]

/-- Repaired modulo-$4$ theta expansion of $\sum_{n \ge 0} dp(6n+4) X^n$ via Ramanujan's $\psi$,
$2 \psi(X^2) \psi(X^3) = 2 \sum_{k, l \ge 0} X^{k(k+1) + 3 l(l+1)/2}$ in
$(\mathbb{Z}/4\mathbb{Z})[\![X]\!]$. -/
theorem dissect_six_four_dombosPartitionSeries_zmod_four_eq_mul_ramanujanPsi :
    dissect 6 4 (dombosPartitionSeries (ZMod 4)) =
      2 • (expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 4)) *
        expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 4))) := by
  rw [dissect_six_four_dombosPartitionSeries_zmod_four_eq_mul_jacobiCubeSeries]
  refine two_nsmul_series_eq_of_map_zmod2 ?_
  simp only [map_mul, map_expand, map_ramanujanPsi]
  have hmap_j : PowerSeries.map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
      (jacobiCubeSeries (ZMod 4)) = jacobiCubeSeries (ZMod 2) := by
    rw [← pentagonalSeries_cube_eq_jacobiCubeSeries, map_pow, map_pentagonalSeries,
      pentagonalSeries_cube_eq_jacobiCubeSeries]
  rw [hmap_j, jacobiCubeSeries_zmod_two]

/-! #### Errata Counterexample Witness (Section 4, lines 371--376) -/

/-- Witness showing that the modulo-$4$ generating series $\mathrm{dissect}_{6, 4}(G(X))$ has
nonzero constant coefficient $dp(4) \bmod 4 = 2 \ne 0$ in $\mathbb{Z}/4\mathbb{Z}$. -/
theorem coeff_zero_dissect_six_four_dombosPartitionSeries_zmod_four_ne_zero :
    coeff 0 (dissect 6 4 (dombosPartitionSeries (ZMod 4))) ≠ 0 := by
  rw [coeff_dissect, mul_zero, zero_add, coeff_dombosPartitionSeries, dombosPartitionCount_four]
  decide

/-- Exact residue $dp(4) \bmod 4 = 2$, showing $dp(4) \not\equiv 0 \pmod 4$. -/
theorem dombosPartitionCount_four_mod_four : dombosPartitionCount 4 % 4 = 2 := by
  rw [dombosPartitionCount_four]

/-- Lower bound showing every summand with $k \ge 1$ and $l \ge 1$ in the quadratic-exponent
double series has degree $k(k+1) + 3 l(l+1)/2 \ge 5 > 0$. -/
theorem errata_lower_limit_one_exponent_pos (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    5 ≤ k * (k + 1) + 3 * (l * (l + 1) / 2) ∧
      0 < k * (k + 1) + 3 * (l * (l + 1) / 2) := by
  have hk2 : 2 ≤ k * (k + 1) := by nlinarith
  have hl2 : 2 ≤ l * (l + 1) := by nlinarith
  have hl1 : 1 ≤ l * (l + 1) / 2 := Nat.div_pos hl2 two_pos
  omega

/-- Every finite partial sum over $1 \le k \le K$, $1 \le l \le L$ of the Jacobi-product double sum
has constant coefficient $0$ in $(\mathbb{Z}/4\mathbb{Z})[\![X]\!]$, whereas
`coeff_zero_dissect_six_four_dombosPartitionSeries_zmod_four_ne_zero` is nonzero. -/
theorem coeff_zero_errata_partial_sum_zmod_four (K L : ℕ) :
    coeff 0 ((2 : ℕ) • ∑ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 L,
        ((-1 : ZMod 4) ^ (k + l) * (2 * k + 1 : ZMod 4) * (2 * l + 1 : ZMod 4)) •
          (X : (ZMod 4)⟦X⟧) ^ (k * (k + 1) + 3 * (l * (l + 1) / 2))) = 0 := by
  rw [map_nsmul (coeff 0), map_sum, Finset.sum_eq_zero]
  · simp
  · intro k hk
    rw [map_sum, Finset.sum_eq_zero]
    intro l hl
    have hpos : 0 < k * (k + 1) + 3 * (l * (l + 1) / 2) :=
      (errata_lower_limit_one_exponent_pos k l (Finset.mem_Icc.mp hk).1
        (Finset.mem_Icc.mp hl).1).2
    rw [coeff_smul, coeff_X_pow, ite_eq_right (by omega), smul_zero]

private lemma two_mul_tri_nat (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

/-- If $dp(6n+4) \not\equiv 0 \pmod 4$, then $24n+15 = 6(2k+1)^2 + (6l+3)^2$ for some
$k, l \in \mathbb{N}$. -/
theorem exists_six_sq_add_sq_of_not_modEq_zero_four {n : ℕ}
    (hn : ¬ dombosPartitionCount (6 * n + 4) ≡ 0 [MOD 4]) :
    ∃ k l : ℕ, 6 * (2 * k + 1) ^ 2 + (6 * l + 3) ^ 2 = 24 * n + 15 := by
  have hne : (dombosPartitionCount (6 * n + 4) : ZMod 4) ≠ 0 := by
    intro hz
    exact hn (Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 4).mp hz))
  have hc := congrArg (coeff n) dissect_six_four_dombosPartitionSeries_zmod_four_eq_mul_ramanujanPsi
  rw [coeff_dissect, coeff_dombosPartitionSeries, map_nsmul (coeff n), coeff_mul] at hc
  rw [hc] at hne
  have hnz : ∃ ab ∈ Finset.antidiagonal n,
      coeff ab.1 (expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 4))) *
        coeff ab.2 (expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 4))) ≠ 0 := by
    by_contra! hall
    apply hne
    rw [Finset.sum_eq_zero (fun ab hab ↦ hall ab hab), smul_zero]
  rcases hnz with ⟨⟨a, b⟩, hab, hmul⟩
  have hab_sum : a + b = n := Finset.mem_antidiagonal.mp hab
  have ha0 : coeff a (expand 2 (NeZero.ne 2) (ramanujanPsi (ZMod 4))) ≠ 0 :=
    left_ne_zero_of_mul hmul
  have hb0 : coeff b (expand 3 (NeZero.ne 3) (ramanujanPsi (ZMod 4))) ≠ 0 :=
    right_ne_zero_of_mul hmul
  rw [coeff_expand] at ha0 hb0
  split_ifs at ha0 with ha2
  · split_ifs at hb0 with hb3
    · obtain ⟨u, rfl⟩ := ha2
      obtain ⟨v, rfl⟩ := hb3
      rw [Nat.mul_div_right _ two_pos] at ha0
      rw [Nat.mul_div_right _ (by decide : 0 < 3)] at hb0
      rw [coeff_ramanujanPsi] at ha0 hb0
      dsimp only at ha0 hb0
      set k := (Nat.sqrt (8 * u + 1) - 1) / 2
      set l := (Nat.sqrt (8 * v + 1) - 1) / 2
      split_ifs at ha0 with hk
      · split_ifs at hb0 with hl
        · refine ⟨k, l, ?_⟩
          have htk := two_mul_tri_nat k
          have htl := two_mul_tri_nat l
          rw [hk] at htk
          rw [hl] at htl
          calc 6 * (2 * k + 1) ^ 2 + (6 * l + 3) ^ 2
              = 24 * (k * (k + 1)) + 36 * (l * (l + 1)) + 15 := by ring
            _ = 24 * (2 * u) + 36 * (2 * v) + 15 := by rw [htk, htl]
            _ = 24 * (2 * u + 3 * v) + 15 := by ring
            _ = 24 * n + 15 := by rw [hab_sum]
        · exact absurd rfl hb0
      · exact absurd rfl ha0
    · exact absurd rfl hb0
  · exact absurd rfl ha0

/-- Binary-quadratic-form vanishing criterion: if $24n + 15$ cannot be written as $6 x^2 + y^2$
with $x, y \in \mathbb{Z}$, then $dp(6n + 4) \equiv 0 \pmod{4}$. -/
theorem dombosPartitionCount_six_mul_add_four_modEq_zero_of_not_six_sq_add_sq {n : ℕ}
    (h : ∀ x y : ℤ, 6 * x ^ 2 + y ^ 2 ≠ (24 * n + 15 : ℤ)) :
    dombosPartitionCount (6 * n + 4) ≡ 0 [MOD 4] := by
  by_contra hne
  obtain ⟨k, l, hkl⟩ := exists_six_sq_add_sq_of_not_modEq_zero_four hne
  apply h (2 * k + 1 : ℤ) (6 * l + 3 : ℤ)
  exact_mod_cast hkl

/-- Natural-number variant of the binary-quadratic-form vanishing criterion: if $24n + 15$ cannot
be written as $6 x^2 + y^2$ with $x, y \in \mathbb{N}$, then $dp(6n + 4) \equiv 0 \pmod{4}$. -/
theorem dombosPartitionCount_six_mul_add_four_modEq_zero_of_not_six_sq_add_sq_nat {n : ℕ}
    (h : ∀ x y : ℕ, 6 * x ^ 2 + y ^ 2 ≠ 24 * n + 15) :
    dombosPartitionCount (6 * n + 4) ≡ 0 [MOD 4] :=
  dombosPartitionCount_six_mul_add_four_modEq_zero_of_not_six_sq_add_sq fun x y hxy ↦ by
    apply h x.natAbs y.natAbs
    have hcast : ((6 * x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) = (24 * n + 15 : ℤ) := by
      simpa [Int.natAbs_sq] using hxy
    exact_mod_cast hcast

end ModFourReduction

/-! ### 3. Legendre Symbol $\left(\frac{-6}{p}\right) = -1$ and $p$-adic Valuation Parity -/

section LegendreAndValuation

/-- For any prime $p \equiv 17$ or $23 \pmod{24}$, the Legendre symbol satisfies
$\left(\frac{-6}{p}\right) = -1$. -/
theorem legendreSym_neg_six_of_mod_twenty_four {p : ℕ} [Fact p.Prime]
    (hp : p % 24 = 17 ∨ p % 24 = 23) : legendreSym p (-6) = -1 := by
  have hp_ne_2 : p ≠ 2 := by rcases hp with h | h <;> omega
  have h3_prime : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hleg_32 : legendreSym 3 2 = -1 := by
    rw [legendreSym.at_two (by decide : 3 ≠ 2)]
    decide
  have hp_mod_3 : p % 3 = 2 := by rcases hp with h | h <;> omega
  have hleg_3p : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym.mod, show (p : ℤ) % (3 : ℕ) = 2 by exact_mod_cast hp_mod_3, hleg_32]
  rw [show (-6 : ℤ) = -2 * 3 by norm_num, legendreSym.mul, legendreSym.at_neg_two hp_ne_2,
    ZMod.χ₈'_nat_eq_if_mod_eight]
  rcases hp with hp17 | hp23
  · have hm8 : p % 8 = 1 := by omega
    have hm4 : p % 4 = 1 := by omega
    have hqr : legendreSym 3 (p : ℤ) = legendreSym p 3 := by
      simpa using legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) hm4 (by decide)
    rw [ite_eq_right (by omega), ite_eq_left (Or.inl hm8), ← hqr, hleg_3p]; norm_num
  · have hm8 : p % 8 = 7 := by omega
    have hm4 : p % 4 = 3 := by omega
    have hqr : legendreSym 3 (p : ℤ) = -legendreSym p 3 := by
      simpa using legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 3) hm4 (by decide)
    have hqr' : legendreSym p 3 = -legendreSym 3 (p : ℤ) := by linarith
    rw [ite_eq_right (by omega), ite_eq_right (by omega), hqr', hleg_3p]; norm_num

/-- If $\left(\frac{-6}{p}\right) = -1$ and $N \ne 0$ is of the form $6 x^2 + y^2$, then the
$p$-adic valuation $\nu_p(N)$ (`multiplicity p N`) is even. -/
theorem even_multiplicity_six_sq_add_sq {p : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (-6) = -1) {N : ℕ} (hN : N ≠ 0)
    (hrep : ∃ x y : ℤ, 6 * x ^ 2 + y ^ 2 = (N : ℤ)) : Even (multiplicity p N) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hd : p ∣ N
    · obtain ⟨x, y, hxy⟩ := hrep
      have hdvd_int : (p : ℤ) ∣ y ^ 2 - (-6 : ℤ) * x ^ 2 := by
        rw [show y ^ 2 - (-6 : ℤ) * x ^ 2 = 6 * x ^ 2 + y ^ 2 by ring, hxy]
        exact Int.natCast_dvd_natCast.mpr hd
      obtain ⟨hy_dvd, hx_dvd⟩ := legendreSym.prime_dvd_of_eq_neg_one hleg hdvd_int
      obtain ⟨x', rfl⟩ := hx_dvd
      obtain ⟨y', rfl⟩ := hy_dvd
      have hp_prime : p.Prime := Fact.out
      have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
      have hfactor : (p : ℤ) ^ 2 * (6 * x' ^ 2 + y' ^ 2) = (N : ℤ) := by
        calc (p : ℤ) ^ 2 * (6 * x' ^ 2 + y' ^ 2)
            = 6 * (p * x') ^ 2 + (p * y') ^ 2 := by ring
          _ = (N : ℤ) := hxy
      have hp2_dvd : p ^ 2 ∣ N := by
        refine Int.natCast_dvd_natCast.mp ?_
        exact ⟨6 * x' ^ 2 + y' ^ 2, by push_cast; exact hfactor.symm⟩
      set M := N / p ^ 2
      have hM_mul : p ^ 2 * M = N := Nat.mul_div_cancel' hp2_dvd
      have hM_ne : M ≠ 0 := fun hM0 ↦ hN (by rw [← hM_mul, hM0, mul_zero])
      have hM_lt : M < N :=
        Nat.div_lt_self (Nat.pos_of_ne_zero hN) (one_lt_pow₀ hp_prime.one_lt two_ne_zero)
      have hM_rep : 6 * x' ^ 2 + y' ^ 2 = (M : ℤ) := by
        apply mul_left_cancel₀ hp2_ne
        rw [hfactor, ← hM_mul]
        push_cast; rfl
      have ihM := ih M hM_lt hM_ne ⟨x', y', hM_rep⟩
      rw [← hM_mul, Nat.multiplicity_mul (pow_ne_zero 2 hp_prime.ne_zero) hM_ne,
        Nat.multiplicity_prime_pow]
      exact even_two.add ihM
    · rw [multiplicity_eq_zero_of_not_dvd hd]
      exact Even.zero

private lemma odd_pow_even_mod_eight {p : ℕ} (hp2 : p % 2 = 1) (k : ℕ) :
    p ^ (2 * k + 2) % 8 = 1 := by
  have hp_sq : p ^ 2 % 8 = 1 := by
    have ht : p = 2 * (p / 2) + 1 := by omega
    obtain ⟨s, hs⟩ := Nat.even_mul_succ_self (p / 2)
    have hcalc : p ^ 2 = 8 * s + 1 := by
      calc p ^ 2 = (2 * (p / 2) + 1) ^ 2 := by rw [← ht]
        _ = 4 * (p / 2 * (p / 2 + 1)) + 1 := by ring
        _ = 4 * (s + s) + 1 := by rw [hs]
        _ = 8 * s + 1 := by ring
    omega
  rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, Nat.pow_mod, hp_sq, one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 8)]

/-- For every odd prime $p$ and $k \ge 0$, $4 \mid 15 p^{2k+2} + 1$. -/
theorem four_dvd_fifteen_mul_pow_even_add_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    4 ∣ 15 * p ^ (2 * k + 2) + 1 := by
  have hm8 := odd_pow_even_mod_eight ((hp.eq_two_or_odd).resolve_left hp2) k
  omega

/-- For every odd prime $p$ and $k \ge 0$, $8 \mid 5(p^{2k+2} - 1)$. -/
theorem eight_dvd_five_mul_pow_even_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    8 ∣ 5 * (p ^ (2 * k + 2) - 1) := by
  have hm8 := odd_pow_even_mod_eight ((hp.eq_two_or_odd).resolve_left hp2) k
  exact dvd_mul_of_dvd_right (by omega : 8 ∣ p ^ (2 * k + 2) - 1) 5

/-- Index identities for $n = p^{2k+1} m + 5(p^{2k+2} - 1)/8$ with odd prime $p$:
$6n + 4 = 6 p^{2k+1} m + (15 p^{2k+2} + 1)/4$ and $24n + 15 = p^{2k+1} (24m + 15p)$. -/
theorem mod_four_family_index_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k m : ℕ) :
    6 * (p ^ (2 * k + 1) * m + 5 * (p ^ (2 * k + 2) - 1) / 8) + 4 =
        6 * p ^ (2 * k + 1) * m + (15 * p ^ (2 * k + 2) + 1) / 4 ∧
      24 * (p ^ (2 * k + 1) * m + 5 * (p ^ (2 * k + 2) - 1) / 8) + 15 =
        p ^ (2 * k + 1) * (24 * m + 15 * p) := by
  have hdvd := eight_dvd_five_mul_pow_even_sub_one hp hp2 k
  set q := 5 * (p ^ (2 * k + 2) - 1) / 8
  have hq : 8 * q = 5 * (p ^ (2 * k + 2) - 1) := Nat.mul_div_cancel' hdvd
  have hpow_pos : 1 ≤ p ^ (2 * k + 2) := Nat.one_le_pow _ _ hp.pos
  have h8q : 8 * q + 5 = 5 * p ^ (2 * k + 2) := by omega
  have hdiv4 : 6 * q + 4 = (15 * p ^ (2 * k + 2) + 1) / 4 := by
    symm
    refine Nat.div_eq_of_eq_mul_left (by decide : 0 < 4) ?_
    omega
  have hpow_succ : p ^ (2 * k + 2) = p ^ (2 * k + 1) * p := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add, ← mul_assoc, add_assoc, hdiv4]
  · calc 24 * (p ^ (2 * k + 1) * m + q) + 15
      = 24 * p ^ (2 * k + 1) * m + 3 * (8 * q + 5) := by ring
    _ = 24 * p ^ (2 * k + 1) * m + 15 * p ^ (2 * k + 2) := by rw [h8q]; ring
    _ = p ^ (2 * k + 1) * (24 * m + 15 * p) := by rw [hpow_succ]; ring

end LegendreAndValuation

/-! ### 4. Theorem `\ref{Th2}` and Joint Non-Vacuity Witnesses -/

section MainCongruence

/-- Infinite prime-family congruence modulo $4$: if $p$ is a prime with $p \equiv 17$ or
$23 \pmod{24}$ and $k, m \ge 0$ satisfy $p \nmid m$, then
$dp\left(6 p^{2k+1} m + \frac{15 p^{2k+2} + 1}{4}\right) \equiv 0 \pmod{4}$. -/
theorem dombosPartitionCount_mod_four_prime_family {p : ℕ} (hp : p.Prime)
    (hp24 : p % 24 = 17 ∨ p % 24 = 23) (k m : ℕ) (hm : ¬ p ∣ m) :
    dombosPartitionCount (6 * p ^ (2 * k + 1) * m + (15 * p ^ (2 * k + 2) + 1) / 4) ≡
      0 [MOD 4] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rcases hp24 with h | h <;> omega
  set n := p ^ (2 * k + 1) * m + 5 * (p ^ (2 * k + 2) - 1) / 8
  obtain ⟨hidx, h24⟩ := mod_four_family_index_eq hp hp2 k m
  rw [← hidx]
  refine dombosPartitionCount_six_mul_add_four_modEq_zero_of_not_six_sq_add_sq fun x y hxy ↦ ?_
  have hleg := legendreSym_neg_six_of_mod_twenty_four hp24
  have hev : Even (multiplicity p (24 * n + 15)) :=
    even_multiplicity_six_sq_add_sq hleg (by omega) ⟨x, y, hxy⟩
  have hndvd_24 : ¬ p ∣ 24 := by
    intro h24p
    have hle : p ≤ 24 := Nat.le_of_dvd (by decide) h24p
    rcases hp24 with h | h
    · have : p = 17 := by omega
      subst this; omega
    · have : p = 23 := by omega
      subst this; omega
  have hndvd_lin : ¬ p ∣ 24 * m + 15 * p := by
    intro hd
    have h1 : p ∣ 24 * m := (Nat.dvd_add_left (dvd_mul_left p 15)).mp hd
    rcases hp.dvd_mul.mp h1 with h24p | hmp
    · exact hndvd_24 h24p
    · exact hm hmp
  have hlin_ne : 24 * m + 15 * p ≠ 0 := by have := hp.pos; omega
  have hmul : multiplicity p (24 * n + 15) = 2 * k + 1 := by
    rw [h24, Nat.multiplicity_mul (pow_ne_zero _ hp.ne_zero) hlin_ne,
      Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hndvd_lin, add_zero]
  rw [hmul] at hev
  obtain ⟨t, ht⟩ := hev
  omega

/-- Divisibility form of `dombosPartitionCount_mod_four_prime_family`: for any prime $p \equiv 17$
or $23 \pmod{24}$ and $k, m \ge 0$ with $p \nmid m$,
$4 \mid dp\left(6 p^{2k+1} m + \frac{15 p^{2k+2} + 1}{4}\right)$. -/
theorem four_dvd_dombosPartitionCount_prime_family {p : ℕ} (hp : p.Prime)
    (hp24 : p % 24 = 17 ∨ p % 24 = 23) (k m : ℕ) (hm : ¬ p ∣ m) :
    4 ∣ dombosPartitionCount (6 * p ^ (2 * k + 1) * m + (15 * p ^ (2 * k + 2) + 1) / 4) :=
  Nat.modEq_zero_iff_dvd.mp (dombosPartitionCount_mod_four_prime_family hp hp24 k m hm)

/-- Joint intended-domain non-vacuity witnesses for `dombosPartitionCount_mod_four_prime_family`
covering both residue classes $p \equiv 17 \pmod{24}$ ($p = 17, k = 0, m = 1$, index $1186$) and
$p \equiv 23 \pmod{24}$ ($p = 23, k = 0, m = 1$, index $2122$). -/
theorem dombosPartitionCount_mod_four_prime_family_witnesses :
    (Nat.Prime 17 ∧ 17 % 24 = 17 ∧ ¬ 17 ∣ 1 ∧
        6 * 17 ^ (2 * 0 + 1) * 1 + (15 * 17 ^ (2 * 0 + 2) + 1) / 4 = 1186 ∧
        dombosPartitionCount 1186 ≡ 0 [MOD 4]) ∧
      (Nat.Prime 23 ∧ 23 % 24 = 23 ∧ ¬ 23 ∣ 1 ∧
        6 * 23 ^ (2 * 0 + 1) * 1 + (15 * 23 ^ (2 * 0 + 2) + 1) / 4 = 2122 ∧
        dombosPartitionCount 2122 ≡ 0 [MOD 4]) := by
  have hp17 : Nat.Prime 17 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have h17_cong := dombosPartitionCount_mod_four_prime_family hp17 (Or.inl rfl) 0 1 (by decide)
  have h23_cong := dombosPartitionCount_mod_four_prime_family hp23 (Or.inr rfl) 0 1 (by decide)
  have h17_idx : 6 * 17 ^ (2 * 0 + 1) * 1 + (15 * 17 ^ (2 * 0 + 2) + 1) / 4 = 1186 := by decide
  have h23_idx : 6 * 23 ^ (2 * 0 + 1) * 1 + (15 * 23 ^ (2 * 0 + 2) + 1) / 4 = 2122 := by decide
  rw [h17_idx] at h17_cong
  rw [h23_idx] at h23_cong
  exact ⟨⟨hp17, rfl, by decide, h17_idx, h17_cong⟩,
    ⟨hp23, rfl, by decide, h23_idx, h23_cong⟩⟩

end MainCongruence

end Papers.arxiv_2606_17440
