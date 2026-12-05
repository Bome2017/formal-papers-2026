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
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2606_17440.DombosPartition

import PaperLib.NumberTheory.QSeries.ThetaCubicDissection
import Mathlib.Algebra.Field.ZMod

/-!
# Dombos Partition Congruences Modulo 2, 4, and 8

Signed generating-function dissections and Ramanujan-type congruences modulo $2$, $4$, and $8$ for
Dombos's partition function $dp(n)$ from Robson da Silva and James A. Sellers (`arXiv:2606.17440`,
Theorem `\ref{Th1}` and Section 3).

## Main declarations

* `Papers.arxiv_2606_17440.signedDombosCount`, `Papers.arxiv_2606_17440.signedDombosCount_def`,
  `Papers.arxiv_2606_17440.signedDombosCount_even`,
  `Papers.arxiv_2606_17440.signedDombosCount_odd`: the signed sequence $h(n) = (-1)^n dp(n)$.
* `Papers.arxiv_2606_17440.signedDombosSeries`,
  `Papers.arxiv_2606_17440.signedDombosSeries_def`,
  `Papers.arxiv_2606_17440.coeff_signedDombosSeries`,
  `Papers.arxiv_2606_17440.constantCoeff_signedDombosSeries`,
  `Papers.arxiv_2606_17440.map_signedDombosSeries`,
  `Papers.arxiv_2606_17440.signedDombosSeries_eq`,
  `Papers.arxiv_2606_17440.signedDombosSeries_eq_invOfUnit_ramanujanPsi`: the alternating
  generating series $H(q) = G(-q)$ and its $q$-product representations.
* `Papers.arxiv_2606_17440.dissect_three_one_signedDombosSeries`,
  `Papers.arxiv_2606_17440.dissect_six_four_signedDombosSeries`,
  `Papers.arxiv_2606_17440.dissect_six_four_signedDombosSeries_eq`: exact $3$- and
  $6$-dissections.
* `Papers.arxiv_2606_17440.dissect_six_four_signedDombosSeries_zmod_eight`,
  `Papers.arxiv_2606_17440.dissect_eighteen_ten_signedDombosSeries_zmod_eight`,
  `Papers.arxiv_2606_17440.dissect_eighteen_sixteen_signedDombosSeries_zmod_eight`,
  `Papers.arxiv_2606_17440.dissect_three_two_jacobiCubeSeries`,
  `Papers.arxiv_2606_17440.dissect_fifty_four_fifty_two_signedDombosSeries_zmod_eight`:
  modulo-$8$ dissection identities and triangular residue vanishing.
* `Papers.arxiv_2606_17440.two_dvd_dombosPartitionCount_six_mul_add_four`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_six_mul_add_four_modEq_zero`,
  `Papers.arxiv_2606_17440.four_dvd_dombosPartitionCount_eighteen_mul_add_ten`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_eighteen_mul_add_ten_modEq_zero`,
  `Papers.arxiv_2606_17440.eight_dvd_dombosPartitionCount_fifty_four_mul_add_fifty_two`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_fifty_four_mul_add_fifty_two_modEq_zero`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_mod_two_four_eight_congruences`: the congruences
  $dp(6n+4) \equiv 0 \pmod{2}$, $dp(18n+10) \equiv 0 \pmod{4}$, and
  $dp(54n+52) \equiv 0 \pmod{8}$.
* `Papers.arxiv_2606_17440.not_four_dvd_dombosPartitionCount_four`,
  `Papers.arxiv_2606_17440.not_eight_dvd_dombosPartitionCount_sixteen`: sharpness witnesses at
  $dp(4) = 2$ and $dp(16) = 30$.

## Source correspondence

Source file:
`DombosPartitionCongruences_daSilvaSellers_BSMM_15June2026.tex`
(Theorem `\ref{Th1}` lines 97–106 and Section 3 lines 293–345; the commented-out line for
`\eqref{c2}` on line 101 is excluded from `\ref{Th1}` and belongs to Theorem `\ref{Th3}`):

* **Section 3, signed generating series** (lines 295–302):
  `Papers.arxiv_2606_17440.signedDombosCount`,
  `Papers.arxiv_2606_17440.signedDombosSeries`,
  `Papers.arxiv_2606_17440.signedDombosSeries_eq`,
  `Papers.arxiv_2606_17440.signedDombosSeries_eq_invOfUnit_ramanujanPsi`.
* **Section 3, exact dissections and `\eqref{c1}`** (lines 303–319):
  `Papers.arxiv_2606_17440.dissect_three_one_signedDombosSeries`,
  `Papers.arxiv_2606_17440.dissect_six_four_signedDombosSeries`,
  `Papers.arxiv_2606_17440.dissect_six_four_signedDombosSeries_eq`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_six_mul_add_four_modEq_zero`.
* **Section 3, `\eqref{eq1063}`, line 332, and `\eqref{c3}`** (lines 321–334):
  `Papers.arxiv_2606_17440.dissect_six_four_signedDombosSeries_zmod_eight`,
  `Papers.arxiv_2606_17440.dissect_eighteen_ten_signedDombosSeries_zmod_eight`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_eighteen_mul_add_ten_modEq_zero`.
* **Section 3, `\eqref{eq1064}`, triangular mod-3 exclusion, and `\eqref{c4}`** (lines 336–344):
  `Papers.arxiv_2606_17440.dissect_eighteen_sixteen_signedDombosSeries_zmod_eight`,
  `Papers.arxiv_2606_17440.dissect_three_two_jacobiCubeSeries`,
  `Papers.arxiv_2606_17440.dissect_fifty_four_fifty_two_signedDombosSeries_zmod_eight`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_fifty_four_mul_add_fifty_two_modEq_zero`.
* **Section 1, Theorem `\ref{Th1}`** (lines 97–106):
  `Papers.arxiv_2606_17440.dombosPartitionCount_mod_two_four_eight_congruences`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_17440

open Nat.Partition PowerSeries
open scoped PowerSeries

/-! ### 1. Signed Dombos Sequence and Generating Series -/

/-- Signed Dombos partition count $h(n) = (-1)^n dp(n)$. -/
def signedDombosCount (n : ℕ) : ℤ := (-1 : ℤ) ^ n * (dombosPartitionCount n : ℤ)

/-- Definitional unfolding of `Papers.arxiv_2606_17440.signedDombosCount`. -/
theorem signedDombosCount_def (n : ℕ) :
    signedDombosCount n = (-1 : ℤ) ^ n * (dombosPartitionCount n : ℤ) := rfl

/-- For even `n`, `Papers.arxiv_2606_17440.signedDombosCount n` equals
`dombosPartitionCount n`. -/
@[simp, grind =]
theorem signedDombosCount_even {n : ℕ} (hn : Even n) :
    signedDombosCount n = (dombosPartitionCount n : ℤ) := by
  rw [signedDombosCount_def, hn.neg_one_pow, one_mul]

/-- For odd `n`, `Papers.arxiv_2606_17440.signedDombosCount n` equals
`-(dombosPartitionCount n : ℤ)`. -/
@[simp, grind =]
theorem signedDombosCount_odd {n : ℕ} (hn : Odd n) :
    signedDombosCount n = -(dombosPartitionCount n : ℤ) := by
  rw [signedDombosCount_def, hn.neg_one_pow, neg_one_mul]

/-- Signed generating series
$H(X) = G(-X) = \sum_{n=0}^{\infty} h(n) X^n \in R\llbracket X \rrbracket$
over a commutative ring `R`. -/
noncomputable def signedDombosSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  rescale (-1 : R) (dombosPartitionSeries R)

/-- Definitional unfolding of `Papers.arxiv_2606_17440.signedDombosSeries`. -/
theorem signedDombosSeries_def (R : Type*) [CommRing R] :
    signedDombosSeries R = rescale (-1 : R) (dombosPartitionSeries R) := rfl

/-- Coefficient extraction for `Papers.arxiv_2606_17440.signedDombosSeries`. -/
@[simp, grind =]
theorem coeff_signedDombosSeries (R : Type*) [CommRing R] (n : ℕ) :
    (signedDombosSeries R).coeff n = (signedDombosCount n : R) := by
  rw [signedDombosSeries_def, coeff_rescale, coeff_dombosPartitionSeries,
    signedDombosCount_def, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]

/-- The constant coefficient of `Papers.arxiv_2606_17440.signedDombosSeries R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_signedDombosSeries (R : Type*) [CommRing R] :
    (signedDombosSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_signedDombosSeries,
    signedDombosCount_even ⟨0, rfl⟩, dombosPartitionCount_zero, Nat.cast_one, Int.cast_one]

/-- Ring homomorphisms map `Papers.arxiv_2606_17440.signedDombosSeries R` to
`signedDombosSeries S`. -/
@[simp]
theorem map_signedDombosSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (signedDombosSeries R) = signedDombosSeries S := by
  ext n; simp

private lemma expand_mul_pentagonal (R : Type*) [CommRing R] {a b c : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (h : c = a * b) :
    expand a ha (expand b hb (pentagonalSeries R)) = expand c hc (pentagonalSeries R) := by
  subst h; exact (expand_mul a ha b hb _).symm

private lemma constantCoeff_rescale_neg_one_pentagonal (R : Type*) [CommRing R] :
    constantCoeff (rescale (-1 : R) (pentagonalSeries R)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries]

/-- Euler-pentagonal product formula
$H(X) = f_1 f_6^2 f_2^{-2} f_3^{-1} f_{12}^{-1}$ in `R⟦X⟧` over any commutative ring `R`. -/
theorem signedDombosSeries_eq (R : Type*) [CommRing R] :
    signedDombosSeries R =
      pentagonalSeries R * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 2 *
        invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 *
        invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries R)) 1 := by
  set f₁ : R⟦X⟧ := pentagonalSeries R
  set f₂ : R⟦X⟧ := expand 2 (NeZero.ne 2) f₁
  set f₃ : R⟦X⟧ := expand 3 (NeZero.ne 3) f₁
  set f₄ : R⟦X⟧ := expand 4 (NeZero.ne 4) f₁
  set f₆ : R⟦X⟧ := expand 6 (NeZero.ne 6) f₁
  set f₁₂ : R⟦X⟧ := expand 12 (NeZero.ne 12) f₁
  have u2 : f₂ * invOfUnit f₂ 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_expand_pentagonalSeries 2 (NeZero.ne 2))
  have u3 : f₃ * invOfUnit f₃ 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_expand_pentagonalSeries 3 (NeZero.ne 3))
  have u4 : f₄ * invOfUnit f₄ 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_expand_pentagonalSeries 4 (NeZero.ne 4))
  have u6 : f₆ * invOfUnit f₆ 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_expand_pentagonalSeries 6 (NeZero.ne 6))
  have u12 : f₁₂ * invOfUnit f₁₂ 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_expand_pentagonalSeries 12 (NeZero.ne 12))
  have hinv1 : invOfUnit (rescale (-1 : R) f₁) 1 = f₁ * f₄ * invOfUnit f₂ 1 ^ 3 := by
    have hmul : (f₁ * f₄ * invOfUnit f₂ 1 ^ 3) * rescale (-1 : R) f₁ = 1 := by
      calc (f₁ * f₄ * invOfUnit f₂ 1 ^ 3) * rescale (-1 : R) f₁
          = (rescale (-1 : R) f₁ * f₁ * f₄) * invOfUnit f₂ 1 ^ 3 := by ring
        _ = (f₂ * invOfUnit f₂ 1) ^ 3 := by rw [rescale_neg_one_pentagonalSeries_mul]; ring
        _ = 1 := by rw [u2, one_pow]
    have h := (eq_mul_invOfUnit_iff (constantCoeff_rescale_neg_one_pentagonal R)).mpr hmul
    rw [one_mul] at h
    exact h.symm
  have hres3_mul : rescale (-1 : R) f₃ * f₃ * f₁₂ = f₆ ^ 3 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) (rescale_neg_one_pentagonalSeries_mul (R := R))
    simp only [map_mul, map_pow, expand_mul_pentagonal R (NeZero.ne 3) (NeZero.ne 4)
      (NeZero.ne 12) rfl, expand_mul_pentagonal R (NeZero.ne 3) (NeZero.ne 2)
      (NeZero.ne 6) rfl] at h
    rwa [← rescale_neg_one_expand_odd (NeZero.ne 3) (by decide)] at h
  have hres3 : rescale (-1 : R) f₃ = f₆ ^ 3 * invOfUnit f₃ 1 * invOfUnit f₁₂ 1 := by
    calc rescale (-1 : R) f₃
        = (rescale (-1 : R) f₃ * f₃ * f₁₂) * invOfUnit f₃ 1 * invOfUnit f₁₂ 1 := by
          calc rescale (-1 : R) f₃
              = rescale (-1 : R) f₃ * (f₃ * invOfUnit f₃ 1) * (f₁₂ * invOfUnit f₁₂ 1) := by
                rw [u3, u12, mul_one, mul_one]
            _ = _ := by ring
      _ = f₆ ^ 3 * invOfUnit f₃ 1 * invOfUnit f₁₂ 1 := by rw [hres3_mul]
  have hg := congrArg (rescale (-1 : R)) (dombosPartitionSeries_eq_gf2 R)
  rw [← signedDombosSeries_def] at hg
  simp only [map_mul, rescale_neg_one_expand_even (NeZero.ne 2) (by decide),
    rescale_neg_one_expand_even (NeZero.ne 4) (by decide),
    rescale_neg_one_expand_even (NeZero.ne 6) (by decide),
    rescale_invOfUnit _ (constantCoeff_pentagonalSeries R),
    rescale_invOfUnit _ (constantCoeff_expand_pentagonalSeries 4 (NeZero.ne 4)),
    rescale_invOfUnit _ (constantCoeff_expand_pentagonalSeries 6 (NeZero.ne 6))] at hg
  rw [hg, hinv1, hres3]
  calc f₂ * (f₆ ^ 3 * invOfUnit f₃ 1 * invOfUnit f₁₂ 1) * (f₁ * f₄ * invOfUnit f₂ 1 ^ 3) *
        invOfUnit f₄ 1 * invOfUnit f₆ 1
      = f₁ * f₆ ^ 2 * invOfUnit f₂ 1 ^ 2 * invOfUnit f₃ 1 * invOfUnit f₁₂ 1 *
          (f₂ * invOfUnit f₂ 1) * (f₄ * invOfUnit f₄ 1) * (f₆ * invOfUnit f₆ 1) := by ring
    _ = f₁ * f₆ ^ 2 * invOfUnit f₂ 1 ^ 2 * invOfUnit f₃ 1 * invOfUnit f₁₂ 1 := by
        rw [u2, u4, u6]; ring

/-- Ramanujan-psi representation $H(X) = f_6^2 f_3^{-1} f_{12}^{-1} \psi(X)^{-1}$ in `R⟦X⟧` over
any commutative ring `R`. -/
theorem signedDombosSeries_eq_invOfUnit_ramanujanPsi (R : Type*) [CommRing R] :
    signedDombosSeries R =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 *
        invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries R)) 1 *
        invOfUnit (ramanujanPsi R) 1 := by
  set f₁ : R⟦X⟧ := pentagonalSeries R
  set f₂ : R⟦X⟧ := expand 2 (NeZero.ne 2) f₁
  set f₃ : R⟦X⟧ := expand 3 (NeZero.ne 3) f₁
  set f₆ : R⟦X⟧ := expand 6 (NeZero.ne 6) f₁
  set f₁₂ : R⟦X⟧ := expand 12 (NeZero.ne 12) f₁
  have u2 : f₂ * invOfUnit f₂ 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_expand_pentagonalSeries 2 (NeZero.ne 2))
  have hpsi : invOfUnit (ramanujanPsi R) 1 = f₁ * invOfUnit f₂ 1 ^ 2 := by
    have hmul : (f₁ * invOfUnit f₂ 1 ^ 2) * ramanujanPsi R = 1 := by
      calc (f₁ * invOfUnit f₂ 1 ^ 2) * ramanujanPsi R
          = (f₁ * ramanujanPsi R) * invOfUnit f₂ 1 ^ 2 := by ring
        _ = (f₂ * invOfUnit f₂ 1) ^ 2 := by rw [pentagonalSeries_mul_ramanujanPsi]; ring
        _ = 1 := by rw [u2, one_pow]
    have h := (eq_mul_invOfUnit_iff (constantCoeff_ramanujanPsi R)).mpr hmul
    rw [one_mul] at h
    exact h.symm
  rw [signedDombosSeries_eq, hpsi]
  change f₁ * f₆ ^ 2 * invOfUnit f₂ 1 ^ 2 * invOfUnit f₃ 1 * invOfUnit f₁₂ 1 =
      f₆ ^ 2 * invOfUnit f₃ 1 * invOfUnit f₁₂ 1 * (f₁ * invOfUnit f₂ 1 ^ 2)
  ring

/-! ### 2. Exact 3-Dissection and 2-Dissection Steps -/

private lemma dissect_dissect {R : Type*} [CommRing R] (a r b s : ℕ) (f : R⟦X⟧) :
    dissect a r (dissect b s f) = dissect (b * a) (b * r + s) f := by
  ext n; rw [coeff_dissect, coeff_dissect, coeff_dissect, show b * (a * n + r) + s =
    b * a * n + (b * r + s) by ring]

/-- Exact $3$-dissection component $\sum_{n=0}^{\infty} h(3n+1) X^n =
- f_1^2 f_6^3 f_2^{-5} f_4^{-1}$ over any commutative ring `R`. -/
theorem dissect_three_one_signedDombosSeries (R : Type*) [CommRing R] :
    dissect 3 1 (signedDombosSeries R) =
      -(pentagonalSeries R ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 5 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) := by
  have hc1 := constantCoeff_pentagonalSeries R
  have hc4 := constantCoeff_expand_pentagonalSeries (R := R) 4 (NeZero.ne 4)
  have e6 : expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    (expand_mul_pentagonal R (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl).symm
  have e12 : expand 12 (NeZero.ne 12) (pentagonalSeries R) =
      expand 3 (NeZero.ne 3) (expand 4 (NeZero.ne 4) (pentagonalSeries R)) :=
    (expand_mul_pentagonal R (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl).symm
  have hexp : expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        invOfUnit (expand 3 (NeZero.ne 3) (pentagonalSeries R)) 1 *
        invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries R)) 1 =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        invOfUnit (pentagonalSeries R) 1 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) := by
    symm
    simp only [map_mul, map_pow, expand_invOfUnit _ hc1, expand_invOfUnit _ hc4]
    rw [← e6, ← e12]
  rw [signedDombosSeries_eq_invOfUnit_ramanujanPsi, hexp,
    dissect_expand_mul (NeZero.ne 3) (by decide), dissect_three_one_invOfUnit_ramanujanPsi]
  set f₁ : R⟦X⟧ := pentagonalSeries R
  set f₂ : R⟦X⟧ := expand 2 (NeZero.ne 2) f₁
  set f₄ : R⟦X⟧ := expand 4 (NeZero.ne 4) f₁
  set f₆ : R⟦X⟧ := expand 6 (NeZero.ne 6) f₁
  have u1 : f₁ * invOfUnit f₁ 1 = 1 := mul_invOfUnit _ 1 hc1
  have u2 : f₂ * invOfUnit f₂ 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_expand_pentagonalSeries 2 (NeZero.ne 2))
  rw [mul_neg, neg_inj]
  calc (f₂ ^ 2 * invOfUnit f₁ 1 * invOfUnit f₄ 1) *
        (f₁ ^ 3 * f₆ ^ 3 * invOfUnit f₂ 1 ^ 7)
      = (f₁ * invOfUnit f₁ 1) * (f₂ * invOfUnit f₂ 1) ^ 2 *
          (f₁ ^ 2 * f₆ ^ 3 * invOfUnit f₂ 1 ^ 5 * invOfUnit f₄ 1) := by ring
    _ = f₁ ^ 2 * f₆ ^ 3 * invOfUnit f₂ 1 ^ 5 * invOfUnit f₄ 1 := by rw [u1, u2]; ring

/-- Exact $6$-dissection component $\sum_{n=0}^{\infty} h(6n+4) X^n =
2 f_3^3 f_8^2 f_1^{-4} f_2^{-1} f_4^{-1}$ over any commutative ring `R`. -/
theorem dissect_six_four_signedDombosSeries (R : Type*) [CommRing R] :
    dissect 6 4 (signedDombosSeries R) =
      2 • (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
        invOfUnit (pentagonalSeries R) 1 ^ 4 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) := by
  have hc1 := constantCoeff_pentagonalSeries R
  have hc2 := constantCoeff_expand_pentagonalSeries (R := R) 2 (NeZero.ne 2)
  have e6 : expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) (pentagonalSeries R)) :=
    (expand_mul_pentagonal R (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl).symm
  have e4 : expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    (expand_mul_pentagonal R (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl).symm
  have hexp : expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 5 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 =
      expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        invOfUnit (pentagonalSeries R) 1 ^ 5 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1) := by
    symm
    simp only [map_mul, map_pow, expand_invOfUnit _ hc1, expand_invOfUnit _ hc2]
    rw [← e6, ← e4]
  have hsplit : pentagonalSeries R ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 5 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 =
      pentagonalSeries R ^ 2 * (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 5 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) := by ring
  rw [show dissect 6 4 (signedDombosSeries R) = dissect 2 1 (dissect 3 1 (signedDombosSeries R))
    from (dissect_dissect 2 1 3 1 _).symm, dissect_three_one_signedDombosSeries, dissect_neg,
    hsplit, hexp, dissect_mul_expand (NeZero.ne 2) (by decide),
    dissect_two_one_pentagonalSeries_sq_invOfUnit, neg_mul, neg_neg, smul_mul_assoc]
  congr 1
  set f₁ : R⟦X⟧ := pentagonalSeries R
  set f₂ : R⟦X⟧ := expand 2 (NeZero.ne 2) f₁
  set f₃ : R⟦X⟧ := expand 3 (NeZero.ne 3) f₁
  set f₄ : R⟦X⟧ := expand 4 (NeZero.ne 4) f₁
  set f₈ : R⟦X⟧ := expand 8 (NeZero.ne 8) f₁
  have u1 : f₁ * invOfUnit f₁ 1 = 1 := mul_invOfUnit _ 1 hc1
  calc f₁ * f₈ ^ 2 * invOfUnit f₄ 1 * (f₃ ^ 3 * invOfUnit f₁ 1 ^ 5 * invOfUnit f₂ 1)
      = (f₁ * invOfUnit f₁ 1) *
          (f₃ ^ 3 * f₈ ^ 2 * invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 * invOfUnit f₄ 1) := by ring
    _ = f₃ ^ 3 * f₈ ^ 2 * invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 * invOfUnit f₄ 1 := by
        rw [u1, one_mul]

/-- Because $6n + 4$ is even, the $(6, 4)$-dissections of `signedDombosSeries R` and
`dombosPartitionSeries R` agree over every commutative ring `R`. -/
theorem dissect_six_four_signedDombosSeries_eq (R : Type*) [CommRing R] :
    dissect 6 4 (signedDombosSeries R) = dissect 6 4 (dombosPartitionSeries R) := by
  ext n
  rw [coeff_dissect, coeff_dissect, coeff_signedDombosSeries, coeff_dombosPartitionSeries,
    signedDombosCount_even ⟨3 * n + 2, by ring⟩, Int.cast_natCast]

private lemma dissect_six_four_dombosPartitionSeries (R : Type*) [CommRing R] :
    dissect 6 4 (dombosPartitionSeries R) =
      2 • (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 2 *
        invOfUnit (pentagonalSeries R) 1 ^ 4 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1) := by
  rw [← dissect_six_four_signedDombosSeries_eq, dissect_six_four_signedDombosSeries]

/-! ### 3. Modulo-8 Dissections and Jacobi Cube Vanishing -/

private lemma eight_nsmul_eq_zero (w : (ZMod 8)⟦X⟧) : 8 • w = 0 := by
  rw [nsmul_eq_mul]
  have h8 : ((8 : ℕ) : (ZMod 8)⟦X⟧) = 0 := by
    rw [← map_natCast C, show ((8 : ℕ) : ZMod 8) = 0 from rfl, map_zero]
  rw [h8, zero_mul]

private lemma expand_two_sub_sq_eq_two_nsmul (g : (ZMod 8)⟦X⟧) :
    ∃ y : (ZMod 8)⟦X⟧, expand 2 (NeZero.ne 2) g - g ^ 2 = 2 • y := by
  let π : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmap : PowerSeries.map π (expand 2 (NeZero.ne 2) g - g ^ 2) = 0 := by
    rw [map_sub, map_expand, map_pow]
    have hcard : expand 2 (NeZero.ne 2) (PowerSeries.map π g) =
        PowerSeries.map π g ^ 2 := by
      have h := FiniteField.PowerSeries.expand_card (PowerSeries.map π g)
      simpa only [ZMod.card] using h
    rw [hcard, sub_self]
  let d : (ZMod 8)⟦X⟧ := expand 2 (NeZero.ne 2) g - g ^ 2
  refine ⟨PowerSeries.mk fun n ↦ (((d.coeff n).val / 2 : ℕ) : ZMod 8), ?_⟩
  ext n
  have hn : π (d.coeff n) = 0 := by rw [← coeff_map, hmap, map_zero]
  have hdvd : 2 ∣ (d.coeff n).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [π, ZMod.castHom_apply] using hn
  rw [map_nsmul, coeff_mk, nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd,
    ZMod.natCast_zmod_val]

private lemma expand_two_sq_sub_pow_four (g : (ZMod 8)⟦X⟧) :
    ∃ z : (ZMod 8)⟦X⟧, expand 2 (NeZero.ne 2) g ^ 2 = g ^ 4 + 4 • z := by
  obtain ⟨y, hy⟩ := expand_two_sub_sq_eq_two_nsmul g
  have heq : expand 2 (NeZero.ne 2) g = g ^ 2 + 2 • y := by
    have h := eq_add_of_sub_eq hy
    rwa [add_comm] at h
  refine ⟨g ^ 2 * y + y ^ 2, ?_⟩
  rw [heq]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma two_nsmul_expand_two_sq (g : (ZMod 8)⟦X⟧) :
    2 • expand 2 (NeZero.ne 2) g ^ 2 = 2 • g ^ 4 := by
  obtain ⟨z, hz⟩ := expand_two_sq_sub_pow_four g
  rw [hz, smul_add, ← mul_smul, show 2 * 4 = 8 by decide, eight_nsmul_eq_zero, add_zero]

private lemma expand_two_pow_four (g : (ZMod 8)⟦X⟧) :
    expand 2 (NeZero.ne 2) g ^ 4 = g ^ 8 := by
  obtain ⟨z, hz⟩ := expand_two_sq_sub_pow_four g
  have h4 : expand 2 (NeZero.ne 2) g ^ 4 = (g ^ 4 + 4 • z) ^ 2 := by
    rw [← hz]; ring
  rw [h4]
  have hexp : (g ^ 4 + 4 • z) ^ 2 = g ^ 8 + 8 • (g ^ 4 * z) + 8 • (2 • z ^ 2) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  rw [hexp, eight_nsmul_eq_zero, eight_nsmul_eq_zero, add_zero, add_zero]

private lemma dissect_three_one_expand_two {R : Type*} [CommRing R] (g : R⟦X⟧) :
    dissect 3 1 (expand 2 (NeZero.ne 2) g) = X * expand 2 (NeZero.ne 2) (dissect 3 2 g) := by
  ext n
  rw [coeff_dissect, ← pow_one (X : R⟦X⟧), coeff_X_pow_mul']
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ fun ⟨t, ht⟩ ↦ by omega]
    split_ifs with hk
    · rcases k with _ | k'
      · omega
      · exact (coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ fun ⟨t, ht⟩ ↦ by omega).symm
    · rfl
  · simp only [show 1 ≤ 2 * k + 1 by omega, ↓reduceIte,
      show 2 * k + 1 - 1 = 2 * k by omega, coeff_expand_mul, coeff_dissect]
    rw [show 3 * (2 * k + 1) + 1 = 2 * (3 * k + 2) by ring, coeff_expand_mul]

private lemma dissect_three_two_expand_two {R : Type*} [CommRing R] (g : R⟦X⟧) :
    dissect 3 2 (expand 2 (NeZero.ne 2) g) = expand 2 (NeZero.ne 2) (dissect 3 1 g) := by
  ext n
  rw [coeff_dissect]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [coeff_expand_mul, coeff_dissect, show 3 * (2 * k) + 2 = 2 * (3 * k + 1) by ring,
      coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ fun ⟨t, ht⟩ ↦ by omega]
    exact (coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ fun ⟨t, ht⟩ ↦ by omega).symm

private lemma dissect_six_four_signedDombosSeries_of_two_nsmul_eq {R : Type*} [CommRing R]
    (h2 : 2 • expand 2 (NeZero.ne 2)
        (expand 4 (NeZero.ne 4) (pentagonalSeries R) * pentagonalSeries R) ^ 2 =
      2 • (expand 4 (NeZero.ne 4) (pentagonalSeries R) * pentagonalSeries R) ^ 4) :
    dissect 6 4 (signedDombosSeries R) =
      2 • (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 3) := by
  have u1 : pentagonalSeries R * invOfUnit (pentagonalSeries R) 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_pentagonalSeries R)
  have u2 : expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_expand_pentagonalSeries 2 (NeZero.ne 2))
  have u4 : expand 4 (NeZero.ne 4) (pentagonalSeries R) *
      invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_expand_pentagonalSeries 4 (NeZero.ne 4))
  have hexp : expand 8 (NeZero.ne 8) (pentagonalSeries R) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2)
        (expand 4 (NeZero.ne 4) (pentagonalSeries R) * pentagonalSeries R) := by
    rw [map_mul, expand_mul_pentagonal R (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl]
  have hmid : 2 • (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        (expand 8 (NeZero.ne 8) (pentagonalSeries R) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2) =
      2 • (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        (expand 4 (NeZero.ne 4) (pentagonalSeries R) * pentagonalSeries R) ^ 4) := by
    rw [hexp, ← mul_smul_comm, h2, ← mul_smul_comm]
  have hmul := congrArg (· * (invOfUnit (pentagonalSeries R) 1 ^ 4 *
    invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 3 *
    invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries R)) 1)) hmid
  rw [smul_mul_assoc, smul_mul_assoc] at hmul
  rw [dissect_six_four_signedDombosSeries]
  set f₁ : R⟦X⟧ := pentagonalSeries R
  set f₂ : R⟦X⟧ := expand 2 (NeZero.ne 2) f₁
  set f₃ : R⟦X⟧ := expand 3 (NeZero.ne 3) f₁
  set f₄ : R⟦X⟧ := expand 4 (NeZero.ne 4) f₁
  set f₈ : R⟦X⟧ := expand 8 (NeZero.ne 8) f₁
  have hl : f₃ ^ 3 * (f₈ * f₂) ^ 2 *
        (invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 ^ 3 * invOfUnit f₄ 1) =
      f₃ ^ 3 * f₈ ^ 2 * invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 * invOfUnit f₄ 1 := by
    calc f₃ ^ 3 * (f₈ * f₂) ^ 2 *
          (invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 ^ 3 * invOfUnit f₄ 1)
        = f₃ ^ 3 * f₈ ^ 2 * invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 * invOfUnit f₄ 1 *
            (f₂ * invOfUnit f₂ 1) ^ 2 := by ring
      _ = f₃ ^ 3 * f₈ ^ 2 * invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 * invOfUnit f₄ 1 := by
          rw [u2]; ring
  have hr : f₃ ^ 3 * (f₄ * f₁) ^ 4 *
        (invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 ^ 3 * invOfUnit f₄ 1) =
      f₃ ^ 3 * f₄ ^ 3 * invOfUnit f₂ 1 ^ 3 := by
    calc f₃ ^ 3 * (f₄ * f₁) ^ 4 *
          (invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 ^ 3 * invOfUnit f₄ 1)
        = f₃ ^ 3 * f₄ ^ 3 * invOfUnit f₂ 1 ^ 3 *
            (f₁ * invOfUnit f₁ 1) ^ 4 * (f₄ * invOfUnit f₄ 1) := by ring
      _ = f₃ ^ 3 * f₄ ^ 3 * invOfUnit f₂ 1 ^ 3 := by rw [u1, u4]; ring
  have hml : f₃ ^ 3 * (f₈ * f₂) ^ 2 *
        (invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 ^ 3 * invOfUnit f₄ 1) =
      f₃ ^ 3 * f₈ ^ 2 * invOfUnit f₁ 1 ^ 4 * invOfUnit f₂ 1 * invOfUnit f₄ 1 := hl
  rw [← hml, ← hr]
  exact hmul

/-- Modulo-$8$ identity $\sum_{n=0}^{\infty} h(6n+4) X^n \equiv 2 f_3^3 f_4^3 f_2^{-3} \pmod{8}$. -/
theorem dissect_six_four_signedDombosSeries_zmod_eight :
    dissect 6 4 (signedDombosSeries (ZMod 8)) =
      2 • (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 8)) ^ 3 *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) 1 ^ 3) :=
  dissect_six_four_signedDombosSeries_of_two_nsmul_eq (two_nsmul_expand_two_sq _)

private lemma dissect_eighteen_ten_signedDombosSeries_of_eq {R : Type*} [CommRing R]
    (h64 : dissect 6 4 (signedDombosSeries R) =
      2 • (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 3))
    (h8 : ∀ w : R⟦X⟧, 8 • w = 0) :
    dissect 18 10 (signedDombosSeries R) =
      4 • (X * pentagonalSeries R ^ 3 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 7) := by
  have hc1 := constantCoeff_pentagonalSeries R
  have e4 : expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    (expand_mul_pentagonal R (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl).symm
  have e6 : expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) (pentagonalSeries R)) :=
    (expand_mul_pentagonal R (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl).symm
  have e12 : expand 12 (NeZero.ne 12) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
    (expand_mul_pentagonal R (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl).symm
  have hf3 : expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 =
      expand 3 (NeZero.ne 3) (pentagonalSeries R ^ 3) := by rw [map_pow]
  have hf42 : expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 3 =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        invOfUnit (pentagonalSeries R) 1 ^ 3) := by
    symm
    simp only [map_mul, map_pow, expand_invOfUnit _ hc1]
    rw [← e4]
  have hassoc : expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 3 =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
          invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 3) := by ring
  rw [show dissect 18 10 (signedDombosSeries R) =
      dissect 3 1 (dissect 6 4 (signedDombosSeries R)) from (dissect_dissect 3 1 6 4 _).symm,
    h64, dissect_nsmul, hassoc, hf3, dissect_expand_mul (NeZero.ne 3) (by decide), hf42,
    dissect_three_one_expand_two,
    dissect_three_two_expand_two_cube_mul_inv_pentagonalSeries_cube, map_nsmul]
  simp only [map_mul, map_pow, expand_invOfUnit _ hc1]
  rw [← e4, ← e6, ← e12, mul_smul_comm, mul_smul_comm, ← mul_smul,
    show 2 * 6 = 8 + 4 by decide, add_smul, h8, zero_add]
  congr 1; ring

/-- Modulo-$8$ identity
$\sum_{n=0}^{\infty} h(18n+10) X^n \equiv 4 X f_1^3 f_4^3 f_6^2 f_{12}^2 f_2^{-7} \pmod{8}$. -/
theorem dissect_eighteen_ten_signedDombosSeries_zmod_eight :
    dissect 18 10 (signedDombosSeries (ZMod 8)) =
      4 • (X * pentagonalSeries (ZMod 8) ^ 3 *
        expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8)) ^ 3 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 2 *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) ^ 2 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) 1 ^ 7) :=
  dissect_eighteen_ten_signedDombosSeries_of_eq
    dissect_six_four_signedDombosSeries_zmod_eight eight_nsmul_eq_zero

private lemma dissect_eighteen_sixteen_signedDombosSeries_of_eq {R : Type*} [CommRing R]
    (h64 : dissect 6 4 (signedDombosSeries R) =
      2 • (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 3))
    (h48 : expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 8) :
    dissect 18 16 (signedDombosSeries R) =
      6 • (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
        invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries R)) 1 *
        jacobiCubeSeries R) := by
  have hc1 := constantCoeff_pentagonalSeries R
  have hc6 := constantCoeff_expand_pentagonalSeries (R := R) 6 (NeZero.ne 6)
  have u2 : expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 = 1 :=
    mul_invOfUnit _ 1 (constantCoeff_expand_pentagonalSeries 2 (NeZero.ne 2))
  have e4 : expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
    (expand_mul_pentagonal R (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl).symm
  have e6 : expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 3 (NeZero.ne 3) (pentagonalSeries R)) :=
    (expand_mul_pentagonal R (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl).symm
  have e12 : expand 12 (NeZero.ne 12) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (expand 6 (NeZero.ne 6) (pentagonalSeries R)) :=
    (expand_mul_pentagonal R (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl).symm
  have hf3 : expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 =
      expand 3 (NeZero.ne 3) (pentagonalSeries R ^ 3) := by rw [map_pow]
  have hf42 : expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 3 =
      expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        invOfUnit (pentagonalSeries R) 1 ^ 3) := by
    symm
    simp only [map_mul, map_pow, expand_invOfUnit _ hc1]
    rw [← e4]
  have hassoc : expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
        invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 3 =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3 *
          invOfUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R)) 1 ^ 3) := by ring
  rw [show dissect 18 16 (signedDombosSeries R) =
      dissect 3 2 (dissect 6 4 (signedDombosSeries R)) from (dissect_dissect 3 2 6 4 _).symm,
    h64, dissect_nsmul, hassoc, hf3, dissect_expand_mul (NeZero.ne 3) (by decide), hf42,
    dissect_three_two_expand_two,
    dissect_three_one_expand_two_cube_mul_inv_pentagonalSeries_cube, map_nsmul]
  simp only [map_mul, map_pow, expand_invOfUnit _ hc1, expand_invOfUnit _ hc6]
  rw [← e4, ← e6, ← e12, mul_smul_comm, ← mul_smul, show 2 * 3 = 6 by decide]
  congr 1
  set f₁ : R⟦X⟧ := pentagonalSeries R
  set f₂ : R⟦X⟧ := expand 2 (NeZero.ne 2) f₁
  set f₄ : R⟦X⟧ := expand 4 (NeZero.ne 4) f₁
  set f₆ : R⟦X⟧ := expand 6 (NeZero.ne 6) f₁
  set f₁₂ : R⟦X⟧ := expand 12 (NeZero.ne 12) f₁
  calc f₁ ^ 3 * (f₄ ^ 4 * f₆ ^ 5 * invOfUnit f₂ 1 ^ 8 * invOfUnit f₁₂ 1)
      = f₆ ^ 5 * invOfUnit f₁₂ 1 * f₁ ^ 3 * (f₄ ^ 4 * invOfUnit f₂ 1 ^ 8) := by ring
    _ = f₆ ^ 5 * invOfUnit f₁₂ 1 * f₁ ^ 3 * (f₂ * invOfUnit f₂ 1) ^ 8 := by rw [h48]; ring
    _ = f₆ ^ 5 * invOfUnit f₁₂ 1 * jacobiCubeSeries R := by
        rw [u2, one_pow, mul_one, ← pentagonalSeries_cube_eq_jacobiCubeSeries R]

/-- Modulo-$8$ identity
$\sum_{n=0}^{\infty} h(18n+16) X^n \equiv 6 f_6^5 f_{12}^{-1} \mathrm{jacobiCubeSeries} \pmod{8}$.
-/
theorem dissect_eighteen_sixteen_signedDombosSeries_zmod_eight :
    dissect 18 16 (signedDombosSeries (ZMod 8)) =
      6 • (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 5 *
        invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8))) 1 *
        jacobiCubeSeries (ZMod 8)) := by
  refine dissect_eighteen_sixteen_signedDombosSeries_of_eq
    dissect_six_four_signedDombosSeries_zmod_eight ?_
  rw [← expand_mul_pentagonal (ZMod 8) (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl]
  exact expand_two_pow_four _

/-- The $(3, 2)$-dissection component of `PowerSeries.jacobiCubeSeries R` vanishes identically
since $k(k+1)/2 \not\equiv 2 \pmod{3}$ for all $k \in \mathbb{N}$. -/
theorem dissect_three_two_jacobiCubeSeries (R : Type*) [CommRing R] :
    dissect 3 2 (jacobiCubeSeries R) = 0 := by
  ext n
  rw [coeff_dissect, map_zero]
  refine coeff_jacobiCubeSeries_eq_zero R fun k hk ↦ ?_
  have ht : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  have hmul : k * (k + 1) = 6 * n + 4 := by rw [← ht, hk]; ring
  have hmod := congrArg (· % 3) hmul
  rw [Nat.mul_mod, Nat.add_mod k 1 3] at hmod
  have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h3 with hmodk | hmodk | hmodk <;> rw [hmodk] at hmod <;> omega

/-- Complete modulo-$8$ vanishing of the $(54, 52)$-dissection component of
`Nat.Partition.signedDombosSeries (ZMod 8)`. -/
theorem dissect_fifty_four_fifty_two_signedDombosSeries_zmod_eight :
    dissect 54 52 (signedDombosSeries (ZMod 8)) = 0 := by
  have hc4 := constantCoeff_expand_pentagonalSeries (R := ZMod 8) 4 (NeZero.ne 4)
  have e6 : expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8))) :=
    (expand_mul_pentagonal (ZMod 8) (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl).symm
  have e12 : expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8)) =
      expand 3 (NeZero.ne 3) (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8))) :=
    (expand_mul_pentagonal (ZMod 8) (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl).symm
  have hexp : expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 8)) ^ 5 *
        invOfUnit (expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 8))) 1 =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 8)) ^ 5 *
        invOfUnit (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 8))) 1) := by
    symm
    simp only [map_mul, map_pow, expand_invOfUnit _ hc4]
    rw [← e6, ← e12]
  rw [show dissect 54 52 (signedDombosSeries (ZMod 8)) =
      dissect 3 2 (dissect 18 16 (signedDombosSeries (ZMod 8))) from
        (dissect_dissect 3 2 18 16 _).symm,
    dissect_eighteen_sixteen_signedDombosSeries_zmod_eight, dissect_nsmul, hexp,
    dissect_expand_mul (NeZero.ne 3) (by decide), dissect_three_two_jacobiCubeSeries,
    mul_zero, smul_zero]

/-! ### 4. Congruences Modulo 2, 4, and 8 and Sharpness Witnesses -/

/-- Divisibility congruence $2 \mid dp(6n+4)$ for every $n \in \mathbb{N}$. -/
theorem two_dvd_dombosPartitionCount_six_mul_add_four (n : ℕ) :
    2 ∣ dombosPartitionCount (6 * n + 4) := by
  have hc := congrArg (PowerSeries.coeff n) (dissect_six_four_dombosPartitionSeries ℤ)
  rw [coeff_dissect, coeff_dombosPartitionSeries, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at hc
  have hdvd : (2 : ℤ) ∣ (dombosPartitionCount (6 * n + 4) : ℤ) := ⟨_, hc⟩
  exact Int.natCast_dvd_natCast.mp hdvd

/-- Congruence $dp(6n+4) \equiv 0 \pmod{2}$ for every $n \in \mathbb{N}$. -/
theorem dombosPartitionCount_six_mul_add_four_modEq_zero (n : ℕ) :
    dombosPartitionCount (6 * n + 4) ≡ 0 [MOD 2] :=
  Nat.modEq_zero_iff_dvd.mpr (two_dvd_dombosPartitionCount_six_mul_add_four n)

/-- Divisibility congruence $4 \mid dp(18n+10)$ for every $n \in \mathbb{N}$. -/
theorem four_dvd_dombosPartitionCount_eighteen_mul_add_ten (n : ℕ) :
    4 ∣ dombosPartitionCount (18 * n + 10) := by
  have hc := congrArg (PowerSeries.coeff n) dissect_eighteen_ten_signedDombosSeries_zmod_eight
  rw [coeff_dissect, coeff_signedDombosSeries, signedDombosCount_even ⟨9 * n + 5, by ring⟩,
    Int.cast_natCast, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at hc
  let π : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4)
  have h4 : (dombosPartitionCount (18 * n + 10) : ZMod 4) = 0 := by
    have hp := congrArg π hc
    rw [map_natCast, map_mul, show π (4 : ZMod 8) = 0 from rfl, zero_mul] at hp
    exact hp
  exact (ZMod.natCast_eq_zero_iff _ 4).mp h4

/-- Congruence $dp(18n+10) \equiv 0 \pmod{4}$ for every $n \in \mathbb{N}$. -/
theorem dombosPartitionCount_eighteen_mul_add_ten_modEq_zero (n : ℕ) :
    dombosPartitionCount (18 * n + 10) ≡ 0 [MOD 4] :=
  Nat.modEq_zero_iff_dvd.mpr (four_dvd_dombosPartitionCount_eighteen_mul_add_ten n)

/-- Divisibility congruence $8 \mid dp(54n+52)$ for every $n \in \mathbb{N}$. -/
theorem eight_dvd_dombosPartitionCount_fifty_four_mul_add_fifty_two (n : ℕ) :
    8 ∣ dombosPartitionCount (54 * n + 52) := by
  have hc := congrArg (PowerSeries.coeff n)
    dissect_fifty_four_fifty_two_signedDombosSeries_zmod_eight
  rw [coeff_dissect, coeff_signedDombosSeries, signedDombosCount_even ⟨27 * n + 26, by ring⟩,
    Int.cast_natCast, map_zero] at hc
  exact (ZMod.natCast_eq_zero_iff _ 8).mp hc

/-- Congruence $dp(54n+52) \equiv 0 \pmod{8}$ for every $n \in \mathbb{N}$. -/
theorem dombosPartitionCount_fifty_four_mul_add_fifty_two_modEq_zero (n : ℕ) :
    dombosPartitionCount (54 * n + 52) ≡ 0 [MOD 8] :=
  Nat.modEq_zero_iff_dvd.mpr
    (eight_dvd_dombosPartitionCount_fifty_four_mul_add_fifty_two n)

/-- Modulo $2$, $4$, and $8$ congruences for Dombos's partition function: for all
$n \in \mathbb{N}$, $dp(6n+4) \equiv 0 \pmod{2}$, $dp(18n+10) \equiv 0 \pmod{4}$, and
$dp(54n+52) \equiv 0 \pmod{8}$. -/
theorem dombosPartitionCount_mod_two_four_eight_congruences (n : ℕ) :
    dombosPartitionCount (6 * n + 4) ≡ 0 [MOD 2] ∧
      dombosPartitionCount (18 * n + 10) ≡ 0 [MOD 4] ∧
      dombosPartitionCount (54 * n + 52) ≡ 0 [MOD 8] :=
  ⟨dombosPartitionCount_six_mul_add_four_modEq_zero n,
   dombosPartitionCount_eighteen_mul_add_ten_modEq_zero n,
   dombosPartitionCount_fifty_four_mul_add_fifty_two_modEq_zero n⟩

/-- Sharpness witness: $dp(4) = 2$ shows that $dp(6n+4)$ is not identically divisible by $4$. -/
theorem not_four_dvd_dombosPartitionCount_four : ¬ 4 ∣ dombosPartitionCount 4 := by
  rw [dombosPartitionCount_four]; decide

/-- Sharpness witness: $dp(16) = 30$ shows that $dp(18n+16)$ is not identically divisible by $8$
(unlike $dp(54n+52)$). -/
theorem not_eight_dvd_dombosPartitionCount_sixteen : ¬ 8 ∣ dombosPartitionCount 16 := by
  rw [dombosPartitionCount_sixteen]; decide

end Papers.arxiv_2606_17440
