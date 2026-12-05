module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Peyrière, "Fast tensor transforms
   and ring-valued orthogonal matrices: an application to cryptography", arXiv:2609.14782,
   https://arxiv.org/abs/2609.14782. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14782.OrthogonalCompletion

import TauCeti.Data.ZMod.Two
import TauCeti.Data.ZMod.Units

/-!
# Orthogonal Matrices over `ZMod 256` and Admissible Byte Counts

Formalization of Section 3.2.1 ("The case $\ring = \mathbb{Z}/256\mathbb{Z}$", `\label{octets}`,
lines 301–333) from Jacques Peyrière, *Fast Tensor Transforms and Ring-Valued Orthogonal
Matrices: An Application to Cryptography*
(`tensors_cryptosystem.tex`), together with the analysis of
`\eqref{general}` (Remark `\ref{iter}` and Implementation Example 2, lines 256–270, 453–458)
over `ZMod 256` and the enumeration of admissible byte vectors.

A vector `b : Fin m → ZMod 256` is admissible when `∑ j, (b j).val ^ 2 ≡ 1 [MOD 4]`
(`Matrix.IsAdmissibleByteVec`). Then the rational stereographic coordinates `\eqref{stereo}` reduce
to fractions with odd denominators and an even first numerator, projecting unambiguously to
`ZMod 256` (`Matrix.byteStereoA0`, `Matrix.byteStereoVec`). Since `byteStereoA0 b` is even and
`byteStereoDen b` is odd, `1 + ε * byteStereoA0 b` is a unit for both `ε = ±1`, giving two
distinct orthogonal matrices `Matrix.byteOrthogonalMatrix b ε` per admissible vector. We also
prove the closed-form binomial formula for `ν(q)`, all twelve values for `2 ≤ q ≤ 13`, the
properties of `E_m(j)` and `N_m(x)`, and the resolution of both errata below.

## Main declarations

* `Matrix.IsAdmissibleByteVec`, `Matrix.isAdmissibleByteVec_iff_zmod_sum_sq_mod_four`,
  `Matrix.isAdmissibleByteVec_fin_zero`: admissibility predicate `(∑ j, (b j).val ^ 2) % 4 = 1`.
* `Matrix.stereoA0Rat`, `Matrix.stereoCoordRat`, `Matrix.ratOddDenToZMod256`,
  `Matrix.odd_den_and_even_num_stereoA0Rat`, `Matrix.odd_den_stereoCoordRat`: reduced rational
  stereographic formulas and odd-denominator / even-numerator properties.
* `Matrix.byteStereoDen`, `Matrix.byteStereoA0`, `Matrix.byteStereoVec`,
  `Matrix.ratOddDenToZMod256_stereoA0Rat`, `Matrix.ratOddDenToZMod256_stereoCoordRat`:
  byte stereographic coordinates in `ZMod 256` and agreement with rational reductions.
* `Matrix.isUnit_byteStereoDen`, `Matrix.two_mul_exists_byteStereoA0`,
  `Matrix.not_isUnit_byteStereoA0`, `Matrix.isUnit_one_add_mul_byteStereoA0`,
  `Matrix.byteStereoA0_sq_add_dotProduct_byteStereoVec`, `Matrix.one_add_byteStereoA0_eq_inv_den`:
  unit, parity, and unit-sphere identities in `ZMod 256`.
* `Matrix.byteOrthogonalMatrix`, `Matrix.byteOrthogonalMatrix_mem_orthogonalGroup`,
  `Matrix.iteratedByteOrthogonalMatrix_mem_orthogonalGroup`, `Matrix.byteStereo_injective`,
  `Matrix.byteOrthogonalMatrix_injective`: orthogonal completions and two-to-one injectivity.
* `Matrix.det_byteCompletionBlock_eq_byteStereoA0`, `Matrix.not_isUnit_byteCompletionBlock`,
  `Matrix.bEx2`, `Matrix.generalCompletion_bEx2_not_mem_orthogonalGroup`: non-invertibility of `A₁`
  and counterexample to `\eqref{general}` over `ZMod 256`.
* `Matrix.admissibleByteVecs`, `Matrix.admissibleByteCount`,
  `Matrix.admissibleByteCount_succ_eq_sum_choose`, `Matrix.admissibleByteCount_two` through
  `Matrix.admissibleByteCount_thirteen`: exact enumeration `ν(q)` via binomial sums.
* `Matrix.byteSumSqValues`, `Matrix.byteSumSqWays`, `Matrix.add_mem_byteSumSqValues`,
  `Matrix.byteSumSqWays_succ`, `Matrix.admissibleByteCount_succ_eq_sum_byteSumSqWays`,
  `Matrix.byteSumSqWays_one_one`, `Matrix.admissibleByteCount_two_ne_ways_one_one`: sets `E_m(j)`,
  multiplicities `N_m(x)`, convolution recurrence, and `ν(q)` vs. `N_{q-1}(1)`.

## Source correspondence

* Section 3.2.1 (`\label{octets}`, lines 301–333): `Matrix.IsAdmissibleByteVec` through
  `Matrix.admissibleByteCount_two_ne_ways_one_one`.
* Remark `\ref{iter}` (lines 266–270) and Implementation Example 2 (lines 453–458) over
  `ZMod 256`: `Matrix.det_byteCompletionBlock_eq_byteStereoA0` through
  `Matrix.iteratedCompletion_bEx2_mem_orthogonalGroup`.

-/

@[expose] public section

namespace Papers.arxiv_2609_14782

open Matrix

section Admissible

/-- A byte vector `b : Fin m → ZMod 256` is admissible when the sum of squares of its canonical
representatives `(b j).val` is congruent to `1` modulo `4`. -/
def IsAdmissibleByteVec {m : ℕ} (b : Fin m → ZMod 256) : Prop :=
  (∑ j : Fin m, (b j).val ^ 2) % 4 = 1

/-- Definitional expansion of `Matrix.IsAdmissibleByteVec`. -/
theorem isAdmissibleByteVec_def {m : ℕ} (b : Fin m → ZMod 256) :
    IsAdmissibleByteVec b = ((∑ j : Fin m, (b j).val ^ 2) % 4 = 1) :=
  rfl

@[simp, grind =]
theorem isAdmissibleByteVec_iff {m : ℕ} (b : Fin m → ZMod 256) :
    IsAdmissibleByteVec b ↔ (∑ j : Fin m, (b j).val ^ 2) % 4 = 1 :=
  Iff.rfl

/-- Decidability of `Matrix.IsAdmissibleByteVec`. -/
instance instDecidablePredIsAdmissibleByteVec {m : ℕ} :
    DecidablePred (IsAdmissibleByteVec (m := m)) :=
  fun b ↦ decidable_of_iff ((∑ j : Fin m, (b j).val ^ 2) % 4 = 1) (isAdmissibleByteVec_iff b).symm

/-- Admissibility of `b : Fin m → ZMod 256` is equivalent to `(∑ j, b j ^ 2).val % 4 = 1`
because `4 ∣ 256`. -/
theorem isAdmissibleByteVec_iff_zmod_sum_sq_mod_four {m : ℕ} (b : Fin m → ZMod 256) :
    IsAdmissibleByteVec b ↔ (∑ j : Fin m, b j ^ 2).val % 4 = 1 := by
  have hsum : ∑ j : Fin m, b j ^ 2 = ((∑ j : Fin m, (b j).val ^ 2 : ℕ) : ZMod 256) := by
    push_cast; exact Finset.sum_congr rfl fun j _ ↦ by rw [ZMod.natCast_zmod_val]
  rw [isAdmissibleByteVec_iff, hsum, ZMod.val_natCast,
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 256)]

/-- No length-`0` byte vector is admissible, since the empty sum of squares is `0`. -/
theorem isAdmissibleByteVec_fin_zero : ∀ b : Fin 0 → ZMod 256, ¬ IsAdmissibleByteVec b := by
  intro b hb; rw [isAdmissibleByteVec_iff] at hb; simp at hb

end Admissible

section RationalStereographic

/-- First coordinate `(1 - ∑ y_j^2) / (1 + ∑ y_j^2)` of the rational stereographic projection
associated to natural lifts `y : Fin m → ℕ`. -/
def stereoA0Rat {m : ℕ} (y : Fin m → ℕ) : ℚ :=
  (1 - (∑ j, y j ^ 2 : ℚ)) / (1 + (∑ j, y j ^ 2 : ℚ))

/-- Definitional expansion of `Matrix.stereoA0Rat`. -/
theorem stereoA0Rat_def {m : ℕ} (y : Fin m → ℕ) :
    stereoA0Rat y = (1 - (∑ j, y j ^ 2 : ℚ)) / (1 + (∑ j, y j ^ 2 : ℚ)) :=
  rfl

/-- Remaining coordinates `(2 * y_k) / (1 + ∑ y_j^2)` of the rational stereographic projection
associated to natural lifts `y : Fin m → ℕ`. -/
def stereoCoordRat {m : ℕ} (y : Fin m → ℕ) (k : Fin m) : ℚ :=
  (2 * (y k : ℚ)) / (1 + (∑ j, y j ^ 2 : ℚ))

/-- Definitional expansion of `Matrix.stereoCoordRat`. -/
theorem stereoCoordRat_def {m : ℕ} (y : Fin m → ℕ) (k : Fin m) :
    stereoCoordRat y k = (2 * (y k : ℚ)) / (1 + (∑ j, y j ^ 2 : ℚ)) :=
  rfl

/-- Reduction of a rational number `r` to `ZMod 256` as
`(r.num : ZMod 256) * (r.den : ZMod 256)⁻¹`, giving its modular value when `r.den` is odd. -/
def ratOddDenToZMod256 (r : ℚ) : ZMod 256 :=
  (r.num : ZMod 256) * (r.den : ZMod 256)⁻¹

/-- Definitional expansion of `Matrix.ratOddDenToZMod256`. -/
theorem ratOddDenToZMod256_def (r : ℚ) :
    ratOddDenToZMod256 r = (r.num : ZMod 256) * (r.den : ZMod 256)⁻¹ :=
  rfl

private lemma odd_zmod256_isUnit {d : ℕ} (hd : Odd d) : IsUnit (d : ZMod 256) := by
  have hdInt : Odd (d : ℤ) := by
    rcases hd with ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩
  simpa only [show 2 ^ 8 = 256 by norm_num, Int.cast_natCast] using
    ZMod.isUnit_intCast_two_pow_of_odd 8 hdInt

private lemma rat_cross_mul_of_eq_div {r : ℚ} {a : ℤ} {d : ℕ} (hd0 : d ≠ 0)
    (hr : r = (a : ℚ) / (d : ℚ)) :
    r.num * (d : ℤ) = a * (r.den : ℤ) := by
  have hq : (r.num : ℚ) / (r.den : ℚ) = (a : ℚ) / (d : ℚ) := by rw [Rat.num_div_den, hr]
  have hmul : (r.num : ℚ) * (d : ℚ) = (a : ℚ) * (r.den : ℚ) :=
    (div_eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz) (Nat.cast_ne_zero.mpr hd0)).mp hq
  exact Rat.intCast_injective (by push_cast; exact hmul)

private lemma odd_den_of_rat_eq_div {r : ℚ} {a : ℤ} {d : ℕ} (hd : Odd d)
    (hr : r = (a : ℚ) / (d : ℚ)) : Odd r.den := by
  have habs : r.num.natAbs * d = a.natAbs * r.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
      congrArg Int.natAbs (rat_cross_mul_of_eq_div hd.pos.ne' hr)
  exact hd.of_dvd_nat (r.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by linarith⟩)

private lemma ratOddDenToZMod256_eq_of_eq_div {r : ℚ} {a : ℤ} {d : ℕ} (hd : Odd d)
    (hr : r = (a : ℚ) / (d : ℚ)) :
    ratOddDenToZMod256 r = (a : ZMod 256) * (d : ZMod 256)⁻¹ := by
  have hrden : Odd r.den := odd_den_of_rat_eq_div hd hr
  have hcast : (r.num : ZMod 256) * (d : ZMod 256) = (a : ZMod 256) * (r.den : ZMod 256) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using
      congrArg (fun z : ℤ ↦ (z : ZMod 256)) (rat_cross_mul_of_eq_div hd.pos.ne' hr)
  have hinv : ∀ {n : ℕ}, Odd n → (n : ZMod 256) * (n : ZMod 256)⁻¹ = 1 := fun hn ↦ by
    have hu := odd_zmod256_isUnit hn
    rw [← ringInverse_zmod_eq_inv_of_isUnit hu]; exact Ring.mul_inverse_cancel _ hu
  calc
    ratOddDenToZMod256 r
      = ((r.num : ZMod 256) * (d : ZMod 256)) * ((d : ZMod 256)⁻¹ * (r.den : ZMod 256)⁻¹) := by
          conv_lhs => rw [ratOddDenToZMod256_def, ← mul_one (r.num : ZMod 256), ← hinv hd]
          ring
    _ = (a : ZMod 256) * ((r.den : ZMod 256) * (r.den : ZMod 256)⁻¹) * (d : ZMod 256)⁻¹ := by
          rw [hcast]; ring
    _ = (a : ZMod 256) * (d : ZMod 256)⁻¹ := by rw [hinv hrden, mul_one]

private lemma stereoA0Rat_eq_div {m : ℕ} (y : Fin m → ℕ)
    (hy : (∑ j, y j ^ 2) % 4 = 1) :
    stereoA0Rat y =
      (((1 - ((∑ j, y j ^ 2 : ℕ) : ℤ)) / 2 : ℤ) : ℚ) /
        (((1 + ∑ j, y j ^ 2) / 2 : ℕ) : ℚ) := by
  have hD : 1 + ∑ j, y j ^ 2 = 2 * ((1 + ∑ j, y j ^ 2) / 2) := by omega
  have hN : 1 - ((∑ j, y j ^ 2 : ℕ) : ℤ) = 2 * ((1 - ((∑ j, y j ^ 2 : ℕ) : ℤ)) / 2) := by omega
  have hDne : (((1 + ∑ j, y j ^ 2) / 2 : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hcastS : (∑ j, y j ^ 2 : ℚ) = ((∑ j, y j ^ 2 : ℕ) : ℚ) := by push_cast; rfl
  have h1p : (1 : ℚ) + ((∑ j, y j ^ 2 : ℕ) : ℚ) =
      2 * (((1 + ∑ j, y j ^ 2) / 2 : ℕ) : ℚ) := by exact_mod_cast hD
  have h1m : (1 : ℚ) - ((∑ j, y j ^ 2 : ℕ) : ℚ) =
      2 * (((1 - ((∑ j, y j ^ 2 : ℕ) : ℤ)) / 2 : ℤ) : ℚ) := by exact_mod_cast hN
  rw [stereoA0Rat_def, hcastS, h1m, h1p]
  field_simp [hDne]

private lemma stereoCoordRat_eq_div {m : ℕ} (y : Fin m → ℕ)
    (hy : (∑ j, y j ^ 2) % 4 = 1) (k : Fin m) :
    stereoCoordRat y k = ((y k : ℤ) : ℚ) / (((1 + ∑ j, y j ^ 2) / 2 : ℕ) : ℚ) := by
  have hD : 1 + ∑ j, y j ^ 2 = 2 * ((1 + ∑ j, y j ^ 2) / 2) := by omega
  have hDne : (((1 + ∑ j, y j ^ 2) / 2 : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hcastS : (∑ j, y j ^ 2 : ℚ) = ((∑ j, y j ^ 2 : ℕ) : ℚ) := by push_cast; rfl
  have h1p : (1 : ℚ) + ((∑ j, y j ^ 2 : ℕ) : ℚ) =
      2 * (((1 + ∑ j, y j ^ 2) / 2 : ℕ) : ℚ) := by exact_mod_cast hD
  rw [stereoCoordRat_def, hcastS, h1p]
  simp only [Int.cast_natCast]
  field_simp [hDne]

/-- For any natural vector `y` with `∑ j, y j ^ 2 ≡ 1 [MOD 4]`, the reduced fraction
`stereoA0Rat y` has odd denominator and even numerator. -/
theorem odd_den_and_even_num_stereoA0Rat {m : ℕ} {y : Fin m → ℕ}
    (hy : (∑ j, y j ^ 2) % 4 = 1) :
    Odd (stereoA0Rat y).den ∧ Even (stereoA0Rat y).num := by
  let S : ℕ := ∑ j, y j ^ 2
  let D : ℕ := (1 + S) / 2
  let N : ℤ := (1 - (S : ℤ)) / 2
  have hDodd : Odd D := ⟨S / 4, by dsimp [D, S]; omega⟩
  have hNeven : Even N := ⟨-(S / 4 : ℕ), by dsimp [N, S]; omega⟩
  have hr : stereoA0Rat y = (N : ℚ) / (D : ℚ) := stereoA0Rat_eq_div y hy
  refine ⟨odd_den_of_rat_eq_div hDodd hr, ?_⟩
  have hprod_even : Even ((stereoA0Rat y).num * (D : ℤ)) := by
    rw [rat_cross_mul_of_eq_div hDodd.pos.ne' hr]; exact hNeven.mul_right _
  have hDint_odd : Odd (D : ℤ) := by rcases hDodd with ⟨k, hk⟩; exact ⟨k, by exact_mod_cast hk⟩
  exact (Int.even_mul.mp hprod_even).resolve_right (Int.not_even_iff_odd.mpr hDint_odd)

/-- For any natural vector `y` with `∑ j, y j ^ 2 ≡ 1 [MOD 4]`, the reduced fraction
`stereoCoordRat y k` has odd denominator. -/
theorem odd_den_stereoCoordRat {m : ℕ} {y : Fin m → ℕ}
    (hy : (∑ j, y j ^ 2) % 4 = 1) (k : Fin m) :
    Odd (stereoCoordRat y k).den :=
  odd_den_of_rat_eq_div ⟨(∑ j, y j ^ 2) / 4, by omega⟩ (stereoCoordRat_eq_div y hy k)

/-- Reduced denominator `((1 + ∑ j, (b j).val ^ 2) / 2 : ZMod 256)` of the byte stereographic
parametrization. -/
def byteStereoDen {m : ℕ} (b : Fin m → ZMod 256) : ZMod 256 :=
  (((1 + ∑ j, (b j).val ^ 2) / 2 : ℕ) : ZMod 256)

/-- Definitional expansion of `Matrix.byteStereoDen`. -/
theorem byteStereoDen_def {m : ℕ} (b : Fin m → ZMod 256) :
    byteStereoDen b = (((1 + ∑ j, (b j).val ^ 2) / 2 : ℕ) : ZMod 256) :=
  rfl

/-- First coordinate `a₀ = ((1 - ∑ j, (b j).val ^ 2) / 2) * (byteStereoDen b)⁻¹` of the byte
stereographic parametrization in `ZMod 256`. -/
def byteStereoA0 {m : ℕ} (b : Fin m → ZMod 256) : ZMod 256 :=
  (((1 - (∑ j, (b j).val ^ 2 : ℤ)) / 2 : ℤ) : ZMod 256) * (byteStereoDen b)⁻¹

/-- Definitional expansion of `Matrix.byteStereoA0`. -/
theorem byteStereoA0_def {m : ℕ} (b : Fin m → ZMod 256) :
    byteStereoA0 b =
      (((1 - (∑ j, (b j).val ^ 2 : ℤ)) / 2 : ℤ) : ZMod 256) * (byteStereoDen b)⁻¹ :=
  rfl

/-- Remaining coordinates `L k = b k * (byteStereoDen b)⁻¹` of the byte stereographic
parametrization in `ZMod 256`. -/
def byteStereoVec {m : ℕ} (b : Fin m → ZMod 256) : Fin m → ZMod 256 :=
  fun k ↦ b k * (byteStereoDen b)⁻¹

/-- Definitional expansion of `Matrix.byteStereoVec`. -/
theorem byteStereoVec_def {m : ℕ} (b : Fin m → ZMod 256) :
    byteStereoVec b = fun k ↦ b k * (byteStereoDen b)⁻¹ :=
  rfl

@[simp, grind =]
theorem byteStereoVec_apply {m : ℕ} (b : Fin m → ZMod 256) (k : Fin m) :
    byteStereoVec b k = b k * (byteStereoDen b)⁻¹ :=
  rfl

private lemma sum_sq_lift_eq_add_mul_512 {m : ℕ} {y : Fin m → ℕ} {b : Fin m → ZMod 256}
    (hb : ∀ j, (y j : ZMod 256) = b j) :
    ∃ K : ℕ, ∑ j, y j ^ 2 = (∑ j, (b j).val ^ 2) + 512 * K := by
  have hterm : ∀ j : Fin m, ∃ k : ℕ, y j ^ 2 = (b j).val ^ 2 + 512 * k := by
    intro j
    have hmod : y j % 256 = (b j).val := by
      rw [← ZMod.val_natCast (n := 256) (y j), hb j]
    let q : ℕ := y j / 256
    refine ⟨128 * q ^ 2 + q * (b j).val, ?_⟩
    rw [show y j = 256 * q + (b j).val by omega]; ring
  choose k hk using hterm
  refine ⟨∑ j : Fin m, k j, ?_⟩
  calc ∑ j : Fin m, y j ^ 2 = ∑ j : Fin m, ((b j).val ^ 2 + 512 * k j) :=
        Finset.sum_congr rfl fun j _ ↦ hk j
    _ = (∑ j : Fin m, (b j).val ^ 2) + 512 * ∑ j : Fin m, k j := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]

private lemma lift_sum_sq_data {m : ℕ} {y : Fin m → ℕ} {b : Fin m → ZMod 256}
    (hb : ∀ j, (y j : ZMod 256) = b j) (hy : (∑ j, y j ^ 2) % 4 = 1) :
    Odd ((1 + ∑ j, y j ^ 2) / 2) ∧
      (((1 + ∑ j, y j ^ 2) / 2 : ℕ) : ZMod 256) = byteStereoDen b ∧
      (((1 - ((∑ j, y j ^ 2 : ℕ) : ℤ)) / 2 : ℤ) : ZMod 256) =
        (((1 - (∑ j, (b j).val ^ 2 : ℤ)) / 2 : ℤ) : ZMod 256) := by
  obtain ⟨K, hK⟩ := sum_sq_lift_eq_add_mul_512 hb
  let Sy : ℕ := ∑ j, y j ^ 2
  let Sb : ℕ := ∑ j, (b j).val ^ 2
  have hD_eq : ((1 + Sy) / 2 : ℕ) = (1 + Sb) / 2 + 256 * K := by dsimp [Sy, Sb] at hK ⊢; omega
  have hN_eq : ((1 - (Sy : ℤ)) / 2 : ℤ) = (1 - (Sb : ℤ)) / 2 - 256 * (K : ℤ) := by
    dsimp [Sy, Sb] at hK ⊢; omega
  have h256 : (256 : ZMod 256) = 0 := rfl
  have hSb_int : (∑ j : Fin m, (b j).val ^ 2 : ℤ) = (Sb : ℤ) := by dsimp [Sb]; push_cast; rfl
  refine ⟨⟨Sy / 4, by dsimp [Sy]; omega⟩, ?_, ?_⟩
  · rw [show (1 + ∑ j, y j ^ 2) / 2 = (1 + Sy) / 2 from rfl, hD_eq, byteStereoDen_def]
    push_cast; rw [h256, zero_mul, add_zero]
  · rw [show (1 - ((∑ j, y j ^ 2 : ℕ) : ℤ)) / 2 = (1 - (Sy : ℤ)) / 2 from rfl, hN_eq, hSb_int]
    push_cast; rw [h256, zero_mul, sub_zero]

/-- For any natural lift `y` of `b : Fin m → ZMod 256` with `(∑ j, y j ^ 2) % 4 = 1`, the
reduction of `stereoA0Rat y` modulo `256` equals `byteStereoA0 b`. -/
theorem ratOddDenToZMod256_stereoA0Rat {m : ℕ} {y : Fin m → ℕ} {b : Fin m → ZMod 256}
    (hb : ∀ j, (y j : ZMod 256) = b j) (hy : (∑ j, y j ^ 2) % 4 = 1) :
    ratOddDenToZMod256 (stereoA0Rat y) = byteStereoA0 b := by
  obtain ⟨hodd, hD, hN⟩ := lift_sum_sq_data hb hy
  rw [ratOddDenToZMod256_eq_of_eq_div hodd (stereoA0Rat_eq_div y hy), hD, hN, byteStereoA0_def]

/-- For any natural lift `y` of `b : Fin m → ZMod 256` with `(∑ j, y j ^ 2) % 4 = 1`, the
reduction of `stereoCoordRat y k` modulo `256` equals `byteStereoVec b k`. -/
theorem ratOddDenToZMod256_stereoCoordRat {m : ℕ} {y : Fin m → ℕ} {b : Fin m → ZMod 256}
    (hb : ∀ j, (y j : ZMod 256) = b j) (hy : (∑ j, y j ^ 2) % 4 = 1) (k : Fin m) :
    ratOddDenToZMod256 (stereoCoordRat y k) = byteStereoVec b k := by
  obtain ⟨hodd, hD, _⟩ := lift_sum_sq_data hb hy
  rw [ratOddDenToZMod256_eq_of_eq_div hodd (stereoCoordRat_eq_div y hy k), hD,
    Int.cast_natCast, hb k, byteStereoVec_apply]

end RationalStereographic

section ByteOrthogonalMatrices

private lemma zmod256_inv_mul_self_of_isUnit {x : ZMod 256} (hx : IsUnit x) : x⁻¹ * x = 1 := by
  rw [← ringInverse_zmod_eq_inv_of_isUnit hx]
  exact Ring.inverse_mul_cancel x hx

private lemma zmod256_mul_inv_self_of_isUnit {x : ZMod 256} (hx : IsUnit x) : x * x⁻¹ = 1 := by
  rw [mul_comm]
  exact zmod256_inv_mul_self_of_isUnit hx

private lemma zmod256_inv_inv_of_isUnit {x : ZMod 256} (hx : IsUnit x) : (x⁻¹)⁻¹ = x := by
  obtain ⟨u, rfl⟩ := hx
  rw [ZMod.inv_coe_unit, ZMod.inv_coe_unit, inv_inv]

/-- For an admissible byte vector `b`, `byteStereoDen b` is a unit in `ZMod 256`. -/
theorem isUnit_byteStereoDen {m : ℕ} {b : Fin m → ZMod 256} (hb : IsAdmissibleByteVec b) :
    IsUnit (byteStereoDen b) := by
  rw [isAdmissibleByteVec_iff] at hb
  have hodd : Odd ((1 + ∑ j, (b j).val ^ 2) / 2) := ⟨(∑ j, (b j).val ^ 2) / 4, by omega⟩
  rw [byteStereoDen_def]
  exact odd_zmod256_isUnit hodd

/-- For an admissible byte vector `b`, `byteStereoA0 b` is even in `ZMod 256`. -/
theorem two_mul_exists_byteStereoA0 {m : ℕ} {b : Fin m → ZMod 256}
    (hb : IsAdmissibleByteVec b) :
    ∃ c : ZMod 256, byteStereoA0 b = 2 * c := by
  rw [isAdmissibleByteVec_iff] at hb
  let S : ℕ := ∑ j, (b j).val ^ 2
  have hS : S % 4 = 1 := hb
  have hS_int : (∑ j : Fin m, (b j).val ^ 2 : ℤ) = (S : ℤ) := by
    dsimp [S]
    push_cast
    rfl
  have hnum : (1 - (S : ℤ)) / 2 = 2 * (-((S / 4 : ℕ) : ℤ)) := by omega
  refine ⟨(-((S / 4 : ℕ) : ZMod 256)) * (byteStereoDen b)⁻¹, ?_⟩
  rw [byteStereoA0_def, hS_int, hnum, Int.cast_mul, Int.cast_ofNat, Int.cast_neg,
    Int.cast_natCast]
  ring

/-- For an admissible byte vector `b`, `byteStereoA0 b` is not a unit in `ZMod 256`. -/
theorem not_isUnit_byteStereoA0 {m : ℕ} {b : Fin m → ZMod 256} (hb : IsAdmissibleByteVec b) :
    ¬ IsUnit (byteStereoA0 b) := by
  obtain ⟨c, hc⟩ := two_mul_exists_byteStereoA0 hb
  rw [hc]
  exact mod_cast ZMod.not_isUnit_two_mul (k := 7) c

/-- For an admissible byte vector `b` and any `ε : ZMod 256`, `1 + ε * byteStereoA0 b` is a
unit in `ZMod 256`. -/
theorem isUnit_one_add_mul_byteStereoA0 {m : ℕ} {b : Fin m → ZMod 256}
    (hb : IsAdmissibleByteVec b) (ε : ZMod 256) :
    IsUnit (1 + ε * byteStereoA0 b) := by
  obtain ⟨c, hc⟩ := two_mul_exists_byteStereoA0 hb
  rw [hc, show 1 + ε * (2 * c) = 2 * (ε * c) + 1 by ring]
  exact mod_cast ZMod.isUnit_two_mul_add (n := 8) (c := ε * c) isUnit_one

/-- For an admissible byte vector `b`, `(byteStereoA0 b, byteStereoVec b)` lies on the unit
sphere in `ZMod 256`. -/
theorem byteStereoA0_sq_add_dotProduct_byteStereoVec {m : ℕ} {b : Fin m → ZMod 256}
    (hb : IsAdmissibleByteVec b) :
    byteStereoA0 b ^ 2 + byteStereoVec b ⬝ᵥ byteStereoVec b = 1 := by
  have hinv_den : byteStereoDen b * (byteStereoDen b)⁻¹ = 1 :=
    zmod256_mul_inv_self_of_isUnit (isUnit_byteStereoDen hb)
  rw [isAdmissibleByteVec_iff] at hb
  let S : ℕ := ∑ j, (b j).val ^ 2
  let t : ℕ := S / 4
  have hS : S = 4 * t + 1 := by omega
  have hden_eq : byteStereoDen b = ((2 * t + 1 : ℕ) : ZMod 256) := by
    rw [byteStereoDen_def, show (1 + S) / 2 = 2 * t + 1 by omega]
  have hS_int : (∑ j : Fin m, (b j).val ^ 2 : ℤ) = (S : ℤ) := by dsimp [S]; push_cast; rfl
  have hsum_sq : ∑ j : Fin m, b j ^ 2 = ((4 * t + 1 : ℕ) : ZMod 256) := by
    rw [← hS]
    calc ∑ j : Fin m, b j ^ 2 = ∑ j : Fin m, ((b j).val : ZMod 256) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [ZMod.natCast_zmod_val]
      _ = ((S : ℕ) : ZMod 256) := by dsimp [S]; push_cast; rfl
  have hdot : byteStereoVec b ⬝ᵥ byteStereoVec b =
      ((4 * t + 1 : ℕ) : ZMod 256) * (byteStereoDen b)⁻¹ ^ 2 := by
    rw [← hsum_sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [byteStereoVec_apply]; ring
  rw [byteStereoA0_def, hS_int, show (1 - (S : ℤ)) / 2 = -2 * (t : ℤ) by omega, hdot]
  have halg : ((-2 * (t : ℤ) : ℤ) : ZMod 256) ^ 2 + ((4 * t + 1 : ℕ) : ZMod 256) =
      byteStereoDen b ^ 2 := by rw [hden_eq]; push_cast; ring
  calc (((-2 * (t : ℤ) : ℤ) : ZMod 256) * (byteStereoDen b)⁻¹) ^ 2 +
        ((4 * t + 1 : ℕ) : ZMod 256) * (byteStereoDen b)⁻¹ ^ 2
      = (((-2 * (t : ℤ) : ℤ) : ZMod 256) ^ 2 + ((4 * t + 1 : ℕ) : ZMod 256)) *
          (byteStereoDen b)⁻¹ ^ 2 := by ring
    _ = (byteStereoDen b * (byteStereoDen b)⁻¹) ^ 2 := by rw [halg]; ring
    _ = 1 := by rw [hinv_den, one_pow]

/-- For an admissible byte vector `b`, `1 + byteStereoA0 b = (byteStereoDen b)⁻¹` in
`ZMod 256`. -/
theorem one_add_byteStereoA0_eq_inv_den {m : ℕ} {b : Fin m → ZMod 256}
    (hb : IsAdmissibleByteVec b) :
    1 + byteStereoA0 b = (byteStereoDen b)⁻¹ := by
  have hden_inv : byteStereoDen b * (byteStereoDen b)⁻¹ = 1 :=
    zmod256_mul_inv_self_of_isUnit (isUnit_byteStereoDen hb)
  rw [isAdmissibleByteVec_iff] at hb
  let S : ℕ := ∑ j, (b j).val ^ 2
  have hS_int : (∑ j : Fin m, (b j).val ^ 2 : ℤ) = (S : ℤ) := by dsimp [S]; push_cast; rfl
  have hcast : byteStereoDen b + (((1 - (S : ℤ)) / 2 : ℤ) : ZMod 256) = 1 := by
    rw [byteStereoDen_def]
    have hsum : (((1 + S) / 2 : ℕ) : ℤ) + (1 - (S : ℤ)) / 2 = 1 := by omega
    change (((((1 + S) / 2 : ℕ) : ℤ) : ZMod 256)) + (((1 - (S : ℤ)) / 2 : ℤ) : ZMod 256) = 1
    exact_mod_cast congrArg (fun z : ℤ ↦ (z : ZMod 256)) hsum
  calc
    1 + byteStereoA0 b
      = (byteStereoDen b + (((1 - (S : ℤ)) / 2 : ℤ) : ZMod 256)) * (byteStereoDen b)⁻¹ := by
          rw [byteStereoA0_def, hS_int, ← hden_inv]; ring
    _ = (byteStereoDen b)⁻¹ := by rw [hcast, one_mul]

/-- Explicit `(m + 1) × (m + 1)` orthogonal matrix over `ZMod 256` constructed from a byte
vector `b : Fin m → ZMod 256` and sign `ε : ZMod 256`. -/
noncomputable def byteOrthogonalMatrix {m : ℕ} (b : Fin m → ZMod 256) (ε : ZMod 256) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod 256) :=
  orthogonalCompletion ε (byteStereoA0 b) (byteStereoVec b)

/-- Definitional expansion of `Matrix.byteOrthogonalMatrix`. -/
theorem byteOrthogonalMatrix_def {m : ℕ} (b : Fin m → ZMod 256) (ε : ZMod 256) :
    byteOrthogonalMatrix b ε = orthogonalCompletion ε (byteStereoA0 b) (byteStereoVec b) :=
  rfl

@[simp, grind =]
theorem byteOrthogonalMatrix_zero_zero {m : ℕ} (b : Fin m → ZMod 256) (ε : ZMod 256) :
    byteOrthogonalMatrix b ε 0 0 = byteStereoA0 b :=
  rfl

@[simp, grind =]
theorem byteOrthogonalMatrix_zero_succ {m : ℕ} (b : Fin m → ZMod 256) (ε : ZMod 256)
    (j : Fin m) :
    byteOrthogonalMatrix b ε 0 j.succ = byteStereoVec b j :=
  rfl

@[simp, grind =]
theorem byteOrthogonalMatrix_succ_zero {m : ℕ} (b : Fin m → ZMod 256) (ε : ZMod 256)
    (i : Fin m) :
    byteOrthogonalMatrix b ε i.succ 0 = -(ε * byteStereoVec b i) := by
  simp [byteOrthogonalMatrix_def]

@[simp, grind =]
theorem byteOrthogonalMatrix_succ_succ {m : ℕ} (b : Fin m → ZMod 256) (ε : ZMod 256)
    (i j : Fin m) :
    byteOrthogonalMatrix b ε i.succ j.succ =
      (1 : Matrix (Fin m) (Fin m) (ZMod 256)) i j -
        Ring.inverse (1 + ε * byteStereoA0 b) * (byteStereoVec b i * byteStereoVec b j) := by
  simp [byteOrthogonalMatrix_def]

/-- Block-bordered form of `Matrix.byteOrthogonalMatrix` using `(1 + ε * byteStereoA0 b)⁻¹` when
`b` is admissible. -/
theorem byteOrthogonalMatrix_eq_borderMatrix {m : ℕ} {b : Fin m → ZMod 256}
    (hb : IsAdmissibleByteVec b) (ε : ZMod 256) :
    byteOrthogonalMatrix b ε =
      borderMatrix (byteStereoA0 b) (byteStereoVec b) (-ε • byteStereoVec b)
        (1 - (1 + ε * byteStereoA0 b)⁻¹ • vecMulVec (byteStereoVec b) (byteStereoVec b)) := by
  rw [byteOrthogonalMatrix_def]
  exact orthogonalCompletion_zmod_eq_inv ε (byteStereoA0 b) (byteStereoVec b)
    (isUnit_one_add_mul_byteStereoA0 hb ε)

/-- For any admissible byte vector `b` and `ε` with `ε ^ 2 = 1`, `byteOrthogonalMatrix b ε` is
orthogonal over `ZMod 256`. -/
theorem byteOrthogonalMatrix_mem_orthogonalGroup {m : ℕ} {b : Fin m → ZMod 256}
    (hb : IsAdmissibleByteVec b) {ε : ZMod 256} (hε : ε ^ 2 = 1) :
    byteOrthogonalMatrix b ε ∈ orthogonalGroup (Fin (m + 1)) (ZMod 256) :=
  orthogonalCompletion_mem_orthogonalGroup hε (byteStereoA0_sq_add_dotProduct_byteStereoVec hb)
    (isUnit_one_add_mul_byteStereoA0 hb ε)

/-- Iterated completion over `ZMod 256` produces an orthogonal matrix whenever `M` is orthogonal,
`b` is admissible, and `ε ^ 2 = 1`. -/
theorem iteratedByteOrthogonalMatrix_mem_orthogonalGroup {m : ℕ}
    {M : Matrix (Fin m) (Fin m) (ZMod 256)} {b : Fin m → ZMod 256} {ε : ZMod 256}
    (hM : M ∈ orthogonalGroup (Fin m) (ZMod 256)) (hb : IsAdmissibleByteVec b)
    (hε : ε ^ 2 = 1) :
    iteratedCompletion M ε (byteStereoA0 b) (byteStereoVec b) ∈
      orthogonalGroup (Fin (m + 1)) (ZMod 256) :=
  iteratedCompletion_mem_orthogonalGroup hM hε (byteStereoA0_sq_add_dotProduct_byteStereoVec hb)
    (isUnit_one_add_mul_byteStereoA0 hb ε)

/-- Admissible byte vectors `b` are uniquely recovered from `(byteStereoA0 b, byteStereoVec b)`
via `b k = byteStereoVec b k * (1 + byteStereoA0 b)⁻¹`. -/
theorem byteStereo_injective {m : ℕ} {b b' : Fin m → ZMod 256} (hb : IsAdmissibleByteVec b)
    (hb' : IsAdmissibleByteVec b') (ha0 : byteStereoA0 b = byteStereoA0 b')
    (hv : byteStereoVec b = byteStereoVec b') : b = b' := by
  have hrec : ∀ {c : Fin m → ZMod 256}, IsAdmissibleByteVec c →
      ∀ k : Fin m, c k = byteStereoVec c k * (1 + byteStereoA0 c)⁻¹ := by
    intro c hc k
    have hden_unit := isUnit_byteStereoDen hc
    rw [one_add_byteStereoA0_eq_inv_den hc, zmod256_inv_inv_of_isUnit hden_unit,
      byteStereoVec_apply, mul_assoc, zmod256_inv_mul_self_of_isUnit hden_unit, mul_one]
  ext k
  rw [hrec hb k, hrec hb' k, ha0, hv]

/-- Distinct admissible byte vectors and signs `s ∈ Bool` (`ε = ±1`) yield distinct orthogonal
matrices `byteOrthogonalMatrix b (if s then 1 else -1)` for `1 ≤ m`. -/
theorem byteOrthogonalMatrix_injective {m : ℕ} (hm : 1 ≤ m) {b b' : Fin m → ZMod 256}
    (hb : IsAdmissibleByteVec b) (hb' : IsAdmissibleByteVec b') {s s' : Bool}
    (h : byteOrthogonalMatrix b (if s then 1 else -1) =
      byteOrthogonalMatrix b' (if s' then 1 else -1)) :
    b = b' ∧ s = s' := by
  cases m with
  | zero => exact absurd hm (by omega)
  | succ k =>
    have ha0 : byteStereoA0 b = byteStereoA0 b' := by
      simpa only [byteOrthogonalMatrix_zero_zero] using congrFun (congrFun h 0) 0
    have hv : byteStereoVec b = byteStereoVec b' := by
      ext j; simpa only [byteOrthogonalMatrix_zero_succ] using congrFun (congrFun h 0) j.succ
    have hbb' : b = b' := byteStereo_injective hb hb' ha0 hv
    refine ⟨hbb', ?_⟩
    subst hbb'
    by_contra hne
    have hneg : ∀ i : Fin (k + 1), 2 * byteStereoVec b i = 0 := by
      intro i
      have hi : -((if s then (1 : ZMod 256) else -1) * byteStereoVec b i) =
          -((if s' then (1 : ZMod 256) else -1) * byteStereoVec b i) := by
        simpa only [byteOrthogonalMatrix_succ_zero] using congrFun (congrFun h i.succ) 0
      cases s <;> cases s'
      · exact absurd rfl hne
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, neg_neg, one_mul] at hi
        rw [two_mul]; nth_rw 2 [hi]; exact add_neg_cancel _
      · simp only [↓reduceIte, one_mul, Bool.false_eq_true, neg_mul, neg_neg] at hi
        rw [two_mul]; nth_rw 1 [← hi]; exact neg_add_cancel _
      · exact absurd rfl hne
    have h2dot : 2 * (byteStereoVec b ⬝ᵥ byteStereoVec b) = 0 := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← mul_assoc, hneg i, zero_mul]
    obtain ⟨c, hc⟩ := two_mul_exists_byteStereoA0 hb
    have hdot_unit : IsUnit (byteStereoVec b ⬝ᵥ byteStereoVec b) := by
      rw [eq_sub_of_add_eq' (byteStereoA0_sq_add_dotProduct_byteStereoVec hb), hc,
        show 1 - (2 * c) ^ 2 = 2 * (-2 * c ^ 2) + 1 by ring]
      exact mod_cast ZMod.isUnit_two_mul_add (n := 8) (c := -2 * c ^ 2) isUnit_one
    obtain ⟨u, hu⟩ := hdot_unit
    have h2zero : (2 : ZMod 256) = 0 := by
      calc (2 : ZMod 256) = (2 * (u : ZMod 256)) * ((u⁻¹ : (ZMod 256)ˣ) : ZMod 256) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = 0 := by rw [hu, h2dot, zero_mul]
    exact (by decide : (2 : ZMod 256) ≠ 0) h2zero

end ByteOrthogonalMatrices

section IteratedCounterexample

/-- Determinant of the lower-right block `1 - (1 + byteStereoA0 b)⁻¹ • vecMulVec v v` equals
`byteStereoA0 b` for every admissible byte vector `b`. -/
theorem det_byteCompletionBlock_eq_byteStereoA0 {m : ℕ} {b : Fin m → ZMod 256}
    (hb : IsAdmissibleByteVec b) :
    (1 - (1 + byteStereoA0 b)⁻¹ • vecMulVec (byteStereoVec b) (byteStereoVec b)).det =
      byteStereoA0 b := by
  have hu : IsUnit (1 + byteStereoA0 b) := by
    simpa only [one_mul] using isUnit_one_add_mul_byteStereoA0 hb 1
  rw [← ringInverse_zmod_eq_inv_of_isUnit hu]
  exact det_one_sub_completionBlock (byteStereoA0_sq_add_dotProduct_byteStereoVec hb) hu

/-- For every admissible byte vector `b`, the lower-right completion block
`1 - (1 + byteStereoA0 b)⁻¹ • vecMulVec (byteStereoVec b) (byteStereoVec b)` is not invertible over
`ZMod 256`. -/
theorem not_isUnit_byteCompletionBlock {m : ℕ} {b : Fin m → ZMod 256}
    (hb : IsAdmissibleByteVec b) :
    ¬ IsUnit (1 - (1 + byteStereoA0 b)⁻¹ • vecMulVec (byteStereoVec b) (byteStereoVec b)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_byteCompletionBlock_eq_byteStereoA0 hb]
  exact not_isUnit_byteStereoA0 hb

/-- Explicit `q = 4` (`m = 3`) counterexample vector `(1, 0, 0) : Fin 3 → ZMod 256`. -/
def bEx2 : Fin 3 → ZMod 256 := fun i ↦ if i = 0 then 1 else 0

/-- Definitional expansion of `Matrix.bEx2`. -/
theorem bEx2_def : bEx2 = fun i : Fin 3 ↦ if i = 0 then (1 : ZMod 256) else 0 :=
  rfl

@[simp, grind =]
theorem bEx2_apply (i : Fin 3) : bEx2 i = if i = 0 then 1 else 0 :=
  rfl

/-- `Matrix.bEx2` is an admissible byte vector. -/
theorem isAdmissibleByteVec_bEx2 : IsAdmissibleByteVec bEx2 := by
  rw [isAdmissibleByteVec_iff, Fin.sum_univ_three]; decide

/-- `Matrix.bEx2` has `byteStereoA0 bEx2 = 0`. -/
theorem byteStereoA0_bEx2 : byteStereoA0 bEx2 = 0 := by
  have hsum_nat : ∑ j : Fin 3, (bEx2 j).val ^ 2 = 1 := by rw [Fin.sum_univ_three]; decide
  have hsum_int : (∑ j : Fin 3, ((bEx2 j).val : ℤ) ^ 2) = 1 := by exact_mod_cast hsum_nat
  rw [byteStereoA0_def, byteStereoDen_def, hsum_nat, hsum_int]; norm_num

/-- Failure of the inverse-based general completion parametrization over `ZMod 256` at `q = 4`
(`bEx2`): for any matrix `B` and any orthogonal matrix `M ∈ orthogonalGroup (Fin 3) (ZMod 256)`,
the bordered matrix with lower-left block `-a₀ • (M *ᵥ (B *ᵥ L))` has zero lower-left column
and is not orthogonal. -/
theorem generalCompletion_bEx2_not_mem_orthogonalGroup
    (B : Matrix (Fin 3) (Fin 3) (ZMod 256)) {M : Matrix (Fin 3) (Fin 3) (ZMod 256)}
    (hM : M ∈ orthogonalGroup (Fin 3) (ZMod 256)) :
    borderMatrix (byteStereoA0 bEx2) (byteStereoVec bEx2)
        (-(byteStereoA0 bEx2) • (M *ᵥ (B *ᵥ byteStereoVec bEx2)))
        (M * (1 - (1 + byteStereoA0 bEx2)⁻¹ • vecMulVec (byteStereoVec bEx2) (byteStereoVec bEx2)))
      ∉ orthogonalGroup (Fin 4) (ZMod 256) := by
  intro hU
  have hdiag : borderMatrix (1 : ZMod 256) 0 0 Mᵀ ∈ orthogonalGroup (Fin 4) (ZMod 256) := by
    rw [borderMatrix_mem_orthogonalGroup_iff]
    simpa using (mem_orthogonalGroup_iff (Fin 3) (ZMod 256)).mp hM
  have hprod := (orthogonalGroup (Fin 4) (ZMod 256)).mul_mem hdiag hU
  rw [borderMatrix_mul, borderMatrix_mem_orthogonalGroup_iff, byteStereoA0_bEx2] at hprod
  obtain ⟨he1, _, _⟩ := hprod
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_smul, neg_zero, mulVec_zero, dotProduct_zero] at he1
  exact absurd he1 (by decide)

/-- The repaired iterated completion `Matrix.iteratedCompletion` on `Matrix.bEx2` produces an
orthogonal `4 × 4` matrix over `ZMod 256` for every `M ∈ orthogonalGroup (Fin 3) (ZMod 256)` and
`ε ^ 2 = 1`. -/
theorem iteratedCompletion_bEx2_mem_orthogonalGroup
    {M : Matrix (Fin 3) (Fin 3) (ZMod 256)} (hM : M ∈ orthogonalGroup (Fin 3) (ZMod 256))
    {ε : ZMod 256} (hε : ε ^ 2 = 1) :
    iteratedCompletion M ε (byteStereoA0 bEx2) (byteStereoVec bEx2) ∈
      orthogonalGroup (Fin 4) (ZMod 256) :=
  iteratedByteOrthogonalMatrix_mem_orthogonalGroup hM isAdmissibleByteVec_bEx2 hε

end IteratedCounterexample

section Enumeration

/-- Finite set of admissible byte vectors `b : Fin m → ZMod 256`. -/
def admissibleByteVecs (m : ℕ) : Finset (Fin m → ZMod 256) :=
  Finset.univ.filter IsAdmissibleByteVec

/-- Definitional expansion of `Matrix.admissibleByteVecs`. -/
theorem admissibleByteVecs_def (m : ℕ) :
    admissibleByteVecs m = Finset.univ.filter IsAdmissibleByteVec :=
  rfl

@[simp, grind =]
theorem mem_admissibleByteVecs {m : ℕ} (b : Fin m → ZMod 256) :
    b ∈ admissibleByteVecs m ↔ IsAdmissibleByteVec b := by
  simp [admissibleByteVecs_def]

/-- Number `ν(q)` of admissible parameter vectors `(b₁, ..., b_{q-1}) : Fin (q - 1) → ZMod 256`
for matrix dimension `q` (`q ≥ 1`). -/
def admissibleByteCount (q : ℕ) : ℕ :=
  if 1 ≤ q then (admissibleByteVecs (q - 1)).card else 0

/-- Definitional expansion of `Matrix.admissibleByteCount`. -/
theorem admissibleByteCount_def (q : ℕ) :
    admissibleByteCount q = if 1 ≤ q then (admissibleByteVecs (q - 1)).card else 0 :=
  rfl

@[simp]
theorem admissibleByteCount_zero : admissibleByteCount 0 = 0 := by
  simp [admissibleByteCount_def]

@[simp, grind =]
theorem admissibleByteCount_succ (m : ℕ) :
    admissibleByteCount (m + 1) = (admissibleByteVecs m).card := by
  simp [admissibleByteCount_def]

private def byteParityEquiv : ZMod 256 ≃ Bool × Fin 128 where
  toFun x := (decide (x.val % 2 = 1), ⟨x.val / 2, by have := x.val_lt; omega⟩)
  invFun p := ((2 * p.2.1 + if p.1 then 1 else 0 : ℕ) : ZMod 256)
  left_inv x := by
    have hval : 2 * (x.val / 2) + (if decide (x.val % 2 = 1) then 1 else 0) = x.val := by
      rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;> simp [h] <;> omega
    dsimp only; rw [hval, ZMod.natCast_zmod_val]
  right_inv p := by
    rcases p with ⟨odd, q⟩
    have hlt : 2 * q.1 + (if odd then 1 else 0) < 256 := by cases odd <;> simp <;> omega
    have hval : ((2 * q.1 + (if odd then 1 else 0) : ℕ) : ZMod 256).val =
        2 * q.1 + (if odd then 1 else 0) := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    ext
    · simp only [hval]; cases odd <;> simp
    · simp only [hval]; cases odd <;> simp; omega

private lemma sq_mod_four_eq_of_byteParityEquiv (x : ZMod 256) :
    x.val ^ 2 % 4 = if (byteParityEquiv x).1 then 1 else 0 := by
  let p := byteParityEquiv x
  have hx : x = byteParityEquiv.symm p := (byteParityEquiv.symm_apply_apply x).symm
  have hlt : 2 * p.2.1 + (if p.1 then 1 else 0) < 256 := by cases h : p.1 <;> simp <;> omega
  have hval : x.val = 2 * p.2.1 + (if p.1 then 1 else 0) := by
    rw [hx]; dsimp [byteParityEquiv]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hval]
  rcases h : p.1 with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; rw [mul_pow]; omega
  · simp only [↓reduceIte, show (2 * p.2.1 + 1) ^ 2 = 4 * (p.2.1 ^ 2 + p.2.1) + 1 by ring]; omega

/-- Exact closed-form binomial formula for the number `ν(m + 1)` of admissible length-`m` byte
vectors: `ν(m + 1) = 128 ^ m * ∑_{k ≤ m, k ≡ 1 [MOD 4]} C(m, k)`. -/
theorem admissibleByteCount_succ_eq_sum_choose (m : ℕ) :
    admissibleByteCount (m + 1) =
      128 ^ m * ∑ k ∈ (Finset.range (m + 1)).filter (· % 4 = 1), Nat.choose m k := by
  let e1 : (Fin m → ZMod 256) ≃ (Fin m → Bool × Fin 128) :=
    Equiv.piCongrRight fun _ ↦ byteParityEquiv
  let e2 : (Fin m → Bool × Fin 128) ≃ (Fin m → Bool) × (Fin m → Fin 128) :=
    Equiv.arrowProdEquivProdArrow (Fin m) (fun _ ↦ Bool) (fun _ ↦ Fin 128)
  let eSet : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun p ↦ Finset.univ.filter fun j ↦ p j = true
      invFun := fun s j ↦ decide (j ∈ s)
      left_inv := fun p ↦ by ext j; simp
      right_inv := fun s ↦ by ext j; simp }
  let e : (Fin m → ZMod 256) ≃ Finset (Fin m) × (Fin m → Fin 128) :=
    (e1.trans e2).trans (Equiv.prodCongr eSet (Equiv.refl _))
  have he_adm : ∀ b : Fin m → ZMod 256,
      IsAdmissibleByteVec b ↔ (e b).1.card % 4 = 1 := by
    intro b
    have hcard : (e b).1.card = ∑ j : Fin m, if (byteParityEquiv (b j)).1 then 1 else 0 := by
      change (Finset.univ.filter fun j : Fin m ↦ (byteParityEquiv (b j)).1 = true).card = _
      rw [Finset.card_filter]
    have hmod : (∑ j : Fin m, (b j).val ^ 2) % 4 =
        (∑ j : Fin m, if (byteParityEquiv (b j)).1 then 1 else 0) % 4 := by
      rw [Finset.sum_nat_mod]
      exact congrArg (· % 4) (Finset.sum_congr rfl fun j _ ↦ sq_mod_four_eq_of_byteParityEquiv _)
    rw [isAdmissibleByteVec_iff, hmod, ← hcard]
  let equivSub : {b : Fin m → ZMod 256 // IsAdmissibleByteVec b} ≃
      {s : Finset (Fin m) // s.card % 4 = 1} × (Fin m → Fin 128) :=
    (e.subtypeEquiv (q := fun p ↦ p.1.card % 4 = 1) he_adm).trans
      { toFun := fun ⟨⟨s, q⟩, hs⟩ ↦ (⟨s, hs⟩, q)
        invFun := fun ⟨⟨s, hs⟩, q⟩ ↦ ⟨⟨s, q⟩, hs⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hfinset_card :
      (Finset.univ.filter fun s : Finset (Fin m) ↦ s.card % 4 = 1).card =
        ∑ k ∈ (Finset.range (m + 1)).filter (· % 4 = 1), Nat.choose m k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card)
      (t := (Finset.range (m + 1)).filter (· % 4 = 1)) fun s hs ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hs ⊢
        exact ⟨Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using Finset.card_le_univ s), hs⟩]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : k % 4 = 1 := (Finset.mem_filter.mp hk).2
    have hfib : (Finset.univ.filter fun s : Finset (Fin m) ↦ s.card % 4 = 1).filter
        (fun s ↦ s.card = k) = (Finset.univ : Finset (Fin m)).powersetCard k := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨hs ▸ hk1, hs⟩⟩
    rw [hfib, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcard_adm : (admissibleByteVecs m).card =
      (Finset.univ.filter fun s : Finset (Fin m) ↦ s.card % 4 = 1).card * 128 ^ m := by
    rw [admissibleByteVecs_def, ← Fintype.card_subtype (α := Fin m → ZMod 256) IsAdmissibleByteVec,
      Fintype.card_congr equivSub, Fintype.card_prod, Fintype.card_subtype, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  rw [admissibleByteCount_succ, hcard_adm, hfinset_card, mul_comm]

private lemma admissibleByteCount_succ_eq_pow (m k t : ℕ)
    (hsum : ∑ j ∈ (Finset.range (m + 1)).filter (· % 4 = 1), Nat.choose m j = 2 ^ k)
    (ht : 7 * m + k = t) :
    admissibleByteCount (m + 1) = 2 ^ t := by
  rw [admissibleByteCount_succ_eq_sum_choose, hsum, show (128 : ℕ) = 2 ^ 7 from by norm_num,
    ← pow_mul, ← pow_add, ht]

private lemma admissibleByteCount_succ_eq_mul_pow (m c k t : ℕ)
    (hsum : ∑ j ∈ (Finset.range (m + 1)).filter (· % 4 = 1), Nat.choose m j = c * 2 ^ k)
    (ht : 7 * m + k = t) :
    admissibleByteCount (m + 1) = c * 2 ^ t := by
  rw [admissibleByteCount_succ_eq_sum_choose, hsum, show (128 : ℕ) = 2 ^ 7 from by norm_num,
    ← pow_mul, ← ht]
  ring

/-- Exact value `ν(2) = 2 ^ 7`. -/
theorem admissibleByteCount_two : admissibleByteCount 2 = 2 ^ 7 :=
  admissibleByteCount_succ_eq_pow 1 0 7 (by decide) (by norm_num)

/-- Exact value `ν(3) = 2 ^ 15`. -/
theorem admissibleByteCount_three : admissibleByteCount 3 = 2 ^ 15 :=
  admissibleByteCount_succ_eq_pow 2 1 15 (by decide) (by norm_num)

/-- Exact value `ν(4) = 3 * 2 ^ 21`. -/
theorem admissibleByteCount_four : admissibleByteCount 4 = 3 * 2 ^ 21 :=
  admissibleByteCount_succ_eq_mul_pow 3 3 0 21 (by decide) (by norm_num)

/-- Exact value `ν(5) = 2 ^ 30`. -/
theorem admissibleByteCount_five : admissibleByteCount 5 = 2 ^ 30 :=
  admissibleByteCount_succ_eq_pow 4 2 30 (by decide) (by norm_num)

/-- Exact value `ν(6) = 3 * 2 ^ 36`. -/
theorem admissibleByteCount_six : admissibleByteCount 6 = 3 * 2 ^ 36 :=
  admissibleByteCount_succ_eq_mul_pow 5 3 1 36 (by decide) (by norm_num)

/-- Exact value `ν(7) = 3 * 2 ^ 44`. -/
theorem admissibleByteCount_seven : admissibleByteCount 7 = 3 * 2 ^ 44 :=
  admissibleByteCount_succ_eq_mul_pow 6 3 2 44 (by decide) (by norm_num)

/-- Exact value `ν(8) = 7 * 2 ^ 51`. -/
theorem admissibleByteCount_eight : admissibleByteCount 8 = 7 * 2 ^ 51 :=
  admissibleByteCount_succ_eq_mul_pow 7 7 2 51 (by decide) (by norm_num)

/-- Exact value `ν(9) = 2 ^ 62`. -/
theorem admissibleByteCount_nine : admissibleByteCount 9 = 2 ^ 62 :=
  admissibleByteCount_succ_eq_pow 8 6 62 (by decide) (by norm_num)

/-- Exact value `ν(10) = 17 * 2 ^ 66`. -/
theorem admissibleByteCount_ten : admissibleByteCount 10 = 17 * 2 ^ 66 :=
  admissibleByteCount_succ_eq_mul_pow 9 17 3 66 (by decide) (by norm_num)

/-- Exact value `ν(11) = 17 * 2 ^ 74`. -/
theorem admissibleByteCount_eleven : admissibleByteCount 11 = 17 * 2 ^ 74 :=
  admissibleByteCount_succ_eq_mul_pow 10 17 4 74 (by decide) (by norm_num)

/-- Exact value `ν(12) = 3 * 11 * 2 ^ 81`. -/
theorem admissibleByteCount_twelve : admissibleByteCount 12 = 3 * 11 * 2 ^ 81 :=
  admissibleByteCount_succ_eq_mul_pow 11 (3 * 11) 4 81 (by decide) (by norm_num)

/-- Exact value `ν(13) = 2 ^ 94`. -/
theorem admissibleByteCount_thirteen : admissibleByteCount 13 = 2 ^ 94 :=
  admissibleByteCount_succ_eq_pow 12 10 94 (by decide) (by norm_num)

/-- Set `E_m(j)` of residues `x : ZMod 256` representable as `∑ k : Fin m, y k ^ 2` with
`x ≡ j [MOD 4]`. -/
def byteSumSqValues (m : ℕ) (j : ZMod 4) : Finset (ZMod 256) :=
  Finset.univ.filter fun x ↦ (∃ y : Fin m → ZMod 256, ∑ k, y k ^ 2 = x) ∧ (x.cast : ZMod 4) = j

/-- Definitional expansion of `Matrix.byteSumSqValues`. -/
theorem byteSumSqValues_def (m : ℕ) (j : ZMod 4) :
    byteSumSqValues m j =
      Finset.univ.filter fun x ↦
        (∃ y : Fin m → ZMod 256, ∑ k, y k ^ 2 = x) ∧ (x.cast : ZMod 4) = j :=
  rfl

@[simp, grind =]
theorem mem_byteSumSqValues {m : ℕ} {j : ZMod 4} {x : ZMod 256} :
    x ∈ byteSumSqValues m j ↔
      (∃ y : Fin m → ZMod 256, ∑ k, y k ^ 2 = x) ∧ (x.cast : ZMod 4) = j := by
  simp [byteSumSqValues_def]

/-- Multiplicity `N_m(x)` of `x : ZMod 256` as a sum of `m` squares in `ZMod 256`. -/
def byteSumSqWays (m : ℕ) (x : ZMod 256) : ℕ :=
  (Finset.univ.filter fun y : Fin m → ZMod 256 ↦ ∑ k, y k ^ 2 = x).card

/-- Definitional expansion of `Matrix.byteSumSqWays`. -/
theorem byteSumSqWays_def (m : ℕ) (x : ZMod 256) :
    byteSumSqWays m x =
      (Finset.univ.filter fun y : Fin m → ZMod 256 ↦ ∑ k, y k ^ 2 = x).card :=
  rfl

/-- Closure of `E_m(j)` under addition: if `x₁ ∈ E₁(j₁)` and `x₂ ∈ E_m(j₂)`, then
`x₁ + x₂ ∈ E_{m+1}(j₁ + j₂)`. -/
theorem add_mem_byteSumSqValues {m : ℕ} {x₁ x₂ : ZMod 256} {j₁ j₂ : ZMod 4}
    (hx₁ : x₁ ∈ byteSumSqValues 1 j₁) (hx₂ : x₂ ∈ byteSumSqValues m j₂) :
    x₁ + x₂ ∈ byteSumSqValues (m + 1) (j₁ + j₂) := by
  rw [mem_byteSumSqValues] at hx₁ hx₂ ⊢
  rcases hx₁ with ⟨⟨y₁, hy₁⟩, hj₁⟩
  rcases hx₂ with ⟨⟨y₂, hy₂⟩, hj₂⟩
  refine ⟨⟨Fin.cons (y₁ 0) y₂, ?_⟩, ?_⟩
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h1 : y₁ 0 ^ 2 = x₁ := by simpa using hy₁
    rw [h1, hy₂]
  · have hcast : ((x₁ + x₂).cast : ZMod 4) = (x₁.cast : ZMod 4) + (x₂.cast : ZMod 4) := by
      have h4 : 4 ∣ 256 := by decide
      simpa only [ZMod.castHom_apply] using map_add (ZMod.castHom h4 (ZMod 4)) x₁ x₂
    rw [hcast, hj₁, hj₂]

/-- Convolution recurrence `N_{m+1}(x) = ∑ x₁ : ZMod 256, N₁(x₁) * N_m(x - x₁)`. -/
theorem byteSumSqWays_succ (m : ℕ) (x : ZMod 256) :
    byteSumSqWays (m + 1) x = ∑ x₁ : ZMod 256, byteSumSqWays 1 x₁ * byteSumSqWays m (x - x₁) := by
  let e : {y : Fin (m + 1) → ZMod 256 // ∑ k, y k ^ 2 = x} ≃
      Σ x₁ : ZMod 256,
        {y₁ : Fin 1 → ZMod 256 // ∑ k, y₁ k ^ 2 = x₁} ×
          {y₂ : Fin m → ZMod 256 // ∑ k, y₂ k ^ 2 = x - x₁} :=
    { toFun := fun ⟨y, hy⟩ ↦
        ⟨y 0 ^ 2, ⟨fun _ ↦ y 0, by simp⟩,
          ⟨Fin.tail y, by rw [Fin.sum_univ_succ] at hy; exact eq_sub_of_add_eq' hy⟩⟩
      invFun := fun ⟨x₁, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦
        ⟨Fin.cons (y₁ 0) y₂, by
          have h1 : y₁ 0 ^ 2 = x₁ := by simpa using hy₁
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
          rw [h1, hy₂, add_sub_cancel]⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext <| by
        ext i; induction i using Fin.cases <;> simp [Fin.tail]
      right_inv := fun ⟨x₁, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦ by
        have h1 : y₁ 0 ^ 2 = x₁ := by simpa using hy₁
        subst h1
        refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
        · ext i; simp [Fin.eq_zero i]
        · ext i; simp [Fin.tail] }
  have hcard_eq : ∀ {k : ℕ} (z : ZMod 256),
      byteSumSqWays k z = Fintype.card {y : Fin k → ZMod 256 // ∑ i, y i ^ 2 = z} := fun z ↦ by
    rw [byteSumSqWays_def, Fintype.card_subtype]
  rw [hcard_eq x, Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Fintype.card_prod, hcard_eq x₁, hcard_eq (x - x₁)]

/-- Repaired enumeration formula: `ν(m + 1)` equals `∑ x ∈ E_m(1), N_m(x)`. -/
theorem admissibleByteCount_succ_eq_sum_byteSumSqWays (m : ℕ) :
    admissibleByteCount (m + 1) = ∑ x ∈ byteSumSqValues m 1, byteSumSqWays m x := by
  have hcast_iff : ∀ x : ZMod 256, (x.cast : ZMod 4) = 1 ↔ x.val % 4 = 1 := fun x ↦ by
    rw [ZMod.cast_eq_val, ← ZMod.natCast_mod x.val 4]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
    have hv := congrArg ZMod.val h
    have h1 : (1 : ZMod 4).val = 1 := rfl
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), h1] at hv
  have hadm : ∀ b : Fin m → ZMod 256,
      b ∈ admissibleByteVecs m ↔ ((∑ k, b k ^ 2).cast : ZMod 4) = 1 := fun b ↦ by
    rw [mem_admissibleByteVecs, isAdmissibleByteVec_iff_zmod_sum_sq_mod_four, hcast_iff]
  rw [admissibleByteCount_succ,
    Finset.card_eq_sum_card_fiberwise (f := fun b : Fin m → ZMod 256 ↦ ∑ k, b k ^ 2)
      (t := byteSumSqValues m 1) fun b hb ↦ by
        rw [Finset.mem_coe, mem_byteSumSqValues]
        exact ⟨⟨b, rfl⟩, (hadm b).mp (by simpa using hb)⟩]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx4 : (x.cast : ZMod 4) = 1 := (mem_byteSumSqValues.mp hx).2
  have hfib : (admissibleByteVecs m).filter (fun b ↦ ∑ k, b k ^ 2 = x) =
      Finset.univ.filter fun b : Fin m → ZMod 256 ↦ ∑ k, b k ^ 2 = x := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadm b]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hx4, h⟩⟩
  rw [hfib, byteSumSqWays_def]

/-- Algebraic classification of square roots of `1` in `ZMod 256`:
`y ^ 2 = 1 ↔ y = 1 ∨ y = 127 ∨ y = 129 ∨ y = 255`. -/
theorem sq_eq_one_zmod256_iff (y : ZMod 256) :
    y ^ 2 = 1 ↔ y = 1 ∨ y = 127 ∨ y = 129 ∨ y = 255 := by
  refine ⟨fun hy ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> decide⟩
  let n : ℕ := y.val
  have hn : n < 256 := y.val_lt
  have hyval : ((n ^ 2 : ℕ) : ZMod 256) = (1 : ℕ) := by
    dsimp [n]; rw [Nat.cast_pow, ZMod.natCast_zmod_val, hy, Nat.cast_one]
  have hmod : n ^ 2 % 256 = 1 := by
    simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff (n ^ 2) 1 256).mp hyval
  have hn_odd : n % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have h2 : n ^ 2 % 2 = 0 := by rw [Nat.pow_mod, he]
      omega
    · exact ho
  let k : ℕ := n / 2
  have hnk : n = 2 * k + 1 := by omega
  have h64 : 64 ∣ k * (k + 1) := by
    have hsq : n ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hnk]; ring
    rw [hsq] at hmod; exact Nat.dvd_of_mod_eq_zero (by omega)
  have hcases : 64 ∣ k ∨ 64 ∣ k + 1 := by
    have h64_eq : (2 : ℕ) ^ 6 = 64 := by norm_num
    rcases Nat.mod_two_eq_zero_or_one k with hke | hko
    · have hcop : Nat.Coprime 64 (k + 1) :=
        h64_eq ▸ (Nat.coprime_two_left.mpr ⟨k / 2, by omega⟩).pow_left 6
      exact .inl (hcop.dvd_of_dvd_mul_right h64)
    · have hcop : Nat.Coprime 64 k :=
        h64_eq ▸ (Nat.coprime_two_left.mpr ⟨k / 2, by omega⟩).pow_left 6
      exact .inr (hcop.dvd_of_dvd_mul_left h64)
  have hval_cases : n = 1 ∨ n = 127 ∨ n = 129 ∨ n = 255 := by
    rcases hcases with ⟨t, ht⟩ | ⟨t, ht⟩ <;> omega
  have hy_eq : (n : ZMod 256) = y := ZMod.natCast_zmod_val y
  rcases hval_cases with h | h | h | h <;> rw [← hy_eq, h] <;> simp

/-- Exact value `N₁(1) = 4` in `ZMod 256`. -/
theorem byteSumSqWays_one_one : byteSumSqWays 1 1 = 4 := by
  have heq : byteSumSqWays 1 1 = Fintype.card {y : Fin 1 → ZMod 256 // ∑ k, y k ^ 2 = 1} := by
    rw [byteSumSqWays_def, Fintype.card_subtype]
  have e : {y : Fin 1 → ZMod 256 // ∑ k, y k ^ 2 = 1} ≃ {y : ZMod 256 // y ^ 2 = 1} :=
    (Equiv.funUnique (Fin 1) (ZMod 256)).subtypeEquiv fun y ↦ by simp
  have hne : (127 : ZMod 256) ≠ 1 ∧ (129 : ZMod 256) ≠ 1 ∧ (129 : ZMod 256) ≠ 127 ∧
      (255 : ZMod 256) ≠ 1 ∧ (255 : ZMod 256) ≠ 127 ∧ (255 : ZMod 256) ≠ 129 := by decide
  have e4 : {y : ZMod 256 // y ^ 2 = 1} ≃ Fin 4 :=
    { toFun := fun y ↦
        if y.1 = 1 then 0 else if y.1 = 127 then 1 else if y.1 = 129 then 2 else 3
      invFun := fun i ↦ match i with
        | 0 => ⟨1, by decide⟩ | 1 => ⟨127, by decide⟩
        | 2 => ⟨129, by decide⟩ | 3 => ⟨255, by decide⟩
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        rcases (sq_eq_one_zmod256_iff y).mp hy with rfl | rfl | rfl | rfl <;> simp [hne]
      right_inv := fun i ↦ by fin_cases i <;> decide }
  rw [heq, Fintype.card_congr (e.trans e4), Fintype.card_fin]

/-- Counterexample at `q = 2`: `ν(2) = 128 ≠ 4 = N₁(1)`. -/
theorem admissibleByteCount_two_ne_ways_one_one :
    admissibleByteCount 2 ≠ byteSumSqWays 1 1 := by
  rw [admissibleByteCount_two, byteSumSqWays_one_one]; norm_num

end Enumeration

end Papers.arxiv_2609_14782
