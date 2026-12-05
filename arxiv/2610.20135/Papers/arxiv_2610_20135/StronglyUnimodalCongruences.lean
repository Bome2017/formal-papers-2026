module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20135.Defs

import PaperLib.NumberTheory.QSeries.RamanujanTheta
import PaperLib.NumberTheory.QSeries.TwoDissection
import Papers.arxiv_2610_20135.ApsyCongruences
import Papers.arxiv_2610_20135.C1Congruences
import Papers.arxiv_2610_20135.C2Parity
import Papers.arxiv_2610_20135.GeneratingFunctions
import Papers.arxiv_2610_20135.MixedFalseTheta
import Papers.arxiv_2610_20135.MockThetaIdentities
import Papers.arxiv_2610_20135.SquareClassSets

/-!
# Modulo $4$ Congruences and Parity Classification for Odd Strongly Unimodal Sequences

Formalization of the modulo-$4$ recursion lemmas and parity theorem of Section 1 and Section 3
(`\label{assistlem0}`, `\label{assistlem2}`, `\label{thm:BLparity}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`):

* `assistlem0`: four modulo-$4$ relations expressing $c_\omega(4n-3)$, $c_\omega(8n-6)$,
  $c_\omega(8n-8)$, and $c_\omega(4n-1)$ in terms of $c_1(n-1)$, $2 c_2(n-1)$, $2 c_\psi(n-1)$,
  and $(-1)^n c_\omega(n)$ for $n \ge 1$.
* `assistlem2`: $\mathrm{ou}^*(n) \equiv \pm c_\omega(n) \pmod 4$ for every odd $n \ge 1$.
* `thm_BLparity`: Bringmann--Lovejoy's parity criterion $\mathrm{ou}^*(n)$ is odd if and only
  if $6n - 2$ is a square for every $n \ge 1$.

## Main declarations

* `assistlem0`: modulo-$4$ dissection identities for `cOmega`.
* `assistlem2`: relation between `ouStar n` and `±cOmega n` modulo $4$ for odd `n`.
* `thm_BLparity`: parity classification `Odd (ouStar n) ↔ IsSquare (6 * n - 2)`.

## Source correspondence

Section 1 (`\label{thm:BLparity}`) and Section 3 (`\label{assistlem0}`, `\label{assistlem2}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology NumberTheorySymbols

/-! ### Modulo-$4$ Dissection Relations for `cOmega` (`\label{assistlem0}`) -/

section AssistLem0

private lemma intCast_coeff_zmod (m : ℕ) (k : ℕ) (f : ℤ⟦X⟧) :
    ((coeff k f : ℤ) : ZMod m) = coeff k (f.map (Int.castRingHom (ZMod m))) := by
  rw [coeff_map]; rfl

private lemma expand_comp_eq {R : Type*} [CommRing R] {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : a * b = c) (f : R⟦X⟧) :
    expand a ha (expand b hb f) = expand c hc f := by
  subst h; exact (expand_mul a ha b hb f).symm

private lemma coeff_X_mul' {R : Type*} [Semiring R] (f : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (X * f) = coeff n f := by
  rw [← pow_one (X : R⟦X⟧), coeff_X_pow_mul]

private lemma coeff_X_pow_mul_expand4_eq_zero {R : Type*} [CommRing R]
    {m j : ℕ} (hj : j ≤ m) (hndvd : ¬ 4 ∣ (m - j)) (f : R⟦X⟧) :
    coeff m (X ^ j * expand 4 (NeZero.ne 4) f) = 0 := by
  rw [coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) f hndvd]

private lemma coeff_four_dissect_zero (f0 f1 f2 f3 : ℤ⟦X⟧) (m : ℕ) :
    coeff (4 * m) (expand 4 (NeZero.ne 4) f0 + X * expand 4 (NeZero.ne 4) f1 +
      X ^ 2 * expand 4 (NeZero.ne 4) f2 + X ^ 3 * expand 4 (NeZero.ne 4) f3) =
    coeff m f0 := by
  rcases m with _ | m
  · simp [sq, mul_assoc]
  · rw [map_add, map_add, map_add, coeff_expand_mul,
      show 4 * (m + 1) = (4 * m + 3) + 1 by omega, coeff_X_mul',
      coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), add_zero,
      show (4 * m + 3) + 1 = (4 * m + 2) + 2 by omega, coeff_X_pow_mul,
      coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), add_zero,
      show (4 * m + 2) + 2 = (4 * m + 1) + 3 by omega, coeff_X_pow_mul,
      coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), add_zero]

private lemma coeff_four_dissect_one (f0 f1 f2 f3 : ℤ⟦X⟧) (m : ℕ) :
    coeff (4 * m + 1) (expand 4 (NeZero.ne 4) f0 + X * expand 4 (NeZero.ne 4) f1 +
      X ^ 2 * expand 4 (NeZero.ne 4) f2 + X ^ 3 * expand 4 (NeZero.ne 4) f3) =
    coeff m f1 := by
  have h2 : coeff (4 * m + 1) (X ^ 2 * expand 4 (NeZero.ne 4) f2) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs
    · exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega)
    · rfl
  have h3 : coeff (4 * m + 1) (X ^ 3 * expand 4 (NeZero.ne 4) f3) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs
    · exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega)
    · rfl
  rw [map_add, map_add, map_add,
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), zero_add,
    coeff_X_mul', coeff_expand_mul, h2, add_zero, h3, add_zero]

private lemma coeff_four_dissect_two (f0 f1 f2 f3 : ℤ⟦X⟧) (m : ℕ) :
    coeff (4 * m + 2) (expand 4 (NeZero.ne 4) f0 + X * expand 4 (NeZero.ne 4) f1 +
      X ^ 2 * expand 4 (NeZero.ne 4) f2 + X ^ 3 * expand 4 (NeZero.ne 4) f3) =
    coeff m f2 := by
  have h3 : coeff (4 * m + 2) (X ^ 3 * expand 4 (NeZero.ne 4) f3) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs
    · exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega)
    · rfl
  rw [map_add, map_add, map_add,
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), zero_add,
    show 4 * m + 2 = (4 * m + 1) + 1 by omega, coeff_X_mul',
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), zero_add,
    show (4 * m + 1) + 1 = 4 * m + 2 by omega, coeff_X_pow_mul, coeff_expand_mul,
    h3, add_zero]

private lemma coeff_four_dissect_three (f0 f1 f2 f3 : ℤ⟦X⟧) (m : ℕ) :
    coeff (4 * m + 3) (expand 4 (NeZero.ne 4) f0 + X * expand 4 (NeZero.ne 4) f1 +
      X ^ 2 * expand 4 (NeZero.ne 4) f2 + X ^ 3 * expand 4 (NeZero.ne 4) f3) =
    coeff m f3 := by
  rw [map_add, map_add, map_add,
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), zero_add,
    show 4 * m + 3 = (4 * m + 2) + 1 by omega, coeff_X_mul',
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), zero_add,
    show (4 * m + 2) + 1 = (4 * m + 1) + 2 by omega, coeff_X_pow_mul,
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), zero_add,
    show (4 * m + 1) + 2 = 4 * m + 3 by omega, coeff_X_pow_mul, coeff_expand_mul]

private lemma assistlem0_part1 (m : ℕ) :
    cOmega (4 * m + 1) ≡ c1 m [ZMOD 4] := by
  let _ : TopologicalSpace ℤ := ⊥
  have hcomb := (watson_W1 ℤ).trans (lem_phi4a ℤ)
  have hc := congrArg (coeff (4 * m + 1)) hcomb
  have h_om1 : coeff (4 * m + 1) (X * mockThetaOmega ℤ) = cOmega (4 * m + 1) :=
    (cOmega_def (4 * m + 1)).symm
  have h_om3 : coeff (4 * m + 1) (X ^ 3 *
      expand 4 (NeZero.ne 4) (rescale (-1) (mockThetaOmega ℤ))) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs
    · exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega)
    · rfl
  rw [map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ (by omega), zero_add,
    h_om1, h_om3, mul_zero, add_zero, coeff_four_dissect_one] at hc
  rw [dissectF1_def, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at hc
  have heq : cOmega (4 * m + 1) = coeff m (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 9 *
      Ring.inverse (pentagonalSeries ℤ ^ 6 * expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2)) := by
    omega
  change cOmega (4 * m + 1) ≡ c1 m [ZMOD (4 : ℕ)]
  rw [← ZMod.intCast_eq_intCast_iff _ _ 4, heq, c1_def, intCast_coeff_zmod 4, intCast_coeff_zmod 4]
  congr 1
  have huA : IsUnit (pentagonalSeries (ZMod 4) ^ 6 *
      expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 4)) ^ 2) :=
    ((isUnit_pentagonalSeries (ZMod 4)).pow 6).mul
      ((isUnit_expand_pentagonalSeries (ZMod 4) (NeZero.ne 4)).pow 2)
  have huB : IsUnit (pentagonalSeries (ZMod 4) ^ 2) := (isUnit_pentagonalSeries (ZMod 4)).pow 2
  have huZ : IsUnit (pentagonalSeries ℤ ^ 6 *
      expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2) :=
    ((isUnit_pentagonalSeries ℤ).pow 6).mul
      ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 4)).pow 2)
  have huZ2 : IsUnit (pentagonalSeries ℤ ^ 2) := (isUnit_pentagonalSeries ℤ).pow 2
  rw [_root_.map_mul (PowerSeries.map _), map_pow, map_expand, map_pentagonalSeries,
    map_ringInverse_of_isUnit _ huZ, map_mul, map_pow, map_pow, map_expand, map_pentagonalSeries,
    _root_.map_mul (PowerSeries.map _), map_pow, map_expand, map_pentagonalSeries,
    map_ringInverse_of_isUnit _ huZ2, map_pow, map_pentagonalSeries]
  set E1 := pentagonalSeries (ZMod 4)
  set E2 := expand 2 (NeZero.ne 2) E1
  set E4 := expand 4 (NeZero.ne 4) E1
  have hE1_4 : E1 ^ 4 = E2 ^ 2 := by
    simpa [one_mul, mul_one] using expand_pentagonalSeries_pow_four_zmod4 (NeZero.ne 1) 1
  have hE2_4 : E2 ^ 4 = E4 ^ 2 := by
    simpa [one_mul, mul_one] using expand_pentagonalSeries_pow_four_zmod4 (NeZero.ne 2) 1
  refine (huA.mul huB).mul_left_cancel ?_
  calc (E1 ^ 6 * E4 ^ 2 * E1 ^ 2) * (E2 ^ 9 * Ring.inverse (E1 ^ 6 * E4 ^ 2))
      = E2 ^ 9 * E1 ^ 2 * ((E1 ^ 6 * E4 ^ 2) * Ring.inverse (E1 ^ 6 * E4 ^ 2)) := by ring
    _ = E2 ^ 9 * E1 ^ 2 := by rw [Ring.mul_inverse_cancel _ huA, mul_one]
    _ = E2 ^ 3 * (E2 ^ 2 * E1 ^ 2 * E2 ^ 4) := by ring
    _ = E2 ^ 3 * (E1 ^ 4 * E1 ^ 2 * E4 ^ 2) := by rw [hE1_4, hE2_4]
    _ = (E1 ^ 6 * E4 ^ 2) * (E2 ^ 3 * 1) := by ring
    _ = (E1 ^ 6 * E4 ^ 2) * (E2 ^ 3 * (E1 ^ 2 * Ring.inverse (E1 ^ 2))) := by
          rw [Ring.mul_inverse_cancel _ huB]
    _ = (E1 ^ 6 * E4 ^ 2 * E1 ^ 2) * (E2 ^ 3 * Ring.inverse (E1 ^ 2)) := by ring

private lemma assistlem0_part2 (m : ℕ) :
    cOmega (8 * m + 2) ≡ 2 * c2 m [ZMOD 4] := by
  let _ : TopologicalSpace ℤ := ⊥
  have hcomb := (watson_W1 ℤ).trans (lem_phi4a ℤ)
  have hc := congrArg (coeff (8 * m + 2)) hcomb
  have h_om1 : coeff (8 * m + 2) (X * mockThetaOmega ℤ) = cOmega (8 * m + 2) :=
    (cOmega_def (8 * m + 2)).symm
  have h_om3 : coeff (8 * m + 2) (X ^ 3 *
      expand 4 (NeZero.ne 4) (rescale (-1) (mockThetaOmega ℤ))) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs
    · exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega)
    · rfl
  have h_rhs : coeff (8 * m + 2) (expand 4 (NeZero.ne 4) (dissectF0 ℤ) +
      X * expand 4 (NeZero.ne 4) (dissectF1 ℤ) +
      X ^ 2 * expand 4 (NeZero.ne 4) (dissectF2 ℤ) +
      X ^ 3 * expand 4 (NeZero.ne 4) (dissectF3 ℤ)) = coeff (2 * m) (dissectF2 ℤ) := by
    rw [show 8 * m + 2 = 4 * (2 * m) + 2 by omega, coeff_four_dissect_two]
  rw [map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ (by omega), zero_add,
    h_om1, h_om3, mul_zero, add_zero, h_rhs] at hc
  rw [dissectF2_def, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at hc
  have heq : cOmega (8 * m + 2) =
    2 * coeff (2 * m) (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 *
      expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 *
      Ring.inverse (pentagonalSeries ℤ ^ 4)) := by omega
  have hmod2 : coeff (2 * m) (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 *
      expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 2 *
      Ring.inverse (pentagonalSeries ℤ ^ 4)) ≡ c2 m [ZMOD 2] := by
    change _ ≡ c2 m [ZMOD (2 : ℕ)]
    rw [← ZMod.intCast_eq_intCast_iff _ _ 2, c2_def, intCast_coeff_zmod 2, intCast_coeff_zmod 2]
    have huZ : IsUnit (pentagonalSeries ℤ ^ 4) := (isUnit_pentagonalSeries ℤ).pow 4
    rw [_root_.map_mul (PowerSeries.map _), _root_.map_mul (PowerSeries.map _),
      map_pow, map_expand, map_pentagonalSeries, map_pow, map_expand, map_pentagonalSeries,
      map_ringInverse_of_isUnit _ huZ, map_pow, map_pentagonalSeries]
    set E1 := pentagonalSeries (ZMod 2)
    set E2 := expand 2 (NeZero.ne 2) E1
    set E4 := expand 4 (NeZero.ne 4) E1
    have hE1_2 : E1 ^ 2 = E2 := by
      simpa [one_mul, mul_one] using expand_pentagonalSeries_sq_zmod2 (NeZero.ne 1) 1
    have hE2_2 : E2 ^ 2 = E4 := by
      simpa [one_mul, mul_one] using expand_pentagonalSeries_sq_zmod2 (NeZero.ne 2) 1
    have hE1_4 : E1 ^ 4 = E4 := by
      calc E1 ^ 4 = (E1 ^ 2) ^ 2 := by ring
        _ = E4 := by rw [hE1_2, hE2_2]
    have hu4 : IsUnit E4 := isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 4)
    have hser : E2 ^ 3 * E4 ^ 2 * Ring.inverse (E1 ^ 4) =
        expand 2 (NeZero.ne 2) (E1 * E4) := by
      rw [hE1_4]
      have hcancel : (E2 ^ 3 * E4 ^ 2 * Ring.inverse E4) * E4 =
          expand 2 (NeZero.ne 2) (E1 * E4) * E4 := by
        calc (E2 ^ 3 * E4 ^ 2 * Ring.inverse E4) * E4
            = E2 ^ 3 * E4 ^ 2 * (Ring.inverse E4 * E4) := by ring
          _ = E2 * E2 ^ 2 * E4 ^ 2 := by rw [Ring.inverse_mul_cancel _ hu4]; ring
          _ = E2 * E4 ^ 2 * E4 := by rw [hE2_2]; ring
          _ = (E2 * expand 2 (NeZero.ne 2) E4) * E4 := by
                rw [expand_comp_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl]
                have hE4_2 : E4 ^ 2 = expand 8 (NeZero.ne 8) E1 := by
                  simpa [one_mul, mul_one] using expand_pentagonalSeries_sq_zmod2 (NeZero.ne 4) 1
                rw [hE4_2]
          _ = expand 2 (NeZero.ne 2) (E1 * E4) * E4 := by rw [map_mul]
      exact hu4.mul_right_cancel hcancel
    rw [hser, coeff_expand_mul, _root_.map_mul (PowerSeries.map _),
      map_expand, map_pentagonalSeries]
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod2
  exact Int.modEq_iff_dvd.mpr ⟨t, by linarith⟩

private lemma dissectF0_map_zmod8 :
    (dissectF0 ℤ).map (Int.castRingHom (ZMod 8)) =
      expand 2 (NeZero.ne 2)
        ((pentagonalSeries ℤ ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2)).map
            (Int.castRingHom (ZMod 8))) := by
  have hu1 : IsUnit (pentagonalSeries ℤ ^ 8 *
      expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 6) :=
    ((isUnit_pentagonalSeries ℤ).pow 8).mul
      ((isUnit_expand_pentagonalSeries ℤ (NeZero.ne 4)).pow 6)
  have hu2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) :=
    (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).pow 2
  rw [dissectF0_def,
    _root_.map_mul (PowerSeries.map _), map_pow, map_expand, map_pentagonalSeries,
    map_ringInverse_of_isUnit _ hu1, map_mul, map_pow, map_pow, map_expand, map_pentagonalSeries,
    _root_.map_mul (PowerSeries.map _), map_pow, map_pentagonalSeries,
    map_ringInverse_of_isUnit _ hu2, map_pow, map_expand, map_pentagonalSeries]
  set E1 := pentagonalSeries (ZMod 8)
  set E2 := expand 2 (NeZero.ne 2) E1
  set E4 := expand 4 (NeZero.ne 4) E1
  have hE1_8 : E1 ^ 8 = E2 ^ 4 := by
    simpa [one_mul, mul_one] using expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 1) 1
  have huA : IsUnit (E2 ^ 4 * E4 ^ 6) :=
    ((isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 2)).pow 4).mul
      ((isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 4)).pow 6)
  have huB : IsUnit (E4 ^ 6) := (isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 4)).pow 6
  have hstep1 : E2 ^ 15 * Ring.inverse (E1 ^ 8 * E4 ^ 6) =
      E2 ^ 11 * Ring.inverse (E4 ^ 6) := by
    rw [hE1_8]
    refine (huA.mul huB).mul_left_cancel ?_
    calc (E2 ^ 4 * E4 ^ 6 * E4 ^ 6) * (E2 ^ 15 * Ring.inverse (E2 ^ 4 * E4 ^ 6))
        = (E2 ^ 15 * E4 ^ 6) * ((E2 ^ 4 * E4 ^ 6) * Ring.inverse (E2 ^ 4 * E4 ^ 6)) := by ring
      _ = (E2 ^ 15 * E4 ^ 6) * 1 := by rw [Ring.mul_inverse_cancel _ huA]
      _ = (E2 ^ 4 * E4 ^ 6) * (E2 ^ 11 * 1) := by ring
      _ = (E2 ^ 4 * E4 ^ 6) * (E2 ^ 11 * (E4 ^ 6 * Ring.inverse (E4 ^ 6))) := by
            rw [Ring.mul_inverse_cancel _ huB]
      _ = (E2 ^ 4 * E4 ^ 6 * E4 ^ 6) * (E2 ^ 11 * Ring.inverse (E4 ^ 6)) := by ring
  have huC : IsUnit (E2 ^ 2) := (isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 2)).pow 2
  have huD : IsUnit (E2 ^ 6) := (isUnit_expand_pentagonalSeries (ZMod 8) (NeZero.ne 2)).pow 6
  have hstep2 : E1 ^ 11 * Ring.inverse (E2 ^ 6) = E1 ^ 3 * Ring.inverse (E2 ^ 2) := by
    refine (huD.mul huC).mul_left_cancel ?_
    calc (E2 ^ 6 * E2 ^ 2) * (E1 ^ 11 * Ring.inverse (E2 ^ 6))
        = E1 ^ 11 * E2 ^ 2 * (E2 ^ 6 * Ring.inverse (E2 ^ 6)) := by ring
      _ = E1 ^ 3 * E1 ^ 8 * E2 ^ 2 := by rw [Ring.mul_inverse_cancel _ huD]; ring
      _ = E2 ^ 6 * (E1 ^ 3 * (E2 ^ 2 * Ring.inverse (E2 ^ 2))) := by
            rw [hE1_8, Ring.mul_inverse_cancel _ huC, mul_one]; ring
      _ = (E2 ^ 6 * E2 ^ 2) * (E1 ^ 3 * Ring.inverse (E2 ^ 2)) := by ring
  rw [hstep1, ← hstep2, map_mul, map_pow, expand_ringInverse_of_isUnit (NeZero.ne 2) huD,
    map_pow, expand_comp_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl]

private lemma assistlem0_part3 (m : ℕ) :
    cOmega (8 * m) ≡ 2 * cPsi m [ZMOD 4] := by
  let _ : TopologicalSpace ℤ := ⊥
  have hcomb := (watson_W1 ℤ).trans (lem_phi4a ℤ)
  have h_om1 : coeff (8 * m) (X * mockThetaOmega ℤ) = cOmega (8 * m) :=
    (cOmega_def (8 * m)).symm
  have h_om3 : coeff (8 * m) (X ^ 3 *
      expand 4 (NeZero.ne 4) (rescale (-1) (mockThetaOmega ℤ))) = 0 := by
    rcases m with _ | m
    · simp
    · rw [coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ by omega)]
      exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega)
  have h_rhs : coeff (8 * m) (expand 4 (NeZero.ne 4) (dissectF0 ℤ) +
      X * expand 4 (NeZero.ne 4) (dissectF1 ℤ) +
      X ^ 2 * expand 4 (NeZero.ne 4) (dissectF2 ℤ) +
      X ^ 3 * expand 4 (NeZero.ne 4) (dissectF3 ℤ)) = coeff (2 * m) (dissectF0 ℤ) := by
    rw [show 8 * m = 4 * (2 * m) by omega, coeff_four_dissect_zero]
  have hc1' : coeff m (mockThetaF ℤ) + 2 * cOmega (8 * m) = coeff (2 * m) (dissectF0 ℤ) := by
    have hc1_raw := congrArg (coeff (8 * m)) hcomb
    rw [map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      coeff_expand_mul, h_om1, h_om3, mul_zero, add_zero, h_rhs] at hc1_raw
    exact hc1_raw
  have hf0_z8 : coeff (2 * m) (dissectF0 ℤ) ≡
      coeff m (pentagonalSeries ℤ ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2)) [ZMOD 8] := by
    change _ ≡ _ [ZMOD (8 : ℕ)]
    rw [← ZMod.intCast_eq_intCast_iff _ _ 8, intCast_coeff_zmod 8, intCast_coeff_zmod 8,
      dissectF0_map_zmod8, coeff_expand_mul]
  have hc2 := congrArg (coeff m) (watson_W2 ℤ)
  rw [map_add, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, coeff_rescale] at hc2
  have hpsi : coeff m (mockThetaPsi ℤ) = cPsi m := (cPsi_def m).symm
  rw [hpsi] at hc2
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hf0_z8
  have hsign : (-1 : ℤ) ^ m * cPsi m ≡ cPsi m [ZMOD 2] := by
    rcases Nat.even_or_odd m with hm | hm
    · rw [hm.neg_one_pow, one_mul]
    · rw [hm.neg_one_pow, neg_one_mul]; exact Int.modEq_iff_dvd.mpr ⟨cPsi m, by ring⟩
  obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp hsign
  exact Int.modEq_iff_dvd.mpr ⟨s + t, by linarith⟩

private lemma assistlem0_part4 (m : ℕ) :
    cOmega (4 * m + 3) ≡ (Int.negOnePow (m + 1 : ℤ) : ℤ) * cOmega (m + 1) [ZMOD 4] := by
  let _ : TopologicalSpace ℤ := ⊥
  have hcomb := (watson_W1 ℤ).trans (lem_phi4a ℤ)
  have hc := congrArg (coeff (4 * m + 3)) hcomb
  have h_om1 : coeff (4 * m + 3) (X * mockThetaOmega ℤ) = cOmega (4 * m + 3) :=
    (cOmega_def (4 * m + 3)).symm
  have h_om_m : coeff m (mockThetaOmega ℤ) = cOmega (m + 1) := by
    rw [cOmega_def, coeff_X_mul']
  rw [map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ (by omega), zero_add,
    h_om1, coeff_X_pow_mul, coeff_expand_mul, coeff_rescale, h_om_m,
    coeff_four_dissect_three] at hc
  rw [dissectF3_def, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at hc
  have hneg : ∀ j : ℕ, (Int.negOnePow (j + 1 : ℤ) : ℤ) = -((-1 : ℤ) ^ j) := by
    intro j
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.cast_succ, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul,
        Units.val_neg, Units.val_one, mul_neg_one, ih, pow_succ]
      ring
  obtain ⟨k, hk⟩ : ∃ k, 2 * cOmega (4 * m + 3) + 2 * ((-1 : ℤ) ^ m * cOmega (m + 1)) = 8 * k :=
    ⟨_, hc⟩
  exact Int.modEq_iff_dvd.mpr ⟨-k, by rw [hneg m]; linarith⟩

/-- Auxiliary Lemma (`\label{assistlem0}`, lines 552–558): modulo-$4$ relations for `cOmega`. -/
theorem assistlem0 {n : ℕ} (hn : 1 ≤ n) :
    cOmega (4 * n - 3) ≡ c1 (n - 1) [ZMOD 4] ∧
    cOmega (8 * n - 6) ≡ 2 * c2 (n - 1) [ZMOD 4] ∧
    cOmega (8 * n - 8) ≡ 2 * cPsi (n - 1) [ZMOD 4] ∧
    cOmega (4 * n - 1) ≡ (Int.negOnePow n : ℤ) * cOmega n [ZMOD 4] := by
  set m := n - 1
  have hn_eq : n = m + 1 := by omega
  rw [hn_eq, show 4 * (m + 1) - 3 = 4 * m + 1 by omega,
    show 8 * (m + 1) - 6 = 8 * m + 2 by omega,
    show 8 * (m + 1) - 8 = 8 * m by omega,
    show 4 * (m + 1) - 1 = 4 * m + 3 by omega]
  exact ⟨assistlem0_part1 m, assistlem0_part2 m, assistlem0_part3 m,
    by simpa [Nat.cast_add, Nat.cast_one] using assistlem0_part4 m⟩

end AssistLem0

/-! ### Relation Between `ouStar(n)` and `±cOmega(n)` Modulo $4$ (`\label{assistlem2}`) -/

section AssistLem2

private lemma expand2_rescale_neg_one_qPochhammer_odd_sq (k : ℕ) :
    expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) k)) =
      qPochhammer (-X ^ 2 : ℤ⟦X⟧) (X ^ 4) k := by
  have hrx : rescale (-1 : ℤ) (X : ℤ⟦X⟧) = -X := by
    rw [rescale_X, map_neg, map_one, neg_one_mul]
  have hrx2 : rescale (-1 : ℤ) ((X : ℤ⟦X⟧) ^ 2) = X ^ 2 := by
    rw [map_pow, hrx, neg_sq]
  have hex : expand 2 (NeZero.ne 2) (-X : ℤ⟦X⟧) = -X ^ 2 := by
    rw [map_neg, expand_X]
  have hex2 : expand 2 (NeZero.ne 2) ((X : ℤ⟦X⟧) ^ 2) = X ^ 4 := by
    rw [map_pow, expand_X, ← pow_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qPochhammer_succ_right, qPochhammer_succ_right, map_mul, map_mul, ih,
      map_sub, map_one, map_sub, map_one, map_mul, map_mul, map_pow, map_pow,
      hrx, hrx2, hex, hex2]

private lemma X_mul_expand2_rescale_neg_one_mockThetaNu_eq_tsum :
    let _ : TopologicalSpace ℤ := ⊥
    (X : ℤ⟦X⟧) * expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (mockThetaNu ℤ)) =
      ∑' k : ℕ, (X : ℤ⟦X⟧) ^ (2 * k + 1) * qPochhammer (-X ^ 2 : ℤ⟦X⟧) (X ^ 4) k := by
  let _ : TopologicalSpace ℤ := ⊥
  have hrx : rescale (-1 : ℤ) (X : ℤ⟦X⟧) = -X := by
    rw [rescale_X, map_neg, map_one, neg_one_mul]
  have hterm : ∀ k : ℕ,
      (X : ℤ⟦X⟧) ^ (2 * k + 1) * qPochhammer (-X ^ 2 : ℤ⟦X⟧) (X ^ 4) k =
        (X : ℤ⟦X⟧) * expand 2 (NeZero.ne 2)
          (rescale (-1 : ℤ) (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) k * (-X : ℤ⟦X⟧) ^ k)) := by
    intro k
    rw [map_mul, map_mul, expand2_rescale_neg_one_qPochhammer_odd_sq,
      map_pow, map_neg, hrx, neg_neg, map_pow, expand_X, ← pow_mul,
      mul_comm (qPochhammer _ _ _), ← mul_assoc, ← pow_succ']
  have hvan : ∀ k m : ℕ, m < k →
      coeff m (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) k * (-X : ℤ⟦X⟧) ^ k) = 0 := by
    intro k m hm
    have hneg : (-X : ℤ⟦X⟧) ^ k = C ((-1 : ℤ) ^ k) * X ^ k := by
      rw [show (-X : ℤ⟦X⟧) = C (-1) * X by simp, mul_pow, ← map_pow]
    rw [mul_comm, hneg, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  have hsum : HasSum (fun k : ℕ ↦
      qPochhammer (X : ℤ⟦X⟧) (X ^ 2) k * (-X : ℤ⟦X⟧) ^ k)
      (mk fun m ↦ ∑ k ∈ Finset.range (m + 1),
        coeff m (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) k * (-X : ℤ⟦X⟧) ^ k)) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro m
    rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    exact hvan k m hk
  have hhas : HasSum (fun k : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * k + 1) *
      qPochhammer (-X ^ 2 : ℤ⟦X⟧) (X ^ 4) k)
      ((X : ℤ⟦X⟧) * expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (mockThetaNu ℤ))) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro N
    have hcoeff_lhs :
        coeff N ((X : ℤ⟦X⟧) * expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (mockThetaNu ℤ))) =
        ∑ k ∈ Finset.range (N + 1),
          coeff N ((X : ℤ⟦X⟧) ^ (2 * k + 1) * qPochhammer (-X ^ 2 : ℤ⟦X⟧) (X ^ 4) k) := by
      rcases N with _ | M
      · simp
      · rcases Nat.even_or_odd M with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [show m + m = 2 * m by omega, coeff_X_mul', coeff_expand_mul, coeff_rescale,
            mockThetaNu_def, hsum.tsum_eq, coeff_mk, Finset.mul_sum]
          have hsub : ∑ k ∈ Finset.range (m + 1),
              (-1 : ℤ) ^ m * coeff m (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) k * (-X : ℤ⟦X⟧) ^ k) =
              ∑ k ∈ Finset.range (2 * m + 2),
                (-1 : ℤ) ^ m * coeff m (qPochhammer (X : ℤ⟦X⟧) (X ^ 2) k * (-X : ℤ⟦X⟧) ^ k) :=
            Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ by
              simp only [Finset.mem_range, not_lt] at hk
              rw [hvan k m hk, mul_zero]
          rw [hsub]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hterm k, coeff_X_mul', coeff_expand_mul, coeff_rescale]
        · rw [coeff_X_mul', coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega)]
          symm
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [hterm k, coeff_X_mul', coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega)]
    rw [hcoeff_lhs]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    rw [coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ by omega)]
  exact hhas.tsum_eq.symm

private lemma ouStar_odd_modEq_fine (t : ℕ) :
    (ouStar (2 * t + 1) : ℤ) ≡
      coeff (2 * t + 1)
        ((X : ℤ⟦X⟧) * expand 2 (NeZero.ne 2) (rescale (-1 : ℤ) (mockThetaNu ℤ))) [ZMOD 4] := by
  let _ : TopologicalSpace ℤ := ⊥
  have hou : (ouStar (2 * t + 1) : ℤ) = coeff (2 * t + 1) (ouStarSeries ℤ) :=
    (coeff_ouStarSeries ℤ (2 * t + 1)).symm
  rw [hou, ouStarSeries_eq_tsum ℤ, X_mul_expand2_rescale_neg_one_mockThetaNu_eq_tsum]
  have hsum1 : HasSum (fun k : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * k + 1) *
      qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) k ^ 2)
      (mk fun m ↦ ∑ k ∈ Finset.range (m + 1),
        coeff m ((X : ℤ⟦X⟧) ^ (2 * k + 1) * qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) k ^ 2)) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro m; rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    rw [coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hsum2 : HasSum (fun k : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * k + 1) *
      qPochhammer (-X ^ 2 : ℤ⟦X⟧) (X ^ 4) k)
      (mk fun m ↦ ∑ k ∈ Finset.range (m + 1),
        coeff m ((X : ℤ⟦X⟧) ^ (2 * k + 1) * qPochhammer (-X ^ 2 : ℤ⟦X⟧) (X ^ 4) k)) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro m; rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    rw [coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ by omega)]
  rw [hsum1.tsum_eq, hsum2.tsum_eq, coeff_mk, coeff_mk]
  have hdvd : (4 : ℤ) ∣ ∑ k ∈ Finset.range (2 * t + 2),
      (coeff (2 * t + 1) ((X : ℤ⟦X⟧) ^ (2 * k + 1) * qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) k ^ 2) -
       coeff (2 * t + 1) ((X : ℤ⟦X⟧) ^ (2 * k + 1) * qPochhammer (-X ^ 2 : ℤ⟦X⟧) (X ^ 4) k)) := by
    refine Finset.dvd_sum fun k _ ↦ ?_
    rw [coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs with hle
    · have hidx : 2 * t + 1 - (2 * k + 1) = 2 * (t - k) := by omega
      rw [hidx, ← map_sub]
      exact lem3 k (t - k)
    · simp
  rw [Finset.sum_sub_distrib] at hdvd
  exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp hdvd)

private lemma expand2_fine_prod_eq_expand4 :
    expand 2 (NeZero.ne 2) (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 3 *
      Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2)) =
    expand 4 (NeZero.ne 4) (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 3 *
      Ring.inverse (pentagonalSeries ℤ ^ 2)) := by
  have hu1 : IsUnit (pentagonalSeries ℤ ^ 2) := (isUnit_pentagonalSeries ℤ).pow 2
  have hu2 : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2) :=
    (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 2)).pow 2
  rw [map_mul, map_mul, map_pow, map_pow,
    expand_comp_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl,
    expand_comp_eq (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl,
    expand_ringInverse_of_isUnit (NeZero.ne 2) hu2,
    expand_ringInverse_of_isUnit (NeZero.ne 4) hu1,
    map_pow, map_pow, expand_comp_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl]

private lemma coeff_X_mul_fine_rhs_four_add_one (m : ℕ) :
    coeff (4 * m + 1) ((X : ℤ⟦X⟧) *
      expand 2 (NeZero.ne 2) (X * expand 2 (NeZero.ne 2) (mockThetaOmega ℤ) +
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2))) = c1 m := by
  let _ : TopologicalSpace ℤ := ⊥
  rw [map_add (expand 2 (NeZero.ne 2)), mul_add (X : ℤ⟦X⟧), map_add]
  have h1 : coeff (4 * m + 1) ((X : ℤ⟦X⟧) * expand 2 (NeZero.ne 2)
      (X * expand 2 (NeZero.ne 2) (mockThetaOmega ℤ))) = 0 := by
    rw [map_mul (expand 2 (NeZero.ne 2)), expand_X, ← mul_assoc, ← pow_succ',
      expand_comp_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl, coeff_X_pow_mul']
    split_ifs
    · exact coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega)
    · rfl
  rw [h1, zero_add, coeff_X_mul', expand2_fine_prod_eq_expand4, coeff_expand_mul, c1_def]

private lemma coeff_X_mul_fine_rhs_four_sub_one (m : ℕ) (hm : 1 ≤ m) :
    coeff (4 * m - 1) ((X : ℤ⟦X⟧) *
      expand 2 (NeZero.ne 2) (X * expand 2 (NeZero.ne 2) (mockThetaOmega ℤ) +
        expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2))) = cOmega m := by
  let _ : TopologicalSpace ℤ := ⊥
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [map_add (expand 2 (NeZero.ne 2)), mul_add (X : ℤ⟦X⟧), map_add]
  have h1 : coeff (4 * (k + 1) - 1) ((X : ℤ⟦X⟧) * expand 2 (NeZero.ne 2)
      (X * expand 2 (NeZero.ne 2) (mockThetaOmega ℤ))) = cOmega (k + 1) := by
    rw [map_mul (expand 2 (NeZero.ne 2)), expand_X, ← mul_assoc, ← pow_succ',
      expand_comp_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      show 4 * (k + 1) - 1 = 4 * k + 3 by omega, coeff_X_pow_mul, coeff_expand_mul,
      cOmega_def, coeff_X_mul']
  have h2 : coeff (4 * (k + 1) - 1) ((X : ℤ⟦X⟧) * expand 2 (NeZero.ne 2)
      (expand 4 (NeZero.ne 4) (pentagonalSeries ℤ) ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2))) = 0 := by
    rw [show 4 * (k + 1) - 1 = (4 * k + 2) + 1 by omega, coeff_X_mul',
      expand2_fine_prod_eq_expand4, coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega)]
  rw [h1, h2, add_zero]

/-- Auxiliary Lemma (`\label{assistlem2}`, lines 594–599): for odd `n ≥ 1`,
`ou*(n) ≡ ±c_ω(n) (mod 4)`. -/
theorem assistlem2 {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    (ouStar n : ℤ) ≡ cOmega n [ZMOD 4] ∨ (ouStar n : ℤ) ≡ -cOmega n [ZMOD 4] := by
  let _ : TopologicalSpace ℤ := ⊥
  obtain ⟨t, rfl⟩ := hodd
  have hfine := ouStar_odd_modEq_fine t
  rw [fine_identity ℤ] at hfine
  rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    rw [show 2 * (m + m) + 1 = 4 * m + 1 by omega] at hfine ⊢
    rw [coeff_X_mul_fine_rhs_four_add_one] at hfine
    exact hfine.trans (assistlem0_part1 m).symm
  · set m' := m + 1
    have hm'_pos : 1 ≤ m' := by omega
    rw [show 2 * (2 * m + 1) + 1 = 4 * m' - 1 by omega] at hfine ⊢
    rw [coeff_X_mul_fine_rhs_four_sub_one m' hm'_pos] at hfine
    have hrec := (assistlem0 hm'_pos).2.2.2
    rcases Int.units_eq_one_or (Int.negOnePow (m' : ℤ)) with hu | hu
    · left
      rw [hu, Units.val_one, one_mul] at hrec
      exact hfine.trans hrec.symm
    · right
      rw [hu, Units.val_neg, Units.val_one, neg_one_mul] at hrec
      have hneg : cOmega m' ≡ -cOmega (4 * m' - 1) [ZMOD 4] := by
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hrec
        exact Int.modEq_iff_dvd.mpr ⟨k, by linarith⟩
      exact hfine.trans hneg

end AssistLem2

/-! ### Bringmann--Lovejoy Parity Theorem (`\label{thm:BLparity}`) -/

section BringmannLovejoyParity

private lemma two_dvd_coeff_odd_qPochhammer_sq (n m : ℕ) :
    (2 : ℤ) ∣ coeff (2 * m + 1) (qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n ^ 2) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hrec : qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) (n + 1) ^ 2 =
        qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n ^ 2 +
          (2 : ℕ) • ((X : ℤ⟦X⟧) ^ (2 * n + 1) * qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n ^ 2) +
          (X : ℤ⟦X⟧) ^ (4 * n + 2) * qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) n ^ 2 := by
      rw [qPochhammer_succ_right, neg_mul, sub_neg_eq_add, ← pow_mul, ← pow_succ']
      have hsq : (1 + (X : ℤ⟦X⟧) ^ (2 * n + 1)) ^ 2 =
          1 + 2 * (X : ℤ⟦X⟧) ^ (2 * n + 1) + (X : ℤ⟦X⟧) ^ (4 * n + 2) := by
        rw [show 4 * n + 2 = (2 * n + 1) + (2 * n + 1) by omega, pow_add]
        ring
      rw [mul_pow, hsq]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [hrec, map_add, map_add, map_nsmul, coeff_X_pow_mul', coeff_X_pow_mul']
    refine dvd_add (dvd_add (ih m) (dvd_mul_right 2 _)) ?_
    split_ifs with hle
    · have hidx : 2 * m + 1 - (4 * n + 2) = 2 * (m - (2 * n + 1)) + 1 := by omega
      rw [hidx]
      exact ih (m - (2 * n + 1))
    · exact dvd_zero 2

private lemma even_ouStar_of_even {n : ℕ} (heven : Even n) : Even (ouStar n) := by
  let _ : TopologicalSpace ℤ := ⊥
  obtain ⟨t, rfl⟩ := heven
  have hou : (ouStar (t + t) : ℤ) = coeff (t + t) (ouStarSeries ℤ) :=
    (coeff_ouStarSeries ℤ (t + t)).symm
  rw [ouStarSeries_eq_tsum ℤ] at hou
  have hsum : HasSum (fun k : ℕ ↦ (X : ℤ⟦X⟧) ^ (2 * k + 1) *
      qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) k ^ 2)
      (mk fun m ↦ ∑ k ∈ Finset.range (m + 1),
        coeff m ((X : ℤ⟦X⟧) ^ (2 * k + 1) * qPochhammer (-X : ℤ⟦X⟧) (X ^ 2) k ^ 2)) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro m; rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    rw [coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ by omega)]
  rw [hsum.tsum_eq, coeff_mk] at hou
  have hdvd : (2 : ℤ) ∣ (ouStar (t + t) : ℤ) := by
    rw [hou]
    refine Finset.dvd_sum fun k _ ↦ ?_
    rw [coeff_X_pow_mul']
    split_ifs with hle
    · have hidx : t + t - (2 * k + 1) = 2 * (t - k - 1) + 1 := by omega
      rw [hidx]
      exact two_dvd_coeff_odd_qPochhammer_sq k (t - k - 1)
    · exact dvd_zero 2
  obtain ⟨c, hc⟩ := hdvd
  exact ⟨c.toNat, by omega⟩

private lemma even_cOmega_of_even {m : ℕ} (hm : 1 ≤ m) (heven : Even m) :
    Even (cOmega m).natAbs := by
  obtain ⟨r, rfl⟩ := heven
  have hmod : (r + r) % 8 = 0 ∨ (r + r) % 8 = 2 ∨ (r + r) % 8 = 4 ∨ (r + r) % 8 = 6 := by omega
  rcases hmod with h0 | h2 | h4 | h6
  · set q := (r + r) / 8
    have hcongr := (assistlem0 (by omega : 1 ≤ q + 1)).2.2.1
    rw [show 8 * (q + 1) - 8 = 8 * q by omega, show q + 1 - 1 = q by omega] at hcongr
    rw [show r + r = 8 * q by omega]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr
    have hdvd : (2 : ℤ) ∣ cOmega (8 * q) := ⟨cPsi q - 2 * k, by linarith⟩
    exact Int.natAbs_even.mpr (even_iff_two_dvd.mpr hdvd)
  · set q := (r + r) / 8
    have hcongr := (assistlem0 (by omega : 1 ≤ q + 1)).2.1
    rw [show 8 * (q + 1) - 6 = 8 * q + 2 by omega, show q + 1 - 1 = q by omega] at hcongr
    rw [show r + r = 8 * q + 2 by omega]
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr
    have hdvd : (2 : ℤ) ∣ cOmega (8 * q + 2) := ⟨c2 q - 2 * k, by linarith⟩
    exact Int.natAbs_even.mpr (even_iff_two_dvd.mpr hdvd)
  · set q := (r + r) / 8
    rw [show r + r = 8 * q + 4 by omega]
    obtain ⟨k, hk⟩ := (thm_apsy q).1
    exact Int.natAbs_even.mpr (even_iff_two_dvd.mpr ⟨2 * k, by omega⟩)
  · set q := (r + r) / 8
    rw [show r + r = 8 * q + 6 by omega]
    obtain ⟨k, hk⟩ := (thm_apsy q).2
    exact Int.natAbs_even.mpr (even_iff_two_dvd.mpr ⟨2 * k, by omega⟩)

private lemma natAbs_le_pentagonal (k : ℤ) : k.natAbs ≤ pentagonal k := by
  have h2 : 2 * (pentagonal k : ℤ) = k * (3 * k - 1) := two_mul_natCast_pentagonal k
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast] at h2 ⊢
    rcases n with _ | _ | r
    · simp
    · simp [pentagonal_def]
    · by_contra hlt; push Not at hlt; zify at hlt; push_cast at h2 hlt; nlinarith
  | negSucc n =>
    simp only [Int.natAbs_negSucc]
    rcases n with _ | r
    · simp [pentagonal_def]
    · by_contra hlt; push Not at hlt; zify at hlt
      simp only [Int.negSucc_eq] at h2 hlt; push_cast at h2 hlt; nlinarith

private lemma odd_c1_iff_isSquare_six_mul_add_one (m : ℕ) :
    Odd (c1 m).natAbs ↔ IsSquare (6 * m + 1) := by
  classical
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hz2 : ((c1 m : ℤ) : ZMod 2) =
      coeff m (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2))) := by
    rw [c1_def, intCast_coeff_zmod 2]
    have hu : IsUnit (pentagonalSeries ℤ ^ 2) := (isUnit_pentagonalSeries ℤ).pow 2
    rw [_root_.map_mul (PowerSeries.map _), map_pow, map_expand, map_pentagonalSeries,
      map_ringInverse_of_isUnit _ hu, map_pow, map_pentagonalSeries]
    set E1 := pentagonalSeries (ZMod 2)
    set E2 := expand 2 (NeZero.ne 2) E1
    have hE1_2 : E1 ^ 2 = E2 := by
      simpa [one_mul, mul_one] using expand_pentagonalSeries_sq_zmod2 (NeZero.ne 1) 1
    have hE2_2 : E2 ^ 2 = expand 4 (NeZero.ne 4) E1 := by
      simpa [one_mul, mul_one] using expand_pentagonalSeries_sq_zmod2 (NeZero.ne 2) 1
    rw [hE1_2, ← hE2_2]
    have hu2 : IsUnit E2 := isUnit_expand_pentagonalSeries (ZMod 2) (NeZero.ne 2)
    calc coeff m (E2 ^ 3 * Ring.inverse E2)
        = coeff m (E2 ^ 2 * (E2 * Ring.inverse E2)) := by ring_nf
      _ = coeff m (E2 ^ 2) := by rw [Ring.mul_inverse_cancel _ hu2, mul_one]
  have hcoeff4 : coeff m (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2))) =
      if ∃ k : ℤ, 4 * pentagonal k = m then 1 else 0 := by
    have hexp4 : expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 2)) =
        ∑' k : ℤ, (X : (ZMod 2)⟦X⟧) ^ (4 * pentagonal k) := by
      rw [lem2_euler_pentagonal (ZMod 2),
        expand_tsum (WithPiTopology.hasSum_pentagonalSeries (ZMod 2)).summable 4 (NeZero.ne 4)]
      congr 1; funext k
      have hz2_neg : (Int.negOnePow k : (ZMod 2)⟦X⟧) = 1 := by
        rcases Int.units_eq_one_or k.negOnePow with h | h
        · simp [h]
        · rw [h]; ext n; simp [coeff_one]
      rw [hz2_neg, one_mul, map_pow, expand_X, ← pow_mul]
    have hdvd : ∀ d : ℕ, ∃ B : ℕ, ∀ k : ℤ, B ≤ k.natAbs →
        X ^ (d + 1) ∣ (X : (ZMod 2)⟦X⟧) ^ (4 * pentagonal k) := fun d ↦
      ⟨d + 1, fun k hk ↦ pow_dvd_pow (X : (ZMod 2)⟦X⟧) (by have := natAbs_le_pentagonal k; omega)⟩
    have hfin := coeff_tsum_int_eq_sum_Icc (R := ZMod 2)
      (f := fun k : ℤ ↦ (X : (ZMod 2)⟦X⟧) ^ (4 * pentagonal k)) hdvd m (m + 1) (fun k hk ↦ by
        rw [coeff_X_pow, ite_eq_right_iff]
        intro heq; have := natAbs_le_pentagonal k; omega)
    rw [hexp4, hfin]
    have hinj : Set.InjOn (fun k : ℤ ↦ 4 * pentagonal k) (Finset.Icc (-(m + 1 : ℤ)) (m + 1)) := by
      intro a _ b _ hab
      dsimp only at hab
      have h2a := two_mul_natCast_pentagonal a
      have h2b := two_mul_natCast_pentagonal b
      have heq : a * (3 * a - 1) = b * (3 * b - 1) := by omega
      have hsq : (6 * a - 1) ^ 2 = (6 * b - 1) ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> omega
    by_cases hex : ∃ k : ℤ, 4 * pentagonal k = m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hex h)]
      obtain ⟨k₀, hk₀⟩ := hex
      have hk₀_mem : k₀ ∈ Finset.Icc (-(m + 1 : ℤ)) (m + 1) := by
        rw [Finset.mem_Icc]
        have := natAbs_le_pentagonal k₀
        omega
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k hk hkne
        rw [coeff_X_pow, ite_eq_right_iff]
        intro heq; exact absurd (hinj hk hk₀_mem (heq.symm.trans hk₀.symm)) hkne
      · intro hnot; exact absurd hk₀_mem hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hex)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [coeff_X_pow, ite_eq_right_iff]
      intro heq; exact absurd ⟨k, heq.symm⟩ hex
  have hodd_iff : Odd (c1 m).natAbs ↔ ((c1 m : ℤ) : ZMod 2) = 1 := by
    rw [Int.natAbs_odd, Int.odd_iff]
    constructor
    · intro h
      have hmod : (c1 m : ℤ) % 2 = 1 % 2 := by omega
      have := (ZMod.intCast_eq_intCast_iff (c1 m) 1 2).mpr hmod
      simpa using this
    · intro h
      have hmod := (ZMod.intCast_eq_intCast_iff (c1 m) 1 2).mp (by simpa using h)
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
      omega
  rw [hodd_iff, hz2, hcoeff4]
  constructor
  · intro h
    split_ifs at h with hex
    · obtain ⟨k, hk⟩ := hex
      have h2k := two_mul_natCast_pentagonal k
      have hsq : (6 * (m : ℤ) + 1) = (6 * k - 1) ^ 2 := by
        have : 2 * (pentagonal k : ℤ) = k * (3 * k - 1) := h2k
        have hm' : 4 * (pentagonal k : ℤ) = (m : ℤ) := by exact_mod_cast hk
        linarith
      refine ⟨(6 * k - 1).natAbs, ?_⟩
      zify
      rw [← sq, sq_abs]
      linarith
    · exact absurd h (by decide)
  · rintro ⟨r, hr⟩
    have hr_odd : r % 2 = 1 := by
      have : (r * r) % 2 = 1 := by rw [← hr]; omega
      rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with h0 | h1
      · have : (r * r) % 2 = 0 := by rw [Nat.mul_mod, h0]
        omega
      · exact h1
    have hr_nd3 : r % 3 ≠ 0 := by
      intro h0
      have : r = 3 * (r / 3) := by omega
      have : r * r = 3 * (3 * (r / 3) * (r / 3)) := by
        calc r * r = (3 * (r / 3)) * (3 * (r / 3)) := by rw [← ‹r = 3 * (r / 3)›]
          _ = 3 * (3 * (r / 3) * (r / 3)) := by ring
      omega
    have hex : ∃ k : ℤ, 4 * pentagonal k = m := by
      rcases (by omega : r % 6 = 1 ∨ r % 6 = 5) with h1 | h5
      · refine ⟨-((r / 6 : ℕ) : ℤ), ?_⟩
        have h2k := two_mul_natCast_pentagonal (-((r / 6 : ℕ) : ℤ))
        have hr_eq : (r : ℤ) = 6 * ((r / 6 : ℕ) : ℤ) + 1 := by omega
        have hm' : 6 * (m : ℤ) + 1 = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr
        have hp' : 4 * (pentagonal (-((r / 6 : ℕ) : ℤ)) : ℤ) = (m : ℤ) := by
          nlinarith
        exact_mod_cast hp'
      · refine ⟨((r / 6 + 1 : ℕ) : ℤ), ?_⟩
        have h2k := two_mul_natCast_pentagonal ((r / 6 + 1 : ℕ) : ℤ)
        have hr_eq : (r : ℤ) = 6 * ((r / 6 + 1 : ℕ) : ℤ) - 1 := by omega
        have hm' : 6 * (m : ℤ) + 1 = (r : ℤ) * (r : ℤ) := by exact_mod_cast hr
        have hp' : 4 * (pentagonal ((r / 6 + 1 : ℕ) : ℤ) : ℤ) = (m : ℤ) := by
          nlinarith
        exact_mod_cast hp'
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hex h)]

/-- **Bringmann--Lovejoy Parity Theorem** (`\label{thm:BLparity}`, lines 234–236):
for every `n ≥ 1`, `ou*(n)` is odd if and only if `6n - 2` is a square. -/
theorem thm_BLparity {n : ℕ} (hn : 1 ≤ n) : Odd (ouStar n) ↔ IsSquare (6 * n - 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with hev | hodd
    · refine ⟨fun h ↦ absurd h (Nat.not_odd_iff_even.mpr (even_ouStar_of_even hev)), ?_⟩
      rintro ⟨r, hr⟩
      obtain ⟨k, rfl⟩ := hev
      have hr2 : (r * r) % 4 = 2 := by omega
      have hr4 : r % 4 < 4 := Nat.mod_lt r (by decide)
      interval_cases hmod : r % 4 <;>
        (have hmul := Nat.mul_mod r r 4; rw [hmod] at hmul; omega)
    · obtain ⟨t, rfl⟩ := hodd
      rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hcongr := ouStar_odd_modEq_fine (m + m)
        rw [fine_identity ℤ, show 2 * (m + m) + 1 = 4 * m + 1 by omega,
          coeff_X_mul_fine_rhs_four_add_one] at hcongr
        have hodd_iff : Odd (ouStar (4 * m + 1)) ↔ Odd (c1 m).natAbs := by
          rw [Int.natAbs_odd, Int.odd_iff, Nat.odd_iff]
          obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr
          omega
        have hsq_iff : IsSquare (6 * (4 * m + 1) - 2) ↔ IsSquare (6 * m + 1) := by
          rw [show 6 * (4 * m + 1) - 2 = 4 * (6 * m + 1) by omega]
          constructor
          · rintro ⟨r, hr⟩
            have h2r : 2 ∣ r := by
              have : 2 ∣ r * r := ⟨2 * (6 * m + 1), by linarith⟩
              exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two (by rwa [sq])
            obtain ⟨s, rfl⟩ := h2r
            exact ⟨s, by nlinarith⟩
          · rintro ⟨s, hs⟩
            exact ⟨2 * s, by nlinarith⟩
        rw [show 2 * (m + m) + 1 = 4 * m + 1 by omega, hodd_iff, hsq_iff,
          odd_c1_iff_isSquare_six_mul_add_one]
      · set m' := m + 1
        have hm'_pos : 1 ≤ m' := by omega
        have hm'_lt : m' < 2 * (2 * m + 1) + 1 := by omega
        have hcongr := ouStar_odd_modEq_fine (2 * m + 1)
        rw [fine_identity ℤ, show 2 * (2 * m + 1) + 1 = 4 * m' - 1 by omega,
          coeff_X_mul_fine_rhs_four_sub_one m' hm'_pos] at hcongr
        have hodd_iff : Odd (ouStar (4 * m' - 1)) ↔ Odd (cOmega m').natAbs := by
          rw [Int.natAbs_odd, Int.odd_iff, Nat.odd_iff]
          obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hcongr
          omega
        have hsq_iff : IsSquare (6 * (4 * m' - 1) - 2) ↔ IsSquare (6 * m' - 2) := by
          rw [show 6 * (4 * m' - 1) - 2 = 4 * (6 * m' - 2) by omega]
          constructor
          · rintro ⟨r, hr⟩
            have h2r : 2 ∣ r := by
              have : 2 ∣ r * r := ⟨2 * (6 * m' - 2), by linarith⟩
              exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two (by rwa [sq])
            obtain ⟨s, rfl⟩ := h2r
            exact ⟨s, by nlinarith⟩
          · rintro ⟨s, hs⟩
            exact ⟨2 * s, by nlinarith⟩
        rw [show 2 * (2 * m + 1) + 1 = 4 * m' - 1 by omega, hodd_iff, hsq_iff,
          ← ih m' hm'_lt hm'_pos]
        rcases Nat.even_or_odd m' with hm'_ev | hm'_odd
        · exact ⟨fun h ↦ absurd h (Nat.not_odd_iff_even.mpr (even_cOmega_of_even hm'_pos hm'_ev)),
            fun h ↦ absurd h (Nat.not_odd_iff_even.mpr (even_ouStar_of_even hm'_ev))⟩
        · have h2 := assistlem2 hm'_pos hm'_odd
          rw [Int.natAbs_odd, Int.odd_iff, Nat.odd_iff]
          rcases h2 with h | h <;> obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h <;> omega

end BringmannLovejoyParity

end Papers.arxiv_2610_20135
