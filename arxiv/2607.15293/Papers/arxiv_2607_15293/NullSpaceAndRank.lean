module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Fauber, Alireza Moradzadeh, "Structure
   of the Circular-Dyadic Convolution Error", arXiv:2607.15293 (v1),
   https://arxiv.org/abs/2607.15293v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2607_15293.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Null-Space Structure and Generic Rank of the Error Operator

This module formalizes Section 4.3, Theorem 6,
and Appendices B–C of Fauber and
Moradzadeh, *Structure of the Circular-Dyadic Convolution Error* (`arXiv:2607.15293v1`), over
standard Lean axioms.

## Main declarations

- **Least significant 1-bit `lsb` and universal zero-error subspace**:
  `lsb`, `pow_lsb_dvd`, `not_pow_succ_lsb_dvd`, `lsb_eq_iff`, `lsb_lt_of_lt_two_pow`,
  `lsb_two_pow_mul_odd`, `zeroErrorBasisVec`, `zeroErrorSubspace`,
  `zeroErrorBasisVec_linearIndependent`, `finrank_zeroErrorSubspace`.
- **Kernel membership of basis vectors and upper rank bound (Appendix B)**:
  `errorMatrix_mulVec_zeroErrorBasisVec`, `zeroErrorSubspace_le_ker`,
  `finrank_ker_errorMatrix_ge`, `rank_errorMatrix_le`.
- **Mismatch group and orbit structure (Appendix C, Step 2)**:
  `mismatchGroup`, `lsb_rho`, `orbit_mismatchGroup_zero`, `orbit_mismatchGroup_of_ne_zero`,
  `mem_zeroErrorSubspace_iff_orbit_const`.
- **Symbolic rank, minor polynomial, and generic rank theorem (Appendix C & Theorem 6)**:
  `symbolicErrorMatrix`, `finrank_ker_symbolicErrorMatrix`, `rank_symbolicErrorMatrix`,
  `exists_nonzero_poly_rank_errorMatrix`, `volume_rank_errorMatrix_ne_eq_zero`,
  `volume_ker_errorMatrix_ne_eq_zero`.
- **Zero-error filter characterization and concrete numerical witnesses**:
  `errorMatrix_eq_zero_iff_mem_zeroErrorSubspace`, `rank_errorMatrix_nonGeneric_four`,
  `rank_errorMatrix_ramp_four`, `rank_errorMatrix_ramp_eight`.

## Source correspondence

- Section 4.3: `lsb`, `zeroErrorBasisVec`, `zeroErrorSubspace`,
  `zeroErrorBasisVec_linearIndependent`, `finrank_zeroErrorSubspace`.
- Appendix B: `errorMatrix_mulVec_zeroErrorBasisVec`,
  `zeroErrorSubspace_le_ker`, `finrank_ker_errorMatrix_ge`, `rank_errorMatrix_le`.
- Appendix C Step 2: `mismatchGroup`, `lsb_rho`,
  `orbit_mismatchGroup_zero`, `orbit_mismatchGroup_of_ne_zero`,
  `mem_zeroErrorSubspace_iff_orbit_const`.
- Appendix C Step 1, Conclusion, and Theorem 6:
  `symbolicErrorMatrix`, `finrank_ker_symbolicErrorMatrix`, `rank_symbolicErrorMatrix`,
  `exists_nonzero_poly_rank_errorMatrix`, `volume_rank_errorMatrix_ne_eq_zero`,
  `volume_ker_errorMatrix_ne_eq_zero`.
- Section 4.3 Remark (Non-generic filters) and Appendix C Remark (Numerical illustration):
  `errorMatrix_eq_zero_iff_mem_zeroErrorSubspace`, `rank_errorMatrix_nonGeneric_four`,
  `rank_errorMatrix_ramp_four`, `rank_errorMatrix_ramp_eight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15293

open scoped BigOperators Matrix

/-! ### Least Significant 1-Bit and Universal Zero-Error Subspace -/

section LeastSignificantBit

/-- Position `p` of the least significant `1`-bit of `j` (so `2 ^ p ∣ j` and `¬ (2 ^ (p + 1) ∣ j)`),
returning `0` when `j = 0`. -/
def lsb (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j % 2 = 1 then 0 else lsb (j / 2) + 1

/-- Definitional unfolding of `lsb`. -/
theorem lsb_def (j : ℕ) :
    lsb j = if j = 0 then 0 else if j % 2 = 1 then 0 else lsb (j / 2) + 1 := by
  rw [lsb]

/-- `lsb 0 = 0`. -/
@[simp]
theorem lsb_zero : lsb 0 = 0 := by
  rw [lsb_def]; simp

/-- Any odd natural number has least significant `1`-bit at position `0`. -/
theorem lsb_of_odd {j : ℕ} (hj : Odd j) : lsb j = 0 := by
  have hne : j ≠ 0 := by rintro rfl; simp at hj
  rw [lsb_def]; simp [hne, Nat.odd_iff.mp hj]

/-- Multiplying a nonzero natural number by `2` shifts `lsb` by `+ 1`. -/
theorem lsb_two_mul {j : ℕ} (hj : j ≠ 0) : lsb (2 * j) = lsb j + 1 := by
  have hne : 2 * j ≠ 0 := by omega
  rw [lsb_def]; simp [hne]

/-- `2 ^ lsb j` divides `j` for every nonzero `j`. -/
theorem pow_lsb_dvd {j : ℕ} (hj : j ≠ 0) : 2 ^ lsb j ∣ j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hmod : j % 2 = 1
    · rw [lsb_def]; simp only [hj, ↓reduceIte, hmod, pow_zero]; exact one_dvd j
    · have hj2 : j / 2 ≠ 0 := by omega
      have hlt : j / 2 < j := Nat.div_lt_self (Nat.pos_of_ne_zero hj) (by decide)
      have heq : j = 2 * (j / 2) := by omega
      rw [lsb_def]; simp only [hj, ↓reduceIte, hmod]; rw [pow_succ']
      have hdvd : 2 * 2 ^ lsb (j / 2) ∣ 2 * (j / 2) :=
        Nat.mul_dvd_mul_left 2 (ih (j / 2) hlt hj2)
      rwa [← heq] at hdvd

/-- `2 ^ (lsb j + 1)` does not divide `j` for every nonzero `j`. -/
theorem not_pow_succ_lsb_dvd {j : ℕ} (hj : j ≠ 0) : ¬ (2 ^ (lsb j + 1) ∣ j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hmod : j % 2 = 1
    · rw [lsb_def]; simp only [hj, ↓reduceIte, hmod, zero_add, pow_one]; omega
    · have hj2 : j / 2 ≠ 0 := by omega
      have hlt : j / 2 < j := Nat.div_lt_self (Nat.pos_of_ne_zero hj) (by decide)
      have heq : j = 2 * (j / 2) := by omega
      rw [lsb_def]; simp only [hj, ↓reduceIte, hmod]; rw [pow_succ']
      have hndvd : ¬ (2 * 2 ^ (lsb (j / 2) + 1) ∣ 2 * (j / 2)) := by
        rw [Nat.mul_dvd_mul_iff_left (by decide)]
        exact ih (j / 2) hlt hj2
      rwa [← heq] at hndvd

/-- Characterization of `lsb j = p` for nonzero `j`: `2 ^ p ∣ j` and `¬ (2 ^ (p + 1) ∣ j)`. -/
theorem lsb_eq_iff {j : ℕ} (hj : j ≠ 0) (p : ℕ) :
    lsb j = p ↔ 2 ^ p ∣ j ∧ ¬ (2 ^ (p + 1) ∣ j) := by
  constructor
  · rintro rfl; exact ⟨pow_lsb_dvd hj, not_pow_succ_lsb_dvd hj⟩
  · rintro ⟨hdvd, hndvd⟩
    by_contra hne
    rcases lt_trichotomy (lsb j) p with hlt | rfl | hgt
    · exact not_pow_succ_lsb_dvd hj (dvd_trans (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hlt)) hdvd)
    · exact hne rfl
    · exact hndvd (dvd_trans (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hgt)) (pow_lsb_dvd hj))

/-- For nonzero `j < 2 ^ m`, `lsb j < m`. -/
theorem lsb_lt_of_lt_two_pow {j m : ℕ} (hj : j ≠ 0) (hlt : j < 2 ^ m) : lsb j < m := by
  by_contra hge
  have hpow : 2 ^ m ≤ 2 ^ lsb j := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hge)
  have hdvd : 2 ^ lsb j ≤ j := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) (pow_lsb_dvd hj)
  omega

/-- For any `p` and odd `d`, `lsb (2 ^ p * d) = p`. -/
theorem lsb_two_pow_mul_odd (p d : ℕ) (hd : Odd d) : lsb (2 ^ p * d) = p := by
  induction p with
  | zero => rw [pow_zero, one_mul]; exact lsb_of_odd hd
  | succ p ih =>
    have hd_ne : d ≠ 0 := by rintro rfl; simp at hd
    have hmul : 2 ^ (p + 1) * d = 2 * (2 ^ p * d) := by ring
    rw [hmul, lsb_two_mul (Nat.mul_ne_zero (by positivity) hd_ne), ih]

private lemma odd_div_two_pow_lsb {j : ℕ} (hj : j ≠ 0) : Odd (j / 2 ^ lsb j) := by
  rw [Nat.odd_iff]
  by_contra hne
  rcases pow_lsb_dvd hj with ⟨d, hd⟩
  have hdiv : j / 2 ^ lsb j = d := by
    conv_lhs => arg 1; rw [hd]
    exact Nat.mul_div_cancel_left d (Nat.two_pow_pos _)
  have h2 : 2 ∣ d := by omega
  rcases h2 with ⟨k, hk⟩
  apply not_pow_succ_lsb_dvd hj
  refine ⟨k, ?_⟩
  conv_lhs => rw [hd, hk]
  rw [pow_succ]; ring

private lemma mul_div_two_pow_lsb_eq {j : ℕ} (hj : j ≠ 0) : 2 ^ lsb j * (j / 2 ^ lsb j) = j :=
  Nat.mul_div_cancel' (pow_lsb_dvd hj)

/-- Basis vectors `b_0, f_0, ..., f_{m-1}` of the universal zero-error subspace over a
semiring `R`. -/
def zeroErrorBasisOver (R : Type*) [Semiring R] {m : ℕ} (i : Fin (m + 1)) : Fin (2 ^ m) → R :=
  if i.val = 0 then Pi.single ⟨0, by positivity⟩ 1
  else fun j ↦ if j.val ≠ 0 ∧ lsb j.val = i.val - 1 then 1 else 0

/-- The `m + 1` spanning vectors `b_0, f_0, ..., f_{m-1}` of the universal zero-error subspace in
`Fin (2 ^ m) → ℝ`. -/
def zeroErrorBasisVec {m : ℕ} (i : Fin (m + 1)) : Fin (2 ^ m) → ℝ :=
  zeroErrorBasisOver ℝ i

/-- Definitional unfolding of `zeroErrorBasisVec`. -/
theorem zeroErrorBasisVec_def {m : ℕ} (i : Fin (m + 1)) :
    zeroErrorBasisVec i =
      if i.val = 0 then Pi.single ⟨0, by positivity⟩ 1
      else fun j ↦ if j.val ≠ 0 ∧ lsb j.val = i.val - 1 then 1 else 0 := rfl

/-- Evaluation of `zeroErrorBasisVec 0`. -/
@[simp]
theorem zeroErrorBasisVec_zero {m : ℕ} :
    zeroErrorBasisVec (0 : Fin (m + 1)) = Pi.single ⟨0, by positivity⟩ 1 := rfl

/-- Evaluation of `zeroErrorBasisVec p.succ` for `p : Fin m`. -/
@[simp]
theorem zeroErrorBasisVec_succ {m : ℕ} (p : Fin m) (j : Fin (2 ^ m)) :
    zeroErrorBasisVec p.succ j = if j.val ≠ 0 ∧ lsb j.val = p.val then 1 else 0 := rfl

private def basisPivot {m : ℕ} (i : Fin (m + 1)) : Fin (2 ^ m) :=
  if h : i.val = 0 then ⟨0, by positivity⟩
  else ⟨2 ^ (i.val - 1), Nat.pow_lt_pow_right (by decide) (by omega)⟩

private lemma zeroErrorBasisOver_pivot (R : Type*) [Semiring R] {m : ℕ} (i' i : Fin (m + 1)) :
    zeroErrorBasisOver R i' (basisPivot i) = if i' = i then 1 else 0 := by
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi; subst hi0
    simp only [basisPivot, ↓reduceDIte, zeroErrorBasisOver, Fin.val_zero]
    by_cases hi' : i'.val = 0
    · have hi'0 : i' = 0 := Fin.ext hi'; subst hi'0; simp
    · simp [hi', show i' ≠ 0 from fun h ↦ hi' (congrArg Fin.val h)]
  · have hp_lt : i.val - 1 < m := by omega
    have hpiv : basisPivot i = ⟨2 ^ (i.val - 1), Nat.pow_lt_pow_right (by decide) hp_lt⟩ := by
      simp [basisPivot, hi]
    rw [hpiv]
    have hlsb : lsb (2 ^ (i.val - 1)) = i.val - 1 := by
      simpa using lsb_two_pow_mul_odd (i.val - 1) 1 odd_one
    by_cases hi' : i'.val = 0
    · simp [zeroErrorBasisOver, hi', show i' ≠ i from fun h ↦ hi (h ▸ hi'), Fin.ext_iff]
    · by_cases heq : i' = i
      · subst heq; simp [zeroErrorBasisOver, hi, hlsb]
      · have hval_ne : i'.val - 1 ≠ i.val - 1 := fun h ↦ heq (Fin.ext (by omega))
        simp [zeroErrorBasisOver, hi', heq, hlsb, Ne.symm hval_ne]

/-- Linear independence of `zeroErrorBasisOver R` over any ring `R`. -/
theorem zeroErrorBasisOver_linearIndependent (R : Type*) [Ring R] (m : ℕ) :
    LinearIndependent R (zeroErrorBasisOver R (m := m)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrFun hc (basisPivot i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    zeroErrorBasisOver_pivot] at h
  simpa using h

/-- Linear independence of `b_0, f_0, ..., f_{m-1}` in `Fin (2 ^ m) → ℝ`. -/
theorem zeroErrorBasisVec_linearIndependent (m : ℕ) :
    LinearIndependent ℝ (zeroErrorBasisVec (m := m)) :=
  zeroErrorBasisOver_linearIndependent ℝ m

/-- The universal zero-error subspace `span {b_0, f_0, ..., f_{m-1}} ⊆ ℝ^{2^m}`. -/
def zeroErrorSubspace (m : ℕ) : Submodule ℝ (Fin (2 ^ m) → ℝ) :=
  Submodule.span ℝ (Set.range (zeroErrorBasisVec (m := m)))

/-- The universal zero-error subspace has dimension `m + 1`. -/
theorem finrank_zeroErrorSubspace (m : ℕ) :
    Module.finrank ℝ (zeroErrorSubspace m) = m + 1 := by
  rw [zeroErrorSubspace, finrank_span_eq_card (zeroErrorBasisVec_linearIndependent m),
    Fintype.card_fin]

end LeastSignificantBit

/-! ### Bitwise Decomposition Helpers and Appendix B Kernel Proof -/

section AppendixB

private lemma nat_add_two_pow_mul_mod {p K a X : ℕ} (ha : a < 2 ^ p) (hK : 0 < K) :
    (a + 2 ^ p * X) % (2 ^ p * K) = a + 2 ^ p * (X % K) := by
  have hdiv : X = K * (X / K) + X % K := (Nat.div_add_mod X K).symm
  have hrew : a + 2 ^ p * X = (a + 2 ^ p * (X % K)) + (2 ^ p * K) * (X / K) := by
    conv_lhs => rw [hdiv]
    ring
  have hrem_lt : X % K < K := Nat.mod_lt X hK
  have hbound : a + 2 ^ p * (X % K) < 2 ^ p * K := by
    calc
      a + 2 ^ p * (X % K) < 2 ^ p + 2 ^ p * (X % K) := by omega
      _ = 2 ^ p * (X % K + 1) := by ring
      _ ≤ 2 ^ p * K := Nat.mul_le_mul_left (2 ^ p) hrem_lt
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]

private lemma two_mul_xor_two_mul {r₁ r₂ : ℕ} (hr₁ : r₁ < 2) (hr₂ : r₂ < 2) (x y : ℕ) :
    (r₁ + 2 * x) ^^^ (r₂ + 2 * y) = (r₁ ^^^ r₂) + 2 * (x ^^^ y) := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases k with
  | zero =>
    simp only [Nat.testBit_zero]
    interval_cases r₁ <;> interval_cases r₂
    all_goals first | (simp [Nat.xor_mod_two_eq]; done) | (simp [Nat.xor_mod_two_eq]; omega)
  | succ k =>
    have hd1 : (r₁ + 2 * x) / 2 = x := by omega
    have hd2 : (r₂ + 2 * y) / 2 = y := by omega
    have hd3 : ((r₁ ^^^ r₂) + 2 * (x ^^^ y)) / 2 = x ^^^ y := by
      interval_cases r₁ <;> interval_cases r₂
      all_goals (simp only [Nat.zero_xor, Nat.xor_zero, Nat.xor_self]; omega)
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hd1, hd2, hd3,
      Nat.testBit_xor]

private lemma nat_add_two_pow_mul_xor {p a b c d : ℕ} (ha : a < 2 ^ p) (hc : c < 2 ^ p) :
    (a + 2 ^ p * b) ^^^ (c + 2 ^ p * d) = (a ^^^ c) + 2 ^ p * (b ^^^ d) := by
  induction p generalizing a b c d with
  | zero =>
    have ha0 : a = 0 := by omega
    have hc0 : c = 0 := by omega
    subst ha0; subst hc0; simp
  | succ p ih =>
    have ha2 : a / 2 < 2 ^ p := by omega
    have hc2 : c / 2 < 2 ^ p := by omega
    have ha_div : a = a % 2 + 2 * (a / 2) := (Nat.mod_add_div a 2).symm
    have hc_div : c = c % 2 + 2 * (c / 2) := (Nat.mod_add_div c 2).symm
    have h1 : a + 2 ^ (p + 1) * b = a % 2 + 2 * (a / 2 + 2 ^ p * b) := by
      conv_lhs => rw [ha_div, pow_succ']
      ring
    have h2 : c + 2 ^ (p + 1) * d = c % 2 + 2 * (c / 2 + 2 ^ p * d) := by
      conv_lhs => rw [hc_div, pow_succ']
      ring
    have h3 : (a ^^^ c) + 2 ^ (p + 1) * (b ^^^ d) =
        (a % 2 ^^^ c % 2) + 2 * ((a / 2 ^^^ c / 2) + 2 ^ p * (b ^^^ d)) := by
      have hxor_split : a ^^^ c = (a % 2 ^^^ c % 2) + 2 * (a / 2 ^^^ c / 2) := by
        conv_lhs => rw [ha_div, hc_div]
        exact two_mul_xor_two_mul (Nat.mod_lt a (by decide)) (Nat.mod_lt c (by decide)) _ _
      conv_lhs => rw [hxor_split, pow_succ']
      ring
    rw [h1, h2, h3, two_mul_xor_two_mul (Nat.mod_lt a (by decide)) (Nat.mod_lt c (by decide)),
      ih ha2 hc2]

private lemma add_mod_left_inj {K r a b : ℕ} (ha : a < K) (hb : b < K)
    (heq : (r + a) % K = (r + b) % K) : a = b := by
  have hK : 0 < K := by omega
  have hsplit : r = K * (r / K) + r % K := (Nat.div_add_mod r K).symm
  have hs1 : r + a = (r % K + a) + K * (r / K) := by
    conv_lhs => rw [hsplit]
    ring
  have hs2 : r + b = (r % K + b) + K * (r / K) := by
    conv_lhs => rw [hsplit]
    ring
  rw [hs1, hs2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at heq
  have hr_lt : r % K < K := Nat.mod_lt r hK
  have h1 : (r % K + a) % K = if r % K + a < K then r % K + a else r % K + a - K := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (r % K + b) % K = if r % K + b < K then r % K + b else r % K + b - K := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at heq
  split_ifs at heq <;> omega

/-- Every basis vector `zeroErrorBasisVec i` lies in the kernel of `errorMatrix u`
(Appendix B). -/
theorem errorMatrix_mulVec_zeroErrorBasisVec {m : ℕ} (u : Fin (2 ^ m) → ℝ) (i : Fin (m + 1)) :
    (errorMatrix u).mulVec (zeroErrorBasisVec i) = 0 := by
  ext n
  simp only [Matrix.mulVec, dotProduct, errorMatrix_apply, Pi.zero_apply]
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi; subst hi0
    simp [zeroErrorBasisVec_zero, Pi.single_apply]
  · obtain ⟨p, hp_eq⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have hp : p < m := by omega
    let pf : Fin m := ⟨p, hp⟩
    rw [show i = pf.succ from Fin.ext hp_eq]
    simp only [zeroErrorBasisVec_succ, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    let K := 2 ^ (m - p)
    let S_odd := Finset.univ.filter (fun d : Fin K ↦ Odd d.val)
    let P_opp := Finset.univ.filter (fun ℓ : Fin K ↦ ℓ.val % 2 ≠ (n.val / 2 ^ p) % 2)
    have h2m : 2 ^ m = 2 ^ p * K := by dsimp [K]; rw [← pow_add, Nat.add_sub_of_le hp.le]
    have hK_pos : 0 < K := by positivity
    have hK_even : 2 ∣ K := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hp)
      dsimp [K]; rw [hr, pow_succ']; exact dvd_mul_right 2 (2 ^ r)
    have hemp_lt : ∀ d : Fin K, 2 ^ p * d.val < 2 ^ m := fun d ↦ by
      rw [h2m]; exact Nat.mul_lt_mul_of_pos_left d.isLt (by positivity)
    let emb : Fin K ↪ Fin (2 ^ m) :=
      ⟨fun d ↦ ⟨2 ^ p * d.val, hemp_lt d⟩, fun d₁ d₂ h ↦
        Fin.ext (Nat.mul_left_cancel (by positivity) (congrArg Fin.val h))⟩
    have hfilter_eq : (Finset.univ.filter (fun j : Fin (2 ^ m) ↦ j.val ≠ 0 ∧ lsb j.val = p)) =
        S_odd.map emb := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, S_odd, emb]
      constructor
      · rintro ⟨hj0, hlsb⟩
        have hlt_K : j.val / 2 ^ p < K := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          calc j.val < 2 ^ m := j.isLt
            _ = K * 2 ^ p := by rw [h2m, mul_comm]
        refine ⟨⟨j.val / 2 ^ p, hlt_K⟩, by simpa [hlsb] using odd_div_two_pow_lsb hj0, ?_⟩
        ext; have h := mul_div_two_pow_lsb_eq hj0; rwa [hlsb] at h
      · rintro ⟨d, hd_odd, rfl⟩
        have hd0 : d.val ≠ 0 := by rintro h0; rw [h0] at hd_odd; simp at hd_odd
        exact ⟨Nat.mul_ne_zero (by positivity) hd0, lsb_two_pow_mul_odd p d.val hd_odd⟩
    rw [hfilter_eq, Finset.sum_map, Finset.sum_sub_distrib]
    let n₀ := n.val % 2 ^ p
    let nₕ := n.val / 2 ^ p
    have hn₀_lt : n₀ < 2 ^ p := Nat.mod_lt _ (by positivity)
    have hn_split : n.val = n₀ + 2 ^ p * nₕ := (Nat.mod_add_div n.val (2 ^ p)).symm
    let f₁ : Fin K → Fin K := fun d ↦ ⟨(nₕ + (K - d.val)) % K, Nat.mod_lt _ hK_pos⟩
    let f₂ : Fin K → Fin K := fun d ↦ ⟨nₕ ^^^ d.val, by
      have hnₕ_lt : nₕ < K := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc n.val < 2 ^ m := n.isLt
          _ = K * 2 ^ p := by rw [h2m, mul_comm]
      exact Nat.xor_lt_two_pow hnₕ_lt d.isLt⟩
    have hf₁_mem : ∀ d ∈ S_odd, f₁ d ∈ P_opp := by
      intro d hd
      simp only [S_odd, P_opp, f₁, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      have hmod2 := (Nat.mod_mod_of_dvd (nₕ + (K - d.val)) hK_even).symm
      rw [← hmod2]
      have hd_odd : d.val % 2 = 1 := Nat.odd_iff.mp hd
      have hK2 : K % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hK_even
      have hd_le : d.val ≤ K := d.isLt.le
      omega
    have hf₂_mem : ∀ d ∈ S_odd, f₂ d ∈ P_opp := by
      intro d hd
      simp only [S_odd, P_opp, f₂, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      have hd_odd : d.val % 2 = 1 := Nat.odd_iff.mp hd
      have hxor2 : (nₕ ^^^ d.val) % 2 = (nₕ % 2 + d.val % 2) % 2 := by simp [Nat.xor_mod_two_eq]
      omega
    have hf₁_inj : Set.InjOn f₁ S_odd := by
      intro d₁ _ d₂ _ heq
      have hval : (nₕ + (K - d₁.val)) % K = (nₕ + (K - d₂.val)) % K := congrArg Fin.val heq
      have h1 := Nat.mod_add_mod (nₕ + (K - d₁.val)) K (d₁.val + d₂.val)
      have h2 := Nat.mod_add_mod (nₕ + (K - d₂.val)) K (d₁.val + d₂.val)
      have heq' : (nₕ + (K - d₁.val) + (d₁.val + d₂.val)) % K =
          (nₕ + (K - d₂.val) + (d₁.val + d₂.val)) % K := by rw [← h1, ← h2, hval]
      have hr1 : nₕ + (K - d₁.val) + (d₁.val + d₂.val) = (nₕ + d₂.val) + K * 1 := by
        have := d₁.isLt.le; omega
      have hr2 : nₕ + (K - d₂.val) + (d₁.val + d₂.val) = (nₕ + d₁.val) + K * 1 := by
        have := d₂.isLt.le; omega
      rw [hr1, hr2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at heq'
      exact Fin.ext (add_mod_left_inj d₁.isLt d₂.isLt heq'.symm)
    have hf₂_inj : Set.InjOn f₂ S_odd := by
      intro d₁ _ d₂ _ heq
      have h : nₕ ^^^ (nₕ ^^^ d₁.val) = nₕ ^^^ (nₕ ^^^ d₂.val) :=
        congrArg (nₕ ^^^ ·) (congrArg Fin.val heq)
      simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h
      exact Fin.ext h
    have hcard_eq : S_odd.card = P_opp.card := by
      by_cases hpar : nₕ % 2 = 0
      · have heq : P_opp = S_odd := by
          ext ℓ; simp only [P_opp, S_odd, Finset.mem_filter, Finset.mem_univ, true_and, Nat.odd_iff]
          omega
        rw [heq]
      · have heq : P_opp = Finset.univ.filter (fun ℓ : Fin K ↦ ℓ.val % 2 = 0) := by
          ext ℓ; simp only [P_opp, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [heq]
        have h1_lt : 1 < K := by omega
        refine Finset.card_bij (fun (d : Fin K) _ ↦ ⟨d.val ^^^ 1, Nat.xor_lt_two_pow d.isLt h1_lt⟩)
          ?_ ?_ ?_
        · intro d hd
          simp only [S_odd, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
          have hd_odd : d.val % 2 = 1 := Nat.odd_iff.mp hd
          have hxor2 : (d.val ^^^ 1) % 2 = (d.val % 2 + 1 % 2) % 2 := by simp [Nat.xor_mod_two_eq]
          omega
        · intro d₁ _ d₂ _ h
          have h' := congrArg (· ^^^ 1) (congrArg Fin.val h)
          simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h'
          exact Fin.ext h'
        · intro ℓ hℓ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
          refine ⟨⟨ℓ.val ^^^ 1, Nat.xor_lt_two_pow ℓ.isLt h1_lt⟩, ?_, by ext; simp [Nat.xor_assoc]⟩
          simp only [S_odd, Finset.mem_filter, Finset.mem_univ, true_and, Nat.odd_iff]
          have hxor2 : (ℓ.val ^^^ 1) % 2 = (ℓ.val % 2 + 1 % 2) % 2 := by simp [Nat.xor_mod_two_eq]
          omega
    have himg₁ : S_odd.image f₁ = P_opp :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hf₁_mem)
        (by rw [Finset.card_image_of_injOn hf₁_inj, hcard_eq])
    have himg₂ : S_odd.image f₂ = P_opp :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hf₂_mem)
        (by rw [Finset.card_image_of_injOn hf₂_inj, hcard_eq])
    let g : Fin K → ℝ := fun ℓ ↦ u ⟨n₀ + 2 ^ p * ℓ.val, by
      rw [h2m]
      calc n₀ + 2 ^ p * ℓ.val < 2 ^ p + 2 ^ p * ℓ.val := by omega
        _ = 2 ^ p * (ℓ.val + 1) := by ring
        _ ≤ 2 ^ p * K := Nat.mul_le_mul_left (2 ^ p) ℓ.isLt⟩
    have hsum₁ : ∑ d ∈ S_odd, u (n - emb d) = ∑ ℓ ∈ P_opp, g ℓ := by
      rw [← himg₁, Finset.sum_image hf₁_inj]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      congr 1; ext
      rw [val_sub_fin_twoPow_nat]
      change (n.val + (2 ^ m - 2 ^ p * d.val)) % 2 ^ m = n₀ + 2 ^ p * (f₁ d).val
      rw [hn_split, h2m]
      have hrew : n₀ + 2 ^ p * nₕ + (2 ^ p * K - 2 ^ p * d.val) =
          n₀ + 2 ^ p * (nₕ + (K - d.val)) := by rw [← Nat.mul_sub]; ring
      rw [hrew, nat_add_two_pow_mul_mod hn₀_lt hK_pos]
    have hsum₂ : ∑ d ∈ S_odd, u (finXor n (emb d)) = ∑ ℓ ∈ P_opp, g ℓ := by
      rw [← himg₂, Finset.sum_image hf₂_inj]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      congr 1; ext
      rw [val_finXor]
      change n.val ^^^ (2 ^ p * d.val) = n₀ + 2 ^ p * (f₂ d).val
      rw [hn_split, show 2 ^ p * d.val = 0 + 2 ^ p * d.val by ring,
        nat_add_two_pow_mul_xor hn₀_lt (by positivity)]
      simp [f₂]
    rw [hsum₁, hsum₂, sub_self]

/-- For every filter `u`, the universal zero-error subspace is contained in the kernel of
`errorMatrix u`. -/
theorem zeroErrorSubspace_le_ker {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    zeroErrorSubspace m ≤ LinearMap.ker (Matrix.mulVecLin (errorMatrix u)) := by
  rw [zeroErrorSubspace, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact errorMatrix_mulVec_zeroErrorBasisVec u i

/-- For every filter `u`, `dim ker(errorMatrix u) ≥ m + 1`. -/
theorem finrank_ker_errorMatrix_ge {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    m + 1 ≤ Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (errorMatrix u))) := by
  rw [← finrank_zeroErrorSubspace m]
  exact Submodule.finrank_mono (zeroErrorSubspace_le_ker u)

/-- Upper rank bound `rank(errorMatrix u) ≤ 2 ^ m - m - 1` for every filter `u`
(Theorem 6). -/
theorem rank_errorMatrix_le {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    Matrix.rank (errorMatrix u) ≤ 2 ^ m - m - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (errorMatrix u))
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hker := finrank_ker_errorMatrix_ge u
  omega

end AppendixB

/-! ### Mismatch Group and Orbit Structure (Appendix C, Step 2) -/

section MismatchGroupOrbits

/-- The subgroup `G = ⟨ρ_n : n ∈ Fin (2 ^ m)⟩ ≤ Equiv.Perm (Fin (2 ^ m))` generated by the
mismatch permutations (Appendix C). -/
def mismatchGroup (m : ℕ) : Subgroup (Equiv.Perm (Fin (2 ^ m))) :=
  Subgroup.closure (Set.range (rho (m := m)))

private lemma rho_two_pow_mul_odd {m p d : ℕ} (hp : p < m)
    (hd_lt : d < 2 ^ (m - p)) (n : Fin (2 ^ m)) :
    let K := 2 ^ (m - p)
    let nₕ := n.val / 2 ^ p
    (rho n ⟨2 ^ p * d, by
      have h2m : 2 ^ m = 2 ^ p * K := by dsimp [K]; rw [← pow_add, Nat.add_sub_of_le hp.le]
      rw [h2m]; exact Nat.mul_lt_mul_of_pos_left hd_lt (by positivity)⟩).val =
      2 ^ p * (nₕ ^^^ ((nₕ + (K - d)) % K)) := by
  intro K nₕ
  have h2m : 2 ^ m = 2 ^ p * K := by dsimp [K]; rw [← pow_add, Nat.add_sub_of_le hp.le]
  have hK_pos : 0 < K := by positivity
  let n₀ := n.val % 2 ^ p
  have hn₀_lt : n₀ < 2 ^ p := Nat.mod_lt _ (by positivity)
  have hn_split : n.val = n₀ + 2 ^ p * nₕ := (Nat.mod_add_div n.val (2 ^ p)).symm
  let j : Fin (2 ^ m) := ⟨2 ^ p * d, by
    rw [h2m]; exact Nat.mul_lt_mul_of_pos_left hd_lt (by positivity)⟩
  have hsub : (n - j).val = n₀ + 2 ^ p * ((nₕ + (K - d)) % K) := by
    rw [val_sub_fin_twoPow_nat]
    change (n.val + (2 ^ m - 2 ^ p * d)) % 2 ^ m = _
    rw [hn_split, h2m]
    have hrew : n₀ + 2 ^ p * nₕ + (2 ^ p * K - 2 ^ p * d) =
        n₀ + 2 ^ p * (nₕ + (K - d)) := by rw [← Nat.mul_sub]; ring
    rw [hrew, nat_add_two_pow_mul_mod hn₀_lt hK_pos]
  rw [rho_apply, val_finXor, hsub, hn_split, nat_add_two_pow_mul_xor hn₀_lt hn₀_lt]
  simp

/-- Each mismatch permutation `ρ_n` preserves the least significant `1`-bit `lsb`
(Appendix C, Step 2(a)). -/
theorem lsb_rho {m : ℕ} (n j : Fin (2 ^ m)) : lsb (rho n j).val = lsb j.val := by
  by_cases hj : j = 0
  · subst hj; simp
  · have hj0 : j.val ≠ 0 := Fin.val_ne_of_ne hj
    set t := lsb j.val
    have ht_lt : t < m := lsb_lt_of_lt_two_pow hj0 j.isLt
    set K := 2 ^ (m - t)
    have h2m : 2 ^ m = 2 ^ t * K := by dsimp [K]; rw [← pow_add, Nat.add_sub_of_le ht_lt.le]
    have hK_even : 2 ∣ K := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt ht_lt)
      dsimp [K]; rw [hr, pow_succ']; exact dvd_mul_right 2 (2 ^ r)
    set jₕ := j.val / 2 ^ t
    have hjₕ_odd : Odd jₕ := odd_div_two_pow_lsb hj0
    have hjₕ_lt : jₕ < K := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc j.val < 2 ^ m := j.isLt
        _ = K * 2 ^ t := by rw [h2m, mul_comm]
    have hj_eq : j = ⟨2 ^ t * jₕ, by
      rw [h2m]; exact Nat.mul_lt_mul_of_pos_left hjₕ_lt (by positivity)⟩ := by
      ext; exact (mul_div_two_pow_lsb_eq hj0).symm
    rw [hj_eq, rho_two_pow_mul_odd ht_lt hjₕ_lt n]
    set nₕ := n.val / 2 ^ t
    have hodd_factor : Odd (nₕ ^^^ ((nₕ + (K - jₕ)) % K)) := by
      rw [Nat.odd_iff]
      have hmod2 := (Nat.mod_mod_of_dvd (nₕ + (K - jₕ)) hK_even).symm
      have hjₕ_mod2 : jₕ % 2 = 1 := Nat.odd_iff.mp hjₕ_odd
      have hK2 : K % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hK_even
      have hjₕ_le : jₕ ≤ K := hjₕ_lt.le
      have hxor2 : (nₕ ^^^ ((nₕ + (K - jₕ)) % K)) % 2 =
          (nₕ % 2 + ((nₕ + (K - jₕ)) % K) % 2) % 2 := by simp [Nat.xor_mod_two_eq]
      omega
    exact lsb_two_pow_mul_odd t _ hodd_factor

private lemma mismatchGroup_smul_zero {m : ℕ} (g : mismatchGroup m) :
    g • (0 : Fin (2 ^ m)) = 0 := by
  rcases g with ⟨g, hg⟩; change g 0 = 0
  induction hg using Subgroup.closure_induction with
  | mem x hx => rcases hx with ⟨n, rfl⟩; exact rho_zero n
  | one => rfl
  | mul x y _ _ ihx ihy => simp [Equiv.Perm.mul_apply, ihy, ihx]
  | inv x _ ihx =>
    apply x.injective; change x (x.symm 0) = x 0; rw [x.apply_symm_apply, ihx]

private lemma lsb_mismatchGroup_smul {m : ℕ} (g : mismatchGroup m) (j : Fin (2 ^ m)) :
    lsb (g • j).val = lsb j.val := by
  rcases g with ⟨g, hg⟩; change lsb (g j).val = lsb j.val
  induction hg using Subgroup.closure_induction generalizing j with
  | mem x hx => rcases hx with ⟨n, rfl⟩; exact lsb_rho n j
  | one => rfl
  | mul x y _ _ ihx ihy => simp only [Equiv.Perm.mul_apply]; rw [ihx, ihy]
  | inv x _ ihx =>
    have h := ihx (x.symm j); change lsb (x.symm j).val = lsb j.val
    rw [← h, x.apply_symm_apply]

/-- `{0}` is a singleton orbit under `mismatchGroup m`. -/
theorem orbit_mismatchGroup_zero (m : ℕ) :
    MulAction.orbit (mismatchGroup m) (0 : Fin (2 ^ m)) = {0} := by
  ext i
  simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ mismatchGroup_smul_zero g, fun h ↦ h ▸ ⟨1, one_smul _ _⟩⟩

private lemma orbit_odd_step_two {m p d : ℕ} (hp : p < m) (hd : Odd d)
    (hd2_lt : d + 2 < 2 ^ (m - p)) :
    let K := 2 ^ (m - p)
    have h2m : 2 ^ m = 2 ^ p * K := by dsimp [K]; rw [← pow_add, Nat.add_sub_of_le hp.le]
    let j₁ : Fin (2 ^ m) := ⟨2 ^ p * d, by
      rw [h2m]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)⟩
    let j₂ : Fin (2 ^ m) := ⟨2 ^ p * (d + 2), by
      rw [h2m]; exact Nat.mul_lt_mul_of_pos_left hd2_lt (by positivity)⟩
    j₂ ∈ MulAction.orbit (mismatchGroup m) j₁ := by
  intro K h2m j₁ j₂
  let n : Fin (2 ^ m) := ⟨2 ^ p * (d + 1), by
    rw [h2m]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)⟩
  refine ⟨⟨rho n, Subgroup.subset_closure ⟨n, rfl⟩⟩, ?_⟩
  ext
  change (rho n j₁).val = 2 ^ p * (d + 2)
  rw [rho_two_pow_mul_odd hp (by omega) n,
    show n.val / 2 ^ p = d + 1 from Nat.mul_div_cancel_left (d + 1) (by positivity)]
  have hmod : (d + 1 + (K - d)) % K = 1 := by
    have hrew : d + 1 + (K - d) = 1 + K * 1 := by omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hxor : (d + 1) ^^^ 1 = d + 2 := by
    obtain ⟨q, rfl⟩ := hd
    rw [show 2 * q + 1 + 1 = 0 + 2 * (q + 1) by ring, show (1 : ℕ) = 1 + 2 * 0 by rfl,
      two_mul_xor_two_mul (by decide) (by decide)]
    simp only [Nat.zero_xor, Nat.xor_zero]; ring
  rw [hmod, hxor]

/-- For every nonzero `j : Fin (2 ^ m)`, the `mismatchGroup m`-orbit of `j` is the entire
`lsb`-level set `{i : Fin (2 ^ m) | i ≠ 0 ∧ lsb i.val = lsb j.val}` (Appendix C, Step 2(b)). -/
theorem orbit_mismatchGroup_of_ne_zero {m : ℕ} {j : Fin (2 ^ m)} (hj : j ≠ 0) :
    MulAction.orbit (mismatchGroup m) j =
      {i : Fin (2 ^ m) | i ≠ 0 ∧ lsb i.val = lsb j.val} := by
  have hj0 : j.val ≠ 0 := Fin.val_ne_of_ne hj
  set p := lsb j.val
  have hp : p < m := lsb_lt_of_lt_two_pow hj0 j.isLt
  set K := 2 ^ (m - p)
  have h2m : 2 ^ m = 2 ^ p * K := by dsimp [K]; rw [← pow_add, Nat.add_sub_of_le hp.le]
  let base : Fin (2 ^ m) := ⟨2 ^ p * 1, by
    rw [h2m]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.one_lt_two_pow (Nat.sub_ne_zero_of_lt hp)) (by positivity)⟩
  have hodd_in_orbit : ∀ (k : ℕ) (hk : 2 * k + 1 < K),
      (⟨2 ^ p * (2 * k + 1), by
        rw [h2m]; exact Nat.mul_lt_mul_of_pos_left hk (by positivity)⟩ : Fin (2 ^ m)) ∈
        MulAction.orbit (mismatchGroup m) base := by
    intro k
    induction k with
    | zero => intro _; exact MulAction.mem_orbit_self base
    | succ k ih =>
      intro hk
      obtain ⟨g₁, hg₁⟩ := ih (by omega)
      obtain ⟨g₂, hg₂⟩ := orbit_odd_step_two (m := m) hp ⟨k, rfl⟩ (by omega)
      have h_eq : (⟨2 ^ p * (2 * k + 1 + 2), by
          rw [h2m]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)⟩ : Fin (2 ^ m)) =
          ⟨2 ^ p * (2 * (k + 1) + 1), by
            rw [h2m]; exact Nat.mul_lt_mul_of_pos_left hk (by positivity)⟩ := by ext; ring
      refine ⟨g₂ * g₁, ?_⟩
      dsimp only at hg₁ hg₂ ⊢; rw [mul_smul, hg₁, hg₂, h_eq]
  have hreach_base : ∀ (i : Fin (2 ^ m)), i ≠ 0 → lsb i.val = p →
      i ∈ MulAction.orbit (mismatchGroup m) base := by
    intro i hi hlsb_i
    have hi0 : i.val ≠ 0 := Fin.val_ne_of_ne hi
    obtain ⟨k, hk⟩ : Odd (i.val / 2 ^ p) := by simpa [hlsb_i] using odd_div_two_pow_lsb hi0
    have hk_bound : 2 * k + 1 < K := by
      rw [← hk, Nat.div_lt_iff_lt_mul (by positivity)]
      calc i.val < 2 ^ m := i.isLt
        _ = K * 2 ^ p := by rw [h2m, mul_comm]
    have hi_eq : i = ⟨2 ^ p * (2 * k + 1), by
      rw [h2m]; exact Nat.mul_lt_mul_of_pos_left hk_bound (by positivity)⟩ := by
      ext; have h := mul_div_two_pow_lsb_eq hi0; rw [hlsb_i, hk] at h; exact h.symm
    rw [hi_eq]; exact hodd_in_orbit k hk_bound
  ext i
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨?_, lsb_mismatchGroup_smul g j⟩
    intro h0; dsimp only at h0
    apply hj
    calc j = g⁻¹ • (g • j) := (inv_smul_smul g j).symm
      _ = g⁻¹ • 0 := by rw [h0]
      _ = 0 := mismatchGroup_smul_zero g⁻¹
  · rintro ⟨hi, hlsb_i⟩
    obtain ⟨g₁, hg₁⟩ := hreach_base i hi hlsb_i
    obtain ⟨g₂, hg₂⟩ := hreach_base j hj rfl
    refine ⟨g₁ * g₂⁻¹, ?_⟩
    dsimp only at hg₁ hg₂ ⊢; rw [mul_smul, ← hg₂, inv_smul_smul, hg₁]

/-- Submodule of functions `Fin (2 ^ m) → F` that are constant on every `mismatchGroup m`-orbit. -/
def orbitConstSubmodule (F : Type*) [Field F] (m : ℕ) : Submodule F (Fin (2 ^ m) → F) where
  carrier := {w | ∀ (g : mismatchGroup m) (j : Fin (2 ^ m)), w (g • j) = w j}
  zero_mem' _ _ := rfl
  add_mem' ha hb g j := by simp [ha g j, hb g j]
  smul_mem' c _ ha g j := by simp [ha g j]

/-- Over any field `F`, the span of `zeroErrorBasisOver F` equals `orbitConstSubmodule F m`. -/
theorem span_zeroErrorBasisOver_eq_orbitConst (F : Type*) [Field F] (m : ℕ) :
    Submodule.span F (Set.range (zeroErrorBasisOver F (m := m))) = orbitConstSubmodule F m := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩ g j
    change zeroErrorBasisOver F i (g • j) = zeroErrorBasisOver F i j
    by_cases hi : i.val = 0
    · simp only [zeroErrorBasisOver, hi, ↓reduceIte, Pi.single_apply]
      by_cases hj : j = 0
      · subst hj; simp [mismatchGroup_smul_zero g]
      · have hgj : g • j ≠ 0 := fun h0 ↦ hj (by
          calc j = g⁻¹ • (g • j) := (inv_smul_smul g j).symm
            _ = g⁻¹ • 0 := by rw [h0]
            _ = 0 := mismatchGroup_smul_zero g⁻¹)
        simp [hj, hgj]
    · simp only [zeroErrorBasisOver, hi, ↓reduceIte]
      have hne_iff : (g • j).val ≠ 0 ↔ j.val ≠ 0 := by
        constructor
        · intro hgj hj0; have hj : j = 0 := Fin.ext hj0; subst hj
          exact hgj (congrArg Fin.val (mismatchGroup_smul_zero g))
        · intro hj0 hgj0; apply hj0
          have hgj : g • j = 0 := Fin.ext hgj0
          have hj : j = 0 := by
            calc j = g⁻¹ • (g • j) := (inv_smul_smul g j).symm
              _ = g⁻¹ • 0 := by rw [hgj]
              _ = 0 := mismatchGroup_smul_zero g⁻¹
          exact congrArg Fin.val hj
      simp only [hne_iff, lsb_mismatchGroup_smul g j]
  · intro w hw
    have hexpand : w = w 0 • zeroErrorBasisOver F (0 : Fin (m + 1)) +
        ∑ p : Fin m, w ⟨2 ^ p.val, Nat.pow_lt_pow_right (by decide) p.isLt⟩ •
          zeroErrorBasisOver F p.succ := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      by_cases hj : j = 0
      · subst hj; simp [zeroErrorBasisOver]
      · have hj0 : j.val ≠ 0 := Fin.val_ne_of_ne hj
        have hzero : zeroErrorBasisOver F (0 : Fin (m + 1)) j = 0 := by
          simp [zeroErrorBasisOver, hj]
        set p := lsb j.val
        have hp : p < m := lsb_lt_of_lt_two_pow hj0 j.isLt
        let rep : Fin (2 ^ m) := ⟨2 ^ p, Nat.pow_lt_pow_right (by decide) hp⟩
        have hrep_ne : rep ≠ 0 := fun h ↦ Nat.ne_of_gt (Nat.two_pow_pos p) (congrArg Fin.val h)
        have hrep_lsb : lsb rep.val = p := by simpa [rep] using lsb_two_pow_mul_odd p 1 odd_one
        obtain ⟨g, hg⟩ : j ∈ MulAction.orbit (mismatchGroup m) rep := by
          rw [orbit_mismatchGroup_of_ne_zero hrep_ne]; exact ⟨hj, hrep_lsb.symm⟩
        have hw_eq : w j = w rep := by dsimp only at hg; rw [← hg]; exact hw g rep
        rw [hzero, mul_zero, zero_add, Finset.sum_eq_single ⟨p, hp⟩]
        · simp [zeroErrorBasisOver, hj0, p, rep, hw_eq]
        · intro q _ hq
          have hq_ne : lsb j.val ≠ q.val := fun h ↦ hq (Fin.ext h.symm)
          simp [zeroErrorBasisOver, hj0, hq_ne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hexpand]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.succ, rfl⟩))

/-- Over any field `F`, `orbitConstSubmodule F m` has dimension `m + 1`. -/
theorem finrank_orbitConstSubmodule (F : Type*) [Field F] (m : ℕ) :
    Module.finrank F (orbitConstSubmodule F m) = m + 1 := by
  rw [← span_zeroErrorBasisOver_eq_orbitConst,
    finrank_span_eq_card (zeroErrorBasisOver_linearIndependent F m), Fintype.card_fin]

/-- A real vector `w : Fin (2 ^ m) → ℝ` lies in `zeroErrorSubspace m` if and only if `w` is
constant on every `mismatchGroup m`-orbit. -/
theorem mem_zeroErrorSubspace_iff_orbit_const {m : ℕ} (w : Fin (2 ^ m) → ℝ) :
    w ∈ zeroErrorSubspace m ↔
      ∀ (g : mismatchGroup m) (j : Fin (2 ^ m)), w (g • j) = w j := by
  change w ∈ Submodule.span ℝ (Set.range (zeroErrorBasisOver ℝ (m := m))) ↔
    w ∈ orbitConstSubmodule ℝ m
  rw [span_zeroErrorBasisOver_eq_orbitConst]

end MismatchGroupOrbits

/-! ### Symbolic Rank, Minor Polynomial, and Generic Rank Theorem (Appendix C & Theorem 6) -/

section AppendixCAndTheorem6

/-- The symbolic `2^m × 2^m` error matrix over `MvPolynomial (Fin (2 ^ m)) ℚ` with entries
`X (n - k) - X (finXor n k)` (Appendix C). -/
noncomputable def symbolicErrorMatrix (m : ℕ) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) (MvPolynomial (Fin (2 ^ m)) ℚ) :=
  Matrix.of fun n k ↦ MvPolynomial.X (n - k) - MvPolynomial.X (finXor n k)

/-- Entrywise evaluation of `symbolicErrorMatrix`. -/
@[simp, grind =]
theorem symbolicErrorMatrix_apply (m : ℕ) (n k : Fin (2 ^ m)) :
    symbolicErrorMatrix m n k = MvPolynomial.X (n - k) - MvPolynomial.X (finXor n k) := rfl

private lemma eval_symbolicErrorMatrix {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    (symbolicErrorMatrix m).map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) u) = errorMatrix u := by
  ext n k; simp [symbolicErrorMatrix_apply, errorMatrix_apply]

private lemma orbitConst_le_ker_symbolicErrorMatrix (m : ℕ) :
    let R := MvPolynomial (Fin (2 ^ m)) ℚ
    let K := FractionRing R
    orbitConstSubmodule K m ≤
      LinearMap.ker (Matrix.mulVecLin ((symbolicErrorMatrix m).map (algebraMap R K))) := by
  intro R K w hw
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  ext n
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, symbolicErrorMatrix_apply, map_sub,
    sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
  have h1 : ∑ k : Fin (2 ^ m), algebraMap R K (MvPolynomial.X (n - k)) * w k =
      ∑ a : Fin (2 ^ m), algebraMap R K (MvPolynomial.X a) * w (n - a) :=
    Fintype.sum_equiv (Equiv.subLeft n) _ _ fun k ↦ by simp
  have h2 : ∑ k : Fin (2 ^ m), algebraMap R K (MvPolynomial.X (finXor n k)) * w k =
      ∑ a : Fin (2 ^ m), algebraMap R K (MvPolynomial.X a) * w (finXor n a) :=
    Fintype.sum_equiv (finXorEquiv n) _ _ fun k ↦ by simp
  rw [h1, h2, sub_eq_zero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  let g : mismatchGroup m := ⟨rho n, Subgroup.subset_closure ⟨n, rfl⟩⟩
  have hact : g • (n - a) = finXor n a := rho_sub_self n a
  rw [← hact]; exact (hw g (n - a)).symm

private lemma det_ne_zero_of_rank_eq_card {F : Type*} [Field F] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) F) (hr : A.rank = r) : A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hr] at hrn
  have hspan_le : Submodule.span F {v} ≤ LinearMap.ker (Matrix.mulVecLin A) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr hv_ker))
  have hfin1 : Module.finrank F (Submodule.span F {v}) = 1 := finrank_span_singleton hv_ne
  have hpos : 1 ≤ Module.finrank F (LinearMap.ker (Matrix.mulVecLin A)) :=
    hfin1 ▸ Submodule.finrank_mono hspan_le
  omega

private lemma exists_submatrix_det_ne_zero_of_rank {F : Type*} [Field F] {n₁ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin n₂) F) :
    ∃ (rowIdx : Fin A.rank → Fin n₁) (colIdx : Fin A.rank → Fin n₂),
      (A.submatrix rowIdx colIdx).det ≠ 0 := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range A.row)
  have : Finite s := (Set.finite_range A.row).subset hs_sub
  let instS : Fintype s := Fintype.ofFinite s
  have hcard_s : Fintype.card s = A.rank := by
    rw [A.rank_eq_finrank_span_row, ← hs_span,
      finrank_span_set_eq_card (R := F) (s := s) hs_li, Set.toFinset_card]
  choose rowS hrowS using fun x : s ↦ hs_sub x.2
  let M₁ : Matrix s (Fin n₂) F := A.submatrix rowS id
  have hM₁_rank : M₁.rank = Fintype.card s := by
    have heq : M₁.row = fun x : s ↦ (x : Fin n₂ → F) := by ext x j; exact congrFun (hrowS x) j
    have hs_li' : LinearIndependent F M₁.row := by rwa [heq]
    exact hs_li'.rank_matrix
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent F (Set.range M₁.col)
  have : Finite t := (Set.finite_range M₁.col).subset ht_sub
  let instT : Fintype t := Fintype.ofFinite t
  have hcard_t : Fintype.card t = M₁.rank := by
    rw [M₁.rank_eq_finrank_span_cols, ← ht_span,
      finrank_span_set_eq_card (R := F) (s := t) ht_li, Set.toFinset_card]
  choose colT hcolT using fun y : t ↦ ht_sub y.2
  let er : Fin A.rank ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let ec : Fin A.rank ≃ t :=
    (Fintype.equivFinOfCardEq (hcard_t.trans (hM₁_rank.trans hcard_s))).symm
  refine ⟨fun i ↦ rowS (er i), fun j ↦ colT (ec j), ?_⟩
  let M₂ : Matrix s t F := M₁.submatrix id colT
  have hM₂_rank : M₂.rank = Fintype.card t := by
    have heq : M₂.col = fun y : t ↦ (y : s → F) := by ext y i; exact congrFun (hcolT y) i
    rw [M₂.rank_eq_finrank_span_cols, heq, finrank_span_eq_card ht_li]
  have hM₃_rank : (A.submatrix (fun i ↦ rowS (er i)) (fun j ↦ colT (ec j))).rank = A.rank := by
    change (M₂.submatrix er ec).rank = A.rank
    rw [Matrix.rank_submatrix, hM₂_rank, hcard_t, hM₁_rank, hcard_s]
  exact det_ne_zero_of_rank_eq_card _ hM₃_rank

private lemma rank_map_le_rank_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    {F : Type*} [Field F] (φ : R →+* F) {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₂) R) :
    (A.map φ).rank ≤ (A.map (algebraMap R (FractionRing R))).rank := by
  obtain ⟨rowIdx, colIdx, hdet⟩ := exists_submatrix_det_ne_zero_of_rank (A.map φ)
  have hdet_R : (A.submatrix rowIdx colIdx).det ≠ 0 := by
    intro h0; apply hdet
    have heq : ((A.submatrix rowIdx colIdx).map φ).det = φ (A.submatrix rowIdx colIdx).det :=
      (φ.map_det (A.submatrix rowIdx colIdx)).symm
    rw [h0, map_zero] at heq; exact heq
  have hdet_K : ((A.map (algebraMap R (FractionRing R))).submatrix rowIdx colIdx).det ≠ 0 := by
    have heq : ((A.submatrix rowIdx colIdx).map (algebraMap R (FractionRing R))).det =
        (algebraMap R (FractionRing R)) (A.submatrix rowIdx colIdx).det :=
      ((algebraMap R (FractionRing R)).map_det (A.submatrix rowIdx colIdx)).symm
    change ((A.submatrix rowIdx colIdx).map (algebraMap R (FractionRing R))).det ≠ 0
    rw [heq]
    exact map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R (FractionRing R))
      (mem_nonZeroDivisors_of_ne_zero hdet_R)
  calc (A.map φ).rank = Fintype.card (Fin (A.map φ).rank) := (Fintype.card_fin _).symm
    _ = ((A.map (algebraMap R (FractionRing R))).submatrix rowIdx colIdx).rank :=
        (Matrix.rank_of_det_ne_zero hdet_K).symm
    _ ≤ (A.map (algebraMap R (FractionRing R))).rank := Matrix.rank_submatrix_le _ rowIdx colIdx

private def halfEquiv (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring : 2 ^ m + 2 ^ m = 2 ^ (m + 1)))

private def joinHalf {m : ℕ} (u₀ u₁ : Fin (2 ^ m) → ℝ) : Fin (2 ^ (m + 1)) → ℝ :=
  fun i ↦ Sum.elim u₀ u₁ ((halfEquiv m).symm i)

private lemma rank_fromBlocks_diag_ge {n₁ n₂ : ℕ} (A B : Matrix (Fin n₁) (Fin n₂) ℝ) :
    A.rank + B.rank ≤
      (Matrix.fromBlocks A (0 : Matrix (Fin n₁) (Fin n₂) ℝ)
        (0 : Matrix (Fin n₁) (Fin n₂) ℝ) B).rank := by
  let Z := (0 : Matrix (Fin n₁) (Fin n₂) ℝ)
  let M := Matrix.fromBlocks A Z Z B
  let M₁ := Matrix.fromBlocks A Z Z Z
  let M₂ := Matrix.fromBlocks Z Z Z B
  let V₁ := LinearMap.range (Matrix.mulVecLin M₁)
  let V₂ := LinearMap.range (Matrix.mulVecLin M₂)
  have hV₁_le : V₁ ≤ LinearMap.range (Matrix.mulVecLin M) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨Sum.elim (fun j ↦ v (Sum.inl j)) 0, ?_⟩
    ext i; rcases i with a | c <;>
      simp [M, M₁, Z, Matrix.fromBlocks_mulVec, Function.comp_def, ← Pi.zero_def]
  have hV₂_le : V₂ ≤ LinearMap.range (Matrix.mulVecLin M) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨Sum.elim 0 (fun j ↦ v (Sum.inr j)), ?_⟩
    ext i; rcases i with a | c <;>
      simp [M, M₂, Z, Matrix.fromBlocks_mulVec, Function.comp_def, ← Pi.zero_def]
  have hdisj : Disjoint V₁ V₂ := by
    rw [Submodule.disjoint_def]
    rintro z ⟨v₁, rfl⟩ ⟨v₂, hv₂⟩
    ext i; rcases i with a | c
    · simpa [M₂, Z, Matrix.fromBlocks_mulVec] using (congrFun hv₂ (Sum.inl a)).symm
    · simp [M₁, Z, Matrix.fromBlocks_mulVec]
  have hA_le : A.rank ≤ Module.finrank ℝ V₁ := by
    let emb : (Fin n₁ → ℝ) →ₗ[ℝ] (Fin n₁ ⊕ Fin n₁ → ℝ) :=
      { toFun := fun x ↦ Sum.elim x 0
        map_add' := fun _ _ ↦ by ext i; rcases i with a | c <;> simp
        map_smul' := fun _ _ ↦ by ext i; rcases i with a | c <;> simp }
    have hinj : Function.Injective emb := fun _ _ h ↦ by ext a; exact congrFun h (Sum.inl a)
    have hmap_le : Submodule.map emb (LinearMap.range (Matrix.mulVecLin A)) ≤ V₁ := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨Sum.elim x 0, ?_⟩
      ext i; rcases i with a | c <;> simp [emb, M₁, Z, Matrix.fromBlocks_mulVec]
    calc A.rank = Module.finrank ℝ (Submodule.map emb (LinearMap.range (Matrix.mulVecLin A))) :=
          (Submodule.equivMapOfInjective emb hinj _).finrank_eq
      _ ≤ Module.finrank ℝ V₁ := Submodule.finrank_mono hmap_le
  have hB_le : B.rank ≤ Module.finrank ℝ V₂ := by
    let emb : (Fin n₁ → ℝ) →ₗ[ℝ] (Fin n₁ ⊕ Fin n₁ → ℝ) :=
      { toFun := fun y ↦ Sum.elim 0 y
        map_add' := fun _ _ ↦ by ext i; rcases i with a | c <;> simp
        map_smul' := fun _ _ ↦ by ext i; rcases i with a | c <;> simp }
    have hinj : Function.Injective emb := fun _ _ h ↦ by ext c; exact congrFun h (Sum.inr c)
    have hmap_le : Submodule.map emb (LinearMap.range (Matrix.mulVecLin B)) ≤ V₂ := by
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨Sum.elim 0 y, ?_⟩
      ext i; rcases i with a | c <;> simp [emb, M₂, Z, Matrix.fromBlocks_mulVec]
    calc B.rank = Module.finrank ℝ (Submodule.map emb (LinearMap.range (Matrix.mulVecLin B))) :=
          (Submodule.equivMapOfInjective emb hinj _).finrank_eq
      _ ≤ Module.finrank ℝ V₂ := Submodule.finrank_mono hmap_le
  have hinf0 : Module.finrank ℝ (V₁ ⊓ V₂ : Submodule ℝ (Fin n₁ ⊕ Fin n₁ → ℝ)) = 0 := by
    rw [hdisj.eq_bot]; exact finrank_bot ℝ (Fin n₁ ⊕ Fin n₁ → ℝ)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  have hle_sup : Module.finrank ℝ ↥(V₁ ⊔ V₂) ≤
      Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin M)) :=
    Submodule.finrank_mono (sup_le hV₁_le hV₂_le)
  change A.rank + B.rank ≤ Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin M))
  linarith

private def twistedErrorMatrix {m : ℕ} (w : Fin (2 ^ m) → ℝ) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  Matrix.of fun n k ↦ (if k.val ≤ n.val then w (n - k) else -w (n - k)) - w (finXor n k)

private lemma rank_twistedErrorMatrix_step (m : ℕ) :
    let w : Fin (2 ^ m) → ℝ := fun j ↦ if j = 0 then 0 else 2
    (twistedErrorMatrix w).rank = 2 ^ m - 1 := by
  intro w
  apply le_antisymm
  · have hcard : Fintype.card {k : Fin (2 ^ m) // k ≠ ⟨0, by positivity⟩} = 2 ^ m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [← hcard, Matrix.rank_eq_finrank_span_cols]
    let f : {k : Fin (2 ^ m) // k ≠ ⟨0, by positivity⟩} → (Fin (2 ^ m) → ℝ) :=
      fun k ↦ (twistedErrorMatrix w).col k.1
    have hspan : Submodule.span ℝ (Set.range (twistedErrorMatrix w).col) ≤
        Submodule.span ℝ (Set.range f) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      by_cases hk : k = ⟨0, by positivity⟩
      · subst hk
        have hcol0 : (twistedErrorMatrix w).col ⟨0, by positivity⟩ = 0 := by
          ext n; simp [twistedErrorMatrix, w]
        rw [hcol0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range (twistedErrorMatrix w).col))
        ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range f)) := Submodule.finrank_mono hspan
      _ ≤ (Set.range f).toFinset.card := finrank_span_le_card _
      _ = (Finset.univ.image f).card := by rw [Set.toFinset_range]
      _ ≤ Fintype.card {k : Fin (2 ^ m) // k ≠ ⟨0, by positivity⟩} := Finset.card_image_le
  · obtain ⟨r, hr⟩ : ∃ r, 2 ^ m - 1 = r := ⟨_, rfl⟩
    have h2m_pos : 0 < 2 ^ m := by positivity
    rw [hr]
    let rowMap : Fin r → Fin (2 ^ m) := fun i ↦ ⟨i.val, by omega⟩
    let colMap : Fin r → Fin (2 ^ m) := fun j ↦ ⟨j.val + 1, by omega⟩
    let S : Matrix (Fin r) (Fin r) ℝ := (twistedErrorMatrix w).submatrix rowMap colMap
    have hxor_ne_of_ne : ∀ a b : Fin (2 ^ m), a ≠ b → finXor a b ≠ 0 := by
      intro a b hab h0; apply hab; ext
      have hv : a.val ^^^ b.val = 0 := congrArg Fin.val h0
      have hv' : (a.val ^^^ b.val) ^^^ b.val = 0 ^^^ b.val := congrArg (· ^^^ b.val) hv
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at hv'; exact hv'
    have htri : S.BlockTriangular id := by
      intro i j hij
      change i.val > j.val at hij
      by_cases heq : rowMap i = colMap j
      · simp [S, Matrix.submatrix_apply, twistedErrorMatrix, heq, w]
      · have hle : j.val + 1 ≤ i.val := by omega
        have hsub_ne : rowMap i - colMap j ≠ 0 := fun h0 ↦ heq (sub_eq_zero.mp h0)
        have hxor_ne : finXor (rowMap i) (colMap j) ≠ 0 := hxor_ne_of_ne _ _ heq
        simp only [S, Matrix.submatrix_apply, twistedErrorMatrix, Matrix.of_apply, w,
          hsub_ne, hxor_ne, ↓reduceIte, rowMap, colMap, hle]
        norm_num
    have hdiag : ∀ i : Fin r, S i i = -4 := by
      intro i
      have hnot_le : ¬ (i.val + 1 ≤ i.val) := by omega
      have hne' : rowMap i ≠ colMap i := fun h ↦ by
        have hv : i.val = i.val + 1 := congrArg Fin.val h; omega
      have hsub_ne : rowMap i - colMap i ≠ 0 := fun h0 ↦ hne' (sub_eq_zero.mp h0)
      have hxor_ne : finXor (rowMap i) (colMap i) ≠ 0 := hxor_ne_of_ne _ _ hne'
      simp only [S, Matrix.submatrix_apply, twistedErrorMatrix, Matrix.of_apply, w,
        hsub_ne, hxor_ne, ↓reduceIte, rowMap, colMap, hnot_le]
      norm_num
    have hdet : S.det ≠ 0 := by rw [Matrix.det_of_isUpperTriangular htri]; simp [hdiag]
    calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
      _ = S.rank := (Matrix.rank_of_det_ne_zero hdet).symm
      _ ≤ (twistedErrorMatrix w).rank := Matrix.rank_submatrix_le _ rowMap colMap

private lemma fromBlocks_conj_rank_ge {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A + B).rank + (A - B).rank ≤ (Matrix.fromBlocks A B B A).rank := by
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 1 1 (-1)
  have hP_sq : P * P = (2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
    ext i j
    rcases i with a | a <;> rcases j with b | b <;>
      simp [P, Matrix.fromBlocks_multiply, Matrix.one_apply] <;> split_ifs <;> norm_num
  have hP_det : P.det ≠ 0 := by
    intro h0
    have hdet2 : (P * P).det = 0 := by rw [Matrix.det_mul, h0, zero_mul]
    rw [hP_sq, Matrix.det_smul, Matrix.det_one, mul_one] at hdet2
    exact pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0) hdet2
  have hconj : P * Matrix.fromBlocks A B B A * P =
      Matrix.fromBlocks ((2 : ℝ) • (A + B)) 0 0 ((2 : ℝ) • (A - B)) := by
    dsimp [P]; rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> ext a b <;> simp <;> ring
  have hge := rank_fromBlocks_diag_ge ((2 : ℝ) • (A + B)) ((2 : ℝ) • (A - B))
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))] at hge
  rw [← Matrix.rank_mul_eq_left_of_det_ne_zero P _ hP_det,
    ← Matrix.rank_mul_eq_right_of_det_ne_zero P _ hP_det, ← Matrix.mul_assoc, hconj]
  exact hge

private lemma rank_errorMatrix_joinHalf_step {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    let w : Fin (2 ^ m) → ℝ := fun j ↦ if j = 0 then 0 else 1
    (errorMatrix u).rank + (2 ^ m - 1) ≤
      (errorMatrix (joinHalf (u + w) (u - w))).rank := by
  intro w
  let e := halfEquiv m
  let M' : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) ℝ :=
    (errorMatrix (joinHalf (u + w) (u - w))).submatrix e e
  have hM'_rank : M'.rank = (errorMatrix (joinHalf (u + w) (u - w))).rank :=
    Matrix.rank_submatrix _ e e
  have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  have he_inl : ∀ x : Fin (2 ^ m), (e (Sum.inl x)).val = x.val := fun _ ↦ rfl
  have he_inr : ∀ x : Fin (2 ^ m), (e (Sum.inr x)).val = 2 ^ m + x.val := fun _ ↦ rfl
  have hsymm_inl : ∀ x : Fin (2 ^ m), (halfEquiv m).symm (e (Sum.inl x)) = Sum.inl x :=
    fun x ↦ (halfEquiv m).symm_apply_apply _
  have hsymm_inr : ∀ x : Fin (2 ^ m), (halfEquiv m).symm (e (Sum.inr x)) = Sum.inr x :=
    fun x ↦ (halfEquiv m).symm_apply_apply _
  have hsub_ll : ∀ n k : Fin (2 ^ m),
      (halfEquiv m).symm (e (Sum.inl n) - e (Sum.inl k)) =
        if k.val ≤ n.val then Sum.inl (n - k) else Sum.inr (n - k) := by
    intro n k
    apply (halfEquiv m).injective; rw [(halfEquiv m).apply_symm_apply]; ext
    rw [val_sub_fin_twoPow_nat, he_inl, he_inl]
    change (n.val + (2 ^ (m + 1) - k.val)) % 2 ^ (m + 1) =
      (e (if k.val ≤ n.val then Sum.inl (n - k) else Sum.inr (n - k))).val
    split_ifs with hle
    · rw [he_inl, val_sub_fin_twoPow_nat, h2m]
      have h1 : n.val + (2 ^ m + 2 ^ m - k.val) = (n.val - k.val) + (2 ^ m + 2 ^ m) * 1 := by omega
      have h2 : n.val + (2 ^ m - k.val) = (n.val - k.val) + 2 ^ m * 1 := by omega
      rw [h1, h2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [he_inr, val_sub_fin_twoPow_nat, h2m]
      have h1 : n.val + (2 ^ m + 2 ^ m - k.val) = 2 ^ m + (n.val + (2 ^ m - k.val)) := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsub_rr : ∀ n k : Fin (2 ^ m),
      e (Sum.inr n) - e (Sum.inr k) = e (Sum.inl n) - e (Sum.inl k) := by
    intro n k; ext
    have hn := n.isLt; have hk := k.isLt
    rw [val_sub_fin_twoPow_nat, val_sub_fin_twoPow_nat, he_inr, he_inr, he_inl, he_inl, h2m]
    congr 1; omega
  have hsub_lr : ∀ n k : Fin (2 ^ m),
      (halfEquiv m).symm (e (Sum.inl n) - e (Sum.inr k)) =
        if k.val ≤ n.val then Sum.inr (n - k) else Sum.inl (n - k) := by
    intro n k
    apply (halfEquiv m).injective; rw [(halfEquiv m).apply_symm_apply]; ext
    rw [val_sub_fin_twoPow_nat, he_inl, he_inr]
    change (n.val + (2 ^ (m + 1) - (2 ^ m + k.val))) % 2 ^ (m + 1) =
      (e (if k.val ≤ n.val then Sum.inr (n - k) else Sum.inl (n - k))).val
    split_ifs with hle
    · rw [he_inr, val_sub_fin_twoPow_nat, h2m]
      have h1 : n.val + (2 ^ m + 2 ^ m - (2 ^ m + k.val)) = 2 ^ m + (n.val - k.val) := by omega
      have h2 : n.val + (2 ^ m - k.val) = (n.val - k.val) + 2 ^ m * 1 := by omega
      rw [h1, h2, Nat.mod_eq_of_lt (by omega), Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    · rw [he_inl, val_sub_fin_twoPow_nat, h2m]
      have hk_le : k.val ≤ 2 ^ m := k.isLt.le
      have h1 : n.val + (2 ^ m + 2 ^ m - (2 ^ m + k.val)) = n.val + (2 ^ m - k.val) := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsub_rl : ∀ n k : Fin (2 ^ m),
      e (Sum.inr n) - e (Sum.inl k) = e (Sum.inl n) - e (Sum.inr k) := by
    intro n k; ext
    have hn := n.isLt; have hk := k.isLt
    rw [val_sub_fin_twoPow_nat, val_sub_fin_twoPow_nat, he_inr, he_inl, he_inl, he_inr, h2m]
    have hshift : (2 ^ m + n.val) + (2 ^ m + 2 ^ m - k.val) =
        (n.val + (2 ^ m + 2 ^ m - (2 ^ m + k.val))) + (2 ^ m + 2 ^ m) * 1 := by omega
    rw [hshift, Nat.add_mul_mod_self_left]
  have hxor_ll : ∀ n k : Fin (2 ^ m), finXor (e (Sum.inl n)) (e (Sum.inl k)) =
      e (Sum.inl (finXor n k)) := fun n k ↦ by ext; simp [he_inl]
  have hxor_rr : ∀ n k : Fin (2 ^ m), finXor (e (Sum.inr n)) (e (Sum.inr k)) =
      e (Sum.inl (finXor n k)) := by
    intro n k; ext
    rw [val_finXor, he_inr, he_inr, he_inl, val_finXor,
      show 2 ^ m + n.val = n.val + 2 ^ m * 1 by ring,
      show 2 ^ m + k.val = k.val + 2 ^ m * 1 by ring,
      nat_add_two_pow_mul_xor n.isLt k.isLt]
    simp
  have hxor_lr : ∀ n k : Fin (2 ^ m), finXor (e (Sum.inl n)) (e (Sum.inr k)) =
      e (Sum.inr (finXor n k)) := by
    intro n k; ext
    rw [val_finXor, he_inl, he_inr, he_inr, val_finXor,
      show n.val = n.val + 2 ^ m * 0 by ring,
      show 2 ^ m + k.val = k.val + 2 ^ m * 1 by ring,
      nat_add_two_pow_mul_xor n.isLt k.isLt]
    simp [add_comm]
  have hxor_rl : ∀ n k : Fin (2 ^ m), finXor (e (Sum.inr n)) (e (Sum.inl k)) =
      e (Sum.inr (finXor n k)) := fun n k ↦ by rw [finXor_comm, hxor_lr, finXor_comm]
  let A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
    Matrix.of fun n k ↦
      (if k.val ≤ n.val then (u + w) (n - k) else (u - w) (n - k)) - (u + w) (finXor n k)
  let B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
    Matrix.of fun n k ↦
      (if k.val ≤ n.val then (u - w) (n - k) else (u + w) (n - k)) - (u - w) (finXor n k)
  have hM'_blocks : M' = Matrix.fromBlocks A B B A := by
    ext i j
    rcases i with n | n <;> rcases j with k | k
    · simp only [M', Matrix.submatrix_apply, errorMatrix_apply, joinHalf, hsub_ll, hxor_ll,
        hsymm_inl, Matrix.fromBlocks_apply₁₁, A, Matrix.of_apply]; split_ifs <;> rfl
    · simp only [M', Matrix.submatrix_apply, errorMatrix_apply, joinHalf, hsub_lr, hxor_lr,
        hsymm_inr, Matrix.fromBlocks_apply₁₂, B, Matrix.of_apply]; split_ifs <;> rfl
    · simp only [M', Matrix.submatrix_apply, errorMatrix_apply, joinHalf, hsub_rl, hsub_lr,
        hxor_rl, hsymm_inr, Matrix.fromBlocks_apply₂₁, B, Matrix.of_apply]; split_ifs <;> rfl
    · simp only [M', Matrix.submatrix_apply, errorMatrix_apply, joinHalf, hsub_rr, hsub_ll,
        hxor_rr, hsymm_inl, Matrix.fromBlocks_apply₂₂, A, Matrix.of_apply]; split_ifs <;> rfl
  have hApB : A + B = (2 : ℝ) • errorMatrix u := by
    ext n k; simp only [Matrix.add_apply, A, B, Matrix.of_apply, Matrix.smul_apply,
      errorMatrix_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; split_ifs <;> ring
  have hAmB : A - B = twistedErrorMatrix (fun j ↦ if j = 0 then 0 else 2) := by
    ext n k; simp only [Matrix.sub_apply, A, B, Matrix.of_apply, twistedErrorMatrix,
      Pi.add_apply, Pi.sub_apply, w]; split_ifs <;> ring
  have hge := fromBlocks_conj_rank_ge A B
  rw [← hM'_blocks, hM'_rank, hApB, hAmB,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
    rank_twistedErrorMatrix_step m] at hge
  exact hge

private lemma exists_full_rank_filter (m : ℕ) :
    ∃ u : Fin (2 ^ m) → ℝ, Matrix.rank (errorMatrix u) = 2 ^ m - m - 1 := by
  induction m with
  | zero => refine ⟨0, by simp [Matrix.rank_zero]⟩
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    let w : Fin (2 ^ m) → ℝ := fun j ↦ if j = 0 then 0 else 1
    let u' := joinHalf (u + w) (u - w)
    have hle : (errorMatrix u').rank ≤ 2 ^ (m + 1) - (m + 1) - 1 := rank_errorMatrix_le u'
    have hge : (errorMatrix u).rank + (2 ^ m - 1) ≤ (errorMatrix u').rank :=
      rank_errorMatrix_joinHalf_step u
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2m_succ : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    exact ⟨u', le_antisymm hle (by omega)⟩

/-- Over `K = FractionRing (MvPolynomial (Fin (2 ^ m)) ℚ)`, the null space of the symbolic
error matrix equals `orbitConstSubmodule K m` and has dimension `m + 1`
(Appendix C, Steps 1–2 & Conclusion). -/
theorem finrank_ker_symbolicErrorMatrix (m : ℕ) :
    let R := MvPolynomial (Fin (2 ^ m)) ℚ
    let K := FractionRing R
    Module.finrank K
      (LinearMap.ker (Matrix.mulVecLin ((symbolicErrorMatrix m).map (algebraMap R K)))) =
      m + 1 := by
  intro R K
  set M_K := (symbolicErrorMatrix m).map (algebraMap R K)
  have hfin_ge : m + 1 ≤ Module.finrank K (LinearMap.ker (Matrix.mulVecLin M_K)) := by
    rw [← finrank_orbitConstSubmodule K m]
    exact Submodule.finrank_mono (orbitConst_le_ker_symbolicErrorMatrix m)
  obtain ⟨u, hu⟩ := exists_full_rank_filter m
  have hrank_ge : 2 ^ m - m - 1 ≤ M_K.rank := by
    rw [← hu, ← eval_symbolicErrorMatrix u]
    exact rank_map_le_rank_fractionRing (MvPolynomial.eval₂Hom (Rat.castHom ℝ) u) _
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M_K)
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  omega

/-- Over `K = FractionRing (MvPolynomial (Fin (2 ^ m)) ℚ)`, the symbolic error matrix has rank
`2 ^ m - m - 1` (Appendix C, Conclusion). -/
theorem rank_symbolicErrorMatrix (m : ℕ) :
    let R := MvPolynomial (Fin (2 ^ m)) ℚ
    let K := FractionRing R
    Matrix.rank ((symbolicErrorMatrix m).map (algebraMap R K)) = 2 ^ m - m - 1 := by
  intro R K
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin ((symbolicErrorMatrix m).map (algebraMap R K)))
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    finrank_ker_symbolicErrorMatrix m] at hrn
  omega

/-- There exists a nonzero integer multivariate polynomial `P : MvPolynomial (Fin (2 ^ m)) ℤ`
such that whenever `P(u) ≠ 0`, `rank(errorMatrix u) = 2 ^ m - m - 1` and
`ker(errorMatrix u) = zeroErrorSubspace m` (Theorem 6). -/
theorem exists_nonzero_poly_rank_errorMatrix (m : ℕ) :
    ∃ P : MvPolynomial (Fin (2 ^ m)) ℤ, P ≠ 0 ∧
      ∀ u : Fin (2 ^ m) → ℝ,
        MvPolynomial.eval u (MvPolynomial.map (Int.castRingHom ℝ) P) ≠ 0 →
          Matrix.rank (errorMatrix u) = 2 ^ m - m - 1 ∧
          LinearMap.ker (Matrix.mulVecLin (errorMatrix u)) = zeroErrorSubspace m := by
  let R := MvPolynomial (Fin (2 ^ m)) ℚ
  let K := FractionRing R
  set M_K := (symbolicErrorMatrix m).map (algebraMap R K)
  have hrank_K : M_K.rank = 2 ^ m - m - 1 := rank_symbolicErrorMatrix m
  obtain ⟨rowIdx, colIdx, hdet_K⟩ := exists_submatrix_det_ne_zero_of_rank M_K
  let rIdx : Fin (2 ^ m - m - 1) → Fin (2 ^ m) := fun i ↦ rowIdx (finCongr hrank_K.symm i)
  let cIdx : Fin (2 ^ m - m - 1) → Fin (2 ^ m) := fun j ↦ colIdx (finCongr hrank_K.symm j)
  let Q_rat : R := ((symbolicErrorMatrix m).submatrix rIdx cIdx).det
  have hQ_ne : Q_rat ≠ 0 := by
    intro h0; apply hdet_K
    have heq : (((symbolicErrorMatrix m).submatrix rIdx cIdx).map (algebraMap R K)).det =
        (algebraMap R K) Q_rat :=
      ((algebraMap R K).map_det ((symbolicErrorMatrix m).submatrix rIdx cIdx)).symm
    rw [h0, map_zero] at heq
    have hre : ((symbolicErrorMatrix m).submatrix rIdx cIdx).map (algebraMap R K) =
        (M_K.submatrix rowIdx colIdx).reindex (finCongr hrank_K) (finCongr hrank_K) := rfl
    rw [hre, Matrix.det_reindex_self] at heq
    exact heq
  let D : ℕ := ∏ α ∈ Q_rat.support, (Q_rat.coeff α).den
  have hD_pos : 0 < D := Finset.prod_pos fun α _ ↦ (Q_rat.coeff α).pos
  let P : MvPolynomial (Fin (2 ^ m)) ℤ :=
    ∑ α ∈ Q_rat.support,
      MvPolynomial.monomial α ((Q_rat.coeff α).num * (D / (Q_rat.coeff α).den : ℕ))
  have hP_rat : MvPolynomial.map (Int.castRingHom ℚ) P = MvPolynomial.C (D : ℚ) * Q_rat := by
    ext α
    rw [MvPolynomial.coeff_C_mul]
    simp only [P, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum]
    by_cases hmem : α ∈ Q_rat.support
    · rw [Finset.sum_eq_single α]
      · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, Int.coe_castRingHom, Int.cast_mul,
          Int.cast_natCast]
        have hdvd : (Q_rat.coeff α).den ∣ D := Finset.dvd_prod_of_mem _ hmem
        have hcast : ((D / (Q_rat.coeff α).den : ℕ) : ℚ) =
            (D : ℚ) / ((Q_rat.coeff α).den : ℚ) :=
          Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Q_rat.coeff α).den_nz)
        calc ((Q_rat.coeff α).num : ℚ) * ((D / (Q_rat.coeff α).den : ℕ) : ℚ)
            = ((Q_rat.coeff α).num : ℚ) * ((D : ℚ) / ((Q_rat.coeff α).den : ℚ)) := by rw [hcast]
          _ = (D : ℚ) * (((Q_rat.coeff α).num : ℚ) / ((Q_rat.coeff α).den : ℚ)) := by ring
          _ = (D : ℚ) * Q_rat.coeff α := by rw [Rat.num_div_den]
      · intro β _ hβα; simp [MvPolynomial.coeff_monomial, hβα]
      · intro hnot; exact False.elim (hnot hmem)
    · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
      exact Finset.sum_eq_zero fun β hβ ↦ by
        simp [MvPolynomial.coeff_monomial, show β ≠ α from fun h ↦ hmem (h ▸ hβ)]
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
    rw [map_zero, hP_rat] at h1
    rcases mul_eq_zero.mp h1 with hD0 | hQ0
    · exact MvPolynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hD_pos.ne') hD0
    · exact hQ_ne hQ0
  refine ⟨P, hP_ne, fun u hu ↦ ?_⟩
  have hmap_comp : MvPolynomial.map (Int.castRingHom ℝ) P =
      MvPolynomial.map (Rat.castHom ℝ) (MvPolynomial.map (Int.castRingHom ℚ) P) := by
    rw [MvPolynomial.map_map]; rfl
  have heval_det : MvPolynomial.eval u (MvPolynomial.map (Int.castRingHom ℝ) P) =
      (D : ℝ) * ((errorMatrix u).submatrix rIdx cIdx).det := by
    rw [hmap_comp, hP_rat, map_mul, MvPolynomial.map_C, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_map]
    congr 1
    have heq : (errorMatrix u).submatrix rIdx cIdx =
        ((symbolicErrorMatrix m).submatrix rIdx cIdx).map
          (MvPolynomial.eval₂Hom (Rat.castHom ℝ) u) := by
      rw [← eval_symbolicErrorMatrix u]; rfl
    rw [heq]
    have hdet_eq := ((MvPolynomial.eval₂Hom (Rat.castHom ℝ) u).map_det
      ((symbolicErrorMatrix m).submatrix rIdx cIdx))
    rw [MvPolynomial.coe_eval₂Hom] at hdet_eq
    exact hdet_eq
  have hdet_u : ((errorMatrix u).submatrix rIdx cIdx).det ≠ 0 := fun h0 ↦
    hu (by rw [heval_det, h0, mul_zero])
  have hrank_u : Matrix.rank (errorMatrix u) = 2 ^ m - m - 1 := by
    apply le_antisymm (rank_errorMatrix_le u)
    calc 2 ^ m - m - 1 = Fintype.card (Fin (2 ^ m - m - 1)) := (Fintype.card_fin _).symm
      _ = ((errorMatrix u).submatrix rIdx cIdx).rank := (Matrix.rank_of_det_ne_zero hdet_u).symm
      _ ≤ Matrix.rank (errorMatrix u) := Matrix.rank_submatrix_le _ rIdx cIdx
  refine ⟨hrank_u, ?_⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (errorMatrix u))
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hrank_u] at hrn
  have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
  have hfin_eq : Module.finrank ℝ (zeroErrorSubspace m) =
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (errorMatrix u))) := by
    rw [finrank_zeroErrorSubspace m]; omega
  exact (Submodule.eq_of_le_of_finrank_eq (zeroErrorSubspace_le_ker u) hfin_eq).symm

private lemma measurable_mvPolynomial_eval (d : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    Measurable (fun u : Fin d → ℝ ↦ MvPolynomial.eval u Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [measurable_const]
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (measurable_pi_apply i)

private lemma volume_mvPolynomial_zero_eq_zero :
    ∀ (d : ℕ) (Q : MvPolynomial (Fin d) ℝ), Q ≠ 0 →
      MeasureTheory.volume {u : Fin d → ℝ | MvPolynomial.eval u Q = 0} = 0
  | 0, Q, hQ => by
    have hcoeff : Q.coeff 0 ≠ 0 := fun h0 ↦ hQ (by
      ext α; have hα : α = 0 := Subsingleton.elim _ _; subst hα; simpa using h0)
    have hemp : {u : Fin 0 → ℝ | MvPolynomial.eval u Q = 0} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hu : u = 0 := Subsingleton.elim _ _; subst hu; rw [MvPolynomial.eval_zero]; exact hcoeff
    rw [hemp, MeasureTheory.measure_empty]
  | d + 1, Q, hQ => by
    let P₁ : Polynomial (MvPolynomial (Fin d) ℝ) := MvPolynomial.finSuccEquiv ℝ d Q
    have hP₁ : P₁ ≠ 0 := fun h0 ↦
      hQ ((MvPolynomial.finSuccEquiv ℝ d).injective (by simpa [P₁] using h0))
    let c : MvPolynomial (Fin d) ℝ := P₁.leadingCoeff
    have hnull_c : MeasureTheory.volume {y : Fin d → ℝ | MvPolynomial.eval y c = 0} = 0 :=
      volume_mvPolynomial_zero_eq_zero d c (Polynomial.leadingCoeff_ne_zero.mpr hP₁)
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hmp0 := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0).symm
    have hswap := MeasureTheory.Measure.measurePreserving_swap
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (ν := (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ)))
    let S : Set (Fin (d + 1) → ℝ) := {u | MvPolynomial.eval u Q = 0}
    have hS_meas : MeasurableSet S :=
      measurableSet_eq_fun (measurable_mvPolynomial_eval (d + 1) Q) measurable_const
    have hswap_eq : e0.symm ⁻¹' S = Prod.swap ⁻¹' (Prod.swap ⁻¹' (e0.symm ⁻¹' S)) := by
      ext ⟨t, y⟩; simp
    have hswap_meas : MeasurableSet (Prod.swap ⁻¹' (e0.symm ⁻¹' S)) :=
      measurable_swap (e0.symm.measurable hS_meas)
    change MeasureTheory.volume S = 0
    rw [← hmp0.measure_preimage (s := S) hS_meas.nullMeasurableSet,
      MeasureTheory.Measure.volume_eq_prod, hswap_eq,
      hswap.measure_preimage (s := Prod.swap ⁻¹' (e0.symm ⁻¹' S)) hswap_meas.nullMeasurableSet,
      MeasureTheory.Measure.measure_prod_null hswap_meas]
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hnull_c] with y hy
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hy
    let qy : Polynomial ℝ := P₁.map (MvPolynomial.eval y)
    have hqy_ne : qy ≠ 0 := fun h0 ↦ hy (by
      have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff P₁.natDegree) h0
      simpa [qy, Polynomial.coeff_map, c] using hcoeff)
    have hslice : Prod.mk y ⁻¹' (Prod.swap ⁻¹' (e0.symm ⁻¹' S)) ⊆ (qy.roots.toFinset : Set ℝ) := by
      intro t ht
      simp only [Set.mem_preimage, Prod.swap_prod_mk, S, Set.mem_ofPred_eq] at ht
      have h_eq : e0 (Fin.cons t y) = (t, y) := e0.apply_symm_apply (t, y)
      have hsymm_eq : e0.symm (t, y) = Fin.cons t y := by rw [← h_eq, e0.symm_apply_apply]
      have hcons : MvPolynomial.eval (Fin.cons t y) Q = 0 := by rwa [← hsymm_eq]
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hqy_ne]
      change qy.eval t = 0; dsimp only [qy, P₁]
      rw [← MvPolynomial.eval_eq_eval_mv_eval']; exact hcons
    exact MeasureTheory.measure_mono_null hslice
      ((Finset.finite_toSet _).measure_zero MeasureTheory.volume)

private lemma volume_intPoly_zero_eq_zero (d : ℕ) (P : MvPolynomial (Fin d) ℤ) (hP : P ≠ 0) :
    MeasureTheory.volume
      {u : Fin d → ℝ | MvPolynomial.eval u (MvPolynomial.map (Int.castRingHom ℝ) P) = 0} = 0 :=
  volume_mvPolynomial_zero_eq_zero d _ fun h0 ↦
    hP (MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by simpa using h0))

/-- For generic `u : Fin (2 ^ m) → ℝ` (outside a Lebesgue measure-zero algebraic set),
`Matrix.rank (errorMatrix u) = 2 ^ m - m - 1` (Theorem 6). -/
theorem volume_rank_errorMatrix_ne_eq_zero (m : ℕ) :
    MeasureTheory.volume
      {u : Fin (2 ^ m) → ℝ | Matrix.rank (errorMatrix u) ≠ 2 ^ m - m - 1} = 0 := by
  obtain ⟨P, hP_ne, hP⟩ := exists_nonzero_poly_rank_errorMatrix m
  refine MeasureTheory.measure_mono_null (fun u hu ↦ ?_)
    (volume_intPoly_zero_eq_zero (2 ^ m) P hP_ne)
  simp only [Set.mem_ofPred_eq] at hu ⊢; by_contra hne; exact hu (hP u hne).1

/-- For generic `u : Fin (2 ^ m) → ℝ` (outside a Lebesgue measure-zero algebraic set),
`LinearMap.ker (Matrix.mulVecLin (errorMatrix u)) = zeroErrorSubspace m`
(Theorem 6). -/
theorem volume_ker_errorMatrix_ne_eq_zero (m : ℕ) :
    MeasureTheory.volume
      {u : Fin (2 ^ m) → ℝ |
        LinearMap.ker (Matrix.mulVecLin (errorMatrix u)) ≠ zeroErrorSubspace m} = 0 := by
  obtain ⟨P, hP_ne, hP⟩ := exists_nonzero_poly_rank_errorMatrix m
  refine MeasureTheory.measure_mono_null (fun u hu ↦ ?_)
    (volume_intPoly_zero_eq_zero (2 ^ m) P hP_ne)
  simp only [Set.mem_ofPred_eq] at hu ⊢; by_contra hne; exact hu (hP u hne).2

end AppendixCAndTheorem6

/-! ### Non-Generic Zero-Error Filters and Concrete Numerical Witnesses -/

section RemarksAndWitnesses

/-- The error matrix `errorMatrix u` vanishes identically if and only if `u` lies in the
universal zero-error subspace `zeroErrorSubspace m` (Section 4.3 Remark). -/
theorem errorMatrix_eq_zero_iff_mem_zeroErrorSubspace {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    errorMatrix u = 0 ↔ u ∈ zeroErrorSubspace m := by
  rw [mem_zeroErrorSubspace_iff_orbit_const]
  constructor
  · intro h0 g j
    rcases g with ⟨g, hg⟩; change u (g j) = u j
    induction hg using Subgroup.closure_induction generalizing j with
    | mem x hx =>
      rcases hx with ⟨n, rfl⟩
      have hent := congrFun (congrFun h0 n) (n - j)
      simp only [errorMatrix_apply, Matrix.zero_apply, sub_eq_zero, sub_sub_cancel] at hent
      rw [rho_apply]; exact hent.symm
    | one => rfl
    | mul x y _ _ ihx ihy => simp only [Equiv.Perm.mul_apply]; rw [ihx, ihy]
    | inv x _ ihx =>
      have h := ihx (x.symm j); change u (x.symm j) = u j; rw [← h, x.apply_symm_apply]
  · intro horb
    ext n k; simp only [errorMatrix_apply, Matrix.zero_apply, sub_eq_zero]
    let g : mismatchGroup m := ⟨rho n, Subgroup.subset_closure ⟨n, rfl⟩⟩
    have hact : g • (n - k) = finXor n k := rho_sub_self n k
    rw [← hact]; exact (horb g (n - k)).symm

/-- Non-generic $N = 4$ (`m = 2`) witness `u = ![0, 1, 0, 1]` satisfying `errorMatrix u = 0`
(Section 4.3 Remark). -/
theorem errorMatrix_nonGeneric_four :
    let u : Fin (2 ^ 2) → ℝ := ![0, 1, 0, 1]
    errorMatrix u = 0 := by
  intro u; ext n k; fin_cases n <;> fin_cases k <;> simp [u, errorMatrix_apply, finXor_def]

/-- Rank collapse `rank(errorMatrix ![0, 1, 0, 1]) = 0` at $N = 4$ (`m = 2`). -/
theorem rank_errorMatrix_nonGeneric_four :
    let u : Fin (2 ^ 2) → ℝ := ![0, 1, 0, 1]
    Matrix.rank (errorMatrix u) = 0 := by
  intro u; rw [errorMatrix_nonGeneric_four, Matrix.rank_zero]

/-- Concrete $N = 4$ (`m = 2`) ramp witness `u*(k) = k` achieving the generic rank
`1 = 2 ^ 2 - 2 - 1` (Appendix C Remark). -/
theorem rank_errorMatrix_ramp_four :
    Matrix.rank (errorMatrix (fun k : Fin (2 ^ 2) ↦ (k.val : ℝ))) = 1 := by
  let u : Fin (2 ^ 2) → ℝ := fun k ↦ (k.val : ℝ)
  apply le_antisymm (rank_errorMatrix_le u)
  have hdet : ((errorMatrix u).submatrix (![0] : Fin 1 → Fin (2 ^ 2)) ![1]).det ≠ 0 := by
    rw [Matrix.det_fin_one]; simp [errorMatrix_apply, u, finXor_def]; norm_num
  exact (Fintype.card_fin 1).symm.trans_le
    ((Matrix.rank_of_det_ne_zero hdet).symm.trans_le (Matrix.rank_submatrix_le _ _ _))

/-- Concrete $N = 8$ (`m = 3`) ramp witness `u*(k) = k` achieving the generic rank
`4 = 2 ^ 3 - 3 - 1` (Appendix C Remark). -/
theorem rank_errorMatrix_ramp_eight :
    Matrix.rank (errorMatrix (fun k : Fin (2 ^ 3) ↦ (k.val : ℝ))) = 4 := by
  let u : Fin (2 ^ 3) → ℝ := fun k ↦ (k.val : ℝ)
  apply le_antisymm (rank_errorMatrix_le u)
  let rIdx : Fin 4 → Fin (2 ^ 3) := ![0, 1, 2, 4]
  let cIdx : Fin 4 → Fin (2 ^ 3) := ![1, 2, 3, 5]
  let M4_int : Matrix (Fin 4) (Fin 4) ℤ :=
    !![6, 4, 2, -2; 0, 4, 4, 0; -2, 0, 6, -2; -2, -4, -6, 6]
  have hsub_eq : (errorMatrix u).submatrix rIdx cIdx = M4_int.map (Int.castRingHom ℝ) := by
    ext i j
    simp only [Matrix.submatrix_apply, errorMatrix_apply, u, Matrix.map_apply, Int.coe_castRingHom]
    have hval : ((rIdx i - cIdx j : Fin (2 ^ 3)).val : ℤ) - ((finXor (rIdx i) (cIdx j)).val : ℤ) =
        M4_int i j := by fin_cases i <;> fin_cases j <;> decide
    exact_mod_cast hval
  have hdet : ((errorMatrix u).submatrix rIdx cIdx).det ≠ 0 := by
    rw [hsub_eq]; change ((Int.castRingHom ℝ).mapMatrix M4_int).det ≠ 0
    rw [← (Int.castRingHom ℝ).map_det M4_int]; exact Int.cast_ne_zero.mpr (by decide)
  exact (Fintype.card_fin 4).symm.trans_le
    ((Matrix.rank_of_det_ne_zero hdet).symm.trans_le (Matrix.rank_submatrix_le _ rIdx cIdx))

end RemarksAndWitnesses

end Papers.arxiv_2607_15293
