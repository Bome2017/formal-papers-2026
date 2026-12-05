module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shen Harman, Dana Paquin, "The One-Power
   Erdős Conjecture for Primes $p \equiv 7 \pmod{36}$", arXiv:2610.07214,
   https://arxiv.org/abs/2610.07214. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07214.Structure
public import PaperLib.NumberTheory.Sieve.ErdosOnePower
public import PaperLib.NumberTheory.RomanoffSumset.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Local Densities, Lattice Sums, and Moment Estimates for Primes $p \equiv 7 \pmod{36}$

This module formalizes the local density lemma, squarefree tuple-LCM lattice sums, and moment
bounds of Section 4 of Shen Harman and Dana Paquin, *"The One-Power Erdős Conjecture for Primes
$p \equiv 7 \pmod{36}$"* (`arXiv:2610.07214`), together with dyadic Cauchy–Schwarz / Hölder
inequalities for finite products.

Every declaration in this module is proved in Lean with standard axioms (zero `megatheorem`,
zero `sorry`, zero custom axioms).

## Main declarations

- **Local densities (`lem:local`)**:
  - `fourShift`, `fourShift_def`, `fourShift_zero`, `fourShift_one`, `fourShift_two`,
    `fourShift_three`, `fourShift_eq_two_pow`: shifts `(1, 2, 4, 8)` corresponding to the four
    primary and fallback remainders `p - 1`, `p - 2`, `p - 4`, `p - 8`.
  - `localResidue`, `localResidue_def`, `localResidueZ`, `localResidueZ_def`,
    `modEq_localResidueZ_iff`, `fourFormZ_sq_dvd_iff_modEq`, `fourFormNat_sq_dvd_iff_modEq`,
    `sub_two_pow_sq_dvd_iff_modEq`, `primeCountingMod_localResidueZ_eq_card`: Chinese Remainder
    residue classes modulo `36 * q ^ 2` characterizing `p ≡ 7 [MOD 36]` and `q ^ 2 ∣ p - c`.
  - `isCoprime_localResidueZ`, `tendsto_local_density_two_pow`, `tendsto_local_density_fourForm`:
    admissibility of `localResidueZ q (2 ^ a)` modulo `36 * q ^ 2` and relative prime density
    `1 / (q * (q - 1))` within the progression `p ≡ 7 [MOD 36]`.
  - `localResidueZ_two_pow_not_modEq`, `localResidueZ_not_modEq_of_ne`: mutual distinctness of
    the residue classes modulo `36 * q ^ 2` for distinct admissible exponents within width `< 20`
    and for distinct forms `i ≠ j` in `Fin 4`.
- **Lattice sums (`lem:lattice`)**:
  - `tupleLcmFinset`, `tupleLcmFinset_def`, `mem_tupleLcmFinset`,
    `card_tupleLcmFinset_eq_of_squarefree`, `card_quadLcmFinset_eq_of_squarefree`,
    `card_sixteenLcmFinset_eq_of_squarefree`: fibers of squarefree `t`-tuples with prescribed
    least common multiple `L` and their exact counts `(2 ^ t - 1) ^ ω(L)`.
  - `latticeSum`, `latticeSum_def`, `summable_pow_omega_div_rpow`,
    `summable_fifteen_omega_div_rpow`, `sum_pow_omega_div_sq_le`, `sum_pow_omega_div_sq_gt_le`,
    `summable_pow_omega_div_sq_gt`, `tsum_pow_omega_div_sq_gt_le`,
    `sum_fifteen_omega_div_sq_gt_le`, `tsum_fifteen_omega_div_sq_gt_le`, `sum_pow_omega_le_le`,
    `sum_fifteen_omega_le_le`: convergence of
    `\sum_{L \ge 1,\, \mu^2(L) = 1} C^{\omega(L)} / L^{3/2}` and Rankin-trick tail and prefix
    bounds.
- **Fourth moments, dyadic $2^m$-th moments, and dyadic Cauchy–Schwarz (`lem:moments`,
  `rem:sfscope`)**:
  - `sqfreeDivCount`, `sqfreeDivCount_def`, `sqfreeDivTailCount`, `sqfreeDivTailCount_def`,
    `sqfreeDivTailCount_le_sqfreeDivCount`: squarefree square-divisor counts `D_c(n)` and
    `D_c^{>y}(n)`.
  - `sum_Ioc_sqfreeDivCount_pow_le`, `sum_Ioc_sqfreeDivTailCount_pow_le`,
    `pow_two_pow_moment_sqfreeDivCount`, `pow_two_pow_moment_sqfreeDivTailCount`,
    `fourth_moment_sqfreeDivCount`, `fourth_moment_sqfreeDivTailCount_le_div_sqrt`,
    `fourth_moment_sqfreeDivTailCount`, `sixteenth_moment_sqfreeDivCount`,
    `sixteenth_moment_sqfreeDivTailCount`: dyadic `2 ^ m`-th moment bounds and specializations at
    `m = 2` (fourth moments) and `m = 4` (sixteenth moments).
  - `sum_prod_fin_two_pow_le`, `sum_prod_fin_le_of_le_two_pow`, `sum_prod_fin_four_le`,
    `sum_prod_fin_le_four`: dyadic Cauchy–Schwarz and padded Hölder bounds for finite products.

## Source correspondence

- `Harman-Paquin-arXiv.tex`, Section 4:
  `\label{lem:local}`, and `\label{rem:sfscope}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07214

/-! ### 1. Local Densities and Distinctness of Residue Classes -/

/-- The four remainder shifts `(1, 2, 4, 8)` corresponding to `p - 1`, `p - 2`, `p - 4`, `p - 8`. -/
def fourShift : Fin 4 → ℕ :=
  ![1, 2, 4, 8]

/-- Definitional equality for `fourShift`. -/
theorem fourShift_def : fourShift = ![1, 2, 4, 8] :=
  rfl

@[simp, grind =] theorem fourShift_zero : fourShift 0 = 1 := rfl
@[simp, grind =] theorem fourShift_one : fourShift 1 = 2 := rfl
@[simp, grind =] theorem fourShift_two : fourShift 2 = 4 := rfl
@[simp, grind =] theorem fourShift_three : fourShift 3 = 8 := rfl

/-- Each entry `fourShift i` equals `2 ^ (i : ℕ)`. -/
theorem fourShift_eq_two_pow (i : Fin 4) : fourShift i = 2 ^ (i : ℕ) := by
  fin_cases i <;> decide

private lemma fourShift_le_eight (i : Fin 4) : fourShift i ≤ 8 := by
  fin_cases i <;> decide

private lemma coprime_thirtysix_sq_of_prime_five_le {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    Nat.Coprime 36 (q ^ 2) := by
  have hq2 : ¬ q ∣ 2 := fun h ↦ by
    have hle := Nat.le_of_dvd (by decide) h
    omega
  have hq3 : ¬ q ∣ 3 := fun h ↦ by
    have hle := Nat.le_of_dvd (by decide) h
    omega
  have hcop2 : Nat.Coprime 2 q := (hq.coprime_iff_not_dvd.mpr hq2).symm
  have hcop3 : Nat.Coprime 3 q := (hq.coprime_iff_not_dvd.mpr hq3).symm
  have hcop36 : Nat.Coprime 36 q := by
    rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num]
    exact (hcop2.pow_left 2).mul_left (hcop3.pow_left 2)
  exact hcop36.pow_right 2

/-- The canonical residue in `{0, ..., 36 * q ^ 2 - 1}` congruent to `7` modulo `36` and `c`
modulo `q ^ 2` when `Nat.Coprime 36 (q ^ 2)` (and `0` otherwise). -/
def localResidue (q c : ℕ) : ℕ :=
  if h : Nat.Coprime 36 (q ^ 2) then (Nat.chineseRemainder h 7 c).1 else 0

/-- Definitional equality for `localResidue`. -/
theorem localResidue_def (q c : ℕ) :
    localResidue q c =
      if h : Nat.Coprime 36 (q ^ 2) then (Nat.chineseRemainder h 7 c).1 else 0 :=
  rfl

/-- Integer cast of `localResidue q c`. -/
def localResidueZ (q c : ℕ) : ℤ :=
  (localResidue q c : ℤ)

/-- Definitional equality for `localResidueZ`. -/
theorem localResidueZ_def (q c : ℕ) : localResidueZ q c = (localResidue q c : ℤ) :=
  rfl

private lemma localResidue_modEq_thirtysix {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (c : ℕ) :
    localResidue q c ≡ 7 [MOD 36] := by
  have hcop := coprime_thirtysix_sq_of_prime_five_le hq hq5
  rw [localResidue_def, dite_eq_left hcop]
  exact (Nat.chineseRemainder hcop 7 c).2.1

private lemma localResidue_modEq_sq {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (c : ℕ) :
    localResidue q c ≡ c [MOD q ^ 2] := by
  have hcop := coprime_thirtysix_sq_of_prime_five_le hq hq5
  rw [localResidue_def, dite_eq_left hcop]
  exact (Nat.chineseRemainder hcop 7 c).2.2

/-- Upper bound `localResidue q c < 36 * q ^ 2` for prime `q ≥ 5`. -/
theorem localResidue_lt {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (c : ℕ) :
    localResidue q c < 36 * q ^ 2 := by
  have hcop := coprime_thirtysix_sq_of_prime_five_le hq hq5
  rw [localResidue_def, dite_eq_left hcop]
  exact Nat.chineseRemainder_lt_mul hcop 7 c (by decide) (by positivity)

/-- Chinese Remainder characterization over `ℤ`: for any `p : ℤ`, prime `q ≥ 5`, and `c : ℕ`,
`p ≡ 7 [ZMOD 36] ∧ (q : ℤ) ^ 2 ∣ p - (c : ℤ)` if and only if
`p ≡ localResidueZ q c [ZMOD ((36 * q ^ 2 : ℕ) : ℤ)]`. -/
theorem modEq_localResidueZ_iff (p : ℤ) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (c : ℕ) :
    (p ≡ 7 [ZMOD 36] ∧ (q : ℤ) ^ 2 ∣ p - (c : ℤ)) ↔
      p ≡ localResidueZ q c [ZMOD ((36 * q ^ 2 : ℕ) : ℤ)] := by
  have hcopN : Nat.Coprime 36 (q ^ 2) := coprime_thirtysix_sq_of_prime_five_le hq hq5
  have hcopZ : IsCoprime (36 : ℤ) ((q ^ 2 : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcopN
  have h36Z : localResidueZ q c ≡ 7 [ZMOD 36] := by
    rw [localResidueZ_def]
    exact Int.natCast_modEq_iff.mpr (localResidue_modEq_thirtysix hq hq5 c)
  have hq2Z : localResidueZ q c ≡ (c : ℤ) [ZMOD ((q ^ 2 : ℕ) : ℤ)] := by
    rw [localResidueZ_def]
    exact Int.natCast_modEq_iff.mpr (localResidue_modEq_sq hq hq5 c)
  have hq2_dvd_c : (q : ℤ) ^ 2 ∣ localResidueZ q c - (c : ℤ) := by
    have h := Int.modEq_iff_dvd.mp hq2Z.symm
    push_cast at h
    exact h
  nth_rw 2 [Int.modEq_iff_dvd]
  rw [show ((36 * q ^ 2 : ℕ) : ℤ) = (36 : ℤ) * ((q ^ 2 : ℕ) : ℤ) by push_cast; rfl]
  have hmul_iff : (36 : ℤ) * ((q ^ 2 : ℕ) : ℤ) ∣ localResidueZ q c - p ↔
      (36 : ℤ) ∣ localResidueZ q c - p ∧ ((q ^ 2 : ℕ) : ℤ) ∣ localResidueZ q c - p :=
    ⟨fun h ↦ ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun ⟨h1, h2⟩ ↦ hcopZ.mul_dvd h1 h2⟩
  rw [hmul_iff]
  refine and_congr ?_ ?_
  · rw [← Int.modEq_iff_dvd]
    exact ⟨fun hp ↦ hp.trans h36Z.symm, fun hp ↦ hp.trans h36Z⟩
  · have hcast : ((q ^ 2 : ℕ) : ℤ) = (q : ℤ) ^ 2 := by push_cast; rfl
    rw [hcast]
    constructor
    · intro hp
      have hsub : (q : ℤ) ^ 2 ∣ (localResidueZ q c - (c : ℤ)) - (p - (c : ℤ)) :=
        dvd_sub hq2_dvd_c hp
      have heq : (localResidueZ q c - (c : ℤ)) - (p - (c : ℤ)) = localResidueZ q c - p := by
        ring
      rwa [heq] at hsub
    · intro hp
      have hsub : (q : ℤ) ^ 2 ∣ (localResidueZ q c - (c : ℤ)) - (localResidueZ q c - p) :=
        dvd_sub hq2_dvd_c hp
      have heq : (localResidueZ q c - (c : ℤ)) - (localResidueZ q c - p) = p - (c : ℤ) := by
        ring
      rwa [heq] at hsub

/-- Over `ℤ`, for any `p : ℤ`, prime `q ≥ 5`, and `i : Fin 4`,
`p ≡ 7 [ZMOD 36] ∧ (q : ℤ) ^ 2 ∣ fourFormZ (xCoordZ p) i` if and only if
`p ≡ localResidueZ q (fourShift i) [ZMOD ((36 * q ^ 2 : ℕ) : ℤ)]`. -/
theorem fourFormZ_sq_dvd_iff_modEq (p : ℤ) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (i : Fin 4) :
    (p ≡ 7 [ZMOD 36] ∧ (q : ℤ) ^ 2 ∣ fourFormZ (xCoordZ p) i) ↔
      p ≡ localResidueZ q (fourShift i) [ZMOD ((36 * q ^ 2 : ℕ) : ℤ)] := by
  rw [← modEq_localResidueZ_iff p hq hq5 (fourShift i)]
  refine and_congr_right fun hp ↦ ?_
  fin_cases i
  · exact (int_sq_dvd_sub_one_iff hp hq hq5).symm
  · exact (int_sq_dvd_sub_two_iff hp q).symm
  · exact (int_sq_dvd_sub_four_iff hp hq hq5).symm
  · exact (int_sq_dvd_sub_eight_iff hp q).symm

/-- Over `ℕ`, for any `p : ℕ` with `8 < p`, prime `q ≥ 5`, and `i : Fin 4`,
`p ≡ 7 [MOD 36] ∧ q ^ 2 ∣ fourFormNat (xCoord p) i` if and only if
`(p : ℤ) ≡ localResidueZ q (fourShift i) [ZMOD ((36 * q ^ 2 : ℕ) : ℤ)]`. -/
theorem fourFormNat_sq_dvd_iff_modEq {p : ℕ} (hp8 : 8 < p) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (i : Fin 4) :
    (p ≡ 7 [MOD 36] ∧ q ^ 2 ∣ fourFormNat (xCoord p) i) ↔
      (p : ℤ) ≡ localResidueZ q (fourShift i) [ZMOD ((36 * q ^ 2 : ℕ) : ℤ)] := by
  rw [← modEq_localResidueZ_iff (p : ℤ) hq hq5 (fourShift i)]
  have hmod : (p ≡ 7 [MOD 36]) ↔ ((p : ℤ) ≡ 7 [ZMOD 36]) := Int.natCast_modEq_iff.symm
  have hdvd_iff : p ≡ 7 [MOD 36] →
      (q ^ 2 ∣ fourFormNat (xCoord p) i ↔ (q : ℤ) ^ 2 ∣ (p : ℤ) - (fourShift i : ℤ)) := by
    intro hp
    have hle : fourShift i ≤ p := le_trans (fourShift_le_eight i) (by omega)
    have hdvdZ : (q ^ 2 ∣ p - fourShift i) ↔
        ((q : ℤ) ^ 2 ∣ (p : ℤ) - (fourShift i : ℤ)) := by
      rw [← Int.natCast_dvd_natCast (m := q ^ 2) (n := p - fourShift i), Int.ofNat_sub hle]
      push_cast
      rfl
    rw [← hdvdZ]
    fin_cases i
    · exact (sq_dvd_sub_one_iff hp hq hq5).symm
    · exact (sq_dvd_sub_two_iff hp).symm
    · exact (sq_dvd_sub_four_iff hp hq hq5).symm
    · exact (sq_dvd_sub_eight_iff hp).symm
  exact ⟨fun ⟨hp, hd⟩ ↦ ⟨hmod.mp hp, (hdvd_iff hp).mp hd⟩,
    fun ⟨hp, hd⟩ ↦ ⟨hmod.mpr hp, (hdvd_iff (hmod.mpr hp)).mpr hd⟩⟩

/-- Over `ℕ`, for any `p : ℕ` with `2 ^ a < p` and prime `q ≥ 5`,
`p ≡ 7 [MOD 36] ∧ q ^ 2 ∣ p - 2 ^ a` if and only if
`(p : ℤ) ≡ localResidueZ q (2 ^ a) [ZMOD ((36 * q ^ 2 : ℕ) : ℤ)]`. -/
theorem sub_two_pow_sq_dvd_iff_modEq {p a : ℕ} (ha : 2 ^ a < p) {q : ℕ} (hq : q.Prime)
    (hq5 : 5 ≤ q) :
    (p ≡ 7 [MOD 36] ∧ q ^ 2 ∣ p - 2 ^ a) ↔
      (p : ℤ) ≡ localResidueZ q (2 ^ a) [ZMOD ((36 * q ^ 2 : ℕ) : ℤ)] := by
  rw [← modEq_localResidueZ_iff (p : ℤ) hq hq5 (2 ^ a)]
  refine and_congr Int.natCast_modEq_iff.symm ?_
  rw [← Int.natCast_dvd_natCast (m := q ^ 2) (n := p - 2 ^ a), Int.ofNat_sub ha.le]
  push_cast
  rfl

/-- Bridge identifying `Nat.primeCountingMod N (36 * q ^ 2) (localResidueZ q (fourShift i))`
with the count of primes `8 < p ≤ N` satisfying `p ≡ 7 [MOD 36]` and
`q ^ 2 ∣ fourFormNat (xCoord p) i`. -/
theorem primeCountingMod_localResidueZ_eq_card (N : ℝ) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (i : Fin 4) :
    Nat.primeCountingMod N (36 * q ^ 2) (localResidueZ q (fourShift i)) =
      ((Finset.Icc 1 ⌊N⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ p ≡ 7 [MOD 36] ∧ 8 < p ∧ q ^ 2 ∣ fourFormNat (xCoord p) i).card := by
  rw [Nat.primeCountingMod_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun _ ↦ ?_
  by_cases hp8 : 8 < p
  · rw [← fourFormNat_sq_dvd_iff_modEq hp8 hq hq5 i]
    tauto
  · have hnot : ¬ (p.Prime ∧
        (p : ℤ) ≡ localResidueZ q (fourShift i) [ZMOD ((36 * q ^ 2 : ℕ) : ℤ)]) := by
      rintro ⟨_, hmod⟩
      obtain ⟨hp36Z, hq2⟩ := (modEq_localResidueZ_iff (p : ℤ) hq hq5 (fourShift i)).mpr hmod
      have hp36 : p ≡ 7 [MOD 36] := Int.natCast_modEq_iff.mp hp36Z
      obtain ⟨k, rfl⟩ := exists_eq_36_mul_add_7_of_modEq hp36
      have hk0 : k = 0 := by omega
      subst hk0
      have hq5Z : (5 : ℤ) ≤ q := by exact_mod_cast hq5
      have hq25 : (25 : ℤ) ≤ (q : ℤ) ^ 2 := by
        rw [sq]
        exact mul_self_le_mul_self (by decide) hq5Z
      have hnz : (7 : ℤ) - (fourShift i : ℤ) ≠ 0 := by
        fin_cases i <;> decide
      have hle : (q : ℤ) ^ 2 ≤ |(7 : ℤ) - (fourShift i : ℤ)| :=
        Int.le_of_dvd (abs_pos.mpr hnz) ((dvd_abs ((q : ℤ) ^ 2) _).mpr hq2)
      have habs : |(7 : ℤ) - (fourShift i : ℤ)| ≤ 7 := by
        fin_cases i <;> decide
      omega
    exact ⟨fun h ↦ False.elim (hnot h), fun h ↦ False.elim (hp8 h.2.2.1)⟩

/-- Admissibility: for any prime `q ≥ 5` and `a : ℕ`, `localResidueZ q (2 ^ a)` is coprime to
`36 * q ^ 2`. -/
theorem isCoprime_localResidueZ {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (a : ℕ) :
    IsCoprime (localResidueZ q (2 ^ a)) ((36 * q ^ 2 : ℕ) : ℤ) := by
  rw [localResidueZ_def, Nat.isCoprime_iff_coprime]
  have h36 : Nat.Coprime (localResidue q (2 ^ a)) 36 := by
    have hmod := localResidue_modEq_thirtysix hq hq5 (2 ^ a)
    have hgcd := hmod.gcd_eq
    have h7 : Nat.gcd 7 36 = 1 := by decide
    rw [Nat.coprime_iff_gcd_eq_one, hgcd, h7]
  have hq_cop : Nat.Coprime (localResidue q (2 ^ a)) q := by
    have hmod : localResidue q (2 ^ a) ≡ 2 ^ a [MOD q] :=
      (localResidue_modEq_sq hq hq5 (2 ^ a)).of_dvd (dvd_pow_self q (by decide : 2 ≠ 0))
    have hgcd := hmod.gcd_eq
    have h2 : Nat.Coprime (2 ^ a) q := by
      have hq2 : ¬ q ∣ 2 := fun h ↦ by
        have hle := Nat.le_of_dvd (by decide) h
        omega
      exact (hq.coprime_iff_not_dvd.mpr hq2).symm.pow_left a
    rw [Nat.coprime_iff_gcd_eq_one, hgcd, h2]
  exact h36.mul_right (hq_cop.pow_right 2)

private lemma totient_thirtysix_mul_sq {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    (((36 * q ^ 2 : ℕ) : ℕ).totient : ℝ) = 12 * ((q : ℝ) * ((q : ℝ) - 1)) := by
  have hcop := coprime_thirtysix_sq_of_prime_five_le hq hq5
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow hq (by decide : 0 < 2)]
  have h36 : (36 : ℕ).totient = 12 := by decide
  have hq1 : 1 ≤ q := hq.one_le
  rw [h36]
  push_cast
  rw [Nat.cast_sub hq1]
  push_cast
  ring

/-- Local prime density for `q ^ 2 ∣ p - 2 ^ a`: for any prime `q ≥ 5` and `a : ℕ`,
`π(N; 36 * q ^ 2, localResidueZ q (2 ^ a)) / π(N; 36, 7) → 1 / (q * (q - 1))` as `N → ∞`. -/
theorem tendsto_local_density_two_pow {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (a : ℕ) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (Nat.primeCountingMod N (36 * q ^ 2) (localResidueZ q (2 ^ a)) : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop
      (nhds (1 / ((q : ℝ) * ((q : ℝ) - 1)))) := by
  have hq_pos : 0 < 36 * q ^ 2 := Nat.mul_pos (by decide) (pow_pos hq.pos 2)
  have hnum := Nat.tendsto_primeCountingMod_div_primeCounting_floor
    (q := 36 * q ^ 2) hq_pos (isCoprime_localResidueZ hq hq5 a)
  have hcop36 : IsCoprime (7 : ℤ) ((36 : ℕ) : ℤ) := ⟨-5, 1, by norm_num⟩
  have hden := Nat.tendsto_primeCountingMod_div_primeCounting_floor
    (q := 36) (by decide) hcop36
  have h36N : (36 : ℕ).totient = 12 := by decide
  have h36 : (((36 : ℕ).totient : ℕ) : ℝ) = 12 := by rw [h36N]; norm_num
  have hden_ne : (1 / (((36 : ℕ).totient : ℕ) : ℝ)) ≠ 0 := by
    rw [h36]
    norm_num
  have hdiv := hnum.div hden hden_ne
  have hlim : (1 / (((36 * q ^ 2 : ℕ).totient : ℕ) : ℝ)) /
      (1 / (((36 : ℕ).totient : ℕ) : ℝ)) = 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
    rw [totient_thirtysix_mul_sq hq hq5, h36]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hqm1_ne : (q : ℝ) - 1 ≠ 0 := by
      have hq5R : (5 : ℝ) ≤ q := by exact_mod_cast hq5
      linarith
    field_simp
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with N hN
  have hpi_pos : 0 < Nat.primeCounting ⌊N⌋₊ := by
    have h2 : 2 ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hN)
    exact lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 2)
      (Nat.monotone_primeCounting h2)
  have hpi_ne : (Nat.primeCounting ⌊N⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hpi_pos.ne'
  exact div_div_div_cancel_right₀ hpi_ne _ _

/-- Local prime density for each of the four linear forms `i : Fin 4`: for any prime `q ≥ 5`,
`π(N; 36 * q ^ 2, localResidueZ q (fourShift i)) / π(N; 36, 7) → 1 / (q * (q - 1))`
as `N → ∞`. -/
theorem tendsto_local_density_fourForm {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (i : Fin 4) :
    Filter.Tendsto
      (fun N : ℝ ↦
        (Nat.primeCountingMod N (36 * q ^ 2) (localResidueZ q (fourShift i)) : ℝ) /
          (Nat.primeCountingMod N 36 7 : ℝ))
      Filter.atTop
      (nhds (1 / ((q : ℝ) * ((q : ℝ) - 1)))) := by
  rw [fourShift_eq_two_pow i]
  exact tendsto_local_density_two_pow hq hq5 i

private lemma localResidueZ_two_pow_not_modEq_of_lt {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {a b : ℕ} (ha : IsAdmissibleExponent a) (hb : IsAdmissibleExponent b)
    (hab : a < b) (hba : b - a ≤ 19) :
    ¬ (localResidueZ q (2 ^ a) ≡ localResidueZ q (2 ^ b)
      [ZMOD ((36 * q ^ 2 : ℕ) : ℤ)]) := by
  intro hmod
  set p : ℤ := localResidueZ q (2 ^ a)
  have hrfl : p ≡ localResidueZ q (2 ^ a) [ZMOD ((36 * q ^ 2 : ℕ) : ℤ)] := Int.ModEq.rfl
  obtain ⟨hp36, hqa⟩ := (modEq_localResidueZ_iff p hq hq5 (2 ^ a)).mpr hrfl
  obtain ⟨_, hqb⟩ := (modEq_localResidueZ_iff p hq hq5 (2 ^ b)).mpr hmod
  push_cast at hqa hqb
  exact windowed_separation_int_pairwise hp36 ha hb hab hba hq hq5 ⟨hqa, hqb⟩

/-- Mutual distinctness of residue classes for admissible exponents `a ≠ b` with `|a - b| < 20`:
for any prime `q ≥ 5`, `localResidueZ q (2 ^ a) ≢ localResidueZ q (2 ^ b) [ZMOD 36 * q ^ 2]`. -/
theorem localResidueZ_two_pow_not_modEq {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {a b : ℕ} (ha : IsAdmissibleExponent a) (hb : IsAdmissibleExponent b)
    (hab : a ≠ b) (hba : a - b ≤ 19) (hab' : b - a ≤ 19) :
    ¬ (localResidueZ q (2 ^ a) ≡ localResidueZ q (2 ^ b)
      [ZMOD ((36 * q ^ 2 : ℕ) : ℤ)]) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact localResidueZ_two_pow_not_modEq_of_lt hq hq5 ha hb hlt hab'
  · intro hmod
    exact localResidueZ_two_pow_not_modEq_of_lt hq hq5 hb ha hgt hba hmod.symm

/-- Mutual distinctness of residue classes for the four forms: for any prime `q ≥ 5` and
`i ≠ j` in `Fin 4`,
`localResidueZ q (fourShift i) ≢ localResidueZ q (fourShift j) [ZMOD 36 * q ^ 2]`. -/
theorem localResidueZ_not_modEq_of_ne {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {i j : Fin 4} (hij : i ≠ j) :
    ¬ (localResidueZ q (fourShift i) ≡ localResidueZ q (fourShift j)
      [ZMOD ((36 * q ^ 2 : ℕ) : ℤ)]) := by
  have hi : IsAdmissibleExponent (i : ℕ) := by rw [isAdmissibleExponent_iff]; omega
  have hj : IsAdmissibleExponent (j : ℕ) := by rw [isAdmissibleExponent_iff]; omega
  rw [fourShift_eq_two_pow i, fourShift_eq_two_pow j]
  exact localResidueZ_two_pow_not_modEq hq hq5 hi hj (Fin.val_ne_of_ne hij) (by omega) (by omega)

/-! ### 2. Lattice Sums Over Squarefree Tuple Least Common Multiples -/

/-- The finite set of `t`-tuples `d : Fin t → ℕ` of divisors of `L` with
`Finset.univ.lcm d = L`. -/
def tupleLcmFinset (t L : ℕ) : Finset (Fin t → ℕ) :=
  (Fintype.piFinset fun _ : Fin t ↦ L.divisors).filter (fun d ↦ Finset.univ.lcm d = L)

/-- Definitional equality for `tupleLcmFinset`. -/
theorem tupleLcmFinset_def (t L : ℕ) :
    tupleLcmFinset t L =
      (Fintype.piFinset fun _ : Fin t ↦ L.divisors).filter (fun d ↦ Finset.univ.lcm d = L) :=
  rfl

/-- Membership characterization for `tupleLcmFinset`. -/
@[simp, grind =]
theorem mem_tupleLcmFinset {t L : ℕ} {d : Fin t → ℕ} :
    d ∈ tupleLcmFinset t L ↔ (∀ i : Fin t, d i ∈ L.divisors) ∧ Finset.univ.lcm d = L := by
  rw [tupleLcmFinset_def, Finset.mem_filter, Fintype.mem_piFinset]

/-- For squarefree `L > 0`, `(tupleLcmFinset t L).card = (2 ^ t - 1) ^ L.primeFactors.card`. -/
theorem card_tupleLcmFinset_eq_of_squarefree (t : ℕ) {L : ℕ} (hL_pos : 0 < L)
    (hL_sq : Squarefree L) :
    (tupleLcmFinset t L).card = (2 ^ t - 1) ^ L.primeFactors.card :=
  Nat.card_tuple_lcm_eq_of_squarefree t hL_pos hL_sq

/-- Quadruple specialization (`t = 4`): for squarefree `L > 0`,
`(tupleLcmFinset 4 L).card = 15 ^ L.primeFactors.card`. -/
theorem card_quadLcmFinset_eq_of_squarefree {L : ℕ} (hL_pos : 0 < L) (hL_sq : Squarefree L) :
    (tupleLcmFinset 4 L).card = 15 ^ L.primeFactors.card := by
  simpa using card_tupleLcmFinset_eq_of_squarefree 4 hL_pos hL_sq

/-- Sixteen-tuple specialization (`t = 16`): for squarefree `L > 0`,
`(tupleLcmFinset 16 L).card = 65535 ^ L.primeFactors.card`. -/
theorem card_sixteenLcmFinset_eq_of_squarefree {L : ℕ} (hL_pos : 0 < L) (hL_sq : Squarefree L) :
    (tupleLcmFinset 16 L).card = 65535 ^ L.primeFactors.card := by
  simpa using card_tupleLcmFinset_eq_of_squarefree 16 hL_pos hL_sq

/-- The convergent lattice sum `\sum_{L \ge 1,\, \mu^2(L) = 1} C^{\omega(L)} / L^{3/2}` for
`0 ≤ C`. -/
noncomputable def latticeSum (C : ℝ) : ℝ :=
  ∑' L : ℕ, if Squarefree L ∧ 0 < L then C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ) else 0

/-- Definitional equality for `latticeSum`. -/
theorem latticeSum_def (C : ℝ) :
    latticeSum C =
      ∑' L : ℕ,
        if Squarefree L ∧ 0 < L then C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ) else 0 :=
  rfl

private lemma real_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma real_finset_prod_le_pow_card {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfM : ∀ i ∈ s, f i ≤ M) :
    ∏ i ∈ s, f i ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hfM a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfM i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)) hM

private lemma pow_omega_div_quarter_le {C : ℝ} (hC : 0 ≤ C) {L : ℕ} (hL_sq : Squarefree L) :
    C ^ L.primeFactors.card / (L : ℝ) ^ (1 / 4 : ℝ) ≤
      (max C 1) ^ (⌊C ^ 4⌋₊ + 1) := by
  have hL_prod : (L : ℝ) = ∏ q ∈ L.primeFactors, (q : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hL_sq]
    push_cast
    rfl
  have hL_rpow : (L : ℝ) ^ (1 / 4 : ℝ) = ∏ q ∈ L.primeFactors, (q : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hL_prod]
    exact real_finset_prod_rpow L.primeFactors (fun q ↦ (q : ℝ))
      (fun q _ ↦ Nat.cast_nonneg q) (1 / 4)
  have hC_prod : C ^ L.primeFactors.card = ∏ _q ∈ L.primeFactors, C :=
    (Finset.prod_const C).symm
  rw [hL_rpow, hC_prod, ← Finset.prod_div_distrib,
    ← Finset.prod_filter_mul_prod_filter_not L.primeFactors (fun q : ℕ ↦ (q : ℝ) ≤ C ^ 4)]
  set sLe := L.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ C ^ 4)
  set sGt := L.primeFactors.filter (fun q : ℕ ↦ ¬ (q : ℝ) ≤ C ^ 4)
  have hsLe_le : ∏ q ∈ sLe, C / (q : ℝ) ^ (1 / 4 : ℝ) ≤ (max C 1) ^ (⌊C ^ 4⌋₊ + 1) := by
    have hterm : ∀ q ∈ sLe, C / (q : ℝ) ^ (1 / 4 : ℝ) ≤ max C 1 := by
      intro q hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq_pr.one_le
      have hrpow1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hq1 (by norm_num)
      have hCb : C ≤ C * (q : ℝ) ^ (1 / 4 : ℝ) := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hrpow1 hC
      have hdiv_le : C / (q : ℝ) ^ (1 / 4 : ℝ) ≤ C :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ (1 / 4 : ℝ))).mpr hCb
      exact hdiv_le.trans (le_max_left C 1)
    have hprod_le : ∏ q ∈ sLe, C / (q : ℝ) ^ (1 / 4 : ℝ) ≤ (max C 1) ^ sLe.card :=
      real_finset_prod_le_pow_card sLe _ (zero_le_one.trans (le_max_right C 1))
        (fun q _ ↦ div_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg q) _)) hterm
    have hsub : sLe ⊆ Finset.Icc 0 ⌊C ^ 4⌋₊ := by
      intro q hq
      have hq_le : (q : ℝ) ≤ C ^ 4 := (Finset.mem_filter.mp hq).2
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le q, Nat.le_floor hq_le⟩
    have hcard : sLe.card ≤ ⌊C ^ 4⌋₊ + 1 := by
      simpa using Finset.card_le_card hsub
    exact hprod_le.trans (pow_le_pow_right₀ (le_max_right C 1) hcard)
  have hsGt_le : ∏ q ∈ sGt, C / (q : ℝ) ^ (1 / 4 : ℝ) ≤ 1 := by
    have hterm : ∀ q ∈ sGt, C / (q : ℝ) ^ (1 / 4 : ℝ) ≤ 1 := by
      intro q hq
      have hq_mem := Finset.mem_filter.mp hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq_pr.pos
      have hq_gt : C ^ 4 < (q : ℝ) := lt_of_not_ge hq_mem.2
      have hC_eq : C = (C ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast C 4, ← Real.rpow_mul hC]
        norm_num
      have hC_le : C ≤ (q : ℝ) ^ (1 / 4 : ℝ) := by
        rw [hC_eq]
        exact Real.rpow_le_rpow (by positivity) hq_gt.le (by norm_num)
      exact (div_le_one (Real.rpow_pos_of_pos hq_pos _)).mpr hC_le
    simpa using real_finset_prod_le_pow_card sGt _ zero_le_one
      (fun q _ ↦ div_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg q) _)) hterm
  have hsGt_nn : 0 ≤ ∏ q ∈ sGt, C / (q : ℝ) ^ (1 / 4 : ℝ) :=
    Finset.prod_nonneg fun q _ ↦ by positivity
  exact (mul_le_mul hsLe_le hsGt_le hsGt_nn (by positivity)).trans_eq (mul_one _)

/-- Convergence of the squarefree lattice sum
`\sum_{L \ge 1,\, \mu^2(L) = 1} C^{\omega(L)} / L^{3/2}` for any `C ≥ 0`. -/
theorem summable_pow_omega_div_rpow (C : ℝ) (hC : 0 ≤ C) :
    Summable (fun L : ℕ ↦
      if Squarefree L ∧ 0 < L then C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ) else 0) := by
  set M : ℝ := (max C 1) ^ (⌊C ^ 4⌋₊ + 1)
  have hg : Summable (fun L : ℕ ↦ M * ((L : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).mul_left M
  refine Summable.of_nonneg_of_le (fun L ↦ by split_ifs <;> positivity) (fun L ↦ ?_) hg
  split_ifs with hL
  · rcases hL with ⟨hL_sq, hL_pos⟩
    have hL_posR : (0 : ℝ) < L := by exact_mod_cast hL_pos
    have hrpow : (L : ℝ) ^ (3 / 2 : ℝ) = (L : ℝ) ^ (1 / 4 : ℝ) * (L : ℝ) ^ (5 / 4 : ℝ) := by
      rw [← Real.rpow_add hL_posR]
      norm_num
    rw [hrpow, div_mul_eq_div_mul_one_div]
    have h54 : 0 ≤ 1 / (L : ℝ) ^ (5 / 4 : ℝ) := by positivity
    simpa [one_div] using mul_le_mul_of_nonneg_right (pow_omega_div_quarter_le hC hL_sq) h54
  · positivity

/-- Convergence of the quadruple lattice sum
`\sum_{L \ge 1,\, \mu^2(L) = 1} 15^{\omega(L)} / L^{3/2}`. -/
theorem summable_fifteen_omega_div_rpow :
    Summable (fun L : ℕ ↦
      if Squarefree L ∧ 0 < L then
        (15 : ℝ) ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ)
      else 0) :=
  summable_pow_omega_div_rpow 15 (by norm_num)

/-- Nonnegativity of `latticeSum C` for `0 ≤ C`. -/
theorem latticeSum_nonneg (C : ℝ) (hC : 0 ≤ C) : 0 ≤ latticeSum C := by
  rw [latticeSum_def]
  exact tsum_nonneg fun L ↦ by split_ifs <;> positivity

/-- Lower bound `1 ≤ latticeSum C` for `0 ≤ C`. -/
theorem one_le_latticeSum (C : ℝ) (hC : 0 ≤ C) : 1 ≤ latticeSum C := by
  rw [latticeSum_def]
  have h1 := (summable_pow_omega_div_rpow C hC).le_tsum 1 (fun L _ ↦ by split_ifs <;> positivity)
  simpa using h1

/-- Strict positivity `0 < latticeSum C` for `0 ≤ C`. -/
theorem latticeSum_pos (C : ℝ) (hC : 0 ≤ C) : 0 < latticeSum C :=
  lt_of_lt_of_le zero_lt_one (one_le_latticeSum C hC)

/-- Finite prefix bound `\sum_{1 \le L \le M,\, \mu^2(L) = 1} C^{\omega(L)} / L^2 \le S`. -/
theorem sum_pow_omega_div_sq_le (C : ℝ) (hC : 0 ≤ C) (M : ℕ) :
    ∑ L ∈ (Finset.Icc 1 M).filter Squarefree, C ^ L.primeFactors.card / (L : ℝ) ^ 2 ≤
      latticeSum C := by
  set s := (Finset.Icc 1 M).filter Squarefree
  have hterm : ∀ L ∈ s, C ^ L.primeFactors.card / (L : ℝ) ^ 2 ≤
      if Squarefree L ∧ 0 < L then C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ) else 0 := by
    intro L hL
    obtain ⟨hIcc, hL_sq⟩ := Finset.mem_filter.mp hL
    have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hIcc).1
    split_ifs with hcond
    · have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      have hrpow_le : (L : ℝ) ^ (3 / 2 : ℝ) ≤ (L : ℝ) ^ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le hL1R (by norm_num : (3 / 2 : ℝ) ≤ 2)
        simpa using h
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hrpow_le
    · exact False.elim (hcond ⟨hL_sq, hL1⟩)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [latticeSum_def]
  exact (summable_pow_omega_div_rpow C hC).sum_le_tsum s (fun L _ ↦ by split_ifs <;> positivity)

private lemma pow_omega_div_sq_le_div_sqrt {C y : ℝ} (hC : 0 ≤ C) (hy : 0 < y)
    {L : ℕ} (hL_pos : 0 < L) (hLy : y < (L : ℝ)) :
    C ^ L.primeFactors.card / (L : ℝ) ^ 2 ≤
      (C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ)) / Real.sqrt y := by
  have hL_posR : (0 : ℝ) < L := by exact_mod_cast hL_pos
  rw [div_div]
  have hsqrt_le : Real.sqrt y ≤ Real.sqrt (L : ℝ) := Real.sqrt_le_sqrt hLy.le
  have hpow2 : (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_posR]
    norm_num
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  calc (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt y
      ≤ (L : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (L : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = (L : ℝ) ^ 2 := hpow2

/-- Rankin-trick finite tail bound: for `0 ≤ C` and `0 < y`,
`\sum_{y < L \le M,\, \mu^2(L) = 1} C^{\omega(L)} / L^2 \le \mathrm{latticeSum}(C) / \sqrt{y}`. -/
theorem sum_pow_omega_div_sq_gt_le (C : ℝ) (hC : 0 ≤ C) {y : ℝ} (hy : 0 < y) (M : ℕ) :
    ∑ L ∈ (Finset.Icc 1 M).filter (fun L : ℕ ↦ Squarefree L ∧ y < (L : ℝ)),
      C ^ L.primeFactors.card / (L : ℝ) ^ 2 ≤
        latticeSum C / Real.sqrt y := by
  set s := (Finset.Icc 1 M).filter (fun L : ℕ ↦ Squarefree L ∧ y < (L : ℝ))
  have hy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hterm : ∀ L ∈ s, C ^ L.primeFactors.card / (L : ℝ) ^ 2 ≤
      (if Squarefree L ∧ 0 < L then
        C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ) else 0) / Real.sqrt y := by
    intro L hL
    obtain ⟨hIcc, hL_sq, hLy⟩ := Finset.mem_filter.mp hL
    have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hIcc).1
    split_ifs with hcond
    · exact pow_omega_div_sq_le_div_sqrt hC hy hL1 hLy
    · exact False.elim (hcond ⟨hL_sq, hL1⟩)
  calc ∑ L ∈ s, C ^ L.primeFactors.card / (L : ℝ) ^ 2
      ≤ ∑ L ∈ s, (if Squarefree L ∧ 0 < L then
          C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ) else 0) / Real.sqrt y :=
        Finset.sum_le_sum hterm
    _ = (∑ L ∈ s, if Squarefree L ∧ 0 < L then
          C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ) else 0) / Real.sqrt y :=
        (Finset.sum_div s _ (Real.sqrt y)).symm
    _ ≤ latticeSum C / Real.sqrt y := by
        rw [latticeSum_def]
        exact div_le_div_of_nonneg_right
          ((summable_pow_omega_div_rpow C hC).sum_le_tsum s
            (fun L _ ↦ by split_ifs <;> positivity))
          hy_pos.le

/-- Summability of `\sum_{L > y,\, \mu^2(L) = 1} C^{\omega(L)} / L^2` for `0 ≤ C` and `0 < y`. -/
theorem summable_pow_omega_div_sq_gt (C : ℝ) (hC : 0 ≤ C) {y : ℝ} (hy : 0 < y) :
    Summable (fun L : ℕ ↦
      if Squarefree L ∧ 0 < L ∧ y < (L : ℝ) then
        C ^ L.primeFactors.card / (L : ℝ) ^ 2
      else 0) := by
  have hy_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hmaj : Summable (fun L : ℕ ↦
      (if Squarefree L ∧ 0 < L then
        C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ) else 0) / Real.sqrt y) :=
    (summable_pow_omega_div_rpow C hC).div_const (Real.sqrt y)
  refine Summable.of_nonneg_of_le (fun L ↦ by split_ifs <;> positivity) (fun L ↦ ?_) hmaj
  split_ifs with h1 h2 h2
  · exact pow_omega_div_sq_le_div_sqrt hC hy h1.2.1 h1.2.2
  · exfalso; exact h2 ⟨h1.1, h1.2.1⟩
  · positivity
  · positivity

/-- Infinite-series Rankin-trick tail bound: for `0 ≤ C` and `0 < y`,
`\sum_{L > y,\, \mu^2(L) = 1} C^{\omega(L)} / L^2 \le \mathrm{latticeSum}(C) / \sqrt{y}`. -/
theorem tsum_pow_omega_div_sq_gt_le (C : ℝ) (hC : 0 ≤ C) {y : ℝ} (hy : 0 < y) :
    (∑' L : ℕ, if Squarefree L ∧ 0 < L ∧ y < (L : ℝ) then
      C ^ L.primeFactors.card / (L : ℝ) ^ 2 else 0) ≤
        latticeSum C / Real.sqrt y := by
  have hs1 := summable_pow_omega_div_sq_gt C hC hy
  have hs2 := (summable_pow_omega_div_rpow C hC).div_const (Real.sqrt y)
  have hle : (∑' L : ℕ, if Squarefree L ∧ 0 < L ∧ y < (L : ℝ) then
      C ^ L.primeFactors.card / (L : ℝ) ^ 2 else 0) ≤
      ∑' L : ℕ, (if Squarefree L ∧ 0 < L then
        C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ) else 0) / Real.sqrt y := by
    refine hs1.tsum_le_tsum (fun L ↦ ?_) hs2
    split_ifs with h1 h2 h2
    · exact pow_omega_div_sq_le_div_sqrt hC hy h1.2.1 h1.2.2
    · exfalso; exact h2 ⟨h1.1, h1.2.1⟩
    · positivity
    · positivity
  simpa [latticeSum_def, tsum_div_const] using hle

/-- Quadruple specialization (`C = 15`) of `sum_pow_omega_div_sq_gt_le`. -/
theorem sum_fifteen_omega_div_sq_gt_le {y : ℝ} (hy : 0 < y) (M : ℕ) :
    ∑ L ∈ (Finset.Icc 1 M).filter (fun L : ℕ ↦ Squarefree L ∧ y < (L : ℝ)),
      (15 : ℝ) ^ L.primeFactors.card / (L : ℝ) ^ 2 ≤
        latticeSum 15 / Real.sqrt y :=
  sum_pow_omega_div_sq_gt_le 15 (by norm_num) hy M

/-- Quadruple specialization (`C = 15`) of `tsum_pow_omega_div_sq_gt_le`. -/
theorem tsum_fifteen_omega_div_sq_gt_le {y : ℝ} (hy : 0 < y) :
    (∑' L : ℕ, if Squarefree L ∧ 0 < L ∧ y < (L : ℝ) then
      (15 : ℝ) ^ L.primeFactors.card / (L : ℝ) ^ 2 else 0) ≤
        latticeSum 15 / Real.sqrt y :=
  tsum_pow_omega_div_sq_gt_le 15 (by norm_num) hy

/-- Prefix sum bound: for `0 ≤ C` and `0 ≤ Z`,
`\sum_{1 \le L \le \lfloor Z \rfloor_+,\, \mu^2(L) = 1} C^{\omega(L)} \le
\mathrm{latticeSum}(C) \cdot Z \sqrt{Z}`. -/
theorem sum_pow_omega_le_le (C : ℝ) (hC : 0 ≤ C) {Z : ℝ} (hZ : 0 ≤ Z) :
    ∑ L ∈ (Finset.Icc 1 ⌊Z⌋₊).filter Squarefree, C ^ L.primeFactors.card ≤
      latticeSum C * Z * Real.sqrt Z := by
  set s := (Finset.Icc 1 ⌊Z⌋₊).filter Squarefree
  have hterm : ∀ L ∈ s, C ^ L.primeFactors.card ≤
      (if Squarefree L ∧ 0 < L then
        C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ) else 0) * (Z * Real.sqrt Z) := by
    intro L hL
    obtain ⟨hIcc, hL_sq⟩ := Finset.mem_filter.mp hL
    obtain ⟨hL1, hLZ_nat⟩ := Finset.mem_Icc.mp hIcc
    have hL_posR : (0 : ℝ) < L := by exact_mod_cast hL1
    have hLZ : (L : ℝ) ≤ Z := (Nat.cast_le.mpr hLZ_nat).trans (Nat.floor_le hZ)
    split_ifs with hcond
    · have hpowL : (L : ℝ) ^ (3 / 2 : ℝ) = (L : ℝ) * Real.sqrt (L : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        nth_rw 2 [← Real.rpow_one (L : ℝ)]
        rw [← Real.rpow_add hL_posR]
        norm_num
      have hpow_le : (L : ℝ) ^ (3 / 2 : ℝ) ≤ Z * Real.sqrt Z := by
        rw [hpowL]
        exact mul_le_mul hLZ (Real.sqrt_le_sqrt hLZ) (Real.sqrt_nonneg _) hZ
      have hdiv_mul : C ^ L.primeFactors.card =
          (C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ)) * (L : ℝ) ^ (3 / 2 : ℝ) :=
        (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL_posR _).ne').symm
      conv_lhs => rw [hdiv_mul]
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    · exact False.elim (hcond ⟨hL_sq, hL1⟩)
  calc ∑ L ∈ s, C ^ L.primeFactors.card
      ≤ ∑ L ∈ s, (if Squarefree L ∧ 0 < L then
          C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ) else 0) * (Z * Real.sqrt Z) :=
        Finset.sum_le_sum hterm
    _ = (∑ L ∈ s, if Squarefree L ∧ 0 < L then
          C ^ L.primeFactors.card / (L : ℝ) ^ (3 / 2 : ℝ) else 0) * (Z * Real.sqrt Z) :=
        (Finset.sum_mul s _ (Z * Real.sqrt Z)).symm
    _ ≤ latticeSum C * (Z * Real.sqrt Z) := by
        rw [latticeSum_def]
        exact mul_le_mul_of_nonneg_right
          ((summable_pow_omega_div_rpow C hC).sum_le_tsum s
            (fun L _ ↦ by split_ifs <;> positivity))
          (by positivity)
    _ = latticeSum C * Z * Real.sqrt Z := (mul_assoc _ _ _).symm

/-- Quadruple specialization (`C = 15`) of `sum_pow_omega_le_le`. -/
theorem sum_fifteen_omega_le_le {Z : ℝ} (hZ : 0 ≤ Z) :
    ∑ L ∈ (Finset.Icc 1 ⌊Z⌋₊).filter Squarefree, (15 : ℝ) ^ L.primeFactors.card ≤
      latticeSum 15 * Z * Real.sqrt Z :=
  sum_pow_omega_le_le 15 (by norm_num) hZ

/-! ### 3. Moments of Squarefree Square Divisors and Dyadic Cauchy–Schwarz -/

/-- Number of squarefree positive divisors `d` of `n - c` with `d ^ 2 ∣ n - c` (with `d ≤ n`). -/
def sqfreeDivCount (c n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun d : ℕ ↦ Squarefree d ∧ d ^ 2 ∣ n - c).card

/-- Definitional equality for `sqfreeDivCount`. -/
theorem sqfreeDivCount_def (c n : ℕ) :
    sqfreeDivCount c n =
      ((Finset.Icc 1 n).filter fun d : ℕ ↦ Squarefree d ∧ d ^ 2 ∣ n - c).card :=
  rfl

/-- Number of squarefree divisors `d > y` with `d ^ 2 ∣ n - c` (with `d ≤ n`). -/
noncomputable def sqfreeDivTailCount (c : ℕ) (y : ℝ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun d : ℕ ↦ y < (d : ℝ) ∧ Squarefree d ∧ d ^ 2 ∣ n - c).card

/-- Definitional equality for `sqfreeDivTailCount`. -/
theorem sqfreeDivTailCount_def (c : ℕ) (y : ℝ) (n : ℕ) :
    sqfreeDivTailCount c y n =
      ((Finset.Icc 1 n).filter fun d : ℕ ↦
        y < (d : ℝ) ∧ Squarefree d ∧ d ^ 2 ∣ n - c).card :=
  rfl

/-- Pointwise domination `sqfreeDivTailCount c y n ≤ sqfreeDivCount c n`. -/
theorem sqfreeDivTailCount_le_sqfreeDivCount (c : ℕ) (y : ℝ) (n : ℕ) :
    sqfreeDivTailCount c y n ≤ sqfreeDivCount c n := by
  rw [sqfreeDivTailCount_def, sqfreeDivCount_def]
  refine Finset.card_le_card fun d hd ↦ ?_
  obtain ⟨hIcc, _, hsq, hdvd⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hIcc, hsq, hdvd⟩

private lemma card_Ioc_filter_sq_dvd_sub_le (c N L : ℕ) (hL : 1 ≤ L) :
    ((Finset.Ioc c N).filter fun n ↦ L ^ 2 ∣ n - c).card ≤ N / L ^ 2 := by
  have hL2_pos : 0 < L ^ 2 := by positivity
  let S := (Finset.Ioc c N).filter fun n ↦ L ^ 2 ∣ n - c
  change S.card ≤ N / L ^ 2
  have hcard : (Finset.Icc 1 (N / L ^ 2)).card = N / L ^ 2 := by
    rw [Nat.card_Icc]
    exact Nat.add_sub_cancel (N / L ^ 2) 1
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun n ↦ (n - c) / L ^ 2) ?_ ?_
  · intro n hn
    obtain ⟨hIoc, hdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hcn, hnN⟩ := Finset.mem_Ioc.mp hIoc
    have hpos : 0 < (n - c) / L ^ 2 := by
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, Nat.mul_div_cancel_left k hL2_pos]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp at hk
        omega
      · exact Nat.pos_of_ne_zero hk0
    exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right (Nat.sub_le n c |>.trans hnN)⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    dsimp only at heq
    obtain ⟨hIoc₁, hdvd₁⟩ := Finset.mem_filter.mp hn₁
    obtain ⟨hIoc₂, hdvd₂⟩ := Finset.mem_filter.mp hn₂
    have hcn₁ : c < n₁ := (Finset.mem_Ioc.mp hIoc₁).1
    have hcn₂ : c < n₂ := (Finset.mem_Ioc.mp hIoc₂).1
    have hsub₁ : L ^ 2 * ((n₁ - c) / L ^ 2) = n₁ - c := Nat.mul_div_cancel' hdvd₁
    have hsub₂ : L ^ 2 * ((n₂ - c) / L ^ 2) = n₂ - c := Nat.mul_div_cancel' hdvd₂
    have hsub_eq : n₁ - c = n₂ - c := by
      rw [← hsub₁, ← hsub₂, heq]
    omega

private lemma sum_Ioc_filter_count_pow_le {t : ℕ} (_ : 1 ≤ t) (c N : ℕ)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ d : Fin t → ℕ, (∀ i, Squarefree (d i)) → (∀ i, P (d i)) → Q (Finset.univ.lcm d)) :
    ∑ n ∈ Finset.Ioc c N,
      ((((Finset.Icc 1 n).filter fun d : ℕ ↦
        P d ∧ Squarefree d ∧ d ^ 2 ∣ n - c).card : ℕ) : ℝ) ^ t ≤
        (N : ℝ) * ∑ L ∈ (Finset.Icc 1 (Nat.sqrt N)).filter (fun L ↦ Squarefree L ∧ Q L),
          ((2 ^ t - 1 : ℕ) : ℝ) ^ L.primeFactors.card / (L : ℝ) ^ 2 := by
  let S : ℕ → Finset ℕ := fun n ↦
    (Finset.Icc 1 n).filter fun d : ℕ ↦ P d ∧ Squarefree d ∧ d ^ 2 ∣ n - c
  let allTuples : Finset (Fin t → ℕ) := Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 N
  have hpow_eq : ∀ n ∈ Finset.Ioc c N,
      ((S n).card : ℝ) ^ t =
        ∑ d ∈ allTuples, if (∀ i : Fin t, d i ∈ S n) then (1 : ℝ) else 0 := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Ioc.mp hn).2
    have hsub : (Fintype.piFinset fun _ : Fin t ↦ S n) ⊆ allTuples := by
      intro d hd
      rw [Fintype.mem_piFinset] at hd ⊢
      intro i
      exact Finset.Icc_subset_Icc_right hnN (Finset.mem_filter.mp (hd i)).1
    have hcard : ((S n).card : ℝ) ^ t =
        ((Fintype.piFinset fun _ : Fin t ↦ S n).card : ℝ) := by
      rw [Fintype.card_piFinset_const]
      push_cast
      rfl
    have hrhs_filter :
        (∑ d ∈ allTuples, if (∀ i : Fin t, d i ∈ S n) then (1 : ℝ) else 0) =
          ∑ _d ∈ allTuples.filter (fun d : Fin t → ℕ ↦ ∀ i : Fin t, d i ∈ S n), (1 : ℝ) :=
      (Finset.sum_filter (fun d : Fin t → ℕ ↦ ∀ i : Fin t, d i ∈ S n) (fun _ ↦ (1 : ℝ))).symm
    rw [hcard, Finset.card_eq_sum_ones, Nat.cast_sum, hrhs_filter]
    simp only [Nat.cast_one]
    congr 1
    ext d
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun h ↦ ⟨hsub (Fintype.mem_piFinset.mpr h), h⟩, fun h ↦ h.2⟩
  rw [Finset.sum_congr rfl hpow_eq, Finset.sum_comm]
  let goodTuples := allTuples.filter fun d ↦
    (∀ i, Squarefree (d i)) ∧ (∀ i, P (d i)) ∧ Finset.univ.lcm d ≤ Nat.sqrt N
  have hgood_eq :
      (∑ d ∈ allTuples, ∑ n ∈ Finset.Ioc c N,
        if (∀ i : Fin t, d i ∈ S n) then (1 : ℝ) else 0) =
      ∑ d ∈ goodTuples, ∑ n ∈ Finset.Ioc c N,
        if (∀ i : Fin t, d i ∈ S n) then (1 : ℝ) else 0 := by
    symm
    refine Finset.sum_filter_of_ne fun d _ hne ↦ ?_
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · by_contra hnsq
      apply hne
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      split_ifs with hall
      · exact False.elim (hnsq (Finset.mem_filter.mp (hall i)).2.2.1)
      · rfl
    · by_contra hnP
      apply hne
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      split_ifs with hall
      · exact False.elim (hnP (Finset.mem_filter.mp (hall i)).2.1)
      · rfl
    · by_contra hgt
      have hd_sq : ∀ i, Squarefree (d i) := by
        intro i
        by_contra hnsq
        apply hne
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        split_ifs with hall
        · exact False.elim (hnsq (Finset.mem_filter.mp (hall i)).2.2.1)
        · rfl
      set L := Finset.univ.lcm d
      have hNL2 : N < L ^ 2 := by
        have hlt : Nat.sqrt N < L := lt_of_not_ge hgt
        have hle : Nat.sqrt N + 1 ≤ L := hlt
        calc N < (Nat.sqrt N + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
          _ ≤ L ^ 2 := Nat.pow_le_pow_left hle 2
      apply hne
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      split_ifs with hall
      · obtain ⟨hcn, hnN⟩ := Finset.mem_Ioc.mp hn
        have hdvd_all : ∀ i, d i ^ 2 ∣ n - c := fun i ↦ (Finset.mem_filter.mp (hall i)).2.2.2
        have hL2_dvd : L ^ 2 ∣ n - c :=
          (Nat.dvd_sq_iff_lcm_sq_dvd_of_squarefree hd_sq).mp hdvd_all
        have hL2_le : L ^ 2 ≤ n - c := Nat.le_of_dvd (by omega) hL2_dvd
        omega
      · rfl
  rw [hgood_eq]
  have hinner : ∀ d ∈ goodTuples,
      (∑ n ∈ Finset.Ioc c N, if (∀ i : Fin t, d i ∈ S n) then (1 : ℝ) else 0) ≤
        (N : ℝ) / ((Finset.univ.lcm d : ℕ) : ℝ) ^ 2 := by
    intro d hd
    obtain ⟨_, hd_sq, hd_P, _⟩ := Finset.mem_filter.mp hd
    set L := Finset.univ.lcm d
    have hL_sq : Squarefree L := Nat.squarefree_lcm_univ_of_squarefree hd_sq
    have hL_pos : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL_sq.ne_zero
    have hiff : ∀ n ∈ Finset.Ioc c N,
        (∀ i : Fin t, d i ∈ S n) ↔ L ^ 2 ∣ n - c := by
      intro n hn
      obtain ⟨hcn, _⟩ := Finset.mem_Ioc.mp hn
      constructor
      · intro hall
        exact (Nat.dvd_sq_iff_lcm_sq_dvd_of_squarefree hd_sq).mp
          fun i ↦ (Finset.mem_filter.mp (hall i)).2.2.2
      · intro hL2
        have hdvd_all := (Nat.dvd_sq_iff_lcm_sq_dvd_of_squarefree hd_sq).mpr hL2
        intro i
        have hi_sq := hd_sq i
        have hi_dvd := hdvd_all i
        have hi_pos : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr hi_sq.ne_zero
        have hi_le : d i ≤ n := by
          calc d i ≤ d i ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) (d i)
            _ ≤ n - c := Nat.le_of_dvd (by omega) hi_dvd
            _ ≤ n := Nat.sub_le n c
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hi_pos, hi_le⟩, hd_P i, hi_sq, hi_dvd⟩
    have hsum_card :
        (∑ n ∈ Finset.Ioc c N, if (∀ i : Fin t, d i ∈ S n) then (1 : ℝ) else 0) =
          (((Finset.Ioc c N).filter fun n ↦ L ^ 2 ∣ n - c).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      simp only [Nat.cast_one]
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun n hn ↦ by
        split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 ((hiff n hn).mp h1))
        · exact False.elim (h1 ((hiff n hn).mpr h2))
        · rfl
    rw [hsum_card]
    have hdiv_le : (((Finset.Ioc c N).filter fun n ↦ L ^ 2 ∣ n - c).card : ℝ) ≤
        ((N / L ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (card_Ioc_filter_sq_dvd_sub_le c N L hL_pos)
    have hcast_div : ((N / L ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) ^ 2 := by
      have h := Nat.cast_div_le (m := N) (n := L ^ 2) (α := ℝ)
      push_cast at h
      exact h
    exact hdiv_le.trans hcast_div
  let sL := (Finset.Icc 1 (Nat.sqrt N)).filter (fun L ↦ Squarefree L ∧ Q L)
  have hsub_union : goodTuples ⊆ sL.biUnion (tupleLcmFinset t) := by
    intro d hd
    obtain ⟨_, hd_sq, hd_P, hd_lcm⟩ := Finset.mem_filter.mp hd
    set L := Finset.univ.lcm d
    have hL_sq : Squarefree L := Nat.squarefree_lcm_univ_of_squarefree hd_sq
    have hL_pos : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL_sq.ne_zero
    have hL_Q : Q L := hPQ d hd_sq hd_P
    refine Finset.mem_biUnion.mpr ⟨L, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hL_pos, hd_lcm⟩, hL_sq, hL_Q⟩, ?_⟩
    rw [mem_tupleLcmFinset]
    exact ⟨fun i ↦ Nat.mem_divisors.mpr ⟨Finset.dvd_lcm (Finset.mem_univ i), by omega⟩, rfl⟩
  have hdisj : (sL : Set ℕ).PairwiseDisjoint (tupleLcmFinset t) := by
    intro L₁ _ L₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    rw [mem_tupleLcmFinset] at hd₁ hd₂
    exact hne (hd₁.2.symm.trans hd₂.2)
  calc ∑ d ∈ goodTuples, ∑ n ∈ Finset.Ioc c N,
        (if (∀ i : Fin t, d i ∈ S n) then (1 : ℝ) else 0)
      ≤ ∑ d ∈ goodTuples, (N : ℝ) / ((Finset.univ.lcm d : ℕ) : ℝ) ^ 2 :=
        Finset.sum_le_sum hinner
    _ ≤ ∑ d ∈ sL.biUnion (tupleLcmFinset t),
        (N : ℝ) / ((Finset.univ.lcm d : ℕ) : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ ↦ by positivity
    _ = ∑ L ∈ sL, ∑ d ∈ tupleLcmFinset t L,
        (N : ℝ) / ((Finset.univ.lcm d : ℕ) : ℝ) ^ 2 :=
        Finset.sum_biUnion hdisj
    _ = ∑ L ∈ sL, ((tupleLcmFinset t L).card : ℝ) * ((N : ℝ) / (L : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        have hconst : ∀ d ∈ tupleLcmFinset t L,
            (N : ℝ) / ((Finset.univ.lcm d : ℕ) : ℝ) ^ 2 = (N : ℝ) / (L : ℝ) ^ 2 := by
          intro d hd
          rw [(mem_tupleLcmFinset.mp hd).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ L ∈ sL, (N : ℝ) * (((2 ^ t - 1 : ℕ) : ℝ) ^ L.primeFactors.card / (L : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun L hL ↦ ?_
        obtain ⟨hIcc, hL_sq, _⟩ := Finset.mem_filter.mp hL
        have hL_pos : 0 < L := (Finset.mem_Icc.mp hIcc).1
        rw [card_tupleLcmFinset_eq_of_squarefree t hL_pos hL_sq]
        push_cast
        ring
    _ = (N : ℝ) * ∑ L ∈ sL, ((2 ^ t - 1 : ℕ) : ℝ) ^ L.primeFactors.card / (L : ℝ) ^ 2 :=
        (Finset.mul_sum sL _ (N : ℝ)).symm

/-- General `t`-th moment upper bound for `sqfreeDivCount c n` on `Finset.Ioc c N` (`1 ≤ t`). -/
theorem sum_Ioc_sqfreeDivCount_pow_le {t : ℕ} (ht : 1 ≤ t) (c N : ℕ) :
    ∑ n ∈ Finset.Ioc c N, (sqfreeDivCount c n : ℝ) ^ t ≤
      latticeSum ((2 ^ t - 1 : ℕ) : ℝ) * (N : ℝ) := by
  have h1 := sum_Ioc_filter_count_pow_le ht c N (fun _ ↦ True) (fun _ ↦ True)
    (fun _ _ _ ↦ trivial)
  have hsq_eq : ∀ n, sqfreeDivCount c n =
      ((Finset.Icc 1 n).filter fun d : ℕ ↦ True ∧ Squarefree d ∧ d ^ 2 ∣ n - c).card := by
    intro n
    rw [sqfreeDivCount_def]
    simp only [true_and]
  simp_rw [← hsq_eq] at h1
  have hfilt : (Finset.Icc 1 (Nat.sqrt N)).filter (fun L : ℕ ↦ Squarefree L ∧ True) =
      (Finset.Icc 1 (Nat.sqrt N)).filter Squarefree := by
    simp only [and_true]
  rw [hfilt] at h1
  have h2 := sum_pow_omega_div_sq_le ((2 ^ t - 1 : ℕ) : ℝ) (Nat.cast_nonneg _) (Nat.sqrt N)
  calc ∑ n ∈ Finset.Ioc c N, (sqfreeDivCount c n : ℝ) ^ t
      ≤ (N : ℝ) * ∑ L ∈ (Finset.Icc 1 (Nat.sqrt N)).filter Squarefree,
          ((2 ^ t - 1 : ℕ) : ℝ) ^ L.primeFactors.card / (L : ℝ) ^ 2 := h1
    _ ≤ (N : ℝ) * latticeSum ((2 ^ t - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)
    _ = latticeSum ((2 ^ t - 1 : ℕ) : ℝ) * (N : ℝ) := mul_comm _ _

/-- General `t`-th moment upper bound for `sqfreeDivTailCount c y n` on `Finset.Ioc c N`
(`1 ≤ t`, `0 < y`). -/
theorem sum_Ioc_sqfreeDivTailCount_pow_le {t : ℕ} (ht : 1 ≤ t) (c N : ℕ) {y : ℝ}
    (hy : 0 < y) :
    ∑ n ∈ Finset.Ioc c N, (sqfreeDivTailCount c y n : ℝ) ^ t ≤
      (latticeSum ((2 ^ t - 1 : ℕ) : ℝ) / Real.sqrt y) * (N : ℝ) := by
  have h1 := sum_Ioc_filter_count_pow_le ht c N (fun d : ℕ ↦ y < (d : ℝ))
    (fun L : ℕ ↦ y < (L : ℝ))
    (fun d hd_sq hd_y ↦ by
      let i0 : Fin t := ⟨0, ht⟩
      have h0_dvd : d i0 ∣ Finset.univ.lcm d := Finset.dvd_lcm (Finset.mem_univ i0)
      have hL_pos : 0 < Finset.univ.lcm d :=
        Nat.pos_of_ne_zero (Nat.squarefree_lcm_univ_of_squarefree hd_sq).ne_zero
      have hle : (d i0 : ℝ) ≤ ((Finset.univ.lcm d : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_dvd hL_pos h0_dvd)
      exact lt_of_lt_of_le (hd_y i0) hle)
  have hsq_eq : ∀ n, sqfreeDivTailCount c y n =
      ((Finset.Icc 1 n).filter fun d : ℕ ↦
        y < (d : ℝ) ∧ Squarefree d ∧ d ^ 2 ∣ n - c).card :=
    fun n ↦ sqfreeDivTailCount_def c y n
  simp_rw [← hsq_eq] at h1
  have h2 := sum_pow_omega_div_sq_gt_le ((2 ^ t - 1 : ℕ) : ℝ) (Nat.cast_nonneg _) hy (Nat.sqrt N)
  calc ∑ n ∈ Finset.Ioc c N, (sqfreeDivTailCount c y n : ℝ) ^ t
      ≤ (N : ℝ) * ∑ L ∈ (Finset.Icc 1 (Nat.sqrt N)).filter
          (fun L : ℕ ↦ Squarefree L ∧ y < (L : ℝ)),
          ((2 ^ t - 1 : ℕ) : ℝ) ^ L.primeFactors.card / (L : ℝ) ^ 2 := h1
    _ ≤ (N : ℝ) * (latticeSum ((2 ^ t - 1 : ℕ) : ℝ) / Real.sqrt y) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)
    _ = (latticeSum ((2 ^ t - 1 : ℕ) : ℝ) / Real.sqrt y) * (N : ℝ) := mul_comm _ _

/-- Dyadic `2 ^ m`-th moment upper bound for `sqfreeDivCount c n` (`m ≥ 1`). -/
theorem pow_two_pow_moment_sqfreeDivCount {m : ℕ} (hm : 1 ≤ m) (c N : ℕ) :
    ∑ n ∈ Finset.Ioc c N, (sqfreeDivCount c n : ℝ) ^ (2 ^ m) ≤
      latticeSum ((2 ^ (2 ^ m) - 1 : ℕ) : ℝ) * (N : ℝ) := by
  have ht2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
  exact sum_Ioc_sqfreeDivCount_pow_le (by omega) c N

/-- Dyadic `2 ^ m`-th moment upper bound for `sqfreeDivTailCount c y n` (`m ≥ 1`, `0 < y`). -/
theorem pow_two_pow_moment_sqfreeDivTailCount {m : ℕ} (hm : 1 ≤ m) (c N : ℕ) {y : ℝ}
    (hy : 0 < y) :
    ∑ n ∈ Finset.Ioc c N, (sqfreeDivTailCount c y n : ℝ) ^ (2 ^ m) ≤
      (latticeSum ((2 ^ (2 ^ m) - 1 : ℕ) : ℝ) / Real.sqrt y) * (N : ℝ) := by
  have ht2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
  exact sum_Ioc_sqfreeDivTailCount_pow_le (by omega) c N hy

/-- Fourth-moment bound (`lem:moments` (i)): for any shift `c ≤ 8` (in particular
`c ∈ {1, 2, 4, 8}`), `\sum_{8 < n \le N} D_c(n)^4 \le \mathrm{latticeSum}(15) \cdot N`. -/
theorem fourth_moment_sqfreeDivCount {c : ℕ} (hc : c ≤ 8) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 8 N, (sqfreeDivCount c n : ℝ) ^ 4 ≤ latticeSum 15 * (N : ℝ) := by
  have hsub : Finset.Ioc 8 N ⊆ Finset.Ioc c N := Finset.Ioc_subset_Ioc_left hc
  have hle : ∑ n ∈ Finset.Ioc 8 N, (sqfreeDivCount c n : ℝ) ^ 4 ≤
      ∑ n ∈ Finset.Ioc c N, (sqfreeDivCount c n : ℝ) ^ 4 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hm := pow_two_pow_moment_sqfreeDivCount (m := 2) (by decide) c N
  rw [show (2 ^ 2 : ℕ) = 4 by decide, show ((2 ^ 4 - 1 : ℕ) : ℝ) = 15 by norm_num] at hm
  exact hle.trans hm

/-- Sharp fourth-moment tail bound: for any shift `c ≤ 8` and `0 < y`,
`\sum_{8 < n \le N} D_c^{>y}(n)^4 \le (\mathrm{latticeSum}(15) / \sqrt{y}) \cdot N`. -/
theorem fourth_moment_sqfreeDivTailCount_le_div_sqrt {c : ℕ} (hc : c ≤ 8) {y : ℝ} (hy : 0 < y)
    (N : ℕ) :
    ∑ n ∈ Finset.Ioc 8 N, (sqfreeDivTailCount c y n : ℝ) ^ 4 ≤
      (latticeSum 15 / Real.sqrt y) * (N : ℝ) := by
  have hsub : Finset.Ioc 8 N ⊆ Finset.Ioc c N := Finset.Ioc_subset_Ioc_left hc
  have hle : ∑ n ∈ Finset.Ioc 8 N, (sqfreeDivTailCount c y n : ℝ) ^ 4 ≤
      ∑ n ∈ Finset.Ioc c N, (sqfreeDivTailCount c y n : ℝ) ^ 4 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hm := pow_two_pow_moment_sqfreeDivTailCount (m := 2) (by decide) c N hy
  rw [show (2 ^ 2 : ℕ) = 4 by decide, show ((2 ^ 4 - 1 : ℕ) : ℝ) = 15 by norm_num] at hm
  exact hle.trans hm

/-- Fourth-moment tail bound (`lem:moments` (ii)): for any shift `c ≤ 8` (in particular
`c ∈ {1, 2, 4, 8}`) and `0 < y`,
`\sum_{8 < n \le N} D_c^{>y}(n)^4 \le \mathrm{latticeSum}(15) \cdot (N / \sqrt{y} + N^{3/4})`. -/
theorem fourth_moment_sqfreeDivTailCount {c : ℕ} (hc : c ≤ 8) {y : ℝ} (hy : 0 < y) (N : ℕ) :
    ∑ n ∈ Finset.Ioc 8 N, (sqfreeDivTailCount c y n : ℝ) ^ 4 ≤
      latticeSum 15 * ((N : ℝ) / Real.sqrt y + (N : ℝ) ^ (3 / 4 : ℝ)) := by
  have h1 := fourth_moment_sqfreeDivTailCount_le_div_sqrt hc hy N
  have hS : 0 ≤ latticeSum 15 := latticeSum_nonneg 15 (by norm_num)
  have hN34 : 0 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by positivity
  calc ∑ n ∈ Finset.Ioc 8 N, (sqfreeDivTailCount c y n : ℝ) ^ 4
      ≤ (latticeSum 15 / Real.sqrt y) * (N : ℝ) := h1
    _ = latticeSum 15 * ((N : ℝ) / Real.sqrt y) := by ring
    _ ≤ latticeSum 15 * ((N : ℝ) / Real.sqrt y + (N : ℝ) ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN34) hS

/-- Sixteenth-moment bound (`m = 4`, `t = 16`, `rem:sfscope`) on `Finset.Ioc c N`. -/
theorem sixteenth_moment_sqfreeDivCount (c N : ℕ) :
    ∑ n ∈ Finset.Ioc c N, (sqfreeDivCount c n : ℝ) ^ 16 ≤ latticeSum 65535 * (N : ℝ) := by
  have hm := pow_two_pow_moment_sqfreeDivCount (m := 4) (by decide) c N
  rw [show (2 ^ 4 : ℕ) = 16 by decide, show ((2 ^ 16 - 1 : ℕ) : ℝ) = 65535 by norm_num] at hm
  exact hm

/-- Sixteenth-moment tail bound (`m = 4`, `t = 16`, `rem:sfscope`) on `Finset.Ioc c N`. -/
theorem sixteenth_moment_sqfreeDivTailCount (c N : ℕ) {y : ℝ} (hy : 0 < y) :
    ∑ n ∈ Finset.Ioc c N, (sqfreeDivTailCount c y n : ℝ) ^ 16 ≤
      (latticeSum 65535 / Real.sqrt y) * (N : ℝ) := by
  have hm := pow_two_pow_moment_sqfreeDivTailCount (m := 4) (by decide) c N hy
  rw [show (2 ^ 4 : ℕ) = 16 by decide, show ((2 ^ 16 - 1 : ℕ) : ℝ) = 65535 by norm_num] at hm
  exact hm

/-- Dyadic Cauchy–Schwarz inequality for products indexed by `Fin (2 ^ m)`:
for any `m : ℕ`, finite set `s : Finset α`, and nonnegative functions `f : Fin (2 ^ m) → α → ℝ`,
`(\sum_{x \in s} \prod_{i} f i x) ^ (2 ^ m) \le \prod_{i} (\sum_{x \in s} f i x ^ (2 ^ m))`. -/
theorem sum_prod_fin_two_pow_le {α : Type*} (m : ℕ) (s : Finset α)
    (f : Fin (2 ^ m) → α → ℝ) (hf : ∀ i x, 0 ≤ f i x) :
    (∑ x ∈ s, ∏ i : Fin (2 ^ m), f i x) ^ (2 ^ m) ≤
      ∏ i : Fin (2 ^ m), ∑ x ∈ s, f i x ^ (2 ^ m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hdim : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by ring
    let e : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
      finSumFinEquiv.trans (finCongr hdim)
    let f₁ : Fin (2 ^ m) → α → ℝ := fun i x ↦ f (e (Sum.inl i)) x
    let f₂ : Fin (2 ^ m) → α → ℝ := fun i x ↦ f (e (Sum.inr i)) x
    let A : α → ℝ := fun x ↦ ∏ i : Fin (2 ^ m), f₁ i x
    let B : α → ℝ := fun x ↦ ∏ i : Fin (2 ^ m), f₂ i x
    have hprod_split : ∀ x : α, ∏ i : Fin (2 ^ (m + 1)), f i x = A x * B x := by
      intro x
      rw [← e.prod_comp (fun i ↦ f i x)]
      simp only [Fintype.prod_sum_type, A, B, f₁, f₂]
    have hcs : (∑ x ∈ s, A x * B x) ^ 2 ≤ (∑ x ∈ s, A x ^ 2) * (∑ x ∈ s, B x ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s A B
    have hcs_pow : ((∑ x ∈ s, A x * B x) ^ 2) ^ (2 ^ m) ≤
        (∑ x ∈ s, A x ^ 2) ^ (2 ^ m) * (∑ x ∈ s, B x ^ 2) ^ (2 ^ m) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) hcs (2 ^ m)
    have hA_sq : ∀ x : α, A x ^ 2 = ∏ i : Fin (2 ^ m), f₁ i x ^ 2 :=
      fun x ↦ (Finset.prod_pow Finset.univ 2 (fun i ↦ f₁ i x)).symm
    have hB_sq : ∀ x : α, B x ^ 2 = ∏ i : Fin (2 ^ m), f₂ i x ^ 2 :=
      fun x ↦ (Finset.prod_pow Finset.univ 2 (fun i ↦ f₂ i x)).symm
    have ih₁ : (∑ x ∈ s, A x ^ 2) ^ (2 ^ m) ≤
        ∏ i : Fin (2 ^ m), ∑ x ∈ s, f₁ i x ^ (2 ^ (m + 1)) := by
      simp_rw [hA_sq]
      have h := ih (fun i x ↦ f₁ i x ^ 2) (fun i x ↦ sq_nonneg (f₁ i x))
      refine h.trans_eq ?_
      refine Finset.prod_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← pow_mul, show 2 * 2 ^ m = 2 ^ (m + 1) by ring]
    have ih₂ : (∑ x ∈ s, B x ^ 2) ^ (2 ^ m) ≤
        ∏ i : Fin (2 ^ m), ∑ x ∈ s, f₂ i x ^ (2 ^ (m + 1)) := by
      simp_rw [hB_sq]
      have h := ih (fun i x ↦ f₂ i x ^ 2) (fun i x ↦ sq_nonneg (f₂ i x))
      refine h.trans_eq ?_
      refine Finset.prod_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← pow_mul, show 2 * 2 ^ m = 2 ^ (m + 1) by ring]
    have hcomb :
        (∏ i : Fin (2 ^ m), ∑ x ∈ s, f₁ i x ^ (2 ^ (m + 1))) *
          (∏ i : Fin (2 ^ m), ∑ x ∈ s, f₂ i x ^ (2 ^ (m + 1))) =
        ∏ i : Fin (2 ^ (m + 1)), ∑ x ∈ s, f i x ^ (2 ^ (m + 1)) := by
      rw [← e.prod_comp (fun i ↦ ∑ x ∈ s, f i x ^ (2 ^ (m + 1)))]
      simp only [Fintype.prod_sum_type, f₁, f₂]
    have hB_nn : 0 ≤ (∑ x ∈ s, B x ^ 2) ^ (2 ^ m) :=
      pow_nonneg (Finset.sum_nonneg fun x _ ↦ sq_nonneg (B x)) (2 ^ m)
    have hp1 : 0 ≤ ∏ i : Fin (2 ^ m), ∑ x ∈ s, f₁ i x ^ (2 ^ (m + 1)) :=
      Finset.prod_nonneg fun i _ ↦ Finset.sum_nonneg fun x _ ↦ pow_nonneg (hf _ x) _
    calc (∑ x ∈ s, ∏ i : Fin (2 ^ (m + 1)), f i x) ^ (2 ^ (m + 1))
        = ((∑ x ∈ s, A x * B x) ^ 2) ^ (2 ^ m) := by
          simp_rw [hprod_split]
          rw [← pow_mul, show 2 * 2 ^ m = 2 ^ (m + 1) by ring]
      _ ≤ (∑ x ∈ s, A x ^ 2) ^ (2 ^ m) * (∑ x ∈ s, B x ^ 2) ^ (2 ^ m) := hcs_pow
      _ ≤ (∏ i : Fin (2 ^ m), ∑ x ∈ s, f₁ i x ^ (2 ^ (m + 1))) *
            (∏ i : Fin (2 ^ m), ∑ x ∈ s, f₂ i x ^ (2 ^ (m + 1))) :=
          mul_le_mul ih₁ ih₂ hB_nn hp1
      _ = ∏ i : Fin (2 ^ (m + 1)), ∑ x ∈ s, f i x ^ (2 ^ (m + 1)) := hcomb

/-- Padded dyadic Cauchy–Schwarz / Hölder bound for `t ≤ 2 ^ m`:
for `t ≤ 2 ^ m` and `f : Fin t → α → ℝ` nonnegative,
`(\sum_{x \in s} \prod_{i} f i x) ^ (2 ^ m) \le
(\prod_{i} \sum_{x \in s} f i x ^ (2 ^ m)) * (s.card : ℝ) ^ (2 ^ m - t)`. -/
theorem sum_prod_fin_le_of_le_two_pow {α : Type*} {t m : ℕ} (htm : t ≤ 2 ^ m) (s : Finset α)
    (f : Fin t → α → ℝ) (hf : ∀ i x, 0 ≤ f i x) :
    (∑ x ∈ s, ∏ i : Fin t, f i x) ^ (2 ^ m) ≤
      (∏ i : Fin t, ∑ x ∈ s, f i x ^ (2 ^ m)) * (s.card : ℝ) ^ (2 ^ m - t) := by
  let k : ℕ := 2 ^ m - t
  have hdim : t + k = 2 ^ m := Nat.add_sub_cancel' htm
  let e : Fin t ⊕ Fin k ≃ Fin (2 ^ m) := finSumFinEquiv.trans (finCongr hdim)
  let g : Fin (2 ^ m) → α → ℝ := fun idx x ↦
    Sum.elim (fun i ↦ f i x) (fun _ ↦ 1) (e.symm idx)
  have hg : ∀ idx x, 0 ≤ g idx x := by
    intro idx x
    dsimp only [g]
    rcases e.symm idx with i | _
    · exact hf i x
    · exact zero_le_one
  have hprod_g : ∀ x : α, ∏ idx : Fin (2 ^ m), g idx x = ∏ i : Fin t, f i x := by
    intro x
    rw [← e.prod_comp (fun idx ↦ g idx x)]
    simp only [Fintype.prod_sum_type, g, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      Finset.prod_const, one_pow, mul_one]
  have hdyadic := sum_prod_fin_two_pow_le m s g hg
  simp_rw [hprod_g] at hdyadic
  have hrhs : (∏ idx : Fin (2 ^ m), ∑ x ∈ s, g idx x ^ (2 ^ m)) =
      (∏ i : Fin t, ∑ x ∈ s, f i x ^ (2 ^ m)) * (s.card : ℝ) ^ k := by
    rw [← e.prod_comp (fun idx ↦ ∑ x ∈ s, g idx x ^ (2 ^ m))]
    simp only [Fintype.prod_sum_type, g, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  exact hdyadic.trans_eq hrhs

/-- Fourth-power Hölder / Cauchy–Schwarz specialization (`m = 2`, `2 ^ 2 = 4`) for `Fin 4`. -/
theorem sum_prod_fin_four_le {α : Type*} (s : Finset α) (f : Fin 4 → α → ℝ)
    (hf : ∀ i x, 0 ≤ f i x) :
    (∑ x ∈ s, ∏ i : Fin 4, f i x) ^ 4 ≤ ∏ i : Fin 4, ∑ x ∈ s, f i x ^ 4 :=
  sum_prod_fin_two_pow_le 2 s f hf

/-- Padded fourth-power Hölder / Cauchy–Schwarz specialization for `t ≤ 4`. -/
theorem sum_prod_fin_le_four {α : Type*} {t : ℕ} (ht : t ≤ 4) (s : Finset α)
    (f : Fin t → α → ℝ) (hf : ∀ i x, 0 ≤ f i x) :
    (∑ x ∈ s, ∏ i : Fin t, f i x) ^ 4 ≤
      (∏ i : Fin t, ∑ x ∈ s, f i x ^ 4) * (s.card : ℝ) ^ (4 - t) :=
  sum_prod_fin_le_of_le_two_pow (m := 2) ht s f hf

end Papers.arxiv_2610_07214
