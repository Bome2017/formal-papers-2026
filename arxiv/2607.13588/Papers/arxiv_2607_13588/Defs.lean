module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Optimal Non-Binary
   Single-Track Gray Code", arXiv:2607.13588 (v1), https://arxiv.org/abs/2607.13588v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingleTrackGray
public import PaperLib.InformationTheory.Coding.SelfDualSequence

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundational Constructions, Self-Dual Sequences, and Recursive Seed Interface

This module formalizes the foundational single-track Gray code (STGC) table theorems, non-binary
self-dual sequence (SDS) periodicity, enumeration, and polynomial-difference lifting theorems,
statement-level sharpness counterexamples, and the initial-arrangement / `(P1)` / `(P2)` /
recursive-seed interface for Tuvi Etzion, *"Optimal Non-Binary Single-Track Gray Code"*
(`arXiv:2607.13588v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_13588.single_necklaces_stgc`,
  `Papers.arxiv_2607_13588.single_necklaces_stgc_int`,
  `Papers.arxiv_2607_13588.single_necklaces_stgc_binary`,
  `Papers.arxiv_2607_13588.self_dual_stgc_binary`,
  `Papers.arxiv_2607_13588.self_dual_stgc_nonbinary`,
  `Papers.arxiv_2607_13588.not_self_dual_stgc_nonbinary_mixed_step`:
  the necklace-table and binary / `m`-ary self-dual block-table STGC theorems, together with the
  `m = 4, n = 2, r = 3` counterexample when `n`-step shift multipliers `c` vary across sequences.
* `Papers.arxiv_2607_13588.isSelfDualSequence_iff_leftCyclicShift`,
  `Papers.arxiv_2607_13588.period_sds_prime_pow`,
  `Papers.arxiv_2607_13588.exists_sds_prime_pow_subperiod`,
  `Papers.arxiv_2607_13588.card_canonical_sds_prime_pow`,
  `Papers.arxiv_2607_13588.card_all_sds_necklaces_three_one_eq_two`,
  `Papers.arxiv_2607_13588.simple_recursive_sds_three`,
  `Papers.arxiv_2607_13588.sds_recursive_three_bijection`,
  `Papers.arxiv_2607_13588.exists_sds_three_lift_same_necklace_ne_Y`,
  `Papers.arxiv_2607_13588.sds_recursive_prime_bijection`:
  Section 2 non-binary SDS characterizations, prime-power periodicity, enumeration, ternary and
  general prime polynomial-difference lifting bijections, and sharpness counterexamples.
* `Papers.arxiv_2607_13588.sdsOfWord`,
  `Papers.arxiv_2607_13588.IsInitialSDSArrangement`,
  `Papers.arxiv_2607_13588.SatisfiesPropertyP1`,
  `Papers.arxiv_2607_13588.firstDiffPos`,
  `Papers.arxiv_2607_13588.diffPosSet`,
  `Papers.arxiv_2607_13588.SatisfiesPropertyP2`,
  `Papers.arxiv_2607_13588.IsRecursiveSeedArrangement`:
  length-`p ^ t` canonical SDS words, initial SDS arrangements, Properties `(P1)` and `(P2)`,
  first-difference sets, and the inductive seed predicate with full-period STGC generation.

## Source correspondence

* `\label{thm:single_necklaces}` (`STGC_NoBin.tex:302–318`, `L583`) —
  `single_necklaces_stgc`, `single_necklaces_stgc_int`, `single_necklaces_stgc_binary`.
* `\label{thm:self_dualST}` (`STGC_NoBin.tex:324–347`) —
  `self_dual_stgc_binary`, `self_dual_stgc_binary_int`.
* `\label{def:SDSZm}` (`STGC_NoBin.tex:407–410`) —
  `isSelfDualSequence_iff_leftCyclicShift`.
* `\label{lem:periodSDS}` (`STGC_NoBin.tex:416–424`) —
  `period_sdsExtend_prime_pow`, `period_sds_prime`, `period_sds_prime_pow`,
  `exists_sds_prime_pow_subperiod`.
* `\label{lem:enumerateSDS}` (`STGC_NoBin.tex:426–435`) —
  `card_canonical_sds_prime_pow`, `card_all_sds_necklaces_three_one_eq_two`.
* `\label{lem:simpleR}` (`STGC_NoBin.tex:439–448`) — `simple_recursive_sds_three`.
* `\label{lem:SDS_Z3}` (`STGC_NoBin.tex:452–515`) —
  `sds_recursive_three_bijection`, `exists_sds_three_lift_same_necklace_ne_Y`.
* Section 2 general prime lifting theorem (`STGC_NoBin.tex:531–563`) —
  `sds_recursive_prime_bijection`, `sds_recursive_prime`.
* `\label{thm:self_dualST_NB}` (`STGC_NoBin.tex:586–608`) —
  `self_dual_stgc_nonbinary`, `self_dual_stgc_nonbinary_int`,
  `self_dual_stgc_nonbinary_canonical`, `self_dual_stgc_nonbinary_fullPeriod`,
  `not_self_dual_stgc_nonbinary_mixed_step`.
* Section 3.3 (`STGC_NoBin.tex:794–828`) —
  `sdsOfWord`, `IsInitialSDSArrangement`, `SatisfiesPropertyP1`, `firstDiffPos`, `diffPosSet`,
  `SatisfiesPropertyP2`, `IsRecursiveSeedArrangement`,
  `IsRecursiveSeedArrangement.toSDSArrangement`,
  `IsRecursiveSeedArrangement.satisfiesPropertyP1`,
  `IsRecursiveSeedArrangement.satisfiesPropertyP2`,
  `IsRecursiveSeedArrangement.exists_fullPeriod_stgc`.

## Formalization notes

Four statement-level hypotheses implicit in the proofs of `arXiv:2607.13588v1` are recorded with
concrete counterexamples when omitted:
1. Uniform `n`-step shift multiplier `c` in `\label{thm:self_dualST_NB}`
   (`not_self_dual_stgc_nonbinary_mixed_step` at `m = 4, n = 2, r = 3`).
2. Non-invariance under `p ^ (n - 1)`-step shift in `\label{lem:periodSDS}` for `n ≥ 2`
   (`exists_sds_prime_pow_subperiod` at `p = 3, n = 2`).
3. Canonical unit-step (`c = 1`) restriction in `\label{lem:enumerateSDS}`
   (`card_all_sds_necklaces_three_one_eq_two` at `p = 3, n = 1`).
4. Single representative choice per period-`3 ^ n` necklace in `\label{lem:SDS_Z3}`
   (`exists_sds_three_lift_same_necklace_ne_Y` at `p = 3, n = 1`).
-/

public section

namespace Papers.arxiv_2607_13588

open InformationTheory.Coding

/-! ### Section 1 & Section 3.1: Necklace and Self-Dual STGC Constructions -/

section STGCConstructions

private lemma natCoprime_toNat_emod_of_int_gcd_eq_one {ℓ : ℤ} {N : ℕ} (hN : 0 < N)
    (hgcd : Int.gcd ℓ N = 1) :
    Nat.Coprime (Int.toNat (ℓ % (N : ℤ))) N := by
  set k : ℕ := Int.toNat (ℓ % (N : ℤ))
  have hnonneg : 0 ≤ ℓ % (N : ℤ) := Int.emod_nonneg ℓ (by omega)
  have hk_cast : (k : ℤ) = ℓ % (N : ℤ) := Int.toNat_of_nonneg hnonneg
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  rw [← hgcd]
  have hdvd_k : (Nat.gcd k N : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left k N)
  have hdvd_N : (Nat.gcd k N : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right k N)
  have hdvd_ell : (Nat.gcd k N : ℤ) ∣ ℓ := by
    rw [← Int.emod_add_mul_ediv ℓ (N : ℤ), ← hk_cast]
    exact dvd_add hdvd_k (dvd_mul_of_dvd_left hdvd_N _)
  exact Int.dvd_gcd hdvd_ell hdvd_N

private lemma mod_mul_div_eq_div_mod {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x : ℕ) :
    (x % (m * n)) / n = (x / n) % m := by
  have hx : x = x % (m * n) + n * (m * (x / (m * n))) := by
    have h := Nat.div_add_mod x (m * n)
    linarith [mul_assoc m n (x / (m * n)), mul_comm m n]
  have hr_lt : (x % (m * n)) / n < m :=
    Nat.div_lt_of_lt_mul (by linarith [Nat.mod_lt x (Nat.mul_pos hm hn), mul_comm n m])
  conv_rhs => rw [hx]
  rw [Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]

/-- Shifting `sdsExtend m X` (`0 < m`, `0 < n`) left by `n` coordinates adds `1` in `ZMod m`. -/
theorem leftCyclicShift_sdsExtend {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (X : Fin n → ZMod m) :
    leftCyclicShift (m * n) n (sdsExtend m X) = fun j ↦ sdsExtend m X j + 1 := by
  ext j
  rw [leftCyclicShift_apply, sdsExtend_apply_of_pos hn, sdsExtend_apply_of_pos hn]
  have hmod : ((j.1 + n) % (m * n)) % n = j.1 % n := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left n m), Nat.add_mod_right]
  have hdiv : ((j.1 + n) % (m * n)) / n = (j.1 / n + 1) % m := by
    rw [mod_mul_div_eq_div_mod hm hn, Nat.add_div_right _ hn]
  have hfin : (⟨((j.1 + n) % (m * n)) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      ⟨j.1 % n, Nat.mod_lt _ hn⟩ := Fin.ext hmod
  simp only [hfin, hdiv, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Two canonical self-dual extensions `sdsExtend m X₁` and `sdsExtend m X₂` (`0 < n`)
have Hamming distance `m * hammingDist X₁ X₂`. -/
theorem hammingDist_sdsExtend {m n : ℕ} (hn : 0 < n) (X₁ X₂ : Fin n → ZMod m) :
    hammingDist (sdsExtend m X₁) (sdsExtend m X₂) = m * hammingDist X₁ X₂ := by
  set B := Finset.univ.filter (fun t : Fin n ↦ X₁ t ≠ X₂ t)
  change (Finset.univ.filter (fun j : Fin (m * n) ↦
    sdsExtend m X₁ j ≠ sdsExtend m X₂ j)).card = m * B.card
  rw [show m * B.card = ((Finset.univ : Finset (Fin m)) ×ˢ B).card by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]]
  symm
  refine Finset.card_bij
    (fun p _ ↦ ⟨p.1.1 * n + p.2.1, by
      calc p.1.1 * n + p.2.1 < (p.1.1 + 1) * n := by linarith [p.2.2]
        _ ≤ m * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt p.1.2)⟩) ?_ ?_ ?_
  · rintro ⟨k, t⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, B, Finset.mem_filter] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sdsExtend_apply_of_pos hn, ne_eq,
      add_left_inj]
    have hfin : (⟨(k.1 * n + t.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = t :=
      Fin.ext (by dsimp only; rw [Nat.mul_add_mod', Nat.mod_eq_of_lt t.2])
    rwa [hfin]
  · rintro ⟨k₁, t₁⟩ _ ⟨k₂, t₂⟩ _ heq
    have hval : k₁.1 * n + t₁.1 = k₂.1 * n + t₂.1 := congrArg Fin.val heq
    have hk_eq : k₁.1 = k₂.1 := by
      have h1 : (n * k₁.1 + t₁.1) / n = k₁.1 := by
        rw [Nat.mul_add_div hn, Nat.div_eq_of_lt t₁.2, Nat.add_zero]
      have h2 : (n * k₂.1 + t₂.1) / n = k₂.1 := by
        rw [Nat.mul_add_div hn, Nat.div_eq_of_lt t₂.2, Nat.add_zero]
      rw [Nat.mul_comm] at h1 h2; rw [← h1, hval, h2]
    rw [hk_eq] at hval
    exact Prod.ext (Fin.ext hk_eq) (Fin.ext (Nat.add_left_cancel hval))
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sdsExtend_apply_of_pos hn, ne_eq,
      add_left_inj] at hj
    let k : Fin m := ⟨j.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr j.2⟩
    let t : Fin n := ⟨j.1 % n, Nat.mod_lt j.1 hn⟩
    have hj_val : k.1 * n + t.1 = j.1 := by
      have h := Nat.div_add_mod j.1 n; rwa [Nat.mul_comm] at h
    exact ⟨(k, t), by simpa [B] using hj, Fin.ext hj_val⟩

/-- **Necklace-shift STGC construction over `ZMod m`**: `r` pairwise necklace-inequivalent words
`S : Fin r → Fin n → ZMod m` of minimal period `n` with consecutive Hamming distance `1` and
coprime wraparound shift `ℓ : ℕ` generate a length-`n`, period-`(n * r)` single-track Gray code
via `necklaceTable S ℓ`. -/
theorem single_necklaces_stgc {m n r : ℕ} {S : Fin r → Fin n → ZMod m} {ℓ : ℕ}
    (hn : 0 < n) (hr : 0 < r)
    (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = 1)
    (hcop : Nat.Coprime ℓ n)
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift n ℓ (S ⟨0, hr⟩)) = 1) :
    IsSingleTrackGrayCode (necklaceTable S ℓ) :=
  isSingleTrackGrayCode_necklaceTable hn hr hper hineq hadj hcop hwrap

/-- Integer-shift formulation of `single_necklaces_stgc` for `ℓ : ℤ` satisfying `Int.gcd ℓ n = 1`.
-/
theorem single_necklaces_stgc_int {m n r : ℕ} {S : Fin r → Fin n → ZMod m} {ℓ : ℤ}
    (hn : 0 < n) (hr : 0 < r)
    (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = 1)
    (hgcd : Int.gcd ℓ n = 1)
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift n (Int.toNat (ℓ % (n : ℤ))) (S ⟨0, hr⟩)) = 1) :
    IsSingleTrackGrayCode (necklaceTable S (Int.toNat (ℓ % (n : ℤ)))) :=
  single_necklaces_stgc hn hr hper hineq hadj
    (natCoprime_toNat_emod_of_int_gcd_eq_one hn hgcd) hwrap

/-- Binary (`ZMod 2`) specialization of `single_necklaces_stgc`. -/
theorem single_necklaces_stgc_binary {n r : ℕ} {S : Fin r → Fin n → ZMod 2} {ℓ : ℕ}
    (hn : 0 < n) (hr : 0 < r)
    (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = 1)
    (hcop : Nat.Coprime ℓ n)
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift n ℓ (S ⟨0, hr⟩)) = 1) :
    IsSingleTrackGrayCode (necklaceTable S ℓ) :=
  single_necklaces_stgc hn hr hper hineq hadj hcop hwrap

/-- **Binary self-dual block-table STGC construction**: `r` pairwise necklace-inequivalent binary
self-dual sequences `S : Fin r → Fin (2 * n) → ZMod 2` of minimal period `2 * n` with consecutive
Hamming distance `2` and coprime wraparound shift `ℓ` generate a length-`n`, period-`(2 * n * r)`
single-track Gray code via `selfDualBlockTable S ℓ`. -/
theorem self_dual_stgc_binary {n r : ℕ} {S : Fin r → Fin (2 * n) → ZMod 2} {ℓ : ℕ}
    (hn : 0 < n) (hr : 0 < r)
    (hsds : ∀ i : Fin r, IsSelfDualSequence 2 (S i))
    (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = 2)
    (hcop : Nat.Coprime ℓ (2 * n))
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift (2 * n) ℓ (S ⟨0, hr⟩)) = 2) :
    IsSingleTrackGrayCode (selfDualBlockTable S ℓ) :=
  isSingleTrackGrayCode_binarySelfDualTable hn hr
    (fun i ↦ (isSelfDualSequence_iff.mp (hsds i))) hper hineq hadj hcop hwrap

/-- Integer-shift formulation of `self_dual_stgc_binary` for `ℓ : ℤ` with `Int.gcd ℓ (2 * n) = 1`.
-/
theorem self_dual_stgc_binary_int {n r : ℕ} {S : Fin r → Fin (2 * n) → ZMod 2} {ℓ : ℤ}
    (hn : 0 < n) (hr : 0 < r)
    (hsds : ∀ i : Fin r, IsSelfDualSequence 2 (S i))
    (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = 2)
    (hgcd : Int.gcd ℓ (2 * n) = 1)
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift (2 * n) (Int.toNat (ℓ % ((2 * n : ℕ) : ℤ))) (S ⟨0, hr⟩)) = 2) :
    IsSingleTrackGrayCode (selfDualBlockTable S (Int.toNat (ℓ % ((2 * n : ℕ) : ℤ)))) :=
  self_dual_stgc_binary hn hr hsds hper hineq hadj
    (natCoprime_toNat_emod_of_int_gcd_eq_one (by omega) hgcd) hwrap

/-- **Non-binary self-dual block-table STGC construction**: `r` pairwise necklace-inequivalent
sequences `S : Fin r → Fin (m * n) → ZMod m` (`1 < m`, `0 < n`, `0 < r`) of minimal period `m * n`
sharing a uniform `n`-step additive shift `c : ZMod m`, with consecutive Hamming distance `m` and
coprime wraparound shift `ℓ`, generate a length-`n`, period-`(m * n * r)` STGC. -/
theorem self_dual_stgc_nonbinary {m n r : ℕ} {S : Fin r → Fin (m * n) → ZMod m} {ℓ : ℕ}
    {c : ZMod m} (hm : 1 < m) (hn : 0 < n) (hr : 0 < r)
    (hsds : ∀ i : Fin r, leftCyclicShift (m * n) n (S i) = fun j ↦ S i j + c)
    (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = m)
    (hcop : Nat.Coprime ℓ (m * n))
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift (m * n) ℓ (S ⟨0, hr⟩)) = m) :
    IsSingleTrackGrayCode (selfDualBlockTable S ℓ) :=
  isSingleTrackGrayCode_selfDualTable hm hn hr hsds hper hineq hadj hcop hwrap

/-- Integer-shift formulation of `self_dual_stgc_nonbinary` for `ℓ : ℤ` satisfying
`Int.gcd ℓ (m * n) = 1`. -/
theorem self_dual_stgc_nonbinary_int {m n r : ℕ} {S : Fin r → Fin (m * n) → ZMod m} {ℓ : ℤ}
    {c : ZMod m} (hm : 1 < m) (hn : 0 < n) (hr : 0 < r)
    (hsds : ∀ i : Fin r, leftCyclicShift (m * n) n (S i) = fun j ↦ S i j + c)
    (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = m)
    (hgcd : Int.gcd ℓ (m * n) = 1)
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift (m * n) (Int.toNat (ℓ % ((m * n : ℕ) : ℤ))) (S ⟨0, hr⟩)) = m) :
    IsSingleTrackGrayCode (selfDualBlockTable S (Int.toNat (ℓ % ((m * n : ℕ) : ℤ)))) :=
  self_dual_stgc_nonbinary hm hn hr hsds hper hineq hadj
    (natCoprime_toNat_emod_of_int_gcd_eq_one (Nat.mul_pos (by omega) hn) hgcd) hwrap

/-- Canonical (`c = 1` / `sdsExtend m`) specialization of `self_dual_stgc_nonbinary`. -/
theorem self_dual_stgc_nonbinary_canonical {m n r : ℕ} {S : Fin r → Fin (m * n) → ZMod m}
    {ℓ : ℕ} (hm : 1 < m) (hn : 0 < n) (hr : 0 < r)
    (hcan : ∀ i : Fin r, ∃ X : Fin n → ZMod m, S i = sdsExtend m X)
    (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = m)
    (hcop : Nat.Coprime ℓ (m * n))
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift (m * n) ℓ (S ⟨0, hr⟩)) = m) :
    IsSingleTrackGrayCode (selfDualBlockTable S ℓ) := by
  refine self_dual_stgc_nonbinary (c := 1) hm hn hr (fun i ↦ ?_) hper hineq hadj hcop hwrap
  obtain ⟨X, hX⟩ := hcan i
  rw [hX, leftCyclicShift_sdsExtend (by omega) hn X]

/-- Full-period specialization of `self_dual_stgc_nonbinary` when `m * n * r = m ^ n`. -/
theorem self_dual_stgc_nonbinary_fullPeriod {m n r : ℕ} [NeZero m]
    {S : Fin r → Fin (m * n) → ZMod m} {ℓ : ℕ} {c : ZMod m}
    (hm : 1 < m) (hn : 0 < n) (hr : 0 < r)
    (hsds : ∀ i : Fin r, leftCyclicShift (m * n) n (S i) = fun j ↦ S i j + c)
    (hper : ∀ i : Fin r, HasMinimalPeriod (S i))
    (hineq : Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = m)
    (hcop : Nat.Coprime ℓ (m * n))
    (hwrap : hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
      (leftCyclicShift (m * n) ℓ (S ⟨0, hr⟩)) = m)
    (hcard : m * n * r = m ^ n) :
    IsFullPeriodSingleTrackGrayCode (selfDualBlockTable S ℓ) :=
  isFullPeriodSingleTrackGrayCode_selfDualTable hm hn hr hsds hper hineq hadj hcop hwrap hcard

private lemma wordRotate_eq_leftCyclicShift {α : Type*} (n k : ℕ) (v : Fin n → α) :
    wordRotate n k v = leftCyclicShift n (n - k % n) v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · rw [leftCyclicShift_eq_wordRotate]
    rcases Nat.eq_zero_or_pos (k % n) with hk0 | hkpos
    · rw [hk0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, ← wordRotate_mod, hk0, wordRotate_zero,
        wordRotate_self]
    · rw [Nat.mod_eq_of_lt (Nat.sub_lt hn hkpos), Nat.sub_sub_self (Nat.mod_lt k hn).le,
        wordRotate_mod]

private lemma necklace_mk_eq_mk_iff_leftCyclicShift {α : Type*} {n : ℕ} {u v : Fin n → α} :
    Necklace.mk u = Necklace.mk v ↔ ∃ k : ℕ, leftCyclicShift n k u = v := by
  rw [Necklace.mk_eq_mk_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨n - k % n, hk ▸ (wordRotate_eq_leftCyclicShift n k u).symm⟩,
    fun ⟨k, hk⟩ ↦ ⟨n - k % n, hk ▸ (leftCyclicShift_eq_wordRotate n k u).symm⟩⟩

private def mixedStepWitness : Fin 3 → Fin (4 * 2) → ZMod 4
  | ⟨0, _⟩ => ![0, 0, 1, 1, 2, 2, 3, 3]
  | ⟨1, _⟩ => ![0, 0, 3, 3, 2, 2, 1, 1]
  | ⟨2, _⟩ => ![0, 1, 3, 0, 2, 3, 1, 2]

/-- **Sharpness counterexample (`m = 4, n = 2, r = 3, ℓ = 1`)**: if the uniform `n`-step shift
multiplier `c` is omitted across non-binary self-dual sequences (`c = 1` on `S 0` vs `c = 3` on
`S 1, S 2`), three pairwise necklace-inequivalent self-dual sequences of minimal period `8`
having consecutive and wraparound Hamming distance `4` with `Nat.Coprime 1 8` fail `IsGrayCode`
(and hence `IsSingleTrackGrayCode`) on `selfDualBlockTable S 1`. -/
theorem not_self_dual_stgc_nonbinary_mixed_step :
    ∃ S : Fin 3 → Fin (4 * 2) → ZMod 4,
      (∀ i : Fin 3, IsSelfDualSequence 4 (S i)) ∧
      (∀ i : Fin 3, HasMinimalPeriod (S i)) ∧
      Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)) ∧
      (∀ (i : ℕ) (hi : i + 1 < 3),
        hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = 4) ∧
      Nat.Coprime 1 (4 * 2) ∧
      hammingDist (S ⟨2, by decide⟩) (leftCyclicShift (4 * 2) 1 (S ⟨0, by decide⟩)) = 4 ∧
      ¬ IsGrayCode (selfDualBlockTable S 1) ∧
      ¬ IsSingleTrackGrayCode (selfDualBlockTable S 1) := by
  have hbad : selfDualBlockTable mixedStepWitness 1 ⟨0, by decide⟩ =
      selfDualBlockTable mixedStepWitness 1 ⟨1, by decide⟩ := by
    ext t; simp only [selfDualBlockTable_apply, mixedStepWitness]; fin_cases t <;> decide
  have hngray : ¬ IsGrayCode (selfDualBlockTable mixedStepWitness 1) := by
    rw [isGrayCode_iff]; rintro ⟨-, hinj, -⟩
    have hidx := hinj hbad; revert hidx; decide
  refine ⟨mixedStepWitness, ?_, ?_, ?_, ?_, Nat.coprime_one_left _, ?_, hngray, ?_⟩
  · intro i
    rw [isSelfDualSequence_iff, eq_comm, necklace_mk_eq_mk_iff_leftCyclicShift]
    fin_cases i
    · refine ⟨2, ?_⟩
      ext j; simp only [leftCyclicShift_apply, mixedStepWitness]; fin_cases j <;> decide
    · refine ⟨6, ?_⟩
      ext j; simp only [leftCyclicShift_apply, mixedStepWitness]; fin_cases j <;> decide
    · refine ⟨6, ?_⟩
      ext j; simp only [leftCyclicShift_apply, mixedStepWitness]; fin_cases j <;> decide
  · intro i
    rw [hasMinimalPeriod_iff]
    refine ⟨by decide, fun d hd_pos hd_lt hfix ↦ ?_⟩
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    fin_cases i <;>
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [funext_iff, leftCyclicShift_apply, mixedStepWitness,
          Fin.forall_fin_succ] at hfix;
        revert hfix; decide)
  · intro i j hij hneck
    rw [necklace_mk_eq_mk_iff_leftCyclicShift] at hneck
    obtain ⟨k, hk⟩ := hneck
    rw [← leftCyclicShift_mod (4 * 2) k] at hk
    have hr_lt : k % (4 * 2) < 8 := Nat.mod_lt k (by decide)
    generalize k % (4 * 2) = r at hk hr_lt
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    fin_cases i <;> fin_cases j <;>
      (try exact hij rfl) <;>
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [funext_iff, leftCyclicShift_apply, mixedStepWitness, Fin.forall_fin_succ] at hk;
        revert hk; decide)
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> (simp only [mixedStepWitness]; decide)
  · have hshift0 : leftCyclicShift (4 * 2) 1 (mixedStepWitness ⟨0, by decide⟩) =
        ![0, 1, 1, 2, 2, 3, 3, 0] := by
      ext j; simp only [leftCyclicShift_apply, mixedStepWitness]; fin_cases j <;> decide
    rw [hshift0]; simp only [mixedStepWitness]; decide
  · rw [isSingleTrackGrayCode_iff]; exact fun ⟨hgray, _⟩ ↦ hngray hgray

end STGCConstructions

/-! ### Section 2: Non-Binary Self-Dual Sequences and Sharpness Counterexamples -/

section SelfDualSequences

/-- Shift-operator characterization of `IsSelfDualSequence`: `S : Fin N → ZMod m` is self-dual if
and only if some left cyclic shift `leftCyclicShift N k S` equals `S + 1`. -/
theorem isSelfDualSequence_iff_leftCyclicShift {N m : ℕ} (S : Fin N → ZMod m) :
    IsSelfDualSequence m S ↔ ∃ k : ℕ, leftCyclicShift N k S = fun j ↦ S j + 1 := by
  rw [isSelfDualSequence_iff, eq_comm, necklace_mk_eq_mk_iff_leftCyclicShift]

/-- Every canonical self-dual sequence `sdsExtend p X` (`X : Fin (p ^ (n - 1)) → ZMod p`, `p`
prime, `1 ≤ n`) unconditionally has minimal cyclic period `p * p ^ (n - 1) = p ^ n`. -/
theorem period_sdsExtend_prime_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (X : Fin (p ^ (n - 1)) → ZMod p) :
    HasMinimalPeriod (sdsExtend p X) := by
  have hp : p.Prime := Fact.out
  rw [hasMinimalPeriod_iff_wordRotate]
  exact ⟨Nat.mul_pos hp.pos (pow_pos hp.pos _), hasMinimalPeriod_sdsExtend_prime_pow p hn X⟩

/-- Every self-dual sequence of prime length `p` over `ZMod p` unconditionally has minimal cyclic
period `p`. -/
theorem period_sds_prime (p : ℕ) [Fact p.Prime] {S : Fin p → ZMod p}
    (hS : IsSelfDualSequence p S) :
    HasMinimalPeriod S := by
  have hp : p.Prime := Fact.out
  rw [hasMinimalPeriod_iff_wordRotate]
  exact ⟨hp.pos, hasMinimalPeriod_of_isSelfDualSequence_prime p hS⟩

/-- Over a prime field `ZMod p` (`1 ≤ n`), every self-dual sequence `S : Fin (p ^ n) → ZMod p` not
fixed by `p ^ (n - 1)`-step rotation has minimal cyclic period `p ^ n`. -/
theorem period_sds_prime_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    {S : Fin (p ^ n) → ZMod p} (hS : IsSelfDualSequence p S)
    (hnp : wordRotate (p ^ n) (p ^ (n - 1)) S ≠ S) :
    HasMinimalPeriod S := by
  have hp : p.Prime := Fact.out
  rw [hasMinimalPeriod_iff_wordRotate]
  exact ⟨pow_pos hp.pos n, (hasMinimalPeriod_of_isSelfDualSequence_prime_pow p hn hS hnp).1⟩

/-- Left-shift formulation of `period_sds_prime_pow`: if `S : Fin (p ^ n) → ZMod p` (`1 ≤ n`) is
self-dual and `leftCyclicShift (p ^ n) (p ^ (n - 1)) S ≠ S`, then `HasMinimalPeriod S`. -/
theorem period_sds_prime_pow_of_leftCyclicShift_ne (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    {S : Fin (p ^ n) → ZMod p} (hS : IsSelfDualSequence p S)
    (hnp : leftCyclicShift (p ^ n) (p ^ (n - 1)) S ≠ S) :
    HasMinimalPeriod S := by
  apply period_sds_prime_pow p hn hS
  intro hrot; apply hnp
  have hp : p.Prime := Fact.out
  let L := p ^ (n - 1)
  have hpow : p * L = p ^ n := by dsimp [L]; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hn]
  have hiter : ∀ k : ℕ, wordRotate (p ^ n) (k * L) S = S := fun k ↦ by
    induction k with
    | zero => simp [wordRotate_zero]
    | succ k ih => rw [Nat.succ_mul, Nat.add_comm, wordRotate_add, ih]; exact hrot
  have hlt : L < p ^ n := by rw [← hpow]; exact lt_mul_of_one_lt_left (pow_pos hp.pos _) hp.one_lt
  rw [leftCyclicShift_eq_wordRotate, Nat.mod_eq_of_lt hlt,
    show p ^ n - L = (p - 1) * L by rw [← hpow, Nat.sub_one_mul]]
  exact hiter (p - 1)

/-- **Sharpness counterexample (`p = 3, n = 2`)**: the periodic length-`9` word `j ↦ (j : ZMod 3)`
satisfies `IsSelfDualSequence 3 S`, yet fails `HasMinimalPeriod S` because it has minimal period
`3 < 9`. -/
theorem exists_sds_prime_pow_subperiod :
    ∃ S : Fin (3 ^ 2) → ZMod 3, IsSelfDualSequence 3 S ∧ ¬ HasMinimalPeriod S := by
  obtain ⟨S, hS, hrot⟩ := exists_isSelfDualSequence_not_minimalPeriod_three_two
  exact ⟨S, hS, fun hmin ↦
    (hasMinimalPeriod_iff_wordRotate.mp hmin).2 3 (by decide) (by decide) hrot⟩

/-- The number of distinct canonical self-dual necklaces `Necklace.mk (sdsExtend p X)` of period
`p ^ n` over `ZMod p` (`p` prime, `1 ≤ n`) is `p ^ (p ^ (n - 1) - n)`. -/
theorem card_canonical_sds_prime_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Set.range (fun X : Fin (p ^ (n - 1)) → ZMod p ↦
      Necklace.mk (sdsExtend p X))) = p ^ (p ^ (n - 1) - n) :=
  card_canonicalSDSNecklaces_prime_pow p hn

/-- **Sharpness counterexample (`p = 3, n = 1`)**: when non-canonical step multipliers (`c = 2`)
are included alongside `c = 1`, there are `2 ≠ 3 ^ (3 ^ 0 - 1)` inequivalent ternary self-dual
necklaces of minimal period `3`, represented by `![0, 1, 2]` and `![0, 2, 1]`. -/
theorem card_all_sds_necklaces_three_one_eq_two :
    let twoNecklaces : Finset (Necklace (ZMod 3) 3) :=
      {Necklace.mk (![0, 1, 2] : Fin 3 → ZMod 3),
       Necklace.mk (![0, 2, 1] : Fin 3 → ZMod 3)}
    ({q : Necklace (ZMod 3) 3 |
        ∃ S : Fin 3 → ZMod 3,
          IsSelfDualSequence 3 S ∧ HasMinimalPeriod S ∧ Necklace.mk S = q} =
      (twoNecklaces : Set (Necklace (ZMod 3) 3))) ∧
      twoNecklaces.card = 2 ∧
      2 ≠ 3 ^ (3 ^ (1 - 1) - 1) := by
  intro twoNecklaces
  have hne :
      Necklace.mk (![0, 1, 2] : Fin 3 → ZMod 3) ≠
        Necklace.mk (![0, 2, 1] : Fin 3 → ZMod 3) := by
    intro heq
    rw [necklace_mk_eq_mk_iff_leftCyclicShift] at heq
    obtain ⟨k, hk⟩ := heq
    rw [← leftCyclicShift_mod 3 k] at hk
    have hr_lt : k % 3 < 3 := Nat.mod_lt k (by decide)
    generalize k % 3 = r at hk hr_lt
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · have h1 := congrFun hk 1; simp only [leftCyclicShift_apply] at h1; revert h1; decide
    · have h0 := congrFun hk 0; simp only [leftCyclicShift_apply] at h0; revert h0; decide
    · have h0 := congrFun hk 0; simp only [leftCyclicShift_apply] at h0; revert h0; decide
  refine ⟨?_, Finset.card_pair hne, by decide⟩
  ext q
  simp only [Set.mem_ofPred_eq, twoNecklaces, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨S, hS, -, rfl⟩
    obtain ⟨c, X, hc_ne, hdecomp⟩ :
        ∃ (c : ZMod 3) (X : Fin (3 ^ (1 - 1)) → ZMod 3),
          c ≠ 0 ∧
            Necklace.mk S =
              Necklace.mk (fun j : Fin (3 ^ 1) ↦
                X ⟨j.1 % 3 ^ (1 - 1), Nat.mod_lt _ (by decide)⟩ +
                  c * ((j.1 / 3 ^ (1 - 1) : ℕ) : ZMod 3)) := by
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have hnp : wordRotate (3 ^ 1) (3 ^ (1 - 1)) S ≠ S :=
        hasMinimalPeriod_of_isSelfDualSequence_prime 3 hS 1 (by decide) (by decide)
      obtain ⟨-, c, X, hc_ne, hdecomp⟩ :=
        hasMinimalPeriod_of_isSelfDualSequence_prime_pow 3 le_rfl hS hnp
      exact ⟨c, X, hc_ne, hdecomp⟩
    rw [hdecomp]
    have hidx0 : ∀ (j : Fin (3 ^ 1)) (hj : j.1 % 3 ^ (1 - 1) < 3 ^ (1 - 1)),
        X ⟨j.1 % 3 ^ (1 - 1), hj⟩ = X 0 :=
      fun _ _ ↦ congrArg X (Fin.ext (by omega))
    simp only [hidx0]
    have hcases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hcases c with rfl | rfl | rfl
    · exact False.elim (hc_ne rfl)
    · left
      rcases hcases (X 0) with hX0 | hX0 | hX0 <;> rw [hX0]
      · exact congrArg Necklace.mk (by ext j; fin_cases j <;> decide)
      · rw [← necklace_mk_leftCyclicShift 3 1 (![0, 1, 2] : Fin 3 → ZMod 3)]
        exact congrArg Necklace.mk
          (by ext j; simp only [leftCyclicShift_apply]; fin_cases j <;> decide)
      · rw [← necklace_mk_leftCyclicShift 3 2 (![0, 1, 2] : Fin 3 → ZMod 3)]
        exact congrArg Necklace.mk
          (by ext j; simp only [leftCyclicShift_apply]; fin_cases j <;> decide)
    · right
      rcases hcases (X 0) with hX0 | hX0 | hX0 <;> rw [hX0]
      · exact congrArg Necklace.mk (by ext j; fin_cases j <;> decide)
      · rw [← necklace_mk_leftCyclicShift 3 2 (![0, 2, 1] : Fin 3 → ZMod 3)]
        exact congrArg Necklace.mk
          (by ext j; simp only [leftCyclicShift_apply]; fin_cases j <;> decide)
      · rw [← necklace_mk_leftCyclicShift 3 1 (![0, 2, 1] : Fin 3 → ZMod 3)]
        exact congrArg Necklace.mk
          (by ext j; simp only [leftCyclicShift_apply]; fin_cases j <;> decide)
  · rintro (rfl | rfl)
    · have hsds1 : IsSelfDualSequence 3 (![0, 1, 2] : Fin 3 → ZMod 3) := by
        rw [isSelfDualSequence_iff_leftCyclicShift]
        exact ⟨1, by ext j; simp only [leftCyclicShift_apply]; fin_cases j <;> decide⟩
      exact ⟨![0, 1, 2], hsds1, @period_sds_prime 3 ⟨Nat.prime_three⟩ _ hsds1, rfl⟩
    · have hsds2 : IsSelfDualSequence 3 (![0, 2, 1] : Fin 3 → ZMod 3) := by
        rw [isSelfDualSequence_iff_leftCyclicShift]
        exact ⟨2, by ext j; simp only [leftCyclicShift_apply]; fin_cases j <;> decide⟩
      exact ⟨![0, 2, 1], hsds2, @period_sds_prime 3 ⟨Nat.prime_three⟩ _ hsds2, rfl⟩

/-- Ternary recursive self-dual sequence construction: for `1 ≤ n` and words
`Z, Y, X : Fin (3 ^ (n - 1)) → ZMod 3`, `[V, V + 1, V + 2]` with `V = (Z, Z + Y, Z + 2 Y + X)`
is a self-dual sequence of minimal cyclic period `3 * (3 * 3 ^ (n - 1)) = 3 ^ (n + 1)`. -/
theorem simple_recursive_sds_three {n : ℕ} (hn : 1 ≤ n)
    (Z Y X : Fin (3 ^ (n - 1)) → ZMod 3) :
    IsSelfDualSequence 3 (sdsPolyDiffLift 3 (3 ^ (n - 1)) Z (fun _ ↦ Y) X) ∧
      HasMinimalPeriod (sdsPolyDiffLift 3 (3 ^ (n - 1)) Z (fun _ ↦ Y) X) := by
  obtain ⟨h1, -, -⟩ := isSelfDualSequence_polyDiffLift_three hn
  obtain ⟨hsds, hrot⟩ := h1 Z Y X
  exact ⟨hsds, hasMinimalPeriod_iff_wordRotate.mpr
    ⟨Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (pow_pos (by decide) _)), hrot⟩⟩

/-- **Ternary recursive SDS bijection**: given `1 ≤ n` and any section `σ` choosing one seed word
representative `σ c : Fin (3 ^ (n - 1)) → ZMod 3` per canonical period-`3 ^ n` self-dual necklace,
`(Z, Y, c) ↦ Necklace.mk (sdsPolyDiffLift 3 (3 ^ (n - 1)) Z (fun _ ↦ Y) (σ c))` bijects
zero-initial words `Z`, words `Y`, and canonical period-`3 ^ n` SDS necklaces onto all canonical
period-`3 ^ (n + 1)` SDS necklaces. -/
theorem sds_recursive_three_bijection {n : ℕ} (hn : 1 ≤ n)
    (σ : Set.range (fun X : Fin (3 ^ (n - 1)) → ZMod 3 ↦ Necklace.mk (sdsExtend 3 X)) →
      (Fin (3 ^ (n - 1)) → ZMod 3))
    (hσ : ∀ c, Necklace.mk (sdsExtend 3 (σ c)) = c.1) :
    Function.Bijective
      (fun t : {Z : Fin (3 ^ (n - 1)) → ZMod 3 // Z ⟨0, pow_pos (by decide) _⟩ = 0} ×
          (Fin (3 ^ (n - 1)) → ZMod 3) ×
          Set.range (fun X : Fin (3 ^ (n - 1)) → ZMod 3 ↦ Necklace.mk (sdsExtend 3 X)) ↦
        (⟨Necklace.mk (sdsPolyDiffLift 3 (3 ^ (n - 1)) t.1.1 (fun _ ↦ t.2.1) (σ t.2.2)),
          ⟨polyDiffLift 3 (3 ^ (n - 1)) t.1.1 (fun _ ↦ t.2.1) (σ t.2.2),
            (congrArg Necklace.mk (sdsPolyDiffLift_def 3 _ _ _ _)).symm⟩⟩ :
          Set.range (fun W : Fin (3 * 3 ^ (n - 1)) → ZMod 3 ↦ Necklace.mk (sdsExtend 3 W)))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let eY : (Fin (3 ^ (n - 1)) → ZMod 3) ≃ (Fin (3 - 2) → Fin (3 ^ (n - 1)) → ZMod 3) :=
    { toFun := fun Y _ ↦ Y, invFun := fun F ↦ F 0
      left_inv := fun _ ↦ rfl, right_inv := fun F ↦ by ext i r; fin_cases i; rfl }
  exact (bijective_sdsPolyDiffLift_of_section 3 hn σ hσ).comp
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr eY (Equiv.refl _))).bijective

/-- **Sharpness counterexample (`p = 3, n = 1`)**: if two distinct representatives `X₁ ≠ X₂` of
the same canonical period-`3` self-dual necklace (`Necklace.mk (sdsExtend 3 X₁) =
Necklace.mk (sdsExtend 3 X₂)`) are used in `sdsPolyDiffLift`, distinct `Y₁ ≠ Y₂` with `Z 0 = 0`
can produce the same lifted period-`9` necklace. -/
theorem exists_sds_three_lift_same_necklace_ne_Y :
    ∃ (Z Y₁ Y₂ X₁ X₂ : Fin 1 → ZMod 3),
      Z 0 = 0 ∧ Y₁ ≠ Y₂ ∧ X₁ ≠ X₂ ∧
        Necklace.mk (sdsExtend 3 X₁) = Necklace.mk (sdsExtend 3 X₂) ∧
        Necklace.mk (sdsPolyDiffLift 3 1 Z (fun _ ↦ Y₁) X₁) =
          Necklace.mk (sdsPolyDiffLift 3 1 Z (fun _ ↦ Y₂) X₂) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨Z, Y₁, Y₂, X₁, X₂, hZ0, hY_ne, hneck⟩ :=
    exists_sdsPolyDiffLift_eq_necklace_ne_Y_three_one
  have hY0_ne : Y₁ 0 ≠ Y₂ 0 := fun heq ↦ hY_ne (by ext i r; fin_cases i; exact congrFun heq r)
  have hY1_eq : Y₁ = fun _ ↦ Y₁ 0 := by ext i r; fin_cases i; rfl
  have hY2_eq : Y₂ = fun _ ↦ Y₂ 0 := by ext i r; fin_cases i; rfl
  rw [hY1_eq, hY2_eq] at hneck
  have hX_ne : X₁ ≠ X₂ := fun hX ↦ by
    subst hX
    exact hY_ne (by
      rw [hY1_eq, hY2_eq]
      exact (sdsPolyDiffLift_inj_of_eq_rep 3 (n := 1) le_rfl hZ0 hZ0 hneck).2)
  exact ⟨Z, Y₁ 0, Y₂ 0, X₁, X₂, hZ0, hY0_ne, hX_ne,
    (necklace_sdsExtend_three_one_eq _).trans (necklace_sdsExtend_three_one_eq _).symm, hneck⟩

/-- **General prime recursive SDS bijection**: given a prime `p`, `1 ≤ n`, and any section `σ`
selecting one representative `σ c : Fin (p ^ (n - 1)) → ZMod p` per canonical period-`p ^ n`
self-dual necklace, `(Z, Y, c) ↦ Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) Z Y (σ c))` is a
bijection from zero-initial words `Z`, `(p - 2)`-tuples `Y`, and canonical period-`p ^ n` SDS
necklaces onto all canonical period-`p ^ (n + 1)` SDS necklaces. -/
theorem sds_recursive_prime_bijection (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (σ : Set.range (fun X : Fin (p ^ (n - 1)) → ZMod p ↦ Necklace.mk (sdsExtend p X)) →
      (Fin (p ^ (n - 1)) → ZMod p))
    (hσ : ∀ c, Necklace.mk (sdsExtend p (σ c)) = c.1) :
    Function.Bijective
      (fun t : {Z : Fin (p ^ (n - 1)) → ZMod p //
          Z ⟨0, pow_pos (Fact.out : p.Prime).pos _⟩ = 0} ×
          (Fin (p - 2) → Fin (p ^ (n - 1)) → ZMod p) ×
          Set.range (fun X : Fin (p ^ (n - 1)) → ZMod p ↦ Necklace.mk (sdsExtend p X)) ↦
        (⟨Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) t.1.1 t.2.1 (σ t.2.2)),
          ⟨polyDiffLift p (p ^ (n - 1)) t.1.1 t.2.1 (σ t.2.2),
            (congrArg Necklace.mk (sdsPolyDiffLift_def p _ _ _ _)).symm⟩⟩ :
          Set.range (fun W : Fin (p * p ^ (n - 1)) → ZMod p ↦ Necklace.mk (sdsExtend p W)))) :=
  bijective_sdsPolyDiffLift_of_section p hn σ hσ

/-- Three-part general prime polynomial-difference lifting theorem over `ZMod p` (`p` prime,
`1 ≤ n`): self-duality and minimal period `p ^ (n + 1)`, necklace projection onto `X` with
uniqueness of `(Z, Y)` for fixed `X`, and surjectivity onto all canonical period-`p ^ (n + 1)`
self-dual necklaces. -/
theorem sds_recursive_prime (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    (∀ (Z : Fin (p ^ (n - 1)) → ZMod p) (Y : Fin (p - 2) → Fin (p ^ (n - 1)) → ZMod p)
        (X : Fin (p ^ (n - 1)) → ZMod p),
      IsSelfDualSequence p (sdsPolyDiffLift p (p ^ (n - 1)) Z Y X) ∧
        HasMinimalPeriod (sdsPolyDiffLift p (p ^ (n - 1)) Z Y X)) ∧
    (∀ {Z₁ Z₂ : Fin (p ^ (n - 1)) → ZMod p} {Y₁ Y₂ : Fin (p - 2) → Fin (p ^ (n - 1)) → ZMod p}
        {X₁ X₂ : Fin (p ^ (n - 1)) → ZMod p},
      Z₁ ⟨0, pow_pos (Fact.out : p.Prime).pos _⟩ = 0 →
      Z₂ ⟨0, pow_pos (Fact.out : p.Prime).pos _⟩ = 0 →
      Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) Z₁ Y₁ X₁) =
        Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) Z₂ Y₂ X₂) →
      Necklace.mk (sdsExtend p X₁) = Necklace.mk (sdsExtend p X₂) ∧
        (X₁ = X₂ → Z₁ = Z₂ ∧ Y₁ = Y₂)) ∧
    (∀ W : Fin (p * p ^ (n - 1)) → ZMod p,
      ∃ (Z : Fin (p ^ (n - 1)) → ZMod p) (Y : Fin (p - 2) → Fin (p ^ (n - 1)) → ZMod p)
        (X : Fin (p ^ (n - 1)) → ZMod p),
        Z ⟨0, pow_pos (Fact.out : p.Prime).pos _⟩ = 0 ∧
          Necklace.mk (sdsPolyDiffLift p (p ^ (n - 1)) Z Y X) =
            Necklace.mk (sdsExtend p W)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨h1, h2, h3⟩ := isSelfDualSequence_polyDiffLift p hn
  refine ⟨fun Z Y X ↦ ⟨(h1 Z Y X).1, ?_⟩, h2, h3⟩
  rw [hasMinimalPeriod_iff_wordRotate]
  exact ⟨Nat.mul_pos hp.pos (Nat.mul_pos hp.pos (pow_pos hp.pos _)), (h1 Z Y X).2⟩

end SelfDualSequences

/-! ### Section 3.3: Initial Arrangements, Properties `(P1)` & `(P2)`, and Seed Interface -/

section InitialArrangementsAndSeeds

/-- Length-`p ^ t` canonical self-dual extension of a seed word `X : Fin (p ^ (t - 1)) → ZMod p`,
defined directly on `Fin (p ^ t)` without intermediate `Fin.cast` coercions. -/
def sdsOfWord (p t : ℕ) (X : Fin (p ^ (t - 1)) → ZMod p) : Fin (p ^ t) → ZMod p :=
  fun j ↦
    if h : 0 < p ^ (t - 1) then
      X ⟨j.1 % p ^ (t - 1), Nat.mod_lt _ h⟩ + ((j.1 / p ^ (t - 1) : ℕ) : ZMod p)
    else 0

/-- Defining equation for `sdsOfWord`. -/
theorem sdsOfWord_def (p t : ℕ) (X : Fin (p ^ (t - 1)) → ZMod p) :
    sdsOfWord p t X = fun j ↦
      if h : 0 < p ^ (t - 1) then
        X ⟨j.1 % p ^ (t - 1), Nat.mod_lt _ h⟩ + ((j.1 / p ^ (t - 1) : ℕ) : ZMod p)
      else 0 := by rfl

/-- Coordinate evaluation of `sdsOfWord`. -/
@[simp, grind =]
theorem sdsOfWord_apply (p t : ℕ) (X : Fin (p ^ (t - 1)) → ZMod p) (j : Fin (p ^ t)) :
    sdsOfWord p t X j =
      if h : 0 < p ^ (t - 1) then
        X ⟨j.1 % p ^ (t - 1), Nat.mod_lt _ h⟩ + ((j.1 / p ^ (t - 1) : ℕ) : ZMod p)
      else 0 := by rfl

/-- Coordinate evaluation of `sdsOfWord` when `0 < p`. -/
theorem sdsOfWord_apply_of_pos {p t : ℕ} (hp : 0 < p) (X : Fin (p ^ (t - 1)) → ZMod p)
    (j : Fin (p ^ t)) :
    sdsOfWord p t X j =
      X ⟨j.1 % p ^ (t - 1), Nat.mod_lt _ (pow_pos hp _)⟩ +
        ((j.1 / p ^ (t - 1) : ℕ) : ZMod p) := by
  simp [sdsOfWord_apply, pow_pos hp (t - 1)]

/-- Agreement between `sdsOfWord p t X` and `sdsExtend p X` along `p * p ^ (t - 1) = p ^ t` for
`1 ≤ t`. -/
theorem sdsOfWord_cast_eq_sdsExtend {p t : ℕ} (ht : 1 ≤ t) (X : Fin (p ^ (t - 1)) → ZMod p)
    (j : Fin (p * p ^ (t - 1))) :
    sdsOfWord p t X (Fin.cast (by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]) j) =
      sdsExtend p X j := by
  simp [sdsOfWord_apply, sdsExtend_apply]

/-- Agreement between `sdsExtend p X` and `sdsOfWord p t X` along `p ^ t = p * p ^ (t - 1)` for
`1 ≤ t`. -/
theorem sdsExtend_cast_eq_sdsOfWord {p t : ℕ} (ht : 1 ≤ t) (X : Fin (p ^ (t - 1)) → ZMod p)
    (j : Fin (p ^ t)) :
    sdsExtend p X (Fin.cast (by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]) j) =
      sdsOfWord p t X j := by
  simp [sdsOfWord_apply, sdsExtend_apply]

private lemma necklace_mk_cast_eq_iff {α : Type*} {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    (u v : Fin N₁ → α) :
    Necklace.mk (fun j : Fin N₂ ↦ u (Fin.cast hN.symm j)) =
        Necklace.mk (fun j : Fin N₂ ↦ v (Fin.cast hN.symm j)) ↔
      Necklace.mk u = Necklace.mk v := by
  subst hN; rfl

private lemma hasMinimalPeriod_cast_iff {α : Type*} {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    (v : Fin N₁ → α) :
    HasMinimalPeriod (fun j : Fin N₂ ↦ v (Fin.cast hN.symm j)) ↔ HasMinimalPeriod v := by
  subst hN; rfl

private lemma hammingDist_cast_eq {α : Type*} [DecidableEq α] {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    (u v : Fin N₁ → α) :
    hammingDist (fun j : Fin N₂ ↦ u (Fin.cast hN.symm j))
        (fun j : Fin N₂ ↦ v (Fin.cast hN.symm j)) =
      hammingDist u v := by
  subst hN; rfl

private lemma isSelfDualSequence_cast_iff {m N₁ N₂ : ℕ} (hN : N₁ = N₂)
    (v : Fin N₁ → ZMod m) :
    IsSelfDualSequence m (fun j : Fin N₂ ↦ v (Fin.cast hN.symm j)) ↔ IsSelfDualSequence m v := by
  subst hN; rfl

/-- For `1 ≤ t`, `sdsOfWord p t X` is a self-dual sequence over `ZMod p`. -/
theorem isSelfDualSequence_sdsOfWord {p t : ℕ} (ht : 1 ≤ t) (X : Fin (p ^ (t - 1)) → ZMod p) :
    IsSelfDualSequence p (sdsOfWord p t X) := by
  have hpow : p * p ^ (t - 1) = p ^ t := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
  have heq : sdsOfWord p t X = fun j ↦ sdsExtend p X (Fin.cast hpow.symm j) := by
    ext j; exact (sdsExtend_cast_eq_sdsOfWord ht X j).symm
  rw [heq, isSelfDualSequence_cast_iff hpow]
  exact isSelfDualSequence_sdsExtend p X

/-- Shifting `sdsOfWord p t X` (`0 < p`, `1 ≤ t`) left by `p ^ (t - 1)` steps adds `1`. -/
theorem leftCyclicShift_sdsOfWord {p t : ℕ} (hp : 0 < p) (ht : 1 ≤ t)
    (X : Fin (p ^ (t - 1)) → ZMod p) :
    leftCyclicShift (p ^ t) (p ^ (t - 1)) (sdsOfWord p t X) =
      fun j ↦ sdsOfWord p t X j + 1 := by
  have hpow : p * p ^ (t - 1) = p ^ t := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
  have hshift := leftCyclicShift_sdsExtend hp (pow_pos hp (t - 1)) X
  ext j
  have hj := congrFun hshift (Fin.cast hpow.symm j)
  rw [leftCyclicShift_apply] at hj ⊢
  rw [sdsExtend_cast_eq_sdsOfWord ht] at hj
  simp only [Fin.val_cast] at hj
  have hidx : (⟨(j.1 + p ^ (t - 1)) % (p * p ^ (t - 1)),
        Nat.mod_lt _ (Nat.mul_pos hp (pow_pos hp _))⟩ : Fin (p * p ^ (t - 1))) =
      Fin.cast hpow.symm ⟨(j.1 + p ^ (t - 1)) % p ^ t, Nat.mod_lt _ (pow_pos hp t)⟩ :=
    Fin.ext (by simp [hpow])
  rw [hidx, sdsExtend_cast_eq_sdsOfWord ht] at hj
  exact hj

/-- Over a prime field `ZMod p` (`1 ≤ t`), `sdsOfWord p t X` has minimal cyclic period `p ^ t`. -/
theorem hasMinimalPeriod_sdsOfWord (p : ℕ) [Fact p.Prime] {t : ℕ} (ht : 1 ≤ t)
    (X : Fin (p ^ (t - 1)) → ZMod p) :
    HasMinimalPeriod (sdsOfWord p t X) := by
  have hpow : p * p ^ (t - 1) = p ^ t := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
  have heq : sdsOfWord p t X = fun j ↦ sdsExtend p X (Fin.cast hpow.symm j) := by
    ext j; exact (sdsExtend_cast_eq_sdsOfWord ht X j).symm
  rw [heq, hasMinimalPeriod_cast_iff hpow]
  exact period_sdsExtend_prime_pow p ht X

/-- When `0 < p` and `1 ≤ t`, `sdsOfWord p t` is injective. -/
theorem sdsOfWord_injective {p t : ℕ} (hp : 0 < p) (ht : 1 ≤ t) :
    Function.Injective (sdsOfWord p t) := by
  intro X₁ X₂ h
  apply sdsExtend_injective hp
  ext j
  rw [← sdsOfWord_cast_eq_sdsExtend ht, h, sdsOfWord_cast_eq_sdsExtend ht]

/-- Necklace equality of `sdsOfWord p t` (`1 ≤ t`) coincides with necklace equality of
`sdsExtend p`. -/
theorem necklace_sdsOfWord_eq_iff {p t : ℕ} (ht : 1 ≤ t)
    {X₁ X₂ : Fin (p ^ (t - 1)) → ZMod p} :
    Necklace.mk (sdsOfWord p t X₁) = Necklace.mk (sdsOfWord p t X₂) ↔
      Necklace.mk (sdsExtend p X₁) = Necklace.mk (sdsExtend p X₂) := by
  have hpow : p * p ^ (t - 1) = p ^ t := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
  have heq1 : sdsOfWord p t X₁ = fun j ↦ sdsExtend p X₁ (Fin.cast hpow.symm j) := by
    ext j; exact (sdsExtend_cast_eq_sdsOfWord ht X₁ j).symm
  have heq2 : sdsOfWord p t X₂ = fun j ↦ sdsExtend p X₂ (Fin.cast hpow.symm j) := by
    ext j; exact (sdsExtend_cast_eq_sdsOfWord ht X₂ j).symm
  rw [heq1, heq2, necklace_mk_cast_eq_iff hpow]

/-- Two words `sdsOfWord p t X₁` and `sdsOfWord p t X₂` (`0 < p`) differ at coordinate `j` if and
only if `X₁` and `X₂` differ at `j.1 % p ^ (t - 1)`. -/
theorem sdsOfWord_ne_iff {p t : ℕ} (hp : 0 < p) {X₁ X₂ : Fin (p ^ (t - 1)) → ZMod p}
    (j : Fin (p ^ t)) :
    sdsOfWord p t X₁ j ≠ sdsOfWord p t X₂ j ↔
      X₁ ⟨j.1 % p ^ (t - 1), Nat.mod_lt _ (pow_pos hp _)⟩ ≠
        X₂ ⟨j.1 % p ^ (t - 1), Nat.mod_lt _ (pow_pos hp _)⟩ := by
  rw [sdsOfWord_apply_of_pos hp, sdsOfWord_apply_of_pos hp, ne_eq, add_left_inj]

/-- For `0 < p` and `1 ≤ t`, `hammingDist (sdsOfWord p t X₁) (sdsOfWord p t X₂) =
p * hammingDist X₁ X₂`. -/
theorem hammingDist_sdsOfWord {p t : ℕ} (hp : 0 < p) (ht : 1 ≤ t)
    (X₁ X₂ : Fin (p ^ (t - 1)) → ZMod p) :
    hammingDist (sdsOfWord p t X₁) (sdsOfWord p t X₂) = p * hammingDist X₁ X₂ := by
  have hpow : p * p ^ (t - 1) = p ^ t := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
  have heq1 : sdsOfWord p t X₁ = fun j ↦ sdsExtend p X₁ (Fin.cast hpow.symm j) := by
    ext j; exact (sdsExtend_cast_eq_sdsOfWord ht X₁ j).symm
  have heq2 : sdsOfWord p t X₂ = fun j ↦ sdsExtend p X₂ (Fin.cast hpow.symm j) := by
    ext j; exact (sdsExtend_cast_eq_sdsOfWord ht X₂ j).symm
  rw [heq1, heq2, hammingDist_cast_eq hpow, hammingDist_sdsExtend (pow_pos hp _) X₁ X₂]

/-- The number of distinct canonical self-dual necklaces `Necklace.mk (sdsOfWord p t X)` of period
`p ^ t` (`p` prime, `1 ≤ t`) is `p ^ (p ^ (t - 1) - t)`. -/
theorem card_canonical_sdsOfWord_prime_pow (p : ℕ) [Fact p.Prime] {t : ℕ} (ht : 1 ≤ t) :
    Fintype.card (Set.range (fun X : Fin (p ^ (t - 1)) → ZMod p ↦
      Necklace.mk (sdsOfWord p t X))) = p ^ (p ^ (t - 1) - t) := by
  let e : Set.range (fun X : Fin (p ^ (t - 1)) → ZMod p ↦ Necklace.mk (sdsOfWord p t X)) ≃
      Set.range (fun X : Fin (p ^ (t - 1)) → ZMod p ↦ Necklace.mk (sdsExtend p X)) := by
    refine Equiv.ofBijective
      (fun c ↦ ⟨Necklace.mk (sdsExtend p (Classical.choose c.2)), ⟨_, rfl⟩⟩) ⟨?_, ?_⟩
    · intro c₁ c₂ heq
      have hX : Necklace.mk (sdsExtend p (Classical.choose c₁.2)) =
          Necklace.mk (sdsExtend p (Classical.choose c₂.2)) := congrArg Subtype.val heq
      have hW := (necklace_sdsOfWord_eq_iff ht).mpr hX
      have hc1 : Necklace.mk (sdsOfWord p t (Classical.choose c₁.2)) = c₁.1 :=
        Classical.choose_spec c₁.2
      have hc2 : Necklace.mk (sdsOfWord p t (Classical.choose c₂.2)) = c₂.1 :=
        Classical.choose_spec c₂.2
      exact Subtype.ext (hc1.symm.trans (hW.trans hc2))
    · rintro ⟨_, ⟨X, rfl⟩⟩
      let c : Set.range (fun Y : Fin (p ^ (t - 1)) → ZMod p ↦ Necklace.mk (sdsOfWord p t Y)) :=
        ⟨Necklace.mk (sdsOfWord p t X), ⟨X, rfl⟩⟩
      have hc : Necklace.mk (sdsOfWord p t (Classical.choose c.2)) =
          Necklace.mk (sdsOfWord p t X) := Classical.choose_spec c.2
      exact ⟨c, Subtype.ext ((necklace_sdsOfWord_eq_iff ht).mp hc)⟩
  rw [Fintype.card_congr e, card_canonicalSDSNecklaces_prime_pow p ht]

/-- An **initial arrangement** of `r` canonical `m`-ary self-dual sequences of minimal period
`m * n` over `ZMod m`: consecutive sequences differ in `m` coordinates, and some shift `ℓ` coprime
to `m * n` places `leftCyclicShift (m * n) ℓ (S 0)` at Hamming distance `m` from `S (r - 1)`. -/
def IsInitialSDSArrangement (m n r : ℕ) (S : Fin r → Fin (m * n) → ZMod m) : Prop :=
  1 < m ∧ 0 < n ∧ ∃ hr : 0 < r,
    (∀ i : Fin r, ∃ X : Fin n → ZMod m, S i = sdsExtend m X) ∧
    (∀ i : Fin r, HasMinimalPeriod (S i)) ∧
    Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)) ∧
    (∀ (i : ℕ) (hi : i + 1 < r),
      hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = m) ∧
    ∃ ℓ : ℕ, Nat.Coprime ℓ (m * n) ∧
      hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
        (leftCyclicShift (m * n) ℓ (S ⟨0, hr⟩)) = m

/-- Defining equation for `IsInitialSDSArrangement`. -/
theorem isInitialSDSArrangement_def (m n r : ℕ) (S : Fin r → Fin (m * n) → ZMod m) :
    IsInitialSDSArrangement m n r S =
      (1 < m ∧ 0 < n ∧ ∃ hr : 0 < r,
        (∀ i : Fin r, ∃ X : Fin n → ZMod m, S i = sdsExtend m X) ∧
        (∀ i : Fin r, HasMinimalPeriod (S i)) ∧
        Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)) ∧
        (∀ (i : ℕ) (hi : i + 1 < r),
          hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = m) ∧
        ∃ ℓ : ℕ, Nat.Coprime ℓ (m * n) ∧
          hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
            (leftCyclicShift (m * n) ℓ (S ⟨0, hr⟩)) = m) := by rfl

/-- Unfolding equivalence for `IsInitialSDSArrangement`. -/
@[simp, grind =]
theorem isInitialSDSArrangement_iff {m n r : ℕ} {S : Fin r → Fin (m * n) → ZMod m} :
    IsInitialSDSArrangement m n r S ↔
      1 < m ∧ 0 < n ∧ ∃ hr : 0 < r,
        (∀ i : Fin r, ∃ X : Fin n → ZMod m, S i = sdsExtend m X) ∧
        (∀ i : Fin r, HasMinimalPeriod (S i)) ∧
        Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)) ∧
        (∀ (i : ℕ) (hi : i + 1 < r),
          hammingDist (S ⟨i, Nat.lt_of_succ_lt hi⟩) (S ⟨i + 1, hi⟩) = m) ∧
        ∃ ℓ : ℕ, Nat.Coprime ℓ (m * n) ∧
          hammingDist (S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)
            (leftCyclicShift (m * n) ℓ (S ⟨0, hr⟩)) = m := by rfl

/-- Every `IsInitialSDSArrangement m n r S` yields a length-`n`, period-`(m * n * r)` single-track
Gray code over `ZMod m`. -/
theorem IsInitialSDSArrangement.exists_stgc {m n r : ℕ} {S : Fin r → Fin (m * n) → ZMod m}
    (h : IsInitialSDSArrangement m n r S) :
    ∃ W : Fin (m * n * r) → Fin n → ZMod m, IsSingleTrackGrayCode W := by
  rw [isInitialSDSArrangement_iff] at h
  rcases h with ⟨hm, hn, hr, hcan, hper, hineq, hadj, ℓ, hcop, hwrap⟩
  exact ⟨selfDualBlockTable S ℓ,
    self_dual_stgc_nonbinary_canonical hm hn hr hcan hper hineq hadj hcop hwrap⟩

private lemma isFullPeriodSingleTrackGrayCode_cast_period {α : Type*} [Fintype α] {P₁ P₂ n : ℕ}
    (hP : P₁ = P₂) {W : Fin P₁ → Fin n → α} (hW : IsFullPeriodSingleTrackGrayCode W) :
    IsFullPeriodSingleTrackGrayCode (fun idx : Fin P₂ ↦ W (Fin.cast hP.symm idx)) := by
  subst hP; exact hW

/-- When `m * n * r = m ^ n`, every `IsInitialSDSArrangement m n r S` yields a full-period
single-track Gray code of length `n` and period `m * n * r` (and reindexed period `m ^ n`). -/
theorem IsInitialSDSArrangement.exists_fullPeriod_stgc {m n r : ℕ} [NeZero m]
    {S : Fin r → Fin (m * n) → ZMod m} (h : IsInitialSDSArrangement m n r S)
    (hcard : m * n * r = m ^ n) :
    (∃ W : Fin (m * n * r) → Fin n → ZMod m, IsFullPeriodSingleTrackGrayCode W) ∧
      (∃ W : Fin (m ^ n) → Fin n → ZMod m, IsFullPeriodSingleTrackGrayCode W) := by
  rw [isInitialSDSArrangement_iff] at h
  rcases h with ⟨hm, hn, hr, hcan, hper, hineq, hadj, ℓ, hcop, hwrap⟩
  have hstep : ∀ i : Fin r, leftCyclicShift (m * n) n (S i) = fun j ↦ S i j + 1 := by
    intro i; obtain ⟨X, hX⟩ := hcan i
    rw [hX, leftCyclicShift_sdsExtend (by omega) hn X]
  have hfull : IsFullPeriodSingleTrackGrayCode (selfDualBlockTable S ℓ) :=
    self_dual_stgc_nonbinary_fullPeriod hm hn hr hstep hper hineq hadj hcop hwrap hcard
  exact ⟨⟨selfDualBlockTable S ℓ, hfull⟩,
    ⟨fun idx ↦ selfDualBlockTable S ℓ (Fin.cast hcard.symm idx),
      isFullPeriodSingleTrackGrayCode_cast_period hcard hfull⟩⟩

/-- **Property `(P1)`**: `0 < r` and for every cyclically consecutive pair
`(S i, S ((i + 1) % r))` (`0 ≤ i < r`), there is a residue `k < p ^ (t - 1)` such that the two
sequences differ precisely at the `p` positions `idx` satisfying `idx % p ^ (t - 1) = k`. -/
def SatisfiesPropertyP1 (p t r : ℕ) (S : Fin r → Fin (p ^ t) → ZMod p) : Prop :=
  0 < r ∧ ∀ i : Fin r, ∃ k < p ^ (t - 1), ∀ idx : Fin (p ^ t),
    (S i idx ≠ S ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ idx ↔
      idx.1 % p ^ (t - 1) = k)

/-- Defining equation for `SatisfiesPropertyP1`. -/
theorem satisfiesPropertyP1_def (p t r : ℕ) (S : Fin r → Fin (p ^ t) → ZMod p) :
    SatisfiesPropertyP1 p t r S =
      (0 < r ∧ ∀ i : Fin r, ∃ k < p ^ (t - 1), ∀ idx : Fin (p ^ t),
        (S i idx ≠ S ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ idx ↔
          idx.1 % p ^ (t - 1) = k)) := by rfl

/-- Unfolding equivalence for `SatisfiesPropertyP1`. -/
@[simp, grind =]
theorem satisfiesPropertyP1_iff {p t r : ℕ} {S : Fin r → Fin (p ^ t) → ZMod p} :
    SatisfiesPropertyP1 p t r S ↔
      0 < r ∧ ∀ i : Fin r, ∃ k < p ^ (t - 1), ∀ idx : Fin (p ^ t),
        (S i idx ≠ S ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ idx ↔
          idx.1 % p ^ (t - 1) = k) := by rfl

/-- Under `1 ≤ t`, `SatisfiesPropertyP1 p t r S` implies every cyclically adjacent pair
`(S i, S ((i + 1) % r))` has Hamming distance `p`. -/
theorem SatisfiesPropertyP1.hammingDist_eq {p t r : ℕ} (ht : 1 ≤ t)
    {S : Fin r → Fin (p ^ t) → ZMod p} (hP1 : SatisfiesPropertyP1 p t r S) (i : Fin r) :
    hammingDist (S i) (S ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) = p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hpow0 : 0 ^ t = 0 := zero_pow (by omega)
    change (Finset.univ.filter (fun idx : Fin (0 ^ t) ↦ _)).card = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro idx _; exact Fin.elim0 (Fin.cast hpow0 idx)
  · obtain ⟨k, hk_lt, hiff⟩ := (satisfiesPropertyP1_iff.mp hP1).2 i
    let L := p ^ (t - 1)
    have hL : 0 < L := pow_pos hp _
    have hpow : p * L = p ^ t := by dsimp [L]; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ht]
    change (Finset.univ.filter (fun idx : Fin (p ^ t) ↦
      S i idx ≠ S ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ idx)).card = p
    conv_rhs => rw [show p = (Finset.univ : Finset (Fin p)).card by simp]
    symm
    refine Finset.card_bij (fun q _ ↦ ⟨q.1 * L + k, by
      calc q.1 * L + k < (q.1 + 1) * L := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hk_lt _
        _ ≤ p * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt q.2)
        _ = p ^ t := hpow⟩) ?_ ?_ ?_
    · intro q _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hk_lt]
    · intro q₁ _ q₂ _ heq
      have hval : q₁.1 * L + k = q₂.1 * L + k := congrArg Fin.val heq
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hL (Nat.add_right_cancel hval))
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff] at hidx
      let q : Fin p := ⟨idx.1 / L, (Nat.div_lt_iff_lt_mul hL).mpr (hpow.symm ▸ idx.2)⟩
      refine ⟨q, Finset.mem_univ q, Fin.ext ?_⟩
      dsimp only [q]
      have hdiv := Nat.div_add_mod idx.1 L
      rw [hidx, mul_comm] at hdiv
      exact hdiv

/-- For canonical self-dual words `S i = sdsOfWord p t (X i)` (`0 < p`, `1 ≤ t`),
`SatisfiesPropertyP1` holds if and only if `0 < r` and every cyclically consecutive pair of seed
words `(X i, X (i + 1))` has Hamming distance `1`. -/
theorem satisfiesPropertyP1_sdsOfWord_iff {p t r : ℕ} (hp : 0 < p) (ht : 1 ≤ t)
    (X : Fin r → Fin (p ^ (t - 1)) → ZMod p) :
    SatisfiesPropertyP1 p t r (fun i ↦ sdsOfWord p t (X i)) ↔
      0 < r ∧ ∀ i : Fin r,
        hammingDist (X i) (X ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) = 1 := by
  rw [satisfiesPropertyP1_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  set i' : Fin r := ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩
  let L := p ^ (t - 1)
  have hL : 0 < L := pow_pos hp _
  have hL_le : L ≤ p ^ t := Nat.pow_le_pow_right hp (by omega)
  constructor
  · rintro ⟨k, hk_lt, hiff⟩
    have hc_iff : ∀ c : Fin L, X i c ≠ X i' c ↔ c = ⟨k, hk_lt⟩ := by
      intro c
      have hidx := hiff ⟨c.1, lt_of_lt_of_le c.2 hL_le⟩
      rw [sdsOfWord_ne_iff hp] at hidx
      have hc_mod : (⟨c.1 % L, Nat.mod_lt _ hL⟩ : Fin L) = c := Fin.ext (Nat.mod_eq_of_lt c.2)
      rw [hc_mod, Nat.mod_eq_of_lt c.2] at hidx
      exact hidx.trans ⟨fun h ↦ Fin.ext h, congrArg Fin.val⟩
    change (Finset.univ.filter (fun c : Fin L ↦ X i c ≠ X i' c)).card = 1
    rw [show Finset.univ.filter (fun c : Fin L ↦ X i c ≠ X i' c) = {⟨k, hk_lt⟩} by
      ext c; simp [hc_iff]]
    simp
  · intro hdist
    change (Finset.univ.filter (fun c : Fin L ↦ X i c ≠ X i' c)).card = 1 at hdist
    obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hdist
    refine ⟨c₀.1, c₀.2, fun idx ↦ ?_⟩
    rw [sdsOfWord_ne_iff hp]
    have hmem : ∀ c : Fin L, X i c ≠ X i' c ↔ c = c₀ := fun c ↦ by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
        Finset.ext_iff.mp hc₀ c
    rw [hmem ⟨idx.1 % L, Nat.mod_lt _ hL⟩]
    exact ⟨congrArg Fin.val, fun h ↦ Fin.ext h⟩

/-- First coordinate `k : Fin N` where `u, v : Fin N → ZMod p` differ, or `none` if `u = v`. -/
def firstDiffPos {N p : ℕ} (u v : Fin N → ZMod p) : Option (Fin N) :=
  if h : ∃ k : Fin N, u k ≠ v k then some (Fin.find (fun k ↦ u k ≠ v k) h) else none

/-- Defining equation for `firstDiffPos`. -/
theorem firstDiffPos_def {N p : ℕ} (u v : Fin N → ZMod p) :
    firstDiffPos u v =
      if h : ∃ k : Fin N, u k ≠ v k then some (Fin.find (fun k ↦ u k ≠ v k) h) else none := by rfl

/-- `firstDiffPos u v = none` if and only if `u = v`. -/
@[simp]
theorem firstDiffPos_eq_none_iff {N p : ℕ} {u v : Fin N → ZMod p} :
    firstDiffPos u v = none ↔ u = v := by
  rw [firstDiffPos_def]
  split_ifs with h
  · simp only [false_iff]
    rintro rfl; obtain ⟨k, hk⟩ := h; exact hk rfl
  · simp only [true_iff]
    ext k; by_contra hk; exact h ⟨k, hk⟩

/-- `firstDiffPos u v = some k` if and only if `u k ≠ v k` and `u j = v j` for all `j < k`. -/
@[simp]
theorem firstDiffPos_eq_some_iff {N p : ℕ} {u v : Fin N → ZMod p} {k : Fin N} :
    firstDiffPos u v = some k ↔ u k ≠ v k ∧ ∀ j : Fin N, j < k → u j = v j := by
  rw [firstDiffPos_def]
  split_ifs with h
  · simp only [Option.some.injEq, Fin.find_eq_iff, not_ne_iff]
  · simp only [false_iff]
    rintro ⟨hk, -⟩; exact h ⟨k, hk⟩

/-- If `hammingDist u v = 1` and `u k ≠ v k`, then `firstDiffPos u v = some k`. -/
theorem firstDiffPos_eq_some_of_hammingDist_eq_one {N p : ℕ} {u v : Fin N → ZMod p} {k : Fin N}
    (hdist : hammingDist u v = 1) (hk : u k ≠ v k) :
    firstDiffPos u v = some k := by
  rw [firstDiffPos_eq_some_iff]
  refine ⟨hk, fun j hj ↦ ?_⟩
  by_contra hne
  change (Finset.univ.filter (fun c : Fin N ↦ u c ≠ v c)).card = 1 at hdist
  obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hdist
  have hk_eq : k = c₀ :=
    Finset.mem_singleton.mp (hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  have hj_eq : j = c₀ :=
    Finset.mem_singleton.mp (hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  exact hj.ne (hj_eq.trans hk_eq.symm)

/-- The set `𝒟_{p^t}` of first-difference positions `diff(S_i, S_{(i + 1) mod r})` across
`i : Fin r`. -/
def diffPosSet (p t r : ℕ) (S : Fin r → Fin (p ^ t) → ZMod p) : Set ℕ :=
  {k : ℕ | ∃ (i : Fin r) (hk : k < p ^ t),
    S i ⟨k, hk⟩ ≠ S ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ ⟨k, hk⟩ ∧
    ∀ (j : ℕ) (hj : j < k),
      S i ⟨j, Nat.lt_trans hj hk⟩ =
        S ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ ⟨j, Nat.lt_trans hj hk⟩}

/-- Defining equation for `diffPosSet`. -/
theorem diffPosSet_def (p t r : ℕ) (S : Fin r → Fin (p ^ t) → ZMod p) :
    diffPosSet p t r S =
      {k : ℕ | ∃ (i : Fin r) (hk : k < p ^ t),
        S i ⟨k, hk⟩ ≠ S ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ ⟨k, hk⟩ ∧
        ∀ (j : ℕ) (hj : j < k),
          S i ⟨j, Nat.lt_trans hj hk⟩ =
            S ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ ⟨j, Nat.lt_trans hj hk⟩} := by
  rfl

/-- Membership characterization for `diffPosSet`. -/
@[simp, grind =]
theorem mem_diffPosSet_iff {p t r : ℕ} {S : Fin r → Fin (p ^ t) → ZMod p} {k : ℕ} :
    k ∈ diffPosSet p t r S ↔
      ∃ (i : Fin r) (hk : k < p ^ t),
        S i ⟨k, hk⟩ ≠ S ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ ⟨k, hk⟩ ∧
        ∀ (j : ℕ) (hj : j < k),
          S i ⟨j, Nat.lt_trans hj hk⟩ =
            S ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ ⟨j, Nat.lt_trans hj hk⟩ := by
  rfl

/-- Equivalence between `diffPosSet` membership and `firstDiffPos`. -/
theorem mem_diffPosSet_iff_firstDiffPos {p t r : ℕ} {S : Fin r → Fin (p ^ t) → ZMod p} {k : ℕ} :
    k ∈ diffPosSet p t r S ↔
      ∃ (i : Fin r) (idx : Fin (p ^ t)),
        idx.1 = k ∧
          firstDiffPos (S i) (S ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) =
            some idx := by
  rw [mem_diffPosSet_iff]
  constructor
  · rintro ⟨i, hk, hne, hmin⟩
    refine ⟨i, ⟨k, hk⟩, rfl, firstDiffPos_eq_some_iff.mpr ⟨hne, fun j hj ↦ hmin j.1 hj⟩⟩
  · rintro ⟨i, idx, rfl, hfirst⟩
    obtain ⟨hne, hmin⟩ := firstDiffPos_eq_some_iff.mp hfirst
    exact ⟨i, idx.2, hne, fun j hj ↦ hmin ⟨j, Nat.lt_trans hj idx.2⟩ hj⟩

/-- **Property `(P2)`**: the set `diffPosSet p t r S` of first-difference positions across all
cyclically consecutive pairs `(S_i, S_{(i + 1) mod r})` equals `{0, 1, …, p ^ (t - 1) - 1}`. -/
def SatisfiesPropertyP2 (p t r : ℕ) (S : Fin r → Fin (p ^ t) → ZMod p) : Prop :=
  diffPosSet p t r S = {k : ℕ | k < p ^ (t - 1)}

/-- Defining equation for `SatisfiesPropertyP2`. -/
theorem satisfiesPropertyP2_def (p t r : ℕ) (S : Fin r → Fin (p ^ t) → ZMod p) :
    SatisfiesPropertyP2 p t r S = (diffPosSet p t r S = {k : ℕ | k < p ^ (t - 1)}) := by rfl

/-- Unfolding equivalence for `SatisfiesPropertyP2`. -/
@[simp, grind =]
theorem satisfiesPropertyP2_iff {p t r : ℕ} {S : Fin r → Fin (p ^ t) → ZMod p} :
    SatisfiesPropertyP2 p t r S ↔ diffPosSet p t r S = {k : ℕ | k < p ^ (t - 1)} := by rfl

/-- For canonical self-dual words `sdsOfWord p t (X i)` (`0 < p`, `1 ≤ t`) whose seed words `X`
have cyclic unit-Hamming steps, `k ∈ diffPosSet` if and only if `k < p ^ (t - 1)` and some cyclic
step `(X i, X ((i + 1) % r))` differs at coordinate `k`. -/
theorem mem_diffPosSet_sdsOfWord_iff_of_unit_step {p t r : ℕ} (hp : 0 < p) (ht : 1 ≤ t)
    {X : Fin r → Fin (p ^ (t - 1)) → ZMod p}
    (hstep : ∀ i : Fin r,
      hammingDist (X i) (X ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) = 1)
    {k : ℕ} :
    k ∈ diffPosSet p t r (fun i ↦ sdsOfWord p t (X i)) ↔
      ∃ (hk : k < p ^ (t - 1)) (i : Fin r),
        X i ⟨k, hk⟩ ≠ X ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ ⟨k, hk⟩ := by
  let L := p ^ (t - 1)
  have hL : 0 < L := pow_pos hp _
  have hL_le : L ≤ p ^ t := Nat.pow_le_pow_right hp (by omega)
  rw [mem_diffPosSet_iff]
  constructor
  · rintro ⟨i, hk_pt, hne, hmin⟩
    rw [sdsOfWord_ne_iff hp] at hne
    have hk_lt_L : k < L := by
      by_contra hge
      have hmod_lt_k : k % L < k := lt_of_lt_of_le (Nat.mod_lt k hL) (Nat.le_of_not_lt hge)
      have heq := hmin (k % L) hmod_lt_k
      have hnot_ne : ¬ (sdsOfWord p t (X i) ⟨k % L, Nat.lt_trans hmod_lt_k hk_pt⟩ ≠
          sdsOfWord p t (X ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)
            ⟨k % L, Nat.lt_trans hmod_lt_k hk_pt⟩) := not_not.mpr heq
      rw [sdsOfWord_ne_iff hp] at hnot_ne
      have hfin : (⟨(k % L) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨k % L, Nat.mod_lt _ hL⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (Nat.mod_lt k hL))
      rw [hfin] at hnot_ne
      exact hnot_ne hne
    refine ⟨hk_lt_L, i, ?_⟩
    have hfin : (⟨k % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨k, hk_lt_L⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hk_lt_L)
    rwa [hfin] at hne
  · rintro ⟨hk_lt_L, i, hne⟩
    have hk_pt : k < p ^ t := lt_of_lt_of_le hk_lt_L hL_le
    refine ⟨i, hk_pt, ?_, ?_⟩
    · rw [sdsOfWord_ne_iff hp]
      have hfin : (⟨k % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨k, hk_lt_L⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hk_lt_L)
      rwa [hfin]
    · intro j hj
      have hfirst := firstDiffPos_eq_some_of_hammingDist_eq_one (hstep i) hne
      obtain ⟨-, hbefore⟩ := firstDiffPos_eq_some_iff.mp hfirst
      have hj_lt_L : j < L := Nat.lt_trans hj hk_lt_L
      have hj_eq := hbefore ⟨j, hj_lt_L⟩ hj
      by_contra hne_j
      change sdsOfWord p t (X i) ⟨j, Nat.lt_trans hj hk_pt⟩ ≠
        sdsOfWord p t (X ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)
          ⟨j, Nat.lt_trans hj hk_pt⟩ at hne_j
      rw [sdsOfWord_ne_iff hp] at hne_j
      have hfin : (⟨j % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨j, hj_lt_L⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hj_lt_L)
      rw [hfin] at hne_j
      exact hne_j hj_eq

/-- Under cyclic unit-Hamming steps on `X` (`0 < p`, `1 ≤ t`), `SatisfiesPropertyP2` on
`fun i ↦ sdsOfWord p t (X i)` is equivalent to every coordinate `c : Fin (p ^ (t - 1))` changing
across at least one cyclic transition `(X i, X ((i + 1) % r))`. -/
theorem satisfiesPropertyP2_sdsOfWord_iff_of_unit_step {p t r : ℕ} (hp : 0 < p) (ht : 1 ≤ t)
    {X : Fin r → Fin (p ^ (t - 1)) → ZMod p}
    (hstep : ∀ i : Fin r,
      hammingDist (X i) (X ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) = 1) :
    SatisfiesPropertyP2 p t r (fun i ↦ sdsOfWord p t (X i)) ↔
      ∀ c : Fin (p ^ (t - 1)), ∃ i : Fin r,
        X i c ≠ X ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ c := by
  rw [satisfiesPropertyP2_iff, Set.ext_iff]
  constructor
  · intro hset c
    have hc_mem : c.1 ∈ diffPosSet p t r (fun i ↦ sdsOfWord p t (X i)) := (hset c.1).mpr c.2
    obtain ⟨hk, i, hne⟩ := (mem_diffPosSet_sdsOfWord_iff_of_unit_step hp ht hstep).mp hc_mem
    exact ⟨i, hne⟩
  · intro hcov k
    rw [mem_diffPosSet_sdsOfWord_iff_of_unit_step hp ht hstep, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hk, _⟩ ↦ hk, fun hk ↦ ⟨hk, hcov ⟨k, hk⟩⟩⟩

/-- **Recursive seed arrangement predicate** on `r = p ^ (p ^ (t - 1) - t)` seed words
`X : Fin r → Fin (p ^ (t - 1)) → ZMod p`:
1. `2 ≤ t` and `3 ≤ p`;
2. `sdsExtend p (X i)` are pairwise necklace-inequivalent;
3. cyclic neighbors `(X i, X ((i + 1) % r))` have Hamming distance `1`;
4. `X 0 = 0` and `X (r - 1)` has `p - 1` at coordinate `p ^ (t - 1) - 1` and `0` elsewhere;
5. there exists an interior 2-step constant-increment run `(a, a + 1, a + 2)` at the last
   coordinate `p ^ (t - 1) - 1`, and every coordinate `c` flips at some interior transition
   `m ∉ {a, a + 1}`. -/
def IsRecursiveSeedArrangement (p t : ℕ)
    (X : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ (t - 1)) → ZMod p) : Prop :=
  2 ≤ t ∧ ∃ hp : 3 ≤ p,
    Pairwise (fun i j ↦ Necklace.mk (sdsExtend p (X i)) ≠ Necklace.mk (sdsExtend p (X j))) ∧
    (∀ i : Fin (p ^ (p ^ (t - 1) - t)),
      hammingDist (X i)
        (X ⟨(i.1 + 1) % p ^ (p ^ (t - 1) - t),
          Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) = 1) ∧
    X ⟨0, pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp) _⟩ = 0 ∧
    (∀ c : Fin (p ^ (t - 1)),
      X ⟨p ^ (p ^ (t - 1) - t) - 1,
          Nat.sub_lt (pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp) _) Nat.one_pos⟩ c =
        if c.1 = p ^ (t - 1) - 1 then ((p - 1 : ℕ) : ZMod p) else 0) ∧
    ∃ (a : ℕ) (ha : a + 2 < p ^ (p ^ (t - 1) - t)),
      (∃ step : ZMod p, step ≠ 0 ∧
        (∀ c : Fin (p ^ (t - 1)),
          X ⟨a + 1, Nat.lt_of_succ_lt ha⟩ c =
            X ⟨a, Nat.lt_trans (Nat.lt_succ_self a) (Nat.lt_of_succ_lt ha)⟩ c +
              if c.1 = p ^ (t - 1) - 1 then step else 0) ∧
        (∀ c : Fin (p ^ (t - 1)),
          X ⟨a + 2, ha⟩ c = X ⟨a + 1, Nat.lt_of_succ_lt ha⟩ c +
            if c.1 = p ^ (t - 1) - 1 then step else 0)) ∧
      ∀ c : Fin (p ^ (t - 1)), ∃ (m : ℕ) (hm : m + 1 < p ^ (p ^ (t - 1) - t)),
        m ≠ a ∧ m ≠ a + 1 ∧
        X ⟨m, Nat.lt_of_succ_lt hm⟩ c ≠ X ⟨m + 1, hm⟩ c

/-- Defining equation for `IsRecursiveSeedArrangement`. -/
theorem isRecursiveSeedArrangement_def (p t : ℕ)
    (X : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ (t - 1)) → ZMod p) :
    IsRecursiveSeedArrangement p t X =
      (2 ≤ t ∧ ∃ hp : 3 ≤ p,
        Pairwise (fun i j ↦ Necklace.mk (sdsExtend p (X i)) ≠ Necklace.mk (sdsExtend p (X j))) ∧
        (∀ i : Fin (p ^ (p ^ (t - 1) - t)),
          hammingDist (X i)
            (X ⟨(i.1 + 1) % p ^ (p ^ (t - 1) - t),
              Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) = 1) ∧
        X ⟨0, pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp) _⟩ = 0 ∧
        (∀ c : Fin (p ^ (t - 1)),
          X ⟨p ^ (p ^ (t - 1) - t) - 1,
              Nat.sub_lt (pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp) _) Nat.one_pos⟩ c =
            if c.1 = p ^ (t - 1) - 1 then ((p - 1 : ℕ) : ZMod p) else 0) ∧
        ∃ (a : ℕ) (ha : a + 2 < p ^ (p ^ (t - 1) - t)),
          (∃ step : ZMod p, step ≠ 0 ∧
            (∀ c : Fin (p ^ (t - 1)),
              X ⟨a + 1, Nat.lt_of_succ_lt ha⟩ c =
                X ⟨a, Nat.lt_trans (Nat.lt_succ_self a) (Nat.lt_of_succ_lt ha)⟩ c +
                  if c.1 = p ^ (t - 1) - 1 then step else 0) ∧
            (∀ c : Fin (p ^ (t - 1)),
              X ⟨a + 2, ha⟩ c = X ⟨a + 1, Nat.lt_of_succ_lt ha⟩ c +
                if c.1 = p ^ (t - 1) - 1 then step else 0)) ∧
          ∀ c : Fin (p ^ (t - 1)), ∃ (m : ℕ) (hm : m + 1 < p ^ (p ^ (t - 1) - t)),
            m ≠ a ∧ m ≠ a + 1 ∧
            X ⟨m, Nat.lt_of_succ_lt hm⟩ c ≠ X ⟨m + 1, hm⟩ c) := by rfl

/-- Unfolding equivalence for `IsRecursiveSeedArrangement`. -/
@[simp, grind =]
theorem isRecursiveSeedArrangement_iff {p t : ℕ}
    {X : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ (t - 1)) → ZMod p} :
    IsRecursiveSeedArrangement p t X ↔
      2 ≤ t ∧ ∃ hp : 3 ≤ p,
        Pairwise (fun i j ↦ Necklace.mk (sdsExtend p (X i)) ≠ Necklace.mk (sdsExtend p (X j))) ∧
        (∀ i : Fin (p ^ (p ^ (t - 1) - t)),
          hammingDist (X i)
            (X ⟨(i.1 + 1) % p ^ (p ^ (t - 1) - t),
              Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) = 1) ∧
        X ⟨0, pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp) _⟩ = 0 ∧
        (∀ c : Fin (p ^ (t - 1)),
          X ⟨p ^ (p ^ (t - 1) - t) - 1,
              Nat.sub_lt (pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) hp) _) Nat.one_pos⟩ c =
            if c.1 = p ^ (t - 1) - 1 then ((p - 1 : ℕ) : ZMod p) else 0) ∧
        ∃ (a : ℕ) (ha : a + 2 < p ^ (p ^ (t - 1) - t)),
          (∃ step : ZMod p, step ≠ 0 ∧
            (∀ c : Fin (p ^ (t - 1)),
              X ⟨a + 1, Nat.lt_of_succ_lt ha⟩ c =
                X ⟨a, Nat.lt_trans (Nat.lt_succ_self a) (Nat.lt_of_succ_lt ha)⟩ c +
                  if c.1 = p ^ (t - 1) - 1 then step else 0) ∧
            (∀ c : Fin (p ^ (t - 1)),
              X ⟨a + 2, ha⟩ c = X ⟨a + 1, Nat.lt_of_succ_lt ha⟩ c +
                if c.1 = p ^ (t - 1) - 1 then step else 0)) ∧
          ∀ c : Fin (p ^ (t - 1)), ∃ (m : ℕ) (hm : m + 1 < p ^ (p ^ (t - 1) - t)),
            m ≠ a ∧ m ≠ a + 1 ∧
            X ⟨m, Nat.lt_of_succ_lt hm⟩ c ≠ X ⟨m + 1, hm⟩ c := by rfl

/-- Exponent bound `2 ≤ t` extracted from `IsRecursiveSeedArrangement`. -/
theorem IsRecursiveSeedArrangement.two_le_t {p t : ℕ}
    {X : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ (t - 1)) → ZMod p}
    (h : IsRecursiveSeedArrangement p t X) : 2 ≤ t := h.1

/-- Odd-prime size bound `3 ≤ p` extracted from `IsRecursiveSeedArrangement`. -/
theorem IsRecursiveSeedArrangement.three_le_p {p t : ℕ}
    {X : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ (t - 1)) → ZMod p}
    (h : IsRecursiveSeedArrangement p t X) : 3 ≤ p := h.2.choose

/-- Positivity of `r = p ^ (p ^ (t - 1) - t)` under `IsRecursiveSeedArrangement`. -/
theorem IsRecursiveSeedArrangement.pos_r {p t : ℕ}
    {X : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ (t - 1)) → ZMod p}
    (h : IsRecursiveSeedArrangement p t X) : 0 < p ^ (p ^ (t - 1) - t) :=
  pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 3) h.three_le_p) _

/-- Every `IsRecursiveSeedArrangement p t X` satisfies `SatisfiesPropertyP1` on
`fun i ↦ sdsOfWord p t (X i)`. -/
theorem IsRecursiveSeedArrangement.satisfiesPropertyP1 {p t : ℕ}
    {X : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ (t - 1)) → ZMod p}
    (h : IsRecursiveSeedArrangement p t X) :
    SatisfiesPropertyP1 p t (p ^ (p ^ (t - 1) - t)) (fun i ↦ sdsOfWord p t (X i)) := by
  rcases isRecursiveSeedArrangement_iff.mp h with ⟨ht, hp, -, hstep, -, -, -⟩
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 3) hp
  exact (satisfiesPropertyP1_sdsOfWord_iff hp_pos (by omega) X).mpr ⟨pow_pos hp_pos _, hstep⟩

/-- Every `IsRecursiveSeedArrangement p t X` satisfies `SatisfiesPropertyP2` on
`fun i ↦ sdsOfWord p t (X i)`. -/
theorem IsRecursiveSeedArrangement.satisfiesPropertyP2 {p t : ℕ}
    {X : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ (t - 1)) → ZMod p}
    (h : IsRecursiveSeedArrangement p t X) :
    SatisfiesPropertyP2 p t (p ^ (p ^ (t - 1) - t)) (fun i ↦ sdsOfWord p t (X i)) := by
  rcases isRecursiveSeedArrangement_iff.mp h with ⟨ht, hp, -, hstep, -, -, a, _, -, hcov⟩
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 3) hp
  rw [satisfiesPropertyP2_sdsOfWord_iff_of_unit_step hp_pos (by omega) hstep]
  intro c
  obtain ⟨m, hm, -, -, hne⟩ := hcov c
  refine ⟨⟨m, Nat.lt_of_succ_lt hm⟩, ?_⟩
  have hnext : (⟨(m + 1) % p ^ (p ^ (t - 1) - t),
      Nat.mod_lt _ (pow_pos hp_pos _)⟩ : Fin (p ^ (p ^ (t - 1) - t))) = ⟨m + 1, hm⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hm)
  rwa [hnext]

private lemma pred_natCast_ne_one_of_three_le {p : ℕ} (hp : 3 ≤ p) :
    ((p - 1 : ℕ) : ZMod p) ≠ (1 : ZMod p) := by
  intro heq
  have hsum : ((p - 1 + 1 : ℕ) : ZMod p) = (2 : ZMod p) := by
    rw [Nat.cast_add, heq]; norm_num
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p), ZMod.natCast_self] at hsum
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hsum.symm
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma hammingDist_wrap_sdsExtend_zero {p L : ℕ} (hp : 3 ≤ p) (hL : 0 < L)
    (Xlast : Fin L → ZMod p)
    (hlast : ∀ c : Fin L, Xlast c = if c.1 = L - 1 then ((p - 1 : ℕ) : ZMod p) else 0) :
    hammingDist (sdsExtend p Xlast) (leftCyclicShift (p * L) 1 (sdsExtend p 0)) = p := by
  have hp_pos : 0 < p := by omega
  let W : Fin L → ZMod p := fun c ↦ if c.1 = L - 1 then (1 : ZMod p) else 0
  have hshift_eq : leftCyclicShift (p * L) 1 (sdsExtend p (0 : Fin L → ZMod p)) =
      sdsExtend p W := by
    ext j
    let k : ℕ := j.1 / L
    have hk_lt : k < p := (Nat.div_lt_iff_lt_mul hL).mpr j.2
    have hj_eq : j.1 = k * L + j.1 % L := by
      have h := Nat.div_add_mod j.1 L; dsimp [k]; linarith [mul_comm L (j.1 / L)]
    rw [leftCyclicShift_apply, sdsExtend_apply_of_pos hL, sdsExtend_apply_of_pos hL]
    simp only [Pi.zero_apply, zero_add, W]
    by_cases hc : j.1 % L = L - 1
    · simp only [hc, ↓reduceIte]
      have hsum : j.1 + 1 = (k + 1) * L := by
        rw [hj_eq, hc]; calc k * L + (L - 1) + 1 = k * L + (L - 1 + 1) := by ring
          _ = (k + 1) * L := by rw [Nat.sub_add_cancel hL]; ring
      have hdiv : ((j.1 + 1) % (p * L)) / L = (k + 1) % p := by
        rw [mod_mul_div_eq_div_mod hp_pos hL, hsum, Nat.mul_div_cancel _ hL]
      rw [hdiv, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
      change ((k : ZMod p) + 1 : ZMod p) = 1 + (k : ZMod p); ring
    · simp only [hc, ↓reduceIte, zero_add]
      have hc_lt : j.1 % L + 1 < L := by have := Nat.mod_lt j.1 hL; omega
      have hlt_pL : j.1 + 1 < p * L := by
        rw [hj_eq]; calc k * L + j.1 % L + 1 < (k + 1) * L := by rw [Nat.succ_mul]; omega
          _ ≤ p * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hk_lt)
      have hdiv : ((j.1 + 1) % (p * L)) / L = k := by
        rw [Nat.mod_eq_of_lt hlt_pL, hj_eq, Nat.add_assoc, mul_comm k L, Nat.mul_add_div hL,
          Nat.div_eq_of_lt hc_lt, add_zero]
      rw [hdiv]
  rw [hshift_eq, hammingDist_sdsExtend hL]
  have hdist1 : hammingDist Xlast W = 1 := by
    let cLast : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
    change (Finset.univ.filter (fun c : Fin L ↦ Xlast c ≠ W c)).card = 1
    have hset : Finset.univ.filter (fun c : Fin L ↦ Xlast c ≠ W c) = {cLast} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hlast c, W]
      by_cases hc : c.1 = L - 1
      · simp only [hc, ↓reduceIte]
        exact ⟨fun _ ↦ Fin.ext hc, fun _ ↦ pred_natCast_ne_one_of_three_le hp⟩
      · simp only [hc, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
        exact fun heq ↦ hc (congrArg Fin.val heq)
    rw [hset, Finset.card_singleton]
  rw [hdist1, mul_one]

/-- Over a prime field `ZMod p`, every `IsRecursiveSeedArrangement p t X` defines an initial
arrangement `IsInitialSDSArrangement p (p ^ (t - 1)) (p ^ (p ^ (t - 1) - t))` via `sdsExtend`. -/
theorem IsRecursiveSeedArrangement.toSDSArrangement {p t : ℕ} [Fact p.Prime]
    {X : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ (t - 1)) → ZMod p}
    (h : IsRecursiveSeedArrangement p t X) :
    IsInitialSDSArrangement p (p ^ (t - 1)) (p ^ (p ^ (t - 1) - t))
      (fun i ↦ sdsExtend p (X i)) := by
  rcases isRecursiveSeedArrangement_iff.mp h with ⟨ht, hp, hineq, hstep, hX0, hXlast, -⟩
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 3) hp
  let L := p ^ (t - 1)
  let r := p ^ (L - t)
  have hL : 0 < L := pow_pos hp_pos _
  have hr : 0 < r := pow_pos hp_pos _
  rw [isInitialSDSArrangement_iff]
  refine ⟨by omega, hL, hr, fun i ↦ ⟨X i, rfl⟩,
    fun i ↦ period_sdsExtend_prime_pow p (by omega) (X i), hineq, ?_, 1,
    Nat.coprime_one_left _, ?_⟩
  · intro i hi
    rw [hammingDist_sdsExtend hL]
    have hnext : (⟨(i + 1) % r, Nat.mod_lt _ hr⟩ : Fin r) = ⟨i + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    have h1 := hstep ⟨i, Nat.lt_of_succ_lt hi⟩
    rw [hnext] at h1
    rw [h1, mul_one]
  · rw [hX0]
    exact hammingDist_wrap_sdsExtend_zero hp hL _ hXlast

private lemma le_pow_pred_of_three_le {p t : ℕ} (hp : 3 ≤ p) (ht : 2 ≤ t) :
    t ≤ p ^ (t - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  clear ht
  simp only [show m + 2 - 1 = m + 1 by omega]
  induction m with
  | zero => simp; omega
  | succ m ih =>
    calc m + 1 + 2 ≤ 3 * (m + 2) := by omega
      _ ≤ p * p ^ (m + 1) := Nat.mul_le_mul hp ih
      _ = p ^ (m + 1 + 1) := by rw [← pow_succ']

/-- Over a prime field `ZMod p`, every `IsRecursiveSeedArrangement p t X` generates a full-period
single-track Gray code of length `p ^ (t - 1)` and period `p ^ (p ^ (t - 1))` over `ZMod p`. -/
theorem IsRecursiveSeedArrangement.exists_fullPeriod_stgc {p t : ℕ} [Fact p.Prime]
    {X : Fin (p ^ (p ^ (t - 1) - t)) → Fin (p ^ (t - 1)) → ZMod p}
    (h : IsRecursiveSeedArrangement p t X) :
    ∃ W : Fin (p ^ (p ^ (t - 1))) → Fin (p ^ (t - 1)) → ZMod p,
      IsFullPeriodSingleTrackGrayCode W := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hcard : p * p ^ (t - 1) * p ^ (p ^ (t - 1) - t) = p ^ (p ^ (t - 1)) := by
    have hpow : p * p ^ (t - 1) = p ^ t := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by have := h.two_le_t; omega)]
    rw [hpow, ← pow_add, Nat.add_sub_of_le (le_pow_pred_of_three_le h.three_le_p h.two_le_t)]
  exact (h.toSDSArrangement.exists_fullPeriod_stgc hcard).2

end InitialArrangementsAndSeeds

end Papers.arxiv_2607_13588
