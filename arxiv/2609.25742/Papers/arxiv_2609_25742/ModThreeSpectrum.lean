module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Zai-Ting Huang, Louis Kao,
   "Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes", arXiv:2609.25742v1,
   https://arxiv.org/abs/2609.25742v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Raney.ZeroRuns
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_25742.ModThree
public import Papers.arxiv_2609_25742.Prelim
public import Papers.arxiv_2609_25742.ZeroRunEnumerator
public import Papers.arxiv_2609_25742.ZeroRuns

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# The Case `p = 3`: Zero-Run Structure, Left-to-Right Maxima, and Spectrum `Z_{3,m}(y)`

This module formalizes the zero-run classification, record positions and values, and truncated
zero-run enumerator `Z_{3,m}(y)` from the second half of Section 4 (`p = 3`) of Sen-Peng Eu,
Zai-Ting Huang, and Louis Kao, *Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes*,
`arXiv:2609.25742`.

## Main declarations

* `Papers.arxiv_2609_25742.isMaxZeroRun_modThree_internal`,
  `Papers.arxiv_2609_25742.isMaxZeroRun_modThree_cross`,
  `Papers.arxiv_2609_25742.exists_eq_of_isMaxZeroRun_modThree`,
  `Papers.arxiv_2609_25742.isZeroRunStart_modThree_iff`: exact classification of all maximal
  zero runs of `(tt n : ZMod 3)`.
* `Papers.arxiv_2609_25742.nthZeroRunLength_modThree_cross_record`,
  `Papers.arxiv_2609_25742.nthZeroRunLength_modThree_internal_record`,
  `Papers.arxiv_2609_25742.isLeftToRightMaxAt_modThree_iff`,
  `Papers.arxiv_2609_25742.exists_isLeftToRightMaxAt_modThree_iff`: left-to-right maxima
  (`Combinatorics.IsLeftToRightMaxAt`) and record values `(3 ^ r - 1) / 2` and `3 ^ r - 1` of
  `Combinatorics.nthZeroRunLength`.
* `Papers.arxiv_2609_25742.zeroRunEnumerator_modThree_three_pow`: closed-form truncated zero-run
  enumerator `Z_{3,m}(y)` on `0 ≤ n < 3 ^ m`.

## Source correspondence

* Section 4 (`\label{sec:p3}`), Theorem 4.3 (`\label{thm:Run3}`):
  `exists_isLeftToRightMaxAt_modThree_iff`.
* Corollary (record positions of `\mathcal{R}_i^{(3)}`):
  `nthZeroRunLength_modThree_cross_record`, `nthZeroRunLength_modThree_internal_record`,
  `isLeftToRightMaxAt_modThree_iff`.
* Theorem 4.5 (`\label{thm:spec3}`): `zeroRunEnumerator_modThree_three_pow`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25742

open Finset Nat PaperLib

private lemma one_le_three_pow (k : ℕ) : 1 ≤ 3 ^ k :=
  Nat.one_le_pow k 3 (by decide)

private lemma three_le_three_pow {k : ℕ} (hk : 1 ≤ k) : 3 ≤ 3 ^ k := by
  calc
    3 = 3 ^ 1 := by decide
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk

/-! ### Zero Runs, Left-to-Right Maxima, Record Positions, and Enumerator `Z_{3,m}` -/

private lemma not_isWeaklyIncreasingTernary_of_Ioo_internal {i j k : ℕ} (hj1 : 1 ≤ j)
    (hji : j ≤ i) (hk1 : ternaryU i (j - 1) < k) (hk2 : k < ternaryU i j) :
    ¬ IsWeaklyIncreasingTernary k := by
  intro hk
  obtain rfl | ⟨i', j', hi', hj'i', rfl⟩ :=
    (isWeaklyIncreasingTernary_iff_zero_or_exists_pos_ternaryU k).mp hk
  · omega
  · rcases lt_trichotomy i' i with hlt | rfl | hgt
    · have := ternaryU_lt_of_block_lt (i₁ := i') (j₁ := j') (i₂ := i) (j₂ := j - 1) hlt hj'i'
      omega
    · have h1 : j - 1 < j' := by
        by_contra hle; exact absurd hk1 (not_lt_of_ge (ternaryU_le_of_le (by omega)))
      have h2 : j' < j := by
        by_contra hle; exact absurd hk2 (not_lt_of_ge (ternaryU_le_of_le (by omega)))
      omega
    · have := ternaryU_lt_of_block_lt (i₁ := i) (j₁ := j) (i₂ := i') (j₂ := j') hgt hji
      omega

private lemma not_isWeaklyIncreasingTernary_of_Ioo_cross {i k : ℕ} (hi : 1 ≤ i)
    (hk1 : ternaryU i i < k) (hk2 : k < ternaryU (i + 1) 0) :
    ¬ IsWeaklyIncreasingTernary k := by
  intro hk
  obtain rfl | ⟨i', j', hi', hj'i', rfl⟩ :=
    (isWeaklyIncreasingTernary_iff_zero_or_exists_pos_ternaryU k).mp hk
  · omega
  · rcases lt_trichotomy i' (i + 1) with hlt | rfl | hgt
    · rcases (by omega : i' ≤ i).eq_or_lt with rfl | hlt'
      · have := ternaryU_le_of_le (i := i') hj'i'; omega
      · have := ternaryU_lt_of_block_lt (i₁ := i') (j₁ := j') (i₂ := i) (j₂ := i) hlt' hj'i'
        omega
    · have := ternaryU_le_of_le (i := i + 1) (Nat.zero_le j'); omega
    · have := ternaryU_lt_of_block_lt (i₁ := i + 1) (j₁ := 0) (i₂ := i') (j₂ := j') hgt
        (Nat.zero_le _)
      omega

/-- Internal maximal zero run `[ternaryU i (j - 1) + 1, ternaryU i j - 1]` modulo `3` for
`2 ≤ j ≤ i`. -/
theorem isMaxZeroRun_modThree_internal {i j : ℕ} (hj : 2 ≤ j) (hji : j ≤ i) :
    Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod 3))
      (ternaryU i (j - 1) + 1) (ternaryU i j - 1) := by
  have hpow : 2 ≤ 3 ^ (j - 1) := le_trans (by decide) (three_le_three_pow (by omega))
  have hadd := ternaryU_add_pow (i := i) (j := j) (by omega)
  rw [Combinatorics.isMaxZeroRun_iff]
  refine ⟨by omega, Or.inr ?_, fun k hak hkb ↦ ?_, ?_⟩
  · rw [Nat.add_sub_cancel, tt_zmod_three_ne_zero_iff]
    exact isWeaklyIncreasingTernary_ternaryU (by omega)
  · rw [tt_zmod_three_eq_zero_iff]
    exact not_isWeaklyIncreasingTernary_of_Ioo_internal (by omega) hji (by omega) (by omega)
  · rw [show ternaryU i j - 1 + 1 = ternaryU i j by omega, tt_zmod_three_ne_zero_iff]
    exact isWeaklyIncreasingTernary_ternaryU hji

/-- Cross-scale maximal zero run `[3 ^ i, ternaryU (i + 1) 0 - 1]` modulo `3` for `1 ≤ i`. -/
theorem isMaxZeroRun_modThree_cross {i : ℕ} (hi : 1 ≤ i) :
    Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod 3)) (3 ^ i) (ternaryU (i + 1) 0 - 1) := by
  have h3 := three_le_three_pow hi
  have hadd := ternaryU_succ_zero_eq_self_add i
  rw [ternaryU_self] at hadd
  rw [Combinatorics.isMaxZeroRun_iff]
  refine ⟨by omega, Or.inr ?_, fun k hak hkb ↦ ?_, ?_⟩
  · rw [← ternaryU_self i, tt_zmod_three_ne_zero_iff]
    exact isWeaklyIncreasingTernary_ternaryU le_rfl
  · rw [tt_zmod_three_eq_zero_iff]
    exact not_isWeaklyIncreasingTernary_of_Ioo_cross hi (by rw [ternaryU_self]; omega) (by omega)
  · rw [show ternaryU (i + 1) 0 - 1 + 1 = ternaryU (i + 1) 0 by omega, tt_zmod_three_ne_zero_iff]
    exact isWeaklyIncreasingTernary_ternaryU (Nat.zero_le _)

/-- Every finite maximal zero run `[a, b]` of `(tt n : ZMod 3)` is either a cross-scale run or
an internal run. -/
theorem exists_eq_of_isMaxZeroRun_modThree {a b : ℕ}
    (h : Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod 3)) a b) :
    (∃ i ≥ 1, a = 3 ^ i ∧ b = ternaryU (i + 1) 0 - 1) ∨
      (∃ i j : ℕ, 2 ≤ j ∧ j ≤ i ∧ a = ternaryU i (j - 1) + 1 ∧ b = ternaryU i j - 1) := by
  have hapos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; have hz := isMaxZeroRun_eq_zero h le_rfl h.1; simp at hz
  have hpred : IsWeaklyIncreasingTernary (a - 1) := by
    rw [← tt_zmod_three_ne_zero_iff]
    exact isZeroRunStart_pred_ne_zero h.isZeroRunStart hapos
  obtain ha0 | ⟨i, j, hi, hji, ha_eq⟩ :=
    (isWeaklyIncreasingTernary_iff_zero_or_exists_pos_ternaryU (a - 1)).mp hpred
  · have ha1 : a = 1 := by omega
    subst ha1
    have h1z : (tt 1 : ZMod 3) = 0 :=
      isMaxZeroRun_eq_zero (f := fun n ↦ (tt n : ZMod 3)) h le_rfl h.1
    rw [tt_one] at h1z
    exact False.elim ((by decide : (2 : ZMod 3) ≠ 0) h1z)
  · have ha_succ : a = ternaryU i j + 1 := by omega
    rcases lt_or_eq_of_le hji with hlt | hji_eq
    · have hjpos : 1 ≤ j := Nat.pos_of_ne_zero fun hjz ↦ by
        subst hjz; have haz := isMaxZeroRun_eq_zero h le_rfl h.1
        rw [ha_succ, ← ternaryU_succ_right_zero, tt_zmod_three_eq_zero_iff] at haz
        exact haz (isWeaklyIncreasingTernary_ternaryU hi)
      have hrun := isMaxZeroRun_modThree_internal (i := i) (j := j + 1) (by omega) hlt
      rw [show j + 1 - 1 = j by omega, ← ha_succ] at hrun
      exact Or.inr ⟨i, j + 1, by omega, hlt, ha_succ, h.unique_right hrun⟩
    · have ha_pow : a = 3 ^ i := by
        rw [hji_eq] at ha_succ; rw [ha_succ, ternaryU_self]; have := one_le_three_pow i; omega
      have hrun := isMaxZeroRun_modThree_cross hi; rw [← ha_pow] at hrun
      exact Or.inl ⟨i, hi, ha_pow, h.unique_right hrun⟩

/-- Exact characterization of zero-run starts of `(tt n : ZMod 3)`. -/
theorem isZeroRunStart_modThree_iff (a : ℕ) :
    Combinatorics.IsZeroRunStart (fun n ↦ (tt n : ZMod 3)) a ↔
      (∃ i ≥ 1, a = 3 ^ i) ∨ (∃ i j : ℕ, 2 ≤ j ∧ j ≤ i ∧ a = ternaryU i (j - 1) + 1) := by
  constructor
  · intro ha
    have hex : ∃ k > a, (tt k : ZMod 3) ≠ 0 := by
      have hpow : a + 1 < 3 ^ (a + 1) := Nat.lt_pow_self (by decide : 1 < 3)
      refine ⟨3 ^ (a + 1) - 1, by omega, ?_⟩; rw [tt_zmod_three_three_pow_sub_one]; decide
    obtain ⟨b, hb, -⟩ := existsUnique_isMaxZeroRun_of_exists_ne_zero ha hex
    rcases exists_eq_of_isMaxZeroRun_modThree hb with ⟨i, hi, haeq, _⟩ | ⟨i, j, hj, hji, haeq, _⟩
    · exact Or.inl ⟨i, hi, haeq⟩
    · exact Or.inr ⟨i, j, hj, hji, haeq⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, j, hj, hji, rfl⟩)
    · exact (isMaxZeroRun_modThree_cross hi).isZeroRunStart
    · exact (isMaxZeroRun_modThree_internal hj hji).isZeroRunStart

/-- There are infinitely many zero runs of `(tt n : ZMod 3)`. -/
theorem infinite_isZeroRunStart_modThree :
    (Set.ofPred (Combinatorics.IsZeroRunStart (fun n ↦ (tt n : ZMod 3)))).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun i ↦ 3 ^ (i + 1)) ?_ fun i ↦ ?_
  · intro i₁ i₂ h; have := (Nat.pow_right_injective (by decide : 2 ≤ 3)) h; omega
  · exact (isZeroRunStart_modThree_iff _).mpr (Or.inl ⟨i + 1, Nat.le_add_left 1 i, rfl⟩)

private lemma zeroRunEnumerator_modThree_block_step (m : ℕ) (hm : 1 ≤ m) :
    ∀ j, 1 ≤ j → j ≤ m + 1 →
      zeroRunEnumerator (fun n ↦ (tt n : ZMod 3)) (ternaryU (m + 1) j + 1) =
        zeroRunEnumerator (fun n ↦ (tt n : ZMod 3)) (ternaryU (m + 1) 0 + 1) +
          ∑ k ∈ Finset.Icc 2 j, Polynomial.X ^ (3 ^ (k - 1) - 1)
  | 0, hj1, _ => by omega
  | 1, _, _ => by
    have hnz : (tt (ternaryU (m + 1) 1) : ZMod 3) ≠ 0 :=
      (tt_zmod_three_ne_zero_iff _).mpr (isWeaklyIncreasingTernary_ternaryU (by omega))
    rw [ternaryU_succ_right_zero, Nat.add_assoc, zeroRunEnumerator_succ_of_ne_zero]
    · simp
    · simpa [ternaryU_succ_right_zero] using hnz
  | j + 1, hj1, hjm => by
    rcases eq_or_ne j 0 with rfl | hj0
    · have hnz : (tt (ternaryU (m + 1) 1) : ZMod 3) ≠ 0 :=
        (tt_zmod_three_ne_zero_iff _).mpr (isWeaklyIncreasingTernary_ternaryU (by omega))
      rw [ternaryU_succ_right_zero, Nat.add_assoc, zeroRunEnumerator_succ_of_ne_zero]
      · simp
      · simpa [ternaryU_succ_right_zero] using hnz
    · have hj_ge1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have ih := zeroRunEnumerator_modThree_block_step m hm j hj_ge1 (by omega)
      have hxy := ternaryU_lt_of_lt (i := m + 1) (Nat.lt_succ_self j)
      have hx : (tt (ternaryU (m + 1) j) : ZMod 3) ≠ 0 :=
        (tt_zmod_three_ne_zero_iff _).mpr (isWeaklyIncreasingTernary_ternaryU (by omega))
      have hy : (tt (ternaryU (m + 1) (j + 1)) : ZMod 3) ≠ 0 :=
        (tt_zmod_three_ne_zero_iff _).mpr (isWeaklyIncreasingTernary_ternaryU hjm)
      have hzeros : ∀ k, ternaryU (m + 1) j < k → k < ternaryU (m + 1) (j + 1) →
          (tt k : ZMod 3) = 0 := fun k hk1 hk2 ↦ by
        rw [tt_zmod_three_eq_zero_iff]
        exact not_isWeaklyIncreasingTernary_of_Ioo_internal (by omega) hjm (by simpa using hk1) hk2
      have hstep := zeroRunEnumerator_step_of_ne_zero hxy hx hy hzeros
      have hadd := ternaryU_add_pow (i := m + 1) (j := j + 1) (by omega)
      rw [show j + 1 - 1 = j by omega] at hadd
      have h3 := three_le_three_pow hj_ge1
      rw [hstep, ih, show ternaryU (m + 1) (j + 1) - ternaryU (m + 1) j - 1 = 3 ^ j - 1 by omega,
        ite_eq_right_iff.mpr (fun h ↦ by omega), ← Polynomial.X_pow_eq_monomial,
        Finset.sum_Icc_succ_top (by omega : 2 ≤ j + 1)]
      simp only [Nat.add_sub_cancel]; ring

/-- Complete zero-run spectrum `Z_{3,m}(y)` on `0 ≤ n < 3^m` for `m ≥ 1`. -/
theorem zeroRunEnumerator_modThree_three_pow {m : ℕ} (hm : 1 ≤ m) :
    zeroRunEnumerator (fun n ↦ (tt n : ZMod 3)) (3 ^ m) =
      (∑ i ∈ Finset.Ico 1 m, Polynomial.X ^ ((3 ^ i - 1) / 2)) +
        ∑ j ∈ Finset.Icc 2 m, ((m - j + 1 : ℕ) : ℤ) • Polynomial.X ^ (3 ^ (j - 1) - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hlt : ∀ a < 3 ^ 1, ¬ Combinatorics.IsZeroRunStart (fun n ↦ (tt n : ZMod 3)) a := by
      intro a ha; rw [isZeroRunStart_modThree_iff]
      rintro (⟨i, hi, rfl⟩ | ⟨i, j, hj, hji, rfl⟩)
      · have := three_le_three_pow hi; omega
      · have := pow_pred_le_ternaryU (by omega : 1 ≤ i) (j - 1)
        have := three_le_three_pow (by omega : 1 ≤ i - 1); omega
    classical
    rw [zeroRunEnumerator_eq_sum]
    have hfilt :
        (Finset.range (3 ^ 1)).filter (Combinatorics.IsZeroRunStart (fun n ↦ (tt n : ZMod 3))) =
          ∅ :=
      Finset.filter_eq_empty_iff.mpr fun a ha ↦ hlt a (Finset.mem_range.mp ha)
    rw [hfilt, Finset.sum_empty]; simp
  | succ m hm ih =>
    have h3m := three_le_three_pow hm; have hpow_m1 := one_le_three_pow (m + 1)
    have hnz_m : (tt (3 ^ m - 1) : ZMod 3) ≠ 0 := by rw [tt_zmod_three_three_pow_sub_one]; decide
    have hZm : zeroRunEnumerator (fun n ↦ (tt n : ZMod 3)) (3 ^ m) =
        zeroRunEnumerator (fun n ↦ (tt n : ZMod 3)) ((3 ^ m - 1) + 1) := by
      rw [show (3 ^ m - 1) + 1 = 3 ^ m by omega]
    have hadd := ternaryU_succ_zero_eq_self_add m; rw [ternaryU_self] at hadd
    have hy : (tt (ternaryU (m + 1) 0) : ZMod 3) ≠ 0 :=
      (tt_zmod_three_ne_zero_iff _).mpr (isWeaklyIncreasingTernary_ternaryU (Nat.zero_le _))
    have hzeros : ∀ k, 3 ^ m - 1 < k → k < ternaryU (m + 1) 0 → (tt k : ZMod 3) = 0 :=
      fun k hk1 hk2 ↦ by
        rw [tt_zmod_three_eq_zero_iff]
        exact not_isWeaklyIncreasingTernary_of_Ioo_cross hm (by rw [ternaryU_self]; exact hk1) hk2
    have hcross := zeroRunEnumerator_step_of_ne_zero (by omega : 3 ^ m - 1 < ternaryU (m + 1) 0)
      hnz_m hy hzeros
    rw [show ternaryU (m + 1) 0 - (3 ^ m - 1) - 1 = (3 ^ m - 1) / 2 by omega,
      ite_eq_right_iff.mpr (fun h ↦ by omega), ← Polynomial.X_pow_eq_monomial, ← hZm, ih] at hcross
    have hblock := zeroRunEnumerator_modThree_block_step m hm (m + 1) (by omega) le_rfl
    rw [ternaryU_self, show 3 ^ (m + 1) - 1 + 1 = 3 ^ (m + 1) by omega] at hblock
    rw [hblock, hcross, Finset.sum_Ico_succ_top hm, Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1),
      Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1)]
    have hhead :
        ∑ j ∈ Finset.Icc 2 m,
            ((m + 1 - j + 1 : ℕ) : ℤ) • (Polynomial.X : Polynomial ℤ) ^ (3 ^ (j - 1) - 1) =
          (∑ j ∈ Finset.Icc 2 m,
              ((m - j + 1 : ℕ) : ℤ) • (Polynomial.X : Polynomial ℤ) ^ (3 ^ (j - 1) - 1)) +
            ∑ j ∈ Finset.Icc 2 m, (Polynomial.X : Polynomial ℤ) ^ (3 ^ (j - 1) - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [show m + 1 - j + 1 = (m - j + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, add_smul,
        one_smul]
    rw [hhead, show ((m + 1 - (m + 1) + 1 : ℕ) : ℤ) = 1 by simp, one_smul]; ring

private lemma tri_add_self (r : ℕ) : r * (r + 1) / 2 + r = r * (r + 3) / 2 := by
  obtain ⟨a, ha⟩ := (Nat.even_mul_succ_self r).two_dvd
  have h2 : r * (r + 3) = 2 * (a + r) := by
    rw [show r * (r + 3) = r * (r + 1) + 2 * r by ring, ha]; ring
  rw [ha, h2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]

private lemma tri_succ (r : ℕ) : r * (r + 3) / 2 + 1 = (r + 1) * (r + 2) / 2 := by
  obtain ⟨a, ha⟩ := (Nat.even_mul_succ_self r).two_dvd
  have h1 : r * (r + 3) = 2 * (a + r) := by
    rw [show r * (r + 3) = r * (r + 1) + 2 * r by ring, ha]; ring
  have h2 : (r + 1) * (r + 2) = 2 * (a + r + 1) := by
    rw [show (r + 1) * (r + 2) = r * (r + 1) + 2 * r + 2 by ring, ha]; ring
  rw [h1, h2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]

private lemma numZeroRunsBefore_modThree_three_pow {r : ℕ} (hr : 1 ≤ r) :
    numZeroRunsBefore (fun n ↦ (tt n : ZMod 3)) (3 ^ r) + 1 = r * (r + 1) / 2 := by
  have hsum : 2 * ((r - 1) + ∑ j ∈ Finset.Icc 2 r, (r - j + 1)) + 2 = r * (r + 1) := by
    induction r, hr using Nat.le_induction with
    | base => simp
    | succ r _ ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ r + 1)]
      have hsplit : ∑ j ∈ Finset.Icc 2 r, (r + 1 - j + 1) =
          (∑ j ∈ Finset.Icc 2 r, (r - j + 1)) + (r - 1) := by
        have h1 : ∑ j ∈ Finset.Icc 2 r, (r + 1 - j + 1) =
            ∑ j ∈ Finset.Icc 2 r, ((r - j + 1) + 1) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; simp
      have hlast : r + 1 - (r + 1) + 1 = 1 := by omega
      rw [hsplit, hlast]
      calc 2 * (r + 1 - 1 + (∑ j ∈ Finset.Icc 2 r, (r - j + 1) + (r - 1) + 1)) + 2
          = (2 * ((r - 1) + ∑ j ∈ Finset.Icc 2 r, (r - j + 1)) + 2) + 2 * (r + 1) := by omega
        _ = r * (r + 1) + 2 * (r + 1) := by rw [ih]
        _ = (r + 1) * (r + 1 + 1) := by ring
  have hev := congrArg (Polynomial.eval (1 : ℤ)) (zeroRunEnumerator_modThree_three_pow hr)
  rw [numZeroRunsBefore_eq_eval_one] at hev
  simp only [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, zsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_intCast,
    Finset.sum_const, Nat.card_Ico, mul_one] at hev
  have hnum_z : (numZeroRunsBefore (fun n ↦ (tt n : ZMod 3)) (3 ^ r) : ℤ) =
      (((r - 1) + ∑ j ∈ Finset.Icc 2 r, (r - j + 1) : ℕ) : ℤ) := by rw [hev]; push_cast; ring
  have hnum := Int.ofNat.inj hnum_z; omega

private lemma earlier_lt_cross_len {r a' b' : ℕ} (hr : 1 ≤ r)
    (hrun : Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod 3)) a' b') (ha' : a' < 3 ^ r) :
    b' + 1 - a' < (3 ^ r - 1) / 2 := by
  have hpow_r : 3 ^ r = 3 * 3 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, Nat.pow_succ']
  rcases exists_eq_of_isMaxZeroRun_modThree hrun with
    ⟨t, ht, rfl, rfl⟩ | ⟨i, j, hj, hji, rfl, rfl⟩
  · have htr : t < r := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp ha'
    have hadd := ternaryU_succ_zero_eq_self_add t; rw [ternaryU_self] at hadd
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : t ≤ r - 1)
    have := one_le_three_pow (r - 1); have := three_le_three_pow ht; omega
  · have hi_le : i ≤ r := by
      have := pow_pred_le_ternaryU (by omega : 1 ≤ i) (j - 1)
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega : 3 ^ (i - 1) < 3 ^ r)
      omega
    have hadd := ternaryU_add_pow (i := i) (j := j) (by omega)
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : j - 1 ≤ r - 1)
    have := three_le_three_pow (by omega : 1 ≤ r - 1)
    have := three_le_three_pow (by omega : 1 ≤ j - 1); omega

private lemma earlier_lt_internal_len {r a' b' : ℕ} (hr : 1 ≤ r)
    (hrun : Combinatorics.IsMaxZeroRun (fun n ↦ (tt n : ZMod 3)) a' b')
    (ha' : a' < ternaryU (r + 1) r + 1) : b' + 1 - a' < 3 ^ r - 1 := by
  have h3 := three_le_three_pow hr
  have hadd_top := ternaryU_add_pow (i := r + 1) (j := r + 1) (by omega)
  rw [Nat.add_sub_cancel, ternaryU_self] at hadd_top
  rcases exists_eq_of_isMaxZeroRun_modThree hrun with
    ⟨t, ht, rfl, rfl⟩ | ⟨i, j, hj, hji, rfl, rfl⟩
  · have ht_le : t ≤ r := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (by omega : 3 ^ t < 3 ^ (r + 1))
      omega
    have hadd := ternaryU_succ_zero_eq_self_add t; rw [ternaryU_self] at hadd
    have := Nat.pow_le_pow_right (by decide : 0 < 3) ht_le
    have := three_le_three_pow ht; omega
  · have hj_le : j ≤ r := by
      rcases lt_trichotomy i (r + 1) with hlt | rfl | hgt
      · omega
      · have : j - 1 < r := by
          by_contra hle; have := ternaryU_le_of_le (i := r + 1) (by omega : r ≤ j - 1); omega
        omega
      · have := ternaryU_lt_of_block_lt (i₁ := r + 1) (j₁ := r) (i₂ := i) (j₂ := j - 1)
          hgt (by omega); omega
    have hadd := ternaryU_add_pow (i := i) (j := j) (by omega)
    have := Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega : j - 1 < r)
    have := three_le_three_pow (by omega : 1 ≤ j - 1); omega

private lemma numZeroRunsBefore_modThree_internal {r j : ℕ} (hr : 1 ≤ r) (hj2 : 2 ≤ j)
    (hj_le : j ≤ r + 1) :
    numZeroRunsBefore (fun n ↦ (tt n : ZMod 3)) (ternaryU (r + 1) (j - 1) + 1) + 1 =
      r * (r + 1) / 2 + (j - 1) := by
  have h3 := three_le_three_pow hr
  have hnz : (tt (3 ^ r - 1) : ZMod 3) ≠ 0 := by rw [tt_zmod_three_three_pow_sub_one]; decide
  have hy : (tt (ternaryU (r + 1) 0) : ZMod 3) ≠ 0 :=
    (tt_zmod_three_ne_zero_iff _).mpr (isWeaklyIncreasingTernary_ternaryU (Nat.zero_le _))
  have hadd := ternaryU_succ_zero_eq_self_add r; rw [ternaryU_self] at hadd
  have hzeros : ∀ k, 3 ^ r - 1 < k → k < ternaryU (r + 1) 0 → (tt k : ZMod 3) = 0 :=
    fun k hk1 hk2 ↦ by
      rw [tt_zmod_three_eq_zero_iff]
      exact not_isWeaklyIncreasingTernary_of_Ioo_cross hr (by rw [ternaryU_self]; exact hk1) hk2
  have hcross := zeroRunEnumerator_step_of_ne_zero (by omega : 3 ^ r - 1 < ternaryU (r + 1) 0)
    hnz hy hzeros
  rw [show (3 ^ r - 1) + 1 = 3 ^ r by omega,
    show ternaryU (r + 1) 0 - (3 ^ r - 1) - 1 = (3 ^ r - 1) / 2 by omega,
    ite_eq_right_iff.mpr (fun h ↦ by omega)] at hcross
  have hblk := zeroRunEnumerator_modThree_block_step r hr (j - 1) (by omega) (by omega)
  rw [hcross] at hblk
  have hev := congrArg (Polynomial.eval (1 : ℤ)) hblk
  rw [numZeroRunsBefore_eq_eval_one, Polynomial.eval_add, Polynomial.eval_add,
    numZeroRunsBefore_eq_eval_one, Polynomial.eval_monomial, one_pow, mul_one,
    Polynomial.eval_finsetSum] at hev
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul, mul_one] at hev
  have hpow_count := numZeroRunsBefore_modThree_three_pow hr; omega

/-- For every `r ≥ 1`, the cross-scale zero run at index `r * (r + 1) / 2` has length
`(3 ^ r - 1) / 2` and is a left-to-right maximum. -/
theorem nthZeroRunLength_modThree_cross_record {r : ℕ} (hr : 1 ≤ r) :
    Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3)) (r * (r + 1) / 2) =
        (3 ^ r - 1) / 2 ∧
      Combinatorics.IsLeftToRightMaxAt
        (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3))) (r * (r + 1) / 2) := by
  have hrun := isMaxZeroRun_modThree_cross hr
  have hpos := numZeroRunsBefore_modThree_three_pow hr
  have hlen := nthZeroRunLength_of_isMaxZeroRun hrun
  have hadd := ternaryU_succ_zero_eq_self_add r; rw [ternaryU_self] at hadd
  have h3 := three_le_three_pow hr
  have hlen_val : ternaryU (r + 1) 0 - 1 + 1 - 3 ^ r = (3 ^ r - 1) / 2 := by omega
  rw [hpos, hlen_val] at hlen; refine ⟨hlen, ?_⟩; rw [← hpos]
  refine (isLeftToRightMaxAt_nthZeroRunLength_of_isMaxZeroRun hrun).mpr fun a' b' hrun' ha' ↦ ?_
  rw [hlen_val]; exact (earlier_lt_cross_len hr hrun' ha').le

/-- For every `r ≥ 1`, the internal zero run at index `r * (r + 3) / 2` has length `3 ^ r - 1`
and is a left-to-right maximum. -/
theorem nthZeroRunLength_modThree_internal_record {r : ℕ} (hr : 1 ≤ r) :
    Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3)) (r * (r + 3) / 2) = 3 ^ r - 1 ∧
      Combinatorics.IsLeftToRightMaxAt
        (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3))) (r * (r + 3) / 2) := by
  have hrun := isMaxZeroRun_modThree_internal (i := r + 1) (j := r + 1) (by omega) le_rfl
  rw [Nat.add_sub_cancel] at hrun
  have hpos := numZeroRunsBefore_modThree_internal hr (by omega : 2 ≤ r + 1) le_rfl
  rw [Nat.add_sub_cancel, tri_add_self] at hpos
  have hlen := nthZeroRunLength_of_isMaxZeroRun hrun
  have hadd := ternaryU_add_pow (i := r + 1) (j := r + 1) (by omega)
  rw [Nat.add_sub_cancel] at hadd; have h3 := three_le_three_pow hr
  have hlen_val : ternaryU (r + 1) (r + 1) - 1 + 1 - (ternaryU (r + 1) r + 1) = 3 ^ r - 1 := by
    omega
  rw [hpos, hlen_val] at hlen; refine ⟨hlen, ?_⟩; rw [← hpos]
  refine (isLeftToRightMaxAt_nthZeroRunLength_of_isMaxZeroRun hrun).mpr fun a' b' hrun' ha' ↦ ?_
  rw [hlen_val]; exact (earlier_lt_internal_len hr hrun' ha').le

private lemma exists_block_index_of_pos {k : ℕ} (hk : 1 ≤ k) :
    ∃ r : ℕ, 1 ≤ r ∧
      (k = r * (r + 1) / 2 ∨ ∃ j, 2 ≤ j ∧ j ≤ r + 1 ∧ k = r * (r + 1) / 2 + (j - 1)) := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨1, le_rfl, Or.inl (by decide)⟩
  | succ k hk ih =>
    rcases ih with ⟨r, hr, rfl | ⟨j, hj2, hjr, rfl⟩⟩
    · refine ⟨r, hr, Or.inr ⟨2, le_rfl, by omega, rfl⟩⟩
    · rcases lt_or_eq_of_le hjr with hlt | rfl
      · exact ⟨r, hr, Or.inr ⟨j + 1, by omega, hlt, by omega⟩⟩
      · exact ⟨r + 1, by omega, Or.inl (by rw [Nat.add_sub_cancel, tri_add_self, tri_succ])⟩

/-- Exact characterization of all left-to-right maximum positions of the base-`3` zero-run
length sequence. -/
theorem isLeftToRightMaxAt_modThree_iff (k : ℕ) :
    Combinatorics.IsLeftToRightMaxAt
        (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3))) k ↔
      ∃ r ≥ 1, k = r * (r + 1) / 2 ∨ k = r * (r + 3) / 2 := by
  constructor
  · intro hk
    obtain ⟨r, hr, rfl | ⟨j, hj2, hjr, rfl⟩⟩ :=
      exists_block_index_of_pos (isLeftToRightMaxAt_pos hk)
    · exact ⟨r, hr, Or.inl rfl⟩
    · rcases lt_or_eq_of_le hjr with hlt | rfl
      · have hrun := isMaxZeroRun_modThree_internal (i := r + 1) (j := j) hj2 hlt.le
        have hpos := numZeroRunsBefore_modThree_internal hr hj2 hlt.le
        have hlen := nthZeroRunLength_of_isMaxZeroRun hrun
        rw [hpos] at hlen
        have hadd := ternaryU_add_pow (i := r + 1) (j := j) (by omega)
        have hj3 := three_le_three_pow (by omega : 1 ≤ j - 1)
        have hlen_val : ternaryU (r + 1) j - 1 + 1 - (ternaryU (r + 1) (j - 1) + 1) =
            3 ^ (j - 1) - 1 := by omega
        rw [hlen_val] at hlen
        have hrec_cross := (nthZeroRunLength_modThree_cross_record hr).1
        have hcross_pos : 1 ≤ r * (r + 1) / 2 := Nat.div_pos (by nlinarith) (by decide)
        have hpow_le : 3 ^ (j - 1) ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow_r : 3 ^ r = 3 * 3 ^ (r - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hr, Nat.pow_succ']
        have hge_r1 := three_le_three_pow (by omega : 1 ≤ r - 1)
        have hlt_k : r * (r + 1) / 2 < r * (r + 1) / 2 + (j - 1) := by omega
        have hle_rec := isLeftToRightMaxAt_le_of_lt hk hcross_pos hlt_k
        rw [hlen, hrec_cross] at hle_rec; omega
      · exact ⟨r, hr, Or.inr (by rw [Nat.add_sub_cancel, tri_add_self])⟩
  · rintro ⟨r, hr, rfl | rfl⟩
    · exact (nthZeroRunLength_modThree_cross_record hr).2
    · exact (nthZeroRunLength_modThree_internal_record hr).2

/-- Exact set of record values attained by left-to-right maxima of the zero-run length sequence
modulo `3`. -/
theorem exists_isLeftToRightMaxAt_modThree_iff (v : ℕ) :
    (∃ k, Combinatorics.IsLeftToRightMaxAt
        (Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3))) k ∧
        Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3)) k = v) ↔
      ∃ r ≥ 1, v = (3 ^ r - 1) / 2 ∨ v = 3 ^ r - 1 := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨r, hr, rfl | rfl⟩ := (isLeftToRightMaxAt_modThree_iff k).mp hk
    · exact ⟨r, hr, Or.inl (nthZeroRunLength_modThree_cross_record hr).1⟩
    · exact ⟨r, hr, Or.inr (nthZeroRunLength_modThree_internal_record hr).1⟩
  · rintro ⟨r, hr, rfl | rfl⟩
    · exact ⟨r * (r + 1) / 2, (nthZeroRunLength_modThree_cross_record hr).2,
        (nthZeroRunLength_modThree_cross_record hr).1⟩
    · exact ⟨r * (r + 3) / 2, (nthZeroRunLength_modThree_internal_record hr).2,
        (nthZeroRunLength_modThree_internal_record hr).1⟩

/-- `Combinatorics.nthZeroRunLength` of `fun n ↦ tt n % 3` agrees identically with
`fun n ↦ (tt n : ZMod 3)`. -/
theorem nthZeroRunLength_mod_three_eq (i : ℕ) :
    Combinatorics.nthZeroRunLength (fun n ↦ tt n % 3) i =
      Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3)) i :=
  nthZeroRunLength_congr_zero (fun _ ↦ by rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]) i

/-- `zeroRunEnumerator` of `fun n ↦ tt n % 3` agrees identically with `fun n ↦ (tt n : ZMod 3)`. -/
theorem zeroRunEnumerator_mod_three_eq (N : ℕ) :
    zeroRunEnumerator (fun n ↦ tt n % 3) N = zeroRunEnumerator (fun n ↦ (tt n : ZMod 3)) N :=
  zeroRunEnumerator_congr_zero fun _ _ ↦ by rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-! ### Benchmark Evaluations -/

example :
    zeroRunEnumerator (fun n ↦ (tt n : ZMod 3)) 27 =
      Polynomial.X + (2 : ℤ) • Polynomial.X ^ 2 + Polynomial.X ^ 4 + Polynomial.X ^ 8 := by
  have h := zeroRunEnumerator_modThree_three_pow (m := 3) (by decide)
  rw [show (3 ^ 3 : ℕ) = 27 by decide] at h; rw [h]
  simp [Finset.sum_Ico_succ_top, Finset.sum_Icc_succ_top]; ring

example :
    Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3)) 1 = 1 ∧
      Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3)) 2 = 2 ∧
      Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3)) 3 = 4 ∧
      Combinatorics.nthZeroRunLength (fun n ↦ (tt n : ZMod 3)) 5 = 8 :=
  ⟨by simpa using (nthZeroRunLength_modThree_cross_record (r := 1) le_rfl).1,
   by simpa using (nthZeroRunLength_modThree_internal_record (r := 1) le_rfl).1,
   by simpa using (nthZeroRunLength_modThree_cross_record (r := 2) (by decide)).1,
   by simpa using (nthZeroRunLength_modThree_internal_record (r := 2) (by decide)).1⟩

end Papers.arxiv_2609_25742
