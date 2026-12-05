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

public import Papers.arxiv_2607_13588.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Concrete Initial Arrangements, Difference Sequences, and the Quinary Recursive Seed

This module formalizes the concrete single-track Gray code (STGC) examples, the ternary
period-`9` `(P1)` impossibility result, the difference-sequence theory and `m = 4, n = 4`
initial arrangement, and the `p = 5` initial and recursive seed arrangements (together with the
row-`1` transcription counterexample) for Tuvi Etzion, *"Optimal Non-Binary Single-Track Gray
Code"* (`arXiv:2607.13588v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_13588.exmThreeThreeSeeds`,
  `Papers.arxiv_2607_13588.exmThreeThreeSDS`,
  `Papers.arxiv_2607_13588.exm_three_three_initial`,
  `Papers.arxiv_2607_13588.exm_stgc_three_three`:
  the ternary length-`3`, period-`27` initial arrangement and full-period STGC.
* `Papers.arxiv_2607_13588.not_exists_ternary_period9_P1`,
  `Papers.arxiv_2607_13588.not_exists_ternary_period9_sdsExtend_P1`,
  `Papers.arxiv_2607_13588.not_exists_recursiveSeedArrangement_three_two`:
  impossibility of arranging the `3` canonical ternary period-`9` self-dual sequences to satisfy
  Property `(P1)` (and hence `IsRecursiveSeedArrangement 3 2`).
* `Papers.arxiv_2607_13588.diffSeqOfWord`,
  `Papers.arxiv_2607_13588.wordOfDiffSeq`,
  `Papers.arxiv_2607_13588.sum_diffSeqOfWord`,
  `Papers.arxiv_2607_13588.zeroInitWordEquivDiffSeq`,
  `Papers.arxiv_2607_13588.card_diffSeq`,
  `Papers.arxiv_2607_13588.card_diffSeq_four`,
  `Papers.arxiv_2607_13588.necklace_sdsExtend_eq_iff_necklace_diffSeqOfWord`:
  the bijection between zero-starting seed words and unit-sum difference sequences, enumeration of
  length-`n` difference sequences over `ZMod m`, and cyclic-equivalence correspondence with
  self-dual necklaces.
* `Papers.arxiv_2607_13588.exFourFourDiffs`,
  `Papers.arxiv_2607_13588.exFourFourSeeds`,
  `Papers.arxiv_2607_13588.ex_four_four_initial`,
  `Papers.arxiv_2607_13588.ex_stgc_four_four`:
  the `16` quaternary difference sequences and length-`4` seed words giving an initial
  arrangement of period-`16` self-dual sequences and a length-`4`, period-`256` full-period STGC
  over `ZMod 4`.
* `Papers.arxiv_2607_13588.seedP5RawRow1`,
  `Papers.arxiv_2607_13588.seedP5RawWords`,
  `Papers.arxiv_2607_13588.seedP5Raw_row1_errata`,
  `Papers.arxiv_2607_13588.seedP5PaperWords`,
  `Papers.arxiv_2607_13588.seedP5_initial`,
  `Papers.arxiv_2607_13588.seedP5_P1`,
  `Papers.arxiv_2607_13588.seedP5_P2`,
  `Papers.arxiv_2607_13588.ex_stgc_five_five`,
  `Papers.arxiv_2607_13588.seedP5RecursiveWords`,
  `Papers.arxiv_2607_13588.isRecursiveSeedArrangement_seedP5RecursiveWords`,
  `Papers.arxiv_2607_13588.exists_recursiveSeedArrangement_five_two`:
  the `125` quinary period-`25` self-dual sequences, the row-`1` prefix typo counterexample,
  initial arrangement and `(P1)` / `(P2)` verification, length-`5` period-`3125` full-period STGC,
  and reflection-negated `IsRecursiveSeedArrangement 5 2` witness.

## Source correspondence

* `\label{exm:STGCm=3,n=3}` (`STGC_NoBin.tex:613–682`, `L1118–1125`) —
  `exmThreeThreeSeeds`, `exmThreeThreeSDS`, `exm_three_three_initial`, `exm_stgc_three_three`.
* Section 3.2 (`\label{sec:differences}`, `STGC_NoBin.tex:684–738`) —
  `diffSeqOfWord`, `wordOfDiffSeq`, `sum_diffSeqOfWord`, `zeroInitWordEquivDiffSeq`,
  `card_diffSeq`, `card_diffSeq_four`, `necklace_sdsExtend_eq_iff_necklace_diffSeqOfWord`.
* `\label{ex:m=4}` (`STGC_NoBin.tex:739–792`) —
  `exFourFourDiffs`, `exFourFourSeeds`, `ex_four_four_initial`, `ex_stgc_four_four`.
* Appendix A (`\label{sec:seed_p3}`, `STGC_NoBin.tex:1108–1109`) —
  `not_exists_ternary_period9_P1`, `not_exists_ternary_period9_sdsExtend_P1`,
  `not_exists_recursiveSeedArrangement_three_two`.
* Appendix B (`\label{sec:seed_p5}`, `STGC_NoBin.tex:1314–1483`) —
  `seedP5RawRow1`, `seedP5RawWords`, `seedP5Raw_row1_errata`, `seedP5PaperWords`,
  `seedP5_initial`, `seedP5_P1`, `seedP5_P2`, `ex_stgc_five_five`, `seedP5RecursiveWords`,
  `isRecursiveSeedArrangement_seedP5RecursiveWords`, `exists_recursiveSeedArrangement_five_two`.
-/

public section

namespace Papers.arxiv_2607_13588

open InformationTheory.Coding

/-! ### Internal Step-Difference Invariant Helpers -/

section InternalHelpers

private lemma wordRotate_eq_leftCyclicShift {α : Type*} (n k : ℕ) (v : Fin n → α) :
    wordRotate n k v = leftCyclicShift n (n - k % n) v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · rw [leftCyclicShift_eq_wordRotate]
    rcases Nat.eq_zero_or_pos (k % n) with hk0 | hkpos
    · rw [hk0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, ← wordRotate_mod, hk0,
        wordRotate_zero, wordRotate_self]
    · rw [Nat.mod_eq_of_lt (Nat.sub_lt hn hkpos), Nat.sub_sub_self (Nat.mod_lt k hn).le,
        wordRotate_mod]

private lemma necklace_mk_eq_mk_iff_leftCyclicShift {α : Type*} {n : ℕ} {u v : Fin n → α} :
    Necklace.mk u = Necklace.mk v ↔ ∃ k : ℕ, leftCyclicShift n k u = v := by
  rw [Necklace.mk_eq_mk_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨n - k % n, hk ▸ (wordRotate_eq_leftCyclicShift n k u).symm⟩,
    fun ⟨k, hk⟩ ↦ ⟨n - k % n, hk ▸ (leftCyclicShift_eq_wordRotate n k u).symm⟩⟩

private def sdsStepDiff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (S : Fin (m * n) → ZMod m) : Fin n → ZMod m :=
  fun r ↦
    S ⟨(r.1 + 1) % (m * n), Nat.mod_lt _ (Nat.mul_pos hm hn)⟩ -
      S ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_mul_of_pos_left n hm)⟩

private lemma sdsStepDiff_leftCyclicShift_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {S : Fin (m * n) → ZMod m} (hS : leftCyclicShift (m * n) n S = fun j ↦ S j + 1) :
    sdsStepDiff hm hn (leftCyclicShift (m * n) 1 S) =
      leftCyclicShift n 1 (sdsStepDiff hm hn S) := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  ext r
  simp only [sdsStepDiff, leftCyclicShift_apply]
  have hmod2 : ((r.1 + 1) % (m * n) + 1) % (m * n) = (r.1 + 2) % (m * n) := by
    rw [Nat.mod_add_mod, Nat.add_assoc]
  by_cases hr : r.1 + 1 < n
  · have hr_mn : r.1 + 1 < m * n := lt_of_lt_of_le hr (Nat.le_mul_of_pos_left n hm)
    have hf1 : (⟨((r.1 + 1) % (m * n) + 1) % (m * n), Nat.mod_lt _ hmn⟩ : Fin (m * n)) =
        ⟨((r.1 + 1) % n + 1) % (m * n), Nat.mod_lt _ hmn⟩ := by
      ext; simp only [hmod2, Nat.mod_eq_of_lt hr, Nat.add_assoc]
    have hf2 : (⟨(r.1 + 1) % (m * n), Nat.mod_lt _ hmn⟩ : Fin (m * n)) =
        ⟨(r.1 + 1) % n, lt_of_lt_of_le (Nat.mod_lt _ hn) (Nat.le_mul_of_pos_left n hm)⟩ := by
      ext; simp only [Nat.mod_eq_of_lt hr_mn, Nat.mod_eq_of_lt hr]
    rw [hf1, hf2]
  · have hr_eq : r.1 + 1 = n := by omega
    have h0 : S ⟨n % (m * n), Nat.mod_lt _ hmn⟩ = S ⟨0, hmn⟩ + 1 := by
      have h := congrFun hS ⟨0, hmn⟩
      simpa only [leftCyclicShift_apply, Nat.zero_add] using h
    have h1 : S ⟨(n + 1) % (m * n), Nat.mod_lt _ hmn⟩ =
        S ⟨1 % (m * n), Nat.mod_lt _ hmn⟩ + 1 := by
      have h := congrFun hS ⟨1 % (m * n), Nat.mod_lt _ hmn⟩
      simp only [leftCyclicShift_apply] at h
      have hf : (⟨(1 % (m * n) + n) % (m * n), Nat.mod_lt _ hmn⟩ : Fin (m * n)) =
          ⟨(n + 1) % (m * n), Nat.mod_lt _ hmn⟩ := by
        ext
        dsimp only
        rw [Nat.mod_add_mod, Nat.add_comm]
      rwa [hf] at h
    have hf_lhs1 : (⟨((r.1 + 1) % (m * n) + 1) % (m * n), Nat.mod_lt _ hmn⟩ : Fin (m * n)) =
        ⟨(n + 1) % (m * n), Nat.mod_lt _ hmn⟩ := by
      ext; simp only [hmod2]; rw [show r.1 + 2 = n + 1 by omega]
    have hf_lhs2 : (⟨(r.1 + 1) % (m * n), Nat.mod_lt _ hmn⟩ : Fin (m * n)) =
        ⟨n % (m * n), Nat.mod_lt _ hmn⟩ := by
      ext; simp only [hr_eq]
    have hf_rhs1 : (⟨((r.1 + 1) % n + 1) % (m * n), Nat.mod_lt _ hmn⟩ : Fin (m * n)) =
        ⟨1 % (m * n), Nat.mod_lt _ hmn⟩ := by
      ext; simp only [hr_eq, Nat.mod_self, Nat.zero_add]
    have hf_rhs2 : (⟨(r.1 + 1) % n,
          lt_of_lt_of_le (Nat.mod_lt _ hn) (Nat.le_mul_of_pos_left n hm)⟩ : Fin (m * n)) =
        ⟨0, hmn⟩ := by
      ext; simp only [hr_eq, Nat.mod_self]
    rw [hf_lhs1, hf_lhs2, hf_rhs1, hf_rhs2, h1, h0]
    ring

private lemma sdsStepDiff_leftCyclicShift {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {S : Fin (m * n) → ZMod m} (hS : leftCyclicShift (m * n) n S = fun j ↦ S j + 1) (k : ℕ) :
    sdsStepDiff hm hn (leftCyclicShift (m * n) k S) =
      leftCyclicShift n k (sdsStepDiff hm hn S) ∧
      leftCyclicShift (m * n) n (leftCyclicShift (m * n) k S) =
        fun j ↦ leftCyclicShift (m * n) k S j + 1 := by
  induction k with
  | zero =>
    simp only [leftCyclicShift_zero, hS, and_self]
  | succ k ih =>
    rcases ih with ⟨ih_diff, ih_step⟩
    have hk1 : k + 1 = 1 + k := Nat.add_comm k 1
    rw [hk1, leftCyclicShift_add, leftCyclicShift_add n 1 k]
    refine ⟨?_, ?_⟩
    · rw [sdsStepDiff_leftCyclicShift_one hm hn ih_step, ih_diff]
    · rw [← leftCyclicShift_add, Nat.add_comm n 1, leftCyclicShift_add, ih_step]
      ext j
      simp only [leftCyclicShift_apply]

private def seedCyclicDiff {m n : ℕ} (X : Fin n → ZMod m) : Fin n → ZMod m :=
  fun r ↦
    if hr : r.1 + 1 < n then X ⟨r.1 + 1, hr⟩ - X r
    else if hn : 0 < n then X ⟨0, hn⟩ + 1 - X r else 0

private lemma sdsStepDiff_sdsExtend_eq_seedCyclicDiff {m n : ℕ} (hm : 1 < m) (hn : 0 < n)
    (X : Fin n → ZMod m) :
    sdsStepDiff (by omega) hn (sdsExtend m X) = seedCyclicDiff X := by
  ext r
  simp only [sdsStepDiff, seedCyclicDiff, hn, ↓reduceDIte]
  by_cases hr : r.1 + 1 < n
  · simp only [hr, ↓reduceDIte]
    have hr_mn : r.1 + 1 < m * n := lt_of_lt_of_le hr (Nat.le_mul_of_pos_left n (by omega))
    rw [sdsExtend_apply_of_pos hn, sdsExtend_apply_of_pos hn]
    simp only [Nat.mod_eq_of_lt hr_mn, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr,
      Nat.mod_eq_of_lt r.2, Nat.div_eq_of_lt r.2, Nat.cast_zero, add_zero]
  · simp only [hr, ↓reduceDIte]
    have hr_eq : r.1 + 1 = n := by omega
    have hn_lt_mn : n < m * n := lt_mul_of_one_lt_left hn hm
    rw [sdsExtend_apply_of_pos hn, sdsExtend_apply_of_pos hn]
    simp only [hr_eq, Nat.mod_eq_of_lt hn_lt_mn, Nat.mod_self, Nat.div_self hn, Nat.cast_one,
      Nat.mod_eq_of_lt r.2, Nat.div_eq_of_lt r.2, Nat.cast_zero, add_zero]

private lemma exists_leftCyclicShift_seedCyclicDiff_of_necklace_eq {m n : ℕ} (hm : 1 < m)
    (hn : 0 < n) {X Y : Fin n → ZMod m}
    (h : Necklace.mk (sdsExtend m X) = Necklace.mk (sdsExtend m Y)) :
    ∃ k : ℕ, leftCyclicShift n k (seedCyclicDiff X) = seedCyclicDiff Y := by
  obtain ⟨k, hk⟩ := necklace_mk_eq_mk_iff_leftCyclicShift.mp h
  have hstep := leftCyclicShift_sdsExtend (by omega) hn X
  have hdiff := (sdsStepDiff_leftCyclicShift (by omega) hn hstep k).1
  rw [hk, sdsStepDiff_sdsExtend_eq_seedCyclicDiff hm hn,
    sdsStepDiff_sdsExtend_eq_seedCyclicDiff hm hn] at hdiff
  exact ⟨k, hdiff.symm⟩

private lemma sdsExtend_add_const_eq_leftCyclicShift {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (X : Fin n → ZMod m) (c : ZMod m) :
    sdsExtend m (fun r ↦ X r + c) = leftCyclicShift (m * n) (c.val * n) (sdsExtend m X) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hstep := leftCyclicShift_sdsExtend hm hn X
  have hiter : ∀ t : ℕ, leftCyclicShift (m * n) (t * n) (sdsExtend m X) =
      fun j ↦ sdsExtend m X j + (t : ZMod m) := by
    intro t
    induction t with
    | zero =>
      ext j
      rw [Nat.zero_mul, leftCyclicShift_zero, Nat.cast_zero, add_zero]
    | succ t ih =>
      rw [Nat.succ_mul, leftCyclicShift_add, hstep]
      ext j
      have hj := congrFun ih j
      simp only [leftCyclicShift_apply] at hj ⊢
      rw [hj]
      push_cast
      ring
  rw [hiter c.val]
  ext j
  rw [sdsExtend_apply_of_pos hn, sdsExtend_apply_of_pos hn, ZMod.natCast_zmod_val]
  ring

private def evalWrapDist {m n : ℕ} (hn : 0 < n) (ℓ : ℕ)
    (Xlast X0 : Fin n → ZMod m) : ℕ :=
  (Finset.univ.filter (fun j : Fin (m * n) ↦
    Xlast ⟨j.1 % n, Nat.mod_lt _ hn⟩ + ((j.1 / n : ℕ) : ZMod m) ≠
      X0 ⟨((j.1 + ℓ) % (m * n)) % n, Nat.mod_lt _ hn⟩ +
        ((((j.1 + ℓ) % (m * n)) / n : ℕ) : ZMod m))).card

private lemma hammingDist_wrap_eq_evalWrapDist {m n : ℕ} (hn : 0 < n) {ℓ : ℕ}
    {Xlast X0 : Fin n → ZMod m} :
    hammingDist (sdsExtend m Xlast) (leftCyclicShift (m * n) ℓ (sdsExtend m X0)) =
      evalWrapDist hn ℓ Xlast X0 := by
  change (Finset.univ.filter (fun j : Fin (m * n) ↦
      sdsExtend m Xlast j ≠ leftCyclicShift (m * n) ℓ (sdsExtend m X0) j)).card =
    evalWrapDist hn ℓ Xlast X0
  dsimp only [evalWrapDist]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, leftCyclicShift_apply,
    sdsExtend_apply_of_pos hn]

end InternalHelpers

/-! ### Example `m = 3, n = 3`: Length-3, Period-27 Ternary STGC -/

section ExampleThreeThree

/-- The three length-`3` ternary seed words `![0, 0, 0]`, `![0, 1, 0]`, `![1, 1, 0]` generating
the canonical period-`9` self-dual sequences. -/
def exmThreeThreeSeeds : Fin 3 → Fin 3 → ZMod 3 :=
  ![![0, 0, 0], ![0, 1, 0], ![1, 1, 0]]

/-- Defining equation for `exmThreeThreeSeeds`. -/
theorem exmThreeThreeSeeds_def :
    exmThreeThreeSeeds = ![![0, 0, 0], ![0, 1, 0], ![1, 1, 0]] := by rfl

/-- Coordinate evaluation of `exmThreeThreeSeeds`. -/
@[simp]
theorem exmThreeThreeSeeds_apply (i c : Fin 3) :
    exmThreeThreeSeeds i c =
      (![![0, 0, 0], ![0, 1, 0], ![1, 1, 0]] : Fin 3 → Fin 3 → ZMod 3) i c := by rfl

/-- The three period-`9` ternary self-dual sequences `[000111222]`, `[010121202]`, and
`[110221002]`. -/
def exmThreeThreeSDS : Fin 3 → Fin (3 * 3) → ZMod 3 :=
  fun i ↦ sdsExtend 3 (exmThreeThreeSeeds i)

/-- Defining equation for `exmThreeThreeSDS`. -/
theorem exmThreeThreeSDS_def :
    exmThreeThreeSDS = fun i ↦ sdsExtend 3 (exmThreeThreeSeeds i) := by rfl

/-- Sequence evaluation of `exmThreeThreeSDS`. -/
@[simp]
theorem exmThreeThreeSDS_apply (i : Fin 3) :
    exmThreeThreeSDS i = sdsExtend 3 (exmThreeThreeSeeds i) := by rfl

private def shiftCode3 (d : Fin 3 → ZMod 3) (r : ℕ) : ℕ :=
  (d ⟨(r + 0) % 3, by omega⟩).val + 3 * (d ⟨(r + 1) % 3, by omega⟩).val

private def canonCode3 (X : Fin 3 → ZMod 3) : ℕ :=
  let d := seedCyclicDiff X
  min (shiftCode3 d 0) (min (shiftCode3 d 1) (shiftCode3 d 2))

private lemma shiftCode3_leftCyclicShift (d : Fin 3 → ZMod 3) (k r : ℕ) :
    shiftCode3 (leftCyclicShift 3 k d) r = shiftCode3 d ((r + k % 3) % 3) := by
  dsimp only [shiftCode3]
  have hidx : ∀ c : ℕ, leftCyclicShift 3 k d ⟨(r + c) % 3, by omega⟩ =
      d ⟨((r + k % 3) % 3 + c) % 3, by omega⟩ := fun c ↦ by
    rw [leftCyclicShift_apply]; exact congrArg d (Fin.ext (by dsimp only; omega))
  rw [hidx 0, hidx 1]

private lemma canonCode3_eq_of_necklace_eq {X Y : Fin 3 → ZMod 3}
    (h : Necklace.mk (sdsExtend 3 X) = Necklace.mk (sdsExtend 3 Y)) :
    canonCode3 X = canonCode3 Y := by
  obtain ⟨k, hk⟩ := exists_leftCyclicShift_seedCyclicDiff_of_necklace_eq (by decide) (by decide) h
  dsimp only [canonCode3]
  rw [← hk]
  simp only [shiftCode3_leftCyclicShift]
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hmod | hmod | hmod <;>
    simp only [hmod] <;> norm_num only <;> omega

/-- The three period-`9` ternary self-dual sequences `exmThreeThreeSDS` form an initial
arrangement with coprime wraparound shift `ℓ = 4`. -/
theorem exm_three_three_initial : IsInitialSDSArrangement 3 3 3 exmThreeThreeSDS := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [isInitialSDSArrangement_iff]
  refine ⟨by decide, by decide, by decide, fun i ↦ ⟨exmThreeThreeSeeds i, rfl⟩, ?_, ?_, ?_,
    4, by decide, ?_⟩
  · intro i
    exact period_sdsExtend_prime_pow 3 (n := 2) (by decide) (exmThreeThreeSeeds i)
  · intro i j hij hneck
    have hcode := canonCode3_eq_of_necklace_eq hneck
    have hdistinct : ∀ a b : Fin 3, canonCode3 (exmThreeThreeSeeds a) =
        canonCode3 (exmThreeThreeSeeds b) → a = b := by decide
    exact hij (hdistinct i j hcode)
  · intro i hi
    simp only [exmThreeThreeSDS_apply, hammingDist_sdsExtend (by decide : 0 < 3)]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · change 3 * hammingDist (exmThreeThreeSeeds 0) (exmThreeThreeSeeds 1) = 3; decide
    · change 3 * hammingDist (exmThreeThreeSeeds 1) (exmThreeThreeSeeds 2) = 3; decide
  · simp only [exmThreeThreeSDS_apply, hammingDist_wrap_eq_evalWrapDist (by decide : 0 < 3)]
    decide

/-- The self-dual block table `selfDualBlockTable exmThreeThreeSDS 4` is a length-`3`, period-`27`
full-period single-track Gray code over `ZMod 3`. -/
theorem exm_stgc_three_three :
    IsFullPeriodSingleTrackGrayCode (selfDualBlockTable exmThreeThreeSDS 4) := by
  rcases isInitialSDSArrangement_iff.mp exm_three_three_initial with
    ⟨hm, hn, hr, _, hper, hineq, hadj, _⟩
  refine self_dual_stgc_nonbinary_fullPeriod (c := 1) hm hn hr (fun i ↦ ?_) hper hineq hadj
    (by decide) ?_ (by decide)
  · simp only [exmThreeThreeSDS_apply]
    exact leftCyclicShift_sdsExtend (by decide) (by decide) (exmThreeThreeSeeds i)
  · change hammingDist (exmThreeThreeSDS 2) (leftCyclicShift (3 * 3) 4 (exmThreeThreeSDS 0)) = 3
    simp only [exmThreeThreeSDS_apply, hammingDist_wrap_eq_evalWrapDist (by decide : 0 < 3)]
    decide

end ExampleThreeThree

/-! ### Ternary Period-9 `(P1)` Impossibility -/

section TernaryPeriod9Impossibility

private def shiftSeed3 (X : Fin 3 → ZMod 3) (i : Fin 3) : ZMod 3 :=
  if i.1 = 0 then X 1 else if i.1 = 1 then X 2 else X 0 + 1

private lemma leftCyclicShift_one_sdsExtend_three (X : Fin 3 → ZMod 3) :
    leftCyclicShift (3 * 3) 1 (sdsExtend 3 X) = sdsExtend 3 (shiftSeed3 X) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  ext j
  rw [leftCyclicShift_apply, sdsExtend_apply_of_pos (by decide),
    sdsExtend_apply_of_pos (by decide)]
  rcases (by fin_cases j <;> decide :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · change X 0 + ((1 : ℕ) : ZMod 3) = (X 0 + 1) + ((0 : ℕ) : ZMod 3); push_cast; ring
  · rfl
  · rfl
  · change X 0 + ((2 : ℕ) : ZMod 3) = (X 0 + 1) + ((1 : ℕ) : ZMod 3); push_cast; ring
  · rfl
  · rfl
  · change X 0 + ((0 : ℕ) : ZMod 3) = (X 0 + 1) + ((2 : ℕ) : ZMod 3)
    push_cast
    linear_combination -h3

private lemma necklace_sdsExtend_shiftSeed3 (X : Fin 3 → ZMod 3) :
    Necklace.mk (sdsExtend 3 (shiftSeed3 X)) = Necklace.mk (sdsExtend 3 X) := by
  rw [← leftCyclicShift_one_sdsExtend_three, necklace_mk_leftCyclicShift]

private lemma necklace_sdsExtend_three_add_const (X : Fin 3 → ZMod 3) (d : ZMod 3) :
    Necklace.mk (sdsExtend 3 (fun c ↦ X c + d)) = Necklace.mk (sdsExtend 3 X) := by
  rw [sdsExtend_add_const_eq_leftCyclicShift (by decide) (by decide), necklace_mk_leftCyclicShift]

private lemma exists_update_pair_same_necklace_three (u : Fin 3 → ZMod 3) (c : Fin 3) :
    ∃ a b : ZMod 3, a ≠ b ∧
      Necklace.mk (sdsExtend 3 (Function.update u c a)) =
        Necklace.mk (sdsExtend 3 (Function.update u c b)) := by
  have h1_ne_0 : (1 : ZMod 3) ≠ 0 := by decide
  have h3 : (3 : ZMod 3) = 0 := by decide
  rcases (by fin_cases c <;> decide : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · let a : ZMod 3 := 2 * u 1 - u 2
    let b : ZMod 3 := a - 1
    refine ⟨a, b, fun h ↦ h1_ne_0 (by linear_combination h), ?_⟩
    have heq : Function.update u 0 b =
        fun i ↦ shiftSeed3 (shiftSeed3 (Function.update u 0 a)) i + (u 1 - a - 1) := by
      ext i
      rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · change Function.update u 0 b 0 = Function.update u 0 a 2 + (u 1 - a - 1)
        rw [Function.update_self, Function.update_of_ne (by decide)]
        dsimp only [a, b]
        linear_combination (u 1 - u 2) * h3
      · change Function.update u 0 b 1 = (Function.update u 0 a 0 + 1) + (u 1 - a - 1)
        rw [Function.update_of_ne (by decide), Function.update_self]
        ring
      · change Function.update u 0 b 2 = (Function.update u 0 a 1 + 1) + (u 1 - a - 1)
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        dsimp only [a]
        ring
    rw [heq, necklace_sdsExtend_three_add_const, necklace_sdsExtend_shiftSeed3,
      necklace_sdsExtend_shiftSeed3]
  · let a : ZMod 3 := 2 * u 0 + 1 - u 2
    let b : ZMod 3 := a + 1
    refine ⟨a, b, fun h ↦ h1_ne_0 (by linear_combination -h), ?_⟩
    have heq : Function.update u 1 b =
        fun i ↦ shiftSeed3 (Function.update u 1 a) i + (u 0 - a) := by
      ext i
      rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · change Function.update u 1 b 0 = Function.update u 1 a 1 + (u 0 - a)
        rw [Function.update_of_ne (by decide), Function.update_self]
        ring
      · change Function.update u 1 b 1 = Function.update u 1 a 2 + (u 0 - a)
        rw [Function.update_self, Function.update_of_ne (by decide)]
        dsimp only [a, b]
        linear_combination (u 0 + 1 - u 2) * h3
      · change Function.update u 1 b 2 = (Function.update u 1 a 0 + 1) + (u 0 - a)
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        dsimp only [a]
        ring
    rw [heq, necklace_sdsExtend_three_add_const, necklace_sdsExtend_shiftSeed3]
  · let a : ZMod 3 := 2 * u 1 - u 0
    let b : ZMod 3 := a + 1
    refine ⟨a, b, fun h ↦ h1_ne_0 (by linear_combination -h), ?_⟩
    have heq : Function.update u 2 b =
        fun i ↦ shiftSeed3 (Function.update u 2 a) i + (u 0 - u 1) := by
      ext i
      rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · change Function.update u 2 b 0 = Function.update u 2 a 1 + (u 0 - u 1)
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        ring
      · change Function.update u 2 b 1 = Function.update u 2 a 2 + (u 0 - u 1)
        rw [Function.update_of_ne (by decide), Function.update_self]
        dsimp only [a]
        ring
      · change Function.update u 2 b 2 = (Function.update u 2 a 0 + 1) + (u 0 - u 1)
        rw [Function.update_self, Function.update_of_ne (by decide)]
        dsimp only [a, b]
        linear_combination (u 1 - u 0) * h3
    rw [heq, necklace_sdsExtend_three_add_const, necklace_sdsExtend_shiftSeed3]

private lemma eq_outside_of_hammingDist_eq_one {N : ℕ} {α : Type*} [DecidableEq α]
    {u v : Fin N → α} (hd : hammingDist u v = 1) :
    ∃ c : Fin N, u c ≠ v c ∧ ∀ j : Fin N, j ≠ c → u j = v j := by
  change (Finset.univ.filter (fun j : Fin N ↦ u j ≠ v j)).card = 1 at hd
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hd
  have hiff : ∀ j : Fin N, u j ≠ v j ↔ j = c := fun j ↦ by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
      Finset.ext_iff.mp hc j
  exact ⟨c, (hiff c).mpr rfl, fun j hj ↦ not_ne_iff.mp (mt (hiff j).mp hj)⟩

/-- No arrangement of three pairwise necklace-inequivalent canonical ternary period-`9` self-dual
sequences satisfies Property `(P1)`. -/
theorem not_exists_ternary_period9_P1 :
    ¬ ∃ S : Fin 3 → Fin (3 ^ 2) → ZMod 3,
      (∀ i : Fin 3, ∃ X : Fin 3 → ZMod 3, S i = sdsOfWord 3 2 X) ∧
      Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)) ∧
      SatisfiesPropertyP1 3 2 3 S := by
  rintro ⟨S, hcan, hineq, hP1⟩
  choose X hX using hcan
  have hS_eq : S = fun i ↦ sdsOfWord 3 2 (X i) := funext hX
  rw [hS_eq] at hineq hP1
  have hstep :=
    (satisfiesPropertyP1_sdsOfWord_iff (p := 3) (t := 2) (by decide) (by decide) X).mp hP1
  have hd01 : hammingDist (X 0) (X 1) = 1 := hstep.2 0
  have hd12 : hammingDist (X 1) (X 2) = 1 := hstep.2 1
  have hd20 : hammingDist (X 2) (X 0) = 1 := hstep.2 2
  obtain ⟨c₁, hne01, heq01⟩ := eq_outside_of_hammingDist_eq_one hd01
  obtain ⟨c₂, hne12, heq12⟩ := eq_outside_of_hammingDist_eq_one hd12
  obtain ⟨c₃, _, heq20⟩ := eq_outside_of_hammingDist_eq_one hd20
  have hc12 : c₁ = c₂ := by
    by_contra hne_c
    have hd_c1 : X 2 c₁ ≠ X 0 c₁ := by
      rw [← heq12 c₁ hne_c]
      exact hne01.symm
    have hd_c2 : X 2 c₂ ≠ X 0 c₂ := by
      rw [heq01 c₂ (Ne.symm hne_c)]
      exact hne12.symm
    by_cases h13 : c₁ = c₃
    · exact hd_c2 (heq20 c₂ (by omega))
    · exact hd_c1 (heq20 c₁ h13)
  subst hc12
  have hupd : ∀ i : Fin 3, X i = Function.update (X 0) c₁ (X i c₁) := by
    intro i
    ext j
    by_cases hj : j = c₁
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      fin_cases i
      · rfl
      · exact (heq01 j hj).symm
      · exact (heq12 j hj).symm.trans (heq01 j hj).symm
  have hinj_val : Function.Injective (fun i : Fin 3 ↦ X i c₁) := by
    intro i j hij_val
    dsimp only at hij_val
    by_contra hij_ne
    have hX_eq : X i = X j := by rw [hupd i, hupd j, hij_val]
    have hS_neck : Necklace.mk (sdsOfWord 3 2 (X i)) = Necklace.mk (sdsOfWord 3 2 (X j)) :=
      congrArg (fun w ↦ Necklace.mk (sdsOfWord 3 2 w)) hX_eq
    exact hineq hij_ne hS_neck
  have hsurj_val : Function.Surjective (fun i : Fin 3 ↦ X i c₁) := by
    have hcard : Fintype.card (Fin 3) = Fintype.card (ZMod 3) := by decide
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_val, hcard⟩ |>.2
  obtain ⟨a, b, hab_ne, hab_neck⟩ := exists_update_pair_same_necklace_three (X 0) c₁
  obtain ⟨i₁, hi₁⟩ := hsurj_val a
  obtain ⟨i₂, hi₂⟩ := hsurj_val b
  dsimp only at hi₁ hi₂
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hab_ne (by rw [← hi₁, ← hi₂, h])
  apply hineq hi_ne
  rw [necklace_sdsOfWord_eq_iff (by decide : 1 ≤ 2), hupd i₁, hupd i₂, hi₁, hi₂]
  exact hab_neck

/-- Companion `sdsExtend` formulation of `not_exists_ternary_period9_P1` on
`Fin (3 * 3) → ZMod 3`. -/
theorem not_exists_ternary_period9_sdsExtend_P1 :
    ¬ ∃ S : Fin 3 → Fin (3 * 3) → ZMod 3,
      (∀ i : Fin 3, ∃ X : Fin 3 → ZMod 3, S i = sdsExtend 3 X) ∧
      Pairwise (fun i j ↦ Necklace.mk (S i) ≠ Necklace.mk (S j)) ∧
      SatisfiesPropertyP1 3 2 3 (fun i j ↦ S i (Fin.cast rfl j)) := by
  rintro ⟨S, hcan, hineq, hP1⟩
  apply not_exists_ternary_period9_P1
  choose X hX using hcan
  refine ⟨fun i j ↦ S i (Fin.cast rfl j), fun i ↦ ⟨X i, ?_⟩, hineq, hP1⟩
  ext j
  dsimp only
  rw [hX i]
  exact sdsExtend_cast_eq_sdsOfWord (t := 2) (by decide) (X i) j

/-- There is no `IsRecursiveSeedArrangement` at `p = 3, t = 2` (period `9`). -/
theorem not_exists_recursiveSeedArrangement_three_two :
    ¬ ∃ X : Fin (3 ^ (3 ^ (2 - 1) - 2)) → Fin (3 ^ (2 - 1)) → ZMod 3,
      IsRecursiveSeedArrangement 3 2 X := by
  rintro ⟨X, hX⟩
  apply not_exists_ternary_period9_P1
  refine ⟨fun i ↦ sdsOfWord 3 2 (X i), fun i ↦ ⟨X i, rfl⟩, ?_, hX.satisfiesPropertyP1⟩
  rcases isRecursiveSeedArrangement_iff.mp hX with ⟨_, _, hineq, _⟩
  intro i j hij
  dsimp only
  rw [ne_eq, necklace_sdsOfWord_eq_iff (by decide : 1 ≤ 2)]
  exact hineq hij

end TernaryPeriod9Impossibility

/-! ### Difference-Sequence Construction and `m = 4, n = 4` Initial Arrangement -/

section DifferenceSequences

/-- Difference sequence `(x₁, x₂ - x₁, …, x_{n-1} - x_{n-2}, 1 - x_{n-1})` associated with a
zero-starting seed word `X : Fin n → ZMod m` (`X 0 = 0`). -/
def diffSeqOfWord {m n : ℕ} (X : Fin n → ZMod m) : Fin n → ZMod m :=
  fun j ↦ (if h : j.1 + 1 < n then X ⟨j.1 + 1, h⟩ else 1) - (if j.1 = 0 then 0 else X j)

/-- Defining equation for `diffSeqOfWord`. -/
theorem diffSeqOfWord_def {m n : ℕ} (X : Fin n → ZMod m) :
    diffSeqOfWord X = fun j ↦
      (if h : j.1 + 1 < n then X ⟨j.1 + 1, h⟩ else 1) - (if j.1 = 0 then 0 else X j) := by rfl

/-- Coordinate evaluation of `diffSeqOfWord`. -/
@[simp, grind =]
theorem diffSeqOfWord_apply {m n : ℕ} (X : Fin n → ZMod m) (j : Fin n) :
    diffSeqOfWord X j =
      (if h : j.1 + 1 < n then X ⟨j.1 + 1, h⟩ else 1) - (if j.1 = 0 then 0 else X j) := by rfl

/-- Zero-starting seed word recovered by prefix summation `k ↦ ∑_{i < k} d_i` from a difference
sequence `d : Fin n → ZMod m`. -/
def wordOfDiffSeq {m n : ℕ} (d : Fin n → ZMod m) : Fin n → ZMod m :=
  fun k ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k.1), d i

/-- Defining equation for `wordOfDiffSeq`. -/
theorem wordOfDiffSeq_def {m n : ℕ} (d : Fin n → ZMod m) :
    wordOfDiffSeq d = fun k ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k.1), d i := by rfl

/-- Coordinate evaluation of `wordOfDiffSeq`. -/
@[simp, grind =]
theorem wordOfDiffSeq_apply {m n : ℕ} (d : Fin n → ZMod m) (k : Fin n) :
    wordOfDiffSeq d k = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k.1), d i := by rfl

private lemma diffSeqOfWord_eq_seedCyclicDiff {m n : ℕ} (hn : 0 < n) {X : Fin n → ZMod m}
    (hX0 : X ⟨0, hn⟩ = 0) :
    diffSeqOfWord X = seedCyclicDiff X := by
  ext j
  simp only [diffSeqOfWord_apply, seedCyclicDiff, hn, ↓reduceDIte, hX0, zero_add]
  by_cases hj0 : j.1 = 0
  · have hjeq : j = ⟨0, hn⟩ := Fin.ext hj0
    subst hjeq
    simp only [↓reduceIte, hX0]
    split_ifs <;> ring
  · simp only [hj0, ↓reduceIte]
    split_ifs <;> rfl

private lemma sum_filter_lt_diffSeqOfWord {m n : ℕ} (hn : 0 < n) {X : Fin n → ZMod m}
    (hX0 : X ⟨0, hn⟩ = 0) :
    ∀ k : ℕ, (hk : k ≤ n) →
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < k), diffSeqOfWord X i) =
        if hkn : k < n then X ⟨k, hkn⟩ else 1 := by
  intro k hk
  induction k with
  | zero =>
    simp [hn, hX0]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hsplit : Finset.univ.filter (fun i : Fin n ↦ i.1 < k + 1) =
        insert (⟨k, hk_lt⟩ : Fin n) (Finset.univ.filter (fun i : Fin n ↦ i.1 < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hk_lt⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < k) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih (Nat.le_of_lt hk_lt)]
    simp only [hk_lt, ↓reduceDIte, diffSeqOfWord_apply]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, hX0, sub_zero, add_zero]
    · simp only [hk0, ↓reduceIte, sub_add_cancel]

/-- The entries of `diffSeqOfWord X` for any zero-starting word `X : Fin n → ZMod m` (`0 < n`,
`X 0 = 0`) sum to `1` in `ZMod m`. -/
theorem sum_diffSeqOfWord {m n : ℕ} (hn : 0 < n) {X : Fin n → ZMod m} (hX0 : X ⟨0, hn⟩ = 0) :
    ∑ j : Fin n, diffSeqOfWord X j = 1 := by
  have h := sum_filter_lt_diffSeqOfWord hn hX0 n le_rfl
  have huniv : Finset.univ.filter (fun i : Fin n ↦ i.1 < n) = Finset.univ := by
    ext i; simp
  simpa [huniv] using h

/-- Every word reconstructed via `wordOfDiffSeq` has initial entry `0`. -/
theorem wordOfDiffSeq_zero {m n : ℕ} (hn : 0 < n) (d : Fin n → ZMod m) :
    wordOfDiffSeq d ⟨0, hn⟩ = 0 := by
  simp [wordOfDiffSeq_apply]

/-- Prefix summation `wordOfDiffSeq` is a left inverse to `diffSeqOfWord` on zero-starting
words. -/
@[simp]
theorem wordOfDiffSeq_diffSeqOfWord {m n : ℕ} (hn : 0 < n) {X : Fin n → ZMod m}
    (hX0 : X ⟨0, hn⟩ = 0) :
    wordOfDiffSeq (diffSeqOfWord X) = X := by
  ext k
  rw [wordOfDiffSeq_apply]
  have h := sum_filter_lt_diffSeqOfWord hn hX0 k.1 (Nat.le_of_lt k.2)
  simpa [k.2] using h

/-- Taking differences `diffSeqOfWord` is a right inverse to `wordOfDiffSeq` on unit-sum
sequences. -/
@[simp]
theorem diffSeqOfWord_wordOfDiffSeq {m n : ℕ} {d : Fin n → ZMod m}
    (hd : ∑ j : Fin n, d j = 1) :
    diffSeqOfWord (wordOfDiffSeq d) = d := by
  ext j
  rw [diffSeqOfWord_apply]
  have hprev : (if j.1 = 0 then (0 : ZMod m) else wordOfDiffSeq d j) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1), d i := by
    split_ifs with hj0
    · rw [hj0]; simp
    · rfl
  rw [hprev]
  by_cases hj1 : j.1 + 1 < n
  · simp only [hj1, ↓reduceDIte, wordOfDiffSeq_apply]
    have hsplit : Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1 + 1) =
        insert j (Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : j ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    ring
  · simp only [hj1, ↓reduceDIte]
    have hj_eq : j.1 + 1 = n := by omega
    have huniv : (Finset.univ : Finset (Fin n)) =
        insert j (Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
        true_iff]
      have := i.2
      omega
    have hnotmem : j ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1) := by simp
    have hsum_ins : d j + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1), d i = 1 := by
      rw [← Finset.sum_insert hnotmem, ← huniv, hd]
    linear_combination -hsum_ins

/-- Canonical equivalence between zero-starting length-`n` words over `ZMod m` and unit-sum
length-`n` difference sequences over `ZMod m` (`0 < n`). -/
def zeroInitWordEquivDiffSeq {m n : ℕ} (hn : 0 < n) :
    {X : Fin n → ZMod m // X ⟨0, hn⟩ = 0} ≃ {d : Fin n → ZMod m // ∑ j : Fin n, d j = 1} where
  toFun X := ⟨diffSeqOfWord X.1, sum_diffSeqOfWord hn X.2⟩
  invFun d := ⟨wordOfDiffSeq d.1, wordOfDiffSeq_zero hn d.1⟩
  left_inv X := Subtype.ext (wordOfDiffSeq_diffSeqOfWord hn X.2)
  right_inv d := Subtype.ext (diffSeqOfWord_wordOfDiffSeq d.2)

/-- Forward evaluation of `zeroInitWordEquivDiffSeq`. -/
@[simp]
theorem zeroInitWordEquivDiffSeq_apply {m n : ℕ} (hn : 0 < n)
    (X : {X : Fin n → ZMod m // X ⟨0, hn⟩ = 0}) :
    (zeroInitWordEquivDiffSeq hn X).1 = diffSeqOfWord X.1 := by rfl

/-- Inverse evaluation of `zeroInitWordEquivDiffSeq`. -/
@[simp]
theorem zeroInitWordEquivDiffSeq_symm_apply {m n : ℕ} (hn : 0 < n)
    (d : {d : Fin n → ZMod m // ∑ j : Fin n, d j = 1}) :
    ((zeroInitWordEquivDiffSeq hn).symm d).1 = wordOfDiffSeq d.1 := by rfl

/-- For `0 < n` and `[NeZero m]`, there are `m ^ (n - 1)` length-`n` difference sequences over
`ZMod m` summing to `1`. -/
theorem card_diffSeq {m n : ℕ} [NeZero m] (hn : 0 < n) :
    Fintype.card {d : Fin n → ZMod m // ∑ j : Fin n, d j = 1} = m ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [← Fintype.card_congr (zeroInitWordEquivDiffSeq hn)]
  let eTail : {X : Fin (k + 1) → ZMod m // X ⟨0, hn⟩ = 0} ≃ (Fin k → ZMod m) :=
    { toFun := fun X i ↦ X.1 i.succ
      invFun := fun Y ↦ ⟨Fin.cons 0 Y, rfl⟩
      left_inv := fun X ↦ Subtype.ext <| by
        ext j
        cases j using Fin.cases with
        | zero => exact X.2.symm
        | succ i => rfl
      right_inv := fun Y ↦ by ext i; rfl }
  rw [Fintype.card_congr eTail, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rfl

/-- For `m = 4, n = 4`, there are `64` difference sequences in `Fin 4 → ZMod 4` summing to `1`. -/
theorem card_diffSeq_four :
    Fintype.card {d : Fin 4 → ZMod 4 // ∑ j : Fin 4, d j = 1} = 64 :=
  card_diffSeq (m := 4) (n := 4) (by decide)

/-- Two zero-starting seed words `X, Y : Fin n → ZMod m` (`1 < m`, `0 < n`) generate cyclically
equivalent self-dual sequences `sdsExtend m X` and `sdsExtend m Y` if and only if their difference
sequences `diffSeqOfWord X` and `diffSeqOfWord Y` are cyclic shifts of one another. -/
theorem necklace_sdsExtend_eq_iff_necklace_diffSeqOfWord {m n : ℕ} (hm : 1 < m) (hn : 0 < n)
    {X Y : Fin n → ZMod m} (hX0 : X ⟨0, hn⟩ = 0) (hY0 : Y ⟨0, hn⟩ = 0) :
    Necklace.mk (sdsExtend m X) = Necklace.mk (sdsExtend m Y) ↔
      Necklace.mk (diffSeqOfWord X) = Necklace.mk (diffSeqOfWord Y) := by
  have : NeZero m := ⟨by omega⟩
  rw [diffSeqOfWord_eq_seedCyclicDiff hn hX0, diffSeqOfWord_eq_seedCyclicDiff hn hY0]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_leftCyclicShift_seedCyclicDiff_of_necklace_eq hm hn h
    exact necklace_mk_eq_mk_iff_leftCyclicShift.mpr ⟨k, hk⟩
  · intro h
    obtain ⟨k, hk⟩ := necklace_mk_eq_mk_iff_leftCyclicShift.mp h
    have hmn : 0 < m * n := Nat.mul_pos (by omega) hn
    let A := leftCyclicShift (m * n) k (sdsExtend m X)
    let B := sdsExtend m Y
    have hstepX := leftCyclicShift_sdsExtend (by omega) hn X
    obtain ⟨hdiffA, hstepA⟩ := sdsStepDiff_leftCyclicShift (by omega) hn hstepX k
    rw [sdsStepDiff_sdsExtend_eq_seedCyclicDiff hm hn, hk] at hdiffA
    have hdiffB := sdsStepDiff_sdsExtend_eq_seedCyclicDiff hm hn Y
    have hdiff_eq : sdsStepDiff (by omega) hn A = sdsStepDiff (by omega) hn B :=
      hdiffA.trans hdiffB.symm
    have hstepA' : leftCyclicShift (m * n) n A = fun j ↦ A j + 1 := hstepA
    have hstepB' : leftCyclicShift (m * n) n B = fun j ↦ B j + 1 :=
      leftCyclicShift_sdsExtend (by omega) hn Y
    let c : ZMod m := B ⟨0, hmn⟩ - A ⟨0, hmn⟩
    have hbase : ∀ r : ℕ, (hr : r < n) →
        B ⟨r, lt_of_lt_of_le hr (Nat.le_mul_of_pos_left n (by omega))⟩ =
          A ⟨r, lt_of_lt_of_le hr (Nat.le_mul_of_pos_left n (by omega))⟩ + c := by
      intro r hr
      induction r with
      | zero => dsimp [c]; ring
      | succ r ih =>
        have hr_lt : r < n := Nat.lt_of_succ_lt hr
        have hstep_r := congrFun hdiff_eq ⟨r, hr_lt⟩
        simp only [sdsStepDiff] at hstep_r
        have hr1_mn : r + 1 < m * n := lt_of_lt_of_le hr (Nat.le_mul_of_pos_left n (by omega))
        have hf : (⟨(r + 1) % (m * n), Nat.mod_lt _ hmn⟩ : Fin (m * n)) = ⟨r + 1, hr1_mn⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hr1_mn)
        rw [hf] at hstep_r
        linear_combination -hstep_r + ih hr_lt
    have hall : ∀ q : ℕ, ∀ r : ℕ, (hr : r < n) → (hqr : q * n + r < m * n) →
        B ⟨q * n + r, hqr⟩ = A ⟨q * n + r, hqr⟩ + c := by
      intro q
      induction q with
      | zero =>
        intro r hr hqr
        simpa only [Nat.zero_mul, Nat.zero_add] using hbase r hr
      | succ q ih =>
        intro r hr hqr
        have hsum_lt : q * n + r + n < m * n := by
          have h := hqr; rw [Nat.succ_mul] at h; omega
        have hqr' : q * n + r < m * n := by omega
        have hA_q := congrFun hstepA' ⟨q * n + r, hqr'⟩
        have hB_q := congrFun hstepB' ⟨q * n + r, hqr'⟩
        rw [leftCyclicShift_apply] at hA_q hB_q
        have hidx : (⟨(q * n + r + n) % (m * n), Nat.mod_lt _ hmn⟩ : Fin (m * n)) =
            ⟨(q + 1) * n + r, hqr⟩ := by
          apply Fin.ext
          dsimp only
          rw [Nat.mod_eq_of_lt hsum_lt, Nat.succ_mul]
          omega
        rw [hidx] at hA_q hB_q
        rw [hB_q, ih r hr hqr', hA_q]
        ring
    have hiterA : ∀ t : ℕ, leftCyclicShift (m * n) (t * n) A = fun j ↦ A j + (t : ZMod m) := by
      intro t
      induction t with
      | zero =>
        ext j
        rw [Nat.zero_mul, leftCyclicShift_zero, Nat.cast_zero, add_zero]
      | succ t ih =>
        rw [Nat.succ_mul, leftCyclicShift_add, hstepA']
        ext j
        have hj := congrFun ih j
        rw [leftCyclicShift_apply] at hj ⊢
        rw [hj]
        push_cast
        ring
    have hshift_c : leftCyclicShift (m * n) (c.val * n) A = B := by
      rw [hiterA c.val]
      ext j
      rw [ZMod.natCast_zmod_val]
      have hj_eq : (j.1 / n) * n + j.1 % n = j.1 := by
        have h := Nat.div_add_mod j.1 n; linarith [mul_comm n (j.1 / n)]
      have hlt_j : (j.1 / n) * n + j.1 % n < m * n := by rw [hj_eq]; exact j.2
      have hB_j := hall (j.1 / n) (j.1 % n) (Nat.mod_lt _ hn) hlt_j
      have hf : (⟨(j.1 / n) * n + j.1 % n, hlt_j⟩ : Fin (m * n)) = j := Fin.ext hj_eq
      rw [hf] at hB_j
      exact hB_j.symm
    have hAB : Necklace.mk A = Necklace.mk B :=
      necklace_mk_eq_mk_iff_leftCyclicShift.mpr ⟨c.val * n, hshift_c⟩
    rw [← necklace_mk_leftCyclicShift (m * n) k (sdsExtend m X)]
    exact hAB

/-- The `16` quaternary length-`4` difference sequences forming the columns of the `4 × 16`
representative array for `m = 4, n = 4`. -/
def exFourFourDiffs : Fin 16 → Fin 4 → ZMod 4 :=
  ![![0, 1, 0, 0], ![0, 1, 2, 2], ![1, 1, 2, 1], ![2, 1, 2, 0],
    ![2, 0, 3, 0], ![3, 0, 3, 3], ![2, 1, 3, 3], ![3, 1, 3, 2],
    ![3, 2, 2, 2], ![1, 0, 2, 2], ![1, 0, 1, 3], ![1, 2, 3, 3],
    ![1, 1, 0, 3], ![1, 1, 3, 0], ![0, 2, 3, 0], ![0, 3, 2, 0]]

/-- Defining equation for `exFourFourDiffs`. -/
theorem exFourFourDiffs_def :
    exFourFourDiffs =
      ![![0, 1, 0, 0], ![0, 1, 2, 2], ![1, 1, 2, 1], ![2, 1, 2, 0],
        ![2, 0, 3, 0], ![3, 0, 3, 3], ![2, 1, 3, 3], ![3, 1, 3, 2],
        ![3, 2, 2, 2], ![1, 0, 2, 2], ![1, 0, 1, 3], ![1, 2, 3, 3],
        ![1, 1, 0, 3], ![1, 1, 3, 0], ![0, 2, 3, 0], ![0, 3, 2, 0]] := by rfl

/-- Coordinate evaluation of `exFourFourDiffs`. -/
@[simp]
theorem exFourFourDiffs_apply (i : Fin 16) (c : Fin 4) :
    exFourFourDiffs i c =
      (![![0, 1, 0, 0], ![0, 1, 2, 2], ![1, 1, 2, 1], ![2, 1, 2, 0],
         ![2, 0, 3, 0], ![3, 0, 3, 3], ![2, 1, 3, 3], ![3, 1, 3, 2],
         ![3, 2, 2, 2], ![1, 0, 2, 2], ![1, 0, 1, 3], ![1, 2, 3, 3],
         ![1, 1, 0, 3], ![1, 1, 3, 0], ![0, 2, 3, 0], ![0, 3, 2, 0]] :
        Fin 16 → Fin 4 → ZMod 4) i c := by rfl

/-- The `16` quaternary length-`4` seed words generating the `16` period-`16` self-dual columns
for `m = 4, n = 4`. -/
def exFourFourSeeds : Fin 16 → Fin 4 → ZMod 4 :=
  ![![0, 0, 1, 1], ![0, 0, 1, 3], ![3, 0, 1, 3], ![2, 0, 1, 3],
    ![2, 0, 0, 3], ![1, 0, 0, 3], ![1, 3, 0, 3], ![0, 3, 0, 3],
    ![0, 3, 1, 3], ![0, 1, 1, 3], ![0, 1, 1, 2], ![0, 1, 3, 2],
    ![0, 1, 2, 2], ![0, 1, 2, 1], ![0, 0, 2, 1], ![0, 0, 3, 1]]

/-- Defining equation for `exFourFourSeeds`. -/
theorem exFourFourSeeds_def :
    exFourFourSeeds =
      ![![0, 0, 1, 1], ![0, 0, 1, 3], ![3, 0, 1, 3], ![2, 0, 1, 3],
        ![2, 0, 0, 3], ![1, 0, 0, 3], ![1, 3, 0, 3], ![0, 3, 0, 3],
        ![0, 3, 1, 3], ![0, 1, 1, 3], ![0, 1, 1, 2], ![0, 1, 3, 2],
        ![0, 1, 2, 2], ![0, 1, 2, 1], ![0, 0, 2, 1], ![0, 0, 3, 1]] := by rfl

/-- Coordinate evaluation of `exFourFourSeeds`. -/
@[simp]
theorem exFourFourSeeds_apply (i : Fin 16) (c : Fin 4) :
    exFourFourSeeds i c =
      (![![0, 0, 1, 1], ![0, 0, 1, 3], ![3, 0, 1, 3], ![2, 0, 1, 3],
         ![2, 0, 0, 3], ![1, 0, 0, 3], ![1, 3, 0, 3], ![0, 3, 0, 3],
         ![0, 3, 1, 3], ![0, 1, 1, 3], ![0, 1, 1, 2], ![0, 1, 3, 2],
         ![0, 1, 2, 2], ![0, 1, 2, 1], ![0, 0, 2, 1], ![0, 0, 3, 1]] :
        Fin 16 → Fin 4 → ZMod 4) i c := by rfl

/-- Each of the `16` difference sequences `exFourFourDiffs i` sums to `1` in `ZMod 4`, and its
prefix-sum word `wordOfDiffSeq (exFourFourDiffs i)` generates the same period-`16` self-dual
necklace as `exFourFourSeeds i`. -/
theorem exFourFourDiffs_sum_and_necklace (i : Fin 16) :
    (∑ c : Fin 4, exFourFourDiffs i c = 1) ∧
      Necklace.mk (sdsExtend 4 (wordOfDiffSeq (exFourFourDiffs i))) =
        Necklace.mk (sdsExtend 4 (exFourFourSeeds i)) := by
  have hsum : ∀ idx : Fin 16, ∑ c : Fin 4, exFourFourDiffs idx c = 1 := by decide
  have hshift : ∀ idx : Fin 16, ∀ c : Fin 4,
      exFourFourSeeds idx c =
        wordOfDiffSeq (exFourFourDiffs idx) c + exFourFourSeeds idx 0 := by decide
  refine ⟨hsum i, ?_⟩
  have heq : exFourFourSeeds i =
      fun c ↦ wordOfDiffSeq (exFourFourDiffs i) c + exFourFourSeeds i 0 := funext (hshift i)
  rw [heq, sdsExtend_add_const_eq_leftCyclicShift (by decide) (by decide),
    necklace_mk_leftCyclicShift]

private lemma hasMinimalPeriod_sdsExtend_four (X : Fin 4 → ZMod 4) :
    HasMinimalPeriod (sdsExtend 4 X) := by
  rw [hasMinimalPeriod_iff_forall_dvd]
  refine ⟨by decide, fun d hd_dvd hd_lt hfix ↦ ?_⟩
  have hd_cases : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by decide)
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨
        d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      omega
  have hiter : ∀ k : ℕ, leftCyclicShift (4 * 4) (k * d) (sdsExtend 4 X) = sdsExtend 4 X := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul, leftCyclicShift_zero]
    | succ k ih => rw [Nat.succ_mul k d, leftCyclicShift_add, hfix, ih]
  have h8 : leftCyclicShift (4 * 4) 8 (sdsExtend 4 X) = sdsExtend 4 X := by
    rcases hd_cases with rfl | rfl | rfl | rfl
    · simpa using hiter 8
    · simpa using hiter 4
    · simpa using hiter 2
    · simpa using hiter 1
  have hstep4 := leftCyclicShift_sdsExtend (by decide : 0 < 4) (by decide : 0 < 4) X
  have hadd2 : leftCyclicShift (4 * 4) 8 (sdsExtend 4 X) = fun j ↦ sdsExtend 4 X j + 2 := by
    rw [show (8 : ℕ) = 4 + 4 from rfl, leftCyclicShift_add, hstep4]
    ext j
    have hj := congrFun hstep4 j
    simp only [leftCyclicShift_apply] at hj ⊢
    rw [hj]
    ring
  rw [hadd2] at h8
  have h0 := congrFun h8 ⟨0, by decide⟩
  have h2_eq_0 : (2 : ZMod 4) = 0 := by linear_combination h0
  revert h2_eq_0
  decide

private def shiftCode4 (d : Fin 4 → ZMod 4) (r : ℕ) : ℕ :=
  (d ⟨(r + 0) % 4, by omega⟩).val +
    4 * (d ⟨(r + 1) % 4, by omega⟩).val +
    16 * (d ⟨(r + 2) % 4, by omega⟩).val

private def canonCode4 (X : Fin 4 → ZMod 4) : ℕ :=
  let d := seedCyclicDiff X
  min (shiftCode4 d 0) (min (shiftCode4 d 1) (min (shiftCode4 d 2) (shiftCode4 d 3)))

private lemma shiftCode4_leftCyclicShift (d : Fin 4 → ZMod 4) (k r : ℕ) :
    shiftCode4 (leftCyclicShift 4 k d) r = shiftCode4 d ((r + k % 4) % 4) := by
  dsimp only [shiftCode4]
  have hidx : ∀ c : ℕ, leftCyclicShift 4 k d ⟨(r + c) % 4, by omega⟩ =
      d ⟨((r + k % 4) % 4 + c) % 4, by omega⟩ := fun c ↦ by
    rw [leftCyclicShift_apply]; exact congrArg d (Fin.ext (by dsimp only; omega))
  rw [hidx 0, hidx 1, hidx 2]

private lemma canonCode4_eq_of_necklace_eq {X Y : Fin 4 → ZMod 4}
    (h : Necklace.mk (sdsExtend 4 X) = Necklace.mk (sdsExtend 4 Y)) :
    canonCode4 X = canonCode4 Y := by
  obtain ⟨k, hk⟩ := exists_leftCyclicShift_seedCyclicDiff_of_necklace_eq (by decide) (by decide) h
  dsimp only [canonCode4]
  rw [← hk]
  simp only [shiftCode4_leftCyclicShift]
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with
    hmod | hmod | hmod | hmod <;> simp only [hmod] <;> norm_num only <;> omega

private def invCode4Nat (k : ℕ) : ℕ :=
  if k < 10 then
    if k < 6 then
      if k < 3 then (if k < 2 then 0 else 15) else (if k < 5 then 14 else 12)
    else
      if k < 8 then (if k < 7 then 9 else 10) else (if k < 9 then 4 else 3)
  else
    if k < 27 then
      if k < 15 then (if k < 13 then 1 else 13) else (if k < 21 then 5 else 2)
    else
      if k < 31 then (if k < 30 then 6 else 7) else (if k < 42 then 11 else 8)

/-- The `16` period-`16` quaternary self-dual sequences `fun i ↦ sdsExtend 4 (exFourFourSeeds i)`
form an initial arrangement with wraparound shift `ℓ = 15`. -/
theorem ex_four_four_initial :
    IsInitialSDSArrangement 4 4 16 (fun i ↦ sdsExtend 4 (exFourFourSeeds i)) := by
  rw [isInitialSDSArrangement_iff]
  refine ⟨by decide, by decide, by decide, fun i ↦ ⟨exFourFourSeeds i, rfl⟩,
    fun i ↦ hasMinimalPeriod_sdsExtend_four (exFourFourSeeds i), ?_, ?_, 15, by decide, ?_⟩
  · have hleft : ∀ i : Fin 16, invCode4Nat (canonCode4 (exFourFourSeeds i)) = i.1 := by decide
    intro i j hij hneck
    have hcode := canonCode4_eq_of_necklace_eq hneck
    have hval : i.1 = j.1 := by rw [← hleft i, ← hleft j, hcode]
    exact hij (Fin.ext hval)
  · have hadj4 : ∀ s : Fin 15,
        hammingDist (exFourFourSeeds ⟨s.1, by omega⟩) (exFourFourSeeds ⟨s.1 + 1, by omega⟩) = 1 :=
      by decide
    intro i hi
    rw [hammingDist_sdsExtend (by decide : 0 < 4)]
    have h1 := hadj4 ⟨i, by omega⟩
    dsimp only at h1
    rw [h1]
  · rw [hammingDist_wrap_eq_evalWrapDist (by decide)]
    decide

/-- There exists a length-`4`, period-`256` full-period single-track Gray code over `ZMod 4`. -/
theorem ex_stgc_four_four :
    ∃ W : Fin 256 → Fin 4 → ZMod 4, IsFullPeriodSingleTrackGrayCode W :=
  (ex_four_four_initial.exists_fullPeriod_stgc (by decide)).2

end DifferenceSequences

/-! ### Quinary (`p = 5`) Initial and Recursive Seed Arrangements -/

section QuinarySeed

/-- The `125` length-`5` quinary seed words arranged as five blocks of five `5`-word groups. -/
def seedP5Blocks : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ZMod 5 :=
  ![![![![0,0,0,0,0], ![0,1,0,0,0], ![0,2,0,0,0], ![0,3,0,0,0], ![0,4,0,0,0]],
      ![![1,4,0,0,0], ![1,3,0,0,0], ![1,1,0,0,0], ![1,2,0,0,0], ![2,2,0,0,0]],
      ![![2,4,0,0,0], ![2,1,0,0,0], ![2,3,0,0,0], ![2,3,3,0,0], ![0,3,3,0,0]],
      ![![4,3,3,0,0], ![4,3,4,0,0], ![4,3,2,0,0], ![4,3,1,0,0], ![4,3,1,1,0]],
      ![![4,3,0,1,0], ![4,3,4,1,0], ![4,3,3,1,0], ![4,2,3,1,0], ![4,2,3,1,1]]],
    ![![![4,2,3,2,1], ![4,0,3,2,1], ![4,3,3,2,1], ![4,3,3,4,1], ![4,3,3,0,1]],
      ![![4,3,3,1,1], ![4,3,4,1,1], ![4,3,4,3,1], ![4,3,4,4,1], ![4,3,0,4,1]],
      ![![4,3,0,1,1], ![4,3,0,0,1], ![4,3,0,0,4], ![4,3,3,0,4], ![4,3,2,0,4]],
      ![![4,3,2,0,2], ![0,3,2,0,2], ![0,3,2,0,1], ![0,3,2,0,0], ![0,3,2,0,4]],
      ![![0,0,2,0,4], ![0,0,2,1,4], ![0,0,3,1,4], ![3,0,3,1,4], ![1,0,3,1,4]]],
    ![![![1,0,4,1,4], ![1,0,0,1,4], ![1,0,1,1,4], ![1,0,2,1,4], ![1,1,2,1,4]],
      ![![1,1,4,1,4], ![1,1,0,1,4], ![1,2,0,1,4], ![1,2,2,1,4], ![1,2,1,1,4]],
      ![![1,2,1,4,4], ![1,0,1,4,4], ![1,4,1,4,4], ![1,4,1,0,4], ![1,4,1,2,4]],
      ![![1,4,1,2,0], ![1,4,1,1,0], ![1,4,1,0,0], ![1,4,1,4,0], ![3,4,1,4,0]],
      ![![3,4,2,4,0], ![3,0,2,4,0], ![3,0,2,4,3], ![3,0,2,4,1], ![3,1,2,4,1]]],
    ![![![3,2,2,4,1], ![3,3,2,4,1], ![3,4,2,4,1], ![4,4,2,4,1], ![4,3,2,4,1]],
      ![![4,1,2,4,1], ![4,2,2,4,1], ![0,2,2,4,1], ![0,4,2,4,1], ![0,3,2,4,1]],
      ![![0,3,0,4,1], ![3,3,0,4,1], ![2,3,0,4,1], ![2,3,1,4,1], ![2,3,3,4,1]],
      ![![2,3,3,0,1], ![2,3,2,0,1], ![2,3,1,0,1], ![2,3,0,0,1], ![2,2,0,0,1]],
      ![![2,2,0,0,2], ![2,2,0,1,2], ![2,1,0,1,2], ![2,0,0,1,2], ![2,3,0,1,2]]],
    ![![![2,3,0,2,2], ![2,3,0,3,2], ![2,3,0,4,2], ![2,3,0,0,2], ![2,3,1,0,2]],
      ![![2,3,1,4,2], ![2,3,1,2,2], ![2,3,1,3,2], ![2,3,2,3,2], ![2,3,2,0,2]],
      ![![2,3,2,4,2], ![2,3,2,4,0], ![2,3,0,4,0], ![2,3,4,4,0], ![2,3,4,4,1]],
      ![![2,3,4,4,3], ![3,3,4,4,3], ![3,3,4,4,2], ![3,3,4,4,1], ![3,3,4,4,0]],
      ![![3,0,4,4,0], ![3,0,4,0,0], ![3,0,0,0,0], ![2,0,0,0,0], ![1,0,0,0,0]]]]

/-- The `125` length-`5` quinary seed words (with row `1` repaired from the printed `02000` prefix
to `01000` to match its `+1` and `+2` blocks `12111` and `23222`). -/
def seedP5PaperWords (i : Fin 125) : Fin 5 → ZMod 5 :=
  seedP5Blocks ⟨i.1 / 25, by omega⟩ ⟨(i.1 / 5) % 5, by omega⟩ ⟨i.1 % 5, by omega⟩

/-- Defining equation for `seedP5PaperWords`. -/
theorem seedP5PaperWords_def :
    seedP5PaperWords = fun i ↦
      seedP5Blocks ⟨i.1 / 25, by omega⟩ ⟨(i.1 / 5) % 5, by omega⟩ ⟨i.1 % 5, by omega⟩ := by rfl

/-- Coordinate evaluation of `seedP5PaperWords`. -/
@[simp]
theorem seedP5PaperWords_apply (i : Fin 125) (c : Fin 5) :
    seedP5PaperWords i c =
      seedP5Blocks ⟨i.1 / 25, by omega⟩ ⟨(i.1 / 5) % 5, by omega⟩ ⟨i.1 % 5, by omega⟩ c := by rfl

/-- The verbatim `15`-digit second row `020001211123222` printed in the quinary seed table. -/
def seedP5RawRow1 : Fin 15 → ZMod 5 :=
  ![0, 2, 0, 0, 0, 1, 2, 1, 1, 1, 2, 3, 2, 2, 2]

/-- Defining equation for `seedP5RawRow1`. -/
theorem seedP5RawRow1_def :
    seedP5RawRow1 = ![0, 2, 0, 0, 0, 1, 2, 1, 1, 1, 2, 3, 2, 2, 2] := by rfl

/-- Coordinate evaluation of `seedP5RawRow1`. -/
@[simp]
theorem seedP5RawRow1_apply (j : Fin 15) :
    seedP5RawRow1 j =
      (![0, 2, 0, 0, 0, 1, 2, 1, 1, 1, 2, 3, 2, 2, 2] : Fin 15 → ZMod 5) j := by rfl

/-- The raw `125` first-`5`-digit prefixes of the printed quinary table (where row `1` has prefix
`![0, 2, 0, 0, 0]`). -/
def seedP5RawWords : Fin 125 → Fin 5 → ZMod 5 :=
  Function.update seedP5PaperWords 1 ![0, 2, 0, 0, 0]

/-- Defining equation for `seedP5RawWords`. -/
theorem seedP5RawWords_def :
    seedP5RawWords = Function.update seedP5PaperWords 1 ![0, 2, 0, 0, 0] := by rfl

/-- Coordinate evaluation of `seedP5RawWords`. -/
@[simp]
theorem seedP5RawWords_apply (i : Fin 125) (c : Fin 5) :
    seedP5RawWords i c = Function.update seedP5PaperWords 1 ![0, 2, 0, 0, 0] i c := by rfl

/-- **Quinary row-`1` transcription counterexample**: the printed `15`-digit row `020001211123222`
fails the `+1` block increment (`seedP5RawRow1 6 ≠ seedP5RawRow1 1 + 1`), its second and third
`5`-digit blocks `12111` and `23222` match `![0, 1, 0, 0, 0] + 1` and `![0, 1, 0, 0, 0] + 2`, and
taking its raw `02000` prefix duplicates row `2` so `seedP5RawWords` fails pairwise necklace
distinctness and `IsInitialSDSArrangement`. -/
theorem seedP5Raw_row1_errata :
    (seedP5RawRow1 ⟨6, by decide⟩ ≠ seedP5RawRow1 ⟨1, by decide⟩ + 1) ∧
    (∀ c : Fin 5,
      seedP5RawRow1 ⟨c.1 + 5, by omega⟩ = seedP5PaperWords 1 c + 1 ∧
        seedP5RawRow1 ⟨c.1 + 10, by omega⟩ = seedP5PaperWords 1 c + 2) ∧
    (seedP5RawWords 1 = seedP5RawWords 2) ∧
    ¬ Pairwise (fun i j ↦
        Necklace.mk (sdsExtend 5 (seedP5RawWords i)) ≠
          Necklace.mk (sdsExtend 5 (seedP5RawWords j))) ∧
    ¬ IsInitialSDSArrangement 5 5 125 (fun i ↦ sdsExtend 5 (seedP5RawWords i)) := by
  have hdup : seedP5RawWords 1 = seedP5RawWords 2 := by
    ext c; fin_cases c <;> decide
  have hnpair : ¬ Pairwise (fun i j ↦
      Necklace.mk (sdsExtend 5 (seedP5RawWords i)) ≠
        Necklace.mk (sdsExtend 5 (seedP5RawWords j))) := by
    intro hpair
    exact hpair (by decide : (1 : Fin 125) ≠ 2) (by rw [hdup])
  refine ⟨by decide, by decide, hdup, hnpair, ?_⟩
  rw [isInitialSDSArrangement_iff]
  rintro ⟨_, _, _, _, _, hpair, _⟩
  exact hnpair hpair

private def shiftCode5 (d : Fin 5 → ZMod 5) (r : ℕ) : ℕ :=
  (d ⟨(r + 0) % 5, by omega⟩).val +
    5 * (d ⟨(r + 1) % 5, by omega⟩).val +
    25 * (d ⟨(r + 2) % 5, by omega⟩).val +
    125 * (d ⟨(r + 3) % 5, by omega⟩).val

private def canonCode5 (X : Fin 5 → ZMod 5) : ℕ :=
  let d := seedCyclicDiff X
  min (shiftCode5 d 0) (min (shiftCode5 d 1) (min (shiftCode5 d 2)
    (min (shiftCode5 d 3) (shiftCode5 d 4))))

private lemma shiftCode5_leftCyclicShift (d : Fin 5 → ZMod 5) (k r : ℕ) :
    shiftCode5 (leftCyclicShift 5 k d) r = shiftCode5 d ((r + k % 5) % 5) := by
  dsimp only [shiftCode5]
  have hidx : ∀ c : ℕ, leftCyclicShift 5 k d ⟨(r + c) % 5, by omega⟩ =
      d ⟨((r + k % 5) % 5 + c) % 5, by omega⟩ := fun c ↦ by
    rw [leftCyclicShift_apply]; exact congrArg d (Fin.ext (by dsimp only; omega))
  rw [hidx 0, hidx 1, hidx 2, hidx 3]

private lemma canonCode5_eq_of_necklace_eq {X Y : Fin 5 → ZMod 5}
    (h : Necklace.mk (sdsExtend 5 X) = Necklace.mk (sdsExtend 5 Y)) :
    canonCode5 X = canonCode5 Y := by
  obtain ⟨k, hk⟩ := exists_leftCyclicShift_seedCyclicDiff_of_necklace_eq (by decide) (by decide) h
  dsimp only [canonCode5]
  rw [← hk]
  simp only [shiftCode5_leftCyclicShift]
  rcases (by omega : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) with
    hmod | hmod | hmod | hmod | hmod <;> simp only [hmod] <;> norm_num only <;> omega

private def invCode5Nat (k : ℕ) : ℕ :=
  if k < 91 then
    if k < 39 then
      if k < 19 then
        if k < 9 then
          if k < 4 then (if k < 2 then 0 else if k < 3 then 122 else 123)
          else if k < 7 then (if k < 6 then 124 else 16) else (if k < 8 then 10 else 5)
        else if k < 13 then
          if k < 11 then (if k < 10 then 4 else 15) else (if k < 12 then 12 else 6)
        else if k < 16 then (if k < 15 then 3 else 9) else (if k < 17 then 8 else 2)
      else if k < 29 then
        if k < 24 then
          if k < 21 then (if k < 20 then 17 else 7) else (if k < 23 then 1 else 18)
        else if k < 27 then (if k < 26 then 11 else 116) else (if k < 28 then 117 else 118)
      else if k < 33 then
        if k < 31 then (if k < 30 then 119 else 115) else (if k < 32 then 96 else 114)
      else if k < 36 then (if k < 35 then 113 else 95) else (if k < 37 then 90 else 89)
    else if k < 63 then
      if k < 49 then
        if k < 43 then (if k < 40 then 35 else if k < 41 then 13 else 106)
        else if k < 47 then (if k < 44 then 58 else 42) else (if k < 48 then 121 else 52)
      else if k < 56 then
        if k < 53 then (if k < 52 then 33 else 82) else (if k < 55 then 14 else 94)
      else if k < 59 then (if k < 57 then 103 else 93) else (if k < 61 then 31 else 100)
    else if k < 74 then
      if k < 69 then
        if k < 67 then (if k < 64 then 83 else 84) else (if k < 68 then 66 else 47)
      else if k < 72 then (if k < 71 then 46 else 37) else (if k < 73 then 85 else 45)
    else if k < 84 then
      if k < 81 then (if k < 79 then 36 else 30) else (if k < 83 then 98 else 24)
    else if k < 88 then (if k < 87 then 61 else 76) else (if k < 89 then 62 else 86)
  else if k < 173 then
    if k < 114 then
      if k < 98 then
        if k < 94 then (if k < 92 then 56 else if k < 93 then 55 else 48)
        else if k < 96 then (if k < 95 then 54 else 19) else (if k < 97 then 60 else 81)
      else if k < 109 then
        if k < 107 then (if k < 104 then 43 else 22) else (if k < 108 then 20 else 59)
      else if k < 112 then (if k < 111 then 38 else 21) else (if k < 113 then 78 else 67)
    else if k < 159 then
      if k < 121 then
        if k < 117 then (if k < 116 then 120 else 23) else (if k < 118 then 75 else 51)
      else if k < 124 then (if k < 122 then 29 else 28) else (if k < 156 then 27 else 99)
    else if k < 168 then
      if k < 164 then (if k < 163 then 97 else 109) else (if k < 167 then 104 else 110)
    else if k < 171 then (if k < 169 then 105 else 102) else (if k < 172 then 108 else 107)
  else if k < 217 then
    if k < 193 then
      if k < 188 then
        if k < 184 then (if k < 183 then 101 else 91) else (if k < 187 then 92 else 71)
      else if k < 191 then (if k < 189 then 88 else 87) else (if k < 192 then 70 else 65)
    else if k < 209 then
      if k < 197 then (if k < 196 then 64 else 111) else (if k < 208 then 80 else 57)
    else if k < 212 then (if k < 211 then 112 else 69) else (if k < 213 then 77 else 68)
  else if k < 344 then
    if k < 248 then
      if k < 237 then (if k < 224 then 74 else 25) else (if k < 244 then 72 else 39)
    else if k < 312 then (if k < 249 then 32 else 26) else (if k < 324 then 73 else 79)
  else if k < 368 then
    if k < 349 then (if k < 348 then 63 else 41) else (if k < 364 then 40 else 34)
  else if k < 373 then (if k < 369 then 53 else 44) else (if k < 468 then 50 else 49)

private lemma seedP5PaperWords_pairwise_necklace :
    Pairwise (fun i j ↦
      Necklace.mk (sdsExtend 5 (seedP5PaperWords i)) ≠
        Necklace.mk (sdsExtend 5 (seedP5PaperWords j))) := by
  have hleft : ∀ i : Fin 125, invCode5Nat (canonCode5 (seedP5PaperWords i)) = i.1 := by decide
  intro i j hij hneck
  have hcode := canonCode5_eq_of_necklace_eq hneck
  have hval : i.1 = j.1 := by rw [← hleft i, ← hleft j, hcode]
  exact hij (Fin.ext hval)

private lemma seedP5PaperWords_cyclic_unit_step :
    ∀ i : Fin 125,
      hammingDist (seedP5PaperWords i)
        (seedP5PaperWords ⟨(i.1 + 1) % 125, Nat.mod_lt _ (by decide)⟩) = 1 := by
  decide

/-- The `125` period-`25` quinary self-dual sequences `fun i ↦ sdsExtend 5 (seedP5PaperWords i)`
form an initial arrangement with wraparound shift `ℓ = 24`. -/
theorem seedP5_initial :
    IsInitialSDSArrangement 5 5 125 (fun i ↦ sdsExtend 5 (seedP5PaperWords i)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [isInitialSDSArrangement_iff]
  refine ⟨by decide, by decide, by decide, fun i ↦ ⟨seedP5PaperWords i, rfl⟩,
    fun i ↦ period_sdsExtend_prime_pow 5 (n := 2) (by decide) (seedP5PaperWords i),
    seedP5PaperWords_pairwise_necklace, ?_, 24, by decide, ?_⟩
  · intro i hi
    rw [hammingDist_sdsExtend (by decide : 0 < 5)]
    have h1 := seedP5PaperWords_cyclic_unit_step ⟨i, Nat.lt_of_succ_lt hi⟩
    have hf : (⟨(i + 1) % 125, Nat.mod_lt _ (by decide)⟩ : Fin 125) = ⟨i + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rw [hf] at h1
    rw [h1, mul_one]
  · rw [hammingDist_wrap_eq_evalWrapDist (by decide)]
    decide

/-- The `125` period-`25` quinary self-dual words `fun i ↦ sdsOfWord 5 2 (seedP5PaperWords i)`
satisfy Property `(P1)`. -/
theorem seedP5_P1 :
    SatisfiesPropertyP1 5 2 125 (fun i ↦ sdsOfWord 5 2 (seedP5PaperWords i)) :=
  (satisfiesPropertyP1_sdsOfWord_iff (p := 5) (t := 2) (by decide) (by decide)
    seedP5PaperWords).mpr ⟨by decide, seedP5PaperWords_cyclic_unit_step⟩

/-- The `125` period-`25` quinary self-dual words `fun i ↦ sdsOfWord 5 2 (seedP5PaperWords i)`
satisfy Property `(P2)`. -/
theorem seedP5_P2 :
    SatisfiesPropertyP2 5 2 125 (fun i ↦ sdsOfWord 5 2 (seedP5PaperWords i)) := by
  rw [satisfiesPropertyP2_sdsOfWord_iff_of_unit_step (p := 5) (t := 2) (by decide) (by decide)
    seedP5PaperWords_cyclic_unit_step]
  intro c
  fin_cases c
  · exact ⟨4, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨12, by decide⟩
  · exact ⟨18, by decide⟩
  · exact ⟨23, by decide⟩

/-- There exists a length-`5`, period-`3125` full-period single-track Gray code over `ZMod 5`. -/
theorem ex_stgc_five_five :
    ∃ W : Fin 3125 → Fin 5 → ZMod 5, IsFullPeriodSingleTrackGrayCode W :=
  (seedP5_initial.exists_fullPeriod_stgc (by decide)).2

/-- Reflection-negation of `seedP5PaperWords`, sending coordinate `c` to
`- seedP5PaperWords i (4 - c)` so that `X 124 = ![0, 0, 0, 0, 4]` aligns with the canonical
recursive seed boundary convention. -/
def seedP5RecursiveWords (i : Fin 125) (c : Fin 5) : ZMod 5 :=
  - seedP5PaperWords i ⟨4 - c.1, by omega⟩

/-- Defining equation for `seedP5RecursiveWords`. -/
theorem seedP5RecursiveWords_def :
    seedP5RecursiveWords = fun i c ↦ - seedP5PaperWords i ⟨4 - c.1, by omega⟩ := by rfl

/-- Coordinate evaluation of `seedP5RecursiveWords`. -/
@[simp]
theorem seedP5RecursiveWords_apply (i : Fin 125) (c : Fin 5) :
    seedP5RecursiveWords i c = - seedP5PaperWords i ⟨4 - c.1, by omega⟩ := by rfl

private def revNeg25 (S : Fin (5 * 5) → ZMod 5) : Fin (5 * 5) → ZMod 5 :=
  fun j ↦ - S ⟨24 - j.1, by omega⟩

private lemma revNeg25_involutive (S : Fin (5 * 5) → ZMod 5) :
    revNeg25 (revNeg25 S) = S := by
  ext j
  simp only [revNeg25, neg_neg]
  exact congrArg S (Fin.ext (by dsimp only; omega))

private lemma necklace_revNeg25_congr {u v : Fin (5 * 5) → ZMod 5}
    (h : Necklace.mk u = Necklace.mk v) :
    Necklace.mk (revNeg25 u) = Necklace.mk (revNeg25 v) := by
  obtain ⟨k, hk⟩ := necklace_mk_eq_mk_iff_leftCyclicShift.mp h
  rw [← hk]
  let r := k % 25
  let k' := (25 - r) % 25
  refine necklace_mk_eq_mk_iff_leftCyclicShift.mpr ⟨k', ?_⟩
  ext j
  simp only [leftCyclicShift_apply, revNeg25, neg_inj]
  exact congrArg u (Fin.ext (by dsimp only [r, k']; omega))

private lemma necklace_sdsExtend_revNeg_five (X : Fin 5 → ZMod 5) :
    Necklace.mk (sdsExtend 5 (fun c : Fin 5 ↦ - X ⟨4 - c.1, by omega⟩)) =
      Necklace.mk (revNeg25 (sdsExtend 5 X)) := by
  rw [← necklace_mk_leftCyclicShift (5 * 5) 5]
  apply congrArg Necklace.mk
  rw [leftCyclicShift_sdsExtend (by decide) (by decide)]
  ext j
  simp only [sdsExtend_apply_of_pos (by decide : 0 < 5), revNeg25]
  have hmod : (24 - j.1) % 5 = 4 - j.1 % 5 := by omega
  have hdiv : (24 - j.1) / 5 = 4 - j.1 / 5 := by omega
  have hf : (⟨(24 - j.1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
      ⟨4 - j.1 % 5, by omega⟩ := Fin.ext hmod
  rw [hf, hdiv]
  have hq_le : j.1 / 5 ≤ 4 := by omega
  have hcast : ((4 - j.1 / 5 : ℕ) : ZMod 5) = 4 - ((j.1 / 5 : ℕ) : ZMod 5) := by
    rw [Nat.cast_sub hq_le]; rfl
  rw [hcast]
  have h4 : (- (4 : ZMod 5)) = (1 : ZMod 5) := by decide
  linear_combination -h4

/-- The `125` reflection-negated quinary seed words `seedP5RecursiveWords` form a recursive seed
arrangement at `p = 5, t = 2`. -/
theorem isRecursiveSeedArrangement_seedP5RecursiveWords :
    IsRecursiveSeedArrangement 5 2 seedP5RecursiveWords := by
  rw [isRecursiveSeedArrangement_iff]
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, 122, by decide, ⟨1, by decide, ?_, ?_⟩, ?_⟩
  · intro i j hij hneck
    have h1 := (necklace_sdsExtend_revNeg_five (seedP5PaperWords i)).symm.trans
      (hneck.trans (necklace_sdsExtend_revNeg_five (seedP5PaperWords j)))
    have h2 := necklace_revNeg25_congr h1
    rw [revNeg25_involutive, revNeg25_involutive] at h2
    exact seedP5PaperWords_pairwise_necklace hij h2
  · intro i
    set i' : Fin 125 := ⟨(i.1 + 1) % 125, Nat.mod_lt _ (by decide)⟩
    have hrev : hammingDist (seedP5RecursiveWords i) (seedP5RecursiveWords i') =
        hammingDist (seedP5PaperWords i) (seedP5PaperWords i') := by
      change (Finset.univ.filter (fun c : Fin 5 ↦
          seedP5RecursiveWords i c ≠ seedP5RecursiveWords i' c)).card =
        (Finset.univ.filter (fun c : Fin 5 ↦
          seedP5PaperWords i c ≠ seedP5PaperWords i' c)).card
      refine Finset.card_bij (fun c _ ↦ ⟨4 - c.1, by omega⟩) ?_ ?_ ?_
      · intro c hc
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, seedP5RecursiveWords_apply,
          ne_eq, neg_inj] using hc
      · intro c₁ _ c₂ _ heq
        have hv : 4 - c₁.1 = 4 - c₂.1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        refine ⟨⟨4 - c.1, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, seedP5RecursiveWords_apply,
          ne_eq, neg_inj]
        have hf : (⟨4 - (4 - c.1), by omega⟩ : Fin 5) = c := Fin.ext (by dsimp only; omega)
        rwa [hf]
    change hammingDist (seedP5RecursiveWords i) (seedP5RecursiveWords i') = 1
    rw [hrev]
    exact seedP5PaperWords_cyclic_unit_step i
  · ext c; fin_cases c <;> decide
  · intro c; fin_cases c <;> decide
  · intro c; fin_cases c <;> decide
  · intro c; fin_cases c <;> decide
  · intro c
    fin_cases c
    · exact ⟨23, by decide, by decide, by decide, by decide⟩
    · exact ⟨18, by decide, by decide, by decide, by decide⟩
    · exact ⟨12, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, by decide, by decide, by decide, by decide⟩
    · exact ⟨4, by decide, by decide, by decide, by decide⟩

/-- Existence of a recursive seed arrangement `IsRecursiveSeedArrangement 5 2` at
`p = 5, t = 2`. -/
theorem exists_recursiveSeedArrangement_five_two :
    ∃ X : Fin (5 ^ (5 ^ (2 - 1) - 2)) → Fin (5 ^ (2 - 1)) → ZMod 5,
      IsRecursiveSeedArrangement 5 2 X :=
  ⟨seedP5RecursiveWords, isRecursiveSeedArrangement_seedP5RecursiveWords⟩

end QuinarySeed

end Papers.arxiv_2607_13588
