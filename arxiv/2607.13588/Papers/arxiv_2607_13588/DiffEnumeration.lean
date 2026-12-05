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

public import Papers.arxiv_2607_13588.ExamplesAndDiff

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# General Periodicity and Enumeration of Difference Sequences and Period-`m²` Self-Dual Sequences

This module formalizes the general alphabet-size (`m ≥ 2`) periodicity and enumeration results
for unit-sum difference sequences and canonical period-`m²` self-dual sequences, together with the
consecutive-column common length-`2` subsequence property for the `m = 4, n = 4` representative
array, from Section 3.2 of Tuvi Etzion, *"Optimal Non-Binary Single-Track Gray Code"*
(`arXiv:2607.13588v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_13588.hasMinimalPeriod_of_sum_eq_one`:
  every length-`m` difference sequence over `ZMod m` (`1 < m`) summing to `1` has minimal cyclic
  period `m`.
* `Papers.arxiv_2607_13588.hasMinimalPeriod_sdsExtend_sq`:
  every canonical length-`m²` self-dual sequence `sdsExtend m X` (`1 < m`) has minimal cyclic
  period `m * m`.
* `Papers.arxiv_2607_13588.zeroInitZeroSum_bijective_canonicalSDS_sq`:
  bijection from zero-initial zero-sum length-`m` words over `ZMod m` (`2 ≤ m`) onto canonical
  period-`m²` self-dual necklaces.
* `Papers.arxiv_2607_13588.card_canonical_sds_sq`:
  there are `m ^ (m - 2)` canonical period-`m²` self-dual necklaces over `ZMod m` (`2 ≤ m`).
* `Papers.arxiv_2607_13588.card_diffSeq_necklaces`:
  there are `m ^ (m - 2)` cyclic equivalence classes (necklaces) of length-`m` difference
  sequences over `ZMod m` summing to `1` (`2 ≤ m`).
* `Papers.arxiv_2607_13588.exFourFourDiffs_consecutive_common_subseq`:
  every two cyclically consecutive columns in `exFourFourDiffs` share a common cyclic contiguous
  subsequence of length `2`.

## Source correspondence

* Section 3.2 (`\label{sec:differences}`, `STGC_NoBin.tex:688–731`) —
  `hasMinimalPeriod_of_sum_eq_one`, `hasMinimalPeriod_sdsExtend_sq`,
  `zeroInitZeroSum_bijective_canonicalSDS_sq`, `card_canonical_sds_sq`, `card_diffSeq_necklaces`.
* `\label{ex:m=4}` (`STGC_NoBin.tex:754–763`) —
  `exFourFourDiffs_consecutive_common_subseq`.
-/

public section

namespace Papers.arxiv_2607_13588

open InformationTheory.Coding

/-! ### Internal Helpers -/

section Helpers

private lemma wordRotate_eq_leftCyclicShift' {α : Type*} (n k : ℕ) (v : Fin n → α) :
    wordRotate n k v = leftCyclicShift n (n - k % n) v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · rw [leftCyclicShift_eq_wordRotate]
    rcases Nat.eq_zero_or_pos (k % n) with hk0 | hkpos
    · rw [hk0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, ← wordRotate_mod, hk0,
        wordRotate_zero, wordRotate_self]
    · rw [Nat.mod_eq_of_lt (Nat.sub_lt hn hkpos), Nat.sub_sub_self (Nat.mod_lt k hn).le,
        wordRotate_mod]

private lemma necklace_mk_eq_mk_iff_leftCyclicShift' {α : Type*} {n : ℕ} {u v : Fin n → α} :
    Necklace.mk u = Necklace.mk v ↔ ∃ k : ℕ, leftCyclicShift n k u = v := by
  rw [Necklace.mk_eq_mk_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨n - k % n, hk ▸ (wordRotate_eq_leftCyclicShift' n k u).symm⟩,
    fun ⟨k, hk⟩ ↦ ⟨n - k % n, hk ▸ (leftCyclicShift_eq_wordRotate n k u).symm⟩⟩

private lemma leftCyclicShift_mul_eq_self {α : Type*} {n g : ℕ} {v : Fin n → α}
    (hfix : leftCyclicShift n g v = v) (t : ℕ) :
    leftCyclicShift n (t * g) v = v := by
  induction t with
  | zero => rw [Nat.zero_mul, leftCyclicShift_zero]
  | succ t ih => rw [Nat.succ_mul, leftCyclicShift_add, hfix, ih]

private def shiftSeed {m : ℕ} (hm : 0 < m) (X : Fin m → ZMod m) : Fin m → ZMod m :=
  fun j ↦ if h : j.1 + 1 < m then X ⟨j.1 + 1, h⟩ else X ⟨0, hm⟩ + 1

private def iterShift {m : ℕ} (hm : 0 < m) (k : ℕ) (X : Fin m → ZMod m) : Fin m → ZMod m :=
  (shiftSeed hm)^[k] X

private lemma leftCyclicShift_one_sdsExtend_sq {m : ℕ} (hm : 0 < m) (X : Fin m → ZMod m) :
    leftCyclicShift (m * m) 1 (sdsExtend m X) = sdsExtend m (shiftSeed hm X) := by
  ext j
  rw [leftCyclicShift_apply, sdsExtend_apply_of_pos hm, sdsExtend_apply_of_pos hm]
  have hr : j.1 % m < m := Nat.mod_lt j.1 hm
  have hq : j.1 / m < m := (Nat.div_lt_iff_lt_mul hm).mpr j.2
  have hj : (j.1 / m) * m + j.1 % m = j.1 := Nat.div_add_mod' j.1 m
  dsimp only [shiftSeed]
  split_ifs with hr1
  · have hj1_lt : j.1 + 1 < m * m := by
      calc j.1 + 1 = (j.1 / m) * m + (j.1 % m + 1) := by omega
        _ < (j.1 / m) * m + m := by omega
        _ = (j.1 / m + 1) * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hq)
    have hmod_mm : (j.1 + 1) % (m * m) = j.1 + 1 := Nat.mod_eq_of_lt hj1_lt
    have hmod_m : (j.1 + 1) % m = j.1 % m + 1 := by
      rw [show j.1 + 1 = (j.1 % m + 1) + m * (j.1 / m) by linarith, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hr1]
    have hdiv_m : (j.1 + 1) / m = j.1 / m := by
      rw [show j.1 + 1 = (j.1 % m + 1) + m * (j.1 / m) by linarith, Nat.add_mul_div_left _ _ hm,
        Nat.div_eq_of_lt hr1, Nat.zero_add]
    have hfin : (⟨((j.1 + 1) % (m * m)) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨j.1 % m + 1, hr1⟩ := by
      ext; dsimp only; rw [hmod_mm, hmod_m]
    rw [hfin, hmod_mm, hdiv_m]
  · have hr_eq : j.1 % m + 1 = m := by omega
    have hj1_eq : j.1 + 1 = (j.1 / m + 1) * m := by
      calc j.1 + 1 = (j.1 / m) * m + (j.1 % m + 1) := by omega
        _ = (j.1 / m) * m + m := by rw [hr_eq]
        _ = (j.1 / m + 1) * m := by ring
    have hmod_mm : (j.1 + 1) % (m * m) = ((j.1 / m + 1) % m) * m := by
      rw [hj1_eq, Nat.mul_mod_mul_right]
    have hmod_m : ((j.1 + 1) % (m * m)) % m = 0 := by
      rw [hmod_mm, Nat.mul_mod_left]
    have hdiv_m : ((j.1 + 1) % (m * m)) / m = (j.1 / m + 1) % m := by
      rw [hmod_mm, Nat.mul_div_cancel _ hm]
    have hfin : (⟨((j.1 + 1) % (m * m)) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := by
      ext; exact hmod_m
    rw [hfin, hdiv_m, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    ring

private lemma leftCyclicShift_sdsExtend_sq {m : ℕ} (hm : 0 < m) (k : ℕ) (X : Fin m → ZMod m) :
    leftCyclicShift (m * m) k (sdsExtend m X) = sdsExtend m (iterShift hm k X) := by
  induction k with
  | zero =>
    rw [leftCyclicShift_zero]
    rfl
  | succ k ih =>
    have hstep : leftCyclicShift (m * m) (k + 1) (sdsExtend m X) =
        leftCyclicShift (m * m) 1 (leftCyclicShift (m * m) k (sdsExtend m X)) := by
      rw [← leftCyclicShift_add, Nat.add_comm]
    rw [hstep, ih, leftCyclicShift_one_sdsExtend_sq hm]
    exact congrArg (sdsExtend m) (Function.iterate_succ_apply' (shiftSeed hm) k X).symm

private lemma sum_shiftSeed {m : ℕ} (hm : 0 < m) (X : Fin m → ZMod m) :
    ∑ j : Fin m, shiftSeed hm X j = (∑ j : Fin m, X j) + 1 := by
  have hsplit : ∀ j : Fin m, shiftSeed hm X j =
      X ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ + (if j.1 + 1 = m then (1 : ZMod m) else 0) := by
    intro j
    dsimp only [shiftSeed]
    split_ifs with hj1 hj2 hj3
    · omega
    · rw [add_zero]
      exact congrArg X (Fin.ext (Nat.mod_eq_of_lt hj1).symm)
    · have hfin : (⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ :=
        Fin.ext (by dsimp only; rw [hj3, Nat.mod_self])
      rw [hfin]
    · omega
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · let e : Fin m ≃ Fin m :=
      { toFun := fun j ↦ ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩
        invFun := fun j ↦ ⟨(j.1 + (m - 1)) % m, Nat.mod_lt _ hm⟩
        left_inv := fun j ↦ Fin.ext <| by
          dsimp only
          rw [Nat.mod_add_mod, show j.1 + 1 + (m - 1) = j.1 + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt j.2]
        right_inv := fun j ↦ Fin.ext <| by
          dsimp only
          rw [Nat.mod_add_mod, show j.1 + (m - 1) + 1 = j.1 + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt j.2] }
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  · have hlast : ∀ j : Fin m, (j.1 + 1 = m) ↔ j = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := fun j ↦ by
      constructor
      · intro h; exact Fin.ext (by dsimp only; omega)
      · intro h; rw [h]; dsimp only; omega
    simp_rw [hlast]
    simp

private lemma sum_iterShift {m : ℕ} (hm : 0 < m) (k : ℕ) (X : Fin m → ZMod m) :
    ∑ j : Fin m, iterShift hm k X j = (∑ j : Fin m, X j) + (k : ZMod m) := by
  induction k with
  | zero =>
    simp [iterShift]
  | succ k ih =>
    simp only [iterShift, Function.iterate_succ_apply'] at ih ⊢
    rw [sum_shiftSeed hm, ih, Nat.cast_succ]
    ring

private lemma iterShift_mul_m {m : ℕ} (hm : 0 < m) (t : ℕ) (X : Fin m → ZMod m) :
    iterShift hm (t * m) X = fun j ↦ X j + (t : ZMod m) := by
  apply sdsExtend_injective hm
  rw [← leftCyclicShift_sdsExtend_sq hm]
  have hstep := leftCyclicShift_sdsExtend hm hm X
  have hiter : ∀ s : ℕ, leftCyclicShift (m * m) (s * m) (sdsExtend m X) =
      fun j ↦ sdsExtend m X j + (s : ZMod m) := by
    intro s
    induction s with
    | zero =>
      ext j
      rw [Nat.zero_mul, leftCyclicShift_zero, Nat.cast_zero, add_zero]
    | succ s ih =>
      rw [Nat.succ_mul, leftCyclicShift_add, hstep]
      ext j
      have hj := congrFun ih j
      simp only [leftCyclicShift_apply] at hj ⊢
      rw [hj]
      push_cast
      ring
  rw [hiter t]
  ext j
  rw [sdsExtend_apply_of_pos hm, sdsExtend_apply_of_pos hm]
  ring

private lemma card_zeroInitZeroSum {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    Fintype.card {X : Fin m → ZMod m // X ⟨0, by omega⟩ = 0 ∧ ∑ j : Fin m, X j = 0} =
      m ^ (m - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  have hsub : k + 2 - 2 = k := by omega
  rw [hsub]
  let e : {X : Fin (k + 2) → ZMod (k + 2) //
      X ⟨0, by omega⟩ = 0 ∧ ∑ j : Fin (k + 2), X j = 0} ≃ (Fin k → ZMod (k + 2)) :=
    { toFun := fun X i ↦ X.1 i.castSucc.succ
      invFun := fun Y ↦
        ⟨Fin.cons 0 (Fin.snoc Y (- ∑ i : Fin k, Y i)),
          by
            refine ⟨rfl, ?_⟩
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ, zero_add]
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, add_neg_cancel]⟩
      left_inv := fun X ↦ Subtype.ext <| by
        ext j
        refine Fin.cases ?_ (fun j' ↦ ?_) j
        · exact X.2.1.symm
        · simp only [Fin.cons_succ]
          refine Fin.lastCases ?_ (fun i ↦ ?_) j'
          · simp only [Fin.snoc_last]
            have hsum := X.2.2
            rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hsum
            have h0 : X.1 0 = 0 := X.2.1
            rw [h0, zero_add] at hsum
            exact (eq_neg_of_add_eq_zero_right hsum).symm
          · simp only [Fin.snoc_castSucc]
      right_inv := fun Y ↦ by
        ext i
        simp only [Fin.cons_succ, Fin.snoc_castSucc] }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end Helpers

/-! ### General Periodicity and Enumeration Theorems -/

/-- Every length-`m` difference sequence `d : Fin m → ZMod m` (`1 < m`) summing to `1` has minimal
cyclic period `m`. -/
theorem hasMinimalPeriod_of_sum_eq_one {m : ℕ} (hm : 1 < m) {d : Fin m → ZMod m}
    (hd : ∑ j : Fin m, d j = 1) : HasMinimalPeriod d := by
  rw [hasMinimalPeriod_iff_forall_dvd]
  refine ⟨by omega, fun g hgdvd hglt hfix ↦ ?_⟩
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgdvd (by omega)
  obtain ⟨q, hq⟩ := hgdvd
  have hmul : q * g = m := by linarith
  let e : Fin q × Fin g ≃ Fin m :=
    { toFun := fun p ↦ ⟨p.1.1 * g + p.2.1, by
        calc p.1.1 * g + p.2.1 < p.1.1 * g + g := Nat.add_lt_add_left p.2.2 _
          _ = (p.1.1 + 1) * g := by ring
          _ ≤ q * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt p.1.2)
          _ = m := hmul⟩
      invFun := fun j ↦
        (⟨j.1 / g, (Nat.div_lt_iff_lt_mul hgpos).mpr (by rw [hmul]; exact j.2)⟩,
         ⟨j.1 % g, Nat.mod_lt j.1 hgpos⟩)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext
        (Fin.ext <| by
          dsimp only
          rw [show a.1 * g + b.1 = b.1 + g * a.1 by ring, Nat.add_mul_div_left _ _ hgpos,
            Nat.div_eq_of_lt b.2, Nat.zero_add])
        (Fin.ext <| by
          dsimp only
          rw [show a.1 * g + b.1 = b.1 + g * a.1 by ring, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt b.2])
      right_inv := fun j ↦ Fin.ext <| by
        dsimp only
        exact Nat.div_add_mod' j.1 g }
  have hper : ∀ p : Fin q × Fin g, d (e p) = d ⟨p.2.1, lt_trans p.2.2 hglt⟩ := by
    intro ⟨a, b⟩
    have hshift := congrFun (leftCyclicShift_mul_eq_self hfix a.1) ⟨b.1, lt_trans b.2 hglt⟩
    rw [leftCyclicShift_apply] at hshift
    have hlt : b.1 + a.1 * g < m := by
      calc b.1 + a.1 * g = a.1 * g + b.1 := Nat.add_comm _ _
        _ < a.1 * g + g := Nat.add_lt_add_left b.2 _
        _ = (a.1 + 1) * g := by ring
        _ ≤ q * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt a.2)
        _ = m := hmul
    have hfin : (⟨(b.1 + a.1 * g) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = e (a, b) := by
      ext
      simp only [e, Equiv.coe_fn_mk, Nat.mod_eq_of_lt hlt, Nat.add_comm]
    rwa [hfin] at hshift
  set S : ZMod m := ∑ b : Fin g, d ⟨b.1, lt_trans b.2 hglt⟩
  have hsum : ∑ j : Fin m, d j = (q : ZMod m) * S := by
    rw [← Fintype.sum_equiv e (fun p ↦ d (e p)) d (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hinner : ∀ a : Fin q, (∑ b : Fin g, d (e (a, b))) = S := fun a ↦
      Finset.sum_congr rfl fun b _ ↦ hper (a, b)
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hd] at hsum
  have hg_zero : (g : ZMod m) = 0 := by
    calc (g : ZMod m) = (g : ZMod m) * 1 := (mul_one _).symm
      _ = (g : ZMod m) * ((q : ZMod m) * S) := by rw [hsum]
      _ = ((g * q : ℕ) : ZMod m) * S := by push_cast; ring
      _ = (m : ZMod m) * S := by rw [← hq]
      _ = 0 := by rw [ZMod.natCast_self, zero_mul]
  have hmdvd : m ∣ g := (ZMod.natCast_eq_zero_iff g m).mp hg_zero
  exact absurd (Nat.le_of_dvd hgpos hmdvd) (not_le_of_gt hglt)

/-- Every canonical length-`m²` self-dual sequence `sdsExtend m X` (`1 < m`) has minimal cyclic
period `m * m`. -/
theorem hasMinimalPeriod_sdsExtend_sq {m : ℕ} (hm : 1 < m) (X : Fin m → ZMod m) :
    HasMinimalPeriod (sdsExtend m X) := by
  have hm0 : 0 < m := by omega
  rw [hasMinimalPeriod_iff]
  refine ⟨Nat.mul_pos hm0 hm0, fun d hd_pos hd_lt hfix ↦ ?_⟩
  rw [leftCyclicShift_sdsExtend_sq hm0] at hfix
  have hiter : iterShift hm0 d X = X := sdsExtend_injective hm0 hfix
  have hsum := congrArg (fun Y : Fin m → ZMod m ↦ ∑ j : Fin m, Y j) hiter
  rw [sum_iterShift hm0] at hsum
  have hd_zero : (d : ZMod m) = 0 := by linear_combination hsum
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff d m).mp hd_zero
  have hd_mul : d = q * m := by linarith
  rw [hd_mul, iterShift_mul_m hm0] at hiter
  have h0 := congrFun hiter ⟨0, hm0⟩
  have hq_zero : (q : ZMod m) = 0 := by linear_combination h0
  obtain ⟨r, hr⟩ := (ZMod.natCast_eq_zero_iff q m).mp hq_zero
  have hm2_dvd : m * m ∣ d := ⟨r, by rw [hd_mul, hr]; ring⟩
  exact absurd (Nat.le_of_dvd hd_pos hm2_dvd) (not_le_of_gt hd_lt)

/-- For `2 ≤ m`, sending zero-initial zero-sum words `X : Fin m → ZMod m` to the canonical
period-`m²` self-dual necklace `Necklace.mk (sdsExtend m X)` is a bijection. -/
theorem zeroInitZeroSum_bijective_canonicalSDS_sq {m : ℕ} (hm : 2 ≤ m) :
    Function.Bijective
      (fun X : {X : Fin m → ZMod m // X ⟨0, by omega⟩ = 0 ∧ ∑ j : Fin m, X j = 0} ↦
        (⟨Necklace.mk (sdsExtend m X.1), ⟨X.1, rfl⟩⟩ :
          Set.range (fun Y : Fin m → ZMod m ↦ Necklace.mk (sdsExtend m Y)))) := by
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  constructor
  · intro X₁ X₂ heq
    have hneck : Necklace.mk (sdsExtend m X₁.1) = Necklace.mk (sdsExtend m X₂.1) :=
      congrArg Subtype.val heq
    obtain ⟨k, hk⟩ := necklace_mk_eq_mk_iff_leftCyclicShift'.mp hneck
    rw [leftCyclicShift_sdsExtend_sq hm0] at hk
    have hiter : iterShift hm0 k X₁.1 = X₂.1 := sdsExtend_injective hm0 hk
    have hsum := congrArg (fun Y : Fin m → ZMod m ↦ ∑ j : Fin m, Y j) hiter
    rw [sum_iterShift hm0, X₁.2.2, X₂.2.2, zero_add] at hsum
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff k m).mp hsum
    have hk_mul : k = q * m := by linarith
    rw [hk_mul, iterShift_mul_m hm0] at hiter
    have h0 := congrFun hiter ⟨0, hm0⟩
    rw [X₁.2.1, X₂.2.1, zero_add] at h0
    apply Subtype.ext
    rw [← hiter, h0]
    ext j
    simp
  · rintro ⟨_, ⟨Y, rfl⟩⟩
    let r : ℕ := (- ∑ j : Fin m, Y j).val
    let Y' : Fin m → ZMod m := iterShift hm0 r Y
    have hsumY' : ∑ j : Fin m, Y' j = 0 := by
      dsimp only [Y', r]
      rw [sum_iterShift hm0, ZMod.natCast_zmod_val, add_neg_cancel]
    let q : ℕ := (- Y' ⟨0, hm0⟩).val
    let X : Fin m → ZMod m := iterShift hm0 (q * m) Y'
    have hX0 : X ⟨0, hm0⟩ = 0 := by
      dsimp only [X, q]
      rw [iterShift_mul_m hm0, ZMod.natCast_zmod_val]
      simp only [add_neg_cancel]
    have hsumX : ∑ j : Fin m, X j = 0 := by
      dsimp only [X]
      rw [sum_iterShift hm0, hsumY', zero_add, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have hX_iter : X = iterShift hm0 (q * m + r) Y := by
      dsimp only [X, Y', iterShift]
      rw [Function.iterate_add_apply]
    refine ⟨⟨X, hX0, hsumX⟩, Subtype.ext ?_⟩
    dsimp only
    rw [hX_iter, ← leftCyclicShift_sdsExtend_sq hm0, necklace_mk_leftCyclicShift]

/-- For `2 ≤ m`, there are `m ^ (m - 2)` canonical period-`m²` self-dual necklaces over `ZMod m`. -/
theorem card_canonical_sds_sq {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    Fintype.card (Set.range (fun X : Fin m → ZMod m ↦ Necklace.mk (sdsExtend m X))) =
      m ^ (m - 2) := by
  rw [← Fintype.card_congr (Equiv.ofBijective _ (zeroInitZeroSum_bijective_canonicalSDS_sq hm))]
  exact card_zeroInitZeroSum hm

/-- For `2 ≤ m`, there are `m ^ (m - 2)` cyclic equivalence classes (necklaces) of length-`m`
difference sequences over `ZMod m` summing to `1`. -/
theorem card_diffSeq_necklaces {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    Fintype.card
      (Set.range (fun d : {d : Fin m → ZMod m // ∑ j : Fin m, d j = 1} ↦ Necklace.mk d.1)) =
      m ^ (m - 2) := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  let f : {X : Fin m → ZMod m // X ⟨0, by omega⟩ = 0 ∧ ∑ j : Fin m, X j = 0} →
      Set.range (fun d : {d : Fin m → ZMod m // ∑ j : Fin m, d j = 1} ↦ Necklace.mk d.1) :=
    fun X ↦
      ⟨Necklace.mk (diffSeqOfWord X.1), ⟨⟨diffSeqOfWord X.1, sum_diffSeqOfWord hm0 X.2.1⟩, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro X₁ X₂ heq
      have hdiff : Necklace.mk (diffSeqOfWord X₁.1) = Necklace.mk (diffSeqOfWord X₂.1) :=
        congrArg Subtype.val heq
      have hsds : Necklace.mk (sdsExtend m X₁.1) = Necklace.mk (sdsExtend m X₂.1) :=
        (necklace_sdsExtend_eq_iff_necklace_diffSeqOfWord hm1 hm0 X₁.2.1 X₂.2.1).mpr hdiff
      exact (zeroInitZeroSum_bijective_canonicalSDS_sq hm).1 (Subtype.ext hsds)
    · rintro ⟨_, ⟨⟨d, hd⟩, rfl⟩⟩
      let Y : Fin m → ZMod m := wordOfDiffSeq d
      have hY0 : Y ⟨0, hm0⟩ = 0 := wordOfDiffSeq_zero hm0 d
      obtain ⟨X, hX⟩ :=
        (zeroInitZeroSum_bijective_canonicalSDS_sq hm).2 ⟨Necklace.mk (sdsExtend m Y), ⟨Y, rfl⟩⟩
      have hsds : Necklace.mk (sdsExtend m X.1) = Necklace.mk (sdsExtend m Y) :=
        congrArg Subtype.val hX
      have hdiff : Necklace.mk (diffSeqOfWord X.1) = Necklace.mk d := by
        rw [← diffSeqOfWord_wordOfDiffSeq hd]
        exact (necklace_sdsExtend_eq_iff_necklace_diffSeqOfWord hm1 hm0 X.2.1 hY0).mp hsds
      exact ⟨X, Subtype.ext hdiff⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f hf_bij)]
  exact card_zeroInitZeroSum hm

/-! ### Consecutive-Column Common Subsequence Property for `m = 4, n = 4` -/

/-- Every two cyclically consecutive columns in `exFourFourDiffs` share a common cyclic contiguous
subsequence of length `2`. -/
theorem exFourFourDiffs_consecutive_common_subseq :
    ∀ i : Fin 16, ∃ a b : Fin 4, ∀ k : Fin 2,
      exFourFourDiffs i ⟨(a.1 + k.1) % 4, Nat.mod_lt _ (by decide)⟩ =
        exFourFourDiffs ⟨(i.1 + 1) % 16, Nat.mod_lt _ (by decide)⟩
          ⟨(b.1 + k.1) % 4, Nat.mod_lt _ (by decide)⟩ := by
  simp only [exFourFourDiffs_apply]
  decide

end Papers.arxiv_2607_13588
