module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Karami, Dmitry Trukhachev, "An
   Approach to Asynchronous Unsourced Random Access", arXiv:2609.00236 (v1),
   https://arxiv.org/abs/2609.00236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2609_00236.Defs
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model and Timing Acquisition for Asynchronous Unsourced Random Access

This module formalizes the Section II results of Alireza Karami and
Dmitry Trukhachev, *"An Approach to Asynchronous Unsourced Random Access"*, `arXiv:2609.00236v1`,
built on the core definitions in `Papers.arxiv_2609_00236.Defs`.

## Main declarations

- `Papers.arxiv_2609_00236.isBPSKValue_one`, `Papers.arxiv_2609_00236.isBPSKValue_neg_one`,
  `Papers.arxiv_2609_00236.isBPSKValue_iff_mem_rademacherSupport`,
  `Papers.arxiv_2609_00236.zmodTwoToBPSK`,
  `Papers.arxiv_2609_00236.IsBPSKSeq.prependPreambleOnes`:
  BPSK symbol algebra, equivalence with `rademacherMeasure.support`, `ZMod 2` constellation map,
  and preamble attachment (Section II-A, Eq. (1)).
- `Papers.arxiv_2609_00236.repeatBits_block_index`,
  `Papers.arxiv_2609_00236.IsBPSKSeq.repeatBits`,
  `Papers.arxiv_2609_00236.repeatBits_prependPreambleOnes_of_lt`:
  `M`-fold bit repetition properties (Section II-A, Eq. (2)).
- `Papers.arxiv_2609_00236.isPreamblePreservingPerm_liftPayloadPerm`,
  `Papers.arxiv_2609_00236.preamblePreservingPermEquivPayloadPerm`,
  `Papers.arxiv_2609_00236.modulatePacket_bit_energy_eq_one`,
  `Papers.arxiv_2609_00236.modulatePacket_total_energy`,
  `Papers.arxiv_2609_00236.modulatePacket_preamble_eq_signature`:
  Characterization of preamble-preserving permutations as lifted payload permutations, unit
  per-bit energy, total packet energy `N_p + N`, and automatic preamble formation
  (Section II-A, II-B.1).
- `Papers.arxiv_2609_00236.receivedSignalSlot_eq_sum_three_slots`,
  `Papers.arxiv_2609_00236.receivedSignalSlot_eq_globalSignalStream`,
  `Papers.arxiv_2609_00236.preambleCorrelator_eq_twoSlotStream_inner`,
  `Papers.arxiv_2609_00236.preambleCorrelator_receivedSignalSlot_eq_auto_plus_others`:
  Three-slot received signal equivalence with `globalSignalStream`, two-slot correlator identity,
  and auto-correlation plus cross-slot interference and AWGN decomposition (Eqs. (3)–(4)).
- `Papers.arxiv_2609_00236.exists_nontrivial_adaptiveThresholdSchedule`,
  `Papers.arxiv_2609_00236.removeCRCPassedPackets_cancels_verified`,
  `Papers.arxiv_2609_00236.exists_preamblePayloadPool`:
  Adaptive threshold monotonicity and non-vacuity, CRC-verified cancellation, collision criteria,
  and explicit construction of `PreamblePayloadPool` for `L_p ≤ 2 ^ (M * N_p)` (Section II-B).

## Source correspondence

- Section II-A, Eqs. (1)–(3).
- Section II-B.1, Eq. (4).
- Section II-B.2, adaptive threshold inequalities.
- Section II-B.3, CRC-based packet removal.
- Section II-B.4, preamble-pool collision resolution.

## Formalization Notes

None in Section II (see `README.md#formalization-notes` for Eq. (2) notation notes).
-/

public section

namespace Papers.arxiv_2609_00236

open Finset

/-! ### 1. BPSK Codewords, Rademacher Support, and Preamble Attachment (Section II-A, Eq. (1)) -/

/-- `1 : ℝ` is a BPSK symbol. -/
theorem isBPSKValue_one : IsBPSKValue 1 :=
  (isBPSKValue_iff 1).mpr (Or.inr rfl)

/-- `-1 : ℝ` is a BPSK symbol. -/
theorem isBPSKValue_neg_one : IsBPSKValue (-1) :=
  (isBPSKValue_iff (-1)).mpr (Or.inl rfl)

/-- Every BPSK symbol in `{-1, 1}` has unit square `x ^ 2 = 1`. -/
theorem IsBPSKValue.sq_eq_one {x : ℝ} (hx : IsBPSKValue x) : x ^ 2 = 1 := by
  rcases (isBPSKValue_iff x).mp hx with rfl | rfl <;> norm_num

/-- Every BPSK symbol in `{-1, 1}` satisfies `x * x = 1`. -/
theorem IsBPSKValue.mul_self_eq_one {x : ℝ} (hx : IsBPSKValue x) : x * x = 1 := by
  rcases (isBPSKValue_iff x).mp hx with rfl | rfl <;> norm_num

/-- Product of two BPSK symbols is a BPSK symbol. -/
theorem IsBPSKValue.mul {x y : ℝ} (hx : IsBPSKValue x) (hy : IsBPSKValue y) :
    IsBPSKValue (x * y) := by
  rcases (isBPSKValue_iff x).mp hx with rfl | rfl <;>
    rcases (isBPSKValue_iff y).mp hy with rfl | rfl <;> simp

/-- BPSK symbols coincide with the topological support `{-1, 1}` of `rademacherMeasure`. -/
theorem isBPSKValue_iff_mem_rademacherSupport (x : ℝ) :
    IsBPSKValue x ↔ x ∈ TauCeti.Probability.rademacherMeasure.support := by
  rw [TauCeti.Probability.support_rademacherMeasure, isBPSKValue_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Standard BPSK constellation map from `ZMod 2` to `{-1, 1}`, sending `0 ↦ 1` and `1 ↦ -1`. -/
def zmodTwoToBPSK (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

lemma zmodTwoToBPSK_def (b : ZMod 2) :
    zmodTwoToBPSK b = if b = 0 then 1 else -1 := by
  unfold zmodTwoToBPSK
  rfl

@[simp]
theorem zmodTwoToBPSK_zero : zmodTwoToBPSK 0 = 1 := by
  rw [zmodTwoToBPSK_def]
  simp

@[simp]
theorem zmodTwoToBPSK_one : zmodTwoToBPSK 1 = -1 := by
  rw [zmodTwoToBPSK_def]
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  simp [hne]

/-- Every image of `zmodTwoToBPSK` is a BPSK symbol in `{-1, 1}`. -/
theorem isBPSKValue_zmodTwoToBPSK (b : ZMod 2) : IsBPSKValue (zmodTwoToBPSK b) := by
  rw [zmodTwoToBPSK_def, isBPSKValue_iff]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Mapping a binary vector `Fin n → ZMod 2` via `zmodTwoToBPSK` produces a BPSK sequence. -/
theorem isBPSKSeq_zmodTwoToBPSK {n : ℕ} (u : Fin n → ZMod 2) :
    IsBPSKSeq (fun i ↦ zmodTwoToBPSK (u i)) :=
  (isBPSKSeq_iff _).mpr fun i ↦ isBPSKValue_zmodTwoToBPSK (u i)

/-- `zmodTwoToBPSK` maps addition in `ZMod 2` to multiplication in `ℝ`. -/
theorem zmodTwoToBPSK_add (a b : ZMod 2) :
    zmodTwoToBPSK (a + b) = zmodTwoToBPSK a * zmodTwoToBPSK b := by
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl
  · simp
  · simp
  · simp
  · have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    simp [h2]

/-- `zmodTwoToBPSK` is injective on `ZMod 2`. -/
theorem zmodTwoToBPSK_injective : Function.Injective zmodTwoToBPSK := by
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  intro a b hab
  rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl
  · rfl
  · exfalso; simp at hab; linarith
  · exfalso; simp at hab; linarith
  · rfl

/-- Prepending `N_p` ones preserves the BPSK property `v̂_k ∈ {-1, 1}`. -/
theorem IsBPSKSeq.prependPreambleOnes {N_p N : ℕ} {v : Fin N → ℝ} (hv : IsBPSKSeq v) :
    IsBPSKSeq (prependPreambleOnes N_p v) := by
  rw [isBPSKSeq_iff] at hv ⊢
  intro i
  by_cases hi : i.1 < N_p
  · rw [prependPreambleOnes_of_lt v hi]
    exact isBPSKValue_one
  · rw [prependPreambleOnes_of_ge v (Nat.le_of_not_lt hi)]
    exact hv _

/-! ### 2. M-Fold Bit Repetition (Section II-A, Eq. (2)) -/

/-- The `m`-th chip of the `i`-th repeated block in `repeatBits` equals
`repeatBitsBlock M v i m`. -/
@[simp]
theorem repeatBits_block_index {M n : ℕ} (v : Fin n → ℝ) (i : Fin n) (m : Fin M) :
    repeatBits M v ⟨M * i.1 + m.1, by
      have h1 : M * i.1 + m.1 < M * i.1 + M := Nat.add_lt_add_left m.2 (M * i.1)
      have h2 : M * i.1 + M = M * (i.1 + 1) := by ring
      have h3 : M * (i.1 + 1) ≤ M * n := Nat.mul_le_mul_left M (Nat.succ_le_of_lt i.2)
      omega⟩ = repeatBitsBlock M v i m := by
  have hM : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 m)
  rw [repeatBits_def, repeatBitsBlock_apply]
  congr 1
  ext
  dsimp only
  rw [Nat.mul_add_div hM, Nat.div_eq_zero_iff.mpr (Or.inr m.2), add_zero]

/-- `M`-fold repetition preserves the BPSK property on all `M * n` chips. -/
theorem IsBPSKSeq.repeatBits {M n : ℕ} {v : Fin n → ℝ} (hv : IsBPSKSeq v) :
    IsBPSKSeq (repeatBits M v) := by
  rw [isBPSKSeq_iff] at hv ⊢
  intro k
  rw [repeatBits_def]
  exact hv ⟨k.1 / M, div_lt_of_lt_mul k.2⟩

/-- After prepending `N_p` ones and repeating each bit `M` times, the first `M * N_p` preamble
chips are all equal to `1`. -/
@[simp]
theorem repeatBits_prependPreambleOnes_of_lt {M N_p N : ℕ} (v : Fin N → ℝ)
    {k : Fin (M * (N_p + N))} (hk : k.1 < M * N_p) :
    repeatBits M (prependPreambleOnes N_p v) k = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp at hk
  · have hdiv : k.1 / M < N_p := by
      rw [Nat.div_lt_iff_lt_mul hM]
      simpa [Nat.mul_comm] using hk
    rw [repeatBits_def, prependPreambleOnes_of_lt v hdiv]

/-! ### 3. Preamble-Preserving Permutations and Signature Modulation (Section II-A) -/

/-- Every lifted payload permutation fixes the first `M * N_p` preamble positions. -/
theorem isPreamblePreservingPerm_liftPayloadPerm (M N_p N : ℕ)
    (π_pay : Equiv.Perm (Fin (M * N))) :
    IsPreamblePreservingPerm M N_p N (liftPayloadPerm M N_p N π_pay) := by
  rw [isPreamblePreservingPerm_iff]
  intro k hk
  exact liftPayloadPerm_apply_of_lt M N_p N π_pay hk

private lemma isPreamblePreservingPerm_symm_of_lt {M N_p N : ℕ}
    {π : Equiv.Perm (Fin (M * (N_p + N)))} (hπ : IsPreamblePreservingPerm M N_p N π)
    {k : Fin (M * (N_p + N))} (hk : k.1 < M * N_p) :
    π.symm k = k := by
  have hfix : π k = k := (isPreamblePreservingPerm_iff M N_p N π).mp hπ k hk
  calc
    π.symm k = π.symm (π k) := by rw [hfix]
    _ = k := π.symm_apply_apply k

private lemma isPreamblePreservingPerm_ge_of_ge {M N_p N : ℕ}
    {π : Equiv.Perm (Fin (M * (N_p + N)))} (hπ : IsPreamblePreservingPerm M N_p N π)
    {k : Fin (M * (N_p + N))} (hk : M * N_p ≤ k.1) :
    M * N_p ≤ (π k).1 := by
  by_contra hlt
  have hlt' : (π k).1 < M * N_p := Nat.lt_of_not_le hlt
  have hfix := isPreamblePreservingPerm_symm_of_lt hπ hlt'
  rw [π.symm_apply_apply] at hfix
  have hval := congrArg Fin.val hfix
  omega

private lemma isPreamblePreservingPerm_symm_ge_of_ge {M N_p N : ℕ}
    {π : Equiv.Perm (Fin (M * (N_p + N)))} (hπ : IsPreamblePreservingPerm M N_p N π)
    {k : Fin (M * (N_p + N))} (hk : M * N_p ≤ k.1) :
    M * N_p ≤ (π.symm k).1 := by
  by_contra hlt
  have hlt' : (π.symm k).1 < M * N_p := Nat.lt_of_not_le hlt
  have hfix := (isPreamblePreservingPerm_iff M N_p N π).mp hπ (π.symm k) hlt'
  rw [π.apply_symm_apply] at hfix
  have hval := congrArg Fin.val hfix
  omega

private lemma add_lt_mul_add {M N_p N idx : ℕ} (hidx : idx < M * N) :
    M * N_p + idx < M * (N_p + N) := by
  rw [Nat.mul_add]
  omega

private lemma sub_lt_mul_of_ge {M N_p N k : ℕ} (hk : k < M * (N_p + N)) (hge : M * N_p ≤ k) :
    k - M * N_p < M * N := by
  rw [Nat.mul_add] at hk
  omega

/-- Bijective correspondence between preamble-preserving permutations of `Fin (M * (N_p + N))` and
payload permutations of `Fin (M * N)`, showing that `liftPayloadPerm` characterizes all
preamble-preserving permutations. -/
def preamblePreservingPermEquivPayloadPerm (M N_p N : ℕ) :
    {π : Equiv.Perm (Fin (M * (N_p + N))) // IsPreamblePreservingPerm M N_p N π} ≃
      Equiv.Perm (Fin (M * N)) where
  toFun π :=
    { toFun := fun idx ↦
        ⟨(π.1 ⟨M * N_p + idx.1, add_lt_mul_add idx.2⟩).1 - M * N_p,
          sub_lt_mul_of_ge (π.1 ⟨M * N_p + idx.1, add_lt_mul_add idx.2⟩).2
            (isPreamblePreservingPerm_ge_of_ge π.2 (Nat.le_add_right (M * N_p) idx.1))⟩
      invFun := fun idx ↦
        ⟨(π.1.symm ⟨M * N_p + idx.1, add_lt_mul_add idx.2⟩).1 - M * N_p,
          sub_lt_mul_of_ge (π.1.symm ⟨M * N_p + idx.1, add_lt_mul_add idx.2⟩).2
            (isPreamblePreservingPerm_symm_ge_of_ge π.2 (Nat.le_add_right (M * N_p) idx.1))⟩
      left_inv := fun idx ↦ by
        ext
        dsimp only
        let j : Fin (M * (N_p + N)) := ⟨M * N_p + idx.1, add_lt_mul_add idx.2⟩
        have hge : M * N_p ≤ (π.1 j).1 :=
          isPreamblePreservingPerm_ge_of_ge π.2 (Nat.le_add_right (M * N_p) idx.1)
        have heq :
            (⟨M * N_p + ((π.1 j).1 - M * N_p),
              add_lt_mul_add (sub_lt_mul_of_ge (π.1 j).2 hge)⟩ :
              Fin (M * (N_p + N))) = π.1 j := by
          ext; dsimp only; omega
        change ((π.1.symm ⟨M * N_p + ((π.1 j).1 - M * N_p),
            add_lt_mul_add (sub_lt_mul_of_ge (π.1 j).2 hge)⟩).1 - M * N_p) = idx.1
        rw [heq, π.1.symm_apply_apply]
        simp [j]
      right_inv := fun idx ↦ by
        ext
        dsimp only
        let j : Fin (M * (N_p + N)) := ⟨M * N_p + idx.1, add_lt_mul_add idx.2⟩
        have hge : M * N_p ≤ (π.1.symm j).1 :=
          isPreamblePreservingPerm_symm_ge_of_ge π.2 (Nat.le_add_right (M * N_p) idx.1)
        have heq :
            (⟨M * N_p + ((π.1.symm j).1 - M * N_p),
              add_lt_mul_add (sub_lt_mul_of_ge (π.1.symm j).2 hge)⟩ : Fin (M * (N_p + N))) =
              π.1.symm j := by
          ext; dsimp only; omega
        change ((π.1 ⟨M * N_p + ((π.1.symm j).1 - M * N_p),
            add_lt_mul_add (sub_lt_mul_of_ge (π.1.symm j).2 hge)⟩).1 - M * N_p) = idx.1
        rw [heq, π.1.apply_symm_apply]
        simp [j] }
  invFun π_pay :=
    ⟨liftPayloadPerm M N_p N π_pay, isPreamblePreservingPerm_liftPayloadPerm M N_p N π_pay⟩
  left_inv π := by
    apply Subtype.ext
    ext k
    dsimp only
    by_cases hk : k.1 < M * N_p
    · rw [liftPayloadPerm_apply_of_lt M N_p N _ hk,
        (isPreamblePreservingPerm_iff M N_p N π.1).mp π.2 k hk]
    · have hkge : M * N_p ≤ k.1 := Nat.le_of_not_lt hk
      rw [liftPayloadPerm_apply_of_ge M N_p N _ hkge]
      dsimp only [Equiv.coe_fn_mk]
      have heq :
          (⟨M * N_p + (k.1 - M * N_p), add_lt_mul_add (sub_lt_mul_of_ge k.2 hkge)⟩ :
            Fin (M * (N_p + N))) = k := by
        ext; dsimp only; omega
      rw [heq]
      have hge := isPreamblePreservingPerm_ge_of_ge π.2 hkge
      omega
  right_inv π_pay := by
    ext idx
    dsimp only [Equiv.coe_fn_mk]
    have hge : M * N_p ≤ M * N_p + idx.1 := Nat.le_add_right (M * N_p) idx.1
    rw [liftPayloadPerm_apply_of_ge M N_p N π_pay hge]
    simp

@[simp]
theorem coe_preamblePreservingPermEquivPayloadPerm_symm (M N_p N : ℕ)
    (π_pay : Equiv.Perm (Fin (M * N))) :
    ((preamblePreservingPermEquivPayloadPerm M N_p N).symm π_pay :
      Equiv.Perm (Fin (M * (N_p + N)))) = liftPayloadPerm M N_p N π_pay := by
  unfold preamblePreservingPermEquivPayloadPerm
  rfl

/-- Every signature value `x ∈ {-1 / √M, 1 / √M}` has chip power `x ^ 2 = 1 / M` when `0 < M`. -/
theorem IsSignatureValue.sq_eq_one_div (M : ℕ) (hM : 0 < M) {x : ℝ}
    (hx : IsSignatureValue M x) :
    x ^ 2 = 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := le_of_lt hMpos
  rcases (isSignatureValue_iff M x).mp hx with rfl | rfl
  · rw [div_pow, neg_one_sq, Real.sq_sqrt hMnn]
  · rw [div_pow, one_pow, Real.sq_sqrt hMnn]

/-- Multiplying a signature value by a BPSK symbol in `{-1, 1}` yields a signature value. -/
theorem IsSignatureValue.bpsk_mul {M : ℕ} {v s : ℝ} (hv : IsBPSKValue v)
    (hs : IsSignatureValue M s) :
    IsSignatureValue M (v * s) := by
  rcases (isBPSKValue_iff v).mp hv with rfl | rfl <;>
    rcases (isSignatureValue_iff M s).mp hs with rfl | rfl <;>
    rw [isSignatureValue_iff]
  · right; ring
  · left; ring
  · left; ring
  · right; ring

/-- Every chip of a modulated packet `ṽ_l^{(j)}` lies in `{-1 / √M, 1 / √M}`. -/
theorem isSignatureSeq_modulatePacket {M N_p N : ℕ} {v : Fin N → ℝ}
    (hv : IsBPSKSeq v) (π : Equiv.Perm (Fin (M * (N_p + N))))
    {s : Fin (M * (N_p + N)) → ℝ} (hs : IsSignatureSeq M s) :
    IsSignatureSeq M (modulatePacket M N_p N v π s) := by
  rw [isSignatureSeq_iff]
  intro k
  rw [modulatePacket_apply]
  exact IsSignatureValue.bpsk_mul
    ((isBPSKSeq_iff _).mp hv.prependPreambleOnes.repeatBits (π k))
    ((isSignatureSeq_iff M s).mp hs k)

/-- Every chip of a modulated packet has squared amplitude `1 / M`. -/
theorem modulatePacket_sq_eq_one_div {M N_p N : ℕ} (hM : 0 < M) {v : Fin N → ℝ}
    (hv : IsBPSKSeq v) (π : Equiv.Perm (Fin (M * (N_p + N))))
    {s : Fin (M * (N_p + N)) → ℝ} (hs : IsSignatureSeq M s)
    (k : Fin (M * (N_p + N))) :
    (modulatePacket M N_p N v π s k) ^ 2 = 1 / (M : ℝ) :=
  ((isSignatureSeq_iff M _).mp (isSignatureSeq_modulatePacket hv π hs) k).sq_eq_one_div M hM

/-- The values `-1 / √M` and `1 / √M` ensure that the energy of `M` signature chips equals `1`
(Section II-A, line 319). -/
theorem bit_energy_eq_one {M : ℕ} (hM : 0 < M) {c : Fin M → ℝ}
    (hc : IsSignatureSeq M c) :
    ∑ m : Fin M, (c m) ^ 2 = 1 := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  calc
    ∑ m : Fin M, (c m) ^ 2 = ∑ _m : Fin M, (1 / (M : ℝ)) := by
      refine sum_congr rfl fun m _ ↦ ?_
      exact ((isSignatureSeq_iff M c).mp hc m).sq_eq_one_div M hM
    _ = (M : ℝ) * (1 / (M : ℝ)) := by simp
    _ = 1 := mul_one_div_cancel hMne

/-- Per-bit energy of `modulatePacket` summed over the `M`-element chip fiber
`{k | (π k).1 / M = i.1}` of bit `i` equals `1` (Section II-A, line 319). -/
theorem modulatePacket_bit_energy_eq_one {M N_p N : ℕ} (hM : 0 < M) {v : Fin N → ℝ}
    (hv : IsBPSKSeq v) (π : Equiv.Perm (Fin (M * (N_p + N))))
    {s : Fin (M * (N_p + N)) → ℝ} (hs : IsSignatureSeq M s) (i : Fin (N_p + N)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (M * (N_p + N)) ↦ (π k).1 / M = i.1),
        (modulatePacket M N_p N v π s k) ^ 2 = 1 := by
  have hterm :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (M * (N_p + N)) ↦ (π k).1 / M = i.1),
          (modulatePacket M N_p N v π s k) ^ 2) =
        ∑ _k ∈ Finset.univ.filter (fun k : Fin (M * (N_p + N)) ↦ (π k).1 / M = i.1),
          (1 / (M : ℝ)) := by
    refine sum_congr rfl fun k _ ↦ ?_
    exact modulatePacket_sq_eq_one_div hM hv π hs k
  rw [hterm]
  have hbij :
      (∑ _k ∈ Finset.univ.filter (fun k : Fin (M * (N_p + N)) ↦ (π k).1 / M = i.1),
          (1 / (M : ℝ))) =
        ∑ _m : Fin M, (1 / (M : ℝ)) := by
    refine sum_bij (fun k _ ↦ ⟨(π k).1 % M, Nat.mod_lt _ hM⟩) ?_ ?_ ?_ ?_
    · intro _ _
      exact mem_univ _
    · intro k₁ hk₁ k₂ hk₂ hEq
      have hk₁' : (π k₁).1 / M = i.1 := (mem_filter.mp hk₁).2
      have hk₂' : (π k₂).1 / M = i.1 := (mem_filter.mp hk₂).2
      have hmod : (π k₁).1 % M = (π k₂).1 % M := congrArg Fin.val hEq
      have hdivmod₁ : M * ((π k₁).1 / M) + (π k₁).1 % M = (π k₁).1 :=
        Nat.div_add_mod (π k₁).1 M
      have hdivmod₂ : M * ((π k₂).1 / M) + (π k₂).1 % M = (π k₂).1 :=
        Nat.div_add_mod (π k₂).1 M
      rw [hk₁'] at hdivmod₁
      rw [hk₂'] at hdivmod₂
      apply π.injective
      ext
      omega
    · intro m _
      have hidx : M * i.1 + m.1 < M * (N_p + N) := by
        have h1 : M * i.1 + m.1 < M * i.1 + M := Nat.add_lt_add_left m.2 (M * i.1)
        have h2 : M * i.1 + M = M * (i.1 + 1) := by ring
        have h3 : M * (i.1 + 1) ≤ M * (N_p + N) :=
          Nat.mul_le_mul_left M (Nat.succ_le_of_lt i.2)
        omega
      refine ⟨π.symm ⟨M * i.1 + m.1, hidx⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simp only [Equiv.apply_symm_apply]
        rw [Nat.mul_add_div hM, Nat.div_eq_zero_iff.mpr (Or.inr m.2), add_zero]
      · ext
        simp only [Equiv.apply_symm_apply]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt m.2]
    · intro _ _
      rfl
  rw [hbij, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM))

/-- Total packet energy over all `M * (N_p + N)` chips of a modulated packet equals `N_p + N`. -/
theorem modulatePacket_total_energy {M N_p N : ℕ} (hM : 0 < M) {v : Fin N → ℝ}
    (hv : IsBPSKSeq v) (π : Equiv.Perm (Fin (M * (N_p + N))))
    {s : Fin (M * (N_p + N)) → ℝ} (hs : IsSignatureSeq M s) :
    ∑ k : Fin (M * (N_p + N)), (modulatePacket M N_p N v π s k) ^ 2 = (N_p : ℝ) + (N : ℝ) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  calc
    ∑ k : Fin (M * (N_p + N)), (modulatePacket M N_p N v π s k) ^ 2
      = ∑ _k : Fin (M * (N_p + N)), (1 / (M : ℝ)) := by
        refine sum_congr rfl fun k _ ↦ ?_
        exact modulatePacket_sq_eq_one_div hM hv π hs k
    _ = ((M * (N_p + N) : ℕ) : ℝ) * (1 / (M : ℝ)) := by
        simp [Nat.cast_mul, Nat.cast_add]
    _ = (N_p : ℝ) + (N : ℝ) := by
        push_cast
        field_simp [hMne]

/-- Automatic preamble formation (Section II-B.1, line 345): the first `M * N_p` chips of a
modulated packet equal the first `M * N_p` chips of the signature sequence `s`. -/
theorem modulatePacket_preamble_eq_signature {M N_p N : ℕ} (v : Fin N → ℝ)
    {π : Equiv.Perm (Fin (M * (N_p + N)))} (hπ : IsPreamblePreservingPerm M N_p N π)
    (s : Fin (M * (N_p + N)) → ℝ) {k : Fin (M * (N_p + N))} (hk : k.1 < M * N_p) :
    modulatePacket M N_p N v π s k = s k := by
  rw [modulatePacket_apply, (isPreamblePreservingPerm_iff M N_p N π).mp hπ k hk,
    repeatBits_prependPreambleOnes_of_lt v hk, one_mul]

/-! ### 4. Three-Slot Received Signal, Global Stream, and Correlator Bridge (Eqs. (3)–(4)) -/

/-- When no users are active (`active s l = false`), the received signal reduces to the AWGN
sample `noise j t`. -/
@[simp]
theorem receivedSignalSlot_of_zero_active (K_T B slotLen : ℕ)
    (pkt : ℤ → Fin K_T → Fin B → ℝ)
    (tau : ℤ → Fin K_T → ℤ)
    (noise : ℤ → ℤ → ℝ) (j t : ℤ) :
    receivedSignalSlot K_T B slotLen pkt tau (fun _ _ ↦ false) noise j t = noise j t := by
  simp [receivedSignalSlot_def]

/-- Decomposition of the three-slot received signal Eq. (3) into the sum of contributions from
slots `j - 2`, `j - 1`, and `j`, plus the AWGN sample `noise j t`. -/
theorem receivedSignalSlot_eq_sum_three_slots (K_T B slotLen : ℕ)
    (pkt : ℤ → Fin K_T → Fin B → ℝ)
    (tau : ℤ → Fin K_T → ℤ)
    (active : ℤ → Fin K_T → Bool)
    (noise : ℤ → ℤ → ℝ) (j t : ℤ) :
    receivedSignalSlot K_T B slotLen pkt tau active noise j t =
      (∑ l : Fin K_T,
        if active (j - 2) l then
          packetSampleAt (pkt (j - 2) l) (t + 2 * (slotLen : ℤ) - tau (j - 2) l + 1)
        else 0) +
      (∑ l : Fin K_T,
        if active (j - 1) l then
          packetSampleAt (pkt (j - 1) l) (t + (slotLen : ℤ) - tau (j - 1) l + 1)
        else 0) +
      (∑ l : Fin K_T,
        if active j l then
          packetSampleAt (pkt j l) (t - tau j l + 1)
        else 0) +
      noise j t := by
  simp only [receivedSignalSlot_def, sum_add_distrib]

private lemma packetSampleAt_global_eq_zero_of_ne_three_slots
    {B slotLen : ℕ} (pkt : Fin B → ℝ) {j j' t tau : ℤ}
    (hB : B ≤ 2 * slotLen)
    (hj0 : j' ≠ j) (hj1 : j' ≠ j - 1) (hj2 : j' ≠ j - 2)
    (htau1 : 1 ≤ tau) (htau2 : tau ≤ (slotLen : ℤ))
    (ht1 : 1 ≤ t) (ht2 : t ≤ (slotLen : ℤ)) :
    packetSampleAt pkt ((j * (slotLen : ℤ) + t) - j' * (slotLen : ℤ) - tau + 1) = 0 := by
  apply packetSampleAt_of_not_mem
  have hslot_nn : (0 : ℤ) ≤ (slotLen : ℤ) := Int.natCast_nonneg slotLen
  have hre :
      (j * (slotLen : ℤ) + t) - j' * (slotLen : ℤ) - tau + 1 =
        (j - j') * (slotLen : ℤ) + t - tau + 1 := by ring
  rw [hre]
  rcases Int.lt_or_gt_of_ne hj0 with hlt | hgt
  · have hge3 : (3 : ℤ) ≤ j - j' := by omega
    have hmul : 3 * (slotLen : ℤ) ≤ (j - j') * (slotLen : ℤ) := by nlinarith
    have hB' : (B : ℤ) ≤ 2 * (slotLen : ℤ) := by exact_mod_cast hB
    omega
  · have hle : j - j' ≤ -1 := by omega
    have hmul : (j - j') * (slotLen : ℤ) ≤ -(slotLen : ℤ) := by nlinarith
    omega

/-- Equivalence between the three-slot signal `receivedSignalSlot` (Eq. (3)) and
`globalSignalStream` at `j * slotLen + t` for `1 ≤ t ≤ slotLen`, whenever `B ≤ 2 * slotLen`
(i.e. `N_p ≤ N`), `{j - 2, j - 1, j} ⊆ S`, and all packet start offsets `tau s l` lie in
`[1, slotLen]`. -/
theorem receivedSignalSlot_eq_globalSignalStream
    (K_T B slotLen : ℕ) (S : Finset ℤ)
    (pkt : ℤ → Fin K_T → Fin B → ℝ)
    (tau : ℤ → Fin K_T → ℤ)
    (active : ℤ → Fin K_T → Bool)
    (noise : ℤ → ℤ → ℝ) (noiseStream : ℤ → ℝ) (j t : ℤ)
    (hB : B ≤ 2 * slotLen)
    (hS : ({j - 2, j - 1, j} : Finset ℤ) ⊆ S)
    (htau : ∀ s ∈ S, ∀ l : Fin K_T, 1 ≤ tau s l ∧ tau s l ≤ (slotLen : ℤ))
    (ht1 : 1 ≤ t) (ht2 : t ≤ (slotLen : ℤ))
    (hnoise : noise j t = noiseStream (j * (slotLen : ℤ) + t)) :
    receivedSignalSlot K_T B slotLen pkt tau active noise j t =
      globalSignalStream K_T B slotLen S pkt tau active noiseStream (j * (slotLen : ℤ) + t) := by
  rw [receivedSignalSlot_eq_sum_three_slots, globalSignalStream_def, ← sum_sdiff hS]
  have hrest :
      (∑ j' ∈ S \ ({j - 2, j - 1, j} : Finset ℤ), ∑ l : Fin K_T,
        if active j' l then
          packetSampleAt (pkt j' l)
            ((j * (slotLen : ℤ) + t) - j' * (slotLen : ℤ) - tau j' l + 1)
        else 0) = 0 := by
    refine sum_eq_zero fun j' hj' ↦ sum_eq_zero fun l _ ↦ ?_
    rw [mem_sdiff] at hj'
    have hj'S : j' ∈ S := hj'.1
    have hnot : j' ∉ ({j - 2, j - 1, j} : Finset ℤ) := hj'.2
    simp only [mem_insert, mem_singleton, not_or] at hnot
    split_ifs with hact
    · exact packetSampleAt_global_eq_zero_of_ne_three_slots (pkt j' l) hB
        hnot.2.2 hnot.2.1 hnot.1 (htau j' hj'S l).1 (htau j' hj'S l).2 ht1 ht2
    · rfl
  have hnot1 : j - 2 ∉ ({j - 1, j} : Finset ℤ) := by
    simp only [mem_insert, mem_singleton]; omega
  have hnot2 : j - 1 ∉ ({j} : Finset ℤ) := by
    simp only [mem_singleton]; omega
  rw [hrest, zero_add, sum_insert hnot1, sum_insert hnot2, sum_singleton]
  have hidx2 : ∀ l : Fin K_T,
      (j * (slotLen : ℤ) + t) - (j - 2) * (slotLen : ℤ) - tau (j - 2) l + 1 =
        t + 2 * (slotLen : ℤ) - tau (j - 2) l + 1 := fun l ↦ by ring
  have hidx1 : ∀ l : Fin K_T,
      (j * (slotLen : ℤ) + t) - (j - 1) * (slotLen : ℤ) - tau (j - 1) l + 1 =
        t + (slotLen : ℤ) - tau (j - 1) l + 1 := fun l ↦ by ring
  have hidx0 : ∀ l : Fin K_T,
      (j * (slotLen : ℤ) + t) - j * (slotLen : ℤ) - tau j l + 1 =
        t - tau j l + 1 := fun l ↦ by ring
  simp_rw [hidx2, hidx1, hidx0]
  rw [hnoise]
  ring

/-- When the preamble fits completely inside slot `j` (`t + preLen - 1 ≤ slotLen`), the overflow
sum into slot `j + 1` vanishes and `C_{p,t}^{(j)}` reduces to the single intra-slot correlation
sum. -/
theorem preambleCorrelator_of_fits_in_slot {slotLen preLen t : ℕ}
    (y_j y_next : ℕ → ℝ) (P : ℕ → ℝ)
    (hfit : t + preLen - 1 ≤ slotLen) :
    preambleCorrelator slotLen preLen y_j y_next P t =
      ∑ t_det ∈ Icc t (t + preLen - 1), y_j t_det * P (t_det - t + 1) := by
  have hmin : min (t + preLen - 1) slotLen = t + preLen - 1 := Nat.min_eq_left hfit
  have hsub : preLen + t - 1 - slotLen = 0 := by omega
  rw [preambleCorrelator_def, hmin, hsub]
  simp

/-- Eq. (4) in Section II-B.1 partitions the contiguous `preLen`-chip inner product
`∑_{k=1}^{preLen} y_stream(t + k - 1) * P_k` across the slot boundary between slot `j` and
slot `j + 1`. -/
theorem preambleCorrelator_eq_twoSlotStream_inner {slotLen preLen t : ℕ}
    (y_j y_next : ℕ → ℝ) (P : ℕ → ℝ)
    (ht_pos : 1 ≤ t) (ht_le : t ≤ slotLen) :
    preambleCorrelator slotLen preLen y_j y_next P t =
      ∑ k ∈ Icc 1 preLen, twoSlotStream slotLen y_j y_next (t + k - 1) * P k := by
  by_cases hfit : t + preLen - 1 ≤ slotLen
  · rw [preambleCorrelator_of_fits_in_slot y_j y_next P hfit]
    refine sum_bij (fun t_det _ ↦ t_det - t + 1) ?_ ?_ ?_ ?_
    · intro t_det ht_det
      rw [mem_Icc] at ht_det ⊢
      omega
    · intro a₁ ha₁ a₂ ha₂ hEq
      rw [mem_Icc] at ha₁ ha₂
      omega
    · intro k hk
      rw [mem_Icc] at hk
      refine ⟨t + k - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t_det ht_det
      rw [mem_Icc] at ht_det
      have hts : t + (t_det - t + 1) - 1 = t_det := by omega
      have hle : t_det ≤ slotLen := by omega
      rw [hts, twoSlotStream_of_le y_j y_next hle]
  · push Not at hfit
    have hmin : min (t + preLen - 1) slotLen = slotLen := Nat.min_eq_right (le_of_lt hfit)
    set splitPt := slotLen - t + 1 with hsplit_def
    have hsplit_ge : 1 ≤ splitPt := by omega
    have hsplit_lt : splitPt < preLen := by omega
    have hIcc_split :
        Icc 1 preLen = Icc 1 splitPt ∪ Icc (splitPt + 1) preLen := by
      ext k
      simp only [mem_union, mem_Icc]
      omega
    have hdisj : Disjoint (Icc 1 splitPt) (Icc (splitPt + 1) preLen) := by
      rw [disjoint_iff_ne]
      intro a ha b hb
      rw [mem_Icc] at ha hb
      omega
    rw [hIcc_split, sum_union hdisj, preambleCorrelator_def, hmin]
    congr 1
    · refine sum_bij (fun t_det _ ↦ t_det - t + 1) ?_ ?_ ?_ ?_
      · intro t_det ht_det
        rw [mem_Icc] at ht_det ⊢
        omega
      · intro a₁ ha₁ a₂ ha₂ hEq
        rw [mem_Icc] at ha₁ ha₂
        omega
      · intro k hk
        rw [mem_Icc] at hk
        refine ⟨t + k - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t_det ht_det
        rw [mem_Icc] at ht_det
        have hts : t + (t_det - t + 1) - 1 = t_det := by omega
        rw [hts, twoSlotStream_of_le y_j y_next ht_det.2]
    · refine sum_bij (fun t_det _ ↦ slotLen - t + t_det + 1) ?_ ?_ ?_ ?_
      · intro t_det ht_det
        rw [mem_Icc] at ht_det ⊢
        omega
      · intro a₁ ha₁ a₂ ha₂ hEq
        rw [mem_Icc] at ha₁ ha₂
        omega
      · intro k hk
        rw [mem_Icc] at hk
        refine ⟨k - (slotLen - t + 1), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t_det ht_det
        rw [mem_Icc] at ht_det
        have hts : t + (slotLen - t + t_det + 1) - 1 = slotLen + t_det := by omega
        have hgt : slotLen < slotLen + t_det := by omega
        rw [hts, twoSlotStream_of_gt y_j y_next hgt, Nat.add_sub_cancel_left]

/-- Linearity of `preambleCorrelator` in the pair of slot signals `(y_j, y_next)`. -/
theorem preambleCorrelator_add (slotLen preLen : ℕ)
    (y₁_j y₂_j y₁_next y₂_next : ℕ → ℝ) (P : ℕ → ℝ) (t : ℕ) :
    preambleCorrelator slotLen preLen (fun u ↦ y₁_j u + y₂_j u)
        (fun u ↦ y₁_next u + y₂_next u) P t =
      preambleCorrelator slotLen preLen y₁_j y₁_next P t +
        preambleCorrelator slotLen preLen y₂_j y₂_next P t := by
  simp only [preambleCorrelator_def, add_mul, sum_add_distrib]
  ring

private lemma receivedSignalSlot_split_packet {K_T B slotLen : ℕ}
    (pkt : ℤ → Fin K_T → Fin B → ℝ) (tau : ℤ → Fin K_T → ℤ)
    (active : ℤ → Fin K_T → Bool) (noise : ℤ → ℤ → ℝ)
    (j : ℤ) (l₀ : Fin K_T) (hact : active j l₀ = true) (u : ℤ) :
    receivedSignalSlot K_T B slotLen pkt tau active noise j u =
      packetSampleAt (pkt j l₀) (u - tau j l₀ + 1) +
        receivedSignalSlot K_T B slotLen pkt tau
          (fun s' l' ↦ if s' = j ∧ l' = l₀ then false else active s' l')
          (fun _ _ ↦ 0) j u +
        noise j u ∧
      receivedSignalSlot K_T B slotLen pkt tau active noise (j + 1) u =
        packetSampleAt (pkt j l₀) (u + (slotLen : ℤ) - tau j l₀ + 1) +
          receivedSignalSlot K_T B slotLen pkt tau
            (fun s' l' ↦ if s' = j ∧ l' = l₀ then false else active s' l')
            (fun _ _ ↦ 0) (j + 1) u +
          noise (j + 1) u := by
  let otherActive : ℤ → Fin K_T → Bool :=
    fun s' l' ↦ if s' = j ∧ l' = l₀ then false else active s' l'
  have hother_ne : ∀ s' {l' : Fin K_T}, l' ≠ l₀ → otherActive s' l' = active s' l' := by
    intro s' l' hne
    simp [otherActive, hne]
  have hne_j2 : j - 2 ≠ j := by omega
  have hne_j1 : j - 1 ≠ j := by omega
  have hne_jp1 : j + 1 ≠ j := by omega
  constructor
  · simp only [receivedSignalSlot_def]
    rw [← add_sum_erase univ _ (mem_univ l₀), ← add_sum_erase univ _ (mem_univ l₀)]
    have hrest :
        (∑ l ∈ univ.erase l₀,
          ((if active (j - 2) l then
              packetSampleAt (pkt (j - 2) l) (u + 2 * (slotLen : ℤ) - tau (j - 2) l + 1)
            else 0) +
           (if active (j - 1) l then
              packetSampleAt (pkt (j - 1) l) (u + (slotLen : ℤ) - tau (j - 1) l + 1)
            else 0) +
           (if active j l then
              packetSampleAt (pkt j l) (u - tau j l + 1)
            else 0))) =
        (∑ l ∈ univ.erase l₀,
          ((if otherActive (j - 2) l then
              packetSampleAt (pkt (j - 2) l) (u + 2 * (slotLen : ℤ) - tau (j - 2) l + 1)
            else 0) +
           (if otherActive (j - 1) l then
              packetSampleAt (pkt (j - 1) l) (u + (slotLen : ℤ) - tau (j - 1) l + 1)
            else 0) +
           (if otherActive j l then
              packetSampleAt (pkt j l) (u - tau j l + 1)
            else 0))) := by
      refine sum_congr rfl fun l hl ↦ ?_
      have hne := ne_of_mem_erase hl
      rw [hother_ne (j - 2) hne, hother_ne (j - 1) hne, hother_ne j hne]
    rw [hrest]
    simp [otherActive, hne_j2, hne_j1, hact]
    ring
  · simp only [receivedSignalSlot_def]
    rw [← add_sum_erase univ _ (mem_univ l₀), ← add_sum_erase univ _ (mem_univ l₀)]
    have hrest :
        (∑ l ∈ univ.erase l₀,
          ((if active (j + 1 - 2) l then
              packetSampleAt (pkt (j + 1 - 2) l)
                (u + 2 * (slotLen : ℤ) - tau (j + 1 - 2) l + 1)
            else 0) +
           (if active (j + 1 - 1) l then
              packetSampleAt (pkt (j + 1 - 1) l) (u + (slotLen : ℤ) - tau (j + 1 - 1) l + 1)
            else 0) +
           (if active (j + 1) l then
              packetSampleAt (pkt (j + 1) l) (u - tau (j + 1) l + 1)
            else 0))) =
        (∑ l ∈ univ.erase l₀,
          ((if otherActive (j + 1 - 2) l then
              packetSampleAt (pkt (j + 1 - 2) l)
                (u + 2 * (slotLen : ℤ) - tau (j + 1 - 2) l + 1)
            else 0) +
           (if otherActive (j + 1 - 1) l then
              packetSampleAt (pkt (j + 1 - 1) l) (u + (slotLen : ℤ) - tau (j + 1 - 1) l + 1)
            else 0) +
           (if otherActive (j + 1) l then
              packetSampleAt (pkt (j + 1) l) (u - tau (j + 1) l + 1)
            else 0))) := by
      refine sum_congr rfl fun l hl ↦ ?_
      have hne := ne_of_mem_erase hl
      rw [hother_ne (j + 1 - 2) hne, hother_ne (j + 1 - 1) hne, hother_ne (j + 1) hne]
    have hsub2 : j + 1 - 2 = j - 1 := by omega
    have hsub1 : j + 1 - 1 = j := by omega
    rw [hrest, hsub2, hsub1]
    simp [otherActive, hne_j1, hne_jp1, hact]
    ring

/-- Section II-A ↔ II-B.1 bridge: when user `l₀` starts at `t ∈ [1, M * N]` in slot `j`
transmitting a modulated packet `modulatePacket M N_p N v π s` with preamble-preserving `π`
and signature `s`, correlating the three-slot received signals `(y^{(j)}, y^{(j+1)})`
from Eq. (3) against the matching preamble `P` via Eq. (4) decomposes as the deterministic
preamble auto-correlation `(N_p : ℝ)` plus the cross-slot interference correlation from all other
active packets plus the AWGN correlation. -/
theorem preambleCorrelator_receivedSignalSlot_eq_auto_plus_others
    (K_T M N_p N t : ℕ) (hM : 0 < M)
    (ht1 : 1 ≤ t) (ht2 : t ≤ M * N)
    (pkt : ℤ → Fin K_T → Fin (M * (N_p + N)) → ℝ)
    (tau : ℤ → Fin K_T → ℤ)
    (active : ℤ → Fin K_T → Bool)
    (noise : ℤ → ℤ → ℝ)
    (j : ℤ) (l₀ : Fin K_T)
    (v : Fin N → ℝ) (π : Equiv.Perm (Fin (M * (N_p + N))))
    (hπ : IsPreamblePreservingPerm M N_p N π)
    (s : Fin (M * (N_p + N)) → ℝ) (hs : IsSignatureSeq M s)
    (P : ℕ → ℝ)
    (hact : active j l₀ = true)
    (htau : tau j l₀ = (t : ℤ))
    (hpkt : pkt j l₀ = modulatePacket M N_p N v π s)
    (hP : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ M * N_p),
      P k = s ⟨k - 1, lt_of_lt_of_le (by omega)
        (Nat.mul_le_mul_left M (Nat.le_add_right N_p N))⟩) :
    preambleCorrelator (M * N) (M * N_p)
        (fun u ↦ receivedSignalSlot K_T (M * (N_p + N)) (M * N) pkt tau active noise j u)
        (fun u ↦
          receivedSignalSlot K_T (M * (N_p + N)) (M * N) pkt tau active noise (j + 1) u)
        P t =
      (N_p : ℝ) +
        preambleCorrelator (M * N) (M * N_p)
          (fun u ↦ receivedSignalSlot K_T (M * (N_p + N)) (M * N) pkt tau
            (fun s' l' ↦ if s' = j ∧ l' = l₀ then false else active s' l')
            (fun _ _ ↦ 0) j u)
          (fun u ↦ receivedSignalSlot K_T (M * (N_p + N)) (M * N) pkt tau
            (fun s' l' ↦ if s' = j ∧ l' = l₀ then false else active s' l')
            (fun _ _ ↦ 0) (j + 1) u)
          P t +
        preambleCorrelator (M * N) (M * N_p)
          (fun u ↦ noise j (u : ℤ)) (fun u ↦ noise (j + 1) (u : ℤ)) P t := by
  let tgtJ : ℕ → ℝ := fun u ↦ packetSampleAt (pkt j l₀) ((u : ℤ) - tau j l₀ + 1)
  let tgtNext : ℕ → ℝ :=
    fun u ↦ packetSampleAt (pkt j l₀) ((u : ℤ) + ((M * N : ℕ) : ℤ) - tau j l₀ + 1)
  let intJ : ℕ → ℝ := fun u ↦
    receivedSignalSlot K_T (M * (N_p + N)) (M * N) pkt tau
      (fun s' l' ↦ if s' = j ∧ l' = l₀ then false else active s' l') (fun _ _ ↦ 0) j u
  let intNext : ℕ → ℝ := fun u ↦
    receivedSignalSlot K_T (M * (N_p + N)) (M * N) pkt tau
      (fun s' l' ↦ if s' = j ∧ l' = l₀ then false else active s' l') (fun _ _ ↦ 0) (j + 1) u
  have hyj :
      (fun u : ℕ ↦
          receivedSignalSlot K_T (M * (N_p + N)) (M * N) pkt tau active noise j u) =
        fun u ↦ tgtJ u + (intJ u + noise j (u : ℤ)) := by
    ext u
    have hsplit :=
      (receivedSignalSlot_split_packet (slotLen := M * N) pkt tau active noise j l₀ hact u).1
    dsimp only [tgtJ, intJ]
    linarith
  have hynext :
      (fun u : ℕ ↦
          receivedSignalSlot K_T (M * (N_p + N)) (M * N) pkt tau active noise (j + 1) u) =
        fun u ↦ tgtNext u + (intNext u + noise (j + 1) (u : ℤ)) := by
    ext u
    have hsplit :=
      (receivedSignalSlot_split_packet (slotLen := M * N) pkt tau active noise j l₀ hact u).2
    dsimp only [tgtNext, intNext]
    linarith
  rw [hyj, hynext, preambleCorrelator_add, preambleCorrelator_add]
  have htgt : preambleCorrelator (M * N) (M * N_p) tgtJ tgtNext P t = (N_p : ℝ) := by
    rw [preambleCorrelator_eq_twoSlotStream_inner tgtJ tgtNext P ht1 ht2]
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    have hsum :
        (∑ k ∈ Icc 1 (M * N_p), twoSlotStream (M * N) tgtJ tgtNext (t + k - 1) * P k) =
          ∑ _k ∈ Icc 1 (M * N_p), (1 / (M : ℝ)) := by
      refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_Icc] at hk
      have hk_le_B : k ≤ M * (N_p + N) :=
        le_trans hk.2 (Nat.mul_le_mul_left M (Nat.le_add_right N_p N))
      have hsample :
          twoSlotStream (M * N) tgtJ tgtNext (t + k - 1) =
            packetSampleAt (pkt j l₀) (k : ℤ) := by
        by_cases hle : t + k - 1 ≤ M * N
        · rw [twoSlotStream_of_le tgtJ tgtNext hle]
          dsimp only [tgtJ]
          congr 1
          have h1 : ((t + k - 1 : ℕ) : ℤ) - tau j l₀ + 1 = (k : ℤ) := by
            rw [htau]; omega
          exact h1
        · have hgt : M * N < t + k - 1 := Nat.lt_of_not_le hle
          rw [twoSlotStream_of_gt tgtJ tgtNext hgt]
          dsimp only [tgtNext]
          congr 1
          have h2 :
              ((t + k - 1 - M * N : ℕ) : ℤ) + ((M * N : ℕ) : ℤ) - tau j l₀ + 1 = (k : ℤ) := by
            rw [htau]; omega
          exact h2
      have hidx_lt : k - 1 < M * N_p := by omega
      have hidx_B : k - 1 < M * (N_p + N) := lt_of_lt_of_le hidx_lt
        (Nat.mul_le_mul_left M (Nat.le_add_right N_p N))
      rw [hsample, packetSampleAt_of_mem (pkt j l₀) (by exact_mod_cast hk.1)
        (by exact_mod_cast hk_le_B)]
      have hto : ((k : ℤ) - 1).toNat = k - 1 := by omega
      have hfin :
          (⟨((k : ℤ) - 1).toNat, by omega⟩ : Fin (M * (N_p + N))) = ⟨k - 1, hidx_B⟩ := by
        apply Fin.ext; exact hto
      rw [hfin, hpkt, modulatePacket_preamble_eq_signature v hπ s hidx_lt,
        hP k hk.1 hk.2, ← sq]
      exact ((isSignatureSeq_iff M s).mp hs _).sq_eq_one_div M hM
    rw [hsum, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_mul]
    field_simp [hMne]
  rw [htgt]
  ring

/-! ### 5. Threshold Detection, Adaptive Thresholds, CRC Removal, and Collisions -/

/-- Increasing the correlation threshold `Thr_corr` makes packet arrival detection stricter
(fewer detections, reducing false alarms while increasing missed detections; Section II-B.2). -/
theorem detectsArrival_mono_threshold {corrVal Thr₁ Thr₂ : ℝ}
    (hThr : Thr₁ ≤ Thr₂) (hdet : detectsArrival corrVal Thr₂) :
    detectsArrival corrVal Thr₁ := by
  rw [detectsArrival_iff] at hdet ⊢
  exact lt_of_le_of_lt hThr hdet

/-- Under an adaptive threshold schedule, a later iteration `i₂ ≥ i₁` and an earlier spatial
segment `τ₁ ≤ τ₂` always has a threshold no larger than `(i₁, τ₂)`:
`T_{\tau_1}^{(i_2)} ≤ T_{\tau_2}^{(i_1)}` (Section II-B.2, Fig. 2). -/
theorem IsAdaptiveThresholdSchedule.le_of_iteration_ge_of_segment_le
    {T : ℕ → ℕ → ℝ} (hT : IsAdaptiveThresholdSchedule T)
    {i₁ i₂ τ₁ τ₂ : ℕ} (hi : i₁ ≤ i₂) (hτ : τ₁ ≤ τ₂) :
    T i₂ τ₁ ≤ T i₁ τ₂ :=
  le_trans (hT.anti_iteration τ₁ hi) (hT.mono_segment i₁ hτ)

/-- Hence any correlation value that triggers detection at `(i₁, τ₂)` also triggers detection at
`(i₂, τ₁)` for `i₁ ≤ i₂` and `τ₁ ≤ τ₂`. -/
theorem IsAdaptiveThresholdSchedule.detectsArrival_of_iteration_ge_of_segment_le
    {T : ℕ → ℕ → ℝ} (hT : IsAdaptiveThresholdSchedule T)
    {i₁ i₂ τ₁ τ₂ : ℕ} (hi : i₁ ≤ i₂) (hτ : τ₁ ≤ τ₂) {corrVal : ℝ}
    (hdet : detectsArrival corrVal (T i₁ τ₂)) :
    detectsArrival corrVal (T i₂ τ₁) :=
  detectsArrival_mono_threshold (hT.le_of_iteration_ge_of_segment_le hi hτ) hdet

/-- Non-vacuity of `IsAdaptiveThresholdSchedule`: `T i τ = τ + 1 / (i + 1)` forms a valid
adaptive threshold schedule that is strictly increasing in segment `τ` and strictly decreasing in
iteration `i` (Section II-B.2, Fig. 2). -/
theorem exists_nontrivial_adaptiveThresholdSchedule :
    ∃ T : ℕ → ℕ → ℝ,
      IsAdaptiveThresholdSchedule T ∧
      (∀ i {τ₁ τ₂ : ℕ}, τ₁ < τ₂ → T i τ₁ < T i τ₂) ∧
      (∀ {i₁ i₂ : ℕ} (τ : ℕ), i₁ < i₂ → T i₂ τ < T i₁ τ) := by
  refine ⟨fun i τ ↦ (τ : ℝ) + 1 / ((i : ℝ) + 1), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i τ₁ τ₂ hτ
    have hτ' : (τ₁ : ℝ) ≤ (τ₂ : ℝ) := by exact_mod_cast hτ
    linarith
  · intro i₁ i₂ τ hi
    have hpos : (0 : ℝ) < (i₁ : ℝ) + 1 := by positivity
    have hle : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) + 1 := by
      have hi' : (i₁ : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast hi
      linarith
    have hdiv : 1 / ((i₂ : ℝ) + 1) ≤ 1 / ((i₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le hpos hle
    linarith
  · intro i τ₁ τ₂ hτ
    have hτ' : (τ₁ : ℝ) < (τ₂ : ℝ) := by exact_mod_cast hτ
    linarith
  · intro i₁ i₂ τ hi
    have hpos : (0 : ℝ) < (i₁ : ℝ) + 1 := by positivity
    have hlt : (i₁ : ℝ) + 1 < (i₂ : ℝ) + 1 := by
      have hi' : (i₁ : ℝ) < (i₂ : ℝ) := by exact_mod_cast hi
      linarith
    have hdiv : 1 / ((i₂ : ℝ) + 1) < 1 / ((i₁ : ℝ) + 1) :=
      one_div_lt_one_div_of_lt hpos hlt
    linarith

/-- If the detected packets passing CRC (`detected.filter (fun p ↦ passesCRC p = true)`) are a
subset of `truePackets`, then `removeCRCPassedPackets` cancels all verified packets and leaves
only the undetected true packets plus `residual` (Section II-B.3, Fig. 3). -/
theorem removeCRCPassedPackets_cancels_verified {ι : Type*} [DecidableEq ι]
    (truePackets detected : Finset ι) (passesCRC : ι → Bool)
    (reconstructed : ι → ℤ → ℝ) (residual : ℤ → ℝ)
    (hver : detected.filter (fun p ↦ passesCRC p = true) ⊆ truePackets)
    (t : ℤ) :
    removeCRCPassedPackets detected passesCRC reconstructed
        (fun s ↦ (∑ p ∈ truePackets, reconstructed p s) + residual s) t =
      (∑ p ∈ truePackets \ detected.filter (fun p ↦ passesCRC p = true),
        reconstructed p t) + residual t := by
  rw [removeCRCPassedPackets_def]
  have hsum :
      ∑ p ∈ truePackets, reconstructed p t =
        (∑ p ∈ truePackets \ detected.filter (fun p ↦ passesCRC p = true),
          reconstructed p t) +
        (∑ p ∈ detected.filter (fun p ↦ passesCRC p = true), reconstructed p t) := by
    rw [← sum_union sdiff_disjoint, sdiff_union_of_subset hver]
  linarith

/-- Distinct arrival times prevent packet collision even when both packets share the same
permutation-signature pair (`L_p = 1`) (Section II-A, line 321). -/
theorem not_isPacketCollision_of_arrivalTime_ne {L_p : ℕ}
    {pkt₁ pkt₂ : TransmittedPacket L_p} (ht : pkt₁.arrivalTime ≠ pkt₂.arrivalTime) :
    ¬ IsPacketCollision pkt₁ pkt₂ := by
  rw [isPacketCollision_iff]
  intro hcol
  exact ht hcol.2

/-- Distinct preamble-pool selections prevent packet collision even when two packets arrive
simultaneously (Section II-B.4, line 457). -/
theorem not_isPacketCollision_of_poolIdx_ne {L_p : ℕ}
    {pkt₁ pkt₂ : TransmittedPacket L_p} (hp : pkt₁.poolIdx ≠ pkt₂.poolIdx) :
    ¬ IsPacketCollision pkt₁ pkt₂ := by
  rw [isPacketCollision_iff]
  intro hcol
  exact hp hcol.1

/-- Explicit binary construction of a `PreamblePayloadPool L_p M N_p N` from binary
representations of `p : Fin L_p` whenever `0 < M` and `L_p ≤ 2 ^ (M * N_p)`. -/
noncomputable def binaryPreamblePayloadPool (L_p M N_p N : ℕ)
    (hM : 0 < M) (hL : L_p ≤ 2 ^ (M * N_p)) : PreamblePayloadPool L_p M N_p N where
  perm _ := liftPayloadPerm M N_p N 1
  sig p k := if p.1.testBit k.1 then 1 / √(M : ℝ) else -1 / √(M : ℝ)
  perm_preamble _ := isPreamblePreservingPerm_liftPayloadPerm M N_p N 1
  sig_valid _ := (isSignatureSeq_iff M _).mpr fun _ ↦ by
    rw [isSignatureValue_iff]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  preamble_inj {p₁ p₂} hp := by
    have hsqrt_pos : 0 < √(M : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
    have hpos : 0 < 1 / √(M : ℝ) := div_pos zero_lt_one hsqrt_pos
    have hneg : -1 / √(M : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hsqrt_pos
    have hne : (-1 / √(M : ℝ)) ≠ 1 / √(M : ℝ) := ne_of_lt (lt_trans hneg hpos)
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < M * N_p
    · have hval := congrFun hp ⟨i, hi⟩
      dsimp only at hval
      cases h1 : p₁.1.testBit i <;> cases h2 : p₂.1.testBit i
      · rfl
      · exfalso
        rw [h1, h2] at hval
        exact hne (by simpa using hval)
      · exfalso
        rw [h1, h2] at hval
        exact hne.symm (by simpa using hval)
      · rfl
    · have hle : M * N_p ≤ i := Nat.le_of_not_lt hi
      have hpow : 2 ^ (M * N_p) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hle
      have hp₁ : p₁.1 < 2 ^ i := lt_of_lt_of_le (lt_of_lt_of_le p₁.2 hL) hpow
      have hp₂ : p₂.1 < 2 ^ i := lt_of_lt_of_le (lt_of_lt_of_le p₂.2 hL) hpow
      rw [Nat.testBit_lt_two_pow hp₁, Nat.testBit_lt_two_pow hp₂]

/-- Non-vacuity of `PreamblePayloadPool L_p M N_p N` whenever `0 < M` and `L_p ≤ 2 ^ (M * N_p)`
(Section II-B.4). -/
theorem exists_preamblePayloadPool (L_p M N_p N : ℕ)
    (hM : 0 < M) (hL : L_p ≤ 2 ^ (M * N_p)) :
    Nonempty (PreamblePayloadPool L_p M N_p N) :=
  ⟨binaryPreamblePayloadPool L_p M N_p N hM hL⟩

/-- Instantiation of `exists_preamblePayloadPool` for a 4-preamble pool (`L_p = 4`) whenever
`0 < M` and `2 ≤ M * N_p` (Section IV, Fig. 6(c)). -/
theorem exists_preamblePayloadPool_four (M N_p N : ℕ)
    (hM : 0 < M) (hpre : 2 ≤ M * N_p) :
    Nonempty (PreamblePayloadPool 4 M N_p N) := by
  apply exists_preamblePayloadPool 4 M N_p N hM
  calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (M * N_p) := Nat.pow_le_pow_right (by omega) hpre

end Papers.arxiv_2609_00236
