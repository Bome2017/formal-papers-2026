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

public import Papers.arxiv_2610_07214.ComputationTables

import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Bit-Parallel Segmented Sieve Infrastructure up to $10^8$

This module formalizes the bit-parallel segmented sieve primitives used to verify primes
$p \equiv 7 \pmod{36}$ below $10^8$ (`arXiv:2610.07214`), including arithmetic-progression
bitmask doubling, segment bounds, exception masks, and composite prime sieving.

Every declaration in this module is proved in Lean with standard axioms (zero `megatheorem`,
zero `sorry`, zero custom axioms, zero `native_decide`).

## Main declarations

- Segment parameters: `segLen`, `segLen_def`, `limitK`, `limitK_def`, `maxM`, `maxM_def`.
- Bitmask primitives: `doublePowAux`, `markAPRaw`, `markAPRaw_def`, `testBit_markAPRaw`,
  `firstInSeg`, `firstInSeg_def`, `firstInSeg_iff`, `treeOr`, `treeOr_zero`, `treeOr_succ`,
  `treeOr_def`, `testBit_treeOr`.
- Segment masks: `activeMask`, `activeMask_def`, `testBit_activeMask`, `excKList`,
  `excKList_def`, `excMaskAux`, `excMask`, `excMask_def`, `testBit_excMask`, `compForQ`,
  `compForQ_def`, `compSeg`, `compSeg_def`, `compSeg_sound`.

## Source correspondence

- `Harman-Paquin-arXiv.tex`, Section 5:
  supporting bit-parallel sieve machinery for `\label{thm:computational}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07214.ComputationSieve

/-- Bitmask segment length in reduced index `k` (24 segments cover `k < limitK`). -/
def segLen : ℕ := 115741

/-- Definitional equality for `segLen`. -/
theorem segLen_def : segLen = 115741 :=
  rfl

/-- Upper bound on the index `k` such that `36 * k + 7 < 10 ^ 8`. -/
def limitK : ℕ := 2777778

/-- Definitional equality for `limitK`. -/
theorem limitK_def : limitK = 2777778 :=
  rfl

/-- Upper bound on the parameter `m` for candidate primes `6 * m ± 1` in a segment. -/
def maxM (base : ℕ) : ℕ :=
  let s := 36 * min limitK (base + segLen) + 7
  let x0 := 1 <<< (Nat.log2 s / 2 + 1)
  min 1667 ((x0 + s / x0) / 2 / 6 + 2)

/-- Definitional equality for `maxM`. -/
theorem maxM_def (base : ℕ) :
    maxM base =
      let s := 36 * min limitK (base + segLen) + 7
      let x0 := 1 <<< (Nat.log2 s / 2 + 1)
      min 1667 ((x0 + s / x0) / 2 / 6 + 2) :=
  rfl

/-- Iterative doubling helper setting bits at multiples of `step` up to `2 ^ fuel`. -/
def doublePowAux (step shift acc : ℕ) : ℕ → ℕ
  | 0 => acc
  | k + 1 => doublePowAux step (2 * shift) (acc ||| (acc <<< shift)) k

private lemma testBit_shiftLeft_eq_true (n a j : ℕ) :
    (n <<< a).testBit j = true ↔ a ≤ j ∧ n.testBit (j - a) = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]

private lemma testBit_doublePowAux (step m acc fuel i : ℕ)
    (hacc : ∀ j, acc.testBit j = true ↔ ∃ t < 2 ^ m, j = t * step) :
    (doublePowAux step (step * 2 ^ m) acc fuel).testBit i = true ↔
      ∃ t < 2 ^ (m + fuel), i = t * step := by
  induction fuel generalizing m acc with
  | zero => rw [doublePowAux, add_zero]; exact hacc i
  | succ fuel ih =>
    have hshift : 2 * (step * 2 ^ m) = step * 2 ^ (m + 1) := by rw [Nat.pow_succ]; ring
    rw [doublePowAux, hshift, show m + (fuel + 1) = m + 1 + fuel by omega]
    apply ih (m + 1) (acc ||| (acc <<< (step * 2 ^ m)))
    intro j
    rw [Nat.testBit_lor, Bool.or_eq_true, hacc j, testBit_shiftLeft_eq_true]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨hle, hright⟩)
      · exact ⟨t, Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by omega) (by omega)), rfl⟩
      · obtain ⟨t, ht, hsub⟩ := (hacc (j - step * 2 ^ m)).mp hright
        refine ⟨t + 2 ^ m, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_⟩
        rw [Nat.add_mul, Nat.mul_comm (2 ^ m) step]
        omega
    · rintro ⟨t, ht, rfl⟩
      rcases lt_or_ge t (2 ^ m) with ht' | ht'
      · exact Or.inl ⟨t, ht', rfl⟩
      · right
        obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht'
        rw [Nat.add_comm t' (2 ^ m)]
        refine ⟨by rw [Nat.add_mul, Nat.mul_comm (2 ^ m) step]; omega, ?_⟩
        rw [hacc]
        refine ⟨t', by rw [Nat.pow_succ, Nat.mul_two] at ht; omega, ?_⟩
        rw [Nat.add_mul, Nat.mul_comm (2 ^ m) step]
        omega

private lemma testBit_doublePow (step fuel i : ℕ) :
    (doublePowAux step step 1 fuel).testBit i = true ↔ ∃ t < 2 ^ fuel, i = t * step := by
  have h := testBit_doublePowAux step 0 1 fuel i (fun j ↦ by
    cases j <;> simp [Nat.testBit_succ])
  simpa using h

private lemma testBit_one_shiftLeft (a j : ℕ) :
    (1 <<< a).testBit j = true ↔ j = a := by
  rw [testBit_shiftLeft_eq_true]
  rcases lt_trichotomy j a with h | rfl | h
  · omega
  · simp
  · cases hd : j - a with
    | zero => omega
    | succ k => simp [Nat.testBit_succ]; omega

/-- Raw arithmetic-progression bitmask in a segment of length `sLen`, starting at `first` with
stride `step`. -/
def markAPRaw (sLen first step : ℕ) : ℕ :=
  if first < sLen then
    if sLen ≤ step then 1 <<< first
    else doublePowAux step step 1 (Nat.log2 (sLen / step) + 1) <<< first
  else 0

/-- Definitional equality for `markAPRaw`. -/
theorem markAPRaw_def (sLen first step : ℕ) :
    markAPRaw sLen first step =
      if first < sLen then
        if sLen ≤ step then 1 <<< first
        else doublePowAux step step 1 (Nat.log2 (sLen / step) + 1) <<< first
      else 0 :=
  rfl

/-- Bit `j < sLen` of `markAPRaw sLen first step` is set iff `j = first + t * step`. -/
theorem testBit_markAPRaw {sLen first step j : ℕ} (hstep : 0 < step)
    (hj : j < sLen) :
    (markAPRaw sLen first step).testBit j = true ↔ ∃ t : ℕ, j = first + t * step := by
  rw [markAPRaw]
  split_ifs with hfirst hle
  · rw [testBit_one_shiftLeft]
    constructor
    · rintro rfl; exact ⟨0, by omega⟩
    · rintro ⟨t, rfl⟩
      rcases eq_or_ne t 0 with rfl | ht0
      · omega
      · have : step ≤ t * step := Nat.le_mul_of_pos_left step (Nat.pos_of_ne_zero ht0); omega
  · let fuel := Nat.log2 (sLen / step) + 1
    have hpow_gt : sLen < 2 ^ fuel * step := by
      have hlog : sLen / step < 2 ^ fuel := by
        dsimp only [fuel]; rw [Nat.log2_eq_log_two]
        exact Nat.lt_pow_succ_log_self Nat.one_lt_two (sLen / step)
      have hdiv : sLen < (sLen / step + 1) * step := by
        rw [Nat.add_mul, Nat.one_mul]
        have h1 := Nat.div_add_mod sLen step
        have h2 := Nat.mod_lt sLen hstep
        rw [Nat.mul_comm step (sLen / step)] at h1
        omega
      have hmul : (sLen / step + 1) * step ≤ 2 ^ fuel * step :=
        Nat.mul_le_mul_right step hlog
      omega
    rw [testBit_shiftLeft_eq_true, testBit_doublePow]
    constructor
    · rintro ⟨hfj, t, _, ht⟩; exact ⟨t, by omega⟩
    · rintro ⟨t, rfl⟩
      refine ⟨Nat.le_add_right first _, t, ?_, by omega⟩
      by_contra hge
      rw [not_lt] at hge
      have : 2 ^ fuel * step ≤ t * step := Nat.mul_le_mul_right step hge
      omega
  · constructor
    · intro hbit; simp at hbit
    · rintro ⟨t, rfl⟩; omega

/-- Offset within the segment starting at `base` of the first element `≥ base` in the
arithmetic progression `s + t * step`. -/
def firstInSeg (base s step : ℕ) : ℕ :=
  if base ≤ s then s - base else (step - (base - s) % step) % step

/-- Definitional equality for `firstInSeg`. -/
theorem firstInSeg_def (base s step : ℕ) :
    firstInSeg base s step =
      if base ≤ s then s - base else (step - (base - s) % step) % step :=
  rfl

/-- Arithmetic-progression membership equivalence for segment offset `firstInSeg`. -/
theorem firstInSeg_iff {base s step j : ℕ} (hstep : 0 < step) :
    (∃ t : ℕ, base + j = s + t * step) ↔
      (∃ t' : ℕ, j = firstInSeg base s step + t' * step) := by
  rw [firstInSeg]
  split_ifs with hle
  · constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by omega⟩
  · set d := base - s
    have hd_pos : 0 < d := by omega
    set f := (step - d % step) % step
    have hf_lt : f < step := Nat.mod_lt _ hstep
    have hdvd : step ∣ d + f := by
      have hmod_lt : d % step < step := Nat.mod_lt d hstep
      rcases eq_or_ne (d % step) 0 with h0 | hne
      · simp [f, h0, Nat.dvd_of_mod_eq_zero h0]
      · rw [show f = step - d % step from Nat.mod_eq_of_lt (by omega)]
        have := Nat.div_add_mod d step
        refine ⟨d / step + 1, ?_⟩
        rw [Nat.mul_add, Nat.mul_one]
        omega
    obtain ⟨q0, hq0⟩ := hdvd
    rw [Nat.mul_comm] at hq0
    have hq0_pos : 1 ≤ q0 := by
      by_contra hlt
      have : q0 = 0 := by omega
      rw [this, zero_mul] at hq0
      omega
    constructor
    · rintro ⟨t, ht⟩
      have hsub : (q0 - 1) * step + step = q0 * step := by
        calc
          (q0 - 1) * step + step = (q0 - 1 + 1) * step := by rw [Nat.add_mul, Nat.one_mul]
          _ = q0 * step := by rw [Nat.sub_add_cancel hq0_pos]
      have ht_ge : q0 ≤ t := by
        by_contra hlt
        have : t * step ≤ (q0 - 1) * step := Nat.mul_le_mul_right step (by omega)
        omega
      refine ⟨t - q0, ?_⟩
      have : (t - q0) * step + q0 * step = t * step := by
        rw [← Nat.add_mul, Nat.sub_add_cancel ht_ge]
      omega
    · rintro ⟨t', rfl⟩
      refine ⟨q0 + t', ?_⟩
      rw [Nat.add_mul]
      omega

/-- Balanced binary tree bitwise OR over `f idx, ..., f (idx + 2 ^ d - 1)`. -/
def treeOr (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, idx => f idx
  | d + 1, idx => treeOr f d idx ||| treeOr f d (idx + (1 <<< d))

/-- Base step of `treeOr`. -/
theorem treeOr_zero (f : ℕ → ℕ) (idx : ℕ) :
    treeOr f 0 idx = f idx :=
  rfl

/-- Recursive step of `treeOr`. -/
theorem treeOr_succ (f : ℕ → ℕ) (d idx : ℕ) :
    treeOr f (d + 1) idx = treeOr f d idx ||| treeOr f d (idx + (1 <<< d)) :=
  rfl

/-- Definitional equality for `treeOr`. -/
theorem treeOr_def (f : ℕ → ℕ) (d idx : ℕ) :
    treeOr f d idx = match d with
      | 0 => f idx
      | d' + 1 => treeOr f d' idx ||| treeOr f d' (idx + (1 <<< d')) := by
  cases d <;> rfl

/-- Bit `j` of `treeOr f d idx` is set iff bit `j` of `f (idx + i)` is set for some `i < 2 ^ d`. -/
theorem testBit_treeOr (f : ℕ → ℕ) (d idx j : ℕ) :
    (treeOr f d idx).testBit j = true ↔ ∃ i < 2 ^ d, (f (idx + i)).testBit j = true := by
  induction d generalizing idx with
  | zero =>
    simp [treeOr]
  | succ d ih =>
    simp only [treeOr, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.one_shiftLeft]
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨i, by rw [Nat.pow_succ, Nat.mul_two]; omega, h⟩
      · rw [Nat.add_assoc] at h
        exact ⟨2 ^ d + i, by rw [Nat.pow_succ, Nat.mul_two]; omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases lt_or_ge i (2 ^ d) with hi' | hi'
      · exact Or.inl ⟨i, hi', h⟩
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi'
        rw [← Nat.add_assoc, Nat.add_right_comm idx i' (2 ^ d)] at h
        exact Or.inr ⟨i', by rw [Nat.pow_succ, Nat.mul_two] at hi; omega, h⟩

/-- Bitmask of active indices `j < segLen` satisfying `base + j < limitK`. -/
def activeMask (base : ℕ) : ℕ :=
  (1 <<< min segLen (limitK - base)) - 1

/-- Definitional equality for `activeMask`. -/
theorem activeMask_def (base : ℕ) :
    activeMask base = (1 <<< min segLen (limitK - base)) - 1 :=
  rfl

/-- Bit `j` of `activeMask base` is set iff `j < segLen` and `base + j < limitK`. -/
theorem testBit_activeMask (base j : ℕ) :
    (activeMask base).testBit j = true ↔ j < segLen ∧ base + j < limitK := by
  rw [activeMask, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_true_eq]
  omega

/-- Reduced indices `k = (p - 7) / 36` of the eleven complete failures below `10 ^ 8`. -/
def excKList : List ℕ :=
  completeFailuresBelow10Pow8List.map (fun p ↦ (p - 7) / 36)

/-- Definitional equality for `excKList`. -/
theorem excKList_def :
    excKList = completeFailuresBelow10Pow8List.map (fun p ↦ (p - 7) / 36) :=
  rfl

private theorem excKList_spec :
    completeFailuresBelow10Pow8List.all (fun p ↦ 36 * ((p - 7) / 36) + 7 == p) = true := by
  decide

/-- Helper building the exception bitmask for segment `base` from a list of indices. -/
def excMaskAux (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks =>
    let rest := excMaskAux base ks
    if base ≤ k ∧ k - base < segLen then rest ||| (1 <<< (k - base)) else rest

private lemma testBit_excMaskAux (base j : ℕ) (ks : List ℕ) :
    (excMaskAux base ks).testBit j = true ↔ j < segLen ∧ (base + j) ∈ ks := by
  induction ks with
  | nil => simp [excMaskAux]
  | cons k ks ih =>
    rw [excMaskAux]
    split_ifs with h
    · rw [Nat.testBit_lor, Bool.or_eq_true, ih, testBit_one_shiftLeft, List.mem_cons]
      constructor
      · rintro (⟨hj, hmem⟩ | rfl)
        · exact ⟨hj, Or.inr hmem⟩
        · exact ⟨h.2, Or.inl (by omega)⟩
      · rintro ⟨hj, rfl | hmem⟩
        · exact Or.inr (by omega)
        · exact Or.inl ⟨hj, hmem⟩
    · rw [ih, List.mem_cons]
      exact ⟨fun ⟨hj, hmem⟩ ↦ ⟨hj, Or.inr hmem⟩,
        fun ⟨hj, hmem⟩ ↦ hmem.elim (fun heq ↦ absurd ⟨heq ▸ Nat.le_add_right base j, by omega⟩ h)
          (fun hm ↦ ⟨hj, hm⟩)⟩

/-- Bitmask of complete-failure exception indices inside the segment starting at `base`. -/
def excMask (base : ℕ) : ℕ :=
  excMaskAux base excKList

/-- Definitional equality for `excMask`. -/
theorem excMask_def (base : ℕ) :
    excMask base = excMaskAux base excKList :=
  rfl

/-- Bit `j` of `excMask base` is set iff `j < segLen` and `36 * (base + j) + 7` belongs to
`completeFailuresBelow10Pow8`. -/
theorem testBit_excMask (base j : ℕ) :
    (excMask base).testBit j = true ↔
      j < segLen ∧ 36 * (base + j) + 7 ∈ completeFailuresBelow10Pow8 := by
  rw [excMask, testBit_excMaskAux, completeFailuresBelow10Pow8_def, List.mem_toFinset]
  refine and_congr_right fun _ ↦ ?_
  rw [excKList, List.mem_map]
  constructor
  · rintro ⟨p, hp_mem, hp_eq⟩
    have hall := beq_iff_eq.mp (List.all_eq_true.mp excKList_spec p hp_mem)
    rwa [← hp_eq, hall]
  · intro hmem
    have hall := beq_iff_eq.mp (List.all_eq_true.mp excKList_spec (36 * (base + j) + 7) hmem)
    exact ⟨36 * (base + j) + 7, hmem, by omega⟩

/-- Bitmask marking proper multiples of `q` among `36 * (base + j) + 7` when `q = 6 * m ± 1`. -/
def compForQ (base m q : ℕ) : ℕ :=
  let k0 := (q - (7 * m * m) % q) % q
  let s := if 36 * k0 + 7 == q then k0 + q else k0
  markAPRaw segLen (firstInSeg base s q) q

/-- Definitional equality for `compForQ`. -/
theorem compForQ_def (base m q : ℕ) :
    compForQ base m q =
      let k0 := (q - (7 * m * m) % q) % q
      let s := if 36 * k0 + 7 == q then k0 + q else k0
      markAPRaw segLen (firstInSeg base s q) q :=
  rfl

private lemma compForQ_sound {base m q j : ℕ} (hm : 1 ≤ m)
    (hq : q = 6 * m - 1 ∨ q = 6 * m + 1) (hj : j < segLen)
    (hbit : (compForQ base m q).testBit j = true) :
    ¬ (36 * (base + j) + 7).Prime := by
  have hq5 : 5 ≤ q := by omega
  have hq_pos : 0 < q := by omega
  have hdvd_poly : q ∣ 36 * m * m - 1 := by
    rcases hq with rfl | rfl
    · refine ⟨6 * m + 1, ?_⟩
      have : (6 * m - 1) * (6 * m + 1) + 1 = 36 * m * m := by zify [show 1 ≤ 6 * m by omega]; ring
      omega
    · refine ⟨6 * m - 1, ?_⟩
      have : (6 * m + 1) * (6 * m - 1) + 1 = 36 * m * m := by zify [show 1 ≤ 6 * m by omega]; ring
      omega
  set k0 := (q - (7 * m * m) % q) % q
  have hdvd_k0 : q ∣ k0 + 7 * m * m := by
    set r := (7 * m * m) % q
    have hr_lt : r < q := Nat.mod_lt _ hq_pos
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · simp [k0, r, hr0, Nat.dvd_of_mod_eq_zero hr0]
    · rw [show k0 = q - r from Nat.mod_eq_of_lt (by omega)]
      have := Nat.div_add_mod (7 * m * m) q
      refine ⟨7 * m * m / q + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      omega
  have hdvd_36k0 : q ∣ 36 * k0 + 7 := by
    have hmm_pos : 1 ≤ m * m := Nat.mul_pos hm hm
    have h36mm : 1 ≤ 36 * m * m := by rw [Nat.mul_assoc]; omega
    have hsum : (36 * k0 + 7) + 7 * (36 * m * m - 1) = 36 * (k0 + 7 * m * m) := by
      zify [h36mm]; ring
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hdvd_poly 7)).mp
      (hsum ▸ dvd_mul_of_dvd_right hdvd_k0 36)
  set s := if 36 * k0 + 7 == q then k0 + q else k0
  have hdvd_s : q ∣ 36 * s + 7 := by
    by_cases hcond : 36 * k0 + 7 = q
    · simp only [s, hcond, beq_self_eq_true, ↓reduceIte]
      rw [show 36 * (k0 + q) + 7 = (36 * k0 + 7) + 36 * q by ring]
      exact Nat.dvd_add hdvd_36k0 (dvd_mul_left q 36)
    · simp only [s, beq_iff_eq, hcond, ↓reduceIte]
      exact hdvd_36k0
  have hlt_s : q < 36 * s + 7 := by
    by_cases hcond : 36 * k0 + 7 = q
    · simp only [s, hcond, beq_self_eq_true, ↓reduceIte]; omega
    · simp only [s, beq_iff_eq, hcond, ↓reduceIte]
      obtain ⟨c, hc⟩ := hdvd_36k0
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc
      have hc1 : c ≠ 1 := by rintro rfl; rw [mul_one] at hc; exact hcond hc
      have : q * 2 ≤ q * c := Nat.mul_le_mul_left q (by omega)
      omega
  rw [compForQ, testBit_markAPRaw hq_pos hj, ← firstInSeg_iff hq_pos] at hbit
  obtain ⟨t, ht⟩ := hbit
  have hdvd_p : q ∣ 36 * (base + j) + 7 := by
    rw [show 36 * (base + j) + 7 = (36 * s + 7) + q * (36 * t) by rw [ht]; ring]
    exact Nat.dvd_add hdvd_s (dvd_mul_right q (36 * t))
  have hle_p : 36 * s + 7 ≤ 36 * (base + j) + 7 := by
    rw [ht]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 36 (Nat.le_add_right s (t * q))) 7
  have hlt_p : q < 36 * (base + j) + 7 := lt_of_lt_of_le hlt_s hle_p
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd q hdvd_p with rfl | heq <;> omega

/-- Bitmask of composite values `36 * (base + j) + 7` detected by sieving all `6 * m ± 1` with
`1 ≤ m < maxM base`. -/
def compSeg (base : ℕ) : ℕ :=
  let lim := maxM base
  treeOr (fun d ↦
    if d + 1 < lim then
      let m := d + 1
      compForQ base m (6 * m - 1) ||| compForQ base m (6 * m + 1)
    else 0) 11 0

/-- Definitional equality for `compSeg`. -/
theorem compSeg_def (base : ℕ) :
    compSeg base =
      let lim := maxM base
      treeOr (fun d ↦
        if d + 1 < lim then
          let m := d + 1
          compForQ base m (6 * m - 1) ||| compForQ base m (6 * m + 1)
        else 0) 11 0 :=
  rfl

/-- Every set bit `j < segLen` in `compSeg base` corresponds to a composite integer
`36 * (base + j) + 7`. -/
theorem compSeg_sound {base j : ℕ} (hj : j < segLen)
    (hbit : (compSeg base).testBit j = true) :
    ¬ (36 * (base + j) + 7).Prime := by
  rw [compSeg, testBit_treeOr] at hbit
  obtain ⟨d, _, hd⟩ := hbit
  rw [zero_add] at hd
  split_ifs at hd with hd_lt
  · rw [Nat.testBit_lor, Bool.or_eq_true] at hd
    rcases hd with h1 | h2
    · exact compForQ_sound (by omega) (Or.inl rfl) hj h1
    · exact compForQ_sound (by omega) (Or.inr rfl) hj h2
  · simp at hd

end Papers.arxiv_2610_07214.ComputationSieve
