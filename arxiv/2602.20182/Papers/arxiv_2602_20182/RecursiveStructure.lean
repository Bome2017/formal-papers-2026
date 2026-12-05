module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoro Okubo, Yuzuri Kashiwagi, Nobumitsu
   Niida, "Recursive Patterns in the Chocolate Game", arXiv:2602.20182,
   https://arxiv.org/abs/2602.20182. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20182.SymmetryAndDoubling

import Mathlib.Data.Nat.Bitwise

/-!
# Binary Block Decomposition of P-Positions in the Square Chocolate Game

This module formalizes Theorem 3.4 in Section 3 (*Recursive Structure of P-Positions*) of Tomoro
Okubo, Yuzuri Kashiwagi, and Nobumitsu Niida, *"Recursive Patterns in the Chocolate Game"*
(`arXiv:2602.20182`), proved in Lean under standard Lean axioms.

## Mathematical Overview

Writing `m = 2 ^ p + s` with `s < 2 ^ p` and `t = 2 ^ p - s`, the `m × m` board decomposes into
four `s × s` corner blocks reproducing `pPositions s s`, a central `t × t` block reproducing
`pPositions t t`, and four off-diagonal strips containing no P-positions. Geometrically,
`pattern m m` is the union of four translated copies of `pattern s s` at the corners and one
translated copy of `pattern t t` at the center (`pattern_decomposition`,
`pattern_decomposition_binary`).

## Main declarations

- `Papers.arxiv_2602_20182.pPositions_decomposition_blocks`,
  `Papers.arxiv_2602_20182.mem_pPositions_decomposition_iff`,
  `Papers.arxiv_2602_20182.pPositions_decomposition`,
  `Papers.arxiv_2602_20182.pattern_decomposition`,
  `Papers.arxiv_2602_20182.pattern_decomposition_binary`,
  `Papers.arxiv_2602_20182.decomposition_eleven_witness`

## Source correspondence

- `main.tex` (Section 3, lines 287–360):
  - Theorem 3.4: `mem_pPositions_decomposition_iff`,
    `pPositions_decomposition`, `pPositions_decomposition_blocks`, `pattern_decomposition`,
    `pattern_decomposition_binary`, `decomposition_eleven_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_20182

open Function Set

/-! ### Private Euclidean and Bitwise Helpers -/

section Helpers

private lemma vec2_eq_iff (a b c d : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[c, d] ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩
  · simpa using congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
  · simpa using congr_arg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) h
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma vadd_vec2 (a b c d : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) +ᵥ !₂[c, d] = !₂[a + c, b + d] := by
  ext k
  fin_cases k <;> simp

private lemma vadd_pattern_eq {aℤ bℤ : ℤ} {a b : ℝ} (ha : a = (aℤ : ℝ)) (hb : b = (bℤ : ℝ))
    (n : ℕ) :
    ((!₂[a, b] +ᵥ ·) '' pattern n n) =
      {q | ∃ i j : ℤ, (i - aℤ, j - bℤ) ∈ pPositions n n ∧
        ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ q = !₂[(i : ℝ) - x, (j : ℝ) - y]} := by
  subst ha hb
  ext q
  simp only [Set.mem_image, mem_pattern_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q₀, ⟨i₀, j₀, hij, x, y, hx0, hx1, hy0, hy1, rfl⟩, rfl⟩
    refine ⟨i₀ + aℤ, j₀ + bℤ, by simpa using hij, x, y, hx0, hx1, hy0, hy1, ?_⟩
    rw [vadd_vec2, vec2_eq_iff]
    push_cast
    constructor <;> ring
  · rintro ⟨i, j, hij, x, y, hx0, hx1, hy0, hy1, rfl⟩
    refine ⟨!₂[((i - aℤ : ℤ) : ℝ) - x, ((j - bℤ : ℤ) : ℝ) - y],
      ⟨i - aℤ, j - bℤ, hij, x, y, hx0, hx1, hy0, hy1, rfl⟩, ?_⟩
    rw [vadd_vec2, vec2_eq_iff]
    push_cast
    constructor <;> ring

private lemma testBit_two_mul_add (b : Bool) (a k : ℕ) :
    (2 * a + b.toNat).testBit k = match k with
      | 0 => b
      | k + 1 => a.testBit k := by
  cases k with
  | zero => cases b <;> simp [Nat.testBit_zero]
  | succ k =>
    rw [Nat.testBit_succ]
    cases b
    · simp
    · simp [show (2 * a + 1) / 2 = a by omega]

private lemma two_mul_xor_two_mul (a b : ℕ) :
    (2 * a) ^^^ (2 * b) = 2 * (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 := testBit_two_mul_add false a k
  have h2 := testBit_two_mul_add false b k
  have h3 := testBit_two_mul_add false (a ^^^ b) k
  simp only [Bool.toNat_false, add_zero] at h1 h2 h3
  rw [Nat.testBit_xor, h1, h2, h3]
  cases k <;> simp

private lemma two_mul_xor_two_mul_add_one (a b : ℕ) :
    (2 * a) ^^^ (2 * b + 1) = 2 * (a ^^^ b) + 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 := testBit_two_mul_add false a k
  have h2 := testBit_two_mul_add true b k
  have h3 := testBit_two_mul_add true (a ^^^ b) k
  simp only [Bool.toNat_true, Bool.toNat_false, add_zero] at h1 h2 h3
  rw [Nat.testBit_xor, h1, h2, h3]
  cases k <;> simp

private lemma two_mul_add_one_xor_two_mul (a b : ℕ) :
    (2 * a + 1) ^^^ (2 * b) = 2 * (a ^^^ b) + 1 := by
  rw [Nat.xor_comm, two_mul_xor_two_mul_add_one, Nat.xor_comm]

private lemma eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  calc
    a = a ^^^ (b ^^^ b) := by rw [Nat.xor_self, Nat.xor_zero]
    _ = (a ^^^ b) ^^^ b := by rw [Nat.xor_assoc]
    _ = b := by rw [h, Nat.zero_xor]

private lemma two_pow_add_eq_xor {p A : ℕ} (hA : A < 2 ^ p) :
    2 ^ p + A = 2 ^ p ^^^ A := by
  induction p generalizing A with
  | zero =>
    have h0 : A = 0 := by omega
    subst h0
    rfl
  | succ p ih =>
    have hdiv : A / 2 < 2 ^ p := by omega
    have hrec := ih hdiv
    rcases Nat.even_or_odd A with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hq : q = (q + q) / 2 := by omega
      rw [← hq] at hrec
      calc
        2 ^ (p + 1) + (q + q) = 2 * (2 ^ p + q) := by ring
        _ = 2 * (2 ^ p ^^^ q) := by rw [hrec]
        _ = (2 * 2 ^ p) ^^^ (2 * q) := (two_mul_xor_two_mul (2 ^ p) q).symm
        _ = 2 ^ (p + 1) ^^^ (q + q) := by ring_nf
    · have hq : q = (2 * q + 1) / 2 := by omega
      rw [← hq] at hrec
      calc
        2 ^ (p + 1) + (2 * q + 1) = 2 * (2 ^ p + q) + 1 := by ring
        _ = 2 * (2 ^ p ^^^ q) + 1 := by rw [hrec]
        _ = (2 * 2 ^ p) ^^^ (2 * q + 1) := (two_mul_xor_two_mul_add_one (2 ^ p) q).symm
        _ = 2 ^ (p + 1) ^^^ (2 * q + 1) := by ring_nf

private lemma xor_eq_two_pow_sub_one {p u v : ℕ} (h : u + v = 2 ^ p - 1) :
    u ^^^ v = 2 ^ p - 1 := by
  induction p generalizing u v with
  | zero =>
    have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    subst hu hv
    rfl
  | succ p ih =>
    have hp_pos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hpow : 2 ^ (p + 1) - 1 = 2 * (2 ^ p - 1) + 1 := by omega
    rw [hpow] at h ⊢
    rcases Nat.even_or_odd u with ⟨u', rfl⟩ | ⟨u', rfl⟩ <;>
      rcases Nat.even_or_odd v with ⟨v', rfl⟩ | ⟨v', rfl⟩
    · omega
    · have huv : u' + v' = 2 ^ p - 1 := by omega
      rw [show u' + u' = 2 * u' by ring, two_mul_xor_two_mul_add_one, ih huv]
    · have huv : u' + v' = 2 ^ p - 1 := by omega
      rw [show v' + v' = 2 * v' by ring, two_mul_add_one_xor_two_mul, ih huv]
    · omega

private lemma testBit_two_pow_add {p A : ℕ} (hA : A < 2 ^ p) :
    (2 ^ p + A).testBit p = true := by
  rw [two_pow_add_eq_xor hA, Nat.testBit_xor, Nat.testBit_two_pow_self,
    Nat.testBit_eq_false_of_lt hA]
  rfl

end Helpers

/-! ### Binary Block Decomposition -/

section Decomposition

private lemma cellValue_decomp_corner_ll {m p s : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) {i j : ℤ} (hi1 : 1 ≤ i) (his : i ≤ s) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    cellValue m m i j = cellValue s s i j := by
  subst hm
  have hsi : ((s : ℤ) - i).toNat < 2 ^ p := by omega
  have hsj : ((s : ℤ) - j).toNat < 2 ^ p := by omega
  have hmi : (((2 ^ p + s : ℕ) : ℤ) - i).toNat = 2 ^ p + ((s : ℤ) - i).toNat := by omega
  have hmj : (((2 ^ p + s : ℕ) : ℤ) - j).toNat = 2 ^ p + ((s : ℤ) - j).toNat := by omega
  rw [cellValue_def, cellValue_def, hmi, hmj,
    two_pow_add_eq_xor hsi, two_pow_add_eq_xor hsj]
  have hre : (i - 1).toNat ^^^ (j - 1).toNat ^^^ (2 ^ p ^^^ ((s : ℤ) - i).toNat) ^^^
      (2 ^ p ^^^ ((s : ℤ) - j).toNat) =
      ((i - 1).toNat ^^^ (j - 1).toNat ^^^ ((s : ℤ) - i).toNat ^^^ ((s : ℤ) - j).toNat) ^^^
      (2 ^ p ^^^ 2 ^ p) := by ac_rfl
  rw [hre, Nat.xor_self, Nat.xor_zero]

private lemma cellValue_decomp_center {m p s t : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) (ht : t = 2 ^ p - s) {i j : ℤ}
    (his : (s : ℤ) + 1 ≤ i) (hip : i ≤ (2 : ℤ) ^ p)
    (hjs : (s : ℤ) + 1 ≤ j) (hjp : j ≤ (2 : ℤ) ^ p) :
    cellValue m m i j = cellValue t t (i - s) (j - s) := by
  have hpZ : ((2 ^ p : ℕ) : ℤ) = (2 : ℤ) ^ p := by push_cast; rfl
  have hmZ : (m : ℤ) = (2 : ℤ) ^ p + s := by rw [hm]; push_cast; rfl
  have htZ : (t : ℤ) = (2 : ℤ) ^ p - s := by rw [ht, Int.ofNat_sub hs.le, hpZ]
  have hx : (i - (s : ℤ) - 1).toNat + ((m : ℤ) - i).toNat = 2 ^ p - 1 := by omega
  have hu : (i - 1).toNat + ((t : ℤ) - (i - s)).toNat = 2 ^ p - 1 := by omega
  have hy : (j - (s : ℤ) - 1).toNat + ((m : ℤ) - j).toNat = 2 ^ p - 1 := by omega
  have hv : (j - 1).toNat + ((t : ℤ) - (j - s)).toNat = 2 ^ p - 1 := by omega
  have hxi : (i - (s : ℤ) - 1).toNat ^^^ ((m : ℤ) - i).toNat =
      (i - 1).toNat ^^^ ((t : ℤ) - (i - s)).toNat :=
    (xor_eq_two_pow_sub_one hx).trans (xor_eq_two_pow_sub_one hu).symm
  have hyj : (j - (s : ℤ) - 1).toNat ^^^ ((m : ℤ) - j).toNat =
      (j - 1).toNat ^^^ ((t : ℤ) - (j - s)).toNat :=
    (xor_eq_two_pow_sub_one hy).trans (xor_eq_two_pow_sub_one hv).symm
  rw [cellValue_def, cellValue_def]
  have hswap1 : ((i - 1).toNat ^^^ ((m : ℤ) - i).toNat) ^^^
      ((i - (s : ℤ) - 1).toNat ^^^ ((t : ℤ) - (i - s)).toNat) = 0 := by
    calc
      ((i - 1).toNat ^^^ ((m : ℤ) - i).toNat) ^^^
          ((i - (s : ℤ) - 1).toNat ^^^ ((t : ℤ) - (i - s)).toNat)
        = ((i - 1).toNat ^^^ ((t : ℤ) - (i - s)).toNat) ^^^
            ((i - (s : ℤ) - 1).toNat ^^^ ((m : ℤ) - i).toNat) := by ac_rfl
      _ = 0 := by rw [hxi, Nat.xor_self]
  have hswap2 : ((j - 1).toNat ^^^ ((m : ℤ) - j).toNat) ^^^
      ((j - (s : ℤ) - 1).toNat ^^^ ((t : ℤ) - (j - s)).toNat) = 0 := by
    calc
      ((j - 1).toNat ^^^ ((m : ℤ) - j).toNat) ^^^
          ((j - (s : ℤ) - 1).toNat ^^^ ((t : ℤ) - (j - s)).toNat)
        = ((j - 1).toNat ^^^ ((t : ℤ) - (j - s)).toNat) ^^^
            ((j - (s : ℤ) - 1).toNat ^^^ ((m : ℤ) - j).toNat) := by ac_rfl
      _ = 0 := by rw [hyj, Nat.xor_self]
  apply eq_of_xor_eq_zero
  calc
    ((i - 1).toNat ^^^ (j - 1).toNat ^^^ ((m : ℤ) - i).toNat ^^^ ((m : ℤ) - j).toNat) ^^^
      ((i - (s : ℤ) - 1).toNat ^^^ (j - (s : ℤ) - 1).toNat ^^^
        ((t : ℤ) - (i - s)).toNat ^^^ ((t : ℤ) - (j - s)).toNat)
      = (((i - 1).toNat ^^^ ((m : ℤ) - i).toNat) ^^^
          ((i - (s : ℤ) - 1).toNat ^^^ ((t : ℤ) - (i - s)).toNat)) ^^^
        (((j - 1).toNat ^^^ ((m : ℤ) - j).toNat) ^^^
          ((j - (s : ℤ) - 1).toNat ^^^ ((t : ℤ) - (j - s)).toNat)) := by ac_rfl
    _ = 0 := by rw [hswap1, hswap2, Nat.xor_self]

private lemma cellValue_decomp_strip_ml_ne_zero {m p s : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) {i j : ℤ} (his : (s : ℤ) + 1 ≤ i) (hip : i ≤ (2 : ℤ) ^ p)
    (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    cellValue m m i j ≠ 0 := by
  have hpZ : ((2 ^ p : ℕ) : ℤ) = (2 : ℤ) ^ p := by push_cast; rfl
  have hmZ : (m : ℤ) = (2 : ℤ) ^ p + s := by rw [hm]; push_cast; rfl
  have ha : (i - 1).toNat < 2 ^ p := by omega
  have hb : (j - 1).toNat < 2 ^ p := by omega
  have hc : ((m : ℤ) - i).toNat < 2 ^ p := by omega
  have hrem : ((s : ℤ) - j).toNat < 2 ^ p := by omega
  have hd : ((m : ℤ) - j).toNat = 2 ^ p + ((s : ℤ) - j).toNat := by omega
  intro hzero
  have hbit := congr_arg (fun n : ℕ ↦ n.testBit p) hzero
  rw [cellValue_def, hd, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_eq_false_of_lt ha, Nat.testBit_eq_false_of_lt hb,
    Nat.testBit_eq_false_of_lt hc, testBit_two_pow_add hrem] at hbit
  simp at hbit

private lemma mem_pPositions_decomp_corner_ll {m p s : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) {i j : ℤ} (hi1 : 1 ≤ i) (his : i ≤ s) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    (i, j) ∈ pPositions m m ↔ (i, j) ∈ pPositions s s := by
  have hBm : (i, j) ∈ board m m := mem_board_iff.mpr ⟨hi1, by omega, hj1, by omega⟩
  have hBs : (i, j) ∈ board s s := mem_board_iff.mpr ⟨hi1, his, hj1, hjs⟩
  rw [mem_pPositions_iff hBm, mem_pPositions_iff hBs,
    cellValue_decomp_corner_ll hm hs hi1 his hj1 hjs]

private lemma mem_pPositions_decomp_corner_lh {m p s : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) {i j : ℤ} (hi1 : 1 ≤ i) (his : i ≤ s)
    (hjp : (2 : ℤ) ^ p + 1 ≤ j) (hjm : j ≤ m) :
    (i, j) ∈ pPositions m m ↔ (i, j - (2 ^ p : ℤ)) ∈ pPositions s s := by
  have hpZ : ((2 ^ p : ℕ) : ℤ) = (2 : ℤ) ^ p := by push_cast; rfl
  have hmZ : (m : ℤ) = (2 : ℤ) ^ p + s := by rw [hm]; push_cast; rfl
  have hBm : (i, j) ∈ board m m := mem_board_iff.mpr ⟨hi1, by omega, by omega, hjm⟩
  have hj'1 : 1 ≤ (s : ℤ) - (j - (2 ^ p : ℤ)) + 1 := by omega
  have hj's : (s : ℤ) - (j - (2 ^ p : ℤ)) + 1 ≤ s := by omega
  have heq : (m : ℤ) - j + 1 = (s : ℤ) - (j - (2 ^ p : ℤ)) + 1 := by omega
  have hBs : (i, j - (2 ^ p : ℤ)) ∈ board s s := mem_board_iff.mpr ⟨hi1, his, by omega, by omega⟩
  rw [← mem_pPositions_symm_snd hBm, heq,
    mem_pPositions_decomp_corner_ll hm hs hi1 his hj'1 hj's, mem_pPositions_symm_snd hBs]

private lemma mem_pPositions_decomp_corner_hl {m p s : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) {i j : ℤ} (hip : (2 : ℤ) ^ p + 1 ≤ i) (him : i ≤ m)
    (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    (i, j) ∈ pPositions m m ↔ (i - (2 ^ p : ℤ), j) ∈ pPositions s s := by
  have hpZ : ((2 ^ p : ℕ) : ℤ) = (2 : ℤ) ^ p := by push_cast; rfl
  have hmZ : (m : ℤ) = (2 : ℤ) ^ p + s := by rw [hm]; push_cast; rfl
  have hBm : (i, j) ∈ board m m := mem_board_iff.mpr ⟨by omega, him, hj1, by omega⟩
  have hi'1 : 1 ≤ (s : ℤ) - (i - (2 ^ p : ℤ)) + 1 := by omega
  have hi's : (s : ℤ) - (i - (2 ^ p : ℤ)) + 1 ≤ s := by omega
  have heq : (m : ℤ) - i + 1 = (s : ℤ) - (i - (2 ^ p : ℤ)) + 1 := by omega
  have hBs : (i - (2 ^ p : ℤ), j) ∈ board s s :=
    mem_board_iff.mpr ⟨by omega, by omega, hj1, hjs⟩
  rw [← mem_pPositions_symm_fst hBm, heq,
    mem_pPositions_decomp_corner_ll hm hs hi'1 hi's hj1 hjs, mem_pPositions_symm_fst hBs]

private lemma mem_pPositions_decomp_corner_hh {m p s : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) {i j : ℤ} (hip : (2 : ℤ) ^ p + 1 ≤ i) (him : i ≤ m)
    (hjp : (2 : ℤ) ^ p + 1 ≤ j) (hjm : j ≤ m) :
    (i, j) ∈ pPositions m m ↔ (i - (2 ^ p : ℤ), j - (2 ^ p : ℤ)) ∈ pPositions s s := by
  have hpZ : ((2 ^ p : ℕ) : ℤ) = (2 : ℤ) ^ p := by push_cast; rfl
  have hmZ : (m : ℤ) = (2 : ℤ) ^ p + s := by rw [hm]; push_cast; rfl
  have hBm : (i, j) ∈ board m m := mem_board_iff.mpr ⟨by omega, him, by omega, hjm⟩
  have hj'1 : 1 ≤ (s : ℤ) - (j - (2 ^ p : ℤ)) + 1 := by omega
  have hj's : (s : ℤ) - (j - (2 ^ p : ℤ)) + 1 ≤ s := by omega
  have heq : (m : ℤ) - j + 1 = (s : ℤ) - (j - (2 ^ p : ℤ)) + 1 := by omega
  have hBs : (i - (2 ^ p : ℤ), j - (2 ^ p : ℤ)) ∈ board s s :=
    mem_board_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  rw [← mem_pPositions_symm_snd hBm, heq,
    mem_pPositions_decomp_corner_hl hm hs hip him hj'1 hj's, mem_pPositions_symm_snd hBs]

private lemma mem_pPositions_decomp_center {m p s t : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) (ht : t = 2 ^ p - s) {i j : ℤ}
    (his : (s : ℤ) + 1 ≤ i) (hip : i ≤ (2 : ℤ) ^ p)
    (hjs : (s : ℤ) + 1 ≤ j) (hjp : j ≤ (2 : ℤ) ^ p) :
    (i, j) ∈ pPositions m m ↔ (i - (s : ℤ), j - (s : ℤ)) ∈ pPositions t t := by
  have hpZ : ((2 ^ p : ℕ) : ℤ) = (2 : ℤ) ^ p := by push_cast; rfl
  have hmZ : (m : ℤ) = (2 : ℤ) ^ p + s := by rw [hm]; push_cast; rfl
  have htZ : (t : ℤ) = (2 : ℤ) ^ p - s := by rw [ht, Int.ofNat_sub hs.le, hpZ]
  have hBm : (i, j) ∈ board m m := mem_board_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  have hBt : (i - (s : ℤ), j - (s : ℤ)) ∈ board t t :=
    mem_board_iff.mpr ⟨by omega, by omega, by omega, by omega⟩
  rw [mem_pPositions_iff hBm, mem_pPositions_iff hBt,
    cellValue_decomp_center hm hs ht his hip hjs hjp]

private lemma not_mem_pPositions_decomp_strip_ml {m p s : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) {i j : ℤ} (his : (s : ℤ) + 1 ≤ i) (hip : i ≤ (2 : ℤ) ^ p)
    (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    (i, j) ∉ pPositions m m := by
  have hpZ : ((2 ^ p : ℕ) : ℤ) = (2 : ℤ) ^ p := by push_cast; rfl
  have hmZ : (m : ℤ) = (2 : ℤ) ^ p + s := by rw [hm]; push_cast; rfl
  have hBm : (i, j) ∈ board m m := mem_board_iff.mpr ⟨by omega, by omega, hj1, by omega⟩
  rw [mem_pPositions_iff hBm]
  exact cellValue_decomp_strip_ml_ne_zero hm hs his hip hj1 hjs

private lemma not_mem_pPositions_decomp_strip_mh {m p s : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) {i j : ℤ} (his : (s : ℤ) + 1 ≤ i) (hip : i ≤ (2 : ℤ) ^ p)
    (hjp : (2 : ℤ) ^ p + 1 ≤ j) (hjm : j ≤ m) :
    (i, j) ∉ pPositions m m := by
  have hpZ : ((2 ^ p : ℕ) : ℤ) = (2 : ℤ) ^ p := by push_cast; rfl
  have hmZ : (m : ℤ) = (2 : ℤ) ^ p + s := by rw [hm]; push_cast; rfl
  have hBm : (i, j) ∈ board m m := mem_board_iff.mpr ⟨by omega, by omega, by omega, hjm⟩
  rw [← mem_pPositions_symm_snd hBm]
  exact not_mem_pPositions_decomp_strip_ml hm hs his hip (by omega) (by omega)

private lemma not_mem_pPositions_decomp_strip_lm {m p s : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) {i j : ℤ} (hi1 : 1 ≤ i) (his : i ≤ s)
    (hjs : (s : ℤ) + 1 ≤ j) (hjp : j ≤ (2 : ℤ) ^ p) :
    (i, j) ∉ pPositions m m := by
  have hpZ : ((2 ^ p : ℕ) : ℤ) = (2 : ℤ) ^ p := by push_cast; rfl
  have hmZ : (m : ℤ) = (2 : ℤ) ^ p + s := by rw [hm]; push_cast; rfl
  have hBm : (i, j) ∈ board m m := mem_board_iff.mpr ⟨hi1, by omega, by omega, by omega⟩
  rw [← mem_pPositions_symm_swap hBm]
  exact not_mem_pPositions_decomp_strip_ml hm hs hjs hjp hi1 his

private lemma not_mem_pPositions_decomp_strip_hm {m p s : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) {i j : ℤ} (hip : (2 : ℤ) ^ p + 1 ≤ i) (him : i ≤ m)
    (hjs : (s : ℤ) + 1 ≤ j) (hjp : j ≤ (2 : ℤ) ^ p) :
    (i, j) ∉ pPositions m m := by
  have hpZ : ((2 ^ p : ℕ) : ℤ) = (2 : ℤ) ^ p := by push_cast; rfl
  have hmZ : (m : ℤ) = (2 : ℤ) ^ p + s := by rw [hm]; push_cast; rfl
  have hBm : (i, j) ∈ board m m := mem_board_iff.mpr ⟨by omega, him, by omega, by omega⟩
  rw [← mem_pPositions_symm_swap hBm]
  exact not_mem_pPositions_decomp_strip_mh hm hs hjs hjp hip him

/-- Block-by-block characterization of the binary decomposition for `m = 2 ^ p + s` (`s < 2 ^ p`,
`t = 2 ^ p - s`): the four `s × s` corners reproduce `pPositions s s`, the central `t × t` square
reproduces `pPositions t t`, and the four off-diagonal strips contain no P-positions. -/
theorem pPositions_decomposition_blocks {m p s t : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) (ht : t = 2 ^ p - s) :
    (∀ i j : ℤ, 1 ≤ i → i ≤ s → 1 ≤ j → j ≤ s →
      ((i, j) ∈ pPositions m m ↔ (i, j) ∈ pPositions s s)) ∧
    (∀ i j : ℤ, 1 ≤ i → i ≤ s → (2 : ℤ) ^ p + 1 ≤ j → j ≤ m →
      ((i, j) ∈ pPositions m m ↔ (i, j - (2 ^ p : ℤ)) ∈ pPositions s s)) ∧
    (∀ i j : ℤ, (2 : ℤ) ^ p + 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ s →
      ((i, j) ∈ pPositions m m ↔ (i - (2 ^ p : ℤ), j) ∈ pPositions s s)) ∧
    (∀ i j : ℤ, (2 : ℤ) ^ p + 1 ≤ i → i ≤ m → (2 : ℤ) ^ p + 1 ≤ j → j ≤ m →
      ((i, j) ∈ pPositions m m ↔ (i - (2 ^ p : ℤ), j - (2 ^ p : ℤ)) ∈ pPositions s s)) ∧
    (∀ i j : ℤ, (s : ℤ) + 1 ≤ i → i ≤ (2 : ℤ) ^ p → (s : ℤ) + 1 ≤ j → j ≤ (2 : ℤ) ^ p →
      ((i, j) ∈ pPositions m m ↔ (i - (s : ℤ), j - (s : ℤ)) ∈ pPositions t t)) ∧
    (∀ i j : ℤ, (s : ℤ) + 1 ≤ i → i ≤ (2 : ℤ) ^ p → 1 ≤ j → j ≤ s →
      (i, j) ∉ pPositions m m) ∧
    (∀ i j : ℤ, (s : ℤ) + 1 ≤ i → i ≤ (2 : ℤ) ^ p → (2 : ℤ) ^ p + 1 ≤ j → j ≤ m →
      (i, j) ∉ pPositions m m) ∧
    (∀ i j : ℤ, 1 ≤ i → i ≤ s → (s : ℤ) + 1 ≤ j → j ≤ (2 : ℤ) ^ p →
      (i, j) ∉ pPositions m m) ∧
    (∀ i j : ℤ, (2 : ℤ) ^ p + 1 ≤ i → i ≤ m → (s : ℤ) + 1 ≤ j → j ≤ (2 : ℤ) ^ p →
      (i, j) ∉ pPositions m m) :=
  ⟨fun _ _ ↦ mem_pPositions_decomp_corner_ll hm hs,
   fun _ _ ↦ mem_pPositions_decomp_corner_lh hm hs,
   fun _ _ ↦ mem_pPositions_decomp_corner_hl hm hs,
   fun _ _ ↦ mem_pPositions_decomp_corner_hh hm hs,
   fun _ _ ↦ mem_pPositions_decomp_center hm hs ht,
   fun _ _ ↦ not_mem_pPositions_decomp_strip_ml hm hs,
   fun _ _ ↦ not_mem_pPositions_decomp_strip_mh hm hs,
   fun _ _ ↦ not_mem_pPositions_decomp_strip_lm hm hs,
   fun _ _ ↦ not_mem_pPositions_decomp_strip_hm hm hs⟩

/-- Pointwise P-position decomposition for `m = 2 ^ p + s` (`s < 2 ^ p`, `t = 2 ^ p - s`):
a cell `(i, j)` belongs to `pPositions m m` if and only if it belongs to one of the four corner
copies of `pPositions s s` or the central shifted copy of `pPositions t t`. -/
theorem mem_pPositions_decomposition_iff {m p s t : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) (ht : t = 2 ^ p - s) (i j : ℤ) :
    (i, j) ∈ pPositions m m ↔
      (i, j) ∈ pPositions s s ∨
      (i, j - (2 ^ p : ℤ)) ∈ pPositions s s ∨
      (i - (2 ^ p : ℤ), j) ∈ pPositions s s ∨
      (i - (2 ^ p : ℤ), j - (2 ^ p : ℤ)) ∈ pPositions s s ∨
      (i - (s : ℤ), j - (s : ℤ)) ∈ pPositions t t := by
  have hpZ : ((2 ^ p : ℕ) : ℤ) = (2 : ℤ) ^ p := by push_cast; rfl
  have hmZ : (m : ℤ) = (2 : ℤ) ^ p + s := by rw [hm]; push_cast; rfl
  have htZ : (t : ℤ) = (2 : ℤ) ^ p - s := by rw [ht, Int.ofNat_sub hs.le, hpZ]
  constructor
  · intro hij
    have hB := mem_board_iff.mp (pPositions_subset_board m m hij)
    dsimp only at hB
    have hi_cases : (1 ≤ i ∧ i ≤ s) ∨ ((s : ℤ) + 1 ≤ i ∧ i ≤ (2 : ℤ) ^ p) ∨
        ((2 : ℤ) ^ p + 1 ≤ i ∧ i ≤ m) := by omega
    have hj_cases : (1 ≤ j ∧ j ≤ s) ∨ ((s : ℤ) + 1 ≤ j ∧ j ≤ (2 : ℤ) ^ p) ∨
        ((2 : ℤ) ^ p + 1 ≤ j ∧ j ≤ m) := by omega
    rcases hi_cases with ⟨hi1, his⟩ | ⟨his, hip⟩ | ⟨hip, him⟩ <;>
      rcases hj_cases with ⟨hj1, hjs⟩ | ⟨hjs, hjp⟩ | ⟨hjp, hjm⟩
    · exact .inl ((mem_pPositions_decomp_corner_ll hm hs hi1 his hj1 hjs).mp hij)
    · exact absurd hij (not_mem_pPositions_decomp_strip_lm hm hs hi1 his hjs hjp)
    · exact .inr (.inl ((mem_pPositions_decomp_corner_lh hm hs hi1 his hjp hjm).mp hij))
    · exact absurd hij (not_mem_pPositions_decomp_strip_ml hm hs his hip hj1 hjs)
    · exact .inr (.inr (.inr (.inr
        ((mem_pPositions_decomp_center hm hs ht his hip hjs hjp).mp hij))))
    · exact absurd hij (not_mem_pPositions_decomp_strip_mh hm hs his hip hjp hjm)
    · exact .inr (.inr (.inl ((mem_pPositions_decomp_corner_hl hm hs hip him hj1 hjs).mp hij)))
    · exact absurd hij (not_mem_pPositions_decomp_strip_hm hm hs hip him hjs hjp)
    · exact .inr (.inr (.inr (.inl
        ((mem_pPositions_decomp_corner_hh hm hs hip him hjp hjm).mp hij))))
  · rintro (h | h | h | h | h)
    · have hB := mem_board_iff.mp (pPositions_subset_board s s h)
      exact (mem_pPositions_decomp_corner_ll hm hs hB.1 hB.2.1 hB.2.2.1 hB.2.2.2).mpr h
    · have hB := mem_board_iff.mp (pPositions_subset_board s s h)
      dsimp only at hB
      exact (mem_pPositions_decomp_corner_lh hm hs hB.1 hB.2.1 (by omega) (by omega)).mpr h
    · have hB := mem_board_iff.mp (pPositions_subset_board s s h)
      dsimp only at hB
      exact (mem_pPositions_decomp_corner_hl hm hs (by omega) (by omega) hB.2.2.1 hB.2.2.2).mpr h
    · have hB := mem_board_iff.mp (pPositions_subset_board s s h)
      dsimp only at hB
      exact (mem_pPositions_decomp_corner_hh hm hs
        (by omega) (by omega) (by omega) (by omega)).mpr h
    · have hB := mem_board_iff.mp (pPositions_subset_board t t h)
      dsimp only at hB
      exact (mem_pPositions_decomp_center hm hs ht
        (by omega) (by omega) (by omega) (by omega)).mpr h

/-- Set decomposition of `pPositions m m` for `m = 2 ^ p + s` (`s < 2 ^ p`, `t = 2 ^ p - s`) into
four corner copies of `pPositions s s` and one central copy of `pPositions t t`. -/
theorem pPositions_decomposition {m p s t : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) (ht : t = 2 ^ p - s) :
    pPositions m m =
      pPositions s s ∪
      ((((0 : ℤ), (2 ^ p : ℤ)) +ᵥ ·) '' pPositions s s) ∪
      ((((2 ^ p : ℤ), (0 : ℤ)) +ᵥ ·) '' pPositions s s) ∪
      ((((2 ^ p : ℤ), (2 ^ p : ℤ)) +ᵥ ·) '' pPositions s s) ∪
      ((((s : ℤ), (s : ℤ)) +ᵥ ·) '' pPositions t t) := by
  have hvadd_iff : ∀ (n : ℕ) (u v i j : ℤ),
      (∃ a b : ℤ, (a, b) ∈ pPositions n n ∧ ((u, v) +ᵥ (a, b)) = (i, j)) ↔
        (i - u, j - v) ∈ pPositions n n := by
    intro n u v i j
    constructor
    · rintro ⟨a, b, hab, h⟩
      have ha : u + a = i := congr_arg Prod.fst h
      have hb : v + b = j := congr_arg Prod.snd h
      have h1 : a = i - u := by omega
      have h2 : b = j - v := by omega
      rwa [h1, h2] at hab
    · intro h
      exact ⟨i - u, j - v, h, Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
  ext ⟨i, j⟩
  simp only [Set.mem_union, Set.mem_image, Prod.exists]
  rw [hvadd_iff s 0 (2 ^ p : ℤ) i j, hvadd_iff s (2 ^ p : ℤ) 0 i j,
    hvadd_iff s (2 ^ p : ℤ) (2 ^ p : ℤ) i j, hvadd_iff t (s : ℤ) (s : ℤ) i j,
    mem_pPositions_decomposition_iff hm hs ht i j]
  simp only [sub_zero]
  tauto

/-- Geometric block decomposition of `pattern m m` for `m = 2 ^ p + s` with `s < 2 ^ p` and
`t = 2 ^ p - s`: `pattern m m` is the union of four translated copies of `pattern s s` at the
corners and one translated copy of `pattern t t` at the center. -/
theorem pattern_decomposition {m p s t : ℕ} (hm : m = 2 ^ p + s)
    (hs : s < 2 ^ p) (ht : t = 2 ^ p - s) :
    pattern m m =
      pattern s s ∪
      ((!₂[0, (2 ^ p : ℝ)] +ᵥ ·) '' pattern s s) ∪
      ((!₂[(2 ^ p : ℝ), 0] +ᵥ ·) '' pattern s s) ∪
      ((!₂[(2 ^ p : ℝ), (2 ^ p : ℝ)] +ᵥ ·) '' pattern s s) ∪
      ((!₂[(s : ℝ), (s : ℝ)] +ᵥ ·) '' pattern t t) := by
  have hpR : (2 ^ p : ℝ) = (((2 : ℤ) ^ p : ℤ) : ℝ) := by push_cast; rfl
  have hsR : (s : ℝ) = ((s : ℤ) : ℝ) := rfl
  have h0R : (0 : ℝ) = ((0 : ℤ) : ℝ) := by norm_num
  ext q
  simp only [Set.mem_union,
    vadd_pattern_eq h0R hpR, vadd_pattern_eq hpR h0R, vadd_pattern_eq hpR hpR,
    vadd_pattern_eq hsR hsR, mem_pattern_iff, Set.mem_ofPred_eq, sub_zero]
  simp_rw [mem_pPositions_decomposition_iff hm hs ht, or_and_right, exists_or]
  simp only [or_assoc]

private lemma sum_binary_lt_two_pow {a : ℕ → ℕ} (ha : ∀ r, a r = 0 ∨ a r = 1) (n : ℕ) :
    ∑ r ∈ Finset.range n, a r * 2 ^ r < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have han : a n * 2 ^ n ≤ 2 ^ n := by
      rcases ha n with h | h <;> simp [h]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

/-- Binary-expansion formulation of the block decomposition: for
`m = (∑ r ∈ Finset.range (k + 1), a r * 2 ^ r) + 2 ^ (k + 1)` with binary digits
`∀ r, a r = 0 ∨ a r = 1`, `s = ∑ r ∈ Finset.range (k + 1), a r * 2 ^ r`, and
`t = 2 ^ (k + 1) - s`, `pattern m m` decomposes into four corner copies of `pattern s s` and one
central copy of `pattern t t`. -/
theorem pattern_decomposition_binary {m k : ℕ} {a : ℕ → ℕ}
    (ha : ∀ r, a r = 0 ∨ a r = 1)
    (hm : m = (∑ r ∈ Finset.range (k + 1), a r * 2 ^ r) + 2 ^ (k + 1)) :
    let s := ∑ r ∈ Finset.range (k + 1), a r * 2 ^ r
    let t := 2 ^ (k + 1) - s
    pattern m m =
      pattern s s ∪
      ((!₂[0, (2 ^ (k + 1) : ℝ)] +ᵥ ·) '' pattern s s) ∪
      ((!₂[(2 ^ (k + 1) : ℝ), 0] +ᵥ ·) '' pattern s s) ∪
      ((!₂[(2 ^ (k + 1) : ℝ), (2 ^ (k + 1) : ℝ)] +ᵥ ·) '' pattern s s) ∪
      ((!₂[(s : ℝ), (s : ℝ)] +ᵥ ·) '' pattern t t) :=
  pattern_decomposition (hm.trans (add_comm _ _)) (sum_binary_lt_two_pow ha (k + 1)) rfl

/-- Concrete witness of the binary block decomposition for `m = 11` (`11 = 2 ^ 3 + 3`,
`s = 3`, `t = 5`), exhibiting the full `pattern 11 11` and `pPositions 11 11` decompositions into
four copies of `3 × 3` and one central copy of `5 × 5`, along with representative P-positions in all
five blocks and non-P-positions in the off-diagonal strips. -/
theorem decomposition_eleven_witness :
    pattern 11 11 =
      pattern 3 3 ∪
      ((!₂[(0 : ℝ), 8] +ᵥ ·) '' pattern 3 3) ∪
      ((!₂[8, (0 : ℝ)] +ᵥ ·) '' pattern 3 3) ∪
      ((!₂[(8 : ℝ), 8] +ᵥ ·) '' pattern 3 3) ∪
      ((!₂[(3 : ℝ), 3] +ᵥ ·) '' pattern 5 5) ∧
    pPositions 11 11 =
      pPositions 3 3 ∪
      ((((0 : ℤ), (8 : ℤ)) +ᵥ ·) '' pPositions 3 3) ∪
      ((((8 : ℤ), (0 : ℤ)) +ᵥ ·) '' pPositions 3 3) ∪
      ((((8 : ℤ), (8 : ℤ)) +ᵥ ·) '' pPositions 3 3) ∪
      ((((3 : ℤ), (3 : ℤ)) +ᵥ ·) '' pPositions 5 5) ∧
    ((1 : ℤ), (1 : ℤ)) ∈ pPositions 11 11 ∧
    ((1 : ℤ), (11 : ℤ)) ∈ pPositions 11 11 ∧
    ((11 : ℤ), (1 : ℤ)) ∈ pPositions 11 11 ∧
    ((11 : ℤ), (11 : ℤ)) ∈ pPositions 11 11 ∧
    ((4 : ℤ), (4 : ℤ)) ∈ pPositions 11 11 ∧
    ((5 : ℤ), (7 : ℤ)) ∈ pPositions 11 11 ∧
    ((2 : ℤ), (4 : ℤ)) ∈ pPositions 5 5 ∧
    ((4 : ℤ), (1 : ℤ)) ∉ pPositions 11 11 ∧
    ((4 : ℤ), (9 : ℤ)) ∉ pPositions 11 11 ∧
    ((1 : ℤ), (4 : ℤ)) ∉ pPositions 11 11 ∧
    ((9 : ℤ), (4 : ℤ)) ∉ pPositions 11 11 ∧
    !₂[(5 : ℝ), (7 : ℝ)] ∈ pattern 11 11 := by
  have hpR : (2 ^ 3 : ℝ) = 8 := by norm_num
  have hpZ : (2 ^ 3 : ℤ) = 8 := by norm_num
  have hpat : pattern 11 11 =
      pattern 3 3 ∪
      ((!₂[(0 : ℝ), 8] +ᵥ ·) '' pattern 3 3) ∪
      ((!₂[8, (0 : ℝ)] +ᵥ ·) '' pattern 3 3) ∪
      ((!₂[(8 : ℝ), 8] +ᵥ ·) '' pattern 3 3) ∪
      ((!₂[(3 : ℝ), 3] +ᵥ ·) '' pattern 5 5) := by
    have h := pattern_decomposition (m := 11) (p := 3) (s := 3) (t := 5) rfl (by omega) rfl
    rwa [hpR] at h
  have hpos : pPositions 11 11 =
      pPositions 3 3 ∪
      ((((0 : ℤ), (8 : ℤ)) +ᵥ ·) '' pPositions 3 3) ∪
      ((((8 : ℤ), (0 : ℤ)) +ᵥ ·) '' pPositions 3 3) ∪
      ((((8 : ℤ), (8 : ℤ)) +ᵥ ·) '' pPositions 3 3) ∪
      ((((3 : ℤ), (3 : ℤ)) +ᵥ ·) '' pPositions 5 5) := by
    have h := pPositions_decomposition (m := 11) (p := 3) (s := 3) (t := 5) rfl (by omega) rfl
    rwa [hpZ] at h
  have h57 : ((5 : ℤ), (7 : ℤ)) ∈ pPositions 11 11 := by
    rw [nimCriterion (mem_board_iff.mpr (by omega))]; decide
  refine ⟨hpat, hpos, ?_, ?_, ?_, ?_, ?_, h57, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nimCriterion (mem_board_iff.mpr (by omega))]; decide
  · rw [nimCriterion (mem_board_iff.mpr (by omega))]; decide
  · rw [nimCriterion (mem_board_iff.mpr (by omega))]; decide
  · rw [nimCriterion (mem_board_iff.mpr (by omega))]; decide
  · rw [nimCriterion (mem_board_iff.mpr (by omega))]; decide
  · rw [nimCriterion (mem_board_iff.mpr (by omega))]; decide
  · rw [nimCriterion (mem_board_iff.mpr (by omega))]; decide
  · rw [nimCriterion (mem_board_iff.mpr (by omega))]; decide
  · rw [nimCriterion (mem_board_iff.mpr (by omega))]; decide
  · rw [nimCriterion (mem_board_iff.mpr (by omega))]; decide
  · refine mem_pattern_iff.mpr ⟨5, 7, h57, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, ?_⟩
    rw [vec2_eq_iff]
    norm_num

end Decomposition

end Papers.arxiv_2602_20182
