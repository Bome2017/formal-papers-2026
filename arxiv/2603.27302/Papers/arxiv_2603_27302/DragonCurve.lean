module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Wu Chang, Liang-Ting Chen, Shin-Cheng
   Mu, "Folding the dragon", arXiv:2603.27302, https://arxiv.org/abs/2603.27302. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2603_27302.Defs

import Mathlib.Data.Stream.Init
import Papers.arxiv_2603_27302.Interleave

/-!
# Equivalence of Unfolding and Folding Dragon Curve Constructions

Formalization of Sections 2, 3, and 5 of Ting-Wu Chang, Liang-Ting Chen, and Shin-Cheng Mu,
*Folding the dragon* (`arXiv:2603.27302`).

## Main results

* `Papers.arxiv_2603_27302.eq_foldN_iff`: universal property of `foldN` (`main.tex:584-620`).
* `Papers.arxiv_2603_27302.dragonU_eq_foldN`,
  `Papers.arxiv_2603_27302.dragonF_eq_foldN`,
  `Papers.arxiv_2603_27302.dragonF_eq_unfold_foldN`: `foldN` representations (`main.tex:599-620`).
* `Papers.arxiv_2603_27302.exists_interleave_lr_ne_unfold`: counterexample showing the pointwise
  step identity fails for arbitrary turn lists (`main.tex:606-608`).
* `Papers.arxiv_2603_27302.length_dragonF`, `Papers.arxiv_2603_27302.odd_length_dragonF`:
  length `2 ^ n - 1` and oddness for `0 < n` (`main.tex:802-803`).
* `Papers.arxiv_2603_27302.dragonF_succ_eq_unfold`: `dragonF` satisfies the unfolding recurrence
  (`eq:dragonF-rec`, `main.tex:615-618`, `main.tex:749-803`).
* `Papers.arxiv_2603_27302.dragonU_eq_dragonF`: main equivalence `dragonU = dragonF`
  (`main.tex:572, 612-645`).
* `Papers.arxiv_2603_27302.dragon_eq_interleave`,
  `Papers.arxiv_2603_27302.eq_dragon_of_eq_interleave`,
  `Papers.arxiv_2603_27302.take_length_dragon_eq_dragonF`: infinite dragon stream fixed-point
  equation, uniqueness, and finite-order prefix property (`main.tex:954-962`).
-/

public section

namespace Papers.arxiv_2603_27302

/-- Universal property of `foldN`: a function `h : ℕ → α` equals `foldN f e` if and only if
`h 0 = e` and `∀ n, h (n + 1) = f (h n)` (`main.tex:584-620`). -/
theorem eq_foldN_iff {α : Type*} (h : ℕ → α) (f : α → α) (e : α) :
    h = foldN f e ↔ h 0 = e ∧ ∀ n : ℕ, h (n + 1) = f (h n) := by
  constructor
  · rintro rfl
    exact ⟨foldN_zero f e, foldN_succ f e⟩
  · rintro ⟨h0, hs⟩
    funext n
    induction n with
    | zero => rw [foldN_zero, h0]
    | succ n ih => rw [hs, ih, foldN_succ]

/-- `dragonU` expressed as a natural-number fold `foldN` (`main.tex:599-600`). -/
theorem dragonU_eq_foldN :
    dragonU = foldN (fun ts ↦ ts ++ [.L] ++ ts.reverse.map inv) [] :=
  (eq_foldN_iff dragonU _ []).mpr ⟨dragonU_zero, dragonU_succ⟩

/-- `dragonF` expressed as a natural-number fold `foldN` (`main.tex:602-603`). -/
theorem dragonF_eq_foldN : dragonF = foldN (interleave lr) [] :=
  (eq_foldN_iff dragonF _ []).mpr ⟨dragonF_zero, dragonF_succ⟩

/-- The fold-step identity `lr ▷ ts = ts ++ [L] ++ ts.reverse.map inv` does not hold for all
lists `ts : Curve` (`main.tex:606-608`). -/
theorem exists_interleave_lr_ne_unfold :
    ∃ ts : Curve, lr ▷ ts ≠ ts ++ [.L] ++ ts.reverse.map inv := by
  refine ⟨[.R], ?_⟩
  simp

/-- Length of the order-`n` folded dragon curve is `2 ^ n - 1` (`main.tex:803`). -/
@[simp]
theorem length_dragonF (n : ℕ) : (dragonF n).length = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [dragonF_succ, length_interleave, ih, Nat.pow_succ']
    omega

/-- For every positive order `n > 0`, `dragonF n` has odd length (`main.tex:802-803`). -/
theorem odd_length_dragonF {n : ℕ} (hn : 0 < n) : Odd (dragonF n).length := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨k, rfl⟩
  rw [length_dragonF, Nat.pow_succ']
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  exact ⟨2 ^ k - 1, by omega⟩

/-- The folding construction `dragonF` satisfies the unfolding recurrence (`eq:dragonF-rec`,
`main.tex:615-618`, proved by the Section 3 calculation at `main.tex:749-803`). -/
theorem dragonF_succ_eq_unfold (n : ℕ) :
    dragonF (n + 1) = dragonF n ++ [.L] ++ (dragonF n).reverse.map inv := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hodd : Odd (dragonF (m + 1)).length := odd_length_dragonF (Nat.succ_pos m)
      calc
        dragonF (m + 3)
            = lr ▷ dragonF (m + 2) := dragonF_succ (m + 2)
        _ = lr ▷ (dragonF (m + 1) ++ [.L] ++ (dragonF (m + 1)).reverse.map inv) := by
              rw [ih]
        _ = (lr ▷ dragonF (m + 1)) ++ [.L] ++
              (lr ▷ (dragonF (m + 1)).reverse.map inv) :=
              interleave_lr_append_of_odd hodd .L _
        _ = (lr ▷ dragonF (m + 1)) ++ [.L] ++
              (Stream'.map inv lr ▷ (dragonF (m + 1)).reverse).map inv := by
              rw [interleave_map_inv]
        _ = (lr ▷ dragonF (m + 1)) ++ [.L] ++
              (lr ▷ dragonF (m + 1)).reverse.map inv := by
              rw [← reverse_interleave_lr_of_odd hodd]
        _ = dragonF (m + 2) ++ [.L] ++ (dragonF (m + 2)).reverse.map inv := by
              rw [← dragonF_succ]

/-- `dragonF` expressed via the unfolding step of `dragonU`, using `eq_foldN_iff` and
`eq:dragonF-rec` (`main.tex:611-620`). -/
theorem dragonF_eq_unfold_foldN :
    dragonF = foldN (fun ts ↦ ts ++ [.L] ++ ts.reverse.map inv) [] :=
  (eq_foldN_iff dragonF _ []).mpr ⟨dragonF_zero, dragonF_succ_eq_unfold⟩

/-- Functional equivalence of the unfolding and folding constructions (`main.tex:572`), deduced
from the universal property of `foldN` and `eq:dragonF-rec` (`main.tex:611-620`). -/
theorem dragonU_eq_dragonF : dragonU = dragonF :=
  dragonU_eq_foldN.trans dragonF_eq_unfold_foldN.symm

/-- Pointwise equivalence of the unfolding and folding constructions (`main.tex:612-645`). -/
theorem dragonU_eq_dragonF_apply (n : ℕ) : dragonU n = dragonF n :=
  congrFun dragonU_eq_dragonF n

/-- Length of the order-`n` unfolded dragon curve is `2 ^ n - 1`. -/
@[simp]
theorem length_dragonU (n : ℕ) : (dragonU n).length = 2 ^ n - 1 := by
  rw [dragonU_eq_dragonF_apply, length_dragonF]

/-- Order-1 dragon curve is `[L]` (`main.tex:489`). -/
theorem dragonU_one_eq : dragonU 1 = [.L] := by
  simp

/-- Order-2 dragon curve is `[L, L, R]` (`main.tex:489`). -/
theorem dragonU_two_eq : dragonU 2 = [.L, .L, .R] := by
  simp

/-- Order-3 dragon curve is `[L, L, R, L, L, R, R]` (`main.tex:489`). -/
theorem dragonU_three_eq : dragonU 3 = [.L, .L, .R, .L, .L, .R, .R] := by
  simp

/-- Order-4 dragon curve is `LLRLLRRLLLRRLRR` (`main.tex:489`). -/
theorem dragonU_four_eq :
    dragonU 4 = [.L, .L, .R, .L, .L, .R, .R, .L, .L, .L, .R, .R, .L, .R, .R] := by
  simp

/-- Taking `2 * m + 1` elements from the stream interleaving `s₁ ⋈ s₂` equals stream-list
interleaving `s₁ ▷ take m s₂`. -/
theorem take_two_mul_add_one_interleave {α : Type*} (s₁ s₂ : Stream' α) (m : ℕ) :
    Stream'.take (2 * m + 1) (Stream'.interleave s₁ s₂) = s₁ ▷ Stream'.take m s₂ := by
  induction m generalizing s₁ s₂ with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, Stream'.take_succ, Stream'.take_zero, Stream'.take_zero,
      Stream'.interleave_eq, Stream'.head_cons, interleave_nil]
  | succ m ih =>
    have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [hidx, Stream'.interleave_eq, Stream'.take_succ_cons, Stream'.take_succ_cons,
      ih s₁.tail s₂.tail, Stream'.take_succ, interleave_cons]

/-- The infinite-order dragon curve satisfies the fixed-point equation
`dragon = Stream'.interleave lr dragon` (`main.tex:959`). -/
theorem dragon_eq_interleave : dragon = Stream'.interleave lr dragon := by
  ext n
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, get_dragon_two_mul, Stream'.get_interleave_left]
  · rw [get_dragon_two_mul_add_one, Stream'.get_interleave_right]

/-- Uniqueness of the infinite-order dragon curve stream as a fixed point of
`Stream'.interleave lr`. -/
theorem eq_dragon_of_eq_interleave (s : Stream' Turn) (hs : s = Stream'.interleave lr s) :
    s = dragon := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, get_dragon_two_mul]
      conv_lhs => rw [hs]
      exact Stream'.get_interleave_left k lr s
    · rw [get_dragon_two_mul_add_one]
      conv_lhs => rw [hs]
      rw [Stream'.get_interleave_right]
      exact ih k (by omega)

/-- The first `2 ^ n - 1` turns of the infinite dragon stream `dragon` equal `dragonF n`
(`main.tex:962`). -/
theorem take_dragon_eq_dragonF (n : ℕ) : Stream'.take (2 ^ n - 1) dragon = dragonF n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hlen : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      rw [Nat.pow_succ']
      omega
    rw [hlen, dragonF_succ, ← ih]
    conv_lhs => rw [dragon_eq_interleave]
    exact take_two_mul_add_one_interleave lr dragon (2 ^ n - 1)

/-- Every finite-order folded dragon curve `dragonF n` is a prefix of `dragon`
(`main.tex:962`). -/
theorem take_length_dragon_eq_dragonF (n : ℕ) :
    Stream'.take (dragonF n).length dragon = dragonF n := by
  rw [length_dragonF]
  exact take_dragon_eq_dragonF n

/-- Every finite-order unfolded dragon curve `dragonU n` is a prefix of `dragon`
(`main.tex:962`). -/
theorem take_length_dragon_eq_dragonU (n : ℕ) :
    Stream'.take (dragonU n).length dragon = dragonU n := by
  rw [dragonU_eq_dragonF_apply]
  exact take_length_dragon_eq_dragonF n

end Papers.arxiv_2603_27302

end
