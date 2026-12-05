module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Fin
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Directed Hamiltonian Cycle Sequences for Tillson's Decomposition

This module defines the $2r + 1$ explicit directed Hamiltonian permutations
`tillsonDirPerm r hr k` on `Fin (2 * r + 2)` for every $r \ge 4$, together with evaluation
lemmas for each base and patched cycle family, used in `TillsonDecomposition.lean` to prove
Lemma 6.2 (`\label{lem:hamilton}`) of `arXiv:2610.33653v1`.

## Main declarations

- `Papers.«arxiv-2610.33653».tillsonRaw`: raw index-to-vertex table for the $k$-th cycle.
- `Papers.«arxiv-2610.33653».tillsonDirPerm`: the $k$-th directed Hamiltonian cycle on
  `Fin (2 * r + 2)` ($r \ge 4$).
- `Papers.«arxiv-2610.33653».tillsonDirPerm_apply_val`: valuation identity
  `(tillsonDirPerm r hr k idx).val = tillsonRaw r k.val idx.val`.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 6 (`\label{lem:hamilton}`): explicit cycle construction for Tillson's theorem
  ($n = 2r + 2 \ge 10$).

-/

public section

namespace Papers.arxiv_2610_33653

/-! ### Non-branching conditional reduction helpers -/

private lemma ite_eq_then {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by
  simp only [h, ↓reduceIte]

private lemma ite_eq_else {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by
  simp only [h, ↓reduceIte]

/-! ### Zigzag permutation and shifted cycle sequences -/

/-- Canonical zigzag sequence on `{0, ..., 2*r - 1}`: `0, 2r-1, 1, 2r-2, ...`. -/
def zigzagRaw (r idx : ℕ) : ℕ :=
  if idx % 2 = 0 then idx / 2 else 2 * r - 1 - idx / 2

lemma zigzagRaw_lt {r idx : ℕ} (h : idx < 2 * r) : zigzagRaw r idx < 2 * r := by
  dsimp [zigzagRaw]
  split_ifs <;> omega

lemma zigzagRaw_even {r idx : ℕ} (h : idx % 2 = 0) : zigzagRaw r idx = idx / 2 := by
  dsimp [zigzagRaw]; rw [ite_eq_then h]

lemma zigzagRaw_odd {r idx : ℕ} (h : idx % 2 ≠ 0) :
    zigzagRaw r idx = 2 * r - 1 - idx / 2 := by
  dsimp [zigzagRaw]; rw [ite_eq_else h]

private lemma zigzagRaw_inj {r i j : ℕ} (hi : i < 2 * r) (hj : j < 2 * r)
    (h : zigzagRaw r i = zigzagRaw r j) : i = j := by
  dsimp [zigzagRaw] at h
  split_ifs at h with h1 h2 h2 <;> omega

private lemma mod_eq_imp_eq_of_lt {a b t m : ℕ} (ha : a < m) (hb : b < m)
    (h : (a + t) % m = (b + t) % m) : a = b := by
  have hm : 0 < m := by omega
  have h1 : m * ((a + t) / m) + (a + t) % m = a + t := Nat.div_add_mod (a + t) m
  have h2 : m * ((b + t) / m) + (b + t) % m = b + t := Nat.div_add_mod (b + t) m
  have hq : (a + t) / m = (b + t) / m := by
    by_cases hlt : (a + t) / m < (b + t) / m
    · have : m * ((a + t) / m + 1) ≤ m * ((b + t) / m) :=
        Nat.mul_le_mul_left m hlt
      rw [Nat.mul_add, mul_one] at this
      omega
    · by_cases hgt : (b + t) / m < (a + t) / m
      · have : m * ((b + t) / m + 1) ≤ m * ((a + t) / m) :=
          Nat.mul_le_mul_left m hgt
        rw [Nat.mul_add, mul_one] at this
        omega
      · omega
  rw [hq] at h1
  omega

/-- Index shift into `zigzagRaw` for the generic shifted cycle `genericCycleRaw r t`. -/
def genericCycleIdx (r idx : ℕ) : ℕ :=
  if idx ≤ 2 * r - 2 then idx + 1 else idx - 2 * r

lemma genericCycleIdx_le {r idx : ℕ} (h : idx ≤ 2 * r - 2) :
    genericCycleIdx r idx = idx + 1 := by
  dsimp [genericCycleIdx]; rw [ite_eq_then h]

lemma genericCycleIdx_gt {r idx : ℕ} (h : ¬idx ≤ 2 * r - 2) :
    genericCycleIdx r idx = idx - 2 * r := by
  dsimp [genericCycleIdx]; rw [ite_eq_else h]

private lemma genericCycleIdx_lt {r idx : ℕ} (hr : 4 ≤ r)
    (_h1 : idx ≠ 2 * r - 1) (hlt : idx < 2 * r + 2) :
    genericCycleIdx r idx < 2 * r := by
  dsimp [genericCycleIdx]
  split_ifs <;> omega

private lemma genericCycleIdx_inj {r i j : ℕ} (hr : 4 ≤ r)
    (hi : i < 2 * r + 2) (hj : j < 2 * r + 2)
    (hi0 : i ≠ 0) (hi1 : i ≠ 2 * r - 1)
    (hj0 : j ≠ 0) (hj1 : j ≠ 2 * r - 1)
    (h : genericCycleIdx r i = genericCycleIdx r j) : i = j := by
  dsimp [genericCycleIdx] at h
  split_ifs at h <;> omega

/-- Generic shifted cycle sequence with shift `t ∈ {0, ..., 2*r - 1}`. -/
def genericCycleRaw (r t idx : ℕ) : ℕ :=
  if idx = 0 then 2 * r
  else if idx = 2 * r - 1 then 2 * r + 1
  else (zigzagRaw r (genericCycleIdx r idx) + t) % (2 * r)

lemma genericCycleRaw_zero (r t : ℕ) : genericCycleRaw r t 0 = 2 * r := by
  dsimp [genericCycleRaw]

lemma genericCycleRaw_two_r_sub_one {r t : ℕ} (hr : 4 ≤ r) :
    genericCycleRaw r t (2 * r - 1) = 2 * r + 1 := by
  dsimp [genericCycleRaw]; rw [ite_eq_else (by omega), ite_eq_then rfl]

lemma genericCycleRaw_other {r t idx : ℕ} (h0 : idx ≠ 0) (h1 : idx ≠ 2 * r - 1) :
    genericCycleRaw r t idx = (zigzagRaw r (genericCycleIdx r idx) + t) % (2 * r) := by
  dsimp [genericCycleRaw]; rw [ite_eq_else h0, ite_eq_else h1]

private lemma genericCycleRaw_lt {r t idx : ℕ} (hr : 4 ≤ r) :
    genericCycleRaw r t idx < 2 * r + 2 := by
  dsimp [genericCycleRaw]
  split_ifs
  · omega
  · omega
  · have := Nat.mod_lt (zigzagRaw r (genericCycleIdx r idx) + t) (by omega : 0 < 2 * r)
    omega

private lemma genericCycleRaw_inj {r t i j : ℕ} (hr : 4 ≤ r)
    (hi : i < 2 * r + 2) (hj : j < 2 * r + 2)
    (h : genericCycleRaw r t i = genericCycleRaw r t j) : i = j := by
  dsimp [genericCycleRaw] at h
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte] at h
    by_cases hj0 : j = 0; · omega
    simp only [hj0, ↓reduceIte] at h
    by_cases hj1 : j = 2 * r - 1
    · simp only [hj1, ↓reduceIte] at h; omega
    · simp only [hj1, ↓reduceIte] at h
      have := Nat.mod_lt (zigzagRaw r (genericCycleIdx r j) + t) (by omega : 0 < 2 * r); omega
  · simp only [hi0, ↓reduceIte] at h
    by_cases hi1 : i = 2 * r - 1
    · simp only [hi1, ↓reduceIte] at h
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at h; omega
      · simp only [hj0, ↓reduceIte] at h
        by_cases hj1 : j = 2 * r - 1; · omega
        · simp only [hj1, ↓reduceIte] at h
          have := Nat.mod_lt (zigzagRaw r (genericCycleIdx r j) + t) (by omega : 0 < 2 * r); omega
    · simp only [hi1, ↓reduceIte] at h
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at h
        have := Nat.mod_lt (zigzagRaw r (genericCycleIdx r i) + t) (by omega : 0 < 2 * r); omega
      · simp only [hj0, ↓reduceIte] at h
        by_cases hj1 : j = 2 * r - 1
        · simp only [hj1, ↓reduceIte] at h
          have := Nat.mod_lt (zigzagRaw r (genericCycleIdx r i) + t) (by omega : 0 < 2 * r); omega
        · simp only [hj1, ↓reduceIte] at h
          have hφi := genericCycleIdx_lt hr hi1 hi
          have hφj := genericCycleIdx_lt hr hj1 hj
          have heq := zigzagRaw_inj hφi hφj
            (mod_eq_imp_eq_of_lt (zigzagRaw_lt hφi) (zigzagRaw_lt hφj) h)
          exact genericCycleIdx_inj hr hi hj hi0 hi1 hj0 hj1 heq

/-- Cycle `k = 0`: `[2r + 1, 2r] ++ zigzagRaw`. -/
def cycleZeroRaw (r idx : ℕ) : ℕ :=
  if idx = 0 then 2 * r + 1
  else if idx = 1 then 2 * r
  else zigzagRaw r (idx - 2)

lemma cycleZeroRaw_zero (r : ℕ) : cycleZeroRaw r 0 = 2 * r + 1 := by
  dsimp [cycleZeroRaw]

lemma cycleZeroRaw_one (r : ℕ) : cycleZeroRaw r 1 = 2 * r := by
  dsimp [cycleZeroRaw]

lemma cycleZeroRaw_other {r idx : ℕ} (h0 : idx ≠ 0) (h1 : idx ≠ 1) :
    cycleZeroRaw r idx = zigzagRaw r (idx - 2) := by
  dsimp [cycleZeroRaw]; rw [ite_eq_else h0, ite_eq_else h1]

private lemma cycleZeroRaw_lt {r idx : ℕ} (hr : 4 ≤ r) (hidx : idx < 2 * r + 2) :
    cycleZeroRaw r idx < 2 * r + 2 := by
  dsimp [cycleZeroRaw]
  split_ifs with h0 h1
  · omega
  · omega
  · have := zigzagRaw_lt (r := r) (idx := idx - 2) (by omega)
    omega

private lemma cycleZeroRaw_inj {r i j : ℕ} (hr : 4 ≤ r) (hi : i < 2 * r + 2) (hj : j < 2 * r + 2)
    (h : cycleZeroRaw r i = cycleZeroRaw r j) : i = j := by
  dsimp [cycleZeroRaw] at h
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte] at h
    by_cases hj0 : j = 0; · omega
    simp only [hj0, ↓reduceIte] at h
    by_cases hj1 : j = 1
    · simp only [hj1, ↓reduceIte] at h; omega
    · simp only [hj1, ↓reduceIte] at h
      have := zigzagRaw_lt (r := r) (idx := j - 2) (by omega); omega
  · simp only [hi0, ↓reduceIte] at h
    by_cases hi1 : i = 1
    · simp only [hi1, ↓reduceIte] at h
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at h; omega
      · simp only [hj0, ↓reduceIte] at h
        by_cases hj1 : j = 1; · omega
        · simp only [hj1, ↓reduceIte] at h
          have := zigzagRaw_lt (r := r) (idx := j - 2) (by omega); omega
    · simp only [hi1, ↓reduceIte] at h
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at h
        have := zigzagRaw_lt (r := r) (idx := i - 2) (by omega); omega
      · simp only [hj0, ↓reduceIte] at h
        by_cases hj1 : j = 1
        · simp only [hj1, ↓reduceIte] at h
          have := zigzagRaw_lt (r := r) (idx := i - 2) (by omega); omega
        · simp only [hj1, ↓reduceIte] at h
          have := zigzagRaw_inj (r := r) (by omega) (by omega) h
          omega

/-- Cycle `k = 2r`: `[2r, 1, 3, ..., 2r - 1, 2r + 1, 0, 2, ..., 2r - 2]`. -/
def cycleCNRaw (r idx : ℕ) : ℕ :=
  if idx = 0 then 2 * r
  else if idx ≤ r then 2 * (idx - 1) + 1
  else if idx = r + 1 then 2 * r + 1
  else 2 * (idx - (r + 2))

lemma cycleCNRaw_zero (r : ℕ) : cycleCNRaw r 0 = 2 * r := by
  dsimp [cycleCNRaw]

lemma cycleCNRaw_le_r {r idx : ℕ} (h0 : idx ≠ 0) (hr : idx ≤ r) :
    cycleCNRaw r idx = 2 * (idx - 1) + 1 := by
  dsimp [cycleCNRaw]; rw [ite_eq_else h0, ite_eq_then hr]

lemma cycleCNRaw_r_add_one (r : ℕ) : cycleCNRaw r (r + 1) = 2 * r + 1 := by
  dsimp [cycleCNRaw]; split_ifs <;> omega

lemma cycleCNRaw_gt {r idx : ℕ} (hgt : r + 2 ≤ idx) :
    cycleCNRaw r idx = 2 * (idx - (r + 2)) := by
  dsimp [cycleCNRaw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega)]

private lemma cycleCNRaw_lt {r idx : ℕ} (hr : 4 ≤ r) (hidx : idx < 2 * r + 2) :
    cycleCNRaw r idx < 2 * r + 2 := by
  dsimp [cycleCNRaw]
  split_ifs <;> omega

private lemma cycleCNRaw_inj {r i j : ℕ} (hr : 4 ≤ r) (hi : i < 2 * r + 2) (hj : j < 2 * r + 2)
    (h : cycleCNRaw r i = cycleCNRaw r j) : i = j := by
  dsimp [cycleCNRaw] at h
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte] at h; split_ifs at h <;> omega
  · simp only [hi0, ↓reduceIte] at h
    by_cases hir : i ≤ r
    · simp only [hir, ↓reduceIte] at h; split_ifs at h <;> omega
    · simp only [hir, ↓reduceIte] at h
      by_cases hir1 : i = r + 1
      · simp only [hir1, ↓reduceIte] at h; split_ifs at h <;> omega
      · simp only [hir1, ↓reduceIte] at h; split_ifs at h <;> omega

/-! ### Patched cycles for even `r ≥ 4` -/

/-- Index permutation into `zigzagRaw` for `cycleEvenN1Raw`. -/
def cycleEvenN1Idx (r idx : ℕ) : ℕ :=
  if idx = 1 then 2 * r - 1
  else if idx = 3 then 0
  else if idx = 4 then 1
  else idx - 3

lemma cycleEvenN1Idx_one (r : ℕ) : cycleEvenN1Idx r 1 = 2 * r - 1 := by
  dsimp [cycleEvenN1Idx]

lemma cycleEvenN1Idx_three (r : ℕ) : cycleEvenN1Idx r 3 = 0 := by
  dsimp [cycleEvenN1Idx]

lemma cycleEvenN1Idx_four (r : ℕ) : cycleEvenN1Idx r 4 = 1 := by
  dsimp [cycleEvenN1Idx]

lemma cycleEvenN1Idx_ge_five {r idx : ℕ} (h : 5 ≤ idx) : cycleEvenN1Idx r idx = idx - 3 := by
  dsimp [cycleEvenN1Idx]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega)]

private lemma cycleEvenN1Idx_lt {r idx : ℕ} (hr : 4 ≤ r)
    (hlt : idx < 2 * r + 2) : cycleEvenN1Idx r idx < 2 * r := by
  dsimp [cycleEvenN1Idx]
  split_ifs <;> omega

private lemma cycleEvenN1Idx_inj {r i j : ℕ} (hr : 4 ≤ r)
    (hi : i < 2 * r + 2) (hj : j < 2 * r + 2)
    (hi0 : i ≠ 0) (hi2 : i ≠ 2) (hj0 : j ≠ 0) (hj2 : j ≠ 2)
    (h : cycleEvenN1Idx r i = cycleEvenN1Idx r j) : i = j := by
  dsimp [cycleEvenN1Idx] at h
  split_ifs at h <;> omega

/-- Patched cycle `k = 2r - 1` for even `r ≥ 4`. -/
def cycleEvenN1Raw (r idx : ℕ) : ℕ :=
  if idx = 0 then 2 * r
  else if idx = 2 then 2 * r + 1
  else (zigzagRaw r (cycleEvenN1Idx r idx) + (2 * r - 1)) % (2 * r)

lemma cycleEvenN1Raw_zero (r : ℕ) : cycleEvenN1Raw r 0 = 2 * r := by
  dsimp [cycleEvenN1Raw]

lemma cycleEvenN1Raw_two (r : ℕ) : cycleEvenN1Raw r 2 = 2 * r + 1 := by
  dsimp [cycleEvenN1Raw]

lemma cycleEvenN1Raw_other {r idx : ℕ} (h0 : idx ≠ 0) (h2 : idx ≠ 2) :
    cycleEvenN1Raw r idx = (zigzagRaw r (cycleEvenN1Idx r idx) + (2 * r - 1)) % (2 * r) := by
  dsimp [cycleEvenN1Raw]; rw [ite_eq_else h0, ite_eq_else h2]

private lemma cycleEvenN1Raw_lt {r idx : ℕ} (hr : 4 ≤ r) :
    cycleEvenN1Raw r idx < 2 * r + 2 := by
  dsimp [cycleEvenN1Raw]
  split_ifs
  · omega
  · omega
  · have := Nat.mod_lt (zigzagRaw r (cycleEvenN1Idx r idx) + (2 * r - 1)) (by omega : 0 < 2 * r)
    omega

private lemma cycleEvenN1Raw_inj {r i j : ℕ} (hr : 4 ≤ r) (hi : i < 2 * r + 2) (hj : j < 2 * r + 2)
    (h : cycleEvenN1Raw r i = cycleEvenN1Raw r j) : i = j := by
  dsimp [cycleEvenN1Raw] at h
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte] at h
    by_cases hj0 : j = 0; · omega
    simp only [hj0, ↓reduceIte] at h
    by_cases hj2 : j = 2
    · simp only [hj2, ↓reduceIte] at h; omega
    · simp only [hj2, ↓reduceIte] at h
      have := Nat.mod_lt (zigzagRaw r (cycleEvenN1Idx r j) + (2 * r - 1)) (by omega : 0 < 2 * r)
      omega
  · simp only [hi0, ↓reduceIte] at h
    by_cases hi2 : i = 2
    · simp only [hi2, ↓reduceIte] at h
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at h; omega
      · simp only [hj0, ↓reduceIte] at h
        by_cases hj2 : j = 2; · omega
        · simp only [hj2, ↓reduceIte] at h
          have := Nat.mod_lt (zigzagRaw r (cycleEvenN1Idx r j) + (2 * r - 1)) (by omega : 0 < 2 * r)
          omega
    · simp only [hi2, ↓reduceIte] at h
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at h
        have := Nat.mod_lt (zigzagRaw r (cycleEvenN1Idx r i) + (2 * r - 1)) (by omega : 0 < 2 * r)
        omega
      · simp only [hj0, ↓reduceIte] at h
        by_cases hj2 : j = 2
        · simp only [hj2, ↓reduceIte] at h
          have := Nat.mod_lt (zigzagRaw r (cycleEvenN1Idx r i) + (2 * r - 1)) (by omega : 0 < 2 * r)
          omega
        · simp only [hj2, ↓reduceIte] at h
          have hψi := cycleEvenN1Idx_lt hr hi
          have hψj := cycleEvenN1Idx_lt hr hj
          have heq := zigzagRaw_inj hψi hψj
            (mod_eq_imp_eq_of_lt (zigzagRaw_lt hψi) (zigzagRaw_lt hψj) h)
          exact cycleEvenN1Idx_inj hr hi hj hi0 hi2 hj0 hj2 heq

/-- Patched cycle `k = r - 1` for even `r ≥ 4`. -/
def cycleEvenR1Raw (r idx : ℕ) : ℕ :=
  if idx = 0 then 2 * r
  else if idx = 1 then 2 * r + 1
  else if idx = 2 then r - 2
  else if idx = 3 then r - 1
  else if idx ≤ 2 * r - 1 then
    let u := idx - 4
    let s := u / 4
    if u % 4 = 0 then r - 4 - 2 * s
    else if u % 4 = 1 then r + 2 * s
    else if u % 4 = 2 then r - 3 - 2 * s
    else r + 1 + 2 * s
  else if idx = 2 * r then 2 * r - 2
  else 2 * r - 1

lemma cycleEvenR1Raw_zero (r : ℕ) : cycleEvenR1Raw r 0 = 2 * r := by
  dsimp [cycleEvenR1Raw]

lemma cycleEvenR1Raw_one (r : ℕ) : cycleEvenR1Raw r 1 = 2 * r + 1 := by
  dsimp [cycleEvenR1Raw]

lemma cycleEvenR1Raw_two (r : ℕ) : cycleEvenR1Raw r 2 = r - 2 := by
  dsimp [cycleEvenR1Raw]

lemma cycleEvenR1Raw_three (r : ℕ) : cycleEvenR1Raw r 3 = r - 1 := by
  dsimp [cycleEvenR1Raw]

lemma cycleEvenR1Raw_two_r {r : ℕ} (hr : 4 ≤ r) : cycleEvenR1Raw r (2 * r) = 2 * r - 2 := by
  dsimp [cycleEvenR1Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleEvenR1Raw_two_r_add_one {r : ℕ} (hr : 4 ≤ r) :
    cycleEvenR1Raw r (2 * r + 1) = 2 * r - 1 := by
  dsimp [cycleEvenR1Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega)]

lemma cycleEvenR1Raw_mid {r idx : ℕ} (h1 : 4 ≤ idx) (h2 : idx ≤ 2 * r - 1) :
    cycleEvenR1Raw r idx =
      if (idx - 4) % 4 = 0 then r - 4 - 2 * ((idx - 4) / 4)
      else if (idx - 4) % 4 = 1 then r + 2 * ((idx - 4) / 4)
      else if (idx - 4) % 4 = 2 then r - 3 - 2 * ((idx - 4) / 4)
      else r + 1 + 2 * ((idx - 4) / 4) := by
  dsimp [cycleEvenR1Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_then h2]

private def cycleEvenR1Inv (r v : ℕ) : ℕ :=
  if v = 2 * r then 0
  else if v = 2 * r + 1 then 1
  else if v = r - 2 then 2
  else if v = r - 1 then 3
  else if v = 2 * r - 2 then 2 * r
  else if v = 2 * r - 1 then 2 * r + 1
  else if v < r ∧ v % 2 = 0 then 4 + 4 * ((r - 4 - v) / 2)
  else if r ≤ v ∧ v % 2 = 0 then 5 + 4 * ((v - r) / 2)
  else if v < r ∧ v % 2 = 1 then 6 + 4 * ((r - 3 - v) / 2)
  else 7 + 4 * ((v - r - 1) / 2)

private lemma cycleEvenR1Raw_lt {r idx : ℕ} (hr : 4 ≤ r) (hidx : idx < 2 * r + 2) :
    cycleEvenR1Raw r idx < 2 * r + 2 := by
  dsimp [cycleEvenR1Raw]
  split_ifs <;> omega

private lemma cycleEvenR1_leftInv {r idx : ℕ} (hr : 4 ≤ r) (heven : r % 2 = 0)
    (hidx : idx < 2 * r + 2) : cycleEvenR1Inv r (cycleEvenR1Raw r idx) = idx := by
  by_cases h0 : idx = 0
  · subst h0; rw [cycleEvenR1Raw_zero]; dsimp [cycleEvenR1Inv]; rw [ite_eq_then rfl]
  by_cases h1 : idx = 1
  · subst h1; rw [cycleEvenR1Raw_one]; dsimp [cycleEvenR1Inv]
    rw [ite_eq_else (by omega), ite_eq_then rfl]
  by_cases h2 : idx = 2
  · subst h2; rw [cycleEvenR1Raw_two]; dsimp [cycleEvenR1Inv]
    rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]
  by_cases h3 : idx = 3
  · subst h3; rw [cycleEvenR1Raw_three]; dsimp [cycleEvenR1Inv]
    rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]
  by_cases h2r : idx = 2 * r
  · subst h2r; rw [cycleEvenR1Raw_two_r hr]
    simp only [cycleEvenR1Inv, show ¬(2 * r - 2 = 2 * r) by omega,
      show ¬(2 * r - 2 = 2 * r + 1) by omega, show ¬(2 * r - 2 = r - 2) by omega,
      show ¬(2 * r - 2 = r - 1) by omega, ↓reduceIte]
  by_cases h2r1 : idx = 2 * r + 1
  · subst h2r1; rw [cycleEvenR1Raw_two_r_add_one hr]
    simp only [cycleEvenR1Inv, show ¬(2 * r - 1 = 2 * r) by omega,
      show ¬(2 * r - 1 = 2 * r + 1) by omega, show ¬(2 * r - 1 = r - 2) by omega,
      show ¬(2 * r - 1 = r - 1) by omega, show ¬(2 * r - 1 = 2 * r - 2) by omega, ↓reduceIte]
  have hmid : 4 ≤ idx ∧ idx ≤ 2 * r - 1 := by omega
  have hm0 : (idx - 4) % 4 = 0 ∨ (idx - 4) % 4 = 1 ∨
      (idx - 4) % 4 = 2 ∨ (idx - 4) % 4 = 3 := by omega
  rcases hm0 with hm | hm | hm | hm
  · have hv : cycleEvenR1Raw r idx = r - 4 - 2 * ((idx - 4) / 4) := by
      rw [cycleEvenR1Raw_mid hmid.1 hmid.2, ite_eq_then hm]
    rw [hv]; dsimp [cycleEvenR1Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then (by omega)]
    omega
  · have hv : cycleEvenR1Raw r idx = r + 2 * ((idx - 4) / 4) := by
      rw [cycleEvenR1Raw_mid hmid.1 hmid.2, ite_eq_else (by omega), ite_eq_then hm]
    rw [hv]; dsimp [cycleEvenR1Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then (by omega)]
    omega
  · have hv : cycleEvenR1Raw r idx = r - 3 - 2 * ((idx - 4) / 4) := by
      rw [cycleEvenR1Raw_mid hmid.1 hmid.2, ite_eq_else (by omega), ite_eq_else (by omega),
        ite_eq_then hm]
    rw [hv]; dsimp [cycleEvenR1Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then (by omega)]
    omega
  · have hv : cycleEvenR1Raw r idx = r + 1 + 2 * ((idx - 4) / 4) := by
      rw [cycleEvenR1Raw_mid hmid.1 hmid.2, ite_eq_else (by omega), ite_eq_else (by omega),
        ite_eq_else (by omega)]
    rw [hv]; dsimp [cycleEvenR1Inv]
    repeat rw [ite_eq_else (by omega)]
    omega

private lemma cycleEvenR1Raw_inj {r i j : ℕ} (hr : 4 ≤ r) (heven : r % 2 = 0)
    (hi : i < 2 * r + 2) (hj : j < 2 * r + 2)
    (h : cycleEvenR1Raw r i = cycleEvenR1Raw r j) : i = j := by
  rw [← cycleEvenR1_leftInv hr heven hi, ← cycleEvenR1_leftInv hr heven hj, h]

/-- Patched cycle `k = r - 2` for even `r ≥ 4`. -/
def cycleEvenR2Raw (r idx : ℕ) : ℕ :=
  if idx = 0 then 2 * r
  else if idx ≤ 2 * r - 8 then
    let u := idx - 1
    let s := u / 4
    if u % 4 = 0 then r + 2 * s
    else if u % 4 = 1 then r - 5 - 2 * s
    else if u % 4 = 2 then r + 1 + 2 * s
    else r - 4 - 2 * s
  else if idx = 2 * r - 7 then 2 * r - 4
  else if idx = 2 * r - 6 then 2 * r - 1
  else if idx = 2 * r - 5 then 2 * r - 3
  else if idx = 2 * r - 4 then 0
  else if idx = 2 * r - 3 then 2 * r - 2
  else if idx = 2 * r - 2 then 2 * r + 1
  else if idx = 2 * r - 1 then r - 1
  else if idx = 2 * r then r - 2
  else r - 3

lemma cycleEvenR2Raw_zero (r : ℕ) : cycleEvenR2Raw r 0 = 2 * r := by
  simp only [cycleEvenR2Raw, ↓reduceIte]

lemma cycleEvenR2Raw_sub_seven {r : ℕ} (hr : 4 ≤ r) :
    cycleEvenR2Raw r (2 * r - 7) = 2 * r - 4 := by
  dsimp [cycleEvenR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleEvenR2Raw_sub_six {r : ℕ} (hr : 4 ≤ r) :
    cycleEvenR2Raw r (2 * r - 6) = 2 * r - 1 := by
  dsimp [cycleEvenR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleEvenR2Raw_sub_five {r : ℕ} (hr : 4 ≤ r) :
    cycleEvenR2Raw r (2 * r - 5) = 2 * r - 3 := by
  dsimp [cycleEvenR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleEvenR2Raw_sub_four {r : ℕ} (hr : 4 ≤ r) : cycleEvenR2Raw r (2 * r - 4) = 0 := by
  dsimp [cycleEvenR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleEvenR2Raw_sub_three {r : ℕ} (hr : 4 ≤ r) :
    cycleEvenR2Raw r (2 * r - 3) = 2 * r - 2 := by
  dsimp [cycleEvenR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleEvenR2Raw_sub_two {r : ℕ} (hr : 4 ≤ r) :
    cycleEvenR2Raw r (2 * r - 2) = 2 * r + 1 := by
  dsimp [cycleEvenR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleEvenR2Raw_sub_one {r : ℕ} (hr : 4 ≤ r) : cycleEvenR2Raw r (2 * r - 1) = r - 1 := by
  dsimp [cycleEvenR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleEvenR2Raw_two_r {r : ℕ} (hr : 4 ≤ r) : cycleEvenR2Raw r (2 * r) = r - 2 := by
  dsimp [cycleEvenR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleEvenR2Raw_two_r_add_one {r : ℕ} (hr : 4 ≤ r) :
    cycleEvenR2Raw r (2 * r + 1) = r - 3 := by
  dsimp [cycleEvenR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega)]

lemma cycleEvenR2Raw_mid {r idx : ℕ} (h1 : 1 ≤ idx) (h2 : idx ≤ 2 * r - 8) :
    cycleEvenR2Raw r idx =
      if (idx - 1) % 4 = 0 then r + 2 * ((idx - 1) / 4)
      else if (idx - 1) % 4 = 1 then r - 5 - 2 * ((idx - 1) / 4)
      else if (idx - 1) % 4 = 2 then r + 1 + 2 * ((idx - 1) / 4)
      else r - 4 - 2 * ((idx - 1) / 4) := by
  dsimp [cycleEvenR2Raw]
  rw [ite_eq_else (by omega), ite_eq_then h2]

private def cycleEvenR2Inv (r v : ℕ) : ℕ :=
  if v = 2 * r then 0
  else if v = 2 * r - 4 then 2 * r - 7
  else if v = 2 * r - 1 then 2 * r - 6
  else if v = 2 * r - 3 then 2 * r - 5
  else if v = 0 then 2 * r - 4
  else if v = 2 * r - 2 then 2 * r - 3
  else if v = 2 * r + 1 then 2 * r - 2
  else if v = r - 1 then 2 * r - 1
  else if v = r - 2 then 2 * r
  else if v = r - 3 then 2 * r + 1
  else if r ≤ v ∧ v % 2 = 0 then 1 + 4 * ((v - r) / 2)
  else if v < r ∧ v % 2 = 1 then 2 + 4 * ((r - 5 - v) / 2)
  else if r ≤ v ∧ v % 2 = 1 then 3 + 4 * ((v - r - 1) / 2)
  else 4 + 4 * ((r - 4 - v) / 2)

private lemma cycleEvenR2Raw_lt {r idx : ℕ} (hr : 4 ≤ r) (hidx : idx < 2 * r + 2) :
    cycleEvenR2Raw r idx < 2 * r + 2 := by
  dsimp [cycleEvenR2Raw]
  split_ifs <;> omega

private lemma cycleEvenR2_leftInv {r idx : ℕ} (hr : 4 ≤ r) (heven : r % 2 = 0)
    (hidx : idx < 2 * r + 2) : cycleEvenR2Inv r (cycleEvenR2Raw r idx) = idx := by
  by_cases h0 : idx = 0
  · subst h0; simp only [cycleEvenR2Raw, cycleEvenR2Inv, ↓reduceIte]
  by_cases h7 : idx = 2 * r - 7
  · subst h7; rw [cycleEvenR2Raw_sub_seven hr]; dsimp [cycleEvenR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h6 : idx = 2 * r - 6
  · subst h6; rw [cycleEvenR2Raw_sub_six hr]; dsimp [cycleEvenR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h5 : idx = 2 * r - 5
  · subst h5; rw [cycleEvenR2Raw_sub_five hr]; dsimp [cycleEvenR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h4 : idx = 2 * r - 4
  · subst h4; rw [cycleEvenR2Raw_sub_four hr]; dsimp [cycleEvenR2Inv]
    repeat rw [ite_eq_else (by omega)]
  by_cases h3 : idx = 2 * r - 3
  · subst h3; rw [cycleEvenR2Raw_sub_three hr]; dsimp [cycleEvenR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h2 : idx = 2 * r - 2
  · subst h2; rw [cycleEvenR2Raw_sub_two hr]; dsimp [cycleEvenR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h1 : idx = 2 * r - 1
  · subst h1; rw [cycleEvenR2Raw_sub_one hr]; dsimp [cycleEvenR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h2r : idx = 2 * r
  · subst h2r; rw [cycleEvenR2Raw_two_r hr]; dsimp [cycleEvenR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h2r1 : idx = 2 * r + 1
  · subst h2r1; rw [cycleEvenR2Raw_two_r_add_one hr]; dsimp [cycleEvenR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  have hmid : 1 ≤ idx ∧ idx ≤ 2 * r - 8 := by omega
  have hm0 : (idx - 1) % 4 = 0 ∨ (idx - 1) % 4 = 1 ∨
      (idx - 1) % 4 = 2 ∨ (idx - 1) % 4 = 3 := by omega
  rcases hm0 with hm | hm | hm | hm
  · have hv : cycleEvenR2Raw r idx = r + 2 * ((idx - 1) / 4) := by
      rw [cycleEvenR2Raw_mid hmid.1 hmid.2, ite_eq_then hm]
    rw [hv]; dsimp [cycleEvenR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then (by omega)]
    omega
  · have hv : cycleEvenR2Raw r idx = r - 5 - 2 * ((idx - 1) / 4) := by
      rw [cycleEvenR2Raw_mid hmid.1 hmid.2, ite_eq_else (by omega), ite_eq_then hm]
    rw [hv]; dsimp [cycleEvenR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then (by omega)]
    omega
  · have hv : cycleEvenR2Raw r idx = r + 1 + 2 * ((idx - 1) / 4) := by
      rw [cycleEvenR2Raw_mid hmid.1 hmid.2, ite_eq_else (by omega), ite_eq_else (by omega),
        ite_eq_then hm]
    rw [hv]; dsimp [cycleEvenR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then (by omega)]
    omega
  · have hv : cycleEvenR2Raw r idx = r - 4 - 2 * ((idx - 1) / 4) := by
      rw [cycleEvenR2Raw_mid hmid.1 hmid.2, ite_eq_else (by omega), ite_eq_else (by omega),
        ite_eq_else (by omega)]
    rw [hv]; dsimp [cycleEvenR2Inv]
    repeat rw [ite_eq_else (by omega)]
    omega

private lemma cycleEvenR2Raw_inj {r i j : ℕ} (hr : 4 ≤ r) (heven : r % 2 = 0)
    (hi : i < 2 * r + 2) (hj : j < 2 * r + 2)
    (h : cycleEvenR2Raw r i = cycleEvenR2Raw r j) : i = j := by
  rw [← cycleEvenR2_leftInv hr heven hi, ← cycleEvenR2_leftInv hr heven hj, h]

/-! ### Patched cycles for odd `r ≥ 5` -/

/-- Index permutation into `zigzagRaw` for `cycleOddR1Raw`. -/
def cycleOddR1Idx (r idx : ℕ) : ℕ :=
  if idx = 1 then 2 * r - 3
  else if idx = 2 then 2 * r - 2
  else if idx = 3 then 2 * r - 1
  else if idx = 5 then 0
  else if idx = 6 then 1
  else idx - 5

lemma cycleOddR1Idx_one (r : ℕ) : cycleOddR1Idx r 1 = 2 * r - 3 := by
  dsimp [cycleOddR1Idx]

lemma cycleOddR1Idx_two (r : ℕ) : cycleOddR1Idx r 2 = 2 * r - 2 := by
  dsimp [cycleOddR1Idx]

lemma cycleOddR1Idx_three (r : ℕ) : cycleOddR1Idx r 3 = 2 * r - 1 := by
  dsimp [cycleOddR1Idx]

lemma cycleOddR1Idx_five (r : ℕ) : cycleOddR1Idx r 5 = 0 := by
  dsimp [cycleOddR1Idx]

lemma cycleOddR1Idx_six (r : ℕ) : cycleOddR1Idx r 6 = 1 := by
  dsimp [cycleOddR1Idx]

lemma cycleOddR1Idx_ge_seven {r idx : ℕ} (h : 7 ≤ idx) : cycleOddR1Idx r idx = idx - 5 := by
  dsimp [cycleOddR1Idx]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega)]

private lemma cycleOddR1Idx_lt {r idx : ℕ} (hr : 5 ≤ r)
    (hlt : idx < 2 * r + 2) : cycleOddR1Idx r idx < 2 * r := by
  dsimp [cycleOddR1Idx]
  split_ifs <;> omega

private lemma cycleOddR1Idx_inj {r i j : ℕ} (hr : 5 ≤ r)
    (hi : i < 2 * r + 2) (hj : j < 2 * r + 2)
    (hi0 : i ≠ 0) (hi4 : i ≠ 4) (hj0 : j ≠ 0) (hj4 : j ≠ 4)
    (h : cycleOddR1Idx r i = cycleOddR1Idx r j) : i = j := by
  dsimp [cycleOddR1Idx] at h
  split_ifs at h <;> omega

/-- Patched cycle `k = r - 1` for odd `r ≥ 5`. -/
def cycleOddR1Raw (r idx : ℕ) : ℕ :=
  if idx = 0 then 2 * r
  else if idx = 4 then 2 * r + 1
  else (zigzagRaw r (cycleOddR1Idx r idx) + (2 * r - 1)) % (2 * r)

lemma cycleOddR1Raw_zero (r : ℕ) : cycleOddR1Raw r 0 = 2 * r := by
  dsimp [cycleOddR1Raw]

lemma cycleOddR1Raw_four (r : ℕ) : cycleOddR1Raw r 4 = 2 * r + 1 := by
  dsimp [cycleOddR1Raw]

lemma cycleOddR1Raw_other {r idx : ℕ} (h0 : idx ≠ 0) (h4 : idx ≠ 4) :
    cycleOddR1Raw r idx = (zigzagRaw r (cycleOddR1Idx r idx) + (2 * r - 1)) % (2 * r) := by
  dsimp [cycleOddR1Raw]; rw [ite_eq_else h0, ite_eq_else h4]

private lemma cycleOddR1Raw_lt {r idx : ℕ} (hr : 5 ≤ r) :
    cycleOddR1Raw r idx < 2 * r + 2 := by
  dsimp [cycleOddR1Raw]
  split_ifs
  · omega
  · omega
  · have := Nat.mod_lt (zigzagRaw r (cycleOddR1Idx r idx) + (2 * r - 1)) (by omega : 0 < 2 * r)
    omega

private lemma cycleOddR1Raw_inj {r i j : ℕ} (hr : 5 ≤ r) (hi : i < 2 * r + 2) (hj : j < 2 * r + 2)
    (h : cycleOddR1Raw r i = cycleOddR1Raw r j) : i = j := by
  dsimp [cycleOddR1Raw] at h
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte] at h
    by_cases hj0 : j = 0; · omega
    simp only [hj0, ↓reduceIte] at h
    by_cases hj4 : j = 4
    · simp only [hj4, ↓reduceIte] at h; omega
    · simp only [hj4, ↓reduceIte] at h
      have := Nat.mod_lt (zigzagRaw r (cycleOddR1Idx r j) + (2 * r - 1)) (by omega : 0 < 2 * r)
      omega
  · simp only [hi0, ↓reduceIte] at h
    by_cases hi4 : i = 4
    · simp only [hi4, ↓reduceIte] at h
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at h; omega
      · simp only [hj0, ↓reduceIte] at h
        by_cases hj4 : j = 4; · omega
        · simp only [hj4, ↓reduceIte] at h
          have := Nat.mod_lt (zigzagRaw r (cycleOddR1Idx r j) + (2 * r - 1)) (by omega : 0 < 2 * r)
          omega
    · simp only [hi4, ↓reduceIte] at h
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at h
        have := Nat.mod_lt (zigzagRaw r (cycleOddR1Idx r i) + (2 * r - 1)) (by omega : 0 < 2 * r)
        omega
      · simp only [hj0, ↓reduceIte] at h
        by_cases hj4 : j = 4
        · simp only [hj4, ↓reduceIte] at h
          have := Nat.mod_lt (zigzagRaw r (cycleOddR1Idx r i) + (2 * r - 1)) (by omega : 0 < 2 * r)
          omega
        · simp only [hj4, ↓reduceIte] at h
          have hψi := cycleOddR1Idx_lt hr hi
          have hψj := cycleOddR1Idx_lt hr hj
          have heq := zigzagRaw_inj hψi hψj
            (mod_eq_imp_eq_of_lt (zigzagRaw_lt hψi) (zigzagRaw_lt hψj) h)
          exact cycleOddR1Idx_inj hr hi hj hi0 hi4 hj0 hj4 heq

/-- Patched cycle `k = 2r - 1` for odd `r ≥ 5`. -/
def cycleOddN1Raw (r idx : ℕ) : ℕ :=
  if idx = 0 then 2 * r
  else if idx = 1 then 2 * r + 1
  else if idx = 2 then r - 1
  else if idx = 3 then r - 2
  else if idx = 4 then r - 3
  else if idx = 5 then r
  else if idx ≤ 2 * r - 1 then
    let u := idx - 6
    let s := u / 4
    if u % 4 = 0 then r - 5 - 2 * s
    else if u % 4 = 1 then r + 1 + 2 * s
    else if u % 4 = 2 then r - 4 - 2 * s
    else r + 2 + 2 * s
  else if idx = 2 * r then 2 * r - 2
  else 2 * r - 1

lemma cycleOddN1Raw_zero (r : ℕ) : cycleOddN1Raw r 0 = 2 * r := by
  dsimp [cycleOddN1Raw]

lemma cycleOddN1Raw_one (r : ℕ) : cycleOddN1Raw r 1 = 2 * r + 1 := by
  dsimp [cycleOddN1Raw]

lemma cycleOddN1Raw_two (r : ℕ) : cycleOddN1Raw r 2 = r - 1 := by
  dsimp [cycleOddN1Raw]

lemma cycleOddN1Raw_three (r : ℕ) : cycleOddN1Raw r 3 = r - 2 := by
  dsimp [cycleOddN1Raw]

lemma cycleOddN1Raw_four (r : ℕ) : cycleOddN1Raw r 4 = r - 3 := by
  dsimp [cycleOddN1Raw]

lemma cycleOddN1Raw_five (r : ℕ) : cycleOddN1Raw r 5 = r := by
  dsimp [cycleOddN1Raw]

lemma cycleOddN1Raw_two_r {r : ℕ} (hr : 5 ≤ r) : cycleOddN1Raw r (2 * r) = 2 * r - 2 := by
  dsimp [cycleOddN1Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleOddN1Raw_two_r_add_one {r : ℕ} (hr : 5 ≤ r) :
    cycleOddN1Raw r (2 * r + 1) = 2 * r - 1 := by
  dsimp [cycleOddN1Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega)]

lemma cycleOddN1Raw_mid {r idx : ℕ} (h1 : 6 ≤ idx) (h2 : idx ≤ 2 * r - 1) :
    cycleOddN1Raw r idx =
      if (idx - 6) % 4 = 0 then r - 5 - 2 * ((idx - 6) / 4)
      else if (idx - 6) % 4 = 1 then r + 1 + 2 * ((idx - 6) / 4)
      else if (idx - 6) % 4 = 2 then r - 4 - 2 * ((idx - 6) / 4)
      else r + 2 + 2 * ((idx - 6) / 4) := by
  dsimp [cycleOddN1Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then h2]

private def cycleOddN1Inv (r v : ℕ) : ℕ :=
  if v = 2 * r then 0
  else if v = 2 * r + 1 then 1
  else if v = r - 1 then 2
  else if v = r - 2 then 3
  else if v = r - 3 then 4
  else if v = r then 5
  else if v = 2 * r - 2 then 2 * r
  else if v = 2 * r - 1 then 2 * r + 1
  else if v < r ∧ v % 2 = 0 then 6 + 4 * ((r - 5 - v) / 2)
  else if r ≤ v ∧ v % 2 = 0 then 7 + 4 * ((v - r - 1) / 2)
  else if v < r ∧ v % 2 = 1 then 8 + 4 * ((r - 4 - v) / 2)
  else 9 + 4 * ((v - r - 2) / 2)

private lemma cycleOddN1Raw_lt {r idx : ℕ} (hr : 5 ≤ r) (hidx : idx < 2 * r + 2) :
    cycleOddN1Raw r idx < 2 * r + 2 := by
  dsimp [cycleOddN1Raw]
  split_ifs <;> omega

private lemma cycleOddN1_leftInv {r idx : ℕ} (hr : 5 ≤ r) (hodd : r % 2 = 1)
    (hidx : idx < 2 * r + 2) : cycleOddN1Inv r (cycleOddN1Raw r idx) = idx := by
  by_cases h0 : idx = 0
  · subst h0; simp only [cycleOddN1Raw, cycleOddN1Inv, ↓reduceIte]
  by_cases h1 : idx = 1
  · subst h1; rw [cycleOddN1Raw_one]; dsimp [cycleOddN1Inv]
    rw [ite_eq_else (by omega), ite_eq_then rfl]
  by_cases h2 : idx = 2
  · subst h2; rw [cycleOddN1Raw_two]; dsimp [cycleOddN1Inv]
    rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]
  by_cases h3 : idx = 3
  · subst h3; rw [cycleOddN1Raw_three]; dsimp [cycleOddN1Inv]
    rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]
  by_cases h4 : idx = 4
  · subst h4; rw [cycleOddN1Raw_four]; dsimp [cycleOddN1Inv]
    rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_then rfl]
  by_cases h5 : idx = 5
  · subst h5; rw [cycleOddN1Raw_five]; dsimp [cycleOddN1Inv]
    rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]
  by_cases h2r : idx = 2 * r
  · subst h2r; rw [cycleOddN1Raw_two_r hr]; dsimp [cycleOddN1Inv]
    rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]
  by_cases h2r1 : idx = 2 * r + 1
  · subst h2r1; rw [cycleOddN1Raw_two_r_add_one hr]; dsimp [cycleOddN1Inv]
    rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_then rfl]
  have hmid : 6 ≤ idx ∧ idx ≤ 2 * r - 1 := by omega
  have hm0 : (idx - 6) % 4 = 0 ∨ (idx - 6) % 4 = 1 ∨
      (idx - 6) % 4 = 2 ∨ (idx - 6) % 4 = 3 := by omega
  rcases hm0 with hm | hm | hm | hm
  · have hv : cycleOddN1Raw r idx = r - 5 - 2 * ((idx - 6) / 4) := by
      rw [cycleOddN1Raw_mid hmid.1 hmid.2, ite_eq_then hm]
    rw [hv]; dsimp [cycleOddN1Inv]
    rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then (by omega)]
    omega
  · have hv : cycleOddN1Raw r idx = r + 1 + 2 * ((idx - 6) / 4) := by
      rw [cycleOddN1Raw_mid hmid.1 hmid.2, ite_eq_else (by omega), ite_eq_then hm]
    rw [hv]; dsimp [cycleOddN1Inv]
    rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_then (by omega)]
    omega
  · have hv : cycleOddN1Raw r idx = r - 4 - 2 * ((idx - 6) / 4) := by
      rw [cycleOddN1Raw_mid hmid.1 hmid.2, ite_eq_else (by omega), ite_eq_else (by omega),
        ite_eq_then hm]
    rw [hv]; dsimp [cycleOddN1Inv]
    rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_then (by omega)]
    omega
  · have hv : cycleOddN1Raw r idx = r + 2 + 2 * ((idx - 6) / 4) := by
      rw [cycleOddN1Raw_mid hmid.1 hmid.2, ite_eq_else (by omega), ite_eq_else (by omega),
        ite_eq_else (by omega)]
    rw [hv]; dsimp [cycleOddN1Inv]
    rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega), ite_eq_else (by omega)]
    omega

private lemma cycleOddN1Raw_inj {r i j : ℕ} (hr : 5 ≤ r) (hodd : r % 2 = 1)
    (hi : i < 2 * r + 2) (hj : j < 2 * r + 2)
    (h : cycleOddN1Raw r i = cycleOddN1Raw r j) : i = j := by
  rw [← cycleOddN1_leftInv hr hodd hi, ← cycleOddN1_leftInv hr hodd hj, h]

/-- Patched cycle `k = r - 2` for odd `r ≥ 5`. -/
def cycleOddR2Raw (r idx : ℕ) : ℕ :=
  if idx = 0 then 2 * r
  else if idx = 1 then r - 1
  else if idx = 2 then r - 4
  else if idx = 3 then r
  else if idx ≤ 2 * r - 5 then
    let u := idx - 4
    let s := u / 4
    if u % 4 = 0 then r - 3 - 2 * s
    else if u % 4 = 1 then r + 1 + 2 * s
    else if u % 4 = 2 then r - 6 - 2 * s
    else r + 2 + 2 * s
  else if idx = 2 * r - 4 then 2 * r - 1
  else if idx = 2 * r - 3 then 2 * r - 3
  else if idx = 2 * r - 2 then 0
  else if idx = 2 * r - 1 then 2 * r - 2
  else if idx = 2 * r then 2 * r + 1
  else r - 2

lemma cycleOddR2Raw_zero (r : ℕ) : cycleOddR2Raw r 0 = 2 * r := by
  simp [cycleOddR2Raw]

lemma cycleOddR2Raw_one (r : ℕ) : cycleOddR2Raw r 1 = r - 1 := by
  simp [cycleOddR2Raw]

lemma cycleOddR2Raw_two (r : ℕ) : cycleOddR2Raw r 2 = r - 4 := by
  simp [cycleOddR2Raw]

lemma cycleOddR2Raw_three (r : ℕ) : cycleOddR2Raw r 3 = r := by
  simp [cycleOddR2Raw]

lemma cycleOddR2Raw_sub_four {r : ℕ} (hr : 5 ≤ r) :
    cycleOddR2Raw r (2 * r - 4) = 2 * r - 1 := by
  dsimp [cycleOddR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleOddR2Raw_sub_three {r : ℕ} (hr : 5 ≤ r) :
    cycleOddR2Raw r (2 * r - 3) = 2 * r - 3 := by
  dsimp [cycleOddR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleOddR2Raw_sub_two {r : ℕ} (hr : 5 ≤ r) : cycleOddR2Raw r (2 * r - 2) = 0 := by
  dsimp [cycleOddR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleOddR2Raw_sub_one {r : ℕ} (hr : 5 ≤ r) :
    cycleOddR2Raw r (2 * r - 1) = 2 * r - 2 := by
  dsimp [cycleOddR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleOddR2Raw_two_r {r : ℕ} (hr : 5 ≤ r) : cycleOddR2Raw r (2 * r) = 2 * r + 1 := by
  dsimp [cycleOddR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma cycleOddR2Raw_two_r_add_one {r : ℕ} (hr : 5 ≤ r) :
    cycleOddR2Raw r (2 * r + 1) = r - 2 := by
  dsimp [cycleOddR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega)]

lemma cycleOddR2Raw_mid {r idx : ℕ} (h1 : 4 ≤ idx) (h2 : idx ≤ 2 * r - 5) :
    cycleOddR2Raw r idx =
      if (idx - 4) % 4 = 0 then r - 3 - 2 * ((idx - 4) / 4)
      else if (idx - 4) % 4 = 1 then r + 1 + 2 * ((idx - 4) / 4)
      else if (idx - 4) % 4 = 2 then r - 6 - 2 * ((idx - 4) / 4)
      else r + 2 + 2 * ((idx - 4) / 4) := by
  dsimp [cycleOddR2Raw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_then h2]

private def cycleOddR2Inv (r v : ℕ) : ℕ :=
  if v = 2 * r then 0
  else if v = r - 1 then 1
  else if v = r - 4 then 2
  else if v = r then 3
  else if v = 2 * r - 1 then 2 * r - 4
  else if v = 2 * r - 3 then 2 * r - 3
  else if v = 0 then 2 * r - 2
  else if v = 2 * r - 2 then 2 * r - 1
  else if v = 2 * r + 1 then 2 * r
  else if v = r - 2 then 2 * r + 1
  else if v < r ∧ v % 2 = 0 then 4 + 4 * ((r - 3 - v) / 2)
  else if r ≤ v ∧ v % 2 = 0 then 5 + 4 * ((v - r - 1) / 2)
  else if v < r ∧ v % 2 = 1 then 6 + 4 * ((r - 6 - v) / 2)
  else 7 + 4 * ((v - r - 2) / 2)

private lemma cycleOddR2Raw_lt {r idx : ℕ} (hr : 5 ≤ r) (hidx : idx < 2 * r + 2) :
    cycleOddR2Raw r idx < 2 * r + 2 := by
  dsimp [cycleOddR2Raw]
  split_ifs <;> omega

private lemma cycleOddR2_leftInv {r idx : ℕ} (hr : 5 ≤ r) (hodd : r % 2 = 1)
    (hidx : idx < 2 * r + 2) : cycleOddR2Inv r (cycleOddR2Raw r idx) = idx := by
  by_cases h0 : idx = 0
  · subst h0; simp only [cycleOddR2Raw, cycleOddR2Inv, ↓reduceIte]
  by_cases h1 : idx = 1
  · subst h1; rw [cycleOddR2Raw_one]; dsimp [cycleOddR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h2 : idx = 2
  · subst h2; rw [cycleOddR2Raw_two]; dsimp [cycleOddR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h3 : idx = 3
  · subst h3; rw [cycleOddR2Raw_three]; dsimp [cycleOddR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h4 : idx = 2 * r - 4
  · subst h4; rw [cycleOddR2Raw_sub_four hr]; dsimp [cycleOddR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h3b : idx = 2 * r - 3
  · subst h3b; rw [cycleOddR2Raw_sub_three hr]; dsimp [cycleOddR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h2b : idx = 2 * r - 2
  · subst h2b; rw [cycleOddR2Raw_sub_two hr]; dsimp [cycleOddR2Inv]
    repeat rw [ite_eq_else (by omega)]
  by_cases h1b : idx = 2 * r - 1
  · subst h1b; rw [cycleOddR2Raw_sub_one hr]; dsimp [cycleOddR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h2r : idx = 2 * r
  · subst h2r; rw [cycleOddR2Raw_two_r hr]; dsimp [cycleOddR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  by_cases h2r1 : idx = 2 * r + 1
  · subst h2r1; rw [cycleOddR2Raw_two_r_add_one hr]; dsimp [cycleOddR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then rfl]
  have hmid : 4 ≤ idx ∧ idx ≤ 2 * r - 5 := by omega
  have hm0 : (idx - 4) % 4 = 0 ∨ (idx - 4) % 4 = 1 ∨
      (idx - 4) % 4 = 2 ∨ (idx - 4) % 4 = 3 := by omega
  rcases hm0 with hm | hm | hm | hm
  · have hv : cycleOddR2Raw r idx = r - 3 - 2 * ((idx - 4) / 4) := by
      rw [cycleOddR2Raw_mid hmid.1 hmid.2, ite_eq_then hm]
    rw [hv]; dsimp [cycleOddR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then (by omega)]
    omega
  · have hv : cycleOddR2Raw r idx = r + 1 + 2 * ((idx - 4) / 4) := by
      rw [cycleOddR2Raw_mid hmid.1 hmid.2, ite_eq_else (by omega), ite_eq_then hm]
    rw [hv]; dsimp [cycleOddR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then (by omega)]
    omega
  · have hv : cycleOddR2Raw r idx = r - 6 - 2 * ((idx - 4) / 4) := by
      rw [cycleOddR2Raw_mid hmid.1 hmid.2, ite_eq_else (by omega), ite_eq_else (by omega),
        ite_eq_then hm]
    rw [hv]; dsimp [cycleOddR2Inv]
    repeat rw [ite_eq_else (by omega)]
    rw [ite_eq_then (by omega)]
    omega
  · have hv : cycleOddR2Raw r idx = r + 2 + 2 * ((idx - 4) / 4) := by
      rw [cycleOddR2Raw_mid hmid.1 hmid.2, ite_eq_else (by omega), ite_eq_else (by omega),
        ite_eq_else (by omega)]
    rw [hv]; dsimp [cycleOddR2Inv]
    repeat rw [ite_eq_else (by omega)]
    omega

private lemma cycleOddR2Raw_inj {r i j : ℕ} (hr : 5 ≤ r) (hodd : r % 2 = 1)
    (hi : i < 2 * r + 2) (hj : j < 2 * r + 2)
    (h : cycleOddR2Raw r i = cycleOddR2Raw r j) : i = j := by
  rw [← cycleOddR2_leftInv hr hodd hi, ← cycleOddR2_leftInv hr hodd hj, h]

/-! ### Assembled Tillson cycle family and permutations -/

/-- Master table for Tillson's $2r + 1$ directed Hamiltonian cycles on $2r + 2$ vertices
($r \ge 4$). -/
def tillsonRaw (r k idx : ℕ) : ℕ :=
  if k = 2 * r then cycleCNRaw r idx
  else if k = 0 then cycleZeroRaw r idx
  else if r % 2 = 0 then
    if k = 2 * r - 1 then cycleEvenN1Raw r idx
    else if k = r - 1 then cycleEvenR1Raw r idx
    else if k = r - 2 then cycleEvenR2Raw r idx
    else genericCycleRaw r k idx
  else
    if k = r - 1 then cycleOddR1Raw r idx
    else if k = 2 * r - 1 then cycleOddN1Raw r idx
    else if k = r - 2 then cycleOddR2Raw r idx
    else genericCycleRaw r k idx

lemma tillsonRaw_two_r (r idx : ℕ) : tillsonRaw r (2 * r) idx = cycleCNRaw r idx := by
  dsimp [tillsonRaw]; rw [ite_eq_then rfl]

lemma tillsonRaw_zero {r : ℕ} (hr : 4 ≤ r) (idx : ℕ) :
    tillsonRaw r 0 idx = cycleZeroRaw r idx := by
  dsimp [tillsonRaw]; rw [ite_eq_else (by omega)]

lemma tillsonRaw_even_two_r_sub_one {r : ℕ} (hr : 4 ≤ r) (hev : r % 2 = 0) (idx : ℕ) :
    tillsonRaw r (2 * r - 1) idx = cycleEvenN1Raw r idx := by
  dsimp [tillsonRaw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then hev, ite_eq_then rfl]

lemma tillsonRaw_even_r_sub_one {r : ℕ} (hr : 4 ≤ r) (hev : r % 2 = 0) (idx : ℕ) :
    tillsonRaw r (r - 1) idx = cycleEvenR1Raw r idx := by
  dsimp [tillsonRaw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then hev,
    ite_eq_else (by omega), ite_eq_then rfl]

lemma tillsonRaw_even_r_sub_two {r : ℕ} (hr : 4 ≤ r) (hev : r % 2 = 0) (idx : ℕ) :
    tillsonRaw r (r - 2) idx = cycleEvenR2Raw r idx := by
  dsimp [tillsonRaw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then hev,
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma tillsonRaw_even_generic {r k : ℕ} (hev : r % 2 = 0) (hk1 : k ≠ 2 * r) (hk2 : k ≠ 0)
    (hk3 : k ≠ 2 * r - 1) (hk4 : k ≠ r - 1) (hk5 : k ≠ r - 2) (idx : ℕ) :
    tillsonRaw r k idx = genericCycleRaw r k idx := by
  dsimp [tillsonRaw]
  rw [ite_eq_else hk1, ite_eq_else hk2, ite_eq_then hev,
    ite_eq_else hk3, ite_eq_else hk4, ite_eq_else hk5]

lemma tillsonRaw_odd_r_sub_one {r : ℕ} (hr : 5 ≤ r) (hodd : r % 2 = 1) (idx : ℕ) :
    tillsonRaw r (r - 1) idx = cycleOddR1Raw r idx := by
  dsimp [tillsonRaw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma tillsonRaw_odd_two_r_sub_one {r : ℕ} (hr : 5 ≤ r) (hodd : r % 2 = 1) (idx : ℕ) :
    tillsonRaw r (2 * r - 1) idx = cycleOddN1Raw r idx := by
  dsimp [tillsonRaw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_then rfl]

lemma tillsonRaw_odd_r_sub_two {r : ℕ} (hr : 5 ≤ r) (hodd : r % 2 = 1) (idx : ℕ) :
    tillsonRaw r (r - 2) idx = cycleOddR2Raw r idx := by
  dsimp [tillsonRaw]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]

lemma tillsonRaw_odd_generic {r k : ℕ} (hodd : r % 2 = 1) (hk1 : k ≠ 2 * r) (hk2 : k ≠ 0)
    (hk3 : k ≠ r - 1) (hk4 : k ≠ 2 * r - 1) (hk5 : k ≠ r - 2) (idx : ℕ) :
    tillsonRaw r k idx = genericCycleRaw r k idx := by
  dsimp [tillsonRaw]
  rw [ite_eq_else hk1, ite_eq_else hk2, ite_eq_else (by omega),
    ite_eq_else hk3, ite_eq_else hk4, ite_eq_else hk5]

private lemma tillsonRaw_lt {r k idx : ℕ} (hr : 4 ≤ r) (hidx : idx < 2 * r + 2) :
    tillsonRaw r k idx < 2 * r + 2 := by
  dsimp [tillsonRaw]
  split_ifs with hkN hk0 hev hk1 hk2 hk3 hk4 hk5 hk6
  · exact cycleCNRaw_lt hr hidx
  · exact cycleZeroRaw_lt hr hidx
  · exact cycleEvenN1Raw_lt hr
  · exact cycleEvenR1Raw_lt hr hidx
  · exact cycleEvenR2Raw_lt hr hidx
  · exact genericCycleRaw_lt hr
  · have hr5 : 5 ≤ r := by omega
    exact cycleOddR1Raw_lt hr5
  · have hr5 : 5 ≤ r := by omega
    exact cycleOddN1Raw_lt hr5 hidx
  · have hr5 : 5 ≤ r := by omega
    exact cycleOddR2Raw_lt hr5 hidx
  · exact genericCycleRaw_lt hr

private lemma tillsonRaw_inj {r k i j : ℕ} (hr : 4 ≤ r)
    (hi : i < 2 * r + 2) (hj : j < 2 * r + 2)
    (h : tillsonRaw r k i = tillsonRaw r k j) : i = j := by
  dsimp [tillsonRaw] at h
  split_ifs at h with hkN hk0 hev hk1 hk2 hk3 hk4 hk5 hk6
  · exact cycleCNRaw_inj hr hi hj h
  · exact cycleZeroRaw_inj hr hi hj h
  · exact cycleEvenN1Raw_inj hr hi hj h
  · exact cycleEvenR1Raw_inj hr hev hi hj h
  · exact cycleEvenR2Raw_inj hr hev hi hj h
  · exact genericCycleRaw_inj hr hi hj h
  · have hr5 : 5 ≤ r := by omega
    exact cycleOddR1Raw_inj hr5 hi hj h
  · have hodd : r % 2 = 1 := by omega
    have hr5 : 5 ≤ r := by omega
    exact cycleOddN1Raw_inj hr5 hodd hi hj h
  · have hodd : r % 2 = 1 := by omega
    have hr5 : 5 ≤ r := by omega
    exact cycleOddR2Raw_inj hr5 hodd hi hj h
  · exact genericCycleRaw_inj hr hi hj h

private def tillsonVertex (r : ℕ) (hr : 4 ≤ r) (k : Fin (2 * r + 1))
    (idx : Fin (2 * r + 2)) : Fin (2 * r + 2) :=
  ⟨tillsonRaw r k.val idx.val, tillsonRaw_lt hr idx.isLt⟩

private lemma tillsonVertex_injective (r : ℕ) (hr : 4 ≤ r) (k : Fin (2 * r + 1)) :
    Function.Injective (tillsonVertex r hr k) := by
  intro i j hij
  exact Fin.ext (tillsonRaw_inj hr i.isLt j.isLt (congrArg Fin.val hij))

/-- The $k$-th directed Hamiltonian cycle in Tillson's decomposition of $K^*_{2r+2}$ ($r \ge 4$). -/
noncomputable def tillsonDirPerm (r : ℕ) (hr : 4 ≤ r) (k : Fin (2 * r + 1)) :
    Equiv.Perm (Fin (2 * r + 2)) :=
  Equiv.ofBijective (tillsonVertex r hr k)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨tillsonVertex_injective r hr k, rfl⟩)

lemma tillsonDirPerm_apply_val (r : ℕ) (hr : 4 ≤ r) (k : Fin (2 * r + 1))
    (idx : Fin (2 * r + 2)) :
    (tillsonDirPerm r hr k idx).val = tillsonRaw r k.val idx.val := by
  simp [tillsonDirPerm, tillsonVertex]

end Papers.arxiv_2610_33653
