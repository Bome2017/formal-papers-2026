module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shisheng Li, "Asymptotics of the Tchoukaillon array and a conjecture of Beluhov",
arXiv:2608.17517v1, https://arxiv.org/abs/2608.17517. Original paper copyright (c) 2026
Shisheng Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.UpperLower.Basic

/-!
# The Tchoukaillon Array and Monotonicity

Formalization of §1.2–§1.3 of Shisheng Li, *Asymptotics of the Tchoukaillon array and a conjecture
of Beluhov* (`tchoukaillon.tex`, lines 84–178):

1. **Order-`n` and limiting Tchoukaillon arrays (§1.2)**: recursive definition of
   `tchoukaillonOrder`, entry stabilization for `i + j + 1 ≤ n`, the limiting array `tchoukaillon`,
   the Tchoukaillon number sequence `tchoukaillonNumber`, the Flavius Josephus sieve specialization
   `tchoukaillonOrder_col_zero_succ` along column `0`, and concrete benchmark evaluations (first
   twelve Tchoukaillon numbers, upper-left corner table entries, and migration of the value `8`
   across orders `1` through `4`).
2. **Row, column, and anti-diagonal monotonicity (§1.3)**: joint induction on `n ≥ 1` establishing
   strict row, column, and anti-diagonal monotonicity of `tchoukaillonOrder`, implying
   `tchoukaillon_strictMono_right`, `tchoukaillon_strictMono_left`, `tchoukaillon_lt_antidiag`,
   and `isLowerSet_tchoukaillon_le`.

## Main declarations

- `tchoukaillonOrder`, `tchoukaillonOrder_one`, `tchoukaillonOrder_succ_of_lt`,
  `tchoukaillonOrder_succ_of_le`, `tchoukaillonOrder_col_zero_succ`, `tchoukaillonOrder_pos`,
  `tchoukaillonOrder_succ_eq_self`: order-`n` Tchoukaillon array and stabilization.
- `tchoukaillon`, `tchoukaillon_def`, `tchoukaillonOrder_eq_tchoukaillon`, `tchoukaillon_pos`,
  `tchoukaillonNumber`, `tchoukaillonNumber_succ`: limiting Tchoukaillon array and Tchoukaillon
  numbers.
- `tchoukaillonOrder_lt_of_col_lt`, `tchoukaillonOrder_lt_succ_row`,
  `tchoukaillonOrder_lt_antidiag`, `tchoukaillon_strictMono_right`, `tchoukaillon_strictMono_left`,
  `tchoukaillon_lt_antidiag`, `isLowerSet_tchoukaillon_le`: strict monotonicity properties and
  lower-set property of sublevel regions.

## Source correspondence

- §1.2 (`\eqref{eq:recursion}`, `\eqref{eq:limit}`, , lines 84–152):
  `tchoukaillonOrder`, `tchoukaillon`, `tchoukaillonNumber`, `tchoukaillonNumber_first_twelve`,
  `tchoukaillon_corner_values`, `tchoukaillonOrder_eight_migration`.
- §1.3 (, , lines 158–178):
  `tchoukaillonOrder_col_zero_succ`, `tchoukaillon_strictMono_right`,
  `tchoukaillon_strictMono_left`, `tchoukaillon_lt_antidiag`, `isLowerSet_tchoukaillon_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17517

/-! ### §1.2 Order-`n` and limiting Tchoukaillon arrays -/

private lemma mul_add_div_eq_of_lt {q m r : ℕ} (hr : r < m) : (q * m + r) / m = q := by
  have hm : 0 < m := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hr, Nat.zero_add]

private lemma mul_add_mod_eq_of_lt {q m r : ℕ} (hr : r < m) : (q * m + r) % m = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- The order-`n` Tchoukaillon array entry at row `i` and column `j`. For `n = 0` it defaults to
`0`; for `n = 1` it equals `i + 1`; and for `n + 2` it sets `m = n + 1`, `q = i / m`, `r = i % m`
and reads entry `(q * (m + 1) + r, j)` of order `m` when `j + r < m`, or entry
`(q * (m + 1) + r + 1, j - 1)` of order `m` when `m ≤ j + r`. -/
@[expose]
def tchoukaillonOrder : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, q, _ => q + 1
  | n + 2, i, j =>
    let m := n + 1
    let q := i / m
    let r := i % m
    if j + r < m then
      tchoukaillonOrder m (q * (m + 1) + r) j
    else
      tchoukaillonOrder m (q * (m + 1) + r + 1) (j - 1)

@[simp] theorem tchoukaillonOrder_zero (i j : ℕ) : tchoukaillonOrder 0 i j = 0 := rfl

/-- Base order `1` of the Tchoukaillon array: `tchoukaillonOrder 1 q j = q + 1`. -/
@[simp] theorem tchoukaillonOrder_one (q j : ℕ) : tchoukaillonOrder 1 q j = q + 1 := rfl

/-- Recursive unfolding of `tchoukaillonOrder` at order `n + 1` for `1 ≤ n` in terms of
`i / n` and `i % n`. -/
theorem tchoukaillonOrder_succ {n i j : ℕ} (hn : 1 ≤ n) :
    tchoukaillonOrder (n + 1) i j =
      if j + i % n < n then
        tchoukaillonOrder n (i / n * (n + 1) + i % n) j
      else
        tchoukaillonOrder n (i / n * (n + 1) + i % n + 1) (j - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- First branch of the order-`(n + 1)` Tchoukaillon recurrence: when `1 ≤ n`, `r < n`, and
`j + r < n`, row `q * n + r` and column `j` of order `n + 1` equal row `q * (n + 1) + r` and
column `j` of order `n`. -/
theorem tchoukaillonOrder_succ_of_lt {n q r j : ℕ} (hn : 1 ≤ n) (hr : r < n) (hjr : j + r < n) :
    tchoukaillonOrder (n + 1) (q * n + r) j = tchoukaillonOrder n (q * (n + 1) + r) j := by
  rw [tchoukaillonOrder_succ hn, mul_add_div_eq_of_lt hr, mul_add_mod_eq_of_lt hr,
    ite_eq_left_iff.mpr fun h ↦ absurd hjr h]

/-- Second branch of the order-`(n + 1)` Tchoukaillon recurrence: when `1 ≤ n`, `r < n`, and
`n ≤ j + r`, row `q * n + r` and column `j` of order `n + 1` equal row `q * (n + 1) + r + 1` and
column `j - 1` of order `n`. -/
theorem tchoukaillonOrder_succ_of_le {n q r j : ℕ} (hn : 1 ≤ n) (hr : r < n) (hjr : n ≤ j + r) :
    tchoukaillonOrder (n + 1) (q * n + r) j =
      tchoukaillonOrder n (q * (n + 1) + r + 1) (j - 1) := by
  rw [tchoukaillonOrder_succ hn, mul_add_div_eq_of_lt hr, mul_add_mod_eq_of_lt hr,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr hjr)]

/-- Along column `0` (`j = 0`), the order-`(n + 1)` Tchoukaillon recurrence (`1 ≤ n`) always
takes the first branch `q * (n + 1) + r` (the Flavius Josephus sieve step). -/
theorem tchoukaillonOrder_col_zero_succ {n i : ℕ} (hn : 1 ≤ n) :
    tchoukaillonOrder (n + 1) i 0 =
      tchoukaillonOrder n (i / n * (n + 1) + i % n) 0 := by
  have hr : 0 + i % n < n := by
    rw [Nat.zero_add]
    exact Nat.mod_lt i (by omega)
  rw [tchoukaillonOrder_succ hn, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

/-- Every entry of `tchoukaillonOrder n` for `1 ≤ n` is a positive integer. -/
theorem tchoukaillonOrder_pos {n i j : ℕ} (hn : 1 ≤ n) : 1 ≤ tchoukaillonOrder n i j := by
  induction n generalizing i j with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [tchoukaillonOrder_succ (by omega : 1 ≤ m + 1)]
      split_ifs <;> exact ih (by omega)

/-- Stabilization step for `tchoukaillonOrder`: once `i + j + 1 ≤ n`, increasing the order
from `n` to `n + 1` leaves entry `(i, j)` unchanged. -/
theorem tchoukaillonOrder_succ_eq_self {n i j : ℕ} (hn : i + j + 1 ≤ n) :
    tchoukaillonOrder (n + 1) i j = tchoukaillonOrder n i j := by
  have h1 : 1 ≤ n := by omega
  have hi : i < n := by omega
  have hji : j + i < n := by omega
  simpa using tchoukaillonOrder_succ_of_lt h1 hi hji (q := 0)

/-- The limiting Tchoukaillon array entry at row `i` and column `j`, evaluated at its stabilizing
order `i + j + 1`. -/
@[expose]
def tchoukaillon (i j : ℕ) : ℕ :=
  tchoukaillonOrder (i + j + 1) i j

/-- Definitional unfolding of `tchoukaillon` as `tchoukaillonOrder (i + j + 1) i j`. -/
theorem tchoukaillon_def (i j : ℕ) : tchoukaillon i j = tchoukaillonOrder (i + j + 1) i j := rfl

/-- Stabilization to the limiting Tchoukaillon array: for every `n ≥ i + j + 1`, the order-`n`
entry at `(i, j)` equals `tchoukaillon i j`. -/
theorem tchoukaillonOrder_eq_tchoukaillon {n i j : ℕ} (hn : i + j + 1 ≤ n) :
    tchoukaillonOrder n i j = tchoukaillon i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, tchoukaillonOrder_succ_eq_self (by omega), ih (by omega)]

/-- Every entry of the limiting Tchoukaillon array `tchoukaillon` is at least `1`. -/
theorem tchoukaillon_pos (i j : ℕ) : 1 ≤ tchoukaillon i j :=
  tchoukaillonOrder_pos (by omega)

/-- The `n`-th Tchoukaillon number (OEIS A002491 for `1 ≤ n`), equal to `0` at `n = 0` and to the
row-`0` entry `tchoukaillon 0 (n - 1)` for `1 ≤ n`. -/
@[expose]
def tchoukaillonNumber (n : ℕ) : ℕ :=
  if n = 0 then 0 else tchoukaillon 0 (n - 1)

/-- Definitional characterization of `tchoukaillonNumber`. -/
theorem tchoukaillonNumber_def (n : ℕ) :
    tchoukaillonNumber n = if n = 0 then 0 else tchoukaillon 0 (n - 1) := rfl

@[simp] theorem tchoukaillonNumber_zero : tchoukaillonNumber 0 = 0 := rfl

/-- The `(j + 1)`-st Tchoukaillon number equals the row-`0` entry `tchoukaillon 0 j`. -/
@[simp] theorem tchoukaillonNumber_succ (j : ℕ) : tchoukaillonNumber (j + 1) = tchoukaillon 0 j :=
  rfl

/-- The first twelve Tchoukaillon numbers `tchoukaillonNumber 1, ..., tchoukaillonNumber 12` match
`1, 2, 4, 6, 10, 12, 18, 22, 30, 34, 42, 48` (OEIS A002491). -/
theorem tchoukaillonNumber_first_twelve :
    (List.range 12).map (fun j ↦ tchoukaillonNumber (j + 1)) =
      [1, 2, 4, 6, 10, 12, 18, 22, 30, 34, 42, 48] := by decide

/-- Concrete benchmark check of the `7 × 8` upper-left corner (`0 ≤ i ≤ 6`, `0 ≤ j ≤ 7`) of the
limiting Tchoukaillon array `tchoukaillon`. -/
theorem tchoukaillon_corner_values :
    (List.range 7).map (fun i ↦ (List.range 8).map (fun j ↦ tchoukaillon i j)) =
      [[1, 2, 4, 6, 10, 12, 18, 22], [3, 5, 8, 11, 16, 20, 24, 32],
       [7, 9, 14, 17, 23, 28, 35, 40], [13, 15, 21, 26, 33, 38, 47, 53],
       [19, 25, 29, 37, 44, 50, 57, 68], [27, 31, 41, 45, 55, 64, 74, 81],
       [39, 43, 51, 62, 69, 75, 93, 98]] := by decide

/-- Concrete check of the migration path `(7, 0) → (3, 1) → (2, 1) → (1, 2)` of the value `8`
across orders `1, 2, 3, 4` and its stabilized value `tchoukaillon 1 2 = 8`. -/
theorem tchoukaillonOrder_eight_migration :
    tchoukaillonOrder 1 7 0 = 8 ∧ tchoukaillonOrder 2 3 1 = 8 ∧ tchoukaillonOrder 3 2 1 = 8 ∧
      tchoukaillonOrder 4 1 2 = 8 ∧ tchoukaillon 1 2 = 8 := by decide

/-! ### §1.3 Monotonicity of order-`n` and limiting Tchoukaillon arrays -/

private lemma row_strict_of_adj {f : ℕ → ℕ} {n : ℕ}
    (hadj : ∀ j, j + 1 < n → f j < f (j + 1)) :
    ∀ {j₁ j₂}, j₁ < j₂ → j₂ < n → f j₁ < f j₂ := by
  intro j₁ j₂ hj hjn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => exact hadj j₁ hjn
  | succ d ih =>
    exact lt_trans (ih (by omega) (by omega)) (hadj (j₁ + 1 + d) (by omega))

private lemma tchoukaillonOrder_mono_bundle :
    ∀ n : ℕ, 1 ≤ n →
      (∀ i j, j + 1 < n → tchoukaillonOrder n i j < tchoukaillonOrder n i (j + 1)) ∧
      (∀ i j, j < n → tchoukaillonOrder n i j < tchoukaillonOrder n (i + 1) j) ∧
      (∀ i j, j + 1 < n → tchoukaillonOrder n i (j + 1) < tchoukaillonOrder n (i + 1) j) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    refine ⟨fun _ _ h ↦ by omega, fun i j hj ↦ ?_, fun _ _ h ↦ by omega⟩
    obtain rfl : j = 0 := by omega
    simp
  | succ m ih =>
    obtain ⟨ih_row_adj, ih_col, ih_anti⟩ := ih (by omega)
    let N := m + 1
    have hN : 1 ≤ N := by omega
    have ih_row : ∀ i {j₁ j₂}, j₁ < j₂ → j₂ < N →
        tchoukaillonOrder N i j₁ < tchoukaillonOrder N i j₂ :=
      fun i ↦ row_strict_of_adj (ih_row_adj i)
    have h_row_next : ∀ i j, j + 1 < N + 1 →
        tchoukaillonOrder (N + 1) i j < tchoukaillonOrder (N + 1) i (j + 1) := by
      intro i j hj
      have hjN : j < N := by omega
      let q := i / N
      let r := i % N
      have hr : r < N := Nat.mod_lt i (by omega)
      have hi : q * N + r = i := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod i N
      rw [← hi]
      by_cases h1 : (j + 1) + r < N
      · rw [tchoukaillonOrder_succ_of_lt hN hr (by omega),
          tchoukaillonOrder_succ_of_lt hN hr h1]
        exact ih_row_adj _ j (by omega)
      · by_cases h0 : j + r < N
        · rw [tchoukaillonOrder_succ_of_lt hN hr h0,
            tchoukaillonOrder_succ_of_le hN hr (by omega)]
          simpa using ih_col (q * (N + 1) + r) j hjN
        · rw [tchoukaillonOrder_succ_of_le hN hr (by omega),
            tchoukaillonOrder_succ_of_le hN hr (by omega)]
          have hjpos : 1 ≤ j := by omega
          exact ih_row (q * (N + 1) + r + 1) (by omega) hjN
    have h_anti_next : ∀ i j, j + 1 < N + 1 →
        tchoukaillonOrder (N + 1) i (j + 1) < tchoukaillonOrder (N + 1) (i + 1) j := by
      intro i j hj
      have hjN : j < N := by omega
      let q := i / N
      let r := i % N
      have hr : r < N := Nat.mod_lt i (by omega)
      have hi : q * N + r = i := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod i N
      by_cases hr1 : r + 1 < N
      · have hi1 : q * N + (r + 1) = i + 1 := by omega
        rw [← hi1, ← hi]
        by_cases hsum : (j + 1) + r < N
        · rw [tchoukaillonOrder_succ_of_lt hN hr hsum,
            tchoukaillonOrder_succ_of_lt hN hr1 (by omega)]
          simpa [Nat.add_assoc] using ih_anti (q * (N + 1) + r) j (by omega)
        · rw [tchoukaillonOrder_succ_of_le hN hr (by omega),
            tchoukaillonOrder_succ_of_le hN hr1 (by omega)]
          have hjpos : 1 ≤ j := by omega
          obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hjpos
          simpa [Nat.add_assoc] using ih_anti (q * (N + 1) + r + 1) j' (by omega)
      · have hr_eq : r = N - 1 := by omega
        have hi1 : (q + 1) * N + 0 = i + 1 := by
          have : (q + 1) * N = q * N + N := Nat.succ_mul q N
          omega
        rw [← hi1, ← hi,
          tchoukaillonOrder_succ_of_le hN hr (by omega),
          tchoukaillonOrder_succ_of_lt hN (by omega : 0 < N) (by omega)]
        have hidx : (q + 1) * (N + 1) + 0 = (q * (N + 1) + r + 1) + 1 := by
          have : (q + 1) * (N + 1) = q * (N + 1) + (N + 1) := Nat.succ_mul q (N + 1)
          omega
        rw [hidx]
        simpa using ih_col (q * (N + 1) + r + 1) j hjN
    refine ⟨h_row_next, fun i j hj ↦ ?_, h_anti_next⟩
    by_cases hjN : j < N
    · exact lt_trans (h_row_next i j (by omega)) (h_anti_next i j (by omega))
    · obtain rfl : j = N := by omega
      let q := i / N
      let r := i % N
      have hr : r < N := Nat.mod_lt i (by omega)
      have hi : q * N + r = i := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod i N
      by_cases hr1 : r + 1 < N
      · have hi1 : q * N + (r + 1) = i + 1 := by omega
        rw [← hi1, ← hi,
          tchoukaillonOrder_succ_of_le hN hr (by omega),
          tchoukaillonOrder_succ_of_le hN hr1 (by omega)]
        have hidx : q * (N + 1) + (r + 1) + 1 = (q * (N + 1) + r + 1) + 1 := by omega
        rw [hidx]
        exact ih_col (q * (N + 1) + r + 1) (N - 1) (by omega)
      · have hr_eq : r = N - 1 := by omega
        have hi1 : (q + 1) * N + 0 = i + 1 := by
          have : (q + 1) * N = q * N + N := Nat.succ_mul q N
          omega
        rw [← hi1, ← hi,
          tchoukaillonOrder_succ_of_le hN hr (by omega),
          tchoukaillonOrder_succ_of_le hN (by omega : 0 < N) (by omega)]
        have hidx : (q + 1) * (N + 1) + 0 + 1 = (q * (N + 1) + r + 1) + 2 := by
          have : (q + 1) * (N + 1) = q * (N + 1) + (N + 1) := Nat.succ_mul q (N + 1)
          omega
        rw [hidx]
        exact lt_trans
          (ih_col (q * (N + 1) + r + 1) (N - 1) (by omega))
          (ih_col (q * (N + 1) + r + 2) (N - 1) (by omega))

/-- Strict row monotonicity of `tchoukaillonOrder n`: in every row `i`, columns `j₁ < j₂ < n`
satisfy `tchoukaillonOrder n i j₁ < tchoukaillonOrder n i j₂`. -/
theorem tchoukaillonOrder_lt_of_col_lt {n i j₁ j₂ : ℕ} (hj : j₁ < j₂) (hn : j₂ < n) :
    tchoukaillonOrder n i j₁ < tchoukaillonOrder n i j₂ :=
  row_strict_of_adj ((tchoukaillonOrder_mono_bundle n (by omega)).1 i) hj hn

/-- Strict column monotonicity of `tchoukaillonOrder n`: in every column `j < n`, moving from
row `i` to row `i + 1` strictly increases the entry. -/
theorem tchoukaillonOrder_lt_succ_row {n i j : ℕ} (hj : j < n) :
    tchoukaillonOrder n i j < tchoukaillonOrder n (i + 1) j :=
  (tchoukaillonOrder_mono_bundle n (by omega)).2.1 i j hj

/-- Strict anti-diagonal monotonicity of `tchoukaillonOrder n`: for `1 ≤ j` and `j < n`,
moving down-left from `(i, j)` to `(i + 1, j - 1)` strictly increases the entry. -/
theorem tchoukaillonOrder_lt_antidiag {n i j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < n) :
    tchoukaillonOrder n i j < tchoukaillonOrder n (i + 1) (j - 1) := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj₁
  simpa using (tchoukaillonOrder_mono_bundle n (by omega)).2.2 i j' hj₂

/-- Every row `j ↦ tchoukaillon i j` of the limiting Tchoukaillon array is strictly increasing. -/
theorem tchoukaillon_strictMono_right (i : ℕ) : StrictMono (tchoukaillon i) := by
  intro j₁ j₂ hj
  rw [← tchoukaillonOrder_eq_tchoukaillon (n := i + j₂ + 1) (by omega),
    ← tchoukaillonOrder_eq_tchoukaillon (n := i + j₂ + 1) (by omega)]
  exact tchoukaillonOrder_lt_of_col_lt hj (by omega)

/-- Every column `i ↦ tchoukaillon i j` of the limiting Tchoukaillon array is strictly
increasing. -/
theorem tchoukaillon_strictMono_left (j : ℕ) : StrictMono (fun i ↦ tchoukaillon i j) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [← tchoukaillonOrder_eq_tchoukaillon (n := i + 1 + j + 1) (by omega),
    ← tchoukaillonOrder_eq_tchoukaillon (n := i + 1 + j + 1) (by omega)]
  exact tchoukaillonOrder_lt_succ_row (by omega)

/-- Along every anti-diagonal, moving down-left from `(i, j)` (with `1 ≤ j`) to `(i + 1, j - 1)`
strictly increases `tchoukaillon`. -/
theorem tchoukaillon_lt_antidiag {i j : ℕ} (hj : 1 ≤ j) :
    tchoukaillon i j < tchoukaillon (i + 1) (j - 1) := by
  rw [← tchoukaillonOrder_eq_tchoukaillon (n := i + j + 2) (by omega),
    ← tchoukaillonOrder_eq_tchoukaillon (n := i + j + 2) (by omega)]
  exact tchoukaillonOrder_lt_antidiag hj (by omega)

/-- Sublevel regions `{p : ℕ × ℕ | (tchoukaillon p.1 p.2 : ℝ) ≤ V}` of the limiting Tchoukaillon
array are lower sets in the product order on `ℕ × ℕ`. -/
theorem isLowerSet_tchoukaillon_le (V : ℝ) :
    IsLowerSet {p : ℕ × ℕ | (tchoukaillon p.1 p.2 : ℝ) ≤ V} := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi, hj⟩ hp
  change (tchoukaillon i₂ j₂ : ℝ) ≤ V
  have hle : tchoukaillon i₂ j₂ ≤ tchoukaillon i₁ j₁ :=
    le_trans ((tchoukaillon_strictMono_left j₂).monotone hi)
      ((tchoukaillon_strictMono_right i₁).monotone hj)
  exact le_trans (by exact_mod_cast hle) hp

end Papers.arxiv_2608_17517

end
