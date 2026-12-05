module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Bahmanian, Anna Johnsen-Yu, "Embedding
   Equitable Rectangles", arXiv:2606.26335, https://arxiv.org/abs/2606.26335. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.Network.MatrixRounding

import Mathlib.Tactic.Linarith

/-!
# Definitions and Core API for Embedding Equitable Rectangles

Foundational definitions and API for Bahmanian and Johnsen-Yu, *Embedding Equitable Rectangles*
(`arXiv:2606.26335`):

1. Standing parameter profiles (`IsEquitableProfile`, `IsStandingParams`) and rational floor/ceiling
   identities (`FloorRing.ApproxEq` from `PaperLib.Combinatorics.Network.MatrixRounding`,
   `approxEq_nat_rat_div_iff`).
2. Row, column, and total symbol occurrence counts (`rowCount`, `colCount`, `totalCount`) for
   rectangular arrays `Fin r → Fin s → Fin k`.
3. Equitable `ρ`-Latin rectangles (`IsEquitableRhoLatinRect`, with the intended `s = n` / `r = n`
   row/column lower-bound dimensions; plus `IsEquitableRhoLatinRectLiteral` matching lines 121-122
   verbatim for boundary checks), equitable `ρ`-Latin squares (`IsEquitableRhoLatinSquare`),
   classical Latin-rectangle/square equivalences, and equitable `ρ`-quasigroups
   (`IsEquitableRhoQuasigroup`).

## Source correspondence

Corresponds to Section 1 (`arXiv_Embedding_Equitable_Rectangles.tex:87-153`) of `arXiv:2606.26335`.
Both the intended `IsEquitableRhoLatinRect` (with `s = n` for full rows and `r = n` for full
columns) and the literal `IsEquitableRhoLatinRectLiteral` are provided; see `Errata.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_26335

open Finset

/-! ### 1. Standing Parameter Profiles and Floor/Ceiling Helpers -/

section Profiles

/-- Valid equitable symbol-count profile `ρ : Fin k → ℕ` of order `n`: `n ≥ 1`, `1 ≤ k ≤ n²`,
each `1 ≤ ρ ℓ ≤ n²`, and `∑ ℓ, ρ ℓ = n²`. -/
def IsEquitableProfile (n k : ℕ) (ρ : Fin k → ℕ) : Prop :=
  0 < n ∧ 1 ≤ k ∧ k ≤ n ^ 2 ∧ (∀ ℓ : Fin k, 1 ≤ ρ ℓ ∧ ρ ℓ ≤ n ^ 2) ∧
    ∑ ℓ : Fin k, ρ ℓ = n ^ 2

lemma isEquitableProfile_def (n k : ℕ) (ρ : Fin k → ℕ) :
    IsEquitableProfile n k ρ =
      (0 < n ∧ 1 ≤ k ∧ k ≤ n ^ 2 ∧ (∀ ℓ : Fin k, 1 ≤ ρ ℓ ∧ ρ ℓ ≤ n ^ 2) ∧
        ∑ ℓ : Fin k, ρ ℓ = n ^ 2) := (rfl)

@[simp, grind =]
lemma isEquitableProfile_iff {n k : ℕ} {ρ : Fin k → ℕ} :
    IsEquitableProfile n k ρ ↔
      0 < n ∧ 1 ≤ k ∧ k ≤ n ^ 2 ∧ (∀ ℓ : Fin k, 1 ≤ ρ ℓ ∧ ρ ℓ ≤ n ^ 2) ∧
        ∑ ℓ : Fin k, ρ ℓ = n ^ 2 := Iff.rfl

/-- Standing parameters of the paper (`arXiv_Embedding_Equitable_Rectangles.tex:88-110`):
`1 ≤ r, s`, `min r s < n`, `max r s ≤ n`, and `IsEquitableProfile n k ρ`. -/
def IsStandingParams (r s n k : ℕ) (ρ : Fin k → ℕ) : Prop :=
  1 ≤ r ∧ 1 ≤ s ∧ min r s < n ∧ max r s ≤ n ∧ IsEquitableProfile n k ρ

lemma isStandingParams_def (r s n k : ℕ) (ρ : Fin k → ℕ) :
    IsStandingParams r s n k ρ =
      (1 ≤ r ∧ 1 ≤ s ∧ min r s < n ∧ max r s ≤ n ∧ IsEquitableProfile n k ρ) := (rfl)

@[simp, grind =]
lemma isStandingParams_iff {r s n k : ℕ} {ρ : Fin k → ℕ} :
    IsStandingParams r s n k ρ ↔
      1 ≤ r ∧ 1 ≤ s ∧ min r s < n ∧ max r s ≤ n ∧ IsEquitableProfile n k ρ := Iff.rfl

theorem IsEquitableProfile.n_pos {n k : ℕ} {ρ : Fin k → ℕ} (h : IsEquitableProfile n k ρ) :
    0 < n := h.1

theorem IsEquitableProfile.k_pos {n k : ℕ} {ρ : Fin k → ℕ} (h : IsEquitableProfile n k ρ) :
    0 < k := h.2.1

theorem IsEquitableProfile.k_le_sq {n k : ℕ} {ρ : Fin k → ℕ} (h : IsEquitableProfile n k ρ) :
    k ≤ n ^ 2 := h.2.2.1

theorem IsEquitableProfile.rho_pos {n k : ℕ} {ρ : Fin k → ℕ} (h : IsEquitableProfile n k ρ)
    (ℓ : Fin k) : 0 < ρ ℓ := (h.2.2.2.1 ℓ).1

theorem IsEquitableProfile.rho_le_sq {n k : ℕ} {ρ : Fin k → ℕ} (h : IsEquitableProfile n k ρ)
    (ℓ : Fin k) : ρ ℓ ≤ n ^ 2 := (h.2.2.2.1 ℓ).2

theorem IsEquitableProfile.sum_rho {n k : ℕ} {ρ : Fin k → ℕ} (h : IsEquitableProfile n k ρ) :
    ∑ ℓ : Fin k, ρ ℓ = n ^ 2 := h.2.2.2.2

theorem IsStandingParams.profile {r s n k : ℕ} {ρ : Fin k → ℕ}
    (h : IsStandingParams r s n k ρ) : IsEquitableProfile n k ρ := h.2.2.2.2

theorem IsStandingParams.r_pos {r s n k : ℕ} {ρ : Fin k → ℕ}
    (h : IsStandingParams r s n k ρ) : 0 < r := h.1

theorem IsStandingParams.s_pos {r s n k : ℕ} {ρ : Fin k → ℕ}
    (h : IsStandingParams r s n k ρ) : 0 < s := h.2.1

theorem IsStandingParams.r_le {r s n k : ℕ} {ρ : Fin k → ℕ}
    (h : IsStandingParams r s n k ρ) : r ≤ n := (le_max_left r s).trans h.2.2.2.1

theorem IsStandingParams.s_le {r s n k : ℕ} {ρ : Fin k → ℕ}
    (h : IsStandingParams r s n k ρ) : s ≤ n := (le_max_right r s).trans h.2.2.2.1

theorem IsStandingParams.n_pos {r s n k : ℕ} {ρ : Fin k → ℕ}
    (h : IsStandingParams r s n k ρ) : 0 < n := h.profile.n_pos

theorem IsStandingParams.sum_rho {r s n k : ℕ} {ρ : Fin k → ℕ}
    (h : IsStandingParams r s n k ρ) : ∑ ℓ : Fin k, ρ ℓ = n ^ 2 := h.profile.sum_rho

theorem IsStandingParams.k_pos {r s n k : ℕ} {ρ : Fin k → ℕ}
    (h : IsStandingParams r s n k ρ) : 0 < k := h.profile.k_pos

theorem IsStandingParams.k_le_sq {r s n k : ℕ} {ρ : Fin k → ℕ}
    (h : IsStandingParams r s n k ρ) : k ≤ n ^ 2 := h.profile.k_le_sq

theorem IsStandingParams.rho_pos {r s n k : ℕ} {ρ : Fin k → ℕ}
    (h : IsStandingParams r s n k ρ) (ℓ : Fin k) : 0 < ρ ℓ := h.profile.rho_pos ℓ

theorem IsStandingParams.rho_le_sq {r s n k : ℕ} {ρ : Fin k → ℕ}
    (h : IsStandingParams r s n k ρ) (ℓ : Fin k) : ρ ℓ ≤ n ^ 2 := h.profile.rho_le_sq ℓ

theorem IsStandingParams.min_lt_n {r s n k : ℕ} {ρ : Fin k → ℕ}
    (h : IsStandingParams r s n k ρ) : min r s < n := h.2.2.1

end Profiles

section FloorCeilHelpers

/-- For `n > 0` and `m : ℕ`, `⌊(m : ℚ) / n⌋` equals the natural quotient `(m / n : ℤ)`. -/
theorem floor_rat_div_eq_nat_div {m n : ℕ} (hn : 0 < n) :
    ⌊(m : ℚ) / n⌋ = ((m / n : ℕ) : ℤ) := by
  have hnQ : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hnQ]
    exact_mod_cast Nat.div_mul_le_self m n
  · rw [div_lt_iff₀ hnQ]
    have hlt : m < (m / n + 1) * n := by
      have hmod := Nat.div_add_mod m n
      have hm := Nat.mod_lt m hn
      nlinarith
    exact_mod_cast hlt

/-- For `n > 0` and `m : ℕ`, `⌈(m : ℚ) / n⌉` equals `(((m + n - 1) / n : ℕ) : ℤ)`. -/
theorem ceil_rat_div_eq_nat_div {m n : ℕ} (hn : 0 < n) :
    ⌈(m : ℚ) / n⌉ = (((m + n - 1) / n : ℕ) : ℤ) := by
  have hnQ : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have hmod := Nat.div_add_mod (m + n - 1) n
  have hm := Nat.mod_lt (m + n - 1) hn
  rw [Int.ceil_eq_iff]
  constructor
  · have hlt : ((((m + n - 1) / n : ℕ) : ℤ) - 1) * n < m := by
      have h1 : ((((m + n - 1) / n : ℕ) : ℤ) - 1) * n =
          ((n * ((m + n - 1) / n) : ℕ) : ℤ) - n := by
        rw [Nat.mul_comm, Nat.cast_mul]
        ring
      omega
    exact (lt_div_iff₀ hnQ).mpr (by exact_mod_cast hlt)
  · have hle : m ≤ ((m + n - 1) / n) * n := by
      rw [Nat.mul_comm]
      omega
    exact (div_le_iff₀ hnQ).mpr (by exact_mod_cast hle)

private theorem floor_rat_div_nonneg (m n : ℕ) : 0 ≤ ⌊(m : ℚ) / n⌋ :=
  Int.floor_nonneg.mpr (by positivity)

/-- When `n ∣ m`, `⌈(m : ℚ) / n⌉ = ⌊(m : ℚ) / n⌋`. -/
theorem ceil_rat_div_eq_floor_of_dvd {m n : ℕ} (hn : 0 < n) (h : n ∣ m) :
    ⌈(m : ℚ) / n⌉ = ⌊(m : ℚ) / n⌋ := by
  rcases h with ⟨q, rfl⟩
  rw [Nat.mul_comm n q, Nat.cast_mul,
    mul_div_cancel_right₀ (q : ℚ) (Nat.cast_ne_zero.mpr hn.ne'),
    Int.ceil_natCast, Int.floor_natCast]

/-- When `n > 0` and `¬ n ∣ m`, `⌈(m : ℚ) / n⌉ = ⌊(m : ℚ) / n⌋ + 1`. -/
theorem ceil_rat_div_eq_floor_add_one_of_not_dvd {m n : ℕ} (hn : 0 < n) (h : ¬ n ∣ m) :
    ⌈(m : ℚ) / n⌉ = ⌊(m : ℚ) / n⌋ + 1 := by
  have hnQ : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have hlo : (⌊(m : ℚ) / n⌋ : ℚ) < (m : ℚ) / n := by
    refine lt_of_le_of_ne (Int.floor_le _) fun heq ↦ h ?_
    have hnn : 0 ≤ ⌊(m : ℚ) / n⌋ := floor_rat_div_nonneg m n
    lift ⌊(m : ℚ) / n⌋ to ℕ using hnn with q
    refine ⟨q, ?_⟩
    have hq : (q : ℚ) * n = m := (eq_div_iff hnQ.ne').mp heq
    have hqN : q * n = m := by exact_mod_cast hq
    rw [← hqN, Nat.mul_comm]
  have hhi : (m : ℚ) / n < (⌊(m : ℚ) / n⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  rw [Int.ceil_eq_iff]
  push_cast
  exact ⟨by linarith, by linarith⟩

theorem n_mul_floor_le {m n : ℕ} (hn : 0 < n) : (n : ℤ) * ⌊(m : ℚ) / n⌋ ≤ m := by
  rw [floor_rat_div_eq_nat_div hn]
  exact_mod_cast Nat.mul_div_le m n

theorem le_n_mul_ceil {m n : ℕ} (hn : 0 < n) : (m : ℤ) ≤ n * ⌈(m : ℚ) / n⌉ := by
  rw [ceil_rat_div_eq_nat_div hn]
  have hmod := Nat.div_add_mod (m + n - 1) n
  have hm := Nat.mod_lt (m + n - 1) hn
  have hle : m ≤ n * ((m + n - 1) / n) := by omega
  exact_mod_cast hle

theorem sum_floor_le_n {n k : ℕ} {ρ : Fin k → ℕ} (hp : IsEquitableProfile n k ρ) :
    ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ n := by
  have hmul : (n : ℤ) * ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ (n : ℤ) * n := by
    rw [Finset.mul_sum]
    calc
      ∑ ℓ : Fin k, (n : ℤ) * ⌊(ρ ℓ : ℚ) / n⌋ ≤ ∑ ℓ : Fin k, (ρ ℓ : ℤ) :=
        Finset.sum_le_sum fun ℓ _ ↦ n_mul_floor_le hp.n_pos
      _ = (n : ℤ) * n := by
        rw [← Nat.cast_sum, hp.sum_rho, sq, Nat.cast_mul]
  exact Int.le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr hp.n_pos)

theorem n_le_sum_ceil {n k : ℕ} {ρ : Fin k → ℕ} (hp : IsEquitableProfile n k ρ) :
    (n : ℤ) ≤ ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ := by
  have hmul : (n : ℤ) * n ≤ (n : ℤ) * ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ := by
    rw [Finset.mul_sum]
    calc
      (n : ℤ) * n = ∑ ℓ : Fin k, (ρ ℓ : ℤ) := by
        rw [← Nat.cast_sum, hp.sum_rho, sq, Nat.cast_mul]
      _ ≤ ∑ ℓ : Fin k, (n : ℤ) * ⌈(ρ ℓ : ℚ) / n⌉ :=
        Finset.sum_le_sum fun ℓ _ ↦ le_n_mul_ceil hp.n_pos
  exact Int.le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr hp.n_pos)

/-- For natural `x`, `FloorRing.ApproxEq (x : ℚ) ((m : ℚ) / n)` is equivalent to the integer
floor-ceiling bounds `⌊(m : ℚ) / n⌋ ≤ x ≤ ⌈(m : ℚ) / n⌉`. -/
private lemma approxEq_nat_rat_div_iff (x m n : ℕ) :
    FloorRing.ApproxEq (x : ℚ) ((m : ℚ) / n) ↔
      ⌊(m : ℚ) / n⌋ ≤ (x : ℤ) ∧ (x : ℤ) ≤ ⌈(m : ℚ) / n⌉ := by
  simpa using FloorRing.intCast_approxEq_iff (x : ℤ) ((m : ℚ) / n)

/-- Bridge between rational and real `FloorRing.ApproxEq` for natural numerators/denominators. -/
private lemma approxEq_real_rat_div_iff (x m n : ℕ) :
    FloorRing.ApproxEq (x : ℝ) ((m : ℝ) / n) ↔
      FloorRing.ApproxEq (x : ℚ) ((m : ℚ) / n) := by
  simpa using FloorRing.approxEq_ratCast_iff (K := ℝ) (x : ℚ) ((m : ℚ) / n)

/-- Scaling characterization of `(x : ℚ) / a ≈ (m : ℚ) / n` for positive `a, n : ℕ`. -/
theorem approxEq_div_nat_iff {a m n : ℕ} (ha : 0 < a) (x : ℕ) :
    FloorRing.ApproxEq ((x : ℚ) / a) ((m : ℚ) / n) ↔
      (a : ℤ) * ⌊(m : ℚ) / n⌋ ≤ (x : ℤ) ∧ (x : ℤ) ≤ (a : ℤ) * ⌈(m : ℚ) / n⌉ := by
  have haQ : (0 : ℚ) < a := Nat.cast_pos.mpr ha
  rw [FloorRing.approxEq_def, le_div_iff₀ haQ, div_le_iff₀ haQ]
  have h1 : (⌊(m : ℚ) / n⌋ : ℚ) * a ≤ x ↔ (a : ℤ) * ⌊(m : ℚ) / n⌋ ≤ x := by
    rw [mul_comm]
    norm_cast
  have h2 : (x : ℚ) ≤ (⌈(m : ℚ) / n⌉ : ℚ) * a ↔ (x : ℤ) ≤ (a : ℤ) * ⌈(m : ℚ) / n⌉ := by
    rw [mul_comm]
    norm_cast
  exact and_congr h1 h2

theorem ceil_rat_div_sub_floor_eq_ite {m n : ℕ} (hn : 0 < n) :
    ⌈(m : ℚ) / n⌉ - ⌊(m : ℚ) / n⌋ = if n ∣ m then 0 else 1 := by
  split_ifs with hd
  · rw [ceil_rat_div_eq_floor_of_dvd hn hd, sub_self]
  · rw [ceil_rat_div_eq_floor_add_one_of_not_dvd hn hd, add_sub_cancel_left]

theorem ceil_rat_div_sub_floor_le_one {m n : ℕ} (hn : 0 < n) :
    ⌈(m : ℚ) / n⌉ - ⌊(m : ℚ) / n⌋ ≤ 1 := by
  rw [ceil_rat_div_sub_floor_eq_ite hn]
  split_ifs <;> decide

theorem sub_sum_floor_nonneg {n k : ℕ} {ρ : Fin k → ℕ} (hp : IsEquitableProfile n k ρ) :
    0 ≤ (n : ℤ) - ∑ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ :=
  sub_nonneg.mpr (sum_floor_le_n hp)

theorem sum_ceil_sub_nonneg {n k : ℕ} {ρ : Fin k → ℕ} (hp : IsEquitableProfile n k ρ) :
    0 ≤ ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / n⌉ - (n : ℤ) :=
  sub_nonneg.mpr (n_le_sum_ceil hp)

end FloorCeilHelpers

/-! ### 2. Array Occurrence Counts and Equitable Rectangles -/

section ArrayCounts

/-- Number of occurrences of symbol `ℓ` in row `i` of array `M : Fin r → Fin s → Fin k`. -/
def rowCount {r s k : ℕ} (M : Fin r → Fin s → Fin k) (i : Fin r) (ℓ : Fin k) : ℕ :=
  (Finset.univ.filter fun j : Fin s ↦ M i j = ℓ).card

lemma rowCount_def {r s k : ℕ} (M : Fin r → Fin s → Fin k) (i : Fin r) (ℓ : Fin k) :
    rowCount M i ℓ = (Finset.univ.filter fun j : Fin s ↦ M i j = ℓ).card := (rfl)

/-- Number of occurrences of symbol `ℓ` in column `j` of array `M : Fin r → Fin s → Fin k`. -/
def colCount {r s k : ℕ} (M : Fin r → Fin s → Fin k) (j : Fin s) (ℓ : Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin r ↦ M i j = ℓ).card

lemma colCount_def {r s k : ℕ} (M : Fin r → Fin s → Fin k) (j : Fin s) (ℓ : Fin k) :
    colCount M j ℓ = (Finset.univ.filter fun i : Fin r ↦ M i j = ℓ).card := (rfl)

/-- Total number of occurrences of symbol `ℓ` in array `M : Fin r → Fin s → Fin k`. -/
def totalCount {r s k : ℕ} (M : Fin r → Fin s → Fin k) (ℓ : Fin k) : ℕ :=
  ((Finset.univ : Finset (Fin r × Fin s)).filter fun p ↦ M p.1 p.2 = ℓ).card

lemma totalCount_def {r s k : ℕ} (M : Fin r → Fin s → Fin k) (ℓ : Fin k) :
    totalCount M ℓ =
      ((Finset.univ : Finset (Fin r × Fin s)).filter fun p ↦ M p.1 p.2 = ℓ).card := (rfl)

theorem rowCount_eq_sum_ite {r s k : ℕ} (M : Fin r → Fin s → Fin k) (i : Fin r) (ℓ : Fin k) :
    rowCount M i ℓ = ∑ j : Fin s, if M i j = ℓ then 1 else 0 := by
  rw [rowCount_def, Finset.card_filter]

theorem colCount_eq_sum_ite {r s k : ℕ} (M : Fin r → Fin s → Fin k) (j : Fin s) (ℓ : Fin k) :
    colCount M j ℓ = ∑ i : Fin r, if M i j = ℓ then 1 else 0 := by
  rw [colCount_def, Finset.card_filter]

theorem totalCount_eq_sum_ite {r s k : ℕ} (M : Fin r → Fin s → Fin k) (ℓ : Fin k) :
    totalCount M ℓ = ∑ i : Fin r, ∑ j : Fin s, if M i j = ℓ then 1 else 0 := by
  rw [totalCount_def, Finset.card_filter, Fintype.sum_prod_type]

theorem totalCount_eq_sum_rowCount {r s k : ℕ} (M : Fin r → Fin s → Fin k) (ℓ : Fin k) :
    totalCount M ℓ = ∑ i : Fin r, rowCount M i ℓ := by
  simp_rw [totalCount_eq_sum_ite, rowCount_eq_sum_ite]

theorem totalCount_eq_sum_colCount {r s k : ℕ} (M : Fin r → Fin s → Fin k) (ℓ : Fin k) :
    totalCount M ℓ = ∑ j : Fin s, colCount M j ℓ := by
  rw [totalCount_eq_sum_ite, Finset.sum_comm]
  simp_rw [colCount_eq_sum_ite]

theorem sum_rowCount_eq {r s k : ℕ} (M : Fin r → Fin s → Fin k) (i : Fin r) :
    ∑ ℓ : Fin k, rowCount M i ℓ = s := by
  simp_rw [rowCount_def]
  have h := Finset.card_eq_sum_card_fiberwise (f := fun j : Fin s ↦ M i j)
    (s := (Finset.univ : Finset (Fin s))) (t := (Finset.univ : Finset (Fin k)))
    (fun _ _ ↦ Finset.mem_univ _)
  simpa using h.symm

theorem sum_colCount_eq {r s k : ℕ} (M : Fin r → Fin s → Fin k) (j : Fin s) :
    ∑ ℓ : Fin k, colCount M j ℓ = r := by
  simp_rw [colCount_def]
  have h := Finset.card_eq_sum_card_fiberwise (f := fun i : Fin r ↦ M i j)
    (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin k)))
    (fun _ _ ↦ Finset.mem_univ _)
  simpa using h.symm

theorem sum_totalCount_eq {r s k : ℕ} (M : Fin r → Fin s → Fin k) :
    ∑ ℓ : Fin k, totalCount M ℓ = r * s := by
  simp_rw [totalCount_eq_sum_rowCount]
  rw [Finset.sum_comm]
  simp [sum_rowCount_eq]

theorem rowCount_le_cols {r s k : ℕ} (M : Fin r → Fin s → Fin k) (i : Fin r) (ℓ : Fin k) :
    rowCount M i ℓ ≤ s := by
  rw [rowCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin s)

theorem colCount_le_rows {r s k : ℕ} (M : Fin r → Fin s → Fin k) (j : Fin s) (ℓ : Fin k) :
    colCount M j ℓ ≤ r := by
  rw [colCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin r)

end ArrayCounts

section EquitableRectangles

/-- An `r × s` array `M` on `Fin k` is an **equitable `ρ`-Latin rectangle** of order `n > 0`
when every row and column has at most `⌈ρ ℓ / n⌉` copies of `ℓ`, the total count of `ℓ` is at
most `ρ ℓ`, complete rows (`s = n`) contain at least `⌊ρ ℓ / n⌋` copies of `ℓ`, complete columns
(`r = n`) contain at least `⌊ρ ℓ / n⌋` copies of `ℓ`, and when `r = n ∧ s = n` every symbol
appears `ρ ℓ` times in total. (This repairs the swapped `r = n` / `s = n` indices in lines 121-122
of `arXiv_Embedding_Equitable_Rectangles.tex`.) -/
def IsEquitableRhoLatinRect {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ)
    (M : Fin r → Fin s → Fin k) : Prop :=
  0 < n ∧
  (∀ i : Fin r, ∀ ℓ : Fin k, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) ∧
  (∀ j : Fin s, ∀ ℓ : Fin k, (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) ∧
  (∀ ℓ : Fin k, totalCount M ℓ ≤ ρ ℓ) ∧
  (s = n → ∀ i : Fin r, ∀ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ (rowCount M i ℓ : ℤ)) ∧
  (r = n → ∀ j : Fin s, ∀ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ (colCount M j ℓ : ℤ)) ∧
  (r = n → s = n → ∀ ℓ : Fin k, totalCount M ℓ = ρ ℓ)

lemma isEquitableRhoLatinRect_def {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ)
    (M : Fin r → Fin s → Fin k) :
    IsEquitableRhoLatinRect n ρ M =
      (0 < n ∧
       (∀ i : Fin r, ∀ ℓ : Fin k, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) ∧
       (∀ j : Fin s, ∀ ℓ : Fin k, (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) ∧
       (∀ ℓ : Fin k, totalCount M ℓ ≤ ρ ℓ) ∧
       (s = n → ∀ i : Fin r, ∀ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ (rowCount M i ℓ : ℤ)) ∧
       (r = n → ∀ j : Fin s, ∀ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ (colCount M j ℓ : ℤ)) ∧
       (r = n → s = n → ∀ ℓ : Fin k, totalCount M ℓ = ρ ℓ)) := (rfl)

@[simp, grind =]
lemma isEquitableRhoLatinRect_iff {r s k : ℕ} {n : ℕ} {ρ : Fin k → ℕ}
    {M : Fin r → Fin s → Fin k} :
    IsEquitableRhoLatinRect n ρ M ↔
      0 < n ∧
      (∀ i : Fin r, ∀ ℓ : Fin k, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) ∧
      (∀ j : Fin s, ∀ ℓ : Fin k, (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) ∧
      (∀ ℓ : Fin k, totalCount M ℓ ≤ ρ ℓ) ∧
      (s = n → ∀ i : Fin r, ∀ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ (rowCount M i ℓ : ℤ)) ∧
      (r = n → ∀ j : Fin s, ∀ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ (colCount M j ℓ : ℤ)) ∧
      (r = n → s = n → ∀ ℓ : Fin k, totalCount M ℓ = ρ ℓ) := Iff.rfl

/-- Literal reading of lines 118-123 of `arXiv_Embedding_Equitable_Rectangles.tex` where the row
lower bound is guarded by `r = n` and the column lower bound by `s = n`; used solely to document
and refute the literal Corollaries 1.4 and 3.2 discrepancy in `Errata.lean`. -/
def IsEquitableRhoLatinRectLiteral {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ)
    (M : Fin r → Fin s → Fin k) : Prop :=
  0 < n ∧
  (∀ i : Fin r, ∀ ℓ : Fin k, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) ∧
  (∀ j : Fin s, ∀ ℓ : Fin k, (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) ∧
  (∀ ℓ : Fin k, totalCount M ℓ ≤ ρ ℓ) ∧
  (r = n → ∀ i : Fin r, ∀ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ (rowCount M i ℓ : ℤ)) ∧
  (s = n → ∀ j : Fin s, ∀ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ (colCount M j ℓ : ℤ)) ∧
  (r = n → s = n → ∀ ℓ : Fin k, totalCount M ℓ = ρ ℓ)

lemma isEquitableRhoLatinRectLiteral_def {r s k : ℕ} (n : ℕ) (ρ : Fin k → ℕ)
    (M : Fin r → Fin s → Fin k) :
    IsEquitableRhoLatinRectLiteral n ρ M =
      (0 < n ∧
       (∀ i : Fin r, ∀ ℓ : Fin k, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) ∧
       (∀ j : Fin s, ∀ ℓ : Fin k, (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) ∧
       (∀ ℓ : Fin k, totalCount M ℓ ≤ ρ ℓ) ∧
       (r = n → ∀ i : Fin r, ∀ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ (rowCount M i ℓ : ℤ)) ∧
       (s = n → ∀ j : Fin s, ∀ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ (colCount M j ℓ : ℤ)) ∧
       (r = n → s = n → ∀ ℓ : Fin k, totalCount M ℓ = ρ ℓ)) := (rfl)

@[simp, grind =]
lemma isEquitableRhoLatinRectLiteral_iff {r s k : ℕ} {n : ℕ} {ρ : Fin k → ℕ}
    {M : Fin r → Fin s → Fin k} :
    IsEquitableRhoLatinRectLiteral n ρ M ↔
      0 < n ∧
      (∀ i : Fin r, ∀ ℓ : Fin k, (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) ∧
      (∀ j : Fin s, ∀ ℓ : Fin k, (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉) ∧
      (∀ ℓ : Fin k, totalCount M ℓ ≤ ρ ℓ) ∧
      (r = n → ∀ i : Fin r, ∀ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ (rowCount M i ℓ : ℤ)) ∧
      (s = n → ∀ j : Fin s, ∀ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / n⌋ ≤ (colCount M j ℓ : ℤ)) ∧
      (r = n → s = n → ∀ ℓ : Fin k, totalCount M ℓ = ρ ℓ) := Iff.rfl

/-- An `n × n` array `N` on `Fin k` is an **equitable `ρ`-Latin square** of order `n > 0` when
every row and column count of `ℓ` is nearly equal (`FloorRing.ApproxEq`) to `(ρ ℓ : ℚ) / n` and
each symbol `ℓ` appears `ρ ℓ` times in total. -/
def IsEquitableRhoLatinSquare {k : ℕ} (n : ℕ) (ρ : Fin k → ℕ)
    (N : Fin n → Fin n → Fin k) : Prop :=
  0 < n ∧
  (∀ i : Fin n, ∀ ℓ : Fin k, FloorRing.ApproxEq (rowCount N i ℓ : ℚ) ((ρ ℓ : ℚ) / n)) ∧
  (∀ j : Fin n, ∀ ℓ : Fin k, FloorRing.ApproxEq (colCount N j ℓ : ℚ) ((ρ ℓ : ℚ) / n)) ∧
  (∀ ℓ : Fin k, totalCount N ℓ = ρ ℓ)

lemma isEquitableRhoLatinSquare_def {k : ℕ} (n : ℕ) (ρ : Fin k → ℕ)
    (N : Fin n → Fin n → Fin k) :
    IsEquitableRhoLatinSquare n ρ N =
      (0 < n ∧
       (∀ i : Fin n, ∀ ℓ : Fin k, FloorRing.ApproxEq (rowCount N i ℓ : ℚ) ((ρ ℓ : ℚ) / n)) ∧
       (∀ j : Fin n, ∀ ℓ : Fin k, FloorRing.ApproxEq (colCount N j ℓ : ℚ) ((ρ ℓ : ℚ) / n)) ∧
       (∀ ℓ : Fin k, totalCount N ℓ = ρ ℓ)) := (rfl)

@[simp, grind =]
lemma isEquitableRhoLatinSquare_iff {k : ℕ} {n : ℕ} {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} :
    IsEquitableRhoLatinSquare n ρ N ↔
      0 < n ∧
      (∀ i : Fin n, ∀ ℓ : Fin k, FloorRing.ApproxEq (rowCount N i ℓ : ℚ) ((ρ ℓ : ℚ) / n)) ∧
      (∀ j : Fin n, ∀ ℓ : Fin k, FloorRing.ApproxEq (colCount N j ℓ : ℚ) ((ρ ℓ : ℚ) / n)) ∧
      (∀ ℓ : Fin k, totalCount N ℓ = ρ ℓ) := Iff.rfl

theorem isEquitableRhoLatinSquare_iff_rect {k : ℕ} {n : ℕ} {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} :
    IsEquitableRhoLatinSquare n ρ N ↔ IsEquitableRhoLatinRect n ρ N := by
  rw [isEquitableRhoLatinSquare_iff, isEquitableRhoLatinRect_iff]
  constructor
  · rintro ⟨hn, hrow, hcol, htot⟩
    refine ⟨hn, ?_, ?_, fun ℓ ↦ (htot ℓ).le, ?_, ?_, fun _ _ ↦ htot⟩
    · exact fun i ℓ ↦ ((approxEq_nat_rat_div_iff _ _ _).mp (hrow i ℓ)).2
    · exact fun j ℓ ↦ ((approxEq_nat_rat_div_iff _ _ _).mp (hcol j ℓ)).2
    · exact fun _ i ℓ ↦ ((approxEq_nat_rat_div_iff _ _ _).mp (hrow i ℓ)).1
    · exact fun _ j ℓ ↦ ((approxEq_nat_rat_div_iff _ _ _).mp (hcol j ℓ)).1
  · rintro ⟨hn, hru, hcu, _, hrl, hcl, htot⟩
    refine ⟨hn, ?_, ?_, htot rfl rfl⟩
    · exact fun i ℓ ↦ (approxEq_nat_rat_div_iff _ _ _).mpr ⟨hrl rfl i ℓ, hru i ℓ⟩
    · exact fun j ℓ ↦ (approxEq_nat_rat_div_iff _ _ _).mpr ⟨hcl rfl j ℓ, hcu j ℓ⟩

theorem isEquitableRhoLatinSquare_iff_rectLiteral {k : ℕ} {n : ℕ} {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} :
    IsEquitableRhoLatinSquare n ρ N ↔ IsEquitableRhoLatinRectLiteral n ρ N := by
  rw [isEquitableRhoLatinSquare_iff, isEquitableRhoLatinRectLiteral_iff]
  constructor
  · rintro ⟨hn, hrow, hcol, htot⟩
    refine ⟨hn, ?_, ?_, fun ℓ ↦ (htot ℓ).le, ?_, ?_, fun _ _ ↦ htot⟩
    · exact fun i ℓ ↦ ((approxEq_nat_rat_div_iff _ _ _).mp (hrow i ℓ)).2
    · exact fun j ℓ ↦ ((approxEq_nat_rat_div_iff _ _ _).mp (hcol j ℓ)).2
    · exact fun _ i ℓ ↦ ((approxEq_nat_rat_div_iff _ _ _).mp (hrow i ℓ)).1
    · exact fun _ j ℓ ↦ ((approxEq_nat_rat_div_iff _ _ _).mp (hcol j ℓ)).1
  · rintro ⟨hn, hru, hcu, _, hrl, hcl, htot⟩
    refine ⟨hn, ?_, ?_, htot rfl rfl⟩
    · exact fun i ℓ ↦ (approxEq_nat_rat_div_iff _ _ _).mpr ⟨hrl rfl i ℓ, hru i ℓ⟩
    · exact fun j ℓ ↦ (approxEq_nat_rat_div_iff _ _ _).mpr ⟨hcl rfl j ℓ, hcu j ℓ⟩

theorem isEquitableRhoLatinRect_iff_nat {r s k : ℕ} {n : ℕ} (hn : 0 < n)
    {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k} :
    IsEquitableRhoLatinRect n ρ M ↔
      (∀ i : Fin r, ∀ ℓ : Fin k, rowCount M i ℓ ≤ (ρ ℓ + n - 1) / n) ∧
      (∀ j : Fin s, ∀ ℓ : Fin k, colCount M j ℓ ≤ (ρ ℓ + n - 1) / n) ∧
      (∀ ℓ : Fin k, totalCount M ℓ ≤ ρ ℓ) ∧
      (s = n → ∀ i : Fin r, ∀ ℓ : Fin k, ρ ℓ / n ≤ rowCount M i ℓ) ∧
      (r = n → ∀ j : Fin s, ∀ ℓ : Fin k, ρ ℓ / n ≤ colCount M j ℓ) ∧
      (r = n → s = n → ∀ ℓ : Fin k, totalCount M ℓ = ρ ℓ) := by
  rw [isEquitableRhoLatinRect_iff]
  simp_rw [floor_rat_div_eq_nat_div hn, ceil_rat_div_eq_nat_div hn, Int.ofNat_le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn, h⟩⟩

theorem isEquitableRhoLatinRectLiteral_iff_nat {r s k : ℕ} {n : ℕ} (hn : 0 < n)
    {ρ : Fin k → ℕ} {M : Fin r → Fin s → Fin k} :
    IsEquitableRhoLatinRectLiteral n ρ M ↔
      (∀ i : Fin r, ∀ ℓ : Fin k, rowCount M i ℓ ≤ (ρ ℓ + n - 1) / n) ∧
      (∀ j : Fin s, ∀ ℓ : Fin k, colCount M j ℓ ≤ (ρ ℓ + n - 1) / n) ∧
      (∀ ℓ : Fin k, totalCount M ℓ ≤ ρ ℓ) ∧
      (r = n → ∀ i : Fin r, ∀ ℓ : Fin k, ρ ℓ / n ≤ rowCount M i ℓ) ∧
      (s = n → ∀ j : Fin s, ∀ ℓ : Fin k, ρ ℓ / n ≤ colCount M j ℓ) ∧
      (r = n → s = n → ∀ ℓ : Fin k, totalCount M ℓ = ρ ℓ) := by
  rw [isEquitableRhoLatinRectLiteral_iff]
  simp_rw [floor_rat_div_eq_nat_div hn, ceil_rat_div_eq_nat_div hn, Int.ofNat_le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn, h⟩⟩

theorem isEquitableRhoLatinSquare_iff_nat {k : ℕ} {n : ℕ} (hn : 0 < n)
    {ρ : Fin k → ℕ} {N : Fin n → Fin n → Fin k} :
    IsEquitableRhoLatinSquare n ρ N ↔
      (∀ i : Fin n, ∀ ℓ : Fin k, ρ ℓ / n ≤ rowCount N i ℓ ∧ rowCount N i ℓ ≤ (ρ ℓ + n - 1) / n) ∧
      (∀ j : Fin n, ∀ ℓ : Fin k, ρ ℓ / n ≤ colCount N j ℓ ∧ colCount N j ℓ ≤ (ρ ℓ + n - 1) / n) ∧
      (∀ ℓ : Fin k, totalCount N ℓ = ρ ℓ) := by
  rw [isEquitableRhoLatinSquare_iff]
  simp_rw [approxEq_nat_rat_div_iff, floor_rat_div_eq_nat_div hn, ceil_rat_div_eq_nat_div hn,
    Int.ofNat_le]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn, h⟩⟩

/-- An `n × n` array `N` extends an `r × s` array `M` when its top-left `r × s` subarray coincides
with `M`. -/
def ExtendsRect {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n) (M : Fin r → Fin s → Fin k)
    (N : Fin n → Fin n → Fin k) : Prop :=
  ∀ (i : Fin r) (j : Fin s), N (Fin.castLE hr i) (Fin.castLE hs j) = M i j

lemma extendsRect_def {r s n k : ℕ} (hr : r ≤ n) (hs : s ≤ n) (M : Fin r → Fin s → Fin k)
    (N : Fin n → Fin n → Fin k) :
    ExtendsRect hr hs M N =
      ∀ (i : Fin r) (j : Fin s), N (Fin.castLE hr i) (Fin.castLE hs j) = M i j := (rfl)

@[simp, grind =]
lemma extendsRect_iff {r s n k : ℕ} {hr : r ≤ n} {hs : s ≤ n} {M : Fin r → Fin s → Fin k}
    {N : Fin n → Fin n → Fin k} :
    ExtendsRect hr hs M N ↔
      ∀ (i : Fin r) (j : Fin s), N (Fin.castLE hr i) (Fin.castLE hs j) = M i j := Iff.rfl

private lemma injective_row_iff_rowCount_le_one {r s k : ℕ} (M : Fin r → Fin s → Fin k)
    (i : Fin r) : Function.Injective (M i) ↔ ∀ ℓ : Fin k, rowCount M i ℓ ≤ 1 := by
  simp_rw [rowCount_def, Finset.card_le_one, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hinj ℓ j₁ hj₁ j₂ hj₂
    exact hinj (hj₁.trans hj₂.symm)
  · intro h j₁ j₂ heq
    exact h (M i j₁) j₁ rfl j₂ heq.symm

private lemma injective_col_iff_colCount_le_one {r s k : ℕ} (M : Fin r → Fin s → Fin k)
    (j : Fin s) : Function.Injective (fun i ↦ M i j) ↔ ∀ ℓ : Fin k, colCount M j ℓ ≤ 1 := by
  simp_rw [colCount_def, Finset.card_le_one, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hinj ℓ i₁ hi₁ i₂ hi₂
    exact hinj (hi₁.trans hi₂.symm)
  · intro h i₁ i₂ heq
    exact h (M i₁ j) i₁ rfl i₂ heq.symm

/-- When `k = n` and `ρ = fun _ ↦ n`, `IsEquitableRhoLatinRect` recovers the classical notion
`IsLatinRectangle` (`arXiv_Embedding_Equitable_Rectangles.tex:127-128`). -/
theorem isEquitableRhoLatinRect_iff_isLatinRectangle {r s n : ℕ} (hn : 0 < n)
    (hr : r ≤ n) (hs : s ≤ n) (M : Fin r → Fin s → Fin n) :
    IsEquitableRhoLatinRect n (fun _ : Fin n ↦ n) M ↔ IsLatinRectangle M := by
  rw [isEquitableRhoLatinRect_iff_nat hn, isLatinRectangle_iff]
  have hdiv : n / n = 1 := Nat.div_self hn
  have hceil : (n + n - 1) / n = 1 := by
    rw [show n + n - 1 = n * 1 + (n - 1) by omega, Nat.mul_add_div hn,
      Nat.div_eq_of_lt (by omega)]
  simp_rw [hdiv, hceil]
  constructor
  · rintro ⟨hrow, hcol, _⟩
    exact ⟨fun i ↦ (injective_row_iff_rowCount_le_one M i).mpr (hrow i),
      fun j ↦ (injective_col_iff_colCount_le_one M j).mpr (hcol j)⟩
  · rintro ⟨hrow, hcol⟩
    have hrc : ∀ i ℓ, rowCount M i ℓ ≤ 1 := fun i ↦
      (injective_row_iff_rowCount_le_one M i).mp (hrow i)
    have hcc : ∀ j ℓ, colCount M j ℓ ≤ 1 := fun j ↦
      (injective_col_iff_colCount_le_one M j).mp (hcol j)
    refine ⟨hrc, hcc, fun ℓ ↦ ?_, fun hsn i ℓ ↦ ?_, fun hrn j ℓ ↦ ?_, fun hrn hsn ℓ ↦ ?_⟩
    · calc
        totalCount M ℓ = ∑ i : Fin r, rowCount M i ℓ := totalCount_eq_sum_rowCount M ℓ
        _ ≤ ∑ _ : Fin r, 1 := Finset.sum_le_sum fun i _ ↦ hrc i ℓ
        _ = r := by simp
        _ ≤ n := hr
    · subst s
      have hsum : ∑ ℓ' : Fin n, rowCount M i ℓ' = ∑ _ : Fin n, 1 := by
        rw [sum_rowCount_eq]; simp
      exact (Finset.sum_eq_sum_iff_of_le (fun ℓ' _ ↦ hrc i ℓ') |>.mp hsum ℓ (Finset.mem_univ _)).ge
    · subst r
      have hsum : ∑ ℓ' : Fin n, colCount M j ℓ' = ∑ _ : Fin n, 1 := by
        rw [sum_colCount_eq]; simp
      exact (Finset.sum_eq_sum_iff_of_le (fun ℓ' _ ↦ hcc j ℓ') |>.mp hsum ℓ (Finset.mem_univ _)).ge
    · subst r; subst s
      calc
        totalCount M ℓ = ∑ i : Fin n, rowCount M i ℓ := totalCount_eq_sum_rowCount M ℓ
        _ = ∑ _ : Fin n, 1 := Finset.sum_congr rfl fun i _ ↦ by
          have hsum : ∑ ℓ' : Fin n, rowCount M i ℓ' = ∑ _ : Fin n, 1 := by
            rw [sum_rowCount_eq]; simp
          exact Finset.sum_eq_sum_iff_of_le (fun ℓ' _ ↦ hrc i ℓ') |>.mp hsum ℓ (Finset.mem_univ _)
        _ = n := by simp

/-- When `k = n` and `ρ = fun _ ↦ n`, `IsEquitableRhoLatinSquare` recovers `IsLatinSquare`. -/
theorem isEquitableRhoLatinSquare_iff_isLatinSquare {n : ℕ} (hn : 0 < n)
    (N : Fin n → Fin n → Fin n) :
    IsEquitableRhoLatinSquare n (fun _ : Fin n ↦ n) N ↔ IsLatinSquare N := by
  rw [isEquitableRhoLatinSquare_iff_rect,
    isEquitableRhoLatinRect_iff_isLatinRectangle hn le_rfl le_rfl,
    isLatinSquare_iff, isLatinRectangle_iff]
  simp [Finite.injective_iff_bijective]

/-- An **equitable `ρ`-quasigroup** `(Q, S, op)`
(`arXiv_Embedding_Equitable_Rectangles.tex:140-152`) consists of `op : Q → Q → S` on a nonempty
finite `Q` where each `b : S` satisfies `|{(x, y) | op x y = b}| = ρ b`, and each row/column
equation `op a y = b` and `op x a = b` has `⌊ρ b / |Q|⌋` or `⌈ρ b / |Q|⌉` solutions. -/
def IsEquitableRhoQuasigroup {Q : Type*} {S : Type*} [Fintype Q]
    [DecidableEq S] (ρ : S → ℕ) (op : Q → Q → S) : Prop :=
  0 < Fintype.card Q ∧
  (∀ b : S, ((Finset.univ : Finset (Q × Q)).filter fun p ↦ op p.1 p.2 = b).card = ρ b) ∧
  (∀ a : Q, ∀ b : S,
    FloorRing.ApproxEq (((Finset.univ.filter fun y : Q ↦ op a y = b).card : ℚ))
      ((ρ b : ℚ) / Fintype.card Q)) ∧
  (∀ a : Q, ∀ b : S,
    FloorRing.ApproxEq (((Finset.univ.filter fun x : Q ↦ op x a = b).card : ℚ))
      ((ρ b : ℚ) / Fintype.card Q))

lemma isEquitableRhoQuasigroup_def {Q : Type*} {S : Type*} [Fintype Q]
    [DecidableEq S] (ρ : S → ℕ) (op : Q → Q → S) :
    IsEquitableRhoQuasigroup ρ op =
      (0 < Fintype.card Q ∧
       (∀ b : S, ((Finset.univ : Finset (Q × Q)).filter fun p ↦ op p.1 p.2 = b).card = ρ b) ∧
       (∀ a : Q, ∀ b : S,
         FloorRing.ApproxEq (((Finset.univ.filter fun y : Q ↦ op a y = b).card : ℚ))
           ((ρ b : ℚ) / Fintype.card Q)) ∧
       (∀ a : Q, ∀ b : S,
         FloorRing.ApproxEq (((Finset.univ.filter fun x : Q ↦ op x a = b).card : ℚ))
           ((ρ b : ℚ) / Fintype.card Q))) := (rfl)

@[simp, grind =]
lemma isEquitableRhoQuasigroup_iff {Q : Type*} {S : Type*} [Fintype Q]
    [DecidableEq S] {ρ : S → ℕ} {op : Q → Q → S} :
    IsEquitableRhoQuasigroup ρ op ↔
      0 < Fintype.card Q ∧
      (∀ b : S, ((Finset.univ : Finset (Q × Q)).filter fun p ↦ op p.1 p.2 = b).card = ρ b) ∧
      (∀ a : Q, ∀ b : S,
        FloorRing.ApproxEq (((Finset.univ.filter fun y : Q ↦ op a y = b).card : ℚ))
          ((ρ b : ℚ) / Fintype.card Q)) ∧
      (∀ a : Q, ∀ b : S,
        FloorRing.ApproxEq (((Finset.univ.filter fun x : Q ↦ op x a = b).card : ℚ))
          ((ρ b : ℚ) / Fintype.card Q)) := Iff.rfl

/-- An `n × n` array `N` is an equitable `ρ`-Latin square iff `(Fin n, Fin k, N)` is an equitable
`ρ`-quasigroup. -/
theorem isEquitableRhoLatinSquare_iff_quasigroup {n k : ℕ} {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} :
    IsEquitableRhoLatinSquare n ρ N ↔ IsEquitableRhoQuasigroup ρ N := by
  rw [isEquitableRhoLatinSquare_iff, isEquitableRhoQuasigroup_iff, Fintype.card_fin]
  simp only [rowCount_def, colCount_def, totalCount_def]
  tauto

theorem IsEquitableRhoLatinRect.n_pos {r s k n : ℕ} {ρ : Fin k → ℕ}
    {M : Fin r → Fin s → Fin k} (h : IsEquitableRhoLatinRect n ρ M) : 0 < n := h.1

theorem IsEquitableRhoLatinRect.rowCount_le_ceil {r s k n : ℕ} {ρ : Fin k → ℕ}
    {M : Fin r → Fin s → Fin k} (h : IsEquitableRhoLatinRect n ρ M)
    (i : Fin r) (ℓ : Fin k) : (rowCount M i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉ := h.2.1 i ℓ

theorem IsEquitableRhoLatinRect.colCount_le_ceil {r s k n : ℕ} {ρ : Fin k → ℕ}
    {M : Fin r → Fin s → Fin k} (h : IsEquitableRhoLatinRect n ρ M)
    (j : Fin s) (ℓ : Fin k) : (colCount M j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉ := h.2.2.1 j ℓ

theorem IsEquitableRhoLatinRect.totalCount_le {r s k n : ℕ} {ρ : Fin k → ℕ}
    {M : Fin r → Fin s → Fin k} (h : IsEquitableRhoLatinRect n ρ M)
    (ℓ : Fin k) : totalCount M ℓ ≤ ρ ℓ := h.2.2.2.1 ℓ

theorem IsEquitableRhoLatinRect.floor_le_rowCount {r k n : ℕ} {ρ : Fin k → ℕ}
    {M : Fin r → Fin n → Fin k} (h : IsEquitableRhoLatinRect n ρ M)
    (i : Fin r) (ℓ : Fin k) : ⌊(ρ ℓ : ℚ) / n⌋ ≤ (rowCount M i ℓ : ℤ) := h.2.2.2.2.1 rfl i ℓ

theorem IsEquitableRhoLatinRect.floor_le_colCount {s k n : ℕ} {ρ : Fin k → ℕ}
    {M : Fin n → Fin s → Fin k} (h : IsEquitableRhoLatinRect n ρ M)
    (j : Fin s) (ℓ : Fin k) : ⌊(ρ ℓ : ℚ) / n⌋ ≤ (colCount M j ℓ : ℤ) := h.2.2.2.2.2.1 rfl j ℓ

theorem IsEquitableRhoLatinSquare.n_pos {k n : ℕ} {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} (h : IsEquitableRhoLatinSquare n ρ N) : 0 < n := h.1

theorem IsEquitableRhoLatinSquare.rowCount_approx {k n : ℕ} {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} (h : IsEquitableRhoLatinSquare n ρ N)
    (i : Fin n) (ℓ : Fin k) :
    FloorRing.ApproxEq (rowCount N i ℓ : ℚ) ((ρ ℓ : ℚ) / n) := h.2.1 i ℓ

theorem IsEquitableRhoLatinSquare.colCount_approx {k n : ℕ} {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} (h : IsEquitableRhoLatinSquare n ρ N)
    (j : Fin n) (ℓ : Fin k) :
    FloorRing.ApproxEq (colCount N j ℓ : ℚ) ((ρ ℓ : ℚ) / n) := h.2.2.1 j ℓ

theorem IsEquitableRhoLatinSquare.totalCount_eq {k n : ℕ} {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} (h : IsEquitableRhoLatinSquare n ρ N)
    (ℓ : Fin k) : totalCount N ℓ = ρ ℓ := h.2.2.2 ℓ

theorem IsEquitableRhoLatinSquare.floor_le_rowCount {k n : ℕ} {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} (h : IsEquitableRhoLatinSquare n ρ N)
    (i : Fin n) (ℓ : Fin k) : ⌊(ρ ℓ : ℚ) / n⌋ ≤ (rowCount N i ℓ : ℤ) :=
  ((approxEq_nat_rat_div_iff _ _ _).mp (h.rowCount_approx i ℓ)).1

theorem IsEquitableRhoLatinSquare.rowCount_le_ceil {k n : ℕ} {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} (h : IsEquitableRhoLatinSquare n ρ N)
    (i : Fin n) (ℓ : Fin k) : (rowCount N i ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉ :=
  ((approxEq_nat_rat_div_iff _ _ _).mp (h.rowCount_approx i ℓ)).2

theorem IsEquitableRhoLatinSquare.floor_le_colCount {k n : ℕ} {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} (h : IsEquitableRhoLatinSquare n ρ N)
    (j : Fin n) (ℓ : Fin k) : ⌊(ρ ℓ : ℚ) / n⌋ ≤ (colCount N j ℓ : ℤ) :=
  ((approxEq_nat_rat_div_iff _ _ _).mp (h.colCount_approx j ℓ)).1

theorem IsEquitableRhoLatinSquare.colCount_le_ceil {k n : ℕ} {ρ : Fin k → ℕ}
    {N : Fin n → Fin n → Fin k} (h : IsEquitableRhoLatinSquare n ρ N)
    (j : Fin n) (ℓ : Fin k) : (colCount N j ℓ : ℤ) ≤ ⌈(ρ ℓ : ℚ) / n⌉ :=
  ((approxEq_nat_rat_div_iff _ _ _).mp (h.colCount_approx j ℓ)).2

end EquitableRectangles

end Papers.arxiv_2606_26335
