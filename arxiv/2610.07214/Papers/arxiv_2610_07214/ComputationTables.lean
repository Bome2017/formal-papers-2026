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

public import Papers.arxiv_2610_07214.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Complete Failures Below $10^8$ for Primes $p \equiv 7 \pmod{36}$

This module records and verifies the eleven complete-failure primes $p < 10^8$ with
$p \equiv 7 \pmod{36}$ (`arXiv:2610.07214`), together with their reduced coordinates
$x = (p - 1)/6$, obstructing prime squares, and squarefreeness of $p - 32$.

Every declaration in this module is proved in Lean with standard axioms (zero `megatheorem`,
zero `sorry`, zero custom axioms, zero `native_decide`).

## Main declarations

- `completeFailuresBelow10Pow8List`, `completeFailuresBelow10Pow8List_def`,
  `completeFailuresBelow10Pow8`, `completeFailuresBelow10Pow8_def`,
  `card_completeFailuresBelow10Pow8`.
- `IsTable2FailureRow`, `isTable2FailureRow_def`, `isTable2FailureRow_iff`,
  `IsTable2FailureRow.isOnePowerSquarefree`, `IsTable2FailureRow.not_squarefree_sub_sixteen`.
- `table2Rows`, `table2Rows_def`, `table2Rows_verified`, `table2Rows_min_q_eq_five`,
  `mem_completeFailuresBelow10Pow8_exists_row`, `six_mul_idx_of_prime_sq_le`, and the eleven
  individual row verification theorems `table2_row_*`.

## Source correspondence

- `Harman-Paquin-arXiv.tex`, Section 5:
  - `\label{tab:failures}`: `completeFailuresBelow10Pow8List`, `completeFailuresBelow10Pow8`,
    `card_completeFailuresBelow10Pow8`, `IsTable2FailureRow`, `table2Rows`,
    `table2Rows_verified`, and the eleven row verification theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07214

/-- The list of all eleven complete failures `p < 10 ^ 8` in increasing order. -/
def completeFailuresBelow10Pow8List : List ℕ :=
  [4851151, 14627383, 17026927, 19883527, 50671051, 63716551,
   64734883, 72319651, 95075683, 96041527, 98555227]

/-- Definitional equality for `completeFailuresBelow10Pow8List`. -/
theorem completeFailuresBelow10Pow8List_def :
    completeFailuresBelow10Pow8List =
      [4851151, 14627383, 17026927, 19883527, 50671051, 63716551,
       64734883, 72319651, 95075683, 96041527, 98555227] :=
  rfl

/-- The finite set of all eleven complete failures `p < 10 ^ 8`. -/
def completeFailuresBelow10Pow8 : Finset ℕ :=
  completeFailuresBelow10Pow8List.toFinset

/-- Definitional equality for `completeFailuresBelow10Pow8`. -/
theorem completeFailuresBelow10Pow8_def :
    completeFailuresBelow10Pow8 = completeFailuresBelow10Pow8List.toFinset :=
  rfl

/-- There are exactly eleven complete failures below `10 ^ 8`. -/
theorem card_completeFailuresBelow10Pow8 :
    completeFailuresBelow10Pow8.card = 11 := by
  decide

/-- Verification predicate for a complete-failure entry `(p, x, q₁, q₂, q₃, q₄)` below `10 ^ 8`:
`p` is prime with `p ≡ 7 [MOD 36]`, `x = xCoord p`, `q₁, q₂, q₃, q₄ ≥ 5` are distinct primes
whose squares divide `x`, `6 * x - 1`, `2 * x - 1`, and `6 * x - 7` respectively, `p` is a
complete failure, and `p - 32` is positive and squarefree. -/
def IsTable2FailureRow (p x q₁ q₂ q₃ q₄ : ℕ) : Prop :=
  p.Prime ∧ p ≡ 7 [MOD 36] ∧ x = xCoord p ∧
    q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₄.Prime ∧
    5 ≤ q₁ ∧ 5 ≤ q₂ ∧ 5 ≤ q₃ ∧ 5 ≤ q₄ ∧
    [q₁, q₂, q₃, q₄].Nodup ∧
    q₁ ^ 2 ∣ x ∧ q₂ ^ 2 ∣ 6 * x - 1 ∧ q₃ ^ 2 ∣ 2 * x - 1 ∧ q₄ ^ 2 ∣ 6 * x - 7 ∧
    IsCompleteFailure p ∧ 32 < p ∧ Squarefree (p - 32)

/-- Definitional equality for `IsTable2FailureRow`. -/
theorem isTable2FailureRow_def (p x q₁ q₂ q₃ q₄ : ℕ) :
    IsTable2FailureRow p x q₁ q₂ q₃ q₄ =
      (p.Prime ∧ p ≡ 7 [MOD 36] ∧ x = xCoord p ∧
        q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₄.Prime ∧
        5 ≤ q₁ ∧ 5 ≤ q₂ ∧ 5 ≤ q₃ ∧ 5 ≤ q₄ ∧
        [q₁, q₂, q₃, q₄].Nodup ∧
        q₁ ^ 2 ∣ x ∧ q₂ ^ 2 ∣ 6 * x - 1 ∧ q₃ ^ 2 ∣ 2 * x - 1 ∧ q₄ ^ 2 ∣ 6 * x - 7 ∧
        IsCompleteFailure p ∧ 32 < p ∧ Squarefree (p - 32)) :=
  rfl

/-- Unfolding equivalence for `IsTable2FailureRow`. -/
@[simp, grind =]
theorem isTable2FailureRow_iff {p x q₁ q₂ q₃ q₄ : ℕ} :
    IsTable2FailureRow p x q₁ q₂ q₃ q₄ ↔
      p.Prime ∧ p ≡ 7 [MOD 36] ∧ x = xCoord p ∧
        q₁.Prime ∧ q₂.Prime ∧ q₃.Prime ∧ q₄.Prime ∧
        5 ≤ q₁ ∧ 5 ≤ q₂ ∧ 5 ≤ q₃ ∧ 5 ≤ q₄ ∧
        [q₁, q₂, q₃, q₄].Nodup ∧
        q₁ ^ 2 ∣ x ∧ q₂ ^ 2 ∣ 6 * x - 1 ∧ q₃ ^ 2 ∣ 2 * x - 1 ∧ q₄ ^ 2 ∣ 6 * x - 7 ∧
        IsCompleteFailure p ∧ 32 < p ∧ Squarefree (p - 32) :=
  Iff.rfl

/-- Every verified complete-failure entry admits a one-power squarefree representation via
exponent `a = 5`. -/
theorem IsTable2FailureRow.isOnePowerSquarefree {p x q₁ q₂ q₃ q₄ : ℕ}
    (h : IsTable2FailureRow p x q₁ q₂ q₃ q₄) :
    Nat.IsOnePowerSquarefree p := by
  rw [isTable2FailureRow_iff] at h
  have hp32 : 2 ^ 5 < p := by omega
  have hsq : Squarefree (p - 2 ^ 5) := by simpa using h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact Nat.isOnePowerSquarefree_of_squarefree_sub hp32 hsq

/-- For every verified complete-failure entry, `p - 16` is not squarefree. -/
theorem IsTable2FailureRow.not_squarefree_sub_sixteen {p x q₁ q₂ q₃ q₄ : ℕ}
    (h : IsTable2FailureRow p x q₁ q₂ q₃ q₄) :
    ¬ Squarefree (p - 16) := by
  rw [isTable2FailureRow_iff] at h
  exact Papers.arxiv_2610_07214.not_squarefree_sub_sixteen h.2.1

private def treeAnd (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, idx => p idx
  | d + 1, idx => treeAnd p d idx && treeAnd p d (idx + (1 <<< d))

private lemma treeAnd_eq_true_iff (p : ℕ → Bool) (d idx : ℕ) :
    treeAnd p d idx = true ↔ ∀ i < 2 ^ d, p (idx + i) = true := by
  induction d generalizing idx with
  | zero =>
    simp [treeAnd]
  | succ d ih =>
    simp only [treeAnd, Bool.and_eq_true, ih, Nat.one_shiftLeft]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases lt_or_ge i (2 ^ d) with hi' | hi'
      · exact h1 i hi'
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi'
        rw [← Nat.add_assoc, Nat.add_right_comm idx j (2 ^ d)]
        exact h2 j (by rw [Nat.pow_succ, Nat.mul_two] at hi; omega)
    · intro h
      refine ⟨fun i hi ↦ h i (by rw [Nat.pow_succ, Nat.mul_two]; omega), fun i hi ↦ ?_⟩
      rw [Nat.add_assoc]
      exact h (2 ^ d + i) (by rw [Nat.pow_succ, Nat.mul_two]; omega)

/-- A prime `q` with `q * q ≤ n < 10 ^ 8` dividing a number `n` coprime to `6` has the form
`6 * d + 5` or `6 * d + 7` for some `d < 1666`. -/
theorem six_mul_idx_of_prime_sq_le {q n : ℕ} (hq : q.Prime) (hsq : q * q ≤ n)
    (hn : n < 10 ^ 8) (hn2 : ¬ 2 ∣ n) (hn3 : ¬ 3 ∣ n) (hdvd : q ∣ n) :
    ∃ d < 1666, q = 6 * d + 5 ∨ q = 6 * d + 7 := by
  have hq2 : q ≠ 2 := by intro h; rw [h] at hdvd; exact hn2 hdvd
  have hq3 : q ≠ 3 := by intro h; rw [h] at hdvd; exact hn3 hdvd
  have hq4 : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
  have hq_ge : 5 ≤ q := by have := hq.two_le; omega
  have hq_lt : q < 10000 := by
    by_contra hge
    rw [not_lt] at hge
    have hmul : 10000 * 10000 ≤ q * q := Nat.mul_le_mul hge hge
    omega
  have hdiv6 := Nat.div_add_mod q 6
  set r := q % 6
  have hr_lt : r < 6 := Nat.mod_lt q (by omega)
  have hr2 : r % 2 = 1 := by
    by_contra hne
    have h0 : r % 2 = 0 := by omega
    have hd2 : 2 ∣ q := ⟨3 * (q / 6) + r / 2, by omega⟩
    rcases hq.eq_one_or_self_of_dvd 2 hd2 with h1 | h2'
    · omega
    · exact hq2 h2'.symm
  have hr3 : r % 3 ≠ 0 := by
    intro h0
    have hd3 : 3 ∣ q := ⟨2 * (q / 6) + r / 3, by omega⟩
    rcases hq.eq_one_or_self_of_dvd 3 hd3 with h1 | h3'
    · omega
    · exact hq3 h3'.symm
  have hr15 : r = 1 ∨ r = 5 := by omega
  rcases hr15 with h1 | h5
  · exact ⟨q / 6 - 1, by omega, Or.inr (by omega)⟩
  · exact ⟨q / 6, by omega, Or.inl (by omega)⟩

private lemma prime_and_sub32_sf_of_tree {p : ℕ} (hp32 : 32 < p) (hp108 : p < 10 ^ 8)
    (hp36 : p % 36 = 7)
    (hcheck : treeAnd (fun d ↦
      if d < 1666 then
        let a := 6 * d + 5
        let b := 6 * d + 7
        ((p % a != 0) && (p % b != 0)) &&
        (((p - 32) % (a * a) != 0) && ((p - 32) % (b * b) != 0))
      else true) 11 0 = true) :
    p.Prime ∧ Squarefree (p - 32) := by
  rw [treeAnd_eq_true_iff] at hcheck
  refine ⟨?_, ?_⟩
  · by_contra hnp
    set k := p.minFac
    have hk_sq : k * k ≤ p := by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hnp
    obtain ⟨d, hd_lt, hd_eq⟩ := six_mul_idx_of_prime_sq_le (Nat.minFac_prime (by omega))
      hk_sq hp108 (by omega) (by omega) (Nat.minFac_dvd p)
    have hd_check := hcheck d (by omega)
    rw [zero_add, ite_eq_left (by omega)] at hd_check
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hd_check
    rcases hd_check with ⟨hpa, hpb, _, _⟩
    have hk_mod : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
    rcases hd_eq with hk_eq | hk_eq <;> rw [hk_eq] at hk_mod
    · exact hpa hk_mod
    · exact hpb hk_mod
  · rw [squarefree_iff_forall_prime_sq_not_dvd]
    intro q hq_prime hq_sq
    have hqq : q * q ∣ p - 32 := by simpa [sq] using hq_sq
    obtain ⟨d, hd_lt, hd_eq⟩ := six_mul_idx_of_prime_sq_le hq_prime (Nat.le_of_dvd (by omega) hqq)
      (by omega) (by omega) (by omega) (dvd_trans ⟨q, rfl⟩ hqq)
    have hd_check := hcheck d (by omega)
    rw [zero_add, ite_eq_left (by omega)] at hd_check
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at hd_check
    rcases hd_check with ⟨_, _, hqa, hqb⟩
    have hq_mod : (p - 32) % (q * q) = 0 := Nat.mod_eq_zero_of_dvd hqq
    rcases hd_eq with hq_eq | hq_eq <;> rw [hq_eq] at hq_mod
    · exact hqa hq_mod
    · exact hqb hq_mod

private lemma prime_small_of_tree {q : ℕ} (hq2 : 2 ≤ q) (hq1024 : q < 1024)
    (hcheck : treeAnd (fun k ↦ k * k > q || k < 2 || q % k != 0) 5 0 = true) :
    q.Prime := by
  rw [treeAnd_eq_true_iff] at hcheck
  by_contra hnp
  set k := q.minFac
  have hk2 : 2 ≤ k := (Nat.minFac_prime (by omega)).two_le
  have hk_sq : k * k ≤ q := by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hnp
  have hk_lt : k < 2 ^ 5 := by
    by_contra hge
    have h32 : 32 ≤ k := by simp only [not_lt, Nat.reducePow] at hge; exact hge
    have : 32 * 32 ≤ k * k := Nat.mul_le_mul h32 h32
    omega
  have hk_mod : q % k = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q)
  have h := hcheck k hk_lt
  simp only [zero_add, gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  omega

private lemma not_squarefree_of_five_le_sq_dvd {q m : ℕ} (hq5 : 5 ≤ q) (hdvd : q ^ 2 ∣ m) :
    ¬ Squarefree m := by
  intro hsq
  have hu : IsUnit q := hsq q (by simpa [sq] using hdvd)
  rw [Nat.isUnit_iff] at hu
  omega

private lemma isTable2FailureRow_of_checks {p x q₁ q₂ q₃ q₄ : ℕ}
    (hp_prime : p.Prime)
    (hp36 : p ≡ 7 [MOD 36])
    (hx_eq : x = xCoord p)
    (hq₁_prime : q₁.Prime) (hq₂_prime : q₂.Prime)
    (hq₃_prime : q₃.Prime) (hq₄_prime : q₄.Prime)
    (hq₁_5 : 5 ≤ q₁) (hq₂_5 : 5 ≤ q₂) (hq₃_5 : 5 ≤ q₃) (hq₄_5 : 5 ≤ q₄)
    (hnodup : [q₁, q₂, q₃, q₄].Nodup)
    (hdvd₁ : q₁ ^ 2 ∣ x) (hdvd₂ : q₂ ^ 2 ∣ 6 * x - 1)
    (hdvd₃ : q₃ ^ 2 ∣ 2 * x - 1) (hdvd₄ : q₄ ^ 2 ∣ 6 * x - 7)
    (hp32 : 32 < p) (hsq32 : Squarefree (p - 32)) :
    IsTable2FailureRow p x q₁ q₂ q₃ q₄ := by
  rw [isTable2FailureRow_iff]
  have hfail : IsCompleteFailure p := by
    rw [isCompleteFailure_iff_forms hp_prime hp36, ← hx_eq]
    exact ⟨not_squarefree_of_five_le_sq_dvd hq₁_5 hdvd₁,
      not_squarefree_of_five_le_sq_dvd hq₂_5 hdvd₂,
      not_squarefree_of_five_le_sq_dvd hq₃_5 hdvd₃,
      not_squarefree_of_five_le_sq_dvd hq₄_5 hdvd₄⟩
  exact ⟨hp_prime, hp36, hx_eq, hq₁_prime, hq₂_prime, hq₃_prime, hq₄_prime,
    hq₁_5, hq₂_5, hq₃_5, hq₄_5, hnodup, hdvd₁, hdvd₂, hdvd₃, hdvd₄,
    hfail, hp32, hsq32⟩

private def checkRowFast (p x q₁ q₂ q₃ q₄ : ℕ) : Bool :=
  (32 < p) && (p < 10 ^ 8) && (p % 36 == 7) && (x == (p - 1) / 6) &&
  (5 ≤ q₁) && (5 ≤ q₂) && (5 ≤ q₃) && (5 ≤ q₄) &&
  (q₁ < 1024) && (q₂ < 1024) && (q₃ < 1024) && (q₄ < 1024) &&
  (q₁ != q₂) && (q₁ != q₃) && (q₁ != q₄) && (q₂ != q₃) && (q₂ != q₄) && (q₃ != q₄) &&
  (x % (q₁ * q₁) == 0) && ((6 * x - 1) % (q₂ * q₂) == 0) &&
  ((2 * x - 1) % (q₃ * q₃) == 0) && ((6 * x - 7) % (q₄ * q₄) == 0) &&
  treeAnd (fun k ↦ k * k > q₁ || k < 2 || q₁ % k != 0) 5 0 &&
  treeAnd (fun k ↦ k * k > q₂ || k < 2 || q₂ % k != 0) 5 0 &&
  treeAnd (fun k ↦ k * k > q₃ || k < 2 || q₃ % k != 0) 5 0 &&
  treeAnd (fun k ↦ k * k > q₄ || k < 2 || q₄ % k != 0) 5 0 &&
  treeAnd (fun d ↦
    if d < 1666 then
      let a := 6 * d + 5
      let b := 6 * d + 7
      ((p % a != 0) && (p % b != 0)) &&
      (((p - 32) % (a * a) != 0) && ((p - 32) % (b * b) != 0))
    else true) 11 0

private lemma isTable2FailureRow_of_checkRowFast {p x q₁ q₂ q₃ q₄ : ℕ}
    (h : checkRowFast p x q₁ q₂ q₃ q₄ = true) :
    IsTable2FailureRow p x q₁ q₂ q₃ q₄ := by
  simp only [checkRowFast, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
    and_assoc] at h
  rcases h with ⟨hp32, hp108, hp36, hx, hq1_5, hq2_5, hq3_5, hq4_5, hq1_lt, hq2_lt, hq3_lt, hq4_lt,
    h12, h13, h14, h23, h24, h34, hd1, hd2, hd3, hd4, hq1_tree, hq2_tree, hq3_tree, hq4_tree,
    hp_tree⟩
  obtain ⟨hp_prime, hsq32⟩ := prime_and_sub32_sf_of_tree hp32 hp108 hp36 hp_tree
  have hnodup : [q₁, q₂, q₃, q₄].Nodup := by
    simp [List.nodup_cons, h12, h13, h14, h23, h24, h34]
  refine isTable2FailureRow_of_checks hp_prime hp36 (by rw [xCoord_def, hx])
    (prime_small_of_tree (by omega) hq1_lt hq1_tree)
    (prime_small_of_tree (by omega) hq2_lt hq2_tree)
    (prime_small_of_tree (by omega) hq3_lt hq3_tree)
    (prime_small_of_tree (by omega) hq4_lt hq4_tree)
    hq1_5 hq2_5 hq3_5 hq4_5 hnodup
    (by rw [sq]; exact Nat.dvd_of_mod_eq_zero hd1)
    (by rw [sq]; exact Nat.dvd_of_mod_eq_zero hd2)
    (by rw [sq]; exact Nat.dvd_of_mod_eq_zero hd3)
    (by rw [sq]; exact Nat.dvd_of_mod_eq_zero hd4)
    hp32 hsq32

/-- The eleven tuples `(p, x, q₁, q₂, q₃, q₄)` of complete failures below `10 ^ 8` together with
their reduced coordinates and obstructing primes. -/
def table2Rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(4851151, 808525, 5, 409, 7, 53),
   (14627383, 2437897, 7, 31, 23, 5),
   (17026927, 2837821, 19, 5, 23, 13),
   (19883527, 3313921, 13, 5, 23, 19),
   (50671051, 8445175, 5, 11, 7, 19),
   (63716551, 10619425, 5, 13, 53, 11),
   (64734883, 10789147, 31, 19, 11, 5),
   (72319651, 12053275, 5, 17, 109, 11),
   (95075683, 15845947, 13, 37, 41, 5),
   (96041527, 16006921, 149, 5, 19, 7),
   (98555227, 16425871, 11, 5, 13, 7)]

/-- Definitional equality for `table2Rows`. -/
theorem table2Rows_def :
    table2Rows =
      [(4851151, 808525, 5, 409, 7, 53),
       (14627383, 2437897, 7, 31, 23, 5),
       (17026927, 2837821, 19, 5, 23, 13),
       (19883527, 3313921, 13, 5, 23, 19),
       (50671051, 8445175, 5, 11, 7, 19),
       (63716551, 10619425, 5, 13, 53, 11),
       (64734883, 10789147, 31, 19, 11, 5),
       (72319651, 12053275, 5, 17, 109, 11),
       (95075683, 15845947, 13, 37, 41, 5),
       (96041527, 16006921, 149, 5, 19, 7),
       (98555227, 16425871, 11, 5, 13, 7)] :=
  rfl

private theorem table2Rows_all_check :
    table2Rows.all (fun r ↦ checkRowFast r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2) =
      true := by
  decide

/-- Every entry `(p, x, q₁, q₂, q₃, q₄)` in `table2Rows` satisfies `IsTable2FailureRow`. -/
theorem table2Rows_verified :
    ∀ r ∈ table2Rows,
      IsTable2FailureRow r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 := by
  intro r hr
  exact isTable2FailureRow_of_checkRowFast (List.all_eq_true.mp table2Rows_all_check r hr)

/-- Every entry `(p, x, q₁, q₂, q₃, q₄)` in `table2Rows` has minimum obstructing prime `5`. -/
theorem table2Rows_min_q_eq_five :
    ∀ r ∈ table2Rows, min (min r.2.2.1 r.2.2.2.1) (min r.2.2.2.2.1 r.2.2.2.2.2) = 5 := by
  decide

/-- Verification of the complete failure `p = 4851151`. -/
theorem table2_row_4851151 : IsTable2FailureRow 4851151 808525 5 409 7 53 :=
  table2Rows_verified (4851151, 808525, 5, 409, 7, 53) (by decide)

/-- Verification of the complete failure `p = 14627383`. -/
theorem table2_row_14627383 : IsTable2FailureRow 14627383 2437897 7 31 23 5 :=
  table2Rows_verified (14627383, 2437897, 7, 31, 23, 5) (by decide)

/-- Verification of the complete failure `p = 17026927`. -/
theorem table2_row_17026927 : IsTable2FailureRow 17026927 2837821 19 5 23 13 :=
  table2Rows_verified (17026927, 2837821, 19, 5, 23, 13) (by decide)

/-- Verification of the complete failure `p = 19883527`. -/
theorem table2_row_19883527 : IsTable2FailureRow 19883527 3313921 13 5 23 19 :=
  table2Rows_verified (19883527, 3313921, 13, 5, 23, 19) (by decide)

/-- Verification of the complete failure `p = 50671051`. -/
theorem table2_row_50671051 : IsTable2FailureRow 50671051 8445175 5 11 7 19 :=
  table2Rows_verified (50671051, 8445175, 5, 11, 7, 19) (by decide)

/-- Verification of the complete failure `p = 63716551`. -/
theorem table2_row_63716551 : IsTable2FailureRow 63716551 10619425 5 13 53 11 :=
  table2Rows_verified (63716551, 10619425, 5, 13, 53, 11) (by decide)

/-- Verification of the complete failure `p = 64734883`. -/
theorem table2_row_64734883 : IsTable2FailureRow 64734883 10789147 31 19 11 5 :=
  table2Rows_verified (64734883, 10789147, 31, 19, 11, 5) (by decide)

/-- Verification of the complete failure `p = 72319651`. -/
theorem table2_row_72319651 : IsTable2FailureRow 72319651 12053275 5 17 109 11 :=
  table2Rows_verified (72319651, 12053275, 5, 17, 109, 11) (by decide)

/-- Verification of the complete failure `p = 95075683`. -/
theorem table2_row_95075683 : IsTable2FailureRow 95075683 15845947 13 37 41 5 :=
  table2Rows_verified (95075683, 15845947, 13, 37, 41, 5) (by decide)

/-- Verification of the complete failure `p = 96041527`. -/
theorem table2_row_96041527 : IsTable2FailureRow 96041527 16006921 149 5 19 7 :=
  table2Rows_verified (96041527, 16006921, 149, 5, 19, 7) (by decide)

/-- Verification of the complete failure `p = 98555227`. -/
theorem table2_row_98555227 : IsTable2FailureRow 98555227 16425871 11 5 13 7 :=
  table2Rows_verified (98555227, 16425871, 11, 5, 13, 7) (by decide)

/-- Every element of `completeFailuresBelow10Pow8` is below `10 ^ 8` and corresponds to a verified
complete-failure row `(p, x, q₁, q₂, q₃, q₄)`. -/
theorem mem_completeFailuresBelow10Pow8_exists_row {p : ℕ}
    (hp : p ∈ completeFailuresBelow10Pow8) :
    p < 10 ^ 8 ∧ ∃ x q₁ q₂ q₃ q₄, IsTable2FailureRow p x q₁ q₂ q₃ q₄ := by
  rw [completeFailuresBelow10Pow8_def, List.mem_toFinset] at hp
  have hcheck :
      completeFailuresBelow10Pow8List.all
        (fun n ↦ n < 10 ^ 8 && table2Rows.any (fun r ↦ r.1 == n)) = true := by
    decide
  have h1 := List.all_eq_true.mp hcheck p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨hlt, r, hr_mem, rfl⟩
  exact ⟨hlt, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2, table2Rows_verified r hr_mem⟩

end Papers.arxiv_2610_07214
