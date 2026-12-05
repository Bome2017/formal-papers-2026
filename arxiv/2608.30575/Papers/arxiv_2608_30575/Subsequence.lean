module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ushangi Goginava, "A Counterexample to Belinsky's Conjecture on Cesàro Means at Lebesgue
Points", arXiv:2608.30575 (v1), https://arxiv.org/abs/2608.30575. Original paper copyright (c)
2026 Ushangi Goginava, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Monotone.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subsequence Construction, Strict Convexity, and Polynomial Growth

This module formalizes the block-recursive integer subsequence $(a_m)_{m \ge 1}$ constructed in
Ushangi Goginava's counterexample to Belinsky's conjecture on Cesàro means of subsequential
Fourier partial sums at Lebesgue points (`arXiv:2608.30575v1`), together with its strict convexity,
strict monotonicity, and eighth-power polynomial growth bound $a_m \le 7 m^8$.

Starting from initial block $a_1 = 1, a_2 = 4, a_3 = 9, a_4 = 16$ with endpoint $N_1 = 4$, the
block endpoints evolve by $N_{l+1} = N_l + N_l^2$, and within block $l + 1$ ($1 \le s \le N_l^2$)
the sequence is given by
$$a_{N_l + s} = a_{N_l} + (4 a_{N_l} + 2) \frac{s(s+1)}{2}.$$
We extend the sequences by $0$ at index $0$.

## Main declarations

- `Papers.arxiv_2608_30575.blockEnd`: block endpoint indices $N_l$ (`0` at `0`, `4` at `1`, and
  $N_{l+1} = N_l + N_l^2$ for $l \ge 1$).
- `Papers.arxiv_2608_30575.blockEnd_def`, `Papers.arxiv_2608_30575.blockEnd_zero`,
  `Papers.arxiv_2608_30575.blockEnd_one`, `Papers.arxiv_2608_30575.blockEnd_add_two`,
  `Papers.arxiv_2608_30575.blockEnd_succ`, `Papers.arxiv_2608_30575.four_le_blockEnd`,
  `Papers.arxiv_2608_30575.blockEnd_strictMonoOn`, `Papers.arxiv_2608_30575.strictMono_blockEnd`,
  `Papers.arxiv_2608_30575.blockEnd_mul_succ`, `Papers.arxiv_2608_30575.exists_blockEnd_lt_le`,
  `Papers.arxiv_2608_30575.blockEnd_lt_le_unique`: evaluation, recurrence,
  monotonicity, and block-partition properties of $N_l$.
- `Papers.arxiv_2608_30575.blockLastVal`: block-endpoint sequence values $a_{N_l}$, with
  `Papers.arxiv_2608_30575.blockLastVal_def`, `Papers.arxiv_2608_30575.blockLastVal_zero`,
  `Papers.arxiv_2608_30575.blockLastVal_one`, `Papers.arxiv_2608_30575.blockLastVal_add_two`, and
  `Papers.arxiv_2608_30575.blockLastVal_succ`.
- `Papers.arxiv_2608_30575.belinskySeq`: the counterexample subsequence $a_m$ (`0` at `0`), with
  initial evaluations `Papers.arxiv_2608_30575.belinskySeq_zero` through
  `Papers.arxiv_2608_30575.belinskySeq_four`, block characterizations
  `Papers.arxiv_2608_30575.belinskySeq_def`,
  `Papers.arxiv_2608_30575.belinskySeq_of_blockEnd_lt_le`,
  `Papers.arxiv_2608_30575.belinskySeq_blockEnd`, and
  `Papers.arxiv_2608_30575.belinskySeq_block_rec`, and positivity
  `Papers.arxiv_2608_30575.belinskySeq_pos`.
- `Papers.arxiv_2608_30575.belinskySeq_diff_within_block`,
  `Papers.arxiv_2608_30575.belinskySeq_diff_lt`,
  `Papers.arxiv_2608_30575.belinskySeq_strictlyConvex`,
  `Papers.arxiv_2608_30575.belinskySeq_strictMonoOn`,
  `Papers.arxiv_2608_30575.strictMono_belinskySeq`: intra-block first-difference formula, strict
  increase of first differences $a_{m+1} - a_m$, strict convexity $2 a_{m+1} < a_m + a_{m+2}$, and
  strict monotonicity.
- `Papers.arxiv_2608_30575.belinskySeq_blockEnd_le_pow_six`,
  `Papers.arxiv_2608_30575.belinskySeq_le_seven_mul_pow_eight`:
  endpoint bound $a_{N_l} \le N_l^6$ and global polynomial bound $a_m \le 7 m^8$ for all $m \ge 1$.

## Source correspondence

- Section 2, Step 1 (`\eqref{rec1}`): `Papers.arxiv_2608_30575.blockEnd`,
  `Papers.arxiv_2608_30575.blockLastVal`, `Papers.arxiv_2608_30575.belinskySeq`,
  `Papers.arxiv_2608_30575.belinskySeq_blockEnd`, `Papers.arxiv_2608_30575.belinskySeq_block_rec`,
  `Papers.arxiv_2608_30575.belinskySeq_pos`.
- Section 2, Step 2: `Papers.arxiv_2608_30575.belinskySeq_diff_within_block`,
  `Papers.arxiv_2608_30575.belinskySeq_diff_lt`,
  `Papers.arxiv_2608_30575.belinskySeq_strictlyConvex`,
  `Papers.arxiv_2608_30575.belinskySeq_strictMonoOn`,
  `Papers.arxiv_2608_30575.strictMono_belinskySeq`.
- Section 2, Step 3 (`\eqref{ineq}` and part (a) of Theorem 1):
  `Papers.arxiv_2608_30575.belinskySeq_blockEnd_le_pow_six`,
  `Papers.arxiv_2608_30575.belinskySeq_le_seven_mul_pow_eight`.
-/

public section

namespace Papers.arxiv_2608_30575

/-- Block endpoint indices $N_l$ (`l ≥ 1`, extended by `0` at `l = 0`): $N_1 = 4$ and
$N_{l+1} = N_l + N_l^2$ for $l \ge 1$. -/
def blockEnd : ℕ → ℕ
  | 0 => 0
  | 1 => 4
  | l + 2 => blockEnd (l + 1) + blockEnd (l + 1) ^ 2

/-- Explicit three-branch unfolding formula for `blockEnd`. -/
theorem blockEnd_def (l : ℕ) :
    blockEnd l =
      match l with
      | 0 => 0
      | 1 => 4
      | k + 2 => blockEnd (k + 1) + blockEnd (k + 1) ^ 2 := by
  cases l with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =]
theorem blockEnd_zero : blockEnd 0 = 0 := by rfl

@[simp, grind =]
theorem blockEnd_one : blockEnd 1 = 4 := by rfl

/-- Defining recurrence step for `blockEnd` at index `l + 2`. -/
theorem blockEnd_add_two (l : ℕ) :
    blockEnd (l + 2) = blockEnd (l + 1) + blockEnd (l + 1) ^ 2 := by rfl

/-- For every `l ≥ 1`, the next block endpoint satisfies $N_{l+1} = N_l + N_l^2$. -/
theorem blockEnd_succ {l : ℕ} (hl : 1 ≤ l) :
    blockEnd (l + 1) = blockEnd l + blockEnd l ^ 2 := by
  obtain _ | k := l
  · omega
  · rfl

/-- Every block endpoint of positive index is at least `4`. -/
theorem four_le_blockEnd {l : ℕ} (hl : 1 ≤ l) : 4 ≤ blockEnd l := by
  induction l with
  | zero => omega
  | succ k ih =>
    obtain _ | k := k
    · simp
    · have hk : 4 ≤ blockEnd (k + 1) := ih (by omega)
      rw [blockEnd_add_two]
      omega

/-- On positive indices, `blockEnd` increases strictly from `l` to `l + 1`. -/
theorem blockEnd_strictMonoOn {l : ℕ} (hl : 1 ≤ l) : blockEnd l < blockEnd (l + 1) := by
  have h4 : 4 ≤ blockEnd l := four_le_blockEnd hl
  rw [blockEnd_succ hl]
  nlinarith

/-- The extended sequence `blockEnd` is strictly increasing on all of `ℕ`. -/
theorem strictMono_blockEnd : StrictMono blockEnd := by
  refine strictMono_nat_of_lt_succ fun l ↦ ?_
  obtain _ | l := l
  · simp
  · exact blockEnd_strictMonoOn (by omega)

/-- Factored form $N_{l+1} = N_l (N_l + 1)$ of the block endpoint recurrence for `l ≥ 1`. -/
theorem blockEnd_mul_succ {l : ℕ} (hl : 1 ≤ l) :
    blockEnd (l + 1) = blockEnd l * (blockEnd l + 1) := by
  rw [blockEnd_succ hl]
  ring

/-- Every integer `m > 4` belongs to a half-open block `(blockEnd l, blockEnd (l + 1)]` with
`l ≥ 1`. -/
theorem exists_blockEnd_lt_le {m : ℕ} (hm : 4 < m) :
    ∃ l ≥ 1, blockEnd l < m ∧ m ≤ blockEnd (l + 1) := by
  induction m with
  | zero => omega
  | succ n ih =>
    obtain h4 | hgt : n = 4 ∨ 4 < n := by omega
    · subst h4
      refine ⟨1, le_rfl, ?_, ?_⟩
      · simp
      · rw [blockEnd_succ le_rfl]
        simp
    · obtain ⟨l, hl, hlt, hle⟩ := ih hgt
      obtain hlt' | rfl : n < blockEnd (l + 1) ∨ n = blockEnd (l + 1) :=
         Nat.lt_or_eq_of_le hle
      · exact ⟨l, hl, by omega, by omega⟩
      · have hnext := blockEnd_strictMonoOn (l := l + 1) (by omega)
        exact ⟨l + 1, by omega, by omega, by omega⟩

/-- The block index `l` satisfying `blockEnd l < m ≤ blockEnd (l + 1)` is unique. -/
theorem blockEnd_lt_le_unique {m l₁ l₂ : ℕ}
    (hl₁ : blockEnd l₁ < m ∧ m ≤ blockEnd (l₁ + 1))
    (hl₂ : blockEnd l₂ < m ∧ m ≤ blockEnd (l₂ + 1)) : l₁ = l₂ := by
  have h1 : l₁ < l₂ + 1 :=
    strictMono_blockEnd.lt_iff_lt.mp (lt_of_lt_of_le hl₁.1 hl₂.2)
  have h2 : l₂ < l₁ + 1 :=
    strictMono_blockEnd.lt_iff_lt.mp (lt_of_lt_of_le hl₂.1 hl₁.2)
  omega

/-- Values $a_{N_l}$ of the subsequence at the block endpoints (`0` at `l = 0`, `16` at `l = 1`). -/
def blockLastVal : ℕ → ℕ
  | 0 => 0
  | 1 => 16
  | l + 2 =>
    blockLastVal (l + 1) +
      (4 * blockLastVal (l + 1) + 2) *
        (blockEnd (l + 1) ^ 2 * (blockEnd (l + 1) ^ 2 + 1) / 2)

/-- Explicit three-branch unfolding formula for `blockLastVal`. -/
theorem blockLastVal_def (l : ℕ) :
    blockLastVal l =
      match l with
      | 0 => 0
      | 1 => 16
      | k + 2 =>
        blockLastVal (k + 1) +
          (4 * blockLastVal (k + 1) + 2) *
            (blockEnd (k + 1) ^ 2 * (blockEnd (k + 1) ^ 2 + 1) / 2) := by
  cases l with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =]
theorem blockLastVal_zero : blockLastVal 0 = 0 := by rfl

@[simp, grind =]
theorem blockLastVal_one : blockLastVal 1 = 16 := by rfl

/-- Defining recurrence step for `blockLastVal` at index `l + 2`. -/
theorem blockLastVal_add_two (l : ℕ) :
    blockLastVal (l + 2) =
      blockLastVal (l + 1) +
        (4 * blockLastVal (l + 1) + 2) *
          (blockEnd (l + 1) ^ 2 * (blockEnd (l + 1) ^ 2 + 1) / 2) := by rfl

/-- For every `l ≥ 1`, `blockLastVal (l + 1)` is obtained from `blockLastVal l` by the block-end
step over `s = blockEnd l ^ 2`. -/
theorem blockLastVal_succ {l : ℕ} (hl : 1 ≤ l) :
    blockLastVal (l + 1) =
      blockLastVal l +
        (4 * blockLastVal l + 2) * (blockEnd l ^ 2 * (blockEnd l ^ 2 + 1) / 2) := by
  obtain _ | k := l
  · omega
  · rfl

private lemma blockLastVal_pos {l : ℕ} (hl : 1 ≤ l) : 0 < blockLastVal l := by
  induction l with
  | zero => omega
  | succ k ih =>
    obtain _ | k := k
    · simp
    · have hk : 0 < blockLastVal (k + 1) := ih (by omega)
      rw [blockLastVal_add_two]
      omega

/-- Goginava's strictly convex subsequence $a_m$ (`0` at `m = 0`), equal to $m^2$ on
`0 ≤ m ≤ 4` and defined for `m > 4` on the unique block `blockEnd l < m ≤ blockEnd (l + 1)` by
$a_{N_l} + (4 a_{N_l} + 2) \cdot s(s+1)/2$ with $s = m - N_l$. -/
def belinskySeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 9
  | 4 => 16
  | m + 5 =>
    let l := Nat.find (exists_blockEnd_lt_le (m := m + 5) (by omega))
    let s := m + 5 - blockEnd l
    blockLastVal l + (4 * blockLastVal l + 2) * (s * (s + 1) / 2)

@[simp, grind =]
theorem belinskySeq_zero : belinskySeq 0 = 0 := by rfl

@[simp, grind =]
theorem belinskySeq_one : belinskySeq 1 = 1 := by rfl

@[simp, grind =]
theorem belinskySeq_two : belinskySeq 2 = 4 := by rfl

@[simp, grind =]
theorem belinskySeq_three : belinskySeq 3 = 9 := by rfl

@[simp, grind =]
theorem belinskySeq_four : belinskySeq 4 = 16 := by rfl

/-- On each block `blockEnd l < m ≤ blockEnd (l + 1)` (`l ≥ 1`), `belinskySeq m` is given by the
quadratic formula in the block offset `s = m - blockEnd l`. -/
theorem belinskySeq_of_blockEnd_lt_le {m l : ℕ} (hl : 1 ≤ l)
    (hlt : blockEnd l < m) (hle : m ≤ blockEnd (l + 1)) :
    belinskySeq m =
      blockLastVal l +
        (4 * blockLastVal l + 2) * ((m - blockEnd l) * (m - blockEnd l + 1) / 2) := by
  have h4 : 4 ≤ blockEnd l := four_le_blockEnd hl
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
  have hex := exists_blockEnd_lt_le (m := k + 5) (by omega)
  have hspec := Nat.find_spec hex
  have heq : Nat.find hex = l :=
    blockEnd_lt_le_unique hspec.2 ⟨hlt, hle⟩
  change
    blockLastVal (Nat.find hex) +
        (4 * blockLastVal (Nat.find hex) + 2) *
          ((k + 5 - blockEnd (Nat.find hex)) * (k + 5 - blockEnd (Nat.find hex) + 1) / 2) =
      blockLastVal l +
        (4 * blockLastVal l + 2) * ((k + 5 - blockEnd l) * (k + 5 - blockEnd l + 1) / 2)
  rw [heq]

/-- Piecewise characterization of `belinskySeq` across initial block `m ≤ 4` and recursive blocks
`m > 4`. -/
theorem belinskySeq_def (m : ℕ) :
    (m ≤ 4 → belinskySeq m = m ^ 2) ∧
      (∀ l ≥ 1, blockEnd l < m → m ≤ blockEnd (l + 1) →
        belinskySeq m =
          blockLastVal l +
            (4 * blockLastVal l + 2) * ((m - blockEnd l) * (m - blockEnd l + 1) / 2)) := by
  refine ⟨fun hm ↦ ?_, fun l hl hlt hle ↦ belinskySeq_of_blockEnd_lt_le hl hlt hle⟩
  rcases m with _ | _ | _ | _ | _ | m
  · simp
  · simp
  · simp
  · simp
  · simp
  · omega

/-- At every block endpoint `blockEnd l` (`l ≥ 1`), `belinskySeq` agrees with `blockLastVal`. -/
theorem belinskySeq_blockEnd {l : ℕ} (hl : 1 ≤ l) :
    belinskySeq (blockEnd l) = blockLastVal l := by
  obtain _ | _ | k := l
  · omega
  · simp
  · have hk1 : 1 ≤ k + 1 := by omega
    have hlt : blockEnd (k + 1) < blockEnd (k + 2) := blockEnd_strictMonoOn hk1
    rw [belinskySeq_of_blockEnd_lt_le hk1 hlt le_rfl, blockEnd_add_two,
      Nat.add_sub_cancel_left, ← blockLastVal_add_two]

/-- Block recurrence for `belinskySeq`: for `l ≥ 1` and `0 ≤ s ≤ blockEnd l ^ 2`,
$a_{N_l + s} = a_{N_l} + (4 a_{N_l} + 2) \cdot s(s+1)/2$. -/
theorem belinskySeq_block_rec {l s : ℕ} (hl : 1 ≤ l) (hs : s ≤ blockEnd l ^ 2) :
    belinskySeq (blockEnd l + s) =
      belinskySeq (blockEnd l) +
        (4 * belinskySeq (blockEnd l) + 2) * (s * (s + 1) / 2) := by
  obtain rfl | hs_pos : s = 0 ∨ 0 < s := Nat.eq_zero_or_pos s
  · simp
  · have hlt : blockEnd l < blockEnd l + s := by omega
    have hle : blockEnd l + s ≤ blockEnd (l + 1) := by
      rw [blockEnd_succ hl]
      omega
    rw [belinskySeq_of_blockEnd_lt_le hl hlt hle, Nat.add_sub_cancel_left,
      belinskySeq_blockEnd hl]

/-- Every term `belinskySeq m` with `m ≥ 1` is a positive integer. -/
theorem belinskySeq_pos {m : ℕ} (hm : 1 ≤ m) : 0 < belinskySeq m := by
  obtain hm4 | hgt : m ≤ 4 ∨ 4 < m := le_or_gt m 4
  · rcases m with _ | _ | _ | _ | _ | m
    · omega
    · simp
    · simp
    · simp
    · simp
    · omega
  · obtain ⟨l, hl, hlt, hle⟩ := exists_blockEnd_lt_le hgt
    have hlpos : 0 < blockLastVal l := blockLastVal_pos hl
    rw [belinskySeq_of_blockEnd_lt_le hl hlt hle]
    omega

private lemma triangular_succ (s : ℕ) :
    (s + 1) * (s + 2) / 2 = s * (s + 1) / 2 + (s + 1) := by
  have h : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by omega)]

private lemma two_mul_triangular (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ s ih =>
    rw [triangular_succ]
    linarith

/-- Inside block `l + 1` (`0 ≤ s < blockEnd l ^ 2`), the first difference
`belinskySeq (blockEnd l + s + 1) - belinskySeq (blockEnd l + s)` equals
`(4 * belinskySeq (blockEnd l) + 2) * (s + 1)`. -/
theorem belinskySeq_diff_within_block {l s : ℕ} (hl : 1 ≤ l) (hs : s < blockEnd l ^ 2) :
    belinskySeq (blockEnd l + s + 1) - belinskySeq (blockEnd l + s) =
      (4 * belinskySeq (blockEnd l) + 2) * (s + 1) := by
  have h1 : belinskySeq (blockEnd l + (s + 1)) =
      belinskySeq (blockEnd l) +
        (4 * belinskySeq (blockEnd l) + 2) * ((s + 1) * (s + 2) / 2) :=
    belinskySeq_block_rec hl (by omega)
  have h0 : belinskySeq (blockEnd l + s) =
      belinskySeq (blockEnd l) +
        (4 * belinskySeq (blockEnd l) + 2) * (s * (s + 1) / 2) :=
    belinskySeq_block_rec hl (by omega)
  have heq : belinskySeq (blockEnd l + s + 1) =
      belinskySeq (blockEnd l + s) + (4 * belinskySeq (blockEnd l) + 2) * (s + 1) := by
    rw [Nat.add_assoc, h1, triangular_succ, h0]
    ring
  rw [heq, Nat.add_sub_cancel_left]

/-- Every index `m ≥ 4` decomposes as `blockEnd l + s` for some `l ≥ 1` and `s < blockEnd l ^ 2`. -/
private lemma exists_eq_blockEnd_add {m : ℕ} (hm : 4 ≤ m) :
    ∃ l ≥ 1, ∃ s < blockEnd l ^ 2, m = blockEnd l + s := by
  obtain ⟨l, hl, hlt, hle⟩ := exists_blockEnd_lt_le (m := m + 1) (by omega)
  rw [blockEnd_succ hl] at hle
  exact ⟨l, hl, m - blockEnd l, by omega, by omega⟩

/-- On positive indices `m ≥ 1`, `belinskySeq` increases strictly at every step. -/
theorem belinskySeq_strictMonoOn {m : ℕ} (hm : 1 ≤ m) :
    belinskySeq m < belinskySeq (m + 1) := by
  obtain hm3 | hm4 : m ≤ 3 ∨ 4 ≤ m := le_or_gt m 3
  · rcases m with _ | _ | _ | _ | m
    · omega
    · simp
    · simp
    · simp
    · omega
  · obtain ⟨l, hl, s, hs, rfl⟩ := exists_eq_blockEnd_add hm4
    have h1 : belinskySeq (blockEnd l + (s + 1)) =
        belinskySeq (blockEnd l) +
          (4 * belinskySeq (blockEnd l) + 2) * ((s + 1) * (s + 2) / 2) :=
      belinskySeq_block_rec hl (by omega)
    have h0 : belinskySeq (blockEnd l + s) =
        belinskySeq (blockEnd l) +
          (4 * belinskySeq (blockEnd l) + 2) * (s * (s + 1) / 2) :=
      belinskySeq_block_rec hl (by omega)
    rw [Nat.add_assoc, h1, triangular_succ, h0]
    nlinarith

/-- The extended sequence `belinskySeq` is strictly increasing on all of `ℕ`. -/
theorem strictMono_belinskySeq : StrictMono belinskySeq := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  obtain _ | m := m
  · simp
  · exact belinskySeq_strictMonoOn (by omega)

/-- The first differences `d_m = belinskySeq (m + 1) - belinskySeq m` are strictly increasing for
all `m ≥ 1`. -/
theorem belinskySeq_diff_lt {m : ℕ} (hm : 1 ≤ m) :
    belinskySeq (m + 1) - belinskySeq m < belinskySeq (m + 2) - belinskySeq (m + 1) := by
  obtain hm3 | hm4 : m ≤ 3 ∨ 4 ≤ m := le_or_gt m 3
  · rcases m with _ | _ | _ | _ | m
    · omega
    · simp
    · simp
    · have h4 : belinskySeq 5 - belinskySeq 4 = (4 * belinskySeq 4 + 2) * 1 := by
        simpa using belinskySeq_diff_within_block (l := 1) (s := 0) le_rfl (by simp)
      rw [h4]
      simp
    · omega
  · obtain ⟨l, hl, s, hs, rfl⟩ := exists_eq_blockEnd_add hm4
    rw [belinskySeq_diff_within_block hl hs]
    obtain hlt | heq : s + 1 < blockEnd l ^ 2 ∨ s + 1 = blockEnd l ^ 2 :=
      Nat.lt_or_eq_of_le hs
    · have hnext :
          belinskySeq (blockEnd l + s + 2) - belinskySeq (blockEnd l + s + 1) =
            (4 * belinskySeq (blockEnd l) + 2) * (s + 2) := by
        simpa [Nat.add_assoc] using belinskySeq_diff_within_block hl hlt
      rw [hnext]
      nlinarith
    · have hm1 : blockEnd l + s + 1 = blockEnd (l + 1) := by
        rw [blockEnd_succ hl]
        omega
      have hm2 : blockEnd l + s + 2 = blockEnd (l + 1) + 1 := by omega
      have h4next : 4 ≤ blockEnd (l + 1) := four_le_blockEnd (by omega)
      have hbdry :
          belinskySeq (blockEnd l + s + 2) - belinskySeq (blockEnd l + s + 1) =
            4 * belinskySeq (blockEnd (l + 1)) + 2 := by
        have h := belinskySeq_diff_within_block (l := l + 1) (s := 0) (by omega) (by nlinarith)
        simpa [hm1, hm2] using h
      rw [hbdry]
      have hrec :
          belinskySeq (blockEnd (l + 1)) =
            belinskySeq (blockEnd l) +
              (4 * belinskySeq (blockEnd l) + 2) *
                (blockEnd l ^ 2 * (blockEnd l ^ 2 + 1) / 2) := by
        rw [blockEnd_succ hl]
        exact belinskySeq_block_rec hl le_rfl
      have htwo := two_mul_triangular (blockEnd l ^ 2)
      have hident :
          4 * belinskySeq (blockEnd (l + 1)) + 2 =
            (4 * belinskySeq (blockEnd l) + 2) *
              (1 + 2 * blockEnd l ^ 2 * (blockEnd l ^ 2 + 1)) := by
        calc
          4 * belinskySeq (blockEnd (l + 1)) + 2 =
              (4 * belinskySeq (blockEnd l) + 2) +
                2 * (4 * belinskySeq (blockEnd l) + 2) *
                  (2 * (blockEnd l ^ 2 * (blockEnd l ^ 2 + 1) / 2)) := by
            rw [hrec]
            ring
          _ = (4 * belinskySeq (blockEnd l) + 2) *
                (1 + 2 * blockEnd l ^ 2 * (blockEnd l ^ 2 + 1)) := by
            rw [htwo]
            ring
      rw [hident, heq]
      have h4 : 4 ≤ blockEnd l := four_le_blockEnd hl
      nlinarith

/-- Strict convexity of `belinskySeq`: for every `m ≥ 1`,
`2 * belinskySeq (m + 1) < belinskySeq m + belinskySeq (m + 2)`. -/
theorem belinskySeq_strictlyConvex {m : ℕ} (hm : 1 ≤ m) :
    2 * belinskySeq (m + 1) < belinskySeq m + belinskySeq (m + 2) := by
  have h1 : belinskySeq m < belinskySeq (m + 1) := belinskySeq_strictMonoOn hm
  have h2 : belinskySeq (m + 1) < belinskySeq (m + 2) := belinskySeq_strictMonoOn (by omega)
  have hd : belinskySeq (m + 1) - belinskySeq m < belinskySeq (m + 2) - belinskySeq (m + 1) :=
    belinskySeq_diff_lt hm
  omega

/-- At every block endpoint `blockEnd l` (`l ≥ 1`), the subsequence satisfies the sixth-power bound
`belinskySeq (blockEnd l) ≤ blockEnd l ^ 6`. -/
theorem belinskySeq_blockEnd_le_pow_six {l : ℕ} (hl : 1 ≤ l) :
    belinskySeq (blockEnd l) ≤ blockEnd l ^ 6 := by
  induction l with
  | zero => omega
  | succ k ih =>
    obtain _ | k := k
    · simp
    · set n := k + 1
      have hn : 1 ≤ n := by omega
      have hih : belinskySeq (blockEnd n) ≤ blockEnd n ^ 6 := ih hn
      set N := blockEnd n
      set a := belinskySeq N
      have hN : 4 ≤ N := four_le_blockEnd hn
      have ha : 1 ≤ a := belinskySeq_pos (by omega)
      have hrec : belinskySeq (blockEnd (n + 1)) =
          a + (4 * a + 2) * (N ^ 2 * (N ^ 2 + 1) / 2) := by
        rw [blockEnd_succ hn]
        exact belinskySeq_block_rec hn le_rfl
      have htwo := two_mul_triangular (N ^ 2)
      have hstep1 : (4 * a + 2) * (N ^ 2 * (N ^ 2 + 1) / 2) =
          (2 * a + 1) * (N ^ 2 * (N ^ 2 + 1)) := by
        calc
          (4 * a + 2) * (N ^ 2 * (N ^ 2 + 1) / 2) =
              (2 * a + 1) * (2 * (N ^ 2 * (N ^ 2 + 1) / 2)) := by ring
          _ = (2 * a + 1) * (N ^ 2 * (N ^ 2 + 1)) := by rw [htwo]
      have hstep2 : (2 * a + 1) * (N ^ 2 * (N ^ 2 + 1)) ≤ 3 * a * (N ^ 2 * (2 * N ^ 2)) := by
        refine Nat.mul_le_mul (by omega) ?_
        exact Nat.mul_le_mul_left (N ^ 2) (by nlinarith)
      have hN4 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N (by omega)
      have hstep3 : a + 6 * a * N ^ 4 ≤ 7 * a * N ^ 4 := by
        have haN4 : a ≤ a * N ^ 4 := le_mul_of_one_le_right (Nat.zero_le a) hN4
        linarith
      have hstep4 : 7 * a * N ^ 4 ≤ 7 * N ^ 6 * N ^ 4 := by
        exact Nat.mul_le_mul_right (N ^ 4) (Nat.mul_le_mul_left 7 hih)
      have hstep5 : 7 * N ^ 10 ≤ N ^ 2 * N ^ 10 :=
        Nat.mul_le_mul_right (N ^ 10) (by nlinarith)
      have hstep6 : (N ^ 2) ^ 6 ≤ (N * (N + 1)) ^ 6 :=
        Nat.pow_le_pow_left (by nlinarith) 6
      calc
        belinskySeq (blockEnd (n + 1)) = a + (2 * a + 1) * (N ^ 2 * (N ^ 2 + 1)) := by
          rw [hrec, hstep1]
        _ ≤ a + 3 * a * (N ^ 2 * (2 * N ^ 2)) := Nat.add_le_add_left hstep2 a
        _ = a + 6 * a * N ^ 4 := by ring
        _ ≤ 7 * a * N ^ 4 := hstep3
        _ ≤ 7 * N ^ 6 * N ^ 4 := hstep4
        _ = 7 * N ^ 10 := by ring
        _ ≤ N ^ 2 * N ^ 10 := hstep5
        _ = (N ^ 2) ^ 6 := by ring
        _ ≤ (N * (N + 1)) ^ 6 := hstep6
        _ = blockEnd (n + 1) ^ 6 := by rw [← blockEnd_mul_succ hn]

/-- Polynomial growth bound for `belinskySeq`: for every `m ≥ 1`,
`belinskySeq m ≤ 7 * m ^ 8`. -/
theorem belinskySeq_le_seven_mul_pow_eight {m : ℕ} (hm : 1 ≤ m) :
    belinskySeq m ≤ 7 * m ^ 8 := by
  obtain hm4 | hgt : m ≤ 4 ∨ 4 < m := le_or_gt m 4
  · rcases m with _ | _ | _ | _ | _ | m
    · omega
    · simp
    · simp
    · simp
    · simp
    · omega
  · obtain ⟨l, hl, hlt, hle⟩ := exists_blockEnd_lt_le hgt
    set N := blockEnd l
    set s := m - N
    set a := belinskySeq N
    have hN : 4 ≤ N := four_le_blockEnd hl
    have hs1 : 1 ≤ s := by omega
    have hs_le : s ≤ N ^ 2 := by
      have hsucc : blockEnd (l + 1) = N + N ^ 2 := blockEnd_succ hl
      omega
    have hm_eq : m = N + s := by omega
    have ha : 1 ≤ a := belinskySeq_pos (by omega)
    have ha_le : a ≤ N ^ 6 := belinskySeq_blockEnd_le_pow_six hl
    have hrec : belinskySeq m = a + (4 * a + 2) * (s * (s + 1) / 2) := by
      rw [hm_eq]
      exact belinskySeq_block_rec hl hs_le
    have htwo := two_mul_triangular s
    have hstep1 : (4 * a + 2) * (s * (s + 1) / 2) = (2 * a + 1) * (s * (s + 1)) := by
      calc
        (4 * a + 2) * (s * (s + 1) / 2) = (2 * a + 1) * (2 * (s * (s + 1) / 2)) := by ring
        _ = (2 * a + 1) * (s * (s + 1)) := by rw [htwo]
    have hstep2 : (2 * a + 1) * (s * (s + 1)) ≤ 3 * a * (s * (2 * s)) := by
      refine Nat.mul_le_mul (by omega) ?_
      exact Nat.mul_le_mul_left s (by omega)
    have hs2 : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs1
    have hstep3 : a + 6 * a * s ^ 2 ≤ 7 * a * s ^ 2 := by
      have has2 : a ≤ a * s ^ 2 := le_mul_of_one_le_right (Nat.zero_le a) hs2
      linarith
    have hstep4 : 7 * a * s ^ 2 ≤ 7 * N ^ 6 * s ^ 2 :=
      Nat.mul_le_mul_right (s ^ 2) (Nat.mul_le_mul_left 7 ha_le)
    have hNm : N ^ 6 ≤ m ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have hsm : s ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hstep5 : 7 * N ^ 6 * s ^ 2 ≤ 7 * m ^ 6 * m ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 7 hNm) hsm
    calc
      belinskySeq m = a + (2 * a + 1) * (s * (s + 1)) := by rw [hrec, hstep1]
      _ ≤ a + 3 * a * (s * (2 * s)) := Nat.add_le_add_left hstep2 a
      _ = a + 6 * a * s ^ 2 := by ring
      _ ≤ 7 * a * s ^ 2 := hstep3
      _ ≤ 7 * N ^ 6 * s ^ 2 := hstep4
      _ ≤ 7 * m ^ 6 * m ^ 2 := hstep5
      _ = 7 * m ^ 8 := by ring

end Papers.arxiv_2608_30575

end
