module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Zhan, Mei Lu, and Xiamiao Zhao,
   "The second-order term for the largest r-fork-free families", arXiv:2609.30336 (v1),
   https://arxiv.org/abs/2609.30336. Original paper copyright (c) 2026 Yiyan Zhan, Mei Lu, and
   Xiamiao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Binomial Sums and Powerset Complement Identities

This module develops the single-block binomial and signed-weight sums $D_m, H_m, G_m, E_m$ and
powerset trace-complement identities from Section 3 of Yiyan Zhan, Mei
Lu, and Xiamiao Zhao, *The second-order term for the largest $r$-fork-free families*
(`arXiv:2609.30336v1`):

1. **Block sums $D_m, H_m, G_m, E_m$**: `forkD`, `forkH`, `forkG`, and `forkE`, together with the
   closed forms `forkD_eq_forkH_add_choose`, `forkE_eq` ($E_m = (r - 1)\binom{m}{r - 1}$), and
   `forkG_eq` ($G_m = (m - r + 1)\binom{m}{r - 1}$), strict positivity, and $2^m$ and polynomial
   upper bounds.
2. **Powerset trace-complement identities**: counting and weight-sum identities over subsets
   $A \subseteq B$ filtered by $|B \setminus A| \ge r$ or $|B \setminus A| < r - 1$.

## Main declarations

- `Papers.arxiv_2609_30336.forkD`, `Papers.arxiv_2609_30336.forkH`,
  `Papers.arxiv_2609_30336.forkG`, `Papers.arxiv_2609_30336.forkE`:
  single-block binomial and signed-weight sums $D_m$, $H_m$, $G_m$, and $E_m$.
- `Papers.arxiv_2609_30336.forkD_eq_forkH_add_choose`,
  `Papers.arxiv_2609_30336.forkE_eq`, `Papers.arxiv_2609_30336.forkG_eq`,
  `Papers.arxiv_2609_30336.forkD_pos`, `Papers.arxiv_2609_30336.forkD_lt_two_pow`,
  `Papers.arxiv_2609_30336.forkG_pos`, `Papers.arxiv_2609_30336.forkG_le_mul_forkD`:
  exact telescoping binomial evaluations and inequalities.
- `Papers.arxiv_2609_30336.card_filter_powerset_sdiff_ge_eq_two_pow_sub_forkD`,
  `Papers.arxiv_2609_30336.card_filter_powerset_sdiff_lt_pred_eq_forkH`,
  `Papers.arxiv_2609_30336.sum_powerset_two_mul_card_sub_eq_zero`,
  `Papers.arxiv_2609_30336.sum_filter_powerset_sdiff_lt_pred_eq_forkE`,
  `Papers.arxiv_2609_30336.sum_filter_powerset_sdiff_ge_eq_neg_forkG`:
  powerset trace-complement identities over a finite block.

## Source correspondence

From `main.tex` (`arXiv:2609.30336v1`):

- Lines 443–451 & `\label{eq:binomial-identities}` (lines 550–560):
  `Papers.arxiv_2609_30336.forkD`, `Papers.arxiv_2609_30336.forkH`,
  `Papers.arxiv_2609_30336.forkG`, `Papers.arxiv_2609_30336.forkE`,
  `Papers.arxiv_2609_30336.forkD_eq_forkH_add_choose`, `Papers.arxiv_2609_30336.forkE_eq`,
  `Papers.arxiv_2609_30336.forkG_eq`.
- Lines 480–541: `Papers.arxiv_2609_30336.card_filter_powerset_sdiff_ge_eq_two_pow_sub_forkD`,
  `Papers.arxiv_2609_30336.card_filter_powerset_sdiff_lt_pred_eq_forkH`,
  `Papers.arxiv_2609_30336.sum_powerset_two_mul_card_sub_eq_zero`,
  `Papers.arxiv_2609_30336.sum_filter_powerset_sdiff_lt_pred_eq_forkE`,
  `Papers.arxiv_2609_30336.sum_filter_powerset_sdiff_ge_eq_neg_forkG`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30336

open Finset

section BlockSums

/-- Single-block lower-tail binomial sum $D_m = \sum_{j = 0}^{r - 1} \binom{m}{j}$. -/
def forkD (r m : ℕ) : ℕ :=
  ∑ j ∈ range r, m.choose j

/-- Definitional unfolding of `forkD`. -/
theorem forkD_def (r m : ℕ) : forkD r m = ∑ j ∈ range r, m.choose j := by
  rw [forkD]

/-- Base value $D_m = 0$ at $r = 0$. -/
@[simp, grind =]
theorem forkD_zero_left (m : ℕ) : forkD 0 m = 0 := by
  simp [forkD]

/-- Step identity $D_m^{(r + 1)} = D_m^{(r)} + \binom{m}{r}$. -/
theorem forkD_succ_left (r m : ℕ) : forkD (r + 1) m = forkD r m + m.choose r := by
  rw [forkD_def, forkD_def]
  exact sum_range_succ (fun j ↦ m.choose j) r

/-- Single-block strict lower-tail binomial sum $H_m = \sum_{j = 0}^{r - 2} \binom{m}{j}$. -/
def forkH (r m : ℕ) : ℕ :=
  ∑ j ∈ range (r - 1), m.choose j

/-- Definitional unfolding of `forkH`. -/
theorem forkH_def (r m : ℕ) : forkH r m = ∑ j ∈ range (r - 1), m.choose j := by
  rw [forkH]

/-- Identification of $H_m$ at level $r$ with $D_m$ at level $r - 1$. -/
theorem forkH_eq_forkD_pred (r m : ℕ) : forkH r m = forkD (r - 1) m := by
  rw [forkH_def, forkD_def]

/-- Base value $H_m = 0$ at $r = 0$. -/
@[simp, grind =]
theorem forkH_zero_left (m : ℕ) : forkH 0 m = 0 := by
  simp [forkH]

/-- Base value $H_m = 0$ at $r = 1$. -/
@[simp, grind =]
theorem forkH_one_left (m : ℕ) : forkH 1 m = 0 := by
  simp [forkH]

/-- Single-block signed binomial weight sum $G_m = \sum_{j = 0}^{r - 1} (m - 2 j)\binom{m}{j}$. -/
def forkG (r m : ℕ) : ℤ :=
  ∑ j ∈ range r, ((m : ℤ) - 2 * (j : ℤ)) * (m.choose j : ℤ)

/-- Definitional unfolding of `forkG`. -/
theorem forkG_def (r m : ℕ) :
    forkG r m = ∑ j ∈ range r, ((m : ℤ) - 2 * (j : ℤ)) * (m.choose j : ℤ) := by
  rw [forkG]

/-- Base value $G_m = 0$ at $r = 0$. -/
@[simp, grind =]
theorem forkG_zero_left (m : ℕ) : forkG 0 m = 0 := by
  simp [forkG]

/-- Single-block signed binomial weight sum $E_m = \sum_{j = 0}^{r - 2} (m - 2 j)\binom{m}{j}$. -/
def forkE (r m : ℕ) : ℤ :=
  ∑ j ∈ range (r - 1), ((m : ℤ) - 2 * (j : ℤ)) * (m.choose j : ℤ)

/-- Definitional unfolding of `forkE`. -/
theorem forkE_def (r m : ℕ) :
    forkE r m = ∑ j ∈ range (r - 1), ((m : ℤ) - 2 * (j : ℤ)) * (m.choose j : ℤ) := by
  rw [forkE]

/-- Identification of $E_m$ at level $r$ with $G_m$ at level $r - 1$. -/
theorem forkE_eq_forkG_pred (r m : ℕ) : forkE r m = forkG (r - 1) m := by
  rw [forkE_def, forkG_def]

/-- Base value $E_m = 0$ at $r = 0$. -/
@[simp, grind =]
theorem forkE_zero_left (m : ℕ) : forkE 0 m = 0 := by
  simp [forkE]

/-- Base value $E_m = 0$ at $r = 1$. -/
@[simp, grind =]
theorem forkE_one_left (m : ℕ) : forkE 1 m = 0 := by
  simp [forkE]

/-- Decomposition $D_m = H_m + \binom{m}{r - 1}$ for every $r \ge 1$ and $m \in \mathbb{N}$. -/
theorem forkD_eq_forkH_add_choose {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    forkD r m = forkH r m + m.choose (r - 1) := by
  rw [forkH_eq_forkD_pred]
  conv_lhs => rw [← Nat.sub_add_cancel hr]
  exact forkD_succ_left (r - 1) m

/-- Monotonicity $H_m \le D_m$ for all $r, m \in \mathbb{N}$. -/
theorem forkH_le_forkD (r m : ℕ) : forkH r m ≤ forkD r m := by
  rw [forkH_def, forkD_def]
  exact sum_le_sum_of_subset (range_mono (Nat.sub_le r 1))

/-- Lower bound $\binom{m}{r - 1} \le D_m$ for $r \ge 1$. -/
theorem choose_pred_le_forkD {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    m.choose (r - 1) ≤ forkD r m := by
  rw [forkD_eq_forkH_add_choose hr]
  exact Nat.le_add_left _ _

/-- Strict positivity $0 < D_m$ whenever $r \ge 1$. -/
theorem forkD_pos {r : ℕ} (hr : 1 ≤ r) (m : ℕ) : 0 < forkD r m := by
  have h0 : 0 ∈ range r := mem_range.2 hr
  have hle : m.choose 0 ≤ forkD r m := by
    rw [forkD_def]
    exact single_le_sum (fun _ _ ↦ Nat.zero_le _) h0
  simp only [Nat.choose_zero_right] at hle
  omega

/-- Strict positivity $0 < H_m$ whenever $r \ge 2$. -/
theorem forkH_pos {r : ℕ} (hr : 2 ≤ r) (m : ℕ) : 0 < forkH r m := by
  rw [forkH_eq_forkD_pred]
  exact forkD_pos (by omega) m

/-- Upper bound $D_m \le 2^m$ for all $r, m \in \mathbb{N}$. -/
theorem forkD_le_two_pow (r m : ℕ) : forkD r m ≤ 2 ^ m := by
  rw [← Nat.sum_range_choose m, forkD_def]
  rcases le_or_gt r (m + 1) with hrm | hrm
  · exact sum_le_sum_of_subset (range_mono hrm)
  · rw [← sum_range_add_sum_Ico _ hrm.le]
    have hzero : ∑ j ∈ Ico (m + 1) r, m.choose j = 0 :=
      sum_eq_zero fun j hj ↦ Nat.choose_eq_zero_of_lt (mem_Ico.1 hj).1
    omega

/-- Strict upper bound $D_m < 2^m$ whenever $r \le m$. -/
theorem forkD_lt_two_pow {r m : ℕ} (hrm : r ≤ m) : forkD r m < 2 ^ m := by
  have hr1 : r ≤ m + 1 := by omega
  have hsplit : forkD r m + ∑ j ∈ Ico r (m + 1), m.choose j = 2 ^ m := by
    rw [forkD_def, sum_range_add_sum_Ico _ hr1, Nat.sum_range_choose]
  have hm_mem : m ∈ Ico r (m + 1) := mem_Ico.2 ⟨hrm, Nat.lt_succ_self m⟩
  have hpos : 0 < ∑ j ∈ Ico r (m + 1), m.choose j := by
    have hle : m.choose m ≤ ∑ j ∈ Ico r (m + 1), m.choose j :=
      single_le_sum (fun _ _ ↦ Nat.zero_le _) hm_mem
    simp only [Nat.choose_self] at hle
    omega
  omega

/-- Polynomial bound $D_m \le r m^{r - 1}$ for $m \ge 1$ and all $r \in \mathbb{N}$. -/
theorem forkD_le_mul_pow {r m : ℕ} (hm : 1 ≤ m) : forkD r m ≤ r * m ^ (r - 1) := by
  calc
    forkD r m = ∑ j ∈ range r, m.choose j := forkD_def r m
    _ ≤ ∑ _j ∈ range r, m ^ (r - 1) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hjr : j ≤ r - 1 := by
        rw [mem_range] at hj
        omega
      exact (Nat.choose_le_pow m j).trans (Nat.pow_le_pow_right hm hjr)
    _ = r * m ^ (r - 1) := by simp

private lemma int_choose_succ_mul (m k : ℕ) :
    ((k : ℤ) + 1) * (m.choose (k + 1) : ℤ) = ((m : ℤ) - (k : ℤ)) * (m.choose k : ℤ) := by
  rcases le_or_gt k m with hkm | hmk
  · have hnat := Nat.choose_succ_right_eq m k
    have hcast : ((m.choose (k + 1) * (k + 1) : ℕ) : ℤ) = ((m.choose k * (m - k) : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    push_cast [Nat.cast_sub hkm] at hcast
    linarith
  · have hk1 : m < k + 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hmk, Nat.choose_eq_zero_of_lt hk1]

private lemma forkG_eq_mul_choose_self (k m : ℕ) :
    forkG k m = (k : ℤ) * (m.choose k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [forkG_def, sum_range_succ, ← forkG_def, ih]
    have hstep := int_choose_succ_mul m k
    push_cast
    linarith

/-- Closed form $E_m = (r - 1)\binom{m}{r - 1}$ for every $r \ge 1$ and $m \in \mathbb{N}$. -/
theorem forkE_eq {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    forkE r m = ((r : ℤ) - 1) * (m.choose (r - 1) : ℤ) := by
  rw [forkE_eq_forkG_pred, forkG_eq_mul_choose_self, Nat.cast_sub hr]
  simp

/-- Closed form $G_m = (m - r + 1)\binom{m}{r - 1}$ for every $r \ge 1$ and $m \in \mathbb{N}$. -/
theorem forkG_eq {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    forkG r m = ((m : ℤ) - (r : ℤ) + 1) * (m.choose (r - 1) : ℤ) := by
  rw [forkG_eq_mul_choose_self]
  have hstep := int_choose_succ_mul m (r - 1)
  have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
  rw [hr1] at hstep
  have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  rw [hcast] at hstep
  linarith

/-- Strict positivity $0 < G_m$ whenever $1 \le r \le m$. -/
theorem forkG_pos {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) : 0 < forkG r m := by
  rw [forkG_eq hr]
  have h1 : (0 : ℤ) < (m : ℤ) - (r : ℤ) + 1 := by omega
  have h2 : (0 : ℤ) < (m.choose (r - 1) : ℤ) :=
    Int.natCast_pos.2 (Nat.choose_pos (by omega))
  exact mul_pos h1 h2

/-- Upper bound $G_m \le m D_m$ for all $r, m \in \mathbb{N}$. -/
theorem forkG_le_mul_forkD (r m : ℕ) : forkG r m ≤ (m : ℤ) * (forkD r m : ℤ) := by
  rw [forkG_def, forkD_def, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have hchoose : (0 : ℤ) ≤ (m.choose j : ℤ) := Int.natCast_nonneg _
  have hcoeff : (m : ℤ) - 2 * (j : ℤ) ≤ (m : ℤ) := by omega
  exact mul_le_mul_of_nonneg_right hcoeff hchoose

end BlockSums

section PowersetIdentities

private lemma sum_powerset_sdiff_card {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (B : Finset α) (f : ℕ → M) :
    ∑ A ∈ B.powerset, f #(B \ A) = ∑ j ∈ range (#B + 1), (#B).choose j • f j := by
  have hbij : ∑ A ∈ B.powerset, f #(B \ A) = ∑ C ∈ B.powerset, f #C := by
    refine sum_nbij' (fun A ↦ B \ A) (fun C ↦ B \ C) ?_ ?_ ?_ ?_ ?_
    · intro A _
      exact mem_powerset.2 sdiff_subset
    · intro C _
      exact mem_powerset.2 sdiff_subset
    · intro A hA
      exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hA)
    · intro C hC
      exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hC)
    · intro _ _
      rfl
  rw [hbij, sum_powerset_apply_card]

private lemma sum_filter_powerset_sdiff_lt {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (k : ℕ) (B : Finset α) (f : ℕ → M) :
    ∑ A ∈ B.powerset with #(B \ A) < k, f #(B \ A) = ∑ j ∈ range k, (#B).choose j • f j := by
  rw [sum_filter]
  have hsum := sum_powerset_sdiff_card B (fun j ↦ if j < k then f j else 0)
  rw [hsum]
  rcases le_or_gt k (#B + 1) with hk | hk
  · rw [← sum_range_add_sum_Ico _ hk]
    have h1 : ∑ j ∈ range k, (#B).choose j • (if j < k then f j else 0) =
        ∑ j ∈ range k, (#B).choose j • f j :=
      sum_congr rfl fun j hj ↦ by simp [mem_range.1 hj]
    have h2 : ∑ j ∈ Ico k (#B + 1), (#B).choose j • (if j < k then f j else 0) = 0 :=
      sum_eq_zero fun j hj ↦ by
        have hjk : ¬ j < k := not_lt.2 (mem_Ico.1 hj).1
        simp [hjk]
    rw [h1, h2, add_zero]
  · rw [← sum_range_add_sum_Ico (fun j ↦ (#B).choose j • f j) hk.le]
    have h1 : ∑ j ∈ range (#B + 1), (#B).choose j • (if j < k then f j else 0) =
        ∑ j ∈ range (#B + 1), (#B).choose j • f j :=
      sum_congr rfl fun j hj ↦ by
        have hjk : j < k := (mem_range.1 hj).trans hk
        simp [hjk]
    have h2 : ∑ j ∈ Ico (#B + 1) k, (#B).choose j • f j = 0 :=
      sum_eq_zero fun j hj ↦ by
        rw [Nat.choose_eq_zero_of_lt (mem_Ico.1 hj).1, zero_nsmul]
    rw [h1, h2, add_zero]

/-- Number of subsets $A \subseteq B$ missing fewer than $r$ elements equals $D_{|B|}$. -/
theorem card_filter_powerset_sdiff_lt_eq_forkD {α : Type*} [DecidableEq α]
    (r : ℕ) (B : Finset α) :
    #(B.powerset.filter (fun A ↦ #(B \ A) < r)) = forkD r #B := by
  simpa [forkD_def] using sum_filter_powerset_sdiff_lt r B (fun _ ↦ (1 : ℕ))

/-- Number of subsets $A \subseteq B$ missing at least $r$ elements equals $2^{|B|} - D_{|B|}$. -/
theorem card_filter_powerset_sdiff_ge_eq_two_pow_sub_forkD {α : Type*} [DecidableEq α]
    (r : ℕ) (B : Finset α) :
    #(B.powerset.filter (fun A ↦ r ≤ #(B \ A))) = 2 ^ #B - forkD r #B := by
  have hpart := card_filter_add_card_filter_not (s := B.powerset) (fun A ↦ r ≤ #(B \ A))
  have hneg : B.powerset.filter (fun A ↦ ¬ r ≤ #(B \ A)) =
      B.powerset.filter (fun A ↦ #(B \ A) < r) := by
    ext A
    simp
  rw [hneg, card_filter_powerset_sdiff_lt_eq_forkD, card_powerset] at hpart
  omega

/-- Number of subsets $A \subseteq B$ missing fewer than $r - 1$ elements equals $H_{|B|}$. -/
theorem card_filter_powerset_sdiff_lt_pred_eq_forkH {α : Type*} [DecidableEq α]
    (r : ℕ) (B : Finset α) :
    #(B.powerset.filter (fun A ↦ #(B \ A) < r - 1)) = forkH r #B := by
  simpa [forkH_def] using sum_filter_powerset_sdiff_lt (r - 1) B (fun _ ↦ (1 : ℕ))

/-- Symmetric weight sum $\sum_{A \subseteq B} (2 |A| - |B|) = 0$ over the power set of $B$. -/
theorem sum_powerset_two_mul_card_sub_eq_zero {α : Type*} (B : Finset α) :
    ∑ A ∈ B.powerset, (2 * (#A : ℤ) - (#B : ℤ)) = 0 := by
  classical
  have hrew : ∑ A ∈ B.powerset, (2 * (#A : ℤ) - (#B : ℤ)) =
      ∑ A ∈ B.powerset, ((#B : ℤ) - 2 * (#(B \ A) : ℤ)) := by
    refine sum_congr rfl fun A hA ↦ ?_
    have hsub : #(B \ A) = #B - #A := card_sdiff_of_subset (mem_powerset.1 hA)
    have hle : #A ≤ #B := card_le_card (mem_powerset.1 hA)
    omega
  rw [hrew, sum_powerset_sdiff_card B (fun j ↦ (#B : ℤ) - 2 * (j : ℤ))]
  simpa [forkG_def, mul_comm] using
    (forkG_eq_mul_choose_self (#B + 1) #B).trans (by simp)

/-- Signed weight sum $\sum_{A \subseteq B,\, |B \setminus A| < r - 1} (2 |A| - |B|) = E_{|B|}$. -/
theorem sum_filter_powerset_sdiff_lt_pred_eq_forkE {α : Type*} [DecidableEq α]
    (r : ℕ) (B : Finset α) :
    ∑ A ∈ B.powerset with #(B \ A) < r - 1, (2 * (#A : ℤ) - (#B : ℤ)) = forkE r #B := by
  have hrew : ∑ A ∈ B.powerset with #(B \ A) < r - 1, (2 * (#A : ℤ) - (#B : ℤ)) =
      ∑ A ∈ B.powerset with #(B \ A) < r - 1, ((#B : ℤ) - 2 * (#(B \ A) : ℤ)) := by
    refine sum_congr rfl fun A hA ↦ ?_
    have hsub := mem_powerset.1 (mem_filter.1 hA).1
    have hsdiff : #(B \ A) = #B - #A := card_sdiff_of_subset hsub
    have hle : #A ≤ #B := card_le_card hsub
    omega
  rw [hrew, sum_filter_powerset_sdiff_lt (r - 1) B (fun j ↦ (#B : ℤ) - 2 * (j : ℤ)), forkE_def]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Signed weight sum $\sum_{A \subseteq B,\, |B \setminus A| \ge r} (2 |A| - |B|) = - G_{|B|}$. -/
theorem sum_filter_powerset_sdiff_ge_eq_neg_forkG {α : Type*} [DecidableEq α]
    (r : ℕ) (B : Finset α) :
    ∑ A ∈ B.powerset with r ≤ #(B \ A), (2 * (#A : ℤ) - (#B : ℤ)) = -forkG r #B := by
  have hsplit := sum_filter_add_sum_filter_not B.powerset (fun A ↦ r ≤ #(B \ A))
    (fun A ↦ (2 * (#A : ℤ) - (#B : ℤ)))
  have hneg : B.powerset.filter (fun A ↦ ¬ r ≤ #(B \ A)) =
      B.powerset.filter (fun A ↦ #(B \ A) < r) := by
    ext A
    simp
  rw [hneg, sum_powerset_two_mul_card_sub_eq_zero] at hsplit
  have hlt : ∑ A ∈ B.powerset with #(B \ A) < r, (2 * (#A : ℤ) - (#B : ℤ)) = forkG r #B := by
    have hrew : ∑ A ∈ B.powerset with #(B \ A) < r, (2 * (#A : ℤ) - (#B : ℤ)) =
        ∑ A ∈ B.powerset with #(B \ A) < r, ((#B : ℤ) - 2 * (#(B \ A) : ℤ)) := by
      refine sum_congr rfl fun A hA ↦ ?_
      have hsub := mem_powerset.1 (mem_filter.1 hA).1
      have hsdiff : #(B \ A) = #B - #A := card_sdiff_of_subset hsub
      have hle : #A ≤ #B := card_le_card hsub
      omega
    rw [hrew, sum_filter_powerset_sdiff_lt r B (fun j ↦ (#B : ℤ) - 2 * (j : ℤ)), forkG_def]
    refine sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  linarith

end PowersetIdentities

end Papers.arxiv_2609_30336
