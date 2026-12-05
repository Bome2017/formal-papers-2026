module

public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Papers.arxiv_2608_22147.TailDecomposition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted-Average Ratio Monotonicity and Log-Concavity of Word Subsequence Counts

This module completes the formalization of Vincent Vatter, *Log-concavity of subsequence counts of
words* (`arXiv:2608.22147v1`), proving Chase's theorem that for every word $w$ and every $k \ge 1$,
$$\binom{w}{k - 1} \binom{w}{k + 1} \le \binom{w}{k}^2.$$

Following Vatter's proof:

- We define the guarded consecutive subsequence ratio $\rho_k(w)$ (`List.subseqRatio w k : ℚ`),
  equal to $0$ when $k = 0$ or $\binom{w}{k} = 0$ and to $\binom{w}{k} / \binom{w}{k - 1}$
  otherwise (where $\binom{w}{k} > 0$ guarantees $\binom{w}{k - 1} > 0$, so division by zero never
  occurs).
- For $k \ge 1$, log-concavity at $k$ is unconditionally equivalent to $\rho_{k + 1}(w) \le
  \rho_k(w)$ (`List.subseqCount_mul_le_sq_iff_subseqRatio_le`), and whenever $\binom{w}{k} > 0$,
  the first-letter decomposition expresses $\rho_{k + 1}(w)$ as the weighted average $(\dagger)$
  (`List.subseqRatio_succ_eq_sum_div_sum`, `List.subseqRatio_succ_eq_weighted_avg`).
- By induction on $k$ and list induction on $u$, prepending any prefix $u$ cannot decrease
  $\rho_k$: if $w = u \mathbin{+\!\!+} v$, then $\rho_k(v) \le \rho_k(w)$
  (`List.subseqRatio_le_of_eq_append`, `List.subseqRatio_le_append_left`,
  `List.IsSuffix.subseqRatio_le`).
- Since every letter tail $w_\ell$ is a suffix of $w$, each term of $(\dagger)$ satisfies
  $\rho_k(w_\ell) \le \rho_k(w)$, yielding $\rho_{k + 1}(w) \le \rho_k(w)$
  (`List.subseqRatio_succ_le`) and Chase's inequality (`List.mul_subseqCount_le_sq`), together with
  bridges to `IsLogConcaveAt`, `IsLogConcaveSeq`, `HasNoInternalZerosFin`, and `IsUnimodalFin`, as
  well as concrete non-degenerate witnesses on repeated-letter words.

## Main declarations

- `List.subseqRatio`: guarded rational ratio $\rho_k(w) = \binom{w}{k} / \binom{w}{k - 1}$.
- `List.subseqCount_mul_le_sq_iff_subseqRatio_le`: equivalence between
  $\binom{w}{k - 1}\binom{w}{k + 1} \le \binom{w}{k}^2$ and $\rho_{k + 1}(w) \le \rho_k(w)$ for
  $k \ge 1$.
- `List.subseqRatio_succ_eq_sum_div_sum`, `List.subseqRatio_succ_eq_weighted_avg`: weighted-average
  identities $(\dagger)$ for $\rho_{k + 1}(w)$ when $k \ge 1$ and $\binom{w}{k} > 0$.
- `List.subseqRatio_le_cons`, `List.subseqRatio_le_append_left`,
  `List.subseqRatio_le_of_eq_append`, `List.IsSuffix.subseqRatio_le`: suffix monotonicity of
  $\rho_k$.
- `List.subseqRatio_succ_le`, `List.mul_subseqCount_le_sq`, `List.isLogConcaveAt_subseqCount`,
  `List.isLogConcaveSeq_subseqCount`, `List.hasNoInternalZerosFin_subseqCount`,
  `List.isUnimodalFin_subseqCount`: ratio antitonicity, Chase's log-concavity theorem, absence of
  internal zeros, and unimodality of finite subsequence-count profiles.

## Source correspondence

Source file: `word_unimodal_arxiv.tex` (`arXiv:2608.22147v1`):

- Lines 26–28 (Chase's log-concavity theorem): `List.mul_subseqCount_le_sq`,
  `List.mul_subseqCount_add_two_le_sq`, `List.isLogConcaveAt_subseqCount`,
  `List.isLogConcaveSeq_subseqCount`, `List.isUnimodalFin_subseqCount`.
- Line 35 ($\rho_k(w)$ definition and ratio equivalence of log-concavity): `List.subseqRatio`,
  `List.subseqRatio_denom_pos`, `List.subseqCount_mul_le_sq_iff_subseqRatio_le`.
- Lines 36–42 (weighted-average display $(\dagger)$): `List.subseqRatio_succ_eq_sum_div_sum`,
  `List.subseqRatio_succ_eq_weighted_avg`.
- Lines 44–50 (suffix monotonicity of $\rho_k$): `List.subseqRatio_le_cons`,
  `List.subseqRatio_le_append_left`, `List.subseqRatio_le_of_eq_append`,
  `List.IsSuffix.subseqRatio_le`.
- Lines 53–54 (deduction of $\rho_{k + 1}(w) \le \rho_k(w)$ from $(\dagger)$ and suffix
  monotonicity): `List.subseqRatio_succ_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace List

/-! ### 1. Consecutive Subsequence Ratios and the Weighted-Average Formula -/

section SubseqRatio

variable {α : Type*}

/-- The consecutive subsequence count ratio $\rho_k(w) = \binom{w}{k} / \binom{w}{k - 1}$ in
$\mathbb{Q}$, guarded to equal $0$ when $k = 0$ or when the numerator $\binom{w}{k}$ is $0$. -/
noncomputable def subseqRatio (w : List α) (k : ℕ) : ℚ :=
  if k = 0 ∨ w.subseqCount k = 0 then 0
  else (w.subseqCount k : ℚ) / (w.subseqCount (k - 1) : ℚ)

/-- Definitional equation for `List.subseqRatio`. -/
lemma subseqRatio_def (w : List α) (k : ℕ) :
    w.subseqRatio k =
      if k = 0 ∨ w.subseqCount k = 0 then 0
      else (w.subseqCount k : ℚ) / (w.subseqCount (k - 1) : ℚ) := rfl

@[simp, grind =]
theorem subseqRatio_zero (w : List α) : w.subseqRatio 0 = 0 := by
  simp [subseqRatio]

/-- Whenever the numerator $\binom{w}{k}$ vanishes, $\rho_k(w) = 0$. -/
theorem subseqRatio_eq_zero_of_subseqCount_eq_zero {w : List α} {k : ℕ}
    (h : w.subseqCount k = 0) : w.subseqRatio k = 0 := by
  simp [subseqRatio, h]

@[simp, grind =]
theorem subseqRatio_nil (k : ℕ) : ([] : List α).subseqRatio k = 0 := by
  cases k with
  | zero => exact subseqRatio_zero []
  | succ m => exact subseqRatio_eq_zero_of_subseqCount_eq_zero (subseqCount_nil_succ m)

/-- For $k > |w|$, the ratio $\rho_k(w)$ vanishes. -/
theorem subseqRatio_eq_zero_of_length_lt {w : List α} {k : ℕ} (hk : w.length < k) :
    w.subseqRatio k = 0 :=
  subseqRatio_eq_zero_of_subseqCount_eq_zero (subseqCount_eq_zero_of_length_lt hk)

/-- Whenever `subseqRatio` enters its quotient branch ($k \ne 0$ and $\binom{w}{k} \ne 0$), the
denominator $\binom{w}{k - 1}$ is strictly positive, certifying absence of division by zero. -/
theorem subseqRatio_denom_pos {w : List α} {k : ℕ}
    (h : ¬ (k = 0 ∨ w.subseqCount k = 0)) : 0 < w.subseqCount (k - 1) := by
  push Not at h
  exact subseqCount_pos_of_le_of_pos (Nat.sub_le k 1) (Nat.pos_of_ne_zero h.2)

/-- Quotient evaluation of $\rho_k(w)$ for $k \ge 1$ with positive numerator $\binom{w}{k} > 0$. -/
theorem subseqRatio_of_pos {w : List α} {k : ℕ} (hk : 1 ≤ k) (hpos : 0 < w.subseqCount k) :
    w.subseqRatio k = (w.subseqCount k : ℚ) / (w.subseqCount (k - 1) : ℚ) := by
  rw [subseqRatio_def]
  refine ite_eq_right_iff.mpr fun h ↦ absurd h ?_
  rintro (rfl | hz)
  · omega
  · exact hpos.ne' hz

/-- Every subsequence count ratio $\rho_k(w)$ is nonnegative. -/
theorem subseqRatio_nonneg (w : List α) (k : ℕ) : 0 ≤ w.subseqRatio k := by
  rw [subseqRatio_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Strict positivity characterization: $\rho_k(w) > 0$ iff $1 \le k$ and $\binom{w}{k} > 0$. -/
theorem subseqRatio_pos_iff {w : List α} {k : ℕ} :
    0 < w.subseqRatio k ↔ 1 ≤ k ∧ 0 < w.subseqCount k := by
  refine ⟨fun h ↦ ?_, fun ⟨hk, hpos⟩ ↦ ?_⟩
  · refine ⟨Nat.pos_of_ne_zero fun hk0 ↦ ?_, Nat.pos_of_ne_zero fun hz ↦ ?_⟩
    · subst hk0
      exact h.ne' (subseqRatio_zero w)
    · exact h.ne' (subseqRatio_eq_zero_of_subseqCount_eq_zero hz)
  · have hprev : 0 < w.subseqCount (k - 1) :=
      subseqCount_pos_of_le_of_pos (Nat.sub_le k 1) hpos
    rw [subseqRatio_of_pos hk hpos]
    positivity

/-- Vanishing characterization: $\rho_k(w) = 0$ iff $k = 0$ or $\binom{w}{k} = 0$. -/
theorem subseqRatio_eq_zero_iff {w : List α} {k : ℕ} :
    w.subseqRatio k = 0 ↔ k = 0 ∨ w.subseqCount k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    push Not at hne
    have hpos : 0 < w.subseqRatio k :=
      subseqRatio_pos_iff.mpr ⟨by omega, Nat.pos_of_ne_zero hne.2⟩
    exact hpos.ne' h
  · rcases h with rfl | hz
    · exact subseqRatio_zero w
    · exact subseqRatio_eq_zero_of_subseqCount_eq_zero hz

/-- Multiplicative clearing identity $\binom{w}{k} = \binom{w}{k - 1} \rho_k(w)$ in $\mathbb{Q}$
for every $k \ge 1$ (holding unconditionally whether $\binom{w}{k}$ is zero or positive). -/
theorem subseqCount_cast_eq_mul_subseqRatio {w : List α} {k : ℕ} (hk : 1 ≤ k) :
    (w.subseqCount k : ℚ) = (w.subseqCount (k - 1) : ℚ) * w.subseqRatio k := by
  rcases Nat.eq_zero_or_pos (w.subseqCount k) with hz | hpos
  · rw [hz, subseqRatio_eq_zero_of_subseqCount_eq_zero hz]
    simp
  · have hprev : (w.subseqCount (k - 1) : ℚ) ≠ 0 := by
      exact_mod_cast (subseqCount_pos_of_le_of_pos (Nat.sub_le k 1) hpos).ne'
    rw [subseqRatio_of_pos hk hpos, mul_div_cancel₀ _ hprev]

/-- At $k = 1$, $\rho_1(w)$ counts the distinct letters occurring in $w$. -/
@[simp, grind =]
theorem subseqRatio_one (w : List α) :
    w.subseqRatio 1 = (w.alphabetFinset.card : ℚ) := by
  have h := subseqCount_cast_eq_mul_subseqRatio (w := w) (k := 1) le_rfl
  simpa using h.symm

/-- Reversing a word preserves $\rho_k$. -/
@[simp, grind =]
theorem subseqRatio_reverse (w : List α) (k : ℕ) :
    w.reverse.subseqRatio k = w.subseqRatio k := by
  simp only [subseqRatio_def, subseqCount_reverse]

/-- For every word $w$ and every $k \ge 1$, the log-concavity inequality
$\binom{w}{k - 1} \binom{w}{k + 1} \le \binom{w}{k}^2$ is equivalent to the ratio inequality
$\rho_{k + 1}(w) \le \rho_k(w)$. -/
theorem subseqCount_mul_le_sq_iff_subseqRatio_le {w : List α} {k : ℕ} (hk : 1 ≤ k) :
    w.subseqCount (k - 1) * w.subseqCount (k + 1) ≤ w.subseqCount k ^ 2 ↔
      w.subseqRatio (k + 1) ≤ w.subseqRatio k := by
  rcases Nat.eq_zero_or_pos (w.subseqCount k) with hk0 | hkpos
  · have hk1 : w.subseqCount (k + 1) = 0 := by
      by_contra hne
      exact absurd (subseqCount_pos_of_le_of_pos (Nat.le_succ k) (Nat.pos_of_ne_zero hne))
        (by simp [hk0])
    simp [hk0, hk1, subseqRatio_eq_zero_of_subseqCount_eq_zero]
  · rcases Nat.eq_zero_or_pos (w.subseqCount (k + 1)) with hk1_0 | hk1_pos
    · rw [hk1_0, mul_zero, subseqRatio_eq_zero_of_subseqCount_eq_zero hk1_0]
      exact ⟨fun _ ↦ subseqRatio_nonneg w k, fun _ ↦ Nat.zero_le _⟩
    · have hprev_pos : 0 < w.subseqCount (k - 1) :=
        subseqCount_pos_of_le_of_pos (Nat.sub_le k 1) hkpos
      have hkpos_q : (0 : ℚ) < (w.subseqCount k : ℚ) := by exact_mod_cast hkpos
      have hprev_q : (0 : ℚ) < (w.subseqCount (k - 1) : ℚ) := by exact_mod_cast hprev_pos
      rw [subseqRatio_of_pos (by omega) hk1_pos, Nat.add_sub_cancel,
        subseqRatio_of_pos hk hkpos, div_le_div_iff₀ hkpos_q hprev_q,
        mul_comm (w.subseqCount (k + 1) : ℚ), ← sq]
      exact_mod_cast Iff.rfl

/-- For $k \ge 1$, summing $\binom{w_\ell}{k - 1}$ over distinct letters $\ell$ of $w$ recovers
$\binom{w}{k}$. -/
theorem sum_letterTail_subseqCount_pred {w : List α} {k : ℕ} (hk : 1 ≤ k) :
    ∑ a ∈ w.alphabetFinset, (w.letterTail a).subseqCount (k - 1) = w.subseqCount k := by
  have h := (subseqCount_succ_eq_sum_letterTail w (k - 1)).symm
  rwa [Nat.sub_add_cancel hk] at h

/-- First equality of the weighted-average display $(\dagger)$: for $k \ge 1$ and
$\binom{w}{k} > 0$, the total weight $\sum_\ell \binom{w_\ell}{k - 1}$ is strictly positive and
$\rho_{k + 1}(w) = \left(\sum_\ell \binom{w_\ell}{k}\right) /
\left(\sum_\ell \binom{w_\ell}{k - 1}\right)$. -/
theorem subseqRatio_succ_eq_sum_div_sum {w : List α} {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < w.subseqCount k) :
    0 < ∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount (k - 1) : ℚ) ∧
      w.subseqRatio (k + 1) =
        (∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount k : ℚ)) /
          (∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount (k - 1) : ℚ)) := by
  have hnum : (∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount k : ℚ)) =
      (w.subseqCount (k + 1) : ℚ) := by
    exact_mod_cast (subseqCount_succ_eq_sum_letterTail w k).symm
  have hden : (∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount (k - 1) : ℚ)) =
      (w.subseqCount k : ℚ) := by
    exact_mod_cast sum_letterTail_subseqCount_pred hk
  refine ⟨by rw [hden]; exact_mod_cast hpos, ?_⟩
  rw [hnum, hden]
  rcases Nat.eq_zero_or_pos (w.subseqCount (k + 1)) with hk1_0 | hk1_pos
  · rw [subseqRatio_eq_zero_of_subseqCount_eq_zero hk1_0, hk1_0]
    simp
  · rw [subseqRatio_of_pos (by omega) hk1_pos, Nat.add_sub_cancel]

/-- Second equality of the weighted-average display $(\dagger)$: for $k \ge 1$ and
$\binom{w}{k} > 0$, the total weight $\sum_\ell \binom{w_\ell}{k - 1}$ is strictly positive and
$\rho_{k + 1}(w)$ equals the weighted average of $\rho_k(w_\ell)$ with weights
$\binom{w_\ell}{k - 1}$. -/
theorem subseqRatio_succ_eq_weighted_avg {w : List α} {k : ℕ} (hk : 1 ≤ k)
    (hpos : 0 < w.subseqCount k) :
    0 < ∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount (k - 1) : ℚ) ∧
      w.subseqRatio (k + 1) =
        (∑ a ∈ w.alphabetFinset,
            ((w.letterTail a).subseqCount (k - 1) : ℚ) * (w.letterTail a).subseqRatio k) /
          (∑ a ∈ w.alphabetFinset, ((w.letterTail a).subseqCount (k - 1) : ℚ)) := by
  obtain ⟨hden_pos, heq⟩ := subseqRatio_succ_eq_sum_div_sum hk hpos
  refine ⟨hden_pos, ?_⟩
  rw [heq]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ subseqCount_cast_eq_mul_subseqRatio hk

end SubseqRatio

/-! ### 2. Suffix Monotonicity of Consecutive Subsequence Ratios -/

section SuffixMonotonicity

/-- Algebraic weighted-average monotonicity: if a base sum has numerator $N \le W M$ over weight
$W$, and an additional term with numerator $N_a \le w_a M$ and weight $0 \le w_a \le W'$ (where
$0 < W + w_a$) has its value raised to $M$ and its weight increased to $W'$, the weighted average
cannot decrease. -/
private lemma weighted_avg_le_of_replace_and_increase_weight
    {N W N_a w_a W' M : ℚ}
    (hden : 0 < W + w_a) (hw_le : w_a ≤ W')
    (hN : N ≤ W * M) (hNa : N_a ≤ w_a * M) :
    (N + N_a) / (W + w_a) ≤ (N + W' * M) / (W + W') := by
  have hden' : 0 < W + W' := by linarith
  rw [div_le_div_iff₀ hden hden']
  have hstep1 : (N + N_a) * (W + W') ≤ (N + w_a * M) * (W + W') :=
    mul_le_mul_of_nonneg_right (by linarith) hden'.le
  have hdiff : 0 ≤ (N + W' * M) * (W + w_a) - (N + w_a * M) * (W + W') := by
    have hid : (N + W' * M) * (W + w_a) - (N + w_a * M) * (W + W') =
        (W' - w_a) * (W * M - N) := by ring
    rw [hid]
    exact mul_nonneg (by linarith) (by linarith)
  linarith

variable {α : Type*}

/-- Core induction step comparing $\rho_{m + 1}(v)$ with $\rho_{m + 1}(a :: v)$ for $m \ge 1$ once
suffix monotonicity of $\rho_m$ is known. -/
private lemma subseqRatio_succ_le_cons_of_ih {m : ℕ} (hm : 1 ≤ m)
    (ih : ∀ u x : List α, x.subseqRatio m ≤ (u ++ x).subseqRatio m)
    (a : α) (v : List α) :
    v.subseqRatio (m + 1) ≤ (a :: v).subseqRatio (m + 1) := by
  classical
  have hsuf_le : ∀ {x : List α}, x <:+ v → x.subseqRatio m ≤ v.subseqRatio m := by
    rintro x ⟨u, rfl⟩
    exact ih u x
  rcases eq_or_lt_of_le (subseqRatio_nonneg v (m + 1)) with hv0 | hv_pos
  · rw [← hv0]
    exact subseqRatio_nonneg (a :: v) (m + 1)
  · have hcnt_v1 : 0 < v.subseqCount (m + 1) := (subseqRatio_pos_iff.mp hv_pos).2
    have hcnt_v : 0 < v.subseqCount m :=
      subseqCount_pos_of_le_of_pos (Nat.le_succ m) hcnt_v1
    have hcnt_av : 0 < (a :: v).subseqCount m :=
      hcnt_v.trans_le ((suffix_cons a v).subseqCount_le m)
    let S : Finset α := v.alphabetFinset.erase a
    have haS : a ∉ S := Finset.notMem_erase a v.alphabetFinset
    have hav_alph : (a :: v).alphabetFinset = insert a S := by
      ext x
      simp [S]
    let f : List α → α → ℚ := fun w b ↦
      ((w.letterTail b).subseqCount (m - 1) : ℚ) * (w.letterTail b).subseqRatio m
    let g : List α → α → ℚ := fun w b ↦ ((w.letterTail b).subseqCount (m - 1) : ℚ)
    have hfg_eq : ∀ b ∈ S, f (a :: v) b = f v b ∧ g (a :: v) b = g v b := by
      intro b hb
      have hba : a ≠ b := Ne.symm (Finset.ne_of_mem_erase hb)
      simp only [f, g, letterTail_cons_of_ne hba, and_self]
    let N : ℚ := ∑ b ∈ S, f v b
    let W : ℚ := ∑ b ∈ S, g v b
    let M : ℚ := v.subseqRatio m
    let W' : ℚ := (v.subseqCount (m - 1) : ℚ)
    have hav_num : ∑ b ∈ (a :: v).alphabetFinset, f (a :: v) b = N + W' * M := by
      rw [hav_alph, Finset.sum_insert haS]
      have hhead : f (a :: v) a = W' * M := by simp [f, W', M]
      have hrest : ∑ b ∈ S, f (a :: v) b = N :=
        Finset.sum_congr rfl fun b hb ↦ (hfg_eq b hb).1
      linarith
    have hav_den : ∑ b ∈ (a :: v).alphabetFinset, g (a :: v) b = W + W' := by
      rw [hav_alph, Finset.sum_insert haS]
      have hhead : g (a :: v) a = W' := by simp [g, W']
      have hrest : ∑ b ∈ S, g (a :: v) b = W :=
        Finset.sum_congr rfl fun b hb ↦ (hfg_eq b hb).2
      linarith
    have hN_le : N ≤ W * M := by
      calc N = ∑ b ∈ S, g v b * (v.letterTail b).subseqRatio m := rfl
        _ ≤ ∑ b ∈ S, g v b * M := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hsuf_le (v.letterTail_isSuffix b)) (by positivity)
        _ = W * M := (Finset.sum_mul S (g v) M).symm
    obtain ⟨hv_den_pos, hv_avg⟩ := subseqRatio_succ_eq_weighted_avg hm hcnt_v
    obtain ⟨_, hav_avg⟩ := subseqRatio_succ_eq_weighted_avg hm hcnt_av
    rw [hv_avg, hav_avg]
    change (∑ b ∈ v.alphabetFinset, f v b) / (∑ b ∈ v.alphabetFinset, g v b) ≤
      (∑ b ∈ (a :: v).alphabetFinset, f (a :: v) b) /
        (∑ b ∈ (a :: v).alphabetFinset, g (a :: v) b)
    have hv_den_pos' : 0 < ∑ b ∈ v.alphabetFinset, g v b := hv_den_pos
    rw [hav_num, hav_den]
    by_cases hav_in : a ∈ v
    · have hv_alph : v.alphabetFinset = insert a S :=
        (Finset.insert_erase (mem_alphabetFinset.mpr hav_in)).symm
      have hv_num : ∑ b ∈ v.alphabetFinset, f v b = f v a + N := by
        rw [hv_alph, Finset.sum_insert haS]
      have hv_den : ∑ b ∈ v.alphabetFinset, g v b = g v a + W := by
        rw [hv_alph, Finset.sum_insert haS]
      have hden_pos : 0 < W + g v a := by linarith
      have hwa_le : g v a ≤ W' := by
        dsimp only [g, W']
        exact_mod_cast (v.letterTail_isSuffix a).subseqCount_le (m - 1)
      have hNa_le : f v a ≤ g v a * M :=
        mul_le_mul_of_nonneg_left (hsuf_le (v.letterTail_isSuffix a)) (by positivity)
      rw [hv_num, hv_den, add_comm (f v a) N, add_comm (g v a) W]
      exact weighted_avg_le_of_replace_and_increase_weight hden_pos hwa_le hN_le hNa_le
    · have hv_alph : v.alphabetFinset = S :=
        (Finset.erase_eq_of_notMem (mt mem_alphabetFinset.mp hav_in)).symm
      have hv_num : ∑ b ∈ v.alphabetFinset, f v b = N := by rw [hv_alph]
      have hv_den : ∑ b ∈ v.alphabetFinset, g v b = W := by rw [hv_alph]
      have hden_pos : 0 < W + 0 := by linarith
      have hW'_nonneg : 0 ≤ W' := by positivity
      rw [hv_num, hv_den]
      simpa using weighted_avg_le_of_replace_and_increase_weight
        (N := N) (W := W) (N_a := 0) (w_a := 0) (W' := W') (M := M)
        hden_pos hW'_nonneg hN_le (by simp)

/-- Left-append monotonicity of $\rho_k$: for all words $u, v$ and every $k \in \mathbb{N}$,
$\rho_k(v) \le \rho_k(u \mathbin{+\!\!+} v)$. -/
theorem subseqRatio_le_append_left (u v : List α) (k : ℕ) :
    v.subseqRatio k ≤ (u ++ v).subseqRatio k := by
  induction k generalizing u v with
  | zero => simp
  | succ m ih =>
    have hcons : ∀ (a : α) (x : List α), x.subseqRatio (m + 1) ≤ (a :: x).subseqRatio (m + 1) := by
      intro a x
      cases m with
      | zero =>
        simp only [Nat.zero_add, subseqRatio_one, Nat.cast_le]
        exact card_alphabetFinset_le_cons a x
      | succ n =>
        exact subseqRatio_succ_le_cons_of_ih (Nat.succ_pos n) (fun p q ↦ ih p q) a x
    induction u with
    | nil => simp
    | cons a u' ihu =>
      simpa only [cons_append] using ihu.trans (hcons a (u' ++ v))

/-- Prepending a single letter cannot decrease $\rho_k$. -/
theorem subseqRatio_le_cons (a : α) (v : List α) (k : ℕ) :
    v.subseqRatio k ≤ (a :: v).subseqRatio k := by
  simpa using subseqRatio_le_append_left [a] v k

/-- If $w = u \mathbin{+\!\!+} v$ for words $u$ and $v$, then $\rho_k(v) \le \rho_k(w)$. -/
theorem subseqRatio_le_of_eq_append {w u v : List α} (hw : w = u ++ v) (k : ℕ) :
    v.subseqRatio k ≤ w.subseqRatio k := by
  subst hw
  exact subseqRatio_le_append_left u v k

/-- Every suffix $v$ of $w$ satisfies $\rho_k(v) \le \rho_k(w)$. -/
theorem IsSuffix.subseqRatio_le {v w : List α} (h : v <:+ w) (k : ℕ) :
    v.subseqRatio k ≤ w.subseqRatio k := by
  obtain ⟨u, rfl⟩ := h
  exact subseqRatio_le_append_left u v k

/-- Right-append monotonicity of $\rho_k$ via reversal symmetry:
$\rho_k(v) \le \rho_k(v \mathbin{+\!\!+} u)$. -/
theorem subseqRatio_le_append_right (v u : List α) (k : ℕ) :
    v.subseqRatio k ≤ (v ++ u).subseqRatio k := by
  rw [← subseqRatio_reverse v k, ← subseqRatio_reverse (v ++ u) k, reverse_append]
  exact subseqRatio_le_append_left u.reverse v.reverse k

/-- Every prefix $v$ of $w$ satisfies $\rho_k(v) \le \rho_k(w)$. -/
theorem IsPrefix.subseqRatio_le {v w : List α} (h : v <+: w) (k : ℕ) :
    v.subseqRatio k ≤ w.subseqRatio k := by
  obtain ⟨u, rfl⟩ := h
  exact subseqRatio_le_append_right v u k

end SuffixMonotonicity

/-! ### 3. Chase's Log-Concavity Theorem, Unimodality, and Concrete Witnesses -/

section MainTheorem

variable {α : Type*}

/-- Antitonicity of consecutive subsequence ratios: for every word $w$ and every $k \ge 1$,
$\rho_{k + 1}(w) \le \rho_k(w)$. -/
theorem subseqRatio_succ_le (w : List α) {k : ℕ} (hk : 1 ≤ k) :
    w.subseqRatio (k + 1) ≤ w.subseqRatio k := by
  rcases Nat.eq_zero_or_pos (w.subseqCount k) with hk0 | hkpos
  · have hk1 : w.subseqCount (k + 1) = 0 := by
      by_contra hne
      exact absurd (subseqCount_pos_of_le_of_pos (Nat.le_succ k) (Nat.pos_of_ne_zero hne))
        (by simp [hk0])
    rw [subseqRatio_eq_zero_of_subseqCount_eq_zero hk1]
    exact subseqRatio_nonneg w k
  · obtain ⟨hden_pos, havg⟩ := subseqRatio_succ_eq_weighted_avg hk hkpos
    rw [havg, div_le_iff₀ hden_pos, mul_comm (w.subseqRatio k), Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    exact mul_le_mul_of_nonneg_left ((w.letterTail_isSuffix a).subseqRatio_le k) (by positivity)

/-- Chase's log-concavity inequality for word subsequence counts: for every word $w$ and every
$k \ge 1$, $\binom{w}{k - 1} \binom{w}{k + 1} \le \binom{w}{k}^2$. -/
theorem mul_subseqCount_le_sq (w : List α) {k : ℕ} (hk : 1 ≤ k) :
    w.subseqCount (k - 1) * w.subseqCount (k + 1) ≤ w.subseqCount k ^ 2 :=
  (subseqCount_mul_le_sq_iff_subseqRatio_le hk).mpr (w.subseqRatio_succ_le hk)

/-- Shifted index-free form of Chase's log-concavity inequality:
$\binom{w}{k} \binom{w}{k + 2} \le \binom{w}{k + 1}^2$ for all $k \in \mathbb{N}$. -/
theorem mul_subseqCount_add_two_le_sq (w : List α) (k : ℕ) :
    w.subseqCount k * w.subseqCount (k + 2) ≤ w.subseqCount (k + 1) ^ 2 :=
  w.mul_subseqCount_le_sq (k := k + 1) (Nat.succ_pos k)

/-- Pointwise log-concavity `IsLogConcaveAt` of `w.subseqCount` at every $k \ge 1$. -/
theorem isLogConcaveAt_subseqCount (w : List α) {k : ℕ} (hk : 1 ≤ k) :
    IsLogConcaveAt w.subseqCount k :=
  isLogConcaveAt_iff.mpr ⟨hk, w.mul_subseqCount_le_sq hk⟩

/-- Global log-concavity `IsLogConcaveSeq` of the infinite subsequence-count sequence
$k \mapsto \binom{w}{k}$. -/
theorem isLogConcaveSeq_subseqCount (w : List α) :
    IsLogConcaveSeq w.subseqCount :=
  fun _ hk ↦ w.isLogConcaveAt_subseqCount hk

/-- Nonnegativity of the signed log-concavity discriminant $\Delta_k(\binom{w}{\cdot})$ at every
index $k \in \mathbb{N}$. -/
theorem natLogConcaveDiscr_subseqCount_nonneg (w : List α) (k : ℕ) :
    0 ≤ natLogConcaveDiscr w.subseqCount k :=
  (isLogConcaveSeq_iff_natLogConcaveDiscr_nonneg w.subseqCount).mp
    (w.isLogConcaveSeq_subseqCount) k

/-- Every finite prefix of `w.subseqCount` satisfies `IsLogConcaveFin`. -/
theorem isLogConcaveFin_subseqCount (w : List α) (n : ℕ) :
    IsLogConcaveFin (fun i : Fin n ↦ w.subseqCount i) :=
  (w.isLogConcaveSeq_subseqCount).isLogConcaveFin n

/-- Every finite prefix of `w.subseqCount` has no internal zeros (`HasNoInternalZerosFin`). -/
theorem hasNoInternalZerosFin_subseqCount (w : List α) (n : ℕ) :
    HasNoInternalZerosFin (fun i : Fin n ↦ w.subseqCount i) := by
  rw [hasNoInternalZerosFin_iff]
  intro i j k _ hjk _ hk_pos
  exact subseqCount_pos_of_le_of_pos (Fin.le_iff_val_le_val.mp hjk) hk_pos

/-- Unimodality of every nonempty finite prefix of the subsequence-count sequence
$i \mapsto \binom{w}{i}$, deduced from log-concavity and absence of internal zeros. -/
theorem isUnimodalFin_subseqCount (w : List α) {n : ℕ} (hn : 0 < n) :
    IsUnimodalFin (fun i : Fin n ↦ w.subseqCount i) := by
  have hlc_z : IsLogConcaveFin (fun i : Fin n ↦ (w.subseqCount i : ℤ)) :=
    ((isLogConcaveSeq_natCast_iff (R := ℤ) w.subseqCount).mpr
      w.isLogConcaveSeq_subseqCount).isLogConcaveFin n
  have hnoz_z : HasNoInternalZerosFin (fun i : Fin n ↦ (w.subseqCount i : ℤ)) := by
    rw [hasNoInternalZerosFin_iff]
    intro i j k hij hjk hai hak
    have hai' : 0 < w.subseqCount i := by exact_mod_cast hai
    have hak' : 0 < w.subseqCount k := by exact_mod_cast hak
    exact_mod_cast hasNoInternalZerosFin_iff.mp (w.hasNoInternalZerosFin_subseqCount n)
      hij hjk hai' hak'
  have huni_z : IsUnimodalFin (fun i : Fin n ↦ (w.subseqCount i : ℤ)) :=
    hlc_z.isUnimodalFin hn (fun _ ↦ Nat.cast_nonneg _) hnoz_z
  obtain ⟨m, hm⟩ := isUnimodalFin_iff.mp huni_z
  rw [isModeOfFin_iff] at hm
  refine isUnimodalFin_iff.mpr ⟨m, isModeOfFin_iff.mpr ⟨fun i j hij hjk ↦ ?_,
    fun i j hmi hij ↦ ?_⟩⟩
  · exact_mod_cast hm.1 i j hij hjk
  · exact_mod_cast hm.2 i j hmi hij

/-- Unimodality of the full support subsequence-count profile
$(\binom{w}{0}, \binom{w}{1}, \dots, \binom{w}{|w|}) : \mathrm{Fin}\,(|w| + 1) \to \mathbb{N}$. -/
theorem isUnimodalFin_subseqCount_support (w : List α) :
    IsUnimodalFin (fun i : Fin (w.length + 1) ↦ w.subseqCount i) :=
  w.isUnimodalFin_subseqCount (Nat.succ_pos w.length)

end MainTheorem

/-! ### 4. Concrete Intended-Domain and Sharpness Witnesses -/

section Witnesses

/-- Concrete profile of the alternating repeated-letter word $w = [0, 1, 0, 1]$: its subsequence
counts are $(1, 2, 4, 4, 1, 0)$, strictly smaller than $\binom{4}{1} = 4$ and $\binom{4}{2} = 6$,
exhibiting equality $\Delta_1 = 0$ at $k = 1$, strict log-concavity $\Delta_2 = 8 > 0$ at $k = 2$,
and strict suffix-ratio growth $\rho_2([1, 0, 1]) = 3/2 < 2 = \rho_2([0, 1, 0, 1])$. -/
theorem alternating_four_subseq_witness :
    let w : List ℕ := [0, 1, 0, 1]
    let v : List ℕ := [1, 0, 1]
    w.subseqCount 0 = 1 ∧
      w.subseqCount 1 = 2 ∧
      w.subseqCount 2 = 4 ∧
      w.subseqCount 3 = 4 ∧
      w.subseqCount 4 = 1 ∧
      w.subseqCount 5 = 0 ∧
      natLogConcaveDiscr w.subseqCount 1 = 0 ∧
      IsStrictLogConcaveAt w.subseqCount 2 ∧
      v <:+ w ∧
      v.subseqRatio 2 = 3 / 2 ∧
      w.subseqRatio 2 = 2 ∧
      v.subseqRatio 2 < w.subseqRatio 2 := by
  dsimp only
  have hc0 : ([0, 1, 0, 1] : List ℕ).subseqCount 0 = 1 := by simp
  have hc1 : ([0, 1, 0, 1] : List ℕ).subseqCount 1 = 2 := by
    rw [subseqCount_eq_card_subseqFinset]; decide
  have hc2 : ([0, 1, 0, 1] : List ℕ).subseqCount 2 = 4 := by
    rw [subseqCount_eq_card_subseqFinset]; decide
  have hc3 : ([0, 1, 0, 1] : List ℕ).subseqCount 3 = 4 := by
    rw [subseqCount_eq_card_subseqFinset]; decide
  have hc4 : ([0, 1, 0, 1] : List ℕ).subseqCount 4 = 1 := by
    rw [subseqCount_eq_card_subseqFinset]; decide
  have hc5 : ([0, 1, 0, 1] : List ℕ).subseqCount 5 = 0 :=
    subseqCount_eq_zero_of_length_lt (by decide)
  have hv1 : ([1, 0, 1] : List ℕ).subseqCount 1 = 2 := by
    rw [subseqCount_eq_card_subseqFinset]; decide
  have hv2 : ([1, 0, 1] : List ℕ).subseqCount 2 = 3 := by
    rw [subseqCount_eq_card_subseqFinset]; decide
  have hdisc1 : natLogConcaveDiscr ([0, 1, 0, 1] : List ℕ).subseqCount 1 = 0 := by
    rw [natLogConcaveDiscr_succ, hc0, hc1, hc2]; norm_num
  have hslc2 : IsStrictLogConcaveAt ([0, 1, 0, 1] : List ℕ).subseqCount 2 := by
    rw [isStrictLogConcaveAt_iff, hc1, hc2, hc3]; omega
  have hsuf : ([1, 0, 1] : List ℕ) <:+ [0, 1, 0, 1] := ⟨[0], rfl⟩
  have hrv : ([1, 0, 1] : List ℕ).subseqRatio 2 = 3 / 2 := by
    rw [subseqRatio_of_pos (by omega) (by omega), hv2]
    change (3 : ℚ) / (([1, 0, 1] : List ℕ).subseqCount 1 : ℚ) = 3 / 2
    rw [hv1]
    norm_num
  have hrw : ([0, 1, 0, 1] : List ℕ).subseqRatio 2 = 2 := by
    rw [subseqRatio_of_pos (by omega) (by omega), hc2]
    change (4 : ℚ) / (([0, 1, 0, 1] : List ℕ).subseqCount 1 : ℚ) = 2
    rw [hc1]
    norm_num
  exact ⟨hc0, hc1, hc2, hc3, hc4, hc5, hdisc1, hslc2, hsuf, hrv, hrw, by linarith⟩

/-- Sharpness of both the index hypothesis $1 \le k$ (under truncated natural subtraction at
$k = 0$ on $w = [0, 1]$) and log-concavity vs ultra-log-concavity of order $|w|$ (on the repeated
word $w = [0, 0]$, whose count profile $(1, 1, 1)$ is log-concave yet not ultra-log-concave of
order $2$). -/
theorem subseqCount_sharpness_witnesses :
    (¬ ([0, 1] : List ℕ).subseqCount (0 - 1) * ([0, 1] : List ℕ).subseqCount (0 + 1) ≤
        ([0, 1] : List ℕ).subseqCount 0 ^ 2) ∧
    (IsLogConcaveFin (fun i : Fin 3 ↦ (([0, 0] : List ℕ).subseqCount i : ℤ)) ∧
      ¬ IsUltraLogConcaveFin (fun i : Fin 3 ↦ (([0, 0] : List ℕ).subseqCount i : ℤ))) := by
  have h01_1 : ([0, 1] : List ℕ).subseqCount 1 = 2 := by
    rw [subseqCount_eq_card_subseqFinset]; decide
  have hk0 : ¬ ([0, 1] : List ℕ).subseqCount (0 - 1) * ([0, 1] : List ℕ).subseqCount (0 + 1) ≤
      ([0, 1] : List ℕ).subseqCount 0 ^ 2 := by
    simp [h01_1]
  have hlc : IsLogConcaveFin (fun i : Fin 3 ↦ (([0, 0] : List ℕ).subseqCount i : ℤ)) :=
    ((isLogConcaveSeq_natCast_iff (R := ℤ) ([0, 0] : List ℕ).subseqCount).mpr
      ([0, 0] : List ℕ).isLogConcaveSeq_subseqCount).isLogConcaveFin 3
  have h00_1 : ([0, 0] : List ℕ).subseqCount 1 = 1 := by
    rw [subseqCount_eq_card_subseqFinset]; decide
  have h00_2 : ([0, 0] : List ℕ).subseqCount 2 = 1 := by
    rw [subseqCount_eq_card_subseqFinset]; decide
  have hnot_ulc : ¬ IsUltraLogConcaveFin
      (fun i : Fin 3 ↦ (([0, 0] : List ℕ).subseqCount i : ℤ)) := by
    intro hulc
    have hstep := isUltraLogConcaveFin_iff.mp hulc 0 (le_refl 2)
    change ((Nat.choose 2 1 : ℤ) ^ 2) *
        ((([0, 0] : List ℕ).subseqCount 0 : ℤ) * (([0, 0] : List ℕ).subseqCount 2 : ℤ)) ≤
      (Nat.choose 2 0 : ℤ) * (Nat.choose 2 2 : ℤ) *
        ((([0, 0] : List ℕ).subseqCount 1 : ℤ) ^ 2) at hstep
    rw [subseqCount_zero, h00_1, h00_2] at hstep
    norm_num [Nat.choose] at hstep
  exact ⟨hk0, hlc, hnot_ulc⟩

end Witnesses

end List
