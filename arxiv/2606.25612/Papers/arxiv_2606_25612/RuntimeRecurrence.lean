module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Runtime Recurrence Analysis (Lemma 2.2)

This module formalizes the divide-and-conquer runtime recurrence of Algorithm `Direachability`
(`lem:runtime`, `main.tex:592-633`):

* `direachRecurrence` and `direachRecurrenceNat`: the recurrence
  `W(2^(k+1)) = 2 * W(2^k) + MM(|S|, 2^k)` with base `W(1) = MM(|S|, 1)` (`main.tex:601-603`).
* `direachRecurrence_eq` and `direachRecurrence_le_paper_sum`: exact unrolling and the paper's
  upper bound `Eq. (2.3)` (`eq:reach-recurs`, `main.tex:608`).
* `source_split_rpow_le` and `source_split_chunks_le`: the source-splitting inequality
  `n^σ ≤ 2^j * (n / 2^j)^σ` (`main.tex:610` footnote) and its exact integer ceiling chunk count.
* `lem_runtime` and `lem_runtime_polylog`: solving the recurrence for any exponent `τ ≥ 2`
  (with or without polylogarithmic overhead), yielding `O(n^τ log n + n · |S|)` (`main.tex:595`).
* `pow_clog_two_lt_two_mul`: power-of-two padding factor `< 2` (`main.tex:514` footnote).
* `exists_polylog_le_const_mul_rpow`: absorbing any polylogarithmic factor `(Nat.log 2 n + 1)^d`
  into `C * n^ε` for all `n ≥ 1` and `ε > 0`.
-/

public section

namespace Papers.arxiv_2606_25612

/-! ### Divide-and-conquer recurrence and unrolling -/

/-- Real-valued runtime recurrence of Algorithm `Direachability` on `2^k` vertices with `a`
sources and rectangular matrix multiplication cost `MM a b` (`main.tex:601-603`). -/
@[expose] def direachRecurrence (MM : ℕ → ℕ → ℝ) (a : ℕ) : ℕ → ℝ
  | 0 => MM a 1
  | k + 1 => 2 * direachRecurrence MM a k + MM a (2 ^ k)

/-- Natural-number runtime recurrence of Algorithm `Direachability` on `2^k` vertices with `a`
sources and rectangular matrix multiplication cost `MM a b` (`main.tex:601-603`). -/
@[expose] def direachRecurrenceNat (MM : ℕ → ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => MM a 1
  | k + 1 => 2 * direachRecurrenceNat MM a k + MM a (2 ^ k)

@[simp] theorem direachRecurrence_zero (MM : ℕ → ℕ → ℝ) (a : ℕ) :
    direachRecurrence MM a 0 = MM a 1 := rfl

@[simp] theorem direachRecurrence_succ (MM : ℕ → ℕ → ℝ) (a k : ℕ) :
    direachRecurrence MM a (k + 1) = 2 * direachRecurrence MM a k + MM a (2 ^ k) := rfl

@[simp] theorem direachRecurrenceNat_zero (MM : ℕ → ℕ → ℕ) (a : ℕ) :
    direachRecurrenceNat MM a 0 = MM a 1 := rfl

@[simp] theorem direachRecurrenceNat_succ (MM : ℕ → ℕ → ℕ) (a k : ℕ) :
    direachRecurrenceNat MM a (k + 1) = 2 * direachRecurrenceNat MM a k + MM a (2 ^ k) := rfl

/-- Exact cast compatibility between `direachRecurrenceNat` and `direachRecurrence`. -/
theorem direachRecurrenceNat_cast (MM : ℕ → ℕ → ℕ) (a k : ℕ) :
    (direachRecurrenceNat MM a k : ℝ) =
      direachRecurrence (fun x y ↦ (MM x y : ℝ)) a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [direachRecurrenceNat_succ, direachRecurrence_succ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, ih]

/-- Exact unrolling of `direachRecurrence` (`main.tex:605-609`):
`W(2^k) = ∑_{j=1}^k 2^(j-1) · MM(a, 2^(k-j)) + 2^k · MM(a, 1)`. -/
theorem direachRecurrence_eq (MM : ℕ → ℕ → ℝ) (a : ℕ) :
    ∀ k : ℕ, direachRecurrence MM a k =
      (∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ (j - 1) * MM a (2 ^ (k - j))) +
        (2 : ℝ) ^ k * MM a 1
  | 0 => by simp
  | k + 1 => by
    rw [direachRecurrence_succ, direachRecurrence_eq MM a k]
    have hshift :
        ∑ j ∈ Finset.Icc 1 (k + 1), (2 : ℝ) ^ (j - 1) * MM a (2 ^ (k + 1 - j)) =
          MM a (2 ^ k) +
            ∑ j ∈ Finset.Icc 1 k, 2 * ((2 : ℝ) ^ (j - 1) * MM a (2 ^ (k - j))) := by
      have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
      congr 1
      refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · intro j hj
        refine ⟨j + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have h1 : j - 1 = (j - 2) + 1 := by omega
        have h1' : (j - 1) - 1 = j - 2 := by omega
        have h2 : k + 1 - j = k - (j - 1) := by omega
        rw [h2, h1', h1, pow_succ']
        ring
    rw [hshift, ← Finset.mul_sum, pow_succ']
    ring

/-- Exact unrolling of `direachRecurrenceNat` in `ℕ`. -/
theorem direachRecurrenceNat_eq (MM : ℕ → ℕ → ℕ) (a : ℕ) :
    ∀ k : ℕ, direachRecurrenceNat MM a k =
      (∑ j ∈ Finset.Icc 1 k, 2 ^ (j - 1) * MM a (2 ^ (k - j))) + 2 ^ k * MM a 1 := by
  intro k
  have h := direachRecurrence_eq (fun x y ↦ (MM x y : ℝ)) a k
  rw [← direachRecurrenceNat_cast] at h
  exact_mod_cast h

/-- Paper Eq. `(2.3)` (`eq:reach-recurs`, `main.tex:608`) upper bound with `2^j` in place of
`2^(j-1)`. -/
theorem direachRecurrence_le_paper_sum {MM : ℕ → ℕ → ℝ} (hMM : ∀ x y, 0 ≤ MM x y)
    (a k : ℕ) :
    direachRecurrence MM a k ≤
      (∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ j * MM a (2 ^ (k - j))) +
        (2 : ℝ) ^ k * MM a 1 := by
  rw [direachRecurrence_eq]
  gcongr with j hj
  · exact hMM a (2 ^ (k - j))
  · norm_num
  · exact Nat.sub_le j 1

/-! ### Source-splitting inequality and exact chunk count -/

/-- Footnote of `main.tex:610`: for `0 ≤ σ ≤ 1`, `j ≤ k`, `n = 2^k`, and `b = 2^(k - j)`,
we have `n^σ ≤ 2^j · b^σ`. -/
theorem source_split_rpow_le {σ : ℝ} (hσ1 : σ ≤ 1) {k j : ℕ} (hjk : j ≤ k) :
    ((2 ^ k : ℕ) : ℝ) ^ σ ≤ (2 : ℝ) ^ j * ((2 ^ (k - j) : ℕ) : ℝ) ^ σ := by
  have hsplit : (2 ^ k : ℕ) = 2 ^ j * 2 ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjk]
  rw [hsplit, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  have h2j : ((2 ^ j : ℕ) : ℝ) ^ σ ≤ (2 : ℝ) ^ j := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    calc ((2 : ℝ) ^ j) ^ σ ≤ ((2 : ℝ) ^ j) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 hσ1
      _ = (2 : ℝ) ^ j := Real.rpow_one _
  exact mul_le_mul_of_nonneg_right h2j (by positivity)

/-- Ceiling chunk-count version of `source_split_rpow_le`: splitting `a ≤ ⌈(2^k)^σ⌉` sources
into chunks of size `c = ⌈(2^(k-j))^σ⌉ ≥ 1` requires at most `2^j` chunks. -/
theorem source_split_chunks_le {σ : ℝ} (hσ1 : σ ≤ 1) {k j a : ℕ} (hjk : j ≤ k)
    (ha : a ≤ Nat.ceil (((2 ^ k : ℕ) : ℝ) ^ σ)) :
    let c := Nat.ceil (((2 ^ (k - j) : ℕ) : ℝ) ^ σ)
    1 ≤ c ∧ a ≤ 2 ^ j * c ∧ (a + c - 1) / c ≤ 2 ^ j := by
  intro c
  have hc1 : 1 ≤ c := by
    change 1 ≤ Nat.ceil _
    have hpos : (0 : ℝ) < ((2 ^ (k - j) : ℕ) : ℝ) ^ σ := by positivity
    exact Nat.ceil_pos.mpr hpos
  have ha_le : a ≤ 2 ^ j * c := by
    have hreal : ((2 ^ k : ℕ) : ℝ) ^ σ ≤ ((2 ^ j * c : ℕ) : ℝ) := by
      calc ((2 ^ k : ℕ) : ℝ) ^ σ
          ≤ (2 : ℝ) ^ j * ((2 ^ (k - j) : ℕ) : ℝ) ^ σ := source_split_rpow_le hσ1 hjk
        _ ≤ (2 : ℝ) ^ j * (c : ℝ) := by
            exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
        _ = ((2 ^ j * c : ℕ) : ℝ) := by push_cast; ring
    exact ha.trans (Nat.ceil_le.mpr hreal)
  have hdiv : (a + c - 1) / c ≤ 2 ^ j := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < c)]
    rw [Nat.mul_comm c (2 ^ j)]
    omega
  exact ⟨hc1, ha_le, hdiv⟩

/-! ### Lemma 2.2 (`lem:runtime`, `main.tex:594-633`) -/

/-- General polylogarithmic-overhead version of **Lemma 2.2** (`lem:runtime`, `main.tex:594-633`):
if rectangular matrix multiplication of `⌈b^σ⌉ × b` by `b × b` costs at most
`C · b^τ · (log₂ b + 1)^d` for `τ ≥ 2` and `σ ≤ 1`, and `a × b` by `b × b` is reduced by
splitting rows into chunks of size `c`, then for `a ≤ ⌈(2^k)^σ⌉`:
`direachRecurrence MM a k ≤ C · (2^k)^τ · (k + 1)^d · k + (2^k) · MM a 1`. -/
theorem lem_runtime_polylog {MM : ℕ → ℕ → ℝ} {σ τ C : ℝ} {d k a : ℕ}
    (hσ1 : σ ≤ 1) (hτ2 : 2 ≤ τ) (hC : 0 ≤ C)
    (hMM_nonneg : ∀ x y, 0 ≤ MM x y)
    (hMM_split : ∀ x b c : ℕ, 1 ≤ c →
      MM x b ≤ (((x + c - 1) / c : ℕ) : ℝ) * MM c b)
    (hMM_rect : ∀ b : ℕ, 1 ≤ b →
      MM (Nat.ceil ((b : ℝ) ^ σ)) b ≤
        C * (b : ℝ) ^ τ * ((Nat.log 2 b + 1 : ℕ) : ℝ) ^ d)
    (ha : a ≤ Nat.ceil (((2 ^ k : ℕ) : ℝ) ^ σ)) :
    direachRecurrence MM a k ≤
      C * ((2 ^ k : ℕ) : ℝ) ^ τ * ((k + 1 : ℕ) : ℝ) ^ d * (k : ℝ) +
        ((2 ^ k : ℕ) : ℝ) * MM a 1 := by
  have hsum := direachRecurrence_le_paper_sum hMM_nonneg a k
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      (2 : ℝ) ^ j * MM a (2 ^ (k - j)) ≤
        C * ((2 ^ k : ℕ) : ℝ) ^ τ * ((k + 1 : ℕ) : ℝ) ^ d := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    obtain ⟨hc1, _, hchunks⟩ := source_split_chunks_le hσ1 hj.2 ha
    set b : ℕ := 2 ^ (k - j)
    set c : ℕ := Nat.ceil ((b : ℝ) ^ σ)
    have hb1 : 1 ≤ b := Nat.one_le_two_pow
    have hlogb : Nat.log 2 b + 1 ≤ k + 1 := by
      have : Nat.log 2 (2 ^ (k - j)) = k - j := Nat.log_pow (by decide) (k - j)
      change Nat.log 2 (2 ^ (k - j)) + 1 ≤ k + 1
      rw [this]; omega
    have hsplit : MM a b ≤ (2 : ℝ) ^ j * MM c b := by
      calc MM a b ≤ (((a + c - 1) / c : ℕ) : ℝ) * MM c b := hMM_split a b c hc1
        _ ≤ ((2 ^ j : ℕ) : ℝ) * MM c b :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hchunks) (hMM_nonneg c b)
        _ = (2 : ℝ) ^ j * MM c b := by push_cast; rfl
    have hrect : MM c b ≤ C * (b : ℝ) ^ τ * ((k + 1 : ℕ) : ℝ) ^ d := by
      calc MM c b ≤ C * (b : ℝ) ^ τ * ((Nat.log 2 b + 1 : ℕ) : ℝ) ^ d := hMM_rect b hb1
        _ ≤ C * (b : ℝ) ^ τ * ((k + 1 : ℕ) : ℝ) ^ d := by
            gcongr
    have hpow : (2 : ℝ) ^ j * ((2 : ℝ) ^ j * (b : ℝ) ^ τ) ≤ ((2 ^ k : ℕ) : ℝ) ^ τ := by
      have hbk : (2 ^ k : ℕ) = 2 ^ j * b := by
        dsimp only [b]; rw [← pow_add, Nat.add_sub_of_le hj.2]
      rw [hbk, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      have h2jτ : (2 : ℝ) ^ j * (2 : ℝ) ^ j ≤ ((2 ^ j : ℕ) : ℝ) ^ τ := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        calc (2 : ℝ) ^ j * (2 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ (2 : ℝ) := by
              rw [Real.rpow_two]; ring
          _ ≤ ((2 : ℝ) ^ j) ^ τ := Real.rpow_le_rpow_of_exponent_le h1 hτ2
      calc (2 : ℝ) ^ j * ((2 : ℝ) ^ j * (b : ℝ) ^ τ)
          = ((2 : ℝ) ^ j * (2 : ℝ) ^ j) * (b : ℝ) ^ τ := by ring
        _ ≤ ((2 ^ j : ℕ) : ℝ) ^ τ * (b : ℝ) ^ τ :=
            mul_le_mul_of_nonneg_right h2jτ (by positivity)
    calc (2 : ℝ) ^ j * MM a b
        ≤ (2 : ℝ) ^ j * ((2 : ℝ) ^ j * MM c b) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ ≤ (2 : ℝ) ^ j * ((2 : ℝ) ^ j * (C * (b : ℝ) ^ τ * ((k + 1 : ℕ) : ℝ) ^ d)) := by
          gcongr
      _ = C * ((2 : ℝ) ^ j * ((2 : ℝ) ^ j * (b : ℝ) ^ τ)) * ((k + 1 : ℕ) : ℝ) ^ d := by ring
      _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ τ * ((k + 1 : ℕ) : ℝ) ^ d := by
          gcongr
  calc direachRecurrence MM a k
      ≤ (∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ j * MM a (2 ^ (k - j))) + (2 : ℝ) ^ k * MM a 1 := hsum
    _ ≤ (∑ _j ∈ Finset.Icc 1 k, C * ((2 ^ k : ℕ) : ℝ) ^ τ * ((k + 1 : ℕ) : ℝ) ^ d) +
          (2 : ℝ) ^ k * MM a 1 := by
        exact add_le_add_left (Finset.sum_le_sum fun j hj ↦ hterm j hj) _
    _ = C * ((2 ^ k : ℕ) : ℝ) ^ τ * ((k + 1 : ℕ) : ℝ) ^ d * (k : ℝ) +
          ((2 ^ k : ℕ) : ℝ) * MM a 1 := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        ring

/-- **Lemma 2.2 (`lem:runtime`, `main.tex:594-633`)** in the paper's exact `O(n^τ log n + n · |S|)`
form (zero extra polylog factor, `MM a 1 ≤ C₀ * a`):
`W(2^k) ≤ C · (2^k)^τ · k + C₀ · 2^k · a`. -/
theorem lem_runtime {MM : ℕ → ℕ → ℝ} {σ τ C C₀ : ℝ} {k a : ℕ}
    (hσ1 : σ ≤ 1) (hτ2 : 2 ≤ τ) (hC : 0 ≤ C)
    (hMM_nonneg : ∀ x y, 0 ≤ MM x y)
    (hMM_base : MM a 1 ≤ C₀ * (a : ℝ))
    (hMM_split : ∀ x b c : ℕ, 1 ≤ c →
      MM x b ≤ (((x + c - 1) / c : ℕ) : ℝ) * MM c b)
    (hMM_rect : ∀ b : ℕ, 1 ≤ b → MM (Nat.ceil ((b : ℝ) ^ σ)) b ≤ C * (b : ℝ) ^ τ)
    (ha : a ≤ Nat.ceil (((2 ^ k : ℕ) : ℝ) ^ σ)) :
    direachRecurrence MM a k ≤
      C * ((2 ^ k : ℕ) : ℝ) ^ τ * (k : ℝ) + C₀ * ((2 ^ k : ℕ) : ℝ) * (a : ℝ) := by
  have h := lem_runtime_polylog (d := 0) hσ1 hτ2 hC hMM_nonneg hMM_split
    (fun b hb ↦ by simpa only [pow_zero, mul_one] using hMM_rect b hb) ha
  simp only [pow_zero, mul_one] at h
  have hbase : ((2 ^ k : ℕ) : ℝ) * MM a 1 ≤ C₀ * ((2 ^ k : ℕ) : ℝ) * (a : ℝ) := by
    calc ((2 ^ k : ℕ) : ℝ) * MM a 1
        ≤ ((2 ^ k : ℕ) : ℝ) * (C₀ * (a : ℝ)) :=
          mul_le_mul_of_nonneg_left hMM_base (by positivity)
      _ = C₀ * ((2 ^ k : ℕ) : ℝ) * (a : ℝ) := by ring
  linarith

/-! ### Power-of-two padding and polylogarithmic absorption -/

/-- Footnote of `main.tex:514`: padding `n ≥ 1` to `2 ^ Nat.clog 2 n` yields a power of two in
`[n, 2 * n)`. -/
theorem pow_clog_two_bounds {n : ℕ} (hn : 1 ≤ n) :
    n ≤ 2 ^ Nat.clog 2 n ∧ 2 ^ Nat.clog 2 n < 2 * n := by
  refine ⟨Nat.le_pow_clog (by decide) n, ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · decide
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hn2
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < n)
    have heq : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      have hp : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
      conv_lhs => rw [hp, pow_succ']
    omega

/-- Any power of `(Nat.log 2 n + 1)` is bounded by `C * n^ε` uniformly for all `n ≥ 1`
(absorbing polylogarithmic factors into `n^ε`). -/
theorem exists_polylog_le_const_mul_rpow (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ d ≤ C * (n : ℝ) ^ ε := by
  let δ : ℝ := ε / (d + 1 : ℕ)
  have hδ : 0 < δ := by positivity
  have hlog_le : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ x ^ δ / δ := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h1 : δ * Real.log x ≤ x ^ δ := by
      calc δ * Real.log x ≤ Real.exp (δ * Real.log x) := by
            linarith [Real.add_one_le_exp (δ * Real.log x)]
        _ = Real.exp (Real.log x * δ) := by ring_nf
        _ = x ^ δ := (Real.rpow_def_of_pos hx0 δ).symm
    exact (le_div_iff₀ hδ).mpr (by linarith)
  refine ⟨((1 / (Real.log 2 * δ) + 1) ^ d), by positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2pos : (0 : ℝ) < ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by positivity
    have h := Real.log_le_log h2pos hpow
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  have hstep : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (1 / (Real.log 2 * δ) + 1) * (n : ℝ) ^ δ := by
    have hxn : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ.le
    have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) ^ δ / δ := hlog_le (n : ℝ) hn1
    have hdiv : Real.log (n : ℝ) / Real.log 2 ≤ (1 / (Real.log 2 * δ)) * (n : ℝ) ^ δ := by
      calc Real.log (n : ℝ) / Real.log 2
          ≤ ((n : ℝ) ^ δ / δ) / Real.log 2 := by gcongr
        _ = (1 / (Real.log 2 * δ)) * (n : ℝ) ^ δ := by ring
    push_cast
    linarith
  have hd_pow : ((n : ℝ) ^ δ) ^ d ≤ (n : ℝ) ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    dsimp only [δ]
    have hden : (0 : ℝ) < (d + 1 : ℕ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hdle : (d : ℝ) ≤ (d + 1 : ℕ) := by push_cast; linarith
    nlinarith
  calc ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ d
      ≤ ((1 / (Real.log 2 * δ) + 1) * (n : ℝ) ^ δ) ^ d := by
        exact pow_le_pow_left₀ (by positivity) hstep d
    _ = (1 / (Real.log 2 * δ) + 1) ^ d * ((n : ℝ) ^ δ) ^ d := mul_pow _ _ d
    _ ≤ (1 / (Real.log 2 * δ) + 1) ^ d * (n : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hd_pow (by positivity)

end Papers.arxiv_2606_25612
