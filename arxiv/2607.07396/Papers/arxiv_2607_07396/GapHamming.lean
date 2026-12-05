module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu,
   "Gap-Majority Lemmas in Communication Complexity", arXiv:2607.07396,
   https://arxiv.org/abs/2607.07396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07396.DisjointnessLB
public import CslibFrontier.Computability.Communication.Randomized

import CslibFrontier.Probability.Entropy.Fano
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gap-Hamming Lower Bound (Section 6.1)

This module formalizes Section 6.1 of Sawettamalya–Yu,
*Gap-Majority Lemmas in Communication Complexity* (`arXiv:2607.07396`):

- `ghInner`, `GapHammingRel`: the Gap-Hamming communication problem `GH_n`
  (`6x1-gap_hamming.tex:6-9`).
- `ghBlockA`, `ghBlockB`, `ghInner_block_eq`: the `4 k²`-coordinate block gadget mapping
  unique set-disjointness `UniqueDisj k` to inner product `± 2 k` (`6x1-gap_hamming.tex:31-51`).
- `ghDist`: the hard distribution on `(Fin n → Bool) × (Fin n → Bool)`.
- **Theorem 6.3 (`thm:GH_lb`, `6x1-gap_hamming.tex:21-24`)**: linear information and communication
  lower bounds `gap_hamming_info_lb`, `gap_hamming_comm_lb`, and `gap_hamming_ecomplexity_lb`
  (on `Cslib.Communication.PublicCoin.ecomplexity`).
-/

open scoped ENNReal BigOperators
open Cslib.Probability.PMF

namespace Papers.arxiv_2607_07396

public section

section GapHamming

open CommProtocol

/-- Inner product `⟨X, Y⟩ = ∑ i, sign (X i) * sign (Y i)` of two `{±1}`-valued vectors encoded as
`Fin n → Bool`. -/
@[expose] def ghInner {n : ℕ} (x y : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, sign (x i) * sign (y i)

/-- Pointwise identity `sign a * sign b = sign (a == b)`. -/
theorem sign_mul_sign_eq_beq (a b : Bool) : sign a * sign b = sign (a == b) := by
  cases a <;> cases b <;> norm_num [sign_true, sign_false]

/-- `ghInner x y` equals `sumFold (fun a b ↦ a == b) x y`. -/
theorem ghInner_eq_sumFold {n : ℕ} (x y : Fin n → Bool) :
    ghInner x y = sumFold (fun a b ↦ a == b) x y := by
  simp only [ghInner, sumFold_eq_sum, sign_mul_sign_eq_beq]

/-- **Gap-Hamming** (`GH_n`, `6x1-gap_hamming.tex:6-9`): distinguish `⟨X, Y⟩ ≥ 0.01 √n` (`true`)
from `⟨X, Y⟩ ≤ -0.01 √n` (`false`). -/
@[expose] def GapHammingRel (n : ℕ) : (Fin n → Bool) → (Fin n → Bool) → Bool → Prop :=
  GapMajRel (fun a b ↦ a == b) (1 / 100)

/-- Explicit inner-product characterization of `GapHammingRel n`. -/
theorem gapHammingRel_iff {n : ℕ} (x y : Fin n → Bool) (a : Bool) :
    GapHammingRel n x y a ↔
      ((1 / 100 : ℝ) * Real.sqrt n ≤ ghInner x y → a = true) ∧
      (ghInner x y ≤ -(1 / 100 : ℝ) * Real.sqrt n → a = false) := by
  simp only [GapHammingRel, gapMajRel_iff, ghInner_eq_sumFold, neg_mul]

/-! ### Block Gadget `D_block` (`6x1-gap_hamming.tex:31-51`) -/

/-- Alice's `4 k²`-coordinate block encoding of `X' : Finset (Fin k)`:
- on `[0, 3 k²)` indexed as `(l, j) ∈ Fin k × Fin (3 k)`: `-1` on `0 ≤ j < k` if `l ∈ X'`, else
  `-1` on `k ≤ j < 2 k`, and `+1` elsewhere;
- on `[3 k², 4 k²)`: `+1`. -/
@[expose] def ghBlockA (k : ℕ) (X : Finset (Fin k)) (r : Fin (4 * k ^ 2)) : Bool :=
  if h : r.val < 3 * k ^ 2 then
    let l : Fin k := ⟨r.val / (3 * k), by
      have hk : 0 < k := by nlinarith
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)⟩
    let j : ℕ := r.val % (3 * k)
    if l ∈ X then decide (k ≤ j) else decide (¬(k ≤ j ∧ j < 2 * k))
  else true

/-- Bob's `4 k²`-coordinate block encoding of `Y' : Finset (Fin k)`:
- on `[0, 3 k²)` indexed as `(l, j) ∈ Fin k × Fin (3 k)`: `-1` on `0 ≤ j < k` if `l ∈ Y'`, else
  `-1` on `2 k ≤ j < 3 k`, and `+1` elsewhere;
- on `[3 k², 4 k² - k)`: `+1`;
- on `[4 k² - k, 4 k²)`: `-1`. -/
@[expose] def ghBlockB (k : ℕ) (Y : Finset (Fin k)) (r : Fin (4 * k ^ 2)) : Bool :=
  if h : r.val < 3 * k ^ 2 then
    let l : Fin k := ⟨r.val / (3 * k), by
      have hk : 0 < k := by nlinarith
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)⟩
    let j : ℕ := r.val % (3 * k)
    if l ∈ Y then decide (k ≤ j) else decide (j < 2 * k)
  else if r.val < 4 * k ^ 2 - k then true else false

/-- Exact inner product of one `4 k²`-coordinate block:
`⟨ghBlockA k X, ghBlockB k Y⟩ = 4 k · #(X ∩ Y) - 2 k`. -/
theorem ghInner_block_eq_card {k : ℕ} (hk : 1 ≤ k) (X Y : Finset (Fin k)) :
    ghInner (ghBlockA k X) (ghBlockB k Y) = 4 * (k : ℝ) * ((X ∩ Y).card : ℝ) - 2 * k := by
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hsplit : 3 * k ^ 2 + (k ^ 2 - k) + k = 4 * k ^ 2 := by omega
  let e1 : Fin (3 * k ^ 2) ⊕ Fin (k ^ 2 - k) ⊕ Fin k ≃ Fin (4 * k ^ 2) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by omega : 3 * k ^ 2 + ((k ^ 2 - k) + k) = 4 * k ^ 2)))
  rw [ghInner, ← Equiv.sum_comp e1, Fintype.sum_sum_type, Fintype.sum_sum_type]
  -- Part 1: first `3 k²` coordinates, reindexed as `Fin k × Fin (3 k)`.
  have hpart1 : (∑ r : Fin (3 * k ^ 2),
      sign (ghBlockA k X (e1 (Sum.inl r))) * sign (ghBlockB k Y (e1 (Sum.inl r)))) =
      4 * (k : ℝ) * ((X ∩ Y).card : ℝ) - (k : ℝ) ^ 2 := by
    let e2 : Fin k × Fin (3 * k) ≃ Fin (3 * k ^ 2) :=
      finProdFinEquiv.trans (finCongr (by ring : k * (3 * k) = 3 * k ^ 2))
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
    have hrow (l : Fin k) :
        (∑ j : Fin (3 * k),
          sign (ghBlockA k X (e1 (Sum.inl (e2 (l, j))))) *
            sign (ghBlockB k Y (e1 (Sum.inl (e2 (l, j)))))) =
        if l ∈ X ∩ Y then 3 * (k : ℝ) else -(k : ℝ) := by
      have hval (j : Fin (3 * k)) :
          (e1 (Sum.inl (e2 (l, j)))).val = l.val * (3 * k) + j.val := by
        simp [e1, e2, finProdFinEquiv]; ring
      have hlt (j : Fin (3 * k)) : (e1 (Sum.inl (e2 (l, j)))).val < 3 * k ^ 2 := by
        rw [hval]; nlinarith [l.isLt, j.isLt]
      have hdiv (j : Fin (3 * k)) :
          (e1 (Sum.inl (e2 (l, j)))).val / (3 * k) = l.val := by
        rw [hval, mul_comm l.val (3 * k), Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt,
          add_zero]
      have hmod (j : Fin (3 * k)) :
          (e1 (Sum.inl (e2 (l, j)))).val % (3 * k) = j.val := by
        rw [hval, mul_comm l.val (3 * k), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hterm (j : Fin (3 * k)) :
          sign (ghBlockA k X (e1 (Sum.inl (e2 (l, j))))) *
            sign (ghBlockB k Y (e1 (Sum.inl (e2 (l, j))))) =
          sign (if l ∈ X then decide (k ≤ j.val) else decide (¬(k ≤ j.val ∧ j.val < 2 * k))) *
            sign (if l ∈ Y then decide (k ≤ j.val) else decide (j.val < 2 * k)) := by
        simp only [ghBlockA, ghBlockB, dite_eq_left (hlt j), hmod j]
        have hl_eq : (⟨(e1 (Sum.inl (e2 (l, j)))).val / (3 * k), by
            have hk0 : 0 < k := by omega
            exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith [hlt j])⟩ : Fin k) = l :=
          Fin.ext (hdiv j)
        rw [hl_eq]
      simp_rw [hterm]
      -- Partition `Fin (3 k)` into `[0, k)`, `[k, 2 k)`, `[2 k, 3 k)`.
      let e3 : Fin k ⊕ Fin k ⊕ Fin k ≃ Fin (3 * k) :=
        (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
          (finSumFinEquiv.trans (finCongr (by omega : k + (k + k) = 3 * k)))
      rw [← Equiv.sum_comp e3, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hs1 (u : Fin k) : (e3 (Sum.inl u)).val = u.val := by simp [e3]
      have hs2 (u : Fin k) : (e3 (Sum.inr (Sum.inl u))).val = k + u.val := by simp [e3]
      have hs3 (u : Fin k) : (e3 (Sum.inr (Sum.inr u))).val = 2 * k + u.val := by
        simp [e3]; omega
      simp_rw [hs1, hs2, hs3]
      by_cases hx : l ∈ X <;> by_cases hy : l ∈ Y
      · have hxy : l ∈ X ∩ Y := Finset.mem_inter.mpr ⟨hx, hy⟩
        simp only [hx, hy, hxy, ↓reduceIte]
        have c1 (u : Fin k) : ¬(k ≤ u.val) := by omega
        have c2 (u : Fin k) : k ≤ k + u.val := by omega
        have c3 (u : Fin k) : k ≤ 2 * k + u.val := by omega
        simp [c1, c2, c3]; ring
      · have hxy : l ∉ X ∩ Y := fun h ↦ hy (Finset.mem_inter.mp h).2
        simp only [hx, hy, hxy, ↓reduceIte]
        have c1 (u : Fin k) : ¬(k ≤ u.val) ∧ u.val < 2 * k := ⟨by omega, by omega⟩
        have c2 (u : Fin k) : k ≤ k + u.val ∧ k + u.val < 2 * k := ⟨by omega, by omega⟩
        have c3 (u : Fin k) : k ≤ 2 * k + u.val ∧ ¬(2 * k + u.val < 2 * k) :=
          ⟨by omega, by omega⟩
        simp [c1, c2, c3]
      · have hxy : l ∉ X ∩ Y := fun h ↦ hx (Finset.mem_inter.mp h).1
        simp only [hx, hy, hxy, ↓reduceIte]
        have c1 (u : Fin k) : ¬(k ≤ u.val) := by omega
        have c2 (u : Fin k) : k ≤ k + u.val ∧ k + u.val < 2 * k := ⟨by omega, by omega⟩
        have c3 (u : Fin k) : k ≤ 2 * k + u.val ∧ ¬(2 * k + u.val < 2 * k) :=
          ⟨by omega, by omega⟩
        simp [c1, c2, c3]
      · have hxy : l ∉ X ∩ Y := fun h ↦ hx (Finset.mem_inter.mp h).1
        simp only [hx, hy, hxy, ↓reduceIte]
        have c1 (u : Fin k) : ¬(k ≤ u.val) ∧ u.val < 2 * k := ⟨by omega, by omega⟩
        have c2 (u : Fin k) : k ≤ k + u.val ∧ k + u.val < 2 * k := ⟨by omega, by omega⟩
        have c3 (u : Fin k) : k ≤ 2 * k + u.val ∧ ¬(2 * k + u.val < 2 * k) :=
          ⟨by omega, by omega⟩
        simp [c1, c2, c3]
    simp_rw [hrow]
    trans ∑ l : Fin k, ((if l ∈ X ∩ Y then 4 * (k : ℝ) else 0) - (k : ℝ))
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs <;> ring
    · rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  -- Part 2: next `k² - k` coordinates are `(+1) * (+1) = +1`.
  have hpart2 : (∑ r : Fin (k ^ 2 - k),
      sign (ghBlockA k X (e1 (Sum.inr (Sum.inl r)))) *
        sign (ghBlockB k Y (e1 (Sum.inr (Sum.inl r))))) = (k : ℝ) ^ 2 - k := by
    have hterm (r : Fin (k ^ 2 - k)) :
        sign (ghBlockA k X (e1 (Sum.inr (Sum.inl r)))) *
          sign (ghBlockB k Y (e1 (Sum.inr (Sum.inl r)))) = 1 := by
      have hv : (e1 (Sum.inr (Sum.inl r))).val = 3 * k ^ 2 + r.val := by simp [e1]
      have hge : ¬((e1 (Sum.inr (Sum.inl r))).val < 3 * k ^ 2) := by omega
      have hlt : (e1 (Sum.inr (Sum.inl r))).val < 4 * k ^ 2 - k := by omega
      simp [ghBlockA, ghBlockB, hge, hlt]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hk2, Nat.cast_pow]
  -- Part 3: final `k` coordinates are `(+1) * (-1) = -1`.
  have hpart3 : (∑ r : Fin k,
      sign (ghBlockA k X (e1 (Sum.inr (Sum.inr r)))) *
        sign (ghBlockB k Y (e1 (Sum.inr (Sum.inr r))))) = -(k : ℝ) := by
    have hterm (r : Fin k) :
        sign (ghBlockA k X (e1 (Sum.inr (Sum.inr r)))) *
          sign (ghBlockB k Y (e1 (Sum.inr (Sum.inr r)))) = -1 := by
      have hv : (e1 (Sum.inr (Sum.inr r))).val = 3 * k ^ 2 + ((k ^ 2 - k) + r.val) := by
        simp [e1]
      have hge1 : ¬((e1 (Sum.inr (Sum.inr r))).val < 3 * k ^ 2) := by omega
      have hge2 : ¬((e1 (Sum.inr (Sum.inr r))).val < 4 * k ^ 2 - k) := by omega
      simp [ghBlockA, ghBlockB, hge1, hge2]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hpart1, hpart2, hpart3]
  ring

/-- On unique-disjointness inputs (`#(X ∩ Y) ≤ 1`),
`⟨ghBlockA k X, ghBlockB k Y⟩ = 2 k · DISJ(X, Y)`. -/
theorem ghInner_block_eq {k : ℕ} (hk : 1 ≤ k) {X Y : Finset (Fin k)}
    (huniq : (X ∩ Y).card ≤ 1) :
    ghInner (ghBlockA k X) (ghBlockB k Y) = 2 * (k : ℝ) * sign (UniqueDisj k X Y) := by
  rw [ghInner_block_eq_card hk X Y]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp huniq with h0 | h1
  · have hne : UniqueDisj k X Y = false :=
      uniqueDisj_eq_false_iff.mpr (Finset.card_eq_zero.mp h0)
    simp [h0, hne]
  · have hne : UniqueDisj k X Y = true :=
      uniqueDisj_eq_true_iff.mpr (Finset.card_pos.mp (by omega : 0 < (X ∩ Y).card))
    simp only [h1, hne, Nat.cast_one, mul_one, sign_true]
    ring

/-! ### Full Encoding for Arbitrary `n ≥ 1` and Theorem 6.3 (`thm:GH_lb`) -/

/-- Explicit block parameter `K = 83 · 28 · 10¹²` for the Gap-Hamming reduction, ensuring
`K / (28 · 10¹²) - 82 = 1`. -/
@[expose] def ghBlockK : ℕ := 2324000000000000

/-- Block length `4 K²` in the Gap-Hamming reduction. -/
abbrev ghBlockSize : ℕ := 4 * ghBlockK ^ 2

/-- Number of full `4 K²`-blocks fitting inside `n` coordinates. -/
abbrev ghNumBlocks (n : ℕ) : ℕ := n / ghBlockSize

/-- Block-parameterized Alice encoder from `n / (4 k²)` instances of `UniqueDisj k` into
`Fin n → Bool`, padding leftover coordinates with `+1` (`true`). -/
private def ghEncodeAGen (k : ℕ) (hk : 1 ≤ k) (n : ℕ)
    (xs : Fin (n / (4 * k ^ 2)) → Finset (Fin k)) (i : Fin n) : Bool :=
  if h : i.val < (n / (4 * k ^ 2)) * (4 * k ^ 2) then
    ghBlockA k
      (xs ⟨i.val / (4 * k ^ 2), (Nat.div_lt_iff_lt_mul (by nlinarith)).mpr h⟩)
      ⟨i.val % (4 * k ^ 2), Nat.mod_lt _ (by nlinarith)⟩
  else true

/-- Block-parameterized Bob encoder from `n / (4 k²)` instances of `UniqueDisj k` into
`Fin n → Bool`, padding leftover coordinates with alternating `+1, -1, +1, …`. -/
private def ghEncodeBGen (k : ℕ) (hk : 1 ≤ k) (n : ℕ)
    (ys : Fin (n / (4 * k ^ 2)) → Finset (Fin k)) (i : Fin n) : Bool :=
  if h : i.val < (n / (4 * k ^ 2)) * (4 * k ^ 2) then
    ghBlockB k
      (ys ⟨i.val / (4 * k ^ 2), (Nat.div_lt_iff_lt_mul (by nlinarith)).mpr h⟩)
      ⟨i.val % (4 * k ^ 2), Nat.mod_lt _ (by nlinarith)⟩
  else decide ((i.val - (n / (4 * k ^ 2)) * (4 * k ^ 2)) % 2 = 0)

/-- Alice's encoder from `t = ghNumBlocks n` instances of `UniqueDisj ghBlockK` into `Fin n → Bool`,
padding any leftover `n - t · 4 K²` coordinates with `+1` (`true`). -/
def ghEncodeA (n : ℕ) (xs : Fin (ghNumBlocks n) → Finset (Fin ghBlockK))
    (i : Fin n) : Bool :=
  ghEncodeAGen ghBlockK (by norm_num [ghBlockK]) n xs i

/-- Bob's encoder from `t = ghNumBlocks n` instances of `UniqueDisj ghBlockK` into `Fin n → Bool`,
padding any leftover `n - t · 4 K²` coordinates with alternating `+1, -1, +1, …`. -/
def ghEncodeB (n : ℕ) (ys : Fin (ghNumBlocks n) → Finset (Fin ghBlockK))
    (i : Fin n) : Bool :=
  ghEncodeBGen ghBlockK (by norm_num [ghBlockK]) n ys i

/-- Alternating `±1` sum of length `r` lies in `[0, 1]`. -/
private theorem sum_alternating_sign_bounds (r : ℕ) :
    0 ≤ (∑ j : Fin r, sign (decide (j.val % 2 = 0))) ∧
      (∑ j : Fin r, sign (decide (j.val % 2 = 0))) ≤ 1 := by
  have hrec : ∀ m : ℕ,
      (∑ j : Fin m, sign (decide (j.val % 2 = 0))) = if m % 2 = 0 then 0 else 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      by_cases hm : m % 2 = 0
      · have h1 : (m + 1) % 2 ≠ 0 := by omega
        simp [hm, h1]
      · have h1 : (m + 1) % 2 = 0 := by omega
        simp [hm, h1]
  rw [hrec r]
  split_ifs <;> norm_num

private theorem ghInner_encode_bounds_gen (k : ℕ) (hk : 1 ≤ k) (n : ℕ)
    (xs ys : Fin (n / (4 * k ^ 2)) → Finset (Fin k))
    (huniq : ∀ j : Fin (n / (4 * k ^ 2)), (xs j ∩ ys j).card ≤ 1) :
    2 * (k : ℝ) * sumFold (UniqueDisj k) xs ys ≤
        ghInner (ghEncodeAGen k hk n xs) (ghEncodeBGen k hk n ys) ∧
      ghInner (ghEncodeAGen k hk n xs) (ghEncodeBGen k hk n ys) ≤
        2 * (k : ℝ) * sumFold (UniqueDisj k) xs ys + 1 := by
  have hB : 0 < 4 * k ^ 2 := by nlinarith
  have hle : (n / (4 * k ^ 2)) * (4 * k ^ 2) ≤ n := Nat.div_mul_le_self n (4 * k ^ 2)
  let rem := n - (n / (4 * k ^ 2)) * (4 * k ^ 2)
  let e : Fin ((n / (4 * k ^ 2)) * (4 * k ^ 2)) ⊕ Fin rem ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : (n / (4 * k ^ 2)) * (4 * k ^ 2) + rem = n))
  rw [ghInner, ← Equiv.sum_comp e, Fintype.sum_sum_type]
  have hmain : (∑ i : Fin ((n / (4 * k ^ 2)) * (4 * k ^ 2)),
      sign (ghEncodeAGen k hk n xs (e (Sum.inl i))) *
        sign (ghEncodeBGen k hk n ys (e (Sum.inl i)))) =
      2 * (k : ℝ) * sumFold (UniqueDisj k) xs ys := by
    let e2 : Fin (n / (4 * k ^ 2)) × Fin (4 * k ^ 2) ≃
        Fin ((n / (4 * k ^ 2)) * (4 * k ^ 2)) := finProdFinEquiv
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type, sumFold_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ghInner_block_eq hk (huniq j), ghInner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hv : (e (Sum.inl (e2 (j, r)))).val = j.val * (4 * k ^ 2) + r.val := by
      simp [e, e2, finProdFinEquiv]; ring
    have hlt : (e (Sum.inl (e2 (j, r)))).val < (n / (4 * k ^ 2)) * (4 * k ^ 2) := by
      rw [hv]
      have hj : j.val + 1 ≤ n / (4 * k ^ 2) := j.isLt
      have hr : r.val < 4 * k ^ 2 := r.isLt
      nlinarith
    have hdiv : (e (Sum.inl (e2 (j, r)))).val / (4 * k ^ 2) = j.val := by
      rw [hv, mul_comm j.val (4 * k ^ 2), Nat.mul_add_div hB, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (e (Sum.inl (e2 (j, r)))).val % (4 * k ^ 2) = r.val := by
      rw [hv, mul_comm j.val (4 * k ^ 2), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    simp only [ghEncodeAGen, ghEncodeBGen, dite_eq_left hlt]
    have hj_eq : (⟨(e (Sum.inl (e2 (j, r)))).val / (4 * k ^ 2),
        (Nat.div_lt_iff_lt_mul hB).mpr hlt⟩ : Fin (n / (4 * k ^ 2))) = j := Fin.ext hdiv
    have hr_eq : (⟨(e (Sum.inl (e2 (j, r)))).val % (4 * k ^ 2),
        Nat.mod_lt _ hB⟩ : Fin (4 * k ^ 2)) = r := Fin.ext hmod
    rw [hj_eq, hr_eq]
  have hpad : (∑ i : Fin rem,
      sign (ghEncodeAGen k hk n xs (e (Sum.inr i))) *
        sign (ghEncodeBGen k hk n ys (e (Sum.inr i)))) =
      ∑ i : Fin rem, sign (decide (i.val % 2 = 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv : (e (Sum.inr i)).val = (n / (4 * k ^ 2)) * (4 * k ^ 2) + i.val := by simp [e]
    have hge : ¬((e (Sum.inr i)).val < (n / (4 * k ^ 2)) * (4 * k ^ 2)) := by omega
    rw [ghEncodeAGen, ghEncodeBGen, dite_eq_right hge, dite_eq_right hge, hv,
      Nat.add_sub_cancel_left, sign_true, one_mul]
  rw [hmain, hpad]
  have ⟨hp0, hp1⟩ := sum_alternating_sign_bounds rem
  exact ⟨by linarith, by linarith⟩

private theorem ghEncodeAGen_injective (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    Function.Injective (ghEncodeAGen k hk n) := by
  intro xs₁ xs₂ h
  funext j
  ext l
  have hB : 0 < 4 * k ^ 2 := by nlinarith
  have hlt1_raw : j.val * (4 * k ^ 2) + l.val * (3 * k) < (n / (4 * k ^ 2)) * (4 * k ^ 2) := by
    have h1 : j.val + 1 ≤ n / (4 * k ^ 2) := j.isLt
    have h2 : l.val + 1 ≤ k := l.isLt
    have h3 : l.val * (3 * k) < 4 * k ^ 2 := by nlinarith
    nlinarith
  have hlt : j.val * (4 * k ^ 2) + l.val * (3 * k) < n :=
    lt_of_lt_of_le hlt1_raw (Nat.div_mul_le_self n (4 * k ^ 2))
  let idx : Fin n := ⟨j.val * (4 * k ^ 2) + l.val * (3 * k), hlt⟩
  have hval := congrFun h idx
  have h2 : l.val * (3 * k) < 3 * k ^ 2 := by have := l.isLt; nlinarith
  have h2' : l.val * (3 * k) < 4 * k ^ 2 := by nlinarith
  have hdiv1 : idx.val / (4 * k ^ 2) = j.val := by
    dsimp only [idx]
    rw [mul_comm j.val (4 * k ^ 2), Nat.mul_add_div hB, Nat.div_eq_of_lt h2', add_zero]
  have hmod1 : idx.val % (4 * k ^ 2) = l.val * (3 * k) := by
    dsimp only [idx]
    rw [mul_comm j.val (4 * k ^ 2), Nat.mul_add_mod, Nat.mod_eq_of_lt h2']
  have hlt1 : idx.val < (n / (4 * k ^ 2)) * (4 * k ^ 2) := hlt1_raw
  simp only [ghEncodeAGen, dite_eq_left hlt1] at hval
  have hj_eq : (⟨idx.val / (4 * k ^ 2), (Nat.div_lt_iff_lt_mul hB).mpr hlt1⟩ :
      Fin (n / (4 * k ^ 2))) = j := Fin.ext hdiv1
  have hr_eq : (⟨idx.val % (4 * k ^ 2), Nat.mod_lt _ hB⟩ : Fin (4 * k ^ 2)) =
      ⟨l.val * (3 * k), h2'⟩ := Fin.ext hmod1
  rw [hj_eq, hr_eq] at hval
  simp only [ghBlockA, dite_eq_left h2] at hval
  have h3k : 0 < 3 * k := by omega
  have hl_eq : (⟨l.val * (3 * k) / (3 * k),
      (Nat.div_lt_iff_lt_mul h3k).mpr (by nlinarith)⟩ : Fin k) = l :=
    Fin.ext (Nat.mul_div_cancel l.val h3k)
  have hm_eq : l.val * (3 * k) % (3 * k) = 0 := Nat.mul_mod_left _ _
  rw [hl_eq, hm_eq] at hval
  have hk0 : ¬(k ≤ 0) := by omega
  by_cases h1 : l ∈ xs₁ j <;> by_cases h2s : l ∈ xs₂ j <;> simp [h1, h2s, hk0] at hval ⊢

private theorem ghEncodeBGen_injective (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    Function.Injective (ghEncodeBGen k hk n) := by
  intro ys₁ ys₂ h
  funext j
  ext l
  have hB : 0 < 4 * k ^ 2 := by nlinarith
  have hlt1_raw : j.val * (4 * k ^ 2) + l.val * (3 * k) < (n / (4 * k ^ 2)) * (4 * k ^ 2) := by
    have h1 : j.val + 1 ≤ n / (4 * k ^ 2) := j.isLt
    have h2 : l.val + 1 ≤ k := l.isLt
    have h3 : l.val * (3 * k) < 4 * k ^ 2 := by nlinarith
    nlinarith
  have hlt : j.val * (4 * k ^ 2) + l.val * (3 * k) < n :=
    lt_of_lt_of_le hlt1_raw (Nat.div_mul_le_self n (4 * k ^ 2))
  let idx : Fin n := ⟨j.val * (4 * k ^ 2) + l.val * (3 * k), hlt⟩
  have hval := congrFun h idx
  have h2 : l.val * (3 * k) < 3 * k ^ 2 := by have := l.isLt; nlinarith
  have h2' : l.val * (3 * k) < 4 * k ^ 2 := by nlinarith
  have hdiv1 : idx.val / (4 * k ^ 2) = j.val := by
    dsimp only [idx]
    rw [mul_comm j.val (4 * k ^ 2), Nat.mul_add_div hB, Nat.div_eq_of_lt h2', add_zero]
  have hmod1 : idx.val % (4 * k ^ 2) = l.val * (3 * k) := by
    dsimp only [idx]
    rw [mul_comm j.val (4 * k ^ 2), Nat.mul_add_mod, Nat.mod_eq_of_lt h2']
  have hlt1 : idx.val < (n / (4 * k ^ 2)) * (4 * k ^ 2) := hlt1_raw
  simp only [ghEncodeBGen, dite_eq_left hlt1] at hval
  have hj_eq : (⟨idx.val / (4 * k ^ 2), (Nat.div_lt_iff_lt_mul hB).mpr hlt1⟩ :
      Fin (n / (4 * k ^ 2))) = j := Fin.ext hdiv1
  have hr_eq : (⟨idx.val % (4 * k ^ 2), Nat.mod_lt _ hB⟩ : Fin (4 * k ^ 2)) =
      ⟨l.val * (3 * k), h2'⟩ := Fin.ext hmod1
  rw [hj_eq, hr_eq] at hval
  simp only [ghBlockB, dite_eq_left h2] at hval
  have h3k : 0 < 3 * k := by omega
  have hl_eq : (⟨l.val * (3 * k) / (3 * k),
      (Nat.div_lt_iff_lt_mul h3k).mpr (by nlinarith)⟩ : Fin k) = l :=
    Fin.ext (Nat.mul_div_cancel l.val h3k)
  have hm_eq : l.val * (3 * k) % (3 * k) = 0 := Nat.mul_mod_left _ _
  rw [hl_eq, hm_eq] at hval
  have hk0 : ¬(k ≤ 0) := by omega
  have h2k : 0 < 2 * k := by omega
  by_cases h1 : l ∈ ys₁ j <;> by_cases h2s : l ∈ ys₂ j <;> simp [h1, h2s, hk0, h2k] at hval ⊢

/-- On unique-disjointness block tuples, `ghInner (ghEncodeA n xs) (ghEncodeB n ys)` equals
`2 K · sumFold (UniqueDisj K) xs ys` up to an additive error in `[0, 1]`. -/
theorem ghInner_encode_bounds (n : ℕ)
    (xs ys : Fin (ghNumBlocks n) → Finset (Fin ghBlockK))
    (huniq : ∀ j : Fin (ghNumBlocks n), (xs j ∩ ys j).card ≤ 1) :
    2 * (ghBlockK : ℝ) * sumFold (UniqueDisj ghBlockK) xs ys ≤
        ghInner (ghEncodeA n xs) (ghEncodeB n ys) ∧
      ghInner (ghEncodeA n xs) (ghEncodeB n ys) ≤
        2 * (ghBlockK : ℝ) * sumFold (UniqueDisj ghBlockK) xs ys + 1 :=
  ghInner_encode_bounds_gen ghBlockK (by norm_num [ghBlockK]) n xs ys huniq

/-- Small-`n` hard distribution for `1 ≤ n < ghBlockSize`: Alice receives the constant vector
`fun _ ↦ b` for `b ~ Unif(Bool)` and Bob receives the all-`true` vector. -/
@[expose] noncomputable def ghSmallDist (n : ℕ) : PMF ((Fin n → Bool) × (Fin n → Bool)) :=
  (uniformOfFintype Bool).map fun b ↦ (fun _ ↦ b, fun _ ↦ true)

/-- Hard distribution `D_GH` for **Theorem 6.3** (`thm:GH_lb`, `6x1-gap_hamming.tex:31-51`) for
every `n ≥ 1`: uses the `4 K²`-block product distribution `D_block^t` when `n ≥ 4 K²` and
`ghSmallDist n` when `1 ≤ n < 4 K²`. -/
@[expose] noncomputable def ghDist (n : ℕ) : PMF ((Fin n → Bool) × (Fin n → Bool)) :=
  if ghBlockSize ≤ n then
    (prodPMF (disjDist ghBlockK (by norm_num [ghBlockK])) (ghNumBlocks n)).map
      fun xy ↦ (ghEncodeA n xy.1, ghEncodeB n xy.2)
  else ghSmallDist n

/-- For `1 ≤ n`, any protocol solving `GapHammingRel n` with probability `≥ 0.99` over
`ghSmallDist n` has internal information cost `≥ 1 / 3`. -/
private theorem ghSmallDist_info_lb {n : ℕ} (hn : 1 ≤ n)
    (π : CommProtocol (Fin n → Bool) (Fin n → Bool) Bool)
    (hcorr : (99 / 100 : ℝ) ≤ π.successProb (ghSmallDist n) (GapHammingRel n)) :
    (1 / 3 : ℝ) ≤ π.infoCost (ghSmallDist n) := by
  classical
  set ν := π.fullLaw (ghSmallDist n)
  let i₀ : Fin n := ⟨0, by omega⟩
  -- `π.outOf ω = ω.1 i₀` whenever `GapHammingRel n` holds on the support of `ν`.
  have herr_bit : (ν.toOuterMeasure {ω | π.outOf ω ≠ ω.1 i₀}).toReal ≤ 1 / 100 := by
    have herr_gh : π.errorProb (ghSmallDist n) (GapHammingRel n) ≤ 1 / 100 :=
      (π.errorProb_le_iff_successProb_ge (ghSmallDist n) (GapHammingRel n) (1 / 100)).mpr
        (by linarith)
    refine le_trans ?_ herr_gh
    rw [CommProtocol.errorProb_eq_toOuterMeasure, toOuterMeasure_toReal_eq_sum_ite,
      toOuterMeasure_toReal_eq_sum_ite]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases h0 : ν ω = 0
    · dsimp only [ν] at h0 ⊢; simp [h0]
    · have hsupp : (ω.1, ω.2.1) ∈ (ghSmallDist n).support := by
        rw [PMF.mem_support_iff]
        intro hxy; apply h0
        dsimp only [ν]; rw [π.fullLaw_apply, hxy, zero_mul, zero_mul, zero_mul]
      rw [ghSmallDist, PMF.mem_support_map_iff] at hsupp
      rcases hsupp with ⟨b, _, hbeq⟩
      rcases Prod.mk.inj hbeq with ⟨hx, hy⟩
      have hinner : ghInner ω.1 ω.2.1 = (n : ℝ) * sign b := by
        rw [ghInner, ← hx, ← hy]
        simp only [sign_true, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      have hsq_le : Real.sqrt n ≤ n := by
        have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = n := Real.sqrt_sq (by linarith)
      have himp : GapHammingRel n ω.1 ω.2.1 (π.outOf ω) → π.outOf ω = ω.1 i₀ := by
        intro hgh
        rw [gapHammingRel_iff, hinner] at hgh
        rw [← hx]
        cases b
        · exact hgh.2 (by simp only [sign_false]; nlinarith)
        · exact hgh.1 (by simp only [sign_true]; nlinarith)
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (himp (by simpa using h2)) h1
      · rw [mul_zero, mul_one]; exact ENNReal.toReal_nonneg
      · exact le_rfl
  -- `I(X ; M | Y, R) = H(X | Y, R) - H(X | M, Y, R) = 1 - H(X | M, Y, R, A) ≥ 1 - H(b | A)`.
  have hH_prior : conditionalEntropy (ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1)) = 1 := by
    let P := π.pubDist.bind fun pub ↦
      (uniformOfFintype Bool).map fun b ↦ (((fun _ : Fin n ↦ true), pub), fun _ : Fin n ↦ b)
    have hmap : (ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1)) = P := by
      have hstep : (ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1)) =
          (ghSmallDist n).bind fun xy ↦ π.pubDist.map fun pub ↦ ((xy.2, pub), xy.1) :=
        CommProtocol.map_fullLaw_of_inputs_pub π (ghSmallDist n) (fun x y pub ↦ ((y, pub), x))
      rw [hstep, ghSmallDist, PMF.bind_map]
      ext z
      simp only [P, PMF.bind_apply, PMF.map_apply, Function.comp_apply, tsum_fintype,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        split_ifs <;> ring
    have hPfst : P.map Prod.fst = π.pubDist.map fun pub ↦ (fun _ : Fin n ↦ true, pub) := by
      simp only [P, PMF.map_bind, PMF.map_comp]
      have hc (pub : π.Pub) :
          (uniformOfFintype Bool).map (Prod.fst ∘ fun b ↦ (((fun _ : Fin n ↦ true), pub),
            fun _ : Fin n ↦ b)) = PMF.pure (fun _ : Fin n ↦ true, pub) := by
        exact PMF.map_const (uniformOfFintype Bool) (fun _ : Fin n ↦ true, pub)
      simp_rw [hc]; rfl
    have hPsnd : P.map Prod.snd = (uniformOfFintype Bool).map fun b (_ : Fin n) ↦ b := by
      simp only [P, PMF.map_bind, PMF.map_comp]
      have hc (pub : π.Pub) :
          (uniformOfFintype Bool).map (Prod.snd ∘ fun b ↦ (((fun _ : Fin n ↦ true), pub),
            fun _ : Fin n ↦ b)) = (uniformOfFintype Bool).map fun b (_ : Fin n) ↦ b := rfl
      simp_rw [hc, PMF.bind_const]
    have hPind : entropy P = entropy (P.map Prod.fst) + entropy (P.map Prod.snd) := by
      have hPprod : P = (P.map Prod.fst).bind fun c ↦ (P.map Prod.snd).map (c, ·) := by
        rw [hPfst, hPsnd, PMF.bind_map]
        simp only [P, PMF.map_comp]; rfl
      have hMI0 : mutualInfo P = 0 := by
        rw [hPprod]; exact mutualInfo_bind_map_prodMk _ _
      have hid : (fun t : ((Fin n → Bool) × π.Pub) × (Fin n → Bool) ↦ (t.1, t.2)) = id :=
        funext fun ⟨_, _⟩ ↦ rfl
      have hMI_eq : mutualInfo P = entropy (P.map Prod.fst) + entropy (P.map Prod.snd) -
          entropy P := by
        simpa only [hid, PMF.map_id] using mutualInfo_map P Prod.fst Prod.snd
      linarith
    have hinj : Function.Injective (fun (b : Bool) (_ : Fin n) ↦ b) := fun b₁ b₂ h ↦
      congrFun h i₀
    rw [hmap, conditionalEntropy, hPind, add_sub_cancel_left, hPsnd,
      entropy_map_of_injective _ hinj, entropy_uniform, Fintype.card_bool, Nat.cast_ofNat,
      Real.logb_self_eq_one one_lt_two]
  have hMI_sub : condMutualInfo (ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) =
      1 - conditionalEntropy (ν.map fun ω ↦ ((π.transcriptOf ω, ω.2.1, ω.2.2.1), ω.1)) := by
    rw [condMutualInfo_map, conditionalEntropy, ← hH_prior, conditionalEntropy]
    have e1 : entropy (ν.map fun ω ↦ ((π.transcriptOf ω, ω.2.1, ω.2.2.1), ω.1)) =
        entropy (ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) :=
      entropy_map_eq_of_comp ν
        (F := fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω))
        (G := fun ω ↦ ((π.transcriptOf ω, ω.2.1, ω.2.2.1), ω.1))
        (e := fun t : ((Fin n → Bool) × π.Pub) × (Fin n → Bool) × π.Transcript ↦
          ((t.2.2, t.1.1, t.1.2), t.2.1))
        (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e2 : entropy ((ν.map fun ω ↦ ((π.transcriptOf ω, ω.2.1, ω.2.2.1), ω.1)).map Prod.fst) =
        entropy (ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), π.transcriptOf ω)) := by
      rw [PMF.map_comp]
      exact entropy_map_eq_of_comp ν
        (F := fun ω ↦ ((ω.2.1, ω.2.2.1), π.transcriptOf ω))
        (G := Prod.fst ∘ fun ω ↦ ((π.transcriptOf ω, ω.2.1, ω.2.2.1), ω.1))
        (e := fun t : ((Fin n → Bool) × π.Pub) × π.Transcript ↦ (t.2, t.1.1, t.1.2))
        (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e3 : entropy ((ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1)).map Prod.fst) =
        entropy (ν.map fun ω ↦ (ω.2.1, ω.2.2.1)) := by
      rw [PMF.map_comp]; rfl
    rw [e1, e2, e3]; ring
  -- `I(X ; A | M, Y, R) = 0` gives `H(X | M, Y, R) = H(X | M, Y, R, A) ≤ H(X | A) = H(X i₀ | A)`.
  have hzero := condMutualInfo_X_out_eq_zero π (ghSmallDist n)
  have hH_add_out : conditionalEntropy (ν.map fun ω ↦ ((π.transcriptOf ω, ω.2.1, ω.2.2.1), ω.1)) =
      conditionalEntropy (ν.map fun ω ↦
        (((π.transcriptOf ω, ω.2.1, ω.2.2.1), π.outOf ω), ω.1)) := by
    dsimp only [ν] at hzero ⊢
    rw [condMutualInfo_map] at hzero
    rw [conditionalEntropy, conditionalEntropy, PMF.map_comp, PMF.map_comp]
    dsimp only [Function.comp_def]
    have e1 : entropy ((π.fullLaw (ghSmallDist n)).map fun ω ↦
          (((π.transcriptOf ω, ω.2.1, ω.2.2.1), π.outOf ω), ω.1)) =
        entropy ((π.fullLaw (ghSmallDist n)).map fun ω ↦
          ((π.transcriptOf ω, ω.2.1, ω.2.2.1), ω.1, π.outOf ω)) :=
      entropy_map_eq_of_comp (π.fullLaw (ghSmallDist n))
        (F := fun ω ↦ ((π.transcriptOf ω, ω.2.1, ω.2.2.1), ω.1, π.outOf ω))
        (G := fun ω ↦ (((π.transcriptOf ω, ω.2.1, ω.2.2.1), π.outOf ω), ω.1))
        (e := fun t : (π.Transcript × (Fin n → Bool) × π.Pub) × (Fin n → Bool) × Bool ↦
          ((t.1, t.2.2), t.2.1))
        (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    linarith
  have hH_le_out :
      conditionalEntropy (ν.map fun ω ↦ (((π.transcriptOf ω, ω.2.1, ω.2.2.1), π.outOf ω), ω.1)) ≤
        conditionalEntropy (ν.map fun ω ↦ (π.outOf ω, ω.1)) := by
    have h := conditionalEntropy_map_fst_ge
      (ν.map fun ω ↦ (((π.transcriptOf ω, ω.2.1, ω.2.2.1), π.outOf ω), ω.1)) Prod.snd
    rwa [PMF.map_comp] at h
  have hH_bit : conditionalEntropy (ν.map fun ω ↦ (π.outOf ω, ω.1)) =
      conditionalEntropy (ν.map fun ω ↦ (π.outOf ω, ω.1 i₀)) := by
    rw [conditionalEntropy, conditionalEntropy, PMF.map_comp, PMF.map_comp]
    dsimp only [Function.comp_def]
    have e1 : entropy (ν.map fun ω ↦ (π.outOf ω, ω.1)) =
        entropy (ν.map fun ω ↦ (π.outOf ω, ω.1 i₀)) :=
      entropy_map_eq_of_comp ν
        (F := fun ω ↦ (π.outOf ω, ω.1 i₀)) (G := fun ω ↦ (π.outOf ω, ω.1))
        (e := fun p : Bool × Bool ↦ (p.1, fun _ : Fin n ↦ p.2))
        (fun p₁ p₂ h ↦ Prod.ext (Prod.mk.inj h).1 (congrFun (Prod.mk.inj h).2 i₀))
        (fun ω hω ↦ by
          have hsupp : (ω.1, ω.2.1) ∈ (ghSmallDist n).support := by
            rw [PMF.mem_support_iff] at hω ⊢
            intro hxy; apply hω
            dsimp only [ν]; rw [π.fullLaw_apply, hxy, zero_mul, zero_mul, zero_mul]
          rw [ghSmallDist, PMF.mem_support_map_iff] at hsupp
          rcases hsupp with ⟨b, _, hbeq⟩
          rcases Prod.mk.inj hbeq with ⟨hx, _⟩
          rw [← hx])
    rw [e1]
  have hfano : conditionalEntropy (ν.map fun ω ↦ (π.outOf ω, ω.1 i₀)) ≤
      Real.binEntropy ((ν.toOuterMeasure {ω | π.outOf ω ≠ ω.1 i₀}).toReal) / Real.log 2 := by
    have h := conditionalEntropy_map_le_binEntropy_add_mul_logb ν
      (fun ω ↦ ω.1 i₀) (fun ω ↦ π.outOf ω) id
    have hcard : Real.logb 2 ((Fintype.card Bool : ℝ) - 1) = 0 := by
      rw [Fintype.card_bool]; norm_num
    rw [hcard, mul_zero, add_zero] at h
    exact h
  have hbin := binEntropy_div_log_two_le
    ((ν.toOuterMeasure {ω | π.outOf ω ≠ ω.1 i₀}).toReal) ENNReal.toReal_nonneg (by linarith)
  have hsq : (49 / 100 : ℝ) ^ 2 ≤
      ((ν.toOuterMeasure {ω | π.outOf ω ≠ ω.1 i₀}).toReal - 1 / 2) ^ 2 := by nlinarith
  have hnn : 0 ≤ condMutualInfo (ν.map fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1, π.transcriptOf ω)) :=
    condMutualInfo_nonneg _
  rw [infoCost_eq_add]
  linarith

/-- Pull a protocol on `Fin n → Bool` back to `t` copies of `Finset (Fin ghBlockK)` via
`(ghEncodeA n, ghEncodeB n)`. -/
private def pullbackGH (n : ℕ) (π : CommProtocol (Fin n → Bool) (Fin n → Bool) Bool) :
    CommProtocol (Fin (ghNumBlocks n) → Finset (Fin ghBlockK))
      (Fin (ghNumBlocks n) → Finset (Fin ghBlockK)) Bool where
  rounds := π.rounds
  Msg := π.Msg
  Pub := π.Pub
  PrivA := π.PrivA
  PrivB := π.PrivB
  pubDist := π.pubDist
  privADist := π.privADist
  privBDist := π.privBDist
  speaker := π.speaker
  sendA t prev xs := π.sendA t prev (ghEncodeA n xs)
  sendB t prev ys := π.sendB t prev (ghEncodeB n ys)
  out m ys := π.out m (ghEncodeB n ys)

/-- **Theorem 6.3 (`thm:GH_lb`, `6x1-gap_hamming.tex:21-24`) — information lower bound**: for every
`n ≥ 1`, any communication protocol solving `GapHammingRel n` with probability `≥ 0.99` over
`ghDist n` has internal information cost `IC(π) ≥ n / (12 * ghBlockK ^ 2)`. -/
theorem gap_hamming_info_lb {n : ℕ} (hn : 1 ≤ n)
    (π : CommProtocol (Fin n → Bool) (Fin n → Bool) Bool)
    (hcorr : (99 / 100 : ℝ) ≤ π.successProb (ghDist n) (GapHammingRel n)) :
    (n : ℝ) / (12 * (ghBlockK : ℝ) ^ 2) ≤ π.infoCost (ghDist n) := by
  classical
  by_cases hbig : ghBlockSize ≤ n
  · have hμ : ghDist n =
        (prodPMF (disjDist ghBlockK (by norm_num [ghBlockK])) (ghNumBlocks n)).map
          fun xy ↦ (ghEncodeA n xy.1, ghEncodeB n xy.2) := ite_eq_left hbig
    rw [hμ] at hcorr ⊢
    let μD := disjDist ghBlockK (by norm_num [ghBlockK])
    let t := ghNumBlocks n
    have ht : 1 ≤ t := Nat.div_pos hbig (by norm_num [ghBlockSize, ghBlockK])
    let πD := pullbackGH n π
    let fE : πD.Outcome → π.Outcome :=
      fun ω ↦ (ghEncodeA n ω.1, ghEncodeB n ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2)
    have hlaw : π.fullLaw ((prodPMF μD t).map fun xy ↦ (ghEncodeA n xy.1, ghEncodeB n xy.2)) =
        (πD.fullLaw (prodPMF μD t)).map fE := by
      simp only [CommProtocol.fullLaw_eq_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp]
      rfl
    have htr : ∀ ω : πD.Outcome, π.transcriptOf (fE ω) = πD.transcriptOf ω := fun ω ↦ by
      have h := (πD.transcript_eq_iff ω.1 ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2
        (πD.transcriptOf ω)).mp rfl
      exact (π.transcript_eq_iff _ _ _ _ _ _).mpr ⟨fun s hsp ↦ h.1 s hsp, fun s hsp ↦ h.2 s hsp⟩
    have hout : ∀ ω : πD.Outcome, π.outOf (fE ω) = πD.outOf ω := fun ω ↦ by
      rw [outOf_eq, outOf_eq, htr ω]; rfl
    -- Step 1: `πD` solves `GapMajRel (UniqueDisj ghBlockK) (2 / 100)` with probability `≥ 0.99`.
    have hcorrD : (99 / 100 : ℝ) ≤
        πD.successProb (prodPMF μD t) (GapMajRel (UniqueDisj ghBlockK) (2 / 100)) := by
      refine hcorr.trans ?_
      rw [successProb, successProb, hlaw, PMF.toOuterMeasure_map_apply,
        toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases h0 : πD.fullLaw (prodPMF μD t) ω = 0
      · simp [h0]
      · have huniq : ∀ j : Fin t, (ω.1 j ∩ ω.2.1 j).card ≤ 1 := by
          intro j
          have hsupp : (ω.1, ω.2.1) ∈ (prodPMF μD t).support := by
            rw [PMF.mem_support_iff]
            intro hxy; apply h0; rw [πD.fullLaw_apply, hxy, zero_mul, zero_mul, zero_mul]
          rw [PMF.mem_support_iff, prodPMF_apply] at hsupp
          have hj : μD (ω.1 j, ω.2.1 j) ≠ 0 := fun hz ↦
            hsupp (Finset.prod_eq_zero (Finset.mem_univ j) hz)
          exact disjDist_card_inter_le_one (by norm_num [ghBlockK]) (ω.1 j, ω.2.1 j)
            ((PMF.mem_support_iff _ _).mpr hj)
        have ⟨hlo, hhi⟩ := ghInner_encode_bounds n ω.1 ω.2.1 huniq
        have hsqrt_le : Real.sqrt n ≤ 3 * (ghBlockK : ℝ) * Real.sqrt t := by
          have hn_lt : n < (t + 1) * ghBlockSize := by
            have : n < t * ghBlockSize + ghBlockSize :=
              Nat.lt_div_mul_add (a := n) (b := ghBlockSize) (by norm_num [ghBlockSize, ghBlockK])
            linarith
          have hn_le : (n : ℝ) ≤ 9 * (ghBlockK : ℝ) ^ 2 * (t : ℝ) := by
            have h2t : t + 1 ≤ 2 * t := by omega
            have hnat : n ≤ 8 * ghBlockK ^ 2 * t := by
              have hmul : (t + 1) * ghBlockSize ≤ (2 * t) * ghBlockSize :=
                Nat.mul_le_mul_right _ h2t
              have hmul2 : (2 * t) * ghBlockSize = 8 * ghBlockK ^ 2 * t := by
                dsimp only [ghBlockSize]; ring
              omega
            have hcast : (n : ℝ) ≤ (8 * ghBlockK ^ 2 * t : ℕ) := by exact_mod_cast hnat
            push_cast at hcast
            have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
            nlinarith
          calc Real.sqrt n ≤ Real.sqrt ((3 * (ghBlockK : ℝ) * Real.sqrt t) ^ 2) := by
                refine Real.sqrt_le_sqrt ?_
                rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]
                linarith
            _ = 3 * (ghBlockK : ℝ) * Real.sqrt t := Real.sqrt_sq (by positivity)
        have hsqt1 : (1 : ℝ) ≤ Real.sqrt t := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr ht)
        have hK1 : (100 : ℝ) ≤ ghBlockK := by norm_num [ghBlockK]
        have himp : GapHammingRel n (ghEncodeA n ω.1) (ghEncodeB n ω.2.1) (πD.outOf ω) →
            GapMajRel (UniqueDisj ghBlockK) (2 / 100) ω.1 ω.2.1 (πD.outOf ω) := by
          intro hgh
          rw [gapHammingRel_iff] at hgh
          refine ⟨fun hge ↦ hgh.1 ?_, fun hle ↦ hgh.2 ?_⟩
          · nlinarith
          · nlinarith
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (himp (by simpa only [Set.mem_preimage, Set.mem_ofPred_eq, fE, hout ω]
            using h1)) h2
        · rw [mul_zero, mul_one]; exact ENNReal.toReal_nonneg
        · exact le_rfl
    -- Step 2: `ghEncodeA` and `ghEncodeB` are injective, so `IC(πD) = IC(π)`.
    have hinjA : Function.Injective (ghEncodeA n) :=
      ghEncodeAGen_injective ghBlockK (by norm_num [ghBlockK]) n
    have hinjB : Function.Injective (ghEncodeB n) :=
      ghEncodeBGen_injective ghBlockK (by norm_num [ghBlockK]) n
    -- Therefore `πD.infoCost (prodPMF μD t) = π.infoCost (...)`.
    have hIC_eq : πD.infoCost (prodPMF μD t) =
        π.infoCost ((prodPMF μD t).map fun xy ↦ (ghEncodeA n xy.1, ghEncodeB n xy.2)) := by
      rw [infoCost, infoCost, hlaw, PMF.map_comp, PMF.map_comp]
      let tr : πD.Outcome → πD.Transcript := fun ω ↦ π.transcriptOf (fE ω)
      set ν₀ := πD.fullLaw (prodPMF μD t)
      congr 1
      · change condMutualInfo (ν₀.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, πD.transcriptOf ω)) =
          condMutualInfo (ν₀.map fun ω ↦ ((ghEncodeB n ω.2.1, ω.2.2.1), ghEncodeA n ω.1, tr ω))
        rw [condMutualInfo_map_congr_cond ν₀ (fun ω ↦ ghEncodeA n ω.1) tr
          (C := fun ω ↦ (ω.2.1, ω.2.2.1)) (C' := fun ω ↦ (ghEncodeB n ω.2.1, ω.2.2.1))
          (e := Prod.map (ghEncodeB n) id) (hinjB.prodMap Function.injective_id) (fun _ _ ↦ rfl),
          condMutualInfo_map_congr ν₀ _ (fun ω ↦ ghEncodeA n ω.1) Function.injective_id
            (T := πD.transcriptOf) (T' := tr) (fun ω _ ↦ htr ω),
          condMutualInfo_map_symm ν₀ _ (fun ω ↦ ghEncodeA n ω.1),
          condMutualInfo_map_congr ν₀ _ πD.transcriptOf hinjA
            (T := fun ω ↦ ω.1) (T' := fun ω ↦ ghEncodeA n ω.1) (fun _ _ ↦ rfl),
          condMutualInfo_map_symm]
      · change condMutualInfo (ν₀.map fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1, πD.transcriptOf ω)) =
          condMutualInfo (ν₀.map fun ω ↦ ((ghEncodeA n ω.1, ω.2.2.1), ghEncodeB n ω.2.1, tr ω))
        rw [condMutualInfo_map_congr_cond ν₀ (fun ω ↦ ghEncodeB n ω.2.1) tr
          (C := fun ω ↦ (ω.1, ω.2.2.1)) (C' := fun ω ↦ (ghEncodeA n ω.1, ω.2.2.1))
          (e := Prod.map (ghEncodeA n) id) (hinjA.prodMap Function.injective_id) (fun _ _ ↦ rfl),
          condMutualInfo_map_congr ν₀ _ (fun ω ↦ ghEncodeB n ω.2.1) Function.injective_id
            (T := πD.transcriptOf) (T' := tr) (fun ω _ ↦ htr ω),
          condMutualInfo_map_symm ν₀ _ (fun ω ↦ ghEncodeB n ω.2.1),
          condMutualInfo_map_congr ν₀ _ πD.transcriptOf hinjB
            (T := fun ω ↦ ω.2.1) (T' := fun ω ↦ ghEncodeB n ω.2.1) (fun _ _ ↦ rfl),
          condMutualInfo_map_symm]
    -- Step 3: Apply Theorem 1.1 (`gap_majority_lemma_of_gap`) + Theorem 6.1 (`disj_info_lb`).
    obtain ⟨η, _, hsucη, hICη⟩ := gap_majority_lemma_of_gap ht (by norm_num) (by norm_num)
      (UniqueDisj ghBlockK) μD (disjDist_balanced (by norm_num [ghBlockK])) πD hcorrD
    have hlbη : (ghBlockK : ℝ) / 28000000000000 ≤ η.infoCost μD :=
      disj_info_lb (by norm_num [ghBlockK]) η hsucη
    have hK83 : (83 : ℝ) = (ghBlockK : ℝ) / 28000000000000 := by norm_num [ghBlockK]
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hIC_ge_t : (t : ℝ) ≤ πD.infoCost (prodPMF μD t) := by
      have h1 : (1 : ℝ) ≤ πD.infoCost (prodPMF μD t) / t := by linarith
      exact (le_div_iff₀ ht_pos).mp h1 |> fun h ↦ by linarith
    have hn_le_t : (n : ℝ) / (12 * (ghBlockK : ℝ) ^ 2) ≤ t := by
      have hn_lt : n < (t + 1) * ghBlockSize := by
        have : n < t * ghBlockSize + ghBlockSize :=
          Nat.lt_div_mul_add (a := n) (b := ghBlockSize) (by norm_num [ghBlockSize, ghBlockK])
        linarith
      have hnat : n ≤ 8 * ghBlockK ^ 2 * t := by
        have h2t : t + 1 ≤ 2 * t := by omega
        have hmul : (t + 1) * ghBlockSize ≤ (2 * t) * ghBlockSize :=
          Nat.mul_le_mul_right _ h2t
        have hmul2 : (2 * t) * ghBlockSize = 8 * ghBlockK ^ 2 * t := by
          dsimp only [ghBlockSize]; ring
        omega
      have hcast : (n : ℝ) ≤ 8 * (ghBlockK : ℝ) ^ 2 * t := by
        have h := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at h; linarith
      have hden : (0 : ℝ) < 12 * (ghBlockK : ℝ) ^ 2 := by norm_num [ghBlockK]
      rw [div_le_iff₀ hden]
      nlinarith
    rw [← hIC_eq]
    exact hn_le_t.trans hIC_ge_t
  · have hμ : ghDist n = ghSmallDist n := ite_eq_right hbig
    rw [hμ] at hcorr ⊢
    have hlb := ghSmallDist_info_lb hn π hcorr
    have hn_lt : (n : ℝ) ≤ 4 * (ghBlockK : ℝ) ^ 2 := by
      have : n < 4 * ghBlockK ^ 2 := Nat.lt_of_not_ge hbig
      exact_mod_cast this.le
    have hden : (0 : ℝ) < 12 * (ghBlockK : ℝ) ^ 2 := by norm_num [ghBlockK]
    have hle : (n : ℝ) / (12 * (ghBlockK : ℝ) ^ 2) ≤ 1 / 3 := by
      rw [div_le_iff₀ hden]
      linarith
    exact hle.trans hlb

/-- **Theorem 6.3 (`thm:GH_lb`, `6x1-gap_hamming.tex:21-24`) — communication cost lower bound** on
`CommProtocol`: any protocol solving `GapHammingRel n` with probability `≥ 0.99` over `ghDist n`
has communication cost `≥ n / (12 * ghBlockK ^ 2)`. -/
theorem gap_hamming_comm_lb {n : ℕ} (hn : 1 ≤ n)
    (π : CommProtocol (Fin n → Bool) (Fin n → Bool) Bool)
    (hcorr : (99 / 100 : ℝ) ≤ π.successProb (ghDist n) (GapHammingRel n)) :
    (n : ℝ) / (12 * (ghBlockK : ℝ) ^ 2) ≤ π.commCost :=
  (gap_hamming_info_lb hn π hcorr).trans (π.infoCost_le_commCost (ghDist n))

/-- **Theorem 6.3 (`thm:GH_lb`, `6x1-gap_hamming.tex:21-24`) — public-coin communication complexity
lower bound** in `Cslib.Communication.PublicCoin.ecomplexity`: for every `n ≥ 1`, any public-coin
protocol solving `GapHammingRel n` with worst-case error `≤ 0.01` requires at least
`⌈n / (12 * ghBlockK ^ 2)⌉` bits of communication. -/
theorem gap_hamming_ecomplexity_lb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.ceil ((n : ℝ) / (12 * (ghBlockK : ℝ) ^ 2)) : ℕ∞) ≤
      Cslib.Communication.PublicCoin.ecomplexity (1 / 100) (GapHammingRel n) Set.univ Set.univ := by
  rw [Cslib.Communication.PublicCoin.le_ecomplexity_iff]
  intro μ hsol
  by_cases htop : μ.depth = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hd, Nat.cast_le, Nat.ceil_le]
    have hd_le : μ.depth ≤ d := hd.symm.le
    let π := ofPublicCoin μ hd_le
    have herr : π.errorProb (ghDist n) (GapHammingRel n) ≤ 1 / 100 :=
      errorProb_ofPublicCoin_le μ hd_le hsol (ghDist n)
    have hsuc : (99 / 100 : ℝ) ≤ π.successProb (ghDist n) (GapHammingRel n) := by
      have := (π.errorProb_le_iff_successProb_ge (ghDist n) (GapHammingRel n) (1 / 100)).mp herr
      linarith
    have hlb := gap_hamming_comm_lb hn π hsuc
    rwa [commCost_ofPublicCoin μ hd_le] at hlb

end GapHamming

end

end Papers.arxiv_2607_07396
