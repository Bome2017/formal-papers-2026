module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Costello, Gaurish Korpal, "On pairs
   of primes with small order reciprocity", arXiv:2608.03268, https://arxiv.org/abs/2608.03268,
   DOI: https://doi.org/10.1090/conm/840/16821. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03268.Algorithms
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Prod

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Complexity Bounds and Database Combinatorics

This module formalizes Section 2.2 (`Complexity analysis`) and Section 3 (`The database`,
Tables 1 and 2) of Costello and Korpal, *On pairs of primes with small order reciprocity*
(`arXiv:2608.03268`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_03268.reciprocityOpBound`,
  `Papers.arxiv_2608_03268.reciprocityBitCostAKS`,
  `Papers.arxiv_2608_03268.primepairsOpBound`: arithmetic and bit-operation complexity bounds
  for Algorithms 1 and 2 (Section 2.2).
- `Papers.arxiv_2608_03268.reciprocityOpBound_le`,
  `Papers.arxiv_2608_03268.reciprocityBitCostAKS_isBigO`,
  `Papers.arxiv_2608_03268.primepairsOpBound_le_mul`,
  `Papers.arxiv_2608_03268.primepairsOpBound_le_sq_of_nodup`: formal `O(1)`, `O((log p)^6)`,
  `O(N · R)`, and `O(p^2)` upper bounds.
- `Papers.arxiv_2608_03268.orderRangeSet`, `Papers.arxiv_2608_03268.card_orderRangeSet`:
  the `1275`-element parameter domain `{(k, k') | 2 ≤ k ≤ k' ≤ 51}` (Section 3).
- `Papers.arxiv_2608_03268.evenBlockIndices`, `Papers.arxiv_2608_03268.parallelBlock`,
  `Papers.arxiv_2608_03268.parallelBlock_pairwiseDisjoint`,
  `Papers.arxiv_2608_03268.biUnion_parallelBlock_eq_orderRangeSet`: the `325`-block
  `2 × 2` parallel partition used in `PARI/GP` (Section 3).
- `Papers.arxiv_2608_03268.table1Pairs_subset_orderRangeSet`,
  `Papers.arxiv_2608_03268.table2RowP1_sum_eq_card`,
  `Papers.arxiv_2608_03268.table2RowP2_sum_eq_card`: consistency of Tables 1 and 2.

## Source correspondence

- `arxiv.tex`:
  - Section 2.2 (`Complexity analysis`): `reciprocityOuterIterations`, `reciprocityOpBound`,
    `reciprocityBitCostAKS`, `reciprocityBitCostMillerRabin`, `primepairsOpBound`,
    `reciprocityOpBound_le`, `reciprocityBitCostAKS_isBigO`, `primepairsOpBound_le_mul`,
    `primepairsOpBound_le_sq_of_nodup`.
  - Section 3 (`sec:data`), parallel block partition & Tables 1–2 (`tab1`, `tab2`):
    `orderRangeSet`, `card_orderRangeSet`, `evenBlockIndices`, `parallelBlock`,
    `card_evenBlockIndices`, `parallelBlock_pairwiseDisjoint`,
    `biUnion_parallelBlock_eq_orderRangeSet`, `card_parallelBlock_diag`,
    `card_parallelBlock_offDiag`, `table1Pairs`, `table1Pairs_subset_orderRangeSet`,
    `table2RowP1`, `table2RowP2`, `table2RowP1_sum_eq_card`, `table2RowP2_sum_eq_card`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03268

open Asymptotics Filter

/-! ### 1. Complexity Analysis of Algorithms 1 and 2 (Section 2.2) -/

/-- Number of outer loop iterations executed by `reciprocity p α_p k k'`: `k' - 1` when
`p ≡ 1 [MOD k']`, and `0` otherwise. -/
def reciprocityOuterIterations (p k' : ℕ) : ℕ :=
  if p % k' = 1 % k' then k' - 1 else 0

/-- Upper bound on the number of modular-arithmetic / primality operations performed by
`reciprocity p α_p k k'`: each of the at most `k' - 1` outer iterations performs one
exponentiation/primality check plus at most `k` divisor checks. -/
def reciprocityOpBound (p k k' : ℕ) : ℕ :=
  reciprocityOuterIterations p k' * (1 + k)

/-- Bit-operation upper bound for `reciprocity p α_p k k'` using deterministic AKS primality
testing (`O((log p)^6)` per primality check, Section 2.2). -/
def reciprocityBitCostAKS (p k k' : ℕ) : ℕ :=
  reciprocityOpBound p k k' * (Nat.log 2 p + 1) ^ 6

/-- Bit-operation upper bound for `reciprocity p α_p k k'` using Miller–Rabin primality testing
(`O((log p)^3)` per primality check, Section 2.2). -/
def reciprocityBitCostMillerRabin (p k k' : ℕ) : ℕ :=
  reciprocityOpBound p k k' * (Nat.log 2 p + 1) ^ 3

/-- Operation upper bound for `primepairs P A k k'` summing the calls to `reciprocity` across
all primes `p ∈ P` (Section 2.2). -/
def primepairsOpBound (P : List ℕ) (k k' : ℕ) : ℕ :=
  P.foldl (fun acc p ↦
    acc + reciprocityOpBound p k k' + if k ≠ k' then reciprocityOpBound p k' k else 0) 0

/-- `reciprocityOuterIterations p k'` never exceeds `k' - 1`. -/
theorem reciprocityOuterIterations_le (p k' : ℕ) :
    reciprocityOuterIterations p k' ≤ k' - 1 := by
  unfold reciprocityOuterIterations
  split_ifs <;> omega

/-- For fixed `(k, k')`, the operation count of Algorithm 1 is bounded by the `p`-independent
constant `(k' - 1) * (1 + k)`. -/
theorem reciprocityOpBound_le (p k k' : ℕ) :
    reciprocityOpBound p k k' ≤ (k' - 1) * (1 + k) :=
  Nat.mul_le_mul_right (1 + k) (reciprocityOuterIterations_le p k')

/-- Asymptotic `O((log p)^6)` bit complexity of Algorithm 1 with deterministic AKS primality
testing for fixed `(k, k')` as `p → ∞` (Section 2.2). -/
theorem reciprocityBitCostAKS_isBigO (k k' : ℕ) :
    (fun p : ℕ ↦ (reciprocityBitCostAKS p k k' : ℝ)) =O[atTop]
      fun p : ℕ ↦ (Real.log (p : ℝ)) ^ 6 := by
  let C : ℝ := ((k' - 1) * (1 + k) : ℕ) * (2 / Real.log 2) ^ 6
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 4] with p hp4
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 0 < p := by omega
    exact Nat.cast_pos.mpr this
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp_ge_one : 1 ≤ Real.log (p : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ p by omega))
  have hnatlog_le : ((Nat.log 2 p : ℕ) : ℝ) ≤ Real.log (p : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow : (2 : ℝ) ^ Nat.log 2 p ≤ (p : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    calc
      ((Nat.log 2 p : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 p) := by
            rw [Real.log_pow]
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) hpow
  have hbit_le : ((Nat.log 2 p + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log (p : ℝ) := by
    push_cast
    have hdiv2 : (2 / Real.log 2) * Real.log (p : ℝ) = 2 * (Real.log (p : ℝ) / Real.log 2) := by
      ring
    linarith
  have hbit_nonneg : 0 ≤ ((Nat.log 2 p + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpow6 : ((Nat.log 2 p + 1 : ℕ) : ℝ) ^ 6 ≤
      (2 / Real.log 2) ^ 6 * (Real.log (p : ℝ)) ^ 6 := by
    calc
      ((Nat.log 2 p + 1 : ℕ) : ℝ) ^ 6 ≤ ((2 / Real.log 2) * Real.log (p : ℝ)) ^ 6 :=
            pow_le_pow_left₀ hbit_nonneg hbit_le 6
      _ = (2 / Real.log 2) ^ 6 * (Real.log (p : ℝ)) ^ 6 := mul_pow _ _ 6
  have hop_le : (reciprocityOpBound p k k' : ℝ) ≤ ((k' - 1) * (1 + k) : ℕ) := by
    exact_mod_cast reciprocityOpBound_le p k k'
  have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hlogp_nonneg 6)]
  unfold reciprocityBitCostAKS
  push_cast
  calc
    (reciprocityOpBound p k k' : ℝ) * ((Nat.log 2 p : ℝ) + 1) ^ 6
        ≤ ((k' - 1) * (1 + k) : ℕ) * ((2 / Real.log 2) ^ 6 * (Real.log (p : ℝ)) ^ 6) := by
          have hpow6' : ((Nat.log 2 p : ℝ) + 1) ^ 6 ≤
              (2 / Real.log 2) ^ 6 * (Real.log (p : ℝ)) ^ 6 := by
            simpa using hpow6
          exact mul_le_mul hop_le hpow6' (pow_nonneg (by positivity) 6) (Nat.cast_nonneg _)
    _ = C * (Real.log (p : ℝ)) ^ 6 := by
          dsimp only [C]
          ring

private lemma foldl_add_step (L : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    L.foldl (fun acc x ↦ acc + f x) init = init + L.foldl (fun acc x ↦ acc + f x) 0 := by
  induction L generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

/-- Operation bound for Algorithm 2: if `R` dominates both `reciprocityOpBound p k k'` and
`reciprocityOpBound p k' k` for all `p ∈ P`, then `primepairsOpBound P k k' ≤ 2 * P.length * R`,
matching the `O(N · R)` complexity bound of Section 2.2. -/
theorem primepairsOpBound_le_mul (P : List ℕ) (k k' R : ℕ)
    (hR₁ : ∀ p ∈ P, reciprocityOpBound p k k' ≤ R)
    (hR₂ : ∀ p ∈ P, reciprocityOpBound p k' k ≤ R) :
    primepairsOpBound P k k' ≤ 2 * P.length * R := by
  unfold primepairsOpBound
  induction P with
  | nil => simp
  | cons p tl ih =>
    simp only [List.foldl_cons, zero_add, List.length_cons, add_assoc]
    rw [foldl_add_step]
    have hp₁ : reciprocityOpBound p k k' ≤ R := hR₁ p (List.mem_cons_self ..)
    have hp₂ : (if k ≠ k' then reciprocityOpBound p k' k else 0) ≤ R := by
      split_ifs
      · exact hR₂ p (List.mem_cons_self ..)
      · exact Nat.zero_le R
    have htl := ih (fun q hq ↦ hR₁ q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ hR₂ q (List.mem_cons_of_mem p hq))
    simp only [add_assoc] at htl
    nlinarith

/-- When `P` has no duplicate primes and all entries of `P` are bounded by `pMax`, `P.length ≤
pMax + 1`, so `primepairsOpBound P k k' ≤ 2 * (pMax + 1) * R` (the `O(p^2)` / `\tilde{O}(p^2)`
bound of Section 2.2). -/
theorem primepairsOpBound_le_sq_of_nodup {P : List ℕ} (hP_nodup : P.Nodup) (pMax k k' R : ℕ)
    (hpMax : ∀ p ∈ P, p ≤ pMax)
    (hR₁ : ∀ p ∈ P, reciprocityOpBound p k k' ≤ R)
    (hR₂ : ∀ p ∈ P, reciprocityOpBound p k' k ≤ R) :
    primepairsOpBound P k k' ≤ 2 * (pMax + 1) * R := by
  have hsub : P.toFinset ⊆ Finset.Iic pMax := by
    intro p hp
    rw [List.mem_toFinset] at hp
    exact Finset.mem_Iic.mpr (hpMax p hp)
  have hlen : P.length ≤ pMax + 1 := by
    calc
      P.length = P.toFinset.card := (List.toFinset_card_of_nodup hP_nodup).symm
      _ ≤ (Finset.Iic pMax).card := Finset.card_le_card hsub
      _ = pMax + 1 := Nat.card_Iic pMax
  exact le_trans (primepairsOpBound_le_mul P k k' R hR₁ hR₂)
    (Nat.mul_le_mul_right R (Nat.mul_le_mul_left 2 hlen))

/-! ### 2. Database Parameter Domain and Parallel Block Partition (Section 3) -/

/-- The parameter domain `{(k, k') ∈ ℕ × ℕ | 2 ≤ k ≤ k' ≤ 51}` searched in Section 3. -/
def orderRangeSet : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 51 ×ˢ Finset.Icc 2 51).filter fun x ↦ x.1 ≤ x.2

/-- The `325` even block indices `{(m, n) | m, n ∈ 2ℤ, 2 ≤ m ≤ n ≤ 50}` used to partition the
parallel `PARI/GP` computation in Section 3. -/
def evenBlockIndices : Finset (ℕ × ℕ) :=
  (((Finset.Icc 1 25).image (2 * ·)) ×ˢ ((Finset.Icc 1 25).image (2 * ·))).filter
    fun x ↦ x.1 ≤ x.2

/-- The `2 × 2` parallel block `({m, m + 1} × {n, n + 1}) ∩ {k ≤ k'}` associated with an even
index pair `(m, n)`. -/
def parallelBlock (mn : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (({mn.1, mn.1 + 1} : Finset ℕ) ×ˢ ({mn.2, mn.2 + 1} : Finset ℕ)).filter fun x ↦ x.1 ≤ x.2

private lemma evenBlockIndices_eq_biUnion :
    evenBlockIndices =
      (Finset.Icc 1 25).biUnion fun a ↦ (Finset.Icc a 25).image fun b ↦ (2 * a, 2 * b) := by
  ext ⟨m, n⟩
  simp only [evenBlockIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
    Finset.mem_Icc, Finset.mem_biUnion, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨a, ⟨ha1, ha2⟩, rfl⟩, ⟨b, ⟨hb1, hb2⟩, rfl⟩⟩, hle⟩
    exact ⟨a, ⟨ha1, ha2⟩, b, ⟨by omega, hb2⟩, rfl, rfl⟩
  · rintro ⟨a, ⟨ha1, ha2⟩, b, ⟨hab, hb2⟩, rfl, rfl⟩
    exact ⟨⟨⟨a, ⟨ha1, ha2⟩, rfl⟩, ⟨b, ⟨by omega, hb2⟩, rfl⟩⟩, by omega⟩

/-- There are `325` parallel `2 × 2` blocks `(m, n)` with even `2 ≤ m ≤ n ≤ 50`. -/
theorem card_evenBlockIndices : evenBlockIndices.card = 325 := by
  rw [evenBlockIndices_eq_biUnion, Finset.card_biUnion]
  · have hterm :
        ∀ a ∈ Finset.Icc 1 25,
          ((Finset.Icc a 25).image fun b ↦ (2 * a, 2 * b)).card = 26 - a := by
      intro a ha
      rw [Finset.card_image_of_injective]
      · rw [Nat.card_Icc]
      · intro b₁ b₂ h
        have := (Prod.mk.inj h).2
        omega
    rw [Finset.sum_congr rfl hterm]
    decide
  · intro a₁ _ a₂ _ ha
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_image] at hx₁ hx₂
    obtain ⟨b₁, _, rfl⟩ := hx₁
    obtain ⟨b₂, _, h1⟩ := hx₂
    have := (Prod.mk.inj h1).1
    omega

/-- Distinct even index pairs `(m, n)` produce pairwise disjoint `parallelBlock`s. -/
theorem parallelBlock_pairwiseDisjoint :
    (evenBlockIndices : Set (ℕ × ℕ)).PairwiseDisjoint parallelBlock := by
  intro u hu v hv huv
  change Disjoint (parallelBlock u) (parallelBlock v)
  rw [Finset.disjoint_left]
  intro x hxu hxv
  simp only [Finset.mem_coe, evenBlockIndices, Finset.mem_filter, Finset.mem_product,
    Finset.mem_image, Finset.mem_Icc] at hu hv
  simp only [parallelBlock, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton] at hxu hxv
  obtain ⟨⟨⟨a₁, _, hu1⟩, ⟨b₁, _, hu2⟩⟩, _⟩ := hu
  obtain ⟨⟨⟨a₂, _, hv1⟩, ⟨b₂, _, hv2⟩⟩, _⟩ := hv
  rcases hxu.1.1 with hx1 | hx1 <;> rcases hxv.1.1 with hx2 | hx2 <;>
    rcases hxu.1.2 with hy1 | hy1 <;> rcases hxv.1.2 with hy2 | hy2 <;>
    apply huv <;> ext <;> omega

/-- The `325` parallel `2 × 2` blocks cover `orderRangeSet = {(k, k') | 2 ≤ k ≤ k' ≤ 51}`
without overlap (Section 3). -/
theorem biUnion_parallelBlock_eq_orderRangeSet :
    evenBlockIndices.biUnion parallelBlock = orderRangeSet := by
  ext ⟨k, k'⟩
  simp only [Finset.mem_biUnion, evenBlockIndices, parallelBlock, orderRangeSet,
    Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨m, n⟩, ⟨⟨⟨a, ⟨ha1, ha2⟩, rfl⟩, ⟨b, ⟨hb1, hb2⟩, rfl⟩⟩, _⟩, ⟨hk, hk'⟩, hle⟩
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hle⟩ <;> omega
  · rintro ⟨⟨⟨hk2, hk51⟩, ⟨hk'2, hk'51⟩⟩, hle⟩
    refine ⟨(2 * (k / 2), 2 * (k' / 2)),
      ⟨⟨⟨k / 2, ⟨by omega, by omega⟩, rfl⟩, ⟨k' / 2, ⟨by omega, by omega⟩, rfl⟩⟩, by omega⟩,
      ⟨⟨?_, ?_⟩, hle⟩⟩ <;> omega

/-- A diagonal parallel block `(m, m)` has `3` elements `(m, m), (m, m + 1), (m + 1, m + 1)`. -/
theorem card_parallelBlock_diag (m : ℕ) : (parallelBlock (m, m)).card = 3 := by
  have heq : parallelBlock (m, m) = {(m, m), (m, m + 1), (m + 1, m + 1)} := by
    ext ⟨a, b⟩
    simp only [parallelBlock, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [heq]
  have h1 : (m, m) ∉ ({(m, m + 1), (m + 1, m + 1)} : Finset (ℕ × ℕ)) := by simp
  have h2 : (m, m + 1) ∉ ({(m + 1, m + 1)} : Finset (ℕ × ℕ)) := by simp
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

/-- An off-diagonal parallel block `(m, n)` with `m + 1 < n` has `4` elements. -/
theorem card_parallelBlock_offDiag {m n : ℕ} (hmn : m + 1 < n) :
    (parallelBlock (m, n)).card = 4 := by
  have heq : parallelBlock (m, n) = ({m, m + 1} : Finset ℕ) ×ˢ ({n, n + 1} : Finset ℕ) := by
    ext ⟨a, b⟩
    simp only [parallelBlock, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, and_iff_left_iff_imp]
    omega
  rw [heq, Finset.card_product, Finset.card_pair (by omega), Finset.card_pair (by omega)]

/-- The search range `{(k, k') | 2 ≤ k ≤ k' ≤ 51}` contains exactly `1275` pairs (matching the
row totals in Table 2). -/
theorem card_orderRangeSet : orderRangeSet.card = 1275 := by
  rw [← biUnion_parallelBlock_eq_orderRangeSet,
    Finset.card_biUnion parallelBlock_pairwiseDisjoint, evenBlockIndices_eq_biUnion,
    Finset.sum_biUnion]
  · have hterm :
        ∀ a ∈ Finset.Icc 1 25,
          ∑ x ∈ (Finset.Icc a 25).image (fun b ↦ (2 * a, 2 * b)),
            (parallelBlock x).card = 3 + 4 * (25 - a) := by
      intro a ha
      simp only [Finset.mem_Icc] at ha
      rw [Finset.sum_image]
      · have hsplit : Finset.Icc a 25 = insert a (Finset.Icc (a + 1) 25) := by
          ext b
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have ha_notMem : a ∉ Finset.Icc (a + 1) 25 := by simp
        rw [hsplit, Finset.sum_insert ha_notMem, card_parallelBlock_diag]
        have hoff :
            ∀ b ∈ Finset.Icc (a + 1) 25, (parallelBlock (2 * a, 2 * b)).card = 4 := by
          intro b hb
          simp only [Finset.mem_Icc] at hb
          exact card_parallelBlock_offDiag (by omega)
        rw [Finset.sum_congr rfl hoff, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        omega
      · intro b₁ _ b₂ _ h
        have := (Prod.mk.inj h).2
        omega
    rw [Finset.sum_congr rfl hterm]
    decide
  · intro a₁ _ a₂ _ ha
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_image] at hx₁ hx₂
    obtain ⟨b₁, _, rfl⟩ := hx₁
    obtain ⟨b₂, _, h1⟩ := hx₂
    have := (Prod.mk.inj h1).1
    omega

/-! ### 3. Verification of Table 1 and Table 2 Totals (Section 3) -/

/-- The eight selected `(k, k')` pairs reported in Table 1 (`tab1`). -/
def table1Pairs : List (ℕ × ℕ) :=
  [(4, 6), (3, 10), (3, 14), (4, 46), (2, 35), (11, 49), (15, 45), (38, 45)]

/-- Every `(k, k')` pair in Table 1 belongs to `orderRangeSet` (`2 ≤ k ≤ k' ≤ 51`). -/
theorem table1Pairs_subset_orderRangeSet :
    ∀ x ∈ table1Pairs, x ∈ orderRangeSet := by
  intro x hx
  simp only [table1Pairs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [orderRangeSet]

/-- The `P₁` frequency row in Table 2 (`tab2`). -/
def table2RowP1 : List ℕ :=
  [97, 147, 209, 231, 588, 1, 1, 0, 1]

/-- The `P₂` frequency row in Table 2 (`tab2`). -/
def table2RowP2 : List ℕ :=
  [1108, 159, 6, 1, 0, 0, 0, 1, 0]

/-- The `P₁` row of Table 2 sums to `1275 = orderRangeSet.card`. -/
theorem table2RowP1_sum_eq_card : table2RowP1.sum = orderRangeSet.card := by
  rw [card_orderRangeSet]
  decide

/-- The `P₂` row of Table 2 sums to `1275 = orderRangeSet.card`. -/
theorem table2RowP2_sum_eq_card : table2RowP2.sum = orderRangeSet.card := by
  rw [card_orderRangeSet]
  decide

end Papers.arxiv_2608_03268
