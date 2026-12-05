module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, Gerard Sayson, "Some
   Generalizations of the Bridge and Torch Problem", arXiv:2608.05190 (v1),
   https://arxiv.org/abs/2608.05190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_05190.OrderCounting

/-!
# The Capacity-Two Bridge and Torch Problem (Section 2)

Formalization of Section 2 of *"Some Generalizations of the Bridge and Torch Problem"*
(`arXiv:2608.05190v1`) by Pang Ern Thang and Gerard Sayson:

- **Lemma 2** (`oddEvenSeq_eq`): closed-form
  expression for a sequence defined by separate even and odd formulas.
- **Canonical state recurrence** (`minCrossingTime_two_recurrence`,
  `optCost_two_canonicalState`): `T(k) = T(k - 2) + k + 5` for all `k ≥ 4`.
- **Theorem 1** (`minCrossingTime_two_eq`, `minCrossingTime_two_eq_floor`,
  `minCrossingTime_two_eq_real`):
  `T(n) = n^2 / 4 + 3n - 5 + ((-1)^n - 1) / 8 = ⌊(n^2 + 12n - 20) / 4⌋` for all `n ≥ 2`.
- **Non-uniqueness & Proposition 3** (`fig2_nonuniqueness_n4`, `minOptPerson1Trips`,
  `minOptPerson1Trips_eq`, `fig3_fig4_benchmarks`):
  minimum number of crossings `a(n)` made by person 1 in any optimal schedule equals sequence
  `A109613` (`1, 1, 3, 3, 5, 5, 7, 7, 9, 9, ...`).

## Main declarations

- `Papers.arxiv_2608_05190.oddEvenSeq_eq`
- `Papers.arxiv_2608_05190.minCrossingTime_two_recurrence`
- `Papers.arxiv_2608_05190.minCrossingTime_two_eq`
- `Papers.arxiv_2608_05190.minCrossingTime_two_eq_floor`
- `Papers.arxiv_2608_05190.minCrossingTime_two_eq_real`
- `Papers.arxiv_2608_05190.minOptPerson1Trips_eq`

## Source correspondence

- Lemma 2: `oddEvenSeq_eq`.
- Eq. (3): `minCrossingTime_two_recurrence`,
  `optCost_two_canonicalState`.
- Theorem 1 & Eq. (2): `minCrossingTime_two_eq`, `minCrossingTime_two_eq_floor`,
  `minCrossingTime_two_eq_real`.
- Figure 2, Proposition 3, Figures 3–4: `fig2_nonuniqueness_n4`,
  `minOptPerson1Trips_eq`, `fig3_fig4_benchmarks`.

## Formalization Notes

None in Section 2; see `README.md#formalization-notes` for Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2608_05190

/-! ### Lemma 2: Odd-Even Sequence Formula -/

/-- If `a : ℕ → ℝ` satisfies `a (2 * n) = f n` and `a (2 * n + 1) = g n` for all `n : ℕ`, then
for every `n : ℕ`,
`a n = f (n / 2) * ((1 + (-1 : ℝ) ^ n) / 2) + g ((n - 1) / 2) * ((1 - (-1 : ℝ) ^ n) / 2)`. -/
theorem oddEvenSeq_eq (f g : ℕ → ℝ) (a : ℕ → ℝ)
    (heven : ∀ n : ℕ, a (2 * n) = f n) (hodd : ∀ n : ℕ, a (2 * n + 1) = g n) (n : ℕ) :
    a n = f (n / 2) * ((1 + (-1 : ℝ) ^ n) / 2) +
      g ((n - 1) / 2) * ((1 - (-1 : ℝ) ^ n) / 2) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have h2k : k + k = 2 * k := (two_mul k).symm
    rw [h2k, heven k]
    have hdiv : 2 * k / 2 = k := Nat.mul_div_right k (by omega)
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hdiv, hpow]
    ring
  · subst hk
    rw [hodd k]
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    have hdiv : (2 * k + 1 - 1) / 2 = k := by
      rw [hsub]
      exact Nat.mul_div_right k (by omega)
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hdiv, hpow]
    ring

/-! ### Exact Potential Functions for Capacity `c = 2` -/

/-- Fast bitmask of the fastest 2 people `{0, 1}` present on `u.left` (in `{0, 1, 2, 3}`). -/
def fastMask2 {n : ℕ} (u : BridgeState n) : ℕ :=
  (if h0 : 0 < n then if (⟨0, h0⟩ : Fin n) ∈ u.left then 1 else 0 else 0) +
  (if h1 : 1 < n then if (⟨1, h1⟩ : Fin n) ∈ u.left then 2 else 0 else 0)

theorem fastMask2_lt {n : ℕ} (u : BridgeState n) : fastMask2 u < 4 := by
  dsimp [fastMask2]
  split_ifs <;> omega

/-- Exact DP remainder `rem2Cost side S r` for capacity `c = 2` cost lower bound. -/
def rem2Cost (side : Bank) (S r : ℕ) : ℕ :=
  let base : List ℕ := match side with
    | .left => match S with
      | 0 => [0, 3, 3, 7]
      | 1 => [1, 3, 7, 11]
      | 2 => [2, 3, 6, 10]
      | _ => [2, 6, 10, 14]
    | .right => match S with
      | 0 => [0, 4, 8, 12]
      | 1 => [4, 8, 12, 16]
      | 2 => [3, 7, 11, 15]
      | _ => [9, 13, 17, 21]
  if r < 4 then base.getD r 0
  else 8 * ((r - 2) / 2) + base.getD (2 + (r - 2) % 2) 0

/-- Exact DP remainder `rem2Lex side S r` for the combined objective `4 * cost + personTrips 1`. -/
def rem2Lex (side : Bank) (S r : ℕ) : ℕ :=
  let base : List ℕ := match side with
    | .left => match S with
      | 0 => [0, 12, 12, 30]
      | 1 => [5, 13, 29, 47]
      | 2 => [8, 12, 26, 44]
      | _ => [9, 27, 43, 61]
    | .right => match S with
      | 0 => [0, 18, 34, 52]
      | 1 => [17, 35, 51, 69]
      | 2 => [14, 32, 48, 66]
      | _ => [39, 55, 73, 89]
  if r < 4 then base.getD r 0
  else 34 * ((r - 2) / 2) + base.getD (2 + (r - 2) % 2) 0

private lemma rem2Cost_add_two (side : Bank) (S m : ℕ) (hm : 2 ≤ m) :
    rem2Cost side S (m + 2) = rem2Cost side S m + 8 := by
  by_cases hm4 : m < 4
  · have hm_eq : m = 2 ∨ m = 3 := by omega
    rcases hm_eq with rfl | rfl <;> rcases side <;>
      rcases S with _ | _ | _ | S' <;> simp [rem2Cost]
  · have hm4' : ¬ (m + 2 < 4) := by omega
    have hdiv : (m + 2 - 2) / 2 = (m - 2) / 2 + 1 := by omega
    have hmod : (m + 2 - 2) % 2 = (m - 2) % 2 := by omega
    simp only [rem2Cost, hm4', hm4, ↓reduceIte, hdiv, hmod]
    ring

private lemma rem2Lex_add_two (side : Bank) (S m : ℕ) (hm : 2 ≤ m) :
    rem2Lex side S (m + 2) = rem2Lex side S m + 34 := by
  by_cases hm4 : m < 4
  · have hm_eq : m = 2 ∨ m = 3 := by omega
    rcases hm_eq with rfl | rfl <;> rcases side <;>
      rcases S with _ | _ | _ | S' <;> simp [rem2Lex]
  · have hm4' : ¬ (m + 2 < 4) := by omega
    have hdiv : (m + 2 - 2) / 2 = (m - 2) / 2 + 1 := by omega
    have hmod : (m + 2 - 2) % 2 = (m - 2) % 2 := by omega
    simp only [rem2Lex, hm4', hm4, ↓reduceIte, hdiv, hmod]
    ring

private lemma rem2Cost_add_mul_two (side : Bank) (S m q : ℕ) (hm : 2 ≤ m) :
    rem2Cost side S (m + 2 * q) = rem2Cost side S m + 8 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : m + 2 * (q + 1) = (m + 2 * q) + 2 := by ring
    rw [h1, rem2Cost_add_two side S (m + 2 * q) (by omega), ih]
    ring

private lemma rem2Lex_add_mul_two (side : Bank) (S m q : ℕ) (hm : 2 ≤ m) :
    rem2Lex side S (m + 2 * q) = rem2Lex side S m + 34 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : m + 2 * (q + 1) = (m + 2 * q) + 2 := by ring
    rw [h1, rem2Lex_add_two side S (m + 2 * q) (by omega), ih]
    ring

private def pop2 (m : ℕ) : ℕ :=
  (if m % 2 = 1 then 1 else 0) + (if (m / 2) % 2 = 1 then 1 else 0)

private def maxFast2 (m : ℕ) : ℕ :=
  if (m / 2) % 2 = 1 then 2 else if m % 2 = 1 then 1 else 0

private def bitAnd2 (a b : ℕ) : ℕ :=
  (if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0) +
  (if (a / 2) % 2 = 1 ∧ (b / 2) % 2 = 1 then 2 else 0)

private def bitXor2 (a b : ℕ) : ℕ :=
  (if a % 2 ≠ b % 2 then 1 else 0) +
  (if (a / 2) % 2 ≠ (b / 2) % 2 then 2 else 0)

private def validStep2Finite (side S r mask kU : ℕ) : Bool :=
  let okMask := if side = 0 then bitAnd2 mask S == mask else bitAnd2 mask (bitXor2 3 S) == mask
  let kS := pop2 mask
  let Snext := bitXor2 S mask
  let okCard := (1 ≤ kS + kU) && (kS + kU ≤ 2) && (side != 0 || kU ≤ r)
  let rnext := if side = 0 then r - kU else r + kU
  let gain := if kU = 0 then maxFast2 mask else 3
  let p1 := mask % 2
  let bank : Bank := if side = 0 then .left else .right
  let opp : Bank := if side = 0 then .right else .left
  !(okMask && okCard) ||
    ((rem2Cost bank S r ≤ gain + rem2Cost opp Snext rnext) &&
     (rem2Lex bank S r ≤ 4 * gain + p1 + rem2Lex opp Snext rnext))

private lemma validStep2Finite_all :
    ∀ (side : Fin 2) (S : Fin 4) (r : Fin 6) (mask : Fin 4) (kU : Fin 3),
      validStep2Finite side S r mask kU = true := by
  decide

private lemma validStep2_all_nat (side : Bank) {S r mask kU : ℕ}
    (hS : S < 4) (hmask : mask < 4) (hkU : kU ≤ 2)
    (hokMask : match side with
      | .left => bitAnd2 mask S = mask
      | .right => bitAnd2 mask (bitXor2 3 S) = mask)
    (hkMin : 1 ≤ pop2 mask + kU) (hkMax : pop2 mask + kU ≤ 2)
    (hle : side = .left → kU ≤ r) :
    let opp : Bank := match side with | .left => .right | .right => .left
    let Snext := bitXor2 S mask
    let rnext := match side with | .left => r - kU | .right => r + kU
    let gain := if kU = 0 then maxFast2 mask else 3
    let p1 := mask % 2
    rem2Cost side S r ≤ gain + rem2Cost opp Snext rnext ∧
      rem2Lex side S r ≤ 4 * gain + p1 + rem2Lex opp Snext rnext := by
  rcases side with _ | _
  · have hred : ∃ r0 < 6, ∃ q : ℕ,
        rem2Cost .left S r = rem2Cost .left S r0 + 8 * q ∧
        rem2Cost .right (bitXor2 S mask) (r - kU) =
          rem2Cost .right (bitXor2 S mask) (r0 - kU) + 8 * q ∧
        rem2Lex .left S r = rem2Lex .left S r0 + 34 * q ∧
        rem2Lex .right (bitXor2 S mask) (r - kU) =
          rem2Lex .right (bitXor2 S mask) (r0 - kU) + 34 * q ∧
        kU ≤ r0 := by
      by_cases hr6 : r < 6
      · refine ⟨r, hr6, 0, ?_, ?_, ?_, ?_, hle rfl⟩ <;> simp
      · set q := (r - 4) / 2
        set r0 := 4 + (r - 4) % 2
        have hr_eq : r = r0 + 2 * q := by omega
        have hr0_ge : 2 ≤ r0 := by omega
        have hr0_lt : r0 < 6 := by omega
        have hsub : r - kU = (r0 - kU) + 2 * q := by omega
        refine ⟨r0, hr0_lt, q, ?_, ?_, ?_, ?_, by omega⟩
        · rw [hr_eq, rem2Cost_add_mul_two .left S r0 q hr0_ge]
        · rw [hsub, rem2Cost_add_mul_two .right (bitXor2 S mask) (r0 - kU) q (by omega)]
        · rw [hr_eq, rem2Lex_add_mul_two .left S r0 q hr0_ge]
        · rw [hsub, rem2Lex_add_mul_two .right (bitXor2 S mask) (r0 - kU) q (by omega)]
    rcases hred with ⟨r0, hr0, q, hc1, hc2, hl1, hl2, hle0⟩
    have hok := validStep2Finite_all ⟨0, by decide⟩ ⟨S, hS⟩ ⟨r0, hr0⟩
      ⟨mask, hmask⟩ ⟨kU, by omega⟩
    have hpre : (bitAnd2 mask S == mask &&
        (decide (1 ≤ pop2 mask + kU) && decide (pop2 mask + kU ≤ 2) &&
          ((0 : ℕ) != 0 || decide (kU ≤ r0)))) = true := by
      have hbne : ((0 : ℕ) != 0) = false := rfl
      rw [hbne, Bool.false_or]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨hokMask, ⟨hkMin, hkMax⟩, hle0⟩
    dsimp only [validStep2Finite] at hok
    simp only [↓reduceIte] at hok
    rw [hpre] at hok
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
    dsimp only
    rw [hc1, hc2, hl1, hl2]
    exact ⟨by omega, by omega⟩
  · have hred : ∃ r0 < 6, ∃ q : ℕ,
        rem2Cost .right S r = rem2Cost .right S r0 + 8 * q ∧
        rem2Cost .left (bitXor2 S mask) (r + kU) =
          rem2Cost .left (bitXor2 S mask) (r0 + kU) + 8 * q ∧
        rem2Lex .right S r = rem2Lex .right S r0 + 34 * q ∧
        rem2Lex .left (bitXor2 S mask) (r + kU) =
          rem2Lex .left (bitXor2 S mask) (r0 + kU) + 34 * q := by
      by_cases hr6 : r < 6
      · refine ⟨r, hr6, 0, ?_, ?_, ?_, ?_⟩ <;> simp
      · set q := (r - 4) / 2
        set r0 := 4 + (r - 4) % 2
        have hr_eq : r = r0 + 2 * q := by omega
        have hr0_ge : 2 ≤ r0 := by omega
        have hr0_lt : r0 < 6 := by omega
        have hadd : r + kU = (r0 + kU) + 2 * q := by omega
        refine ⟨r0, hr0_lt, q, ?_, ?_, ?_, ?_⟩
        · rw [hr_eq, rem2Cost_add_mul_two .right S r0 q hr0_ge]
        · rw [hadd, rem2Cost_add_mul_two .left (bitXor2 S mask) (r0 + kU) q (by omega)]
        · rw [hr_eq, rem2Lex_add_mul_two .right S r0 q hr0_ge]
        · rw [hadd, rem2Lex_add_mul_two .left (bitXor2 S mask) (r0 + kU) q (by omega)]
    rcases hred with ⟨r0, hr0, q, hc1, hc2, hl1, hl2⟩
    have hok := validStep2Finite_all ⟨1, by decide⟩ ⟨S, hS⟩ ⟨r0, hr0⟩
      ⟨mask, hmask⟩ ⟨kU, by omega⟩
    have hpre : (bitAnd2 mask (bitXor2 3 S) == mask &&
        (decide (1 ≤ pop2 mask + kU) && decide (pop2 mask + kU ≤ 2) &&
          ((1 : ℕ) != 0 || decide (kU ≤ r0)))) = true := by
      have hbne : ((1 : ℕ) != 0) = true := rfl
      rw [hbne, Bool.true_or, Bool.and_true]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨hokMask, hkMin, hkMax⟩
    dsimp only [validStep2Finite] at hok
    simp only [one_ne_zero, ↓reduceIte] at hok
    rw [hpre] at hok
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
    dsimp only
    rw [hc1, hc2, hl1, hl2]
    exact ⟨by omega, by omega⟩

/-- Exact capacity-`2` cost potential `pot2Cost u : ℤ`. -/
def pot2Cost {n : ℕ} (u : BridgeState n) : ℤ :=
  normStride 2 3 (slowSet 2 u) + (rem2Cost u.torch (fastMask2 u) (slowSet 2 u).card : ℤ)

/-- Exact capacity-`2` lexicographic potential `pot2Lex u : ℤ` tracking
`4 * cost + personTrips 1`. -/
def pot2Lex {n : ℕ} (u : BridgeState n) : ℤ :=
  4 * normStride 2 3 (slowSet 2 u) + (rem2Lex u.torch (fastMask2 u) (slowSet 2 u).card : ℤ)

private def stepFastMask2 {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  (if h0 : 0 < n then if (⟨0, h0⟩ : Fin n) ∈ A then 1 else 0 else 0) +
  (if h1 : 1 < n then if (⟨1, h1⟩ : Fin n) ∈ A then 2 else 0 else 0)

private def bitPair (b0 b1 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0)

private lemma bitXor2_bitPair (b0 b1 a0 a1 : Bool) :
    bitXor2 (bitPair b0 b1) (bitPair a0 a1) = bitPair (bne b0 a0) (bne b1 a1) := by
  cases b0 <;> cases b1 <;> cases a0 <;> cases a1 <;> rfl

private lemma bitAnd2_bitPair (a0 a1 b0 b1 : Bool) :
    bitAnd2 (bitPair a0 a1) (bitPair b0 b1) = bitPair (a0 && b0) (a1 && b1) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl

private lemma bitAnd2_xor3_bitPair (a0 a1 b0 b1 : Bool) :
    bitAnd2 (bitPair a0 a1) (bitXor2 3 (bitPair b0 b1)) = bitPair (a0 && !b0) (a1 && !b1) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl

private lemma bool_sdiff_eq (b a : Bool) (h : a = true → b = true) :
    (b && !a) = bne b a ∧ (a && b) = a := by
  cases b <;> cases a <;> simp_all

private lemma bool_union_eq (b a : Bool) (h : a = true → b = false) :
    (b || a) = bne b a ∧ (a && !b) = a := by
  cases b <;> cases a <;> simp_all

private def memBit {n : ℕ} (k : ℕ) (s : Finset (Fin n)) : Bool :=
  if h : k < n then decide ((⟨k, h⟩ : Fin n) ∈ s) else false

private lemma memBit_sdiff {n : ℕ} (k : ℕ) (L A : Finset (Fin n)) :
    memBit k (L \ A) = (memBit k L && !(memBit k A)) := by
  by_cases h : k < n <;> simp [memBit, h, Finset.mem_sdiff]

private lemma memBit_union {n : ℕ} (k : ℕ) (L A : Finset (Fin n)) :
    memBit k (L ∪ A) = (memBit k L || memBit k A) := by
  by_cases h : k < n <;> simp [memBit, h, Finset.mem_union]

private lemma fastMask2_eq_bitPair {n : ℕ} (u : BridgeState n) :
    fastMask2 u = bitPair (memBit 0 u.left) (memBit 1 u.left) := by
  simp only [fastMask2, bitPair, memBit]
  congr 1
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

private lemma stepFastMask2_eq_bitPair {n : ℕ} (A : Finset (Fin n)) :
    stepFastMask2 A = bitPair (memBit 0 A) (memBit 1 A) := by
  simp only [stepFastMask2, bitPair, memBit]
  congr 1
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

private lemma fastMask2_sdiff {n : ℕ} {L A : Finset (Fin n)} (hsub : A ⊆ L) :
    fastMask2 (⟨L \ A, .right⟩ : BridgeState n) =
      bitXor2 (fastMask2 ⟨L, .left⟩) (stepFastMask2 A) ∧
    bitAnd2 (stepFastMask2 A) (fastMask2 ⟨L, .left⟩) = stepFastMask2 A := by
  have h0 : (memBit 0 L && !(memBit 0 A)) = bne (memBit 0 L) (memBit 0 A) ∧
      (memBit 0 A && memBit 0 L) = memBit 0 A :=
    bool_sdiff_eq _ _ fun ha ↦ by
      simp only [memBit] at ha ⊢
      split_ifs at ha ⊢ with h
      exact decide_eq_true (hsub (of_decide_eq_true ha))
  have h1 : (memBit 1 L && !(memBit 1 A)) = bne (memBit 1 L) (memBit 1 A) ∧
      (memBit 1 A && memBit 1 L) = memBit 1 A :=
    bool_sdiff_eq _ _ fun ha ↦ by
      simp only [memBit] at ha ⊢
      split_ifs at ha ⊢ with h
      exact decide_eq_true (hsub (of_decide_eq_true ha))
  rw [fastMask2_eq_bitPair, fastMask2_eq_bitPair, stepFastMask2_eq_bitPair]
  simp only [memBit_sdiff]
  rw [h0.1, h1.1, bitXor2_bitPair, bitAnd2_bitPair, h0.2, h1.2]
  exact ⟨rfl, rfl⟩

private lemma fastMask2_union {n : ℕ} {L A : Finset (Fin n)} (hsub : A ⊆ Lᶜ) :
    fastMask2 (⟨L ∪ A, .left⟩ : BridgeState n) =
      bitXor2 (fastMask2 ⟨L, .right⟩) (stepFastMask2 A) ∧
    bitAnd2 (stepFastMask2 A) (bitXor2 3 (fastMask2 ⟨L, .right⟩)) = stepFastMask2 A := by
  have h0 : (memBit 0 L || memBit 0 A) = bne (memBit 0 L) (memBit 0 A) ∧
      (memBit 0 A && !(memBit 0 L)) = memBit 0 A :=
    bool_union_eq _ _ fun ha ↦ by
      simp only [memBit] at ha ⊢
      split_ifs at ha ⊢ with h
      exact decide_eq_false (Finset.mem_compl.mp (hsub (of_decide_eq_true ha)))
  have h1 : (memBit 1 L || memBit 1 A) = bne (memBit 1 L) (memBit 1 A) ∧
      (memBit 1 A && !(memBit 1 L)) = memBit 1 A :=
    bool_union_eq _ _ fun ha ↦ by
      simp only [memBit] at ha ⊢
      split_ifs at ha ⊢ with h
      exact decide_eq_false (Finset.mem_compl.mp (hsub (of_decide_eq_true ha)))
  rw [fastMask2_eq_bitPair, fastMask2_eq_bitPair, stepFastMask2_eq_bitPair]
  simp only [memBit_union]
  rw [h0.1, h1.1, bitXor2_bitPair, bitAnd2_xor3_bitPair, h0.2, h1.2]
  exact ⟨rfl, rfl⟩

private lemma pop2_stepFastMask2 {n : ℕ} (A : Finset (Fin n)) :
    pop2 (stepFastMask2 A) = (A.filter (fun i : Fin n ↦ i.val < 2)).card := by
  by_cases h0 : 0 < n <;> by_cases h1 : 1 < n
  · by_cases hi0 : (⟨0, h0⟩ : Fin n) ∈ A <;> by_cases hi1 : (⟨1, h1⟩ : Fin n) ∈ A
    · have hval : stepFastMask2 A = 3 := by simp [stepFastMask2, h0, h1, hi0, hi1]
      have hfilt : A.filter (fun i : Fin n ↦ i.val < 2) = {⟨0, h0⟩, ⟨1, h1⟩} := by
        ext ⟨xv, hxlt⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨hxA, hx2⟩
          rcases (by omega : xv = 0 ∨ xv = 1) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hi0, by omega⟩
          · exact ⟨hi1, by omega⟩
      have hne : (⟨0, h0⟩ : Fin n) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
      rw [hval, hfilt, Finset.card_pair hne]
      rfl
    · have hval : stepFastMask2 A = 1 := by simp [stepFastMask2, h0, h1, hi0, hi1]
      have hfilt : A.filter (fun i : Fin n ↦ i.val < 2) = {⟨0, h0⟩} := by
        ext ⟨xv, hxlt⟩
        simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨hxA, hx2⟩
          rcases (by omega : xv = 0 ∨ xv = 1) with rfl | rfl
          · rfl
          · exact absurd hxA hi1
        · rintro rfl
          exact ⟨hi0, by omega⟩
      rw [hval, hfilt, Finset.card_singleton]
      rfl
    · have hval : stepFastMask2 A = 2 := by simp [stepFastMask2, h0, h1, hi0, hi1]
      have hfilt : A.filter (fun i : Fin n ↦ i.val < 2) = {⟨1, h1⟩} := by
        ext ⟨xv, hxlt⟩
        simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨hxA, hx2⟩
          rcases (by omega : xv = 0 ∨ xv = 1) with rfl | rfl
          · exact absurd hxA hi0
          · rfl
        · rintro rfl
          exact ⟨hi1, by omega⟩
      rw [hval, hfilt, Finset.card_singleton]
      rfl
    · have hval : stepFastMask2 A = 0 := by simp [stepFastMask2, h0, h1, hi0, hi1]
      have hfilt : A.filter (fun i : Fin n ↦ i.val < 2) = ∅ := by
        ext ⟨xv, hxlt⟩
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hxA hx2
        rcases (by omega : xv = 0 ∨ xv = 1) with rfl | rfl
        · exact hi0 hxA
        · exact hi1 hxA
      rw [hval, hfilt, Finset.card_empty]
      rfl
  · by_cases hi0 : (⟨0, h0⟩ : Fin n) ∈ A
    · have hval : stepFastMask2 A = 1 := by simp [stepFastMask2, h0, h1, hi0]
      have hfilt : A.filter (fun i : Fin n ↦ i.val < 2) = {⟨0, h0⟩} := by
        ext ⟨xv, hxlt⟩
        simp only [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨_, _⟩
          omega
        · rintro rfl
          exact ⟨hi0, by omega⟩
      rw [hval, hfilt, Finset.card_singleton]
      rfl
    · have hval : stepFastMask2 A = 0 := by simp [stepFastMask2, h0, h1, hi0]
      have hfilt : A.filter (fun i : Fin n ↦ i.val < 2) = ∅ := by
        ext ⟨xv, hxlt⟩
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hxA _
        have : xv = 0 := by omega
        subst this
        exact hi0 hxA
      rw [hval, hfilt, Finset.card_empty]
      rfl
  · have h1' : ¬ (1 < n) := by omega
    have hval : stepFastMask2 A = 0 := by simp [stepFastMask2, h0, h1']
    have hfilt : A.filter (fun i : Fin n ↦ i.val < 2) = ∅ := by
      ext ⟨xv, hxlt⟩
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _
      omega
    rw [hval, hfilt, Finset.card_empty]
    rfl
  · have h1' : ¬ (1 < n) := by omega
    have hval : stepFastMask2 A = 0 := by simp [stepFastMask2, h0, h1']
    have hfilt : A.filter (fun i : Fin n ↦ i.val < 2) = ∅ := by
      ext ⟨xv, hxlt⟩
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _
      omega
    rw [hval, hfilt, Finset.card_empty]
    rfl

private lemma card_split_fast2 {n : ℕ} (A : Finset (Fin n)) :
    pop2 (stepFastMask2 A) + (stepSlowSet 2 A).card = A.card := by
  have hslow : (stepSlowSet 2 A).card = (A.filter (fun i : Fin n ↦ 2 ≤ i.val)).card :=
    Finset.card_image_of_injective _ strictMono_crossingTime.injective
  have hcongr : A.filter (fun i : Fin n ↦ ¬ i.val < 2) =
      A.filter (fun i : Fin n ↦ 2 ≤ i.val) := by
    ext i
    simp only [Finset.mem_filter, not_lt]
  rw [pop2_stepFastMask2, hslow, ← hcongr,
    Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ i.val < 2)]

private lemma maxFast2_le_moveCost {n : ℕ} (A : Finset (Fin n)) :
    maxFast2 (stepFastMask2 A) ≤ moveCost A := by
  by_cases h1 : ∃ hn : 1 < n, (⟨1, hn⟩ : Fin n) ∈ A
  · rcases h1 with ⟨hn, hi1⟩
    have hle := crossingTime_le_moveCost hi1
    simp only [crossingTime_def] at hle
    have hle2 : maxFast2 (stepFastMask2 A) ≤ 2 := by
      dsimp [maxFast2]
      split_ifs <;> omega
    omega
  · by_cases h0 : ∃ hn : 0 < n, (⟨0, hn⟩ : Fin n) ∈ A
    · rcases h0 with ⟨hn0, hi0⟩
      have hstep1 : stepFastMask2 A = 1 := by
        by_cases hn1 : 1 < n
        · have hnot1 : (⟨1, hn1⟩ : Fin n) ∉ A := fun hm ↦ h1 ⟨hn1, hm⟩
          simp [stepFastMask2, hn0, hi0, hn1, hnot1]
        · simp [stepFastMask2, hn0, hi0, hn1]
      have hm1 : maxFast2 (stepFastMask2 A) = 1 := by
        rw [hstep1]
        rfl
      have hle := crossingTime_le_moveCost hi0
      simp only [crossingTime_def] at hle
      omega
    · have hstep0 : stepFastMask2 A = 0 := by
        by_cases hn0 : 0 < n
        · have hnot0 : (⟨0, hn0⟩ : Fin n) ∉ A := fun hm ↦ h0 ⟨hn0, hm⟩
          by_cases hn1 : 1 < n
          · have hnot1 : (⟨1, hn1⟩ : Fin n) ∉ A := fun hm ↦ h1 ⟨hn1, hm⟩
            simp [stepFastMask2, hn0, hnot0, hn1, hnot1]
          · simp [stepFastMask2, hn0, hnot0, hn1]
        · have hn1 : ¬ (1 < n) := by omega
          simp [stepFastMask2, hn0, hn1]
      have hm0 : maxFast2 (stepFastMask2 A) = 0 := by
        rw [hstep0]
        rfl
      omega

/-- Core step invariant for capacity `c = 2`: every valid crossing `BridgeStep 2 n u v A`
satisfies both the cost potential inequality and the lexicographic `4 * cost + personTrips 1`
potential inequality. -/
theorem pot2_step {n : ℕ} {u v : BridgeState n} {A : Finset (Fin n)}
    (hstep : BridgeStep 2 n u v A) :
    pot2Cost u ≤ (moveCost A : ℤ) + pot2Cost v ∧
    pot2Lex u ≤ 4 * (moveCost A : ℤ) +
      (if h0 : 0 < n then if (⟨0, h0⟩ : Fin n) ∈ A then (1 : ℤ) else 0 else 0) +
      pot2Lex v := by
  have hne : A.Nonempty := hstep.nonempty
  have hcap : A.card ≤ 2 := hstep.card_le
  have hcard_split := card_split_fast2 A
  have hk_min : 1 ≤ pop2 (stepFastMask2 A) + (stepSlowSet 2 A).card := by
    have := hne.card_pos
    omega
  have hk_max : pop2 (stepFastMask2 A) + (stepSlowSet 2 A).card ≤ 2 := by omega
  have hp1_eq : ((stepFastMask2 A % 2 : ℕ) : ℤ) =
      if h0 : 0 < n then if (⟨0, h0⟩ : Fin n) ∈ A then (1 : ℤ) else 0 else 0 := by
    simp only [stepFastMask2]
    by_cases h0 : 0 < n
    · by_cases hi0 : (⟨0, h0⟩ : Fin n) ∈ A
      · by_cases h1 : 1 < n
        · by_cases hi1 : (⟨1, h1⟩ : Fin n) ∈ A <;> simp [h0, hi0, h1, hi1]
        · simp [h0, hi0, h1]
      · by_cases h1 : 1 < n
        · by_cases hi1 : (⟨1, h1⟩ : Fin n) ∈ A <;> simp [h0, hi0, h1, hi1]
        · simp [h0, hi0, h1]
    · have h1 : ¬ (1 < n) := by omega
      simp [h0, h1]
  cases hstep with
  | @forward L A hsub hne hcap =>
    obtain ⟨hmask_next, hokMask⟩ := fastMask2_sdiff hsub
    obtain ⟨hDslow, hsdiff_eq⟩ := stepSlowSet_sdiff (K := 2) hsub
    have hrem := validStep2_all_nat .left (S := fastMask2 ⟨L, .left⟩)
      (r := (slowSet 2 ⟨L, .left⟩).card)
      (mask := stepFastMask2 A) (kU := (stepSlowSet 2 A).card)
      (fastMask2_lt _) (by simp [stepFastMask2]; split_ifs <;> omega) (by omega)
      hokMask hk_min hk_max (fun _ ↦ Finset.card_le_card hDslow)
    rcases hrem with ⟨hrcost, hrlex⟩
    have hrnext : (slowSet 2 (⟨L \ A, .right⟩ : BridgeState n)).card =
        (slowSet 2 ⟨L, .left⟩).card - (stepSlowSet 2 A).card := by
      rw [hsdiff_eq, Finset.card_sdiff_of_subset hDslow]
    rcases Nat.eq_zero_or_pos (stepSlowSet 2 A).card with hk0 | hkpos
    · have hDslow_empty : stepSlowSet 2 A = ∅ := Finset.card_eq_zero.mp hk0
      have hU_eq : slowSet 2 (⟨L \ A, .right⟩ : BridgeState n) = slowSet 2 ⟨L, .left⟩ := by
        rw [hsdiff_eq, hDslow_empty, Finset.sdiff_empty]
      have hmf : (maxFast2 (stepFastMask2 A) : ℤ) ≤ (moveCost A : ℤ) :=
        Int.ofNat_le.mpr (maxFast2_le_moveCost A)
      simp only [hk0, ↓reduceIte, Nat.sub_zero] at hrcost hrlex
      have hrcostZ : (rem2Cost .left (fastMask2 ⟨L, .left⟩) (slowSet 2 ⟨L, .left⟩).card : ℤ) ≤
          (maxFast2 (stepFastMask2 A) : ℤ) +
            (rem2Cost .right (bitXor2 (fastMask2 ⟨L, .left⟩) (stepFastMask2 A))
              (slowSet 2 ⟨L, .left⟩).card : ℤ) := by
        exact_mod_cast hrcost
      have hrlexZ : (rem2Lex .left (fastMask2 ⟨L, .left⟩) (slowSet 2 ⟨L, .left⟩).card : ℤ) ≤
          4 * (maxFast2 (stepFastMask2 A) : ℤ) + ((stepFastMask2 A % 2 : ℕ) : ℤ) +
            (rem2Lex .right (bitXor2 (fastMask2 ⟨L, .left⟩) (stepFastMask2 A))
              (slowSet 2 ⟨L, .left⟩).card : ℤ) := by
        exact_mod_cast hrlex
      rw [hp1_eq] at hrlexZ
      simp only [pot2Cost, pot2Lex, hmask_next, hU_eq]
      omega
    · have Dne : (stepSlowSet 2 A).Nonempty := Finset.card_pos.mp hkpos
      have hnorm := normStride_sdiff_le (c := 2) le_rfl 3 hDslow Dne (by omega)
        (fun x hx ↦ slowSet_ge hx)
      rw [← hsdiff_eq] at hnorm
      have hd0_le : ((stepSlowSet 2 A).max' Dne : ℤ) ≤ (moveCost A : ℤ) := by
        have hmem : (stepSlowSet 2 A).max' Dne ∈ stepSlowSet 2 A := Finset.max'_mem _ Dne
        have hmem' : (stepSlowSet 2 A).max' Dne ∈
            (A.filter (fun i : Fin n ↦ 2 ≤ i.val)).image crossingTime := by
          simpa [stepSlowSet_def] using hmem
        rcases Finset.mem_image.mp hmem' with ⟨i, hi, hi_eq⟩
        rw [Finset.mem_filter] at hi
        exact Int.ofNat_le.mpr (hi_eq ▸ crossingTime_le_moveCost hi.1)
      have hk_ne : (stepSlowSet 2 A).card ≠ 0 := by omega
      simp only [hk_ne, ↓reduceIte] at hrcost hrlex
      have hrcostZ : (rem2Cost .left (fastMask2 ⟨L, .left⟩) (slowSet 2 ⟨L, .left⟩).card : ℤ) ≤
          3 + (rem2Cost .right (bitXor2 (fastMask2 ⟨L, .left⟩) (stepFastMask2 A))
            ((slowSet 2 ⟨L, .left⟩).card - (stepSlowSet 2 A).card) : ℤ) := by
        exact_mod_cast hrcost
      have hrlexZ : (rem2Lex .left (fastMask2 ⟨L, .left⟩) (slowSet 2 ⟨L, .left⟩).card : ℤ) ≤
          4 * 3 + ((stepFastMask2 A % 2 : ℕ) : ℤ) +
            (rem2Lex .right (bitXor2 (fastMask2 ⟨L, .left⟩) (stepFastMask2 A))
              ((slowSet 2 ⟨L, .left⟩).card - (stepSlowSet 2 A).card) : ℤ) := by
        exact_mod_cast hrlex
      rw [hp1_eq] at hrlexZ
      simp only [pot2Cost, pot2Lex, hmask_next, hrnext]
      omega
  | @backward L A hsub hne hcap =>
    obtain ⟨hmask_next, hokMask⟩ := fastMask2_union hsub
    obtain ⟨hdisj, hunion_eq⟩ := stepSlowSet_union (K := 2) hsub
    have hrem := validStep2_all_nat .right (S := fastMask2 ⟨L, .right⟩)
      (r := (slowSet 2 ⟨L, .right⟩).card)
      (mask := stepFastMask2 A) (kU := (stepSlowSet 2 A).card)
      (fastMask2_lt _) (by simp [stepFastMask2]; split_ifs <;> omega) (by omega)
      hokMask hk_min hk_max (fun h ↦ by contradiction)
    rcases hrem with ⟨hrcost, hrlex⟩
    have hrnext : (slowSet 2 (⟨L ∪ A, .left⟩ : BridgeState n)).card =
        (slowSet 2 ⟨L, .right⟩).card + (stepSlowSet 2 A).card := by
      rw [hunion_eq, Finset.card_union_of_disjoint hdisj]
    rcases Nat.eq_zero_or_pos (stepSlowSet 2 A).card with hk0 | hkpos
    · have hDslow_empty : stepSlowSet 2 A = ∅ := Finset.card_eq_zero.mp hk0
      have hU_eq : slowSet 2 (⟨L ∪ A, .left⟩ : BridgeState n) = slowSet 2 ⟨L, .right⟩ := by
        rw [hunion_eq, hDslow_empty, Finset.union_empty]
      have hmf : (maxFast2 (stepFastMask2 A) : ℤ) ≤ (moveCost A : ℤ) :=
        Int.ofNat_le.mpr (maxFast2_le_moveCost A)
      simp only [hk0, ↓reduceIte, Nat.add_zero] at hrcost hrlex
      have hrcostZ : (rem2Cost .right (fastMask2 ⟨L, .right⟩) (slowSet 2 ⟨L, .right⟩).card : ℤ) ≤
          (maxFast2 (stepFastMask2 A) : ℤ) +
            (rem2Cost .left (bitXor2 (fastMask2 ⟨L, .right⟩) (stepFastMask2 A))
              (slowSet 2 ⟨L, .right⟩).card : ℤ) := by
        exact_mod_cast hrcost
      have hrlexZ : (rem2Lex .right (fastMask2 ⟨L, .right⟩) (slowSet 2 ⟨L, .right⟩).card : ℤ) ≤
          4 * (maxFast2 (stepFastMask2 A) : ℤ) + ((stepFastMask2 A % 2 : ℕ) : ℤ) +
            (rem2Lex .left (bitXor2 (fastMask2 ⟨L, .right⟩) (stepFastMask2 A))
              (slowSet 2 ⟨L, .right⟩).card : ℤ) := by
        exact_mod_cast hrlex
      rw [hp1_eq] at hrlexZ
      simp only [pot2Cost, pot2Lex, hmask_next, hU_eq]
      omega
    · have Dne : (stepSlowSet 2 A).Nonempty := Finset.card_pos.mp hkpos
      have hsubU : slowSet 2 (⟨L, .right⟩ : BridgeState n) ⊆
          slowSet 2 (⟨L ∪ A, .left⟩ : BridgeState n) := by
        rw [hunion_eq]
        exact Finset.subset_union_left
      have hnorm : normStride 2 3 (slowSet 2 (⟨L, .right⟩ : BridgeState n)) ≤
          normStride 2 3 (slowSet 2 (⟨L ∪ A, .left⟩ : BridgeState n)) :=
        normStride_subset_le (by omega) 3 hsubU (fun x hx ↦ slowSet_ge hx)
      have h3_le : (3 : ℤ) ≤ (moveCost A : ℤ) := by
        obtain ⟨d0, hd0⟩ := Dne
        have hd0_ge : 3 ≤ d0 := stepSlowSet_ge hd0
        rw [stepSlowSet_def, Finset.mem_image] at hd0
        rcases hd0 with ⟨i, hi, rfl⟩
        rw [Finset.mem_filter] at hi
        have hle := crossingTime_le_moveCost hi.1
        omega
      have hk_ne : (stepSlowSet 2 A).card ≠ 0 := by omega
      simp only [hk_ne, ↓reduceIte] at hrcost hrlex
      have hrcostZ : (rem2Cost .right (fastMask2 ⟨L, .right⟩) (slowSet 2 ⟨L, .right⟩).card : ℤ) ≤
          3 + (rem2Cost .left (bitXor2 (fastMask2 ⟨L, .right⟩) (stepFastMask2 A))
            ((slowSet 2 ⟨L, .right⟩).card + (stepSlowSet 2 A).card) : ℤ) := by
        exact_mod_cast hrcost
      have hrlexZ : (rem2Lex .right (fastMask2 ⟨L, .right⟩) (slowSet 2 ⟨L, .right⟩).card : ℤ) ≤
          4 * 3 + ((stepFastMask2 A % 2 : ℕ) : ℤ) +
            (rem2Lex .left (bitXor2 (fastMask2 ⟨L, .right⟩) (stepFastMask2 A))
              ((slowSet 2 ⟨L, .right⟩).card + (stepSlowSet 2 A).card) : ℤ) := by
        exact_mod_cast hrlex
      rw [hp1_eq] at hrlexZ
      simp only [pot2Cost, pot2Lex, hmask_next, hrnext]
      omega

/-- Schedule-level cost and lexicographic potential lower bounds for capacity `c = 2`. -/
theorem pot2_schedule {n : ℕ} {u v : BridgeState n} (s : BridgeSchedule 2 n u v) :
    pot2Cost u ≤ (s.cost : ℤ) + pot2Cost v ∧
    pot2Lex u ≤ 4 * (s.cost : ℤ) +
      (if h0 : 0 < n then (s.personTrips ⟨0, h0⟩ : ℤ) else 0) +
      pot2Lex v := by
  induction s with
  | nil => simp
  | cons A h rest ih =>
    obtain ⟨h1, h2⟩ := pot2_step h
    rcases ih with ⟨ih1, ih2⟩
    simp only [BridgeSchedule.cost_cons, BridgeSchedule.personTrips_cons]
    refine ⟨by omega, ?_⟩
    by_cases h0 : 0 < n
    · simp only [h0, ↓reduceDIte] at h2 ih2 ⊢
      push_cast
      omega
    · simp only [h0, ↓reduceDIte] at h2 ih2 ⊢
      push_cast
      omega

@[simp]
theorem pot2Cost_terminal (n : ℕ) : pot2Cost (terminalState n) = 0 := by
  have hs : slowSet 2 (terminalState n) = ∅ := by simp [slowSet_def, terminalState_def]
  have hf : fastMask2 (terminalState n) = 0 := by simp [fastMask2, terminalState_def]
  have hd : descList (∅ : Finset ℕ) = [] := by simp [descList_def]
  have htorch : (terminalState n).torch = .right := rfl
  rw [pot2Cost, hs, hf, htorch, normStride_def, hd, strideSum_nil, Finset.card_empty,
    ceilDiv_zero_left, rem2Cost]
  norm_num

@[simp]
theorem pot2Lex_terminal (n : ℕ) : pot2Lex (terminalState n) = 0 := by
  have hs : slowSet 2 (terminalState n) = ∅ := by simp [slowSet_def, terminalState_def]
  have hf : fastMask2 (terminalState n) = 0 := by simp [fastMask2, terminalState_def]
  have hd : descList (∅ : Finset ℕ) = [] := by simp [descList_def]
  have htorch : (terminalState n).torch = .right := rfl
  rw [pot2Lex, hs, hf, htorch, normStride_def, hd, strideSum_nil, Finset.card_empty,
    ceilDiv_zero_left, rem2Lex]
  norm_num

/-! ### Exact Closed Form for `pot2Cost` and `pot2Lex` on Canonical States -/

private lemma strideSum_two_Icc (m : ℕ) (hm : 2 ≤ m) :
    4 * (strideSum 2 (descList (Finset.Icc 3 m)) : ℤ) =
      (m : ℤ) ^ 2 + 2 * (m : ℤ) - 8 + if m % 2 = 0 then 0 else 5 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m 5 with hlt5 | hge5
    · have hcases : m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hcases with rfl | rfl | rfl
      · have hIcc : Finset.Icc 3 2 = ∅ := rfl
        rw [hIcc]
        simp [descList_def]
      · have hIcc : Finset.Icc 3 3 = {3} := rfl
        rw [hIcc]
        simp [descList_def]
      · rw [descList_Icc_cons 3 4 (by omega) (by omega),
          descList_Icc_cons 3 3 (by omega) (by omega)]
        have hIcc : Finset.Icc 3 2 = ∅ := rfl
        rw [hIcc]
        simp [descList_def]
    · rw [strideSum_Icc_add 2 2 m (by omega) (by omega)]
      have ih2 := ih (m - 2) (by omega) (by omega)
      have hmod : (m - 2) % 2 = m % 2 := by omega
      have hm_sub : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := Nat.cast_sub (by omega)
      rw [hmod, hm_sub] at ih2
      push_cast
      split_ifs at ih2 ⊢ <;> nlinarith

/-- Closed-form integer value of `pot2Cost (canonicalState n k)` for `2 ≤ k ≤ n`. -/
theorem pot2Cost_canonicalState_eq {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    4 * pot2Cost (canonicalState n k) = (k : ℤ) ^ 2 + 12 * (k : ℤ) - 20 +
      if k % 2 = 0 then 0 else -1 := by
  have hfast : fastMask2 (canonicalState n k) = 3 := by
    simp only [fastMask2, canonicalState_def, Finset.mem_filter, Finset.mem_univ, true_and]
    have h0 : 0 < n := by omega
    have h1 : 1 < n := by omega
    simp [h0, h1, (by omega : (0 : ℕ) < k), (by omega : (1 : ℕ) < k)]
  have hs : slowSet 2 (canonicalState n k) = Finset.Icc 3 k := slowSet_canonicalState 2 n k hkn
  have hcard : (slowSet 2 (canonicalState n k)).card = k - 2 := by
    rw [hs, Nat.card_Icc]
    omega
  have hrem_eq : (rem2Cost .left 3 (k - 2) : ℤ) = 4 * (k : ℤ) - 6 := by
    have hbase : ∀ r < 4, rem2Cost .left 3 r = 4 * r + 2 := by decide
    rcases lt_or_ge (k - 2) 4 with hlt | hge
    · have h := hbase (k - 2) hlt
      omega
    · have hm4 : ¬ (k - 2 < 4) := by omega
      have hidx : 2 + (k - 2 - 2) % 2 < 4 := by omega
      have hb := hbase (2 + (k - 2 - 2) % 2) hidx
      have hget : [2, 6, 10, 14].getD (2 + (k - 2 - 2) % 2) 0 =
          rem2Cost .left 3 (2 + (k - 2 - 2) % 2) := by
        simp [rem2Cost, hidx]
      simp only [rem2Cost, hm4, ↓reduceIte]
      omega
  have hceil : ceilDiv (k - 2) 2 = (k - 1) / 2 := by
    simp only [ceilDiv_def]
    omega
  have hdivNat : 2 * ((k - 1) / 2) = k - 1 - if k % 2 = 0 then 1 else 0 := by
    split_ifs <;> omega
  have hdivZ : 2 * (((k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) - 1 - if k % 2 = 0 then 1 else 0 := by
    split_ifs at hdivNat ⊢ <;> omega
  have htorch : (canonicalState n k).torch = .left := rfl
  have hsm := strideSum_two_Icc k hk2
  simp only [pot2Cost, normStride_def, hfast, htorch, hcard, hrem_eq, hceil]
  rw [hs]
  have hkZ : (2 : ℤ) ≤ (k : ℤ) := by omega
  push_cast [hkZ]
  split_ifs at hsm hdivZ ⊢ <;> omega

/-- Closed-form integer value of `pot2Lex (canonicalState n k)` for `1 ≤ k ≤ n`. -/
theorem pot2Lex_canonicalState_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    pot2Lex (canonicalState n k) =
      (if k = 1 then 4 else (k : ℤ) ^ 2 + 12 * (k : ℤ) - 20 +
        if k % 2 = 0 then 0 else -1) +
      (2 * (((k - 1) / 2 : ℕ) : ℤ) + 1) := by
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hfast : fastMask2 (canonicalState n 1) = 1 := by
      simp only [fastMask2, canonicalState_def, Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : 0 < n := by omega
      by_cases h1 : 1 < n
      · simp [h0, h1]
      · simp [h0, h1]
    have hs : slowSet 2 (canonicalState n 1) = ∅ := by
      ext x
      simp only [slowSet_def, canonicalState_def, crossingTime_def, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists,
        not_and]
      intro i hik hi2
      omega
    have hd : descList (∅ : Finset ℕ) = [] := by simp [descList_def]
    have htorch : (canonicalState n 1).torch = .left := rfl
    rw [pot2Lex, normStride_def, hfast, hs, htorch, hd, strideSum_nil, Finset.card_empty,
      ceilDiv_zero_left, rem2Lex]
    norm_num
  · have hnot1 : k ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)]
    have hfast : fastMask2 (canonicalState n k) = 3 := by
      simp only [fastMask2, canonicalState_def, Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : 0 < n := by omega
      have h1 : 1 < n := by omega
      simp [h0, h1, (by omega : (0 : ℕ) < k), (by omega : (1 : ℕ) < k)]
    have hs : slowSet 2 (canonicalState n k) = Finset.Icc 3 k := slowSet_canonicalState 2 n k hkn
    have hcard : (slowSet 2 (canonicalState n k)).card = k - 2 := by
      rw [hs, Nat.card_Icc]
      omega
    have hrem_eq : (rem2Lex .left 3 (k - 2) : ℤ) =
        17 * (k : ℤ) - 25 + if k % 2 = 0 then 0 else 1 := by
      have hbase : ∀ r < 4, rem2Lex .left 3 r = 17 * r + 9 + if r % 2 = 0 then 0 else 1 := by
        decide
      rcases lt_or_ge (k - 2) 4 with hlt | hge
      · have h := hbase (k - 2) hlt
        have hkZ : (2 : ℤ) ≤ (k : ℤ) := by omega
        split_ifs at h ⊢ <;> omega
      · have hm4 : ¬ (k - 2 < 4) := by omega
        have hidx : 2 + (k - 2 - 2) % 2 < 4 := by omega
        have hb := hbase (2 + (k - 2 - 2) % 2) hidx
        have hget : [9, 27, 43, 61].getD (2 + (k - 2 - 2) % 2) 0 =
            rem2Lex .left 3 (2 + (k - 2 - 2) % 2) := by
          simp [rem2Lex, hidx]
        simp only [rem2Lex, hm4, ↓reduceIte]
        rw [hget]
        split_ifs at hb ⊢ <;> omega
    have hceil : ceilDiv (k - 2) 2 = (k - 1) / 2 := by
      simp only [ceilDiv_def]
      omega
    have hdivNat : 2 * ((k - 1) / 2) = k - 1 - if k % 2 = 0 then 1 else 0 := by
      split_ifs <;> omega
    have hdivZ : 2 * (((k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) - 1 - if k % 2 = 0 then 1 else 0 := by
      split_ifs at hdivNat ⊢ <;> omega
    have htorch : (canonicalState n k).torch = .left := rfl
    have hsm := strideSum_two_Icc k hk2
    simp only [pot2Lex, normStride_def, hfast, htorch, hcard, hrem_eq, hceil]
    rw [hs]
    have hkZ : (2 : ℤ) ≤ (k : ℤ) := by omega
    push_cast [hkZ]
    split_ifs at hsm hdivZ ⊢ <;> omega

/-! ### Explicit Optimal Schedules, Recurrence `Eq. (3)`, and `Theorem 1` -/

/-- Explicit 4-step canonical reduction block from `S_k` to `S_{k-2}` (`k ≥ 4`) of cost `k + 5`
and 2 crossings by person 1: `{1, 2} → R`, `{1} → L`, `{k-1, k} → R`, `{2} → L`. -/
def reduceTwoBlock (n k : ℕ) (hk4 : 4 ≤ k) (hkn : k ≤ n) :
    BridgeSchedule 2 n (canonicalState n k) (canonicalState n (k - 2)) := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  let pk1 : Fin n := ⟨k - 2, by omega⟩
  let pk : Fin n := ⟨k - 1, by omega⟩
  have hp0 : p0.val = 0 := rfl
  have hp1 : p1.val = 1 := rfl
  have hpk1 : pk1.val = k - 2 := rfl
  have hpk : pk.val = k - 1 := rfl
  let L0 := (canonicalState n k).left
  let A1 : Finset (Fin n) := {p0, p1}
  let L1 := L0 \ A1
  let A2 : Finset (Fin n) := {p0}
  let L2 := L1 ∪ A2
  let A3 : Finset (Fin n) := {pk1, pk}
  let L3 := L2 \ A3
  let A4 : Finset (Fin n) := {p1}
  have h1 : BridgeStep 2 n ⟨L0, .left⟩ ⟨L1, .right⟩ A1 := by
    refine .forward ?_ ⟨p0, by simp [A1]⟩ ?_
    · intro x hx
      simp only [A1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [L0, canonicalState_def, hp0, hp1] <;> omega
    · exact le_trans (Finset.card_insert_le _ _) (by simp)
  have h2 : BridgeStep 2 n ⟨L1, .right⟩ ⟨L2, .left⟩ A2 := by
    refine .backward ?_ ⟨p0, by simp [A2]⟩ (by simp [A2])
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    simp [L1, A1, Fin.ext_iff, hp0, hp1]
  have h3 : BridgeStep 2 n ⟨L2, .left⟩ ⟨L3, .right⟩ A3 := by
    refine .forward ?_ ⟨pk1, by simp [A3]⟩ ?_
    · intro x hx
      simp only [A3, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;>
        simp only [L2, L1, A1, L0, canonicalState_def, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff, hp0, hp1, hpk1, hpk] <;> omega
    · exact le_trans (Finset.card_insert_le _ _) (by simp)
  have h4 : BridgeStep 2 n ⟨L3, .right⟩ (canonicalState n (k - 2)) A4 := by
    have hL4 : L3 ∪ A4 = (canonicalState n (k - 2)).left := by
      ext x
      have hxlt := x.isLt
      simp only [L3, L2, L1, A1, A2, A3, A4, L0, canonicalState_def, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff, hp0, hp1, hpk1, hpk]
      omega
    have h4' : BridgeStep 2 n ⟨L3, .right⟩ ⟨L3 ∪ A4, .left⟩ A4 := by
      refine .backward ?_ ⟨p1, by simp [A4]⟩ (by simp [A4])
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      simp [Finset.mem_compl, L3, L2, L1, A1, A2, A3, Fin.ext_iff, hp0, hp1]
    have hst : (⟨L3 ∪ A4, .left⟩ : BridgeState n) = canonicalState n (k - 2) := by
      ext x
      · simp [hL4, canonicalState_def]
      · rfl
    exact hst ▸ h4'
  have hinit : (⟨L0, .left⟩ : BridgeState n) = canonicalState n k := by
    ext x
    · rfl
    · rfl
  exact .cons A1 (hinit ▸ h1) (.cons A2 h2 (.cons A3 h3 (.cons A4 h4 (.nil _))))

/-- The 4-step capacity-`2` reduction block `reduceTwoBlock n k` has total crossing time `k + 5`. -/
theorem reduceTwoBlock_cost (n k : ℕ) (hk4 : 4 ≤ k) (hkn : k ≤ n) :
    (reduceTwoBlock n k hk4 hkn).cost = k + 5 := by
  dsimp only [reduceTwoBlock]
  simp only [BridgeSchedule.cost_cons, BridgeSchedule.cost_nil,
    moveCost_pair, moveCost_singleton, crossingTime_def, Nat.add_zero]
  omega

/-- Person 1 makes exactly `2` crossings during `reduceTwoBlock n k`. -/
theorem reduceTwoBlock_person1Trips (n k : ℕ) (hk4 : 4 ≤ k) (hkn : k ≤ n) :
    (reduceTwoBlock n k hk4 hkn).personTrips ⟨0, by omega⟩ = 2 := by
  dsimp only [reduceTwoBlock]
  simp only [BridgeSchedule.personTrips_cons, BridgeSchedule.personTrips_nil,
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Nat.add_zero]
  have h1 : ¬ (0 = k - 2 ∨ 0 = k - 1) := by omega
  have h2 : ¬ ((0 : ℕ) = 1) := by omega
  simp [h1, h2]

/-- Base schedule from `canonicalState n 2` to `terminalState n` (cost 2, 1 trip by person 1). -/
def baseScheduleTwo (n : ℕ) (hn2 : 2 ≤ n) :
    BridgeSchedule 2 n (canonicalState n 2) (terminalState n) := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  have hp0 : p0.val = 0 := rfl
  have hp1 : p1.val = 1 := rfl
  let A : Finset (Fin n) := {p0, p1}
  have hL : (canonicalState n 2).left \ A = ∅ := by
    ext x
    simp only [canonicalState_def, A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, Fin.ext_iff,
      hp0, hp1, iff_false, not_and, not_or]
    omega
  have hstep : BridgeStep 2 n (canonicalState n 2) ⟨(canonicalState n 2).left \ A, .right⟩ A :=
    .forward (fun x hx ↦ by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hp0, hp1])
      ⟨p0, by simp [A]⟩ (le_trans (Finset.card_insert_le _ _) (by simp))
  have hterm : (⟨(canonicalState n 2).left \ A, .right⟩ : BridgeState n) = terminalState n := by
    ext x
    · simp [hL, terminalState_def]
    · rfl
  exact .cons A (hterm ▸ hstep) (.nil _)

/-- `baseScheduleTwo n` has total crossing time `2`. -/
theorem baseScheduleTwo_cost (n : ℕ) (hn2 : 2 ≤ n) :
    (baseScheduleTwo n hn2).cost = 2 := by
  dsimp only [baseScheduleTwo]
  simp [crossingTime_def]

/-- Person 1 makes `1` crossing in `baseScheduleTwo n`. -/
theorem baseScheduleTwo_person1Trips (n : ℕ) (hn2 : 2 ≤ n) :
    (baseScheduleTwo n hn2).personTrips ⟨0, by omega⟩ = 1 := by
  dsimp only [baseScheduleTwo]
  simp

/-- Base schedule from `canonicalState n 3` to `terminalState n` (cost 6, 3 trips by person 1). -/
def baseScheduleThree (n : ℕ) (hn3 : 3 ≤ n) :
    BridgeSchedule 2 n (canonicalState n 3) (terminalState n) := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  let p2 : Fin n := ⟨2, by omega⟩
  have hp0 : p0.val = 0 := rfl
  have hp1 : p1.val = 1 := rfl
  have hp2 : p2.val = 2 := rfl
  let L0 := (canonicalState n 3).left
  let A1 : Finset (Fin n) := {p0, p2}
  let L1 := L0 \ A1
  let A2 : Finset (Fin n) := {p0}
  let L2 := L1 ∪ A2
  let A3 : Finset (Fin n) := {p0, p1}
  have h1 : BridgeStep 2 n ⟨L0, .left⟩ ⟨L1, .right⟩ A1 :=
    .forward (fun x hx ↦ by
      simp only [A1, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [L0, canonicalState_def, hp0, hp2])
      ⟨p0, by simp [A1]⟩ (le_trans (Finset.card_insert_le _ _) (by simp))
  have h2 : BridgeStep 2 n ⟨L1, .right⟩ ⟨L2, .left⟩ A2 :=
    .backward (fun x hx ↦ by
      rw [Finset.mem_singleton] at hx
      subst hx
      simp [L1, A1, Fin.ext_iff, hp0, hp2]) ⟨p0, by simp [A2]⟩ (by simp [A2])
  have h3 : BridgeStep 2 n ⟨L2, .left⟩ ⟨L2 \ A3, .right⟩ A3 :=
    .forward (fun x hx ↦ by
      simp only [A3, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;>
        simp [L2, L1, A1, A2, L0, canonicalState_def, Fin.ext_iff, hp0, hp1, hp2])
      ⟨p0, by simp [A3]⟩ (le_trans (Finset.card_insert_le _ _) (by simp))
  have hterm : (⟨L2 \ A3, .right⟩ : BridgeState n) = terminalState n := by
    ext x
    · simp only [L2, L1, A1, A2, A3, L0, canonicalState_def, terminalState_def, Finset.mem_sdiff,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, Fin.ext_iff, hp0, hp1, hp2,
        iff_false, not_and, not_or]
      omega
    · rfl
  have hinit : (⟨L0, .left⟩ : BridgeState n) = canonicalState n 3 := by
    ext x
    · rfl
    · rfl
  exact .cons A1 (hinit ▸ h1) (.cons A2 h2 (.cons A3 (hterm ▸ h3) (.nil _)))

/-- `baseScheduleThree n` has total crossing time `6`. -/
theorem baseScheduleThree_cost (n : ℕ) (hn3 : 3 ≤ n) :
    (baseScheduleThree n hn3).cost = 6 := by
  dsimp only [baseScheduleThree]
  simp [crossingTime_def]

/-- Person 1 makes `3` crossings in `baseScheduleThree n`. -/
theorem baseScheduleThree_person1Trips (n : ℕ) (hn3 : 3 ≤ n) :
    (baseScheduleThree n hn3).personTrips ⟨0, by omega⟩ = 3 := by
  dsimp only [baseScheduleThree]
  simp

/-- Explicit optimal schedule from `canonicalState n k` to `terminalState n` for `1 ≤ k ≤ n`. -/
def optScheduleTwo (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Σ' s : BridgeSchedule 2 n (canonicalState n k) (terminalState n),
      4 * (s.cost : ℤ) =
        (if k = 1 then 4 else (k : ℤ) ^ 2 + 12 * (k : ℤ) - 20 +
          if k % 2 = 0 then 0 else -1) ∧
      (s.personTrips ⟨0, by omega⟩ : ℤ) = 2 * (((k - 1) / 2 : ℕ) : ℤ) + 1 := by
  by_cases h1 : k = 1
  · subst h1
    refine ⟨?_, ?_, ?_⟩
    · let p0 : Fin n := ⟨0, by omega⟩
      have hp0 : p0.val = 0 := rfl
      have hL : (canonicalState n 1).left \ {p0} = ∅ := by
        ext x
        simp only [canonicalState_def, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton, Finset.notMem_empty, Fin.ext_iff, hp0,
          iff_false, not_and]
        omega
      have hstep :
          BridgeStep 2 n (canonicalState n 1) ⟨(canonicalState n 1).left \ {p0}, .right⟩ {p0} :=
        .forward (fun x hx ↦ by
          rw [Finset.mem_singleton.mp hx]
          simp [hp0]) ⟨p0, by simp⟩ (by simp)
      have hterm :
          (⟨(canonicalState n 1).left \ {p0}, .right⟩ : BridgeState n) = terminalState n := by
        ext x
        · simp [hL, terminalState_def]
        · rfl
      exact .cons {p0} (hterm ▸ hstep) (.nil _)
    · simp [crossingTime_def]
    · simp
  · by_cases h2 : k = 2
    · subst h2
      exact ⟨baseScheduleTwo n (by omega),
        by norm_num [baseScheduleTwo_cost],
        by norm_num [baseScheduleTwo_person1Trips]⟩
    · by_cases h3 : k = 3
      · subst h3
        exact ⟨baseScheduleThree n (by omega),
          by norm_num [baseScheduleThree_cost],
          by norm_num [baseScheduleThree_person1Trips]⟩
      · have hk4 : 4 ≤ k := by omega
        rcases optScheduleTwo n (k - 2) (by omega) (by omega) with ⟨s', hc', hp'⟩
        refine ⟨(reduceTwoBlock n k hk4 hkn).append s', ?_, ?_⟩
        · rw [BridgeSchedule.cost_append, reduceTwoBlock_cost n k hk4 hkn]
          have hnot1' : k - 2 ≠ 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1')] at hc'
          have hmod : (k - 2) % 2 = k % 2 := by omega
          have hk_sub : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := Nat.cast_sub (by omega)
          rw [hmod, hk_sub] at hc'
          push_cast
          split_ifs at hc' ⊢ <;> nlinarith
        · rw [BridgeSchedule.personTrips_append, reduceTwoBlock_person1Trips n k hk4 hkn]
          have hdiv : (k - 2 - 1) / 2 + 1 = (k - 1) / 2 := by omega
          omega
termination_by k

/-- Closed-form optimal cost from `canonicalState n k` to `terminalState n` for all `2 ≤ k ≤ n`:
`4 * (optCost 2 n (canonicalState n k) (terminalState n) : ℤ) =
  k^2 + 12k - 20 + (if k % 2 = 0 then 0 else -1)`. -/
theorem optCost_two_canonicalState {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    4 * (optCost 2 n (canonicalState n k) (terminalState n) : ℤ) =
      (k : ℤ) ^ 2 + 12 * (k : ℤ) - 20 + if k % 2 = 0 then 0 else -1 := by
  obtain ⟨s, hs_cost, _⟩ := optScheduleTwo n k (by omega) hkn
  have hnot1 : k ≠ 1 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)] at hs_cost
  have hle : optCost 2 n (canonicalState n k) (terminalState n) ≤ s.cost := optCost_le s
  have hge : s.cost ≤ optCost 2 n (canonicalState n k) (terminalState n) := by
    apply le_optCost_of_forall ⟨s⟩
    intro s'
    have hpot := (pot2_schedule s').1
    rw [pot2Cost_terminal, add_zero] at hpot
    have hcanon := pot2Cost_canonicalState_eq hk2 hkn
    omega
  omega

/-- Exact integer formula for `T(n) = minCrossingTime 2 n` (`n ≥ 2`). -/
theorem minCrossingTime_two_eq {n : ℕ} (hn : 2 ≤ n) :
    4 * (minCrossingTime 2 n : ℤ) =
      (n : ℤ) ^ 2 + 12 * (n : ℤ) - 20 + if n % 2 = 0 then 0 else -1 := by
  have hinit : initialState n = canonicalState n n := by
    ext i
    · simp [initialState_def, canonicalState_def]
    · rfl
  rw [minCrossingTime_def, hinit]
  exact optCost_two_canonicalState hn le_rfl

/-- Order-2 recurrence `minCrossingTime 2 k = minCrossingTime 2 (k - 2) + k + 5` for all
`k ≥ 4`. -/
theorem minCrossingTime_two_recurrence {k : ℕ} (hk : 4 ≤ k) :
    minCrossingTime 2 k = minCrossingTime 2 (k - 2) + k + 5 := by
  have h1 := minCrossingTime_two_eq (n := k) (by omega)
  have h2 := minCrossingTime_two_eq (n := k - 2) (by omega)
  have hmod : (k - 2) % 2 = k % 2 := by omega
  have hsub : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := Nat.cast_sub (by omega)
  rw [hmod, hsub] at h2
  zify [show 2 ≤ k by omega]
  split_ifs at h1 h2 <;> nlinarith

/-- Floor closed form `(minCrossingTime 2 n : ℤ) = ⌊((n : ℝ) ^ 2 + 12 * n - 20) / 4⌋` for all
`n ≥ 2`. -/
theorem minCrossingTime_two_eq_floor {n : ℕ} (hn : 2 ≤ n) :
    (minCrossingTime 2 n : ℤ) = ⌊((n : ℝ) ^ 2 + 12 * n - 20) / 4⌋ := by
  have h := minCrossingTime_two_eq hn
  symm
  rw [Int.floor_eq_iff]
  split_ifs at h
  · have hz : 4 * (minCrossingTime 2 n : ℤ) = (n : ℤ) ^ 2 + 12 * (n : ℤ) - 20 := by omega
    have hreal : 4 * ((minCrossingTime 2 n : ℤ) : ℝ) = (n : ℝ) ^ 2 + 12 * n - 20 := by
      exact_mod_cast hz
    constructor <;> linarith
  · have hz : 4 * (minCrossingTime 2 n : ℤ) = (n : ℤ) ^ 2 + 12 * (n : ℤ) - 21 := by omega
    have hreal : 4 * ((minCrossingTime 2 n : ℤ) : ℝ) = (n : ℝ) ^ 2 + 12 * n - 21 := by
      exact_mod_cast hz
    constructor <;> linarith

/-- Real closed form `T(n) = n^2 / 4 + 3n - 5 + ((-1)^n - 1) / 8` for all `n ≥ 2`, derived from
`minCrossingTime_two_recurrence` and `oddEvenSeq_eq`. -/
theorem minCrossingTime_two_eq_real {n : ℕ} (hn : 2 ≤ n) :
    (minCrossingTime 2 n : ℝ) =
      (n : ℝ) ^ 2 / 4 + 3 * (n : ℝ) - 5 + ((-1 : ℝ) ^ n - 1) / 8 := by
  let a : ℕ → ℝ := fun m ↦ (minCrossingTime 2 (m + 2) : ℝ)
  let f : ℕ → ℝ := fun j ↦ (j : ℝ) ^ 2 + 8 * (j : ℝ) + 2
  let g : ℕ → ℝ := fun j ↦ (j : ℝ) ^ 2 + 9 * (j : ℝ) + 6
  have heven : ∀ j : ℕ, a (2 * j) = f j := by
    intro j
    induction j with
    | zero =>
      simp only [a, f, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_add]
      have h2 : minCrossingTime 2 2 = 2 := by
        have h := minCrossingTime_two_eq (n := 2) le_rfl
        norm_num at h
        omega
      rw [h2]
      norm_num
    | succ j ih =>
      have hrec := minCrossingTime_two_recurrence (k := 2 * (j + 1) + 2) (by omega)
      have hsub : 2 * (j + 1) + 2 - 2 = 2 * j + 2 := by omega
      rw [hsub] at hrec
      simp only [a]
      rw [hrec]
      push_cast
      have ih' : (minCrossingTime 2 (2 * j + 2) : ℝ) = (j : ℝ) ^ 2 + 8 * (j : ℝ) + 2 := ih
      rw [ih']
      simp only [f]
      push_cast
      ring
  have hodd : ∀ j : ℕ, a (2 * j + 1) = g j := by
    intro j
    induction j with
    | zero =>
      simp only [a, g, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_add]
      have h3 : minCrossingTime 2 3 = 6 := by
        have h := minCrossingTime_two_eq (n := 3) (by omega)
        norm_num at h
        omega
      rw [h3]
      norm_num
    | succ j ih =>
      have hrec := minCrossingTime_two_recurrence (k := 2 * (j + 1) + 3) (by omega)
      have hsub : 2 * (j + 1) + 3 - 2 = 2 * j + 3 := by omega
      rw [hsub] at hrec
      simp only [a]
      rw [hrec]
      push_cast
      have ih' : (minCrossingTime 2 (2 * j + 3) : ℝ) = (j : ℝ) ^ 2 + 9 * (j : ℝ) + 6 := ih
      rw [ih']
      simp only [g]
      push_cast
      ring
  have hoe := oddEvenSeq_eq f g a heven hodd (n - 2)
  have ha_eq : a (n - 2) = (minCrossingTime 2 n : ℝ) := by
    simp [a, Nat.sub_add_cancel hn]
  rw [ha_eq] at hoe
  rw [hoe]
  rcases Nat.even_or_odd (n - 2) with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hn_eq : n = 2 * j + 2 := by omega
    subst hn_eq
    have hdiv : (2 * j + 2 - 2) / 2 = j := by omega
    have hpow1 : (-1 : ℝ) ^ (2 * j + 2 - 2) = 1 := by
      have : 2 * j + 2 - 2 = 2 * j := by omega
      rw [this, pow_mul]
      norm_num
    have hpow2 : (-1 : ℝ) ^ (2 * j + 2) = 1 := by
      have : 2 * j + 2 = 2 * (j + 1) := by ring
      rw [this, pow_mul]
      norm_num
    rw [hdiv, hpow1, hpow2]
    simp only [f, g]
    push_cast
    ring
  · have hn_eq : n = 2 * j + 3 := by omega
    subst hn_eq
    have hdiv : (2 * j + 3 - 2 - 1) / 2 = j := by omega
    have hpow1 : (-1 : ℝ) ^ (2 * j + 3 - 2) = -1 := by
      have : 2 * j + 3 - 2 = 2 * j + 1 := by omega
      rw [this, pow_add, pow_mul]
      norm_num
    have hpow2 : (-1 : ℝ) ^ (2 * j + 3) = -1 := by
      have : 2 * j + 3 = 2 * (j + 1) + 1 := by ring
      rw [this, pow_add, pow_mul]
      norm_num
    rw [hdiv, hpow1, hpow2]
    simp only [f, g]
    push_cast
    ring

/-! ### Non-Uniqueness and Minimum Person-1 Crossings (`OEIS A109613`) -/

/-- Minimum number of crossings `a(n)` made by person 1 across all optimal capacity-`2` schedules
from `initialState n` to `terminalState n`. -/
noncomputable def minOptPerson1Trips (n : ℕ) : ℕ :=
  if h0 : 0 < n then
    sInf { t : ℕ | ∃ s : BridgeSchedule 2 n (initialState n) (terminalState n),
      s.cost = minCrossingTime 2 n ∧ s.personTrips ⟨0, h0⟩ = t }
  else 0

private lemma schedule_pos_cost_of_torch_ne {c n : ℕ} {u v : BridgeState n}
    (s : BridgeSchedule c n u v) (hne : u.torch ≠ v.torch) : 0 < s.cost := by
  cases s with
  | nil => exact absurd rfl hne
  | cons A h rest =>
    obtain ⟨x, hx⟩ := h.nonempty
    have hpos := lt_of_lt_of_le (crossingTime_pos x) (crossingTime_le_moveCost hx)
    simp only [BridgeSchedule.cost_cons]
    omega

private def castStartSchedule {c n : ℕ} {u u' v : BridgeState n} (h : u = u')
    (s : BridgeSchedule c n u' v) : BridgeSchedule c n u v :=
  h ▸ s

private lemma castStartSchedule_cost {c n : ℕ} {u u' v : BridgeState n} (h : u = u')
    (s : BridgeSchedule c n u' v) : (castStartSchedule h s).cost = s.cost := by
  subst h
  rfl

private lemma castStartSchedule_personTrips {c n : ℕ} {u u' v : BridgeState n} (h : u = u')
    (p : Fin n) (s : BridgeSchedule c n u' v) :
    (castStartSchedule h s).personTrips p = s.personTrips p := by
  subst h
  rfl

private lemma pot2Lex_initial (n : ℕ) :
    pot2Lex (initialState n) = pot2Lex (canonicalState n n) := by
  have hinit : initialState n = canonicalState n n := by
    ext i
    · simp [initialState_def, canonicalState_def]
    · rfl
  rw [hinit]

/-- Base value `T(1) = minCrossingTime 2 1 = 1`. -/
theorem minCrossingTime_two_one : minCrossingTime 2 1 = 1 := by
  have hinit : initialState 1 = canonicalState 1 1 := by
    ext i
    · simp [initialState_def, canonicalState_def]
    · rfl
  obtain ⟨s, hs_cost, _⟩ := optScheduleTwo 1 1 le_rfl le_rfl
  rw [minCrossingTime_def]
  apply le_antisymm
  · have h1 := optCost_le (castStartSchedule hinit s)
    rw [castStartSchedule_cost] at h1
    norm_num at hs_cost
    omega
  · apply le_optCost_of_forall ⟨castStartSchedule hinit s⟩
    intro s'
    exact schedule_pos_cost_of_torch_ne s' (by simp [initialState_def, terminalState_def])

/-- For all `n ≥ 1`, the minimum number of crossings `a(n)` made by person 1 in an optimal
capacity-`2` schedule is `2 * ((n - 1) / 2) + 1` (OEIS `A109613`: `1, 1, 3, 3, 5, 5, ...`). -/
theorem minOptPerson1Trips_eq {n : ℕ} (hn : 1 ≤ n) :
    minOptPerson1Trips n = 2 * ((n - 1) / 2) + 1 := by
  have h0 : 0 < n := by omega
  simp only [minOptPerson1Trips, h0, ↓reduceDIte]
  have hinit : initialState n = canonicalState n n := by
    ext i
    · simp [initialState_def, canonicalState_def]
    · rfl
  obtain ⟨s, hs_cost, hs_p1⟩ := optScheduleTwo n n hn le_rfl
  have hs_opt : s.cost = minCrossingTime 2 n := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · norm_num at hs_cost
      rw [minCrossingTime_two_one]
      omega
    · have ht := minCrossingTime_two_eq hn2
      rw [ite_eq_right_iff.mpr (fun _ ↦ by omega)] at hs_cost
      omega
  let hs_init : BridgeSchedule 2 n (initialState n) (terminalState n) :=
    castStartSchedule hinit s
  have hcost_eq : hs_init.cost = minCrossingTime 2 n := by
    rw [castStartSchedule_cost, hs_opt]
  have hp1_eq : hs_init.personTrips ⟨0, h0⟩ = 2 * ((n - 1) / 2) + 1 := by
    have : (hs_init.personTrips ⟨0, h0⟩ : ℤ) = 2 * (((n - 1) / 2 : ℕ) : ℤ) + 1 := by
      rw [castStartSchedule_personTrips, hs_p1]
    omega
  apply le_antisymm
  · exact Nat.sInf_le ⟨hs_init, hcost_eq, hp1_eq⟩
  · refine le_csInf ⟨hs_init.personTrips ⟨0, h0⟩, hs_init, hcost_eq, rfl⟩ ?_
    rintro t ⟨s', hs'_cost, ht_eq⟩
    have hpot : pot2Lex (initialState n) ≤
        4 * (s'.cost : ℤ) + (s'.personTrips ⟨0, h0⟩ : ℤ) + pot2Lex (terminalState n) := by
      simpa [h0] using (pot2_schedule s').2
    rw [ht_eq, pot2Lex_terminal, add_zero, pot2Lex_initial,
      pot2Lex_canonicalState_eq hn le_rfl] at hpot
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [hs'_cost, minCrossingTime_two_one] at hpot
      norm_num at hpot
      omega
    · have ht := minCrossingTime_two_eq hn2
      rw [ite_eq_right_iff.mpr (fun _ ↦ by omega)] at hpot
      omega

/-- Explicit naive shuttle schedule for `n = 4` (`{1,2}→R, {1}→L, {1,3}→R, {1}→L, {1,4}→R`):
attains optimal cost `2 + 1 + 3 + 1 + 4 = 11 = T(4)` while person 1 makes `5` trips
(`> a(4) = 3`). -/
def fig2NaiveSchedule : BridgeSchedule 2 4 (initialState 4) (terminalState 4) :=
  let p0 : Fin 4 := ⟨0, by omega⟩
  let p1 : Fin 4 := ⟨1, by omega⟩
  let p2 : Fin 4 := ⟨2, by omega⟩
  let p3 : Fin 4 := ⟨3, by omega⟩
  let L0 := (initialState 4).left
  let A1 : Finset (Fin 4) := {p0, p1}
  let L1 := L0 \ A1
  let A2 : Finset (Fin 4) := {p0}
  let L2 := L1 ∪ A2
  let A3 : Finset (Fin 4) := {p0, p2}
  let L3 := L2 \ A3
  let A4 : Finset (Fin 4) := {p0}
  let L4 := L3 ∪ A4
  let A5 : Finset (Fin 4) := {p0, p3}
  have h1 : BridgeStep 2 4 ⟨L0, .left⟩ ⟨L1, .right⟩ A1 :=
    .forward (Finset.subset_univ A1) ⟨p0, by simp [A1]⟩
      (le_trans (Finset.card_insert_le _ _) (by simp))
  have h2 : BridgeStep 2 4 ⟨L1, .right⟩ ⟨L2, .left⟩ A2 :=
    .backward (by decide) ⟨p0, by simp [A2]⟩ (by simp [A2])
  have h3 : BridgeStep 2 4 ⟨L2, .left⟩ ⟨L3, .right⟩ A3 :=
    .forward (by decide) ⟨p0, by simp [A3]⟩ (le_trans (Finset.card_insert_le _ _) (by simp))
  have h4 : BridgeStep 2 4 ⟨L3, .right⟩ ⟨L4, .left⟩ A4 :=
    .backward (by decide) ⟨p0, by simp [A4]⟩ (by simp [A4])
  have h5 : BridgeStep 2 4 ⟨L4, .left⟩ ⟨L4 \ A5, .right⟩ A5 :=
    .forward (by decide) ⟨p0, by simp [A5]⟩ (le_trans (Finset.card_insert_le _ _) (by simp))
  have hterm : (⟨L4 \ A5, .right⟩ : BridgeState 4) = terminalState 4 := by decide
  have hinit : (initialState 4 : BridgeState 4) = ⟨L0, .left⟩ := rfl
  hinit ▸ (.cons A1 h1 (.cons A2 h2 (.cons A3 h3 (.cons A4 h4 (.cons A5 (hterm ▸ h5) (.nil _))))))

/-- Non-uniqueness of optimal schedules at `c = 2, n = 4`: `fig2NaiveSchedule` achieves optimal
cost `11 = minCrossingTime 2 4` with `5` crossings by person 1, whereas `minOptPerson1Trips 4 = 3`
and `2 + 1 + 3 + 1 + 4 = 2 + 1 + 4 + 2 + 2`. -/
theorem fig2_nonuniqueness_n4 :
    fig2NaiveSchedule.cost = 11 ∧
    minCrossingTime 2 4 = 11 ∧
    fig2NaiveSchedule.personTrips (0 : Fin 4) = 5 ∧
    minOptPerson1Trips 4 = 3 ∧
    2 + 1 + 3 + 1 + 4 = 2 + 1 + 4 + 2 + 2 := by
  refine ⟨by decide, ?_, by decide, ?_, rfl⟩
  · have h := minCrossingTime_two_eq (n := 4) (by omega)
    norm_num at h
    omega
  · rw [minOptPerson1Trips_eq (by omega)]

/-- Benchmark values `T(5) = 16, a(5) = 5` and `T(8) = 35, a(8) = 7` for capacity `c = 2`. -/
theorem fig3_fig4_benchmarks :
    minCrossingTime 2 5 = 16 ∧ minOptPerson1Trips 5 = 5 ∧
    minCrossingTime 2 8 = 35 ∧ minOptPerson1Trips 8 = 7 := by
  have h5 := minCrossingTime_two_eq (n := 5) (by omega)
  have h8 := minCrossingTime_two_eq (n := 8) (by omega)
  norm_num at h5 h8
  exact ⟨by omega, by rw [minOptPerson1Trips_eq (by omega)],
         by omega, by rw [minOptPerson1Trips_eq (by omega)]⟩

end Papers.arxiv_2608_05190
