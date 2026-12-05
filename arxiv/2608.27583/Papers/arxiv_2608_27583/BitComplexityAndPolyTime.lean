module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Alejandro B.
   Galván, Michaela A. Polley, David Shuster, "Enumerating separable derangements",
   arXiv:2608.27583, https://arxiv.org/abs/2608.27583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27583.Defs
public import PaperLib.Combinatorics.Analytic.LargeSchroder
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Computability.Encoding

import Papers.arxiv_2608_27583.DecompositionAndSystem
import Papers.arxiv_2608_27583.PolyTimeDP
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Size

/-!
# Bit Complexity and Polynomial-Time Computability for Separable Derangements

Formalization of polynomial-time computability and `O(n^3 M(n))` bit-operation complexity for
computing separable derangement counts `b_n`, proved under standard Lean axioms:

- **Bit-length upper bounds**: `sepCount i ≤ 6 ^ i` (`sepCount_le_six_pow`),
  `sepCount i < 2 ^ (3 * i)` (`sepCount_lt_two_pow_three_mul`), and `(·).size ≤ 3 * n` bounds
  for `s_i, s^+_i, s^-_i, a_{i,k}, a^+_{i,k}, a^-_{i,k}, b_i` when `i ≤ n`.
- **Constructive DP evaluator & exactness**: row-by-row finite-table dynamic program (`dpStep`,
  `dpTable`, `dpSepDerCount`) matching `sepCount`, `sepDiagCount`, and `sepDerCount`, plus the
  3-line support vanishing lemmas and exact small values `b_0..b_6 = 0, 0, 1, 2, 7, 30, 124`.
- **Bit-operation complexity `O(n^3 M(n))`**: 3-limb multiplication splitting (`mul3LimbSplit`,
  `mul3LimbCost`), DP bit-operation counter (`dpTableBitOps`), `O(n^3 M(n))` upper bound for
  every monotone `M` with `∀ b, b ≤ M b` (`dpTableBitOps_isBigO`), and concrete schoolbook
  instantiation `O(n^5)` (`dpTableBitOps_schoolbook_isBigO`).
- **Polynomial-time computability of `b_n`**: explicit multi-stack Turing machine witness
  `sepDerCount_computableInPolyTime : Computability.ComputableInPolyTime
  Computability.unaryEncodeNat Computability.encodeNat sepDerCount` using
  `Computability.ComputableInPolyTime.iterate_unary` over fixed-width `(3n+4)`-bit DP tables.

## Source correspondence

Formalization of `paper_draft_2.tex` (`arXiv:2608.27583`),
Introduction Theorem and Section 5.1 (`\label{sec:recurrences}`, `\eqref{recurrences}`):
- Introduction Theorem (lines 64–67): `sepDerCount_computableInPolyTime`.
- Initial values (lines 71–74): `sepDerCount_values_small`.
- Section 5.1 Theorem and 3-limb multiplication proof (lines 451–473):
  `sepCount_lt_two_pow_three_mul`, `sepDiagCount_size_le`, `mul3LimbSplit`, `dpTableBitOps_le`,
  `dpTableBitOps_isBigO`, `dpTableBitOps_schoolbook_isBigO`.
- Constructive DP and 3-line support vanishing (lines 482–488): `DPRow`, `dpStep`, `dpTable`,
  `dpTable_counts_eq`, `dpTable_diag_eq`, `dpSepDerCount_eq_sepDerCount`,
  `sumSepDiagCount_shift_eq_zero`, `sepDiagCount_shift_eq_zero`, `skewSepDiagCount_rec_diamond`.
-/

public section

namespace Papers.arxiv_2608_27583

open Asymptotics Filter

/-! ### Bit-length upper bounds and Schröder monotonicity -/

section BitLengthBounds

/-- Exponential upper bound `s_i ≤ 6 ^ i` for all `i : ℕ`. -/
theorem sepCount_le_six_pow (i : ℕ) : sepCount i ≤ 6 ^ i := by
  rcases i with _ | i
  · simp
  · rw [sepCount_succ_eq_largeSchroder]
    exact (Nat.largeSchroder_le_six_pow i).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ i))

/-- Strict binary bit-width bound `s_i < 2 ^ (3 * i)` for all `i : ℕ`. -/
theorem sepCount_lt_two_pow_three_mul (i : ℕ) : sepCount i < 2 ^ (3 * i) := by
  rcases i with _ | i
  · simp
  · have h6 : sepCount (i + 1) ≤ 6 ^ (i + 1) := sepCount_le_six_pow (i + 1)
    have hlt : 6 ^ (i + 1) < 8 ^ (i + 1) :=
      Nat.pow_lt_pow_left (by decide) (Nat.succ_ne_zero i)
    have h8 : 8 ^ (i + 1) = 2 ^ (3 * (i + 1)) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
    omega

/-- `s^+_i ≤ s_i` for all `i : ℕ`. -/
theorem sumSepCount_le_sepCount (i : ℕ) : sumSepCount i ≤ sepCount i := by
  rcases lt_or_ge i 2 with hi | hi
  · have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl <;> simp
  · rw [sepCount_eq_add hi]
    exact Nat.le_add_right _ _

/-- `s^-_i ≤ s_i` for all `i : ℕ`. -/
theorem skewSepCount_le_sepCount (i : ℕ) : skewSepCount i ≤ sepCount i := by
  rw [← sumSepCount_eq_skewSepCount]
  exact sumSepCount_le_sepCount i

/-- Monotonicity of `sepCount`. -/
theorem sepCount_mono : Monotone sepCount := by
  have hL : ∀ m, Nat.largeSchroder m ≤ Nat.largeSchroder (m + 1) := fun m ↦ by
    have h2 := Nat.two_mul_largeSchroder_le_succ m
    omega
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rcases m with _ | m
  · simp
  · rw [sepCount_succ_eq_largeSchroder, sepCount_succ_eq_largeSchroder]
    exact hL m

/-- Convolution bound `∑_{i=1}^{r-1} s_i s_{r-i} ≤ s_r` for `r ≥ 2`. -/
theorem sum_sepCount_mul_le {r : ℕ} (hr : 2 ≤ r) :
    ∑ i ∈ Finset.Ico 1 r, sepCount i * sepCount (r - i) ≤ sepCount r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show m + 2 = (m + 1) + 1 by omega, sepCount_succ_eq_largeSchroder, Nat.largeSchroder_succ]
  have hsum : ∑ i ∈ Finset.Ico 1 (m + 2), sepCount i * sepCount (m + 2 - i) =
      ∑ j ≤ m, Nat.largeSchroder j * Nat.largeSchroder (m - j) := by
    refine Finset.sum_bij (fun i _ ↦ i - 1) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_Ico] at hi
      rw [Finset.mem_Iic]
      omega
    · rw [Finset.mem_Ico] at hi₁ hi₂
      omega
    · rw [Finset.mem_Iic] at hj
      refine ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hi
      have h1 : sepCount i = Nat.largeSchroder (i - 1) := sepCount_eq_largeSchroder_pred hi.1
      have h2 : sepCount (m + 2 - i) = Nat.largeSchroder (m - (i - 1)) := by
        rw [sepCount_eq_largeSchroder_pred (by omega), show m + 2 - i - 1 = m - (i - 1) by omega]
      rw [h1, h2]
  rw [hsum]
  exact Nat.le_add_left _ _

/-- Bit-length bound `(s_i).size ≤ 3 * n` for `i ≤ n`. -/
theorem sepCount_size_le {i n : ℕ} (hi : i ≤ n) : (sepCount i).size ≤ 3 * n :=
  Nat.size_le.mpr ((sepCount_lt_two_pow_three_mul i).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Bit-length bound `(s^+_i).size ≤ 3 * n` for `i ≤ n`. -/
theorem sumSepCount_size_le {i n : ℕ} (hi : i ≤ n) : (sumSepCount i).size ≤ 3 * n :=
  (Nat.size_le_size (sumSepCount_le_sepCount i)).trans (sepCount_size_le hi)

/-- Bit-length bound `(s^-_i).size ≤ 3 * n` for `i ≤ n`. -/
theorem skewSepCount_size_le {i n : ℕ} (hi : i ≤ n) : (skewSepCount i).size ≤ 3 * n :=
  (Nat.size_le_size (skewSepCount_le_sepCount i)).trans (sepCount_size_le hi)

/-- Bit-length bound `(a_{i,k}).size ≤ 3 * n` for `i ≤ n`. -/
theorem sepDiagCount_size_le {i n : ℕ} (hi : i ≤ n) (k : ℤ) :
    (sepDiagCount i k).size ≤ 3 * n :=
  (Nat.size_le_size (sepDiagCount_le_sepCount i k)).trans (sepCount_size_le hi)

/-- Bit-length bound `(a^+_{i,k}).size ≤ 3 * n` for `i ≤ n`. -/
theorem sumSepDiagCount_size_le {i n : ℕ} (hi : i ≤ n) (k : ℤ) :
    (sumSepDiagCount i k).size ≤ 3 * n :=
  (Nat.size_le_size ((sumSepDiagCount_le_sumSepCount i k).trans
    (sumSepCount_le_sepCount i))).trans (sepCount_size_le hi)

/-- Bit-length bound `(a^-_{i,k}).size ≤ 3 * n` for `i ≤ n`. -/
theorem skewSepDiagCount_size_le {i n : ℕ} (hi : i ≤ n) (k : ℤ) :
    (skewSepDiagCount i k).size ≤ 3 * n :=
  (Nat.size_le_size ((skewSepDiagCount_le_skewSepCount i k).trans
    (skewSepCount_le_sepCount i))).trans (sepCount_size_le hi)

/-- Bit-length bound `(b_i).size ≤ 3 * n` for `i ≤ n`. -/
theorem sepDerCount_size_le {i n : ℕ} (hi : i ≤ n) : (sepDerCount i).size ≤ 3 * n :=
  (Nat.size_le_size (sepDerCount_le_sepCount i)).trans (sepCount_size_le hi)

end BitLengthBounds

/-! ### Constructive DP evaluator, exactness, and support vanishing -/

section ConstructiveDP

/-- One row of the DP table at size index `i`, storing `s_i, s^+_i, s^-_i` and the occupied
diagonal counts `a_{i,k}, a^+_{i,k}, a^-_{i,k}` for `|k| < i` at offset `k + i - 1`. -/
structure DPRow where
  /-- Total separable permutations `s_i`. -/
  s : ℕ
  /-- Sum-decomposable separable permutations `s^+_i`. -/
  sPlus : ℕ
  /-- Skew-sum-decomposable separable permutations `s^-_i`. -/
  sMinus : ℕ
  /-- Diagonal counts `a_{i,k}` for `-(i - 1) ≤ k ≤ i - 1`. -/
  diagA : List ℕ
  /-- Sum-decomposable diagonal counts `a^+_{i,k}` for `-(i - 1) ≤ k ≤ i - 1`. -/
  diagAPlus : List ℕ
  /-- Skew-sum-decomposable diagonal counts `a^-_{i,k}` for `-(i - 1) ≤ k ≤ i - 1`. -/
  diagAMinus : List ℕ
  deriving Inhabited, DecidableEq

/-- Lookup `a_{i,k}` from a DP row, returning `0` whenever `|k| ≥ i`. -/
def DPRow.getA (row : DPRow) (i : ℕ) (k : ℤ) : ℕ :=
  if |k| < (i : ℤ) then row.diagA.getD (k + (i : ℤ) - 1).toNat 0 else 0

/-- Lookup `a^+_{i,k}` from a DP row, returning `0` whenever `|k| ≥ i`. -/
def DPRow.getAPlus (row : DPRow) (i : ℕ) (k : ℤ) : ℕ :=
  if |k| < (i : ℤ) then row.diagAPlus.getD (k + (i : ℤ) - 1).toNat 0 else 0

/-- Lookup `a^-_{i,k}` from a DP row, returning `0` whenever `|k| ≥ i`. -/
def DPRow.getAMinus (row : DPRow) (i : ℕ) (k : ℤ) : ℕ :=
  if |k| < (i : ℤ) then row.diagAMinus.getD (k + (i : ℤ) - 1).toNat 0 else 0

theorem DPRow.getA_def (row : DPRow) (i : ℕ) (k : ℤ) :
    row.getA i k = if |k| < (i : ℤ) then row.diagA.getD (k + (i : ℤ) - 1).toNat 0 else 0 := by
  rfl

theorem DPRow.getAPlus_def (row : DPRow) (i : ℕ) (k : ℤ) :
    row.getAPlus i k =
      if |k| < (i : ℤ) then row.diagAPlus.getD (k + (i : ℤ) - 1).toNat 0 else 0 := by
  rfl

theorem DPRow.getAMinus_def (row : DPRow) (i : ℕ) (k : ℤ) :
    row.getAMinus i k =
      if |k| < (i : ℤ) then row.diagAMinus.getD (k + (i : ℤ) - 1).toNat 0 else 0 := by
  rfl

/-- One constructive DP row step computing row `i = prev.length` from rows `0 .. i - 1` via the
occupied-diagonal recurrences. -/
def dpStep (prev : List DPRow) : DPRow :=
  let i := prev.length
  if i = 0 then ⟨0, 0, 0, [], [], []⟩
  else if i = 1 then ⟨1, 0, 0, [1], [0], [0]⟩
  else
    let sPlus := ∑ j ∈ Finset.Ico 1 i,
      ((if j = 1 then 1 else 0) + (prev.getD j default).sMinus) * (prev.getD (i - j) default).s
    let sMinus := ∑ j ∈ Finset.Ico 1 i,
      ((if j = 1 then 1 else 0) + (prev.getD j default).sPlus) * (prev.getD (i - j) default).s
    let s := sPlus + sMinus
    let diagAPlus := (List.range (2 * i - 1)).map fun idx : ℕ ↦
      let k : ℤ := (idx : ℤ) + 1 - (i : ℤ)
      ∑ j ∈ Finset.Ico 1 i,
        (((if j = 1 ∧ k = 0 then 1 else 0) + (prev.getD j default).getAMinus j k) *
            ((prev.getD (i - j) default).s - (prev.getD (i - j) default).getA (i - j) k) +
          ((if j = 1 then 1 else 0) + (prev.getD j default).sMinus) *
            (prev.getD (i - j) default).getA (i - j) k)
    let diagAMinus := (List.range (2 * i - 1)).map fun idx : ℕ ↦
      let k : ℤ := (idx : ℤ) + 1 - (i : ℤ)
      ∑ j ∈ Finset.Ico 1 i,
        (((if j = 1 ∧ k + (i : ℤ) - (j : ℤ) = 0 then 1 else 0) +
            (prev.getD j default).getAPlus j (k + (i : ℤ) - (j : ℤ))) *
            (prev.getD (i - j) default).s +
          ((if j = 1 then 1 else 0) + (prev.getD j default).sPlus) *
            (prev.getD (i - j) default).getA (i - j) (k - (j : ℤ)))
    let diagA := List.zipWith (· + ·) diagAPlus diagAMinus
    ⟨s, sPlus, sMinus, diagA, diagAPlus, diagAMinus⟩

theorem dpStep_def (prev : List DPRow) :
    dpStep prev =
      let i := prev.length
      if i = 0 then ⟨0, 0, 0, [], [], []⟩
      else if i = 1 then ⟨1, 0, 0, [1], [0], [0]⟩
      else
        let sPlus := ∑ j ∈ Finset.Ico 1 i,
          ((if j = 1 then 1 else 0) + (prev.getD j default).sMinus) *
            (prev.getD (i - j) default).s
        let sMinus := ∑ j ∈ Finset.Ico 1 i,
          ((if j = 1 then 1 else 0) + (prev.getD j default).sPlus) *
            (prev.getD (i - j) default).s
        let s := sPlus + sMinus
        let diagAPlus := (List.range (2 * i - 1)).map fun idx : ℕ ↦
          let k : ℤ := (idx : ℤ) + 1 - (i : ℤ)
          ∑ j ∈ Finset.Ico 1 i,
            (((if j = 1 ∧ k = 0 then 1 else 0) + (prev.getD j default).getAMinus j k) *
                ((prev.getD (i - j) default).s - (prev.getD (i - j) default).getA (i - j) k) +
              ((if j = 1 then 1 else 0) + (prev.getD j default).sMinus) *
                (prev.getD (i - j) default).getA (i - j) k)
        let diagAMinus := (List.range (2 * i - 1)).map fun idx : ℕ ↦
          let k : ℤ := (idx : ℤ) + 1 - (i : ℤ)
          ∑ j ∈ Finset.Ico 1 i,
            (((if j = 1 ∧ k + (i : ℤ) - (j : ℤ) = 0 then 1 else 0) +
                (prev.getD j default).getAPlus j (k + (i : ℤ) - (j : ℤ))) *
                (prev.getD (i - j) default).s +
              ((if j = 1 then 1 else 0) + (prev.getD j default).sPlus) *
                (prev.getD (i - j) default).getA (i - j) (k - (j : ℤ)))
        let diagA := List.zipWith (· + ·) diagAPlus diagAMinus
        ⟨s, sPlus, sMinus, diagA, diagAPlus, diagAMinus⟩ := by
  rfl

/-- Constructive DP table computing rows `0 .. n`. -/
def dpTable : ℕ → List DPRow
  | 0 => [dpStep []]
  | n + 1 =>
    let t := dpTable n
    t ++ [dpStep t]

@[simp] theorem dpTable_zero : dpTable 0 = [dpStep []] := by rfl

@[simp] theorem dpTable_succ (n : ℕ) :
    dpTable (n + 1) = dpTable n ++ [dpStep (dpTable n)] := by rfl

/-- DP evaluation of `b_n = s_n - a_{n,0}`. -/
def dpSepDerCount (n : ℕ) : ℕ :=
  let row := (dpTable n).getD n default
  row.s - row.getA n 0

theorem dpSepDerCount_def (n : ℕ) :
    dpSepDerCount n =
      let row := (dpTable n).getD n default
      row.s - row.getA n 0 := by
  rfl

@[simp] theorem length_dpTable (n : ℕ) : (dpTable n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dpTable_succ, ih]

/-- Prefix invariance of `dpTable`: row `i ≤ n` in `dpTable n` coincides with row `i` in
`dpTable i`. -/
theorem dpTable_getD_of_le {i n : ℕ} (hi : i ≤ n) :
    (dpTable n).getD i default = (dpTable i).getD i default := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have hil : i < (dpTable n).length := by rw [length_dpTable]; omega
      rw [dpTable_succ, List.getD_eq_getElem?_getD, List.getElem?_append_left hil,
        ← List.getD_eq_getElem?_getD]
      exact ih (by omega)

private lemma list_getD_map_range {α : Type*} (d : α) (m : ℕ) (f : ℕ → α) {idx : ℕ}
    (hidx : idx < m) : ((List.range m).map f).getD idx d = f idx := by
  have hlen : idx < ((List.range m).map f).length := by simp [hidx]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_map, List.getElem_range]

private lemma list_getD_zipWith_add (a b : List ℕ) {idx : ℕ} (ha : idx < a.length)
    (hb : idx < b.length) :
    (List.zipWith (· + ·) a b).getD idx 0 = a.getD idx 0 + b.getD idx 0 := by
  have hlen : idx < (List.zipWith (· + ·) a b).length := by simp [ha, hb]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_zipWith, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some, Option.getD_some]

private def DPRowMatches (i : ℕ) (row : DPRow) : Prop :=
  row.s = sepCount i ∧ row.sPlus = sumSepCount i ∧ row.sMinus = skewSepCount i ∧
    (∀ k : ℤ, row.getA i k = sepDiagCount i k ∧
      row.getAPlus i k = sumSepDiagCount i k ∧
      row.getAMinus i k = skewSepDiagCount i k)

private lemma dpStep_matches_of_lt (prev : List DPRow)
    (hprev : ∀ j < prev.length, DPRowMatches j (prev.getD j default)) :
    DPRowMatches prev.length (dpStep prev) := by
  set i := prev.length
  rcases lt_or_ge i 2 with hi2 | hi_ge2
  · have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with hi0 | hi1
    · have hstep : dpStep prev = ⟨0, 0, 0, [], [], []⟩ := by
        rw [dpStep_def]; dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h)]
      rw [hstep, hi0]
      refine ⟨by simp, by simp, by simp, fun k ↦ ?_⟩
      simp [DPRow.getA_def, DPRow.getAPlus_def, DPRow.getAMinus_def]
    · have hstep : dpStep prev = ⟨1, 0, 0, [1], [0], [0]⟩ := by
        rw [dpStep_def]; dsimp only
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
          ite_eq_left_iff.mpr (fun h1 ↦ absurd hi1 h1)]
      rw [hstep, hi1]
      refine ⟨by simp, by simp, by simp, fun k ↦ ?_⟩
      simp only [DPRow.getA_def, DPRow.getAPlus_def, DPRow.getAMinus_def, Nat.cast_one,
        sepDiagCount_one, sumSepDiagCount_one, skewSepDiagCount_one]
      by_cases hk : k = 0
      · subst hk; simp
      · have hge : ¬ |k| < (1 : ℤ) := by
          rcases lt_or_ge k 0 with hk0 | hk0
          · rw [abs_of_neg hk0]; omega
          · rw [abs_of_nonneg hk0]; omega
        simp [hk, hge]
  · have hi0 : i ≠ 0 := by omega
    have hi1 : i ≠ 1 := by omega
    have hsP_eq :
        (∑ j ∈ Finset.Ico 1 i,
          ((if j = 1 then 1 else 0) + (prev.getD j default).sMinus) *
            (prev.getD (i - j) default).s) = sumSepCount i := by
      rw [sumSepCount_rec hi_ge2]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      rw [(hprev j hj.2).2.2.1, (hprev (i - j) (by omega)).1]
    have hsM_eq :
        (∑ j ∈ Finset.Ico 1 i,
          ((if j = 1 then 1 else 0) + (prev.getD j default).sPlus) *
            (prev.getD (i - j) default).s) = skewSepCount i := by
      rw [skewSepCount_rec hi_ge2]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      rw [(hprev j hj.2).2.1, (hprev (i - j) (by omega)).1]
    have hs_eq :
        (∑ j ∈ Finset.Ico 1 i,
          ((if j = 1 then 1 else 0) + (prev.getD j default).sMinus) *
            (prev.getD (i - j) default).s) +
        (∑ j ∈ Finset.Ico 1 i,
          ((if j = 1 then 1 else 0) + (prev.getD j default).sPlus) *
            (prev.getD (i - j) default).s) = sepCount i := by
      rw [hsP_eq, hsM_eq, ← sepCount_rec hi_ge2]
    have haP_eq : ∀ k : ℤ, |k| < (i : ℤ) →
        (∑ j ∈ Finset.Ico 1 i,
          (((if j = 1 ∧ k = 0 then 1 else 0) + (prev.getD j default).getAMinus j k) *
              ((prev.getD (i - j) default).s - (prev.getD (i - j) default).getA (i - j) k) +
            ((if j = 1 then 1 else 0) + (prev.getD j default).sMinus) *
              (prev.getD (i - j) default).getA (i - j) k)) = sumSepDiagCount i k := by
      intro k _
      rw [sumSepDiagCount_rec hi_ge2 k]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hj_m := hprev j hj.2
      have hij_m := hprev (i - j) (by omega)
      rw [hj_m.2.2.2 k |>.2.2, hij_m.1, hij_m.2.2.2 k |>.1, hj_m.2.2.1]
    have haM_eq : ∀ k : ℤ, |k| < (i : ℤ) →
        (∑ j ∈ Finset.Ico 1 i,
          (((if j = 1 ∧ k + (i : ℤ) - (j : ℤ) = 0 then 1 else 0) +
              (prev.getD j default).getAPlus j (k + (i : ℤ) - (j : ℤ))) *
              (prev.getD (i - j) default).s +
            ((if j = 1 then 1 else 0) + (prev.getD j default).sPlus) *
              (prev.getD (i - j) default).getA (i - j) (k - (j : ℤ)))) =
          skewSepDiagCount i k := by
      intro k _
      rw [skewSepDiagCount_rec hi_ge2 k]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hj_m := hprev j hj.2
      have hij_m := hprev (i - j) (by omega)
      rw [hj_m.2.2.2 (k + (i : ℤ) - (j : ℤ)) |>.2.1, hij_m.1, hj_m.2.1,
        hij_m.2.2.2 (k - (j : ℤ)) |>.1]
    let sPlus := ∑ j ∈ Finset.Ico 1 i,
      ((if j = 1 then 1 else 0) + (prev.getD j default).sMinus) *
        (prev.getD (i - j) default).s
    let sMinus := ∑ j ∈ Finset.Ico 1 i,
      ((if j = 1 then 1 else 0) + (prev.getD j default).sPlus) *
        (prev.getD (i - j) default).s
    let s := sPlus + sMinus
    let diagAPlus := (List.range (2 * i - 1)).map fun idx : ℕ ↦
      let k : ℤ := (idx : ℤ) + 1 - (i : ℤ)
      ∑ j ∈ Finset.Ico 1 i,
        (((if j = 1 ∧ k = 0 then 1 else 0) + (prev.getD j default).getAMinus j k) *
            ((prev.getD (i - j) default).s - (prev.getD (i - j) default).getA (i - j) k) +
          ((if j = 1 then 1 else 0) + (prev.getD j default).sMinus) *
            (prev.getD (i - j) default).getA (i - j) k)
    let diagAMinus := (List.range (2 * i - 1)).map fun idx : ℕ ↦
      let k : ℤ := (idx : ℤ) + 1 - (i : ℤ)
      ∑ j ∈ Finset.Ico 1 i,
        (((if j = 1 ∧ k + (i : ℤ) - (j : ℤ) = 0 then 1 else 0) +
            (prev.getD j default).getAPlus j (k + (i : ℤ) - (j : ℤ))) *
            (prev.getD (i - j) default).s +
          ((if j = 1 then 1 else 0) + (prev.getD j default).sPlus) *
            (prev.getD (i - j) default).getA (i - j) (k - (j : ℤ)))
    let row : DPRow :=
      ⟨s, sPlus, sMinus, List.zipWith (· + ·) diagAPlus diagAMinus, diagAPlus, diagAMinus⟩
    have hstep_eq : dpStep prev = row := by
      rw [dpStep_def]; dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi1)]
    rw [hstep_eq]
    refine ⟨hs_eq, hsP_eq, hsM_eq, fun k ↦ ?_⟩
    by_cases hk : |k| < (i : ℤ)
    · have hidx : (k + (i : ℤ) - 1).toNat < 2 * i - 1 := by
        rcases abs_lt.mp hk with ⟨h1, h2⟩; omega
      have hback : ((k + (i : ℤ) - 1).toNat : ℤ) + 1 - (i : ℤ) = k := by
        rcases abs_lt.mp hk with ⟨h1, h2⟩; omega
      have hlen : ∀ (f : ℕ → ℕ),
          (k + (i : ℤ) - 1).toNat < ((List.range (2 * i - 1)).map f).length := by
        intro f; simpa using hidx
      have hAPlus : row.getAPlus i k = sumSepDiagCount i k := by
        rw [DPRow.getAPlus_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
        dsimp only [row, diagAPlus]
        rw [list_getD_map_range 0 (2 * i - 1) _ hidx]
        rw [hback]
        exact haP_eq k hk
      have hAMinus : row.getAMinus i k = skewSepDiagCount i k := by
        rw [DPRow.getAMinus_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
        dsimp only [row, diagAMinus]
        rw [list_getD_map_range 0 (2 * i - 1) _ hidx]
        rw [hback]
        exact haM_eq k hk
      have hA : row.getA i k = sepDiagCount i k := by
        rw [DPRow.getA_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
        dsimp only [row, diagAPlus, diagAMinus]
        rw [list_getD_zipWith_add _ _ (hlen _) (hlen _),
          list_getD_map_range 0 (2 * i - 1) _ hidx,
          list_getD_map_range 0 (2 * i - 1) _ hidx]
        rw [hback, haP_eq k hk, haM_eq k hk, ← sepDiagCount_rec hi_ge2 k]
      exact ⟨hA, hAPlus, hAMinus⟩
    · have hge : (i : ℤ) ≤ |k| := le_of_not_gt hk
      simp only [DPRow.getA_def, DPRow.getAPlus_def, DPRow.getAMinus_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      exact ⟨(sepDiagCount_eq_zero_of_abs_ge hge).symm,
        (sumSepDiagCount_eq_zero_of_abs_ge hge).symm,
        (skewSepDiagCount_eq_zero_of_abs_ge hge).symm⟩

private lemma dpTable_matches_all (n : ℕ) :
    ∀ i ≤ n, DPRowMatches i ((dpTable n).getD i default) := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    have h0 := dpStep_matches_of_lt [] (fun j hj ↦ by simp at hj)
    simpa [dpTable_zero] using h0
  | succ n ih =>
    have hstep := dpStep_matches_of_lt (dpTable n) fun j hj ↦ by
      rw [length_dpTable] at hj
      exact ih j (by omega)
    rw [length_dpTable] at hstep
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [dpTable_succ]
      have hlen : (dpTable n).length = n + 1 := length_dpTable n
      have hget : (dpTable n ++ [dpStep (dpTable n)]).getD (n + 1) default =
          dpStep (dpTable n) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        rfl
      rw [hget]
      exact hstep
    · rw [dpTable_getD_of_le hi, ← dpTable_getD_of_le (by omega : i ≤ n)]
      exact ih i (by omega)

/-- Exactness of the constructive DP table for `s_i, s^+_i, s^-_i` (`i ≤ n`). -/
theorem dpTable_counts_eq {i n : ℕ} (hi : i ≤ n) :
    let row := (dpTable n).getD i default
    row.s = sepCount i ∧ row.sPlus = sumSepCount i ∧ row.sMinus = skewSepCount i :=
  let h := dpTable_matches_all n i hi
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Exactness of the constructive DP table for `a_{i,k}, a^+_{i,k}, a^-_{i,k}` (`i ≤ n`). -/
theorem dpTable_diag_eq {i n : ℕ} (hi : i ≤ n) (k : ℤ) :
    let row := (dpTable n).getD i default
    row.getA i k = sepDiagCount i k ∧
      row.getAPlus i k = sumSepDiagCount i k ∧ row.getAMinus i k = skewSepDiagCount i k :=
  (dpTable_matches_all n i hi).2.2.2 k

/-- Exactness of `dpSepDerCount n` against `sepDerCount n`. -/
theorem dpSepDerCount_eq_sepDerCount (n : ℕ) : dpSepDerCount n = sepDerCount n := by
  rw [dpSepDerCount_def, sepDerCount_eq_sepCount_sub_sepDiagCount_zero]
  dsimp only
  rw [(dpTable_counts_eq le_rfl).1, (dpTable_diag_eq le_rfl 0).1]

/-- First diagonal support vanishing lemma: `a^+_{i, k + n - i} = 0` whenever `2 * i ≤ k + n`. -/
theorem sumSepDiagCount_shift_eq_zero {i n : ℕ} {k : ℤ} (h : 2 * (i : ℤ) ≤ k + (n : ℤ)) :
    sumSepDiagCount i (k + (n : ℤ) - (i : ℤ)) = 0 := by
  apply sumSepDiagCount_eq_zero_of_abs_ge
  have hnonneg : (i : ℤ) ≤ k + (n : ℤ) - (i : ℤ) := by omega
  rw [abs_of_nonneg (by omega)]
  exact hnonneg

/-- Second diagonal support vanishing lemma: `a_{n - i, k - i} = 0` whenever `k + n ≤ 2 * i`
and `i ≤ n`. -/
theorem sepDiagCount_shift_eq_zero {i n : ℕ} {k : ℤ} (hin : i ≤ n)
    (h : k + (n : ℤ) ≤ 2 * (i : ℤ)) : sepDiagCount (n - i) (k - (i : ℤ)) = 0 := by
  apply sepDiagCount_eq_zero_of_abs_ge
  have hle : k - (i : ℤ) ≤ -((n - i : ℕ) : ℤ) := by
    rw [Int.ofNat_sub hin]
    omega
  have hnonpos : k - (i : ℤ) ≤ 0 := by omega
  rw [abs_of_nonpos hnonpos, Int.ofNat_sub hin]
  omega

/-- The Iverson term `[i = 1 ∧ k + n - i = 0]` in `skewSepDiagCount_rec` vanishes whenever
`2 * i ≤ k + n`. -/
theorem iverson_skew_eq_zero {i n : ℕ} {k : ℤ} (h : 2 * (i : ℤ) ≤ k + (n : ℤ)) :
    ¬ (i = 1 ∧ k + (n : ℤ) - (i : ℤ) = 0) := by
  rintro ⟨rfl, heq⟩
  omega

/-- Diamond-restricted form of `skewSepDiagCount_rec`: for all `n ≥ 2` and `k : ℤ`, the first sum
restricts to `(k + n) / 2 < i < n` and the second sum restricts to `1 ≤ i < (k + n) / 2`. -/
theorem skewSepDiagCount_rec_diamond {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    skewSepDiagCount n k =
      ∑ i ∈ (Finset.Ico 1 n).filter (fun i : ℕ ↦ k + (n : ℤ) < 2 * (i : ℤ)),
        ((if i = 1 ∧ k + (n : ℤ) - (i : ℤ) = 0 then 1 else 0) +
          sumSepDiagCount i (k + (n : ℤ) - (i : ℤ))) * sepCount (n - i) +
      ∑ i ∈ (Finset.Ico 1 n).filter (fun i : ℕ ↦ 2 * (i : ℤ) < k + (n : ℤ)),
        ((if i = 1 then 1 else 0) + sumSepCount i) * sepDiagCount (n - i) (k - (i : ℤ)) := by
  rw [skewSepDiagCount_rec hn k, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 n)
        (fun i : ℕ ↦ k + (n : ℤ) < 2 * (i : ℤ))]
    have hzero : ∑ i ∈ (Finset.Ico 1 n).filter (fun i : ℕ ↦ ¬ k + (n : ℤ) < 2 * (i : ℤ)),
        ((if i = 1 ∧ k + (n : ℤ) - (i : ℤ) = 0 then 1 else 0) +
          sumSepDiagCount i (k + (n : ℤ) - (i : ℤ))) * sepCount (n - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hle : 2 * (i : ℤ) ≤ k + (n : ℤ) := by
        have := (Finset.mem_filter.mp hi).2
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (iverson_skew_eq_zero hle)),
        sumSepDiagCount_shift_eq_zero hle, zero_add, zero_mul]
    rw [hzero, add_zero]
  · rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 n)
        (fun i : ℕ ↦ 2 * (i : ℤ) < k + (n : ℤ))]
    have hzero : ∑ i ∈ (Finset.Ico 1 n).filter (fun i : ℕ ↦ ¬ 2 * (i : ℤ) < k + (n : ℤ)),
        ((if i = 1 then 1 else 0) + sumSepCount i) * sepDiagCount (n - i) (k - (i : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := Finset.mem_filter.mp hi
      have hin : i ≤ n := (Finset.mem_Ico.mp hi'.1).2.le
      have hle : k + (n : ℤ) ≤ 2 * (i : ℤ) := by omega
      rw [sepDiagCount_shift_eq_zero hin hle, mul_zero]
    rw [hzero, add_zero]

/-- Exact small values `b_0, b_1, b_2, b_3, b_4, b_5, b_6 = 0, 0, 1, 2, 7, 30, 124` verified via
the constructive DP evaluator. -/
theorem sepDerCount_values_small :
    sepDerCount 0 = 0 ∧ sepDerCount 1 = 0 ∧ sepDerCount 2 = 1 ∧
      sepDerCount 3 = 2 ∧ sepDerCount 4 = 7 ∧ sepDerCount 5 = 30 ∧ sepDerCount 6 = 124 := by
  simp_rw [← dpSepDerCount_eq_sepDerCount]
  decide

end ConstructiveDP

/-! ### 3-limb multiplication splitting and `O(n^3 M(n))` bit complexity -/

section BitComplexity

/-- Base-`2^b` limb decomposition for `3b`-bit integers (`p : Fin 3`). -/
def limb (b x : ℕ) (p : Fin 3) : ℕ :=
  (x / 2 ^ (p.val * b)) % 2 ^ b

theorem limb_def (b x : ℕ) (p : Fin 3) : limb b x p = (x / 2 ^ (p.val * b)) % 2 ^ b := by
  rfl

/-- Each base-`2^b` limb of `x` is strictly less than `2 ^ b`. -/
theorem limb_lt (b x : ℕ) (p : Fin 3) : limb b x p < 2 ^ b :=
  Nat.mod_lt _ (pow_pos (by decide) b)

private lemma nat_base_split_three {B x : ℕ} (hB : 0 < B) (hx : x < B ^ 3) :
    x = x % B + (x / B) % B * B + (x / B ^ 2) % B * B ^ 2 := by
  have h1 := Nat.div_add_mod x B
  have h2 := Nat.div_add_mod (x / B) B
  have hdiv : x / B ^ 2 < B := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hB 2)]
    rw [show B ^ 3 = B * B ^ 2 by ring] at hx
    exact hx
  have hmod : (x / B ^ 2) % B = x / B ^ 2 := Nat.mod_eq_of_lt hdiv
  have hdiv2 : x / B / B = x / B ^ 2 := by rw [Nat.div_div_eq_div_mul, ← sq]
  rw [hdiv2] at h2
  rw [hmod]
  nlinarith

/-- Three-limb multiplication splitting: any `u, v < 2 ^ (3 * b)` decompose into `3` limbs
`< 2 ^ b` in base `2 ^ b`, reducing `u * v` to `9` `b`-bit limb products whose shifted
contributions lie strictly below `2 ^ (6 * b)`. -/
theorem mul3LimbSplit {b u v : ℕ} (hu : u < 2 ^ (3 * b)) (hv : v < 2 ^ (3 * b)) :
    (∀ p : Fin 3, limb b u p < 2 ^ b) ∧
    (∀ q : Fin 3, limb b v q < 2 ^ b) ∧
    u = (∑ p : Fin 3, limb b u p * 2 ^ (p.val * b)) ∧
    v = (∑ q : Fin 3, limb b v q * 2 ^ (q.val * b)) ∧
    u * v =
      (∑ p : Fin 3, ∑ q : Fin 3,
        (limb b u p * limb b v q) * 2 ^ ((p.val + q.val) * b)) ∧
    (∀ p q : Fin 3, (limb b u p * limb b v q) * 2 ^ ((p.val + q.val) * b) < 2 ^ (6 * b)) := by
  have hB : 0 < 2 ^ b := pow_pos (by decide) b
  have hpow3 : (2 ^ b) ^ 3 = 2 ^ (3 * b) := by rw [← pow_mul]; ring_nf
  have hpow2 : (2 ^ b) ^ 2 = 2 ^ (2 * b) := by rw [← pow_mul]; ring_nf
  have hu_eq : u = ∑ p : Fin 3, limb b u p * 2 ^ (p.val * b) := by
    rw [Fin.sum_univ_three]
    simp only [limb_def, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, pow_zero,
      Nat.div_one, mul_one]
    have hs := nat_base_split_three hB (hpow3.symm ▸ hu)
    rwa [hpow2] at hs
  have hv_eq : v = ∑ q : Fin 3, limb b v q * 2 ^ (q.val * b) := by
    rw [Fin.sum_univ_three]
    simp only [limb_def, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, pow_zero,
      Nat.div_one, mul_one]
    have hs := nat_base_split_three hB (hpow3.symm ▸ hv)
    rwa [hpow2] at hs
  refine ⟨limb_lt b u, limb_lt b v, hu_eq, hv_eq, ?_, ?_⟩
  · conv_lhs => rw [hu_eq, hv_eq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_mul_mul_comm, ← pow_add, ← add_mul]
  · intro p q
    have hp := limb_lt b u p
    have hq := limb_lt b v q
    have hprod : limb b u p * limb b v q < 2 ^ (2 * b) := by
      have h1 : limb b u p * limb b v q < 2 ^ b * 2 ^ b := Nat.mul_lt_mul'' hp hq
      rwa [← pow_add, ← two_mul] at h1
    have hle : 2 ^ ((p.val + q.val) * b) ≤ 2 ^ (4 * b) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (by omega))
    calc (limb b u p * limb b v q) * 2 ^ ((p.val + q.val) * b)
        < 2 ^ (2 * b) * 2 ^ ((p.val + q.val) * b) :=
          Nat.mul_lt_mul_of_pos_right hprod (pow_pos (by decide) _)
      _ ≤ 2 ^ (2 * b) * 2 ^ (4 * b) := Nat.mul_le_mul_left _ hle
      _ = 2 ^ (6 * b) := by rw [← pow_add, show 2 * b + 4 * b = 6 * b by omega]

/-- Bit-operation cost of one 3-limb multiplication at limb width `b`: `9 * M b + 20 * b`. -/
def mul3LimbCost (M : ℕ → ℕ) (b : ℕ) : ℕ :=
  9 * M b + 20 * b

theorem mul3LimbCost_def (M : ℕ → ℕ) (b : ℕ) : mul3LimbCost M b = 9 * M b + 20 * b := by
  rfl

/-- Upper bound `mul3LimbCost M b ≤ 29 * M b` assuming `∀ b, b ≤ M b`. -/
theorem mul3LimbCost_le {M : ℕ → ℕ} (hM : ∀ b, b ≤ M b) (b : ℕ) :
    mul3LimbCost M b ≤ 29 * M b := by
  have hb := hM b
  rw [mul3LimbCost_def]
  omega

/-- Bit operations for computing the 1D sequences `(s_i, s^+_i, s^-_i)` in row `i ≥ 2`. -/
def dpRow1DBitOps (M : ℕ → ℕ) (i : ℕ) : ℕ :=
  (∑ _j ∈ Finset.Ico 1 i, (2 * mul3LimbCost M i + 4 * (3 * i))) + 3 * i

theorem dpRow1DBitOps_def (M : ℕ → ℕ) (i : ℕ) :
    dpRow1DBitOps M i =
      (∑ _j ∈ Finset.Ico 1 i, (2 * mul3LimbCost M i + 4 * (3 * i))) + 3 * i := by
  rfl

/-- Bit operations for computing all 2D diagonal sequences `(a_{i,k}, a^+_{i,k}, a^-_{i,k})` for
`|k| < i` in row `i ≥ 2`. -/
def dpRow2DBitOps (M : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ _k ∈ Finset.Ioo (-(i : ℤ)) (i : ℤ),
    ((∑ _j ∈ Finset.Ico 1 i, (4 * mul3LimbCost M i + 9 * (3 * i))) + 3 * i)

theorem dpRow2DBitOps_def (M : ℕ → ℕ) (i : ℕ) :
    dpRow2DBitOps M i =
      ∑ _k ∈ Finset.Ioo (-(i : ℤ)) (i : ℤ),
        ((∑ _j ∈ Finset.Ico 1 i, (4 * mul3LimbCost M i + 9 * (3 * i))) + 3 * i) := by
  rfl

/-- Bit operations for computing row `i` (`1 ≤ i ≤ n`) of the DP table. -/
def dpRowBitOps (M : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 1 then 6 else dpRow1DBitOps M i + dpRow2DBitOps M i

theorem dpRowBitOps_def (M : ℕ → ℕ) (i : ℕ) :
    dpRowBitOps M i = if i = 1 then 6 else dpRow1DBitOps M i + dpRow2DBitOps M i := by
  rfl

/-- Total DP bit-operation count for computing `a_{i,k}` (`1 ≤ i ≤ n`, `|k| < i`) and
`b_n = s_n - a_{n,0}`. -/
def dpTableBitOps (M : ℕ → ℕ) (n : ℕ) : ℕ :=
  (∑ i ∈ Finset.Ico 1 (n + 1), dpRowBitOps M i) + (if n = 0 then 0 else 3 * n)

theorem dpTableBitOps_def (M : ℕ → ℕ) (n : ℕ) :
    dpTableBitOps M n =
      (∑ i ∈ Finset.Ico 1 (n + 1), dpRowBitOps M i) + (if n = 0 then 0 else 3 * n) := by
  rfl

private lemma card_Ioo_neg_nat_le (i : ℕ) : (Finset.Ioo (-(i : ℤ)) (i : ℤ)).card ≤ 2 * i := by
  rw [Int.card_Ioo]
  omega

/-- Explicit non-asymptotic upper bound `dpTableBitOps M n ≤ 400 * n ^ 3 * M n` for every
monotone multiplier cost `M` with `∀ b, b ≤ M b`. -/
theorem dpTableBitOps_le (M : ℕ → ℕ) (hMono : Monotone M) (hM : ∀ b, b ≤ M b) (n : ℕ) :
    dpTableBitOps M n ≤ 400 * n ^ 3 * M n := by
  rcases Nat.lt_trichotomy n 2 with hn2 | rfl | hn2
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · simp [dpTableBitOps_def]
    · have hM1 : 1 ≤ M 1 := hM 1
      have hico : Finset.Ico 1 2 = {1} := by decide
      rw [dpTableBitOps_def, hico, Finset.sum_singleton, dpRowBitOps_def]
      simp only [↓reduceIte, one_ne_zero, mul_one, one_pow]
      omega
  · have hrow : ∀ i ∈ Finset.Ico 1 (2 + 1), dpRowBitOps M i ≤ 365 * 2 ^ 2 * M 2 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      rcases eq_or_lt_of_le hi.1 with rfl | hi2
      · rw [dpRowBitOps_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hM2 : 1 ≤ M 2 := (hM 1).trans (hMono (by omega))
        nlinarith
      · obtain rfl : i = 2 := by omega
        rw [dpRowBitOps_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          dpRow1DBitOps_def, dpRow2DBitOps_def]
        have hcost : mul3LimbCost M 2 ≤ 29 * M 2 := mul3LimbCost_le hM 2
        have h2M : 2 ≤ M 2 := hM 2
        have hcard1 : (Finset.Ico 1 2).card = 1 := by decide
        have hcard2 : (Finset.Ioo (-(2 : ℤ)) (2 : ℤ)).card ≤ 2 * 2 := card_Ioo_neg_nat_le 2
        simp only [Finset.sum_const, smul_eq_mul, hcard1]
        nlinarith
    have hsum : ∑ i ∈ Finset.Ico 1 (2 + 1), dpRowBitOps M i ≤ 2 * (365 * 2 ^ 2 * M 2) := by
      have hle := Finset.sum_le_card_nsmul (Finset.Ico 1 (2 + 1)) (dpRowBitOps M)
        (365 * 2 ^ 2 * M 2) hrow
      have hc : (Finset.Ico 1 (2 + 1)).card = 2 := by decide
      rw [hc, smul_eq_mul] at hle
      exact hle
    rw [dpTableBitOps_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    have hM2 : 2 ≤ M 2 := hM 2
    nlinarith
  · have hrow : ∀ i ∈ Finset.Ico 1 (n + 1), dpRowBitOps M i ≤ 365 * n ^ 2 * M n := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hin : i ≤ n := by omega
      have hi_pos : 1 ≤ i := hi.1
      have hMi : M i ≤ M n := hMono hin
      have hiM : i ≤ M n := (hM i).trans hMi
      rcases eq_or_lt_of_le hi_pos with rfl | hi2
      · rw [dpRowBitOps_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have h1M : 1 ≤ M n := hiM
        have hn1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
        nlinarith
      · have hcost : mul3LimbCost M i ≤ 29 * M n := (mul3LimbCost_le hM i).trans (by omega)
        have hcard_j : (Finset.Ico 1 i).card ≤ i := by rw [Nat.card_Ico]; omega
        have hcard_k : (Finset.Ioo (-(i : ℤ)) (i : ℤ)).card ≤ 2 * i := card_Ioo_neg_nat_le i
        have h1D : dpRow1DBitOps M i ≤ 73 * i ^ 2 * M n := by
          rw [dpRow1DBitOps_def, Finset.sum_const, smul_eq_mul]
          have hj : (Finset.Ico 1 i).card * (2 * mul3LimbCost M i + 4 * (3 * i)) ≤
              i * (58 * M n + 12 * M n) :=
            Nat.mul_le_mul hcard_j (by omega)
          have h3i : 3 * i ≤ 3 * i ^ 2 * M n := by
            have h1 : 1 ≤ i * M n := Nat.mul_pos hi_pos (by omega)
            nlinarith [sq i]
          nlinarith [sq i]
        have h2D : dpRow2DBitOps M i ≤ 292 * i ^ 2 * M n := by
          rw [dpRow2DBitOps_def, Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul]
          have hinner : (Finset.Ico 1 i).card * (4 * mul3LimbCost M i + 9 * (3 * i)) + 3 * i ≤
              i * (116 * M n + 27 * M n) + 3 * i * M n := by
            have ha := Nat.mul_le_mul hcard_j (by omega : 4 * mul3LimbCost M i + 9 * (3 * i) ≤
              116 * M n + 27 * M n)
            have hb : 3 * i ≤ 3 * i * M n := Nat.le_mul_of_pos_right (3 * i) (by omega)
            omega
          have hmul := Nat.mul_le_mul hcard_k hinner
          nlinarith [sq i]
        have hi2_le : i ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hin 2
        have h365 : 365 * i ^ 2 * M n ≤ 365 * n ^ 2 * M n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi2_le)
        have hsum365 : 73 * i ^ 2 * M n + 292 * i ^ 2 * M n = 365 * i ^ 2 * M n := by ring
        rw [dpRowBitOps_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
        omega
    have hsum : ∑ i ∈ Finset.Ico 1 (n + 1), dpRowBitOps M i ≤ n * (365 * n ^ 2 * M n) := by
      have hle := Finset.sum_le_card_nsmul (Finset.Ico 1 (n + 1)) (dpRowBitOps M)
        (365 * n ^ 2 * M n) hrow
      have hc : (Finset.Ico 1 (n + 1)).card = n := by rw [Nat.card_Ico]; omega
      rwa [hc, smul_eq_mul] at hle
    rw [dpTableBitOps_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    have hnM : n ≤ M n := hM n
    have hn1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
    have hcube : n * (365 * n ^ 2 * M n) = 365 * n ^ 3 * M n := by ring
    have h3n : 3 * n ≤ 35 * n ^ 3 * M n := by
      calc 3 * n ≤ 35 * n * (n ^ 2 * M n) := by
            have : 1 ≤ n ^ 2 * M n := Nat.mul_pos hn1 (by omega)
            nlinarith
        _ = 35 * n ^ 3 * M n := by ring
    have h400 : 365 * n ^ 3 * M n + 35 * n ^ 3 * M n = 400 * n ^ 3 * M n := by ring
    omega

/-- For every monotone bit-cost function `M : ℕ → ℕ` with `∀ b, b ≤ M b`, the DP takes
`O(n^3 M(n))` bit operations. -/
theorem dpTableBitOps_isBigO (M : ℕ → ℕ) (hMono : Monotone M) (hM : ∀ b, b ≤ M b) :
    (fun n ↦ (dpTableBitOps M n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ 3 * (M n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 400 (Eventually.of_forall fun n ↦ ?_)
  have hbound : (dpTableBitOps M n : ℝ) ≤ 400 * (n : ℝ) ^ 3 * (M n : ℝ) := by
    exact_mod_cast dpTableBitOps_le M hMono hM n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  linarith

/-- Concrete schoolbook integer multiplication cost `b^2 + b` at bit-width `b`. -/
def schoolbookMulOps (b : ℕ) : ℕ :=
  b * b + b

theorem schoolbookMulOps_def (b : ℕ) : schoolbookMulOps b = b * b + b := by
  rfl

/-- Monotonicity of `schoolbookMulOps`. -/
theorem schoolbookMulOps_mono : Monotone schoolbookMulOps := by
  intro a b hab
  simp only [schoolbookMulOps_def]
  gcongr

/-- Input-size lower bound `b ≤ schoolbookMulOps b`. -/
theorem le_schoolbookMulOps (b : ℕ) : b ≤ schoolbookMulOps b := by
  rw [schoolbookMulOps_def]
  exact Nat.le_add_left _ _

/-- Corollary: with schoolbook multiplication `M(n) = n^2 + n`, the DP uses `O(n^5)` bit
operations. -/
theorem dpTableBitOps_schoolbook_isBigO :
    (fun n ↦ (dpTableBitOps schoolbookMulOps n : ℝ)) =O[atTop] (fun n ↦ (n : ℝ) ^ 5) := by
  have h1 := dpTableBitOps_isBigO schoolbookMulOps schoolbookMulOps_mono le_schoolbookMulOps
  have h2 : (fun n : ℕ ↦ (n : ℝ) ^ 3 * (schoolbookMulOps n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 5) := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hle : n ^ 3 * schoolbookMulOps n ≤ 2 * n ^ 5 := by
      rw [schoolbookMulOps_def]
      have h1 : n ≤ n ^ 2 := by nlinarith
      calc n ^ 3 * (n * n + n) = n ^ 3 * (n ^ 2) + n ^ 3 * n := by ring
        _ ≤ n ^ 3 * (n ^ 2) + n ^ 3 * (n ^ 2) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _
        _ = 2 * n ^ 5 := by ring
    have hreal : (n : ℝ) ^ 3 * (schoolbookMulOps n : ℝ) ≤ 2 * (n : ℝ) ^ 5 := by
      exact_mod_cast hle
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hreal
  exact h1.trans h2

end BitComplexity

/-! ### Polynomial-time computability of `b_n` -/

section PolyTimeAlgorithm

/-- There exists a polynomial-time algorithm computing the separable derangement count `b_n`
(`sepDerCount n`) under unary input encoding and canonical binary output encoding. -/
theorem sepDerCount_computableInPolyTime :
    Computability.ComputableInPolyTime Computability.unaryEncodeNat Computability.encodeNat
      sepDerCount :=
  sepDerCount_computableInPolyTime_of_bounds
    sepCount_lt_two_pow_three_mul sepCount_mono (fun _ hr ↦ sum_sepCount_mul_le hr)

end PolyTimeAlgorithm

end Papers.arxiv_2608_27583
