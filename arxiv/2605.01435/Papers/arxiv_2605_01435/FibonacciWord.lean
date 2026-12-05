module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kahori Komaki, Ryohei Miyadera, Aoi
   Murakami, "Variants of Wythoff's Games with Different Terminal Sets", arXiv:2605.01435 (v1),
   https://arxiv.org/abs/2605.01435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FibonacciWord
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.Combinatorics.Words.FibonacciBeatty
import PaperLib.NumberTheory.Additive.ChungGraham.GoldenShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fibonacci Word, Substitutions, and k-Copy Block Sequences

This module formalizes Section 3 and the sequence constructions of
Sections 4 and 5 of `arXiv:2605.01435v1` (*Variants of Wythoff's Games with Different Terminal
Sets* by Kahori Komaki, Ryohei Miyadera, and Aoi Murakami), connecting the paper's binary
Fibonacci words `S_n`, substitutions `σ` and `ρ`, single-copy blocks `C_{i,1}`, and `k`-copy
sequences `C_i^(k), D_i^(k), c_n^(k), d_n^(k), a_n^(k), b_n^(k)` directly to the canonical
`List.fibonacciWord`, `List.fibonacciWordIter`, `Nat.fib`, and `Real.goldenRatio`.

## Main declarations

- `Papers.arxiv_2605_01435.fibWordS`: binary Fibonacci words `S_1 = [0]`, `S_2 = [1]`,
  `S_{n+2} = S_{n+1} ++ S_n`.
- `Papers.arxiv_2605_01435.substSigma`, `substRho`: the substitutions `σ` (`1 ↦ [2]`,
  `2 ↦ [2, 1]`) and `ρ` (`2 ↦ [2]`, `3 ↦ [2, 1]`).
- `Papers.arxiv_2605_01435.blockOne`, `prefixOne`: single-copy blocks `C_{i,1}` and their
  concatenation prefixes, bridged to `List.fibonacciWordIter` and `List.fibonacciWord`.
- `Papers.arxiv_2605_01435.floor_div_goldenRatio_diff_eq_fibonacciWord`,
  `floor_mul_goldenRatio_diff_eq_fibonacciWord`,
  `blockOne_getElem_eq_floor_mul_goldenRatio`,
  `sum_take_blockOne_eq_floor_sub`: Knuth's floor-difference characterization of the Fibonacci
  word and the telescoping partial-sum formula for `C_{n,1}`.
- `Papers.arxiv_2605_01435.blockC`, `blockD`, `prefixC`, `seqC`, `seqD`, `seqA`, `seqB`:
  the `k`-copy blocks `C_i^(k)`, `D_i^(k)` and cumulative integer sequences `c_n^(k)`, `d_n^(k)`,
  `a_n^(k)`, `b_n^(k)` with complete length, sum, monotonicity, and recurrence APIs.

## Source correspondence

- `variant_of_Wythoff.tex` (`arXiv:2605.01435v1`):
  - Section 3, Eq. (1): `fibWordS`,
    `floor_div_goldenRatio_diff_eq_fibonacciWord`, `prefixFibWordS_getElem_eq_floor_div`.
  - Section 3, Eqs. (2), (3), (4): `substSigma`,
    `blockOne`, `floor_mul_goldenRatio_diff_eq_fibonacciWord`,
    `prefixOne_getElem_eq_floor_mul`, `blockOne_getElem_eq_floor_mul_goldenRatio`,
    `sum_take_blockOne_eq_floor_sub`.
  - Sections 4–5 sequence definitions and Lemma 1 (`variant_of_Wythoff.tex:337-342`):
    `blockC`, `blockD`, `substRho`, `substRho_blockD`, `length_blockC`, `length_blockD`,
    `sum_blockC`, `sum_blockD`, `seqC`, `seqD`, `seqA`, `seqB`.
  - Proof Eq. (5) (`variant_of_Wythoff.tex:347`): `blockC_five_three_ne_append` and
    `blockOne_add_two` (see `README.md` for details).
-/

public section

namespace Papers.arxiv_2605_01435

/-! ### 1. Fibonacci Sum Identities -/

/-- Sum of Fibonacci numbers `F_1 + F_2 + ... + F_n = F_{n+2} - 1`. -/
theorem sum_Icc_fib (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, Nat.fib i = Nat.fib (n + 2) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
    have h1 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
    have hrec : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
      simpa [Nat.add_assoc] using Nat.fib_add_two (n := n + 1)
    have hsucc : Nat.fib (n + 1 + 2) = Nat.fib (n + 3) := rfl
    omega

/-- Sum of shifted Fibonacci numbers `F_2 + F_3 + ... + F_{n+1} = F_{n+3} - 2`. -/
theorem sum_Icc_fib_succ (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, Nat.fib (i + 1) = Nat.fib (n + 3) - 2 := by
  induction n with
  | zero =>
    have h3 : Nat.fib 3 = 2 := by decide
    simp [h3]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]
    have h2 : 2 ≤ Nat.fib (n + 3) := by
      calc 2 = Nat.fib 3 := rfl
        _ ≤ Nat.fib (n + 3) := Nat.fib_mono (by omega)
    have hrec : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
      simpa [Nat.add_assoc] using Nat.fib_add_two (n := n + 2)
    have hsucc1 : Nat.fib (n + 1 + 1) = Nat.fib (n + 2) := rfl
    have hsucc2 : Nat.fib (n + 1 + 3) = Nat.fib (n + 4) := rfl
    omega

/-- Bound `n ≤ F_{n+2} - 1` for every `n : ℕ`. -/
theorem le_fib_add_two_sub_one (n : ℕ) : n ≤ Nat.fib (n + 2) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
    have h2 : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
    have hrec : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
      simpa [Nat.add_assoc] using Nat.fib_add_two (n := n + 1)
    have hsucc : Nat.fib (n + 1 + 2) = Nat.fib (n + 3) := rfl
    omega

/-! ### 2. Binary Fibonacci Words `S_n`, Substitution `σ`, and Single-Copy Blocks `C_{i,1}` -/

/-- Binary Fibonacci words `S_n` (`S_1 = [0]`, `S_2 = [1]`, `S_{n+2} = S_{n+1} ++ S_n`), with
`fibWordS 0 = []`. -/
def fibWordS : ℕ → List ℕ
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | n + 3 => fibWordS (n + 2) ++ fibWordS (n + 1)

@[simp] theorem fibWordS_zero : fibWordS 0 = [] := by rfl
@[simp] theorem fibWordS_one : fibWordS 1 = [0] := by rfl
@[simp] theorem fibWordS_two : fibWordS 2 = [1] := by rfl

theorem fibWordS_add_two {n : ℕ} (hn : 1 ≤ n) :
    fibWordS (n + 2) = fibWordS (n + 1) ++ fibWordS n := by
  cases n with
  | zero => omega
  | succ m => rfl

/-- The substitution `σ` sending `1 ↦ [2]` and `2 ↦ [2, 1]`. -/
def substSigma (l : List ℕ) : List ℕ :=
  l.flatMap fun x ↦ if x = 1 then [2] else if x = 2 then [2, 1] else []

/-- Definitional unfolding of `substSigma`. -/
lemma substSigma_def (l : List ℕ) :
    substSigma l = l.flatMap fun x ↦ if x = 1 then [2] else if x = 2 then [2, 1] else [] := by rfl

@[simp] theorem substSigma_nil : substSigma [] = [] := by rfl

theorem substSigma_append (l₁ l₂ : List ℕ) :
    substSigma (l₁ ++ l₂) = substSigma l₁ ++ substSigma l₂ :=
  List.flatMap_append

/-- Compatibility of `substSigma` with `List.fibonacciSubst` under `true ↦ 1`, `false ↦ 2`. -/
theorem substSigma_map_bool (ω : List Bool) :
    substSigma (ω.map fun b ↦ if b then 1 else 2) =
      (List.fibonacciSubst ω).map fun b ↦ if b then 1 else 2 := by
  induction ω with
  | nil => simp [substSigma, List.fibonacciSubst_nil]
  | cons b ω ih =>
    rw [List.map_cons, List.fibonacciSubst_cons, List.map_append, ← ih]
    cases b <;> rfl

/-- The single-copy block sequence `C_{i,1}` (`C_{1,1} = [1]`, `C_{i+1,1} = σ(C_{i,1})`), with
`blockOne 0 = []`. -/
def blockOne : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | i + 2 => substSigma (blockOne (i + 1))

@[simp] theorem blockOne_zero : blockOne 0 = [] := by rfl
@[simp] theorem blockOne_one : blockOne 1 = [1] := by rfl
@[simp] theorem blockOne_two : blockOne 2 = [2] := by rfl
@[simp] theorem blockOne_three : blockOne 3 = [2, 1] := by rfl
@[simp] theorem blockOne_four : blockOne 4 = [2, 1, 2] := by rfl

theorem blockOne_succ {i : ℕ} (hi : 1 ≤ i) :
    blockOne (i + 1) = substSigma (blockOne i) := by
  cases i with
  | zero => omega
  | succ m => rfl

/-- Exact bridge between `blockOne (i + 2)` and the canonical `List.fibonacciWordIter i`. -/
theorem blockOne_add_two_eq_map_fibonacciWordIter (i : ℕ) :
    blockOne (i + 2) = (List.fibonacciWordIter i).map fun b ↦ if b then 1 else 2 := by
  induction i with
  | zero => simp [List.fibonacciWordIter_zero]
  | succ i ih =>
    rw [blockOne_succ (by omega), ih, substSigma_map_bool, List.fibonacciWordIter_succ]

/-- Recurrence `C_{i+2,1} = C_{i+1,1} ++ C_{i,1}` for every `i ≥ 1`. -/
theorem blockOne_add_two {i : ℕ} (hi : 1 ≤ i) :
    blockOne (i + 2) = blockOne (i + 1) ++ blockOne i := by
  cases i with
  | zero => omega
  | succ m =>
    cases m with
    | zero => rfl
    | succ r =>
      rw [blockOne_add_two_eq_map_fibonacciWordIter (r + 2),
        blockOne_add_two_eq_map_fibonacciWordIter (r + 1),
        blockOne_add_two_eq_map_fibonacciWordIter r,
        List.fibonacciWordIter_add_two r, List.map_append]

/-- Every element of `blockOne i` is `1` or `2`. -/
theorem mem_blockOne_eq_one_or_two {i x : ℕ} (hx : x ∈ blockOne i) : x = 1 ∨ x = 2 := by
  match i with
  | 0 => simp at hx
  | 1 =>
    simp only [blockOne_one, List.mem_singleton] at hx
    exact .inl hx
  | m + 2 =>
    rw [blockOne_add_two_eq_map_fibonacciWordIter m, List.mem_map] at hx
    rcases hx with ⟨b, _, rfl⟩
    cases b <;> simp

/-- `blockOne i` is obtained from `fibWordS i` by adding `1` to each entry. -/
theorem blockOne_eq_map_add_one_fibWordS (i : ℕ) :
    blockOne i = (fibWordS i).map (· + 1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | m + 3 =>
      rw [blockOne_add_two (by omega), fibWordS_add_two (by omega), List.map_append,
        ih (m + 2) (by omega), ih (m + 1) (by omega)]

/-- The length of `C_{i,1}` is `F_i` for every `i : ℕ`. -/
@[simp]
theorem length_blockOne (i : ℕ) : (blockOne i).length = Nat.fib i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    rw [blockOne_add_two_eq_map_fibonacciWordIter m, List.length_map, List.length_fibonacciWordIter]

/-- The length of `S_i` is `F_i` for every `i : ℕ`. -/
@[simp]
theorem length_fibWordS (i : ℕ) : (fibWordS i).length = Nat.fib i := by
  have h := congrArg List.length (blockOne_eq_map_add_one_fibWordS i)
  rw [length_blockOne, List.length_map] at h
  exact h.symm

/-- The sum of the elements of `C_{i,1}` is `F_{i+1}` for every `i ≥ 1`. -/
theorem sum_blockOne {i : ℕ} (hi : 1 ≤ i) : (blockOne i).sum = Nat.fib (i + 1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    match i with
    | 0 => omega
    | 1 => rfl
    | 2 => rfl
    | m + 3 =>
      rw [blockOne_add_two (by omega), List.sum_append, ih (m + 2) (by omega) (by omega),
        ih (m + 1) (by omega) (by omega)]
      have hrec : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := by
        simpa [Nat.add_assoc] using Nat.fib_add_two (n := m + 2)
      have hsucc1 : Nat.fib (m + 2 + 1) = Nat.fib (m + 3) := rfl
      have hsucc2 : Nat.fib (m + 1 + 1) = Nat.fib (m + 2) := rfl
      have hsucc3 : Nat.fib (m + 3 + 1) = Nat.fib (m + 4) := rfl
      omega

/-- Prefix concatenation `C_{1,1} ++ C_{2,1} ++ ... ++ C_{m,1}`. -/
def prefixOne (m : ℕ) : List ℕ :=
  ((List.range m).map fun j ↦ blockOne (j + 1)).flatten

/-- Definitional unfolding of `prefixOne`. -/
lemma prefixOne_def (m : ℕ) :
    prefixOne m = ((List.range m).map fun j ↦ blockOne (j + 1)).flatten := by rfl

@[simp] theorem prefixOne_zero : prefixOne 0 = [] := by rfl

theorem prefixOne_succ (m : ℕ) : prefixOne (m + 1) = prefixOne m ++ blockOne (m + 1) := by
  simp only [prefixOne, List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

/-- Prepending `[2]` to `prefixOne m` reproduces `(List.fibonacciWordIter m).map (b ↦ 1/2)`. -/
theorem cons_two_prefixOne_eq_map_fibonacciWordIter (m : ℕ) :
    2 :: prefixOne m = (List.fibonacciWordIter m).map fun b ↦ if b then 1 else 2 := by
  induction m with
  | zero => simp [List.fibonacciWordIter_zero]
  | succ m ih =>
    cases m with
    | zero =>
      simp [prefixOne_succ, List.fibonacciWordIter_succ, List.fibonacciWordIter_zero,
        List.fibonacciSubst_cons, List.fibonacciSubst_nil]
    | succ r =>
      rw [prefixOne_succ (r + 1), ← List.cons_append, ih,
        blockOne_add_two_eq_map_fibonacciWordIter r, ← List.map_append,
        ← List.fibonacciWordIter_add_two r]

/-- The length of `prefixOne m` is `F_{m+2} - 1`. -/
@[simp]
theorem length_prefixOne (m : ℕ) : (prefixOne m).length = Nat.fib (m + 2) - 1 := by
  have h := congrArg List.length (cons_two_prefixOne_eq_map_fibonacciWordIter m)
  rw [List.length_cons, List.length_map, List.length_fibonacciWordIter] at h
  omega

/-- Every element of `prefixOne m` is determined by `List.fibonacciWord` at shifted index `j + 1`.
-/
theorem prefixOne_getElem {m j : ℕ} (hj : j < (prefixOne m).length) :
    (prefixOne m)[j] = if List.fibonacciWord (j + 1) then 1 else 2 := by
  have hj' : j + 1 < (List.fibonacciWordIter m).length := by
    rw [List.length_fibonacciWordIter]
    rw [length_prefixOne] at hj
    have h1 : 1 ≤ Nat.fib (m + 2) := Nat.fib_pos.mpr (by omega)
    omega
  have h1 : (2 :: prefixOne m)[j + 1]'(by rw [List.length_cons]; exact Nat.succ_lt_succ hj) =
      (prefixOne m)[j] := rfl
  rw [← h1]
  have h2 := cons_two_prefixOne_eq_map_fibonacciWordIter m
  have h3 : (2 :: prefixOne m)[j + 1]'(by rw [List.length_cons]; exact Nat.succ_lt_succ hj) =
      ((List.fibonacciWordIter m).map fun b ↦ if b then 1 else 2)[j + 1]'(by
        rw [List.length_map]; exact hj') := by
    congr 1
  rw [h3, List.getElem_map, ← List.fibonacciWord_eq_getElem hj']

/-- Prefix concatenation `S_1 ++ S_2 ++ ... ++ S_m` of the binary Fibonacci words. -/
def prefixFibWordS (m : ℕ) : List ℕ :=
  ((List.range m).map fun j ↦ fibWordS (j + 1)).flatten

/-- Definitional unfolding of `prefixFibWordS`. -/
lemma prefixFibWordS_def (m : ℕ) :
    prefixFibWordS m = ((List.range m).map fun j ↦ fibWordS (j + 1)).flatten := by rfl

theorem prefixOne_eq_map_add_one_prefixFibWordS (m : ℕ) :
    prefixOne m = (prefixFibWordS m).map (· + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prefixOne_succ, ih, blockOne_eq_map_add_one_fibWordS]
    simp only [prefixFibWordS, List.range_succ, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]

@[simp]
theorem length_prefixFibWordS (m : ℕ) : (prefixFibWordS m).length = Nat.fib (m + 2) - 1 := by
  have h := congrArg List.length (prefixOne_eq_map_add_one_prefixFibWordS m)
  rw [length_prefixOne, List.length_map] at h
  exact h.symm

/-! ### 3. Knuth's Floor-Difference Identities (Eqs. (1), (3), (4)) -/

private lemma one_lt_goldenRatio : (1 : ℝ) < Real.goldenRatio := by
  nlinarith [Real.goldenRatio_sq, Real.goldenRatio_pos]

private lemma mul_goldenRatio_ne_natCast {m k : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.goldenRatio ≠ (k : ℝ) := by
  intro heq
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : Real.goldenRatio = ((k : ℚ) / (m : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hm0, mul_comm]
    exact heq
  exact Real.goldenRatio_irrational ⟨(k : ℚ) / (m : ℚ), by simpa using hrat.symm⟩

/-- Knuth's floor-difference identity (Eq. (1)): for every `n : ℕ`,
`⌊(n + 2) / φ⌋ - ⌊(n + 1) / φ⌋` equals `0` when `List.fibonacciWord n = true` and `1` when
`List.fibonacciWord n = false`. -/
theorem floor_div_goldenRatio_diff_eq_fibonacciWord (n : ℕ) :
    ⌊((n + 2 : ℕ) : ℝ) / Real.goldenRatio⌋₊ - ⌊((n + 1 : ℕ) : ℝ) / Real.goldenRatio⌋₊ =
      if List.fibonacciWord n then 0 else 1 := by
  set φ := Real.goldenRatio
  have hφpos : 0 < φ := Real.goldenRatio_pos
  have hφ1 : 1 < φ := one_lt_goldenRatio
  set a := ⌊((n + 1 : ℕ) : ℝ) / φ⌋₊
  set b := ⌊((n + 2 : ℕ) : ℝ) / φ⌋₊
  have hab : a ≤ b := by
    refine Nat.floor_mono ?_
    gcongr
    norm_cast
  have hlt2 : ((n + 2 : ℕ) : ℝ) / φ < ((a + 2 : ℕ) : ℝ) := by
    have ha : ((n + 1 : ℕ) : ℝ) / φ < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have hinv : 1 / φ < 1 := (div_lt_one hφpos).mpr hφ1
    have hsplit : ((n : ℝ) + 2) / φ = ((n + 1 : ℕ) : ℝ) / φ + 1 / φ := by
      push_cast
      ring
    push_cast
    linarith
  have hba1 : b ≤ a + 1 := by
    have hblt : b < a + 2 := (Nat.floor_lt (by positivity)).mpr hlt2
    omega
  have hstep_iff : b = a + 1 ↔ ∃ m : ℕ, 1 ≤ m ∧ n + 1 = Beatty.natSeq φ m := by
    constructor
    · intro hb
      refine ⟨a + 1, by omega, ?_⟩
      rw [Beatty.natSeq_def]
      symm
      rw [Nat.floor_eq_iff (by positivity)]
      have hlo_div : ((n + 1 : ℕ) : ℝ) / φ < ((a + 1 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) / φ)
        change ((n + 1 : ℕ) : ℝ) / φ < (a : ℝ) + 1 at hlt
        push_cast at hlt ⊢
        exact hlt
      have hhi_div : ((a + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / φ := by
        rw [← hb]
        exact Nat.floor_le (by positivity)
      have hlo : ((n + 1 : ℕ) : ℝ) < ((a + 1 : ℕ) : ℝ) * φ := (div_lt_iff₀ hφpos).mp hlo_div
      have hhi : ((a + 1 : ℕ) : ℝ) * φ ≤ ((n + 2 : ℕ) : ℝ) := (le_div_iff₀ hφpos).mp hhi_div
      have hne : ((a + 1 : ℕ) : ℝ) * φ ≠ ((n + 2 : ℕ) : ℝ) := mul_goldenRatio_ne_natCast (by omega)
      have hhi_lt : ((a + 1 : ℕ) : ℝ) * φ < ((n + 1 : ℕ) : ℝ) + 1 := by
        have : ((a + 1 : ℕ) : ℝ) * φ < ((n + 2 : ℕ) : ℝ) := lt_of_le_of_ne hhi hne
        push_cast at this ⊢
        linarith
      exact ⟨le_of_lt hlo, hhi_lt⟩
    · rintro ⟨m, hm1, hm⟩
      rw [Beatty.natSeq_def] at hm
      have hm_le : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) * φ := by
        rw [hm]
        exact Nat.floor_le (by positivity)
      have hm_lt : (m : ℝ) * φ < ((n + 2 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((m : ℝ) * φ)
        rw [← hm] at hlt
        push_cast at hlt ⊢
        linarith
      have hne : (m : ℝ) * φ ≠ ((n + 1 : ℕ) : ℝ) := mul_goldenRatio_ne_natCast hm1
      have hm_gt : ((n + 1 : ℕ) : ℝ) < (m : ℝ) * φ := lt_of_le_of_ne hm_le hne.symm
      have ha_lt_m : a < m := (Nat.floor_lt (by positivity)).mpr ((div_lt_iff₀ hφpos).mpr hm_gt)
      have hm_le_b : m ≤ b :=
        (Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀ hφpos).mpr (le_of_lt hm_lt))
      omega
  cases hfw : List.fibonacciWord n
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hbeatty := (List.fibonacciWord_eq_false_iff_exists_beatty n).mp hfw
    have hb : b = a + 1 := hstep_iff.mpr hbeatty
    omega
  · simp only [↓reduceIte]
    have hnot : ¬ ∃ m : ℕ, 1 ≤ m ∧ n + 1 = Beatty.natSeq φ m := by
      intro hbeatty
      have := (List.fibonacciWord_eq_false_iff_exists_beatty n).mpr hbeatty
      rw [hfw] at this
      exact Bool.noConfusion this
    have hbne : b ≠ a + 1 := mt hstep_iff.mp hnot
    omega

/-- Golden-ratio floor-difference identity (Eq. (3)): for every `n : ℕ`,
`⌊(n + 2) * φ⌋ - ⌊(n + 1) * φ⌋ = ⌊(n + 2) / φ⌋ - ⌊(n + 1) / φ⌋ + 1`, matching
`if List.fibonacciWord n then 1 else 2`. -/
theorem floor_mul_goldenRatio_diff_eq_fibonacciWord (n : ℕ) :
    ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋₊ - ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ =
      if List.fibonacciWord n then 1 else 2 := by
  have hle1 : n + 1 ≤ ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    nlinarith [one_lt_goldenRatio]
  have hle2 : n + 2 ≤ ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    nlinarith [one_lt_goldenRatio]
  have h1 : ⌊((n + 1 : ℕ) : ℝ) / Real.goldenRatio⌋₊ + (n + 1) =
      ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
    rw [PaperLib.Nat.floor_div_goldenRatio_eq]
    exact Nat.sub_add_cancel hle1
  have h2 : ⌊((n + 2 : ℕ) : ℝ) / Real.goldenRatio⌋₊ + (n + 2) =
      ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
    rw [PaperLib.Nat.floor_div_goldenRatio_eq]
    exact Nat.sub_add_cancel hle2
  have hle_div : ⌊((n + 1 : ℕ) : ℝ) / Real.goldenRatio⌋₊ ≤
      ⌊((n + 2 : ℕ) : ℝ) / Real.goldenRatio⌋₊ := by
    refine Nat.floor_mono ?_
    gcongr
    norm_cast
  have hdiff := floor_div_goldenRatio_diff_eq_fibonacciWord n
  rw [← h1, ← h2]
  cases hfw : List.fibonacciWord n <;>
    simp only [hfw, Bool.false_eq_true, ↓reduceIte] at hdiff ⊢ <;> omega

/-- The `n`-th (1-indexed) term of `S_1 ++ S_2 ++ ...` equals `⌊(n + 2) / φ⌋ - ⌊(n + 1) / φ⌋`
(Eq. (1)). -/
theorem prefixFibWordS_getElem_eq_floor_div {m n : ℕ} (hn : 1 ≤ n)
    (hnm : n - 1 < (prefixFibWordS m).length) :
    (prefixFibWordS m)[n - 1] =
      ⌊((n + 2 : ℕ) : ℝ) / Real.goldenRatio⌋₊ - ⌊((n + 1 : ℕ) : ℝ) / Real.goldenRatio⌋₊ := by
  have hnm' : n - 1 < (prefixOne m).length := by
    rw [length_prefixOne]
    rwa [length_prefixFibWordS] at hnm
  have hget : (prefixOne m)[n - 1]'hnm' = (prefixFibWordS m)[n - 1]'hnm + 1 := by
    have h := prefixOne_eq_map_add_one_prefixFibWordS m
    have h1 : (prefixOne m)[n - 1]'hnm' =
        ((prefixFibWordS m).map (· + 1))[n - 1]'(by simpa using hnm) := by
      congr 1
    rw [h1, List.getElem_map]
  have hfw := prefixOne_getElem hnm'
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at hfw
  have hfl := floor_div_goldenRatio_diff_eq_fibonacciWord n
  rw [hget] at hfw
  cases hfw' : List.fibonacciWord n <;>
    simp only [hfw', Bool.false_eq_true, ↓reduceIte] at hfw hfl <;> omega

/-- The `n`-th (1-indexed) term of `C_{1,1} ++ C_{2,1} ++ ...` equals
`⌊(n + 2) * φ⌋ - ⌊(n + 1) * φ⌋` (Eq. (3)). -/
theorem prefixOne_getElem_eq_floor_mul {m n : ℕ} (hn : 1 ≤ n)
    (hnm : n - 1 < (prefixOne m).length) :
    (prefixOne m)[n - 1] =
      ⌊((n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋₊ - ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
  rw [prefixOne_getElem hnm, show n - 1 + 1 = n by omega,
    floor_mul_goldenRatio_diff_eq_fibonacciWord n]

/-- Eq. (4): for `n ≥ 1` and `1 ≤ t ≤ F_n`, the `t`-th element of `C_{n,1}` equals
`⌊(F_{n+1} + t + 1) * φ⌋ - ⌊(F_{n+1} + t) * φ⌋`. -/
theorem blockOne_getElem_eq_floor_mul_goldenRatio {n t : ℕ} (hn : 1 ≤ n) (ht1 : 1 ≤ t)
    (ht2 : t ≤ Nat.fib n) :
    (blockOne n)[t - 1]'(by rw [length_blockOne]; omega) =
      ⌊((Nat.fib (n + 1) + t + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ -
        ⌊((Nat.fib (n + 1) + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
  have hidx_lt : (prefixOne (n - 1)).length + (t - 1) < (prefixOne n).length := by
    rw [length_prefixOne, length_prefixOne, show n - 1 + 2 = n + 1 by omega]
    have hrec : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have h1 : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
    omega
  have hsplit : prefixOne n = prefixOne (n - 1) ++ blockOne n := by
    have := prefixOne_succ (n - 1)
    rwa [show n - 1 + 1 = n by omega] at this
  have hget : (blockOne n)[t - 1]'(by rw [length_blockOne]; omega) =
      (prefixOne n)[(prefixOne (n - 1)).length + (t - 1)]'hidx_lt := by
    have h1 : (prefixOne n)[(prefixOne (n - 1)).length + (t - 1)]'hidx_lt =
        (prefixOne (n - 1) ++ blockOne n)[(prefixOne (n - 1)).length + (t - 1)]'(by
          rwa [← hsplit]) := by
      congr 1
    rw [h1, List.getElem_append_right (Nat.le_add_right _ _)]
    congr 1
    omega
  rw [hget]
  have hlen : (prefixOne (n - 1)).length = Nat.fib (n + 1) - 1 := by
    rw [length_prefixOne, show n - 1 + 2 = n + 1 by omega]
  have hpos : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
  have hm_eq : (prefixOne (n - 1)).length + (t - 1) = (Nat.fib (n + 1) + t - 1) - 1 := by omega
  have hfl := prefixOne_getElem_eq_floor_mul (m := n) (n := Nat.fib (n + 1) + t - 1)
    (by omega) (by omega)
  have hcongr : (prefixOne n)[(prefixOne (n - 1)).length + (t - 1)]'hidx_lt =
      (prefixOne n)[(Nat.fib (n + 1) + t - 1) - 1]'(by omega) := by
    congr 1
  rw [hcongr, hfl, show Nat.fib (n + 1) + t - 1 + 2 = Nat.fib (n + 1) + t + 1 by omega,
    show Nat.fib (n + 1) + t - 1 + 1 = Nat.fib (n + 1) + t by omega]

/-- Eq. (6): for `n ≥ 1` and `0 ≤ t ≤ F_n`, the sum of the first `t` elements of
`C_{n,1}` telescopes to `⌊(F_{n+1} + 1 + t) * φ⌋ - ⌊(F_{n+1} + 1) * φ⌋`. -/
theorem sum_take_blockOne_eq_floor_sub {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ Nat.fib n) :
    ((blockOne n).take t).sum =
      ⌊((Nat.fib (n + 1) + 1 + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ -
        ⌊((Nat.fib (n + 1) + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht_lt : t < (blockOne n).length := by rw [length_blockOne]; omega
    rw [List.take_succ_eq_append_getElem ht_lt, List.sum_append, List.sum_singleton,
      ih (by omega)]
    have hget := blockOne_getElem_eq_floor_mul_goldenRatio hn (t := t + 1) (by omega) ht
    have hget' : (blockOne n)[t]'ht_lt =
        ⌊((Nat.fib (n + 1) + (t + 1) + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ -
          ⌊((Nat.fib (n + 1) + (t + 1) : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
      simpa using hget
    rw [hget']
    have hφ0 : 0 ≤ Real.goldenRatio := le_of_lt Real.goldenRatio_pos
    have hmono1 : ⌊((Nat.fib (n + 1) + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ ≤
        ⌊((Nat.fib (n + 1) + 1 + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
      refine Nat.floor_mono (mul_le_mul_of_nonneg_right ?_ hφ0)
      exact_mod_cast (show Nat.fib (n + 1) + 1 ≤ Nat.fib (n + 1) + 1 + t by omega)
    have hmono2 : ⌊((Nat.fib (n + 1) + 1 + t : ℕ) : ℝ) * Real.goldenRatio⌋₊ ≤
        ⌊((Nat.fib (n + 1) + 1 + (t + 1) : ℕ) : ℝ) * Real.goldenRatio⌋₊ := by
      refine Nat.floor_mono (mul_le_mul_of_nonneg_right ?_ hφ0)
      exact_mod_cast (show Nat.fib (n + 1) + 1 + t ≤ Nat.fib (n + 1) + 1 + (t + 1) by omega)
    have heq1 : Nat.fib (n + 1) + (t + 1) = Nat.fib (n + 1) + 1 + t := by omega
    have heq2 : Nat.fib (n + 1) + (t + 1) + 1 = Nat.fib (n + 1) + 1 + (t + 1) := by omega
    rw [heq2, heq1]
    omega

/-! ### 4. The k-Copy Blocks `C_i^(k)`, `D_i^(k)`, Substitution `ρ`, and Sequences `c, d, a, b` -/

/-- The `i`-th `k`-copy block `C_i^(k)`, formed by concatenating `k` copies of `C_{i,1}`. -/
def blockC (k i : ℕ) : List ℕ :=
  (List.replicate k (blockOne i)).flatten

/-- Definitional unfolding of `blockC`. -/
lemma blockC_def (k i : ℕ) : blockC k i = (List.replicate k (blockOne i)).flatten := by rfl

/-- The `i`-th `k`-copy shifted block `D_i^(k)`, formed by adding `1` to each entry of `C_i^(k)`. -/
def blockD (k i : ℕ) : List ℕ :=
  (blockC k i).map (· + 1)

/-- Definitional unfolding of `blockD`. -/
lemma blockD_def (k i : ℕ) : blockD k i = (blockC k i).map (· + 1) := by rfl

/-- The substitution `ρ` sending `2 ↦ [2]` and `3 ↦ [2, 1]`. -/
def substRho (l : List ℕ) : List ℕ :=
  l.flatMap fun x ↦ if x = 2 then [2] else if x = 3 then [2, 1] else []

/-- Definitional unfolding of `substRho`. -/
lemma substRho_def (l : List ℕ) :
    substRho l = l.flatMap fun x ↦ if x = 2 then [2] else if x = 3 then [2, 1] else [] := by rfl

@[simp] theorem substRho_nil : substRho [] = [] := by rfl

theorem substRho_append (l₁ l₂ : List ℕ) :
    substRho (l₁ ++ l₂) = substRho l₁ ++ substRho l₂ :=
  List.flatMap_append

theorem substRho_cons (x : ℕ) (l : List ℕ) :
    substRho (x :: l) = (if x = 2 then [2] else if x = 3 then [2, 1] else []) ++ substRho l := by
  rfl

/-- Every element of `blockC k i` is `1` or `2`. -/
theorem mem_blockC_eq_one_or_two {k i x : ℕ} (hx : x ∈ blockC k i) : x = 1 ∨ x = 2 := by
  rw [blockC, List.mem_flatten] at hx
  rcases hx with ⟨l, hl, hxl⟩
  rw [List.mem_replicate] at hl
  exact mem_blockOne_eq_one_or_two (hl.2 ▸ hxl)

/-- Every element of `blockD k i` is `2` or `3`. -/
theorem mem_blockD_eq_two_or_three {k i x : ℕ} (hx : x ∈ blockD k i) : x = 2 ∨ x = 3 := by
  rw [blockD, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  rcases mem_blockC_eq_one_or_two hy with rfl | rfl <;> simp

/-- `blockC k (i + 1) = σ(blockC k i)` for all `i ≥ 1`. -/
theorem substSigma_blockC {k i : ℕ} (hi : 1 ≤ i) :
    substSigma (blockC k i) = blockC k (i + 1) := by
  induction k with
  | zero => simp [blockC]
  | succ k ih =>
    simp only [blockC, List.replicate_succ, List.flatten_cons, substSigma_append] at ih ⊢
    rw [← blockOne_succ hi, ih]

/-- `ρ(D_i^(k)) = C_{i+1}^(k)` for all `i ≥ 1`. -/
theorem substRho_blockD {k i : ℕ} (hi : 1 ≤ i) :
    substRho (blockD k i) = blockC k (i + 1) := by
  rw [← substSigma_blockC hi, blockD, substRho, substSigma, List.flatMap_map]
  refine List.flatMap_congr fun x hx ↦ ?_
  rcases mem_blockC_eq_one_or_two hx with rfl | rfl <;> rfl

/-- Length of `C_i^(k)`: `|C_i^(k)| = k * F_i` (generalized Lemma 1 (i)). -/
@[simp]
theorem length_blockC (k i : ℕ) : (blockC k i).length = k * Nat.fib i := by
  induction k with
  | zero => simp [blockC]
  | succ k ih =>
    simp only [blockC, List.replicate_succ, List.flatten_cons, List.length_append,
      length_blockOne] at ih ⊢
    rw [ih]
    ring

/-- Length of `D_i^(k)`: `|D_i^(k)| = k * F_i` (generalized Lemma 1 (i)). -/
@[simp]
theorem length_blockD (k i : ℕ) : (blockD k i).length = k * Nat.fib i := by
  rw [blockD, List.length_map, length_blockC]

/-- Sum of `C_i^(k)`: `∑ C_i^(k) = k * F_{i+1}` for `i ≥ 1` (generalized Lemma 1 (ii)). -/
theorem sum_blockC {k i : ℕ} (hi : 1 ≤ i) : (blockC k i).sum = k * Nat.fib (i + 1) := by
  induction k with
  | zero => simp [blockC]
  | succ k ih =>
    simp only [blockC, List.replicate_succ, List.flatten_cons, List.sum_append] at ih ⊢
    rw [sum_blockOne hi, ih]
    ring

/-- Sum of `D_i^(k)`: `∑ D_i^(k) = k * F_{i+2}` for `i ≥ 1` (generalized Lemma 1 (iii)). -/
theorem sum_blockD {k i : ℕ} (hi : 1 ≤ i) : (blockD k i).sum = k * Nat.fib (i + 2) := by
  have hmap : ∀ l : List ℕ, (l.map (· + 1)).sum = l.sum + l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      omega
  rw [blockD, hmap, sum_blockC hi, length_blockC]
  have hrec : Nat.fib (i + 2) = Nat.fib i + Nat.fib (i + 1) := Nat.fib_add_two
  rw [hrec]
  ring

/-- Counterexample to proof Eq. (5) (`C_{i+2} = C_i ⊎ C_{i+1}`) as an ordered
list identity when `k = 5, i = 1`: `C_3` is `[2, 1, 2, 1, ...]`, whereas `C_1 ++ C_2` begins
with `1`. -/
theorem blockC_five_three_ne_append :
    blockC 5 3 ≠ blockC 5 1 ++ blockC 5 2 := by
  decide

/-- Concatenation prefix `C_1^(k) ++ C_2^(k) ++ ... ++ C_m^(k)`. -/
def prefixC (k m : ℕ) : List ℕ :=
  ((List.range m).map fun j ↦ blockC k (j + 1)).flatten

/-- Definitional unfolding of `prefixC`. -/
lemma prefixC_def (k m : ℕ) :
    prefixC k m = ((List.range m).map fun j ↦ blockC k (j + 1)).flatten := by rfl

@[simp] theorem prefixC_zero (k : ℕ) : prefixC k 0 = [] := by rfl

theorem prefixC_succ (k m : ℕ) : prefixC k (m + 1) = prefixC k m ++ blockC k (m + 1) := by
  simp only [prefixC, List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

/-- Length of `prefixC k m` is `k * (F_{m+2} - 1)`. -/
@[simp]
theorem length_prefixC (k m : ℕ) : (prefixC k m).length = k * (Nat.fib (m + 2) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prefixC_succ, List.length_append, ih, length_blockC]
    have h1 : 1 ≤ Nat.fib (m + 2) := Nat.fib_pos.mpr (by omega)
    have hrec : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have hsub : Nat.fib (m + 3) - 1 = (Nat.fib (m + 2) - 1) + Nat.fib (m + 1) := by omega
    rw [hsub, mul_add]

/-- Sum of `prefixC k m` is `k * (F_{m+3} - 2)`. -/
theorem sum_prefixC (k m : ℕ) : (prefixC k m).sum = k * (Nat.fib (m + 3) - 2) := by
  induction m with
  | zero =>
    have h3 : Nat.fib 3 = 2 := by decide
    simp [h3]
  | succ m ih =>
    rw [prefixC_succ, List.sum_append, ih, sum_blockC (by omega)]
    have h2 : 2 ≤ Nat.fib (m + 3) := by
      calc 2 = Nat.fib 3 := rfl
        _ ≤ Nat.fib (m + 3) := Nat.fib_mono (by omega)
    have hrec : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
    have hsub : Nat.fib (m + 4) - 2 = (Nat.fib (m + 3) - 2) + Nat.fib (m + 2) := by omega
    rw [hsub, mul_add]

/-- `prefixC k m₁` is a prefix of `prefixC k m₂` whenever `m₁ ≤ m₂`. -/
theorem prefixC_isPrefix_of_le (k : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    prefixC k m₁ <+: prefixC k m₂ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  induction r with
  | zero => exact List.prefix_rfl
  | succ r ih =>
    rw [← Nat.add_assoc, prefixC_succ]
    exact (ih (by omega)).trans (List.prefix_append _ _)

/-- The 1-indexed infinite difference sequence `c_n^(k)` (`n ≥ 1`, with `seqC k 0 = 0`), obtained
from the concatenation `C_1^(k) ++ C_2^(k) ++ ...`. -/
def seqC (k n : ℕ) : ℕ :=
  if n = 0 then 0 else ((prefixC k n)[n - 1]?).getD 0

/-- Definitional unfolding of `seqC`. -/
lemma seqC_def (k n : ℕ) :
    seqC k n = if n = 0 then 0 else ((prefixC k n)[n - 1]?).getD 0 := by rfl

@[simp] theorem seqC_zero (k : ℕ) : seqC k 0 = 0 := by rfl

/-- Whenever `1 ≤ n` and `n ≤ (prefixC k m).length`, `seqC k n` equals `(prefixC k m)[n - 1]`. -/
theorem seqC_eq_prefixC_getElem {k m n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hnm : n - 1 < (prefixC k m).length) :
    seqC k n = (prefixC k m)[n - 1] := by
  have hnn : n - 1 < (prefixC k n).length := by
    rw [length_prefixC]
    have hfib := le_fib_add_two_sub_one n
    have hmul : 1 * (Nat.fib (n + 2) - 1) ≤ k * (Nat.fib (n + 2) - 1) :=
      Nat.mul_le_mul_right _ hk
    omega
  simp only [seqC_def, show n ≠ 0 by omega, ↓reduceIte, List.getElem?_eq_getElem hnn,
    Option.getD_some]
  rcases le_total n m with hle | hle
  · exact (List.IsPrefix.getElem (prefixC_isPrefix_of_le k hle) hnn)
  · exact (List.IsPrefix.getElem (prefixC_isPrefix_of_le k hle) hnm).symm

/-- Every term `c_n^(k)` (`k ≥ 1`, `n ≥ 1`) equals `1` or `2`. -/
theorem seqC_eq_one_or_two {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    seqC k n = 1 ∨ seqC k n = 2 := by
  have hnn : n - 1 < (prefixC k n).length := by
    rw [length_prefixC]
    have hfib := le_fib_add_two_sub_one n
    have hmul : 1 * (Nat.fib (n + 2) - 1) ≤ k * (Nat.fib (n + 2) - 1) :=
      Nat.mul_le_mul_right _ hk
    omega
  rw [seqC_eq_prefixC_getElem hk hn hnn]
  have hmem : (prefixC k n)[n - 1]'hnn ∈ ((List.range n).map fun j ↦ blockC k (j + 1)).flatten := by
    simp [prefixC_def]
  rw [List.mem_flatten] at hmem
  rcases hmem with ⟨l, hl, hxl⟩
  rw [List.mem_map] at hl
  rcases hl with ⟨j, _, rfl⟩
  exact mem_blockC_eq_one_or_two hxl

/-- The shifted difference sequence `d_n^(k) = c_n^(k) + 1`. -/
def seqD (k n : ℕ) : ℕ :=
  seqC k n + 1

/-- Definitional unfolding of `seqD`. -/
lemma seqD_def (k n : ℕ) : seqD k n = seqC k n + 1 := by rfl

/-- Every term `d_n^(k)` (`k ≥ 1`, `n ≥ 1`) equals `2` or `3`. -/
theorem seqD_eq_two_or_three {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    seqD k n = 2 ∨ seqD k n = 3 := by
  rw [seqD]
  rcases seqC_eq_one_or_two hk hn with h | h <;> simp [h]

/-- The 1-indexed sequence `a_n^(k) = (k + 1) + ∑_{i=1}^{n-1} c_i^(k)`. -/
def seqA (k n : ℕ) : ℕ :=
  (k + 1) + ∑ i ∈ Finset.Ico 1 n, seqC k i

/-- Definitional unfolding of `seqA`. -/
lemma seqA_def (k n : ℕ) : seqA k n = (k + 1) + ∑ i ∈ Finset.Ico 1 n, seqC k i := by rfl

@[simp] theorem seqA_one (k : ℕ) : seqA k 1 = k + 1 := by simp [seqA]

theorem seqA_succ {k n : ℕ} (hn : 1 ≤ n) :
    seqA k (n + 1) = seqA k n + seqC k n := by
  rw [seqA, seqA, Finset.sum_Ico_succ_top hn]
  ring

/-- `seqA k` is strictly increasing on `{n | 1 ≤ n}` when `k ≥ 1`. -/
theorem seqA_strictMonoOn {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (seqA k) (Set.Ici 1) := by
  have hstep : ∀ n : ℕ, 1 ≤ n → seqA k n < seqA k (n + 1) := by
    intro n hn
    rw [seqA_succ hn]
    rcases seqC_eq_one_or_two hk hn with hc | hc <;> omega
  intro m hm n hn hlt
  rw [Set.mem_Ici] at hm hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  induction r with
  | zero => exact hstep m hm
  | succ r ih =>
    rw [show m + (r + 1) + 1 = m + r + 1 + 1 by omega]
    exact lt_trans (ih (by omega) (by omega)) (hstep (m + r + 1) (by omega))

/-- `k + 1 ≤ a_n^(k)` for all `n : ℕ`. -/
theorem le_seqA (k n : ℕ) : k + 1 ≤ seqA k n :=
  Nat.le_add_right _ _

/-- The 1-indexed sequence `b_n^(k) = (2k + 2) + ∑_{i=1}^{n-1} d_i^(k)`. -/
def seqB (k n : ℕ) : ℕ :=
  (2 * k + 2) + ∑ i ∈ Finset.Ico 1 n, seqD k i

/-- Definitional unfolding of `seqB`. -/
lemma seqB_def (k n : ℕ) : seqB k n = (2 * k + 2) + ∑ i ∈ Finset.Ico 1 n, seqD k i := by rfl

@[simp] theorem seqB_one (k : ℕ) : seqB k 1 = 2 * k + 2 := by simp [seqB]

theorem seqB_succ {k n : ℕ} (hn : 1 ≤ n) :
    seqB k (n + 1) = seqB k n + seqD k n := by
  rw [seqB, seqB, Finset.sum_Ico_succ_top hn]
  ring

/-- Generalized Lemma 2 (i): `b_n^(k) = a_n^(k) + n + k` for all `n ≥ 1`. -/
theorem seqB_eq_seqA_add {k n : ℕ} (hn : 1 ≤ n) :
    seqB k n = seqA k n + n + k := by
  rw [seqB, seqA]
  have hsum : ∑ i ∈ Finset.Ico 1 n, seqD k i =
      (∑ i ∈ Finset.Ico 1 n, seqC k i) + (n - 1) := by
    simp only [seqD, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  rw [hsum]
  omega

/-- `seqB k` is strictly increasing on `{n | 1 ≤ n}` when `k ≥ 1`. -/
theorem seqB_strictMonoOn {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (seqB k) (Set.Ici 1) := by
  intro m hm n hn hlt
  rw [seqB_eq_seqA_add hm, seqB_eq_seqA_add hn]
  have ha := seqA_strictMonoOn hk hm hn hlt
  omega

/-- `a_n^(k) < b_n^(k)` for all `n ≥ 1`. -/
theorem seqA_lt_seqB {k n : ℕ} (hn : 1 ≤ n) : seqA k n < seqB k n := by
  rw [seqB_eq_seqA_add hn]
  omega

/-- Expressing the partial sum `∑_{i=1}^{n-1} c_i^(k)` as `((prefixC k m).take (n - 1)).sum`. -/
theorem sum_Ico_seqC_eq_sum_take_prefixC {k m n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hnm : n - 1 ≤ (prefixC k m).length) :
    ∑ i ∈ Finset.Ico 1 n, seqC k i = ((prefixC k m).take (n - 1)).sum := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction r with
  | zero => simp
  | succ r ih =>
    have hr : r < (prefixC k m).length := by omega
    rw [show 1 + (r + 1) = (1 + r) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      ih (by omega) (by omega), show (1 + r) + 1 - 1 = r + 1 by omega,
      List.take_succ_eq_append_getElem hr, List.sum_append, List.sum_singleton,
      show 1 + r - 1 = r by omega]
    congr 1
    have hget := seqC_eq_prefixC_getElem hk (m := m) (n := 1 + r) (by omega) (by omega)
    simpa using hget

/-- Indexing inside `C_i^(k)` via `blockC`: for `1 ≤ i` and `u < k * F_i`,
`c_{k(F_{i+1}-1) + u + 1}^(k) = (blockC k i)[u]`. -/
theorem seqC_blockC_getElem {k i u : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i)
    (hu : u < (blockC k i).length) :
    seqC k (k * (Nat.fib (i + 1) - 1) + u + 1) = (blockC k i)[u] := by
  have hsplit : prefixC k i = prefixC k (i - 1) ++ blockC k i := by
    have := prefixC_succ k (i - 1)
    rwa [show i - 1 + 1 = i by omega] at this
  have hlen_prev : (prefixC k (i - 1)).length = k * (Nat.fib (i + 1) - 1) := by
    rw [length_prefixC, show i - 1 + 2 = i + 1 by omega]
  have hlt : k * (Nat.fib (i + 1) - 1) + u < (prefixC k i).length := by
    rw [hsplit, List.length_append, hlen_prev]
    omega
  rw [seqC_eq_prefixC_getElem hk (m := i) (by omega) (by omega)]
  have h1 : (prefixC k i)[k * (Nat.fib (i + 1) - 1) + u + 1 - 1]'(by omega) =
      (prefixC k (i - 1) ++ blockC k i)[(prefixC k (i - 1)).length + u]'(by
        rw [← hsplit, hlen_prev]; exact hlt) := by
    simp only [hsplit, hlen_prev, Nat.add_sub_cancel]
  rw [h1, List.getElem_append_right (Nat.le_add_right _ _)]
  congr 1
  omega

/-- Indexing inside `D_i^(k)` via `blockD`: for `1 ≤ i` and `u < k * F_i`,
`d_{k(F_{i+1}-1) + u + 1}^(k) = (blockD k i)[u]`. -/
theorem seqD_blockD_getElem {k i u : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i)
    (hu : u < (blockD k i).length) :
    seqD k (k * (Nat.fib (i + 1) - 1) + u + 1) = (blockD k i)[u] := by
  have huC : u < (blockC k i).length := by rwa [length_blockD, ← length_blockC] at hu
  rw [seqD, seqC_blockC_getElem hk hi huC]
  simp only [blockD, List.getElem_map]

end Papers.arxiv_2605_01435
