module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Brik's sequence: a strange
recursion", arXiv:2605.07542 (v1), https://arxiv.org/abs/2605.07542. Original paper copyright (c)
2026 Jeffrey Shallit, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2605_07542/README.md.
-/

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.InfiniteWord

/-!
# Brik's Finite Words, Infinite Sequence, Good Indices, and Recurrence

This module formalizes the foundational objects and basic recurrence theory of Garo Brik's binary
word iteration, following Jeffrey Shallit, *Brik's sequence: a strange recursion*
(`arXiv:2605.07542v1`).

Starting from `B₁ = [1, 0, 1]` over `Fin 2`, each subsequent block is formed by appending `Cᵢ`,
obtained from `Bᵢ` by deleting its first `i` symbols: `Bᵢ₊₁ = Bᵢ ++ Cᵢ` for `i ≥ 1`. Since `Bᵢ` is
a prefix of `Bᵢ₊₁` and `|Bᵢ| = 2^(i - 1) + i + 1` grows strictly with `i`, there is a unique
right-infinite binary word `b : ℕ → Fin 2` (`InfiniteWord.brikWord`) having `Bᵢ` as its prefix of
length `|Bᵢ|` for every `i ≥ 1`.

An index `i ≥ 1` is called *good* (`InfiniteWord.IsGoodBrikIndex`) when `Bᵢ` has a border of length
`i`. Iterating `i ↦ |Bᵢ|` from `1` produces an infinite strictly increasing tower
(`InfiniteWord.brikGoodTower`) of good indices, which implies that every finite factor of `b`
appears at arbitrarily large positions (`InfiniteWord.isRecurrentOneSided_brikWord`).

## Main declarations

- `InfiniteWord.brikBlock`, `InfiniteWord.brikSuffix`, `InfiniteWord.brikLen`:
  finite binary blocks `Bᵢ`, truncated suffixes `Cᵢ = (Bᵢ).drop i`, and lengths `ℓᵢ = |Bᵢ|`,
  together with `InfiniteWord.brikBlock_succ_of_one_le` and explicit evaluations for `1 ≤ i ≤ 5`.
- `InfiniteWord.brikLen_eq`, `InfiniteWord.length_brikSuffix`, `InfiniteWord.lt_brikLen`,
  `InfiniteWord.le_brikLen_of_one_le`, `InfiniteWord.brikLen_succ_sub_brikLen`,
  `InfiniteWord.brikLen_strictMonoOn`: exact length formulas and strict monotonicity on `[1, ∞)`.
- `InfiniteWord.brikBlock_suffix_zero_one`, `InfiniteWord.getElem_brikBlock_brikLen_sub_two`,
  `InfiniteWord.getElem_brikBlock_brikLen_sub_one`, `InfiniteWord.brikBlock_prefix_succ`,
  `InfiniteWord.brikBlock_prefix_of_le`: terminal `[0, 1]` suffix and prefix coherence of `(Bᵢ)`.
- `InfiniteWord.brikWord`, `InfiniteWord.getElem_brikBlock_eq_brikWord`,
  `InfiniteWord.infPrefix_brikWord_brikLen`, `InfiniteWord.eq_brikWord_iff`,
  `InfiniteWord.brikSuffix_eq_infSlice`, `InfiniteWord.infPrefix_brikWord_brikLen_add`,
  `InfiniteWord.infSlice_brikWord_brikLen`, `InfiniteWord.brikWord_brikLen_add`,
  `InfiniteWord.brikWord_brikLen_sub_two`, `InfiniteWord.brikWord_brikLen_sub_one`,
  `InfiniteWord.mem_oneSidedWordFactors_brikWord_iff`, `InfiniteWord.isFactorOfInf_brikWord_iff`:
  the unique infinite Brik word `b : ℕ → Fin 2`, self-similarity across block boundaries, terminal
  values, and finite-factor characterizations.
- `InfiniteWord.IsGoodBrikIndex`, `InfiniteWord.isGoodBrikIndex_one`,
  `InfiniteWord.brikBlock_isSuffix_of_gt_of_isGoodBrikIndex`,
  `InfiniteWord.isGoodBrikIndex_brikLen`: good border indices and closure under `i ↦ ℓᵢ`.
- `InfiniteWord.brikGoodTower`, `InfiniteWord.isGoodBrikIndex_brikGoodTower`,
  `InfiniteWord.brikGoodTower_strictMono`, `InfiniteWord.isRecurrentOneSided_brikWord`:
  the iterated length tower `qₖ` of good indices and recurrence of `brikWord`.

## Source correspondence

Corresponds to `brik.tex` (`arXiv:2605.07542v1`):
- Section 1 (`lines 75–106`):
  - Definition of `Bᵢ`, `Cᵢ`, and display table `B₁..B₅`, `C₁..C₅` (`lines 80–89`):
    `InfiniteWord.brikBlock`, `InfiniteWord.brikSuffix`, `InfiniteWord.brikLen`,
    `InfiniteWord.brikBlock_succ_of_one_le`, `InfiniteWord.brikBlock_one`..`brikBlock_five`,
    `InfiniteWord.brikSuffix_one`..`brikSuffix_five`.
  - Existence and uniqueness of the infinite prefix limit `b` (`lines 90–93`):
    `InfiniteWord.brikBlock_prefix_succ`, `InfiniteWord.brikBlock_prefix_of_le`,
    `InfiniteWord.brikWord`, `InfiniteWord.infPrefix_brikWord_brikLen`,
    `InfiniteWord.eq_brikWord_iff`.
- Section 2 (`lines 107–164`):
  - Proposition 1 (`\label{useful}`, `lines 109–120`):
    - Part (a) (`ℓᵢ = 2^(i - 1) + i + 1` for `i ≥ 1`): `InfiniteWord.brikLen_eq`,
      `InfiniteWord.length_brikSuffix`, `InfiniteWord.lt_brikLen`,
      `InfiniteWord.le_brikLen_of_one_le`, `InfiniteWord.brikLen_succ_sub_brikLen`,
      `InfiniteWord.brikLen_strictMonoOn`.
    - Part (b) (`Bᵢ` ends in `01` for `i ≥ 1`): `InfiniteWord.brikBlock_suffix_zero_one`,
      `InfiniteWord.getElem_brikBlock_brikLen_sub_two`,
      `InfiniteWord.getElem_brikBlock_brikLen_sub_one`,
      `InfiniteWord.brikWord_brikLen_sub_two`, `InfiniteWord.brikWord_brikLen_sub_one`.
  - Good indices and Lemma 2 (`\label{good}`, `lines 122–146`):
    `InfiniteWord.IsGoodBrikIndex`, `InfiniteWord.brikBlock_isSuffix_of_gt_of_isGoodBrikIndex`,
    `InfiniteWord.isGoodBrikIndex_brikLen`.
  - Theorem 3 (`\label{recur}`, `lines 148–163`):
    `InfiniteWord.brikGoodTower`, `InfiniteWord.isGoodBrikIndex_brikGoodTower`,
    `InfiniteWord.brikGoodTower_strictMono`, `InfiniteWord.isRecurrentOneSided_brikWord`.

-/

@[expose] public section

namespace Papers.arxiv_2605_07542

open InfiniteWord

/-! ### 1. Brik's Finite Words `Bᵢ`, Suffixes `Cᵢ`, and Lengths `ℓᵢ` -/

section Blocks

/-- Brik's sequence of finite binary words `Bᵢ : List (Fin 2)`, normalized at `0` by `B₀ = []`,
with `B₁ = [1, 0, 1]` and `Bᵢ₊₁ = Bᵢ ++ (Bᵢ).drop i` for `i ≥ 1`. -/
def brikBlock : ℕ → List (Fin 2)
  | 0 => []
  | 1 => [1, 0, 1]
  | i + 2 => brikBlock (i + 1) ++ (brikBlock (i + 1)).drop (i + 1)

/-- Definitional unfolding of `brikBlock` by cases on the index. -/
theorem brikBlock_def (i : ℕ) :
    brikBlock i = match i with
      | 0 => []
      | 1 => [1, 0, 1]
      | j + 2 => brikBlock (j + 1) ++ (brikBlock (j + 1)).drop (j + 1) := by
  cases i with
  | zero => rfl
  | succ j => cases j <;> rfl

@[simp, grind =]
theorem brikBlock_zero : brikBlock 0 = [] := rfl

/-- Explicit base block `B₁ = [1, 0, 1]`. -/
@[simp, grind =]
theorem brikBlock_one : brikBlock 1 = [1, 0, 1] := rfl

/-- Step equation `Bᵢ₊₂ = Bᵢ₊₁ ++ (Bᵢ₊₁).drop (i + 1)`. -/
theorem brikBlock_add_two (i : ℕ) :
    brikBlock (i + 2) = brikBlock (i + 1) ++ (brikBlock (i + 1)).drop (i + 1) := rfl

/-- The suffix `Cᵢ = (Bᵢ).drop i` obtained by removing the first `i` symbols from `brikBlock i`. -/
def brikSuffix (i : ℕ) : List (Fin 2) := (brikBlock i).drop i

/-- Definitional unfolding of `brikSuffix`. -/
theorem brikSuffix_def (i : ℕ) : brikSuffix i = (brikBlock i).drop i := rfl

@[simp, grind =]
theorem brikSuffix_zero : brikSuffix 0 = [] := rfl

/-- Every `brikSuffix i` is a suffix of `brikBlock i`. -/
theorem brikSuffix_isSuffix (i : ℕ) : brikSuffix i <:+ brikBlock i :=
  List.drop_suffix i (brikBlock i)

/-- For every `i ≥ 1`, `brikBlock (i + 1)` is the concatenation `brikBlock i ++ brikSuffix i`. -/
@[simp, grind =]
theorem brikBlock_succ_of_one_le {i : ℕ} (hi : 1 ≤ i) :
    brikBlock (i + 1) = brikBlock i ++ brikSuffix i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 1 k]
  rfl

/-- The length `ℓᵢ = |Bᵢ|` of the `i`-th finite Brik word `brikBlock i`. -/
def brikLen (i : ℕ) : ℕ := (brikBlock i).length

/-- Definitional unfolding of `brikLen`. -/
theorem brikLen_def (i : ℕ) : brikLen i = (brikBlock i).length := rfl

/-- Rewrite `(brikBlock i).length` as `brikLen i`. -/
theorem length_brikBlock (i : ℕ) : (brikBlock i).length = brikLen i := rfl

@[simp, grind =]
theorem brikLen_zero : brikLen 0 = 0 := rfl

@[simp, grind =]
theorem brikLen_one : brikLen 1 = 3 := rfl

/-- Explicit evaluation `B₂ = [1, 0, 1, 0, 1]`. -/
theorem brikBlock_two : brikBlock 2 = [1, 0, 1, 0, 1] := rfl

/-- Explicit evaluation `B₃ = [1, 0, 1, 0, 1, 1, 0, 1]`. -/
theorem brikBlock_three : brikBlock 3 = [1, 0, 1, 0, 1, 1, 0, 1] := rfl

/-- Explicit evaluation `B₄ = [1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1]`. -/
theorem brikBlock_four : brikBlock 4 = [1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1] := rfl

/-- Explicit evaluation `B₅ = [1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1]`.
-/
theorem brikBlock_five :
    brikBlock 5 = [1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1] := rfl

/-- Explicit evaluation `C₁ = [0, 1]`. -/
theorem brikSuffix_one : brikSuffix 1 = [0, 1] := rfl

/-- Explicit evaluation `C₂ = [1, 0, 1]`. -/
theorem brikSuffix_two : brikSuffix 2 = [1, 0, 1] := rfl

/-- Explicit evaluation `C₃ = [0, 1, 1, 0, 1]`. -/
theorem brikSuffix_three : brikSuffix 3 = [0, 1, 1, 0, 1] := rfl

/-- Explicit evaluation `C₄ = [1, 1, 0, 1, 0, 1, 1, 0, 1]`. -/
theorem brikSuffix_four : brikSuffix 4 = [1, 1, 0, 1, 0, 1, 1, 0, 1] := rfl

/-- Explicit evaluation `C₅ = [1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1]`. -/
theorem brikSuffix_five :
    brikSuffix 5 = [1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1] := rfl

end Blocks

/-! ### 2. Length Formula, Suffix `[0, 1]`, and Prefix Coherence -/

section BasicProperties

/-- Closed-form length formula `ℓᵢ = 2^(i - 1) + i + 1` for every `i ≥ 1`. -/
theorem brikLen_eq {i : ℕ} (hi : 1 ≤ i) : brikLen i = 2 ^ (i - 1) + i + 1 := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    have hk_pow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [brikLen_def, brikBlock_succ_of_one_le hk, List.length_append, brikSuffix_def,
      List.length_drop, ← brikLen_def, ih, Nat.add_sub_cancel, hk_pow]
    omega

/-- The length of `brikSuffix i` equals `brikLen i - i`. -/
theorem length_brikSuffix_eq_sub (i : ℕ) : (brikSuffix i).length = brikLen i - i := by
  rw [brikSuffix_def, List.length_drop, brikLen_def]

/-- For every `i ≥ 1`, `brikSuffix i` has length `2^(i - 1) + 1`. -/
theorem length_brikSuffix {i : ℕ} (hi : 1 ≤ i) : (brikSuffix i).length = 2 ^ (i - 1) + 1 := by
  rw [length_brikSuffix_eq_sub, brikLen_eq hi]
  have : 1 ≤ 2 ^ (i - 1) := Nat.one_le_two_pow
  omega

/-- For every `i ≥ 1`, `i + 2 ≤ brikLen i`. -/
theorem le_brikLen_of_one_le {i : ℕ} (hi : 1 ≤ i) : i + 2 ≤ brikLen i := by
  rw [brikLen_eq hi]
  have : 1 ≤ 2 ^ (i - 1) := Nat.one_le_two_pow
  omega

/-- For every `i ≥ 1`, `i < brikLen i`. -/
theorem lt_brikLen {i : ℕ} (hi : 1 ≤ i) : i < brikLen i := by
  have := le_brikLen_of_one_le hi
  omega

/-- Recurrence `brikLen (i + 1) = brikLen i + (brikLen i - i)` for `i ≥ 1`. -/
theorem brikLen_succ_eq_add_sub {i : ℕ} (hi : 1 ≤ i) :
    brikLen (i + 1) = brikLen i + (brikLen i - i) := by
  rw [brikLen_def (i + 1), brikBlock_succ_of_one_le hi, List.length_append, ← brikLen_def,
    length_brikSuffix_eq_sub]

/-- Difference identity `ℓᵢ₊₁ - ℓᵢ = ℓᵢ - i` for every `i ≥ 1`. -/
theorem brikLen_succ_sub_brikLen {i : ℕ} (hi : 1 ≤ i) :
    brikLen (i + 1) - brikLen i = brikLen i - i := by
  rw [brikLen_succ_eq_add_sub hi, Nat.add_sub_cancel_left]

/-- Strict growth `brikLen i < brikLen (i + 1)` for `i ≥ 1`. -/
theorem brikLen_lt_succ {i : ℕ} (hi : 1 ≤ i) : brikLen i < brikLen (i + 1) := by
  have hlt := lt_brikLen hi
  have heq := brikLen_succ_eq_add_sub hi
  omega

/-- `brikLen` is strictly monotone on `Set.Ici 1`. -/
theorem brikLen_strictMonoOn : StrictMonoOn brikLen (Set.Ici 1) := by
  intro i hi j hj hij
  rw [Set.mem_Ici] at hi
  have hij' : i + 1 ≤ j := hij
  clear hj hij
  induction j, hij' using Nat.le_induction with
  | base => exact brikLen_lt_succ hi
  | succ k hik ih => exact ih.trans (brikLen_lt_succ (by omega))

/-- Monotonicity of `brikLen` for `1 ≤ i ≤ j`. -/
theorem brikLen_mono_of_one_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : brikLen i ≤ brikLen j :=
  brikLen_strictMonoOn.monotoneOn hi (hi.trans hij) hij

/-- Every finite Brik word `brikBlock i` (`i ≥ 1`) ends in `[0, 1]`. -/
theorem brikBlock_suffix_zero_one {i : ℕ} (hi : 1 ≤ i) :
    ([0, 1] : List (Fin 2)) <:+ brikBlock i := by
  induction i, hi using Nat.le_induction with
  | base => exact ⟨[1], rfl⟩
  | succ k hk ih =>
    rcases ih with ⟨l, hl⟩
    have hlen : k ≤ l.length := by
      have h1 := congrArg List.length hl
      have h2 := le_brikLen_of_one_le hk
      simp only [List.length_append, List.length_cons, List.length_nil, length_brikBlock] at h1
      omega
    have hsuff : ([0, 1] : List (Fin 2)) <:+ brikSuffix k := by
      refine ⟨l.drop k, ?_⟩
      rw [brikSuffix_def, ← hl, List.drop_append_of_le_length hlen]
    rw [brikBlock_succ_of_one_le hk]
    exact hsuff.trans (List.suffix_append _ _)

/-- The penultimate symbol `(brikBlock i)[brikLen i - 2]` equals `0` for every `i ≥ 1`. -/
theorem getElem_brikBlock_brikLen_sub_two {i : ℕ} (hi : 1 ≤ i) :
    (brikBlock i)[brikLen i - 2]'(by
      rw [length_brikBlock]; have := le_brikLen_of_one_le hi; omega) = 0 := by
  rcases brikBlock_suffix_zero_one hi with ⟨l, hl⟩
  have hlen : l.length + 2 = brikLen i := by
    have := congrArg List.length hl
    simpa only [List.length_append, List.length_cons, List.length_nil, length_brikBlock] using this
  have hget :
      (l ++ ([0, 1] : List (Fin 2)))[brikLen i - 2]'(by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega) =
      (brikBlock i)[brikLen i - 2]'(by rw [length_brikBlock]; omega) := by
    congr 1
  rw [← hget, List.getElem_append_right (by omega)]
  have hidx : brikLen i - 2 - l.length = 0 := by omega
  simp [hidx]

/-- The final symbol `(brikBlock i)[brikLen i - 1]` equals `1` for every `i ≥ 1`. -/
theorem getElem_brikBlock_brikLen_sub_one {i : ℕ} (hi : 1 ≤ i) :
    (brikBlock i)[brikLen i - 1]'(by
      rw [length_brikBlock]; have := le_brikLen_of_one_le hi; omega) = 1 := by
  rcases brikBlock_suffix_zero_one hi with ⟨l, hl⟩
  have hlen : l.length + 2 = brikLen i := by
    have := congrArg List.length hl
    simpa only [List.length_append, List.length_cons, List.length_nil, length_brikBlock] using this
  have hget :
      (l ++ ([0, 1] : List (Fin 2)))[brikLen i - 1]'(by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega) =
      (brikBlock i)[brikLen i - 1]'(by rw [length_brikBlock]; omega) := by
    congr 1
  rw [← hget, List.getElem_append_right (by omega)]
  have hidx : brikLen i - 1 - l.length = 1 := by omega
  simp [hidx]

/-- For every `i ≥ 1`, `brikBlock i` is a prefix of `brikBlock (i + 1)`. -/
theorem brikBlock_prefix_succ {i : ℕ} (hi : 1 ≤ i) : brikBlock i <+: brikBlock (i + 1) := by
  rw [brikBlock_succ_of_one_le hi]
  exact List.prefix_append _ _

/-- Prefix coherence of Brik blocks: if `1 ≤ i ≤ j`, then `brikBlock i <+: brikBlock j`. -/
theorem brikBlock_prefix_of_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    brikBlock i <+: brikBlock j := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k hik ih => exact ih.trans (brikBlock_prefix_succ (hi.trans hik))

end BasicProperties

/-! ### 3. The Unique Infinite Binary Brik Word `b` (`brikWord`) -/

section InfiniteBrikWord

/-- For every `n : ℕ`, `n` is strictly less than the length of `brikBlock (n + 1)`. -/
theorem lt_length_brikBlock_succ (n : ℕ) : n < (brikBlock (n + 1)).length := by
  rw [length_brikBlock]
  exact Nat.lt_of_succ_lt (lt_brikLen (Nat.succ_pos n))

/-- The unique right-infinite binary Brik sequence `b : ℕ → Fin 2` whose prefixes of length
`brikLen i` (`i ≥ 1`) are the finite words `brikBlock i`. -/
def brikWord (n : ℕ) : Fin 2 :=
  (brikBlock (n + 1))[n]'(lt_length_brikBlock_succ n)

/-- Definitional unfolding of `brikWord`. -/
theorem brikWord_def (n : ℕ) :
    brikWord n = (brikBlock (n + 1))[n]'(lt_length_brikBlock_succ n) := rfl

private lemma getElem_eq_of_isPrefix {α : Type*} {u v : List α} (h : u <+: v) {k : ℕ}
    (hk : k < u.length) : u[k] = v[k]'(Nat.lt_of_lt_of_le hk h.length_le) := by
  rcases h with ⟨t, rfl⟩
  exact (List.getElem_append_left hk).symm

private lemma getElem_brikBlock_eq_brikWord_of_one_le {i k : ℕ} (hi : 1 ≤ i)
    (hk : k < (brikBlock i).length) : (brikBlock i)[k] = brikWord k := by
  rw [brikWord_def]
  rcases le_total i (k + 1) with hik | hki
  · exact getElem_eq_of_isPrefix (brikBlock_prefix_of_le hi hik) hk
  · exact (getElem_eq_of_isPrefix (brikBlock_prefix_of_le (Nat.succ_pos k) hki)
      (lt_length_brikBlock_succ k)).symm

/-- Every in-bounds entry of `brikBlock i` agrees with `brikWord`. -/
@[simp, grind =]
theorem getElem_brikBlock_eq_brikWord {i k : ℕ} (hk : k < (brikBlock i).length) :
    (brikBlock i)[k] = brikWord k := by
  have hi : 1 ≤ i := by
    cases i with
    | zero => simp at hk
    | succ j => exact Nat.succ_pos j
  exact getElem_brikBlock_eq_brikWord_of_one_le hi hk

/-- Initial symbol `brikWord 0 = 1`. -/
theorem brikWord_zero : brikWord 0 = 1 := rfl

/-- Second symbol `brikWord 1 = 0`. -/
theorem brikWord_one : brikWord 1 = 0 := rfl

/-- Third symbol `brikWord 2 = 1`. -/
theorem brikWord_two : brikWord 2 = 1 := rfl

/-- For every `i ≥ 1`, the prefix of `brikWord` of length `brikLen i` equals `brikBlock i`. -/
theorem infPrefix_brikWord_brikLen {i : ℕ} (hi : 1 ≤ i) :
    List.infPrefix brikWord (brikLen i) = brikBlock i := by
  refine List.ext_getElem (by rw [List.length_infPrefix, length_brikBlock]) fun k hk1 hk2 ↦ ?_
  rw [List.getElem_infPrefix]
  exact (getElem_brikBlock_eq_brikWord_of_one_le hi hk2).symm

/-- Existence and uniqueness characterization of `brikWord`: a sequence `w : ℕ → Fin 2` equals
`brikWord` if and only if every `brikBlock i` (`i ≥ 1`) is the length-`brikLen i` prefix of `w`. -/
theorem eq_brikWord_iff {w : ℕ → Fin 2} :
    w = brikWord ↔ ∀ i : ℕ, 1 ≤ i → List.infPrefix w (brikLen i) = brikBlock i := by
  refine ⟨fun h i hi ↦ h ▸ infPrefix_brikWord_brikLen hi, fun hw ↦ funext fun n ↦ ?_⟩
  have hpref := hw (n + 1) (Nat.succ_pos n)
  have hn : n < brikLen (n + 1) := lt_length_brikBlock_succ n
  have hget := congrArg (·[n]?) hpref
  simp only [List.getElem?_infPrefix, hn, ↓reduceIte,
    List.getElem?_eq_getElem (lt_length_brikBlock_succ n), getElem_brikBlock_eq_brikWord] at hget
  exact Option.some.inj hget

private lemma list_infSlice_eq_infSlice {α : Type*} (w : ℕ → α) (i n : ℕ) :
    List.infSlice w i n = infSlice w i n :=
  (List.infSlice_eq_ofFn w i n).trans (infSlice_def w i n).symm

/-- For every `i ≥ 1`, `brikSuffix i` equals the contiguous slice of `brikWord` starting at `i` of
length `brikLen i - i`. -/
theorem brikSuffix_eq_infSlice {i : ℕ} (hi : 1 ≤ i) :
    brikSuffix i = infSlice brikWord i (brikLen i - i) := by
  rw [brikSuffix_def, ← infPrefix_brikWord_brikLen hi, List.infPrefix_drop,
    list_infSlice_eq_infSlice]

/-- Prefix decomposition across block `i` (`i ≥ 1`): for `0 ≤ t ≤ brikLen i - i`, the prefix of
`brikWord` of length `brikLen i + t` equals `brikBlock i ++ infSlice brikWord i t`. -/
theorem infPrefix_brikWord_brikLen_add {i t : ℕ} (hi : 1 ≤ i) (ht : t ≤ brikLen i - i) :
    List.infPrefix brikWord (brikLen i + t) = brikBlock i ++ infSlice brikWord i t := by
  have hle : brikLen i + t ≤ brikLen (i + 1) := by
    rw [brikLen_succ_eq_add_sub hi]
    omega
  have htake := congrArg (List.take (brikLen i + t))
    (infPrefix_brikWord_brikLen (Nat.le_add_right_of_le hi : 1 ≤ i + 1))
  rw [List.infPrefix_take, Nat.min_eq_left hle, brikBlock_succ_of_one_le hi,
    ← length_brikBlock i, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, length_brikBlock, brikSuffix_eq_infSlice hi, infSlice_take,
    Nat.min_eq_left ht] at htake
  exact htake

/-- Contiguous-slice self-similarity across block `i` (`i ≥ 1`): for `0 ≤ t ≤ brikLen i - i`,
`infSlice brikWord (brikLen i) t = infSlice brikWord i t`. -/
theorem infSlice_brikWord_brikLen {i t : ℕ} (hi : 1 ≤ i) (ht : t ≤ brikLen i - i) :
    infSlice brikWord (brikLen i) t = infSlice brikWord i t := by
  have h1 := infPrefix_brikWord_brikLen_add hi ht
  rw [List.infPrefix_add, infPrefix_brikWord_brikLen hi, list_infSlice_eq_infSlice] at h1
  exact List.append_cancel_left h1

/-- Pointwise self-similarity across block `i` (`i ≥ 1`): for `t < brikLen i - i`,
`brikWord (brikLen i + t) = brikWord (i + t)`. -/
theorem brikWord_brikLen_add {i t : ℕ} (hi : 1 ≤ i) (ht : t < brikLen i - i) :
    brikWord (brikLen i + t) = brikWord (i + t) := by
  have hslice := infSlice_brikWord_brikLen hi (Nat.succ_le_of_lt ht)
  have hget := congrArg (·[t]?) hslice
  rw [List.getElem?_eq_getElem (by rw [length_infSlice]; omega),
    List.getElem?_eq_getElem (by rw [length_infSlice]; omega),
    getElem_infSlice, getElem_infSlice] at hget
  exact Option.some.inj hget

/-- For every `i ≥ 1`, `brikWord (brikLen i - 2) = 0`. -/
theorem brikWord_brikLen_sub_two {i : ℕ} (hi : 1 ≤ i) : brikWord (brikLen i - 2) = 0 := by
  have hk : brikLen i - 2 < (brikBlock i).length := by
    rw [length_brikBlock]; have := le_brikLen_of_one_le hi; omega
  rw [← getElem_brikBlock_eq_brikWord hk]
  exact getElem_brikBlock_brikLen_sub_two hi

/-- For every `i ≥ 1`, `brikWord (brikLen i - 1) = 1`. -/
theorem brikWord_brikLen_sub_one {i : ℕ} (hi : 1 ≤ i) : brikWord (brikLen i - 1) = 1 := by
  have hk : brikLen i - 1 < (brikBlock i).length := by
    rw [length_brikBlock]; have := le_brikLen_of_one_le hi; omega
  rw [← getElem_brikBlock_eq_brikWord hk]
  exact getElem_brikBlock_brikLen_sub_one hi

/-- Equivalence between membership in `oneSidedWordFactors brikWord` and `List.IsFactorOfInf`. -/
theorem mem_oneSidedWordFactors_brikWord_iff_isFactorOfInf {u : List (Fin 2)} :
    u ∈ oneSidedWordFactors brikWord ↔ List.IsFactorOfInf u brikWord := by
  simp only [mem_oneSidedWordFactors_iff, List.isFactorOfInf_iff, list_infSlice_eq_infSlice]

/-- A finite binary word is a factor of `brikWord` (`List.IsFactorOfInf`) if and only if it occurs
as a contiguous infix of `brikBlock i` for some `i ≥ 1`. -/
theorem isFactorOfInf_brikWord_iff {u : List (Fin 2)} :
    List.IsFactorOfInf u brikWord ↔ ∃ i ≥ 1, u <:+: brikBlock i := by
  rw [List.isFactorOfInf_iff_exists_infix_infPrefix]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, Nat.succ_pos n, ?_⟩, fun ⟨i, hi, hu⟩ ↦ ⟨brikLen i, ?_⟩⟩
  · have hle : n ≤ brikLen (n + 1) := (lt_length_brikBlock_succ n).le
    have hpref := List.infPrefix_prefix_of_le (w := brikWord) hle
    rw [infPrefix_brikWord_brikLen (Nat.succ_pos n)] at hpref
    exact hn.trans hpref.isInfix
  · rwa [infPrefix_brikWord_brikLen hi]

/-- A finite binary word belongs to `oneSidedWordFactors brikWord` if and only if it occurs as an
infix of `brikBlock i` for some `i ≥ 1`. -/
theorem mem_oneSidedWordFactors_brikWord_iff {u : List (Fin 2)} :
    u ∈ oneSidedWordFactors brikWord ↔ ∃ i ≥ 1, u <:+: brikBlock i := by
  rw [mem_oneSidedWordFactors_brikWord_iff_isFactorOfInf, isFactorOfInf_brikWord_iff]

end InfiniteBrikWord

/-! ### 4. Good Indices and Closure Under `i ↦ brikLen i` -/

section GoodIndices

/-- An index `i ≥ 1` is *good* if `brikBlock i` has a border of length `i`, meaning its length-`i`
prefix `(brikBlock i).take i` equals its length-`i` suffix `(brikBlock i).drop (brikLen i - i)`. -/
def IsGoodBrikIndex (i : ℕ) : Prop :=
  1 ≤ i ∧ (brikBlock i).take i = (brikBlock i).drop (brikLen i - i)

/-- Definitional unfolding of `IsGoodBrikIndex`. -/
theorem isGoodBrikIndex_def (i : ℕ) :
    IsGoodBrikIndex i = (1 ≤ i ∧ (brikBlock i).take i = (brikBlock i).drop (brikLen i - i)) := rfl

@[simp, grind =]
theorem isGoodBrikIndex_iff {i : ℕ} :
    IsGoodBrikIndex i ↔ 1 ≤ i ∧ (brikBlock i).take i = (brikBlock i).drop (brikLen i - i) :=
  Iff.rfl

/-- Every good index satisfies `1 ≤ i`. -/
theorem IsGoodBrikIndex.one_le {i : ℕ} (hi : IsGoodBrikIndex i) : 1 ≤ i := hi.1

/-- The index `1` is good (`B₁ = [1, 0, 1]` begins and ends with `[1]`). -/
theorem isGoodBrikIndex_one : IsGoodBrikIndex 1 := by
  rw [isGoodBrikIndex_iff]
  decide

/-- Non-tautology check: the index `2` is not good (`B₂ = [1, 0, 1, 0, 1]` begins with `[1, 0]`
and ends with `[0, 1]`). -/
theorem not_isGoodBrikIndex_two : ¬ IsGoodBrikIndex 2 := by
  rw [isGoodBrikIndex_iff]
  decide

/-- For every good index `i`, `(brikBlock i).take i` is a proper bifix (`List.IsProperBifix`) of
`brikBlock i`. -/
theorem IsGoodBrikIndex.isProperBifix_take {i : ℕ} (hi : IsGoodBrikIndex i) :
    List.IsProperBifix ((brikBlock i).take i) (brikBlock i) := by
  have hi1 : 1 ≤ i := hi.1
  have hlt : i < (brikBlock i).length := by
    rw [length_brikBlock]
    exact lt_brikLen hi1
  have hlen : ((brikBlock i).take i).length = i := List.length_take_of_le hlt.le
  rw [List.isProperBifix_iff_take_eq_drop, hlen, length_brikBlock]
  exact ⟨by omega, lt_brikLen hi1, rfl, hi.2.symm⟩

/-- If `i` is a good index, then `brikBlock i` is a suffix of `brikBlock s` for every `s > i`. -/
theorem brikBlock_isSuffix_of_gt_of_isGoodBrikIndex {i s : ℕ}
    (hi : IsGoodBrikIndex i) (hs : i < s) :
    brikBlock i <:+ brikBlock s := by
  rcases hi with ⟨hi1, hgood⟩
  have hs' : i + 1 ≤ s := hs
  clear hs
  induction s, hs' using Nat.le_induction with
  | base =>
    refine ⟨(brikBlock i).take (brikLen i - i), ?_⟩
    calc (brikBlock i).take (brikLen i - i) ++ brikBlock i
      _ = (brikBlock i).take (brikLen i - i) ++ ((brikBlock i).take i ++ (brikBlock i).drop i) := by
          rw [List.take_append_drop]
      _ = (brikBlock i).take (brikLen i - i) ++
            ((brikBlock i).drop (brikLen i - i) ++ (brikBlock i).drop i) := by
          rw [hgood]
      _ = ((brikBlock i).take (brikLen i - i) ++ (brikBlock i).drop (brikLen i - i)) ++
            (brikBlock i).drop i := by
          rw [List.append_assoc]
      _ = brikBlock i ++ brikSuffix i := by
          rw [List.take_append_drop, brikSuffix_def]
      _ = brikBlock (i + 1) := (brikBlock_succ_of_one_le hi1).symm
  | succ k hik ih =>
    have hk1 : 1 ≤ k := by omega
    rcases ih with ⟨l, hl⟩
    have hpow_i : i ≤ 2 ^ (i - 1) := by
      have := Nat.lt_two_pow_self (n := i - 1)
      omega
    have hpow_ik : 2 ^ i ≤ 2 ^ (k - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have htwo_pow_i : 2 ^ i = 2 * 2 ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hlen_le : k ≤ l.length := by
      have h1 := congrArg List.length hl
      rw [List.length_append, length_brikBlock, length_brikBlock,
        brikLen_eq hi1, brikLen_eq hk1] at h1
      omega
    have hsuff : brikBlock i <:+ brikSuffix k := by
      refine ⟨l.drop k, ?_⟩
      rw [brikSuffix_def, ← hl, List.drop_append_of_le_length hlen_le]
    rw [brikBlock_succ_of_one_le hk1]
    exact hsuff.trans (List.suffix_append _ _)

/-- If `i` is a good index, then `brikLen i` is also a good index. -/
theorem isGoodBrikIndex_brikLen {i : ℕ} (hi : IsGoodBrikIndex i) :
    IsGoodBrikIndex (brikLen i) := by
  have hi1 : 1 ≤ i := hi.1
  have hlt : i < brikLen i := lt_brikLen hi1
  refine ⟨by omega, ?_⟩
  rcases brikBlock_prefix_of_le hi1 hlt.le with ⟨r, hr⟩
  rcases brikBlock_isSuffix_of_gt_of_isGoodBrikIndex hi hlt with ⟨l, hl⟩
  have htake : (brikBlock (brikLen i)).take (brikLen i) = brikBlock i := by
    rw [← hr, ← length_brikBlock i, List.take_left]
  have hdrop : (brikBlock (brikLen i)).drop (brikLen (brikLen i) - brikLen i) = brikBlock i := by
    have hlen : l.length + brikLen i = brikLen (brikLen i) := by
      have := congrArg List.length hl
      rwa [List.length_append, length_brikBlock, length_brikBlock] at this
    rw [show brikLen (brikLen i) - brikLen i = l.length by omega, ← hl, List.drop_left]
  rw [htake, hdrop]

end GoodIndices

/-! ### 5. Good-Index Tower and Recurrence of `brikWord` -/

section Recurrence

/-- The iterated length tower `q₀ = 1`, `qₖ₊₁ = brikLen qₖ` of good Brik indices. -/
def brikGoodTower : ℕ → ℕ
  | 0 => 1
  | k + 1 => brikLen (brikGoodTower k)

/-- Definitional unfolding of `brikGoodTower` by cases. -/
theorem brikGoodTower_def (k : ℕ) :
    brikGoodTower k = match k with
      | 0 => 1
      | j + 1 => brikLen (brikGoodTower j) := by
  cases k <;> rfl

@[simp, grind =]
theorem brikGoodTower_zero : brikGoodTower 0 = 1 := rfl

@[simp, grind =]
theorem brikGoodTower_succ (k : ℕ) : brikGoodTower (k + 1) = brikLen (brikGoodTower k) := rfl

/-- Every term `brikGoodTower k` of the iterated length tower is a good Brik index. -/
theorem isGoodBrikIndex_brikGoodTower (k : ℕ) : IsGoodBrikIndex (brikGoodTower k) := by
  induction k with
  | zero => exact isGoodBrikIndex_one
  | succ j ih => exact isGoodBrikIndex_brikLen ih

/-- Every term `brikGoodTower k` satisfies `1 ≤ brikGoodTower k`. -/
theorem one_le_brikGoodTower (k : ℕ) : 1 ≤ brikGoodTower k :=
  (isGoodBrikIndex_brikGoodTower k).1

/-- The good-index tower `brikGoodTower` is strictly increasing. -/
theorem brikGoodTower_strictMono : StrictMono brikGoodTower :=
  strictMono_nat_of_lt_succ fun k ↦ lt_brikLen (one_le_brikGoodTower k)

/-- The infinite binary Brik word `brikWord` is recurrent (`IsRecurrentOneSided`). -/
theorem isRecurrentOneSided_brikWord : IsRecurrentOneSided brikWord := by
  rw [isRecurrentOneSided_iff]
  intro u hu N
  obtain ⟨m, hm1, hum⟩ := mem_oneSidedWordFactors_brikWord_iff.mp hu
  let k := max m N
  let q := brikGoodTower k
  have hkq : k ≤ q := brikGoodTower_strictMono.id_le k
  have hmq : m ≤ q := (le_max_left m N).trans hkq
  have hNq : N ≤ q := (le_max_right m N).trans hkq
  have hq_good : IsGoodBrikIndex q := isGoodBrikIndex_brikGoodTower k
  have hq1 : 1 ≤ q := hq_good.1
  have h_in_q : u <:+: brikBlock q := hum.trans (brikBlock_prefix_of_le hm1 hmq).isInfix
  rcases h_in_q with ⟨s, t, hst⟩
  let L := brikLen q
  have hqL : q < L := lt_brikLen hq1
  have hL1 : 1 ≤ L := by omega
  rcases brikBlock_isSuffix_of_gt_of_isGoodBrikIndex hq_good hqL with ⟨p, hp⟩
  have hp_len : p.length = brikLen L - L := by
    have h1 := congrArg List.length hp
    rw [List.length_append, length_brikBlock, length_brikBlock] at h1
    omega
  have hp_ge_N : N ≤ p.length := by
    have hpow : L ≤ 2 ^ (L - 1) := by
      have := Nat.lt_two_pow_self (n := L - 1)
      omega
    have hL_eq := brikLen_eq hL1
    omega
  refine ⟨(p ++ s).length, by rw [List.length_append]; omega, ?_⟩
  have hblock : (p ++ s) ++ (u ++ t) = List.infPrefix brikWord (brikLen L) := by
    rw [infPrefix_brikWord_brikLen hL1, ← hp, ← hst]
    simp only [List.append_assoc]
  have hlen_u : u.length ≤ brikLen L - (p ++ s).length := by
    have h1 := congrArg List.length hblock
    simp only [List.length_append, List.length_infPrefix] at h1 ⊢
    omega
  have hslice := congrArg (fun l ↦ (l.drop (p ++ s).length).take u.length) hblock.symm
  simpa only [List.infPrefix_drop, list_infSlice_eq_infSlice, infSlice_take,
    Nat.min_eq_left hlen_u, List.drop_left, List.take_left] using hslice

end Recurrence

end Papers.arxiv_2605_07542
