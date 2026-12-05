module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Gallesco, Caio Teodore Genovese
   Huss Oliveira, Daniel Yasumasa Takahashi, "Reduction and classification of higher-order
   Markov chains", arXiv:2601.06674 (v2), https://arxiv.org/abs/2601.06674, DOI:
   https://doi.org/10.1016/j.spl.2026.110787. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import TauCeti.Probability.Kernel.Matrix.Basic
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Skeletons and Skeleton Matrices of Higher-Order Markov Chains

This module formalizes finite-word combinatorics, $m$-th order Markov transition kernels, the
canonical first-order reduction on $A^m$ together with its sample-path conditional-probability laws,
the skeleton $\mathcal{S}$ and skeleton order $K$, and the Boolean skeleton matrix $\mathbb{M}$ and
admissible word set $\mathcal{A}$ from C. Gallesco, C. T. Genovese Huss Oliveira, and
D. Y. Takahashi, *Reduction and classification of higher-order Markov chains*
(`arXiv:2601.06674v2`).

## Main declarations

* `Papers.arxiv_2601_06674.prefixWord`, `Papers.arxiv_2601_06674.suffixWord`,
  `Papers.arxiv_2601_06674.joinPrefix`, `Papers.arxiv_2601_06674.joinSuffix`,
  `Papers.arxiv_2601_06674.windowWord`, `Papers.arxiv_2601_06674.shiftAppend`,
  `Papers.arxiv_2601_06674.wordSuffixList`, `Papers.arxiv_2601_06674.joinListSuffix`: slices,
  concatenations, sliding windows, one-step shift-appends, and suffix lists on $A^m$.
* `Papers.arxiv_2601_06674.IsOrderMarkovKernel`, `Papers.arxiv_2601_06674.reducedMatrix`,
  `Papers.arxiv_2601_06674.reducedKernel`, `Papers.arxiv_2601_06674.orderMarkovCoord`,
  `Papers.arxiv_2601_06674.orderMarkovCoord_cond_eq`,
  `Papers.arxiv_2601_06674.orderMarkovCoord_cond_fullPast_eq`: $m$-th order transition kernels,
  their reduced first-order stochastic matrix $\mathbb{P}$ and Markov kernel on $A^m$, and the
  sample-path $m$-step and full-past conditional probability laws for $n \ge m - 1$.
* `Papers.arxiv_2601_06674.IsSuffixDetermined`, `Papers.arxiv_2601_06674.contextOrder`,
  `Papers.arxiv_2601_06674.maxContextOrder`, `Papers.arxiv_2601_06674.skeleton`,
  `Papers.arxiv_2601_06674.skeletonOrder`: minimal context orders $\tau(x, a), \tau_x \in
  \{0, \dots, m - 1\}$, the skeleton $\mathcal{S}$, and the skeleton order $K = 1 + \sup_x \tau_x
  \in \{1, \dots, m\}$.
* `Papers.arxiv_2601_06674.skeletonMatrix`, `Papers.arxiv_2601_06674.admissibleWords`,
  `Papers.arxiv_2601_06674.reducedMatrix_pos_iff_skeletonMatrix_eq_one`,
  `Papers.arxiv_2601_06674.skeletonMatrix_pow_eq_one_of_reducedMatrix_pow_pos`,
  `Papers.arxiv_2601_06674.mem_admissibleWords_of_reducedMatrix_pow_pos`,
  `Papers.arxiv_2601_06674.reducedMatrix_pow_pos_of_skeletonMatrix_pow_eq_one`: Boolean skeleton
  matrix $\mathbb{M} \in \mathbb{B}^{A^K \times A^K}$, admissible set $\mathcal{A}$, and exact
  step and path correspondence with positive entries of powers of $\mathbb{P}$.

## Source correspondence

* `main.tex` lines 73–81:
  `Papers.arxiv_2601_06674.IsOrderMarkovKernel`, `Papers.arxiv_2601_06674.reducedMatrix`,
  `Papers.arxiv_2601_06674.reducedKernel`, `Papers.arxiv_2601_06674.orderMarkovCoord`,
  `Papers.arxiv_2601_06674.orderMarkovCoord_cond_eq`,
  `Papers.arxiv_2601_06674.orderMarkovCoord_cond_fullPast_eq`, and word operators.
* `main.tex` Definition 1 (lines 89–98):
  `Papers.arxiv_2601_06674.IsSuffixDetermined`, `Papers.arxiv_2601_06674.contextOrder`,
  `Papers.arxiv_2601_06674.maxContextOrder`, `Papers.arxiv_2601_06674.skeleton`,
  `Papers.arxiv_2601_06674.skeletonOrder`.
* `main.tex` Definition 2 and admissible set $\mathcal{A}$
  (lines 108–123): `Papers.arxiv_2601_06674.skeletonMatrix`,
  `Papers.arxiv_2601_06674.admissibleWords`, and path correspondence theorems.
-/

public section

namespace Papers.arxiv_2601_06674

open MeasureTheory
open scoped ENNReal NNReal Matrix
open scoped Papers.arxiv_2601_06674

/-! ### Words, slices, concatenation, shift-append, and suffix lists -/

section Words

variable {A : Type*}

/-- Length-`k` prefix $(x_1, \dots, x_k)$ of an `m`-word `x : Fin m → A`. -/
def prefixWord {m k : ℕ} (hk : k ≤ m) (x : Fin m → A) : Fin k → A :=
  fun j ↦ x ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩

theorem prefixWord_def {m k : ℕ} (hk : k ≤ m) (x : Fin m → A) :
    prefixWord hk x = fun j : Fin k ↦ x ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ := by
      unfold prefixWord; rfl

@[simp]
theorem prefixWord_apply {m k : ℕ} (hk : k ≤ m) (x : Fin m → A) (j : Fin k) :
    prefixWord hk x j = x ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ := by unfold prefixWord; rfl

@[simp]
theorem prefixWord_self {m : ℕ} (hm : m ≤ m) (x : Fin m → A) :
    prefixWord hm x = x := by unfold prefixWord; rfl

/-- Length-`k` suffix $(x_{m-k+1}, \dots, x_m)$ of an `m`-word `x : Fin m → A`. -/
def suffixWord {m k : ℕ} (hk : k ≤ m) (x : Fin m → A) : Fin k → A :=
  fun j ↦ x ⟨m - k + j.1, by omega⟩

theorem suffixWord_def {m k : ℕ} (hk : k ≤ m) (x : Fin m → A) :
    suffixWord hk x = fun j : Fin k ↦ x ⟨m - k + j.1, by omega⟩ := by unfold suffixWord; rfl

@[simp]
theorem suffixWord_apply {m k : ℕ} (hk : k ≤ m) (x : Fin m → A) (j : Fin k) :
    suffixWord hk x j = x ⟨m - k + j.1, by omega⟩ := by unfold suffixWord; rfl

@[simp]
theorem suffixWord_self {m : ℕ} (hm : m ≤ m) (x : Fin m → A) :
    suffixWord hm x = x := by funext j; simp

/-- Taking a length-`i` suffix of a length-`k` suffix of `x` yields the length-`i` suffix of `x`. -/
theorem suffixWord_suffixWord {m i k : ℕ} (hik : i ≤ k) (hkm : k ≤ m) (x : Fin m → A) :
    suffixWord hik (suffixWord hkm x) = suffixWord (hik.trans hkm) x := by
  funext j; simp only [suffixWord_apply]; exact congrArg x (Fin.ext (by dsimp; omega))

/-- Concatenation `u ++ v : Fin m → A` of a length-`K` prefix `u` and a length-`(m - K)` suffix
`v`. -/
def joinPrefix {m K : ℕ} (hK : K ≤ m) (u : Fin K → A) (v : Fin (m - K) → A) : Fin m → A :=
  fun j ↦ if hj : j.1 < K then u ⟨j.1, hj⟩ else v ⟨j.1 - K, by omega⟩

theorem joinPrefix_def {m K : ℕ} (hK : K ≤ m) (u : Fin K → A) (v : Fin (m - K) → A) :
    joinPrefix hK u v =
      fun j : Fin m ↦ if hj : j.1 < K then u ⟨j.1, hj⟩ else v ⟨j.1 - K, by omega⟩ := by
  unfold joinPrefix; rfl

@[simp]
theorem prefixWord_joinPrefix {m K : ℕ} (hK : K ≤ m) (u : Fin K → A) (v : Fin (m - K) → A) :
    prefixWord hK (joinPrefix hK u v) = u := by funext j; simp [joinPrefix, j.2]

@[simp]
theorem suffixWord_sub_joinPrefix {m K : ℕ} (hK : K ≤ m) (u : Fin K → A) (v : Fin (m - K) → A) :
    suffixWord (Nat.sub_le m K) (joinPrefix hK u v) = v := by
  funext j; simp only [suffixWord_apply, joinPrefix]
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  exact congrArg v (Fin.ext (by dsimp; omega))

@[simp]
theorem joinPrefix_prefixWord_suffixWord {m K : ℕ} (hK : K ≤ m) (x : Fin m → A) :
    joinPrefix hK (prefixWord hK x) (suffixWord (Nat.sub_le m K) x) = x := by
  funext j; simp only [joinPrefix]; split_ifs with hj
  · rfl
  · simp only [suffixWord_apply]; exact congrArg x (Fin.ext (by dsimp; omega))

/-- Concatenation `joinPrefix hK` is jointly injective in its prefix and suffix arguments. -/
theorem joinPrefix_injective {m K : ℕ} (hK : K ≤ m) :
    Function.Injective2 (joinPrefix (A := A) hK) := by
  intro u₁ u₂ v₁ v₂ h
  exact ⟨by simpa only [prefixWord_joinPrefix] using congrArg (prefixWord hK) h,
    by simpa only [suffixWord_sub_joinPrefix] using congrArg (suffixWord (Nat.sub_le m K)) h⟩

/-- Concatenation `y ++ u : Fin m → A` of a length-`(m - i)` prefix `y` and a length-`i` suffix
`u`. -/
def joinSuffix {m i : ℕ} (hi : i ≤ m) (y : Fin (m - i) → A) (u : Fin i → A) : Fin m → A :=
  fun j ↦ if hj : j.1 < m - i then y ⟨j.1, hj⟩ else u ⟨j.1 - (m - i), by omega⟩

theorem joinSuffix_def {m i : ℕ} (hi : i ≤ m) (y : Fin (m - i) → A) (u : Fin i → A) :
    joinSuffix hi y u =
      fun j : Fin m ↦
        if hj : j.1 < m - i then y ⟨j.1, hj⟩ else u ⟨j.1 - (m - i), by omega⟩ := by
  unfold joinSuffix; rfl

@[simp]
theorem suffixWord_joinSuffix {m i : ℕ} (hi : i ≤ m) (y : Fin (m - i) → A) (u : Fin i → A) :
    suffixWord hi (joinSuffix hi y u) = u := by
  funext j; simp only [suffixWord_apply, joinSuffix]
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  exact congrArg u (Fin.ext (by dsimp; omega))

@[simp]
theorem prefixWord_sub_joinSuffix {m i : ℕ} (hi : i ≤ m) (y : Fin (m - i) → A) (u : Fin i → A) :
    prefixWord (Nat.sub_le m i) (joinSuffix hi y u) = y := by funext j; simp [joinSuffix, j.2]

@[simp]
theorem joinSuffix_prefixWord_suffixWord {m i : ℕ} (hi : i ≤ m) (x : Fin m → A) :
    joinSuffix hi (prefixWord (Nat.sub_le m i) x) (suffixWord hi x) = x := by
  funext j; simp only [joinSuffix]; split_ifs with hj
  · rfl
  · simp only [suffixWord_apply]; exact congrArg x (Fin.ext (by dsimp; omega))

@[simp]
theorem joinSuffix_zero {m : ℕ} (h0 : 0 ≤ m) (y : Fin (m - 0) → A) (u : Fin 0 → A) :
    joinSuffix h0 y u = y := by funext j; simp [joinSuffix, j.2]

@[simp]
theorem joinSuffix_self {m : ℕ} (hm : m ≤ m) (y : Fin (m - m) → A) (u : Fin m → A) :
    joinSuffix hm y u = u := by funext j; simp [joinSuffix]

/-- Relation between `joinSuffix` and `joinPrefix` via the index identity `m - (m - i) = i`. -/
theorem joinSuffix_eq_joinPrefix {m i : ℕ} (hi : i ≤ m) (y : Fin (m - i) → A) (u : Fin i → A) :
    joinSuffix hi y u =
      joinPrefix (Nat.sub_le m i) y (u ∘ Fin.cast (Nat.sub_sub_self hi)) := by
  funext j; simp only [joinSuffix, joinPrefix]; split_ifs with hj <;> rfl

/-- Length-`K` sliding window $(x_{t+1}, \dots, x_{t+K})$ of `x : Fin m → A` starting at offset
`t : Fin (m - K + 1)`. -/
def windowWord {m K : ℕ} (hK : K ≤ m) (x : Fin m → A) (t : Fin (m - K + 1)) : Fin K → A :=
  fun j ↦ x ⟨t.1 + j.1, by omega⟩

theorem windowWord_def {m K : ℕ} (hK : K ≤ m) (x : Fin m → A) (t : Fin (m - K + 1)) :
    windowWord hK x t = fun j : Fin K ↦ x ⟨t.1 + j.1, by omega⟩ := by unfold windowWord; rfl

@[simp]
theorem windowWord_apply {m K : ℕ} (hK : K ≤ m) (x : Fin m → A) (t : Fin (m - K + 1)) (j : Fin K) :
    windowWord hK x t j = x ⟨t.1 + j.1, by omega⟩ := by unfold windowWord; rfl

@[simp]
theorem windowWord_zero {m K : ℕ} (hK : K ≤ m) (x : Fin m → A) :
    windowWord hK x 0 = prefixWord hK x := by funext j; simp

@[simp]
theorem windowWord_last {m K : ℕ} (hK : K ≤ m) (x : Fin m → A) :
    windowWord hK x ⟨m - K, by omega⟩ = suffixWord hK x := by funext j; simp

/-- Shift a `k`-word `u : Fin k → A` left by one coordinate and append `a : A` at the right end. -/
def shiftAppend {k : ℕ} (u : Fin k → A) (a : A) : Fin k → A :=
  fun j ↦ if h : j.1 + 1 < k then u ⟨j.1 + 1, h⟩ else a

theorem shiftAppend_def {k : ℕ} (u : Fin k → A) (a : A) :
    shiftAppend u a = fun j : Fin k ↦ if h : j.1 + 1 < k then u ⟨j.1 + 1, h⟩ else a := by
  unfold shiftAppend; rfl

@[simp]
theorem shiftAppend_apply_lt {k : ℕ} (u : Fin k → A) (a : A) (j : Fin k) (hj : j.1 + 1 < k) :
    shiftAppend u a j = u ⟨j.1 + 1, hj⟩ :=
  dite_eq_left_of_eq_true (eq_true hj)

@[simp]
theorem shiftAppend_apply_last {k : ℕ} (hk : 1 ≤ k) (u : Fin k → A) (a : A) :
    shiftAppend u a ⟨k - 1, by omega⟩ = a :=
  dite_eq_right_of_eq_false (eq_false (by dsimp; omega))

/-- For `1 ≤ k`, `shiftAppend u` is injective in the appended symbol `a : A`. -/
theorem shiftAppend_right_injective {k : ℕ} (hk : 1 ≤ k) (u : Fin k → A) :
    Function.Injective (shiftAppend u) := by
  intro a₁ a₂ h
  have hlast := congrFun h ⟨k - 1, Nat.sub_one_lt_of_le hk le_rfl⟩
  simpa only [shiftAppend_apply_last hk] using hlast

@[simp]
theorem suffixWord_shiftAppend {m k : ℕ} (hk : k ≤ m) (x : Fin m → A) (a : A) :
    suffixWord hk (shiftAppend x a) = shiftAppend (suffixWord hk x) a := by
  funext j; simp only [suffixWord_apply, shiftAppend]; by_cases hj : j.1 + 1 < k
  · rw [dite_eq_left_of_eq_true (eq_true (by omega)), dite_eq_left_of_eq_true (eq_true hj)]
    exact congrArg x (Fin.ext (by dsimp; omega))
  · rw [dite_eq_right_of_eq_false (eq_false (by omega)),
      dite_eq_right_of_eq_false (eq_false hj)]

/-- Advancing a length-`K` sliding window by one step shifts it left and appends `x (K + t)`. -/
theorem windowWord_succ {m K : ℕ} (hK : K ≤ m) (x : Fin m → A) (t : Fin (m - K)) :
    windowWord hK x ⟨t.1 + 1, by omega⟩ =
      shiftAppend (windowWord hK x ⟨t.1, by omega⟩) (x ⟨K + t.1, by omega⟩) := by
  funext j; simp only [windowWord_apply, shiftAppend]
  split_ifs with hj <;> exact congrArg x (Fin.ext (by dsimp; omega))

private lemma shiftAppend_chain_coord_eq {m d : ℕ} {w : Fin (d + 1) → (Fin m → A)}
    (hsh : ∀ t : Fin d, ∃ a : A, shiftAppend (w ⟨t.1, by omega⟩) a = w ⟨t.1 + 1, by omega⟩) :
    ∀ (s t : ℕ) (_ : t + s ≤ d) (i : ℕ) (hi : i + s < m),
      w ⟨t, by omega⟩ ⟨i + s, hi⟩ = w ⟨t + s, by omega⟩ ⟨i, by omega⟩
  | 0, _, _, _, _ => rfl
  | s + 1, t, hts, i, hi => by
    obtain ⟨a, ha⟩ := hsh ⟨t, by omega⟩
    have hi_lt : (⟨i + s, by omega⟩ : Fin m).1 + 1 < m := by dsimp; omega
    have hstep : w ⟨t + 1, by omega⟩ ⟨i + s, by omega⟩ = w ⟨t, by omega⟩ ⟨i + s + 1, hi⟩ := by
      rw [← ha, shiftAppend_apply_lt _ _ _ hi_lt]
    calc
      w ⟨t, by omega⟩ ⟨i + (s + 1), hi⟩ = w ⟨t + 1, by omega⟩ ⟨i + s, by omega⟩ := hstep.symm
      _ = w ⟨t + 1 + s, by omega⟩ ⟨i, by omega⟩ :=
        shiftAppend_chain_coord_eq hsh s (t + 1) (by omega) i (by omega)
      _ = w ⟨t + (s + 1), by omega⟩ ⟨i, by omega⟩ := by
        rw [show (⟨t + 1 + s, by omega⟩ : Fin (d + 1)) = ⟨t + (s + 1), by omega⟩ from
          Fin.ext (by dsimp; omega)]

/-- Length-`i` suffix of `x : Fin m → A` converted to a `List A` via `List.ofFn`. -/
def wordSuffixList {m : ℕ} (i : ℕ) (x : Fin m → A) : List A :=
  (List.ofFn x).drop (m - i)

theorem wordSuffixList_def {m : ℕ} (i : ℕ) (x : Fin m → A) :
    wordSuffixList i x = (List.ofFn x).drop (m - i) := by unfold wordSuffixList; rfl

@[simp]
theorem wordSuffixList_zero {m : ℕ} (x : Fin m → A) :
    wordSuffixList 0 x = [] := by simp [wordSuffixList]

@[simp]
theorem wordSuffixList_length {m i : ℕ} (hi : i ≤ m) (x : Fin m → A) :
    (wordSuffixList i x).length = i := by
  simp only [wordSuffixList, List.length_drop, List.length_ofFn]; exact Nat.sub_sub_self hi

/-- When `i ≤ m`, `wordSuffixList i x` coincides with `List.ofFn (suffixWord hi x)`. -/
theorem wordSuffixList_eq_ofFn_suffixWord {m i : ℕ} (hi : i ≤ m) (x : Fin m → A) :
    wordSuffixList i x = List.ofFn (suffixWord hi x) := by
  apply List.ext_getElem
  · simp [hi]
  · intro k hk₁ hk₂; simp [wordSuffixList]

/-- Extending `wordSuffixList i x` to length `i + 1` prepends `x (m - 1 - i)`. -/
theorem wordSuffixList_succ {m i : ℕ} (hi : i < m) (x : Fin m → A) :
    wordSuffixList (i + 1) x = x ⟨m - 1 - i, by omega⟩ :: wordSuffixList i x := by
  simp only [wordSuffixList]
  have hlt : m - 1 - i < (List.ofFn x).length := by rw [List.length_ofFn]; omega
  rw [show m - (i + 1) = m - 1 - i by omega, ← show m - 1 - i + 1 = m - i by omega,
    List.drop_eq_getElem_cons hlt]
  simp

/-- Prepend a prefix `z : Fin (m - w.length) → A` to a list `w : List A` of length at most `m` to
obtain an `m`-word `Fin m → A`. -/
def joinListSuffix {m : ℕ} (w : List A) (hw : w.length ≤ m) (z : Fin (m - w.length) → A) :
    Fin m → A :=
  joinSuffix hw z w.get

theorem joinListSuffix_def {m : ℕ} (w : List A) (hw : w.length ≤ m) (z : Fin (m - w.length) → A) :
    joinListSuffix w hw z = joinSuffix hw z w.get := by unfold joinListSuffix; rfl

@[simp]
theorem wordSuffixList_joinListSuffix {m : ℕ} (w : List A) (hw : w.length ≤ m)
    (z : Fin (m - w.length) → A) :
    wordSuffixList w.length (joinListSuffix w hw z) = w := by
  rw [wordSuffixList_eq_ofFn_suffixWord hw, joinListSuffix, suffixWord_joinSuffix, List.ofFn_get]

/-- Rewriting `joinListSuffix (wordSuffixList i x)` in terms of `joinSuffix` and `suffixWord`. -/
theorem joinListSuffix_wordSuffixList {m i : ℕ} (hi : i ≤ m) (x : Fin m → A)
    (z : Fin (m - (wordSuffixList i x).length) → A) :
    joinListSuffix (wordSuffixList i x) (by simp [hi]) z =
      joinSuffix hi (fun j ↦ z ⟨j, by simp [hi]⟩) (suffixWord hi x) := by
  funext j; simp only [joinListSuffix, joinSuffix, wordSuffixList_length hi]
  split_ifs with hj
  · rfl
  · simp [wordSuffixList_eq_ofFn_suffixWord hi]

end Words

/-! ### $m$-th order Markov kernels, reduced matrix $\mathbb{P}$, and sample-path conditional law -/

section OrderMarkovKernel

variable {A : Type*} [Fintype A] {m : ℕ}

/-- An $m$-th order Markov transition kernel $p : A^m \times A \to \mathbb{R}$ on a finite alphabet
`A`: every entry is nonnegative and each row sums to `1`. -/
def IsOrderMarkovKernel (p : (Fin m → A) → A → ℝ) : Prop :=
  (∀ x a, 0 ≤ p x a) ∧ ∀ x, ∑ a : A, p x a = 1

theorem isOrderMarkovKernel_def (p : (Fin m → A) → A → ℝ) :
    IsOrderMarkovKernel p ↔ (∀ x a, 0 ≤ p x a) ∧ ∀ x, ∑ a : A, p x a = 1 := by
  unfold IsOrderMarkovKernel; rfl

/-- Every transition probability of an `IsOrderMarkovKernel` is nonnegative. -/
theorem IsOrderMarkovKernel.nonneg {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (x : Fin m → A) (a : A) : 0 ≤ p x a :=
  hp.1 x a

/-- For every context `x : Fin m → A`, the transition probabilities `p x a` sum to `1`. -/
theorem IsOrderMarkovKernel.sum_eq_one {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (x : Fin m → A) : ∑ a : A, p x a = 1 :=
  hp.2 x

/-- Every transition probability of an `IsOrderMarkovKernel` is at most `1`. -/
theorem IsOrderMarkovKernel.le_one {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (x : Fin m → A) (a : A) : p x a ≤ 1 := by
  rw [← hp.sum_eq_one x]
  exact Finset.single_le_sum (fun b _ ↦ hp.nonneg x b) (Finset.mem_univ a)

/-- From every context `x : Fin m → A`, at least one transition has strictly positive
probability. -/
theorem IsOrderMarkovKernel.exists_pos {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (x : Fin m → A) : ∃ a : A, 0 < p x a := by
  by_contra! hle
  have hsum : ∑ a : A, p x a ≤ 0 := Finset.sum_nonpos fun a _ ↦ hle a
  linarith [hp.sum_eq_one x]

end OrderMarkovKernel

section ReducedMatrix

variable {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

/-- First-order transition matrix $\mathbb{P}$ on $A^m$ associated with an $m$-th order transition
kernel `p`. -/
def reducedMatrix (p : (Fin m → A) → A → ℝ) : Matrix (Fin m → A) (Fin m → A) ℝ :=
  Matrix.of fun x y ↦ ∑ a : A, if shiftAppend x a = y then p x a else 0

theorem reducedMatrix_def (p : (Fin m → A) → A → ℝ) (x y : Fin m → A) :
    reducedMatrix p x y = ∑ a : A, if shiftAppend x a = y then p x a else 0 := by
  unfold reducedMatrix; rfl

@[simp]
theorem reducedMatrix_shiftAppend (hm : 1 ≤ m) (p : (Fin m → A) → A → ℝ) (x : Fin m → A) (a : A) :
    reducedMatrix p x (shiftAppend x a) = p x a := by
  simp only [reducedMatrix, Matrix.of_apply, (shiftAppend_right_injective hm x).eq_iff]
  simp

/-- If `y` cannot be obtained from `x` by `shiftAppend`, then `reducedMatrix p x y = 0`. -/
theorem reducedMatrix_eq_zero_of_forall_ne (p : (Fin m → A) → A → ℝ) {x y : Fin m → A}
    (h : ∀ a : A, shiftAppend x a ≠ y) : reducedMatrix p x y = 0 := by
  simp [reducedMatrix, h]

/-- Nonnegativity of `p` implies entrywise nonnegativity of `reducedMatrix p`. -/
theorem reducedMatrix_nonneg {p : (Fin m → A) → A → ℝ} (hnonneg : ∀ x a, 0 ≤ p x a)
    (x y : Fin m → A) : 0 ≤ reducedMatrix p x y :=
  Finset.sum_nonneg fun a _ ↦ by
    split_ifs
    · exact hnonneg x a
    · exact le_rfl

/-- Characterization of strictly positive entries of `reducedMatrix p` for $m \ge 1$. -/
theorem reducedMatrix_pos_iff (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) (x y : Fin m → A) :
    0 < reducedMatrix p x y ↔ ∃ a : A, shiftAppend x a = y ∧ 0 < p x a := by
  constructor
  · intro hpos
    rw [reducedMatrix_def, Finset.sum_pos_iff_of_nonneg] at hpos
    · obtain ⟨a, _, ha⟩ := hpos
      split_ifs at ha with hxy
      · exact ⟨a, hxy, ha⟩
      · exact absurd ha (lt_irrefl 0)
    · intro a _
      split_ifs
      · exact hnonneg x a
      · exact le_rfl
  · rintro ⟨a, rfl, ha⟩
    rwa [reducedMatrix_shiftAppend hm]

/-- The reduced transition matrix of an `IsOrderMarkovKernel` is row-stochastic. -/
theorem reducedMatrix_mem_rowStochastic {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p) :
    reducedMatrix p ∈ Matrix.rowStochastic ℝ (Fin m → A) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨reducedMatrix_nonneg hp.nonneg, fun x ↦ ?_⟩
  simp only [reducedMatrix_def]
  rw [Finset.sum_comm]
  simp [hp.sum_eq_one x]

/-- When `1 ≤ m`, irreducibility of `reducedMatrix p` implies `0 ≤ p x a` for all `x` and `a`. -/
theorem nonneg_of_isIrreducible_reducedMatrix (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hirr : (reducedMatrix p).IsIrreducible) (x : Fin m → A) (a : A) :
    0 ≤ p x a := by
  rw [← reducedMatrix_shiftAppend hm p x a]
  exact hirr.nonneg x (shiftAppend x a)

end ReducedMatrix

section SamplePathLaw

variable {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {m : ℕ}

/-- Canonical Markov kernel on $A^m$ associated with an $m$-th order transition kernel `p`. -/
noncomputable def reducedKernel (p : (Fin m → A) → A → ℝ) (hp : IsOrderMarkovKernel p) :
    ProbabilityTheory.Kernel (Fin m → A) (Fin m → A) :=
  Matrix.rowStochastic.toKernel
    ⟨Matrix.of fun x y ↦ Real.toNNReal (reducedMatrix p x y), by
      rw [Matrix.mem_rowStochastic_iff_sum]
      refine ⟨fun x y ↦ by simp, fun x ↦ ?_⟩
      ext
      simp only [Matrix.of_apply, NNReal.coe_sum, NNReal.coe_one]
      rw [Finset.sum_congr rfl fun y _ ↦
        Real.coe_toNNReal _ (reducedMatrix_nonneg hp.nonneg x y)]
      exact Matrix.sum_row_of_mem_rowStochastic (reducedMatrix_mem_rowStochastic hp) x⟩

/-- `reducedKernel p hp` is a Markov kernel. -/
scoped instance instIsMarkovKernelReducedKernel (p : (Fin m → A) → A → ℝ)
    (hp : IsOrderMarkovKernel p) :
    ProbabilityTheory.IsMarkovKernel (reducedKernel p hp) := by
  unfold reducedKernel
  infer_instance

@[simp]
theorem reducedKernel_apply_singleton (p : (Fin m → A) → A → ℝ) (hp : IsOrderMarkovKernel p)
    (x y : Fin m → A) :
    reducedKernel p hp x {y} = ENNReal.ofReal (reducedMatrix p x y) := by
  simp [reducedKernel, ENNReal.ofReal]

end SamplePathLaw

section OrderMarkovCoord

/-- Sample-path coordinate process $X_n : (\mathbb{N} \to A^m) \to A$ reading the $m$-th order
process from a trajectory of length-$m$ state blocks. -/
def orderMarkovCoord {A : Type*} {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (ω : ℕ → (Fin m → A)) : A :=
  if hn : n < m then ω 0 ⟨n, hn⟩ else ω (n - (m - 1)) ⟨m - 1, by omega⟩

theorem orderMarkovCoord_def {A : Type*} {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (ω : ℕ → (Fin m → A)) :
    orderMarkovCoord hm n ω =
      if hn : n < m then ω 0 ⟨n, hn⟩ else ω (n - (m - 1)) ⟨m - 1, by omega⟩ := by
  unfold orderMarkovCoord; rfl

private lemma measurable_orderMarkovCoord {A : Type*} [MeasurableSpace A] {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) : Measurable (orderMarkovCoord (A := A) hm n) := by
  unfold orderMarkovCoord
  split_ifs with hn
  · exact (measurable_pi_apply (⟨n, hn⟩ : Fin m)).comp (measurable_pi_apply 0)
  · exact (measurable_pi_apply (⟨m - 1, by omega⟩ : Fin m)).comp
      (measurable_pi_apply (n - (m - 1)))

private lemma orderMarkovCoord_add_eq_of_shiftAppend {A : Type*} {m : ℕ} (hm : 1 ≤ m)
    {ω : ℕ → (Fin m → A)} (hstep : ∀ t : ℕ, ∃ c : A, ω (t + 1) = shiftAppend (ω t) c) :
    ∀ (t : ℕ) (j : Fin m), orderMarkovCoord hm (t + j.1) ω = ω t j
  | 0, j => by simp [orderMarkovCoord, j.2]
  | t + 1, j => by
    obtain ⟨c, hc⟩ := hstep t
    by_cases hj : j.1 + 1 < m
    · have heq : t + 1 + j.1 = t + (⟨j.1 + 1, hj⟩ : Fin m).1 := by dsimp; omega
      rw [heq, orderMarkovCoord_add_eq_of_shiftAppend hm hstep t ⟨j.1 + 1, hj⟩, hc,
        shiftAppend_apply_lt _ _ _ hj]
    · have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hnot : ¬ t + 1 + (m - 1) < m := by omega
      rw [hj_eq]
      dsimp only
      rw [orderMarkovCoord, dite_eq_right_of_eq_false (eq_false hnot)]
      have hidx : t + 1 + (m - 1) - (m - 1) = t + 1 := by omega
      rw [hidx]

end OrderMarkovCoord

section SamplePathCond

variable {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {m : ℕ}

private lemma markovChainLaw_reducedKernel_pair_eq {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) [SFinite ν]
    (t : ℕ) (u v : Fin m → A) :
    TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)
        {ω | ω t = u ∧ ω (t + 1) = v} =
      TauCeti.Probability.markovChainLaw ν (reducedKernel p hp) {ω | ω t = u} *
        ENNReal.ofReal (reducedMatrix p u v) := by
  have hB : MeasurableSet[Filtration.piLE t] {ω : ℕ → (Fin m → A) | ω t = u} := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact ⟨(fun w : Fin (t + 1) → (Fin m → A) ↦ w (Fin.last t)) ⁻¹' {u},
      measurable_pi_apply (Fin.last t) (measurableSet_singleton u), rfl⟩
  have hinter : {ω : ℕ → (Fin m → A) | ω t = u ∧ ω (t + 1) = v} =
      {ω | ω t = u} ∩ (fun ω ↦ ω (t + 1)) ⁻¹' {v} := rfl
  rw [hinter, Measure.markovChainLaw_inter_preimage_eval_succ ν (reducedKernel p hp) t hB
    (measurableSet_singleton v)]
  have hBu : MeasurableSet {ω : ℕ → (Fin m → A) | ω t = u} := by
    change MeasurableSet ((fun ω : ℕ → (Fin m → A) ↦ ω t) ⁻¹' {u})
    exact measurable_pi_apply t (measurableSet_singleton u)
  have hcongr : ∀ ω ∈ {ω : ℕ → (Fin m → A) | ω t = u},
      reducedKernel p hp (ω t) {v} = ENNReal.ofReal (reducedMatrix p u v) := by
    intro ω hω
    rw [hω, reducedKernel_apply_singleton]
  rw [setLIntegral_congr_fun hBu hcongr, setLIntegral_const, mul_comm]

private lemma ae_forall_exists_shiftAppend_markovChainLaw {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) [SFinite ν] :
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν (reducedKernel p hp),
      ∀ t : ℕ, ∃ c : A, ω (t + 1) = shiftAppend (ω t) c := by
  rw [ae_all_iff]
  intro t
  rw [ae_iff]
  push Not
  have hsub : {ω : ℕ → (Fin m → A) | ∀ c : A, ω (t + 1) ≠ shiftAppend (ω t) c} ⊆
      ⋃ u : Fin m → A, ⋃ v : {v : Fin m → A // ∀ c : A, shiftAppend u c ≠ v},
        {ω | ω t = u ∧ ω (t + 1) = v.1} := by
    intro ω hω
    exact Set.mem_iUnion.mpr ⟨ω t, Set.mem_iUnion.mpr
      ⟨⟨ω (t + 1), fun c hc ↦ hω c hc.symm⟩, rfl, rfl⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun u ↦ measure_iUnion_null fun v ↦ ?_)
  rw [markovChainLaw_reducedKernel_pair_eq hp ν t u v.1,
    reducedMatrix_eq_zero_of_forall_ne p v.2, ENNReal.ofReal_zero, mul_zero]

private lemma orderMarkovCoord_cond_succ_of_piLE {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) [IsProbabilityMeasure ν]
    (hm : 1 ≤ m) {n : ℕ} (hn : m - 1 ≤ n)
    {E B : Set (ℕ → (Fin m → A))} (x : Fin m → A) (a : A)
    (hE_meas : MeasurableSet E)
    (hB_piLE : MeasurableSet[Filtration.piLE (n - (m - 1))] B)
    (hB_imp : ∀ ω ∈ B, ω (n - (m - 1)) = x)
    (hE_ae : E =ᵐ[TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)] B)
    (hP : TauCeti.Probability.markovChainLaw ν (reducedKernel p hp) E ≠ 0) :
    ProbabilityTheory.cond (TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)) E
        {ω | orderMarkovCoord hm (n + 1) ω = a} =
      ENNReal.ofReal (p x a) := by
  set P := TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)
  set t := n - (m - 1)
  set F : Set (ℕ → (Fin m → A)) := {ω | orderMarkovCoord hm (n + 1) ω = a}
  have hae := ae_forall_exists_shiftAppend_markovChainLaw hp ν
  have hEF_ae : (E ∩ F : Set (ℕ → (Fin m → A))) =ᵐ[P]
      B ∩ (fun ω ↦ ω (t + 1)) ⁻¹' {shiftAppend x a} := by
    filter_upwards [hae, hE_ae] with ω hω hEB
    change ω ∈ E ∧ ω ∈ F ↔ ω ∈ B ∧ ω (t + 1) = shiftAppend x a
    rw [hEB]
    refine and_congr_right fun hB ↦ ?_
    have hωt : ω t = x := hB_imp ω hB
    have hn1 : ¬ n + 1 < m := by omega
    have hsub1 : n + 1 - (m - 1) = t + 1 := by dsimp [t]; omega
    have hFω : orderMarkovCoord hm (n + 1) ω = ω (t + 1) ⟨m - 1, by omega⟩ := by
      rw [orderMarkovCoord, dite_eq_right_of_eq_false (eq_false hn1), hsub1]
    simp only [F, Set.mem_ofPred_eq, hFω]
    constructor
    · intro hlast
      obtain ⟨c, hc⟩ := hω t
      rw [hωt] at hc
      have hca : c = a := by rwa [hc, shiftAppend_apply_last hm] at hlast
      exact hc.trans (by rw [hca])
    · intro hωt1
      rw [hωt1, shiftAppend_apply_last hm]
  have hB_meas : MeasurableSet B := Filtration.le _ t B hB_piLE
  have hPEF_eq : P (E ∩ F) = P B * ENNReal.ofReal (p x a) := by
    rw [measure_congr hEF_ae,
      Measure.markovChainLaw_inter_preimage_eval_succ ν (reducedKernel p hp) t hB_piLE
        (measurableSet_singleton (shiftAppend x a))]
    have hcongr : ∀ ω ∈ B,
        reducedKernel p hp (ω t) {shiftAppend x a} = ENNReal.ofReal (p x a) := by
      intro ω hω
      rw [hB_imp ω hω, reducedKernel_apply_singleton, reducedMatrix_shiftAppend hm]
    rw [setLIntegral_congr_fun hB_meas hcongr, setLIntegral_const, mul_comm]
  rw [ProbabilityTheory.cond_apply hE_meas, hPEF_eq, ← measure_congr hE_ae, ← mul_assoc,
    ENNReal.inv_mul_cancel hP (measure_ne_top P E), one_mul]

/-- Under the canonical path law `TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)`, the
coordinate process `orderMarkovCoord hm` satisfies the $m$-th order Markov conditional probability
formula $P(X_{n+1} = a \mid X_n = x_m, \dots, X_{n-m+1} = x_1) = p(x, a)$ whenever $n \ge m - 1$
and the conditioning history event has nonzero probability. -/
theorem orderMarkovCoord_cond_eq (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : m - 1 ≤ n) (x : Fin m → A) (a : A)
    (hP : TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)
      {ω | ∀ j : Fin m, orderMarkovCoord hm (n - (m - 1) + j.1) ω = x j} ≠ 0) :
    ProbabilityTheory.cond
        (TauCeti.Probability.markovChainLaw ν (reducedKernel p hp))
        {ω | ∀ j : Fin m, orderMarkovCoord hm (n - (m - 1) + j.1) ω = x j}
        {ω | orderMarkovCoord hm (n + 1) ω = a} =
      ENNReal.ofReal (p x a) := by
  set t := n - (m - 1)
  set E : Set (ℕ → (Fin m → A)) := {ω | ∀ j : Fin m, orderMarkovCoord hm (t + j.1) ω = x j}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋂ j : Fin m, (orderMarkovCoord hm (t + j.1)) ⁻¹' ({x j} : Set A) := by
      ext ω; simp [E]
    rw [hE_eq]
    exact MeasurableSet.iInter fun j ↦
      (measurable_orderMarkovCoord hm (t + j.1)) (measurableSet_singleton (x j))
  have hB_piLE : MeasurableSet[Filtration.piLE t] {ω : ℕ → (Fin m → A) | ω t = x} := by
    rw [Filtration.piLE_eq_comap_prefix]
    exact ⟨(fun w : Fin (t + 1) → (Fin m → A) ↦ w (Fin.last t)) ⁻¹' {x},
      measurable_pi_apply (Fin.last t) (measurableSet_singleton x), rfl⟩
  have hE_ae : E =ᵐ[TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)]
      {ω | ω t = x} := by
    filter_upwards [ae_forall_exists_shiftAppend_markovChainLaw hp ν] with ω hω
    simp only [E, Set.mem_ofPred_eq, funext_iff,
      orderMarkovCoord_add_eq_of_shiftAppend hm hω t]
  exact orderMarkovCoord_cond_succ_of_piLE hp ν hm hn x a hE_meas hB_piLE
    (fun _ hω ↦ hω) hE_ae hP

/-- Under `TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)`, the coordinate process
`orderMarkovCoord hm` satisfies the full-past $m$-th order Markov property
$P(X_{n+1} = a \mid X_n = z_n, \dots, X_0 = z_0) = p((z_{n-m+1}, \dots, z_n), a)$ whenever
$n \ge m - 1$ and the full-past cylinder event has nonzero probability. -/
theorem orderMarkovCoord_cond_fullPast_eq (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) [IsProbabilityMeasure ν]
    {n : ℕ} (hn : m - 1 ≤ n) (z : ℕ → A) (a : A)
    (hP : TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)
      {ω | ∀ k ≤ n, orderMarkovCoord hm k ω = z k} ≠ 0) :
    ProbabilityTheory.cond
        (TauCeti.Probability.markovChainLaw ν (reducedKernel p hp))
        {ω | ∀ k ≤ n, orderMarkovCoord hm k ω = z k}
        {ω | orderMarkovCoord hm (n + 1) ω = a} =
      ENNReal.ofReal (p (fun j : Fin m ↦ z (n - (m - 1) + j.1)) a) := by
  set t := n - (m - 1)
  let w : ℕ → (Fin m → A) := fun s j ↦ z (s + j.1)
  set E : Set (ℕ → (Fin m → A)) := {ω | ∀ k ≤ n, orderMarkovCoord hm k ω = z k}
  set B : Set (ℕ → (Fin m → A)) := {ω | ∀ s ≤ t, ω s = w s}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋂ k : Fin (n + 1), (orderMarkovCoord hm k.1) ⁻¹' ({z k.1} : Set A) := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h k ↦ h k.1 (Nat.lt_succ_iff.mp k.2),
        fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩
    rw [hE_eq]
    exact MeasurableSet.iInter fun k ↦
      (measurable_orderMarkovCoord hm k.1) (measurableSet_singleton (z k.1))
  have hB_piLE : MeasurableSet[Filtration.piLE t] B := by
    rw [Filtration.piLE_eq_comap_prefix]
    refine ⟨⋂ s : Fin (t + 1),
        (fun u : Fin (t + 1) → (Fin m → A) ↦ u s) ⁻¹' ({w s.1} : Set (Fin m → A)),
      MeasurableSet.iInter fun s ↦
        measurable_pi_apply s (measurableSet_singleton (w s.1)), ?_⟩
    ext ω
    simp only [B, Set.mem_preimage, Set.mem_iInter, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun h s hs ↦ h ⟨s, Nat.lt_succ_of_le hs⟩,
      fun h s ↦ h s.1 (Nat.lt_succ_iff.mp s.2)⟩
  have hE_ae : E =ᵐ[TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)] B := by
    filter_upwards [ae_forall_exists_shiftAppend_markovChainLaw hp ν] with ω hω
    simp only [E, B, Set.mem_ofPred_eq]
    refine ⟨fun hE s hs ↦ funext fun j ↦ ?_, fun hB k hk ↦ ?_⟩
    · rw [← orderMarkovCoord_add_eq_of_shiftAppend hm hω s j]
      exact hE (s + j.1) (by dsimp [t] at hs; omega)
    · by_cases hkm : k < m
      · have h0 := congrFun (hB 0 (Nat.zero_le t)) ⟨k, hkm⟩
        have hcoord := orderMarkovCoord_add_eq_of_shiftAppend hm hω 0 ⟨k, hkm⟩
        simpa [w] using hcoord.trans h0
      · have hs_le : k - (m - 1) ≤ t := by dsimp [t]; omega
        have hlast := congrFun (hB (k - (m - 1)) hs_le) ⟨m - 1, by omega⟩
        have hcoord :=
          orderMarkovCoord_add_eq_of_shiftAppend hm hω (k - (m - 1)) ⟨m - 1, by omega⟩
        have hidx : k - (m - 1) + (m - 1) = k := by omega
        rw [hidx] at hcoord
        simpa [w, hidx] using hcoord.trans hlast
  exact orderMarkovCoord_cond_succ_of_piLE hp ν hm hn (w t) a hE_meas hB_piLE
    (fun _ hB ↦ hB t le_rfl) hE_ae hP

end SamplePathCond

/-! ### Context orders, skeleton, and skeleton order -/

section Skeleton

variable {A : Type*} {m : ℕ}

/-- A length-`i` suffix of `x : Fin m → A` determines the transition status of `a : A` if `i ≤ m`
and either `p (y ++ suffixWord x) a = 0` for all prefixes `y` or `0 < p (y ++ suffixWord x) a` for
all prefixes `y`. -/
def IsSuffixDetermined (p : (Fin m → A) → A → ℝ) (x : Fin m → A) (a : A) (i : ℕ) : Prop :=
  ∃ hi : i ≤ m,
    (∀ y : Fin (m - i) → A, p (joinSuffix hi y (suffixWord hi x)) a = 0) ∨
      (∀ y : Fin (m - i) → A, 0 < p (joinSuffix hi y (suffixWord hi x)) a)

theorem isSuffixDetermined_def (p : (Fin m → A) → A → ℝ) (x : Fin m → A) (a : A) (i : ℕ) :
    IsSuffixDetermined p x a i ↔
      ∃ hi : i ≤ m,
        (∀ y : Fin (m - i) → A, p (joinSuffix hi y (suffixWord hi x)) a = 0) ∨
          (∀ y : Fin (m - i) → A, 0 < p (joinSuffix hi y (suffixWord hi x)) a) := by
  unfold IsSuffixDetermined; rfl

/-- Any suffix-determining length `i` is at most the memory order `m`. -/
theorem IsSuffixDetermined.le_order {p : (Fin m → A) → A → ℝ} {x : Fin m → A} {a : A} {i : ℕ}
    (h : IsSuffixDetermined p x a i) : i ≤ m :=
  h.1

/-- Monotonicity of `IsSuffixDetermined` in the suffix length `i ≤ j ≤ m`. -/
theorem IsSuffixDetermined.mono {p : (Fin m → A) → A → ℝ} {x : Fin m → A} {a : A} {i j : ℕ}
    (hij : i ≤ j) (hjm : j ≤ m) (h : IsSuffixDetermined p x a i) :
    IsSuffixDetermined p x a j := by
  obtain ⟨him, hcases⟩ := h
  refine ⟨hjm, ?_⟩
  have hdecomp : ∀ z : Fin (m - j) → A,
      joinSuffix hjm z (suffixWord hjm x) =
        joinSuffix him (prefixWord (Nat.sub_le m i) (joinSuffix hjm z (suffixWord hjm x)))
          (suffixWord him x) := by
    intro z
    set w := joinSuffix hjm z (suffixWord hjm x)
    have hsuf : suffixWord him w = suffixWord him x := by
      calc
        suffixWord him w = suffixWord hij (suffixWord hjm w) :=
          (suffixWord_suffixWord hij hjm w).symm
        _ = suffixWord hij (suffixWord hjm x) := by rw [suffixWord_joinSuffix]
        _ = suffixWord him x := suffixWord_suffixWord hij hjm x
    rw [← hsuf, joinSuffix_prefixWord_suffixWord]
  rcases hcases with hzero | hpos
  · exact Or.inl fun z ↦ by rw [hdecomp z]; exact hzero _
  · exact Or.inr fun z ↦ by rw [hdecomp z]; exact hpos _

/-- At full length `m`, `IsSuffixDetermined p x a m` holds whenever `0 ≤ p x a`. -/
theorem isSuffixDetermined_self {p : (Fin m → A) → A → ℝ} {x : Fin m → A} {a : A}
    (hnonneg : 0 ≤ p x a) : IsSuffixDetermined p x a m := by
  refine ⟨le_rfl, ?_⟩
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · exact Or.inl fun y ↦ by simp [← hzero]
  · exact Or.inr fun y ↦ by simpa using hpos

/-- `IsSuffixDetermined p x a i` depends on `x` only through its length-`i` suffix. -/
theorem isSuffixDetermined_congr_suffix {p : (Fin m → A) → A → ℝ} {x x' : Fin m → A} {a : A}
    {i : ℕ} (hi : i ≤ m) (hsuf : suffixWord hi x = suffixWord hi x') :
    IsSuffixDetermined p x a i ↔ IsSuffixDetermined p x' a i := by
  constructor
  · rintro ⟨hi', h⟩
    have hsub : suffixWord hi' x = suffixWord hi' x' := hsuf
    exact ⟨hi', by rwa [← hsub]⟩
  · rintro ⟨hi', h⟩
    have hsub : suffixWord hi' x = suffixWord hi' x' := hsuf
    exact ⟨hi', by rwa [hsub]⟩

/-- Minimal index $\tau(x, a) \in \{0, \dots, m - 1\}$ such that the length-$(\tau(x, a) + 1)$
suffix $x_{m - \tau(x, a)}^m$ determines whether `a` is prohibited or permitted after `x`
(defaulting to `m - 1` if `p x a < 0` or `m = 0`). -/
noncomputable def contextOrder (p : (Fin m → A) → A → ℝ) (x : Fin m → A) (a : A) : ℕ := by
  classical
  exact if h : ∃ i, IsSuffixDetermined p x a (i + 1) then Nat.find h else m - 1

/-- `contextOrder p x a` never exceeds `m - 1`. -/
theorem contextOrder_le_sub_one (p : (Fin m → A) → A → ℝ) (x : Fin m → A) (a : A) :
    contextOrder p x a ≤ m - 1 := by
  classical
  unfold contextOrder; split_ifs with h
  · have hle := (Nat.find_spec h).le_order; omega
  · exact le_rfl

/-- For `1 ≤ m`, `contextOrder p x a + 1` never exceeds the memory order `m`. -/
theorem contextOrder_add_one_le_order (hm : 1 ≤ m) (p : (Fin m → A) → A → ℝ) (x : Fin m → A)
    (a : A) : contextOrder p x a + 1 ≤ m := by
  have h := contextOrder_le_sub_one p x a; omega

/-- `contextOrder p x a` never exceeds the memory order `m`. -/
theorem contextOrder_le_order (p : (Fin m → A) → A → ℝ) (x : Fin m → A) (a : A) :
    contextOrder p x a ≤ m :=
  (contextOrder_le_sub_one p x a).trans (Nat.sub_le m 1)

/-- When `1 ≤ m` and `0 ≤ p x a`, `contextOrder p x a + 1` satisfies
`IsSuffixDetermined p x a`. -/
theorem isSuffixDetermined_contextOrder_add_one (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    {x : Fin m → A} {a : A} (hnonneg : 0 ≤ p x a) :
    IsSuffixDetermined p x a (contextOrder p x a + 1) := by
  classical
  have hex : ∃ i, IsSuffixDetermined p x a (i + 1) :=
    ⟨m - 1, (Nat.sub_add_cancel hm).symm ▸ isSuffixDetermined_self hnonneg⟩
  unfold contextOrder; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact Nat.find_spec hex

/-- Characterization of `contextOrder p x a ≤ i` for `i + 1 ≤ m` when `1 ≤ m` and `0 ≤ p x a`. -/
theorem contextOrder_le_iff (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ} {x : Fin m → A} {a : A}
    (hnonneg : 0 ≤ p x a) {i : ℕ} (hi : i + 1 ≤ m) :
    contextOrder p x a ≤ i ↔ IsSuffixDetermined p x a (i + 1) := by
  classical
  refine ⟨fun hle ↦ (isSuffixDetermined_contextOrder_add_one hm hnonneg).mono (by omega) hi,
    fun hdet ↦ ?_⟩
  unfold contextOrder; rw [dite_eq_left_of_eq_true (eq_true ⟨i, hdet⟩)]
  exact Nat.find_min' ⟨i, hdet⟩ hdet

/-- When `1 ≤ m` and `0 ≤ p x a`, `contextOrder p x a = 0` iff the length-`1` suffix of `x`
determines whether `a` is prohibited or permitted. -/
theorem contextOrder_eq_zero_iff (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ} {x : Fin m → A} {a : A}
    (hnonneg : 0 ≤ p x a) :
    contextOrder p x a = 0 ↔ IsSuffixDetermined p x a 1 := by
  rw [← Nat.le_zero, contextOrder_le_iff hm hnonneg hm]

end Skeleton

section SkeletonFintype

variable {A : Type*} [Fintype A] {m : ℕ}

/-- Maximal context index $\tau_x = \sup_{a \in A} \tau(x, a) \in \{0, \dots, m - 1\}$ at state
$x \in A^m$. -/
noncomputable def maxContextOrder (p : (Fin m → A) → A → ℝ) (x : Fin m → A) : ℕ :=
  Finset.univ.sup (fun a ↦ contextOrder p x a)

theorem maxContextOrder_def (p : (Fin m → A) → A → ℝ) (x : Fin m → A) :
    maxContextOrder p x = Finset.univ.sup (fun a ↦ contextOrder p x a) := by
  unfold maxContextOrder; rfl

/-- Every symbol's `contextOrder p x a` is bounded by `maxContextOrder p x`. -/
theorem contextOrder_le_maxContextOrder (p : (Fin m → A) → A → ℝ) (x : Fin m → A) (a : A) :
    contextOrder p x a ≤ maxContextOrder p x :=
  Finset.le_sup (f := fun b ↦ contextOrder p x b) (Finset.mem_univ a)

/-- `maxContextOrder p x` never exceeds `m - 1`. -/
theorem maxContextOrder_le_sub_one (p : (Fin m → A) → A → ℝ) (x : Fin m → A) :
    maxContextOrder p x ≤ m - 1 :=
  Finset.sup_le fun a _ ↦ contextOrder_le_sub_one p x a

/-- For `1 ≤ m`, `maxContextOrder p x + 1` never exceeds `m`. -/
theorem maxContextOrder_add_one_le_order (hm : 1 ≤ m) (p : (Fin m → A) → A → ℝ) (x : Fin m → A) :
    maxContextOrder p x + 1 ≤ m := by
  have h := maxContextOrder_le_sub_one p x; omega

/-- `maxContextOrder p x` never exceeds `m`. -/
theorem maxContextOrder_le_order (p : (Fin m → A) → A → ℝ) (x : Fin m → A) :
    maxContextOrder p x ≤ m :=
  (maxContextOrder_le_sub_one p x).trans (Nat.sub_le m 1)

/-- Characterization of `maxContextOrder p x ≤ i` for `i + 1 ≤ m` when `1 ≤ m`. -/
theorem maxContextOrder_le_iff (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ} {x : Fin m → A}
    (hnonneg : ∀ a, 0 ≤ p x a) {i : ℕ} (hi : i + 1 ≤ m) :
    maxContextOrder p x ≤ i ↔ ∀ a : A, IsSuffixDetermined p x a (i + 1) := by
  rw [maxContextOrder, Finset.sup_le_iff]
  refine ⟨fun h a ↦ (contextOrder_le_iff hm (hnonneg a) hi).mp (h a (Finset.mem_univ a)),
    fun h a _ ↦ (contextOrder_le_iff hm (hnonneg a) hi).mpr (h a)⟩

/-- At length `maxContextOrder p x + 1`, every next symbol `a : A` is suffix-determined at `x`. -/
theorem isSuffixDetermined_maxContextOrder_add_one (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    {x : Fin m → A} (hnonneg : ∀ a, 0 ≤ p x a) (a : A) :
    IsSuffixDetermined p x a (maxContextOrder p x + 1) :=
  (maxContextOrder_le_iff hm hnonneg (maxContextOrder_add_one_le_order hm p x)).mp le_rfl a

/-- Skeleton $\mathcal{S} = \{x_{m - \tau_x}^m : x \in A^m\}$ of an $m$-th order kernel `p`,
represented as a set of variable-length suffix words of length $1 + \tau_x$ in `List A`. -/
noncomputable def skeleton (p : (Fin m → A) → A → ℝ) : Set (List A) :=
  Set.range (fun x : Fin m → A ↦ wordSuffixList (min m (1 + maxContextOrder p x)) x)

/-- Membership in `skeleton p` for `1 ≤ m`. -/
theorem mem_skeleton_iff (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ} {w : List A} :
    w ∈ skeleton p ↔ ∃ x : Fin m → A, wordSuffixList (1 + maxContextOrder p x) x = w := by
  unfold skeleton
  simp only [Set.mem_range]
  refine exists_congr fun x ↦ ?_
  have hle : 1 + maxContextOrder p x ≤ m := by
    have := maxContextOrder_add_one_le_order hm p x; omega
  rw [Nat.min_eq_right hle]

/-- For `1 ≤ m`, every word in `skeleton p` has length at least `1`. -/
theorem one_le_length_of_mem_skeleton (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ} {w : List A}
    (hw : w ∈ skeleton p) : 1 ≤ w.length := by
  obtain ⟨x, rfl⟩ := (mem_skeleton_iff hm).mp hw
  have hle : 1 + maxContextOrder p x ≤ m := by
    have := maxContextOrder_add_one_le_order hm p x; omega
  rw [wordSuffixList_length hle]; omega

/-- Every word in `skeleton p` has length at most `m`. -/
theorem length_le_order_of_mem_skeleton {p : (Fin m → A) → A → ℝ} {w : List A}
    (hw : w ∈ skeleton p) : w.length ≤ m := by
  obtain ⟨x, rfl⟩ := hw
  rw [wordSuffixList_length (Nat.min_le_left m _)]
  exact Nat.min_le_left m _

/-- When the alphabet `A` is nonempty, `skeleton p` is nonempty. -/
theorem skeleton_nonempty [Nonempty A] (p : (Fin m → A) → A → ℝ) :
    (skeleton p).Nonempty := by
  let x₀ : Fin m → A := fun _ ↦ Classical.arbitrary A
  exact ⟨wordSuffixList (min m (1 + maxContextOrder p x₀)) x₀, x₀, rfl⟩

/-- Every word `w ∈ skeleton p` enforces a uniform zero-or-positive dichotomy across all prefixes
`z : Fin (m - w.length) → A` for each symbol `a : A`. -/
theorem dichotomy_of_mem_skeleton (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) {w : List A} (hw : w ∈ skeleton p) (a : A) :
    ∃ hlen : w.length ≤ m,
      (∀ z : Fin (m - w.length) → A, p (joinListSuffix w hlen z) a = 0) ∨
        (∀ z : Fin (m - w.length) → A, 0 < p (joinListSuffix w hlen z) a) := by
  obtain ⟨x, rfl⟩ := (mem_skeleton_iff hm).mp hw
  have hi : 1 + maxContextOrder p x ≤ m := by
    have := maxContextOrder_add_one_le_order hm p x; omega
  have hlen : (wordSuffixList (1 + maxContextOrder p x) x).length ≤ m := by
    rw [wordSuffixList_length hi]; exact hi
  refine ⟨hlen, ?_⟩
  have hdet : IsSuffixDetermined p x a (1 + maxContextOrder p x) := by
    rw [Nat.add_comm]
    exact isSuffixDetermined_maxContextOrder_add_one hm (hnonneg x) a
  obtain ⟨_, hzero | hpos⟩ := hdet
  · exact Or.inl fun z ↦ by rw [joinListSuffix_wordSuffixList hi x z]; exact hzero _
  · exact Or.inr fun z ↦ by rw [joinListSuffix_wordSuffixList hi x z]; exact hpos _

/-- Order $K = 1 + \sup_{x \in A^m} \tau_x \in \{1, \dots, m\}$ of the skeleton of `p`. -/
noncomputable def skeletonOrder (p : (Fin m → A) → A → ℝ) : ℕ :=
  min m (1 + Finset.univ.sup (fun x ↦ maxContextOrder p x))

/-- For `1 ≤ m`, `skeletonOrder p = 1 + sup_{x} maxContextOrder p x`. -/
theorem skeletonOrder_def (hm : 1 ≤ m) (p : (Fin m → A) → A → ℝ) :
    skeletonOrder p = 1 + Finset.univ.sup (fun x ↦ maxContextOrder p x) := by
  unfold skeletonOrder
  have hsup : Finset.univ.sup (fun x ↦ maxContextOrder p x) ≤ m - 1 :=
    Finset.sup_le fun x _ ↦ maxContextOrder_le_sub_one p x
  exact Nat.min_eq_right (by omega)

/-- For `1 ≤ m`, `skeletonOrder p` is at least `1`. -/
theorem one_le_skeletonOrder (hm : 1 ≤ m) (p : (Fin m → A) → A → ℝ) :
    1 ≤ skeletonOrder p := by
  rw [skeletonOrder_def hm p]; omega

/-- `skeletonOrder p` never exceeds the memory order `m`. -/
theorem skeletonOrder_le_order (p : (Fin m → A) → A → ℝ) :
    skeletonOrder p ≤ m :=
  Nat.min_le_left m _

/-- For `1 ≤ m`, every state's `1 + maxContextOrder p x` is bounded by `skeletonOrder p`. -/
theorem maxContextOrder_add_one_le_skeletonOrder (hm : 1 ≤ m) (p : (Fin m → A) → A → ℝ)
    (x : Fin m → A) : 1 + maxContextOrder p x ≤ skeletonOrder p := by
  rw [skeletonOrder_def hm p]
  exact Nat.add_le_add_left
    (Finset.le_sup (f := fun y ↦ maxContextOrder p y) (Finset.mem_univ x)) 1

/-- Every word in `skeleton p` has length at most `skeletonOrder p`. -/
theorem length_le_skeletonOrder_of_mem_skeleton (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ} {w : List A}
    (hw : w ∈ skeleton p) : w.length ≤ skeletonOrder p := by
  obtain ⟨x, rfl⟩ := (mem_skeleton_iff hm).mp hw
  have hle : 1 + maxContextOrder p x ≤ m := by
    have := maxContextOrder_add_one_le_order hm p x; omega
  rw [wordSuffixList_length hle]
  exact maxContextOrder_add_one_le_skeletonOrder hm p x

/-- Over a nonempty alphabet with `1 ≤ m`, `skeleton p` contains a word whose length equals
`skeletonOrder p`. -/
theorem exists_mem_skeleton_length_eq_skeletonOrder [Nonempty A] (hm : 1 ≤ m)
    (p : (Fin m → A) → A → ℝ) :
    ∃ w ∈ skeleton p, w.length = skeletonOrder p := by
  have hne : (Finset.univ : Finset (Fin m → A)).Nonempty :=
    ⟨fun _ ↦ Classical.arbitrary A, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun y ↦ maxContextOrder p y)
  have hle : 1 + maxContextOrder p x ≤ m := by
    have := maxContextOrder_add_one_le_order hm p x; omega
  refine ⟨wordSuffixList (1 + maxContextOrder p x) x, (mem_skeleton_iff hm).mpr ⟨x, rfl⟩, ?_⟩
  rw [wordSuffixList_length hle, skeletonOrder_def hm p, ← hx]

/-- For `1 ≤ m`, at length `skeletonOrder p`, every pair `(x, a)` is suffix-determined. -/
theorem isSuffixDetermined_skeletonOrder (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) (x : Fin m → A) (a : A) :
    IsSuffixDetermined p x a (skeletonOrder p) := by
  have hdet : IsSuffixDetermined p x a (1 + maxContextOrder p x) := by
    rw [Nat.add_comm]
    exact isSuffixDetermined_maxContextOrder_add_one hm (hnonneg x) a
  exact hdet.mono (maxContextOrder_add_one_le_skeletonOrder hm p x) (skeletonOrder_le_order p)

/-- For `1 ≤ m`, `skeletonOrder p = 1` iff every pair `(x, a)` is determined by the length-`1`
suffix of `x`. -/
theorem skeletonOrder_eq_one_iff (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) :
    skeletonOrder p = 1 ↔ ∀ (x : Fin m → A) (a : A), IsSuffixDetermined p x a 1 := by
  constructor
  · intro hK x a
    rw [← hK]
    exact isSuffixDetermined_skeletonOrder hm hnonneg x a
  · intro h
    rw [skeletonOrder_def hm p]
    have hsup : Finset.univ.sup (fun x ↦ maxContextOrder p x) = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun x _ ↦ Finset.sup_le fun a _ ↦ ?_)
      exact ((contextOrder_eq_zero_iff hm (hnonneg x a)).mpr (h x a)).le
    omega

/-- If `p x a > 0` for all `x` and `a`, then `skeletonOrder p = 1` whenever `1 ≤ m`. -/
theorem skeletonOrder_eq_one_of_forall_pos (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hpos : ∀ x a, 0 < p x a) :
    skeletonOrder p = 1 :=
  (skeletonOrder_eq_one_iff hm (fun x a ↦ (hpos x a).le)).mpr fun _ a ↦ ⟨hm,
    Or.inr fun _ ↦ hpos _ a⟩

end SkeletonFintype

/-! ### Skeleton matrix $\mathbb{M}$, admissible words $\mathcal{A}$, and path correspondence -/

section SkeletonMatrix

variable {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

/-- Boolean skeleton matrix $\mathbb{M} \in \mathbb{B}^{A^K \times A^K}$ associated with `p`. -/
noncomputable def skeletonMatrix (p : (Fin m → A) → A → ℝ) :
    Matrix (Fin (skeletonOrder p) → A) (Fin (skeletonOrder p) → A) BoolSemifield :=
  Matrix.of fun u v ↦
    ∑ a : A,
      if shiftAppend u a = v then
        let _ := Classical.propDecidable
          (∀ y : Fin (m - skeletonOrder p) → A,
            0 < p (joinSuffix (skeletonOrder_le_order p) y u) a)
        if ∀ y : Fin (m - skeletonOrder p) → A,
            0 < p (joinSuffix (skeletonOrder_le_order p) y u) a then 1 else 0
      else 0

@[simp]
theorem skeletonMatrix_eq_one_iff (p : (Fin m → A) → A → ℝ)
    (u v : Fin (skeletonOrder p) → A) :
    skeletonMatrix p u v = 1 ↔
      ∃ a : A, shiftAppend u a = v ∧
        ∀ y : Fin (m - skeletonOrder p) → A,
          0 < p (joinSuffix (skeletonOrder_le_order p) y u) a := by
  rw [← BoolSemifield.ne_zero_iff_eq_one, skeletonMatrix, Matrix.of_apply, ne_eq,
    Finset.sum_eq_zero_iff_of_isZeroSumFree]
  push Not
  simp only [Finset.mem_univ, true_and, BoolSemifield.ne_zero_iff_eq_one]
  refine exists_congr fun a ↦ ?_
  split_ifs with hsh hpos
  · simp [hsh, hpos]
  · simp [hsh, hpos]
  · simp [hsh]

/-- When `1 ≤ m`, `skeletonMatrix p u (shiftAppend u a) = 1` iff `a` has positive transition
probability from every extension `y ++ u` of `u`. -/
theorem skeletonMatrix_shiftAppend_eq_one_iff (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (u : Fin (skeletonOrder p) → A) (a : A) :
    skeletonMatrix p u (shiftAppend u a) = 1 ↔
      ∀ y : Fin (m - skeletonOrder p) → A,
        0 < p (joinSuffix (skeletonOrder_le_order p) y u) a := by
  rw [skeletonMatrix_eq_one_iff]
  simp [(shiftAppend_right_injective (one_le_skeletonOrder hm p) u).eq_iff]

/-- Row-totality of `skeletonMatrix p`: for every `IsOrderMarkovKernel` with `1 ≤ m` over a
nonempty alphabet, every state `u : Fin (skeletonOrder p) → A` admits at least one outgoing
`skeletonMatrix` edge. -/
theorem skeletonMatrix_exists_eq_one [Nonempty A] (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (u : Fin (skeletonOrder p) → A) :
    ∃ a : A, skeletonMatrix p u (shiftAppend u a) = 1 := by
  let hKle := skeletonOrder_le_order p
  let y₀ : Fin (m - skeletonOrder p) → A := fun _ ↦ Classical.arbitrary A
  let x₀ : Fin m → A := joinSuffix hKle y₀ u
  obtain ⟨a, ha_pos⟩ := hp.exists_pos x₀
  refine ⟨a, (skeletonMatrix_eq_one_iff p u (shiftAppend u a)).mpr ⟨a, rfl, ?_⟩⟩
  obtain ⟨hi, hzero | hpos⟩ := isSuffixDetermined_skeletonOrder hm hp.nonneg x₀ a
  · exfalso
    have hx₀ : joinSuffix hi y₀ (suffixWord hi x₀) = x₀ := by simp [x₀]
    linarith [hzero y₀, hx₀ ▸ ha_pos]
  · intro y
    have hsuf : suffixWord hi x₀ = u := suffixWord_joinSuffix hKle y₀ u
    simpa only [hsuf] using hpos y

/-- Set $\mathcal{A} \subseteq A^m$ of `m`-words whose consecutive length-`K` windows all satisfy
`skeletonMatrix p = 1`. -/
noncomputable def admissibleWords (p : (Fin m → A) → A → ℝ) : Set (Fin m → A) :=
  {x : Fin m → A |
    ∏ t : Fin (m - skeletonOrder p),
      skeletonMatrix p
        (windowWord (skeletonOrder_le_order p) x ⟨t.1, by omega⟩)
        (windowWord (skeletonOrder_le_order p) x ⟨t.1 + 1, by omega⟩) = 1}

theorem admissibleWords_def (p : (Fin m → A) → A → ℝ) :
    admissibleWords p =
      {x : Fin m → A |
        ∏ t : Fin (m - skeletonOrder p),
          skeletonMatrix p
            (windowWord (skeletonOrder_le_order p) x ⟨t.1, by omega⟩)
            (windowWord (skeletonOrder_le_order p) x ⟨t.1 + 1, by omega⟩) = 1} := by
  unfold admissibleWords; rfl

/-- An `m`-word `x` belongs to `admissibleWords p` iff every consecutive pair of length-`K`
windows of `x` has `skeletonMatrix` entry `1`. -/
theorem mem_admissibleWords_iff {p : (Fin m → A) → A → ℝ} {x : Fin m → A} :
    x ∈ admissibleWords p ↔
      ∀ t : Fin (m - skeletonOrder p),
        skeletonMatrix p
          (windowWord (skeletonOrder_le_order p) x ⟨t.1, by omega⟩)
          (windowWord (skeletonOrder_le_order p) x ⟨t.1 + 1, by omega⟩) = 1 := by
  simp only [admissibleWords, Set.mem_ofPred_eq, ← BoolSemifield.ne_zero_iff_eq_one, ne_eq,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
  push Not
  rfl

/-- When `skeletonOrder p = m`, every `m`-word is admissible (`admissibleWords p = Set.univ`). -/
theorem admissibleWords_eq_univ_of_skeletonOrder_eq {p : (Fin m → A) → A → ℝ}
    (hK : skeletonOrder p = m) : admissibleWords p = Set.univ := by
  ext x
  simp only [mem_admissibleWords_iff, Set.mem_univ, iff_true]
  intro t
  exact absurd (Nat.lt_of_lt_of_eq t.2 (by rw [hK, Nat.sub_self])) (Nat.not_lt_zero _)

private lemma boolSemifield_matrix_mul_eq_one_of_step {V : Type*} [Fintype V]
    {M N : Matrix V V BoolSemifield} {u v w : V} (h1 : M u v = 1) (h2 : N v w = 1) :
    (M * N) u w = 1 := by
  rw [← BoolSemifield.ne_zero_iff_eq_one, Matrix.mul_apply, ne_eq,
    Finset.sum_eq_zero_iff_of_isZeroSumFree]
  push Not
  exact ⟨v, Finset.mem_univ v, by simp [h1, h2]⟩

private lemma boolSemifield_matrix_mul_eq_one_iff {V : Type*} [Fintype V]
    (M N : Matrix V V BoolSemifield) (u w : V) :
    (M * N) u w = 1 ↔ ∃ v : V, M u v = 1 ∧ N v w = 1 := by
  rw [← BoolSemifield.ne_zero_iff_eq_one, Matrix.mul_apply, ne_eq,
    Finset.sum_eq_zero_iff_of_isZeroSumFree]
  push Not
  simp [BoolSemifield.ne_zero_iff_eq_one, mul_eq_zero]

private lemma boolSemifield_matrix_pow_chain {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V BoolSemifield) :
    ∀ (d : ℕ) (w : Fin (d + 1) → V),
      (∀ t : Fin d, M (w ⟨t.1, by omega⟩) (w ⟨t.1 + 1, by omega⟩) = 1) →
        (M ^ d) (w ⟨0, by omega⟩) (w ⟨d, by omega⟩) = 1
  | 0, w, _ => by simp
  | d + 1, w, hchain => by
    rw [pow_succ]
    exact boolSemifield_matrix_mul_eq_one_of_step
      (boolSemifield_matrix_pow_chain M d (fun i ↦ w ⟨i.1, by omega⟩)
        fun t ↦ hchain ⟨t.1, by omega⟩)
      (hchain ⟨d, by omega⟩)

/-- For every admissible word `x ∈ admissibleWords p`, `(skeletonMatrix p ^ (m - K))` sends the
length-`K` prefix of `x` to the length-`K` suffix of `x`. -/
theorem skeletonMatrix_pow_prefix_suffix_of_mem_admissibleWords {p : (Fin m → A) → A → ℝ}
    {x : Fin m → A} (hx : x ∈ admissibleWords p) :
    (skeletonMatrix p ^ (m - skeletonOrder p))
      (prefixWord (skeletonOrder_le_order p) x)
      (suffixWord (skeletonOrder_le_order p) x) = 1 := by
  have h := boolSemifield_matrix_pow_chain (skeletonMatrix p) (m - skeletonOrder p)
    (windowWord (skeletonOrder_le_order p) x) (mem_admissibleWords_iff.mp hx)
  simpa using h

/-- Exact one-step correspondence between `0 < reducedMatrix p x x'` and `skeletonMatrix p` when
`1 ≤ m`. -/
theorem reducedMatrix_pos_iff_skeletonMatrix_eq_one (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) (x x' : Fin m → A) :
    0 < reducedMatrix p x x' ↔
      (∃ a : A, shiftAppend x a = x') ∧
        skeletonMatrix p (suffixWord (skeletonOrder_le_order p) x)
          (suffixWord (skeletonOrder_le_order p) x') = 1 := by
  have hKle : skeletonOrder p ≤ m := skeletonOrder_le_order p
  rw [reducedMatrix_pos_iff hm hnonneg x x']
  constructor
  · rintro ⟨a, rfl, hpa⟩
    refine ⟨⟨a, rfl⟩, ?_⟩
    rw [suffixWord_shiftAppend hKle x a, skeletonMatrix_shiftAppend_eq_one_iff hm]
    obtain ⟨_, hzero | hpos⟩ := isSuffixDetermined_skeletonOrder hm hnonneg x a
    · exfalso
      have h0 := hzero (prefixWord (Nat.sub_le m (skeletonOrder p)) x)
      rw [joinSuffix_prefixWord_suffixWord] at h0
      linarith
    · exact hpos
  · rintro ⟨⟨a, rfl⟩, hM⟩
    refine ⟨a, rfl, ?_⟩
    rw [suffixWord_shiftAppend hKle x a, skeletonMatrix_shiftAppend_eq_one_iff hm] at hM
    have ha := hM (prefixWord (Nat.sub_le m (skeletonOrder p)) x)
    rwa [joinSuffix_prefixWord_suffixWord] at ha

/-- Any positive `n`-step transition in `reducedMatrix p` projects via `suffixWord` to an `n`-step
path in `skeletonMatrix p` when `1 ≤ m`. -/
theorem skeletonMatrix_pow_eq_one_of_reducedMatrix_pow_pos (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) (n : ℕ) {x y : Fin m → A}
    (hpos : 0 < (reducedMatrix p ^ n) x y) :
    (skeletonMatrix p ^ n) (suffixWord (skeletonOrder_le_order p) x)
      (suffixWord (skeletonOrder_le_order p) y) = 1 := by
  have hPnonneg := reducedMatrix_nonneg hnonneg
  induction n generalizing y with
  | zero =>
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy] at hpos
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
      (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hPnonneg n x z) (hPnonneg z y))] at hpos
    obtain ⟨z, _, hz⟩ := hpos
    have hxz : 0 < (reducedMatrix p ^ n) x z := pos_of_mul_pos_left hz (hPnonneg z y)
    have hzy : 0 < reducedMatrix p z y :=
      pos_of_mul_pos_right hz (Matrix.pow_apply_nonneg hPnonneg n x z)
    rw [pow_succ]
    exact boolSemifield_matrix_mul_eq_one_of_step (ih hxz)
      ((reducedMatrix_pos_iff_skeletonMatrix_eq_one hm hnonneg z y).mp hzy).2

private lemma exists_trajectory_of_reducedMatrix_pow_pos (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) :
    ∀ (d : ℕ) {z y : Fin m → A}, 0 < (reducedMatrix p ^ d) z y →
      ∃ w : Fin (d + 1) → (Fin m → A),
        w ⟨0, by omega⟩ = z ∧ w ⟨d, by omega⟩ = y ∧
          ∀ t : Fin d,
            (∃ a : A, shiftAppend (w ⟨t.1, by omega⟩) a = w ⟨t.1 + 1, by omega⟩) ∧
              skeletonMatrix p
                (suffixWord (skeletonOrder_le_order p) (w ⟨t.1, by omega⟩))
                (suffixWord (skeletonOrder_le_order p) (w ⟨t.1 + 1, by omega⟩)) = 1
  | 0, z, y, hpos => by
    have hzy : z = y := by by_contra hne; simp [hne] at hpos
    exact ⟨fun _ ↦ z, rfl, hzy, fun t ↦ Fin.elim0 t⟩
  | d + 1, z, y, hpos => by
    have hPnonneg := reducedMatrix_nonneg hnonneg
    rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
      (fun u _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hPnonneg d z u) (hPnonneg u y))] at hpos
    obtain ⟨u, _, hu⟩ := hpos
    have hzu : 0 < (reducedMatrix p ^ d) z u := pos_of_mul_pos_left hu (hPnonneg u y)
    have huy : 0 < reducedMatrix p u y :=
      pos_of_mul_pos_right hu (Matrix.pow_apply_nonneg hPnonneg d z u)
    obtain ⟨w₀, hw0, hwd, hwstep⟩ :=
      exists_trajectory_of_reducedMatrix_pow_pos hm hnonneg d hzu
    refine ⟨fun i ↦ if hi : i.1 ≤ d then w₀ ⟨i.1, by omega⟩ else y,
      by dsimp; exact hw0, by simp, fun t ↦ ?_⟩
    by_cases ht : t.1 < d
    · simpa [show t.1 ≤ d by omega, show t.1 + 1 ≤ d by omega] using hwstep ⟨t.1, ht⟩
    · have hteq : t.1 = d := by omega
      simp only [show t.1 ≤ d by omega, ↓reduceDIte, show ¬ t.1 + 1 ≤ d by omega]
      rw [show w₀ ⟨t.1, by omega⟩ = u by simpa [hteq] using hwd]
      exact (reducedMatrix_pos_iff_skeletonMatrix_eq_one hm hnonneg u y).mp huy

/-- Every state reachable in at least `m - skeletonOrder p` steps of `reducedMatrix p` belongs to
`admissibleWords p` when `1 ≤ m`. -/
theorem mem_admissibleWords_of_reducedMatrix_pow_pos (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) {n : ℕ}
    (hn : m - skeletonOrder p ≤ n) {x y : Fin m → A}
    (hpos : 0 < (reducedMatrix p ^ n) x y) :
    y ∈ admissibleWords p := by
  set K := skeletonOrder p
  set d := m - K
  have hKle : K ≤ m := skeletonOrder_le_order p
  have hPnonneg := reducedMatrix_nonneg hnonneg
  rw [(Nat.sub_add_cancel hn).symm, pow_add, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
    (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hPnonneg (n - d) x z)
      (Matrix.pow_apply_nonneg hPnonneg d z y))] at hpos
  obtain ⟨z, _, hz⟩ := hpos
  have hzy : 0 < (reducedMatrix p ^ d) z y :=
    pos_of_mul_pos_right hz (Matrix.pow_apply_nonneg hPnonneg (n - d) x z)
  obtain ⟨w, _, hwd, hwstep⟩ := exists_trajectory_of_reducedMatrix_pow_pos hm hnonneg d hzy
  have hsuf_eq : ∀ (t : ℕ) (ht : t ≤ d),
      suffixWord hKle (w ⟨t, by omega⟩) = windowWord hKle y ⟨t, by omega⟩ := by
    intro t ht; funext j; simp only [suffixWord_apply, windowWord_apply]
    have hcoord := shiftAppend_chain_coord_eq (fun s ↦ (hwstep s).1) (d - t) t (by omega)
      (t + j.1) (by omega)
    rw [show (⟨m - K + j.1, by omega⟩ : Fin m) = ⟨t + j.1 + (d - t), by omega⟩ from
        Fin.ext (by dsimp; omega), hcoord,
      show (⟨t + (d - t), by omega⟩ : Fin (d + 1)) = ⟨d, by omega⟩ from Fin.ext (by dsimp; omega),
      hwd]
  rw [mem_admissibleWords_iff]
  intro t
  rw [← hsuf_eq t.1 (by omega), ← hsuf_eq (t.1 + 1) (by omega)]
  exact (hwstep t).2

private lemma exists_reducedMatrix_pow_pos_of_skeletonMatrix_pow_eq_one (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hnonneg : ∀ x a, 0 ≤ p x a) :
    ∀ (ℓ : ℕ) (x : Fin m → A) (v : Fin (skeletonOrder p) → A),
      (skeletonMatrix p ^ ℓ) (suffixWord (skeletonOrder_le_order p) x) v = 1 →
        ∃ z : Fin m → A,
          suffixWord (skeletonOrder_le_order p) z = v ∧ 0 < (reducedMatrix p ^ ℓ) x z
  | 0, x, v, hM => by
    have hxv : suffixWord (skeletonOrder_le_order p) x = v := by
      by_contra hne; simp [hne] at hM
    exact ⟨x, hxv, by simp⟩
  | ℓ + 1, x, v, hM => by
    rw [pow_succ, boolSemifield_matrix_mul_eq_one_iff] at hM
    obtain ⟨u, hMu, huv⟩ := hM
    obtain ⟨z₀, hz₀_suf, hz₀_pos⟩ :=
      exists_reducedMatrix_pow_pos_of_skeletonMatrix_pow_eq_one hm hnonneg ℓ x u hMu
    obtain ⟨a, rfl, _⟩ := (skeletonMatrix_eq_one_iff p u v).mp huv
    let z := shiftAppend z₀ a
    have hz_suf : suffixWord (skeletonOrder_le_order p) z = shiftAppend u a := by simp [z, hz₀_suf]
    have hz_step : 0 < reducedMatrix p z₀ z :=
      (reducedMatrix_pos_iff_skeletonMatrix_eq_one hm hnonneg z₀ z).mpr
        ⟨⟨a, rfl⟩, by rwa [hz₀_suf, hz_suf]⟩
    have hPnonneg := reducedMatrix_nonneg hnonneg
    refine ⟨z, hz_suf, ?_⟩
    rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
      (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hPnonneg ℓ x w) (hPnonneg w z))]
    exact ⟨z₀, Finset.mem_univ z₀, mul_pos hz₀_pos hz_step⟩

/-- Lifting an `ℓ`-step `skeletonMatrix` path from `suffixWord x` to `prefixWord y` (for
`y ∈ admissibleWords p`) produces a positive `(ℓ + (m - skeletonOrder p))`-step transition in
`reducedMatrix p` from `x` to `y` when `1 ≤ m`. -/
theorem reducedMatrix_pow_pos_of_skeletonMatrix_pow_eq_one (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) (ℓ : ℕ) {x y : Fin m → A}
    (hy : y ∈ admissibleWords p)
    (hM : (skeletonMatrix p ^ ℓ) (suffixWord (skeletonOrder_le_order p) x)
      (prefixWord (skeletonOrder_le_order p) y) = 1) :
    0 < (reducedMatrix p ^ (ℓ + (m - skeletonOrder p))) x y := by
  set K := skeletonOrder p
  set d := m - K
  have hKle : K ≤ m := skeletonOrder_le_order p
  obtain ⟨z, hz_suf, hz_pos⟩ :=
    exists_reducedMatrix_pow_pos_of_skeletonMatrix_pow_eq_one hm hnonneg ℓ x (prefixWord hKle y) hM
  let zStep : ∀ t : ℕ, t ≤ d → (Fin m → A) := fun t _ j ↦
    if hj : j.1 + t < m then z ⟨j.1 + t, hj⟩ else y ⟨j.1 + t - d, by omega⟩
  have hz0 : zStep 0 (Nat.zero_le d) = z := by funext j; simp [zStep, j.2]
  have hzd : zStep d le_rfl = y := by
    funext j; simp only [zStep]; split_ifs with hj
    · have hjK : j.1 < K := by omega
      rw [show (⟨j.1 + d, hj⟩ : Fin m) = ⟨m - K + j.1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact congrFun hz_suf ⟨j.1, hjK⟩
    · exact congrArg y (Fin.ext (by dsimp; omega))
  have hz_shift : ∀ (t : ℕ) (ht : t < d),
      zStep (t + 1) (by omega) = shiftAppend (zStep t (by omega)) (y ⟨K + t, by omega⟩) := by
    intro t ht; funext j; simp only [zStep, shiftAppend]
    by_cases hj1 : j.1 + 1 < m
    · rw [dite_eq_left_of_eq_true (eq_true hj1)]
      by_cases hjt : j.1 + (t + 1) < m
      · rw [dite_eq_left_of_eq_true (eq_true hjt),
          dite_eq_left_of_eq_true (eq_true (by dsimp; omega : (⟨j.1 + 1, hj1⟩ : Fin m).1 + t < m))]
        exact congrArg z (Fin.ext (by dsimp; omega))
      · rw [dite_eq_right_of_eq_false (eq_false hjt),
          dite_eq_right_of_eq_false (eq_false (by dsimp; omega :
            ¬ (⟨j.1 + 1, hj1⟩ : Fin m).1 + t < m))]
        exact congrArg y (Fin.ext (by dsimp; omega))
    · rw [dite_eq_right_of_eq_false (eq_false hj1),
        dite_eq_right_of_eq_false (eq_false (by omega : ¬ j.1 + (t + 1) < m))]
      exact congrArg y (Fin.ext (by dsimp; omega))
  have hz_win : ∀ (t : ℕ) (ht : t ≤ d),
      suffixWord hKle (zStep t ht) = windowWord hKle y ⟨t, by omega⟩ := by
    intro t ht; funext j; simp only [suffixWord_apply, zStep, windowWord_apply]; split_ifs with hj
    · have hjtK : j.1 + t < K := by omega
      rw [show (⟨m - K + j.1 + t, hj⟩ : Fin m) = ⟨m - K + (j.1 + t), by omega⟩ from
        Fin.ext (by dsimp; omega)]
      exact (congrFun hz_suf ⟨j.1 + t, hjtK⟩).trans (congrArg y (Fin.ext (by dsimp; omega)))
    · exact congrArg y (Fin.ext (by dsimp; omega))
  have hPnonneg := reducedMatrix_nonneg hnonneg
  have hy_adm := mem_admissibleWords_iff.mp hy
  have hchain : ∀ (s : ℕ) (hs : s ≤ d), 0 < (reducedMatrix p ^ s) z (zStep s hs) := by
    intro s; induction s with
    | zero => intro hs; rw [hz0]; simp
    | succ s ih =>
      intro hs; have hs_lt : s < d := by omega
      have hstep_pos : 0 < reducedMatrix p (zStep s (by omega)) (zStep (s + 1) hs) := by
        refine (reducedMatrix_pos_iff_skeletonMatrix_eq_one hm hnonneg _ _).mpr
          ⟨⟨y ⟨K + s, by omega⟩, (hz_shift s hs_lt).symm⟩, ?_⟩
        rw [hz_win s (by omega), hz_win (s + 1) hs]; exact hy_adm ⟨s, hs_lt⟩
      rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
        (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hPnonneg s z w)
          (hPnonneg w (zStep (s + 1) hs)))]
      exact ⟨zStep s (by omega), Finset.mem_univ _, mul_pos (ih (by omega)) hstep_pos⟩
  have hzy_pos : 0 < (reducedMatrix p ^ d) z y := by simpa only [hzd] using hchain d le_rfl
  rw [pow_add, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
    (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hPnonneg ℓ x w)
      (Matrix.pow_apply_nonneg hPnonneg d w y))]
  exact ⟨z, Finset.mem_univ z, mul_pos hz_pos hzy_pos⟩

end SkeletonMatrix

end Papers.arxiv_2601_06674
