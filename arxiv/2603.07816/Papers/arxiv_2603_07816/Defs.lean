module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Words.BlockSubstitution
public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.Combinatorics.Words.Normal
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Core Definitions for Infinite Words with Very Low Factor Complexity

This module defines the shared combinatorial, dynamical, and linear-algebraic concepts used across
the formalization of Mélodie Andrieu's lecture notes *Infinite Words with very Low Factor
Complexity: an introduction to Combinatorics on Words* (`arXiv:2603.07816`), built directly on
canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* Prefixes, shifts, counts, and basic classes: `prefixWord`, `shiftWord`, `letterCountInPrefix`,
  `factorCountInPrefix`, `IsSturmian`, `IsDAry`, `IsRightSpecial`, `IsLeftSpecial`,
  `rightExtensions`, `leftExtensions`, `usedLetters`.
* Frequencies and irrationality degrees: `HasFactorFreq`, `HasLetterFreq`, `HasLetterFreqs`,
  `letterFreq`, `AreRationallyIndependent`, `subseqFreqLimitSet`, `freqIrratDim`,
  `minIrratDegree`, `maxIrratDegree`.
* Substitutions, Sturmian renormalization, and run-lengths: `substList`, `substInf`, `sigma1`,
  `sigma2`, `sigmaBit`, `sturmianTypeOne`, `keptInRenorm`, `renormPos`, `renormLetter`,
  `sturmianRenorm`, `sturmianRenormType`, `runBoundary`, `runLengthSeq`, `wRotation`.
* Extension graphs, dendricity, Rauzy graphs, and flow matrices: `langLeftExtensions`,
  `langRightExtensions`, `ExtensionVertex`, `extensionGraphOfLang`, `IsDendricOfLang`,
  `extensionGraph`, `IsDendric`, `IsDendricBiInfinite`, `rauzyDigraph`, `IsSemiConnected`,
  `incidenceFlowMatrix`, `rightExtMatrix`, `leftExtMatrix`, `flowMatrix`.

## Source correspondence

Corresponds to definitions across Chapters 1–3 of `Valpo_Lecture.tex`
(`arXiv:2603.07816`):
* Ch. 1 §§1–3: `prefixWord`, `shiftWord`, `IsSturmian`, `IsRightSpecial`, `IsLeftSpecial`,
  `sigma1`, `sigma2`, `sturmianTypeOne`, `renormLetter`, `sturmianRenorm`, `runLengthSeq`,
  `HasLetterFreq`, `wRotation`.
* Ch. 2 §§2–7: `IsDAry`, `AreRationallyIndependent`, `subseqFreqLimitSet`, `minIrratDegree`,
  `maxIrratDegree`.
* Ch. 3 §§1, 4: `rauzyDigraph`, `IsSemiConnected`, `incidenceFlowMatrix`, `rightExtMatrix`,
  `leftExtMatrix`, `flowMatrix`, `extensionGraph`, `IsDendric`, `IsDendricBiInfinite`.

## Formalization Notes

None.
-/

public section

open Filter InfiniteWord Set Topology

namespace Papers.arxiv_2603_07816

/-! ### 1. Prefixes, Shifts, Counts, and Special Factors -/

section BasicWordDefs

variable {α : Type*}

/-- The prefix of length `n` of a right-infinite word `w : ℕ → α`. -/
def prefixWord (w : ℕ → α) (n : ℕ) : List α :=
  InfiniteWord.infSlice w 0 n

/-- Definitional expansion of `prefixWord`. -/
theorem prefixWord_def (w : ℕ → α) (n : ℕ) :
    prefixWord w n = InfiniteWord.infSlice w 0 n := by rfl

@[simp]
theorem length_prefixWord (w : ℕ → α) (n : ℕ) : (prefixWord w n).length = n := by
  rw [prefixWord_def, InfiniteWord.length_infSlice]

@[simp]
theorem prefixWord_zero (w : ℕ → α) : prefixWord w 0 = [] := by
  rw [prefixWord_def, InfiniteWord.infSlice_zero]

@[simp]
theorem prefixWord_one (w : ℕ → α) : prefixWord w 1 = [w 0] := by
  rw [prefixWord_def, InfiniteWord.infSlice_one]

theorem prefixWord_succ (w : ℕ → α) (n : ℕ) :
    prefixWord w (n + 1) = prefixWord w n ++ [w n] := by
  rw [prefixWord_def, InfiniteWord.infSlice_add, InfiniteWord.infSlice_one, Nat.zero_add]
  rfl

@[simp]
theorem getElem_prefixWord (w : ℕ → α) (n j : ℕ) (hj : j < (prefixWord w n).length) :
    (prefixWord w n)[j] = w j := by
  simp only [prefixWord_def, InfiniteWord.getElem_infSlice, Nat.zero_add]

theorem prefixWord_eq_list_infPrefix (w : ℕ → α) (n : ℕ) :
    prefixWord w n = List.infPrefix w n := by
  rw [prefixWord_def, ← InfiniteWord.list_infSlice_eq_infSlice, List.infSlice_zero_left]

/-- The `k`-step left shift `S^k(w)` of a right-infinite word `w : ℕ → α`. -/
def shiftWord (k : ℕ) (w : ℕ → α) : ℕ → α :=
  fun n ↦ w (n + k)

/-- Definitional expansion of `shiftWord`. -/
theorem shiftWord_def (k : ℕ) (w : ℕ → α) :
    shiftWord k w = fun n ↦ w (n + k) := by rfl

@[simp]
theorem shiftWord_apply (k : ℕ) (w : ℕ → α) (n : ℕ) :
    shiftWord k w n = w (n + k) := by rfl

@[simp]
theorem shiftWord_zero (w : ℕ → α) : shiftWord 0 w = w := by
  funext n; simp

theorem shiftWord_add (j k : ℕ) (w : ℕ → α) :
    shiftWord j (shiftWord k w) = shiftWord (j + k) w := by
  funext n; simp [Nat.add_assoc]

theorem shiftWord_iterate (k : ℕ) (w : ℕ → α) :
    (shiftWord 1)^[k] w = shiftWord k w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, shiftWord_add, Nat.add_comm]

theorem infSlice_shiftWord (k : ℕ) (w : ℕ → α) (i n : ℕ) :
    InfiniteWord.infSlice (shiftWord k w) i n = InfiniteWord.infSlice w (i + k) n := by
  refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
  simp only [InfiniteWord.getElem_infSlice, shiftWord_apply]
  congr 1; omega

/-- Number of occurrences of letter `a` in the length-`n` prefix of `w`. -/
noncomputable def letterCountInPrefix (w : ℕ → α) (a : α) (n : ℕ) : ℕ := by
  classical exact (prefixWord w n).count a

/-- Definitional expansion of `letterCountInPrefix`. -/
theorem letterCountInPrefix_def (w : ℕ → α) (a : α) (n : ℕ) :
    letterCountInPrefix w a n = (by classical exact (prefixWord w n).count a) := by rfl

@[simp]
theorem letterCountInPrefix_zero (w : ℕ → α) (a : α) :
    letterCountInPrefix w a 0 = 0 := by
  classical
  simp [letterCountInPrefix_def]

theorem letterCountInPrefix_succ_of_eq {w : ℕ → α} {a : α} {n : ℕ} (h : w n = a) :
    letterCountInPrefix w a (n + 1) = letterCountInPrefix w a n + 1 := by
  classical
  rw [letterCountInPrefix_def, letterCountInPrefix_def, prefixWord_succ, List.count_append,
    List.count_singleton]
  simp [h]

theorem letterCountInPrefix_succ_of_ne {w : ℕ → α} {a : α} {n : ℕ} (h : w n ≠ a) :
    letterCountInPrefix w a (n + 1) = letterCountInPrefix w a n := by
  classical
  rw [letterCountInPrefix_def, letterCountInPrefix_def, prefixWord_succ, List.count_append,
    List.count_singleton]
  simp [h]

theorem letterCountInPrefix_le (w : ℕ → α) (a : α) (n : ℕ) :
    letterCountInPrefix w a n ≤ n := by
  classical
  rw [letterCountInPrefix_def]
  exact (List.count_le_length).trans_eq (length_prefixWord w n)

theorem letterCountInPrefix_eq_card_filter (w : ℕ → α) (a : α) (n : ℕ) :
    letterCountInPrefix w a n = (by classical exact ((Finset.range n).filter (w · = a)).card) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : w n = a
    · simp [letterCountInPrefix_succ_of_eq h, h, ih]
    · simp [letterCountInPrefix_succ_of_ne h, h, ih]

theorem sum_letterCountInPrefix [Fintype α] (w : ℕ → α) (n : ℕ) :
    ∑ a : α, letterCountInPrefix w a n = n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : ∀ a : α,
        letterCountInPrefix w a (n + 1) =
          letterCountInPrefix w a n + if w n = a then 1 else 0 := fun a ↦ by
      by_cases h : w n = a
      · simp [letterCountInPrefix_succ_of_eq h, h]
      · simp [letterCountInPrefix_succ_of_ne h, h]
    simp [hsplit, Finset.sum_add_distrib, ih]

/-- Number of occurrences of a finite factor `u` in the length-`n` prefix of `w`. -/
noncomputable def factorCountInPrefix (w : ℕ → α) (u : List α) (n : ℕ) : ℕ := by
  classical exact InfiniteWord.wordOccurrenceCount u (prefixWord w n)

/-- Definitional expansion of `factorCountInPrefix`. -/
theorem factorCountInPrefix_def (w : ℕ → α) (u : List α) (n : ℕ) :
    factorCountInPrefix w u n =
      (by classical exact InfiniteWord.wordOccurrenceCount u (prefixWord w n)) := by rfl

theorem factorCountInPrefix_singleton (w : ℕ → α) (a : α) (n : ℕ) :
    factorCountInPrefix w [a] n = letterCountInPrefix w a n := by
  classical
  rw [factorCountInPrefix_def, letterCountInPrefix_def, InfiniteWord.wordOccurrenceCount_singleton]

theorem factorCountInPrefix_le (w : ℕ → α) (u : List α) (n : ℕ) :
    factorCountInPrefix w u n ≤ n := by
  classical
  rw [factorCountInPrefix_def]
  exact (InfiniteWord.wordOccurrenceCount_le_length u (prefixWord w n)).trans_eq
    (length_prefixWord w n)

/-- An infinite word `w` is Sturmian if its factor complexity satisfies `p_w(n) = n + 1`
for all `n : ℕ`. -/
def IsSturmian (w : ℕ → α) : Prop :=
  ∀ n : ℕ, InfiniteWord.oneSidedComplexity w n = n + 1

/-- Definitional expansion of `IsSturmian`. -/
theorem isSturmian_def (w : ℕ → α) :
    IsSturmian w = ∀ n : ℕ, InfiniteWord.oneSidedComplexity w n = n + 1 := by rfl

@[simp]
theorem isSturmian_iff {w : ℕ → α} :
    IsSturmian w ↔ ∀ n : ℕ, InfiniteWord.oneSidedComplexity w n = n + 1 := Iff.rfl

/-- An infinite word `w` is `d`-ary if exactly `d` distinct letters occur in `w`,
i.e., `p_w(1) = d`. -/
def IsDAry (d : ℕ) (w : ℕ → α) : Prop :=
  InfiniteWord.oneSidedComplexity w 1 = d

/-- Definitional expansion of `IsDAry`. -/
theorem isDAry_def (d : ℕ) (w : ℕ → α) :
    IsDAry d w = (InfiniteWord.oneSidedComplexity w 1 = d) := by rfl

@[simp]
theorem isDAry_iff {d : ℕ} {w : ℕ → α} :
    IsDAry d w ↔ InfiniteWord.oneSidedComplexity w 1 = d := Iff.rfl

/-- The set of letters occurring in `w`. -/
def usedLetters (w : ℕ → α) : Set α :=
  Set.range w

/-- Definitional expansion of `usedLetters`. -/
theorem usedLetters_def (w : ℕ → α) : usedLetters w = Set.range w := by rfl

@[simp]
theorem mem_usedLetters_iff {w : ℕ → α} {a : α} :
    a ∈ usedLetters w ↔ ∃ i : ℕ, w i = a := Iff.rfl

theorem ncard_usedLetters_eq_complexity_one (w : ℕ → α) :
    (usedLetters w).ncard = InfiniteWord.oneSidedComplexity w 1 := by
  rw [InfiniteWord.oneSidedComplexity_def]
  have hImg : (fun a : α ↦ [a]) '' usedLetters w = InfiniteWord.oneSidedLanguageOfLength w 1 := by
    ext u
    simp only [Set.mem_image, mem_usedLetters_iff, InfiniteWord.mem_oneSidedLanguageOfLength_iff,
      InfiniteWord.infSlice_one]
    constructor
    · rintro ⟨a, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨w i, ⟨i, rfl⟩, rfl⟩
  rw [← hImg, Set.ncard_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1)]

/-- Right extensions of a finite word `u` in `w`: letters `b` with `u ++ [b] ∈ L(w)`. -/
def rightExtensions (w : ℕ → α) (u : List α) : Set α :=
  {b | u ++ [b] ∈ InfiniteWord.oneSidedWordFactors w}

/-- Definitional expansion of `rightExtensions`. -/
theorem rightExtensions_def (w : ℕ → α) (u : List α) :
    rightExtensions w u = {b | u ++ [b] ∈ InfiniteWord.oneSidedWordFactors w} := by rfl

@[simp]
theorem mem_rightExtensions_iff {w : ℕ → α} {u : List α} {b : α} :
    b ∈ rightExtensions w u ↔ u ++ [b] ∈ InfiniteWord.oneSidedWordFactors w := Iff.rfl

/-- Left extensions of a finite word `u` in `w`: letters `a` with `a :: u ∈ L(w)`. -/
def leftExtensions (w : ℕ → α) (u : List α) : Set α :=
  {a | a :: u ∈ InfiniteWord.oneSidedWordFactors w}

/-- Definitional expansion of `leftExtensions`. -/
theorem leftExtensions_def (w : ℕ → α) (u : List α) :
    leftExtensions w u = {a | a :: u ∈ InfiniteWord.oneSidedWordFactors w} := by rfl

@[simp]
theorem mem_leftExtensions_iff {w : ℕ → α} {u : List α} {a : α} :
    a ∈ leftExtensions w u ↔ a :: u ∈ InfiniteWord.oneSidedWordFactors w := Iff.rfl

/-- A factor `u` of `w` is right-special if it admits at least two distinct right extensions. -/
def IsRightSpecial (w : ℕ → α) (u : List α) : Prop :=
  u ∈ InfiniteWord.oneSidedWordFactors w ∧
    ∃ a b : α, a ≠ b ∧ a ∈ rightExtensions w u ∧ b ∈ rightExtensions w u

/-- Definitional expansion of `IsRightSpecial`. -/
theorem isRightSpecial_def (w : ℕ → α) (u : List α) :
    IsRightSpecial w u = (u ∈ InfiniteWord.oneSidedWordFactors w ∧
      ∃ a b : α, a ≠ b ∧ a ∈ rightExtensions w u ∧ b ∈ rightExtensions w u) := by rfl

@[simp]
theorem isRightSpecial_iff {w : ℕ → α} {u : List α} :
    IsRightSpecial w u ↔ u ∈ InfiniteWord.oneSidedWordFactors w ∧
      ∃ a b : α, a ≠ b ∧ a ∈ rightExtensions w u ∧ b ∈ rightExtensions w u := Iff.rfl

/-- A factor `v` of `w` is left-special if it admits at least two distinct left extensions. -/
def IsLeftSpecial (w : ℕ → α) (v : List α) : Prop :=
  v ∈ InfiniteWord.oneSidedWordFactors w ∧
    ∃ a b : α, a ≠ b ∧ a ∈ leftExtensions w v ∧ b ∈ leftExtensions w v

/-- Definitional expansion of `IsLeftSpecial`. -/
theorem isLeftSpecial_def (w : ℕ → α) (v : List α) :
    IsLeftSpecial w v = (v ∈ InfiniteWord.oneSidedWordFactors w ∧
      ∃ a b : α, a ≠ b ∧ a ∈ leftExtensions w v ∧ b ∈ leftExtensions w v) := by rfl

@[simp]
theorem isLeftSpecial_iff {w : ℕ → α} {v : List α} :
    IsLeftSpecial w v ↔ v ∈ InfiniteWord.oneSidedWordFactors w ∧
      ∃ a b : α, a ≠ b ∧ a ∈ leftExtensions w v ∧ b ∈ leftExtensions w v := Iff.rfl

end BasicWordDefs

/-! ### 2. Factor Frequencies, Rational Independence, and Irrationality Degrees -/

section FrequencyDefs

variable {α : Type*}

/-- The finite word `u` has asymptotic frequency `f` in `w`. -/
def HasFactorFreq (w : ℕ → α) (u : List α) (f : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (factorCountInPrefix w u n : ℝ) / (n : ℝ)) atTop (𝓝 f)

/-- Definitional expansion of `HasFactorFreq`. -/
theorem hasFactorFreq_def (w : ℕ → α) (u : List α) (f : ℝ) :
    HasFactorFreq w u f =
      Tendsto (fun n : ℕ ↦ (factorCountInPrefix w u n : ℝ) / (n : ℝ)) atTop (𝓝 f) := by rfl

@[simp]
theorem hasFactorFreq_iff {w : ℕ → α} {u : List α} {f : ℝ} :
    HasFactorFreq w u f ↔
      Tendsto (fun n : ℕ ↦ (factorCountInPrefix w u n : ℝ) / (n : ℝ)) atTop (𝓝 f) := Iff.rfl

/-- The letter `a` has asymptotic frequency `f` in `w`. -/
def HasLetterFreq (w : ℕ → α) (a : α) (f : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (letterCountInPrefix w a n : ℝ) / (n : ℝ)) atTop (𝓝 f)

/-- Definitional expansion of `HasLetterFreq`. -/
theorem hasLetterFreq_def (w : ℕ → α) (a : α) (f : ℝ) :
    HasLetterFreq w a f =
      Tendsto (fun n : ℕ ↦ (letterCountInPrefix w a n : ℝ) / (n : ℝ)) atTop (𝓝 f) := by rfl

@[simp]
theorem hasLetterFreq_iff {w : ℕ → α} {a : α} {f : ℝ} :
    HasLetterFreq w a f ↔
      Tendsto (fun n : ℕ ↦ (letterCountInPrefix w a n : ℝ) / (n : ℝ)) atTop (𝓝 f) := Iff.rfl

theorem hasFactorFreq_singleton_iff {w : ℕ → α} {a : α} {f : ℝ} :
    HasFactorFreq w [a] f ↔ HasLetterFreq w a f := by
  simp only [hasFactorFreq_iff, hasLetterFreq_iff, factorCountInPrefix_singleton]

/-- Every letter `a : α` admits an asymptotic frequency in `w`. -/
def HasLetterFreqs (w : ℕ → α) : Prop :=
  ∀ a : α, ∃ f : ℝ, HasLetterFreq w a f

/-- Definitional expansion of `HasLetterFreqs`. -/
theorem hasLetterFreqs_def (w : ℕ → α) :
    HasLetterFreqs w = ∀ a : α, ∃ f : ℝ, HasLetterFreq w a f := by rfl

@[simp]
theorem hasLetterFreqs_iff {w : ℕ → α} :
    HasLetterFreqs w ↔ ∀ a : α, ∃ f : ℝ, HasLetterFreq w a f := Iff.rfl

/-- The letter frequency of `a` in `w` when it exists, and `0` otherwise. -/
noncomputable def letterFreq (w : ℕ → α) (a : α) : ℝ := by
  classical exact if h : ∃ f : ℝ, HasLetterFreq w a f then h.choose else 0

/-- Definitional expansion of `letterFreq`. -/
theorem letterFreq_def (w : ℕ → α) (a : α) :
    letterFreq w a =
      (by classical exact if h : ∃ f : ℝ, HasLetterFreq w a f then h.choose else 0) := by rfl

theorem hasLetterFreq_letterFreq {w : ℕ → α} {a : α} (h : ∃ f : ℝ, HasLetterFreq w a f) :
    HasLetterFreq w a (letterFreq w a) := by
  classical
  rw [letterFreq_def]
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

theorem HasLetterFreq.letterFreq_eq {w : ℕ → α} {a : α} {f : ℝ} (hf : HasLetterFreq w a f) :
    letterFreq w a = f :=
  tendsto_nhds_unique (hasLetterFreq_letterFreq ⟨f, hf⟩) hf

/-- A family of real numbers is rationally independent if it is `ℚ`-linearly independent. -/
def AreRationallyIndependent {ι : Type*} (f : ι → ℝ) : Prop :=
  LinearIndependent ℚ f

/-- Definitional expansion of `AreRationallyIndependent`. -/
theorem areRationallyIndependent_def {ι : Type*} (f : ι → ℝ) :
    AreRationallyIndependent f = LinearIndependent ℚ f := by rfl

@[simp]
theorem areRationallyIndependent_iff {ι : Type*} {f : ι → ℝ} :
    AreRationallyIndependent f ↔ LinearIndependent ℚ f := Iff.rfl

/-- The set `F_w` of subsequential limits of empirical letter-frequency vectors
`n ↦ (|pref_n(w)|_a / n)_{a : α}`. -/
def subseqFreqLimitSet (w : ℕ → α) : Set (α → ℝ) :=
  {f | ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ a : α, Tendsto (fun l : ℕ ↦ (letterCountInPrefix w a (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (f a))}

/-- Definitional expansion of `subseqFreqLimitSet`. -/
theorem subseqFreqLimitSet_def (w : ℕ → α) :
    subseqFreqLimitSet w = {f | ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ a : α, Tendsto (fun l : ℕ ↦ (letterCountInPrefix w a (φ l) : ℝ) / (φ l : ℝ))
        atTop (𝓝 (f a))} := by rfl

@[simp]
theorem mem_subseqFreqLimitSet_iff {w : ℕ → α} {f : α → ℝ} :
    f ∈ subseqFreqLimitSet w ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ a : α, Tendsto (fun l : ℕ ↦ (letterCountInPrefix w a (φ l) : ℝ) / (φ l : ℝ))
        atTop (𝓝 (f a)) := Iff.rfl

theorem subseqFreqLimitSet_nonempty [Finite α] (w : ℕ → α) :
    (subseqFreqLimitSet w).Nonempty := by
  let x : ℕ → α → ℝ := fun n a ↦ (letterCountInPrefix w a (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hmem : ∀ n : ℕ, x n ∈ Set.univ.pi (fun _ : α ↦ Set.Icc (0 : ℝ) 1) := by
    intro n a _
    refine ⟨by positivity, ?_⟩
    exact div_le_one_of_le₀ (by exact_mod_cast letterCountInPrefix_le w a (n + 1))
      (by positivity)
  have hcomp : IsCompact (Set.univ.pi (fun _ : α ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨f, -, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq hmem
  refine ⟨f, fun l ↦ ψ l + 1, fun i j hij ↦ Nat.add_lt_add_right (hψ hij) 1, fun a ↦ ?_⟩
  exact (tendsto_pi_nhds.mp hlim) a

private lemma tendsto_sum_finset_real {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 (g i))) :
    Tendsto (fun l ↦ ∑ i ∈ s, u i l) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem sum_eq_one_of_mem_subseqFreqLimitSet [Fintype α] {w : ℕ → α} {f : α → ℝ}
    (hf : f ∈ subseqFreqLimitSet w) : ∑ a : α, f a = 1 := by
  obtain ⟨φ, hφ, hlim⟩ := hf
  have hsum : Tendsto (fun l : ℕ ↦ ∑ a : α, (letterCountInPrefix w a (φ l) : ℝ) / (φ l : ℝ))
      atTop (𝓝 (∑ a : α, f a)) :=
    tendsto_sum_finset_real Finset.univ _ f fun a _ ↦ hlim a
  have hev : ∀ᶠ l : ℕ in atTop,
      (∑ a : α, (letterCountInPrefix w a (φ l) : ℝ) / (φ l : ℝ)) = 1 := by
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hpos : 0 < φ l :=
      lt_of_le_of_lt (Nat.zero_le _) (hφ (Nat.lt_of_lt_of_le Nat.zero_lt_one hl))
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_letterCountInPrefix,
      div_self (Nat.cast_ne_zero.mpr hpos.ne')]
  exact tendsto_nhds_unique hsum (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

theorem mem_Icc_of_mem_subseqFreqLimitSet {w : ℕ → α} {f : α → ℝ}
    (hf : f ∈ subseqFreqLimitSet w) (a : α) : f a ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨φ, -, hlim⟩ := hf
  exact isClosed_Icc.mem_of_tendsto (hlim a) (Eventually.of_forall fun l ↦
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast letterCountInPrefix_le w a (φ l))
      (Nat.cast_nonneg _)⟩)

/-- Dimension over `ℚ` of the `ℚ`-linear span of a real frequency tuple `f : α → ℝ`. -/
noncomputable def freqIrratDim (f : α → ℝ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range f))

/-- Definitional expansion of `freqIrratDim`. -/
theorem freqIrratDim_def (f : α → ℝ) :
    freqIrratDim f = Module.finrank ℚ (Submodule.span ℚ (Set.range f)) := by rfl

theorem freqIrratDim_le_card [Fintype α] (f : α → ℝ) :
    freqIrratDim f ≤ Fintype.card α := by
  classical
  rw [freqIrratDim_def]
  have hle := finrank_span_le_card (R := ℚ) (s := Set.range f)
  have hsub : (Set.range f).toFinset = Finset.univ.image f := by
    ext x; simp
  have hcard : (Set.range f).toFinset.card ≤ Fintype.card α := by
    rw [hsub]
    exact Finset.card_image_le.trans_eq Finset.card_univ
  exact hle.trans hcard

theorem freqIrratDim_pos_of_mem [Finite α] {w : ℕ → α} {f : α → ℝ}
    (hf : f ∈ subseqFreqLimitSet w) : 1 ≤ freqIrratDim f := by
  cases nonempty_fintype α
  rw [freqIrratDim_def]
  have hne : Submodule.span ℚ (Set.range f) ≠ ⊥ := by
    intro hbot
    have hzero : ∀ a : α, f a = 0 := fun a ↦ by
      have : f a ∈ (⊥ : Submodule ℚ ℝ) := hbot ▸ Submodule.subset_span ⟨a, rfl⟩
      exact (Submodule.mem_bot ℚ).mp this
    have hsum := sum_eq_one_of_mem_subseqFreqLimitSet hf
    simp [hzero] at hsum
  have hfd : FiniteDimensional ℚ (Submodule.span ℚ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range f)
  exact Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne))

/-- Minimal degree of irrationality `δ_w = min {dim Span_ℚ(f) | f ∈ F_w}`. -/
noncomputable def minIrratDegree (w : ℕ → α) : ℕ :=
  sInf (freqIrratDim '' subseqFreqLimitSet w)

/-- Definitional expansion of `minIrratDegree`. -/
theorem minIrratDegree_def (w : ℕ → α) :
    minIrratDegree w = sInf (freqIrratDim '' subseqFreqLimitSet w) := by rfl

/-- Maximal degree of irrationality `Δ_w = max {dim Span_ℚ(f) | f ∈ F_w}`. -/
noncomputable def maxIrratDegree (w : ℕ → α) : ℕ :=
  sSup (freqIrratDim '' subseqFreqLimitSet w)

/-- Definitional expansion of `maxIrratDegree`. -/
theorem maxIrratDegree_def (w : ℕ → α) :
    maxIrratDegree w = sSup (freqIrratDim '' subseqFreqLimitSet w) := by rfl

theorem bddAbove_image_freqIrratDim [Finite α] (w : ℕ → α) :
    BddAbove (freqIrratDim '' subseqFreqLimitSet w) := by
  cases nonempty_fintype α
  exact ⟨Fintype.card α, by rintro _ ⟨f, -, rfl⟩; exact freqIrratDim_le_card f⟩

theorem exists_mem_subseqFreqLimitSet_eq_minIrratDegree [Finite α] (w : ℕ → α) :
    ∃ f ∈ subseqFreqLimitSet w, freqIrratDim f = minIrratDegree w := by
  have hne : (freqIrratDim '' subseqFreqLimitSet w).Nonempty :=
    (subseqFreqLimitSet_nonempty w).image freqIrratDim
  obtain ⟨f, hf, hEq⟩ := Nat.sInf_mem hne
  exact ⟨f, hf, hEq⟩

theorem exists_mem_subseqFreqLimitSet_eq_maxIrratDegree [Finite α] (w : ℕ → α) :
    ∃ f ∈ subseqFreqLimitSet w, freqIrratDim f = maxIrratDegree w := by
  have hne : (freqIrratDim '' subseqFreqLimitSet w).Nonempty :=
    (subseqFreqLimitSet_nonempty w).image freqIrratDim
  obtain ⟨f, hf, hEq⟩ := Nat.sSup_mem hne (bddAbove_image_freqIrratDim w)
  exact ⟨f, hf, hEq⟩

theorem minIrratDegree_le_of_mem {w : ℕ → α} {f : α → ℝ} (hf : f ∈ subseqFreqLimitSet w) :
    minIrratDegree w ≤ freqIrratDim f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

theorem le_maxIrratDegree_of_mem [Finite α] {w : ℕ → α} {f : α → ℝ}
    (hf : f ∈ subseqFreqLimitSet w) :
    freqIrratDim f ≤ maxIrratDegree w :=
  le_csSup (bddAbove_image_freqIrratDim w) ⟨f, hf, rfl⟩

theorem minIrratDegree_le_maxIrratDegree [Finite α] (w : ℕ → α) :
    minIrratDegree w ≤ maxIrratDegree w := by
  obtain ⟨f, hf, hEq⟩ := exists_mem_subseqFreqLimitSet_eq_minIrratDegree w
  rw [← hEq]
  exact le_maxIrratDegree_of_mem hf

theorem minIrratDegree_pos [Finite α] (w : ℕ → α) :
    1 ≤ minIrratDegree w := by
  obtain ⟨f, hf, hEq⟩ := exists_mem_subseqFreqLimitSet_eq_minIrratDegree w
  rw [← hEq]
  exact freqIrratDim_pos_of_mem hf

theorem maxIrratDegree_pos [Finite α] (w : ℕ → α) :
    1 ≤ maxIrratDegree w :=
  (minIrratDegree_pos w).trans (minIrratDegree_le_maxIrratDegree w)

theorem subseqFreqLimitSet_eq_singleton_of_hasLetterFreqs {w : ℕ → α} (hw : HasLetterFreqs w) :
    subseqFreqLimitSet w = {letterFreq w} := by
  ext f
  simp only [mem_subseqFreqLimitSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨φ, hφ, hlim⟩
    funext a
    have hfa := hasLetterFreq_letterFreq (hw a)
    exact tendsto_nhds_unique (hlim a) (hfa.comp hφ.tendsto_atTop)
  · rintro rfl
    exact ⟨id, strictMono_id, fun a ↦ hasLetterFreq_letterFreq (hw a)⟩

theorem minIrratDegree_eq_of_hasLetterFreqs {w : ℕ → α} (hw : HasLetterFreqs w) :
    minIrratDegree w = freqIrratDim (letterFreq w) := by
  rw [minIrratDegree_def, subseqFreqLimitSet_eq_singleton_of_hasLetterFreqs hw, Set.image_singleton,
    csInf_singleton]

theorem maxIrratDegree_eq_of_hasLetterFreqs {w : ℕ → α} (hw : HasLetterFreqs w) :
    maxIrratDegree w = freqIrratDim (letterFreq w) := by
  rw [maxIrratDegree_def, subseqFreqLimitSet_eq_singleton_of_hasLetterFreqs hw, Set.image_singleton,
    csSup_singleton]

end FrequencyDefs

/-! ### 3. Substitutions, Sturmian Renormalization, Run-Lengths, and Rotation Words -/

section SubstitutionsAndSturmian

variable {α β : Type*}

/-- Extension of a substitution `σ : α → List β` to finite words by concatenation. -/
def substList (σ : α → List β) (u : List α) : List β :=
  u.flatMap σ

/-- Definitional expansion of `substList`. -/
theorem substList_def (σ : α → List β) (u : List α) :
    substList σ u = u.flatMap σ := by rfl

@[simp]
theorem substList_nil (σ : α → List β) : substList σ [] = [] := by rfl

@[simp]
theorem substList_cons (σ : α → List β) (a : α) (u : List α) :
    substList σ (a :: u) = σ a ++ substList σ u := by rfl

theorem substList_singleton (σ : α → List β) (a : α) :
    substList σ [a] = σ a := by
  simp [substList_def]

@[simp]
theorem substList_append (σ : α → List β) (u v : List α) :
    substList σ (u ++ v) = substList σ u ++ substList σ v := by
  simp [substList_def]

theorem substList_comp {γ : Type*} (τ : β → List γ) (σ : α → List β) (u : List α) :
    substList τ (substList σ u) = substList (fun a ↦ substList τ (σ a)) u := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih]

/-- Length of `substList σ (prefixWord w k)`. -/
def substPrefixLen (σ : α → List β) (w : ℕ → α) (k : ℕ) : ℕ :=
  (substList σ (prefixWord w k)).length

/-- Definitional expansion of `substPrefixLen`. -/
theorem substPrefixLen_def (σ : α → List β) (w : ℕ → α) (k : ℕ) :
    substPrefixLen σ w k = (substList σ (prefixWord w k)).length := by rfl

@[simp]
theorem substPrefixLen_zero (σ : α → List β) (w : ℕ → α) :
    substPrefixLen σ w 0 = 0 := by
  simp [substPrefixLen_def]

theorem substPrefixLen_succ (σ : α → List β) (w : ℕ → α) (k : ℕ) :
    substPrefixLen σ w (k + 1) = substPrefixLen σ w k + (σ (w k)).length := by
  rw [substPrefixLen_def, substPrefixLen_def, prefixWord_succ, substList_append,
    substList_singleton, List.length_append]

theorem le_substPrefixLen_of_nonempty {σ : α → List β} (hσ : ∀ a, σ a ≠ []) (w : ℕ → α) :
    ∀ k : ℕ, k ≤ substPrefixLen σ w k
  | 0 => Nat.zero_le _
  | k + 1 => by
    rw [substPrefixLen_succ]
    have hpos : 1 ≤ (σ (w k)).length := List.length_pos_iff.mpr (hσ (w k))
    have ih := le_substPrefixLen_of_nonempty hσ w k
    omega

/-- Image of a right-infinite word `w : ℕ → α` under a non-erasing substitution `σ : α → List β`.
Defined via prefix concatenation of `σ (w 0) ++ σ (w 1) ++ ...`. -/
def substInf (σ : α → List β) (hσ : ∀ a, σ a ≠ []) (w : ℕ → α) (n : ℕ) : β :=
  (substList σ (prefixWord w (n + 1)))[n]'(by
    have hle := le_substPrefixLen_of_nonempty hσ w (n + 1)
    rw [substPrefixLen_def] at hle
    omega)

/-- Definitional expansion of `substInf`. -/
theorem substInf_def (σ : α → List β) (hσ : ∀ a, σ a ≠ []) (w : ℕ → α) (n : ℕ) :
    substInf σ hσ w n = (substList σ (prefixWord w (n + 1)))[n]'(by
      have hle := le_substPrefixLen_of_nonempty hσ w (n + 1)
      rw [substPrefixLen_def] at hle
      omega) := by rfl

private lemma substList_prefixWord_prefix {σ : α → List β} (w : ℕ → α) {m n : ℕ} (hmn : m ≤ n) :
    substList σ (prefixWord w m) <+: substList σ (prefixWord w n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [prefixWord_def, prefixWord_def, InfiniteWord.infSlice_add, substList_append]
  exact List.prefix_append _ _

theorem substInf_eq_getElem {σ : α → List β} (hσ : ∀ a, σ a ≠ []) (w : ℕ → α) {k n : ℕ}
    (hn : n < (substList σ (prefixWord w k)).length) :
    substInf σ hσ w n = (substList σ (prefixWord w k))[n] := by
  rw [substInf_def]
  rcases le_total k (n + 1) with hle | hle
  · exact (List.IsPrefix.getElem (substList_prefixWord_prefix w hle) hn).symm
  · exact List.IsPrefix.getElem (substList_prefixWord_prefix w hle) _

theorem prefixWord_substInf (σ : α → List β) (hσ : ∀ a, σ a ≠ []) (w : ℕ → α) (k : ℕ) :
    prefixWord (substInf σ hσ w) (substPrefixLen σ w k) = substList σ (prefixWord w k) := by
  refine List.ext_getElem (by rw [length_prefixWord, substPrefixLen_def]) fun j hj _ ↦ ?_
  rw [getElem_prefixWord]
  exact substInf_eq_getElem hσ w (by rwa [length_prefixWord, substPrefixLen_def] at hj)

theorem substInf_concatStreamsTo (σ : α → List β) (hσ : ∀ a, σ a ≠ []) (w : ℕ → α) :
    InfiniteWord.ConcatStreamsTo (fun m ↦ σ (w m)) (substInf σ hσ w) := by
  rw [InfiniteWord.concatStreamsTo_iff_of_ne_nil (fun m ↦ hσ (w m))]
  intro M
  have heq : (List.range M).flatMap (fun m ↦ σ (w m)) = substList σ (prefixWord w M) := by
    rw [prefixWord_eq_list_infPrefix, List.infPrefix_def, substList_def, List.flatMap_map]
  rw [heq, ← prefixWord_eq_list_infPrefix, ← substPrefixLen_def, prefixWord_substInf]

/-- Sturmian substitution `σ₁ : 1 ↦ 1, 2 ↦ 12` encoded on `Fin 2` (`0 = 1`, `1 = 2`). -/
def sigma1 : Fin 2 → List (Fin 2)
  | 0 => [0]
  | 1 => [0, 1]

/-- Sturmian substitution `σ₂ : 1 ↦ 21, 2 ↦ 2` encoded on `Fin 2` (`0 = 1`, `1 = 2`). -/
def sigma2 : Fin 2 → List (Fin 2)
  | 0 => [1, 0]
  | 1 => [1]

/-- Indexed Sturmian substitution: `sigmaBit 0 = sigma1`, `sigmaBit 1 = sigma2`. -/
def sigmaBit : Fin 2 → Fin 2 → List (Fin 2)
  | 0 => sigma1
  | 1 => sigma2

@[simp] theorem sigma1_zero : sigma1 0 = [0] := by rfl
@[simp] theorem sigma1_one : sigma1 1 = [0, 1] := by rfl
@[simp] theorem sigma2_zero : sigma2 0 = [1, 0] := by rfl
@[simp] theorem sigma2_one : sigma2 1 = [1] := by rfl
@[simp] theorem sigmaBit_zero : sigmaBit 0 = sigma1 := by rfl
@[simp] theorem sigmaBit_one : sigmaBit 1 = sigma2 := by rfl

theorem sigma1_ne_nil (a : Fin 2) : sigma1 a ≠ [] := by fin_cases a <;> simp
theorem sigma2_ne_nil (a : Fin 2) : sigma2 a ≠ [] := by fin_cases a <;> simp
theorem sigmaBit_ne_nil (i a : Fin 2) : sigmaBit i a ≠ [] := by
  fin_cases i <;> fin_cases a <;> simp

/-- Predicate asserting that a binary word `w : ℕ → Fin 2` is of Sturmian type `1`
(i.e. contains the factor `11`, encoded as `[0, 0]`). -/
def sturmianTypeOne (w : ℕ → Fin 2) : Prop :=
  [0, 0] ∈ InfiniteWord.oneSidedWordFactors w

/-- Definitional expansion of `sturmianTypeOne`. -/
theorem sturmianTypeOne_def (w : ℕ → Fin 2) :
    sturmianTypeOne w = ([0, 0] ∈ InfiniteWord.oneSidedWordFactors w) := by rfl

@[simp]
theorem sturmianTypeOne_iff {w : ℕ → Fin 2} :
    sturmianTypeOne w ↔ [0, 0] ∈ InfiniteWord.oneSidedWordFactors w := Iff.rfl

/-- Indicator of positions kept when applying the erasing operator `R_i`:
a position `k` is erased iff `w k = i` and `w (k + 1) = 1 - i`. -/
def keptInRenorm (i : Fin 2) (w : ℕ → Fin 2) (k : ℕ) : Bool :=
  decide (¬ (w k = i ∧ w (k + 1) = 1 - i))

/-- Definitional expansion of `keptInRenorm`. -/
theorem keptInRenorm_def (i : Fin 2) (w : ℕ → Fin 2) (k : ℕ) :
    keptInRenorm i w k = decide (¬ (w k = i ∧ w (k + 1) = 1 - i)) := by rfl

@[simp]
theorem keptInRenorm_eq_true_iff (i : Fin 2) (w : ℕ → Fin 2) (k : ℕ) :
    keptInRenorm i w k = true ↔ ¬ (w k = i ∧ w (k + 1) = 1 - i) := by
  rw [keptInRenorm_def, decide_eq_true_iff]

theorem keptInRenorm_succ_of_false {i : Fin 2} {w : ℕ → Fin 2} {k : ℕ}
    (h : keptInRenorm i w k = false) : keptInRenorm i w (k + 1) = true := by
  have h1 : w k = i ∧ w (k + 1) = 1 - i := by
    rw [keptInRenorm_def, decide_eq_false_iff_not, not_not] at h
    exact h
  rw [keptInRenorm_eq_true_iff]
  rintro ⟨h2, -⟩
  have hne : (1 : Fin 2) - i ≠ i := by fin_cases i <;> decide
  exact hne (h1.2.symm.trans h2)

/-- The `n`-th position in `w` surviving the erasing operator `R_i`. -/
def renormPos (i : Fin 2) (w : ℕ → Fin 2) : ℕ → ℕ
  | 0 => if keptInRenorm i w 0 then 0 else 1
  | n + 1 =>
    let p := renormPos i w n + 1
    if keptInRenorm i w p then p else p + 1

/-- Definitional expansion of `renormPos` at `0`. -/
theorem renormPos_zero (i : Fin 2) (w : ℕ → Fin 2) :
    renormPos i w 0 = if keptInRenorm i w 0 then 0 else 1 := by rfl

/-- Definitional expansion of `renormPos` at `n + 1`. -/
theorem renormPos_succ (i : Fin 2) (w : ℕ → Fin 2) (n : ℕ) :
    renormPos i w (n + 1) =
      if keptInRenorm i w (renormPos i w n + 1) then renormPos i w n + 1
      else renormPos i w n + 2 := by rfl

theorem keptInRenorm_renormPos (i : Fin 2) (w : ℕ → Fin 2) :
    ∀ n : ℕ, keptInRenorm i w (renormPos i w n) = true
  | 0 => by
    rw [renormPos_zero]
    cases h : keptInRenorm i w 0
    · simpa using keptInRenorm_succ_of_false h
    · simp [h]
  | n + 1 => by
    rw [renormPos_succ]
    cases h : keptInRenorm i w (renormPos i w n + 1)
    · simpa using keptInRenorm_succ_of_false h
    · simp [h]

theorem renormPos_strictMono (i : Fin 2) (w : ℕ → Fin 2) :
    StrictMono (renormPos i w) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [renormPos_succ]
    split_ifs <;> omega

/-- The renormalization operator `R_i(w)` erasing the letter `i` immediately preceding each `1 - i`.
-/
def renormLetter (i : Fin 2) (w : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  w (renormPos i w n)

/-- Definitional expansion of `renormLetter`. -/
theorem renormLetter_def (i : Fin 2) (w : ℕ → Fin 2) :
    renormLetter i w = fun n ↦ w (renormPos i w n) := by rfl

@[simp]
theorem renormLetter_apply (i : Fin 2) (w : ℕ → Fin 2) (n : ℕ) :
    renormLetter i w n = w (renormPos i w n) := by rfl

/-- The Sturmian renormalization map `R(w)`: applies `R_1` if `w` has type `1`, and `R_2`
otherwise. -/
noncomputable def sturmianRenorm (w : ℕ → Fin 2) : ℕ → Fin 2 := by
  classical exact if sturmianTypeOne w then renormLetter 0 w else renormLetter 1 w

/-- Definitional expansion of `sturmianRenorm`. -/
theorem sturmianRenorm_def (w : ℕ → Fin 2) :
    sturmianRenorm w =
      (by classical exact if sturmianTypeOne w then renormLetter 0 w else renormLetter 1 w) := by
  rfl

theorem sturmianRenorm_of_typeOne {w : ℕ → Fin 2} (h : sturmianTypeOne w) :
    sturmianRenorm w = renormLetter 0 w := by
  classical simp only [sturmianRenorm_def, h, ↓reduceIte]

theorem sturmianRenorm_of_not_typeOne {w : ℕ → Fin 2} (h : ¬ sturmianTypeOne w) :
    sturmianRenorm w = renormLetter 1 w := by
  classical simp only [sturmianRenorm_def, h, ↓reduceIte]

/-- The sequence of renormalization types `(i_n) ∈ {0, 1}^ℕ` under iteration of `R` on `w`
(`0` denotes `R_1`, `1` denotes `R_2`). -/
noncomputable def sturmianRenormType (w : ℕ → Fin 2) (n : ℕ) : Fin 2 := by
  classical exact if sturmianTypeOne (sturmianRenorm^[n] w) then 0 else 1

/-- Definitional expansion of `sturmianRenormType`. -/
theorem sturmianRenormType_def (w : ℕ → Fin 2) (n : ℕ) :
    sturmianRenormType w n =
      (by classical exact if sturmianTypeOne (sturmianRenorm^[n] w) then 0 else 1) := by rfl

/-- Expected letter in block `k` of the run-length decomposition `0^{b_0} 1^{b_1} 0^{b_2} ...`. -/
def runBlockLetter (k : ℕ) : Fin 2 :=
  if k % 2 = 0 then 0 else 1

@[simp] theorem runBlockLetter_zero : runBlockLetter 0 = 0 := by rfl
@[simp] theorem runBlockLetter_one : runBlockLetter 1 = 1 := by rfl
theorem runBlockLetter_succ (k : ℕ) : runBlockLetter (k + 1) = 1 - runBlockLetter k := by
  unfold runBlockLetter
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [Nat.add_mod, h]

/-- Starting index of block `k` in the alternating run-length decomposition
`0^{b_0} 1^{b_1} 0^{b_2} ...` of a binary sequence `t : ℕ → Fin 2`. -/
noncomputable def runBoundary (t : ℕ → Fin 2) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sInf {m : ℕ | runBoundary t k ≤ m ∧ t m ≠ runBlockLetter k}

/-- Definitional expansion of `runBoundary` at `0`. -/
@[simp]
theorem runBoundary_zero (t : ℕ → Fin 2) : runBoundary t 0 = 0 := by rfl

/-- Definitional expansion of `runBoundary` at `k + 1`. -/
theorem runBoundary_succ (t : ℕ → Fin 2) (k : ℕ) :
    runBoundary t (k + 1) = sInf {m : ℕ | runBoundary t k ≤ m ∧ t m ≠ runBlockLetter k} := by rfl

/-- The run-length sequence `(b_k)_{k ∈ ℕ}` of `t : ℕ → Fin 2`, where `b_0` counts the initial
consecutive occurrences of `0` before the first `1`, `b_1` counts the ensuing `1`s, and so on. -/
noncomputable def runLengthSeq (t : ℕ → Fin 2) (k : ℕ) : ℕ :=
  runBoundary t (k + 1) - runBoundary t k

/-- Definitional expansion of `runLengthSeq`. -/
theorem runLengthSeq_def (t : ℕ → Fin 2) (k : ℕ) :
    runLengthSeq t k = runBoundary t (k + 1) - runBoundary t k := by rfl

/-- Circle rotation coding word `w_rotation(y, α)` on `Fin 2`:
`0` (letter `1`) when `Int.fract (y + n * α) ∈ [0, 1 - α)`, and `1` (letter `2`) otherwise. -/
noncomputable def wRotation (y α : ℝ) (n : ℕ) : Fin 2 := by
  classical exact if Int.fract (y + (n : ℝ) * α) < 1 - α then 0 else 1

/-- Definitional expansion of `wRotation`. -/
theorem wRotation_def (y α : ℝ) :
    wRotation y α = fun n ↦
      (by classical exact if Int.fract (y + (n : ℝ) * α) < 1 - α then 0 else 1) := by rfl

@[simp]
theorem wRotation_apply (y α : ℝ) (n : ℕ) :
    wRotation y α n =
      (by classical exact if Int.fract (y + (n : ℝ) * α) < 1 - α then 0 else 1) := by rfl

end SubstitutionsAndSturmian

/-! ### 4. Extension Graphs, Dendricity, Rauzy Graphs, and Flow Matrices -/

section GraphsAndMatrices

variable {α : Type*}

/-- Left extensions of `u` inside a language `L : Set (List α)`. -/
def langLeftExtensions (L : Set (List α)) (u : List α) : Set α :=
  {a | a :: u ∈ L}

/-- Definitional expansion of `langLeftExtensions`. -/
theorem langLeftExtensions_def (L : Set (List α)) (u : List α) :
    langLeftExtensions L u = {a | a :: u ∈ L} := by rfl

@[simp]
theorem mem_langLeftExtensions_iff {L : Set (List α)} {u : List α} {a : α} :
    a ∈ langLeftExtensions L u ↔ a :: u ∈ L := Iff.rfl

/-- Right extensions of `u` inside a language `L : Set (List α)`. -/
def langRightExtensions (L : Set (List α)) (u : List α) : Set α :=
  {b | u ++ [b] ∈ L}

/-- Definitional expansion of `langRightExtensions`. -/
theorem langRightExtensions_def (L : Set (List α)) (u : List α) :
    langRightExtensions L u = {b | u ++ [b] ∈ L} := by rfl

@[simp]
theorem mem_langRightExtensions_iff {L : Set (List α)} {u : List α} {b : α} :
    b ∈ langRightExtensions L u ↔ u ++ [b] ∈ L := Iff.rfl

/-- Vertex type `L(u) ⊔ R(u)` of the bipartite extension graph of `u` in language `L`. -/
abbrev ExtensionVertex (L : Set (List α)) (u : List α) : Type _ :=
  langLeftExtensions L u ⊕ langRightExtensions L u

/-- The undirected bipartite extension graph `Ext(u) = (L(u) ⊔ R(u), B(u))` of `u` in `L`,
with an edge between `a ∈ L(u)` and `b ∈ R(u)` iff `a :: u ++ [b] ∈ L`. -/
def extensionGraphOfLang (L : Set (List α)) (u : List α) :
    SimpleGraph (ExtensionVertex L u) where
  Adj x y := match x, y with
    | .inl a, .inr b => a.1 :: (u ++ [b.1]) ∈ L
    | .inr b, .inl a => a.1 :: (u ++ [b.1]) ∈ L
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x ↦ by cases x <;> exact id⟩

@[simp]
theorem extensionGraphOfLang_adj_inl_inr (L : Set (List α)) (u : List α)
    (a : langLeftExtensions L u) (b : langRightExtensions L u) :
    (extensionGraphOfLang L u).Adj (.inl a) (.inr b) ↔ a.1 :: (u ++ [b.1]) ∈ L := Iff.rfl

@[simp]
theorem extensionGraphOfLang_adj_inr_inl (L : Set (List α)) (u : List α)
    (b : langRightExtensions L u) (a : langLeftExtensions L u) :
    (extensionGraphOfLang L u).Adj (.inr b) (.inl a) ↔ a.1 :: (u ++ [b.1]) ∈ L := Iff.rfl

@[simp]
theorem extensionGraphOfLang_adj_inl_inl (L : Set (List α)) (u : List α)
    (a a' : langLeftExtensions L u) :
    ¬ (extensionGraphOfLang L u).Adj (.inl a) (.inl a') := id

@[simp]
theorem extensionGraphOfLang_adj_inr_inr (L : Set (List α)) (u : List α)
    (b b' : langRightExtensions L u) :
    ¬ (extensionGraphOfLang L u).Adj (.inr b) (.inr b') := id

/-- A language `L` is dendric if the extension graph of every word in `L` is a tree. -/
def IsDendricOfLang (L : Set (List α)) : Prop :=
  ∀ u ∈ L, (extensionGraphOfLang L u).IsTree

/-- Definitional expansion of `IsDendricOfLang`. -/
theorem isDendricOfLang_def (L : Set (List α)) :
    IsDendricOfLang L = ∀ u ∈ L, (extensionGraphOfLang L u).IsTree := by rfl

@[simp]
theorem isDendricOfLang_iff {L : Set (List α)} :
    IsDendricOfLang L ↔ ∀ u ∈ L, (extensionGraphOfLang L u).IsTree := Iff.rfl

/-- Extension graph `Ext(u)` of a factor `u` in a one-sided infinite word `w : ℕ → α`. -/
def extensionGraph (w : ℕ → α) (u : List α) :
    SimpleGraph (ExtensionVertex (InfiniteWord.oneSidedWordFactors w) u) :=
  extensionGraphOfLang (InfiniteWord.oneSidedWordFactors w) u

/-- Definitional expansion of `extensionGraph`. -/
theorem extensionGraph_def (w : ℕ → α) (u : List α) :
    extensionGraph w u = extensionGraphOfLang (InfiniteWord.oneSidedWordFactors w) u := by rfl

/-- A one-sided infinite word `w : ℕ → α` is dendric if every factor's extension graph is a tree.
-/
def IsDendric (w : ℕ → α) : Prop :=
  IsDendricOfLang (InfiniteWord.oneSidedWordFactors w)

/-- Definitional expansion of `IsDendric`. -/
theorem isDendric_def (w : ℕ → α) :
    IsDendric w = IsDendricOfLang (InfiniteWord.oneSidedWordFactors w) := by rfl

@[simp]
theorem isDendric_iff {w : ℕ → α} :
    IsDendric w ↔ ∀ u ∈ InfiniteWord.oneSidedWordFactors w, (extensionGraph w u).IsTree := Iff.rfl

/-- A bi-infinite word `w : ℤ → α` is dendric if every factor's extension graph is a tree. -/
def IsDendricBiInfinite (w : ℤ → α) : Prop :=
  IsDendricOfLang (InfiniteWord.biLanguage w)

/-- Definitional expansion of `IsDendricBiInfinite`. -/
theorem isDendricBiInfinite_def (w : ℤ → α) :
    IsDendricBiInfinite w = IsDendricOfLang (InfiniteWord.biLanguage w) := by rfl

@[simp]
theorem isDendricBiInfinite_iff {w : ℤ → α} :
    IsDendricBiInfinite w ↔
      ∀ u ∈ InfiniteWord.biLanguage w,
        (extensionGraphOfLang (InfiniteWord.biLanguage w) u).IsTree := Iff.rfl

/-- A directed graph `D` is semi-connected if for every pair of vertices `u, v`,
there is a directed walk from `u` to `v` or from `v` to `u`. -/
def IsSemiConnected {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen D.Adj u v ∨ Relation.ReflTransGen D.Adj v u

/-- Definitional expansion of `IsSemiConnected`. -/
theorem isSemiConnected_def {V : Type*} (D : Digraph V) :
    IsSemiConnected D =
      ∀ u v : V, Relation.ReflTransGen D.Adj u v ∨ Relation.ReflTransGen D.Adj v u := by rfl

@[simp]
theorem isSemiConnected_iff {V : Type*} {D : Digraph V} :
    IsSemiConnected D ↔
      ∀ u v : V, Relation.ReflTransGen D.Adj u v ∨ Relation.ReflTransGen D.Adj v u := Iff.rfl

/-- The digraph induced by edge endpoint maps `src tgt : E → V`. -/
def incidenceDigraph {V E : Type*} (src tgt : E → V) : Digraph V where
  Adj u v := ∃ e : E, src e = u ∧ tgt e = v

@[simp]
theorem incidenceDigraph_adj {V E : Type*} (src tgt : E → V) (u v : V) :
    (incidenceDigraph src tgt).Adj u v ↔ ∃ e : E, src e = u ∧ tgt e = v := Iff.rfl

/-- The Rauzy digraph `G_w(n)` on length-`n` factors of `w`, with directed edges given by
length-`(n + 1)` factors joining their length-`n` prefix to their length-`n` suffix. -/
def rauzyDigraph (w : ℕ → α) (n : ℕ) :
    Digraph (InfiniteWord.oneSidedLanguageOfLength w n) where
  Adj u v := ∃ e ∈ InfiniteWord.oneSidedLanguageOfLength w (n + 1),
    e.take n = u.1 ∧ e.drop 1 = v.1

@[simp]
theorem rauzyDigraph_adj (w : ℕ → α) (n : ℕ)
    (u v : InfiniteWord.oneSidedLanguageOfLength w n) :
    (rauzyDigraph w n).Adj u v ↔
      ∃ e ∈ InfiniteWord.oneSidedLanguageOfLength w (n + 1),
        e.take n = u.1 ∧ e.drop 1 = v.1 := Iff.rfl

/-- The flow (signed incidence) matrix of any directed multigraph given by `src tgt : E → V`:
entry `(u, e)` is `(1 if src e = u else 0) - (1 if tgt e = u else 0)`. -/
noncomputable def incidenceFlowMatrix (K : Type*) [Ring K] {V E : Type*}
    (src tgt : E → V) : Matrix V E K := by
  classical
  exact Matrix.of fun u e ↦ (if src e = u then (1 : K) else 0) - if tgt e = u then 1 else 0

/-- Definitional expansion of `incidenceFlowMatrix`. -/
theorem incidenceFlowMatrix_def (K : Type*) [Ring K] {V E : Type*} (src tgt : E → V) :
    incidenceFlowMatrix K src tgt = (by
      classical
      exact Matrix.of fun u e ↦
        (if src e = u then (1 : K) else 0) - if tgt e = u then 1 else 0) := by rfl

@[simp]
theorem incidenceFlowMatrix_apply (K : Type*) [Ring K] {V E : Type*}
    (src tgt : E → V) (u : V) (e : E) :
    incidenceFlowMatrix K src tgt u e = (by
      classical
      exact (if src e = u then (1 : K) else 0) - if tgt e = u then 1 else 0) := by rfl

/-- The right-extension matrix `R` of `w` for length `n`: `R_{u, v} = 1` if `v` starts with `u`,
and `0` otherwise. -/
noncomputable def rightExtMatrix (K : Type*) [Ring K] (w : ℕ → α) (n : ℕ) :
    Matrix (InfiniteWord.oneSidedLanguageOfLength w n)
      (InfiniteWord.oneSidedLanguageOfLength w (n + 1)) K := by
  classical
  exact Matrix.of fun u v ↦ if v.1.take n = u.1 then (1 : K) else 0

/-- Definitional expansion of `rightExtMatrix`. -/
theorem rightExtMatrix_def (K : Type*) [Ring K] (w : ℕ → α) (n : ℕ) :
    rightExtMatrix K w n = (by
      classical exact Matrix.of fun u v ↦ if v.1.take n = u.1 then (1 : K) else 0) := by rfl

@[simp]
theorem rightExtMatrix_apply (K : Type*) [Ring K] (w : ℕ → α) (n : ℕ)
    (u : InfiniteWord.oneSidedLanguageOfLength w n)
    (v : InfiniteWord.oneSidedLanguageOfLength w (n + 1)) :
    rightExtMatrix K w n u v = (by
      classical exact if v.1.take n = u.1 then (1 : K) else 0) := by rfl

/-- The left-extension matrix `L` of `w` for length `n`: `L_{u, v} = 1` if `v` ends with `u`,
and `0` otherwise. -/
noncomputable def leftExtMatrix (K : Type*) [Ring K] (w : ℕ → α) (n : ℕ) :
    Matrix (InfiniteWord.oneSidedLanguageOfLength w n)
      (InfiniteWord.oneSidedLanguageOfLength w (n + 1)) K := by
  classical
  exact Matrix.of fun u v ↦ if v.1.drop 1 = u.1 then (1 : K) else 0

/-- Definitional expansion of `leftExtMatrix`. -/
theorem leftExtMatrix_def (K : Type*) [Ring K] (w : ℕ → α) (n : ℕ) :
    leftExtMatrix K w n = (by
      classical exact Matrix.of fun u v ↦ if v.1.drop 1 = u.1 then (1 : K) else 0) := by rfl

@[simp]
theorem leftExtMatrix_apply (K : Type*) [Ring K] (w : ℕ → α) (n : ℕ)
    (u : InfiniteWord.oneSidedLanguageOfLength w n)
    (v : InfiniteWord.oneSidedLanguageOfLength w (n + 1)) :
    leftExtMatrix K w n u v = (by
      classical exact if v.1.drop 1 = u.1 then (1 : K) else 0) := by rfl

/-- The flow matrix `M = R - L` of `w` for length `n`, indexed by `L_n(w) × L_{n+1}(w)`. -/
noncomputable def flowMatrix (K : Type*) [Ring K] (w : ℕ → α) (n : ℕ) :
    Matrix (InfiniteWord.oneSidedLanguageOfLength w n)
      (InfiniteWord.oneSidedLanguageOfLength w (n + 1)) K :=
  rightExtMatrix K w n - leftExtMatrix K w n

/-- Definitional expansion of `flowMatrix`. -/
theorem flowMatrix_def (K : Type*) [Ring K] (w : ℕ → α) (n : ℕ) :
    flowMatrix K w n = rightExtMatrix K w n - leftExtMatrix K w n := by rfl

@[simp]
theorem flowMatrix_apply (K : Type*) [Ring K] (w : ℕ → α) (n : ℕ)
    (u : InfiniteWord.oneSidedLanguageOfLength w n)
    (v : InfiniteWord.oneSidedLanguageOfLength w (n + 1)) :
    flowMatrix K w n u v = rightExtMatrix K w n u v - leftExtMatrix K w n u v := by rfl

/-- Source vertex map `e ↦ e.take n` on edges of the length-`n` Rauzy graph of `w`. -/
def rauzySrc (w : ℕ → α) (n : ℕ)
    (e : InfiniteWord.oneSidedLanguageOfLength w (n + 1)) :
    InfiniteWord.oneSidedLanguageOfLength w n :=
  ⟨e.1.take n, by
    obtain ⟨i, hi⟩ := e.2
    refine ⟨i, ?_⟩
    rw [← hi, InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ n)]⟩

/-- Target vertex map `e ↦ e.drop 1` on edges of the length-`n` Rauzy graph of `w`. -/
def rauzyTgt (w : ℕ → α) (n : ℕ)
    (e : InfiniteWord.oneSidedLanguageOfLength w (n + 1)) :
    InfiniteWord.oneSidedLanguageOfLength w n :=
  ⟨e.1.drop 1, by
    obtain ⟨i, hi⟩ := e.2
    refine ⟨i + 1, ?_⟩
    rw [← hi, InfiniteWord.infSlice_drop, Nat.add_sub_cancel]⟩

@[simp]
theorem val_rauzySrc (w : ℕ → α) (n : ℕ)
    (e : InfiniteWord.oneSidedLanguageOfLength w (n + 1)) :
    (rauzySrc w n e).1 = e.1.take n := by rfl

@[simp]
theorem val_rauzyTgt (w : ℕ → α) (n : ℕ)
    (e : InfiniteWord.oneSidedLanguageOfLength w (n + 1)) :
    (rauzyTgt w n e).1 = e.1.drop 1 := by rfl

theorem incidenceDigraph_rauzy_eq (w : ℕ → α) (n : ℕ) :
    incidenceDigraph (rauzySrc w n) (rauzyTgt w n) = rauzyDigraph w n := by
  ext u v
  simp only [incidenceDigraph_adj, rauzyDigraph_adj, Subtype.exists, Subtype.ext_iff,
    val_rauzySrc, val_rauzyTgt, exists_prop]

theorem flowMatrix_eq_incidenceFlowMatrix (K : Type*) [Ring K] (w : ℕ → α) (n : ℕ) :
    flowMatrix K w n = incidenceFlowMatrix K (rauzySrc w n) (rauzyTgt w n) := by
  classical
  ext u v
  simp only [flowMatrix_apply, rightExtMatrix_apply, leftExtMatrix_apply,
    incidenceFlowMatrix_apply, Subtype.ext_iff, val_rauzySrc, val_rauzyTgt]

end GraphsAndMatrices

end Papers.arxiv_2603_07816
