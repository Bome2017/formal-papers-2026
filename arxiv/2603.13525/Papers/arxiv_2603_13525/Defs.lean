module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Alcocer, Ana Isabel Gómez, Domingo
   Gomez-Perez, "Correlation Bounds and Markov Analysis for Ring-Oscillator TRNGs: A Joint
   Validation Framework", arXiv:2603.13525 (v1), https://arxiv.org/abs/2603.13525. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Binary Sequence Correlations, Markov Transitions, and Maurer's Test

This module formalizes the mathematical objects from Section 2 (`sec:background`) and Section 3
(`sec:Theoretic`) of Alcocer, Gómez, and Gomez-Perez, *Correlation Bounds and Markov Analysis for
Ring-Oscillator TRNGs: A Joint Validation Framework* (`arXiv:2603.13525v1`).

## Main declarations

* `Papers.arxiv_2603_13525.bitSign`, `bitSignInt`: Rademacher sign maps $\{0,1\} \to \{\pm 1\}$.
* `Papers.arxiv_2603_13525.correlationMeasureLiteral`: literal $C_k(S)$ from Eq. (1)
  (`IEEE-conference-template-062824.tex:115`) with $1/M$ normalization.
* `Papers.arxiv_2603_13525.correlationMeasure`, `msCorrelationMeasure`: normalized ($1/N$)
  Mauduit--Sárközy correlation measures matching `[mauduit1997]`, `[alon2007]`, `[schmidt2014]`.
* `Papers.arxiv_2603_13525.acfCorrelation`, `pearsonAcfCorrelation`: order-2 autocorrelation
  measure $C_2(S)$ (`IEEE-conference-template-062824.tex:135`).
* `Papers.arxiv_2603_13525.patternCount`, `normalityMeasureLiteral`, `normalityMeasure`:
  pattern count $T_k(S, M, V)$ and normality measures (`122-127`).
* `Papers.arxiv_2603_13525.empiricalTransitionProb`, `windowTransitionProb`,
  `cyclicTransitionProb`: empirical memory-$k$ Markov transition probabilities.
* `Papers.arxiv_2603_13525.maurerBlock`, `maurerSpacing`, `maurerTest`, `maurerTestNatLog`:
  Maurer's universal statistical test $f_{T_U}(S^M)$ (`140-154`).

## Source correspondence

* `IEEE-conference-template-062824.tex`:
  - Eq. (1) (`L114-117`): `correlationMeasureLiteral` (and normalized `correlationMeasure`).
  - `L121-127`: `patternCount`, `normalityMeasureLiteral`, `normalityMeasure`.
  - `L134-137`: `acfCorrelation`, `pearsonAcfCorrelation`.
  - Eq. (2) (`L140-154`): `maurerBlock`, `maurerSpacing`, `maurerTest`.
  - Eq. (4) & proof (`L165-169`, `L204-220`): `empiricalTransitionProb`.

## Formalization notes

See `Papers/arxiv_2603_13525/README.md` (`## Refuted Key Results` and `## Formalization Notes`)
for normalization adjustments in Eq. (1) and $N_k(S)$ and formal disproofs of Theorems 1 and 2.
-/

public section

namespace Papers.arxiv_2603_13525

open scoped BigOperators

/-! ### Binary Signs and Sequence Indexing -/

/-- Rademacher sign `(-1)^b` in `ℝ` for `b : Fin 2` (`0 ↦ 1`, `1 ↦ -1`). -/
def bitSign (b : Fin 2) : ℝ := if b = 0 then 1 else -1

/-- Rademacher sign `(-1)^b` in `ℤ` for `b : Fin 2` (`0 ↦ 1`, `1 ↦ -1`). -/
@[expose] def bitSignInt (b : Fin 2) : ℤ := if b = 0 then 1 else -1

lemma bitSign_def (b : Fin 2) : bitSign b = if b = 0 then 1 else -1 := by rfl

lemma bitSignInt_def (b : Fin 2) : bitSignInt b = if b = 0 then 1 else -1 := by rfl

@[simp]
lemma bitSign_zero : bitSign 0 = 1 := by rfl

@[simp]
lemma bitSign_one : bitSign 1 = -1 := by rfl

@[simp]
lemma bitSignInt_zero : bitSignInt 0 = 1 := by rfl

@[simp]
lemma bitSignInt_one : bitSignInt 1 = -1 := by rfl

@[simp]
lemma abs_bitSign (b : Fin 2) : |bitSign b| = 1 := by
  fin_cases b <;> simp

@[simp]
lemma bitSign_sq (b : Fin 2) : bitSign b ^ 2 = 1 := by
  fin_cases b <;> norm_num

@[simp]
lemma bitSign_mul_self (b : Fin 2) : bitSign b * bitSign b = 1 := by
  fin_cases b <;> norm_num

@[simp]
lemma bitSignInt_cast (b : Fin 2) : (bitSignInt b : ℝ) = bitSign b := by
  fin_cases b <;> norm_num

lemma bitSign_eq_neg_one_pow (b : Fin 2) : bitSign b = (-1 : ℝ) ^ (b : ℕ) := by
  fin_cases b <;> norm_num

lemma bitSign_prod_eq_neg_one_pow {ι : Type*} (s : Finset ι) (f : ι → Fin 2) :
    ∏ i ∈ s, bitSign (f i) = (-1 : ℝ) ^ (∑ i ∈ s, (f i : ℕ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih, bitSign_eq_neg_one_pow]

lemma abs_bitSignInt_le_one (b : Fin 2) : |bitSignInt b| ≤ 1 := by
  fin_cases b <;> decide

/-- Truncated prefix `(V 0, ..., V (k - 2))` of a length-`k` binary vector `V`. -/
@[expose] def prefixVec {k : ℕ} (V : Fin k → Fin 2) : Fin (k - 1) → Fin 2 :=
  fun j ↦ V ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩

@[simp]
lemma prefixVec_apply {k : ℕ} (V : Fin k → Fin 2) (j : Fin (k - 1)) :
    prefixVec V j = V ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩ := by rfl

/-! ### Mauduit--Sárközy Correlation Measures -/

/-- Raw signed correlation sum `∑_{n=0}^{M-1} (-1)^{s_n + s_{n+d_1} + ... + s_{n+d_{k-1}}}`
in `ℤ` (indices taken modulo `N`). Returns `0` when `N = 0`. -/
@[expose] def corrSumLitInt {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ)
    (D : Fin (k - 1) → ℕ) : ℤ :=
  if hN : 0 < N then
    ∑ n ∈ Finset.range M,
      bitSignInt (S ⟨n % N, Nat.mod_lt n hN⟩) *
        ∏ j : Fin (k - 1), bitSignInt (S ⟨(n + D j) % N, Nat.mod_lt (n + D j) hN⟩)
  else 0

lemma corrSumLitInt_def {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin (k - 1) → ℕ) :
    corrSumLitInt S k M D =
      if hN : 0 < N then
        ∑ n ∈ Finset.range M,
          bitSignInt (S ⟨n % N, Nat.mod_lt n hN⟩) *
            ∏ j : Fin (k - 1), bitSignInt (S ⟨(n + D j) % N, Nat.mod_lt (n + D j) hN⟩)
      else 0 := by rfl

lemma corrSumLitInt_cast {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin (k - 1) → ℕ)
    (hN : 0 < N) :
    (corrSumLitInt S k M D : ℝ) =
      ∑ n ∈ Finset.range M,
        (-1 : ℝ) ^ ((S ⟨n % N, Nat.mod_lt n hN⟩ : ℕ) +
          ∑ j : Fin (k - 1), (S ⟨(n + D j) % N, Nat.mod_lt (n + D j) hN⟩ : ℕ)) := by
  simp only [corrSumLitInt_def, hN, ↓reduceDIte]
  push_cast
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [pow_add, ← bitSign_eq_neg_one_pow, ← bitSign_prod_eq_neg_one_pow]
  simp

/-- Literal summand `(1/M) * |∑ ...|` from Eq. (1) (`IEEE-conference-template-062824.tex:115`). -/
noncomputable def corrTermLit {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin (k - 1) → ℕ) : ℝ :=
  (M : ℝ)⁻¹ * |(corrSumLitInt S k M D : ℝ)|

lemma corrTermLit_def {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin (k - 1) → ℕ) :
    corrTermLit S k M D = (M : ℝ)⁻¹ * |(corrSumLitInt S k M D : ℝ)| := by rfl

/-- Admissibility condition on `(M, D)` in Eq. (1): `1 ≤ M ≤ N`, `D` strictly increasing, and
`0 < D j < N - M` for all `j : Fin (k - 1)`. -/
def IsValidLagLit (N k M : ℕ) (D : Fin (k - 1) → ℕ) : Prop :=
  1 ≤ M ∧ M ≤ N ∧ StrictMono D ∧ ∀ j : Fin (k - 1), 0 < D j ∧ D j < N - M

lemma isValidLagLit_iff (N k M : ℕ) (D : Fin (k - 1) → ℕ) :
    IsValidLagLit N k M D ↔
      1 ≤ M ∧ M ≤ N ∧ StrictMono D ∧ ∀ j : Fin (k - 1), 0 < D j ∧ D j < N - M := by rfl

/-- Literal Mauduit--Sárközy $k$-th order correlation $C_k(S)$ as written in Eq. (1)
(`IEEE-conference-template-062824.tex:115`), with $1/M$ normalization. -/
noncomputable def correlationMeasureLiteral {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ M : ℕ, ∃ D : Fin (k - 1) → ℕ, IsValidLagLit N k M D ∧ r = corrTermLit S k M D }

lemma correlationMeasureLiteral_def {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) :
    correlationMeasureLiteral S k =
      sSup { r : ℝ | ∃ M : ℕ, ∃ D : Fin (k - 1) → ℕ,
        IsValidLagLit N k M D ∧ r = corrTermLit S k M D } := by rfl

/-- Case-1 repaired `1/N`-normalized summand corresponding to Eq. (1), matching `[mauduit1997]`,
`[alon2007]`, and `[schmidt2014]`. -/
noncomputable def corrTermNorm {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin (k - 1) → ℕ) : ℝ :=
  (N : ℝ)⁻¹ * |(corrSumLitInt S k M D : ℝ)|

lemma corrTermNorm_def {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin (k - 1) → ℕ) :
    corrTermNorm S k M D = (N : ℝ)⁻¹ * |(corrSumLitInt S k M D : ℝ)| := by rfl

/-- Case-1 repaired `1/N`-normalized Mauduit--Sárközy $k$-th order correlation on Eq. (1)'s lag
domain (`d₀ = 0`, `0 < d₁ < ... < d_{k-1} < N - M`). -/
noncomputable def correlationMeasure {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ M : ℕ, ∃ D : Fin (k - 1) → ℕ,
    IsValidLagLit N k M D ∧ r = corrTermNorm S k M D }

lemma correlationMeasure_def {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) :
    correlationMeasure S k =
      sSup { r : ℝ | ∃ M : ℕ, ∃ D : Fin (k - 1) → ℕ,
        IsValidLagLit N k M D ∧ r = corrTermNorm S k M D } := by rfl

/-- Standard Mauduit--Sárközy correlation sum `∑_{n=0}^{M-1} (-1)^{∑_{j=0}^{k-1} s_{n + D j}}`
in `ℤ` with `0 ≤ D 0 < ... < D (k-1) ≤ N - M`. -/
@[expose] def msCorrSumInt {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin k → ℕ) : ℤ :=
  if hN : 0 < N then
    ∑ n ∈ Finset.range M,
      ∏ j : Fin k, bitSignInt (S ⟨(n + D j) % N, Nat.mod_lt (n + D j) hN⟩)
  else 0

lemma msCorrSumInt_def {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin k → ℕ) :
    msCorrSumInt S k M D =
      if hN : 0 < N then
        ∑ n ∈ Finset.range M,
          ∏ j : Fin k, bitSignInt (S ⟨(n + D j) % N, Nat.mod_lt (n + D j) hN⟩)
      else 0 := by rfl

/-- Admissibility condition for standard Mauduit--Sárközy `[mauduit1997]` correlation:
`1 ≤ M ≤ N`, `StrictMono D`, and `D j ≤ N - M` for all `j : Fin k`. -/
def IsValidLagMS (N k M : ℕ) (D : Fin k → ℕ) : Prop :=
  1 ≤ M ∧ M ≤ N ∧ StrictMono D ∧ ∀ j : Fin k, D j ≤ N - M

lemma isValidLagMS_iff (N k M : ℕ) (D : Fin k → ℕ) :
    IsValidLagMS N k M D ↔ 1 ≤ M ∧ M ≤ N ∧ StrictMono D ∧ ∀ j : Fin k, D j ≤ N - M := by rfl

/-- Standard `1/N`-normalized Mauduit--Sárközy $k$-th order correlation measure `[mauduit1997]`. -/
noncomputable def msCorrelationMeasure {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ M : ℕ, ∃ D : Fin k → ℕ,
    IsValidLagMS N k M D ∧ r = (N : ℝ)⁻¹ * |(msCorrSumInt S k M D : ℝ)| }

lemma msCorrelationMeasure_def {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) :
    msCorrelationMeasure S k =
      sSup { r : ℝ | ∃ M : ℕ, ∃ D : Fin k → ℕ,
        IsValidLagMS N k M D ∧ r = (N : ℝ)⁻¹ * |(msCorrSumInt S k M D : ℝ)| } := by rfl

/-! ### Order-2 Autocorrelation (`IEEE-conference-template-062824.tex:135`) -/

/-- Uncentered cyclic autocorrelation at lag `τ`: `(1/N) ∑_{n=0}^{N-1} (-1)^{s_n + s_{(n+τ)%N}}`. -/
noncomputable def acfUncentered {N : ℕ} (S : Fin N → Fin 2) (τ : ℕ) : ℝ :=
  if hN : 0 < N then
    (N : ℝ)⁻¹ * ∑ n : Fin N,
      bitSign (S n) * bitSign (S ⟨(n.1 + τ) % N, Nat.mod_lt (n.1 + τ) hN⟩)
  else 0

lemma acfUncentered_def {N : ℕ} (S : Fin N → Fin 2) (τ : ℕ) :
    acfUncentered S τ =
      if hN : 0 < N then
        (N : ℝ)⁻¹ * ∑ n : Fin N,
          bitSign (S n) * bitSign (S ⟨(n.1 + τ) % N, Nat.mod_lt (n.1 + τ) hN⟩)
      else 0 := by rfl

/-- Uncentered linear autocorrelation at lag `τ`: `(1/N) ∑_{n=0}^{N-1-τ} (-1)^{s_n + s_{n+τ}}`. -/
noncomputable def acfLinUncentered {N : ℕ} (S : Fin N → Fin 2) (τ : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ Finset.range (N - τ),
    if h : n + τ < N then bitSign (S ⟨n, by omega⟩) * bitSign (S ⟨n + τ, h⟩) else 0

lemma acfLinUncentered_def {N : ℕ} (S : Fin N → Fin 2) (τ : ℕ) :
    acfLinUncentered S τ =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range (N - τ),
        if h : n + τ < N then bitSign (S ⟨n, by omega⟩) * bitSign (S ⟨n + τ, h⟩) else 0 := by rfl

/-- Circular Pearson autocorrelation of the `{±1}` sequence at lag `τ`.
Returns `1` if the sequence has zero variance (constant sequence). -/
noncomputable def pearsonAcf {N : ℕ} (S : Fin N → Fin 2) (τ : ℕ) : ℝ :=
  if hN : 0 < N then
    let x : Fin N → ℝ := fun n ↦ bitSign (S n)
    let μ : ℝ := (N : ℝ)⁻¹ * ∑ n : Fin N, x n
    let v : ℝ := ∑ n : Fin N, (x n - μ) ^ 2
    if v = 0 then 1
    else (∑ n : Fin N, (x n - μ) * (x ⟨(n.1 + τ) % N, Nat.mod_lt (n.1 + τ) hN⟩ - μ)) / v
  else 0

lemma pearsonAcf_def {N : ℕ} (S : Fin N → Fin 2) (τ : ℕ) :
    pearsonAcf S τ =
      if hN : 0 < N then
        let x : Fin N → ℝ := fun n ↦ bitSign (S n)
        let μ : ℝ := (N : ℝ)⁻¹ * ∑ n : Fin N, x n
        let v : ℝ := ∑ n : Fin N, (x n - μ) ^ 2
        if v = 0 then 1
        else (∑ n : Fin N, (x n - μ) * (x ⟨(n.1 + τ) % N, Nat.mod_lt (n.1 + τ) hN⟩ - μ)) / v
      else 0 := by rfl

/-- Order-2 correlation `C₂(S) = max_{1 ≤ τ < N} |ACF(τ)|`
(`IEEE-conference-template-062824.tex:135`) using uncentered cyclic autocorrelation. -/
noncomputable def acfCorrelation {N : ℕ} (S : Fin N → Fin 2) : ℝ :=
  sSup { r : ℝ | ∃ τ ∈ Finset.Ico 1 N, r = |acfUncentered S τ| }

lemma acfCorrelation_def {N : ℕ} (S : Fin N → Fin 2) :
    acfCorrelation S = sSup { r : ℝ | ∃ τ ∈ Finset.Ico 1 N, r = |acfUncentered S τ| } := by rfl

/-- Order-2 correlation `C₂(S) = max_{1 ≤ τ < N} |ACF(τ)|`
(`IEEE-conference-template-062824.tex:135`) using circular Pearson autocorrelation. -/
noncomputable def pearsonAcfCorrelation {N : ℕ} (S : Fin N → Fin 2) : ℝ :=
  sSup { r : ℝ | ∃ τ ∈ Finset.Ico 1 N, r = |pearsonAcf S τ| }

lemma pearsonAcfCorrelation_def {N : ℕ} (S : Fin N → Fin 2) :
    pearsonAcfCorrelation S = sSup { r : ℝ | ∃ τ ∈ Finset.Ico 1 N, r = |pearsonAcf S τ| } := by rfl

/-! ### Pattern Counts, Normality Measure, and Empirical Markov Transitions -/

/-- Literal pattern count `T_k(S, M, V) = |{ n | 1 ≤ n < M - k, (s_{n+1}, ..., s_{n+k}) = V }|`
(`IEEE-conference-template-062824.tex:122`). In 0-indexed coordinates (`s₁, ..., s_N = S 0, ...,
S (N-1)`), `(s_{n+1}, ..., s_{n+k})` corresponds to `j ↦ S (n + j)` for `1 ≤ n < M - k`. -/
@[expose] def patternCount {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (V : Fin k → Fin 2) : ℕ :=
  if M ≤ N then
    ((Finset.Ico 1 (M - k)).filter fun n ↦
      ∀ j : Fin k, (h : n + j.1 < N) → S ⟨n + j.1, h⟩ = V j).card
  else 0

lemma patternCount_def {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (V : Fin k → Fin 2) :
    patternCount S k M V =
      if M ≤ N then
        ((Finset.Ico 1 (M - k)).filter fun n ↦
          ∀ j : Fin k, (h : n + j.1 < N) → S ⟨n + j.1, h⟩ = V j).card
      else 0 := by rfl

/-- Full sliding-window count `|{ n | n + k ≤ N, (S n, ..., S (n + k - 1)) = V }|`. -/
@[expose] def windowCount {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2) : ℕ :=
  ((Finset.range (N + 1 - k)).filter fun n ↦
    ∀ j : Fin k, (h : n + j.1 < N) → S ⟨n + j.1, h⟩ = V j).card

lemma windowCount_def {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2) :
    windowCount S k V =
      ((Finset.range (N + 1 - k)).filter fun n ↦
        ∀ j : Fin k, (h : n + j.1 < N) → S ⟨n + j.1, h⟩ = V j).card := by rfl

/-- Cyclic window count `|{ n : Fin N | (S (n + 0), ..., S (n + k - 1)) = V }|`. -/
@[expose] def cyclicCount {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2) : ℕ :=
  if hN : 0 < N then
    (Finset.univ.filter fun n : Fin N ↦
      ∀ j : Fin k, S ⟨(n.1 + j.1) % N, Nat.mod_lt _ hN⟩ = V j).card
  else 0

lemma cyclicCount_def {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2) :
    cyclicCount S k V =
      if hN : 0 < N then
        (Finset.univ.filter fun n : Fin N ↦
          ∀ j : Fin k, S ⟨(n.1 + j.1) % N, Nat.mod_lt _ hN⟩ = V j).card
      else 0 := by rfl

/-- Literal normality measure `N_k(S) = max_{V, M} |T_k(S, M, V) / M - 1 / 2^k|`
(`IEEE-conference-template-062824.tex:126`), with `1/M` normalization. -/
noncomputable def normalityMeasureLiteral {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ M ∈ Finset.Icc 1 N, ∃ V : Fin k → Fin 2,
    r = |(patternCount S k M V : ℝ) / (M : ℝ) - ((2 : ℝ) ^ k)⁻¹| }

lemma normalityMeasureLiteral_def {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) :
    normalityMeasureLiteral S k =
      sSup { r : ℝ | ∃ M ∈ Finset.Icc 1 N, ∃ V : Fin k → Fin 2,
        r = |(patternCount S k M V : ℝ) / (M : ℝ) - ((2 : ℝ) ^ k)⁻¹| } := by rfl

/-- Repaired `1/N`-normalized normality measure `(1/N) * max_{V, M} |T_k(S, M, V) - M / 2^k|`
matching `[mauduit1997]`. -/
noncomputable def normalityMeasure {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ M ∈ Finset.Icc 1 N, ∃ V : Fin k → Fin 2,
    r = (N : ℝ)⁻¹ * |(patternCount S k M V : ℝ) - (M : ℝ) * ((2 : ℝ) ^ k)⁻¹| }

lemma normalityMeasure_def {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) :
    normalityMeasure S k =
      sSup { r : ℝ | ∃ M ∈ Finset.Icc 1 N, ∃ V : Fin k → Fin 2,
        r = (N : ℝ)⁻¹ * |(patternCount S k M V : ℝ) - (M : ℝ) * ((2 : ℝ) ^ k)⁻¹| } := by rfl

/-- Empirical Markov transition probability `T_k(S, N, V) / T_{k-1}(S, N, V')` used in the
proof of Theorem 1 (`IEEE-conference-template-062824.tex:220`). -/
noncomputable def empiricalTransitionProb {N : ℕ} (S : Fin N → Fin 2) (k : ℕ)
    (V : Fin k → Fin 2) : ℝ :=
  (patternCount S k N V : ℝ) / (patternCount S (k - 1) N (prefixVec V) : ℝ)

lemma empiricalTransitionProb_def {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2) :
    empiricalTransitionProb S k V =
      (patternCount S k N V : ℝ) / (patternCount S (k - 1) N (prefixVec V) : ℝ) := by rfl

/-- Empirical Markov transition probability using all sliding windows `0 ≤ n ≤ N - k` in `S`
(normalized by `N - k + 1` vs `N - k + 2`). -/
noncomputable def windowTransitionProb {N : ℕ} (S : Fin N → Fin 2) (k : ℕ)
    (V : Fin k → Fin 2) : ℝ :=
  ((windowCount S k V : ℝ) / ((N + 1 - k : ℕ) : ℝ)) /
    ((windowCount S (k - 1) (prefixVec V) : ℝ) / ((N + 1 - (k - 1) : ℕ) : ℝ))

lemma windowTransitionProb_def {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2) :
    windowTransitionProb S k V =
      ((windowCount S k V : ℝ) / ((N + 1 - k : ℕ) : ℝ)) /
        ((windowCount S (k - 1) (prefixVec V) : ℝ) / ((N + 1 - (k - 1) : ℕ) : ℝ)) := by rfl

/-- Empirical Markov transition probability using cyclic length-`k` windows in `S`. -/
noncomputable def cyclicTransitionProb {N : ℕ} (S : Fin N → Fin 2) (k : ℕ)
    (V : Fin k → Fin 2) : ℝ :=
  (cyclicCount S k V : ℝ) / (cyclicCount S (k - 1) (prefixVec V) : ℝ)

lemma cyclicTransitionProb_def {N : ℕ} (S : Fin N → Fin 2) (k : ℕ) (V : Fin k → Fin 2) :
    cyclicTransitionProb S k V =
      (cyclicCount S k V : ℝ) / (cyclicCount S (k - 1) (prefixVec V) : ℝ) := by rfl

/-! ### Maurer's Universal Statistical Test (`IEEE-conference-template-062824.tex:139-154`) -/

/-- The `n`-th (1-indexed) `k`-bit block `b_n^k(S) = [s_{k*(n-1)+1}, ..., s_{k*n}]`
(`IEEE-conference-template-062824.tex:144`). -/
@[expose] def maurerBlock {N : ℕ} (S : Fin N → Fin 2) (k n : ℕ) : Fin k → Fin 2 :=
  fun j ↦ if h : k * (n - 1) + j.1 < N then S ⟨k * (n - 1) + j.1, h⟩ else 0

lemma maurerBlock_def {N : ℕ} (S : Fin N → Fin 2) (k n : ℕ) :
    maurerBlock S k n =
      fun j ↦ if h : k * (n - 1) + j.1 < N then S ⟨k * (n - 1) + j.1, h⟩ else 0 := by rfl

/-- Backward match spacing `A_n(S)` (`IEEE-conference-template-062824.tex:146-154`):
minimum `i ∈ [1, n)` such that `b_n^k = b_{n-i}^k`, or `n` if no earlier block matches. -/
@[expose] def maurerSpacing {N : ℕ} (S : Fin N → Fin 2) (k n : ℕ) : ℕ :=
  let matchSet := (Finset.Ico 1 n).filter fun i ↦ maurerBlock S k n = maurerBlock S k (n - i)
  if h : matchSet.Nonempty then matchSet.min' h else n

lemma maurerSpacing_def {N : ℕ} (S : Fin N → Fin 2) (k n : ℕ) :
    maurerSpacing S k n =
      let matchSet := (Finset.Ico 1 n).filter fun i ↦ maurerBlock S k n = maurerBlock S k (n - i)
      if h : matchSet.Nonempty then matchSet.min' h else n := by rfl

/-- Maurer's universal statistical test statistic `f_{T_U}`
(`IEEE-conference-template-062824.tex:142`) with base-2 logarithm. -/
noncomputable def maurerTest {N : ℕ} (S : Fin N → Fin 2) (k r L : ℕ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ n ∈ Finset.Ico r (r + L), Real.logb 2 (maurerSpacing S k n : ℝ)

lemma maurerTest_def {N : ℕ} (S : Fin N → Fin 2) (k r L : ℕ) :
    maurerTest S k r L =
      (L : ℝ)⁻¹ * ∑ n ∈ Finset.Ico r (r + L), Real.logb 2 (maurerSpacing S k n : ℝ) := by rfl

/-- Natural-logarithm variant of `maurerTest` (comparing `log` vs `log₂` in Eq. (2) and Theorem 2).
-/
noncomputable def maurerTestNatLog {N : ℕ} (S : Fin N → Fin 2) (k r L : ℕ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ n ∈ Finset.Ico r (r + L), Real.log (maurerSpacing S k n : ℝ)

lemma maurerTestNatLog_def {N : ℕ} (S : Fin N → Fin 2) (k r L : ℕ) :
    maurerTestNatLog S k r L =
      (L : ℝ)⁻¹ * ∑ n ∈ Finset.Ico r (r + L), Real.log (maurerSpacing S k n : ℝ) := by rfl

/-! ### Basic Bounds and Positivity API -/

lemma abs_corrSumLitInt_le {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin (k - 1) → ℕ) :
    |(corrSumLitInt S k M D : ℝ)| ≤ M := by
  by_cases hN : 0 < N
  · simp only [corrSumLitInt_def, hN, ↓reduceDIte]
    push_cast
    calc
      |∑ n ∈ Finset.range M, (bitSignInt (S ⟨n % N, Nat.mod_lt n hN⟩) : ℝ) *
          ∏ j : Fin (k - 1), (bitSignInt (S ⟨(n + D j) % N, Nat.mod_lt (n + D j) hN⟩) : ℝ)|
        ≤ ∑ n ∈ Finset.range M, |(bitSignInt (S ⟨n % N, Nat.mod_lt n hN⟩) : ℝ) *
            ∏ j : Fin (k - 1), (bitSignInt (S ⟨(n + D j) % N, Nat.mod_lt (n + D j) hN⟩) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _n ∈ Finset.range M, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp [abs_mul, Finset.abs_prod]
      _ = M := by simp
  · simp [corrSumLitInt_def, hN]

lemma corrTermLit_nonneg {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin (k - 1) → ℕ) :
    0 ≤ corrTermLit S k M D := by
  rw [corrTermLit_def]
  positivity

lemma corrTermLit_le_one {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin (k - 1) → ℕ) :
    corrTermLit S k M D ≤ 1 := by
  rw [corrTermLit_def]
  by_cases hM : M = 0
  · subst hM; simp
  · have hpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    rw [inv_mul_le_one₀ hpos]
    exact abs_corrSumLitInt_le S k M D

lemma corrTermNorm_nonneg {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin (k - 1) → ℕ) :
    0 ≤ corrTermNorm S k M D := by
  rw [corrTermNorm_def]
  positivity

lemma corrTermNorm_le_one {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin (k - 1) → ℕ)
    (hMN : M ≤ N) : corrTermNorm S k M D ≤ 1 := by
  rw [corrTermNorm_def]
  by_cases hN : N = 0
  · subst hN; simp
  · have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [inv_mul_le_one₀ hpos]
    exact (abs_corrSumLitInt_le S k M D).trans (Nat.cast_le.mpr hMN)

lemma abs_msCorrSumInt_le {N : ℕ} (S : Fin N → Fin 2) (k M : ℕ) (D : Fin k → ℕ) :
    |(msCorrSumInt S k M D : ℝ)| ≤ M := by
  by_cases hN : 0 < N
  · simp only [msCorrSumInt_def, hN, ↓reduceDIte]
    push_cast
    calc
      |∑ n ∈ Finset.range M,
          ∏ j : Fin k, (bitSignInt (S ⟨(n + D j) % N, Nat.mod_lt (n + D j) hN⟩) : ℝ)|
        ≤ ∑ n ∈ Finset.range M,
            |∏ j : Fin k, (bitSignInt (S ⟨(n + D j) % N, Nat.mod_lt (n + D j) hN⟩) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _n ∈ Finset.range M, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp [Finset.abs_prod]
      _ = M := by simp
  · simp [msCorrSumInt_def, hN]

lemma maurerSpacing_pos {N : ℕ} (S : Fin N → Fin 2) {k n : ℕ} (hn : 1 ≤ n) :
    1 ≤ maurerSpacing S k n := by
  rw [maurerSpacing_def]
  dsimp only
  split_ifs with h
  · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).1
  · exact hn

lemma maurerSpacing_le {N : ℕ} (S : Fin N → Fin 2) {k n : ℕ} :
    maurerSpacing S k n ≤ n := by
  rw [maurerSpacing_def]
  dsimp only
  split_ifs with h
  · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2.le
  · exact le_rfl

lemma maurerTest_nonneg {N : ℕ} (S : Fin N → Fin 2) (k r L : ℕ) (hr : 1 ≤ r) :
    0 ≤ maurerTest S k r L := by
  rw [maurerTest_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n hn ↦ ?_)
  have hn1 : 1 ≤ n := hr.trans (Finset.mem_Ico.mp hn).1
  have hsp : (1 : ℝ) ≤ (maurerSpacing S k n : ℝ) := Nat.one_le_cast.mpr (maurerSpacing_pos S hn1)
  exact Real.logb_nonneg (by norm_num) hsp

lemma maurerTestNatLog_nonneg {N : ℕ} (S : Fin N → Fin 2) (k r L : ℕ) (hr : 1 ≤ r) :
    0 ≤ maurerTestNatLog S k r L := by
  rw [maurerTestNatLog_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n hn ↦ ?_)
  have hn1 : 1 ≤ n := hr.trans (Finset.mem_Ico.mp hn).1
  have hsp : (1 : ℝ) ≤ (maurerSpacing S k n : ℝ) := Nat.one_le_cast.mpr (maurerSpacing_pos S hn1)
  exact Real.log_nonneg hsp

end Papers.arxiv_2603_13525
