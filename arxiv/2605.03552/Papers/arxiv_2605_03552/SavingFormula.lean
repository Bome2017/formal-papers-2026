module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Della Fiore, "Pareto-type
   finite-block optimality for source codes: a constrained Markov example", arXiv:2605.03552
   (v1), https://arxiv.org/abs/2605.03552. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03552.ShortlexCode
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Saving Formula, Tail Saturation, and Small-Block Checks

Formalization of the one-bit saving indicator $I_n$, the expected codeword-length decomposition,
cost-length slices $N(k, \ell)$, remaining short-codeword counts $V_n(k)$, the conditional saving
probability formula $g_n(x)$, right-tail saturation $g_n(x) = 1$ for $x \ge (n + 1)/2$, and the
exact expected block lengths for $n = 2$ and $n = 3$ under standard Lean axioms.

## Main declarations

- `codeWordLength`, `shortlexLength`, `savingIndicator`,
  `expected_shortlexLength_eq_sub_savingProb` — codeword length on `List Symbol`, one-bit saving
  indicator $I_n = \mathbf{1}\{|C(X_1^n)| = K(X_1^n) - 1\}$, and the identity
  $\mathbb{E}[|C(X_1^n)|] = \frac{3}{2} n + \frac{1}{2} - \mathbb{P}(I_n = 1)$.
- `sliceWords`, `sliceCard`, `sliceCard_eq`, `sliceCard_eq_four_mul_uCoeff`, `sliceCard_pos`,
  `prefixSliceSum`, `remainingShortSlots`, `prefixSliceSum_eq_four_mul_sum`,
  `remainingShortSlots_eq_split`, `remainingShortSlots_sub_sliceCard` — cost-length slices
  $N(k, \ell)$, prefix slice sums $W_{<n}(k)$, remaining short slots $V_n(k)$, and `uCoeff`
  expansions.
- `condSavingProb`, `binomHalfProb`, `condSavingProb_eq`, `condSavingProb_nonneg`,
  `condSavingProb_le_one`, `savingProb_eq_sum` — conditional saving probability
  $g_n(x) = \mathbb{P}(I_n = 1 \mid M(X_1^n) = x)$ and binomial decomposition of
  $\mathbb{P}(I_n = 1)$.
- `tail_saturation`, `tail_gap_identity_repaired`, `tail_gap_proof_step_counterexample` —
  right-tail saturation $g_n(x) = 1$ for $x \ge (n + 1)/2$, together with the repaired
  intermediate expression for $V_n(k) - N(k, n)$ and its counterexample at $n = 3, x = 2$.
- `expected_length_two`, `expected_length_three` — exact expected block lengths $23 / 8$ for
  $n = 2$ and $71 / 16$ for $n = 3$.

## Source correspondence

In `arXiv:2605.03552v1` (Stefano Della Fiore, Section 3 and Section 4):
- Section 3 Remark (Numerical check for small $n$): `expected_length_two`,
  `expected_length_three`.
- Section 4 (`\ref{eq:Ln-decomp}`): `codeWordLength`, `shortlexLength`, `savingIndicator`,
  `expected_shortlexLength_eq_sub_savingProb`.
- Section 4, Lemma 4 (`\ref{lem:Nkl}`): `sliceWords`, `sliceCard`, `sliceCard_eq`,
  `sliceCard_eq_four_mul_uCoeff`, `sliceCard_pos`.
- Section 4 (`\ref{eq:Vnk}`): `prefixSliceSum`, `remainingShortSlots`,
  `prefixSliceSum_eq_four_mul_sum`, `remainingShortSlots_eq_split`,
  `remainingShortSlots_sub_sliceCard`.
- Section 4, Lemma 5 (`\ref{lem:cond}`): `condSavingProb`, `binomHalfProb`,
  `condSavingProb_eq`, `condSavingProb_nonneg`, `condSavingProb_le_one`, `savingProb_eq_sum`.
- Section 4, Lemma 6 (`\ref{lem:tail}`): `tail_saturation`, `tail_gap_identity_repaired`,
  `tail_gap_proof_step_counterexample`.

## Formalization Notes

In `arXiv:2605.03552v1`, Section 4, proof of Lemma 6 (`\ref{lem:tail}`),
Eq. `\eqref{eq:tail-target-v2}`:
- In the intermediate expression for $V_n(k) - N(k, n)$ (with $k = n + 1 + x$, $y = n - 1 - x$,
  and $m = k - 2 = 2x + y$, written $x + 2y$ in the text), the $j = x$ term $U(m, x)$ is omitted
  from the subtracted upper sum, writing
  $V_n(k) - N(k, n) = 2\bigl(\sum_{j=0}^{x-1} U(m, j) - \sum_{j \ge x+1} U(m, j)\bigr)$ instead
  of $2\bigl(\sum_{j=0}^{x-1} U(m, j) - \sum_{j \ge x} U(m, j)\bigr)$.
- The statement of `\ref{lem:tail}` (`tail_saturation`) holds unconditionally as stated because the
  termwise bound $U(m, x - 1 - r) \ge U(m, x + r)$ proved in `\ref{lem:tail}` already covers
  $r = 0$ ($j = x$). `tail_gap_identity_repaired` proves the exact identity and
  `tail_gap_proof_step_counterexample` records the concrete discrepancy at $n = 3, x = 2$.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_03552

/-! ### Saving Indicator $I_n$ and Expected Codeword Length Decomposition -/

/-- Binary codeword length `|C(u)|` of a word `u : List Symbol` under `C`, defaulting to `0` on
inadmissible words. -/
noncomputable def codeWordLength
    (C : AdmissibleWord → NonemptyBinaryWord) (u : List Symbol) : ℕ :=
  if h : IsAdmissible u then (C ⟨u, h⟩).bits.length else 0

/-- Definitional unfolding of `codeWordLength`. -/
lemma codeWordLength_def (C : AdmissibleWord → NonemptyBinaryWord) (u : List Symbol) :
    codeWordLength C u = if h : IsAdmissible u then (C ⟨u, h⟩).bits.length else 0 := rfl

@[simp, grind =]
theorem codeWordLength_of_isAdmissible (C : AdmissibleWord → NonemptyBinaryWord)
    {u : List Symbol} (hu : IsAdmissible u) :
    codeWordLength C u = (C ⟨u, hu⟩).bits.length := by
  rw [codeWordLength_def]
  split_ifs
  rfl

@[simp, grind =]
theorem codeWordLength_of_not_isAdmissible (C : AdmissibleWord → NonemptyBinaryWord)
    {u : List Symbol} (hu : ¬ IsAdmissible u) :
    codeWordLength C u = 0 := by
  rw [codeWordLength_def]
  split_ifs
  rfl

/-- Canonical shortlex codeword length `|C(u)|` on `List Symbol` (`0` on inadmissible words). -/
noncomputable def shortlexLength (u : List Symbol) : ℕ :=
  codeWordLength shortlexCode u

/-- Definitional unfolding of `shortlexLength`. -/
lemma shortlexLength_def (u : List Symbol) :
    shortlexLength u = codeWordLength shortlexCode u := rfl

@[simp, grind =]
theorem shortlexLength_of_isAdmissible {u : List Symbol} (hu : IsAdmissible u) :
    shortlexLength u = (shortlexCode ⟨u, hu⟩).bits.length := by
  rw [shortlexLength_def, codeWordLength_of_isAdmissible shortlexCode hu]

@[simp, grind =]
theorem shortlexLength_of_not_isAdmissible {u : List Symbol} (hu : ¬ IsAdmissible u) :
    shortlexLength u = 0 := by
  rw [shortlexLength_def, codeWordLength_of_not_isAdmissible shortlexCode hu]

/-- One-bit saving indicator $I_n := \mathbf{1}\{|C(X_1^n)| = K(X_1^n) - 1\}$ on path space. -/
noncomputable def savingIndicator (n : ℕ) (ω : ℕ → Symbol) : ℝ :=
  if shortlexLength (sourceBlock n ω) = infoCostNat (sourceBlock n ω) - 1 then 1 else 0

/-- Definitional unfolding of `savingIndicator`. -/
lemma savingIndicator_def (n : ℕ) (ω : ℕ → Symbol) :
    savingIndicator n ω =
      if shortlexLength (sourceBlock n ω) = infoCostNat (sourceBlock n ω) - 1 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem savingIndicator_eq_one_iff (n : ℕ) (ω : ℕ → Symbol) :
    savingIndicator n ω = 1 ↔
      shortlexLength (sourceBlock n ω) = infoCostNat (sourceBlock n ω) - 1 := by
  rw [savingIndicator_def]
  split_ifs with h
  · simp [h]
  · simp [h]

@[simp, grind =]
theorem savingIndicator_eq_zero_iff (n : ℕ) (ω : ℕ → Symbol) :
    savingIndicator n ω = 0 ↔
      shortlexLength (sourceBlock n ω) ≠ infoCostNat (sourceBlock n ω) - 1 := by
  rw [savingIndicator_def]
  split_ifs with h
  · simp [h]
  · simp [h]

private lemma measurableSet_block_pred (n : ℕ) (P : List Symbol → Prop) :
    MeasurableSet {ω : ℕ → Symbol | P (sourceBlock n ω)} := by
  let Φ : (ℕ → Symbol) → (Fin n → Symbol) := fun ω j ↦ ω j.1
  have hΦ : Measurable Φ := by fun_prop
  have hpre : {ω : ℕ → Symbol | P (sourceBlock n ω)} =
      Φ ⁻¹' {w : Fin n → Symbol | P (List.ofFn w)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [sourceBlock_def]
  rw [hpre]
  exact hΦ MeasurableSet.of_discrete

private lemma integrable_block_fun (n : ℕ) (f : List Symbol → ℝ) :
    Integrable (fun ω : ℕ → Symbol ↦ f (sourceBlock n ω)) sourcePathMeasure := by
  let Φ : (ℕ → Symbol) → (Fin n → Symbol) := fun ω j ↦ ω j.1
  have hΦ : Measurable Φ := by fun_prop
  let g : (Fin n → Symbol) → ℝ := fun w ↦ f (List.ofFn w)
  have hg : Measurable g := measurable_of_countable g
  have hfun : (fun ω : ℕ → Symbol ↦ f (sourceBlock n ω)) = g ∘ Φ := by
    ext ω
    change f (sourceBlock n ω) = f (List.ofFn (Φ ω))
    rw [sourceBlock_def]
  rw [hfun]
  have : IsFiniteMeasure (sourcePathMeasure.map Φ) := Measure.isFiniteMeasure_map _ _
  exact (integrable_map_measure hg.stronglyMeasurable.aestronglyMeasurable
    hΦ.aemeasurable).mp Integrable.of_finite

/-- Expected shortlex codeword length decomposition:
$\mathbb{E}[|C(X_1^n)|] = \frac{3}{2} n + \frac{1}{2} - \mathbb{P}(I_n = 1)$ for $n \ge 1$. -/
theorem expected_shortlexLength_eq_sub_savingProb {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (shortlexLength (sourceBlock n ω) : ℝ) ∂sourcePathMeasure =
      (3 / 2 : ℝ) * n + 1 / 2 - (sourcePathMeasure {ω | savingIndicator n ω = 1}).toReal := by
  have hae : (fun ω : ℕ → Symbol ↦ (shortlexLength (sourceBlock n ω) : ℝ)) =ᵐ[sourcePathMeasure]
      fun ω : ℕ → Symbol ↦ infoCost (sourceBlock n ω) - savingIndicator n ω := by
    filter_upwards [ae_isAdmissible_sourceBlock hn] with ω hω
    rw [shortlexLength_of_isAdmissible hω, infoCost_eq_nat hω, savingIndicator_def,
      shortlexLength_of_isAdmissible hω]
    have h2 : 2 ≤ infoCostNat (sourceBlock n ω) := two_le_infoCostNat ⟨sourceBlock n ω, hω⟩
    rcases length_dichotomy ⟨sourceBlock n ω, hω⟩ with hlen | hlen
    · dsimp only at hlen
      rw [hlen]
      split_ifs with heq
      · have hsub : ((infoCostNat (sourceBlock n ω) - 1 : ℕ) : ℝ) =
            (infoCostNat (sourceBlock n ω) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hsub]
      · exact absurd rfl heq
    · dsimp only at hlen
      rw [hlen]
      split_ifs with heq
      · omega
      · rw [sub_zero]
  have hind : savingIndicator n =
      ({ω : ℕ → Symbol | savingIndicator n ω = 1} : Set (ℕ → Symbol)).indicator 1 := by
    ext ω
    rw [Set.indicator_apply]
    split_ifs with hmem
    · rw [Set.mem_ofPred_eq.mp hmem, Pi.one_apply]
    · exact (savingIndicator_eq_zero_iff n ω).mpr
        ((savingIndicator_eq_one_iff n ω).not.mp hmem)
  have hmeas : MeasurableSet {ω : ℕ → Symbol | savingIndicator n ω = 1} := by
    have hset : {ω : ℕ → Symbol | savingIndicator n ω = 1} =
        {ω : ℕ → Symbol |
          (if shortlexLength (sourceBlock n ω) = infoCostNat (sourceBlock n ω) - 1 then
            (1 : ℝ) else 0) = 1} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, savingIndicator_def]
    rw [hset]
    exact measurableSet_block_pred n
      (fun u ↦ (if shortlexLength u = infoCostNat u - 1 then (1 : ℝ) else 0) = 1)
  have hind_int : ∫ ω, savingIndicator n ω ∂sourcePathMeasure =
      (sourcePathMeasure {ω | savingIndicator n ω = 1}).toReal := by
    have h1 : ∫ ω, ({ω : ℕ → Symbol | savingIndicator n ω = 1} : Set (ℕ → Symbol)).indicator 1 ω
        ∂sourcePathMeasure = (sourcePathMeasure {ω | savingIndicator n ω = 1}).toReal :=
      integral_indicator_one hmeas
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ congrFun hind ω)
  have hint1 : Integrable (fun ω : ℕ → Symbol ↦ infoCost (sourceBlock n ω)) sourcePathMeasure :=
    integrable_block_fun n infoCost
  have hint2 : Integrable (savingIndicator n) sourcePathMeasure := by
    have hfun : savingIndicator n = fun ω ↦
        if shortlexLength (sourceBlock n ω) = infoCostNat (sourceBlock n ω) - 1 then 1 else 0 := by
      ext ω
      exact savingIndicator_def n ω
    rw [hfun]
    exact integrable_block_fun n
      (fun u ↦ if shortlexLength u = infoCostNat u - 1 then 1 else 0)
  rw [integral_congr_ae hae, integral_sub hint1 hint2, expected_infoCost_eq hn, hind_int]

/-! ### Cost-Length Slices $N(k, \ell)$, $W_{<n}(k)$, and $V_n(k)$ -/

/-- Finite set of admissible words of length `l` and integer information cost `k`. -/
def sliceWords (k l : ℕ) : Finset AdmissibleWord :=
  (admissibleWordsOfLength l).filter (fun u ↦ infoCostNat u.1 = k)

/-- Definitional unfolding of `sliceWords`. -/
lemma sliceWords_def (k l : ℕ) :
    sliceWords k l = (admissibleWordsOfLength l).filter (fun u ↦ infoCostNat u.1 = k) := rfl

@[simp, grind =]
theorem mem_sliceWords (k l : ℕ) (u : AdmissibleWord) :
    u ∈ sliceWords k l ↔ u.1.length = l ∧ infoCostNat u.1 = k := by
  rw [sliceWords_def, Finset.mem_filter, mem_admissibleWordsOfLength]

/-- Number $N(k, \ell)$ of admissible words of length `l` and integer information cost `k`. -/
def sliceCard (k l : ℕ) : ℕ :=
  (sliceWords k l).card

/-- Definitional unfolding of `sliceCard`. -/
lemma sliceCard_def (k l : ℕ) : sliceCard k l = (sliceWords k l).card := rfl

/-- Closed form for the cost-length slice cardinality $N(k, \ell)$ ($k \ge 2$, $\ell \ge 1$). -/
theorem sliceCard_eq {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) :
    sliceCard k l =
      if l + 1 ≤ k ∧ k - l - 1 ≤ l - 1 then
        4 * Nat.choose (l - 1) (k - l - 1) * 2 ^ (k - l - 1)
      else 0 := by
  have hk2 : 2 ≤ k := by omega
  by_cases hk_lo : l + 1 ≤ k
  · have hfilter : sliceWords k l =
        (admissibleWordsOfLength l).filter (fun u ↦ cdCount u.1 = k - l - 1) := by
      ext u
      rw [mem_sliceWords, Finset.mem_filter, mem_admissibleWordsOfLength, infoCostNat_def]
      omega
    rw [sliceCard_def, hfilter, card_admissibleWordsOfLength_cdCount_eq hl (k - l - 1)]
    split_ifs with hcond
    · rfl
    · have hlt : l - 1 < k - l - 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, mul_zero, zero_mul]
  · have hempty : sliceWords k l = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rw [mem_sliceWords, infoCostNat_def] at hu
      omega
    rw [sliceCard_def, hempty, Finset.card_empty]
    split_ifs with hcond
    · omega
    · rfl

/-- Representation of $N(k, \ell)$ via `uCoeff`: $N(k, \ell) = 4 U(k - 2, k - \ell - 1)$ for
$k \ge 2$ and $\ell \ge 1$. -/
theorem sliceCard_eq_four_mul_uCoeff {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) :
    sliceCard k l = 4 * uCoeff (k - 2) ((k : ℤ) - (l : ℤ) - 1) := by
  rw [sliceCard_eq hk hl]
  by_cases hk_lo : l + 1 ≤ k
  · have hj : (k : ℤ) - (l : ℤ) - 1 = ((k - l - 1 : ℕ) : ℤ) := by omega
    rw [hj, uCoeff_nat]
    split_ifs with h1 h2 h2
    · rw [show k - 2 - (k - l - 1) = l - 1 by omega]
      ring
    · omega
    · omega
    · rw [mul_zero]
  · have hneg : (k : ℤ) - (l : ℤ) - 1 < 0 := by omega
    rw [uCoeff_of_neg hneg, mul_zero]
    split_ifs with hcond
    · omega
    · rfl

/-- Positivity $0 < N(n + 1 + x, n)$ for $1 \le n$ and $x \le n - 1$. -/
theorem sliceCard_pos {n x : ℕ} (hn : 1 ≤ n) (hx : x ≤ n - 1) :
    0 < sliceCard (n + 1 + x) n := by
  rw [sliceCard_eq (by omega) hn]
  have h1 : n + 1 ≤ n + 1 + x := by omega
  have h2 : n + 1 + x - n - 1 = x := by omega
  split_ifs with hcond
  · rw [h2]
    exact mul_pos (mul_pos (by norm_num) (Nat.choose_pos hx)) (by positivity)
  · omega

/-- Number $W_{<n}(k) := \sum_{\ell=1}^{n-1} N(k, \ell)$ of admissible strings of cost `k` and
length strictly less than `n`. -/
def prefixSliceSum (n k : ℕ) : ℕ :=
  ∑ l ∈ Finset.Ico 1 n, sliceCard k l

/-- Definitional unfolding of `prefixSliceSum`. -/
lemma prefixSliceSum_def (n k : ℕ) :
    prefixSliceSum n k = ∑ l ∈ Finset.Ico 1 n, sliceCard k l := rfl

/-- Number $V_n(k) := S_k / 2 - W_{<n}(k)$ of short codewords remaining when entering the
length-`n` slice of cost class `k`. -/
def remainingShortSlots (n k : ℕ) : ℤ :=
  (costClassCard k / 2 : ℤ) - (prefixSliceSum n k : ℤ)

/-- Definitional unfolding of `remainingShortSlots`. -/
lemma remainingShortSlots_def (n k : ℕ) :
    remainingShortSlots n k = (costClassCard k / 2 : ℤ) - (prefixSliceSum n k : ℤ) := rfl

/-- Expression of $W_{<n}(n + 1 + x)$ as $4 \sum_{j = x + 1}^{n + x - 1} U(n + x - 1, j)$. -/
theorem prefixSliceSum_eq_four_mul_sum {n x : ℕ} (hn : 2 ≤ n) (hx : x ≤ n - 1) :
    prefixSliceSum n (n + 1 + x) =
      4 * ∑ j ∈ Finset.Ico (x + 1) (n + x), uCoeff (n + x - 1) j := by
  have hx_lt : x < n := by omega
  rw [prefixSliceSum_def]
  have hterm : ∀ l ∈ Finset.Ico 1 n,
      sliceCard (n + 1 + x) l = 4 * uCoeff (n + x - 1) ((n + x - l : ℕ) : ℤ) := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    rw [sliceCard_eq_four_mul_uCoeff (by omega) hl.1, show n + 1 + x - 2 = n + x - 1 by omega]
    have hj : ((n + 1 + x : ℕ) : ℤ) - (l : ℤ) - 1 = ((n + x - l : ℕ) : ℤ) := by omega
    rw [hj]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun l _ ↦ n + x - l) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_Ico] at hl ⊢
    omega
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [Finset.mem_Ico] at hl₁ hl₂
    omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    exact ⟨n + x - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

/-- Split expression for $V_n(n + 1 + x)$ in terms of `uCoeff (n + x - 1)`. -/
theorem remainingShortSlots_eq_split {n x : ℕ} (hn : 2 ≤ n) (hx : x ≤ n - 1) :
    remainingShortSlots n (n + 1 + x) =
      2 * ((uCoeff (n + x - 1) x : ℤ) + ∑ j ∈ Finset.range x, (uCoeff (n + x - 1) j : ℤ) -
        ∑ j ∈ Finset.Ico (x + 1) (n + x), (uCoeff (n + x - 1) j : ℤ)) := by
  have hhalf : (costClassCard (n + 1 + x) : ℤ) / 2 =
      2 * ∑ j ∈ Finset.range (n + x), (uCoeff (n + x - 1) j : ℤ) := by
    rw [costClassCard_eq_four_mul_sum (by omega : 2 ≤ n + 1 + x),
      show n + 1 + x - 1 = n + x by omega, show n + 1 + x - 2 = n + x - 1 by omega]
    push_cast
    omega
  rw [remainingShortSlots_def, hhalf, prefixSliceSum_eq_four_mul_sum hn hx]
  push_cast
  have hsplit1 : ∑ j ∈ Finset.range (n + x), (uCoeff (n + x - 1) j : ℤ) =
      (∑ j ∈ Finset.range x, (uCoeff (n + x - 1) j : ℤ)) +
        ∑ j ∈ Finset.Ico x (n + x), (uCoeff (n + x - 1) j : ℤ) :=
    (Finset.sum_range_add_sum_Ico (fun j ↦ (uCoeff (n + x - 1) j : ℤ))
      (by omega : x ≤ n + x)).symm
  have hsplit2 : ∑ j ∈ Finset.Ico x (n + x), (uCoeff (n + x - 1) j : ℤ) =
      (uCoeff (n + x - 1) x : ℤ) +
        ∑ j ∈ Finset.Ico (x + 1) (n + x), (uCoeff (n + x - 1) j : ℤ) :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega : x < n + x) _
  rw [hsplit1, hsplit2]
  ring

/-- Exact formula for $V_n(n + 1 + x) - N(n + 1 + x, n)$ in terms of `uCoeff (n + x - 1)`. -/
theorem remainingShortSlots_sub_sliceCard {n x : ℕ} (hn : 2 ≤ n) (hx : x ≤ n - 1) :
    remainingShortSlots n (n + 1 + x) - (sliceCard (n + 1 + x) n : ℤ) =
      2 * (∑ j ∈ Finset.range x, (uCoeff (n + x - 1) j : ℤ) -
        ∑ j ∈ Finset.Ico x (n + x), (uCoeff (n + x - 1) j : ℤ)) := by
  rw [remainingShortSlots_eq_split hn hx, sliceCard_eq_four_mul_uCoeff (by omega) (by omega)]
  have hx_eq : ((n + 1 + x : ℕ) : ℤ) - (n : ℤ) - 1 = (x : ℤ) := by omega
  rw [show n + 1 + x - 2 = n + x - 1 by omega, hx_eq]
  have hsplit : ∑ j ∈ Finset.Ico x (n + x), (uCoeff (n + x - 1) j : ℤ) =
      (uCoeff (n + x - 1) x : ℤ) +
        ∑ j ∈ Finset.Ico (x + 1) (n + x), (uCoeff (n + x - 1) j : ℤ) :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega : x < n + x) _
  rw [hsplit]
  push_cast
  ring

/-! ### Conditional Saving Formula -/

/-- Conditional saving probability $g_n(x) := \mathbb{P}(I_n = 1 \mid M(X_1^n) = x)$. -/
noncomputable def condSavingProb (n x : ℕ) : ℝ :=
  ((sourcePathMeasure[| {ω | cdCount (sourceBlock n ω) = x}])
    {ω | savingIndicator n ω = 1}).toReal

/-- Definitional unfolding of `condSavingProb`. -/
lemma condSavingProb_def (n x : ℕ) :
    condSavingProb n x =
      ((sourcePathMeasure[| {ω | cdCount (sourceBlock n ω) = x}])
        {ω | savingIndicator n ω = 1}).toReal := rfl

/-- Binomial probability $p_{m+1}(x) = \binom{m}{x} 2^{-m}$ for `m` coin flips. -/
noncomputable def binomHalfProb (m x : ℕ) : ℝ :=
  (Nat.choose m x : ℝ) * (2 : ℝ) ^ (-(m : ℤ))

/-- Definitional unfolding of `binomHalfProb`. -/
lemma binomHalfProb_def (m x : ℕ) :
    binomHalfProb m x = (Nat.choose m x : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := rfl

private lemma prefixSliceSum_eq_card_filter (n k : ℕ) :
    prefixSliceSum n k = ((costClassWords k).filter (fun v ↦ v.1.length < n)).card := by
  have hunion : (costClassWords k).filter (fun v ↦ v.1.length < n) =
      (Finset.Ico 1 n).biUnion (sliceWords k) := by
    ext v
    rw [Finset.mem_filter, mem_costClassWords, Finset.mem_biUnion]
    constructor
    · rintro ⟨hcost, hlen⟩
      exact ⟨v.1.length, Finset.mem_Ico.mpr ⟨isAdmissible_length_pos v.2, hlen⟩,
        (mem_sliceWords k v.1.length v).mpr ⟨rfl, hcost⟩⟩
    · rintro ⟨l, hl, hv⟩
      rw [Finset.mem_Ico] at hl
      rw [mem_sliceWords] at hv
      exact ⟨hv.2, hv.1 ▸ hl.2⟩
  have hdisj : (Finset.Ico 1 n : Set ℕ).PairwiseDisjoint (sliceWords k) := by
    intro l₁ _ l₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rw [mem_sliceWords] at hv₁ hv₂
    exact hne (hv₁.1.symm.trans hv₂.1)
  rw [prefixSliceSum_def, hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sliceCard_def]

private lemma admissibleWord_lt_of_length_lt {u v : AdmissibleWord}
    (hcost : infoCostNat u.1 = infoCostNat v.1) (hlen : u.1.length < v.1.length) : u < v :=
  (admissibleWord_lt_iff u v).mpr (Or.inr ⟨hcost, List.Shortlex.of_length_lt hlen⟩)

private lemma image_inClassRank_sliceWords (n k : ℕ) :
    (sliceWords k n).image inClassRank =
      Finset.Ico (prefixSliceSum n k) (prefixSliceSum n k + sliceCard k n) := by
  let W := prefixSliceSum n k
  let N := sliceCard k n
  have hsub_cost : sliceWords k n ⊆ costClassWords k := by
    intro u hu
    rw [mem_sliceWords] at hu
    exact (mem_costClassWords k u).mpr hu.2
  have hinj : Set.InjOn inClassRank (sliceWords k n : Set AdmissibleWord) :=
    (inClassRank_bijOn_range k).injOn.mono hsub_cost
  have hsub_ico : (sliceWords k n).image inClassRank ⊆ Finset.Ico W (W + N) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
    rw [mem_sliceWords] at hu
    rcases hu with ⟨hlen, hcost⟩
    rw [Finset.mem_Ico, inClassRank_def, hcost]
    have hlt_part : (costClassWords k).filter (fun v ↦ v.1.length < n) ⊆
        (costClassWords k).filter (fun v ↦ v < u) := by
      intro v hv
      rw [Finset.mem_filter, mem_costClassWords] at hv ⊢
      exact ⟨hv.1, admissibleWord_lt_of_length_lt (hv.1.trans hcost.symm) (hlen ▸ hv.2)⟩
    have hW : W ≤ ((costClassWords k).filter (fun v ↦ v < u)).card := by
      dsimp only [W]
      rw [prefixSliceSum_eq_card_filter n k]
      exact Finset.card_le_card hlt_part
    have hssub : (costClassWords k).filter (fun v ↦ v < u) ⊂
        (costClassWords k).filter (fun v ↦ v.1.length ≤ n) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
      · rw [Finset.mem_filter, mem_costClassWords] at hv ⊢
        refine ⟨hv.1, ?_⟩
        by_contra! hgt
        exact lt_asymm hv.2 (admissibleWord_lt_of_length_lt (hcost.trans hv.1.symm) (hlen ▸ hgt))
      · have hu_le : u ∈ (costClassWords k).filter (fun v ↦ v.1.length ≤ n) :=
          Finset.mem_filter.mpr ⟨(mem_costClassWords k u).mpr hcost, le_of_eq hlen⟩
        rw [← heq, Finset.mem_filter] at hu_le
        exact lt_irrefl u hu_le.2
    have hpart_le : (costClassWords k).filter (fun v ↦ v.1.length ≤ n) =
        (costClassWords k).filter (fun v ↦ v.1.length < n) ∪ sliceWords k n := by
      ext v
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, mem_costClassWords,
        mem_sliceWords]
      omega
    have hdisj : Disjoint ((costClassWords k).filter (fun v ↦ v.1.length < n))
        (sliceWords k n) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_filter] at hv1
      rw [mem_sliceWords] at hv2
      omega
    have hWN : ((costClassWords k).filter (fun v ↦ v.1.length ≤ n)).card = W + N := by
      dsimp only [W, N]
      rw [hpart_le, Finset.card_union_of_disjoint hdisj, prefixSliceSum_eq_card_filter n k,
        sliceCard_def]
    exact ⟨hW, hWN ▸ Finset.card_lt_card hssub⟩
  have hcard : ((sliceWords k n).image inClassRank).card = (Finset.Ico W (W + N)).card := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico, Nat.add_sub_cancel_left]
    rfl
  exact Finset.eq_of_subset_of_card_le hsub_ico (le_of_eq hcard.symm)

private lemma card_savingSlice_eq (n k : ℕ) :
    ((sliceWords k n).filter (fun u ↦ (shortlexCode u).bits.length = k - 1)).card =
      min (prefixSliceSum n k + sliceCard k n) (costClassCard k / 2) - prefixSliceSum n k := by
  let S := (sliceWords k n).filter (fun u ↦ (shortlexCode u).bits.length = k - 1)
  have hS_eq : S = (sliceWords k n).filter (fun u ↦ inClassRank u < costClassCard k / 2) := by
    refine Finset.filter_congr fun u hu ↦ ?_
    rw [mem_sliceWords] at hu
    rw [← hu.2, shortlexCode_length_eq_sub_one_iff u]
  have hsub_cost : sliceWords k n ⊆ costClassWords k := fun u hu ↦
    (mem_costClassWords k u).mpr ((mem_sliceWords k n u).mp hu).2
  have hinj : Set.InjOn inClassRank (sliceWords k n : Set AdmissibleWord) :=
    (inClassRank_bijOn_range k).injOn.mono hsub_cost
  have himg : S.image inClassRank =
      ((sliceWords k n).image inClassRank).filter (fun r ↦ r < costClassCard k / 2) := by
    rw [hS_eq]
    ext r
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, ⟨hu, hr⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, hr⟩
    · rintro ⟨⟨u, hu, rfl⟩, hr⟩
      exact ⟨u, ⟨hu, hr⟩, rfl⟩
  have hico : ((sliceWords k n).image inClassRank).filter (fun r ↦ r < costClassCard k / 2) =
      Finset.Ico (prefixSliceSum n k)
        (min (prefixSliceSum n k + sliceCard k n) (costClassCard k / 2)) := by
    rw [image_inClassRank_sliceWords n k]
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ico, lt_min_iff]
    tauto
  change S.card = _
  rw [← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _)), himg, hico,
    Nat.card_Ico]

/-- Conditional saving probability formula:
$g_n(x) = \min\bigl\{1, \max\bigl\{0, V_n(n + 1 + x) / N(n + 1 + x, n)\bigr\}\bigr\}$ for $n \ge 2$
and $x \le n - 1$. -/
theorem condSavingProb_eq {n x : ℕ} (hn : 2 ≤ n) (hx : x ≤ n - 1) :
    condSavingProb n x =
      min 1 (max 0 ((remainingShortSlots n (n + 1 + x) : ℝ) / (sliceCard (n + 1 + x) n : ℝ))) := by
  set k := n + 1 + x
  let S : Set (ℕ → Symbol) := {ω | cdCount (sourceBlock n ω) = x}
  let T : Set (ℕ → Symbol) := {ω | savingIndicator n ω = 1}
  have hS_meas : MeasurableSet S := measurableSet_block_pred n (fun u ↦ cdCount u = x)
  rw [condSavingProb_def]
  change (sourcePathMeasure[T | S]).toReal = _
  rw [ProbabilityTheory.cond_apply hS_meas sourcePathMeasure T,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_inv_mul]
  have hS_eq : (sourcePathMeasure S).toReal = (sliceCard k n : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
    dsimp only [S]
    rw [measure_block_pred_eq_sum (by omega : 1 ≤ n) (fun u ↦ cdCount u = x), ← Finset.sum_filter]
    have hflt : (admissibleWordsOfLength n).filter (fun u ↦ cdCount u.1 = x) = sliceWords k n := by
      ext u
      rw [Finset.mem_filter, mem_admissibleWordsOfLength, mem_sliceWords, infoCostNat_def]
      omega
    have hcongr : ∀ u ∈ sliceWords k n,
        (2 : ℝ) ^ (-(infoCostNat u.1 : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
      intro u hu
      rw [((mem_sliceWords k n u).mp hu).2]
    rw [hflt, Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, sliceCard_def]
  have hST_eq : (sourcePathMeasure (S ∩ T)).toReal =
      (((sliceWords k n).filter (fun u ↦ (shortlexCode u).bits.length = k - 1)).card : ℝ) *
        (2 : ℝ) ^ (-(k : ℤ)) := by
    have hinter : S ∩ T = {ω : ℕ → Symbol |
        cdCount (sourceBlock n ω) = x ∧
          (if shortlexLength (sourceBlock n ω) = infoCostNat (sourceBlock n ω) - 1 then
            (1 : ℝ) else 0) = 1} := by
      ext ω
      simp only [S, T, Set.mem_inter_iff, Set.mem_ofPred_eq, savingIndicator_def]
    rw [hinter,
      measure_block_pred_eq_sum (by omega : 1 ≤ n)
        (fun u ↦ cdCount u = x ∧
          (if shortlexLength u = infoCostNat u - 1 then (1 : ℝ) else 0) = 1),
      ← Finset.sum_filter]
    have hflt : (admissibleWordsOfLength n).filter
        (fun u : AdmissibleWord ↦ cdCount u.1 = x ∧
          (if shortlexLength u.1 = infoCostNat u.1 - 1 then (1 : ℝ) else 0) = 1) =
        (sliceWords k n).filter (fun u ↦ (shortlexCode u).bits.length = k - 1) := by
      ext u
      have heta : (⟨u.1, u.2⟩ : AdmissibleWord) = u := Subtype.eta u u.2
      have hk_sub : k - 1 = n + x := by omega
      rw [Finset.mem_filter, Finset.mem_filter, mem_admissibleWordsOfLength, mem_sliceWords,
        shortlexLength_of_isAdmissible u.2, heta, infoCostNat_def, hk_sub]
      have hite : ∀ P : Prop, ∀ [Decidable P],
          ((if P then (1 : ℝ) else 0) = 1) ↔ P := fun P _ ↦ by
        split_ifs with h <;> simp [h]
      rw [hite]
      constructor
      · rintro ⟨hlen, hcd, hlen2⟩
        refine ⟨⟨hlen, by omega⟩, ?_⟩
        omega
      · rintro ⟨⟨hlen, hcost⟩, hlen2⟩
        refine ⟨hlen, by omega, ?_⟩
        omega
    have hcongr : ∀ u ∈ (sliceWords k n).filter (fun u ↦ (shortlexCode u).bits.length = k - 1),
        (2 : ℝ) ^ (-(infoCostNat u.1 : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
      intro u hu
      rw [Finset.mem_filter, mem_sliceWords] at hu
      rw [hu.1.2]
    rw [hflt, Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hpow_ne : (2 : ℝ) ^ (-(k : ℤ)) ≠ 0 := by positivity
  rw [hST_eq, hS_eq, mul_div_mul_right _ _ hpow_ne, card_savingSlice_eq n k]
  set W := prefixSliceSum n k
  set N := sliceCard k n
  set H := costClassCard k / 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (sliceCard_pos (by omega) hx)
  have hd : 2 * H = costClassCard k := two_mul_costClassCard_div_two (by omega : 2 ≤ k)
  have hV_eq : (remainingShortSlots n k : ℝ) = (H : ℝ) - (W : ℝ) := by
    rw [remainingShortSlots_def]
    have hdZ : (costClassCard k : ℤ) / 2 = (H : ℤ) := by
      have h2 : 2 * (H : ℤ) = (costClassCard k : ℤ) := by exact_mod_cast hd
      omega
    rw [hdZ]
    push_cast
    rfl
  rw [hV_eq]
  rcases le_or_gt H W with hHW | hWH
  · have hmin : min (W + N) H - W = 0 := by omega
    rw [hmin, Nat.cast_zero, zero_div]
    have hdiv_le : ((H : ℝ) - (W : ℝ)) / (N : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : (H : ℤ) - W ≤ 0))
        (le_of_lt hN_pos)
    rw [max_eq_left hdiv_le, min_eq_right (by norm_num)]
  · rcases le_or_gt H (W + N) with hHWN | hWNH
    · have hmin : min (W + N) H - W = H - W := by omega
      rw [hmin, Nat.cast_sub (le_of_lt hWH)]
      have h0 : 0 ≤ ((H : ℝ) - (W : ℝ)) / (N : ℝ) :=
        div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ H - W)) (le_of_lt hN_pos)
      have h1 : ((H : ℝ) - (W : ℝ)) / (N : ℝ) ≤ 1 :=
        (div_le_one hN_pos).mpr (by exact_mod_cast (by omega : (H : ℤ) - W ≤ N))
      rw [max_eq_right h0, min_eq_right h1]
    · have hmin : min (W + N) H - W = N := by omega
      rw [hmin, div_self hN_pos.ne']
      have h1 : 1 ≤ ((H : ℝ) - (W : ℝ)) / (N : ℝ) :=
        (one_le_div hN_pos).mpr (by exact_mod_cast (by omega : (N : ℤ) ≤ H - W))
      rw [max_eq_right (by linarith), min_eq_left h1]

/-- Nonnegativity $0 \le g_n(x)$ for all `n, x : ℕ`. -/
theorem condSavingProb_nonneg (n x : ℕ) : 0 ≤ condSavingProb n x :=
  ENNReal.toReal_nonneg

/-- Upper bound $g_n(x) \le 1$ for all `n, x : ℕ`. -/
theorem condSavingProb_le_one (n x : ℕ) : condSavingProb n x ≤ 1 := by
  rw [condSavingProb_def]
  let S : Set (ℕ → Symbol) := {ω | cdCount (sourceBlock n ω) = x}
  let T : Set (ℕ → Symbol) := {ω | savingIndicator n ω = 1}
  have hle : sourcePathMeasure[T | S] ≤ 1 := by
    change ((sourcePathMeasure S)⁻¹ • sourcePathMeasure.restrict S) T ≤ 1
    rw [smul_apply, smul_eq_mul]
    have hmono : sourcePathMeasure.restrict S T ≤ sourcePathMeasure S :=
      calc
        sourcePathMeasure.restrict S T ≤ sourcePathMeasure.restrict S Set.univ :=
          measure_mono (Set.subset_univ T)
        _ = sourcePathMeasure S := by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans
      (ENNReal.inv_mul_le_one (sourcePathMeasure S))
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (ENNReal.ofReal_one ▸ hle)

/-- Binomial mixture decomposition of the overall saving probability:
$\mathbb{P}(I_n = 1) = \sum_{x=0}^{n-1} \binom{n - 1}{x} 2^{-(n - 1)} g_n(x)$ for $n \ge 2$. -/
theorem savingProb_eq_sum {n : ℕ} (hn : 2 ≤ n) :
    (sourcePathMeasure {ω | savingIndicator n ω = 1}).toReal =
      ∑ x ∈ Finset.range n, binomHalfProb (n - 1) x * condSavingProb n x := by
  let T : Set (ℕ → Symbol) := {ω | savingIndicator n ω = 1}
  let S : ℕ → Set (ℕ → Symbol) := fun x ↦ {ω | cdCount (sourceBlock n ω) = x}
  have hS_meas : ∀ x : ℕ, MeasurableSet (S x) :=
    fun x ↦ measurableSet_block_pred n (fun u ↦ cdCount u = x)
  have hcover : T = ⋃ x ∈ Finset.range n, S x ∩ T := by
    ext ω
    rw [Set.mem_iUnion₂]
    constructor
    · intro hT
      have hlen : (sourceBlock n ω).length = n := sourceBlock_length n ω
      have hcd := cdCount_le_length_sub_one (sourceBlock n ω)
      exact ⟨cdCount (sourceBlock n ω), Finset.mem_range.mpr (by omega), rfl, hT⟩
    · rintro ⟨_, _, _, hT⟩
      exact hT
  have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint (fun x ↦ S x ∩ T) := by
    intro x _ y _ hxy
    change Disjoint (S x ∩ T) (S y ∩ T)
    rw [Set.disjoint_left]
    intro ω hx hy
    exact hxy (hx.1.symm.trans hy.1)
  have hmeas_inter : ∀ x ∈ Finset.range n, MeasurableSet (S x ∩ T) := by
    intro x _
    have hT_meas : MeasurableSet T := by
      have hset : T = {ω : ℕ → Symbol |
          (if shortlexLength (sourceBlock n ω) = infoCostNat (sourceBlock n ω) - 1 then
            (1 : ℝ) else 0) = 1} := by
        ext ω
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, savingIndicator_def]
      rw [hset]
      exact measurableSet_block_pred n
        (fun u ↦ (if shortlexLength u = infoCostNat u - 1 then (1 : ℝ) else 0) = 1)
    exact (hS_meas x).inter hT_meas
  have hsum_meas : sourcePathMeasure T = ∑ x ∈ Finset.range n, sourcePathMeasure (S x ∩ T) := by
    conv_lhs => rw [hcover]
    exact measure_biUnion_finset hdisj hmeas_inter
  have hterm : ∀ x ∈ Finset.range n,
      binomHalfProb (n - 1) x * condSavingProb n x = (sourcePathMeasure (S x ∩ T)).toReal := by
    intro x hx
    rw [Finset.mem_range] at hx
    have hbin : (sourcePathMeasure (S x)).toReal = binomHalfProb (n - 1) x := by
      dsimp only [S]
      rw [cdCount_binomial_law (by omega : 1 ≤ n) x]
      split_ifs with hle
      · rw [binomHalfProb_def]
      · omega
    rw [← hbin, condSavingProb_def, mul_comm, ← ENNReal.toReal_mul,
      ProbabilityTheory.cond_mul_eq_inter (hS_meas x) T sourcePathMeasure]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top _ _)]
  exact congrArg ENNReal.toReal hsum_meas

/-! ### Tail Saturation and Repaired Proof-Step Identity -/

/-- Repaired intermediate identity for $V_n(n + 1 + x) - N(n + 1 + x, n)$ in terms of
$y = n - 1 - x$ and $m = 2x + y = n + x - 1$:
$V_n(k) - N(k, n) = 2 \bigl(\sum_{j < x} U(2x + y, j) - \sum_{j = x}^{2x + y} U(2x + y, j)\bigr)$,
including the $j = x$ term $U(2x + y, x)$ in the subtracted upper sum. -/
theorem tail_gap_identity_repaired {n x : ℕ} (hn : 2 ≤ n) (hx : x ≤ n - 1) :
    remainingShortSlots n (n + 1 + x) - (sliceCard (n + 1 + x) n : ℤ) =
      2 * (∑ j ∈ Finset.range x, (uCoeff (2 * x + (n - 1 - x)) j : ℤ) -
        ∑ j ∈ Finset.Ico x (2 * x + (n - 1 - x) + 1), (uCoeff (2 * x + (n - 1 - x)) j : ℤ)) := by
  rw [remainingShortSlots_sub_sliceCard hn hx]
  have hm : n + x - 1 = 2 * x + (n - 1 - x) := by omega
  have hm1 : n + x = 2 * x + (n - 1 - x) + 1 := by omega
  rw [hm, hm1]

/-- Right-tail saturation: for $n \ge 2$ and $(n + 1)/2 \le x \le n - 1$, $g_n(x) = 1$. -/
theorem tail_saturation {n x : ℕ} (hn : 2 ≤ n) (hx : x ≤ n - 1)
    (htail : (n + 1 : ℝ) / 2 ≤ x) : condSavingProb n x = 1 := by
  have h2x : n + 1 ≤ 2 * x := by
    have hR : (n + 1 : ℝ) ≤ 2 * (x : ℝ) := by linarith
    exact_mod_cast hR
  have hxy : (n - 1 - x) + 2 ≤ x := by omega
  have hineq := uCoeff_tail_ineq x (n - 1 - x) hxy
  have hineqZ : (0 : ℤ) ≤ ∑ j ∈ Finset.range x, (uCoeff (2 * x + (n - 1 - x)) j : ℤ) -
      ∑ j ∈ Finset.Ico x (2 * x + (n - 1 - x) + 1),
        (uCoeff (2 * x + (n - 1 - x)) j : ℤ) := by
    have hcast : (∑ j ∈ Finset.Ico x (2 * x + (n - 1 - x) + 1),
        (uCoeff (2 * x + (n - 1 - x)) j : ℤ)) ≤
        ∑ j ∈ Finset.range x, (uCoeff (2 * x + (n - 1 - x)) j : ℤ) := by
      exact_mod_cast hineq
    linarith
  have hgap := tail_gap_identity_repaired hn hx
  have hleZ : (sliceCard (n + 1 + x) n : ℤ) ≤ remainingShortSlots n (n + 1 + x) := by
    linarith
  have hposR : (0 : ℝ) < (sliceCard (n + 1 + x) n : ℝ) :=
    Nat.cast_pos.mpr (sliceCard_pos (by omega) hx)
  have hleR : (1 : ℝ) ≤ (remainingShortSlots n (n + 1 + x) : ℝ) /
      (sliceCard (n + 1 + x) n : ℝ) :=
    (one_le_div hposR).mpr (by exact_mod_cast hleZ)
  rw [condSavingProb_eq hn hx, max_eq_right (by linarith), min_eq_left hleR]

/-- Concrete counterexample at $n = 3, x = 2$ showing that omitting the $j = x$ term from the
subtracted sum in `tail_gap_identity_repaired` yields `14` instead of the true value `6`. -/
theorem tail_gap_proof_step_counterexample :
    let n := 3; let x := 2; let y := n - 1 - x; let k := n + 1 + x; let m := 2 * x + y;
    remainingShortSlots n k - (sliceCard k n : ℤ) = 6 ∧
      2 * (∑ j ∈ Finset.range x, (uCoeff m j : ℤ) -
        ∑ j ∈ Finset.Ico (x + 1) (m + 1), (uCoeff m j : ℤ)) = 14 ∧
      remainingShortSlots n k - (sliceCard k n : ℤ) ≠
        2 * (∑ j ∈ Finset.range x, (uCoeff m j : ℤ) -
          ∑ j ∈ Finset.Ico (x + 1) (m + 1), (uCoeff m j : ℤ)) := by
  dsimp only
  have hrng : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
  have hico1 : Finset.Ico (2 : ℕ) 5 = ({2, 3, 4} : Finset ℕ) := by decide
  have hico2 : Finset.Ico (3 : ℕ) 5 = ({3, 4} : Finset ℕ) := by decide
  have h1_aux : (2 : ℤ) * (∑ j ∈ Finset.range 2, (uCoeff 4 (j : ℤ) : ℤ) -
      ∑ j ∈ Finset.Ico (2 : ℕ) 5, (uCoeff 4 (j : ℤ) : ℤ)) = 6 := by
    rw [hrng, hico1, Finset.sum_pair (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp only [uCoeff_nat]
    norm_num
  have h1 : remainingShortSlots 3 (3 + 1 + 2) - (sliceCard (3 + 1 + 2) 3 : ℤ) = 6 :=
    (tail_gap_identity_repaired (n := 3) (x := 2) (by omega) (by omega)).trans h1_aux
  have h2_aux : (2 : ℤ) * (∑ j ∈ Finset.range 2, (uCoeff 4 (j : ℤ) : ℤ) -
      ∑ j ∈ Finset.Ico (3 : ℕ) 5, (uCoeff 4 (j : ℤ) : ℤ)) = 14 := by
    rw [hrng, hico2, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp only [uCoeff_nat]
    norm_num
  have h2 : (2 : ℤ) * (∑ j ∈ Finset.range 2, (uCoeff (2 * 2 + (3 - 1 - 2)) j : ℤ) -
      ∑ j ∈ Finset.Ico (2 + 1 : ℕ) (2 * 2 + (3 - 1 - 2) + 1),
        (uCoeff (2 * 2 + (3 - 1 - 2)) j : ℤ)) = 14 := h2_aux
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-! ### Small-$n$ Numerical Checks -/

private lemma costClassCard_four_val : costClassCard 4 = 12 := by
  have h := costClassCard_closed_form_int (k := 4) (by omega)
  omega

private lemma costClassCard_five_val : costClassCard 5 = 20 := by
  have h := costClassCard_closed_form_int (k := 5) (by omega)
  omega

private lemma sliceCard_eval {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) :
    sliceCard k l =
      if l + 1 ≤ k ∧ k - l - 1 ≤ l - 1 then
        4 * Nat.choose (l - 1) (k - l - 1) * 2 ^ (k - l - 1)
      else 0 :=
  sliceCard_eq hk hl

/-- Numerical check for $n = 2$: $\mathbb{E}[|C(X_1^2)|] = 23 / 8$. -/
theorem expected_length_two :
    ∫ ω, (shortlexLength (sourceBlock 2 ω) : ℝ) ∂sourcePathMeasure = 23 / 8 := by
  rw [expected_shortlexLength_eq_sub_savingProb (by omega), savingProb_eq_sum (by omega),
    Finset.sum_range_succ, Finset.sum_range_one]
  have hico : Finset.Ico 1 2 = {1} := by decide
  have hg0 : condSavingProb 2 0 = 1 / 2 := by
    rw [condSavingProb_eq (by omega) (by omega), remainingShortSlots_def, prefixSliceSum_def,
      hico, Finset.sum_singleton]
    rw [show 2 + 1 + 0 = 3 by rfl, sliceCard_eval (by omega) (by omega),
      sliceCard_eval (by omega) (by omega), costClassCard_three]
    norm_num
  have hg1 : condSavingProb 2 1 = 3 / 4 := by
    rw [condSavingProb_eq (by omega) (by omega), remainingShortSlots_def, prefixSliceSum_def,
      hico, Finset.sum_singleton]
    rw [show 2 + 1 + 1 = 4 by rfl, sliceCard_eval (by omega) (by omega),
      sliceCard_eval (by omega) (by omega), costClassCard_four_val]
    norm_num
  rw [hg0, hg1, binomHalfProb_def, binomHalfProb_def]
  norm_num

/-- Numerical check for $n = 3$: $\mathbb{E}[|C(X_1^3)|] = 71 / 16$. -/
theorem expected_length_three :
    ∫ ω, (shortlexLength (sourceBlock 3 ω) : ℝ) ∂sourcePathMeasure = 71 / 16 := by
  rw [expected_shortlexLength_eq_sub_savingProb (by omega), savingProb_eq_sum (by omega),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hico : Finset.Ico 1 3 = {1, 2} := by decide
  have hg0 : condSavingProb 3 0 = 0 := by
    rw [condSavingProb_eq (by omega) (by omega), remainingShortSlots_def, prefixSliceSum_def,
      hico, Finset.sum_pair (by decide)]
    rw [show 3 + 1 + 0 = 4 by rfl, sliceCard_eval (by omega) (by omega),
      sliceCard_eval (by omega) (by omega), sliceCard_eval (by omega) (by omega),
      costClassCard_four_val]
    norm_num
  have hg1 : condSavingProb 3 1 = 5 / 8 := by
    rw [condSavingProb_eq (by omega) (by omega), remainingShortSlots_def, prefixSliceSum_def,
      hico, Finset.sum_pair (by decide)]
    rw [show 3 + 1 + 1 = 5 by rfl, sliceCard_eval (by omega) (by omega),
      sliceCard_eval (by omega) (by omega), sliceCard_eval (by omega) (by omega),
      costClassCard_five_val]
    norm_num
  have hg2 : condSavingProb 3 2 = 1 :=
    tail_saturation (n := 3) (x := 2) (by omega) (by omega) (by norm_num)
  rw [hg0, hg1, hg2, binomHalfProb_def, binomHalfProb_def, binomHalfProb_def]
  norm_num

end Papers.arxiv_2605_03552
