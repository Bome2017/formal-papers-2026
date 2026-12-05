module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abd AlRahman R. AlMomani,
"Scale Partitioning by Incremental Nested Entropy: A Measure-Oriented Theory of Multiscale
Structure", arXiv:2608.17391 (v1), https://arxiv.org/abs/2608.17391.
Original paper copyright (c) 2026 Abd AlRahman R. AlMomani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Sort

import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Incremental Nested Entropy and the Entropy-Effective State of an Ordered Measure

For a finite family of objects carrying a nonnegative scalar measure $\mu : \mathrm{Fin}\,N \to
\mathbb{R}$, stable nondecreasing sorting produces ordered values $m_{(1)} \le \cdots \le m_{(N)}$,
cumulative prefix sums $S_n = \sum_{j=1}^n m_{(j)}$, and normalized prefix weights
$p_j^{(n)} = m_{(j)} / S_n$ whenever $S_n > 0$. Evaluating base-$2$ Shannon entropy along the
accumulated prefixes defines the incremental nested entropy profile $E_n$, its local increments
$\Delta_n = E_n - E_{n-1}$, and the entropy-effective state variables
$N_{\mathrm{eff}} = 2^{E_n}$ and $a_{\mathrm{eff}} = S_n / N_{\mathrm{eff}}$.

## Main declarations

- **Stable nondecreasing ordering and prefix weights**:
  `InformationTheory.sortedMeasure`, `InformationTheory.tuple_sort_smul_pos`,
  `InformationTheory.prefixIndices`, `InformationTheory.prefixSum`,
  `InformationTheory.prefixWeight`.
- **Base-$2$ binary entropy, incremental nested entropy, and positive scale invariance**:
  `InformationTheory.binEntropyBits`, `InformationTheory.nestedEntropy`,
  `InformationTheory.nestedEntropy_le_logb_two`,
  `InformationTheory.nestedEntropy_eq_logb_two_iff`,
  `InformationTheory.nestedEntropy_eq_zero_iff`,
  `InformationTheory.entropyIncrement`, `InformationTheory.incomingMassFrac`,
  `InformationTheory.nestedEntropy_smul_pos`, `InformationTheory.entropyIncrement_smul_pos`.
- **One-step grouping recurrence, zero-entropy boundary behavior, and enlarged prefixes**:
  `InformationTheory.nestedEntropy_eq_recurrence`,
  `InformationTheory.entropyIncrement_eq_recurrence`,
  `InformationTheory.nestedEntropy_pos_of_nestedEntropy_pred_eq_zero`,
  `InformationTheory.entropyIncrement_pos_of_nestedEntropy_pred_eq_zero`,
  `InformationTheory.entropyIncrement_nonneg_of_nestedEntropy_pred_eq_zero`,
  `InformationTheory.appendPrefix`, `InformationTheory.nestedEntropy_appendPrefix_eq_recurrence`,
  `InformationTheory.nestedEntropy_appendPrefix_sortedMeasure`.
- **Entropy-effective state, entropy deficit, and measure-weighted geometric representation**:
  `InformationTheory.entropyEffectiveSize`, `InformationTheory.entropyEffectiveScale`,
  `InformationTheory.entropyDeficit`, `InformationTheory.prefixArithmeticMean`,
  `InformationTheory.prefixPosSupport`, `InformationTheory.entropyEffectiveSize_le`,
  `InformationTheory.entropyEffectiveSize_eq_natCast_iff`,
  `InformationTheory.div_entropyEffectiveSize_eq_rpow_entropyDeficit`,
  `InformationTheory.entropyEffectiveScale_eq_prod_rpow`.

## Source correspondence

In `main.tex` ( and
):
-  (ordered measure, cumulative prefix sums, normalized prefix weights):
  `sortedMeasure`, `monotone_sortedMeasure`, `sortedMeasure_eq_self_of_monotone`,
  `tuple_sort_smul_pos`, `sortedMeasure_smul_pos`, `prefixIndices`, `prefixSum`,
  `prefixSum_succ`, `prefixSum_mono`, `prefixSum_full`, `prefixWeight`,
  `sum_prefixWeight_prefixIndices`, `sum_prefixWeight_univ`.
-  and  (incremental nested entropy and uniform /
  point-mass characterizations):
  `binEntropyBits`, `nestedEntropy`, `nestedEntropy_eq_sum_negMulLog_div_log_two`,
  `nestedEntropy_zero`, `nestedEntropy_one`, `nestedEntropy_nonneg`,
  `nestedEntropy_le_logb_two`, `nestedEntropy_eq_logb_two_iff`, `nestedEntropy_eq_zero_iff`,
  `entropyIncrement`, `incomingMassFrac`.
-  and  (one-step entropy recurrence, zero-entropy
  boundary case, and unordered single-element prefix extension):
  `nestedEntropy_eq_recurrence`, `entropyIncrement_eq_recurrence`,
  `nestedEntropy_pos_of_nestedEntropy_pred_eq_zero`,
  `entropyIncrement_pos_of_nestedEntropy_pred_eq_zero`,
  `entropyIncrement_nonneg_of_nestedEntropy_pred_eq_zero`, `appendPrefix`,
  `prefixSum_appendPrefix_full`, `nestedEntropy_appendPrefix_eq_recurrence`,
  `nestedEntropy_appendPrefix_sortedMeasure`.
-  (positive scale invariance of the sorted weights, nested entropy
  profile, and effective size; homogeneous scaling of effective scale):
  `prefixSum_smul_pos`, `prefixWeight_smul_pos`, `nestedEntropy_smul_pos`,
  `entropyIncrement_smul_pos`, `entropyEffectiveSize_smul_pos`,
  `entropyEffectiveScale_smul_pos`.
-  and  (entropy-effective size,
  entropy-effective scale, arithmetic mean, and entropy deficit):
  `entropyEffectiveSize`, `entropyEffectiveScale`, `entropyDeficit`, `prefixArithmeticMean`,
  `entropyEffectiveSize_pos`, `one_le_entropyEffectiveSize`, `entropyEffectiveSize_le`,
  `entropyEffectiveSize_eq_natCast_iff`, `entropyEffectiveScale_pos`, `entropyDeficit_nonneg`,
  `div_entropyEffectiveSize_eq_rpow_entropyDeficit`.
-  and  (measure-weighted geometric mean
  representation of $a_{\mathrm{eff}}$):
  `prefixPosSupport`, `entropyEffectiveScale_eq_prod_rpow`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace InformationTheory

/-! ### Stable nondecreasing ordering and prefix indexing -/

/-- Stable nondecreasing rearrangement $m_{(j)} = \mu(\sigma(j))$ of a scalar measure
$\mu : \mathrm{Fin}\,N \to \mathbb{R}$, where $\sigma = \mathrm{Tuple.sort}\,\mu$. -/
def sortedMeasure {N : ℕ} (μ : Fin N → ℝ) (j : Fin N) : ℝ :=
  μ (Tuple.sort μ j)

/-- Definitional unfolding of `sortedMeasure`. -/
lemma sortedMeasure_def {N : ℕ} (μ : Fin N → ℝ) (j : Fin N) :
    sortedMeasure μ j = μ (Tuple.sort μ j) := rfl

/-- The stably sorted measure $j \mapsto m_{(j)}$ is nondecreasing on $\mathrm{Fin}\,N$. -/
theorem monotone_sortedMeasure {N : ℕ} (μ : Fin N → ℝ) : Monotone (sortedMeasure μ) :=
  Tuple.monotone_sort μ

/-- If $\mu : \mathrm{Fin}\,N \to \mathbb{R}$ is already monotone, stable sorting leaves it
unchanged. -/
theorem sortedMeasure_eq_self_of_monotone {N : ℕ} {μ : Fin N → ℝ} (hμ : Monotone μ) :
    sortedMeasure μ = μ := by
  ext j
  rw [sortedMeasure_def, Tuple.sort_eq_refl_iff_monotone.mpr hμ, Equiv.refl_apply]

/-- Multiplying a tuple $\mu : \mathrm{Fin}\,N \to \mathbb{R}$ by a strictly positive scalar
$\alpha > 0$ preserves its stable sorting permutation $\mathrm{Tuple.sort}$. -/
theorem tuple_sort_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) :
    Tuple.sort (α • μ) = Tuple.sort μ := by
  symm
  refine Tuple.eq_sort_iff.mpr ⟨fun i j hij ↦ ?_, fun i j hij h_eq ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_left (Tuple.monotone_sort μ hij) hα.le
  · simp only [Pi.smul_apply, smul_eq_mul] at h_eq
    exact Tuple.isStable_sort μ hij (mul_left_cancel₀ hα.ne' h_eq)

/-- Positive scalar rescaling $\alpha \cdot \mu$ multiplies every sorted measure value by $\alpha$.
-/
@[simp]
theorem sortedMeasure_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (j : Fin N) :
    sortedMeasure (α • μ) j = α * sortedMeasure μ j := by
  rw [sortedMeasure_def, sortedMeasure_def, tuple_sort_smul_pos hα, Pi.smul_apply, smul_eq_mul]

/-- The finite set $\{j \in \mathrm{Fin}\,N \mid j < n\}$ of the first $n$ zero-based ordered
indices in $\mathrm{Fin}\,N$. -/
def prefixIndices (N n : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun j : Fin N ↦ j.val < n)

/-- Definitional unfolding of `prefixIndices`. -/
lemma prefixIndices_def (N n : ℕ) :
    prefixIndices N n = Finset.univ.filter (fun j : Fin N ↦ j.val < n) := rfl

/-- An index $j \in \mathrm{Fin}\,N$ belongs to $\mathrm{prefixIndices}\,N\,n$ iff $j < n$. -/
@[simp, grind =]
lemma mem_prefixIndices {N n : ℕ} {j : Fin N} :
    j ∈ prefixIndices N n ↔ j.val < n := by
  simp [prefixIndices_def]

/-- The $0$-th prefix index set is empty. -/
@[simp]
lemma prefixIndices_zero (N : ℕ) : prefixIndices N 0 = ∅ := by
  ext j
  simp

/-- The $N$-th prefix index set covers all of $\mathrm{Fin}\,N$. -/
@[simp]
lemma prefixIndices_self (N : ℕ) : prefixIndices N N = Finset.univ := by
  ext j
  simp [j.isLt]

/-- Whenever $N \le n$, the prefix index set $\mathrm{prefixIndices}\,N\,n$ covers all of
$\mathrm{Fin}\,N$. -/
lemma prefixIndices_of_le_card {N n : ℕ} (hn : N ≤ n) :
    prefixIndices N n = Finset.univ := by
  ext j
  simp [j.isLt.trans_le hn]

/-- Stepping from prefix length $n$ to $n + 1$ for $n < N$ inserts the index $\langle n, hn\rangle$
into $\mathrm{prefixIndices}\,N\,n$. -/
lemma prefixIndices_succ {N n : ℕ} (hn : n < N) :
    prefixIndices N (n + 1) = insert ⟨n, hn⟩ (prefixIndices N n) := by
  ext j
  simp only [mem_prefixIndices, Finset.mem_insert, Fin.ext_iff]
  omega

/-- For $n \le N$, the prefix index set $\mathrm{prefixIndices}\,N\,n$ has cardinality $n$. -/
lemma card_prefixIndices_of_le {N n : ℕ} (hn : n ≤ N) :
    (prefixIndices N n).card = n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : k < N := hn
    rw [prefixIndices_succ hk, Finset.card_insert_of_notMem (by simp), ih hk.le]

/-- Cumulative measure $S_n = \sum_{j < n} m_{(j)}$ of the first $n$ stably sorted values of $\mu$.
-/
def prefixSum {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ prefixIndices N n, sortedMeasure μ j

/-- Definitional unfolding of `prefixSum`. -/
lemma prefixSum_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) :
    prefixSum μ n = ∑ j ∈ prefixIndices N n, sortedMeasure μ j := rfl

/-- The cumulative sum of the empty $0$-th prefix vanishes. -/
@[simp]
lemma prefixSum_zero {N : ℕ} (μ : Fin N → ℝ) : prefixSum μ 0 = 0 := by
  simp [prefixSum_def]

/-- For a nonnegative measure $\mu \ge 0$, every prefix sum $S_n$ is nonnegative. -/
theorem prefixSum_nonneg {N : ℕ} {μ : Fin N → ℝ} (hμ : ∀ i, 0 ≤ μ i) (n : ℕ) :
    0 ≤ prefixSum μ n :=
  Finset.sum_nonneg fun j _ ↦ hμ (Tuple.sort μ j)

/-- For $n < N$, extending the prefix from $n$ to $n + 1$ adds $m_{(n)}$ to the prefix sum. -/
theorem prefixSum_succ {N : ℕ} (μ : Fin N → ℝ) {n : ℕ} (hn : n < N) :
    prefixSum μ (n + 1) = prefixSum μ n + sortedMeasure μ ⟨n, hn⟩ := by
  rw [prefixSum_def, prefixIndices_succ hn, Finset.sum_insert (by simp), add_comm, ← prefixSum_def]

/-- For a nonnegative measure $\mu \ge 0$, the cumulative prefix sum $n \mapsto S_n$ is monotone.
-/
theorem prefixSum_mono {N : ℕ} {μ : Fin N → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    Monotone (prefixSum μ) := by
  intro m n hmn
  rw [prefixSum_def, prefixSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ by simp only [mem_prefixIndices] at hj ⊢; omega)
    (fun j _ _ ↦ hμ (Tuple.sort μ j))

/-- Positive scalar rescaling $\alpha \cdot \mu$ multiplies every cumulative prefix sum by $\alpha$.
-/
theorem prefixSum_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (n : ℕ) :
    prefixSum (α • μ) n = α * prefixSum μ n := by
  rw [prefixSum_def, prefixSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ sortedMeasure_smul_pos hα μ j

/-- The full prefix sum $S_N$ equals the total unsorted sum $\sum_{i \in \mathrm{Fin}\,N} \mu(i)$.
-/
theorem prefixSum_full {N : ℕ} (μ : Fin N → ℝ) :
    prefixSum μ N = ∑ i : Fin N, μ i := by
  rw [prefixSum_def, prefixIndices_self]
  exact Equiv.sum_comp (Tuple.sort μ) μ

/-- Normalized prefix weight $p_j^{(n)} = m_{(j)} / S_n$ for $j \in \mathrm{prefixIndices}\,N\,n$
when $S_n > 0$, and $0$ otherwise. -/
def prefixWeight {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) (j : Fin N) : ℝ :=
  if j ∈ prefixIndices N n ∧ 0 < prefixSum μ n then sortedMeasure μ j / prefixSum μ n else 0

/-- Definitional unfolding of `prefixWeight`. -/
lemma prefixWeight_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) (j : Fin N) :
    prefixWeight μ n j =
      if j ∈ prefixIndices N n ∧ 0 < prefixSum μ n then sortedMeasure μ j / prefixSum μ n
      else 0 := rfl

/-- On $\mathrm{prefixIndices}\,N\,n$ with $S_n > 0$, the prefix weight equals $m_{(j)} / S_n$. -/
theorem prefixWeight_of_mem_of_pos {N : ℕ} {μ : Fin N → ℝ} {n : ℕ} {j : Fin N}
    (hj : j ∈ prefixIndices N n) (hS : 0 < prefixSum μ n) :
    prefixWeight μ n j = sortedMeasure μ j / prefixSum μ n := by
  rw [prefixWeight_def, ite_eq_left ⟨hj, hS⟩]

/-- Outside $\mathrm{prefixIndices}\,N\,n$, the prefix weight vanishes. -/
theorem prefixWeight_of_notMem {N : ℕ} {μ : Fin N → ℝ} {n : ℕ} {j : Fin N}
    (hj : j ∉ prefixIndices N n) : prefixWeight μ n j = 0 := by
  rw [prefixWeight_def, ite_eq_right (fun h ↦ hj h.1)]

/-- For a nonnegative measure $\mu \ge 0$, every normalized prefix weight is nonnegative. -/
theorem prefixWeight_nonneg {N : ℕ} {μ : Fin N → ℝ} {n : ℕ} {j : Fin N}
    (hμ : ∀ i, 0 ≤ μ i) : 0 ≤ prefixWeight μ n j := by
  rw [prefixWeight_def]
  split_ifs with h
  · exact div_nonneg (hμ (Tuple.sort μ j)) h.2.le
  · exact le_rfl

/-- For a nonnegative measure $\mu \ge 0$, every normalized prefix weight is at most $1$. -/
theorem prefixWeight_le_one {N : ℕ} {μ : Fin N → ℝ} {n : ℕ} {j : Fin N}
    (hμ : ∀ i, 0 ≤ μ i) : prefixWeight μ n j ≤ 1 := by
  rw [prefixWeight_def]
  split_ifs with h
  · refine (div_le_one h.2).mpr ?_
    rw [prefixSum_def]
    exact Finset.single_le_sum (fun k _ ↦ hμ (Tuple.sort μ k)) h.1
  · exact zero_le_one

/-- Whenever $S_n > 0$, the normalized prefix weights sum to $1$ over
$\mathrm{prefixIndices}\,N\,n$. -/
theorem sum_prefixWeight_prefixIndices {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hS : 0 < prefixSum μ n) :
    ∑ j ∈ prefixIndices N n, prefixWeight μ n j = 1 := by
  calc ∑ j ∈ prefixIndices N n, prefixWeight μ n j
      = ∑ j ∈ prefixIndices N n, sortedMeasure μ j / prefixSum μ n :=
        Finset.sum_congr rfl fun j hj ↦ prefixWeight_of_mem_of_pos hj hS
    _ = prefixSum μ n / prefixSum μ n := by rw [← Finset.sum_div, ← prefixSum_def]
    _ = 1 := div_self hS.ne'

/-- Whenever $S_n > 0$, the normalized prefix weights sum to $1$ over all of $\mathrm{Fin}\,N$. -/
theorem sum_prefixWeight_univ {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hS : 0 < prefixSum μ n) :
    ∑ j : Fin N, prefixWeight μ n j = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (prefixIndices N n))
    (fun j _ hj ↦ prefixWeight_of_notMem hj)]
  exact sum_prefixWeight_prefixIndices hS

/-- Positive scalar rescaling $\alpha \cdot \mu$ leaves every normalized prefix weight invariant. -/
theorem prefixWeight_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (n : ℕ) (j : Fin N) :
    prefixWeight (α • μ) n j = prefixWeight μ n j := by
  simp only [prefixWeight_def, prefixSum_smul_pos hα, sortedMeasure_smul_pos hα,
    mul_pos_iff_of_pos_left hα]
  split_ifs with h
  · exact mul_div_mul_left _ _ hα.ne'
  · rfl

/-! ### Base-2 binary entropy and incremental nested entropy -/

/-- Binary Shannon entropy in bits: $h_2(q) = h_{\mathrm{nat}}(q) / \log 2$. -/
def binEntropyBits (q : ℝ) : ℝ :=
  Real.binEntropy q / Real.log 2

/-- Definitional unfolding of `binEntropyBits`. -/
lemma binEntropyBits_def (q : ℝ) :
    binEntropyBits q = Real.binEntropy q / Real.log 2 := rfl

/-- Base-$2$ binary entropy vanishes at $q = 0$. -/
@[simp, grind =]
lemma binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits_def]

/-- Base-$2$ binary entropy vanishes at $q = 1$. -/
@[simp, grind =]
lemma binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits_def]

/-- Base-$2$ binary entropy is symmetric under $q \mapsto 1 - q$. -/
@[simp]
lemma binEntropyBits_one_sub (q : ℝ) : binEntropyBits (1 - q) = binEntropyBits q := by
  simp [binEntropyBits_def]

/-- At $q = 1/2$, base-$2$ binary entropy equals $1$ bit. -/
theorem binEntropyBits_two_inv : binEntropyBits 2⁻¹ = 1 := by
  rw [binEntropyBits_def, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']

/-- For $0 < q < 1$, base-$2$ binary entropy $h_2(q)$ is strictly positive. -/
theorem binEntropyBits_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < binEntropyBits q :=
  div_pos (Real.binEntropy_pos hq₀ hq₁) (Real.log_pos (by norm_num))

/-- For $0 \le q \le 1$, base-$2$ binary entropy $h_2(q)$ is nonnegative. -/
theorem binEntropyBits_nonneg {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    0 ≤ binEntropyBits q :=
  div_nonneg (Real.binEntropy_nonneg hq₀ hq₁) (Real.log_pos (by norm_num)).le

/-- Explicit base-$2$ logarithm formula $h_2(q) = -q \log_2 q - (1 - q) \log_2 (1 - q)$. -/
theorem binEntropyBits_eq_neg_mul_logb_two (q : ℝ) :
    binEntropyBits q = -q * Real.logb 2 q - (1 - q) * Real.logb 2 (1 - q) := by
  rw [binEntropyBits_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog, Real.logb, Real.logb]
  ring

/-- Incremental nested Shannon entropy (in bits) of the $n$-th sorted prefix of $\mu$:
$E_n = -\sum_{j < n} p_j^{(n)} \log_2 p_j^{(n)}$ when $S_n \ne 0$, and $0$ when $S_n = 0$. -/
def nestedEntropy {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) : ℝ :=
  if prefixSum μ n = 0 then 0
  else -∑ j ∈ prefixIndices N n, prefixWeight μ n j * Real.logb 2 (prefixWeight μ n j)

/-- Definitional unfolding of `nestedEntropy`. -/
lemma nestedEntropy_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) :
    nestedEntropy μ n =
      if prefixSum μ n = 0 then 0
      else -∑ j ∈ prefixIndices N n, prefixWeight μ n j * Real.logb 2 (prefixWeight μ n j) := rfl

/-- When the cumulative prefix sum $S_n$ vanishes, the nested entropy $E_n$ is $0$. -/
theorem nestedEntropy_of_prefixSum_eq_zero {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hS : prefixSum μ n = 0) : nestedEntropy μ n = 0 := by
  rw [nestedEntropy_def, ite_eq_left hS]

/-- For a nonnegative measure $\mu \ge 0$, $E_n$ equals
$\bigl(\sum_{j < n} -p_j^{(n)} \log p_j^{(n)}\bigr) / \log 2$. -/
theorem nestedEntropy_eq_sum_negMulLog_div_log_two {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) :
    nestedEntropy μ n =
      (∑ j ∈ prefixIndices N n, Real.negMulLog (prefixWeight μ n j)) / Real.log 2 := by
  rcases (prefixSum_nonneg hμ n).eq_or_lt with hS0 | hSpos
  · rw [nestedEntropy_of_prefixSum_eq_zero hS0.symm]
    have hw0 : ∀ j, prefixWeight μ n j = 0 := fun j ↦ by
      rw [prefixWeight_def, ite_eq_right (fun h ↦ by linarith [h.2])]
    simp [hw0]
  · rw [nestedEntropy_def, ite_eq_right hSpos.ne', ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.logb, Real.negMulLog]
    ring

/-- The empty $0$-th prefix has zero nested entropy $E_0 = 0$. -/
@[simp]
lemma nestedEntropy_zero {N : ℕ} (μ : Fin N → ℝ) : nestedEntropy μ 0 = 0 := by
  simp [nestedEntropy_def]

/-- For a nonnegative measure $\mu \ge 0$, the first prefix has zero nested entropy $E_1 = 0$. -/
theorem nestedEntropy_one {N : ℕ} (μ : Fin N → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    nestedEntropy μ 1 = 0 := by
  rcases (prefixSum_nonneg hμ 1).eq_or_lt with hS0 | hSpos
  · exact nestedEntropy_of_prefixSum_eq_zero hS0.symm
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [prefixSum_def, prefixIndices_def] at hSpos
    · have hind : prefixIndices N 1 = {⟨0, hN⟩} := by
        simpa using prefixIndices_succ (n := 0) hN
      have hw1 : prefixWeight μ 1 ⟨0, hN⟩ = 1 := by
        have hsum := sum_prefixWeight_prefixIndices hSpos
        rwa [hind, Finset.sum_singleton] at hsum
      rw [nestedEntropy_def, ite_eq_right hSpos.ne', hind, Finset.sum_singleton, hw1,
        Real.logb_one, mul_zero, neg_zero]

/-- For a nonnegative measure $\mu \ge 0$, every nested entropy value $E_n$ is nonnegative. -/
theorem nestedEntropy_nonneg {N : ℕ} {μ : Fin N → ℝ} {n : ℕ} (hμ : ∀ i, 0 ≤ μ i) :
    0 ≤ nestedEntropy μ n := by
  rw [nestedEntropy_eq_sum_negMulLog_div_log_two hμ]
  exact div_nonneg
    (Finset.sum_nonneg fun j _ ↦
      Real.negMulLog_nonneg (prefixWeight_nonneg hμ) (prefixWeight_le_one hμ))
    (Real.log_pos (by norm_num)).le

private def prefixPMF {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hS : 0 < prefixSum μ n) : PMF ↥(prefixIndices N n) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (prefixWeight μ n j.1)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ prefixWeight_nonneg hμ),
      Finset.sum_coe_sort (prefixIndices N n) (prefixWeight μ n),
      sum_prefixWeight_prefixIndices hS, ENNReal.ofReal_one])

private lemma prefixPMF_apply_toReal {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hS : 0 < prefixSum μ n) (j : ↥(prefixIndices N n)) :
    (prefixPMF hμ hS j).toReal = prefixWeight μ n j.1 := by
  simp [prefixPMF, ENNReal.toReal_ofReal (prefixWeight_nonneg hμ)]

private lemma nestedEntropy_eq_pmfShannonEntropyReal_div_log_two {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hS : 0 < prefixSum μ n) :
    nestedEntropy μ n = pmfShannonEntropyReal (prefixPMF hμ hS) / Real.log 2 := by
  rw [nestedEntropy_eq_sum_negMulLog_div_log_two hμ, pmfShannonEntropyReal_def]
  congr 1
  rw [← Finset.sum_coe_sort (prefixIndices N n) (fun j ↦ Real.negMulLog (prefixWeight μ n j))]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [prefixPMF_apply_toReal]

/-- For a nonnegative measure $\mu \ge 0$ and $n \le N$, the nested entropy satisfies
$E_n \le \log_2 n$. -/
theorem nestedEntropy_le_logb_two {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) :
    nestedEntropy μ n ≤ Real.logb 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp
  · rcases (prefixSum_nonneg hμ n).eq_or_lt with hS0 | hSpos
    · rw [nestedEntropy_of_prefixSum_eq_zero hS0.symm]
      exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hn1)
    · rw [nestedEntropy_eq_pmfShannonEntropyReal_div_log_two hμ hSpos, Real.logb]
      refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
      have hcard : Fintype.card ↥(prefixIndices N n) = n := by
        rw [Fintype.card_coe, card_prefixIndices_of_le hn]
      have hle := pmfShannonEntropyReal_le_log_card (prefixPMF hμ hSpos)
      rwa [hcard] at hle

/-- For a nonnegative measure $\mu \ge 0$ and $1 \le n \le N$ with $S_n > 0$, $E_n = \log_2 n$ if
and only if the first $n$ sorted values are all equal to $S_n / n$. -/
theorem nestedEntropy_eq_logb_two_iff {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hS : 0 < prefixSum μ n) :
    nestedEntropy μ n = Real.logb 2 n ↔
      ∀ j ∈ prefixIndices N n, sortedMeasure μ j = prefixSum μ n / n := by
  have hcard : Fintype.card ↥(prefixIndices N n) = n := by
    rw [Fintype.card_coe, card_prefixIndices_of_le hnN]
  have hne : Nonempty ↥(prefixIndices N n) :=
    Fintype.card_pos_iff.mp (by omega)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hpmf_iff := pmfShannonEntropyReal_eq_log_card_iff (prefixPMF hμ hS)
  rw [hcard] at hpmf_iff
  rw [nestedEntropy_eq_pmfShannonEntropyReal_div_log_two hμ hS, Real.logb,
    div_left_inj₀ hlog2, hpmf_iff, PMF.ext_iff]
  refine ⟨fun hunif j hj ↦ ?_, fun heq ⟨j, hj⟩ ↦ ?_⟩
  · have h := congrArg ENNReal.toReal (hunif ⟨j, hj⟩)
    rw [prefixPMF_apply_toReal, PMF.uniformFintype_apply, hcard, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, prefixWeight_of_mem_of_pos hj hS] at h
    rw [div_eq_iff hS.ne'] at h
    rw [h, inv_mul_eq_div]
  · simp only [prefixPMF, PMF.ofFintype_apply, PMF.uniformFintype_apply, hcard]
    rw [prefixWeight_of_mem_of_pos hj hS, heq j hj, div_div, mul_comm (n : ℝ),
      ← div_div, div_self hS.ne', one_div, ENNReal.ofReal_inv_of_pos hn_pos,
      ENNReal.ofReal_natCast]

/-- For a nonnegative measure $\mu \ge 0$ with $S_n > 0$, the nested entropy $E_n$ vanishes if and
only if a single index in $\mathrm{prefixIndices}\,N\,n$ carries the entire prefix mass $S_n$. -/
theorem nestedEntropy_eq_zero_iff {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hS : 0 < prefixSum μ n) :
    nestedEntropy μ n = 0 ↔ ∃ j ∈ prefixIndices N n, sortedMeasure μ j = prefixSum μ n := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [nestedEntropy_eq_pmfShannonEntropyReal_div_log_two hμ hS, div_eq_zero_iff,
    or_iff_left hlog2, pmfShannonEntropyReal_eq_zero_iff]
  refine ⟨fun ⟨⟨j, hj⟩, hpure⟩ ↦ ⟨j, hj, ?_⟩, fun ⟨j, hj, hfull⟩ ↦ ⟨⟨j, hj⟩, ?_⟩⟩
  · have h := congrArg (fun p : PMF ↥(prefixIndices N n) ↦ (p ⟨j, hj⟩).toReal) hpure
    simp only [prefixPMF_apply_toReal, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one] at h
    rwa [prefixWeight_of_mem_of_pos hj hS, div_eq_one_iff_eq hS.ne'] at h
  · ext ⟨k, hk⟩
    by_cases hkj : k = j
    · subst hkj
      simp [prefixPMF, prefixWeight_of_mem_of_pos hj hS, hfull, div_self hS.ne']
    · have hsum := sum_prefixWeight_prefixIndices hS
      rw [← Finset.insert_erase hj, Finset.sum_insert (Finset.notMem_erase j _),
        prefixWeight_of_mem_of_pos hj hS, hfull, div_self hS.ne'] at hsum
      have hrest : ∑ i ∈ (prefixIndices N n).erase j, prefixWeight μ n i = 0 := by linarith
      have hk0 : prefixWeight μ n k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ prefixWeight_nonneg hμ)).mp hrest k
          (Finset.mem_erase.mpr ⟨hkj, hk⟩)
      have hne_sub : (⟨k, hk⟩ : ↥(prefixIndices N n)) ≠ ⟨j, hj⟩ := fun heq ↦
        hkj (congrArg Subtype.val heq)
      simp [prefixPMF, hk0, PMF.pure_apply, hne_sub]

/-- Positive scalar rescaling $\alpha \cdot \mu$ leaves the nested entropy profile unchanged. -/
theorem nestedEntropy_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (n : ℕ) :
    nestedEntropy (α • μ) n = nestedEntropy μ n := by
  simp only [nestedEntropy_def, prefixSum_smul_pos hα, mul_eq_zero, hα.ne', false_or,
    prefixWeight_smul_pos hα]

/-- Local nested-entropy increment $\Delta_n = E_n - E_{n-1}$. -/
def entropyIncrement {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) : ℝ :=
  nestedEntropy μ n - nestedEntropy μ (n - 1)

/-- Definitional unfolding of `entropyIncrement`. -/
lemma entropyIncrement_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) :
    entropyIncrement μ n = nestedEntropy μ n - nestedEntropy μ (n - 1) := rfl

/-- Positive scalar rescaling $\alpha \cdot \mu$ leaves every local entropy increment $\Delta_n$
unchanged. -/
theorem entropyIncrement_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (n : ℕ) :
    entropyIncrement (α • μ) n = entropyIncrement μ n := by
  rw [entropyIncrement_def, entropyIncrement_def, nestedEntropy_smul_pos hα,
    nestedEntropy_smul_pos hα]

/-- Normalized mass fraction $q_n = m_{(n-1)} / S_n$ carried by the $n$-th admitted sorted element
(at zero-based index $n - 1$) when $1 \le n \le N$ and $S_n > 0$, and $0$ otherwise. -/
def incomingMassFrac {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) : ℝ :=
  if h : 1 ≤ n ∧ n ≤ N ∧ 0 < prefixSum μ n then
    sortedMeasure μ ⟨n - 1, by omega⟩ / prefixSum μ n
  else 0

/-- Definitional unfolding of `incomingMassFrac`. -/
lemma incomingMassFrac_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) :
    incomingMassFrac μ n =
      if h : 1 ≤ n ∧ n ≤ N ∧ 0 < prefixSum μ n then
        sortedMeasure μ ⟨n - 1, by omega⟩ / prefixSum μ n
      else 0 := rfl

/-- When $1 \le n \le N$ and $S_n > 0$, $\mathrm{incomingMassFrac}\,\mu\,n = m_{(n-1)} / S_n$. -/
theorem incomingMassFrac_of_pos {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (hS : 0 < prefixSum μ n) :
    incomingMassFrac μ n = sortedMeasure μ ⟨n - 1, by omega⟩ / prefixSum μ n := by
  rw [incomingMassFrac_def, dite_eq_left ⟨hn1, hnN, hS⟩]

/-! ### Enlarged prefixes, one-step entropy recurrence, and zero-entropy boundary behavior -/

/-- Enlarged $(n + 1)$-tuple obtained by appending an arbitrary scalar $c \in \mathbb{R}$ to the
first $n$ stably sorted values of $\mu$, without imposing $c \ge m_{(n-1)}$. -/
def appendPrefix {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) (hn : n ≤ N) (c : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun j : Fin n ↦ sortedMeasure μ ⟨j.val, by omega⟩) c

/-- Definitional unfolding of `appendPrefix`. -/
lemma appendPrefix_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) (hn : n ≤ N) (c : ℝ) :
    appendPrefix μ n hn c = Fin.snoc (fun j : Fin n ↦ sortedMeasure μ ⟨j.val, by omega⟩) c := rfl

/-- When $\mu \ge 0$ and $c \ge 0$, every entry of $\mathrm{appendPrefix}\,\mu\,n\,hn\,c$ is
nonnegative. -/
theorem appendPrefix_nonneg {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) {c : ℝ} (hc : 0 ≤ c) (i : Fin (n + 1)) :
    0 ≤ appendPrefix μ n hn c i := by
  rw [appendPrefix_def]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using hc
  · simpa [sortedMeasure_def] using hμ (Tuple.sort μ ⟨j.val, by omega⟩)

private lemma sum_fin_sortedMeasure_eq {N : ℕ} {n : ℕ} (hn : n ≤ N) (f : Fin N → ℝ) :
    (∑ j : Fin n, f ⟨j.val, by omega⟩) = ∑ k ∈ prefixIndices N n, f k := by
  refine Finset.sum_nbij (fun j : Fin n ↦ (⟨j.val, by omega⟩ : Fin N)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j _
    exact mem_prefixIndices.mpr j.isLt
  · intro i _ j _ hij
    exact Fin.ext (Fin.mk.inj hij)
  · intro k hk
    exact ⟨⟨k.val, mem_prefixIndices.mp hk⟩, Finset.mem_univ _, rfl⟩

/-- The full cumulative sum of $\mathrm{appendPrefix}\,\mu\,n\,hn\,c$ equals $S_n + c$. -/
theorem prefixSum_appendPrefix_full {N : ℕ} (μ : Fin N → ℝ) {n : ℕ} (hn : n ≤ N) (c : ℝ) :
    prefixSum (appendPrefix μ n hn c) (n + 1) = prefixSum μ n + c := by
  rw [prefixSum_full, appendPrefix_def, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [sum_fin_sortedMeasure_eq hn (sortedMeasure μ), ← prefixSum_def]

/-- **One-step grouping recurrence for an unordered incoming value**: appending $c \ge 0$ with
$S_n + c > 0$ to the $n$-th sorted prefix yields nested entropy
$(1 - q) E_n + h_2(q)$ where $q = c / (S_n + c)$. -/
theorem nestedEntropy_appendPrefix_eq_recurrence {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) {c : ℝ} (hc : 0 ≤ c) (hSc : 0 < prefixSum μ n + c) :
    nestedEntropy (appendPrefix μ n hn c) (n + 1) =
      (1 - c / (prefixSum μ n + c)) * nestedEntropy μ n +
        binEntropyBits (c / (prefixSum μ n + c)) := by
  set ν := appendPrefix μ n hn c
  set S := prefixSum μ n
  set S' := S + c
  set q := c / S'
  have hS'_eq : prefixSum ν (n + 1) = S' := prefixSum_appendPrefix_full μ hn c
  have hS'_pos : 0 < prefixSum ν (n + 1) := hS'_eq ▸ hSc
  rw [nestedEntropy_eq_sum_negMulLog_div_log_two (appendPrefix_nonneg hμ hn hc),
    prefixIndices_self]
  have hsum_ν : (∑ k : Fin (n + 1), Real.negMulLog (prefixWeight ν (n + 1) k)) =
      (∑ j ∈ prefixIndices N n, Real.negMulLog (sortedMeasure μ j / S')) +
        Real.negMulLog q := by
    have h1 : (∑ k : Fin (n + 1), Real.negMulLog (prefixWeight ν (n + 1) k)) =
        ∑ k : Fin (n + 1), Real.negMulLog (ν (Tuple.sort ν k) / S') :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [prefixWeight_of_mem_of_pos (by simp) hS'_pos, sortedMeasure_def, hS'_eq]
    rw [h1, Equiv.sum_comp (Tuple.sort ν) (fun i ↦ Real.negMulLog (ν i / S'))]
    dsimp only [ν]
    rw [appendPrefix_def, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [sum_fin_sortedMeasure_eq hn (fun k ↦ Real.negMulLog (sortedMeasure μ k / S'))]
  rw [hsum_ν]
  rcases (prefixSum_nonneg hμ n).eq_or_lt with hS0 | hSpos
  · have hS_zero : S = 0 := hS0.symm
    have hc_pos : 0 < c := by linarith
    have hq1 : q = 1 := by
      dsimp only [q, S']
      rw [hS_zero, zero_add, div_self hc_pos.ne']
    have hzero_j : ∀ j ∈ prefixIndices N n, sortedMeasure μ j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hμ (Tuple.sort μ j))).mp hS0.symm
    have hsum0 : ∑ j ∈ prefixIndices N n, Real.negMulLog (sortedMeasure μ j / S') = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hzero_j j hj]
    rw [hsum0, hq1, Real.negMulLog_one, add_zero, zero_div, sub_self, zero_mul, binEntropyBits_one,
      add_zero]
  · have h1q : 1 - q = S / S' := by
      dsimp only [q, S']
      rw [one_sub_div hSc.ne', add_sub_cancel_right]
    have hscale : ∀ j ∈ prefixIndices N n,
        Real.negMulLog (sortedMeasure μ j / S') =
          prefixWeight μ n j * Real.negMulLog (1 - q) +
            (1 - q) * Real.negMulLog (prefixWeight μ n j) := fun j hj ↦ by
      have hmul : sortedMeasure μ j / S' = (1 - q) * prefixWeight μ n j := by
        rw [h1q, prefixWeight_of_mem_of_pos hj hSpos]
        dsimp only [S]
        rw [div_mul_div_comm, mul_comm (prefixSum μ n), mul_div_mul_right _ _ hSpos.ne']
      rw [hmul, Real.negMulLog_mul]
    rw [Finset.sum_congr rfl hscale, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_prefixWeight_prefixIndices hSpos, one_mul, ← Finset.mul_sum,
      nestedEntropy_eq_sum_negMulLog_div_log_two hμ, binEntropyBits_def,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    ring

/-- Appending the actual next sorted measure value $m_{(n)}$ produces the $(n + 1)$-st nested
entropy $E_{n+1}$. -/
theorem nestedEntropy_appendPrefix_sortedMeasure {N : ℕ} (μ : Fin N → ℝ) {n : ℕ} (hn : n < N) :
    nestedEntropy (appendPrefix μ n hn.le (sortedMeasure μ ⟨n, hn⟩)) (n + 1) =
      nestedEntropy μ (n + 1) := by
  set ν := appendPrefix μ n hn.le (sortedMeasure μ ⟨n, hn⟩)
  have hν_eq : ∀ i : Fin (n + 1), ν i = sortedMeasure μ ⟨i.val, by omega⟩ := fun i ↦ by
    dsimp only [ν]
    rw [appendPrefix_def]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp
  have hν_mono : Monotone ν := fun i j hij ↦ by
    rw [hν_eq i, hν_eq j]
    exact monotone_sortedMeasure μ (Fin.mk_le_mk.mpr hij)
  have hsort_ν : sortedMeasure ν = ν := sortedMeasure_eq_self_of_monotone hν_mono
  have hS_eq : prefixSum ν (n + 1) = prefixSum μ (n + 1) := by
    rw [prefixSum_appendPrefix_full, prefixSum_succ μ hn]
  rw [nestedEntropy_def, nestedEntropy_def, hS_eq]
  split_ifs with hS0
  · rfl
  · congr 1
    have hn1_le : n + 1 ≤ N := by omega
    rw [prefixIndices_self,
      ← sum_fin_sortedMeasure_eq hn1_le
        (fun k ↦ prefixWeight μ (n + 1) k * Real.logb 2 (prefixWeight μ (n + 1) k))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw_eq : prefixWeight ν (n + 1) i = prefixWeight μ (n + 1) ⟨i.val, by omega⟩ := by
      rw [prefixWeight_def, prefixWeight_def, hS_eq, hsort_ν, hν_eq i]
      simp [i.isLt]
    rw [hw_eq]

/-- **One-step nested entropy recurrence**: for $\mu \ge 0$ and $2 \le n \le N$ with $S_n > 0$,
$E_n = (1 - q_n) E_{n-1} + h_2(q_n)$ where $q_n = m_{(n-1)} / S_n$. -/
theorem nestedEntropy_eq_recurrence {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn2 : 2 ≤ n) (hnN : n ≤ N) (hS : 0 < prefixSum μ n) :
    nestedEntropy μ n =
      (1 - incomingMassFrac μ n) * nestedEntropy μ (n - 1) +
        binEntropyBits (incomingMassFrac μ n) := by
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn2
  have hn_lt : n - 1 < N := by omega
  have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn1
  have hS_split : prefixSum μ (n - 1) + sortedMeasure μ ⟨n - 1, hn_lt⟩ = prefixSum μ n := by
    have h := prefixSum_succ μ hn_lt
    rwa [hsucc, eq_comm] at h
  have hSc : 0 < prefixSum μ (n - 1) + sortedMeasure μ ⟨n - 1, hn_lt⟩ := hS_split ▸ hS
  have hc : 0 ≤ sortedMeasure μ ⟨n - 1, hn_lt⟩ := hμ (Tuple.sort μ ⟨n - 1, hn_lt⟩)
  have hrec := nestedEntropy_appendPrefix_eq_recurrence hμ hn_lt.le hc hSc
  rw [nestedEntropy_appendPrefix_sortedMeasure μ hn_lt, hsucc, hS_split,
    ← incomingMassFrac_of_pos hn1 hnN hS] at hrec
  exact hrec

/-- **One-step entropy-increment recurrence**: for $\mu \ge 0$ and $2 \le n \le N$ with $S_n > 0$,
$\Delta_n = h_2(q_n) - q_n E_{n-1}$. -/
theorem entropyIncrement_eq_recurrence {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn2 : 2 ≤ n) (hnN : n ≤ N) (hS : 0 < prefixSum μ n) :
    entropyIncrement μ n =
      binEntropyBits (incomingMassFrac μ n) - incomingMassFrac μ n * nestedEntropy μ (n - 1) := by
  rw [entropyIncrement_def, nestedEntropy_eq_recurrence hμ hn2 hnN hS]
  ring

/-- When a positive sorted prefix has zero entropy ($S_{n-1} > 0$ and $E_{n-1} = 0$) for
$2 \le n \le N$, admitting the next sorted value produces strictly positive entropy $E_n > 0$. -/
theorem nestedEntropy_pos_of_nestedEntropy_pred_eq_zero {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn2 : 2 ≤ n) (hnN : n ≤ N)
    (hSprev : 0 < prefixSum μ (n - 1)) (hE0 : nestedEntropy μ (n - 1) = 0) :
    0 < nestedEntropy μ n := by
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn2
  have hn_lt : n - 1 < N := by omega
  have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn1
  have hm_pos : 0 < sortedMeasure μ ⟨n - 1, hn_lt⟩ := by
    by_contra hm_le
    push Not at hm_le
    have hall0 : ∀ j ∈ prefixIndices N (n - 1), sortedMeasure μ j = 0 := fun j hj ↦ by
      have hj_le : j ≤ ⟨n - 1, hn_lt⟩ := Fin.mk_le_mk.mpr (mem_prefixIndices.mp hj).le
      exact le_antisymm ((monotone_sortedMeasure μ hj_le).trans hm_le) (hμ (Tuple.sort μ j))
    have hS0 : prefixSum μ (n - 1) = 0 := Finset.sum_eq_zero hall0
    linarith
  have hS_eq : prefixSum μ n = prefixSum μ (n - 1) + sortedMeasure μ ⟨n - 1, hn_lt⟩ := by
    simpa [hsucc] using prefixSum_succ μ hn_lt
  have hS_pos : 0 < prefixSum μ n := by linarith
  have hq_pos : 0 < incomingMassFrac μ n := by
    rw [incomingMassFrac_of_pos hn1 hnN hS_pos]
    exact div_pos hm_pos hS_pos
  have hq_lt : incomingMassFrac μ n < 1 := by
    rw [incomingMassFrac_of_pos hn1 hnN hS_pos, div_lt_one hS_pos]
    linarith
  rw [nestedEntropy_eq_recurrence hμ hn2 hnN hS_pos, hE0, mul_zero, zero_add]
  exact binEntropyBits_pos hq_pos hq_lt

/-- When a positive sorted prefix has zero entropy ($S_{n-1} > 0$ and $E_{n-1} = 0$) for
$2 \le n \le N$, the local entropy increment $\Delta_n = E_n - E_{n-1}$ is strictly positive. -/
theorem entropyIncrement_pos_of_nestedEntropy_pred_eq_zero {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn2 : 2 ≤ n) (hnN : n ≤ N)
    (hSprev : 0 < prefixSum μ (n - 1)) (hE0 : nestedEntropy μ (n - 1) = 0) :
    0 < entropyIncrement μ n := by
  rw [entropyIncrement_def, hE0, sub_zero]
  exact nestedEntropy_pos_of_nestedEntropy_pred_eq_zero hμ hn2 hnN hSprev hE0

/-- An entropy decline cannot occur from a zero-entropy prefix: whenever $\mu \ge 0$,
$2 \le n \le N$, and $E_{n-1} = 0$, one has $\Delta_n \ge 0$. -/
theorem entropyIncrement_nonneg_of_nestedEntropy_pred_eq_zero {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn2 : 2 ≤ n) (hnN : n ≤ N) (hE0 : nestedEntropy μ (n - 1) = 0) :
    0 ≤ entropyIncrement μ n := by
  rcases (prefixSum_nonneg hμ (n - 1)).eq_or_lt with hS0 | hSprev
  · rw [entropyIncrement_def, hE0, sub_zero]
    exact nestedEntropy_nonneg hμ
  · exact (entropyIncrement_pos_of_nestedEntropy_pred_eq_zero hμ hn2 hnN hSprev hE0).le

/-! ### The entropy-effective state and measure-weighted geometric representation -/

/-- Entropy-effective size $N_{\mathrm{eff}} = 2^{E_n}$ of the $n$-th ordered prefix of $\mu$. -/
def entropyEffectiveSize {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ nestedEntropy μ n

/-- Definitional unfolding of `entropyEffectiveSize`. -/
lemma entropyEffectiveSize_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) :
    entropyEffectiveSize μ n = (2 : ℝ) ^ nestedEntropy μ n := rfl

/-- Entropy-effective scale $a_{\mathrm{eff}} = S_n / N_{\mathrm{eff}}$ of the $n$-th ordered
prefix of $\mu$. -/
def entropyEffectiveScale {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) : ℝ :=
  prefixSum μ n / entropyEffectiveSize μ n

/-- Definitional unfolding of `entropyEffectiveScale`. -/
lemma entropyEffectiveScale_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) :
    entropyEffectiveScale μ n = prefixSum μ n / entropyEffectiveSize μ n := rfl

/-- Entropy deficit $\delta_n = \log_2 n - E_n$ between raw prefix size and nested entropy. -/
def entropyDeficit {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) : ℝ :=
  Real.logb 2 n - nestedEntropy μ n

/-- Definitional unfolding of `entropyDeficit`. -/
lemma entropyDeficit_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) :
    entropyDeficit μ n = Real.logb 2 n - nestedEntropy μ n := rfl

/-- Arithmetic mean $\overline{m}_n = S_n / n$ of the first $n$ sorted measure values. -/
def prefixArithmeticMean {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) : ℝ :=
  prefixSum μ n / n

/-- Definitional unfolding of `prefixArithmeticMean`. -/
lemma prefixArithmeticMean_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) :
    prefixArithmeticMean μ n = prefixSum μ n / n := rfl

/-- Positive support $J_n = \{j \in \mathrm{prefixIndices}\,N\,n \mid m_{(j)} > 0\}$ of the $n$-th
sorted prefix. -/
def prefixPosSupport {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) : Finset (Fin N) :=
  (prefixIndices N n).filter (fun j ↦ 0 < sortedMeasure μ j)

/-- Definitional unfolding of `prefixPosSupport`. -/
lemma prefixPosSupport_def {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) :
    prefixPosSupport μ n = (prefixIndices N n).filter (fun j ↦ 0 < sortedMeasure μ j) := rfl

/-- Membership in `prefixPosSupport μ n` holds iff $j < n$ and $m_{(j)} > 0$. -/
@[simp, grind =]
lemma mem_prefixPosSupport {N : ℕ} {μ : Fin N → ℝ} {n : ℕ} {j : Fin N} :
    j ∈ prefixPosSupport μ n ↔ j ∈ prefixIndices N n ∧ 0 < sortedMeasure μ j := by
  simp [prefixPosSupport_def]

/-- The entropy-effective size $N_{\mathrm{eff}} = 2^{E_n}$ is strictly positive. -/
theorem entropyEffectiveSize_pos {N : ℕ} (μ : Fin N → ℝ) (n : ℕ) :
    0 < entropyEffectiveSize μ n :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- For a nonnegative measure $\mu \ge 0$, the entropy-effective size satisfies
$1 \le N_{\mathrm{eff}}$. -/
theorem one_le_entropyEffectiveSize {N : ℕ} {μ : Fin N → ℝ} {n : ℕ} (hμ : ∀ i, 0 ≤ μ i) :
    1 ≤ entropyEffectiveSize μ n := by
  rw [entropyEffectiveSize_def]
  exact Real.one_le_rpow (by norm_num) (nestedEntropy_nonneg hμ)

/-- For a nonnegative measure $\mu \ge 0$ and $1 \le n \le N$, the entropy-effective size satisfies
$N_{\mathrm{eff}} \le n$. -/
theorem entropyEffectiveSize_le {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    entropyEffectiveSize μ n ≤ n := by
  rw [entropyEffectiveSize_def]
  calc (2 : ℝ) ^ nestedEntropy μ n
      ≤ (2 : ℝ) ^ Real.logb 2 n :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (nestedEntropy_le_logb_two hμ hnN)
    _ = n := Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hn1)

/-- For a nonnegative measure $\mu \ge 0$ and $1 \le n \le N$ with $S_n > 0$,
$N_{\mathrm{eff}} = n$ if and only if the first $n$ sorted measure values are all equal to
$S_n / n$. -/
theorem entropyEffectiveSize_eq_natCast_iff {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hS : 0 < prefixSum μ n) :
    entropyEffectiveSize μ n = n ↔
      ∀ j ∈ prefixIndices N n, sortedMeasure μ j = prefixSum μ n / n := by
  have hiff : entropyEffectiveSize μ n = (n : ℝ) ↔ nestedEntropy μ n = Real.logb 2 n := by
    rw [entropyEffectiveSize_def,
      ← Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (Nat.cast_pos.mpr hn1), eq_comm]
  exact hiff.trans (nestedEntropy_eq_logb_two_iff hμ hn1 hnN hS)

/-- Whenever $S_n > 0$, the entropy-effective scale $a_{\mathrm{eff}} = S_n / N_{\mathrm{eff}}$ is
strictly positive. -/
theorem entropyEffectiveScale_pos {N : ℕ} {μ : Fin N → ℝ} {n : ℕ} (hS : 0 < prefixSum μ n) :
    0 < entropyEffectiveScale μ n :=
  div_pos hS (entropyEffectiveSize_pos μ n)

/-- For a nonnegative measure $\mu \ge 0$ and $n \le N$, the entropy deficit $\delta_n =
\log_2 n - E_n$ is nonnegative. -/
theorem entropyDeficit_nonneg {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hn : n ≤ N) :
    0 ≤ entropyDeficit μ n :=
  sub_nonneg.mpr (nestedEntropy_le_logb_two hμ hn)

/-- For $n \ge 1$, the ratio $n / N_{\mathrm{eff}}$ between raw and effective prefix size equals
$2^{\delta_n}$. -/
theorem div_entropyEffectiveSize_eq_rpow_entropyDeficit {N : ℕ} (μ : Fin N → ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    (n : ℝ) / entropyEffectiveSize μ n = (2 : ℝ) ^ entropyDeficit μ n := by
  rw [entropyEffectiveSize_def, entropyDeficit_def, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hn)]

/-- Positive scalar rescaling $\alpha \cdot \mu$ leaves the entropy-effective size unchanged. -/
theorem entropyEffectiveSize_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (n : ℕ) :
    entropyEffectiveSize (α • μ) n = entropyEffectiveSize μ n := by
  rw [entropyEffectiveSize_def, entropyEffectiveSize_def, nestedEntropy_smul_pos hα]

/-- Positive scalar rescaling $\alpha \cdot \mu$ multiplies the entropy-effective scale by
$\alpha$. -/
theorem entropyEffectiveScale_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (n : ℕ) :
    entropyEffectiveScale (α • μ) n = α * entropyEffectiveScale μ n := by
  rw [entropyEffectiveScale_def, entropyEffectiveScale_def, prefixSum_smul_pos hα,
    entropyEffectiveSize_smul_pos hα, mul_div_assoc]

/-- **Measure-weighted geometric representation of the entropy-effective scale**: for $\mu \ge 0$
with $S_n > 0$, $a_{\mathrm{eff}} = \prod_{j \in J_n} m_{(j)}^{p_j^{(n)}}$ over the positive
support $J_n$ of the prefix. -/
theorem entropyEffectiveScale_eq_prod_rpow {N : ℕ} {μ : Fin N → ℝ} {n : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hS : 0 < prefixSum μ n) :
    entropyEffectiveScale μ n =
      ∏ j ∈ prefixPosSupport μ n, sortedMeasure μ j ^ prefixWeight μ n j := by
  set S := prefixSum μ n
  set J := prefixPosSupport μ n
  have hprod_pos : 0 < ∏ j ∈ J, sortedMeasure μ j ^ prefixWeight μ n j :=
    Finset.prod_pos fun j hj ↦ Real.rpow_pos_of_pos (mem_prefixPosSupport.mp hj).2 _
  refine Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2)
    (entropyEffectiveScale_pos hS) hprod_pos ?_
  have hw_zero : ∀ j ∈ prefixIndices N n, j ∉ J → prefixWeight μ n j = 0 := fun j hj hjJ ↦ by
    have hm_le : sortedMeasure μ j ≤ 0 := by
      by_contra hm_pos
      push Not at hm_pos
      exact hjJ (mem_prefixPosSupport.mpr ⟨hj, hm_pos⟩)
    have hm0 : sortedMeasure μ j = 0 := le_antisymm hm_le (hμ (Tuple.sort μ j))
    rw [prefixWeight_of_mem_of_pos hj hS, hm0, zero_div]
  have hJ_sub : J ⊆ prefixIndices N n := fun j hj ↦ (mem_prefixPosSupport.mp hj).1
  have hsum_w : ∑ j ∈ J, prefixWeight μ n j = 1 := by
    rw [Finset.sum_subset hJ_sub (fun j hj hjJ ↦ hw_zero j hj hjJ)]
    exact sum_prefixWeight_prefixIndices hS
  have hE : nestedEntropy μ n =
      -∑ j ∈ J, prefixWeight μ n j * Real.logb 2 (sortedMeasure μ j / S) := by
    rw [nestedEntropy_def, ite_eq_right hS.ne']
    congr 1
    rw [← Finset.sum_subset hJ_sub (fun j hj hjJ ↦ by rw [hw_zero j hj hjJ, zero_mul])]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [prefixWeight_of_mem_of_pos (mem_prefixPosSupport.mp hj).1 hS]
  have hlog_lhs : Real.logb 2 (entropyEffectiveScale μ n) =
      ∑ j ∈ J, prefixWeight μ n j * Real.logb 2 (sortedMeasure μ j) := by
    rw [entropyEffectiveScale_def, Real.logb_div hS.ne' (entropyEffectiveSize_pos μ n).ne',
      entropyEffectiveSize_def, Real.logb_rpow (by norm_num) (by norm_num), hE, sub_neg_eq_add]
    have hsplit : ∑ j ∈ J, prefixWeight μ n j * Real.logb 2 (sortedMeasure μ j / S) =
        (∑ j ∈ J, prefixWeight μ n j * Real.logb 2 (sortedMeasure μ j)) -
          (∑ j ∈ J, prefixWeight μ n j) * Real.logb 2 S := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Real.logb_div (mem_prefixPosSupport.mp hj).2.ne' hS.ne']
      ring
    rw [hsplit, hsum_w, one_mul]
    ring
  have hlog_rhs : Real.logb 2 (∏ j ∈ J, sortedMeasure μ j ^ prefixWeight μ n j) =
      ∑ j ∈ J, prefixWeight μ n j * Real.logb 2 (sortedMeasure μ j) := by
    rw [Real.logb_prod J _ (fun j hj ↦ (Real.rpow_pos_of_pos (mem_prefixPosSupport.mp hj).2 _).ne')]
    exact Finset.sum_congr rfl fun j hj ↦
      Real.logb_rpow_eq_mul_logb_of_pos (mem_prefixPosSupport.mp hj).2
  exact hlog_lhs.trans hlog_rhs.symm

end InformationTheory

end
