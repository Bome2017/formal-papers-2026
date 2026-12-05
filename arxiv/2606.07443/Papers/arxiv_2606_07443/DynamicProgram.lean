module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Ghazi, Jawad Nasser, Flavio Calmon,
   and Ibrahim Issa, "Sort, Partition, Randomize: Optimal Binary Hypothesis Testing under Local
   Differential Privacy", arXiv:2606.07443 (v1), https://arxiv.org/abs/2606.07443v1. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2606_07443.Defs
public import Papers.arxiv_2606_07443.Reduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Dynamic Program and Runtime Analysis for SPR Mechanisms

This module formalizes the exact polynomial-time dynamic programming algorithm and complexity
analysis for optimal sort--partition--randomize (SPR) mechanisms under pure $\varepsilon$-local
differential privacy:

1. **Column score, staircase pattern, interval score, and SPR block decomposition**:
   `Papers.arxiv_2606_07443.colScore`, `Papers.arxiv_2606_07443.staircasePattern`,
   `Papers.arxiv_2606_07443.intervalScore`,
   `Papers.arxiv_2606_07443.one_le_sum_mul_staircasePattern`, and
   `Papers.arxiv_2606_07443.discreteFDiv_sprChannel_eq_sum_colScore`.
2. **Prefix sums and $O(1)$ interval-score evaluation**:
   `Papers.arxiv_2606_07443.prefixSum`, `Papers.arxiv_2606_07443.sum_Icc_eq_prefixSum_sub`,
   and `Papers.arxiv_2606_07443.intervalScore_eq_prefixSum`.
3. **Prefix contiguous partitions, exact DP recurrence, and SPR utility maximization**:
   `Papers.arxiv_2606_07443.rawPrefixPartitionScore`,
   `Papers.arxiv_2606_07443.maxPrefixRawScore`, `Papers.arxiv_2606_07443.dpTable`,
   `Papers.arxiv_2606_07443.dpTable_one`, `Papers.arxiv_2606_07443.dpTable_succ`,
   `Papers.arxiv_2606_07443.dpTable_eq_maxPrefixRawScore`, and
   `Papers.arxiv_2606_07443.max_spr_utility_eq_dp`.
4. **Traceback, optimal SPR selection, LR sorting wrapper, and complexity bounds**:
   `Papers.arxiv_2606_07443.tracebackPrefixPartition`,
   `Papers.arxiv_2606_07443.optimalSPRValue`, `Papers.arxiv_2606_07443.optimalSPRBlockCount`,
   `Papers.arxiv_2606_07443.optimalSPRPartition`, `Papers.arxiv_2606_07443.optimalSPRChannel`,
   `Papers.arxiv_2606_07443.lrSortEquiv`, `Papers.arxiv_2606_07443.unsortedOptimalSPRChannel`,
   `Papers.arxiv_2606_07443.dpStateFinset`, `Papers.arxiv_2606_07443.dpTransitionCount`,
   `Papers.arxiv_2606_07443.dpPrefixSpaceCount`,
   `Papers.arxiv_2606_07443.tracebackSplitCount`, and
   `Papers.arxiv_2606_07443.dp_runtime_and_space_bounds`.

## Main declarations

- `Papers.arxiv_2606_07443.colScore`, `Papers.arxiv_2606_07443.staircasePattern`,
  `Papers.arxiv_2606_07443.intervalScore`,
  `Papers.arxiv_2606_07443.discreteFDiv_sprChannel_eq_sum_colScore`: unnormalized column and
  interval scores $\mu(z)$, $\mu[a:b]$ and additive block decomposition of
  $D_f((Q^\pi)^\top p \| (Q^\pi)^\top q)$.
- `Papers.arxiv_2606_07443.prefixSum`, `Papers.arxiv_2606_07443.sum_Icc_eq_prefixSum_sub`,
  `Papers.arxiv_2606_07443.intervalScore_eq_prefixSum`: cumulative prefix sums $P_i, Q_i$ and
  $O(1)$-arithmetic evaluation of $\mu[a:b]$.
- `Papers.arxiv_2606_07443.rawPrefixPartitionScore`,
  `Papers.arxiv_2606_07443.maxPrefixRawScore`, `Papers.arxiv_2606_07443.dpTable`,
  `Papers.arxiv_2606_07443.dpTable_one`, `Papers.arxiv_2606_07443.dpTable_succ`,
  `Papers.arxiv_2606_07443.dpTable_eq_maxPrefixRawScore`,
  `Papers.arxiv_2606_07443.max_spr_utility_eq_dp`: exact dynamic programming table $F[s, i]$,
  recurrence, prefix-partition optimality, and $\ell$-output SPR utility maximization.
- `Papers.arxiv_2606_07443.tracebackPrefixPartition`,
  `Papers.arxiv_2606_07443.optimalSPRValue`, `Papers.arxiv_2606_07443.optimalSPRBlockCount`,
  `Papers.arxiv_2606_07443.optimalSPRPartition`, `Papers.arxiv_2606_07443.optimalSPRChannel`,
  `Papers.arxiv_2606_07443.lrSortEquiv`, `Papers.arxiv_2606_07443.unsortedOptimalSPRChannel`:
  traceback partition recovery, optimal sorted and unsorted SPR channels, and attainment of
  $V^\star$.
- `Papers.arxiv_2606_07443.dpStateFinset`, `Papers.arxiv_2606_07443.dpTransitionCount`,
  `Papers.arxiv_2606_07443.dpPrefixSpaceCount`, `Papers.arxiv_2606_07443.tracebackSplitCount`,
  `Papers.arxiv_2606_07443.dp_runtime_and_space_bounds`: exact state, transition, prefix-sum,
  and traceback split counts establishing $O(\ell k^2)$ time and $O(\ell k)$ space ($O(k^3)$ and
  $O(k^2)$ for $\ell = k$).

## Source correspondence

From `arXiv:2606.07443v1` (`sections/03_main_results.tex` and
`sections/05_dynamic_program.tex`), proved under standard Lean
axioms:
- Section 3.2 & Section 5.1, Column and interval scores and SPR block decomposition: `colScore`,
  `staircasePattern`, `intervalScore`, `one_le_sum_mul_staircasePattern`,
  `discreteFDiv_sprChannel_eq_sum_colScore`.
- Section 3.2 & Section 5.1, Proposition `\label{prop:dp-contiguous-partition}`:
  `rawPrefixPartitionScore`, `maxPrefixRawScore`, `dpTable`, `dpTable_one`, `dpTable_succ`,
  `dpTable_eq_maxPrefixRawScore`, `max_spr_utility_eq_dp`.
- Section 3.2 & Section 5.2, Corollary `\label{cor:dp-runtime}`: `prefixSum`, `prefixSum_succ`,
  `sum_Icc_eq_prefixSum_sub`, `intervalScore_eq_prefixSum`, `dpStateFinset`, `dpTransitionCount`,
  `dpPrefixSpaceCount`, `tracebackSplitCount`, `dp_runtime_and_space_bounds`.
- Section 5.3, Algorithm `\label{alg:optimal-spr-dp}`: `tracebackPrefixPartition`,
  `rawPrefixPartitionScore_tracebackPrefixPartition`, `optimalSPRValue`, `optimalSPRBlockCount`,
  `optimalSPRBlockCount_mem_and_eq`, `optimalSPRPartition`, `optimalSPRChannel`,
  `optimalSPRChannel_mem_ldpChannelSet`, `discreteFDiv_optimalSPRChannel_eq`,
  `discreteFDiv_sprChannel_le_optimalSPRChannel`, `lrSortEquiv`, `isLRSorted_comp_lrSortEquiv`,
  `unsortedOptimalSPRChannel`, `discreteFDiv_unsortedOptimalSPRChannel_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07443

open scoped BigOperators ENNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

section ScoresAndPrefixSums

/-- Column score $\mu(z) = (q^\top z)\, f((p^\top z) / (q^\top z))$ associated with a generator
$f : \mathbb{R} \to \mathbb{R}$ and distributions $p, q : \mathrm{Fin}\,k \to \mathbb{R}$, with
convention $0 \cdot f(0 / 0) = 0$ when $q^\top z = 0$. -/
noncomputable def colScore {k : ℕ} (f : ℝ → ℝ) (p q z : Fin k → ℝ) : ℝ :=
  if ∑ i : Fin k, q i * z i = 0 then 0
  else (∑ i : Fin k, q i * z i) * f ((∑ i : Fin k, p i * z i) / (∑ i : Fin k, q i * z i))

/-- Unfolding formula for `Papers.arxiv_2606_07443.colScore`. -/
lemma colScore_def {k : ℕ} (f : ℝ → ℝ) (p q : Fin k → ℝ) :
    colScore f p q = fun z ↦
      if ∑ i : Fin k, q i * z i = 0 then 0
      else (∑ i : Fin k, q i * z i) *
        f ((∑ i : Fin k, p i * z i) / (∑ i : Fin k, q i * z i)) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.colScore`. -/
@[simp, grind =]
lemma colScore_apply {k : ℕ} (f : ℝ → ℝ) (p q z : Fin k → ℝ) :
    colScore f p q z =
      if ∑ i : Fin k, q i * z i = 0 then 0
      else (∑ i : Fin k, q i * z i) *
        f ((∑ i : Fin k, p i * z i) / (∑ i : Fin k, q i * z i)) := by rfl

/-- Unnormalized staircase pattern $z_i = 1 + (e^\varepsilon - 1)\mathbf{1}\{i \in B\}$ with
privacy parameter $\varepsilon$ and high set $B \subseteq \mathrm{Fin}\,k$. -/
noncomputable def staircasePattern {k : ℕ} (ε : ℝ) (B : Finset (Fin k)) (i : Fin k) : ℝ :=
  1 + (Real.exp ε - 1) * (if i ∈ B then 1 else 0)

/-- Unfolding formula for `Papers.arxiv_2606_07443.staircasePattern`. -/
lemma staircasePattern_def {k : ℕ} (ε : ℝ) (B : Finset (Fin k)) :
    staircasePattern ε B = fun i ↦ 1 + (Real.exp ε - 1) * (if i ∈ B then 1 else 0) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.staircasePattern`. -/
@[simp, grind =]
lemma staircasePattern_apply {k : ℕ} (ε : ℝ) (B : Finset (Fin k)) (i : Fin k) :
    staircasePattern ε B i = 1 + (Real.exp ε - 1) * (if i ∈ B then 1 else 0) := by rfl

/-- Interval score $\mu[a:b] = \mu((1 + (e^\varepsilon - 1)\mathbf{1}\{a \le i \le b\})_{i=1}^k)$
associated with the closed interval $[a, b] \subseteq \mathrm{Fin}\,k$. -/
noncomputable def intervalScore {k : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (a b : Fin k) : ℝ :=
  colScore f p q (staircasePattern ε (Finset.Icc a b))

/-- Unfolding formula for `Papers.arxiv_2606_07443.intervalScore`. -/
lemma intervalScore_def {k : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ) :
    intervalScore f ε p q = fun a b ↦ colScore f p q (staircasePattern ε (Finset.Icc a b)) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.intervalScore`. -/
@[simp, grind =]
lemma intervalScore_apply {k : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ) (a b : Fin k) :
    intervalScore f ε p q a b = colScore f p q (staircasePattern ε (Finset.Icc a b)) := by rfl

private lemma sum_mul_staircasePattern_eq {k : ℕ} (v : Fin k → ℝ) (ε : ℝ) (B : Finset (Fin k)) :
    ∑ i : Fin k, v i * staircasePattern ε B i =
      (∑ i : Fin k, v i) + (Real.exp ε - 1) * ∑ i ∈ B, v i := by
  have h1 : ∑ i : Fin k, v i * staircasePattern ε B i =
      (∑ i : Fin k, v i) + ∑ i : Fin k, (Real.exp ε - 1) * (if i ∈ B then v i else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [staircasePattern_apply]
    split_ifs <;> ring
  have hfilt : (∑ i : Fin k, if i ∈ B then v i else 0) = ∑ i ∈ B, v i := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
  rw [h1, ← Finset.mul_sum, hfilt]

/-- For any probability distribution $q$ on $\mathrm{Fin}\,k$, $\varepsilon \ge 0$, and subset
$B \subseteq \mathrm{Fin}\,k$, the inner product $\sum_i q_i z_i$ against `staircasePattern ε B`
is at least $1$ (hence strictly positive). -/
theorem one_le_sum_mul_staircasePattern {k : ℕ} {q : Fin k → ℝ} (hq : IsProbDist q)
    {ε : ℝ} (hε : 0 ≤ ε) (B : Finset (Fin k)) :
    1 ≤ ∑ i : Fin k, q i * staircasePattern ε B i := by
  rw [sum_mul_staircasePattern_eq, hq.sum_eq_one]
  linarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hε)) (hq.sum_finset_nonneg B)]

/-- Additive block decomposition of the $f$-divergence induced by an SPR mechanism:
$D_f((Q^\pi)^\top p \| (Q^\pi)^\top q) = (\sum_{j=1}^s \mu(B_j)) / (e^\varepsilon + s - 1)$. -/
theorem discreteFDiv_sprChannel_eq_sum_colScore {k s : ℕ} (hk : 0 < k) (f : ℝ → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (p : Fin k → ℝ) {q : Fin k → ℝ} (hq : IsProbDist q)
    (π : LRPartition k s) :
    discreteFDiv f (pushforwardDist (sprChannel ε π) p) (pushforwardDist (sprChannel ε π) q) =
      (∑ j : Fin s, colScore f p q (staircasePattern ε (π.block j))) /
        (Real.exp ε + (s : ℝ) - 1) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast π.one_le_of_pos hk
  have hden : 0 < Real.exp ε + (s : ℝ) - 1 := by linarith [Real.exp_pos ε]
  have hpush : ∀ (r : Fin k → ℝ) (j : Fin s),
      pushforwardDist (sprChannel ε π) r j =
        (∑ i : Fin k, r i * staircasePattern ε (π.block j) i) / (Real.exp ε + (s : ℝ) - 1) := by
    intro r j
    rw [pushforwardDist_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sprChannel_apply, staircasePattern_apply, mul_div_assoc']
    congr 1
    split_ifs <;> ring
  rw [discreteFDiv_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hq_pos : 0 < ∑ i : Fin k, q i * staircasePattern ε (π.block j) i :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_mul_staircasePattern hq hε (π.block j))
  have hv_pos : 0 < pushforwardDist (sprChannel ε π) q j := by
    rw [hpush q j]; exact div_pos hq_pos hden
  rw [ite_eq_right hv_pos.ne', colScore_apply, ite_eq_right hq_pos.ne', hpush p j, hpush q j,
    div_div_div_cancel_right₀ hden.ne', div_mul_eq_mul_div]

/-- Cumulative prefix sum $V_m = \sum_{j < m} v_j$ of $v : \mathrm{Fin}\,k \to \mathbb{R}$ for
$m \in \mathrm{Fin}\,(k + 1)$, with $V_0 = 0$. -/
def prefixSum {k : ℕ} (v : Fin k → ℝ) (m : Fin (k + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m.1), v j

/-- Unfolding formula for `Papers.arxiv_2606_07443.prefixSum`. -/
lemma prefixSum_def {k : ℕ} (v : Fin k → ℝ) (m : Fin (k + 1)) :
    prefixSum v m = ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m.1), v j := by rfl

/-- The $0$-th prefix sum vanishes: `prefixSum v 0 = 0`. -/
@[simp, grind =]
lemma prefixSum_zero {k : ℕ} (v : Fin k → ℝ) : prefixSum v 0 = 0 := by simp [prefixSum_def]

/-- Linear-time prefix-sum recurrence $V_{i+1} = V_i + v_i$ for $i \in \mathrm{Fin}\,k$. -/
theorem prefixSum_succ {k : ℕ} (v : Fin k → ℝ) (i : Fin k) :
    prefixSum v i.succ = prefixSum v i.castSucc + v i := by
  simp only [prefixSum_def, Fin.val_succ, Fin.val_castSucc]
  have hset : Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1 + 1) =
      insert i (Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

/-- Interval sum over $[a, b] \subseteq \mathrm{Fin}\,k$ ($a \le b$) expressed as a difference of
two prefix sums: $\sum_{i \in [a, b]} v_i = V_{b+1} - V_a$. -/
theorem sum_Icc_eq_prefixSum_sub {k : ℕ} (v : Fin k → ℝ) {a b : Fin k} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, v i = prefixSum v b.succ - prefixSum v a.castSucc := by
  simp only [prefixSum_def, Fin.val_succ, Fin.val_castSucc]
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k ↦ j.1 < a.1)) (Finset.Icc a b) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1
    simp only [Finset.mem_Icc, Fin.le_iff_val_le_val] at hj2
    omega
  have hunion : Finset.univ.filter (fun j : Fin k ↦ j.1 < a.1) ∪ Finset.Icc a b =
      Finset.univ.filter (fun j : Fin k ↦ j.1 < b.1 + 1) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
      Fin.le_iff_val_le_val]
    have hab' : a.1 ≤ b.1 := hab
    omega
  have hsum := Finset.sum_union hdisj (f := v)
  rw [hunion] at hsum
  linarith

/-- Closed-form $O(1)$ evaluation of `intervalScore` from cumulative `prefixSum` arrays: for any
probability distributions $p, q$ on $\mathrm{Fin}\,k$, $\varepsilon \ge 0$, and $a \le b$, the
denominator $1 + (e^\varepsilon - 1)(Q_{b+1} - Q_a)$ is strictly positive and $\mu[a:b]$ equals
$(1 + (e^\varepsilon - 1)\Delta Q)\, f((1 + (e^\varepsilon - 1)\Delta P) /
(1 + (e^\varepsilon - 1)\Delta Q))$. -/
theorem intervalScore_eq_prefixSum {k : ℕ} (f : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) {a b : Fin k} (hab : a ≤ b) :
    let ΔP := prefixSum p b.succ - prefixSum p a.castSucc
    let ΔQ := prefixSum q b.succ - prefixSum q a.castSucc
    0 < 1 + (Real.exp ε - 1) * ΔQ ∧
      intervalScore f ε p q a b =
        (1 + (Real.exp ε - 1) * ΔQ) *
          f ((1 + (Real.exp ε - 1) * ΔP) / (1 + (Real.exp ε - 1) * ΔQ)) := by
  dsimp only
  have hp_eq : ∑ i : Fin k, p i * staircasePattern ε (Finset.Icc a b) i =
      1 + (Real.exp ε - 1) * (prefixSum p b.succ - prefixSum p a.castSucc) := by
    rw [sum_mul_staircasePattern_eq, hp.sum_eq_one, sum_Icc_eq_prefixSum_sub p hab]
  have hq_eq : ∑ i : Fin k, q i * staircasePattern ε (Finset.Icc a b) i =
      1 + (Real.exp ε - 1) * (prefixSum q b.succ - prefixSum q a.castSucc) := by
    rw [sum_mul_staircasePattern_eq, hq.sum_eq_one, sum_Icc_eq_prefixSum_sub q hab]
  have hden_pos : 0 < 1 + (Real.exp ε - 1) * (prefixSum q b.succ - prefixSum q a.castSucc) := by
    linarith [one_le_sum_mul_staircasePattern hq hε (Finset.Icc a b)]
  refine ⟨hden_pos, ?_⟩
  rw [intervalScore_apply, colScore_apply, hp_eq, hq_eq, ite_eq_right hden_pos.ne']

end ScoresAndPrefixSums

section DPRecurrenceAndExactness

/-- Unnormalized raw score $\sum_{j=1}^s \mu(B_j)$ of a contiguous partition $\pi$ of the prefix
$[0, i] \subseteq \mathrm{Fin}\,k$ into $s$ nonempty blocks. -/
noncomputable def rawPrefixPartitionScore {k s : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (i : Fin k) (π : LRPartition (i.1 + 1) s) : ℝ :=
  ∑ j : Fin s, colScore f p q
    (staircasePattern ε ((π.block j).map (Fin.castLEEmb (Nat.succ_le_of_lt i.2))))

/-- Unfolding formula for `Papers.arxiv_2606_07443.rawPrefixPartitionScore`. -/
lemma rawPrefixPartitionScore_def {k s : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (i : Fin k) (π : LRPartition (i.1 + 1) s) :
    rawPrefixPartitionScore f ε p q i π =
      ∑ j : Fin s, colScore f p q
        (staircasePattern ε ((π.block j).map (Fin.castLEEmb (Nat.succ_le_of_lt i.2)))) := by rfl

/-- Transport an `LRPartition m₁ s` across an index equality $m_1 = m_2$. -/
def castLRPartition {m₁ m₂ s : ℕ} (hm : m₁ = m₂) (π : LRPartition m₁ s) : LRPartition m₂ s :=
  hm ▸ π

/-- At the terminal prefix index $i = k - 1$ ($k > 0$), `rawPrefixPartitionScore` along
`castLRPartition` coincides with the full sum of column scores over `π : LRPartition k s`. -/
theorem rawPrefixPartitionScore_full {k s : ℕ} (hk : 0 < k) (f : ℝ → ℝ) (ε : ℝ)
    (p q : Fin k → ℝ) (π : LRPartition k s) :
    rawPrefixPartitionScore f ε p q ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
      (castLRPartition (Nat.sub_add_cancel hk).symm π) =
      ∑ j : Fin s, colScore f p q (staircasePattern ε (π.block j)) := by
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [rawPrefixPartitionScore_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; ext x; simp [castLRPartition, Finset.mem_map]

private def appendBlockLRPartition {t m s : ℕ} (htm : t + 1 < m) (π : LRPartition (t + 1) s) :
    LRPartition m (s + 1) where
  block := Fin.snoc
    (fun j : Fin s ↦ (π.block j).map (Fin.castLEEmb (Nat.le_of_lt htm)))
    (Finset.Icc ⟨t + 1, htm⟩ ⟨m - 1, Nat.sub_lt (Nat.zero_lt_of_lt htm) zero_lt_one⟩)
  nonempty j := by
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact ⟨⟨t + 1, htm⟩, Finset.mem_Icc.mpr ⟨le_rfl, Fin.mk_le_mk.mpr (Nat.le_pred_of_lt htm)⟩⟩
    | cast j' => rw [Fin.snoc_castSucc]; exact (π.nonempty j').map
  interval j := by
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      exact ⟨⟨t + 1, htm⟩, ⟨m - 1, Nat.sub_lt (Nat.zero_lt_of_lt htm) zero_lt_one⟩,
        Fin.mk_le_mk.mpr (Nat.le_pred_of_lt htm), rfl⟩
    | cast j' =>
      rw [Fin.snoc_castSucc]
      obtain ⟨a, b, hab, hB⟩ := π.interval j'
      refine ⟨Fin.castLE (Nat.le_of_lt htm) a, Fin.castLE (Nat.le_of_lt htm) b,
        Fin.mk_le_mk.mpr hab, ?_⟩
      rw [hB]; ext x
      simp only [Finset.mem_map, Fin.castLEEmb_apply, Finset.mem_Icc, Fin.le_iff_val_le_val,
        Fin.val_castLE]
      exact ⟨fun ⟨_, ⟨hay, hyb⟩, h⟩ ↦ h ▸ ⟨hay, hyb⟩,
        fun ⟨hax, hxb⟩ ↦ ⟨⟨x.1, lt_of_le_of_lt hxb b.2⟩, ⟨hax, hxb⟩, Fin.ext rfl⟩⟩
  ordered j₁ j₂ hlt x hx y hy := by
    induction j₁ using Fin.lastCases with
    | last => exact absurd hlt (not_lt_of_ge (Fin.le_last j₂))
    | cast j₁' =>
      induction j₂ using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.mem_map, Fin.castLEEmb_apply,
          Finset.mem_Icc] at hx hy
        obtain ⟨x', _, rfl⟩ := hx
        exact Fin.mk_lt_mk.mpr (lt_of_lt_of_le x'.2 hy.1)
      | cast j₂' =>
        simp only [Fin.snoc_castSucc, Finset.mem_map, Fin.castLEEmb_apply] at hx hy
        obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
        exact Fin.mk_lt_mk.mpr
          (π.ordered j₁' j₂' (Fin.castSucc_lt_castSucc_iff.mp hlt) x' hx' y' hy')
  cover x := by
    by_cases hx : x.1 < t + 1
    · obtain ⟨j, hj⟩ := π.cover ⟨x.1, hx⟩
      exact ⟨j.castSucc, by
        rw [Fin.snoc_castSucc]; exact Finset.mem_map.mpr ⟨⟨x.1, hx⟩, hj, Fin.ext rfl⟩⟩
    · exact ⟨Fin.last s, by
        rw [Fin.snoc_last]
        exact Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (Nat.not_lt.mp hx),
          Fin.mk_le_mk.mpr (Nat.le_pred_of_lt x.2)⟩⟩

/-- Whenever $1 \le s \le m$, there exists at least one contiguous partition `LRPartition m s`. -/
theorem nonempty_lrPartition_of_le {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    Nonempty (LRPartition m s) := by
  induction s generalizing m with
  | zero => omega
  | succ s' ih =>
    rcases eq_or_lt_of_le (Nat.zero_le s') with rfl | hs'_pos
    · exact ⟨LRPartition.trivial (by omega)⟩
    · obtain ⟨π₀⟩ := ih (Nat.succ_le_of_lt hs'_pos) (le_rfl : s' ≤ s')
      exact ⟨appendBlockLRPartition (m := m) (by omega)
        (castLRPartition (Nat.sub_add_cancel hs'_pos).symm π₀)⟩

private lemma split_last_block_lrPartition {m s : ℕ} (hs1 : 1 ≤ s) (π : LRPartition m (s + 1)) :
    ∃ (t : ℕ) (_ : s - 1 ≤ t) (htm : t + 1 < m) (π₀ : LRPartition (t + 1) s),
      π = appendBlockLRPartition htm π₀ := by
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.zero_lt_succ s) π.card_le
  obtain ⟨a, b, hab, hlast⟩ := π.interval (Fin.last s)
  have hb_eq : b = ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ := by
    obtain ⟨j, hj⟩ := π.cover ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
    rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt
    · rw [hlast, Finset.mem_Icc] at hj
      exact le_antisymm (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt b.2)) hj.2
    · obtain ⟨y, hy⟩ := π.nonempty (Fin.last s)
      have hlt_y : m - 1 < y.1 := π.ordered j (Fin.last s) hlt _ hj y hy
      have hy_lt : y.1 < m := y.2
      omega
  have ha_pos : 0 < a.1 := by
    obtain ⟨x₀, hx₀⟩ := π.nonempty ⟨0, Nat.zero_lt_succ s⟩
    have hlt0 : (⟨0, Nat.zero_lt_succ s⟩ : Fin (s + 1)) < Fin.last s :=
      Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le zero_lt_one hs1)
    exact lt_of_le_of_lt (Nat.zero_le x₀.1)
      (π.ordered _ _ hlt0 x₀ hx₀ a (by rw [hlast]; simp [hab]))
  let t : ℕ := a.1 - 1
  have ht_succ : t + 1 = a.1 := Nat.sub_add_cancel ha_pos
  have htm : t + 1 < m := ht_succ.symm ▸ a.2
  have hpref_lt : ∀ (j : Fin s) (x : Fin m), x ∈ π.block j.castSucc → x.1 < t + 1 := by
    intro j x hx
    rw [ht_succ]
    exact π.ordered _ _ (Fin.castSucc_lt_last j) x hx a (by rw [hlast]; simp [hab])
  let B₀ : Fin s → Finset (Fin (t + 1)) := fun j ↦
    Finset.univ.filter fun x : Fin (t + 1) ↦
      Fin.castLE (Nat.le_of_lt htm) x ∈ π.block j.castSucc
  have hB₀_map : ∀ j : Fin s,
      (B₀ j).map (Fin.castLEEmb (Nat.le_of_lt htm)) = π.block j.castSucc := by
    intro j; ext x
    simp only [Finset.mem_map, Fin.castLEEmb_apply, B₀, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x.1, hpref_lt j x hx⟩, hx, Fin.ext rfl⟩⟩
  let π₀ : LRPartition (t + 1) s :=
    { block := B₀
      nonempty := fun j ↦ by
        obtain ⟨x, hx⟩ := π.nonempty j.castSucc
        exact ⟨⟨x.1, hpref_lt j x hx⟩, by simp [B₀, hx]⟩
      interval := fun j ↦ by
        obtain ⟨u, v, huv, hIj⟩ := π.interval j.castSucc
        refine ⟨⟨u.1, hpref_lt j u (by rw [hIj]; simp [huv])⟩,
          ⟨v.1, hpref_lt j v (by rw [hIj]; simp [huv])⟩, Fin.mk_le_mk.mpr huv, ?_⟩
        ext x; simp [B₀, hIj, Finset.mem_Icc, Fin.le_iff_val_le_val]
      ordered := fun j₁ j₂ hlt x hx y hy ↦ by
        simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact Fin.mk_lt_mk.mpr
          (π.ordered j₁.castSucc j₂.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hlt) _ hx _ hy)
      cover := fun x ↦ by
        obtain ⟨j, hj⟩ := π.cover (Fin.castLE (Nat.le_of_lt htm) x)
        induction j using Fin.lastCases with
        | last =>
          rw [hlast, Finset.mem_Icc] at hj
          have h1 : a.1 ≤ x.1 := hj.1
          omega
        | cast j' => exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ x, hj⟩⟩ }
  have hs_le : s ≤ t + 1 := π₀.card_le
  refine ⟨t, by omega, htm, π₀, ?_⟩
  ext j x
  induction j using Fin.lastCases with
  | last =>
    have ha_eq : a = ⟨t + 1, htm⟩ := Fin.ext ht_succ.symm
    change x ∈ π.block (Fin.last s) ↔ x ∈ (appendBlockLRPartition htm π₀).block (Fin.last s)
    rw [hlast, hb_eq, ha_eq]; simp [appendBlockLRPartition]
  | cast j' => dsimp [appendBlockLRPartition]; rw [Fin.snoc_castSucc, hB₀_map j']

private lemma rawPrefixPartitionScore_appendBlock {k s t : ℕ} (f : ℝ → ℝ) (ε : ℝ)
    (p q : Fin k → ℝ) (i : Fin k) (hti : t + 1 < i.1 + 1) (π₀ : LRPartition (t + 1) s) :
    rawPrefixPartitionScore f ε p q i (appendBlockLRPartition hti π₀) =
      rawPrefixPartitionScore f ε p q ⟨t, lt_trans (Nat.lt_of_succ_lt_succ hti) i.2⟩ π₀ +
        intervalScore f ε p q ⟨t + 1, lt_of_lt_of_le hti (Nat.succ_le_of_lt i.2)⟩ i := by
  rw [rawPrefixPartitionScore_def, Fin.sum_univ_castSucc]
  congr 1
  · rw [rawPrefixPartitionScore_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2; ext x
    change x ∈ ((appendBlockLRPartition hti π₀).block j.castSucc).map _ ↔ _
    dsimp [appendBlockLRPartition]; rw [Fin.snoc_castSucc]
    simp only [Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun ⟨_, ⟨z, hz, h1⟩, h2⟩ ↦ ⟨z, hz, Fin.ext (by subst h1; subst h2; rfl)⟩,
      fun ⟨z, hz, h⟩ ↦ ⟨Fin.castLE (Nat.le_of_lt hti) z, ⟨z, hz, rfl⟩, Fin.ext (by subst h; rfl)⟩⟩
  · rw [intervalScore_apply]; congr 2; ext x
    change x ∈ ((appendBlockLRPartition hti π₀).block (Fin.last s)).map _ ↔ _
    dsimp [appendBlockLRPartition]; rw [Fin.snoc_last]
    simp only [Finset.mem_map, Fin.castLEEmb_apply, Finset.mem_Icc, Fin.le_iff_val_le_val]
    exact ⟨fun ⟨_, ⟨hy1, hy2⟩, h⟩ ↦ h ▸ ⟨hy1, hy2⟩,
      fun ⟨hx1, hx2⟩ ↦ ⟨⟨x.1, Nat.lt_succ_of_le hx2⟩, ⟨hx1, hx2⟩, Fin.ext rfl⟩⟩

/-- Semantic maximum raw score $F[s, i]$ over all contiguous partitions of the prefix $[0, i]$
into $s$ nonempty blocks. -/
noncomputable def maxPrefixRawScore {k : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (s : ℕ) (i : Fin k) : ℝ :=
  sSup (Set.range (rawPrefixPartitionScore (s := s) f ε p q i))

/-- Unfolding formula for `Papers.arxiv_2606_07443.maxPrefixRawScore`. -/
lemma maxPrefixRawScore_def {k : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ) (s : ℕ) (i : Fin k) :
    maxPrefixRawScore f ε p q s i =
      sSup (Set.range (rawPrefixPartitionScore (s := s) f ε p q i)) := by rfl

/-- When $1 \le s \le i + 1$, `maxPrefixRawScore f ε p q s i` is attained as the greatest element
of the finite nonempty set of prefix-partition raw scores. -/
theorem isGreatest_maxPrefixRawScore {k : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    {s : ℕ} {i : Fin k} (hs1 : 1 ≤ s) (hsi : s ≤ i.1 + 1) :
    IsGreatest (Set.range (rawPrefixPartitionScore (s := s) f ε p q i))
      (maxPrefixRawScore f ε p q s i) := by
  classical
  have : Fintype (LRPartition (i.1 + 1) s) := Fintype.ofFinite _
  have hne : (Finset.univ : Finset (LRPartition (i.1 + 1) s)).Nonempty :=
    @Finset.univ_nonempty _ _ (nonempty_lrPartition_of_le hs1 hsi)
  obtain ⟨π_max, _, hπ_max⟩ := Finset.exists_mem_eq_sup' hne (rawPrefixPartitionScore f ε p q i)
  have hgreat : IsGreatest (Set.range (rawPrefixPartitionScore (s := s) f ε p q i))
      (Finset.univ.sup' hne (rawPrefixPartitionScore f ε p q i)) :=
    ⟨⟨π_max, hπ_max.symm⟩, fun _ ⟨π, hπ⟩ ↦
      hπ ▸ Finset.le_sup' (rawPrefixPartitionScore f ε p q i) (Finset.mem_univ π)⟩
  rwa [maxPrefixRawScore_def, hgreat.csSup_eq]

/-- Recursive dynamic programming table $F[s, i]$ computing the maximum raw score over contiguous
$s$-block partitions of the prefix $[0, i] \subseteq \mathrm{Fin}\,k$. -/
noncomputable def dpTable {k : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ) : ℕ → Fin k → ℝ
  | 0, _ => 0
  | 1, i => intervalScore f ε p q ⟨0, Nat.zero_lt_of_lt i.2⟩ i
  | s' + 2, i =>
    if h : s' + 1 ≤ i.1 then
      ((Finset.Ico s' i.1).attach).sup'
        (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Ico.mpr (by omega)))
        (fun ⟨t, ht⟩ ↦
          dpTable f ε p q (s' + 1) ⟨t, lt_trans (Finset.mem_Ico.mp ht).2 i.2⟩ +
            intervalScore f ε p q
              ⟨t + 1, lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_Ico.mp ht).2) i.2⟩ i)
    else 0

/-- Base case of `dpTable` ($s = 1$): $F[1, i] = \mu[0 : i]$. -/
theorem dpTable_one {k : ℕ} (hk : 0 < k) (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ) (i : Fin k) :
    dpTable f ε p q 1 i = intervalScore f ε p q ⟨0, hk⟩ i := by rfl

/-- Dynamic programming recurrence for $s \ge 2$ and $s \le i + 1$:
$F[s, i] = \max_{s - 2 \le t < i} \{F[s - 1, t] + \mu[t + 1 : i]\}$. -/
theorem dpTable_succ {k : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ) {s : ℕ} {i : Fin k}
    (hs2 : 2 ≤ s) (hsi : s ≤ i.1 + 1) :
    let S : Finset (Fin k) := Finset.univ.filter (fun t : Fin k ↦ s - 2 ≤ t.1 ∧ t < i)
    ∃ hS : S.Nonempty,
      dpTable f ε p q s i =
        S.attach.sup' (Finset.attach_nonempty_iff.mpr hS) (fun ⟨t, ht⟩ ↦
          dpTable f ε p q (s - 1) t +
            intervalScore f ε p q
              ⟨t.1 + 1,
                lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_filter.mp ht).2.2) i.2⟩ i) := by
  intro S
  obtain ⟨s', rfl⟩ : ∃ s' : ℕ, s = s' + 2 := ⟨s - 2, by omega⟩
  have hi : s' + 1 ≤ i.1 := by omega
  have hS_ne : S.Nonempty := ⟨⟨s', lt_of_lt_of_le (Nat.lt_succ_self s') (hi.trans i.2.le)⟩, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega⟩
  refine ⟨hS_ne, ?_⟩
  simp only [dpTable, dite_eq_left hi]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun ⟨t, ht⟩ _ ↦ ?_
    have ht_ico := Finset.mem_Ico.mp ht
    have hmem : (⟨t, lt_trans ht_ico.2 i.2⟩ : Fin k) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact ⟨ht_ico.1, ht_ico.2⟩
    exact Finset.le_sup'
      (fun x : {t // t ∈ S} ↦ dpTable f ε p q (s' + 1) x.1 +
        intervalScore f ε p q
          ⟨x.1.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_filter.mp x.2).2.2) i.2⟩ i)
      (Finset.mem_attach S ⟨⟨t, lt_trans ht_ico.2 i.2⟩, hmem⟩)
  · refine Finset.sup'_le _ _ fun ⟨t, ht⟩ _ ↦ ?_
    have ht_filt := (Finset.mem_filter.mp ht).2
    exact Finset.le_sup'
      (fun x : {t // t ∈ Finset.Ico s' i.1} ↦
        dpTable f ε p q (s' + 1) ⟨x.1, lt_trans (Finset.mem_Ico.mp x.2).2 i.2⟩ +
          intervalScore f ε p q
            ⟨x.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_Ico.mp x.2).2) i.2⟩ i)
      (Finset.mem_attach (Finset.Ico s' i.1) ⟨t.1, Finset.mem_Ico.mpr ⟨ht_filt.1, ht_filt.2⟩⟩)

private lemma univ_block_map_eq_Icc {k : ℕ} (i : Fin k) (π : LRPartition (i.1 + 1) 1) :
    (π.block 0).map (Fin.castLEEmb (Nat.succ_le_of_lt i.2)) =
      Finset.Icc ⟨0, Nat.zero_lt_of_lt i.2⟩ i := by
  ext x
  simp only [Finset.mem_map, Fin.castLEEmb_apply, Finset.mem_Icc, Fin.le_iff_val_le_val]
  refine ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ ⟨Nat.zero_le y.1, Nat.le_of_lt_succ y.2⟩, fun ⟨_, hxi⟩ ↦ ?_⟩
  obtain ⟨j, hj⟩ := π.cover ⟨x.1, Nat.lt_succ_of_le hxi⟩
  exact ⟨⟨x.1, Nat.lt_succ_of_le hxi⟩, Subsingleton.elim j 0 ▸ hj, Fin.ext rfl⟩

/-- Exactness of `dpTable`: for all $1 \le s \le i + 1$, the dynamic programming entry $F[s, i]$
equals the semantic maximum raw score `maxPrefixRawScore f ε p q s i`. -/
theorem dpTable_eq_maxPrefixRawScore {k : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    {s : ℕ} {i : Fin k} (hs1 : 1 ≤ s) (hsi : s ≤ i.1 + 1) :
    dpTable f ε p q s i = maxPrefixRawScore f ε p q s i := by
  induction s generalizing i with
  | zero => omega
  | succ s' ih =>
    rcases eq_or_lt_of_le (Nat.zero_le s') with rfl | hs'_pos
    · obtain ⟨⟨π₀, hπ₀⟩, _⟩ := isGreatest_maxPrefixRawScore f ε p q hs1 hsi
      rw [← hπ₀, rawPrefixPartitionScore_def, Fin.sum_univ_one, univ_block_map_eq_Icc]
      rfl
    · obtain ⟨s'', rfl⟩ : ∃ s'' : ℕ, s' = s'' + 1 := ⟨s' - 1, by omega⟩
      have hi : s'' + 1 ≤ i.1 := by omega
      obtain ⟨hmax_mem, hmax_ge⟩ := isGreatest_maxPrefixRawScore f ε p q hs1 hsi
      simp only [dpTable, dite_eq_left hi]
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun ⟨t, ht⟩ _ ↦ ?_
        have ht_ico := Finset.mem_Ico.mp ht
        let t_fin : Fin k := ⟨t, lt_trans ht_ico.2 i.2⟩
        have hst : s'' + 1 ≤ t_fin.1 + 1 := Nat.succ_le_succ ht_ico.1
        rw [ih (Nat.succ_pos s'') hst]
        obtain ⟨⟨π₀, hπ₀_eq⟩, _⟩ := isGreatest_maxPrefixRawScore f ε p q (Nat.succ_pos s'') hst
        rw [← hπ₀_eq]
        exact le_of_eq_of_le
          (rawPrefixPartitionScore_appendBlock f ε p q i (Nat.succ_lt_succ ht_ico.2) π₀).symm
          (hmax_ge ⟨appendBlockLRPartition (Nat.succ_lt_succ ht_ico.2) π₀, rfl⟩)
      · obtain ⟨π, hπ_eq⟩ := hmax_mem
        rw [← hπ_eq]
        obtain ⟨t, ht_lo, hti, π₀, rfl⟩ := split_last_block_lrPartition (Nat.succ_pos s'') π
        rw [rawPrefixPartitionScore_appendBlock f ε p q i hti π₀]
        have ht_lt : t < i.1 := Nat.lt_of_succ_lt_succ hti
        let t_fin : Fin k := ⟨t, lt_trans ht_lt i.2⟩
        have hst : s'' + 1 ≤ t_fin.1 + 1 := by dsimp [t_fin]; omega
        have hle_dp : rawPrefixPartitionScore f ε p q t_fin π₀ ≤
            dpTable f ε p q (s'' + 1) t_fin := by
          rw [ih (Nat.succ_pos s'') hst]
          exact (isGreatest_maxPrefixRawScore f ε p q (Nat.succ_pos s'') hst).2 ⟨π₀, rfl⟩
        have hsup := Finset.le_sup'
          (fun x : {t // t ∈ Finset.Ico s'' i.1} ↦
            dpTable f ε p q (s'' + 1) ⟨x.1, lt_trans (Finset.mem_Ico.mp x.2).2 i.2⟩ +
              intervalScore f ε p q
                ⟨x.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_Ico.mp x.2).2) i.2⟩ i)
          (Finset.mem_attach (Finset.Ico s'' i.1) ⟨t, Finset.mem_Ico.mpr ⟨ht_lo, ht_lt⟩⟩)
        dsimp only at hsup; linarith

private lemma castLRPartition_symm {m₁ m₂ s : ℕ} (hm : m₁ = m₂) (π : LRPartition m₁ s) :
    castLRPartition hm.symm (castLRPartition hm π) = π := by subst hm; rfl

/-- Optimal $\ell$-output SPR utility via dynamic programming: for $1 \le \ell \le k$,
$\varepsilon \ge 0$, and probability distribution $q$, the maximum of
$D_f((Q^\pi)^\top p \| (Q^\pi)^\top q)$ over all $1 \le s \le \ell$ and
$\pi \in \mathrm{LRPartition}\,k\,s$ is attained and equals
$\max_{1 \le s \le \ell} F[s, k - 1] / (e^\varepsilon + s - 1)$. -/
theorem max_spr_utility_eq_dp {k ℓ : ℕ} (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (f : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (p : Fin k → ℝ) {q : Fin k → ℝ} (hq : IsProbDist q) :
    IsGreatest
      {v : ℝ | ∃ (s : ℕ) (_ : 1 ≤ s) (_ : s ≤ ℓ) (π : LRPartition k s),
        v = discreteFDiv f (pushforwardDist (sprChannel ε π) p)
              (pushforwardDist (sprChannel ε π) q)}
      ((Finset.Icc 1 ℓ).sup' (Finset.nonempty_Icc.mpr hℓ1) (fun s ↦
        dpTable f ε p q s ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ / (Real.exp ε + (s : ℝ) - 1))) := by
  set i_last : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have hi_succ : i_last.1 + 1 = k := Nat.sub_add_cancel hk
  refine ⟨?_, ?_⟩
  · obtain ⟨s, hs_mem, hs_eq⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hℓ1)
      (fun s ↦ dpTable f ε p q s i_last / (Real.exp ε + (s : ℝ) - 1))
    obtain ⟨hs1, hsℓ⟩ := Finset.mem_Icc.mp hs_mem
    have hsk : s ≤ i_last.1 + 1 := by rw [hi_succ]; exact le_trans hsℓ hℓk
    rw [hs_eq, dpTable_eq_maxPrefixRawScore f ε p q hs1 hsk]
    obtain ⟨⟨π_pref, hπ_pref⟩, _⟩ := isGreatest_maxPrefixRawScore f ε p q hs1 hsk
    let π : LRPartition k s := castLRPartition hi_succ π_pref
    refine ⟨s, hs1, hsℓ, π, ?_⟩
    rw [← hπ_pref, ← castLRPartition_symm hi_succ π_pref,
      rawPrefixPartitionScore_full hk f ε p q π,
      discreteFDiv_sprChannel_eq_sum_colScore hk f hε p hq π]
  · rintro _ ⟨s, hs1, hsℓ, π, rfl⟩
    have hden : 0 < Real.exp ε + (s : ℝ) - 1 := by
      have hs1' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      linarith [Real.exp_pos ε]
    have hsk : s ≤ i_last.1 + 1 := by rw [hi_succ]; exact π.card_le
    rw [discreteFDiv_sprChannel_eq_sum_colScore hk f hε p hq π,
      ← rawPrefixPartitionScore_full hk f ε p q π]
    have hnum_le : rawPrefixPartitionScore f ε p q i_last (castLRPartition hi_succ.symm π) ≤
        dpTable f ε p q s i_last := by
      rw [dpTable_eq_maxPrefixRawScore f ε p q hs1 hsk]
      exact (isGreatest_maxPrefixRawScore f ε p q hs1 hsk).2 ⟨_, rfl⟩
    exact (div_le_div_of_nonneg_right hnum_le hden.le).trans (Finset.le_sup'
      (fun s ↦ dpTable f ε p q s i_last / (Real.exp ε + (s : ℝ) - 1))
      (Finset.mem_Icc.mpr ⟨hs1, hsℓ⟩))

end DPRecurrenceAndExactness

section TracebackAndComplexity

/-- Recursive dynamic programming traceback recovering an optimal contiguous $s$-block partition
of the prefix $[0, i] \subseteq \mathrm{Fin}\,k$ for $1 \le s \le i + 1$. -/
noncomputable def tracebackPrefixPartition {k : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ) :
    ∀ (s : ℕ) (i : Fin k), 1 ≤ s → s ≤ i.1 + 1 → LRPartition (i.1 + 1) s
  | 0, _, hs1, _ => absurd hs1 (by omega)
  | 1, i, _, _ => LRPartition.trivial (Nat.succ_pos i.1)
  | s' + 2, i, _, hsi =>
    let hne : ((Finset.Ico s' i.1).attach).Nonempty :=
      Finset.attach_nonempty_iff.mpr (Finset.nonempty_Ico.mpr (by omega))
    let g : {t // t ∈ Finset.Ico s' i.1} → ℝ := fun ⟨t, ht⟩ ↦
      dpTable f ε p q (s' + 1) ⟨t, lt_trans (Finset.mem_Ico.mp ht).2 i.2⟩ +
        intervalScore f ε p q
          ⟨t + 1, lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_Ico.mp ht).2) i.2⟩ i
    let tStar := (Finset.exists_mem_eq_sup' hne g).choose
    let ht_ico := Finset.mem_Ico.mp tStar.2
    let π_pref := tracebackPrefixPartition f ε p q (s' + 1) ⟨tStar.1, lt_trans ht_ico.2 i.2⟩
      (Nat.succ_pos s') (Nat.succ_le_succ ht_ico.1)
    appendBlockLRPartition (Nat.succ_lt_succ ht_ico.2) π_pref

/-- Correctness of `tracebackPrefixPartition`: the recovered prefix partition attains raw score
equal to `dpTable f ε p q s i`. -/
theorem rawPrefixPartitionScore_tracebackPrefixPartition {k : ℕ} (f : ℝ → ℝ) (ε : ℝ)
    (p q : Fin k → ℝ) (s : ℕ) (i : Fin k) (hs1 : 1 ≤ s) (hsi : s ≤ i.1 + 1) :
    rawPrefixPartitionScore f ε p q i (tracebackPrefixPartition f ε p q s i hs1 hsi) =
      dpTable f ε p q s i := by
  induction s generalizing i with
  | zero => omega
  | succ s' ih =>
    rcases eq_or_lt_of_le (Nat.zero_le s') with rfl | hs'_pos
    · rw [tracebackPrefixPartition, dpTable, rawPrefixPartitionScore_def, Fin.sum_univ_one,
        univ_block_map_eq_Icc, intervalScore_apply]
    · obtain ⟨s'', rfl⟩ : ∃ s'' : ℕ, s' = s'' + 1 := ⟨s' - 1, by omega⟩
      have hi : s'' + 1 ≤ i.1 := by omega
      let hne : ((Finset.Ico s'' i.1).attach).Nonempty :=
        Finset.attach_nonempty_iff.mpr (Finset.nonempty_Ico.mpr (by omega))
      let g : {t // t ∈ Finset.Ico s'' i.1} → ℝ := fun ⟨t, ht⟩ ↦
        dpTable f ε p q (s'' + 1) ⟨t, lt_trans (Finset.mem_Ico.mp ht).2 i.2⟩ +
          intervalScore f ε p q
            ⟨t + 1, lt_of_le_of_lt (Nat.succ_le_of_lt (Finset.mem_Ico.mp ht).2) i.2⟩ i
      let tStar := (Finset.exists_mem_eq_sup' hne g).choose
      have htStar_spec : ((Finset.Ico s'' i.1).attach).sup' hne g = g tStar :=
        (Finset.exists_mem_eq_sup' hne g).choose_spec.2
      have ht_ico := Finset.mem_Ico.mp tStar.2
      simp only [tracebackPrefixPartition]
      rw [rawPrefixPartitionScore_appendBlock,
        ih _ (Nat.succ_pos s'') (Nat.succ_le_succ ht_ico.1)]
      simp only [dpTable, dite_eq_left hi]
      exact htStar_spec.symm

/-- Optimal $\ell$-output SPR value $V^\star = \max_{1 \le s \le \ell} F[s, k - 1] /
(e^\varepsilon + s - 1)$ computed by dynamic programming. -/
noncomputable def optimalSPRValue {k ℓ : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) : ℝ :=
  (Finset.Icc 1 ℓ).sup' (Finset.nonempty_Icc.mpr hℓ1) (fun s ↦
    dpTable f ε p q s ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ / (Real.exp ε + (s : ℝ) - 1))

/-- Unfolding formula for `Papers.arxiv_2606_07443.optimalSPRValue`. -/
lemma optimalSPRValue_def {k ℓ : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) :
    optimalSPRValue f ε p q hk hℓ1 =
      (Finset.Icc 1 ℓ).sup' (Finset.nonempty_Icc.mpr hℓ1) (fun s ↦
        dpTable f ε p q s ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ / (Real.exp ε + (s : ℝ) - 1)) := by
  rfl

/-- Optimal active block count $s^\star \in \{1, \dots, \ell\}$ maximizing
$F[s, k - 1] / (e^\varepsilon + s - 1)$. -/
noncomputable def optimalSPRBlockCount {k ℓ : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) : ℕ :=
  (Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hℓ1) (fun s ↦
    dpTable f ε p q s ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ / (Real.exp ε + (s : ℝ) - 1))).choose

/-- The selected block count `optimalSPRBlockCount` lies in $[1, \ell]$ and attains
`optimalSPRValue`. -/
theorem optimalSPRBlockCount_mem_and_eq {k ℓ : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) :
    (1 ≤ optimalSPRBlockCount f ε p q hk hℓ1 ∧ optimalSPRBlockCount f ε p q hk hℓ1 ≤ ℓ) ∧
      dpTable f ε p q (optimalSPRBlockCount f ε p q hk hℓ1) ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ /
        (Real.exp ε + (optimalSPRBlockCount f ε p q hk hℓ1 : ℝ) - 1) =
        optimalSPRValue f ε p q hk hℓ1 := by
  have hspec := (Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr hℓ1) (fun s ↦
    dpTable f ε p q s ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ /
      (Real.exp ε + (s : ℝ) - 1))).choose_spec
  exact ⟨Finset.mem_Icc.mp hspec.1, hspec.2.symm⟩

/-- Optimal LR-contiguous partition $\pi^\star$ of $\mathrm{Fin}\,k$ recovered by dynamic
programming traceback at `optimalSPRBlockCount`. -/
noncomputable def optimalSPRPartition {k ℓ : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    LRPartition k (optimalSPRBlockCount f ε p q hk hℓ1) :=
  let hb := (optimalSPRBlockCount_mem_and_eq f ε p q hk hℓ1).1
  castLRPartition (Nat.sub_add_cancel hk)
    (tracebackPrefixPartition f ε p q (optimalSPRBlockCount f ε p q hk hℓ1)
      ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ hb.1
      (by change _ ≤ k - 1 + 1; rw [Nat.sub_add_cancel hk]; exact hb.2.trans hℓk))

/-- Optimal SPR mechanism $Q^{\pi^\star}$ on the LR-sorted alphabet $\mathrm{Fin}\,k$ produced by
dynamic programming. -/
noncomputable def optimalSPRChannel {k ℓ : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    Fin k → Fin (optimalSPRBlockCount f ε p q hk hℓ1) → ℝ :=
  sprChannel ε (optimalSPRPartition f ε p q hk hℓ1 hℓk)

/-- Unfolding formula for `Papers.arxiv_2606_07443.optimalSPRChannel`. -/
lemma optimalSPRChannel_def {k ℓ : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    optimalSPRChannel f ε p q hk hℓ1 hℓk =
      sprChannel ε (optimalSPRPartition f ε p q hk hℓ1 hℓk) := by rfl

/-- The SPR channel `optimalSPRChannel` belongs to `ldpChannelSet` for $\varepsilon \ge 0$. -/
theorem optimalSPRChannel_mem_ldpChannelSet {k ℓ : ℕ} (f : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (p q : Fin k → ℝ) (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    optimalSPRChannel f ε p q hk hℓ1 hℓk ∈
      ldpChannelSet (Fin k) (Fin (optimalSPRBlockCount f ε p q hk hℓ1)) ε :=
  sprChannel_mem_ldpChannelSet hk hε (optimalSPRPartition f ε p q hk hℓ1 hℓk)

/-- Dynamic programming output `optimalSPRChannel` achieves exact utility `optimalSPRValue`. -/
theorem discreteFDiv_optimalSPRChannel_eq {k ℓ : ℕ} (f : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (p : Fin k → ℝ) {q : Fin k → ℝ} (hq : IsProbDist q)
    (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    discreteFDiv f (pushforwardDist (optimalSPRChannel f ε p q hk hℓ1 hℓk) p)
      (pushforwardDist (optimalSPRChannel f ε p q hk hℓ1 hℓk) q) =
      optimalSPRValue f ε p q hk hℓ1 := by
  rw [optimalSPRChannel_def, discreteFDiv_sprChannel_eq_sum_colScore hk f hε p hq,
    ← rawPrefixPartitionScore_full hk f ε p q (optimalSPRPartition f ε p q hk hℓ1 hℓk)]
  dsimp only [optimalSPRPartition]
  rw [castLRPartition_symm, rawPrefixPartitionScore_tracebackPrefixPartition,
    (optimalSPRBlockCount_mem_and_eq f ε p q hk hℓ1).2]

/-- `optimalSPRChannel` maximizes $D_f((Q^\pi)^\top p \| (Q^\pi)^\top q)$ across all block counts
$1 \le s \le \ell$ and all LR-contiguous partitions $\pi \in \mathrm{LRPartition}\,k\,s$. -/
theorem discreteFDiv_sprChannel_le_optimalSPRChannel {k ℓ s : ℕ} (f : ℝ → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (p : Fin k → ℝ) {q : Fin k → ℝ} (hq : IsProbDist q)
    (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hs1 : 1 ≤ s) (hsℓ : s ≤ ℓ)
    (π : LRPartition k s) :
    discreteFDiv f (pushforwardDist (sprChannel ε π) p) (pushforwardDist (sprChannel ε π) q) ≤
      discreteFDiv f (pushforwardDist (optimalSPRChannel f ε p q hk hℓ1 hℓk) p)
        (pushforwardDist (optimalSPRChannel f ε p q hk hℓ1 hℓk) q) := by
  rw [discreteFDiv_optimalSPRChannel_eq f hε p hq hk hℓ1 hℓk, optimalSPRValue_def]
  exact (max_spr_utility_eq_dp hk hℓ1 hℓk f hε p hq).2 ⟨s, hs1, hsℓ, π, rfl⟩

/-- Likelihood-ratio sorting permutation $\sigma : \mathrm{Fin}\,k \simeq \mathrm{Fin}\,k$
ordering indices by nondecreasing normalized ratio $p_i / (p_i + q_i)$. -/
noncomputable def lrSortEquiv {k : ℕ} (p q : Fin k → ℝ) : Fin k ≃ Fin k :=
  Tuple.sort (fun i : Fin k ↦ p i / (p i + q i))

/-- Unfolding formula for `Papers.arxiv_2606_07443.lrSortEquiv`. -/
lemma lrSortEquiv_def {k : ℕ} (p q : Fin k → ℝ) :
    lrSortEquiv p q = Tuple.sort (fun i : Fin k ↦ p i / (p i + q i)) := by rfl

/-- Relabeling two probability distributions $p, q$ on $\mathrm{Fin}\,k$ along `lrSortEquiv p q`
produces probability distributions in nondecreasing likelihood-ratio order (`IsLRSorted`). -/
theorem isLRSorted_comp_lrSortEquiv {k : ℕ} {p q : Fin k → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    IsProbDist (p ∘ lrSortEquiv p q) ∧ IsProbDist (q ∘ lrSortEquiv p q) ∧
      IsLRSorted (p ∘ lrSortEquiv p q) (q ∘ lrSortEquiv p q) := by
  set σ := lrSortEquiv p q
  have hp_s : IsProbDist (p ∘ σ) :=
    isProbDist_iff.mpr ⟨fun i ↦ hp.nonneg (σ i), (Equiv.sum_comp σ p).trans hp.sum_eq_one⟩
  have hq_s : IsProbDist (q ∘ σ) :=
    isProbDist_iff.mpr ⟨fun i ↦ hq.nonneg (σ i), (Equiv.sum_comp σ q).trans hq.sum_eq_one⟩
  refine ⟨hp_s, hq_s, isLRSorted_iff.mpr fun i j hij ↦ ?_⟩
  simp only [Function.comp_apply]
  have hmono : p (σ i) / (p (σ i) + q (σ i)) ≤ p (σ j) / (p (σ j) + q (σ j)) :=
    Tuple.monotone_sort (fun x : Fin k ↦ p x / (p x + q x)) hij.le
  rcases eq_or_lt_of_le (add_nonneg (hp.nonneg (σ i)) (hq.nonneg (σ i))) with hi0 | hi_pos
  · have hpi : p (σ i) = 0 := le_antisymm (by linarith [hq.nonneg (σ i)]) (hp.nonneg (σ i))
    have hqi : q (σ i) = 0 := le_antisymm (by linarith [hp.nonneg (σ i)]) (hq.nonneg (σ i))
    simp [hpi, hqi]
  · rcases eq_or_lt_of_le (add_nonneg (hp.nonneg (σ j)) (hq.nonneg (σ j))) with hj0 | hj_pos
    · have hpj : p (σ j) = 0 := le_antisymm (by linarith [hq.nonneg (σ j)]) (hp.nonneg (σ j))
      have hqj : q (σ j) = 0 := le_antisymm (by linarith [hp.nonneg (σ j)]) (hq.nonneg (σ j))
      rw [hpj, hqj, add_zero, div_zero] at hmono
      have hdiv0 : p (σ i) / (p (σ i) + q (σ i)) = 0 :=
        le_antisymm hmono (div_nonneg (hp.nonneg (σ i)) hi_pos.le)
      have hpi : p (σ i) = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hi_pos.ne'
      simp [hpi, hpj, hqj]
    · rw [div_le_div_iff₀ hi_pos hj_pos] at hmono
      linarith

/-- End-to-end optimal SPR mechanism on a possibly unsorted alphabet $\mathrm{Fin}\,k$, sorting by
`lrSortEquiv p q`, running the dynamic program on $(p \circ \sigma, q \circ \sigma)$, and undoing
$\sigma$ on the channel rows. -/
noncomputable def unsortedOptimalSPRChannel {k ℓ : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    Fin k →
      Fin (optimalSPRBlockCount f ε (p ∘ lrSortEquiv p q) (q ∘ lrSortEquiv p q) hk hℓ1) → ℝ :=
  fun x j ↦
    optimalSPRChannel f ε (p ∘ lrSortEquiv p q) (q ∘ lrSortEquiv p q) hk hℓ1 hℓk
      ((lrSortEquiv p q).symm x) j

/-- Unfolding formula for `Papers.arxiv_2606_07443.unsortedOptimalSPRChannel`. -/
lemma unsortedOptimalSPRChannel_def {k ℓ : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    unsortedOptimalSPRChannel f ε p q hk hℓ1 hℓk =
      fun x j ↦
        optimalSPRChannel f ε (p ∘ lrSortEquiv p q) (q ∘ lrSortEquiv p q) hk hℓ1 hℓk
          ((lrSortEquiv p q).symm x) j := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.unsortedOptimalSPRChannel`. -/
@[simp, grind =]
lemma unsortedOptimalSPRChannel_apply {k ℓ : ℕ} (f : ℝ → ℝ) (ε : ℝ) (p q : Fin k → ℝ)
    (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (x : Fin k)
    (j : Fin (optimalSPRBlockCount f ε (p ∘ lrSortEquiv p q) (q ∘ lrSortEquiv p q) hk hℓ1)) :
    unsortedOptimalSPRChannel f ε p q hk hℓ1 hℓk x j =
      optimalSPRChannel f ε (p ∘ lrSortEquiv p q) (q ∘ lrSortEquiv p q) hk hℓ1 hℓk
        ((lrSortEquiv p q).symm x) j := by rfl

/-- `unsortedOptimalSPRChannel` belongs to `ldpChannelSet` for $\varepsilon \ge 0$, induces the
same output marginals as `optimalSPRChannel` on the sorted distributions, and attains
`optimalSPRValue` on $(p \circ \sigma, q \circ \sigma)$. -/
theorem discreteFDiv_unsortedOptimalSPRChannel_eq {k ℓ : ℕ} (f : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (p : Fin k → ℝ) {q : Fin k → ℝ} (hq : IsProbDist q)
    (hk : 0 < k) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    let σ := lrSortEquiv p q
    unsortedOptimalSPRChannel f ε p q hk hℓ1 hℓk ∈
      ldpChannelSet (Fin k)
        (Fin (optimalSPRBlockCount f ε (p ∘ σ) (q ∘ σ) hk hℓ1)) ε ∧
      pushforwardDist (unsortedOptimalSPRChannel f ε p q hk hℓ1 hℓk) p =
        pushforwardDist (optimalSPRChannel f ε (p ∘ σ) (q ∘ σ) hk hℓ1 hℓk) (p ∘ σ) ∧
      pushforwardDist (unsortedOptimalSPRChannel f ε p q hk hℓ1 hℓk) q =
        pushforwardDist (optimalSPRChannel f ε (p ∘ σ) (q ∘ σ) hk hℓ1 hℓk) (q ∘ σ) ∧
      discreteFDiv f (pushforwardDist (unsortedOptimalSPRChannel f ε p q hk hℓ1 hℓk) p)
        (pushforwardDist (unsortedOptimalSPRChannel f ε p q hk hℓ1 hℓk) q) =
        optimalSPRValue f ε (p ∘ σ) (q ∘ σ) hk hℓ1 := by
  intro σ
  have hQ_opt := optimalSPRChannel_mem_ldpChannelSet f hε (p ∘ σ) (q ∘ σ) hk hℓ1 hℓk
  rw [mem_ldpChannelSet_iff, isLDPChannel_iff] at hQ_opt
  have hmem : unsortedOptimalSPRChannel f ε p q hk hℓ1 hℓk ∈
      ldpChannelSet (Fin k) (Fin (optimalSPRBlockCount f ε (p ∘ σ) (q ∘ σ) hk hℓ1)) ε :=
    mem_ldpChannelSet_iff.mpr ⟨fun x ↦ hQ_opt.1 (σ.symm x),
      isLDPChannel_iff.mpr fun x x' j ↦ hQ_opt.2 (σ.symm x) (σ.symm x') j⟩
  have hpush : ∀ r : Fin k → ℝ,
      pushforwardDist (unsortedOptimalSPRChannel f ε p q hk hℓ1 hℓk) r =
        pushforwardDist (optimalSPRChannel f ε (p ∘ σ) (q ∘ σ) hk hℓ1 hℓk) (r ∘ σ) := by
    intro r; ext j
    simp only [pushforwardDist_apply, unsortedOptimalSPRChannel_apply, Function.comp_apply]
    rw [← Equiv.sum_comp σ]; simp [σ]
  have hq_s : IsProbDist (q ∘ σ) :=
    isProbDist_iff.mpr ⟨fun i ↦ hq.nonneg (σ i), (Equiv.sum_comp σ q).trans hq.sum_eq_one⟩
  refine ⟨hmem, hpush p, hpush q, ?_⟩
  rw [hpush p, hpush q, discreteFDiv_optimalSPRChannel_eq f hε (p ∘ σ) hq_s hk hℓ1 hℓk]

/-- Finite set of active dynamic programming table states
$\{(s, i) \in [1, \ell] \times \mathrm{Fin}\,k : s \le i + 1\}$. -/
def dpStateFinset (ℓ k : ℕ) : Finset (ℕ × Fin k) :=
  (Finset.Icc 1 ℓ ×ˢ Finset.univ).filter (fun si ↦ si.1 ≤ si.2.1 + 1)

/-- Unfolding formula for `Papers.arxiv_2606_07443.dpStateFinset`. -/
lemma dpStateFinset_def (ℓ k : ℕ) :
    dpStateFinset ℓ k =
      (Finset.Icc 1 ℓ ×ˢ Finset.univ).filter (fun si ↦ si.1 ≤ si.2.1 + 1) := by rfl

/-- Total number of split-point transitions evaluated when filling the dynamic programming table
`dpTable` up to budget $\ell$ on alphabet size $k$. -/
def dpTransitionCount (ℓ k : ℕ) : ℕ :=
  ∑ si ∈ dpStateFinset ℓ k, if 2 ≤ si.1 then (Finset.Ico (si.1 - 2) si.2.1).card else 0

/-- Unfolding formula for `Papers.arxiv_2606_07443.dpTransitionCount`. -/
lemma dpTransitionCount_def (ℓ k : ℕ) :
    dpTransitionCount ℓ k =
      ∑ si ∈ dpStateFinset ℓ k, if 2 ≤ si.1 then (Finset.Ico (si.1 - 2) si.2.1).card else 0 := by
  rfl

/-- Number of scalar entries stored in the two cumulative prefix-sum arrays $(P_m)_{m=0}^k$ and
$(Q_m)_{m=0}^k$. -/
def dpPrefixSpaceCount (k : ℕ) : ℕ := 2 * (k + 1)

/-- Unfolding formula for `Papers.arxiv_2606_07443.dpPrefixSpaceCount`. -/
lemma dpPrefixSpaceCount_def (k : ℕ) : dpPrefixSpaceCount k = 2 * (k + 1) := by rfl

/-- Upper-bound split-point budget $(s^\star - 1) k$ across the $s^\star - 1$ recursive steps of
`tracebackPrefixPartition`. -/
def tracebackSplitCount (sStar k : ℕ) : ℕ := (sStar - 1) * k

/-- Unfolding formula for `Papers.arxiv_2606_07443.tracebackSplitCount`. -/
lemma tracebackSplitCount_def (sStar k : ℕ) : tracebackSplitCount sStar k = (sStar - 1) * k := by
  rfl

/-- Runtime and space complexity bounds for the exact SPR dynamic program: for $1 \le \ell \le k$,
the DP state table uses at most $\ell k$ states (total space $\le 5 \ell k$ with prefix sums),
table fill evaluates at most $\ell k^2$ transitions (sharply $2 \cdot \mathrm{dpTransitionCount}
\le \ell k^2$) with $O(1)$ prefix-sum arithmetic per transition, traceback checks at most $\ell k$
split points, and the unconstrained case $\ell = k$ uses $\le k^2$ states and $\le k^3$
transitions. -/
theorem dp_runtime_and_space_bounds {ℓ k : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) :
    (dpStateFinset ℓ k).card ≤ ℓ * k ∧
      (dpStateFinset ℓ k).card + dpPrefixSpaceCount k ≤ 5 * (ℓ * k) ∧
      2 * dpTransitionCount ℓ k ≤ ℓ * k ^ 2 ∧
      dpTransitionCount ℓ k ≤ ℓ * k ^ 2 ∧
      (∀ sStar : ℕ, 1 ≤ sStar → sStar ≤ ℓ → tracebackSplitCount sStar k ≤ ℓ * k) ∧
      (dpStateFinset k k).card ≤ k ^ 2 ∧
      dpTransitionCount k k ≤ k ^ 3 := by
  have hk1 : 1 ≤ k := le_trans hℓ1 hℓk
  have hstate_le : ∀ m n : ℕ, 1 ≤ m → (dpStateFinset m n).card ≤ m * n := by
    intro m n hm1
    rw [dpStateFinset_def]
    calc
      ((Finset.Icc 1 m ×ˢ (Finset.univ : Finset (Fin n))).filter _).card
          ≤ (Finset.Icc 1 m ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_filter_le _ _
      _ = (Finset.Icc 1 m).card * (Finset.univ : Finset (Fin n)).card := Finset.card_product _ _
      _ = m * n := by simp [Nat.card_Icc, show m + 1 - 1 = m by omega]
  have hcard_ℓk : (dpStateFinset ℓ k).card ≤ ℓ * k := hstate_le ℓ k hℓ1
  have hcard_kk : (dpStateFinset k k).card ≤ k ^ 2 := by simpa [sq] using hstate_le k k hk1
  have hspace : (dpStateFinset ℓ k).card + dpPrefixSpaceCount k ≤ 5 * (ℓ * k) := by
    rw [dpPrefixSpaceCount_def]; nlinarith [Nat.le_mul_of_pos_left k hℓ1]
  have htrans_two : ∀ m n : ℕ, 1 ≤ m → 2 * dpTransitionCount m n ≤ m * n ^ 2 := by
    intro m n _
    rw [dpTransitionCount_def, dpStateFinset_def]
    have hsub : ∑ si ∈ (Finset.Icc 1 m ×ˢ (Finset.univ : Finset (Fin n))).filter
          (fun si ↦ si.1 ≤ si.2.1 + 1),
          (if 2 ≤ si.1 then (Finset.Ico (si.1 - 2) si.2.1).card else 0) ≤
        ∑ si ∈ Finset.Icc 1 m ×ˢ (Finset.univ : Finset (Fin n)), si.2.1 := by
      refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
        (Finset.sum_le_sum fun si _ ↦ ?_)
      split_ifs
      · simp only [Nat.card_Ico]; omega
      · exact Nat.zero_le _
    have hprod : ∑ si ∈ Finset.Icc 1 m ×ˢ (Finset.univ : Finset (Fin n)), si.2.1 =
        m * ∑ i : Fin n, i.1 := by
      rw [Finset.sum_product]; simp [Finset.sum_const, Nat.card_Icc]
    have hfin_sum : 2 * ∑ i : Fin n, i.1 ≤ n ^ 2 := by
      have hrange : (∑ i : Fin n, i.1) = ∑ j ∈ Finset.range n, j :=
        Fin.sum_univ_eq_sum_range id n
      rw [hrange, mul_comm, Finset.sum_range_id_mul_two]
      rcases n with _ | n'
      · simp
      · simp only [Nat.add_sub_cancel]; nlinarith
    calc
      2 * ∑ si ∈ (Finset.Icc 1 m ×ˢ (Finset.univ : Finset (Fin n))).filter
            (fun si ↦ si.1 ≤ si.2.1 + 1),
            (if 2 ≤ si.1 then (Finset.Ico (si.1 - 2) si.2.1).card else 0)
        ≤ 2 * (m * ∑ i : Fin n, i.1) := by linarith
      _ = m * (2 * ∑ i : Fin n, i.1) := by ring
      _ ≤ m * n ^ 2 := Nat.mul_le_mul_left m hfin_sum
  have h2t : 2 * dpTransitionCount ℓ k ≤ ℓ * k ^ 2 := htrans_two ℓ k hℓ1
  have ht_kk : dpTransitionCount k k ≤ k ^ 3 := by
    have h2tk := htrans_two k k hk1
    have hpow : k * k ^ 2 = k ^ 3 := by ring
    omega
  refine ⟨hcard_ℓk, hspace, h2t, by omega, fun sStar _ hsℓ ↦ ?_, hcard_kk, ht_kk⟩
  rw [tracebackSplitCount_def]
  exact Nat.mul_le_mul_right k (le_trans (Nat.sub_le sStar 1) hsℓ)

end TracebackAndComplexity

end Papers.arxiv_2606_07443
