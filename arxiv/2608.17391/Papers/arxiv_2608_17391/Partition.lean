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

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2608_17391.NestedEntropy

/-!
# Candidate Scale Boundaries, Multiscale Object Partitions, and Positive Scale Invariance

For an ordered nonnegative measure $\mu : \mathrm{Fin}\,N \to \mathbb{R}$, local transitions of the
incremental nested entropy profile from nondecreasing ($E_i \ge E_{i-1}$) to strictly decreasing
($E_{i+1} < E_i$) across a strict sorted-measure gap ($m_{(i)} < m_{(i+1)}$) define the SPINE-C
candidate boundary set $\mathcal{C} \subseteq \{2, \ldots, N - 1\}$. Any retained boundary set
$\mathcal{B} \subseteq \{1, \ldots, N - 1\}$ partitions the object system $\mathrm{Fin}\,N$ via
the inverse of the stable sorting permutation into $|\mathcal{B}| + 1$ nonempty pairwise disjoint
scale strata, returning a single unresolved stratum when $\mathcal{C} = \emptyset$. Both the
candidate ranks and the induced object partition are invariant under positive scalar rescaling
$\mu \mapsto \alpha \mu$ ($\alpha > 0$).

## Main declarations

- **Candidate scale boundaries and local structural positivity**:
  `InformationTheory.IsCandidateBoundary`, `InformationTheory.candidateSet`,
  `InformationTheory.candidateSet_eq_empty_of_lt_three`,
  `InformationTheory.nestedEntropy_pos_of_mem_candidateSet`,
  `InformationTheory.one_lt_entropyEffectiveSize_of_mem_candidateSet`,
  `InformationTheory.entropyEffectiveScale_pos_of_mem_candidateSet`,
  `InformationTheory.prefixSum_pred_pos_of_mem_candidateSet`,
  `InformationTheory.sortedMeasure_pred_pos_of_mem_candidateSet`,
  `InformationTheory.incomingMassFrac_mem_Ioo_of_mem_candidateSet`.
- **Lower/upper object cuts and multiscale `Finpartition` strata**:
  `InformationTheory.lowerObjectSet`, `InformationTheory.upperObjectSet`,
  `InformationTheory.boundaryEndpoint`, `InformationTheory.boundaryEndpoint_strictMono`,
  `InformationTheory.rankStratum`, `InformationTheory.objectStratum`,
  `InformationTheory.spineStratum`, `InformationTheory.objectFinpartition`,
  `InformationTheory.spinePartition`, `InformationTheory.spinePartition_of_candidateSet_eq_empty`.
- **Full positive scale invariance**:
  `InformationTheory.isCandidateBoundary_smul_pos`, `InformationTheory.candidateSet_smul_pos`,
  `InformationTheory.objectStratum_smul_pos`, `InformationTheory.spinePartition_smul_pos`,
  `InformationTheory.positive_scale_invariance`.

## Source correspondence

In `main.tex` ( and
):
-  and  (SPINE-C candidate scale boundary set and
  positivity of the preceding entropy-effective state):
  `IsCandidateBoundary`, `candidateSet`, `mem_candidateSet`, `candidateSet_eq_empty_of_lt_three`,
  `candidateSet_subset_Ico`, `candidateSet_subset_Icc`, `two_le_of_mem_candidateSet`,
  `lt_card_of_mem_candidateSet`, `three_le_card_of_mem_candidateSet`,
  `nestedEntropy_pos_of_mem_candidateSet`, `prefixSum_pos_of_mem_candidateSet`,
  `one_lt_entropyEffectiveSize_of_mem_candidateSet`,
  `entropyEffectiveScale_pos_of_mem_candidateSet`, `prefixSum_pred_pos_of_mem_candidateSet`,
  `sortedMeasure_pred_pos_of_mem_candidateSet`, `incomingMassFrac_mem_Ioo_of_mem_candidateSet`.
-  (lower/upper object split at a boundary rank, consecutive ordered strata
  between $b_0 = 0 < b_1 < \cdots < b_K < b_{K+1} = N$, object-level partition, and single
  unresolved scale when $K = 0$):
  `lowerObjectSet`, `upperObjectSet`, `boundaryEndpoint`, `boundaryEndpoint_strictMono`,
  `rankStratum`, `objectStratum`, `spineStratum`, `objectStratum_nonempty`,
  `pairwise_disjoint_objectStratum`, `injective_objectStratum`, `biUnion_objectStratum`,
  `objectFinpartition`, `card_parts_objectFinpartition`, `spinePartition`,
  `card_parts_spinePartition`, `spinePartition_of_candidateSet_eq_empty`.
-  (invariance of nested entropy profile, candidate boundary ranks,
  and induced multiscale object partition under positive rescaling $\alpha > 0$):
  `lowerObjectSet_smul_pos`, `upperObjectSet_smul_pos`, `isCandidateBoundary_smul_pos`,
  `candidateSet_smul_pos`, `objectStratum_smul_pos`, `spineStratum_smul_pos`,
  `objectFinpartition_smul_pos`, `spinePartition_smul_pos`, `positive_scale_invariance`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Function

namespace InformationTheory

/-! ### Candidate scale boundaries and local structural positivity -/

/-- Rank $i$ ($2 \le i < N$, matching $1$-based rank $i \in \{2, \ldots, N - 1\}$) is a candidate
scale boundary of $\mu : \mathrm{Fin}\,N \to \mathbb{R}$ when $E_{i-1} \le E_i$,
$E_{i+1} < E_i$, and the sorted measure strictly increases across the break
($m_{(i-1)} < m_{(i)}$ in $0$-based indexing). -/
def IsCandidateBoundary {N : ℕ} (μ : Fin N → ℝ) (i : ℕ) : Prop :=
  ∃ (hi2 : 2 ≤ i) (hiN : i < N),
    nestedEntropy μ (i - 1) ≤ nestedEntropy μ i ∧
      nestedEntropy μ (i + 1) < nestedEntropy μ i ∧
      sortedMeasure μ ⟨i - 1, by omega⟩ < sortedMeasure μ ⟨i, by omega⟩

/-- Definitional unfolding of `IsCandidateBoundary`. -/
lemma isCandidateBoundary_def {N : ℕ} (μ : Fin N → ℝ) (i : ℕ) :
    IsCandidateBoundary μ i =
      ∃ (hi2 : 2 ≤ i) (hiN : i < N),
        nestedEntropy μ (i - 1) ≤ nestedEntropy μ i ∧
          nestedEntropy μ (i + 1) < nestedEntropy μ i ∧
          sortedMeasure μ ⟨i - 1, by omega⟩ < sortedMeasure μ ⟨i, by omega⟩ := rfl

/-- Characterization of `IsCandidateBoundary μ i`. -/
@[simp, grind =]
lemma isCandidateBoundary_iff {N : ℕ} {μ : Fin N → ℝ} {i : ℕ} :
    IsCandidateBoundary μ i ↔
      ∃ (hi2 : 2 ≤ i) (hiN : i < N),
        nestedEntropy μ (i - 1) ≤ nestedEntropy μ i ∧
          nestedEntropy μ (i + 1) < nestedEntropy μ i ∧
          sortedMeasure μ ⟨i - 1, by omega⟩ < sortedMeasure μ ⟨i, by omega⟩ := Iff.rfl

/-- Finite set $\mathcal{C} \subseteq \{2, \ldots, N - 1\}$ of all entropy-supported candidate
scale boundary ranks of $\mu : \mathrm{Fin}\,N \to \mathbb{R}$. -/
def candidateSet {N : ℕ} (μ : Fin N → ℝ) : Finset ℕ :=
  by classical exact (Finset.Ico 2 N).filter (IsCandidateBoundary μ)

/-- Definitional unfolding of `candidateSet`. -/
lemma candidateSet_def {N : ℕ} (μ : Fin N → ℝ) :
    candidateSet μ = by classical exact (Finset.Ico 2 N).filter (IsCandidateBoundary μ) := rfl

/-- Rank $i$ belongs to `candidateSet μ` if and only if `IsCandidateBoundary μ i` holds. -/
@[simp, grind =]
lemma mem_candidateSet {N : ℕ} {μ : Fin N → ℝ} {i : ℕ} :
    i ∈ candidateSet μ ↔ IsCandidateBoundary μ i := by
  classical
  rw [candidateSet_def, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.choose, h.choose_spec.choose⟩, h⟩⟩

/-- Every candidate boundary rank lies in $\mathrm{Finset.Ico}\,2\,N$. -/
lemma candidateSet_subset_Ico {N : ℕ} (μ : Fin N → ℝ) :
    candidateSet μ ⊆ Finset.Ico 2 N := by
  intro i hi
  obtain ⟨hi2, hiN, _⟩ := mem_candidateSet.mp hi
  exact Finset.mem_Ico.mpr ⟨hi2, hiN⟩

/-- For $N < 3$, the candidate boundary set is empty. -/
@[simp]
theorem candidateSet_eq_empty_of_lt_three {N : ℕ} (μ : Fin N → ℝ) (hN : N < 3) :
    candidateSet μ = ∅ := by
  ext i
  simp only [mem_candidateSet, isCandidateBoundary_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hi2, hiN, _⟩
  omega

/-- For $N \ge 3$, every candidate boundary rank lies in $\{2, \ldots, N - 1\}$. -/
theorem candidateSet_subset_Icc {N : ℕ} (μ : Fin N → ℝ) (hN : 3 ≤ N) :
    candidateSet μ ⊆ Finset.Icc 2 (N - 1) := by
  intro i hi
  obtain ⟨hi2, hiN⟩ := Finset.mem_Ico.mp (candidateSet_subset_Ico μ hi)
  have hN_pos : 0 < N := lt_of_lt_of_le (by decide : 0 < 3) hN
  exact Finset.mem_Icc.mpr ⟨hi2, (Nat.lt_iff_le_pred hN_pos).mp hiN⟩

/-- Every candidate boundary rank $b \in \mathcal{C}$ satisfies $2 \le b$. -/
theorem two_le_of_mem_candidateSet {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hb : b ∈ candidateSet μ) : 2 ≤ b :=
  (mem_candidateSet.mp hb).choose

/-- Every candidate boundary rank $b \in \mathcal{C}$ satisfies $b < N$. -/
theorem lt_card_of_mem_candidateSet {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hb : b ∈ candidateSet μ) : b < N :=
  (mem_candidateSet.mp hb).choose_spec.choose

/-- Existence of a candidate boundary $b \in \mathcal{C}$ implies $3 \le N$. -/
theorem three_le_card_of_mem_candidateSet {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hb : b ∈ candidateSet μ) : 3 ≤ N := by
  have hb2 := two_le_of_mem_candidateSet hb
  have hbN := lt_card_of_mem_candidateSet hb
  omega

/-- At any candidate boundary $b \in \mathcal{C}$ of a nonnegative measure $\mu \ge 0$, the nested
entropy $E_b$ is strictly positive (since an entropy decline $E_{b+1} < E_b$ cannot occur from a
zero-entropy prefix). -/
theorem nestedEntropy_pos_of_mem_candidateSet {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) :
    0 < nestedEntropy μ b := by
  obtain ⟨hb2, hbN, _, hE_drop, _⟩ := mem_candidateSet.mp hb
  rcases (nestedEntropy_nonneg (n := b) hμ).eq_or_lt with hE0 | hEpos
  · have hinc := entropyIncrement_nonneg_of_nestedEntropy_pred_eq_zero (n := b + 1) hμ
      (by omega) (by omega) hE0.symm
    rw [entropyIncrement_def, Nat.add_sub_cancel] at hinc
    linarith
  · exact hEpos

/-- At any candidate boundary $b \in \mathcal{C}$ of a nonnegative measure $\mu \ge 0$, the
cumulative prefix sum $S_b$ is strictly positive. -/
theorem prefixSum_pos_of_mem_candidateSet {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) :
    0 < prefixSum μ b := by
  rcases (prefixSum_nonneg hμ b).eq_or_lt with hS0 | hSpos
  · have hE0 := nestedEntropy_of_prefixSum_eq_zero hS0.symm
    linarith [nestedEntropy_pos_of_mem_candidateSet hμ hb]
  · exact hSpos

/-- At any candidate boundary $b \in \mathcal{C}$ of a nonnegative measure $\mu \ge 0$, the
entropy-effective size satisfies $1 < N_{\mathrm{eff}}(b)$. -/
theorem one_lt_entropyEffectiveSize_of_mem_candidateSet {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) :
    1 < entropyEffectiveSize μ b := by
  rw [entropyEffectiveSize_def]
  exact Real.one_lt_rpow (by norm_num) (nestedEntropy_pos_of_mem_candidateSet hμ hb)

/-- At any candidate boundary $b \in \mathcal{C}$ of a nonnegative measure $\mu \ge 0$, the
entropy-effective scale $a_{\mathrm{eff}}(b)$ is strictly positive. -/
theorem entropyEffectiveScale_pos_of_mem_candidateSet {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) :
    0 < entropyEffectiveScale μ b :=
  entropyEffectiveScale_pos (prefixSum_pos_of_mem_candidateSet hμ hb)

/-- At any candidate boundary $b \in \mathcal{C}$ of a nonnegative measure $\mu \ge 0$, the
preceding cumulative prefix sum $S_{b-1}$ is strictly positive. -/
theorem prefixSum_pred_pos_of_mem_candidateSet {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) :
    0 < prefixSum μ (b - 1) := by
  have hb2 := two_le_of_mem_candidateSet hb
  have hbN := lt_card_of_mem_candidateSet hb
  have hb_lt : b - 1 < N := by omega
  rcases (prefixSum_nonneg hμ (b - 1)).eq_or_lt with hS0 | hSpos
  · have hSb_pos := prefixSum_pos_of_mem_candidateSet hμ hb
    have hSb_eq : prefixSum μ b = sortedMeasure μ ⟨b - 1, hb_lt⟩ := by
      have hsucc := prefixSum_succ μ hb_lt
      rw [show b - 1 + 1 = b by omega, ← hS0, zero_add] at hsucc
      exact hsucc
    have hmem : (⟨b - 1, hb_lt⟩ : Fin N) ∈ prefixIndices N b := by
      simp only [mem_prefixIndices]
      omega
    have hE0 : nestedEntropy μ b = 0 :=
      (nestedEntropy_eq_zero_iff hμ hSb_pos).mpr ⟨⟨b - 1, hb_lt⟩, hmem, hSb_eq.symm⟩
    linarith [nestedEntropy_pos_of_mem_candidateSet hμ hb]
  · exact hSpos

/-- At any candidate boundary $b \in \mathcal{C}$ of a nonnegative measure $\mu \ge 0$, the
terminal lower-prefix sorted value $m_{(b-1)}$ is strictly positive. -/
theorem sortedMeasure_pred_pos_of_mem_candidateSet {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) :
    0 < sortedMeasure μ ⟨b - 1, by have := lt_card_of_mem_candidateSet hb; omega⟩ := by
  have hSprev := prefixSum_pred_pos_of_mem_candidateSet hμ hb
  have hb_lt : b - 1 < N := by have := lt_card_of_mem_candidateSet hb; omega
  by_contra hm_le
  push Not at hm_le
  have hall0 : ∀ j ∈ prefixIndices N (b - 1), sortedMeasure μ j = 0 := fun j hj ↦ by
    have hj_le : j ≤ ⟨b - 1, hb_lt⟩ := Fin.mk_le_mk.mpr (mem_prefixIndices.mp hj).le
    exact le_antisymm ((monotone_sortedMeasure μ hj_le).trans hm_le) (hμ (Tuple.sort μ j))
  have hS0 : prefixSum μ (b - 1) = 0 := Finset.sum_eq_zero hall0
  linarith

/-- At any candidate boundary $b \in \mathcal{C}$ of a nonnegative measure $\mu \ge 0$, the
normalized incoming mass fraction $q_b = m_{(b-1)} / S_b$ lies strictly in $(0, 1)$. -/
theorem incomingMassFrac_mem_Ioo_of_mem_candidateSet {N : ℕ} {μ : Fin N → ℝ} {b : ℕ}
    (hμ : ∀ i, 0 ≤ μ i) (hb : b ∈ candidateSet μ) :
    incomingMassFrac μ b ∈ Set.Ioo 0 1 := by
  have hb2 := two_le_of_mem_candidateSet hb
  have hbN := lt_card_of_mem_candidateSet hb
  have hb1 : 1 ≤ b := by omega
  have hb_lt : b - 1 < N := by omega
  have hSb := prefixSum_pos_of_mem_candidateSet hμ hb
  have hSprev := prefixSum_pred_pos_of_mem_candidateSet hμ hb
  have hm_pos := sortedMeasure_pred_pos_of_mem_candidateSet hμ hb
  have hSb_eq : prefixSum μ b = prefixSum μ (b - 1) + sortedMeasure μ ⟨b - 1, hb_lt⟩ := by
    have hsucc := prefixSum_succ μ hb_lt
    rwa [show b - 1 + 1 = b by omega] at hsucc
  rw [incomingMassFrac_of_pos hb1 hbN.le hSb, Set.mem_Ioo, div_lt_one hSb]
  exact ⟨div_pos hm_pos hSb, by linarith⟩

/-! ### Lower/upper object cuts and multiscale strata -/

/-- Set of objects in $\mathrm{Fin}\,N$ occupying the first $b$ positions under the stable sorting
permutation $\mathrm{Tuple.sort}\,\mu$. -/
def lowerObjectSet {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) : Finset (Fin N) :=
  (prefixIndices N b).map (Tuple.sort μ).toEmbedding

/-- Definitional unfolding of `lowerObjectSet`. -/
lemma lowerObjectSet_def {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) :
    lowerObjectSet μ b = (prefixIndices N b).map (Tuple.sort μ).toEmbedding := rfl

/-- Complementary set of objects in $\mathrm{Fin}\,N$ lying strictly above rank $b$ under the
stable sorting permutation $\mathrm{Tuple.sort}\,\mu$. -/
def upperObjectSet {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) : Finset (Fin N) :=
  Finset.univ \ lowerObjectSet μ b

/-- Definitional unfolding of `upperObjectSet`. -/
lemma upperObjectSet_def {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) :
    upperObjectSet μ b = Finset.univ \ lowerObjectSet μ b := rfl

/-- Object $i \in \mathrm{Fin}\,N$ belongs to `lowerObjectSet μ b` iff its sorted position
$(\mathrm{Tuple.sort}\,\mu)^{-1}(i)$ is strictly less than $b$. -/
@[simp, grind =]
lemma mem_lowerObjectSet_iff {N : ℕ} {μ : Fin N → ℝ} {b : ℕ} {i : Fin N} :
    i ∈ lowerObjectSet μ b ↔ ((Tuple.sort μ).symm i).val < b := by
  rw [lowerObjectSet_def, Finset.mem_map_equiv, mem_prefixIndices]

/-- Object $i \in \mathrm{Fin}\,N$ belongs to `upperObjectSet μ b` iff its sorted position
$(\mathrm{Tuple.sort}\,\mu)^{-1}(i)$ is at least $b$. -/
@[simp, grind =]
lemma mem_upperObjectSet_iff {N : ℕ} {μ : Fin N → ℝ} {b : ℕ} {i : Fin N} :
    i ∈ upperObjectSet μ b ↔ b ≤ ((Tuple.sort μ).symm i).val := by
  rw [upperObjectSet_def, Finset.mem_sdiff, mem_lowerObjectSet_iff]
  simp

/-- For $b \le N$, the lower object set at rank $b$ has cardinality $b$. -/
theorem card_lowerObjectSet_of_le {N b : ℕ} (μ : Fin N → ℝ) (hb : b ≤ N) :
    (lowerObjectSet μ b).card = b := by
  rw [lowerObjectSet_def, Finset.card_map, card_prefixIndices_of_le hb]

/-- The lower and upper object sets at any rank $b$ are disjoint. -/
theorem disjoint_lowerObjectSet_upperObjectSet {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) :
    Disjoint (lowerObjectSet μ b) (upperObjectSet μ b) := by
  rw [upperObjectSet_def]
  exact disjoint_sdiff_self_right

/-- The lower and upper object sets at any rank $b$ cover $\mathrm{Fin}\,N$. -/
theorem lowerObjectSet_union_upperObjectSet {N : ℕ} (μ : Fin N → ℝ) (b : ℕ) :
    lowerObjectSet μ b ∪ upperObjectSet μ b = Finset.univ := by
  rw [upperObjectSet_def]
  exact Finset.union_sdiff_of_subset (Finset.subset_univ _)

/-- Positive scalar rescaling $\alpha \cdot \mu$ preserves `lowerObjectSet` at every rank $b$. -/
@[simp]
theorem lowerObjectSet_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (b : ℕ) :
    lowerObjectSet (α • μ) b = lowerObjectSet μ b := by
  rw [lowerObjectSet_def, lowerObjectSet_def, tuple_sort_smul_pos hα]

/-- Positive scalar rescaling $\alpha \cdot \mu$ preserves `upperObjectSet` at every rank $b$. -/
@[simp]
theorem upperObjectSet_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (b : ℕ) :
    upperObjectSet (α • μ) b = upperObjectSet μ b := by
  rw [upperObjectSet_def, upperObjectSet_def, lowerObjectSet_smul_pos hα]

/-- Augmented boundary sequence $b_0, b_1, \ldots, b_K, b_{K+1}$ associated to a finite boundary
set $B \subseteq \mathbb{N}$ of size $K = |B|$, with $b_0 = 0$, $b_1 < \cdots < b_K$ the elements
of $B$ in increasing order, and $b_k = N$ for $k > K$. -/
def boundaryEndpoint (N : ℕ) (B : Finset ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0
  else if hk : k - 1 < (B.sort (· ≤ ·)).length then (B.sort (· ≤ ·))[k - 1]
  else N

/-- Definitional unfolding of `boundaryEndpoint`. -/
lemma boundaryEndpoint_def (N : ℕ) (B : Finset ℕ) (k : ℕ) :
    boundaryEndpoint N B k =
      if k = 0 then 0
      else if hk : k - 1 < (B.sort (· ≤ ·)).length then (B.sort (· ≤ ·))[k - 1]
      else N := rfl

/-- The initial augmented endpoint is $b_0 = 0$. -/
@[simp]
lemma boundaryEndpoint_zero (N : ℕ) (B : Finset ℕ) :
    boundaryEndpoint N B 0 = 0 := rfl

/-- The terminal augmented endpoint at $K + 1 = |B| + 1$ is $b_{K+1} = N$. -/
@[simp]
lemma boundaryEndpoint_card_add_one (N : ℕ) (B : Finset ℕ) :
    boundaryEndpoint N B (B.card + 1) = N := by
  rw [boundaryEndpoint_def, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel,
    dite_eq_right (by rw [Finset.length_sort]; exact lt_irrefl _)]

/-- When $1 \le N$ and every boundary $b \in B$ satisfies $1 \le b < N$, the augmented endpoints
$b_0 < b_1 < \cdots < b_{|B|+1}$ are strictly increasing on $\{0, \ldots, |B| + 1\}$. -/
theorem boundaryEndpoint_strictMono {N : ℕ} {B : Finset ℕ}
    (hN : 1 ≤ N) (hB : ∀ b ∈ B, 1 ≤ b ∧ b < N) {k₁ k₂ : ℕ}
    (hk12 : k₁ < k₂) (hk2 : k₂ ≤ B.card + 1) :
    boundaryEndpoint N B k₁ < boundaryEndpoint N B k₂ := by
  have hlen : (B.sort (· ≤ ·)).length = B.card := Finset.length_sort _
  have hmem_sort : ∀ idx (hidx : idx < (B.sort (· ≤ ·)).length),
      1 ≤ (B.sort (· ≤ ·))[idx] ∧ (B.sort (· ≤ ·))[idx] < N := fun idx hidx ↦
    hB _ ((B.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx))
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk1_pos
  · rw [boundaryEndpoint_zero]
    rcases eq_or_lt_of_le hk2 with rfl | hk2_lt
    · rw [boundaryEndpoint_card_add_one]
      omega
    · have hk2_idx : k₂ - 1 < (B.sort (· ≤ ·)).length := by omega
      rw [boundaryEndpoint_def, ite_eq_right (by omega), dite_eq_left hk2_idx]
      exact lt_of_lt_of_le Nat.zero_lt_one (hmem_sort (k₂ - 1) hk2_idx).1
  · have hk1_idx : k₁ - 1 < (B.sort (· ≤ ·)).length := by omega
    rw [boundaryEndpoint_def, ite_eq_right (by omega), dite_eq_left hk1_idx]
    rcases eq_or_lt_of_le hk2 with rfl | hk2_lt
    · rw [boundaryEndpoint_card_add_one]
      exact (hmem_sort (k₁ - 1) hk1_idx).2
    · have hk2_idx : k₂ - 1 < (B.sort (· ≤ ·)).length := by omega
      rw [boundaryEndpoint_def, ite_eq_right (by omega), dite_eq_left hk2_idx]
      exact List.pairwise_iff_getElem.mp B.sortedLT_sort.pairwise (k₁ - 1) (k₂ - 1)
        hk1_idx hk2_idx (by omega)

/-- Zero-based sorted rank interval $\{j \in \mathrm{Fin}\,N \mid b_k \le j < b_{k+1}\}$ of the
$k$-th scale stratum induced by a boundary set $B$. -/
def rankStratum (N : ℕ) (B : Finset ℕ) (k : Fin (B.card + 1)) : Finset (Fin N) :=
  Finset.univ.filter (fun j : Fin N ↦
    boundaryEndpoint N B k.val ≤ j.val ∧ j.val < boundaryEndpoint N B (k.val + 1))

/-- Definitional unfolding of `rankStratum`. -/
lemma rankStratum_def (N : ℕ) (B : Finset ℕ) (k : Fin (B.card + 1)) :
    rankStratum N B k =
      Finset.univ.filter (fun j : Fin N ↦
        boundaryEndpoint N B k.val ≤ j.val ∧ j.val < boundaryEndpoint N B (k.val + 1)) := rfl

/-- Membership in `rankStratum N B k` holds iff $b_k \le j < b_{k+1}$. -/
@[simp, grind =]
lemma mem_rankStratum {N : ℕ} {B : Finset ℕ} {k : Fin (B.card + 1)} {j : Fin N} :
    j ∈ rankStratum N B k ↔
      boundaryEndpoint N B k.val ≤ j.val ∧ j.val < boundaryEndpoint N B (k.val + 1) := by
  simp [rankStratum_def]

/-- The $k$-th object-level scale stratum in $\mathrm{Fin}\,N$ induced by a boundary set $B$ under
the stable sorting permutation $\mathrm{Tuple.sort}\,\mu$. -/
def objectStratum {N : ℕ} (μ : Fin N → ℝ) (B : Finset ℕ) (k : Fin (B.card + 1)) :
    Finset (Fin N) :=
  (rankStratum N B k).map (Tuple.sort μ).toEmbedding

/-- Definitional unfolding of `objectStratum`. -/
lemma objectStratum_def {N : ℕ} (μ : Fin N → ℝ) (B : Finset ℕ) (k : Fin (B.card + 1)) :
    objectStratum μ B k = (rankStratum N B k).map (Tuple.sort μ).toEmbedding := rfl

/-- The $k$-th SPINE-C object stratum induced directly by $\mathcal{B} = \mathcal{C}$. -/
def spineStratum {N : ℕ} (μ : Fin N → ℝ) (k : Fin ((candidateSet μ).card + 1)) :
    Finset (Fin N) :=
  objectStratum μ (candidateSet μ) k

/-- Definitional unfolding of `spineStratum`. -/
lemma spineStratum_def {N : ℕ} (μ : Fin N → ℝ) (k : Fin ((candidateSet μ).card + 1)) :
    spineStratum μ k = objectStratum μ (candidateSet μ) k := rfl

private lemma boundaryEndpoint_le_card {N : ℕ} [NeZero N] {B : Finset ℕ}
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b < N) {m : ℕ} (hm : m ≤ B.card + 1) :
    boundaryEndpoint N B m ≤ N := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · simp
  · exact (boundaryEndpoint_strictMono (NeZero.pos N) hB hlt le_rfl).le.trans_eq
      (boundaryEndpoint_card_add_one N B)

/-- When $N \ge 1$ and every boundary $b \in B$ satisfies $1 \le b < N$, every object stratum
`objectStratum μ B k` is nonempty. -/
theorem objectStratum_nonempty {N : ℕ} [NeZero N] (μ : Fin N → ℝ) {B : Finset ℕ}
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b < N) (k : Fin (B.card + 1)) :
    (objectStratum μ B k).Nonempty := by
  have hlt : boundaryEndpoint N B k.val < boundaryEndpoint N B (k.val + 1) :=
    boundaryEndpoint_strictMono (NeZero.pos N) hB (Nat.lt_succ_self k.val) k.isLt
  have hleN : boundaryEndpoint N B (k.val + 1) ≤ N :=
    boundaryEndpoint_le_card hB k.isLt
  have hjN : boundaryEndpoint N B k.val < N := lt_of_lt_of_le hlt hleN
  refine Finset.Nonempty.map ⟨⟨boundaryEndpoint N B k.val, hjN⟩, ?_⟩
  simp [hlt]

/-- When $N \ge 1$ and every boundary $b \in B$ satisfies $1 \le b < N$, distinct object strata
are pairwise disjoint. -/
theorem pairwise_disjoint_objectStratum {N : ℕ} [NeZero N] (μ : Fin N → ℝ) {B : Finset ℕ}
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b < N) :
    Pairwise (Disjoint on objectStratum μ B) := by
  have haux : ∀ {k₁ k₂ : Fin (B.card + 1)}, k₁ < k₂ →
      Disjoint (objectStratum μ B k₁) (objectStratum μ B k₂) := fun {k₁ k₂} hlt ↦ by
    rw [objectStratum_def, objectStratum_def, Finset.disjoint_map, Finset.disjoint_left]
    intro j hj1 hj2
    rw [mem_rankStratum] at hj1 hj2
    have hstep : boundaryEndpoint N B (k₁.val + 1) ≤ boundaryEndpoint N B k₂.val := by
      rcases eq_or_lt_of_le (by omega : k₁.val + 1 ≤ k₂.val) with heq | hstrict
      · rw [heq]
      · exact (boundaryEndpoint_strictMono (NeZero.pos N) hB hstrict k₂.isLt.le).le
    omega
  intro k₁ k₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux hlt
  · exact (haux hgt).symm

/-- When $N \ge 1$ and every boundary $b \in B$ satisfies $1 \le b < N$, the stratum map
`k ↦ objectStratum μ B k` is injective. -/
theorem injective_objectStratum {N : ℕ} [NeZero N] (μ : Fin N → ℝ) {B : Finset ℕ}
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b < N) :
    Function.Injective (objectStratum μ B) := by
  intro k₁ k₂ heq
  by_contra hne
  have hdisj : Disjoint (objectStratum μ B k₁) (objectStratum μ B k₂) :=
    pairwise_disjoint_objectStratum μ hB hne
  rw [heq, disjoint_self, Finset.bot_eq_empty] at hdisj
  exact (objectStratum_nonempty μ hB k₂).ne_empty hdisj

private lemma card_rankStratum {N : ℕ} [NeZero N] {B : Finset ℕ}
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b < N) (k : Fin (B.card + 1)) :
    (rankStratum N B k).card =
      boundaryEndpoint N B (k.val + 1) - boundaryEndpoint N B k.val := by
  set L := boundaryEndpoint N B k.val
  set R := boundaryEndpoint N B (k.val + 1)
  have hRN : R ≤ N := boundaryEndpoint_le_card hB k.isLt
  have hbij : (Finset.Ico L R).attach.map
      ⟨fun x ↦ (⟨x.1, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hRN⟩ : Fin N),
        fun x y hxy ↦ Subtype.ext (Fin.mk.inj hxy)⟩ = rankStratum N B k := by
    ext j
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico,
      mem_rankStratum]
    refine ⟨fun ⟨m, hm, hmj⟩ ↦ hmj ▸ hm, fun hj ↦ ⟨j.val, hj, rfl⟩⟩
  rw [← hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]

/-- When $N \ge 1$ and every boundary $b \in B$ satisfies $1 \le b < N$, the union of all
$|B| + 1$ object strata covers $\mathrm{Fin}\,N$. -/
theorem biUnion_objectStratum {N : ℕ} [NeZero N] (μ : Fin N → ℝ) {B : Finset ℕ}
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b < N) :
    Finset.univ.biUnion (objectStratum μ B) = Finset.univ := by
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  rw [Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ pairwise_disjoint_objectStratum μ hB hne),
    Finset.card_univ, Fintype.card_fin]
  have hcards : ∑ k : Fin (B.card + 1), (objectStratum μ B k).card =
      ∑ k ∈ Finset.range (B.card + 1),
        (boundaryEndpoint N B (k + 1) - boundaryEndpoint N B k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [objectStratum_def, Finset.card_map, card_rankStratum hB k]
  have htele : ∀ m ≤ B.card + 1,
      ∑ k ∈ Finset.range m, (boundaryEndpoint N B (k + 1) - boundaryEndpoint N B k) =
        boundaryEndpoint N B m := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      have hr : r ≤ B.card + 1 := Nat.le_of_succ_le hm
      have hmono : boundaryEndpoint N B r ≤ boundaryEndpoint N B (r + 1) :=
        (boundaryEndpoint_strictMono (NeZero.pos N) hB (Nat.lt_succ_self r) hm).le
      rw [Finset.sum_range_succ, ih hr, Nat.add_sub_of_le hmono]
  rw [hcards, htele (B.card + 1) le_rfl, boundaryEndpoint_card_add_one]

/-- Finite partition of the object system $\mathrm{Fin}\,N$ into $|B| + 1$ consecutive scale strata
induced by a valid boundary set $B \subseteq \{1, \ldots, N - 1\}$. -/
def objectFinpartition {N : ℕ} [NeZero N] (μ : Fin N → ℝ) (B : Finset ℕ)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b < N) : Finpartition (Finset.univ : Finset (Fin N)) where
  parts := Finset.univ.map ⟨objectStratum μ B, injective_objectStratum μ hB⟩
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro s₁ hs₁ s₂ hs₂ hne
    rcases Finset.mem_map.mp ( Finset.mem_coe.mp hs₁ ) with ⟨k₁, _, rfl⟩
    rcases Finset.mem_map.mp ( Finset.mem_coe.mp hs₂ ) with ⟨k₂, _, rfl⟩
    exact pairwise_disjoint_objectStratum μ hB (fun hk ↦ hne (congrArg _ hk))
  sup_parts := by
    rw [Finset.sup_map, Function.id_comp, Function.Embedding.coeFn_mk, Finset.sup_eq_biUnion]
    exact biUnion_objectStratum μ hB
  bot_notMem := by
    rw [Finset.bot_eq_empty, Finset.mem_map]
    rintro ⟨k, _, hk⟩
    exact (objectStratum_nonempty μ hB k).ne_empty hk

/-- A set $S \subseteq \mathrm{Fin}\,N$ is a part of `objectFinpartition μ B hB` iff it equals
`objectStratum μ B k` for some $k \in \mathrm{Fin}\,(|B| + 1)$. -/
@[simp]
lemma mem_parts_objectFinpartition {N : ℕ} [NeZero N] {μ : Fin N → ℝ} {B : Finset ℕ}
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b < N) {S : Finset (Fin N)} :
    S ∈ (objectFinpartition μ B hB).parts ↔ ∃ k : Fin (B.card + 1), objectStratum μ B k = S := by
  simp [objectFinpartition]

/-- The induced partition `objectFinpartition μ B hB` has exactly $|B| + 1$ parts. -/
@[simp]
theorem card_parts_objectFinpartition {N : ℕ} [NeZero N] (μ : Fin N → ℝ) (B : Finset ℕ)
    (hB : ∀ b ∈ B, 1 ≤ b ∧ b < N) :
    (objectFinpartition μ B hB).parts.card = B.card + 1 := by
  simp [objectFinpartition]

/-- The direct SPINE-C multiscale partition of $\mathrm{Fin}\,N$ obtained by retaining all
entropy-supported candidate boundaries $\mathcal{B} = \mathcal{C}$. -/
def spinePartition {N : ℕ} [NeZero N] (μ : Fin N → ℝ) :
    Finpartition (Finset.univ : Finset (Fin N)) :=
  objectFinpartition μ (candidateSet μ) (fun b hb ↦
    ⟨le_trans (by decide : 1 ≤ 2) (two_le_of_mem_candidateSet hb),
      lt_card_of_mem_candidateSet hb⟩)

/-- Definitional unfolding of `spinePartition`. -/
lemma spinePartition_def {N : ℕ} [NeZero N] (μ : Fin N → ℝ) :
    spinePartition μ =
      objectFinpartition μ (candidateSet μ) (fun b hb ↦
        ⟨le_trans (by decide : 1 ≤ 2) (two_le_of_mem_candidateSet hb),
          lt_card_of_mem_candidateSet hb⟩) := rfl

/-- The SPINE-C partition has $|\mathcal{C}| + 1$ scale strata. -/
@[simp]
theorem card_parts_spinePartition {N : ℕ} [NeZero N] (μ : Fin N → ℝ) :
    (spinePartition μ).parts.card = (candidateSet μ).card + 1 := by
  rw [spinePartition_def, card_parts_objectFinpartition]

/-- When no entropy-supported candidate boundary exists ($\mathcal{C} = \emptyset$), SPINE-C
returns the indiscrete single-part partition $\{\mathrm{Finset.univ}\}$ representing one unresolved
measure scale. -/
theorem spinePartition_of_candidateSet_eq_empty {N : ℕ} [NeZero N] {μ : Fin N → ℝ}
    (hC : candidateSet μ = ∅) :
    (spinePartition μ).parts = {Finset.univ} := by
  have hcard : (spinePartition μ).parts.card = 1 := by
    rw [card_parts_spinePartition, hC, Finset.card_empty]
  obtain ⟨S, hS⟩ := Finset.card_eq_one.mp hcard
  have hsup := (spinePartition μ).sup_parts
  rw [hS, Finset.sup_singleton, id_eq] at hsup
  rw [hS, hsup]

/-! ### Positive scale invariance -/

/-- Replacing $\mu$ by $\alpha \cdot \mu$ ($\alpha > 0$) preserves candidate boundary status at
every rank $i$. -/
theorem isCandidateBoundary_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) (i : ℕ) :
    IsCandidateBoundary (α • μ) i ↔ IsCandidateBoundary μ i := by
  simp only [isCandidateBoundary_iff, nestedEntropy_smul_pos hα, sortedMeasure_smul_pos hα,
    mul_lt_mul_iff_right₀ hα]

/-- Positive scalar rescaling $\alpha \cdot \mu$ ($\alpha > 0$) leaves the candidate boundary set
$\mathcal{C}$ unchanged. -/
@[simp]
theorem candidateSet_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) :
    candidateSet (α • μ) = candidateSet μ := by
  ext i
  simp only [mem_candidateSet, isCandidateBoundary_smul_pos hα]

/-- Positive scalar rescaling $\alpha \cdot \mu$ ($\alpha > 0$) leaves every object stratum
induced by a boundary set $B$ unchanged. -/
@[simp]
theorem objectStratum_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ)
    (B : Finset ℕ) (k : Fin (B.card + 1)) :
    objectStratum (α • μ) B k = objectStratum μ B k := by
  rw [objectStratum_def, objectStratum_def, tuple_sort_smul_pos hα]

/-- Positive scalar rescaling $\alpha \cdot \mu$ ($\alpha > 0$) leaves every SPINE-C stratum
unchanged. -/
theorem spineStratum_smul_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ)
    (k : Fin ((candidateSet (α • μ)).card + 1)) :
    spineStratum (α • μ) k =
      spineStratum μ (k.cast (by rw [candidateSet_smul_pos hα])) := by
  rw [spineStratum_def, spineStratum_def, objectStratum_def, objectStratum_def,
    tuple_sort_smul_pos hα]
  congr 1
  ext j
  simp [rankStratum_def, candidateSet_smul_pos hα]

/-- Positive scalar rescaling $\alpha \cdot \mu$ ($\alpha > 0$) leaves the induced object
partition for any valid boundary set $B$ unchanged. -/
@[simp]
theorem objectFinpartition_smul_pos {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ)
    (B : Finset ℕ) (hB : ∀ b ∈ B, 1 ≤ b ∧ b < N) :
    objectFinpartition (α • μ) B hB = objectFinpartition μ B hB := by
  ext S
  simp only [mem_parts_objectFinpartition, objectStratum_smul_pos hα]

/-- Positive scalar rescaling $\alpha \cdot \mu$ ($\alpha > 0$) leaves the SPINE-C multiscale
object partition unchanged. -/
@[simp]
theorem spinePartition_smul_pos {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) :
    spinePartition (α • μ) = spinePartition μ := by
  ext S
  rw [spinePartition_def, spinePartition_def, mem_parts_objectFinpartition,
    mem_parts_objectFinpartition]
  simp_rw [← spineStratum_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k.cast (by rw [candidateSet_smul_pos hα]), (spineStratum_smul_pos hα μ k).symm⟩
  · rintro ⟨k, rfl⟩
    let k' : Fin ((candidateSet (α • μ)).card + 1) :=
      k.cast (by rw [candidateSet_smul_pos hα])
    refine ⟨k', ?_⟩
    simpa [k'] using spineStratum_smul_pos hα μ k'

/-- **Positive scale invariance**: for any $\alpha > 0$, rescaling $\mu$ to $\alpha \cdot \mu$
leaves the nested entropy profile, all candidate boundary ranks, and the induced multiscale object
partition unchanged. -/
theorem positive_scale_invariance {N : ℕ} [NeZero N] {α : ℝ} (hα : 0 < α) (μ : Fin N → ℝ) :
    (∀ n, nestedEntropy (α • μ) n = nestedEntropy μ n) ∧
      candidateSet (α • μ) = candidateSet μ ∧
      spinePartition (α • μ) = spinePartition μ :=
  ⟨nestedEntropy_smul_pos hα μ, candidateSet_smul_pos hα μ, spinePartition_smul_pos hα μ⟩

end InformationTheory

end
