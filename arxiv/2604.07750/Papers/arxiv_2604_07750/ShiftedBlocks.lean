module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chatchawan Panraksa, "A finite-sample
   Borel--Cantelli inequality under $m$-dependence", arXiv:2604.07750,
   https://arxiv.org/abs/2604.07750, DOI: https://doi.org/10.1016/j.spl.2026.110775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07750.MDependence

/-!
# Shifted Block Partitions, Second-Order Bonferroni Bounds, and Shift Multiplicities

This module formalizes the shifted length-$m$ block decompositions, their $1$-dependence under
$m$-dependent event sequences, the finite second-order Bonferroni lower bound, and the exact shift
multiplicity of local index pairs for finite-sample Borel–Cantelli inequalities:

- **Shifted block partitions and block events** (`Papers.arxiv_2604_07750.shiftedBlockIndices`,
  `Papers.arxiv_2604_07750.shiftedBlockEvent`): for any block length $m$, horizon $N$, shift $r$,
  and block index $j \ge 0$, the truncated integer block
  $I_j^{(r)} = \{k \in \{1, \dots, N\} : r + (j - 1) m + 1 \le k \le r + j m\}$ and its union event
  $B_j^{(r)} = \bigcup_{k \in I_j^{(r)}} A_k$, together with quotient characterization
  $j = \lfloor (k + m - 1 - r) / m \rfloor$ for $r < m$, vanishing for $j > N$, pairwise
  disjointness, and partition of $\{1, \dots, N\}$.
- **$1$-dependence of shifted block events**
  (`Papers.arxiv_2604_07750.IsMDependentEventsOn.isMDependentEvents_shiftedBlockEvent`): whenever
  $(A_k)_{1 \le k \le N}$ is $m$-dependent on $\{1, \dots, N\}$, each $r$-shifted block sequence
  $(B_j^{(r)})_{j \ge 0}$ is $1$-dependent on $\mathbb{N}$.
- **Local pairwise intersection sums** (`Papers.arxiv_2604_07750.localPairFinset`,
  `Papers.arxiv_2604_07750.weightedLocalIntersectionSum`,
  `Papers.arxiv_2604_07750.localIntersectionSum`):
  the local index-pair finset $\{(i, \ell) \in \{1, \dots, N\}^2 : i < \ell,\; \ell - i \le m - 1\}$
  together with the exact shift-weighted overlap sum
  $\sum (1 - (\ell - i) / m)\, \mathbb{P}(A_i \cap A_\ell)$ and the unweighted overlap sum
  $T_{m - 1} = \sum \mathbb{P}(A_i \cap A_\ell)$.
- **Second-order Bonferroni bounds** (`Papers.arxiv_2604_07750.sub_sum_lt_le_measureReal_biUnion`,
  `sub_avg_sum_shiftedBlockIndices_le_avg_sum_measureReal_shiftedBlockEvent`):
  $\mathbb{P}(\bigcup_{i \in I} A_i) \ge \sum_{i \in I} \mathbb{P}(A_i) -
  \sum_{i < \ell \text{ in } I} \mathbb{P}(A_i \cap A_\ell)$ on any finite index set $I \subseteq
  \mathbb{N}$, summed across blocks and averaged over shifts $r \in \{0, \dots, m - 1\}$.
- **Exact shift multiplicity and averaged block-sum lower bounds**
  (`Papers.arxiv_2604_07750.card_filter_mem_shiftedBlockIndices_pair`,
  `Papers.arxiv_2604_07750.avg_sum_shiftedBlockIndices_inter_eq_weightedLocalIntersectionSum`,
  `Papers.arxiv_2604_07750.le_avg_sum_measureReal_shiftedBlockEvent`,
  `sub_localIntersectionSum_le_avg_sum_measureReal_shiftedBlockEvent`): every
  pair $1 \le i \le \ell \le N$ belongs to a common block in exactly $m - (\ell - i)$ shifts
  $r \in \{0, \dots, m - 1\}$, identifying the shift-averaged intra-block pairwise sum with
  `weightedLocalIntersectionSum` and yielding both the weighted and unweighted lower bounds on
  $\frac{1}{m} \sum_{r = 0}^{m - 1} \sum_{j = 0}^{N} \mathbb{P}(B_j^{(r)})$.

## Main declarations

- `Papers.arxiv_2604_07750.shiftedBlockIndices`,
  `Papers.arxiv_2604_07750.mem_shiftedBlockIndices_iff_div`,
  `Papers.arxiv_2604_07750.disjoint_shiftedBlockIndices`,
  `Papers.arxiv_2604_07750.biUnion_shiftedBlockIndices_range`
- `Papers.arxiv_2604_07750.shiftedBlockEvent`,
  `Papers.arxiv_2604_07750.biUnion_shiftedBlockEvent_range`,
  `Papers.arxiv_2604_07750.iUnion_shiftedBlockEvent`,
  `Papers.arxiv_2604_07750.measurableSet_shiftedBlockEvent`
- `Papers.arxiv_2604_07750.lt_natAbs_sub_of_mem_shiftedBlockIndices`,
  `Papers.arxiv_2604_07750.IsMDependentEventsOn.isMDependentEvents_shiftedBlockEvent`,
  `Papers.arxiv_2604_07750.IsMDependentEvents.isMDependentEvents_shiftedBlockEvent`
- `Papers.arxiv_2604_07750.localPairFinset`,
  `Papers.arxiv_2604_07750.weightedLocalIntersectionSum`,
  `Papers.arxiv_2604_07750.localIntersectionSum`,
  `Papers.arxiv_2604_07750.weightedLocalIntersectionSum_le_localIntersectionSum`
- `Papers.arxiv_2604_07750.sub_sum_lt_le_measureReal_biUnion`,
  `Papers.arxiv_2604_07750.sub_sum_shiftedBlockIndices_le_sum_measureReal_shiftedBlockEvent`,
  `Papers.arxiv_2604_07750.sub_avg_sum_shiftedBlockIndices_le_avg_sum_measureReal_shiftedBlockEvent`
- `Papers.arxiv_2604_07750.card_filter_mem_shiftedBlockIndices_pair`,
  `Papers.arxiv_2604_07750.sum_shiftedBlockIndices_pairs_eq`,
  `Papers.arxiv_2604_07750.avg_sum_shiftedBlockIndices_inter_eq_weightedLocalIntersectionSum`,
  `Papers.arxiv_2604_07750.le_avg_sum_measureReal_shiftedBlockEvent`,
  `Papers.arxiv_2604_07750.sub_localIntersectionSum_le_avg_sum_measureReal_shiftedBlockEvent`,
  `Papers.arxiv_2604_07750.exists_lt_le_sum_measureReal_shiftedBlockEvent`

## Source correspondence

- Chatchawan Panraksa, *"A finite-sample Borel–Cantelli inequality under $m$-dependence"*,
  `arXiv:2604.07750v1`:
  - Section 3.1 (`Second-order correction via shifted blocks`), Theorem 4, Step 1 (shifted block
    partitions $I_j^{(r)}$, block events $B_j^{(r)}$, and $1$-dependence, lines 334–352):
    `Papers.arxiv_2604_07750.shiftedBlockIndices`, `Papers.arxiv_2604_07750.shiftedBlockEvent`,
    `Papers.arxiv_2604_07750.disjoint_shiftedBlockIndices`,
    `Papers.arxiv_2604_07750.biUnion_shiftedBlockIndices_range`,
    `Papers.arxiv_2604_07750.iUnion_shiftedBlockEvent`,
    `Papers.arxiv_2604_07750.lt_natAbs_sub_of_mem_shiftedBlockIndices`,
    `Papers.arxiv_2604_07750.IsMDependentEventsOn.isMDependentEvents_shiftedBlockEvent`.
  - Section 3.1, Theorem 4, Step 3 (second-order Bonferroni inside blocks and Eq. (3),
    lines 379–396):
    `Papers.arxiv_2604_07750.sub_sum_lt_le_measureReal_biUnion`,
    `Papers.arxiv_2604_07750.sub_sum_lt_le_measureReal_shiftedBlockEvent`,
    `Papers.arxiv_2604_07750.sub_sum_shiftedBlockIndices_le_sum_measureReal_shiftedBlockEvent`,
    `sub_avg_sum_shiftedBlockIndices_le_avg_sum_measureReal_shiftedBlockEvent`.
  - Section 3.1, Theorem 4, Step 4 (pair-counting across shifted partitions and Eq. (4),
    lines 399–416) and local overlap sum $T_{m-1}$ (lines 324–329 and 452–456):
    `Papers.arxiv_2604_07750.localPairFinset`,
    `Papers.arxiv_2604_07750.weightedLocalIntersectionSum`,
    `Papers.arxiv_2604_07750.localIntersectionSum`,
    `Papers.arxiv_2604_07750.card_filter_mem_shiftedBlockIndices_pair`,
    `Papers.arxiv_2604_07750.avg_sum_shiftedBlockIndices_inter_eq_weightedLocalIntersectionSum`,
    `Papers.arxiv_2604_07750.avg_sum_shiftedBlockIndices_inter_le_localIntersectionSum`,
    `Papers.arxiv_2604_07750.le_avg_sum_measureReal_shiftedBlockEvent`,
    `Papers.arxiv_2604_07750.sub_localIntersectionSum_le_avg_sum_measureReal_shiftedBlockEvent`.
-/

@[expose] public section

open Finset MeasureTheory Set

namespace Papers.arxiv_2604_07750

/-! ### Shifted block index sets and block union events -/

section ShiftedBlockIndices

/-- The $j$-th $r$-shifted length-$m$ block of indices inside $\{1, \dots, N\}$, defined with
integer endpoints $r + (j - 1) m + 1 \le k \le r + j m$ so that $j = 0$ is handled without
truncated natural subtraction. -/
def shiftedBlockIndices (m N r j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun (k : ℕ) ↦
    (r : ℤ) + ((j : ℤ) - 1) * (m : ℤ) + 1 ≤ (k : ℤ) ∧
      (k : ℤ) ≤ (r : ℤ) + (j : ℤ) * (m : ℤ)

/-- Definitional expansion of `shiftedBlockIndices`. -/
theorem shiftedBlockIndices_def (m N r j : ℕ) :
    shiftedBlockIndices m N r j =
      (Finset.Icc 1 N).filter fun (k : ℕ) ↦
        (r : ℤ) + ((j : ℤ) - 1) * (m : ℤ) + 1 ≤ (k : ℤ) ∧
          (k : ℤ) ≤ (r : ℤ) + (j : ℤ) * (m : ℤ) :=
  rfl

/-- Membership characterization for `shiftedBlockIndices` (in integer strict lower-bound normal
form). -/
@[simp, grind =]
theorem mem_shiftedBlockIndices {m N r j k : ℕ} :
    k ∈ shiftedBlockIndices m N r j ↔
      (1 ≤ k ∧ k ≤ N) ∧
        (r : ℤ) + ((j : ℤ) - 1) * (m : ℤ) < (k : ℤ) ∧
          (k : ℤ) ≤ (r : ℤ) + (j : ℤ) * (m : ℤ) := by
  simp [shiftedBlockIndices_def]

/-- Closed-endpoint integer inequality characterization of membership in `shiftedBlockIndices`. -/
theorem mem_shiftedBlockIndices_iff_le {m N r j k : ℕ} :
    k ∈ shiftedBlockIndices m N r j ↔
      (1 ≤ k ∧ k ≤ N) ∧
        (r : ℤ) + ((j : ℤ) - 1) * (m : ℤ) + 1 ≤ (k : ℤ) ∧
          (k : ℤ) ≤ (r : ℤ) + (j : ℤ) * (m : ℤ) := by
  rw [mem_shiftedBlockIndices]
  omega

/-- Every shifted block `shiftedBlockIndices m N r j` is a subset of `Finset.Icc 1 N`. -/
theorem shiftedBlockIndices_subset_Icc (m N r j : ℕ) :
    shiftedBlockIndices m N r j ⊆ Finset.Icc 1 N :=
  Finset.filter_subset _ _

/-- Coercion to `Set ℕ` sends `shiftedBlockIndices m N r j` into `Set.Icc 1 N`. -/
theorem coe_shiftedBlockIndices_subset_Icc (m N r j : ℕ) :
    (shiftedBlockIndices m N r j : Set ℕ) ⊆ Set.Icc 1 N := by
  intro k hk
  exact Finset.mem_Icc.mp (shiftedBlockIndices_subset_Icc m N r j hk)

/-- When the block length is `0`, every shifted block `shiftedBlockIndices 0 N r j` is empty. -/
@[simp]
theorem shiftedBlockIndices_zero_left (N r j : ℕ) :
    shiftedBlockIndices 0 N r j = ∅ := by
  ext k
  simp only [mem_shiftedBlockIndices, Nat.cast_zero, mul_zero, add_zero, Finset.notMem_empty,
    iff_false]
  omega

/-- When the horizon `N` is `0`, every shifted block `shiftedBlockIndices m 0 r j` is empty. -/
@[simp]
theorem shiftedBlockIndices_zero_N (m r j : ℕ) :
    shiftedBlockIndices m 0 r j = ∅ := by
  ext k
  simp only [mem_shiftedBlockIndices, Finset.notMem_empty, iff_false]
  omega

/-- At shift `r = 0` and block `j = 0`, `shiftedBlockIndices m N 0 0` is always empty. -/
@[simp]
theorem shiftedBlockIndices_zero_zero (m N : ℕ) :
    shiftedBlockIndices m N 0 0 = ∅ := by
  ext k
  simp only [mem_shiftedBlockIndices, Nat.cast_zero, zero_mul, add_zero, Finset.notMem_empty,
    iff_false]
  omega

/-- For `r ≤ m`, the initial shifted block `shiftedBlockIndices m N r 0` equals
`Finset.Icc 1 (min r N)`. -/
theorem shiftedBlockIndices_zero {m N r : ℕ} (hr : r ≤ m) :
    shiftedBlockIndices m N r 0 = Finset.Icc 1 (min r N) := by
  ext k
  simp only [mem_shiftedBlockIndices, Nat.cast_zero, zero_sub, neg_one_mul, zero_mul, add_zero,
    Finset.mem_Icc]
  omega

/-- For any `j : ℕ`, the `(j + 1)`-st shifted block `shiftedBlockIndices m N r (j + 1)` equals
`Finset.Icc (r + j * m + 1) (min N (r + (j + 1) * m))`. -/
theorem shiftedBlockIndices_succ (m N r j : ℕ) :
    shiftedBlockIndices m N r (j + 1) =
      Finset.Icc (r + j * m + 1) (min N (r + (j + 1) * m)) := by
  ext k
  simp only [mem_shiftedBlockIndices_iff_le, Finset.mem_Icc]
  push_cast
  rw [add_sub_cancel_right]
  refine ⟨fun ⟨⟨_, hkN⟩, hlo, hhi⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact_mod_cast hlo
  · exact le_min hkN (by exact_mod_cast hhi)
  · omega
  · exact le_trans hhi (min_le_left _ _)
  · exact_mod_cast hlo
  · exact_mod_cast le_trans hhi (min_le_right _ _)

/-- Quotient characterization of `shiftedBlockIndices`: for `r < m`, an index `k` lies in
`shiftedBlockIndices m N r j` if and only if `k ∈ Finset.Icc 1 N` and
`j = (k + m - 1 - r) / m`. -/
theorem mem_shiftedBlockIndices_iff_div {m N r j k : ℕ} (hr : r < m) :
    k ∈ shiftedBlockIndices m N r j ↔
      k ∈ Finset.Icc 1 N ∧ j = (k + m - 1 - r) / m := by
  rw [mem_shiftedBlockIndices_iff_le, Finset.mem_Icc]
  have hm : 0 < m := by omega
  refine ⟨fun ⟨hk, hlo, hhi⟩ ↦ ⟨hk, ?_⟩, fun ⟨hk, hj⟩ ↦ ⟨hk, ?_⟩⟩
  · have hx_cast : ((k + m - 1 - r : ℕ) : ℤ) = (k : ℤ) + (m : ℤ) - 1 - (r : ℤ) := by omega
    have h1 : j ≤ (k + m - 1 - r) / m := by
      rw [Nat.le_div_iff_mul_le hm]
      have h1z : ((j * m : ℕ) : ℤ) ≤ ((k + m - 1 - r : ℕ) : ℤ) := by
        rw [hx_cast]
        push_cast
        linarith
      exact_mod_cast h1z
    have h2 : (k + m - 1 - r) / m < j + 1 := by
      rw [Nat.div_lt_iff_lt_mul hm]
      have h2z : ((k + m - 1 - r : ℕ) : ℤ) + 1 ≤ (((j + 1) * m : ℕ) : ℤ) := by
        rw [hx_cast]
        push_cast
        linarith
      have h2n : (k + m - 1 - r) + 1 ≤ (j + 1) * m := by exact_mod_cast h2z
      omega
    omega
  · have hx_cast : ((k + m - 1 - r : ℕ) : ℤ) = (k : ℤ) + (m : ℤ) - 1 - (r : ℤ) := by omega
    have h1n : j * m ≤ k + m - 1 - r := hj ▸ Nat.div_mul_le_self _ _
    have h2n : (k + m - 1 - r) + 1 ≤ (j + 1) * m :=
      hj ▸ Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _))
    have h1z : ((j * m : ℕ) : ℤ) ≤ ((k + m - 1 - r : ℕ) : ℤ) := by exact_mod_cast h1n
    have h2z : ((k + m - 1 - r : ℕ) : ℤ) + 1 ≤ (((j + 1) * m : ℕ) : ℤ) := by
      exact_mod_cast h2n
    rw [hx_cast] at h1z h2z
    push_cast at h1z h2z
    constructor <;> linarith

/-- Bounded block support: whenever `N < j`, `shiftedBlockIndices m N r j` is empty. -/
theorem shiftedBlockIndices_eq_empty_of_gt {m N r j : ℕ} (hj : N < j) :
    shiftedBlockIndices m N r j = ∅ := by
  ext k
  simp only [mem_shiftedBlockIndices_iff_le, Finset.notMem_empty, iff_false]
  rintro ⟨⟨_, hkN⟩, hlo, hhi⟩
  rcases eq_zero_or_pos m with rfl | hm
  · simp at hlo hhi
    omega
  · have hj1 : (N : ℤ) ≤ (j : ℤ) - 1 := by omega
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by omega
    have hmul : (N : ℤ) ≤ ((j : ℤ) - 1) * (m : ℤ) := by nlinarith
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
    have hkN' : (k : ℤ) ≤ (N : ℤ) := by exact_mod_cast hkN
    linarith

/-- Distinct block indices `j₁ ≠ j₂` have disjoint shifted index blocks
`shiftedBlockIndices m N r j₁` and `shiftedBlockIndices m N r j₂`. -/
theorem disjoint_shiftedBlockIndices {m N r j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (shiftedBlockIndices m N r j₁) (shiftedBlockIndices m N r j₂) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_shiftedBlockIndices_iff_le] at hk₁ hk₂
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hj : (0 : ℤ) ≤ (j₂ : ℤ) - 1 - (j₁ : ℤ) := by omega
    have hmul : (0 : ℤ) ≤ ((j₂ : ℤ) - 1 - (j₁ : ℤ)) * (m : ℤ) := mul_nonneg hj hm0
    linarith [hk₁.2.2, hk₂.2.1]
  · have hj : (0 : ℤ) ≤ (j₁ : ℤ) - 1 - (j₂ : ℤ) := by omega
    have hmul : (0 : ℤ) ≤ ((j₁ : ℤ) - 1 - (j₂ : ℤ)) * (m : ℤ) := mul_nonneg hj hm0
    linarith [hk₂.2.2, hk₁.2.1]

/-- For fixed `m, N, r`, the family `shiftedBlockIndices m N r` is pairwise disjoint on any index
set `S : Set ℕ`. -/
theorem pairwiseDisjoint_shiftedBlockIndices (m N r : ℕ) (S : Set ℕ) :
    S.PairwiseDisjoint (shiftedBlockIndices m N r) :=
  fun _ _ _ _ hne ↦ disjoint_shiftedBlockIndices hne

/-- For `r < m`, the blocks `shiftedBlockIndices m N r j` over `j ∈ Finset.range (N + 1)` partition
`Finset.Icc 1 N`. -/
theorem biUnion_shiftedBlockIndices_range {m N r : ℕ} (hr : r < m) :
    (Finset.range (N + 1)).biUnion (shiftedBlockIndices m N r) = Finset.Icc 1 N := by
  ext k
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_shiftedBlockIndices_iff_div hr]
  refine ⟨fun ⟨_, _, hk, _⟩ ↦ hk, fun hk ↦ ?_⟩
  refine ⟨(k + m - 1 - r) / m, ?_, hk, rfl⟩
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < m), Nat.add_mul, Nat.one_mul]
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
  have hNm : N ≤ N * m := Nat.le_mul_of_pos_right N (by omega)
  omega

/-- Summing a function across the shifted blocks `shiftedBlockIndices m N r j` for
`j ∈ Finset.range (N + 1)` recovers the sum over `Finset.Icc 1 N` whenever `r < m`. -/
theorem sum_shiftedBlockIndices_range {β : Type*} [AddCommMonoid β]
    {m N r : ℕ} (hr : r < m) (f : ℕ → β) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ shiftedBlockIndices m N r j, f k) =
      ∑ k ∈ Finset.Icc 1 N, f k := by
  rw [← Finset.sum_biUnion (pairwiseDisjoint_shiftedBlockIndices m N r _),
    biUnion_shiftedBlockIndices_range hr]

/-- The $j$-th $r$-shifted block union event $B_j^{(r)} = \bigcup_{k \in I_j^{(r)}} A_k$. -/
def shiftedBlockEvent {Ω : Type*} (A : ℕ → Set Ω) (m N r j : ℕ) : Set Ω :=
  ⋃ k ∈ shiftedBlockIndices m N r j, A k

/-- Definitional expansion of `shiftedBlockEvent`. -/
theorem shiftedBlockEvent_def {Ω : Type*} (A : ℕ → Set Ω) (m N r j : ℕ) :
    shiftedBlockEvent A m N r j = ⋃ k ∈ shiftedBlockIndices m N r j, A k :=
  rfl

/-- Membership characterization for `shiftedBlockEvent`. -/
@[simp, grind =]
theorem mem_shiftedBlockEvent {Ω : Type*} {A : ℕ → Set Ω} {m N r j : ℕ} {ω : Ω} :
    ω ∈ shiftedBlockEvent A m N r j ↔ ∃ k ∈ shiftedBlockIndices m N r j, ω ∈ A k := by
  simp [shiftedBlockEvent_def]

/-- When `m = 0`, every shifted block event `shiftedBlockEvent A 0 N r j` is empty. -/
@[simp]
theorem shiftedBlockEvent_zero_left {Ω : Type*} (A : ℕ → Set Ω) (N r j : ℕ) :
    shiftedBlockEvent A 0 N r j = ∅ := by
  simp [shiftedBlockEvent_def]

/-- When `N = 0`, every shifted block event `shiftedBlockEvent A m 0 r j` is empty. -/
@[simp]
theorem shiftedBlockEvent_zero_N {Ω : Type*} (A : ℕ → Set Ω) (m r j : ℕ) :
    shiftedBlockEvent A m 0 r j = ∅ := by
  simp [shiftedBlockEvent_def]

/-- At shift `r = 0` and block `j = 0`, `shiftedBlockEvent A m N 0 0` is empty. -/
@[simp]
theorem shiftedBlockEvent_zero_zero {Ω : Type*} (A : ℕ → Set Ω) (m N : ℕ) :
    shiftedBlockEvent A m N 0 0 = ∅ := by
  simp [shiftedBlockEvent_def]

/-- Bounded block support for events: whenever `N < j`, `shiftedBlockEvent A m N r j` is empty. -/
theorem shiftedBlockEvent_eq_empty_of_gt {Ω : Type*} (A : ℕ → Set Ω)
    {m N r j : ℕ} (hj : N < j) :
    shiftedBlockEvent A m N r j = ∅ := by
  rw [shiftedBlockEvent_def, shiftedBlockIndices_eq_empty_of_gt hj]
  simp

/-- Because `shiftedBlockEvent A m N r j` is empty for `j > N`, its countable union over `j : ℕ`
coincides with its finite union over `Finset.range (N + 1)`. -/
theorem iUnion_shiftedBlockEvent_eq_biUnion_range {Ω : Type*} (A : ℕ → Set Ω) (m N r : ℕ) :
    (⋃ j : ℕ, shiftedBlockEvent A m N r j) =
      ⋃ j ∈ Finset.range (N + 1), shiftedBlockEvent A m N r j := by
  ext ω
  simp only [Set.mem_iUnion, Finset.mem_range]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩
  by_cases hle : j < N + 1
  · exact ⟨j, hle, hj⟩
  · rw [shiftedBlockEvent_eq_empty_of_gt A (by omega : N < j)] at hj
    exact False.elim hj

/-- For `r < m`, the union of `shiftedBlockEvent A m N r j` over `j ∈ Finset.range (N + 1)` equals
`⋃ k ∈ Finset.Icc 1 N, A k`. -/
theorem biUnion_shiftedBlockEvent_range {Ω : Type*} (A : ℕ → Set Ω)
    {m N r : ℕ} (hr : r < m) :
    (⋃ j ∈ Finset.range (N + 1), shiftedBlockEvent A m N r j) =
      ⋃ k ∈ Finset.Icc 1 N, A k := by
  simp only [shiftedBlockEvent_def, ← Finset.set_biUnion_biUnion,
    biUnion_shiftedBlockIndices_range hr]

/-- For `r < m`, the countable union `⋃ j : ℕ, shiftedBlockEvent A m N r j` equals
`⋃ k ∈ Finset.Icc 1 N, A k`. -/
theorem iUnion_shiftedBlockEvent {Ω : Type*} (A : ℕ → Set Ω)
    {m N r : ℕ} (hr : r < m) :
    (⋃ j : ℕ, shiftedBlockEvent A m N r j) = ⋃ k ∈ Finset.Icc 1 N, A k := by
  rw [iUnion_shiftedBlockEvent_eq_biUnion_range, biUnion_shiftedBlockEvent_range A hr]

/-- De Morgan complement form of `biUnion_shiftedBlockEvent_range`: for `r < m`, intersecting the
complements `(shiftedBlockEvent A m N r j)ᶜ` over `j ∈ Finset.range (N + 1)` recovers
`⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ`. -/
theorem biInter_compl_shiftedBlockEvent_range {Ω : Type*} (A : ℕ → Set Ω)
    {m N r : ℕ} (hr : r < m) :
    (⋂ j ∈ Finset.range (N + 1), (shiftedBlockEvent A m N r j)ᶜ) =
      ⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ := by
  rw [← Set.compl_iUnion₂, biUnion_shiftedBlockEvent_range A hr, Set.compl_iUnion₂]

/-- De Morgan complement form of `iUnion_shiftedBlockEvent`: for `r < m`, intersecting the
complements `(shiftedBlockEvent A m N r j)ᶜ` over all `j : ℕ` recovers
`⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ`. -/
theorem iInter_compl_shiftedBlockEvent {Ω : Type*} (A : ℕ → Set Ω)
    {m N r : ℕ} (hr : r < m) :
    (⋂ j : ℕ, (shiftedBlockEvent A m N r j)ᶜ) = ⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ := by
  rw [← Set.compl_iUnion, iUnion_shiftedBlockEvent A hr, Set.compl_iUnion₂]

/-- Measurability of `shiftedBlockEvent A m N r j` when `A k` is measurable for all
`k ∈ Finset.Icc 1 N`. -/
theorem measurableSet_shiftedBlockEvent {Ω : Type*} [MeasurableSpace Ω]
    {A : ℕ → Set Ω} {m N : ℕ} (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) (r j : ℕ) :
    MeasurableSet (shiftedBlockEvent A m N r j) :=
  (shiftedBlockIndices m N r j).measurableSet_biUnion fun k hk ↦
    hA k (shiftedBlockIndices_subset_Icc m N r j hk)

end ShiftedBlockIndices

/-! ### $1$-dependence of shifted block events -/

section OneDependence

/-- Any two indices `k₁ ∈ shiftedBlockIndices m N r j₁` and `k₂ ∈ shiftedBlockIndices m N r j₂` from
blocks separated by `1 < |j₁ - j₂|` satisfy `m < |k₁ - k₂|`. -/
theorem lt_natAbs_sub_of_mem_shiftedBlockIndices {m N r j₁ j₂ k₁ k₂ : ℕ}
    (hj : 1 < ((j₁ : ℤ) - (j₂ : ℤ)).natAbs)
    (hk₁ : k₁ ∈ shiftedBlockIndices m N r j₁)
    (hk₂ : k₂ ∈ shiftedBlockIndices m N r j₂) :
    m < ((k₁ : ℤ) - (k₂ : ℤ)).natAbs := by
  rw [mem_shiftedBlockIndices_iff_le] at hk₁ hk₂
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
  rcases ( by omega : j₁ + 2 ≤ j₂ ∨ j₂ + 2 ≤ j₁ ) with h12 | h21
  · have hj_gap : (1 : ℤ) ≤ (j₂ : ℤ) - 1 - (j₁ : ℤ) := by omega
    have hmul : (m : ℤ) ≤ ((j₂ : ℤ) - 1 - (j₁ : ℤ)) * (m : ℤ) := by nlinarith
    have hdiff : (m : ℤ) + 1 ≤ (k₂ : ℤ) - (k₁ : ℤ) := by linarith [hk₁.2.2, hk₂.2.1]
    omega
  · have hj_gap : (1 : ℤ) ≤ (j₁ : ℤ) - 1 - (j₂ : ℤ) := by omega
    have hmul : (m : ℤ) ≤ ((j₁ : ℤ) - 1 - (j₂ : ℤ)) * (m : ℤ) := by nlinarith
    have hdiff : (m : ℤ) + 1 ≤ (k₁ : ℤ) - (k₂ : ℤ) := by linarith [hk₂.2.2, hk₁.2.1]
    omega

/-- If `A` is $m$-dependent on `Set.Icc 1 N` under `P`, then for every shift `r : ℕ`, the shifted
block event sequence `shiftedBlockEvent A m N r` is globally $1$-dependent under `P`. -/
theorem IsMDependentEventsOn.isMDependentEvents_shiftedBlockEvent
    {Ω : Type*} {_mΩ : MeasurableSpace Ω} {m N : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    (hmdep : IsMDependentEventsOn (Set.Icc 1 N) m A P) (r : ℕ) :
    IsMDependentEvents 1 (shiftedBlockEvent A m N r) P := by
  rw [← isMDependentEventsOn_univ]
  exact hmdep.biUnion_blocks (fun j _ ↦ coe_shiftedBlockIndices_subset_Icc m N r j)
    fun _ _ _ _ hj _ hk₁ _ hk₂ ↦ lt_natAbs_sub_of_mem_shiftedBlockIndices hj hk₁ hk₂

/-- If `A` is globally $m$-dependent under `P`, then for every horizon `N` and shift `r`, the
shifted block event sequence `shiftedBlockEvent A m N r` is globally $1$-dependent under `P`. -/
theorem IsMDependentEvents.isMDependentEvents_shiftedBlockEvent
    {Ω : Type*} {_mΩ : MeasurableSpace Ω} {m : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    (hmdep : IsMDependentEvents m A P) (N r : ℕ) :
    IsMDependentEvents 1 (shiftedBlockEvent A m N r) P :=
  (hmdep.on (Set.Icc 1 N)).isMDependentEvents_shiftedBlockEvent r

end OneDependence

/-! ### Local pairwise intersection finsets and sums -/

section LocalIntersectionSum

/-- The finite set of ordered local index pairs `(i, ℓ)` satisfying `1 ≤ i < ℓ ≤ N` and
`(ℓ : ℤ) - (i : ℤ) ≤ (m : ℤ) - 1` (guarded in `ℤ` so `m = 0` and `m = 1` both yield `∅`). -/
def localPairFinset (m N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun (p : ℕ × ℕ) ↦
    p.1 < p.2 ∧ (p.2 : ℤ) - (p.1 : ℤ) ≤ (m : ℤ) - 1

/-- Definitional expansion of `localPairFinset`. -/
theorem localPairFinset_def (m N : ℕ) :
    localPairFinset m N =
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun (p : ℕ × ℕ) ↦
        p.1 < p.2 ∧ (p.2 : ℤ) - (p.1 : ℤ) ≤ (m : ℤ) - 1 :=
  rfl

/-- Membership characterization for `localPairFinset`. -/
@[simp, grind =]
theorem mem_localPairFinset {m N : ℕ} {p : ℕ × ℕ} :
    p ∈ localPairFinset m N ↔
      1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ N ∧ (p.2 : ℤ) - (p.1 : ℤ) ≤ (m : ℤ) - 1 := by
  simp only [localPairFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- Natural-subtraction characterization of membership in `localPairFinset m N` (valid for all
`m : ℕ` because `p.1 < p.2` forces `1 ≤ p.2 - p.1`). -/
theorem mem_localPairFinset_iff_tsub {m N : ℕ} {p : ℕ × ℕ} :
    p ∈ localPairFinset m N ↔
      1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ N ∧ p.2 - p.1 ≤ m - 1 := by
  rw [mem_localPairFinset]
  omega

/-- Absolute-difference characterization of membership in `localPairFinset m N`. -/
theorem mem_localPairFinset_iff_natAbs {m N : ℕ} {p : ℕ × ℕ} :
    p ∈ localPairFinset m N ↔
      1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ N ∧ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs ≤ m - 1 := by
  rw [mem_localPairFinset]
  omega

/-- `localPairFinset m N` written as a product filter with natural-number gap `p.2 - p.1 ≤ m - 1`.
-/
theorem localPairFinset_eq_filter_tsub (m N : ℕ) :
    localPairFinset m N =
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦
        p.1 < p.2 ∧ p.2 - p.1 ≤ m - 1 := by
  ext p
  simp only [mem_localPairFinset_iff_tsub, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- `localPairFinset m N` written as a product filter with absolute difference
`|p.1 - p.2| ≤ m - 1`. -/
theorem localPairFinset_eq_filter_natAbs (m N : ℕ) :
    localPairFinset m N =
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun (p : ℕ × ℕ) ↦
        p.1 < p.2 ∧ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs ≤ m - 1 := by
  ext p
  simp only [mem_localPairFinset_iff_natAbs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- At `m = 0`, `localPairFinset 0 N` is empty. -/
@[simp]
theorem localPairFinset_zero (N : ℕ) : localPairFinset 0 N = ∅ := by
  ext p
  simp only [mem_localPairFinset, Nat.cast_zero, zero_sub, Finset.notMem_empty, iff_false]
  omega

/-- At `m = 1`, `localPairFinset 1 N` is empty because `p.1 < p.2` excludes gap `≤ 0`. -/
@[simp]
theorem localPairFinset_one (N : ℕ) : localPairFinset 1 N = ∅ := by
  ext p
  simp only [mem_localPairFinset, Nat.cast_one, sub_self, Finset.notMem_empty, iff_false]
  omega

/-- At horizon `N = 0`, `localPairFinset m 0` is empty. -/
@[simp]
theorem localPairFinset_zero_right (m : ℕ) : localPairFinset m 0 = ∅ := by
  ext p
  simp only [mem_localPairFinset, Finset.notMem_empty, iff_false]
  omega

/-- At horizon `N = 1`, `localPairFinset m 1` is empty. -/
@[simp]
theorem localPairFinset_one_right (m : ℕ) : localPairFinset m 1 = ∅ := by
  ext p
  simp only [mem_localPairFinset, Finset.notMem_empty, iff_false]
  omega

/-- Monotonicity of `localPairFinset` in the dependence parameter `m₁ ≤ m₂`. -/
theorem localPairFinset_mono_left {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (N : ℕ) :
    localPairFinset m₁ N ⊆ localPairFinset m₂ N := by
  intro p hp
  rw [mem_localPairFinset] at hp ⊢
  omega

/-- Monotonicity of `localPairFinset` in the horizon `N₁ ≤ N₂`. -/
theorem localPairFinset_mono_right (m : ℕ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    localPairFinset m N₁ ⊆ localPairFinset m N₂ := by
  intro p hp
  rw [mem_localPairFinset] at hp ⊢
  omega

/-- Exact shift-weighted local pairwise intersection sum
$\sum_{1 \le i < \ell \le N,\; \ell - i \le m - 1}
(1 - (\ell - i) / m)\, \mathbb{P}(A_i \cap A_\ell)$. -/
noncomputable def weightedLocalIntersectionSum {Ω : Type*} {_mΩ : MeasurableSpace Ω} (m N : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω := by volume_tac) : ℝ :=
  ∑ p ∈ localPairFinset m N,
    (1 - ((p.2 : ℝ) - (p.1 : ℝ)) / (m : ℝ)) * P.real (A p.1 ∩ A p.2)

/-- Definitional expansion of `weightedLocalIntersectionSum`. -/
theorem weightedLocalIntersectionSum_def {Ω : Type*} {_mΩ : MeasurableSpace Ω} (m N : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω) :
    weightedLocalIntersectionSum m N A P =
      ∑ p ∈ localPairFinset m N,
        (1 - ((p.2 : ℝ) - (p.1 : ℝ)) / (m : ℝ)) * P.real (A p.1 ∩ A p.2) :=
  rfl

/-- Unweighted local pairwise intersection sum
$T_{m - 1} = \sum_{1 \le i < \ell \le N,\; \ell - i \le m - 1} \mathbb{P}(A_i \cap A_\ell)$. -/
noncomputable def localIntersectionSum {Ω : Type*} {_mΩ : MeasurableSpace Ω} (m N : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω := by volume_tac) : ℝ :=
  ∑ p ∈ localPairFinset m N, P.real (A p.1 ∩ A p.2)

/-- Definitional expansion of `localIntersectionSum`. -/
theorem localIntersectionSum_def {Ω : Type*} {_mΩ : MeasurableSpace Ω} (m N : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω) :
    localIntersectionSum m N A P = ∑ p ∈ localPairFinset m N, P.real (A p.1 ∩ A p.2) :=
  rfl

/-- At `m = 0`, `weightedLocalIntersectionSum 0 N A P` vanishes. -/
@[simp]
theorem weightedLocalIntersectionSum_zero {Ω : Type*} {_mΩ : MeasurableSpace Ω} (N : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω) :
    weightedLocalIntersectionSum 0 N A P = 0 := by
  simp [weightedLocalIntersectionSum_def]

/-- At `m = 1`, `weightedLocalIntersectionSum 1 N A P` vanishes. -/
@[simp]
theorem weightedLocalIntersectionSum_one {Ω : Type*} {_mΩ : MeasurableSpace Ω} (N : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω) :
    weightedLocalIntersectionSum 1 N A P = 0 := by
  simp [weightedLocalIntersectionSum_def]

/-- At horizon `N = 0`, `weightedLocalIntersectionSum m 0 A P` vanishes. -/
@[simp]
theorem weightedLocalIntersectionSum_zero_right {Ω : Type*} {_mΩ : MeasurableSpace Ω} (m : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω) :
    weightedLocalIntersectionSum m 0 A P = 0 := by
  simp [weightedLocalIntersectionSum_def]

/-- At horizon `N = 1`, `weightedLocalIntersectionSum m 1 A P` vanishes. -/
@[simp]
theorem weightedLocalIntersectionSum_one_right {Ω : Type*} {_mΩ : MeasurableSpace Ω} (m : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω) :
    weightedLocalIntersectionSum m 1 A P = 0 := by
  simp [weightedLocalIntersectionSum_def]

/-- At `m = 0`, `localIntersectionSum 0 N A P` vanishes. -/
@[simp]
theorem localIntersectionSum_zero {Ω : Type*} {_mΩ : MeasurableSpace Ω} (N : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω) :
    localIntersectionSum 0 N A P = 0 := by
  simp [localIntersectionSum_def]

/-- At `m = 1`, `localIntersectionSum 1 N A P` vanishes (`T_0 = 0`). -/
@[simp]
theorem localIntersectionSum_one {Ω : Type*} {_mΩ : MeasurableSpace Ω} (N : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω) :
    localIntersectionSum 1 N A P = 0 := by
  simp [localIntersectionSum_def]

/-- At horizon `N = 0`, `localIntersectionSum m 0 A P` vanishes. -/
@[simp]
theorem localIntersectionSum_zero_right {Ω : Type*} {_mΩ : MeasurableSpace Ω} (m : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω) :
    localIntersectionSum m 0 A P = 0 := by
  simp [localIntersectionSum_def]

/-- At horizon `N = 1`, `localIntersectionSum m 1 A P` vanishes. -/
@[simp]
theorem localIntersectionSum_one_right {Ω : Type*} {_mΩ : MeasurableSpace Ω} (m : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω) :
    localIntersectionSum m 1 A P = 0 := by
  simp [localIntersectionSum_def]

/-- Nonnegativity of `weightedLocalIntersectionSum`. -/
theorem weightedLocalIntersectionSum_nonneg {Ω : Type*} {_mΩ : MeasurableSpace Ω} (m N : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω) :
    0 ≤ weightedLocalIntersectionSum m N A P := by
  rw [weightedLocalIntersectionSum_def]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  rw [mem_localPairFinset] at hp
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hgap_le : (p.2 : ℝ) - (p.1 : ℝ) ≤ (m : ℝ) := by
    have hgap_nat : p.2 ≤ p.1 + m := by omega
    have hcast : (p.2 : ℝ) ≤ (p.1 : ℝ) + (m : ℝ) := by exact_mod_cast hgap_nat
    linarith
  have hdiv_le : ((p.2 : ℝ) - (p.1 : ℝ)) / (m : ℝ) ≤ 1 :=
    (div_le_one hm_pos).mpr hgap_le
  exact mul_nonneg (sub_nonneg.mpr hdiv_le) measureReal_nonneg

/-- Nonnegativity of `localIntersectionSum`. -/
theorem localIntersectionSum_nonneg {Ω : Type*} {_mΩ : MeasurableSpace Ω} (m N : ℕ)
    (A : ℕ → Set Ω) (P : Measure Ω) :
    0 ≤ localIntersectionSum m N A P := by
  rw [localIntersectionSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- The shift-weighted local overlap sum is bounded above by the unweighted local overlap sum:
`weightedLocalIntersectionSum m N A P ≤ localIntersectionSum m N A P`. -/
theorem weightedLocalIntersectionSum_le_localIntersectionSum {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    (m N : ℕ) (A : ℕ → Set Ω) (P : Measure Ω) :
    weightedLocalIntersectionSum m N A P ≤ localIntersectionSum m N A P := by
  rw [weightedLocalIntersectionSum_def, localIntersectionSum_def]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rw [mem_localPairFinset] at hp
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hgap_pos : (0 : ℝ) < (p.2 : ℝ) - (p.1 : ℝ) := by
    have hlt : (p.1 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hp.2.1
    linarith
  have hdiv_nonneg : 0 ≤ ((p.2 : ℝ) - (p.1 : ℝ)) / (m : ℝ) :=
    div_nonneg hgap_pos.le hm_pos.le
  have hw_le : 1 - ((p.2 : ℝ) - (p.1 : ℝ)) / (m : ℝ) ≤ 1 := by linarith
  calc (1 - ((p.2 : ℝ) - (p.1 : ℝ)) / (m : ℝ)) * P.real (A p.1 ∩ A p.2)
      ≤ 1 * P.real (A p.1 ∩ A p.2) :=
        mul_le_mul_of_nonneg_right hw_le measureReal_nonneg
    _ = P.real (A p.1 ∩ A p.2) := one_mul _

/-- Monotonicity of `localIntersectionSum` in the dependence parameter `m₁ ≤ m₂`. -/
theorem localIntersectionSum_mono_left {Ω : Type*} {_mΩ : MeasurableSpace Ω} {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) (N : ℕ) (A : ℕ → Set Ω) (P : Measure Ω) :
    localIntersectionSum m₁ N A P ≤ localIntersectionSum m₂ N A P := by
  rw [localIntersectionSum_def, localIntersectionSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (localPairFinset_mono_left hm N)
    fun _ _ _ ↦ measureReal_nonneg

/-- Monotonicity of `localIntersectionSum` in the horizon `N₁ ≤ N₂`. -/
theorem localIntersectionSum_mono_right {Ω : Type*} {_mΩ : MeasurableSpace Ω} (m : ℕ) {N₁ N₂ : ℕ}
    (hN : N₁ ≤ N₂) (A : ℕ → Set Ω) (P : Measure Ω) :
    localIntersectionSum m N₁ A P ≤ localIntersectionSum m N₂ A P := by
  rw [localIntersectionSum_def, localIntersectionSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (localPairFinset_mono_right m hN)
    fun _ _ _ ↦ measureReal_nonneg

end LocalIntersectionSum

/-! ### Second-order Bonferroni inequality and block-sum averaging -/

section BonferroniAndBlockAverage

private lemma filter_lt_insert_max {s : Finset ℕ} {b : ℕ} (hbs : ∀ x ∈ s, x < b) :
    ((insert b s ×ˢ insert b s).filter fun p ↦ p.1 < p.2) =
      ((s ×ˢ s).filter fun p ↦ p.1 < p.2) ∪ s.image (fun x ↦ (x, b)) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image, Prod.mk.injEq]
  refine ⟨fun ⟨⟨hx, hy⟩, hxy⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact False.elim (lt_irrefl _ hxy)
      · exact False.elim (lt_asymm hxy (hbs y hy))
    · rcases hy with rfl | hy
      · exact Or.inr ⟨x, hx, rfl, rfl⟩
      · exact Or.inl ⟨⟨hx, hy⟩, hxy⟩
  · rcases h with ⟨⟨hx, hy⟩, hxy⟩ | ⟨a, ha, rfl, rfl⟩
    · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hxy⟩
    · exact ⟨⟨Or.inr ha, Or.inl rfl⟩, hbs a ha⟩

private lemma disjoint_filter_lt_image_max {s : Finset ℕ} {b : ℕ} (hbs : ∀ x ∈ s, x < b) :
    Disjoint ((s ×ˢ s).filter fun p ↦ p.1 < p.2) (s.image (fun x ↦ (x, b))) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [Finset.mem_filter, Finset.mem_product] at hp₁
  rcases Finset.mem_image.mp hp₂ with ⟨x, _, hEq⟩
  rw [← hEq] at hp₁
  exact lt_irrefl b (hbs b hp₁.1.2)

/-- Second-order Bonferroni lower bound on a finite index set `I`: for measurable events `A k`
(`k ∈ I`) on a probability space,
`(∑ i ∈ I, P.real (A i)) - ∑ p ∈ (I ×ˢ I).filter (p.1 < p.2), P.real (A p.1 ∩ A p.2) ≤
P.real (⋃ i ∈ I, A i)`. -/
theorem sub_sum_lt_le_measureReal_biUnion {Ω : Type*} [MeasurableSpace Ω]
    {I : Finset ℕ} {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : ∀ k ∈ I, MeasurableSet (A k)) :
    (∑ i ∈ I, P.real (A i)) -
      ∑ p ∈ (I ×ˢ I).filter (fun p ↦ p.1 < p.2), P.real (A p.1 ∩ A p.2) ≤
      P.real (⋃ i ∈ I, A i) := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert b s hbs ih =>
    have hb_not_mem : b ∉ s := fun hb ↦ lt_irrefl b (hbs b hb)
    have hAb : MeasurableSet (A b) := hA b (Finset.mem_insert_self b s)
    have hAs : ∀ k ∈ s, MeasurableSet (A k) :=
      fun k hk ↦ hA k (Finset.mem_insert_of_mem hk)
    have ih' := ih hAs
    rw [Finset.sum_insert hb_not_mem, filter_lt_insert_max hbs,
      Finset.sum_union (disjoint_filter_lt_image_max hbs),
      Finset.sum_image (fun x _ y _ hxy ↦ (Prod.mk.inj hxy).1),
      Finset.set_biUnion_insert]
    have hunion := measureReal_union_add_inter' (μ := P) (s := A b) (t := ⋃ i ∈ s, A i) hAb
      (measure_ne_top P _) (measure_ne_top P _)
    have hinter_eq : A b ∩ (⋃ i ∈ s, A i) = ⋃ i ∈ s, (A i ∩ A b) := by
      ext ω
      simp [and_comm]
    have hinter_le : P.real (A b ∩ (⋃ i ∈ s, A i)) ≤ ∑ i ∈ s, P.real (A i ∩ A b) := by
      rw [hinter_eq]
      exact measureReal_biUnion_finset_le s (fun i ↦ A i ∩ A b)
    linarith

/-- Second-order Bonferroni lower bound inside a single shifted block `shiftedBlockEvent A m N r j`.
-/
theorem sub_sum_lt_le_measureReal_shiftedBlockEvent {Ω : Type*} [MeasurableSpace Ω]
    {m N : ℕ} {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) (r j : ℕ) :
    (∑ i ∈ shiftedBlockIndices m N r j, P.real (A i)) -
      ∑ p ∈ (shiftedBlockIndices m N r j ×ˢ shiftedBlockIndices m N r j).filter
        (fun p ↦ p.1 < p.2), P.real (A p.1 ∩ A p.2) ≤
      P.real (shiftedBlockEvent A m N r j) := by
  rw [shiftedBlockEvent_def]
  exact sub_sum_lt_le_measureReal_biUnion fun k hk ↦
    hA k (shiftedBlockIndices_subset_Icc m N r j hk)

/-- For any valid shift `r < m`, summing the second-order Bonferroni bound over all blocks
`j ∈ Finset.range (N + 1)` lower-bounds
`∑ j ∈ Finset.range (N + 1), P.real (shiftedBlockEvent A m N r j)`. -/
theorem sub_sum_shiftedBlockIndices_le_sum_measureReal_shiftedBlockEvent
    {Ω : Type*} [MeasurableSpace Ω] {m N r : ℕ} (hr : r < m)
    {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    (∑ k ∈ Finset.Icc 1 N, P.real (A k)) -
      ∑ j ∈ Finset.range (N + 1),
        ∑ p ∈ (shiftedBlockIndices m N r j ×ˢ shiftedBlockIndices m N r j).filter
          (fun p ↦ p.1 < p.2), P.real (A p.1 ∩ A p.2) ≤
      ∑ j ∈ Finset.range (N + 1), P.real (shiftedBlockEvent A m N r j) := by
  rw [← sum_shiftedBlockIndices_range hr (fun k ↦ P.real (A k)), ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ ↦ sub_sum_lt_le_measureReal_shiftedBlockEvent hA r j

/-- Shift-averaged second-order Bonferroni inequality across `r ∈ Finset.range m` for `1 ≤ m`. -/
theorem sub_avg_sum_shiftedBlockIndices_le_avg_sum_measureReal_shiftedBlockEvent
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} (hm : 1 ≤ m)
    {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    (∑ k ∈ Finset.Icc 1 N, P.real (A k)) -
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (N + 1),
        ∑ p ∈ (shiftedBlockIndices m N r j ×ˢ shiftedBlockIndices m N r j).filter
          (fun p ↦ p.1 < p.2), P.real (A p.1 ∩ A p.2) ≤
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (N + 1),
        P.real (shiftedBlockEvent A m N r j) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsum :
      ∑ r ∈ Finset.range m,
        ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) -
          ∑ j ∈ Finset.range (N + 1),
            ∑ p ∈ (shiftedBlockIndices m N r j ×ˢ shiftedBlockIndices m N r j).filter
              (fun p ↦ p.1 < p.2), P.real (A p.1 ∩ A p.2)) ≤
      ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (N + 1),
        P.real (shiftedBlockEvent A m N r j) :=
    Finset.sum_le_sum fun r hr ↦
      sub_sum_shiftedBlockIndices_le_sum_measureReal_shiftedBlockEvent
        (Finset.mem_range.mp hr) hA
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  rw [mul_sub, ← mul_assoc, one_div_mul_cancel hm_pos.ne', one_mul] at hmul
  exact hmul

end BonferroniAndBlockAverage

/-! ### Exact shift multiplicity of local pairs and averaged block-sum bounds -/

section ShiftMultiplicity

private lemma div_eq_add_div_iff_mod_lt {m x d : ℕ} (hm : 0 < m) :
    x / m = (x + d) / m ↔ x % m + d < m := by
  have hx : x + d = (x % m + d) + m * (x / m) := by
    have h := Nat.div_add_mod x m
    omega
  rw [hx, Nat.add_mul_div_left _ _ hm]
  constructor
  · intro h
    have hz : (x % m + d) / m = 0 := by omega
    exact (Nat.div_eq_zero_iff.mp hz).resolve_left hm.ne'
  · intro hlt
    have hz : (x % m + d) / m = 0 := Nat.div_eq_of_lt hlt
    omega

private lemma injOn_sub_mod_range {m a : ℕ} (ha : m ≤ a + 1) :
    Set.InjOn (fun r ↦ (a - r) % m) (Finset.range m) := by
  intro r₁ hr₁ r₂ hr₂ hmod
  simp only [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
  have hstep : ∀ {u v : ℕ}, u ≤ v → v < m → (a - u) % m = (a - v) % m → u = v := by
    intro u v huv hvm heq
    have hdu := Nat.div_add_mod (a - u) m
    have hdv := Nat.div_add_mod (a - v) m
    have hle_div : (a - v) / m ≤ (a - u) / m := Nat.div_le_div_right (by omega)
    rcases eq_or_lt_of_le hle_div with hdiv_eq | hdiv_lt
    · rw [hdiv_eq, ← heq] at hdv
      omega
    · have hmul : m * ((a - v) / m + 1) ≤ m * ((a - u) / m) :=
        Nat.mul_le_mul_left m hdiv_lt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      rw [heq] at hdu
      omega
  rcases le_total r₁ r₂ with h12 | h21
  · exact hstep h12 hr₂ hmod
  · exact (hstep h21 hr₁ hmod.symm).symm

private lemma card_filter_div_eq_add_div {m a d : ℕ} (hm : 0 < m) (ha : m ≤ a + 1) :
    ((Finset.range m).filter fun r ↦ (a - r) / m = ((a - r) + d) / m).card = m - d := by
  have hcongr :
      ((Finset.range m).filter fun r ↦ (a - r) / m = ((a - r) + d) / m) =
        (Finset.range m).filter fun r ↦ (a - r) % m < m - d := by
    refine Finset.filter_congr fun r _ ↦ ?_
    rw [div_eq_add_div_iff_mod_lt hm]
    omega
  rw [hcongr]
  let φ : ℕ → ℕ := fun r ↦ (a - r) % m
  have hinj : Set.InjOn φ (Finset.range m) := injOn_sub_mod_range ha
  have himg_sub : (Finset.range m).image φ ⊆ Finset.range m := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hm)
  have himg_eq : (Finset.range m).image φ = Finset.range m :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injOn hinj])
  have hinj_filt : Set.InjOn φ ((Finset.range m).filter fun r ↦ φ r < m - d) :=
    hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hfilt_img :
      ((Finset.range m).image φ).filter (· < m - d) =
        ((Finset.range m).filter fun r ↦ φ r < m - d).image φ :=
    Finset.filter_image
  rw [← Finset.card_image_of_injOn hinj_filt, ← hfilt_img, himg_eq]
  have hrange : (Finset.range m).filter (· < m - d) = Finset.range (m - d) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hrange, Finset.card_range]

/-- Exact shift multiplicity of an index pair: for `1 ≤ i ≤ ℓ ≤ N`, the number of shifts
`r ∈ Finset.range m` in which `i` and `ℓ` belong to a common shifted block
`shiftedBlockIndices m N r j` (`j ∈ Finset.range (N + 1)`) equals `m - (ℓ - i)` (which vanishes
whenever `m ≤ ℓ - i`). -/
theorem card_filter_mem_shiftedBlockIndices_pair (m : ℕ) {N i ℓ : ℕ}
    [DecidablePred fun (r : ℕ) ↦
      ∃ j ∈ Finset.range (N + 1),
        i ∈ shiftedBlockIndices m N r j ∧ ℓ ∈ shiftedBlockIndices m N r j]
    (hi : 1 ≤ i) (hiℓ : i ≤ ℓ) (hℓ : ℓ ≤ N) :
    ((Finset.range m).filter fun (r : ℕ) ↦
      ∃ j ∈ Finset.range (N + 1),
        i ∈ shiftedBlockIndices m N r j ∧ ℓ ∈ shiftedBlockIndices m N r j).card =
      m - (ℓ - i) := by
  rcases eq_zero_or_pos m with rfl | hm
  · simp
  · have hi_mem : i ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hi, hiℓ.trans hℓ⟩
    have hℓ_mem : ℓ ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hi.trans hiℓ, hℓ⟩
    have hfilt :
        ((Finset.range m).filter fun (r : ℕ) ↦
          ∃ j ∈ Finset.range (N + 1),
            i ∈ shiftedBlockIndices m N r j ∧ ℓ ∈ shiftedBlockIndices m N r j) =
          (Finset.range m).filter fun r ↦
            ((i + m - 1) - r) / m = (((i + m - 1) - r) + (ℓ - i)) / m := by
      ext r
      simp only [Finset.mem_filter]
      refine and_congr_right fun hr ↦ ?_
      have hrm : r < m := Finset.mem_range.mp hr
      have hℓ_eq : ℓ + m - 1 - r = ((i + m - 1) - r) + (ℓ - i) := by omega
      constructor
      · rintro ⟨j, _, hij, hℓj⟩
        rw [mem_shiftedBlockIndices_iff_div hrm] at hij hℓj
        rw [← hij.2, hℓj.2, hℓ_eq]
      · intro hdiv
        refine ⟨((i + m - 1) - r) / m, ?_, ?_, ?_⟩
        · simp only [Finset.mem_range, Nat.div_lt_iff_lt_mul hm, Nat.add_mul, Nat.one_mul]
          have hNm : N ≤ N * m := Nat.le_mul_of_pos_right N hm
          omega
        · rw [mem_shiftedBlockIndices_iff_div hrm]
          exact ⟨hi_mem, rfl⟩
        · rw [mem_shiftedBlockIndices_iff_div hrm, hℓ_eq]
          exact ⟨hℓ_mem, hdiv⟩
    rw [hfilt]
    exact card_filter_div_eq_add_div hm (by omega)

private lemma biUnion_shiftedBlockIndices_pairs_eq (m N r : ℕ)
    [DecidablePred fun (p : ℕ × ℕ) ↦
      ∃ j ∈ Finset.range (N + 1),
        p.1 ∈ shiftedBlockIndices m N r j ∧ p.2 ∈ shiftedBlockIndices m N r j] :
    (Finset.range (N + 1)).biUnion (fun j ↦
      (shiftedBlockIndices m N r j ×ˢ shiftedBlockIndices m N r j).filter
        fun p ↦ p.1 < p.2) =
      (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦ p.1 < p.2).filter fun (p : ℕ × ℕ) ↦
        ∃ j ∈ Finset.range (N + 1),
          p.1 ∈ shiftedBlockIndices m N r j ∧ p.2 ∈ shiftedBlockIndices m N r j := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
  refine ⟨fun ⟨j, hj, ⟨hp1, hp2⟩, hlt⟩ ↦ ⟨⟨⟨?_, ?_⟩, hlt⟩, j, hj, hp1, hp2⟩,
    fun ⟨⟨_, hlt⟩, j, hj, hp1, hp2⟩ ↦ ⟨j, hj, ⟨hp1, hp2⟩, hlt⟩⟩
  · exact shiftedBlockIndices_subset_Icc m N r j hp1
  · exact shiftedBlockIndices_subset_Icc m N r j hp2

private lemma pairwiseDisjoint_shiftedBlockIndices_pairs (m N r : ℕ) :
    (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint fun j ↦
      (shiftedBlockIndices m N r j ×ˢ shiftedBlockIndices m N r j).filter
        fun p ↦ p.1 < p.2 := by
  intro j₁ _ j₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
  exact Finset.disjoint_left.mp (disjoint_shiftedBlockIndices hne) hp₁.1.1 hp₂.1.1

/-- Exact double-counting identity summing a pair function `g : ℕ × ℕ → ℝ` over all intra-block
ordered pairs across shifts `r ∈ Finset.range m` and blocks `j ∈ Finset.range (N + 1)`. -/
theorem sum_shiftedBlockIndices_pairs_eq {m N : ℕ} (g : ℕ × ℕ → ℝ) :
    (∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (N + 1),
      ∑ p ∈ (shiftedBlockIndices m N r j ×ˢ shiftedBlockIndices m N r j).filter
        (fun p ↦ p.1 < p.2), g p) =
      ∑ p ∈ localPairFinset m N, ((m : ℝ) - ((p.2 : ℝ) - (p.1 : ℝ))) * g p := by
  let U : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p ↦ p.1 < p.2
  classical
  have hinner : ∀ r : ℕ,
      (∑ j ∈ Finset.range (N + 1),
        ∑ p ∈ (shiftedBlockIndices m N r j ×ˢ shiftedBlockIndices m N r j).filter
          (fun p ↦ p.1 < p.2), g p) =
      ∑ p ∈ U, if (∃ j ∈ Finset.range (N + 1),
          p.1 ∈ shiftedBlockIndices m N r j ∧ p.2 ∈ shiftedBlockIndices m N r j)
        then g p else 0 := by
    intro r
    rw [← Finset.sum_biUnion (pairwiseDisjoint_shiftedBlockIndices_pairs m N r),
      biUnion_shiftedBlockIndices_pairs_eq m N r, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hterm : ∀ p ∈ U,
      (∑ r ∈ Finset.range m,
        if (∃ j ∈ Finset.range (N + 1),
            p.1 ∈ shiftedBlockIndices m N r j ∧ p.2 ∈ shiftedBlockIndices m N r j)
          then g p else 0) =
      if p ∈ localPairFinset m N then ((m : ℝ) - ((p.2 : ℝ) - (p.1 : ℝ))) * g p else 0 := by
    intro p hpU
    have hpU' : p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p ↦ p.1 < p.2) := hpU
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpU'
    rw [← Finset.sum_filter (f := fun _ ↦ g p), Finset.sum_const, nsmul_eq_mul]
    trans (((m - (p.2 - p.1) : ℕ) : ℝ) * g p)
    · congr 2
      convert card_filter_mem_shiftedBlockIndices_pair m hpU'.1.1.1 hpU'.2.le hpU'.1.2.2 using 2
      ext r
      simp
    · by_cases hloc : p ∈ localPairFinset m N
      · simp only [hloc, ↓reduceIte]
        rw [mem_localPairFinset_iff_tsub] at hloc
        have hle_m : p.2 - p.1 ≤ m := by omega
        have hcast :
            (((m - (p.2 - p.1) : ℕ) : ℝ)) = (m : ℝ) - ((p.2 : ℝ) - (p.1 : ℝ)) := by
          rw [Nat.cast_sub hle_m, Nat.cast_sub hpU'.2.le]
        rw [hcast]
      · simp only [hloc, ↓reduceIte]
        rw [mem_localPairFinset_iff_tsub] at hloc
        have hm_le : m ≤ p.2 - p.1 := by omega
        simp [Nat.sub_eq_zero_of_le hm_le]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hU_filt : U.filter (· ∈ localPairFinset m N) = localPairFinset m N := by
    ext p
    simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_localPairFinset]
    omega
  rw [hU_filt]

/-- Exact shift-averaged intra-block pairwise intersection identity: the shift average of
intra-block pairwise intersection probabilities equals `weightedLocalIntersectionSum m N A P`. -/
theorem avg_sum_shiftedBlockIndices_inter_eq_weightedLocalIntersectionSum
    {Ω : Type*} {_mΩ : MeasurableSpace Ω} (m N : ℕ) (A : ℕ → Set Ω) (P : Measure Ω) :
    (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (N + 1),
      ∑ p ∈ (shiftedBlockIndices m N r j ×ˢ shiftedBlockIndices m N r j).filter
        (fun p ↦ p.1 < p.2), P.real (A p.1 ∩ A p.2) =
      weightedLocalIntersectionSum m N A P := by
  rcases eq_zero_or_pos m with rfl | hm
  · simp
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [sum_shiftedBlockIndices_pairs_eq (fun p ↦ P.real (A p.1 ∩ A p.2)),
      Finset.mul_sum, weightedLocalIntersectionSum_def]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    field_simp [hm_ne]

/-- Upper bound on the shift-averaged intra-block pairwise intersection probabilities by the
unweighted local overlap sum `localIntersectionSum m N A P`. -/
theorem avg_sum_shiftedBlockIndices_inter_le_localIntersectionSum
    {Ω : Type*} {_mΩ : MeasurableSpace Ω} (m N : ℕ) (A : ℕ → Set Ω) (P : Measure Ω) :
    (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (N + 1),
      ∑ p ∈ (shiftedBlockIndices m N r j ×ˢ shiftedBlockIndices m N r j).filter
        (fun p ↦ p.1 < p.2), P.real (A p.1 ∩ A p.2) ≤
      localIntersectionSum m N A P := by
  rw [avg_sum_shiftedBlockIndices_inter_eq_weightedLocalIntersectionSum]
  exact weightedLocalIntersectionSum_le_localIntersectionSum m N A P

/-- Shift-averaged block-sum lower bound with exact shift weights: for `1 ≤ m` and measurable
events `A k` (`1 ≤ k ≤ N`) on a probability space,
`(∑ k ∈ Finset.Icc 1 N, P.real (A k)) - weightedLocalIntersectionSum m N A P ≤
(1 / m) * ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (N + 1), P.real (shiftedBlockEvent A m N r j)`.
-/
theorem le_avg_sum_measureReal_shiftedBlockEvent
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} (hm : 1 ≤ m)
    {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    (∑ k ∈ Finset.Icc 1 N, P.real (A k)) - weightedLocalIntersectionSum m N A P ≤
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (N + 1),
        P.real (shiftedBlockEvent A m N r j) := by
  rw [← avg_sum_shiftedBlockIndices_inter_eq_weightedLocalIntersectionSum]
  exact sub_avg_sum_shiftedBlockIndices_le_avg_sum_measureReal_shiftedBlockEvent hm hA

/-- Shift-averaged block-sum lower bound with unweighted local overlap sum `localIntersectionSum`:
for `1 ≤ m` and measurable events `A k` (`1 ≤ k ≤ N`) on a probability space,
`(∑ k ∈ Finset.Icc 1 N, P.real (A k)) - localIntersectionSum m N A P ≤
(1 / m) * ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (N + 1), P.real (shiftedBlockEvent A m N r j)`.
-/
theorem sub_localIntersectionSum_le_avg_sum_measureReal_shiftedBlockEvent
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} (hm : 1 ≤ m)
    {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    (∑ k ∈ Finset.Icc 1 N, P.real (A k)) - localIntersectionSum m N A P ≤
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (N + 1),
        P.real (shiftedBlockEvent A m N r j) :=
  (sub_le_sub_left (weightedLocalIntersectionSum_le_localIntersectionSum m N A P) _).trans
    (le_avg_sum_measureReal_shiftedBlockEvent hm hA)

/-- Inline `Finset` formulation of the shift-averaged block-sum lower bound over pairs `(i, ℓ)`
in `(Finset.Icc 1 N ×ˢ Finset.Icc 1 N)` satisfying `i < ℓ` and `|i - ℓ| ≤ m - 1`. -/
theorem sub_sum_filter_natAbs_le_avg_sum_measureReal_shiftedBlockEvent
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} (hm : 1 ≤ m)
    {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    (∑ k ∈ Finset.Icc 1 N, P.real (A k)) -
      (∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun p ↦ p.1 < p.2 ∧ ((p.1 : ℤ) - (p.2 : ℤ)).natAbs ≤ m - 1),
        P.real (A p.1 ∩ A p.2)) ≤
      (1 / (m : ℝ)) * ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (N + 1),
        P.real (shiftedBlockEvent A m N r j) := by
  rw [← localPairFinset_eq_filter_natAbs, ← localIntersectionSum_def]
  exact sub_localIntersectionSum_le_avg_sum_measureReal_shiftedBlockEvent hm hA

/-- Pigeonhole shift selection (weighted form): for `1 ≤ m` and measurable events `A k`
(`1 ≤ k ≤ N`) on a probability space, there exists a shift `r < m` whose block-probability sum is
at least `(∑ k ∈ Finset.Icc 1 N, P.real (A k)) - weightedLocalIntersectionSum m N A P`. -/
theorem exists_lt_le_sum_measureReal_shiftedBlockEvent
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} (hm : 1 ≤ m)
    {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    ∃ r < m,
      (∑ k ∈ Finset.Icc 1 N, P.real (A k)) - weightedLocalIntersectionSum m N A P ≤
        ∑ j ∈ Finset.range (N + 1), P.real (shiftedBlockEvent A m N r j) := by
  have havg := le_avg_sum_measureReal_shiftedBlockEvent (P := P) hm hA
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  by_contra! hlt
  have hsum_lt :
      ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (N + 1),
        P.real (shiftedBlockEvent A m N r j) <
      ∑ _r ∈ Finset.range m,
        ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) - weightedLocalIntersectionSum m N A P) :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
      fun r hr ↦ hlt r (Finset.mem_range.mp hr)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
  have hmul_lt := mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hm_pos)
  rw [← mul_assoc, one_div_mul_cancel hm_pos.ne', one_mul] at hmul_lt
  linarith

/-- Pigeonhole shift selection (unweighted form): for `1 ≤ m` and measurable events `A k`
(`1 ≤ k ≤ N`) on a probability space, there exists a shift `r < m` whose block-probability sum is
at least `(∑ k ∈ Finset.Icc 1 N, P.real (A k)) - localIntersectionSum m N A P`. -/
theorem exists_lt_sub_localIntersectionSum_le_sum_measureReal_shiftedBlockEvent
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} (hm : 1 ≤ m)
    {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    ∃ r < m,
      (∑ k ∈ Finset.Icc 1 N, P.real (A k)) - localIntersectionSum m N A P ≤
        ∑ j ∈ Finset.range (N + 1), P.real (shiftedBlockEvent A m N r j) := by
  rcases exists_lt_le_sum_measureReal_shiftedBlockEvent (P := P) hm hA with ⟨r, hr, hle⟩
  exact ⟨r, hr,
    (sub_le_sub_left (weightedLocalIntersectionSum_le_localIntersectionSum m N A P) _).trans hle⟩

end ShiftMultiplicity

end Papers.arxiv_2604_07750
