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

public import Papers.arxiv_2604_07750.ShiftedBlocks

import Papers.arxiv_2604_07750.FiniteSample

/-!
# Second-Order Local-Intersection Borel–Cantelli Inequality and Sharpness Regimes

This module formalizes the second-order (Bonferroni-shifted-block) finite-sample Borel–Cantelli
inequality under $m$-dependence, its exact exponent and lower-bound comparison with the baseline
$(m + 1)^{-1}$ residue-class inequality, and concrete moving-conjunction Bernoulli witnesses
demonstrating both strict improvement and strict reversal across probability regimes:

- **Block-parity exponential lower bound** (`tsum_measureReal_shiftedBlockEvent`,
  `IsMDependentEventsOn.one_sub_exp_neg_half_sum_shiftedBlockEvent_le_measureReal_biUnion_Icc`,
  `IsMDependentEvents.one_sub_exp_neg_half_sum_shiftedBlockEvent_le_measureReal_biUnion_Icc`,
  `IsMDependentEventsOn.one_sub_exp_neg_half_tsum_shiftedBlockEvent_le_measureReal_biUnion_Icc`,
  `IsMDependentEvents.one_sub_exp_neg_half_tsum_shiftedBlockEvent_le_measureReal_biUnion_Icc`):
  for any $m$-dependent sequence of measurable events $(A_k)_{1 \le k \le N}$ on a probability
  space and any shift $r < m$, applying $1$-dependence of the shifted block events
  $B_j^{(r)} = \bigcup_{k \in I_j^{(r)}} A_k$ yields
  $$\mathbb{P}\!\left(\bigcup_{k=1}^N A_k\right) \ge
    1 - \exp\!\left(-\frac{1}{2} \sum_{j=0}^{N} \mathbb{P}(B_j^{(r)})\right) =
    1 - \exp\!\left(-\frac{1}{2} \sum_{j=0}^{\infty} \mathbb{P}(B_j^{(r)})\right).$$
- **Local-intersection finite-sample Borel–Cantelli inequality**
  (`Papers.arxiv_2604_07750.localPairFinset_eq_filter_abs_sub`, and in
  `Papers.arxiv_2604_07750.IsMDependentEventsOn` and `Papers.arxiv_2604_07750.IsMDependentEvents`:
  `one_sub_exp_neg_half_sub_weightedLocalIntersectionSum_le_measureReal_biUnion_Icc`,
  `one_sub_exp_neg_half_sub_localIntersectionSum_le_measureReal_biUnion_Icc`,
  `one_sub_exp_neg_half_sum_add_half_localInter_le_measureReal_biUnion_Icc`):
  for all $m, N \in \mathbb{N}$ and any $m$-dependent family of measurable events
  $(A_k)_{1 \le k \le N}$ on a probability space,
  $$\mathbb{P}\!\left(\bigcup_{k=1}^N A_k\right) \ge
    1 - \exp\!\left(-\frac{1}{2} \sum_{k=1}^N \mathbb{P}(A_k) +
      \frac{1}{2} \sum_{\substack{1 \le i < j \le N \\ |i - j| \le m - 1}}
        \mathbb{P}(A_i \cap A_j)\right),$$
  together with the sharpened shift-weighted refinement replacing $T_{m-1}$ by
  `weightedLocalIntersectionSum`.
- **Exact comparison with the $(m + 1)^{-1}$ residue-class bound**
  (`Papers.arxiv_2604_07750.localIntersection_bound_eq_finiteSample_bound_one`,
  `Papers.arxiv_2604_07750.div_succ_mul_lt_half_sub_iff`,
  `Papers.arxiv_2604_07750.finiteSample_bound_lt_localIntersection_bound_iff`,
  `Papers.arxiv_2604_07750.localIntersection_bound_lt_finiteSample_bound_iff`):
  at $m = 1$ the two lower bounds coincide identically, while for general $m, N \in \mathbb{N}$ the
  local-intersection bound strictly exceeds the $(m + 1)^{-1}$ bound if and only if
  $T_{m-1} < \frac{m - 1}{m + 1} S_N$.
- **Moving-conjunction closed forms, regime separation, and joint non-vacuity**
  (`Papers.arxiv_2604_07750.weightedLocalIntersectionSum_two_eq_half_localIntersectionSum`,
  `Papers.arxiv_2604_07750.localPairFinset_two_succ`,
  `Papers.arxiv_2604_07750.localIntersectionSum_two_movingConjEvent`,
  `Papers.arxiv_2604_07750.finiteSample_bound_lt_localIntersection_bound_movingConjEvent_quarter`,
  `Papers.arxiv_2604_07750.localIntersection_bound_lt_finiteSample_bound_movingConjEvent_half`,
  `Papers.arxiv_2604_07750.joint_nonvacuity_movingConjEvent_two`):
  closed-form evaluation $T_1 = (N - 1) p^4$ for `movingConjEvent 2` under
  `bernoulliHomMeasure ℕ p`, concrete separation between $p = 1/4$ (where the local-intersection
  bound is strictly sharper) and $p = 1/2$ (where the residue-class bound is strictly sharper) at
  $m = 2, N = 4$, and a single joint witness verifying all finite-sample, windowed, and
  minimal-dependence hypotheses simultaneously.

## Main declarations

- `Papers.arxiv_2604_07750.tsum_measureReal_shiftedBlockEvent`,
  `IsMDependentEventsOn.one_sub_exp_neg_half_sum_shiftedBlockEvent_le_measureReal_biUnion_Icc`,
  `IsMDependentEvents.one_sub_exp_neg_half_sum_shiftedBlockEvent_le_measureReal_biUnion_Icc`,
  `IsMDependentEventsOn.one_sub_exp_neg_half_tsum_shiftedBlockEvent_le_measureReal_biUnion_Icc`,
  `IsMDependentEvents.one_sub_exp_neg_half_tsum_shiftedBlockEvent_le_measureReal_biUnion_Icc`
- `Papers.arxiv_2604_07750.localPairFinset_eq_filter_abs_sub`, and in
  `Papers.arxiv_2604_07750.IsMDependentEventsOn` and `Papers.arxiv_2604_07750.IsMDependentEvents`:
  `one_sub_exp_neg_half_sub_weightedLocalIntersectionSum_le_measureReal_biUnion_Icc`,
  `one_sub_exp_neg_half_sub_localIntersectionSum_le_measureReal_biUnion_Icc`,
  `one_sub_exp_neg_half_sum_add_half_localInter_le_measureReal_biUnion_Icc`
- `Papers.arxiv_2604_07750.localIntersection_bound_eq_finiteSample_bound_one`,
  `Papers.arxiv_2604_07750.div_succ_mul_lt_half_sub_iff`,
  `Papers.arxiv_2604_07750.finiteSample_bound_lt_localIntersection_bound_iff`,
  `Papers.arxiv_2604_07750.localIntersection_bound_lt_finiteSample_bound_iff`
- `Papers.arxiv_2604_07750.weightedLocalIntersectionSum_two_eq_half_localIntersectionSum`,
  `Papers.arxiv_2604_07750.localPairFinset_two_succ`,
  `Papers.arxiv_2604_07750.localIntersectionSum_two_movingConjEvent`,
  `Papers.arxiv_2604_07750.finiteSample_bound_lt_localIntersection_bound_movingConjEvent_quarter`,
  `Papers.arxiv_2604_07750.localIntersection_bound_lt_finiteSample_bound_movingConjEvent_half`,
  `Papers.arxiv_2604_07750.joint_nonvacuity_movingConjEvent_two`

## Source correspondence

- Chatchawan Panraksa, *"A finite-sample Borel–Cantelli inequality under $m$-dependence"*,
  `arXiv:2604.07750v1`:
  - Section 3.1 (`Second-order correction via shifted blocks`), Theorem 4, Step 2 (Eq. (2),
    lines 355–376):
    `Papers.arxiv_2604_07750.tsum_measureReal_shiftedBlockEvent`,
    `IsMDependentEventsOn.one_sub_exp_neg_half_sum_shiftedBlockEvent_le_measureReal_biUnion_Icc`,
    `IsMDependentEvents.one_sub_exp_neg_half_sum_shiftedBlockEvent_le_measureReal_biUnion_Icc`,
    `IsMDependentEventsOn.one_sub_exp_neg_half_tsum_shiftedBlockEvent_le_measureReal_biUnion_Icc`,
    `IsMDependentEvents.one_sub_exp_neg_half_tsum_shiftedBlockEvent_le_measureReal_biUnion_Icc`.
  - Section 3.1, Theorem 4 (Eq. (1), lines 320–331) and Step 5 (lines 419–448):
    `Papers.arxiv_2604_07750.localPairFinset_eq_filter_abs_sub`, and in
    `Papers.arxiv_2604_07750.IsMDependentEventsOn` and
    `Papers.arxiv_2604_07750.IsMDependentEvents`:
    `one_sub_exp_neg_half_sub_weightedLocalIntersectionSum_le_measureReal_biUnion_Icc`,
    `one_sub_exp_neg_half_sub_localIntersectionSum_le_measureReal_biUnion_Icc`,
    `one_sub_exp_neg_half_sum_add_half_localInter_le_measureReal_biUnion_Icc`.
  - Section 3.1, comparison with Theorem 2 (lines 316–318 and 451–470) and
    Section 4 (`Discussion`, lines 494–500):
    `Papers.arxiv_2604_07750.localIntersection_bound_eq_finiteSample_bound_one`,
    `Papers.arxiv_2604_07750.div_succ_mul_lt_half_sub_iff`,
    `Papers.arxiv_2604_07750.finiteSample_bound_lt_localIntersection_bound_iff`,
    `Papers.arxiv_2604_07750.localIntersection_bound_lt_finiteSample_bound_iff`,
    `Papers.arxiv_2604_07750.finiteSample_bound_lt_localIntersection_bound_movingConjEvent_quarter`,
    `Papers.arxiv_2604_07750.localIntersection_bound_lt_finiteSample_bound_movingConjEvent_half`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_07750

/-! ### Parity-splitting exponential bound for shifted block events -/

section ShiftedBlockExponentialBound

/-- Because `shiftedBlockEvent A m N r j` is empty for `j > N`, the series
`∑' j : ℕ, P.real (shiftedBlockEvent A m N r j)` equals the finite sum over
`Finset.range (N + 1)`. -/
theorem tsum_measureReal_shiftedBlockEvent
    {Ω : Type*} [MeasurableSpace Ω] (A : ℕ → Set Ω) (P : Measure Ω) (m N r : ℕ) :
    (∑' j : ℕ, P.real (shiftedBlockEvent A m N r j)) =
      ∑ j ∈ Finset.range (N + 1), P.real (shiftedBlockEvent A m N r j) := by
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [shiftedBlockEvent_eq_empty_of_gt A (by omega : N < j), measureReal_empty]

/-- Parity-splitting exponential lower bound (finite-range form): if `A` is $m$-dependent on
`Set.Icc 1 N` with measurable events on a probability space, then for every shift `r < m`,
`1 - Real.exp (-(1 / 2) * ∑ j ∈ Finset.range (N + 1), P.real (shiftedBlockEvent A m N r j)) ≤
P.real (⋃ k ∈ Finset.Icc 1 N, A k)`. -/
theorem IsMDependentEventsOn.one_sub_exp_neg_half_sum_shiftedBlockEvent_le_measureReal_biUnion_Icc
    {Ω : Type*} [MeasurableSpace Ω] {m N r : ℕ} (hr : r < m)
    {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmdep : IsMDependentEventsOn (Set.Icc 1 N) m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(1 / 2) * ∑ j ∈ Finset.range (N + 1), P.real (shiftedBlockEvent A m N r j)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have h1dep := hmdep.isMDependentEvents_shiftedBlockEvent r
  have hbound := h1dep.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_range
    (N := N + 1) fun j _ ↦ measurableSet_shiftedBlockEvent hA r j
  rw [biUnion_shiftedBlockEvent_range A hr] at hbound
  have hcoef : -(1 / (((1 : ℕ) : ℝ) + 1)) = -(1 / 2 : ℝ) := by norm_num
  rwa [hcoef] at hbound

/-- Parity-splitting exponential lower bound (finite-range form) for globally $m$-dependent
sequences of measurable events. -/
theorem IsMDependentEvents.one_sub_exp_neg_half_sum_shiftedBlockEvent_le_measureReal_biUnion_Icc
    {Ω : Type*} [MeasurableSpace Ω] {m N r : ℕ} (hr : r < m)
    {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmdep : IsMDependentEvents m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(1 / 2) * ∑ j ∈ Finset.range (N + 1), P.real (shiftedBlockEvent A m N r j)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  (hmdep.on (Set.Icc 1 N)).one_sub_exp_neg_half_sum_shiftedBlockEvent_le_measureReal_biUnion_Icc
    hr hA

/-- Parity-splitting exponential lower bound (infinite-series `tsum` form): if `A` is $m$-dependent
on `Set.Icc 1 N` with measurable events on a probability space, then for every shift `r < m`,
`1 - Real.exp (-(1 / 2) * ∑' j : ℕ, P.real (shiftedBlockEvent A m N r j)) ≤
P.real (⋃ k ∈ Finset.Icc 1 N, A k)`. -/
theorem IsMDependentEventsOn.one_sub_exp_neg_half_tsum_shiftedBlockEvent_le_measureReal_biUnion_Icc
    {Ω : Type*} [MeasurableSpace Ω] {m N r : ℕ} (hr : r < m)
    {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmdep : IsMDependentEventsOn (Set.Icc 1 N) m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(1 / 2) * ∑' j : ℕ, P.real (shiftedBlockEvent A m N r j)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  rw [tsum_measureReal_shiftedBlockEvent]
  exact hmdep.one_sub_exp_neg_half_sum_shiftedBlockEvent_le_measureReal_biUnion_Icc hr hA

/-- Parity-splitting exponential lower bound (infinite-series `tsum` form) for globally
$m$-dependent sequences of measurable events. -/
theorem IsMDependentEvents.one_sub_exp_neg_half_tsum_shiftedBlockEvent_le_measureReal_biUnion_Icc
    {Ω : Type*} [MeasurableSpace Ω] {m N r : ℕ} (hr : r < m)
    {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmdep : IsMDependentEvents m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(1 / 2) * ∑' j : ℕ, P.real (shiftedBlockEvent A m N r j)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  (hmdep.on (Set.Icc 1 N)).one_sub_exp_neg_half_tsum_shiftedBlockEvent_le_measureReal_biUnion_Icc
    hr hA

end ShiftedBlockExponentialBound

/-! ### Second-order local-intersection Borel–Cantelli inequalities -/

section LocalIntersectionInequality

/-- For all `m, N : ℕ`, `localPairFinset m N` coincides with the ordered pairs in
`Finset.Icc 1 N ×ˢ Finset.Icc 1 N` satisfying `|(p.1 : ℤ) - (p.2 : ℤ)| ≤ (m : ℤ) - 1`. -/
theorem localPairFinset_eq_filter_abs_sub (m N : ℕ) :
    localPairFinset m N =
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun p ↦ p.1 < p.2 ∧ |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (m : ℤ) - 1) := by
  ext p
  simp only [mem_localPairFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨hp1, hlt, hp2, hgap⟩
    refine ⟨⟨⟨hp1, by omega⟩, ⟨by omega, hp2⟩⟩, hlt, ?_⟩
    rw [abs_of_neg (by omega : (p.1 : ℤ) - (p.2 : ℤ) < 0)]
    linarith
  · rintro ⟨⟨⟨hp1, _⟩, ⟨_, hp2⟩⟩, hlt, habs⟩
    refine ⟨hp1, hlt, hp2, ?_⟩
    rw [abs_of_neg (by omega : (p.1 : ℤ) - (p.2 : ℤ) < 0)] at habs
    linarith

private lemma one_sub_exp_neg_half_sub_weightedLocalIntersectionSum_le_of_one_le
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} (hm : 1 ≤ m)
    {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmdep : IsMDependentEventsOn (Set.Icc 1 N) m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(1 / 2) *
        ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) - weightedLocalIntersectionSum m N A P)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  obtain ⟨r, hr, hsum_le⟩ := exists_lt_le_sum_measureReal_shiftedBlockEvent (P := P) hm hA
  have hstep2 := hmdep.one_sub_exp_neg_half_sum_shiftedBlockEvent_le_measureReal_biUnion_Icc hr hA
  have hexp :
      Real.exp (-(1 / 2) * ∑ j ∈ Finset.range (N + 1), P.real (shiftedBlockEvent A m N r j)) ≤
        Real.exp (-(1 / 2) *
          ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) - weightedLocalIntersectionSum m N A P)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

namespace IsMDependentEventsOn

/-- Sharpened shift-weighted local-intersection Borel–Cantelli inequality on `Set.Icc 1 N`: for any
`m, N : ℕ` and any $m$-dependent sequence of measurable events `(A k)_{1 ≤ k ≤ N}` on a probability
space,
`1 - Real.exp (-(1 / 2) * ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) -
weightedLocalIntersectionSum m N A P)) ≤ P.real (⋃ k ∈ Finset.Icc 1 N, A k)`. -/
theorem one_sub_exp_neg_half_sub_weightedLocalIntersectionSum_le_measureReal_biUnion_Icc
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEventsOn (Set.Icc 1 N) m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(1 / 2) *
        ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) - weightedLocalIntersectionSum m N A P)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  rcases eq_zero_or_pos m with rfl | hm
  · have h1 := one_sub_exp_neg_half_sub_weightedLocalIntersectionSum_le_of_one_le
      le_rfl (hmdep.mono_dep (Nat.zero_le 1)) hA
    rwa [weightedLocalIntersectionSum_one, ← weightedLocalIntersectionSum_zero N A P] at h1
  · exact one_sub_exp_neg_half_sub_weightedLocalIntersectionSum_le_of_one_le hm hmdep hA

end IsMDependentEventsOn

/-- Sharpened shift-weighted local-intersection Borel–Cantelli inequality on `Finset.Icc 1 N` for
globally $m$-dependent sequences of measurable events. -/
theorem
 IsMDependentEvents.one_sub_exp_neg_half_sub_weightedLocalIntersectionSum_le_measureReal_biUnion_Icc
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEvents m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(1 / 2) *
        ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) - weightedLocalIntersectionSum m N A P)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have hon := hmdep.on (Set.Icc 1 N)
  exact hon.one_sub_exp_neg_half_sub_weightedLocalIntersectionSum_le_measureReal_biUnion_Icc hA

/-- Local-intersection finite-sample Borel–Cantelli inequality on `Set.Icc 1 N` in terms of
`localIntersectionSum`: for all `m, N : ℕ` and any $m$-dependent family of measurable events
`(A k)_{1 ≤ k ≤ N}` on a probability space,
`1 - Real.exp (-(1 / 2) * ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) - localIntersectionSum m N A P)) ≤
P.real (⋃ k ∈ Finset.Icc 1 N, A k)`. -/
theorem
    IsMDependentEventsOn.one_sub_exp_neg_half_sub_localIntersectionSum_le_measureReal_biUnion_Icc
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEventsOn (Set.Icc 1 N) m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(1 / 2) *
        ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) - localIntersectionSum m N A P)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have hw := weightedLocalIntersectionSum_le_localIntersectionSum m N A P
  have hbound :=
    hmdep.one_sub_exp_neg_half_sub_weightedLocalIntersectionSum_le_measureReal_biUnion_Icc hA
  have hexp :
      Real.exp (-(1 / 2) *
          ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) - weightedLocalIntersectionSum m N A P)) ≤
        Real.exp (-(1 / 2) *
          ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) - localIntersectionSum m N A P)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

/-- Local-intersection finite-sample Borel–Cantelli inequality on `Finset.Icc 1 N` for globally
$m$-dependent sequences of measurable events. -/
theorem IsMDependentEvents.one_sub_exp_neg_half_sub_localIntersectionSum_le_measureReal_biUnion_Icc
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEvents m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(1 / 2) *
        ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) - localIntersectionSum m N A P)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  (hmdep.on (Set.Icc 1 N)).one_sub_exp_neg_half_sub_localIntersectionSum_le_measureReal_biUnion_Icc
    hA

/-- Second-order local-intersection finite-sample Borel–Cantelli inequality on `Set.Icc 1 N` in
explicit pairwise-sum form: for any `m, N : ℕ` and any $m$-dependent family of measurable events
`(A k)_{1 ≤ k ≤ N}` on a probability space,
`1 - Real.exp (-(1 / 2) * ∑ k ∈ Finset.Icc 1 N, P.real (A k) +
  (1 / 2) * ∑_{1 ≤ i < j ≤ N, |i - j| ≤ m - 1} P.real (A i ∩ A j)) ≤
P.real (⋃ k ∈ Finset.Icc 1 N, A k)`. -/
theorem IsMDependentEventsOn.one_sub_exp_neg_half_sum_add_half_localInter_le_measureReal_biUnion_Icc
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEventsOn (Set.Icc 1 N) m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(1 / 2) * (∑ k ∈ Finset.Icc 1 N, P.real (A k)) +
      (1 / 2) * ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
          (fun p ↦ p.1 < p.2 ∧ |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (m : ℤ) - 1),
        P.real (A p.1 ∩ A p.2)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  rw [← localPairFinset_eq_filter_abs_sub, ← localIntersectionSum_def]
  have hring :
      -(1 / 2) * (∑ k ∈ Finset.Icc 1 N, P.real (A k)) +
        (1 / 2) * localIntersectionSum m N A P =
        -(1 / 2) * ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) - localIntersectionSum m N A P) := by
    ring
  rw [hring]
  exact hmdep.one_sub_exp_neg_half_sub_localIntersectionSum_le_measureReal_biUnion_Icc hA

/-- Second-order local-intersection finite-sample Borel–Cantelli inequality in explicit pairwise-sum
form for globally $m$-dependent sequences of measurable events. -/
theorem IsMDependentEvents.one_sub_exp_neg_half_sum_add_half_localInter_le_measureReal_biUnion_Icc
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEvents m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(1 / 2) * (∑ k ∈ Finset.Icc 1 N, P.real (A k)) +
      (1 / 2) * ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
          (fun p ↦ p.1 < p.2 ∧ |(p.1 : ℤ) - (p.2 : ℤ)| ≤ (m : ℤ) - 1),
        P.real (A p.1 ∩ A p.2)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  (hmdep.on (Set.Icc 1 N)).one_sub_exp_neg_half_sum_add_half_localInter_le_measureReal_biUnion_Icc
    hA

end LocalIntersectionInequality

/-! ### Exact comparison with the residue-class finite-sample bound -/

section BoundComparison

/-- At dependence range `m = 1`, `localIntersectionSum 1 N A P = 0`, so the local-intersection
lower bound coincides identically with the `(m + 1)⁻¹` residue-class lower bound. -/
theorem localIntersection_bound_eq_finiteSample_bound_one
    {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (A : ℕ → Set Ω) (P : Measure Ω) :
    1 - Real.exp (-(1 / 2) *
        ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) - localIntersectionSum 1 N A P)) =
      1 - Real.exp (-(1 / ((1 : ℕ) + 1 : ℝ)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k)) := by
  rw [localIntersectionSum_one, sub_zero]
  norm_num

/-- Exact linear-exponent comparison: for every `m : ℕ` and `S, T : ℝ`, the second-order exponent
`(1 / 2) * (S - T)` strictly exceeds the residue-class exponent `(1 / (m + 1)) * S` if and only if
`T < ((m - 1) / (m + 1)) * S`. -/
theorem div_succ_mul_lt_half_sub_iff (m : ℕ) (S T : ℝ) :
    (1 / ((m : ℝ) + 1)) * S < (1 / 2) * (S - T) ↔
      T < (((m : ℝ) - 1) / ((m : ℝ) + 1)) * S := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hdiff : S - (2 / ((m : ℝ) + 1)) * S = (((m : ℝ) - 1) / ((m : ℝ) + 1)) * S := by
    field_simp [hm]
    ring
  have h1 : (1 / ((m : ℝ) + 1)) * S = ((2 / ((m : ℝ) + 1)) * S) / 2 := by ring
  rw [h1, ← hdiff]
  constructor <;> intro h <;> linarith

/-- Exact exponential lower-bound sharpness equivalence: for all `m, N : ℕ`, events `A`, and
measure `P`, the local-intersection lower bound strictly exceeds the `(m + 1)⁻¹` residue-class lower
bound if and only if
`localIntersectionSum m N A P < ((m - 1) / (m + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k)`. -/
theorem finiteSample_bound_lt_localIntersection_bound_iff
    {Ω : Type*} [MeasurableSpace Ω] (m N : ℕ) (A : ℕ → Set Ω) (P : Measure Ω) :
    1 - Real.exp (-(1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k)) <
      1 - Real.exp (-(1 / 2) * ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) -
        localIntersectionSum m N A P)) ↔
      localIntersectionSum m N A P <
        (((m : ℝ) - 1) / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k) := by
  rw [sub_lt_sub_iff_left, Real.exp_lt_exp, neg_mul, neg_mul, neg_lt_neg_iff]
  exact div_succ_mul_lt_half_sub_iff m _ _

/-- Converse exponential lower-bound comparison: the `(m + 1)⁻¹` residue-class lower bound strictly
exceeds the local-intersection lower bound if and only if
`((m - 1) / (m + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k) < localIntersectionSum m N A P`. -/
theorem localIntersection_bound_lt_finiteSample_bound_iff
    {Ω : Type*} [MeasurableSpace Ω] (m N : ℕ) (A : ℕ → Set Ω) (P : Measure Ω) :
    1 - Real.exp (-(1 / 2) * ((∑ k ∈ Finset.Icc 1 N, P.real (A k)) -
        localIntersectionSum m N A P)) <
      1 - Real.exp (-(1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k)) ↔
      (((m : ℝ) - 1) / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k) <
        localIntersectionSum m N A P := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hdiff :
      (∑ k ∈ Finset.Icc 1 N, P.real (A k)) -
        (2 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k) =
      (((m : ℝ) - 1) / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k) := by
    field_simp [hm]
    ring
  rw [sub_lt_sub_iff_left, Real.exp_lt_exp, neg_mul, neg_mul, neg_lt_neg_iff, ← hdiff]
  have h1 :
      (1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k) =
        ((2 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k)) / 2 := by
    ring
  rw [h1]
  constructor <;> intro h <;> linarith

end BoundComparison

/-! ### Moving-conjunction closed forms, regime separation, and joint non-vacuity -/

section MovingConjunctionRegimes

/-- At dependence range `m = 2`, every pair in `localPairFinset 2 N` has gap `1`, so
`weightedLocalIntersectionSum 2 N A P = (1 / 2) * localIntersectionSum 2 N A P`. -/
theorem weightedLocalIntersectionSum_two_eq_half_localIntersectionSum
    {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (A : ℕ → Set Ω) (P : Measure Ω) :
    weightedLocalIntersectionSum 2 N A P = (1 / 2) * localIntersectionSum 2 N A P := by
  rw [weightedLocalIntersectionSum_def, localIntersectionSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [mem_localPairFinset] at hq
  have hq2 : q.2 = q.1 + 1 := by omega
  rw [hq2, Nat.cast_add, Nat.cast_one]
  ring

/-- Successor recurrence for `localPairFinset 2`: whenever `1 ≤ N`, extending the horizon from `N`
to `N + 1` adjoins the single adjacent pair `(N, N + 1)`. -/
theorem localPairFinset_two_succ {N : ℕ} (hN : 1 ≤ N) :
    localPairFinset 2 (N + 1) = insert (N, N + 1) (localPairFinset 2 N) := by
  ext q
  simp only [mem_localPairFinset, Finset.mem_insert, Prod.ext_iff]
  omega

/-- Closed-form evaluation of `localIntersectionSum 2 N` for the width-`3` moving-conjunction events
`movingConjEvent 2` under `bernoulliHomMeasure ℕ p`: for `1 ≤ N`, the `N - 1` adjacent overlaps each
contribute `p ^ 4`. -/
theorem localIntersectionSum_two_movingConjEvent {N : ℕ} (hN : 1 ≤ N) (p : unitInterval) :
    localIntersectionSum 2 N (movingConjEvent 2) (bernoulliHomMeasure ℕ p) =
      ((N - 1 : ℕ) : ℝ) * (p : ℝ) ^ 4 := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [localIntersectionSum_one_right]
  | succ k hk ih =>
    have hnot_mem : (k, k + 1) ∉ localPairFinset 2 k := by
      rw [mem_localPairFinset]
      omega
    rw [localIntersectionSum_def, localPairFinset_two_succ hk, Finset.sum_insert hnot_mem,
      ← localIntersectionSum_def, ih, measureReal_movingConjEvent_inter_succ]
    have hcast : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.add_sub_cancel, Nat.cast_sub hk]
      ring
    rw [hcast]
    ring

private lemma sum_Icc_four_movingConjEvent_two (p : unitInterval) :
    ∑ k ∈ Finset.Icc 1 4, (bernoulliHomMeasure ℕ p).real (movingConjEvent 2 k) =
      4 * (p : ℝ) ^ 3 := by
  simp only [measureReal_movingConjEvent, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  norm_num

/-- Low-density regime (`p = 1 / 4`, `m = 2`, `N = 4`): for `movingConjEvent 2` under
`bernoulliHomMeasure ℕ ⟨1 / 4, ...⟩`, the second-order local-intersection lower bound is strictly
larger than the `(m + 1)⁻¹` residue-class lower bound (`3 / 256 < 1 / 48`). -/
theorem finiteSample_bound_lt_localIntersection_bound_movingConjEvent_quarter :
    1 - Real.exp (-(1 / (((2 : ℕ) : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc 1 4,
          (bernoulliHomMeasure ℕ ⟨1 / 4, by norm_num, by norm_num⟩).real (movingConjEvent 2 k)) <
      1 - Real.exp (-(1 / 2) *
        ((∑ k ∈ Finset.Icc 1 4,
            (bernoulliHomMeasure ℕ ⟨1 / 4, by norm_num, by norm_num⟩).real (movingConjEvent 2 k)) -
          localIntersectionSum 2 4 (movingConjEvent 2)
            (bernoulliHomMeasure ℕ ⟨1 / 4, by norm_num, by norm_num⟩))) := by
  rw [finiteSample_bound_lt_localIntersection_bound_iff]
  rw [localIntersectionSum_two_movingConjEvent (by norm_num : 1 ≤ 4),
    sum_Icc_four_movingConjEvent_two]
  norm_num

/-- Moderate-density regime (`p = 1 / 2`, `m = 2`, `N = 4`): for `movingConjEvent 2` under
`bernoulliHomMeasure ℕ ⟨1 / 2, ...⟩`, the `(m + 1)⁻¹` residue-class lower bound is strictly larger
than the second-order local-intersection lower bound (`1 / 6 < 3 / 16`). -/
theorem localIntersection_bound_lt_finiteSample_bound_movingConjEvent_half :
    1 - Real.exp (-(1 / 2) *
        ((∑ k ∈ Finset.Icc 1 4,
            (bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num, by norm_num⟩).real (movingConjEvent 2 k)) -
          localIntersectionSum 2 4 (movingConjEvent 2)
            (bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num, by norm_num⟩))) <
      1 - Real.exp (-(1 / (((2 : ℕ) : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc 1 4,
          (bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num, by norm_num⟩).real
            (movingConjEvent 2 k)) := by
  rw [localIntersection_bound_lt_finiteSample_bound_iff]
  rw [localIntersectionSum_two_movingConjEvent (by norm_num : 1 ≤ 4),
    sum_Icc_four_movingConjEvent_two]
  norm_num

/-- Joint intended-domain non-vacuity witness for `movingConjEvent 2` under
`P = bernoulliHomMeasure ℕ ⟨1 / 4, ...⟩` at `m = 2`, `N = 4`, and window function `φ n = 64 * n`:
simultaneously verifies global and restricted $2$-dependence, failure of $1$-dependence on
`Set.Icc 1 4` (strict minimality of `m = 2`), measurability, strict monotonicity and linear
cumulative-mass growth for `φ`, non-triviality `0 < P.real (⋃_{k=1}^4 A_k) < 1`, strict positivity
of both finite-sample lower bounds, and strict improvement of the local-intersection bound over the
`(m + 1)⁻¹` residue-class bound. -/
theorem joint_nonvacuity_movingConjEvent_two :
    (let P : Measure (ℕ → Bool) := bernoulliHomMeasure ℕ ⟨1 / 4, by norm_num, by norm_num⟩;
    IsMDependentEvents 2 (movingConjEvent 2) P ∧
      IsMDependentEventsOn (Set.Icc 1 4) 2 (movingConjEvent 2) P ∧
      IsMDependentEventsOn (Set.Ici 1) 2 (movingConjEvent 2) P ∧
      ¬ IsMDependentEventsOn (Set.Icc 1 4) 1 (movingConjEvent 2) P ∧
      (∀ k, MeasurableSet (movingConjEvent 2 k)) ∧
      StrictMono (fun n : ℕ ↦ 64 * n) ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (64 * n), P.real (movingConjEvent 2 k)) ∧
      0 < P.real (⋃ k ∈ Finset.Icc 1 4, movingConjEvent 2 k) ∧
      P.real (⋃ k ∈ Finset.Icc 1 4, movingConjEvent 2 k) < 1 ∧
      0 < 1 - Real.exp (-(1 / (((2 : ℕ) : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc 1 4, P.real (movingConjEvent 2 k)) ∧
      0 < 1 - Real.exp (-(1 / 2) *
        ((∑ k ∈ Finset.Icc 1 4, P.real (movingConjEvent 2 k)) -
          localIntersectionSum 2 4 (movingConjEvent 2) P)) ∧
      1 - Real.exp (-(1 / (((2 : ℕ) : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc 1 4, P.real (movingConjEvent 2 k)) <
        1 - Real.exp (-(1 / 2) *
          ((∑ k ∈ Finset.Icc 1 4, P.real (movingConjEvent 2 k)) -
            localIntersectionSum 2 4 (movingConjEvent 2) P))) := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let P : Measure (ℕ → Bool) := bernoulliHomMeasure ℕ p
  have hmdep : IsMDependentEvents 2 (movingConjEvent 2) P :=
    isMDependentEvents_movingConjEvent 2 p
  have hmeas : ∀ k, MeasurableSet (movingConjEvent 2 k) := measurableSet_movingConjEvent 2
  have hsum4 : ∑ k ∈ Finset.Icc 1 4, P.real (movingConjEvent 2 k) = 1 / 16 := by
    rw [sum_Icc_four_movingConjEvent_two]
    norm_num [p]
  have hbase_pos :
      0 < 1 - Real.exp (-(1 / (((2 : ℕ) : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc 1 4, P.real (movingConjEvent 2 k)) := by
    rw [hsum4]
    have hexp_lt : Real.exp (-(1 / (((2 : ℕ) : ℝ) + 1)) * (1 / 16 : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hlt_bounds :
      1 - Real.exp (-(1 / (((2 : ℕ) : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc 1 4, P.real (movingConjEvent 2 k)) <
        1 - Real.exp (-(1 / 2) *
          ((∑ k ∈ Finset.Icc 1 4, P.real (movingConjEvent 2 k)) -
            localIntersectionSum 2 4 (movingConjEvent 2) P)) :=
    finiteSample_bound_lt_localIntersection_bound_movingConjEvent_quarter
  have hloc_pos :
      0 < 1 - Real.exp (-(1 / 2) *
        ((∑ k ∈ Finset.Icc 1 4, P.real (movingConjEvent 2 k)) -
          localIntersectionSum 2 4 (movingConjEvent 2) P)) :=
    hbase_pos.trans hlt_bounds
  have hunion_ge :
      1 - Real.exp (-(1 / 2) *
        ((∑ k ∈ Finset.Icc 1 4, P.real (movingConjEvent 2 k)) -
          localIntersectionSum 2 4 (movingConjEvent 2) P)) ≤
        P.real (⋃ k ∈ Finset.Icc 1 4, movingConjEvent 2 k) :=
    hmdep.one_sub_exp_neg_half_sub_localIntersectionSum_le_measureReal_biUnion_Icc
      fun k _ ↦ hmeas k
  have hunion_lt : P.real (⋃ k ∈ Finset.Icc 1 4, movingConjEvent 2 k) < 1 := by
    have hle := measureReal_biUnion_finset_le (μ := P) (Finset.Icc 1 4) (movingConjEvent 2)
    linarith [hsum4]
  refine ⟨hmdep, hmdep.on (Set.Icc 1 4), hmdep.on (Set.Ici 1), ?_, hmeas, ?_, ?_,
    hloc_pos.trans_le hunion_ge, hunion_lt, hbase_pos, hloc_pos, hlt_bounds⟩
  · exact not_isMDependentEventsOn_pred_movingConjEvent (m := 2) (N := 4) (p := p)
      (by omega) (by omega) (by norm_num [p]) (by norm_num [p])
  · intro a b hab
    exact Nat.mul_lt_mul_of_pos_left hab (by norm_num)
  · intro n _
    simp only [measureReal_movingConjEvent, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    norm_num [p]
    linarith

end MovingConjunctionRegimes

end Papers.arxiv_2604_07750
