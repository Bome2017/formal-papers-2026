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
# Finite-Sample and Windowed Borel–Cantelli Inequalities Under $m$-Dependence

This module formalizes the residue-class finite-sample second Borel–Cantelli inequality under
$m$-dependence, its comparison with block-parity exponents and the independent $m = 0$ case, the
quantitative sliding-window rate corollary, infinite-horizon almost-sure occurrence under divergent
probability sums, and concrete moving-conjunction Bernoulli instantiations:

- **Residue-class sum decomposition and pigeonhole lower bound**
  (`Papers.arxiv_2604_07750.sum_Icc_eq_sum_range_filter_mod`,
  `Papers.arxiv_2604_07750.exists_mod_class_sum_ge_div_succ`): partitioning $\{1, \dots, N\}$ into
  the $m + 1$ residue classes modulo $m + 1$ decomposes $\sum_{k=1}^N f(k)$ and produces at least
  one residue class capturing mass $\ge \frac{1}{m + 1} \sum_{k=1}^N f(k)$.
- **Finite-sample $m$-dependent Borel–Cantelli inequality** (in `Papers.arxiv_2604_07750`:
  `IsMDependentEventsOn.measureReal_biInter_compl_Icc_le_exp_neg_div_succ_mul_sum`,
  `IsMDependentEventsOn.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc`,
  `IsMDependentEvents.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc`,
  `IsMDependentEvents.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_range`):
  for any $m$-dependent sequence of measurable events $(A_k)_{1 \le k \le N}$ on a probability
  space $(\Omega, \mathbb{P})$ and every $m \ge 0$,
  $$\mathbb{P}\!\left(\bigcup_{k=1}^N A_k\right) \ge
    1 - \exp\!\left(-\frac{1}{m + 1} \sum_{k=1}^N \mathbb{P}(A_k)\right),$$
  together with the $m = 0$ specialization and strict sharpness of the coefficient $1 / (m + 1)$
  over the block-parity constant $1 / (2m)$ for all $m \ge 2$.
- **Windowed rate inequality and infinite-horizon recovery**
  (`Papers.arxiv_2604_07750.lt_apply_add_of_le_sum_measureReal`,
  `Papers.arxiv_2604_07750.le_sum_measureReal_Icc_window`,
  `IsMDependentEventsOn.one_sub_exp_neg_div_succ_le_measureReal_biUnion_window`,
  `IsMDependentEvents.one_sub_exp_neg_div_succ_le_measureReal_biUnion_window`,
  `Papers.arxiv_2604_07750.IsMDependentEventsOn.measure_limsup_eq_one_of_tendsto_sum_atTop`,
  `Papers.arxiv_2604_07750.IsMDependentEvents.measure_limsup_eq_one_of_tendsto_sum_atTop`):
  if $\sum_{k=1}^{\phi(n)} \mathbb{P}(A_k) \ge n$ for all $n \ge 1$, then without assuming
  monotonicity of $\phi$, every $i \ge 0$ and $N \ge 1$ satisfy $i < \phi(i + N)$ and
  $$\mathbb{P}\!\left(\bigcup_{k=i+1}^{\phi(i+N)} A_k\right) \ge
    1 - \exp\!\left(-\frac{N}{m + 1}\right),$$
  which as $N \to \infty$ yields $\mathbb{P}(\limsup_{k \to \infty} A_{k+1}) = 1$ whenever
  $\sum_{k=1}^N \mathbb{P}(A_k) \to \infty$.
- **Moving-conjunction Bernoulli instantiations**
  (`Papers.arxiv_2604_07750.one_sub_exp_neg_div_succ_mul_le_measureReal_biUnion_movingConjEvent`,
  `Papers.arxiv_2604_07750.one_sub_exp_neg_div_succ_le_measureReal_biUnion_window_movingConjEvent`,
  `Papers.arxiv_2604_07750.measure_limsup_movingConjEvent_eq_one`): concrete non-vacuous
  realizations on width-$(m + 1)$ cylinder events under homogeneous Bernoulli product measure.

## Main declarations

- `Papers.arxiv_2604_07750.sum_Icc_eq_sum_range_filter_mod`,
  `Papers.arxiv_2604_07750.exists_mod_class_sum_ge_div_succ`
- `IsMDependentEventsOn.measureReal_biInter_compl_Icc_le_exp_neg_div_succ_mul_sum`,
  `IsMDependentEventsOn.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc`,
  `IsMDependentEvents.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc`,
  `IsMDependentEvents.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_range`,
  `IsMDependentEventsOn.one_sub_exp_neg_sum_le_measureReal_biUnion_Icc_zero`
- `Papers.arxiv_2604_07750.one_div_two_mul_eq_one_div_succ_one`,
  `Papers.arxiv_2604_07750.one_div_two_mul_lt_one_div_succ`,
  `Papers.arxiv_2604_07750.one_sub_exp_neg_div_two_mul_lt_div_succ`
- `Papers.arxiv_2604_07750.lt_apply_add_of_le_sum_measureReal`,
  `Papers.arxiv_2604_07750.le_sum_measureReal_Icc_window`,
  `IsMDependentEventsOn.one_sub_exp_neg_div_succ_le_measureReal_biUnion_window`,
  `IsMDependentEvents.one_sub_exp_neg_div_succ_le_measureReal_biUnion_window`,
  `Papers.arxiv_2604_07750.IsMDependentEventsOn.measure_limsup_eq_one_of_tendsto_sum_atTop`,
  `Papers.arxiv_2604_07750.IsMDependentEvents.measure_limsup_eq_one_of_tendsto_sum_atTop`
- `Papers.arxiv_2604_07750.one_sub_exp_neg_div_succ_mul_le_measureReal_biUnion_movingConjEvent`,
  `Papers.arxiv_2604_07750.one_sub_exp_neg_div_succ_le_measureReal_biUnion_window_movingConjEvent`,
  `Papers.arxiv_2604_07750.measure_limsup_movingConjEvent_eq_one`

## Source correspondence

- Chatchawan Panraksa, *"A finite-sample Borel–Cantelli inequality under $m$-dependence"*,
  `arXiv:2604.07750v1`:
  - Section 3 (`Main results`), residue-class partition and pigeonhole step (lines 191–234):
    `Papers.arxiv_2604_07750.sum_Icc_eq_sum_range_filter_mod`,
    `Papers.arxiv_2604_07750.exists_mod_class_sum_ge_div_succ`.
  - Section 3 (`Main results`), Theorem 2 (lines 176–246):
    `IsMDependentEventsOn.measureReal_biInter_compl_Icc_le_exp_neg_div_succ_mul_sum`,
    `IsMDependentEventsOn.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc`,
    `IsMDependentEvents.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc`,
    `IsMDependentEvents.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_range`.
  - Section 3 (`Main results`), comparison with the block/parity coefficient $1 / (2m)$ and
    $m = 0$ specialization (lines 249–256):
    `IsMDependentEventsOn.one_sub_exp_neg_sum_le_measureReal_biUnion_Icc_zero`,
    `Papers.arxiv_2604_07750.one_div_two_mul_eq_one_div_succ_one`,
    `Papers.arxiv_2604_07750.one_div_two_mul_lt_one_div_succ`,
    `Papers.arxiv_2604_07750.one_sub_exp_neg_div_two_mul_lt_div_succ`.
  - Section 3 (`Main results`), Corollary 3 (lines 258–305):
    `Papers.arxiv_2604_07750.lt_apply_add_of_le_sum_measureReal`,
    `Papers.arxiv_2604_07750.le_sum_measureReal_Icc_window`,
    `IsMDependentEventsOn.one_sub_exp_neg_div_succ_le_measureReal_biUnion_window`,
    `IsMDependentEvents.one_sub_exp_neg_div_succ_le_measureReal_biUnion_window`.
  - Section 1 (`Introduction`, lines 83–95) and Section 3, infinite-horizon $m$-dependent second
    Borel–Cantelli recovery:
    `Papers.arxiv_2604_07750.IsMDependentEventsOn.measure_limsup_eq_one_of_tendsto_sum_atTop`,
    `Papers.arxiv_2604_07750.IsMDependentEvents.measure_limsup_eq_one_of_tendsto_sum_atTop`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2604_07750

/-! ### Residue-class sum decomposition and pigeonhole bound -/

section ResidueClassPigeonhole

/-- Partitioning `Finset.Icc 1 N` into the `m + 1` residue classes modulo `m + 1` decomposes any
real-valued sum `∑ k ∈ Finset.Icc 1 N, f k`. -/
theorem sum_Icc_eq_sum_range_filter_mod (m N : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (m + 1), ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ k % (m + 1) = r), f k =
      ∑ k ∈ Finset.Icc 1 N, f k :=
  Finset.sum_fiberwise_of_maps_to
    (fun k _ ↦ Finset.mem_range.mpr (Nat.mod_lt k (Nat.succ_pos m))) f

/-- By averaging over the `m + 1` residue classes modulo `m + 1`, at least one residue class
`r ∈ Finset.range (m + 1)` has class sum at least `(∑ k ∈ Finset.Icc 1 N, f k) / (m + 1)`. -/
theorem exists_mod_class_sum_ge_div_succ {m N : ℕ} (f : ℕ → ℝ) :
    ∃ r ∈ Finset.range (m + 1),
      (∑ k ∈ Finset.Icc 1 N, f k) / ((m : ℝ) + 1) ≤
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ k % (m + 1) = r), f k := by
  by_contra! hlt
  have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hne hlt
  rw [sum_Icc_eq_sum_range_filter_mod, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    at hsum_lt
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hm_pos.ne'] at hsum_lt
  exact lt_irrefl _ hsum_lt

end ResidueClassPigeonhole

/-! ### Finite-sample $m$-dependent Borel–Cantelli inequality and exponent comparison -/

section FiniteSampleBound

/-- For any event sequence `A` that is $m$-dependent on `Set.Icc 1 N` with measurable events
`A k` (`1 ≤ k ≤ N`) on a probability space, the joint complement probability satisfies
`P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) ≤
  Real.exp (-(1 / (m + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k))`. -/
theorem IsMDependentEventsOn.measureReal_biInter_compl_Icc_le_exp_neg_div_succ_mul_sum
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEventsOn (Set.Icc 1 N) m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) ≤
      Real.exp (-(1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k)) := by
  obtain ⟨r, _, hr_sum⟩ := exists_mod_class_sum_ge_div_succ (m := m) (N := N) fun k ↦ P.real (A k)
  let Jr : Finset ℕ := (Finset.Icc 1 N).filter fun k ↦ k % (m + 1) = r
  have hJr_sub : Jr ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hJr_set : (Jr : Set ℕ) ⊆ Set.Icc 1 N := by
    simpa only [Finset.coe_Icc] using Finset.coe_subset.mpr hJr_sub
  have hJr_sep : (Jr : Set ℕ).Pairwise fun i j ↦ m < ((i : ℤ) - (j : ℤ)).natAbs :=
    pairwise_lt_natAbs_of_mod_eq fun i hi j hj ↦ by
      rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
  have hmono : P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) ≤ P.real (⋂ k ∈ Jr, (A k)ᶜ) :=
    measureReal_mono (Set.biInter_subset_biInter_left hJr_sub) (measure_ne_top P _)
  have hexp_Jr : P.real (⋂ k ∈ Jr, (A k)ᶜ) ≤ Real.exp (-∑ k ∈ Jr, P.real (A k)) :=
    hmdep.measureReal_biInter_compl_le_exp_neg_sum hJr_set (fun k hk ↦ hA k (hJr_sub hk)) hJr_sep
  refine hmono.trans (hexp_Jr.trans (Real.exp_le_exp.mpr ?_))
  have hdiv_eq :
      -(1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k) =
        -((∑ k ∈ Finset.Icc 1 N, P.real (A k)) / ((m : ℝ) + 1)) := by
    ring
  rw [hdiv_eq]
  exact neg_le_neg hr_sum

/-- Finite-sample Borel–Cantelli inequality under $m$-dependence on `Set.Icc 1 N`: for any
`m, N : ℕ` and any $m$-dependent family of measurable events `(A k)_{1 ≤ k ≤ N}` on a probability
space,
`1 - Real.exp (-(1 / (m + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k)) ≤
  P.real (⋃ k ∈ Finset.Icc 1 N, A k)`. -/
theorem IsMDependentEventsOn.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEventsOn (Set.Icc 1 N) m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have hde_morgan : (⋃ k ∈ Finset.Icc 1 N, A k)ᶜ = ⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ := by
    ext ω; simp
  have hadd := probReal_add_probReal_compl (μ := P) ((Finset.Icc 1 N).measurableSet_biUnion hA)
  rw [hde_morgan] at hadd
  linarith [hmdep.measureReal_biInter_compl_Icc_le_exp_neg_div_succ_mul_sum hA]

/-- Finite-sample Borel–Cantelli inequality on `Finset.Icc 1 N` for globally $m$-dependent
sequences of measurable events. -/
theorem IsMDependentEvents.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEvents m A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-(1 / ((m : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 N, P.real (A k)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) :=
  (hmdep.on (Set.Icc 1 N)).one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc hA

/-- Zero-indexed `Finset.range N` form of the finite-sample $m$-dependent Borel–Cantelli
inequality for globally $m$-dependent event sequences. -/
theorem IsMDependentEvents.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_range
    {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEvents m A P)
    (hA : ∀ j ∈ Finset.range N, MeasurableSet (A j)) :
    1 - Real.exp (-(1 / ((m : ℝ) + 1)) * ∑ j ∈ Finset.range N, P.real (A j)) ≤
      P.real (⋃ j ∈ Finset.range N, A j) := by
  have hmdep' := hmdep.shift_sub_one_Icc N
  have hbound := hmdep'.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc
    fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact hA (k - 1) (Finset.mem_range.mpr (by omega))
  have hsum : ∑ k ∈ Finset.Icc 1 N, P.real (A (k - 1)) = ∑ j ∈ Finset.range N, P.real (A j) := by
    refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_range.mpr (by omega)
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      omega
    · intro j _
      omega
  have hunion : (⋃ k ∈ Finset.Icc 1 N, A (k - 1)) = ⋃ j ∈ Finset.range N, A j := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun ⟨k, hk, hω⟩ ↦ ⟨k - 1, by omega, hω⟩,
      fun ⟨j, hj, hω⟩ ↦ ⟨j + 1, ⟨by omega, by omega⟩, by simpa using hω⟩⟩
  rwa [hsum, hunion] at hbound

/-- Specialization of the finite-sample $m$-dependent Borel–Cantelli inequality to `m = 0`
(`0`-dependent, hence mutually independent, events on `Set.Icc 1 N`):
`1 - Real.exp (-∑ k ∈ Finset.Icc 1 N, P.real (A k)) ≤ P.real (⋃ k ∈ Finset.Icc 1 N, A k)`. -/
theorem IsMDependentEventsOn.one_sub_exp_neg_sum_le_measureReal_biUnion_Icc_zero
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEventsOn (Set.Icc 1 N) 0 A P)
    (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k)) :
    1 - Real.exp (-∑ k ∈ Finset.Icc 1 N, P.real (A k)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  simpa using hmdep.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc hA

/-- At dependence range `m = 1`, the block-parity exponent `1 / (2 * m)` coincides with the
residue-class exponent `1 / (m + 1)`. -/
theorem one_div_two_mul_eq_one_div_succ_one :
    (1 : ℝ) / (2 * (1 : ℕ)) = 1 / ((1 : ℕ) + 1) := by
  norm_num

/-- For every dependence range `m ≥ 2`, the residue-class exponent `1 / (m + 1)` strictly exceeds
the block-parity exponent `1 / (2 * m)`. -/
theorem one_div_two_mul_lt_one_div_succ {m : ℕ} (hm : 2 ≤ m) :
    1 / (2 * (m : ℝ)) < 1 / ((m : ℝ) + 1) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- For every dependence range `m ≥ 2` and positive cumulative probability mass `0 < S`, the
residue-class lower bound `1 - Real.exp (-(1 / (m + 1)) * S)` is strictly sharper than
`1 - Real.exp (-(1 / (2 * m)) * S)`. -/
theorem one_sub_exp_neg_div_two_mul_lt_div_succ {m : ℕ} {S : ℝ} (hm : 2 ≤ m) (hS : 0 < S) :
    1 - Real.exp (-(1 / (2 * (m : ℝ))) * S) < 1 - Real.exp (-(1 / ((m : ℝ) + 1)) * S) := by
  have hmul : (1 / (2 * (m : ℝ))) * S < (1 / ((m : ℝ) + 1)) * S :=
    mul_lt_mul_of_pos_right (one_div_two_mul_lt_one_div_succ hm) hS
  have hexp : Real.exp (-(1 / ((m : ℝ) + 1)) * S) < Real.exp (-(1 / (2 * (m : ℝ))) * S) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

end FiniteSampleBound

/-! ### Quantitative finite-window corollary and infinite-horizon recovery -/

section WindowedAndLimsup

/-- If `φ : ℕ → ℕ` satisfies `(n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (φ n), P.real (A k)` for all `1 ≤ n`
on a probability space, then `i < φ (i + N)` holds automatically for every `i : ℕ` and `1 ≤ N`
(without any monotonicity assumption on `φ`). -/
theorem lt_apply_add_of_le_sum_measureReal
    {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → ℕ}
    (hφ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (φ n), P.real (A k))
    (i : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    i < φ (i + N) := by
  have hiN : 1 ≤ i + N := le_trans hN (Nat.le_add_left N i)
  have hsum_ge : ((i + N : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (φ (i + N)), P.real (A k) :=
    hφ (i + N) hiN
  have hsum_le : ∑ k ∈ Finset.Icc 1 (φ (i + N)), P.real (A k) ≤ (φ (i + N) : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 (φ (i + N)), P.real (A k)
        ≤ ∑ _k ∈ Finset.Icc 1 (φ (i + N)), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
      _ = ((Finset.Icc 1 (φ (i + N))).card : ℝ) := by simp
      _ = (φ (i + N) : ℝ) := by
          rw [Nat.card_Icc]
          exact_mod_cast (show φ (i + N) + 1 - 1 = φ (i + N) by omega)
  have hle_nat : i + N ≤ φ (i + N) := Nat.cast_le.mp (hsum_ge.trans hsum_le)
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right hN) hle_nat

/-- On a probability space, if `(n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (φ n), P.real (A k)` for all `1 ≤ n`,
then every window `Finset.Icc (i + 1) (φ (i + N))` with `1 ≤ N` carries cumulative probability
mass at least `N`. -/
theorem le_sum_measureReal_Icc_window
    {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Set Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → ℕ}
    (hφ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (φ n), P.real (A k))
    (i : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ≤ ∑ k ∈ Finset.Icc (i + 1) (φ (i + N)), P.real (A k) := by
  have hi_lt : i < φ (i + N) := lt_apply_add_of_le_sum_measureReal hφ i hN
  have hpart : Finset.Icc 1 (φ (i + N)) =
      Finset.Icc 1 i ∪ Finset.Icc (i + 1) (φ (i + N)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Icc (i + 1) (φ (i + N))) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hsplit : ∑ k ∈ Finset.Icc 1 (φ (i + N)), P.real (A k) =
      ∑ k ∈ Finset.Icc 1 i, P.real (A k) +
        ∑ k ∈ Finset.Icc (i + 1) (φ (i + N)), P.real (A k) := by
    rw [hpart, Finset.sum_union hdisj]
  have hhead_le : ∑ k ∈ Finset.Icc 1 i, P.real (A k) ≤ (i : ℝ) := by
    calc ∑ k ∈ Finset.Icc 1 i, P.real (A k)
        ≤ ∑ _k ∈ Finset.Icc 1 i, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
      _ = ((Finset.Icc 1 i).card : ℝ) := by simp
      _ = (i : ℝ) := by
          rw [Nat.card_Icc]
          exact_mod_cast (show i + 1 - 1 = i by omega)
  have hfull_ge : (i : ℝ) + (N : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (φ (i + N)), P.real (A k) := by
    simpa only [Nat.cast_add] using hφ (i + N) (le_trans hN (Nat.le_add_left N i))
  linarith

/-- Quantitative finite-window Borel–Cantelli inequality under $m$-dependence on `Set.Ici 1`: if
`(A k)_{k ≥ 1}` is $m$-dependent and measurable with
`(n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (φ n), P.real (A k)` for all `1 ≤ n`, then for every `i : ℕ` and
`1 ≤ N`, `1 - Real.exp (-N / (m + 1)) ≤ P.real (⋃ k ∈ Finset.Icc (i + 1) (φ (i + N)), A k)`. -/
theorem IsMDependentEventsOn.one_sub_exp_neg_div_succ_le_measureReal_biUnion_window
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEventsOn (Set.Ici 1) m A P)
    (hA : ∀ k, 1 ≤ k → MeasurableSet (A k))
    {φ : ℕ → ℕ}
    (hφ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (φ n), P.real (A k))
    (i : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    1 - Real.exp (-(N : ℝ) / ((m : ℝ) + 1)) ≤
      P.real (⋃ k ∈ Finset.Icc (i + 1) (φ (i + N)), A k) := by
  have hi_lt : i < φ (i + N) := lt_apply_add_of_le_sum_measureReal hφ i hN
  let L : ℕ := φ (i + N) - i
  have hshift_bound :=
    (hmdep.shift_Ici_to_Icc i L).one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc
      fun k hk ↦ hA (i + k) (by rw [Finset.mem_Icc] at hk; omega)
  have hsum_eq :
      ∑ k ∈ Finset.Icc 1 L, P.real (A (i + k)) =
        ∑ j ∈ Finset.Icc (i + 1) (φ (i + N)), P.real (A j) := by
    refine Finset.sum_nbij' (i + ·) (· - i) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      omega
  have hunion_eq :
      (⋃ k ∈ Finset.Icc 1 L, A (i + k)) = ⋃ j ∈ Finset.Icc (i + 1) (φ (i + N)), A j := by
    ext ω
    simp only [Set.mem_iUnion, Finset.mem_Icc]
    exact ⟨fun ⟨k, hk, hω⟩ ↦ ⟨i + k, ⟨by omega, by omega⟩, hω⟩,
      fun ⟨j, hj, hω⟩ ↦ ⟨j - i, ⟨by omega, by omega⟩, by rwa [show i + (j - i) = j by omega]⟩⟩
  rw [hsum_eq, hunion_eq] at hshift_bound
  have hwin_sum := le_sum_measureReal_Icc_window hφ i hN
  have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hexp_le :
      Real.exp (-(1 / ((m : ℝ) + 1)) * ∑ j ∈ Finset.Icc (i + 1) (φ (i + N)), P.real (A j)) ≤
        Real.exp (-(N : ℝ) / ((m : ℝ) + 1)) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonpos_left hwin_sum (neg_nonpos.mpr hm_pos.le)
    linarith [show -(1 / ((m : ℝ) + 1)) * (N : ℝ) = -(N : ℝ) / ((m : ℝ) + 1) by ring]
  linarith

/-- Quantitative finite-window Borel–Cantelli inequality for globally $m$-dependent sequences of
measurable events. -/
theorem IsMDependentEvents.one_sub_exp_neg_div_succ_le_measureReal_biUnion_window
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEvents m A P)
    (hA : ∀ k, 1 ≤ k → MeasurableSet (A k))
    {φ : ℕ → ℕ}
    (hφ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (φ n), P.real (A k))
    (i : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    1 - Real.exp (-(N : ℝ) / ((m : ℝ) + 1)) ≤
      P.real (⋃ k ∈ Finset.Icc (i + 1) (φ (i + N)), A k) :=
  (hmdep.on (Set.Ici 1)).one_sub_exp_neg_div_succ_le_measureReal_biUnion_window hA hφ i hN

/-- Infinite-horizon second Borel–Cantelli theorem under $m$-dependence on `Set.Ici 1`: if
`(A k)_{k ≥ 1}` is $m$-dependent and measurable and `∑ k ∈ Finset.Icc 1 N, P.real (A k) → ∞` as
`N → ∞`, then `P (Filter.limsup (fun k ↦ A (k + 1)) Filter.atTop) = 1`. -/
theorem IsMDependentEventsOn.measure_limsup_eq_one_of_tendsto_sum_atTop
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEventsOn (Set.Ici 1) m A P)
    (hA : ∀ k, 1 ≤ k → MeasurableSet (A k))
    (hdiv : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.Icc 1 N, P.real (A k))
      Filter.atTop Filter.atTop) :
    P (Filter.limsup (fun k ↦ A (k + 1)) Filter.atTop) = 1 := by
  have hex : ∀ n : ℕ, ∃ M : ℕ, (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 M, P.real (A k) :=
    fun n ↦ (hdiv.eventually_ge_atTop (n : ℝ)).exists
  let φ : ℕ → ℕ := fun n ↦ (hex n).choose
  have hφ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (φ n), P.real (A k) :=
    fun n _ ↦ (hex n).choose_spec
  have htail_one : ∀ i : ℕ, P (⋃ j ≥ i, A (j + 1)) = 1 := by
    intro i
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have htend_div :
        Tendsto (fun N : ℕ ↦ (1 / ((m : ℝ) + 1)) * (N : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hm_pos tendsto_natCast_atTop_atTop
    have htend_lhs :
        Tendsto (fun N : ℕ ↦ 1 - Real.exp (-(N : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 1) := by
      have hrew : (fun N : ℕ ↦ 1 - Real.exp (-(N : ℝ) / ((m : ℝ) + 1))) =
          fun N : ℕ ↦ 1 - Real.exp (-((1 / ((m : ℝ) + 1)) * (N : ℝ))) := by
        ext N; congr 2; ring
      rw [hrew]
      simpa using tendsto_const_nhds.sub
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htend_div))
    have hge_one : 1 ≤ P.real (⋃ j ≥ i, A (j + 1)) := by
      refine le_of_tendsto htend_lhs ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
      refine (hmdep.one_sub_exp_neg_div_succ_le_measureReal_biUnion_window hA hφ i hN).trans ?_
      refine measureReal_mono (Set.iUnion₂_subset fun k hk ↦ ?_) (measure_ne_top P _)
      rw [Finset.mem_Icc] at hk
      refine Set.subset_iUnion₂_of_subset (k - 1) (by omega) ?_
      rw [show k - 1 + 1 = k by omega]
    have hreal_eq : P.real (⋃ j ≥ i, A (j + 1)) = 1 := le_antisymm measureReal_le_one hge_one
    rw [← ofReal_measureReal (h := measure_ne_top P _), hreal_eq, ENNReal.ofReal_one]
  have hlim : P (Filter.limsup (fun k ↦ A (k + 1)) Filter.atTop) =
      ⨅ i : ℕ, P (⋃ j ≥ i, A (j + 1)) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    simp only [iInf_eq_iInter, iSup_eq_iUnion]
    exact Antitone.measure_iInter
      (fun _ _ hij ↦ Set.iUnion₂_mono' fun j hj ↦ ⟨j, hij.trans hj, Subset.rfl⟩)
      (fun _ ↦ (MeasurableSet.iUnion fun j ↦
        MeasurableSet.iUnion fun _ ↦ hA (j + 1) (by omega)).nullMeasurableSet)
      ⟨0, measure_ne_top P _⟩
  rw [hlim]
  simp [htail_one]

/-- Infinite-horizon second Borel–Cantelli theorem for globally $m$-dependent sequences of
measurable events with divergent cumulative probabilities. -/
theorem IsMDependentEvents.measure_limsup_eq_one_of_tendsto_sum_atTop
    {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {A : ℕ → Set Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hmdep : IsMDependentEvents m A P)
    (hA : ∀ k, 1 ≤ k → MeasurableSet (A k))
    (hdiv : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.Icc 1 N, P.real (A k))
      Filter.atTop Filter.atTop) :
    P (Filter.limsup (fun k ↦ A (k + 1)) Filter.atTop) = 1 :=
  (hmdep.on (Set.Ici 1)).measure_limsup_eq_one_of_tendsto_sum_atTop hA hdiv

end WindowedAndLimsup

/-! ### Moving-conjunction Bernoulli instantiations -/

section MovingConjunctionBenchmarks

/-- Concrete instantiation of the finite-sample $m$-dependent Borel–Cantelli inequality for the
width-`(m + 1)` moving-conjunction cylinder events `movingConjEvent m` under
`bernoulliHomMeasure ℕ p`. -/
theorem one_sub_exp_neg_div_succ_mul_le_measureReal_biUnion_movingConjEvent
    (m N : ℕ) (p : unitInterval) :
    1 - Real.exp (-(1 / ((m : ℝ) + 1)) * ((N : ℝ) * (p : ℝ) ^ (m + 1))) ≤
      (bernoulliHomMeasure ℕ p).real (⋃ k ∈ Finset.Icc 1 N, movingConjEvent m k) := by
  have hmdep := isMDependentEventsOn_movingConjEvent (Set.Icc 1 N) m p
  have hbound := hmdep.one_sub_exp_neg_div_succ_mul_sum_le_measureReal_biUnion_Icc
    fun k _ ↦ measurableSet_movingConjEvent m k
  have hsum : ∑ k ∈ Finset.Icc 1 N, (bernoulliHomMeasure ℕ p).real (movingConjEvent m k) =
      (N : ℝ) * (p : ℝ) ^ (m + 1) := by
    simp only [measureReal_movingConjEvent, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
  rwa [hsum] at hbound

/-- Concrete instantiation of the finite-window $m$-dependent Borel–Cantelli inequality for
`movingConjEvent m` under `bernoulliHomMeasure ℕ p` with `0 < (p : ℝ)`. -/
theorem one_sub_exp_neg_div_succ_le_measureReal_biUnion_window_movingConjEvent
    (m i : ℕ) {N : ℕ} (hN : 1 ≤ N) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    1 - Real.exp (-(N : ℝ) / ((m : ℝ) + 1)) ≤
      (bernoulliHomMeasure ℕ p).real
        (⋃ k ∈ Finset.Icc (i + 1) ⌈(i + N : ℝ) / (p : ℝ) ^ (m + 1)⌉₊, movingConjEvent m k) := by
  have hp_pow : 0 < (p : ℝ) ^ (m + 1) := pow_pos hp (m + 1)
  let φ : ℕ → ℕ := fun n ↦ ⌈(n : ℝ) / (p : ℝ) ^ (m + 1)⌉₊
  have hφ : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 (φ n), (bernoulliHomMeasure ℕ p).real (movingConjEvent m k) := by
    intro n _
    have hsum : ∑ k ∈ Finset.Icc 1 (φ n), (bernoulliHomMeasure ℕ p).real (movingConjEvent m k) =
        (φ n : ℝ) * (p : ℝ) ^ (m + 1) := by
      simp only [measureReal_movingConjEvent, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul]
    rw [hsum]
    exact (div_le_iff₀ hp_pow).mp (Nat.le_ceil _)
  have hwin :=
    (isMDependentEvents_movingConjEvent m p).one_sub_exp_neg_div_succ_le_measureReal_biUnion_window
      (fun k _ ↦ measurableSet_movingConjEvent m k) hφ i hN
  simpa only [φ, Nat.cast_add] using hwin

/-- For any positive Bernoulli parameter `0 < (p : ℝ)`, infinitely many width-`(m + 1)`
moving-conjunction events `movingConjEvent m (k + 1)` occur almost surely under
`bernoulliHomMeasure ℕ p`. -/
theorem measure_limsup_movingConjEvent_eq_one (m : ℕ) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    bernoulliHomMeasure ℕ p (Filter.limsup (fun k ↦ movingConjEvent m (k + 1)) Filter.atTop) =
      1 := by
  refine (isMDependentEvents_movingConjEvent m p).measure_limsup_eq_one_of_tendsto_sum_atTop
    (fun k _ ↦ measurableSet_movingConjEvent m k) ?_
  have hp_pow : 0 < (p : ℝ) ^ (m + 1) := pow_pos hp (m + 1)
  have hsum : (fun N : ℕ ↦
        ∑ k ∈ Finset.Icc 1 N, (bernoulliHomMeasure ℕ p).real (movingConjEvent m k)) =
      fun N : ℕ ↦ (N : ℝ) * (p : ℝ) ^ (m + 1) := by
    ext N
    simp only [measureReal_movingConjEvent, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
  rw [hsum]
  exact Tendsto.atTop_mul_const hp_pow tendsto_natCast_atTop_atTop

end MovingConjunctionBenchmarks

end Papers.arxiv_2604_07750
