module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Klass, Victor H. de la Pena,
   "Beyond Wald's Equation and the Optional Sampling Theorem", arXiv:2601.17175 (v2),
   https://arxiv.org/abs/2601.17175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Stopping

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Characterization of Integrability of Stopped Nonnegative Processes (Section 3.1, Theorem 3.1)

This module formalizes Section 3.1 (`Theorem 3.1`) of Michael J. Klass and Victor H. de la Peña,
*"Beyond Wald's Equation and the Optional Sampling Theorem"* (`arXiv:2601.17175v2`,
`arXiv.tex`, lines 79–97), under standard Lean axioms.

## Main Results

* `Papers.arxiv_2601_17175.lintegral_stoppedValue_lt_top_iff_tendsto_tail` and
  `Papers.arxiv_2601_17175.lintegral_stoppedValue_lt_top_iff_tendsto_strictTail`:
  For any nonnegative `ℱ`-adapted sequence `Z : ℕ → Ω → ℝ` with `Integrable (Z n) μ` for all `n`
  and any `ℱ`-stopping time `T : Ω → WithTop ℕ`,
  `∫⁻ ω in {ω | T ω < ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ < ⊤` if and only if
  `∫⁻ ω in {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ → 0`
  (equivalently, over `{ω | (n : WithTop ℕ) < T ω ∧ T ω < ⊤}`) as `n → ∞`.
* `Papers.arxiv_2601_17175.integrableOn_stoppedValue_lt_top_iff_tendsto_lintegral_tail`,
  `Papers.arxiv_2601_17175.integrableOn_stoppedValue_lt_top_iff_tendsto_tail`,
  `Papers.arxiv_2601_17175.integrableOn_stoppedValue_lt_top_iff_tendsto_strictTail`, and
  `Papers.arxiv_2601_17175.integrableOn_stoppedValue_lt_top_iff_exists_tail`:
  Bochner `IntegrableOn` equivalents guarding against Lean's totalization of non-integrable
  Bochner integrals to `0`.
* `Papers.arxiv_2601_17175.exists_nonvacuous_theorem_3_1_integrable` and
  `Papers.arxiv_2601_17175.exists_nonvacuous_theorem_3_1_nonintegrable`:
  Concrete non-vacuity witnesses on `(ℕ, geomProbMeasure)` with `P(T = ⊤) = 1 / 2 > 0`
  exhibiting both the finite-stopped-expectation regime and the infinite-stopped-expectation
  regime.
-/

public section

open Filter MeasureTheory Finset Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2601_17175

/-! ### 1. Measurability and Tail-Splitting Identities -/

private lemma measurableSet_le_nat {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    MeasurableSet {ω | T ω ≤ (n : WithTop ℕ)} :=
  ℱ.le n _ (hT n)

private lemma setOf_lt_succ_nat_eq_le {Ω : Type*} (T : Ω → WithTop ℕ) (n : ℕ) :
    {ω | T ω < ((n + 1 : ℕ) : WithTop ℕ)} = {ω | T ω ≤ (n : WithTop ℕ)} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  rcases eq_or_ne (T ω) ⊤ with htop | hne
  · simp [htop]
  · lift T ω to ℕ using hne with k hk
    change (WithTop.some k < WithTop.some (n + 1)) ↔ (WithTop.some k ≤ WithTop.some n)
    simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]
    omega

private lemma measurableSet_lt_nat {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    MeasurableSet {ω | T ω < (n : WithTop ℕ)} := by
  rcases n with _ | n
  · have h0 : {ω | T ω < ((0 : ℕ) : WithTop ℕ)} = ∅ := by ext ω; simp
    exact h0 ▸ MeasurableSet.empty
  · rw [setOf_lt_succ_nat_eq_le]
    exact measurableSet_le_nat hT n

private lemma measurableSet_eq_nat {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    MeasurableSet {ω | T ω = (n : WithTop ℕ)} :=
  ℱ.le n _ (hT.measurableSet_eq_of_countable n)

private lemma measurableSet_lt_top_of_stopping {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    MeasurableSet {ω | T ω < ⊤} := by
  have heq : {ω | T ω < ⊤} = ⋃ n : ℕ, {ω | T ω ≤ (n : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      lift T ω to ℕ using h.ne with k hk
      exact ⟨k, le_rfl⟩
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (WithTop.coe_lt_top n)
  rw [heq]
  exact MeasurableSet.iUnion (measurableSet_le_nat hT)

private lemma measurableSet_ge_and_lt_top {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    MeasurableSet {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤} := by
  have heq : {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤} =
      {ω | T ω < (n : WithTop ℕ)}ᶜ ∩ {ω | T ω < ⊤} := by
    ext ω
    simp [not_lt]
  rw [heq]
  exact (measurableSet_lt_nat hT n).compl.inter (measurableSet_lt_top_of_stopping hT)

private lemma setOf_lt_and_lt_top_eq_succ_le_and_lt_top {Ω : Type*} (T : Ω → WithTop ℕ) (n : ℕ) :
    {ω | (n : WithTop ℕ) < T ω ∧ T ω < ⊤} =
      {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ T ω ∧ T ω < ⊤} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  rcases eq_or_ne (T ω) ⊤ with htop | hne
  · simp [htop]
  · lift T ω to ℕ using hne with k hk
    change (WithTop.some n < WithTop.some k ∧ WithTop.some k < ⊤) ↔
      (WithTop.some (n + 1) ≤ WithTop.some k ∧ WithTop.some k < ⊤)
    simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe, WithTop.coe_lt_top, and_true]
    omega

private lemma setOf_lt_nat_eq_biUnion {Ω : Type*} (T : Ω → WithTop ℕ) (n : ℕ) :
    {ω | T ω < (n : WithTop ℕ)} = ⋃ k ∈ Finset.range n, {ω | T ω = (k : WithTop ℕ)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
  constructor
  · intro h
    have htop : T ω ≠ ⊤ := (h.trans (WithTop.coe_lt_top n)).ne
    lift T ω to ℕ using htop with k hk
    exact ⟨k, WithTop.coe_lt_coe.mp h, rfl⟩
  · rintro ⟨k, hkn, hk⟩
    rw [hk]
    exact WithTop.coe_lt_coe.mpr hkn

private lemma setOf_lt_top_eq_iUnion_lt {Ω : Type*} (T : Ω → WithTop ℕ) :
    {ω | T ω < ⊤} = ⋃ n : ℕ, {ω | T ω < (n : WithTop ℕ)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    lift T ω to ℕ using h.ne with k hk
    exact ⟨k + 1, WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)⟩
  · rintro ⟨n, hn⟩
    exact hn.trans (WithTop.coe_lt_top n)

/-- On `{ω | T ω < ⊤}`, `stoppedValue Z T` is `AEStronglyMeasurable` whenever `Z` is adapted and
`T` is a stopping time. -/
theorem aestronglyMeasurable_stoppedValue_lt_top {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ} (hZ : Adapted ℱ Z)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    AEStronglyMeasurable ({ω | T ω < ⊤}.indicator (stoppedValue Z T)) μ := by
  have hZ_strong : StronglyAdapted ℱ Z := hZ.stronglyAdapted
  have hlim : ∀ ω, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
        {ω' | T ω' = (n : WithTop ℕ)}.indicator (Z n) ω)
      atTop (𝓝 ({ω' | T ω' < ⊤}.indicator (stoppedValue Z T) ω)) := fun ω ↦ by
    by_cases hlt : T ω < ⊤
    · have hmem : ω ∈ {ω' | T ω' < ⊤} := hlt
      lift T ω to ℕ using hlt.ne with k hk
      refine tendsto_atTop_of_eventually_const (i₀ := k) fun N hN ↦ ?_
      rw [Set.indicator_of_mem hmem, Finset.sum_eq_single k]
      · rw [Set.indicator_of_mem (show ω ∈ {ω' | T ω' = (k : WithTop ℕ)} from hk.symm)]
        simp only [stoppedValue, ← hk]; rfl
      · intro j _ hjk
        exact Set.indicator_of_notMem
          (fun (hEq : T ω = (j : WithTop ℕ)) ↦
            hjk (WithTop.coe_inj.mp (hk.trans hEq).symm)) _
      · exact fun hk_not ↦ (hk_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hN))).elim
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ ↦ ?_
      rw [Set.indicator_of_notMem hlt, Finset.sum_eq_zero]
      exact fun j _ ↦ Set.indicator_of_notMem
        (fun (hj : T ω = (j : WithTop ℕ)) ↦ hlt (hj.trans_lt (WithTop.coe_lt_top j))) _
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range (N + 1)) fun n _ ↦
      ((hZ_strong n).mono (ℱ.le n)).aestronglyMeasurable.indicator (measurableSet_eq_nat hT n))
    (Eventually.of_forall hlim)

/-- On `{ω | T ω < (n : WithTop ℕ)}`, `stoppedValue Z T` is always integrable when each `Z k` is
integrable and `T` is a stopping time. -/
theorem integrableOn_stoppedValue_lt_coe {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ}
    (hZ_int : ∀ n, Integrable (Z n) μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (n : ℕ) :
    IntegrableOn (stoppedValue Z T) {ω | T ω < (n : WithTop ℕ)} μ := by
  rw [setOf_lt_nat_eq_biUnion]
  refine integrableOn_finset_iUnion.mpr fun k _ ↦ ?_
  have heq : Set.EqOn (stoppedValue Z T) (Z k) {ω | T ω = (k : WithTop ℕ)} := by
    intro ω hω
    change Z (T ω).untopA ω = Z k ω
    rw [hω]
    rfl
  exact (hZ_int k).integrableOn.congr_fun heq.symm (measurableSet_eq_nat hT k)

/-- The Lebesgue integral of `ENNReal.ofReal (stoppedValue Z T ω)` over `{ω | T ω < n}` is
finite for every `n : ℕ`. -/
theorem lintegral_stoppedValue_lt_coe_lt_top {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ}
    (hZ_int : ∀ n, Integrable (Z n) μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (n : ℕ) :
    ∫⁻ ω in {ω | T ω < (n : WithTop ℕ)}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ < ⊤ := by
  have hint := integrableOn_stoppedValue_lt_coe hZ_int hT n
  have hle :
      ∫⁻ ω in {ω | T ω < (n : WithTop ℕ)}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ ≤
        ∫⁻ ω in {ω | T ω < (n : WithTop ℕ)}, ‖stoppedValue Z T ω‖ₑ ∂μ := by
    refine setLIntegral_mono' (measurableSet_lt_nat hT n) fun ω _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact lt_of_le_of_lt hle hint.2

/-- Monotone convergence of the truncated Lebesgue integrals:
`∫⁻_{T < n} ENNReal.ofReal (Z_T) ∂μ → ∫⁻_{T < ⊤} ENNReal.ofReal (Z_T) ∂μ` as `n → ∞`. -/
theorem tendsto_lintegral_stoppedValue_lt_coe {Ω : Type*} {m0 : MeasurableSpace Ω}
    (Z : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (μ : Measure Ω) :
    Tendsto
      (fun n : ℕ ↦
        ∫⁻ ω in {ω | T ω < (n : WithTop ℕ)}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ)
      atTop
      (𝓝 (∫⁻ ω in {ω | T ω < ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ)) := by
  have hmono : Monotone (fun n : ℕ ↦
      ∫⁻ ω in {ω | T ω < (n : WithTop ℕ)}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ) :=
    fun _ _ hmn ↦ lintegral_mono_set fun _ hω ↦ hω.trans_le (WithTop.coe_le_coe.mpr hmn)
  have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ {ω | T ω < (n : WithTop ℕ)}) :=
    fun m n ↦ ⟨max m n,
      fun _ h ↦ h.trans_le (WithTop.coe_le_coe.mpr (le_max_left m n)),
      fun _ h ↦ h.trans_le (WithTop.coe_le_coe.mpr (le_max_right m n))⟩
  have hsup : ∫⁻ ω in {ω | T ω < ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ =
      ⨆ n : ℕ, ∫⁻ ω in {ω | T ω < (n : WithTop ℕ)}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ := by
    rw [setOf_lt_top_eq_iUnion_lt]
    exact setLIntegral_iUnion_of_directed _ hdir
  rw [hsup]
  exact tendsto_atTop_iSup hmono

/-- Tail-splitting identity for the Lebesgue integral on `{T < ⊤}`:
`∫⁻_{T < ⊤} = ∫⁻_{T < n} + ∫⁻_{n ≤ T < ⊤}`. -/
theorem lintegral_stoppedValue_lt_top_eq_add_tail {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} (Z : ℕ → Ω → ℝ)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    ∫⁻ ω in {ω | T ω < ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ =
      (∫⁻ ω in {ω | T ω < (n : WithTop ℕ)}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ) +
        ∫⁻ ω in {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤},
          ENNReal.ofReal (stoppedValue Z T ω) ∂μ := by
  have hunion : {ω | T ω < ⊤} =
      {ω | T ω < (n : WithTop ℕ)} ∪ {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun h ↦ (lt_or_ge (T ω) (n : WithTop ℕ)).imp_right (fun hge ↦ ⟨hge, h⟩),
      fun h ↦ h.elim (fun h1 ↦ h1.trans (WithTop.coe_lt_top n)) And.right⟩
  have hdisj : Disjoint {ω | T ω < (n : WithTop ℕ)}
      {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1
  rw [hunion]
  exact lintegral_union (measurableSet_ge_and_lt_top hT n) hdisj

/-- Tail-splitting identity with strict inequality `n < T < ⊤`:
`∫⁻_{T < ⊤} = ∫⁻_{T ≤ n} + ∫⁻_{n < T < ⊤}`. -/
theorem lintegral_stoppedValue_lt_top_eq_le_add_strictTail {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} (Z : ℕ → Ω → ℝ)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    ∫⁻ ω in {ω | T ω < ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ =
      (∫⁻ ω in {ω | T ω ≤ (n : WithTop ℕ)}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ) +
        ∫⁻ ω in {ω | (n : WithTop ℕ) < T ω ∧ T ω < ⊤},
          ENNReal.ofReal (stoppedValue Z T ω) ∂μ := by
  rw [← setOf_lt_succ_nat_eq_le, setOf_lt_and_lt_top_eq_succ_le_and_lt_top]
  exact lintegral_stoppedValue_lt_top_eq_add_tail Z hT (n + 1)

/-! ### 2. Theorem 3.1: Necessary and Sufficient Tail Condition (`∫⁻` and `IntegrableOn`) -/

/-- **Theorem 3.1 (`arXiv:2601.17175v2`, lines 83–95, `∫⁻` non-strict tail form)**:
For any nonnegative `ℱ`-adapted sequence `Z` with `∀ n, Integrable (Z n) μ` and any
`ℱ`-stopping time `T`, `E[Z_T I(T < ∞)] < ∞` if and only if
`lim_{n → ∞} E[Z_T I(n ≤ T < ∞)] = 0`. -/
theorem lintegral_stoppedValue_lt_top_iff_tendsto_tail {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ}
    (_hZ : Adapted ℱ Z) (_hZ_nn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Z n ω)
    (hZ_int : ∀ n, Integrable (Z n) μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    ∫⁻ ω in {ω | T ω < ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ < ⊤ ↔
      Tendsto
        (fun n : ℕ ↦
          ∫⁻ ω in {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤},
            ENNReal.ofReal (stoppedValue Z T ω) ∂μ)
        atTop (𝓝 0) := by
  let A := ∫⁻ ω in {ω | T ω < ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ
  let L : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ ω in {ω | T ω < (n : WithTop ℕ)}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ
  let R : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ ω in {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤},
      ENNReal.ofReal (stoppedValue Z T ω) ∂μ
  constructor
  · intro hA
    have hA_ne : A ≠ ⊤ := hA.ne
    have hL_ne : ∀ n, L n ≠ ⊤ := fun n ↦ (lintegral_stoppedValue_lt_coe_lt_top hZ_int hT n).ne
    have hR_ne : ∀ n, R n ≠ ⊤ := fun n ↦ by
      have hle : R n ≤ A := lintegral_mono_set fun _ hω ↦ hω.2
      exact ne_top_of_le_ne_top hA_ne hle
    have hL_tend : Tendsto (fun n ↦ (L n).toReal) atTop (𝓝 A.toReal) :=
      (ENNReal.continuousAt_toReal hA_ne).tendsto.comp
        (tendsto_lintegral_stoppedValue_lt_coe Z T μ)
    have hR_toReal : (fun n ↦ (R n).toReal) = fun n ↦ A.toReal - (L n).toReal := by
      ext n
      have hsplit := lintegral_stoppedValue_lt_top_eq_add_tail (μ := μ) Z hT n
      have htoReal : A.toReal = (L n).toReal + (R n).toReal := by
        rw [← ENNReal.toReal_add (hL_ne n) (hR_ne n)]
        exact congrArg ENNReal.toReal hsplit
      linarith
    have hR_tend_real : Tendsto (fun n ↦ (R n).toReal) atTop (𝓝 0) := by
      rw [hR_toReal, ← sub_self A.toReal]
      exact tendsto_const_nhds.sub hL_tend
    have hR_eq : (fun n : ℕ ↦
        ∫⁻ ω in {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤},
          ENNReal.ofReal (stoppedValue Z T ω) ∂μ) = fun n ↦ ENNReal.ofReal ((R n).toReal) := by
      ext n
      exact (ENNReal.ofReal_toReal (hR_ne n)).symm
    rw [hR_eq, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hR_tend_real
  · intro hR_tend
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hR_tend.eventually (Iio_mem_nhds zero_lt_one))
    have hsplit := lintegral_stoppedValue_lt_top_eq_add_tail (μ := μ) Z hT N
    change A = L N + R N at hsplit
    change A < ⊤
    rw [hsplit]
    exact ENNReal.add_lt_top.mpr
      ⟨lintegral_stoppedValue_lt_coe_lt_top hZ_int hT N, (hN N le_rfl).trans ENNReal.one_lt_top⟩

/-- **Theorem 3.1 (`arXiv:2601.17175v2`, lines 87–95, `∫⁻` strict tail form)**:
For any nonnegative `ℱ`-adapted sequence `Z` with `∀ n, Integrable (Z n) μ` and any
`ℱ`-stopping time `T`, `E[Z_T I(T < ∞)] < ∞` if and only if
`lim_{n → ∞} E[Z_T I(n < T < ∞)] = 0`. -/
theorem lintegral_stoppedValue_lt_top_iff_tendsto_strictTail {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ}
    (hZ : Adapted ℱ Z) (hZ_nn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Z n ω)
    (hZ_int : ∀ n, Integrable (Z n) μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    ∫⁻ ω in {ω | T ω < ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ < ⊤ ↔
      Tendsto
        (fun n : ℕ ↦
          ∫⁻ ω in {ω | (n : WithTop ℕ) < T ω ∧ T ω < ⊤},
            ENNReal.ofReal (stoppedValue Z T ω) ∂μ)
        atTop (𝓝 0) := by
  let R : ℕ → ℝ≥0∞ := fun n ↦
    ∫⁻ ω in {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤},
      ENNReal.ofReal (stoppedValue Z T ω) ∂μ
  have heq :
      (fun n : ℕ ↦
        ∫⁻ ω in {ω | (n : WithTop ℕ) < T ω ∧ T ω < ⊤},
          ENNReal.ofReal (stoppedValue Z T ω) ∂μ) = fun n ↦ R (n + 1) := by
    ext n
    rw [setOf_lt_and_lt_top_eq_succ_le_and_lt_top]
  rw [heq, tendsto_add_atTop_iff_nat (f := R) 1]
  exact lintegral_stoppedValue_lt_top_iff_tendsto_tail hZ hZ_nn hZ_int hT

private lemma ae_nonneg_stoppedValue {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {Z : ℕ → Ω → ℝ} (hZ_nn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Z n ω) (T : Ω → WithTop ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ stoppedValue Z T ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ, 0 ≤ Z n ω := ae_all_iff.mpr hZ_nn
  filter_upwards [hall] with ω hω
  exact hω (T ω).untopA

/-- Bridge between Bochner `IntegrableOn` on `{T < ⊤}` and the Lebesgue integral of
`ENNReal.ofReal (stoppedValue Z T)` for a nonnegative adapted process `Z`. -/
theorem integrableOn_stoppedValue_lt_top_iff_lintegral {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} {Z : ℕ → Ω → ℝ}
    (hZ : Adapted ℱ Z) (hZ_nn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Z n ω)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    IntegrableOn (stoppedValue Z T) {ω | T ω < ⊤} μ ↔
      ∫⁻ ω in {ω | T ω < ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ < ⊤ := by
  have haesm : AEStronglyMeasurable (stoppedValue Z T) (μ.restrict {ω | T ω < ⊤}) := by
    have h_ind := aestronglyMeasurable_stoppedValue_lt_top (μ := μ) hZ hT
    exact (aestronglyMeasurable_indicator_iff (measurableSet_lt_top_of_stopping hT)).mp h_ind
  have hae_eq :
      (fun ω ↦ ENNReal.ofReal (stoppedValue Z T ω)) =ᵐ[μ.restrict {ω | T ω < ⊤}]
        fun ω ↦ ‖stoppedValue Z T ω‖ₑ := by
    filter_upwards [ae_restrict_of_ae (ae_nonneg_stoppedValue hZ_nn T)] with ω hω
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω]
  have hlint :
      ∫⁻ ω in {ω | T ω < ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ =
        ∫⁻ ω in {ω | T ω < ⊤}, ‖stoppedValue Z T ω‖ₑ ∂μ :=
    lintegral_congr_ae hae_eq
  rw [hlint]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨haesm, h⟩⟩

/-- **Theorem 3.1 (`IntegrableOn` ↔ `Tendsto ∫⁻`, non-strict tail)**:
`IntegrableOn (stoppedValue Z T) {ω | T ω < ⊤} μ` if and only if
`∫⁻ ω in {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ → 0`. -/
theorem integrableOn_stoppedValue_lt_top_iff_tendsto_lintegral_tail
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : Adapted ℱ Z) (hZ_nn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Z n ω)
    (hZ_int : ∀ n, Integrable (Z n) μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    IntegrableOn (stoppedValue Z T) {ω | T ω < ⊤} μ ↔
      Tendsto
        (fun n : ℕ ↦
          ∫⁻ ω in {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤},
            ENNReal.ofReal (stoppedValue Z T ω) ∂μ)
        atTop (𝓝 0) :=
  (integrableOn_stoppedValue_lt_top_iff_lintegral hZ hZ_nn hT).trans
    (lintegral_stoppedValue_lt_top_iff_tendsto_tail hZ hZ_nn hZ_int hT)

/-- **Theorem 3.1 (`IntegrableOn` ↔ `Tendsto ∫⁻`, strict tail)**:
`IntegrableOn (stoppedValue Z T) {ω | T ω < ⊤} μ` if and only if
`∫⁻ ω in {ω | (n : WithTop ℕ) < T ω ∧ T ω < ⊤}, ENNReal.ofReal (stoppedValue Z T ω) ∂μ → 0`. -/
theorem integrableOn_stoppedValue_lt_top_iff_tendsto_lintegral_strictTail
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : Adapted ℱ Z) (hZ_nn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Z n ω)
    (hZ_int : ∀ n, Integrable (Z n) μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    IntegrableOn (stoppedValue Z T) {ω | T ω < ⊤} μ ↔
      Tendsto
        (fun n : ℕ ↦
          ∫⁻ ω in {ω | (n : WithTop ℕ) < T ω ∧ T ω < ⊤},
            ENNReal.ofReal (stoppedValue Z T ω) ∂μ)
        atTop (𝓝 0) :=
  (integrableOn_stoppedValue_lt_top_iff_lintegral hZ hZ_nn hT).trans
    (lintegral_stoppedValue_lt_top_iff_tendsto_strictTail hZ hZ_nn hZ_int hT)

private lemma integrableOn_stoppedValue_lt_top_of_exists_tail
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ_int : ∀ n, Integrable (Z n) μ)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (h_tail : ∃ N : ℕ, IntegrableOn (stoppedValue Z T)
      {ω | (N : WithTop ℕ) ≤ T ω ∧ T ω < ⊤} μ) :
    IntegrableOn (stoppedValue Z T) {ω | T ω < ⊤} μ := by
  obtain ⟨N, hN⟩ := h_tail
  have hunion : {ω | T ω < ⊤} =
      {ω | T ω < (N : WithTop ℕ)} ∪ {ω | (N : WithTop ℕ) ≤ T ω ∧ T ω < ⊤} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun h ↦ (lt_or_ge (T ω) (N : WithTop ℕ)).imp_right (fun hge ↦ ⟨hge, h⟩),
      fun h ↦ h.elim (fun h1 ↦ h1.trans (WithTop.coe_lt_top N)) And.right⟩
  rw [hunion]
  exact (integrableOn_stoppedValue_lt_coe hZ_int hT N).union hN

private lemma tendsto_setIntegral_tail_of_integrableOn
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : Adapted ℱ Z) (hZ_nn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Z n ω)
    (hZ_int : ∀ n, Integrable (Z n) μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue Z T) {ω | T ω < ⊤} μ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω in {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤}, stoppedValue Z T ω ∂μ)
      atTop (𝓝 0) := by
  have hlt :=
    (integrableOn_stoppedValue_lt_top_iff_tendsto_lintegral_tail hZ hZ_nn hZ_int hT).mp hint
  have htoReal : Tendsto
      (fun n : ℕ ↦
        (∫⁻ ω in {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤},
          ENNReal.ofReal (stoppedValue Z T ω) ∂μ).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlt
  refine htoReal.congr fun n ↦ ?_
  have hint_n : IntegrableOn (stoppedValue Z T) {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤} μ :=
    hint.mono_set fun _ hω ↦ hω.2
  have hae_nn : ∀ᵐ ω ∂(μ.restrict {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤}),
      0 ≤ stoppedValue Z T ω :=
    ae_restrict_of_ae (ae_nonneg_stoppedValue hZ_nn T)
  exact (integral_eq_lintegral_of_nonneg_ae hae_nn hint_n.aestronglyMeasurable).symm

/-- **Theorem 3.1 (Bochner `IntegrableOn` bridge, non-strict tail)**:
`IntegrableOn (stoppedValue Z T) {ω | T ω < ⊤} μ` if and only if `stoppedValue Z T` is
integrable on every tail `{n ≤ T < ⊤}` and `∫_{n ≤ T < ⊤} Z_T ∂μ → 0` as `n → ∞`. -/
theorem integrableOn_stoppedValue_lt_top_iff_tendsto_tail
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : Adapted ℱ Z) (hZ_nn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Z n ω)
    (hZ_int : ∀ n, Integrable (Z n) μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    IntegrableOn (stoppedValue Z T) {ω | T ω < ⊤} μ ↔
      (∀ n : ℕ, IntegrableOn (stoppedValue Z T) {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤} μ) ∧
        Tendsto
          (fun n : ℕ ↦
            ∫ ω in {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤}, stoppedValue Z T ω ∂μ)
          atTop (𝓝 0) := by
  constructor
  · intro hint
    exact ⟨fun n ↦ hint.mono_set fun _ hω ↦ hω.2,
      tendsto_setIntegral_tail_of_integrableOn hZ hZ_nn hZ_int hT hint⟩
  · rintro ⟨h_all, _⟩
    exact integrableOn_stoppedValue_lt_top_of_exists_tail hZ_int hT ⟨1, h_all 1⟩

/-- **Theorem 3.1 (Bochner `IntegrableOn` bridge, strict tail)**:
`IntegrableOn (stoppedValue Z T) {ω | T ω < ⊤} μ` if and only if `stoppedValue Z T` is
integrable on every strict tail `{n < T < ⊤}` and `∫_{n < T < ⊤} Z_T ∂μ → 0` as `n → ∞`. -/
theorem integrableOn_stoppedValue_lt_top_iff_tendsto_strictTail
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : Adapted ℱ Z) (hZ_nn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Z n ω)
    (hZ_int : ∀ n, Integrable (Z n) μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    IntegrableOn (stoppedValue Z T) {ω | T ω < ⊤} μ ↔
      (∀ n : ℕ, IntegrableOn (stoppedValue Z T) {ω | (n : WithTop ℕ) < T ω ∧ T ω < ⊤} μ) ∧
        Tendsto
          (fun n : ℕ ↦
            ∫ ω in {ω | (n : WithTop ℕ) < T ω ∧ T ω < ⊤}, stoppedValue Z T ω ∂μ)
          atTop (𝓝 0) := by
  constructor
  · intro hint
    refine ⟨fun n ↦ hint.mono_set fun _ hω ↦ hω.2, ?_⟩
    let F : ℕ → ℝ := fun n ↦
      ∫ ω in {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤}, stoppedValue Z T ω ∂μ
    have heq :
        (fun n : ℕ ↦
          ∫ ω in {ω | (n : WithTop ℕ) < T ω ∧ T ω < ⊤}, stoppedValue Z T ω ∂μ) =
        fun n ↦ F (n + 1) := by
      ext n
      rw [setOf_lt_and_lt_top_eq_succ_le_and_lt_top]
    rw [heq, tendsto_add_atTop_iff_nat (f := F) 1]
    exact tendsto_setIntegral_tail_of_integrableOn hZ hZ_nn hZ_int hT hint
  · rintro ⟨h_all, _⟩
    have h1 : IntegrableOn (stoppedValue Z T)
        {ω | ((1 : ℕ) : WithTop ℕ) ≤ T ω ∧ T ω < ⊤} μ := by
      simpa only [← setOf_lt_and_lt_top_eq_succ_le_and_lt_top T 0] using h_all 0
    exact integrableOn_stoppedValue_lt_top_of_exists_tail hZ_int hT ⟨1, h1⟩

/-- **Theorem 3.1 (Non-tautological existential-tail Bochner `IntegrableOn` bridge)**:
`IntegrableOn (stoppedValue Z T) {ω | T ω < ⊤} μ` if and only if there exists some `n : ℕ`
for which `stoppedValue Z T` is integrable on `{n ≤ T < ⊤}` and
`∫_{n ≤ T < ⊤} Z_T ∂μ → 0` as `n → ∞`. -/
theorem integrableOn_stoppedValue_lt_top_iff_exists_tail
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {Z : ℕ → Ω → ℝ} (hZ : Adapted ℱ Z) (hZ_nn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Z n ω)
    (hZ_int : ∀ n, Integrable (Z n) μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    IntegrableOn (stoppedValue Z T) {ω | T ω < ⊤} μ ↔
      (∃ n : ℕ, IntegrableOn (stoppedValue Z T) {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤} μ) ∧
        Tendsto
          (fun n : ℕ ↦
            ∫ ω in {ω | (n : WithTop ℕ) ≤ T ω ∧ T ω < ⊤}, stoppedValue Z T ω ∂μ)
          atTop (𝓝 0) := by
  constructor
  · intro hint
    exact ⟨⟨1, hint.mono_set fun _ hω ↦ hω.2⟩,
      tendsto_setIntegral_tail_of_integrableOn hZ hZ_nn hZ_int hT hint⟩
  · rintro ⟨h_ex, _⟩
    exact integrableOn_stoppedValue_lt_top_of_exists_tail hZ_int hT h_ex

/-! ### 3. Non-Vacuity Witnesses for Theorem 3.1 (Both Directions) -/

private noncomputable def geomProbMeasure : Measure ℕ :=
  Measure.count.withDensity (fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (k + 1))

private lemma geomProbMeasure_singleton (k : ℕ) :
    geomProbMeasure {k} = ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
  rw [geomProbMeasure, withDensity_apply _ (MeasurableSet.singleton k), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, Measure.count_singleton k, one_smul]

private lemma tsum_half_pow_succ : (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) = 1 := by
  have hshift : (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) =
      (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k) * (2 : ℝ≥0∞)⁻¹ := by
    simp_rw [pow_succ, ENNReal.tsum_mul_right]
  have hgeom : (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k) = (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ :=
    ENNReal.tsum_geometric _
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
    exact ENNReal.inv_two_add_inv_two.symm
  rw [hshift, hgeom, hsub]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma isProbabilityMeasure_geomProbMeasure : IsProbabilityMeasure geomProbMeasure := by
  constructor
  rw [geomProbMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count]
  exact tsum_half_pow_succ

private noncomputable def geomDiscreteFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace ℕ) :=
  ⟨fun _ ↦ inferInstance, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩

private def geomStoppingTime (k : ℕ) : WithTop ℕ :=
  if k = 0 then ⊤ else (k : WithTop ℕ)

private lemma isStoppingTime_geomStoppingTime :
    IsStoppingTime geomDiscreteFiltration geomStoppingTime := fun n ↦ by
  change MeasurableSet {k | geomStoppingTime k ≤ (n : WithTop ℕ)}
  exact MeasurableSet.of_discrete

/-- **Non-vacuity witness (integrable regime)** for Theorem 3.1: on `(ℕ, geomProbMeasure)` with
`P(T = ⊤) = 1 / 2 > 0`, the nonnegative adapted sequence `Z n k = if k = n then 1 + (n + 1)⁻¹
else 1` satisfies `IntegrableOn (stoppedValue Z T) {T < ⊤} μ`,
`∫⁻_{T < ⊤} Z_T ∂μ < ⊤`, and `lim_{n → ∞} E[Z_T I(n ≤ T < ∞)] = 0`. -/
theorem exists_nonvacuous_theorem_3_1_integrable :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℕ inferInstance)
      (Z : ℕ → ℕ → ℝ) (T : ℕ → WithTop ℕ),
      Adapted ℱ Z ∧
      (∀ n k, 0 ≤ Z n k) ∧
      (∀ n, Integrable (Z n) μ) ∧
      IsStoppingTime ℱ T ∧
      0 < μ.real {k | T k = ⊤} ∧
      IntegrableOn (stoppedValue Z T) {k | T k < ⊤} μ ∧
      (∫⁻ k in {k | T k < ⊤}, ENNReal.ofReal (stoppedValue Z T k) ∂μ < ⊤) ∧
      Tendsto
        (fun n : ℕ ↦
          ∫⁻ k in {k | (n : WithTop ℕ) ≤ T k ∧ T k < ⊤},
            ENNReal.ofReal (stoppedValue Z T k) ∂μ)
        atTop (𝓝 0) ∧
      Tendsto
        (fun n : ℕ ↦
          ∫ k in {k | (n : WithTop ℕ) ≤ T k ∧ T k < ⊤}, stoppedValue Z T k ∂μ)
        atTop (𝓝 0) := by
  let μ := geomProbMeasure
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_geomProbMeasure
  let ℱ : Filtration ℕ inferInstance := geomDiscreteFiltration
  let Z : ℕ → ℕ → ℝ := fun n k ↦ if k = n then 1 + ((n : ℝ) + 1)⁻¹ else 1
  let T := geomStoppingTime
  have hZ_adapt : Adapted ℱ Z := fun n ↦ by
    change Measurable (Z n)
    exact Measurable.of_discrete
  have hZ_nn : ∀ n k, 0 ≤ Z n k := fun n k ↦ by
    dsimp [Z]
    split_ifs <;> positivity
  have hZ_le : ∀ n k, Z n k ≤ 2 := fun n k ↦ by
    dsimp [Z]
    split_ifs
    · have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
        refine inv_le_one_of_one_le₀ ?_
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      linarith
    · norm_num
  have hZ_int : ∀ n, Integrable (Z n) μ := fun n ↦
    Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 2
      (Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn n k)]
        exact hZ_le n k)
  have hT : IsStoppingTime ℱ T := isStoppingTime_geomStoppingTime
  have htop_set : {k | T k = ⊤} = {0} := by
    ext k
    rcases k with _ | k <;> simp [T, geomStoppingTime]
  have htop_pos : 0 < μ.real {k | T k = ⊤} := by
    rw [htop_set, measureReal_def, geomProbMeasure_singleton 0]
    simp [ENNReal.toReal_inv]
  have hint_on : IntegrableOn (stoppedValue Z T) {k | T k < ⊤} μ :=
    (Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 2
      (Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs]
        change |Z (T k).untopA k| ≤ 2
        rw [abs_of_nonneg (hZ_nn (T k).untopA k)]
        exact hZ_le (T k).untopA k)).integrableOn
  have hZ_ae_nn : ∀ n, ∀ᵐ k ∂μ, 0 ≤ Z n k := fun n ↦ Eventually.of_forall (hZ_nn n)
  have hlint := (integrableOn_stoppedValue_lt_top_iff_lintegral hZ_adapt hZ_ae_nn hT).mp hint_on
  have htend_lint :=
    (integrableOn_stoppedValue_lt_top_iff_tendsto_lintegral_tail
      hZ_adapt hZ_ae_nn hZ_int hT).mp hint_on
  have htend_boch :=
    ((integrableOn_stoppedValue_lt_top_iff_tendsto_tail
      hZ_adapt hZ_ae_nn hZ_int hT).mp hint_on).2
  exact ⟨μ, hprob, ℱ, Z, T, hZ_adapt, hZ_nn, hZ_int, hT, htop_pos, hint_on, hlint,
    htend_lint, htend_boch⟩

/-- **Non-vacuity witness (non-integrable regime)** for Theorem 3.1: on `(ℕ, geomProbMeasure)`
with `P(T = ⊤) = 1 / 2 > 0`, the nonnegative adapted sequence `Z n _ = 2 ^ (n + 1)` has finite
expectation at every fixed time `n`, yet `E[Z_T I(T < ∞)] = ∞` and every tail integral
`E[Z_T I(n ≤ T < ∞)]` equals `∞` (so neither side of Theorem 3.1 holds). -/
theorem exists_nonvacuous_theorem_3_1_nonintegrable :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℕ inferInstance)
      (Z : ℕ → ℕ → ℝ) (T : ℕ → WithTop ℕ),
      Adapted ℱ Z ∧
      (∀ n k, 0 ≤ Z n k) ∧
      (∀ n, Integrable (Z n) μ) ∧
      IsStoppingTime ℱ T ∧
      0 < μ.real {k | T k = ⊤} ∧
      ¬ IntegrableOn (stoppedValue Z T) {k | T k < ⊤} μ ∧
      (∫⁻ k in {k | T k < ⊤}, ENNReal.ofReal (stoppedValue Z T k) ∂μ = ⊤) ∧
      (∀ n : ℕ,
        ∫⁻ k in {k | (n : WithTop ℕ) ≤ T k ∧ T k < ⊤},
          ENNReal.ofReal (stoppedValue Z T k) ∂μ = ⊤) ∧
      ¬ Tendsto
        (fun n : ℕ ↦
          ∫⁻ k in {k | (n : WithTop ℕ) ≤ T k ∧ T k < ⊤},
            ENNReal.ofReal (stoppedValue Z T k) ∂μ)
        atTop (𝓝 0) := by
  let μ := geomProbMeasure
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_geomProbMeasure
  let ℱ : Filtration ℕ inferInstance := geomDiscreteFiltration
  let Z : ℕ → ℕ → ℝ := fun n _ ↦ (2 : ℝ) ^ (n + 1)
  let T := geomStoppingTime
  have hZ_adapt : Adapted ℱ Z := fun n ↦ by
    change Measurable (Z n)
    exact measurable_const
  have hZ_nn : ∀ n k, 0 ≤ Z n k := fun n _ ↦ by dsimp [Z]; positivity
  have hZ_int : ∀ n, Integrable (Z n) μ := fun n ↦ integrable_const _
  have hT : IsStoppingTime ℱ T := isStoppingTime_geomStoppingTime
  have htop_set : {k | T k = ⊤} = {0} := by
    ext k
    rcases k with _ | k <;> simp [T, geomStoppingTime]
  have htop_pos : 0 < μ.real {k | T k = ⊤} := by
    rw [htop_set, measureReal_def, geomProbMeasure_singleton 0]
    simp [ENNReal.toReal_inv]
  have h_term_one : ∀ k : ℕ, 1 ≤ k →
      ENNReal.ofReal (stoppedValue Z T k) * μ {k} = 1 := fun k hk ↦ by
    have hk_ne : k ≠ 0 := by omega
    have hTk : T k = (k : WithTop ℕ) := by simp [T, geomStoppingTime, hk_ne]
    have hstop : stoppedValue Z T k = (2 : ℝ) ^ (k + 1) := by
      change Z (T k).untopA k = (2 : ℝ) ^ (k + 1)
      rw [hTk]
      rfl
    rw [hstop, geomProbMeasure_singleton k]
    have hofReal : ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) = (2 : ℝ≥0∞) ^ (k + 1) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [hofReal, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have h_tail_top : ∀ n : ℕ,
      ∫⁻ k in {k | (n : WithTop ℕ) ≤ T k ∧ T k < ⊤},
        ENNReal.ofReal (stoppedValue Z T k) ∂μ = ⊤ := fun n ↦ by
    let m := max n 1
    have hsub : Set.range (fun j : ℕ ↦ m + j) ⊆
        {k | (n : WithTop ℕ) ≤ T k ∧ T k < ⊤} := by
      rintro _ ⟨j, rfl⟩
      have hne : m + j ≠ 0 := by omega
      have hTval : T (m + j) = ((m + j : ℕ) : WithTop ℕ) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hne
      rw [Set.mem_ofPred_eq, hTval]
      exact ⟨WithTop.coe_le_coe.mpr (le_trans (le_max_left n 1) (Nat.le_add_right m j)),
        WithTop.coe_lt_top _⟩
    have hunion_eq : (⋃ j : ℕ, {m + j}) = Set.range (fun j : ℕ ↦ m + j) := by
      ext k; simp [eq_comm]
    have hdisj : Pairwise (fun i j ↦ Disjoint ({m + i} : Set ℕ) {m + j}) := fun i j hij ↦
      Set.disjoint_left.mpr fun k hik hjk ↦ by
        simp only [Set.mem_singleton_iff] at hik hjk
        exact hij (by omega)
    have hsum_top :
        ∫⁻ k in Set.range (fun j : ℕ ↦ m + j),
          ENNReal.ofReal (stoppedValue Z T k) ∂μ = ⊤ := by
      rw [← hunion_eq, lintegral_iUnion (fun _ ↦ MeasurableSet.singleton _) hdisj]
      have h_each : ∀ j : ℕ,
          ∫⁻ k in {m + j}, ENNReal.ofReal (stoppedValue Z T k) ∂μ = 1 := fun j ↦ by
        rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
          mul_comm]
        exact h_term_one (m + j) (by omega)
      simp_rw [h_each]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    exact top_le_iff.mp (hsum_top ▸ lintegral_mono_set hsub)
  have h_tot_top :
      ∫⁻ k in {k | T k < ⊤}, ENNReal.ofReal (stoppedValue Z T k) ∂μ = ⊤ := by
    have h0 : {k | ((0 : ℕ) : WithTop ℕ) ≤ T k ∧ T k < ⊤} = {k | T k < ⊤} := by
      ext k; simp
    simpa only [h0] using h_tail_top 0
  have hZ_ae_nn : ∀ n, ∀ᵐ k ∂μ, 0 ≤ Z n k := fun n ↦ Eventually.of_forall (hZ_nn n)
  have hnot_int : ¬ IntegrableOn (stoppedValue Z T) {k | T k < ⊤} μ := by
    rw [integrableOn_stoppedValue_lt_top_iff_lintegral hZ_adapt hZ_ae_nn hT, h_tot_top]
    exact lt_irrefl ⊤
  have hnot_tend : ¬ Tendsto
      (fun n : ℕ ↦
        ∫⁻ k in {k | (n : WithTop ℕ) ≤ T k ∧ T k < ⊤},
          ENNReal.ofReal (stoppedValue Z T k) ∂μ)
      atTop (𝓝 0) := by
    intro ht
    rw [← integrableOn_stoppedValue_lt_top_iff_tendsto_lintegral_tail
      hZ_adapt hZ_ae_nn hZ_int hT] at ht
    exact hnot_int ht
  exact ⟨μ, hprob, ℱ, Z, T, hZ_adapt, hZ_nn, hZ_int, hT, htop_pos, hnot_int, h_tot_top,
    h_tail_top, hnot_tend⟩

end Papers.arxiv_2601_17175
