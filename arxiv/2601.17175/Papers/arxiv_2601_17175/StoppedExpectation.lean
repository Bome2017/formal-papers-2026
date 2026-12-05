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

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Martingale.OptionalStopping

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalExpectation
import PaperLib.Statistics.Sequential.Ville

/-!
# Expected Values of Stopped Martingales and Tail Lower Bounds

This module formalizes Section 3.2 (Theorem 3.2, Corollary 3.3, and Corollary 3.4) of
Michael J. Klass and Victor H. de la Peña, *"Beyond Wald's Equation and the Optional Sampling
Theorem"* (`arXiv:2601.17175v2`, `arXiv.tex`, lines 99–153),
under standard Lean axioms. (Example 1, `arXiv.tex:127`, lives in
`Papers.arxiv_2601_17175.ExcursionExample`.)

1. **Stopped Expectation and Truncation Decomposition (lines 101–125)**:
   - `stoppedExpectation μ M T`: the expected stopped value `∫ ω in {ω | T ω < ⊤}, M_T(ω) ∂μ`
     on the finite-stopping event `{T < ∞}`, defined on canonical `MeasureTheory.stoppedValue`.
   - `truncStoppingTime T n`: the bounded stopping time `min (T ω) n`, with the pointwise and
     integral splitting identities `M_{T ∧ n} = M_T 1(T ≤ n) + M_n 1(T > n)`.
   - Dominated convergence `∫_{T ≤ n} M_T ∂μ → stoppedExpectation μ M T` and zero-mean truncated
     optional stopping `∫ M_{T ∧ n} ∂μ = 0`.
2. **Theorem 3.2 (lines 101–125)**:
   - `tendsto_setIntegral_gt_eq_neg_stoppedExpectation` and
     `exists_stoppedExpectation_and_tendsto_tail`: for any Banach-space-valued mean-zero martingale
     `M` and extended-valued stopping time `T` with `IntegrableOn (stoppedValue M T) {T < ⊤} μ`,
     the tail expectations `∫_{T > n} M_n ∂μ` converge as `n → ∞` to `-stoppedExpectation μ M T`.
   - Continuous linear functional extension (`martingale_comp_continuousLinearMap`,
     `stoppedExpectation_comp_continuousLinearMap`,
     `tendsto_setIntegral_gt_comp_continuousLinearMap`).
3. **Corollary 3.3 (lines 129–145)**:
   - Hypothesis-free `ℝ≥0∞` Lebesgue liminf forms
     (`lintegral_norm_stoppedExpectation_rpow_le_liminf`,
     `lintegral_abs_stoppedExpectation_comp_rpow_le_liminf`) and localized tail-`L^p` Bochner forms
     `‖stoppedExpectation μ M T‖^{p/(p-1)} ≤`
     `liminf_{n → ∞} P(T > n) (E[‖M_n‖^p I(T > n)])^{1/(p-1)}`
     for `p > 1` in Banach spaces, `ℝ`, and under continuous linear functionals.
4. **Corollary 3.4 (lines 147–152)**:
   - Second-moment specialization (`p = 2`, `E[M_n^2] = n`) giving
     `(stoppedExpectation μ M T)^2 ≤ liminf_{n → ∞} n P(T > n)`.
-/

public section

open Filter MeasureTheory Finset Set
open scoped Topology ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2601_17175

/-! ### Section 3.2: Stopped Expectation and Truncation Decomposition -/

/-- For a discrete-time process `M : ℕ → Ω → E` taking values in a real normed space `E` and an
extended-valued random time `T : Ω → WithTop ℕ`, the **stopped expectation on the finite-stopping
event** `EM_T I(T < ∞)` is the Bochner set integral of `MeasureTheory.stoppedValue M T` over
`{ω | T ω < ⊤}`. -/
noncomputable def stoppedExpectation {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω)
    (M : ℕ → Ω → E) (T : Ω → WithTop ℕ) : E :=
  ∫ ω in {ω | T ω < ⊤}, stoppedValue M T ω ∂μ

/-- Definitional unfolding of `stoppedExpectation`. -/
theorem stoppedExpectation_def {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω)
    (M : ℕ → Ω → E) (T : Ω → WithTop ℕ) :
    stoppedExpectation μ M T = ∫ ω in {ω | T ω < ⊤}, stoppedValue M T ω ∂μ := by
  unfold stoppedExpectation
  rfl

/-- The truncated random time `T ∧ n` at deterministic horizon `n : ℕ`. -/
def truncStoppingTime {Ω : Type*} (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) : WithTop ℕ :=
  min (T ω) (n : WithTop ℕ)

@[simp]
theorem truncStoppingTime_apply {Ω : Type*} (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    truncStoppingTime T n ω = min (T ω) (n : WithTop ℕ) := by
  unfold truncStoppingTime
  rfl

/-- The truncated random time `truncStoppingTime T n` is bounded above by `(n : WithTop ℕ)`. -/
theorem truncStoppingTime_le {Ω : Type*} (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    truncStoppingTime T n ω ≤ (n : WithTop ℕ) :=
  min_le_right (T ω) (n : WithTop ℕ)

/-- If `T` is a stopping time with respect to `ℱ`, then `truncStoppingTime T n` is a stopping
time. -/
theorem isStoppingTime_truncStoppingTime {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    IsStoppingTime ℱ (truncStoppingTime T n) :=
  hT.min_const n

/-- For a stopping time `T`, the event `{ω | T ω ≤ (n : WithTop ℕ)}` is measurable in the ambient
σ-algebra `m0`. -/
theorem measurableSet_le_coe {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    MeasurableSet {ω | T ω ≤ (n : WithTop ℕ)} :=
  ℱ.le n _ (hT n)

/-- For a stopping time `T`, the tail event `{ω | (n : WithTop ℕ) < T ω}` is measurable in the
ambient σ-algebra `m0`. -/
theorem measurableSet_gt_coe {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    MeasurableSet {ω | (n : WithTop ℕ) < T ω} := by
  have hcompl : {ω | (n : WithTop ℕ) < T ω} = {ω | T ω ≤ (n : WithTop ℕ)}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [hcompl]
  exact (measurableSet_le_coe hT n).compl

/-- For a stopping time `T`, the event `{ω | T ω = (n : WithTop ℕ)}` is measurable in the ambient
σ-algebra `m0`. -/
theorem measurableSet_eq_coe {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    MeasurableSet {ω | T ω = (n : WithTop ℕ)} :=
  ℱ.le n _ (hT.measurableSet_eq_of_countable n)

/-- The finite-stopping event `{ω | T ω < ⊤}` is the countable union of
`{ω | T ω ≤ (n : WithTop ℕ)}`. -/
theorem setOf_lt_top_eq_iUnion_le {Ω : Type*} (T : Ω → WithTop ℕ) :
    {ω | T ω < ⊤} = ⋃ n : ℕ, {ω | T ω ≤ (n : WithTop ℕ)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    lift T ω to ℕ using h.ne with k hk
    exact ⟨k, le_rfl⟩
  · rintro ⟨n, hn⟩
    exact hn.trans_lt (WithTop.coe_lt_top n)

/-- For a stopping time `T`, the finite-stopping event `{ω | T ω < ⊤}` is measurable in the
ambient σ-algebra `m0`. -/
theorem measurableSet_lt_top {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    MeasurableSet {ω | T ω < ⊤} := by
  rw [setOf_lt_top_eq_iUnion_le]
  exact MeasurableSet.iUnion (measurableSet_le_coe hT)

/-- Pointwise splitting identity `M_{T ∧ n} = M_T 1(T ≤ n) + M_n 1(T > n)` (line 115). -/
theorem stoppedValue_min_eq_indicator_le_add_indicator_gt {Ω E : Type*} [AddZeroClass E]
    (M : ℕ → Ω → E) (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    stoppedValue M (fun ω' ↦ min (T ω') (n : WithTop ℕ)) ω =
      {ω' | T ω' ≤ (n : WithTop ℕ)}.indicator (stoppedValue M T) ω +
        {ω' | (n : WithTop ℕ) < T ω'}.indicator (M n) ω := by
  by_cases hle : T ω ≤ (n : WithTop ℕ)
  · rw [Set.indicator_of_mem (show ω ∈ {ω' | T ω' ≤ (n : WithTop ℕ)} from hle),
      Set.indicator_of_notMem (show ω ∉ {ω' | (n : WithTop ℕ) < T ω'} from not_lt.mpr hle),
      add_zero]
    simp only [stoppedValue, min_eq_left hle]
  · have hgt : (n : WithTop ℕ) < T ω := not_le.mp hle
    rw [Set.indicator_of_notMem (show ω ∉ {ω' | T ω' ≤ (n : WithTop ℕ)} from hle),
      Set.indicator_of_mem (show ω ∈ {ω' | (n : WithTop ℕ) < T ω'} from hgt), zero_add]
    simp only [stoppedValue, min_eq_right hgt.le]; rfl

/-- On `{ω | T ω ≤ (n : WithTop ℕ)}`, `stoppedValue M (min T n)` agrees with `stoppedValue M T`. -/
theorem indicator_le_stoppedValue_eq {Ω E : Type*} [Zero E]
    (M : ℕ → Ω → E) (T : Ω → WithTop ℕ) (n : ℕ) :
    {ω | T ω ≤ (n : WithTop ℕ)}.indicator (stoppedValue M T) =
      {ω | T ω ≤ (n : WithTop ℕ)}.indicator
        (stoppedValue M (fun ω' ↦ min (T ω') (n : WithTop ℕ))) := by
  ext ω
  by_cases hle : T ω ≤ (n : WithTop ℕ)
  · rw [Set.indicator_of_mem hle, Set.indicator_of_mem hle]
    simp only [stoppedValue, min_eq_left hle]
  · rw [Set.indicator_of_notMem hle, Set.indicator_of_notMem hle]

/-- If each `M k` is integrable and `T` is a stopping time, then `stoppedValue M T` is integrable
on `{ω | T ω ≤ (n : WithTop ℕ)}`. -/
theorem integrableOn_stoppedValue_le {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : ∀ k, Integrable (M k) μ) (n : ℕ) :
    IntegrableOn (stoppedValue M T) {ω | T ω ≤ (n : WithTop ℕ)} μ := by
  rw [← integrable_indicator_iff (measurableSet_le_coe hT n), indicator_le_stoppedValue_eq]
  exact (integrable_stoppedValue ℕ (hT.min_const n) hint
    (fun _ ↦ min_le_right _ _)).indicator (measurableSet_le_coe hT n)

/-- Integral splitting identity for the truncated stopping time `min T n`:
`∫ M_{T ∧ n} ∂μ = ∫_{T ≤ n} M_T ∂μ + ∫_{T > n} M_n ∂μ` (lines 113–121). -/
theorem integral_stoppedValue_min_eq_setIntegral_le_add_setIntegral_gt
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : ∀ k, Integrable (M k) μ) (n : ℕ) :
    ∫ ω, stoppedValue M (fun ω' ↦ min (T ω') (n : WithTop ℕ)) ω ∂μ =
      (∫ ω in {ω | T ω ≤ (n : WithTop ℕ)}, stoppedValue M T ω ∂μ) +
        ∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ := by
  have hpt : stoppedValue M (fun ω' ↦ min (T ω') (n : WithTop ℕ)) =
      fun ω ↦ {ω' | T ω' ≤ (n : WithTop ℕ)}.indicator (stoppedValue M T) ω +
        {ω' | (n : WithTop ℕ) < T ω'}.indicator (M n) ω :=
    funext (stoppedValue_min_eq_indicator_le_add_indicator_gt M T n)
  have hint_le : Integrable ({ω' | T ω' ≤ (n : WithTop ℕ)}.indicator (stoppedValue M T)) μ :=
    (integrable_indicator_iff (measurableSet_le_coe hT n)).mpr
      (integrableOn_stoppedValue_le hT hint n)
  rw [hpt, integral_add hint_le ((hint n).indicator (measurableSet_gt_coe hT n)),
    integral_indicator (measurableSet_le_coe hT n),
    integral_indicator (measurableSet_gt_coe hT n)]

/-- For a mean-zero Banach-space-valued martingale `M`, the expectation at the bounded stopping
time `min T n` vanishes: `∫ M_{T ∧ n} ∂μ = 0` (line 113). -/
theorem integral_stoppedValue_min_eq_zero
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    ∫ ω, stoppedValue M (fun ω' ↦ min (T ω') (n : WithTop ℕ)) ω ∂μ = 0 :=
  (hM.expected_stoppedValue_eq_zero (hT.min_const n) (fun _ ↦ min_le_right _ _)).trans hM0

/-- For a mean-zero Banach-space-valued martingale `M`, the tail expectation `∫_{T > n} M_n ∂μ`
equals `- ∫_{T ≤ n} M_T ∂μ` for every `n : ℕ` (lines 118–121). -/
theorem setIntegral_gt_eq_neg_setIntegral_le
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (n : ℕ) :
    ∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ =
      - ∫ ω in {ω | T ω ≤ (n : WithTop ℕ)}, stoppedValue M T ω ∂μ := by
  have hsum := integral_stoppedValue_min_eq_setIntegral_le_add_setIntegral_gt hT hM.integrable n
  rw [integral_stoppedValue_min_eq_zero hM hM0 hT n] at hsum
  exact eq_neg_of_add_eq_zero_right hsum.symm

/-- **Dominated Convergence for Truncated Stopped Expectations** (lines 109–111):
if `stoppedValue M T` is integrable on `{ω | T ω < ⊤}`, then
`∫ ω in {ω | T ω ≤ n}, stoppedValue M T ω ∂μ → stoppedExpectation μ M T` as `n → ∞`. -/
theorem tendsto_setIntegral_le_stoppedExpectation
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ) :
    Tendsto (fun n : ℕ ↦ ∫ ω in {ω | T ω ≤ (n : WithTop ℕ)}, stoppedValue M T ω ∂μ)
      atTop (𝓝 (stoppedExpectation μ M T)) := by
  have hint_ind : Integrable ({ω | T ω < ⊤}.indicator (stoppedValue M T)) μ :=
    (integrable_indicator_iff (measurableSet_lt_top hT)).mpr hint
  have hsub : ∀ n : ℕ, {ω | T ω ≤ (n : WithTop ℕ)} ⊆ {ω | T ω < ⊤} := fun n _ hω ↦
    hω.trans_lt (WithTop.coe_lt_top n)
  have hrew : (fun n : ℕ ↦ ∫ ω in {ω | T ω ≤ (n : WithTop ℕ)}, stoppedValue M T ω ∂μ) =
      fun n : ℕ ↦ ∫ ω, {ω' | T ω' ≤ (n : WithTop ℕ)}.indicator (stoppedValue M T) ω ∂μ :=
    funext fun n ↦ (integral_indicator (measurableSet_le_coe hT n)).symm
  rw [hrew, stoppedExpectation_def, ← integral_indicator (measurableSet_lt_top hT)]
  refine tendsto_integral_of_dominated_convergence
    (fun ω ↦ ‖{ω' | T ω' < ⊤}.indicator (stoppedValue M T) ω‖)
    (fun n ↦ ?_) hint_ind.norm (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun ω ↦ ?_)
  · have h_ind_eq : {ω' | T ω' ≤ (n : WithTop ℕ)}.indicator (stoppedValue M T) =
        {ω' | T ω' ≤ (n : WithTop ℕ)}.indicator
          ({ω' | T ω' < ⊤}.indicator (stoppedValue M T)) := by
      ext ω
      by_cases hω : ω ∈ {ω' | T ω' ≤ (n : WithTop ℕ)}
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Set.indicator_of_mem (hsub n hω)]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
    exact h_ind_eq ▸ hint_ind.aestronglyMeasurable.indicator (measurableSet_le_coe hT n)
  · by_cases hω : ω ∈ {ω' | T ω' ≤ (n : WithTop ℕ)}
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hsub n hω)]
    · rw [Set.indicator_of_notMem hω, norm_zero]; exact norm_nonneg _
  · by_cases hlt : T ω < ⊤
    · have hmem_top : ω ∈ {ω' | T ω' < ⊤} := hlt
      lift T ω to ℕ using hlt.ne with k hk
      refine tendsto_atTop_of_eventually_const (i₀ := k) fun n hn ↦ ?_
      have hmem : ω ∈ {ω' | T ω' ≤ (n : WithTop ℕ)} := by
        simp only [Set.mem_ofPred_eq, ← hk]; exact WithTop.coe_le_coe.mpr hn
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem_top]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
      have hnot : ω ∉ {ω' | T ω' ≤ (n : WithTop ℕ)} := fun hle ↦
        hlt (hle.trans_lt (WithTop.coe_lt_top n))
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem (show ω ∉ {ω' | T ω' < ⊤} from hlt)]

/-! ### Theorem 3.2: Tail Expectation Limit for Stopped Martingales -/

/-- **Theorem 3.2 (Banach-space form, lines 101–122)**:
Let `M` be a mean-zero martingale taking values in a real Banach space `E` and `T` an
extended-valued stopping time with respect to `ℱ`. If `stoppedValue M T` is integrable on
`{ω | T ω < ⊤}`, then `lim_{n → ∞} ∫ ω in {T > n}, M n ω ∂μ = -stoppedExpectation μ M T`. -/
theorem tendsto_setIntegral_gt_eq_neg_stoppedExpectation
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ) :
    Tendsto (fun n : ℕ ↦ ∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ)
      atTop (𝓝 (-stoppedExpectation μ M T)) := by
  have heq : (fun n : ℕ ↦ ∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ) =
      fun n : ℕ ↦ - ∫ ω in {ω | T ω ≤ (n : WithTop ℕ)}, stoppedValue M T ω ∂μ := by
    ext n
    exact setIntegral_gt_eq_neg_setIntegral_le hM hM0 hT n
  rw [heq]
  exact (tendsto_setIntegral_le_stoppedExpectation hT hint).neg

/-- **Theorem 3.2 (existential statement matching lines 101–103)**:
Under the hypotheses of Theorem 3.2, there exists `L : E` such that
`∫ ω in {ω | T ω < ⊤}, stoppedValue M T ω ∂μ = L` and
`lim_{n → ∞} ∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ = -L`. -/
theorem exists_stoppedExpectation_and_tendsto_tail
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ) :
    ∃ L : E, (∫ ω in {ω | T ω < ⊤}, stoppedValue M T ω ∂μ = L) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ)
        atTop (𝓝 (-L)) :=
  ⟨stoppedExpectation μ M T, (stoppedExpectation_def μ M T).symm,
    tendsto_setIntegral_gt_eq_neg_stoppedExpectation hM hM0 hT hint⟩

/-- Applying a continuous linear map `Λ : E →L[ℝ] F` between Banach spaces preserves the
martingale property (lines 105, 122). -/
theorem martingale_comp_continuousLinearMap
    {Ω E F : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure Ω} {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (Λ : E →L[ℝ] F) :
    Martingale (fun n ω ↦ Λ (M n ω)) ℱ μ := by
  refine ⟨fun n ↦ Λ.continuous.comp_stronglyMeasurable (hM.stronglyAdapted n), fun i j hij ↦ ?_⟩
  have h1 : μ[fun ω ↦ Λ (M j ω) | ℱ i] =ᵐ[μ] fun ω ↦ Λ (μ[M j | ℱ i] ω) :=
    (Λ.comp_condExp_comm (hM.integrable j)).symm
  exact h1.trans ((hM.2 i j hij).mono fun ω hω ↦ congrArg Λ hω)

/-- Pointwise commutation of `stoppedValue` with a function `f : E → F`. -/
private theorem stoppedValue_comp {Ω E F : Type*} (M : ℕ → Ω → E) (T : Ω → WithTop ℕ)
    (f : E → F) :
    stoppedValue (fun n ω ↦ f (M n ω)) T = fun ω ↦ f (stoppedValue M T ω) :=
  rfl

/-- A continuous linear map `Λ : E →L[ℝ] F` commutes with `stoppedExpectation`
(lines 105, 122). -/
theorem stoppedExpectation_comp_continuousLinearMap
    {Ω E F : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure Ω} (M : ℕ → Ω → E) (T : Ω → WithTop ℕ) (Λ : E →L[ℝ] F)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ) :
    stoppedExpectation μ (fun n ω ↦ Λ (M n ω)) T = Λ (stoppedExpectation μ M T) := by
  simp only [stoppedExpectation_def, stoppedValue_comp]
  exact Λ.integral_comp_comm hint

/-- **Continuous linear functional extension of Theorem 3.2** (lines 105, 122):
for any continuous linear map `Λ : E →L[ℝ] F` and mean-zero martingale `M` with
`IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ`,
`∫ ω in {ω | (n : WithTop ℕ) < T ω}, Λ (M n ω) ∂μ → -Λ (stoppedExpectation μ M T)`. -/
theorem tendsto_setIntegral_gt_comp_continuousLinearMap
    {Ω E F : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ) (Λ : E →L[ℝ] F) :
    Tendsto (fun n : ℕ ↦ ∫ ω in {ω | (n : WithTop ℕ) < T ω}, Λ (M n ω) ∂μ)
      atTop (𝓝 (-Λ (stoppedExpectation μ M T))) := by
  have hM_Λ : Martingale (fun n ω ↦ Λ (M n ω)) ℱ μ :=
    martingale_comp_continuousLinearMap hM Λ
  have hM0_Λ : ∫ ω, Λ (M 0 ω) ∂μ = 0 := by
    rw [Λ.integral_comp_comm (hM.integrable 0), hM0, map_zero]
  have hint_Λ : IntegrableOn (stoppedValue (fun n ω ↦ Λ (M n ω)) T) {ω | T ω < ⊤} μ :=
    Λ.integrable_comp hint
  rw [← stoppedExpectation_comp_continuousLinearMap M T Λ hint]
  exact tendsto_setIntegral_gt_eq_neg_stoppedExpectation hM_Λ hM0_Λ hT hint_Λ

/-! ### Corollary 3.3: Hölder Tail Lower Bounds for Stopped Martingales -/

/-- For `p > 1`, `p` and `p / (p - 1)` are Hölder conjugate exponents. -/
theorem holderConjugate_div_sub_one {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hp, ?_⟩
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Finite-horizon `ℝ≥0∞` Hölder bound on an event** (Corollary 3.3 proof, lines 136–142):
for `p > 1` and `AEStronglyMeasurable f (μ.restrict S)`,
`‖∫ ω in S, f ω ∂μ‖ₑ ^ (p / (p - 1)) ≤ μ S * (∫⁻ ω in S, ‖f ω‖ₑ ^ p ∂μ) ^ (1 / (p - 1))`. -/
theorem eNorm_setIntegral_rpow_le_measure_mul_lintegral
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {f : Ω → E} {S : Set Ω} {p : ℝ} (hp : 1 < p)
    (hfm : AEStronglyMeasurable f (μ.restrict S)) :
    ‖∫ ω in S, f ω ∂μ‖ₑ ^ (p / (p - 1)) ≤
      μ S * (∫⁻ ω in S, ‖f ω‖ₑ ^ p ∂μ) ^ (1 / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  have h_holder := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict S)
    (holderConjugate_div_sub_one hp) hfm.eNorm (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ] at h_holder
  have h_le : ‖∫ ω in S, f ω ∂μ‖ₑ ≤
      (∫⁻ ω in S, ‖f ω‖ₑ ^ p ∂μ) ^ (1 / p) * (μ S) ^ (1 / (p / (p - 1))) :=
    (eNorm_integral_le_lintegral_eNorm f).trans h_holder
  have h_rpow := ENNReal.rpow_le_rpow h_le hq0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / p * (p / (p - 1)) = 1 / (p - 1) by have := hp0.ne'; field_simp,
    one_div_mul_cancel hq0.ne', ENNReal.rpow_one, mul_comm] at h_rpow
  exact h_rpow

/-- **Finite-horizon Hölder bound on an event** (Corollary 3.3 proof, lines 136–142):
for `p > 1`, `IntegrableOn (fun ω ↦ ‖f ω‖ ^ p) S μ`, `AEStronglyMeasurable f (μ.restrict S)`, and
`μ S ≠ ⊤`,
`‖∫ ω in S, f ω ∂μ‖ ^ (p / (p - 1)) ≤ μ.real S * (∫ ω in S, ‖f ω‖ ^ p ∂μ) ^ (1 / (p - 1))`. -/
theorem norm_setIntegral_rpow_le_measureReal_mul_rpow
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {f : Ω → E} {S : Set Ω} {p : ℝ} (hp : 1 < p)
    (hf : IntegrableOn (fun ω ↦ ‖f ω‖ ^ p) S μ)
    (hfm : AEStronglyMeasurable f (μ.restrict S)) (hμS : μ S ≠ ⊤) :
    ‖∫ ω in S, f ω ∂μ‖ ^ (p / (p - 1)) ≤
      μ.real S * (∫ ω in S, ‖f ω‖ ^ p ∂μ) ^ (1 / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  have : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hμS.lt_top⟩
  have h_eLp : eLpNorm (fun ω ↦ ‖f ω‖) (ENNReal.ofReal p) (μ.restrict S) < ∞ := by
    rw [eLpNorm_norm f hfm,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hfm]
    rw [ENNReal.toReal_ofReal hp0.le]
    have h_eq : (fun ω ↦ ‖f ω‖ₑ ^ p) = fun ω ↦ ENNReal.ofReal (‖f ω‖ ^ p) := by
      ext ω
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [h_eq]
    exact hf.integrable.lintegral_lt_top
  have h_memLp_f : MemLp (fun ω ↦ ‖f ω‖) (ENNReal.ofReal p) (μ.restrict S) := h_eLp
  have h_memLp_one :
      MemLp (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal (p / (p - 1))) (μ.restrict S) :=
    memLp_const (1 : ℝ)
  have h_holder := integral_mul_le_Lp_mul_Lq_of_nonneg (holderConjugate_div_sub_one hp)
    (Eventually.of_forall fun ω ↦ norm_nonneg (f ω))
    (Eventually.of_forall fun _ ↦ zero_le_one)
    h_memLp_f h_memLp_one
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul] at h_holder
  rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def] at h_holder
  have hI_nn : 0 ≤ ∫ ω in S, ‖f ω‖ ^ p ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) p
  have h_rpow := Real.rpow_le_rpow (norm_nonneg _)
    ((norm_integral_le_integral_norm f).trans h_holder) hq0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hI_nn _) (Real.rpow_nonneg measureReal_nonneg _),
    ← Real.rpow_mul hI_nn, ← Real.rpow_mul measureReal_nonneg,
    show 1 / p * (p / (p - 1)) = 1 / (p - 1) by have := hp0.ne'; field_simp,
    one_div_mul_cancel hq0.ne', Real.rpow_one, mul_comm] at h_rpow
  exact h_rpow

/-- Helper lemma passing from `Tendsto a atTop (𝓝 C)` and `∀ n, a n ≤ b n` to asymptotic lower
bounds in `ℝ≥0∞`, `ℝ` (eventual), and `ℝ` (`Filter.liminf`). -/
private lemma le_liminf_of_tendsto_of_le {a b : ℕ → ℝ} {C : ℝ}
    (hab : ∀ n, a n ≤ b n) (htend : Tendsto a atTop (𝓝 C)) :
    ENNReal.ofReal C ≤ Filter.liminf (fun n ↦ ENNReal.ofReal (b n)) atTop ∧
      (∀ ε > 0, ∀ᶠ n in atTop, C - ε ≤ b n) ∧
      (IsCoboundedUnder (· ≥ ·) atTop b → C ≤ Filter.liminf b atTop) := by
  refine ⟨?_, ?_, ?_⟩
  · have htend_enn : Tendsto (fun n ↦ ENNReal.ofReal (a n)) atTop (𝓝 (ENNReal.ofReal C)) :=
      (ENNReal.continuous_ofReal.tendsto C).comp htend
    rw [← htend_enn.liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (hab n))
  · intro ε hε
    have hlt : C - ε < C := sub_lt_self C hε
    filter_upwards [htend.eventually (eventually_gt_nhds hlt)] with n hn
    exact hn.le.trans (hab n)
  · intro hcob
    rw [← htend.liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall hab) htend.isBoundedUnder_ge hcob

/-- Under the hypotheses of Corollary 3.3, `‖∫_{T > n} M_n ∂μ‖^{p/(p-1)}` converges to
`‖stoppedExpectation μ M T‖^{p/(p-1)}`. -/
private lemma tendsto_norm_setIntegral_gt_rpow
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ)
    {p : ℝ} (hp : 1 < p) :
    Tendsto (fun n : ℕ ↦ ‖∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ‖ ^ (p / (p - 1)))
      atTop (𝓝 (‖stoppedExpectation μ M T‖ ^ (p / (p - 1)))) := by
  have hq0 : 0 ≤ p / (p - 1) := div_nonneg (by linarith) (by linarith)
  have htend_norm :
      Tendsto (fun n : ℕ ↦ ‖∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ‖)
        atTop (𝓝 ‖stoppedExpectation μ M T‖) := by
    simpa only [norm_neg] using
      (tendsto_setIntegral_gt_eq_neg_stoppedExpectation hM hM0 hT hint).norm
  exact (Real.continuousAt_rpow_const _ _ (Or.inr hq0)).tendsto.comp htend_norm

/-- **Corollary 3.3 (hypothesis-free `ℝ≥0∞` Lebesgue liminf form, lines 129–145)**:
For any `p > 1`, Banach-space-valued mean-zero martingale `M`, and stopping time `T` with
`IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ` (without any `L^p` integrability assumption on
`M n`),
`ENNReal.ofReal (‖stoppedExpectation μ M T‖ ^ (p / (p - 1))) ≤`
`liminf_{n → ∞} μ {T > n} * (∫⁻ ω in {T > n}, ‖M n ω‖ₑ ^ p ∂μ) ^ (1 / (p - 1))`. -/
theorem lintegral_norm_stoppedExpectation_rpow_le_liminf
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ)
    {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal (‖stoppedExpectation μ M T‖ ^ (p / (p - 1))) ≤
      Filter.liminf
        (fun n : ℕ ↦ μ {ω | (n : WithTop ℕ) < T ω} *
          (∫⁻ ω in {ω | (n : WithTop ℕ) < T ω}, ‖M n ω‖ₑ ^ p ∂μ) ^ (1 / (p - 1)))
        atTop := by
  have hq0 : 0 ≤ p / (p - 1) := div_nonneg (by linarith) (by linarith)
  have htend_enn :
      Tendsto
        (fun n : ℕ ↦
          ENNReal.ofReal (‖∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ‖ ^ (p / (p - 1))))
        atTop (𝓝 (ENNReal.ofReal (‖stoppedExpectation μ M T‖ ^ (p / (p - 1))))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_norm_setIntegral_gt_rpow hM hM0 hT hint hp)
  rw [← htend_enn.liminf_eq]
  refine Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
  have hfm : AEStronglyMeasurable (M n) (μ.restrict {ω | (n : WithTop ℕ) < T ω}) :=
    ((hM.stronglyAdapted n).mono (ℱ.le n)).aestronglyMeasurable.restrict
  have h_eq :
      ENNReal.ofReal (‖∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ‖ ^ (p / (p - 1))) =
        ‖∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ‖ₑ ^ (p / (p - 1)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0, ofReal_norm]
  rw [h_eq]
  exact eNorm_setIntegral_rpow_le_measure_mul_lintegral hp hfm

/-- **Corollary 3.3 (hypothesis-free bounded linear functional `ℝ≥0∞` Lebesgue liminf form,
lines 129–145)**:
For any `p > 1`, Banach-space-valued mean-zero martingale `M`, stopping time `T` with
`IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ`, and bounded linear functional `Λ : E →L[ℝ] ℝ`
(without any `L^p` integrability assumption on `M n` or `Λ ∘ M n`),
`ENNReal.ofReal (|Λ (stoppedExpectation μ M T)| ^ (p / (p - 1))) ≤`
`liminf_{n → ∞} μ {T > n} * (∫⁻ ω in {T > n}, ENNReal.ofReal (|Λ (M n ω)| ^ p) ∂μ) ^ (1 / (p - 1))`.
-/
theorem lintegral_abs_stoppedExpectation_comp_rpow_le_liminf
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ)
    {p : ℝ} (hp : 1 < p) (Λ : E →L[ℝ] ℝ) :
    ENNReal.ofReal (|Λ (stoppedExpectation μ M T)| ^ (p / (p - 1))) ≤
      Filter.liminf
        (fun n : ℕ ↦ μ {ω | (n : WithTop ℕ) < T ω} *
          (∫⁻ ω in {ω | (n : WithTop ℕ) < T ω},
            ENNReal.ofReal (|Λ (M n ω)| ^ p) ∂μ) ^ (1 / (p - 1)))
        atTop := by
  have hp0 : 0 ≤ p := by linarith
  have hM0_Λ : ∫ ω, Λ (M 0 ω) ∂μ = 0 := by
    rw [Λ.integral_comp_comm (hM.integrable 0), hM0, map_zero]
  rw [← stoppedExpectation_comp_continuousLinearMap M T Λ hint]
  have h_main := lintegral_norm_stoppedExpectation_rpow_le_liminf
    (martingale_comp_continuousLinearMap hM Λ) hM0_Λ hT (Λ.integrable_comp hint) hp
  have h_eNorm : ∀ n ω, ‖Λ (M n ω)‖ₑ ^ p = ENNReal.ofReal (|Λ (M n ω)| ^ p) := fun n ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0]
  simpa only [Real.norm_eq_abs, h_eNorm] using h_main

/-- **Corollary 3.3 (`ℝ≥0∞` liminf form, lines 129–145)**:
For any `p > 1`, Banach-space-valued mean-zero martingale `M` with tail `p`-th moment
`IntegrableOn (fun ω ↦ ‖M n ω‖ ^ p) {ω | (n : WithTop ℕ) < T ω} μ`, and stopping time `T` with
`IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ`,
`ENNReal.ofReal (‖stoppedExpectation μ M T‖ ^ (p / (p - 1))) ≤`
`liminf_{n → ∞} ENNReal.ofReal (P(T > n) * (E[‖M_n‖^p I(T > n)]) ^ (1 / (p - 1)))`. -/
theorem ofReal_norm_stoppedExpectation_rpow_le_liminf
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ)
    {p : ℝ} (hp : 1 < p)
    (hMp : ∀ n, IntegrableOn (fun ω ↦ ‖M n ω‖ ^ p) {ω | (n : WithTop ℕ) < T ω} μ) :
    ENNReal.ofReal (‖stoppedExpectation μ M T‖ ^ (p / (p - 1))) ≤
      Filter.liminf
        (fun n : ℕ ↦ ENNReal.ofReal
          (μ.real {ω | (n : WithTop ℕ) < T ω} *
            (∫ ω in {ω | (n : WithTop ℕ) < T ω}, ‖M n ω‖ ^ p ∂μ) ^ (1 / (p - 1))))
        atTop :=
  (le_liminf_of_tendsto_of_le
    (fun n ↦ norm_setIntegral_rpow_le_measureReal_mul_rpow hp (hMp n)
      ((hM.stronglyAdapted n).mono (ℱ.le n)).aestronglyMeasurable.restrict
      (measure_ne_top μ _))
    (tendsto_norm_setIntegral_gt_rpow hM hM0 hT hint hp)).1

/-- **Corollary 3.3 (real `Filter.liminf` form, lines 129–145)**:
For `p > 1`, under localized tail `L^p` integrability and coboundedness of the Hölder tail
sequence,
`‖stoppedExpectation μ M T‖ ^ (p / (p - 1)) ≤`
`liminf_{n → ∞} P(T > n) * (E[‖M_n‖^p I(T > n)]) ^ (1 / (p - 1))`. -/
theorem norm_stoppedExpectation_rpow_le_liminf
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ)
    {p : ℝ} (hp : 1 < p)
    (hMp : ∀ n, IntegrableOn (fun ω ↦ ‖M n ω‖ ^ p) {ω | (n : WithTop ℕ) < T ω} μ)
    (hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ μ.real {ω | (n : WithTop ℕ) < T ω} *
        (∫ ω in {ω | (n : WithTop ℕ) < T ω}, ‖M n ω‖ ^ p ∂μ) ^ (1 / (p - 1)))) :
    ‖stoppedExpectation μ M T‖ ^ (p / (p - 1)) ≤
      Filter.liminf
        (fun n : ℕ ↦ μ.real {ω | (n : WithTop ℕ) < T ω} *
          (∫ ω in {ω | (n : WithTop ℕ) < T ω}, ‖M n ω‖ ^ p ∂μ) ^ (1 / (p - 1)))
        atTop :=
  (le_liminf_of_tendsto_of_le
    (fun n ↦ norm_setIntegral_rpow_le_measureReal_mul_rpow hp (hMp n)
      ((hM.stronglyAdapted n).mono (ℱ.le n)).aestronglyMeasurable.restrict
      (measure_ne_top μ _))
    (tendsto_norm_setIntegral_gt_rpow hM hM0 hT hint hp)).2.2 hcob

/-- **Corollary 3.3 (unconditional eventual real lower bound, lines 129–145)**:
For `p > 1`, localized tail `L^p` integrability, and every `ε > 0`, eventually for all large `n`,
`‖stoppedExpectation μ M T‖ ^ (p / (p - 1)) - ε ≤`
`P(T > n) * (E[‖M_n‖^p I(T > n)]) ^ (1 / (p - 1))`. -/
theorem eventually_norm_stoppedExpectation_rpow_sub_le
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ)
    {p : ℝ} (hp : 1 < p)
    (hMp : ∀ n, IntegrableOn (fun ω ↦ ‖M n ω‖ ^ p) {ω | (n : WithTop ℕ) < T ω} μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖stoppedExpectation μ M T‖ ^ (p / (p - 1)) - ε ≤
        μ.real {ω | (n : WithTop ℕ) < T ω} *
          (∫ ω in {ω | (n : WithTop ℕ) < T ω}, ‖M n ω‖ ^ p ∂μ) ^ (1 / (p - 1)) :=
  (le_liminf_of_tendsto_of_le
    (fun n ↦ norm_setIntegral_rpow_le_measureReal_mul_rpow hp (hMp n)
      ((hM.stronglyAdapted n).mono (ℱ.le n)).aestronglyMeasurable.restrict
      (measure_ne_top μ _))
    (tendsto_norm_setIntegral_gt_rpow hM hM0 hT hint hp)).2.1 ε hε

/-- **Corollary 3.3 (real-valued specialization, lines 129–134)**:
`|stoppedExpectation μ M T| ^ (p / (p - 1)) ≤`
`liminf_{n → ∞} P(T > n) * (E[|M_n|^p I(T > n)]) ^ (1 / (p - 1))`. -/
theorem abs_stoppedExpectation_rpow_le_liminf
    {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ)
    {p : ℝ} (hp : 1 < p)
    (hMp : ∀ n, IntegrableOn (fun ω ↦ |M n ω| ^ p) {ω | (n : WithTop ℕ) < T ω} μ)
    (hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ μ.real {ω | (n : WithTop ℕ) < T ω} *
        (∫ ω in {ω | (n : WithTop ℕ) < T ω}, |M n ω| ^ p ∂μ) ^ (1 / (p - 1)))) :
    |stoppedExpectation μ M T| ^ (p / (p - 1)) ≤
      Filter.liminf
        (fun n : ℕ ↦ μ.real {ω | (n : WithTop ℕ) < T ω} *
          (∫ ω in {ω | (n : WithTop ℕ) < T ω}, |M n ω| ^ p ∂μ) ^ (1 / (p - 1)))
        atTop := by
  simpa only [Real.norm_eq_abs] using
    norm_stoppedExpectation_rpow_le_liminf hM hM0 hT hint hp
      (by simpa only [Real.norm_eq_abs] using hMp)
      (by simpa only [Real.norm_eq_abs] using hcob)

/-- **Corollary 3.3 (bounded linear functional `ℝ≥0∞` form, lines 129–145)**:
For a Banach-space-valued mean-zero martingale `M`, bounded linear functional `Λ : E →L[ℝ] ℝ`
with tail `p`-th moment `IntegrableOn (fun ω ↦ |Λ (M n ω)| ^ p) {ω | (n : WithTop ℕ) < T ω} μ`
(`p > 1`), and stopping time `T`,
`ENNReal.ofReal (|Λ (stoppedExpectation μ M T)| ^ (p / (p - 1))) ≤`
`liminf_{n → ∞} ENNReal.ofReal (P(T > n) * (E[|Λ (M_n)|^p I(T > n)]) ^ (1 / (p - 1)))`. -/
theorem ofReal_abs_stoppedExpectation_comp_rpow_le_liminf
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ)
    {p : ℝ} (hp : 1 < p) (Λ : E →L[ℝ] ℝ)
    (hMp : ∀ n, IntegrableOn (fun ω ↦ |Λ (M n ω)| ^ p) {ω | (n : WithTop ℕ) < T ω} μ) :
    ENNReal.ofReal (|Λ (stoppedExpectation μ M T)| ^ (p / (p - 1))) ≤
      Filter.liminf
        (fun n : ℕ ↦ ENNReal.ofReal
          (μ.real {ω | (n : WithTop ℕ) < T ω} *
            (∫ ω in {ω | (n : WithTop ℕ) < T ω}, |Λ (M n ω)| ^ p ∂μ) ^ (1 / (p - 1))))
        atTop := by
  have hM0_Λ : ∫ ω, Λ (M 0 ω) ∂μ = 0 := by
    rw [Λ.integral_comp_comm (hM.integrable 0), hM0, map_zero]
  rw [← stoppedExpectation_comp_continuousLinearMap M T Λ hint]
  simpa only [Real.norm_eq_abs] using ofReal_norm_stoppedExpectation_rpow_le_liminf
    (martingale_comp_continuousLinearMap hM Λ) hM0_Λ hT (Λ.integrable_comp hint) hp
    (by simpa only [Real.norm_eq_abs] using hMp)

/-- **Corollary 3.3 (bounded linear functional real `Filter.liminf` form, lines 129–145)**:
For a Banach-space-valued mean-zero martingale `M`, bounded linear functional `Λ : E →L[ℝ] ℝ`
with tail `p`-th moment `IntegrableOn (fun ω ↦ |Λ (M n ω)| ^ p) {ω | (n : WithTop ℕ) < T ω} μ`
(`p > 1`), and stopping time `T`,
`|Λ (stoppedExpectation μ M T)| ^ (p / (p - 1)) ≤`
`liminf_{n → ∞} P(T > n) * (E[|Λ (M_n)|^p I(T > n)]) ^ (1 / (p - 1))`. -/
theorem abs_stoppedExpectation_comp_rpow_le_liminf
    {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ)
    {p : ℝ} (hp : 1 < p) (Λ : E →L[ℝ] ℝ)
    (hMp : ∀ n, IntegrableOn (fun ω ↦ |Λ (M n ω)| ^ p) {ω | (n : WithTop ℕ) < T ω} μ)
    (hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ μ.real {ω | (n : WithTop ℕ) < T ω} *
        (∫ ω in {ω | (n : WithTop ℕ) < T ω}, |Λ (M n ω)| ^ p ∂μ) ^ (1 / (p - 1)))) :
    |Λ (stoppedExpectation μ M T)| ^ (p / (p - 1)) ≤
      Filter.liminf
        (fun n : ℕ ↦ μ.real {ω | (n : WithTop ℕ) < T ω} *
          (∫ ω in {ω | (n : WithTop ℕ) < T ω}, |Λ (M n ω)| ^ p ∂μ) ^ (1 / (p - 1)))
        atTop := by
  have hM0_Λ : ∫ ω, Λ (M 0 ω) ∂μ = 0 := by
    rw [Λ.integral_comp_comm (hM.integrable 0), hM0, map_zero]
  rw [← stoppedExpectation_comp_continuousLinearMap M T Λ hint]
  exact abs_stoppedExpectation_rpow_le_liminf (martingale_comp_continuousLinearMap hM Λ) hM0_Λ hT
    (Λ.integrable_comp hint) hp hMp hcob

/-! ### Corollary 3.4: Second-Moment Linear Variance Specialization -/

/-- **Finite-`n` second-moment tail bound** (Corollary 3.4 proof, lines 147–152):
if `M n ∈ L²(μ)` with `∫ (M n ω)^2 ∂μ = n`, then for any measurable event `S` with `μ S ≠ ⊤`,
`(∫ ω in S, M n ω ∂μ)^2 ≤ n * μ.real S`. -/
theorem sq_setIntegral_le_nat_mul_measureReal
    {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {M : ℕ → Ω → ℝ} {S : Set Ω} {n : ℕ}
    (hM2 : MemLp (M n) 2 μ) (hvar : ∫ ω, (M n ω) ^ 2 ∂μ = (n : ℝ))
    (hS : MeasurableSet S) (hμS : μ S ≠ ⊤) :
    (∫ ω in S, M n ω ∂μ) ^ 2 ≤ (n : ℝ) * μ.real S := by
  have hsq_int : Integrable (fun ω ↦ (M n ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hM2.aestronglyMeasurable).mp hM2
  have hnorm_int : IntegrableOn (fun ω ↦ ‖M n ω‖ ^ (2 : ℝ)) S μ := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hsq_int.integrableOn
  have h := norm_setIntegral_rpow_le_measureReal_mul_rpow (p := 2) one_lt_two hnorm_int
    hM2.aestronglyMeasurable.restrict hμS
  have hexp1 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  have hexp2 : (1 : ℝ) / (2 - 1) = 1 := by norm_num
  rw [hexp1, hexp2, Real.rpow_two, Real.rpow_one, Real.norm_eq_abs, sq_abs] at h
  have hsq_eq : ∫ ω in S, ‖M n ω‖ ^ (2 : ℝ) ∂μ = ∫ ω in S, (M n ω) ^ 2 ∂μ := by
    refine setIntegral_congr_fun hS fun ω _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [hsq_eq] at h
  have hset_le : ∫ ω in S, (M n ω) ^ 2 ∂μ ≤ (n : ℝ) := by
    rw [← hvar]
    exact setIntegral_le_integral hsq_int (Eventually.of_forall fun ω ↦ sq_nonneg (M n ω))
  calc (∫ ω in S, M n ω ∂μ) ^ 2
      ≤ μ.real S * ∫ ω in S, (M n ω) ^ 2 ∂μ := h
    _ ≤ μ.real S * (n : ℝ) := mul_le_mul_of_nonneg_left hset_le measureReal_nonneg
    _ = (n : ℝ) * μ.real S := mul_comm _ _

/-- Under the hypotheses of Theorem 3.2 for a real martingale, `(∫_{T > n} M_n ∂μ)^2` converges to
`(stoppedExpectation μ M T)^2`. -/
private lemma tendsto_sq_setIntegral_gt
    {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ) :
    Tendsto (fun n : ℕ ↦ (∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ) ^ 2)
      atTop (𝓝 ((stoppedExpectation μ M T) ^ 2)) := by
  simpa only [neg_sq] using
    (tendsto_setIntegral_gt_eq_neg_stoppedExpectation hM hM0 hT hint).pow 2

/-- **Corollary 3.4 (`ℝ≥0∞` liminf form, lines 147–152)**:
For a mean-zero real martingale `M` with `M n ∈ L²(μ)` and `∫ (M n ω)^2 ∂μ = n`, and any
extended-valued stopping time `T` with `IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ`,
`ENNReal.ofReal ((stoppedExpectation μ M T)^2) ≤`
`liminf_{n → ∞} ENNReal.ofReal (n * P(T > n))`. -/
theorem ofReal_sq_stoppedExpectation_le_liminf_nat_mul_measureReal
    {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    (hM2 : ∀ n, MemLp (M n) 2 μ) (hvar : ∀ n, ∫ ω, (M n ω) ^ 2 ∂μ = (n : ℝ))
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ) :
    ENNReal.ofReal ((stoppedExpectation μ M T) ^ 2) ≤
      Filter.liminf
        (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * μ.real {ω | (n : WithTop ℕ) < T ω}))
        atTop :=
  (le_liminf_of_tendsto_of_le
    (fun n ↦ sq_setIntegral_le_nat_mul_measureReal (hM2 n) (hvar n)
      (measurableSet_gt_coe hT n) (measure_ne_top μ _))
    (tendsto_sq_setIntegral_gt hM hM0 hT hint)).1

/-- **Corollary 3.4 (real `Filter.liminf` form, lines 147–152)**:
For a mean-zero real martingale `M` with `M n ∈ L²(μ)` and `∫ (M n ω)^2 ∂μ = n`, and any
extended-valued stopping time `T` with `IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ`,
`(stoppedExpectation μ M T)^2 ≤ liminf_{n → ∞} n * P(T > n)`. -/
theorem sq_stoppedExpectation_le_liminf_nat_mul_measureReal
    {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    (hM2 : ∀ n, MemLp (M n) 2 μ) (hvar : ∀ n, ∫ ω, (M n ω) ^ 2 ∂μ = (n : ℝ))
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ)
    (hcob : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ (n : ℝ) * μ.real {ω | (n : WithTop ℕ) < T ω})) :
    (stoppedExpectation μ M T) ^ 2 ≤
      Filter.liminf (fun n : ℕ ↦ (n : ℝ) * μ.real {ω | (n : WithTop ℕ) < T ω}) atTop :=
  (le_liminf_of_tendsto_of_le
    (fun n ↦ sq_setIntegral_le_nat_mul_measureReal (hM2 n) (hvar n)
      (measurableSet_gt_coe hT n) (measure_ne_top μ _))
    (tendsto_sq_setIntegral_gt hM hM0 hT hint)).2.2 hcob

/-- **Corollary 3.4 (unconditional eventual real lower bound, lines 147–152)**:
For a mean-zero real martingale `M` with `M n ∈ L²(μ)` and `∫ (M n ω)^2 ∂μ = n`, and every
`ε > 0`, eventually for all large `n`,
`(stoppedExpectation μ M T)^2 - ε ≤ n * P(T > n)`. -/
theorem eventually_sq_stoppedExpectation_sub_le_nat_mul_measureReal
    {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (hM0 : ∫ ω, M 0 ω ∂μ = 0)
    (hM2 : ∀ n, MemLp (M n) 2 μ) (hvar : ∀ n, ∫ ω, (M n ω) ^ 2 ∂μ = (n : ℝ))
    {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T)
    (hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (stoppedExpectation μ M T) ^ 2 - ε ≤ (n : ℝ) * μ.real {ω | (n : WithTop ℕ) < T ω} :=
  (le_liminf_of_tendsto_of_le
    (fun n ↦ sq_setIntegral_le_nat_mul_measureReal (hM2 n) (hvar n)
      (measurableSet_gt_coe hT n) (measure_ne_top μ _))
    (tendsto_sq_setIntegral_gt hM hM0 hT hint)).2.1 ε hε

/-! ### Non-Vacuity Witness for Theorem 3.2 and Corollaries 3.3–3.4 -/

/-- Concrete non-vacuity witness for Theorem 3.2 (lines 101–103: *"neither `L` nor `P(T = ∞)` need
be `0`"*): on any probability space `[IsProbabilityMeasure μ]` with a measurable event `A`, the
mean-zero martingale `M n ω = 1_A(ω) P(Aᶜ) - 1_{Aᶜ}(ω) P(A)` and stopping time `T` equal to `1` on
`A` and `⊤` on `Aᶜ` satisfy `Martingale M ℱ μ`, `∫ M 0 ∂μ = 0`,
`stoppedExpectation μ M T = P(A) P(Aᶜ)`, `P(T = ⊤) = P(Aᶜ)`, and
`lim_{n → ∞} ∫_{T > n} M_n ∂μ = -P(A) P(Aᶜ)`. -/
theorem nonvacuous_theorem_3_2_positive_infinite_stopping_prob
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) :
    ∃ (ℱ : Filtration ℕ m0) (M : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ),
      Martingale M ℱ μ ∧
      (∫ ω, M 0 ω ∂μ = 0) ∧
      IsStoppingTime ℱ T ∧
      IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ ∧
      stoppedExpectation μ M T = μ.real A * μ.real Aᶜ ∧
      μ {ω | T ω = ⊤} = μ Aᶜ ∧
      Tendsto (fun n : ℕ ↦ ∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ)
        atTop (𝓝 (-(μ.real A * μ.real Aᶜ))) := by
  classical
  let ℱ : Filtration ℕ m0 := ⟨fun _ ↦ m0, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let M : ℕ → Ω → ℝ := fun _ ω ↦
    A.indicator (fun _ ↦ μ.real Aᶜ) ω - Aᶜ.indicator (fun _ ↦ μ.real A) ω
  let T : Ω → WithTop ℕ := fun ω ↦ if ω ∈ A then ((1 : ℕ) : WithTop ℕ) else ⊤
  have hX_meas : StronglyMeasurable[m0] (M 0) :=
    (stronglyMeasurable_const.indicator hA).sub (stronglyMeasurable_const.indicator hA.compl)
  have hX_int : Integrable (M 0) μ :=
    ((integrable_const (μ.real Aᶜ)).indicator hA).sub
      ((integrable_const (μ.real A)).indicator hA.compl)
  have hM : Martingale M ℱ μ :=
    ⟨fun _ ↦ hX_meas, fun _ _ _ ↦ EventuallyEq.of_eq (condExp_of_stronglyMeasurable le_rfl
      hX_meas hX_int)⟩
  have hM0 : ∫ ω, M 0 ω ∂μ = 0 := by
    dsimp only [M]
    rw [integral_sub ((integrable_const (μ.real Aᶜ)).indicator hA)
      ((integrable_const (μ.real A)).indicator hA.compl),
      integral_indicator_const _ hA, integral_indicator_const _ hA.compl,
      smul_eq_mul, smul_eq_mul, mul_comm (μ.real A) (μ.real Aᶜ), sub_self]
  have hT : IsStoppingTime ℱ T := fun n ↦ by
    change MeasurableSet[m0] {ω | T ω ≤ (n : WithTop ℕ)}
    rcases n with _ | n
    · have h0 : {ω | T ω ≤ ((0 : ℕ) : WithTop ℕ)} = ∅ := by
        ext ω; by_cases hω : ω ∈ A <;> simp [T, hω]
      exact h0 ▸ MeasurableSet.empty
    · have h1 : {ω | T ω ≤ ((n + 1 : ℕ) : WithTop ℕ)} = A := by
        ext ω; by_cases hω : ω ∈ A
        · simp only [T, hω, ↓reduceIte, Set.mem_ofPred_eq, iff_true]
          exact WithTop.coe_le_coe.mpr (Nat.succ_pos n)
        · simp [T, hω]
      exact h1 ▸ hA
  have hlt_top : {ω | T ω < ⊤} = A := by ext ω; by_cases hω : ω ∈ A <;> simp [T, hω]
  have heq_top : {ω | T ω = ⊤} = Aᶜ := by ext ω; by_cases hω : ω ∈ A <;> simp [T, hω]
  have hstopped : stoppedValue M T = M 0 := rfl
  have hint : IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ := hstopped ▸ hX_int.integrableOn
  have hL : stoppedExpectation μ M T = μ.real A * μ.real Aᶜ := by
    rw [stoppedExpectation_def, hstopped, hlt_top]
    have hA_eq : ∫ ω in A, M 0 ω ∂μ = ∫ ω in A, μ.real Aᶜ ∂μ :=
      setIntegral_congr_fun hA fun ω hω ↦ by
        simp [M, Set.indicator_of_mem hω, Set.indicator_of_notMem (show ω ∉ Aᶜ from fun h ↦ h hω)]
    rw [hA_eq, setIntegral_const, smul_eq_mul]
  refine ⟨ℱ, M, T, hM, hM0, hT, hint, hL, congrArg μ heq_top, ?_⟩
  rw [← hL]
  exact tendsto_setIntegral_gt_eq_neg_stoppedExpectation hM hM0 hT hint

/-- Concrete zero-parameter non-vacuity witness for Theorem 3.2 (lines 101–103: *"neither `L` nor
`P(T = ∞)` need be `0`"*): on `Bool` equipped with the fair Bernoulli probability measure, there
exist a filtration `ℱ`, a mean-zero martingale `M`, and an extended-valued stopping time `T` with
`stoppedExpectation μ M T = 1 / 4 ≠ 0`, `μ.real {ω | T ω = ⊤} = 1 / 2 > 0`, and
`lim_{n → ∞} ∫_{T > n} M_n ∂μ = -(1 / 4)`. -/
theorem exists_nonvacuous_theorem_3_2 :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℕ inferInstance)
      (M : ℕ → Bool → ℝ) (T : Bool → WithTop ℕ),
      Martingale M ℱ μ ∧
      (∫ ω, M 0 ω ∂μ = 0) ∧
      IsStoppingTime ℱ T ∧
      IntegrableOn (stoppedValue M T) {ω | T ω < ⊤} μ ∧
      stoppedExpectation μ M T = 1 / 4 ∧
      stoppedExpectation μ M T ≠ 0 ∧
      μ.real {ω | T ω = ⊤} = 1 / 2 ∧
      0 < μ.real {ω | T ω = ⊤} ∧
      Tendsto (fun n : ℕ ↦ ∫ ω in {ω | (n : WithTop ℕ) < T ω}, M n ω ∂μ)
        atTop (𝓝 (-(1 / 4 : ℝ))) := by
  let μ : Measure Bool :=
    ((1 / 2 : ℝ≥0∞) • Measure.dirac true) + ((1 / 2 : ℝ≥0∞) • Measure.dirac false)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hA : MeasurableSet ({true} : Set Bool) := MeasurableSet.of_discrete
  have hμA : μ.real ({true} : Set Bool) = 1 / 2 := by simp [μ, Measure.real]
  have hμAc : μ.real ({true}ᶜ : Set Bool) = 1 / 2 := by simp [μ, Measure.real]
  obtain ⟨ℱ, M, T, hM, hM0, hT, hint, hL, htop, htend⟩ :=
    nonvacuous_theorem_3_2_positive_infinite_stopping_prob (μ := μ) hA
  have hL' : stoppedExpectation μ M T = 1 / 4 := by rw [hL, hμA, hμAc]; norm_num
  have htop' : μ.real {ω | T ω = ⊤} = 1 / 2 := by rw [Measure.real, htop, ← Measure.real, hμAc]
  refine ⟨μ, hprob, ℱ, M, T, hM, hM0, hT, hint, hL', ?_, htop', ?_, ?_⟩
  · rw [hL']; norm_num
  · rw [htop']; norm_num
  · simpa only [hμA, hμAc, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] using htend

end Papers.arxiv_2601_17175
