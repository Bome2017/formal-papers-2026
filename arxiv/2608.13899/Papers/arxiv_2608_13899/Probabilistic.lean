module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulvi Yurtsever, "Does the Hardin-Taylor
   Predictor Actually Predict the Future? Yes; but Only in Retrospect", arXiv:2608.13899,
   https://arxiv.org/abs/2608.13899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13899.Predictor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Basic.Real.Basic

/-!
# Probabilistic Analysis: Time-Domain Success vs. Continuation-Space Failure

Formalizes Section VI, the footnote `[ftnote1]`, and Figure 1 of Ulvi Yurtsever,
*"Does the Hardin--Taylor Predictor Actually Predict the Future? Yes; but Only in Retrospect"*
(`arXiv:2608.13899`):

1. **Time-domain nullity for a fixed trajectory**: for every `f : ℝ → S`, `failureSet r f` has
   Lebesgue measure zero (`volume_failureSet_eq_zero`), hence measure zero under any law
   `ν ≪ volume` (`measure_failureSet_eq_zero_of_ac`, `ae_not_mem_failureSet_of_ac`).
2. **Continuation-space success event and rational-union reduction**: for fixed `t₀ : ℝ` and
   observed past `h : Set.Iio t₀ → S`, `successEvent r h` (`A_h`) equals
   `{g : continuationClass h | t₀ ∉ failureSet r g.1}` and decomposes as the countable union of
   `intervalAgreementEvent r h q` over positive rationals `q : {q : ℚ // 0 < q}`
   (`successEvent_eq_iUnion_rat`). Under the rational interval-agreement null condition of
   `[ftnote1]`, `μ (successEvent r h) = 0` (`measure_successEvent_eq_zero_of_rat_null`,
   `measure_successEvent_eq_zero`), so for a probability measure `μ` on `continuationClass h`,
   `μ {g | t₀ ∈ failureSet r g.1} = 1` and `∀ᵐ g ∂μ, t₀ ∈ failureSet r g.1`.
3. **Concrete continuation law and reconciliation (Section VI & Figure 1)**: constructs an
   explicit Gaussian-shift probability measure `continuationGaussianLaw r h` on
   `continuationClass h` (for `S = ℝ`) satisfying the interval-agreement null condition, proves the
   joint reconciliation theorem (`section_six_reconciliation`), and verifies non-vacuity on the
   Figure 1 configuration (`figure_one_realization`).

## Main declarations

- `Papers.arxiv_2608_13899.volume_failureSet_eq_zero`,
  `Papers.arxiv_2608_13899.measure_failureSet_eq_zero_of_ac`,
  `Papers.arxiv_2608_13899.measure_compl_failureSet_eq_one_of_ac`,
  `Papers.arxiv_2608_13899.ae_not_mem_failureSet_of_ac`,
  `Papers.arxiv_2608_13899.ae_succeedsAt_of_ac`
- `Papers.arxiv_2608_13899.successEvent`,
  `Papers.arxiv_2608_13899.intervalAgreementEvent`,
  `Papers.arxiv_2608_13899.mem_successEvent_iff_succeedsAt`,
  `Papers.arxiv_2608_13899.mem_successEvent_iff_not_mem_failureSet`,
  `Papers.arxiv_2608_13899.successEvent_eq_iUnion_rat`
- `Papers.arxiv_2608_13899.measure_successEvent_eq_zero_of_rat_null`,
  `Papers.arxiv_2608_13899.measure_successEvent_eq_zero`,
  `Papers.arxiv_2608_13899.measure_failureSet_continuation_eq_one`,
  `Papers.arxiv_2608_13899.ae_mem_failureSet_continuation`,
  `Papers.arxiv_2608_13899.ae_not_succeedsAt_continuation`
- `Papers.arxiv_2608_13899.continuationShiftMap`,
  `Papers.arxiv_2608_13899.continuationGaussianLaw`,
  `Papers.arxiv_2608_13899.isProbabilityMeasure_continuationGaussianLaw`,
  `Papers.arxiv_2608_13899.continuationGaussianLaw_intervalAgreement_eq_zero`,
  `Papers.arxiv_2608_13899.section_six_reconciliation`,
  `Papers.arxiv_2608_13899.figure_one_realization`

## Source correspondence

`Hardin_Taylor_for_arxiv.tex` (`arXiv:2608.13899`):

- Section VI (`How well can the Hardin-Taylor predictor predict the future?`, L592–646, L890–927)
  and `[ftnote1]` (L961–965):
  `volume_failureSet_eq_zero`, `measure_failureSet_eq_zero_of_ac`,
  `ae_not_mem_failureSet_of_ac`, `successEvent`, `intervalAgreementEvent`,
  `successEvent_eq_iUnion_rat`, `measure_successEvent_eq_zero_of_rat_null`,
  `measure_successEvent_eq_zero`, `measure_failureSet_continuation_eq_one`,
  `ae_mem_failureSet_continuation`, `section_six_reconciliation`.
- Figure 1 (`fig:two-probability-experiments`, L648–889):
  `continuationShiftMap`, `continuationGaussianLaw`, `figure_one_realization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13899

open MeasureTheory

/-! ### Time-domain nullity for a fixed trajectory -/

section TimeDomain

variable {S : Type*} (r : (ℝ → S) → (ℝ → S) → Prop) [IsWellOrder (ℝ → S) r]

/-- For any fixed trajectory `f : ℝ → S`, the failure set `failureSet r f` has Lebesgue measure
zero in `ℝ`. -/
theorem volume_failureSet_eq_zero (f : ℝ → S) :
    (volume : Measure ℝ) (failureSet r f) = 0 :=
  (failureSet_isWF r f).measure_zero volume

/-- For any fixed trajectory `f : ℝ → S` and any measure `ν` on `ℝ` absolutely continuous with
respect to Lebesgue measure (`ν ≪ volume`), `ν (failureSet r f) = 0`. -/
theorem measure_failureSet_eq_zero_of_ac (f : ℝ → S) {ν : Measure ℝ} (hν : ν ≪ volume) :
    ν (failureSet r f) = 0 :=
  (failureSet_isWF r f).measure_zero_of_absolutelyContinuous hν

/-- Under any probability measure `ν ≪ volume` on `ℝ`, the complement `(failureSet r f)ᶜ` has
probability `1`. -/
theorem measure_compl_failureSet_eq_one_of_ac (f : ℝ → S) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν ≪ volume) :
    ν (failureSet r f)ᶜ = 1 := by
  have hzero : ν (failureSet r f) = 0 := measure_failureSet_eq_zero_of_ac r f hν
  refine le_antisymm ?_ ?_
  · calc
      ν (failureSet r f)ᶜ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  · calc
      (1 : ENNReal) = ν Set.univ := measure_univ.symm
      _ ≤ ν (failureSet r f ∪ (failureSet r f)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ ν (failureSet r f) + ν (failureSet r f)ᶜ := measure_union_le _ _
      _ = ν (failureSet r f)ᶜ := by rw [hzero, zero_add]

/-- Under any measure `ν ≪ volume` on `ℝ`, almost every time `t` lies outside `failureSet r f`.
-/
theorem ae_not_mem_failureSet_of_ac (f : ℝ → S) {ν : Measure ℝ} (hν : ν ≪ volume) :
    ∀ᵐ t ∂ν, t ∉ failureSet r f := by
  rw [ae_iff]
  simp only [not_not]
  exact measure_failureSet_eq_zero_of_ac r f hν

/-- Equivalently, under any measure `ν ≪ volume` on `ℝ`, the predictor succeeds at `ν`-almost
every time `t`. -/
theorem ae_succeedsAt_of_ac (f : ℝ → S) {ν : Measure ℝ} (hν : ν ≪ volume) :
    ∀ᵐ t ∂ν, SucceedsAt r f t := by
  filter_upwards [ae_not_mem_failureSet_of_ac r f hν] with t ht
  exact (succeedsAt_iff_not_mem_failureSet r).mpr ht

end TimeDomain

/-! ### Continuation-space success event and rational-union reduction -/

section ContinuationSpace

variable {S : Type*} (r : (ℝ → S) → (ℝ → S) → Prop) [IsWellOrder (ℝ → S) r]

/-- The prospective success event `A_h ⊆ continuationClass h` consisting of continuations
`f ∈ continuationClass h` agreeing with `q_h = selector r h` on some right-interval
`[t₀, t₀ + ε)`. -/
def successEvent {t₀ : ℝ} (h : Set.Iio t₀ → S) : Set (continuationClass h) :=
  {f | ∃ ε > 0, Set.EqOn f.1 (selector r h) (Set.Ico t₀ (t₀ + ε))}

/-- Unfolding identity for `successEvent`. -/
theorem successEvent_def {t₀ : ℝ} (h : Set.Iio t₀ → S) :
    successEvent r h = {f | ∃ ε > 0, Set.EqOn f.1 (selector r h) (Set.Ico t₀ (t₀ + ε))} := by
  rfl

/-- Membership characterization for `successEvent`. -/
@[simp]
theorem mem_successEvent_iff {t₀ : ℝ} {h : Set.Iio t₀ → S} {f : continuationClass h} :
    f ∈ successEvent r h ↔ ∃ ε > 0, Set.EqOn f.1 (selector r h) (Set.Ico t₀ (t₀ + ε)) := by
  rfl

/-- The event in `continuationClass h` of agreeing with `q_h = selector r h` on `[t₀, t₀ + ε)`.
-/
def intervalAgreementEvent {t₀ : ℝ} (h : Set.Iio t₀ → S) (ε : ℝ) :
    Set (continuationClass h) :=
  {f | Set.EqOn f.1 (selector r h) (Set.Ico t₀ (t₀ + ε))}

/-- Unfolding identity for `intervalAgreementEvent`. -/
theorem intervalAgreementEvent_def {t₀ : ℝ} (h : Set.Iio t₀ → S) (ε : ℝ) :
    intervalAgreementEvent r h ε = {f | Set.EqOn f.1 (selector r h) (Set.Ico t₀ (t₀ + ε))} := by
  rfl

/-- Membership characterization for `intervalAgreementEvent`. -/
@[simp]
theorem mem_intervalAgreementEvent_iff {t₀ : ℝ} {h : Set.Iio t₀ → S} {ε : ℝ}
    {f : continuationClass h} :
    f ∈ intervalAgreementEvent r h ε ↔ Set.EqOn f.1 (selector r h) (Set.Ico t₀ (t₀ + ε)) := by
  rfl

/-- A continuation `f ∈ continuationClass h` belongs to `successEvent r h` if and only if the
predictor succeeds on `f.1` at time `t₀`. -/
theorem mem_successEvent_iff_succeedsAt {t₀ : ℝ} {h : Set.Iio t₀ → S} {f : continuationClass h} :
    f ∈ successEvent r h ↔ SucceedsAt r f.1 t₀ := by
  have hpred : predictor r f.1 t₀ = selector r h := by
    rw [predictor_def, mem_continuationClass_iff.mp f.2]
  rw [mem_successEvent_iff, succeedsAt_iff, hpred]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ Set.eqOn_comm

/-- A continuation `f ∈ continuationClass h` belongs to `successEvent r h` if and only if
`t₀ ∉ failureSet r f.1`. -/
theorem mem_successEvent_iff_not_mem_failureSet {t₀ : ℝ} {h : Set.Iio t₀ → S}
    {f : continuationClass h} :
    f ∈ successEvent r h ↔ t₀ ∉ failureSet r f.1 :=
  (mem_successEvent_iff_succeedsAt r).trans (succeedsAt_iff_not_mem_failureSet r)

/-- Exact set equality `successEvent r h = {f : continuationClass h | t₀ ∉ failureSet r f.1}`. -/
theorem successEvent_eq_setOf_not_mem_failureSet {t₀ : ℝ} (h : Set.Iio t₀ → S) :
    successEvent r h = {f : continuationClass h | t₀ ∉ failureSet r f.1} := by
  ext f
  exact mem_successEvent_iff_not_mem_failureSet r

/-- Complement of `successEvent r h` equals `{f : continuationClass h | t₀ ∈ failureSet r f.1}`.
-/
theorem compl_successEvent_eq_setOf_mem_failureSet {t₀ : ℝ} (h : Set.Iio t₀ → S) :
    (successEvent r h)ᶜ = {f : continuationClass h | t₀ ∈ failureSet r f.1} := by
  ext f
  simp only [Set.mem_compl_iff, mem_successEvent_iff_not_mem_failureSet r, not_not,
    Set.mem_ofPred_eq]

/-- **Countable rational union decomposition (`[ftnote1]`)**: `successEvent r h` is the countable
union of `intervalAgreementEvent r h (q : ℝ)` over positive rationals `q > 0`. -/
theorem successEvent_eq_iUnion_rat {t₀ : ℝ} (h : Set.Iio t₀ → S) :
    successEvent r h = ⋃ q : {q : ℚ // 0 < q}, intervalAgreementEvent r h (q : ℝ) := by
  ext f
  simp only [mem_successEvent_iff, Set.mem_iUnion, mem_intervalAgreementEvent_iff, Subtype.exists]
  constructor
  · rintro ⟨ε, hε, hEq⟩
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
    have hq0' : 0 < q := by exact_mod_cast hq0
    refine ⟨q, hq0', hEq.mono fun s hs ↦ ?_⟩
    exact ⟨hs.1, by linarith [hs.2]⟩
  · rintro ⟨q, hq, hEq⟩
    exact ⟨(q : ℝ), by exact_mod_cast hq, hEq⟩

/-- **`[ftnote1]`**: if `μ` assigns measure `0` to `intervalAgreementEvent r h (q : ℝ)` for every
positive rational `q > 0`, then `μ (successEvent r h) = 0`. -/
theorem measure_successEvent_eq_zero_of_rat_null {t₀ : ℝ} {h : Set.Iio t₀ → S}
    [MeasurableSpace (continuationClass h)] (μ : Measure (continuationClass h))
    (hnull : ∀ q : ℚ, 0 < q → μ (intervalAgreementEvent r h (q : ℝ)) = 0) :
    μ (successEvent r h) = 0 := by
  rw [successEvent_eq_iUnion_rat r h]
  exact measure_iUnion_null fun q ↦ hnull q.1 q.2

/-- **Prospective failure under interval-agreement null priors (Section VI)**: if `μ` assigns
measure `0` to right-interval agreement with `selector r h` for every `ε > 0`, then
`μ (successEvent r h) = 0`. -/
theorem measure_successEvent_eq_zero {t₀ : ℝ} {h : Set.Iio t₀ → S}
    [MeasurableSpace (continuationClass h)] (μ : Measure (continuationClass h))
    (hnull : ∀ ε > 0, μ (intervalAgreementEvent r h ε) = 0) :
    μ (successEvent r h) = 0 :=
  measure_successEvent_eq_zero_of_rat_null r μ fun q hq ↦ hnull (q : ℝ) (by exact_mod_cast hq)

/-- Under any probability measure `μ` on `continuationClass h` satisfying the `[ftnote1]`
nullity condition, the set of continuations failing at `t₀` has probability `1`. -/
theorem measure_failureSet_continuation_eq_one {t₀ : ℝ} {h : Set.Iio t₀ → S}
    [MeasurableSpace (continuationClass h)] (μ : Measure (continuationClass h))
    [IsProbabilityMeasure μ]
    (hnull : ∀ q : ℚ, 0 < q → μ (intervalAgreementEvent r h (q : ℝ)) = 0) :
    μ {f : continuationClass h | t₀ ∈ failureSet r f.1} = 1 := by
  have hzero : μ (successEvent r h) = 0 := measure_successEvent_eq_zero_of_rat_null r μ hnull
  rw [← compl_successEvent_eq_setOf_mem_failureSet r h]
  refine le_antisymm ?_ ?_
  · calc
      μ (successEvent r h)ᶜ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  · calc
      (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ ≤ μ (successEvent r h ∪ (successEvent r h)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ (successEvent r h) + μ (successEvent r h)ᶜ := measure_union_le _ _
      _ = μ (successEvent r h)ᶜ := by rw [hzero, zero_add]

/-- Under any prior `μ` on `continuationClass h` satisfying the `[ftnote1]` nullity condition,
`μ`-almost every continuation `g ∈ continuationClass h` fails at `t₀`. -/
theorem ae_mem_failureSet_continuation {t₀ : ℝ} {h : Set.Iio t₀ → S}
    [MeasurableSpace (continuationClass h)] (μ : Measure (continuationClass h))
    (hnull : ∀ q : ℚ, 0 < q → μ (intervalAgreementEvent r h (q : ℝ)) = 0) :
    ∀ᵐ f ∂μ, t₀ ∈ failureSet r f.1 := by
  rw [ae_iff]
  have hset : {f : continuationClass h | ¬ t₀ ∈ failureSet r f.1} = successEvent r h := by
    exact (successEvent_eq_setOf_not_mem_failureSet r h).symm
  rw [hset]
  exact measure_successEvent_eq_zero_of_rat_null r μ hnull

/-- Equivalently, `μ`-almost every continuation `g ∈ continuationClass h` fails `SucceedsAt` at
time `t₀`. -/
theorem ae_not_succeedsAt_continuation {t₀ : ℝ} {h : Set.Iio t₀ → S}
    [MeasurableSpace (continuationClass h)] (μ : Measure (continuationClass h))
    (hnull : ∀ q : ℚ, 0 < q → μ (intervalAgreementEvent r h (q : ℝ)) = 0) :
    ∀ᵐ f ∂μ, ¬ SucceedsAt r f.1 t₀ := by
  filter_upwards [ae_mem_failureSet_continuation r μ hnull] with f hf
  exact fun hs ↦ (succeedsAt_iff_not_mem_failureSet r).mp hs hf

end ContinuationSpace

/-! ### Concrete continuation law and Figure 1 reconciliation -/

section Reconciliation

/-- The vertical shift family `y ↦ (t ↦ selector r h t + 1_{[t₀, ∞)}(t) · y)` mapping `ℝ` into
`continuationClass h`: for `t < t₀` it reproduces `h`, at `y = 0` it equals `selector r h`, and
for `t ≥ t₀` it translates `selector r h` by `y`. -/
noncomputable def continuationShiftMap (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop) [IsWellOrder (ℝ → ℝ) r]
    {t₀ : ℝ} (h : Set.Iio t₀ → ℝ) (y : ℝ) : continuationClass h :=
  ⟨fun t ↦ selector r h t + (Set.Ici t₀).indicator (fun _ ↦ y) t, by
    rw [mem_continuationClass_iff_forall]
    intro s hs
    rw [Set.indicator_of_notMem (Set.notMem_Ici.mpr hs), add_zero]
    exact selector_apply_of_lt r h hs⟩

/-- Unfolding identity for `continuationShiftMap`. -/
theorem continuationShiftMap_def (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop) [IsWellOrder (ℝ → ℝ) r]
    {t₀ : ℝ} (h : Set.Iio t₀ → ℝ) (y : ℝ) :
    (continuationShiftMap r h y).1 =
      fun t ↦ selector r h t + (Set.Ici t₀).indicator (fun _ ↦ y) t := by
  rfl

/-- Evaluation of `continuationShiftMap r h y` at times `t ≥ t₀`. -/
@[simp]
theorem continuationShiftMap_apply_of_le (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop) [IsWellOrder (ℝ → ℝ) r]
    {t₀ : ℝ} (h : Set.Iio t₀ → ℝ) (y : ℝ) {t : ℝ} (ht : t₀ ≤ t) :
    (continuationShiftMap r h y).1 t = selector r h t + y := by
  rw [continuationShiftMap_def]
  dsimp only
  rw [Set.indicator_of_mem ht]

/-- Under the standard product measurable structure on `ℝ → ℝ` (and its subtype measurable space on
`continuationClass h`), `continuationShiftMap r h` is measurable. -/
theorem measurable_continuationShiftMap (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop) [IsWellOrder (ℝ → ℝ) r]
    {t₀ : ℝ} (h : Set.Iio t₀ → ℝ) :
    Measurable (continuationShiftMap r h) := by
  refine Measurable.subtype_mk ?_
  rw [measurable_pi_iff]
  intro t
  by_cases ht : t ∈ Set.Ici t₀
  · simp only [Set.indicator_of_mem ht]
    exact measurable_id.const_add _
  · simp only [Set.indicator_of_notMem ht, add_zero]
    exact measurable_const

/-- A concrete non-degenerate probability measure on `continuationClass h`: the pushforward of
the standard normal law `gaussianReal 0 1` under `continuationShiftMap r h`. -/
noncomputable def continuationGaussianLaw (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    [IsWellOrder (ℝ → ℝ) r] {t₀ : ℝ} (h : Set.Iio t₀ → ℝ) :
    Measure (continuationClass h) :=
  Measure.map (continuationShiftMap r h) (ProbabilityTheory.gaussianReal 0 1)

/-- `continuationGaussianLaw r h` is a probability measure on `continuationClass h`. -/
theorem isProbabilityMeasure_continuationGaussianLaw (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    [IsWellOrder (ℝ → ℝ) r] {t₀ : ℝ} (h : Set.Iio t₀ → ℝ) :
    IsProbabilityMeasure (continuationGaussianLaw r h) := by
  rw [continuationGaussianLaw]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_continuationShiftMap r h).aemeasurable).mpr inferInstance

/-- Under `continuationGaussianLaw r h`, agreement with `selector r h` on `[t₀, t₀ + ε)` has
measure zero for every `ε > 0`. -/
theorem continuationGaussianLaw_intervalAgreement_eq_zero (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    [IsWellOrder (ℝ → ℝ) r] {t₀ : ℝ} (h : Set.Iio t₀ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    continuationGaussianLaw r h (intervalAgreementEvent r h ε) = 0 := by
  let S₀ : Set (continuationClass h) := {f | f.1 t₀ = selector r h t₀}
  have hsub : intervalAgreementEvent r h ε ⊆ S₀ := by
    intro f hf
    exact (mem_intervalAgreementEvent_iff r).mp hf ⟨le_rfl, lt_add_of_pos_right t₀ hε⟩
  have hS₀_meas : MeasurableSet S₀ :=
    (measurable_pi_apply t₀ |>.comp measurable_subtype_coe) (measurableSet_singleton _)
  have hpre : continuationShiftMap r h ⁻¹' S₀ = {0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, S₀,
      continuationShiftMap_apply_of_le r h y le_rfl]
    exact add_eq_left
  refine le_antisymm ?_ zero_le
  calc
    continuationGaussianLaw r h (intervalAgreementEvent r h ε)
      ≤ continuationGaussianLaw r h S₀ := measure_mono hsub
    _ = ProbabilityTheory.gaussianReal 0 1 (continuationShiftMap r h ⁻¹' S₀) := by
      rw [continuationGaussianLaw]
      exact Measure.map_apply (measurable_continuationShiftMap r h) hS₀_meas
    _ = ProbabilityTheory.gaussianReal 0 1 {0} := by rw [hpre]
    _ = 0 :=
      (ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero) Real.volume_singleton

/-- Consequently, `continuationGaussianLaw r h` assigns probability `0` to `successEvent r h` and
probability `1` to failure at `t₀`. -/
theorem continuationGaussianLaw_successEvent_eq_zero (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    [IsWellOrder (ℝ → ℝ) r] {t₀ : ℝ} (h : Set.Iio t₀ → ℝ) :
    continuationGaussianLaw r h (successEvent r h) = 0 ∧
      (∀ᵐ g ∂(continuationGaussianLaw r h), t₀ ∈ failureSet r g.1) :=
  ⟨measure_successEvent_eq_zero r (continuationGaussianLaw r h)
      fun _ hε ↦ continuationGaussianLaw_intervalAgreement_eq_zero r h hε,
    ae_mem_failureSet_continuation r (continuationGaussianLaw r h)
      fun _ hq ↦ continuationGaussianLaw_intervalAgreement_eq_zero r h (by exact_mod_cast hq)⟩

/-- **Reconciliation Theorem (Section VI and Figure 1)**: for any well-order `r` on `ℝ → ℝ`, any
completed trajectory `f : ℝ → ℝ` succeeding at `t₀` (`t₀ ∉ failureSet r f`), any probability law
`ν ≪ volume` on `ℝ`, and any probability law `μ_h` on `continuationClass (pastHistory f t₀)`
satisfying the `[ftnote1]` interval-agreement null condition:
- sampling a time `t` from `ν` with `f` fixed almost surely succeeds (`ν (failureSet r f) = 0`,
  `∀ᵐ t ∂ν, t ∉ failureSet r f`);
- sampling a continuation `g ∈ continuationClass (pastHistory f t₀)` from `μ_h` almost surely
  fails at `t₀` (`μ_h (successEvent r (pastHistory f t₀)) = 0`,
  `μ_h {g | t₀ ∈ failureSet r g.1} = 1`, `∀ᵐ g ∂μ_h, t₀ ∈ failureSet r g.1`). -/
theorem section_six_reconciliation (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop) [IsWellOrder (ℝ → ℝ) r]
    (f : ℝ → ℝ) (t₀ : ℝ) (ht₀ : t₀ ∉ failureSet r f)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν ≪ volume)
    [MeasurableSpace (continuationClass (pastHistory f t₀))]
    (μ_h : Measure (continuationClass (pastHistory f t₀))) [IsProbabilityMeasure μ_h]
    (hnull : ∀ q : ℚ, 0 < q →
      μ_h (intervalAgreementEvent r (pastHistory f t₀) (q : ℝ)) = 0) :
    (t₀ ∉ failureSet r f ∧
      ν (failureSet r f) = 0 ∧
      ν (failureSet r f)ᶜ = 1 ∧
      ∀ᵐ t ∂ν, t ∉ failureSet r f) ∧
    (μ_h (successEvent r (pastHistory f t₀)) = 0 ∧
      μ_h {g : continuationClass (pastHistory f t₀) | t₀ ∈ failureSet r g.1} = 1 ∧
      ∀ᵐ g ∂μ_h, t₀ ∈ failureSet r g.1) :=
  ⟨⟨ht₀, measure_failureSet_eq_zero_of_ac r f hν, measure_compl_failureSet_eq_one_of_ac r f hν,
      ae_not_mem_failureSet_of_ac r f hν⟩,
    ⟨measure_successEvent_eq_zero_of_rat_null r μ_h hnull,
      measure_failureSet_continuation_eq_one r μ_h hnull,
      ae_mem_failureSet_continuation r μ_h hnull⟩⟩

/-- **Joint non-vacuity and Figure 1 instantiation**: for every well-order `r` on `ℝ → ℝ`,
time `t₀ : ℝ`, and observed past `h : Set.Iio t₀ → ℝ`, the trajectory `f := selector r h`,
time law `ν := gaussianReal t₀ 1`, and continuation law `μ_h := continuationGaussianLaw r h`
simultaneously satisfy every hypothesis and conclusion of `section_six_reconciliation`. -/
theorem figure_one_realization (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop) [IsWellOrder (ℝ → ℝ) r]
    (t₀ : ℝ) (h : Set.Iio t₀ → ℝ) :
    let f : ℝ → ℝ := selector r h
    let ν : Measure ℝ := ProbabilityTheory.gaussianReal t₀ 1
    let μ_h : Measure (continuationClass (pastHistory f t₀)) :=
      continuationGaussianLaw r (pastHistory f t₀)
    IsProbabilityMeasure μ_h ∧
    (t₀ ∉ failureSet r f ∧
      ν (failureSet r f) = 0 ∧
      ν (failureSet r f)ᶜ = 1 ∧
      ∀ᵐ t ∂ν, t ∉ failureSet r f) ∧
    (μ_h (successEvent r (pastHistory f t₀)) = 0 ∧
      μ_h {g : continuationClass (pastHistory f t₀) | t₀ ∈ failureSet r g.1} = 1 ∧
      ∀ᵐ g ∂μ_h, t₀ ∈ failureSet r g.1) := by
  intro f ν μ_h
  have ht₀ : t₀ ∉ failureSet r f := by
    intro hfail
    obtain ⟨u, _, hne⟩ := ((mem_failureSet_iff r).mp hfail) 1 one_pos
    exact hne (congrFun (predictor_idem_of_le r le_rfl h) u)
  have hν : ν ≪ volume := ProbabilityTheory.gaussianReal_absolutelyContinuous t₀ one_ne_zero
  have hprob : IsProbabilityMeasure μ_h :=
    isProbabilityMeasure_continuationGaussianLaw r (pastHistory f t₀)
  exact ⟨hprob, section_six_reconciliation r f t₀ ht₀ ν hν μ_h
    fun q hq ↦ continuationGaussianLaw_intervalAgreement_eq_zero r (pastHistory f t₀)
      (by exact_mod_cast hq)⟩

end Reconciliation

end Papers.arxiv_2608_13899
