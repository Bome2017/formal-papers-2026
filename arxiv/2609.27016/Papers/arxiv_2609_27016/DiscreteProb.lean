module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soheyl Khalilpourazari, Hossein Hashemi
   Doulabi, "Stochastic Appointment Scheduling with Patient-and-Time-Dependent Probability
   Distributions", arXiv:2609.27016, https://arxiv.org/abs/2609.27016. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Scheduling.SequentialSlot
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Independence.Integration

/-!
# Discrete Time-Grid Probability and Independence Helpers

Provides the time-grid embedding `gridTime θ k = θ * k` and discrete-grid probability and
expectation lemmas (law of total probability, integrability, and law of total expectation under
`ProbabilityTheory.IndepFun`) used in the validity proofs of Model (M1) and its Section 3.2–3.3
extensions in Khalilpourazari and Hashemi Doulabi (`arXiv:2609.27016`).

## Main declarations

- `gridTime`, `gridTime_eq_slotTime`, `gridTime_injective`, `gridTime_le_iff`,
  `gridTime_lt_iff`, `gridTime_nonneg`.
- `integrable_finset_sum_fun`, `integral_finset_sum_fun`,
  `measureReal_sum_eq_one_of_ae_grid`, `measureReal_law_of_total_prob_indep`,
  `integrable_comp_of_ae_grid`, `integral_eq_sum_of_ae_grid`,
  `integrable_indep_of_ae_grid`, `integral_indep_of_ae_grid`.

## Source correspondence

Supporting probability lemmas for Appendix Section 1 (`Proof of Theorem 1`,
`POMS_Template_V1.tex`, lines 1393–1444) and Sections 3.2–3.3 (`lines 328–375`) of
`arXiv:2609.27016`.
-/

public section

namespace Papers.arxiv_2609_27016

open MeasureTheory ProbabilityTheory

/-! ### Discrete Time Grid Map -/

section GridTime

/-- Real time `θ * k` corresponding to discrete grid tick `k : ℕ` with unit step `θ : ℝ`. -/
def gridTime (θ : ℝ) (k : ℕ) : ℝ := θ * (k : ℝ)

lemma gridTime_def (θ : ℝ) (k : ℕ) : gridTime θ k = θ * (k : ℝ) := by rfl

@[simp] lemma gridTime_zero (θ : ℝ) : gridTime θ 0 = 0 := by
  simp [gridTime]

/-- `gridTime θ (x p)` coincides with `Scheduling.slotTime θ x p`. -/
theorem gridTime_eq_slotTime {n : ℕ} (θ : ℝ) (x : Fin n → ℕ) (p : Fin n) :
    gridTime θ (x p) = Scheduling.slotTime θ x p := by
  rw [gridTime_def, Scheduling.slotTime_apply]

/-- For `0 < θ`, the grid map `k ↦ gridTime θ k` is injective. -/
theorem gridTime_injective {θ : ℝ} (hθ : 0 < θ) : Function.Injective (gridTime θ) := by
  intro a b hab
  have h1 : (a : ℝ) = (b : ℝ) := mul_left_cancel₀ hθ.ne' hab
  exact Nat.cast_injective h1

/-- For `0 < θ`, `gridTime θ a ≤ gridTime θ b` iff `a ≤ b`. -/
theorem gridTime_le_iff {θ : ℝ} (hθ : 0 < θ) {a b : ℕ} :
    gridTime θ a ≤ gridTime θ b ↔ a ≤ b := by
  rw [gridTime_def, gridTime_def, mul_le_mul_iff_right₀ hθ, Nat.cast_le]

/-- For `0 < θ`, `gridTime θ a < gridTime θ b` iff `a < b`. -/
theorem gridTime_lt_iff {θ : ℝ} (hθ : 0 < θ) {a b : ℕ} :
    gridTime θ a < gridTime θ b ↔ a < b := by
  rw [gridTime_def, gridTime_def, mul_lt_mul_iff_right₀ hθ, Nat.cast_lt]

/-- `gridTime θ k` is nonnegative when `0 ≤ θ`. -/
theorem gridTime_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) : 0 ≤ gridTime θ k :=
  mul_nonneg hθ (Nat.cast_nonneg k)

end GridTime

/-! ### Discrete Probability and Independence Lemmas -/

section DiscreteProbability

/-- Pointwise finite sum of integrable real-valued functions is integrable. -/
theorem integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

/-- Integral of a pointwise finite sum of integrable real-valued functions equals the sum of
integrals. -/
theorem integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω
      exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measureReal_inter_preimage_eq_mul_of_indepFun
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {μ : Measure Ω}
    {X : Ω → ℝ} {Y : Ω → β} (hXY : IndepFun X Y μ)
    {s : Set ℝ} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ.real (X ⁻¹' s ∩ Y ⁻¹' t) = μ.real (X ⁻¹' s) * μ.real (Y ⁻¹' t) := by
  have h := (indepFun_iff_measure_inter_preimage_eq_mul.mp hXY) s t hs ht
  simp only [Measure.real, h, ENNReal.toReal_mul]

private lemma pairwiseDisjoint_grid_fibers {Ω : Type*} {θ : ℝ} (hθ : 0 < θ) (S : Finset ℕ)
    (X : Ω → ℝ) :
    Set.PairwiseDisjoint (↑S : Set ℕ) (fun k ↦ {ω | X ω = gridTime θ k}) := by
  intro a _ b _ hab
  rw [Function.onFun, Set.disjoint_left]
  intro ω ha hb
  exact hab (gridTime_injective hθ (ha.symm.trans hb))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- If `X` almost surely takes values in `{gridTime θ k | k ∈ S}` with `0 < θ`, then the
probabilities of the fibers `{X = gridTime θ k}` sum to `1`. -/
theorem measureReal_sum_eq_one_of_ae_grid
    {θ : ℝ} (hθ : 0 < θ) {S : Finset ℕ} {X : Ω → ℝ} (hX : Measurable X)
    (h_ae : ∀ᵐ ω ∂μ, ∃ k ∈ S, X ω = gridTime θ k) :
    ∑ k ∈ S, μ.real {ω | X ω = gridTime θ k} = 1 := by
  have h_disj := pairwiseDisjoint_grid_fibers hθ S X
  have h_meas : ∀ k ∈ S, MeasurableSet {ω | X ω = gridTime θ k} :=
    fun k _ ↦ hX (measurableSet_singleton (gridTime θ k))
  rw [← measureReal_biUnion_finset h_disj h_meas]
  have h_ae_eq : (⋃ k ∈ S, {ω : Ω | X ω = gridTime θ k}) =ᵐ[μ] Set.univ := by
    filter_upwards [h_ae] with ω hω
    simpa [Set.mem_iUnion] using hω
  rw [Measure.real, measure_congr h_ae_eq, measure_univ, ENNReal.toReal_one]

/-- Any function `g ∘ X` of a measurable random variable `X` supported almost surely on the finite
grid `{gridTime θ k | k ∈ S}` is integrable. -/
theorem integrable_comp_of_ae_grid
    {θ : ℝ} (hθ : 0 < θ) {S : Finset ℕ} {X : Ω → ℝ} (hX : Measurable X)
    (h_ae : ∀ᵐ ω ∂μ, ∃ k ∈ S, X ω = gridTime θ k) (g : ℝ → ℝ) :
    Integrable (fun ω ↦ g (X ω)) μ := by
  let term : ℕ → Ω → ℝ := fun k ↦
    (X ⁻¹' {gridTime θ k}).indicator (fun _ ↦ g (gridTime θ k))
  have h_int : ∀ k ∈ S, Integrable (term k) μ := fun k _ ↦
    (integrable_const _).indicator (hX (measurableSet_singleton _))
  have h_sum_int : Integrable (fun ω ↦ ∑ k ∈ S, term k ω) μ :=
    integrable_finset_sum_fun S h_int
  refine h_sum_int.congr ?_
  filter_upwards [h_ae] with ω ⟨k, hk, hXk⟩
  rw [Finset.sum_eq_single k]
  · simp [term, hXk]
  · intro j _ hjk
    have hne : X ω ≠ gridTime θ j := by
      rw [hXk]
      exact fun heq ↦ hjk (gridTime_injective hθ heq.symm)
    simp [term, hne]
  · intro hkn
    exact absurd hk hkn

/-- Expectation of `g (X ω)` when `X` almost surely takes values in `{gridTime θ k | k ∈ S}`. -/
theorem integral_eq_sum_of_ae_grid
    {θ : ℝ} (hθ : 0 < θ) {S : Finset ℕ} {X : Ω → ℝ} (hX : Measurable X)
    (h_ae : ∀ᵐ ω ∂μ, ∃ k ∈ S, X ω = gridTime θ k) (g : ℝ → ℝ) :
    ∫ ω, g (X ω) ∂μ = ∑ k ∈ S, μ.real {ω | X ω = gridTime θ k} * g (gridTime θ k) := by
  let term : ℕ → Ω → ℝ := fun k ↦
    (X ⁻¹' {gridTime θ k}).indicator (fun _ ↦ g (gridTime θ k))
  have h_int : ∀ k ∈ S, Integrable (term k) μ := fun k _ ↦
    (integrable_const _).indicator (hX (measurableSet_singleton _))
  have h_ae_eq : (fun ω ↦ g (X ω)) =ᵐ[μ] fun ω ↦ ∑ k ∈ S, term k ω := by
    filter_upwards [h_ae] with ω ⟨k, hk, hXk⟩
    rw [Finset.sum_eq_single k]
    · simp [term, hXk]
    · intro j _ hjk
      have hne : X ω ≠ gridTime θ j := by
        rw [hXk]
        exact fun heq ↦ hjk (gridTime_injective hθ heq.symm)
      simp [term, hne]
    · intro hkn
      exact absurd hk hkn
  rw [integral_congr_ae h_ae_eq, integral_finset_sum_fun S h_int]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_indicator_const _ (hX (measurableSet_singleton _)), smul_eq_mul]
  rfl

/-- Integrability of `g (X ω) (Y ω)` when `X` is supported almost surely on `{gridTime θ k | k ∈ S}`
and each fiber `ω ↦ g (gridTime θ k) (Y ω)` with positive probability is integrable. -/
theorem integrable_indep_of_ae_grid
    {β : Type*} {θ : ℝ} (hθ : 0 < θ) {S : Finset ℕ}
    {X : Ω → ℝ} {Y : Ω → β} (hX : Measurable X)
    (h_ae : ∀ᵐ ω ∂μ, ∃ k ∈ S, X ω = gridTime θ k)
    {g : ℝ → β → ℝ}
    (hg_int : ∀ k ∈ S, μ.real {ω | X ω = gridTime θ k} ≠ 0 →
      Integrable (fun ω ↦ g (gridTime θ k) (Y ω)) μ) :
    Integrable (fun ω ↦ g (X ω) (Y ω)) μ := by
  let A : ℕ → Set Ω := fun k ↦ X ⁻¹' {gridTime θ k}
  let term : ℕ → Ω → ℝ := fun k ↦ (A k).indicator (fun ω ↦ g (gridTime θ k) (Y ω))
  have h_int : ∀ k ∈ S, Integrable (term k) μ := by
    intro k hk
    by_cases h0 : μ.real (A k) = 0
    · have hμ0 : μ (A k) = 0 := (measureReal_eq_zero_iff (measure_ne_top μ (A k))).mp h0
      have hzero : term k =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        have hcomp : ∀ᵐ ω ∂μ, ω ∉ A k := by
          rw [ae_iff]
          simpa using hμ0
        filter_upwards [hcomp] with ω hω
        exact Set.indicator_of_notMem hω _
      exact (integrable_zero Ω ℝ μ).congr hzero.symm
    · exact (hg_int k hk h0).indicator (hX (measurableSet_singleton _))
  have h_sum_int : Integrable (fun ω ↦ ∑ k ∈ S, term k ω) μ :=
    integrable_finset_sum_fun S h_int
  refine h_sum_int.congr ?_
  filter_upwards [h_ae] with ω ⟨k, hk, hXk⟩
  rw [Finset.sum_eq_single k]
  · simp [term, A, hXk]
  · intro j _ hjk
    have hne : X ω ≠ gridTime θ j := by
      rw [hXk]
      exact fun heq ↦ hjk (gridTime_injective hθ heq.symm)
    simp [term, A, hne]
  · intro hkn
    exact absurd hk hkn

/-- Law of total probability for an event depending on two independent random variables `X` and
`Y`, where `X` almost surely takes values in `{gridTime θ k | k ∈ S}`. -/
theorem measureReal_law_of_total_prob_indep
    {β : Type*} [MeasurableSpace β] {θ : ℝ} (hθ : 0 < θ) {S : Finset ℕ}
    {X : Ω → ℝ} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y μ)
    (h_ae : ∀ᵐ ω ∂μ, ∃ k ∈ S, X ω = gridTime θ k)
    {E : ℝ → β → Prop} (hE : ∀ k ∈ S, MeasurableSet {b : β | E (gridTime θ k) b}) :
    μ.real {ω | E (X ω) (Y ω)} =
      ∑ k ∈ S, μ.real {ω | X ω = gridTime θ k} * μ.real {ω | E (gridTime θ k) (Y ω)} := by
  let A : ℕ → Set Ω := fun k ↦ X ⁻¹' {gridTime θ k}
  let B : ℕ → Set Ω := fun k ↦ Y ⁻¹' {b : β | E (gridTime θ k) b}
  have h_ae_eq : {ω | E (X ω) (Y ω)} =ᵐ[μ] ⋃ k ∈ S, (A k ∩ B k) := by
    filter_upwards [h_ae] with ω ⟨k, hk, hXk⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, A, B, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro hEω
      exact ⟨k, hk, hXk, hXk ▸ hEω⟩
    · rintro ⟨j, _, hXj, hEj⟩
      exact hXj.symm ▸ hEj
  have h_disj : Set.PairwiseDisjoint (↑S : Set ℕ) (fun k ↦ A k ∩ B k) := by
    intro a ha b hb hab
    exact (pairwiseDisjoint_grid_fibers hθ S X ha hb hab).mono
      Set.inter_subset_left Set.inter_subset_left
  have h_meas : ∀ k ∈ S, MeasurableSet (A k ∩ B k) := fun k hk ↦
    (hX (measurableSet_singleton _)).inter (hY (hE k hk))
  rw [Measure.real, measure_congr h_ae_eq, ← Measure.real,
    measureReal_biUnion_finset h_disj h_meas]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact measureReal_inter_preimage_eq_mul_of_indepFun hXY (measurableSet_singleton _) (hE k hk)

/-- Law of total expectation for `g (X ω) (Y ω)` when `X` and `Y` are independent and `X` is
almost surely supported on `{gridTime θ k | k ∈ S}`. -/
theorem integral_indep_of_ae_grid
    {β : Type*} [MeasurableSpace β] {θ : ℝ} (hθ : 0 < θ) {S : Finset ℕ}
    {X : Ω → ℝ} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y μ)
    (h_ae : ∀ᵐ ω ∂μ, ∃ k ∈ S, X ω = gridTime θ k)
    {g : ℝ → β → ℝ} (hg_meas : ∀ k ∈ S, Measurable (g (gridTime θ k)))
    (hg_int : ∀ k ∈ S, μ.real {ω | X ω = gridTime θ k} ≠ 0 →
      Integrable (fun ω ↦ g (gridTime θ k) (Y ω)) μ) :
    ∫ ω, g (X ω) (Y ω) ∂μ =
      ∑ k ∈ S, μ.real {ω | X ω = gridTime θ k} * ∫ ω, g (gridTime θ k) (Y ω) ∂μ := by
  let A : ℕ → Set Ω := fun k ↦ X ⁻¹' {gridTime θ k}
  let term : ℕ → Ω → ℝ := fun k ↦ (A k).indicator (fun ω ↦ g (gridTime θ k) (Y ω))
  have h_int : ∀ k ∈ S, Integrable (term k) μ := by
    intro k hk
    by_cases h0 : μ.real (A k) = 0
    · have hμ0 : μ (A k) = 0 := (measureReal_eq_zero_iff (measure_ne_top μ (A k))).mp h0
      have hzero : term k =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        have hcomp : ∀ᵐ ω ∂μ, ω ∉ A k := by
          rw [ae_iff]
          simpa using hμ0
        filter_upwards [hcomp] with ω hω
        exact Set.indicator_of_notMem hω _
      exact (integrable_zero Ω ℝ μ).congr hzero.symm
    · exact (hg_int k hk h0).indicator (hX (measurableSet_singleton _))
  have h_ae_eq : (fun ω ↦ g (X ω) (Y ω)) =ᵐ[μ] fun ω ↦ ∑ k ∈ S, term k ω := by
    filter_upwards [h_ae] with ω ⟨k, hk, hXk⟩
    rw [Finset.sum_eq_single k]
    · simp [term, A, hXk]
    · intro j _ hjk
      have hne : X ω ≠ gridTime θ j := by
        rw [hXk]
        exact fun heq ↦ hjk (gridTime_injective hθ heq.symm)
      simp [term, A, hne]
    · intro hkn
      exact absurd hk hkn
  rw [integral_congr_ae h_ae_eq, integral_finset_sum_fun S h_int]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  by_cases h0 : μ.real (A k) = 0
  · have hμ0 : μ (A k) = 0 := (measureReal_eq_zero_iff (measure_ne_top μ (A k))).mp h0
    have hzero : term k =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      have hcomp : ∀ᵐ ω ∂μ, ω ∉ A k := by
        rw [ae_iff]
        simpa using hμ0
      filter_upwards [hcomp] with ω hω
      exact Set.indicator_of_notMem hω _
    rw [integral_congr_ae hzero, integral_zero]
    change (0 : ℝ) = μ.real (A k) * _
    rw [h0, zero_mul]
  · let ind : ℝ → ℝ := Set.indicator {gridTime θ k} (fun _ ↦ (1 : ℝ))
    have hind_meas : Measurable ind := measurable_const.indicator (measurableSet_singleton _)
    have hindep : IndepFun (ind ∘ X) (g (gridTime θ k) ∘ Y) μ :=
      hXY.comp hind_meas (hg_meas k hk)
    have h_ind_eq : (ind ∘ X) = (A k).indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω
      by_cases hω : ω ∈ A k
      · have hx : X ω ∈ ({gridTime θ k} : Set ℝ) := hω
        change Set.indicator {gridTime θ k} (fun _ ↦ (1 : ℝ)) (X ω) =
          (A k).indicator (fun _ ↦ (1 : ℝ)) ω
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hω]
      · have hx : X ω ∉ ({gridTime θ k} : Set ℝ) := hω
        change Set.indicator {gridTime θ k} (fun _ ↦ (1 : ℝ)) (X ω) =
          (A k).indicator (fun _ ↦ (1 : ℝ)) ω
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hω]
    have h_eq_mul : term k = fun ω ↦ (ind ∘ X) ω * (g (gridTime θ k) ∘ Y) ω := by
      funext ω
      rw [h_ind_eq]
      by_cases hω : ω ∈ A k
      · change (A k).indicator (fun ω ↦ g (gridTime θ k) (Y ω)) ω =
          (A k).indicator (fun _ ↦ (1 : ℝ)) ω * g (gridTime θ k) (Y ω)
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, one_mul]
      · change (A k).indicator (fun ω ↦ g (gridTime θ k) (Y ω)) ω =
          (A k).indicator (fun _ ↦ (1 : ℝ)) ω * g (gridTime θ k) (Y ω)
        rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
    rw [h_eq_mul, hindep.integral_fun_mul_eq_mul_integral
      (hind_meas.comp hX).aestronglyMeasurable
      ((hg_meas k hk).comp hY).aestronglyMeasurable,
      h_ind_eq, integral_indicator_const (1 : ℝ) (hX (measurableSet_singleton _)),
      smul_eq_mul, mul_one]
    rfl

end DiscreteProbability

end Papers.arxiv_2609_27016
