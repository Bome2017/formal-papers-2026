module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ali Khan, Arthur Paul Pedersen, Maxwell
   B. Stinchcombe, "Almost-Uniform Bayesian Convergence to the Truth Is Not Characterized by
   Countable Additivity on Conditional Hitting Times", arXiv:2609.20683,
   https://arxiv.org/abs/2609.20683. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20683.Necessity
public import Papers.arxiv_2609_20683.Ultrafilter
public import Papers.arxiv_2609_20683.Construction

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Main Counterexample: Approximation and CHT Hold While Almost-Uniform Convergence Fails

Formalizes the main counterexample on Cantor space `ℕ → Bool` under standard Lean axioms:
the assembled finitely additive probability function `counterexampleP α` and its countably
additive companion `counterexampleR α`, the clopen approximation property, countable additivity on
conditional hitting times (CHT), the no-atoms obstruction to CHT (with its fair-coin family and
Borel-ultrafilter pullback), the failure of almost-uniform convergence on `witnessEvent`, the
almost-sure convergence forced by CHT within the mixed-charge family, and the resulting refutation
of the characterization of almost-uniform convergence by approximation and CHT.

## Main declarations

- `counterexampleCA`, `counterexampleU`, `counterexampleP`, `counterexampleR`, `witnessEvent`,
  `isMerelyFinitelyAdditive_counterexampleP`, `counterexampleP_eq_companion_of_isClopen`,
  `hasPositiveCylinders_counterexampleP`, `counterexampleP_basic_properties`:
  assembled counterexample probability charge, companion measure, and witness event.
- `hasApproximation_mixedCharge_caComponent`, `hasApproximation_counterexampleP`:
  the clopen approximation property.
- `tendsto_posterior_zeroCylinder_mixedCharge_caComponent`, `hasCHT_counterexampleP`:
  limit-path posteriors and CHT for `counterexampleP α`.
- `firstHitTime_witnessEvent_of_no_atoms`, `tendsto_partialHitUnion_witnessEvent_of_no_atoms`,
  `not_hasCHT_of_no_atoms`, `fairCoinMixture`, `hasPositiveCylinders_fairCoinMixture`,
  `not_hasCHT_fairCoinMixture`, `fairCoinMixture_distinguishedSet`, `injective_fairCoinMixture`,
  `not_countable_fairCoinMixture`, `IsNonprincipalBorelUltrafilter`, `borelUltrafilterPullback`,
  `isFree_borelUltrafilterPullback`, `ultrafilterCharge_borelUltrafilterPullback_eq_indicator`,
  `fairCoinMixture_borelUltrafilterPullback`:
  the no-atoms failure of CHT, the uncountable fair-coin family, and Borel-ultrafilter pullback.
- `posterior_counterexampleP_witnessEvent`,
  `not_convergesAlmostUniformlyFor_counterexampleP_witnessEvent`,
  `not_convergesAlmostUniformly_counterexampleP`:
  failure of almost-uniform convergence of posteriors.
- `convergesAlmostSurely_of_hasCHT_mixedCharge`, `convergesAlmostSurely_counterexampleP`:
  almost-sure convergence forced by CHT for mixed charges.
- `exists_counterexample_nielsen_thm2`:
  existence of a merely finitely additive probability charge with positive cylinders,
  approximation, CHT, and almost-sure convergence whose posteriors fail almost-uniform
  convergence.

## Source correspondence

Corresponds to Section 6 and the specialization of
 in `arXiv:2609.20683` (`main.tex`), using 0-based indexing
`k : ℕ` for the paper's `k + 1 ≥ 1`:
- `\eqref{eq:R0}`, `\eqref{eq:u}`, `\eqref{eq:P}`, `\eqref{eq:R-companion}`, `\eqref{eq:H}`,
  : `counterexampleCA`, `counterexampleU`, `counterexampleP`,
  `counterexampleR`, `witnessEvent`, `counterexampleP_basic_properties`.
- : `hasApproximation_mixedCharge_caComponent`,
  `hasApproximation_counterexampleP`.
- : `tendsto_posterior_zeroCylinder_mixedCharge_caComponent`,
  `hasCHT_counterexampleP`.
- : `firstHitTime_witnessEvent_of_no_atoms`,
  `tendsto_partialHitUnion_witnessEvent_of_no_atoms`, `not_hasCHT_of_no_atoms` (proved without
  requiring `μ₀ {limitPath} = 0`, which is unused in the proof).
- : `fairCoinMixture`, `hasPositiveCylinders_fairCoinMixture`,
  `not_hasCHT_fairCoinMixture`, `fairCoinMixture_distinguishedSet`, `injective_fairCoinMixture`,
  `not_countable_fairCoinMixture`.
- : `IsNonprincipalBorelUltrafilter`, `borelUltrafilterPullback`,
  `isFree_borelUltrafilterPullback`, `ultrafilterCharge_borelUltrafilterPullback_eq_indicator`,
  `fairCoinMixture_borelUltrafilterPullback`.
- : `posterior_counterexampleP_witnessEvent`,
  `not_convergesAlmostUniformlyFor_counterexampleP_witnessEvent`,
  `not_convergesAlmostUniformly_counterexampleP`.
- , : `convergesAlmostSurely_of_hasCHT_mixedCharge`,
  `convergesAlmostSurely_counterexampleP`.
- : `exists_counterexample_nielsen_thm2`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open PaperLib.MeasureTheory (BoundedCharge)
open scoped ENNReal Function symmDiff

namespace Papers.arxiv_2609_20683

/-! ### 1. Counterexample objects, witness event, and basic properties -/

section BasicObjects

/-- The countably additive component `R₀` of the main counterexample, built from `etaSeq`. -/
noncomputable def counterexampleCA : Measure (ℕ → Bool) :=
  caComponent etaSeq

/-- Definitional expansion of `counterexampleCA`. -/
theorem counterexampleCA_def : counterexampleCA = caComponent etaSeq := by rfl

/-- `counterexampleCA` is a Borel probability measure on Cantor space. -/
instance instIsProbabilityMeasureCounterexampleCA : IsProbabilityMeasure counterexampleCA :=
  isProbabilityMeasure_caComponent etaSeq_mem_Ioo

/-- The free-ultrafilter two-valued probability charge `u` built from `diagUltrafilter`. -/
noncomputable def counterexampleU : BoundedCharge (ℕ → Bool) :=
  ultrafilterCharge diagUltrafilter

/-- Definitional expansion of `counterexampleU`. -/
theorem counterexampleU_def : counterexampleU = ultrafilterCharge diagUltrafilter := by rfl

/-- The main counterexample probability charge `P = α u + (1 - α) R₀`. -/
noncomputable def counterexampleP (α : ℝ) : BoundedCharge (ℕ → Bool) :=
  mixedCharge diagUltrafilter counterexampleCA α

/-- Definitional expansion of `counterexampleP`. -/
theorem counterexampleP_def (α : ℝ) :
    counterexampleP α = mixedCharge diagUltrafilter counterexampleCA α := by rfl

/-- The countably additive companion measure `R = α δ_z + (1 - α) R₀` of `counterexampleP α`. -/
noncomputable def counterexampleR (α : ℝ) : Measure (ℕ → Bool) :=
  companionMeasure counterexampleCA α

/-- Definitional expansion of `counterexampleR`. -/
theorem counterexampleR_def (α : ℝ) :
    counterexampleR α = companionMeasure counterexampleCA α := by rfl

/-- For `α ∈ (0, 1)`, `counterexampleR α` is a Borel probability measure on Cantor space. -/
theorem isProbabilityMeasure_counterexampleR {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (counterexampleR α) :=
  isProbabilityMeasure_companionMeasure counterexampleCA hα

/-- The witness event `H = (D ∪ {z})ᶜ` omitting all distinguished paths and the limit path. -/
def witnessEvent : Set (ℕ → Bool) :=
  (distinguishedSet ∪ {limitPath})ᶜ

/-- Definitional expansion of `witnessEvent`. -/
theorem witnessEvent_def : witnessEvent = (distinguishedSet ∪ {limitPath})ᶜ := by rfl

/-- Membership characterization of `witnessEvent`. -/
@[simp]
theorem mem_witnessEvent_iff {ω : ℕ → Bool} :
    ω ∈ witnessEvent ↔ ω ∉ distinguishedSet ∧ ω ≠ limitPath := by
  simp [witnessEvent_def, not_or, and_comm]

/-- `witnessEvent` is Borel measurable. -/
theorem measurableSet_witnessEvent : MeasurableSet witnessEvent := by
  rw [witnessEvent_def]
  exact (measurableSet_distinguishedSet.union (measurableSet_singleton _)).compl

/-- `limitPath` does not belong to `witnessEvent`. -/
theorem limitPath_notMem_witnessEvent : limitPath ∉ witnessEvent := by
  simp

/-- No distinguished path belongs to `witnessEvent`. -/
theorem distinguishedPath_notMem_witnessEvent (k : ℕ) : distinguishedPath k ∉ witnessEvent :=
  fun h ↦ (mem_witnessEvent_iff.1 h).1 (mem_distinguishedSet_iff.2 ⟨k, rfl⟩)

/-- For `α ∈ (0, 1)`, `counterexampleP α` is a merely finitely additive probability charge. -/
theorem isMerelyFinitelyAdditive_counterexampleP {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsMerelyFinitelyAdditive (counterexampleP α) := by
  rw [isMerelyFinitelyAdditive_iff, counterexampleP_def]
  exact ⟨isProbabilityCharge_mixedCharge diagUltrafilter counterexampleCA hα,
    not_isCountablyAdditive_mixedCharge isFree_diagUltrafilter counterexampleCA hα⟩

/-- For `α ∈ (0, 1)`, `counterexampleP α` agrees with `counterexampleR α` on every clopen set. -/
theorem counterexampleP_eq_companion_of_isClopen {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {C : Set (ℕ → Bool)} (hC : IsClopen C) :
    counterexampleP α C = (counterexampleR α).real C := by
  rw [counterexampleP_def, counterexampleR_def]
  exact mixedCharge_eq_companion_of_isClopen
    isFree_diagUltrafilter counterexampleCA hα hC

/-- For `α ∈ (0, 1)`, every nonempty cylinder has positive `counterexampleP α`-probability. -/
theorem hasPositiveCylinders_counterexampleP {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasPositiveCylinders (counterexampleP α) := by
  rw [counterexampleP_def]
  exact hasPositiveCylinders_mixedCharge_caComponent
    isFree_diagUltrafilter etaSeq_mem_Ioo hα

/-- Bundled basic properties of `counterexampleP α` for `α ∈ (0, 1)`: mere finite additivity,
agreement with the companion measure on clopen sets, and positivity on nonempty cylinders. -/
theorem counterexampleP_basic_properties {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsMerelyFinitelyAdditive (counterexampleP α) ∧
      (∀ C : Set (ℕ → Bool), IsClopen C → counterexampleP α C = (counterexampleR α).real C) ∧
      HasPositiveCylinders (counterexampleP α) :=
  ⟨isMerelyFinitelyAdditive_counterexampleP hα,
    fun _ hC ↦ counterexampleP_eq_companion_of_isClopen hα hC,
    hasPositiveCylinders_counterexampleP hα⟩

end BasicObjects

/-! ### 2. The clopen approximation property -/

section Approximation

/-- Any mixed charge `α u_V + (1 - α) R₀^λ` with free `V`, `λ_k ∈ (0, 1)`, and `α ∈ (0, 1)`
satisfies the clopen approximation property. -/
theorem hasApproximation_mixedCharge_caComponent {V : Ultrafilter ℕ} (hV : V.IsFree)
    {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasApproximation
      (@mixedCharge V (caComponent lam) (isProbabilityMeasure_caComponent hlam) α) := by
  have : IsProbabilityMeasure (caComponent lam) := isProbabilityMeasure_caComponent hlam
  rw [hasApproximation_iff]
  intro A hA ε hε
  have h1α : 0 < 1 - α := sub_pos.2 hα.2
  let ρ : ℝ := ε / (4 * (1 - α))
  have hρ : 0 < ρ := by positivity
  obtain ⟨C₀, hC₀, hC₀_lt⟩ := exists_isClopen_symmDiff_lt (caComponent lam) hA hρ
  have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 hpow ρ hρ)
  have hZn_lt : (caComponent lam).real (zeroCylinder n) < ρ := by
    rw [caComponent_zeroCylinder hlam n]
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ n)] using
      hn n le_rfl
  have hfinish : ∀ C : Set (ℕ → Bool), IsClopen C →
      ultrafilterCharge V C = ultrafilterCharge V A →
      A ∆ C ⊆ (A ∆ C₀) ∪ zeroCylinder n →
      mixedCharge V (caComponent lam) α (A ∆ C) < ε := by
    intro C hC huEq hsub
    have hCm : MeasurableSet C := hC.isOpen.measurableSet
    rw [mixedCharge_apply V (caComponent lam) α (hA.symmDiff hCm),
      ultrafilterCharge_symmDiff_eq_zero_of_eq V hA hCm huEq.symm, mul_zero, zero_add]
    have hle : (caComponent lam).real (A ∆ C) ≤
        (caComponent lam).real (A ∆ C₀) + (caComponent lam).real (zeroCylinder n) := by
      have h1 := measureReal_mono (μ := caComponent lam) hsub (measure_ne_top _ _)
      have h2 : (caComponent lam).real ((A ∆ C₀) ∪ zeroCylinder n) ≤
          (caComponent lam).real (A ∆ C₀) + (caComponent lam).real (zeroCylinder n) := by
        simpa [measureReal_def, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
            (measure_union_le (μ := caComponent lam) (A ∆ C₀) (zeroCylinder n))
      exact h1.trans h2
    have h2ρ : (1 - α) * (2 * ρ) = ε / 2 := by
      dsimp only [ρ]; field_simp [h1α.ne']; ring
    nlinarith
  rcases ultrafilterCharge_eq_zero_or_one V A with huA | huA
  · refine ⟨C₀ \ zeroCylinder n, hC₀.inter (isClopen_zeroCylinder n).compl, hfinish _
      (hC₀.inter (isClopen_zeroCylinder n).compl) ?_ ?_⟩
    · rw [Set.sdiff_eq,
        ultrafilterCharge_of_isClopen hV (hC₀.inter (isClopen_zeroCylinder n).compl),
        indicator_of_notMem (show limitPath ∉ C₀ ∩ (zeroCylinder n)ᶜ from
          fun h ↦ h.2 (limitPath_mem_zeroCylinder n)), huA]
    · rintro ω (⟨hωA, hωC⟩ | ⟨hωC, hωA⟩)
      · by_cases hZ : ω ∈ zeroCylinder n
        · exact Or.inr hZ
        · exact Or.inl (Or.inl ⟨hωA, fun h0 ↦ hωC ⟨h0, hZ⟩⟩)
      · exact Or.inl (Or.inr ⟨hωC.1, hωA⟩)
  · refine ⟨C₀ ∪ zeroCylinder n, hC₀.union (isClopen_zeroCylinder n), hfinish _
      (hC₀.union (isClopen_zeroCylinder n)) ?_ ?_⟩
    · rw [ultrafilterCharge_of_isClopen hV (hC₀.union (isClopen_zeroCylinder n)),
        indicator_of_mem (Or.inr (limitPath_mem_zeroCylinder n)), Pi.one_apply, huA]
    · rintro ω (⟨hωA, hωC⟩ | ⟨hωC, hωA⟩)
      · exact Or.inl (Or.inl ⟨hωA, fun h0 ↦ hωC (Or.inl h0)⟩)
      · rcases hωC with h0 | hZ
        · exact Or.inl (Or.inr ⟨h0, hωA⟩)
        · exact Or.inr hZ

/-- For `α ∈ (0, 1)`, `counterexampleP α` has the clopen approximation property. -/
theorem hasApproximation_counterexampleP {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasApproximation (counterexampleP α) := by
  rw [counterexampleP_def]
  exact hasApproximation_mixedCharge_caComponent
    isFree_diagUltrafilter etaSeq_mem_Ioo hα

end Approximation

/-! ### 3. Conditional hitting times (CHT) -/

section CHT

/-- Helper: membership in `totalHitUnion P A δ` means hitting at some positive time `j + 1`. -/
private theorem mem_totalHitUnion_iff {P : BoundedCharge (ℕ → Bool)} {A : Set (ℕ → Bool)}
    {δ : ℝ} {ω : ℕ → Bool} :
    ω ∈ totalHitUnion P A δ ↔ ∃ j : ℕ, ω ∈ hitEvent P A δ (j + 1) :=
  Set.mem_iUnion

/-- Along the limit path `limitPath`, the posteriors of `mixedCharge V (caComponent lam) α` for
any Borel event `A` converge to `ultrafilterCharge V A`. -/
theorem tendsto_posterior_zeroCylinder_mixedCharge_caComponent {V : Ultrafilter ℕ}
    (hV : V.IsFree) {lam : ℕ → ℝ} (hlam : ∀ k, lam k ∈ Set.Ioo (0 : ℝ) 1)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    Tendsto
      (fun n ↦ posterior
        (@mixedCharge V (caComponent lam) (isProbabilityMeasure_caComponent hlam) α)
        A n limitPath)
      atTop (𝓝 (ultrafilterCharge V A)) := by
  have : IsProbabilityMeasure (caComponent lam) := isProbabilityMeasure_caComponent hlam
  have hZn_tend : Tendsto (fun n : ℕ ↦ (caComponent lam).real (zeroCylinder n)) atTop (𝓝 0) := by
    simp_rw [caComponent_zeroCylinder hlam]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hAZn_tend :
      Tendsto (fun n : ℕ ↦ (caComponent lam).real (A ∩ zeroCylinder n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono inter_subset_right (measure_ne_top _ _)) hZn_tend
  have hnum : Tendsto (fun n : ℕ ↦
      α * ultrafilterCharge V A + (1 - α) * (caComponent lam).real (A ∩ zeroCylinder n))
      atTop (𝓝 (α * ultrafilterCharge V A)) := by
    simpa using tendsto_const_nhds.add (hAZn_tend.const_mul (1 - α))
  have hden : Tendsto (fun n : ℕ ↦
      α + (1 - α) * (caComponent lam).real (zeroCylinder n)) atTop (𝓝 α) := by
    simpa using tendsto_const_nhds.add (hZn_tend.const_mul (1 - α))
  have hdiv : Tendsto (fun n : ℕ ↦
      (α * ultrafilterCharge V A + (1 - α) * (caComponent lam).real (A ∩ zeroCylinder n)) /
        (α + (1 - α) * (caComponent lam).real (zeroCylinder n)))
      atTop (𝓝 (ultrafilterCharge V A)) := by
    have h := hnum.div hden hα.1.ne'
    rwa [mul_div_cancel_left₀ _ hα.1.ne'] at h
  refine hdiv.congr fun n ↦ ?_
  rw [posterior_def, ← zeroCylinder_eq_cylinder_limitPath n,
    mixedCharge_apply V (caComponent lam) α (hA.inter (measurableSet_zeroCylinder n)),
    mixedCharge_apply V (caComponent lam) α (measurableSet_zeroCylinder n),
    ultrafilterCharge_inter V hA (measurableSet_zeroCylinder n),
    ultrafilterCharge_zeroCylinder hV n, mul_one, mul_one]

/-- Helper: for any mixed charge `P' = mixedCharge V μ₀ α` with free `V` and `α ∈ (0, 1)`, the
finite partial hitting probabilities `P' (partialHitUnion P' A δ N)` converge to the companion
measure `(companionMeasure μ₀ α).real (totalHitUnion P' A δ)`. -/
private theorem tendsto_mixedCharge_partialHitUnion {V : Ultrafilter ℕ} (hV : V.IsFree)
    (μ₀ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ₀]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (A : Set (ℕ → Bool)) (δ : ℝ) :
    Tendsto (fun N ↦ mixedCharge V μ₀ α (partialHitUnion (mixedCharge V μ₀ α) A δ N)) atTop
      (𝓝 ((companionMeasure μ₀ α).real (totalHitUnion (mixedCharge V μ₀ α) A δ))) := by
  let P' := mixedCharge V μ₀ α
  let R' := companionMeasure μ₀ α
  have : IsProbabilityMeasure R' := isProbabilityMeasure_companionMeasure μ₀ hα
  have heq : (fun N ↦ P' (partialHitUnion P' A δ N)) =
      fun N ↦ R'.real (partialHitUnion P' A δ N) :=
    funext fun N ↦ mixedCharge_eq_companion_of_isClopen hV μ₀ hα (isClopen_partialHitUnion P' A δ N)
  rw [heq]
  have hmeas : Tendsto (fun N ↦ R' (partialHitUnion P' A δ N)) atTop
      (𝓝 (R' (totalHitUnion P' A δ))) := by
    simpa [Function.comp_def, iUnion_partialHitUnion] using
      tendsto_measure_iUnion_atTop (μ := R') (monotone_partialHitUnion P' A δ)
  have hreal := (ENNReal.continuousAt_toReal (measure_ne_top R' _)).tendsto.comp hmeas
  simpa [Function.comp_def, measureReal_def] using hreal

/-- For `α ∈ (0, 1)`, `counterexampleP α` satisfies countable additivity on conditional hitting
times (CHT). -/
theorem hasCHT_counterexampleP {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasCHT (counterexampleP α) := by
  rw [hasCHT_iff_tendsto_partialHitUnion (isMerelyFinitelyAdditive_counterexampleP hα).1]
  intro A hA δ hδ
  let P := counterexampleP α
  let O := totalHitUnion P A δ
  have hOm : MeasurableSet O := measurableSet_totalHitUnion P A δ
  have hlim : Tendsto (fun N ↦ P (partialHitUnion P A δ N)) atTop
      (𝓝 ((counterexampleR α).real O)) := by
    simpa only [P, O, counterexampleP_def, counterexampleR_def] using
      tendsto_mixedCharge_partialHitUnion isFree_diagUltrafilter counterexampleCA hα A δ
  suffices hPO : P O = (counterexampleR α).real O by rwa [hPO]
  rw [show P O = α * ultrafilterCharge diagUltrafilter O + (1 - α) * counterexampleCA.real O from by
      simpa only [P, counterexampleP_def] using mixedCharge_apply _ _ _ hOm,
    show (counterexampleR α).real O =
      α * O.indicator (1 : (ℕ → Bool) → ℝ) limitPath + (1 - α) * counterexampleCA.real O from by
      simpa only [counterexampleR_def] using companionMeasure_apply_real counterexampleCA hα hOm]
  congr 2
  by_cases hz : limitPath ∈ O
  · rw [indicator_of_mem hz, Pi.one_apply]
    obtain ⟨m, hm⟩ := exists_cylinder_subset_of_isOpen (isOpen_totalHitUnion P A δ) hz
    rw [← zeroCylinder_eq_cylinder_limitPath m] at hm
    refine ultrafilterCharge_apply_of_mem diagUltrafilter hOm ?_
    exact diagUltrafilter.sets_of_superset (mem_Ici_of_isFree isFree_diagUltrafilter m)
      fun k hk ↦ hm (distinguishedPath_mem_zeroCylinder_iff.2 hk)
  · rw [indicator_of_notMem hz]
    have hz_le : ∀ j : ℕ, posterior P A (j + 1) limitPath ≤ δ := fun j ↦ by
      by_contra hlt
      push Not at hlt
      exact hz (mem_totalHitUnion_iff.2 ⟨j, mem_hitEvent_iff.2 hlt⟩)
    have hpost_z : Tendsto (fun n ↦ posterior P A n limitPath) atTop
        (𝓝 (ultrafilterCharge diagUltrafilter A)) := by
      simpa only [P, counterexampleP_def, counterexampleCA_def] using
        tendsto_posterior_zeroCylinder_mixedCharge_caComponent
          isFree_diagUltrafilter etaSeq_mem_Ioo hα hA
    have huA_le : ultrafilterCharge diagUltrafilter A ≤ δ :=
      le_of_tendsto hpost_z ((eventually_ge_atTop 1).mono fun n hn ↦ by
        have hEq : (n - 1) + 1 = n := by omega
        exact hEq ▸ hz_le (n - 1))
    have huA0 : ultrafilterCharge diagUltrafilter A = 0 :=
      (ultrafilterCharge_eq_zero_or_one diagUltrafilter A).resolve_right fun h1 ↦ by linarith [hδ.2]
    have hIA_notMem : {k : ℕ | distinguishedPath k ∈ A} ∉ diagUltrafilter := fun hmem ↦ by
      have h1 := ultrafilterCharge_apply_of_mem diagUltrafilter hA hmem
      linarith
    have hsub : {k : ℕ | distinguishedPath k ∈ O} ⊆
        {k : ℕ | distinguishedPath k ∈ A} ∪ {k : ℕ | δ < etaSeq k} := by
      intro k hkO
      by_cases hkA : distinguishedPath k ∈ A
      · exact Or.inl hkA
      · right
        rcases mem_totalHitUnion_iff.1 hkO with ⟨j, hj⟩
        rw [mem_hitEvent_iff] at hj
        rcases le_or_gt (j + 1) k with hle | hgt
        · exfalso
          have hcyl : PiNat.cylinder (distinguishedPath k) (j + 1) =
              PiNat.cylinder limitPath (j + 1) := by
            rw [cylinder_distinguishedPath_of_le hle, zeroCylinder_eq_cylinder_limitPath]
          have hpost_eq : posterior P A (j + 1) (distinguishedPath k) =
              posterior P A (j + 1) limitPath := by
            rw [posterior_def, posterior_def, hcyl]
          linarith [hz_le j]
        · have hbound : posterior P A (j + 1) (distinguishedPath k) ≤ etaSeq k := by
            simpa only [P, counterexampleP_def, counterexampleCA_def] using
              shell_estimate isFree_diagUltrafilter etaSeq_mem_Ioo hα k hA hkA hgt
          exact lt_of_lt_of_le hj hbound
    refine ultrafilterCharge_apply_of_notMem diagUltrafilter fun hOmem ↦ ?_
    have hunion : {k : ℕ | distinguishedPath k ∈ A} ∪ {k : ℕ | δ < etaSeq k} ∈ diagUltrafilter :=
      diagUltrafilter.sets_of_superset hOmem hsub
    rcases Ultrafilter.union_mem_iff.1 hunion with hA_mem | hgt_mem
    · exact hIA_notMem hA_mem
    · have hle_mem : {k : ℕ | etaSeq k ≤ δ} ∈ diagUltrafilter :=
        mem_ultrafilter_etaSeq_le diagUltrafilter_le_blockFilter hδ.1
      have hdisj : Disjoint {k : ℕ | etaSeq k ≤ δ} {k : ℕ | δ < etaSeq k} :=
        Set.disjoint_left.2 fun k h1 h2 ↦
          not_lt_of_ge (show etaSeq k ≤ δ from h1) (show δ < etaSeq k from h2)
      exact diagUltrafilter.empty_notMem (hdisj.inter_eq ▸ Filter.inter_mem hle_mem hgt_mem)

end CHT

/-! ### 4. No atoms, no CHT, the fair-coin family, and Borel-ultrafilter pullback -/

section NoAtoms

/-- Helper: under any mixed charge `α u_V + (1 - α) μ₀`, the time-`n` posterior of `witnessEvent`
at `limitPath` is at most `1 - α`. -/
private theorem posterior_witnessEvent_limitPath_le {V : Ultrafilter ℕ} (hV : V.IsFree)
    (μ₀ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ₀]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    posterior (mixedCharge V μ₀ α) witnessEvent n limitPath ≤ 1 - α := by
  have huH : ultrafilterCharge V witnessEvent = 0 :=
    ultrafilterCharge_apply_of_notMem V (by
      rw [show {k : ℕ | distinguishedPath k ∈ witnessEvent} = ∅ by
        ext k
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact distinguishedPath_notMem_witnessEvent k]
      exact V.empty_notMem)
  have huHZ : ultrafilterCharge V (witnessEvent ∩ zeroCylinder n) = 0 := by
    rw [ultrafilterCharge_inter V measurableSet_witnessEvent (measurableSet_zeroCylinder n),
      huH, zero_mul]
  rw [posterior_def, ← zeroCylinder_eq_cylinder_limitPath n,
    mixedCharge_apply V μ₀ α (measurableSet_witnessEvent.inter (measurableSet_zeroCylinder n)),
    mixedCharge_apply V μ₀ α (measurableSet_zeroCylinder n),
    huHZ, ultrafilterCharge_zeroCylinder hV n, mul_zero, zero_add, mul_one]
  set t := μ₀.real (zeroCylinder n)
  have ht0 : 0 ≤ t := measureReal_nonneg
  have ht1 : t ≤ 1 := by
    calc t = μ₀.real (zeroCylinder n) := rfl
      _ ≤ μ₀.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp [measureReal_def]
  have hle : μ₀.real (witnessEvent ∩ zeroCylinder n) ≤ t :=
    measureReal_mono inter_subset_right (measure_ne_top _ _)
  have hden : 0 < α + (1 - α) * t := by nlinarith [hα.1, hα.2]
  have ht_le : t ≤ α + (1 - α) * t := by nlinarith [hα.1, ht1]
  rw [div_le_iff₀ hden]
  nlinarith [hα.2, hle, ht_le]

/-- Helper: for an unatomized distinguished path `d_k` (`μ₀ {d_k} = 0`), the time-`n` posterior of
`witnessEvent` at `d_k` equals `1` for every `n ≥ k + 1`. -/
private theorem posterior_witnessEvent_distinguishedPath_eq_one {V : Ultrafilter ℕ}
    (hV : V.IsFree) (μ₀ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ₀]
    {α : ℝ} (hpos : HasPositiveCylinders (mixedCharge V μ₀ α))
    {k : ℕ} (hk : μ₀ {distinguishedPath k} = 0) {n : ℕ} (hn : k + 1 ≤ n) :
    posterior (mixedCharge V μ₀ α) witnessEvent n (distinguishedPath k) = 1 := by
  let C := PiNat.cylinder (distinguishedPath k) n
  have hCm : MeasurableSet C := measurableSet_cylinder _ _
  have hCsub : C ⊆ shell k := cylinder_distinguishedPath_subset_shell hn
  have huC : ultrafilterCharge V C = 0 := by
    have hle := mono_of_isProbabilityCharge (isProbabilityCharge_ultrafilterCharge V)
      hCm (measurableSet_shell k) hCsub
    rw [ultrafilterCharge_shell hV k] at hle
    exact le_antisymm hle
      ((ultrafilterCharge V).nonneg_apply (isProbabilityCharge_ultrafilterCharge V).1 _)
  have huHC : ultrafilterCharge V (witnessEvent ∩ C) = 0 := by
    rw [ultrafilterCharge_inter V measurableSet_witnessEvent hCm, huC, mul_zero]
  have hHC_eq : witnessEvent ∩ C = C \ {distinguishedPath k} := by
    ext ω
    simp only [mem_inter_iff, mem_witnessEvent_iff, Set.mem_sdiff, mem_singleton_iff]
    refine ⟨fun ⟨⟨hD, _⟩, hωC⟩ ↦ ⟨hωC, fun heq ↦ hD (heq ▸ mem_distinguishedSet_iff.2 ⟨k, rfl⟩)⟩,
      fun ⟨hωC, hne⟩ ↦ ⟨⟨fun hD ↦ ?_, fun hz ↦ limitPath_notMem_shell k (hz ▸ hCsub hωC)⟩, hωC⟩⟩
    rcases mem_distinguishedSet_iff.1 hD with ⟨j, rfl⟩
    exact hne (congrArg distinguishedPath (distinguishedPath_mem_shell_iff.1 (hCsub hωC)))
  have hμHC : μ₀.real (witnessEvent ∩ C) = μ₀.real C := by
    rw [hHC_eq, measureReal_def, measureReal_def,
      measure_sdiff (Set.singleton_subset_iff.2 (PiNat.mem_cylinder_iff.2 fun _ _ ↦ rfl))
        (measurableSet_singleton _).nullMeasurableSet (measure_ne_top _ _), hk, tsub_zero]
  have hPC_pos : 0 < mixedCharge V μ₀ α C := hpos (distinguishedPath k) n
  rw [posterior_def, mixedCharge_apply V μ₀ α (measurableSet_witnessEvent.inter hCm),
    mixedCharge_apply V μ₀ α hCm, huHC, huC, mul_zero, zero_add, zero_add, hμHC]
  rw [mixedCharge_apply V μ₀ α hCm, huC, mul_zero, zero_add] at hPC_pos
  exact div_self hPC_pos.ne'

/-- For an unatomized distinguished path `distinguishedPath k` (`μ₀ {distinguishedPath k} = 0`)
and threshold `δ ∈ (1 - α, 1)`, the first-hitting time of `witnessEvent` is exactly `k + 1`. -/
theorem firstHitTime_witnessEvent_of_no_atoms {V : Ultrafilter ℕ} (hV : V.IsFree)
    (μ₀ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ₀]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : HasPositiveCylinders (mixedCharge V μ₀ α))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 - α) 1)
    {k : ℕ} (hk : μ₀ {distinguishedPath k} = 0) :
    firstHitTime (mixedCharge V μ₀ α) witnessEvent δ (distinguishedPath k) =
      ((k + 1 : ℕ) : ℕ∞) := by
  have hmem : distinguishedPath k ∈ firstHitEvent (mixedCharge V μ₀ α) witnessEvent δ k := by
    rw [mem_firstHitEvent_iff]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [mem_hitEvent_iff,
        posterior_witnessEvent_distinguishedPath_eq_one hV μ₀ hpos hk le_rfl]
      exact hδ.2
    · rw [mem_hitEvent_iff, not_lt]
      have hcyl : PiNat.cylinder (distinguishedPath k) (j + 1) =
          PiNat.cylinder limitPath (j + 1) := by
        rw [cylinder_distinguishedPath_of_le (Nat.succ_le_of_lt hj),
          zeroCylinder_eq_cylinder_limitPath]
      have hpost_eq : posterior (mixedCharge V μ₀ α) witnessEvent (j + 1) (distinguishedPath k) =
          posterior (mixedCharge V μ₀ α) witnessEvent (j + 1) limitPath := by
        rw [posterior_def, posterior_def, hcyl]
      rw [hpost_eq]
      exact (posterior_witnessEvent_limitPath_le hV μ₀ hα (j + 1)).trans hδ.1.le
  have hEq := firstHitEvent_eq_firstHitTime_eq (mixedCharge V μ₀ α) witnessEvent δ k
  rw [hEq] at hmem
  exact hmem

/-- If `μ₀` gives mass `0` to a `V`-large set of distinguished paths, then for every threshold
`δ ∈ (1 - α, 1)` the partial hitting probabilities of `witnessEvent` under `mixedCharge V μ₀ α`
converge to `P' (O(H, δ)) - α`, missing the total hitting probability by exactly `α`. -/
theorem tendsto_partialHitUnion_witnessEvent_of_no_atoms {V : Ultrafilter ℕ}
    (hV : V.IsFree) (μ₀ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ₀]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : HasPositiveCylinders (mixedCharge V μ₀ α))
    (hJ₀ : {k : ℕ | μ₀ {distinguishedPath k} = 0} ∈ V)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 - α) 1) :
    Tendsto
      (fun N ↦ mixedCharge V μ₀ α (partialHitUnion (mixedCharge V μ₀ α) witnessEvent δ N))
      atTop
      (𝓝 (mixedCharge V μ₀ α (totalHitUnion (mixedCharge V μ₀ α) witnessEvent δ) - α)) := by
  let P' := mixedCharge V μ₀ α
  let O := totalHitUnion P' witnessEvent δ
  have hOm : MeasurableSet O := measurableSet_totalHitUnion P' witnessEvent δ
  have hz_notMem : limitPath ∉ O := by
    intro hz
    rcases mem_totalHitUnion_iff.1 hz with ⟨j, hj⟩
    rw [mem_hitEvent_iff] at hj
    linarith [posterior_witnessEvent_limitPath_le hV μ₀ hα (j + 1), hδ.1]
  have hJ₀_sub : {k : ℕ | μ₀ {distinguishedPath k} = 0} ⊆ {k : ℕ | distinguishedPath k ∈ O} := by
    intro k hk
    refine mem_totalHitUnion_iff.2 ⟨k, mem_hitEvent_iff.2 ?_⟩
    rw [posterior_witnessEvent_distinguishedPath_eq_one hV μ₀ hpos hk le_rfl]
    exact hδ.2
  have huO : ultrafilterCharge V O = 1 :=
    ultrafilterCharge_apply_of_mem V hOm (V.sets_of_superset hJ₀ hJ₀_sub)
  have hdiff : (companionMeasure μ₀ α).real O = P' O - α := by
    rw [companionMeasure_apply_real μ₀ hα hOm, indicator_of_notMem hz_notMem, mul_zero, zero_add,
      mixedCharge_apply V μ₀ α hOm, huO, mul_one]
    ring
  rw [← hdiff]
  exact tendsto_mixedCharge_partialHitUnion hV μ₀ hα witnessEvent δ

/-- No atoms, no CHT: if a mixed charge `mixedCharge V μ₀ α` has positive cylinders and `μ₀`
assigns mass `0` to a `V`-large set of distinguished paths, then CHT fails. -/
theorem not_hasCHT_of_no_atoms {V : Ultrafilter ℕ} (hV : V.IsFree)
    (μ₀ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ₀]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : HasPositiveCylinders (mixedCharge V μ₀ α))
    (hJ₀ : {k : ℕ | μ₀ {distinguishedPath k} = 0} ∈ V) :
    ¬ HasCHT (mixedCharge V μ₀ α) := by
  intro hcht
  let δ : ℝ := 1 - α / 2
  have hδ01 : δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [δ]; linarith [hα.2], by dsimp [δ]; linarith [hα.1]⟩
  have hδα1 : δ ∈ Set.Ioo (1 - α) 1 :=
    ⟨by dsimp [δ]; linarith [hα.1], by dsimp [δ]; linarith [hα.1]⟩
  have h1 := (hasCHT_iff_tendsto_partialHitUnion (isProbabilityCharge_mixedCharge V μ₀ hα)).1
    hcht witnessEvent measurableSet_witnessEvent δ hδ01
  have h2 := tendsto_partialHitUnion_witnessEvent_of_no_atoms hV μ₀ hα hpos hJ₀ hδα1
  have heq := tendsto_nhds_unique h1 h2
  linarith [hα.1]

/-- The mixture `α u_V + (1 - α) Q` of a free-ultrafilter charge and the fair-coin measure `Q`. -/
noncomputable def fairCoinMixture (V : Ultrafilter ℕ) (α : ℝ) : BoundedCharge (ℕ → Bool) :=
  mixedCharge V MeasureTheory.fairCoinMeasure α

/-- Definitional expansion of `fairCoinMixture`. -/
theorem fairCoinMixture_def (V : Ultrafilter ℕ) (α : ℝ) :
    fairCoinMixture V α = mixedCharge V MeasureTheory.fairCoinMeasure α := by rfl

/-- For `α ∈ (0, 1)`, `fairCoinMixture V α` assigns positive probability to every nonempty
cylinder. -/
theorem hasPositiveCylinders_fairCoinMixture (V : Ultrafilter ℕ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasPositiveCylinders (fairCoinMixture V α) := by
  rw [hasPositiveCylinders_iff_wordCylinder]
  intro w
  rw [fairCoinMixture_def,
    mixedCharge_apply V MeasureTheory.fairCoinMeasure α (PiNat.measurableSet_wordCylinder w)]
  have h1 : 0 ≤ α * ultrafilterCharge V (PiNat.wordCylinder w) :=
    mul_nonneg hα.1.le
      ((ultrafilterCharge V).nonneg_apply (isProbabilityCharge_ultrafilterCharge V).1 _)
  have hQpos : 0 < MeasureTheory.fairCoinMeasure (PiNat.wordCylinder w) := by
    rw [fairCoinMeasure_wordCylinder w]
    exact ENNReal.pow_pos (by simp) _
  have hQreal : 0 < MeasureTheory.fairCoinMeasure.real (PiNat.wordCylinder w) :=
    ENNReal.toReal_pos hQpos.ne' (measure_ne_top _ _)
  have h2 : 0 < (1 - α) * MeasureTheory.fairCoinMeasure.real (PiNat.wordCylinder w) :=
    mul_pos (sub_pos.2 hα.2) hQreal
  linarith

/-- For a free ultrafilter `V` and `α ∈ (0, 1)`, `fairCoinMixture V α` fails CHT. -/
theorem not_hasCHT_fairCoinMixture {V : Ultrafilter ℕ} (hV : V.IsFree)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ HasCHT (fairCoinMixture V α) := by
  rw [fairCoinMixture_def]
  refine not_hasCHT_of_no_atoms hV MeasureTheory.fairCoinMeasure hα
    (hasPositiveCylinders_fairCoinMixture V hα) ?_
  have hEq : {k : ℕ | MeasureTheory.fairCoinMeasure {distinguishedPath k} = 0} = Set.univ := by
    ext k
    simp [measure_singleton]
  rw [hEq]
  exact V.univ_mem

/-- `fairCoinMixture V α` assigns probability `α` to `distinguishedSet`. -/
theorem fairCoinMixture_distinguishedSet (V : Ultrafilter ℕ) (α : ℝ) :
    fairCoinMixture V α distinguishedSet = α := by
  rw [fairCoinMixture_def,
    mixedCharge_apply V MeasureTheory.fairCoinMeasure α measurableSet_distinguishedSet,
    ultrafilterCharge_distinguishedSet V]
  have hQ : MeasureTheory.fairCoinMeasure distinguishedSet = 0 := by
    rw [← Set.biUnion_of_singleton distinguishedSet]
    exact (measure_biUnion_null_iff (Set.countable_range distinguishedPath)).2
      fun ω _ ↦ measure_singleton ω
  simp [measureReal_def, hQ]

/-- Distinct weights `α` produce distinct charges `fairCoinMixture V α`. -/
theorem injective_fairCoinMixture (V : Ultrafilter ℕ) :
    Function.Injective (fairCoinMixture V) := fun α₁ α₂ h ↦ by
  have hD := congrArg (fun P : BoundedCharge (ℕ → Bool) ↦ P distinguishedSet) h
  simpa [fairCoinMixture_distinguishedSet] using hD

/-- There are uncountably many merely finitely additive probability charges on Cantor space with
positive cylinders that fail CHT. -/
theorem not_countable_fairCoinMixture :
    ¬ {P : BoundedCharge (ℕ → Bool) |
        IsMerelyFinitelyAdditive P ∧ HasPositiveCylinders P ∧ ¬ HasCHT P}.Countable := by
  intro hcount
  let V := diagUltrafilter
  have hV : V.IsFree := isFree_diagUltrafilter
  have hsub : fairCoinMixture V '' Set.Ioo (0 : ℝ) 1 ⊆
      {P : BoundedCharge (ℕ → Bool) |
        IsMerelyFinitelyAdditive P ∧ HasPositiveCylinders P ∧ ¬ HasCHT P} := by
    rintro _ ⟨α, hα, rfl⟩
    refine ⟨?_, hasPositiveCylinders_fairCoinMixture V hα, not_hasCHT_fairCoinMixture hV hα⟩
    rw [isMerelyFinitelyAdditive_iff, fairCoinMixture_def]
    exact ⟨isProbabilityCharge_mixedCharge V MeasureTheory.fairCoinMeasure hα,
      not_isCountablyAdditive_mixedCharge hV MeasureTheory.fairCoinMeasure hα⟩
  have hle : Cardinal.mk (fairCoinMixture V '' Set.Ioo (0 : ℝ) 1) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.2 (hcount.mono hsub)
  rw [Cardinal.mk_image_eq (injective_fairCoinMixture V),
    Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- A family `W` of subsets of Cantor space forms a nonprincipal ultrafilter on the Borel
$\sigma$-algebra if it omits `∅` and all singletons, is closed upward and under finite
intersections on Borel sets, and contains at least one of `A` and `Aᶜ` for every Borel set `A`. -/
def IsNonprincipalBorelUltrafilter (W : Set (Set (ℕ → Bool))) : Prop :=
  ∅ ∉ W ∧
  (∀ A B, MeasurableSet A → MeasurableSet B → A ∈ W → A ⊆ B → B ∈ W) ∧
  (∀ A B, MeasurableSet A → MeasurableSet B → A ∈ W → B ∈ W → A ∩ B ∈ W) ∧
  (∀ A, MeasurableSet A → A ∈ W ∨ Aᶜ ∈ W) ∧
  (∀ ω : ℕ → Bool, {ω} ∉ W)

/-- Unfolding lemma for `IsNonprincipalBorelUltrafilter`. -/
theorem isNonprincipalBorelUltrafilter_iff {W : Set (Set (ℕ → Bool))} :
    IsNonprincipalBorelUltrafilter W ↔
      ∅ ∉ W ∧
      (∀ A B, MeasurableSet A → MeasurableSet B → A ∈ W → A ⊆ B → B ∈ W) ∧
      (∀ A B, MeasurableSet A → MeasurableSet B → A ∈ W → B ∈ W → A ∩ B ∈ W) ∧
      (∀ A, MeasurableSet A → A ∈ W ∨ Aᶜ ∈ W) ∧
      (∀ ω : ℕ → Bool, {ω} ∉ W) := Iff.rfl

/-- Pullback of a nonprincipal Borel ultrafilter `W` containing `distinguishedSet` along
`distinguishedPath` to an ultrafilter on `ℕ`. -/
noncomputable def borelUltrafilterPullback (W : Set (Set (ℕ → Bool)))
    (hW : IsNonprincipalBorelUltrafilter W) (hD : distinguishedSet ∈ W) : Ultrafilter ℕ :=
  let hmeas : ∀ S : Set ℕ, MeasurableSet (distinguishedPath '' S) :=
    fun S ↦ ((Set.to_countable S).image distinguishedPath).measurableSet
  Ultrafilter.ofComplNotMemIff
    { sets := {S : Set ℕ | distinguishedPath '' S ∈ W}
      univ_sets := by
        simpa [Set.image_univ, show Set.range distinguishedPath = distinguishedSet from by
          ext ω; exact mem_distinguishedSet_iff.symm] using hD
      sets_of_superset := fun {S T} hS hST ↦
        hW.2.1 _ _ (hmeas S) (hmeas T) hS (Set.image_mono hST)
      inter_sets := fun {S T} hS hT ↦ by
        rw [Set.mem_ofPred_eq, Set.image_inter distinguishedPath_injective]
        exact hW.2.2.1 _ _ (hmeas S) (hmeas T) hS hT }
    (fun S ↦ by
      change distinguishedPath '' Sᶜ ∉ W ↔ distinguishedPath '' S ∈ W
      have hcompl_eq : distinguishedSet ∩ (distinguishedPath '' S)ᶜ = distinguishedPath '' Sᶜ := by
        ext ω
        simp only [mem_inter_iff, mem_distinguishedSet_iff, mem_compl_iff, mem_image]
        constructor
        · rintro ⟨⟨k, rfl⟩, hnot⟩
          exact ⟨k, fun hkS ↦ hnot ⟨k, hkS, rfl⟩, rfl⟩
        · rintro ⟨k, hkS, rfl⟩
          exact ⟨⟨k, rfl⟩, fun ⟨j, hjS, hEq⟩ ↦ hkS (distinguishedPath_injective hEq ▸ hjS)⟩
      constructor
      · intro hSc
        by_contra hS
        rcases hW.2.2.2.1 _ (hmeas S) with hmem | hcmem
        · exact hS hmem
        · exact hSc
            (hcompl_eq ▸ hW.2.2.1 _ _ measurableSet_distinguishedSet (hmeas S).compl hD hcmem)
      · intro hS hSc
        have hinter := hW.2.2.1 _ _ (hmeas S) (hmeas Sᶜ) hS hSc
        rw [← Set.image_inter distinguishedPath_injective, Set.inter_compl_self,
          Set.image_empty] at hinter
        exact hW.1 hinter)

/-- Membership characterization for `borelUltrafilterPullback`. -/
@[simp]
theorem mem_borelUltrafilterPullback_iff {W : Set (Set (ℕ → Bool))}
    (hW : IsNonprincipalBorelUltrafilter W) (hD : distinguishedSet ∈ W) {S : Set ℕ} :
    S ∈ borelUltrafilterPullback W hW hD ↔ distinguishedPath '' S ∈ W := Iff.rfl

/-- The pullback `borelUltrafilterPullback W hW hD` of a nonprincipal Borel ultrafilter containing
`distinguishedSet` is a free ultrafilter on `ℕ`. -/
theorem isFree_borelUltrafilterPullback {W : Set (Set (ℕ → Bool))}
    (hW : IsNonprincipalBorelUltrafilter W) (hD : distinguishedSet ∈ W) :
    (borelUltrafilterPullback W hW hD).IsFree := by
  rw [isFree_iff_singleton_notMem]
  intro k hk
  rw [mem_borelUltrafilterPullback_iff, Set.image_singleton] at hk
  exact hW.2.2.2.2 (distinguishedPath k) hk

/-- On Borel sets, `ultrafilterCharge` of the pulled-back ultrafilter agrees with the indicator
of the Borel ultrafilter `W`. -/
theorem ultrafilterCharge_borelUltrafilterPullback_eq_indicator {W : Set (Set (ℕ → Bool))}
    (hW : IsNonprincipalBorelUltrafilter W) (hD : distinguishedSet ∈ W)
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    ultrafilterCharge (borelUltrafilterPullback W hW hD) A =
      W.indicator (1 : Set (ℕ → Bool) → ℝ) A := by
  have himg : distinguishedPath '' {k : ℕ | distinguishedPath k ∈ A} = A ∩ distinguishedSet := by
    ext ω
    simp only [mem_image, mem_ofPred_eq, mem_inter_iff, mem_distinguishedSet_iff]
    exact ⟨fun ⟨k, hkA, hEq⟩ ↦ ⟨hEq ▸ hkA, k, hEq⟩, fun ⟨hωA, k, hEq⟩ ↦ ⟨k, hEq.symm ▸ hωA, hEq⟩⟩
  have hiff : {k : ℕ | distinguishedPath k ∈ A} ∈ borelUltrafilterPullback W hW hD ↔ A ∈ W := by
    rw [mem_borelUltrafilterPullback_iff, himg]
    exact ⟨fun hAD ↦ hW.2.1 _ _ (hA.inter measurableSet_distinguishedSet) hA hAD inter_subset_left,
      fun hAW ↦ hW.2.2.1 _ _ hA measurableSet_distinguishedSet hAW hD⟩
  by_cases hAW : A ∈ W
  · rw [ultrafilterCharge_apply_of_mem _ hA (hiff.2 hAW), indicator_of_mem hAW, Pi.one_apply]
  · rw [ultrafilterCharge_apply_of_notMem _ (mt hiff.1 hAW), indicator_of_notMem hAW]

/-- The mixture `α 1_W + (1 - α) Q` built from a nonprincipal Borel ultrafilter `W` containing
`distinguishedSet` equals `fairCoinMixture (borelUltrafilterPullback W hW hD) α` on every Borel
event. -/
theorem fairCoinMixture_borelUltrafilterPullback {W : Set (Set (ℕ → Bool))}
    (hW : IsNonprincipalBorelUltrafilter W) (hD : distinguishedSet ∈ W) (α : ℝ)
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    fairCoinMixture (borelUltrafilterPullback W hW hD) α A =
      α * W.indicator (1 : Set (ℕ → Bool) → ℝ) A +
        (1 - α) * MeasureTheory.fairCoinMeasure.real A := by
  rw [fairCoinMixture_def, mixedCharge_apply _ MeasureTheory.fairCoinMeasure α hA,
    ultrafilterCharge_borelUltrafilterPullback_eq_indicator hW hD hA]

end NoAtoms

/-! ### 5. Failure of almost-uniform convergence -/

section NotAlmostUniform

/-- At observation time `k + 1` and distinguished path `distinguishedPath k`, the posterior of
`witnessEvent` under `counterexampleP α` is exactly `etaSeq k`. -/
theorem posterior_counterexampleP_witnessEvent {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    posterior (counterexampleP α) witnessEvent (k + 1) (distinguishedPath k) = etaSeq k := by
  have h1α : 0 < 1 - α := sub_pos.2 hα.2
  have huS : ultrafilterCharge diagUltrafilter (shell k) = 0 :=
    ultrafilterCharge_shell isFree_diagUltrafilter k
  have huHS : ultrafilterCharge diagUltrafilter (witnessEvent ∩ shell k) = 0 := by
    rw [ultrafilterCharge_inter diagUltrafilter measurableSet_witnessEvent (measurableSet_shell k),
      huS, mul_zero]
  have hnu_eq : shellMeasure k (witnessEvent ∩ shell k) = 1 := by
    refine le_antisymm
      ((measure_mono inter_subset_right).trans_eq (shellMeasure_shell k)) ?_
    have hsub : shell k ⊆ (witnessEvent ∩ shell k) ∪ (distinguishedSet ∪ {limitPath}) := by
      intro ω hω
      by_cases hH : ω ∈ witnessEvent
      · exact Or.inl ⟨hH, hω⟩
      · rw [witnessEvent_def, mem_compl_iff, not_not] at hH
        exact Or.inr hH
    calc (1 : ℝ≥0∞) = shellMeasure k (shell k) := (shellMeasure_shell k).symm
      _ ≤ shellMeasure k ((witnessEvent ∩ shell k) ∪ (distinguishedSet ∪ {limitPath})) :=
          measure_mono hsub
      _ ≤ shellMeasure k (witnessEvent ∩ shell k) +
            shellMeasure k (distinguishedSet ∪ {limitPath}) := measure_union_le _ _
      _ = shellMeasure k (witnessEvent ∩ shell k) := by
          rw [shellMeasure_distinguishedSet_union_limitPath k, add_zero]
  have hCA_HS : counterexampleCA.real (witnessEvent ∩ shell k) = shellWeight k * etaSeq k := by
    rw [counterexampleCA_def,
      caComponent_apply_real etaSeq_mem_Ioo
        (measurableSet_witnessEvent.inter (measurableSet_shell k)),
      tsum_eq_single k]
    · have hnot : distinguishedPath k ∉ witnessEvent ∩ shell k :=
        fun h ↦ distinguishedPath_notMem_witnessEvent k h.1
      rw [indicator_of_notMem hnot, mul_zero, zero_add, measureReal_def, hnu_eq,
        ENNReal.toReal_one, mul_one]
    · intro j hjk
      have hnot : distinguishedPath j ∉ witnessEvent ∩ shell k :=
        fun h ↦ distinguishedPath_notMem_witnessEvent j h.1
      have hnu0 : shellMeasure j (witnessEvent ∩ shell k) = 0 :=
        measure_mono_null inter_subset_right (shellMeasure_shell_of_ne hjk)
      rw [indicator_of_notMem hnot, mul_zero, zero_add, measureReal_def, hnu0,
        ENNReal.toReal_zero, mul_zero]
  have hCA_S : counterexampleCA.real (shell k) = shellWeight k := by
    rw [counterexampleCA_def]
    exact caComponent_shell etaSeq_mem_Ioo k
  rw [posterior_def, cylinder_distinguishedPath_succ k, counterexampleP_def,
    mixedCharge_apply diagUltrafilter counterexampleCA α
      (measurableSet_witnessEvent.inter (measurableSet_shell k)),
    mixedCharge_apply diagUltrafilter counterexampleCA α (measurableSet_shell k),
    huHS, huS, mul_zero, zero_add, zero_add, hCA_HS, hCA_S]
  field_simp [h1α.ne', (shellWeight_pos k).ne']

/-- For `α ∈ (0, 1)`, the posteriors of `counterexampleP α` for `witnessEvent` do not converge
almost uniformly to `1_{witnessEvent}`. -/
theorem not_convergesAlmostUniformlyFor_counterexampleP_witnessEvent {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ConvergesAlmostUniformlyFor (counterexampleP α) witnessEvent := by
  intro hau
  rw [convergesAlmostUniformlyFor_iff, tendstoAlmostUniformly_iff] at hau
  obtain ⟨E, hE, hPE, hunif⟩ := hau (α / 2) (half_pos hα.1)
  have huE0 : ultrafilterCharge diagUltrafilter E = 0 := by
    refine (ultrafilterCharge_eq_zero_or_one diagUltrafilter E).resolve_right fun huE1 ↦ ?_
    rw [counterexampleP_def, mixedCharge_apply diagUltrafilter counterexampleCA α hE,
      huE1, mul_one] at hPE
    have hnn : 0 ≤ (1 - α) * counterexampleCA.real E :=
      mul_nonneg (sub_nonneg.2 hα.2.le) measureReal_nonneg
    linarith [hα.1]
  have hE_notMem : {k : ℕ | distinguishedPath k ∈ E} ∉ diagUltrafilter := fun hmem ↦ by
    have h1 := ultrafilterCharge_apply_of_mem diagUltrafilter hE hmem
    linarith
  let K : Set ℕ := {k : ℕ | distinguishedPath k ∉ E}
  have hK_mem : K ∈ diagUltrafilter := by
    have hEq : K = {k : ℕ | distinguishedPath k ∈ E}ᶜ := rfl
    rw [hEq]
    exact Ultrafilter.compl_mem_iff_notMem.2 hE_notMem
  have hconv : ConvergesToZeroAlong etaSeq K := by
    rw [convergesToZeroAlong_iff]
    intro r hr
    obtain ⟨N, hN⟩ := hunif r hr
    refine ⟨N, fun k hkK hNk ↦ ?_⟩
    have hlt := hN (k + 1) (by omega) (distinguishedPath k) hkK
    rw [posterior_counterexampleP_witnessEvent hα k,
      indicator_of_notMem (distinguishedPath_notMem_witnessEvent k), sub_zero,
      abs_of_pos (etaSeq_mem_Ioo k).1] at hlt
    exact hlt
  exact not_exists_mem_ultrafilter_convergesToZeroAlong diagUltrafilter_le_blockFilter
    ⟨K, hK_mem, hconv⟩

/-- For `α ∈ (0, 1)`, the posteriors of `counterexampleP α` do not converge almost uniformly to
the truth. -/
theorem not_convergesAlmostUniformly_counterexampleP {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ConvergesAlmostUniformly (counterexampleP α) :=
  fun hau ↦ not_convergesAlmostUniformlyFor_counterexampleP_witnessEvent hα
    (hau witnessEvent measurableSet_witnessEvent)

end NotAlmostUniform

/-! ### 6. Almost-sure convergence forced by CHT -/

section AlmostSure

/-- Within the mixed-charge family `P' = α u_V + (1 - α) μ₀` (with free `V`, `μ₀ {limitPath} = 0`,
`α ∈ (0, 1)`, and positive cylinders), CHT alone implies almost-sure convergence of posteriors to
the truth for every Borel event. -/
theorem convergesAlmostSurely_of_hasCHT_mixedCharge {V : Ultrafilter ℕ} (hV : V.IsFree)
    (μ₀ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ₀]
    (hμ₀z : μ₀ {limitPath} = 0) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hpos : HasPositiveCylinders (mixedCharge V μ₀ α))
    (hcht : HasCHT (mixedCharge V μ₀ α)) :
    ConvergesAlmostSurely (mixedCharge V μ₀ α) := by
  let P' := mixedCharge V μ₀ α
  let R' := companionMeasure μ₀ α
  have : IsProbabilityMeasure R' := isProbabilityMeasure_companionMeasure μ₀ hα
  have hJ_mem : {k : ℕ | 0 < μ₀ {distinguishedPath k}} ∈ V := by
    by_contra hnot
    have hJ₀ : {k : ℕ | μ₀ {distinguishedPath k} = 0} ∈ V := by
      have hEq : {k : ℕ | μ₀ {distinguishedPath k} = 0} =
          {k : ℕ | 0 < μ₀ {distinguishedPath k}}ᶜ := by
        ext k; simp [pos_iff_ne_zero]
      rw [hEq]
      exact Ultrafilter.compl_mem_iff_notMem.2 hnot
    exact not_hasCHT_of_no_atoms hV μ₀ hα hpos hJ₀ hcht
  have hR'pos : ∀ (ω : ℕ → Bool) (n : ℕ), 0 < R' (PiNat.cylinder ω n) := by
    intro ω n
    have hreal_pos : 0 < R'.real (PiNat.cylinder ω n) := by
      rw [← mixedCharge_eq_companion_of_isClopen hV μ₀ hα (isClopen_cylinder ω n)]
      exact hpos ω n
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hreal_pos
    exact lt_irrefl 0 hreal_pos
  intro A hA
  let Asharp := sharpEvent V A
  have hAsharp : MeasurableSet Asharp := measurableSet_sharpEvent V hA
  have hpost_eq : ∀ n ω, posterior P' A n ω =
      posterior (BoundedCharge.ofMeasure R') Asharp n ω := fun n ω ↦ by
    rw [posterior_ofMeasure R' hAsharp n ω]
    exact posterior_mixedCharge_eq_companion hV μ₀ hμ₀z hα hA n ω
  let N_A : Set (ℕ → Bool) := (convergenceSet (BoundedCharge.ofMeasure R') Asharp)ᶜ
  have hN_A_meas : MeasurableSet N_A :=
    (measurableSet_convergenceSet (BoundedCharge.ofMeasure R') hAsharp).compl
  have hR'N_A : R' N_A = 0 := by
    have hlevy := tendsto_ae_measure_posterior R' hR'pos hAsharp
    rw [ae_iff] at hlevy
    have hEq : N_A = {ω : ℕ → Bool |
        ¬ Tendsto (fun n ↦ R'.real (Asharp ∩ PiNat.cylinder ω n) / R'.real (PiNat.cylinder ω n))
          atTop (𝓝 (Asharp.indicator (1 : (ℕ → Bool) → ℝ) ω))} := by
      ext ω
      simp only [N_A, mem_compl_iff, mem_convergenceSet_iff, mem_ofPred_eq,
        posterior_ofMeasure R' hAsharp]
    rwa [hEq]
  have hR'N_A_real : R'.real N_A = 0 := by rw [measureReal_def, hR'N_A, ENNReal.toReal_zero]
  have hJ_disj : ∀ k, 0 < μ₀ {distinguishedPath k} → distinguishedPath k ∉ N_A := by
    intro k hk hmem
    have hμk_pos : 0 < μ₀.real {distinguishedPath k} :=
      ENNReal.toReal_pos hk.ne' (measure_ne_top _ _)
    have hR'k_pos : 0 < R'.real {distinguishedPath k} := by
      rw [companionMeasure_apply_real μ₀ hα (measurableSet_singleton _),
        indicator_of_notMem (by simpa [eq_comm] using distinguishedPath_ne_limitPath k),
        mul_zero, zero_add]
      exact mul_pos (sub_pos.2 hα.2) hμk_pos
    have hle : R'.real {distinguishedPath k} ≤ R'.real N_A :=
      measureReal_mono (Set.singleton_subset_iff.2 hmem) (measure_ne_top _ _)
    linarith
  have huN_A : ultrafilterCharge V N_A = 0 := by
    refine ultrafilterCharge_apply_of_notMem V fun hmem ↦ ?_
    have hdisj : Disjoint {k : ℕ | 0 < μ₀ {distinguishedPath k}}
        {k : ℕ | distinguishedPath k ∈ N_A} :=
      Set.disjoint_left.2 fun k hk1 hk2 ↦ hJ_disj k hk1 hk2
    exact V.empty_notMem (hdisj.inter_eq ▸ Filter.inter_mem hJ_mem hmem)
  have hμ₀N_A : μ₀.real N_A = 0 := by
    rw [companionMeasure_apply_real μ₀ hα hN_A_meas] at hR'N_A_real
    have h1 : 0 ≤ α * N_A.indicator (1 : (ℕ → Bool) → ℝ) limitPath :=
      mul_nonneg hα.1.le (by by_cases h : limitPath ∈ N_A <;> simp [h])
    have h2 : 0 ≤ (1 - α) * μ₀.real N_A :=
      mul_nonneg (sub_nonneg.2 hα.2.le) measureReal_nonneg
    have hprod : (1 - α) * μ₀.real N_A = 0 := by linarith
    exact (mul_eq_zero.1 hprod).resolve_left (sub_pos.2 hα.2).ne'
  have hP'N_A : P' N_A = 0 := by
    rw [mixedCharge_apply V μ₀ α hN_A_meas, huN_A, hμ₀N_A, mul_zero, mul_zero, add_zero]
  have hP'z : P' {limitPath} = 0 := by
    rw [mixedCharge_apply V μ₀ α (measurableSet_singleton _),
      ultrafilterCharge_singleton_limitPath V, measureReal_def, hμ₀z, ENNReal.toReal_zero,
      mul_zero, mul_zero, add_zero]
  have hP'union : P' (N_A ∪ {limitPath}) = 0 := by
    have hP'prob := isProbabilityCharge_mixedCharge V μ₀ hα
    refine le_antisymm ?_ (P'.nonneg_apply hP'prob.1 _)
    calc P' (N_A ∪ {limitPath}) ≤ P' N_A + P' {limitPath} :=
          apply_union_le_of_isProbabilityCharge hP'prob hN_A_meas (measurableSet_singleton _)
      _ = 0 := by rw [hP'N_A, hP'z, add_zero]
  refine (convergesAlmostSurelyFor_iff_exists_null
    (isProbabilityCharge_mixedCharge V μ₀ hα) hA).2
    ⟨N_A ∪ {limitPath}, hN_A_meas.union (measurableSet_singleton _), hP'union, fun ω hω ↦ ?_⟩
  have hωN : ω ∉ N_A := fun h ↦ hω (Or.inl h)
  have hωz : ω ≠ limitPath := fun h ↦ hω (Or.inr h)
  have hconv' : Tendsto (fun n ↦ posterior P' A n ω) atTop
      (𝓝 (Asharp.indicator (1 : (ℕ → Bool) → ℝ) ω)) := by
    have hmem : ω ∈ convergenceSet (BoundedCharge.ofMeasure R') Asharp := not_not.1 hωN
    rw [mem_convergenceSet_iff] at hmem
    exact hmem.congr fun n ↦ (hpost_eq n ω).symm
  have hind_eq : Asharp.indicator (1 : (ℕ → Bool) → ℝ) ω = A.indicator (1 : (ℕ → Bool) → ℝ) ω := by
    have hiff : ω ∈ A ↔ ω ∈ Asharp := by
      constructor
      · intro hωA
        by_contra hnot
        exact hωz (symmDiff_sharpEvent_subset V A (Or.inl ⟨hωA, hnot⟩))
      · intro hωAsharp
        by_contra hnot
        exact hωz (symmDiff_sharpEvent_subset V A (Or.inr ⟨hωAsharp, hnot⟩))
    by_cases hωA : ω ∈ A
    · rw [indicator_of_mem (hiff.1 hωA), indicator_of_mem hωA]
    · rw [indicator_of_notMem (mt hiff.2 hωA), indicator_of_notMem hωA]
  rwa [hind_eq] at hconv'

/-- For `α ∈ (0, 1)`, the posteriors of `counterexampleP α` converge almost surely to the truth
for every Borel event. -/
theorem convergesAlmostSurely_counterexampleP {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ConvergesAlmostSurely (counterexampleP α) := by
  rw [counterexampleP_def]
  exact convergesAlmostSurely_of_hasCHT_mixedCharge isFree_diagUltrafilter
    counterexampleCA (caComponent_singleton_limitPath etaSeq_mem_Ioo) hα
    (hasPositiveCylinders_counterexampleP hα) (hasCHT_counterexampleP hα)

end AlmostSure

/-! ### 7. Refutation of the characterization -/

section Refutation

/-- There exists a merely finitely additive Borel probability charge on Cantor space with positive
cylinders, the clopen approximation property, and CHT whose posteriors fail to converge almost
uniformly to the truth while still converging almost surely to the truth. -/
theorem exists_counterexample_nielsen_thm2 :
    ∃ P : BoundedCharge (ℕ → Bool),
      IsMerelyFinitelyAdditive P ∧
      HasPositiveCylinders P ∧
      HasApproximation P ∧
      HasCHT P ∧
      ¬ ConvergesAlmostUniformly P ∧
      ConvergesAlmostSurely P := by
  have hα : ((1 : ℝ) / 2) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨counterexampleP (1 / 2),
    isMerelyFinitelyAdditive_counterexampleP hα,
    hasPositiveCylinders_counterexampleP hα,
    hasApproximation_counterexampleP hα,
    hasCHT_counterexampleP hα,
    not_convergesAlmostUniformly_counterexampleP hα,
    convergesAlmostSurely_counterexampleP hα⟩

end Refutation

end Papers.arxiv_2609_20683
