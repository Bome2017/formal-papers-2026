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

public import Papers.arxiv_2609_20683.Convergence

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.Probability.Martingale.Convergence

/-!
# Necessity of Approximation and CHT, Standard Measure Facts, and Quantifier Order

Formalizes under standard Lean axioms the tail-control lemma for almost-uniform convergence under
finite additivity, the necessity direction of the characterization (almost-uniform convergence
implies both the clopen approximation property and CHT), the countably additive facts on Cantor
space (Lévy's upward theorem for cylinder posteriors, Egorov's theorem, Borel regularity, and
clopen approximation), and the weaker quantifier-order conclusion delivered by the published
sufficiency argument.

## Main declarations

- `tailExceedEvent`, `mem_tailExceedEvent_iff`, `tailExceedEvent_eq_iSup_ennreal`,
  `measurableSet_tailExceedEvent`, `tendsto_tailExceedEvent_of_tendstoAlmostUniformly`,
  `tendsto_iSup_ennreal_of_tendstoAlmostUniformly`: tail exceedance events and vanishing tail
  probabilities under almost-uniform convergence.
- `hasApproximation_of_convergesAlmostUniformly`, `hasCHT_of_convergesAlmostUniformly`,
  `hasApproximation_and_hasCHT_of_convergesAlmostUniformly`: necessity of approximation and CHT.
- `tendsto_ae_measure_posterior`, `exists_tendstoUniformlyOn_of_ae_tendsto`: Lévy's upward theorem
  for elementary posteriors and Egorov's theorem on Cantor space.
- `exists_isClosed_isOpen_sdiff_lt`, `exists_isClopen_symmDiff_lt`: Borel regularity and clopen
  approximation for countably additive probability measures on Cantor space.
- `weakQuantifier_of_hasApproximation_and_hasCHT`: the weaker `∀ ε ∀ δ ∃ E ∃ N` convergence
  estimate obtained from approximation and CHT.

## Source correspondence

Corresponds to Sections 3 and 4 of
`arXiv:2609.20683` (`main.tex`):
- : `tailExceedEvent`, `tailExceedEvent_eq_iSup_ennreal`,
  `measurableSet_tailExceedEvent`, `tendsto_tailExceedEvent_of_tendstoAlmostUniformly`,
  `tendsto_iSup_ennreal_of_tendstoAlmostUniformly`.
- : `hasApproximation_of_convergesAlmostUniformly`,
  `hasCHT_of_convergesAlmostUniformly`,
  `hasApproximation_and_hasCHT_of_convergesAlmostUniformly`.
- : `tendsto_ae_measure_posterior`,
  `exists_tendstoUniformlyOn_of_ae_tendsto`.
- : `exists_isClosed_isOpen_sdiff_lt`.
- : `exists_isClopen_symmDiff_lt`.
- : `weakQuantifier_of_hasApproximation_and_hasCHT`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open PaperLib.MeasureTheory (BoundedCharge)
open scoped ENNReal Function symmDiff

namespace Papers.arxiv_2609_20683

/-! ### 1. Tail control from almost-uniform convergence -/

section TailControl

/-- The tail exceedance event `{ω | ∃ m ≥ n, r < |f m ω - g ω|}` that the error exceeds `r` at
some time `m ≥ n`. -/
def tailExceedEvent (f : ℕ → (ℕ → Bool) → ℝ) (g : (ℕ → Bool) → ℝ) (n : ℕ) (r : ℝ) :
    Set (ℕ → Bool) :=
  {ω : ℕ → Bool | ∃ m ≥ n, r < |f m ω - g ω|}

/-- Membership characterization for `tailExceedEvent`. -/
@[simp]
theorem mem_tailExceedEvent_iff {f : ℕ → (ℕ → Bool) → ℝ} {g : (ℕ → Bool) → ℝ} {n : ℕ} {r : ℝ}
    {ω : ℕ → Bool} :
    ω ∈ tailExceedEvent f g n r ↔ ∃ m ≥ n, r < |f m ω - g ω| := Iff.rfl

/-- For `r > 0`, `tailExceedEvent f g n r` coincides with the `ℝ≥0∞`-supremum exceedance event
`{ω | ENNReal.ofReal r < ⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal |f m ω - g ω|}`. -/
theorem tailExceedEvent_eq_iSup_ennreal {f : ℕ → (ℕ → Bool) → ℝ} {g : (ℕ → Bool) → ℝ}
    {n : ℕ} {r : ℝ} (hr : 0 < r) :
    tailExceedEvent f g n r =
      {ω : ℕ → Bool |
        ENNReal.ofReal r < ⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal |f m ω - g ω|} := by
  ext ω
  simp only [mem_tailExceedEvent_iff, mem_ofPred_eq, lt_iSup_iff]
  constructor
  · rintro ⟨m, hmn, hlt⟩
    exact ⟨m, hmn, (ENNReal.ofReal_lt_ofReal_iff (lt_trans hr hlt)).2 hlt⟩
  · rintro ⟨m, hmn, hlt⟩
    have hpos : 0 < |f m ω - g ω| := by
      by_contra hle
      push Not at hle
      rw [ENNReal.ofReal_of_nonpos hle] at hlt
      exact not_lt_bot hlt
    exact ⟨m, hmn, (ENNReal.ofReal_lt_ofReal_iff hpos).1 hlt⟩

/-- If each `f m` and `g` are Borel measurable, then `tailExceedEvent f g n r` is Borel
measurable. -/
theorem measurableSet_tailExceedEvent {f : ℕ → (ℕ → Bool) → ℝ} {g : (ℕ → Bool) → ℝ}
    (hf : ∀ m, Measurable (f m)) (hg : Measurable g) (n : ℕ) (r : ℝ) :
    MeasurableSet (tailExceedEvent f g n r) := by
  have hEq : tailExceedEvent f g n r =
      ⋃ (m : ℕ) (_ : n ≤ m), {ω : ℕ → Bool | r < |f m ω - g ω|} := by
    ext ω
    simp only [mem_tailExceedEvent_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [hEq]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact (continuous_abs.measurable.comp ((hf m).sub hg)) measurableSet_Ioi

/-- Under almost-uniform convergence of Borel functions `f_n → g` with respect to a probability
charge `P`, the tail exceedance probabilities `P (tailExceedEvent f g n r)` converge to `0` for
every `r > 0`. -/
theorem tendsto_tailExceedEvent_of_tendstoAlmostUniformly {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) {f : ℕ → (ℕ → Bool) → ℝ} {g : (ℕ → Bool) → ℝ}
    (hf : ∀ m, Measurable (f m)) (hg : Measurable g)
    (hau : TendstoAlmostUniformly P f g) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ P (tailExceedEvent f g n r)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro γ hγ
  obtain ⟨E, hE, hPE, hunif⟩ := hau γ hγ
  obtain ⟨N, hN⟩ := hunif r hr
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub : tailExceedEvent f g n r ⊆ E := by
    intro ω ⟨m, hmn, hlt⟩
    by_contra hωE
    linarith [hN m (le_trans hn hmn) ω hωE]
  have hle : P (tailExceedEvent f g n r) ≤ P E :=
    mono_of_isProbabilityCharge hP (measurableSet_tailExceedEvent hf hg n r) hE hsub
  have h0 : 0 ≤ P (tailExceedEvent f g n r) := P.nonneg_apply hP.1 _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact lt_of_le_of_lt hle hPE

/-- Supremum formulation of tail control under almost-uniform convergence: for every `r > 0`,
`P {ω | ENNReal.ofReal r < ⨆ m ≥ n, ENNReal.ofReal |f m ω - g ω|} → 0` as `n → ∞`. -/
theorem tendsto_iSup_ennreal_of_tendstoAlmostUniformly {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) {f : ℕ → (ℕ → Bool) → ℝ} {g : (ℕ → Bool) → ℝ}
    (hf : ∀ m, Measurable (f m)) (hg : Measurable g)
    (hau : TendstoAlmostUniformly P f g) {r : ℝ} (hr : 0 < r) :
    Tendsto
      (fun n ↦ P {ω : ℕ → Bool |
        ENNReal.ofReal r < ⨆ (m : ℕ) (_ : n ≤ m), ENNReal.ofReal |f m ω - g ω|})
      atTop (𝓝 0) := by
  simp_rw [← tailExceedEvent_eq_iSup_ennreal hr]
  exact tendsto_tailExceedEvent_of_tendstoAlmostUniformly hP hf hg hau hr

end TailControl

/-! ### 2. Necessity of approximation and CHT -/

section Necessity

/-- Almost-uniform convergence of posteriors to the truth implies the clopen approximation
property. -/
theorem hasApproximation_of_convergesAlmostUniformly {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) (hpos : HasPositiveCylinders P)
    (hau : ConvergesAlmostUniformly P) : HasApproximation P := by
  intro A hA ε hε
  let indA : (ℕ → Bool) → ℝ := A.indicator (1 : (ℕ → Bool) → ℝ)
  have hindA : Measurable indA := measurable_const.indicator hA
  have htail := tendsto_tailExceedEvent_of_tendstoAlmostUniformly hP
    (fun m ↦ measurable_posterior P A m) hindA (hau A hA) (r := (1 : ℝ) / 3) (by norm_num)
  rw [Metric.tendsto_atTop] at htail
  obtain ⟨N, hN⟩ := htail ε hε
  let B : Set (ℕ → Bool) := {ω : ℕ → Bool | (1 : ℝ) / 2 ≤ posterior P A N ω}
  have hBclopen : IsClopen B :=
    isClopen_le_of_const_on_cylinder (fun _ _ h ↦ posterior_const_on_cylinder P A N h) _
  have hsub : A ∆ B ⊆ tailExceedEvent (posterior P A) indA N (1 / 3) := by
    intro ω hω
    refine ⟨N, le_rfl, ?_⟩
    rcases hω with ⟨hωA, hωB⟩ | ⟨hωB, hωA⟩
    · simp only [B, mem_ofPred_eq, not_le] at hωB
      have hcompl : posterior P Aᶜ N ω = 1 - posterior P A N ω := posterior_compl hpos hA N ω
      have h1 : indA ω = 1 := by simp [indA, hωA]
      rw [h1, show posterior P A N ω - 1 = -posterior P Aᶜ N ω by linarith,
        abs_neg, abs_of_pos (by linarith)]
      linarith
    · simp only [B, mem_ofPred_eq] at hωB
      have h0 : indA ω = 0 := by simp [indA, hωA]
      rw [h0, sub_zero, abs_of_nonneg (by linarith)]
      linarith
  have hle : P (A ∆ B) ≤ P (tailExceedEvent (posterior P A) indA N (1 / 3)) :=
    mono_of_isProbabilityCharge hP (hA.symmDiff hBclopen.isOpen.measurableSet)
      (measurableSet_tailExceedEvent (fun m ↦ measurable_posterior P A m) hindA N (1 / 3)) hsub
  have hlt : P (tailExceedEvent (posterior P A) indA N (1 / 3)) < ε := by
    have h0 : 0 ≤ P (tailExceedEvent (posterior P A) indA N (1 / 3)) := P.nonneg_apply hP.1 _
    have h := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at h
    exact h
  exact ⟨B, hBclopen, lt_of_le_of_lt hle hlt⟩

/-- Finite-additivity splitting of `P (B ∩ ⋃ k, D k)` into its first `N` summands plus the tail
`P (B ∩ ⋃ k ≥ N, D k)`. -/
private theorem apply_inter_iUnion_firstHitEvent_split {P : BoundedCharge (ℕ → Bool)}
    {A B : Set (ℕ → Bool)} (hB : MeasurableSet B) (δ : ℝ) (N : ℕ) :
    P (B ∩ ⋃ k : ℕ, firstHitEvent P A δ k) =
      (∑ k ∈ Finset.range N, P (B ∩ firstHitEvent P A δ k)) +
        P (B ∩ ⋃ (k : ℕ) (_ : N ≤ k), firstHitEvent P A δ k) := by
  let D := firstHitEvent P A δ
  have hD : ∀ k, MeasurableSet (D k) := fun k ↦ measurableSet_firstHitEvent P A δ k
  have hdisjD : Pairwise (Disjoint on D) := pairwise_disjoint_firstHitEvent P A δ
  have hhead_meas : MeasurableSet (⋃ k ∈ Finset.range N, B ∩ D k) :=
    (Finset.finite_toSet (Finset.range N)).measurableSet_biUnion fun k _ ↦ hB.inter (hD k)
  have htail_meas : MeasurableSet (B ∩ ⋃ (k : ℕ) (_ : N ≤ k), D k) :=
    hB.inter (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hD k)
  have hunion : B ∩ (⋃ k : ℕ, D k) =
      (⋃ k ∈ Finset.range N, B ∩ D k) ∪ (B ∩ ⋃ (k : ℕ) (_ : N ≤ k), D k) := by
    ext ω
    simp only [mem_inter_iff, mem_iUnion, mem_union, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨hωB, k, hωk⟩ ↦ if hk : k < N then Or.inl ⟨k, hk, hωB, hωk⟩
        else Or.inr ⟨hωB, k, Nat.le_of_not_lt hk, hωk⟩,
      fun h ↦ h.elim (fun ⟨k, _, hωB, hωk⟩ ↦ ⟨hωB, k, hωk⟩)
        (fun ⟨hωB, k, _, hωk⟩ ↦ ⟨hωB, k, hωk⟩)⟩
  have hdisj_ht :
      Disjoint (⋃ k ∈ Finset.range N, B ∩ D k) (B ∩ ⋃ (k : ℕ) (_ : N ≤ k), D k) := by
    refine Set.disjoint_left.2 fun ω h1 h2 ↦ ?_
    simp only [mem_iUnion, Finset.mem_range, mem_inter_iff, exists_prop] at h1 h2
    rcases h1 with ⟨k₁, hk₁, _, hω₁⟩
    rcases h2 with ⟨_, k₂, hk₂, hω₂⟩
    exact Set.disjoint_left.1 (hdisjD (by omega)) hω₁ hω₂
  have hpw : (Finset.range N : Set ℕ).PairwiseDisjoint (fun k ↦ B ∩ D k) :=
    fun _ _ _ _ hne ↦ (hdisjD hne).mono inter_subset_right inter_subset_right
  rw [hunion, P.apply_union hhead_meas htail_meas hdisj_ht,
    P.apply_biUnion_finset (Finset.range N) (fun k _ ↦ hB.inter (hD k)) hpw]

/-- If the tail probabilities `P (B ∩ ⋃ k ≥ N, D k)` vanish as `N → ∞`, then the series
`∑ k, P (B ∩ D k)` sums to `P (B ∩ ⋃ k, D k)`. -/
private theorem hasSum_inter_firstHitEvent_of_tendsto_tail {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) {A B : Set (ℕ → Bool)} (hB : MeasurableSet B) {δ : ℝ}
    (htail : Tendsto (fun N ↦ P (B ∩ ⋃ (k : ℕ) (_ : N ≤ k), firstHitEvent P A δ k)) atTop (𝓝 0)) :
    HasSum (fun k ↦ P (B ∩ firstHitEvent P A δ k)) (P (B ∩ ⋃ k : ℕ, firstHitEvent P A δ k)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ P.nonneg_apply hP.1 _)]
  have hEq : (fun N ↦ ∑ k ∈ Finset.range N, P (B ∩ firstHitEvent P A δ k)) =
      fun N ↦ P (B ∩ ⋃ k : ℕ, firstHitEvent P A δ k) -
        P (B ∩ ⋃ (k : ℕ) (_ : N ≤ k), firstHitEvent P A δ k) := by
    ext N
    linarith [apply_inter_iUnion_firstHitEvent_split (P := P) (A := A) hB δ N]
  rw [hEq]
  simpa using tendsto_const_nhds.sub htail

/-- Almost-uniform convergence of posteriors to the truth implies countable additivity on
conditional hitting times (CHT). -/
theorem hasCHT_of_convergesAlmostUniformly {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) (hpos : HasPositiveCylinders P)
    (hau : ConvergesAlmostUniformly P) : HasCHT P := by
  intro A hA δ hδ
  let indA : (ℕ → Bool) → ℝ := A.indicator (1 : (ℕ → Bool) → ℝ)
  have hindA : Measurable indA := measurable_const.indicator hA
  have hD : ∀ k, MeasurableSet (firstHitEvent P A δ k) :=
    fun k ↦ measurableSet_firstHitEvent P A δ k
  have hDall : MeasurableSet (⋃ k : ℕ, firstHitEvent P A δ k) := MeasurableSet.iUnion hD
  have htailA : Tendsto
      (fun N ↦ P (A ∩ ⋃ (k : ℕ) (_ : N ≤ k), firstHitEvent P A δ k)) atTop (𝓝 0) := by
    have hlim := tendsto_tailExceedEvent_of_tendstoAlmostUniformly hP
      (fun m ↦ measurable_posterior P A m) hindA (hau A hA) (r := (1 - δ) / 2)
      (by linarith [hδ.2])
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ P.nonneg_apply hP.1 _) ?_ hlim
    refine (eventually_ge_atTop 1).mono fun N hN ↦ mono_of_isProbabilityCharge hP
      (hA.inter (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hD k))
      (measurableSet_tailExceedEvent (fun m ↦ measurable_posterior P A m) hindA N
        ((1 - δ) / 2)) ?_
    rintro ω ⟨hωA, hωtail⟩
    simp only [mem_iUnion, exists_prop] at hωtail
    rcases hωtail with ⟨k, hNk, hωk⟩
    have hnot : ω ∉ hitEvent P A δ N := by
      have hEq : N - 1 + 1 = N := by omega
      exact hEq ▸ (mem_firstHitEvent_iff.1 hωk).2 (N - 1) (by omega)
    simp only [mem_hitEvent_iff, not_lt] at hnot
    refine ⟨N, le_rfl, ?_⟩
    have hcompl : posterior P Aᶜ N ω = 1 - posterior P A N ω := posterior_compl hpos hA N ω
    have h1 : indA ω = 1 := by simp [indA, hωA]
    rw [h1, show posterior P A N ω - 1 = -posterior P Aᶜ N ω by linarith,
      abs_neg, abs_of_pos (by linarith [hδ.2])]
    linarith [hδ.2]
  have htailAc : Tendsto
      (fun N ↦ P (Aᶜ ∩ ⋃ (k : ℕ) (_ : N ≤ k), firstHitEvent P A δ k)) atTop (𝓝 0) := by
    have hlim := tendsto_tailExceedEvent_of_tendstoAlmostUniformly hP
      (fun m ↦ measurable_posterior P A m) hindA (hau A hA) hδ.1
    refine squeeze_zero (fun _ ↦ P.nonneg_apply hP.1 _) (fun N ↦ ?_) hlim
    refine mono_of_isProbabilityCharge hP
      (hA.compl.inter (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hD k))
      (measurableSet_tailExceedEvent (fun m ↦ measurable_posterior P A m) hindA N δ) ?_
    rintro ω ⟨hωAc, hωtail⟩
    simp only [mem_iUnion, exists_prop] at hωtail
    rcases hωtail with ⟨k, hNk, hωk⟩
    have hhit : δ < posterior P A (k + 1) ω := (mem_firstHitEvent_iff.1 hωk).1
    refine ⟨k + 1, by omega, ?_⟩
    have h0 : indA ω = 0 := Set.indicator_of_notMem hωAc _
    rw [h0, sub_zero, abs_of_pos (lt_trans hδ.1 hhit)]
    exact hhit
  have hsplit : ∀ S : Set (ℕ → Bool), MeasurableSet S → P (A ∩ S) + P (Aᶜ ∩ S) = P S := by
    intro S hS
    have hdisj : Disjoint (A ∩ S) (Aᶜ ∩ S) :=
      disjoint_compl_right.mono inter_subset_left inter_subset_left
    have hunion : (A ∩ S) ∪ (Aᶜ ∩ S) = S := by
      rw [← union_inter_distrib_right, union_compl_self, univ_inter]
    rw [← P.apply_union (hA.inter hS) (hA.compl.inter hS) hdisj, hunion]
  have hsum := (hasSum_inter_firstHitEvent_of_tendsto_tail hP hA htailA).add
    (hasSum_inter_firstHitEvent_of_tendsto_tail hP hA.compl htailAc)
  simpa only [hsplit _ (hD _), hsplit _ hDall] using hsum

/-- A probability charge with positive cylinders whose posteriors converge to the truth almost
uniformly satisfies both the clopen approximation property and CHT. -/
theorem hasApproximation_and_hasCHT_of_convergesAlmostUniformly {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) (hpos : HasPositiveCylinders P)
    (hau : ConvergesAlmostUniformly P) : HasApproximation P ∧ HasCHT P :=
  ⟨hasApproximation_of_convergesAlmostUniformly hP hpos hau,
    hasCHT_of_convergesAlmostUniformly hP hpos hau⟩

end Necessity

/-! ### 3. Countably additive facts: Lévy, Egorov, regularity, and clopen approximation -/

section StandardMeasureFacts

/-- Every `cylinderMeasurableSpace Bool n`-measurable set decomposes as a finite disjoint union of
length-`n` word cylinders `PiNat.wordCylinder (List.ofFn t)`. -/
private theorem exists_finset_wordCylinder_of_cylinderMeasurableSpace {n : ℕ} {s : Set (ℕ → Bool)}
    (hs : MeasurableSet[cylinderMeasurableSpace Bool n] s) :
    ∃ I : Finset (Fin n → Bool),
      s = (⋃ t ∈ I, PiNat.wordCylinder (List.ofFn t)) ∧
      (I : Set (Fin n → Bool)).PairwiseDisjoint (fun t ↦ PiNat.wordCylinder (List.ofFn t)) := by
  rw [cylinderMeasurableSpace_eq_comap] at hs
  rcases hs with ⟨S, -, rfl⟩
  classical
  refine ⟨S.toFinset, ?_, ?_⟩
  · ext ω
    simp only [mem_preimage, mem_iUnion, Set.mem_toFinset, PiNat.mem_wordCylinder_iff,
      List.length_ofFn, List.getElem_ofFn]
    exact ⟨fun hω ↦ ⟨fun i : Fin n ↦ ω i.1, hω, fun _ _ ↦ rfl⟩,
      fun ⟨t, ht, hω⟩ ↦ by rwa [show (fun i : Fin n ↦ ω i.1) = t from funext fun i ↦ hω i.1 i.2]⟩
  · intro t₁ _ t₂ _ hne
    refine Set.disjoint_left.2 fun ω h₁ h₂ ↦ hne (funext fun i ↦ ?_)
    have h1 := PiNat.mem_wordCylinder_iff.1 h₁ i.1 (by simp)
    have h2 := PiNat.mem_wordCylinder_iff.1 h₂ i.1 (by simp)
    simp only [List.getElem_ofFn] at h1 h2
    exact h1.symm.trans h2

/-- Elementary conditional probability on length-`n` cylinders agrees a.e. with the conditional
expectation of `1_B` given `cylinderFiltration Bool n`. -/
private theorem measure_posterior_ae_eq_condExp (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hpos : ∀ (ω : ℕ → Bool) (n : ℕ), 0 < μ (PiNat.cylinder ω n))
    {B : Set (ℕ → Bool)} (hB : MeasurableSet B) (n : ℕ) :
    (fun ω ↦ μ.real (B ∩ PiNat.cylinder ω n) / μ.real (PiNat.cylinder ω n)) =ᵐ[μ]
      μ[B.indicator (1 : (ℕ → Bool) → ℝ) | cylinderFiltration Bool n] := by
  let p : (ℕ → Bool) → ℝ :=
    fun ω ↦ μ.real (B ∩ PiNat.cylinder ω n) / μ.real (PiNat.cylinder ω n)
  let g : (ℕ → Bool) → ℝ := B.indicator (1 : (ℕ → Bool) → ℝ)
  have hp_eq : p = posterior (BoundedCharge.ofMeasure μ) B n := by
    ext ω; exact (posterior_ofMeasure μ hB n ω).symm
  have hp_meas : Measurable[cylinderFiltration Bool n] p := by
    rw [hp_eq, cylinderFiltration_apply]
    exact measurable_posterior_cylinderMeasurableSpace (BoundedCharge.ofMeasure μ) B n
  have hp_int : Integrable p μ := by
    refine Integrable.of_bound
      ((hp_meas.mono ((cylinderFiltration Bool).le n) le_rfl).aestronglyMeasurable) 1
      (Eventually.of_forall fun ω ↦ ?_)
    have hmem : p ω ∈ Set.Icc (0 : ℝ) 1 :=
      hp_eq ▸ posterior_mem_Icc (isProbabilityCharge_ofMeasure μ) hB n ω
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
    exact hmem.2
  have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).indicator hB
  have hcell : ∀ w : List Bool, w.length = n →
      ∫ ω in PiNat.wordCylinder w, p ω ∂μ = ∫ ω in PiNat.wordCylinder w, g ω ∂μ := by
    intro w hw
    have hconst : EqOn p (fun _ ↦ μ.real (B ∩ PiNat.wordCylinder w) /
        μ.real (PiNat.wordCylinder w)) (PiNat.wordCylinder w) := fun ω hω ↦ by
      simp only [p, show PiNat.cylinder ω n = PiNat.wordCylinder w from
        hw ▸ PiNat.cylinder_eq_wordCylinder hω]
    have hpos_w : 0 < μ (PiNat.wordCylinder w) := by
      have hEq : PiNat.cylinder (PiNat.prependWord w fun _ ↦ false) n = PiNat.wordCylinder w :=
        hw ▸ PiNat.cylinder_prependWord_length w (fun _ ↦ false)
      exact hEq ▸ hpos _ n
    have hreal_ne : μ.real (PiNat.wordCylinder w) ≠ 0 :=
      (ENNReal.toReal_pos hpos_w.ne' (measure_ne_top μ _)).ne'
    rw [setIntegral_congr_fun (PiNat.measurableSet_wordCylinder w) hconst, setIntegral_const,
      smul_eq_mul, mul_div_cancel₀ _ hreal_ne]
    simp only [g, setIntegral_indicator hB, Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one,
      Set.inter_comm]
  refine ae_eq_condExp_of_forall_setIntegral_eq ((cylinderFiltration Bool).le n) hg_int
    (fun _ _ _ ↦ hp_int.integrableOn) (fun s hs _ ↦ ?_)
    hp_meas.stronglyMeasurable.aestronglyMeasurable
  obtain ⟨I, hsEq, hpw⟩ := exists_finset_wordCylinder_of_cylinderMeasurableSpace hs
  rw [hsEq, integral_biUnion_finset I (fun _ _ ↦ PiNat.measurableSet_wordCylinder _) hpw
      (fun _ _ ↦ hp_int.integrableOn),
    integral_biUnion_finset I (fun _ _ ↦ PiNat.measurableSet_wordCylinder _) hpw
      (fun _ _ ↦ hg_int.integrableOn)]
  exact Finset.sum_congr rfl fun t _ ↦ hcell (List.ofFn t) (List.length_ofFn (f := t))

/-- Lévy's upward theorem for elementary posteriors on Cantor space: for any countably additive
probability measure `μ` assigning positive mass to every cylinder and any Borel set `B`, the
elementary ratios `μ(B ∩ [ω ↾ n]) / μ([ω ↾ n])` converge `μ`-a.e. to `1_B(ω)`. -/
theorem tendsto_ae_measure_posterior (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hpos : ∀ (ω : ℕ → Bool) (n : ℕ), 0 < μ (PiNat.cylinder ω n))
    {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n ↦ μ.real (B ∩ PiNat.cylinder ω n) / μ.real (PiNat.cylinder ω n))
      atTop (𝓝 (B.indicator (1 : (ℕ → Bool) → ℝ) ω)) := by
  let g : (ℕ → Bool) → ℝ := B.indicator (1 : (ℕ → Bool) → ℝ)
  have hg_int : Integrable g μ := (integrable_const (1 : ℝ)).indicator hB
  have hg_sup : StronglyMeasurable[⨆ n, cylinderFiltration Bool n] g := by
    rw [iSup_cylinderFiltration]
    exact stronglyMeasurable_const.indicator hB
  have hlevy := hg_int.tendsto_ae_condExp hg_sup
  have hae : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      μ.real (B ∩ PiNat.cylinder ω n) / μ.real (PiNat.cylinder ω n) =
        (μ[g | cylinderFiltration Bool n]) ω :=
    ae_all_iff.2 fun n ↦ measure_posterior_ae_eq_condExp μ hpos hB n
  filter_upwards [hae, hlevy] with ω hω hlim
  exact hlim.congr fun n ↦ (hω n).symm

/-- Egorov's theorem on Cantor space: if Borel measurable functions `f_n` converge `μ`-a.e. to `g`
under a probability measure `μ`, then for every `ρ > 0` there is a Borel set `E` with
`μ.real E < ρ` such that `f_n → g` uniformly on `Eᶜ`. -/
theorem exists_tendstoUniformlyOn_of_ae_tendsto (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    {f : ℕ → (ℕ → Bool) → ℝ} {g : (ℕ → Bool) → ℝ}
    (hf : ∀ n, Measurable (f n))
    (hfg : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ E : Set (ℕ → Bool), MeasurableSet E ∧ μ.real E < ρ ∧ TendstoUniformlyOn f g atTop Eᶜ := by
  obtain ⟨E, hE, hμE, hunif⟩ := MeasureTheory.tendstoUniformlyOn_of_ae_tendsto'
    (fun n ↦ (hf n).aestronglyMeasurable) hfg (ENNReal.ofReal_pos.2 (half_pos hρ))
  refine ⟨E, hE, ?_, hunif⟩
  have hle : μ.real E ≤ ρ / 2 := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (half_pos hρ).le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hμE
  linarith

/-- Every point of an open subset of Cantor space lies in a cylinder contained in that set. -/
theorem exists_cylinder_subset_of_isOpen {G : Set (ℕ → Bool)} (hG : IsOpen G) {x : ℕ → Bool}
    (hx : x ∈ G) : ∃ n : ℕ, PiNat.cylinder x n ⊆ G := by
  obtain ⟨n, hdisj⟩ := PiNat.exists_disjoint_cylinder hG.isClosed_compl (by simpa using hx)
  exact ⟨n, Set.disjoint_compl_left_iff_subset.1 hdisj⟩

/-- Any compact subset of an open set in Cantor space is covered by finitely many cylinders
contained in that open set. -/
private theorem exists_finset_cylinder_cover_of_isCompact {F G : Set (ℕ → Bool)}
    (hF : IsCompact F) (hG : IsOpen G) (hFG : F ⊆ G) :
    ∃ (s : Finset (ℕ → Bool)) (rad : (ℕ → Bool) → ℕ),
      F ⊆ (⋃ x ∈ s, PiNat.cylinder x (rad x)) ∧ ∀ x ∈ s, PiNat.cylinder x (rad x) ⊆ G := by
  classical
  let rad : (ℕ → Bool) → ℕ := fun x ↦
    if hx : x ∈ G then (exists_cylinder_subset_of_isOpen hG hx).choose else 0
  have hrad_sub : ∀ x ∈ G, PiNat.cylinder x (rad x) ⊆ G := fun x hx ↦ by
    simp only [rad, hx, ↓reduceDIte]
    exact (exists_cylinder_subset_of_isOpen hG hx).choose_spec
  have hcover : F ⊆ ⋃ x ∈ F, PiNat.cylinder x (rad x) :=
    fun x hx ↦ mem_iUnion₂.2 ⟨x, hx, PiNat.self_mem_cylinder x _⟩
  obtain ⟨t, htF, htfin, htcover⟩ := hF.elim_finite_subcover_image
    (fun x _ ↦ (isClopen_cylinder x (rad x)).isOpen) hcover
  refine ⟨htfin.toFinset, rad, ?_, fun x hx ↦ hrad_sub x (hFG (htF (htfin.mem_toFinset.1 hx)))⟩
  simpa only [Set.Finite.mem_toFinset] using htcover

/-- Regularity of countably additive Borel probability measures on Cantor space: for every Borel
set `A` and every `ρ > 0`, there exist a closed `F ⊆ A` and an open `G ⊇ A` with
`μ.real (G \ F) < ρ`. -/
theorem exists_isClosed_isOpen_sdiff_lt (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ F G : Set (ℕ → Bool), IsClosed F ∧ IsOpen G ∧ F ⊆ A ∧ A ⊆ G ∧ μ.real (G \ F) < ρ := by
  let Reg (S : Set (ℕ → Bool)) : Prop :=
    ∀ r > 0, ∃ F G : Set (ℕ → Bool), IsClosed F ∧ IsOpen G ∧ F ⊆ S ∧ S ⊆ G ∧ μ.real (G \ F) < r
  let K : MeasurableSpace (ℕ → Bool) :=
    { MeasurableSet' := fun S ↦ MeasurableSet S ∧ Reg S
      measurableSet_empty := ⟨MeasurableSet.empty, fun _ hr ↦
        ⟨∅, ∅, isClosed_empty, isOpen_empty, Subset.rfl, Subset.rfl, by simpa⟩⟩
      measurableSet_compl := fun S ⟨hS, hreg⟩ ↦ ⟨hS.compl, fun r hr ↦ by
        obtain ⟨F, G, hF, hG, hFS, hSG, hμ⟩ := hreg r hr
        refine ⟨Gᶜ, Fᶜ, hG.isClosed_compl, hF.isOpen_compl, compl_subset_compl.2 hSG,
          compl_subset_compl.2 hFS, ?_⟩
        rwa [show Fᶜ \ Gᶜ = G \ F by ext x; simp [and_comm]]⟩
      measurableSet_iUnion := fun f hf ↦ ⟨MeasurableSet.iUnion fun j ↦ (hf j).1, fun r hr ↦ by
        have hchoice : ∀ j : ℕ, ∃ FG : Set (ℕ → Bool) × Set (ℕ → Bool),
            IsClosed FG.1 ∧ IsOpen FG.2 ∧ FG.1 ⊆ f j ∧ f j ⊆ FG.2 ∧
              μ.real (FG.2 \ FG.1) < (r / 4) * (2 : ℝ)⁻¹ ^ j := fun j ↦ by
          obtain ⟨F, G, hF, hG, hFf, hfG, hμ⟩ :=
            (hf j).2 ((r / 4) * (2 : ℝ)⁻¹ ^ j) (by positivity)
          exact ⟨⟨F, G⟩, hF, hG, hFf, hfG, hμ⟩
        choose FG hF hG hFf hfG hμFG using hchoice
        let H : Set (ℕ → Bool) := ⋃ j : ℕ, (FG j).1
        let Hn : ℕ → Set (ℕ → Bool) := fun J ↦ ⋃ j ∈ Finset.range J, (FG j).1
        have hHn_closed : ∀ J, IsClosed (Hn J) := fun J ↦
          (Finset.finite_toSet (Finset.range J)).isClosed_biUnion fun j _ ↦ hF j
        have hH_meas : MeasurableSet H := MeasurableSet.iUnion fun j ↦ (hF j).measurableSet
        have hanti : Antitone (fun J ↦ H \ Hn J) := fun _ _ hJ ↦
          sdiff_subset_sdiff_right (biUnion_subset_biUnion_left (Finset.range_mono hJ))
        have hinter : (⋂ J : ℕ, H \ Hn J) = ∅ := by
          ext ω
          simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
          intro hω
          rcases mem_iUnion.1 (hω 0).1 with ⟨j, hj⟩
          exact (hω (j + 1)).2 (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_self j), hj⟩)
        have htend : Tendsto (fun J ↦ μ (H \ Hn J)) atTop (𝓝 0) := by
          have h := tendsto_measure_iInter_atTop
            (fun J ↦ (hH_meas.diff (hHn_closed J).measurableSet).nullMeasurableSet)
            hanti ⟨0, measure_ne_top μ _⟩
          simpa [Function.comp_def, hinter] using h
        have htend_real : Tendsto (fun J ↦ μ.real (H \ Hn J)) atTop (𝓝 0) := by
          have h := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp htend
          simpa [Function.comp_def, measureReal_def] using h
        rw [Metric.tendsto_atTop] at htend_real
        obtain ⟨J, hJ⟩ := htend_real (r / 2) (half_pos hr)
        have hHJ_lt : μ.real (H \ Hn J) < r / 2 := by
          simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hJ J le_rfl
        refine ⟨Hn J, ⋃ j : ℕ, (FG j).2, hHn_closed J, isOpen_iUnion hG,
          iUnion₂_subset fun j _ ↦ (hFf j).trans (subset_iUnion f j), iUnion_mono hfG, ?_⟩
        have hsub : (⋃ j : ℕ, (FG j).2) \ Hn J ⊆
            (⋃ j : ℕ, (FG j).2 \ (FG j).1) ∪ (H \ Hn J) := by
          rintro ω ⟨hωG, hωHn⟩
          rcases mem_iUnion.1 hωG with ⟨j, hjG⟩
          by_cases hjF : ω ∈ (FG j).1
          · exact Or.inr ⟨mem_iUnion.2 ⟨j, hjF⟩, hωHn⟩
          · exact Or.inl (mem_iUnion.2 ⟨j, hjG, hjF⟩)
        have hle_enn : μ ((⋃ j : ℕ, (FG j).2) \ Hn J) ≤
            ENNReal.ofReal (r / 2) + μ (H \ Hn J) := by
          calc μ ((⋃ j : ℕ, (FG j).2) \ Hn J)
              ≤ μ ((⋃ j : ℕ, (FG j).2 \ (FG j).1) ∪ (H \ Hn J)) := measure_mono hsub
            _ ≤ μ (⋃ j : ℕ, (FG j).2 \ (FG j).1) + μ (H \ Hn J) := measure_union_le _ _
            _ ≤ (∑' j : ℕ, μ ((FG j).2 \ (FG j).1)) + μ (H \ Hn J) := by
                gcongr; exact measure_iUnion_le _
            _ ≤ (∑' j : ℕ, ENNReal.ofReal (r / 4) * (2 : ℝ≥0∞)⁻¹ ^ j) + μ (H \ Hn J) := by
                gcongr with j
                have hlt' : μ ((FG j).2 \ (FG j).1) ≤
                    ENNReal.ofReal ((r / 4) * (2 : ℝ)⁻¹ ^ j) := by
                  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
                  exact ENNReal.ofReal_le_ofReal (hμFG j).le
                have hpow : ENNReal.ofReal ((r / 4) * (2 : ℝ)⁻¹ ^ j) =
                    ENNReal.ofReal (r / 4) * (2 : ℝ≥0∞)⁻¹ ^ j := by
                  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
                    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_ofNat]
                rwa [← hpow]
            _ = ENNReal.ofReal (r / 2) + μ (H \ Hn J) := by
                rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
                  ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by positivity)]
                ring_nf
        have hreal_le : μ.real ((⋃ j : ℕ, (FG j).2) \ Hn J) ≤ r / 2 + μ.real (H \ Hn J) := by
          have h1 := ENNReal.toReal_mono
            (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, measure_ne_top μ _⟩) hle_enn
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top μ _),
            ENNReal.toReal_ofReal (half_pos hr).le] at h1
          exact h1
        linarith⟩ }
  have hle : (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) ≤ K := by
    refine le_trans (iSup_cylinderFiltration (A := Bool)).ge (iSup_le fun n S hS ↦ ?_)
    have hcl : IsClopen S := isClopen_of_measurableSet_cylinderMeasurableSpace hS
    exact ⟨(cylinderFiltration Bool).le n _ hS, fun _ hr ↦
      ⟨S, S, hcl.isClosed, hcl.isOpen, Subset.rfl, Subset.rfl, by simpa⟩⟩
  exact (hle A hA).2 ρ hρ

/-- Clopen approximation for countably additive Borel probability measures on Cantor space: for
every Borel set `A` and every `ρ > 0`, there exists a clopen set `C` with `μ.real (A ∆ C) < ρ`. -/
theorem exists_isClopen_symmDiff_lt (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : Set (ℕ → Bool), IsClopen C ∧ μ.real (A ∆ C) < ρ := by
  obtain ⟨F, G, hF, hG, hFA, hAG, hμ⟩ := exists_isClosed_isOpen_sdiff_lt μ hA hρ
  obtain ⟨s, rad, hscover, hsG⟩ :=
    exists_finset_cylinder_cover_of_isCompact hF.isCompact hG (hFA.trans hAG)
  let C : Set (ℕ → Bool) := ⋃ x ∈ s, PiNat.cylinder x (rad x)
  have hCclopen : IsClopen C :=
    s.finite_toSet.isClopen_biUnion fun x _ ↦ isClopen_cylinder x (rad x)
  have hCG : C ⊆ G := iUnion₂_subset hsG
  have hsub : A ∆ C ⊆ G \ F := by
    rintro ω (⟨hωA, hωC⟩ | ⟨hωC, hωA⟩)
    · exact ⟨hAG hωA, fun hωF ↦ hωC (hscover hωF)⟩
    · exact ⟨hCG hωC, fun hωF ↦ hωA (hFA hωF)⟩
  exact ⟨C, hCclopen, lt_of_le_of_lt (measureReal_mono hsub (measure_ne_top μ _)) hμ⟩

end StandardMeasureFacts

/-! ### 4. Quantifier order in the published sufficiency proof -/

section QuantifierOrder

/-- Membership in a `cylinderMeasurableSpace Bool n`-measurable set is constant on each length-`n`
cylinder. -/
theorem mem_iff_of_measurableSet_cylinderMeasurableSpace {n : ℕ} {C : Set (ℕ → Bool)}
    (hC : MeasurableSet[cylinderMeasurableSpace Bool n] C) {ω ω' : ℕ → Bool}
    (hω' : ω' ∈ PiNat.cylinder ω n) : ω' ∈ C ↔ ω ∈ C := by
  rw [cylinderMeasurableSpace_eq_comap] at hC
  rcases hC with ⟨S, -, rfl⟩
  simp only [mem_preimage]
  rw [show (fun i : Fin n ↦ ω' i.1) = (fun i : Fin n ↦ ω i.1) from
    funext fun i ↦ PiNat.mem_cylinder_iff.1 hω' i.1 i.2]

/-- Every clopen subset of Cantor space is settled by the first `n` observations for some `n`. -/
theorem exists_measurableSet_cylinderMeasurableSpace_of_isClopen {C : Set (ℕ → Bool)}
    (hC : IsClopen C) : ∃ n : ℕ, MeasurableSet[cylinderMeasurableSpace Bool n] C := by
  obtain ⟨s, rad, hscover, hsC⟩ :=
    exists_finset_cylinder_cover_of_isCompact hC.isClosed.isCompact hC.isOpen Subset.rfl
  refine ⟨s.sup rad, ?_⟩
  have hEq : C = ⋃ x ∈ s, PiNat.cylinder x (rad x) :=
    Subset.antisymm hscover (iUnion₂_subset hsC)
  rw [hEq]
  exact s.finite_toSet.measurableSet_biUnion fun x hx ↦
    cylinderMeasurableSpace_mono (Finset.le_sup hx) _
      (measurableSet_cylinder_cylinderMeasurableSpace x (rad x))

/-- On each disjoint first-hitting event `D_{k+1}(S, δ)`, the charge `P (S ∩ D_{k+1}(S, δ))` is
at least `δ * P (D_{k+1}(S, δ))`. -/
private theorem mul_apply_firstHitEvent_le_inter {P : BoundedCharge (ℕ → Bool)}
    (hpos : HasPositiveCylinders P) {S : Set (ℕ → Bool)} (hS : MeasurableSet S)
    {δ : ℝ} (k : ℕ) :
    δ * P (firstHitEvent P S δ k) ≤ P (S ∩ firstHitEvent P S δ k) := by
  obtain ⟨I, hD, hpw⟩ := exists_finset_wordCylinder_of_cylinderMeasurableSpace
    (measurableSet_firstHitEvent_cylinderMeasurableSpace P S δ k)
  have hSD : S ∩ firstHitEvent P S δ k =
      ⋃ t ∈ I, S ∩ PiNat.wordCylinder (List.ofFn t) := by
    rw [hD, Set.inter_iUnion₂]
  have hpwS : (I : Set (Fin (k + 1) → Bool)).PairwiseDisjoint
      (fun t ↦ S ∩ PiNat.wordCylinder (List.ofFn t)) :=
    fun _ h₁ _ h₂ hne ↦ (hpw h₁ h₂ hne).mono inter_subset_right inter_subset_right
  rw [hSD, hD, P.apply_biUnion_finset I (fun _ _ ↦ PiNat.measurableSet_wordCylinder _) hpw,
    P.apply_biUnion_finset I (fun _ _ ↦ hS.inter (PiNat.measurableSet_wordCylinder _)) hpwS,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  let ωt : ℕ → Bool := PiNat.prependWord (List.ofFn t) (fun _ ↦ false)
  have hcyl : PiNat.cylinder ωt (k + 1) = PiNat.wordCylinder (List.ofFn t) := by
    simpa [ωt, List.length_ofFn] using
      PiNat.cylinder_prependWord_length (List.ofFn t) (fun _ ↦ false)
  have hmemD : ωt ∈ firstHitEvent P S δ k :=
    hD.symm ▸ mem_iUnion₂.2 ⟨t, ht, PiNat.prependWord_mem_wordCylinder _ _⟩
  have hhit : δ < posterior P S (k + 1) ωt := (mem_firstHitEvent_iff.1 hmemD).1
  rw [posterior_def, hcyl] at hhit
  exact ((lt_div_iff₀ (hcyl ▸ hpos ωt (k + 1))).1 hhit).le

/-- The weaker quantifier-order conclusion delivered by approximation and CHT: for every Borel
event `A`, every probability budget `ε > 0`, and every accuracy `δ ∈ (0, 1)`, there exist a
measurable exceptional set `E` (depending on both `ε` and `δ`) with `P E < ε` and a time `N`
beyond which `|P_n(A)(ω) - 1_A(ω)| ≤ δ` for all `ω ∉ E`. -/
theorem weakQuantifier_of_hasApproximation_and_hasCHT {P : BoundedCharge (ℕ → Bool)}
    (hP : IsProbabilityCharge P) (hpos : HasPositiveCylinders P)
    (happrox : HasApproximation P) (hcht : HasCHT P)
    {A : Set (ℕ → Bool)} (hA : MeasurableSet A)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ E : Set (ℕ → Bool), MeasurableSet E ∧ P E < ε ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ ω, ω ∉ E →
        |posterior P A n ω - A.indicator (1 : (ℕ → Bool) → ℝ) ω| ≤ δ := by
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < 1 := hδ.2
  obtain ⟨A₁, hA₁clopen, hA₁diff⟩ := happrox A hA (ε * δ / 2) (by positivity)
  obtain ⟨n₁, hA₁meas⟩ := exists_measurableSet_cylinderMeasurableSpace_of_isClopen hA₁clopen
  let S₁ : Set (ℕ → Bool) := A ∆ A₁
  have hS₁ : MeasurableSet S₁ := hA.symmDiff hA₁clopen.isOpen.measurableSet
  let D : Set (ℕ → Bool) := ⋃ k : ℕ, firstHitEvent P S₁ δ k
  have hD : MeasurableSet D := MeasurableSet.iUnion fun k ↦ measurableSet_firstHitEvent P S₁ δ k
  have hchtS₁ : HasSum (fun k ↦ P (firstHitEvent P S₁ δ k)) (P D) := hcht S₁ hS₁ δ hδ
  have hmul_le : δ * P D ≤ P S₁ := by
    have htend : Tendsto (fun N ↦ δ * ∑ k ∈ Finset.range N, P (firstHitEvent P S₁ δ k))
        atTop (𝓝 (δ * P D)) := by
      have h :=
        (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ P.nonneg_apply hP.1 _) (P D)).1 hchtS₁
      exact h.const_mul δ
    refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
    have hpw : (Finset.range N : Set ℕ).PairwiseDisjoint
        (fun k ↦ S₁ ∩ firstHitEvent P S₁ δ k) := fun _ _ _ _ hne ↦
      (pairwise_disjoint_firstHitEvent P S₁ δ hne).mono inter_subset_right inter_subset_right
    calc δ * ∑ k ∈ Finset.range N, P (firstHitEvent P S₁ δ k)
        = ∑ k ∈ Finset.range N, δ * P (firstHitEvent P S₁ δ k) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range N, P (S₁ ∩ firstHitEvent P S₁ δ k) :=
          Finset.sum_le_sum fun k _ ↦ mul_apply_firstHitEvent_le_inter hpos hS₁ k
      _ = P (⋃ k ∈ Finset.range N, S₁ ∩ firstHitEvent P S₁ δ k) :=
          (P.apply_biUnion_finset (Finset.range N)
            (fun k _ ↦ hS₁.inter (measurableSet_firstHitEvent P S₁ δ k)) hpw).symm
      _ ≤ P S₁ := mono_of_isProbabilityCharge hP
          ((Finset.finite_toSet (Finset.range N)).measurableSet_biUnion fun k _ ↦
            hS₁.inter (measurableSet_firstHitEvent P S₁ δ k)) hS₁
          (iUnion₂_subset fun _ _ ↦ inter_subset_left)
  have hPD_lt : P D < ε / 2 := lt_of_mul_lt_mul_left (by linarith : δ * P D < δ * (ε / 2)) hδ0.le
  refine ⟨S₁ ∪ D, hS₁.union hD, ?_, max n₁ 1, ?_⟩
  · have hunion_le : P (S₁ ∪ D) ≤ P S₁ + P D := apply_union_le_of_isProbabilityCharge hP hS₁ hD
    have hεδ : ε * δ / 2 < ε / 2 := by nlinarith
    linarith
  · intro n hn ω hωE
    have hωS₁ : ω ∉ S₁ := fun h ↦ hωE (Or.inl h)
    have hωD : ω ∉ D := fun h ↦ hωE (Or.inr h)
    have hn1 : n₁ ≤ n := le_trans (le_max_left n₁ 1) hn
    have hn_pos : 1 ≤ n := le_trans (le_max_right n₁ 1) hn
    have hpost_S₁ : posterior P S₁ n ω ≤ δ := by
      by_contra hlt
      push Not at hlt
      have hhit : ω ∈ hitEvent P S₁ δ ((n - 1) + 1) := by
        rwa [show (n - 1) + 1 = n by omega]
      exact hωD ((show D = totalHitUnion P S₁ δ from iUnion_firstHitEvent P S₁ δ).symm ▸
        mem_iUnion.2 ⟨n - 1, hhit⟩)
    have hA₁n : MeasurableSet[cylinderMeasurableSpace Bool n] A₁ :=
      cylinderMeasurableSpace_mono hn1 _ hA₁meas
    have hcyl_pos : 0 < P (PiNat.cylinder ω n) := hpos ω n
    have hcyl_meas : MeasurableSet (PiNat.cylinder ω n) := measurableSet_cylinder ω n
    by_cases hωA : ω ∈ A
    · have hωA₁ : ω ∈ A₁ := by
        by_contra hnot
        exact hωS₁ (Or.inl ⟨hωA, hnot⟩)
      have hsub : Aᶜ ∩ PiNat.cylinder ω n ⊆ S₁ ∩ PiNat.cylinder ω n :=
        fun ω' ⟨hω'Ac, hω'c⟩ ↦
          ⟨Or.inr ⟨(mem_iff_of_measurableSet_cylinderMeasurableSpace hA₁n hω'c).2 hωA₁, hω'Ac⟩,
            hω'c⟩
      have hle_post : posterior P Aᶜ n ω ≤ posterior P S₁ n ω :=
        div_le_div_of_nonneg_right (mono_of_isProbabilityCharge hP
          (hA.compl.inter hcyl_meas) (hS₁.inter hcyl_meas) hsub) hcyl_pos.le
      have hcompl : posterior P Aᶜ n ω = 1 - posterior P A n ω := posterior_compl hpos hA n ω
      have hnn : 0 ≤ posterior P Aᶜ n ω := (posterior_mem_Icc hP hA.compl n ω).1
      have h1 : A.indicator (1 : (ℕ → Bool) → ℝ) ω = 1 := by simp [hωA]
      rw [h1, show posterior P A n ω - 1 = -posterior P Aᶜ n ω by linarith,
        abs_neg, abs_of_nonneg hnn]
      exact le_trans hle_post hpost_S₁
    · have hωA₁ : ω ∉ A₁ := fun h ↦ hωS₁ (Or.inr ⟨h, hωA⟩)
      have hsub : A ∩ PiNat.cylinder ω n ⊆ S₁ ∩ PiNat.cylinder ω n :=
        fun ω' ⟨hω'A, hω'c⟩ ↦ ⟨Or.inl ⟨hω'A, fun h ↦
          hωA₁ ((mem_iff_of_measurableSet_cylinderMeasurableSpace hA₁n hω'c).1 h)⟩, hω'c⟩
      have hle_post : posterior P A n ω ≤ posterior P S₁ n ω :=
        div_le_div_of_nonneg_right (mono_of_isProbabilityCharge hP
          (hA.inter hcyl_meas) (hS₁.inter hcyl_meas) hsub) hcyl_pos.le
      have hnn : 0 ≤ posterior P A n ω := (posterior_mem_Icc hP hA n ω).1
      have h0 : A.indicator (1 : (ℕ → Bool) → ℝ) ω = 0 := by simp [hωA]
      rw [h0, sub_zero, abs_of_nonneg hnn]
      exact le_trans hle_post hpost_S₁

end QuantifierOrder

end Papers.arxiv_2609_20683
