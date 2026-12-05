module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Early, Stanislav Volkov, "The Loss of
   Tension in an Infinite Membrane with Holes of Decaying Spatial Density", arXiv:2606.17792,
   https://arxiv.org/abs/2606.17792. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17792.SeedPropagation

import PaperLib.Probability.StochasticGeometry.MarkedThinning
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Complete Loss of Tension in the Slow-Decay Regime (`Theorem 2.1`, `Corollary 2.9`, `Problem 3.9`)

This module combines the good-seed recurrence (`Lemma 2.5`) and exterior annular propagation
(`Lemma 2.8`) of Early and Volkov (`arXiv:2606.17792`, Section 2) to establish almost-sure
complete loss of tension (`L_∞ = ℝ²`) whenever `λ(z) ≥ (log ‖z‖)^(-(1/2 - δ))` for large `‖z‖`:

- `Papers.«arxiv-2606.17792».ae_lossLimit_unitDisc_eq_univ` (`Theorem 2.1`, `\label{th1}`):
  almost-sure membrane destruction for unit-disc Poisson point processes.
- `Papers.«arxiv-2606.17792».ae_lossLimit_markedHole_eq_univ` (`Corollary 2.9`):
  extension to i.i.d. general convex holes via thinning and spatial rescaling.
- `Papers.«arxiv-2606.17792».SharpPhaseTransitionProblem` (`Problem 3.9`):
  formal statement of the open sharp phase-transition problem.

## Source correspondence

- `article.tex`:
  - `Theorem 2.1` (`\label{th1}`): `Papers.«arxiv-2606.17792».ae_lossLimit_unitDisc_eq_univ`.
  - `Corollary 2.9`: `Papers.«arxiv-2606.17792».ae_lossLimit_markedHole_eq_univ`.
  - `Problem 3.9`: `Papers.«arxiv-2606.17792».SharpPhaseTransitionProblem`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal Pointwise Real

namespace Papers.arxiv_2606_17792

private lemma measure_setOf_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : Ω → Prop} (hp : ∀ᵐ ω ∂P, p ω) :
    P {ω | p ω} = 1 := by
  rw [ae_iff] at hp
  have hcompl : {ω | p ω}ᶜ = {a | ¬p a} := rfl
  have huniv : (Set.univ : Set Ω) = {ω | p ω} ∪ {ω | p ω}ᶜ := (Set.union_compl_self _).symm
  have hle : (1 : ℝ≥0∞) ≤ P {ω | p ω} := by
    calc
      (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P {ω | p ω} + P ({ω | p ω}ᶜ) := by rw [huniv]; exact measure_union_le _ _
      _ = P {ω | p ω} := by rw [hcompl, hp, add_zero]
  exact le_antisymm prob_le_one hle

/-! ### First good seed and Theorem 2.1 (`\label{th1}`) -/

/-- The event that `n ≥ N₁` is the first index at or above `N₁` whose seed sectors are all
occupied (`Theorem 2.1`). -/
def firstGoodSeedEvent {Ω : Type*} (δ : ℝ) (N₁ n : ℕ)
    (N : Ω → Measure (EuclideanSpace ℝ (Fin 2))) : Set Ω :=
  sectorHitEvent δ n N ∩ ⋂ k ∈ Finset.Ico N₁ n, (sectorHitEvent δ k N)ᶜ

/-- Defining equation for `firstGoodSeedEvent`. -/
theorem firstGoodSeedEvent_def {Ω : Type*} (δ : ℝ) (N₁ n : ℕ)
    (N : Ω → Measure (EuclideanSpace ℝ (Fin 2))) :
    firstGoodSeedEvent δ N₁ n N =
      sectorHitEvent δ n N ∩ ⋂ k ∈ Finset.Ico N₁ n, (sectorHitEvent δ k N)ᶜ := by
  simp only [firstGoodSeedEvent]

/-- `firstGoodSeedEvent δ N₁ n N` is measurable whenever `N` is measurable. -/
theorem measurableSet_firstGoodSeedEvent {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ) (N₁ n : ℕ)
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} (hN : Measurable N) :
    MeasurableSet (firstGoodSeedEvent δ N₁ n N) := by
  rw [firstGoodSeedEvent_def]
  exact (measurableSet_sectorHitEvent δ n hN).inter
    (MeasurableSet.biInter (Finset.Ico N₁ n).countable_toSet fun k _ ↦
      (measurableSet_sectorHitEvent δ k hN).compl)

/-- Almost-everywhere total membrane destruction for unit-disc Poisson point processes with
spatial intensity dominating `g(r) = (log r)^(-(1/2 - δ))` (`Theorem 2.1`, `\label{th1}`). -/
theorem ae_lossLimit_unitDisc_eq_univ' {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {lam : EuclideanSpace ℝ (Fin 2) → ℝ} {δ R₀ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hlam_ge : ∀ z, R₀ ≤ ‖z‖ → destructionIntensityThreshold δ ‖z‖ ≤ lam z)
    (hN : IsPoissonRandomMeasure P N (volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))) :
    ∀ᵐ ω ∂P, lossLimit (unitDiscInitial (N ω)) = Set.univ := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  set ν := δ / 2
  have hν₀ : 0 < ν := half_pos hδ₀
  have hνδ : ν < δ := half_lt_self hδ₀
  have hν₁ : ν < 1 := by dsimp [ν]; linarith
  obtain ⟨N_cone, _, hcone_coords⟩ := eventually_prev_seed_in_forbidden_cone_coords hδ₀ hδ₁ hν₀ hνδ
  obtain ⟨γ, hγ_tendsto, hγ_prob⟩ :=
    exists_propSequence_tendsto_zero hδ₀ hδ₁ hν₀ hν₁ hlam_meas hlam_nonneg hlam_ge hN
  obtain ⟨N₂, hN₂_R, hN₂_good, hN₂_lim⟩ :=
    measure_limsup_sectorHitEvent_eq_one hδ₀ hδ₁ hlam_ge hN
  have hbound_eps : ∀ m_eps : ℕ, ∃ F : Set Ω, MeasurableSet F ∧
      {ω | lossLimit (unitDiscInitial (N ω)) ≠ Set.univ} ⊆ F ∧
      P F ≤ ENNReal.ofReal (1 / ((m_eps + 1 : ℕ) : ℝ)) := by
    intro m_eps
    set ε : ℝ := 1 / ((m_eps + 1 : ℕ) : ℝ)
    have hε : 0 < ε := by positivity
    obtain ⟨N_γ, hN_γ⟩ := eventually_atTop.mp (hγ_tendsto.eventually_le_const hε)
    set N₁ := max (max N_cone N_γ) N₂
    let G : ℕ → Set Ω := fun m ↦ firstGoodSeedEvent δ N₁ (m + N₁) N
    have hG_meas : ∀ m : ℕ, MeasurableSet (G m) := fun m ↦
      measurableSet_firstGoodSeedEvent δ N₁ (m + N₁) hN.measurable
    have hG_disj : Pairwise (Disjoint on G) := by
      have hlt : ∀ {m₁ m₂ : ℕ}, m₁ < m₂ → Disjoint (G m₁) (G m₂) := by
        intro m₁ m₂ hm
        rw [Set.disjoint_left]
        intro ω h₁ h₂
        dsimp [G] at h₁ h₂
        rw [firstGoodSeedEvent_def] at h₁ h₂
        exact (mem_iInter₂.mp h₂.2 (m₁ + N₁)
          (Finset.mem_Ico.mpr ⟨Nat.le_add_left N₁ m₁, by omega⟩)) h₁.1
      intro m₁ m₂ hne
      rcases lt_or_gt_of_ne hne with hm | hm
      · exact hlt hm
      · exact (hlt hm).symm
    have hG_union : (⋃ m : ℕ, G m) = ⋃ m : ℕ, sectorHitEvent δ (m + N₁) N := by
      ext ω
      simp only [mem_iUnion]
      refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.1⟩, fun ⟨m, hm⟩ ↦ ?_⟩
      classical
      let p : ℕ → Prop := fun k ↦ ω ∈ sectorHitEvent δ (k + N₁) N
      have hex : ∃ k : ℕ, p k := ⟨m, hm⟩
      refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
      rw [mem_iInter₂]
      intro k hk hωk
      rw [Finset.mem_Ico] at hk
      exact Nat.find_min hex (by omega : k - N₁ < Nat.find hex)
        (by dsimp [p]; rwa [Nat.sub_add_cancel hk.1])
    have hG_union_prob : P (⋃ m : ℕ, G m) = 1 := by
      have hlim_sub : limsup (fun m : ℕ ↦ sectorHitEvent δ (m + N₂) N) atTop ⊆
          ⋃ m : ℕ, sectorHitEvent δ (m + N₁) N := by
        intro ω hω
        simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion,
          mem_iInter, mem_iUnion] at hω ⊢
        obtain ⟨k, hk, hωk⟩ := hω (N₁ - N₂)
        have hN₂_le : N₂ ≤ N₁ := le_max_right _ _
        have heq : (k - (N₁ - N₂)) + N₁ = k + N₂ := by omega
        exact ⟨k - (N₁ - N₂), by rwa [heq]⟩
      rw [hG_union]
      exact le_antisymm prob_le_one (hN₂_lim ▸ measure_mono hlim_sub)
    have hG_sum : (∑' m : ℕ, P (G m)) = 1 := by
      rw [← measure_iUnion hG_disj hG_meas, hG_union_prob]
    have hterm_indep : ∀ m : ℕ,
        P (G m ∩ (exteriorPropEvent δ ν (m + N₁) N)ᶜ) =
          P (G m) * P ((exteriorPropEvent δ ν (m + N₁) N)ᶜ) := by
      intro m
      set n := m + N₁
      set S_in := Metric.closedBall (seedCenter n) (seedRadius δ n) ∪
        forbiddenCone ν (seedCenter n)
      have hS_in_meas : MeasurableSet S_in :=
        measurableSet_closedBall.union (measurableSet_forbiddenCone ν (seedCenter n))
      have hind := hN.indepFun_restrict hS_in_meas hS_in_meas.compl disjoint_compl_right
      have hGm_comap :
          MeasurableSet[(inferInstance : MeasurableSpace (Measure (EuclideanSpace ℝ (Fin 2)))).comap
            (fun ω ↦ (N ω).restrict S_in)] (G m) := by
        refine ⟨firstGoodSeedEvent δ N₁ n id,
          measurableSet_firstGoodSeedEvent δ N₁ n measurable_id, ?_⟩
        ext ω
        simp only [mem_preimage, id_eq, G, firstGoodSeedEvent_def, sectorHitEvent_def,
          mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
        refine and_congr ?_ ?_
        · refine forall_congr' fun j ↦ ?_
          have hsub : annularSector (seedCenter n) (seedRadius δ n - 1 / 2) (seedRadius δ n)
              ⌊13 * seedRadius δ n⌋₊ j ⊆ S_in := fun z hz ↦ Or.inl (Metric.mem_closedBall.mpr
            (by simpa [dist_eq_norm] using (mem_annularSector_iff.mp hz).2.1))
          rw [Measure.restrict_apply (measurableSet_annularSector _ _ _ _ j),
            inter_eq_left.mpr hsub]
        · refine forall₂_congr fun k hk ↦ not_congr (forall_congr' fun j ↦ ?_)
          rw [Finset.mem_Ico] at hk
          have hsub : annularSector (seedCenter k) (seedRadius δ k - 1 / 2) (seedRadius δ k)
              ⌊13 * seedRadius δ k⌋₊ j ⊆ S_in := by
            intro z hz
            have hzB : z ∈ Metric.closedBall (seedCenter k) (seedRadius δ k) :=
              Metric.mem_closedBall.mpr
                (by simpa [dist_eq_norm] using (mem_annularSector_iff.mp hz).2.1)
            have hn_cone : N_cone ≤ n :=
              (le_max_left N_cone N_γ).trans ((le_max_left _ N₂).trans (Nat.le_add_left N₁ m))
            have hk_cone : N_cone ≤ k :=
              ((le_max_left N_cone N_γ).trans (le_max_left _ N₂)).trans hk.1
            exact Or.inr (mem_forbiddenCone_iff.mpr
              (hcone_coords n hn_cone k hk_cone hk.2 z hzB))
          rw [Measure.restrict_apply (measurableSet_annularSector _ _ _ _ j),
            inter_eq_left.mpr hsub]
      have hext_comap :
          MeasurableSet[(inferInstance : MeasurableSpace (Measure (EuclideanSpace ℝ (Fin 2)))).comap
            (fun ω ↦ (N ω).restrict S_inᶜ)] ((exteriorPropEvent δ ν n N)ᶜ) := by
        refine ⟨(exteriorPropEvent δ ν n id)ᶜ,
          (measurableSet_exteriorPropEvent δ ν n measurable_id).compl, ?_⟩
        ext ω
        simp only [mem_preimage, id_eq, exteriorPropEvent_def, mem_compl_iff, mem_iInter,
          mem_ofPred_eq]
        refine not_congr (forall_congr' fun k ↦ forall_congr' fun j ↦ ?_)
        set Sec := annularSector (seedCenter n)
          (seedRadius δ n + ((k + 1 : ℕ) : ℝ) - 1 / 2)
          (seedRadius δ n + ((k + 1 : ℕ) : ℝ))
          ⌊10 * Real.sqrt (seedRadius δ n + ((k + 1 : ℕ) : ℝ))⌋₊ j \
          forbiddenCone ν (seedCenter n)
        have hsub : Sec ⊆ S_inᶜ := by
          intro z ⟨hzAnn, hzNotCone⟩
          rw [mem_compl_iff, mem_union, not_or]
          refine ⟨?_, hzNotCone⟩
          rw [mem_annularSector_iff] at hzAnn
          rw [Metric.mem_closedBall, dist_eq_norm, not_le]
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
          linarith [hzAnn.1]
        rw [Measure.restrict_apply ((measurableSet_annularSector _ _ _ _ j).diff
          (measurableSet_forbiddenCone ν (seedCenter n))), inter_eq_left.mpr hsub]
      exact hind.meas_inter hGm_comap hext_comap
    have hext_compl_le : ∀ m : ℕ, P ((exteriorPropEvent δ ν (m + N₁) N)ᶜ) ≤ ENNReal.ofReal ε := by
      intro m
      rw [prob_compl_eq_one_sub (measurableSet_exteriorPropEvent δ ν (m + N₁) hN.measurable)]
      have h2 : 1 - P (exteriorPropEvent δ ν (m + N₁) N) ≤
          1 - ENNReal.ofReal (1 - γ (m + N₁)) := tsub_le_tsub_left (hγ_prob (m + N₁)) 1
      have h3 : 1 - ENNReal.ofReal (1 - γ (m + N₁)) ≤ ENNReal.ofReal (γ (m + N₁)) := by
        rw [tsub_le_iff_left, ← ENNReal.ofReal_one]
        calc
          ENNReal.ofReal 1 = ENNReal.ofReal ((1 - γ (m + N₁)) + γ (m + N₁)) := by congr 1; ring
          _ ≤ ENNReal.ofReal (1 - γ (m + N₁)) + ENNReal.ofReal (γ (m + N₁)) := ENNReal.ofReal_add_le
      have hNγ_le : N_γ ≤ m + N₁ :=
        ((le_max_right N_cone N_γ).trans (le_max_left _ N₂)).trans (Nat.le_add_left N₁ m)
      exact h2.trans (h3.trans (ENNReal.ofReal_le_ofReal (hN_γ (m + N₁) hNγ_le)))
    let F : Set Ω := (⋃ m : ℕ, G m)ᶜ ∪ ⋃ m : ℕ, (G m ∩ (exteriorPropEvent δ ν (m + N₁) N)ᶜ)
    refine ⟨F, ?_, ?_, ?_⟩
    · exact (MeasurableSet.iUnion hG_meas).compl.union
        (MeasurableSet.iUnion fun m ↦ (hG_meas m).inter
          (measurableSet_exteriorPropEvent δ ν (m + N₁) hN.measurable).compl)
    · intro ω hω
      by_contra hnotF
      rw [mem_union, mem_compl_iff, not_or, not_not, mem_iUnion] at hnotF
      obtain ⟨⟨m, hmG⟩, hnot_bad⟩ := hnotF
      have hext_m : ω ∈ exteriorPropEvent δ ν (m + N₁) N := by
        by_contra hnot_ext; exact hnot_bad (mem_iUnion.mpr ⟨m, hmG, hnot_ext⟩)
      have hN₂_le : N₂ ≤ m + N₁ := (le_max_right _ N₂).trans (Nat.le_add_left N₁ m)
      exact hω (lossLimit_unitDisc_eq_univ_of_mem_exteriorPropEvent
        (hN₂_R (m + N₁) hN₂_le) ⟨hext_m, hN₂_good (m + N₁) hN₂_le hmG.1⟩)
    · have hunion_le : P (⋃ m : ℕ, (G m ∩ (exteriorPropEvent δ ν (m + N₁) N)ᶜ)) ≤
          ENNReal.ofReal ε := by
        calc
          P (⋃ m : ℕ, (G m ∩ (exteriorPropEvent δ ν (m + N₁) N)ᶜ)) ≤
              ∑' m : ℕ, P (G m ∩ (exteriorPropEvent δ ν (m + N₁) N)ᶜ) := measure_iUnion_le _
          _ = ∑' m : ℕ, P (G m) * P ((exteriorPropEvent δ ν (m + N₁) N)ᶜ) := by
              simp_rw [hterm_indep]
          _ ≤ ∑' m : ℕ, P (G m) * ENNReal.ofReal ε :=
              tsum_le_tsum fun m ↦ mul_le_mul_of_nonneg_left (hext_compl_le m) zero_le
          _ = (∑' m : ℕ, P (G m)) * ENNReal.ofReal ε := ENNReal.tsum_mul_right
          _ = ENNReal.ofReal ε := by rw [hG_sum, one_mul]
      calc
        P F ≤ P ((⋃ m : ℕ, G m)ᶜ) +
            P (⋃ m : ℕ, (G m ∩ (exteriorPropEvent δ ν (m + N₁) N)ᶜ)) := measure_union_le _ _
        _ = 0 + P (⋃ m : ℕ, (G m ∩ (exteriorPropEvent δ ν (m + N₁) N)ᶜ)) := by
          rw [prob_compl_eq_one_sub (MeasurableSet.iUnion hG_meas), hG_union_prob, tsub_self]
        _ ≤ 0 + ENNReal.ofReal ε := add_le_add le_rfl hunion_le
        _ = ENNReal.ofReal ε := zero_add _
  choose F hF_meas hF_sub hF_le using hbound_eps
  set E_bad := ⋂ m_eps : ℕ, F m_eps
  have hE_bad_zero : P E_bad = 0 := by
    have ht : Tendsto (fun m_eps : ℕ ↦ ENNReal.ofReal (1 / ((m_eps + 1 : ℕ) : ℝ))) atTop
        (𝓝 0) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact le_bot_iff.mp (ge_of_tendsto' ht fun m_eps ↦
      (measure_mono (iInter_subset F m_eps)).trans (hF_le m_eps))
  have hsub_bad : {ω | ¬lossLimit (unitDiscInitial (N ω)) = Set.univ} ⊆ E_bad :=
    fun ω hω ↦ mem_iInter.mpr fun m_eps ↦ hF_sub m_eps hω
  rw [ae_iff]
  exact measure_mono_null hsub_bad hE_bad_zero

/-- Probability-`1` formulation of `ae_lossLimit_unitDisc_eq_univ'`
(`Theorem 2.1`, `\label{th1}`). -/
theorem ae_lossLimit_unitDisc_eq_univ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {lam : EuclideanSpace ℝ (Fin 2) → ℝ} {δ R₀ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hlam_ge : ∀ z, R₀ ≤ ‖z‖ → destructionIntensityThreshold δ ‖z‖ ≤ lam z)
    (hN : IsPoissonRandomMeasure P N (volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))) :
    P {ω | lossLimit (unitDiscInitial (N ω)) = Set.univ} = 1 := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  exact measure_setOf_eq_one_of_ae
    (ae_lossLimit_unitDisc_eq_univ' hδ₀ hδ₁ hlam_meas hlam_nonneg hlam_ge hN)

/-! ### General i.i.d. marked holes (`Corollary 2.9`) -/

/-- Almost-everywhere total membrane destruction for i.i.d. marked general convex holes when the
spatial Poisson intensity dominates `g(r) = (log r)^(-(1/2 - δ))` (`Corollary 2.9`). -/
theorem ae_lossLimit_markedHole_eq_univ' {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    [StandardBorelSpace E]
    {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × E)}
    {Λ : Measure (EuclideanSpace ℝ (Fin 2))} {μH : Measure E} [IsProbabilityMeasure μH]
    {shape : E → Set (EuclideanSpace ℝ (Fin 2))}
    (hshape : ∀ e, IsHole (shape e) 0)
    (hshape_meas : ∀ m : ℕ,
      MeasurableSet {e : E | Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2))
        (1 / ((m + 1 : ℕ) : ℝ)) ⊆ shape e})
    {lam : EuclideanSpace ℝ (Fin 2) → ℝ} {δ R₀ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hlam_ge : ∀ z, R₀ ≤ ‖z‖ → destructionIntensityThreshold δ ‖z‖ ≤ lam z)
    (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    (hM : IsPoissonRandomMeasure P M (Λ.prod μH)) :
    ∀ᵐ ω ∂P, lossLimit (markedHoleInitial shape (M ω)) = Set.univ := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let G : ℕ → Set E := fun m ↦
    {e : E | Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / ((m + 1 : ℕ) : ℝ)) ⊆ shape e}
  have hG_mono : Monotone G := fun m₁ m₂ hm e he ↦
    (Metric.closedBall_subset_closedBall
      (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (by omega)))).trans he
  have hG_union : (⋃ m : ℕ, G m) = Set.univ := by
    ext e
    simp only [mem_iUnion, mem_univ, iff_true, G, mem_ofPred_eq]
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp (hshape e).mem_interior)
    obtain ⟨m, hm⟩ := exists_nat_ge (1 / r)
    refine ⟨m, (Metric.closedBall_subset_closedBall ?_).trans hr_sub⟩
    rw [div_le_iff₀ (by positivity)]
    have hm' : 1 ≤ (m : ℝ) * r := (div_le_iff₀ hr_pos).mp hm
    have hm1 : 1 ≤ ((m + 1 : ℕ) : ℝ) * r := by push_cast; nlinarith
    linarith
  have hG_lim : Tendsto (fun m : ℕ ↦ μH (G m)) atTop (𝓝 1) := by
    have h0 := tendsto_measure_iUnion_atTop (μ := μH) hG_mono
    rwa [hG_union, measure_univ] at h0
  obtain ⟨m₀, hm₀⟩ := ((tendsto_order.mp hG_lim).1 (1 / 2 : ℝ≥0∞) (by norm_num)).exists
  set B_E := G m₀
  have hB_E_meas : MeasurableSet B_E := hshape_meas m₀
  set ε : ℝ := 1 / ((m₀ + 1 : ℕ) : ℝ)
  have hε : 0 < ε := by positivity
  set ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  set p : ℝ := (μH B_E).toReal
  have hp_ge : 1 / 2 ≤ p := by
    have h1 := (ENNReal.toReal_le_toReal (by norm_num) (measure_ne_top μH B_E)).mpr hm₀.le
    simpa [p] using h1
  have hp_ofReal : ENNReal.ofReal p = μH B_E := ENNReal.ofReal_toReal (measure_ne_top μH B_E)
  set A : Set (EuclideanSpace ℝ (Fin 2) × E) := Set.univ ×ˢ B_E
  let scale : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (ε')⁻¹ • z
  have hscale_meas : Measurable scale := by fun_prop
  let N' : Ω → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun ω ↦ (((M ω).restrict A).map Prod.fst).map scale
  let lam' : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ p * ε' ^ 2 * lam (ε' • w)
  have hlam'_meas : Measurable lam' := by
    have : Measurable (fun w : EuclideanSpace ℝ (Fin 2) ↦ ε' • w) := by fun_prop
    exact (hlam_meas.comp this).const_mul _
  have hlam'_nonneg : ∀ w, 0 ≤ lam' w := fun w ↦
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (hlam_nonneg _)
  have hΛ_sf : SigmaFinite Λ := by
    rw [hΛ]
    exact SigmaFinite.withDensity_of_ne_top (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  have hN'_ppp : IsPoissonRandomMeasure P N'
      (volume.withDensity (fun w ↦ ENNReal.ofReal (lam' w))) := by
    have h2 := ((hM.restrict (MeasurableSet.univ.prod hB_E_meas)).map measurable_fst).map
      hscale_meas
    have hΛ_eq : (((Λ.prod μH).restrict A).map Prod.fst).map scale =
        volume.withDensity (fun w ↦ ENNReal.ofReal (lam' w)) := by
      have hres : (Λ.prod μH).restrict A = Λ.prod (μH.restrict B_E) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hres, Measure.map_fst_prod, Measure.restrict_apply_univ, ← hp_ofReal, hΛ,
        Measure.map_smul]
      · refine Measure.ext fun S hS ↦ ?_
        rw [smul_apply, smul_eq_mul, Measure.map_apply hscale_meas hS,
          withDensity_apply _ (hscale_meas hS), withDensity_apply _ hS,
          ← lintegral_indicator (hscale_meas hS)]
        have hind_eq : (scale ⁻¹' S).indicator (fun z ↦ ENNReal.ofReal (lam z)) =
            fun z ↦ S.indicator (fun w ↦ ENNReal.ofReal (lam (ε' • w))) (scale z) := by
          ext z
          by_cases hz : scale z ∈ S
          · have hz' : z ∈ scale ⁻¹' S := hz
            rw [indicator_of_mem hz', indicator_of_mem hz]
            dsimp [scale]; rw [smul_inv_smul₀ hε'.ne']
          · have hz' : z ∉ scale ⁻¹' S := hz
            rw [indicator_of_notMem hz', indicator_of_notMem hz]
        rw [hind_eq, ← lintegral_map (Measurable.indicator (by fun_prop) hS) hscale_meas,
          Measure.map_addHaar_smul (μ := volume) (inv_ne_zero hε'.ne'),
          finrank_euclideanSpace_fin]
        have habs : |(((ε')⁻¹) ^ 2)⁻¹| = ε' ^ 2 := by
          rw [inv_pow, inv_inv, abs_of_pos (sq_pos_of_pos hε')]
        have hmeas_w : Measurable fun w : EuclideanSpace ℝ (Fin 2) ↦
            ENNReal.ofReal (lam (ε' • w)) := by fun_prop
        rw [habs, lintegral_smul_measure, smul_eq_mul, lintegral_indicator hS, ← mul_assoc,
          ← ENNReal.ofReal_mul (by linarith), ← lintegral_const_mul _ hmeas_w]
        refine setLIntegral_congr_fun hS fun w _ ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
      · exact hscale_meas.aemeasurable
    rwa [hΛ_eq] at h2
  set δ' := δ / 2
  have hδ'₀ : 0 < δ' := half_pos hδ₀
  have hδ'₁ : δ' < 1 / 2 := by dsimp [δ']; linarith
  set c := p * ε' ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  set α := 1 / 2 - δ
  have hα : 0 < α := by dsimp [α]; linarith
  have hev_R : ∀ᶠ R : ℝ in atTop,
      max 2 ((max R₀ 2) / ε') ≤ R ∧ 1 ≤ (c * 2 ^ (-α)) * (Real.log R) ^ (δ / 2) := by
    have hlogR : Tendsto (fun R : ℝ ↦ (c * 2 ^ (-α)) * (Real.log R) ^ (δ / 2)) atTop atTop :=
      ((tendsto_rpow_atTop (half_pos hδ₀)).comp Real.tendsto_log_atTop).const_mul_atTop
        (by positivity)
    filter_upwards [eventually_ge_atTop (max 2 ((max R₀ 2) / ε')),
      hlogR.eventually_ge_atTop 1] with R hR1 hR2 using ⟨hR1, hR2⟩
  obtain ⟨R₀', hR₀'⟩ := eventually_atTop.mp hev_R
  have hlam'_ge : ∀ w, R₀' ≤ ‖w‖ → destructionIntensityThreshold δ' ‖w‖ ≤ lam' w := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := hR₀' ‖w‖ hw
    have hw_ge2 : 2 ≤ ‖w‖ := (le_max_left _ _).trans hw1
    have hεw_ge : max R₀ 2 ≤ ε' * ‖w‖ := by
      linarith [(div_le_iff₀ hε').mp ((le_max_right _ _).trans hw1)]
    have hnorm_smul : ‖ε' • w‖ = ε' * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε']
    have hR₀_smul : R₀ ≤ ‖ε' • w‖ := hnorm_smul ▸ (le_max_left R₀ 2).trans hεw_ge
    have hεw_gt1 : 1 < ε' * ‖w‖ := by linarith [(le_max_right R₀ 2).trans hεw_ge]
    have hlog_w_pos : 0 < Real.log ‖w‖ := Real.log_pos (by linarith)
    have hlog_smul_le : Real.log (ε' * ‖w‖) ≤ 2 * Real.log ‖w‖ := by
      have hε'_le1 : ε' ≤ 1 := by
        have : (1 : ℝ) ≤ ((m₀ + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        dsimp [ε', ε]; rw [div_div, div_le_one (by positivity)]; linarith
      calc
        Real.log (ε' * ‖w‖) ≤ Real.log (‖w‖ ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log ‖w‖ := by rw [Real.log_pow]; norm_num
    have hg_smul : 2 ^ (-α) * (Real.log ‖w‖) ^ (-α) ≤
        destructionIntensityThreshold δ ‖ε' • w‖ := by
      rw [destructionIntensityThreshold_def, hnorm_smul]
      calc
        2 ^ (-α) * (Real.log ‖w‖) ^ (-α) = (2 * Real.log ‖w‖) ^ (-α) :=
          (Real.mul_rpow (by norm_num) hlog_w_pos.le).symm
        _ ≤ (Real.log (ε' * ‖w‖)) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (Real.log_pos hεw_gt1) hlog_smul_le (by linarith)
    have hg_split : destructionIntensityThreshold δ' ‖w‖ ≤
        (c * 2 ^ (-α)) * (Real.log ‖w‖) ^ (-α) := by
      rw [destructionIntensityThreshold_def]
      have hpow_eq : (Real.log ‖w‖) ^ (-α) =
          (Real.log ‖w‖) ^ (-(1 / 2 - δ')) * (Real.log ‖w‖) ^ (δ / 2) := by
        rw [← Real.rpow_add hlog_w_pos]; congr 1; dsimp [α, δ']; ring
      rw [hpow_eq]
      have hpos_w : 0 < (Real.log ‖w‖) ^ (-(1 / 2 - δ')) := Real.rpow_pos_of_pos hlog_w_pos _
      calc
        (Real.log ‖w‖) ^ (-(1 / 2 - δ')) = 1 * (Real.log ‖w‖) ^ (-(1 / 2 - δ')) := (one_mul _).symm
        _ ≤ ((c * 2 ^ (-α)) * (Real.log ‖w‖) ^ (δ / 2)) * (Real.log ‖w‖) ^ (-(1 / 2 - δ')) :=
          mul_le_mul_of_nonneg_right hw2 hpos_w.le
        _ = (c * 2 ^ (-α)) * ((Real.log ‖w‖) ^ (-(1 / 2 - δ')) * (Real.log ‖w‖) ^ (δ / 2)) := by
          ring
    calc
      destructionIntensityThreshold δ' ‖w‖ ≤ (c * 2 ^ (-α)) * (Real.log ‖w‖) ^ (-α) := hg_split
      _ = c * (2 ^ (-α) * (Real.log ‖w‖) ^ (-α)) := by ring
      _ ≤ c * destructionIntensityThreshold δ ‖ε' • w‖ :=
        mul_le_mul_of_nonneg_left hg_smul hc.le
      _ ≤ c * lam (ε' • w) :=
        mul_le_mul_of_nonneg_left (hlam_ge (ε' • w) hR₀_smul) hc.le
      _ = lam' w := rfl
  filter_upwards [ae_lossLimit_unitDisc_eq_univ' hδ'₀ hδ'₁ hlam'_meas hlam'_nonneg hlam'_ge
    hN'_ppp, hM.ae_isIntegerValued, hM.ae_sigmaFinite] with ω hω_univ hω_int _
  have hsub : ε' • unitDiscInitial (N' ω) ⊆ markedHoleInitial shape (M ω) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [unitDiscInitial_def, mem_iUnion₂] at hx
    obtain ⟨w, hw_supp, hx_ball⟩ := hx
    obtain ⟨u_sub, hu_sub, hu_pos⟩ := Filter.frequently_smallSets.mp
      (Measure.mem_support_iff.mp hw_supp) (Metric.ball w 1) (Metric.ball_mem_nhds w zero_lt_one)
    have hw_pos : 0 < (N' ω) (Metric.ball w 1) := hu_pos.trans_le (measure_mono hu_sub)
    obtain ⟨p_seq, hp_eq⟩ := hω_int.exists_eq_sum_dirac
    have hex_idx : ∃ k : ℕ, ∃ z e, p_seq k = some (z, e) ∧ e ∈ B_E ∧
        scale z ∈ Metric.ball w 1 := by
      by_contra hno
      push Not at hno
      have hSet_meas : MeasurableSet
          ((Prod.fst ⁻¹' (scale ⁻¹' Metric.ball w 1)) ∩ (Set.univ ×ˢ B_E)) :=
        ((hscale_meas Metric.isOpen_ball.measurableSet).preimage measurable_fst).inter
          (MeasurableSet.univ.prod hB_E_meas)
      have hzero : (N' ω) (Metric.ball w 1) = 0 := by
        dsimp [N']
        rw [Measure.map_apply hscale_meas Metric.isOpen_ball.measurableSet,
          Measure.map_apply measurable_fst (hscale_meas Metric.isOpen_ball.measurableSet),
          Measure.restrict_apply ((hscale_meas Metric.isOpen_ball.measurableSet).preimage
            measurable_fst),
          hp_eq, Measure.sum_apply _ hSet_meas, tsum_eq_zero_iff]
        intro k
        cases hk : p_seq k with
        | none => simp
        | some q =>
          rcases q with ⟨z, e⟩
          simp only [Option.elim_some, Measure.dirac_apply' (z, e) hSet_meas,
            Set.indicator_apply_eq_zero, Pi.one_apply, one_ne_zero, imp_false]
          rintro ⟨hz, _, he⟩
          exact hno k z e hk he hz
      exact hw_pos.ne' hzero
    obtain ⟨k, z, e, hk_eq, heB, hz_ball⟩ := hex_idx
    have hze_supp : (z, e) ∈ (M ω).support := by
      refine Measure.mem_support_iff.mpr (Filter.frequently_smallSets.mpr fun U hU ↦ ?_)
      obtain ⟨V, hVU, hV_open, hzeV⟩ := mem_nhds_iff.mp hU
      refine ⟨V, hVU, ?_⟩
      rw [hp_eq, Measure.sum_apply _ hV_open.measurableSet]
      have h1 : (1 : ℝ≥0∞) ≤ (p_seq k).elim 0 Measure.dirac V := by
        rw [hk_eq, Option.elim_some, Measure.dirac_apply' _ hV_open.measurableSet,
          indicator_of_mem hzeV, Pi.one_apply]
      exact zero_lt_one.trans_le
        (h1.trans (le_tsum (fun i : ℕ ↦ (p_seq i).elim 0 Measure.dirac V) k))
    rw [markedHoleInitial_def]
    refine mem_iUnion₂.mpr ⟨(z, e), hze_supp, ?_⟩
    have hdist : ‖ε' • x - z‖ ≤ ε := by
      have hsub_eq : ε' • x - z = ε' • (x - scale z) := by
        dsimp [scale]; rw [smul_sub, smul_inv_smul₀ hε'.ne']
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hε']
      have hx_le : ‖x - w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_ball
      have hz_lt : ‖w - scale z‖ < 1 := by
        rw [norm_sub_rev]; simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
      have htri : ‖x - scale z‖ ≤ ‖x - w‖ + ‖w - scale z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h2ε : ε' * 2 = ε := div_mul_cancel₀ ε two_ne_zero
      nlinarith
    have hmem_ball : ε' • x - z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ε := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hdist
    exact ⟨ε' • x - z, heB hmem_ball, by simp [vadd_eq_add]⟩
  have hsmul_univ : (ε' • (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) = Set.univ := by
    ext y; simp only [mem_smul_set, mem_univ, true_and, iff_true]
    exact ⟨(ε')⁻¹ • y, smul_inv_smul₀ hε'.ne' y⟩
  refine Set.Subset.antisymm (subset_univ _) ?_
  rw [← hsmul_univ, ← hω_univ, ← lossLimit_smul hε']
  exact lossLimit_mono hsub

/-- Probability-`1` formulation of `ae_lossLimit_markedHole_eq_univ'` (`Corollary 2.9`). -/
theorem ae_lossLimit_markedHole_eq_univ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [TopologicalSpace E] [BorelSpace E] [StandardBorelSpace E]
    {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × E)}
    {Λ : Measure (EuclideanSpace ℝ (Fin 2))} {μH : Measure E} [IsProbabilityMeasure μH]
    {shape : E → Set (EuclideanSpace ℝ (Fin 2))} (hshape : ∀ e, IsHole (shape e) 0)
    (hshape_meas : ∀ m : ℕ, MeasurableSet {e : E |
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / ((m + 1 : ℕ) : ℝ)) ⊆ shape e})
    {lam : EuclideanSpace ℝ (Fin 2) → ℝ} {δ R₀ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hlam_meas : Measurable lam) (hlam_nonneg : ∀ z, 0 ≤ lam z)
    (hlam_ge : ∀ z, R₀ ≤ ‖z‖ → destructionIntensityThreshold δ ‖z‖ ≤ lam z)
    (hΛ : Λ = volume.withDensity (fun z ↦ ENNReal.ofReal (lam z)))
    (hM : IsPoissonRandomMeasure P M (Λ.prod μH)) :
    P {ω | lossLimit (markedHoleInitial shape (M ω)) = Set.univ} = 1 := by
  have : IsProbabilityMeasure P := hM.isProbabilityMeasure
  exact measure_setOf_eq_one_of_ae (ae_lossLimit_markedHole_eq_univ' hshape hshape_meas
    hδ₀ hδ₁ hlam_meas hlam_nonneg hlam_ge hΛ hM)

/-! ### Open problem on sharp phase transition (`Problem 3.9`) -/

/-- Problem 3.9 of Early and Volkov (`arXiv:2606.17792`): existence of a continuous one-parameter
family `g : ℝ → ℝ → ℝ` of positive radial intensity profiles decreasing to `0` at infinity with a
sharp phase transition at a critical parameter `γ_cr : ℝ`. -/
def SharpPhaseTransitionProblem : Prop :=
  ∃ (g : ℝ → ℝ → ℝ) (γ_cr : ℝ),
    (∀ γ r, 0 < r → 0 < g γ r) ∧ (∀ γ, Tendsto (g γ) atTop (𝓝 0)) ∧
    (∀ γ, AntitoneOn (g γ) (Set.Ioi 0)) ∧ (∀ r > 0, Continuous (fun γ ↦ g γ r)) ∧
    ∀ (γ : ℝ) (P : Measure (Measure (EuclideanSpace ℝ (Fin 2))))
      (N : Measure (EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2))),
    IsPoissonRandomMeasure P N (volume.withDensity (fun z ↦ ENNReal.ofReal (g γ ‖z‖))) →
      (γ_cr < γ → P {ω | lossLimit (unitDiscInitial (N ω)) = Set.univ} = 1) ∧
      (γ < γ_cr → P {ω | lossLimit (unitDiscInitial (N ω)) = Set.univ} < 1)

/-- Defining equation for `SharpPhaseTransitionProblem`. -/
theorem sharpPhaseTransitionProblem_def : SharpPhaseTransitionProblem ↔
    ∃ (g : ℝ → ℝ → ℝ) (γ_cr : ℝ),
      (∀ γ r, 0 < r → 0 < g γ r) ∧ (∀ γ, Tendsto (g γ) atTop (𝓝 0)) ∧
      (∀ γ, AntitoneOn (g γ) (Set.Ioi 0)) ∧ (∀ r > 0, Continuous (fun γ ↦ g γ r)) ∧
      ∀ (γ : ℝ) (P : Measure (Measure (EuclideanSpace ℝ (Fin 2))))
        (N : Measure (EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2))),
      IsPoissonRandomMeasure P N (volume.withDensity (fun z ↦ ENNReal.ofReal (g γ ‖z‖))) →
        (γ_cr < γ → P {ω | lossLimit (unitDiscInitial (N ω)) = Set.univ} = 1) ∧
        (γ < γ_cr → P {ω | lossLimit (unitDiscInitial (N ω)) = Set.univ} < 1) :=
  Iff.rfl

end Papers.arxiv_2606_17792
