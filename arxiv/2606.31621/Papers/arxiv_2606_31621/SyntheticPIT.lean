module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wilkinson, Christopher Ferro,
   "Calibrated Probability Forecast Sequences and Measure-Valued Martingales", arXiv:2606.31621,
   https://arxiv.org/abs/2606.31621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2606_31621.FixedEvent
public import «Papers».arxiv_2606_31621.RollingEvent
public import «Papers».arxiv_2606_31621.RevisionCore
public import «Papers».arxiv_2606_31621.SyntheticObservations

/-!
# Synthetic PIT Calibration Tests and Borel Scoring-Rule Tests

This module formalizes the synthetic PIT tests from Section 4 (`\label{syn_PITs}`) and the
Section 7 martingale synthetic-PIT equivalence from
*Calibrated Probability Forecast Sequences and Measure-Valued Martingales* (`arXiv:2606.31621v1`):

* `synPitSeq`, `fixedAutoCalibrated_synPIT_iff`, and `fixedAutoCalibrated_synPIT_iIndepFun`:
  equivalence between auto-calibration of a real-valued fixed-event forecast sequence and
  `𝒰([0, 1])`-uniformity + prefix-independence (and i.i.d. `𝒰([0, 1])` joint law) of the synthetic
  PIT sequence `(Z_0, ..., Z_n)` (Proposition 4.4 `\label{syn_PIT_values}`, lines 392–423).
* `isMeasureMartingale_synPIT_iff` and `isMeasureMartingale_synPIT_iIndepFun`: synthetic-PIT
  characterization of the martingale property for random distribution functions without requiring
  an observation (Section 7 Discussion, line 862).
* `fixedAutoCalibrated_borel_synPIT`: synthetic PIT test for general standard-Borel observations
  via proper scoring rules `Γ_g` (Proposition 4.5, lines 429–455).

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 4 (`\label{syn_PITs}`), lines 392–455: `synPitSeq`, `fixedAutoCalibrated_synPIT_iff`,
  `fixedAutoCalibrated_synPIT_iIndepFun` (`\label{syn_PIT_values}`),
  `fixedAutoCalibrated_borel_synPIT` (Proposition 4.5).
* Section 7 (`\label{discussion}`), line 862: `isMeasureMartingale_synPIT_iff`,
  `isMeasureMartingale_synPIT_iIndepFun`.
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### Section 1: Synthetic PIT Tests for Fixed-Event Sequences & Martingales -/

section SyntheticPITReal

/-- The synthetic PIT sequence `(Z_0, ..., Z_n)` associated with a fixed-event sequence
`(F_0, ..., F_n)` of random distribution functions, real observation `Y`, and independent
uniform draws `U_0, ..., U_{n-1}` and `V_0, ..., V_n` (Section 4, Proposition 4.4, Eq. 395). -/
noncomputable def synPitSeq {Ω : Type*} {n : ℕ} (F : Fin (n + 1) → Ω → CdfFun) (Y : Ω → ℝ)
    (U : Fin n → Ω → ℝ) (V : Fin (n + 1) → Ω → ℝ) : Fin (n + 1) → Ω → ℝ :=
  Fin.snoc (α := fun _ ↦ Ω → ℝ)
    (fun j : Fin n ↦ fun ω ↦
      pitZ (F j.castSucc ω) (quantileCdf (F j.succ ω) (U j ω)) (V j.castSucc ω))
    (fun ω ↦ pitZ (F (Fin.last n) ω) (Y ω) (V (Fin.last n) ω))

/-- Unapplied unfolding characterization of `synPitSeq`. -/
theorem synPitSeq_def {Ω : Type*} {n : ℕ} (F : Fin (n + 1) → Ω → CdfFun) (Y : Ω → ℝ)
    (U : Fin n → Ω → ℝ) (V : Fin (n + 1) → Ω → ℝ) :
    synPitSeq F Y U V = Fin.snoc (α := fun _ ↦ Ω → ℝ)
      (fun j : Fin n ↦ fun ω ↦
        pitZ (F j.castSucc ω) (quantileCdf (F j.succ ω) (U j ω)) (V j.castSucc ω))
      (fun ω ↦ pitZ (F (Fin.last n) ω) (Y ω) (V (Fin.last n) ω)) := by
  unfold synPitSeq
  rfl

/-- Evaluation of `synPitSeq` at a synthetic step `j.castSucc`. -/
@[simp] theorem synPitSeq_castSucc {Ω : Type*} {n : ℕ} (F : Fin (n + 1) → Ω → CdfFun)
    (Y : Ω → ℝ) (U : Fin n → Ω → ℝ) (V : Fin (n + 1) → Ω → ℝ) (j : Fin n) (ω : Ω) :
    synPitSeq F Y U V j.castSucc ω =
      pitZ (F j.castSucc ω) (quantileCdf (F j.succ ω) (U j ω)) (V j.castSucc ω) := by
  simp [synPitSeq]

/-- Evaluation of `synPitSeq` at the final observation step `Fin.last n`. -/
@[simp] theorem synPitSeq_last {Ω : Type*} {n : ℕ} (F : Fin (n + 1) → Ω → CdfFun)
    (Y : Ω → ℝ) (U : Fin n → Ω → ℝ) (V : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    synPitSeq F Y U V (Fin.last n) ω =
      pitZ (F (Fin.last n) ω) (Y ω) (V (Fin.last n) ω) := by
  simp [synPitSeq]

private lemma indep_mono_sp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {m₁ m₂ m₁' m₂' : MeasurableSpace Ω}
    (h : ProbabilityTheory.Indep m₁' m₂' P) (h₁ : m₁ ≤ m₁') (h₂ : m₂ ≤ m₂') :
    ProbabilityTheory.Indep m₁ m₂ P := by
  rw [ProbabilityTheory.Indep_iff] at h ⊢
  intro A B hA hB; exact h A B (h₁ A hA) (h₂ B hB)

private lemma indep_sup_right_of_indep_of_indep_sup_sp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {m₁ m₂ m₃ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h₁₂ : ProbabilityTheory.Indep m₁ m₂ P)
    (h₃ : ProbabilityTheory.Indep m₃ (m₁ ⊔ m₂) P) :
    ProbabilityTheory.Indep m₁ (m₂ ⊔ m₃) P := by
  let p₁ : Set (Set Ω) := {A : Set Ω | MeasurableSet[m₁] A}
  let p₂ : Set (Set Ω) :=
    {S : Set Ω | ∃ (B C : Set Ω), MeasurableSet[m₂] B ∧ MeasurableSet[m₃] C ∧ S = B ∩ C}
  refine ProbabilityTheory.IndepSets.indep (m1 := m₁) (m2 := m₂ ⊔ m₃) hm₁ (sup_le hm₂ hm₃)
    (p1 := p₁) (p2 := p₂) (fun _ h1 _ h2 _ ↦ h1.inter h2) ?_
    (@MeasurableSpace.generateFrom_measurableSet Ω m₁).symm ?_ ?_
  · rintro _ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ _ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
    refine ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, ?_⟩
    ext ω; simp only [mem_inter_iff]; tauto
  · refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · intro B hB; exact MeasurableSpace.measurableSet_generateFrom
          ⟨B, univ, hB, MeasurableSet.univ, by simp⟩
      · intro C hC; exact MeasurableSpace.measurableSet_generateFrom
          ⟨univ, C, MeasurableSet.univ, hC, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨B, C, hB, hC, rfl⟩
      exact (le_sup_left (a := m₂) (b := m₃) B hB).inter (le_sup_right (a := m₂) (b := m₃) C hC)
  · rw [ProbabilityTheory.IndepSets_iff]
    rintro A _ hA ⟨B, C, hB, hC, rfl⟩
    have hAB_meas : MeasurableSet[m₁ ⊔ m₂] (A ∩ B) :=
      (le_sup_left (a := m₁) (b := m₂) A hA).inter (le_sup_right (a := m₁) (b := m₂) B hB)
    have hB_meas : MeasurableSet[m₁ ⊔ m₂] B := le_sup_right (a := m₁) (b := m₂) B hB
    have h1 : P ((A ∩ B) ∩ C) = P (A ∩ B) * P C :=
      (ProbabilityTheory.Indep_iff _ _ P).mp h₃.symm (A ∩ B) C hAB_meas hC
    have h2 : P (A ∩ B) = P A * P B :=
      (ProbabilityTheory.Indep_iff _ _ P).mp h₁₂ A B hA hB
    have h3 : P (B ∩ C) = P B * P C :=
      (ProbabilityTheory.Indep_iff _ _ P).mp h₃.symm B C hB_meas hC
    rw [← inter_assoc, h1, h2, h3, mul_assoc]

private lemma indep_right_sup_of_sup_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {m₁ m₂ m₃ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h_sup : ProbabilityTheory.Indep (m₃ ⊔ m₁) m₂ P)
    (h₃₁ : ProbabilityTheory.Indep m₃ m₁ P) :
    ProbabilityTheory.Indep m₁ (m₂ ⊔ m₃) P :=
  indep_sup_right_of_indep_of_indep_sup_sp hm₁ hm₂ hm₃
    (indep_mono_sp h_sup le_sup_right le_rfl)
    (indep_sup_right_of_indep_of_indep_sup_sp hm₃ hm₁ hm₂ h₃₁ h_sup.symm)

private lemma comap_phiCdf_symm_sp {Ω : Type*} (F : Ω → CdfFun) :
    MeasurableSpace.comap (fun ω ↦ phiCdf.symm (F ω)) inferInstance =
      MeasurableSpace.comap F inferInstance := by
  refine le_antisymm ?_ ?_
  · exact (phiCdf.symm.measurable.comp (Measurable.of_comap_le le_rfl)).comap_le
  · have h_eq : F = fun ω ↦ phiCdf (phiCdf.symm (F ω)) := funext fun ω ↦ by simp
    conv_lhs => rw [h_eq]
    exact (phiCdf.measurable.comp (Measurable.of_comap_le le_rfl)).comap_le

private lemma tupleSigma_phiCdf_symm {Ω : Type*} {k : ℕ} (F : Fin k → Ω → CdfFun) :
    tupleSigma (fun j ω ↦ phiCdf.symm (F j ω)) = tupleSigma F :=
  iSup_congr fun j ↦ comap_phiCdf_symm_sp (F j)

private lemma comap_ae_eq_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {f g : Ω → ℝ} {Ψ : MeasurableSpace Ω}
    (hfg : f =ᵐ[P] g)
    (hind : ProbabilityTheory.Indep (MeasurableSpace.comap f inferInstance) Ψ P) :
    ProbabilityTheory.Indep (MeasurableSpace.comap g inferInstance) Ψ P := by
  rw [ProbabilityTheory.Indep_iff] at hind ⊢
  rintro _ B ⟨E, hE, rfl⟩ hB
  have h1 : g ⁻¹' E =ᵐ[P] f ⁻¹' E := by
    filter_upwards [hfg] with ω hω
    simp only [mem_preimage, hω]
  have h2 : g ⁻¹' E ∩ B =ᵐ[P] f ⁻¹' E ∩ B := by
    filter_upwards [hfg] with ω hω
    simp only [mem_inter_iff, mem_preimage, hω]
  rw [measure_congr h2, measure_congr h1]
  exact hind (f ⁻¹' E) B ⟨E, hE, rfl⟩ hB

private lemma fixedAutoCalibrated_to_rollingAutoCalibrated {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y : Ω → S} (hY : Measurable[mΩ] Y)
    {μ : Fin (n + 1) → Ω → ProbabilityMeasure S} (hμ : ∀ i, Measurable[mΩ] (μ i))
    {X : Fin n → Ω → S} (hX : ∀ j, Measurable[mΩ] (X j))
    (hprod : IsProductCondLaw X (tupleSigma μ ⊔ MeasurableSpace.comap Y inferInstance) P
      (fun j ↦ μ j.succ)) :
    IsFixedAutoCalibrated Y P μ ↔
      IsRollingAutoCalibrated (Fin.snoc (α := fun _ ↦ Ω → S) X Y) P μ := by
  have h_prod_full := isProductCondLaw_snoc_dirac hμ hX hY hprod
  have hX_full : ∀ i, Measurable[mΩ] (Fin.snoc (α := fun _ ↦ Ω → S) X Y i) :=
    Fin.lastCases (by simpa using hY) (fun j ↦ by simpa using hX j)
  have h_tfae := fixedAutoCalibrated_tfae (P := P) hY hμ
  let d : Ω → ProbabilityMeasure S := fun ω ↦ diracProbMeasure (Y ω)
  let μ' : Fin (n + 1 + 1) → Ω → ProbabilityMeasure S :=
    Fin.snoc (α := fun _ ↦ Ω → ProbabilityMeasure S) μ d
  have hd : Measurable[mΩ] d := measurable_diracProbMeasure.comp hY
  have hμ_snoc : ∀ i, Measurable[mΩ] (μ' i) :=
    Fin.lastCases (by simpa [μ'] using hd) (fun j ↦ by simpa [μ'] using hμ j)
  have h_cast_eq : (fun i : Fin (n + 1) ↦ μ' i.castSucc) = μ :=
    funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ Ω → ProbabilityMeasure S) d μ i
  have h_equiv : IsFixedAutoCalibrated Y P μ ↔
      IsMeasureMartingale P (Fin.snoc μ fun ω ↦ diracProbMeasure (Y ω)) := h_tfae.out 2 4
  rw [h_equiv, synthetic_observations_iff hμ_snoc hX_full h_prod_full, h_cast_eq]

private lemma quantile_clamped_condLaw_and_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {F : Fin (n + 1) → Ω → CdfFun} (hF : ∀ i, Measurable[mΩ] (F i))
    {Ψ : MeasurableSpace Ω} (hΨ : Ψ ≤ mΩ)
    {U : Fin n → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    {V_sig : MeasurableSpace Ω} (hV_sig : V_sig ≤ mΩ)
    (hUV_indep_FΨ : ProbabilityTheory.Indep (tupleSigma U ⊔ V_sig) (tupleSigma F ⊔ Ψ) P)
    (hUV_indep : ProbabilityTheory.Indep (tupleSigma U) V_sig P) :
    IsProductCondLaw (clampedSynObs F U)
      (tupleSigma (fun i ω ↦ phiCdf.symm (F i ω)) ⊔ Ψ) P
      (fun j ω ↦ phiCdf.symm (F j.succ ω)) ∧
    ProbabilityTheory.Indep V_sig
      ((tupleSigma F ⊔ Ψ) ⊔ tupleSigma (clampedSynObs F U)) P := by
  have h_sup_eq : tupleSigma (fun j : Fin n ↦ F j.succ) ⊔ (tupleSigma F ⊔ Ψ) = tupleSigma F ⊔ Ψ :=
    sup_of_le_right ((iSup_le fun j : Fin n ↦ le_tupleSigma F j.succ).trans le_sup_left)
  have hU_ind_FΨ : ProbabilityTheory.Indep (tupleSigma U)
      (tupleSigma (fun j : Fin n ↦ F j.succ) ⊔ (tupleSigma F ⊔ Ψ)) P := by
    rw [h_sup_eq]; exact indep_mono_sp hUV_indep_FΨ le_sup_left le_rfl
  have hq := quantile_clamped_product_condLaw (fun j : Fin n ↦ hF j.succ)
    (sup_le (tupleSigma_le hF) hΨ) hU_meas hU_law hU_indep hU_ind_FΨ
  rw [h_sup_eq, ← tupleSigma_phiCdf_symm F, ← clampedSynObs_def F U] at hq
  refine ⟨hq, ?_⟩
  have h1 := indep_right_sup_of_sup_indep hV_sig (sup_le (tupleSigma_le hF) hΨ)
    (tupleSigma_le hU_meas) hUV_indep_FΨ hUV_indep
  have hX_le : tupleSigma (clampedSynObs F U) ≤ (tupleSigma F ⊔ Ψ) ⊔ tupleSigma U := by
    refine iSup_le fun j : Fin n ↦ Measurable.comap_le ?_
    rw [clampedSynObs_coord]
    have hFj : Measurable[(tupleSigma F ⊔ Ψ) ⊔ tupleSigma U] (F j.succ) :=
      (measurable_at_tupleSigma F j.succ).mono (le_sup_left.trans le_sup_left) le_rfl
    have hUj : Measurable[(tupleSigma F ⊔ Ψ) ⊔ tupleSigma U] (U j) :=
      (measurable_at_tupleSigma U j).mono le_sup_right le_rfl
    exact measurable_quantileCdf_clamped.comp (hFj.prodMk hUj)
  exact indep_mono_sp h1 le_rfl (sup_le le_sup_left hX_le)

private lemma clampedSynObs_snoc_V_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y : Ω → ℝ} (hY : Measurable[mΩ] Y)
    {F : Fin (n + 1) → Ω → CdfFun} (hF : ∀ i, Measurable[mΩ] (F i))
    {U : Fin n → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    {V : Fin (n + 1) → Ω → ℝ} (hV_meas : ∀ i, Measurable[mΩ] (V i))
    (hUV_indep_FY : ProbabilityTheory.Indep (tupleSigma U ⊔ tupleSigma V)
      (tupleSigma F ⊔ MeasurableSpace.comap Y inferInstance) P)
    (hUV_indep : ProbabilityTheory.Indep (tupleSigma U) (tupleSigma V) P) :
    ProbabilityTheory.Indep (tupleSigma V)
      (tupleSigma F ⊔ tupleSigma (Fin.snoc (α := fun _ ↦ Ω → ℝ) (clampedSynObs F U) Y)) P := by
  obtain ⟨_, hV_ind⟩ := quantile_clamped_condLaw_and_indep hF hY.comap_le hU_meas hU_law
    hU_indep (tupleSigma_le hV_meas) hUV_indep_FY hUV_indep
  have hX_le : tupleSigma (Fin.snoc (α := fun _ ↦ Ω → ℝ) (clampedSynObs F U) Y) ≤
      (tupleSigma F ⊔ MeasurableSpace.comap Y inferInstance) ⊔
        tupleSigma (clampedSynObs F U) := by
    refine iSup_le fun i ↦ Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last]; exact le_sup_right.trans le_sup_left
    · intro j; simp only [Fin.snoc_castSucc]
      exact (le_tupleSigma (clampedSynObs F U) j).trans le_sup_right
  exact indep_mono_sp hV_ind le_rfl (sup_le (le_sup_left.trans le_sup_left) hX_le)

private lemma pitZ_clamped_ae_eq_synPitSeq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    (F : Fin (n + 1) → Ω → CdfFun) (Y : Ω → ℝ)
    {U : Fin n → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (V : Fin (n + 1) → Ω → ℝ) (i : Fin (n + 1)) :
    (fun ω ↦ pitZ (F i ω) (Fin.snoc (α := fun _ ↦ Ω → ℝ) (clampedSynObs F U) Y i ω) (V i ω)) =ᵐ[P]
      synPitSeq F Y U V i := by
  have hU_Ioo : ∀ᵐ ω ∂P, ∀ j : Fin n, U j ω ∈ Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun j ↦ ae_mem_Ioo_of_hasLaw_uniform (hU_meas j) (hU_law j)
  refine Fin.lastCases (EventuallyEq.of_eq (by simp [synPitSeq])) (fun j ↦ ?_) i
  filter_upwards [hU_Ioo] with ω hω
  simp [synPitSeq, clampIoo_eq_of_mem (hω j)]

private lemma pitZ_clamped_ae_eq_cast {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    (F : Fin (n + 1) → Ω → CdfFun)
    {U : Fin n → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (V : Fin n → Ω → ℝ) (j : Fin n) :
    (fun ω ↦ pitZ (F j.castSucc ω) (clampedSynObs F U j ω) (V j ω)) =ᵐ[P]
      fun ω ↦ pitZ (F j.castSucc ω) (quantileCdf (F j.succ ω) (U j ω)) (V j ω) := by
  filter_upwards [ae_mem_Ioo_of_hasLaw_uniform (hU_meas j) (hU_law j)] with ω hω
  simp [clampIoo_eq_of_mem hω]

private lemma indep_upast_of_disjoint_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {U : Fin n → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    {Ψ_rest : MeasurableSpace Ω} (hΨ_rest : Ψ_rest ≤ mΩ)
    (hU_rest : ProbabilityTheory.Indep (tupleSigma U) Ψ_rest P)
    (S_past S_curr : Set (Fin n)) (h_disj : Disjoint S_past S_curr) :
    ProbabilityTheory.Indep
      (⨆ (j : Fin n) (_ : j ∈ S_past), MeasurableSpace.comap (U j) inferInstance)
      (Ψ_rest ⊔ ⨆ (j : Fin n) (_ : j ∈ S_curr), MeasurableSpace.comap (U j) inferInstance) P := by
  let U_past : MeasurableSpace Ω :=
    ⨆ (j : Fin n) (_ : j ∈ S_past), MeasurableSpace.comap (U j) inferInstance
  let U_curr : MeasurableSpace Ω :=
    ⨆ (j : Fin n) (_ : j ∈ S_curr), MeasurableSpace.comap (U j) inferInstance
  have hU_past_le : U_past ≤ tupleSigma U := iSup₂_le fun j _ ↦ le_tupleSigma U j
  have hU_curr_le : U_curr ≤ tupleSigma U := iSup₂_le fun j _ ↦ le_tupleSigma U j
  have h_past_curr : ProbabilityTheory.Indep U_past U_curr P :=
    ProbabilityTheory.indep_iSup_of_disjoint (fun j ↦ (hU_meas j).comap_le)
      hU_indep.iIndep h_disj
  have h_curr_sup : ProbabilityTheory.Indep U_curr (U_past ⊔ Ψ_rest) P :=
    indep_sup_right_of_indep_of_indep_sup_sp
      (hU_curr_le.trans (tupleSigma_le hU_meas)) (hU_past_le.trans (tupleSigma_le hU_meas))
      hΨ_rest h_past_curr.symm
      (indep_mono_sp hU_rest (sup_le hU_curr_le hU_past_le) le_rfl).symm
  exact indep_sup_right_of_indep_of_indep_sup_sp
    (hU_past_le.trans (tupleSigma_le hU_meas)) hΨ_rest
    (hU_curr_le.trans (tupleSigma_le hU_meas))
    (indep_mono_sp hU_rest hU_past_le le_rfl) h_curr_sup

private lemma synPIT_real_rolling_equiv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y : Ω → ℝ} (hY : Measurable[mΩ] Y)
    {F : Fin (n + 1) → Ω → CdfFun} (hF : ∀ i, Measurable[mΩ] (F i))
    {U : Fin n → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    {V : Fin (n + 1) → Ω → ℝ} (hV_meas : ∀ i, Measurable[mΩ] (V i))
    (hUV_indep_FY : ProbabilityTheory.Indep (tupleSigma U ⊔ tupleSigma V)
      (tupleSigma F ⊔ MeasurableSpace.comap Y inferInstance) P)
    (hUV_indep : ProbabilityTheory.Indep (tupleSigma U) (tupleSigma V) P) :
    IsFixedAutoCalibrated Y P (fun i ω ↦ phiCdf.symm (F i ω)) ↔
      IsRollingAutoCalibratedCdf
        (Fin.snoc (α := fun _ ↦ Ω → ℝ) (clampedSynObs F U) Y) P F := by
  let μ : Fin (n + 1) → Ω → ProbabilityMeasure ℝ := fun i ω ↦ phiCdf.symm (F i ω)
  have hμ : ∀ i, Measurable[mΩ] (μ i) := fun i ↦ phiCdf.symm.measurable.comp (hF i)
  obtain ⟨h_prod_syn, _⟩ := quantile_clamped_condLaw_and_indep hF hY.comap_le hU_meas hU_law
    hU_indep (tupleSigma_le hV_meas) hUV_indep_FY hUV_indep
  rw [fixedAutoCalibrated_to_rollingAutoCalibrated hY hμ
    (measurable_clampedSynObs hF hU_meas) h_prod_syn, isRollingAutoCalibratedCdf_iff (F := F)]

/-- **Proposition 4.4 (`\label{syn_PIT_values}`, equivalence `(i) ↔ (ii)`, lines 392–423)**:
Let `Y` be a real random variable, `(F_0, ..., F_n)` probability forecasts for `Y`, and
`U_0, ..., U_{n-1}, V_0, ..., V_n` i.i.d. `𝒰([0, 1])` random variables independent of
`σ(F_0, ..., F_n, Y)`. Then `(F_0, ..., F_n)` is auto-calibrated for `Y` if and only if each
synthetic PIT value `Z_i = synPitSeq F Y U V i` has law `𝒰([0, 1])` and is independent of
`σ(F_0, ..., F_i)`. -/
theorem fixedAutoCalibrated_synPIT_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y : Ω → ℝ} (hY : Measurable[mΩ] Y)
    {F : Fin (n + 1) → Ω → CdfFun} (hF : ∀ i, Measurable[mΩ] (F i))
    {U : Fin n → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    {V : Fin (n + 1) → Ω → ℝ} (hV_meas : ∀ i, Measurable[mΩ] (V i))
    (hV_law : ∀ i, ProbabilityTheory.HasLaw (V i)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hUV_indep_FY : ProbabilityTheory.Indep (tupleSigma U ⊔ tupleSigma V)
      (tupleSigma F ⊔ MeasurableSpace.comap Y inferInstance) P)
    (hUV_indep : ProbabilityTheory.Indep (tupleSigma U) (tupleSigma V) P) :
    IsFixedAutoCalibrated Y P (fun i ω ↦ phiCdf.symm (F i ω)) ↔
      ∀ i : Fin (n + 1),
        ProbabilityTheory.HasLaw (synPitSeq F Y U V i)
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        ProbabilityTheory.Indep
          (MeasurableSpace.comap (synPitSeq F Y U V i) inferInstance)
          (prefixSigma F i) P := by
  let X_full : Fin (n + 1) → Ω → ℝ := Fin.snoc (α := fun _ ↦ Ω → ℝ) (clampedSynObs F U) Y
  have hX_full : ∀ i, Measurable[mΩ] (X_full i) :=
    Fin.lastCases (by simpa [X_full] using hY)
      (fun j ↦ by simpa [X_full] using measurable_clampedSynObs hF hU_meas j)
  have h_pit_ae := pitZ_clamped_ae_eq_synPitSeq (P := P) F Y hU_meas hU_law V
  have hV_ind_FX := clampedSynObs_snoc_V_indep hY hF hU_meas hU_law hU_indep
    hV_meas hUV_indep_FY hUV_indep
  rw [synPIT_real_rolling_equiv hY hF hU_meas hU_law hU_indep hV_meas hUV_indep_FY hUV_indep,
    rollingAutoCalibrated_pit_iff hF hX_full hV_meas hV_law hV_ind_FX]
  refine forall_congr' fun i ↦ ?_
  have h_law_iff : ProbabilityTheory.HasLaw (fun ω ↦ pitZ (F i ω) (X_full i ω) (V i ω))
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ↔
      ProbabilityTheory.HasLaw (synPitSeq F Y U V i)
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P :=
    ⟨fun h ↦ h.congr (h_pit_ae i).symm, fun h ↦ h.congr (h_pit_ae i)⟩
  have h_ind_iff : ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ pitZ (F i ω) (X_full i ω) (V i ω)) inferInstance)
      (prefixSigma F i) P ↔
      ProbabilityTheory.Indep (MeasurableSpace.comap (synPitSeq F Y U V i) inferInstance)
        (prefixSigma F i) P :=
    ⟨fun h ↦ comap_ae_eq_indep (h_pit_ae i) h, fun h ↦ comap_ae_eq_indep (h_pit_ae i).symm h⟩
  rw [h_law_iff, ← h_ind_iff]
  refine and_congr_right fun _ ↦ ?_
  refine ⟨fun h ↦ indep_mono_sp h le_rfl (prefixSigma_le_rollingSigma F X_full i),
    fun h_ind_pref ↦ ?_⟩
  let Ψ_FY : MeasurableSpace Ω := tupleSigma F ⊔ MeasurableSpace.comap Y inferInstance
  have hΨ_FY : Ψ_FY ≤ mΩ := sup_le (tupleSigma_le hF) hY.comap_le
  let Z_i : Ω → ℝ := fun ω ↦ pitZ (F i ω) (X_full i ω) (V i ω)
  have hZ_i_meas : Measurable[mΩ] Z_i :=
    measurable_pitZ.comp (((hF i).prodMk (hX_full i)).prodMk (hV_meas i))
  let S_past : Set (Fin n) := {j : Fin n | j.castSucc < i}
  let S_curr : Set (Fin n) := {j : Fin n | j.castSucc = i}
  let U_past : MeasurableSpace Ω :=
    ⨆ (j : Fin n) (_ : j ∈ S_past), MeasurableSpace.comap (U j) inferInstance
  let U_curr : MeasurableSpace Ω :=
    ⨆ (j : Fin n) (_ : j ∈ S_curr), MeasurableSpace.comap (U j) inferInstance
  have hU_past_mΩ : U_past ≤ mΩ :=
    (iSup₂_le fun j _ ↦ le_tupleSigma U j).trans (tupleSigma_le hU_meas)
  have hU_ind_FYV : ProbabilityTheory.Indep (tupleSigma U) (Ψ_FY ⊔ tupleSigma V) P :=
    indep_right_sup_of_sup_indep (tupleSigma_le hU_meas) hΨ_FY (tupleSigma_le hV_meas)
      (by rw [sup_comm]; exact hUV_indep_FY) hUV_indep.symm
  have hU_past_ind_all : ProbabilityTheory.Indep U_past ((Ψ_FY ⊔ tupleSigma V) ⊔ U_curr) P :=
    indep_upast_of_disjoint_sub hU_meas hU_indep (sup_le hΨ_FY (tupleSigma_le hV_meas))
      hU_ind_FYV S_past S_curr (Set.disjoint_left.mpr fun _ h1 h2 ↦ ne_of_lt h1 h2)
  have h_target_le : MeasurableSpace.comap Z_i inferInstance ⊔ prefixSigma F i ≤
      (Ψ_FY ⊔ tupleSigma V) ⊔ U_curr := by
    refine sup_le (Measurable.comap_le ?_)
      (((prefixSigma_le_tupleSigma F i).trans le_sup_left).trans (le_sup_left.trans le_sup_left))
    have hFi : Measurable[(Ψ_FY ⊔ tupleSigma V) ⊔ U_curr] (F i) :=
      (measurable_at_tupleSigma F i).mono ((le_sup_left.trans le_sup_left).trans le_sup_left)
        le_rfl
    have hVi : Measurable[(Ψ_FY ⊔ tupleSigma V) ⊔ U_curr] (V i) :=
      (measurable_at_tupleSigma V i).mono (le_sup_right.trans le_sup_left) le_rfl
    have hXi : Measurable[(Ψ_FY ⊔ tupleSigma V) ⊔ U_curr] (X_full i) := by
      induction i using Fin.lastCases with
      | last =>
        simp only [X_full, Fin.snoc_last]
        exact (Measurable.of_comap_le le_rfl).mono
          ((le_sup_right.trans le_sup_left).trans le_sup_left) le_rfl
      | cast j =>
        simp only [X_full, Fin.snoc_castSucc]
        rw [clampedSynObs_coord]
        have hFj' : Measurable[(Ψ_FY ⊔ tupleSigma V) ⊔ U_curr] (F j.succ) :=
          (measurable_at_tupleSigma F j.succ).mono
            ((le_sup_left.trans le_sup_left).trans le_sup_left) le_rfl
        have hUj' : Measurable[(Ψ_FY ⊔ tupleSigma V) ⊔ U_curr] (U j) :=
          Measurable.of_comap_le
            ((le_biSup (fun k : Fin n ↦ MeasurableSpace.comap (U k) inferInstance)
              (rfl : j ∈ S_curr)).trans le_sup_right)
        exact measurable_quantileCdf_clamped.comp (hFj'.prodMk hUj')
    exact measurable_pitZ.comp ((hFi.prodMk hXi).prodMk hVi)
  have h_Z_sup : ProbabilityTheory.Indep (MeasurableSpace.comap Z_i inferInstance)
      (prefixSigma F i ⊔ U_past) P :=
    indep_sup_right_of_indep_of_indep_sup_sp hZ_i_meas.comap_le
      (prefixSigma_le hF i) hU_past_mΩ h_ind_pref
      (indep_mono_sp hU_past_ind_all le_rfl h_target_le)
  have h_roll_le : rollingSigma F X_full i ≤ prefixSigma F i ⊔ U_past := by
    refine sup_le le_sup_left (iSup₂_le fun k hki ↦ ?_)
    have hk_lt : k.1 < n :=
      Nat.lt_of_lt_of_le (Fin.lt_def.mp hki) (Nat.lt_succ_iff.mp i.isLt)
    let j : Fin n := ⟨k.1, hk_lt⟩
    have hk_eq : k = j.castSucc := Fin.ext rfl
    rw [hk_eq] at hki ⊢; simp only [X_full, Fin.snoc_castSucc]; rw [clampedSynObs_coord]
    refine Measurable.comap_le ?_
    have hFj_le : j.succ ≤ i := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hki))
    have hFj : Measurable[prefixSigma F i ⊔ U_past] (F j.succ) :=
      (measurable_at_prefixSigma F hFj_le).mono le_sup_left le_rfl
    have hUj : Measurable[prefixSigma F i ⊔ U_past] (U j) :=
      Measurable.of_comap_le
        ((le_biSup (fun k : Fin n ↦ MeasurableSpace.comap (U k) inferInstance)
          (hki : j ∈ S_past)).trans le_sup_right)
    exact measurable_quantileCdf_clamped.comp (hFj.prodMk hUj)
  exact indep_mono_sp h_Z_sup le_rfl h_roll_le

/-- **Proposition 4.4 (`\label{syn_PIT_values}`, consequence, line 403)**:
Under the hypotheses of `fixedAutoCalibrated_synPIT_iff`, auto-calibration of `(F_0, ..., F_n)`
for `Y` implies that the synthetic PIT values `(Z_0, ..., Z_n)` are i.i.d. `𝒰([0, 1])`. -/
theorem fixedAutoCalibrated_synPIT_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y : Ω → ℝ} (hY : Measurable[mΩ] Y)
    {F : Fin (n + 1) → Ω → CdfFun} (hF : ∀ i, Measurable[mΩ] (F i))
    {U : Fin n → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    {V : Fin (n + 1) → Ω → ℝ} (hV_meas : ∀ i, Measurable[mΩ] (V i))
    (hV_law : ∀ i, ProbabilityTheory.HasLaw (V i)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hV_indep : ProbabilityTheory.iIndepFun V P)
    (hUV_indep_FY : ProbabilityTheory.Indep (tupleSigma U ⊔ tupleSigma V)
      (tupleSigma F ⊔ MeasurableSpace.comap Y inferInstance) P)
    (hUV_indep : ProbabilityTheory.Indep (tupleSigma U) (tupleSigma V) P)
    (hcal : IsFixedAutoCalibrated Y P (fun i ω ↦ phiCdf.symm (F i ω))) :
    ProbabilityTheory.iIndepFun (synPitSeq F Y U V) P ∧
      ∀ i : Fin (n + 1),
        ProbabilityTheory.HasLaw (synPitSeq F Y U V i)
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P := by
  let X_full : Fin (n + 1) → Ω → ℝ := Fin.snoc (α := fun _ ↦ Ω → ℝ) (clampedSynObs F U) Y
  have hX_full : ∀ i, Measurable[mΩ] (X_full i) :=
    Fin.lastCases (by simpa [X_full] using hY)
      (fun j ↦ by simpa [X_full] using measurable_clampedSynObs hF hU_meas j)
  have h_roll := (synPIT_real_rolling_equiv hY hF hU_meas hU_law hU_indep hV_meas
    hUV_indep_FY hUV_indep).mp hcal
  have h_res := rollingAutoCalibrated_iIndepFun_uniform hF hX_full hV_meas hV_law hV_indep
    (clampedSynObs_snoc_V_indep hY hF hU_meas hU_law hU_indep hV_meas hUV_indep_FY hUV_indep)
    h_roll
  have h_eq := pitZ_clamped_ae_eq_synPitSeq (P := P) F Y hU_meas hU_law V
  exact ⟨h_res.1.congr h_eq, fun i ↦ (h_res.2 i).congr (h_eq i).symm⟩

private lemma martingale_synPIT_rolling_equiv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {F : Fin (n + 1) → Ω → CdfFun} (hF : ∀ i, Measurable[mΩ] (F i))
    {U : Fin n → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    {V : Fin n → Ω → ℝ} (hV_meas : ∀ j, Measurable[mΩ] (V j))
    (hUV_indep_F : ProbabilityTheory.Indep (tupleSigma U ⊔ tupleSigma V) (tupleSigma F) P)
    (hUV_indep : ProbabilityTheory.Indep (tupleSigma U) (tupleSigma V) P) :
    IsMeasureMartingale P (fun i ω ↦ phiCdf.symm (F i ω)) ↔
      IsRollingAutoCalibratedCdf (clampedSynObs F U) P (fun j ↦ F j.castSucc) := by
  let μ : Fin (n + 1) → Ω → ProbabilityMeasure ℝ := fun i ω ↦ phiCdf.symm (F i ω)
  have hμ : ∀ i, Measurable[mΩ] (μ i) := fun i ↦ phiCdf.symm.measurable.comp (hF i)
  obtain ⟨h_prod_syn, _⟩ := quantile_clamped_condLaw_and_indep hF bot_le hU_meas hU_law hU_indep
    (tupleSigma_le hV_meas) (by simpa [sup_bot_eq] using hUV_indep_F) hUV_indep
  rw [sup_bot_eq] at h_prod_syn
  rw [synthetic_observations_iff hμ (measurable_clampedSynObs hF hU_meas) h_prod_syn,
    isRollingAutoCalibratedCdf_iff (F := fun j ↦ F j.castSucc)]

private lemma clampedSynObs_cast_V_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {F : Fin (n + 1) → Ω → CdfFun} (hF : ∀ i, Measurable[mΩ] (F i))
    {U : Fin n → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    {V : Fin n → Ω → ℝ} (hV_meas : ∀ j, Measurable[mΩ] (V j))
    (hUV_indep_F : ProbabilityTheory.Indep (tupleSigma U ⊔ tupleSigma V) (tupleSigma F) P)
    (hUV_indep : ProbabilityTheory.Indep (tupleSigma U) (tupleSigma V) P) :
    ProbabilityTheory.Indep (tupleSigma V)
      (tupleSigma (fun j : Fin n ↦ F j.castSucc) ⊔ tupleSigma (clampedSynObs F U)) P := by
  obtain ⟨_, hV_ind⟩ := quantile_clamped_condLaw_and_indep hF bot_le hU_meas hU_law hU_indep
    (tupleSigma_le hV_meas) (by simpa [sup_bot_eq] using hUV_indep_F) hUV_indep
  rw [sup_bot_eq] at hV_ind
  exact indep_mono_sp hV_ind le_rfl
    (sup_le ((iSup_le fun j : Fin n ↦ le_tupleSigma F j.castSucc).trans le_sup_left) le_sup_right)

/-- **Section 7 Discussion (line 862)**:
A sequence `(F_0, ..., F_n)` of random distribution functions induces a measure-valued martingale
`(ϕ⁻¹(F_0), ..., ϕ⁻¹(F_n))` if and only if each synthetic PIT value
`Z_j = Z(F_j, F_{j+1}⁻¹(U_j), V_j)` (`0 ≤ j < n`) has law `𝒰([0, 1])` and is independent of
`σ(F_0, ..., F_j)` (without requiring any observation `Y`). -/
theorem isMeasureMartingale_synPIT_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {F : Fin (n + 1) → Ω → CdfFun} (hF : ∀ i, Measurable[mΩ] (F i))
    {U : Fin n → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    {V : Fin n → Ω → ℝ} (hV_meas : ∀ j, Measurable[mΩ] (V j))
    (hV_law : ∀ j, ProbabilityTheory.HasLaw (V j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hUV_indep_F : ProbabilityTheory.Indep (tupleSigma U ⊔ tupleSigma V) (tupleSigma F) P)
    (hUV_indep : ProbabilityTheory.Indep (tupleSigma U) (tupleSigma V) P) :
    IsMeasureMartingale P (fun i ω ↦ phiCdf.symm (F i ω)) ↔
      ∀ j : Fin n,
        ProbabilityTheory.HasLaw
          (fun ω ↦ pitZ (F j.castSucc ω) (quantileCdf (F j.succ ω) (U j ω)) (V j ω))
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        ProbabilityTheory.Indep
          (MeasurableSpace.comap
            (fun ω ↦ pitZ (F j.castSucc ω) (quantileCdf (F j.succ ω) (U j ω)) (V j ω))
            inferInstance)
          (prefixSigma F j.castSucc) P := by
  let F_cast : Fin n → Ω → CdfFun := fun j ↦ F j.castSucc
  have hF_cast : ∀ j, Measurable[mΩ] (F_cast j) := fun j ↦ hF j.castSucc
  have h_pit_ae := pitZ_clamped_ae_eq_cast (P := P) F hU_meas hU_law V
  have hV_ind_FX := clampedSynObs_cast_V_indep hF hU_meas hU_law hU_indep hV_meas
    hUV_indep_F hUV_indep
  rw [martingale_synPIT_rolling_equiv hF hU_meas hU_law hU_indep hV_meas hUV_indep_F hUV_indep,
    rollingAutoCalibrated_pit_iff hF_cast (measurable_clampedSynObs hF hU_meas)
      hV_meas hV_law hV_ind_FX]
  refine forall_congr' fun j ↦ ?_
  dsimp only [F_cast]
  have h_law_iff : ProbabilityTheory.HasLaw
      (fun ω ↦ pitZ (F j.castSucc ω) (clampedSynObs F U j ω) (V j ω))
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ↔
      ProbabilityTheory.HasLaw
        (fun ω ↦ pitZ (F j.castSucc ω) (quantileCdf (F j.succ ω) (U j ω)) (V j ω))
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P :=
    ⟨fun h ↦ h.congr (h_pit_ae j).symm, fun h ↦ h.congr (h_pit_ae j)⟩
  have h_ind_iff : ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ pitZ (F j.castSucc ω) (clampedSynObs F U j ω) (V j ω))
        inferInstance)
      (prefixSigma F j.castSucc) P ↔
      ProbabilityTheory.Indep
        (MeasurableSpace.comap
          (fun ω ↦ pitZ (F j.castSucc ω) (quantileCdf (F j.succ ω) (U j ω)) (V j ω))
          inferInstance)
        (prefixSigma F j.castSucc) P :=
    ⟨fun h ↦ comap_ae_eq_indep (h_pit_ae j) h, fun h ↦ comap_ae_eq_indep (h_pit_ae j).symm h⟩
  rw [h_law_iff, ← h_ind_iff]
  have h_pref_eq : prefixSigma F_cast j = prefixSigma F j.castSucc := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun k hkj ↦ le_prefixSigma F (Fin.castSucc_le_castSucc_iff.mpr hkj)
    · refine iSup₂_le fun i hij ↦ ?_
      have hi_lt : i.1 < n := Nat.lt_of_le_of_lt hij j.2
      let k : Fin n := ⟨i.1, hi_lt⟩
      have hi_eq : i = k.castSucc := Fin.ext rfl
      rw [hi_eq]; exact le_prefixSigma F_cast (Fin.le_def.mpr hij)
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h_ind_roll
    rw [← h_pref_eq]
    exact indep_mono_sp h_ind_roll le_rfl
      (prefixSigma_le_rollingSigma F_cast (clampedSynObs F U) j)
  · intro h_ind_pref
    let Z_j : Ω → ℝ := fun ω ↦ pitZ (F j.castSucc ω) (clampedSynObs F U j ω) (V j ω)
    have hZ_j_meas : Measurable[mΩ] Z_j :=
      measurable_pitZ.comp
        (((hF j.castSucc).prodMk (measurable_clampedSynObs hF hU_meas j)).prodMk (hV_meas j))
    have hU_ind_FV : ProbabilityTheory.Indep (tupleSigma U) (tupleSigma F ⊔ tupleSigma V) P :=
      indep_right_sup_of_sup_indep (tupleSigma_le hU_meas) (tupleSigma_le hF)
        (tupleSigma_le hV_meas) (by rw [sup_comm]; exact hUV_indep_F) hUV_indep.symm
    have h_past_eq : strictPrefixSigma U j =
        ⨆ (k : Fin n) (_ : k ∈ {k : Fin n | k < j}),
          MeasurableSpace.comap (U k) inferInstance := rfl
    have h_curr_eq : MeasurableSpace.comap (U j) inferInstance =
        ⨆ (k : Fin n) (_ : k ∈ ({j} : Set (Fin n))),
          MeasurableSpace.comap (U k) inferInstance := by
      simp
    have hU_past_ind_rest : ProbabilityTheory.Indep (strictPrefixSigma U j)
        ((tupleSigma F ⊔ tupleSigma V) ⊔ MeasurableSpace.comap (U j) inferInstance) P := by
      rw [h_past_eq, h_curr_eq]
      exact indep_upast_of_disjoint_sub hU_meas hU_indep
        (sup_le (tupleSigma_le hF) (tupleSigma_le hV_meas)) hU_ind_FV
        {k : Fin n | k < j} {j} (Set.disjoint_singleton_right.mpr (lt_irrefl j))
    have h_target_le : MeasurableSpace.comap Z_j inferInstance ⊔ prefixSigma F j.castSucc ≤
        (tupleSigma F ⊔ tupleSigma V) ⊔ MeasurableSpace.comap (U j) inferInstance := by
      refine sup_le (Measurable.comap_le ?_)
        (((prefixSigma_le_tupleSigma F j.castSucc).trans le_sup_left).trans le_sup_left)
      have hFj : Measurable[(tupleSigma F ⊔ tupleSigma V) ⊔
          MeasurableSpace.comap (U j) inferInstance] (F j.castSucc) :=
        (measurable_at_tupleSigma F j.castSucc).mono (le_sup_left.trans le_sup_left) le_rfl
      have hFj1 : Measurable[(tupleSigma F ⊔ tupleSigma V) ⊔
          MeasurableSpace.comap (U j) inferInstance] (F j.succ) :=
        (measurable_at_tupleSigma F j.succ).mono (le_sup_left.trans le_sup_left) le_rfl
      have hUj : Measurable[(tupleSigma F ⊔ tupleSigma V) ⊔
          MeasurableSpace.comap (U j) inferInstance] (U j) :=
        Measurable.of_comap_le le_sup_right
      have hVj : Measurable[(tupleSigma F ⊔ tupleSigma V) ⊔
          MeasurableSpace.comap (U j) inferInstance] (V j) :=
        (measurable_at_tupleSigma V j).mono (le_sup_right.trans le_sup_left) le_rfl
      have hZ_eq : Z_j = fun ω ↦
          pitZ (F j.castSucc ω) (quantileCdf (F j.succ ω) (clampIoo (U j ω)).1) (V j ω) := by
        ext ω; simp only [Z_j, clampedSynObs_apply]
      rw [hZ_eq]
      exact measurable_pitZ.comp
        ((hFj.prodMk (measurable_quantileCdf_clamped.comp (hFj1.prodMk hUj))).prodMk hVj)
    have h_Z_sup : ProbabilityTheory.Indep (MeasurableSpace.comap Z_j inferInstance)
        (prefixSigma F j.castSucc ⊔ strictPrefixSigma U j) P :=
      indep_sup_right_of_indep_of_indep_sup_sp hZ_j_meas.comap_le
        (prefixSigma_le hF j.castSucc) (strictPrefixSigma_le hU_meas j) h_ind_pref
        (indep_mono_sp hU_past_ind_rest le_rfl h_target_le)
    have h_roll_le : rollingSigma F_cast (clampedSynObs F U) j ≤
        prefixSigma F j.castSucc ⊔ strictPrefixSigma U j := by
      have h_roll_eq : rollingSigma F_cast (clampedSynObs F U) j =
          prefixSigma F j.castSucc ⊔ strictPrefixSigma (clampedSynObs F U) j := by
        rw [← h_pref_eq]; rfl
      rw [h_roll_eq]
      refine sup_le le_sup_left (iSup₂_le fun k hkj ↦ ?_)
      rw [clampedSynObs_coord]; refine Measurable.comap_le ?_
      have hFk_le : k.succ ≤ j.castSucc := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hkj))
      have hFk : Measurable[prefixSigma F j.castSucc ⊔ strictPrefixSigma U j] (F k.succ) :=
        (measurable_at_prefixSigma F hFk_le).mono le_sup_left le_rfl
      have hUk : Measurable[prefixSigma F j.castSucc ⊔ strictPrefixSigma U j] (U k) :=
        (measurable_at_strictPrefixSigma U hkj).mono le_sup_right le_rfl
      exact measurable_quantileCdf_clamped.comp (hFk.prodMk hUk)
    exact indep_mono_sp h_Z_sup le_rfl h_roll_le

/-- **Section 7 Discussion (consequence, line 862)**:
If `(ϕ⁻¹(F_0), ..., ϕ⁻¹(F_n))` is a measure-valued martingale, then the synthetic PIT values
`Z_j = Z(F_j, F_{j+1}⁻¹(U_j), V_j)` (`0 ≤ j < n`) are i.i.d. `𝒰([0, 1])`. -/
theorem isMeasureMartingale_synPIT_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {F : Fin (n + 1) → Ω → CdfFun} (hF : ∀ i, Measurable[mΩ] (F i))
    {U : Fin n → Ω → ℝ} (hU_meas : ∀ j, Measurable[mΩ] (U j))
    (hU_law : ∀ j, ProbabilityTheory.HasLaw (U j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU_indep : ProbabilityTheory.iIndepFun U P)
    {V : Fin n → Ω → ℝ} (hV_meas : ∀ j, Measurable[mΩ] (V j))
    (hV_law : ∀ j, ProbabilityTheory.HasLaw (V j)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hV_indep : ProbabilityTheory.iIndepFun V P)
    (hUV_indep_F : ProbabilityTheory.Indep (tupleSigma U ⊔ tupleSigma V) (tupleSigma F) P)
    (hUV_indep : ProbabilityTheory.Indep (tupleSigma U) (tupleSigma V) P)
    (hmart : IsMeasureMartingale P (fun i ω ↦ phiCdf.symm (F i ω))) :
    ProbabilityTheory.iIndepFun
      (fun (j : Fin n) (ω : Ω) ↦
        pitZ (F j.castSucc ω) (quantileCdf (F j.succ ω) (U j ω)) (V j ω)) P ∧
      ∀ j : Fin n,
        ProbabilityTheory.HasLaw
          (fun ω ↦ pitZ (F j.castSucc ω) (quantileCdf (F j.succ ω) (U j ω)) (V j ω))
          ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P := by
  have h_roll := (martingale_synPIT_rolling_equiv hF hU_meas hU_law hU_indep hV_meas
    hUV_indep_F hUV_indep).mp hmart
  have h_res := rollingAutoCalibrated_iIndepFun_uniform (fun j ↦ hF j.castSucc)
    (measurable_clampedSynObs hF hU_meas) hV_meas hV_law hV_indep
    (clampedSynObs_cast_V_indep hF hU_meas hU_law hU_indep hV_meas hUV_indep_F hUV_indep) h_roll
  have h_eq := pitZ_clamped_ae_eq_cast (P := P) F hU_meas hU_law V
  exact ⟨h_res.1.congr h_eq, fun j ↦ (h_res.2 j).congr (h_eq j).symm⟩

end SyntheticPITReal

/-! ### Section 2: General Borel-Space Synthetic PIT Test (Proposition 4.5) -/

section SyntheticPITBorel

private lemma isCondCdfVersion_scoreTransform_at_rollingSigma
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S]
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {μ : Fin (n + 1) → Ω → ProbabilityMeasure S} {X : Fin (n + 1) → Ω → S}
    (hμ : ∀ i, Measurable[mΩ] (μ i)) (hX : ∀ i, Measurable[mΩ] (X i))
    (g : ProbabilityMeasure S × S → ℝ) (hg : Measurable g)
    (hcal : IsRollingAutoCalibrated X P μ) (i : Fin (n + 1)) :
    IsCondCdfVersion (fun ω ↦ g (μ i ω, X i ω)) (rollingSigma μ X i) P
      (fun ω ↦ scoreTransformCdf g hg (μ i ω)) := by
  let Ψ : MeasurableSpace Ω := rollingSigma μ X i
  have hΨ : Ψ ≤ mΩ := rollingSigma_le hμ hX i
  let Y' : Ω → ℝ := fun ω ↦ g (μ i ω, X i ω)
  let F' : Ω → CdfFun := fun ω ↦ scoreTransformCdf g hg (μ i ω)
  have hY' : Measurable[mΩ] Y' := hg.comp ((hμ i).prodMk (hX i))
  have hF' : Measurable[Ψ] F' :=
    (measurable_scoreTransformCdf g hg).comp (measurable_fst_at_rollingSigma μ X i)
  refine isCondCdfVersion_iff.mpr ⟨hF', fun y ↦ ?_⟩
  have h_ce_target := condCdf_apply_ae_eq_condExp P hΨ hY' y
  let Sg : Set (ProbabilityMeasure S × S) := {q : ProbabilityMeasure S × S | g q ≤ y}
  let Sp : Set (Ω × S) := {p : Ω × S | (μ i p.1, p.2) ∈ Sg}
  let H : Ω × S → ℝ := fun p ↦ Sg.indicator (fun _ ↦ (1 : ℝ)) (μ i p.1, p.2)
  have hH : Measurable[Ψ.prod inferInstance] H := by
    have h_pair : Measurable[Ψ.prod inferInstance] (fun p : Ω × S ↦ (μ i p.1, p.2)) :=
      ((measurable_fst_at_rollingSigma μ X i).comp measurable_fst).prodMk measurable_snd
    have h_set : MeasurableSet Sg := hg measurableSet_Iic
    have h_eq : H = Sp.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p; by_cases hp : g (μ i p.1, p.2) ≤ y
      · exact (Set.indicator_of_mem (s := Sg) hp (fun _ ↦ (1 : ℝ))).trans
          (Set.indicator_of_mem (s := Sp) hp (fun _ ↦ (1 : ℝ))).symm
      · exact (Set.indicator_of_notMem (s := Sg) hp (fun _ ↦ (1 : ℝ))).trans
          (Set.indicator_of_notMem (s := Sp) hp (fun _ ↦ (1 : ℝ))).symm
    rw [h_eq]; exact measurable_const.indicator (h_pair h_set)
  have hH_comp : (fun ω ↦ H (ω, X i ω)) = (Y' ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hω : g (μ i ω, X i ω) ≤ y
    · exact (Set.indicator_of_mem (s := Sg) hω (fun _ ↦ (1 : ℝ))).trans
        (Set.indicator_of_mem (s := Y' ⁻¹' Iic y) hω (fun _ ↦ (1 : ℝ))).symm
    · exact (Set.indicator_of_notMem (s := Sg) hω (fun _ ↦ (1 : ℝ))).trans
        (Set.indicator_of_notMem (s := Y' ⁻¹' Iic y) hω (fun _ ↦ (1 : ℝ))).symm
  have hH_int : Integrable (fun ω ↦ H (ω, X i ω)) P := by
    rw [hH_comp]; exact (integrable_const (1 : ℝ)).indicator (hY' measurableSet_Iic)
  have h_disint := disintegration_condExp (hX i) hΨ hH hH_int
  rw [hH_comp] at h_disint
  have h_law_ae : condLaw (X i) Ψ P =ᵐ[P] μ i :=
    (ae_eq_condLaw_of_isCondLawVersion ((isRollingAutoCalibrated_def.mp hcal) i)).symm
  filter_upwards [h_ce_target, h_disint, h_law_ae] with ω h1 h2 h3
  rw [h1, h2, h3]
  let Ss : Set S := {s : S | g (μ i ω, s) ≤ y}
  have h_slice : MeasurableSet Ss :=
    (hg.comp (measurable_const.prodMk measurable_id)) measurableSet_Iic
  have h_ind_s : (fun s : S ↦ H (ω, s)) = Ss.indicator (fun _ ↦ (1 : ℝ)) := by
    ext s; by_cases hs : g (μ i ω, s) ≤ y
    · exact (Set.indicator_of_mem (s := Sg) hs (fun _ ↦ (1 : ℝ))).trans
        (Set.indicator_of_mem (s := Ss) hs (fun _ ↦ (1 : ℝ))).symm
    · exact (Set.indicator_of_notMem (s := Sg) hs (fun _ ↦ (1 : ℝ))).trans
        (Set.indicator_of_notMem (s := Ss) hs (fun _ ↦ (1 : ℝ))).symm
  rw [h_ind_s, integral_indicator h_slice, setIntegral_const, smul_eq_mul, mul_one]
  dsimp only [Ss]
  exact scoreTransformCdf_apply g hg (μ i ω) y

/-- **Proposition 4.5 (lines 429–455)**:
Let `Y` be a random element in a standard Borel space `S`, `(μ_0, ..., μ_n)` an auto-calibrated
fixed-event sequence of probability forecasts for `Y`, `g : ProbabilityMeasure S × S → ℝ` a
jointly measurable scoring function, `(X_0, ..., X_{n-1})` synthetic observations satisfying
`ℒ((X_0, ..., X_{n-1}) | μ_0, ..., μ_n, Y) = μ_1 ⊗ ... ⊗ μ_n`, and `V_0, ..., V_n` i.i.d.
`𝒰([0, 1])` random variables independent of `σ(μ_0, ..., μ_n, Y, X_0, ..., X_{n-1})`.
Then each transformed synthetic PIT value `Z_i` (`0 ≤ i ≤ n`) has law `𝒰([0, 1])` and is
independent of `σ(μ_0, ..., μ_i)`, and `(Z_0, ..., Z_n)` are i.i.d. `𝒰([0, 1])`. -/
theorem fixedAutoCalibrated_borel_synPIT {Ω S : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y : Ω → S} (hY : Measurable[mΩ] Y)
    {μ : Fin (n + 1) → Ω → ProbabilityMeasure S} (hμ : ∀ i, Measurable[mΩ] (μ i))
    (g : ProbabilityMeasure S × S → ℝ) (hg : Measurable g)
    {X : Fin n → Ω → S} (hX : ∀ j, Measurable[mΩ] (X j))
    {V : Fin (n + 1) → Ω → ℝ} (hV_meas : ∀ i, Measurable[mΩ] (V i))
    (hV_law : ∀ i, ProbabilityTheory.HasLaw (V i)
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hV_indep : ProbabilityTheory.iIndepFun V P)
    (hcal : IsFixedAutoCalibrated Y P μ)
    (hprod : IsProductCondLaw X (tupleSigma μ ⊔ MeasurableSpace.comap Y inferInstance) P
      (fun j ↦ μ j.succ))
    (hV_indep_μYX : ProbabilityTheory.Indep (tupleSigma V)
      (tupleSigma μ ⊔ MeasurableSpace.comap Y inferInstance ⊔ tupleSigma X) P) :
    let Z : Fin (n + 1) → Ω → ℝ := Fin.snoc (α := fun _ ↦ Ω → ℝ)
      (fun j : Fin n ↦ fun ω ↦
        pitZ (scoreTransformCdf g hg (μ j.castSucc ω)) (g (μ j.castSucc ω, X j ω))
          (V j.castSucc ω))
      (fun ω ↦
        pitZ (scoreTransformCdf g hg (μ (Fin.last n) ω)) (g (μ (Fin.last n) ω, Y ω))
          (V (Fin.last n) ω))
    (∀ i : Fin (n + 1),
      ProbabilityTheory.HasLaw (Z i) ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
      ProbabilityTheory.Indep (MeasurableSpace.comap (Z i) inferInstance) (prefixSigma μ i) P) ∧
      ProbabilityTheory.iIndepFun Z P := by
  intro Z
  let X_full : Fin (n + 1) → Ω → S := Fin.snoc (α := fun _ ↦ Ω → S) X Y
  have hX_full : ∀ i, Measurable[mΩ] (X_full i) :=
    Fin.lastCases (by simpa [X_full] using hY) (fun j ↦ by simpa [X_full] using hX j)
  let F_g : Fin (n + 1) → Ω → CdfFun := fun i ω ↦ scoreTransformCdf g hg (μ i ω)
  let Y_g : Fin (n + 1) → Ω → ℝ := fun i ω ↦ g (μ i ω, X_full i ω)
  have hF_g : ∀ i, Measurable[mΩ] (F_g i) := fun i ↦
    (measurable_scoreTransformCdf g hg).comp (hμ i)
  have hY_g : ∀ i, Measurable[mΩ] (Y_g i) := fun i ↦ hg.comp ((hμ i).prodMk (hX_full i))
  have hZ_eq : Z = fun i ω ↦ pitZ (F_g i ω) (Y_g i ω) (V i ω) := by
    ext i ω
    refine Fin.lastCases (by simp [Z, F_g, Y_g, X_full])
      (fun j ↦ by simp [Z, F_g, Y_g, X_full]) i
  have h_roll_μ : IsRollingAutoCalibrated X_full P μ :=
    (fixedAutoCalibrated_to_rollingAutoCalibrated hY hμ hX hprod).mp hcal
  have h_roll_g : IsRollingAutoCalibratedCdf Y_g P F_g :=
    rollingAutoCalibrated_scoreTransform hμ hX_full g hg h_roll_μ
  have h_big_le : tupleSigma μ ⊔ tupleSigma X_full ≤
      tupleSigma μ ⊔ MeasurableSpace.comap Y inferInstance ⊔ tupleSigma X := by
    refine sup_le (le_sup_left.trans le_sup_left) (iSup_le fun i ↦ Fin.lastCases ?_ ?_ i)
    · simp only [X_full, Fin.snoc_last]; exact le_sup_right.trans le_sup_left
    · intro j; simp only [X_full, Fin.snoc_castSucc]; exact (le_tupleSigma X j).trans le_sup_right
  have hV_ind_FgYg : ProbabilityTheory.Indep (tupleSigma V)
      (tupleSigma F_g ⊔ tupleSigma Y_g) P := by
    have hFg_le : tupleSigma F_g ≤ tupleSigma μ :=
      iSup_le fun i ↦ Measurable.comap_le
        ((measurable_scoreTransformCdf g hg).comp (measurable_at_tupleSigma μ i))
    have hYg_le : tupleSigma Y_g ≤ tupleSigma μ ⊔ tupleSigma X_full := by
      refine iSup_le fun i ↦ Measurable.comap_le ?_
      have hμi : Measurable[tupleSigma μ ⊔ tupleSigma X_full] (μ i) :=
        (measurable_at_tupleSigma μ i).mono le_sup_left le_rfl
      have hXi : Measurable[tupleSigma μ ⊔ tupleSigma X_full] (X_full i) :=
        (measurable_at_tupleSigma X_full i).mono le_sup_right le_rfl
      exact hg.comp (hμi.prodMk hXi)
    exact indep_mono_sp hV_indep_μYX le_rfl
      ((sup_le (hFg_le.trans le_sup_left) hYg_le).trans h_big_le)
  have h_iid := rollingAutoCalibrated_iIndepFun_uniform hF_g hY_g hV_meas hV_law hV_indep
    hV_ind_FgYg h_roll_g
  rw [hZ_eq]
  refine ⟨fun i ↦ ⟨h_iid.2 i, ?_⟩, h_iid.1⟩
  have h_ideal := isCondCdfVersion_scoreTransform_at_rollingSigma hμ hX_full g hg h_roll_μ i
  have hVi_ind : ProbabilityTheory.Indep (MeasurableSpace.comap (V i) inferInstance)
      (rollingSigma μ X_full i ⊔ MeasurableSpace.comap (Y_g i) inferInstance) P := by
    refine indep_mono_sp hV_indep_μYX (le_tupleSigma V i) (sup_le ?_ ?_)
    · exact ((rollingSigma_le (mΩ := tupleSigma μ ⊔ tupleSigma X_full)
        (fun j ↦ (measurable_at_tupleSigma μ j).mono le_sup_left le_rfl)
        (fun j ↦ (measurable_at_tupleSigma X_full j).mono le_sup_right le_rfl) i)).trans h_big_le
    · have hYg_i : MeasurableSpace.comap (Y_g i) inferInstance ≤
          tupleSigma μ ⊔ tupleSigma X_full := by
        refine Measurable.comap_le ?_
        have hμi : Measurable[tupleSigma μ ⊔ tupleSigma X_full] (μ i) :=
          (measurable_at_tupleSigma μ i).mono le_sup_left le_rfl
        have hXi : Measurable[tupleSigma μ ⊔ tupleSigma X_full] (X_full i) :=
          (measurable_at_tupleSigma X_full i).mono le_sup_right le_rfl
        exact hg.comp (hμi.prodMk hXi)
      exact hYg_i.trans h_big_le
  have h_pit_i := (ideallyCalibrated_pit_iff (rollingSigma_le hμ hX_full i)
    (hY_g i) (hV_meas i) (hV_law i) hVi_ind).mp h_ideal
  exact indep_mono_sp h_pit_i.2.2 le_rfl (prefixSigma_le_rollingSigma μ X_full i)

end SyntheticPITBorel

end Papers.arxiv_2606_31621
