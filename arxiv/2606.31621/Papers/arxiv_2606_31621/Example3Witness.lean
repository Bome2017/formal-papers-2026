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

public import «Papers».arxiv_2606_31621.Defs
public import «Papers».arxiv_2606_31621.FixedEvent
public import «Papers».arxiv_2606_31621.RollingEvent
public import «Papers».arxiv_2606_31621.SyntheticObservations
public import «Papers».arxiv_2606_31621.SyntheticPIT
public import «Papers».arxiv_2606_31621.GaussianCalc
public import «Papers».arxiv_2606_31621.Example3Defs
public import «Papers».arxiv_2606_31621.Examples
public import «Papers».arxiv_2606_31621.Example3
public import «Papers».arxiv_2606_31621.Example3Calibration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Example 6.3 (Part III): Joint Synthetic PIT Independence & Non-Vacuity Witnesses

This module completes Section 6 (`main.tex`, lines 596–851) of Wilkinson and Ferro,
*Calibrated Probability Forecast Sequences and Measure-Valued Martingales* (`arXiv:2606.31621v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `ex3_Z12_Z23_iIndepFun`: mutual independence and `𝒰([0, 1])` distribution of the adjacent
  synthetic PIT pair `(Z₁₂, Z₂₃)` in Example 6.3 (lines 681, 813).
* `ex3_synPitSeq_iIndepFun`: mutual independence and `𝒰([0, 1])` distribution of the full
  3-step synthetic PIT sequence `(Z₁₂, Z₂₃, Z₃)` of `(F₁, F₂, F₃)` for `Y`.
* `ex3_exists_joint_setup` and `gaussian_examples_exists_joint_setup`: explicit product-space
  non-vacuity witnesses establishing that all standing law and independence hypotheses of Examples
  6.1, 6.2, and 6.3 are jointly satisfiable.
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

private noncomputable def unifUnitMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)

private instance instIsProbUnifUnitMeasure : IsProbabilityMeasure unifUnitMeasure :=
  ⟨by rw [unifUnitMeasure, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one]⟩

private noncomputable def gaussExMeasure (n : ℕ)
    (i : ℕ ⊕ (Fin (n - 1) ⊕ Fin (n - 1))) : Measure ℝ :=
  Sum.elim (fun _ ↦ gaussianReal 0 1)
    (Sum.elim (fun _ ↦ unifUnitMeasure) (fun _ ↦ unifUnitMeasure)) i

private instance instIsProbGaussEx (n : ℕ) (i : ℕ ⊕ (Fin (n - 1) ⊕ Fin (n - 1))) :
    IsProbabilityMeasure (gaussExMeasure n i) := by
  rcases i with _ | (_ | _) <;> [dsimp [gaussExMeasure]; dsimp [gaussExMeasure];
    dsimp [gaussExMeasure]] <;> infer_instance

private lemma indep_mono_ex3w {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    {m₁ m₂ m₁' m₂' : MeasurableSpace Ω} (h : Indep m₁' m₂' P) (h₁ : m₁ ≤ m₁') (h₂ : m₂ ≤ m₂') :
    Indep m₁ m₂ P := by
  rw [Indep_iff] at h ⊢
  intro A B hA hB
  exact h A B (h₁ A hA) (h₂ B hB)

private lemma comap_ae_eq_indep_ex3w {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} {f g : Ω → ℝ} {Ψ : MeasurableSpace Ω}
    (hfg : f =ᵐ[P] g) (hind : Indep (MeasurableSpace.comap f inferInstance) Ψ P) :
    Indep (MeasurableSpace.comap g inferInstance) Ψ P := by
  rw [Indep_iff] at hind ⊢
  rintro _ B ⟨E, hE, rfl⟩ hB
  have h1 : g ⁻¹' E =ᵐ[P] f ⁻¹' E := hfg.mono fun ω hω ↦ by simp only [mem_preimage, hω]
  have h2 : g ⁻¹' E ∩ B =ᵐ[P] f ⁻¹' E ∩ B :=
    hfg.mono fun ω hω ↦ by simp only [mem_inter_iff, mem_preimage, hω]
  rw [measure_congr h2, measure_congr h1]
  exact hind (f ⁻¹' E) B ⟨E, hE, rfl⟩ hB

private lemma indep_sup_right_ex3w {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] {m₁ m₂ m₃ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h₁₂ : Indep m₁ m₂ P) (h₃ : Indep m₃ (m₁ ⊔ m₂) P) :
    Indep m₁ (m₂ ⊔ m₃) P := by
  let p₁ : Set (Set Ω) := {A : Set Ω | MeasurableSet[m₁] A}
  let p₂ : Set (Set Ω) :=
    {S : Set Ω | ∃ (B C : Set Ω), MeasurableSet[m₂] B ∧ MeasurableSet[m₃] C ∧ S = B ∩ C}
  refine IndepSets.indep (m1 := m₁) (m2 := m₂ ⊔ m₃) hm₁ (sup_le hm₂ hm₃)
    (p1 := p₁) (p2 := p₂) (fun _ h1 _ h2 _ ↦ h1.inter h2) ?_
    (@MeasurableSpace.generateFrom_measurableSet Ω m₁).symm ?_ ?_
  · rintro _ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ _ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
    exact ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, by ext ω; simp; tauto⟩
  · refine le_antisymm (sup_le (fun B hB ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨B, univ, hB, MeasurableSet.univ, by simp⟩) (fun C hC ↦
      MeasurableSpace.measurableSet_generateFrom ⟨univ, C, MeasurableSet.univ, hC, by simp⟩)) ?_
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨B, C, hB, hC, rfl⟩
    exact (le_sup_left (a := m₂) (b := m₃) B hB).inter (le_sup_right (a := m₂) (b := m₃) C hC)
  · rw [IndepSets_iff]
    rintro A _ hA ⟨B, C, hB, hC, rfl⟩
    have hAB : MeasurableSet[m₁ ⊔ m₂] (A ∩ B) :=
      (le_sup_left (a := m₁) (b := m₂) A hA).inter (le_sup_right (a := m₁) (b := m₂) B hB)
    have hBm : MeasurableSet[m₁ ⊔ m₂] B := le_sup_right (a := m₁) (b := m₂) B hB
    have h1 : P ((A ∩ B) ∩ C) = P (A ∩ B) * P C :=
      (Indep_iff _ _ P).mp h₃.symm (A ∩ B) C hAB hC
    have h2 : P (A ∩ B) = P A * P B := (Indep_iff _ _ P).mp h₁₂ A B hA hB
    have h3 : P (B ∩ C) = P B * P C := (Indep_iff _ _ P).mp h₃.symm B C hBm hC
    rw [← inter_assoc, h1, h2, h3, mul_assoc]

private lemma pitZ_ex3F3_self_w (y v : ℝ) : pitZ (ex3F3 y) y v = v := by
  have hl : leftLimCdf (ex3F3 y) y = 0 := by
    rw [leftLimCdf_eq_iSup]
    refine le_antisymm (ciSup_le fun n ↦ ?_)
      (leftLimCdf_eq_iSup (ex3F3 y) y ▸ leftLimCdf_nonneg (ex3F3 y) y)
    rw [ex3F3_apply, ite_eq_left (by simp only [sub_lt_self_iff]; positivity)]
  have hr : ex3F3 y y = 1 := by rw [ex3F3_apply, ite_eq_right (lt_irrefl y)]
  rw [pitZ_apply, hl, hr]
  ring

/-- **Example 6.3 (lines 681, 813)**: The adjacent synthetic PIT values `Z₁₂ = Z(F₁, F₂⁻¹(U₂), V₁)`
and `Z₂₃ = Z(F₂, F₃⁻¹(U₃), V₂)` are i.i.d. `𝒰([0, 1])`. -/
theorem ex3_Z12_Z23_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X Y U2 U3 V1 V2 : Ω → ℝ}
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B)
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    (hU2 : Measurable[mΩ] U2) (hU3 : Measurable[mΩ] U3)
    (hA_law : HasLaw A ex3BernoulliHalf P) (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU2_law : HasLaw U2 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU3_law : HasLaw U3 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (h_ind : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance, MeasurableSpace.comap U2 inferInstance,
      MeasurableSpace.comap U3 inferInstance]) P) :
    let Z12 : Ω → ℝ := fun ω ↦
      pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F2 (B ω) (X ω)) (U2 ω)) (V1 ω)
    let Z23 : Ω → ℝ := fun ω ↦
      pitZ (ex3F2 (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V2 ω)
    iIndepFun ![Z12, Z23] P ∧
      HasLaw Z12 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
      HasLaw Z23 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P := by
  intro Z12 Z23
  let m6 : Fin 6 → MeasurableSpace Ω :=
    ![MeasurableSpace.comap A inferInstance, MeasurableSpace.comap B inferInstance,
      MeasurableSpace.comap X inferInstance, MeasurableSpace.comap Y inferInstance,
      MeasurableSpace.comap U2 inferInstance, MeasurableSpace.comap U3 inferInstance]
  have hm6 : ∀ k : Fin 6, m6 k ≤ mΩ := fun k ↦ by
    fin_cases k
    · exact hA.comap_le
    · exact hB.comap_le
    · exact hX.comap_le
    · exact hY.comap_le
    · exact hU2.comap_le
    · exact hU3.comap_le
  have h_sub : ∀ {S T : Set (Fin 6)}, Disjoint S T →
      Indep (⨆ k ∈ S, m6 k) (⨆ k ∈ T, m6 k) P := fun hST ↦ indep_iSup_of_disjoint hm6 h_ind hST
  have hBX_ind : IndepFun B X P := by
    have h := h_sub (S := {1}) (T :=
      {2}) (by rw [Set.disjoint_left]; intro k h1 h2; cases h1; cases h2)
    exact indep_mono_ex3w h (le_biSup m6 (mem_singleton 1)) (le_biSup m6 (mem_singleton 2))
  have hY_ind_BX : Indep (MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance) P := by
    have h := h_sub (S := {3}) (T := {1, 2}) (by
      rw [Set.disjoint_left]; intro k h1 h2; cases h1
      rcases h2 with h | h <;> cases h)
    refine indep_mono_ex3w h (le_biSup m6 (mem_singleton 3)) (sup_le ?_ ?_)
    · exact le_biSup m6 (mem_insert 1 {2})
    · exact le_biSup m6 (mem_insert_of_mem 1 (mem_singleton 2))
  have hA_ind_BX : Indep (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance) P := by
    have h := h_sub (S := {0}) (T := {1, 2}) (by
      rw [Set.disjoint_left]; intro k h1 h2; cases h1
      rcases h2 with h | h <;> cases h)
    refine indep_mono_ex3w h (le_biSup m6 (mem_singleton 0)) (sup_le ?_ ?_)
    · exact le_biSup m6 (mem_insert 1 {2})
    · exact le_biSup m6 (mem_insert_of_mem 1 (mem_singleton 2))
  have hU2_ind_ABX : Indep (MeasurableSpace.comap U2 inferInstance)
      (MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance ⊔
        MeasurableSpace.comap X inferInstance) P := by
    have h := h_sub (S := {4}) (T := {0, 1, 2}) (by
      rw [Set.disjoint_left]; intro k h1 h2; cases h1
      rcases h2 with h | h | h <;> cases h)
    refine indep_mono_ex3w h (le_biSup m6 (mem_singleton 4)) (sup_le (sup_le ?_ ?_) ?_)
    · exact le_biSup m6 (mem_insert 0 {1, 2})
    · exact le_biSup m6 (mem_insert_of_mem 0 (mem_insert 1 {2}))
    · exact le_biSup m6 (mem_insert_of_mem 0 (mem_insert_of_mem 1 (mem_singleton 2)))
  obtain ⟨hZ12_law, hZ12_BX⟩ :=
    ex3_Z12_hasLaw_uniform_and_indep_BX (V1 := V1) hA hB hX hU2 hA_law hU2_law hA_ind_BX
      hU2_ind_ABX
  have hZ23_law := ex3_Z23_hasLaw_uniform (V2 := V2) hB hX hY hU3 hB_law hX_law hY_law hU3_law
    hBX_ind hY_ind_BX
  let Z12₀ : Ω → ℝ := fun ω ↦
    ex3F1 (A ω) (B ω) (X ω) (quantileCdf (ex3F2 (B ω) (X ω)) (clampIoo (U2 ω)).1)
  have hZ12_ae : Z12₀ =ᵐ[P] Z12 := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU2 hU2_law] with ω hω
    dsimp only [Z12₀, Z12]
    rw [clampIoo_eq_of_mem hω,
      pitZ_eq_of_continuousAt (continuous_ex3F1 (A ω) (B ω) (X ω)).continuousAt]
  let Z23₀ : Ω → ℝ := fun ω ↦ ex3F2 (B ω) (X ω) (Y ω)
  have hZ23_ae : Z23₀ =ᵐ[P] Z23 := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU3 hU3_law] with ω hω
    dsimp only [Z23₀, Z23]
    rw [quantileCdf_ex3F3 (Y ω) hω,
      pitZ_eq_of_continuousAt (continuous_ex3F2 (B ω) (X ω)).continuousAt]
  have hZ12₀_BX : Indep (MeasurableSpace.comap Z12₀ inferInstance)
      (MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance) P :=
    comap_ae_eq_indep_ex3w hZ12_ae.symm hZ12_BX
  have hZ12₀_meas : Measurable[mΩ] Z12₀ :=
    measurable_eval_cdfFun_uncurry.comp
      ((measurable_ex3F1.comp ((hA.prodMk hB).prodMk hX)).prodMk
        (measurable_quantileCdf.comp
          ((measurable_ex3F2.comp (hB.prodMk hX)).prodMk (measurable_clampIoo.comp hU2))))
  have hY_ind_Z12BX : Indep (MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap Z12₀ inferInstance ⊔
        (MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance)) P := by
    have h := h_sub (S := {3}) (T := {0, 1, 2, 4}) (by
      rw [Set.disjoint_left]; intro k h1 h2; cases h1
      rcases h2 with h | h | h | h <;> cases h)
    let Ψ_top : MeasurableSpace Ω := ⨆ k ∈ ({0, 1, 2, 4} : Set (Fin 6)), m6 k
    have hA_top : Measurable[Ψ_top] A :=
      Measurable.of_comap_le (le_biSup m6 (mem_insert 0 {1, 2, 4}))
    have hB_top : Measurable[Ψ_top] B :=
      Measurable.of_comap_le (le_biSup m6 (mem_insert_of_mem 0 (mem_insert 1 {2, 4})))
    have hX_top : Measurable[Ψ_top] X :=
      Measurable.of_comap_le (le_biSup m6 (mem_insert_of_mem 0 (mem_insert_of_mem 1
        (mem_insert 2 {4}))))
    have hU2_top : Measurable[Ψ_top] U2 :=
      Measurable.of_comap_le (le_biSup m6 (mem_insert_of_mem 0 (mem_insert_of_mem 1
        (mem_insert_of_mem 2 (mem_singleton 4)))))
    have hZ12₀_top : Measurable[Ψ_top] Z12₀ :=
      measurable_eval_cdfFun_uncurry.comp
        ((measurable_ex3F1.comp ((hA_top.prodMk hB_top).prodMk hX_top)).prodMk
          (measurable_quantileCdf.comp
            ((measurable_ex3F2.comp (hB_top.prodMk hX_top)).prodMk
              (measurable_clampIoo.comp hU2_top))))
    exact indep_mono_ex3w h (le_biSup m6 (mem_singleton 3))
      (sup_le hZ12₀_top.comap_le (sup_le hB_top.comap_le hX_top.comap_le))
  have hZ12₀_BXY : Indep (MeasurableSpace.comap Z12₀ inferInstance)
      ((MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance) ⊔
        MeasurableSpace.comap Y inferInstance) P :=
    indep_sup_right_ex3w hZ12₀_meas.comap_le (sup_le hB.comap_le hX.comap_le) hY.comap_le
      hZ12₀_BX hY_ind_Z12BX
  have hZ23₀_le : MeasurableSpace.comap Z23₀ inferInstance ≤
      (MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance) ⊔
        MeasurableSpace.comap Y inferInstance := by
    refine Measurable.comap_le ?_
    let Ψ_bxy := (MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance) ⊔
      MeasurableSpace.comap Y inferInstance
    have hB_bxy : Measurable[Ψ_bxy] B := Measurable.of_comap_le (le_sup_left.trans le_sup_left)
    have hX_bxy : Measurable[Ψ_bxy] X := Measurable.of_comap_le (le_sup_right.trans le_sup_left)
    have hY_bxy : Measurable[Ψ_bxy] Y := Measurable.of_comap_le le_sup_right
    exact measurable_eval_cdfFun_uncurry.comp
      ((measurable_ex3F2.comp (hB_bxy.prodMk hX_bxy)).prodMk hY_bxy)
  have h_ind_0 : IndepFun Z12₀ Z23₀ P := indep_mono_ex3w hZ12₀_BXY le_rfl hZ23₀_le
  have h_ind_12 : IndepFun Z12 Z23 P := by
    have h1 := comap_ae_eq_indep_ex3w hZ12_ae h_ind_0
    exact (comap_ae_eq_indep_ex3w hZ23_ae h1.symm).symm
  have h_iindep : iIndepFun ![Z12, Z23] P := by
    refine iIndepFun_of_indep_strictPrefixSigma fun i ↦ ?_
    fin_cases i
    · change Indep (MeasurableSpace.comap (![Z12, Z23] 0) inferInstance)
        (strictPrefixSigma ![Z12, Z23] 0) P
      have hsp : strictPrefixSigma ![Z12, Z23] 0 = ⊥ := by
        refine le_antisymm (iSup₂_le fun j hj ↦ absurd hj (Fin.not_lt_zero j)) bot_le
      rw [hsp]; exact indep_bot_right _
    · change Indep (MeasurableSpace.comap (![Z12, Z23] 1) inferInstance)
        (strictPrefixSigma ![Z12, Z23] 1) P
      have hsp : strictPrefixSigma ![Z12, Z23] 1 = MeasurableSpace.comap Z12 inferInstance := by
        refine le_antisymm (iSup₂_le fun j hj ↦ ?_) ?_
        · fin_cases j <;> first | rfl | exact absurd hj (by decide)
        · exact le_strictPrefixSigma ![Z12, Z23] (by omega : (0 : Fin 2) < 1)
      rw [hsp]; exact h_ind_12.symm
  exact ⟨h_iindep, hZ12_law, hZ23_law⟩

/-- **Example 6.3 (line 681)**: The full 3-step synthetic PIT sequence
`(Z(F₁, F₂⁻¹(U₂), V₁), Z(F₂, F₃⁻¹(U₃), V₂), Z(F₃, Y, V₃))` of `(F₁, F₂, F₃)` for `Y` is
i.i.d. `𝒰([0, 1])`. -/
theorem ex3_synPitSeq_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X Y U2 U3 V1 V2 V3 : Ω → ℝ}
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B)
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    (hU2 : Measurable[mΩ] U2) (hU3 : Measurable[mΩ] U3)
    (hV3 : Measurable[mΩ] V3)
    (hA_law : HasLaw A ex3BernoulliHalf P) (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU2_law : HasLaw U2 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU3_law : HasLaw U3 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hV3_law : HasLaw V3 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (h_ind : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance, MeasurableSpace.comap U2 inferInstance,
      MeasurableSpace.comap U3 inferInstance, MeasurableSpace.comap V3 inferInstance]) P) :
    let F : Fin 3 → Ω → CdfFun := ![fun ω ↦ ex3F1 (A ω) (B ω) (X ω),
      fun ω ↦ ex3F2 (B ω) (X ω), fun ω ↦ ex3F3 (Y ω)]
    let Z := synPitSeq F Y ![U2, U3] ![V1, V2, V3]
    iIndepFun Z P ∧
      ∀ i : Fin 3, HasLaw (Z i) ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P := by
  intro F Z
  let m7 : Fin 7 → MeasurableSpace Ω :=
    ![MeasurableSpace.comap A inferInstance, MeasurableSpace.comap B inferInstance,
      MeasurableSpace.comap X inferInstance, MeasurableSpace.comap Y inferInstance,
      MeasurableSpace.comap U2 inferInstance, MeasurableSpace.comap U3 inferInstance,
      MeasurableSpace.comap V3 inferInstance]
  have hm7 : ∀ k : Fin 7, m7 k ≤ mΩ := fun k ↦ by
    fin_cases k
    · exact hA.comap_le
    · exact hB.comap_le
    · exact hX.comap_le
    · exact hY.comap_le
    · exact hU2.comap_le
    · exact hU3.comap_le
    · exact hV3.comap_le
  have h_ind6 : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance, MeasurableSpace.comap U2 inferInstance,
      MeasurableSpace.comap U3 inferInstance]) P := by
    have hpre := h_ind.precomp (Fin.castSucc_injective 6)
    convert hpre using 1
    ext k; fin_cases k <;> rfl
  obtain ⟨h12_indep, hZ12_law, hZ23_law⟩ :=
    ex3_Z12_Z23_iIndepFun (V1 := V1) (V2 := V2) hA hB hX hY hU2 hU3 hA_law hB_law hX_law hY_law
      hU2_law hU3_law h_ind6
  let Z12 : Ω → ℝ := fun ω ↦
    pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F2 (B ω) (X ω)) (U2 ω)) (V1 ω)
  let Z23 : Ω → ℝ := fun ω ↦
    pitZ (ex3F2 (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V2 ω)
  have hZ0 : Z 0 = Z12 := by
    ext ω; exact synPitSeq_castSucc F Y ![U2, U3] ![V1, V2, V3] 0 ω
  have hZ1 : Z 1 = Z23 := by
    ext ω; exact synPitSeq_castSucc F Y ![U2, U3] ![V1, V2, V3] 1 ω
  have hZ2 : Z 2 = V3 := by
    ext ω; exact (synPitSeq_last F Y ![U2, U3] ![V1, V2, V3] ω).trans (pitZ_ex3F3_self_w _ _)
  let Z12₀ : Ω → ℝ := fun ω ↦
    ex3F1 (A ω) (B ω) (X ω) (quantileCdf (ex3F2 (B ω) (X ω)) (clampIoo (U2 ω)).1)
  let Z23₀ : Ω → ℝ := fun ω ↦ ex3F2 (B ω) (X ω) (Y ω)
  let Z' : Fin 3 → Ω → ℝ := ![Z12₀, Z23₀, V3]
  have hZ_ae : ∀ i : Fin 3, Z' i =ᵐ[P] Z i := fun i ↦ by
    fin_cases i
    · change Z' 0 =ᵐ[P] Z 0
      rw [hZ0]; filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU2 hU2_law] with ω hω
      change ex3F1 (A ω) (B ω) (X ω) (quantileCdf (ex3F2 (B ω) (X ω)) (clampIoo (U2 ω)).1) =
        Z12 ω
      rw [clampIoo_eq_of_mem hω]
      exact (pitZ_eq_of_continuousAt
        (continuous_ex3F1 (A ω) (B ω) (X ω)).continuousAt (V1 ω)).symm
    · change Z' 1 =ᵐ[P] Z 1
      rw [hZ1]; filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU3 hU3_law] with ω hω
      change ex3F2 (B ω) (X ω) (Y ω) = Z23 ω
      dsimp only [Z23]
      rw [quantileCdf_ex3F3 (Y ω) hω,
        pitZ_eq_of_continuousAt (continuous_ex3F2 (B ω) (X ω)).continuousAt]
    · change Z' 2 =ᵐ[P] Z 2
      rw [hZ2]; exact EventuallyEq.rfl
  have hZ'_iindep : iIndepFun Z' P := by
    refine iIndepFun_of_indep_strictPrefixSigma fun i ↦ ?_
    fin_cases i
    · change Indep (MeasurableSpace.comap (Z' 0) inferInstance) (strictPrefixSigma Z' 0) P
      have hsp : strictPrefixSigma Z' 0 = ⊥ := by
        refine le_antisymm (iSup₂_le fun j hj ↦ absurd hj (Fin.not_lt_zero j)) bot_le
      rw [hsp]; exact indep_bot_right _
    · change Indep (MeasurableSpace.comap (Z' 1) inferInstance) (strictPrefixSigma Z' 1) P
      have hsp : strictPrefixSigma Z' 1 = MeasurableSpace.comap Z12₀ inferInstance := by
        refine le_antisymm (iSup₂_le fun j hj ↦ ?_) ?_
        · fin_cases j <;> first | rfl | exact absurd hj (by decide)
        · exact le_strictPrefixSigma Z' (by omega : (0 : Fin 3) < 1)
      rw [hsp]
      have h12_fun : IndepFun Z12 Z23 P := by
        have h := h12_indep.indepFun (by decide : (0 : Fin 2) ≠ 1)
        dsimp at h
        exact h
      have h12_ind : Indep (MeasurableSpace.comap (Z 0) inferInstance)
          (MeasurableSpace.comap (Z 1) inferInstance) P := by
        rw [hZ0, hZ1]; exact h12_fun
      have h1 := comap_ae_eq_indep_ex3w (hZ_ae 0).symm h12_ind
      exact comap_ae_eq_indep_ex3w (hZ_ae 1).symm h1.symm
    · change Indep (MeasurableSpace.comap (Z' 2) inferInstance) (strictPrefixSigma Z' 2) P
      have hsp : strictPrefixSigma Z' 2 =
          MeasurableSpace.comap Z12₀ inferInstance ⊔ MeasurableSpace.comap Z23₀ inferInstance := by
        refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (sup_le ?_ ?_)
        · fin_cases j <;>
            first | exact le_sup_left | exact le_sup_right | exact absurd hj (by decide)
        · exact le_strictPrefixSigma Z' (by omega : (0 : Fin 3) < 2)
        · exact le_strictPrefixSigma Z' (by omega : (1 : Fin 3) < 2)
      rw [hsp]
      have hdisj : Disjoint ({6} : Set (Fin 7)) ({0, 1, 2, 3, 4} : Set (Fin 7)) := by
        rw [Set.disjoint_left]; intro k h1 h2; cases h1
        rcases h2 with h | h | h | h | h <;> cases h
      have hi := indep_iSup_of_disjoint hm7 h_ind hdisj
      let Ψ_past : MeasurableSpace Ω := ⨆ k ∈ ({0, 1, 2, 3, 4} : Set (Fin 7)), m7 k
      have hA_p : Measurable[Ψ_past] A :=
        Measurable.of_comap_le (le_biSup m7 (mem_insert 0 {1, 2, 3, 4}))
      have hB_p : Measurable[Ψ_past] B :=
        Measurable.of_comap_le (le_biSup m7 (mem_insert_of_mem 0 (mem_insert 1 {2, 3, 4})))
      have hX_p : Measurable[Ψ_past] X :=
        Measurable.of_comap_le (le_biSup m7 (mem_insert_of_mem 0 (mem_insert_of_mem 1
          (mem_insert 2 {3, 4}))))
      have hY_p : Measurable[Ψ_past] Y :=
        Measurable.of_comap_le (le_biSup m7 (mem_insert_of_mem 0 (mem_insert_of_mem 1
          (mem_insert_of_mem 2 (mem_insert 3 {4})))))
      have hU2_p : Measurable[Ψ_past] U2 :=
        Measurable.of_comap_le (le_biSup m7 (mem_insert_of_mem 0 (mem_insert_of_mem 1
          (mem_insert_of_mem 2 (mem_insert_of_mem 3 (mem_singleton 4))))))
      have hZ12₀_p : Measurable[Ψ_past] Z12₀ :=
        measurable_eval_cdfFun_uncurry.comp
          ((measurable_ex3F1.comp ((hA_p.prodMk hB_p).prodMk hX_p)).prodMk
            (measurable_quantileCdf.comp
              ((measurable_ex3F2.comp (hB_p.prodMk hX_p)).prodMk (measurable_clampIoo.comp hU2_p))))
      have hZ23₀_p : Measurable[Ψ_past] Z23₀ :=
        measurable_eval_cdfFun_uncurry.comp ((measurable_ex3F2.comp (hB_p.prodMk hX_p)).prodMk hY_p)
      exact indep_mono_ex3w hi (le_biSup m7 (mem_singleton 6))
        (sup_le hZ12₀_p.comap_le hZ23₀_p.comap_le)
  refine ⟨iIndepFun.congr hZ_ae hZ'_iindep, fun i ↦ ?_⟩
  fin_cases i
  · change HasLaw (Z 0) _ P; rw [hZ0]; exact hZ12_law
  · change HasLaw (Z 1) _ P; rw [hZ1]; exact hZ23_law
  · change HasLaw (Z 2) _ P; rw [hZ2]; exact hV3_law

private lemma iIndep_sum_prod {ι₁ ι₂ α β : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {P₁ : Measure α} {P₂ : Measure β} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {m₁ : ι₁ → MeasurableSpace α} {m₂ : ι₂ → MeasurableSpace β}
    (hm₁ : ∀ i, m₁ i ≤ mα) (hm₂ : ∀ j, m₂ j ≤ mβ)
    (h₁ : iIndep m₁ P₁) (h₂ : iIndep m₂ P₂) :
    iIndep (Sum.elim (fun i ↦ (m₁ i).comap Prod.fst)
      (fun j ↦ (m₂ j).comap Prod.snd)) (P₁.prod P₂) := by
  classical
  rw [iIndep_iff]
  intro s f hf
  let sL : Finset ι₁ := s.preimage Sum.inl Sum.inl_injective.injOn
  let sR : Finset ι₂ := s.preimage Sum.inr Sum.inr_injective.injOn
  let gL : ι₁ → Set α := fun i ↦
    if h : Sum.inl i ∈ s then
      (Classical.indefiniteDescription _ (hf (Sum.inl i) h)).1
    else univ
  let gR : ι₂ → Set β := fun j ↦
    if h : Sum.inr j ∈ s then
      (Classical.indefiniteDescription _ (hf (Sum.inr j) h)).1
    else univ
  have hgL_meas : ∀ i ∈ sL, MeasurableSet[m₁ i] (gL i) := fun i hi ↦ by
    have hmem : Sum.inl i ∈ s := Finset.mem_preimage.mp hi
    simp only [gL, hmem, ↓reduceDIte]
    exact (Classical.indefiniteDescription _ (hf (Sum.inl i) hmem)).2.1
  have hgR_meas : ∀ j ∈ sR, MeasurableSet[m₂ j] (gR j) := fun j hj ↦ by
    have hmem : Sum.inr j ∈ s := Finset.mem_preimage.mp hj
    simp only [gR, hmem, ↓reduceDIte]
    exact (Classical.indefiniteDescription _ (hf (Sum.inr j) hmem)).2.1
  have hgL_eq : ∀ i ∈ sL, Prod.fst ⁻¹' gL i = f (Sum.inl i) := fun i hi ↦ by
    have hmem : Sum.inl i ∈ s := Finset.mem_preimage.mp hi
    simp only [gL, hmem, ↓reduceDIte]
    exact (Classical.indefiniteDescription _ (hf (Sum.inl i) hmem)).2.2
  have hgR_eq : ∀ j ∈ sR, Prod.snd ⁻¹' gR j = f (Sum.inr j) := fun j hj ↦ by
    have hmem : Sum.inr j ∈ s := Finset.mem_preimage.mp hj
    simp only [gR, hmem, ↓reduceDIte]
    exact (Classical.indefiniteDescription _ (hf (Sum.inr j) hmem)).2.2
  have h_inter : (⋂ x ∈ s, f x) = (⋂ i ∈ sL, gL i) ×ˢ (⋂ j ∈ sR, gR j) := by
    ext ⟨a, b⟩
    simp only [mem_iInter, mem_prod, sL, sR, Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · have hmem : (a, b) ∈ Prod.fst ⁻¹' gL i := by
          rw [hgL_eq i (Finset.mem_preimage.mpr hi)]; exact h (Sum.inl i) hi
        exact hmem
      · have hmem : (a, b) ∈ Prod.snd ⁻¹' gR j := by
          rw [hgR_eq j (Finset.mem_preimage.mpr hj)]; exact h (Sum.inr j) hj
        exact hmem
    · rintro ⟨ha, hb⟩ x hx
      rcases x with i | j
      · rw [← hgL_eq i (Finset.mem_preimage.mpr hx)]; exact ha i hx
      · rw [← hgR_eq j (Finset.mem_preimage.mpr hx)]; exact hb j hx
  have h_lhs_L : MeasurableSet[mα] (⋂ i ∈ sL, gL i) :=
    MeasurableSet.biInter sL.countable_toSet fun i hi ↦ hm₁ i _ (hgL_meas i hi)
  have h_lhs_R : MeasurableSet[mβ] (⋂ j ∈ sR, gR j) :=
    MeasurableSet.biInter sR.countable_toSet fun j hj ↦ hm₂ j _ (hgR_meas j hj)
  have h1' := (iIndep_iff _ _).mp h₁ sL hgL_meas
  have h2' := (iIndep_iff _ _).mp h₂ sR hgR_meas
  rw [h_inter, Measure.prod_prod, h1', h2']
  have h_prod_L : ∀ i ∈ sL, (P₁.prod P₂) (f (Sum.inl i)) = P₁ (gL i) := fun i hi ↦ by
    have hpre : f (Sum.inl i) = gL i ×ˢ (univ : Set β) := by
      rw [← hgL_eq i hi]; ext ⟨a, b⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have h_prod_R : ∀ j ∈ sR, (P₁.prod P₂) (f (Sum.inr j)) = P₂ (gR j) := fun j hj ↦ by
    have hpre : f (Sum.inr j) = (univ : Set α) ×ˢ gR j := by
      rw [← hgR_eq j hj]; ext ⟨a, b⟩; simp
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  let eL : ι₁ ↪ ι₁ ⊕ ι₂ := ⟨Sum.inl, Sum.inl_injective⟩
  let eR : ι₂ ↪ ι₁ ⊕ ι₂ := ⟨Sum.inr, Sum.inr_injective⟩
  let s₁ : Finset (ι₁ ⊕ ι₂) := sL.map eL
  let s₂ : Finset (ι₁ ⊕ ι₂) := sR.map eR
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    rintro _ hL hR
    rcases Finset.mem_map.mp hL with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hR with ⟨j, _, hj⟩
    cases hj
  have hs_eq : s = s₁.disjUnion s₂ hdisj := by
    ext x
    simp only [Finset.mem_disjUnion, s₁, s₂, Finset.mem_map, eL, eR, Function.Embedding.coeFn_mk]
    rcases x with i | j
    · constructor
      · intro hi; exact Or.inl ⟨i, Finset.mem_preimage.mpr hi, rfl⟩
      · rintro (⟨i', hi', h⟩ | ⟨j', _, h⟩)
        · cases h; exact Finset.mem_preimage.mp hi'
        · cases h
    · constructor
      · intro hj; exact Or.inr ⟨j, Finset.mem_preimage.mpr hj, rfl⟩
      · rintro (⟨i', _, h⟩ | ⟨j', hj', h⟩)
        · cases h
        · cases h; exact Finset.mem_preimage.mp hj'
  conv_rhs => rw [hs_eq, Finset.prod_disjUnion hdisj]
  rw [Finset.prod_map, Finset.prod_map]
  congr 1
  · exact (Finset.prod_congr rfl h_prod_L).symm
  · exact (Finset.prod_congr rfl h_prod_R).symm

/-- Joint non-vacuity witness for **Example 6.3**: there exists a concrete probability space
supporting mutually independent random variables `A, B ~ Bern(1/2)` and
`X, Y, U₂, U₃, V₁, V₂, V₃ ~ 𝒰([0, 1])` satisfying all standing hypotheses of Example 6.3
(so `Z₁₂, Z₂₃` and `Z₃` are i.i.d. `𝒰([0, 1])`, while `(F₁, F₂, F₃)` is neither a
measure-valued martingale nor auto-calibrated for `Y`). -/
theorem ex3_exists_joint_setup :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure[mΩ] Ω),
      IsProbabilityMeasure P ∧
      ∃ (A B : Ω → Fin 2) (X Y U2 U3 V1 V2 V3 : Ω → ℝ),
        Measurable[mΩ] A ∧ Measurable[mΩ] B ∧
        Measurable[mΩ] X ∧ Measurable[mΩ] Y ∧
        Measurable[mΩ] U2 ∧ Measurable[mΩ] U3 ∧
        Measurable[mΩ] V1 ∧ Measurable[mΩ] V2 ∧ Measurable[mΩ] V3 ∧
        HasLaw A ex3BernoulliHalf P ∧ HasLaw B ex3BernoulliHalf P ∧
        HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        HasLaw U2 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        HasLaw U3 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        HasLaw V1 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        HasLaw V2 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        HasLaw V3 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P ∧
        iIndep (m := ![MeasurableSpace.comap A inferInstance,
          MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
          MeasurableSpace.comap Y inferInstance, MeasurableSpace.comap U2 inferInstance,
          MeasurableSpace.comap U3 inferInstance, MeasurableSpace.comap V1 inferInstance,
          MeasurableSpace.comap V2 inferInstance, MeasurableSpace.comap V3 inferInstance]) P ∧
        (let F : Fin 3 → Ω → CdfFun := ![fun ω ↦ ex3F1 (A ω) (B ω) (X ω),
          fun ω ↦ ex3F2 (B ω) (X ω), fun ω ↦ ex3F3 (Y ω)]
        let Z := synPitSeq F Y ![U2, U3] ![V1, V2, V3]
        iIndepFun Z P ∧
          (∀ i : Fin 3, HasLaw (Z i) ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P) ∧
          ¬ IsMeasureMartingale P (fun i ω ↦ phiCdf.symm (F i ω)) ∧
          (∀ [IsProbabilityMeasure P],
            ¬ IsFixedAutoCalibrated Y P (fun i ω ↦ phiCdf.symm (F i ω)))) := by
  let Ω := (Fin 2 → Fin 2) × (Fin 7 → ℝ)
  let mΩ : MeasurableSpace Ω := inferInstance
  let P₁ : Measure (Fin 2 → Fin 2) := Measure.pi (fun _ ↦ ex3BernoulliHalf)
  let P₂ : Measure (Fin 7 → ℝ) := Measure.pi (fun _ ↦ unifUnitMeasure)
  let P : Measure[mΩ] Ω := P₁.prod P₂
  have hP₁_prob : IsProbabilityMeasure P₁ := by dsimp only [P₁]; infer_instance
  have hP₂_prob : IsProbabilityMeasure P₂ := by dsimp only [P₂]; infer_instance
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let A : Ω → Fin 2 := fun ω ↦ ω.1 0
  let B : Ω → Fin 2 := fun ω ↦ ω.1 1
  let X : Ω → ℝ := fun ω ↦ ω.2 0
  let Y : Ω → ℝ := fun ω ↦ ω.2 1
  let U2 : Ω → ℝ := fun ω ↦ ω.2 2
  let U3 : Ω → ℝ := fun ω ↦ ω.2 3
  let V1 : Ω → ℝ := fun ω ↦ ω.2 4
  let V2 : Ω → ℝ := fun ω ↦ ω.2 5
  let V3 : Ω → ℝ := fun ω ↦ ω.2 6
  have h_fst_map : P.map Prod.fst = P₁ := by
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply measurable_fst hE,
      show Prod.fst ⁻¹' E = E ×ˢ (univ : Set (Fin 7 → ℝ)) from by ext ⟨x, y⟩; simp,
      Measure.prod_prod, measure_univ, mul_one]
  have h_snd_map : P.map Prod.snd = P₂ := by
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply measurable_snd hE,
      show Prod.snd ⁻¹' E = (univ : Set (Fin 2 → Fin 2)) ×ˢ E from by ext ⟨x, y⟩; simp,
      Measure.prod_prod, measure_univ, one_mul]
  have h_law_left : ∀ i : Fin 2, HasLaw (fun ω : Ω ↦ ω.1 i) ex3BernoulliHalf P := fun i ↦ by
    refine ⟨((measurable_pi_apply i).comp measurable_fst).aemeasurable, ?_⟩
    change P.map (Function.eval i ∘ Prod.fst) = ex3BernoulliHalf
    rw [← Measure.map_map (measurable_pi_apply i) measurable_fst, h_fst_map,
      Measure.pi_map_eval]
    simp [measure_univ]
  have h_law_right : ∀ j : Fin 7, HasLaw (fun ω : Ω ↦ ω.2 j) unifUnitMeasure P := fun j ↦ by
    refine ⟨((measurable_pi_apply j).comp measurable_snd).aemeasurable, ?_⟩
    change P.map (Function.eval j ∘ Prod.snd) = unifUnitMeasure
    rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, h_snd_map,
      Measure.pi_map_eval]
    simp [measure_univ]
  have hA_meas : Measurable[mΩ] A := (measurable_pi_apply 0).comp measurable_fst
  have hB_meas : Measurable[mΩ] B := (measurable_pi_apply 1).comp measurable_fst
  have hX_meas : Measurable[mΩ] X := (measurable_pi_apply 0).comp measurable_snd
  have hY_meas : Measurable[mΩ] Y := (measurable_pi_apply 1).comp measurable_snd
  have hU2_meas : Measurable[mΩ] U2 := (measurable_pi_apply 2).comp measurable_snd
  have hU3_meas : Measurable[mΩ] U3 := (measurable_pi_apply 3).comp measurable_snd
  have hV1_meas : Measurable[mΩ] V1 := (measurable_pi_apply 4).comp measurable_snd
  have hV2_meas : Measurable[mΩ] V2 := (measurable_pi_apply 5).comp measurable_snd
  have hV3_meas : Measurable[mΩ] V3 := (measurable_pi_apply 6).comp measurable_snd
  have h_iind1 : iIndep (fun i : Fin 2 ↦
      MeasurableSpace.comap (fun x : Fin 2 → Fin 2 ↦ x i) inferInstance) P₁ :=
    (ProbabilityTheory.iIndepFun_pi (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id.aemeasurable)).iIndep
  have h_iind2 : iIndep (fun j : Fin 7 ↦
      MeasurableSpace.comap (fun y : Fin 7 → ℝ ↦ y j) inferInstance) P₂ :=
    (ProbabilityTheory.iIndepFun_pi (X := fun _ y ↦ y)
      (fun _ ↦ measurable_id.aemeasurable)).iIndep
  have h_sum := iIndep_sum_prod (fun i ↦ (measurable_pi_apply i).comap_le)
    (fun j ↦ (measurable_pi_apply j).comap_le) h_iind1 h_iind2
  let e : Fin 9 → Fin 2 ⊕ Fin 7 :=
    ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3,
      Sum.inr 4, Sum.inr 5, Sum.inr 6]
  have he_inj : Function.Injective e := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | cases hab
  have h_ind9_raw := h_sum.precomp he_inj
  have h_ind9 : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance, MeasurableSpace.comap U2 inferInstance,
      MeasurableSpace.comap U3 inferInstance, MeasurableSpace.comap V1 inferInstance,
      MeasurableSpace.comap V2 inferInstance, MeasurableSpace.comap V3 inferInstance]) P := by
    convert h_ind9_raw using 1
    funext k
    fin_cases k
    · exact (MeasurableSpace.comap_comp (g := Prod.fst) (f := fun x : Fin 2 → Fin 2 ↦ x 0)).symm
    · exact (MeasurableSpace.comap_comp (g := Prod.fst) (f := fun x : Fin 2 → Fin 2 ↦ x 1)).symm
    · exact (MeasurableSpace.comap_comp (g := Prod.snd) (f := fun y : Fin 7 → ℝ ↦ y 0)).symm
    · exact (MeasurableSpace.comap_comp (g := Prod.snd) (f := fun y : Fin 7 → ℝ ↦ y 1)).symm
    · exact (MeasurableSpace.comap_comp (g := Prod.snd) (f := fun y : Fin 7 → ℝ ↦ y 2)).symm
    · exact (MeasurableSpace.comap_comp (g := Prod.snd) (f := fun y : Fin 7 → ℝ ↦ y 3)).symm
    · exact (MeasurableSpace.comap_comp (g := Prod.snd) (f := fun y : Fin 7 → ℝ ↦ y 4)).symm
    · exact (MeasurableSpace.comap_comp (g := Prod.snd) (f := fun y : Fin 7 → ℝ ↦ y 5)).symm
    · exact (MeasurableSpace.comap_comp (g := Prod.snd) (f := fun y : Fin 7 → ℝ ↦ y 6)).symm
  let e7 : Fin 7 → Fin 9 := ![0, 1, 2, 3, 4, 5, 8]
  have he7_inj : Function.Injective e7 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | cases hab
  have h_ind7 : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance, MeasurableSpace.comap U2 inferInstance,
      MeasurableSpace.comap U3 inferInstance, MeasurableSpace.comap V3 inferInstance]) P := by
    convert h_ind9.precomp he7_inj using 1
    funext k
    fin_cases k <;> dsimp only [e7] <;> rfl
  let e4 : Fin 4 → Fin 9 := ![0, 1, 2, 3]
  have he4_inj : Function.Injective e4 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | cases hab
  have h_ind4 : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance]) P := by
    convert h_ind9.precomp he4_inj using 1
    funext k
    fin_cases k <;> dsimp only [e4] <;> rfl
  obtain ⟨hZ_ind, hZ_law⟩ := ex3_synPitSeq_iIndepFun (V1 := V1) (V2 := V2)
    hA_meas hB_meas hX_meas hY_meas hU2_meas hU3_meas hV3_meas
    (h_law_left 0) (h_law_left 1) (h_law_right 0) (h_law_right 1)
    (h_law_right 2) (h_law_right 3) (h_law_right 6) h_ind7
  have h_not_mart := ex3_not_measureMartingale hA_meas hB_meas hX_meas hY_meas
    (h_law_left 0) (h_law_left 1) (h_law_right 0) (h_law_right 1) h_ind4
  have h_not_auto := ex3_not_fixedAutoCalibrated hA_meas hB_meas hX_meas hY_meas
    (h_law_left 0) (h_law_left 1) (h_law_right 0) (h_law_right 1) h_ind4
  have hF_vec : (fun i ω ↦ phiCdf.symm (![fun ω ↦ ex3F1 (A ω) (B ω) (X ω),
      fun ω ↦ ex3F2 (B ω) (X ω), fun ω ↦ ex3F3 (Y ω)] i ω)) =
      (fun i ω ↦ phiCdf.symm (![ex3F1 (A ω) (B ω) (X ω), ex3F2 (B ω) (X ω),
        ex3F3 (Y ω)] i)) := by
    funext i ω; fin_cases i <;> rfl
  exact ⟨Ω, mΩ, P, hP_prob, A, B, X, Y, U2, U3, V1, V2, V3,
    hA_meas, hB_meas, hX_meas, hY_meas, hU2_meas, hU3_meas, hV1_meas, hV2_meas, hV3_meas,
    h_law_left 0, h_law_left 1, h_law_right 0, h_law_right 1,
    h_law_right 2, h_law_right 3, h_law_right 4, h_law_right 5, h_law_right 6,
    h_ind9, hZ_ind, hZ_law, hF_vec ▸ h_not_mart, fun {_} ↦ hF_vec ▸ h_not_auto⟩

/-- Joint non-vacuity witness for **Examples 6.1 and 6.2**: for every `n ≥ 2`, there exists a
probability space carrying independent `A_k ~ N(0, 1)` (`k : ℕ`) and independent
`U_i, V_i ~ 𝒰([0, 1])` (`i : Fin (n - 1)`), mutually independent across families, satisfying all
hypotheses and conclusions of Examples 6.1 and 6.2. -/
theorem gaussian_examples_exists_joint_setup {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure[mΩ] Ω),
      IsProbabilityMeasure P ∧
      ∃ (A : ℕ → Ω → ℝ) (U V : Fin (n - 1) → Ω → ℝ),
        (∀ k, Measurable[mΩ] (A k)) ∧
        (∀ k, HasLaw (A k) (gaussianReal 0 1) P) ∧
        (∀ i, Measurable[mΩ] (U i)) ∧
        (∀ i, HasLaw (U i) ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P) ∧
        (∀ i, Measurable[mΩ] (V i)) ∧
        (∀ i, HasLaw (V i) ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P) ∧
        iIndepFun (fun j : Fin n ↦ A (j.1 + 2)) P ∧
        iIndepFun U P ∧
        Indep (tupleSigma U) (tupleSigma (fun j : Fin n ↦ A (j.1 + 2))) P ∧
        IndepFun (A 2) (A 3) P ∧
        (∀ [IsProbabilityMeasure P],
          ¬ IsFixedAutoCalibrated (fun ω ↦ A 2 ω + A 3 ω) P
            (fun i ω ↦ phiCdf.symm (smoothedForecast 2 (fun k ↦ A k ω) i))) ∧
        (iIndepFun (fun (i : Fin (n - 1)) ω ↦
          pitZ (overdispersedForecast n (fun k ↦ A k ω) ⟨i.1, Nat.lt_of_lt_pred i.2⟩)
            (quantileCdf (overdispersedForecast n (fun k ↦ A k ω) ⟨i.1 + 1, by omega⟩) (U i ω))
            (V i ω)) P) ∧
        (¬ IsMeasureMartingale P
          (fun i ω ↦ phiCdf.symm (overdispersedForecast n (fun k ↦ A k ω) i))) ∧
        (∀ [IsProbabilityMeasure P],
          ¬ IsFixedAutoCalibrated (fun ω ↦ ∑ j ∈ Finset.Icc 2 (n + 1), A j ω) P
            (fun i ω ↦ phiCdf.symm (overdispersedForecast n (fun k ↦ A k ω) i))) := by
  let ι := ℕ ⊕ (Fin (n - 1) ⊕ Fin (n - 1))
  let Ω := ι → ℝ
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure[mΩ] Ω := Measure.infinitePi (gaussExMeasure n)
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let A : ℕ → Ω → ℝ := fun k ω ↦ ω (Sum.inl k)
  let U : Fin (n - 1) → Ω → ℝ := fun i ω ↦ ω (Sum.inr (Sum.inl i))
  let V : Fin (n - 1) → Ω → ℝ := fun i ω ↦ ω (Sum.inr (Sum.inr i))
  have hA_meas : ∀ k, Measurable[mΩ] (A k) := fun k ↦ measurable_pi_apply (Sum.inl k)
  have hU_meas : ∀ i, Measurable[mΩ] (U i) := fun i ↦ measurable_pi_apply (Sum.inr (Sum.inl i))
  have hV_meas : ∀ i, Measurable[mΩ] (V i) := fun i ↦ measurable_pi_apply (Sum.inr (Sum.inr i))
  have hA_law : ∀ k, HasLaw (A k) (gaussianReal 0 1) P := fun k ↦
    ⟨(hA_meas k).aemeasurable, Measure.infinitePi_map_eval (gaussExMeasure n) (Sum.inl k)⟩
  have hU_law : ∀ i, HasLaw (U i) unifUnitMeasure P := fun i ↦
    ⟨(hU_meas i).aemeasurable,
      Measure.infinitePi_map_eval (gaussExMeasure n) (Sum.inr (Sum.inl i))⟩
  have hV_law : ∀ i, HasLaw (V i) unifUnitMeasure P := fun i ↦
    ⟨(hV_meas i).aemeasurable,
      Measure.infinitePi_map_eval (gaussExMeasure n) (Sum.inr (Sum.inr i))⟩
  have h_all : iIndepFun (fun (r : ι) (ω : Ω) ↦ ω r) P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun r ↦ gaussExMeasure n r)
      (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hA_inj : Function.Injective (fun j : Fin n ↦ (Sum.inl (j.1 + 2) : ι)) :=
    fun _ _ h ↦ Fin.ext (by simpa using Sum.inl.inj h)
  have hA_indep : iIndepFun (fun j : Fin n ↦ A (j.1 + 2)) P := h_all.precomp hA_inj
  have hU_inj : Function.Injective (fun i : Fin (n - 1) ↦ (Sum.inr (Sum.inl i) : ι)) :=
    fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
  have hU_indep : iIndepFun U P := h_all.precomp hU_inj
  have hUA_indep : Indep (tupleSigma U) (tupleSigma (fun j : Fin n ↦ A (j.1 + 2))) P := by
    let SU : Set ι := Set.range (fun i : Fin (n - 1) ↦ Sum.inr (Sum.inl i))
    let SA : Set ι := Set.range (fun j : Fin n ↦ Sum.inl (j.1 + 2))
    have hdisj : Disjoint SU SA := by
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      cases hj
    have hi := indep_iSup_of_disjoint (fun r ↦ (measurable_pi_apply r).comap_le) h_all.iIndep hdisj
    have hU_eq : tupleSigma U =
        ⨆ r ∈ SU, MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance := by
      refine le_antisymm (iSup_le fun i ↦ ?_)
        (iSup₂_le fun r ⟨i, hi_eq⟩ ↦ hi_eq ▸ le_tupleSigma U i)
      exact le_biSup (fun r : ι ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance)
        (Set.mem_range_self i)
    have hA_eq : tupleSigma (fun j : Fin n ↦ A (j.1 + 2)) =
        ⨆ r ∈ SA, MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance := by
      refine le_antisymm (iSup_le fun j ↦ ?_)
        (iSup₂_le fun r ⟨j, hj_eq⟩ ↦ hj_eq ▸ le_tupleSigma (fun j : Fin n ↦ A (j.1 + 2)) j)
      exact le_biSup (fun r : ι ↦ MeasurableSpace.comap (fun ω : Ω ↦ ω r) inferInstance)
        (Set.mem_range_self j)
    rw [hU_eq, hA_eq]
    exact hi
  have hA23 : IndepFun (A 2) (A 3) P := h_all.indepFun (by simp : (Sum.inl 2 : ι) ≠ Sum.inl 3)
  have hY_meas : Measurable[mΩ] (fun ω ↦ ∑ j ∈ Finset.Icc 2 (n + 1), A j ω) :=
    Finset.measurable_sum _ fun j _ ↦ hA_meas j
  refine ⟨Ω, mΩ, P, hP_prob, A, U, V, hA_meas, hA_law, hU_meas, hU_law, hV_meas, hV_law,
    hA_indep, hU_indep, hUA_indep, hA23,
    fun {_} ↦ smoothedForecast_not_fixedAutoCalibrated hA_meas (hA_law 2) (hA_law 3) hA23,
    overdispersedForecast_pit_iIndepFun hA_meas hU_meas V hA_indep hU_law hU_indep hUA_indep,
    overdispersedForecast_not_measureMartingale hn hA_meas (hA_law 2),
    fun {_} ↦ overdispersedForecast_not_fixedAutoCalibrated hn hA_meas (hA_law 2) hY_meas⟩

end Papers.arxiv_2606_31621

