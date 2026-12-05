module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsubasa Ito, Shonosuke Sugasawa, "Causal
   Small Area Estimation with Survey-only Covariates", arXiv:2605.03285,
   https://arxiv.org/abs/2605.03285. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03285.Identification

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Auxiliary Bayes Sampling-Probability Factorization

Formalizes the Bayes conditional-probability identities connecting survey sampling probabilities,
area assignment probabilities, and auxiliary population margins in *Causal Small Area Estimation
with Survey-only Covariates* (`arXiv:2605.03285`):

- Under sampling ignorability `(A1)`, $\mathbb{P}(S = 1 \mid X, Z)\pi_A(j \mid X, Z) =
  \pi_S(X, j)\mathbb{P}(A = j \mid X, Z)$ almost surely (used in Section 2.4 efficiency analysis).
- Section 3.2 auxiliary probability factorization: $\pi_S(X, j)\mathbb{P}(A = j \mid X) =
  \mathbb{P}(S = 1 \mid X)\mathbb{P}(A = j \mid X, S = 1)$ almost surely, and the quotient formula
  under overlap `(A3)`.

## Main declarations

- `Papers.arxiv_2605_03285.condProb_S_mul_piA_ae_eq_piS_mul_condProb_A`: Bayes product identity
  given `(X, Z)` under `(A1)`.
- `Papers.arxiv_2605_03285.IsPopSamplingProb`,
  `Papers.arxiv_2605_03285.IsSampleAreaMarginalProb`: auxiliary marginal probability predicates.
- `Papers.arxiv_2605_03285.samplingProb_mul_popAreaProb_ae_eq`,
  `Papers.arxiv_2605_03285.popAreaProb_ae_pos_of_overlap`,
  `Papers.arxiv_2605_03285.samplingProb_ae_eq_bayes_of_pos`,
  `Papers.arxiv_2605_03285.samplingProb_ae_eq_bayes`: Section 3.2 Bayes formula for $\pi_S$.

## Source correspondence

Source: `main.tex` (`arXiv:2605.03285`).

- Section 2.4 / Appendix S3: `condProb_S_mul_piA_ae_eq_piS_mul_condProb_A`.
- Section 3.2 (display equation on auxiliary probabilities): `IsPopSamplingProb`,
  `IsSampleAreaMarginalProb`, `samplingProb_mul_popAreaProb_ae_eq`, `samplingProb_ae_eq_bayes`.

## Formalization Notes

None in this module.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Papers.arxiv_2605_03285

public section

section BayesSampling

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

/-- Under `(A1)` and valid `πS`, `πA`, the Bayes product identity
$\mathbb{P}(S = 1 \mid X, Z)\pi_A(j \mid X, Z) = \pi_S(X, j)\mathbb{P}(A = j \mid X, Z)$
holds $P$-almost surely. -/
theorem condProb_S_mul_piA_ae_eq_piS_mul_condProb_A
    [StandardBorelSpace Ω] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {T S : Ω → Bool} {Y : Bool → Ω → ℝ}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hT : Measurable T)
    (hS : Measurable S) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true))
    (hπS : IsSamplingProb P X A S πS) (hπA : IsSampleAreaProb P X Z A S πA)
    (hA1 : IsSamplingIgnorable P X Z A T S Y hX hA) (j : 𝒜) :
    (fun ω ↦ P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω * πA j (X ω) (Z ω)) =ᵐ[P]
      fun ω ↦ πS (X ω) j * P[fun ω' ↦ areaInd j (A ω') | sigmaXZ X Z] ω := by
  have hmG : sigmaXZ X Z ≤ mΩ := sigmaXZ_le hX hZ
  have hπA_meas : Measurable[sigmaXZ X Z] (fun ω ↦ πA j (X ω) (Z ω)) :=
    measurable_sigmaXZ_comp ((isSampleAreaProb_iff.mp hπA).1 j)
  have hπS_meas : Measurable[sigmaXZ X Z] (fun ω ↦ πS (X ω) j) :=
    measurable_sigmaXZ_comp_X X Z
      ((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const))
  have hM_eq : ∀ M : ℕ, ∀ᵐ ω ∂P,
      ‖πS (X ω) j‖ ≤ (M : ℝ) ∧ ‖πA j (X ω) (Z ω)‖ ≤ (M : ℝ) →
        P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω * πA j (X ω) (Z ω) =
          πS (X ω) j * P[fun ω' ↦ areaInd j (A ω') | sigmaXZ X Z] ω := by
    intro M
    let B : Set Ω := {ω | ‖πS (X ω) j‖ ≤ (M : ℝ) ∧ ‖πA j (X ω) (Z ω)‖ ≤ (M : ℝ)}
    have hB : MeasurableSet[sigmaXZ X Z] B :=
      ((continuous_norm.measurable.comp hπS_meas) measurableSet_Iic).inter
        ((continuous_norm.measurable.comp hπA_meas) measurableSet_Iic)
    let f₁ : Ω → ℝ :=
      B.indicator (fun ω ↦ P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω * πA j (X ω) (Z ω))
    let f₂ : Ω → ℝ :=
      B.indicator (fun ω ↦ πS (X ω) j * P[fun ω' ↦ areaInd j (A ω') | sigmaXZ X Z] ω)
    have hf₁_sm : StronglyMeasurable[sigmaXZ X Z] f₁ :=
      ((stronglyMeasurable_condExp (m := sigmaXZ X Z)).mul hπA_meas.stronglyMeasurable).indicator hB
    have hf₂_sm : StronglyMeasurable[sigmaXZ X Z] f₂ :=
      (hπS_meas.stronglyMeasurable.mul
        (stronglyMeasurable_condExp (m := sigmaXZ X Z))).indicator hB
    have hf₁_int : Integrable f₁ P := by
      have heq : f₁ = fun ω ↦ B.indicator (fun ω' ↦ πA j (X ω') (Z ω')) ω *
          P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω := by
        ext ω; by_cases hω : ω ∈ B <;> simp [f₁, hω, mul_comm]
      have hbd_aesm : AEStronglyMeasurable (B.indicator (fun ω' ↦ πA j (X ω') (Z ω'))) P :=
        ((hπA_meas.stronglyMeasurable.indicator (s := B) hB).mono hmG).aestronglyMeasurable
      rw [heq]
      refine integrable_condExp.bdd_mul (c := (M : ℝ)) hbd_aesm (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ B
      · simp only [Set.indicator_of_mem hω]; exact hω.2
      · simp only [Set.indicator_of_notMem hω, norm_zero]; positivity
    have hf₂_int : Integrable f₂ P := by
      have heq : f₂ = fun ω ↦ B.indicator (fun ω' ↦ πS (X ω') j) ω *
          P[fun ω' ↦ areaInd j (A ω') | sigmaXZ X Z] ω := by
        ext ω; by_cases hω : ω ∈ B <;> simp [f₂, hω]
      have hbd_aesm : AEStronglyMeasurable (B.indicator (fun ω' ↦ πS (X ω') j)) P :=
        ((hπS_meas.stronglyMeasurable.indicator (s := B) hB).mono hmG).aestronglyMeasurable
      rw [heq]
      refine integrable_condExp.bdd_mul (c := (M : ℝ)) hbd_aesm (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ B
      · simp only [Set.indicator_of_mem hω]; exact hω.1
      · simp only [Set.indicator_of_notMem hω, norm_zero]; positivity
    have hset_eq : ∀ s : Set Ω, MeasurableSet[sigmaXZ X Z] s → P s < ⊤ →
        ∫ ω in s, f₁ ω ∂P = ∫ ω in s, f₂ ω ∂P := by
      intro s hs _
      have hsΩ : MeasurableSet s := hmG s hs
      let sB : Set Ω := s ∩ B
      have hsB : MeasurableSet[sigmaXZ X Z] sB := hs.inter hB
      have hsBΩ : MeasurableSet sB := hmG sB hsB
      let g₁ : Ω → ℝ := sB.indicator (fun ω ↦ πA j (X ω) (Z ω))
      have hg₁_sm : StronglyMeasurable[sigmaXZ X Z] g₁ := hπA_meas.stronglyMeasurable.indicator hsB
      have hg₁_bd : ∀ ω, ‖g₁ ω‖ ≤ (M : ℝ) := fun ω ↦ by
        by_cases hω : ω ∈ sB
        · simp only [g₁, Set.indicator_of_mem hω]; exact hω.2.2
        · simp only [g₁, Set.indicator_of_notMem hω, norm_zero]; positivity
      have hS_int : Integrable (fun ω ↦ boolInd (S ω)) P :=
        integrable_boolInd_comp (mΩ := mΩ) hS
      have hA_int : Integrable (fun ω ↦ areaInd j (A ω)) P :=
        integrable_areaInd_comp (mΩ := mΩ) hA j
      have hlhs_rew : ∫ ω in s, f₁ ω ∂P =
          ∫ ω, boolInd (S ω) * sB.indicator (fun ω' ↦ areaInd j (A ω')) ω ∂P := by
        have h1 : ∫ ω in s, f₁ ω ∂P =
            ∫ ω, g₁ ω * P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω ∂P := by
          rw [← integral_indicator hsΩ]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          by_cases hωs : ω ∈ s <;> by_cases hωB : ω ∈ B <;>
            simp [f₁, g₁, sB, hωs, hωB, mul_comm]
        have hg₁S_int : Integrable (fun ω ↦ g₁ ω * boolInd (S ω)) P :=
          hS_int.bdd_mul ((hg₁_sm.mono hmG).aestronglyMeasurable) (Eventually.of_forall hg₁_bd)
        have hpull : P[fun ω ↦ g₁ ω * boolInd (S ω) | sigmaXZ X Z] =ᵐ[P]
            fun ω ↦ g₁ ω * P[fun ω' ↦ boolInd (S ω') | sigmaXZ X Z] ω :=
          condExp_mul_of_stronglyMeasurable_left hg₁_sm hg₁S_int hS_int
        have h2 : ∫ ω in s, f₁ ω ∂P = ∫ ω, boolInd (S ω) * g₁ ω ∂P := by
          rw [h1, ← integral_congr_ae hpull, integral_condExp hmG]
          exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
        rw [h2]
        by_cases hS0 : P {ω | S ω = true} = 0
        · have hAE0 : ∀ᵐ ω ∂P, boolInd (S ω) = 0 := by
            have hnull : ∀ᵐ ω ∂P, ω ∉ {ω' | S ω' = true} := ae_iff.mpr (by simpa using hS0)
            filter_upwards [hnull] with ω hω
            simp [hω]
          have hL0 : ∫ ω, boolInd (S ω) * g₁ ω ∂P = 0 := by
            rw [← (by simp : ∫ _ : Ω, (0 : ℝ) ∂P = 0)]
            exact integral_congr_ae (hAE0.mono fun _ hω ↦ by simp [hω])
          have hR0 : ∫ ω, boolInd (S ω) * sB.indicator (fun ω' ↦ areaInd j (A ω')) ω ∂P = 0 := by
            rw [← (by simp : ∫ _ : Ω, (0 : ℝ) ∂P = 0)]
            exact integral_congr_ae (hAE0.mono fun _ hω ↦ by simp [hω])
          rw [hL0, hR0]
        · let Q := sampledMeasure P S
          have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
          rw [integral_boolInd_mul_eq hS hS0, integral_boolInd_mul_eq hS hS0]
          congr 1
          have hQ1 : ∫ ω, g₁ ω ∂Q = ∫ ω in sB, πA j (X ω) (Z ω) ∂Q :=
            integral_indicator hsBΩ
          have hQ2 : ∫ ω, sB.indicator (fun ω' ↦ areaInd j (A ω')) ω ∂Q =
              ∫ ω in sB, areaInd j (A ω) ∂Q :=
            integral_indicator hsBΩ
          rw [hQ1, hQ2, ← setIntegral_condExp (sigmaXZ_le hX hZ)
            (integrable_areaInd_comp (mΩ := mΩ) hA j) hsB]
          exact (setIntegral_congr_ae hsBΩ
            (((isSampleAreaProb_iff.mp hπA).2 j).mono fun _ h _ ↦ h)).symm
      have hrhs_rew : ∫ ω in s, f₂ ω ∂P =
          ∫ ω, boolInd (S ω) * sB.indicator (fun ω' ↦ areaInd j (A ω')) ω ∂P := by
        let g₂ : Ω → ℝ := sB.indicator (fun ω ↦ πS (X ω) j)
        have hg₂_sm : StronglyMeasurable[sigmaXZ X Z] g₂ :=
          hπS_meas.stronglyMeasurable.indicator hsB
        have hg₂_bd : ∀ ω, ‖g₂ ω‖ ≤ (M : ℝ) := fun ω ↦ by
          by_cases hω : ω ∈ sB
          · simp only [g₂, Set.indicator_of_mem hω]; exact hω.2.1
          · simp only [g₂, Set.indicator_of_notMem hω, norm_zero]; positivity
        have h1 : ∫ ω in s, f₂ ω ∂P =
            ∫ ω, g₂ ω * P[fun ω' ↦ areaInd j (A ω') | sigmaXZ X Z] ω ∂P := by
          rw [← integral_indicator hsΩ]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          by_cases hωs : ω ∈ s <;> by_cases hωB : ω ∈ B <;>
            simp [f₂, g₂, sB, hωs, hωB]
        have hg₂A_int : Integrable (fun ω ↦ g₂ ω * areaInd j (A ω)) P :=
          hA_int.bdd_mul ((hg₂_sm.mono hmG).aestronglyMeasurable) (Eventually.of_forall hg₂_bd)
        have hpull : P[fun ω ↦ g₂ ω * areaInd j (A ω) | sigmaXZ X Z] =ᵐ[P]
            fun ω ↦ g₂ ω * P[fun ω' ↦ areaInd j (A ω') | sigmaXZ X Z] ω :=
          condExp_mul_of_stronglyMeasurable_left hg₂_sm hg₂A_int hA_int
        have h2 : ∫ ω in s, f₂ ω ∂P = ∫ ω, g₂ ω * areaInd j (A ω) ∂P := by
          rw [h1, ← integral_congr_ae hpull, integral_condExp hmG]
        have h3 : (fun ω ↦ g₂ ω * areaInd j (A ω)) =
            fun ω ↦ πS (X ω) (A ω) * sB.indicator (fun ω' ↦ areaInd j (A ω')) ω := by
          ext ω
          by_cases hωsB : ω ∈ sB
          · by_cases hAω : A ω = j
            · simp [g₂, hωsB, hAω]
            · simp [g₂, hωsB, hAω]
          · simp [g₂, hωsB]
        rw [h2, h3]
        have hmH : MeasurableSpace.comap
            (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ≤ mΩ :=
          (hY₀.prodMk (hY₁.prodMk (hT.prodMk hZ))).comap_le
        have hmF : MeasurableSpace.comap S inferInstance ≤ mΩ := hS.comap_le
        have hmG_XA : sigmaXA X A ≤ mΩ := sigmaXA_le hX hA
        have hCI : CondIndep (sigmaXA X A) (MeasurableSpace.comap S inferInstance)
            (MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance)
            hmG_XA P :=
          ((isSamplingIgnorable_iff (mΩ := mΩ)).mp hA1).symm
        have hB_S : MeasurableSet[MeasurableSpace.comap S inferInstance] {ω | S ω = true} :=
          ⟨{true}, measurableSet_singleton true, rfl⟩
        have hXZ_le : sigmaXZ X Z ≤
            MeasurableSpace.comap (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔
              sigmaXA X A := by
          have hX_sup : Measurable[MeasurableSpace.comap
              (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A] X := by
            have hX_XA : Measurable[sigmaXA X A] X := by
              rw [sigmaXA_def]; exact measurable_fst.comp (comap_measurable _)
            exact hX_XA.mono le_sup_right le_rfl
          have hZ_sup : Measurable[MeasurableSpace.comap
              (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A] Z :=
            ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
              (comap_measurable (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)))).mono
              le_sup_left le_rfl
          rw [sigmaXZ_def]
          exact Measurable.comap_le (hX_sup.prodMk hZ_sup)
        have hA_sup : Measurable[MeasurableSpace.comap
            (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A]
            (fun ω ↦ areaInd j (A ω)) := by
          have hm : Measurable (Function.uncurry (fun (_ : 𝒳) (a : 𝒜) ↦ areaInd j a)) :=
            measurable_areaInd_comp measurable_snd j
          exact (measurable_sigmaXA_comp hm).mono le_sup_right le_rfl
        have hsBA_meas : Measurable[MeasurableSpace.comap
            (fun ω ↦ (Y false ω, Y true ω, T ω, Z ω)) inferInstance ⊔ sigmaXA X A]
            (sB.indicator (fun ω' ↦ areaInd j (A ω'))) :=
          hA_sup.indicator (hXZ_le sB hsB)
        have hsBA_int : Integrable (sB.indicator (fun ω' ↦ areaInd j (A ω'))) P :=
          hA_int.indicator hsBΩ
        have hsplit := integral_indicator_mul_eq_of_condIndep (mΩ := mΩ)
          hmF hmG_XA hmH hCI hB_S hsBA_meas hsBA_int
        have hS_ind : {ω | S ω = true}.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ boolInd (S ω) := by
          ext ω; exact (boolInd_eq_indicator S ω).symm
        rw [hS_ind] at hsplit
        rw [hsplit]
        refine integral_congr_ae ?_
        filter_upwards [(isSamplingProb_iff.mp hπS).2] with ω hω
        have hω' : P[fun ω' ↦ boolInd (S ω') | sigmaXA X A] ω = πS (X ω) (A ω) := hω
        rw [hω']
      exact hlhs_rew.trans hrhs_rew.symm
    have hae_eq := ae_eq_condExp_of_forall_setIntegral_eq hmG hf₂_int
      (fun _ _ _ ↦ hf₁_int.integrableOn) (fun s hs hPs ↦ hset_eq s hs hPs)
      hf₁_sm.aestronglyMeasurable
    have hself : P[f₂ | sigmaXZ X Z] =ᵐ[P] f₂ :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmG hf₂_sm hf₂_int)
    filter_upwards [hae_eq.trans hself] with ω hω hbd
    have hωB : ω ∈ B := hbd
    simpa [f₁, f₂, hωB] using hω
  filter_upwards [ae_all_iff.mpr hM_eq] with ω hω
  obtain ⟨M, hM⟩ := exists_nat_ge (max ‖πS (X ω) j‖ ‖πA j (X ω) (Z ω)‖)
  exact hω M ⟨(le_max_left _ _).trans hM, (le_max_right _ _).trans hM⟩

end BayesSampling

section AuxPreds

variable {Ω 𝒳 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-! ### Auxiliary Bayes sampling-probability factorization (Section 3.2) -/

/-- Marginal population sampling probability $\pi_S(x) = \mathbb{P}(S = 1 \mid X = x)$. -/
def IsPopSamplingProb (P : Measure Ω) (X : Ω → 𝒳) (S : Ω → Bool) (πSX : 𝒳 → ℝ) : Prop :=
  Measurable πSX ∧ P[fun ω ↦ boolInd (S ω) | sigmaX X] =ᵐ[P] fun ω ↦ πSX (X ω)

/-- Unfolding equivalence for `IsPopSamplingProb`. -/
@[simp, grind =]
theorem isPopSamplingProb_iff {P : Measure Ω} {X : Ω → 𝒳} {S : Ω → Bool} {πSX : 𝒳 → ℝ} :
    IsPopSamplingProb P X S πSX ↔
      Measurable πSX ∧ P[fun ω ↦ boolInd (S ω) | sigmaX X] =ᵐ[P] fun ω ↦ πSX (X ω) :=
  Iff.rfl

/-- Survey area probability given demographic covariates only,
$\pi_{A, S=1}(j \mid x) = \mathbb{P}(A = j \mid X = x, S = 1)$. -/
def IsSampleAreaMarginalProb (P : Measure Ω) (X : Ω → 𝒳) (A : Ω → 𝒜) (S : Ω → Bool)
    (πAXS : 𝒜 → 𝒳 → ℝ) : Prop :=
  (∀ j, Measurable (πAXS j)) ∧
    ∀ j, (sampledMeasure P S)[fun ω ↦ areaInd j (A ω) | sigmaX X] =ᵐ[sampledMeasure P S]
      fun ω ↦ πAXS j (X ω)

/-- Unfolding equivalence for `IsSampleAreaMarginalProb`. -/
@[simp, grind =]
theorem isSampleAreaMarginalProb_iff {P : Measure Ω} {X : Ω → 𝒳} {A : Ω → 𝒜} {S : Ω → Bool}
    {πAXS : 𝒜 → 𝒳 → ℝ} :
    IsSampleAreaMarginalProb P X A S πAXS ↔
      (∀ j, Measurable (πAXS j)) ∧
        ∀ j, (sampledMeasure P S)[fun ω ↦ areaInd j (A ω) | sigmaX X] =ᵐ[sampledMeasure P S]
          fun ω ↦ πAXS j (X ω) :=
  Iff.rfl

end AuxPreds

section BayesFactorization

variable {Ω 𝒳 𝒵 𝒜 : Type*} [mΩ : MeasurableSpace Ω]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒜]

/-- Product-form Bayes identity (Section 3.2):
$\pi_S(X, j)\mathbb{P}(A = j \mid X) = \mathbb{P}(S = 1 \mid X)\mathbb{P}(A = j \mid X, S = 1)$
$P$-almost surely. -/
theorem samplingProb_mul_popAreaProb_ae_eq
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {πAX : 𝒜 → 𝒳 → ℝ} {πSX : 𝒳 → ℝ} {πAXS : 𝒜 → 𝒳 → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπAX : IsPopAreaProb P X A πAX)
    (hπSX : IsPopSamplingProb P X S πSX) (hπAXS : IsSampleAreaMarginalProb P X A S πAXS)
    (j : 𝒜) :
    (fun ω ↦ πS (X ω) j * πAX j (X ω)) =ᵐ[P] fun ω ↦ πSX (X ω) * πAXS j (X ω) := by
  have hmX : sigmaX X ≤ mΩ := sigmaX_le hX
  have hπS_meas : Measurable[sigmaX X] (fun ω ↦ πS (X ω) j) :=
    measurable_sigmaX_comp
      ((isSamplingProb_iff.mp hπS).1.comp (measurable_id.prodMk measurable_const))
  have hπAX_meas : Measurable[sigmaX X] (fun ω ↦ πAX j (X ω)) :=
    measurable_sigmaX_comp ((isPopAreaProb_iff.mp hπAX).1 j)
  have hπSX_meas : Measurable[sigmaX X] (fun ω ↦ πSX (X ω)) :=
    measurable_sigmaX_comp (isPopSamplingProb_iff.mp hπSX).1
  have hπAXS_meas : Measurable[sigmaX X] (fun ω ↦ πAXS j (X ω)) :=
    measurable_sigmaX_comp ((isSampleAreaMarginalProb_iff.mp hπAXS).1 j)
  have hM_eq : ∀ M : ℕ, ∀ᵐ ω ∂P,
      ‖πS (X ω) j‖ ≤ (M : ℝ) ∧ ‖πAXS j (X ω)‖ ≤ (M : ℝ) →
        πS (X ω) j * πAX j (X ω) = πSX (X ω) * πAXS j (X ω) := by
    intro M
    let B : Set Ω := {ω | ‖πS (X ω) j‖ ≤ (M : ℝ) ∧ ‖πAXS j (X ω)‖ ≤ (M : ℝ)}
    have hB : MeasurableSet[sigmaX X] B :=
      ((continuous_norm.measurable.comp hπS_meas) measurableSet_Iic).inter
        ((continuous_norm.measurable.comp hπAXS_meas) measurableSet_Iic)
    let f₁ : Ω → ℝ := B.indicator (fun ω ↦ πS (X ω) j * πAX j (X ω))
    let f₂ : Ω → ℝ := B.indicator (fun ω ↦ πSX (X ω) * πAXS j (X ω))
    have hf₁_sm : StronglyMeasurable[sigmaX X] f₁ :=
      (hπS_meas.stronglyMeasurable.mul hπAX_meas.stronglyMeasurable).indicator hB
    have hf₂_sm : StronglyMeasurable[sigmaX X] f₂ :=
      (hπSX_meas.stronglyMeasurable.mul hπAXS_meas.stronglyMeasurable).indicator hB
    have hAX_int : Integrable (fun ω ↦ πAX j (X ω)) P :=
      integrable_condExp.congr ((isPopAreaProb_iff.mp hπAX).2 j)
    have hSX_int : Integrable (fun ω ↦ πSX (X ω)) P :=
      integrable_condExp.congr (isPopSamplingProb_iff.mp hπSX).2
    have hf₁_int : Integrable f₁ P := by
      have heq : f₁ = fun ω ↦ B.indicator (fun ω' ↦ πS (X ω') j) ω * πAX j (X ω) := by
        ext ω; by_cases hω : ω ∈ B <;> simp [f₁, hω]
      have hbd_aesm : AEStronglyMeasurable (B.indicator (fun ω' ↦ πS (X ω') j)) P :=
        ((hπS_meas.stronglyMeasurable.indicator (s := B) hB).mono hmX).aestronglyMeasurable
      rw [heq]
      refine hAX_int.bdd_mul (c := (M : ℝ)) hbd_aesm (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ B
      · simp only [Set.indicator_of_mem hω]; exact hω.1
      · simp only [Set.indicator_of_notMem hω, norm_zero]; positivity
    have hf₂_int : Integrable f₂ P := by
      have heq : f₂ = fun ω ↦ B.indicator (fun ω' ↦ πAXS j (X ω')) ω * πSX (X ω) := by
        ext ω; by_cases hω : ω ∈ B <;> simp [f₂, hω, mul_comm]
      have hbd_aesm : AEStronglyMeasurable (B.indicator (fun ω' ↦ πAXS j (X ω'))) P :=
        ((hπAXS_meas.stronglyMeasurable.indicator (s := B) hB).mono hmX).aestronglyMeasurable
      rw [heq]
      refine hSX_int.bdd_mul (c := (M : ℝ)) hbd_aesm (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ B
      · simp only [Set.indicator_of_mem hω]; exact hω.2
      · simp only [Set.indicator_of_notMem hω, norm_zero]; positivity
    have hset_eq : ∀ s : Set Ω, MeasurableSet[sigmaX X] s → P s < ⊤ →
        ∫ ω in s, f₁ ω ∂P = ∫ ω in s, f₂ ω ∂P := by
      intro s hs _
      have hsΩ : MeasurableSet s := hmX s hs
      let sB : Set Ω := s ∩ B
      have hsB : MeasurableSet[sigmaX X] sB := hs.inter hB
      have hsBΩ : MeasurableSet sB := hmX sB hsB
      have hS_int : Integrable (fun ω ↦ boolInd (S ω)) P :=
        integrable_boolInd_comp (mΩ := mΩ) hS
      have hA_int : Integrable (fun ω ↦ areaInd j (A ω)) P :=
        integrable_areaInd_comp (mΩ := mΩ) hA j
      have hlhs : ∫ ω in s, f₁ ω ∂P =
          ∫ ω, boolInd (S ω) * sB.indicator (fun ω' ↦ areaInd j (A ω')) ω ∂P := by
        let g₁ : Ω → ℝ := sB.indicator (fun ω ↦ πS (X ω) j)
        have hg₁_sm : StronglyMeasurable[sigmaX X] g₁ := hπS_meas.stronglyMeasurable.indicator hsB
        have hg₁_bd : ∀ ω, ‖g₁ ω‖ ≤ (M : ℝ) := fun ω ↦ by
          by_cases hω : ω ∈ sB
          · simp only [g₁, Set.indicator_of_mem hω]; exact hω.2.1
          · simp only [g₁, Set.indicator_of_notMem hω, norm_zero]; positivity
        have h1 : ∫ ω in s, f₁ ω ∂P =
            ∫ ω, g₁ ω * P[fun ω' ↦ areaInd j (A ω') | sigmaX X] ω ∂P := by
          rw [← integral_indicator hsΩ]
          refine integral_congr_ae ?_
          filter_upwards [(isPopAreaProb_iff.mp hπAX).2 j] with ω hω
          have hω' : P[fun ω' ↦ areaInd j (A ω') | sigmaX X] ω = πAX j (X ω) := hω
          rw [hω']
          by_cases hωs : ω ∈ s <;> by_cases hωB : ω ∈ B <;> simp [f₁, g₁, sB, hωs, hωB]
        have hg₁A_int : Integrable (fun ω ↦ g₁ ω * areaInd j (A ω)) P :=
          hA_int.bdd_mul ((hg₁_sm.mono hmX).aestronglyMeasurable) (Eventually.of_forall hg₁_bd)
        have hpull₁ : P[fun ω ↦ g₁ ω * areaInd j (A ω) | sigmaX X] =ᵐ[P]
            fun ω ↦ g₁ ω * P[fun ω' ↦ areaInd j (A ω') | sigmaX X] ω :=
          condExp_mul_of_stronglyMeasurable_left hg₁_sm hg₁A_int hA_int
        have h2 : ∫ ω in s, f₁ ω ∂P = ∫ ω, g₁ ω * areaInd j (A ω) ∂P := by
          rw [h1, ← integral_congr_ae hpull₁, integral_condExp hmX]
        have h3 : (fun ω ↦ g₁ ω * areaInd j (A ω)) =
            fun ω ↦ sB.indicator (fun ω' ↦ areaInd j (A ω')) ω * πS (X ω) (A ω) := by
          ext ω
          by_cases hωsB : ω ∈ sB
          · by_cases hAω : A ω = j
            · simp [g₁, hωsB, hAω, mul_comm]
            · simp [g₁, hωsB, hAω]
          · simp [g₁, hωsB]
        have hm_ind : Measurable (Function.uncurry fun (_ : 𝒳) (a : 𝒜) ↦ areaInd j a) :=
          measurable_areaInd_comp measurable_snd j
        have hg_XA_sm : StronglyMeasurable[sigmaXA X A]
            (sB.indicator (fun ω' ↦ areaInd j (A ω'))) :=
          (stronglyMeasurable_sigmaXA_comp hm_ind).indicator (sigmaX_le_sigmaXA X A sB hsB)
        have hg_XA_int : Integrable (sB.indicator (fun ω' ↦ areaInd j (A ω'))) P :=
          hA_int.indicator hsBΩ
        have hgS_int : Integrable (fun ω ↦ sB.indicator (fun ω' ↦ areaInd j (A ω')) ω *
            boolInd (S ω)) P :=
          hS_int.bdd_mul hg_XA_int.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
            by_cases hω : ω ∈ sB
            · simp only [Set.indicator_of_mem hω]; exact norm_areaInd_le_one j (A ω)
            · simp only [Set.indicator_of_notMem hω, norm_zero]; norm_num)
        have hpull₂ := condExp_mul_of_stronglyMeasurable_left hg_XA_sm hgS_int hS_int
        rw [h2, h3]
        calc ∫ ω, sB.indicator (fun ω' ↦ areaInd j (A ω')) ω * πS (X ω) (A ω) ∂P
            = ∫ ω, sB.indicator (fun ω' ↦ areaInd j (A ω')) ω *
                P[fun ω' ↦ boolInd (S ω') | sigmaXA X A] ω ∂P := by
                refine integral_congr_ae ?_
                filter_upwards [(isSamplingProb_iff.mp hπS).2] with ω hω
                have hω' : P[fun ω' ↦ boolInd (S ω') | sigmaXA X A] ω = πS (X ω) (A ω) := hω
                rw [hω']
          _ = ∫ ω, P[sB.indicator (fun ω' ↦ areaInd j (A ω')) *
                fun ω' ↦ boolInd (S ω') | sigmaXA X A] ω ∂P := (integral_congr_ae hpull₂).symm
          _ = ∫ ω, sB.indicator (fun ω' ↦ areaInd j (A ω')) ω * boolInd (S ω) ∂P :=
                integral_condExp (sigmaXA_le hX hA)
          _ = ∫ ω, boolInd (S ω) * sB.indicator (fun ω' ↦ areaInd j (A ω')) ω ∂P :=
                integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
      have hrhs : ∫ ω in s, f₂ ω ∂P =
          ∫ ω, boolInd (S ω) * sB.indicator (fun ω' ↦ areaInd j (A ω')) ω ∂P := by
        let g₂ : Ω → ℝ := sB.indicator (fun ω ↦ πAXS j (X ω))
        have hg₂_sm : StronglyMeasurable[sigmaX X] g₂ :=
          hπAXS_meas.stronglyMeasurable.indicator hsB
        have hg₂_bd : ∀ ω, ‖g₂ ω‖ ≤ (M : ℝ) := fun ω ↦ by
          by_cases hω : ω ∈ sB
          · simp only [g₂, Set.indicator_of_mem hω]; exact hω.2.2
          · simp only [g₂, Set.indicator_of_notMem hω, norm_zero]; positivity
        have h1 : ∫ ω in s, f₂ ω ∂P =
            ∫ ω, g₂ ω * P[fun ω' ↦ boolInd (S ω') | sigmaX X] ω ∂P := by
          rw [← integral_indicator hsΩ]
          refine integral_congr_ae ?_
          filter_upwards [(isPopSamplingProb_iff.mp hπSX).2] with ω hω
          have hω' : P[fun ω' ↦ boolInd (S ω') | sigmaX X] ω = πSX (X ω) := hω
          rw [hω']
          by_cases hωs : ω ∈ s <;> by_cases hωB : ω ∈ B <;>
            simp [f₂, g₂, sB, hωs, hωB, mul_comm]
        have hg₂S_int : Integrable (fun ω ↦ g₂ ω * boolInd (S ω)) P :=
          hS_int.bdd_mul ((hg₂_sm.mono hmX).aestronglyMeasurable) (Eventually.of_forall hg₂_bd)
        have hpull : P[fun ω ↦ g₂ ω * boolInd (S ω) | sigmaX X] =ᵐ[P]
            fun ω ↦ g₂ ω * P[fun ω' ↦ boolInd (S ω') | sigmaX X] ω :=
          condExp_mul_of_stronglyMeasurable_left hg₂_sm hg₂S_int hS_int
        have h2 : ∫ ω in s, f₂ ω ∂P = ∫ ω, boolInd (S ω) * g₂ ω ∂P := by
          rw [h1, ← integral_congr_ae hpull, integral_condExp hmX]
          exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
        rw [h2]
        by_cases hS0 : P {ω | S ω = true} = 0
        · have hAE0 : ∀ᵐ ω ∂P, boolInd (S ω) = 0 := by
            have hnull : ∀ᵐ ω ∂P, ω ∉ {ω' | S ω' = true} := ae_iff.mpr (by simpa using hS0)
            filter_upwards [hnull] with ω hω; simp [hω]
          have hL0 : ∫ ω, boolInd (S ω) * g₂ ω ∂P = 0 := by
            rw [← (by simp : ∫ _ : Ω, (0 : ℝ) ∂P = 0)]
            exact integral_congr_ae (hAE0.mono fun _ hω ↦ by simp [hω])
          have hR0 : ∫ ω, boolInd (S ω) * sB.indicator (fun ω' ↦ areaInd j (A ω')) ω ∂P = 0 := by
            rw [← (by simp : ∫ _ : Ω, (0 : ℝ) ∂P = 0)]
            exact integral_congr_ae (hAE0.mono fun _ hω ↦ by simp [hω])
          rw [hL0, hR0]
        · let Q := sampledMeasure P S
          have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
          rw [integral_boolInd_mul_eq hS hS0, integral_boolInd_mul_eq hS hS0]
          congr 1
          have hQ1 : ∫ ω, g₂ ω ∂Q = ∫ ω in sB, πAXS j (X ω) ∂Q := integral_indicator hsBΩ
          have hQ2 : ∫ ω, sB.indicator (fun ω' ↦ areaInd j (A ω')) ω ∂Q =
              ∫ ω in sB, areaInd j (A ω) ∂Q := integral_indicator hsBΩ
          rw [hQ1, hQ2, ← setIntegral_condExp hmX (integrable_areaInd_comp (mΩ := mΩ) hA j) hsB]
          exact (setIntegral_congr_ae hsBΩ
            (((isSampleAreaMarginalProb_iff.mp hπAXS).2 j).mono fun _ h _ ↦ h)).symm
      exact hlhs.trans hrhs.symm
    have hae_eq := ae_eq_condExp_of_forall_setIntegral_eq hmX hf₂_int
      (fun _ _ _ ↦ hf₁_int.integrableOn) (fun s hs hPs ↦ hset_eq s hs hPs)
      hf₁_sm.aestronglyMeasurable
    have hself : P[f₂ | sigmaX X] =ᵐ[P] f₂ :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmX hf₂_sm hf₂_int)
    filter_upwards [hae_eq.trans hself] with ω hω hbd
    have hωB : ω ∈ B := hbd
    simpa [f₁, f₂, hωB] using hω
  filter_upwards [ae_all_iff.mpr hM_eq] with ω hω
  obtain ⟨M, hM⟩ := exists_nat_ge (max ‖πS (X ω) j‖ ‖πAXS j (X ω)‖)
  exact hω M ⟨(le_max_left _ _).trans hM, (le_max_right _ _).trans hM⟩

/-- Under overlap `(A3)`, the marginal area share given `X` is strictly positive $P$-almost surely.
-/
theorem popAreaProb_ae_pos_of_overlap
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ} {πAX : 𝒜 → 𝒳 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπA : IsSampleAreaProb P X Z A S πA)
    (hπAX : IsPopAreaProb P X A πAX) (hov : HasAreaCausalOverlap πS πA e) (j : 𝒜) :
    ∀ᵐ ω ∂P, 0 < πAX j (X ω) := by
  let Q := sampledMeasure P S
  have hS0 : P {ω | S ω = true} ≠ 0 := sampling_measure_ne_zero_of_overlap hX hA hS hπS hov
  have : IsProbabilityMeasure Q := isProbabilityMeasure_sampledMeasure hS0
  obtain ⟨ε, hε, hε_πS, hε_πA, _⟩ := hasAreaCausalOverlap_iff.mp hov
  have hπAX_nn : ∀ᵐ ω ∂P, 0 ≤ πAX j (X ω) := by
    have hce_nn : (fun _ : Ω ↦ (0 : ℝ)) ≤ᵐ[P] P[fun ω ↦ areaInd j (A ω) | sigmaX X] :=
      condExp_nonneg (Eventually.of_forall fun ω ↦ areaInd_nonneg j (A ω))
    filter_upwards [hce_nn, (isPopAreaProb_iff.mp hπAX).2 j] with ω h0 hω
    have h0' : (0 : ℝ) ≤ P[fun ω' ↦ areaInd j (A ω') | sigmaX X] ω := h0
    have hω' : P[fun ω' ↦ areaInd j (A ω') | sigmaX X] ω = πAX j (X ω) := hω
    linarith
  let E : Set Ω := {ω | πAX j (X ω) ≤ 0}
  have hE_X : MeasurableSet[sigmaX X] E :=
    (measurable_sigmaX_comp ((isPopAreaProb_iff.mp hπAX).1 j)) measurableSet_Iic
  have hE_XZ : MeasurableSet[sigmaXZ X Z] E := sigmaX_le_sigmaXZ X Z E hE_X
  have hE_XA : MeasurableSet[sigmaXA X A] E := sigmaX_le_sigmaXA X A E hE_X
  have hEΩ : MeasurableSet E := sigmaX_le hX E hE_X
  have hAX_intE : ∫ ω in E, πAX j (X ω) ∂P = 0 := by
    rw [← (by simp : ∫ _ in E, (0 : ℝ) ∂P = 0)]
    refine setIntegral_congr_ae hEΩ ?_
    filter_upwards [hπAX_nn] with ω hnn hωE
    exact le_antisymm hωE hnn
  have hA_intE : ∫ ω in E, areaInd j (A ω) ∂P = 0 := by
    have heq := setIntegral_condExp (sigmaX_le hX)
      (integrable_areaInd_comp (mΩ := mΩ) (P := P) hA j) hE_X
    rw [← heq]
    have hce := setIntegral_congr_ae hEΩ
      (((isPopAreaProb_iff.mp hπAX).2 j).mono fun _ h _ ↦ h)
    simpa [hce] using hAX_intE
  have hSA_intE : ∫ ω in E, boolInd (S ω) * areaInd j (A ω) ∂P = 0 := by
    have hA_ind_int : Integrable (fun ω ↦ areaInd j (A ω)) (P.restrict E) :=
      (integrable_areaInd_comp (mΩ := mΩ) (P := P) hA j).integrableOn
    have hSA_ind_int : Integrable (fun ω ↦ boolInd (S ω) * areaInd j (A ω)) (P.restrict E) :=
      hA_ind_int.bdd_mul (measurable_boolInd_comp hS).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ norm_boolInd_le_one (S ω))
    have hle : ∫ ω in E, boolInd (S ω) * areaInd j (A ω) ∂P ≤ ∫ ω in E, areaInd j (A ω) ∂P :=
      integral_mono hSA_ind_int hA_ind_int fun ω ↦
        mul_le_of_le_one_left (areaInd_nonneg j (A ω)) (boolInd_le_one (S ω))
    have hge : 0 ≤ ∫ ω in E, boolInd (S ω) * areaInd j (A ω) ∂P :=
      integral_nonneg fun ω ↦ mul_nonneg (boolInd_nonneg (S ω)) (areaInd_nonneg j (A ω))
    linarith
  have hQ_intE : ∫ ω in E, areaInd j (A ω) ∂Q = 0 := by
    have hbool_mul : ∫ ω, boolInd (S ω) * E.indicator (fun ω' ↦ areaInd j (A ω')) ω ∂P =
        ∫ ω in E, boolInd (S ω) * areaInd j (A ω) ∂P := by
      rw [← integral_indicator hEΩ]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ E <;> simp [hω]
    rw [← hbool_mul, integral_boolInd_mul_eq hS hS0, integral_indicator hEΩ] at hSA_intE
    have hS_pos : 0 < P.real {ω | S ω = true} :=
      lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff).mpr hS0).symm
    exact (mul_eq_zero.mp hSA_intE).resolve_left hS_pos.ne'
  have hQ_piA_intE : ∫ ω in E, πA j (X ω) (Z ω) ∂Q = 0 := by
    have hce := setIntegral_condExp (sigmaXZ_le hX hZ)
      (integrable_areaInd_comp (mΩ := mΩ) (P := Q) hA j) hE_XZ
    rw [← hce] at hQ_intE
    have heq := setIntegral_congr_ae hEΩ (((isSampleAreaProb_iff.mp hπA).2 j).mono fun _ h _ ↦ h)
    exact heq.symm.trans hQ_intE
  have hQE_zero : Q.real E = 0 := by
    have hπA_intE : Integrable (fun ω ↦ πA j (X ω) (Z ω)) (Q.restrict E) :=
      (integrable_condExp.congr ((isSampleAreaProb_iff.mp hπA).2 j)).integrableOn
    have hge : ε * Q.real E ≤ ∫ ω in E, πA j (X ω) (Z ω) ∂Q := by
      have hconst : ∫ _ in E, ε ∂Q = ε * Q.real E := by
        simp [smul_eq_mul, mul_comm]
      rw [← hconst]
      exact integral_mono (integrableOn_const (C := ε) (hs := measure_ne_top Q E)) hπA_intE
        fun ω ↦ (hε_πA j (X ω) (Z ω)).1.le
    have hnn : 0 ≤ Q.real E := measureReal_nonneg
    nlinarith
  have hQE0 : Q E = 0 := (measureReal_eq_zero_iff (measure_ne_top Q E)).mp hQE_zero
  have hPSE0 : P ({ω | S ω = true} ∩ E) = 0 := by
    by_contra hne
    have hpos : 0 < Q E := by
      dsimp only [Q]; rw [sampledMeasure_def]
      exact cond_pos_of_inter_ne_zero (hS (measurableSet_singleton true)) hne
    exact hpos.ne' hQE0
  have hS_intE : ∫ ω in E, boolInd (S ω) ∂P = 0 := by
    rw [← (by simp : ∫ _ in E, (0 : ℝ) ∂P = 0)]
    refine setIntegral_congr_ae hEΩ ?_
    have hnull : ∀ᵐ ω ∂P, ω ∉ {ω' | S ω' = true} ∩ E :=
      ae_iff.mpr (by convert hPSE0 using 2; ext ω; simp)
    filter_upwards [hnull] with ω hω hωE
    have hSf : S ω ≠ true := fun hSt ↦ hω ⟨hSt, hωE⟩
    simp [hSf]
  have hπS_intE : ∫ ω in E, πS (X ω) (A ω) ∂P = 0 := by
    have hce := setIntegral_condExp (sigmaXA_le hX hA)
      (integrable_boolInd_comp (mΩ := mΩ) (P := P) hS) hE_XA
    rw [← hce] at hS_intE
    have heq := setIntegral_congr_ae hEΩ ((isSamplingProb_iff.mp hπS).2.mono fun _ h _ ↦ h)
    exact heq.symm.trans hS_intE
  have hPE_zero : P.real E = 0 := by
    have hπS_int : Integrable (fun ω ↦ πS (X ω) (A ω)) (P.restrict E) :=
      (integrable_condExp.congr (isSamplingProb_iff.mp hπS).2).integrableOn
    have hge : ε * P.real E ≤ ∫ ω in E, πS (X ω) (A ω) ∂P := by
      have hconst : ∫ _ in E, ε ∂P = ε * P.real E := by
        simp [smul_eq_mul, mul_comm]
      rw [← hconst]
      exact integral_mono (integrableOn_const (C := ε) (hs := measure_ne_top P E)) hπS_int
        fun ω ↦ (hε_πS (A ω) (X ω)).1.le
    have hnn : 0 ≤ P.real E := measureReal_nonneg
    nlinarith
  have hPE0 : P E = 0 := (measureReal_eq_zero_iff (measure_ne_top P E)).mp hPE_zero
  have hnull : ∀ᵐ ω ∂P, ω ∉ E := ae_iff.mpr (by simpa [E] using hPE0)
  filter_upwards [hnull] with ω hω
  exact lt_of_not_ge hω

/-- Bayes formula for $\pi_S(X, j)$ when $\mathbb{P}(A = j \mid X) > 0$ $P$-a.e.:
$\pi_S(X, j) = \frac{\mathbb{P}(S = 1 \mid X)\mathbb{P}(A = j \mid X, S = 1)}
{\mathbb{P}(A = j \mid X)}$. -/
theorem samplingProb_ae_eq_bayes_of_pos
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {πAX : 𝒜 → 𝒳 → ℝ} {πSX : 𝒳 → ℝ} {πAXS : 𝒜 → 𝒳 → ℝ}
    (hX : Measurable X) (hA : Measurable A) (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπAX : IsPopAreaProb P X A πAX)
    (hπSX : IsPopSamplingProb P X S πSX) (hπAXS : IsSampleAreaMarginalProb P X A S πAXS)
    (j : 𝒜) (hpos : ∀ᵐ ω ∂P, 0 < πAX j (X ω)) :
    (fun ω ↦ πS (X ω) j) =ᵐ[P]
      fun ω ↦ πSX (X ω) * πAXS j (X ω) / πAX j (X ω) := by
  have hprod := samplingProb_mul_popAreaProb_ae_eq hX hA hS hπS hπAX hπSX hπAXS j
  filter_upwards [hprod, hpos] with ω hω hposω
  exact (eq_div_iff hposω.ne').mpr hω

/-- Bayes formula for $\pi_S(X, j)$ under overlap `(A3)` (Section 3.2):
$\pi_S(X, j) = \frac{\mathbb{P}(S = 1 \mid X)\mathbb{P}(A = j \mid X, S = 1)}
{\mathbb{P}(A = j \mid X)}$ $P$-almost surely. -/
theorem samplingProb_ae_eq_bayes
    [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Z : Ω → 𝒵} {A : Ω → 𝒜} {S : Ω → Bool}
    {πS : 𝒳 → 𝒜 → ℝ} {πA : 𝒜 → 𝒳 → 𝒵 → ℝ} {e : 𝒳 → 𝒵 → ℝ}
    {πAX : 𝒜 → 𝒳 → ℝ} {πSX : 𝒳 → ℝ} {πAXS : 𝒜 → 𝒳 → ℝ}
    (hX : Measurable X) (hZ : Measurable Z) (hA : Measurable A) (hS : Measurable S)
    (hπS : IsSamplingProb P X A S πS) (hπA : IsSampleAreaProb P X Z A S πA)
    (hπAX : IsPopAreaProb P X A πAX) (hπSX : IsPopSamplingProb P X S πSX)
    (hπAXS : IsSampleAreaMarginalProb P X A S πAXS)
    (hov : HasAreaCausalOverlap πS πA e) (j : 𝒜) :
    (fun ω ↦ πS (X ω) j) =ᵐ[P]
      fun ω ↦ πSX (X ω) * πAXS j (X ω) / πAX j (X ω) :=
  samplingProb_ae_eq_bayes_of_pos hX hA hS hπS hπAX hπSX hπAXS j
    (popAreaProb_ae_pos_of_overlap hX hZ hA hS hπS hπA hπAX hov j)

end BayesFactorization

end

end Papers.arxiv_2605_03285
