module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selim Gatti, "Assessing model calibration
   with boosting trees", arXiv:2606.08084v2, https://arxiv.org/abs/2606.08084. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08084.ConditionalTests
public import Mathlib.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Condexp

/-!
# Conditional and Unconditional Asymptotic Normality for Calibration Tests

Formalization of Proposition 3.1 (`\label{prop theory cal}`, `Manuscript.tex:594-611`), the
Section 3.4 auto-calibration Studentized CLT (`\label{convergence auto cal}`,
`Manuscript.tex:671-681`), and Appendix A (`Manuscript.tex:1939-1969`) from Selim Gatti,
*Assessing model calibration with boosting trees* (`arXiv:2606.08084v2`, 2026) under standard
Lean axioms, for arbitrary measurable feature and boosting spaces `(𝓧, m𝓧)` and `(β, mβ)`
without `StandardBorelSpace` assumptions on `𝓧` or `β` and without unconditional `L²(P)`
integrability of `Z_i`.

## Main declarations

* `Papers.arxiv_2606_08084.ae_condExpKernel_map_eq_frozen`: `P`-a.e. identification of the
  conditional law of `(Z_i)_{i ∈ ℕ}` under `condExpKernel P (mβ.comap B) ω₀` with the frozen law
  under `P` at `B ω₀`.
* `Papers.arxiv_2606_08084.conditionally_iid_given_boosting`: conditional independence
  (`iCondIndepFun`) and `P`-a.e. fiberwise i.i.d. structure of `(Z_i)_{i ∈ ℕ}` given `B`.
* `Papers.arxiv_2606_08084.ae_condExpKernel_variance_eq_frozen`: `P`-a.e. equality of
  conditional and frozen variances (`Var` and `eVar`).
* `Papers.arxiv_2606_08084.ae_condExpKernel_tendstoInDistribution_testStat_cal`,
  `Papers.arxiv_2606_08084.ae_condExpKernel_tendstoInDistribution_testStat_auto_cal`:
  `P`-a.e. conditional Studentized CLT under strong calibration and auto-calibration (`Appendix A`).
* `Papers.arxiv_2606_08084.tendstoInDistribution_of_ae_frozen`: unconditional convergence in
  distribution via Fubini and dominated convergence.
* `Papers.arxiv_2606_08084.prop_theory_cal`,
  `Papers.arxiv_2606_08084.prop_theory_auto_cal`: full statements of Proposition 3.1 and
  Section 3.4's auto-calibration CLT (conditional i.i.d., conditional CLT, and unconditional CLT).
* `Papers.arxiv_2606_08084.prop_theory_cal_of_refPair`,
  `Papers.arxiv_2606_08084.prop_theory_auto_cal_of_refPair`,
  `Papers.arxiv_2606_08084.prop_theory_cal_of_boostingSample`,
  `Papers.arxiv_2606_08084.prop_theory_auto_cal_of_boostingSample`,
  `Papers.arxiv_2606_08084.prop_theory_cal_of_subsigma`,
  `Papers.arxiv_2606_08084.prop_theory_auto_cal_of_subsigma`: specializations to reference-pair
  copies, finite boosting samples, and sub-`σ`-algebras.

## Source correspondence

* Proposition 3.1 (`\label{prop theory cal}`, `Manuscript.tex:594-611`): `prop_theory_cal`,
  `prop_theory_cal_of_boostingSample`, `prop_theory_cal_of_subsigma`.
* Section 3.4 (`\label{convergence auto cal}`, `Manuscript.tex:671-681`):
  `prop_theory_auto_cal`, `prop_theory_auto_cal_of_boostingSample`,
  `prop_theory_auto_cal_of_subsigma`.
* Appendix A (`Manuscript.tex:1939-1969`): `ae_condExpKernel_map_eq_frozen`,
  `conditionally_iid_given_boosting`, `ae_condExpKernel_variance_eq_frozen`,
  `ae_condExpKernel_tendstoInDistribution_testStat_cal`, `tendstoInDistribution_of_ae_frozen`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set BoundedContinuousFunction
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2606_08084

/-! ### Private cylinder `π`-system and measurability helpers -/

private def cylSet (p : Σ S : Finset ℕ, (↥S → ℚ)) : Set (ℕ → ℝ) :=
  {z : ℕ → ℝ | ∀ (i : ℕ) (hi : i ∈ p.1), z i ≤ (p.2 ⟨i, hi⟩ : ℝ)}

private lemma measurableSet_cylSet (p : Σ S : Finset ℕ, (↥S → ℚ)) :
    MeasurableSet (cylSet p) := by
  have heq :
      cylSet p = ⋂ i : ↥p.1, (fun z : ℕ → ℝ ↦ z i.1) ⁻¹' Iic (p.2 i : ℝ) := by
    ext z
    simp [cylSet]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) measurableSet_Iic

private lemma isPiSystem_range_cylSet : IsPiSystem (Set.range cylSet) := by
  classical
  rintro _ ⟨⟨S₁, q₁⟩, rfl⟩ _ ⟨⟨S₂, q₂⟩, rfl⟩ -
  let q' : ↥(S₁ ∪ S₂) → ℚ := fun i ↦
    if h1 : i.1 ∈ S₁ then
      if h2 : i.1 ∈ S₂ then min (q₁ ⟨i.1, h1⟩) (q₂ ⟨i.1, h2⟩) else q₁ ⟨i.1, h1⟩
    else
      if h2 : i.1 ∈ S₂ then q₂ ⟨i.1, h2⟩ else 0
  refine ⟨⟨S₁ ∪ S₂, q'⟩, ?_⟩
  ext z
  simp only [cylSet, mem_inter_iff, mem_ofPred_eq, Finset.mem_union]
  constructor
  · intro hz
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hz' := hz i (Or.inl hi)
      by_cases h2 : i ∈ S₂
      · simp only [q', dite_eq_left hi, dite_eq_left h2, Rat.cast_min] at hz'
        exact hz'.trans (min_le_left _ _)
      · simp only [q', dite_eq_left hi, dite_eq_right h2] at hz'
        exact hz'
    · have hz' := hz i (Or.inr hi)
      by_cases h1 : i ∈ S₁
      · simp only [q', dite_eq_left h1, dite_eq_left hi, Rat.cast_min] at hz'
        exact hz'.trans (min_le_right _ _)
      · simp only [q', dite_eq_right h1, dite_eq_left hi] at hz'
        exact hz'
  · rintro ⟨h1, h2⟩ i (hi1 | hi2)
    · by_cases hi2 : i ∈ S₂
      · simp only [q', dite_eq_left hi1, dite_eq_left hi2, Rat.cast_min]
        exact le_min (h1 i hi1) (h2 i hi2)
      · simp only [q', dite_eq_left hi1, dite_eq_right hi2]
        exact h1 i hi1
    · by_cases hi1 : i ∈ S₁
      · simp only [q', dite_eq_left hi1, dite_eq_left hi2, Rat.cast_min]
        exact le_min (h1 i hi1) (h2 i hi2)
      · simp only [q', dite_eq_right hi1, dite_eq_left hi2]
        exact h2 i hi2

private lemma measurableSpace_pi_eq_generateFrom_cylSet :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)) =
      MeasurableSpace.generateFrom (Set.range cylSet) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine iSup_le fun i ↦ ?_
    rw [MeasurableSpace.comap_eq_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨s, hs, rfl⟩
    have hs_gen :
        MeasurableSet[MeasurableSpace.generateFrom (⋃ a : ℚ, {Iic (a : ℝ)})] s := by
      rwa [← Real.borel_eq_generateFrom_Iic_rat, ← BorelSpace.measurable_eq]
    have hcomp :
        @Measurable (ℕ → ℝ) ℝ (MeasurableSpace.generateFrom (Set.range cylSet))
          (MeasurableSpace.generateFrom (⋃ a : ℚ, {Iic (a : ℝ)}))
          (fun z : ℕ → ℝ ↦ z i) := by
      refine @measurable_generateFrom _ _ (MeasurableSpace.generateFrom (Set.range cylSet)) _ _ ?_
      simp only [mem_iUnion, mem_singleton_iff]
      rintro _ ⟨a, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨⟨{i}, fun _ ↦ a⟩, ?_⟩
      ext z
      simp [cylSet]
    exact hcomp hs_gen
  · rintro _ ⟨p, rfl⟩
    exact measurableSet_cylSet p

private lemma measurable_testStat (n : ℕ) :
    Measurable (fun z : ℕ → ℝ ↦ testStat z n) := by
  have hmean : Measurable (fun z : ℕ → ℝ ↦ sampleMean z n) := by
    simp_rw [sampleMean_apply]
    exact (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).div_const _
  have hvar : Measurable (fun z : ℕ → ℝ ↦ besselSampleVar z n) := by
    simp_rw [besselSampleVar_apply]
    exact (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).sub hmean).pow_const 2).div_const _
  simp_rw [testStat_apply]
  exact hmean.div (Real.continuous_sqrt.measurable.comp (hvar.div_const _))

/-! ### Conditional Law and Conditional I.I.D. Engine -/

section ConditionalLawAndIID

variable {Ω 𝓧 β : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [m𝓧 : MeasurableSpace 𝓧] [mβ : MeasurableSpace β]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧} {B : Ω → β} {μhat : 𝓧 → ℝ} {g : β → 𝓧 → ℝ}

/-- `P`-almost everywhere, the pushforward law of `(Z_i)_{i ∈ ℕ}` under the regular conditional
probability kernel `condExpKernel P (mβ.comap B) ω₀` equals the frozen law of `(Z_frozen (B ω₀) i)`
under `P`, for arbitrary measurable spaces `(𝓧, m𝓧)` and `(β, mβ)`. -/
theorem ae_condExpKernel_map_eq_frozen
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hB : Measurable B)
    (hμ : Measurable μhat) (hg : Measurable (Function.uncurry g))
    (hTB_indep : IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P) :
    ∀ᵐ ω₀ ∂P,
      (condExpKernel P (mβ.comap B) ω₀).map
          (fun ω i ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)) =
        P.map (fun ω i ↦ (Y i ω - μhat (X i ω)) * g (B ω₀) (X i ω)) := by
  have hmB : mβ.comap B ≤ mΩ := hB.comap_le
  let T : Ω → (ℕ → ℝ × 𝓧) := fun ω i ↦ (Y i ω, X i ω)
  have hT : Measurable T := Measurable.of_eval fun i ↦ (hY i).prodMk (hX i)
  let Φ : β × (ℕ → ℝ × 𝓧) → (ℕ → ℝ) :=
    fun p i ↦ ((p.2 i).1 - μhat (p.2 i).2) * g p.1 (p.2 i).2
  have hΦ : Measurable Φ := by
    refine Measurable.of_eval fun i ↦ ?_
    have hpi : Measurable (fun p : β × (ℕ → ℝ × 𝓧) ↦ p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact ((measurable_fst.comp hpi).sub (hμ.comp (measurable_snd.comp hpi))).mul
      (hg.comp (measurable_fst.prodMk (measurable_snd.comp hpi)))
  let Z : Ω → (ℕ → ℝ) := fun ω i ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)
  have hZ : Measurable Z := hΦ.comp (hB.prodMk hT)
  let Z_frozen : β → Ω → (ℕ → ℝ) :=
    fun b ω i ↦ (Y i ω - μhat (X i ω)) * g b (X i ω)
  have hZf : ∀ b, Measurable (Z_frozen b) := fun b ↦
    hΦ.comp (measurable_const.prodMk hT)
  let νB : Measure β := P.map B
  let νT : Measure (ℕ → ℝ × 𝓧) := P.map T
  have hνB_prob : IsProbabilityMeasure νB :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  have hνT_prob : IsProbabilityMeasure νT :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hmap_prod : P.map (fun ω ↦ (B ω, T ω)) = νB.prod νT :=
    (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hT.aemeasurable).mp hTB_indep.symm
  have hp_ae :
      ∀ p : Σ S : Finset ℕ, (↥S → ℚ),
        (fun ω₀ ↦ ((condExpKernel P (mβ.comap B) ω₀).map Z).real (cylSet p)) =ᵐ[P]
          (fun ω₀ ↦ (P.map (Z_frozen (B ω₀))).real (cylSet p)) := by
    intro p
    let A : Set (ℕ → ℝ) := cylSet p
    have hA : MeasurableSet A := measurableSet_cylSet p
    let U : Set (β × (ℕ → ℝ × 𝓧)) := Φ ⁻¹' A
    have hU : MeasurableSet U := hΦ hA
    let ψ : β → ℝ := fun b ↦ (νT (Prod.mk b ⁻¹' U)).toReal
    have hψ_meas : Measurable ψ :=
      ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hU)
    have hψ_sm : StronglyMeasurable[mβ.comap B] (ψ ∘ B) :=
      (hψ_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hψ_bdd : ∀ ω, ‖(ψ ∘ B) ω‖ ≤ 1 := fun ω ↦ by
      simp only [Function.comp_apply, Real.norm_eq_abs, ψ]
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (prob_le_one.trans_eq ENNReal.ofReal_one.symm)
    have hψ_int : Integrable (ψ ∘ B) P :=
      Integrable.of_bound (hψ_sm.mono hmB).aestronglyMeasurable 1 (Eventually.of_forall hψ_bdd)
    have hZA : MeasurableSet (Z ⁻¹' A) := hZ hA
    have h_ce_ψ : ψ ∘ B =ᵐ[P] P⟦Z ⁻¹' A | mβ.comap B⟧ := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hmB
        ((integrable_const (1 : ℝ)).indicator hZA) (fun _ _ _ ↦ hψ_int.integrableOn)
        (fun s hs _ ↦ ?_) hψ_sm.aestronglyMeasurable
      rcases hs with ⟨E, hE, rfl⟩
      have h_lhs :
          ∫ ω in B ⁻¹' E, (ψ ∘ B) ω ∂P =
            ((νB.prod νT) ((E ×ˢ univ) ∩ U)).toReal := by
        have hind :
            (B ⁻¹' E).indicator (ψ ∘ B) = (E.indicator ψ) ∘ B := by
          ext ω; by_cases hω : B ω ∈ E <;> simp [hω]
        have h_prod_ind :
            ∀ b, E.indicator ψ b = (νT (Prod.mk b ⁻¹' ((E ×ˢ univ) ∩ U))).toReal := by
          intro b
          by_cases hb : b ∈ E
          · have hpre : Prod.mk b ⁻¹' ((E ×ˢ univ) ∩ U) = Prod.mk b ⁻¹' U := by
              ext t; simp [hb]
            simp [hb, ψ, hpre]
          · have hpre : Prod.mk b ⁻¹' ((E ×ˢ univ) ∩ U) = ∅ := by
              ext t; simp [hb]
            simp [hb, hpre]
        have h_eu_meas : MeasurableSet ((E ×ˢ univ) ∩ U) := (hE.prod .univ).inter hU
        rw [← integral_indicator (hB hE), hind]
        dsimp only [Function.comp_apply]
        rw [← integral_map hB.aemeasurable (hψ_meas.indicator hE).aestronglyMeasurable]
        simp_rw [h_prod_ind]
        rw [integral_toReal (measurable_measure_prodMk_left h_eu_meas).aemeasurable
          (Eventually.of_forall fun _ ↦ measure_lt_top _ _),
          ← Measure.prod_apply h_eu_meas]
      have h_rhs :
          ∫ ω in B ⁻¹' E, (Z ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            ((νB.prod νT) ((E ×ˢ univ) ∩ U)).toReal := by
        have hind_inter :
            (B ⁻¹' E).indicator ((Z ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) =
              (B ⁻¹' E ∩ Z ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; by_cases h1 : B ω ∈ E <;> by_cases h2 : Z ω ∈ A <;> simp [h1, h2]
        have hpre_eq :
            B ⁻¹' E ∩ Z ⁻¹' A = (fun ω ↦ (B ω, T ω)) ⁻¹' ((E ×ˢ univ) ∩ U) := by
          ext ω; simp [U, Z, Φ, T]
        rw [← integral_indicator (hB hE), hind_inter,
          integral_indicator ((hB hE).inter hZA), setIntegral_const, smul_eq_mul, mul_one,
          Measure.real_def, hpre_eq,
          ← Measure.map_apply (hB.prodMk hT) ((hE.prod .univ).inter hU), hmap_prod]
      exact h_lhs.trans h_rhs.symm
    have h_ker_ce := condExpKernel_ae_eq_condExp (μ := P) hmB hZA
    filter_upwards [h_ker_ce, h_ce_ψ] with ω₀ hω₁ hω₂
    have h_lhs :
        ((condExpKernel P (mβ.comap B) ω₀).map Z).real A =
          (condExpKernel P (mβ.comap B) ω₀).real (Z ⁻¹' A) := by
      simp only [Measure.real_def, Measure.map_apply hZ hA]
    have h_rhs : (P.map (Z_frozen (B ω₀))).real A = ψ (B ω₀) := by
      have hpre : Z_frozen (B ω₀) ⁻¹' A = T ⁻¹' (Prod.mk (B ω₀) ⁻¹' U) := by
        ext ω; rfl
      rw [Measure.real_def, Measure.map_apply (hZf (B ω₀)) hA, hpre,
        ← Measure.map_apply hT (measurable_prodMk_left hU)]
    rw [h_lhs, h_rhs]
    exact hω₁.trans hω₂.symm
  filter_upwards [ae_all_iff.mpr hp_ae] with ω₀ hω₀
  refine ext_of_generate_finite (Set.range cylSet)
    measurableSpace_pi_eq_generateFrom_cylSet isPiSystem_range_cylSet ?_ ?_
  · rintro _ ⟨p, rfl⟩
    have h_real := hω₀ p
    have h_lt1 : ((condExpKernel P (mβ.comap B) ω₀).map Z) (cylSet p) ≠ ⊤ := measure_ne_top _ _
    have h_lt2 : (P.map (Z_frozen (B ω₀))) (cylSet p) ≠ ⊤ := measure_ne_top _ _
    simpa only [Measure.real_def, ENNReal.toReal_eq_toReal_iff' h_lt1 h_lt2] using h_real
  · have h_m1 : IsProbabilityMeasure ((condExpKernel P (mβ.comap B) ω₀).map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
    have h_m2 : IsProbabilityMeasure (P.map (Z_frozen (B ω₀))) :=
      (Measure.isProbabilityMeasure_map_iff (hZf (B ω₀)).aemeasurable).mpr inferInstance
    simp

/-- Conditional independence (`iCondIndepFun`) and `P`-a.e. fiberwise i.i.d. structure of the
weighted residuals `Z i ω = (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)` given `B` (`Proposition 3.1`
/ `Section 3.4` independence structure). -/
theorem conditionally_iid_given_boosting
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hB : Measurable B)
    (hμ : Measurable μhat) (hg : Measurable (Function.uncurry g))
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep : IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P) :
    iCondIndepFun (mβ.comap B) hB.comap_le
        (fun i ω ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)) P ∧
      (∀ᵐ ω₀ ∂P,
        iIndepFun (fun i ω ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω))
          (condExpKernel P (mβ.comap B) ω₀) ∧
        ∀ i : ℕ, IdentDistrib
          (fun ω ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω))
          (fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω))
          (condExpKernel P (mβ.comap B) ω₀) (condExpKernel P (mβ.comap B) ω₀)) := by
  have hmB : mβ.comap B ≤ mΩ := hB.comap_le
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    ((hY i).sub (hμ.comp (hX i))).mul (hg.comp (hB.prodMk (hX i)))
  let Z_vec : Ω → (ℕ → ℝ) := fun ω i ↦ Z i ω
  have hZ_vec : Measurable Z_vec := Measurable.of_eval hZ_meas
  let φ : β → ℝ × 𝓧 → ℝ := fun b p ↦ (p.1 - μhat p.2) * g b p.2
  have hφ : ∀ b, Measurable (φ b) := fun b ↦
    (measurable_fst.sub (hμ.comp measurable_snd)).mul
      (hg.comp (measurable_const.prodMk measurable_snd))
  let Z_frozen : β → ℕ → Ω → ℝ :=
    fun b i ω ↦ (Y i ω - μhat (X i ω)) * g b (X i ω)
  have hZf_meas : ∀ b i, Measurable (Z_frozen b i) := fun b i ↦
    (hφ b).comp ((hY i).prodMk (hX i))
  have hZf_vec : ∀ b, Measurable (fun ω i ↦ Z_frozen b i ω) := fun b ↦
    Measurable.of_eval (hZf_meas b)
  have hZf_indep : ∀ b, iIndepFun (Z_frozen b) P := fun b ↦
    hindep_T.comp (fun _ ↦ φ b) (fun _ ↦ hφ b)
  have hZf_ident : ∀ b i, IdentDistrib (Z_frozen b i) (Z_frozen b 0) P P :=
    fun b i ↦ (hident_T i).comp (hφ b)
  have hae_map := ae_condExpKernel_map_eq_frozen hY hX hB hμ hg hTB_indep
  have hae_fiber :
      ∀ᵐ ω₀ ∂P,
        iIndepFun Z (condExpKernel P (mβ.comap B) ω₀) ∧
        ∀ i : ℕ, IdentDistrib (Z i) (Z 0)
          (condExpKernel P (mβ.comap B) ω₀) (condExpKernel P (mβ.comap B) ω₀) := by
    filter_upwards [hae_map] with ω₀ hω₀
    let κ₀ := condExpKernel P (mβ.comap B) ω₀
    let b := B ω₀
    have h_ind : iIndepFun Z κ₀ := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      let Pset : Set (ℕ → ℝ) := ⋂ i ∈ S, (fun z : ℕ → ℝ ↦ z i) ⁻¹' sets i
      have hPset : MeasurableSet Pset :=
        Finset.measurableSet_biInter S fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
      have h_lhs_eq : ⋂ i ∈ S, Z i ⁻¹' sets i = Z_vec ⁻¹' Pset := by
        ext ω; simp [Z_vec, Pset]
      have h_lhs_f : ⋂ i ∈ S, Z_frozen b i ⁻¹' sets i = (fun ω j ↦ Z_frozen b j ω) ⁻¹' Pset := by
        ext ω; simp [Pset]
      have h_lhs :
          κ₀ (⋂ i ∈ S, Z i ⁻¹' sets i) = P (⋂ i ∈ S, Z_frozen b i ⁻¹' sets i) := by
        rw [h_lhs_eq, ← Measure.map_apply hZ_vec hPset, hω₀,
          Measure.map_apply (hZf_vec b) hPset, ← h_lhs_f]
      have h_rhs (i : ℕ) (hi : i ∈ S) : κ₀ (Z i ⁻¹' sets i) = P (Z_frozen b i ⁻¹' sets i) := by
        have hev : MeasurableSet ((fun z : ℕ → ℝ ↦ z i) ⁻¹' sets i) :=
          (measurable_pi_apply i) (hsets i hi)
        have hpre1 : Z i ⁻¹' sets i = Z_vec ⁻¹' ((fun z : ℕ → ℝ ↦ z i) ⁻¹' sets i) := by
          ext ω; rfl
        have hpre2 :
            Z_frozen b i ⁻¹' sets i =
              (fun ω j ↦ Z_frozen b j ω) ⁻¹' ((fun z : ℕ → ℝ ↦ z i) ⁻¹' sets i) := by
          ext ω; rfl
        rw [hpre1, ← Measure.map_apply hZ_vec hev, hω₀, Measure.map_apply (hZf_vec b) hev, ← hpre2]
      rw [h_lhs, (hZf_indep b).measure_inter_preimage_eq_mul S hsets]
      exact Finset.prod_congr rfl fun i hi ↦ (h_rhs i hi).symm
    have h_id : ∀ i : ℕ, IdentDistrib (Z i) (Z 0) κ₀ κ₀ := by
      intro i
      refine ⟨(hZ_meas i).aemeasurable, (hZ_meas 0).aemeasurable, ?_⟩
      have hmap_i : κ₀.map (Z i) = P.map (Z_frozen b i) := by
        calc
          κ₀.map (Z i) = (κ₀.map Z_vec).map (Function.eval i) :=
            (Measure.map_map (measurable_pi_apply i) hZ_vec).symm
          _ = (P.map (fun ω j ↦ Z_frozen b j ω)).map (Function.eval i) := by rw [hω₀]
          _ = P.map (Z_frozen b i) := Measure.map_map (measurable_pi_apply i) (hZf_vec b)
      have hmap_0 : κ₀.map (Z 0) = P.map (Z_frozen b 0) := by
        calc
          κ₀.map (Z 0) = (κ₀.map Z_vec).map (Function.eval 0) :=
            (Measure.map_map (measurable_pi_apply 0) hZ_vec).symm
          _ = (P.map (fun ω j ↦ Z_frozen b j ω)).map (Function.eval 0) := by rw [hω₀]
          _ = P.map (Z_frozen b 0) := Measure.map_map (measurable_pi_apply 0) (hZf_vec b)
      rw [hmap_i, hmap_0, (hZf_ident b i).map_eq]
    exact ⟨h_ind, h_id⟩
  refine ⟨?_, hae_fiber⟩
  rw [iCondIndepFun_iff_condExp_inter_preimage_eq_mul _ _ hZ_meas]
  intro S sets hsets
  have h_inter_meas : MeasurableSet (⋂ i ∈ S, Z i ⁻¹' sets i) :=
    Finset.measurableSet_biInter S fun i hi ↦ (hZ_meas i) (hsets i hi)
  have h_ce_inter := condExpKernel_ae_eq_condExp (μ := P) hmB h_inter_meas
  have h_ce_single :
      ∀ᵐ ω₀ ∂P, ∀ i ∈ S,
        (condExpKernel P (mβ.comap B) ω₀).real (Z i ⁻¹' sets i) =
          (P⟦Z i ⁻¹' sets i | mβ.comap B⟧) ω₀ := by
    rw [eventually_all_finset]
    intro i hi
    exact condExpKernel_ae_eq_condExp (μ := P) hmB ((hZ_meas i) (hsets i hi))
  filter_upwards [hae_fiber, h_ce_inter, h_ce_single] with ω₀ ⟨h_ind, _⟩ h_inter h_single
  have h_meas_eq :
      (condExpKernel P (mβ.comap B) ω₀) (⋂ i ∈ S, Z i ⁻¹' sets i) =
        ∏ i ∈ S, (condExpKernel P (mβ.comap B) ω₀) (Z i ⁻¹' sets i) :=
    h_ind.measure_inter_preimage_eq_mul S hsets
  have h_real_eq :
      (condExpKernel P (mβ.comap B) ω₀).real (⋂ i ∈ S, Z i ⁻¹' sets i) =
        ∏ i ∈ S, (condExpKernel P (mβ.comap B) ω₀).real (Z i ⁻¹' sets i) := by
    simp only [Measure.real_def, h_meas_eq, ENNReal.toReal_prod]
  rw [← h_inter, h_real_eq, Finset.prod_apply]
  exact Finset.prod_congr rfl fun i hi ↦ h_single i hi

end ConditionalLawAndIID

/-! ### Conditional Variance and Conditional Studentized CLT -/

section ConditionalVarianceAndCLT

variable {Ω Ω' 𝓧 β : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [mΩ' : MeasurableSpace Ω'] [m𝓧 : MeasurableSpace 𝓧] [mβ : MeasurableSpace β]
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧} {B : Ω → β} {μhat : 𝓧 → ℝ} {g : β → 𝓧 → ℝ}
  {W : Ω' → ℝ}

/-- `P`-almost everywhere, the conditional variance (`Var` and `eVar`) of
`Z 0 ω = (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω)` under `condExpKernel P (mβ.comap B) ω₀`
equals the frozen variance under `P` at `B ω₀`. -/
theorem ae_condExpKernel_variance_eq_frozen
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hB : Measurable B)
    (hμ : Measurable μhat) (hg : Measurable (Function.uncurry g))
    (hTB_indep : IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P) :
    ∀ᵐ ω₀ ∂P,
      Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω); condExpKernel P (mβ.comap B) ω₀] =
        Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω₀) (X 0 ω); P] ∧
      eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω); condExpKernel P (mβ.comap B) ω₀] =
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω₀) (X 0 ω); P] := by
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)
  have hZ0 : Measurable (Z 0) :=
    ((hY 0).sub (hμ.comp (hX 0))).mul (hg.comp (hB.prodMk (hX 0)))
  have hZ_vec : Measurable (fun ω i ↦ Z i ω) :=
    Measurable.of_eval fun i ↦
      ((hY i).sub (hμ.comp (hX i))).mul (hg.comp (hB.prodMk (hX i)))
  filter_upwards [ae_condExpKernel_map_eq_frozen hY hX hB hμ hg hTB_indep] with ω₀ hω₀
  let Zf0 : Ω → ℝ := fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω₀) (X 0 ω)
  have hZf0 : Measurable Zf0 :=
    ((hY 0).sub (hμ.comp (hX 0))).mul (hg.comp (measurable_const.prodMk (hX 0)))
  have hZf_vec : Measurable (fun ω i ↦ (Y i ω - μhat (X i ω)) * g (B ω₀) (X i ω)) :=
    Measurable.of_eval fun i ↦
      ((hY i).sub (hμ.comp (hX i))).mul (hg.comp (measurable_const.prodMk (hX i)))
  have hmap0 : (condExpKernel P (mβ.comap B) ω₀).map (Z 0) = P.map Zf0 := by
    calc
      (condExpKernel P (mβ.comap B) ω₀).map (Z 0)
          = ((condExpKernel P (mβ.comap B) ω₀).map (fun ω i ↦ Z i ω)).map (Function.eval 0) :=
            (Measure.map_map (measurable_pi_apply 0) hZ_vec).symm
      _ = (P.map (fun ω i ↦ (Y i ω - μhat (X i ω)) * g (B ω₀) (X i ω))).map
            (Function.eval 0) := by rw [hω₀]
      _ = P.map Zf0 := Measure.map_map (measurable_pi_apply 0) hZf_vec
  have hid : IdentDistrib (Z 0) Zf0 (condExpKernel P (mβ.comap B) ω₀) P :=
    ⟨hZ0.aemeasurable, hZf0.aemeasurable, hmap0⟩
  exact ⟨hid.variance_eq, hid.evariance_eq⟩

/-- Conditional Studentized CLT under strong calibration (`Appendix A`, Eq. `(A.3)`): for
`P`-a.e. `ω₀`, the test statistic `testStat (fun i ↦ Z i ω) n` converges in distribution under
the regular conditional probability kernel `condExpKernel P (mβ.comap B) ω₀` to
`gaussianReal 0 1`. -/
theorem ae_condExpKernel_tendstoInDistribution_testStat_cal
    (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hB : Measurable B)
    (hg : Measurable (Function.uncurry g)) (hY_int : Integrable (Y 0) P)
    (hcal : IsCalibrated P (X 0) (Y 0) μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep : IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω); condExpKernel P (mβ.comap B) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω); condExpKernel P (mβ.comap B) ω₀] <
          ⊤) :
    ∀ᵐ ω₀ ∂P,
      @TendstoInDistribution _ _ _ _ _ _ _ _ _
        (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)) n)
        atTop W (fun _ ↦ condExpKernel P (mβ.comap B) ω₀)
        (fun _ ↦ inferInstance) P' inferInstance := by
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)
  have hZ_vec : Measurable (fun ω i ↦ Z i ω) :=
    Measurable.of_eval fun i ↦
      ((hY i).sub (hcal.measurable.comp (hX i))).mul (hg.comp (hB.prodMk (hX i)))
  have h_ae_map := ae_condExpKernel_map_eq_frozen hY hX hB hcal.measurable hg hTB_indep
  have h_ae_var := ae_condExpKernel_variance_eq_frozen hY hX hB hcal.measurable hg hTB_indep
  filter_upwards [h_ae_map, h_ae_var, hvar] with ω₀ hω_map ⟨hvar_eq, hevar_eq⟩ ⟨hvar_pos, hevar_lt⟩
  have hgb : Measurable (g (B ω₀)) := hg.comp (measurable_const.prodMk measurable_id)
  have hvar_f : 0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω₀) (X 0 ω); P] :=
    hvar_eq ▸ hvar_pos
  have hevar_f : eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω₀) (X 0 ω); P] < ⊤ :=
    hevar_eq ▸ hevar_lt
  have h_frozen :=
    tendstoInDistribution_testStat_of_isCalibrated hW hY hX hY_int hcal hgb
      hindep_T hident_T hvar_f hevar_f
  let κ₀ := condExpKernel P (mβ.comap B) ω₀
  have hZf_vec : Measurable (fun ω i ↦ (Y i ω - μhat (X i ω)) * g (B ω₀) (X i ω)) :=
    Measurable.of_eval fun i ↦
      ((hY i).sub (hcal.measurable.comp (hX i))).mul (hg.comp (measurable_const.prodMk (hX i)))
  have h_aem : ∀ n : ℕ, AEMeasurable (fun ω ↦ testStat (fun i ↦ Z i ω) n) κ₀ := fun n ↦
    ((measurable_testStat n).comp hZ_vec).aemeasurable
  have h_map_eq : ∀ n : ℕ,
      κ₀.map (fun ω ↦ testStat (fun i ↦ Z i ω) n) =
        P.map (fun ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω₀) (X i ω)) n) := by
    intro n
    calc
      κ₀.map (fun ω ↦ testStat (fun i ↦ Z i ω) n)
          = (κ₀.map (fun ω i ↦ Z i ω)).map (fun z ↦ testStat z n) :=
            (Measure.map_map (measurable_testStat n) hZ_vec).symm
      _ = (P.map (fun ω i ↦ (Y i ω - μhat (X i ω)) * g (B ω₀) (X i ω))).map
            (fun z ↦ testStat z n) := by rw [hω_map]
      _ = P.map (fun ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω₀) (X i ω)) n) :=
            Measure.map_map (measurable_testStat n) hZf_vec
  refine @TendstoInDistribution.mk _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ ↦ inferInstance) _ inferInstance h_aem hW.aemeasurable ?_
  refine Tendsto.congr (fun n ↦ ?_) h_frozen.tendsto
  exact ProbabilityMeasure.toMeasure_injective (h_map_eq n).symm

/-- Conditional Studentized CLT under auto-calibration (`Section 3.4` fiberwise convergence):
for `P`-a.e. `ω₀`, `testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h (B ω) (μhat (X i ω))) n`
converges in distribution under `condExpKernel P (mβ.comap B) ω₀` to `gaussianReal 0 1`. -/
theorem ae_condExpKernel_tendstoInDistribution_testStat_auto_cal
    {h : β → ℝ → ℝ} (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hB : Measurable B)
    (hh : Measurable (Function.uncurry h)) (hY_int : Integrable (Y 0) P)
    (hauto : IsAutoCalibrated P (X 0) (Y 0) μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep : IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω));
          condExpKernel P (mβ.comap B) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω));
          condExpKernel P (mβ.comap B) ω₀] < ⊤) :
    ∀ᵐ ω₀ ∂P,
      @TendstoInDistribution _ _ _ _ _ _ _ _ _
        (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h (B ω) (μhat (X i ω))) n)
        atTop W (fun _ ↦ condExpKernel P (mβ.comap B) ω₀)
        (fun _ ↦ inferInstance) P' inferInstance := by
  let g' : β → 𝓧 → ℝ := fun b x ↦ h b (μhat x)
  have hg' : Measurable (Function.uncurry g') :=
    hh.comp (measurable_fst.prodMk (hauto.measurable.comp measurable_snd))
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (Y i ω - μhat (X i ω)) * g' (B ω) (X i ω)
  have hZ_vec : Measurable (fun ω i ↦ Z i ω) :=
    Measurable.of_eval fun i ↦
      ((hY i).sub (hauto.measurable.comp (hX i))).mul (hg'.comp (hB.prodMk (hX i)))
  have h_ae_map := ae_condExpKernel_map_eq_frozen hY hX hB hauto.measurable hg' hTB_indep
  have h_ae_var := ae_condExpKernel_variance_eq_frozen hY hX hB hauto.measurable hg' hTB_indep
  filter_upwards [h_ae_map, h_ae_var, hvar] with ω₀ hω_map ⟨hvar_eq, hevar_eq⟩ ⟨hvar_pos, hevar_lt⟩
  have hhb : Measurable (h (B ω₀)) := hh.comp (measurable_const.prodMk measurable_id)
  have hvar_f : 0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω₀) (μhat (X 0 ω)); P] :=
    hvar_eq ▸ hvar_pos
  have hevar_f : eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω₀) (μhat (X 0 ω)); P] < ⊤ :=
    hevar_eq ▸ hevar_lt
  have h_frozen :=
    tendstoInDistribution_testStat_of_isAutoCalibrated hW hY hX hY_int hauto hhb
      hindep_T hident_T hvar_f hevar_f
  let κ₀ := condExpKernel P (mβ.comap B) ω₀
  have hZf_vec : Measurable (fun ω i ↦ (Y i ω - μhat (X i ω)) * h (B ω₀) (μhat (X i ω))) :=
    Measurable.of_eval fun i ↦
      ((hY i).sub (hauto.measurable.comp (hX i))).mul (hg'.comp (measurable_const.prodMk (hX i)))
  have h_aem : ∀ n : ℕ, AEMeasurable (fun ω ↦ testStat (fun i ↦ Z i ω) n) κ₀ := fun n ↦
    ((measurable_testStat n).comp hZ_vec).aemeasurable
  have h_map_eq : ∀ n : ℕ,
      κ₀.map (fun ω ↦ testStat (fun i ↦ Z i ω) n) =
        P.map (fun ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h (B ω₀) (μhat (X i ω))) n) := by
    intro n
    calc
      κ₀.map (fun ω ↦ testStat (fun i ↦ Z i ω) n)
          = (κ₀.map (fun ω i ↦ Z i ω)).map (fun z ↦ testStat z n) :=
            (Measure.map_map (measurable_testStat n) hZ_vec).symm
      _ = (P.map (fun ω i ↦ (Y i ω - μhat (X i ω)) * h (B ω₀) (μhat (X i ω)))).map
            (fun z ↦ testStat z n) := by rw [hω_map]
      _ = P.map (fun ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h (B ω₀) (μhat (X i ω))) n) :=
            Measure.map_map (measurable_testStat n) hZf_vec
  refine @TendstoInDistribution.mk _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ ↦ inferInstance) _ inferInstance h_aem hW.aemeasurable ?_
  refine Tendsto.congr (fun n ↦ ?_) h_frozen.tendsto
  exact ProbabilityMeasure.toMeasure_injective (h_map_eq n).symm

end ConditionalVarianceAndCLT

/-! ### Unconditional Weak Convergence and Proposition 3.1 & Section 3.4 -/

section UnconditionalConvergenceAndMainProps

variable {Ω Ω' 𝓧 β : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  [m𝓧 : MeasurableSpace 𝓧] [mβ : MeasurableSpace β]
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧} {B : Ω → β} {μhat : 𝓧 → ℝ} {g : β → 𝓧 → ℝ}
  {W : Ω' → ℝ}

/-- Unconditional weak convergence from `P`-a.e. frozen weak convergence (`Appendix A`,
`Manuscript.tex:1963-1967`): if for `P`-a.e. `ω₀`, the frozen test statistic
`testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω₀) (X i ω)) n` converges in distribution to `W`,
then the unconditional test statistic
`testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)) n`
also converges in distribution to `W`. -/
theorem tendstoInDistribution_of_ae_frozen
    (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hB : Measurable B)
    (hμ : Measurable μhat) (hg : Measurable (Function.uncurry g))
    (hTB_indep : IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P)
    (h_ae :
      ∀ᵐ ω₀ ∂P,
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω₀) (X i ω)) n)
          atTop W (fun _ ↦ P) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)) n)
      atTop W (fun _ ↦ P) P' := by
  let T : Ω → (ℕ → ℝ × 𝓧) := fun ω i ↦ (Y i ω, X i ω)
  have hT : Measurable T := Measurable.of_eval fun i ↦ (hY i).prodMk (hX i)
  let Φ : β × (ℕ → ℝ × 𝓧) → (ℕ → ℝ) :=
    fun p i ↦ ((p.2 i).1 - μhat (p.2 i).2) * g p.1 (p.2 i).2
  have hΦ : Measurable Φ := by
    refine Measurable.of_eval fun i ↦ ?_
    have hpi : Measurable (fun p : β × (ℕ → ℝ × 𝓧) ↦ p.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact ((measurable_fst.comp hpi).sub (hμ.comp (measurable_snd.comp hpi))).mul
      (hg.comp (measurable_fst.prodMk (measurable_snd.comp hpi)))
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)
  have hZ_vec : Measurable (fun ω i ↦ Z i ω) := hΦ.comp (hB.prodMk hT)
  have hT_aem : ∀ n : ℕ, AEMeasurable (fun ω ↦ testStat (fun i ↦ Z i ω) n) P := fun n ↦
    ((measurable_testStat n).comp hZ_vec).aemeasurable
  let νB : Measure β := P.map B
  let νT : Measure (ℕ → ℝ × 𝓧) := P.map T
  have hνB_prob : IsProbabilityMeasure νB :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  have hνT_prob : IsProbabilityMeasure νT :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hmap_prod : P.map (fun ω ↦ (B ω, T ω)) = νB.prod νT :=
    (indepFun_iff_map_prod_eq_prod_map_map hB.aemeasurable hT.aemeasurable).mp hTB_indep.symm
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hT_aem hW.aemeasurable]
  intro f
  let F : ℕ → β × (ℕ → ℝ × 𝓧) → ℝ := fun n p ↦ f (testStat (Φ p) n)
  have hF_sm : ∀ n, StronglyMeasurable (F n) := fun n ↦
    (f.continuous.measurable.comp ((measurable_testStat n).comp hΦ)).stronglyMeasurable
  have hF_int : ∀ n, Integrable (F n) (νB.prod νT) := fun n ↦
    Integrable.of_bound (hF_sm n).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun p ↦ f.norm_coe_le_norm _)
  let G : ℕ → Ω → ℝ := fun n ω₀ ↦
    ∫ ω, f (testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω₀) (X i ω)) n) ∂P
  have h_eq_G : ∀ n, ∫ ω, f (testStat (fun i ↦ Z i ω) n) ∂P = ∫ ω₀, G n ω₀ ∂P := by
    intro n
    let ψ : β → ℝ := fun b ↦ ∫ t, F n (b, t) ∂νT
    have hψ_sm : StronglyMeasurable ψ := (hF_sm n).integral_prod_right'
    have hψ_eq : ∀ b, ψ b =
        ∫ ω, f (testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g b (X i ω)) n) ∂P := by
      intro b
      have hFb_asm : AEStronglyMeasurable (fun t ↦ F n (b, t)) νT :=
        ((hF_sm n).comp_measurable measurable_prodMk_left).aestronglyMeasurable
      exact integral_map hT.aemeasurable hFb_asm
    calc
      ∫ ω, f (testStat (fun i ↦ Z i ω) n) ∂P
          = ∫ ω, F n (B ω, T ω) ∂P := rfl
      _ = ∫ p, F n p ∂(P.map (fun ω ↦ (B ω, T ω))) :=
            (integral_map (hB.prodMk hT).aemeasurable (hF_sm n).aestronglyMeasurable).symm
      _ = ∫ p, F n p ∂(νB.prod νT) := by rw [hmap_prod]
      _ = ∫ b, ψ b ∂νB := integral_prod (F n) (hF_int n)
      _ = ∫ ω₀, ψ (B ω₀) ∂P := integral_map hB.aemeasurable hψ_sm.aestronglyMeasurable
      _ = ∫ ω₀, G n ω₀ ∂P := by
            refine integral_congr_ae (Eventually.of_forall fun ω₀ ↦ hψ_eq (B ω₀))
  have hG_asm : ∀ n, AEStronglyMeasurable (G n) P := by
    intro n
    let ψ : β → ℝ := fun b ↦ ∫ t, F n (b, t) ∂νT
    have hψ_sm : StronglyMeasurable ψ := (hF_sm n).integral_prod_right'
    have hG_eq : G n = ψ ∘ B := by
      ext ω₀
      have hFb_asm : AEStronglyMeasurable (fun t ↦ F n (B ω₀, t)) νT :=
        ((hF_sm n).comp_measurable measurable_prodMk_left).aestronglyMeasurable
      exact (integral_map hT.aemeasurable hFb_asm).symm
    rw [hG_eq]
    exact (hψ_sm.comp_measurable hB).aestronglyMeasurable
  have hG_bound : ∀ n, ∀ᵐ ω₀ ∂P, ‖G n ω₀‖ ≤ ‖f‖ := by
    intro n
    refine Eventually.of_forall fun ω₀ ↦ ?_
    have h_norm_int :
        ∫ ω, ‖f (testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω₀) (X i ω)) n)‖ ∂P ≤
          ∫ _ : Ω, ‖f‖ ∂P := by
      refine integral_mono ?_ (integrable_const ‖f‖) fun ω ↦ f.norm_coe_le_norm _
      have h_asm :
          AEStronglyMeasurable
            (fun ω ↦ f (testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω₀) (X i ω)) n)) P :=
        ((f.continuous.measurable.comp ((measurable_testStat n).comp
          (hΦ.comp (measurable_const.prodMk hT)))).stronglyMeasurable).aestronglyMeasurable
      exact (Integrable.of_bound h_asm ‖f‖ (Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _)).norm
    have h_const : ∫ _ : Ω, ‖f‖ ∂P = ‖f‖ := by simp
    exact (norm_integral_le_integral_norm _).trans (h_norm_int.trans_eq h_const)
  have hG_lim : ∀ᵐ ω₀ ∂P, Tendsto (fun n ↦ G n ω₀) atTop (𝓝 (∫ ω, f (W ω) ∂P')) := by
    filter_upwards [h_ae] with ω₀ hω₀
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hω₀.forall_aemeasurable hW.aemeasurable).mp hω₀ f
  have h_dom := tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) hG_asm
    (integrable_const ‖f‖) hG_bound hG_lim
  simp only [integral_const, probReal_univ, one_smul] at h_dom
  exact h_dom.congr fun n ↦ (h_eq_G n).symm

/-- **Strong-Calibration CLT** (`\label{prop theory cal}`, `Manuscript.tex:594-611`):
Given i.i.d. test observations `(Y_i, X_i)` independent of a boosting variable `B`, measurable
`μhat` and `g : β → 𝓧 → ℝ`, under strong calibration of `μhat` and `0 < Var(Z_0 | B) < ∞`
`P`-a.s., the residuals `Z_i = (Y_i - μhat(X_i)) * g(B)(X_i)` are:
1. conditionally independent given `B` (`iCondIndepFun`);
2. `P`-a.e. i.i.d. under the regular conditional distribution `condExpKernel P (mβ.comap B) ω₀`;
3. `P`-a.e. conditionally asymptotically standard normal under `condExpKernel P (mβ.comap B) ω₀`;
4. unconditionally asymptotically standard normal under `P`. -/
theorem prop_theory_cal [StandardBorelSpace Ω]
    (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hB : Measurable B)
    (hg : Measurable (Function.uncurry g)) (hY_int : Integrable (Y 0) P)
    (hcal : IsCalibrated P (X 0) (Y 0) μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep : IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω); condExpKernel P (mβ.comap B) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω); condExpKernel P (mβ.comap B) ω₀] <
          ⊤) :
    iCondIndepFun (mβ.comap B) hB.comap_le
        (fun i ω ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)) P ∧
      (∀ᵐ ω₀ ∂P,
        iIndepFun (fun i ω ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω))
          (condExpKernel P (mβ.comap B) ω₀) ∧
        ∀ i : ℕ, IdentDistrib
          (fun ω ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω))
          (fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω))
          (condExpKernel P (mβ.comap B) ω₀) (condExpKernel P (mβ.comap B) ω₀)) ∧
      (∀ᵐ ω₀ ∂P,
        @TendstoInDistribution _ _ _ _ _ _ _ _ _
          (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)) n)
          atTop W (fun _ ↦ condExpKernel P (mβ.comap B) ω₀)
          (fun _ ↦ inferInstance) P' inferInstance) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)) n)
        atTop W (fun _ ↦ P) P' := by
  have h_ciid :=
    conditionally_iid_given_boosting hY hX hB hcal.measurable hg hindep_T hident_T hTB_indep
  have h_cond :=
    ae_condExpKernel_tendstoInDistribution_testStat_cal hW hY hX hB hg hY_int hcal
      hindep_T hident_T hTB_indep hvar
  have h_ae_var := ae_condExpKernel_variance_eq_frozen hY hX hB hcal.measurable hg hTB_indep
  have h_ae_frozen :
      ∀ᵐ ω₀ ∂P,
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω₀) (X i ω)) n)
          atTop W (fun _ ↦ P) P' := by
    filter_upwards [h_ae_var, hvar] with ω₀ ⟨hvar_eq, hevar_eq⟩ ⟨hvar_pos, hevar_lt⟩
    have hgb : Measurable (g (B ω₀)) := hg.comp (measurable_const.prodMk measurable_id)
    exact tendstoInDistribution_testStat_of_isCalibrated hW hY hX hY_int hcal hgb
      hindep_T hident_T (hvar_eq ▸ hvar_pos) (hevar_eq ▸ hevar_lt)
  have h_uncond :=
    tendstoInDistribution_of_ae_frozen hW hY hX hB hcal.measurable hg hTB_indep h_ae_frozen
  exact ⟨h_ciid.1, h_ciid.2, h_cond, h_uncond⟩

/-- **Section 3.4 Auto-Calibration CLT** (`\label{convergence auto cal}`, `Manuscript.tex:671-681`):
Given i.i.d. test observations `(Y_i, X_i)` independent of a boosting variable `B`, measurable
`μhat` and `h : β → ℝ → ℝ`, under auto-calibration of `μhat` and `0 < Var(Z_0 | B) < ∞` `P`-a.s.,
the residuals `Z_i = (Y_i - μhat(X_i)) * h(B)(μhat(X_i))` satisfy all four conclusions
(conditional independence, `P`-a.e. fiberwise i.i.d., `P`-a.e. conditional Studentized CLT, and
unconditional Studentized CLT). -/
theorem prop_theory_auto_cal [StandardBorelSpace Ω] {h : β → ℝ → ℝ}
    (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hB : Measurable B)
    (hh : Measurable (Function.uncurry h)) (hY_int : Integrable (Y 0) P)
    (hauto : IsAutoCalibrated P (X 0) (Y 0) μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep : IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω));
          condExpKernel P (mβ.comap B) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω));
          condExpKernel P (mβ.comap B) ω₀] < ⊤) :
    iCondIndepFun (mβ.comap B) hB.comap_le
        (fun i ω ↦ (Y i ω - μhat (X i ω)) * h (B ω) (μhat (X i ω))) P ∧
      (∀ᵐ ω₀ ∂P,
        iIndepFun (fun i ω ↦ (Y i ω - μhat (X i ω)) * h (B ω) (μhat (X i ω)))
          (condExpKernel P (mβ.comap B) ω₀) ∧
        ∀ i : ℕ, IdentDistrib
          (fun ω ↦ (Y i ω - μhat (X i ω)) * h (B ω) (μhat (X i ω)))
          (fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω)))
          (condExpKernel P (mβ.comap B) ω₀) (condExpKernel P (mβ.comap B) ω₀)) ∧
      (∀ᵐ ω₀ ∂P,
        @TendstoInDistribution _ _ _ _ _ _ _ _ _
          (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h (B ω) (μhat (X i ω))) n)
          atTop W (fun _ ↦ condExpKernel P (mβ.comap B) ω₀)
          (fun _ ↦ inferInstance) P' inferInstance) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h (B ω) (μhat (X i ω))) n)
        atTop W (fun _ ↦ P) P' := by
  let g' : β → 𝓧 → ℝ := fun b x ↦ h b (μhat x)
  have hg' : Measurable (Function.uncurry g') :=
    hh.comp (measurable_fst.prodMk (hauto.measurable.comp measurable_snd))
  have h_ciid :=
    conditionally_iid_given_boosting hY hX hB hauto.measurable hg' hindep_T hident_T hTB_indep
  have h_cond :=
    ae_condExpKernel_tendstoInDistribution_testStat_auto_cal hW hY hX hB hh hY_int hauto
      hindep_T hident_T hTB_indep hvar
  have h_ae_var := ae_condExpKernel_variance_eq_frozen hY hX hB hauto.measurable hg' hTB_indep
  have h_ae_frozen :
      ∀ᵐ ω₀ ∂P,
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h (B ω₀) (μhat (X i ω))) n)
          atTop W (fun _ ↦ P) P' := by
    filter_upwards [h_ae_var, hvar] with ω₀ ⟨hvar_eq, hevar_eq⟩ ⟨hvar_pos, hevar_lt⟩
    have hhb : Measurable (h (B ω₀)) := hh.comp (measurable_const.prodMk measurable_id)
    exact tendstoInDistribution_testStat_of_isAutoCalibrated hW hY hX hY_int hauto hhb
      hindep_T hident_T (hvar_eq ▸ hvar_pos) (hevar_eq ▸ hevar_lt)
  have h_uncond :=
    tendstoInDistribution_of_ae_frozen hW hY hX hB hauto.measurable hg' hTB_indep h_ae_frozen
  exact ⟨h_ciid.1, h_ciid.2, h_cond, h_uncond⟩

end UnconditionalConvergenceAndMainProps

/-! ### Reference-Copy, Finite-Boosting-Tuple, and Sub-`σ`-Algebra Specializations -/

section Specializations

variable {Ω Ω' 𝓧 β : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [mΩ' : MeasurableSpace Ω'] [m𝓧 : MeasurableSpace 𝓧] [mβ : MeasurableSpace β]
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧} {B : Ω → β} {μhat : 𝓧 → ℝ} {g : β → 𝓧 → ℝ}
  {W : Ω' → ℝ}

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
private lemma integrable_fst_of_map_eq_prob {Ω_ref : Type*} [MeasurableSpace Ω_ref]
    {P_ref : Measure Ω_ref} {Y_ref : Ω_ref → ℝ} {X_ref : Ω_ref → 𝓧}
    (hX_ref : Measurable X_ref) (hY_ref_int : Integrable Y_ref P_ref)
    (hX0 : Measurable (X 0)) (hY0 : Measurable (Y 0))
    (hmap : P_ref.map (fun ω ↦ (Y_ref ω, X_ref ω)) = P.map (fun ω ↦ (Y 0 ω, X 0 ω))) :
    Integrable (Y 0) P := by
  have hΦ_ref : AEMeasurable (fun ω ↦ (Y_ref ω, X_ref ω)) P_ref :=
    hY_ref_int.aemeasurable.prodMk hX_ref.aemeasurable
  have hΦ_0 : Measurable (fun ω ↦ (Y 0 ω, X 0 ω)) := hY0.prodMk hX0
  have hmapY : P_ref.map Y_ref = P.map (Y 0) := by
    calc
      P_ref.map Y_ref = P_ref.map (Prod.fst ∘ fun ω ↦ (Y_ref ω, X_ref ω)) := rfl
      _ = (P_ref.map (fun ω ↦ (Y_ref ω, X_ref ω))).map Prod.fst :=
            (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hΦ_ref).symm
      _ = (P.map (fun ω ↦ (Y 0 ω, X 0 ω))).map Prod.fst := by rw [hmap]
      _ = P.map (Y 0) := Measure.map_map measurable_fst hΦ_0
  have hid : Integrable id (P_ref.map Y_ref) :=
    (integrable_map_measure aestronglyMeasurable_id hY_ref_int.aemeasurable).mpr hY_ref_int
  rw [hmapY] at hid
  exact (integrable_map_measure aestronglyMeasurable_id hY0.aemeasurable).mp hid

/-- Reference-pair law-invariant specialization of `prop_theory_cal` when `(Y_ref, X_ref)` lives on
an auxiliary space `(Ω_ref, P_ref)` with equal pushforward law to `(Y 0, X 0)` under `P`. -/
theorem prop_theory_cal_of_refPair {Ω_ref : Type*} [MeasurableSpace Ω_ref]
    {P_ref : Measure Ω_ref} [IsFiniteMeasure P_ref]
    {Y_ref : Ω_ref → ℝ} {X_ref : Ω_ref → 𝓧}
    (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hB : Measurable B)
    (hg : Measurable (Function.uncurry g))
    (hX_ref : Measurable X_ref) (hY_ref_int : Integrable Y_ref P_ref)
    (hmap : P_ref.map (fun ω ↦ (Y_ref ω, X_ref ω)) = P.map (fun ω ↦ (Y 0 ω, X 0 ω)))
    (hcal : IsCalibrated P_ref X_ref Y_ref μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep : IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω); condExpKernel P (mβ.comap B) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω); condExpKernel P (mβ.comap B) ω₀] <
          ⊤) :
    iCondIndepFun (mβ.comap B) hB.comap_le
        (fun i ω ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)) P ∧
      (∀ᵐ ω₀ ∂P,
        iIndepFun (fun i ω ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω))
          (condExpKernel P (mβ.comap B) ω₀) ∧
        ∀ i : ℕ, IdentDistrib
          (fun ω ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω))
          (fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g (B ω) (X 0 ω))
          (condExpKernel P (mβ.comap B) ω₀) (condExpKernel P (mβ.comap B) ω₀)) ∧
      (∀ᵐ ω₀ ∂P,
        @TendstoInDistribution _ _ _ _ _ _ _ _ _
          (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)) n)
          atTop W (fun _ ↦ condExpKernel P (mβ.comap B) ω₀)
          (fun _ ↦ inferInstance) P' inferInstance) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g (B ω) (X i ω)) n)
        atTop W (fun _ ↦ P) P' := by
  have hY0_int : Integrable (Y 0) P :=
    integrable_fst_of_map_eq_prob hX_ref hY_ref_int (hX 0) (hY 0) hmap
  have hcal0 : IsCalibrated P (X 0) (Y 0) μhat :=
    (isCalibrated_iff_of_map_eq hX_ref (hX 0) hY_ref_int (hY 0).aemeasurable hmap).mp hcal
  exact prop_theory_cal hW hY hX hB hg hY0_int hcal0 hindep_T hident_T hTB_indep hvar

/-- Reference-pair law-invariant specialization of `prop_theory_auto_cal` when `(Y_ref, X_ref)`
lives on an auxiliary space `(Ω_ref, P_ref)` with equal pushforward law to `(Y 0, X 0)` under `P`.
-/
theorem prop_theory_auto_cal_of_refPair {Ω_ref : Type*} [MeasurableSpace Ω_ref]
    {P_ref : Measure Ω_ref} [IsFiniteMeasure P_ref]
    {Y_ref : Ω_ref → ℝ} {X_ref : Ω_ref → 𝓧} {h : β → ℝ → ℝ}
    (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i)) (hB : Measurable B)
    (hh : Measurable (Function.uncurry h))
    (hX_ref : Measurable X_ref) (hY_ref : Measurable Y_ref) (hY_ref_int : Integrable Y_ref P_ref)
    (hmap : P_ref.map (fun ω ↦ (Y_ref ω, X_ref ω)) = P.map (fun ω ↦ (Y 0 ω, X 0 ω)))
    (hauto : IsAutoCalibrated P_ref X_ref Y_ref μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep : IndepFun (fun ω i ↦ (Y i ω, X i ω)) B P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω));
          condExpKernel P (mβ.comap B) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω));
          condExpKernel P (mβ.comap B) ω₀] < ⊤) :
    iCondIndepFun (mβ.comap B) hB.comap_le
        (fun i ω ↦ (Y i ω - μhat (X i ω)) * h (B ω) (μhat (X i ω))) P ∧
      (∀ᵐ ω₀ ∂P,
        iIndepFun (fun i ω ↦ (Y i ω - μhat (X i ω)) * h (B ω) (μhat (X i ω)))
          (condExpKernel P (mβ.comap B) ω₀) ∧
        ∀ i : ℕ, IdentDistrib
          (fun ω ↦ (Y i ω - μhat (X i ω)) * h (B ω) (μhat (X i ω)))
          (fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h (B ω) (μhat (X 0 ω)))
          (condExpKernel P (mβ.comap B) ω₀) (condExpKernel P (mβ.comap B) ω₀)) ∧
      (∀ᵐ ω₀ ∂P,
        @TendstoInDistribution _ _ _ _ _ _ _ _ _
          (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h (B ω) (μhat (X i ω))) n)
          atTop W (fun _ ↦ condExpKernel P (mβ.comap B) ω₀)
          (fun _ ↦ inferInstance) P' inferInstance) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h (B ω) (μhat (X i ω))) n)
        atTop W (fun _ ↦ P) P' := by
  have hY0_int : Integrable (Y 0) P :=
    integrable_fst_of_map_eq_prob hX_ref hY_ref_int (hX 0) (hY 0) hmap
  have hauto0 : IsAutoCalibrated P (X 0) (Y 0) μhat :=
    (isAutoCalibrated_iff_of_map_eq hX_ref (hX 0) hY_ref (hY 0) hmap).mp hauto
  exact prop_theory_auto_cal hW hY hX hB hh hY0_int hauto0 hindep_T hident_T hTB_indep hvar

/-- Finite-boosting-sample specialization of `prop_theory_cal` (`Manuscript.tex:594`) where the
conditioning variable is the finite tuple `B ω = fun j : Fin m ↦ (Y_B j ω, X_B j ω)`. -/
theorem prop_theory_cal_of_boostingSample {m : ℕ}
    {Y_B : Fin m → Ω → ℝ} {X_B : Fin m → Ω → 𝓧} {g_B : (Fin m → ℝ × 𝓧) → 𝓧 → ℝ}
    (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hYB : ∀ j, Measurable (Y_B j)) (hXB : ∀ j, Measurable (X_B j))
    (hg_B : Measurable (Function.uncurry g_B)) (hY_int : Integrable (Y 0) P)
    (hcal : IsCalibrated P (X 0) (Y 0) μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep :
      IndepFun (fun ω i ↦ (Y i ω, X i ω)) (fun ω (j : Fin m) ↦ (Y_B j ω, X_B j ω)) P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) *
            g_B (fun j ↦ (Y_B j ω, X_B j ω)) (X 0 ω);
          condExpKernel P
            (MeasurableSpace.comap (fun ω (j : Fin m) ↦ (Y_B j ω, X_B j ω)) inferInstance) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) *
            g_B (fun j ↦ (Y_B j ω, X_B j ω)) (X 0 ω);
          condExpKernel P
            (MeasurableSpace.comap (fun ω (j : Fin m) ↦ (Y_B j ω, X_B j ω)) inferInstance) ω₀] <
          ⊤) :
    let B' : Ω → (Fin m → ℝ × 𝓧) := fun ω j ↦ (Y_B j ω, X_B j ω)
    iCondIndepFun (MeasurableSpace.comap B' inferInstance)
        (Measurable.of_eval fun j ↦ (hYB j).prodMk (hXB j)).comap_le
        (fun i ω ↦ (Y i ω - μhat (X i ω)) * g_B (B' ω) (X i ω)) P ∧
      (∀ᵐ ω₀ ∂P,
        iIndepFun (fun i ω ↦ (Y i ω - μhat (X i ω)) * g_B (B' ω) (X i ω))
          (condExpKernel P (MeasurableSpace.comap B' inferInstance) ω₀) ∧
        ∀ i : ℕ, IdentDistrib
          (fun ω ↦ (Y i ω - μhat (X i ω)) * g_B (B' ω) (X i ω))
          (fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g_B (B' ω) (X 0 ω))
          (condExpKernel P (MeasurableSpace.comap B' inferInstance) ω₀)
          (condExpKernel P (MeasurableSpace.comap B' inferInstance) ω₀)) ∧
      (∀ᵐ ω₀ ∂P,
        @TendstoInDistribution _ _ _ _ _ _ _ _ _
          (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g_B (B' ω) (X i ω)) n)
          atTop W (fun _ ↦ condExpKernel P (MeasurableSpace.comap B' inferInstance) ω₀)
          (fun _ ↦ inferInstance) P' inferInstance) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g_B (B' ω) (X i ω)) n)
        atTop W (fun _ ↦ P) P' :=
  prop_theory_cal hW hY hX (Measurable.of_eval fun j ↦ (hYB j).prodMk (hXB j))
    hg_B hY_int hcal hindep_T hident_T hTB_indep hvar

/-- Finite-boosting-sample specialization of `prop_theory_auto_cal` (`Manuscript.tex:671-681`) where
the conditioning variable is the finite tuple `B ω = fun j : Fin m ↦ (Y_B j ω, X_B j ω)`. -/
theorem prop_theory_auto_cal_of_boostingSample {m : ℕ}
    {Y_B : Fin m → Ω → ℝ} {X_B : Fin m → Ω → 𝓧} {h_B : (Fin m → ℝ × 𝓧) → ℝ → ℝ}
    (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hYB : ∀ j, Measurable (Y_B j)) (hXB : ∀ j, Measurable (X_B j))
    (hh_B : Measurable (Function.uncurry h_B)) (hY_int : Integrable (Y 0) P)
    (hauto : IsAutoCalibrated P (X 0) (Y 0) μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep :
      IndepFun (fun ω i ↦ (Y i ω, X i ω)) (fun ω (j : Fin m) ↦ (Y_B j ω, X_B j ω)) P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) *
            h_B (fun j ↦ (Y_B j ω, X_B j ω)) (μhat (X 0 ω));
          condExpKernel P
            (MeasurableSpace.comap (fun ω (j : Fin m) ↦ (Y_B j ω, X_B j ω)) inferInstance) ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) *
            h_B (fun j ↦ (Y_B j ω, X_B j ω)) (μhat (X 0 ω));
          condExpKernel P
            (MeasurableSpace.comap (fun ω (j : Fin m) ↦ (Y_B j ω, X_B j ω)) inferInstance) ω₀] <
          ⊤) :
    let B' : Ω → (Fin m → ℝ × 𝓧) := fun ω j ↦ (Y_B j ω, X_B j ω)
    iCondIndepFun (MeasurableSpace.comap B' inferInstance)
        (Measurable.of_eval fun j ↦ (hYB j).prodMk (hXB j)).comap_le
        (fun i ω ↦ (Y i ω - μhat (X i ω)) * h_B (B' ω) (μhat (X i ω))) P ∧
      (∀ᵐ ω₀ ∂P,
        iIndepFun (fun i ω ↦ (Y i ω - μhat (X i ω)) * h_B (B' ω) (μhat (X i ω)))
          (condExpKernel P (MeasurableSpace.comap B' inferInstance) ω₀) ∧
        ∀ i : ℕ, IdentDistrib
          (fun ω ↦ (Y i ω - μhat (X i ω)) * h_B (B' ω) (μhat (X i ω)))
          (fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h_B (B' ω) (μhat (X 0 ω)))
          (condExpKernel P (MeasurableSpace.comap B' inferInstance) ω₀)
          (condExpKernel P (MeasurableSpace.comap B' inferInstance) ω₀)) ∧
      (∀ᵐ ω₀ ∂P,
        @TendstoInDistribution _ _ _ _ _ _ _ _ _
          (fun (n : ℕ) ω ↦
            testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h_B (B' ω) (μhat (X i ω))) n)
          atTop W (fun _ ↦ condExpKernel P (MeasurableSpace.comap B' inferInstance) ω₀)
          (fun _ ↦ inferInstance) P' inferInstance) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦
          testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h_B (B' ω) (μhat (X i ω))) n)
        atTop W (fun _ ↦ P) P' :=
  prop_theory_auto_cal hW hY hX (Measurable.of_eval fun j ↦ (hYB j).prodMk (hXB j))
    hh_B hY_int hauto hindep_T hident_T hTB_indep hvar

end Specializations

section SubsigmaHelpers

variable {Ω Ω' : Type*} {m₁ m₂ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [StandardBorelSpace Ω] [mΩ' : MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {W : Ω' → ℝ}

private lemma ae_var_congr_sigma {Z0 : Ω → ℝ} (heq : m₁ = m₂)
    (h :
      ∀ᵐ ω₀ ∂P,
        0 < Var[Z0; condExpKernel P m₁ ω₀] ∧ eVar[Z0; condExpKernel P m₁ ω₀] < ⊤) :
    ∀ᵐ ω₀ ∂P,
      0 < Var[Z0; condExpKernel P m₂ ω₀] ∧ eVar[Z0; condExpKernel P m₂ ω₀] < ⊤ := by
  subst heq
  exact h

private lemma prop_theory_subsigma_transport {Z : ℕ → Ω → ℝ}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (heq : m₁ = m₂)
    (h :
      iCondIndepFun m₁ hm₁ Z P ∧
        (∀ᵐ ω₀ ∂P,
          iIndepFun Z (condExpKernel P m₁ ω₀) ∧
          ∀ i : ℕ, IdentDistrib (Z i) (Z 0)
            (condExpKernel P m₁ ω₀) (condExpKernel P m₁ ω₀)) ∧
        (∀ᵐ ω₀ ∂P,
          @TendstoInDistribution _ _ _ _ _ _ _ _ _
            (fun (n : ℕ) ω ↦ testStat (fun i ↦ Z i ω) n)
            atTop W (fun _ ↦ condExpKernel P m₁ ω₀)
            (fun _ ↦ inferInstance) P' inferInstance) ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ testStat (fun i ↦ Z i ω) n)
          atTop W (fun _ ↦ P) P') :
    iCondIndepFun m₂ hm₂ Z P ∧
      (∀ᵐ ω₀ ∂P,
        iIndepFun Z (condExpKernel P m₂ ω₀) ∧
        ∀ i : ℕ, IdentDistrib (Z i) (Z 0)
          (condExpKernel P m₂ ω₀) (condExpKernel P m₂ ω₀)) ∧
      (∀ᵐ ω₀ ∂P,
        @TendstoInDistribution _ _ _ _ _ _ _ _ _
          (fun (n : ℕ) ω ↦ testStat (fun i ↦ Z i ω) n)
          atTop W (fun _ ↦ condExpKernel P m₂ ω₀)
          (fun _ ↦ inferInstance) P' inferInstance) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ testStat (fun i ↦ Z i ω) n)
        atTop W (fun _ ↦ P) P' := by
  subst heq
  exact h

end SubsigmaHelpers

section SubsigmaSpecializations

variable {Ω Ω' 𝓧 : Type*} {mB : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  [StandardBorelSpace Ω] [mΩ' : MeasurableSpace Ω'] [m𝓧 : MeasurableSpace 𝓧]
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {Y : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧} {μhat : 𝓧 → ℝ} {W : Ω' → ℝ}

/-- Arbitrary sub-`σ`-algebra specialization of `prop_theory_cal`: given `mB ≤ mΩ` independent of
`(Y_i, X_i)_{i ∈ ℕ}` and `(mB.prod m𝓧)`-measurable `g_B : Ω → 𝓧 → ℝ`, all four conclusions of
`prop_theory_cal` hold with respect to `mB`. -/
theorem prop_theory_cal_of_subsigma
    (hmB : mB ≤ mΩ) {g_B : Ω → 𝓧 → ℝ}
    (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hg_B : @Measurable (Ω × 𝓧) ℝ (mB.prod m𝓧) _ (Function.uncurry g_B))
    (hY_int : Integrable (Y 0) P) (hcal : IsCalibrated P (X 0) (Y 0) μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep : Indep (MeasurableSpace.pi.comap (fun ω i ↦ (Y i ω, X i ω))) mB P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g_B ω (X 0 ω); condExpKernel P mB ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g_B ω (X 0 ω); condExpKernel P mB ω₀] < ⊤) :
    iCondIndepFun mB hmB (fun i ω ↦ (Y i ω - μhat (X i ω)) * g_B ω (X i ω)) P ∧
      (∀ᵐ ω₀ ∂P,
        iIndepFun (fun i ω ↦ (Y i ω - μhat (X i ω)) * g_B ω (X i ω)) (condExpKernel P mB ω₀) ∧
        ∀ i : ℕ, IdentDistrib
          (fun ω ↦ (Y i ω - μhat (X i ω)) * g_B ω (X i ω))
          (fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * g_B ω (X 0 ω))
          (condExpKernel P mB ω₀) (condExpKernel P mB ω₀)) ∧
      (∀ᵐ ω₀ ∂P,
        @TendstoInDistribution _ _ _ _ _ _ _ _ _
          (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g_B ω (X i ω)) n)
          atTop W (fun _ ↦ condExpKernel P mB ω₀)
          (fun _ ↦ inferInstance) P' inferInstance) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * g_B ω (X i ω)) n)
        atTop W (fun _ ↦ P) P' := by
  have hid_meas : @Measurable Ω Ω mΩ mB id := fun _ hs ↦ hmB _ hs
  have hTB_fun :
      @IndepFun Ω (ℕ → ℝ × 𝓧) Ω mΩ _ mB (fun ω i ↦ (Y i ω, X i ω)) id P := by
    rw [IndepFun_iff_Indep (mγ := mB)]
    simpa only [MeasurableSpace.comap_id] using hTB_indep
  have hvar' := ae_var_congr_sigma (MeasurableSpace.comap_id (m := mB)).symm hvar
  exact prop_theory_subsigma_transport hid_meas.comap_le hmB MeasurableSpace.comap_id
    (prop_theory_cal (mβ := mB) (B := id) (g := g_B)
      hW hY hX hid_meas hg_B hY_int hcal hindep_T hident_T hTB_fun hvar')

/-- Arbitrary sub-`σ`-algebra specialization of `prop_theory_auto_cal`: given `mB ≤ mΩ`
independent of `(Y_i, X_i)_{i ∈ ℕ}` and `(mB.prod inferInstance)`-measurable `h_B : Ω → ℝ → ℝ`,
all four conclusions of `prop_theory_auto_cal` hold with respect to `mB`. -/
theorem prop_theory_auto_cal_of_subsigma
    (hmB : mB ≤ mΩ) {h_B : Ω → ℝ → ℝ}
    (hW : HasLaw W (gaussianReal 0 1) P')
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hh_B : @Measurable (Ω × ℝ) ℝ (mB.prod inferInstance) _ (Function.uncurry h_B))
    (hY_int : Integrable (Y 0) P) (hauto : IsAutoCalibrated P (X 0) (Y 0) μhat)
    (hindep_T : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P)
    (hident_T : ∀ i, IdentDistrib (fun ω ↦ (Y i ω, X i ω)) (fun ω ↦ (Y 0 ω, X 0 ω)) P P)
    (hTB_indep : Indep (MeasurableSpace.pi.comap (fun ω i ↦ (Y i ω, X i ω))) mB P)
    (hvar :
      ∀ᵐ ω₀ ∂P,
        0 < Var[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h_B ω (μhat (X 0 ω));
          condExpKernel P mB ω₀] ∧
        eVar[fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h_B ω (μhat (X 0 ω));
          condExpKernel P mB ω₀] < ⊤) :
    iCondIndepFun mB hmB (fun i ω ↦ (Y i ω - μhat (X i ω)) * h_B ω (μhat (X i ω))) P ∧
      (∀ᵐ ω₀ ∂P,
        iIndepFun (fun i ω ↦ (Y i ω - μhat (X i ω)) * h_B ω (μhat (X i ω)))
          (condExpKernel P mB ω₀) ∧
        ∀ i : ℕ, IdentDistrib
          (fun ω ↦ (Y i ω - μhat (X i ω)) * h_B ω (μhat (X i ω)))
          (fun ω ↦ (Y 0 ω - μhat (X 0 ω)) * h_B ω (μhat (X 0 ω)))
          (condExpKernel P mB ω₀) (condExpKernel P mB ω₀)) ∧
      (∀ᵐ ω₀ ∂P,
        @TendstoInDistribution _ _ _ _ _ _ _ _ _
          (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h_B ω (μhat (X i ω))) n)
          atTop W (fun _ ↦ condExpKernel P mB ω₀)
          (fun _ ↦ inferInstance) P' inferInstance) ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ testStat (fun i ↦ (Y i ω - μhat (X i ω)) * h_B ω (μhat (X i ω))) n)
        atTop W (fun _ ↦ P) P' := by
  have hid_meas : @Measurable Ω Ω mΩ mB id := fun _ hs ↦ hmB _ hs
  have hTB_fun :
      @IndepFun Ω (ℕ → ℝ × 𝓧) Ω mΩ _ mB (fun ω i ↦ (Y i ω, X i ω)) id P := by
    rw [IndepFun_iff_Indep (mγ := mB)]
    simpa only [MeasurableSpace.comap_id] using hTB_indep
  have hvar' := ae_var_congr_sigma (MeasurableSpace.comap_id (m := mB)).symm hvar
  exact prop_theory_subsigma_transport hid_meas.comap_le hmB MeasurableSpace.comap_id
    (prop_theory_auto_cal (mβ := mB) (B := id) (h := h_B)
      hW hY hX hid_meas hh_B hY_int hauto hindep_T hident_T hTB_fun hvar')

end SubsigmaSpecializations

end Papers.arxiv_2606_08084
