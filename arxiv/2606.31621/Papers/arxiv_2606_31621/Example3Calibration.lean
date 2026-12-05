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
public import «Papers».arxiv_2606_31621.GaussianCalc
public import «Papers».arxiv_2606_31621.Example3Defs
public import «Papers».arxiv_2606_31621.SyntheticObservations
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Example 6.3 (Part II): Non-Uniform `Z₁₃` and Failure of Auto-Calibration

This module formalizes the non-calibration results of Example 6.3 (`main.tex`, lines 680–682 and
815–851) of Wilkinson and Ferro, *Calibrated Probability Forecast Sequences and Measure-Valued
Martingales* (`arXiv:2606.31621v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `ex3_F1Y_condExp_given_ABX`, `ex3_F1Y_probReal_eq`, `ex3_F1Y_not_uniform`: exact conditional
  and marginal CDF of `F₁(Y)` and non-uniformity `F₁(Y) ≁ 𝒰([0, 1])`.
* `ex3_Z13_condExp_given_ABX`, `ex3_Z13_probReal_eq`, `ex3_Z13_not_uniform`: the subsequence
  synthetic PIT `Z₁₃ = Z(F₁, F₃⁻¹(U₃), V₁)` has conditional CDF Eqs. 817–842, marginal CDF
  `-5/36 + (3/2)t - (1/2)t² + (5/36)t³ ≠ t` for `t ∈ (2/3, 1)` (Eqs. 846–850), and
  `Z₁₃ ≁ 𝒰([0, 1])`.
* `ex3_subseq_not_measureMartingale`, `ex3_subseq_not_fixedAutoCalibrated`,
  `ex3_not_measureMartingale`, `ex3_not_fixedAutoCalibrated`: neither `(F₁, F₃)` nor `(F₁, F₂, F₃)`
  is a measure-valued martingale or auto-calibrated for `Y`.
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

private lemma abs_indicator_one_le_one_ex3c {α : Type*} (S : Set α) (x : α) :
    |S.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
  by_cases hx : x ∈ S <;> simp [hx]

private lemma abs_integral_Ioc_indicator_le_one_ex3c (S : Set ℝ) :
    |∫ y in Ioc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := by
  have hfin : Fact ((volume : Measure ℝ) (Ioc (0 : ℝ) 1) < ⊤) := ⟨measure_Ioc_lt_top⟩
  calc |∫ y in Ioc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) y|
      ≤ ∫ y in Ioc (0 : ℝ) 1, |S.indicator (fun _ ↦ (1 : ℝ)) y| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const (1 : ℝ))
            (Eventually.of_forall fun y ↦ abs_indicator_one_le_one_ex3c S y)
    _ = 1 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal zero_le_one]

private lemma ex3CondCdf23Branch0_abs_le_one_c (t : ℝ) : |ex3CondCdf23Branch0 t| ≤ 1 := by
  rw [ex3CondCdf23Branch0_apply]
  split_ifs with h0 h1
  · simp
  · have hc := ex3Cubic_mapsTo_Icc ⟨not_lt.mp h0, h1.le⟩
    rw [abs_of_nonneg hc.1]; exact hc.2
  · simp

private lemma ex3CondCdf13Branch01_abs_le_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    |ex3CondCdf13Branch01 x t| ≤ 1 := by
  have h := integral_Ioc_indicator_ex3F1_le 0 1 x t
  rw [ite_eq_left ⟨rfl, rfl, hx⟩] at h
  rw [← h]
  exact abs_integral_Ioc_indicator_le_one_ex3c _

private lemma ex3CondCdf13Branch11_abs_le_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    |ex3CondCdf13Branch11 x t| ≤ 1 := by
  have h01 : ¬ ((1 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 ∧ x ∈ Ioo (0 : ℝ) 1) := fun h ↦ by cases h.1
  have h := integral_Ioc_indicator_ex3F1_le 1 1 x t
  rw [ite_eq_right h01, ite_eq_left ⟨rfl, rfl, hx⟩] at h
  rw [← h]
  exact abs_integral_Ioc_indicator_le_one_ex3c _

private lemma indep_mono_ex3c {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    {m₁ m₂ m₁' m₂' : MeasurableSpace Ω} (h : Indep m₁' m₂' P) (h₁ : m₁ ≤ m₁') (h₂ : m₂ ≤ m₂') :
    Indep m₁ m₂ P := by
  rw [Indep_iff] at h ⊢
  intro A B hA hB
  exact h A B (h₁ A hA) (h₂ B hB)

private lemma ex3_ABX_integral_formula {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X : Ω → ℝ}
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hA_law : HasLaw A ex3BernoulliHalf P) (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (h_ind : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance]) P)
    {g₀₁ g₁₁ : ℝ → ℝ} (hg₀₁ : Measurable g₀₁) (hg₁₁ : Measurable g₁₁)
    (hg₀₁_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, |g₀₁ x| ≤ 1)
    (hg₁₁_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, |g₁₁ x| ≤ 1) {g₀ : ℝ} (hg₀_bdd : |g₀| ≤ 1) :
    ∫ ω, (if A ω = 0 ∧ B ω = 1 ∧ X ω ∈ Ioo (0 : ℝ) 1 then g₀₁ (X ω)
      else if A ω = 1 ∧ B ω = 1 ∧ X ω ∈ Ioo (0 : ℝ) 1 then g₁₁ (X ω) else g₀) ∂P =
      (1 / 4 : ℝ) * (∫ x in Ioo (0 : ℝ) 1, g₀₁ x) +
        (1 / 4 : ℝ) * (∫ x in Ioo (0 : ℝ) 1, g₁₁ x) + (1 / 2 : ℝ) * g₀ := by
  let μ₀₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hμ₀₁ : IsProbabilityMeasure μ₀₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  let m3 : Fin 3 → MeasurableSpace Ω :=
    ![MeasurableSpace.comap A inferInstance, MeasurableSpace.comap B inferInstance,
      MeasurableSpace.comap X inferInstance]
  have hm3 : ∀ k : Fin 3, m3 k ≤ mΩ := fun k ↦ by
    fin_cases k
    · exact hA.comap_le
    · exact hB.comap_le
    · exact hX.comap_le
  have hA_ind_BX : Indep (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap B inferInstance ⊔ MeasurableSpace.comap X inferInstance) P := by
    have hdisj : Disjoint ({0} : Set (Fin 3)) ({1, 2} : Set (Fin 3)) := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      simp only [mem_singleton_iff] at hx1; subst hx1
      simp only [mem_insert_iff, mem_singleton_iff] at hx2; rcases hx2 with h | h <;> cases h
    have hi := indep_iSup_of_disjoint hm3 h_ind hdisj
    refine indep_mono_ex3c hi (le_biSup m3 (mem_singleton 0)) (sup_le ?_ ?_)
    · exact le_biSup m3 (mem_insert 1 {2})
    · exact le_biSup m3 (mem_insert_of_mem 1 (mem_singleton 2))
  have hBX_ind : IndepFun B X P := by
    have hdisj : Disjoint ({1} : Set (Fin 3)) ({2} : Set (Fin 3)) := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      simp only [mem_singleton_iff] at hx1 hx2; subst hx1; cases hx2
    have hi := indep_iSup_of_disjoint hm3 h_ind hdisj
    exact indep_mono_ex3c hi (le_biSup m3 (mem_singleton 1)) (le_biSup m3 (mem_singleton 2))
  let f : Fin 2 × (Fin 2 × ℝ) → ℝ := fun p ↦
    if p.1 = 0 ∧ p.2.1 = 1 ∧ p.2.2 ∈ Ioo (0 : ℝ) 1 then g₀₁ p.2.2
    else if p.1 = 1 ∧ p.2.1 = 1 ∧ p.2.2 ∈ Ioo (0 : ℝ) 1 then g₁₁ p.2.2 else g₀
  have hs0 : MeasurableSet {p : Fin 2 × (Fin 2 × ℝ) |
      p.1 = 0 ∧ p.2.1 = 1 ∧ p.2.2 ∈ Ioo (0 : ℝ) 1} :=
    (measurable_fst (measurableSet_singleton 0)).inter
      (((measurable_fst.comp measurable_snd) (measurableSet_singleton 1)).inter
        ((measurable_snd.comp measurable_snd) measurableSet_Ioo))
  have hs1 : MeasurableSet {p : Fin 2 × (Fin 2 × ℝ) |
      p.1 = 1 ∧ p.2.1 = 1 ∧ p.2.2 ∈ Ioo (0 : ℝ) 1} :=
    (measurable_fst (measurableSet_singleton 1)).inter
      (((measurable_fst.comp measurable_snd) (measurableSet_singleton 1)).inter
        ((measurable_snd.comp measurable_snd) measurableSet_Ioo))
  have hf_meas : Measurable f :=
    Measurable.ite hs0 (hg₀₁.comp (measurable_snd.comp measurable_snd))
      (Measurable.ite hs1 (hg₁₁.comp (measurable_snd.comp measurable_snd)) measurable_const)
  have hABX_ind : IndepFun A (fun ω ↦ (B ω, X ω)) P :=
    indep_mono_ex3c hA_ind_BX le_rfl
      (Measurable.comap_le ((Measurable.of_comap_le le_sup_left).prodMk
        (Measurable.of_comap_le le_sup_right)))
  have hBX_law : HasLaw (fun ω ↦ (B ω, X ω)) (ex3BernoulliHalf.prod μ₀₁) P := by
    let _ : MeasurableSpace Ω := mΩ
    exact hBX_ind.hasLaw_prod hB_law hX_law
  have hABX_law : HasLaw (fun ω ↦ (A ω, (B ω, X ω)))
      (ex3BernoulliHalf.prod (ex3BernoulliHalf.prod μ₀₁)) P := by
    let _ : MeasurableSpace Ω := mΩ
    exact hABX_ind.hasLaw_prod hA_law hBX_law
  have hABX_meas : Measurable[mΩ] (fun ω ↦ (A ω, (B ω, X ω))) := hA.prodMk (hB.prodMk hX)
  have hf_int : Integrable f (ex3BernoulliHalf.prod (ex3BernoulliHalf.prod μ₀₁)) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; dsimp only [f]; split_ifs with h0 h1
      · exact hg₀₁_bdd p.2.2 h0.2.2
      · exact hg₁₁_bdd p.2.2 h1.2.2
      · exact hg₀_bdd)
  change ∫ ω, f (A ω, (B ω, X ω)) ∂P = _
  rw [← integral_map (m := mΩ) hABX_meas.aemeasurable hf_meas.aestronglyMeasurable,
    hABX_law.map_eq, integral_prod _ hf_int, integral_ex3BernoulliHalf]
  have h_prod_int : ∀ a : Fin 2, Integrable (fun bx : Fin 2 × ℝ ↦ f (a, bx))
      (ex3BernoulliHalf.prod μ₀₁) := fun a ↦
    Integrable.of_bound (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      1 (Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; dsimp only [f]; split_ifs with h0 h1
        · exact hg₀₁_bdd p.2 h0.2.2
        · exact hg₁₁_bdd p.2 h1.2.2
        · exact hg₀_bdd)
  have h_a0 : ∫ bx : Fin 2 × ℝ, f (0, bx) ∂(ex3BernoulliHalf.prod μ₀₁) =
      (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) 1, g₀₁ x) + (1 / 2 : ℝ) * g₀ := by
    rw [integral_prod _ (h_prod_int 0), integral_ex3BernoulliHalf]
    have hb0 : ∫ x : ℝ, f (0, (0, x)) ∂μ₀₁ = g₀ := by
      have heq : (fun x : ℝ ↦ f (0, (0, x))) = fun _ ↦ g₀ := by
        ext x; simp only [f, Fin.isValue, zero_ne_one, false_and, and_false, ↓reduceIte]
      rw [heq, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hb1 : ∫ x : ℝ, f (0, (1, x)) ∂μ₀₁ = ∫ x in Ioo (0 : ℝ) 1, g₀₁ x := by
      have hae : (fun x : ℝ ↦ f (0, (1, x))) =ᵐ[μ₀₁] g₀₁ := by
        have h_ioo : (fun x : ℝ ↦ f (0, (1, x))) =ᵐ[(volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)]
            g₀₁ := ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
          simp only [f, true_and, hx, ↓reduceIte]
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h_ioo
      rw [integral_congr_ae hae, integral_Ioc_eq_integral_Ioo]
    rw [hb0, hb1]
    ring
  have h_a1 : ∫ bx : Fin 2 × ℝ, f (1, bx) ∂(ex3BernoulliHalf.prod μ₀₁) =
      (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) 1, g₁₁ x) + (1 / 2 : ℝ) * g₀ := by
    rw [integral_prod _ (h_prod_int 1), integral_ex3BernoulliHalf]
    have hb0 : ∫ x : ℝ, f (1, (0, x)) ∂μ₀₁ = g₀ := by
      have heq : (fun x : ℝ ↦ f (1, (0, x))) = fun _ ↦ g₀ := by
        ext x; simp only [f, Fin.isValue, one_ne_zero, zero_ne_one, false_and, and_false,
          ↓reduceIte]
      rw [heq, integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hb1 : ∫ x : ℝ, f (1, (1, x)) ∂μ₀₁ = ∫ x in Ioo (0 : ℝ) 1, g₁₁ x := by
      have hae : (fun x : ℝ ↦ f (1, (1, x))) =ᵐ[μ₀₁] g₁₁ := by
        have h_ioo : (fun x : ℝ ↦ f (1, (1, x))) =ᵐ[(volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)]
            g₁₁ := ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
          simp only [f, Fin.isValue, one_ne_zero, false_and, ↓reduceIte, true_and, hx]
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h_ioo
      rw [integral_congr_ae hae, integral_Ioc_eq_integral_Ioo]
    rw [hb0, hb1]
    ring
  rw [h_a0, h_a1]
  ring

/-- **Example 6.3 (Eqs. 817–842, `F₁(Y)` form)**: Conditional CDF of `F₁(Y)` given `(A, B, X)`. -/
theorem ex3_F1Y_condExp_given_ABX {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X Y : Ω → ℝ}
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hY : Measurable[mΩ] Y)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_indep : Indep (MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance ⊔
        MeasurableSpace.comap X inferInstance) P)
    (t : ℝ) :
    P[({ω | ex3F1 (A ω) (B ω) (X ω) (Y ω) ≤ t}).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance ⊔
        MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦
        if A ω = 0 ∧ B ω = 1 ∧ X ω ∈ Ioo (0 : ℝ) 1 then ex3CondCdf13Branch01 (X ω) t
        else if A ω = 1 ∧ B ω = 1 ∧ X ω ∈ Ioo (0 : ℝ) 1 then ex3CondCdf13Branch11 (X ω) t
        else ex3CondCdf23Branch0 t := by
  let Ψ : MeasurableSpace Ω :=
    MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance ⊔
      MeasurableSpace.comap X inferInstance
  have hΨ : Ψ ≤ mΩ := sup_le (sup_le hA.comap_le hB.comap_le) hX.comap_le
  let Sf : Set (((Fin 2 × Fin 2) × ℝ) × ℝ) := {p | ex3F1 p.1.1.1 p.1.1.2 p.1.2 p.2 ≤ t}
  let f : ((Fin 2 × Fin 2) × ℝ) × ℝ → ℝ := Sf.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f :=
    measurable_const.indicator
      ((measurable_eval_cdfFun_uncurry.comp
        ((measurable_ex3F1.comp measurable_fst).prodMk measurable_snd)) measurableSet_Iic)
  have hABX_Ψ : Measurable[Ψ] (fun ω ↦ ((A ω, B ω), X ω)) :=
    ((Measurable.of_comap_le (le_sup_left.trans le_sup_left)).prodMk
      (Measurable.of_comap_le (le_sup_right.trans le_sup_left))).prodMk
      (Measurable.of_comap_le le_sup_right)
  have h_ce := condExp_comp_of_indep hΨ hABX_Ψ hY hY_indep hf_meas
    ⟨1, fun p ↦ abs_indicator_one_le_one_ex3c Sf p⟩
  rw [hY_law.map_eq] at h_ce
  refine h_ce.trans (Eventually.of_forall fun ω ↦ ?_)
  exact integral_Ioc_indicator_ex3F1_le (A ω) (B ω) (X ω) t

/-- **Example 6.3 (Eqs. 844–847, `F₁(Y)` form)**: For `t ∈ (2/3, 1)`,
`ℙ(F₁(Y) ≤ t) = -5/36 + (3/2)t - (1/2)t² + (5/36)t³`. -/
theorem ex3_F1Y_probReal_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X Y : Ω → ℝ}
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hY : Measurable[mΩ] Y)
    (hA_law : HasLaw A ex3BernoulliHalf P) (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (h_ind : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance]) P)
    {t : ℝ} (ht : t ∈ Ioo (2 / 3 : ℝ) 1) :
    P.real {ω | ex3F1 (A ω) (B ω) (X ω) (Y ω) ≤ t} =
      -5 / 36 + (3 / 2 : ℝ) * t - (1 / 2 : ℝ) * t ^ 2 + (5 / 36 : ℝ) * t ^ 3 := by
  let m4 : Fin 4 → MeasurableSpace Ω :=
    ![MeasurableSpace.comap A inferInstance, MeasurableSpace.comap B inferInstance,
      MeasurableSpace.comap X inferInstance, MeasurableSpace.comap Y inferInstance]
  have hm4 : ∀ k : Fin 4, m4 k ≤ mΩ := fun k ↦ by
    fin_cases k
    · exact hA.comap_le
    · exact hB.comap_le
    · exact hX.comap_le
    · exact hY.comap_le
  have hY_ind : Indep (MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance ⊔
        MeasurableSpace.comap X inferInstance) P := by
    have hdisj : Disjoint ({3} : Set (Fin 4)) ({0, 1, 2} : Set (Fin 4)) := by
      rw [Set.disjoint_left]; intro k h1 h2; cases h1; rcases h2 with h | h | h <;> cases h
    have hi := indep_iSup_of_disjoint hm4 h_ind hdisj
    refine indep_mono_ex3c hi (le_biSup m4 (mem_singleton 3)) (sup_le (sup_le ?_ ?_) ?_)
    · exact le_biSup m4 (mem_insert 0 {1, 2})
    · exact le_biSup m4 (mem_insert_of_mem 0 (mem_insert 1 {2}))
    · exact le_biSup m4 (mem_insert_of_mem 0 (mem_insert_of_mem 1 (mem_singleton 2)))
  have h_ind3 : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance]) P := by
    have hpre := h_ind.precomp (Fin.castSucc_injective 3)
    convert hpre using 1
    ext k; fin_cases k <;> rfl
  let F1Y : Ω → ℝ := fun ω ↦ ex3F1 (A ω) (B ω) (X ω) (Y ω)
  have hF1Y_meas : Measurable[mΩ] F1Y :=
    measurable_eval_cdfFun_uncurry.comp
      ((measurable_ex3F1.comp ((hA.prodMk hB).prodMk hX)).prodMk hY)
  have h_ind_eq : P.real {ω | F1Y ω ≤ t} =
      ∫ ω, ({ω' | F1Y ω' ≤ t}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    rw [show {ω | F1Y ω ≤ t} = F1Y ⁻¹' Iic t from rfl,
      integral_indicator (hF1Y_meas measurableSet_Iic), setIntegral_const, smul_eq_mul, mul_one]
  have h_ce := ex3_F1Y_condExp_given_ABX hA hB hX hY hY_law hY_ind t
  rw [h_ind_eq, ← integral_condExp (sup_le (sup_le hA.comap_le hB.comap_le) hX.comap_le),
    integral_congr_ae h_ce]
  have hg01_meas : Measurable (fun x : ℝ ↦ ex3CondCdf13Branch01 x t) := by
    have heq : (fun x : ℝ ↦ ex3CondCdf13Branch01 x t) =
        fun x ↦ if t < 0 then 0 else if t < 2 * x / 3 then x * t
          else if t < x then 3 * t - 2 * x * t - 2 * x + 2 * x ^ 2
          else if t < 1 then t else 1 := funext fun x ↦ ex3CondCdf13Branch01_apply x t
    rw [heq]
    exact Measurable.ite (MeasurableSet.const _) measurable_const
      (Measurable.ite
        (measurableSet_lt measurable_const ((measurable_const.mul measurable_id).div_const 3))
        (measurable_id.mul measurable_const)
        (Measurable.ite (measurableSet_lt measurable_const measurable_id)
          ((((measurable_const.sub ((measurable_const.mul measurable_id).mul measurable_const)).sub
            (measurable_const.mul measurable_id)).add
              (measurable_const.mul (measurable_id.pow_const 2))))
          measurable_const))
  have hg11_meas : Measurable (fun x : ℝ ↦ ex3CondCdf13Branch11 x t) := by
    have heq : (fun x : ℝ ↦ ex3CondCdf13Branch11 x t) =
        fun x ↦ if t < 0 then 0 else if t < 2 * x / 3 then (x / 3) * t
          else if t < x then (4 * x / 3) * t - (2 * x ^ 2 / 3)
          else if t < 1 then t else 1 := funext fun x ↦ ex3CondCdf13Branch11_apply x t
    rw [heq]
    exact Measurable.ite (MeasurableSet.const _) measurable_const
      (Measurable.ite
        (measurableSet_lt measurable_const ((measurable_const.mul measurable_id).div_const 3))
        ((measurable_id.div_const 3).mul measurable_const)
        (Measurable.ite (measurableSet_lt measurable_const measurable_id)
          ((((measurable_const.mul measurable_id).div_const 3).mul measurable_const).sub
            ((measurable_const.mul (measurable_id.pow_const 2)).div_const 3))
          measurable_const))
  rw [ex3_ABX_integral_formula hA hB hX hA_law hB_law hX_law h_ind3 hg01_meas hg11_meas
    (fun x hx ↦ ex3CondCdf13Branch01_abs_le_one hx t)
    (fun x hx ↦ ex3CondCdf13Branch11_abs_le_one hx t) (ex3CondCdf23Branch0_abs_le_one_c t),
    ex3CondCdf13_integral_eq ht]

/-- **Example 6.3 (Eqs. 848–850, `F₁(Y)` form)**: `F₁(Y) ≁ 𝒰([0, 1])`. -/
theorem ex3_F1Y_not_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X Y : Ω → ℝ}
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hY : Measurable[mΩ] Y)
    (hA_law : HasLaw A ex3BernoulliHalf P) (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (h_ind : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance]) P) :
    ¬ HasLaw (fun ω ↦ ex3F1 (A ω) (B ω) (X ω) (Y ω))
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P := by
  intro hLaw
  have ht : (3 / 4 : ℝ) ∈ Ioo (2 / 3 : ℝ) 1 := by norm_num
  have h1 := ex3_F1Y_probReal_eq hA hB hX hY hA_law hB_law hX_law hY_law h_ind ht
  have h2 : P.real {ω | ex3F1 (A ω) (B ω) (X ω) (Y ω) ≤ (3 / 4 : ℝ)} = 3 / 4 := by
    rw [Measure.real, show {ω | ex3F1 (A ω) (B ω) (X ω) (Y ω) ≤ (3 / 4 : ℝ)} =
        (fun ω ↦ ex3F1 (A ω) (B ω) (X ω) (Y ω)) ⁻¹' Iic (3 / 4 : ℝ) from rfl,
      ← Measure.map_apply_of_aemeasurable hLaw.aemeasurable measurableSet_Iic, hLaw.map_eq,
      Measure.restrict_apply measurableSet_Iic]
    have hinter : Iic (3 / 4 : ℝ) ∩ Ioc (0 : ℝ) 1 = Ioc 0 (3 / 4 : ℝ) := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨a, b, _⟩ ↦ ⟨b, a⟩, fun ⟨a, b⟩ ↦ ⟨b, a, b.trans (by norm_num)⟩⟩
    rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
  rw [h1] at h2
  norm_num at h2

/-- **Example 6.3 (Eqs. 817–842)**: Conditional CDF of `Z₁₃ = Z(F₁, F₃⁻¹(U₃), V₁)` given
`(A, B, X)`. -/
theorem ex3_Z13_condExp_given_ABX {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X Y U3 : Ω → ℝ} (V1 : Ω → ℝ)
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hY : Measurable[mΩ] Y) (hU3 : Measurable[mΩ] U3)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU3_law : HasLaw U3 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_indep : Indep (MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance ⊔
        MeasurableSpace.comap X inferInstance) P)
    (t : ℝ) :
    P[({ω | pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V1 ω) ≤ t}).indicator
        (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap A inferInstance ⊔ MeasurableSpace.comap B inferInstance ⊔
        MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦
        if A ω = 0 ∧ B ω = 1 ∧ X ω ∈ Ioo (0 : ℝ) 1 then ex3CondCdf13Branch01 (X ω) t
        else if A ω = 1 ∧ B ω = 1 ∧ X ω ∈ Ioo (0 : ℝ) 1 then ex3CondCdf13Branch11 (X ω) t
        else ex3CondCdf23Branch0 t := by
  refine (condExp_congr_ae ?_).trans
    (ex3_F1Y_condExp_given_ABX hA hB hX hY hY_law hY_indep t)
  filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU3 hU3_law] with ω hω
  have h_eq : pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V1 ω) =
      ex3F1 (A ω) (B ω) (X ω) (Y ω) := by
    rw [quantileCdf_ex3F3 (Y ω) hω,
      pitZ_eq_of_continuousAt (continuous_ex3F1 (A ω) (B ω) (X ω)).continuousAt]
  change (if pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V1 ω) ≤ t
    then (1 : ℝ) else 0) = if ex3F1 (A ω) (B ω) (X ω) (Y ω) ≤ t then 1 else 0
  rw [h_eq]

/-- **Example 6.3 (Eqs. 844–847)**: Marginal probability `ℙ(Z₁₃ ≤ t)` for `t ∈ (2/3, 1)`. -/
theorem ex3_Z13_probReal_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X Y U3 : Ω → ℝ} (V1 : Ω → ℝ)
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hY : Measurable[mΩ] Y) (hU3 : Measurable[mΩ] U3)
    (hA_law : HasLaw A ex3BernoulliHalf P) (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU3_law : HasLaw U3 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (h_ind : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance]) P)
    {t : ℝ} (ht : t ∈ Ioo (2 / 3 : ℝ) 1) :
    P.real {ω | pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V1 ω) ≤ t} =
      -5 / 36 + (3 / 2 : ℝ) * t - (1 / 2 : ℝ) * t ^ 2 + (5 / 36 : ℝ) * t ^ 3 := by
  have h_ae :
      {ω | pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V1 ω) ≤ t} =ᵐ[P]
      {ω | ex3F1 (A ω) (B ω) (X ω) (Y ω) ≤ t} := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU3 hU3_law] with ω hω
    have h_eq : pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V1 ω) =
        ex3F1 (A ω) (B ω) (X ω) (Y ω) := by
      rw [quantileCdf_ex3F3 (Y ω) hω,
        pitZ_eq_of_continuousAt (continuous_ex3F1 (A ω) (B ω) (X ω)).continuousAt]
    simp only [h_eq]
  rw [measureReal_congr h_ae]
  exact ex3_F1Y_probReal_eq hA hB hX hY hA_law hB_law hX_law hY_law h_ind ht

/-- **Example 6.3 (Eqs. 848–850)**: `Z₁₃ = Z(F₁, F₃⁻¹(U₃), V₁)` does not have law `𝒰([0, 1])`. -/
theorem ex3_Z13_not_uniform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X Y U3 : Ω → ℝ} (V1 : Ω → ℝ)
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B) (hX : Measurable[mΩ] X)
    (hY : Measurable[mΩ] Y) (hU3 : Measurable[mΩ] U3)
    (hA_law : HasLaw A ex3BernoulliHalf P) (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hU3_law : HasLaw U3 ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (h_ind : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance]) P) :
    ¬ HasLaw (fun ω ↦ pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V1 ω))
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P := by
  intro hLaw
  have h_ae :
      (fun ω ↦ pitZ (ex3F1 (A ω) (B ω) (X ω)) (quantileCdf (ex3F3 (Y ω)) (U3 ω)) (V1 ω)) =ᵐ[P]
      fun ω ↦ ex3F1 (A ω) (B ω) (X ω) (Y ω) := by
    filter_upwards [ae_mem_Ioo_of_hasLaw_uniform hU3 hU3_law] with ω hω
    rw [quantileCdf_ex3F3 (Y ω) hω,
      pitZ_eq_of_continuousAt (continuous_ex3F1 (A ω) (B ω) (X ω)).continuousAt]
  exact ex3_F1Y_not_uniform hA hB hX hY hA_law hB_law hX_law hY_law h_ind (hLaw.congr h_ae.symm)

private lemma ex3_condExp_fst_lift {Ω : Type*} {Ψ mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    (hΨ : Ψ ≤ mΩ)
    {φ : Ω → ℝ} (hφ : Measurable[mΩ] φ) (hφ_bdd : ∀ ω, |φ ω| ≤ 1) :
    let μ₀₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
    let P' : Measure (Ω × ℝ) := P.prod μ₀₁
    MeasureTheory.condExp (Ψ.comap Prod.fst) P' (fun p : Ω × ℝ ↦ φ p.1) =ᵐ[P']
      fun p : Ω × ℝ ↦ P[φ | Ψ] p.1 := by
  let μ₀₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hμ₀₁ : IsProbabilityMeasure μ₀₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  let mΩ' : MeasurableSpace (Ω × ℝ) := mΩ.prod inferInstance
  let P' : Measure[mΩ'] (Ω × ℝ) := P.prod μ₀₁
  let Ψ' : MeasurableSpace (Ω × ℝ) := Ψ.comap Prod.fst
  have h_fst_mΩ : Measurable[mΩ', mΩ] (Prod.fst : Ω × ℝ → Ω) := measurable_fst
  have hΨ' : Ψ' ≤ mΩ' := (MeasurableSpace.comap_mono hΨ).trans h_fst_mΩ.comap_le
  have h_map : @Measure.map (Ω × ℝ) Ω mΩ' mΩ Prod.fst P' = P := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply h_fst_mΩ hA, ← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  have hφ'_int : Integrable (fun p : Ω × ℝ ↦ φ p.1) P' :=
    Integrable.of_bound (hφ.comp h_fst_mΩ).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd p.1)
  have h_ce_Ψ : Measurable[Ψ] (P[φ | Ψ]) := stronglyMeasurable_condExp.measurable
  have h_ce_mΩ : Measurable[mΩ] (P[φ | Ψ]) := h_ce_Ψ.mono hΨ le_rfl
  have h_ce_Ψ' : StronglyMeasurable[Ψ'] (fun p : Ω × ℝ ↦ P[φ | Ψ] p.1) :=
    (h_ce_Ψ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have h_ce_int : Integrable (fun p : Ω × ℝ ↦ P[φ | Ψ] p.1) P' := by
    have hint : Integrable (P[φ | Ψ]) (@Measure.map _ _ mΩ' mΩ Prod.fst P') := by
      rw [h_map]; exact MeasureTheory.integrable_condExp
    have hasm : AEStronglyMeasurable (P[φ | Ψ]) (@Measure.map _ _ mΩ' mΩ Prod.fst P') := by
      rw [h_map]; exact h_ce_mΩ.stronglyMeasurable.aestronglyMeasurable
    exact (@integrable_map_measure (Ω × ℝ) ℝ mΩ' P' _ _ Ω mΩ Prod.fst (P[φ | Ψ])
      hasm h_fst_mΩ.aemeasurable).mp hint
  refine (ae_eq_condExp_of_forall_setIntegral_eq hΨ' hφ'_int
    (fun _ _ _ ↦ h_ce_int.integrableOn) (fun B' hB' _ ↦ ?_)
    h_ce_Ψ'.aestronglyMeasurable).symm
  rcases hB' with ⟨B, hB, rfl⟩
  have h_set_eq : ∀ ψ : Ω → ℝ, Measurable[mΩ] ψ →
      ∫ p in Prod.fst ⁻¹' B, ψ p.1 ∂P' = ∫ ω in B, ψ ω ∂P := by
    intro ψ hψ
    have h_ind : ∀ p : Ω × ℝ, (Prod.fst ⁻¹' B).indicator (fun q ↦ ψ q.1) p =
        (B.indicator ψ) p.1 := fun p ↦ by by_cases hp : p.1 ∈ B <;> simp [hp]
    rw [← integral_indicator (h_fst_mΩ (hΨ B hB))]
    simp_rw [h_ind]
    have hasm : AEStronglyMeasurable (B.indicator ψ) (@Measure.map _ _ mΩ' mΩ Prod.fst P') := by
      rw [h_map]; exact (hψ.indicator (hΨ B hB)).stronglyMeasurable.aestronglyMeasurable
    rw [← @integral_map (Ω × ℝ) ℝ _ _ mΩ' P' Ω mΩ Prod.fst h_fst_mΩ.aemeasurable
      (B.indicator ψ) hasm, h_map, integral_indicator (hΨ B hB)]
  have hφ_int : Integrable φ P :=
    Integrable.of_bound hφ.aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd ω)
  rw [h_set_eq (P[φ | Ψ]) h_ce_mΩ, h_set_eq φ hφ, setIntegral_condExp hΨ hφ_int hB]

/-- **Example 6.3 (line 682)**: The subsequence `(F₁, F₃)` is not a measure-valued martingale. -/
theorem ex3_subseq_not_measureMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X Y : Ω → ℝ}
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B)
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    (hA_law : HasLaw A ex3BernoulliHalf P) (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (h_ind : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance]) P) :
    ¬ IsMeasureMartingale P
        (fun i : Fin 2 ↦ fun ω ↦ phiCdf.symm (![ex3F1 (A ω) (B ω) (X ω), ex3F3 (Y ω)] i)) := by
  intro h_mart
  let F1 : Ω → CdfFun := fun ω ↦ ex3F1 (A ω) (B ω) (X ω)
  let F3 : Ω → CdfFun := fun ω ↦ ex3F3 (Y ω)
  have hF1 : Measurable[mΩ] F1 := measurable_ex3F1.comp ((hA.prodMk hB).prodMk hX)
  let μ : Fin 2 → Ω → ProbabilityMeasure ℝ := fun i ω ↦ phiCdf.symm (![F1 ω, F3 ω] i)
  have hce := ((isMeasureMartingale_iff P μ).mp h_mart).2 0 (by decide : (0 : Fin 2).1 + 1 < 2)
  have h_pref_eq : prefixSigma μ 0 = MeasurableSpace.comap F1 inferInstance := by
    refine le_antisymm (iSup₂_le fun j hj ↦ ?_) ?_
    · have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
      subst hj0; change MeasurableSpace.comap (fun ω ↦ phiCdf.symm (F1 ω)) inferInstance ≤ _
      exact (phiCdf.symm.measurable.comp (Measurable.of_comap_le le_rfl)).comap_le
    · have hF1_eq : F1 = fun ω ↦ phiCdf (μ 0 ω) := funext fun ω ↦ by simp [μ]
      calc MeasurableSpace.comap F1 inferInstance
          = MeasurableSpace.comap (fun ω ↦ phiCdf (μ 0 ω)) inferInstance := by rw [← hF1_eq]
        _ ≤ MeasurableSpace.comap (μ 0) inferInstance :=
            (phiCdf.measurable.comp (Measurable.of_comap_le le_rfl)).comap_le
        _ ≤ prefixSigma μ 0 := le_prefixSigma μ le_rfl
  have h_apply := (isCondExpectationProbMeasure_iff _ _ _ _).mp hce |>.2
  have h_cond_eq : ∀ y : ℝ, (fun ω ↦ F1 ω y) =ᵐ[P]
      P[(Y ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap F1 inferInstance] := by
    intro y
    have h1 := h_apply (Iic y) measurableSet_Iic
    rw [h_pref_eq] at h1
    have h_lhs : (fun ω ↦ (μ 0 ω : Measure ℝ).real (Iic y)) = fun ω ↦ F1 ω y := by
      ext ω; exact phiCdf_symm_measure_Iic (F1 ω) y
    have h_idx : (⟨(0 : Fin 2).1 + 1, by decide⟩ : Fin 2) = 1 := rfl
    have h_rhs : (fun ω ↦ (μ ⟨(0 : Fin 2).1 + 1, by decide⟩ ω : Measure ℝ).real (Iic y)) =
        (Y ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      rw [h_idx]
      change (phiCdf.symm (F3 ω) : Measure ℝ).real (Iic y) = _
      rw [phiCdf_symm_measure_Iic, ex3F3_apply]
      by_cases hy : Y ω ≤ y
      · simp [not_lt_of_ge hy, hy]
      · simp [not_le.mp hy, hy]
    rw [h_lhs, h_rhs] at h1
    exact h1
  let μ₀₁ : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hμ₀₁ : IsProbabilityMeasure μ₀₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  let mΩ' : MeasurableSpace (Ω × ℝ) := mΩ.prod inferInstance
  let P' : Measure[mΩ'] (Ω × ℝ) := @Measure.prod Ω ℝ mΩ inferInstance P μ₀₁
  let F1' : Ω × ℝ → CdfFun := F1 ∘ Prod.fst
  let Y' : Ω × ℝ → ℝ := Y ∘ Prod.fst
  let V' : Ω × ℝ → ℝ := fun p ↦ p.2
  have h_fst_mΩ : Measurable[mΩ', mΩ] (Prod.fst : Ω × ℝ → Ω) :=
    @measurable_fst Ω ℝ mΩ inferInstance
  have hF1' : Measurable[mΩ'] F1' := hF1.comp h_fst_mΩ
  have hY' : Measurable[mΩ'] Y' := hY.comp h_fst_mΩ
  have hV' : Measurable[mΩ'] V' := @measurable_snd Ω ℝ mΩ inferInstance
  have h_comap_F1' : MeasurableSpace.comap F1' inferInstance =
      (MeasurableSpace.comap F1 inferInstance).comap Prod.fst := MeasurableSpace.comap_comp.symm
  have hF1_cond : IsCondCdfVersion Y' (MeasurableSpace.comap F1' inferInstance) P' F1' := by
    refine isCondCdfVersion_iff.mpr ⟨Measurable.of_comap_le le_rfl, fun y ↦ ?_⟩
    rw [h_comap_F1']
    have h_ce_target := condCdf_apply_ae_eq_condExp P'
      ((MeasurableSpace.comap_mono hF1.comap_le).trans h_fst_mΩ.comap_le) hY' y
    have h_lift := ex3_condExp_fst_lift (P := P) hF1.comap_le
      (measurable_const.indicator (hY measurableSet_Iic))
      (fun ω ↦ abs_indicator_one_le_one_ex3c (Y ⁻¹' Iic y) ω)
    have h_ae_lift : (fun p : Ω × ℝ ↦ F1 p.1 y) =ᵐ[P']
        fun p : Ω × ℝ ↦ P[(Y ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap F1 inferInstance] p.1 := by
      have h_map : @Measure.map (Ω × ℝ) Ω mΩ' mΩ Prod.fst P' = P := by
        refine Measure.ext fun A hA ↦ ?_
        rw [Measure.map_apply h_fst_mΩ hA, ← prod_univ, Measure.prod_prod, measure_univ, mul_one]
      have hset : MeasurableSet[mΩ] {ω | F1 ω y =
          P[(Y ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.comap F1 inferInstance] ω} :=
        measurableSet_eq_fun ((measurable_eval_cdfFun y).comp hF1)
          (stronglyMeasurable_condExp.measurable.mono hF1.comap_le le_rfl)
      exact (ae_map_iff h_fst_mΩ.aemeasurable hset).mp (by rw [h_map]; exact h_cond_eq y)
    have h_pre : (Y' ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) =
        fun p : Ω × ℝ ↦ (Y ⁻¹' Iic y).indicator (fun _ ↦ (1 : ℝ)) p.1 := rfl
    rw [h_pre] at h_ce_target
    filter_upwards [h_ce_target, h_lift, h_ae_lift] with p hp1 hp2 hp3
    exact hp3.trans (hp2.symm.trans hp1.symm)
  have hV'_law : HasLaw V' μ₀₁ P' := by
    refine ⟨hV'.aemeasurable, Measure.ext fun E hE ↦ ?_⟩
    rw [Measure.map_apply (mα := mΩ') hV' hE]
    have hpre : V' ⁻¹' E = (univ : Set Ω) ×ˢ E := by ext ⟨ω, v⟩; simp [V']
    rw [hpre, @Measure.prod_prod Ω ℝ mΩ inferInstance P μ₀₁, measure_univ, one_mul]
  have hV'_ind : Indep (MeasurableSpace.comap V' inferInstance)
      (MeasurableSpace.comap F1' inferInstance ⊔ MeasurableSpace.comap Y' inferInstance) P' := by
    rw [Indep_iff]
    rintro _ t2 ⟨E, _, rfl⟩ ht2
    have h_fst_le :
        MeasurableSpace.comap F1' inferInstance ⊔ MeasurableSpace.comap Y' inferInstance ≤
          MeasurableSpace.comap Prod.fst mΩ :=
      sup_le ((hF1.comp (Measurable.of_comap_le le_rfl)).comap_le)
        ((hY.comp (Measurable.of_comap_le le_rfl)).comap_le)
    rcases h_fst_le t2 ht2 with ⟨B, hB, rfl⟩
    have h1 : V' ⁻¹' E = (univ : Set Ω) ×ˢ E := by ext ⟨ω, v⟩; simp [V']
    have h2 : Prod.fst ⁻¹' B = B ×ˢ (univ : Set ℝ) := by ext ⟨ω, v⟩; simp
    have h3 : (V' ⁻¹' E) ∩ (Prod.fst ⁻¹' B) = B ×ˢ E := by
      ext ⟨ω, v⟩; simp only [V', mem_inter_iff, mem_preimage, mem_prod]; tauto
    rw [h3, h1, h2, @Measure.prod_prod Ω ℝ mΩ inferInstance P μ₀₁,
      @Measure.prod_prod Ω ℝ mΩ inferInstance P μ₀₁,
      @Measure.prod_prod Ω ℝ mΩ inferInstance P μ₀₁, measure_univ, measure_univ, one_mul, mul_one,
      mul_comm]
  have h_pit := (ideallyCalibrated_pit_iff hF1'.comap_le hY' hV' hV'_law hV'_ind).mp hF1_cond
  have hZ_eq : (fun p : Ω × ℝ ↦ pitZ (F1' p) (Y' p) (V' p)) = fun p : Ω × ℝ ↦ F1 p.1 (Y p.1) := by
    ext p; exact pitZ_eq_of_continuousAt (continuous_ex3F1 (A p.1) (B p.1) (X p.1)).continuousAt _
  have hLaw' : HasLaw (fun p : Ω × ℝ ↦ F1 p.1 (Y p.1)) μ₀₁ P' :=
    (h_pit.2.1).congr (EventuallyEq.of_eq hZ_eq.symm)
  have hF1Y_meas : Measurable[mΩ] (fun ω ↦ F1 ω (Y ω)) :=
    measurable_eval_cdfFun_uncurry.comp (hF1.prodMk hY)
  have hLaw : HasLaw (fun ω ↦ F1 ω (Y ω)) μ₀₁ P := by
    refine ⟨hF1Y_meas.aemeasurable, ?_⟩
    have h_map : @Measure.map (Ω × ℝ) Ω mΩ' mΩ Prod.fst P' = P := by
      refine Measure.ext fun A hA ↦ ?_
      rw [Measure.map_apply h_fst_mΩ hA, ← prod_univ, Measure.prod_prod, measure_univ, mul_one]
    rw [← h_map, Measure.map_map (mα := mΩ') (mβ := mΩ) hF1Y_meas h_fst_mΩ]
    exact hLaw'.map_eq
  exact ex3_F1Y_not_uniform hA hB hX hY hA_law hB_law hX_law hY_law h_ind hLaw

/-- **Example 6.3 (line 682)**: The subsequence `(F₁, F₃)` is not auto-calibrated for `Y`. -/
theorem ex3_subseq_not_fixedAutoCalibrated {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X Y : Ω → ℝ}
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B)
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    (hA_law : HasLaw A ex3BernoulliHalf P) (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (h_ind : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance]) P) :
    ¬ IsFixedAutoCalibrated Y P
        (fun i : Fin 2 ↦ fun ω ↦ phiCdf.symm (![ex3F1 (A ω) (B ω) (X ω), ex3F3 (Y ω)] i)) := by
  intro h_auto
  let μ : Fin 2 → Ω → ProbabilityMeasure ℝ :=
    fun i ω ↦ phiCdf.symm (![ex3F1 (A ω) (B ω) (X ω), ex3F3 (Y ω)] i)
  have hμ : ∀ i : Fin 2, Measurable[mΩ] (μ i) := fun i ↦ by
    fin_cases i
    · exact phiCdf.symm.measurable.comp (measurable_ex3F1.comp ((hA.prodMk hB).prodMk hX))
    · exact phiCdf.symm.measurable.comp (measurable_ex3F3.comp hY)
  have h_tfae := fixedAutoCalibrated_tfae (P := P) hY hμ
  have h_equiv := h_tfae.out 2 3
  exact ex3_subseq_not_measureMartingale hA hB hX hY hA_law hB_law hX_law hY_law h_ind
    (h_equiv.mp h_auto).1

/-- **Example 6.3 (line 681)**: The triple `(F₁, F₂, F₃)` is not a measure-valued martingale. -/
theorem ex3_not_measureMartingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X Y : Ω → ℝ}
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B)
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    (hA_law : HasLaw A ex3BernoulliHalf P) (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (h_ind : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance]) P) :
    ¬ IsMeasureMartingale P
        (fun i : Fin 3 ↦ fun ω ↦
          phiCdf.symm (![ex3F1 (A ω) (B ω) (X ω), ex3F2 (B ω) (X ω), ex3F3 (Y ω)] i)) := by
  intro h_mart
  let μ : Fin 3 → Ω → ProbabilityMeasure ℝ := fun i ω ↦
    phiCdf.symm (![ex3F1 (A ω) (B ω) (X ω), ex3F2 (B ω) (X ω), ex3F3 (Y ω)] i)
  let μ13 : Fin 2 → Ω → ProbabilityMeasure ℝ :=
    fun i ω ↦ phiCdf.symm (![ex3F1 (A ω) (B ω) (X ω), ex3F3 (Y ω)] i)
  have hμ : ∀ i : Fin 3, Measurable[mΩ] (μ i) := ((isMeasureMartingale_iff P μ).mp h_mart).1
  have hce0 := ((isMeasureMartingale_iff P μ).mp h_mart).2 0 (by decide : (0 : Fin 3).1 + 1 < 3)
  have hce1 := ((isMeasureMartingale_iff P μ).mp h_mart).2 1 (by decide : (1 : Fin 3).1 + 1 < 3)
  have h0_eq : μ13 0 = μ 0 := rfl
  have h_pref0 : prefixSigma μ13 0 = prefixSigma μ 0 := by
    refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
    · have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
      subst hj0; rw [h0_eq]; exact le_prefixSigma μ le_rfl
    · have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
      subst hj0; rw [← h0_eq]; exact le_prefixSigma μ13 le_rfl
  have h_le01 : prefixSigma μ 0 ≤ prefixSigma μ 1 :=
    prefixSigma_mono μ (by decide : (0 : Fin 3) ≤ 1)
  refine ex3_subseq_not_measureMartingale hA hB hX hY hA_law hB_law hX_law hY_law h_ind ?_
  refine (isMeasureMartingale_iff P μ13).mpr
    ⟨fun i ↦ by fin_cases i <;> [exact hμ 0; exact hμ 2], fun i hi ↦ ?_⟩
  have hi0 : i = 0 := Fin.ext (by omega)
  subst hi0
  rw [h_pref0]
  have hce0' := (isCondExpectationProbMeasure_iff _ _ _ _).mp hce0
  have hce1' := (isCondExpectationProbMeasure_iff _ _ _ _).mp hce1
  refine (isCondExpectationProbMeasure_iff _ _ _ _).mpr ⟨h0_eq ▸ hce0'.1, fun E hE ↦ ?_⟩
  have h0_ae := hce0'.2 E hE
  have h1_ae := hce1'.2 E hE
  have h_idx0 : (⟨(0 : Fin 3).1 + 1, by decide⟩ : Fin 3) = 1 := rfl
  have h_idx1 : (⟨(1 : Fin 3).1 + 1, by decide⟩ : Fin 3) = 2 := rfl
  have h_idx13 : (⟨(0 : Fin 2).1 + 1, hi⟩ : Fin 2) = 1 := rfl
  rw [h_idx0] at h0_ae
  rw [h_idx1] at h1_ae
  rw [h_idx13]
  have h_tower : P[P[fun ω ↦ (μ 2 ω : Measure ℝ).real E | prefixSigma μ 1] | prefixSigma μ 0] =ᵐ[P]
      P[fun ω ↦ (μ 2 ω : Measure ℝ).real E | prefixSigma μ 0] :=
    condExp_condExp_of_le h_le01 (prefixSigma_le hμ 1)
  have h_congr := condExp_congr_ae (m := prefixSigma μ 0) h1_ae
  exact h0_ae.trans (h_congr.trans h_tower)

/-- **Example 6.3 (line 681)**: The triple `(F₁, F₂, F₃)` is not auto-calibrated for `Y`. -/
theorem ex3_not_fixedAutoCalibrated {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {A B : Ω → Fin 2} {X Y : Ω → ℝ}
    (hA : Measurable[mΩ] A) (hB : Measurable[mΩ] B)
    (hX : Measurable[mΩ] X) (hY : Measurable[mΩ] Y)
    (hA_law : HasLaw A ex3BernoulliHalf P) (hB_law : HasLaw B ex3BernoulliHalf P)
    (hX_law : HasLaw X ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (hY_law : HasLaw Y ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) P)
    (h_ind : iIndep (m := ![MeasurableSpace.comap A inferInstance,
      MeasurableSpace.comap B inferInstance, MeasurableSpace.comap X inferInstance,
      MeasurableSpace.comap Y inferInstance]) P) :
    ¬ IsFixedAutoCalibrated Y P
        (fun i : Fin 3 ↦ fun ω ↦
          phiCdf.symm (![ex3F1 (A ω) (B ω) (X ω), ex3F2 (B ω) (X ω), ex3F3 (Y ω)] i)) := by
  intro h_auto
  let μ : Fin 3 → Ω → ProbabilityMeasure ℝ := fun i ω ↦
    phiCdf.symm (![ex3F1 (A ω) (B ω) (X ω), ex3F2 (B ω) (X ω), ex3F3 (Y ω)] i)
  have hμ : ∀ i : Fin 3, Measurable[mΩ] (μ i) := fun i ↦ by
    fin_cases i
    · exact phiCdf.symm.measurable.comp (measurable_ex3F1.comp ((hA.prodMk hB).prodMk hX))
    · exact phiCdf.symm.measurable.comp (measurable_ex3F2.comp (hB.prodMk hX))
    · exact phiCdf.symm.measurable.comp (measurable_ex3F3.comp hY)
  have h_tfae := fixedAutoCalibrated_tfae (P := P) hY hμ
  have h_equiv := h_tfae.out 2 3
  exact ex3_not_measureMartingale hA hB hX hY hA_law hB_law hX_law hY_law h_ind
    (h_equiv.mp h_auto).1

end Papers.arxiv_2606_31621
