module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Ivanchenko, Rostyslav Yamnenko,
   "Dunnett's and Tukey's procedures under mixed model covariance structures: dimensional
   reduction of multivariate-t integrals", arXiv:2610.26115v1, https://arxiv.org/abs/2610.26115v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26115.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.ChiSquared.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Conditional Reduction and Product-Loading Specializations (`arXiv:2610.26115`)

Formalizes Proposition 4 (`prop:cond`, `eq:cond-general`, `eq:6`, `eq:7`), its dimensional
reductions to product-loading (`eq:mvt-lambda`, `eq:reduced-lambda`), equicorrelated
(`eq:reduced-one`, `eq:reduced`), and balanced mixed-model (`eq:mm-one`, `eq:mm-two`)
integrals, together with the known-variance and split-plot integral definitions (`eq:mm-cross`,
`eq:mm-cond-one`, `eq:mm-cond-two`, `eq:mm-blocks`, `eq:tukey-blocks`).
-/

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2610_26115

public section

/-- Known-variance (`w = 1`) `(p + 1 + q)`-dimensional integral for two-sided split-plot
simple-effect Dunnett contrasts (`eq:mm-cross`). -/
noncomputable def splitPlotKnownVarTwoSided (p q : ℕ) (ρY d'' : ℝ) : ℝ :=
  ∫ u : Fin (p + 1) → ℝ, ∫ v0 : Fin q → ℝ,
    (∏ i : Fin p, ∏ j : Fin q,
      (stdNormalCDF (v0 j - √ρY * (u i.succ - u 0) / √(1 - ρY) +
          d'' * √2 / √(1 - ρY)) -
        stdNormalCDF (v0 j - √ρY * (u i.succ - u 0) / √(1 - ρY) -
          d'' * √2 / √(1 - ρY)))) *
      (∏ m : Fin (p + 1), stdNormalPDF (u m)) *
      (∏ j : Fin q, stdNormalPDF (v0 j))

/-- Estimated-scale split-plot simple-effect Dunnett integral (`eq:mm-cross` mixed over
`chiSqScalePDF ν`). -/
noncomputable def splitPlotTwoSidedIntegral (p q : ℕ) (ρY ν d'' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ),
    (∫ u : Fin (p + 1) → ℝ, ∫ v0 : Fin q → ℝ,
      (∏ i : Fin p, ∏ j : Fin q,
        (stdNormalCDF (v0 j - √ρY * (u i.succ - u 0) / √(1 - ρY) +
            d'' * w * √2 / √(1 - ρY)) -
          stdNormalCDF (v0 j - √ρY * (u i.succ - u 0) / √(1 - ρY) -
            d'' * w * √2 / √(1 - ρY)))) *
        (∏ m : Fin (p + 1), stdNormalPDF (u m)) *
        (∏ j : Fin q, stdNormalPDF (v0 j))) *
      chiSqScalePDF ν w

/-- Known-variance (`w = 1`) single-slice balanced mixed-model one-sided Dunnett integral
(`eq:mm-cond-one`). -/
noncomputable def mixedModelKnownVarOneSided (q : ℕ) (d' : ℝ) : ℝ :=
  ∫ v : ℝ, (stdNormalCDF (v + d' * √2)) ^ q * stdNormalPDF v

/-- Known-variance (`w = 1`) single-slice balanced mixed-model two-sided Dunnett integral
(`eq:mm-cond-two`). -/
noncomputable def mixedModelKnownVarTwoSided (q : ℕ) (d'' : ℝ) : ℝ :=
  ∫ v : ℝ, (stdNormalCDF (v + d'' * √2) - stdNormalCDF (v - d'' * √2)) ^ q * stdNormalPDF v

/-- Known-variance (`w = 1`) `N`-way one-sided Dunnett block coverage across `K` independent
slices (`eq:mm-blocks` one-sided at `w = 1`). -/
noncomputable def nWayDunnettKnownVarOneSided (K q : ℕ) (d' : ℝ) : ℝ :=
  (mixedModelKnownVarOneSided q d') ^ K

/-- Known-variance (`w = 1`) `N`-way two-sided Dunnett block coverage across `K` independent
slices (`eq:mm-blocks` at `w = 1`). -/
noncomputable def nWayDunnettKnownVarTwoSided (K q : ℕ) (d'' : ℝ) : ℝ :=
  (mixedModelKnownVarTwoSided q d'') ^ K

/-- Known-variance (`w = 1`) `N`-way Tukey studentized-range block coverage across `K`
independent slices (`eq:tukey-blocks` at `w = 1`). -/
noncomputable def nWayTukeyKnownVar (K k : ℕ) (dT : ℝ) : ℝ :=
  (pearsonHartleyIntegral k (dT * √2)) ^ K

theorem splitPlotKnownVarTwoSided_def (p q : ℕ) (ρY d'' : ℝ) :
    splitPlotKnownVarTwoSided p q ρY d'' =
      ∫ u : Fin (p + 1) → ℝ, ∫ v0 : Fin q → ℝ,
        (∏ i : Fin p, ∏ j : Fin q,
          (stdNormalCDF (v0 j - √ρY * (u i.succ - u 0) / √(1 - ρY) +
              d'' * √2 / √(1 - ρY)) -
            stdNormalCDF (v0 j - √ρY * (u i.succ - u 0) / √(1 - ρY) -
              d'' * √2 / √(1 - ρY)))) *
          (∏ m : Fin (p + 1), stdNormalPDF (u m)) *
          (∏ j : Fin q, stdNormalPDF (v0 j)) := by
  unfold splitPlotKnownVarTwoSided
  rfl

theorem splitPlotTwoSidedIntegral_def (p q : ℕ) (ρY ν d'' : ℝ) :
    splitPlotTwoSidedIntegral p q ρY ν d'' =
      ∫ w in Ioi (0 : ℝ),
        (∫ u : Fin (p + 1) → ℝ, ∫ v0 : Fin q → ℝ,
          (∏ i : Fin p, ∏ j : Fin q,
            (stdNormalCDF (v0 j - √ρY * (u i.succ - u 0) / √(1 - ρY) +
                d'' * w * √2 / √(1 - ρY)) -
              stdNormalCDF (v0 j - √ρY * (u i.succ - u 0) / √(1 - ρY) -
                d'' * w * √2 / √(1 - ρY)))) *
            (∏ m : Fin (p + 1), stdNormalPDF (u m)) *
            (∏ j : Fin q, stdNormalPDF (v0 j))) *
          chiSqScalePDF ν w := by
  unfold splitPlotTwoSidedIntegral
  rfl

theorem mixedModelKnownVarOneSided_def (q : ℕ) (d' : ℝ) :
    mixedModelKnownVarOneSided q d' =
      ∫ v : ℝ, (stdNormalCDF (v + d' * √2)) ^ q * stdNormalPDF v := by
  unfold mixedModelKnownVarOneSided
  rfl

theorem mixedModelKnownVarTwoSided_def (q : ℕ) (d'' : ℝ) :
    mixedModelKnownVarTwoSided q d'' =
      ∫ v : ℝ,
        (stdNormalCDF (v + d'' * √2) - stdNormalCDF (v - d'' * √2)) ^ q * stdNormalPDF v := by
  unfold mixedModelKnownVarTwoSided
  rfl

theorem nWayDunnettKnownVarOneSided_def (K q : ℕ) (d' : ℝ) :
    nWayDunnettKnownVarOneSided K q d' = (mixedModelKnownVarOneSided q d') ^ K := by
  unfold nWayDunnettKnownVarOneSided
  rfl

theorem nWayDunnettKnownVarTwoSided_def (K q : ℕ) (d'' : ℝ) :
    nWayDunnettKnownVarTwoSided K q d'' = (mixedModelKnownVarTwoSided q d'') ^ K := by
  unfold nWayDunnettKnownVarTwoSided
  rfl

theorem nWayTukeyKnownVar_def (K k : ℕ) (dT : ℝ) :
    nWayTukeyKnownVar K k dT = (pearsonHartleyIntegral k (dT * √2)) ^ K := by
  unfold nWayTukeyKnownVar
  rfl

/-! ### Section 1: Conditional Reduction (`prop:cond`, `eq:cond-general`, `eq:6`, `eq:7`) -/

private lemma gaussianReal_zero_one_real_singleton (u : ℝ) :
    (gaussianReal 0 1).real {u} = 0 := by
  have h := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
    (le_refl u) (s := {u}) (by simp) (by simp)
  simpa using h

private lemma gaussianReal_zero_one_real_Iio (u : ℝ) :
    (gaussianReal 0 1).real (Iio u) = stdNormalCDF u := by
  rw [stdNormalCDF_def, cdf_eq_real, ← Iio_union_right,
    measureReal_union (disjoint_singleton_right.mpr (lt_irrefl u)) (measurableSet_singleton u),
    gaussianReal_zero_one_real_singleton, add_zero]

private lemma gaussianReal_zero_one_real_Ioo_of_le {l r : ℝ} (hlr : l ≤ r) :
    (gaussianReal 0 1).real (Ioo l r) = stdNormalCDF r - stdNormalCDF l := by
  rw [stdNormalCDF_def, stdNormalCDF_def]
  have h := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hlr
    Subset.rfl Ioo_subset_Icc_self
  simpa only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one] using h

private lemma indicator_forall_mem_eq_prod {ι : Type*} [Fintype ι] (S : ι → Set ℝ) (y : ι → ℝ) :
    Set.indicator {y' : ι → ℝ | ∀ i, y' i ∈ S i} (fun _ ↦ (1 : ℝ)) y =
      ∏ i : ι, (S i).indicator (fun _ ↦ (1 : ℝ)) (y i) := by
  classical
  by_cases h : ∀ i, y i ∈ S i
  · rw [Set.indicator_of_mem h]
    symm
    exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (h i) (fun _ ↦ (1 : ℝ))
  · rw [Set.indicator_of_notMem h]
    push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ (fun _ ↦ (1 : ℝ)))

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma condExp_prod_indicator_of_indepFun
    {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {s : Ω → ℝ} (hs : Measurable s)
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    {η : Fin p → Ω → ℝ} (hη_indep : iIndepFun η P)
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ η i ω) (fun ω ↦ (ξ ω, s ω)) P)
    (I : Fin p → Ξ × ℝ → Set ℝ)
    (hI_meas : ∀ i, MeasurableSet {q : (Ξ × ℝ) × ℝ | q.2 ∈ I i q.1}) :
    P[fun ω ↦ ∏ i : Fin p, (I i (ξ ω, s ω)).indicator (fun _ ↦ (1 : ℝ)) (η i ω) |
        MeasurableSpace.comap (fun ω ↦ (ξ ω, s ω)) inferInstance] =ᵐ[P]
      fun ω ↦ ∏ i : Fin p, (gaussianReal 0 1).real (I i (ξ ω, s ω)) := by
  have hmξs_le : MeasurableSpace.comap (fun ω ↦ (ξ ω, s ω)) inferInstance ≤ mΩ :=
    (hξ.prodMk hs).comap_le
  have hη_aem : ∀ i, AEMeasurable (η i) P := fun i ↦ (hη_law i).aemeasurable
  have hη_vec_aem : AEMeasurable (fun ω i ↦ η i ω) P := AEMeasurable.of_eval hη_aem
  have hξs_meas : Measurable (fun ω ↦ (ξ ω, s ω)) := hξ.prodMk hs
  have hmap_η : P.map (fun ω i ↦ η i ω) = Measure.pi fun _ : Fin p ↦ gaussianReal 0 1 := by
    rw [iIndepFun_iff_map_fun_eq_pi_map hη_aem] at hη_indep
    rw [hη_indep]
    simp_rw [(hη_law _).map_eq]
  have hmap_prod : P.map (fun ω ↦ ((ξ ω, s ω), fun i ↦ η i ω)) =
      (P.map (fun ω ↦ (ξ ω, s ω))).prod (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) := by
    rw [← hmap_η, ← indepFun_iff_map_prod_eq_prod_map_map hξs_meas.aemeasurable hη_vec_aem]
    exact hindep.symm
  let Φ : (Ξ × ℝ) × (Fin p → ℝ) → ℝ := fun z ↦
    ∏ i : Fin p, (I i z.1).indicator (fun _ ↦ (1 : ℝ)) (z.2 i)
  have hΦ_meas : Measurable Φ := by
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    have hmap_i : Measurable (fun z : (Ξ × ℝ) × (Fin p → ℝ) ↦ (z.1, z.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_const.indicator (hI_meas i)).comp hmap_i
  have hΦ_bound : ∀ z, ‖Φ z‖ ≤ 1 := fun z ↦ by
    have hnn : 0 ≤ Φ z := Finset.prod_nonneg fun i _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rw [Real.norm_of_nonneg hnn]
    refine finset_prod_le_one Finset.univ
      (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) fun i _ ↦ ?_
    by_cases h : z.2 i ∈ I i z.1 <;> simp [h]
  let G : Ξ × ℝ → ℝ := fun q ↦ ∏ i : Fin p, (gaussianReal 0 1).real (I i q)
  have hG_meas : Measurable G := by
    refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
    have h_eq : (fun q : Ξ × ℝ ↦ (gaussianReal 0 1).real (I i q)) =
        fun q ↦ ∫ y : ℝ, Function.uncurry (fun q' y' ↦ (I i q').indicator (fun _ ↦ (1 : ℝ)) y')
          (q, y) ∂gaussianReal 0 1 := by
      ext q
      dsimp only [Function.uncurry_apply_pair]
      have hIq : MeasurableSet (I i q) :=
        (hI_meas i).preimage (measurable_const.prodMk measurable_id)
      rw [integral_indicator hIq]
      simp
    rw [h_eq]
    have hunc : StronglyMeasurable
        (Function.uncurry (fun q' y' ↦ (I i q').indicator (fun _ ↦ (1 : ℝ)) y')) :=
      (measurable_const.indicator (hI_meas i)).stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_right hunc).measurable
  have hG_bound : ∀ q, ‖G q‖ ≤ 1 := fun q ↦ by
    have hnn : 0 ≤ G q := Finset.prod_nonneg fun i _ ↦ measureReal_nonneg
    rw [Real.norm_of_nonneg hnn]
    exact finset_prod_le_one Finset.univ (fun i _ ↦ measureReal_nonneg) fun i _ ↦
      (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])
  have hf_int : Integrable (fun ω ↦ Φ ((ξ ω, s ω), fun i ↦ η i ω)) P :=
    Integrable.of_bound
      (hΦ_meas.comp_aemeasurable (hξs_meas.aemeasurable.prodMk hη_vec_aem)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ hΦ_bound _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmξs_le hf_int ?_ ?_ ?_).symm
  · intro S _ _
    exact (Integrable.of_bound (hG_meas.comp hξs_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ hG_bound _)).integrableOn
  · intro S hS _
    rcases hS with ⟨B, hB, rfl⟩
    let Ψ : (Ξ × ℝ) × (Fin p → ℝ) → ℝ := fun z ↦
      B.indicator (fun _ ↦ (1 : ℝ)) z.1 * Φ z
    have hΨ_meas : Measurable Ψ :=
      ((measurable_const.indicator hB).comp measurable_fst).mul hΦ_meas
    have hΨ_int : Integrable Ψ
        ((P.map (fun ω ↦ (ξ ω, s ω))).prod (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)) := by
      refine Integrable.of_bound hΨ_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul]
      have h1 : ‖B.indicator (fun _ ↦ (1 : ℝ)) z.1‖ ≤ 1 := by
        by_cases hz1 : z.1 ∈ B <;> simp [hz1]
      nlinarith [norm_nonneg (Φ z), hΦ_bound z]
    have h_lhs : ∫ ω in (fun ω ↦ (ξ ω, s ω)) ⁻¹' B, Φ ((ξ ω, s ω), fun i ↦ η i ω) ∂P =
        ∫ z, Ψ z ∂((P.map (fun ω ↦ (ξ ω, s ω))).prod
          (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)) := by
      rw [← integral_indicator (hξs_meas hB)]
      have h_eq_comp :
          (fun ω ↦ ((fun ω' ↦ (ξ ω', s ω')) ⁻¹' B).indicator
            (fun ω' ↦ Φ ((ξ ω', s ω'), fun i ↦ η i ω')) ω) =
          fun ω ↦ Ψ ((ξ ω, s ω), fun i ↦ η i ω) := by
        ext ω
        by_cases hω : (ξ ω, s ω) ∈ B <;> simp [Ψ, hω]
      rw [h_eq_comp, ← hmap_prod,
        integral_map (hξs_meas.aemeasurable.prodMk hη_vec_aem) hΨ_meas.aestronglyMeasurable]
    have h_rhs : ∫ ω in (fun ω ↦ (ξ ω, s ω)) ⁻¹' B, G (ξ ω, s ω) ∂P =
        ∫ z, Ψ z ∂((P.map (fun ω ↦ (ξ ω, s ω))).prod
          (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)) := by
      rw [integral_prod Ψ hΨ_int]
      have h_inner : ∀ q : Ξ × ℝ,
          ∫ y : Fin p → ℝ, Ψ (q, y) ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) =
            B.indicator (fun _ ↦ (1 : ℝ)) q * G q := by
        intro q
        simp only [Ψ, integral_const_mul]
        congr 1
        dsimp only [Φ, G]
        rw [integral_fintype_prod_eq_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hIq : MeasurableSet (I i q) :=
          (hI_meas i).preimage (measurable_const.prodMk measurable_id)
        rw [integral_indicator hIq]
        simp
      simp_rw [h_inner]
      rw [← integral_indicator (hξs_meas hB)]
      have h_eq2 :
          (fun ω ↦ ((fun ω' ↦ (ξ ω', s ω')) ⁻¹' B).indicator (fun ω' ↦ G (ξ ω', s ω')) ω) =
          fun ω ↦ (fun q ↦ B.indicator (fun _ ↦ (1 : ℝ)) q * G q) (ξ ω, s ω) := by
        ext ω
        by_cases hω : (ξ ω, s ω) ∈ B <;> simp [hω]
      rw [h_eq2]
      exact (integral_map hξs_meas.aemeasurable
        (((measurable_const.indicator hB).mul hG_meas).aestronglyMeasurable)).symm
    exact h_rhs.trans h_lhs.symm
  · exact (hG_meas.comp (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable

/-- **Proposition 4 (`prop:cond`, `eq:cond-general` one-sided)**:
Conditioning on `(ξ, s)` factors the joint one-sided event `{∀ i, z i < d' * s}` into a
product of univariate standard normal CDFs when `z i / σ = a i ξ + c i * η i` with `η`
independent standard normal and independent of `(ξ, s)`. -/
theorem condExp_indicator_lt_mul_of_indepFun
    {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {σ d' : ℝ} (hσ : 0 < σ)
    {z : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s)
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    {a : Fin p → Ξ → ℝ} (ha : ∀ i, Measurable (a i))
    {c : Fin p → ℝ} (hc : ∀ i, 0 < c i)
    {η : Fin p → Ω → ℝ} (hη_indep : iIndepFun η P)
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ η i ω) (fun ω ↦ (ξ ω, s ω)) P)
    (hz : ∀ i ω, z i ω / σ = a i (ξ ω) + c i * η i ω) :
    P[Set.indicator {ω | ∀ i, z i ω < d' * s ω} (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun ω ↦ (ξ ω, s ω)) inferInstance] =ᵐ[P]
      fun ω ↦ ∏ i : Fin p, stdNormalCDF ((d' * (s ω / σ) - a i (ξ ω)) / c i) := by
  let u : Fin p → Ξ × ℝ → ℝ := fun i q ↦ (d' * (q.2 / σ) - a i q.1) / c i
  have hu_meas : ∀ i, Measurable (u i) := fun i ↦ by dsimp [u]; fun_prop
  have h_ev : Set.indicator {ω | ∀ i, z i ω < d' * s ω} (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ ∏ i : Fin p, (Iio (u i (ξ ω, s ω))).indicator (fun _ ↦ (1 : ℝ)) (η i ω) := by
    ext ω
    have h_set : ({ω' | ∀ i, z i ω' < d' * s ω'} : Set Ω) =
        {ω' | ∀ i, η i ω' ∈ Iio (u i (ξ ω', s ω'))} := by
      ext ω'
      simp only [Set.mem_ofPred_eq]
      refine forall_congr' fun i ↦ ?_
      rw [← div_lt_div_iff_of_pos_right hσ, hz i ω', mul_div_assoc]
      simp only [mem_Iio, u, lt_div_iff₀ (hc i)]
      constructor <;> intro h <;> linarith
    rw [h_set]
    exact indicator_forall_mem_eq_prod (fun i ↦ Iio (u i (ξ ω, s ω))) (fun i ↦ η i ω)
  rw [h_ev]
  have h := condExp_prod_indicator_of_indepFun hs hξ hη_indep hη_law hindep
    (fun i q ↦ Iio (u i q))
    (fun i ↦ measurableSet_lt measurable_snd ((hu_meas i).comp measurable_fst))
  refine h.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [u, gaussianReal_zero_one_real_Iio]

/-- **Proposition 4 (`prop:cond`, `eq:cond-general` two-sided)**:
Conditioning on `(ξ, s)` factors the joint two-sided event `{∀ i, |z i| < d'' * s}` into a
product of univariate standard normal interval probabilities for `d'' ≥ 0` and `s > 0`. -/
theorem condExp_indicator_abs_lt_mul_of_indepFun
    {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {σ d'' : ℝ} (hσ : 0 < σ) (hd'' : 0 ≤ d'')
    {z : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    {a : Fin p → Ξ → ℝ} (ha : ∀ i, Measurable (a i))
    {c : Fin p → ℝ} (hc : ∀ i, 0 < c i)
    {η : Fin p → Ω → ℝ} (hη_indep : iIndepFun η P)
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ η i ω) (fun ω ↦ (ξ ω, s ω)) P)
    (hz : ∀ i ω, z i ω / σ = a i (ξ ω) + c i * η i ω) :
    P[Set.indicator {ω | ∀ i, |z i ω| < d'' * s ω} (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap (fun ω ↦ (ξ ω, s ω)) inferInstance] =ᵐ[P]
      fun ω ↦ ∏ i : Fin p,
        (stdNormalCDF ((d'' * (s ω / σ) - a i (ξ ω)) / c i) -
          stdNormalCDF ((-d'' * (s ω / σ) - a i (ξ ω)) / c i)) := by
  let l : Fin p → Ξ × ℝ → ℝ := fun i q ↦ (-d'' * (q.2 / σ) - a i q.1) / c i
  let r : Fin p → Ξ × ℝ → ℝ := fun i q ↦ (d'' * (q.2 / σ) - a i q.1) / c i
  have hl_meas : ∀ i, Measurable (l i) := fun i ↦ by dsimp [l]; fun_prop
  have hr_meas : ∀ i, Measurable (r i) := fun i ↦ by dsimp [r]; fun_prop
  have h_ev : Set.indicator {ω | ∀ i, |z i ω| < d'' * s ω} (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ ∏ i : Fin p,
        (Ioo (l i (ξ ω, s ω)) (r i (ξ ω, s ω))).indicator (fun _ ↦ (1 : ℝ)) (η i ω) := by
    ext ω
    have h_set : ({ω' | ∀ i, |z i ω'| < d'' * s ω'} : Set Ω) =
        {ω' | ∀ i, η i ω' ∈ Ioo (l i (ξ ω', s ω')) (r i (ξ ω', s ω'))} := by
      ext ω'
      simp only [Set.mem_ofPred_eq, abs_lt, mem_Ioo]
      refine forall_congr' fun i ↦ ?_
      have h1 : -(d'' * s ω') < z i ω' ↔ l i (ξ ω', s ω') < η i ω' := by
        rw [← div_lt_div_iff_of_pos_right hσ, hz i ω']
        simp only [l, div_lt_iff₀ (hc i)]
        have hmul : -(d'' * s ω') / σ = -d'' * (s ω' / σ) := by ring
        rw [hmul]
        constructor <;> intro h <;> linarith
      have h2 : z i ω' < d'' * s ω' ↔ η i ω' < r i (ξ ω', s ω') := by
        rw [← div_lt_div_iff_of_pos_right hσ, hz i ω', mul_div_assoc]
        simp only [r, lt_div_iff₀ (hc i)]
        constructor <;> intro h <;> linarith
      exact and_congr h1 h2
    rw [h_set]
    exact indicator_forall_mem_eq_prod
      (fun i ↦ Ioo (l i (ξ ω, s ω)) (r i (ξ ω, s ω))) (fun i ↦ η i ω)
  rw [h_ev]
  have h := condExp_prod_indicator_of_indepFun hs hξ hη_indep hη_law hindep
    (fun i q ↦ Ioo (l i q) (r i q))
    (fun i ↦ (measurableSet_lt ((hl_meas i).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((hr_meas i).comp measurable_fst)))
  refine h.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hlr : l i (ξ ω, s ω) ≤ r i (ξ ω, s ω) := by
    dsimp [l, r]
    refine div_le_div_of_nonneg_right ?_ (hc i).le
    have hsw : 0 ≤ d'' * (s ω / σ) := mul_nonneg hd'' (div_nonneg (hs_pos ω).le hσ.le)
    linarith
  exact gaussianReal_zero_one_real_Ioo_of_le hlr

/-- **Proposition 4 (unconditional independence, lines 1203–1204)**:
When `s` is also independent of `ξ`, `s` is independent of the contrast vector `z`. -/
theorem indepFun_scale_contrast_of_indepFun
    {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {z : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s)
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    {a : Fin p → Ξ → ℝ} (ha : ∀ i, Measurable (a i))
    {c : Fin p → ℝ}
    {η : Fin p → Ω → ℝ}
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ η i ω) (fun ω ↦ (ξ ω, s ω)) P)
    (hsξ : IndepFun s ξ P)
    (hz : ∀ i ω, z i ω / σ = a i (ξ ω) + c i * η i ω) :
    IndepFun s (fun ω i ↦ z i ω) P := by
  have hη_aem : ∀ i, AEMeasurable (η i) P := fun i ↦ (hη_law i).aemeasurable
  have hη_vec_aem : AEMeasurable (fun ω i ↦ η i ω) P := AEMeasurable.of_eval hη_aem
  have hξs_meas : Measurable (fun ω ↦ (ξ ω, s ω)) := hξ.prodMk hs
  have hξη_aem : AEMeasurable (fun ω ↦ (ξ ω, fun i ↦ η i ω)) P :=
    hξ.aemeasurable.prodMk hη_vec_aem
  have hs_ξη : IndepFun s (fun ω ↦ (ξ ω, fun i ↦ η i ω)) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A E hA hE
    let C : Set (Set (Ξ × (Fin p → ℝ))) :=
      image2 (fun x1 x2 ↦ x1 ×ˢ x2) {S | MeasurableSet S} {T | MeasurableSet T}
    have hC_gen : (inferInstance : MeasurableSpace (Ξ × (Fin p → ℝ))) =
        MeasurableSpace.generateFrom C := generateFrom_prod.symm
    have hC_pi : IsPiSystem C := isPiSystem_prod
    let μ₁ : Measure (Ξ × (Fin p → ℝ)) :=
      (P.restrict (s ⁻¹' A)).map (fun ω ↦ (ξ ω, fun i ↦ η i ω))
    let μ₂ : Measure (Ξ × (Fin p → ℝ)) :=
      P (s ⁻¹' A) • P.map (fun ω ↦ (ξ ω, fun i ↦ η i ω))
    have h_rect : ∀ M ∈ C, μ₁ M = μ₂ M := by
      rintro _ ⟨S, hS, T, hT, rfl⟩
      have hST : MeasurableSet (S ×ˢ T) := hS.prod hT
      have h1 : μ₁ (S ×ˢ T) =
          P ((fun ω ↦ (ξ ω, s ω)) ⁻¹' (S ×ˢ A) ∩ (fun ω i ↦ η i ω) ⁻¹' T) := by
        dsimp only [μ₁]
        rw [Measure.map_apply_of_aemeasurable hξη_aem.restrict hST,
          Measure.restrict_apply' (hs hA)]
        congr 1 with ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
        tauto
      have h2 : P ((fun ω ↦ (ξ ω, s ω)) ⁻¹' (S ×ˢ A) ∩ (fun ω i ↦ η i ω) ⁻¹' T) =
          P (s ⁻¹' A) * P (ξ ⁻¹' S) * P ((fun ω i ↦ η i ω) ⁻¹' T) := by
        rw [hindep.symm.measure_inter_preimage_eq_mul (S ×ˢ A) T (hS.prod hA) hT]
        have hSA : (fun ω ↦ (ξ ω, s ω)) ⁻¹' (S ×ˢ A) = s ⁻¹' A ∩ ξ ⁻¹' S := by
          ext ω; simp [and_comm]
        rw [hSA, hsξ.measure_inter_preimage_eq_mul A S hA hS]
      have h3 : P.map (fun ω ↦ (ξ ω, fun i ↦ η i ω)) (S ×ˢ T) =
          P (ξ ⁻¹' S) * P ((fun ω i ↦ η i ω) ⁻¹' T) := by
        rw [Measure.map_apply_of_aemeasurable hξη_aem hST]
        have hSu : (fun ω ↦ (ξ ω, fun i ↦ η i ω)) ⁻¹' (S ×ˢ T) =
            (fun ω ↦ (ξ ω, s ω)) ⁻¹' (S ×ˢ univ) ∩ (fun ω i ↦ η i ω) ⁻¹' T := by
          ext ω; simp
        rw [hSu, hindep.symm.measure_inter_preimage_eq_mul (S ×ˢ univ) T
          (hS.prod MeasurableSet.univ) hT]
        have hSu' : (fun ω ↦ (ξ ω, s ω)) ⁻¹' (S ×ˢ univ) = ξ ⁻¹' S := by
          ext ω; simp
        rw [hSu']
      simp only [μ₂, smul_apply, smul_eq_mul, h1, h2, h3, mul_assoc]
    have h_univ : μ₁ univ = μ₂ univ := by
      have huniv_mem : (univ : Set (Ξ × (Fin p → ℝ))) ∈ C :=
        ⟨univ, by simp, univ, by simp, univ_prod_univ⟩
      exact h_rect univ huniv_mem
    have hμ_eq := ext_of_generate_finite C hC_gen hC_pi h_rect h_univ
    have hE_eq := congrArg (fun m ↦ m E) hμ_eq
    simp only [μ₁, μ₂, Measure.map_apply_of_aemeasurable hξη_aem.restrict hE,
      Measure.map_apply_of_aemeasurable hξη_aem hE,
      Measure.restrict_apply' (hs hA), smul_apply, smul_eq_mul] at hE_eq
    rwa [Set.inter_comm] at hE_eq
  let φ : Ξ × (Fin p → ℝ) → (Fin p → ℝ) := fun q i ↦ σ * (a i q.1 + c i * q.2 i)
  have hφ_meas : Measurable φ :=
    Measurable.of_eval fun i ↦
      measurable_const.mul
        (((ha i).comp measurable_fst).add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)))
  have hz_eq : (fun ω i ↦ z i ω) = φ ∘ (fun ω ↦ (ξ ω, fun i ↦ η i ω)) := by
    ext ω i
    simp [φ, ← hz i ω, mul_div_cancel₀ _ hσ.ne']
  rw [hz_eq]
  exact hs_ξη.comp measurable_id hφ_meas

private lemma measureReal_eq_integral_indicator_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {S : Set Ω} (hS : NullMeasurableSet S P) :
    P.real S = ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
  rcases hS with ⟨T, hT, hae⟩
  rw [measureReal_congr hae, ← integral_indicator_one hT]
  refine integral_congr_ae ?_
  filter_upwards [hae] with ω hω
  by_cases h : ω ∈ S
  · have h' : ω ∈ T := hω.mp h
    simp [h, h']
  · have h' : ω ∉ T := fun hm ↦ h (hω.mpr hm)
    simp [h, h']

private lemma aemeasurable_of_div_sigma_eq
    {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} {p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {z : Fin p → Ω → ℝ} {ξ : Ω → Ξ} (hξ : Measurable ξ)
    {a : Fin p → Ξ → ℝ} (ha : ∀ i, Measurable (a i))
    {c : Fin p → ℝ} {η : Fin p → Ω → ℝ}
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (hz : ∀ i ω, z i ω / σ = a i (ξ ω) + c i * η i ω) :
    ∀ i, AEMeasurable (z i) P := fun i ↦ by
  have : z i = fun ω ↦ σ * (a i (ξ ω) + c i * η i ω) := by
    ext ω; rw [← hz i ω, mul_div_cancel₀ _ hσ.ne']
  rw [this]
  have hm : AEMeasurable (fun ω ↦ σ * a i (ξ ω) + σ * c i * η i ω) P :=
    (((ha i).comp hξ).aemeasurable.const_mul σ).add
      ((hη_law i).aemeasurable.const_mul (σ * c i))
  exact hm.congr (Filter.Eventually.of_forall fun ω ↦ by ring)

/-- **Proposition 4 (unconditional one-sided probability)**:
Integrating the conditional product of Proposition 4 over `(ξ, s)` gives the unconditional
joint probability `P(∀ i, z i < d' * s)`. -/
theorem prob_forall_lt_mul_eq_integral
    {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {σ d' : ℝ} (hσ : 0 < σ)
    {z : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s)
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    {a : Fin p → Ξ → ℝ} (ha : ∀ i, Measurable (a i))
    {c : Fin p → ℝ} (hc : ∀ i, 0 < c i)
    {η : Fin p → Ω → ℝ} (hη_indep : iIndepFun η P)
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ η i ω) (fun ω ↦ (ξ ω, s ω)) P)
    (hz : ∀ i ω, z i ω / σ = a i (ξ ω) + c i * η i ω) :
    P.real {ω | ∀ i, z i ω < d' * s ω} =
      ∫ ω, (∏ i : Fin p, stdNormalCDF ((d' * (s ω / σ) - a i (ξ ω)) / c i)) ∂P := by
  have hmξs_le : MeasurableSpace.comap (fun ω ↦ (ξ ω, s ω)) inferInstance ≤ mΩ :=
    (hξ.prodMk hs).comap_le
  have hzi_aem := aemeasurable_of_div_sigma_eq hσ hξ ha hη_law hz
  have hmeas_set : NullMeasurableSet {ω | ∀ i, z i ω < d' * s ω} P := by
    have heq : {ω | ∀ i, z i ω < d' * s ω} = ⋂ i : Fin p, {ω | z i ω < d' * s ω} := by
      ext ω; simp
    rw [heq]
    refine NullMeasurableSet.iInter fun i ↦ ?_
    exact nullMeasurableSet_lt (hzi_aem i) (hs.aemeasurable.const_mul d')
  rw [measureReal_eq_integral_indicator_one hmeas_set, ← integral_condExp hmξs_le]
  exact integral_congr_ae
    (condExp_indicator_lt_mul_of_indepFun hσ hs hξ ha hc hη_indep hη_law hindep hz)

/-- **Proposition 4 (unconditional two-sided probability)**:
Integrating the two-sided conditional product of Proposition 4 over `(ξ, s)` gives the
unconditional joint probability `P(∀ i, |z i| < d'' * s)`. -/
theorem prob_forall_abs_lt_mul_eq_integral
    {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {σ d'' : ℝ} (hσ : 0 < σ) (hd'' : 0 ≤ d'')
    {z : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    {a : Fin p → Ξ → ℝ} (ha : ∀ i, Measurable (a i))
    {c : Fin p → ℝ} (hc : ∀ i, 0 < c i)
    {η : Fin p → Ω → ℝ} (hη_indep : iIndepFun η P)
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ η i ω) (fun ω ↦ (ξ ω, s ω)) P)
    (hz : ∀ i ω, z i ω / σ = a i (ξ ω) + c i * η i ω) :
    P.real {ω | ∀ i, |z i ω| < d'' * s ω} =
      ∫ ω, (∏ i : Fin p,
        (stdNormalCDF ((d'' * (s ω / σ) - a i (ξ ω)) / c i) -
          stdNormalCDF ((-d'' * (s ω / σ) - a i (ξ ω)) / c i))) ∂P := by
  have hmξs_le : MeasurableSpace.comap (fun ω ↦ (ξ ω, s ω)) inferInstance ≤ mΩ :=
    (hξ.prodMk hs).comap_le
  have hzi_aem := aemeasurable_of_div_sigma_eq hσ hξ ha hη_law hz
  have hmeas_set : NullMeasurableSet {ω | ∀ i, |z i ω| < d'' * s ω} P := by
    have heq : {ω | ∀ i, |z i ω| < d'' * s ω} = ⋂ i : Fin p, {ω | |z i ω| < d'' * s ω} := by
      ext ω; simp
    rw [heq]
    refine NullMeasurableSet.iInter fun i ↦ ?_
    exact nullMeasurableSet_lt (hzi_aem i).norm (hs.aemeasurable.const_mul d'')
  rw [measureReal_eq_integral_indicator_one hmeas_set, ← integral_condExp hmξs_le]
  exact integral_congr_ae
    (condExp_indicator_abs_lt_mul_of_indepFun hσ hd'' hs hs_pos hξ ha hc hη_indep hη_law hindep hz)

private lemma prob_forall_lt_mul_eq_scaleMixture_of_indepFun
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {d' : ℝ}
    {z : Fin p → Ω → ℝ} (hz_aem : ∀ i, AEMeasurable (z i) P)
    {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    [HasPDF s P volume]
    (hsz : IndepFun s (fun ω i ↦ z i ω) P) :
    P.real {ω | ∀ i, z i ω < d' * s ω} =
      ∫ r in Ioi (0 : ℝ), P.real {ω | ∀ i, z i ω < d' * r} * (pdf s P volume r).toReal := by
  have hz_vec_aem : AEMeasurable (fun ω i ↦ z i ω) P := AEMeasurable.of_eval hz_aem
  have hmap_prod : P.map (fun ω ↦ (s ω, fun i ↦ z i ω)) =
      (P.map s).prod (P.map (fun ω i ↦ z i ω)) := by
    rw [← indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hz_vec_aem]
    exact hsz
  let E : Set (ℝ × (Fin p → ℝ)) := {q | ∀ i, q.2 i < d' * q.1}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ i : Fin p, {q : ℝ × (Fin p → ℝ) | q.2 i < d' * q.1} := by
      ext q; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) (measurable_fst.const_mul d')
  have h_eq1 : P.real {ω | ∀ i, z i ω < d' * s ω} =
      ∫ q, E.indicator (fun _ ↦ (1 : ℝ)) q ∂((P.map s).prod (P.map (fun ω i ↦ z i ω))) := by
    have hpre : {ω | ∀ i, z i ω < d' * s ω} = (fun ω ↦ (s ω, fun i ↦ z i ω)) ⁻¹' E := by
      ext ω; simp [E]
    rw [hpre, measureReal_def,
      ← Measure.map_apply_of_aemeasurable (hs.aemeasurable.prodMk hz_vec_aem) hE_meas,
      hmap_prod, ← measureReal_def, ← integral_indicator_one hE_meas]
    rfl
  have hE_int : Integrable (E.indicator (fun _ ↦ (1 : ℝ)))
      ((P.map s).prod (P.map (fun ω i ↦ z i ω))) :=
    Integrable.of_bound (measurable_const.indicator hE_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q ↦ by
        by_cases hq : q ∈ E <;> simp [hq])
  let F : ℝ → ℝ := fun t ↦ P.real {ω | ∀ i, z i ω < t}
  have hF_mono : Monotone F := fun t₁ t₂ ht ↦
    measureReal_mono fun ω hω i ↦ lt_of_lt_of_le (hω i) ht
  have hF_meas : Measurable F := hF_mono.measurable
  have h_eq2 : ∫ q, E.indicator (fun _ ↦ (1 : ℝ)) q ∂((P.map s).prod (P.map (fun ω i ↦ z i ω))) =
      ∫ r, F (d' * r) * (pdf s P volume r).toReal := by
    rw [integral_prod _ hE_int]
    have h_inner : ∀ r : ℝ,
        ∫ y : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ)) (r, y) ∂(P.map (fun ω i ↦ z i ω)) =
          F (d' * r) := by
      intro r
      let Er : Set (Fin p → ℝ) := {y | ∀ i, y i < d' * r}
      have hEr_meas : MeasurableSet Er := by
        have heq : Er = ⋂ i : Fin p, {y : Fin p → ℝ | y i < d' * r} := by
          ext y; simp [Er]
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_pi_apply i) measurable_const
      have hind_eq : (fun y : Fin p → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (r, y)) =
          Er.indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; by_cases hy : ∀ i, y i < d' * r <;> simp [E, Er, hy]
      rw [hind_eq]
      change ∫ y : Fin p → ℝ, Er.indicator 1 y ∂(P.map (fun ω i ↦ z i ω)) = F (d' * r)
      rw [integral_indicator_one hEr_meas, measureReal_def,
        Measure.map_apply_of_aemeasurable hz_vec_aem hEr_meas]
      rfl
    simp_rw [h_inner]
    have h_smul := pdf.integral_pdf_smul (X := s) («ℙ» := P) (μ := volume)
      (hF_meas.comp (measurable_const_mul d')).aestronglyMeasurable
    change ∫ x : ℝ, (F ∘ fun r ↦ d' * r) x ∂Measure.map s P = _
    rw [integral_map hs.aemeasurable
      (hF_meas.comp (measurable_const_mul d')).aestronglyMeasurable, ← h_smul]
    congr 1 with r
    simp [smul_eq_mul, mul_comm]
  have hint_all : Integrable (fun r ↦ F (d' * r) * (pdf s P volume r).toReal) := by
    have := (pdf.integrable_pdf_smul_iff (X := s) («ℙ» := P) (μ := volume)
      (hF_meas.comp (measurable_const_mul d')).aestronglyMeasurable).mpr
      (Integrable.of_bound ((hF_meas.comp (measurable_const_mul d')).comp hs).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply]
          have hnn : 0 ≤ F (d' * s ω) := measureReal_nonneg
          rw [Real.norm_of_nonneg hnn]
          exact (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])))
    simpa [smul_eq_mul, mul_comm] using this
  have h_null_Iic : ∫ r in Iic (0 : ℝ), F (d' * r) * (pdf s P volume r).toReal = 0 := by
    have hmap_Iic : (P.map s) (Iic 0) = 0 := by
      rw [Measure.map_apply hs measurableSet_Iic]
      have hemp : s ⁻¹' Iic 0 = ∅ := by
        ext ω; simp [not_le.mpr (hs_pos ω)]
      rw [hemp, measure_empty]
    rw [map_eq_setLIntegral_pdf s P volume measurableSet_Iic,
      setLIntegral_eq_zero_iff measurableSet_Iic (measurable_pdf s P volume)] at hmap_Iic
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hmap_Iic] with r hr
    intro hmem
    simp [hr hmem]
  rw [h_eq1, h_eq2, ← setIntegral_univ, ← Iic_union_Ioi (a := 0),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_all.integrableOn hint_all.integrableOn,
    h_null_Iic, zero_add]

private lemma prob_forall_abs_lt_mul_eq_scaleMixture_of_indepFun
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {d'' : ℝ}
    {z : Fin p → Ω → ℝ} (hz_aem : ∀ i, AEMeasurable (z i) P)
    {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    [HasPDF s P volume]
    (hsz : IndepFun s (fun ω i ↦ z i ω) P) :
    P.real {ω | ∀ i, |z i ω| < d'' * s ω} =
      ∫ r in Ioi (0 : ℝ), P.real {ω | ∀ i, |z i ω| < d'' * r} * (pdf s P volume r).toReal := by
  have hz_vec_aem : AEMeasurable (fun ω i ↦ z i ω) P := AEMeasurable.of_eval hz_aem
  have hmap_prod : P.map (fun ω ↦ (s ω, fun i ↦ z i ω)) =
      (P.map s).prod (P.map (fun ω i ↦ z i ω)) := by
    rw [← indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hz_vec_aem]
    exact hsz
  let E : Set (ℝ × (Fin p → ℝ)) := {q | ∀ i, |q.2 i| < d'' * q.1}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ i : Fin p, {q : ℝ × (Fin p → ℝ) | |q.2 i| < d'' * q.1} := by
      ext q; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_lt ((measurable_pi_apply i).comp measurable_snd).norm
        (measurable_fst.const_mul d'')
  have h_eq1 : P.real {ω | ∀ i, |z i ω| < d'' * s ω} =
      ∫ q, E.indicator (fun _ ↦ (1 : ℝ)) q ∂((P.map s).prod (P.map (fun ω i ↦ z i ω))) := by
    have hpre : {ω | ∀ i, |z i ω| < d'' * s ω} = (fun ω ↦ (s ω, fun i ↦ z i ω)) ⁻¹' E := by
      ext ω; simp [E]
    rw [hpre, measureReal_def,
      ← Measure.map_apply_of_aemeasurable (hs.aemeasurable.prodMk hz_vec_aem) hE_meas,
      hmap_prod, ← measureReal_def, ← integral_indicator_one hE_meas]
    rfl
  have hE_int : Integrable (E.indicator (fun _ ↦ (1 : ℝ)))
      ((P.map s).prod (P.map (fun ω i ↦ z i ω))) :=
    Integrable.of_bound (measurable_const.indicator hE_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q ↦ by
        by_cases hq : q ∈ E <;> simp [hq])
  let G : ℝ → ℝ := fun t ↦ P.real {ω | ∀ i, |z i ω| < t}
  have hG_mono : Monotone G := fun t₁ t₂ ht ↦
    measureReal_mono fun ω hω i ↦ lt_of_lt_of_le (hω i) ht
  have hG_meas : Measurable G := hG_mono.measurable
  have h_eq2 : ∫ q, E.indicator (fun _ ↦ (1 : ℝ)) q ∂((P.map s).prod (P.map (fun ω i ↦ z i ω))) =
      ∫ r, G (d'' * r) * (pdf s P volume r).toReal := by
    rw [integral_prod _ hE_int]
    have h_inner : ∀ r : ℝ,
        ∫ y : Fin p → ℝ, E.indicator (fun _ ↦ (1 : ℝ)) (r, y) ∂(P.map (fun ω i ↦ z i ω)) =
          G (d'' * r) := by
      intro r
      let Er : Set (Fin p → ℝ) := {y | ∀ i, |y i| < d'' * r}
      have hEr_meas : MeasurableSet Er := by
        have heq : Er = ⋂ i : Fin p, {y : Fin p → ℝ | |y i| < d'' * r} := by
          ext y; simp [Er]
        rw [heq]
        exact MeasurableSet.iInter fun i ↦
          measurableSet_lt (measurable_pi_apply i).norm measurable_const
      have hind_eq : (fun y : Fin p → ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) (r, y)) =
          Er.indicator (fun _ ↦ (1 : ℝ)) := by
        ext y; by_cases hy : ∀ i, |y i| < d'' * r <;> simp [E, Er, hy]
      rw [hind_eq]
      change ∫ y : Fin p → ℝ, Er.indicator 1 y ∂(P.map (fun ω i ↦ z i ω)) = G (d'' * r)
      rw [integral_indicator_one hEr_meas, measureReal_def,
        Measure.map_apply_of_aemeasurable hz_vec_aem hEr_meas]
      rfl
    simp_rw [h_inner]
    have h_smul := pdf.integral_pdf_smul (X := s) («ℙ» := P) (μ := volume)
      (hG_meas.comp (measurable_const_mul d'')).aestronglyMeasurable
    change ∫ x : ℝ, (G ∘ fun r ↦ d'' * r) x ∂Measure.map s P = _
    rw [integral_map hs.aemeasurable
      (hG_meas.comp (measurable_const_mul d'')).aestronglyMeasurable, ← h_smul]
    congr 1 with r
    simp [smul_eq_mul, mul_comm]
  have hint_all : Integrable (fun r ↦ G (d'' * r) * (pdf s P volume r).toReal) := by
    have hcomp := (hG_meas.comp (measurable_const_mul d'')).comp hs
    have := (pdf.integrable_pdf_smul_iff (X := s) («ℙ» := P) (μ := volume)
      (hG_meas.comp (measurable_const_mul d'')).aestronglyMeasurable).mpr
      (Integrable.of_bound hcomp.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply]
          have hnn : 0 ≤ G (d'' * s ω) := measureReal_nonneg
          rw [Real.norm_of_nonneg hnn]
          exact (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])))
    simpa [smul_eq_mul, mul_comm] using this
  have h_null_Iic : ∫ r in Iic (0 : ℝ), G (d'' * r) * (pdf s P volume r).toReal = 0 := by
    have hmap_Iic : (P.map s) (Iic 0) = 0 := by
      rw [Measure.map_apply hs measurableSet_Iic]
      have hemp : s ⁻¹' Iic 0 = ∅ := by
        ext ω; simp [not_le.mpr (hs_pos ω)]
      rw [hemp, measure_empty]
    rw [map_eq_setLIntegral_pdf s P volume measurableSet_Iic,
      setLIntegral_eq_zero_iff measurableSet_Iic (measurable_pdf s P volume)] at hmap_Iic
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hmap_Iic] with r hr
    intro hmem
    simp [hr hmem]
  rw [h_eq1, h_eq2, ← setIntegral_univ, ← Iic_union_Ioi,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_all.integrableOn hint_all.integrableOn,
    h_null_Iic, zero_add]

/-- **Proposition 4 (`eq:6` scale-mixture representation, lines 1203–1206)**:
When `s` is also independent of `ξ` and admits a density on `volume`, the one-sided
scale-mixture integral `∫₀^∞ P(∀ i, z_i < d' r) p_S(r) dr` equals the expectation of the
conditional product from Proposition 4. -/
theorem scaleMixture_oneSided_eq_integral_prod
    {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {σ d' : ℝ} (hσ : 0 < σ)
    {z : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    [HasPDF s P volume]
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    {a : Fin p → Ξ → ℝ} (ha : ∀ i, Measurable (a i))
    {c : Fin p → ℝ} (hc : ∀ i, 0 < c i)
    {η : Fin p → Ω → ℝ} (hη_indep : iIndepFun η P)
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ η i ω) (fun ω ↦ (ξ ω, s ω)) P)
    (hsξ : IndepFun s ξ P)
    (hz : ∀ i ω, z i ω / σ = a i (ξ ω) + c i * η i ω) :
    ∫ r in Ioi (0 : ℝ), P.real {ω | ∀ i, z i ω < d' * r} * (pdf s P volume r).toReal =
      ∫ ω, (∏ i : Fin p, stdNormalCDF ((d' * (s ω / σ) - a i (ξ ω)) / c i)) ∂P := by
  have hzi_aem := aemeasurable_of_div_sigma_eq hσ hξ ha hη_law hz
  have hsz := indepFun_scale_contrast_of_indepFun hσ hs hξ ha hη_law hindep hsξ hz
  rw [← prob_forall_lt_mul_eq_scaleMixture_of_indepFun hzi_aem hs hs_pos hsz,
    prob_forall_lt_mul_eq_integral hσ hs hξ ha hc hη_indep hη_law hindep hz]

/-- **Proposition 4 (`eq:7` scale-mixture representation, lines 1203–1206)**:
When `s` is also independent of `ξ` and admits a density on `volume`, the two-sided
scale-mixture integral `∫₀^∞ P(∀ i, |z_i| < d'' r) p_S(r) dr` equals the expectation of the
two-sided conditional product from Proposition 4. -/
theorem scaleMixture_twoSided_eq_integral_prod
    {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {σ d'' : ℝ} (hσ : 0 < σ) (hd'' : 0 ≤ d'')
    {z : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    [HasPDF s P volume]
    {ξ : Ω → Ξ} (hξ : Measurable ξ)
    {a : Fin p → Ξ → ℝ} (ha : ∀ i, Measurable (a i))
    {c : Fin p → ℝ} (hc : ∀ i, 0 < c i)
    {η : Fin p → Ω → ℝ} (hη_indep : iIndepFun η P)
    (hη_law : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ η i ω) (fun ω ↦ (ξ ω, s ω)) P)
    (hsξ : IndepFun s ξ P)
    (hz : ∀ i ω, z i ω / σ = a i (ξ ω) + c i * η i ω) :
    ∫ r in Ioi (0 : ℝ), P.real {ω | ∀ i, |z i ω| < d'' * r} * (pdf s P volume r).toReal =
      ∫ ω, (∏ i : Fin p,
        (stdNormalCDF ((d'' * (s ω / σ) - a i (ξ ω)) / c i) -
          stdNormalCDF ((-d'' * (s ω / σ) - a i (ξ ω)) / c i))) ∂P := by
  have hzi_aem := aemeasurable_of_div_sigma_eq hσ hξ ha hη_law hz
  have hsz := indepFun_scale_contrast_of_indepFun hσ hs hξ ha hη_law hindep hsξ hz
  rw [← prob_forall_abs_lt_mul_eq_scaleMixture_of_indepFun hzi_aem hs hs_pos hsz,
    prob_forall_abs_lt_mul_eq_integral hσ hd'' hs hs_pos hξ ha hc hη_indep hη_law hindep hz]

/-! ### Section 2: Specializations of Proposition 4 -/

private lemma integral_prod_gaussianReal_eq
    {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → Ξ} (hU : Measurable U) {μU : Measure Ξ} [IsProbabilityMeasure μU]
    (hU_law : HasLaw U μU P)
    {s : Ω → ℝ} (hs : Measurable s) {ν σ : ℝ} (hν : 0 < ν)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hsU : IndepFun s U P)
    (f : ℝ → Ξ → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (hf_bound : ∀ w u, ‖f w u‖ ≤ 1) :
    ∫ ω, f (s ω / σ) (U ω) ∂P =
      ∫ w in Ioi (0 : ℝ), (∫ u : Ξ, f w u ∂μU) * chiSqScalePDF ν w := by
  let w : Ω → ℝ := fun ω ↦ s ω / σ
  have hw_meas : Measurable w := hs.div_const σ
  have hwU : IndepFun w U P := hsU.comp (measurable_id.div_const σ) measurable_id
  have : IsFiniteMeasure (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) := by
    rw [← hw_law.map_eq]; infer_instance
  have hmap : P.map (fun ω ↦ (w ω, U ω)) =
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)).prod μU := by
    have hprod :=
      (indepFun_iff_map_prod_eq_prod_map_map hw_meas.aemeasurable hU.aemeasurable).mp hwU
    rw [hprod, hw_law.map_eq, hU_law.map_eq]
  have hf_int : Integrable (Function.uncurry f)
      ((volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)).prod μU) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q ↦ hf_bound q.1 q.2)
  have h1 : ∫ ω, f (w ω) (U ω) ∂P =
      ∫ q, Function.uncurry f q
        ∂((volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)).prod μU) := by
    rw [← hmap, integral_map (hw_meas.prodMk hU).aemeasurable hf_meas.aestronglyMeasurable]
    rfl
  rw [h1, integral_prod _ hf_int]
  dsimp only [Function.uncurry_apply_pair]
  have h_nn : 0 ≤ᵐ[volume] chiSqScalePDF ν :=
    Filter.Eventually.of_forall (chiSqScalePDF_nonneg hν.le)
  rw [TauCeti.Probability.integral_withDensity_ofReal
    (measurable_chiSqScalePDF ν).aemeasurable h_nn]
  simp_rw [smul_eq_mul, mul_comm (chiSqScalePDF ν _)]
  have hint_outer : Integrable (fun r : ℝ ↦ (∫ u : Ξ, f r u ∂μU) * chiSqScalePDF ν r) := by
    have := (TauCeti.Probability.integrable_withDensity_ofReal_iff (g := fun r ↦ ∫ u, f r u ∂μU)
      (measurable_chiSqScalePDF ν).aemeasurable h_nn).mp (hf_int.integral_prod_left)
    exact this.congr (Filter.Eventually.of_forall fun r ↦ by simp [smul_eq_mul, mul_comm])
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := 0),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_outer.integrableOn hint_outer.integrableOn]
  have hIic : ∫ r in Iic (0 : ℝ), (∫ u : Ξ, f r u ∂μU) * chiSqScalePDF ν r = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    refine Filter.Eventually.of_forall fun r hr ↦ ?_
    simp [chiSqScalePDF_of_nonpos hr]
  rw [hIic, zero_add]

/-- **Product-loading one-sided reduction (`eq:mvt-lambda` one-sided / `eq:reduced-lambda`)**:
When `z_i / σ = λ_i U + √(1 - λ_i^2) V_i` with `|λ_i| < 1` and `w = s / σ` having density
`chiSqScalePDF ν`, the joint one-sided probability reduces to the product-loading double
integral. -/
theorem prob_productLoading_lt_mul_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {σ ν d' : ℝ} (hσ : 0 < σ) (hν : 0 < ν)
    {lam : Fin p → ℝ} (hlam : ∀ i, |lam i| < 1)
    {z : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s)
    {U : Ω → ℝ} (hU : Measurable U) (hU_law : HasLaw U (gaussianReal 0 1) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ (U ω, s ω)) P)
    (hsU : IndepFun s U P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hz : ∀ i ω, z i ω / σ = lam i * U ω + √(1 - lam i ^ 2) * V i ω) :
    P.real {ω | ∀ i, z i ω < d' * s ω} =
      ∫ w in Ioi (0 : ℝ),
        (∫ u : ℝ,
          (∏ i : Fin p, stdNormalCDF ((d' * w - lam i * u) / √(1 - lam i ^ 2))) *
            stdNormalPDF u) *
          chiSqScalePDF ν w := by
  have hc : ∀ i, 0 < √(1 - lam i ^ 2) := fun i ↦ by
    refine Real.sqrt_pos.mpr ?_
    have habs := abs_lt.mp (hlam i)
    nlinarith [habs.1, habs.2]
  rw [prob_forall_lt_mul_eq_integral hσ hs hU (fun i ↦ measurable_const.mul measurable_id)
    hc hV_indep hV_law hindep hz]
  let f : ℝ → ℝ → ℝ := fun w u ↦
    ∏ i : Fin p, stdNormalCDF ((d' * w - lam i * u) / √(1 - lam i ^ 2))
  have hf_meas : Measurable (Function.uncurry f) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      measurable_stdNormalCDF.comp (by
        change Measurable (fun q : ℝ × ℝ ↦ (d' * q.1 - lam i * q.2) / √(1 - lam i ^ 2))
        fun_prop)
  have hf_bound : ∀ w u, ‖f w u‖ ≤ 1 := fun w u ↦ by
    have hnn : 0 ≤ f w u := Finset.prod_nonneg fun i _ ↦ stdNormalCDF_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact finset_prod_le_one Finset.univ (fun i _ ↦ stdNormalCDF_nonneg _)
      fun i _ ↦ stdNormalCDF_le_one _
  change ∫ ω, f (s ω / σ) (U ω) ∂P = _
  rw [integral_prod_gaussianReal_eq hU hU_law hs hν hw_law hsU f hf_meas hf_bound]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  congr 1
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_gaussianPDFReal 0 1).aemeasurable
      (Filter.Eventually.of_forall (gaussianPDFReal_nonneg 0 1))]
  congr 1 with u
  rw [smul_eq_mul, mul_comm, ← stdNormalPDF_def]

/-- **Product-loading two-sided reduction (`eq:mvt-lambda` two-sided)**:
When `z_i / σ = λ_i U + √(1 - λ_i^2) V_i` with `|λ_i| < 1`, `d'' ≥ 0`, `s > 0`, and
`w = s / σ` having density `chiSqScalePDF ν`, the joint two-sided probability reduces to
the two-sided product-loading double integral. -/
theorem prob_productLoading_abs_lt_mul_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {σ ν d'' : ℝ} (hσ : 0 < σ) (hν : 0 < ν) (hd'' : 0 ≤ d'')
    {lam : Fin p → ℝ} (hlam : ∀ i, |lam i| < 1)
    {z : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    {U : Ω → ℝ} (hU : Measurable U) (hU_law : HasLaw U (gaussianReal 0 1) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P)
    (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ (U ω, s ω)) P)
    (hsU : IndepFun s U P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hz : ∀ i ω, z i ω / σ = lam i * U ω + √(1 - lam i ^ 2) * V i ω) :
    P.real {ω | ∀ i, |z i ω| < d'' * s ω} =
      ∫ w in Ioi (0 : ℝ),
        (∫ u : ℝ,
          (∏ i : Fin p,
            (stdNormalCDF ((d'' * w + lam i * u) / √(1 - lam i ^ 2)) -
              stdNormalCDF ((-d'' * w + lam i * u) / √(1 - lam i ^ 2)))) *
            stdNormalPDF u) *
          chiSqScalePDF ν w := by
  have hc : ∀ i, 0 < √(1 - lam i ^ 2) := fun i ↦ by
    refine Real.sqrt_pos.mpr ?_
    have habs := abs_lt.mp (hlam i)
    nlinarith [habs.1, habs.2]
  rw [prob_forall_abs_lt_mul_eq_integral hσ hd'' hs hs_pos hU
    (fun i ↦ measurable_const.mul measurable_id) hc hV_indep hV_law hindep hz]
  let f : ℝ → ℝ → ℝ := fun w u ↦
    ∏ i : Fin p,
      (stdNormalCDF ((d'' * w - lam i * u) / √(1 - lam i ^ 2)) -
        stdNormalCDF ((-d'' * w - lam i * u) / √(1 - lam i ^ 2)))
  have hf_meas : Measurable (Function.uncurry f) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_stdNormalCDF.comp (by
        change Measurable (fun q : ℝ × ℝ ↦ (d'' * q.1 - lam i * q.2) / √(1 - lam i ^ 2))
        fun_prop)).sub
        (measurable_stdNormalCDF.comp (by
          change Measurable (fun q : ℝ × ℝ ↦ (-d'' * q.1 - lam i * q.2) / √(1 - lam i ^ 2))
          fun_prop))
  have hf_bound : ∀ w u, ‖f w u‖ ≤ 1 := fun w u ↦ by
    dsimp only [f]
    by_cases hw : 0 ≤ w
    · have h0 : ∀ i ∈ Finset.univ, 0 ≤
          stdNormalCDF ((d'' * w - lam i * u) / √(1 - lam i ^ 2)) -
            stdNormalCDF ((-d'' * w - lam i * u) / √(1 - lam i ^ 2)) := fun i _ ↦ by
        have hle : (-d'' * w - lam i * u) / √(1 - lam i ^ 2) ≤
            (d'' * w - lam i * u) / √(1 - lam i ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith) (hc i).le
        linarith [monotone_stdNormalCDF hle]
      have h1 : ∀ i ∈ Finset.univ,
          stdNormalCDF ((d'' * w - lam i * u) / √(1 - lam i ^ 2)) -
            stdNormalCDF ((-d'' * w - lam i * u) / √(1 - lam i ^ 2)) ≤ 1 := fun i _ ↦ by
        linarith [stdNormalCDF_le_one ((d'' * w - lam i * u) / √(1 - lam i ^ 2)),
          stdNormalCDF_nonneg ((-d'' * w - lam i * u) / √(1 - lam i ^ 2))]
      rw [Real.norm_of_nonneg (Finset.prod_nonneg h0)]
      exact finset_prod_le_one Finset.univ h0 h1
    · push Not at hw
      have h0 : ∀ i ∈ Finset.univ, 0 ≤
          stdNormalCDF ((-d'' * w - lam i * u) / √(1 - lam i ^ 2)) -
            stdNormalCDF ((d'' * w - lam i * u) / √(1 - lam i ^ 2)) := fun i _ ↦ by
        have hle : (d'' * w - lam i * u) / √(1 - lam i ^ 2) ≤
            (-d'' * w - lam i * u) / √(1 - lam i ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith) (hc i).le
        linarith [monotone_stdNormalCDF hle]
      have h1 : ∀ i ∈ Finset.univ,
          stdNormalCDF ((-d'' * w - lam i * u) / √(1 - lam i ^ 2)) -
            stdNormalCDF ((d'' * w - lam i * u) / √(1 - lam i ^ 2)) ≤ 1 := fun i _ ↦ by
        linarith [stdNormalCDF_le_one ((-d'' * w - lam i * u) / √(1 - lam i ^ 2)),
          stdNormalCDF_nonneg ((d'' * w - lam i * u) / √(1 - lam i ^ 2))]
      rw [Real.norm_eq_abs, Finset.abs_prod]
      have habs : ∏ i : Fin p,
          |stdNormalCDF ((d'' * w - lam i * u) / √(1 - lam i ^ 2)) -
            stdNormalCDF ((-d'' * w - lam i * u) / √(1 - lam i ^ 2))| =
          ∏ i : Fin p,
            (stdNormalCDF ((-d'' * w - lam i * u) / √(1 - lam i ^ 2)) -
              stdNormalCDF ((d'' * w - lam i * u) / √(1 - lam i ^ 2))) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [abs_sub_comm, abs_of_nonneg (h0 i (Finset.mem_univ i))]
      rw [habs]
      exact finset_prod_le_one Finset.univ h0 h1
  change ∫ ω, f (s ω / σ) (U ω) ∂P = _
  rw [integral_prod_gaussianReal_eq hU hU_law hs hν hw_law hsU f hf_meas hf_bound]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  congr 1
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_gaussianPDFReal 0 1).aemeasurable
      (Filter.Eventually.of_forall (gaussianPDFReal_nonneg 0 1))]
  congr 1 with u
  rw [smul_eq_mul, mul_comm, ← stdNormalPDF_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsym := stdNormalCDF_twoSided_symm
    (d'' * w / √(1 - lam i ^ 2)) (lam i * u / √(1 - lam i ^ 2))
  have ha1 : d'' * w / √(1 - lam i ^ 2) + lam i * u / √(1 - lam i ^ 2) =
      (d'' * w + lam i * u) / √(1 - lam i ^ 2) := by ring
  have ha2 : -(d'' * w / √(1 - lam i ^ 2)) + lam i * u / √(1 - lam i ^ 2) =
      (-d'' * w + lam i * u) / √(1 - lam i ^ 2) := by ring
  have ha3 : d'' * w / √(1 - lam i ^ 2) - lam i * u / √(1 - lam i ^ 2) =
      (d'' * w - lam i * u) / √(1 - lam i ^ 2) := by ring
  have ha4 : -(d'' * w / √(1 - lam i ^ 2)) - lam i * u / √(1 - lam i ^ 2) =
      (-d'' * w - lam i * u) / √(1 - lam i ^ 2) := by ring
  rw [ha1, ha2, ha3, ha4] at hsym
  exact hsym.symm

/-- **Equicorrelated one-sided reduction (`eq:reduced-one`)**:
Setting every loading `λ_i = √ρ` (`0 ≤ ρ`) turns the product-loading integrand into the
`p`-th power equicorrelated integrand of `dunnettReducedOneSided`. -/
theorem equicorrelated_oneSided_integral_eq (p : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (ν d' : ℝ) :
    ∫ w in Ioi (0 : ℝ),
      (∫ u : ℝ,
        (∏ _ : Fin p, stdNormalCDF ((d' * w - √ρ * u) / √(1 - √ρ ^ 2))) *
          stdNormalPDF u) *
        chiSqScalePDF ν w =
      ∫ w in Ioi (0 : ℝ),
        (∫ u : ℝ, (stdNormalCDF ((d' * w - √ρ * u) / √(1 - ρ))) ^ p * stdNormalPDF u) *
          chiSqScalePDF ν w := by
  simp [Real.sq_sqrt hρ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Equicorrelated two-sided reduction (`eq:reduced`)**:
Setting every loading `λ_i = √ρ` (`0 ≤ ρ`) turns the two-sided product-loading integrand
into the `p`-th power equicorrelated integrand of `dunnettReducedTwoSided`. -/
theorem equicorrelated_twoSided_integral_eq (p : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (ν d'' : ℝ) :
    ∫ w in Ioi (0 : ℝ),
      (∫ u : ℝ,
        (∏ _ : Fin p,
          (stdNormalCDF ((d'' * w + √ρ * u) / √(1 - √ρ ^ 2)) -
            stdNormalCDF ((-d'' * w + √ρ * u) / √(1 - √ρ ^ 2)))) *
          stdNormalPDF u) *
        chiSqScalePDF ν w =
      ∫ w in Ioi (0 : ℝ),
        (∫ u : ℝ,
          (stdNormalCDF ((d'' * w + √ρ * u) / √(1 - ρ)) -
            stdNormalCDF ((-d'' * w + √ρ * u) / √(1 - ρ))) ^ p * stdNormalPDF u) *
          chiSqScalePDF ν w := by
  simp [Real.sq_sqrt hρ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Balanced mixed-model one-sided specialization (`eq:mm-one`)**:
At `ρ = 1/2`, the equicorrelated one-sided integral equals the balanced mixed-model
one-sided integral via `u ↦ -u`. -/
theorem balanced_mixedModel_oneSided_integral_eq (p : ℕ) (ν d' : ℝ) :
    ∫ w in Ioi (0 : ℝ),
      (∫ u : ℝ, (stdNormalCDF ((d' * w - √(1 / 2) * u) / √(1 - 1 / 2))) ^ p * stdNormalPDF u) *
        chiSqScalePDF ν w =
      ∫ w in Ioi (0 : ℝ),
        (∫ v : ℝ, (stdNormalCDF (v + d' * w * √2)) ^ p * stdNormalPDF v) *
          chiSqScalePDF ν w := by
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  congr 1
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : √2 = (√(1 / 2 : ℝ))⁻¹ := by
    rw [one_div, Real.sqrt_inv, inv_inv]
  have h_eq : ∀ u : ℝ,
      stdNormalCDF ((d' * w - √(1 / 2) * u) / √(1 - 1 / 2)) =
        stdNormalCDF (-u + d' * w * √2) := by
    intro u
    congr 1
    rw [h1, h2]
    field_simp
    ring
  simp_rw [h_eq]
  rw [← integral_neg_eq_self]
  congr 1
  ext u
  simp

/-- **Balanced mixed-model two-sided specialization (`eq:mm-two`)**:
At `ρ = 1/2`, the equicorrelated two-sided integral equals the balanced mixed-model
two-sided integral. -/
theorem balanced_mixedModel_twoSided_integral_eq (p : ℕ) (ν d'' : ℝ) :
    ∫ w in Ioi (0 : ℝ),
      (∫ u : ℝ,
        (stdNormalCDF ((d'' * w + √(1 / 2) * u) / √(1 - 1 / 2)) -
          stdNormalCDF ((-d'' * w + √(1 / 2) * u) / √(1 - 1 / 2))) ^ p * stdNormalPDF u) *
        chiSqScalePDF ν w =
      ∫ w in Ioi (0 : ℝ),
        (∫ v : ℝ,
          (stdNormalCDF (v + d'' * w * √2) - stdNormalCDF (v - d'' * w * √2)) ^ p *
            stdNormalPDF v) *
          chiSqScalePDF ν w := by
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  congr 2
  ext u
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : √2 = (√(1 / 2 : ℝ))⁻¹ := by
    rw [one_div, Real.sqrt_inv, inv_inv]
  have hpos : (d'' * w + √(1 / 2) * u) / √(1 - 1 / 2) = u + d'' * w * √2 := by
    rw [h1, h2]; field_simp; ring
  have hneg : (-d'' * w + √(1 / 2) * u) / √(1 - 1 / 2) = u - d'' * w * √2 := by
    rw [h1, h2]; field_simp; ring
  rw [hpos, hneg]

end

end Papers.arxiv_2610_26115
