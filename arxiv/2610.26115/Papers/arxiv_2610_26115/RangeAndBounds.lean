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
public import Papers.arxiv_2610_26115.ConditionalReduction
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.ChiSquared.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Range Reduction and Structured-Covariance Integral Identities (`arXiv:2610.26115`)

Formalizes:
1. Dunnett--Sobel bivariate bound equality at `p = 2` and `p = 1` (`eq:10`, `eq:11`, Section 1.1).
2. The studentized-range algebraic identity `max_{i,j} |t_{ij}| = Q / √2` (`eq:d-from-q`,
   Section 1.3).
3. The Pearson--Hartley range integral (`eq:pearson-hartley`) and Tukey studentized-range
   double integral (`eq:tukey-student`, Section 1.4).
4. Conditional reductions for heterogeneous compound symmetry (`eq:csh-one`, `eq:csh-two`,
   `eq:csh-w`), random-slope models (`eq:rs-one`, `eq:rs-two`), factor-analytic residuals
   (`eq:fa-two`), and split-plot designs (`eq:mm-cross` and its collapse at `q = 1`).
-/

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2610_26115

public section

/-- Known-variance one-sided Dunnett integral for heterogeneous compound symmetry
(`eq:csh-one`). -/
noncomputable def cshKnownVarOneSided (p : ℕ) (σ₀ : ℝ) (σ : Fin p → ℝ) (ρ d' : ℝ) : ℝ :=
  ∫ u : ℝ, ∫ v : ℝ,
    (∏ i : Fin p, stdNormalCDF
      ((d' * √(σ i ^ 2 + σ₀ ^ 2 - 2 * ρ * σ i * σ₀) -
          (√ρ * (σ i - σ₀) * u - σ₀ * √(1 - ρ) * v)) / (σ i * √(1 - ρ)))) *
      stdNormalPDF u * stdNormalPDF v

/-- Known-variance two-sided Dunnett integral for heterogeneous compound symmetry
(`eq:csh-two`). -/
noncomputable def cshKnownVarTwoSided (p : ℕ) (σ₀ : ℝ) (σ : Fin p → ℝ) (ρ d'' : ℝ) : ℝ :=
  ∫ u : ℝ, ∫ v : ℝ,
    (∏ i : Fin p,
      (stdNormalCDF ((d'' * √(σ i ^ 2 + σ₀ ^ 2 - 2 * ρ * σ i * σ₀) -
          (√ρ * (σ i - σ₀) * u - σ₀ * √(1 - ρ) * v)) / (σ i * √(1 - ρ))) -
        stdNormalCDF ((-d'' * √(σ i ^ 2 + σ₀ ^ 2 - 2 * ρ * σ i * σ₀) -
          (√ρ * (σ i - σ₀) * u - σ₀ * √(1 - ρ) * v)) / (σ i * √(1 - ρ))))) *
      stdNormalPDF u * stdNormalPDF v

/-- Scale-mixture one-sided Dunnett integral for heterogeneous compound symmetry (`eq:csh-w`). -/
noncomputable def cshOneSidedIntegral (p : ℕ) (a₀ : ℝ) (a : Fin p → ℝ) (ρ ν d' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), cshKnownVarOneSided p a₀ a ρ (d' * w) * chiSqScalePDF ν w

/-- Scale-mixture two-sided Dunnett integral for heterogeneous compound symmetry (`eq:csh-w`). -/
noncomputable def cshTwoSidedIntegral (p : ℕ) (a₀ : ℝ) (a : Fin p → ℝ) (ρ ν d'' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), cshKnownVarTwoSided p a₀ a ρ (d'' * w) * chiSqScalePDF ν w

/-- Three-dimensional reduced one-sided Dunnett integral for a random-slope model (`eq:rs-one`). -/
noncomputable def randomSlopeOneSidedIntegral (p : ℕ) (γ ν d' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), ∫ u : ℝ, ∫ v : ℝ,
    (∏ i : Fin p,
      stdNormalCDF (d' * w * √(((i : ℝ) + 1) ^ 2 * γ + 2) - ((i : ℝ) + 1) * √γ * u + v)) *
      stdNormalPDF u * stdNormalPDF v * chiSqScalePDF ν w

/-- Three-dimensional reduced two-sided Dunnett integral for a random-slope model (`eq:rs-two`). -/
noncomputable def randomSlopeTwoSidedIntegral (p : ℕ) (γ ν d'' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), ∫ u : ℝ, ∫ v : ℝ,
    (∏ i : Fin p,
      (stdNormalCDF (d'' * w * √(((i : ℝ) + 1) ^ 2 * γ + 2) - ((i : ℝ) + 1) * √γ * u + v) -
        stdNormalCDF (-d'' * w * √(((i : ℝ) + 1) ^ 2 * γ + 2) - ((i : ℝ) + 1) * √γ * u + v))) *
      stdNormalPDF u * stdNormalPDF v * chiSqScalePDF ν w

/-- Three-dimensional reduced two-sided Dunnett integral for a factor-analytic residual of
order `1` (`eq:fa-two`). -/
noncomputable def factorAnalyticTwoSidedIntegral (p : ℕ) (α₀ β₀ : ℝ) (α β : Fin p → ℝ)
    (ν d'' : ℝ) : ℝ :=
  ∫ w in Ioi (0 : ℝ), ∫ u : ℝ, ∫ v : ℝ,
    (∏ i : Fin p,
      (stdNormalCDF ((d'' * w * √((α i - α₀) ^ 2 + β i + β₀) -
          ((α i - α₀) * u - √β₀ * v)) / √(β i)) -
        stdNormalCDF ((-d'' * w * √((α i - α₀) ^ 2 + β i + β₀) -
          ((α i - α₀) * u - √β₀ * v)) / √(β i)))) *
      stdNormalPDF u * stdNormalPDF v * chiSqScalePDF ν w

theorem cshKnownVarOneSided_def (p : ℕ) (σ₀ : ℝ) (σ : Fin p → ℝ) (ρ d' : ℝ) :
    cshKnownVarOneSided p σ₀ σ ρ d' =
      ∫ u : ℝ, ∫ v : ℝ,
        (∏ i : Fin p, stdNormalCDF
          ((d' * √(σ i ^ 2 + σ₀ ^ 2 - 2 * ρ * σ i * σ₀) -
              (√ρ * (σ i - σ₀) * u - σ₀ * √(1 - ρ) * v)) / (σ i * √(1 - ρ)))) *
          stdNormalPDF u * stdNormalPDF v := by unfold cshKnownVarOneSided; rfl

theorem cshKnownVarTwoSided_def (p : ℕ) (σ₀ : ℝ) (σ : Fin p → ℝ) (ρ d'' : ℝ) :
    cshKnownVarTwoSided p σ₀ σ ρ d'' =
      ∫ u : ℝ, ∫ v : ℝ,
        (∏ i : Fin p,
          (stdNormalCDF ((d'' * √(σ i ^ 2 + σ₀ ^ 2 - 2 * ρ * σ i * σ₀) -
              (√ρ * (σ i - σ₀) * u - σ₀ * √(1 - ρ) * v)) / (σ i * √(1 - ρ))) -
            stdNormalCDF ((-d'' * √(σ i ^ 2 + σ₀ ^ 2 - 2 * ρ * σ i * σ₀) -
              (√ρ * (σ i - σ₀) * u - σ₀ * √(1 - ρ) * v)) / (σ i * √(1 - ρ))))) *
          stdNormalPDF u * stdNormalPDF v := by unfold cshKnownVarTwoSided; rfl

theorem cshOneSidedIntegral_def (p : ℕ) (a₀ : ℝ) (a : Fin p → ℝ) (ρ ν d' : ℝ) :
    cshOneSidedIntegral p a₀ a ρ ν d' =
      ∫ w in Ioi (0 : ℝ), cshKnownVarOneSided p a₀ a ρ (d' * w) * chiSqScalePDF ν w := by
  unfold cshOneSidedIntegral; rfl

theorem cshTwoSidedIntegral_def (p : ℕ) (a₀ : ℝ) (a : Fin p → ℝ) (ρ ν d'' : ℝ) :
    cshTwoSidedIntegral p a₀ a ρ ν d'' =
      ∫ w in Ioi (0 : ℝ), cshKnownVarTwoSided p a₀ a ρ (d'' * w) * chiSqScalePDF ν w := by
  unfold cshTwoSidedIntegral; rfl

theorem randomSlopeOneSidedIntegral_def (p : ℕ) (γ ν d' : ℝ) :
    randomSlopeOneSidedIntegral p γ ν d' =
      ∫ w in Ioi (0 : ℝ), ∫ u : ℝ, ∫ v : ℝ,
        (∏ i : Fin p,
          stdNormalCDF (d' * w * √(((i : ℝ) + 1) ^ 2 * γ + 2) - ((i : ℝ) + 1) * √γ * u + v)) *
          stdNormalPDF u * stdNormalPDF v * chiSqScalePDF ν w := by
  unfold randomSlopeOneSidedIntegral; rfl

theorem randomSlopeTwoSidedIntegral_def (p : ℕ) (γ ν d'' : ℝ) :
    randomSlopeTwoSidedIntegral p γ ν d'' =
      ∫ w in Ioi (0 : ℝ), ∫ u : ℝ, ∫ v : ℝ,
        (∏ i : Fin p,
          (stdNormalCDF (d'' * w * √(((i : ℝ) + 1) ^ 2 * γ + 2) - ((i : ℝ) + 1) * √γ * u + v) -
            stdNormalCDF (-d'' * w * √(((i : ℝ) + 1) ^ 2 * γ + 2) - ((i : ℝ) + 1) * √γ * u + v))) *
          stdNormalPDF u * stdNormalPDF v * chiSqScalePDF ν w := by
  unfold randomSlopeTwoSidedIntegral; rfl

theorem factorAnalyticTwoSidedIntegral_def (p : ℕ) (α₀ β₀ : ℝ) (α β : Fin p → ℝ)
    (ν d'' : ℝ) :
    factorAnalyticTwoSidedIntegral p α₀ β₀ α β ν d'' =
      ∫ w in Ioi (0 : ℝ), ∫ u : ℝ, ∫ v : ℝ,
        (∏ i : Fin p,
          (stdNormalCDF ((d'' * w * √((α i - α₀) ^ 2 + β i + β₀) -
              ((α i - α₀) * u - √β₀ * v)) / √(β i)) -
            stdNormalCDF ((-d'' * w * √((α i - α₀) ^ 2 + β i + β₀) -
              ((α i - α₀) * u - √β₀ * v)) / √(β i)))) *
          stdNormalPDF u * stdNormalPDF v * chiSqScalePDF ν w := by
  unfold factorAnalyticTwoSidedIntegral; rfl

/-! ### Private Probability and Integration Helpers -/

private lemma gaussianReal_zero_one_singleton (u : ℝ) : (gaussianReal 0 1) {u} = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
    withDensity_apply _ (measurableSet_singleton u)]; simp

private lemma gaussianReal_zero_one_real_Icc_of_le {l r : ℝ} (hlr : l ≤ r) :
    (gaussianReal 0 1).real (Icc l r) = stdNormalCDF r - stdNormalCDF l := by
  rw [stdNormalCDF_def, stdNormalCDF_def]
  simpa only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one] using
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hlr
      Ioo_subset_Icc_self Subset.rfl

private lemma measure_eq_zero_of_indepFun_gaussianReal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    P {ω | X ω = Y ω} = 0 := by
  have hab : (1 / √2 : ℝ) ^ 2 + (-1 / √2 : ℝ) ^ 2 = 1 := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (1 / √2 : ℝ) ^ 2 + (-1 / √2 : ℝ) ^ 2 = 2 / (√2 : ℝ) ^ 2 := by ring
      _ = 1 := by rw [h2]; norm_num
  have hlin : Measurable (fun p : ℝ × ℝ ↦ (1 / √2 : ℝ) * p.1 + (-1 / √2 : ℝ) * p.2) := by fun_prop
  have hmap_lin : P.map (fun ω ↦ (1 / √2 : ℝ) * X ω + (-1 / √2 : ℝ) * Y ω) = gaussianReal 0 1 := by
    change P.map ((fun p : ℝ × ℝ ↦ (1 / √2 : ℝ) * p.1 + (-1 / √2 : ℝ) * p.2) ∘
      (fun ω ↦ (X ω, Y ω))) = gaussianReal 0 1
    rw [← AEMeasurable.map_map_of_aemeasurable hlin.aemeasurable
        (hX.aemeasurable.prodMk hY.aemeasurable),
      (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY,
      hX.map_eq, hY.map_eq, TauCeti.Probability.gaussianReal_map_linear_combination _ _ hab]
  have hsub : {ω | X ω = Y ω} ⊆ (fun ω ↦ (1 / √2 : ℝ) * X ω + (-1 / √2 : ℝ) * Y ω) ⁻¹' {0} := by
    intro ω hω; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff] at hω ⊢; rw [hω]; ring
  refine measure_mono_null hsub ?_
  have hmeas_lin : AEMeasurable (fun ω ↦ (1 / √2 : ℝ) * X ω + (-1 / √2 : ℝ) * Y ω) P :=
    hlin.comp_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable)
  change P ((fun ω ↦ (1 / √2 : ℝ) * X ω + (-1 / √2 : ℝ) * Y ω) ⁻¹' {0}) = 0
  rw [← Measure.map_apply_of_aemeasurable hmeas_lin (measurableSet_singleton 0),
    hmap_lin, gaussianReal_zero_one_singleton]

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have := h0 a (Finset.mem_insert_self a s); have := h1 a (Finset.mem_insert_self a s)
    have := Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma norm_prod_stdNormalCDF_sub_le_one {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ‖∏ i ∈ s, (stdNormalCDF (a i) - stdNormalCDF (b i))‖ ≤ 1 := by
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine finset_prod_le_one s (fun i _ ↦ abs_nonneg _) fun i _ ↦ abs_le.mpr ⟨?_, ?_⟩
  · linarith [stdNormalCDF_nonneg (a i), stdNormalCDF_le_one (b i)]
  · linarith [stdNormalCDF_le_one (a i), stdNormalCDF_nonneg (b i)]

private lemma integral_prod_chiSqScalePDF_eq
    {Ξ : Type*} [MeasurableSpace Ξ] {μΞ : Measure Ξ} [IsFiniteMeasure μΞ]
    {ν : ℝ} (hν : 0 < ν)
    {G : ℝ × Ξ → ℝ} (hG_int : Integrable G
      ((volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)).prod μΞ)) :
    ∫ q, G q ∂((volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)).prod μΞ) =
      ∫ w in Ioi (0 : ℝ), (∫ u : Ξ, G (w, u) ∂μΞ) * chiSqScalePDF ν w := by
  rw [integral_prod _ hG_int]
  have h_nn : 0 ≤ᵐ[volume] chiSqScalePDF ν :=
    Filter.Eventually.of_forall (chiSqScalePDF_nonneg hν.le)
  rw [TauCeti.Probability.integral_withDensity_ofReal
    (measurable_chiSqScalePDF ν).aemeasurable h_nn]
  simp_rw [smul_eq_mul, mul_comm (chiSqScalePDF ν _)]
  have hint_outer : Integrable (fun r : ℝ ↦ (∫ u : Ξ, G (r, u) ∂μΞ) * chiSqScalePDF ν r) :=
    ((TauCeti.Probability.integrable_withDensity_ofReal_iff (g := fun r ↦ ∫ u, G (r, u) ∂μΞ)
      (measurable_chiSqScalePDF ν).aemeasurable h_nn).mp hG_int.integral_prod_left).congr
      (Filter.Eventually.of_forall fun r ↦ by simp [smul_eq_mul, mul_comm])
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := 0),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_outer.integrableOn hint_outer.integrableOn,
    setIntegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun r hr ↦ by
      simp [chiSqScalePDF_of_nonpos hr]), zero_add]

private lemma integral_prod_law_eq
    {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → Ξ} (hU : Measurable U)
    {μU : Measure Ξ} [IsProbabilityMeasure μU] (hU_law : HasLaw U μU P)
    {s : Ω → ℝ} (hs : Measurable s) {ν σ : ℝ} (hν : 0 < ν)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hsU : IndepFun s U P) (f : ℝ → Ξ → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (hf_bound : ∀ w u, ‖f w u‖ ≤ 1) :
    ∫ ω, f (s ω / σ) (U ω) ∂P =
      ∫ w in Ioi (0 : ℝ), (∫ u : Ξ, f w u ∂μU) * chiSqScalePDF ν w := by
  let w : Ω → ℝ := fun ω ↦ s ω / σ
  have hw_meas : Measurable w := hs.div_const σ
  have : IsFiniteMeasure (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) := by
    rw [← hw_law.map_eq]; infer_instance
  have hmap : P.map (fun ω ↦ (w ω, U ω)) =
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)).prod μU := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hw_meas.aemeasurable hU.aemeasurable).mp
      (hsU.comp (measurable_id.div_const σ) measurable_id), hw_law.map_eq, hU_law.map_eq]
  have h1 : ∫ ω, f (w ω) (U ω) ∂P = ∫ q, Function.uncurry f q
      ∂((volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)).prod μU) := by
    rw [← hmap, integral_map (hw_meas.prodMk hU).aemeasurable hf_meas.aestronglyMeasurable]; rfl
  rw [h1, integral_prod_chiSqScalePDF_eq hν (Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun q ↦ hf_bound q.1 q.2))]; rfl

private lemma integral_gaussianReal_prod_eq
    (g : ℝ × ℝ → ℝ) (hg_meas : Measurable g) (hg_bound : ∀ q : ℝ × ℝ, ‖g q‖ ≤ 1) :
    ∫ q : ℝ × ℝ, g q ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ u : ℝ, ∫ v : ℝ, g (u, v) * stdNormalPDF u * stdNormalPDF v := by
  rw [integral_prod _ (Integrable.of_bound hg_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hg_bound))]
  have hγ : (gaussianReal 0 1 : Measure ℝ) =
      volume.withDensity fun x ↦ ENNReal.ofReal (stdNormalPDF x) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
    congr 1 with x; rw [stdNormalPDF_def]
  have h_nn : 0 ≤ᵐ[volume] stdNormalPDF := Filter.Eventually.of_forall stdNormalPDF_nonneg
  rw [hγ, TauCeti.Probability.integral_withDensity_ofReal measurable_stdNormalPDF.aemeasurable h_nn]
  congr 1 with u
  rw [TauCeti.Probability.integral_withDensity_ofReal measurable_stdNormalPDF.aemeasurable h_nn]
  simp only [smul_eq_mul]; rw [← integral_const_mul]; congr 1 with v; ring

private lemma csh_contrast_sd_pos {σ₀ σᵢ ρ : ℝ} (hσ₀ : 0 < σ₀) (hσᵢ : 0 < σᵢ) (hρ : ρ < 1) :
    0 < √(σᵢ ^ 2 + σ₀ ^ 2 - 2 * ρ * σᵢ * σ₀) := by
  refine Real.sqrt_pos.mpr ?_
  have := sq_nonneg (σᵢ - σ₀); have : 0 < 2 * (1 - ρ) * σᵢ * σ₀ := by positivity
  linarith [show σᵢ ^ 2 + σ₀ ^ 2 - 2 * ρ * σᵢ * σ₀ = (σᵢ - σ₀) ^ 2 + 2 * (1 - ρ) * σᵢ * σ₀ by ring]

private lemma prob_twoLatent_knownVar_lt_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {d' : ℝ} {sd c₀ : Fin p → ℝ} (hsd : ∀ i, 0 < sd i) (hc₀ : ∀ i, 0 < c₀ i)
    {m : Fin p → ℝ × ℝ → ℝ} (hm : ∀ i, Measurable (m i))
    {D : Fin p → Ω → ℝ} {U V₀ : Ω → ℝ} (hU : Measurable U) (hV₀ : Measurable V₀)
    (hUV₀_law : HasLaw (fun ω ↦ (U ω, V₀ ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ ((U ω, V₀ ω), (1 : ℝ))) P)
    (hD : ∀ i ω, D i ω = m i (U ω, V₀ ω) + c₀ i * V i ω) :
    P.real {ω | ∀ i, D i ω < d' * sd i} =
      ∫ u : ℝ, ∫ v : ℝ, (∏ i : Fin p, stdNormalCDF ((d' * sd i - m i (u, v)) / c₀ i)) *
        stdNormalPDF u * stdNormalPDF v := by
  have hev : {ω | ∀ i, D i ω < d' * sd i} = {ω | ∀ i, D i ω / sd i < d' * (1 : ℝ)} := by
    ext ω; simp only [mem_ofPred_eq, mul_one]
    exact forall_congr' fun i ↦ (div_lt_iff₀ (hsd i)).symm
  rw [hev, prob_forall_lt_mul_eq_integral zero_lt_one measurable_const (hU.prodMk hV₀)
    (fun i ↦ (hm i).div_const (sd i)) (fun i ↦ div_pos (hc₀ i) (hsd i)) hV_indep hV_law hindep
    (fun i ω ↦ by rw [div_one, hD i ω]; ring)]
  let g : ℝ × ℝ → ℝ := fun q ↦ ∏ i : Fin p, stdNormalCDF ((d' * sd i - m i q) / c₀ i)
  have hg_meas : Measurable g := Finset.measurable_prod Finset.univ fun i _ ↦
    measurable_stdNormalCDF.comp ((measurable_const.sub (hm i)).div_const (c₀ i))
  have hcongr : ∫ ω, (∏ i : Fin p,
      stdNormalCDF ((d' * ((1 : ℝ) / 1) - m i (U ω, V₀ ω) / sd i) / (c₀ i / sd i))) ∂P =
      ∫ ω, g (U ω, V₀ ω) ∂P := by
    congr 1 with ω; dsimp only [g]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; have hsdi : sd i ≠ 0 := (hsd i).ne'; field_simp
  rw [hcongr, ← integral_map (hU.prodMk hV₀).aemeasurable hg_meas.aestronglyMeasurable,
    hUV₀_law.map_eq, integral_gaussianReal_prod_eq g hg_meas (fun _ ↦ by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ stdNormalCDF_nonneg _)]
      exact finset_prod_le_one Finset.univ (fun i _ ↦ stdNormalCDF_nonneg _)
        fun i _ ↦ stdNormalCDF_le_one _)]

private lemma prob_twoLatent_knownVar_abs_lt_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {d'' : ℝ} (hd'' : 0 ≤ d'') {sd c₀ : Fin p → ℝ} (hsd : ∀ i, 0 < sd i)
    (hc₀ : ∀ i, 0 < c₀ i) {m : Fin p → ℝ × ℝ → ℝ} (hm : ∀ i, Measurable (m i))
    {D : Fin p → Ω → ℝ} {U V₀ : Ω → ℝ} (hU : Measurable U) (hV₀ : Measurable V₀)
    (hUV₀_law : HasLaw (fun ω ↦ (U ω, V₀ ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ ((U ω, V₀ ω), (1 : ℝ))) P)
    (hD : ∀ i ω, D i ω = m i (U ω, V₀ ω) + c₀ i * V i ω) :
    P.real {ω | ∀ i, |D i ω| < d'' * sd i} =
      ∫ u : ℝ, ∫ v : ℝ, (∏ i : Fin p,
        (stdNormalCDF ((d'' * sd i - m i (u, v)) / c₀ i) -
          stdNormalCDF ((-d'' * sd i - m i (u, v)) / c₀ i))) *
        stdNormalPDF u * stdNormalPDF v := by
  have hev : {ω | ∀ i, |D i ω| < d'' * sd i} = {ω | ∀ i, |D i ω / sd i| < d'' * (1 : ℝ)} := by
    ext ω; simp only [mem_ofPred_eq, mul_one, abs_div, abs_of_pos (hsd _)]
    exact forall_congr' fun i ↦ (div_lt_iff₀ (hsd i)).symm
  rw [hev, prob_forall_abs_lt_mul_eq_integral zero_lt_one hd'' measurable_const
    (fun _ ↦ zero_lt_one) (hU.prodMk hV₀) (fun i ↦ (hm i).div_const (sd i))
    (fun i ↦ div_pos (hc₀ i) (hsd i)) hV_indep hV_law hindep
    (fun i ω ↦ by rw [div_one, hD i ω]; ring)]
  let g : ℝ × ℝ → ℝ := fun q ↦ ∏ i : Fin p,
    (stdNormalCDF ((d'' * sd i - m i q) / c₀ i) - stdNormalCDF ((-d'' * sd i - m i q) / c₀ i))
  have hg_meas : Measurable g := Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_stdNormalCDF.comp ((measurable_const.sub (hm i)).div_const (c₀ i))).sub
      (measurable_stdNormalCDF.comp ((measurable_const.sub (hm i)).div_const (c₀ i)))
  have hcongr : ∫ ω, (∏ i : Fin p,
      (stdNormalCDF ((d'' * ((1 : ℝ) / 1) - m i (U ω, V₀ ω) / sd i) / (c₀ i / sd i)) -
        stdNormalCDF ((-d'' * ((1 : ℝ) / 1) - m i (U ω, V₀ ω) / sd i) / (c₀ i / sd i)))) ∂P =
      ∫ ω, g (U ω, V₀ ω) ∂P := by
    congr 1 with ω; dsimp only [g]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsdi : sd i ≠ 0 := (hsd i).ne'
    refine congrArg₂ (· - ·) (congrArg stdNormalCDF ?_) (congrArg stdNormalCDF ?_) <;>
      { field_simp }
  rw [hcongr, ← integral_map (hU.prodMk hV₀).aemeasurable hg_meas.aestronglyMeasurable,
    hUV₀_law.map_eq,
    integral_gaussianReal_prod_eq g hg_meas (fun _ ↦ norm_prod_stdNormalCDF_sub_le_one _ _ _)]

private lemma prob_twoLatent_lt_mul_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {σ ν d' : ℝ} (hσ : 0 < σ) (hν : 0 < ν) {sd c₀ : Fin p → ℝ} (hsd : ∀ i, 0 < sd i)
    (hc₀ : ∀ i, 0 < c₀ i) {m : Fin p → ℝ × ℝ → ℝ} (hm : ∀ i, Measurable (m i))
    {D : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) {U V₀ : Ω → ℝ} (hU : Measurable U)
    (hV₀ : Measurable V₀)
    (hUV₀_law : HasLaw (fun ω ↦ (U ω, V₀ ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ ((U ω, V₀ ω), s ω)) P)
    (hsUV₀ : IndepFun s (fun ω ↦ (U ω, V₀ ω)) P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hD : ∀ i ω, D i ω / σ = m i (U ω, V₀ ω) + c₀ i * V i ω) :
    P.real {ω | ∀ i, D i ω < d' * sd i * s ω} =
      ∫ w in Ioi (0 : ℝ),
        (∫ u : ℝ, ∫ v : ℝ, (∏ i : Fin p, stdNormalCDF ((d' * w * sd i - m i (u, v)) / c₀ i)) *
          stdNormalPDF u * stdNormalPDF v) * chiSqScalePDF ν w := by
  have hev : {ω | ∀ i, D i ω < d' * sd i * s ω} = {ω | ∀ i, D i ω / sd i < d' * s ω} := by
    ext ω; simp only [mem_ofPred_eq]; refine forall_congr' fun i ↦ ?_
    rw [div_lt_iff₀ (hsd i)]; ring_nf
  rw [hev, prob_forall_lt_mul_eq_integral hσ hs (hU.prodMk hV₀) (fun i ↦ (hm i).div_const (sd i))
    (fun i ↦ div_pos (hc₀ i) (hsd i)) hV_indep hV_law hindep (fun i ω ↦ by
      have hsdi : sd i ≠ 0 := (hsd i).ne'
      calc (D i ω / sd i) / σ = (D i ω / σ) / sd i := by ring
        _ = (m i (U ω, V₀ ω) + c₀ i * V i ω) / sd i := by rw [hD i ω]
        _ = m i (U ω, V₀ ω) / sd i + (c₀ i / sd i) * V i ω := by field_simp)]
  let f : ℝ → ℝ × ℝ → ℝ := fun w q ↦ ∏ i : Fin p, stdNormalCDF ((d' * w * sd i - m i q) / c₀ i)
  have hf_meas : Measurable (Function.uncurry f) := Finset.measurable_prod Finset.univ fun i _ ↦
    measurable_stdNormalCDF.comp
      ((((measurable_const.mul measurable_fst).mul_const (sd i)).sub
        ((hm i).comp measurable_snd)).div_const (c₀ i))
  have hf_bound : ∀ w q, ‖f w q‖ ≤ 1 := fun _ _ ↦ by
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ stdNormalCDF_nonneg _)]
    exact finset_prod_le_one Finset.univ (fun i _ ↦ stdNormalCDF_nonneg _)
      fun i _ ↦ stdNormalCDF_le_one _
  have hcongr : ∫ ω, (∏ i : Fin p,
      stdNormalCDF ((d' * (s ω / σ) - m i (U ω, V₀ ω) / sd i) / (c₀ i / sd i))) ∂P =
      ∫ ω, f (s ω / σ) (U ω, V₀ ω) ∂P := by
    congr 1 with ω; dsimp only [f]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; have hsdi : sd i ≠ 0 := (hsd i).ne'; field_simp
  rw [hcongr, integral_prod_law_eq (hU.prodMk hV₀) hUV₀_law hs hν hw_law hsUV₀ f hf_meas hf_bound]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_; congr 1
  exact integral_gaussianReal_prod_eq (f w)
    (hf_meas.comp (measurable_const.prodMk measurable_id)) (hf_bound w)

private lemma prob_twoLatent_abs_lt_mul_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {σ ν d'' : ℝ} (hσ : 0 < σ) (hν : 0 < ν) (hd'' : 0 ≤ d'')
    {sd c₀ : Fin p → ℝ} (hsd : ∀ i, 0 < sd i) (hc₀ : ∀ i, 0 < c₀ i)
    {m : Fin p → ℝ × ℝ → ℝ} (hm : ∀ i, Measurable (m i))
    {D : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    {U V₀ : Ω → ℝ} (hU : Measurable U) (hV₀ : Measurable V₀)
    (hUV₀_law : HasLaw (fun ω ↦ (U ω, V₀ ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ ((U ω, V₀ ω), s ω)) P)
    (hsUV₀ : IndepFun s (fun ω ↦ (U ω, V₀ ω)) P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hD : ∀ i ω, D i ω / σ = m i (U ω, V₀ ω) + c₀ i * V i ω) :
    P.real {ω | ∀ i, |D i ω| < d'' * sd i * s ω} =
      ∫ w in Ioi (0 : ℝ),
        (∫ u : ℝ, ∫ v : ℝ, (∏ i : Fin p,
          (stdNormalCDF ((d'' * w * sd i - m i (u, v)) / c₀ i) -
            stdNormalCDF ((-d'' * w * sd i - m i (u, v)) / c₀ i))) *
          stdNormalPDF u * stdNormalPDF v) * chiSqScalePDF ν w := by
  have hev : {ω | ∀ i, |D i ω| < d'' * sd i * s ω} = {ω | ∀ i, |D i ω / sd i| < d'' * s ω} := by
    ext ω; simp only [mem_ofPred_eq, abs_div, abs_of_pos (hsd _)]
    refine forall_congr' fun i ↦ ?_; rw [div_lt_iff₀ (hsd i)]; ring_nf
  rw [hev, prob_forall_abs_lt_mul_eq_integral hσ hd'' hs hs_pos (hU.prodMk hV₀)
    (fun i ↦ (hm i).div_const (sd i)) (fun i ↦ div_pos (hc₀ i) (hsd i)) hV_indep hV_law hindep
    (fun i ω ↦ by
      have hsdi : sd i ≠ 0 := (hsd i).ne'
      calc (D i ω / sd i) / σ = (D i ω / σ) / sd i := by ring
        _ = (m i (U ω, V₀ ω) + c₀ i * V i ω) / sd i := by rw [hD i ω]
        _ = m i (U ω, V₀ ω) / sd i + (c₀ i / sd i) * V i ω := by field_simp)]
  let f : ℝ → ℝ × ℝ → ℝ := fun w q ↦ ∏ i : Fin p,
    (stdNormalCDF ((d'' * w * sd i - m i q) / c₀ i) -
      stdNormalCDF ((-d'' * w * sd i - m i q) / c₀ i))
  have hf_meas : Measurable (Function.uncurry f) := Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_stdNormalCDF.comp
      ((((measurable_const.mul measurable_fst).mul_const (sd i)).sub
        ((hm i).comp measurable_snd)).div_const (c₀ i))).sub
    (measurable_stdNormalCDF.comp
      ((((measurable_const.mul measurable_fst).mul_const (sd i)).sub
        ((hm i).comp measurable_snd)).div_const (c₀ i)))
  have hf_bound : ∀ w q, ‖f w q‖ ≤ 1 := fun _ _ ↦ norm_prod_stdNormalCDF_sub_le_one _ _ _
  have hcongr : ∫ ω, (∏ i : Fin p,
      (stdNormalCDF ((d'' * (s ω / σ) - m i (U ω, V₀ ω) / sd i) / (c₀ i / sd i)) -
        stdNormalCDF ((-d'' * (s ω / σ) - m i (U ω, V₀ ω) / sd i) / (c₀ i / sd i)))) ∂P =
      ∫ ω, f (s ω / σ) (U ω, V₀ ω) ∂P := by
    congr 1 with ω; dsimp only [f]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsdi : sd i ≠ 0 := (hsd i).ne'
    refine congrArg₂ (· - ·) (congrArg stdNormalCDF ?_) (congrArg stdNormalCDF ?_) <;>
      { field_simp }
  rw [hcongr, integral_prod_law_eq (hU.prodMk hV₀) hUV₀_law hs hν hw_law hsUV₀ f hf_meas hf_bound]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_; congr 1
  exact integral_gaussianReal_prod_eq (f w)
    (hf_meas.comp (measurable_const.prodMk measurable_id)) (hf_bound w)

/-! ### Section 1: Dunnett--Sobel Bivariate Equality (`eq:10`, `eq:11`, Section 1.1) -/

/-- At `p = 2`, the exponent `p / 2 = 2 / 2 = 1` in Dunnett--Sobel's one-sided bound
(`eq:10`) leaves the bivariate reduced integral unchanged. -/
theorem dunnettReducedOneSided_two_rpow_half (ρ ν d' : ℝ) :
    (dunnettReducedOneSided 2 ρ ν d') ^ ((2 : ℝ) / 2) = dunnettReducedOneSided 2 ρ ν d' := by
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h1, Real.rpow_one]

/-- At `p = 2`, the exponent `p / 2 = 2 / 2 = 1` in Dunnett--Sobel's two-sided bound
(`eq:11`) leaves the bivariate reduced integral unchanged. -/
theorem dunnettReducedTwoSided_two_rpow_half (ρ ν d'' : ℝ) :
    (dunnettReducedTwoSided 2 ρ ν d'') ^ ((2 : ℝ) / 2) = dunnettReducedTwoSided 2 ρ ν d'' := by
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h1, Real.rpow_one]

/-- **Dunnett--Sobel one-sided bivariate equality (`eq:10` at `p = 2`)**:
For `p = 2` equicorrelated contrasts at correlation `ρ ∈ [0, 1)`, the joint one-sided
probability equals the `(2 / 2)`-th power of the bivariate reduced integral. -/
theorem dunnettReducedOneSided_bivariate_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ σ ν d' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hν : 0 < ν)
    {z : Fin 2 → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s)
    {U : Ω → ℝ} (hU : Measurable U) (hU_law : HasLaw U (gaussianReal 0 1) P)
    {V : Fin 2 → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ (U ω, s ω)) P) (hsU : IndepFun s U P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hz : ∀ i ω, z i ω / σ = √ρ * U ω + √(1 - ρ) * V i ω) :
    P.real {ω | ∀ i : Fin 2, z i ω < d' * s ω} =
      (∫ w in Ioi (0 : ℝ),
        (∫ u : ℝ, (stdNormalCDF ((d' * w - √ρ * u) / √(1 - ρ))) ^ 2 * stdNormalPDF u) *
          chiSqScalePDF ν w) ^ ((2 : ℝ) / 2) := by
  have hlam : ∀ _ : Fin 2, |√ρ| < 1 := fun _ ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg ρ), ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ0 hρ1
  have h2 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [prob_productLoading_lt_mul_eq (d' := d') hσ hν hlam hs hU hU_law hV_indep hV_law hindep
    hsU hw_law (fun i ω ↦ by simpa [Real.sq_sqrt hρ0] using hz i ω),
    equicorrelated_oneSided_integral_eq 2 hρ0 ν d', h2, Real.rpow_one]

/-- **Dunnett--Sobel two-sided bivariate equality (`eq:11` at `p = 2`)**:
For `p = 2` equicorrelated contrasts at correlation `ρ ∈ [0, 1)`, the joint two-sided
probability equals the `(2 / 2)`-th power of the bivariate reduced integral. -/
theorem dunnettReducedTwoSided_bivariate_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ σ ν d'' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hν : 0 < ν) (hd'' : 0 ≤ d'')
    {z : Fin 2 → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    {U : Ω → ℝ} (hU : Measurable U) (hU_law : HasLaw U (gaussianReal 0 1) P)
    {V : Fin 2 → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ (U ω, s ω)) P) (hsU : IndepFun s U P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hz : ∀ i ω, z i ω / σ = √ρ * U ω + √(1 - ρ) * V i ω) :
    P.real {ω | ∀ i : Fin 2, |z i ω| < d'' * s ω} =
      (∫ w in Ioi (0 : ℝ),
        (∫ u : ℝ,
          (stdNormalCDF ((d'' * w + √ρ * u) / √(1 - ρ)) -
            stdNormalCDF ((-d'' * w + √ρ * u) / √(1 - ρ))) ^ 2 * stdNormalPDF u) *
          chiSqScalePDF ν w) ^ ((2 : ℝ) / 2) := by
  have hlam : ∀ _ : Fin 2, |√ρ| < 1 := fun _ ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg ρ), ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ0 hρ1
  have h2 : (2 : ℝ) / 2 = 1 := by norm_num
  rw [prob_productLoading_abs_lt_mul_eq hσ hν hd'' hlam hs hs_pos hU hU_law hV_indep
    hV_law hindep hsU hw_law (fun i ω ↦ by simpa [Real.sq_sqrt hρ0] using hz i ω),
    equicorrelated_twoSided_integral_eq 2 hρ0 ν d'', h2, Real.rpow_one]

/-- `p = 1` specialization of `mixedModelTwoSided` (`eq:11` at `p = 1`, `ρ = 1/2`). -/
theorem prob_mixedModelTwoSided_one_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {σ ν d'' : ℝ} (hσ : 0 < σ) (hν : 0 < ν) (hd'' : 0 ≤ d'')
    {z : Fin 1 → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    {U : Ω → ℝ} (hU : Measurable U) (hU_law : HasLaw U (gaussianReal 0 1) P)
    {V : Fin 1 → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ (U ω, s ω)) P) (hsU : IndepFun s U P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hz : ∀ i ω, z i ω / σ = √(1 / 2) * U ω + √(1 - 1 / 2) * V i ω) :
    P.real {ω | ∀ i : Fin 1, |z i ω| < d'' * s ω} =
      ∫ w in Ioi (0 : ℝ),
        (∫ v : ℝ,
          (stdNormalCDF (v + d'' * w * √2) - stdNormalCDF (v - d'' * w * √2)) *
            stdNormalPDF v) *
          chiSqScalePDF ν w := by
  have hlam : ∀ _ : Fin 1, |√(1 / 2 : ℝ)| < 1 := fun _ ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [prob_productLoading_abs_lt_mul_eq hσ hν hd'' hlam hs hs_pos hU hU_law hV_indep
    hV_law hindep hsU hw_law
    (fun i ω ↦ by simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hz i ω),
    equicorrelated_twoSided_integral_eq 1 (by norm_num) ν d'',
    balanced_mixedModel_twoSided_integral_eq 1 ν d'']
  simp

/-! ### Section 2: Studentized Range Algebraic Identity (`eq:d-from-q`, Section 1.3) -/

/-- On any nonempty finite set `s`, the maximum absolute pairwise difference equals the range
`max_{i ∈ s} Y_i - min_{i ∈ s} Y_i`. -/
theorem finset_sup_abs_sub_eq_sup_sub_inf {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (Y : ι → ℝ) :
    (s ×ˢ s).sup' (hs.product hs) (fun p : ι × ι ↦ |Y p.1 - Y p.2|) =
      s.sup' hs Y - s.inf' hs Y := by
  classical
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun p hp ↦ ?_
    rw [Finset.mem_product] at hp
    have := Finset.le_sup' Y hp.1; have := Finset.inf'_le Y hp.2
    have := Finset.le_sup' Y hp.2; have := Finset.inf'_le Y hp.1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · obtain ⟨imax, himax, hmax⟩ := Finset.exists_mem_eq_sup' hs Y
    obtain ⟨imin, himin, hmin⟩ := Finset.exists_mem_eq_inf' hs Y
    rw [hmax, hmin]
    have hmem : (imax, imin) ∈ s ×ˢ s := Finset.mem_product.mpr ⟨himax, himin⟩
    calc Y imax - Y imin ≤ |Y imax - Y imin| := le_abs_self _
      _ ≤ (s ×ˢ s).sup' (hs.product hs) (fun p : ι × ι ↦ |Y p.1 - Y p.2|) :=
        Finset.le_sup' (f := fun p : ι × ι ↦ |Y p.1 - Y p.2|) hmem

/-- For `k ≥ 1` and `Y : Fin k → ℝ`, the maximum absolute pairwise difference equals
`sup Y - inf Y`. -/
theorem sup_abs_sub_eq_sup_sub_inf {k : ℕ} (hk : 1 ≤ k) (Y : Fin k → ℝ) :
    (Finset.univ : Finset (Fin k × Fin k)).sup'
        (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hk⟩, ⟨0, hk⟩)⟩)
        (fun p : Fin k × Fin k ↦ |Y p.1 - Y p.2|) =
      Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) Y -
        Finset.univ.inf'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) Y := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  have h_eq : (Finset.univ : Finset (Fin k × Fin k)).sup'
        (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hk⟩, ⟨0, hk⟩)⟩)
        (fun p : Fin k × Fin k ↦ |Y p.1 - Y p.2|) =
      (Finset.univ ×ˢ Finset.univ).sup' (hne.product hne)
        (fun p : Fin k × Fin k ↦ |Y p.1 - Y p.2|) := by simp only [Finset.univ_product_univ]
  rw [h_eq, finset_sup_abs_sub_eq_sup_sub_inf Finset.univ hne Y]

/-- **Studentized range identity (`eq:d-from-q`)**:
For `s > 0`, `n > 0`, `Q = (sup Y - inf Y) / (s / √n)`, and
`t_{ij} = (Y_i - Y_j) / (s * √(2 / n))`, we have `max_{i,j} |t_{ij}| = Q / √2`. -/
theorem studentizedRange_eq_sqrt_two_mul_max_abs {k : ℕ} (hk : 1 ≤ k)
    {s n : ℝ} (hs : 0 < s) (hn : 0 < n) (Y : Fin k → ℝ) :
    let hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
    let hne2 : (Finset.univ : Finset (Fin k × Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨(⟨0, hk⟩, ⟨0, hk⟩)⟩
    let Q := (Finset.univ.sup' hne Y - Finset.univ.inf' hne Y) / (s / √n)
    Finset.univ.sup' hne2 (fun p : Fin k × Fin k ↦ |(Y p.1 - Y p.2) / (s * √(2 / n))|) =
      Q / √2 := by
  intro hne hne2 Q
  have hdenom : 0 < s * √(2 / n) := by positivity
  have hsup_div :
      Finset.univ.sup' hne2 (fun p : Fin k × Fin k ↦ |(Y p.1 - Y p.2) / (s * √(2 / n))|) =
      (Finset.univ.sup' hne2 (fun p : Fin k × Fin k ↦ |Y p.1 - Y p.2|)) / (s * √(2 / n)) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun p hp ↦ ?_; rw [abs_div, abs_of_pos hdenom]
      exact div_le_div_of_nonneg_right
        (Finset.le_sup' (f := fun q : Fin k × Fin k ↦ |Y q.1 - Y q.2|) hp) hdenom.le
    · rw [div_le_iff₀ hdenom]; refine Finset.sup'_le _ _ fun p hp ↦ ?_
      have hle := Finset.le_sup'
        (f := fun q : Fin k × Fin k ↦ |(Y q.1 - Y q.2) / (s * √(2 / n))|) hp
      rw [abs_div, abs_of_pos hdenom] at hle; exact (div_le_iff₀ hdenom).mp hle
  rw [hsup_div, sup_abs_sub_eq_sup_sub_inf hk Y]; dsimp only [Q]
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) n]
  have hsn : √n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hs0 : s ≠ 0 := hs.ne'
  field_simp

/-! ### Section 3: Pearson--Hartley and Tukey Studentized-Range Integrals (`eq:pearson-hartley`,
`eq:tukey-student`, Section 1.4) -/

/-- **Pearson--Hartley range probability integral (`eq:pearson-hartley`)**:
For `k ≥ 1` independent standard normal variables `Z_1, ..., Z_k` and `q ≥ 0`,
`P(max_i Z_i - min_i Z_i ≤ q) = k ∫_{-∞}^∞ φ(x) [Φ(x + q) - Φ(x)]^{k - 1} dx`. -/
theorem pearsonHartleyIntegral_eq_prob
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (hk : 1 ≤ k)
    {Z : Fin k → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    {q : ℝ} (hq : 0 ≤ q) :
    P.real {ω | ∀ i j, Z i ω - Z j ω ≤ q} =
      (k : ℝ) * ∫ x : ℝ, stdNormalPDF x * (stdNormalCDF (x + q) - stdNormalCDF x) ^ (k - 1) := by
  let E' : Fin k → Set Ω := fun m ↦
    {ω | ∀ j : {j : Fin k // j ≠ m}, Z m ω ≤ Z j.1 ω ∧ Z j.1 ω ≤ Z m ω + q}
  let E : Fin k → Set Ω := fun m ↦ E' m ∩ {ω | ∀ j : Fin k, j < m → Z m ω < Z j ω}
  have hunion : {ω | ∀ i j, Z i ω - Z j ω ≤ q} = ⋃ m : Fin k, E m := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, E, E']
    constructor
    · intro h
      have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
      let Smin : Finset (Fin k) :=
        Finset.univ.filter fun m ↦ Z m ω = Finset.univ.inf' hne (fun i ↦ Z i ω)
      obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_eq_inf' hne (fun i ↦ Z i ω)
      have hSmin : Smin.Nonempty := ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀.symm⟩⟩
      let m := Smin.min' hSmin
      have hm_mem := Finset.mem_filter.mp (Finset.min'_mem Smin hSmin)
      refine ⟨m, ⟨fun j ↦ ⟨?_, ?_⟩, fun j hj ↦ ?_⟩⟩
      · rw [hm_mem.2]; exact Finset.inf'_le (f := fun i ↦ Z i ω) (Finset.mem_univ j.1)
      · linarith [h j.1 m]
      · have hle : Z m ω ≤ Z j ω := by
          rw [hm_mem.2]; exact Finset.inf'_le (f := fun i ↦ Z i ω) (Finset.mem_univ j)
        refine lt_of_le_of_ne hle fun heq ↦ not_lt_of_ge ?_ hj
        exact Finset.min'_le Smin j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm.trans hm_mem.2⟩)
    · rintro ⟨m, ⟨hm, _⟩⟩ i j
      have hi : Z i ω ≤ Z m ω + q := by
        by_cases him : i = m
        · subst him; linarith
        · exact (hm ⟨i, him⟩).2
      have hj : Z m ω ≤ Z j ω := by
        by_cases hjm : j = m
        · subst hjm; exact le_rfl
        · exact (hm ⟨j, hjm⟩).1
      linarith
  have hdisj : Pairwise fun m₁ m₂ ↦ Disjoint (E m₁) (E m₂) := by
    intro m₁ m₂ hm12; rw [Set.disjoint_left]; intro ω h1 h2
    rcases lt_or_gt_of_ne hm12 with hlt | hgt
    · exact not_lt_of_ge (h1.1 ⟨m₂, hm12.symm⟩).1 (h2.2 m₁ hlt)
    · exact not_lt_of_ge (h2.1 ⟨m₁, hm12⟩).1 (h1.2 m₂ hgt)
  have hE'_meas : ∀ m : Fin k, MeasurableSet (E' m) := fun m ↦ by
    have heq : E' m = ⋂ j : {j : Fin k // j ≠ m},
        ({ω | Z m ω ≤ Z j.1 ω} ∩ {ω | Z j.1 ω ≤ Z m ω + q}) := by ext ω; simp [E']
    rw [heq]; exact MeasurableSet.iInter fun j ↦
      (measurableSet_le (hZ m) (hZ j.1)).inter (measurableSet_le (hZ j.1) ((hZ m).add_const q))
  have hE_meas : ∀ m : Fin k, MeasurableSet (E m) := fun m ↦ by
    refine (hE'_meas m).inter ?_
    have heq : {ω | ∀ j : Fin k, j < m → Z m ω < Z j ω} =
        ⋂ j : {j : Fin k // j < m}, {ω | Z m ω < Z j.1 ω} := by ext ω; simp
    rw [heq]; exact MeasurableSet.iInter fun j ↦ measurableSet_lt (hZ m) (hZ j.1)
  have hsum_union : ∀ S : Finset (Fin k), P.real (⋃ m ∈ S, E m) = ∑ m ∈ S, P.real (E m) := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
        measureReal_union (h₂ := measure_ne_top P _)
          (Set.disjoint_iUnion₂_right.mpr fun m hm ↦ hdisj (ne_of_mem_of_not_mem hm ha).symm)
          (Finset.measurableSet_biUnion S fun m _ ↦ hE_meas m), ih]
  have hbi : (⋃ m ∈ (Finset.univ : Finset (Fin k)), E m) = ⋃ m : Fin k, E m := by ext ω; simp
  rw [hunion, ← hbi, hsum_union]
  have hterm : ∀ m : Fin k,
      P.real (E m) =
        ∫ x : ℝ, stdNormalPDF x * (stdNormalCDF (x + q) - stdNormalCDF x) ^ (k - 1) := by
    intro m
    have hae_eq : E m =ᵐ[P] E' m := by
      have h_ae : ∀ᵐ ω ∂P, ∀ j : {j : Fin k // j ≠ m}, Z m ω ≠ Z j.1 ω := by
        rw [ae_all_iff]
        intro j
        exact ae_iff.mpr (by
          simpa only [ne_eq, not_not] using measure_eq_zero_of_indepFun_gaussianReal
            (hZ_indep.indepFun j.2.symm) (hZ_law m) (hZ_law j.1))
      filter_upwards [h_ae] with ω hω
      simp only [E, E', mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hj ↦
        lt_of_le_of_ne (h ⟨j, ne_of_lt hj⟩).1 (hω ⟨j, ne_of_lt hj⟩)⟩⟩
    rw [measureReal_congr hae_eq]
    let Y : Ω → ({j : Fin k // j ≠ m} → ℝ) := fun ω j ↦ Z j.1 ω
    have hY_meas : Measurable Y := Measurable.of_eval fun j ↦ hZ j.1
    have hInd_mY : IndepFun (Z m) Y P := by
      have hd : Disjoint ({m} : Finset (Fin k)) (Finset.univ.erase m) :=
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase m Finset.univ)
      exact (hZ_indep.indepFun_finset ({m}) (Finset.univ.erase m) hd hZ).comp
        (measurable_pi_apply ⟨m, Finset.mem_singleton_self m⟩)
        (Measurable.of_eval fun j : {j : Fin k // j ≠ m} ↦
          measurable_pi_apply ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩)
    have hY_law : P.map Y = Measure.pi fun _ : {j : Fin k // j ≠ m} ↦ gaussianReal 0 1 := by
      have hsub := hZ_indep.precomp (Subtype.val_injective (p := (· ≠ m)))
      rw [iIndepFun_iff_map_fun_eq_pi_map fun j : {j : Fin k // j ≠ m} ↦ (hZ j.1).aemeasurable]
        at hsub
      rw [hsub]; simp_rw [fun j : {j : Fin k // j ≠ m} ↦ (hZ_law j.1).map_eq]
    have hmap_pair : P.map (fun ω ↦ (Z m ω, Y ω)) =
        (gaussianReal 0 1).prod (Measure.pi fun _ : {j : Fin k // j ≠ m} ↦ gaussianReal 0 1) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hZ m).aemeasurable hY_meas.aemeasurable).mp
        hInd_mY, (hZ_law m).map_eq, hY_law]
    let B : Set (ℝ × ({j : Fin k // j ≠ m} → ℝ)) :=
      {p | ∀ j : {j : Fin k // j ≠ m}, p.1 ≤ p.2 j ∧ p.2 j ≤ p.1 + q}
    have hB_meas : MeasurableSet B := by
      have heq : B = ⋂ j : {j : Fin k // j ≠ m},
          ({p : ℝ × ({j : Fin k // j ≠ m} → ℝ) | p.1 ≤ p.2 j} ∩
            {p : ℝ × ({j : Fin k // j ≠ m} → ℝ) | p.2 j ≤ p.1 + q}) := by ext p; simp [B]
      rw [heq]
      refine MeasurableSet.iInter fun j ↦ MeasurableSet.inter ?_ ?_
      · exact measurableSet_le measurable_fst ((measurable_pi_apply j).comp measurable_snd)
      · exact measurableSet_le ((measurable_pi_apply j).comp measurable_snd)
          (measurable_fst.add_const q)
    have hpre : E' m = (fun ω ↦ (Z m ω, Y ω)) ⁻¹' B := by ext ω; simp [E', B, Y]
    rw [hpre, measureReal_def, ← Measure.map_apply ((hZ m).prodMk hY_meas) hB_meas,
      hmap_pair, ← measureReal_def, ← integral_indicator_one hB_meas,
      integral_prod _ (Integrable.of_bound
        (f := B.indicator (1 : ℝ × ({j : Fin k // j ≠ m} → ℝ) → ℝ))
        (measurable_const.indicator hB_meas).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun p ↦ by by_cases hp : p ∈ B <;> simp [hp]))]
    have hinner : ∀ x : ℝ,
        ∫ y : {j : Fin k // j ≠ m} → ℝ,
          B.indicator (1 : ℝ × ({j : Fin k // j ≠ m} → ℝ) → ℝ) (x, y)
          ∂(Measure.pi fun _ : {j : Fin k // j ≠ m} ↦ gaussianReal 0 1) =
        (stdNormalCDF (x + q) - stdNormalCDF x) ^ (k - 1) := by
      intro x
      let Bx : Set ({j : Fin k // j ≠ m} → ℝ) := Set.pi Set.univ fun _ ↦ Icc x (x + q)
      have hind_eq : (fun y : {j : Fin k // j ≠ m} → ℝ ↦
            B.indicator (1 : ℝ × ({j : Fin k // j ≠ m} → ℝ) → ℝ) (x, y)) =
          Bx.indicator (1 : ({j : Fin k // j ≠ m} → ℝ) → ℝ) := by
        ext y; by_cases hy : y ∈ Bx
        · have hy' : (x, y) ∈ B := fun j ↦ ⟨(hy j trivial).1, (hy j trivial).2⟩; simp [hy, hy']
        · have hy' : (x, y) ∉ B := fun hB ↦ hy fun j _ ↦ ⟨(hB j).1, (hB j).2⟩; simp [hy, hy']
      rw [hind_eq, integral_indicator_one (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
        measureReal_def, Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
        Fintype.card_unique, Fintype.card_fin]
      rw [ENNReal.toReal_pow]; congr 1; exact gaussianReal_zero_one_real_Icc_of_le (by linarith)
    simp_rw [hinner]
    have hγ : (gaussianReal 0 1 : Measure ℝ) =
        volume.withDensity fun x ↦ ENNReal.ofReal (stdNormalPDF x) := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
      congr 1 with x; rw [stdNormalPDF_def]
    rw [hγ, TauCeti.Probability.integral_withDensity_ofReal
      measurable_stdNormalPDF.aemeasurable (Filter.Eventually.of_forall stdNormalPDF_nonneg)]
    simp only [smul_eq_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Tukey studentized-range probability double integral (`eq:tukey-student`)**:
Mixing the range inequality `max_{i,j} (Z_i - Z_j) ≤ q (s / σ)` over an independent scale
`s > 0` with `w = s / σ` having density `chiSqScalePDF ν` yields the Tukey double
integral. -/
theorem tukeyStudentizedRange_eq_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (hk : 1 ≤ k)
    {σ ν q : ℝ} (_hσ : 0 < σ) (hν : 0 < ν) (hq : 0 ≤ q)
    {Z : Fin k → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    {s : Ω → ℝ} (hs : Measurable s)
    (hsZ : IndepFun s (fun ω i ↦ Z i ω) P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P) :
    P.real {ω | ∀ i j, Z i ω - Z j ω ≤ q * (s ω / σ)} =
      ∫ w in Ioi (0 : ℝ),
        ((k : ℝ) *
          ∫ x : ℝ, stdNormalPDF x * (stdNormalCDF (x + q * w) - stdNormalCDF x) ^ (k - 1)) *
          chiSqScalePDF ν w := by
  have hZ_vec_meas : Measurable (fun ω i ↦ Z i ω) := Measurable.of_eval hZ
  let w : Ω → ℝ := fun ω ↦ s ω / σ
  have hw_meas : Measurable w := hs.div_const σ
  have : IsFiniteMeasure (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) := by
    rw [← hw_law.map_eq]; infer_instance
  have hmap : P.map (fun ω ↦ (w ω, fun i ↦ Z i ω)) =
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)).prod
        (P.map (fun ω i ↦ Z i ω)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hw_meas.aemeasurable hZ_vec_meas.aemeasurable).mp
      (hsZ.comp (measurable_id.div_const σ) measurable_id), hw_law.map_eq]
  let E : Set (ℝ × (Fin k → ℝ)) := {p | ∀ i j, p.2 i - p.2 j ≤ q * p.1}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋂ i : Fin k, ⋂ j : Fin k,
        {p : ℝ × (Fin k → ℝ) | p.2 i - p.2 j ≤ q * p.1} := by ext p; simp [E]
    rw [heq]; exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_le (((measurable_pi_apply i).comp measurable_snd).sub
        ((measurable_pi_apply j).comp measurable_snd)) (measurable_fst.const_mul q)
  have hpre : {ω | ∀ i j, Z i ω - Z j ω ≤ q * (s ω / σ)} =
      (fun ω ↦ (w ω, fun i ↦ Z i ω)) ⁻¹' E := by ext ω; simp [E, w]
  rw [hpre, measureReal_def, ← Measure.map_apply (hw_meas.prodMk hZ_vec_meas) hE_meas,
    hmap, ← measureReal_def, ← integral_indicator_one hE_meas,
    integral_prod_chiSqScalePDF_eq hν (Integrable.of_bound
      (f := E.indicator (1 : ℝ × (Fin k → ℝ) → ℝ))
      (measurable_const.indicator hE_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by by_cases hp : p ∈ E <;> simp [hp]))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hinner : ∫ z : Fin k → ℝ, E.indicator (1 : ℝ × (Fin k → ℝ) → ℝ) (r, z)
      ∂(P.map (fun ω i ↦ Z i ω)) = P.real {ω | ∀ i j, Z i ω - Z j ω ≤ q * r} := by
    let Er : Set (Fin k → ℝ) := {z | ∀ i j, z i - z j ≤ q * r}
    have hEr_meas : MeasurableSet Er := by
      have heq : Er = ⋂ i : Fin k, ⋂ j : Fin k, {z : Fin k → ℝ | z i - z j ≤ q * r} := by
        ext z; simp [Er]
      rw [heq]; exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        measurableSet_le ((measurable_pi_apply i).sub (measurable_pi_apply j)) measurable_const
    have hind_eq : (fun z : Fin k → ℝ ↦ E.indicator (1 : ℝ × (Fin k → ℝ) → ℝ) (r, z)) =
        Er.indicator (1 : (Fin k → ℝ) → ℝ) := by
      ext z; by_cases hz : ∀ i j, z i ≤ q * r + z j <;> simp [E, Er, hz]
    rw [hind_eq, integral_indicator_one hEr_meas, measureReal_def,
      Measure.map_apply hZ_vec_meas hEr_meas]; rfl
  rw [hinner, pearsonHartleyIntegral_eq_prob hk hZ hZ_indep hZ_law (mul_nonneg hq (le_of_lt hr))]

/-! ### Section 4: Conditional Reductions for CSH, Random Slope, Factor-Analytic, and Split-Plot -/

/-- **Known-variance CSH one-sided reduction (`eq:csh-one`)**. -/
theorem prob_csh_knownVar_lt_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {σ₀ ρ d' : ℝ} (hσ₀ : 0 < σ₀) (hρ : ρ < 1) {σ : Fin p → ℝ} (hσ : ∀ i, 0 < σ i)
    {D : Fin p → Ω → ℝ} {U V₀ : Ω → ℝ} (hU : Measurable U) (hV₀ : Measurable V₀)
    (hUV₀_law : HasLaw (fun ω ↦ (U ω, V₀ ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ ((U ω, V₀ ω), (1 : ℝ))) P)
    (hD : ∀ i ω, D i ω =
      (√ρ * (σ i - σ₀) * U ω - σ₀ * √(1 - ρ) * V₀ ω) + σ i * √(1 - ρ) * V i ω) :
    P.real {ω | ∀ i, D i ω < d' * √(σ i ^ 2 + σ₀ ^ 2 - 2 * ρ * σ i * σ₀)} =
      cshKnownVarOneSided p σ₀ σ ρ d' := by
  rw [prob_twoLatent_knownVar_lt_eq
    (m := fun i q ↦ √ρ * (σ i - σ₀) * q.1 - σ₀ * √(1 - ρ) * q.2)
    (fun i ↦ csh_contrast_sd_pos hσ₀ (hσ i) hρ)
    (fun i ↦ mul_pos (hσ i) (Real.sqrt_pos.mpr (sub_pos.mpr hρ)))
    (fun _ ↦ by fun_prop)
    hU hV₀ hUV₀_law hV_indep hV_law hindep hD, cshKnownVarOneSided_def]

/-- **Known-variance CSH two-sided reduction (`eq:csh-two`)**. -/
theorem prob_csh_knownVar_abs_lt_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {σ₀ ρ d'' : ℝ} (hσ₀ : 0 < σ₀) (hρ : ρ < 1) (hd'' : 0 ≤ d'')
    {σ : Fin p → ℝ} (hσ : ∀ i, 0 < σ i)
    {D : Fin p → Ω → ℝ} {U V₀ : Ω → ℝ} (hU : Measurable U) (hV₀ : Measurable V₀)
    (hUV₀_law : HasLaw (fun ω ↦ (U ω, V₀ ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ ((U ω, V₀ ω), (1 : ℝ))) P)
    (hD : ∀ i ω, D i ω =
      (√ρ * (σ i - σ₀) * U ω - σ₀ * √(1 - ρ) * V₀ ω) + σ i * √(1 - ρ) * V i ω) :
    P.real {ω | ∀ i, |D i ω| < d'' * √(σ i ^ 2 + σ₀ ^ 2 - 2 * ρ * σ i * σ₀)} =
      cshKnownVarTwoSided p σ₀ σ ρ d'' := by
  rw [prob_twoLatent_knownVar_abs_lt_eq hd''
    (m := fun i q ↦ √ρ * (σ i - σ₀) * q.1 - σ₀ * √(1 - ρ) * q.2)
    (fun i ↦ csh_contrast_sd_pos hσ₀ (hσ i) hρ)
    (fun i ↦ mul_pos (hσ i) (Real.sqrt_pos.mpr (sub_pos.mpr hρ)))
    (fun _ ↦ by fun_prop)
    hU hV₀ hUV₀_law hV_indep hV_law hindep hD, cshKnownVarTwoSided_def]

/-- **Scale-mixture CSH one-sided reduction (`eq:csh-w` one-sided)**. -/
theorem prob_csh_lt_mul_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {a₀ σ ρ ν d' : ℝ} (ha₀ : 0 < a₀) (hσ : 0 < σ) (hρ : ρ < 1) (hν : 0 < ν)
    {a : Fin p → ℝ} (ha : ∀ i, 0 < a i)
    {D : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s)
    {U V₀ : Ω → ℝ} (hU : Measurable U) (hV₀ : Measurable V₀)
    (hUV₀_law : HasLaw (fun ω ↦ (U ω, V₀ ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ ((U ω, V₀ ω), s ω)) P)
    (hsUV₀ : IndepFun s (fun ω ↦ (U ω, V₀ ω)) P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hD : ∀ i ω, D i ω / σ =
      (√ρ * (a i - a₀) * U ω - a₀ * √(1 - ρ) * V₀ ω) + a i * √(1 - ρ) * V i ω) :
    P.real {ω | ∀ i, D i ω < d' * √(a i ^ 2 + a₀ ^ 2 - 2 * ρ * a i * a₀) * s ω} =
      cshOneSidedIntegral p a₀ a ρ ν d' := by
  rw [prob_twoLatent_lt_mul_eq hσ hν
    (m := fun i q ↦ √ρ * (a i - a₀) * q.1 - a₀ * √(1 - ρ) * q.2)
    (fun i ↦ csh_contrast_sd_pos ha₀ (ha i) hρ)
    (fun i ↦ mul_pos (ha i) (Real.sqrt_pos.mpr (sub_pos.mpr hρ)))
    (fun _ ↦ by fun_prop)
    hs hU hV₀ hUV₀_law hV_indep hV_law hindep hsUV₀ hw_law hD, cshOneSidedIntegral_def]
  dsimp only
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  rw [cshKnownVarOneSided_def]

/-- **Scale-mixture CSH two-sided reduction (`eq:csh-w` two-sided)**. -/
theorem prob_csh_abs_lt_mul_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {a₀ σ ρ ν d'' : ℝ} (ha₀ : 0 < a₀) (hσ : 0 < σ) (hρ : ρ < 1) (hν : 0 < ν)
    (hd'' : 0 ≤ d'')
    {a : Fin p → ℝ} (ha : ∀ i, 0 < a i)
    {D : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    {U V₀ : Ω → ℝ} (hU : Measurable U) (hV₀ : Measurable V₀)
    (hUV₀_law : HasLaw (fun ω ↦ (U ω, V₀ ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ ((U ω, V₀ ω), s ω)) P)
    (hsUV₀ : IndepFun s (fun ω ↦ (U ω, V₀ ω)) P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hD : ∀ i ω, D i ω / σ =
      (√ρ * (a i - a₀) * U ω - a₀ * √(1 - ρ) * V₀ ω) + a i * √(1 - ρ) * V i ω) :
    P.real {ω | ∀ i, |D i ω| < d'' * √(a i ^ 2 + a₀ ^ 2 - 2 * ρ * a i * a₀) * s ω} =
      cshTwoSidedIntegral p a₀ a ρ ν d'' := by
  rw [prob_twoLatent_abs_lt_mul_eq hσ hν hd''
    (m := fun i q ↦ √ρ * (a i - a₀) * q.1 - a₀ * √(1 - ρ) * q.2)
    (fun i ↦ csh_contrast_sd_pos ha₀ (ha i) hρ)
    (fun i ↦ mul_pos (ha i) (Real.sqrt_pos.mpr (sub_pos.mpr hρ)))
    (fun _ ↦ by fun_prop)
    hs hs_pos hU hV₀ hUV₀_law hV_indep hV_law hindep hsUV₀ hw_law hD, cshTwoSidedIntegral_def]
  dsimp only
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  rw [cshKnownVarTwoSided_def]
  congr 1; congr 1 with u; congr 1 with v; congr 2
  refine Finset.prod_congr (rfl : (Finset.univ : Finset (Fin p)) = Finset.univ) fun i _ ↦ ?_
  congr 2; congr 1; ring

/-- **Random-slope one-sided reduction (`eq:rs-one`)**. -/
theorem prob_randomSlope_lt_mul_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {γ σ ν d' : ℝ} (hγ : 0 ≤ γ) (hσ : 0 < σ) (hν : 0 < ν)
    {D : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s)
    {U V₀ : Ω → ℝ} (hU : Measurable U) (hV₀ : Measurable V₀)
    (hUV₀_law : HasLaw (fun ω ↦ (U ω, V₀ ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ ((U ω, V₀ ω), s ω)) P)
    (hsUV₀ : IndepFun s (fun ω ↦ (U ω, V₀ ω)) P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hD : ∀ i ω, D i ω / σ = ((i : ℝ) + 1) * √γ * U ω + V i ω - V₀ ω) :
    P.real {ω | ∀ i, D i ω < d' * √(((i : ℝ) + 1) ^ 2 * γ + 2) * s ω} =
      randomSlopeOneSidedIntegral p γ ν d' := by
  rw [prob_twoLatent_lt_mul_eq hσ hν
    (m := fun i q ↦ ((i : ℝ) + 1) * √γ * q.1 - q.2)
    (fun i ↦ Real.sqrt_pos.mpr (by have := sq_nonneg ((i : ℝ) + 1); nlinarith))
    (fun _ ↦ zero_lt_one) (fun _ ↦ by fun_prop)
    hs hU hV₀ hUV₀_law hV_indep hV_law hindep hsUV₀ hw_law
    (fun i ω ↦ by rw [hD i ω]; ring), randomSlopeOneSidedIntegral_def]
  simp only [div_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  rw [← integral_mul_const]; congr 1 with u; rw [← integral_mul_const]; congr 1 with v; congr 3
  refine Finset.prod_congr (rfl : (Finset.univ : Finset (Fin p)) = Finset.univ) fun i _ ↦ ?_
  congr 1; ring

/-- **Random-slope two-sided reduction (`eq:rs-two`)**. -/
theorem prob_randomSlope_abs_lt_mul_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {γ σ ν d'' : ℝ} (hγ : 0 ≤ γ) (hσ : 0 < σ) (hν : 0 < ν) (hd'' : 0 ≤ d'')
    {D : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    {U V₀ : Ω → ℝ} (hU : Measurable U) (hV₀ : Measurable V₀)
    (hUV₀_law : HasLaw (fun ω ↦ (U ω, V₀ ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ ((U ω, V₀ ω), s ω)) P)
    (hsUV₀ : IndepFun s (fun ω ↦ (U ω, V₀ ω)) P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hD : ∀ i ω, D i ω / σ = ((i : ℝ) + 1) * √γ * U ω + V i ω - V₀ ω) :
    P.real {ω | ∀ i, |D i ω| < d'' * √(((i : ℝ) + 1) ^ 2 * γ + 2) * s ω} =
      randomSlopeTwoSidedIntegral p γ ν d'' := by
  rw [prob_twoLatent_abs_lt_mul_eq hσ hν hd''
    (m := fun i q ↦ ((i : ℝ) + 1) * √γ * q.1 - q.2)
    (fun i ↦ Real.sqrt_pos.mpr (by have := sq_nonneg ((i : ℝ) + 1); nlinarith))
    (fun _ ↦ zero_lt_one) (fun _ ↦ by fun_prop)
    hs hs_pos hU hV₀ hUV₀_law hV_indep hV_law hindep hsUV₀ hw_law
    (fun i ω ↦ by rw [hD i ω]; ring), randomSlopeTwoSidedIntegral_def]
  simp only [div_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  rw [← integral_mul_const]; congr 1 with u; rw [← integral_mul_const]; congr 1 with v; congr 3
  refine Finset.prod_congr (rfl : (Finset.univ : Finset (Fin p)) = Finset.univ) fun i _ ↦ ?_
  congr 2 <;> ring

/-- **Factor-analytic residual two-sided reduction (`eq:fa-two`)**. -/
theorem prob_factorAnalytic_abs_lt_mul_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ} {α₀ β₀ σ ν d'' : ℝ} (hβ₀ : 0 < β₀) (hσ : 0 < σ) (hν : 0 < ν) (hd'' : 0 ≤ d'')
    {α : Fin p → ℝ} {β : Fin p → ℝ} (hβ : ∀ i, 0 < β i)
    {D : Fin p → Ω → ℝ} {s : Ω → ℝ} (hs : Measurable s) (hs_pos : ∀ ω, 0 < s ω)
    {U V₀ : Ω → ℝ} (hU : Measurable U) (hV₀ : Measurable V₀)
    (hUV₀_law : HasLaw (fun ω ↦ (U ω, V₀ ω)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
    {V : Fin p → Ω → ℝ} (hV_indep : iIndepFun V P) (hV_law : ∀ i, HasLaw (V i) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω i ↦ V i ω) (fun ω ↦ ((U ω, V₀ ω), s ω)) P)
    (hsUV₀ : IndepFun s (fun ω ↦ (U ω, V₀ ω)) P)
    (hw_law : HasLaw (fun ω ↦ s ω / σ)
      (volume.withDensity fun r ↦ ENNReal.ofReal (chiSqScalePDF ν r)) P)
    (hD : ∀ i ω, D i ω / σ = (α i - α₀) * U ω + √(β i) * V i ω - √β₀ * V₀ ω) :
    P.real {ω | ∀ i, |D i ω| < d'' * √((α i - α₀) ^ 2 + β i + β₀) * s ω} =
      factorAnalyticTwoSidedIntegral p α₀ β₀ α β ν d'' := by
  rw [prob_twoLatent_abs_lt_mul_eq hσ hν hd''
    (m := fun i q ↦ (α i - α₀) * q.1 - √β₀ * q.2)
    (fun i ↦ Real.sqrt_pos.mpr (by have := sq_nonneg (α i - α₀); linarith [hβ i]))
    (fun i ↦ Real.sqrt_pos.mpr (hβ i)) (fun _ ↦ by fun_prop)
    hs hs_pos hU hV₀ hUV₀_law hV_indep hV_law hindep hsUV₀ hw_law
    (fun i ω ↦ by rw [hD i ω]; ring), factorAnalyticTwoSidedIntegral_def]
  simp only; refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  rw [← integral_mul_const]; congr 1 with u; rw [← integral_mul_const]

/-- **Split-plot known-variance two-sided reduction (`eq:mm-cross`)**. -/
theorem prob_splitPlot_knownVar_abs_lt_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {p q : ℕ} {ρY d'' : ℝ} (hρY : ρY < 1) (hd'' : 0 ≤ d'')
    {z : Fin p → Fin q → Ω → ℝ}
    {U : Fin (p + 1) → Ω → ℝ} (hU : ∀ m, Measurable (U m))
    {V₀ : Fin q → Ω → ℝ} (hV₀ : ∀ j, Measurable (V₀ j))
    (hUV₀_law : HasLaw (fun ω ↦ (fun m ↦ U m ω, fun j ↦ V₀ j ω))
      ((Measure.pi fun _ : Fin (p + 1) ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1)) P)
    {V : Fin p → Fin q → Ω → ℝ}
    (hV_indep : iIndepFun (fun idx : Fin p × Fin q ↦ V idx.1 idx.2) P)
    (hV_law : ∀ i j, HasLaw (V i j) (gaussianReal 0 1) P)
    (hindep : IndepFun (fun ω (idx : Fin p × Fin q) ↦ V idx.1 idx.2 ω)
      (fun ω ↦ ((fun m ↦ U m ω, fun j ↦ V₀ j ω), (1 : ℝ))) P)
    (hz : ∀ i j ω, z i j ω =
      (√ρY * (U i.succ ω - U 0 ω) + √(1 - ρY) * (V i j ω - V₀ j ω)) / √2) :
    P.real {ω | ∀ (i : Fin p) (j : Fin q), |z i j ω| < d''} =
      splitPlotKnownVarTwoSided p q ρY d'' := by
  let e : Fin (p * q) ≃ Fin p × Fin q := finProdFinEquiv.symm
  have hindep' : IndepFun (fun ω (idx : Fin (p * q)) ↦ V (e idx).1 (e idx).2 ω)
      (fun ω ↦ ((fun m ↦ U m ω, fun j ↦ V₀ j ω), (1 : ℝ))) P :=
    hindep.comp (Measurable.of_eval fun idx ↦ measurable_pi_apply (e idx)) measurable_id
  have hev : {ω | ∀ (i : Fin p) (j : Fin q), |z i j ω| < d''} =
      {ω | ∀ idx : Fin (p * q), |z (e idx).1 (e idx).2 ω| < d'' * (1 : ℝ)} := by
    ext ω; simp only [mem_ofPred_eq, mul_one]
    exact ⟨fun h idx ↦ h (e idx).1 (e idx).2, fun h i j ↦ by simpa [e] using h (e.symm (i, j))⟩
  rw [hev, prob_forall_abs_lt_mul_eq_integral
    (a := fun (idx : Fin (p * q)) (uv : (Fin (p + 1) → ℝ) × (Fin q → ℝ)) ↦
      (√ρY * (uv.1 (e idx).1.succ - uv.1 0) - √(1 - ρY) * uv.2 (e idx).2) / √2)
    (c := fun _ : Fin (p * q) ↦ √(1 - ρY) / √2)
    zero_lt_one hd'' measurable_const
    (fun _ ↦ zero_lt_one) ((Measurable.of_eval hU).prodMk (Measurable.of_eval hV₀))
    (fun _ ↦ by fun_prop)
    (fun _ ↦ div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hρY)) (Real.sqrt_pos.mpr (by norm_num)))
    (hV_indep.precomp e.injective) (fun idx ↦ hV_law (e idx).1 (e idx).2) hindep'
    (fun idx ω ↦ by rw [div_one, hz (e idx).1 (e idx).2 ω]; ring)]
  let g : (Fin (p + 1) → ℝ) × (Fin q → ℝ) → ℝ := fun uv ↦ ∏ i : Fin p, ∏ j : Fin q,
    (stdNormalCDF (uv.2 j - √ρY * (uv.1 i.succ - uv.1 0) / √(1 - ρY) + d'' * √2 / √(1 - ρY)) -
      stdNormalCDF (uv.2 j - √ρY * (uv.1 i.succ - uv.1 0) / √(1 - ρY) - d'' * √2 / √(1 - ρY)))
  have hg_meas : Measurable g := Finset.measurable_prod Finset.univ fun i _ ↦
    Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_stdNormalCDF.comp (by fun_prop)).sub (measurable_stdNormalCDF.comp (by fun_prop))
  have hcongr : ∫ ω, (∏ idx : Fin (p * q),
      (stdNormalCDF ((d'' * ((1 : ℝ) / 1) -
          (√ρY * (U (e idx).1.succ ω - U 0 ω) - √(1 - ρY) * V₀ (e idx).2 ω) / √2) /
        (√(1 - ρY) / √2)) -
        stdNormalCDF ((-d'' * ((1 : ℝ) / 1) -
          (√ρY * (U (e idx).1.succ ω - U 0 ω) - √(1 - ρY) * V₀ (e idx).2 ω) / √2) /
        (√(1 - ρY) / √2)))) ∂P =
      ∫ uv, g uv ∂((Measure.pi fun _ : Fin (p + 1) ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1)) := by
    have hfun : (fun ω ↦ ∏ idx : Fin (p * q),
        (stdNormalCDF ((d'' * ((1 : ℝ) / 1) -
            (√ρY * (U (e idx).1.succ ω - U 0 ω) - √(1 - ρY) * V₀ (e idx).2 ω) / √2) /
          (√(1 - ρY) / √2)) -
          stdNormalCDF ((-d'' * ((1 : ℝ) / 1) -
            (√ρY * (U (e idx).1.succ ω - U 0 ω) - √(1 - ρY) * V₀ (e idx).2 ω) / √2) /
          (√(1 - ρY) / √2)))) =
        g ∘ (fun ω ↦ (fun m ↦ U m ω, fun j ↦ V₀ j ω)) := by
      ext ω; dsimp only [g, Function.comp_apply]
      refine (Equiv.prod_comp e
        (fun idx : Fin p × Fin q ↦
          stdNormalCDF ((d'' * ((1 : ℝ) / 1) -
              (√ρY * (U idx.1.succ ω - U 0 ω) - √(1 - ρY) * V₀ idx.2 ω) / √2) /
            (√(1 - ρY) / √2)) -
            stdNormalCDF ((-d'' * ((1 : ℝ) / 1) -
              (√ρY * (U idx.1.succ ω - U 0 ω) - √(1 - ρY) * V₀ idx.2 ω) / √2) /
            (√(1 - ρY) / √2)))).trans ?_
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      have hden : √(1 - ρY) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hρY)).ne'
      have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      refine congrArg₂ (· - ·) (congrArg stdNormalCDF ?_) (congrArg stdNormalCDF ?_) <;>
        { field_simp; ring }
    rw [congrArg (integral P) hfun]
    change ∫ ω, g (fun m ↦ U m ω, fun j ↦ V₀ j ω) ∂P = _
    rw [← integral_map ((Measurable.of_eval hU).prodMk (Measurable.of_eval hV₀)).aemeasurable
      hg_meas.aestronglyMeasurable, hUV₀_law.map_eq]
  rw [hcongr, integral_prod _ (Integrable.of_bound hg_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact finset_prod_le_one Finset.univ (fun _ _ ↦ abs_nonneg _)
        fun _ _ ↦ norm_prod_stdNormalCDF_sub_le_one Finset.univ _ _)),
    splitPlotKnownVarTwoSided_def]
  simp_rw [stdNormalPDF_def]
  have hm_u : Measurable fun u : Fin (p + 1) → ℝ ↦ ∏ m, gaussianPDFReal 0 1 (u m) :=
    Finset.measurable_prod Finset.univ fun m _ ↦
      (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply m)
  have hm_v : Measurable fun v0 : Fin q → ℝ ↦ ∏ j, gaussianPDFReal 0 1 (v0 j) :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply j)
  rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity,
    TauCeti.Probability.integral_withDensity_ofReal hm_u.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦
        Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
  congr 1 with u
  rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity,
    TauCeti.Probability.integral_withDensity_ofReal hm_v.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦
        Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
  simp only [smul_eq_mul]; rw [← integral_const_mul]; congr 1 with v0; dsimp only [g]; ring

private lemma pi_gaussianReal_hasLaw_eval {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : κ → ι) (hg : Function.Injective g) :
    HasLaw (fun ω : ι → ℝ ↦ fun k ↦ ω (g k))
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hpi : iIndepFun (fun k (ω : ι → ℝ) ↦ ω (g k))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1)
      fun _ ↦ aemeasurable_id).precomp hg
  rw [iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (measurable_pi_apply (g k)).aemeasurable] at hpi
  refine ⟨(Measurable.of_eval fun k ↦ measurable_pi_apply (g k)).aemeasurable, hpi.trans ?_⟩
  simp_rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) _).map_eq]

private lemma pi_gaussianReal_indepFun_finset {ι : Type*} [Fintype ι]
    (S₁ S₂ : Finset ι) (hdisj : Disjoint S₁ S₂) :
    IndepFun (fun (ω : ι → ℝ) (x : S₁) ↦ ω x.1) (fun (ω : ι → ℝ) (y : S₂) ↦ ω y.1)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1)
    fun _ ↦ aemeasurable_id).indepFun_finset S₁ S₂ hdisj fun _ ↦ measurable_pi_apply _

/-- **Split-plot collapse at `q = 1` (`eq:mm-cross` to `eq:mm-cond-two`)**:
When `q = 1` and `0 ≤ ρY < 1`, `splitPlotKnownVarTwoSided p 1 ρY d''` collapses to
`mixedModelKnownVarTwoSided p d''`. -/
theorem splitPlotKnownVarTwoSided_one_eq (p : ℕ) {ρY d'' : ℝ}
    (hρY0 : 0 ≤ ρY) (hρY1 : ρY < 1) (hd'' : 0 ≤ d'') :
    splitPlotKnownVarTwoSided p 1 ρY d'' = mixedModelKnownVarTwoSided p d'' := by
  let ι := Option (Fin p) × Bool
  let P₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hcoord_indep : iIndepFun (fun idx (ω : ι → ℝ) ↦ ω idx) P₀ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hcoord_law : ∀ idx : ι, HasLaw (fun ω : ι → ℝ ↦ ω idx) (gaussianReal 0 1) P₀ := fun idx ↦
    ⟨(measurable_pi_apply idx).aemeasurable,
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) idx).map_eq⟩
  let uCoord : Fin (p + 1) → ι
    | ⟨0, _⟩ => (none, true)
    | ⟨i + 1, hi⟩ => (some ⟨i, Nat.lt_of_succ_lt_succ hi⟩, true)
  have huCoord_inj : Function.Injective uCoord := by
    intro a b hab
    rcases a with ⟨_ | i, _⟩ <;> rcases b with ⟨_ | j, _⟩ <;> dsimp only [uCoord] at hab
    · rfl
    · cases (Prod.mk.inj hab).1
    · cases (Prod.mk.inj hab).1
    · have hij : i = j := congrArg Fin.val (Option.some.inj (Prod.mk.inj hab).1); subst hij; rfl
  let z : Fin p → Fin 1 → (ι → ℝ) → ℝ := fun i _ ω ↦
    (√ρY * (ω (uCoord i.succ) - ω (uCoord 0)) +
      √(1 - ρY) * (ω (some i, false) - ω (none, false))) / √2
  have hsplit : P₀.real {ω | ∀ (i : Fin p) (j : Fin 1), |z i j ω| < d''} =
      splitPlotKnownVarTwoSided p 1 ρY d'' := by
    refine prob_splitPlot_knownVar_abs_lt_eq hρY1 hd''
      (fun m ↦ measurable_pi_apply (uCoord m)) (fun _ ↦ measurable_pi_apply (none, false)) ?_
      (hV_indep := hcoord_indep.precomp (g := fun idx : Fin p × Fin 1 ↦ (some idx.1, false))
        (fun a b h ↦ by ext <;> simp [Option.some.inj (Prod.mk.inj h).1]))
      (fun i _ ↦ hcoord_law (some i, false)) ?_ (fun i _ ω ↦ rfl)
    · refine ⟨((Measurable.of_eval fun m ↦ measurable_pi_apply (uCoord m)).prodMk
        (Measurable.of_eval fun _ ↦ measurable_pi_apply (none, false))).aemeasurable, ?_⟩
      let S₁ : Finset ι := Finset.univ.map ⟨uCoord, huCoord_inj⟩
      have hdisj : Disjoint S₁ {(none, false)} := by
        rw [Finset.disjoint_singleton_right]; intro hmem
        rcases Finset.mem_map.mp hmem with ⟨⟨_ | i, _⟩, _, hm⟩ <;> dsimp only [uCoord] at hm
        · cases (Prod.mk.inj hm).2
        · cases (Prod.mk.inj hm).1
      have hind12 := (pi_gaussianReal_indepFun_finset S₁ {(none, false)} hdisj).comp
        (Measurable.of_eval fun m : Fin (p + 1) ↦
          measurable_pi_apply ⟨uCoord m, Finset.mem_map.mpr ⟨m, Finset.mem_univ m, rfl⟩⟩)
        (Measurable.of_eval fun _ : Fin 1 ↦
          measurable_pi_apply ⟨(none, false), Finset.mem_singleton_self _⟩)
      rw [(indepFun_iff_map_prod_eq_prod_map_map
        (Measurable.of_eval fun m ↦ measurable_pi_apply (uCoord m)).aemeasurable
        (Measurable.of_eval fun _ ↦
          measurable_pi_apply (none, false)).aemeasurable).mp hind12,
        (pi_gaussianReal_hasLaw_eval uCoord huCoord_inj).map_eq,
        (pi_gaussianReal_hasLaw_eval (fun _ : Fin 1 ↦ (none, false))
          (fun a b _ ↦ Subsingleton.elim a b)).map_eq]
    · let S_V : Finset ι := Finset.univ.map ⟨fun i : Fin p ↦ (some i, false),
        fun a b h ↦ Option.some.inj (Prod.mk.inj h).1⟩
      let S_UV₀ : Finset ι := insert (none, false) (Finset.univ.map ⟨uCoord, huCoord_inj⟩)
      have hdisj : Disjoint S_V S_UV₀ := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨i, _, rfl⟩
        simp only [S_UV₀, Finset.mem_insert, Finset.mem_map] at hx2
        rcases hx2 with h | ⟨m, _, hm⟩
        · cases (Prod.mk.inj h).1
        · rcases m with ⟨_ | j, _⟩ <;> dsimp only [uCoord] at hm
          · cases (Prod.mk.inj hm).1
          · cases (Prod.mk.inj hm).2
      exact (pi_gaussianReal_indepFun_finset S_V S_UV₀ hdisj).comp
        (Measurable.of_eval fun idx : Fin p × Fin 1 ↦
          measurable_pi_apply ⟨(some idx.1, false),
            Finset.mem_map.mpr ⟨idx.1, Finset.mem_univ idx.1, rfl⟩⟩)
        (((Measurable.of_eval fun m ↦ measurable_pi_apply ⟨uCoord m, Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨m, Finset.mem_univ m, rfl⟩)⟩).prodMk
          (Measurable.of_eval fun _ ↦
            measurable_pi_apply ⟨(none, false), Finset.mem_insert_self _ _⟩)).prodMk
          measurable_const)
  have hsum_sq : (√ρY) ^ 2 + (√(1 - ρY)) ^ 2 = 1 := by
    rw [Real.sq_sqrt hρY0, Real.sq_sqrt (sub_nonneg.mpr hρY1.le)]; ring
  let W' : Option (Fin p) → (ι → ℝ) → ℝ := fun b ω ↦
    √ρY * ω (b, true) + √(1 - ρY) * ω (b, false)
  have hW'_law : ∀ b : Option (Fin p), HasLaw (W' b) (gaussianReal 0 1) P₀ := fun b ↦ by
    have hb_ind := hcoord_indep.indepFun (i := (b, true)) (j := (b, false))
      (fun h ↦ Bool.noConfusion (Prod.mk.inj h).2)
    refine ⟨by fun_prop, ?_⟩
    change P₀.map ((fun q : ℝ × ℝ ↦ √ρY * q.1 + √(1 - ρY) * q.2) ∘
      (fun ω : ι → ℝ ↦ (ω (b, true), ω (b, false)))) = gaussianReal 0 1
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        ((hcoord_law (b, true)).aemeasurable.prodMk (hcoord_law (b, false)).aemeasurable),
      (indepFun_iff_map_prod_eq_prod_map_map (hcoord_law (b, true)).aemeasurable
        (hcoord_law (b, false)).aemeasurable).mp hb_ind,
      (hcoord_law (b, true)).map_eq, (hcoord_law (b, false)).map_eq,
      TauCeti.Probability.gaussianReal_map_linear_combination _ _ hsum_sq]
  have hW'_indep : iIndepFun W' P₀ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    induction S using Finset.induction_on with
    | empty => simp
    | @insert b S hb ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert hb]
      let S₁ : Finset ι := {(b, true), (b, false)}
      let S₂ : Finset ι := S.biUnion fun s ↦ {(s, true), (s, false)}
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion] at hx1 hx2
        rcases hx2 with ⟨s, hs, hsx⟩
        rcases hx1 with rfl | rfl <;> rcases hsx with h | h <;> exact hb ((Prod.mk.inj h).1 ▸ hs)
      have hind_g : IndepFun (W' b) (fun ω (s : S) ↦ W' s.1 ω) P₀ :=
        (pi_gaussianReal_indepFun_finset S₁ S₂ hdisj).comp
          (φ := fun f : {x // x ∈ S₁} → ℝ ↦
            √ρY * f ⟨(b, true), by simp [S₁]⟩ + √(1 - ρY) * f ⟨(b, false), by simp [S₁]⟩)
          (ψ := fun (f : {x // x ∈ S₂} → ℝ) (s : S) ↦
            √ρY * f ⟨(s.1, true), Finset.mem_biUnion.mpr ⟨s.1, s.2, by simp⟩⟩ +
              √(1 - ρY) * f ⟨(s.1, false), Finset.mem_biUnion.mpr ⟨s.1, s.2, by simp⟩⟩)
          (by fun_prop) (Measurable.of_eval fun _ ↦ by fun_prop)
      let T : Set (S → ℝ) := Set.pi Set.univ fun s : S ↦ sets s.1
      have hpreT : (fun ω (s : S) ↦ W' s.1 ω) ⁻¹' T = ⋂ s ∈ S, W' s ⁻¹' sets s := by
        ext ω; simp only [T, Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter]
        exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h s ↦ h s.1 s.2⟩
      rw [← hpreT, hind_g.measure_inter_preimage_eq_mul _ _ (hsets b (Finset.mem_insert_self b S))
        (MeasurableSet.univ_pi fun s ↦ hsets s.1 (Finset.mem_insert_of_mem s.2)), hpreT,
        ih (fun s hs ↦ hsets s (Finset.mem_insert_of_mem hs))]
  have hW_W₀_indep : IndepFun (fun ω (i : Fin p) ↦ W' (some i) ω)
      (fun ω ↦ (W' none ω, (1 : ℝ))) P₀ := by
    have hd : Disjoint (Finset.univ.map ⟨some, Option.some_injective (α := Fin p)⟩)
        ({none} : Finset (Option (Fin p))) := by simp
    have hsub := hW'_indep.indepFun_finset _ _ hd (fun _ ↦ by fun_prop)
    exact hsub.comp
      (Measurable.of_eval fun i : Fin p ↦
        measurable_pi_apply ⟨some i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
      ((measurable_pi_apply ⟨none, Finset.mem_singleton_self none⟩).prodMk measurable_const)
  have hev_mm : {ω | ∀ (i : Fin p) (j : Fin 1), |z i j ω| < d''} =
      {ω | ∀ i : Fin p, |z i 0 ω| < d'' * (1 : ℝ)} := by
    ext ω; simp only [mem_ofPred_eq, mul_one]
    exact ⟨fun h i ↦ h i 0, fun h i j ↦ Subsingleton.elim j 0 ▸ h i⟩
  have hmm : P₀.real {ω | ∀ (i : Fin p) (j : Fin 1), |z i j ω| < d''} =
      mixedModelKnownVarTwoSided p d'' := by
    rw [hev_mm, prob_forall_abs_lt_mul_eq_integral
      (a := fun (_ : Fin p) (u : ℝ) ↦ -u / √2) (c := fun _ : Fin p ↦ 1 / √2)
      zero_lt_one hd'' measurable_const (fun _ ↦ zero_lt_one) (by fun_prop)
      (fun _ ↦ by fun_prop) (fun _ ↦ one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
      (hW'_indep.precomp (Option.some_injective (α := Fin p))) (fun i ↦ hW'_law (some i))
      hW_W₀_indep (fun i ω ↦ by
        change (√ρY * (ω (some i, true) - ω (none, true)) +
          √(1 - ρY) * (ω (some i, false) - ω (none, false))) / √2 / 1 =
          -W' none ω / √2 + 1 / √2 * W' (some i) ω
        dsimp only [W']; ring)]
    let g : ℝ → ℝ := fun v ↦ (stdNormalCDF (v + d'' * √2) - stdNormalCDF (v - d'' * √2)) ^ p
    have hg_meas : Measurable g :=
      ((measurable_stdNormalCDF.comp (measurable_id.add_const _)).sub
        (measurable_stdNormalCDF.comp (measurable_id.sub_const _))).pow_const p
    have hfun : (fun ω ↦ ∏ _ : Fin p,
        (stdNormalCDF ((d'' * ((1 : ℝ) / 1) - -W' none ω / √2) / (1 / √2)) -
          stdNormalCDF ((-d'' * ((1 : ℝ) / 1) - -W' none ω / √2) / (1 / √2)))) =
        g ∘ W' none := by
      ext ω; dsimp only [g, Function.comp_apply]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1
      have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      refine congrArg₂ (· - ·) (congrArg stdNormalCDF ?_) (congrArg stdNormalCDF ?_) <;>
        { field_simp; ring }
    have hfun' : ∫ ω, (∏ _ : Fin p,
        (stdNormalCDF ((d'' * ((1 : ℝ) / 1) - -W' none ω / √2) / (1 / √2)) -
          stdNormalCDF ((-d'' * ((1 : ℝ) / 1) - -W' none ω / √2) / (1 / √2)))) ∂P₀ =
        ∫ ω, g (W' none ω) ∂P₀ := congrArg (integral P₀) hfun
    rw [hfun', ← integral_map (hW'_law none).aemeasurable hg_meas.aestronglyMeasurable,
      (hW'_law none).map_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_gaussianPDFReal 0 1).aemeasurable
        (Filter.Eventually.of_forall (gaussianPDFReal_nonneg 0 1)),
      mixedModelKnownVarTwoSided_def]
    congr 1 with v; dsimp only [g]; rw [stdNormalPDF_def, gaussianPDFReal_def]
    simp only [smul_eq_mul]; push_cast; ring
  exact hsplit.symm.trans hmm

/-- **Scale-mixture split-plot collapse at `q = 1` (`eq:mm-cross` to `eq:mm-two`)**:
Integrating `splitPlotKnownVarTwoSided_one_eq` against `chiSqScalePDF ν` over `(0, ∞)`
identifies `splitPlotTwoSidedIntegral p 1 ρY ν d''` with `mixedModelTwoSided p ν d''`. -/
theorem splitPlotTwoSidedIntegral_one_eq (p : ℕ) {ρY ν d'' : ℝ}
    (hρY0 : 0 ≤ ρY) (hρY1 : ρY < 1) (hd'' : 0 ≤ d'') :
    splitPlotTwoSidedIntegral p 1 ρY ν d'' =
      ∫ w in Ioi (0 : ℝ),
        (∫ v : ℝ,
          (stdNormalCDF (v + d'' * w * √2) - stdNormalCDF (v - d'' * w * √2)) ^ p *
            stdNormalPDF v) *
          chiSqScalePDF ν w := by
  rw [splitPlotTwoSidedIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have h1 := splitPlotKnownVarTwoSided_one_eq p hρY0 hρY1 (mul_nonneg hd'' (le_of_lt hw))
  rw [splitPlotKnownVarTwoSided_def, mixedModelKnownVarTwoSided_def] at h1
  rw [h1]

end

end Papers.arxiv_2610_26115
