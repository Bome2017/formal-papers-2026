module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.NormalFormDefs
public import PaperLib.Probability.VariationalSPDE.CylindricalIto
public import PaperLib.Probability.VariationalSPDE.CylindricalStop

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Itô Product Formula, Integration by Parts, and Interaction-Mode Lift

This module provides the finite-dimensional and Hilbert–Schmidt complex Itô calculus needed for
the stochastic normal form reduction in `arXiv:2610.29935`:

1. **Real Hilbert–Schmidt covariation and Itô product formula**:
   `hsCovarReal`, `isHilbertSchmidt_toReal`, `hilbertSchmidtNorm_toReal`, and
   `real_ito_product_of_bounded` via polarization of `ProbabilityTheory.ito_norm_sq_hilbert` on
   `H = ℝ`.
2. **Complex Wiener integral and Hilbert–Schmidt covariation**:
   `reProj`, `imProj`, `hsCovarComplex`, `modeEvalRealCLM`, `hsCovarComplex_mode` (connecting
   modewise covariation to `phiPhiStar`), and `IsComplexWienerIntegral` (equivalent to
   `IsCylindricalHSWienerIntegral` valued in `ℂ`).
3. **Complex Itô product and integration-by-parts calculus**:
   `ComplexBoundedItoRepOn` closed under addition, subtraction, scalar multiplication, stopping,
   `C^1` deterministic multiplication (`c1_mul`), binary products (`mul`), and trilinear Itô
   integration-by-parts (`complex_ito_ibp_prod2`, `complex_ito_ibp_prod3`).
4. **Duhamel ↔ modewise interaction equivalence and stopped semimartingale lift**:
   `isSKdVMildSolOn_iff_interaction_coeff` and `stopped_interaction_mode_complexBoundedItoRepOn`.

## Main declarations

* `Papers.arxiv_2610_29935.hsCovarReal`, `Papers.arxiv_2610_29935.real_ito_product_of_bounded`
* `Papers.arxiv_2610_29935.hsCovarComplex`, `Papers.arxiv_2610_29935.modeEvalRealCLM`,
  `Papers.arxiv_2610_29935.hsCovarComplex_mode`,
  `Papers.arxiv_2610_29935.IsComplexWienerIntegral`
* `Papers.arxiv_2610_29935.ComplexBoundedItoRepOn`,
  `Papers.arxiv_2610_29935.complex_ito_ibp_prod2`,
  `Papers.arxiv_2610_29935.complex_ito_ibp_prod3`
* `Papers.arxiv_2610_29935.isSKdVMildSolOn_iff_interaction_coeff`,
  `Papers.arxiv_2610_29935.stopped_interaction_mode_complexBoundedItoRepOn`

## Source correspondence

* Section 3 (eq. (3.6), Lemma 3.1 / (NF1)–(NF2a)) and Section 5.1 of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Real Hilbert–Schmidt Covariation and Itô Product Formula -/

section RealItoProduct

/-- Riesz-dual Hilbert–Schmidt squared-norm `HasSum` identity for bounded functionals
`RealHSpace 0 →L[ℝ] ℝ` on `realFourierBasis`. -/
theorem hasSum_sq_realFourierBasis (Φ : RealHSpace 0 →L[ℝ] ℝ) :
    HasSum (fun k : ℤ ↦ ‖Φ (realFourierBasis k)‖ ^ 2) (‖Φ‖ ^ 2) := by
  let v : RealHSpace 0 := (InnerProductSpace.toDual ℝ (RealHSpace 0)).symm Φ
  have hinner := realFourierBasis.hasSum_inner_mul_inner v v
  have hv_norm : ‖v‖ = ‖Φ‖ := (InnerProductSpace.toDual ℝ (RealHSpace 0)).symm.norm_map Φ
  rw [real_inner_self_eq_norm_sq, hv_norm] at hinner
  refine hinner.congr_fun fun k ↦ ?_
  have hk1 : ⟪v, realFourierBasis k⟫_ℝ = Φ (realFourierBasis k) :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := RealHSpace 0)
  have hk2 : ⟪realFourierBasis k, v⟫_ℝ = Φ (realFourierBasis k) := by
    rw [real_inner_comm]; exact hk1
  rw [hk1, hk2, ← sq, Real.norm_eq_abs, sq_abs]

/-- Row-wise square-summability of any continuous linear functional `RealHSpace 0 →L[ℝ] ℝ` on
`realFourierBasis`. -/
theorem summable_sq_realFourierBasis (Φ : RealHSpace 0 →L[ℝ] ℝ) :
    Summable (fun k : ℤ ↦ ‖Φ (realFourierBasis k)‖ ^ 2) :=
  (hasSum_sq_realFourierBasis Φ).summable

/-- Every bounded linear functional `RealHSpace 0 →L[ℝ] ℝ` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_toReal (Φ : RealHSpace 0 →L[ℝ] ℝ) : Φ.IsHilbertSchmidt :=
  (isHilbertSchmidt_iff_summable_realFourierBasis Φ).2 (summable_sq_realFourierBasis Φ)

/-- Exact squared Hilbert–Schmidt norm of `Φ : RealHSpace 0 →L[ℝ] ℝ`. -/
theorem sq_hilbertSchmidtNorm_toReal (Φ : RealHSpace 0 →L[ℝ] ℝ) :
    Φ.hilbertSchmidtNorm ^ 2 = ∑' k : ℤ, ‖Φ (realFourierBasis k)‖ ^ 2 := by
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm Φ realFourierBasis]
  have he : Φ.hilbertSchmidtEnergy realFourierBasis =
      ∑' k : ℤ, ENNReal.ofReal (‖Φ (realFourierBasis k)‖ ^ 2) := by
    simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [he, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  exact tsum_congr fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)

/-- Exact equality `Φ.hilbertSchmidtNorm = ‖Φ‖` for `Φ : RealHSpace 0 →L[ℝ] ℝ`. -/
@[simp] theorem hilbertSchmidtNorm_toReal (Φ : RealHSpace 0 →L[ℝ] ℝ) :
    Φ.hilbertSchmidtNorm = ‖Φ‖ := by
  refine (sq_eq_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ) (norm_nonneg Φ)).1 ?_
  rw [sq_hilbertSchmidtNorm_toReal, (hasSum_sq_realFourierBasis Φ).tsum_eq]

/-- Real Hilbert–Schmidt covariation $\sum_{k \in \mathbb{Z}} \Phi_1(e_k)\Phi_2(e_k)$ for
bounded functionals `Φ₁, Φ₂ : RealHSpace 0 →L[ℝ] ℝ`. -/
def hsCovarReal (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℝ) : ℝ :=
  ∑' k : ℤ, Φ₁ (realFourierBasis k) * Φ₂ (realFourierBasis k)

theorem hsCovarReal_def (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℝ) :
    hsCovarReal Φ₁ Φ₂ = ∑' k : ℤ, Φ₁ (realFourierBasis k) * Φ₂ (realFourierBasis k) := by
  rfl

theorem summable_hsCovarReal (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℝ) :
    Summable (fun k : ℤ ↦ Φ₁ (realFourierBasis k) * Φ₂ (realFourierBasis k)) := by
  refine Summable.of_norm ?_
  have h1 := summable_sq_realFourierBasis Φ₁
  have h2 := summable_sq_realFourierBasis Φ₂
  refine ((h1.add h2).mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  simp only [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|Φ₁ (realFourierBasis k)| - |Φ₂ (realFourierBasis k)|),
    sq_abs (Φ₁ (realFourierBasis k)), sq_abs (Φ₂ (realFourierBasis k))]

/-- Identification of `hsCovarReal Φ₁ Φ₂` with the Riesz-dual inner product in `RealHSpace 0`. -/
theorem hsCovarReal_eq_inner_toDual (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℝ) :
    hsCovarReal Φ₁ Φ₂ =
      ⟪(InnerProductSpace.toDual ℝ (RealHSpace 0)).symm Φ₁,
        (InnerProductSpace.toDual ℝ (RealHSpace 0)).symm Φ₂⟫_ℝ := by
  let v₁ := (InnerProductSpace.toDual ℝ (RealHSpace 0)).symm Φ₁
  let v₂ := (InnerProductSpace.toDual ℝ (RealHSpace 0)).symm Φ₂
  have hsum := realFourierBasis.hasSum_inner_mul_inner v₁ v₂
  rw [← hsum.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have h1 : ⟪v₁, realFourierBasis k⟫_ℝ = Φ₁ (realFourierBasis k) :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := RealHSpace 0)
  have h2 : ⟪realFourierBasis k, v₂⟫_ℝ = Φ₂ (realFourierBasis k) := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := RealHSpace 0)
  rw [h1, h2]

theorem abs_hsCovarReal_le (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℝ) :
    |hsCovarReal Φ₁ Φ₂| ≤ ‖Φ₁‖ * ‖Φ₂‖ := by
  rw [hsCovarReal_eq_inner_toDual]
  have h := abs_real_inner_le_norm
    ((InnerProductSpace.toDual ℝ (RealHSpace 0)).symm Φ₁)
    ((InnerProductSpace.toDual ℝ (RealHSpace 0)).symm Φ₂)
  simpa using h

theorem continuous_hsCovarReal :
    Continuous (fun p : (RealHSpace 0 →L[ℝ] ℝ) × (RealHSpace 0 →L[ℝ] ℝ) ↦
      hsCovarReal p.1 p.2) := by
  have heq : (fun p : (RealHSpace 0 →L[ℝ] ℝ) × (RealHSpace 0 →L[ℝ] ℝ) ↦
      hsCovarReal p.1 p.2) = fun p ↦
      ⟪(InnerProductSpace.toDual ℝ (RealHSpace 0)).symm p.1,
        (InnerProductSpace.toDual ℝ (RealHSpace 0)).symm p.2⟫_ℝ := by
    funext p; exact hsCovarReal_eq_inner_toDual p.1 p.2
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ (RealHSpace 0)).symm.continuous.comp continuous_fst).inner
    ((InnerProductSpace.toDual ℝ (RealHSpace 0)).symm.continuous.comp continuous_snd)

theorem hsCovarReal_comm (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℝ) :
    hsCovarReal Φ₁ Φ₂ = hsCovarReal Φ₂ Φ₁ := by
  rw [hsCovarReal_eq_inner_toDual, hsCovarReal_eq_inner_toDual, real_inner_comm]

@[simp] theorem hsCovarReal_zero_left (Φ : RealHSpace 0 →L[ℝ] ℝ) :
    hsCovarReal 0 Φ = 0 := by
  simp [hsCovarReal]

@[simp] theorem hsCovarReal_zero_right (Φ : RealHSpace 0 →L[ℝ] ℝ) :
    hsCovarReal Φ 0 = 0 := by
  simp [hsCovarReal]

theorem hsCovarReal_add_left (Φ₁ Φ₂ Ψ : RealHSpace 0 →L[ℝ] ℝ) :
    hsCovarReal (Φ₁ + Φ₂) Ψ = hsCovarReal Φ₁ Ψ + hsCovarReal Φ₂ Ψ := by
  simp [hsCovarReal_eq_inner_toDual, inner_add_left]

theorem hsCovarReal_add_right (Φ Ψ₁ Ψ₂ : RealHSpace 0 →L[ℝ] ℝ) :
    hsCovarReal Φ (Ψ₁ + Ψ₂) = hsCovarReal Φ Ψ₁ + hsCovarReal Φ Ψ₂ := by
  simp [hsCovarReal_eq_inner_toDual, inner_add_right]

theorem hsCovarReal_sub_left (Φ₁ Φ₂ Ψ : RealHSpace 0 →L[ℝ] ℝ) :
    hsCovarReal (Φ₁ - Φ₂) Ψ = hsCovarReal Φ₁ Ψ - hsCovarReal Φ₂ Ψ := by
  simp [hsCovarReal_eq_inner_toDual, inner_sub_left]

theorem hsCovarReal_sub_right (Φ Ψ₁ Ψ₂ : RealHSpace 0 →L[ℝ] ℝ) :
    hsCovarReal Φ (Ψ₁ - Ψ₂) = hsCovarReal Φ Ψ₁ - hsCovarReal Φ Ψ₂ := by
  simp [hsCovarReal_eq_inner_toDual, inner_sub_right]

theorem hsCovarReal_smul_left (r : ℝ) (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℝ) :
    hsCovarReal (r • Φ₁) Φ₂ = r * hsCovarReal Φ₁ Φ₂ := by
  simp [hsCovarReal_eq_inner_toDual, inner_smul_left]

theorem hsCovarReal_smul_right (r : ℝ) (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℝ) :
    hsCovarReal Φ₁ (r • Φ₂) = r * hsCovarReal Φ₁ Φ₂ := by
  simp [hsCovarReal_eq_inner_toDual, inner_smul_right]

/-- Polarization identity `4 * hsCovarReal Φ₁ Φ₂ = ‖Φ₁ + Φ₂‖_HS^2 - ‖Φ₁ - Φ₂‖_HS^2`. -/
theorem four_mul_hsCovarReal (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℝ) :
    4 * hsCovarReal Φ₁ Φ₂ =
      (Φ₁ + Φ₂).hilbertSchmidtNorm ^ 2 - (Φ₁ - Φ₂).hilbertSchmidtNorm ^ 2 := by
  rw [hilbertSchmidtNorm_toReal, hilbertSchmidtNorm_toReal, hsCovarReal_eq_inner_toDual]
  let v₁ := (InnerProductSpace.toDual ℝ (RealHSpace 0)).symm Φ₁
  let v₂ := (InnerProductSpace.toDual ℝ (RealHSpace 0)).symm Φ₂
  have h1 : ‖Φ₁ + Φ₂‖ = ‖v₁ + v₂‖ := by
    simpa [v₁, v₂] using (InnerProductSpace.toDual ℝ (RealHSpace 0)).symm.norm_map (Φ₁ + Φ₂) |>.symm
  have h2 : ‖Φ₁ - Φ₂‖ = ‖v₁ - v₂‖ := by
    simpa [v₁, v₂] using (InnerProductSpace.toDual ℝ (RealHSpace 0)).symm.norm_map (Φ₁ - Φ₂) |>.symm
  rw [h1, h2, norm_add_sq_real, norm_sub_sq_real]
  ring

private lemma aestronglyMeasurable_slice_Icc {Ω E : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {f : ℝ≥0 → Ω → E} (hf : IsStronglyProgressiveOn ℱ T f) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ f s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) := by
  have hmap : Measurable (fun s : ℝ ↦ (s, ω)) := measurable_id.prodMk measurable_const
  refine ((hf.stronglyMeasurable_indicator_Icc.comp_measurable
    hmap).aestronglyMeasurable.restrict).congr
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
  change (Icc (0 : ℝ) T).indicator (fun r ↦ f r.toNNReal ω) s = f s.toNNReal ω
  exact Set.indicator_of_mem hs _

private lemma hasContinuousSupMoment_of_bounded {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] {T : ℝ≥0} {Z : ℝ≥0 → Ω → E}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (Z t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ Z t ω) (Iic T))
    (hbd : ∃ R : ℝ, ∀ t ≤ T, ∀ ω, ‖Z t ω‖ ≤ R) :
    HasContinuousSupMoment ℱ P T 2 Z := by
  refine ⟨hadapt, hcont, ?_⟩
  rcases hbd with ⟨R, hR⟩
  have hmeas := measurable_sSup_norm_image_Iic (T := T)
    (fun t ht ↦ (hadapt t ht).mono (ℱ.le t)) hcont
  refine MemLp.of_bound hmeas.aestronglyMeasurable (max R 0) (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖Z t ω‖) '' Iic T) :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  rw [Real.norm_of_nonneg hnn]
  refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (hR t ht ω).trans (le_max_left R 0)

private lemma integrableOn_mul_of_bounded {T : ℝ≥0} {x b : ℝ≥0 → ℝ}
    (hx_cont : ContinuousOn x (Iic T)) (hx_bd : ∃ R : ℝ, ∀ t ≤ T, |x t| ≤ R)
    (hb : IntegrableOn (fun s : ℝ ↦ b s.toNNReal) (Icc (0 : ℝ) T)) :
    IntegrableOn (fun s : ℝ ↦ x s.toNNReal * b s.toNNReal) (Icc (0 : ℝ) T) := by
  rcases hx_bd with ⟨R, hR⟩
  have hx_sm :
      AEStronglyMeasurable (fun s : ℝ ↦ x s.toNNReal) (volume.restrict (Icc (0 : ℝ) T)) :=
    (ContinuousOn.comp hx_cont
      (continuous_real_toNNReal.continuousOn (s := Icc (0 : ℝ) T))
      fun _ hs ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).aestronglyMeasurable measurableSet_Icc
  refine (hb.norm.const_mul (max R 0)).mono' (hx_sm.mul hb.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    ((hR s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans (le_max_left R 0))
    (abs_nonneg _)

private lemma integrableOn_hsCovarReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {Φ₁ Φ₂ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℝ)}
    (h1_prog : IsStronglyProgressiveOn ℱ T Φ₁) (h2_prog : IsStronglyProgressiveOn ℱ T Φ₂)
    (h1_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φ₁ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T))
    (h2_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T)) :
    ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ hsCovarReal (Φ₁ s.toNNReal ω) (Φ₂ s.toNNReal ω))
        (Icc (0 : ℝ) T) := by
  have hcov_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ hsCovarReal (Φ₁ s ω) (Φ₂ s ω)) :=
    fun t ht ↦ continuous_hsCovarReal.comp_stronglyMeasurable ((h1_prog t ht).prodMk (h2_prog t ht))
  filter_upwards [h1_ae, h2_ae] with ω h1ω h2ω
  refine ((h1ω.fun_add h2ω).const_mul (1 / 2 : ℝ)).mono'
    (aestronglyMeasurable_slice_Icc hcov_prog ω)
    ((ae_restrict_mem measurableSet_Icc).mono fun s _ ↦ ?_)
  rw [Real.norm_eq_abs]
  have hbd := abs_hsCovarReal_le (Φ₁ s.toNNReal ω) (Φ₂ s.toNNReal ω)
  rw [← hilbertSchmidtNorm_toReal (Φ₁ s.toNNReal ω),
    ← hilbertSchmidtNorm_toReal (Φ₂ s.toNNReal ω)] at hbd
  nlinarith [sq_nonneg ((Φ₁ s.toNNReal ω).hilbertSchmidtNorm -
    (Φ₂ s.toNNReal ω).hilbertSchmidtNorm)]

/-- **Real Itô product formula for bounded scalar semimartingales** driven by a normal cylindrical
Brownian motion `β` on `[0, T]`, proved by polarization of `ProbabilityTheory.ito_norm_sq_hilbert`
on `H = ℝ`. -/
theorem real_ito_product_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0}
    {X Y bX bY : ℝ≥0 → Ω → ℝ} {ΦX ΦY : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℝ)}
    {IX IY IXY : ℝ≥0 → Ω → ℝ}
    (hX : HasContinuousSupMoment ℱ P T 2 X) (hY : HasContinuousSupMoment ℱ P T 2 Y)
    (hX_bd : ∃ RX : ℝ, ∀ t ≤ T, ∀ ω, |X t ω| ≤ RX)
    (hY_bd : ∃ RY : ℝ, ∀ t ≤ T, ∀ ω, |Y t ω| ≤ RY)
    (hbX_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ bX s.toNNReal ω) (Icc (0 : ℝ) T))
    (hbY_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ bY s.toNNReal ω) (Icc (0 : ℝ) T))
    (hIX : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T ΦX IX)
    (hIY : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T ΦY IY)
    (hrepX : ∀ᵐ ω ∂P, ∀ r ≤ T,
      X r ω = X 0 ω + (∫ s in Icc (0 : ℝ) r, bX s.toNNReal ω) + IX r ω)
    (hrepY : ∀ᵐ ω ∂P, ∀ r ≤ T,
      Y r ω = Y 0 ω + (∫ s in Icc (0 : ℝ) r, bY s.toNNReal ω) + IY r ω)
    (hIXY : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun s ω ↦ X s ω • ΦY s ω + Y s ω • ΦX s ω) IXY) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω * Y t ω = X 0 ω * Y 0 ω +
        (∫ s in Icc (0 : ℝ) t,
          (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω)) +
        IXY t ω + ∫ s in Icc (0 : ℝ) t, hsCovarReal (ΦX s.toNNReal ω) (ΦY s.toNNReal ω) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  rcases hX_bd with ⟨RX, hRX⟩
  rcases hY_bd with ⟨RY, hRY⟩
  have hIadd := hIX.wAdd hβ hIY
  have hIsub := hIX.wSub hβ hIY
  obtain ⟨Madd, hMadd⟩ := hβ.exists_isCylindricalInnerIntegral realFourierBasis T (hX.add hY)
    hIadd.isStronglyProgressiveOn (fun _ ht ↦ hIadd.isHilbertSchmidt ht)
    hIadd.ae_integrableOn_hilbertSchmidtNorm_sq hIadd.integrable_integral_hilbertSchmidtNorm_sq
  obtain ⟨Msub, hMsub⟩ := hβ.exists_isCylindricalInnerIntegral realFourierBasis T (hX.sub hY)
    hIsub.isStronglyProgressiveOn (fun _ ht ↦ hIsub.isHilbertSchmidt ht)
    hIsub.ae_integrableOn_hilbertSchmidtNorm_sq hIsub.integrable_integral_hilbertSchmidtNorm_sq
  have hb_add_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ bX s.toNNReal ω + bY s.toNNReal ω) (Icc (0 : ℝ) T) := by
    filter_upwards [hbX_ae, hbY_ae] with ω hx hy; exact hx.add hy
  have hb_sub_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ bX s.toNNReal ω - bY s.toNNReal ω) (Icc (0 : ℝ) T) := by
    filter_upwards [hbX_ae, hbY_ae] with ω hx hy; exact hx.sub hy
  have hrep_add : ∀ᵐ ω ∂P, ∀ r ≤ T,
      X r ω + Y r ω = (X 0 ω + Y 0 ω) +
        (∫ s in Icc (0 : ℝ) r, (bX s.toNNReal ω + bY s.toNNReal ω)) + (IX r ω + IY r ω) := by
    filter_upwards [hrepX, hrepY, hbX_ae, hbY_ae] with ω hx hy hbx hby r hr
    have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) T :=
      Icc_subset_Icc_right (by exact_mod_cast hr : (r : ℝ) ≤ (T : ℝ))
    rw [integral_add (hbx.mono_set hsub) (hby.mono_set hsub), hx r hr, hy r hr]
    ring
  have hrep_sub : ∀ᵐ ω ∂P, ∀ r ≤ T,
      X r ω - Y r ω = (X 0 ω - Y 0 ω) +
        (∫ s in Icc (0 : ℝ) r, (bX s.toNNReal ω - bY s.toNNReal ω)) + (IX r ω - IY r ω) := by
    filter_upwards [hrepX, hrepY, hbX_ae, hbY_ae] with ω hx hy hbx hby r hr
    have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) T :=
      Icc_subset_Icc_right (by exact_mod_cast hr : (r : ℝ) ≤ (T : ℝ))
    rw [integral_sub (hbx.mono_set hsub) (hby.mono_set hsub), hx r hr, hy r hr]
    ring
  have hito_add := ito_norm_sq_hilbert hβ (hX.add hY) (b := fun s ω ↦ bX s ω + bY s ω)
    hb_add_ae hIadd hMadd hrep_add
  have hito_sub := ito_norm_sq_hilbert hβ (hX.sub hY) (b := fun s ω ↦ bX s ω - bY s ω)
    hb_sub_ae hIsub hMsub hrep_sub
  obtain ⟨Mn_add, hMn_add, hlim_add⟩ := hMadd.exists_approx
  obtain ⟨Mn_sub, hMn_sub, hlim_sub⟩ := hMsub.exists_approx
  let N₀ : ℕ := Nat.ceil (RX + RY)
  have hN₀_le (n : ℕ) (hn : N₀ ≤ n) (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
      ‖X s ω + Y s ω‖ ≤ (n : ℝ) ∧ ‖X s ω - Y s ω‖ ≤ (n : ℝ) := by
    have hsum : RX + RY ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    constructor
    · exact (abs_add_le _ _).trans ((add_le_add (hRX s hs ω) (hRY s hs ω)).trans hsum)
    · exact (abs_sub _ _).trans ((add_le_add (hRX s hs ω) (hRY s hs ω)).trans hsum)
  have hMn_pair (n : ℕ) (hn : N₀ ≤ n) :
      ∀ᵐ ω ∂P, ∀ t ≤ T, (1 / 2 : ℝ) * (Mn_add n t ω - Mn_sub n t ω) = IXY t ω := by
    have h1 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun s ω ↦ (X s ω + Y s ω) • (ΦX s ω + ΦY s ω)) (Mn_add n) := by
      refine (hMn_add n).congr_integrand fun s hs ω ↦ ?_
      have hcb : clampBall (n : ℝ) (X s ω + Y s ω) = X s ω + Y s ω := by
        rw [clampBall_def]
        split_ifs with h
        · rfl
        · exfalso; exact h (hN₀_le n hn s hs ω).1
      ext u; simp [hcb, smul_eq_mul]; ring
    have h2 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun s ω ↦ (X s ω - Y s ω) • (ΦX s ω - ΦY s ω)) (Mn_sub n) := by
      refine (hMn_sub n).congr_integrand fun s hs ω ↦ ?_
      have hcb : clampBall (n : ℝ) (X s ω - Y s ω) = X s ω - Y s ω := by
        rw [clampBall_def]
        split_ifs with h
        · rfl
        · exfalso; exact h (hN₀_le n hn s hs ω).2
      ext u; simp [hcb, smul_eq_mul]; ring
    have h3 : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun s ω ↦ X s ω • ΦY s ω + Y s ω • ΦX s ω)
        (fun t ω ↦ (1 / 2 : ℝ) * (Mn_add n t ω - Mn_sub n t ω)) := by
      refine ((h1.wSub hβ h2).wSmul hβ (1 / 2 : ℝ)).congr_integrand fun s _ ω ↦ ?_
      ext u; simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]; ring
    exact h3.ae_forall_eq_of_ae_eq hβ hIXY
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  have hM_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, (1 / 2 : ℝ) * (Madd t ω - Msub t ω) = IXY t ω := by
    let Mdiff : ℝ≥0 → Ω → ℝ := fun t ω ↦ (1 / 2 : ℝ) * (Madd t ω - Msub t ω)
    have hMdiff_adapt (t : ℝ≥0) (ht : t ≤ T) : StronglyMeasurable[ℱ t] (Mdiff t) :=
      ((hMadd.hasContinuousSupMoment.stronglyAdapted ht).sub
        (hMsub.hasContinuousSupMoment.stronglyAdapted ht)).const_mul _
    have hMdiff_cont (ω : Ω) : ContinuousOn (fun t ↦ Mdiff t ω) (Iic T) :=
      continuous_const.continuousOn.mul
        ((hMadd.hasContinuousSupMoment.continuousOn_path ω).sub
          (hMsub.hasContinuousSupMoment.continuousOn_path ω))
    have hMdiff_int : Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Mdiff t ω‖) '' Iic T)) P := by
      have hi1 := hMadd.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl
      have hi2 := hMsub.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl
      have hmeas := measurable_sSup_norm_image_Iic (T := T)
        (fun t ht ↦ (hMdiff_adapt t ht).mono (ℱ.le t)) hMdiff_cont
      refine ((hi1.add hi2).const_mul (1 / 2 : ℝ)).mono' hmeas.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖Mdiff t ω‖) '' Iic T) :=
        Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
      rw [Real.norm_of_nonneg hnn]
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := norm_le_sSup_image_Iic ht (hMadd.hasContinuousSupMoment.continuousOn_path ω)
      have h2 := norm_le_sSup_image_Iic ht (hMsub.hasContinuousSupMoment.continuousOn_path ω)
      dsimp only [Mdiff, Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [Real.norm_eq_abs] at h1 h2
      have htri : |Madd t ω - Msub t ω| ≤ |Madd t ω| + |Msub t ω| := abs_sub _ _
      linarith
    have hIXY_int : Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖IXY t ω‖) '' Iic T)) P :=
      (hIXY.hasContinuousSupMoment.memLp_sSup_norm.mono_exponent one_le_two).integrable le_rfl
    let D : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mdiff t ω - IXY t ω|) '' Iic T)
    have hD_int : Integrable D P := integrable_sSup_abs_sub hMdiff_adapt hMdiff_cont hMdiff_int
      (fun t ht ↦ hIXY.hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ hIXY.hasContinuousSupMoment.continuousOn_path ω) hIXY_int
    have hD_nn (ω : Ω) : 0 ≤ D ω := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
    have hle_n (n : ℕ) (hn : N₀ ≤ n) : ∫ ω, D ω ∂P ≤
        (1 / 2 : ℝ) * (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn_add n t ω - Madd t ω|) '' Iic T) ∂P) +
        (1 / 2 : ℝ) * (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn_sub n t ω - Msub t ω|) '' Iic T) ∂P) := by
      have hi1 := integrable_sSup_abs_sub
        (fun t ht ↦ (hMn_add n).hasContinuousSupMoment.stronglyAdapted ht)
        (fun ω ↦ (hMn_add n).hasContinuousSupMoment.continuousOn_path ω)
        (((hMn_add n).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent
          one_le_two).integrable le_rfl)
        (fun t ht ↦ hMadd.hasContinuousSupMoment.stronglyAdapted ht)
        (fun ω ↦ hMadd.hasContinuousSupMoment.continuousOn_path ω)
        (hMadd.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl)
      have hi2 := integrable_sSup_abs_sub
        (fun t ht ↦ (hMn_sub n).hasContinuousSupMoment.stronglyAdapted ht)
        (fun ω ↦ (hMn_sub n).hasContinuousSupMoment.continuousOn_path ω)
        (((hMn_sub n).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent
          one_le_two).integrable le_rfl)
        (fun t ht ↦ hMsub.hasContinuousSupMoment.stronglyAdapted ht)
        (fun ω ↦ hMsub.hasContinuousSupMoment.continuousOn_path ω)
        (hMsub.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl)
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
      refine integral_mono_ae hD_int ((hi1.const_mul _).fun_add (hi2.const_mul _))
        ((hMn_pair n hn).mono fun ω hω ↦ ?_)
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := abs_le_sSup_image_Iic ht
        (((hMn_add n).hasContinuousSupMoment.continuousOn_path ω).sub
          (hMadd.hasContinuousSupMoment.continuousOn_path ω))
      have h2 := abs_le_sSup_image_Iic ht
        (((hMn_sub n).hasContinuousSupMoment.continuousOn_path ω).sub
          (hMsub.hasContinuousSupMoment.continuousOn_path ω))
      dsimp only [Mdiff, Pi.sub_apply] at h1 h2 ⊢
      rw [← hω t ht]
      have hid : (1 / 2 : ℝ) * (Madd t ω - Msub t ω) -
          (1 / 2 : ℝ) * (Mn_add n t ω - Mn_sub n t ω) =
          (1 / 2 : ℝ) * ((Madd t ω - Mn_add n t ω) + (Mn_sub n t ω - Msub t ω)) := by ring
      rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have htri := abs_add_le (Madd t ω - Mn_add n t ω) (Mn_sub n t ω - Msub t ω)
      rw [abs_sub_comm (Madd t ω) (Mn_add n t ω)] at htri
      linarith
    have hlim_rhs : Tendsto (fun n ↦
        (1 / 2 : ℝ) * (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn_add n t ω - Madd t ω|) '' Iic T) ∂P) +
        (1 / 2 : ℝ) * (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn_sub n t ω - Msub t ω|) '' Iic T) ∂P))
        atTop (𝓝 0) := by
      simpa using (hlim_add.const_mul (1 / 2 : ℝ)).add (hlim_sub.const_mul (1 / 2 : ℝ))
    have hD_zero : ∫ ω, D ω ∂P = 0 := by
      refine le_antisymm ?_ (integral_nonneg hD_nn)
      exact ge_of_tendsto hlim_rhs (eventually_atTop.2 ⟨N₀, hle_n⟩)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hD_nn) hD_int).mp
      hD_zero] with ω hω t ht
    have hle0 : |Mdiff t ω - IXY t ω| ≤ 0 :=
      (abs_le_sSup_image_Iic ht (hMdiff_cont ω |>.sub
        (hIXY.hasContinuousSupMoment.continuousOn_path ω))).trans_eq hω
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))
  have hcov_xy := integrableOn_hsCovarReal hIX.isStronglyProgressiveOn hIY.isStronglyProgressiveOn
    hIX.ae_integrableOn_hilbertSchmidtNorm_sq hIY.ae_integrableOn_hilbertSchmidtNorm_sq
  filter_upwards [hito_add, hito_sub, hM_eq, hbX_ae, hbY_ae,
    hIadd.ae_integrableOn_hilbertSchmidtNorm_sq,
    hIsub.ae_integrableOn_hilbertSchmidtNorm_sq, hcov_xy] with
    ω hadd hsub hMeq hbx hby hhs_add hhs_sub hxy t ht
  have hsubI : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
    Icc_subset_Icc_right (by exact_mod_cast ht : (t : ℝ) ≤ (T : ℝ))
  have hX_cont := hX.continuousOn_path ω
  have hY_cont := hY.continuousOn_path ω
  have hxbx : IntegrableOn (fun s : ℝ ↦ X s.toNNReal ω * bX s.toNNReal ω) (Icc (0 : ℝ) t) :=
    (integrableOn_mul_of_bounded hX_cont ⟨RX, fun t ht ↦ hRX t ht ω⟩
      (b := fun s ↦ bX s ω) hbx).mono_set hsubI
  have hxby : IntegrableOn (fun s : ℝ ↦ X s.toNNReal ω * bY s.toNNReal ω) (Icc (0 : ℝ) t) :=
    (integrableOn_mul_of_bounded hX_cont ⟨RX, fun t ht ↦ hRX t ht ω⟩
      (b := fun s ↦ bY s ω) hby).mono_set hsubI
  have hybx : IntegrableOn (fun s : ℝ ↦ Y s.toNNReal ω * bX s.toNNReal ω) (Icc (0 : ℝ) t) :=
    (integrableOn_mul_of_bounded hY_cont ⟨RY, fun t ht ↦ hRY t ht ω⟩
      (b := fun s ↦ bX s ω) hbx).mono_set hsubI
  have hyby : IntegrableOn (fun s : ℝ ↦ Y s.toNNReal ω * bY s.toNNReal ω) (Icc (0 : ℝ) t) :=
    (integrableOn_mul_of_bounded hY_cont ⟨RY, fun t ht ↦ hRY t ht ω⟩
      (b := fun s ↦ bY s ω) hby).mono_set hsubI
  have hadd_eval := hadd t ht
  have hsub_eval := hsub t ht
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    starRingEnd_apply, star_trivial] at hadd_eval hsub_eval
  have hd_add : ∫ s in Icc (0 : ℝ) t, (X s.toNNReal ω + Y s.toNNReal ω) *
      (bX s.toNNReal ω + bY s.toNNReal ω) =
      (∫ s in Icc (0 : ℝ) t, X s.toNNReal ω * bX s.toNNReal ω) +
      (∫ s in Icc (0 : ℝ) t, X s.toNNReal ω * bY s.toNNReal ω) +
      (∫ s in Icc (0 : ℝ) t, Y s.toNNReal ω * bX s.toNNReal ω) +
      (∫ s in Icc (0 : ℝ) t, Y s.toNNReal ω * bY s.toNNReal ω) := by
    have heq : (fun s : ℝ ↦ (X s.toNNReal ω + Y s.toNNReal ω) *
        (bX s.toNNReal ω + bY s.toNNReal ω)) =
        fun s ↦ X s.toNNReal ω * bX s.toNNReal ω + X s.toNNReal ω * bY s.toNNReal ω +
          Y s.toNNReal ω * bX s.toNNReal ω + Y s.toNNReal ω * bY s.toNNReal ω := by
      funext s; ring
    have ha12 : IntegrableOn (fun s : ℝ ↦
        X s.toNNReal ω * bX s.toNNReal ω + X s.toNNReal ω * bY s.toNNReal ω) (Icc (0 : ℝ) t) :=
      hxbx.add hxby
    have ha123 : IntegrableOn (fun s : ℝ ↦
        X s.toNNReal ω * bX s.toNNReal ω + X s.toNNReal ω * bY s.toNNReal ω +
          Y s.toNNReal ω * bX s.toNNReal ω) (Icc (0 : ℝ) t) :=
      ha12.add hybx
    rw [heq, integral_add ha123 hyby, integral_add ha12 hybx, integral_add hxbx hxby]
  have hd_sub : ∫ s in Icc (0 : ℝ) t, (X s.toNNReal ω - Y s.toNNReal ω) *
      (bX s.toNNReal ω - bY s.toNNReal ω) =
      (∫ s in Icc (0 : ℝ) t, X s.toNNReal ω * bX s.toNNReal ω) -
      (∫ s in Icc (0 : ℝ) t, X s.toNNReal ω * bY s.toNNReal ω) -
      (∫ s in Icc (0 : ℝ) t, Y s.toNNReal ω * bX s.toNNReal ω) +
      (∫ s in Icc (0 : ℝ) t, Y s.toNNReal ω * bY s.toNNReal ω) := by
    have heq : (fun s : ℝ ↦ (X s.toNNReal ω - Y s.toNNReal ω) *
        (bX s.toNNReal ω - bY s.toNNReal ω)) =
        fun s ↦ X s.toNNReal ω * bX s.toNNReal ω - X s.toNNReal ω * bY s.toNNReal ω -
          Y s.toNNReal ω * bX s.toNNReal ω + Y s.toNNReal ω * bY s.toNNReal ω := by
      funext s; ring
    have hs12 : IntegrableOn (fun s : ℝ ↦
        X s.toNNReal ω * bX s.toNNReal ω - X s.toNNReal ω * bY s.toNNReal ω) (Icc (0 : ℝ) t) :=
      hxbx.sub hxby
    have hs123 : IntegrableOn (fun s : ℝ ↦
        X s.toNNReal ω * bX s.toNNReal ω - X s.toNNReal ω * bY s.toNNReal ω -
          Y s.toNNReal ω * bX s.toNNReal ω) (Icc (0 : ℝ) t) :=
      hs12.sub hybx
    rw [heq, integral_add hs123 hyby, integral_sub hs12 hybx, integral_sub hxbx hxby]
  have hcov_diff :
      (∫ s in Icc (0 : ℝ) t, (ΦX s.toNNReal ω + ΦY s.toNNReal ω).hilbertSchmidtNorm ^ 2) -
      (∫ s in Icc (0 : ℝ) t, (ΦX s.toNNReal ω - ΦY s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
      4 * ∫ s in Icc (0 : ℝ) t, hsCovarReal (ΦX s.toNNReal ω) (ΦY s.toNNReal ω) := by
    rw [← integral_sub (hhs_add.mono_set hsubI) (hhs_sub.mono_set hsubI), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Icc fun s _ ↦
      (four_mul_hsCovarReal (ΦX s.toNNReal ω) (ΦY s.toNNReal ω)).symm
  have hd_pair : ∫ s in Icc (0 : ℝ) t,
      (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω) =
      (∫ s in Icc (0 : ℝ) t, X s.toNNReal ω * bY s.toNNReal ω) +
      (∫ s in Icc (0 : ℝ) t, Y s.toNNReal ω * bX s.toNNReal ω) :=
    integral_add hxby hybx
  have hMeq_eval := hMeq t ht
  have hsq_t : (X t ω + Y t ω) ^ 2 - (X t ω - Y t ω) ^ 2 = 4 * (X t ω * Y t ω) := by ring
  have hsq_0 : (X 0 ω + Y 0 ω) ^ 2 - (X 0 ω - Y 0 ω) ^ 2 = 4 * (X 0 ω * Y 0 ω) := by ring
  rw [hd_add] at hadd_eval
  rw [hd_sub] at hsub_eval
  rw [hd_pair]
  linarith [hxy]

end RealItoProduct

/-! ### Section 2: Complex Lift, Hilbert–Schmidt Covariation, and Complex Wiener Integrals -/

section ComplexWienerAndCovar

/-- Real-part projection of a bounded linear map `RealHSpace 0 →L[ℝ] ℂ`. -/
def reProj (Φ : RealHSpace 0 →L[ℝ] ℂ) : RealHSpace 0 →L[ℝ] ℝ :=
  Complex.reCLM.comp Φ

/-- Imaginary-part projection of a bounded linear map `RealHSpace 0 →L[ℝ] ℂ`. -/
def imProj (Φ : RealHSpace 0 →L[ℝ] ℂ) : RealHSpace 0 →L[ℝ] ℝ :=
  Complex.imCLM.comp Φ

theorem reProj_def (Φ : RealHSpace 0 →L[ℝ] ℂ) : reProj Φ = Complex.reCLM.comp Φ := by rfl

theorem imProj_def (Φ : RealHSpace 0 →L[ℝ] ℂ) : imProj Φ = Complex.imCLM.comp Φ := by rfl

@[simp] theorem reProj_apply (Φ : RealHSpace 0 →L[ℝ] ℂ) (f : RealHSpace 0) :
    reProj Φ f = (Φ f).re := by rfl

@[simp] theorem imProj_apply (Φ : RealHSpace 0 →L[ℝ] ℂ) (f : RealHSpace 0) :
    imProj Φ f = (Φ f).im := by rfl

@[simp] theorem reProj_zero : reProj (0 : RealHSpace 0 →L[ℝ] ℂ) = 0 := by ext; simp
@[simp] theorem imProj_zero : imProj (0 : RealHSpace 0 →L[ℝ] ℂ) = 0 := by ext; simp

@[simp] theorem reProj_add (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    reProj (Φ₁ + Φ₂) = reProj Φ₁ + reProj Φ₂ := by ext; simp

@[simp] theorem imProj_add (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    imProj (Φ₁ + Φ₂) = imProj Φ₁ + imProj Φ₂ := by ext; simp

@[simp] theorem reProj_sub (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    reProj (Φ₁ - Φ₂) = reProj Φ₁ - reProj Φ₂ := by ext; simp

@[simp] theorem imProj_sub (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    imProj (Φ₁ - Φ₂) = imProj Φ₁ - imProj Φ₂ := by ext; simp

@[simp] theorem reProj_neg (Φ : RealHSpace 0 →L[ℝ] ℂ) : reProj (-Φ) = -reProj Φ := by ext; simp
@[simp] theorem imProj_neg (Φ : RealHSpace 0 →L[ℝ] ℂ) : imProj (-Φ) = -imProj Φ := by ext; simp

@[simp] theorem reProj_smul_real (r : ℝ) (Φ : RealHSpace 0 →L[ℝ] ℂ) :
    reProj (r • Φ) = r • reProj Φ := by ext; simp

@[simp] theorem imProj_smul_real (r : ℝ) (Φ : RealHSpace 0 →L[ℝ] ℂ) :
    imProj (r • Φ) = r • imProj Φ := by ext; simp

theorem reProj_smul_complex (c : ℂ) (Φ : RealHSpace 0 →L[ℝ] ℂ) :
    reProj (c • Φ) = c.re • reProj Φ - c.im • imProj Φ := by
  ext f; simp [Complex.mul_re]

theorem imProj_smul_complex (c : ℂ) (Φ : RealHSpace 0 →L[ℝ] ℂ) :
    imProj (c • Φ) = c.re • imProj Φ + c.im • reProj Φ := by
  ext f; simp [Complex.mul_im]

theorem continuous_reProj : Continuous (reProj : (RealHSpace 0 →L[ℝ] ℂ) → (RealHSpace 0 →L[ℝ] ℝ)) :=
  ((ContinuousLinearMap.compL ℝ (RealHSpace 0) ℂ ℝ) Complex.reCLM).continuous

theorem continuous_imProj : Continuous (imProj : (RealHSpace 0 →L[ℝ] ℂ) → (RealHSpace 0 →L[ℝ] ℝ)) :=
  ((ContinuousLinearMap.compL ℝ (RealHSpace 0) ℂ ℝ) Complex.imCLM).continuous

theorem norm_reProj_le (Φ : RealHSpace 0 →L[ℝ] ℂ) : ‖reProj Φ‖ ≤ ‖Φ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun f ↦ ?_
  rw [reProj_apply, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm (Φ f)).trans (Φ.le_opNorm f)

theorem norm_imProj_le (Φ : RealHSpace 0 →L[ℝ] ℂ) : ‖imProj Φ‖ ≤ ‖Φ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun f ↦ ?_
  rw [imProj_apply, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm (Φ f)).trans (Φ.le_opNorm f)

/-- Row-wise square-summability of any bounded `ℝ`-linear map `RealHSpace 0 →L[ℝ] ℂ` on
`realFourierBasis`. -/
theorem summable_sq_toComplex (Φ : RealHSpace 0 →L[ℝ] ℂ) :
    Summable (fun k : ℤ ↦ ‖Φ (realFourierBasis k)‖ ^ 2) := by
  have h1 := summable_sq_realFourierBasis (reProj Φ)
  have h2 := summable_sq_realFourierBasis (imProj Φ)
  refine (h1.add h2).congr fun k ↦ ?_
  simp only [reProj_apply, imProj_apply, Real.norm_eq_abs, sq_abs, Complex.sq_norm]
  rw [Complex.normSq_apply]; ring

/-- Every bounded `ℝ`-linear functional `RealHSpace 0 →L[ℝ] ℂ` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_toComplex (Φ : RealHSpace 0 →L[ℝ] ℂ) : Φ.IsHilbertSchmidt :=
  (isHilbertSchmidt_iff_summable_realFourierBasis Φ).2 (summable_sq_toComplex Φ)

/-- Exact Hilbert–Schmidt squared-norm decomposition `‖Φ‖_HS^2 = ‖reProj Φ‖_HS^2 + ‖imProj Φ‖_HS^2`.
-/
theorem sq_hilbertSchmidtNorm_toComplex (Φ : RealHSpace 0 →L[ℝ] ℂ) :
    Φ.hilbertSchmidtNorm ^ 2 =
      (reProj Φ).hilbertSchmidtNorm ^ 2 + (imProj Φ).hilbertSchmidtNorm ^ 2 := by
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm Φ realFourierBasis,
    sq_hilbertSchmidtNorm_toReal (reProj Φ), sq_hilbertSchmidtNorm_toReal (imProj Φ)]
  have he : Φ.hilbertSchmidtEnergy realFourierBasis =
      ∑' k : ℤ, ENNReal.ofReal (‖Φ (realFourierBasis k)‖ ^ 2) := by
    simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [he, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top),
    ← (summable_sq_realFourierBasis (reProj Φ)).tsum_add
      (summable_sq_realFourierBasis (imProj Φ))]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  simp only [reProj_apply, imProj_apply, Real.norm_eq_abs, sq_abs, Complex.sq_norm]
  rw [Complex.normSq_apply]; ring

theorem hilbertSchmidtNorm_reProj_le (Φ : RealHSpace 0 →L[ℝ] ℂ) :
    (reProj Φ).hilbertSchmidtNorm ≤ Φ.hilbertSchmidtNorm := by
  refine (sq_le_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)).1 ?_
  rw [sq_hilbertSchmidtNorm_toComplex]
  linarith [sq_nonneg (imProj Φ).hilbertSchmidtNorm]

theorem hilbertSchmidtNorm_imProj_le (Φ : RealHSpace 0 →L[ℝ] ℂ) :
    (imProj Φ).hilbertSchmidtNorm ≤ Φ.hilbertSchmidtNorm := by
  refine (sq_le_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)).1 ?_
  rw [sq_hilbertSchmidtNorm_toComplex]
  linarith [sq_nonneg (reProj Φ).hilbertSchmidtNorm]

theorem hilbertSchmidtNorm_toComplex_le (Φ : RealHSpace 0 →L[ℝ] ℂ) :
    Φ.hilbertSchmidtNorm ≤ 2 * ‖Φ‖ := by
  refine (sq_le_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (by positivity : 0 ≤ 2 * ‖Φ‖)).1 ?_
  rw [sq_hilbertSchmidtNorm_toComplex, hilbertSchmidtNorm_toReal, hilbertSchmidtNorm_toReal]
  have h1 : ‖reProj Φ‖ ≤ ‖Φ‖ := norm_reProj_le Φ
  have h2 : ‖imProj Φ‖ ≤ ‖Φ‖ := norm_imProj_le Φ
  nlinarith [norm_nonneg (reProj Φ), norm_nonneg (imProj Φ), norm_nonneg Φ]

@[simp] theorem hilbertSchmidtNorm_smul_complex (c : ℂ) (Φ : RealHSpace 0 →L[ℝ] ℂ) :
    (c • Φ).hilbertSchmidtNorm = ‖c‖ * Φ.hilbertSchmidtNorm := by
  refine (sq_eq_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (mul_nonneg (norm_nonneg c) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ))).1 ?_
  rw [mul_pow]
  have lhs_eq : (c • Φ).hilbertSchmidtNorm ^ 2 = ∑' k : ℤ, ‖(c • Φ) (realFourierBasis k)‖ ^ 2 := by
    rw [ContinuousLinearMap.sq_hilbertSchmidtNorm (c • Φ) realFourierBasis]
    have he : (c • Φ).hilbertSchmidtEnergy realFourierBasis =
        ∑' k : ℤ, ENNReal.ofReal (‖(c • Φ) (realFourierBasis k)‖ ^ 2) := by
      simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
      exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [he, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact tsum_congr fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have rhs_eq : Φ.hilbertSchmidtNorm ^ 2 = ∑' k : ℤ, ‖Φ (realFourierBasis k)‖ ^ 2 := by
    rw [ContinuousLinearMap.sq_hilbertSchmidtNorm Φ realFourierBasis]
    have he : Φ.hilbertSchmidtEnergy realFourierBasis =
        ∑' k : ℤ, ENNReal.ofReal (‖Φ (realFourierBasis k)‖ ^ 2) := by
      simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
      exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [he, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact tsum_congr fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  rw [lhs_eq, rhs_eq, ← (summable_sq_toComplex Φ).tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- Complex Hilbert–Schmidt covariation $\sum_{k \in \mathbb{Z}} \Phi_1(e_k) \Phi_2(e_k)$ for
bounded `ℝ`-linear maps `Φ₁, Φ₂ : RealHSpace 0 →L[ℝ] ℂ`. -/
def hsCovarComplex (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℂ) : ℂ :=
  ∑' k : ℤ, Φ₁ (realFourierBasis k) * Φ₂ (realFourierBasis k)

theorem hsCovarComplex_def (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    hsCovarComplex Φ₁ Φ₂ = ∑' k : ℤ, Φ₁ (realFourierBasis k) * Φ₂ (realFourierBasis k) := by rfl

theorem summable_hsCovarComplex (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    Summable (fun k : ℤ ↦ Φ₁ (realFourierBasis k) * Φ₂ (realFourierBasis k)) := by
  refine Summable.of_norm ?_
  have h1 := summable_sq_toComplex Φ₁
  have h2 := summable_sq_toComplex Φ₂
  refine ((h1.add h2).mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_mul]
  nlinarith [sq_nonneg (‖Φ₁ (realFourierBasis k)‖ - ‖Φ₂ (realFourierBasis k)‖)]

theorem hsCovarComplex_eq (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    hsCovarComplex Φ₁ Φ₂ =
      ((hsCovarReal (reProj Φ₁) (reProj Φ₂) - hsCovarReal (imProj Φ₁) (imProj Φ₂) : ℝ) : ℂ) +
      Complex.I *
        ((hsCovarReal (reProj Φ₁) (imProj Φ₂) + hsCovarReal (imProj Φ₁) (reProj Φ₂) : ℝ) : ℂ) := by
  have hsum := summable_hsCovarComplex Φ₁ Φ₂
  have hsrr := summable_hsCovarReal (reProj Φ₁) (reProj Φ₂)
  have hsii := summable_hsCovarReal (imProj Φ₁) (imProj Φ₂)
  have hsri := summable_hsCovarReal (reProj Φ₁) (imProj Φ₂)
  have hsir := summable_hsCovarReal (imProj Φ₁) (reProj Φ₂)
  apply Complex.ext
  · change Complex.reCLM (∑' k : ℤ, Φ₁ (realFourierBasis k) * Φ₂ (realFourierBasis k)) = _
    rw [Complex.reCLM.map_tsum hsum]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, zero_mul, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero]
    simp only [← reProj_apply, ← imProj_apply]
    rw [hsCovarReal_def, hsCovarReal_def, ← hsrr.tsum_sub hsii]
  · change Complex.imCLM (∑' k : ℤ, Φ₁ (realFourierBasis k) * Φ₂ (realFourierBasis k)) = _
    rw [Complex.imCLM.map_tsum hsum]
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.add_im, Complex.ofReal_im,
      Complex.I_im, one_mul, Complex.ofReal_re, Complex.I_re, mul_zero, zero_add]
    simp only [← reProj_apply, ← imProj_apply]
    rw [hsCovarReal_def, hsCovarReal_def, ← hsri.tsum_add hsir]

theorem continuous_hsCovarComplex :
    Continuous (fun p : (RealHSpace 0 →L[ℝ] ℂ) × (RealHSpace 0 →L[ℝ] ℂ) ↦
      hsCovarComplex p.1 p.2) := by
  have heq : (fun p : (RealHSpace 0 →L[ℝ] ℂ) × (RealHSpace 0 →L[ℝ] ℂ) ↦
      hsCovarComplex p.1 p.2) = fun p ↦
      ((hsCovarReal (reProj p.1) (reProj p.2) - hsCovarReal (imProj p.1) (imProj p.2) : ℝ) : ℂ) +
      Complex.I *
        ((hsCovarReal (reProj p.1) (imProj p.2) + hsCovarReal (imProj p.1) (reProj p.2) : ℝ) : ℂ) :=
    funext fun p ↦ hsCovarComplex_eq p.1 p.2
  rw [heq]
  have h1 := continuous_hsCovarReal.comp
    ((continuous_reProj.comp continuous_fst).prodMk (continuous_reProj.comp continuous_snd))
  have h2 := continuous_hsCovarReal.comp
    ((continuous_imProj.comp continuous_fst).prodMk (continuous_imProj.comp continuous_snd))
  have h3 := continuous_hsCovarReal.comp
    ((continuous_reProj.comp continuous_fst).prodMk (continuous_imProj.comp continuous_snd))
  have h4 := continuous_hsCovarReal.comp
    ((continuous_imProj.comp continuous_fst).prodMk (continuous_reProj.comp continuous_snd))
  exact (Complex.continuous_ofReal.comp (h1.sub h2)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (h3.add h4)))

theorem norm_hsCovarComplex_le (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    ‖hsCovarComplex Φ₁ Φ₂‖ ≤ Φ₁.hilbertSchmidtNorm * Φ₂.hilbertSchmidtNorm := by
  have h1 : Summable (fun k : ℤ ↦ ‖Φ₁ (realFourierBasis k)‖ ^ (2 : ℝ)) :=
    (summable_sq_toComplex Φ₁).congr fun k ↦ (Real.rpow_two _).symm
  have h2 : Summable (fun k : ℤ ↦ ‖Φ₂ (realFourierBasis k)‖ ^ (2 : ℝ)) :=
    (summable_sq_toComplex Φ₂).congr fun k ↦ (Real.rpow_two _).symm
  obtain ⟨hsum, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) h1 h2
  have hts : ‖hsCovarComplex Φ₁ Φ₂‖ ≤
      ∑' k : ℤ, ‖Φ₁ (realFourierBasis k)‖ * ‖Φ₂ (realFourierBasis k)‖ :=
    (norm_tsum_le_tsum_norm (by simpa only [norm_mul] using hsum)).trans_eq
      (tsum_congr fun _ ↦ norm_mul _ _)
  have hn (Φ : RealHSpace 0 →L[ℝ] ℂ) :
      (∑' k : ℤ, ‖Φ (realFourierBasis k)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = Φ.hilbertSchmidtNorm := by
    have he : Φ.hilbertSchmidtEnergy realFourierBasis =
        ∑' k : ℤ, ENNReal.ofReal (‖Φ (realFourierBasis k)‖ ^ 2) := by
      simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
      exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hsq : Φ.hilbertSchmidtNorm ^ 2 = ∑' k : ℤ, ‖Φ (realFourierBasis k)‖ ^ 2 := by
      rw [ContinuousLinearMap.sq_hilbertSchmidtNorm Φ realFourierBasis, he,
        ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
      exact tsum_congr fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, ← hsq,
      Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)]
  exact hts.trans (hle.trans_eq (by rw [hn Φ₁, hn Φ₂]))

theorem hsCovarComplex_comm (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    hsCovarComplex Φ₁ Φ₂ = hsCovarComplex Φ₂ Φ₁ :=
  tsum_congr fun _ ↦ mul_comm _ _

@[simp] theorem hsCovarComplex_zero_left (Φ : RealHSpace 0 →L[ℝ] ℂ) :
    hsCovarComplex 0 Φ = 0 := by simp [hsCovarComplex]

@[simp] theorem hsCovarComplex_zero_right (Φ : RealHSpace 0 →L[ℝ] ℂ) :
    hsCovarComplex Φ 0 = 0 := by simp [hsCovarComplex]

theorem hsCovarComplex_add_left (Φ₁ Φ₂ Ψ : RealHSpace 0 →L[ℝ] ℂ) :
    hsCovarComplex (Φ₁ + Φ₂) Ψ = hsCovarComplex Φ₁ Ψ + hsCovarComplex Φ₂ Ψ := by
  simp only [hsCovarComplex, add_apply, add_mul]
  exact (summable_hsCovarComplex Φ₁ Ψ).tsum_add (summable_hsCovarComplex Φ₂ Ψ)

theorem hsCovarComplex_add_right (Φ Ψ₁ Ψ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    hsCovarComplex Φ (Ψ₁ + Ψ₂) = hsCovarComplex Φ Ψ₁ + hsCovarComplex Φ Ψ₂ := by
  simp only [hsCovarComplex, add_apply, mul_add]
  exact (summable_hsCovarComplex Φ Ψ₁).tsum_add (summable_hsCovarComplex Φ Ψ₂)

theorem hsCovarComplex_sub_left (Φ₁ Φ₂ Ψ : RealHSpace 0 →L[ℝ] ℂ) :
    hsCovarComplex (Φ₁ - Φ₂) Ψ = hsCovarComplex Φ₁ Ψ - hsCovarComplex Φ₂ Ψ := by
  simp only [hsCovarComplex, sub_apply, sub_mul]
  exact (summable_hsCovarComplex Φ₁ Ψ).tsum_sub (summable_hsCovarComplex Φ₂ Ψ)

theorem hsCovarComplex_sub_right (Φ Ψ₁ Ψ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    hsCovarComplex Φ (Ψ₁ - Ψ₂) = hsCovarComplex Φ Ψ₁ - hsCovarComplex Φ Ψ₂ := by
  simp only [hsCovarComplex, sub_apply, mul_sub]
  exact (summable_hsCovarComplex Φ Ψ₁).tsum_sub (summable_hsCovarComplex Φ Ψ₂)

theorem hsCovarComplex_smul_left (c : ℂ) (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    hsCovarComplex (c • Φ₁) Φ₂ = c * hsCovarComplex Φ₁ Φ₂ := by
  simp only [hsCovarComplex, smul_apply, smul_eq_mul, mul_assoc]
  exact (summable_hsCovarComplex Φ₁ Φ₂).tsum_mul_left c

theorem hsCovarComplex_smul_right (c : ℂ) (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    hsCovarComplex Φ₁ (c • Φ₂) = c * hsCovarComplex Φ₁ Φ₂ := by
  rw [hsCovarComplex_comm, hsCovarComplex_smul_left, hsCovarComplex_comm]

/-- Interaction-mode evaluation map $f \mapsto e^{-i t n^3} \hat f(n)$ as a continuous
$\mathbb{R}$-linear functional `RealHSpace s →L[ℝ] ℂ`. -/
def modeEvalRealCLM (s t : ℝ) (n : ℤ) : RealHSpace s →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ (airyPhase (-t) n)).comp (RealHSpace.coeffCLM n)

theorem modeEvalRealCLM_def (s t : ℝ) (n : ℤ) :
    modeEvalRealCLM s t n =
      (ContinuousLinearMap.mul ℝ ℂ (airyPhase (-t) n)).comp (RealHSpace.coeffCLM n) := by rfl

@[simp] theorem modeEvalRealCLM_apply (s t : ℝ) (n : ℤ) (f : RealHSpace s) :
    modeEvalRealCLM s t n f = airyPhase (-t) n * f.coeff n := by
  simp [modeEvalRealCLM]

theorem continuous_modeEvalRealCLM (s : ℝ) (n : ℤ) :
    Continuous (fun t : ℝ ↦ modeEvalRealCLM s t n) := by
  have hphase : Continuous (fun t : ℝ ↦ airyPhase (-t) n) := by
    simp only [airyPhase_def]; fun_prop
  have hmul : Continuous (fun t : ℝ ↦ ContinuousLinearMap.mul ℝ ℂ (airyPhase (-t) n)) :=
    (ContinuousLinearMap.mul ℝ ℂ).continuous.comp hphase
  exact ((ContinuousLinearMap.compL ℝ (RealHSpace s) ℂ ℂ).flip
    (RealHSpace.coeffCLM n)).continuous.comp hmul

/-- **Modewise complex covariation identity** (`eq. (3.6)` / `(NF1)`):
$\sum_k (e^{-i t n_1^3} \widehat{\Phi(e_k)}(n_1))(e^{-i t n_2^3} \widehat{\Phi(e_k)}(n_2)) =
e^{-i t (n_1^3 + n_2^3)} (\Phi \Phi^*)_{n_1, -n_2}$. -/
theorem hsCovarComplex_mode {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpace s)
    (t : ℝ) (n₁ n₂ : ℤ) :
    hsCovarComplex ((modeEvalRealCLM s t n₁).comp Φ) ((modeEvalRealCLM s t n₂).comp Φ) =
      oscPhase t (-(n₁ ^ 3 + n₂ ^ 3)) * phiPhiStar Φ n₁ n₂ := by
  simp only [hsCovarComplex_def, ContinuousLinearMap.comp_apply, modeEvalRealCLM_apply,
    phiPhiStar_def]
  have hphase : airyPhase (-t) n₁ * airyPhase (-t) n₂ = oscPhase t (-(n₁ ^ 3 + n₂ ^ 3)) := by
    rw [← oscPhase_cube_eq_airyPhase, ← oscPhase_cube_eq_airyPhase, ← oscPhase_add_freq]
    simp only [oscPhase_def]; congr 1; push_cast; ring
  calc ∑' k : ℤ, (airyPhase (-t) n₁ * (Φ (realFourierBasis k)).coeff n₁) *
        (airyPhase (-t) n₂ * (Φ (realFourierBasis k)).coeff n₂)
      = ∑' k : ℤ, (airyPhase (-t) n₁ * airyPhase (-t) n₂) *
          ((Φ (realFourierBasis k)).coeff n₁ * (Φ (realFourierBasis k)).coeff n₂) := by
        refine tsum_congr fun k ↦ by ring
    _ = (airyPhase (-t) n₁ * airyPhase (-t) n₂) *
          ∑' k : ℤ, (Φ (realFourierBasis k)).coeff n₁ * (Φ (realFourierBasis k)).coeff n₂ :=
        tsum_mul_left
    _ = oscPhase t (-(n₁ ^ 3 + n₂ ^ 3)) *
          ∑' k : ℤ, (Φ (realFourierBasis k)).coeff n₁ * (Φ (realFourierBasis k)).coeff n₂ := by
        rw [hphase]

/-- Mean-zero specialization of `hsCovarComplex_mode`. -/
theorem hsCovarComplex_mode_zero {s : ℝ} (Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero s)
    (t : ℝ) (n₁ n₂ : ℤ) :
    hsCovarComplex ((modeEvalRealCLM s t n₁).comp (zeroMeanValCLM s ∘L Φ))
        ((modeEvalRealCLM s t n₂).comp (zeroMeanValCLM s ∘L Φ)) =
      oscPhase t (-(n₁ ^ 3 + n₂ ^ 3)) * phiPhiStar (zeroMeanValCLM s ∘L Φ) n₁ n₂ :=
  hsCovarComplex_mode (zeroMeanValCLM s ∘L Φ) t n₁ n₂

private lemma hasContinuousSupMoment_comp_clm {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ≥0∞}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : ℝ≥0 → Ω → E} (L : E →L[ℝ] F) (hX : HasContinuousSupMoment ℱ P T p X) :
    HasContinuousSupMoment ℱ P T p (fun t ω ↦ L (X t ω)) := by
  refine ⟨fun t ht ↦ L.continuous.comp_stronglyMeasurable (hX.stronglyAdapted ht),
    fun ω ↦ L.continuous.comp_continuousOn (hX.continuousOn_path ω), ?_⟩
  have hmeas := measurable_sSup_norm_image_Iic (T := T)
    (fun t ht ↦ (L.continuous.comp_stronglyMeasurable (hX.stronglyAdapted ht)).mono (ℱ.le t))
    (fun ω ↦ L.continuous.comp_continuousOn (hX.continuousOn_path ω))
  refine (hX.memLp_sSup_norm.const_mul ‖L‖).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖L (X t ω)‖) '' Iic T) :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
  rw [Real.norm_of_nonneg hnn]
  refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact (L.le_opNorm (X t ω)).trans
    (mul_le_mul_of_nonneg_left (norm_le_sSup_image_Iic ht (hX.continuousOn_path ω)) (norm_nonneg L))

/-- Complex cylindrical Hilbert–Schmidt Wiener integral on `[0, T]`, defined via its real and
imaginary scalar projections. -/
def IsComplexWienerIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℤ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (Φ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)) (I : ℝ≥0 → Ω → ℂ) : Prop :=
  IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun s ω ↦ reProj (Φ s ω)) (fun t ω ↦ (I t ω).re) ∧
    IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun s ω ↦ imProj (Φ s ω)) (fun t ω ↦ (I t ω).im)

theorem isComplexWienerIntegral_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℤ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (Φ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)) (I : ℝ≥0 → Ω → ℂ) :
    IsComplexWienerIntegral ℱ P β T Φ I =
      (IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
          (fun s ω ↦ reProj (Φ s ω)) (fun t ω ↦ (I t ω).re) ∧
        IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
          (fun s ω ↦ imProj (Φ s ω)) (fun t ω ↦ (I t ω).im)) := by rfl

theorem isComplexWienerIntegral_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)} {I : ℝ≥0 → Ω → ℂ} :
    IsComplexWienerIntegral ℱ P β T Φ I ↔
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
          (fun s ω ↦ reProj (Φ s ω)) (fun t ω ↦ (I t ω).re) ∧
        IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
          (fun s ω ↦ imProj (Φ s ω)) (fun t ω ↦ (I t ω).im) := by rfl

section ComplexWienerAPI

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {β : ℤ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {Φ Φ₁ Φ₂ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)}
  {I I₁ I₂ : ℝ≥0 → Ω → ℂ}

theorem IsComplexWienerIntegral.re (h : IsComplexWienerIntegral ℱ P β T Φ I) :
    IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun s ω ↦ reProj (Φ s ω)) (fun t ω ↦ (I t ω).re) := h.1

theorem IsComplexWienerIntegral.im (h : IsComplexWienerIntegral ℱ P β T Φ I) :
    IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
      (fun s ω ↦ imProj (Φ s ω)) (fun t ω ↦ (I t ω).im) := h.2

private def imCLMToC : ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I

@[simp] private theorem imCLMToC_apply (x : ℝ) : imCLMToC x = (x : ℂ) * Complex.I := by
  simp [imCLMToC]

theorem isComplexWienerIntegral_iff_cylindrical
    (hβ : IsNormalCylindricalBrownian ℱ β P) :
    IsComplexWienerIntegral ℱ P β T Φ I ↔
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T Φ I := by
  constructor
  · intro h
    have hre := h.re.comp_left hβ Complex.ofRealCLM
    have him := h.im.comp_left hβ imCLMToC
    have heq_I : (fun t ω ↦ Complex.ofRealCLM (I t ω).re + imCLMToC (I t ω).im) = I := by
      funext t ω; simp [Complex.re_add_im]
    have hsum := hre.wAdd hβ him
    rw [heq_I] at hsum
    refine hsum.congr_integrand fun s _ ω ↦ ?_
    ext f; simp [Complex.re_add_im]
  · intro h
    exact ⟨h.comp_left hβ Complex.reCLM, h.comp_left hβ Complex.imCLM⟩

theorem IsComplexWienerIntegral.isCylindricalHSWienerIntegral
    (hβ : IsNormalCylindricalBrownian ℱ β P) (h : IsComplexWienerIntegral ℱ P β T Φ I) :
    IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T Φ I :=
  (isComplexWienerIntegral_iff_cylindrical hβ).1 h

theorem IsComplexWienerIntegral.hasContinuousSupMoment
    (h : IsComplexWienerIntegral ℱ P β T Φ I) :
    HasContinuousSupMoment ℱ P T 2 I := by
  have hm := (hasContinuousSupMoment_comp_clm Complex.ofRealCLM h.re.hasContinuousSupMoment).add
    (hasContinuousSupMoment_comp_clm imCLMToC h.im.hasContinuousSupMoment)
  have heq : (fun t ω ↦ Complex.ofRealCLM (I t ω).re + imCLMToC (I t ω).im) = I := by
    funext t ω; simp [Complex.re_add_im]
  rwa [heq] at hm

theorem IsComplexWienerIntegral.isStronglyProgressiveOn
    (h : IsComplexWienerIntegral ℱ P β T Φ I) :
    IsStronglyProgressiveOn ℱ T Φ := by
  have hc1 := h.re.isStronglyProgressiveOn.comp_continuous
    ((ContinuousLinearMap.compL ℝ (RealHSpace 0) ℝ ℂ) Complex.ofRealCLM).continuous
  have hc2 := h.im.isStronglyProgressiveOn.comp_continuous
    ((ContinuousLinearMap.compL ℝ (RealHSpace 0) ℝ ℂ) imCLMToC).continuous
  have heq : (fun t ω ↦ Complex.ofRealCLM.comp (reProj (Φ t ω)) +
      imCLMToC.comp (imProj (Φ t ω))) = Φ := by
    funext t ω; ext f; simp [Complex.re_add_im]
  simpa [heq] using hc1.add hc2

theorem IsComplexWienerIntegral.eval_zero (h : IsComplexWienerIntegral ℱ P β T Φ I) (ω : Ω) :
    I 0 ω = 0 :=
  Complex.ext (h.re.eval_zero ω) (h.im.eval_zero ω)

theorem IsComplexWienerIntegral.integral_eq_zero
    (hβ : IsNormalCylindricalBrownian ℱ β P) (h : IsComplexWienerIntegral ℱ P β T Φ I)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, I t ω ∂P = 0 :=
  (h.isCylindricalHSWienerIntegral hβ).integral_eq_zero ht

theorem isComplexWienerIntegral_zero (hβ : IsNormalCylindricalBrownian ℱ β P) :
    IsComplexWienerIntegral ℱ P β T 0 0 :=
  (isComplexWienerIntegral_iff_cylindrical hβ).2
    (isCylindricalHSWienerIntegral_zero hβ.isCylindricalPreBrownian realFourierBasis T)

theorem exists_isComplexWienerIntegral (hβ : IsNormalCylindricalBrownian ℱ β P)
    (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T))
    (hΦ_int : Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P) :
    ∃ I : ℝ≥0 → Ω → ℂ, IsComplexWienerIntegral ℱ P β T Φ I := by
  obtain ⟨I, hI, _, _, _⟩ := hβ.exists_isCylindricalHSWienerIntegral realFourierBasis T hΦ_prog
    (fun _ _ _ ↦ isHilbertSchmidt_toComplex _) hΦ_ae hΦ_int
  exact ⟨I, (isComplexWienerIntegral_iff_cylindrical hβ).2 hI⟩

theorem IsComplexWienerIntegral.congr_integrand (hI : IsComplexWienerIntegral ℱ P β T Φ₁ I)
    (hΦ : ∀ t ≤ T, ∀ ω, Φ₁ t ω = Φ₂ t ω) :
    IsComplexWienerIntegral ℱ P β T Φ₂ I :=
  ⟨hI.re.congr_integrand fun t ht ω ↦ by rw [hΦ t ht ω],
   hI.im.congr_integrand fun t ht ω ↦ by rw [hΦ t ht ω]⟩

theorem IsComplexWienerIntegral.add (hβ : IsNormalCylindricalBrownian ℱ β P)
    (h₁ : IsComplexWienerIntegral ℱ P β T Φ₁ I₁)
    (h₂ : IsComplexWienerIntegral ℱ P β T Φ₂ I₂) :
    IsComplexWienerIntegral ℱ P β T (fun t ω ↦ Φ₁ t ω + Φ₂ t ω) (fun t ω ↦ I₁ t ω + I₂ t ω) :=
  ⟨(h₁.re.wAdd hβ h₂.re).congr_integrand fun _ _ _ ↦ by simp,
   (h₁.im.wAdd hβ h₂.im).congr_integrand fun _ _ _ ↦ by simp⟩

theorem IsComplexWienerIntegral.sub (hβ : IsNormalCylindricalBrownian ℱ β P)
    (h₁ : IsComplexWienerIntegral ℱ P β T Φ₁ I₁)
    (h₂ : IsComplexWienerIntegral ℱ P β T Φ₂ I₂) :
    IsComplexWienerIntegral ℱ P β T (fun t ω ↦ Φ₁ t ω - Φ₂ t ω) (fun t ω ↦ I₁ t ω - I₂ t ω) :=
  ⟨(h₁.re.wSub hβ h₂.re).congr_integrand fun _ _ _ ↦ by simp,
   (h₁.im.wSub hβ h₂.im).congr_integrand fun _ _ _ ↦ by simp⟩

theorem IsComplexWienerIntegral.smul (hβ : IsNormalCylindricalBrownian ℱ β P)
    (c : ℂ) (h : IsComplexWienerIntegral ℱ P β T Φ I) :
    IsComplexWienerIntegral ℱ P β T (fun t ω ↦ c • Φ t ω) (fun t ω ↦ c * I t ω) := by
  rw [isComplexWienerIntegral_iff_cylindrical hβ]
  refine ((h.isCylindricalHSWienerIntegral hβ).comp_left hβ
    (ContinuousLinearMap.mul ℝ ℂ c)).congr_integrand fun _ _ _ ↦ ?_
  ext f; rfl

theorem IsComplexWienerIntegral.stopped (hβ : IsNormalCylindricalBrownian ℱ β P)
    (h : IsComplexWienerIntegral ℱ P β T Φ I) {τ : Ω → ℝ≥0}
    (hτ_le : ∀ ω, τ ω ≤ T) (hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t}) :
    IsComplexWienerIntegral ℱ P β T
      (fun s ω ↦ if s ≤ τ ω then Φ s ω else 0) (fun t ω ↦ I (min t (τ ω)) ω) :=
  (isComplexWienerIntegral_iff_cylindrical hβ).2
    ((h.isCylindricalHSWienerIntegral hβ).stopped hβ hτ_le hτ_stop)

theorem IsComplexWienerIntegral.ae_forall_eq_of_ae_eq (hβ : IsNormalCylindricalBrownian ℱ β P)
    (h₁ : IsComplexWienerIntegral ℱ P β T Φ₁ I₁)
    (h₂ : IsComplexWienerIntegral ℱ P β T Φ₂ I₂)
    (hΦ : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)),
      Φ₁ s.toNNReal ω = Φ₂ s.toNNReal ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, I₁ t ω = I₂ t ω := by
  have heq := (h₁.isCylindricalHSWienerIntegral hβ).ae_forall_eq_of_ae_eq hβ
    (h₂.isCylindricalHSWienerIntegral hβ) hΦ
  exact heq

end ComplexWienerAPI

end ComplexWienerAndCovar

end Papers.arxiv_2610_29935
