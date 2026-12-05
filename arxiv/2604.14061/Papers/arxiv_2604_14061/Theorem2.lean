module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, "Two-Sided Bounds for Entropic
   Optimal Transport via a Rate-Distortion Integral", arXiv:2604.14061 (v1),
   https://arxiv.org/abs/2604.14061. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.14061/README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2604_14061.DudleyUpper
public import Papers.arxiv_2604_14061.IncrementalPhi
public import Papers.arxiv_2604_14061.OptimalTransport
public import Papers.arxiv_2604_14061.RateDistortion
public import Papers.arxiv_2604_14061.Theorem1

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Papers.arxiv_2604_14061.QuadraticEnvelope
import Papers.arxiv_2604_14061.WassersteinApprox
import TauCeti.InformationTheory.KullbackLeibler.Convex

/-!
# Theorem 2: Regularized Rate-Distortion Bounds and Equivalence with Theorem 1

This module formalizes Theorem 2 (`\label{thm2}`, lines 318–327), its equivalence with
Theorem 1 (lines 329–331, proved in Section IV-B, lines 631–667), and the two-sided
`r_μ` / `i_μ` equivalence (Observation `\eqref{e21}`, line 286, eq. (313)) of Jingbo Liu,
*Two-Sided Bounds for Entropic Optimal Transport via a Rate-Distortion Integral*
(`arXiv:2604.14061v1`, `CC0 1.0`), under standard Lean axioms:

* **Two-sided information-constrained OT bounds** (`twoSided_infoConstrainedOT_param`,
  `twoSided_infoConstrainedOT`), and equivalence between `selfRateDistortion` ($i_\mu$) and
  `radiusRateDistortion` ($r_\mu(\sigma) = R_\mu(\sigma^2)$)
  (`setIntegral_Ioi_sqrt_min_radiusRateDistortion_bounds`,
  `twoSided_infoConstrainedOT_radiusRateDistortion`).
* **Quadratic envelope bridge & integrability**: `integrableOn_Ioi_sqrt_selfRateDistortion`,
  `iInf_min_selfRateDistortion_add_eq_min_incrementalPhi`,
  `setIntegral_Ioi_min_incrementalPhi_bounds`, `integrableOn_Ioi_incrementalPhi`, and
  `setIntegral_Ioi_incrementalPhi_bounds`.
* **Legendre duality & concavity of `infoConstrainedOT`**:
  `sSup_mul_integral_min_sub_eq_mul_setIntegral_Ioi`, `concaveOn_infoConstrainedOT`, and
  `exists_supergradient_of_concaveOn_monotoneOn`.
* **Theorem 2 (`\label{thm2}`)**: `infoRegularizedOT_ge_mul_integral_param`,
  `infoRegularizedOT_le_mul_integral_param`, `twoSided_infoRegularizedOT_param`,
  `infoRegularizedOT_ge_mul_integral` (with constant `delta2LowerConst / 4`),
  `infoRegularizedOT_le_mul_integral` (with constant `12`), and
  `twoSided_infoRegularizedOT`.
* **Equivalence Theorem 1 ↔ Theorem 2**: `infoRegularizedOT_ge_mul_integral_of_constrained`,
  `infoRegularizedOT_le_mul_integral_of_constrained`,
  `infoConstrainedOT_ge_mul_integral_of_regularized`,
  `infoConstrainedOT_le_mul_integral_of_regularized`, and `theorem1_iff_theorem2`.

## Source correspondence

* `ISIT2026.tex`:
  - Eq. (286) & eqs. (311–316): `twoSided_infoConstrainedOT_param`,
    `twoSided_infoConstrainedOT`, `setIntegral_Ioi_sqrt_min_radiusRateDistortion_bounds`,
    `twoSided_infoConstrainedOT_radiusRateDistortion`.
  - Theorem 2 (`\label{thm2}`, lines 318–327) and proof (Section IV-B, lines 631–667):
    `infoRegularizedOT_ge_mul_integral_param`, `infoRegularizedOT_le_mul_integral_param`,
    `twoSided_infoRegularizedOT_param`, `infoRegularizedOT_ge_mul_integral`,
    `infoRegularizedOT_le_mul_integral`, `twoSided_infoRegularizedOT`.
  - Lines 329–331: `theorem1_iff_theorem2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

universe u

namespace Papers.arxiv_2604_14061

/-! ### 1. Two-Sided Information-Constrained OT Bounds and Radius Rate-Distortion Equivalence -/

section TwoSidedInfoConstrainedOT

/-- **Parametric two-sided bound for information-constrained OT** (eqs. `\eqref{e16}`,
`\eqref{e15}`, and (313)). -/
theorem twoSided_infoConstrainedOT_param
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {R : ℝ} (hR : 0 ≤ R) {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hdelta : ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (A : Finset F),
      c * majorizingDelta2 A ≤ ProbabilityTheory.gaussianWidthFinset A)
    (hDudley : ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (A : Finset F) {D : ℝ},
      0 ≤ D → (∀ s ∈ A, ∀ t ∈ A, dist s t ≤ D) →
      ProbabilityTheory.gaussianWidthFinset A ≤
        K * ProbabilityTheory.dudleyEntropyIntegral D (A : Set F)) :
    c * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) ≤
        infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ∧
      infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
        2 * K * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) :=
  ⟨infoConstrainedOT_ge_mul_integral_param hμ hR hc hdelta,
    infoConstrainedOT_le_mul_integral_param hμ hR hK hDudley⟩

/-- **Unconditional two-sided bound for information-constrained OT** (constants
`delta2LowerConst` and `24`). -/
theorem twoSided_infoConstrainedOT
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {R : ℝ} (hR : 0 ≤ R) :
    delta2LowerConst * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) ≤
        infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ∧
      infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
        24 * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) :=
  ⟨infoConstrainedOT_ge_mul_integral hμ hR, infoConstrainedOT_le_mul_integral hμ hR⟩

/-- Finiteness of `ennrealRadiusRateDistortion μ σ` on `(0, ∞)` under finite second moment. -/
theorem ennrealRadiusRateDistortion_ne_top_of_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {σ : ℝ} (hσ : 0 < σ) :
    ennrealRadiusRateDistortion μ σ ≠ ⊤ :=
  ne_top_of_le_ne_top (ennrealSelfRateDistortion_ne_top_of_pos hμ hσ)
    (ennrealRadiusRateDistortion_le_ennrealSelfRateDistortion μ σ)

/-- Antitonicity of `radiusRateDistortion μ` on `(0, ∞)` under finite second moment. -/
theorem radiusRateDistortion_antitoneOn_Ioi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) :
    AntitoneOn (radiusRateDistortion μ) (Set.Ioi (0 : ℝ)) := by
  intro σ₁ hσ₁ σ₂ _ hσ
  have hsq : σ₁ ^ 2 ≤ σ₂ ^ 2 := pow_le_pow_left₀ (le_of_lt hσ₁) hσ 2
  have henn : ennrealRadiusRateDistortion μ σ₂ ≤ ennrealRadiusRateDistortion μ σ₁ := by
    rw [ennrealRadiusRateDistortion_def, ennrealRadiusRateDistortion_def,
      ennrealRateDistortion_def, ennrealRateDistortion_def]
    exact biInf_mono (distCouplings_mono hsq)
  rw [radiusRateDistortion_eq_toReal, radiusRateDistortion_eq_toReal]
  exact ENNReal.toReal_mono (ennrealRadiusRateDistortion_ne_top_of_pos hμ hσ₁) henn

/-- Integrability of `σ ↦ √(min R (radiusRateDistortion μ σ))` on `(0, ∞)`. -/
theorem integrableOn_sqrt_min_radiusRateDistortion
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    (R : ℝ) :
    IntegrableOn (fun σ : ℝ ↦ Real.sqrt (min R (radiusRateDistortion μ σ))) (Set.Ioi 0) := by
  have hanti : AntitoneOn (fun σ : ℝ ↦ Real.sqrt (min R (radiusRateDistortion μ σ))) (Set.Ioi 0) :=
    fun _ h₁ _ h₂ h₁₂ ↦ Real.sqrt_le_sqrt
      (min_le_min_left R (radiusRateDistortion_antitoneOn_Ioi hμ h₁ h₂ h₁₂))
  have hae : AEStronglyMeasurable (fun σ : ℝ ↦ Real.sqrt (min R (radiusRateDistortion μ σ)))
      (volume.restrict (Set.Ioi 0)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hanti).aestronglyMeasurable
  refine (integrableOn_sqrt_min_selfRateDistortion hμ R).mono' hae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ (hσ : 0 < σ)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (min_le_min_left R (radiusRateDistortion_le_selfRateDistortion μ σ
    (ennrealSelfRateDistortion_ne_top_of_pos hμ hσ)))

/-- Two-sided integral equivalence between `selfRateDistortion` ($i_\mu$) and
`radiusRateDistortion` ($r_\mu(\sigma) = R_\mu(\sigma^2)$) (line 286 via `\eqref{e21}`). -/
theorem setIntegral_Ioi_sqrt_min_radiusRateDistortion_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    (R : ℝ) :
    (1 / 2 : ℝ) * (∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ))) ≤
        ∫ σ in Set.Ioi 0, Real.sqrt (min R (radiusRateDistortion μ σ)) ∧
      ∫ σ in Set.Ioi 0, Real.sqrt (min R (radiusRateDistortion μ σ)) ≤
        ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) := by
  have hint_self := integrableOn_sqrt_min_selfRateDistortion hμ R
  have hint_rad := integrableOn_sqrt_min_radiusRateDistortion hμ R
  have hup : ∫ σ in Set.Ioi 0, Real.sqrt (min R (radiusRateDistortion μ σ)) ≤
      ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) :=
    setIntegral_mono_on hint_rad hint_self measurableSet_Ioi fun σ (hσ : 0 < σ) ↦
      Real.sqrt_le_sqrt (min_le_min_left R (radiusRateDistortion_le_selfRateDistortion μ σ
        (ennrealSelfRateDistortion_ne_top_of_pos hμ hσ)))
  have hcomp : ∫ σ in Set.Ioi (0 : ℝ), Real.sqrt (min R (selfRateDistortion μ (2 * σ))) =
      (1 / 2 : ℝ) * ∫ τ in Set.Ioi (0 : ℝ), Real.sqrt (min R (selfRateDistortion μ τ)) := by
    have hc := integral_comp_mul_left_Ioi'
      (fun τ : ℝ ↦ Real.sqrt (min R (selfRateDistortion μ τ))) 0 zero_lt_two
    rw [mul_zero, smul_eq_mul] at hc
    linarith
  have hint_two : IntegrableOn
      (fun σ : ℝ ↦ Real.sqrt (min R (selfRateDistortion μ (2 * σ)))) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun τ : ℝ ↦ Real.sqrt (min R (selfRateDistortion μ τ))) 0 zero_lt_two).mpr
      (by simpa using hint_self)
  have hlo : ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ (2 * σ))) ≤
      ∫ σ in Set.Ioi 0, Real.sqrt (min R (radiusRateDistortion μ σ)) := by
    refine setIntegral_mono_on hint_two hint_rad measurableSet_Ioi fun σ (hσ : 0 < σ) ↦ ?_
    have hle := selfRateDistortion_le_radiusRateDistortion_half
      (continuous_fst.dist continuous_snd).measurable μ (2 * σ)
      (by simpa using ennrealRadiusRateDistortion_ne_top_of_pos hμ hσ)
    rw [show (2 * σ) / 2 = σ by ring] at hle
    exact Real.sqrt_le_sqrt (min_le_min_left R hle)
  exact ⟨hcomp ▸ hlo, hup⟩

/-- **Two-sided information-constrained OT bound stated in terms of `radiusRateDistortion`**
($r_\mu(\sigma) = R_\mu(\sigma^2)$, line 286). -/
theorem twoSided_infoConstrainedOT_radiusRateDistortion
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {R : ℝ} (hR : 0 ≤ R) :
    delta2LowerConst * ∫ σ in Set.Ioi 0, Real.sqrt (min R (radiusRateDistortion μ σ)) ≤
        infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ∧
      infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
        48 * ∫ σ in Set.Ioi 0, Real.sqrt (min R (radiusRateDistortion μ σ)) := by
  have h2 := twoSided_infoConstrainedOT hμ hR
  have heq := setIntegral_Ioi_sqrt_min_radiusRateDistortion_bounds hμ R
  exact ⟨(mul_le_mul_of_nonneg_left heq.2 delta2LowerConst_pos.le).trans h2.1,
    h2.2.trans (by linarith)⟩

end TwoSidedInfoConstrainedOT

/-! ### 2. Quadratic Envelope Equivalence and Integrability of `incrementalPhi` -/

section QuadraticEnvelopeBridge

/-- **Integrability of the untruncated rate-distortion integrand** `σ ↦ √(i_μ σ)` on `(0, ∞)`. -/
theorem integrableOn_Ioi_sqrt_selfRateDistortion
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) :
    IntegrableOn (fun σ : ℝ ↦ Real.sqrt (selfRateDistortion μ σ)) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun σ ↦ Real.sqrt (selfRateDistortion μ σ)
  have hf_anti : AntitoneOn f (Set.Ioi 0) := fun _ h₁ _ h₂ h₁₂ ↦
    Real.sqrt_le_sqrt (selfRateDistortion_antitoneOn_Ioi hμ h₁ h₂ h₁₂)
  have hf_ae : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hf_anti).aestronglyMeasurable
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n σ ↦
    ENNReal.ofReal (Real.sqrt (min (n : ℝ) (selfRateDistortion μ σ)))
  have hfn_ae : ∀ n : ℕ, AEMeasurable (fn n) (volume.restrict (Set.Ioi 0)) := fun n ↦
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi fun _ h₁ _ h₂ h₁₂ ↦
        Real.sqrt_le_sqrt (min_le_min_left _ (selfRateDistortion_antitoneOn_Ioi hμ h₁ h₂ h₁₂)))
  have hfn_mono : ∀ᵐ σ ∂(volume.restrict (Set.Ioi 0)), Monotone (fun n : ℕ ↦ fn n σ) :=
    ae_of_all _ fun σ m n hmn ↦ ENNReal.ofReal_le_ofReal
      (Real.sqrt_le_sqrt (min_le_min_right _ (Nat.cast_le.mpr hmn)))
  have hsup : ∀ σ : ℝ, (⨆ n : ℕ, fn n σ) = ENNReal.ofReal (f σ) := fun σ ↦ by
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (Real.sqrt_le_sqrt (min_le_right _ _))) ?_
    let n₀ : ℕ := Nat.ceil (selfRateDistortion μ σ)
    have hmin : min (n₀ : ℝ) (selfRateDistortion μ σ) = selfRateDistortion μ σ :=
      min_eq_right (Nat.le_ceil _)
    calc ENNReal.ofReal (f σ) = fn n₀ σ := by dsimp only [fn, f]; rw [hmin]
      _ ≤ ⨆ n : ℕ, fn n σ := le_iSup (fun n ↦ fn n σ) n₀
  let M : ℝ := ((∫ y : E, ‖y‖ ^ 2 ∂ProbabilityTheory.stdGaussian E) +
    (∫ z : E, ‖z‖ ^ 2 ∂μ)) / 2
  have hM_nn : 0 ≤ M :=
    div_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)) zero_le_two
  have hfn_lint : ∀ n : ℕ, ∫⁻ σ in Set.Ioi 0, fn n σ ≤
      ENNReal.ofReal (M / delta2LowerConst) := fun n ↦ by
    have h_low := infoConstrainedOT_ge_mul_integral hμ (R := (n : ℝ)) (Nat.cast_nonneg n)
    have h_up := infoConstrainedOT_le_half_add_integral_norm_sq (n : ℝ)
      (integrable_norm_sq_stdGaussian (E := E)) hμ
    have h_int_le : ∫ σ in Set.Ioi 0, Real.sqrt (min (n : ℝ) (selfRateDistortion μ σ)) ≤
        M / delta2LowerConst :=
      (le_div_iff₀' delta2LowerConst_pos).mpr (h_low.trans h_up)
    have h_eq := ofReal_integral_eq_lintegral_ofReal
      (integrableOn_sqrt_min_selfRateDistortion hμ (n : ℝ))
      (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
    exact h_eq ▸ ENNReal.ofReal_le_ofReal h_int_le
  refine ⟨hf_ae, ?_⟩
  rw [HasFiniteIntegral]
  dsimp only [f] at hsup
  simp_rw [fun σ ↦ Real.eNorm_eq_ofReal (Real.sqrt_nonneg (selfRateDistortion μ σ)), ← hsup]
  rw [MeasureTheory.lintegral_iSup' hfn_ae hfn_mono]
  exact (iSup_le hfn_lint).trans_lt ENNReal.ofReal_lt_top

/-- **Pointwise quadratic envelope identity** (`ISIT2026.tex:634`): for `R ≥ 0` and `α : ℝ`,
`⨅ σ : Set.Ioi 0, (min R (i_μ σ) + σ^2 / α^2) = min R (φ(μ, α))`. -/
theorem iInf_min_selfRateDistortion_add_eq_min_incrementalPhi
    {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]
    (μ : Measure T) {R : ℝ} (hR : 0 ≤ R) (α : ℝ) :
    (⨅ σ : Set.Ioi (0 : ℝ), (min R (selfRateDistortion μ (σ : ℝ)) + (σ : ℝ) ^ 2 / α ^ 2)) =
      min R (incrementalPhi μ α) := by
  have hb : BddBelow (Set.range fun σ : Set.Ioi (0 : ℝ) ↦
      min R (selfRateDistortion μ (σ : ℝ)) + (σ : ℝ) ^ 2 / α ^ 2) :=
    ⟨0, by
      rintro _ ⟨σ, rfl⟩
      exact add_nonneg (le_min hR (selfRateDistortion_nonneg μ σ.1))
        (div_nonneg (sq_nonneg _) (sq_nonneg _))⟩
  refine le_antisymm ?_ (le_ciInf fun σ ↦ ?_)
  · refine le_min ?_ ?_
    · by_cases hα : α = 0
      · subst hα
        refine (ciInf_le hb ⟨1, zero_lt_one⟩).trans ?_
        simp only [zero_pow two_ne_zero, div_zero, add_zero]
        exact min_le_left _ _
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
        let σ : ℝ := Real.sqrt (ε * α ^ 2)
        have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hε hα2)
        refine (ciInf_le hb ⟨σ, hσ_pos⟩).trans ?_
        have hdiv : σ ^ 2 / α ^ 2 = ε := by
          dsimp only [σ]; rw [Real.sq_sqrt (by positivity), mul_div_cancel_right₀ _ hα2.ne']
        rw [hdiv]; exact add_le_add (min_le_left _ _) le_rfl
    · rw [incrementalPhi_def]
      refine le_ciInf fun σ ↦ (ciInf_le hb σ).trans ?_
      exact add_le_add (min_le_right _ _) le_rfl
  · rcases le_or_gt R (selfRateDistortion μ σ.1) with hle | hlt
    · rw [min_eq_left hle]
      exact (min_le_left _ _).trans
        (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    · rw [min_eq_right hlt.le]
      exact (min_le_right _ _).trans (incrementalPhi_le_of_pos μ α σ.2)

private lemma sInf_min_selfRateDistortion_add_eq_min_incrementalPhi
    {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]
    (μ : Measure T) {R : ℝ} (hR : 0 ≤ R) (α : ℝ) :
    sInf ((fun σ : ℝ ↦
        α⁻¹ ^ 2 * σ ^ 2 + Real.sqrt (min R (selfRateDistortion μ σ)) ^ 2) '' Set.Ioi 0) =
      min R (incrementalPhi μ α) := by
  have heq : (fun σ : ℝ ↦
      α⁻¹ ^ 2 * σ ^ 2 + Real.sqrt (min R (selfRateDistortion μ σ)) ^ 2) =
      fun σ : ℝ ↦ min R (selfRateDistortion μ σ) + σ ^ 2 / α ^ 2 := funext fun σ ↦ by
    rw [Real.sq_sqrt (le_min hR (selfRateDistortion_nonneg μ σ)), div_eq_mul_inv, inv_pow]; ring
  rw [heq, ← iInf_min_selfRateDistortion_add_eq_min_incrementalPhi μ hR α]
  have hb : BddBelow (Set.range fun σ : Set.Ioi (0 : ℝ) ↦
      min R (selfRateDistortion μ (σ : ℝ)) + (σ : ℝ) ^ 2 / α ^ 2) :=
    ⟨0, by
      rintro _ ⟨σ, rfl⟩
      exact add_nonneg (le_min hR (selfRateDistortion_nonneg μ σ.1))
        (div_nonneg (sq_nonneg _) (sq_nonneg _))⟩
  have hmem : ∀ s ∈ (fun σ : ℝ ↦ min R (selfRateDistortion μ σ) + σ ^ 2 / α ^ 2) '' Set.Ioi 0,
      0 ≤ s := by
    rintro _ ⟨σ, _, rfl⟩
    exact add_nonneg (le_min hR (selfRateDistortion_nonneg μ _))
      (div_nonneg (sq_nonneg _) (sq_nonneg _))
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun σ ↦ csInf_le ⟨0, hmem⟩ ⟨σ.1, σ.2, rfl⟩
  · refine le_csInf (Set.Nonempty.image _ Set.nonempty_Ioi) ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact ciInf_le hb ⟨σ, hσ⟩

private lemma sInf_selfRateDistortion_add_eq_incrementalPhi
    {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T] (μ : Measure T) (α : ℝ) :
    sInf ((fun σ : ℝ ↦
        α⁻¹ ^ 2 * σ ^ 2 + Real.sqrt (selfRateDistortion μ σ) ^ 2) '' Set.Ioi 0) =
      incrementalPhi μ α := by
  have heq : (fun σ : ℝ ↦ α⁻¹ ^ 2 * σ ^ 2 + Real.sqrt (selfRateDistortion μ σ) ^ 2) =
      fun σ : ℝ ↦ selfRateDistortion μ σ + σ ^ 2 / α ^ 2 := funext fun σ ↦ by
    rw [Real.sq_sqrt (selfRateDistortion_nonneg μ σ), div_eq_mul_inv, inv_pow]; ring
  rw [heq, incrementalPhi_def]
  have hb : BddBelow (Set.range fun σ : Set.Ioi (0 : ℝ) ↦
      selfRateDistortion μ (σ : ℝ) + (σ : ℝ) ^ 2 / α ^ 2) :=
    ⟨0, by
      rintro _ ⟨σ, rfl⟩
      exact add_nonneg (selfRateDistortion_nonneg μ σ.1)
        (div_nonneg (sq_nonneg _) (sq_nonneg _))⟩
  refine le_antisymm (le_ciInf fun σ ↦ csInf_le ⟨0, by
    rintro _ ⟨τ, _, rfl⟩
    exact add_nonneg (selfRateDistortion_nonneg μ τ) (div_nonneg (sq_nonneg _) (sq_nonneg _))⟩
    ⟨σ.1, σ.2, rfl⟩) (le_csInf (Set.Nonempty.image _ Set.nonempty_Ioi) ?_)
  rintro _ ⟨σ, hσ, rfl⟩
  exact ciInf_le hb ⟨σ, hσ⟩

/-- **Integrability of `incrementalPhi μ` on `(0, ∞)`** for any finite-second-moment `μ`. -/
theorem integrableOn_Ioi_incrementalPhi
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) :
    IntegrableOn (incrementalPhi μ) (Set.Ioi 0) := by
  have hae : AEStronglyMeasurable (incrementalPhi μ) (volume.restrict (Set.Ioi 0)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi
      (incrementalPhi_antitoneOn μ)).aestronglyMeasurable
  let y : ℝ → ℝ := fun σ ↦ Real.sqrt (selfRateDistortion μ σ)
  have hy_anti : AntitoneOn y (Set.Ioi 0) := fun _ h₁ _ h₂ h₁₂ ↦
    Real.sqrt_le_sqrt (selfRateDistortion_antitoneOn_Ioi hμ h₁ h₂ h₁₂)
  have hy_nn : ∀ σ > 0, 0 ≤ y σ := fun _ _ ↦ Real.sqrt_nonneg _
  have hbounds := lintegral_iInf_inv_sq_mul_sq_add_sq_bounds hy_anti hy_nn
  have hpt : ∀ α : ℝ, ENNReal.ofReal (incrementalPhi μ α) =
      ⨅ σ ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (α⁻¹ ^ 2 * σ ^ 2 + y σ ^ 2) := fun α ↦ by
    have hb : BddBelow ((fun σ : ℝ ↦ α⁻¹ ^ 2 * σ ^ 2 + y σ ^ 2) '' Set.Ioi 0) :=
      ⟨0, by rintro _ ⟨σ, _, rfl⟩; positivity⟩
    rw [← sInf_selfRateDistortion_add_eq_incrementalPhi μ α]
    refine le_antisymm (le_iInf₂ fun σ hσ ↦ ENNReal.ofReal_le_ofReal (csInf_le hb ⟨σ, hσ, rfl⟩)) ?_
    have hle : (⨅ σ ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (α⁻¹ ^ 2 * σ ^ 2 + y σ ^ 2)) ≤
        ENNReal.ofReal (α⁻¹ ^ 2 * 1 ^ 2 + y 1 ^ 2) := iInf₂_le 1 zero_lt_one
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)]
    refine ENNReal.ofReal_le_ofReal (le_csInf (Set.Nonempty.image _ Set.nonempty_Ioi) ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    have h1 : (⨅ τ ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (α⁻¹ ^ 2 * τ ^ 2 + y τ ^ 2)).toReal ≤
        (ENNReal.ofReal (α⁻¹ ^ 2 * σ ^ 2 + y σ ^ 2)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (iInf₂_le σ hσ)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hlint_eq : ∫⁻ α in Set.Ioi (0 : ℝ), ENNReal.ofReal (incrementalPhi μ α) =
      ∫⁻ α in Set.Ioi (0 : ℝ),
        ⨅ σ ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (α⁻¹ ^ 2 * σ ^ 2 + y σ ^ 2) :=
    setLIntegral_congr_fun measurableSet_Ioi fun α _ ↦ hpt α
  have hy_fin : ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (y σ) < ⊤ := by
    have hf := (integrableOn_Ioi_sqrt_selfRateDistortion hμ).hasFiniteIntegral
    rw [HasFiniteIntegral] at hf
    simpa only [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)] using hf
  refine ⟨hae, ?_⟩
  rw [HasFiniteIntegral]
  simp_rw [fun α ↦ Real.eNorm_eq_ofReal (incrementalPhi_nonneg μ α), hlint_eq]
  exact hbounds.2.trans_lt (ENNReal.mul_lt_top (by simp) hy_fin)

/-- Integrability of `α ↦ min R (incrementalPhi μ α)` on `(0, ∞)` when `R ≥ 0`. -/
theorem integrableOn_Ioi_min_incrementalPhi
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun α : ℝ ↦ min R (incrementalPhi μ α)) (Set.Ioi 0) := by
  have hae : AEStronglyMeasurable (fun α : ℝ ↦ min R (incrementalPhi μ α))
      (volume.restrict (Set.Ioi 0)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi fun _ h₁ _ h₂ h₁₂ ↦
      min_le_min_left R (incrementalPhi_antitoneOn μ h₁ h₂ h₁₂)).aestronglyMeasurable
  refine (integrableOn_Ioi_incrementalPhi hμ).mono' hae (ae_of_all _ fun α ↦ ?_)
  rw [Real.norm_of_nonneg (le_min hR (incrementalPhi_nonneg μ α))]
  exact min_le_right _ _

/-- **Two-sided quadratic envelope bounds for truncated rate-distortion integrals** (Lemma 4
applied to `y(σ) = √(R ∧ i_μ σ)`, `ISIT2026.tex:634–645, 662`). -/
theorem setIntegral_Ioi_min_incrementalPhi_bounds
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) {R : ℝ} (hR : 0 ≤ R) :
    2 * (∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ))) ≤
        ∫ α in Set.Ioi 0, min R (incrementalPhi μ α) ∧
      ∫ α in Set.Ioi 0, min R (incrementalPhi μ α) ≤
        4 * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) := by
  let y : ℝ → ℝ := fun σ ↦ Real.sqrt (min R (selfRateDistortion μ σ))
  have hy_anti : AntitoneOn y (Set.Ioi 0) := fun _ h₁ _ h₂ h₁₂ ↦
    Real.sqrt_le_sqrt (min_le_min_left R (selfRateDistortion_antitoneOn_Ioi hμ h₁ h₂ h₁₂))
  have hb := integral_sInf_inv_sq_mul_sq_add_sq_bounds hy_anti
    (fun _ _ ↦ Real.sqrt_nonneg _) (integrableOn_sqrt_min_selfRateDistortion hμ R)
  have heq : (fun α : ℝ ↦ sInf ((fun σ : ℝ ↦ α⁻¹ ^ 2 * σ ^ 2 + y σ ^ 2) '' Set.Ioi 0)) =
      fun α : ℝ ↦ min R (incrementalPhi μ α) :=
    funext fun α ↦ sInf_min_selfRateDistortion_add_eq_min_incrementalPhi μ hR α
  rwa [heq] at hb

/-- **Two-sided quadratic envelope bounds for untruncated `incrementalPhi` integrals**. -/
theorem setIntegral_Ioi_incrementalPhi_bounds
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) :
    2 * (∫ σ in Set.Ioi 0, Real.sqrt (selfRateDistortion μ σ)) ≤
        ∫ α in Set.Ioi 0, incrementalPhi μ α ∧
      ∫ α in Set.Ioi 0, incrementalPhi μ α ≤
        4 * ∫ σ in Set.Ioi 0, Real.sqrt (selfRateDistortion μ σ) := by
  let y : ℝ → ℝ := fun σ ↦ Real.sqrt (selfRateDistortion μ σ)
  have hy_anti : AntitoneOn y (Set.Ioi 0) := fun _ h₁ _ h₂ h₁₂ ↦
    Real.sqrt_le_sqrt (selfRateDistortion_antitoneOn_Ioi hμ h₁ h₂ h₁₂)
  have hb := integral_sInf_inv_sq_mul_sq_add_sq_bounds hy_anti
    (fun _ _ ↦ Real.sqrt_nonneg _) (integrableOn_Ioi_sqrt_selfRateDistortion hμ)
  have heq : (fun α : ℝ ↦ sInf ((fun σ : ℝ ↦ α⁻¹ ^ 2 * σ ^ 2 + y σ ^ 2) '' Set.Ioi 0)) =
      incrementalPhi μ :=
    funext fun α ↦ sInf_selfRateDistortion_add_eq_incrementalPhi μ α
  rwa [heq] at hb

end QuadraticEnvelopeBridge

/-! ### 3. Legendre Transform of Truncated Monotone Integrals and Concavity of `w` -/

section LegendreAndConcavity

/-- **Exact Legendre transform for antitone nonnegative integrable functions** (`ISIT2026.tex`,
eq. `\eqref{e29}` without needing a pointwise inverse `φ⁻¹`): for any `φ` antitone, nonnegative, and
integrable on `(0, ∞)`, `a > 0`, and `β ≥ 0`,
`sSup ((fun R ↦ a * ∫ α in Set.Ioi 0, min R (φ α) - β * R) '' Set.Ioi 0) =
  a * ∫ α in Set.Ioi (β / a), φ α`. -/
theorem sSup_mul_integral_min_sub_eq_mul_setIntegral_Ioi
    {φ : ℝ → ℝ} (hφ_anti : AntitoneOn φ (Set.Ioi 0))
    (hφ_nonneg : ∀ α > 0, 0 ≤ φ α) (hφ_int : IntegrableOn φ (Set.Ioi 0))
    {a β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) :
    sSup ((fun R : ℝ ↦ a * (∫ α in Set.Ioi 0, min R (φ α)) - β * R) '' Set.Ioi 0) =
      a * ∫ α in Set.Ioi (β / a), φ α := by
  have hmin_int : ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun α ↦ min R (φ α)) (Set.Ioi 0) := fun R hR ↦ by
    have hae : AEStronglyMeasurable (fun α ↦ min R (φ α)) (volume.restrict (Set.Ioi 0)) :=
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi fun _ h₁ _ h₂ h₁₂ ↦
        min_le_min_left R (hφ_anti h₁ h₂ h₁₂)).aestronglyMeasurable
    refine hφ_int.mono' hae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α (hα : 0 < α)
    rw [Real.norm_of_nonneg (le_min hR (hφ_nonneg α hα))]
    exact min_le_right _ _
  have hup_pt : ∀ R : ℝ, 0 ≤ R →
      a * (∫ α in Set.Ioi 0, min R (φ α)) - β * R ≤ a * ∫ α in Set.Ioi (β / a), φ α := by
    intro R hR
    let t : ℝ := β / a
    have ht_nn : 0 ≤ t := div_nonneg hβ ha.le
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t :=
      (Set.Ioc_union_Ioi_eq_Ioi ht_nn).symm
    have h1 := (hmin_int R hR).mono_set (@Set.Ioc_subset_Ioi_self ℝ _ t 0)
    have h2 := (hmin_int R hR).mono_set (Set.Ioi_subset_Ioi ht_nn)
    have hunion : ∫ α in Set.Ioi 0, min R (φ α) =
        (∫ α in Set.Ioc 0 t, min R (φ α)) + ∫ α in Set.Ioi t, min R (φ α) := by
      rw [hsplit]
      exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2
    have h_head : ∫ α in Set.Ioc 0 t, min R (φ α) ≤ R * t :=
      (setIntegral_mono_on h1 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun _ _ ↦ min_le_left _ _).trans_eq
        (by rw [setIntegral_const, Real.volume_real_Ioc_of_le ht_nn, sub_zero, smul_eq_mul,
          mul_comm])
    have h_tail : ∫ α in Set.Ioi t, min R (φ α) ≤ ∫ α in Set.Ioi t, φ α :=
      setIntegral_mono_on h2 (hφ_int.mono_set (Set.Ioi_subset_Ioi ht_nn)) measurableSet_Ioi
        fun _ _ ↦ min_le_right _ _
    have h_mul : a * (R * t) = β * R := by
      dsimp only [t]; rw [← mul_assoc, mul_comm a R, mul_assoc, mul_div_cancel₀ _ ha.ne', mul_comm]
    have hadd := mul_le_mul_of_nonneg_left (add_le_add h_head h_tail) ha.le
    rw [← hunion, mul_add, h_mul] at hadd
    linarith
  refine le_antisymm (csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi) ?_) ?_
  · rintro _ ⟨R, (hR : 0 < R), rfl⟩
    exact hup_pt R hR.le
  · have hbdd : BddAbove
        ((fun R : ℝ ↦ a * (∫ α in Set.Ioi 0, min R (φ α)) - β * R) '' Set.Ioi 0) :=
      ⟨a * ∫ α in Set.Ioi (β / a), φ α, by rintro _ ⟨R, (hR : 0 < R), rfl⟩; exact hup_pt R hR.le⟩
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · rw [zero_div]
      have htend : Tendsto (fun n : ℕ ↦ a * (∫ α in Set.Ioi 0, min ((n : ℝ) + 1) (φ α)) -
          0 * ((n : ℝ) + 1)) atTop (nhds (a * ∫ α in Set.Ioi 0, φ α)) := by
        simp_rw [zero_mul, sub_zero]
        refine Tendsto.const_mul a (tendsto_integral_of_dominated_convergence
          (F := fun n : ℕ ↦ fun α : ℝ ↦ min ((n : ℝ) + 1) (φ α))
          (μ := volume.restrict (Set.Ioi 0)) (f := φ) (bound := fun α ↦ ‖φ α‖) ?_
          hφ_int.norm ?_ ?_)
        · intro n
          exact (hmin_int ((n : ℝ) + 1) (by positivity)).aestronglyMeasurable
        · intro n
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with α (hα : 0 < α)
          rw [Real.norm_of_nonneg (le_min (by positivity) (hφ_nonneg α hα)),
            Real.norm_of_nonneg (hφ_nonneg α hα)]
          exact min_le_right _ _
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with α _
          refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (φ α)) fun n hn ↦ ?_
          have hle : φ α ≤ (n : ℝ) + 1 :=
            (Nat.le_ceil _).trans ((Nat.cast_le.mpr hn).trans (by linarith))
          exact min_eq_right hle
      exact le_of_tendsto htend (Eventually.of_forall fun n ↦
        le_csSup hbdd ⟨(n : ℝ) + 1, Set.mem_Ioi.mpr (by positivity), rfl⟩)
    · let t : ℝ := β / a
      have ht_pos : 0 < t := div_pos hβ_pos ha
      rcases le_or_gt (φ t) 0 with hφt0 | hφt_pos
      · have hzero : ∫ α in Set.Ioi t, φ α = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun α (hα : t < α) ↦ ?_
          have h1 := hφ_nonneg α (ht_pos.trans hα)
          have h2 := hφ_anti ht_pos (ht_pos.trans hα) hα.le
          linarith
        rw [show β / a = t from rfl, hzero, mul_zero]
        have htend : Tendsto (fun n : ℕ ↦ -β * ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
          have h : Tendsto (fun n : ℕ ↦ -β * ((n : ℝ) + 1)⁻¹) atTop (nhds (-β * 0)) :=
            tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
          simpa using h
        refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
        let R : ℝ := ((n : ℝ) + 1)⁻¹
        have hR : 0 < R := by positivity
        have h_int_nn : 0 ≤ ∫ α in Set.Ioi 0, min R (φ α) :=
          setIntegral_nonneg measurableSet_Ioi fun α (hα : 0 < α) ↦
            le_min hR.le (hφ_nonneg α hα)
        have hle := le_csSup hbdd ⟨R, hR, rfl⟩
        nlinarith [mul_nonneg ha.le h_int_nn]
      · let R : ℝ := φ t
        have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t :=
          (Set.Ioc_union_Ioi_eq_Ioi ht_pos.le).symm
        have h1 := (hmin_int R hφt_pos.le).mono_set (@Set.Ioc_subset_Ioi_self ℝ _ t 0)
        have h2 := (hmin_int R hφt_pos.le).mono_set (Set.Ioi_subset_Ioi ht_pos.le)
        have hunion : ∫ α in Set.Ioi 0, min R (φ α) =
            (∫ α in Set.Ioc 0 t, min R (φ α)) + ∫ α in Set.Ioi t, min R (φ α) := by
          rw [hsplit]
          exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2
        have h_head : ∫ α in Set.Ioc 0 t, min R (φ α) = R * t := by
          have hcongr : Set.EqOn (fun α ↦ min R (φ α)) (fun _ ↦ R) (Set.Ioc 0 t) :=
            fun α hα ↦ min_eq_left (hφ_anti hα.1 ht_pos hα.2)
          rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const,
            Real.volume_real_Ioc_of_le ht_pos.le, sub_zero, smul_eq_mul, mul_comm]
        have h_tail : ∫ α in Set.Ioi t, min R (φ α) = ∫ α in Set.Ioi t, φ α := by
          refine setIntegral_congr_fun measurableSet_Ioi fun α (hα : t < α) ↦ ?_
          exact min_eq_right (hφ_anti ht_pos (ht_pos.trans hα) hα.le)
        have h_eq : a * (∫ α in Set.Ioi 0, min R (φ α)) - β * R =
            a * ∫ α in Set.Ioi t, φ α := by
          rw [hunion, h_head, h_tail, mul_add]
          have h_at : a * (R * t) = β * R := by
            dsimp only [t]; rw [← mul_assoc, mul_comm a R, mul_assoc, mul_div_cancel₀ _ ha.ne',
              mul_comm]
          linarith
        exact h_eq ▸ le_csSup hbdd ⟨R, hφt_pos, rfl⟩

private lemma mul_le_sub_iff_le_sub_of_pos {a x y z : ℝ} (ha : 0 < a) :
    (x ≤ (z - y) / a) ↔ (a * x ≤ z - y) :=
  le_div_iff₀' ha

/-- **Concavity of `infoConstrainedOT γ μ` in `R ∈ [0, ∞)`**, proved directly via convex
combination of couplings and `TauCeti.klDiv_smul_add_smul_le`. -/
theorem concaveOn_infoConstrainedOT
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {γ μ : Measure E} [IsProbabilityMeasure γ] [IsProbabilityMeasure μ]
    (hγ : Integrable (fun y : E ↦ ‖y‖ ^ 2) γ) (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (infoConstrainedOT γ μ) := by
  refine ⟨convex_Ici 0, fun R₁ (hR₁ : 0 ≤ R₁) R₂ (hR₂ : 0 ≤ R₂) a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  let a_nn : ℝ≥0 := ⟨a, ha⟩
  let b_nn : ℝ≥0 := ⟨b, hb⟩
  have hab_nn : a_nn + b_nn = 1 := Subtype.ext hab
  have ha_enn : (a_nn : ℝ≥0∞) = ENNReal.ofReal a := (ENNReal.ofReal_eq_coe_nnreal ha).symm
  have hb_enn : (b_nn : ℝ≥0∞) = ENNReal.ofReal b := (ENNReal.ofReal_eq_coe_nnreal hb).symm
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [← le_sub_iff_add_le, infoConstrainedOT_def, ← mul_le_sub_iff_le_sub_of_pos ha_pos]
  refine csSup_le (Set.Nonempty.image _ ⟨γ.prod μ, prod_mem_admissibleInfoCouplings γ μ R₁⟩) ?_
  rintro _ ⟨ρ₁, hρ₁, rfl⟩
  rw [mul_le_sub_iff_le_sub_of_pos ha_pos]
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', infoConstrainedOT_def,
    ← mul_le_sub_iff_le_sub_of_pos hb_pos]
  refine csSup_le (Set.Nonempty.image _ ⟨γ.prod μ, prod_mem_admissibleInfoCouplings γ μ R₂⟩) ?_
  rintro _ ⟨ρ₂, hρ₂, rfl⟩
  rw [mul_le_sub_iff_le_sub_of_pos hb_pos]
  rcases mem_admissibleInfoCouplings_iff.mp hρ₁ with ⟨hc₁, hm₁⟩
  rcases mem_admissibleInfoCouplings_iff.mp hρ₂ with ⟨hc₂, hm₂⟩
  let ρ : Measure (E × E) := a_nn • ρ₁ + b_nn • ρ₂
  have hcoupl : TauCeti.IsCoupling ρ γ μ := hc₁.smul_add_smul hc₂ hab_nn
  have hmi : InformationTheory.mutualInfo ρ ≤ ENNReal.ofReal (a * R₁ + b * R₂) := by
    rw [InformationTheory.mutualInfo_def, hcoupl.fst_eq, hcoupl.snd_eq]
    have _ := hc₁.isProbabilityMeasure
    have _ := hc₂.isProbabilityMeasure
    have hconv := TauCeti.klDiv_smul_add_smul_le (μ := ρ₁) (ν := ρ₂) (ρ := γ.prod μ) hab_nn
    have h1 : InformationTheory.klDiv ρ₁ (γ.prod μ) = InformationTheory.mutualInfo ρ₁ := by
      rw [← hc₁.fst_eq, ← hc₁.snd_eq, ← InformationTheory.mutualInfo_def]
    have h2 : InformationTheory.klDiv ρ₂ (γ.prod μ) = InformationTheory.mutualInfo ρ₂ := by
      rw [← hc₂.fst_eq, ← hc₂.snd_eq, ← InformationTheory.mutualInfo_def]
    rw [h1, h2] at hconv
    refine hconv.trans ?_
    rw [ha_enn, hb_enn, ENNReal.ofReal_add (mul_nonneg ha hR₁) (mul_nonneg hb hR₂),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    exact add_le_add (mul_le_mul_of_nonneg_left hm₁ bot_le)
      (mul_le_mul_of_nonneg_left hm₂ bot_le)
  have hint₁ := integrable_inner_of_isCoupling hc₁ hγ hμ
  have hint₂ := integrable_inner_of_isCoupling hc₂ hγ hμ
  have hint_eq : ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ =
      a * (∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ₁) + b * ∫ p : E × E, ⟪p.1, p.2⟫ ∂ρ₂ := by
    dsimp only [ρ]
    have hint₁' : Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫) (a_nn • ρ₁) :=
      hint₁.smul_measure ENNReal.coe_ne_top
    have hint₂' : Integrable (fun p : E × E ↦ ⟪p.1, p.2⟫) (b_nn • ρ₂) :=
      hint₂.smul_measure ENNReal.coe_ne_top
    rw [MeasureTheory.integral_add_measure hint₁' hint₂',
      MeasureTheory.integral_smul_nnreal_measure,
      MeasureTheory.integral_smul_nnreal_measure]
    rfl
  have hmem : ρ ∈ admissibleInfoCouplings γ μ (a * R₁ + b * R₂) :=
    mem_admissibleInfoCouplings_iff.mpr ⟨hcoupl, hmi⟩
  have hle := le_infoConstrainedOT_of_mem hmem hγ hμ
  rw [hint_eq] at hle
  linarith

/-- **Existence of a nonnegative supergradient** for any concave, monotone function on `[0, ∞)` at
any point `R > 0`. -/
theorem exists_supergradient_of_concaveOn_monotoneOn
    {w : ℝ → ℝ} (hw_conc : ConcaveOn ℝ (Set.Ici 0) w) (hw_mono : MonotoneOn w (Set.Ici 0))
    {R : ℝ} (hR : 0 < R) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ r : ℝ, 0 < r → w r - β * r ≤ w R - β * R := by
  let S : Set ℝ := (fun s : ℝ ↦ (w s - w R) / (s - R)) '' Set.Ioi R
  have hS_ne : S.Nonempty :=
    ⟨(w (R + 1) - w R) / (R + 1 - R), R + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(w R - w 0) / (R - 0), ?_⟩
    rintro _ ⟨s, (hs : R < s), rfl⟩
    exact hw_conc.slope_anti_adjacent (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by linarith)) hR hs
  let β : ℝ := sSup S
  have hβ_nn : 0 ≤ β := by
    have h0 : 0 ≤ (w (R + 1) - w R) / (R + 1 - R) :=
      div_nonneg (sub_nonneg.mpr (hw_mono (Set.mem_Ici.mpr hR.le)
        (Set.mem_Ici.mpr (by linarith)) (by linarith))) (by linarith)
    exact h0.trans (le_csSup hS_bdd ⟨R + 1, Set.mem_Ioi.mpr (by linarith), rfl⟩)
  refine ⟨β, hβ_nn, fun r (hr : 0 < r) ↦ ?_⟩
  rcases lt_trichotomy r R with hrR | rfl | hrR
  · have hβ_le : β ≤ (w R - w r) / (R - r) := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨s, (hs : R < s), rfl⟩
      exact hw_conc.slope_anti_adjacent (Set.mem_Ici.mpr hr.le)
        (Set.mem_Ici.mpr (by linarith)) hrR hs
    have hmul : β * (R - r) ≤ w R - w r := (le_div_iff₀ (by linarith : 0 < R - r)).mp hβ_le
    linarith
  · exact le_rfl
  · have h_mem : (w r - w R) / (r - R) ∈ S := ⟨r, hrR, rfl⟩
    have hle_β : (w r - w R) / (r - R) ≤ β := le_csSup hS_bdd h_mem
    have hmul : w r - w R ≤ β * (r - R) := (div_le_iff₀ (by linarith : 0 < r - R)).mp hle_β
    linarith

end LegendreAndConcavity

/-! ### 4. Theorem 2 (`\label{thm2}`) and Equivalence with Theorem 1 -/

section Theorem2AndEquivalence

/-- **Forward lower bound step (Theorem 1 ⇒ Theorem 2 lower bound)**: any constant `c > 0`
satisfying the Theorem 1 bound for `μ` yields the Theorem 2 lower bound with constant `c / 4` and
cutoff `4 * β / c`. -/
theorem infoRegularizedOT_ge_mul_integral_of_constrained
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {c : ℝ} (hc : 0 < c)
    (hw : ∀ R : ℝ, 0 ≤ R →
      c * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) ≤
        infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R)
    {β : ℝ} (hβ : 0 ≤ β) :
    (c / 4) * ∫ α in Set.Ioi (4 * β / c), incrementalPhi μ α ≤
      infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β := by
  have hup : ∀ R ∈ Set.Ioi (0 : ℝ),
      (c / 4) * (∫ α in Set.Ioi 0, min R (incrementalPhi μ α)) - β * R ≤
        infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β := fun R (hR : 0 < R) ↦ by
    have h_env := (setIntegral_Ioi_min_incrementalPhi_bounds hμ hR.le).2
    have h_con := hw R hR.le
    have h_reg := le_infoRegularizedOT_of_pos (integrable_norm_sq_stdGaussian (E := E)) hμ hβ hR
    have h1 : (c / 4) * ∫ α in Set.Ioi 0, min R (incrementalPhi μ α) ≤
        c * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) := by
      have hmul := mul_le_mul_of_nonneg_left h_env (by positivity : 0 ≤ c / 4)
      linarith
    linarith
  have hsup := sSup_mul_integral_min_sub_eq_mul_setIntegral_Ioi
    (incrementalPhi_antitoneOn μ) (fun α _ ↦ incrementalPhi_nonneg μ α)
    (integrableOn_Ioi_incrementalPhi hμ) (a := c / 4) (β := β) (by positivity) hβ
  rw [show β / (c / 4) = 4 * β / c by field_simp [hc.ne']] at hsup
  rw [← hsup]
  exact csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi)
    (by rintro _ ⟨R, hR, rfl⟩; exact hup R hR)

/-- **Forward upper bound step (eq. `\eqref{e15}` ⇒ Theorem 2 upper bound)**: any constant `K > 0`
satisfying the eq. `\eqref{e15}` bound for `μ` yields the Theorem 2 upper bound with constant `K`
and cutoff `β / K`. -/
theorem infoRegularizedOT_le_mul_integral_of_constrained
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {K : ℝ} (hK : 0 < K)
    (hw : ∀ R : ℝ, 0 ≤ R →
      infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
        2 * K * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)))
    {β : ℝ} (hβ : 0 ≤ β) :
    infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β ≤
      K * ∫ α in Set.Ioi (β / K), incrementalPhi μ α := by
  have hsup := sSup_mul_integral_min_sub_eq_mul_setIntegral_Ioi
    (incrementalPhi_antitoneOn μ) (fun α _ ↦ incrementalPhi_nonneg μ α)
    (integrableOn_Ioi_incrementalPhi hμ) (a := K) (β := β) hK hβ
  rw [← hsup, infoRegularizedOT_def]
  refine csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi) ?_
  rintro _ ⟨R, (hR : 0 < R), rfl⟩
  have h_env := (setIntegral_Ioi_min_incrementalPhi_bounds hμ hR.le).1
  have h_con := hw R hR.le
  have h_upper : infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
      K * ∫ α in Set.Ioi 0, min R (incrementalPhi μ α) := by
    have hmul := mul_le_mul_of_nonneg_left h_env hK.le
    linarith
  have hbdd : BddAbove
      ((fun r : ℝ ↦ K * (∫ α in Set.Ioi 0, min r (incrementalPhi μ α)) - β * r) ''
        Set.Ioi 0) :=
    ⟨K * ∫ α in Set.Ioi 0, incrementalPhi μ α, by
      rintro _ ⟨r, (hr : 0 < r), rfl⟩
      have hint_le : ∫ α in Set.Ioi 0, min r (incrementalPhi μ α) ≤
          ∫ α in Set.Ioi 0, incrementalPhi μ α :=
        setIntegral_mono_on (integrableOn_Ioi_min_incrementalPhi hμ hr.le)
          (integrableOn_Ioi_incrementalPhi hμ) measurableSet_Ioi fun _ _ ↦ min_le_right _ _
      nlinarith [mul_nonneg hβ hr.le]⟩
  exact (sub_le_sub_right h_upper (β * R)).trans (le_csSup hbdd ⟨R, hR, rfl⟩)

/-- **Converse lower bound step (Theorem 2 lower bound ⇒ Theorem 1)**: via concavity and
supergradients of `infoConstrainedOT (stdGaussian E) μ`, any constant `a > 0` satisfying
`a * ∫_{β / a}^∞ φ(μ, α) dα ≤ f(stdGaussian E, μ, β)` across `β ≥ 0` implies
`(2 * a) * ∫_0^∞ √(R ∧ i_μ σ) dσ ≤ w(stdGaussian E, μ, R)` across `R ≥ 0`. -/
theorem infoConstrainedOT_ge_mul_integral_of_regularized
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {a : ℝ} (ha : 0 < a)
    (hf : ∀ β : ℝ, 0 ≤ β →
      a * ∫ α in Set.Ioi (β / a), incrementalPhi μ α ≤
        infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β)
    {R : ℝ} (hR : 0 ≤ R) :
    (2 * a) * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) ≤
      infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hzero : (fun σ : ℝ ↦ Real.sqrt (min (0 : ℝ) (selfRateDistortion μ σ))) = fun _ ↦ 0 :=
      funext fun σ ↦ by rw [min_eq_left (selfRateDistortion_nonneg μ σ), Real.sqrt_zero]
    rw [hzero, integral_zero, mul_zero]
    exact infoConstrainedOT_stdGaussian_nonneg 0 hμ
  · have hw_conc := concaveOn_infoConstrainedOT (integrable_norm_sq_stdGaussian (E := E)) hμ
    have hw_mono : MonotoneOn (infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ)
        (Set.Ici 0) := fun _ _ _ _ h ↦
      infoConstrainedOT_mono (integrable_norm_sq_stdGaussian (E := E)) hμ h
    obtain ⟨β, hβ_nn, hsup⟩ := exists_supergradient_of_concaveOn_monotoneOn hw_conc hw_mono hR_pos
    have hf_le : infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β ≤
        infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R - β * R := by
      rw [infoRegularizedOT_def]
      exact csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi)
        (by rintro _ ⟨r, (hr : 0 < r), rfl⟩; exact hsup r hr)
    have h_leg := sSup_mul_integral_min_sub_eq_mul_setIntegral_Ioi
      (incrementalPhi_antitoneOn μ) (fun α _ ↦ incrementalPhi_nonneg μ α)
      (integrableOn_Ioi_incrementalPhi hμ) ha hβ_nn
    have hbdd : BddAbove
        ((fun r : ℝ ↦ a * (∫ α in Set.Ioi 0, min r (incrementalPhi μ α)) - β * r) ''
          Set.Ioi 0) :=
      ⟨a * ∫ α in Set.Ioi 0, incrementalPhi μ α, by
        rintro _ ⟨r, (hr : 0 < r), rfl⟩
        have hint_le : ∫ α in Set.Ioi 0, min r (incrementalPhi μ α) ≤
            ∫ α in Set.Ioi 0, incrementalPhi μ α :=
          setIntegral_mono_on (integrableOn_Ioi_min_incrementalPhi hμ hr.le)
            (integrableOn_Ioi_incrementalPhi hμ) measurableSet_Ioi fun _ _ ↦ min_le_right _ _
        nlinarith [mul_nonneg hβ_nn hr.le]⟩
    have h_R_mem : a * (∫ α in Set.Ioi 0, min R (incrementalPhi μ α)) - β * R ≤
        a * ∫ α in Set.Ioi (β / a), incrementalPhi μ α := by
      rw [← h_leg]; exact le_csSup hbdd ⟨R, hR_pos, rfl⟩
    have h_min_phi : a * ∫ α in Set.Ioi 0, min R (incrementalPhi μ α) ≤
        infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R := by
      have hfβ := hf β hβ_nn
      linarith
    have h_env := (setIntegral_Ioi_min_incrementalPhi_bounds hμ hR_pos.le).1
    nlinarith [mul_le_mul_of_nonneg_left h_env ha.le]

private lemma infoConstrainedOT_stdGaussian_zero_le
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] :
    infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ 0 ≤ 0 := by
  rw [infoConstrainedOT_def]
  have hcenter : ∀ z : E, ∫ y : E, ⟪y, z⟫ ∂ProbabilityTheory.stdGaussian E = 0 := fun z ↦
    (integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm z y)).trans
      (integral_strongDual_stdGaussian (innerSL ℝ z))
  refine csSup_le (Set.Nonempty.image _
    ⟨(ProbabilityTheory.stdGaussian E).prod μ, prod_mem_admissibleInfoCouplings _ μ 0⟩) ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  rw [mem_admissibleInfoCouplings_iff, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hρ
  have _ := hρ.1.isProbabilityMeasure
  have hprod := InformationTheory.mutualInfo_eq_zero_iff.mp hρ.2
  rw [hρ.1.fst_eq, hρ.1.snd_eq] at hprod
  dsimp only
  rw [hprod, integral_inner_prod_eq_zero hcenter]

/-- **Converse upper bound step (Theorem 2 upper bound ⇒ eq. `\eqref{e15}`)**: any constant
`K₂ > 0` satisfying `f(stdGaussian E, μ, β) ≤ K₂ * ∫_{β / K₂}^∞ φ(μ, α) dα` across `β > 0`
implies `w(stdGaussian E, μ, R) ≤ (4 * K₂) * ∫_0^∞ √(R ∧ i_μ σ) dσ` across `R ≥ 0`. -/
theorem infoConstrainedOT_le_mul_integral_of_regularized
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {K₂ : ℝ} (hK₂ : 0 < K₂)
    (hf : ∀ β : ℝ, 0 < β →
      infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β ≤
        K₂ * ∫ α in Set.Ioi (β / K₂), incrementalPhi μ α)
    {R : ℝ} (hR : 0 ≤ R) :
    infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
      (4 * K₂) * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hzero : (fun σ : ℝ ↦ Real.sqrt (min (0 : ℝ) (selfRateDistortion μ σ))) = fun _ ↦ 0 :=
      funext fun σ ↦ by rw [min_eq_left (selfRateDistortion_nonneg μ σ), Real.sqrt_zero]
    rw [hzero, integral_zero, mul_zero]
    exact infoConstrainedOT_stdGaussian_zero_le
  · let S : Set ℝ := {α : ℝ | 0 < α ∧ R < incrementalPhi μ α}
    have h_int_φ := integrableOn_Ioi_incrementalPhi hμ
    have h_int_nn : 0 ≤ ∫ α in Set.Ioi 0, incrementalPhi μ α :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ incrementalPhi_nonneg μ _
    by_cases hS : S.Nonempty
    · have hS_bdd : BddAbove S := by
        let M : ℝ := ((∫ α in Set.Ioi 0, incrementalPhi μ α) + 1) / R
        have hM_pos : 0 < M := div_pos (by linarith) hR_pos
        refine ⟨M, fun u hu ↦ ?_⟩
        by_contra! hMu
        have h_head : ∫ α in Set.Ioc 0 M, incrementalPhi μ α ≤
            ∫ α in Set.Ioi 0, incrementalPhi μ α :=
          setIntegral_mono_set h_int_φ (ae_of_all _ fun _ ↦ incrementalPhi_nonneg μ _)
            (Eventually.of_forall Set.Ioc_subset_Ioi_self)
        have h_lb : M * R ≤ ∫ α in Set.Ioc 0 M, incrementalPhi μ α := by
          calc M * R = ∫ _α in Set.Ioc 0 M, R := by
                rw [setIntegral_const, Real.volume_real_Ioc_of_le hM_pos.le, sub_zero, smul_eq_mul]
            _ ≤ ∫ α in Set.Ioc 0 M, incrementalPhi μ α :=
                setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                  (h_int_φ.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
                  fun α hα ↦ (hu.2.le).trans
                    (incrementalPhi_antitoneOn μ hα.1 hu.1 (hα.2.trans hMu.le))
        have hMR : M * R = (∫ α in Set.Ioi 0, incrementalPhi μ α) + 1 := by
          dsimp only [M]; exact div_mul_cancel₀ _ hR_pos.ne'
        linarith
      let t : ℝ := sSup S
      obtain ⟨u₀, hu₀⟩ := hS
      have ht_pos : 0 < t := hu₀.1.trans_le (le_csSup hS_bdd hu₀)
      let β : ℝ := K₂ * t
      have hβ_pos : 0 < β := mul_pos hK₂ ht_pos
      have hreg := le_infoRegularizedOT_of_pos (integrable_norm_sq_stdGaussian (E := E)) hμ
        hβ_pos.le hR_pos
      have hfβ := hf β hβ_pos
      rw [show β / K₂ = t by dsimp only [β]; exact mul_div_cancel_left₀ t hK₂.ne'] at hfβ
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t :=
        (Set.Ioc_union_Ioi_eq_Ioi ht_pos.le).symm
      have hmin_int := integrableOn_Ioi_min_incrementalPhi hμ hR_pos.le
      have h1 := hmin_int.mono_set (@Set.Ioc_subset_Ioi_self ℝ _ t 0)
      have h2 := hmin_int.mono_set (Set.Ioi_subset_Ioi ht_pos.le)
      have hunion : ∫ α in Set.Ioi 0, min R (incrementalPhi μ α) =
          (∫ α in Set.Ioc 0 t, min R (incrementalPhi μ α)) +
            ∫ α in Set.Ioi t, min R (incrementalPhi μ α) := by
        rw [hsplit]
        exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2
      have h_head : ∫ α in Set.Ioc 0 t, min R (incrementalPhi μ α) = t * R := by
        rw [← Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
          setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ by
            obtain ⟨u, huS, hau⟩ := (lt_csSup_iff hS_bdd ⟨u₀, hu₀⟩).mp hα.2
            exact min_eq_left (huS.2.le.trans (incrementalPhi_antitoneOn μ hα.1 huS.1 hau.le)),
          setIntegral_const, Real.volume_real_Ioo_of_le ht_pos.le, sub_zero, smul_eq_mul]
      have h_tail : ∫ α in Set.Ioi t, min R (incrementalPhi μ α) =
          ∫ α in Set.Ioi t, incrementalPhi μ α := by
        refine setIntegral_congr_fun measurableSet_Ioi fun α (hα : t < α) ↦ ?_
        have hnot : α ∉ S := fun hmem ↦ hα.not_ge (le_csSup hS_bdd hmem)
        exact min_eq_right (not_lt.mp fun hlt ↦ hnot ⟨ht_pos.trans hα, hlt⟩)
      have h_w_le : infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
          K₂ * ∫ α in Set.Ioi 0, min R (incrementalPhi μ α) := by
        rw [hunion, h_head, h_tail, mul_add]
        have hβR : β * R = K₂ * (t * R) := by dsimp only [β]; ring
        linarith
      have h_env := (setIntegral_Ioi_min_incrementalPhi_bounds hμ hR_pos.le).2
      have h_mul := mul_le_mul_of_nonneg_left h_env hK₂.le
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      have h_eq_full : ∫ α in Set.Ioi 0, min R (incrementalPhi μ α) =
          ∫ α in Set.Ioi 0, incrementalPhi μ α := by
        refine setIntegral_congr_fun measurableSet_Ioi fun α (hα : 0 < α) ↦ ?_
        have hnot : α ∉ S := by rw [hS]; exact Set.notMem_empty α
        exact min_eq_right (not_lt.mp fun hlt ↦ hnot ⟨hα, hlt⟩)
      have h_w_le : infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
          K₂ * ∫ α in Set.Ioi 0, incrementalPhi μ α := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let β : ℝ := ε / R
        have hβ_pos : 0 < β := div_pos hε hR_pos
        have hreg := le_infoRegularizedOT_of_pos (integrable_norm_sq_stdGaussian (E := E)) hμ
          hβ_pos.le hR_pos
        have hfβ := hf β hβ_pos
        have h_mono : ∫ α in Set.Ioi (β / K₂), incrementalPhi μ α ≤
            ∫ α in Set.Ioi 0, incrementalPhi μ α :=
          setIntegral_mono_set h_int_φ (ae_of_all _ fun _ ↦ incrementalPhi_nonneg μ _)
            (Eventually.of_forall (Set.Ioi_subset_Ioi (div_pos hβ_pos hK₂).le))
        have hβR : β * R = ε := by dsimp only [β]; exact div_mul_cancel₀ _ hR_pos.ne'
        nlinarith [mul_le_mul_of_nonneg_left h_mono hK₂.le]
      have h_env := (setIntegral_Ioi_min_incrementalPhi_bounds hμ hR_pos.le).2
      rw [h_eq_full] at h_env
      nlinarith [mul_le_mul_of_nonneg_left h_env hK₂.le]

/-- **Theorem 2 (`\label{thm2}`, parametric lower bound, eq. (323))**: for any finite-second-moment
probability measure `μ` on a finite-dimensional real inner product space `E`, any universal
majorizing-measure lower constant `c > 0`, and any `β ≥ 0`,
`(c / 4) * ∫ α in Set.Ioi (4 * β / c), incrementalPhi μ α ≤
  infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β`. -/
theorem infoRegularizedOT_ge_mul_integral_param
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {c : ℝ} (hc : 0 < c)
    (hdelta : ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (A : Finset F),
      c * majorizingDelta2 A ≤ ProbabilityTheory.gaussianWidthFinset A)
    {β : ℝ} (hβ : 0 ≤ β) :
    (c / 4) * ∫ α in Set.Ioi (4 * β / c), incrementalPhi μ α ≤
      infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β :=
  infoRegularizedOT_ge_mul_integral_of_constrained hμ hc
    (fun _ hR ↦ infoConstrainedOT_ge_mul_integral_param hμ hR hc hdelta) hβ

/-- **Theorem 2 (`\label{thm2}`, parametric upper bound, eq. (325))**: for any finite-second-moment
probability measure `μ` on a finite-dimensional real inner product space `E`, any universal Dudley
metric-entropy constant `K > 0`, and any `β ≥ 0`,
`infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β ≤
  K * ∫ α in Set.Ioi (β / K), incrementalPhi μ α`. -/
theorem infoRegularizedOT_le_mul_integral_param
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {K : ℝ} (hK : 0 < K)
    (hDudley : ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (A : Finset F) {D : ℝ},
      0 ≤ D → (∀ s ∈ A, ∀ t ∈ A, dist s t ≤ D) →
      ProbabilityTheory.gaussianWidthFinset A ≤
        K * ProbabilityTheory.dudleyEntropyIntegral D (A : Set F))
    {β : ℝ} (hβ : 0 ≤ β) :
    infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β ≤
      K * ∫ α in Set.Ioi (β / K), incrementalPhi μ α :=
  infoRegularizedOT_le_mul_integral_of_constrained hμ hK
    (fun _ hR ↦ infoConstrainedOT_le_mul_integral_param hμ hR hK hDudley) hβ

/-- **Theorem 2 (`\label{thm2}`, parametric two-sided bound)** combining eqs. (323) and (325). -/
theorem twoSided_infoRegularizedOT_param
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hdelta : ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (A : Finset F),
      c * majorizingDelta2 A ≤ ProbabilityTheory.gaussianWidthFinset A)
    (hDudley : ∀ {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (A : Finset F) {D : ℝ},
      0 ≤ D → (∀ s ∈ A, ∀ t ∈ A, dist s t ≤ D) →
      ProbabilityTheory.gaussianWidthFinset A ≤
        K * ProbabilityTheory.dudleyEntropyIntegral D (A : Set F))
    {β : ℝ} (hβ : 0 ≤ β) :
    (c / 4) * ∫ α in Set.Ioi (4 * β / c), incrementalPhi μ α ≤
        infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β ∧
      infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β ≤
        K * ∫ α in Set.Ioi (β / K), incrementalPhi μ α :=
  ⟨infoRegularizedOT_ge_mul_integral_param hμ hc hdelta hβ,
    infoRegularizedOT_le_mul_integral_param hμ hK hDudley hβ⟩

/-- **Theorem 2 (`\label{thm2}`, unconditional lower bound, eq. (323))** with constant
`delta2LowerConst / 4`. -/
theorem infoRegularizedOT_ge_mul_integral
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {β : ℝ} (hβ : 0 ≤ β) :
    (delta2LowerConst / 4) * ∫ α in Set.Ioi (4 * β / delta2LowerConst), incrementalPhi μ α ≤
      infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β :=
  infoRegularizedOT_ge_mul_integral_param hμ delta2LowerConst_pos
    (fun {_} _ _ _ _ _ A ↦ delta2LowerConst_mul_majorizingDelta2_le_gaussianWidthFinset A) hβ

/-- **Theorem 2 (`\label{thm2}`, unconditional upper bound, eq. (325))** with constant `12`. -/
theorem infoRegularizedOT_le_mul_integral
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {β : ℝ} (hβ : 0 ≤ β) :
    infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β ≤
      12 * ∫ α in Set.Ioi (β / 12), incrementalPhi μ α :=
  infoRegularizedOT_le_mul_integral_param hμ (by norm_num : (0 : ℝ) < 12)
    gaussianWidthFinset_le_twelve_mul_dudleyEntropyIntegral hβ

/-- **Theorem 2 (`\label{thm2}`, unconditional two-sided bound)** with constants
`delta2LowerConst / 4` and `12`. -/
theorem twoSided_infoRegularizedOT
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : E ↦ ‖z‖ ^ 2) μ)
    {β : ℝ} (hβ : 0 ≤ β) :
    (delta2LowerConst / 4) * ∫ α in Set.Ioi (4 * β / delta2LowerConst), incrementalPhi μ α ≤
        infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β ∧
      infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β ≤
        12 * ∫ α in Set.Ioi (β / 12), incrementalPhi μ α :=
  ⟨infoRegularizedOT_ge_mul_integral hμ hβ, infoRegularizedOT_le_mul_integral hμ hβ⟩

/-- **Universal equivalence between Theorem 1 and Theorem 2 up to positive constants**
(`ISIT2026.tex:329–331`): both the lower-bound inequalities (`\eqref{e16}` vs. eq. (323)) and
the upper-bound inequalities (`\eqref{e15}` vs. eq. (325)) hold across all finite-second-moment
probability measures `μ` on finite-dimensional real inner product spaces `E : Type u` for some
universal constant if and only if the corresponding regularized/constrained bound holds for some
universal constant. -/
theorem theorem1_iff_theorem2 :
    ((∃ c > 0, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (μ : Measure E) [IsProbabilityMeasure μ],
        Integrable (fun z : E ↦ ‖z‖ ^ 2) μ → ∀ R : ℝ, 0 ≤ R →
          c * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ)) ≤
            infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R) ↔
      (∃ a > 0, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (μ : Measure E) [IsProbabilityMeasure μ],
        Integrable (fun z : E ↦ ‖z‖ ^ 2) μ → ∀ β : ℝ, 0 ≤ β →
          a * ∫ α in Set.Ioi (β / a), incrementalPhi μ α ≤
            infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β)) ∧
    ((∃ K > 0, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (μ : Measure E) [IsProbabilityMeasure μ],
        Integrable (fun z : E ↦ ‖z‖ ^ 2) μ → ∀ R : ℝ, 0 ≤ R →
          infoConstrainedOT (ProbabilityTheory.stdGaussian E) μ R ≤
            2 * K * ∫ σ in Set.Ioi 0, Real.sqrt (min R (selfRateDistortion μ σ))) ↔
      (∃ K₂ > 0, ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (μ : Measure E) [IsProbabilityMeasure μ],
        Integrable (fun z : E ↦ ‖z‖ ^ 2) μ → ∀ β : ℝ, 0 ≤ β →
          infoRegularizedOT (ProbabilityTheory.stdGaussian E) μ β ≤
            K₂ * ∫ α in Set.Ioi (β / K₂), incrementalPhi μ α)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc, hw⟩
    refine ⟨c / 4, by positivity, fun {_} _ _ _ _ _ μ _ hμ β hβ ↦ ?_⟩
    rw [show β / (c / 4) = 4 * β / c by field_simp [hc.ne']]
    exact infoRegularizedOT_ge_mul_integral_of_constrained hμ hc
      (fun R hR ↦ hw μ hμ R hR) hβ
  · rintro ⟨a, ha, hf⟩
    refine ⟨2 * a, by positivity, fun {_} _ _ _ _ _ μ _ hμ R hR ↦ ?_⟩
    exact infoConstrainedOT_ge_mul_integral_of_regularized hμ ha
      (fun β hβ ↦ hf μ hμ β hβ) hR
  · rintro ⟨K, hK, hw⟩
    refine ⟨K, hK, fun {_} _ _ _ _ _ μ _ hμ β hβ ↦ ?_⟩
    exact infoRegularizedOT_le_mul_integral_of_constrained hμ hK
      (fun R hR ↦ hw μ hμ R hR) hβ
  · rintro ⟨K₂, hK₂, hf⟩
    refine ⟨2 * K₂, by positivity, fun {_} _ _ _ _ _ μ _ hμ R hR ↦ ?_⟩
    rw [show 2 * (2 * K₂) = 4 * K₂ by ring]
    exact infoConstrainedOT_le_mul_integral_of_regularized hμ hK₂
      (fun β hβ ↦ hf μ hμ β hβ.le) hR

end Theorem2AndEquivalence

end Papers.arxiv_2604_14061

end
