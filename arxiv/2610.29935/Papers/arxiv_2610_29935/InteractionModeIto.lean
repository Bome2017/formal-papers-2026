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

public import Papers.arxiv_2610_29935.ComplexIto
public import Papers.arxiv_2610_29935.StochasticConvolution
public import Papers.arxiv_2610_29935.MultilinearBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Itô Product Calculus and Duhamel–Interaction Mode Equivalence

This module establishes `ComplexBoundedItoRepOn`, its binary product rule
(`ComplexBoundedItoRepOn.mul`), stochastic integration by parts for modulated bilinear and
trilinear products (`complex_ito_ibp_prod2`, `complex_ito_ibp_prod3`), pathwise Duhamel–interaction
equivalence (`isSKdVMildSolOn_iff_interaction_coeff`), and stopped Fourier-mode Itô representations
(`stopped_interaction_mode_complexBoundedItoRepOn`).

## Source correspondence

* Section 1.2, Section 3, and Section 5.1 of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

/-! ### Section 1: Bounded Complex Itô Representations and Binary Product Rule -/

section ComplexBoundedIto

/-- Bounded complex scalar semimartingale representation on `[0, T]` driven by a real cylindrical
Wiener process `β` on `RealHSpace 0`. -/
structure ComplexBoundedItoRepOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℤ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (X : ℝ≥0 → Ω → ℂ) (b : ℝ≥0 → Ω → ℂ)
    (Φ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)) (I : ℝ≥0 → Ω → ℂ) : Prop where
  stronglyAdapted : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t)
  continuousOn_path : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Iic T)
  bounded : ∃ R : ℝ, ∀ t ≤ T, ∀ ω, ‖X t ω‖ ≤ R
  drift_integrableOn : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal ω) (Icc (0 : ℝ) T)
  wiener : IsComplexWienerIntegral ℱ P β T Φ I
  ae_eq : ∀ᵐ ω ∂P, ∀ r ≤ T,
    X r ω = X 0 ω + (∫ s in Icc (0 : ℝ) r, b s.toNNReal ω) + I r ω

private lemma hasContinuousSupMoment_of_bounded_ito {Ω E : Type*} {mΩ : MeasurableSpace Ω}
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

theorem ComplexBoundedItoRepOn.hasContinuousSupMoment {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {β : ℤ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {X b : ℝ≥0 → Ω → ℂ}
    {Φ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)} {I : ℝ≥0 → Ω → ℂ}
    (hX : ComplexBoundedItoRepOn ℱ P β T X b Φ I) :
    HasContinuousSupMoment ℱ P T 2 X :=
  hasContinuousSupMoment_of_bounded_ito hX.stronglyAdapted hX.continuousOn_path hX.bounded

theorem ComplexBoundedItoRepOn.isStronglyProgressiveOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {β : ℤ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {X b : ℝ≥0 → Ω → ℂ}
    {Φ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)} {I : ℝ≥0 → Ω → ℂ}
    (hX : ComplexBoundedItoRepOn ℱ P β T X b Φ I) :
    IsStronglyProgressiveOn ℱ T X :=
  hX.hasContinuousSupMoment.isStronglyProgressiveOn

theorem ComplexBoundedItoRepOn.integrableOn_mul_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {X bX : ℝ≥0 → Ω → ℂ} {ΦX : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)} {IX : ℝ≥0 → Ω → ℂ}
    (hX : ComplexBoundedItoRepOn ℱ P β T X bX ΦX IX)
    {b : ℝ≥0 → Ω → ℂ}
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal ω) (Icc (0 : ℝ) T)) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ X s.toNNReal ω * b s.toNNReal ω) (Icc (0 : ℝ) T) := by
  rcases hX.bounded with ⟨R, hR⟩
  filter_upwards [hb] with ω hbω
  have hx_sm : AEStronglyMeasurable (fun s : ℝ ↦ X s.toNNReal ω)
      (volume.restrict (Icc (0 : ℝ) T)) :=
    (ContinuousOn.comp (hX.continuousOn_path ω)
      (continuous_real_toNNReal.continuousOn (s := Icc (0 : ℝ) T))
      fun _ hs ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).aestronglyMeasurable measurableSet_Icc
  refine (hbω.norm.const_mul (max R 0)).mono' (hx_sm.mul hbω.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((hR s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω).trans (le_max_left R 0))
    (norm_nonneg _)

private lemma aestronglyMeasurable_eval_of_progressive {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {f : ℝ≥0 → Ω → E} (hf : IsStronglyProgressiveOn ℱ T f) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ f s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) := by
  let φ : ℝ → Iic T × Ω := fun s ↦ (⟨min s.toNNReal T, min_le_right _ _⟩, ω)
  have hφ : @Measurable ℝ (Iic T × Ω) inferInstance
      (Subtype.instMeasurableSpace.prod (ℱ T)) φ :=
    ((continuous_real_toNNReal.measurable.min measurable_const).subtype_mk).prodMk
      (@measurable_const Ω ℝ (ℱ T) inferInstance ω)
  have hsm : StronglyMeasurable (fun s : ℝ ↦ f (min s.toNNReal T) ω) :=
    (hf T le_rfl).comp_measurable hφ
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact congrArg (fun r ↦ f r ω) (min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2))

theorem integrableOn_hsCovarComplex_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0}
    {Φ₁ Φ₂ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)} {I₁ I₂ : ℝ≥0 → Ω → ℂ}
    (h₁ : IsComplexWienerIntegral ℱ P β T Φ₁ I₁)
    (h₂ : IsComplexWienerIntegral ℱ P β T Φ₂ I₂) :
    ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ hsCovarComplex (Φ₁ s.toNNReal ω) (Φ₂ s.toNNReal ω))
        (Icc (0 : ℝ) T) := by
  have hcov_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ hsCovarComplex (Φ₁ s ω) (Φ₂ s ω)) :=
    fun t ht ↦ continuous_hsCovarComplex.comp_stronglyMeasurable
      ((h₁.isStronglyProgressiveOn t ht).prodMk (h₂.isStronglyProgressiveOn t ht))
  have h1_ae := (h₁.isCylindricalHSWienerIntegral hβ).ae_integrableOn_hilbertSchmidtNorm_sq
  have h2_ae := (h₂.isCylindricalHSWienerIntegral hβ).ae_integrableOn_hilbertSchmidtNorm_sq
  filter_upwards [h1_ae, h2_ae] with ω h1ω h2ω
  refine ((h1ω.fun_add h2ω).const_mul (1 / 2 : ℝ)).mono'
    (aestronglyMeasurable_eval_of_progressive hcov_prog ω)
    ((ae_restrict_mem measurableSet_Icc).mono fun s _ ↦ ?_)
  have hbd := norm_hsCovarComplex_le (Φ₁ s.toNNReal ω) (Φ₂ s.toNNReal ω)
  nlinarith [sq_nonneg ((Φ₁ s.toNNReal ω).hilbertSchmidtNorm -
    (Φ₂ s.toNNReal ω).hilbertSchmidtNorm)]

theorem ComplexBoundedItoRepOn.zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (T : ℝ≥0) :
    ComplexBoundedItoRepOn ℱ P β T 0 0 0 0 where
  stronglyAdapted _ _ := stronglyMeasurable_zero
  continuousOn_path _ := continuousOn_const
  bounded := ⟨0, fun _ _ _ ↦ by simp⟩
  drift_integrableOn := Eventually.of_forall fun _ ↦
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  wiener := isComplexWienerIntegral_zero hβ
  ae_eq := Eventually.of_forall fun _ _ _ ↦ by simp

theorem ComplexBoundedItoRepOn.const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (T : ℝ≥0) (c : ℂ) :
    ComplexBoundedItoRepOn ℱ P β T (fun _ _ ↦ c) 0 0 0 where
  stronglyAdapted _ _ := stronglyMeasurable_const
  continuousOn_path _ := continuousOn_const
  bounded := ⟨‖c‖, fun _ _ _ ↦ le_rfl⟩
  drift_integrableOn := Eventually.of_forall fun _ ↦
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  wiener := isComplexWienerIntegral_zero hβ
  ae_eq := Eventually.of_forall fun _ _ _ ↦ by simp

theorem hasDerivAt_oscPhase (μ : ℤ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ oscPhase r μ) (Complex.I * (μ : ℂ) * oscPhase s μ) s := by
  have heq : (fun r : ℝ ↦ oscPhase r μ) =
      fun r : ℝ ↦ Complex.exp (Complex.ofRealCLM r * (Complex.I * (μ : ℂ))) := by
    funext r; rw [oscPhase_def]; simp only [Complex.ofRealCLM_apply]; congr 1; push_cast; ring
  rw [heq]
  have hd := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (Complex.I * (μ : ℂ))).cexp
  refine hd.congr_deriv ?_
  simp only [Complex.ofRealCLM_apply, oscPhase_def]
  rw [show (s : ℂ) * (Complex.I * (μ : ℂ)) = Complex.I * ((s * (μ : ℝ) : ℝ) : ℂ) by
    push_cast; ring]
  push_cast; ring

theorem continuous_oscPhase (μ : ℤ) : Continuous (fun s : ℝ ↦ oscPhase s μ) :=
  continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_oscPhase μ s).continuousAt

/-- Deterministic oscillatory factor $t \mapsto e^{i t \mu}$ as a `ComplexBoundedItoRepOn` with
drift $i \mu e^{i s \mu}$ and zero diffusion. -/
theorem ComplexBoundedItoRepOn.oscPhase_rep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (T : ℝ≥0) (μ : ℤ) :
    ComplexBoundedItoRepOn ℱ P β T
      (fun t _ ↦ oscPhase (t : ℝ) μ)
      (fun s _ ↦ Complex.I * (μ : ℂ) * oscPhase (s : ℝ) μ)
      0 0 where
  stronglyAdapted _ _ := stronglyMeasurable_const
  continuousOn_path _ :=
    ((continuous_oscPhase μ).comp NNReal.continuous_coe).continuousOn
  bounded := ⟨1, fun t _ _ ↦ by rw [norm_oscPhase]⟩
  drift_integrableOn := Eventually.of_forall fun _ ↦ by
    have hc : Continuous (fun s : ℝ ↦ Complex.I * (μ : ℂ) * oscPhase (s.toNNReal : ℝ) μ) :=
      continuous_const.mul ((continuous_oscPhase μ).comp
        (NNReal.continuous_coe.comp continuous_real_toNNReal))
    exact hc.continuousOn.integrableOn_Icc
  wiener := isComplexWienerIntegral_zero hβ
  ae_eq := Eventually.of_forall fun _ r _ ↦ by
    simp only [Pi.zero_apply, add_zero, NNReal.coe_zero, oscPhase_zero_time]
    have hcongr : (∫ s in Icc (0 : ℝ) r, Complex.I * (μ : ℂ) * oscPhase (s.toNNReal : ℝ) μ) =
        ∫ s in Icc (0 : ℝ) r, Complex.I * (μ : ℂ) * oscPhase s μ :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [Real.coe_toNNReal s hs.1]
    rw [hcongr, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (NNReal.coe_nonneg r)]
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ Complex.I * (μ : ℂ) * oscPhase s μ) volume (0 : ℝ) (r : ℝ) :=
      (continuous_const.mul (continuous_oscPhase μ)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ oscPhase s μ)
      (fun x _ ↦ hasDerivAt_oscPhase μ x) hint
    rw [hftc, oscPhase_zero_time]
    ring

theorem ComplexBoundedItoRepOn.add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0}
    {X Y bX bY : ℝ≥0 → Ω → ℂ} {ΦX ΦY : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)}
    {IX IY : ℝ≥0 → Ω → ℂ}
    (hX : ComplexBoundedItoRepOn ℱ P β T X bX ΦX IX)
    (hY : ComplexBoundedItoRepOn ℱ P β T Y bY ΦY IY) :
    ComplexBoundedItoRepOn ℱ P β T
      (fun t ω ↦ X t ω + Y t ω) (fun s ω ↦ bX s ω + bY s ω)
      (fun s ω ↦ ΦX s ω + ΦY s ω) (fun t ω ↦ IX t ω + IY t ω) where
  stronglyAdapted t ht := (hX.stronglyAdapted t ht).add (hY.stronglyAdapted t ht)
  continuousOn_path ω := (hX.continuousOn_path ω).add (hY.continuousOn_path ω)
  bounded := by
    rcases hX.bounded with ⟨RX, hRX⟩
    rcases hY.bounded with ⟨RY, hRY⟩
    exact ⟨RX + RY, fun t ht ω ↦ (norm_add_le _ _).trans (add_le_add (hRX t ht ω) (hRY t ht ω))⟩
  drift_integrableOn := by
    filter_upwards [hX.drift_integrableOn, hY.drift_integrableOn] with ω hx hy
    exact hx.fun_add hy
  wiener := hX.wiener.add hβ hY.wiener
  ae_eq := by
    filter_upwards [hX.ae_eq, hY.ae_eq, hX.drift_integrableOn, hY.drift_integrableOn] with
      ω hx hy hbx hby r hr
    have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) T :=
      Icc_subset_Icc_right (by exact_mod_cast hr)
    rw [integral_add (hbx.mono_set hsub) (hby.mono_set hsub), hx r hr, hy r hr]
    ring

theorem ComplexBoundedItoRepOn.sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0}
    {X Y bX bY : ℝ≥0 → Ω → ℂ} {ΦX ΦY : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)}
    {IX IY : ℝ≥0 → Ω → ℂ}
    (hX : ComplexBoundedItoRepOn ℱ P β T X bX ΦX IX)
    (hY : ComplexBoundedItoRepOn ℱ P β T Y bY ΦY IY) :
    ComplexBoundedItoRepOn ℱ P β T
      (fun t ω ↦ X t ω - Y t ω) (fun s ω ↦ bX s ω - bY s ω)
      (fun s ω ↦ ΦX s ω - ΦY s ω) (fun t ω ↦ IX t ω - IY t ω) where
  stronglyAdapted t ht := (hX.stronglyAdapted t ht).sub (hY.stronglyAdapted t ht)
  continuousOn_path ω := (hX.continuousOn_path ω).sub (hY.continuousOn_path ω)
  bounded := by
    rcases hX.bounded with ⟨RX, hRX⟩
    rcases hY.bounded with ⟨RY, hRY⟩
    exact ⟨RX + RY, fun t ht ω ↦ (norm_sub_le _ _).trans (add_le_add (hRX t ht ω) (hRY t ht ω))⟩
  drift_integrableOn := by
    filter_upwards [hX.drift_integrableOn, hY.drift_integrableOn] with ω hx hy
    exact hx.fun_sub hy
  wiener := hX.wiener.sub hβ hY.wiener
  ae_eq := by
    filter_upwards [hX.ae_eq, hY.ae_eq, hX.drift_integrableOn, hY.drift_integrableOn] with
      ω hx hy hbx hby r hr
    have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) T :=
      Icc_subset_Icc_right (by exact_mod_cast hr)
    rw [integral_sub (hbx.mono_set hsub) (hby.mono_set hsub), hx r hr, hy r hr]
    ring

theorem ComplexBoundedItoRepOn.smul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (c : ℂ) {T : ℝ≥0}
    {X bX : ℝ≥0 → Ω → ℂ} {ΦX : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)} {IX : ℝ≥0 → Ω → ℂ}
    (hX : ComplexBoundedItoRepOn ℱ P β T X bX ΦX IX) :
    ComplexBoundedItoRepOn ℱ P β T
      (fun t ω ↦ c * X t ω) (fun s ω ↦ c * bX s ω)
      (fun s ω ↦ c • ΦX s ω) (fun t ω ↦ c * IX t ω) where
  stronglyAdapted t ht := stronglyMeasurable_const.mul (hX.stronglyAdapted t ht)
  continuousOn_path ω := continuousOn_const.mul (hX.continuousOn_path ω)
  bounded := by
    rcases hX.bounded with ⟨RX, hRX⟩
    exact ⟨‖c‖ * max RX 0, fun t ht ω ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hRX t ht ω).trans (le_max_left RX 0)) (norm_nonneg c)⟩
  drift_integrableOn := by
    filter_upwards [hX.drift_integrableOn] with ω hx
    exact hx.const_mul c
  wiener := hX.wiener.smul hβ c
  ae_eq := by
    filter_upwards [hX.ae_eq] with ω hx r hr
    rw [integral_const_mul, hx r hr]
    ring

theorem ComplexBoundedItoRepOn.finset_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0} (S : Finset ι)
    {X b : ι → ℝ≥0 → Ω → ℂ} {Φ : ι → ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)}
    {I : ι → ℝ≥0 → Ω → ℂ}
    (h : ∀ i ∈ S, ComplexBoundedItoRepOn ℱ P β T (X i) (b i) (Φ i) (I i)) :
    ComplexBoundedItoRepOn ℱ P β T
      (fun t ω ↦ ∑ i ∈ S, X i t ω) (fun s ω ↦ ∑ i ∈ S, b i s ω)
      (fun s ω ↦ ∑ i ∈ S, Φ i s ω) (fun t ω ↦ ∑ i ∈ S, I i t ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ComplexBoundedItoRepOn.zero hβ T
  | @insert a s ha ih =>
      have ha_rep := h a (Finset.mem_insert_self a s)
      have hs_rep := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
      have hadd := ha_rep.add hβ hs_rep
      simpa only [Finset.sum_insert ha] using hadd

private lemma sq_hilbertSchmidtNorm_add_le_toComplex (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] ℂ) :
    (Φ₁ + Φ₂).hilbertSchmidtNorm ^ 2 ≤
      2 * Φ₁.hilbertSchmidtNorm ^ 2 + 2 * Φ₂.hilbertSchmidtNorm ^ 2 := by
  have hsq (Φ : RealHSpace 0 →L[ℝ] ℂ) :
      Φ.hilbertSchmidtNorm ^ 2 = ∑' k : ℤ, ‖Φ (realFourierBasis k)‖ ^ 2 := by
    rw [ContinuousLinearMap.sq_hilbertSchmidtNorm Φ realFourierBasis]
    have he : Φ.hilbertSchmidtEnergy realFourierBasis =
        ∑' k : ℤ, ENNReal.ofReal (‖Φ (realFourierBasis k)‖ ^ 2) := by
      simp only [ContinuousLinearMap.hilbertSchmidtEnergy_def]
      exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [he, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact tsum_congr fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  rw [hsq (Φ₁ + Φ₂), hsq Φ₁, hsq Φ₂,
    ← (summable_sq_toComplex Φ₁).tsum_mul_left,
    ← (summable_sq_toComplex Φ₂).tsum_mul_left,
    ← ((summable_sq_toComplex Φ₁).mul_left 2).tsum_add ((summable_sq_toComplex Φ₂).mul_left 2)]
  refine (summable_sq_toComplex (Φ₁ + Φ₂)).tsum_le_tsum (fun k ↦ ?_)
    (((summable_sq_toComplex Φ₁).mul_left 2).add ((summable_sq_toComplex Φ₂).mul_left 2))
  have htri : ‖(Φ₁ + Φ₂) (realFourierBasis k)‖ ≤
      ‖Φ₁ (realFourierBasis k)‖ + ‖Φ₂ (realFourierBasis k)‖ := norm_add_le _ _
  have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖Φ₁ (realFourierBasis k)‖ - ‖Φ₂ (realFourierBasis k)‖)]

/-- Existence of the complex product Wiener integral $\int_0^t (X_s \Phi_{Y,s} + Y_s \Phi_{X,s})
\, dW_s$ for bounded progressive complex processes `X, Y`. -/
theorem exists_product_isComplexWienerIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0}
    {X Y bX bY : ℝ≥0 → Ω → ℂ} {ΦX ΦY : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)}
    {IX IY : ℝ≥0 → Ω → ℂ}
    (hX : ComplexBoundedItoRepOn ℱ P β T X bX ΦX IX)
    (hY : ComplexBoundedItoRepOn ℱ P β T Y bY ΦY IY) :
    ∃ IXY : ℝ≥0 → Ω → ℂ,
      IsComplexWienerIntegral ℱ P β T
        (fun s ω ↦ X s ω • ΦY s ω + Y s ω • ΦX s ω) IXY := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  rcases hX.bounded with ⟨RX, hRX⟩
  rcases hY.bounded with ⟨RY, hRY⟩
  let CX : ℝ := max RX 0
  let CY : ℝ := max RY 0
  have hCX : 0 ≤ CX := le_max_right RX 0
  have hCY : 0 ≤ CY := le_max_right RY 0
  let ΦXY : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ) :=
    fun s ω ↦ X s ω • ΦY s ω + Y s ω • ΦX s ω
  have hprog : IsStronglyProgressiveOn ℱ T ΦXY := fun t ht ↦
    ((hX.isStronglyProgressiveOn t ht).smul (hY.wiener.isStronglyProgressiveOn t ht)).add
      ((hY.isStronglyProgressiveOn t ht).smul (hX.wiener.isStronglyProgressiveOn t ht))
  have hpt_bd : ∀ s ≤ T, ∀ ω,
      (ΦXY s ω).hilbertSchmidtNorm ^ 2 ≤
        2 * CX ^ 2 * (ΦY s ω).hilbertSchmidtNorm ^ 2 +
          2 * CY ^ 2 * (ΦX s ω).hilbertSchmidtNorm ^ 2 := by
    intro s hs ω
    have h1 := sq_hilbertSchmidtNorm_add_le_toComplex (X s ω • ΦY s ω) (Y s ω • ΦX s ω)
    rw [hilbertSchmidtNorm_smul_complex, hilbertSchmidtNorm_smul_complex, mul_pow, mul_pow] at h1
    have hx : ‖X s ω‖ ^ 2 ≤ CX ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((hRX s hs ω).trans (le_max_left RX 0)) 2
    have hy : ‖Y s ω‖ ^ 2 ≤ CY ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((hRY s hs ω).trans (le_max_left RY 0)) 2
    have hm1 : 2 * (‖X s ω‖ ^ 2 * (ΦY s ω).hilbertSchmidtNorm ^ 2) ≤
        2 * CX ^ 2 * (ΦY s ω).hilbertSchmidtNorm ^ 2 := by
      nlinarith [sq_nonneg (ΦY s ω).hilbertSchmidtNorm]
    have hm2 : 2 * (‖Y s ω‖ ^ 2 * (ΦX s ω).hilbertSchmidtNorm ^ 2) ≤
        2 * CY ^ 2 * (ΦX s ω).hilbertSchmidtNorm ^ 2 := by
      nlinarith [sq_nonneg (ΦX s ω).hilbertSchmidtNorm]
    linarith
  have hX_cyl := hX.wiener.isCylindricalHSWienerIntegral hβ
  have hY_cyl := hY.wiener.isCylindricalHSWienerIntegral hβ
  have hsq_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ (ΦXY s ω).hilbertSchmidtNorm ^ 2) :=
    isStronglyProgressiveOn_hilbertSchmidtNorm_sq realFourierBasis hprog
      (fun _ _ _ ↦ isHilbertSchmidt_toComplex _)
  have hΦ_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (ΦXY s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) := by
    filter_upwards [hX_cyl.ae_integrableOn_hilbertSchmidtNorm_sq,
      hY_cyl.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hxω hyω
    refine ((hyω.const_mul (2 * CX ^ 2)).fun_add (hxω.const_mul (2 * CY ^ 2))).mono'
      (aestronglyMeasurable_eval_of_progressive hsq_prog ω) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) ω
  have hΦ_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (ΦXY s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have hsm := (hsq_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine ((hY_cyl.integrable_integral_hilbertSchmidtNorm_sq.const_mul (2 * CX ^ 2)).fun_add
      (hX_cyl.integrable_integral_hilbertSchmidtNorm_sq.const_mul (2 * CY ^ 2))).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [hΦ_ae, hX_cyl.ae_integrableOn_hilbertSchmidtNorm_sq,
      hY_cyl.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hxyω hxω hyω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    have hle := setIntegral_mono_on hxyω
      ((hyω.const_mul (2 * CX ^ 2)).fun_add (hxω.const_mul (2 * CY ^ 2)))
      measurableSet_Icc fun s hs ↦ hpt_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) ω
    rwa [integral_add (hyω.const_mul _) (hxω.const_mul _),
      integral_const_mul, integral_const_mul] at hle
  exact exists_isComplexWienerIntegral hβ hprog hΦ_ae hΦ_int

private lemma exists_real_pair_wiener {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0}
    {U V : ℝ≥0 → Ω → ℝ} {ΦU ΦV : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℝ)}
    {IU IV : ℝ≥0 → Ω → ℝ}
    (hU : HasContinuousSupMoment ℱ P T 2 U) (hV : HasContinuousSupMoment ℱ P T 2 V)
    (hU_bd : ∃ RU : ℝ, ∀ t ≤ T, ∀ ω, |U t ω| ≤ RU)
    (hV_bd : ∃ RV : ℝ, ∀ t ≤ T, ∀ ω, |V t ω| ≤ RV)
    (hIU : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T ΦU IU)
    (hIV : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T ΦV IV) :
    ∃ IUV : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun s ω ↦ U s ω • ΦV s ω + V s ω • ΦU s ω) IUV := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  rcases hU_bd with ⟨RU, hRU⟩
  rcases hV_bd with ⟨RV, hRV⟩
  let CU : ℝ := max RU 0
  let CV : ℝ := max RV 0
  let Ψ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℝ) := fun s ω ↦ U s ω • ΦV s ω + V s ω • ΦU s ω
  have hprog : IsStronglyProgressiveOn ℱ T Ψ :=
    (hU.isStronglyProgressiveOn.smul hIV.isStronglyProgressiveOn).add
      (hV.isStronglyProgressiveOn.smul hIU.isStronglyProgressiveOn)
  have hpt : ∀ s ≤ T, ∀ ω, (Ψ s ω).hilbertSchmidtNorm ^ 2 ≤
      2 * CU ^ 2 * (ΦV s ω).hilbertSchmidtNorm ^ 2 +
        2 * CV ^ 2 * (ΦU s ω).hilbertSchmidtNorm ^ 2 := by
    intro s hs ω
    rw [hilbertSchmidtNorm_toReal, hilbertSchmidtNorm_toReal, hilbertSchmidtNorm_toReal]
    have htri : ‖U s ω • ΦV s ω + V s ω • ΦU s ω‖ ≤
        |U s ω| * ‖ΦV s ω‖ + |V s ω| * ‖ΦU s ω‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (U s ω • ΦV s ω) (V s ω • ΦU s ω)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hu : |U s ω| ^ 2 ≤ CU ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) ((hRU s hs ω).trans (le_max_left RU 0)) 2
    have hv : |V s ω| ^ 2 ≤ CV ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) ((hRV s hs ω).trans (le_max_left RV 0)) 2
    have hm1 : 2 * (|U s ω| ^ 2 * ‖ΦV s ω‖ ^ 2) ≤ 2 * CU ^ 2 * ‖ΦV s ω‖ ^ 2 := by
      nlinarith [sq_nonneg ‖ΦV s ω‖]
    have hm2 : 2 * (|V s ω| ^ 2 * ‖ΦU s ω‖ ^ 2) ≤ 2 * CV ^ 2 * ‖ΦU s ω‖ ^ 2 := by
      nlinarith [sq_nonneg ‖ΦU s ω‖]
    nlinarith [sq_nonneg (|U s ω| * ‖ΦV s ω‖ - |V s ω| * ‖ΦU s ω‖)]
  have hsq_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ (Ψ s ω).hilbertSchmidtNorm ^ 2) :=
    isStronglyProgressiveOn_hilbertSchmidtNorm_sq realFourierBasis hprog
      (fun _ _ _ ↦ isHilbertSchmidt_toReal _)
  have h_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) := by
    filter_upwards [hIU.ae_integrableOn_hilbertSchmidtNorm_sq,
      hIV.ae_integrableOn_hilbertSchmidtNorm_sq] with ω huω hvω
    refine ((hvω.const_mul (2 * CU ^ 2)).fun_add (huω.const_mul (2 * CV ^ 2))).mono'
      (aestronglyMeasurable_eval_of_progressive hsq_prog ω) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) ω
  have h_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have hsm := (hsq_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine ((hIV.integrable_integral_hilbertSchmidtNorm_sq.const_mul (2 * CU ^ 2)).fun_add
      (hIU.integrable_integral_hilbertSchmidtNorm_sq.const_mul (2 * CV ^ 2))).mono'
      hsm.aestronglyMeasurable ?_
    filter_upwards [h_ae, hIU.ae_integrableOn_hilbertSchmidtNorm_sq,
      hIV.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω huω hvω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    have hle := setIntegral_mono_on hω
      ((hvω.const_mul (2 * CU ^ 2)).fun_add (huω.const_mul (2 * CV ^ 2)))
      measurableSet_Icc fun s hs ↦ hpt s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2) ω
    rwa [integral_add (hvω.const_mul _) (huω.const_mul _),
      integral_const_mul, integral_const_mul] at hle
  obtain ⟨IUV, hIUV, _, _, _⟩ := hβ.exists_isCylindricalHSWienerIntegral realFourierBasis T
    hprog (fun _ _ _ ↦ isHilbertSchmidt_toReal _) h_ae h_int
  exact ⟨IUV, hIUV⟩

private lemma integrableOn_mul_real_of_bounded {T : ℝ≥0} {x b : ℝ≥0 → ℝ}
    (hx_cont : ContinuousOn x (Iic T)) (R : ℝ) (hR : ∀ t ≤ T, |x t| ≤ R)
    (hb : IntegrableOn (fun s : ℝ ↦ b s.toNNReal) (Icc (0 : ℝ) T)) :
    IntegrableOn (fun s : ℝ ↦ x s.toNNReal * b s.toNNReal) (Icc (0 : ℝ) T) := by
  have hx_sm : AEStronglyMeasurable (fun s : ℝ ↦ x s.toNNReal)
      (volume.restrict (Icc (0 : ℝ) T)) :=
    (ContinuousOn.comp hx_cont (continuous_real_toNNReal.continuousOn (s := Icc (0 : ℝ) T))
      fun _ hs ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).aestronglyMeasurable measurableSet_Icc
  refine (hb.norm.const_mul (max R 0)).mono' (hx_sm.mul hb.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    ((hR s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans (le_max_left R 0))
    (abs_nonneg _)

private lemma integrableOn_hsCovarReal_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {Φ₁ Φ₂ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℝ)} {I₁ I₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T Φ₁ I₁)
    (h₂ : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T Φ₂ I₂) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ hsCovarReal (Φ₁ s.toNNReal ω) (Φ₂ s.toNNReal ω))
      (Icc (0 : ℝ) T) := by
  have hcov_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ hsCovarReal (Φ₁ s ω) (Φ₂ s ω)) :=
    fun t ht ↦ continuous_hsCovarReal.comp_stronglyMeasurable
      ((h₁.isStronglyProgressiveOn t ht).prodMk (h₂.isStronglyProgressiveOn t ht))
  filter_upwards [h₁.ae_integrableOn_hilbertSchmidtNorm_sq,
    h₂.ae_integrableOn_hilbertSchmidtNorm_sq] with ω h1ω h2ω
  refine ((h1ω.fun_add h2ω).const_mul (1 / 2 : ℝ)).mono'
    (aestronglyMeasurable_eval_of_progressive hcov_prog ω)
    ((ae_restrict_mem measurableSet_Icc).mono fun s _ ↦ ?_)
  rw [Real.norm_eq_abs]
  have hbd := abs_hsCovarReal_le (Φ₁ s.toNNReal ω) (Φ₂ s.toNNReal ω)
  rw [← hilbertSchmidtNorm_toReal, ← hilbertSchmidtNorm_toReal] at hbd
  nlinarith [sq_nonneg ((Φ₁ s.toNNReal ω).hilbertSchmidtNorm -
    (Φ₂ s.toNNReal ω).hilbertSchmidtNorm)]

/-- **Binary Complex Itô Product Rule (`ComplexBoundedItoRepOn.mul`)**: the pointwise product of two
bounded complex semimartingales on `[0, T]` is again a `ComplexBoundedItoRepOn`, with drift
$X b_Y + Y b_X + \operatorname{hsCovarComplex}(\Phi_X, \Phi_Y)$ and diffusion integrand
$X \bullet \Phi_Y + Y \bullet \Phi_X$. -/
theorem ComplexBoundedItoRepOn.mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0}
    {X Y bX bY : ℝ≥0 → Ω → ℂ} {ΦX ΦY : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)}
    {IX IY IXY : ℝ≥0 → Ω → ℂ}
    (hX : ComplexBoundedItoRepOn ℱ P β T X bX ΦX IX)
    (hY : ComplexBoundedItoRepOn ℱ P β T Y bY ΦY IY)
    (hIXY : IsComplexWienerIntegral ℱ P β T
      (fun s ω ↦ X s ω • ΦY s ω + Y s ω • ΦX s ω) IXY) :
    ComplexBoundedItoRepOn ℱ P β T
      (fun t ω ↦ X t ω * Y t ω)
      (fun s ω ↦ X s ω * bY s ω + Y s ω * bX s ω + hsCovarComplex (ΦX s ω) (ΦY s ω))
      (fun s ω ↦ X s ω • ΦY s ω + Y s ω • ΦX s ω)
      IXY := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  rcases hX.bounded with ⟨RX, hRX⟩
  rcases hY.bounded with ⟨RY, hRY⟩
  have hXY_bd : ∃ R : ℝ, ∀ t ≤ T, ∀ ω, ‖X t ω * Y t ω‖ ≤ R :=
    ⟨max RX 0 * max RY 0, fun t ht ω ↦ by
      rw [norm_mul]
      exact mul_le_mul ((hRX t ht ω).trans (le_max_left RX 0))
        ((hRY t ht ω).trans (le_max_left RY 0)) (norm_nonneg _) (le_max_right RX 0)⟩
  have hcov_ae := integrableOn_hsCovarComplex_ae hβ hX.wiener hY.wiener
  have hxbY_ae := hX.integrableOn_mul_drift hY.drift_integrableOn
  have hybX_ae := hY.integrableOn_mul_drift hX.drift_integrableOn
  have hbXY_ae : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
        hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω)) (Icc (0 : ℝ) T) := by
    filter_upwards [hxbY_ae, hybX_ae, hcov_ae] with ω h1 h2 h3
    exact (h1.fun_add h2).fun_add h3
  refine ⟨fun t ht ↦ (hX.stronglyAdapted t ht).mul (hY.stronglyAdapted t ht),
    fun ω ↦ (hX.continuousOn_path ω).mul (hY.continuousOn_path ω),
    hXY_bd, hbXY_ae, hIXY, ?_⟩
  -- Decompose into real and imaginary components
  let Xre : ℝ≥0 → Ω → ℝ := fun t ω ↦ (X t ω).re
  let Xim : ℝ≥0 → Ω → ℝ := fun t ω ↦ (X t ω).im
  let Yre : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Y t ω).re
  let Yim : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Y t ω).im
  have hXre_bd : ∀ t ≤ T, ∀ ω, |Xre t ω| ≤ RX :=
    fun t ht ω ↦ (Complex.abs_re_le_norm _).trans (hRX t ht ω)
  have hXim_bd : ∀ t ≤ T, ∀ ω, |Xim t ω| ≤ RX :=
    fun t ht ω ↦ (Complex.abs_im_le_norm _).trans (hRX t ht ω)
  have hYre_bd : ∀ t ≤ T, ∀ ω, |Yre t ω| ≤ RY :=
    fun t ht ω ↦ (Complex.abs_re_le_norm _).trans (hRY t ht ω)
  have hYim_bd : ∀ t ≤ T, ∀ ω, |Yim t ω| ≤ RY :=
    fun t ht ω ↦ (Complex.abs_im_le_norm _).trans (hRY t ht ω)
  have hXre_sup : HasContinuousSupMoment ℱ P T 2 Xre :=
    hasContinuousSupMoment_of_bounded_ito
      (fun t ht ↦ Complex.reCLM.continuous.comp_stronglyMeasurable (hX.stronglyAdapted t ht))
      (fun ω ↦ Complex.reCLM.continuous.comp_continuousOn (hX.continuousOn_path ω))
      ⟨RX, fun t ht ω ↦ by rw [Real.norm_eq_abs]; exact hXre_bd t ht ω⟩
  have hXim_sup : HasContinuousSupMoment ℱ P T 2 Xim :=
    hasContinuousSupMoment_of_bounded_ito
      (fun t ht ↦ Complex.imCLM.continuous.comp_stronglyMeasurable (hX.stronglyAdapted t ht))
      (fun ω ↦ Complex.imCLM.continuous.comp_continuousOn (hX.continuousOn_path ω))
      ⟨RX, fun t ht ω ↦ by rw [Real.norm_eq_abs]; exact hXim_bd t ht ω⟩
  have hYre_sup : HasContinuousSupMoment ℱ P T 2 Yre :=
    hasContinuousSupMoment_of_bounded_ito
      (fun t ht ↦ Complex.reCLM.continuous.comp_stronglyMeasurable (hY.stronglyAdapted t ht))
      (fun ω ↦ Complex.reCLM.continuous.comp_continuousOn (hY.continuousOn_path ω))
      ⟨RY, fun t ht ω ↦ by rw [Real.norm_eq_abs]; exact hYre_bd t ht ω⟩
  have hYim_sup : HasContinuousSupMoment ℱ P T 2 Yim :=
    hasContinuousSupMoment_of_bounded_ito
      (fun t ht ↦ Complex.imCLM.continuous.comp_stronglyMeasurable (hY.stronglyAdapted t ht))
      (fun ω ↦ Complex.imCLM.continuous.comp_continuousOn (hY.continuousOn_path ω))
      ⟨RY, fun t ht ω ↦ by rw [Real.norm_eq_abs]; exact hYim_bd t ht ω⟩
  have hbX_re : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (bX s.toNNReal ω).re) (Icc (0 : ℝ) T) :=
    hX.drift_integrableOn.mono fun _ hω ↦ Complex.reCLM.integrable_comp hω
  have hbX_im : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (bX s.toNNReal ω).im) (Icc (0 : ℝ) T) :=
    hX.drift_integrableOn.mono fun _ hω ↦ Complex.imCLM.integrable_comp hω
  have hbY_re : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (bY s.toNNReal ω).re) (Icc (0 : ℝ) T) :=
    hY.drift_integrableOn.mono fun _ hω ↦ Complex.reCLM.integrable_comp hω
  have hbY_im : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (bY s.toNNReal ω).im) (Icc (0 : ℝ) T) :=
    hY.drift_integrableOn.mono fun _ hω ↦ Complex.imCLM.integrable_comp hω
  have hrepX_re : ∀ᵐ ω ∂P, ∀ r ≤ T,
      Xre r ω = Xre 0 ω + (∫ s in Icc (0 : ℝ) r, (bX s.toNNReal ω).re) + (IX r ω).re := by
    filter_upwards [hX.ae_eq, hX.drift_integrableOn] with ω hx hbx r hr
    have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (by exact_mod_cast hr)
    have h1 := congrArg Complex.re (hx r hr)
    have hcomm : (∫ s in Icc (0 : ℝ) r, bX s.toNNReal ω).re =
        ∫ s in Icc (0 : ℝ) r, (bX s.toNNReal ω).re :=
      (Complex.reCLM.integral_comp_comm (hbx.mono_set hsub)).symm
    dsimp only [Xre]; simp only [Complex.add_re] at h1; linarith
  have hrepX_im : ∀ᵐ ω ∂P, ∀ r ≤ T,
      Xim r ω = Xim 0 ω + (∫ s in Icc (0 : ℝ) r, (bX s.toNNReal ω).im) + (IX r ω).im := by
    filter_upwards [hX.ae_eq, hX.drift_integrableOn] with ω hx hbx r hr
    have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (by exact_mod_cast hr)
    have h1 := congrArg Complex.im (hx r hr)
    have hcomm : (∫ s in Icc (0 : ℝ) r, bX s.toNNReal ω).im =
        ∫ s in Icc (0 : ℝ) r, (bX s.toNNReal ω).im :=
      (Complex.imCLM.integral_comp_comm (hbx.mono_set hsub)).symm
    dsimp only [Xim]; simp only [Complex.add_im] at h1; linarith
  have hrepY_re : ∀ᵐ ω ∂P, ∀ r ≤ T,
      Yre r ω = Yre 0 ω + (∫ s in Icc (0 : ℝ) r, (bY s.toNNReal ω).re) + (IY r ω).re := by
    filter_upwards [hY.ae_eq, hY.drift_integrableOn] with ω hy hby r hr
    have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (by exact_mod_cast hr)
    have h1 := congrArg Complex.re (hy r hr)
    have hcomm : (∫ s in Icc (0 : ℝ) r, bY s.toNNReal ω).re =
        ∫ s in Icc (0 : ℝ) r, (bY s.toNNReal ω).re :=
      (Complex.reCLM.integral_comp_comm (hby.mono_set hsub)).symm
    dsimp only [Yre]; simp only [Complex.add_re] at h1; linarith
  have hrepY_im : ∀ᵐ ω ∂P, ∀ r ≤ T,
      Yim r ω = Yim 0 ω + (∫ s in Icc (0 : ℝ) r, (bY s.toNNReal ω).im) + (IY r ω).im := by
    filter_upwards [hY.ae_eq, hY.drift_integrableOn] with ω hy hby r hr
    have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (by exact_mod_cast hr)
    have h1 := congrArg Complex.im (hy r hr)
    have hcomm : (∫ s in Icc (0 : ℝ) r, bY s.toNNReal ω).im =
        ∫ s in Icc (0 : ℝ) r, (bY s.toNNReal ω).im :=
      (Complex.imCLM.integral_comp_comm (hby.mono_set hsub)).symm
    dsimp only [Yim]; simp only [Complex.add_im] at h1; linarith
  obtain ⟨Irr, hIrr⟩ := exists_real_pair_wiener hβ hXre_sup hYre_sup
    ⟨RX, hXre_bd⟩ ⟨RY, hYre_bd⟩ hX.wiener.re hY.wiener.re
  obtain ⟨Iii, hIii⟩ := exists_real_pair_wiener hβ hXim_sup hYim_sup
    ⟨RX, hXim_bd⟩ ⟨RY, hYim_bd⟩ hX.wiener.im hY.wiener.im
  obtain ⟨Iri, hIri⟩ := exists_real_pair_wiener hβ hXre_sup hYim_sup
    ⟨RX, hXre_bd⟩ ⟨RY, hYim_bd⟩ hX.wiener.re hY.wiener.im
  obtain ⟨Iir, hIir⟩ := exists_real_pair_wiener hβ hXim_sup hYre_sup
    ⟨RX, hXim_bd⟩ ⟨RY, hYre_bd⟩ hX.wiener.im hY.wiener.re
  have hre_wiener_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, Irr t ω - Iii t ω = (IXY t ω).re := by
    have hcomb : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun s ω ↦ reProj (X s ω • ΦY s ω + Y s ω • ΦX s ω))
        (fun t ω ↦ Irr t ω - Iii t ω) := by
      refine (hIrr.wSub hβ hIii).congr_integrand fun s _ ω ↦ ?_
      ext f
      simp only [sub_apply, add_apply, smul_apply, reProj_apply, imProj_apply,
        Complex.add_re, Complex.mul_re, Xre, Xim, Yre, Yim, smul_eq_mul]
      ring
    exact hcomb.ae_forall_eq_of_ae_eq hβ hIXY.re
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  have him_wiener_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, Iri t ω + Iir t ω = (IXY t ω).im := by
    have hcomb : IsCylindricalHSWienerIntegral ℱ P β realFourierBasis T
        (fun s ω ↦ imProj (X s ω • ΦY s ω + Y s ω • ΦX s ω))
        (fun t ω ↦ Iri t ω + Iir t ω) := by
      refine (hIri.wAdd hβ hIir).congr_integrand fun s _ ω ↦ ?_
      ext f
      simp only [add_apply, smul_apply, reProj_apply, imProj_apply,
        Complex.add_im, Complex.mul_im, Xre, Xim, Yre, Yim, smul_eq_mul]
      ring
    exact hcomb.ae_forall_eq_of_ae_eq hβ hIXY.im
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  have hp_rr := real_ito_product_of_bounded
    (bX := fun s ω ↦ (bX s ω).re) (bY := fun s ω ↦ (bY s ω).re)
    hβ hXre_sup hYre_sup ⟨RX, hXre_bd⟩ ⟨RY, hYre_bd⟩
    hbX_re hbY_re hX.wiener.re hY.wiener.re hrepX_re hrepY_re hIrr
  have hp_ii := real_ito_product_of_bounded
    (bX := fun s ω ↦ (bX s ω).im) (bY := fun s ω ↦ (bY s ω).im)
    hβ hXim_sup hYim_sup ⟨RX, hXim_bd⟩ ⟨RY, hYim_bd⟩
    hbX_im hbY_im hX.wiener.im hY.wiener.im hrepX_im hrepY_im hIii
  have hp_ri := real_ito_product_of_bounded
    (bX := fun s ω ↦ (bX s ω).re) (bY := fun s ω ↦ (bY s ω).im)
    hβ hXre_sup hYim_sup ⟨RX, hXre_bd⟩ ⟨RY, hYim_bd⟩
    hbX_re hbY_im hX.wiener.re hY.wiener.im hrepX_re hrepY_im hIri
  have hp_ir := real_ito_product_of_bounded
    (bX := fun s ω ↦ (bX s ω).im) (bY := fun s ω ↦ (bY s ω).re)
    hβ hXim_sup hYre_sup ⟨RX, hXim_bd⟩ ⟨RY, hYre_bd⟩
    hbX_im hbY_re hX.wiener.im hY.wiener.re hrepX_im hrepY_re hIir
  have hc_rr := integrableOn_hsCovarReal_ae hX.wiener.re hY.wiener.re
  have hc_ii := integrableOn_hsCovarReal_ae hX.wiener.im hY.wiener.im
  have hc_ri := integrableOn_hsCovarReal_ae hX.wiener.re hY.wiener.im
  have hc_ir := integrableOn_hsCovarReal_ae hX.wiener.im hY.wiener.re
  filter_upwards [hp_rr, hp_ii, hp_ri, hp_ir, hre_wiener_eq, him_wiener_eq,
    hbXY_ae, hbX_re, hbX_im, hbY_re, hbY_im, hc_rr, hc_ii, hc_ri, hc_ir] with
    ω hrr hii hri hir hw_re hw_im hbxy hbx_re hbx_im hby_re hby_im
      hcrr hcii hcri hcir r hr
  have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (by exact_mod_cast hr)
  have hrr_r := hrr r hr
  have hii_r := hii r hr
  have hri_r := hri r hr
  have hir_r := hir r hr
  have hw_re_r := hw_re r hr
  have hw_im_r := hw_im r hr
  have hd_rr : IntegrableOn
      (fun s : ℝ ↦ Xre s.toNNReal ω * (bY s.toNNReal ω).re +
        Yre s.toNNReal ω * (bX s.toNNReal ω).re) (Icc (0 : ℝ) r) :=
    IntegrableOn.mono_set
      ((integrableOn_mul_real_of_bounded (b := fun s ↦ (bY s ω).re)
        (hXre_sup.continuousOn_path ω) RX (fun t ht ↦ hXre_bd t ht ω) hby_re).fun_add
        (integrableOn_mul_real_of_bounded (b := fun s ↦ (bX s ω).re)
          (hYre_sup.continuousOn_path ω) RY (fun t ht ↦ hYre_bd t ht ω) hbx_re))
      hsub
  have hd_ii : IntegrableOn
      (fun s : ℝ ↦ Xim s.toNNReal ω * (bY s.toNNReal ω).im +
        Yim s.toNNReal ω * (bX s.toNNReal ω).im) (Icc (0 : ℝ) r) :=
    IntegrableOn.mono_set
      ((integrableOn_mul_real_of_bounded (b := fun s ↦ (bY s ω).im)
        (hXim_sup.continuousOn_path ω) RX (fun t ht ↦ hXim_bd t ht ω) hby_im).fun_add
        (integrableOn_mul_real_of_bounded (b := fun s ↦ (bX s ω).im)
          (hYim_sup.continuousOn_path ω) RY (fun t ht ↦ hYim_bd t ht ω) hbx_im))
      hsub
  have hd_ri : IntegrableOn
      (fun s : ℝ ↦ Xre s.toNNReal ω * (bY s.toNNReal ω).im +
        Yim s.toNNReal ω * (bX s.toNNReal ω).re) (Icc (0 : ℝ) r) :=
    IntegrableOn.mono_set
      ((integrableOn_mul_real_of_bounded (b := fun s ↦ (bY s ω).im)
        (hXre_sup.continuousOn_path ω) RX (fun t ht ↦ hXre_bd t ht ω) hby_im).fun_add
        (integrableOn_mul_real_of_bounded (b := fun s ↦ (bX s ω).re)
          (hYim_sup.continuousOn_path ω) RY (fun t ht ↦ hYim_bd t ht ω) hbx_re))
      hsub
  have hd_ir : IntegrableOn
      (fun s : ℝ ↦ Xim s.toNNReal ω * (bY s.toNNReal ω).re +
        Yre s.toNNReal ω * (bX s.toNNReal ω).im) (Icc (0 : ℝ) r) :=
    IntegrableOn.mono_set
      ((integrableOn_mul_real_of_bounded (b := fun s ↦ (bY s ω).re)
        (hXim_sup.continuousOn_path ω) RX (fun t ht ↦ hXim_bd t ht ω) hby_re).fun_add
        (integrableOn_mul_real_of_bounded (b := fun s ↦ (bX s ω).im)
          (hYre_sup.continuousOn_path ω) RY (fun t ht ↦ hYre_bd t ht ω) hbx_im))
      hsub
  have hcrr_r := hcrr.mono_set hsub
  have hcii_r := hcii.mono_set hsub
  have hcri_r := hcri.mono_set hsub
  have hcir_r := hcir.mono_set hsub
  have hbxy_r := hbxy.mono_set hsub
  apply Complex.ext
  · have hcomm : (∫ s in Icc (0 : ℝ) r,
        (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
          hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω))).re =
        ∫ s in Icc (0 : ℝ) r,
          (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
            hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω)).re :=
      (Complex.reCLM.integral_comp_comm hbxy_r).symm
    have hpt_re : (fun s : ℝ ↦
        (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
          hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω)).re) =
        fun s : ℝ ↦
          ((Xre s.toNNReal ω * (bY s.toNNReal ω).re +
              Yre s.toNNReal ω * (bX s.toNNReal ω).re) -
            (Xim s.toNNReal ω * (bY s.toNNReal ω).im +
              Yim s.toNNReal ω * (bX s.toNNReal ω).im)) +
          (hsCovarReal (reProj (ΦX s.toNNReal ω)) (reProj (ΦY s.toNNReal ω)) -
            hsCovarReal (imProj (ΦX s.toNNReal ω)) (imProj (ΦY s.toNNReal ω))) := by
      funext s
      rw [hsCovarComplex_eq]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        zero_mul, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
        Xre, Xim, Yre, Yim]
      ring
    simp only [Complex.add_re, Complex.mul_re]
    rw [hcomm, hpt_re, integral_add (hd_rr.fun_sub hd_ii) (hcrr_r.fun_sub hcii_r),
      integral_sub hd_rr hd_ii, integral_sub hcrr_r hcii_r]
    dsimp only [Xre, Xim, Yre, Yim] at hrr_r hii_r ⊢
    linarith
  · have hcomm : (∫ s in Icc (0 : ℝ) r,
        (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
          hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω))).im =
        ∫ s in Icc (0 : ℝ) r,
          (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
            hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω)).im :=
      (Complex.imCLM.integral_comp_comm hbxy_r).symm
    have hpt_im : (fun s : ℝ ↦
        (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
          hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω)).im) =
        fun s : ℝ ↦
          ((Xre s.toNNReal ω * (bY s.toNNReal ω).im +
              Yim s.toNNReal ω * (bX s.toNNReal ω).re) +
            (Xim s.toNNReal ω * (bY s.toNNReal ω).re +
              Yre s.toNNReal ω * (bX s.toNNReal ω).im)) +
          (hsCovarReal (reProj (ΦX s.toNNReal ω)) (imProj (ΦY s.toNNReal ω)) +
            hsCovarReal (imProj (ΦX s.toNNReal ω)) (reProj (ΦY s.toNNReal ω))) := by
      funext s
      rw [hsCovarComplex_eq]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im,
        one_mul, Complex.ofReal_re, Complex.I_re, mul_zero, zero_add,
        Xre, Xim, Yre, Yim]
      ring
    simp only [Complex.add_im, Complex.mul_im]
    rw [hcomm, hpt_im, integral_add (hd_ri.fun_add hd_ir) (hcri_r.fun_add hcir_r),
      integral_add hd_ri hd_ir, integral_add hcri_r hcir_r]
    dsimp only [Xre, Xim, Yre, Yim] at hri_r hir_r ⊢
    linarith

/-! ### Section 2: Stochastic Integration by Parts for Modulated Products -/

/-- **Stochastic integration by parts for modulated bilinear products (`eq. (1.10)` / `Ito1a`)**:
for any nonzero integer modulation $\mu \ne 0$ and bounded complex semimartingales $X, Y$ on
`[0, T]`, rewrites $\int_0^t e^{i s \mu} X_s Y_s \, ds$ into boundary, drift, covariation, and
complex Wiener integral terms. -/
theorem complex_ito_ibp_prod2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0} {μ : ℤ} (hμ : μ ≠ 0)
    {X Y bX bY : ℝ≥0 → Ω → ℂ} {ΦX ΦY : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)}
    {IX IY : ℝ≥0 → Ω → ℂ}
    (hX : ComplexBoundedItoRepOn ℱ P β T X bX ΦX IX)
    (hY : ComplexBoundedItoRepOn ℱ P β T Y bY ΦY IY) :
    ∃ M : ℝ≥0 → Ω → ℂ,
      IsComplexWienerIntegral ℱ P β T
        (fun s ω ↦ (-(oscPhase (s : ℝ) μ / (Complex.I * (μ : ℂ)))) •
          (X s ω • ΦY s ω + Y s ω • ΦX s ω)) M ∧
      (∀ᵐ ω ∂P, IntegrableOn
        (fun s : ℝ ↦ oscPhase (s.toNNReal : ℝ) μ *
          (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
            hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω))) (Icc (0 : ℝ) T)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        ∫ s in Icc (0 : ℝ) t,
          oscPhase (s.toNNReal : ℝ) μ * (X s.toNNReal ω * Y s.toNNReal ω) =
        (oscPhase (t : ℝ) μ * (X t ω * Y t ω) - X 0 ω * Y 0 ω) / (Complex.I * (μ : ℂ)) -
        (1 / (Complex.I * (μ : ℂ))) *
          (∫ s in Icc (0 : ℝ) t,
            oscPhase (s.toNNReal : ℝ) μ *
              (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
                hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω))) +
        M t ω) := by
  have hIμ : Complex.I * (μ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hμ)
  obtain ⟨IXY, hIXY⟩ := exists_product_isComplexWienerIntegral hβ hX hY
  have hXY := hX.mul hβ hY hIXY
  have hE := ComplexBoundedItoRepOn.oscPhase_rep hβ T μ
  obtain ⟨IEXY, hIEXY⟩ := exists_product_isComplexWienerIntegral hβ hE hXY
  have hEXY := hE.mul hβ hXY hIEXY
  let c : ℂ := -(1 / (Complex.I * (μ : ℂ)))
  let M : ℝ≥0 → Ω → ℂ := fun t ω ↦ c * IEXY t ω
  have hM : IsComplexWienerIntegral ℱ P β T
      (fun s ω ↦ (-(oscPhase (s : ℝ) μ / (Complex.I * (μ : ℂ)))) •
        (X s ω • ΦY s ω + Y s ω • ΦX s ω)) M := by
    refine (hIEXY.smul hβ c).congr_integrand fun s _ ω ↦ ?_
    ext f
    change c * (oscPhase (s : ℝ) μ * ((X s ω • ΦY s ω + Y s ω • ΦX s ω) f) +
        (X s ω * Y s ω) * 0) = _
    simp only [c, smul_apply, add_apply, smul_eq_mul]
    ring
  have hEbXY_ae := hE.integrableOn_mul_drift
    (b := fun s ω ↦ X s ω * bY s ω + Y s ω * bX s ω + hsCovarComplex (ΦX s ω) (ΦY s ω))
    hXY.drift_integrableOn
  have hEXY_drift_ae : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ oscPhase (s.toNNReal : ℝ) μ * (X s.toNNReal ω * Y s.toNNReal ω))
      (Icc (0 : ℝ) T) := by
    refine Eventually.of_forall fun ω ↦ ?_
    exact (((continuous_oscPhase μ).comp
      (NNReal.continuous_coe.comp continuous_real_toNNReal)).continuousOn.mul
      ((hXY.continuousOn_path ω).comp (continuous_real_toNNReal.continuousOn (s := Icc (0 : ℝ) T))
        fun _ hs ↦ Real.toNNReal_le_iff_le_coe.2 hs.2)).integrableOn_Icc
  refine ⟨M, hM, hEbXY_ae, ?_⟩
  filter_upwards [hEXY.ae_eq, hEbXY_ae, hEXY_drift_ae] with ω heq hb1 hb2 t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (by exact_mod_cast ht)
  have heq_t := heq t ht
  simp only [NNReal.coe_zero, oscPhase_zero_time, one_mul, Pi.zero_apply,
    hsCovarComplex_zero_left, add_zero] at heq_t
  have hsplit : (∫ s in Icc (0 : ℝ) t,
      (oscPhase (s.toNNReal : ℝ) μ *
          (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
            hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω)) +
        X s.toNNReal ω * Y s.toNNReal ω * (Complex.I * (μ : ℂ) * oscPhase (s.toNNReal : ℝ) μ))) =
      (∫ s in Icc (0 : ℝ) t,
        oscPhase (s.toNNReal : ℝ) μ *
          (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
            hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω))) +
      (Complex.I * (μ : ℂ)) * ∫ s in Icc (0 : ℝ) t,
        oscPhase (s.toNNReal : ℝ) μ * (X s.toNNReal ω * Y s.toNNReal ω) := by
    have hrew : (fun s : ℝ ↦
        oscPhase (s.toNNReal : ℝ) μ *
            (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
              hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω)) +
          X s.toNNReal ω * Y s.toNNReal ω *
            (Complex.I * (μ : ℂ) * oscPhase (s.toNNReal : ℝ) μ)) =
        fun s : ℝ ↦
          oscPhase (s.toNNReal : ℝ) μ *
              (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
                hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω)) +
            (Complex.I * (μ : ℂ)) *
              (oscPhase (s.toNNReal : ℝ) μ * (X s.toNNReal ω * Y s.toNNReal ω)) := by
      funext s; ring
    rw [hrew, integral_add (hb1.mono_set hsub) ((hb2.mono_set hsub).const_mul _),
      integral_const_mul]
  rw [hsplit] at heq_t
  dsimp only [M, c]
  have hsolve : (Complex.I * (μ : ℂ)) *
      (∫ s in Icc (0 : ℝ) t, oscPhase (s.toNNReal : ℝ) μ * (X s.toNNReal ω * Y s.toNNReal ω)) =
      (oscPhase (t : ℝ) μ * (X t ω * Y t ω) - X 0 ω * Y 0 ω) -
      (∫ s in Icc (0 : ℝ) t,
        oscPhase (s.toNNReal : ℝ) μ *
          (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
            hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω))) -
      IEXY t ω := by
    linear_combination -heq_t
  calc ∫ s in Icc (0 : ℝ) t,
        oscPhase (s.toNNReal : ℝ) μ * (X s.toNNReal ω * Y s.toNNReal ω)
      = ((Complex.I * (μ : ℂ)) *
          ∫ s in Icc (0 : ℝ) t,
            oscPhase (s.toNNReal : ℝ) μ * (X s.toNNReal ω * Y s.toNNReal ω)) /
          (Complex.I * (μ : ℂ)) := (mul_div_cancel_left₀ _ hIμ).symm
    _ = _ := by rw [hsolve]; field_simp [hIμ]; ring

/-- **Stochastic integration by parts for modulated trilinear products (`eq. (3.15a)` / `NF2a`)**:
for any nonzero integer modulation $\mu \ne 0$ and bounded complex semimartingales $X, Y, Z$ on
`[0, T]`, rewrites $\int_0^t e^{i s \mu} X_s Y_s Z_s \, ds$ into boundary, three drift terms,
three pairwise covariation terms, and a complex Wiener integral. -/
theorem complex_ito_ibp_prod3 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0} {μ : ℤ} (hμ : μ ≠ 0)
    {X Y Z bX bY bZ : ℝ≥0 → Ω → ℂ}
    {ΦX ΦY ΦZ : ℝ≥0 → Ω → (RealHSpace 0 →L[ℝ] ℂ)}
    {IX IY IZ : ℝ≥0 → Ω → ℂ}
    (hX : ComplexBoundedItoRepOn ℱ P β T X bX ΦX IX)
    (hY : ComplexBoundedItoRepOn ℱ P β T Y bY ΦY IY)
    (hZ : ComplexBoundedItoRepOn ℱ P β T Z bZ ΦZ IZ) :
    ∃ M : ℝ≥0 → Ω → ℂ,
      IsComplexWienerIntegral ℱ P β T
        (fun s ω ↦ (-(oscPhase (s : ℝ) μ / (Complex.I * (μ : ℂ)))) •
          ((Y s ω * Z s ω) • ΦX s ω + (X s ω * Z s ω) • ΦY s ω +
            (X s ω * Y s ω) • ΦZ s ω)) M ∧
      (∀ᵐ ω ∂P, IntegrableOn
        (fun s : ℝ ↦ oscPhase (s.toNNReal : ℝ) μ *
          (Y s.toNNReal ω * Z s.toNNReal ω * bX s.toNNReal ω +
            X s.toNNReal ω * Z s.toNNReal ω * bY s.toNNReal ω +
            X s.toNNReal ω * Y s.toNNReal ω * bZ s.toNNReal ω +
            Z s.toNNReal ω * hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω) +
            Y s.toNNReal ω * hsCovarComplex (ΦX s.toNNReal ω) (ΦZ s.toNNReal ω) +
            X s.toNNReal ω * hsCovarComplex (ΦY s.toNNReal ω) (ΦZ s.toNNReal ω)))
        (Icc (0 : ℝ) T)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        ∫ s in Icc (0 : ℝ) t,
          oscPhase (s.toNNReal : ℝ) μ *
            (X s.toNNReal ω * Y s.toNNReal ω * Z s.toNNReal ω) =
        (oscPhase (t : ℝ) μ * (X t ω * Y t ω * Z t ω) -
          X 0 ω * Y 0 ω * Z 0 ω) / (Complex.I * (μ : ℂ)) -
        (1 / (Complex.I * (μ : ℂ))) *
          (∫ s in Icc (0 : ℝ) t,
            oscPhase (s.toNNReal : ℝ) μ *
              (Y s.toNNReal ω * Z s.toNNReal ω * bX s.toNNReal ω +
                X s.toNNReal ω * Z s.toNNReal ω * bY s.toNNReal ω +
                X s.toNNReal ω * Y s.toNNReal ω * bZ s.toNNReal ω +
                Z s.toNNReal ω * hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω) +
                Y s.toNNReal ω * hsCovarComplex (ΦX s.toNNReal ω) (ΦZ s.toNNReal ω) +
                X s.toNNReal ω * hsCovarComplex (ΦY s.toNNReal ω) (ΦZ s.toNNReal ω))) +
        M t ω) := by
  obtain ⟨IXY, hIXY⟩ := exists_product_isComplexWienerIntegral hβ hX hY
  have hXY := hX.mul hβ hY hIXY
  obtain ⟨M, hM_raw, hb_raw, heq_raw⟩ := complex_ito_ibp_prod2 hβ hμ hXY hZ
  have hM : IsComplexWienerIntegral ℱ P β T
      (fun s ω ↦ (-(oscPhase (s : ℝ) μ / (Complex.I * (μ : ℂ)))) •
        ((Y s ω * Z s ω) • ΦX s ω + (X s ω * Z s ω) • ΦY s ω +
          (X s ω * Y s ω) • ΦZ s ω)) M := by
    refine hM_raw.congr_integrand fun s _ ω ↦ ?_
    ext f
    simp only [smul_apply, add_apply, smul_eq_mul]
    ring
  have hdrift_eq : ∀ s : ℝ, ∀ ω : Ω,
      oscPhase (s.toNNReal : ℝ) μ *
        (X s.toNNReal ω * Y s.toNNReal ω * bZ s.toNNReal ω +
          Z s.toNNReal ω *
            (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
              hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω)) +
          hsCovarComplex
            (X s.toNNReal ω • ΦY s.toNNReal ω + Y s.toNNReal ω • ΦX s.toNNReal ω)
            (ΦZ s.toNNReal ω)) =
      oscPhase (s.toNNReal : ℝ) μ *
        (Y s.toNNReal ω * Z s.toNNReal ω * bX s.toNNReal ω +
          X s.toNNReal ω * Z s.toNNReal ω * bY s.toNNReal ω +
          X s.toNNReal ω * Y s.toNNReal ω * bZ s.toNNReal ω +
          Z s.toNNReal ω * hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω) +
          Y s.toNNReal ω * hsCovarComplex (ΦX s.toNNReal ω) (ΦZ s.toNNReal ω) +
          X s.toNNReal ω * hsCovarComplex (ΦY s.toNNReal ω) (ΦZ s.toNNReal ω)) := by
    intro s ω
    rw [hsCovarComplex_add_left, hsCovarComplex_smul_left, hsCovarComplex_smul_left]
    ring
  refine ⟨M, hM, hb_raw.mono fun ω hω ↦ hω.congr_fun (fun s _ ↦ hdrift_eq s ω) measurableSet_Icc,
    ?_⟩
  filter_upwards [heq_raw] with ω hω t ht
  have hcongr : (∫ s in Icc (0 : ℝ) t,
      oscPhase (s.toNNReal : ℝ) μ *
        (X s.toNNReal ω * Y s.toNNReal ω * bZ s.toNNReal ω +
          Z s.toNNReal ω *
            (X s.toNNReal ω * bY s.toNNReal ω + Y s.toNNReal ω * bX s.toNNReal ω +
              hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω)) +
          hsCovarComplex
            (X s.toNNReal ω • ΦY s.toNNReal ω + Y s.toNNReal ω • ΦX s.toNNReal ω)
            (ΦZ s.toNNReal ω))) =
      ∫ s in Icc (0 : ℝ) t,
        oscPhase (s.toNNReal : ℝ) μ *
          (Y s.toNNReal ω * Z s.toNNReal ω * bX s.toNNReal ω +
            X s.toNNReal ω * Z s.toNNReal ω * bY s.toNNReal ω +
            X s.toNNReal ω * Y s.toNNReal ω * bZ s.toNNReal ω +
            Z s.toNNReal ω * hsCovarComplex (ΦX s.toNNReal ω) (ΦY s.toNNReal ω) +
            Y s.toNNReal ω * hsCovarComplex (ΦX s.toNNReal ω) (ΦZ s.toNNReal ω) +
            X s.toNNReal ω * hsCovarComplex (ΦY s.toNNReal ω) (ΦZ s.toNNReal ω)) :=
    setIntegral_congr_fun measurableSet_Icc fun s _ ↦ hdrift_eq s ω
  have hht := hω t ht
  rw [hcongr] at hht
  exact hht

end ComplexBoundedIto

/-! ### Section 3: Duhamel–Interaction Mode Equivalence and Stopped Mode Itô Representation -/

section DuhamelInteraction

/-- Exact modewise algebraic identity connecting `opN1Coeff` on $\bm{v} = S(-r)v$ to the negative
Airy-shifted Fourier coefficient of $\mathbf{P}_M \partial_x(v^2)$ in $H^{-3/2-\varepsilon}_0$. -/
theorem opN1Coeff_eq_neg_airyPhase_mul_kdvNonlin {ε : ℝ} (hε : 0 < ε) (M : Option ℕ)
    (r : ℝ) (v : RealHSpaceZero 0) (n : ℤ) :
    opN1Coeff M r (airyGroupRealZero 0 (-r) v).coeff (airyGroupRealZero 0 (-r) v).coeff n =
      -airyPhase (-r) n *
        (modeProjRealZero (-(3 / 2 : ℝ) - ε) M (kdvNonlinRealZero hε v.1 v.1)).coeff n := by
  rw [opN1Coeff_def, coeff_modeProjRealZero, coeff_kdvNonlinRealZero, discreteConv]
  by_cases hin : inMode M n
  · simp only [hin, ↓reduceIte]
    have hterm : ∀ n₁ : ℤ,
        oscPhase r (modulation n n₁ (n - n₁)) *
          (airyGroupRealZero 0 (-r) v).coeff n₁ *
          (airyGroupRealZero 0 (-r) v).coeff (n - n₁) =
        airyPhase (-r) n * (v.coeff n₁ * v.coeff (n - n₁)) := by
      intro n₁
      rw [coeff_airyGroupRealZero, coeff_airyGroupRealZero]
      have hph : oscPhase r (modulation n n₁ (n - n₁)) *
          airyPhase (-r) n₁ * airyPhase (-r) (n - n₁) = airyPhase (-r) n := by
        rw [← oscPhase_cube_eq_airyPhase, ← oscPhase_cube_eq_airyPhase,
          ← oscPhase_cube_eq_airyPhase]
        simp only [oscPhase_def, modulation_def, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc oscPhase r (modulation n n₁ (n - n₁)) *
            (airyPhase (-r) n₁ * v.coeff n₁) *
            (airyPhase (-r) (n - n₁) * v.coeff (n - n₁))
          = (oscPhase r (modulation n n₁ (n - n₁)) *
              airyPhase (-r) n₁ * airyPhase (-r) (n - n₁)) *
              (v.coeff n₁ * v.coeff (n - n₁)) := by ring
        _ = airyPhase (-r) n * (v.coeff n₁ * v.coeff (n - n₁)) := by rw [hph]
    simp_rw [hterm]
    rw [tsum_mul_left]
    simp only [RealHSpaceZero.coeff]
    ring
  · simp [hin]

theorem continuous_kdvNonlinRealZero_sq {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun f : RealHSpaceZero 0 ↦ kdvNonlinRealZero hε f.1 f.1) := by
  have h1 := Metric.continuous_iff.1 (continuous_kdvNonlin_sq hε)
  rw [Metric.continuous_iff]
  intro f δ hδ
  obtain ⟨η, hη, hclose⟩ := h1 f.1.toSob δ hδ
  exact ⟨η, hη, fun g hfg ↦ hclose g.1.toSob hfg⟩

private lemma norm_modeProjRealZero_le (s : ℝ) (M : Option ℕ) (f : RealHSpaceZero s) :
    ‖modeProjRealZero s M f‖ ≤ ‖f‖ := by
  cases M with
  | none => rw [modeProjRealZero_none]
  | some m => rw [modeProjRealZero_some]; exact norm_dirichletProjRealZero_le m f

private lemma continuousOn_kdvNonlin_integrand {ε : ℝ} (hε : 0 < ε) (M : Option ℕ)
    {T : ℝ≥0} {u : ℝ≥0 → RealHSpaceZero 0} (hu : ContinuousOn u (Iic T)) (t : ℝ)
    {τ : ℝ≥0} (hτ : τ ≤ T) :
    ContinuousOn
      (fun r : ℝ ↦
        airyGroupRealZero (-(3 / 2 : ℝ) - ε) (t - r)
          (modeProjRealZero (-(3 / 2 : ℝ) - ε) M
            (kdvNonlinRealZero hε (u r.toNNReal).1 (u r.toNNReal).1)))
      (Icc (0 : ℝ) τ) := by
  let s_ε : ℝ := -(3 / 2 : ℝ) - ε
  have hu_r : ContinuousOn (fun r : ℝ ↦ u r.toNNReal) (Icc (0 : ℝ) τ) :=
    hu.comp (continuous_real_toNNReal.continuousOn (s := Icc (0 : ℝ) τ)) fun r hr ↦
      (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hτ
  have hkdv_c : ContinuousOn
      (fun r : ℝ ↦ kdvNonlinRealZero hε (u r.toNNReal).1 (u r.toNNReal).1)
      (Icc (0 : ℝ) τ) :=
    (continuous_kdvNonlinRealZero_sq hε).comp_continuousOn hu_r
  rw [Metric.continuousOn_iff] at hkdv_c ⊢
  intro r₀ hr₀ δ hδ
  obtain ⟨η₁, hη₁, hk_close⟩ := hkdv_c r₀ hr₀ (δ / 2) (half_pos hδ)
  let g₀ := modeProjRealZero s_ε M (kdvNonlinRealZero hε (u r₀.toNNReal).1 (u r₀.toNNReal).1)
  have hairy_c : Continuous (fun r : ℝ ↦ airyGroupS s_ε (t - r) g₀.toSob) :=
    (continuous_airyGroupS_apply s_ε g₀.toSob).comp (continuous_const.sub continuous_id)
  obtain ⟨η₂, hη₂, ha_close⟩ :=
    Metric.continuousAt_iff.1 hairy_c.continuousAt (δ / 2) (half_pos hδ)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun r hr hdist ↦ ?_⟩
  let g := modeProjRealZero s_ε M (kdvNonlinRealZero hε (u r.toNNReal).1 (u r.toNNReal).1)
  have hd1 : dist (airyGroupRealZero s_ε (t - r) g) (airyGroupRealZero s_ε (t - r) g₀) < δ / 2 := by
    rw [dist_eq_norm, ← map_sub, norm_airyGroupRealZero, ← map_sub]
    refine (norm_modeProjRealZero_le s_ε M _).trans_lt ?_
    simpa only [dist_eq_norm] using hk_close r hr (hdist.trans_le (min_le_left _ _))
  have hd2 : dist (airyGroupRealZero s_ε (t - r) g₀)
      (airyGroupRealZero s_ε (t - r₀) g₀) < δ / 2 := by
    exact ha_close (hdist.trans_le (min_le_right _ _))
  exact (dist_triangle _ (airyGroupRealZero s_ε (t - r) g₀) _).trans_lt
    ((add_lt_add hd1 hd2).trans_eq (add_halves δ))

theorem continuousOn_opN1Coeff_interaction {Ω : Type*} (M : Option ℕ) {T : ℝ≥0}
    {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T)) (ω : Ω) (n : ℤ) :
    ContinuousOn
      (fun r : ℝ ↦ opN1Coeff M (r.toNNReal : ℝ)
        (interactionRep u r.toNNReal ω).coeff (interactionRep u r.toNNReal ω).coeff n)
      (Icc (0 : ℝ) T) := by
  have hbase := continuousOn_kdvNonlin_integrand (ε := 1) zero_lt_one M (hu ω) 0 le_rfl
  let L := RealHSpaceZero.coeffCLM (-(3 / 2 : ℝ) - 1) n
  have hcL : ContinuousOn
      (fun r : ℝ ↦ -L (airyGroupRealZero (-(3 / 2 : ℝ) - 1) (0 - r)
        (modeProjRealZero (-(3 / 2 : ℝ) - 1) M
          (kdvNonlinRealZero zero_lt_one (u r.toNNReal ω).1 (u r.toNNReal ω).1))))
      (Icc (0 : ℝ) T) :=
    (L.continuous.comp_continuousOn hbase).neg
  refine hcL.congr fun r hr ↦ ?_
  have hr_nn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1
  rw [interactionRep_apply, hr_nn, opN1Coeff_eq_neg_airyPhase_mul_kdvNonlin zero_lt_one M r]
  dsimp only [L]
  rw [RealHSpaceZero.coeffCLM_apply, coeff_airyGroupRealZero, zero_sub, neg_mul]

/-- **Pathwise equivalence between the Duhamel formulation in $H^{-3/2-\varepsilon}_0(\mathbb{T})$
and the modewise interaction equation (`eqs. (1.2)` ↔ `(3.3)`)** on `[0, τ]` (`τ ≤ T`). -/
theorem isSKdVMildSolOn_iff_interaction_coeff {Ω : Type*} (M : Option ℕ) {T τ : ℝ≥0}
    (hτ : τ ≤ T) (u₀ : RealHSpaceZero 0) (Ψ u : ℝ≥0 → Ω → RealHSpaceZero 0) (ω : Ω)
    (hu : ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T)) :
    IsSKdVMildSolOn M τ u₀ Ψ u ω ↔
      ∀ (n : ℤ) (t : ℝ≥0), t ≤ τ →
        (interactionRep u t ω).coeff n =
          u₀.coeff n +
            (∫ r in Icc (0 : ℝ) t,
              opN1Coeff M (r.toNNReal : ℝ)
                (interactionRep u r.toNNReal ω).coeff
                (interactionRep u r.toNNReal ω).coeff n) +
            (interactionRep Ψ t ω).coeff n := by
  rw [isSKdVMildSolOn_iff]
  have hmode_eq : ∀ {ε : ℝ} (hε : 0 < ε) (n : ℤ) (t : ℝ≥0) (_ : t ≤ τ),
      airyPhase (-(t : ℝ)) n *
        ((∫ r in Icc (0 : ℝ) t,
          airyGroupRealZero (-(3 / 2 : ℝ) - ε) ((t : ℝ) - r)
            (modeProjRealZero (-(3 / 2 : ℝ) - ε) M
              (kdvNonlinRealZero hε (u r.toNNReal ω).1 (u r.toNNReal ω).1)))).coeff n =
      -(∫ r in Icc (0 : ℝ) t,
          opN1Coeff M (r.toNNReal : ℝ)
            (interactionRep u r.toNNReal ω).coeff
            (interactionRep u r.toNNReal ω).coeff n) := by
    intro ε hε n t ht
    let s_ε := -(3 / 2 : ℝ) - ε
    let L := RealHSpaceZero.coeffCLM s_ε n
    have hint_g : IntegrableOn
        (fun r : ℝ ↦ airyGroupRealZero s_ε ((t : ℝ) - r)
          (modeProjRealZero s_ε M
            (kdvNonlinRealZero hε (u r.toNNReal ω).1 (u r.toNNReal ω).1)))
        (Icc (0 : ℝ) t) :=
      (continuousOn_kdvNonlin_integrand hε M hu (t : ℝ) (ht.trans hτ)).integrableOn_Icc
    have hcomm : ((∫ r in Icc (0 : ℝ) t,
        airyGroupRealZero s_ε ((t : ℝ) - r)
          (modeProjRealZero s_ε M
            (kdvNonlinRealZero hε (u r.toNNReal ω).1 (u r.toNNReal ω).1)))).coeff n =
        ∫ r in Icc (0 : ℝ) t,
          (airyGroupRealZero s_ε ((t : ℝ) - r)
            (modeProjRealZero s_ε M
              (kdvNonlinRealZero hε (u r.toNNReal ω).1 (u r.toNNReal ω).1))).coeff n := by
      simpa only [L, RealHSpaceZero.coeffCLM_apply] using (L.integral_comp_comm hint_g).symm
    change airyPhase (-(t : ℝ)) n *
        ((∫ r in Icc (0 : ℝ) t,
          airyGroupRealZero s_ε ((t : ℝ) - r)
            (modeProjRealZero s_ε M
              (kdvNonlinRealZero hε (u r.toNNReal ω).1 (u r.toNNReal ω).1)))).coeff n = _
    rw [hcomm, ← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
    have hr_nn : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1
    rw [interactionRep_apply, hr_nn, opN1Coeff_eq_neg_airyPhase_mul_kdvNonlin hε M r,
      coeff_airyGroupRealZero]
    have hph : airyPhase (-(t : ℝ)) n * airyPhase ((t : ℝ) - r) n = airyPhase (-r) n := by
      rw [← airyPhase_add_time]; congr 1; ring
    rw [← mul_assoc, hph]; ring
  constructor
  · intro hsol n t ht
    have h1 := hsol 1 zero_lt_one t ht
    have hc := congrArg (fun f : RealHSpaceZero (-(3 / 2 : ℝ) - 1) ↦
      airyPhase (-(t : ℝ)) n * f.coeff n) h1
    have hmul_lhs : airyPhase (-(t : ℝ)) n *
        (zeroMeanSobolevInclusion (show -(3 / 2 : ℝ) - 1 ≤ 0 by linarith) (u t ω)).coeff n =
        (interactionRep u t ω).coeff n := by
      rw [coeff_zeroMeanSobolevInclusion, interactionRep_apply, coeff_airyGroupRealZero]
    have hmul_u0 : airyPhase (-(t : ℝ)) n *
        (airyGroupRealZero (-(3 / 2 : ℝ) - 1) (t : ℝ)
          (zeroMeanSobolevInclusion (show -(3 / 2 : ℝ) - 1 ≤ 0 by linarith) u₀)).coeff n =
        u₀.coeff n := by
      rw [coeff_airyGroupRealZero, coeff_zeroMeanSobolevInclusion, ← mul_assoc,
        ← airyPhase_add_time, neg_add_cancel, airyPhase_zero_time, one_mul]
    have hmul_psi : airyPhase (-(t : ℝ)) n *
        (zeroMeanSobolevInclusion (show -(3 / 2 : ℝ) - 1 ≤ 0 by linarith) (Ψ t ω)).coeff n =
        (interactionRep Ψ t ω).coeff n := by
      rw [coeff_zeroMeanSobolevInclusion, interactionRep_apply, coeff_airyGroupRealZero]
    rw [RealHSpaceZero.coeff_add, RealHSpaceZero.coeff_sub, mul_add, mul_sub,
      hmul_lhs, hmul_u0, hmul_psi, hmode_eq zero_lt_one n t ht] at hc
    linear_combination hc
  · intro hcoeff ε hε t ht
    apply Subtype.ext; apply RealHSpace.ext; apply TauCeti.CircleSobolev.ext; funext n
    change (zeroMeanSobolevInclusion _ (u t ω)).coeff n =
      (_ - _ + zeroMeanSobolevInclusion _ (Ψ t ω)).coeff n
    rw [RealHSpaceZero.coeff_add, RealHSpaceZero.coeff_sub,
      coeff_zeroMeanSobolevInclusion, coeff_airyGroupRealZero,
      coeff_zeroMeanSobolevInclusion, coeff_zeroMeanSobolevInclusion]
    have hn := hcoeff n t ht
    have hmn := congrArg (fun z : ℂ ↦ airyPhase (t : ℝ) n * z) hn
    have hcancel (z : ℂ) : airyPhase (t : ℝ) n * (airyPhase (-(t : ℝ)) n * z) = z := by
      rw [← mul_assoc, ← airyPhase_add_time, add_neg_cancel, airyPhase_zero_time, one_mul]
    have hlhs : airyPhase (t : ℝ) n * (interactionRep u t ω).coeff n = (u t ω).coeff n := by
      rw [interactionRep_apply, coeff_airyGroupRealZero, hcancel]
    have hpsi : airyPhase (t : ℝ) n * (interactionRep Ψ t ω).coeff n = (Ψ t ω).coeff n := by
      rw [interactionRep_apply, coeff_airyGroupRealZero, hcancel]
    have hint_eq : airyPhase (t : ℝ) n *
        (∫ r in Icc (0 : ℝ) t,
          opN1Coeff M (r.toNNReal : ℝ)
            (interactionRep u r.toNNReal ω).coeff
            (interactionRep u r.toNNReal ω).coeff n) =
        -((∫ r in Icc (0 : ℝ) t,
          airyGroupRealZero (-(3 / 2 : ℝ) - ε) ((t : ℝ) - r)
            (modeProjRealZero (-(3 / 2 : ℝ) - ε) M
              (kdvNonlinRealZero hε (u r.toNNReal ω).1 (u r.toNNReal ω).1)))).coeff n := by
      rw [← hcancel (((∫ r in Icc (0 : ℝ) t,
          airyGroupRealZero (-(3 / 2 : ℝ) - ε) ((t : ℝ) - r)
            (modeProjRealZero (-(3 / 2 : ℝ) - ε) M
              (kdvNonlinRealZero hε (u r.toNNReal ω).1 (u r.toNNReal ω).1)))).coeff n),
        hmode_eq hε n t ht]
      ring
    rw [mul_add, mul_add, hlhs, hpsi, hint_eq] at hmn
    linear_combination hmn

private lemma measurable_min_stop_local {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T t : ℝ≥0} (ht : t ≤ T)
    {τ : Ω → ℝ≥0} (hτ_stop : ∀ s ≤ T, MeasurableSet[ℱ s] {ω | τ ω ≤ s}) :
    @Measurable Ω ℝ≥0 (ℱ t) _ (fun ω ↦ min t (τ ω)) := by
  have hgen : (inferInstance : MeasurableSpace ℝ≥0) =
      MeasurableSpace.generateFrom (Set.range Set.Iic) :=
    (BorelSpace.measurable_eq (α := ℝ≥0)).trans (borel_eq_generateFrom_Iic ℝ≥0)
  have hm_eq : @Measurable Ω ℝ≥0 (ℱ t) inferInstance (fun ω ↦ min t (τ ω)) =
      @Measurable Ω ℝ≥0 (ℱ t) (MeasurableSpace.generateFrom (Set.range Set.Iic))
        (fun ω ↦ min t (τ ω)) := by rw [hgen]
  rw [hm_eq]
  refine @measurable_generateFrom Ω ℝ≥0 (ℱ t) _ (fun ω ↦ min t (τ ω)) ?_
  rintro _ ⟨r, rfl⟩
  by_cases htr : t ≤ r
  · have heq : (fun ω ↦ min t (τ ω)) ⁻¹' Iic r = univ :=
      eq_univ_of_forall fun ω ↦ (min_le_left t (τ ω)).trans htr
    rw [heq]; exact MeasurableSet.univ
  · have hrt : r < t := lt_of_not_ge htr
    have heq : (fun ω ↦ min t (τ ω)) ⁻¹' Iic r = {ω | τ ω ≤ r} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq, min_le_iff]
      exact ⟨fun h ↦ h.resolve_left htr, Or.inr⟩
    rw [heq]
    exact ℱ.mono hrt.le _ (hτ_stop r (hrt.le.trans ht))

/-- **Stopped Fourier-mode `ComplexBoundedItoRepOn` for any stopped SKdV solution**
(`Section 3.1` / `Section 5.1`): if $u$ solves the `M`-projected SKdV Duhamel equation on
`[0, τ]` (`τ ≤ T`) with $\|u(t \wedge \tau)\|_{L^2} \le R$, then for every Fourier mode $n \in
\mathbb{Z}$, $t \mapsto \widehat{\bm{u}}(t \wedge \tau, n)$ is a `ComplexBoundedItoRepOn` on
`[0, T]`. -/
theorem stopped_interaction_mode_complexBoundedItoRepOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℤ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (M : Option ℕ) {T : ℝ≥0} {R : ℝ}
    (u₀ : RealHSpaceZero 0)
    {Φ : RealHSpace 0 →L[ℝ] RealHSpaceZero 0}
    {Ψinter : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hΨ : IsStochConvInterZero ℱ P β 0 Φ T Ψinter)
    {u : ℝ≥0 → Ω → RealHSpaceZero 0}
    (hu_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (u t))
    (hu_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ u t ω) (Iic T))
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ T)
    (hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t})
    (hu_bd : ∀ t ≤ T, ∀ ω, ‖u (min t (τ ω)) ω‖ ≤ R)
    (hu_sol : ∀ᵐ ω ∂P, IsSKdVMildSolOn M (τ ω) u₀ (stochConvZeroOfInter 0 Ψinter) u ω)
    (n : ℤ) :
    ComplexBoundedItoRepOn ℱ P β T
      (fun t ω ↦ (interactionRep u (min t (τ ω)) ω).coeff n)
      (fun s ω ↦ if s ≤ τ ω then
        opN1Coeff M (s : ℝ) (interactionRep u s ω).coeff (interactionRep u s ω).coeff n
        else 0)
      (fun s ω ↦ if s ≤ τ ω then
        (modeEvalRealCLM 0 (s : ℝ) n).comp (zeroMeanInclusion 0 ∘L Φ) else 0)
      (fun t ω ↦ (Ψinter (min t (τ ω)) ω).coeff n) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let v : ℝ≥0 → Ω → RealHSpaceZero 0 := interactionRep u
  let Ln : RealHSpaceZero 0 →L[ℝ] ℂ := RealHSpaceZero.coeffCLM 0 n
  have hLn_apply : ∀ x : RealHSpaceZero 0, Ln x = x.coeff n :=
    RealHSpaceZero.coeffCLM_apply n
  let vn : ℝ≥0 → Ω → ℂ := fun t ω ↦ (v t ω).coeff n
  have hvn_eq : ∀ t ω, vn t ω = airyPhase (-(t : ℝ)) n * Ln (u t ω) := fun t ω ↦ by
    dsimp only [vn, v]
    rw [interactionRep_apply, coeff_airyGroupRealZero, hLn_apply]
  have hvn_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (vn t) := fun t ht ↦ by
    have heq : vn t = fun ω ↦ airyPhase (-(t : ℝ)) n * Ln (u t ω) := funext (hvn_eq t)
    rw [heq]
    exact (Ln.continuous.comp_stronglyMeasurable (hu_adapt t ht)).const_mul _
  have hvn_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ vn t ω) (Iic T) := fun ω ↦ by
    have hph : Continuous (fun t : ℝ≥0 ↦ airyPhase (-(t : ℝ)) n) := by
      have heq : (fun t : ℝ≥0 ↦ airyPhase (-(t : ℝ)) n) =
          fun t : ℝ≥0 ↦ oscPhase (-(t : ℝ)) (n ^ 3) := by
        funext t; exact (oscPhase_cube_eq_airyPhase (-(t : ℝ)) n).symm
      rw [heq]
      exact (continuous_oscPhase (n ^ 3)).comp NNReal.continuous_coe.neg
    refine (hph.continuousOn.mul (Ln.continuous.comp_continuousOn (hu_cont ω))).congr fun t _ ↦ ?_
    exact hvn_eq t ω
  have hcoeff_norm_le : ∀ x : RealHSpaceZero 0, ‖x.coeff n‖ ≤ ‖x‖ := fun x ↦ by
    have hsq : ‖x.coeff n‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hle := (RealHSpace.hasSum_norm_sq x.1).summable.le_tsum n
        fun _ _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (sq_nonneg _)
      rw [(RealHSpace.hasSum_norm_sq x.1).tsum_eq] at hle
      simpa [TauCeti.CircleSobolev.weight_zero_left, RealHSpaceZero.coeff] using hle
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  have hbd_Xn : ∃ C : ℝ, ∀ t ≤ T, ∀ ω, ‖(v (min t (τ ω)) ω).coeff n‖ ≤ C := by
    refine ⟨R, fun t ht ω ↦ ?_⟩
    have h2 : ‖v (min t (τ ω)) ω‖ = ‖u (min t (τ ω)) ω‖ := by
      dsimp only [v]; rw [interactionRep_apply, norm_airyGroupRealZero]
    exact (hcoeff_norm_le _).trans (h2.trans_le (hu_bd t ht ω))
  let vn_re_clamp : ℝ≥0 → Ω → ℝ := fun t ω ↦ clampBall (max R 0) (vn t ω).re
  let vn_im_clamp : ℝ≥0 → Ω → ℝ := fun t ω ↦ clampBall (max R 0) (vn t ω).im
  have hre_prog : IsStronglyProgressiveOn ℱ T vn_re_clamp :=
    (hasContinuousSupMoment_of_bounded_ito (P := P)
      (fun t ht ↦ (continuous_clampBall (le_max_right R 0)).comp_stronglyMeasurable
        (Complex.continuous_re.comp_stronglyMeasurable (hvn_adapt t ht)))
      (fun ω ↦ (continuous_clampBall (le_max_right R 0)).comp_continuousOn
        (Complex.continuous_re.comp_continuousOn (hvn_cont ω)))
      ⟨max R 0, fun t _ ω ↦
        norm_clampBall_le (le_max_right R 0) (vn t ω).re⟩).isStronglyProgressiveOn
  have him_prog : IsStronglyProgressiveOn ℱ T vn_im_clamp :=
    (hasContinuousSupMoment_of_bounded_ito (P := P)
      (fun t ht ↦ (continuous_clampBall (le_max_right R 0)).comp_stronglyMeasurable
        (Complex.continuous_im.comp_stronglyMeasurable (hvn_adapt t ht)))
      (fun ω ↦ (continuous_clampBall (le_max_right R 0)).comp_continuousOn
        (Complex.continuous_im.comp_continuousOn (hvn_cont ω)))
      ⟨max R 0, fun t _ ω ↦
        norm_clampBall_le (le_max_right R 0) (vn t ω).im⟩).isStronglyProgressiveOn
  let vn_clamp : ℝ≥0 → Ω → ℂ :=
    fun t ω ↦ (vn_re_clamp t ω : ℂ) + Complex.I * (vn_im_clamp t ω : ℂ)
  have hvn_clamp_prog : IsStronglyProgressiveOn ℱ T vn_clamp := fun t ht ↦
    (Complex.continuous_ofReal.comp_stronglyMeasurable (hre_prog t ht)).add
      ((Complex.continuous_ofReal.comp_stronglyMeasurable (him_prog t ht)).const_mul Complex.I)
  have hadapt_Xn : ∀ t ≤ T,
      StronglyMeasurable[ℱ t] (fun ω ↦ (v (min t (τ ω)) ω).coeff n) := by
    intro t ht
    have hm_pair : @Measurable Ω (Iic t × Ω) (ℱ t)
        (Subtype.instMeasurableSpace.prod (ℱ t))
        (fun ω ↦ (⟨min t (τ ω), min_le_left t (τ ω)⟩, ω)) :=
      ((measurable_min_stop_local ht hτ_stop).subtype_mk).prodMk (@measurable_id Ω (ℱ t))
    have hsm := (hvn_clamp_prog t ht).comp_measurable hm_pair
    have heq : (fun ω ↦ (v (min t (τ ω)) ω).coeff n) =
        ((fun p : Iic t × Ω ↦ vn_clamp p.1 p.2) ∘
          fun ω ↦ (⟨min t (τ ω), min_le_left t (τ ω)⟩, ω)) := by
      funext ω
      dsimp only [Function.comp_apply, vn_clamp, vn_re_clamp, vn_im_clamp, vn]
      have hnorm : ‖(v (min t (τ ω)) ω).coeff n‖ ≤ max R 0 := by
        have h2 : ‖v (min t (τ ω)) ω‖ = ‖u (min t (τ ω)) ω‖ := by
          dsimp only [v]; rw [interactionRep_apply, norm_airyGroupRealZero]
        exact ((hcoeff_norm_le _).trans (h2.trans_le (hu_bd t ht ω))).trans (le_max_left R 0)
      have hre : ‖((v (min t (τ ω)) ω).coeff n).re‖ ≤ max R 0 := by
        rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans hnorm
      have him : ‖((v (min t (τ ω)) ω).coeff n).im‖ ≤ max R 0 := by
        rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans hnorm
      rw [clampBall_def, clampBall_def]
      simp only [hre, him, ↓reduceIte]
      rw [mul_comm Complex.I _, Complex.re_add_im]
    rw [heq]
    exact hsm
  have hcont_Xn : ∀ ω,
      ContinuousOn (fun t : ℝ≥0 ↦ (v (min t (τ ω)) ω).coeff n) (Iic T) := by
    intro ω
    have hmin_c : ContinuousOn (fun t : ℝ≥0 ↦ min t (τ ω)) (Iic T) :=
      (continuous_id.min continuous_const).continuousOn
    exact (hvn_cont ω).comp hmin_c fun t _ ↦ (min_le_right t (τ ω)).trans (hτ_le ω)
  have hdrift_int : ∀ᵐ ω ∂P, IntegrableOn
      (fun s : ℝ ↦ if s.toNNReal ≤ τ ω then
        opN1Coeff M (s.toNNReal : ℝ) (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n
        else 0) (Icc (0 : ℝ) T) := by
    refine Eventually.of_forall fun ω ↦ ?_
    let g : ℝ → ℂ := fun s ↦ opN1Coeff M (s.toNNReal : ℝ)
      (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n
    have hg_int : IntegrableOn g (Icc (0 : ℝ) T) :=
      (continuousOn_opN1Coeff_interaction M hu_cont ω n).integrableOn_Icc
    exact (hg_int.indicator (t := Icc (0 : ℝ) (τ ω : ℝ)) measurableSet_Icc).congr_fun
      (fun s (hs : s ∈ Icc (0 : ℝ) T) ↦ by
        by_cases hle : s.toNNReal ≤ τ ω
        · have hmem : s ∈ Icc (0 : ℝ) (τ ω : ℝ) :=
            ⟨hs.1, Real.toNNReal_le_iff_le_coe.1 hle⟩
          simp only [hle, ↓reduceIte]
          exact Set.indicator_of_mem hmem g
        · have hnot : s ∉ Icc (0 : ℝ) (τ ω : ℝ) :=
            fun hm ↦ hle (Real.toNNReal_le_iff_le_coe.2 hm.2)
          simp only [hle, ↓reduceIte]
          exact Set.indicator_of_notMem hnot g)
      measurableSet_Icc
  have hwiener_full : IsComplexWienerIntegral ℱ P β T
      (fun s _ ↦ (modeEvalRealCLM 0 (s : ℝ) n).comp (zeroMeanInclusion 0 ∘L Φ))
      (fun t ω ↦ (Ψinter t ω).coeff n) := by
    rw [isComplexWienerIntegral_iff_cylindrical hβ]
    have hΨ_cyl := isStochConvInterZero_iff.1 hΨ
    have hLn_fn : (fun t ω ↦ (Ψinter t ω).coeff n) = fun t ω ↦ Ln (Ψinter t ω) := by
      funext t ω; exact (hLn_apply _).symm
    rw [hLn_fn]
    refine (hΨ_cyl.comp_left hβ Ln).congr_integrand fun s _ _ ↦ ?_
    ext f
    dsimp only [Ln]
    rw [ContinuousLinearMap.comp_apply, RealHSpaceZero.coeffCLM_apply,
      airyNoiseIntegrandZero_apply, coeff_airyGroupRealZero]
    simp only [ContinuousLinearMap.comp_apply, modeEvalRealCLM_apply,
      zeroMeanInclusion_apply, RealHSpaceZero.coeff]
  have hwiener_stop : IsComplexWienerIntegral ℱ P β T
      (fun s ω ↦ if s ≤ τ ω then
        (modeEvalRealCLM 0 (s : ℝ) n).comp (zeroMeanInclusion 0 ∘L Φ) else 0)
      (fun t ω ↦ (Ψinter (min t (τ ω)) ω).coeff n) :=
    hwiener_full.stopped hβ hτ_le hτ_stop
  refine ⟨hadapt_Xn, hcont_Xn, hbd_Xn, hdrift_int, hwiener_stop, ?_⟩
  filter_upwards [hu_sol] with ω hsol r hr
  have hmode := (isSKdVMildSolOn_iff_interaction_coeff M (hτ_le ω) u₀
    (stochConvZeroOfInter 0 Ψinter) u ω (hu_cont ω)).1 hsol n (min r (τ ω))
    (min_le_right r (τ ω))
  have h0_eq : (v (min 0 (τ ω)) ω).coeff n = u₀.coeff n := by
    have h00 := (isSKdVMildSolOn_iff_interaction_coeff M (hτ_le ω) u₀
      (stochConvZeroOfInter 0 Ψinter) u ω (hu_cont ω)).1 hsol n 0
      (zero_le : (0 : ℝ≥0) ≤ τ ω)
    have hpsi0 : (interactionRep (stochConvZeroOfInter 0 Ψinter) 0 ω).coeff n = 0 := by
      have hz : Ψinter 0 ω = 0 := (isStochConvInterZero_iff.1 hΨ).eval_zero ω
      simp [interactionRep_apply, stochConvZeroOfInter_apply, hz]
    have hint0 : (∫ s in Icc (0 : ℝ) (0 : ℝ≥0),
        opN1Coeff M (s.toNNReal : ℝ) (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) = 0 := by
      simp
    dsimp only [v] at hint0 ⊢
    rw [zero_min, h00, hint0, hpsi0, add_zero, add_zero]
  have hpsi_min : (interactionRep (stochConvZeroOfInter 0 Ψinter) (min r (τ ω)) ω).coeff n =
      (Ψinter (min r (τ ω)) ω).coeff n := by
    rw [interactionRep_apply, stochConvZeroOfInter_apply, ← airyGroupRealZero_add,
      neg_add_cancel, airyGroupRealZero_zero]
  have hint_min : (∫ s in Icc (0 : ℝ) (min r (τ ω) : ℝ≥0),
      opN1Coeff M (s.toNNReal : ℝ) (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n) =
      ∫ s in Icc (0 : ℝ) r,
        (if s.toNNReal ≤ τ ω then
          opN1Coeff M (s.toNNReal : ℝ) (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n
          else 0) := by
    let g : ℝ → ℂ := fun s ↦ opN1Coeff M (s.toNNReal : ℝ)
      (v s.toNNReal ω).coeff (v s.toNNReal ω).coeff n
    have hcongr : (∫ s in Icc (0 : ℝ) r,
        (if s.toNNReal ≤ τ ω then g s else 0)) =
        ∫ s in Icc (0 : ℝ) r, (Icc (0 : ℝ) (τ ω : ℝ)).indicator g s :=
      setIntegral_congr_fun measurableSet_Icc fun s (hs : s ∈ Icc (0 : ℝ) r) ↦ by
        by_cases hle : s.toNNReal ≤ τ ω
        · have hmem : s ∈ Icc (0 : ℝ) (τ ω : ℝ) := ⟨hs.1, Real.toNNReal_le_iff_le_coe.1 hle⟩
          simp only [hle, ↓reduceIte]
          exact (Set.indicator_of_mem hmem g).symm
        · have hnot : s ∉ Icc (0 : ℝ) (τ ω : ℝ) :=
            fun hm ↦ hle (Real.toNNReal_le_iff_le_coe.2 hm.2)
          simp only [hle, ↓reduceIte]
          exact (Set.indicator_of_notMem hnot g).symm
    have hinter : Icc (0 : ℝ) r ∩ Icc (0 : ℝ) (τ ω : ℝ) =
        Icc (0 : ℝ) ((min r (τ ω) : ℝ≥0) : ℝ) := by
      ext s
      simp only [mem_inter_iff, mem_Icc, NNReal.coe_min, le_min_iff]
      tauto
    rw [hcongr, setIntegral_indicator measurableSet_Icc, hinter]
  dsimp only [v] at h0_eq hint_min ⊢
  rw [h0_eq, ← hint_min, ← hpsi_min]
  exact hmode

end DuhamelInteraction

end Papers.arxiv_2610_29935
