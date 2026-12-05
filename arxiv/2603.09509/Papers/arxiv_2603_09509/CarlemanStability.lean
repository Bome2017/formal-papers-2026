module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09509.SolutionSpaces
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Carleman Estimate and Conditional Stability for Linear and Viscous HJ Equations

Formalizes Sections 2.2 and 3 of `arXiv:2603.09509`:
- the exponential Carleman weight `carlemanWeight` and global Carleman estimate (`lem1`),
- sharp linear interior Hölder stability (`15`, with `G = 0`) and initial logarithmic stability
  (`thmstab`, with `G = 0` and `0 < D < 1`),
- the power-difference inequality `\eqref{kineq}` and nonlinear degenerate viscous
  Hamilton-Jacobi conditional Hölder stability (`stabHJ`, Case 1 and Case 2).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti.PDE
open scoped ENNReal Topology InnerProductSpace

/-! ### Carleman weight function -/

/-- Exponential Carleman weight $\varphi(t) = e^{\lambda t}$ (`Identication_HJ.tex:192-194`). -/
def carlemanWeight (lam t : ℝ) : ℝ := Real.exp (lam * t)

theorem carlemanWeight_def : carlemanWeight = fun lam t ↦ Real.exp (lam * t) := by
  unfold carlemanWeight; rfl

@[simp]
theorem carlemanWeight_apply (lam t : ℝ) : carlemanWeight lam t = Real.exp (lam * t) := by
  unfold carlemanWeight; rfl

theorem carlemanWeight_pos (lam t : ℝ) : 0 < carlemanWeight lam t := by
  rw [carlemanWeight_apply]; exact Real.exp_pos _

theorem one_le_carlemanWeight {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    1 ≤ carlemanWeight lam t := by
  rw [carlemanWeight_apply, Real.one_le_exp_iff]; exact mul_nonneg hlam ht

theorem carlemanWeight_mono {lam s t : ℝ} (hlam : 0 ≤ lam) (hst : s ≤ t) :
    carlemanWeight lam s ≤ carlemanWeight lam t := by
  simp only [carlemanWeight_apply, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left hst hlam

theorem contDiff_carlemanWeight (lam : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (carlemanWeight lam) := by
  rw [carlemanWeight_def]; exact (contDiff_const.mul contDiff_id).exp

theorem deriv_carlemanWeight (lam t : ℝ) :
    deriv (carlemanWeight lam) t = lam * carlemanWeight lam t := by
  have hd : HasDerivAt (fun r ↦ Real.exp (lam * r)) (lam * Real.exp (lam * t)) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ lam * r) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    simpa [mul_comm] using h1.exp
  rw [carlemanWeight_def, hd.deriv]

private theorem contDiff_exp_mul_carlemanWeight (lam s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ Real.exp (s * carlemanWeight lam t)) :=
  (contDiff_const.mul (contDiff_carlemanWeight lam)).exp

private theorem deriv_exp_mul_carlemanWeight (lam s t : ℝ) :
    deriv (fun r ↦ Real.exp (s * carlemanWeight lam r)) t =
      s * lam * carlemanWeight lam t * Real.exp (s * carlemanWeight lam t) := by
  have h0 : HasDerivAt (fun r : ℝ ↦ lam * r) lam t := by
    simpa using (hasDerivAt_id t).const_mul lam
  have h1 : HasDerivAt (carlemanWeight lam) (lam * carlemanWeight lam t) t := by
    rw [carlemanWeight_def]; simpa [mul_comm] using h0.exp
  simpa [mul_assoc, mul_left_comm, mul_comm] using ((h1.const_mul s).exp).deriv

private theorem contDiff_half_carlemanWeight (lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ Real.exp (lam * t / 2)) :=
  ((contDiff_const.mul contDiff_id).div_const 2).exp

private theorem deriv_half_carlemanWeight (lam t : ℝ) :
    deriv (fun r ↦ Real.exp (lam * r / 2)) t = (lam / 2) * Real.exp (lam * t / 2) := by
  have h1 : HasDerivAt (fun r : ℝ ↦ lam * r / 2) (lam / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul lam).div_const 2
  simpa [mul_comm] using h1.exp.deriv

/-! ### Elementary norm, integrability, and space-time Bochner helpers -/

private theorem norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private theorem norm_sub_sq_le_two {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have hsq : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private theorem integrableOn_continuous_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (f : Lp E 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    IntegrableOn (fun t ↦ ψ t * ‖f t‖ ^ 2) (Set.Ioo (0 : ℝ) T) := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr hT.le⟩ : (Set.Icc (0 : ℝ) T).Nonempty) hψ.norm.continuousOn
  have hf : Integrable (fun t ↦ ‖f t‖ ^ 2) (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    (Lp.memLp f).integrable_norm_pow two_ne_zero
  refine (hf.const_mul ‖ψ t₀‖).mono' ?_ ?_
  · exact (hψ.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
      hf.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f t‖), ← Real.norm_eq_abs (ψ t)]
    exact mul_le_mul_of_nonneg_right (ht₀ (Set.Ioo_subset_Icc_self ht)) (sq_nonneg _)

private theorem integrableOn_continuous_mul_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (f g : Lp H 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    IntegrableOn (fun t ↦ ψ t * ⟪f t, g t⟫_ℝ) (Set.Ioo (0 : ℝ) T) := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr hT.le⟩ : (Set.Icc (0 : ℝ) T).Nonempty) hψ.norm.continuousOn
  have hfg : Integrable (fun t ↦ ⟪f t, g t⟫_ℝ) (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    MeasureTheory.L2.integrable_inner f g
  refine (hfg.norm.const_mul ‖ψ t₀‖).mono' ?_ ?_
  · exact (hψ.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
      hfg.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (ψ t), ← Real.norm_eq_abs ⟪f t, g t⟫_ℝ]
    exact mul_le_mul_of_nonneg_right (ht₀ (Set.Ioo_subset_Icc_self ht)) (norm_nonneg _)

private theorem integrableOn_carleman {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 < T)
    (lam c : ℝ) (k : ℕ) (f : Lp E 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    IntegrableOn
      (fun t ↦ carlemanWeight lam t ^ k * ‖f t‖ ^ 2 * Real.exp (c * carlemanWeight lam t))
      (Set.Ioo (0 : ℝ) T) := by
  have hcont :
      Continuous (fun t ↦ carlemanWeight lam t ^ k * Real.exp (c * carlemanWeight lam t)) :=
    ((contDiff_carlemanWeight lam).continuous.pow k).mul
      (contDiff_exp_mul_carlemanWeight lam c).continuous
  exact (integrableOn_continuous_mul_norm_sq hT hcont f).congr_fun_ae
    (Eventually.of_forall fun t ↦ by ring)

private theorem integrableOn_div_carleman {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 < T)
    (lam s c : ℝ) (hs : s ≠ 0) (f : Lp E 2 (volume.restrict (Set.Ioo (0 : ℝ) T))) :
    IntegrableOn (fun t ↦ (1 / (s * carlemanWeight lam t)) * ‖f t‖ ^ 2 *
        Real.exp (c * carlemanWeight lam t)) (Set.Ioo (0 : ℝ) T) := by
  have hcont : Continuous
      (fun t ↦ (1 / (s * carlemanWeight lam t)) * Real.exp (c * carlemanWeight lam t)) :=
    (continuous_const.div (continuous_const.mul (contDiff_carlemanWeight lam).continuous)
      fun t ↦ mul_ne_zero hs (carlemanWeight_pos lam t).ne').mul
      (contDiff_exp_mul_carlemanWeight lam c).continuous
  exact (integrableOn_continuous_mul_norm_sq hT hcont f).congr_fun_ae
    (Eventually.of_forall fun t ↦ by ring)

private theorem bochnerW1pMapL_mulSmooth {T : ℝ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (U : BochnerW1p T 2 X) :
    bochnerW1pMapL T L (bochnerW1pMulSmooth T hη U) =
      bochnerW1pMulSmooth T hη (bochnerW1pMapL T L U) := by
  apply TauCeti.WeakDerivStep.ext
  simp only [← bochnerW1pValue_def]
  rw [bochnerW1pValue_mapL, bochnerW1pValue_mulSmooth, bochnerW1pValue_mulSmooth,
    bochnerW1pValue_mapL, lpMulSmooth_compLpL]

private theorem SpaceTimeH2H1.toW1L2_mulSmooth {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ}
    {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (u : SpaceTimeH2H1 ha T) :
    (u.mulSmooth hη).toW1L2 = bochnerW1pMulSmooth T hη u.toW1L2 :=
  (SpaceTimeH2H1.toW1L2_def (u.mulSmooth hη)).trans
    ((congrArg (@bochnerW1pMapL (H1InvWeight a) (L2InvWeight a) _ _
        (H1InvWeight.completeSpace ha) _ _ _ T H1InvWeight.toL2InvL)
        (SpaceTimeH2H1.mulSmooth_uW1 hη u)).trans
      ((@bochnerW1pMapL_mulSmooth T (H1InvWeight a) (L2InvWeight a) _ _
          (H1InvWeight.completeSpace ha) _ _ _ H1InvWeight.toL2InvL η hη u.uW1).trans
        (congrArg (bochnerW1pMulSmooth T hη) (SpaceTimeH2H1.toW1L2_def u).symm)))

private theorem SpaceTimeH2H1.toW1Deriv_mulSmooth {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ}
    {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (u : SpaceTimeH2H1 ha T) :
    (u.mulSmooth hη).toW1Deriv = bochnerW1pMulSmooth T hη u.toW1Deriv :=
  (SpaceTimeH2H1.toW1Deriv_def (u.mulSmooth hη)).trans
    ((congrArg (@bochnerW1pMapL (H1InvWeight a) (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
        _ _ (H1InvWeight.completeSpace ha) _ _ _ T H1InvWeight.derivL)
        (SpaceTimeH2H1.mulSmooth_uW1 hη u)).trans
      ((@bochnerW1pMapL_mulSmooth T (H1InvWeight a)
          (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) _ _
          (H1InvWeight.completeSpace ha) _ _ _ H1InvWeight.derivL η hη u.uW1).trans
        (congrArg (bochnerW1pMulSmooth T hη) (SpaceTimeH2H1.toW1Deriv_def u).symm)))

private theorem SpaceTimeH2H1.valueL2_mulSmooth_ae {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ}
    {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (u : SpaceTimeH2H1 ha T) :
    ((u.mulSmooth hη).valueL2 : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t ↦ η t • u.valueL2 t := by
  rw [SpaceTimeH2H1.valueL2_def (u.mulSmooth hη), SpaceTimeH2H1.toW1L2_mulSmooth]
  simpa only [← SpaceTimeH2H1.valueL2_def] using bochnerW1pValue_mulSmooth_ae T hη u.toW1L2

private theorem SpaceTimeH2H1.derivLp_mulSmooth_ae {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ}
    {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (u : SpaceTimeH2H1 ha T) :
    ((u.mulSmooth hη).derivLp : ℝ → Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)] fun t ↦ η t • u.derivLp t := by
  rw [SpaceTimeH2H1.derivLp_def (u.mulSmooth hη), SpaceTimeH2H1.toW1Deriv_mulSmooth]
  simpa only [← SpaceTimeH2H1.derivLp_def] using bochnerW1pValue_mulSmooth_ae T hη u.toW1Deriv

private theorem SpaceTimeH2H1.timeDerivL2_mulSmooth_ae {a : ℝ → ℝ} {ha : IsDegenerateWeight a}
    {T : ℝ} {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (u : SpaceTimeH2H1 ha T) :
    ((u.mulSmooth hη).timeDerivL2 : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t ↦ deriv η t • u.valueL2 t + η t • u.timeDerivL2 t := by
  rw [SpaceTimeH2H1.timeDerivL2_def (u.mulSmooth hη), SpaceTimeH2H1.toW1L2_mulSmooth]
  simpa only [← SpaceTimeH2H1.timeDerivL2_def, ← SpaceTimeH2H1.valueL2_def] using
    bochnerW1pDeriv_mulSmooth_ae T hη u.toW1L2

private theorem SpaceTimeH2H1.inner_timeDerivL2_aSecondDerivLp_ae {a : ℝ → ℝ}
    {ha : IsDegenerateWeight a} {T : ℝ} (w : SpaceTimeH2H1 ha T) :
    (fun t ↦ ⟪w.timeDerivL2 t, w.aSecondDerivLp t⟫_ℝ)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
        fun t ↦ -⟪w.timeDerivDeriv t, w.derivLp t⟫_ℝ := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  have h1 : (w.timeDerivL2 : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t ↦ (w.timeDerivH1 t).toL2Inv := by
    rw [SpaceTimeH2H1.timeDerivL2_def, SpaceTimeH2H1.toW1L2_def, bochnerW1pDeriv_mapL,
      ← SpaceTimeH2H1.timeDerivH1_def]
    filter_upwards [H1InvWeight.toL2InvL.coeFn_compLpL w.timeDerivH1] with t ht
    rw [ht, H1InvWeight.toL2InvL_apply]
  have h2 : (w.timeDerivDeriv : ℝ → Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)] fun t ↦ (w.timeDerivH1 t).deriv := by
    rw [SpaceTimeH2H1.timeDerivDeriv_def, SpaceTimeH2H1.toW1Deriv_def, bochnerW1pDeriv_mapL,
      ← SpaceTimeH2H1.timeDerivH1_def]
    filter_upwards [H1InvWeight.derivL.coeFn_compLpL w.timeDerivH1] with t ht
    rw [ht, H1InvWeight.derivL_apply]
  have h3 : (w.aSecondDerivLp : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t ↦ (w.uH2 t).aSecondDeriv := by
    rw [SpaceTimeH2H1.aSecondDerivLp_def]
    filter_upwards [H2InvWeight.aSecondDerivL.coeFn_compLpL w.uH2] with t ht
    rw [ht, H2InvWeight.aSecondDerivL_apply]
  have h4 : (w.derivLp : ℝ → Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)] fun t ↦ (w.uH2 t).deriv := by
    rw [SpaceTimeH2H1.derivLp_def, SpaceTimeH2H1.toW1Deriv_def, bochnerW1pValue_mapL, ← w.compat]
    filter_upwards [H1InvWeight.derivL.coeFn_compLpL
        (H2InvWeight.toH1InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) w.uH2),
      H2InvWeight.toH1InvL.coeFn_compLpL w.uH2] with t ha1 ha2
    rw [ha1, ha2, H2InvWeight.toH1InvL_apply, H1InvWeight.derivL_apply, ← H2InvWeight.deriv_eq]
  filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
  rw [ht1, ht2, ht3, ht4, real_inner_comm _ (w.timeDerivH1 t).toL2Inv,
    H2InvWeight.inner_aSecondDeriv_eq_neg_inner_deriv ha, real_inner_comm _ (w.uH2 t).deriv]

private theorem SpaceTimeH2H1.two_mul_integral_inner_timeDerivL2_aSecondDerivLp {a : ℝ → ℝ}
    {ha : IsDegenerateWeight a} {T : ℝ} (hT : 0 < T) (w : SpaceTimeH2H1 ha T) :
    2 * ∫ t in Set.Ioo (0 : ℝ) T, ⟪w.timeDerivL2 t, w.aSecondDerivLp t⟫_ℝ =
      -(‖w.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 -
        ‖w.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) := by
  have hsub := norm_bochnerRep_sq_sub hT w.toW1Deriv ⟨0, left_mem_Icc.mpr hT.le⟩
    ⟨T, right_mem_Icc.mpr hT.le⟩
  rw [← w.atDeriv_eq_bochnerRep hT ⟨T, right_mem_Icc.mpr hT.le⟩,
    ← w.atDeriv_eq_bochnerRep hT ⟨0, left_mem_Icc.mpr hT.le⟩,
    ← SpaceTimeH2H1.timeDerivDeriv_def, ← SpaceTimeH2H1.derivLp_def] at hsub
  change _ = 2 * ∫ t in (0 : ℝ)..T, ⟪w.timeDerivDeriv t, w.derivLp t⟫_ℝ at hsub
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hsub
  have hint : ∫ t in Set.Ioo (0 : ℝ) T, ⟪w.timeDerivL2 t, w.aSecondDerivLp t⟫_ℝ =
      -∫ t in Set.Ioo (0 : ℝ) T, ⟪w.timeDerivDeriv t, w.derivLp t⟫_ℝ := by
    rw [← MeasureTheory.integral_neg]
    exact setIntegral_congr_ae measurableSet_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mp w.inner_timeDerivL2_aSecondDerivLp_ae)
  rw [hint]; linarith

private theorem SpaceTimeH2H1.two_mul_integral_carlemanWeight_inner_timeDerivL2_valueL2
    {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ} (hT : 0 < T) (lam : ℝ)
    (w : SpaceTimeH2H1 ha T) :
    2 * ∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ =
      carlemanWeight lam T * ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 -
        ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 -
        lam * ∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2 := by
  have hφ := contDiff_carlemanWeight lam
  let Wφ := bochnerW1pMulSmooth T hφ w.toW1L2
  have hibp := bochnerRep_inner_sub_bochnerRep_inner hT Wφ w.toW1L2
    ⟨0, left_mem_Icc.mpr hT.le⟩ ⟨T, right_mem_Icc.mpr hT.le⟩
  have hlhs : ⟪bochnerRep hT Wφ ⟨T, right_mem_Icc.mpr hT.le⟩,
        bochnerRep hT w.toW1L2 ⟨T, right_mem_Icc.mpr hT.le⟩⟫_ℝ -
      ⟪bochnerRep hT Wφ ⟨0, left_mem_Icc.mpr hT.le⟩,
        bochnerRep hT w.toW1L2 ⟨0, left_mem_Icc.mpr hT.le⟩⟫_ℝ =
      carlemanWeight lam T * ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 -
        ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 := by
    simp only [Wφ, bochnerRep_mulSmooth, ← w.atL2_eq_bochnerRep]
    rw [inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    simp [carlemanWeight_apply]
  have hint_eq : ∫ r in (0 : ℝ)..T,
        (⟪bochnerW1pDeriv Wφ r, bochnerW1pValue w.toW1L2 r⟫_ℝ +
          ⟪bochnerW1pDeriv w.toW1L2 r, bochnerW1pValue Wφ r⟫_ℝ) =
      ∫ r in Set.Ioo (0 : ℝ) T,
        (lam * carlemanWeight lam r * ‖w.valueL2 r‖ ^ 2 +
          2 * (carlemanWeight lam r * ⟪w.timeDerivL2 r, w.valueL2 r⟫_ℝ)) := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (bochnerW1pDeriv_mulSmooth_ae T hφ w.toW1L2),
      (ae_restrict_iff' measurableSet_Ioo).mp (bochnerW1pValue_mulSmooth_ae T hφ w.toW1L2)]
      with r hd hv hmem
    rw [hd hmem, hv hmem, ← SpaceTimeH2H1.valueL2_def, ← SpaceTimeH2H1.timeDerivL2_def,
      deriv_carlemanWeight, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have h1 := (integrableOn_continuous_mul_norm_sq hT (contDiff_carlemanWeight lam).continuous
    w.valueL2).const_mul lam
  have h2 := (integrableOn_continuous_mul_inner hT (contDiff_carlemanWeight lam).continuous
    w.timeDerivL2 w.valueL2).const_mul 2
  have hadd : ∫ r in Set.Ioo (0 : ℝ) T,
        (lam * carlemanWeight lam r * ‖w.valueL2 r‖ ^ 2 +
          2 * (carlemanWeight lam r * ⟪w.timeDerivL2 r, w.valueL2 r⟫_ℝ)) =
      lam * (∫ r in Set.Ioo (0 : ℝ) T, carlemanWeight lam r * ‖w.valueL2 r‖ ^ 2) +
        2 * ∫ r in Set.Ioo (0 : ℝ) T, carlemanWeight lam r * ⟪w.timeDerivL2 r, w.valueL2 r⟫_ℝ := by
    have hfun : (fun r ↦ lam * carlemanWeight lam r * ‖w.valueL2 r‖ ^ 2 +
          2 * (carlemanWeight lam r * ⟪w.timeDerivL2 r, w.valueL2 r⟫_ℝ)) =
        fun r ↦ lam * (carlemanWeight lam r * ‖w.valueL2 r‖ ^ 2) +
          2 * (carlemanWeight lam r * ⟪w.timeDerivL2 r, w.valueL2 r⟫_ℝ) := by
      ext r; ring
    rw [hfun, MeasureTheory.integral_add h1 h2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
  linarith [hibp, hlhs, hint_eq, hadd]

private theorem SpaceTimeH2H1.two_mul_integral_inner_timeDerivL2_valueL2 {a : ℝ → ℝ}
    {ha : IsDegenerateWeight a} {T : ℝ} (hT : 0 < T) (w : SpaceTimeH2H1 ha T) :
    2 * ∫ t in Set.Ioo (0 : ℝ) T, ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ =
      ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 -
        ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 := by
  have hsub := norm_bochnerRep_sq_sub hT w.toW1L2 ⟨0, left_mem_Icc.mpr hT.le⟩
    ⟨T, right_mem_Icc.mpr hT.le⟩
  rw [← w.atL2_eq_bochnerRep hT ⟨T, right_mem_Icc.mpr hT.le⟩,
    ← w.atL2_eq_bochnerRep hT ⟨0, left_mem_Icc.mpr hT.le⟩,
    ← SpaceTimeH2H1.timeDerivL2_def, ← SpaceTimeH2H1.valueL2_def] at hsub
  change _ = 2 * ∫ t in (0 : ℝ)..T, ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ at hsub
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hsub
  exact hsub.symm

private theorem SpaceTimeH2H1.integral_inner_aSecondDerivLp_valueL2 {a : ℝ → ℝ}
    {ha : IsDegenerateWeight a} {T : ℝ} (w : SpaceTimeH2H1 ha T) :
    ∫ t in Set.Ioo (0 : ℝ) T, ⟪w.aSecondDerivLp t, w.valueL2 t⟫_ℝ =
      -∫ t in Set.Ioo (0 : ℝ) T, ‖w.derivLp t‖ ^ 2 := by
  have : CompleteSpace (H1InvWeight a) := H1InvWeight.completeSpace ha
  have h1 : (w.aSecondDerivLp : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t ↦ (w.uH2 t).aSecondDeriv := by
    rw [SpaceTimeH2H1.aSecondDerivLp_def]
    filter_upwards [H2InvWeight.aSecondDerivL.coeFn_compLpL w.uH2] with t ht
    rw [ht, H2InvWeight.aSecondDerivL_apply]
  have h2 : (w.valueL2 : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t ↦ (w.uH2 t).toL2Inv := by
    rw [SpaceTimeH2H1.valueL2_def, SpaceTimeH2H1.toW1L2_def, bochnerW1pValue_mapL, ← w.compat]
    filter_upwards [H1InvWeight.toL2InvL.coeFn_compLpL
        (H2InvWeight.toH1InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) w.uH2),
      H2InvWeight.toH1InvL.coeFn_compLpL w.uH2] with t ha1 ha2
    rw [ha1, ha2, H2InvWeight.toH1InvL_apply, H1InvWeight.toL2InvL_apply, ← H2InvWeight.toL2Inv_eq]
  have h3 : (w.derivLp : ℝ → Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)] fun t ↦ (w.uH2 t).deriv := by
    rw [SpaceTimeH2H1.derivLp_def, SpaceTimeH2H1.toW1Deriv_def, bochnerW1pValue_mapL, ← w.compat]
    filter_upwards [H1InvWeight.derivL.coeFn_compLpL
        (H2InvWeight.toH1InvL.compLpL 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) w.uH2),
      H2InvWeight.toH1InvL.coeFn_compLpL w.uH2] with t ha1 ha2
    rw [ha1, ha2, H2InvWeight.toH1InvL_apply, H1InvWeight.derivL_apply, ← H2InvWeight.deriv_eq]
  rw [← MeasureTheory.integral_neg]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h1,
    (ae_restrict_iff' measurableSet_Ioo).mp h2,
    (ae_restrict_iff' measurableSet_Ioo).mp h3] with t ht1 ht2 ht3 hmem
  rw [ht1 hmem, ht2 hmem, ht3 hmem, H2InvWeight.inner_aSecondDeriv_self_eq_neg_norm_deriv_sq ha]

/-! ### Global Carleman estimate (Lemma `lem1`) -/

/-- Weighted space-time Carleman bulk energy on $Q = (0,1) \times (0,T)$
(`Identication_HJ.tex:201`). -/
def carlemanBulkLHS (T : ℝ) (a : ℝ → ℝ) {ha : IsDegenerateWeight a} (lam s : ℝ)
    (u : SpaceTimeH2H1 ha T) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) T,
    (‖u.timeDerivL2 t‖ ^ 2 + ‖u.aSecondDerivLp t‖ ^ 2 +
      s * lam * carlemanWeight lam t * ‖u.derivLp t‖ ^ 2 +
      s ^ 2 * lam ^ 2 * carlemanWeight lam t ^ 2 * ‖u.valueL2 t‖ ^ 2) *
      Real.exp (2 * s * carlemanWeight lam t)

theorem carlemanBulkLHS_def (T : ℝ) (a : ℝ → ℝ) {ha : IsDegenerateWeight a} (lam s : ℝ)
    (u : SpaceTimeH2H1 ha T) :
    carlemanBulkLHS T a lam s u =
      ∫ t in Set.Ioo (0 : ℝ) T,
        (‖u.timeDerivL2 t‖ ^ 2 + ‖u.aSecondDerivLp t‖ ^ 2 +
          s * lam * carlemanWeight lam t * ‖u.derivLp t‖ ^ 2 +
          s ^ 2 * lam ^ 2 * carlemanWeight lam t ^ 2 * ‖u.valueL2 t‖ ^ 2) *
          Real.exp (2 * s * carlemanWeight lam t) := by
  unfold carlemanBulkLHS; rfl

private theorem stepA_div_bound {a : ℝ → ℝ} {T lam s : ℝ} (hT : 0 < T) (hlam : 0 ≤ lam)
    (hs : 2 ≤ s) (X Y Z : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
    (hrel : (fun t ↦ Real.exp (s * carlemanWeight lam t) • X t)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
        fun t ↦ Y t - (s * lam * carlemanWeight lam t) • Z t) :
    ∫ t in Set.Ioo (0 : ℝ) T,
        (1 / (s * carlemanWeight lam t)) * ‖X t‖ ^ 2 * Real.exp (2 * s * carlemanWeight lam t) ≤
      (∫ t in Set.Ioo (0 : ℝ) T, ‖Y t‖ ^ 2) +
        2 * (s * lam ^ 2 * ∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖Z t‖ ^ 2) := by
  let φ : ℝ → ℝ := carlemanWeight lam
  let η : ℝ → ℝ := fun t ↦ Real.exp (s * φ t)
  have hφ : Continuous φ := (contDiff_carlemanWeight lam).continuous
  have hη : Continuous η := (contDiff_exp_mul_carlemanWeight lam s).continuous
  have h_l : IntegrableOn
      (fun t ↦ (1 / (s * φ t)) * ‖X t‖ ^ 2 * Real.exp (2 * s * φ t)) (Set.Ioo (0 : ℝ) T) :=
    integrableOn_div_carleman hT lam s (2 * s) (by linarith) X
  have h_y : IntegrableOn (fun t ↦ ‖Y t‖ ^ 2) (Set.Ioo (0 : ℝ) T) :=
    (Lp.memLp Y).integrable_norm_pow two_ne_zero
  have h_z : IntegrableOn (fun t ↦ φ t * ‖Z t‖ ^ 2) (Set.Ioo (0 : ℝ) T) :=
    integrableOn_continuous_mul_norm_sq hT hφ Z
  have h_r : IntegrableOn
      (fun t ↦ ‖Y t‖ ^ 2 + 2 * (s * lam ^ 2 * (φ t * ‖Z t‖ ^ 2))) (Set.Ioo (0 : ℝ) T) :=
    h_y.add ((h_z.const_mul (s * lam ^ 2)).const_mul 2)
  have hae : (fun t ↦ (1 / (s * φ t)) * ‖X t‖ ^ 2 * Real.exp (2 * s * φ t))
      ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
        fun t ↦ ‖Y t‖ ^ 2 + 2 * (s * lam ^ 2 * (φ t * ‖Z t‖ ^ 2)) := by
    filter_upwards [hrel, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hφ_ge : 1 ≤ φ t := one_le_carlemanWeight hlam hmem.1.le
    have hφ_pos : 0 < φ t := carlemanWeight_pos lam t
    have hsφ_pos : 0 < s * φ t := by positivity
    have hηsq : η t ^ 2 = Real.exp (2 * s * φ t) := by
      dsimp only [η]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hnorm : ‖X t‖ ^ 2 * Real.exp (2 * s * φ t) = ‖Y t - (s * lam * φ t) • Z t‖ ^ 2 := by
      rw [← hηsq, ← ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
      ring
    have htri := norm_sub_sq_le_two (Y t) ((s * lam * φ t) • Z t)
    have hsm : ‖(s * lam * φ t) • Z t‖ ^ 2 = s ^ 2 * lam ^ 2 * φ t ^ 2 * ‖Z t‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; ring
    have hdiv : 1 / (s * φ t) * 2 ≤ 1 := by
      rw [one_div, inv_mul_le_one₀ hsφ_pos]; nlinarith
    calc (1 / (s * φ t)) * ‖X t‖ ^ 2 * Real.exp (2 * s * φ t)
        = (1 / (s * φ t)) * (‖X t‖ ^ 2 * Real.exp (2 * s * φ t)) := by ring
      _ ≤ (1 / (s * φ t)) * (2 * ‖Y t‖ ^ 2 + 2 * (s ^ 2 * lam ^ 2 * φ t ^ 2 * ‖Z t‖ ^ 2)) := by
          gcongr; rw [hnorm]; linarith [htri, hsm]
      _ = (1 / (s * φ t) * 2) * ‖Y t‖ ^ 2 + 2 * (s * lam ^ 2 * (φ t * ‖Z t‖ ^ 2)) := by
          field_simp [hsφ_pos.ne']
      _ ≤ 1 * ‖Y t‖ ^ 2 + 2 * (s * lam ^ 2 * (φ t * ‖Z t‖ ^ 2)) := by gcongr
      _ = _ := by ring
  have hmono := MeasureTheory.integral_mono_ae h_l h_r hae
  rw [MeasureTheory.integral_add h_y ((h_z.const_mul (s * lam ^ 2)).const_mul 2),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  exact hmono

private theorem stepA_w_comb {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ}
    (hT : 0 < T) {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 2 ≤ s) (w : SpaceTimeH2H1 ha T)
    (ηG : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
    (hsplit : w.timeDerivL2 +
      (-(s * lam) • lpMulSmooth T (contDiff_carlemanWeight lam) w.valueL2 -
        w.aSecondDerivLp) = ηG) :
    (∫ t in Set.Ioo (0 : ℝ) T, ‖w.timeDerivL2 t‖ ^ 2) +
      (∫ t in Set.Ioo (0 : ℝ) T,
        ‖(-(s * lam) • lpMulSmooth T (contDiff_carlemanWeight lam) w.valueL2 -
          w.aSecondDerivLp) t‖ ^ 2) +
      s * lam ^ 2 *
        (∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2) ≤
      (∫ t in Set.Ioo (0 : ℝ) T, ‖ηG t‖ ^ 2) +
        (s * lam *
            (carlemanWeight lam T *
                ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
              ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) +
          ‖w.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
          ‖w.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (carlemanWeight lam) := contDiff_carlemanWeight lam
  let φw := lpMulSmooth T hφ w.valueL2
  let pPlus := -(s * lam) • φw - w.aSecondDerivLp
  have hp_ae : (pPlus : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t ↦ -(s * lam) • (carlemanWeight lam t • w.valueL2 t) - w.aSecondDerivLp t := by
    filter_upwards [Lp.coeFn_sub (-(s * lam) • φw) w.aSecondDerivLp,
      Lp.coeFn_smul (-(s * lam)) φw, lpMulSmooth_ae T hφ w.valueL2] with t h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, neg_smul]
  have h_wt := (Lp.memLp w.timeDerivL2).integrable_norm_pow two_ne_zero
  have h_pp := (Lp.memLp pPlus).integrable_norm_pow two_ne_zero
  have h_in1 : Integrable (fun t ↦ ⟪w.timeDerivL2 t, w.aSecondDerivLp t⟫_ℝ)
      (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    MeasureTheory.L2.integrable_inner w.timeDerivL2 w.aSecondDerivLp
  have h_in2 := integrableOn_continuous_mul_inner hT hφ.continuous w.timeDerivL2 w.valueL2
  have hexp_ae : (fun t ↦ ‖w.timeDerivL2 t‖ ^ 2 + ‖pPlus t‖ ^ 2 +
        (-(2 * (s * lam) * (carlemanWeight lam t * ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ)) -
          2 * ⟪w.timeDerivL2 t, w.aSecondDerivLp t⟫_ℝ))
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)] fun t ↦ ‖ηG t‖ ^ 2 := by
    filter_upwards [Lp.coeFn_add w.timeDerivL2 pPlus, hp_ae] with t h1 h2
    have heq : w.timeDerivL2 t + pPlus t = ηG t := by rw [← Pi.add_apply, ← h1, hsplit]
    have hnorm := congrArg (fun z : L2InvWeight a ↦ ‖z‖ ^ 2) heq
    rw [norm_add_sq_real] at hnorm
    have hinner : ⟪w.timeDerivL2 t, pPlus t⟫_ℝ =
        -(s * lam) * (carlemanWeight lam t * ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ) -
          ⟪w.timeDerivL2 t, w.aSecondDerivLp t⟫_ℝ := by
      rw [h2, inner_sub_right, inner_smul_right, inner_smul_right]
    linarith only [hnorm, hinner]
  have h_int_exp :
      (∫ t in Set.Ioo (0 : ℝ) T, ‖w.timeDerivL2 t‖ ^ 2) +
        (∫ t in Set.Ioo (0 : ℝ) T, ‖pPlus t‖ ^ 2) -
        2 * (s * lam) *
          (∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ) -
        2 * (∫ t in Set.Ioo (0 : ℝ) T, ⟪w.timeDerivL2 t, w.aSecondDerivLp t⟫_ℝ) =
      ∫ t in Set.Ioo (0 : ℝ) T, ‖ηG t‖ ^ 2 := by
    have hcon := setIntegral_congr_ae measurableSet_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mp hexp_ae)
    have hB : IntegrableOn
        (fun t ↦ -(2 * (s * lam) *
            (carlemanWeight lam t * ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ)) -
          2 * ⟪w.timeDerivL2 t, w.aSecondDerivLp t⟫_ℝ) (Set.Ioo (0 : ℝ) T) :=
      (h_in2.const_mul (2 * (s * lam))).neg.sub (h_in1.const_mul 2)
    have hi1 := MeasureTheory.integral_add (h_wt.add h_pp) hB
    have hi2 := MeasureTheory.integral_add h_wt h_pp
    have hi3 := MeasureTheory.integral_sub (h_in2.const_mul (2 * (s * lam))).neg (h_in1.const_mul 2)
    have hi4 := MeasureTheory.integral_neg (μ := volume.restrict (Set.Ioo (0 : ℝ) T))
      (fun t ↦ 2 * (s * lam) * (carlemanWeight lam t * ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ))
    simp only [Pi.add_apply, Pi.neg_apply, MeasureTheory.integral_const_mul]
      at hi1 hi2 hi3 hi4
    linarith only [hcon, hi1, hi2, hi3, hi4]
  have hJ1 := w.two_mul_integral_inner_timeDerivL2_aSecondDerivLp hT
  have hJ2 := w.two_mul_integral_carlemanWeight_inner_timeDerivL2_valueL2 hT lam
  have hJ2' : 2 * (s * lam) *
        ∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ =
      s * lam * (carlemanWeight lam T * ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 -
          ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) -
        s * lam ^ 2 * ∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2 := by
    calc _ = s * lam * (2 * ∫ t in Set.Ioo (0 : ℝ) T,
            carlemanWeight lam t * ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ) := by ring
      _ = _ := by rw [hJ2]; ring
  have hnn1 : 0 ≤ s * lam * ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 := by
    have hs0 : 0 ≤ s := by linarith only [hs]
    positivity
  have hnn2 : 0 ≤ ‖w.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 := sq_nonneg _
  linarith only [h_int_exp, hJ1, hJ2', hnn1, hnn2]

private theorem stepA_w_abs {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ}
    (hT : 0 < T) {lam s : ℝ} (hlam : 0 ≤ lam) (hs : 2 ≤ s) (w : SpaceTimeH2H1 ha T)
    (ηG : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
    (hsplit : w.timeDerivL2 +
      (-(s * lam) • lpMulSmooth T (contDiff_carlemanWeight lam) w.valueL2 -
        w.aSecondDerivLp) = ηG)
    {B : ℝ}
    (hB_def : B = s * lam *
        (carlemanWeight lam T * ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
          ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) +
        ‖w.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
        ‖w.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2)
    (hsw_bd : s * lam ^ 2 *
        (∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2) ≤
      (∫ t in Set.Ioo (0 : ℝ) T, ‖ηG t‖ ^ 2) + B) :
    s * lam ^ 2 * (∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2) +
      2 * (lam * ∫ t in Set.Ioo (0 : ℝ) T, ‖w.derivLp t‖ ^ 2) ≤
      5 * (∫ t in Set.Ioo (0 : ℝ) T, ‖ηG t‖ ^ 2) + 8 * B := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (carlemanWeight lam) := contDiff_carlemanWeight lam
  let φw := lpMulSmooth T hφ w.valueL2
  let pPlus := -(s * lam) • φw - w.aSecondDerivLp
  have hp_ae : (pPlus : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t ↦ -(s * lam) • (carlemanWeight lam t • w.valueL2 t) - w.aSecondDerivLp t := by
    filter_upwards [Lp.coeFn_sub (-(s * lam) • φw) w.aSecondDerivLp,
      Lp.coeFn_smul (-(s * lam)) φw, lpMulSmooth_ae T hφ w.valueL2] with t h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, neg_smul]
  have h_ηG := (Lp.memLp ηG).integrable_norm_pow two_ne_zero
  have h_w := (Lp.memLp w.valueL2).integrable_norm_pow two_ne_zero
  have h_φw := integrableOn_continuous_mul_norm_sq hT hφ.continuous w.valueL2
  have hinner_ηG : lam * (∫ t in Set.Ioo (0 : ℝ) T, ⟪ηG t, w.valueL2 t⟫_ℝ) =
      lam * (∫ t in Set.Ioo (0 : ℝ) T, ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ) -
        s * lam ^ 2 * (∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2) +
        lam * (∫ t in Set.Ioo (0 : ℝ) T, ‖w.derivLp t‖ ^ 2) := by
    have hid_ae : (fun t ↦ ⟪ηG t, w.valueL2 t⟫_ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
        fun t ↦ ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ -
          (s * lam) * (carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2) -
          ⟪w.aSecondDerivLp t, w.valueL2 t⟫_ℝ := by
      filter_upwards [Lp.coeFn_add w.timeDerivL2 pPlus, hp_ae] with t h1 h2
      rw [← hsplit, h1, Pi.add_apply, inner_add_left, h2]
      simp only [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      ring
    have hcon := setIntegral_congr_ae measurableSet_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mp hid_ae)
    have h_in_tv : Integrable (fun t ↦ ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ)
        (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
      MeasureTheory.L2.integrable_inner w.timeDerivL2 w.valueL2
    have h_in_av : Integrable (fun t ↦ ⟪w.aSecondDerivLp t, w.valueL2 t⟫_ℝ)
        (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
      MeasureTheory.L2.integrable_inner w.aSecondDerivLp w.valueL2
    have hi1 := MeasureTheory.integral_sub (h_in_tv.sub (h_φw.const_mul (s * lam))) h_in_av
    have hi2 := MeasureTheory.integral_sub h_in_tv (h_φw.const_mul (s * lam))
    simp only [Pi.sub_apply, MeasureTheory.integral_const_mul] at hi1 hi2
    rw [hcon, hi1, hi2, w.integral_inner_aSecondDerivLp_valueL2]; ring
  have hcs_ηG : lam * (∫ t in Set.Ioo (0 : ℝ) T, ⟪ηG t, w.valueL2 t⟫_ℝ) ≤
      (1 / 2 : ℝ) * (∫ t in Set.Ioo (0 : ℝ) T, ‖ηG t‖ ^ 2) +
        (lam ^ 2 / 2) * ∫ t in Set.Ioo (0 : ℝ) T, ‖w.valueL2 t‖ ^ 2 := by
    have hpt : (fun t ↦ lam * ⟪ηG t, w.valueL2 t⟫_ℝ) ≤
        fun t ↦ (1 / 2 : ℝ) * ‖ηG t‖ ^ 2 + (lam ^ 2 / 2) * ‖w.valueL2 t‖ ^ 2 := fun t ↦ by
      have h1 : lam * ⟪ηG t, w.valueL2 t⟫_ℝ ≤ |lam| * ‖ηG t‖ * ‖w.valueL2 t‖ := by
        calc lam * ⟪ηG t, w.valueL2 t⟫_ℝ
            ≤ |lam * ⟪ηG t, w.valueL2 t⟫_ℝ| := le_abs_self _
          _ = |lam| * |⟪ηG t, w.valueL2 t⟫_ℝ| := abs_mul _ _
          _ ≤ |lam| * (‖ηG t‖ * ‖w.valueL2 t‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _ = |lam| * ‖ηG t‖ * ‖w.valueL2 t‖ := by ring
      have h2 : |lam| * ‖ηG t‖ * ‖w.valueL2 t‖ ≤
          (1 / 2 : ℝ) * ‖ηG t‖ ^ 2 + (lam ^ 2 / 2) * ‖w.valueL2 t‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖ηG t‖ - |lam| * ‖w.valueL2 t‖), sq_abs lam]
      exact h1.trans h2
    have h_in_ηv : Integrable (fun t ↦ ⟪ηG t, w.valueL2 t⟫_ℝ)
        (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
      MeasureTheory.L2.integrable_inner ηG w.valueL2
    have hmono := MeasureTheory.integral_mono (h_in_ηv.const_mul lam)
      ((h_ηG.const_mul (1 / 2 : ℝ)).add (h_w.const_mul (lam ^ 2 / 2))) hpt
    have hadd := MeasureTheory.integral_add
      (h_ηG.const_mul (1 / 2 : ℝ)) (h_w.const_mul (lam ^ 2 / 2))
    simp only [Pi.add_apply, MeasureTheory.integral_const_mul] at hadd hmono
    exact hmono.trans_eq hadd
  have hwt_val_bd : -((lam / 2) * (‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 -
        ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2)) ≤ B := by
    have hφT : 1 ≤ carlemanWeight lam T := one_le_carlemanWeight hlam hT.le
    have ha0 : 0 ≤ ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 := sq_nonneg _
    have haT : 0 ≤ ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 := sq_nonneg _
    have h1 : ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤
        carlemanWeight lam T * ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 :=
      le_mul_of_one_le_left haT hφT
    have h2 : lam / 2 ≤ s * lam := by nlinarith only [hs, hlam]
    have hhalf : (lam / 2) * (‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
          ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2) ≤
        s * lam * (carlemanWeight lam T * ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
          ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) :=
      mul_le_mul h2 (by linarith only [h1]) (by linarith only [ha0, haT])
        (mul_nonneg (by linarith only [hs]) hlam)
    have hnn_d1 : 0 ≤ ‖w.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 := sq_nonneg _
    have hnn_d0 : 0 ≤ ‖w.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 := sq_nonneg _
    have hneg_le : -((lam / 2) * (‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 -
          ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2)) ≤
        (lam / 2) * (‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
          ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2) := by
      nlinarith only [hlam, haT]
    linarith only [hneg_le, hhalf, hnn_d1, hnn_d0, hB_def]
  have htv := w.two_mul_integral_inner_timeDerivL2_valueL2 hT
  have hlin : lam * ∫ t in Set.Ioo (0 : ℝ) T, ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ =
      (lam / 2) * (‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 -
        ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) := by
    calc lam * ∫ t in Set.Ioo (0 : ℝ) T, ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ
        = (lam / 2) * (2 * ∫ t in Set.Ioo (0 : ℝ) T, ⟪w.timeDerivL2 t, w.valueL2 t⟫_ℝ) := by ring
      _ = _ := by rw [htv]
  have hw_le_φw : ∫ t in Set.Ioo (0 : ℝ) T, ‖w.valueL2 t‖ ^ 2 ≤
      ∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2 :=
    setIntegral_mono_on h_w h_φw measurableSet_Ioo fun t ht ↦
      le_mul_of_one_le_left (sq_nonneg _) (one_le_carlemanWeight hlam ht.1.le)
  have h_l2 : (lam ^ 2 / 2) * ∫ t in Set.Ioo (0 : ℝ) T, ‖w.valueL2 t‖ ^ 2 ≤
      (lam ^ 2 / 2) * ∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hw_le_φw (by positivity)
  have hφw_nn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (carlemanWeight_pos _ _).le (sq_nonneg _)
  have h_s2 : (lam ^ 2 / 2) *
        ∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2 ≤
      (1 / 2 : ℝ) * (s * lam ^ 2 *
        ∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2) := by
    have h1 : lam ^ 2 / 2 ≤ s * lam ^ 2 / 2 := by nlinarith only [hs, sq_nonneg lam]
    calc (lam ^ 2 / 2) * ∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2
        ≤ (s * lam ^ 2 / 2) *
            ∫ t in Set.Ioo (0 : ℝ) T, carlemanWeight lam t * ‖w.valueL2 t‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 hφw_nn
      _ = _ := by ring
  have hB_nn : 0 ≤ B := by
    have hφT : 0 ≤ carlemanWeight lam T := (carlemanWeight_pos _ _).le
    have hs0 : 0 ≤ s := by linarith only [hs]
    rw [hB_def]; positivity
  linarith only [hinner_ηG, hcs_ηG, hlin, hwt_val_bd, hsw_bd, h_l2, h_s2, hB_nn]

private theorem carlemanEstimate_stepA {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ}
    (hT : 0 < T) {lam s : ℝ} (hlam : 1 ≤ lam) (hs : 2 ≤ s) (u : SpaceTimeH2H1 ha T)
    (G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)))
    (hsol : IsLinearBackwardSol T u G) :
    ∫ t in Set.Ioo (0 : ℝ) T,
        ((1 / (s * carlemanWeight lam t)) * ‖u.timeDerivL2 t‖ ^ 2 +
          (1 / (s * carlemanWeight lam t)) * ‖u.aSecondDerivLp t‖ ^ 2 +
          lam * ‖u.derivLp t‖ ^ 2 +
          s * lam ^ 2 * carlemanWeight lam t * ‖u.valueL2 t‖ ^ 2) *
          Real.exp (2 * s * carlemanWeight lam t) ≤
      32 * (∫ t in Set.Ioo (0 : ℝ) T, ‖G t‖ ^ 2 * Real.exp (2 * s * carlemanWeight lam t)) +
        32 * (s * lam *
            (carlemanWeight lam T * ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 *
                Real.exp (2 * s * carlemanWeight lam T) +
              ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s)) +
          ‖u.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 *
            Real.exp (2 * s * carlemanWeight lam T) +
          ‖u.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s)) := by
  let η : ℝ → ℝ := fun t ↦ Real.exp (s * carlemanWeight lam t)
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_exp_mul_carlemanWeight lam s
  let w : SpaceTimeH2H1 ha T := u.mulSmooth hη
  let φ : ℝ → ℝ := carlemanWeight lam
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_carlemanWeight lam
  let φw := lpMulSmooth T hφ w.valueL2
  let ηG := lpMulSmooth T hη G
  let pPlus := -(s * lam) • φw - w.aSecondDerivLp
  have hsol_ae : (fun t ↦ u.timeDerivL2 t - u.aSecondDerivLp t)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)] G := by
    rw [isLinearBackwardSol_iff] at hsol
    filter_upwards [Lp.coeFn_sub u.timeDerivL2 u.aSecondDerivLp] with t ht
    rw [← hsol]; exact ht.symm
  have hp_ae : (pPlus : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t ↦ -(s * lam) • (φ t • w.valueL2 t) - w.aSecondDerivLp t := by
    filter_upwards [Lp.coeFn_sub (-(s * lam) • φw) w.aSecondDerivLp,
      Lp.coeFn_smul (-(s * lam)) φw, lpMulSmooth_ae T hφ w.valueL2] with t h1 h2 h3
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, neg_smul]
  have hsplit : w.timeDerivL2 + pPlus = ηG := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add w.timeDerivL2 pPlus, hp_ae, lpMulSmooth_ae T hη G,
      u.timeDerivL2_mulSmooth_ae hη, u.valueL2_mulSmooth_ae hη, u.aSecondDerivLp_mulSmooth_ae hη,
      hsol_ae] with t h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.add_apply, h2, h3, h4, h5, h6, deriv_exp_mul_carlemanWeight]
    calc ((s * lam * φ t * η t) • u.valueL2 t + η t • u.timeDerivL2 t) +
          (-(s * lam) • (φ t • (η t • u.valueL2 t)) - η t • u.aSecondDerivLp t)
        = η t • (u.timeDerivL2 t - u.aSecondDerivLp t) := by
          simp only [smul_smul, neg_mul, neg_smul, smul_sub, mul_assoc]; abel
      _ = η t • G t := by rw [h7]
  have hs0 : 0 ≤ s := by linarith only [hs]
  have hlam0 : 0 ≤ lam := by linarith only [hlam]
  have hJ_comb := stepA_w_comb hT hlam0 hs w ηG hsplit
  have hwt_nn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) T, ‖w.timeDerivL2 t‖ ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hpp_nn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) T, ‖pPlus t‖ ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hsw_bd : s * lam ^ 2 * (∫ t in Set.Ioo (0 : ℝ) T, φ t * ‖w.valueL2 t‖ ^ 2) ≤
      (∫ t in Set.Ioo (0 : ℝ) T, ‖ηG t‖ ^ 2) +
        (s * lam * (φ T * ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
            ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) +
          ‖w.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
          ‖w.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) := by
    linarith only [hJ_comb, hwt_nn, hpp_nn]
  have h_abs_bd := stepA_w_abs hT hlam0 hs w ηG hsplit rfl hsw_bd
  have h_ut_int := stepA_div_bound hT hlam0 hs u.timeDerivL2 w.timeDerivL2 w.valueL2 (by
    filter_upwards [u.timeDerivL2_mulSmooth_ae hη, u.valueL2_mulSmooth_ae hη] with t h1 h2
    dsimp only [w]
    rw [h1, h2, deriv_exp_mul_carlemanWeight]
    simp only [smul_smul, η]; abel)
  have h_axx_int := stepA_div_bound hT hlam0 hs u.aSecondDerivLp (-pPlus) w.valueL2 (by
    filter_upwards [u.aSecondDerivLp_mulSmooth_ae hη, Lp.coeFn_neg pPlus, hp_ae] with t h1 h2 h3
    rw [h2, Pi.neg_apply, h3, h1]
    dsimp only [φ, η]; module)
  have h_p_neg : ∫ t in Set.Ioo (0 : ℝ) T, ‖(-pPlus) t‖ ^ 2 =
      ∫ t in Set.Ioo (0 : ℝ) T, ‖pPlus t‖ ^ 2 := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (Lp.coeFn_neg pPlus)] with t ht hmem
    rw [ht hmem, Pi.neg_apply, norm_neg]
  rw [h_p_neg] at h_axx_int
  have hR : ∫ t in Set.Ioo (0 : ℝ) T, ‖ηG t‖ ^ 2 =
      ∫ t in Set.Ioo (0 : ℝ) T, ‖G t‖ ^ 2 * Real.exp (2 * s * φ t) := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (lpMulSmooth_ae T hη G)] with t ht hmem
    rw [ht hmem, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_comm (η t ^ 2),
      ← Real.exp_nat_mul]
    dsimp only [η, φ]; rw [carlemanWeight_apply]; congr 2; ring
  have h_wx_eq : ∫ t in Set.Ioo (0 : ℝ) T, ‖w.derivLp t‖ ^ 2 =
      ∫ t in Set.Ioo (0 : ℝ) T, ‖u.derivLp t‖ ^ 2 * Real.exp (2 * s * φ t) := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (u.derivLp_mulSmooth_ae hη)]
      with t ht hmem
    have hηsq : η t ^ 2 = Real.exp (2 * s * φ t) := by
      dsimp only [η]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [ht hmem, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_comm (η t ^ 2),
      hηsq]
  have h_w_eq : ∫ t in Set.Ioo (0 : ℝ) T, φ t * ‖w.valueL2 t‖ ^ 2 =
      ∫ t in Set.Ioo (0 : ℝ) T, φ t * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t) := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (u.valueL2_mulSmooth_ae hη)]
      with t ht hmem
    have hηsq : η t ^ 2 = Real.exp (2 * s * φ t) := by
      dsimp only [η]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [ht hmem, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← mul_assoc,
      mul_comm (φ t) (η t ^ 2), hηsq]; ring
  have hint_ut := integrableOn_div_carleman hT lam s (2 * s) (by linarith only [hs]) u.timeDerivL2
  have hint_axx := integrableOn_div_carleman hT lam s (2 * s) (by linarith only [hs])
    u.aSecondDerivLp
  have hint_ux := integrableOn_carleman hT lam (2 * s) 0 u.derivLp
  have hint_u0 := integrableOn_carleman hT lam (2 * s) 1 u.valueL2
  have hlhs_eq :
      ∫ t in Set.Ioo (0 : ℝ) T,
          ((1 / (s * φ t)) * ‖u.timeDerivL2 t‖ ^ 2 + (1 / (s * φ t)) * ‖u.aSecondDerivLp t‖ ^ 2 +
            lam * ‖u.derivLp t‖ ^ 2 + s * lam ^ 2 * φ t * ‖u.valueL2 t‖ ^ 2) *
            Real.exp (2 * s * φ t) =
        (∫ t in Set.Ioo (0 : ℝ) T, (1 / (s * φ t)) * ‖u.timeDerivL2 t‖ ^ 2 *
            Real.exp (2 * s * φ t)) +
          (∫ t in Set.Ioo (0 : ℝ) T, (1 / (s * φ t)) * ‖u.aSecondDerivLp t‖ ^ 2 *
            Real.exp (2 * s * φ t)) +
          lam * (∫ t in Set.Ioo (0 : ℝ) T, ‖u.derivLp t‖ ^ 2 * Real.exp (2 * s * φ t)) +
          s * lam ^ 2 *
            (∫ t in Set.Ioo (0 : ℝ) T, φ t * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) := by
    have hfun : (fun t ↦ ((1 / (s * φ t)) * ‖u.timeDerivL2 t‖ ^ 2 +
            (1 / (s * φ t)) * ‖u.aSecondDerivLp t‖ ^ 2 +
            lam * ‖u.derivLp t‖ ^ 2 + s * lam ^ 2 * φ t * ‖u.valueL2 t‖ ^ 2) *
            Real.exp (2 * s * φ t)) =
        fun t ↦ ((1 / (s * φ t)) * ‖u.timeDerivL2 t‖ ^ 2 * Real.exp (2 * s * φ t) +
            (1 / (s * φ t)) * ‖u.aSecondDerivLp t‖ ^ 2 * Real.exp (2 * s * φ t) +
            lam * (carlemanWeight lam t ^ 0 * ‖u.derivLp t‖ ^ 2 * Real.exp (2 * s * φ t))) +
          (s * lam ^ 2) *
            (carlemanWeight lam t ^ 1 * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) := by
      ext t; dsimp only [φ]; simp only [pow_zero, one_mul, pow_one]; ring
    simp only [pow_zero, one_mul, pow_one] at hfun
    have hi1 := MeasureTheory.integral_add
      ((hint_ut.add hint_axx).add (hint_ux.const_mul lam)) (hint_u0.const_mul (s * lam ^ 2))
    have hi2 := MeasureTheory.integral_add (hint_ut.add hint_axx) (hint_ux.const_mul lam)
    have hi3 := MeasureTheory.integral_add hint_ut hint_axx
    simp only [Pi.add_apply, MeasureTheory.integral_const_mul, pow_zero, one_mul, pow_one]
      at hi1 hi2 hi3
    dsimp only [φ] at hfun ⊢
    rw [hfun, hi1, hi2, hi3]
  have hB_eq :
      s * lam * (φ T * ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
            ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) +
          ‖w.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
          ‖w.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 =
        s * lam * (φ T * ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s * φ T) +
            ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s)) +
          ‖u.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s * φ T) +
          ‖u.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s) := by
    have hηT : ‖η T‖ ^ 2 = Real.exp (2 * s * φ T) := by
      dsimp only [η]; rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 1; ring
    have hη0 : ‖η 0‖ ^ 2 = Real.exp (2 * s) := by
      dsimp only [η, φ]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, carlemanWeight_apply, mul_zero,
        Real.exp_zero, mul_one, ← Real.exp_nat_mul]
      norm_cast
    dsimp only [w]
    rw [u.atL2_mulSmooth hT hη, u.atL2_mulSmooth hT hη,
      u.atDeriv_mulSmooth hT hη, u.atDeriv_mulSmooth hT hη]
    simp only [norm_smul, mul_pow, hηT, hη0]
    ring
  have h_wx_nn : 0 ≤ lam * ∫ t in Set.Ioo (0 : ℝ) T, ‖w.derivLp t‖ ^ 2 :=
    mul_nonneg hlam0 (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
  have hR_nn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) T, ‖ηG t‖ ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ s * lam * (φ T * ‖w.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
        ‖w.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) +
      ‖w.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
      ‖w.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 := by
    have : 0 ≤ φ T := (carlemanWeight_pos _ _).le; positivity
  rw [hlhs_eq, ← h_wx_eq, ← h_w_eq, ← hR, ← hB_eq]
  linarith only [h_ut_int, h_axx_int, hJ_comb, hsw_bd, h_abs_bd, h_wx_nn, hR_nn, hB_nn]

/-- Sharp global Carleman estimate (`Identication_HJ.tex:197-205`, Lemma `lem1`) with a
universal bulk constant `C_bulk` independent of `a, T, lam, s`, and boundary constant `C_bdry`
depending on `lam, T`. -/
theorem carlemanEstimate_sharp :
    ∃ C_bulk : ℝ, 0 < C_bulk ∧ ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ {a : ℝ → ℝ} {ha : IsDegenerateWeight a} {T : ℝ} (hT : 0 < T) (lam : ℝ),
        lam₀ < lam →
        ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ C_bdry : ℝ, 0 < C_bdry ∧
          ∀ (s : ℝ), s₀ ≤ s →
            ∀ (u : SpaceTimeH2H1 ha T)
              (G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))),
              IsLinearBackwardSol T u G →
              carlemanBulkLHS T a lam s u ≤
                C_bulk * (∫ t in Set.Ioo (0 : ℝ) T,
                  s * carlemanWeight lam t * ‖G t‖ ^ 2 *
                    Real.exp (2 * s * carlemanWeight lam t)) +
                  C_bdry * s *
                    ((s * lam * carlemanWeight lam T *
                          ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
                        ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2) *
                        Real.exp (2 * s * carlemanWeight lam T) +
                      (s * lam * ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
                        ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) *
                        Real.exp (2 * s)) := by
  refine ⟨128, by norm_num, 1, by norm_num, fun {a} {ha} {T} hT lam hlam ↦ ?_⟩
  refine ⟨33, by norm_num, 64 * carlemanWeight lam T,
    mul_pos (by norm_num) (carlemanWeight_pos _ _), fun s hs u G hsol ↦ ?_⟩
  let φ : ℝ → ℝ := carlemanWeight lam
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (lam * t / 2)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_half_carlemanWeight lam
  let v : SpaceTimeH2H1 ha T := u.mulSmooth hψ
  let Gv : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T)) :=
    lpMulSmooth T hψ G + (lam / 2) • lpMulSmooth T hψ u.valueL2
  have hsol_ae : (fun t ↦ u.timeDerivL2 t - u.aSecondDerivLp t)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)] G := by
    rw [isLinearBackwardSol_iff] at hsol
    filter_upwards [Lp.coeFn_sub u.timeDerivL2 u.aSecondDerivLp] with t ht
    rw [← hsol]; exact ht.symm
  have hGv_ae : (Gv : ℝ → L2InvWeight a) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)]
      fun t ↦ ψ t • G t + (lam / 2) • (ψ t • u.valueL2 t) := by
    filter_upwards [Lp.coeFn_add (lpMulSmooth T hψ G) ((lam / 2) • lpMulSmooth T hψ u.valueL2),
      Lp.coeFn_smul (lam / 2) (lpMulSmooth T hψ u.valueL2), lpMulSmooth_ae T hψ G,
      lpMulSmooth_ae T hψ u.valueL2] with t h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4]
  have hv_sol : IsLinearBackwardSol T v Gv := by
    rw [isLinearBackwardSol_iff]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub v.timeDerivL2 v.aSecondDerivLp, hGv_ae,
      u.timeDerivL2_mulSmooth_ae hψ, u.aSecondDerivLp_mulSmooth_ae hψ, hsol_ae]
      with t h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4, deriv_half_carlemanWeight]
    calc ((lam / 2 * ψ t) • u.valueL2 t + ψ t • u.timeDerivL2 t) - ψ t • u.aSecondDerivLp t
        = ψ t • (u.timeDerivL2 t - u.aSecondDerivLp t) + (lam / 2) • (ψ t • u.valueL2 t) := by
          simp only [smul_smul, smul_sub]; abel
      _ = ψ t • G t + (lam / 2) • (ψ t • u.valueL2 t) := by rw [h5]
  have hstepA := carlemanEstimate_stepA hT hlam.le (by linarith) v Gv hv_sol
  have hs0 : 0 ≤ s := by linarith
  have hlam0 : 0 ≤ lam := by linarith
  have hψsq : ∀ t, ψ t ^ 2 = φ t := fun t ↦ by
    dsimp only [ψ, φ]; rw [carlemanWeight_apply, ← Real.exp_nat_mul]; congr 1; ring
  have hint_g := integrableOn_carleman hT lam (2 * s) 1 G
  have hint_u := integrableOn_carleman hT lam (2 * s) 1 u.valueL2
  have hint_u0 := integrableOn_carleman hT lam (2 * s) 0 u.valueL2
  have hint_u2 := integrableOn_carleman hT lam (2 * s) 2 u.valueL2
  have hint_ut := integrableOn_carleman hT lam (2 * s) 0 u.timeDerivL2
  have hint_ua := integrableOn_carleman hT lam (2 * s) 0 u.aSecondDerivLp
  have hint_ux := integrableOn_carleman hT lam (2 * s) 1 u.derivLp
  have hGv_bound : ∫ t in Set.Ioo (0 : ℝ) T, ‖Gv t‖ ^ 2 * Real.exp (2 * s * φ t) ≤
      2 * (∫ t in Set.Ioo (0 : ℝ) T, φ t * ‖G t‖ ^ 2 * Real.exp (2 * s * φ t)) +
        (lam ^ 2 / 2) * ∫ t in Set.Ioo (0 : ℝ) T,
          φ t * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t) := by
    have hint_l := integrableOn_carleman hT lam (2 * s) 0 Gv
    simp only [pow_zero, one_mul, pow_one] at hint_l hint_g hint_u
    have hpt : (fun t ↦ ‖Gv t‖ ^ 2 * Real.exp (2 * s * φ t))
        ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)] fun t ↦
          2 * (φ t * ‖G t‖ ^ 2 * Real.exp (2 * s * φ t)) +
            (lam ^ 2 / 2) * (φ t * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) := by
      filter_upwards [hGv_ae] with t ht
      have htri := norm_add_sq_le_two (ψ t • G t) ((lam / 2) • (ψ t • u.valueL2 t))
      have h1 : ‖ψ t • G t‖ ^ 2 = φ t * ‖G t‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hψsq]
      have h2 : ‖(lam / 2) • (ψ t • u.valueL2 t)‖ ^ 2 =
          (lam ^ 2 / 4) * (φ t * ‖u.valueL2 t‖ ^ 2) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_pow, hψsq]; ring
      have hexp_nn : 0 ≤ Real.exp (2 * s * φ t) := (Real.exp_pos _).le
      rw [ht]; nlinarith [htri, h1, h2]
    have hmono : ∫ t in Set.Ioo (0 : ℝ) T, ‖Gv t‖ ^ 2 * Real.exp (2 * s * φ t) ≤
        ∫ t in Set.Ioo (0 : ℝ) T, (2 * (φ t * ‖G t‖ ^ 2 * Real.exp (2 * s * φ t)) +
          (lam ^ 2 / 2) * (φ t * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t))) :=
      MeasureTheory.integral_mono_ae hint_l
        ((hint_g.const_mul 2).add (hint_u.const_mul (lam ^ 2 / 2))) hpt
    rw [MeasureTheory.integral_add (hint_g.const_mul 2) (hint_u.const_mul (lam ^ 2 / 2)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    dsimp only [φ] at hmono ⊢; exact hmono
  have hlhs_pt :
      (fun t ↦ (‖u.timeDerivL2 t‖ ^ 2 + ‖u.aSecondDerivLp t‖ ^ 2 +
          s * lam * φ t * ‖u.derivLp t‖ ^ 2 +
          2 * (s ^ 2 * lam ^ 2 * φ t ^ 2 * ‖u.valueL2 t‖ ^ 2)) * Real.exp (2 * s * φ t))
      ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) T)] fun t ↦
        2 * s * (((1 / (s * φ t)) * ‖v.timeDerivL2 t‖ ^ 2 +
            (1 / (s * φ t)) * ‖v.aSecondDerivLp t‖ ^ 2 + lam * ‖v.derivLp t‖ ^ 2 +
            s * lam ^ 2 * φ t * ‖v.valueL2 t‖ ^ 2) * Real.exp (2 * s * φ t)) +
          (lam ^ 2 / 2) * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t) := by
    filter_upwards [u.timeDerivL2_mulSmooth_ae hψ, u.valueL2_mulSmooth_ae hψ,
      u.derivLp_mulSmooth_ae hψ, u.aSecondDerivLp_mulSmooth_ae hψ] with t h1 h2 h3 h4
    have hut_eq : ψ t • u.timeDerivL2 t = v.timeDerivL2 t - (lam / 2) • (ψ t • u.valueL2 t) := by
      rw [h1, deriv_half_carlemanWeight, smul_smul]; abel
    have hL : ‖ψ t • u.timeDerivL2 t‖ ^ 2 = φ t * ‖u.timeDerivL2 t‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hψsq]
    have htri := norm_sub_sq_le_two (v.timeDerivL2 t) ((lam / 2) • (ψ t • u.valueL2 t))
    have hR : ‖(lam / 2) • (ψ t • u.valueL2 t)‖ ^ 2 =
        (lam ^ 2 / 4) * (φ t * ‖u.valueL2 t‖ ^ 2) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_pow, hψsq]; ring
    have hφ_pos := carlemanWeight_pos lam t
    have hφ_ne : φ t ≠ 0 := hφ_pos.ne'
    have hs_ne : s ≠ 0 := by linarith
    have hut_div : ‖u.timeDerivL2 t‖ ^ 2 ≤
        (2 / φ t) * ‖v.timeDerivL2 t‖ ^ 2 + (lam ^ 2 / 2) * ‖u.valueL2 t‖ ^ 2 := by
      have hmul : φ t * ‖u.timeDerivL2 t‖ ^ 2 ≤
          2 * ‖v.timeDerivL2 t‖ ^ 2 + (lam ^ 2 / 2) * (φ t * ‖u.valueL2 t‖ ^ 2) := by
        rw [← hL, hut_eq]; linarith [htri, hR]
      calc ‖u.timeDerivL2 t‖ ^ 2
          = (φ t * ‖u.timeDerivL2 t‖ ^ 2) / φ t := (mul_div_cancel_left₀ _ hφ_ne).symm
        _ ≤ (2 * ‖v.timeDerivL2 t‖ ^ 2 + (lam ^ 2 / 2) * (φ t * ‖u.valueL2 t‖ ^ 2)) / φ t := by
            gcongr
        _ = (2 / φ t) * ‖v.timeDerivL2 t‖ ^ 2 + (lam ^ 2 / 2) * ‖u.valueL2 t‖ ^ 2 := by
            field_simp
    have hnorm_v : ‖v.valueL2 t‖ ^ 2 = φ t * ‖u.valueL2 t‖ ^ 2 := by
      rw [h2, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hψsq]
    have hnorm_vx : ‖v.derivLp t‖ ^ 2 = φ t * ‖u.derivLp t‖ ^ 2 := by
      rw [h3, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hψsq]
    have hnorm_va : ‖v.aSecondDerivLp t‖ ^ 2 = φ t * ‖u.aSecondDerivLp t‖ ^ 2 := by
      rw [h4, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hψsq]
    have h1' : (2 / φ t) * ‖v.timeDerivL2 t‖ ^ 2 =
        2 * s * ((1 / (s * φ t)) * ‖v.timeDerivL2 t‖ ^ 2) := by field_simp
    have h2' : ‖u.aSecondDerivLp t‖ ^ 2 ≤
        2 * s * ((1 / (s * φ t)) * (φ t * ‖u.aSecondDerivLp t‖ ^ 2)) := by
      have : 2 * s * ((1 / (s * φ t)) * (φ t * ‖u.aSecondDerivLp t‖ ^ 2)) =
          2 * ‖u.aSecondDerivLp t‖ ^ 2 := by field_simp
      rw [this]; linarith [sq_nonneg ‖u.aSecondDerivLp t‖]
    have h3' : s * lam * φ t * ‖u.derivLp t‖ ^ 2 ≤
        2 * s * (lam * (φ t * ‖u.derivLp t‖ ^ 2)) := by
      have : 0 ≤ s * lam * φ t * ‖u.derivLp t‖ ^ 2 := by positivity
      linarith
    have hexp_nn : 0 ≤ Real.exp (2 * s * φ t) := (Real.exp_pos _).le
    have hcore : ‖u.timeDerivL2 t‖ ^ 2 + ‖u.aSecondDerivLp t‖ ^ 2 +
          s * lam * φ t * ‖u.derivLp t‖ ^ 2 +
          2 * (s ^ 2 * lam ^ 2 * φ t ^ 2 * ‖u.valueL2 t‖ ^ 2) ≤
        2 * s * ((1 / (s * φ t)) * ‖v.timeDerivL2 t‖ ^ 2 +
            (1 / (s * φ t)) * ‖v.aSecondDerivLp t‖ ^ 2 + lam * ‖v.derivLp t‖ ^ 2 +
            s * lam ^ 2 * φ t * ‖v.valueL2 t‖ ^ 2) +
          (lam ^ 2 / 2) * ‖u.valueL2 t‖ ^ 2 := by
      rw [hnorm_v, hnorm_vx, hnorm_va]; linarith [hut_div, h1', h2', h3']
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hcore hexp_nn
      _ = _ := by ring
  have hint_vt : IntegrableOn (fun t ↦ (1 / (s * φ t)) * ‖v.timeDerivL2 t‖ ^ 2 *
      Real.exp (2 * s * φ t)) (Set.Ioo (0 : ℝ) T) :=
    integrableOn_div_carleman hT lam s (2 * s) (by linarith) v.timeDerivL2
  have hint_va : IntegrableOn (fun t ↦ (1 / (s * φ t)) * ‖v.aSecondDerivLp t‖ ^ 2 *
      Real.exp (2 * s * φ t)) (Set.Ioo (0 : ℝ) T) :=
    integrableOn_div_carleman hT lam s (2 * s) (by linarith) v.aSecondDerivLp
  have hint_vx := integrableOn_carleman hT lam (2 * s) 0 v.derivLp
  have hint_v2 := integrableOn_carleman hT lam (2 * s) 1 v.valueL2
  simp only [pow_zero, one_mul, pow_one] at hint_ut hint_ua hint_ux hint_u0 hint_u hint_vx hint_v2
  have hint_stepA : IntegrableOn (fun t ↦
      ((1 / (s * φ t)) * ‖v.timeDerivL2 t‖ ^ 2 + (1 / (s * φ t)) * ‖v.aSecondDerivLp t‖ ^ 2 +
        lam * ‖v.derivLp t‖ ^ 2 + s * lam ^ 2 * φ t * ‖v.valueL2 t‖ ^ 2) *
        Real.exp (2 * s * φ t)) (Set.Ioo (0 : ℝ) T) :=
    (((hint_vt.add hint_va).add (hint_vx.const_mul lam)).add
      (hint_v2.const_mul (s * lam ^ 2))).congr_fun_ae
        (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; dsimp only [φ]; ring)
  have hint_lhs1 : IntegrableOn (fun t ↦ (‖u.timeDerivL2 t‖ ^ 2 + ‖u.aSecondDerivLp t‖ ^ 2 +
        s * lam * φ t * ‖u.derivLp t‖ ^ 2 +
        s ^ 2 * lam ^ 2 * φ t ^ 2 * ‖u.valueL2 t‖ ^ 2) * Real.exp (2 * s * φ t))
      (Set.Ioo (0 : ℝ) T) :=
    (((hint_ut.add hint_ua).add (hint_ux.const_mul (s * lam))).add
      (hint_u2.const_mul (s ^ 2 * lam ^ 2))).congr_fun_ae
        (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; dsimp only [φ]; ring)
  have hint_lhs2 : IntegrableOn (fun t ↦ (‖u.timeDerivL2 t‖ ^ 2 + ‖u.aSecondDerivLp t‖ ^ 2 +
        s * lam * φ t * ‖u.derivLp t‖ ^ 2 +
        2 * (s ^ 2 * lam ^ 2 * φ t ^ 2 * ‖u.valueL2 t‖ ^ 2)) * Real.exp (2 * s * φ t))
      (Set.Ioo (0 : ℝ) T) :=
    (hint_lhs1.add (hint_u2.const_mul (s ^ 2 * lam ^ 2))).congr_fun_ae
      (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; dsimp only [φ]; ring)
  have hmono := MeasureTheory.integral_mono_ae hint_lhs2
    ((hint_stepA.const_mul (2 * s)).add (hint_u0.const_mul (lam ^ 2 / 2)))
    (hlhs_pt.mono fun t ht ↦ by
      simp only [Pi.add_apply]; dsimp only [φ] at ht ⊢; linarith)
  simp only [Pi.add_apply] at hmono
  rw [MeasureTheory.integral_add (hint_stepA.const_mul (2 * s)) (hint_u0.const_mul (lam ^ 2 / 2)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  have hlhs2_eq :
      ∫ t in Set.Ioo (0 : ℝ) T, (‖u.timeDerivL2 t‖ ^ 2 + ‖u.aSecondDerivLp t‖ ^ 2 +
          s * lam * φ t * ‖u.derivLp t‖ ^ 2 +
          2 * (s ^ 2 * lam ^ 2 * φ t ^ 2 * ‖u.valueL2 t‖ ^ 2)) * Real.exp (2 * s * φ t) =
        carlemanBulkLHS T a lam s u +
          s ^ 2 * lam ^ 2 *
            (∫ t in Set.Ioo (0 : ℝ) T, φ t ^ 2 * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) := by
    rw [carlemanBulkLHS_def, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add hint_lhs1 (hint_u2.const_mul (s ^ 2 * lam ^ 2))]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun t _ ↦ by
      dsimp only [φ]; ring)
  have h_absorb :
      2 * s * (32 * (lam ^ 2 / 2) *
          (∫ t in Set.Ioo (0 : ℝ) T, φ t * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t))) +
        (lam ^ 2 / 2) * (∫ t in Set.Ioo (0 : ℝ) T, ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) ≤
      s ^ 2 * lam ^ 2 *
        ∫ t in Set.Ioo (0 : ℝ) T, φ t ^ 2 * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t) := by
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) T,
        32 * s * lam ^ 2 * (φ t * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) +
          (lam ^ 2 / 2) * (‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) ≤
        (s ^ 2 * lam ^ 2) * (φ t ^ 2 * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) := by
      intro t ht
      have hφ_ge : 1 ≤ φ t := one_le_carlemanWeight hlam0 ht.1.le
      have hφ_sq : φ t ≤ φ t ^ 2 := by nlinarith only [hφ_ge]
      have h1_sq : 1 ≤ φ t ^ 2 := by nlinarith only [hφ_ge]
      have hnn : 0 ≤ lam ^ 2 * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t) := by positivity
      have hsφ : 1 ≤ s * φ t ^ 2 := by nlinarith only [hs, h1_sq]
      have hA : 32 * s * (φ t * (lam ^ 2 * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t))) ≤
          32 * s * (φ t ^ 2 * (lam ^ 2 * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t))) := by
        gcongr
      have hB : (1 / 2 : ℝ) * (lam ^ 2 * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) ≤
          (1 / 2 : ℝ) * (s * φ t ^ 2) * (lam ^ 2 * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) :=
        mul_le_mul_of_nonneg_right (by linarith only [hsφ]) hnn
      have hA' : 32 * s * lam ^ 2 * (φ t * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) =
          32 * s * (φ t * (lam ^ 2 * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t))) := by ring
      calc 32 * s * lam ^ 2 * (φ t * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) +
              (lam ^ 2 / 2) * (‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t))
          ≤ (32 + 1 / 2) * s * φ t ^ 2 *
              (lam ^ 2 * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) := by
            linarith only [hA, hB, hA']
        _ ≤ s * s * φ t ^ 2 * (lam ^ 2 * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) := by
            gcongr; linarith only [hs]
        _ = _ := by ring
    have hmon := setIntegral_mono_on
      ((hint_u.const_mul (32 * s * lam ^ 2)).add (hint_u0.const_mul (lam ^ 2 / 2)))
      (hint_u2.const_mul (s ^ 2 * lam ^ 2)) measurableSet_Ioo hpt
    have hadd := MeasureTheory.integral_add
      (hint_u.const_mul (32 * s * lam ^ 2)) (hint_u0.const_mul (lam ^ 2 / 2))
    simp only [Pi.add_apply, MeasureTheory.integral_const_mul] at hmon hadd
    have hrhs : 2 * s * (32 * (lam ^ 2 / 2) *
          ∫ t in Set.Ioo (0 : ℝ) T, φ t * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) =
        32 * s * lam ^ 2 *
          ∫ t in Set.Ioo (0 : ℝ) T, φ t * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t) := by ring
    dsimp only [φ] at hmon hadd hrhs ⊢
    linarith [hmon, hadd, hrhs]
  have hG_s : 2 * s * (32 * 2 *
        ∫ t in Set.Ioo (0 : ℝ) T, φ t * ‖G t‖ ^ 2 * Real.exp (2 * s * φ t)) =
      128 * ∫ t in Set.Ioo (0 : ℝ) T, s * φ t * ‖G t‖ ^ 2 * Real.exp (2 * s * φ t) := by
    conv_lhs => rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    conv_rhs => rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun t _ ↦ by ring)
  have hbdry_v :
      2 * s * (32 * (s * lam * (φ T * ‖v.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 *
              Real.exp (2 * s * φ T) +
            ‖v.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s)) +
          ‖v.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s * φ T) +
          ‖v.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s))) ≤
      (64 * φ T) * s *
        ((s * lam * φ T * ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
            ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2) * Real.exp (2 * s * φ T) +
          (s * lam * ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
            ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) * Real.exp (2 * s)) := by
    have hφT : 1 ≤ φ T := one_le_carlemanWeight hlam0 hT.le
    have hψ0 : ψ 0 = 1 := by simp [ψ]
    have hvL2T : ‖v.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 =
        φ T * ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 := by
      dsimp only [v]; rw [u.atL2_mulSmooth hT hψ, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hψsq]
    have hvL20_le : ‖v.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤
        φ T * ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 := by
      dsimp only [v]; rw [u.atL2_mulSmooth hT hψ]; simp only [hψ0, one_smul]
      exact le_mul_of_one_le_left (sq_nonneg _) hφT
    have hvDxT : ‖v.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤
        φ T * ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 := by
      dsimp only [v]; rw [u.atDeriv_mulSmooth hT hψ, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, hψsq]
      refine mul_le_mul_of_nonneg_left ?_ (carlemanWeight_pos _ _).le
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [SpaceTimeH2H1.atDeriv_def]; exact H1InvWeight.norm_deriv_le _
    have hvDx0 : ‖v.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 ≤
        φ T * ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 := by
      dsimp only [v]; rw [u.atDeriv_mulSmooth hT hψ]; simp only [hψ0, one_smul]
      calc ‖u.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2
          ≤ ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 := by
            rw [SpaceTimeH2H1.atDeriv_def]
            exact pow_le_pow_left₀ (norm_nonneg _) (H1InvWeight.norm_deriv_le _) 2
        _ ≤ φ T * ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 :=
            le_mul_of_one_le_left (sq_nonneg _) hφT
    have hcomb :
        32 * (s * lam * (φ T * ‖v.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 *
              Real.exp (2 * s * φ T) +
            ‖v.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s)) +
          ‖v.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s * φ T) +
          ‖v.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s)) ≤
        32 * φ T *
          ((s * lam * φ T * ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
              ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2) * Real.exp (2 * s * φ T) +
            (s * lam * ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
              ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) * Real.exp (2 * s)) := by
      rw [hvL2T]
      have h1 : s * lam * (‖v.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s)) ≤
          s * lam * (φ T * ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s)) := by
        gcongr
      have h2 : ‖v.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s * φ T) ≤
          φ T * ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s * φ T) := by
        gcongr
      have h3 : ‖v.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s) ≤
          φ T * ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s) := by
        gcongr
      linarith
    have h2s : 0 ≤ 2 * s := by positivity
    calc _ ≤ 2 * s * (32 * φ T * _) := mul_le_mul_of_nonneg_left hcomb h2s
      _ = _ := by ring
  have h2s : 0 ≤ 2 * s := by positivity
  have h1 : 2 * s * ∫ t in Set.Ioo (0 : ℝ) T,
        ((1 / (s * φ t)) * ‖v.timeDerivL2 t‖ ^ 2 + (1 / (s * φ t)) * ‖v.aSecondDerivLp t‖ ^ 2 +
          lam * ‖v.derivLp t‖ ^ 2 + s * lam ^ 2 * φ t * ‖v.valueL2 t‖ ^ 2) *
          Real.exp (2 * s * φ t) ≤
      2 * s * (32 * ∫ t in Set.Ioo (0 : ℝ) T, ‖Gv t‖ ^ 2 * Real.exp (2 * s * φ t)) +
        2 * s * (32 * (s * lam *
            (φ T * ‖v.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s * φ T) +
              ‖v.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s)) +
          ‖v.atDeriv hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s * φ T) +
          ‖v.atDeriv hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 * Real.exp (2 * s))) := by
    calc _ ≤ 2 * s * _ := mul_le_mul_of_nonneg_left hstepA h2s
      _ = _ := by ring
  have h2 : 2 * s * (32 * ∫ t in Set.Ioo (0 : ℝ) T, ‖Gv t‖ ^ 2 * Real.exp (2 * s * φ t)) ≤
      2 * s * (32 * 2 * ∫ t in Set.Ioo (0 : ℝ) T, φ t * ‖G t‖ ^ 2 * Real.exp (2 * s * φ t)) +
        2 * s * (32 * (lam ^ 2 / 2) *
          ∫ t in Set.Ioo (0 : ℝ) T, φ t * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t)) := by
    calc _ ≤ 2 * s * (32 * (2 *
              (∫ t in Set.Ioo (0 : ℝ) T, φ t * ‖G t‖ ^ 2 * Real.exp (2 * s * φ t)) +
            (lam ^ 2 / 2) * ∫ t in Set.Ioo (0 : ℝ) T,
              φ t * ‖u.valueL2 t‖ ^ 2 * Real.exp (2 * s * φ t))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hGv_bound (by norm_num : (0 : ℝ) ≤ 32)) h2s
      _ = _ := by ring
  dsimp only [φ] at hlhs2_eq hmono h1 h2 hG_s hbdry_v h_absorb ⊢
  linarith [hlhs2_eq, hmono, h1, h2, hG_s, hbdry_v, h_absorb]

/-- Global Carleman estimate (`Identication_HJ.tex:197-205`, Lemma `lem1`) with combined
constant `C = max C_bulk C_bdry`. -/
theorem carlemanEstimate_global {a : ℝ → ℝ} (ha : IsDegenerateWeight a) {T : ℝ} (hT : 0 < T) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, lam₀ < lam →
      ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ s : ℝ, s₀ ≤ s →
          ∀ (u : SpaceTimeH2H1 ha T)
            (G : Lp (L2InvWeight a) 2 (volume.restrict (Set.Ioo (0 : ℝ) T))),
            IsLinearBackwardSol T u G →
            carlemanBulkLHS T a lam s u ≤
              C * (∫ t in Set.Ioo (0 : ℝ) T,
                s * carlemanWeight lam t * ‖G t‖ ^ 2 *
                  Real.exp (2 * s * carlemanWeight lam t)) +
                C * s *
                  ((s * lam * carlemanWeight lam T *
                        ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
                      ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2) *
                      Real.exp (2 * s * carlemanWeight lam T) +
                    (s * lam * ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
                      ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) *
                      Real.exp (2 * s)) := by
  obtain ⟨C_bulk, hC_bulk, lam₀, hlam₀, hsharp⟩ := carlemanEstimate_sharp
  refine ⟨lam₀, hlam₀, fun lam hlam ↦ ?_⟩
  obtain ⟨s₀, hs₀, C_bdry, hC_bdry, hcar⟩ := hsharp hT lam hlam
  refine ⟨s₀, hs₀, max C_bulk C_bdry, lt_of_lt_of_le hC_bulk (le_max_left _ _),
    fun s hs u G hsol ↦ ?_⟩
  have h1 := hcar s hs u G hsol
  have hG_nn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) T,
      s * carlemanWeight lam t * ‖G t‖ ^ 2 * Real.exp (2 * s * carlemanWeight lam t) :=
    MeasureTheory.integral_nonneg fun t ↦ by
      have : 0 ≤ s := (hs₀.trans_le hs).le
      have : 0 ≤ carlemanWeight lam t := (carlemanWeight_pos _ _).le
      positivity
  have hB_nn : 0 ≤ s *
      ((s * lam * carlemanWeight lam T *
            ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
          ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2) *
          Real.exp (2 * s * carlemanWeight lam T) +
        (s * lam * ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
          ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) *
          Real.exp (2 * s)) := by
    have : 0 ≤ s := (hs₀.trans_le hs).le
    have : 0 ≤ lam := (hlam₀.trans hlam).le
    have : 0 ≤ carlemanWeight lam T := (carlemanWeight_pos _ _).le
    positivity
  have hC1 : C_bulk * (∫ t in Set.Ioo (0 : ℝ) T, s * carlemanWeight lam t * ‖G t‖ ^ 2 *
        Real.exp (2 * s * carlemanWeight lam t)) ≤
      max C_bulk C_bdry * (∫ t in Set.Ioo (0 : ℝ) T, s * carlemanWeight lam t * ‖G t‖ ^ 2 *
        Real.exp (2 * s * carlemanWeight lam t)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hG_nn
  have hC2 : C_bdry * (s * ((s * lam * carlemanWeight lam T *
          ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
        ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2) *
        Real.exp (2 * s * carlemanWeight lam T) +
      (s * lam * ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
        ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) * Real.exp (2 * s))) ≤
      max C_bulk C_bdry * (s * ((s * lam * carlemanWeight lam T *
          ‖u.atL2 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2 +
        ‖u.atH1 hT ⟨T, right_mem_Icc.mpr hT.le⟩‖ ^ 2) *
        Real.exp (2 * s * carlemanWeight lam T) +
      (s * lam * ‖u.atL2 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2 +
        ‖u.atH1 hT ⟨0, left_mem_Icc.mpr hT.le⟩‖ ^ 2) * Real.exp (2 * s))) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hB_nn
  rw [← mul_assoc C_bdry s _, ← mul_assoc (max C_bulk C_bdry) s _] at hC2
  exact h1.trans (add_le_add hC1 hC2)

end Papers.arxiv_2603_09509
