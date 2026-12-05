/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongrong Chen, Guokuan Shao, Jujie Wu, Wei
   Xia, "Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in
   $\mathbb{C}$", arXiv:2609.02601, https://arxiv.org/abs/2609.02601. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2609_02601.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Weak
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2609_02601.AnnulusGreen
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Isolated-point removability for first- and second-order distributional operators

Point-singularity removability theorems and sharpness counterexamples on disks in `ℂ`:
- Lemma 3.1 (`hasWeakConjWirtingerDerivOn_ball_of_punctured_of_memLp` and unit-disk version) and
  sharpness of `L²` integrability via `invZeroFn` (`1 / z`).
- Lemma 3.3 (`SecondOrderDiffOp.hasWeakSolutionOn_ball_of_punctured_of_continuousOn` and unit-disk
  version) with specializations to `Δ` (`HasWeakLaplacianOn`) and `∂_z²`
  (`HasWeakPureSecondWirtingerDerivOn`).
- Sharpness of continuity in Lemma 3.3 via `logNormFn` (`log ‖z‖`) and `Δ (log ‖·‖) = 2π δ₀`.

## Formalization Notes

None.
-/

public noncomputable section

open Complex Filter InnerProductSpace LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Laplacian RealInnerProductSpace Topology

namespace Papers.arxiv_2609_02601

/-! ### Smooth `C^∞` scaled cutoffs and test-function splitting -/

section ScaledCutoff

/-- Existence of smooth `C^∞` scaled cutoffs `χ` on `B(c, r)` equal to `1` on `closedBall c (r / 2)`
and vanishing for `r ≤ dist z c`, with `‖Dχ‖ ≤ C₁ r⁻¹` and `‖D²χ‖ ≤ C₂ r⁻²`. -/
theorem exists_cutoff_snd_fderiv_bound :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (c : ℂ) (r : ℝ), 0 < r → ∃ χ : ℂ → ℝ,
      ContDiff ℝ ∞ χ ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ Metric.closedBall c (r / 2), χ z = 1) ∧
      (∀ z, r ≤ dist z c → χ z = 0) ∧
      (∀ z, ‖fderiv ℝ χ z‖ ≤ C₁ * r⁻¹) ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ χ) z‖ ≤ C₂ * r⁻¹ ^ 2) := by
  let β : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hβ1 : Continuous (fderiv ℝ β) := (β.contDiff (n := 1)).continuous_fderiv one_ne_zero
  have hβ2 : Continuous (fderiv ℝ (fderiv ℝ β)) :=
    ((β.contDiff (n := 2)).fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  obtain ⟨C₁, hC₁⟩ := hβ1.bounded_above_of_compact_support (β.hasCompactSupport.fderiv ℝ)
  obtain ⟨C₂, hC₂⟩ :=
    hβ2.bounded_above_of_compact_support ((β.hasCompactSupport.fderiv ℝ).fderiv ℝ)
  refine ⟨C₁, C₂, (norm_nonneg _).trans (hC₁ 0), (norm_nonneg _).trans (hC₂ 0), fun c r hr ↦ ?_⟩
  let T : ℂ → ℂ := fun z ↦ r⁻¹ • (z - c)
  have hT_der : ∀ z, HasFDerivAt T (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) z := fun z ↦
    ((hasFDerivAt_id z).sub_const c).const_smul r⁻¹
  let χ : ℂ → ℝ := fun z ↦ β (T z)
  have hχ_fd : ∀ z, fderiv ℝ χ z = r⁻¹ • fderiv ℝ β (T z) := fun z ↦ by
    have h := (((β.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt.comp z
      (hT_der z)).fderiv
    change fderiv ℝ χ z = _ at h; rw [h]; ext v; simp
  have hχ_fd2 : ∀ z, fderiv ℝ (fderiv ℝ χ) z =
      r⁻¹ • ((fderiv ℝ (fderiv ℝ β) (T z)).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ)) := fun z ↦ by
    have hβ1d := ((β.contDiff (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero (T z)
    have h := ((hβ1d.hasFDerivAt.comp z (hT_der z)).const_smul r⁻¹).fderiv
    change fderiv ℝ (fun w ↦ r⁻¹ • fderiv ℝ β (T w)) z = _ at h
    rw [show fderiv ℝ χ = fun w ↦ r⁻¹ • fderiv ℝ β (T w) from funext hχ_fd, h]
  have hnorm : ∀ z : ℂ, ‖T z‖ = r⁻¹ * dist z c := fun z ↦ by
    rw [show T z = r⁻¹ • (z - c) from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      dist_eq_norm]
  refine ⟨χ, β.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹),
    fun z ↦ ⟨β.nonneg, β.le_one⟩, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · refine β.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, hnorm]
    calc r⁻¹ * dist z c ≤ r⁻¹ * (r / 2) := by gcongr; exact Metric.mem_closedBall.mp hz
      _ = 1 / 2 := by field_simp [hr.ne']
  · refine Function.notMem_support.1 fun hmem ↦ ?_
    have hmem' : T z ∈ Function.support β := hmem
    rw [β.support_eq, Metric.mem_ball, dist_zero_right, hnorm, inv_mul_lt_iff₀ hr] at hmem'
    linarith
  · rw [hχ_fd, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC₁ (T z)) (inv_nonneg.2 hr.le)
  · rw [hχ_fd2, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    have hle : ‖(fderiv ℝ (fderiv ℝ β) (T z)).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖ ≤
        C₂ * r⁻¹ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC₂ (T z))
        ((norm_smul_le r⁻¹ _).trans (by
          rw [Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
          exact mul_le_of_le_one_right (inv_nonneg.2 hr.le) ContinuousLinearMap.norm_id_le))
        (norm_nonneg _) ((norm_nonneg _).trans (hC₂ 0)))
    calc r⁻¹ * ‖(fderiv ℝ (fderiv ℝ β) (T z)).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖
        ≤ r⁻¹ * (C₂ * r⁻¹) := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hr.le)
      _ = C₂ * r⁻¹ ^ 2 := by ring

private lemma tendsto_smul_cutoff_integral_zero {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {c : ℂ} {r : ℕ → ℝ} (hr_lim : Tendsto r atTop (𝓝 0))
    {χ : ℕ → ℂ → ℝ} (hχ_cont : ∀ n, Continuous (χ n)) (hχ_bd : ∀ n z, 0 ≤ χ n z ∧ χ n z ≤ 1)
    (hχ_supp : ∀ n z, r n ≤ dist z c → χ n z = 0) {w : ℂ → G} (hw_int : Integrable w volume) :
    Tendsto (fun n ↦ ∫ z, χ n z • w z) atTop (𝓝 0) := by
  have h_ae : ∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ χ n z • w z) atTop (𝓝 0) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with z hz
    have hev : ∀ᶠ n in atTop, χ n z • w z = 0 :=
      (hr_lim.eventually (gt_mem_nhds (dist_pos.mpr hz))).mono fun n hn ↦ by
        rw [hχ_supp n z hn.le, zero_smul]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (F := fun n z ↦ χ n z • w z) (fun z ↦ ‖w z‖)
      (fun n ↦ (hχ_cont n).aestronglyMeasurable.smul hw_int.aestronglyMeasurable) hw_int.norm
      (fun n ↦ ae_of_all _ fun z ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hχ_bd n z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd n z).2) h_ae

private lemma tendsto_integral_closedBall_zero {c : ℂ} {R : ℝ} {r : ℕ → ℝ}
    (hr_lt : ∀ n, r n < R) (hr_lim : Tendsto r atTop (𝓝 0))
    {g : ℂ → ℝ} (hg_nonneg : ∀ z, 0 ≤ g z) (hg_int : IntegrableOn g (Metric.ball c R)) :
    Tendsto (fun n ↦ ∫ z in Metric.closedBall c (r n), g z) atTop (𝓝 0) := by
  have h_ae : ∀ᵐ z : ℂ ∂volume,
      Tendsto (fun n ↦ (Metric.closedBall c (r n)).indicator g z) atTop (𝓝 0) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with z hz
    have hev : ∀ᶠ n in atTop, (Metric.closedBall c (r n)).indicator g z = 0 :=
      (hr_lim.eventually (gt_mem_nhds (dist_pos.mpr hz))).mono fun n hn ↦
        Set.indicator_of_notMem (by simp [Metric.mem_closedBall, hn]) _
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  simpa only [integral_indicator Metric.isClosed_closedBall.measurableSet, integral_zero] using
    tendsto_integral_of_dominated_convergence (fun z ↦ (Metric.ball c R).indicator g z)
      (fun n ↦ ((hg_int.mono_set (Metric.closedBall_subset_ball (hr_lt n))).integrable_indicator
        Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable)
      ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 hg_int)
      (fun n ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hg_nonneg _) z)]
        exact Set.indicator_le_indicator_of_subset (Metric.closedBall_subset_ball (hr_lt n))
          hg_nonneg z) h_ae

private lemma exists_testFunction_cutoff_split {c : ℂ} {R r : ℝ} (hr : 0 < r)
    {χ : ℂ → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_one : ∀ z ∈ Metric.closedBall c (r / 2), χ z = 1)
    (φ : 𝓓(⟨Metric.ball c R, Metric.isOpen_ball⟩, ℝ)) :
    ∃ (ψ : 𝓓(⟨Metric.ball c R \ {c}, Metric.isOpen_ball.sdiff isClosed_singleton⟩, ℝ))
      (η : 𝓓(⟨Metric.ball c R, Metric.isOpen_ball⟩, ℝ)),
      (∀ z, (φ : ℂ → ℝ) z = (ψ : ℂ → ℝ) z + (η : ℂ → ℝ) z) ∧
      (∀ z, (η : ℂ → ℝ) z = χ z * (φ : ℂ → ℝ) z) := by
  obtain ⟨ψ₀, hψ₀⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn
    ((contDiff_const (c := (1 : ℝ))).sub hχ_cd).contDiffOn φ
  obtain ⟨η, hη⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hχ_cd.contDiffOn φ
  have hts : tsupport (ψ₀ : ℂ → ℝ) ⊆ Metric.ball c R \ {c} := by
    refine fun w hw ↦ ⟨((tsupport_smul_subset_right _ _).trans φ.tsupport_subset) (hψ₀ ▸ hw), ?_⟩
    rintro rfl
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hw
    filter_upwards [Metric.ball_mem_nhds w (half_pos hr)] with y hy
    simp [hψ₀, smul_eq_mul, hχ_one y (Metric.ball_subset_closedBall hy)]
  refine ⟨⟨ψ₀, ψ₀.contDiff, ψ₀.hasCompactSupport, hts⟩, η, fun z ↦ ?_, fun z ↦ by simp [hη]⟩
  simp only [TestFunction.coe_mk, hψ₀, hη, smul_eq_mul]; ring

private lemma dir1_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (x v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ f x v‖ ≤ ‖fderiv ℝ f x‖ := by
  simpa [hv] using (fderiv ℝ f x).le_opNorm v

private lemma dir2_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ (fderiv ℝ f) z) {v w : ℂ}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖fderiv ℝ (fun y ↦ fderiv ℝ f y v) z w‖ ≤ ‖fderiv ℝ (fderiv ℝ f) z‖ := by
  rw [TauCeti.fderiv_clm_apply_const_apply hf v w]
  exact ((fderiv ℝ (fderiv ℝ f) z w).le_opNorm v).trans
    (by rw [hv, mul_one]; simpa [hw] using (fderiv ℝ (fderiv ℝ f) z).le_opNorm w)

end ScaledCutoff

/-! ### Lemma 3.1: `∂̄` removability in `L²` and sharpness of `1/z` -/

section ConjWirtingerRemovability

/-- **Lemma 3.1 (arbitrary disk)**: if `u ∈ L²(B(c, R))` and
`f ∈ L¹(B(c, R))` satisfy `∂̄ u = f` distributionally on `B(c, R) \ {c}`, then `∂̄ u = f`
distributionally on `B(c, R)`. -/
theorem hasWeakConjWirtingerDerivOn_ball_of_punctured_of_memLp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {c : ℂ} {R : ℝ} (hR : 0 < R) {u f : ℂ → F}
    (hu : MemLp u 2 (volume.restrict (Metric.ball c R)))
    (hf : IntegrableOn f (Metric.ball c R))
    (hw : TauCeti.HasWeakConjWirtingerDerivOn volume
      ⟨Metric.ball c R \ {c}, Metric.isOpen_ball.sdiff isClosed_singleton⟩ u f) :
    TauCeti.HasWeakConjWirtingerDerivOn volume ⟨Metric.ball c R, Metric.isOpen_ball⟩ u f := by
  let Ω : Opens ℂ := ⟨Metric.ball c R, Metric.isOpen_ball⟩
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball c R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hu_loc : LocallyIntegrableOn u (Metric.ball c R) volume :=
    IntegrableOn.locallyIntegrableOn (hu.integrable one_le_two)
  refine TauCeti.hasWeakConjWirtingerDerivOn_iff.2
    ⟨inferInstance, hu_loc, hf.locallyIntegrableOn, fun φ ↦ ?_⟩
  obtain ⟨C₁, _, _, _, hcut⟩ := exists_cutoff_snd_fderiv_bound
  let r : ℕ → ℝ := fun n ↦ R / (n + 2 : ℝ)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ div_pos hR (by positivity)
  have hr_lt : ∀ n, r n < R := fun n ↦ div_lt_self hR (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    simpa only [zero_div] using
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose χ hχ_cd hχ_bd hχ_one hχ_supp hχ_der _ using fun n ↦ hcut c (r n) (hr_pos n)
  let Err : F := (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z) +
      I • (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) + (2 : ℂ) • ∫ z, (φ : ℂ → ℝ) z • f z
  suffices hErr : ‖Err‖ = 0 by
    simpa [Err, neg_smul] using eq_neg_iff_add_eq_zero.2 (norm_eq_zero.1 hErr)
  have hErr_eq : ∀ n : ℕ, ∃ η : 𝓓(Ω, ℝ), (∀ z, (η : ℂ → ℝ) z = χ n z * (φ : ℂ → ℝ) z) ∧
      Err = (∫ z, lineDeriv ℝ (η : ℂ → ℝ) z 1 • u z) +
        I • (∫ z, lineDeriv ℝ (η : ℂ → ℝ) z I • u z) +
        (2 : ℂ) • ∫ z, (η : ℂ → ℝ) z • f z := fun n ↦ by
    obtain ⟨ψ, η, hsplit, hη_eq⟩ :=
      exists_testFunction_cutoff_split (hr_pos n) (hχ_cd n) (hχ_one n) φ
    have hψ0 : (∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z 1 • u z) +
        I • (∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z I • u z) +
        (2 : ℂ) • ∫ z, (ψ : ℂ → ℝ) z • f z = 0 := eq_neg_iff_add_eq_zero.mp (by
      simpa [neg_smul] using hw.integral_lineDeriv_smul_add_I_smul_eq_neg_two_smul_integral_smul ψ)
    have hline (v : ℂ) : (∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z v • u z) =
        (∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z v • u z) + ∫ z, lineDeriv ℝ (η : ℂ → ℝ) z v • u z := by
      rw [← integral_add
        (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn (hu_loc.mono_set Set.sdiff_subset)
          ψ v) (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc η v)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
      rw [(φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv,
        (ψ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv,
        (η.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv,
        show (φ : ℂ → ℝ) = (ψ : ℂ → ℝ) + (η : ℂ → ℝ) from funext hsplit,
        fderiv_add (ψ.contDiff.differentiable (by simp) z)
          (η.contDiff.differentiable (by simp) z), add_apply, add_smul]
    have hf_s : (∫ z, (φ : ℂ → ℝ) z • f z) =
        (∫ z, (ψ : ℂ → ℝ) z • f z) + ∫ z, (η : ℂ → ℝ) z • f z := by
      rw [← integral_add (TestFunction.integrable_smul ψ
          (hf.locallyIntegrableOn.mono_set Set.sdiff_subset))
        (TestFunction.integrable_smul η hf.locallyIntegrableOn)]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hsplit z, add_smul])
    refine ⟨η, hη_eq, ?_⟩
    dsimp only [Err]; rw [hline 1, hline I, hf_s, smul_add, smul_add]
    calc _ = ((∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z 1 • u z) +
            I • (∫ z, lineDeriv ℝ (ψ : ℂ → ℝ) z I • u z) +
            (2 : ℂ) • ∫ z, (ψ : ℂ → ℝ) z • f z) +
          ((∫ z, lineDeriv ℝ (η : ℂ → ℝ) z 1 • u z) +
            I • (∫ z, lineDeriv ℝ (η : ℂ → ℝ) z I • u z) +
            (2 : ℂ) • ∫ z, (η : ℂ → ℝ) z • f z) := by abel
      _ = _ := by rw [hψ0, zero_add]
  choose η hη_eq hErr_η using hErr_eq
  obtain ⟨B_φ, hB_φ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hB_φ0 : 0 ≤ B_φ := (norm_nonneg _).trans (hB_φ 0)
  have h_f_lim : Tendsto (fun n ↦ ∫ z, (η n : ℂ → ℝ) z • f z) atTop (𝓝 0) :=
    (tendsto_smul_cutoff_integral_zero hr_lim (fun n ↦ (hχ_cd n).continuous) hχ_bd hχ_supp
      (TestFunction.integrable_smul φ hf.locallyIntegrableOn)).congr fun n ↦
        integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hη_eq n, mul_smul])
  have h_u_sq_lim : Tendsto (fun n ↦ ∫ z in Metric.closedBall c (r n), ‖u z‖ ^ 2) atTop (𝓝 0) :=
    tendsto_integral_closedBall_zero hr_lt hr_lim (fun _ ↦ by positivity)
      ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
  have h_line_lim : ∀ v : ℂ, ‖v‖ = 1 →
      Tendsto (fun n ↦ ‖∫ z, lineDeriv ℝ (η n : ℂ → ℝ) z v • u z‖) atTop (𝓝 0) := fun v hv ↦ by
    have hsplit (n : ℕ) : (∫ z, lineDeriv ℝ (η n : ℂ → ℝ) z v • u z) =
        (∫ z, χ n z • (lineDeriv ℝ (φ : ℂ → ℝ) z v • u z)) +
          ∫ z, (lineDeriv ℝ (χ n) z v * (φ : ℂ → ℝ) z) • u z := by
      have hb := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc φ v
      have h1 : Integrable (fun z ↦ χ n z • (lineDeriv ℝ (φ : ℂ → ℝ) z v • u z)) :=
        hb.norm.mono' ((hχ_cd n).continuous.aestronglyMeasurable.smul hb.aestronglyMeasurable)
          (ae_of_all _ fun z ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hχ_bd n z).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd n z).2)
      have hpt (z : ℂ) : lineDeriv ℝ (η n : ℂ → ℝ) z v • u z =
          χ n z • (lineDeriv ℝ (φ : ℂ → ℝ) z v • u z) +
            (lineDeriv ℝ (χ n) z v * (φ : ℂ → ℝ) z) • u z := by
        have h_prod := TestFunction.lineDeriv_fun_smul_of_differentiableOn
          ((hχ_cd n).differentiable (by simp)).differentiableOn φ z v
        rw [show (η n : ℂ → ℝ) = fun y ↦ χ n y • (φ : ℂ → ℝ) y from funext (hη_eq n), h_prod,
          ((hχ_cd n).differentiable (by simp) z).lineDeriv_eq_fderiv, smul_eq_mul, smul_eq_mul,
          add_smul, mul_smul]
      have h2 : Integrable (fun z ↦ (lineDeriv ℝ (χ n) z v * (φ : ℂ → ℝ) z) • u z) := by
        rw [show (fun z ↦ (lineDeriv ℝ (χ n) z v * (φ : ℂ → ℝ) z) • u z) =
            (fun z ↦ lineDeriv ℝ (η n : ℂ → ℝ) z v • u z) -
              fun z ↦ χ n z • (lineDeriv ℝ (φ : ℂ → ℝ) z v • u z) from funext fun z ↦ by
                simp [hpt z]]
        exact (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc (η n) v).sub h1
      rw [← integral_add h1 h2]; exact integral_congr_ae (ae_of_all _ hpt)
    have ht1 : Tendsto (fun n ↦ ‖∫ z, χ n z • (lineDeriv ℝ (φ : ℂ → ℝ) z v • u z)‖)
        atTop (𝓝 0) := by
      simpa only [norm_zero] using (tendsto_smul_cutoff_integral_zero hr_lim
        (fun n ↦ (hχ_cd n).continuous) hχ_bd hχ_supp
        (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc φ v)).norm
    have ht2_le : ∀ n : ℕ, ‖∫ z, (lineDeriv ℝ (χ n) z v * (φ : ℂ → ℝ) z) • u z‖ ≤
        C₁ * B_φ * √Real.pi * √(∫ z in Metric.closedBall c (r n), ‖u z‖ ^ 2) := fun n ↦ by
      let S := Metric.closedBall c (r n)
      have hfinS : IsFiniteMeasure (volume.restrict S) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      have hu_S : MemLp (fun z ↦ ‖u z‖) 2 (volume.restrict S) :=
        (hu.mono_measure (Measure.restrict_mono (Metric.closedBall_subset_ball (hr_lt n))
          le_rfl)).norm
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Eventually.of_forall fun _ ↦ zero_le_one) (Eventually.of_forall fun z ↦ norm_nonneg (u z))
        (by simpa using (memLp_const (1 : ℝ) : MemLp _ 2 (volume.restrict S))) (by simpa using hu_S)
      simp only [one_mul, Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
      have hvol : ∫ _ in S, (1 : ℝ) ^ 2 = Real.pi * (r n) ^ 2 := by
        simp [S, integral_const, measureReal_def, Complex.volume_closedBall, (hr_pos n).le]; ring
      rw [hvol, Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq (hr_pos n).le] at hcs
      have hbd : ∀ z, ‖(lineDeriv ℝ (χ n) z v * (φ : ℂ → ℝ) z) • u z‖ ≤
          S.indicator (fun z ↦ C₁ * B_φ * (r n)⁻¹ * ‖u z‖) z := fun z ↦ by
        by_cases hz : z ∈ S
        · rw [Set.indicator_of_mem hz, norm_smul, norm_mul]
          have h1 : ‖lineDeriv ℝ (χ n) z v‖ ≤ C₁ * (r n)⁻¹ := by
            rw [((hχ_cd n).differentiable (by simp) z).lineDeriv_eq_fderiv]
            exact (dir1_norm_le _ z v hv).trans (hχ_der n z)
          calc (‖lineDeriv ℝ (χ n) z v‖ * ‖(φ : ℂ → ℝ) z‖) * ‖u z‖
              ≤ (C₁ * (r n)⁻¹ * B_φ) * ‖u z‖ := mul_le_mul_of_nonneg_right
                (mul_le_mul h1 (hB_φ z) (norm_nonneg _) (by positivity)) (norm_nonneg _)
            _ = C₁ * B_φ * (r n)⁻¹ * ‖u z‖ := by ring
        · have h0 : lineDeriv ℝ (χ n) z v = 0 := by
            have hev : χ n =ᶠ[𝓝 z] (0 : ℂ → ℝ) := by
              filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
              exact hχ_supp n w (not_le.mp (by simpa [Metric.mem_closedBall] using hw)).le
            have hfd0 : fderiv ℝ (χ n) z = 0 := by
              simpa using (hev.fderiv_eq : fderiv ℝ (χ n) z = fderiv ℝ (0 : ℂ → ℝ) z)
            rw [((hχ_cd n).differentiable (by simp) z).lineDeriv_eq_fderiv, hfd0, zero_apply]
          simp [h0, Set.indicator_of_notMem hz]
      calc ‖∫ z, (lineDeriv ℝ (χ n) z v * (φ : ℂ → ℝ) z) • u z‖
          ≤ ∫ z, ‖(lineDeriv ℝ (χ n) z v * (φ : ℂ → ℝ) z) • u z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, S.indicator (fun z ↦ C₁ * B_φ * (r n)⁻¹ * ‖u z‖) z :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
                ((hu_S.integrable one_le_two).const_mul _)) (Eventually.of_forall hbd)
        _ = C₁ * B_φ * (r n)⁻¹ * ∫ z in S, ‖u z‖ := by
            rw [integral_indicator Metric.isClosed_closedBall.measurableSet, integral_const_mul]
        _ ≤ C₁ * B_φ * (r n)⁻¹ * (√Real.pi * r n * √(∫ z in S, ‖u z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = C₁ * B_φ * √Real.pi * √(∫ z in S, ‖u z‖ ^ 2) := by
            have hne : r n ≠ 0 := (hr_pos n).ne'; field_simp [hne]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ht1.add (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (h_u_sq_lim.sqrt).const_mul (C₁ * B_φ * √Real.pi))
        (fun _ ↦ norm_nonneg _) ht2_le)) (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [hsplit n]; exact norm_add_le _ _
  have h_tot : Tendsto (fun n ↦ ‖∫ z, lineDeriv ℝ (η n : ℂ → ℝ) z 1 • u z‖ +
      ‖∫ z, lineDeriv ℝ (η n : ℂ → ℝ) z I • u z‖ +
      2 * ‖∫ z, (η n : ℂ → ℝ) z • f z‖) atTop (𝓝 0) := by
    simpa using ((h_line_lim 1 (by simp)).add (h_line_lim I (by simp))).add
      (h_f_lim.norm.const_mul 2)
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds h_tot fun n ↦ ?_)
    (norm_nonneg _)
  rw [hErr_η n]
  have htri := (norm_add_le _ _).trans (add_le_add_left (norm_add_le
    (∫ z, lineDeriv ℝ (η n : ℂ → ℝ) z 1 • u z) (I • ∫ z, lineDeriv ℝ (η n : ℂ → ℝ) z I • u z))
    ‖(2 : ℂ) • ∫ z, (η n : ℂ → ℝ) z • f z‖)
  simpa only [norm_smul, norm_I, one_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] using htri

/-- **Lemma 3.1 (unit disk)**: if `u ∈ L²(𝔻)` and
`f ∈ L¹(𝔻)` satisfy `∂̄ u = f` distributionally on `𝔻 \ {0}`, then `∂̄ u = f`
distributionally on `𝔻`. -/
theorem hasWeakConjWirtingerDerivOn_unitBall_of_punctured_of_memLp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {u f : ℂ → F}
    (hu : MemLp u 2 (volume.restrict (Metric.ball (0 : ℂ) 1)))
    (hf : IntegrableOn f (Metric.ball (0 : ℂ) 1))
    (hw : TauCeti.HasWeakConjWirtingerDerivOn volume
      ⟨Metric.ball (0 : ℂ) 1 \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩ u f) :
    TauCeti.HasWeakConjWirtingerDerivOn volume ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩ u f :=
  hasWeakConjWirtingerDerivOn_ball_of_punctured_of_memLp one_pos hu hf hw

/-- The function `z ↦ 1 / z` extended by `0` at `0`. -/
def invZeroFn (z : ℂ) : ℂ :=
  if z = 0 then 0 else z⁻¹

theorem invZeroFn_def (z : ℂ) : invZeroFn z = if z = 0 then 0 else z⁻¹ := by rfl

@[simp]
theorem invZeroFn_apply (z : ℂ) : invZeroFn z = if z = 0 then 0 else z⁻¹ := by rfl

/-- Away from `0`, `invZeroFn` is holomorphic and hence satisfies `∂̄ (invZeroFn) = 0`
distributionally on `𝔻 \ {0}`. -/
theorem hasWeakConjWirtingerDerivOn_puncturedUnitBall_invZeroFn :
    TauCeti.HasWeakConjWirtingerDerivOn volume
      ⟨Metric.ball (0 : ℂ) 1 \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩ invZeroFn 0 := by
  let Ω₀ : Opens ℂ := ⟨Metric.ball (0 : ℂ) 1 \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hhol : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) Ω₀ := fun z hz ↦
    (differentiableAt_inv hz.2).differentiableWithinAt
  refine hhol.hasWeakConjWirtingerDerivOn_zero.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω₀.isOpen.measurableSet]
  exact Eventually.of_forall fun z hz ↦ by simp [invZeroFn_apply, show z ≠ 0 from hz.2]

/-- **Sharpness of `L²` integrability in Lemma 3.1**: `invZeroFn` satisfies `∂̄ u₀ = 0` on
`𝔻 \ {0}`, yet fails to be a weak solution to `∂̄ u₀ = 0` on `𝔻`. -/
theorem not_hasWeakConjWirtingerDerivOn_unitBall_invZeroFn :
    ¬ TauCeti.HasWeakConjWirtingerDerivOn volume
      ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩ invZeroFn 0 := by
  intro hw
  let β : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓓(⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩, ℝ) :=
    ⟨β, β.contDiff, β.hasCompactSupport,
      by rw [β.tsupport_eq]; exact closedBall_subset_ball (by norm_num)⟩
  have hweak := hw.integral_lineDeriv_smul_add_I_smul_eq_neg_two_smul_integral_smul φ
  simp only [Pi.zero_apply, smul_zero, integral_zero] at hweak
  let L_of : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) :
      (ℂ →L[ℝ] ℂ) ≃ₗᵢ[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] ℂ)).toLinearIsometry.toContinuousLinearMap
  let ηForm : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
    fun z ↦ L_of (((φ z : ℂ) * z⁻¹) • ContinuousLinearMap.id ℝ ℂ)
  let A : Set ℂ := {z : ℂ | (1 / 8 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hω_eval (z v : ℂ) : ηForm z (fun _ ↦ v) = ((φ z : ℂ) * z⁻¹) * v := by simp [ηForm, L_of]
  have hω_cd : ∀ z ∈ A, ContDiffAt ℝ 1 ηForm z := fun z hz ↦ by
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
    have h1 : ContDiffAt ℝ 1 (fun w ↦ (φ w : ℂ)) z :=
      (Complex.ofRealCLM.contDiff (n := 1)).contDiffAt.comp z
        ((φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    have h2 : ContDiffAt ℝ 1 (fun w : ℂ ↦ w⁻¹) z :=
      ((contDiffAt_id (𝕜 := ℂ) (x := z)).inv hz0).restrict_scalars ℝ
    exact (L_of.contDiff (n := 1)).contDiffAt.comp z
      ((h1.mul h2).smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ ℂ)))
  have hω_ext : EqOn (fun z ↦ extDeriv ηForm z ![1, I])
      (fun z ↦ I * (lineDeriv ℝ (φ : ℂ → ℝ) z 1 • invZeroFn z +
        I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • invZeroFn z))) A := fun z hz ↦ by
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
    have hφd := φ.contDiff.differentiable (by simp) z
    have hφcd := Complex.ofRealCLM.differentiableAt.comp z hφd
    have hφcd' : DifferentiableAt ℝ (fun y ↦ (φ y : ℂ)) z := hφcd
    have hinv_c := differentiableAt_inv (𝕜 := ℂ) hz0
    have hinv_r : DifferentiableAt ℝ (fun w : ℂ ↦ w⁻¹) z :=
      DifferentiableAt.restrictScalars ℝ hinv_c
    have hprod (v : ℂ) : fderiv ℝ (fun w ↦ (φ w : ℂ) * w⁻¹) z v =
        (fderiv ℝ (φ : ℂ → ℝ) z v : ℂ) * z⁻¹ + (φ z : ℂ) * fderiv ℝ (fun w ↦ w⁻¹) z v := by
      have hfd := DFunLike.congr_fun
        ((Complex.ofRealCLM.hasFDerivAt.comp z hφd.hasFDerivAt).fun_mul hinv_r.hasFDerivAt).fderiv v
      dsimp only [Function.comp_def, Complex.ofRealCLM_apply] at hfd
      simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply] at hfd
      rw [add_comm, mul_comm z⁻¹] at hfd; exact hfd
    have hinv_I : fderiv ℝ (fun w ↦ w⁻¹) z I = I * fderiv ℝ (fun w ↦ w⁻¹) z 1 := by
      rw [hinv_c.fderiv_restrictScalars ℝ]; simp [smul_eq_mul]
    dsimp only
    rw [TauCeti.extDeriv_apply_pair_of_differentiableAt ((hω_cd z hz).differentiableAt one_ne_zero),
      show (fun y ↦ ηForm y (fun _ ↦ (1 : ℂ))) = fun y ↦ (φ y : ℂ) * y⁻¹ from
        funext fun y ↦ by simp [hω_eval],
      show (fun y ↦ ηForm y (fun _ ↦ I)) = fun y ↦ I * ((φ y : ℂ) * y⁻¹) from
        funext fun y ↦ by simp [hω_eval, mul_comm],
      show fderiv ℝ (fun y ↦ I * ((φ y : ℂ) * y⁻¹)) z 1 =
          I * fderiv ℝ (fun y ↦ (φ y : ℂ) * y⁻¹) z 1 from by
        rw [((hφcd'.fun_mul hinv_r).hasFDerivAt.const_mul I).fderiv]; simp,
      hprod 1, hprod I, hinv_I]
    simp only [invZeroFn_apply, hz0, ↓reduceIte, smul_eq_mul, hφd.lineDeriv_eq_fderiv,
      Complex.real_smul]
    ring_nf; rw [Complex.I_sq]; ring
  have hzero_out : ∀ z ∉ A, I * (lineDeriv ℝ (φ : ℂ → ℝ) z 1 • invZeroFn z +
        I • (lineDeriv ℝ (φ : ℂ → ℝ) z I • invZeroFn z)) = 0 := fun z hz ↦ by
    have hlin (v : ℂ) : lineDeriv ℝ (φ : ℂ → ℝ) z v = 0 := by
      have hfd0 : fderiv ℝ (φ : ℂ → ℝ) z = 0 := by
        by_cases hlt : ‖z‖ < 1 / 8
        · have h1 : (φ : ℂ → ℝ) =ᶠ[𝓝 z] (1 : ℂ → ℝ) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds (x := z) (s := Metric.ball 0 (1 / 4))
              (by simpa [Metric.mem_ball] using by linarith)] with w hw
            exact β.one_of_mem_closedBall (ball_subset_closedBall hw)
          simpa using (h1.fderiv_eq : fderiv ℝ (φ : ℂ → ℝ) z = fderiv ℝ (1 : ℂ → ℝ) z)
        · have hgt : 1 < ‖z‖ := by by_contra hle; exact hz ⟨not_lt.mp hlt, not_lt.mp hle⟩
          have h0 : (φ : ℂ → ℝ) =ᶠ[𝓝 z] (0 : ℂ → ℝ) := by
            filter_upwards [(Metric.isClosed_closedBall (x := (0 : ℂ)) (ε := 1 / 2)).isOpen_compl
              |>.mem_nhds (by simpa [Metric.mem_closedBall] using by linarith)] with w hw
            exact image_eq_zero_of_notMem_tsupport
              (by rwa [show (φ : ℂ → ℝ) = β from rfl, β.tsupport_eq])
          simpa using (h0.fderiv_eq : fderiv ℝ (φ : ℂ → ℝ) z = fderiv ℝ (0 : ℂ → ℝ) z)
      rw [(φ.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv, hfd0, zero_apply]
    simp [hlin 1, hlin I]
  have hinv_int : IntegrableOn invZeroFn (Metric.ball (0 : ℂ) 1) := by
    have hr1 : IntegrableOn (fun r : ℝ ↦ r * r⁻¹) (Ioo 0 1) :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun
        (fun r hr ↦ (mul_inv_cancel₀ hr.1.ne').symm) measurableSet_Ioo
    have hnorm_int : IntegrableOn (fun z : ℂ ↦ ‖z‖⁻¹) (Metric.ball (0 : ℂ) 1) :=
      (integrableOn_ball_radial_iff measurable_inv).mpr hr1
    refine hnorm_int.mono' (Measurable.ite (measurableSet_singleton 0)
      measurable_const measurable_inv).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [invZeroFn_apply]; split_ifs with h0
    · simp [h0]
    · simp
  have hint (v : ℂ) : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z v • invZeroFn z) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hinv_int.locallyIntegrableOn φ v
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hLHS : ∫ z in A, extDeriv ηForm z ![1, I] = 0 := by
    rw [setIntegral_congr_fun hA_meas hω_ext,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out, integral_const_mul]
    simp_rw [smul_eq_mul] at hint hweak ⊢
    rw [integral_add (hint 1) ((hint I).const_mul I), integral_const_mul, hweak, mul_zero]
  have houter : ∫ θ in -Real.pi..Real.pi,
      ηForm (circleMap 0 1 θ) (fun _ ↦ circleMap 0 1 θ * I) = 0 := by
    have h0 : ∀ θ, ηForm (circleMap 0 1 θ) (fun _ ↦ circleMap 0 1 θ * I) = 0 := fun θ ↦ by
      have hφ0 : φ (circleMap 0 1 θ) = 0 := Function.notMem_support.1 (by
        rw [show (φ : ℂ → ℝ) = β from rfl, β.support_eq, Metric.mem_ball, dist_zero_right,
          norm_circleMap_zero]; norm_num)
      simp [hω_eval, hφ0]
    simp [h0]
  have hinner : ∫ θ in -Real.pi..Real.pi,
      ηForm (circleMap 0 (1 / 8) θ) (fun _ ↦ circleMap 0 (1 / 8) θ * I) = (2 * Real.pi) • I := by
    have heq : ∀ θ, ηForm (circleMap 0 (1 / 8) θ) (fun _ ↦ circleMap 0 (1 / 8) θ * I) = I :=
      fun θ ↦ by
        have hφ1 : φ (circleMap 0 (1 / 8) θ) = 1 := β.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero]; norm_num)
        have hne : circleMap 0 (1 / 8) θ ≠ 0 := by simp [circleMap, Complex.exp_ne_zero]
        rw [hω_eval, hφ1, Complex.ofReal_one, one_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    simp_rw [heq, intervalIntegral.integral_const, sub_neg_eq_add, two_mul]
  have hstokes := TauCeti.integral_extDeriv_annulus 0
    (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1)
    (by simpa only [sub_zero] using hω_cd)
  simp only [sub_zero] at hstokes
  have h_eq : (0 : ℂ) = -((2 * Real.pi) • I) := by
    calc (0 : ℂ) = ∫ z in A, extDeriv ηForm z ![1, I] := hLHS.symm
      _ = _ := hstokes
      _ = -((2 * Real.pi) • I) := by rw [houter, hinner, zero_sub]
  exact (smul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) Complex.I_ne_zero)
    (neg_eq_zero.mp h_eq.symm)

end ConjWirtingerRemovability

/-! ### Lemma 3.3: Second-order operator removability and specializations -/

section SecondOrderRemovability

/-- A linear differential operator of order two on `Ω : Opens ℂ` with `C^∞` coefficients in `𝕜`
(`RCLike 𝕜`, e.g. `ℝ` or `ℂ`), representing
`P = a₁₁ ∂₁² + a₁₂ ∂₁∂_I + a₂₁ ∂_I∂₁ + a₂₂ ∂_I² + b₁ ∂₁ + b₂ ∂_I + c₀`. -/
@[ext]
structure SecondOrderDiffOp (Ω : Opens ℂ) (𝕜 : Type*) [RCLike 𝕜] where
  /-- Coefficient of `∂₁²`. -/ a₁₁ : ℂ → 𝕜
  /-- Coefficient of `∂₁ ∂_I`. -/ a₁₂ : ℂ → 𝕜
  /-- Coefficient of `∂_I ∂₁`. -/ a₂₁ : ℂ → 𝕜
  /-- Coefficient of `∂_I²`. -/ a₂₂ : ℂ → 𝕜
  /-- Coefficient of `∂₁`. -/ b₁ : ℂ → 𝕜
  /-- Coefficient of `∂_I`. -/ b₂ : ℂ → 𝕜
  /-- Zero-order coefficient. -/ c₀ : ℂ → 𝕜
  ha₁₁ : ContDiffOn ℝ ∞ a₁₁ Ω
  ha₁₂ : ContDiffOn ℝ ∞ a₁₂ Ω
  ha₂₁ : ContDiffOn ℝ ∞ a₂₁ Ω
  ha₂₂ : ContDiffOn ℝ ∞ a₂₂ Ω
  hb₁ : ContDiffOn ℝ ∞ b₁ Ω
  hb₂ : ContDiffOn ℝ ∞ b₂ Ω
  hc₀ : ContDiffOn ℝ ∞ c₀ Ω

namespace SecondOrderDiffOp

variable {Ω Ω' : Opens ℂ} {𝕜 : Type*} [RCLike 𝕜]

/-- Restrict a smooth second-order differential operator to a smaller open subset `Ω' ≤ Ω`. -/
def mono (P : SecondOrderDiffOp Ω 𝕜) (hΩ : Ω' ≤ Ω) : SecondOrderDiffOp Ω' 𝕜 where
  a₁₁ := P.a₁₁; a₁₂ := P.a₁₂; a₂₁ := P.a₂₁; a₂₂ := P.a₂₂
  b₁ := P.b₁; b₂ := P.b₂; c₀ := P.c₀
  ha₁₁ := P.ha₁₁.mono hΩ; ha₁₂ := P.ha₁₂.mono hΩ; ha₂₁ := P.ha₂₁.mono hΩ
  ha₂₂ := P.ha₂₂.mono hΩ; hb₁ := P.hb₁.mono hΩ; hb₂ := P.hb₂.mono hΩ; hc₀ := P.hc₀.mono hΩ

/-- The formal bilinear transpose `P^* φ` acting on a real test function `φ : 𝓓(Ω, ℝ)`. -/
def formalAdjoint (P : SecondOrderDiffOp Ω 𝕜) (φ : 𝓓(Ω, ℝ)) (z : ℂ) : 𝕜 :=
  fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • P.a₁₁ y) w 1) z 1 +
  fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • P.a₁₂ y) w 1) z I +
  fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • P.a₂₁ y) w I) z 1 +
  fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • P.a₂₂ y) w I) z I -
  fderiv ℝ (fun y ↦ (φ y : ℝ) • P.b₁ y) z 1 -
  fderiv ℝ (fun y ↦ (φ y : ℝ) • P.b₂ y) z I +
  (φ z : ℝ) • P.c₀ z

theorem formalAdjoint_def (P : SecondOrderDiffOp Ω 𝕜) (φ : 𝓓(Ω, ℝ)) (z : ℂ) :
    P.formalAdjoint φ z =
      fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • P.a₁₁ y) w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • P.a₁₂ y) w 1) z I +
      fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • P.a₂₁ y) w I) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • P.a₂₂ y) w I) z I -
      fderiv ℝ (fun y ↦ (φ y : ℝ) • P.b₁ y) z 1 -
      fderiv ℝ (fun y ↦ (φ y : ℝ) • P.b₂ y) z I +
      (φ z : ℝ) • P.c₀ z := by rfl

/-- Distributional equation `P u = f` on `Ω`: both `u` and `f` are locally integrable on `Ω` and
`∫ z, P.formalAdjoint φ z • u z = ∫ z, (φ : ℂ → ℝ) z • f z` for every `φ : 𝓓(Ω, ℝ)`. -/
def HasWeakSolutionOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    (P : SecondOrderDiffOp Ω 𝕜) (u f : ℂ → F) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn f Ω volume ∧
    ∀ φ : 𝓓(Ω, ℝ), ∫ z, P.formalAdjoint φ z • u z = ∫ z, (φ : ℂ → ℝ) z • f z

theorem hasWeakSolutionOn_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    (P : SecondOrderDiffOp Ω 𝕜) (u f : ℂ → F) :
    P.HasWeakSolutionOn u f =
      (LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn f Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ z, P.formalAdjoint φ z • u z = ∫ z, (φ : ℂ → ℝ) z • f z) := by rfl

@[simp]
theorem hasWeakSolutionOn_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    (P : SecondOrderDiffOp Ω 𝕜) (u f : ℂ → F) :
    P.HasWeakSolutionOn u f ↔
      LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn f Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ), ∫ z, P.formalAdjoint φ z • u z = ∫ z, (φ : ℂ → ℝ) z • f z := by rfl

private lemma contDiff_test_smul {g : ℂ → 𝕜} (hg : ContDiffOn ℝ ∞ g Ω) (φ : 𝓓(Ω, ℝ)) :
    ContDiff ℝ ∞ (fun z ↦ (φ z : ℝ) • g z) :=
  contDiff_of_contDiffOn_union_of_isOpen (φ.contDiff.contDiffOn.smul hg)
    ((contDiffOn_const (c := (0 : 𝕜))).congr fun _ hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz])
    (Set.eq_univ_of_forall fun z ↦ (em (z ∈ tsupport (φ : ℂ → ℝ))).imp (φ.tsupport_subset ·) id)
    Ω.isOpen (isClosed_tsupport (φ : ℂ → ℝ)).isOpen_compl

private lemma contDiff_fderiv_test_smul {g : ℂ → 𝕜} (hg : ContDiffOn ℝ ∞ g Ω) (φ : 𝓓(Ω, ℝ))
    (v : ℂ) : ContDiff ℝ ∞ (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • g y) w v) :=
  ((contDiff_test_smul hg φ).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma contDiff_snd_fderiv_test_smul {g : ℂ → 𝕜} (hg : ContDiffOn ℝ ∞ g Ω) (φ : 𝓓(Ω, ℝ))
    (v w₀ : ℂ) :
    ContDiff ℝ ∞ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • g y) w v) z w₀) :=
  ((contDiff_fderiv_test_smul hg φ v).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma formalAdjoint_eq_zero_of_notMem_tsupport (P : SecondOrderDiffOp Ω 𝕜)
    (φ : 𝓓(Ω, ℝ)) {z : ℂ} (hz : z ∉ tsupport (φ : ℂ → ℝ)) : P.formalAdjoint φ z = 0 := by
  have h0 (g : ℂ → 𝕜) {x : ℂ} (hx : x ∉ tsupport (φ : ℂ → ℝ)) :
      (fun y ↦ (φ y : ℝ) • g y) =ᶠ[𝓝 x] (0 : ℂ → 𝕜) := by
    filter_upwards [(isClosed_tsupport (φ : ℂ → ℝ)).isOpen_compl.mem_nhds hx] with w hw
    simp [image_eq_zero_of_notMem_tsupport hw]
  have h0' (g : ℂ → 𝕜) {x : ℂ} (hx : x ∉ tsupport (φ : ℂ → ℝ)) :
      fderiv ℝ (fun y ↦ (φ y : ℝ) • g y) x = 0 := by
    simpa using ((h0 g hx).fderiv_eq : fderiv ℝ (fun y ↦ (φ y : ℝ) • g y) x = fderiv ℝ 0 x)
  have h1' (g : ℂ → 𝕜) (v : ℂ) :
      fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • g y) w v) z = 0 := by
    have h1 : (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • g y) w v) =ᶠ[𝓝 z] (0 : ℂ → 𝕜) := by
      filter_upwards [(isClosed_tsupport (φ : ℂ → ℝ)).isOpen_compl.mem_nhds hz] with w hw
      simp [h0' g hw]
    simpa using (h1.fderiv_eq :
      fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • g y) w v) z = fderiv ℝ 0 z)
  simp [formalAdjoint_def, h0' _ hz, h1', image_eq_zero_of_notMem_tsupport hz]

private lemma integrable_formalAdjoint_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (P : SecondOrderDiffOp Ω 𝕜) (φ : 𝓓(Ω, ℝ)) {u : ℂ → F} (hu : LocallyIntegrableOn u Ω volume) :
    Integrable (fun z ↦ P.formalAdjoint φ z • u z) volume := by
  have hcont : Continuous (P.formalAdjoint φ) :=
    ((((((contDiff_snd_fderiv_test_smul P.ha₁₁ φ 1 1).continuous.add
      (contDiff_snd_fderiv_test_smul P.ha₁₂ φ 1 I).continuous).add
      (contDiff_snd_fderiv_test_smul P.ha₂₁ φ I 1).continuous).add
      (contDiff_snd_fderiv_test_smul P.ha₂₂ φ I I).continuous).sub
      (contDiff_fderiv_test_smul P.hb₁ φ 1).continuous).sub
      (contDiff_fderiv_test_smul P.hb₂ φ I).continuous).add (contDiff_test_smul P.hc₀ φ).continuous
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (φ.hasCompactSupport.mono' fun z hz ↦ by
    by_contra hmem; exact hz (P.formalAdjoint_eq_zero_of_notMem_tsupport φ hmem))
  have huK : IntegrableOn u (tsupport (φ : ℂ → ℝ)) volume :=
    (hu.mono_set φ.tsupport_subset).integrableOn_isCompact φ.hasCompactSupport.isCompact
  have hind : (fun z ↦ P.formalAdjoint φ z • u z) =
      (tsupport (φ : ℂ → ℝ)).indicator (fun z ↦ P.formalAdjoint φ z • u z) := by
    ext z; by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, P.formalAdjoint_eq_zero_of_notMem_tsupport φ hz, zero_smul]
  refine ((integrable_indicator_iff (isClosed_tsupport (φ : ℂ → ℝ)).measurableSet).2
    (huK.norm.const_mul C)).mono ?_ (ae_of_all _ fun z ↦ ?_)
  · rw [hind]
    exact (aestronglyMeasurable_indicator_iff (isClosed_tsupport (φ : ℂ → ℝ)).measurableSet).2
      (hcont.aestronglyMeasurable.smul huK.aestronglyMeasurable)
  · by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · rw [Set.indicator_of_mem hz, norm_smul, Real.norm_of_nonneg
        (mul_nonneg ((norm_nonneg _).trans (hC 0)) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hz, P.formalAdjoint_eq_zero_of_notMem_tsupport φ hz, zero_smul,
        norm_zero, norm_zero]

private lemma integral_fderiv_test_smul_eq_zero {g : ℂ → 𝕜} (hg : ContDiffOn ℝ ∞ g Ω)
    (φ : 𝓓(Ω, ℝ)) (v : ℂ) :
    Integrable (fun z ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • g y) z v) volume ∧
      ∫ z, fderiv ℝ (fun y ↦ (φ y : ℝ) • g y) z v = 0 := by
  have h1 : ContDiff ℝ 1 (fun y ↦ (φ y : ℝ) • g y) :=
    (contDiff_test_smul hg φ).of_le (WithTop.coe_le_coe.mpr le_top)
  exact ⟨TauCeti.integrable_fderiv_apply_of_hasCompactSupport h1 φ.hasCompactSupport.smul_right v,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport h1 φ.hasCompactSupport.smul_right v⟩

private lemma integral_snd_fderiv_test_smul_eq_zero {g : ℂ → 𝕜} (hg : ContDiffOn ℝ ∞ g Ω)
    (φ : 𝓓(Ω, ℝ)) (v w : ℂ) :
    Integrable (fun z ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ (φ x : ℝ) • g x) y v) z w) volume ∧
      ∫ z, fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ (φ x : ℝ) • g x) y v) z w = 0 := by
  have h1 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ (fun x ↦ (φ x : ℝ) • g x) y v) :=
    (contDiff_fderiv_test_smul hg φ v).of_le (WithTop.coe_le_coe.mpr le_top)
  have hs : HasCompactSupport (fun y ↦ fderiv ℝ (fun x ↦ (φ x : ℝ) • g x) y v) :=
    (φ.hasCompactSupport.smul_right.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] 𝕜 ↦ L v) rfl
  exact ⟨TauCeti.integrable_fderiv_apply_of_hasCompactSupport h1 hs w,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport h1 hs w⟩

private lemma integral_formalAdjoint_smul_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [CompleteSpace F] (P : SecondOrderDiffOp Ω 𝕜)
    (φ : 𝓓(Ω, ℝ)) (u₀ : F) :
    ∫ z, P.formalAdjoint φ z • u₀ = ∫ z, (φ : ℂ → ℝ) z • (P.c₀ z • u₀) := by
  obtain ⟨hi11, hz11⟩ := integral_snd_fderiv_test_smul_eq_zero P.ha₁₁ φ 1 1
  obtain ⟨hi12, hz12⟩ := integral_snd_fderiv_test_smul_eq_zero P.ha₁₂ φ 1 I
  obtain ⟨hi21, hz21⟩ := integral_snd_fderiv_test_smul_eq_zero P.ha₂₁ φ I 1
  obtain ⟨hi22, hz22⟩ := integral_snd_fderiv_test_smul_eq_zero P.ha₂₂ φ I I
  obtain ⟨hib1, hzb1⟩ := integral_fderiv_test_smul_eq_zero P.hb₁ φ 1
  obtain ⟨hib2, hzb2⟩ := integral_fderiv_test_smul_eq_zero P.hb₂ φ I
  have hic0 : Integrable (fun z ↦ (φ z : ℝ) • P.c₀ z) volume :=
    (contDiff_test_smul P.hc₀ φ).continuous.integrable_of_hasCompactSupport
      φ.hasCompactSupport.smul_right
  have h_eq : (∫ z, P.formalAdjoint φ z) = ∫ z, (φ z : ℝ) • P.c₀ z := by
    have h1 := integral_add hi11 hi12
    have h2 := integral_add (hi11.add hi12) hi21
    have h3 := integral_add ((hi11.add hi12).add hi21) hi22
    have h4 := integral_sub (((hi11.add hi12).add hi21).add hi22) hib1
    have h5 := integral_sub ((((hi11.add hi12).add hi21).add hi22).sub hib1) hib2
    have h6 := integral_add (((((hi11.add hi12).add hi21).add hi22).sub hib1).sub hib2) hic0
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4 h5 h6
    simp_rw [formalAdjoint_def]
    rw [h6, h5, h4, h3, h2, h1, hz11, hz12, hz21, hz22, hzb1, hzb2]; simp
  rw [integral_smul_const, h_eq, ← integral_smul_const]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [smul_assoc])

private lemma formalAdjoint_add (P : SecondOrderDiffOp Ω 𝕜) (ψ η : 𝓓(Ω, ℝ)) (z : ℂ) :
    P.formalAdjoint (ψ + η) z = P.formalAdjoint ψ z + P.formalAdjoint η z := by
  have hd1 (g : ℂ → 𝕜) (hg : ContDiffOn ℝ ∞ g Ω) (v w : ℂ) :
      fderiv ℝ (fun y ↦ ((ψ + η) y : ℝ) • g y) w v =
        fderiv ℝ (fun y ↦ (ψ y : ℝ) • g y) w v + fderiv ℝ (fun y ↦ (η y : ℝ) • g y) w v := by
    rw [show (fun y ↦ ((ψ + η) y : ℝ) • g y) = (fun y ↦ (ψ y : ℝ) • g y) +
        (fun y ↦ (η y : ℝ) • g y) from funext fun y ↦ by simp [add_smul],
      fderiv_add ((contDiff_test_smul hg ψ).differentiable (by simp) w)
        ((contDiff_test_smul hg η).differentiable (by simp) w), add_apply]
  have hd2 (g : ℂ → 𝕜) (hg : ContDiffOn ℝ ∞ g Ω) (v w₀ : ℂ) :
      fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ ((ψ + η) y : ℝ) • g y) w v) z w₀ =
        fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (ψ y : ℝ) • g y) w v) z w₀ +
          fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (η y : ℝ) • g y) w v) z w₀ := by
    rw [show (fun w ↦ fderiv ℝ (fun y ↦ ((ψ + η) y : ℝ) • g y) w v) =
        (fun w ↦ fderiv ℝ (fun y ↦ (ψ y : ℝ) • g y) w v) +
          (fun w ↦ fderiv ℝ (fun y ↦ (η y : ℝ) • g y) w v) from funext fun w ↦ hd1 g hg v w,
      fderiv_add ((contDiff_fderiv_test_smul hg ψ v).differentiable (by simp) z)
        ((contDiff_fderiv_test_smul hg η v).differentiable (by simp) z), add_apply]
  rw [formalAdjoint_def, formalAdjoint_def, formalAdjoint_def,
    hd1 _ P.hb₁, hd1 _ P.hb₂, hd2 _ P.ha₁₁, hd2 _ P.ha₁₂, hd2 _ P.ha₂₁, hd2 _ P.ha₂₂]
  simp only [FunLike.coe_add, Pi.add_apply, add_smul]; abel

private lemma cutoff_smul_fderiv_bounds {R r C₁ C₂ M₀ M₁ M₂ : ℝ} (hr : 0 < r)
    (hrR : r ≤ R / 2) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1)
    (hχ1 : ∀ w, ‖fderiv ℝ χ w‖ ≤ C₁ * r⁻¹) (hχ2 : ∀ w, ‖fderiv ℝ (fderiv ℝ χ) w‖ ≤ C₂ * r⁻¹ ^ 2)
    {h : ℂ → 𝕜} (hh : ContDiff ℝ ∞ h) (hh0 : ∀ w, ‖h w‖ ≤ M₀)
    (hh1 : ∀ w, ‖fderiv ℝ h w‖ ≤ M₁) (hh2 : ∀ w, ‖fderiv ℝ (fderiv ℝ h) w‖ ≤ M₂) (z : ℂ) :
    ‖χ z • h z‖ ≤ M₀ * (R / 2) ^ 2 * r⁻¹ ^ 2 ∧
    (∀ v : ℂ, ‖v‖ = 1 →
      ‖fderiv ℝ (fun y ↦ χ y • h y) z v‖ ≤ (M₁ * (R / 2) + M₀ * C₁) * (R / 2) * r⁻¹ ^ 2) ∧
    (∀ v w : ℂ, ‖v‖ = 1 → ‖w‖ = 1 → ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ χ x • h x) y v) z w‖ ≤
      (M₂ * (R / 2) ^ 2 + 2 * M₁ * C₁ * (R / 2) + M₀ * C₂) * r⁻¹ ^ 2) := by
  have h1_le : 1 ≤ (R / 2) * r⁻¹ := by rw [le_mul_inv_iff₀ hr, one_mul]; exact hrR
  have h1_le2 : 1 ≤ (R / 2) ^ 2 * r⁻¹ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ zero_le_one h1_le 2
  have hr_le2 : r⁻¹ ≤ (R / 2) * r⁻¹ ^ 2 := by
    calc r⁻¹ = 1 * r⁻¹ := (one_mul _).symm
      _ ≤ ((R / 2) * r⁻¹) * r⁻¹ := mul_le_mul_of_nonneg_right h1_le (inv_nonneg.2 hr.le)
      _ = (R / 2) * r⁻¹ ^ 2 := by ring
  have hdχ := hχ.differentiable (by simp)
  have hdh := hh.differentiable (by simp)
  have hDχ := (hχ.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hDh := (hh.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  refine ⟨?_, fun v hv ↦ ?_, fun v w hv hw ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (hχ0 z).1]
    calc χ z * ‖h z‖ ≤ 1 * M₀ := mul_le_mul (hχ0 z).2 (hh0 z) (norm_nonneg _) zero_le_one
      _ = M₀ * 1 := by ring
      _ ≤ M₀ * ((R / 2) ^ 2 * r⁻¹ ^ 2) := mul_le_mul_of_nonneg_left h1_le2 hM₀
      _ = M₀ * (R / 2) ^ 2 * r⁻¹ ^ 2 := by ring
  · rw [fderiv_fun_smul (hdχ z) (hdh z)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    calc ‖χ z • fderiv ℝ h z v + fderiv ℝ χ z v • h z‖
        ≤ ‖χ z‖ * ‖fderiv ℝ h z v‖ + ‖fderiv ℝ χ z v‖ * ‖h z‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
      _ ≤ 1 * M₁ + (C₁ * r⁻¹) * M₀ := add_le_add
          (mul_le_mul (by rw [Real.norm_of_nonneg (hχ0 z).1]; exact (hχ0 z).2)
            ((dir1_norm_le h z v hv).trans (hh1 z)) (norm_nonneg _) zero_le_one)
          (mul_le_mul ((dir1_norm_le χ z v hv).trans (hχ1 z)) (hh0 z) (norm_nonneg _)
            (by positivity))
      _ ≤ M₁ * ((R / 2) ^ 2 * r⁻¹ ^ 2) + M₀ * C₁ * ((R / 2) * r⁻¹ ^ 2) := by
          rw [one_mul, show C₁ * r⁻¹ * M₀ = M₀ * C₁ * r⁻¹ by ring]
          exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le2 hM₁)
            (mul_le_mul_of_nonneg_left hr_le2 (mul_nonneg hM₀ hC₁))
      _ = (M₁ * (R / 2) + M₀ * C₁) * (R / 2) * r⁻¹ ^ 2 := by ring
  · have hev : (fun y ↦ fderiv ℝ (fun x ↦ χ x • h x) y v) =
        (fun y ↦ χ y • fderiv ℝ h y v) + (fun y ↦ fderiv ℝ χ y v • h y) := funext fun y ↦ by
      rw [fderiv_fun_smul (hdχ y) (hdh y)]; simp
    have hdχv := (hDχ z).clm_apply (differentiableAt_const v)
    have hdhv := (hDh z).clm_apply (differentiableAt_const v)
    have hadd : fderiv ℝ ((fun y ↦ χ y • fderiv ℝ h y v) + (fun y ↦ fderiv ℝ χ y v • h y)) z w =
        fderiv ℝ (fun y ↦ χ y • fderiv ℝ h y v) z w +
          fderiv ℝ (fun y ↦ fderiv ℝ χ y v • h y) z w :=
      DFunLike.congr_fun (fderiv_add ((hdχ z).smul hdhv) (hdχv.smul (hdh z))) w
    rw [hev, hadd, fderiv_fun_smul (hdχ z) hdhv, fderiv_fun_smul hdχv (hdh z)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    have hC : C₁ * r⁻¹ * M₁ ≤ M₁ * C₁ * ((R / 2) * r⁻¹ ^ 2) := by
      rw [show C₁ * r⁻¹ * M₁ = M₁ * C₁ * r⁻¹ by ring]
      exact mul_le_mul_of_nonneg_left hr_le2 (mul_nonneg hM₁ hC₁)
    have hM₂' : M₂ ≤ M₂ * ((R / 2) ^ 2 * r⁻¹ ^ 2) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le2 hM₂
    calc ‖(χ z • fderiv ℝ (fun y ↦ fderiv ℝ h y v) z w + fderiv ℝ χ z w • fderiv ℝ h z v) +
          (fderiv ℝ χ z v • fderiv ℝ h z w + fderiv ℝ (fun y ↦ fderiv ℝ χ y v) z w • h z)‖
        ≤ (‖χ z‖ * ‖fderiv ℝ (fun y ↦ fderiv ℝ h y v) z w‖ +
            ‖fderiv ℝ χ z w‖ * ‖fderiv ℝ h z v‖) +
          (‖fderiv ℝ χ z v‖ * ‖fderiv ℝ h z w‖ +
            ‖fderiv ℝ (fun y ↦ fderiv ℝ χ y v) z w‖ * ‖h z‖) :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (by rw [norm_smul, norm_smul]))
            ((norm_add_le _ _).trans (by rw [norm_smul, norm_smul])))
      _ ≤ (1 * M₂ + (C₁ * r⁻¹) * M₁) + ((C₁ * r⁻¹) * M₁ + (C₂ * r⁻¹ ^ 2) * M₀) := by
          gcongr
          · rw [Real.norm_of_nonneg (hχ0 z).1]; exact (hχ0 z).2
          · exact (dir2_norm_le (hDh z) hv hw).trans (hh2 z)
          · exact (dir1_norm_le χ z w hw).trans (hχ1 z)
          · exact (dir1_norm_le h z v hv).trans (hh1 z)
          · exact (dir1_norm_le χ z v hv).trans (hχ1 z)
          · exact (dir1_norm_le h z w hw).trans (hh1 z)
          · exact (dir2_norm_le (hDχ z) hv hw).trans (hχ2 z)
          · exact hh0 z
      _ ≤ (M₂ * ((R / 2) ^ 2 * r⁻¹ ^ 2) + M₁ * C₁ * ((R / 2) * r⁻¹ ^ 2)) +
            (M₁ * C₁ * ((R / 2) * r⁻¹ ^ 2) + M₀ * C₂ * r⁻¹ ^ 2) := by
          rw [one_mul]; exact add_le_add (add_le_add hM₂' hC) (add_le_add hC (le_of_eq (by ring)))
      _ = (M₂ * (R / 2) ^ 2 + 2 * M₁ * C₁ * (R / 2) + M₀ * C₂) * r⁻¹ ^ 2 := by ring

private lemma exists_bound_formalAdjoint_cutoff_mul {c : ℂ} {R : ℝ} (hR : 0 < R)
    (P : SecondOrderDiffOp ⟨Metric.ball c R, Metric.isOpen_ball⟩ 𝕜)
    (φ : 𝓓(⟨Metric.ball c R, Metric.isOpen_ball⟩, ℝ)) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {r : ℝ} {χ : ℂ → ℝ} (η : 𝓓(⟨Metric.ball c R, Metric.isOpen_ball⟩, ℝ)),
      0 < r → r ≤ R / 2 → ContDiff ℝ ∞ χ → (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) →
      (∀ z, r ≤ dist z c → χ z = 0) → (∀ z, ‖fderiv ℝ χ z‖ ≤ C₁ * r⁻¹) →
      (∀ z, ‖fderiv ℝ (fderiv ℝ χ) z‖ ≤ C₂ * r⁻¹ ^ 2) →
      (∀ z, (η : ℂ → ℝ) z = χ z * (φ : ℂ → ℝ) z) →
      (∀ z ∉ Metric.closedBall c r, P.formalAdjoint η z = 0) ∧
      (∀ z ∈ Metric.closedBall c r, ‖P.formalAdjoint η z‖ ≤ M * r⁻¹ ^ 2) := by
  let Ω : Opens ℂ := ⟨Metric.ball c R, Metric.isOpen_ball⟩
  have term_bd : ∀ g : ℂ → 𝕜, ContDiffOn ℝ ∞ g Ω → ∃ Mg : ℝ, 0 ≤ Mg ∧
      ∀ {r : ℝ} {χ : ℂ → ℝ} (η : 𝓓(Ω, ℝ)), 0 < r → r ≤ R / 2 → ContDiff ℝ ∞ χ →
        (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) → (∀ w, ‖fderiv ℝ χ w‖ ≤ C₁ * r⁻¹) →
        (∀ w, ‖fderiv ℝ (fderiv ℝ χ) w‖ ≤ C₂ * r⁻¹ ^ 2) →
        (∀ w, (η : ℂ → ℝ) w = χ w * (φ : ℂ → ℝ) w) → ∀ z,
        ‖(η z : ℝ) • g z‖ ≤ Mg * r⁻¹ ^ 2 ∧
        (∀ v : ℂ, ‖v‖ = 1 → ‖fderiv ℝ (fun y ↦ (η y : ℝ) • g y) z v‖ ≤ Mg * r⁻¹ ^ 2) ∧
        (∀ v w : ℂ, ‖v‖ = 1 → ‖w‖ = 1 →
          ‖fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ (η x : ℝ) • g x) y v) z w‖ ≤ Mg * r⁻¹ ^ 2) := by
    intro g hg
    let h : ℂ → 𝕜 := fun z ↦ (φ z : ℝ) • g z
    have hh : ContDiff ℝ ∞ h := contDiff_test_smul hg φ
    have hsupp : HasCompactSupport h := φ.hasCompactSupport.smul_right
    obtain ⟨M₀, hM₀⟩ := hh.continuous.bounded_above_of_compact_support hsupp
    obtain ⟨M₁, hM₁⟩ :=
      (hh.continuous_fderiv (by simp)).bounded_above_of_compact_support (hsupp.fderiv ℝ)
    obtain ⟨M₂, hM₂⟩ :=
      ((hh.fderiv_right (m := 1) (by simp)).continuous_fderiv one_ne_zero)
        |>.bounded_above_of_compact_support ((hsupp.fderiv ℝ).fderiv ℝ)
    have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
    have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
    have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0)
    have hR2 : 0 ≤ R / 2 := (half_pos hR).le
    let A₀ := M₀ * (R / 2) ^ 2
    let A₁ := (M₁ * (R / 2) + M₀ * C₁) * (R / 2)
    let A₂ := M₂ * (R / 2) ^ 2 + 2 * M₁ * C₁ * (R / 2) + M₀ * C₂
    have hA₀ : 0 ≤ A₀ := mul_nonneg hM₀0 (sq_nonneg _)
    have hA₁ : 0 ≤ A₁ := mul_nonneg (add_nonneg (mul_nonneg hM₁0 hR2) (mul_nonneg hM₀0 hC₁)) hR2
    have hA₂ : 0 ≤ A₂ := add_nonneg (add_nonneg (mul_nonneg hM₂0 (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM₁0) hC₁) hR2)) (mul_nonneg hM₀0 hC₂)
    have h0 : A₀ ≤ A₀ + A₁ + A₂ := by
      rw [add_assoc]; exact le_add_of_nonneg_right (add_nonneg hA₁ hA₂)
    have h1 : A₁ ≤ A₀ + A₁ + A₂ := by linarith
    have h2 : A₂ ≤ A₀ + A₁ + A₂ := le_add_of_nonneg_left (add_nonneg hA₀ hA₁)
    refine ⟨A₀ + A₁ + A₂, by positivity, fun {r χ} η hr hrR hχ hχ0 hχ1 hχ2 hη z ↦ ?_⟩
    have heq : (fun y ↦ (η y : ℝ) • g y) = fun y ↦ χ y • h y := funext fun y ↦ by
      dsimp [h]; rw [hη y, mul_smul]
    rw [show (η z : ℝ) • g z = χ z • h z from congrFun heq z, heq]
    obtain ⟨b0, b1, b2⟩ := cutoff_smul_fderiv_bounds hr hrR hC₁ hC₂ hM₀0 hM₁0 hM₂0
      hχ hχ0 hχ1 hχ2 hh hM₀ hM₁ hM₂ z
    exact ⟨b0.trans (mul_le_mul_of_nonneg_right h0 (by positivity)),
      fun v hv ↦ (b1 v hv).trans (mul_le_mul_of_nonneg_right h1 (by positivity)),
      fun v w hv hw ↦ (b2 v w hv hw).trans (mul_le_mul_of_nonneg_right h2 (by positivity))⟩
  obtain ⟨Ma₁₁, hMa₁₁, ha₁₁⟩ := term_bd P.a₁₁ P.ha₁₁
  obtain ⟨Ma₁₂, hMa₁₂, ha₁₂⟩ := term_bd P.a₁₂ P.ha₁₂
  obtain ⟨Ma₂₁, hMa₂₁, ha₂₁⟩ := term_bd P.a₂₁ P.ha₂₁
  obtain ⟨Ma₂₂, hMa₂₂, ha₂₂⟩ := term_bd P.a₂₂ P.ha₂₂
  obtain ⟨Mb₁, hMb₁, hb₁⟩ := term_bd P.b₁ P.hb₁
  obtain ⟨Mb₂, hMb₂, hb₂⟩ := term_bd P.b₂ P.hb₂
  obtain ⟨Mc₀, hMc₀, hc₀⟩ := term_bd P.c₀ P.hc₀
  refine ⟨Ma₁₁ + Ma₁₂ + Ma₂₁ + Ma₂₂ + Mb₁ + Mb₂ + Mc₀, by positivity,
    fun {r χ} η hr hrR hχ hχ0 hχ_supp hχ1 hχ2 hη ↦ ⟨fun z hz ↦ ?_, fun z _ ↦ ?_⟩⟩
  · have h_not : z ∉ tsupport (η : ℂ → ℝ) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      change (η : ℂ → ℝ) w = 0
      rw [hη w, hχ_supp w (not_le.mp (by simpa [Metric.mem_closedBall] using hw)).le, zero_mul]
    exact P.formalAdjoint_eq_zero_of_notMem_tsupport η h_not
  · have t1 := (ha₁₁ η hr hrR hχ hχ0 hχ1 hχ2 hη z).2.2 1 1 (by simp) (by simp)
    have t2 := (ha₁₂ η hr hrR hχ hχ0 hχ1 hχ2 hη z).2.2 1 I (by simp) (by simp)
    have t3 := (ha₂₁ η hr hrR hχ hχ0 hχ1 hχ2 hη z).2.2 I 1 (by simp) (by simp)
    have t4 := (ha₂₂ η hr hrR hχ hχ0 hχ1 hχ2 hη z).2.2 I I (by simp) (by simp)
    have t5 := (hb₁ η hr hrR hχ hχ0 hχ1 hχ2 hη z).2.1 1 (by simp)
    have t6 := (hb₂ η hr hrR hχ hχ0 hχ1 hχ2 hη z).2.1 I (by simp)
    have t7 := (hc₀ η hr hrR hχ hχ0 hχ1 hχ2 hη z).1
    rw [formalAdjoint_def]
    calc ‖_‖ ≤ ‖fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (η y : ℝ) • P.a₁₁ y) w 1) z 1‖ +
            ‖fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (η y : ℝ) • P.a₁₂ y) w 1) z I‖ +
            ‖fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (η y : ℝ) • P.a₂₁ y) w I) z 1‖ +
            ‖fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (η y : ℝ) • P.a₂₂ y) w I) z I‖ +
            ‖fderiv ℝ (fun y ↦ (η y : ℝ) • P.b₁ y) z 1‖ +
            ‖fderiv ℝ (fun y ↦ (η y : ℝ) • P.b₂ y) z I‖ +
            ‖(η z : ℝ) • P.c₀ z‖ := by
          refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
            (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left
              ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
                (add_le_add_left (norm_add_le _ _) _)) _)) _)) _)) _)
      _ ≤ Ma₁₁ * r⁻¹ ^ 2 + Ma₁₂ * r⁻¹ ^ 2 + Ma₂₁ * r⁻¹ ^ 2 + Ma₂₂ * r⁻¹ ^ 2 +
            Mb₁ * r⁻¹ ^ 2 + Mb₂ * r⁻¹ ^ 2 + Mc₀ * r⁻¹ ^ 2 := by gcongr
      _ = _ := by ring

private lemma hasWeakSolutionOn_sub_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] [CompleteSpace F] (P : SecondOrderDiffOp Ω 𝕜)
    {u f : ℂ → F} (hw : P.HasWeakSolutionOn u f) (u₀ : F) :
    P.HasWeakSolutionOn (fun z ↦ u z - u₀) (fun z ↦ f z - P.c₀ z • u₀) := by
  have hc₀ : LocallyIntegrableOn (fun z ↦ P.c₀ z • u₀) Ω volume :=
    (P.hc₀.continuousOn.smul continuousOn_const).locallyIntegrableOn Ω.isOpen.measurableSet
  refine ⟨hw.1.sub (continuousOn_const.locallyIntegrableOn Ω.isOpen.measurableSet),
    hw.2.1.sub hc₀, fun φ ↦ ?_⟩
  simp_rw [smul_sub]
  rw [integral_sub (P.integrable_formalAdjoint_smul φ hw.1)
      (P.integrable_formalAdjoint_smul φ
        (continuousOn_const.locallyIntegrableOn Ω.isOpen.measurableSet)),
    integral_sub (TestFunction.integrable_smul φ hw.2.1) (TestFunction.integrable_smul φ hc₀),
    hw.2.2 φ, P.integral_formalAdjoint_smul_const φ u₀]

/-- **Lemma 3.3 (arbitrary disk)**: if `u` is continuous on
`B(c, R)`, `f ∈ L¹_loc(B(c, R))`, and `P u = f` distributionally on `B(c, R) \ {c}` for a
second-order smooth linear differential operator `P`, then `P u = f` distributionally on
`B(c, R)`. -/
theorem hasWeakSolutionOn_ball_of_punctured_of_continuousOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    {c : ℂ} {R : ℝ} (hR : 0 < R) (P : SecondOrderDiffOp ⟨Metric.ball c R, Metric.isOpen_ball⟩ 𝕜)
    {u f : ℂ → F} (hu : ContinuousOn u (Metric.ball c R))
    (hf : LocallyIntegrableOn f (Metric.ball c R) volume)
    (hw : (P.mono (show (⟨Metric.ball c R \ {c}, Metric.isOpen_ball.sdiff isClosed_singleton⟩ :
      Opens ℂ) ≤ ⟨Metric.ball c R, Metric.isOpen_ball⟩ from Set.sdiff_subset)).HasWeakSolutionOn
      u f) :
    P.HasWeakSolutionOn u f := by
  let Ω : Opens ℂ := ⟨Metric.ball c R, Metric.isOpen_ball⟩
  let Ω₀ : Opens ℂ := ⟨Metric.ball c R \ {c}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hu_loc : LocallyIntegrableOn u Ω volume :=
    hu.locallyIntegrableOn Metric.isOpen_ball.measurableSet
  refine ⟨hu_loc, hf, fun φ ↦ ?_⟩
  by_cases hF : CompleteSpace F
  swap
  · simp [MeasureTheory.integral_of_not_completeSpace hF]
  let u₀ : F := u c
  let u' : ℂ → F := fun z ↦ u z - u₀
  let f' : ℂ → F := fun z ↦ f z - P.c₀ z • u₀
  have hu'_cont : ContinuousOn u' Ω := hu.sub continuousOn_const
  have hu'_loc : LocallyIntegrableOn u' Ω volume :=
    hu'_cont.locallyIntegrableOn Metric.isOpen_ball.measurableSet
  have hc₀_loc : LocallyIntegrableOn (fun z ↦ P.c₀ z • u₀) Ω volume :=
    (P.hc₀.continuousOn.smul continuousOn_const).locallyIntegrableOn
      Metric.isOpen_ball.measurableSet
  have hf'_loc : LocallyIntegrableOn f' Ω volume := hf.sub hc₀_loc
  have hw' := (P.mono (show Ω₀ ≤ Ω from Set.sdiff_subset)).hasWeakSolutionOn_sub_const hw u₀
  have hsub_eq : (∫ z, P.formalAdjoint φ z • u z) - ∫ z, (φ : ℂ → ℝ) z • f z =
      (∫ z, P.formalAdjoint φ z • u' z) - ∫ z, (φ : ℂ → ℝ) z • f' z := by
    have hL : (∫ z, P.formalAdjoint φ z • u' z) =
        (∫ z, P.formalAdjoint φ z • u z) - ∫ z, P.formalAdjoint φ z • u₀ := by
      simp_rw [u', smul_sub]
      exact integral_sub (P.integrable_formalAdjoint_smul φ hu_loc)
        (P.integrable_formalAdjoint_smul φ
          (continuousOn_const.locallyIntegrableOn Metric.isOpen_ball.measurableSet))
    have hR' : (∫ z, (φ : ℂ → ℝ) z • f' z) =
        (∫ z, (φ : ℂ → ℝ) z • f z) - ∫ z, (φ : ℂ → ℝ) z • (P.c₀ z • u₀) := by
      simp_rw [f', smul_sub]
      exact integral_sub (TestFunction.integrable_smul φ hf)
        (TestFunction.integrable_smul φ hc₀_loc)
    rw [hL, hR', P.integral_formalAdjoint_smul_const φ u₀]; abel
  suffices h0 : (∫ z, P.formalAdjoint φ z • u' z) = ∫ z, (φ : ℂ → ℝ) z • f' z by
    exact sub_eq_zero.mp (hsub_eq.trans (sub_eq_zero.mpr h0))
  obtain ⟨C₁, C₂, hC₁, hC₂, hcut⟩ := exists_cutoff_snd_fderiv_bound
  obtain ⟨M, _, hP_bd⟩ := P.exists_bound_formalAdjoint_cutoff_mul hR φ hC₁ hC₂
  let r : ℕ → ℝ := fun n ↦ (R / 2) / (n + 1 : ℝ)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ div_pos (half_pos hR) (by positivity)
  have hr_le : ∀ n, r n ≤ R / 2 := fun n ↦ div_le_self (half_pos hR).le (by linarith)
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    simpa only [zero_div] using
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose χ hχ_cd hχ_bd hχ_one hχ_supp hχ_d1 hχ_d2 using fun n ↦ hcut c (r n) (hr_pos n)
  let Err : F := (∫ z, P.formalAdjoint φ z • u' z) - ∫ z, (φ : ℂ → ℝ) z • f' z
  suffices hErr : ‖Err‖ = 0 by exact sub_eq_zero.mp (by simpa [Err] using norm_eq_zero.1 hErr)
  have hErr_eq : ∀ n : ℕ, ∃ η : 𝓓(Ω, ℝ), (∀ z, (η : ℂ → ℝ) z = χ n z * (φ : ℂ → ℝ) z) ∧
      Err = (∫ z, P.formalAdjoint η z • u' z) - ∫ z, (φ : ℂ → ℝ) z • (χ n z • f' z) := fun n ↦ by
    obtain ⟨ψ, η, hsplit, hη_eq⟩ :=
      exists_testFunction_cutoff_split (hr_pos n) (hχ_cd n) (hχ_one n) φ
    let ψΩ : 𝓓(Ω, ℝ) :=
      ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans Set.sdiff_subset⟩
    have hφ_eq : φ = ψΩ + η := by ext z; simpa [ψΩ] using hsplit z
    have hL : (∫ z, P.formalAdjoint φ z • u' z) =
        (∫ z, P.formalAdjoint ψΩ z • u' z) + ∫ z, P.formalAdjoint η z • u' z := by
      rw [← integral_add (P.integrable_formalAdjoint_smul ψΩ hu'_loc)
        (P.integrable_formalAdjoint_smul η hu'_loc)]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only; rw [hφ_eq, P.formalAdjoint_add, add_smul])
    have hR' : (∫ z, (φ : ℂ → ℝ) z • f' z) =
        (∫ z, (ψΩ : ℂ → ℝ) z • f' z) + ∫ z, (η : ℂ → ℝ) z • f' z := by
      rw [← integral_add (TestFunction.integrable_smul ψΩ hf'_loc)
        (TestFunction.integrable_smul η hf'_loc)]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by rw [hφ_eq]; simp [add_smul])
    refine ⟨η, hη_eq, ?_⟩
    dsimp only [Err]
    rw [hL, hR',
      show (∫ z, P.formalAdjoint ψΩ z • u' z) = ∫ z, (ψΩ : ℂ → ℝ) z • f' z from hw'.2.2 ψ,
      show (∫ z, (η : ℂ → ℝ) z • f' z) = ∫ z, (φ : ℂ → ℝ) z • (χ n z • f' z) from
        integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hη_eq z, mul_comm, mul_smul])]
    abel
  choose η hη_eq hErr_η using hErr_eq
  have h_f_lim : Tendsto (fun n ↦ ∫ z, (φ : ℂ → ℝ) z • (χ n z • f' z)) atTop (𝓝 0) :=
    (tendsto_smul_cutoff_integral_zero hr_lim (fun n ↦ (hχ_cd n).continuous) hχ_bd hχ_supp
      (TestFunction.integrable_smul φ hf'_loc)).congr fun n ↦
        integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [smul_comm])
  have hu'_cont_c : ContinuousAt u' c :=
    hu'_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  have h_u_lim : Tendsto (fun n ↦ ‖∫ z, P.formalAdjoint (η n) z • u' z‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, huδ⟩ := Metric.continuousAt_iff.mp hu'_cont_c (ε / (M * Real.pi + 1))
      (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr_lim δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hrn_δ : r n < δ := by simpa [Real.dist_eq, abs_of_pos (hr_pos n)] using hN n hn
    obtain ⟨h_out, h_in⟩ := hP_bd (η n) (hr_pos n) (hr_le n) (hχ_cd n) (hχ_bd n) (hχ_supp n)
      (hχ_d1 n) (hχ_d2 n) (hη_eq n)
    let S := Metric.closedBall c (r n)
    have hbd : ∀ z, ‖P.formalAdjoint (η n) z • u' z‖ ≤
        S.indicator (fun _ ↦ M * (r n)⁻¹ ^ 2 * (ε / (M * Real.pi + 1))) z := fun z ↦ by
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz, norm_smul]
        have hu_le : ‖u' z‖ ≤ ε / (M * Real.pi + 1) := by
          simpa [u', u₀, dist_eq_norm] using (huδ ((Metric.mem_closedBall.mp hz).trans_lt hrn_δ)).le
        exact mul_le_mul (h_in z hz) hu_le (norm_nonneg _) (by positivity)
      · rw [Set.indicator_of_notMem hz, h_out z hz, zero_smul, norm_zero]
    have hvol : ∫ _ in S, (M * (r n)⁻¹ ^ 2 * (ε / (M * Real.pi + 1))) =
        M * Real.pi * (ε / (M * Real.pi + 1)) := by
      simp only [S, integral_const, measureReal_def, Complex.volume_closedBall,
        Measure.restrict_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (hr_pos n).le, ENNReal.coe_toReal, smul_eq_mul]
      have hne : r n ≠ 0 := (hr_pos n).ne'; field_simp [hne]
      change Real.pi * M = M * Real.pi; ring
    calc ‖∫ z, P.formalAdjoint (η n) z • u' z‖
        ≤ ∫ z, ‖P.formalAdjoint (η n) z • u' z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, S.indicator (fun _ ↦ M * (r n)⁻¹ ^ 2 * (ε / (M * Real.pi + 1))) z :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
              Metric.isClosed_closedBall.measurableSet)
            (Eventually.of_forall hbd)
      _ = M * Real.pi * (ε / (M * Real.pi + 1)) := by
          rw [integral_indicator Metric.isClosed_closedBall.measurableSet, hvol]
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith [hε]
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa using h_u_lim.add h_f_lim.norm) fun n ↦ ?_) (norm_nonneg _)
  rw [hErr_η n]; exact norm_sub_le _ _

/-- **Lemma 3.3 (unit disk)**: if `u` is continuous on `𝔻`,
`f ∈ L¹_loc(𝔻)`, and `P u = f` distributionally on `𝔻 \ {0}`, then `P u = f` distributionally on
`𝔻`. -/
theorem hasWeakSolutionOn_unitBall_of_punctured_of_continuousOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
    (P : SecondOrderDiffOp ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩ 𝕜)
    {u f : ℂ → F} (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1))
    (hf : LocallyIntegrableOn f (Metric.ball (0 : ℂ) 1) volume)
    (hw : (P.mono (show (⟨Metric.ball (0 : ℂ) 1 \ {0},
      Metric.isOpen_ball.sdiff isClosed_singleton⟩ : Opens ℂ) ≤
        ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩ from Set.sdiff_subset)).HasWeakSolutionOn
      u f) :
    P.HasWeakSolutionOn u f :=
  P.hasWeakSolutionOn_ball_of_punctured_of_continuousOn one_pos hu hf hw

end SecondOrderDiffOp

/-! ### Specializations of Lemma 3.3 to `Δ` and `∂_z²` -/

/-- The Laplacian `Δ = ∂₁² + ∂_I²` packaged as a `SecondOrderDiffOp Ω ℝ`. -/
def laplacianOp (Ω : Opens ℂ) : SecondOrderDiffOp Ω ℝ where
  a₁₁ := fun _ ↦ 1; a₁₂ := 0; a₂₁ := 0; a₂₂ := fun _ ↦ 1; b₁ := 0; b₂ := 0; c₀ := 0
  ha₁₁ := contDiffOn_const; ha₁₂ := contDiffOn_const; ha₂₁ := contDiffOn_const
  ha₂₂ := contDiffOn_const; hb₁ := contDiffOn_const; hb₂ := contDiffOn_const
  hc₀ := contDiffOn_const

private lemma laplacianOp_formalAdjoint_eq (Ω : Opens ℂ) (φ : 𝓓(Ω, ℝ)) (z : ℂ) :
    (laplacianOp Ω).formalAdjoint φ z = Δ (φ : ℂ → ℝ) z := by
  have hDφ : DifferentiableAt ℝ (fderiv ℝ (φ : ℂ → ℝ)) z :=
    (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hDφ,
    SecondOrderDiffOp.formalAdjoint_def]
  simp [laplacianOp]

/-- **Lemma 3.3 specialization to the Laplacian (`ball c R`)**. -/
theorem hasWeakLaplacianOn_ball_of_punctured_of_continuousOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℂ} {R : ℝ} (hR : 0 < R) {u g : ℂ → F} (hu : ContinuousOn u (Metric.ball c R))
    (hg : LocallyIntegrableOn g (Metric.ball c R) volume)
    (hw : HasWeakLaplacianOn
      ⟨Metric.ball c R \ {c}, Metric.isOpen_ball.sdiff isClosed_singleton⟩ u g) :
    HasWeakLaplacianOn ⟨Metric.ball c R, Metric.isOpen_ball⟩ u g := by
  let Ω : Opens ℂ := ⟨Metric.ball c R, Metric.isOpen_ball⟩
  let Ω₀ : Opens ℂ := ⟨Metric.ball c R \ {c}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hP0 : ((laplacianOp Ω).mono (show Ω₀ ≤ Ω from Set.sdiff_subset)).HasWeakSolutionOn
      u g := by
    refine ⟨hw.locallyIntegrableOn, hw.locallyIntegrableOn_rhs, fun φ ↦ ?_⟩
    rw [← hw.integral_laplacian_smul_eq φ]; congr 1; ext z
    exact congrArg (· • u z) (laplacianOp_formalAdjoint_eq Ω₀ φ z)
  have hP := (laplacianOp Ω).hasWeakSolutionOn_ball_of_punctured_of_continuousOn hR hu hg hP0
  refine hasWeakLaplacianOn_iff.2 ⟨hP.1, hP.2.1, fun φ ↦ ?_⟩
  simpa only [laplacianOp_formalAdjoint_eq Ω φ] using hP.2.2 φ

/-- **Lemma 3.3 specialization to the Laplacian (`𝔻`)**. -/
theorem hasWeakLaplacianOn_unitBall_of_punctured_of_continuousOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u g : ℂ → F}
    (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1))
    (hg : LocallyIntegrableOn g (Metric.ball (0 : ℂ) 1) volume)
    (hw : HasWeakLaplacianOn
      ⟨Metric.ball (0 : ℂ) 1 \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩ u g) :
    HasWeakLaplacianOn ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩ u g :=
  hasWeakLaplacianOn_ball_of_punctured_of_continuousOn one_pos hu hg hw

/-- Distributional pure second Wirtinger equation `∂_z² u = h` on `Ω : Opens ℂ`: both `u` and `h`
are locally integrable on `Ω` and `∫ z, ∂_z² φ z • u z = ∫ z, φ z • h z` for every
`φ : 𝓓(Ω, ℝ)`. -/
def HasWeakPureSecondWirtingerDerivOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Ω : Opens ℂ) (u h : ℂ → F) : Prop :=
  LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn h Ω volume ∧
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ z, TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 •
        u z = ∫ z, (φ : ℂ → ℝ) z • h z

theorem hasWeakPureSecondWirtingerDerivOn_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Ω : Opens ℂ) (u h : ℂ → F) :
    HasWeakPureSecondWirtingerDerivOn Ω u h =
      (LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn h Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ z, TauCeti.wirtingerDeriv
            (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 • u z =
            ∫ z, (φ : ℂ → ℝ) z • h z) := by rfl

@[simp]
theorem hasWeakPureSecondWirtingerDerivOn_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Ω : Opens ℂ) (u h : ℂ → F) :
    HasWeakPureSecondWirtingerDerivOn Ω u h ↔
      LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn h Ω volume ∧
        ∀ φ : 𝓓(Ω, ℝ),
          ∫ z, TauCeti.wirtingerDeriv
            (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 • u z =
            ∫ z, (φ : ℂ → ℝ) z • h z := by rfl

theorem HasWeakPureSecondWirtingerDerivOn.integral_wirtingerDeriv_sq_smul_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {Ω : Opens ℂ} {u h : ℂ → F}
    (hw : HasWeakPureSecondWirtingerDerivOn Ω u h) (φ : 𝓓(Ω, ℝ)) :
    ∫ z, TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 •
        u z = ∫ z, (φ : ℂ → ℝ) z • h z :=
  hw.2.2 φ

private lemma test_symm_snd_fderiv {Ω : Opens ℂ} (φ : 𝓓(Ω, ℝ)) (z : ℂ) :
    fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z 1 =
      fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I := by
  have hDφ : DifferentiableAt ℝ (fderiv ℝ (φ : ℂ → ℝ)) z :=
    (φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
  rw [TauCeti.fderiv_clm_apply_const_apply hDφ I 1, TauCeti.fderiv_clm_apply_const_apply hDφ 1 I]
  exact ((φ.contDiff.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq 1 I

/-- Explicit second-order partial-derivative formula for `∂_z²` on a real test function `φ`. -/
theorem wirtingerDeriv_wirtingerDeriv_ofReal_eq {Ω : Opens ℂ} (φ : 𝓓(Ω, ℝ)) (z : ℂ) :
    TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 =
      ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z 1 : ℂ) -
        fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z I -
        2 * I * fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z I) / 4 := by
  have h1 (w : ℂ) : TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1 =
      (2 : ℂ)⁻¹ * ((fderiv ℝ (φ : ℂ → ℝ) w 1 : ℂ) - I * fderiv ℝ (φ : ℂ → ℝ) w I) := by
    have hfd (v : ℂ) : fderiv ℝ (fun y ↦ (φ y : ℂ)) w v = (fderiv ℝ (φ : ℂ → ℝ) w v : ℂ) := by
      have h := (Complex.ofRealCLM.hasFDerivAt.comp w
        (φ.contDiff.differentiable (by simp) w).hasFDerivAt).fderiv
      change fderiv ℝ (fun y ↦ (φ y : ℂ)) w = _ at h; rw [h]; simp
    rw [TauCeti.wirtingerDeriv_apply, smul_eq_mul, smul_eq_mul, hfd 1,
      show (I • (1 : ℂ)) = I by simp, hfd I]
  have hd_of (v w : ℂ) : DifferentiableAt ℝ (fun y ↦ (fderiv ℝ (φ : ℂ → ℝ) y v : ℂ)) w :=
    Complex.ofRealCLM.differentiableAt.comp w
      (((φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero w).clm_apply
        (differentiableAt_const v))
  have hfd_of (v u : ℂ) : fderiv ℝ (fun y ↦ (fderiv ℝ (φ : ℂ → ℝ) y v : ℂ)) z u =
      (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w v) z u : ℂ) := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp z
      ((((φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z).clm_apply
        (differentiableAt_const v)).hasFDerivAt)).fderiv
    change fderiv ℝ (fun y ↦ (fderiv ℝ (φ : ℂ → ℝ) y v : ℂ)) z = _ at h; rw [h]; simp
  have hd2 (u : ℂ) : fderiv ℝ (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z u =
      (2 : ℂ)⁻¹ * ((fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w 1) z u : ℂ) -
        I * fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w I) z u) := by
    have h := (((hd_of 1 z).hasFDerivAt.sub ((hd_of I z).hasFDerivAt.const_mul I)).const_mul
      (2 : ℂ)⁻¹).fderiv
    change fderiv ℝ (fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ (φ : ℂ → ℝ) w 1 : ℂ) -
      I * fderiv ℝ (φ : ℂ → ℝ) w I)) z = _ at h
    rw [show (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) =
        fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ (φ : ℂ → ℝ) w 1 : ℂ) - I * fderiv ℝ (φ : ℂ → ℝ) w I) from
      funext h1, h]; simp [hfd_of]
  rw [TauCeti.wirtingerDeriv_apply, smul_eq_mul, smul_eq_mul, hd2 1,
    show (I • (1 : ℂ)) = I by simp, hd2 I, test_symm_snd_fderiv]
  ring_nf; rw [Complex.I_sq]; ring

/-- The pure second Wirtinger operator `∂_z²` packaged as a `SecondOrderDiffOp Ω ℂ`. -/
def wirtingerSqOp (Ω : Opens ℂ) : SecondOrderDiffOp Ω ℂ where
  a₁₁ := fun _ ↦ (4 : ℂ)⁻¹; a₁₂ := fun _ ↦ -I / 4; a₂₁ := fun _ ↦ -I / 4
  a₂₂ := fun _ ↦ -(4 : ℂ)⁻¹; b₁ := 0; b₂ := 0; c₀ := 0
  ha₁₁ := contDiffOn_const; ha₁₂ := contDiffOn_const; ha₂₁ := contDiffOn_const
  ha₂₂ := contDiffOn_const; hb₁ := contDiffOn_const; hb₂ := contDiffOn_const
  hc₀ := contDiffOn_const

private lemma wirtingerSqOp_formalAdjoint_eq (Ω : Opens ℂ) (φ : 𝓓(Ω, ℝ)) (z : ℂ) :
    (wirtingerSqOp Ω).formalAdjoint φ z =
      TauCeti.wirtingerDeriv (fun w ↦ TauCeti.wirtingerDeriv (fun y ↦ (φ y : ℂ)) w 1) z 1 := by
  have hfd_c (c : ℂ) (v w : ℂ) :
      fderiv ℝ (fun y ↦ (φ y : ℝ) • c) w v = (fderiv ℝ (φ : ℂ → ℝ) w v : ℂ) * c := by
    rw [((φ.contDiff.differentiable (by simp) w).hasFDerivAt.smul_const c).fderiv]
    simp [Complex.real_smul]
  have hfd2_c (c : ℂ) (v u : ℂ) :
      fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • c) w v) z u =
        (fderiv ℝ (fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w v) z u : ℂ) * c := by
    rw [show (fun w ↦ fderiv ℝ (fun y ↦ (φ y : ℝ) • c) w v) =
        fun w ↦ fderiv ℝ (φ : ℂ → ℝ) w v • c from funext fun w ↦ by
          rw [hfd_c c v w, Complex.real_smul]]
    have hdv := ((φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable
      one_ne_zero z).clm_apply (differentiableAt_const v)
    rw [(hdv.hasFDerivAt.smul_const c).fderiv]; simp [Complex.real_smul]
  rw [wirtingerDeriv_wirtingerDeriv_ofReal_eq, SecondOrderDiffOp.formalAdjoint_def]
  simp only [wirtingerSqOp, Pi.zero_apply, smul_zero, add_zero, hfd2_c, test_symm_snd_fderiv]
  simp only [show fderiv ℝ (fun _ : ℂ ↦ (0 : ℂ)) z = 0 from fderiv_const_apply 0, zero_apply,
    sub_zero]; ring

/-- **Lemma 3.3 specialization to `∂_z²` (`ball c R`)**. -/
theorem hasWeakPureSecondWirtingerDerivOn_ball_of_punctured_of_continuousOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {c : ℂ} {R : ℝ} (hR : 0 < R) {u h : ℂ → F} (hu : ContinuousOn u (Metric.ball c R))
    (hh : LocallyIntegrableOn h (Metric.ball c R) volume)
    (hw : HasWeakPureSecondWirtingerDerivOn
      ⟨Metric.ball c R \ {c}, Metric.isOpen_ball.sdiff isClosed_singleton⟩ u h) :
    HasWeakPureSecondWirtingerDerivOn ⟨Metric.ball c R, Metric.isOpen_ball⟩ u h := by
  let Ω : Opens ℂ := ⟨Metric.ball c R, Metric.isOpen_ball⟩
  let Ω₀ : Opens ℂ := ⟨Metric.ball c R \ {c}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hP0 : ((wirtingerSqOp Ω).mono (show Ω₀ ≤ Ω from Set.sdiff_subset)).HasWeakSolutionOn
      u h := by
    refine ⟨hw.1, hw.2.1, fun φ ↦ ?_⟩
    rw [← hw.2.2 φ]; congr 1; ext z
    exact congrArg (· • u z) (wirtingerSqOp_formalAdjoint_eq Ω₀ φ z)
  have hP := (wirtingerSqOp Ω).hasWeakSolutionOn_ball_of_punctured_of_continuousOn hR hu hh hP0
  refine ⟨hP.1, hP.2.1, fun φ ↦ ?_⟩
  simpa only [wirtingerSqOp_formalAdjoint_eq Ω φ] using hP.2.2 φ

/-- **Lemma 3.3 specialization to `∂_z²` (`𝔻`)**. -/
theorem hasWeakPureSecondWirtingerDerivOn_unitBall_of_punctured_of_continuousOn
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {u h : ℂ → F}
    (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1))
    (hh : LocallyIntegrableOn h (Metric.ball (0 : ℂ) 1) volume)
    (hw : HasWeakPureSecondWirtingerDerivOn
      ⟨Metric.ball (0 : ℂ) 1 \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩ u h) :
    HasWeakPureSecondWirtingerDerivOn ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩ u h :=
  hasWeakPureSecondWirtingerDerivOn_ball_of_punctured_of_continuousOn one_pos hu hh hw

end SecondOrderRemovability

/-! ### Sharpness of continuity in Lemma 3.3 via `log |z|` -/

section LogNormSharpness

/-- The radial function `z ↦ log ‖z‖` extended by `c₀ : ℝ` at `0`. -/
def logNormFn (c₀ : ℝ) (z : ℂ) : ℝ :=
  if z = 0 then c₀ else Real.log ‖z‖

theorem logNormFn_def (c₀ : ℝ) (z : ℂ) :
    logNormFn c₀ z = if z = 0 then c₀ else Real.log ‖z‖ := by rfl

@[simp]
theorem logNormFn_apply (c₀ : ℝ) (z : ℂ) :
    logNormFn c₀ z = if z = 0 then c₀ else Real.log ‖z‖ := by rfl

/-- `logNormFn c₀` is locally integrable on the unit disk `𝔻`. -/
theorem locallyIntegrableOn_unitBall_logNormFn (c₀ : ℝ) :
    LocallyIntegrableOn (logNormFn c₀) (Metric.ball (0 : ℂ) 1) volume := by
  have hr_int : IntegrableOn (fun r : ℝ ↦ r * Real.log r) (Ioo 0 1) :=
    (Real.continuous_mul_log.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hlog_int : IntegrableOn (fun z : ℂ ↦ Real.log ‖z‖) (Metric.ball (0 : ℂ) 1) :=
    (integrableOn_ball_radial_iff Real.measurable_log).mpr hr_int
  have h_ae : (fun z : ℂ ↦ Real.log ‖z‖) =ᵐ[volume.restrict (Metric.ball (0 : ℂ) 1)]
      logNormFn c₀ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz _
    simp [logNormFn_apply, show z ≠ 0 from hz]
  exact (hlog_int.congr_fun_ae h_ae).locallyIntegrableOn

/-- Away from `0`, `logNormFn c₀` is harmonic and hence satisfies `Δ (logNormFn c₀) = 0`
distributionally on `𝔻 \ {0}`. -/
theorem hasWeakLaplacianOn_puncturedUnitBall_logNormFn (c₀ : ℝ) :
    HasWeakLaplacianOn
      ⟨Metric.ball (0 : ℂ) 1 \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
      (logNormFn c₀) 0 := by
  let Ω₀ : Opens ℂ := ⟨Metric.ball (0 : ℂ) 1 \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hcd : ContDiffOn ℝ 2 (fun z : ℂ ↦ Real.log ‖z‖) Ω₀ := fun z hz ↦
    (((Real.contDiffAt_log.2 (norm_ne_zero_iff.mpr hz.2)).comp z
      (contDiffAt_norm ℝ hz.2)).of_le le_top).contDiffWithinAt
  have hΔ : Δ (fun z : ℂ ↦ Real.log ‖z‖) =ᵐ[volume.restrict Ω₀] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω₀.isOpen.measurableSet]
    refine Eventually.of_forall fun z hz ↦ ?_
    rw [TauCeti.laplacian_log_norm_of_ne hz.2, Complex.finrank_real_complex]; norm_num
  have hae : (fun z : ℂ ↦ Real.log ‖z‖) =ᵐ[volume.restrict Ω₀] logNormFn c₀ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω₀.isOpen.measurableSet]
    exact Eventually.of_forall fun z hz ↦ by simp [logNormFn_apply, show z ≠ 0 from hz.2]
  exact (hasWeakLaplacianOn_of_contDiffOn hcd).congr_ae hae hΔ

/-- Exact distributional identity `Δ (log ‖·‖) = 2π δ₀` on the unit disk `𝔻`: for every test
function `φ : 𝓓(𝔻, ℝ)`, `∫ z, Δ φ z * logNormFn c₀ z = 2 * Real.pi * φ 0`. -/
theorem integral_laplacian_mul_logNormFn (c₀ : ℝ)
    (φ : 𝓓(⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩, ℝ)) :
    ∫ z, Δ (φ : ℂ → ℝ) z * logNormFn c₀ z = 2 * Real.pi * (φ : ℂ → ℝ) 0 := by
  let Ω : Opens ℂ := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
  let u : ℂ → ℝ := fun z ↦ Real.log ‖z‖
  have hu_cd : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1 \ {0}) := fun z hz ↦
    (((Real.contDiffAt_log.2 (norm_ne_zero_iff.mpr hz.2)).comp z
      (contDiffAt_norm ℝ hz.2)).of_le le_top).contDiffWithinAt
  have hΔu : ∀ z : ℂ, z ≠ 0 → Δ u z = 0 := fun z hz ↦ by
    rw [TauCeti.laplacian_log_norm_of_ne hz, Complex.finrank_real_complex]; norm_num
  let ε : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) / (n + 1 : ℝ)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ div_pos (by norm_num) (by positivity)
  have hε_lt : ∀ n, ε n < 1 := fun n ↦
    (div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt (by norm_num)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa only [zero_div] using
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let A : ℕ → Set ℂ := fun n ↦ {z : ℂ | ε n ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hA_meas (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hLHS_int : Integrable (fun z ↦ Δ (φ : ℂ → ℝ) z * logNormFn c₀ z) volume := by
    simpa only [TestFunction.laplacianCLM_apply, smul_eq_mul] using
      TestFunction.integrable_smul (laplacianCLM ℝ ℂ 𝓓(Ω, ℝ) φ)
        (locallyIntegrableOn_unitBall_logNormFn c₀)
  have hLHS_lim : Tendsto (fun n ↦ ∫ z in A n, Δ (φ : ℂ → ℝ) z * u z) atTop
      (𝓝 (∫ z, Δ (φ : ℂ → ℝ) z * logNormFn c₀ z)) := by
    have h_eq (n : ℕ) : (∫ z in A n, Δ (φ : ℂ → ℝ) z * u z) =
        ∫ z, (A n).indicator (fun z ↦ Δ (φ : ℂ → ℝ) z * logNormFn c₀ z) z := by
      rw [integral_indicator (hA_meas n)]
      refine setIntegral_congr_fun (hA_meas n) fun z hz ↦ ?_
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1, hε_pos n])
      simp [u, logNormFn_apply, hz0]
    simp_rw [h_eq]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖Δ (φ : ℂ → ℝ) z * logNormFn c₀ z‖)
      (fun n ↦ hLHS_int.aestronglyMeasurable.indicator (hA_meas n)) hLHS_int.norm
      (fun n ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ _) ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz
    by_cases hz1 : ‖z‖ < 1
    · have hev : ∀ᶠ n in atTop,
          (A n).indicator (fun w ↦ Δ (φ : ℂ → ℝ) w * logNormFn c₀ w) z =
            Δ (φ : ℂ → ℝ) z * logNormFn c₀ z :=
        (hε_lim.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))).mono fun n hn ↦
          Set.indicator_of_mem (⟨hn.le, hz1.le⟩ : z ∈ A n) _
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    · have hΔ0 : Δ (φ : ℂ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        hz1 (by simpa using φ.tsupport_subset (TauCeti.tsupport_laplacian_subset (φ : ℂ → ℝ) h))
      have hev : ∀ n : ℕ, (A n).indicator (fun w ↦ Δ (φ : ℂ → ℝ) w * logNormFn c₀ w) z = 0 := by
        intro n; by_cases hzA : z ∈ A n
        · rw [Set.indicator_of_mem hzA, hΔ0, zero_mul]
        · exact Set.indicator_of_notMem hzA _
      simp_rw [hev, hΔ0, zero_mul]; exact tendsto_const_nhds
  have h_id (n : ℕ) : (∫ z in A n, Δ (φ : ℂ → ℝ) z * u z) =
      (∫ θ in -Real.pi..Real.pi, (φ : ℂ → ℝ) (circleMap 0 (ε n) θ)) -
        ε n * Real.log (ε n) * ∫ θ in -Real.pi..Real.pi,
          fderiv ℝ (φ : ℂ → ℝ) (circleMap 0 (ε n) θ) (Complex.exp (θ * I)) := by
    have hg := integral_annulus_laplacian_sub_eq_circleIntegral (hε_pos n) (hε_lt n) hu_cd φ
    have hL : (∫ z in A n, Δ (φ : ℂ → ℝ) z • u z - (φ : ℂ → ℝ) z • Δ u z) =
        ∫ z in A n, Δ (φ : ℂ → ℝ) z * u z := by
      refine setIntegral_congr_fun (hA_meas n) fun z hz ↦ ?_
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1, hε_pos n])
      simp [hΔu z hz0]
    have hR_pt (θ : ℝ) : ε n * ((φ : ℂ → ℝ) (circleMap 0 (ε n) θ) *
          fderiv ℝ u (circleMap 0 (ε n) θ) (Complex.exp (θ * I)) -
          fderiv ℝ (φ : ℂ → ℝ) (circleMap 0 (ε n) θ) (Complex.exp (θ * I)) *
            u (circleMap 0 (ε n) θ)) =
        (φ : ℂ → ℝ) (circleMap 0 (ε n) θ) - (ε n * Real.log (ε n)) *
          fderiv ℝ (φ : ℂ → ℝ) (circleMap 0 (ε n) θ) (Complex.exp (θ * I)) := by
      let w := circleMap 0 (ε n) θ; let v := Complex.exp (θ * I)
      have hw0 : w ≠ 0 := by simp [w, circleMap, (hε_pos n).ne', Complex.exp_ne_zero]
      have hwn : ‖w‖ = ε n := by simp [w, abs_of_pos (hε_pos n)]
      have hvn : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hinner : ⟪w, v⟫_ℝ = ε n := by
        rw [show w = ε n • v by simp [w, v, circleMap, Complex.real_smul], real_inner_smul_left,
          real_inner_self_eq_norm_sq, hvn, one_pow, mul_one]
      have hder : fderiv ℝ u w v = (ε n)⁻¹ := by
        have hfd := DFunLike.congr_fun (TauCeti.hasFDerivAt_log_norm_of_ne hw0).fderiv v
        rw [show fderiv ℝ u w v = (‖w‖ ^ 2)⁻¹ * ⟪w, v⟫_ℝ by simpa [u] using hfd, hwn, hinner]
        have hne : ε n ≠ 0 := (hε_pos n).ne'; field_simp [hne]
      rw [hder, show u w = Real.log (ε n) by simp [u, hwn]]
      have hne : ε n ≠ 0 := (hε_pos n).ne'; field_simp [hne]
    have hi1 : IntervalIntegrable (fun θ ↦ (φ : ℂ → ℝ) (circleMap 0 (ε n) θ)) volume
        (-Real.pi) Real.pi :=
      (φ.continuous.comp (continuous_circleMap 0 (ε n))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ ↦ fderiv ℝ (φ : ℂ → ℝ) (circleMap 0 (ε n) θ)
        (Complex.exp (θ * I))) volume (-Real.pi) Real.pi :=
      (((φ.contDiff.continuous_fderiv (by simp)).comp (continuous_circleMap 0 (ε n))).clm_apply
        (Complex.continuous_exp.comp
          (continuous_ofReal.mul continuous_const))).intervalIntegrable _ _
    rw [show {z : ℂ | ε n ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} = A n by simp [A], hL] at hg
    simp only [smul_eq_mul] at hg
    rw [hg, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr
      (fun θ _ ↦ hR_pt θ), intervalIntegral.integral_sub hi1 (hi2.const_mul _),
      intervalIntegral.integral_const_mul]
  obtain ⟨Mφ₀, hMφ₀⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨Mφ₁, hMφ₁⟩ := (φ.contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv ℝ)
  have hRHS1 : Tendsto (fun n ↦ ∫ θ in -Real.pi..Real.pi, (φ : ℂ → ℝ) (circleMap 0 (ε n) θ))
      atTop (𝓝 (2 * Real.pi * (φ : ℂ → ℝ) 0)) := by
    have h_const : (∫ _ in Ioc (-Real.pi) Real.pi, (φ : ℂ → ℝ) 0) =
        2 * Real.pi * (φ : ℂ → ℝ) 0 := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]; ring
    simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    rw [← h_const]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mφ₀)
      (fun n ↦ (φ.continuous.comp (continuous_circleMap 0 (ε n))).aestronglyMeasurable)
      (integrableOn_const (by simp))
      (fun n ↦ ae_of_all _ fun θ ↦ hMφ₀ _) (ae_of_all _ fun θ ↦ ?_)
    exact (φ.continuous.continuousAt (x := 0)).tendsto.comp
      (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [abs_of_pos (hε_pos _)] using hε_lim))
  have hRHS2 : Tendsto (fun n ↦ ε n * Real.log (ε n) * ∫ θ in -Real.pi..Real.pi,
      fderiv ℝ (φ : ℂ → ℝ) (circleMap 0 (ε n) θ) (Complex.exp (θ * I))) atTop (𝓝 0) := by
    have hlog0 : Tendsto (fun n ↦ ε n * Real.log (ε n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.comp hε_lim
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa using hlog0.abs.mul_const (Mφ₁ * (Real.pi + Real.pi)))
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_mul]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
      (C := Mφ₁) (f := fun θ ↦ fderiv ℝ (φ : ℂ → ℝ) (circleMap 0 (ε n) θ) (Complex.exp (θ * I)))
      fun θ _ ↦ ((fderiv ℝ (φ : ℂ → ℝ) _).le_opNorm _).trans
        (by rw [Complex.norm_exp_ofReal_mul_I, mul_one]; exact hMφ₁ _)
    have h1' : |∫ θ in -Real.pi..Real.pi,
        fderiv ℝ (φ : ℂ → ℝ) (circleMap 0 (ε n) θ) (Complex.exp (θ * I))| ≤
        Mφ₁ * (Real.pi + Real.pi) := by
      simpa [sub_neg_eq_add, abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi + Real.pi)]
        using h1
    exact mul_le_mul_of_nonneg_left h1' (by positivity)
  have hRHS_lim : Tendsto (fun n ↦ ∫ z in A n, Δ (φ : ℂ → ℝ) z * u z) atTop
      (𝓝 (2 * Real.pi * (φ : ℂ → ℝ) 0)) := by
    simp_rw [h_id]; simpa only [sub_zero] using hRHS1.sub hRHS2
  exact tendsto_nhds_unique hLHS_lim hRHS_lim

/-- **Sharpness of continuity in Lemma 3.3**: `logNormFn c₀` is locally integrable on `𝔻` and
satisfies `Δ (logNormFn c₀) = 0` on `𝔻 \ {0}`, yet fails to be weakly harmonic on `𝔻`. -/
theorem not_hasWeakLaplacianOn_unitBall_logNormFn (c₀ : ℝ) :
    ¬ HasWeakLaplacianOn ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩ (logNormFn c₀) 0 := by
  intro hw
  let β : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓓(⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩, ℝ) :=
    ⟨β, β.contDiff, β.hasCompactSupport,
      by rw [β.tsupport_eq]; exact closedBall_subset_ball (by norm_num)⟩
  have h1 := integral_laplacian_mul_logNormFn c₀ φ
  have h2 := hw.integral_laplacian_smul_eq φ
  simp only [Pi.zero_apply, smul_zero, integral_zero] at h2
  simp only [smul_eq_mul] at h2
  have hφ0 : (φ : ℂ → ℝ) 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  rw [h2, hφ0, mul_one] at h1
  linarith [Real.pi_pos]

end LogNormSharpness

end Papers.arxiv_2609_02601
