module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "The differentiation and
   integration operator on weighted spaces of analytic functions in the weight sequence
   setting", arXiv:2610.11902, https://arxiv.org/abs/2610.11902. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedAnalytic.DiskSpace
public import PaperLib.Analysis.Complex.WeightedAnalytic.WeightSeq
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_11902.AssocFunTheory
public import Papers.arxiv_2610_11902.DiskBridges
public import Papers.arxiv_2610_11902.WeightSeqBasics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Disk Differentiation and Integration Operators for `arXiv:2610.11902` (Section 3.3)

Formalizes Section 3.3 of Gerhard Schindl, *The differentiation and
integration operator on weighted spaces of analytic functions in the weight sequence setting*
(`arXiv:2610.11902`): radial primitive `diskPrimitive`, general continuity and non-continuity
criteria for `D` and `J` on log-convex disk weights, `\eqref{Thm30Cor31condcons}`, and
`\label{Thm30&31lemma}` (`\eqref{Thm274}`, `\eqref{Thm304}`,
`\eqref{thm27v}`, `\eqref{thm30v}`).

## Source correspondence

* `\eqref{crucialdiskcondition}`, `\eqref{Thm30Cor31condcons}`:
  `tendsto_neg_one_sub_mul_derivWithin_seqDiskWeight_div`.
* `\label{Thm30&31}`: `isContinuousDiskInt_seqDiskWeight`, `not_isContinuousDiskDiff_seqDiskWeight`,
  `not_isContinuousSurjectiveDiskDiff_seqDiskWeight`, `seqDiskWeight_diff_int_theorem`.
* `\label{Thm30&31lemma}` (`\eqref{Thm274}`, `\eqref{Thm304}`, `\eqref{thm27v}`, `\eqref{thm30v}`):
  `tendsto_seqDiskWeight_dyadic_ratio`, `tendsto_seqDiskWeight_pow_div`, and their consequences.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_11902

open Complex.WeightedAnalytic Filter MeasureTheory Metric Set Topology

private lemma norm_mem_Ico {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖z‖ ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩

private lemma real_mul_mem_ball {t : ℝ} {z : ℂ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)

private lemma continuousOn_radial_ball {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ContinuousOn (fun t : ℝ ↦ z * g ((t : ℂ) * z)) (Set.Icc (0 : ℝ) 1) :=
  continuousOn_const.mul (hg.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
    fun _ ht ↦ real_mul_mem_ball ht hz)

private lemma intervalIntegrable_inv_diskWeight {w : ℝ → ℝ} (hw : IsDiskWeight w)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (fun s : ℝ ↦ (w s)⁻¹) volume a b := by
  have hsub : Set.Icc a b ⊆ Set.Ico (0 : ℝ) 1 := fun _ hs ↦ ⟨ha.trans hs.1, hs.2.trans_lt hb⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact ((hw.continuousOn.mono hsub).inv₀ fun _ hs ↦ (hw.pos (hsub hs)).ne').integrableOn_Icc

/-! ### Section 1: General Disk Differentiation and Integration Operators -/

/-- The radial primitive `J(f)(z) = ∫ t in 0..1, z * f (t * z)` on the open unit disc. -/
def diskPrimitive (f : ℂ → ℂ) (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, z * f ((t : ℂ) * z)

theorem diskPrimitive_def (f : ℂ → ℂ) (z : ℂ) :
    diskPrimitive f z = ∫ t in (0 : ℝ)..1, z * f ((t : ℂ) * z) := rfl

@[simp, grind =]
theorem diskPrimitive_zero (f : ℂ → ℂ) : diskPrimitive f 0 = 0 := by simp [diskPrimitive_def]

private lemma hasDerivAt_comp_ofReal_mul {f : ℂ → ℂ} {z : ℂ} {t : ℝ}
    (hf : HasDerivAt f (deriv f ((t : ℂ) * z)) ((t : ℂ) * z)) :
    HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
  have hcomp := ((hf.hasFDerivAt.restrictScalars ℝ).comp t hlin.hasFDerivAt).hasDerivAt
  have hval : ((ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv f ((t : ℂ) * z)))).comp
      (ContinuousLinearMap.toSpanSingleton ℝ z)) 1 = z * deriv f ((t : ℂ) * z) := by simp
  rwa [hval] at hcomp

/-- Radial fundamental theorem of calculus: `diskPrimitive (deriv f) z = f z - f 0`. -/
theorem diskPrimitive_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : diskPrimitive (deriv f) z = f z - f 0 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z)) (z * deriv f ((t : ℂ) * z)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_comp_ofReal_mul
      (hf.differentiableAt (isOpen_ball.mem_nhds (real_mul_mem_ball ht hz))).hasDerivAt
  have hcont := continuousOn_radial_ball (DifferentiableOn.deriv hf isOpen_ball).continuousOn hz
  rw [← uIcc_of_le zero_le_one] at hcont
  simpa [diskPrimitive_def] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- Complex differentiability of `diskPrimitive f` with derivative `f z` on `Metric.ball 0 1`. -/
theorem hasDerivAt_diskPrimitive {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : HasDerivAt (diskPrimitive f) (f z) z := by
  let R : ℝ := (1 + ‖z‖) / 2
  have hR_lt : R < 1 := by dsimp only [R]; linarith [mem_ball_zero_iff.mp hz]
  have hdf := DifferentiableOn.deriv hf isOpen_ball
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R
  have hK_sub : K ⊆ Metric.ball (0 : ℂ) 1 := closedBall_subset_ball hR_lt
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hf.continuousOn.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (hdf.continuousOn.mono hK_sub)
  let F : ℂ → ℝ → ℂ := fun w t ↦ w * f ((t : ℂ) * w)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ f ((t : ℂ) * w) + (t : ℂ) * w * deriv f ((t : ℂ) * w)
  have htw_mem : ∀ {w : ℂ} {t : ℝ}, w ∈ Metric.ball (0 : ℂ) R → t ∈ Set.Icc (0 : ℝ) 1 →
      (t : ℂ) * w ∈ K := fun {w t} hw ht ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul ht.2 (mem_ball_zero_iff.mp hw).le (norm_nonneg w) zero_le_one).trans_eq
      (one_mul R)
  have huIoc : Set.uIoc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hF'_cont : ContinuousOn (F' z) (Set.Icc (0 : ℝ) 1) := by
    have hmap : Set.MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Set.Icc (0 : ℝ) 1)
        (Metric.ball (0 : ℂ) 1) := fun _ ht ↦ real_mul_mem_ball ht hz
    exact (hf.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      hmap).add ((Complex.continuous_ofReal.mul continuous_const).continuousOn.mul
        (hdf.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap))
  have hF_meas : ∀ᶠ w in 𝓝 z,
      AEStronglyMeasurable (F w) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact ((continuousOn_radial_ball hf.continuousOn hw).mono huIoc).aestronglyMeasurable
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (F z) volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (continuousOn_radial_ball hf.continuousOn hz).integrableOn_Icc
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    (hF'_cont.mono huIoc).aestronglyMeasurable measurableSet_uIoc
  have hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ w ∈ Metric.ball (0 : ℂ) R,
      ‖F' w t‖ ≤ max M₁ 0 + max M₂ 0 := Eventually.of_forall fun t ht w hw ↦ by
    have htwK := htw_mem hw (huIoc ht)
    have h2 : ‖(t : ℂ) * w‖ * ‖deriv f ((t : ℂ) * w)‖ ≤ 1 * max M₂ 0 :=
      mul_le_mul ((mem_closedBall_zero_iff.mp htwK).trans hR_lt.le)
        ((hM₂ _ htwK).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
    exact ((norm_add_le _ _).trans_eq (by rw [norm_mul])).trans <|
      (add_le_add ((hM₁ _ htwK).trans (le_max_left _ _)) h2).trans_eq (by rw [one_mul])
  have hdiff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ w ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt (fun u : ℂ ↦ F u t) (F' w t) w := Eventually.of_forall fun t ht w hw ↦ by
    have hftw := (hf.differentiableAt (isOpen_ball.mem_nhds
      (hK_sub (htw_mem hw (huIoc ht))))).hasDerivAt
    convert (show HasDerivAt (fun u : ℂ ↦ u * f ((t : ℂ) * u))
      (1 * f ((t : ℂ) * w) + w * (deriv f ((t : ℂ) * w) * (t : ℂ))) w from
      (hasDerivAt_id' w).mul (hftw.comp w
        (by simpa using (hasDerivAt_id w).const_mul (t : ℂ)))) using 1
    dsimp only [F']; ring
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_ball.mem_nhds <| mem_ball_zero_iff.mpr <| by
      dsimp only [R]; linarith [mem_ball_zero_iff.mp hz])
    hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff).2
  have hval : ∫ t in (0 : ℝ)..1, F' z t = f z := by
    have hD : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s : ℂ) * f ((s : ℂ) * z)) (F' z t) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hc := (Complex.ofRealCLM.hasDerivAt (x := t)).mul (hasDerivAt_comp_ofReal_mul
        (hf.differentiableAt (isOpen_ball.mem_nhds (real_mul_mem_ball ht hz))).hasDerivAt)
      convert (show HasDerivAt (fun s : ℝ ↦ (s : ℂ) * f ((s : ℂ) * z))
        (1 * f ((t : ℂ) * z) + (t : ℂ) * (z * deriv f ((t : ℂ) * z))) t from hc) using 1
      dsimp only [F']; ring
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hF'_cont.integrableOn_Icc)
  rwa [hval] at hleib

/-- Holomorphicity of `diskPrimitive f` on `Metric.ball 0 1`. -/
theorem differentiableOn_diskPrimitive {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (diskPrimitive f) (Metric.ball (0 : ℂ) 1) :=
  fun _ hz ↦ (hasDerivAt_diskPrimitive hf hz).differentiableAt.differentiableWithinAt

/-- Derivative identity `deriv (diskPrimitive f) z = f z` on `Metric.ball 0 1`. -/
theorem deriv_diskPrimitive {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv (diskPrimitive f) z = f z :=
  (hasDerivAt_diskPrimitive hf hz).deriv

/-- Radial integral bound for `diskPrimitive` on `WeightedDiskInfty w hw`. -/
theorem norm_diskPrimitive_le {w : ℝ → ℝ} {hw : IsDiskWeight w}
    (f : WeightedDiskInfty w hw) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖diskPrimitive f z‖ ≤ ‖f‖ * ∫ ρ in (0 : ℝ)..‖z‖, (w ρ)⁻¹ := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hmaps : Set.MapsTo (fun t : ℝ ↦ t * ‖z‖) (Set.Icc (0 : ℝ) 1) (Set.Ico (0 : ℝ) 1) :=
      fun _ ht ↦ ⟨mul_nonneg ht.1 hr_pos.le,
        (mul_le_of_le_one_left hr_pos.le ht.2).trans_lt (mem_ball_zero_iff.mp hz)⟩
    have hmono : ∫ t in (0 : ℝ)..1, ‖z * f ((t : ℂ) * z)‖ ≤
        ∫ t in (0 : ℝ)..1, ‖f‖ * (‖z‖ * (w (t * ‖z‖))⁻¹) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          (continuousOn_radial_ball f.continuousOn hz).norm.integrableOn_Icc)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
          (continuousOn_const.mul <| continuousOn_const.mul <|
            (hw.continuousOn.comp (continuous_id.mul continuous_const).continuousOn hmaps).inv₀
              fun t ht ↦ (hw.pos (hmaps ht)).ne').integrableOn_Icc)
        fun t ht ↦ by
          have hbd := f.norm_apply_le (real_mul_mem_ball ht hz)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at hbd; rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left hbd hr_pos.le).trans_eq (by ring)
    have hcomp := intervalIntegral.integral_comp_mul_right (f := fun ρ ↦ (w ρ)⁻¹)
      (a := (0 : ℝ)) (b := 1) hr_pos.ne'
    simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
    calc ‖diskPrimitive f z‖ ≤ ∫ t in (0 : ℝ)..1, ‖z * f ((t : ℂ) * z)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, ‖f‖ * (‖z‖ * (w (t * ‖z‖))⁻¹) := hmono
      _ = ‖f‖ * ∫ ρ in (0 : ℝ)..‖z‖, (w ρ)⁻¹ := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hcomp, ← mul_assoc (‖z‖), mul_inv_cancel₀ hr_pos.ne', one_mul]

/-- Continuity predicate for `D : WeightedDiskInfty v hv →L[ℂ] WeightedDiskInfty w hw`. -/
def IsContinuousDiskDiff (v w : ℝ → ℝ) (hv : IsDiskWeight v) (hw : IsDiskWeight w) : Prop :=
  ∃ D : WeightedDiskInfty v hv →L[ℂ] WeightedDiskInfty w hw,
    ∀ (f : WeightedDiskInfty v hv) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 → D f z = deriv f z

theorem isContinuousDiskDiff_iff (v w : ℝ → ℝ) (hv : IsDiskWeight v) (hw : IsDiskWeight w) :
    IsContinuousDiskDiff v w hv hw ↔ ∃ D : WeightedDiskInfty v hv →L[ℂ] WeightedDiskInfty w hw,
      ∀ (f : WeightedDiskInfty v hv) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 → D f z = deriv f z :=
  Iff.rfl

/-- Continuity and surjectivity predicate for
`D : WeightedDiskInfty v hv →L[ℂ] WeightedDiskInfty w hw`. -/
def IsContinuousSurjectiveDiskDiff (v w : ℝ → ℝ) (hv : IsDiskWeight v)
    (hw : IsDiskWeight w) : Prop :=
  ∃ D : WeightedDiskInfty v hv →L[ℂ] WeightedDiskInfty w hw,
    (∀ (f : WeightedDiskInfty v hv) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 → D f z = deriv f z) ∧
      Function.Surjective D

theorem isContinuousSurjectiveDiskDiff_iff (v w : ℝ → ℝ) (hv : IsDiskWeight v)
    (hw : IsDiskWeight w) : IsContinuousSurjectiveDiskDiff v w hv hw ↔
      ∃ D : WeightedDiskInfty v hv →L[ℂ] WeightedDiskInfty w hw,
        (∀ (f : WeightedDiskInfty v hv) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 → D f z = deriv f z) ∧
          Function.Surjective D := Iff.rfl

/-- Continuity predicate for `J : WeightedDiskInfty w hw →L[ℂ] WeightedDiskInfty v hv`. -/
def IsContinuousDiskInt (w v : ℝ → ℝ) (hw : IsDiskWeight w) (hv : IsDiskWeight v) : Prop :=
  ∃ J : WeightedDiskInfty w hw →L[ℂ] WeightedDiskInfty v hv,
    ∀ (f : WeightedDiskInfty w hw) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 → J f z = diskPrimitive f z

theorem isContinuousDiskInt_iff (w v : ℝ → ℝ) (hw : IsDiskWeight w) (hv : IsDiskWeight v) :
    IsContinuousDiskInt w v hw hv ↔ ∃ J : WeightedDiskInfty w hw →L[ℂ] WeightedDiskInfty v hv,
      ∀ (f : WeightedDiskInfty w hw) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
        J f z = diskPrimitive f z := Iff.rfl

/-- Whenever both `D : H^∞_v →L H^∞_w` and `J : H^∞_w →L H^∞_v` are continuous, `D` is
surjective (with `J` as a continuous right inverse). -/
theorem isContinuousSurjectiveDiskDiff_of_diff_and_int {v w : ℝ → ℝ}
    {hv : IsDiskWeight v} {hw : IsDiskWeight w}
    (hD : IsContinuousDiskDiff v w hv hw) (hJ : IsContinuousDiskInt w v hw hv) :
    IsContinuousSurjectiveDiskDiff v w hv hw := by
  rcases hD with ⟨D, hD⟩; rcases hJ with ⟨J, hJ⟩
  refine ⟨D, hD, fun g ↦ ⟨J g, WeightedDiskInfty.ext fun z hz ↦ ?_⟩⟩
  have hev : (J g : ℂ → ℂ) =ᶠ[𝓝 z] diskPrimitive g :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds hz) fun ζ hζ ↦ hJ g ζ hζ
  rw [hD (J g) z hz, hev.deriv_eq, deriv_diskPrimitive g.differentiableOn hz]

private lemma diskInt_tail_bound {v : ℝ → ℝ} (hv : IsLogConvexDiskWeight v)
    {c r₀ r₁ r : ℝ} (hc : 0 < c) (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1) (hr₁_gt : r₀ < r₁)
    (hr : r ∈ Set.Ico r₁ 1)
    (hbound : ∀ t ∈ Set.Ioo r₀ 1, c ≤ -((1 - t) * derivWithin v (Set.Ioi t) t) / v t) :
    ∫ s in r₁..r, (diskShiftWeight v s)⁻¹ ≤ c⁻¹ * (v r)⁻¹ := by
  let w : ℝ → ℝ := diskShiftWeight v; have hw : IsDiskWeight w := hv.isDiskWeight.shift
  have hr₁_pos : 0 < r₁ := hr₀.1.trans hr₁_gt
  have hsub : Set.Icc r₁ r ⊆ Set.Ico (0 : ℝ) 1 :=
    fun _ hs ↦ ⟨hr₁_pos.le.trans hs.1, hs.2.trans_lt hr.2⟩
  let F : ℝ → ℝ := fun ρ ↦ ∫ s in r₁..ρ, (w s)⁻¹
  let B : ℝ → ℝ := fun ρ ↦ c⁻¹ * ((v ρ)⁻¹ - (v r₁)⁻¹)
  have hF_cont : ContinuousOn F (Set.Icc r₁ r) := by
    have hint := intervalIntegrable_inv_diskWeight hw hr₁_pos.le hr.1 hr.2
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1, ← uIcc_of_le hr.1] at hint
    simpa [F, uIcc_of_le hr.1] using intervalIntegral.continuousOn_primitive_interval hint
  have hF_deriv : ∀ x ∈ Set.Ico r₁ r, HasDerivWithinAt F (w x)⁻¹ (Set.Ici x) x := fun x hx ↦ by
    have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₁_pos.trans_le hx.1, hx.2.trans hr.2⟩
    exact (intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_inv_diskWeight hw hr₁_pos.le hx.1 (hx.2.trans hr.2))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo ((hw.continuousOn.mono
        Ioo_subset_Ico_self).inv₀ fun y hy ↦ (hw.pos (Ioo_subset_Ico_self hy)).ne') x hx_ioo)
      ((hw.continuousOn.continuousAt (Ico_mem_nhds hx_ioo.1 hx_ioo.2)).inv₀
        (hw.pos (Ioo_subset_Ico_self hx_ioo)).ne')).hasDerivWithinAt
  have hB_cont : ContinuousOn B (Set.Icc r₁ r) := continuousOn_const.mul
    (((hv.isDiskWeight.continuousOn.mono hsub).inv₀
      fun _ hs ↦ (hv.isDiskWeight.pos (hsub hs)).ne').sub continuousOn_const)
  have hB_deriv : ∀ x ∈ Set.Ico r₁ r,
      HasDerivWithinAt B (c⁻¹ * (-(derivWithin v (Set.Ioi x) x) / (v x) ^ 2)) (Set.Ici x) x :=
    fun x hx ↦ by
      have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr₁_pos.trans_le hx.1, hx.2.trans hr.2⟩
      obtain ⟨_, _, hv_d, hv_eq⟩ := diskWeight_rightDeriv_spec hv hx_ioo
      rw [← hv_eq] at hv_d
      exact ((hv_d.Ici_of_Ioi.inv (hv.isDiskWeight.pos (Ioo_subset_Ico_self hx_ioo)).ne').sub_const
        (v r₁)⁻¹).const_mul c⁻¹
  have hle_deriv : ∀ x ∈ Set.Ico r₁ r,
      (w x)⁻¹ ≤ c⁻¹ * (-(derivWithin v (Set.Ioi x) x) / (v x) ^ 2) := fun x hx ↦ by
    have hx_ioo : x ∈ Set.Ioo r₀ 1 := ⟨hr₁_gt.trans_le hx.1, hx.2.trans hr.2⟩
    have hvx : 0 < v x := hv.isDiskWeight.pos ⟨hr₀.1.le.trans hx_ioo.1.le, hx_ioo.2⟩
    have hstep : c * v x ≤ -(1 - x) * derivWithin v (Set.Ioi x) x := by
      have h1 := (le_div_iff₀ hvx).mp (hbound x hx_ioo); linarith
    rw [show w x = (1 - x) * v x from diskShiftWeight_apply v x, inv_eq_one_div,
      show c⁻¹ * (-(derivWithin v (Set.Ioi x) x) / (v x) ^ 2) =
        -(derivWithin v (Set.Ioi x) x) / (c * (v x) ^ 2) by ring,
      div_le_div_iff₀ (mul_pos (sub_pos.mpr hx_ioo.2) hvx) (by positivity)]
    nlinarith
  have hfence := image_le_of_deriv_right_le_deriv_boundary hF_cont hF_deriv
    (by simp [F, B]) hB_cont hB_deriv hle_deriv (right_mem_Icc.mpr hr.1)
  exact hfence.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (inv_nonneg.mpr (hv.isDiskWeight.nonneg ⟨hr₁_pos.le, hr.1.trans_lt hr.2⟩)))
    (inv_nonneg.mpr hc.le))

/-- Sufficient right-derivative condition for continuity of the integration operator
`J : H^∞_w(𝔻) →L[ℂ] H^∞_v(𝔻)` with `w(t) = (1 - t) * v(t)` for a log-convex disk weight `v`. -/
theorem isContinuousDiskInt_of_logConvex {v : ℝ → ℝ} (hv : IsLogConvexDiskWeight v)
    (h : ∃ c > (0 : ℝ), ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo r₀ 1,
      c ≤ -((1 - t) * derivWithin v (Set.Ioi t) t) / v t) :
    IsContinuousDiskInt (diskShiftWeight v) v hv.isDiskWeight.shift hv.isDiskWeight := by
  rcases h with ⟨c, hc, r₀, hr₀, hbound⟩
  let w : ℝ → ℝ := diskShiftWeight v; have hw : IsDiskWeight w := hv.isDiskWeight.shift
  let r₁ : ℝ := (r₀ + 1) / 2
  have ⟨hr₁_gt, hr₁_lt⟩ : r₀ < r₁ ∧ r₁ < 1 := by
    dsimp only [r₁]; constructor <;> linarith [hr₀.2]
  have hr₁_pos : 0 < r₁ := hr₀.1.trans hr₁_gt
  let K₀ : ℝ := ∫ s in (0 : ℝ)..r₁, (w s)⁻¹
  have hK₀_nn : 0 ≤ K₀ := intervalIntegral.integral_nonneg hr₁_pos.le fun _ hs ↦
    inv_nonneg.mpr (hw.nonneg ⟨hs.1, hs.2.trans_lt hr₁_lt⟩)
  let M : ℝ := v 0 * K₀ + c⁻¹
  have hunif : ∀ r ∈ Set.Ico (0 : ℝ) 1, v r * ∫ s in (0 : ℝ)..r, (w s)⁻¹ ≤ M := fun r hr ↦ by
    by_cases hrr₁ : r ≤ r₁
    · have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_inv_diskWeight hw le_rfl hr.1 hr.2)
        (intervalIntegrable_inv_diskWeight hw hr.1 hrr₁ hr₁_lt)
      have hmid_nn : 0 ≤ ∫ s in r..r₁, (w s)⁻¹ := intervalIntegral.integral_nonneg hrr₁
        fun _ hs ↦ inv_nonneg.mpr (hw.nonneg ⟨hr.1.trans hs.1, hs.2.trans_lt hr₁_lt⟩)
      exact (mul_le_mul (hv.isDiskWeight.le_zero hr) (by linarith)
        (intervalIntegral.integral_nonneg hr.1 fun _ hs ↦
          inv_nonneg.mpr (hw.nonneg ⟨hs.1, hs.2.trans_lt hr.2⟩))
        (hv.isDiskWeight.nonneg (left_mem_Ico.mpr zero_lt_one))).trans
        (le_add_of_nonneg_right (inv_nonneg.mpr hc.le))
    · have hr₁_le : r₁ ≤ r := le_of_not_ge hrr₁
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_inv_diskWeight hw le_rfl hr₁_pos.le hr₁_lt)
        (intervalIntegrable_inv_diskWeight hw hr₁_pos.le hr₁_le hr.2)
      have hvr_pos : 0 < v r := hv.isDiskWeight.pos hr
      have ht := diskInt_tail_bound hv hc hr₀ hr₁_gt ⟨hr₁_le, hr.2⟩ hbound
      calc v r * ∫ s in (0 : ℝ)..r, (w s)⁻¹ = v r * (K₀ + ∫ s in r₁..r, (w s)⁻¹) := by rw [← hadd]
        _ ≤ v r * (K₀ + c⁻¹ * (v r)⁻¹) :=
            mul_le_mul_of_nonneg_left (add_le_add_right ht K₀) hvr_pos.le
        _ = v r * K₀ + c⁻¹ := by
            rw [mul_add, mul_left_comm (v r) c⁻¹, mul_inv_cancel₀ hvr_pos.ne', mul_one]
        _ ≤ M := add_le_add_left
            (mul_le_mul_of_nonneg_right (hv.isDiskWeight.le_zero hr) hK₀_nn) c⁻¹
  have hmk_bdd : ∀ f : WeightedDiskInfty w hw,
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖diskPrimitive f z‖ * v ‖z‖ ≤ M * ‖f‖ := fun f z hz ↦
    ((mul_le_mul_of_nonneg_right (norm_diskPrimitive_le f hz)
      (hv.isDiskWeight.nonneg (norm_mem_Ico hz))).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (hunif ‖z‖ (norm_mem_Ico hz)) (norm_nonneg f))
  let mk : WeightedDiskInfty w hw → WeightedDiskInfty v hv.isDiskWeight := fun f ↦
    WeightedDiskInfty.mkOfDifferentiableOn (diskPrimitive f)
      (differentiableOn_diskPrimitive f.differentiableOn)
      ⟨M * ‖f‖, by rintro _ ⟨z, rfl⟩; exact hmk_bdd f z.1 z.2⟩
  have hmk_apply : ∀ (f : WeightedDiskInfty w hw) {z : ℂ},
      z ∈ Metric.ball (0 : ℂ) 1 → mk f z = diskPrimitive f z := fun f _ hz ↦
    WeightedDiskInfty.mkOfDifferentiableOn_apply_of_mem _ _ hz
  let L : WeightedDiskInfty w hw →ₗ[ℂ] WeightedDiskInfty v hv.isDiskWeight :=
    { toFun := mk
      map_add' := fun f g ↦ WeightedDiskInfty.ext fun z hz ↦ by
        have hint : ∀ h : WeightedDiskInfty w hw,
            IntervalIntegrable (fun t : ℝ ↦ z * h ((t : ℂ) * z)) volume (0 : ℝ) 1 := fun h ↦
          (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
            (continuousOn_radial_ball h.continuousOn hz).integrableOn_Icc
        simp only [WeightedDiskInfty.add_apply, hmk_apply _ hz, diskPrimitive_def, mul_add]
        exact intervalIntegral.integral_add (hint f) (hint g)
      map_smul' := fun a f ↦ WeightedDiskInfty.ext fun z hz ↦ by
        simp only [RingHom.id_apply, WeightedDiskInfty.smul_apply, hmk_apply _ hz,
          diskPrimitive_def, mul_left_comm z a, intervalIntegral.integral_const_mul] }
  refine ⟨L.mkContinuous M fun f ↦ WeightedDiskInfty.norm_le_of_forall_mul_le _ fun z hz ↦ ?_,
    fun f z hz ↦ hmk_apply f hz⟩
  change ‖mk f z‖ * v ‖z‖ ≤ M * ‖f‖; rw [hmk_apply f hz]; exact hmk_bdd f z hz

/-- If `-((1 - t) * derivWithin v (Ioi t) t) / v t → +∞` as `t → 1⁻`, then the integration
operator `J : H^∞_w(𝔻) →L[ℂ] H^∞_v(𝔻)` is continuous for any log-convex disk weight `v`. -/
theorem isContinuousDiskInt_of_logConvex_tendsto {v : ℝ → ℝ} (hv : IsLogConvexDiskWeight v)
    (h : Tendsto (fun t : ℝ ↦ -((1 - t) * derivWithin v (Set.Ioi t) t) / v t)
      (𝓝[<] 1) atTop) :
    IsContinuousDiskInt (diskShiftWeight v) v hv.isDiskWeight.shift hv.isDiskWeight := by
  refine isContinuousDiskInt_of_logConvex hv ?_
  obtain ⟨U, hUopen, h1U, hUs⟩ := mem_nhdsWithin.mp ((tendsto_atTop.mp h) 1)
  obtain ⟨δ, _, hball⟩ := Metric.isOpen_iff.mp hUopen 1 h1U
  refine ⟨1, zero_lt_one, max (1 / 2) (1 - δ / 2),
    ⟨by positivity, max_lt (by norm_num) (by linarith)⟩, fun t ht ↦ hUs ⟨hball ?_, ht.2⟩⟩
  have : 1 - δ / 2 < t := (le_max_right _ _).trans_lt ht.1
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2]

/-- Necessary growth condition for continuity of the differentiation operator
`D : H^∞_v(𝔻) →L[ℂ] H^∞_w(𝔻)` with `w(t) = (1 - t) * v(t)` for a log-convex disk weight `v`. -/
theorem exists_bound_of_isContinuousDiskDiff {v : ℝ → ℝ} (hv : IsLogConvexDiskWeight v)
    (hD : IsContinuousDiskDiff v (diskShiftWeight v) hv.isDiskWeight hv.isDiskWeight.shift) :
    ∃ C > (0 : ℝ), ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo r₀ 1,
      -((1 - t) * derivWithin v (Set.Ioi t) t) / v t ≤ C := by
  rcases hD with ⟨D, hD⟩
  let C : ℝ := max (2 * ‖D‖) 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), 1 / 2,
    ⟨by norm_num, by norm_num⟩, fun r hr ↦ ?_⟩
  have hr_ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  let ψ : ℝ → ℝ := fun t ↦ -Real.log (v (Real.exp t))
  let s : ℝ := derivWithin ψ (Set.Ioi (Real.log r)) (Real.log r)
  obtain ⟨hs_nn, _, _, hv_eq⟩ := diskWeight_rightDeriv_spec hv hr_ioo
  change 0 ≤ s at hs_nn; change derivWithin v (Set.Ioi r) r = -(v r * s / r) at hv_eq
  have hvr_pos : 0 < v r := hv.isDiskWeight.pos ⟨hr_ioo.1.le, hr.2⟩
  rw [show -((1 - r) * derivWithin v (Set.Ioi r) r) / v r = (1 - r) * s / r by
    rw [hv_eq]; field_simp [hvr_pos.ne', hr_ioo.1.ne']]
  rcases hs_nn.eq_or_lt with hs0 | _
  · rw [← hs0, mul_zero, zero_div]; exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le
  · let n : ℕ := ⌈s⌉₊
    have hs_le : s ≤ (n : ℝ) := Nat.le_ceil s
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hs_le; linarith
    let f : WeightedDiskInfty v hv.isDiskWeight := diskMonomial hv.isDiskWeight n
    have hrB : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [mem_ball_zero_iff, Real.norm_of_nonneg hr_ioo.1.le] using hr.2
    have hderiv_f : deriv f (r : ℂ) = (n : ℂ) * (r : ℂ) ^ (n - 1) := by
      have hev : (f : ℂ → ℂ) =ᶠ[𝓝 (r : ℂ)] fun z : ℂ ↦ z ^ n :=
        Filter.Eventually.mono (isOpen_ball.mem_nhds hrB) fun z hz ↦
          diskMonomial_apply_of_mem hv.isDiskWeight n hz
      rw [hev.deriv_eq, (hasDerivAt_pow n (r : ℂ)).deriv]
    have hstep := (D f).norm_apply_mul_le hrB
    rw [hD f (r : ℂ) hrB, hderiv_f, Complex.norm_real, Real.norm_of_nonneg hr_ioo.1.le,
      diskShiftWeight_apply, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr_ioo.1.le] at hstep
    have hineq : (n : ℝ) * r ^ (n - 1) * ((1 - r) * v r) ≤ 2 * ‖D‖ * r ^ n * v r :=
      hstep.trans <| (D.le_opNorm f).trans <| (mul_le_mul_of_nonneg_left
        (norm_diskMonomial_le hv ⟨hr.1.le, hr.2⟩) (norm_nonneg D)).trans_eq (by ring)
    rw [show r ^ n = r * r ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn_pos]] at hineq
    have hn_bound : (n : ℝ) * (1 - r) ≤ 2 * ‖D‖ * r :=
      le_of_mul_le_mul_right (by linarith) (mul_pos (pow_pos hr_ioo.1 _) hvr_pos)
    have h1 : (1 - r) * s ≤ (1 - r) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hs_le (sub_nonneg.mpr hr.2.le)
    exact ((div_le_iff₀ hr_ioo.1).mpr (by linarith)).trans (le_max_left _ _)

/-- If `-((1 - t) * derivWithin v (Ioi t) t) / v t → +∞` as `t → 1⁻`, then the differentiation
operator `D : H^∞_v(𝔻) → H^∞_w(𝔻)` fails to be continuous. -/
theorem not_isContinuousDiskDiff_of_tendsto_atTop {v : ℝ → ℝ} (hv : IsLogConvexDiskWeight v)
    (h : Tendsto (fun t : ℝ ↦ -((1 - t) * derivWithin v (Set.Ioi t) t) / v t)
      (𝓝[<] 1) atTop) :
    ¬ IsContinuousDiskDiff v (diskShiftWeight v) hv.isDiskWeight hv.isDiskWeight.shift := by
  intro hD; obtain ⟨C, _, r₀, hr₀, hle⟩ := exists_bound_of_isContinuousDiskDiff hv hD
  obtain ⟨t, ht_ioo, ht_ge⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT hr₀.2) ((tendsto_atTop.mp h) (C + 1))).exists
  linarith [hle t ht_ioo]

/-- If `-((1 - t) * derivWithin v (Ioi t) t) / v t → +∞` as `t → 1⁻`, then the differentiation
operator `D : H^∞_v(𝔻) → H^∞_w(𝔻)` fails to be continuous and surjective. -/
theorem not_isContinuousSurjectiveDiskDiff_of_tendsto_atTop {v : ℝ → ℝ}
    (hv : IsLogConvexDiskWeight v)
    (h : Tendsto (fun t : ℝ ↦ -((1 - t) * derivWithin v (Set.Ioi t) t) / v t)
      (𝓝[<] 1) atTop) :
    ¬ IsContinuousSurjectiveDiskDiff v (diskShiftWeight v) hv.isDiskWeight
      hv.isDiskWeight.shift :=
  fun ⟨D, hD, _⟩ ↦ not_isContinuousDiskDiff_of_tendsto_atTop hv h ⟨D, hD⟩

/-! ### Section 2: Sequence-Induced Disk Operators -/

/-- `\eqref{Thm30Cor31condcons}`: for any log-convex weight sequence `M`, the logarithmic
right-derivative ratio `-((1 - t) * v'_{M,𝔻}(t)) / v_{M,𝔻}(t)` diverges to `+∞` as `t → 1⁻`. -/
theorem tendsto_neg_one_sub_mul_derivWithin_seqDiskWeight_div {M : ℕ → ℝ}
    (hM : IsLogConvexWeightSeq M) :
    Tendsto (fun t : ℝ ↦
      -((1 - t) * derivWithin (seqDiskWeight M) (Set.Ioi t) t) / seqDiskWeight M t)
      (𝓝[<] 1) atTop := by
  classical
  refine tendsto_atTop.mpr fun B ↦ ?_
  obtain ⟨P, hP⟩ := exists_nat_ge B
  let p₀ : ℕ := max P 1; have hp₀1 : 1 ≤ p₀ := le_max_right P 1
  have hμ_pos : 0 < quotSeq M (p₀ + 1) := hM.quotSeq_pos (p₀ + 1)
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1 (inv_pos.mpr hμ_pos))] with t ⟨ht_lo, ht_hi⟩
  have hlo₀ : quotSeq M (p₀ + 1) < 1 / (1 - t) := by
    rw [one_div, lt_inv_comm₀ hμ_pos (sub_pos.mpr ht_hi)]; linarith
  have hex : ∃ m : ℕ, p₀ ≤ m ∧ 1 / (1 - t) < quotSeq M (m + 1) := by
    obtain ⟨Q, hQ⟩ := tendsto_atTop_atTop.mp hM.tendsto_quotSeq (1 / (1 - t) + 1)
    exact ⟨max Q p₀, le_max_right Q p₀, by linarith [hQ (max Q p₀ + 1) (by omega)]⟩
  let p : ℕ := Nat.find hex
  have hp_spec : p₀ ≤ p ∧ 1 / (1 - t) < quotSeq M (p + 1) := Nat.find_spec hex
  have hp1 : 1 ≤ p := hp₀1.trans hp_spec.1
  have hlo : quotSeq M p ≤ 1 / (1 - t) := by
    by_cases hEq : p = p₀
    · rw [hEq]
      exact (hM.monotoneOn_quotSeq hp₀1 (hp₀1.trans (Nat.le_succ p₀))
        (Nat.le_succ p₀)).trans hlo₀.le
    · have hnot := Nat.find_min hex (Nat.sub_lt (by omega) zero_lt_one)
      have hle : quotSeq M ((p - 1) + 1) ≤ 1 / (1 - t) := not_lt.mp fun hlt ↦ hnot ⟨by omega, hlt⟩
      rwa [Nat.sub_add_cancel hp1] at hle
  rw [neg_one_sub_mul_derivWithin_seqDiskWeight_div hM hp1 ht_hi hlo hp_spec.2]
  exact hP.trans (Nat.cast_le.mpr ((le_max_left P 1).trans hp_spec.1))

/-- `\label{Thm30&31}` `(i)`: `J : H^∞_{w_{M,𝔻}}(𝔻) →L[ℂ] H^∞_{v_{M,𝔻}}(𝔻)` is continuous. -/
theorem isContinuousDiskInt_seqDiskWeight {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    IsContinuousDiskInt (diskShiftWeight (seqDiskWeight M)) (seqDiskWeight M)
      (isDiskWeight_seqDiskWeight hM.isWeightSeq).shift
      (isDiskWeight_seqDiskWeight hM.isWeightSeq) :=
  isContinuousDiskInt_of_logConvex_tendsto (isLogConvexDiskWeight_seqDiskWeight hM.isWeightSeq)
    (tendsto_neg_one_sub_mul_derivWithin_seqDiskWeight_div hM)

/-- `\label{Thm30&31}` `(ii)`: `D : H^∞_{v_{M,𝔻}}(𝔻) →L[ℂ] H^∞_{w_{M,𝔻}}(𝔻)` cannot be both
continuous and surjective. -/
theorem not_isContinuousSurjectiveDiskDiff_seqDiskWeight {M : ℕ → ℝ}
    (hM : IsLogConvexWeightSeq M) :
    ¬ IsContinuousSurjectiveDiskDiff (seqDiskWeight M) (diskShiftWeight (seqDiskWeight M))
      (isDiskWeight_seqDiskWeight hM.isWeightSeq)
      (isDiskWeight_seqDiskWeight hM.isWeightSeq).shift :=
  not_isContinuousSurjectiveDiskDiff_of_tendsto_atTop
    (isLogConvexDiskWeight_seqDiskWeight hM.isWeightSeq)
    (tendsto_neg_one_sub_mul_derivWithin_seqDiskWeight_div hM)

/-- `\label{Thm30&31}` `(iii)`: `D : H^∞_{v_{M,𝔻}}(𝔻) →L[ℂ] H^∞_{w_{M,𝔻}}(𝔻)` is not
continuous. -/
theorem not_isContinuousDiskDiff_seqDiskWeight {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    ¬ IsContinuousDiskDiff (seqDiskWeight M) (diskShiftWeight (seqDiskWeight M))
      (isDiskWeight_seqDiskWeight hM.isWeightSeq)
      (isDiskWeight_seqDiskWeight hM.isWeightSeq).shift :=
  not_isContinuousDiskDiff_of_tendsto_atTop (isLogConvexDiskWeight_seqDiskWeight hM.isWeightSeq)
    (tendsto_neg_one_sub_mul_derivWithin_seqDiskWeight_div hM)

/-- `\label{Thm30&31}`: combined statement of `(i)`, `(ii)`, `(iii)` for sequence-induced unit
disc weights. -/
theorem seqDiskWeight_diff_int_theorem {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    IsContinuousDiskInt (diskShiftWeight (seqDiskWeight M)) (seqDiskWeight M)
      (isDiskWeight_seqDiskWeight hM.isWeightSeq).shift
      (isDiskWeight_seqDiskWeight hM.isWeightSeq) ∧
    ¬ IsContinuousSurjectiveDiskDiff (seqDiskWeight M) (diskShiftWeight (seqDiskWeight M))
      (isDiskWeight_seqDiskWeight hM.isWeightSeq)
      (isDiskWeight_seqDiskWeight hM.isWeightSeq).shift ∧
    ¬ IsContinuousDiskDiff (seqDiskWeight M) (diskShiftWeight (seqDiskWeight M))
      (isDiskWeight_seqDiskWeight hM.isWeightSeq)
      (isDiskWeight_seqDiskWeight hM.isWeightSeq).shift :=
  ⟨isContinuousDiskInt_seqDiskWeight hM, not_isContinuousSurjectiveDiskDiff_seqDiskWeight hM,
    not_isContinuousDiskDiff_seqDiskWeight hM⟩

/-- Intended-domain witness instantiating `\label{Thm30&31}` on `gevreySeq 1`. -/
theorem seqDiskWeight_gevreyOne_diff_int :
    IsContinuousDiskInt (diskShiftWeight (seqDiskWeight (gevreySeq 1)))
      (seqDiskWeight (gevreySeq 1))
      (isDiskWeight_seqDiskWeight isLCWeightSeq_gevreyOne.isWeightSeq).shift
      (isDiskWeight_seqDiskWeight isLCWeightSeq_gevreyOne.isWeightSeq) ∧
    ¬ IsContinuousSurjectiveDiskDiff (seqDiskWeight (gevreySeq 1))
      (diskShiftWeight (seqDiskWeight (gevreySeq 1)))
      (isDiskWeight_seqDiskWeight isLCWeightSeq_gevreyOne.isWeightSeq)
      (isDiskWeight_seqDiskWeight isLCWeightSeq_gevreyOne.isWeightSeq).shift ∧
    ¬ IsContinuousDiskDiff (seqDiskWeight (gevreySeq 1))
      (diskShiftWeight (seqDiskWeight (gevreySeq 1)))
      (isDiskWeight_seqDiskWeight isLCWeightSeq_gevreyOne.isWeightSeq)
      (isDiskWeight_seqDiskWeight isLCWeightSeq_gevreyOne.isWeightSeq).shift :=
  seqDiskWeight_diff_int_theorem isLCWeightSeq_gevreyOne.isLogConvexWeightSeq

/-! ### Section 3: Dyadic and Power Ratio Asymptotics -/

/-- `\eqref{Thm30&31lemmaequ}`: for any log-convex weight sequence `M` and `k ≥ 1`,
`v_{M,𝔻}(1 - 2^{-(n+k)}) / v_{M,𝔻}(1 - 2^{-n}) → 0` as `n → ∞`. -/
theorem tendsto_seqDiskWeight_dyadic_ratio {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    ∀ k ≥ (1 : ℕ), Tendsto (fun n : ℕ ↦
      seqDiskWeight M (1 - (2 : ℝ)⁻¹ ^ (n + k)) / seqDiskWeight M (1 - (2 : ℝ)⁻¹ ^ n))
      atTop (𝓝 0) := by
  intro k hk
  have h2k : (1 : ℝ) < (2 : ℝ) ^ k := one_lt_pow₀ one_lt_two (by omega)
  refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
    ((tendsto_assocFun_mul_sub hM h2k).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)))).congr fun n ↦ ?_
  have h_inv : ∀ m : ℕ, 1 / (1 - (1 - (2 : ℝ)⁻¹ ^ m)) = (2 : ℝ) ^ m := fun m ↦ by
    rw [sub_sub_cancel, inv_pow, one_div, inv_inv]
  simp only [Function.comp_apply, seqDiskWeight_apply, h_inv, ← Real.exp_sub]
  congr 1; rw [add_comm n k, pow_add]; ring

/-- Consequence contradicting `\eqref{Thm274}`: the dyadic inverse ratio
`v_{M,𝔻}(1 - 2^{-n}) / v_{M,𝔻}(1 - 2^{-n-1})` is unbounded above. -/
theorem not_bddAbove_seqDiskWeight_dyadic_inv_ratio {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    ¬ BddAbove (Set.range fun n : ℕ ↦
      seqDiskWeight M (1 - (2 : ℝ)⁻¹ ^ n) / seqDiskWeight M (1 - (2 : ℝ)⁻¹ ^ (n + 1))) := by
  rintro ⟨C, hC⟩; let K : ℝ := max C 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  obtain ⟨n, hn⟩ := ((tendsto_seqDiskWeight_dyadic_ratio hM 1 le_rfl).eventually
    (Iio_mem_nhds (inv_pos.mpr hK_pos))).exists
  have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ (seqDiskWeight_pos M _)).mp hn) hK_pos
  rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at h1
  have h_le := (hC ⟨n, rfl⟩).trans (le_max_left C 1)
  linarith [(lt_div_iff₀ (seqDiskWeight_pos M (1 - (2 : ℝ)⁻¹ ^ (n + 1)))).mpr h1]

/-- Consequence implying `\eqref{Thm304}`: for any `k ≥ 1` and `ε > 0`, eventually
`v_{M,𝔻}(1 - 2^{-(n+k)}) / v_{M,𝔻}(1 - 2^{-n}) < ε` (in particular `< 1/2 < 1`). -/
theorem eventually_seqDiskWeight_dyadic_ratio_lt {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    ∀ k ≥ (1 : ℕ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      seqDiskWeight M (1 - (2 : ℝ)⁻¹ ^ (n + k)) / seqDiskWeight M (1 - (2 : ℝ)⁻¹ ^ n) < ε :=
  fun k hk _ hε ↦ (tendsto_seqDiskWeight_dyadic_ratio hM k hk).eventually (Iio_mem_nhds hε)

private lemma disk_pow_bounds {γ a t : ℝ} (hγ : 1 < γ) (ha : 0 < a) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (1 / (1 - t)) / γ ≤ 1 / (1 - t ^ γ) ∧
      ((1 / t) ^ (γ - 1) ≤ γ / a → a * (1 / (1 - t ^ γ)) ≤ 1 / (1 - t)) := by
  let s : ℝ := 1 / (1 - t)
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hs_pos : 0 < s := one_div_pos.mpr h1t
  have hs_sub : 0 < s - 1 := sub_pos.mpr ((one_lt_div h1t).mpr (by linarith [ht.1]))
  have hdiff_pos : 0 < s ^ γ - (s - 1) ^ γ :=
    sub_pos.mpr (Real.rpow_lt_rpow hs_sub.le (by linarith) hγ_pos)
  have htpow : t ^ γ = (s - 1) ^ γ / s ^ γ := by
    rw [show t = (s - 1) / s by dsimp only [s]; field_simp [h1t.ne']; ring]
    exact Real.div_rpow hs_sub.le hs_pos.le γ
  have hu_eq : 1 / (1 - t ^ γ) = s ^ γ / (s ^ γ - (s - 1) ^ γ) := by
    rw [htpow]; field_simp [(Real.rpow_pos_of_pos hs_pos γ).ne', hdiff_pos.ne']
  have hder : ∀ x ∈ Set.Icc (s - 1) s, HasDerivAt (fun y : ℝ ↦ y ^ γ) (γ * x ^ (γ - 1)) x :=
    fun x hx ↦ Real.hasDerivAt_rpow_const (p := γ) (Or.inl (hs_sub.trans_le hx.1).ne')
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun x : ℝ ↦ x ^ γ) (by linarith : s - 1 < s)
    (fun x hx ↦ (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hder x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
  rw [(hder ξ (Ioo_subset_Icc_self hξ)).deriv, show s - (s - 1) = 1 by ring, div_one] at hslope
  have hsplit : s ^ γ = s ^ (γ - 1) * s := by
    simpa [sub_add_cancel] using Real.rpow_add hs_pos (γ - 1) 1
  refine ⟨?_, fun hrat ↦ ?_⟩
  · have hup := hslope ▸ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hs_sub.trans hξ.1).le hξ.2.le (by linarith)) hγ_pos.le
    change s / γ ≤ 1 / (1 - t ^ γ)
    rw [hu_eq, show s / γ = s ^ γ / (γ * s ^ (γ - 1)) by
      rw [hsplit]; field_simp [hγ_pos.ne', (Real.rpow_pos_of_pos hs_pos (γ - 1)).ne']]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs_pos.le γ) hdiff_pos hup
  · have hlow := hslope ▸ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs_sub.le hξ.1.le (by linarith)) hγ_pos.le
    have hinv_eq : (1 / t) ^ (γ - 1) = s ^ (γ - 1) / (s - 1) ^ (γ - 1) := by
      rw [← (by dsimp only [s]; field_simp [ht.1.ne', h1t.ne']; ring : s / (s - 1) = 1 / t),
        Real.div_rpow hs_pos.le hs_sub.le]
    change a * (1 / (1 - t ^ γ)) ≤ s; rw [hu_eq, mul_div_assoc']
    calc a * s ^ γ / (s ^ γ - (s - 1) ^ γ)
        ≤ a * s ^ γ / (γ * (s - 1) ^ (γ - 1)) :=
          div_le_div_of_nonneg_left (mul_nonneg ha.le (Real.rpow_nonneg hs_pos.le γ))
            (mul_pos hγ_pos (Real.rpow_pos_of_pos hs_sub (γ - 1))) hlow
      _ = (a / γ) * (1 / t) ^ (γ - 1) * s := by
          rw [hinv_eq, hsplit]; field_simp [hγ_pos.ne', (Real.rpow_pos_of_pos hs_sub _).ne']
      _ ≤ (a / γ) * (γ / a) * s := by gcongr
      _ = s := by field_simp [ha.ne', hγ_pos.ne']

/-- `\eqref{Thm30&31lemmaequ2}`: for any log-convex weight sequence `M` and `γ > 1`,
`v_{M,𝔻}(t^γ) / v_{M,𝔻}(t) → +∞` as `t → 1⁻`. -/
theorem tendsto_seqDiskWeight_pow_div {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    ∀ γ > (1 : ℝ), Tendsto (fun t : ℝ ↦ seqDiskWeight M (t ^ γ) / seqDiskWeight M t)
      (𝓝[<] 1) atTop := by
  intro γ hγ
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  let a : ℝ := (1 + γ) / 2
  have ⟨ha1, ha_pos⟩ : 1 < a ∧ 0 < a := by dsimp only [a]; constructor <;> linarith
  let s : ℝ → ℝ := fun t ↦ 1 / (1 - t)
  let u : ℝ → ℝ := fun t ↦ 1 / (1 - t ^ γ)
  have h_inv_lim : Tendsto (fun t : ℝ ↦ (1 / t) ^ (γ - 1)) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    simpa using ((continuousAt_const.div continuousAt_id one_ne_zero).rpow_const
      (Or.inl (by norm_num) : (1 / (1 : ℝ) ≠ 0 ∨ _))).tendsto.mono_left nhdsWithin_le_nhds
  have hs_top : Tendsto s (𝓝[<] (1 : ℝ)) atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (sub_self (1 : ℝ) ▸ ((continuous_sub_left (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun _ ht ↦ sub_pos.mpr ht))).congr
      fun t ↦ (one_div (1 - t)).symm
  have hu_top : Tendsto u (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_atTop_mono' (𝓝[<] (1 : ℝ)) (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one)
      fun _ ht ↦ (disk_pow_bounds hγ ha_pos ht).1) (hs_top.atTop_div_const hγ_pos)
  have h_sub_top : Tendsto (fun t : ℝ ↦ assocFun M (s t) - assocFun M (u t))
      (𝓝[<] (1 : ℝ)) atTop := by
    have hγa : 1 < γ / a := (one_lt_div ha_pos).mpr (by dsimp only [a]; linarith)
    refine tendsto_atTop_mono' (𝓝[<] (1 : ℝ)) ?_ ((tendsto_assocFun_mul_sub hM ha1).comp hu_top)
    filter_upwards [Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
      (h_inv_lim.eventually (Iio_mem_nhds hγa))] with t ⟨ht, hrat⟩
    have hu_nn : 0 ≤ a * u t :=
      mul_nonneg ha_pos.le (one_div_pos.mpr (sub_pos.mpr (Real.rpow_lt_one ht.1.le ht.2 hγ_pos))).le
    exact sub_le_sub_right (hM.isWeightSeq.monotoneOn_assocFun hu_nn
      (one_div_pos.mpr (sub_pos.mpr ht.2)).le ((disk_pow_bounds hγ ha_pos ht).2 hrat.le)) _
  refine (Real.tendsto_exp_atTop.comp h_sub_top).congr fun t ↦ ?_
  dsimp only [Function.comp_apply, s, u]
  rw [seqDiskWeight_apply, seqDiskWeight_apply, ← Real.exp_sub]; congr 1; ring

/-- Consequence contradicting `\eqref{thm27v}`: `v_{M,𝔻}(t^2) = O(v_{M,𝔻}(t))` fails as
`t → 1⁻`. -/
theorem not_seqDiskWeight_sq_bigO_nhdsLT {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    ¬ ∃ C : ℝ, ∀ᶠ t in 𝓝[<] (1 : ℝ), seqDiskWeight M (t ^ 2) ≤ C * seqDiskWeight M t := by
  rintro ⟨C, hC⟩
  obtain ⟨t, ⟨htC, _⟩, ht_ge⟩ := ((hC.and (Ioo_mem_nhdsLT zero_lt_one)).and
    ((tendsto_atTop.mp (tendsto_seqDiskWeight_pow_div hM 2 one_lt_two)) (C + 1))).exists
  have hdiv : seqDiskWeight M (t ^ (2 : ℝ)) / seqDiskWeight M t ≤ C := by
    rw [Real.rpow_two]; exact (div_le_iff₀ (seqDiskWeight_pos M t)).mpr htC
  linarith

/-- Consequence contradicting `\eqref{thm27v}` on `[0, 1)`: there is no `C ≥ 1` with
`v_{M,𝔻}(t^2) ≤ C * v_{M,𝔻}(t)` for all `t ∈ [0, 1)`. -/
theorem not_seqDiskWeight_sq_bigO {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    ¬ ∃ C ≥ (1 : ℝ), ∀ t ∈ Set.Ico (0 : ℝ) 1,
      seqDiskWeight M (t ^ 2) ≤ C * seqDiskWeight M t :=
  fun ⟨C, _, h⟩ ↦ not_seqDiskWeight_sq_bigO_nhdsLT hM ⟨C, Filter.Eventually.mono
    (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ h t (Ioo_subset_Ico_self ht)⟩

/-- Consequence implying `\eqref{thm30v}`: for any log-convex weight sequence `M` and `γ > 1`,
`v_{M,𝔻}(t) / v_{M,𝔻}(t^γ) → 0` as `t → 1⁻` (so `limsup < 1`). -/
theorem tendsto_seqDiskWeight_div_pow_zero {M : ℕ → ℝ} (hM : IsLogConvexWeightSeq M) :
    ∀ γ > (1 : ℝ), Tendsto (fun t : ℝ ↦ seqDiskWeight M t / seqDiskWeight M (t ^ γ))
      (𝓝[<] 1) (𝓝 0) :=
  fun γ hγ ↦ (tendsto_inv_atTop_zero.comp (tendsto_seqDiskWeight_pow_div hM γ hγ)).congr
    fun _ ↦ inv_div _ _

end Papers.arxiv_2610_11902
