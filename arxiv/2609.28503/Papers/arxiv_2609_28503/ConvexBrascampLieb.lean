module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.IsotropicConvex.HessianBrascampLieb
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Convex-Domain Brascamp–Lieb Inequalities and Smooth Sublevel Approximations

Formalizes Section 2.3 of Yan Ru Pei (`arXiv:2609.28503v1`) under standard Lean axioms:
1. Compact-domain Gibbs measures (`convexGibbsPartition`, `convexGibbsMeasure`).
2. 1D interval Brascamp–Lieb via IBP (`interval_brascampLieb_ibp`,
   `variance_convexGibbsMeasure_Icc_le`).
3. Multidimensional Brascamp–Lieb via `TauCeti.hasPrekopaLeindler_volume`
   + `HasPrekopaLeindler.restrict`, plus `Fin d → ℝ` transfer (`variance_convexGibbsMeasure_le`,
   `variance_convexGibbsMeasure_pi_matrix_le`, `variance_convexGibbsMeasure_pi_coord_le`).
4. Smooth convex sublevel sets `K_{u,t}` (`convexSublevelSum`, `convexSublevelSet`).

## Formalization Notes
None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ContDiff ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_28503

/-! ### 1. Compact-Domain Gibbs Measures -/

section GibbsMeasure

/-- Unnormalized Gibbs partition integral $\int_K e^{-V(x)}\,dx$ on a set $K$. -/
def convexGibbsPartition {E : Type*} [MeasureSpace E] (K : Set E) (V : E → ℝ) : ℝ :=
  ∫ x in K, Real.exp (-V x)
theorem convexGibbsPartition_def {E : Type*} [MeasureSpace E] (K : Set E) (V : E → ℝ) :
    convexGibbsPartition K V = ∫ x in K, Real.exp (-V x) := by rfl

/-- Restricted Boltzmann–Gibbs probability measure $Z^{-1} e^{-V(x)} \mathbf{1}_K(x)\,dx$. -/
def convexGibbsMeasure {E : Type*} [MeasureSpace E] (K : Set E) (V : E → ℝ) : Measure E :=
  (volume.restrict K).withDensity
    (fun x ↦ ENNReal.ofReal (Real.exp (-V x) / convexGibbsPartition K V))
theorem convexGibbsMeasure_def {E : Type*} [MeasureSpace E] (K : Set E) (V : E → ℝ) :
    convexGibbsMeasure K V = (volume.restrict K).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (-V x) / convexGibbsPartition K V)) := by rfl

private lemma nonempty_of_volume_pos {E : Type*} [MeasureSpace E] {K : Set E}
    (hvol : 0 < volume K) : K.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ hvol.ne' (h ▸ measure_empty)
private lemma integrableOn_exp_neg_of_compact {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasureSpace E] [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {K : Set E} {V : E → ℝ} (hK : IsCompact K) (hV : ContinuousOn V K) :
    IntegrableOn (fun x ↦ Real.exp (-V x)) K volume :=
  (Real.continuous_exp.comp_continuousOn hV.neg).integrableOn_compact hK

/-- Positivity of the partition integral on a compact set of positive volume. -/
theorem convexGibbsPartition_pos {E : Type*} [TopologicalSpace E] [T2Space E] [MeasureSpace E]
    [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {K : Set E} {V : E → ℝ} (hK : IsCompact K) (hK_meas : MeasurableSet K)
    (hvol : 0 < volume K) (hV : ContinuousOn V K) : 0 < convexGibbsPartition K V := by
  obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn (nonempty_of_volume_pos hvol) hV
  have hle := setIntegral_mono_on (integrableOn_const hK.measure_lt_top.ne)
    (integrableOn_exp_neg_of_compact hK hV) hK_meas fun _ hx ↦
      Real.exp_le_exp.mpr (neg_le_neg (hx₀ hx))
  rw [setIntegral_const, smul_eq_mul, measureReal_def, ← convexGibbsPartition_def] at hle
  exact (mul_pos (ENNReal.toReal_pos hvol.ne' hK.measure_lt_top.ne) (Real.exp_pos _)).trans_le hle

/-- The restricted Boltzmann–Gibbs measure on a compact positive-volume domain is a probability
measure. -/
theorem isProbabilityMeasure_convexGibbsMeasure {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasureSpace E] [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {K : Set E} {V : E → ℝ} (hK : IsCompact K) (hK_meas : MeasurableSet K)
    (hvol : 0 < volume K) (hV : ContinuousOn V K) :
    IsProbabilityMeasure (convexGibbsMeasure K V) := ⟨by
  have hZ := convexGibbsPartition_pos hK hK_meas hvol hV
  rw [convexGibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_of_compact hK hV).div_const _)
      (ae_of_all _ fun _ ↦ div_nonneg (Real.exp_nonneg _) hZ.le),
    integral_div, ← convexGibbsPartition_def, div_self hZ.ne', ENNReal.ofReal_one]⟩

/-- Expectation formula for `convexGibbsMeasure K V`. -/
theorem integral_convexGibbsMeasure {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] {K : Set E} {V : E → ℝ} (hK_meas : MeasurableSet K)
    (hV : ContinuousOn V K) (f : E → ℝ) :
    ∫ x, f x ∂(convexGibbsMeasure K V) =
      (convexGibbsPartition K V)⁻¹ * ∫ x in K, Real.exp (-V x) * f x := by
  have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp (-V x) / convexGibbsPartition K V))
      (volume.restrict K) := (((Real.continuous_exp.comp_continuousOn hV.neg).div_const
        _).aemeasurable hK_meas).ennreal_ofReal
  rw [convexGibbsMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun hK_meas fun x _ ↦ ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _) (convexGibbsPartition_def K V ▸
    integral_nonneg fun _ ↦ Real.exp_nonneg _)), smul_eq_mul, div_eq_inv_mul, mul_assoc]

/-- Any continuous observable on a compact domain belongs to $L^2$ under `convexGibbsMeasure`. -/
theorem memLp_convexGibbsMeasure_of_continuousOn {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasureSpace E] [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {K : Set E} {V f : E → ℝ} (hK : IsCompact K) (hK_meas : MeasurableSet K)
    (hvol : 0 < volume K) (hV : ContinuousOn V K) (hf : ContinuousOn f K) :
    MemLp f 2 (convexGibbsMeasure K V) := by
  have := isProbabilityMeasure_convexGibbsMeasure hK hK_meas hvol hV
  obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn (nonempty_of_volume_pos hvol) hf.norm
  have hac : convexGibbsMeasure K V ≪ volume.restrict K :=
    convexGibbsMeasure_def K V ▸ withDensity_absolutelyContinuous _ _
  exact MemLp.of_bound ((hf.aestronglyMeasurable hK_meas).mono_ac hac) ‖f x₀‖
    (hac (ae_restrict_of_forall_mem hK_meas fun _ hx ↦ hx₀ hx))

end GibbsMeasure

/-! ### 2. One-Dimensional Brascamp–Lieb on a Closed Interval (`N = 2` IBP Proof) -/
section OneDimIBP

/-- Normalized Gibbs probability density $\rho(x) = Z^{-1} e^{-V(x)}$ on $[b, c]$. -/
def intervalGibbsDensity (V : ℝ → ℝ) (b c x : ℝ) : ℝ :=
  (∫ s in b..c, Real.exp (-V s))⁻¹ * Real.exp (-V x)
theorem intervalGibbsDensity_def (V : ℝ → ℝ) (b c x : ℝ) :
    intervalGibbsDensity V b c x = (∫ s in b..c, Real.exp (-V s))⁻¹ * Real.exp (-V x) := by rfl

/-- Centered observable $h(x) = f(x) - \int_b^c f(s)\rho(s)\,ds$ on $[b, c]$. -/
def intervalCentered (V f : ℝ → ℝ) (b c x : ℝ) : ℝ :=
  f x - ∫ s in b..c, f s * intervalGibbsDensity V b c s
theorem intervalCentered_def (V f : ℝ → ℝ) (b c x : ℝ) :
    intervalCentered V f b c x = f x - ∫ s in b..c, f s * intervalGibbsDensity V b c s := by rfl

/-- Auxiliary IBP weight $w(x) = \rho(x)^{-1} \int_b^x h(s)\rho(s)\,ds$. -/
def intervalIBPWeight (V f : ℝ → ℝ) (b c x : ℝ) : ℝ :=
  (intervalGibbsDensity V b c x)⁻¹ *
    ∫ s in b..x, intervalCentered V f b c s * intervalGibbsDensity V b c s
theorem intervalIBPWeight_def (V f : ℝ → ℝ) (b c x : ℝ) :
    intervalIBPWeight V f b c x = (intervalGibbsDensity V b c x)⁻¹ *
      ∫ s in b..x, intervalCentered V f b c s * intervalGibbsDensity V b c s := by rfl

/-- Relation between `intervalGibbsDensity` and `convexGibbsPartition (Icc b c) V`. -/
theorem intervalGibbsDensity_eq_div_convexGibbsPartition (V : ℝ → ℝ) {b c : ℝ} (hbc : b ≤ c)
    (x : ℝ) :
    intervalGibbsDensity V b c x = Real.exp (-V x) / convexGibbsPartition (Icc b c) V := by
  rw [intervalGibbsDensity_def, convexGibbsPartition_def, intervalIntegral.integral_of_le hbc,
    ← integral_Icc_eq_integral_Ioc (μ := volume), div_eq_inv_mul, mul_comm]

private lemma intervalIntegral_exp_neg_pos {V : ℝ → ℝ} {b c : ℝ} (hbc : b < c)
    (hV : ContinuousOn V (Icc b c)) : 0 < ∫ s in b..c, Real.exp (-V s) := by
  rw [intervalIntegral.integral_of_le hbc.le, ← integral_Icc_eq_integral_Ioc (μ := volume),
    ← convexGibbsPartition_def]
  exact convexGibbsPartition_pos isCompact_Icc measurableSet_Icc
    (by rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith) hV

/-- Strict positivity of `intervalGibbsDensity` on $[b, c]$ when $b < c$. -/
theorem intervalGibbsDensity_pos {V : ℝ → ℝ} {b c : ℝ} (hbc : b < c)
    (hV : ContinuousOn V (Icc b c)) (x : ℝ) : 0 < intervalGibbsDensity V b c x :=
  mul_pos (inv_pos.mpr (intervalIntegral_exp_neg_pos hbc hV)) (Real.exp_pos _)

/-- Normalization $\int_b^c \rho(s)\,ds = 1$. -/
theorem integral_intervalGibbsDensity_eq_one {V : ℝ → ℝ} {b c : ℝ} (hbc : b < c)
    (hV : ContinuousOn V (Icc b c)) : ∫ s in b..c, intervalGibbsDensity V b c s = 1 := by
  simp_rw [intervalGibbsDensity_def, intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ (intervalIntegral_exp_neg_pos hbc hV).ne'

private lemma contOn_rho {S : Set ℝ} {V : ℝ → ℝ} (b c : ℝ) (hV : ContinuousOn V S) :
    ContinuousOn (intervalGibbsDensity V b c) S := (funext (intervalGibbsDensity_def V b c) :
  intervalGibbsDensity V b c = _) ▸ (Real.continuous_exp.comp_continuousOn hV.neg).const_mul _
private lemma contOn_h {S : Set ℝ} (V : ℝ → ℝ) {f : ℝ → ℝ} (b c : ℝ) (hf : ContinuousOn f S) :
    ContinuousOn (intervalCentered V f b c) S := (funext (intervalCentered_def V f b c) :
  intervalCentered V f b c = _) ▸ hf.sub continuousOn_const
private lemma contOn_int {b c : ℝ} (hbc : b ≤ c) {φ : ℝ → ℝ} (h : ContinuousOn φ (Icc b c)) :
    IntervalIntegrable φ volume b c := (uIcc_of_le hbc ▸ h).intervalIntegrable (μ := volume)
private lemma contDiffAt_deriv (m n : ℕ∞ω) (hmn : m + 1 ≤ n) {U : Set ℝ} {φ : ℝ → ℝ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ n φ U) {x : ℝ} (hx : x ∈ U) : ContDiffAt ℝ m (deriv φ) x :=
  (funext (fun _ ↦ fderiv_apply_one_eq_deriv.symm) : deriv φ = _) ▸
    ((hφ.contDiffAt (hU.mem_nhds hx)).fderiv_right hmn).clm_apply contDiffAt_const
private lemma contOn_deriv {U : Set ℝ} {φ : ℝ → ℝ} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) :
    ContinuousOn (deriv φ) U :=
  fun _ hx ↦ (contDiffAt_deriv 0 1 (by norm_num) hU hφ hx).continuousAt.continuousWithinAt
private lemma hasDerivAt_ibpInt {U : Set ℝ} {V f : ℝ → ℝ} {b c x : ℝ} (hU : IsOpen U)
    (hsub : Icc b c ⊆ U) (hV : ContDiffOn ℝ 2 V U) (hf : ContDiffOn ℝ 1 f U) (hx : x ∈ Icc b c) :
    HasDerivAt (fun u ↦ ∫ s in b..u, intervalCentered V f b c s * intervalGibbsDensity V b c s)
      (intervalCentered V f b c x * intervalGibbsDensity V b c x) x :=
  let hφ := (contOn_h V b c hf.continuousOn).mul (contOn_rho b c hV.continuousOn)
  intervalIntegral.integral_hasDerivAt_right (hφ.mono ((uIcc_of_le hx.1 ▸
    Icc_subset_Icc_right hx.2).trans hsub)).intervalIntegrable
    (hφ.stronglyMeasurableAtFilter hU x (hsub hx)) (hφ.continuousAt (hU.mem_nhds (hsub hx)))
private lemma hasDerivAt_rho {U : Set ℝ} {V : ℝ → ℝ} {b c x : ℝ} (hU : IsOpen U)
    (hsub : Icc b c ⊆ U) (hV : ContDiffOn ℝ 2 V U) (hx : x ∈ Icc b c) :
    HasDerivAt (intervalGibbsDensity V b c) (-(deriv V x) * intervalGibbsDensity V b c x) x :=
  (funext (intervalGibbsDensity_def V b c) : intervalGibbsDensity V b c = _) ▸
    ((((hV.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt
      two_ne_zero).hasDerivAt.neg.exp.const_mul _).congr_deriv (by simp; ring))

/-- Zero-mean property $\int_b^c h(s)\rho(s)\,ds = 0$. -/
theorem integral_intervalCentered_mul_density_eq_zero {V f : ℝ → ℝ} {b c : ℝ} (hbc : b < c)
    (hV : ContinuousOn V (Icc b c)) (hf : ContinuousOn f (Icc b c)) :
    ∫ s in b..c, intervalCentered V f b c s * intervalGibbsDensity V b c s = 0 := by
  let ρ := intervalGibbsDensity V b c; have hρ := contOn_rho b c hV
  have h1 : IntervalIntegrable (fun s ↦ f s * ρ s) volume b c := contOn_int hbc.le (hf.mul hρ)
  have h2 : IntervalIntegrable (fun s ↦ (∫ t in b..c, f t * ρ t) * ρ s) volume b c :=
    contOn_int hbc.le (continuousOn_const.mul hρ)
  rw [show (fun s ↦ intervalCentered V f b c s * ρ s) = fun s ↦ f s * ρ s -
      (∫ t in b..c, f t * ρ t) * ρ s from funext fun _ ↦ by
        simp only [intervalCentered_def, ρ]; ring,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    integral_intervalGibbsDensity_eq_one hbc hV]; ring

@[simp] theorem intervalIBPWeight_left (V f : ℝ → ℝ) (b c : ℝ) :
    intervalIBPWeight V f b c b = 0 := by simp [intervalIBPWeight_def]

/-- Right-endpoint vanishing $w(c) = 0$. -/
theorem intervalIBPWeight_right {V f : ℝ → ℝ} {b c : ℝ} (hbc : b < c)
    (hV : ContinuousOn V (Icc b c)) (hf : ContinuousOn f (Icc b c)) :
    intervalIBPWeight V f b c c = 0 := by
  rw [intervalIBPWeight_def, integral_intervalCentered_mul_density_eq_zero hbc hV hf, mul_zero]

/-- Derivative identity $w' = h + V' w$ for the auxiliary IBP weight. -/
theorem hasDerivAt_intervalIBPWeight {U : Set ℝ} {V f : ℝ → ℝ} {b c x : ℝ}
    (hbc : b < c) (hU : IsOpen U) (hsub : Icc b c ⊆ U) (hV : ContDiffOn ℝ 2 V U)
    (hf : ContDiffOn ℝ 1 f U) (hx : x ∈ Icc b c) :
    HasDerivAt (intervalIBPWeight V f b c)
      (intervalCentered V f b c x + deriv V x * intervalIBPWeight V f b c x) x := by
  have hρ := intervalGibbsDensity_pos hbc (hV.continuousOn.mono hsub) x
  rw [show intervalIBPWeight V f b c = _ from funext (intervalIBPWeight_def V f b c)]
  refine (((hasDerivAt_rho hU hsub hV hx).inv hρ.ne').mul
    (hasDerivAt_ibpInt hU hsub hV hf hx)).congr_deriv ?_
  dsimp only; rw [Pi.inv_apply]; field_simp [hρ.ne']; ring

private lemma ibp_setup {U : Set ℝ} {V f : ℝ → ℝ} {b c : ℝ} (hbc : b < c) (hU : IsOpen U)
    (hsub : Icc b c ⊆ U) (hV : ContDiffOn ℝ 2 V U) (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (intervalGibbsDensity V b c) (Icc b c) ∧
    ContinuousOn (intervalCentered V f b c) (Icc b c) ∧
    ContinuousOn (intervalIBPWeight V f b c) (Icc b c) ∧
    ContinuousOn (deriv (intervalIBPWeight V f b c)) (Icc b c) ∧
    ContinuousOn (deriv f) (Icc b c) ∧ ContinuousOn (deriv (deriv V)) (Icc b c) :=
  let hw_d {x : ℝ} (hx : x ∈ Icc b c) := hasDerivAt_intervalIBPWeight hbc hU hsub hV hf hx
  let hh := contOn_h V b c (hf.continuousOn.mono hsub)
  let hw : ContinuousOn (intervalIBPWeight V f b c) (Icc b c) :=
    fun _ hx ↦ (hw_d hx).continuousAt.continuousWithinAt
  ⟨contOn_rho b c (hV.continuousOn.mono hsub), hh, hw, (hh.add ((contOn_deriv hU
    (hV.of_le one_le_two)).mono hsub |>.mul hw)).congr fun _ hx ↦ (hw_d hx).deriv,
    (contOn_deriv hU hf).mono hsub, (contOn_deriv hU fun _ hy ↦ (contDiffAt_deriv 1 2
      (by norm_num) hU hV hy).contDiffWithinAt).mono hsub⟩

/-- First IBP identity $\int_b^c h^2 \rho = \int_b^c ((w')^2 + V'' w^2) \rho$. -/
theorem intervalIBP_energy_identity {U : Set ℝ} {V f : ℝ → ℝ} {b c : ℝ}
    (hbc : b < c) (hU : IsOpen U) (hsub : Icc b c ⊆ U) (hV : ContDiffOn ℝ 2 V U)
    (hf : ContDiffOn ℝ 1 f U) :
    ∫ x in b..c, intervalCentered V f b c x ^ 2 * intervalGibbsDensity V b c x =
      ∫ x in b..c, (deriv (intervalIBPWeight V f b c) x ^ 2 +
        deriv (deriv V) x * intervalIBPWeight V f b c x ^ 2) * intervalGibbsDensity V b c x := by
  let w := intervalIBPWeight V f b c; let h := intervalCentered V f b c
  let ρ := intervalGibbsDensity V b c
  obtain ⟨hρ_c, hh_c, hw_c, hw'_c, _, hV''_c⟩ := ibp_setup hbc hU hsub hV hf
  let Q : ℝ → ℝ := fun x ↦ (deriv w x ^ 2 + deriv (deriv V) x * w x ^ 2 - h x ^ 2) * ρ x
  have hQ_int : IntervalIntegrable Q volume b c := contOn_int hbc.le
    ((((hw'_c.pow 2).add (hV''_c.mul (hw_c.pow 2))).sub (hh_c.pow 2)).mul hρ_c)
  have hh2_int : IntervalIntegrable (fun x ↦ h x ^ 2 * ρ x) volume b c :=
    contOn_int hbc.le ((hh_c.pow 2).mul hρ_c)
  have hQ_zero : ∫ x in b..c, Q x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ w x ^ 2 * deriv V x * ρ x)
      (fun x hx ↦ let u := uIcc_of_le hbc.le ▸ hx
        let d := hasDerivAt_intervalIBPWeight hbc hU hsub hV hf u
        (((d.pow 2).mul ((contDiffAt_deriv 1 2 (by norm_num) hU hV (hsub u)).differentiableAt
          one_ne_zero).hasDerivAt).mul (hasDerivAt_rho hU hsub hV u)).congr_deriv
          (by dsimp only [Q, Pi.mul_apply, Pi.pow_apply, w, h]; rw [d.deriv]; ring)) hQ_int]
    dsimp only [w]; rw [intervalIBPWeight_left, intervalIBPWeight_right hbc
      (hV.continuousOn.mono hsub) (hf.continuousOn.mono hsub)]; ring
  rw [← add_zero (∫ x in b..c, h x ^ 2 * ρ x), ← hQ_zero,
    ← intervalIntegral.integral_add hh2_int hQ_int]
  exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [Q]; ring

/-- Second IBP identity $\int_b^c h^2 \rho = -\int_b^c f' w \rho$. -/
theorem intervalIBP_cross_identity {U : Set ℝ} {V f : ℝ → ℝ} {b c : ℝ}
    (hbc : b < c) (hU : IsOpen U) (hsub : Icc b c ⊆ U) (hV : ContDiffOn ℝ 2 V U)
    (hf : ContDiffOn ℝ 1 f U) :
    ∫ x in b..c, intervalCentered V f b c x ^ 2 * intervalGibbsDensity V b c x =
      -∫ x in b..c, deriv f x * intervalIBPWeight V f b c x * intervalGibbsDensity V b c x := by
  let w := intervalIBPWeight V f b c; let h := intervalCentered V f b c
  let ρ := intervalGibbsDensity V b c
  obtain ⟨hρ_c, hh_c, _, _, hf'_c, _⟩ := ibp_setup hbc hU hsub hV hf
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx ↦ (funext (intervalCentered_def V f b c) : h = _) ▸ ((hf.contDiffAt (hU.mem_nhds
      (hsub (uIcc_of_le hbc.le ▸ hx)))).differentiableAt one_ne_zero).hasDerivAt.sub_const _)
    (fun x hx ↦ hasDerivAt_ibpInt hU hsub hV hf (uIcc_of_le hbc.le ▸ hx))
    (contOn_int hbc.le hf'_c) (contOn_int hbc.le (hh_c.mul hρ_c))
  have hIw (x : ℝ) : (∫ s in b..x, h s * ρ s) = w x * ρ x := by
    dsimp only [w, h, ρ]; rw [intervalIBPWeight_def]
    field_simp [(intervalGibbsDensity_pos hbc (hV.continuousOn.mono hsub) x).ne']
  rw [show (fun x ↦ h x ^ 2 * ρ x) = fun x ↦ h x * (h x * ρ x) from funext fun _ ↦ by ring,
    hibp, integral_intervalCentered_mul_density_eq_zero hbc (hV.continuousOn.mono hsub)
      (hf.continuousOn.mono hsub), intervalIntegral.integral_same]
  dsimp only [h, ρ] at hIw ⊢; simp_rw [hIw, mul_assoc]; ring

/-- One-dimensional Brascamp–Lieb inequality on $[b, c]$ via weighted Cauchy–Schwarz. -/
theorem interval_brascampLieb_ibp {U : Set ℝ} {V f : ℝ → ℝ} {b c : ℝ}
    (hbc : b < c) (hU : IsOpen U) (hsub : Icc b c ⊆ U) (hV : ContDiffOn ℝ 2 V U)
    (hf : ContDiffOn ℝ 1 f U) (hV'' : ∀ x ∈ Icc b c, 0 < deriv (deriv V) x) :
    ∫ x in b..c, intervalCentered V f b c x ^ 2 * intervalGibbsDensity V b c x ≤
      ∫ x in b..c, deriv f x ^ 2 / deriv (deriv V) x * intervalGibbsDensity V b c x := by
  let w := intervalIBPWeight V f b c; let ρ := intervalGibbsDensity V b c
  obtain ⟨hρ_c, _, hw_c, hw'_c, hf'_c, hV''_c⟩ := ibp_setup hbc hU hsub hV hf
  have h1 : IntervalIntegrable (fun x ↦ deriv f x ^ 2 / deriv (deriv V) x * ρ x) volume b c :=
    contOn_int hbc.le (((hf'_c.pow 2).div hV''_c fun x hx ↦ (hV'' x hx).ne').mul hρ_c)
  have h2 : IntervalIntegrable (fun x ↦ 2 * (deriv f x * w x * ρ x)) volume b c :=
    contOn_int hbc.le (((hf'_c.mul hw_c).mul hρ_c).const_mul 2)
  have h3 : IntervalIntegrable
      (fun x ↦ (deriv w x ^ 2 + deriv (deriv V) x * w x ^ 2) * ρ x) volume b c :=
    contOn_int hbc.le (((hw'_c.pow 2).add (hV''_c.mul (hw_c.pow 2))).mul hρ_c)
  have h_nn : 0 ≤ (∫ x in b..c, deriv f x ^ 2 / deriv (deriv V) x * ρ x) +
      2 * (∫ x in b..c, deriv f x * w x * ρ x) +
      ∫ x in b..c, (deriv w x ^ 2 + deriv (deriv V) x * w x ^ 2) * ρ x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2,
      ← intervalIntegral.integral_add (h1.add h2) h3]
    refine intervalIntegral.integral_nonneg hbc.le fun x hx ↦ ?_
    have hp := hV'' x hx; have hρ := (intervalGibbsDensity_pos hbc (hV.continuousOn.mono hsub) x).le
    refine (add_nonneg (mul_nonneg (sq_nonneg (deriv f x / Real.sqrt (deriv (deriv V) x) +
      Real.sqrt (deriv (deriv V) x) * w x)) hρ) (mul_nonneg (sq_nonneg (deriv w x)) hρ)).trans_eq
      ?_
    field_simp [(Real.sqrt_pos.mpr hp).ne', hp.ne']; rw [Real.sq_sqrt hp.le]; ring
  linarith [intervalIBP_cross_identity hbc hU hsub hV hf,
    intervalIBP_energy_identity hbc hU hsub hV hf]

private lemma carre_real_eq_div {V f : ℝ → ℝ} {x : ℝ} (hV'' : 0 < deriv (deriv V) x) :
    potentialCarreDuChamp V f f x = deriv f x ^ 2 / deriv (deriv V) x := by
  have hHess : potentialHessian V x = (deriv (deriv V) x) • LinearMap.id := by
    ext; rw [potentialHessian_apply, show gradient V = deriv V from funext fun _ ↦
      gradient_eq_deriv', fderiv_apply_one_eq_deriv]; simp
  have hinj : Function.Injective (potentialHessian V x) := fun _ _ huv ↦
    mul_left_cancel₀ hV''.ne' (by simpa [hHess] using huv)
  have hinv : potentialHessianInv V x 1 = (deriv (deriv V) x)⁻¹ := mul_left_cancel₀ hV''.ne'
    (by simpa [hHess, mul_inv_cancel₀ hV''.ne'] using
      LinearMap.congr_fun (potentialHessian_comp_potentialHessianInv hinj) 1)
  rw [potentialCarreDuChamp_def, gradient_eq_deriv',
    show (deriv f x : ℝ) = deriv f x • (1 : ℝ) by simp, map_smul, hinv, smul_eq_mul, smul_eq_mul,
    mul_one, RCLike.inner_apply, conj_trivial]; ring
private lemma gibbs_expect_eq (V : ℝ → ℝ) {b c : ℝ} (hbc : b ≤ c) (g : ℝ → ℝ) :
    (convexGibbsPartition (Icc b c) V)⁻¹ * ∫ x in Icc b c, Real.exp (-V x) * g x =
      ∫ x in b..c, g x * intervalGibbsDensity V b c x := by
  rw [intervalIntegral.integral_of_le hbc, ← integral_Icc_eq_integral_Ioc (μ := volume),
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by
    rw [intervalGibbsDensity_eq_div_convexGibbsPartition V hbc x, div_eq_inv_mul]; ring

/-- Variance Brascamp–Lieb inequality for `convexGibbsMeasure (Icc b c) V` via 1D IBP. -/
theorem variance_convexGibbsMeasure_Icc_le {U : Set ℝ} {V f : ℝ → ℝ} {b c : ℝ}
    (hbc : b < c) (hU : IsOpen U) (hsub : Icc b c ⊆ U) (hV : ContDiffOn ℝ 2 V U)
    (hf : ContDiffOn ℝ 1 f U) (hV'' : ∀ x ∈ Icc b c, 0 < deriv (deriv V) x) :
    variance f (convexGibbsMeasure (Icc b c) V) ≤
      ∫ x, potentialCarreDuChamp V f f x ∂(convexGibbsMeasure (Icc b c) V) := by
  have hV_c := hV.continuousOn.mono hsub; have hf_c := hf.continuousOn.mono hsub
  have hvol : 0 < volume (Icc b c) := by rw [Real.volume_Icc, ENNReal.ofReal_pos]; linarith
  have := isProbabilityMeasure_convexGibbsMeasure isCompact_Icc measurableSet_Icc hvol hV_c
  have hf2 := memLp_convexGibbsMeasure_of_continuousOn isCompact_Icc measurableSet_Icc hvol
    hV_c hf_c
  set μ := convexGibbsMeasure (Icc b c) V; let ρ := intervalGibbsDensity V b c
  have hm_eq : (∫ s, f s ∂μ) = ∫ s in b..c, f s * ρ s :=
    (integral_convexGibbsMeasure measurableSet_Icc hV_c f).trans (gibbs_expect_eq V hbc.le f)
  have hvar : variance f μ = ∫ x in b..c, intervalCentered V f b c x ^ 2 * ρ x := by
    rw [variance_eq_integral hf2.aemeasurable, integral_convexGibbsMeasure measurableSet_Icc hV_c,
      gibbs_expect_eq V hbc.le]; simp_rw [hm_eq, intervalCentered_def]; rfl
  have hrhs : ∫ x, potentialCarreDuChamp V f f x ∂μ =
      ∫ x in b..c, deriv f x ^ 2 / deriv (deriv V) x * ρ x :=
    (integral_convexGibbsMeasure measurableSet_Icc hV_c _).trans ((gibbs_expect_eq V hbc.le
      _).trans (intervalIntegral.integral_congr fun x hx ↦
        congrArg (· * ρ x) (carre_real_eq_div (hV'' x (uIcc_of_le hbc.le ▸ hx)))))
  rw [hvar, hrhs]; exact interval_brascampLieb_ibp hbc hU hsub hV hf hV''

end OneDimIBP

/-! ### 3. Multidimensional Brascamp–Lieb on Compact Convex Bodies -/

section MultidimensionalBL

section InnerProductSpaceBL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma contDiffAt_grad2 {φ : E → ℝ} {y : E} (hφ : ContDiffAt ℝ 2 φ y) :
    ContDiffAt ℝ 1 (gradient φ) y :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp y (hφ.fderiv_right (by norm_num))
private lemma inner_hessian_eq_fderiv2 {ψ : E → ℝ} {y : E} (hψ : ContDiffAt ℝ 2 ψ y) (u v : E) :
    ⟪potentialHessian ψ y u, v⟫ = fderiv ℝ (fderiv ℝ ψ) y u v := by
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  have hgrad : HasFDerivAt (gradient ψ) (L.comp (fderiv ℝ (fderiv ℝ ψ) y)) y := L.hasFDerivAt.comp
    y ((hψ.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [potentialHessian_apply, hgrad.fderiv, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ ψ) y u), v⟫ = _
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
private lemma hessian_isSymm_at {ψ : E → ℝ} {y : E} (hψ : ContDiffAt ℝ 2 ψ y) :
    (potentialHessian ψ y).IsSymmetric := fun u v ↦ by
  rw [inner_hessian_eq_fderiv2 hψ, real_inner_comm, inner_hessian_eq_fderiv2 hψ]
  exact hψ.isSymmSndFDerivAt (by simp) u v
private lemma hessian_inv_apply {ψ : E → ℝ} {y : E}
    (hinj : Function.Injective (potentialHessian ψ y)) (v : E) :
    potentialHessian ψ y (potentialHessianInv ψ y v) = v :=
  LinearMap.congr_fun (potentialHessian_comp_potentialHessianInv hinj) v
private lemma carre_self_nonneg_at {ψ : E → ℝ} {y : E} (hψ : ContDiffAt ℝ 2 ψ y)
    (hpd : ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian ψ y v, v⟫) (g : E → ℝ) :
    0 ≤ potentialCarreDuChamp ψ g g y := by
  set w := potentialHessianInv ψ y (gradient g y); rw [potentialCarreDuChamp_def]
  change 0 ≤ ⟪w, gradient g y⟫; rcases eq_or_ne w 0 with hw | hw; · simp [hw]
  exact (hpd w hw).le.trans_eq ((hessian_isSymm_at hψ w w).trans
    (by rw [hessian_inv_apply (injective_potentialHessian_of_pos hpd) (gradient g y)]))
private lemma contOn_fderiv_grad {U : Set E} {φ : E → ℝ} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 φ U) : ContinuousOn (fderiv ℝ (gradient φ)) U := fun _ hy ↦
  ((contDiffAt_grad2 (hφ.contDiffAt (hU.mem_nhds hy))).fderiv_right (m := 0)
    (by norm_num)).continuousAt.continuousWithinAt
private lemma contOn_grad {U : Set E} {φ : E → ℝ} (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) :
    ContinuousOn (gradient φ) U := fun _ hy ↦
  (contDiffAt_grad2 (hφ.contDiffAt (hU.mem_nhds hy))).continuousAt.continuousWithinAt
private lemma contOn_carre {K U : Set E} {V f : E → ℝ} (hU : IsOpen U) (hKU : K ⊆ U)
    (hV : ContDiffOn ℝ 2 V U) (hf : ContDiffOn ℝ 2 f U)
    (hinj : ∀ y ∈ K, Function.Injective (potentialHessian V y)) :
    ContinuousOn (potentialCarreDuChamp V f f) K := by
  let uAt (y : E) (hy : y ∈ K) : (E →L[ℝ] E)ˣ :=
    ⟨fderiv ℝ (gradient V) y, (potentialHessianInv V y).toContinuousLinearMap,
      ContinuousLinearMap.ext fun v ↦ (potentialHessian_apply V y _ ▸ hessian_inv_apply (hinj y hy)
        v : (fderiv ℝ (gradient V) y) (potentialHessianInv V y v) = v),
      ContinuousLinearMap.ext fun v ↦ (potentialHessian_apply V y _ ▸ LinearMap.congr_fun
        (potentialHessianInv_comp_potentialHessian (hinj y hy)) v :
          potentialHessianInv V y (fderiv ℝ (gradient V) y v) = v)⟩
  have hinv : ContinuousOn (fun y ↦ Ring.inverse (fderiv ℝ (gradient V) y)) K := fun y hy ↦
    (NormedRing.inverse_continuousAt (uAt y hy)).tendsto.comp ((contOn_fderiv_grad hU hV).mono
      hKU y hy)
  refine ((hinv.clm_apply ((contOn_grad hU hf).mono hKU)).inner ((contOn_grad hU hf).mono
    hKU)).congr fun y hy ↦ ?_
  dsimp only; rw [potentialCarreDuChamp_def, show fderiv ℝ (gradient V) y = ↑(uAt y hy) from rfl,
    Ring.inverse_unit (uAt y hy)]; rfl
private lemma exists_uniform_hessian_lb {K U : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U) {V : E → ℝ} (hV : ContDiffOn ℝ 2 V U)
    (hpd : ∀ y ∈ K, ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian V y v, v⟫) :
    ∃ δ > 0, ∀ y ∈ K, ∀ v : E, δ * ‖v‖ ^ 2 ≤ ⟪potentialHessian V y v, v⟫ := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨1, one_pos, fun _ _ v ↦ by rw [Subsingleton.elim v 0]; simp⟩
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hcont : ContinuousOn (fun p : E × E ↦ ⟪fderiv ℝ (gradient V) p.1 p.2, p.2⟫)
      (K ×ˢ Metric.sphere (0 : E) 1) :=
    ((((contOn_fderiv_grad hU hV).mono hKU).comp (continuousOn_fst : ContinuousOn Prod.fst
      (K ×ˢ Metric.sphere (0 : E) 1)) fun _ hp ↦ hp.1).clm_apply continuousOn_snd).inner
      (𝕜 := ℝ) continuousOn_snd
  obtain ⟨⟨y₁, v₁⟩, hy₁, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_isMinOn
    ⟨(x₀, ‖v₀‖⁻¹ • v₀), hx₀, by simp [norm_smul, hv₀]⟩ hcont
  refine ⟨⟪potentialHessian V y₁ v₁, v₁⟫, hpd y₁ hy₁.1 v₁ fun h0 ↦ by simpa [h0] using hy₁.2,
    fun y hy v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv; · simp
  have h0 : ⟪fderiv ℝ (gradient V) y₁ v₁, v₁⟫ ≤ ⟪fderiv ℝ (gradient V) y (‖v‖⁻¹ • v),
      ‖v‖⁻¹ • v⟫ := @hmin (y, ‖v‖⁻¹ • v) ⟨hy, by simp [norm_smul, hv]⟩
  simp only [← potentialHessian_apply, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real] at h0
  have hmul := mul_le_mul_of_nonneg_right h0 (sq_nonneg ‖v‖)
  rwa [show ‖v‖⁻¹ * (‖v‖⁻¹ * ⟪potentialHessian V y v, v⟫) * ‖v‖ ^ 2 = ⟪potentialHessian V y v, v⟫
    by field_simp [norm_ne_zero_iff.mpr hv]] at hmul
omit [FiniteDimensional ℝ E] in
private lemma mem_convex_seg_abs {K : Set E} (hK : Convex ℝ K) {x y : E} (hx : x ∈ K)
    (hy : y ∈ K) {s : ℝ} (hs : |s| ≤ 1 / 2) :
    ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) + s • (x - y) ∈ K :=
  (show ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) + s • (x - y) = (1 / 2 + s) • x + (1 / 2 - s) • y
    by module) ▸ hK hx hy (by linarith [(abs_le.mp hs).1]) (by linarith [(abs_le.mp hs).2])
      (by ring)
private lemma midpoint_sub_ge {K U : Set E} (hK : Convex ℝ K) (hU : IsOpen U) (hKU : K ⊆ U)
    {φ : E → ℝ} (hφ : ContDiffOn ℝ 2 φ U) {x y : E} (hx : x ∈ K) (hy : y ∈ K) {m : ℝ}
    (hm : ∀ s : ℝ, |s| ≤ 1 / 2 → m ≤ ⟪potentialHessian φ
      (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) + s • (x - y)) (x - y), x - y⟫) :
    m / 8 ≤ (φ x + φ y) / 2 - φ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y; set h := x - y
  let ψ : ℝ → ℝ := fun s ↦ φ (z + s • h) - (m / 2) * s ^ 2
  let ψ' : ℝ → ℝ := fun s ↦ ⟪gradient φ (z + s • h), h⟫ - m * s
  have hd : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt ψ (ψ' t) t ∧
      HasDerivAt ψ' (⟪potentialHessian φ (z + t • h) h, h⟫ - m) t := fun t ht ↦ by
    have hφt := hφ.contDiffAt (hU.mem_nhds (hKU (mem_convex_seg_abs hK hx hy (abs_le.mpr ht))))
    have hlin : HasDerivAt (fun s : ℝ ↦ z + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add z
    have h1 := (hφt.differentiableAt two_ne_zero).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hlin
    have h2 : HasDerivAt (gradient φ ∘ fun s ↦ z + s • h) (potentialHessian φ (z + t • h) h) t :=
      (((contDiffAt_grad2 hφt).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
        hlin).congr_deriv (by simp [z, h, potentialHessian_apply])
    exact ⟨(h1.sub ((hasDerivAt_pow 2 t).const_mul (m / 2))).congr_deriv
        (by dsimp [ψ', z, h]; ring),
      ((h2.inner ℝ (hasDerivAt_const t h)).sub ((hasDerivAt_id t).const_mul m)).congr_deriv
        (by simp)⟩
  have hmid := (convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (-(1 / 2 : ℝ)) (1 / 2))
    (fun t ht ↦ (hd t ht).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).1.hasDerivWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).2.hasDerivWithinAt)
    (fun t ht ↦ sub_nonneg.mpr (hm t (abs_le.mpr (interior_subset ht))))).2
    (by norm_num : (1 / 2 : ℝ) ∈ Icc (-(1 / 2)) (1 / 2))
    (by norm_num : -(1 / 2 : ℝ) ∈ Icc (-(1 / 2)) (1 / 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num [ψ] at hmid
  rw [show z + (1 / 2 : ℝ) • h = x by simp only [z, h]; module,
    show z + -((1 / 2 : ℝ) • h) = y by simp only [z, h]; module] at hmid
  linarith
private lemma exists_midpoint_linear_approx_bound {K U : Set E} (hK : IsCompact K)
    (hK_conv : Convex ℝ K) (hne : K.Nonempty) (hU : IsOpen U) (hKU : K ⊆ U) {g : E → ℝ}
    (hg : ContDiffOn ℝ 2 g U) : ∃ L_g ≥ 0, ∀ x ∈ K, ∀ y ∈ K,
      |g x - g y - ⟪gradient g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y), x - y⟫| ≤
        L_g * ‖x - y‖ ^ 2 := by
  obtain ⟨w₀, _, hw₀⟩ := hK.exists_isMaxOn hne ((contOn_fderiv_grad hU hg).mono hKU).norm
  set L_g := max ‖fderiv ℝ (gradient g) w₀‖ 0
  have hgl : ∀ u ∈ K, ∀ v ∈ K, ‖gradient g u - gradient g v‖ ≤ L_g * ‖u - v‖ := fun u hu v hv ↦
    hK_conv.norm_image_sub_le_of_norm_fderiv_le (fun w hw ↦ (contDiffAt_grad2 (hg.contDiffAt
      (hU.mem_nhds (hKU hw)))).differentiableAt one_ne_zero)
      (fun w hw ↦ (hw₀ hw).trans (le_max_left _ 0)) hv hu
  refine ⟨L_g, le_max_right _ 0, fun x hx y hy ↦ ?_⟩
  set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y; let ψ : E → ℝ := fun u ↦ g u - ⟪gradient g z, u⟫
  have hψ_d : ∀ w ∈ K, HasFDerivAt ψ ((InnerProductSpace.toDual ℝ E)
      (gradient g w - gradient g z)) w := fun w hw ↦ (map_sub (InnerProductSpace.toDual ℝ E) _
        _).symm ▸ ((hg.contDiffAt (hU.mem_nhds (hKU hw))).differentiableAt
          two_ne_zero).hasGradientAt.hasFDerivAt.sub
          (InnerProductSpace.toDual ℝ E (gradient g z)).hasFDerivAt
  have hmvt := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le (f := ψ)
    (C := L_g * ((1 / 2) * ‖x - y‖)) (fun w hw ↦ (hψ_d w (hK_conv.segment_subset hy hx
      hw)).differentiableAt) (fun w hw ↦ by
        have hwK := hK_conv.segment_subset hy hx hw
        rw [(hψ_d w hwK).fderiv, LinearIsometryEquiv.norm_map]; rw [segment_eq_image] at hw
        rcases hw with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine (hgl _ hwK z (hK_conv hx hy (by norm_num) (by norm_num) (by norm_num))).trans ?_
        rw [show ((1 - t) • y + t • x) - z = (t - 1 / 2) • (x - y) by dsimp only [z]; module,
          norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith, by linarith⟩) (norm_nonneg _)) (le_max_right _ 0))
    (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  rw [show ψ x - ψ y = g x - g y - ⟪gradient g z, x - y⟫ by dsimp [ψ]; rw [inner_sub_right]; ring,
    Real.norm_eq_abs] at hmvt
  nlinarith [le_max_right ‖fderiv ℝ (gradient g) w₀‖ 0, sq_nonneg ‖x - y‖]
private lemma pointwise_prekopa_bound {K U : Set E} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (hne : K.Nonempty) (hU : IsOpen U) (hKU : K ⊆ U) {V f : E → ℝ} (hV : ContDiffOn ℝ 2 V U)
    (hpd : ∀ y ∈ K, ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian V y v, v⟫)
    (hf : ContDiffOn ℝ 2 f U) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ x ∈ K, ∀ y ∈ K,
      (ε / 2) * (f x - f y) - ((V x + V y) / 2 - V ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) ≤
        (ε ^ 2 / (2 * (1 - 2 * η))) *
          potentialCarreDuChamp V f f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  obtain ⟨δ, hδ, hδ_le⟩ := exists_uniform_hessian_lb hK hne hU hKU hV hpd
  obtain ⟨M₀, _, hM₀⟩ := hK.exists_isMaxOn hne (hf.continuousOn.mono hKU).norm
  set M_f := max ‖f M₀‖ 0
  have hf_bdd (u : E) (hu : u ∈ K) : |f u| ≤ M_f :=
    ((Real.norm_eq_abs _).symm.trans_le (hM₀ hu)).trans (le_max_left _ 0)
  obtain ⟨L_f, hLf_nn, hf_lin⟩ := exists_midpoint_linear_approx_bound hK hK_conv hne hU hKU hf
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous ((contOn_fderiv_grad hU hV).mono hKU))
    (η * δ) (mul_pos hη0 hδ)
  set ρ := min ρ₀ 1; have hρ_pos : 0 < ρ := lt_min hρ₀_pos one_pos
  refine ⟨min ((δ * ρ ^ 2) / (8 * (M_f + 1))) ((η * δ) / (4 * (L_f + 1))), by positivity,
    fun ε hε_pos hε_lt x hx y hy ↦ ?_⟩
  set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y; set h := x - y
  have hz_mem : z ∈ K := hK_conv hx hy (by norm_num) (by norm_num) (by norm_num)
  have h12η : 0 < 1 - 2 * η := by linarith
  by_cases hdist : ρ ≤ ‖h‖
  · have := (lt_div_iff₀ (by positivity : 0 < 8 * (M_f + 1))).mp (hε_lt.trans_le (min_le_left _ _))
    nlinarith [midpoint_sub_ge hK_conv hU hKU hV hx hy (m := δ * ‖h‖ ^ 2) fun s hs ↦
      hδ_le _ (mem_convex_seg_abs hK_conv hx hy hs) h,
      mul_nonneg (show 0 ≤ ε ^ 2 / (2 * (1 - 2 * η)) by positivity)
        (carre_self_nonneg_at (hV.contDiffAt (hU.mem_nhds (hKU hz_mem))) (hpd z hz_mem) f),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hdist 2) (by positivity : 0 ≤ δ / 8),
      (abs_le.mp (hf_bdd x hx)).2, (abs_le.mp (hf_bdd y hy)).1, hε_pos, le_max_right ‖f M₀‖ 0]
  · push Not at hdist
    have hloc : ((1 - η) / 8) * ⟪potentialHessian V z h, h⟫ ≤ (V x + V y) / 2 - V z := by
      have hm := midpoint_sub_ge hK_conv hU hKU hV hx hy
        (m := (1 - η) * ⟪potentialHessian V z h, h⟫) fun s hs ↦ by
          have hop := hρ₀ (z + s • h) (mem_convex_seg_abs hK_conv hx hy hs) z hz_mem (by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
            exact ((mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans_lt
              (by nlinarith [hdist])).trans_le (min_le_left ρ₀ 1))
          rw [dist_eq_norm] at hop
          have hdiff : |⟪potentialHessian V (z + s • h) h, h⟫ - ⟪potentialHessian V z h, h⟫| ≤
              η * δ * ‖h‖ ^ 2 := by
            rw [show ⟪potentialHessian V (z + s • h) h, h⟫ - ⟪potentialHessian V z h, h⟫ =
              ⟪(fderiv ℝ (gradient V) (z + s • h) - fderiv ℝ (gradient V) z) h, h⟫ by
                simp [inner_sub_left], ← Real.norm_eq_abs]
            exact ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
              (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg h))).trans
              (by nlinarith [mul_le_mul_of_nonneg_right hop.le (sq_nonneg ‖h‖)])
          dsimp only [h] at hdiff ⊢
          nlinarith [hδ_le z hz_mem (x - y), (abs_sub_le_iff.mp hdiff).2, hη0]
      dsimp only [z] at hm; linarith
    have := (lt_div_iff₀ (by positivity : 0 < 4 * (L_f + 1))).mp (hε_lt.trans_le (min_le_right _ _))
    have hf_step : (ε / 2) * (f x - f y) ≤
        (ε / 2) * ⟪gradient f z, h⟫ + (η / 8) * ⟪potentialHessian V z h, h⟫ := by
      have := (abs_sub_le_iff.mp (hf_lin x hx y hy)).1; have := hδ_le z hz_mem h
      have : (ε * L_f) / 2 ≤ (η / 8) * δ := by nlinarith [hε_pos, hLf_nn]
      nlinarith [hε_pos, sq_nonneg ‖h‖]
    let A := potentialHessian V z; let Ainv := potentialHessianInv V z; let u := gradient f z
    have hAAinv : A (Ainv u) = u :=
      hessian_inv_apply (injective_potentialHessian_of_pos (hpd z hz_mem)) u
    have hAhAinv : ⟪A h, Ainv u⟫ = ⟪u, h⟫ := by
      rw [hessian_isSymm_at (hV.contDiffAt (hU.mem_nhds (hKU hz_mem))) h (Ainv u), hAAinv,
        real_inner_comm]
    set w := h - (2 * ε / (1 - 2 * η)) • Ainv u
    have hw_nn : 0 ≤ ((1 - 2 * η) / 8) * ⟪A w, w⟫ := mul_nonneg (by positivity)
      (by rcases eq_or_ne w 0 with hw0 | hw <;> [simp [hw0]; exact (hpd z hz_mem w hw).le])
    have hexp_sq : ((1 - 2 * η) / 8) * ⟪A w, w⟫ = ((1 - 2 * η) / 8) * ⟪A h, h⟫ -
        (ε / 2) * ⟪u, h⟫ + (ε ^ 2 / (2 * (1 - 2 * η))) * potentialCarreDuChamp V f f z := by
      simp only [w, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, hAAinv, hAhAinv,
        show ⟪u, Ainv u⟫ = potentialCarreDuChamp V f f z by
          rw [potentialCarreDuChamp_def, real_inner_comm]]
      field_simp [h12η.ne']; ring
    linarith [hf_step, hloc, hw_nn, hexp_sq]
private lemma exp_ge_quadratic_sub_cube {t : ℝ} (ht : |t| ≤ 1) :
    1 + t + t ^ 2 / 2 - |t| ^ 3 ≤ Real.exp t := by
  have hb := Real.exp_bound ht (n := 3) (by norm_num)
  rw [show (∑ m ∈ Finset.range 3, t ^ m / (m.factorial : ℝ)) = 1 + t + t ^ 2 / 2 by
    simp [Finset.sum_range_succ, Nat.factorial]] at hb
  nlinarith [(abs_sub_le_iff.mp hb).2, mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial] :
    ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℕ)) ≤ 1) (pow_nonneg (abs_nonneg t) 3)]
private lemma mul_quad_int_eq [MeasurableSpace E] [BorelSpace E] {K : Set E} {w g₁ g₂ : E → ℝ}
    (hw : IntegrableOn w K volume) (hwg₁ : IntegrableOn (fun x ↦ w x * g₁ x) K volume)
    (hwg₂ : IntegrableOn (fun x ↦ w x * g₂ x) K volume) (a b d : ℝ) :
    IntegrableOn (fun x ↦ w x * (1 + a * g₁ x + b * g₂ x + d)) K volume ∧
    ∫ x in K, w x * (1 + a * g₁ x + b * g₂ x + d) = (1 + d) * (∫ x in K, w x) +
      a * (∫ x in K, w x * g₁ x) + b * (∫ x in K, w x * g₂ x) := by
  have h : (fun x ↦ w x * (1 + a * g₁ x + b * g₂ x + d)) =
      fun x ↦ (1 + d) * w x + (a * (w x * g₁ x) + b * (w x * g₂ x)) := funext fun _ ↦ by ring
  have h1 : IntegrableOn (fun x ↦ (1 + d) * w x) K volume := hw.const_mul (1 + d)
  have h2 : IntegrableOn (fun x ↦ a * (w x * g₁ x)) K volume := hwg₁.const_mul a
  have h3 : IntegrableOn (fun x ↦ b * (w x * g₂ x)) K volume := hwg₂.const_mul b
  have h23 : IntegrableOn (fun x ↦ a * (w x * g₁ x) + b * (w x * g₂ x)) K volume := h2.add h3
  exact ⟨h ▸ h1.add h23, by rw [h, integral_add h1 h23, integral_add h2 h3,
    integral_const_mul, integral_const_mul, integral_const_mul, add_assoc]⟩
private lemma prekopa_compact_sq_le [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsCompact K) (hK_conv : Convex ℝ K) (hK_meas : MeasurableSet K)
    {g₁ g₂ g₃ : E → ℝ} (hg₁_c : ContinuousOn g₁ K) (hg₂_c : ContinuousOn g₂ K)
    (hg₃_c : ContinuousOn g₃ K) (hg₁_nn : ∀ x, 0 ≤ g₁ x) (hg₂_nn : ∀ y, 0 ≤ g₂ y)
    (hg₃_nn : ∀ z, 0 ≤ g₃ z) (hpw : ∀ x ∈ K, ∀ y ∈ K,
      g₁ x ^ (1 / 2 : ℝ) * g₂ y ^ (1 / 2 : ℝ) ≤ g₃ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) :
    (∫ x in K, g₁ x) * (∫ y in K, g₂ y) ≤ (∫ z in K, g₃ z) ^ 2 := by
  classical
  let G : (E → ℝ) → E → ℝ≥0∞ := fun φ ↦ K.piecewise (fun x ↦ ENNReal.ofReal (φ x)) 0
  have hG {φ : E → ℝ} {x : E} (hx : x ∈ K) :=
    Set.piecewise_eq_of_mem K (fun x ↦ ENNReal.ofReal (φ x)) (0 : E → ℝ≥0∞) hx
  have hm {φ : E → ℝ} (hφ : ContinuousOn φ K) : Measurable (G φ) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hφ).measurable_piecewise
      continuousOn_const hK_meas
  have hPL := (Measure.hasPrekopaLeindler_def (volume.restrict K) (1 / 2)).mp
    ((TauCeti.hasPrekopaLeindler_volume E (θ := 1 / 2) (by norm_num) (by norm_num)).restrict
      (by norm_num) (by norm_num) hK_meas hK_conv) (hm hg₁_c) (hm hg₂_c) (hm hg₃_c) fun x y ↦ by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · have hzK := hK_conv hx hy (by norm_num) (by norm_num) (by norm_num : (1/2 : ℝ) + 1/2 = 1)
      simp only [G, hG hx, hG hy, hG hzK,
        ENNReal.ofReal_rpow_of_nonneg (hg₁_nn x) (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_rpow_of_nonneg (hg₂_nn y) (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hg₁_nn x) _)]
      exact ENNReal.ofReal_le_ofReal (hpw x hx y hy)
    all_goals simp [G, hx, hy, ENNReal.zero_rpow_of_pos]
  have hlint {φ : E → ℝ} (hφc : ContinuousOn φ K) (hφnn : ∀ x, 0 ≤ φ x) :
      (∫⁻ x in K, G φ x) = ENNReal.ofReal (∫ x in K, φ x) := by
    rw [setLIntegral_congr_fun hK_meas fun _ hx ↦ hG hx,
      ← ofReal_integral_eq_lintegral_ofReal (hφc.integrableOn_compact hK) (ae_of_all _ hφnn)]
  set I₁ := ∫ x in K, g₁ x; set I₂ := ∫ y in K, g₂ y
  have hI₁ : 0 ≤ I₁ := setIntegral_nonneg hK_meas fun _ _ ↦ hg₁_nn _
  have hI₂ : 0 ≤ I₂ := setIntegral_nonneg hK_meas fun _ _ ↦ hg₂_nn _
  rw [hlint hg₁_c hg₁_nn, hlint hg₂_c hg₂_nn, hlint hg₃_c hg₃_nn,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg hI₁ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hI₂ (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hI₁ _),
    ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hK_meas fun _ _ ↦ hg₃_nn _)] at hPL
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hI₁ _)
    (Real.rpow_nonneg hI₂ _)) hPL 2
  have hp (a : ℝ) (ha : 0 ≤ a) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  rwa [mul_pow, hp I₁ hI₁, hp I₂ hI₂] at hsq
/-- Multidimensional convex-domain Brascamp–Lieb variance inequality on compact convex bodies
`K ⊆ U`, proved directly via Bobkov–Ledoux Prékopa–Leindler on `volume.restrict K`. -/
theorem variance_convexGibbsMeasure_le [MeasurableSpace E] [BorelSpace E]
    {K U : Set E} (hK : IsCompact K) (hK_conv : Convex ℝ K) (hvol : 0 < volume K)
    (hU : IsOpen U) (hKU : K ⊆ U) {V f : E → ℝ} (hV : ContDiffOn ℝ 2 V U)
    (hpd : ∀ y ∈ K, ∀ v : E, v ≠ 0 → 0 < ⟪potentialHessian V y v, v⟫)
    (hf : ContDiffOn ℝ 2 f U) :
    variance f (convexGibbsMeasure K V) ≤
      ∫ y, potentialCarreDuChamp V f f y ∂(convexGibbsMeasure K V) := by
  have hK_meas := hK.isClosed.measurableSet; have hne := nonempty_of_volume_pos hvol
  have hV_c := hV.continuousOn.mono hKU; have hf_c := hf.continuousOn.mono hKU
  have hZpos := convexGibbsPartition_pos hK hK_meas hvol hV_c
  have := isProbabilityMeasure_convexGibbsMeasure hK hK_meas hvol hV_c
  have hf2 := memLp_convexGibbsMeasure_of_continuousOn hK hK_meas hvol hV_c hf_c
  set μ := convexGibbsMeasure K V; set m := ∫ z, f z ∂μ
  let g : E → ℝ := fun y ↦ f y - m
  have hg : ContDiffOn ℝ 2 g U := hf.sub contDiffOn_const
  have hg_c : ContinuousOn g K := hg.continuousOn.mono hKU
  have hgrad_g : gradient g = gradient f := funext fun y ↦ (InnerProductSpace.toDual ℝ E).injective
    (by simp only [toDual_gradient, g, fderiv_sub_const])
  have hΓ_eq : potentialCarreDuChamp V g g = potentialCarreDuChamp V f f :=
    funext fun y ↦ by simp only [potentialCarreDuChamp_def, hgrad_g]
  set w : E → ℝ := fun y ↦ Real.exp (-V y); set Γ := potentialCarreDuChamp V f f
  have hw_c : ContinuousOn w K := Real.continuous_exp.comp_continuousOn hV_c.neg
  have hw_int := integrableOn_exp_neg_of_compact hK hV_c
  have hint {φ : E → ℝ} (hφ : ContinuousOn φ K) : IntegrableOn (fun x ↦ w x * φ x) K volume :=
    (hw_c.mul hφ).integrableOn_compact hK
  obtain ⟨y_g, _, hy_g⟩ := hK.exists_isMaxOn hne hg_c.norm; set M_g := max ‖g y_g‖ 1
  have hg_bdd (y : E) (hy : y ∈ K) : |g y| ≤ M_g :=
    ((Real.norm_eq_abs _).symm.trans_le (hy_g hy)).trans (le_max_left _ 1)
  have hΓ_c := contOn_carre hU hKU hV hf fun y hy ↦ injective_potentialHessian_of_pos (hpd y hy)
  have hΓ_nn (y : E) (hy : y ∈ K) : 0 ≤ Γ y :=
    carre_self_nonneg_at (hV.contDiffAt (hU.mem_nhds (hKU hy))) (hpd y hy) f
  obtain ⟨y_Γ, _, hy_Γ⟩ := hK.exists_isMaxOn hne hΓ_c; set B_Γ := max (Γ y_Γ) 1
  have hΓ_bdd (y : E) (hy : y ∈ K) : Γ y ≤ B_Γ := (hy_Γ hy).trans (le_max_left _ 1)
  set Z := ∫ y in K, w y; set m₂ := ∫ y in K, w y * g y ^ 2; set G := ∫ y in K, w y * Γ y
  have hZ_nn : 0 ≤ Z := setIntegral_nonneg hK_meas fun _ _ ↦ Real.exp_nonneg _
  have hm₂_nn : 0 ≤ m₂ :=
    setIntegral_nonneg hK_meas fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hm₁ : ∫ y in K, w y * g y = 0 := by
    have hg0 : ∫ y, g y ∂μ = 0 := by
      rw [integral_sub (hf2.integrable one_le_two) (integrable_const m), integral_const,
        smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, sub_self]
    have hi := integral_convexGibbsMeasure hK_meas hV_c g
    rw [show convexGibbsMeasure K V = μ from rfl, hg0] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (inv_ne_zero hZpos.ne')
  have h_eta : ∀ η ∈ Ioo (0 : ℝ) (1 / 4), m₂ ≤ (1 - 2 * η)⁻¹ * G := by
    rintro η ⟨hη0, hη1⟩; have h12η : 0 < 1 - 2 * η := by linarith
    set c := (2 * (1 - 2 * η))⁻¹
    obtain ⟨ε₀, _, hpw⟩ := pointwise_prekopa_bound hK hK_conv hne hU hKU hV hpd hg hη0 hη1
    set ε₁ := min ε₀ (min M_g⁻¹ (Real.sqrt (c * B_Γ)⁻¹))
    have h_eps : ∀ ε ∈ Ioo (0 : ℝ) ε₁,
        (1 / 2 : ℝ) * m₂ - ε * (M_g ^ 3 * Z) ≤ c * G + ε ^ 2 * (c ^ 2 * B_Γ ^ 2 * Z) := by
      rintro ε ⟨hε_pos, hε_lt⟩
      have hεM : ε * M_g ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (hε_lt.le.trans ((min_le_right _ _).trans
          (min_le_left _ _))) (by positivity : 0 ≤ M_g)
        rwa [inv_mul_cancel₀ (by positivity : M_g ≠ 0)] at this
      have hεB : c * ε ^ 2 * B_Γ ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hε_pos.le (hε_lt.le.trans
          ((min_le_right _ _).trans (min_le_right _ _))) 2).trans_eq
            (Real.sq_sqrt (by positivity))) (by positivity : 0 ≤ c * B_Γ)
        rw [inv_mul_cancel₀ (by positivity : c * B_Γ ≠ 0)] at h1
        exact (show c * ε ^ 2 * B_Γ = ε ^ 2 * (c * B_Γ) by ring).trans_le h1
      have hcg (a : ℝ) {φ : E → ℝ} (hφ : ContinuousOn φ K) :
          ContinuousOn (fun x ↦ w x * Real.exp (a * φ x)) K :=
        hw_c.mul (Real.continuous_exp.comp_continuousOn (hφ.const_mul a))
      have hI_sq := prekopa_compact_sq_le hK hK_conv hK_meas (hcg ε hg_c) (hcg (-ε) hg_c)
        (hcg (c * ε ^ 2) hΓ_c) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
        (fun _ ↦ by positivity) fun x hx y hy ↦ by
          dsimp only [w, Γ, c]; simp only [← Real.exp_add, ← Real.exp_mul]
          refine Real.exp_le_exp.mpr ?_
          have := hpw ε hε_pos (lt_of_lt_of_le hε_lt (min_le_left _ _)) x hx y hy
          rw [hΓ_eq, show (2 * (1 - 2 * η))⁻¹ * ε ^ 2 = ε ^ 2 / (2 * (1 - 2 * η)) by ring] at *
          linarith
      have hL_bound (σ : ℝ) (hσ : |σ| = 1) :
          Z + (ε ^ 2 / 2) * m₂ - ε ^ 3 * M_g ^ 3 * Z ≤
            ∫ x in K, w x * Real.exp ((σ * ε) * g x) := by
        have hmq := mul_quad_int_eq hw_int (hint hg_c) (hint (show ContinuousOn (fun x ↦ g x ^ 2) K
          from hg_c.pow 2)) (σ * ε) (ε ^ 2 / 2) (-(ε ^ 3 * M_g ^ 3))
        refine (hmq.2 ▸ setIntegral_mono_on hmq.1 ((hcg (σ * ε) hg_c).integrableOn_compact hK)
          hK_meas fun x hx ↦ mul_le_mul_of_nonneg_left (by
            have ha : |(σ * ε) * g x| = ε * |g x| := by
              rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hε_pos]
            have hs : ((σ * ε) * g x) ^ 2 = ε ^ 2 * g x ^ 2 := by
              rw [mul_pow, mul_pow, ← sq_abs σ, hσ, one_pow, one_mul]
            linarith [exp_ge_quadratic_sub_cube (ha ▸ (mul_le_mul_of_nonneg_left (hg_bdd x hx)
              hε_pos.le).trans hεM), show |(σ * ε) * g x| ^ 3 ≤ ε ^ 3 * M_g ^ 3 from
                (ha ▸ mul_pow ..) ▸ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
                  (hg_bdd x hx) 3) (by positivity)]) (Real.exp_nonneg _)).trans_eq' ?_
        rw [hm₁]; ring
      obtain hL₁ := hL_bound 1 (by norm_num); obtain hL₂ := hL_bound (-1) (by norm_num)
      simp only [one_mul, neg_one_mul] at hL₁ hL₂
      have hI₃_le : (∫ z in K, w z * Real.exp (c * ε ^ 2 * Γ z)) ≤
          Z + c * ε ^ 2 * G + c ^ 2 * ε ^ 4 * B_Γ ^ 2 * Z := by
        have hmq := mul_quad_int_eq hw_int (hint hΓ_c) (hint hΓ_c) (c * ε ^ 2) 0
          (c ^ 2 * ε ^ 4 * B_Γ ^ 2)
        refine (setIntegral_mono_on ((hcg (c * ε ^ 2) hΓ_c).integrableOn_compact hK) hmq.1 hK_meas
          fun z hz ↦ mul_le_mul_of_nonneg_left (by
            have ht : |c * ε ^ 2 * Γ z| ≤ 1 := (abs_of_nonneg (by
              have := hΓ_nn z hz; positivity : 0 ≤ c * ε ^ 2 * Γ z)).symm ▸
                (mul_le_mul_of_nonneg_left (hΓ_bdd z hz) (by positivity)).trans hεB
            nlinarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2,
              show (c * ε ^ 2 * Γ z) ^ 2 ≤ c ^ 2 * ε ^ 4 * B_Γ ^ 2 from (by ring :
                (c * ε ^ 2 * Γ z) ^ 2 = c ^ 2 * ε ^ 4 * Γ z ^ 2) ▸ mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (hΓ_nn z hz) (hΓ_bdd z hz) 2) (by positivity)])
            (Real.exp_nonneg _)).trans_eq (by rw [hmq.2]; ring)
      have hL_nn : 0 ≤ Z + (ε ^ 2 / 2) * m₂ - ε ^ 3 * M_g ^ 3 * Z := by
        nlinarith [pow_le_pow_left₀ (by positivity) hεM 3,
          show (ε * M_g) ^ 3 = ε ^ 3 * M_g ^ 3 by ring, sq_nonneg ε]
      have hsq : (Z + (ε ^ 2 / 2) * m₂ - ε ^ 3 * M_g ^ 3 * Z) ^ 2 ≤
          (Z + c * ε ^ 2 * G + c ^ 2 * ε ^ 4 * B_Γ ^ 2 * Z) ^ 2 := by
        rw [sq]; exact (mul_le_mul hL₁ hL₂ hL_nn (setIntegral_nonneg hK_meas fun _ _ ↦ by
          positivity)).trans (hI_sq.trans (pow_le_pow_left₀ (setIntegral_nonneg hK_meas fun _ _ ↦
            by positivity) hI₃_le 2))
      have hLR := le_of_pow_le_pow_left₀ two_ne_zero
        ((setIntegral_nonneg hK_meas fun _ _ ↦ by positivity).trans hI₃_le) hsq
      have hdiv := mul_le_mul_of_nonneg_left (show ε ^ 2 * ((1 / 2) * m₂ - ε * (M_g ^ 3 * Z)) ≤
          ε ^ 2 * (c * G + ε ^ 2 * (c ^ 2 * B_Γ ^ 2 * Z)) by linarith)
        (inv_nonneg.mpr (sq_nonneg ε))
      rwa [← mul_assoc (ε ^ 2)⁻¹, inv_mul_cancel₀ (sq_pos_of_pos hε_pos).ne', one_mul,
        ← mul_assoc (ε ^ 2)⁻¹, inv_mul_cancel₀ (sq_pos_of_pos hε_pos).ne', one_mul] at hdiv
    have h0 := le_of_tendsto_of_tendsto
      ((by fun_prop : Continuous fun ε : ℝ ↦ (1 / 2 : ℝ) * m₂ -
        ε * (M_g ^ 3 * Z)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      ((by fun_prop : Continuous fun ε : ℝ ↦ c * G +
        ε ^ 2 * (c ^ 2 * B_Γ ^ 2 * Z)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0)))
      (eventually_of_mem (Ioo_mem_nhdsGT (by positivity : 0 < ε₁)) h_eps)
    simp only [zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at h0
    have hc_eq : c = (1 / 2) * (1 - 2 * η)⁻¹ := by
      dsimp [c]; rw [mul_inv, one_div]
    rw [hc_eq] at h0; linarith
  have hmG : m₂ ≤ G := ge_of_tendsto (show Tendsto (fun η : ℝ ↦ (1 - 2 * η)⁻¹ * G) (𝓝[>] 0)
      (𝓝 G) by
    have hc : ContinuousAt (fun η : ℝ ↦ (1 - 2 * η)⁻¹ * G) 0 := by fun_prop (disch := norm_num)
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) h_eta)
  rw [variance_eq_integral hf2.aemeasurable,
    integral_convexGibbsMeasure hK_meas hV_c (fun y ↦ (f y - m) ^ 2),
    integral_convexGibbsMeasure hK_meas hV_c Γ]
  exact mul_le_mul_of_nonneg_left hmG (inv_nonneg.mpr hZpos.le)

end InnerProductSpaceBL

section CoordinateSpaceTransfer

private lemma fderiv_snd_comp_equiv {d : ℕ} {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {V : (Fin d → ℝ) → ℝ} (hV : ContDiffOn ℝ 2 V U) {y : EuclideanSpace ℝ (Fin d)}
    (hy : EuclideanSpace.equiv (Fin d) ℝ y ∈ U) (u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (V ∘ EuclideanSpace.equiv (Fin d) ℝ)) y u v = fderiv ℝ (fderiv ℝ V)
      (EuclideanSpace.equiv (Fin d) ℝ y) (EuclideanSpace.equiv (Fin d) ℝ u)
      (EuclideanSpace.equiv (Fin d) ℝ v) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hloc : fderiv ℝ (V ∘ e) =ᶠ[𝓝 y] fun z ↦ (fderiv ℝ V ∘ e) z ∘L e.toContinuousLinearMap :=
    Filter.eventually_of_mem ((hU.preimage e.continuous).mem_nhds hy) fun z hz ↦
      (((hV.contDiffAt (hU.mem_nhds hz)).differentiableAt two_ne_zero).hasFDerivAt.comp z
        e.toContinuousLinearMap.hasFDerivAt).fderiv
  have h1 := (((hV.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp y
    e.toContinuousLinearMap.hasFDerivAt
  rw [hloc.fderiv_eq, (h1.clm_comp (hasFDerivAt_const (𝕜 := ℝ) e.toContinuousLinearMap y)).fderiv]
  simp [e]
private lemma inner_euclideanSpace_eq_dotProduct {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) :
    ⟪a, b⟫ = (EuclideanSpace.equiv (Fin d) ℝ a) ⬝ᵥ (EuclideanSpace.equiv (Fin d) ℝ b) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]
private lemma measurePreserving_convexGibbsMeasure_toLp {d : ℕ} {K : Set (Fin d → ℝ)}
    {V : (Fin d → ℝ) → ℝ} (hK_meas : MeasurableSet K) :
    (convexGibbsMeasure (EuclideanSpace.equiv (Fin d) ℝ ⁻¹' K)
        (V ∘ EuclideanSpace.equiv (Fin d) ℝ)).map (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm =
      convexGibbsMeasure K V := by
  let eME : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hZ : convexGibbsPartition (EuclideanSpace.equiv (Fin d) ℝ ⁻¹' K)
      (V ∘ EuclideanSpace.equiv (Fin d) ℝ) = convexGibbsPartition K V :=
    hmp.setIntegral_preimage_emb eME.measurableEmbedding (fun x ↦ Real.exp (-V x)) K
  ext s hs
  rw [Measure.map_apply eME.measurable hs, convexGibbsMeasure_def, convexGibbsMeasure_def,
    withDensity_apply _ (eME.measurable hs), withDensity_apply _ hs,
    Measure.restrict_restrict (eME.measurable hs), Measure.restrict_restrict hs, hZ,
    Set.inter_comm (eME ⁻¹' s) _, Set.inter_comm s K,
    show (EuclideanSpace.equiv (Fin d) ℝ ⁻¹' K) = eME ⁻¹' K from rfl, ← Set.preimage_inter]
  exact (MeasurePreserving.lintegral_map_equiv (fun x ↦ ENNReal.ofReal
    (Real.exp (-V x) / convexGibbsPartition K V)) eME
    (hmp.restrict_preimage (hK_meas.inter hs))).symm

/-- Coordinate-space Brascamp–Lieb inequality on `Fin d → ℝ` with symmetric positive-definite
Hessian matrix `H : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ`. -/
theorem variance_convexGibbsMeasure_pi_matrix_le {d : ℕ}
    {K U : Set (Fin d → ℝ)} (hK : IsCompact K) (hK_conv : Convex ℝ K) (hvol : 0 < volume K)
    (hU : IsOpen U) (hKU : K ⊆ U)
    {V f : (Fin d → ℝ) → ℝ} (hV : ContDiffOn ℝ 2 V U) (hf : ContDiffOn ℝ 2 f U)
    {H : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (hH_pd : ∀ y ∈ K, (H y).PosDef)
    (hH_eq : ∀ y ∈ K, ∀ u v : Fin d → ℝ, fderiv ℝ (fderiv ℝ V) y u v = u ⬝ᵥ ((H y) *ᵥ v)) :
    variance f (convexGibbsMeasure K V) ≤
      ∫ y, (fun i ↦ fderiv ℝ f y (Pi.single i 1)) ⬝ᵥ
          ((H y)⁻¹ *ᵥ (fun i ↦ fderiv ℝ f y (Pi.single i 1)))
        ∂(convexGibbsMeasure K V) := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let eME : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let K' := e ⁻¹' K; let U' := e ⁻¹' U
  have hK' := e.toHomeomorph.isClosedEmbedding.isCompact_preimage hK
  have hK_meas := hK.isClosed.measurableSet; have hU' := hU.preimage e.continuous
  have hvol' : 0 < volume K' := by
    rwa [show K' = eME ⁻¹' K from rfl, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (Fin d)).measure_preimage hK_meas.nullMeasurableSet]
  have hV' := hV.comp e.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hf' := hf.comp e.contDiff.contDiffOn (mapsTo_preimage _ _)
  have hpd' : ∀ y ∈ K', ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 →
      0 < ⟪potentialHessian (V ∘ e) y v, v⟫ := fun y hy v hv ↦ by
    rw [inner_hessian_eq_fderiv2 (hV'.contDiffAt (hU'.mem_nhds (preimage_mono hKU hy))),
      fderiv_snd_comp_equiv hU hV (hKU hy), hH_eq (e y) hy]
    simpa using (hH_pd (e y) hy).dotProduct_mulVec_pos fun h0 ↦ hv (e.injective (by simpa using h0))
  rw [← measurePreserving_convexGibbsMeasure_toLp (V := V) hK_meas, variance_map_equiv f eME,
    integral_map_equiv eME]
  refine (variance_convexGibbsMeasure_le hK' (hK_conv.linear_preimage e.toLinearMap) hvol' hU'
    (preimage_mono hKU) hV' hpd' hf').trans_eq (integral_congr_ae ?_)
  filter_upwards [convexGibbsMeasure_def K' (V ∘ e) ▸
    withDensity_absolutelyContinuous _ _ (ae_restrict_mem hK'.isClosed.measurableSet)] with y hy
  have hHess_eq : ∀ u, potentialHessian (V ∘ e) y u = e.symm ((H (e y)) *ᵥ (e u)) := fun u ↦
    ext_inner_right ℝ fun v ↦ by
      rw [inner_hessian_eq_fderiv2 (hV'.contDiffAt (hU'.mem_nhds (preimage_mono hKU hy))),
        fderiv_snd_comp_equiv hU hV (hKU hy), hH_eq (e y) hy, inner_euclideanSpace_eq_dotProduct,
        e.apply_symm_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, (hH_pd (e y) hy).isHermitian.eq]
  have hinj := injective_potentialHessian_of_pos (hpd' y hy)
  have hInv_eq : ∀ w, potentialHessianInv (V ∘ e) y w = e.symm ((H (e y))⁻¹ *ᵥ (e w)) := fun w ↦
    hinj (by rw [hessian_inv_apply hinj, hHess_eq, e.apply_symm_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hH_pd (e y) hy).isUnit),
      Matrix.one_mulVec, e.symm_apply_apply])
  have hgrad_eq : e (gradient (f ∘ e) y) = fun i ↦ fderiv ℝ f (e y) (Pi.single i 1) := by
    ext i
    have h1 := ((hf.contDiffAt (hU.mem_nhds (hKU hy))).differentiableAt
      two_ne_zero).hasFDerivAt.comp y e.toContinuousLinearMap.hasFDerivAt
    have hfd : fderiv ℝ (f ∘ e) y = fderiv ℝ f (e y) ∘L e.toContinuousLinearMap := h1.fderiv
    rw [show e (gradient (f ∘ e) y) i = ⟪gradient (f ∘ e) y, EuclideanSpace.single i 1⟫ by
        rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp [e],
      ← InnerProductSpace.toDual_apply_apply, toDual_gradient, hfd,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]; congr 1
  rw [potentialCarreDuChamp_def, hInv_eq, inner_euclideanSpace_eq_dotProduct, e.apply_symm_apply,
    hgrad_eq, show e y = eME y from rfl, dotProduct_comm]

/-- Coordinate projection specialization of `variance_convexGibbsMeasure_pi_matrix_le`
for `f y = y i`. -/
theorem variance_convexGibbsMeasure_pi_coord_le {d : ℕ} (i : Fin d)
    {K U : Set (Fin d → ℝ)} (hK : IsCompact K) (hK_conv : Convex ℝ K) (hvol : 0 < volume K)
    (hU : IsOpen U) (hKU : K ⊆ U) {V : (Fin d → ℝ) → ℝ} (hV : ContDiffOn ℝ 2 V U)
    {H : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (hH_pd : ∀ y ∈ K, (H y).PosDef)
    (hH_eq : ∀ y ∈ K, ∀ u v : Fin d → ℝ, fderiv ℝ (fderiv ℝ V) y u v = u ⬝ᵥ ((H y) *ᵥ v)) :
    variance (fun y : Fin d → ℝ ↦ y i) (convexGibbsMeasure K V) ≤
      ∫ y, (H y)⁻¹ i i ∂(convexGibbsMeasure K V) := by
  have hf : ContDiffOn ℝ 2 (fun y : Fin d → ℝ ↦ y i) U :=
    (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn
  refine (variance_convexGibbsMeasure_pi_matrix_le hK hK_conv hvol hU hKU hV hf hH_pd
    hH_eq).trans_eq (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
  have hfd : (fun j ↦ fderiv ℝ (fun z : Fin d → ℝ ↦ z i) y (Pi.single j 1)) = Pi.single i 1 := by
    ext j; rw [show (fun z : Fin d → ℝ ↦ z i) = (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)
      from rfl, ContinuousLinearMap.fderiv]
    by_cases hj : j = i <;> simp [hj]
  dsimp only; rw [hfd, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]

end CoordinateSpaceTransfer
end MultidimensionalBL

/-! ### 4. Smooth Convex Sublevel Sets $K_{u,t}$ -/
section SublevelSets

/-- Exponential barrier sum $\sum_{i \in \iota} e^{-t (g_i(x) - u)}$ defining $K_{u,t}$. -/
def convexSublevelSum {E ι : Type*} [Fintype ι] (g : ι → E → ℝ) (u t : ℝ) (x : E) : ℝ :=
  ∑ i : ι, Real.exp (-t * (g i x - u))
theorem convexSublevelSum_def {E ι : Type*} [Fintype ι] (g : ι → E → ℝ) (u t : ℝ) (x : E) :
    convexSublevelSum g u t x = ∑ i : ι, Real.exp (-t * (g i x - u)) := by rfl
@[simp] theorem convexSublevelSum_apply {E ι : Type*} [Fintype ι] (g : ι → E → ℝ) (u t : ℝ)
    (x : E) : convexSublevelSum g u t x = ∑ i : ι, Real.exp (-t * (g i x - u)) := by rfl

/-- Smooth convex sublevel set $K_{u,t} = \{x : \sum_i e^{-t (g_i(x) - u)} \le 1\}$. -/
def convexSublevelSet {E ι : Type*} [Fintype ι] (g : ι → E → ℝ) (u t : ℝ) : Set E :=
  {x : E | convexSublevelSum g u t x ≤ 1}
theorem convexSublevelSet_def {E ι : Type*} [Fintype ι] (g : ι → E → ℝ) (u t : ℝ) :
    convexSublevelSet g u t = {x : E | convexSublevelSum g u t x ≤ 1} := by rfl
@[simp] theorem mem_convexSublevelSet {E ι : Type*} [Fintype ι] {g : ι → E → ℝ} {u t : ℝ}
    {x : E} : x ∈ convexSublevelSet g u t ↔ convexSublevelSum g u t x ≤ 1 := by rfl

private lemma convexSublevel_arg_affine {E : Type*} [AddCommGroup E] [Module ℝ E] {h : E → ℝ}
    (haff : ∀ x y (a b : ℝ), a + b = 1 → h (a • x + b • y) = a * h x + b * h y)
    (u t : ℝ) {x y : E} {a b : ℝ} (hab : a + b = 1) :
    -t * (h (a • x + b • y) - u) = a * (-t * (h x - u)) + b * (-t * (h y - u)) := by
  rw [haff x y a b hab]; nth_rw 1 [← one_mul u, ← hab]; ring
private lemma convexOn_convexSublevelSum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {g : ι → E → ℝ}
    (hg_aff : ∀ i x y (a b : ℝ), a + b = 1 → g i (a • x + b • y) = a * g i x + b * g i y)
    (u t : ℝ) : ConvexOn ℝ univ (convexSublevelSum g u t) :=
  ⟨convex_univ, fun _ _ _ _ a b ha hb hab ↦ by
    simp only [convexSublevelSum_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (convexSublevel_arg_affine (hg_aff i) u t hab).symm ▸
      convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab⟩
private lemma continuous_convexSublevelSum {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    {g : ι → E → ℝ} (hg_cont : ∀ i, Continuous (g i)) (u t : ℝ) :
    Continuous (convexSublevelSum g u t) := by
  change Continuous fun x ↦ ∑ i : ι, Real.exp (-t * (g i x - u)); fun_prop

/-- Convexity of the smooth sublevel set $K_{u,t}$. -/
theorem convex_convexSublevelSet {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {g : ι → E → ℝ}
    (hg_aff : ∀ i x y (a b : ℝ), a + b = 1 → g i (a • x + b • y) = a * g i x + b * g i y)
    (u t : ℝ) : Convex ℝ (convexSublevelSet g u t) := by
  simpa [convexSublevelSet_def] using (convexOn_convexSublevelSum hg_aff u t).convex_le 1
/-- Closedness of $K_{u,t}$. -/
theorem isClosed_convexSublevelSet {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    {g : ι → E → ℝ} (hg_cont : ∀ i, Continuous (g i)) (u t : ℝ) :
    IsClosed (convexSublevelSet g u t) :=
  isClosed_Iic.preimage (continuous_convexSublevelSum hg_cont u t)
/-- Measurability of $K_{u,t}$. -/
theorem measurableSet_convexSublevelSet {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [Fintype ι] {g : ι → E → ℝ}
    (hg_cont : ∀ i, Continuous (g i)) (u t : ℝ) :
    MeasurableSet (convexSublevelSet g u t) :=
  (isClosed_convexSublevelSet hg_cont u t).measurableSet
/-- Containment of $K_{u,t}$ inside the closed polytope $\{x : \forall i,\, u \le g_i(x)\}$. -/
theorem convexSublevelSet_subset_nonneg {E ι : Type*} [Fintype ι] {g : ι → E → ℝ} {u t : ℝ}
    (ht : 0 < t) : convexSublevelSet g u t ⊆ {x : E | ∀ i : ι, u ≤ g i x} := fun x hx i ↦ by
  rw [mem_convexSublevelSet, convexSublevelSum_apply] at hx
  nlinarith [Real.exp_le_one_iff.mp ((Finset.single_le_sum (fun j _ ↦
    (Real.exp_pos (-t * (g j x - u))).le) (Finset.mem_univ i)).trans hx)]
/-- Strict interior containment $K_{u,t} \subseteq \{x : \forall i,\, u < g_i(x)\}$ when
$|\iota| \ge 2$ and $t > 0$. -/
theorem convexSublevelSet_subset_strict {E ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {g : ι → E → ℝ} {u t : ℝ} (ht : 0 < t) :
    convexSublevelSet g u t ⊆ {x : E | ∀ i : ι, u < g i x} := fun x hx i ↦ by
  rw [mem_convexSublevelSet, convexSublevelSum_apply] at hx
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hcard i
  have := Finset.add_le_sum (fun k _ ↦ (Real.exp_pos (-t * (g k x - u))).le)
    (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
  nlinarith [Real.exp_lt_one_iff.mp (by linarith [Real.exp_pos (-t * (g j x - u))] :
    Real.exp (-t * (g i x - u)) < 1)]
/-- Compactness of $K_{u,t}$ whenever $\{x : \forall i,\, u \le g_i(x)\}$ is compact. -/
theorem isCompact_convexSublevelSet {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    {g : ι → E → ℝ} (hg_cont : ∀ i, Continuous (g i)) {u t : ℝ} (ht : 0 < t)
    (hcpt : IsCompact {x : E | ∀ i : ι, u ≤ g i x}) : IsCompact (convexSublevelSet g u t) :=
  hcpt.of_isClosed_subset (isClosed_convexSublevelSet hg_cont u t)
    (convexSublevelSet_subset_nonneg ht)
/-- Strict sublevel bound $\sum_i e^{-t (g_i(x_0) - u)} < 1$ for $t > \log |\iota| / \delta$. -/
theorem convexSublevelSum_lt_one {E ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → E → ℝ}
    {u δ t : ℝ} {x₀ : E} (hδ : 0 < δ) (hgx : ∀ i : ι, u + δ ≤ g i x₀)
    (ht : Real.log (Fintype.card ι : ℝ) / δ < t) : convexSublevelSum g u t x₀ < 1 := by
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : Real.exp (-(t * δ)) < (Fintype.card ι : ℝ)⁻¹ := by
    rw [Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) hc, ← Real.log_lt_iff_lt_exp hc]
    exact (div_lt_iff₀ hδ).mp ht
  have ht_pos : 0 < t := lt_of_le_of_lt (div_nonneg (Real.log_nonneg (by exact_mod_cast
    Fintype.card_pos)) hδ.le) ht
  rw [convexSublevelSum_apply]
  exact (Finset.sum_le_card_nsmul Finset.univ _ (Real.exp (-(t * δ))) fun i _ ↦
    Real.exp_le_exp.mpr (by nlinarith [hgx i])).trans_lt (by
      rw [Finset.card_univ, nsmul_eq_mul, ← mul_inv_cancel₀ hc.ne']
      exact mul_lt_mul_of_pos_left hterm hc)
/-- Interior membership of an interior point $x_0$ in $K_{u,t}$ for
$t > \log |\iota| / \delta$. -/
theorem mem_interior_convexSublevelSet {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    [Nonempty ι] {g : ι → E → ℝ} (hg_cont : ∀ i, Continuous (g i)) {u δ t : ℝ} {x₀ : E}
    (hδ : 0 < δ) (hgx : ∀ i : ι, u + δ ≤ g i x₀)
    (ht : Real.log (Fintype.card ι : ℝ) / δ < t) : x₀ ∈ interior (convexSublevelSet g u t) :=
  interior_maximal (fun _ hy ↦ le_of_lt hy) (isOpen_Iio.preimage
    (continuous_convexSublevelSum hg_cont u t)) (convexSublevelSum_lt_one hδ hgx ht)
/-- Positive volume of $K_{u,t}$ whenever an interior point exists and
$t > \log |\iota| / \delta$. -/
theorem volume_convexSublevelSet_pos {E ι : Type*} [TopologicalSpace E] [MeasureSpace E]
    [Measure.IsOpenPosMeasure (volume : Measure E)] [Fintype ι] [Nonempty ι]
    {g : ι → E → ℝ} (hg_cont : ∀ i, Continuous (g i)) {u δ t : ℝ} {x₀ : E}
    (hδ : 0 < δ) (hgx : ∀ i : ι, u + δ ≤ g i x₀)
    (ht : Real.log (Fintype.card ι : ℝ) / δ < t) : 0 < volume (convexSublevelSet g u t) :=
  (IsOpen.measure_pos volume isOpen_interior ⟨x₀,
    mem_interior_convexSublevelSet hg_cont hδ hgx ht⟩).trans_le (measure_mono interior_subset)
/-- Monotonicity $K_{u,t_1} \subseteq K_{u,t_2}$ for $0 < t_1 \le t_2$. -/
theorem convexSublevelSet_mono {E ι : Type*} [Fintype ι] {g : ι → E → ℝ} {u t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) : convexSublevelSet g u t₁ ⊆ convexSublevelSet g u t₂ :=
  fun x hx ↦ (Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr
    (by nlinarith [convexSublevelSet_subset_nonneg ht₁ hx i])).trans hx
/-- Eventual membership of any strict interior point $x$ in $K_{u,t}$ as $t \to \infty$. -/
theorem eventually_mem_convexSublevelSet_of_gt {E ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → E → ℝ} {u : ℝ} {x : E} (hx : ∀ i : ι, u < g i x) :
    ∀ᶠ t in atTop, x ∈ convexSublevelSet g u t := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_min_image (fun i : ι ↦ g i x - u) Finset.univ_nonempty
  exact eventually_atTop.mpr ⟨Real.log (Fintype.card ι : ℝ) / (g i₀ x - u) + 1, fun t ht ↦
    (convexSublevelSum_lt_one (sub_pos.mpr (hx i₀))
      (fun i ↦ by linarith [hi₀ i (Finset.mem_univ i)]) (by linarith)).le⟩
/-- Exhaustion $\bigcup_{t > t_0} K_{u,t} = \{x : \forall i,\, u < g_i(x)\}$. -/
theorem iUnion_convexSublevelSet_eq {E ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    (g : ι → E → ℝ) (u t₀ : ℝ) (ht₀ : 0 ≤ t₀) :
    (⋃ t ∈ Ioi t₀, convexSublevelSet g u t) = {x : E | ∀ i : ι, u < g i x} := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  ext x; simp only [mem_iUnion, mem_Ioi, exists_prop]
  refine ⟨fun ⟨t, ht, hxt⟩ ↦ convexSublevelSet_subset_strict hcard (lt_of_le_of_lt ht₀ ht) hxt,
    fun hx ↦ ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_mem_convexSublevelSet_of_gt hx)
  exact ⟨max T (t₀ + 1), by linarith [le_max_right T (t₀ + 1)], hT _ (le_max_left _ _)⟩
/-- Every continuous affine real-valued function on a normed space is smooth ($C^\infty$). -/
theorem contDiff_of_continuous_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hc : Continuous h)
    (haff : ∀ x y (a b : ℝ), a + b = 1 → h (a • x + b • y) = a * h x + b * h y) :
    ContDiff ℝ ∞ h := by
  let L₀ : E →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ h x - h 0
      map_add' := fun x y ↦ by
        have h1 := haff (x + y) 0 (1 / 2) (1 / 2) (by norm_num)
        have h2 := haff x y (1 / 2) (1 / 2) (by norm_num)
        rw [smul_zero, add_zero, smul_add] at h1; linarith
      map_smul' := fun r x ↦ by
        have h1 := haff x 0 r (1 - r) (by ring); rw [smul_zero, add_zero] at h1
        change h (r • x) - h 0 = r * (h x - h 0); linarith }
  let L : E →L[ℝ] ℝ := ⟨L₀, hc.sub continuous_const⟩
  exact (show h = fun x ↦ L x + h 0 from funext fun x ↦ by simp [L, L₀]).symm ▸
    L.contDiff.add contDiff_const
/-- Smoothness ($C^\infty$) of the exponential barrier sum `convexSublevelSum`. -/
theorem contDiff_convexSublevelSum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {g : ι → E → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_aff : ∀ i x y (a b : ℝ), a + b = 1 → g i (a • x + b • y) = a * g i x + b * g i y)
    (u t : ℝ) : ContDiff ℝ ∞ (convexSublevelSum g u t) := by
  rw [show convexSublevelSum g u t = fun x ↦ ∑ i : ι, Real.exp (-t * (g i x - u)) from
    funext (convexSublevelSum_apply g u t)]
  exact ContDiff.sum fun i _ ↦ (contDiff_const.mul ((contDiff_of_continuous_affine (hg_cont i)
    (hg_aff i)).sub contDiff_const)).exp
/-- Strict convexity of `convexSublevelSum` when the affine family `(g_i)` separates points and
$t \ne 0$. -/
theorem strictConvexOn_convexSublevelSum {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {g : ι → E → ℝ}
    (hg_aff : ∀ i x y (a b : ℝ), a + b = 1 → g i (a • x + b • y) = a * g i x + b * g i y)
    (hg_sep : ∀ x y : E, (∀ i : ι, g i x = g i y) → x = y) (u : ℝ) {t : ℝ} (ht : t ≠ 0) :
    StrictConvexOn ℝ univ (convexSublevelSum g u t) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, g i₀ x ≠ g i₀ y := by
    by_contra hall; push Not at hall; exact hxy (hg_sep x y hall)
  simp only [convexSublevelSum_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [convexSublevel_arg_affine (hg_aff i) u t hab]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
  · rw [convexSublevel_arg_affine (hg_aff i₀) u t hab]
    exact strictConvexOn_exp.2 (mem_univ _) (mem_univ _)
      (fun h ↦ hi₀ (by linarith [mul_left_cancel₀ (neg_ne_zero.mpr ht) h])) ha hb hab
/-- Non-degeneracy of the Fréchet derivative of `convexSublevelSum` away from a lower point. -/
theorem fderiv_convexSublevelSum_ne_zero_of_lt {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {g : ι → E → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_aff : ∀ i x y (a b : ℝ), a + b = 1 → g i (a • x + b • y) = a * g i x + b * g i y)
    {u t : ℝ} {x₀ x : E} (hlt : convexSublevelSum g u t x₀ < convexSublevelSum g u t x) :
    fderiv ℝ (convexSublevelSum g u t) x ≠ 0 := by
  intro hzero; let φ := convexSublevelSum g u t
  have hdiff : HasFDerivAt φ (0 : E →L[ℝ] ℝ) x := hzero ▸
    ((contDiff_convexSublevelSum hg_cont hg_aff u t).contDiffAt.differentiableAt
      (by simp)).hasFDerivAt
  have hγ : HasDerivAt (fun s : ℝ ↦ φ (x + s • (x₀ - x))) 0 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ x + s • (x₀ - x)) (x₀ - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x₀ - x)).const_add x
    have hdx : HasFDerivAt φ (0 : E →L[ℝ] ℝ) (x + (0 : ℝ) • (x₀ - x)) := by simpa using hdiff
    have hcomp := hdx.comp_hasDerivAt (0 : ℝ) hlin
    rw [zero_apply] at hcomp; exact hcomp
  obtain ⟨s, hs_lt, hs0, _⟩ := ((hγ.tendsto_slope_zero_right.eventually (Ioi_mem_nhds
    (sub_neg.mpr hlt))).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at hs_lt
  have hseg := (convexOn_convexSublevelSum hg_aff u t).2 (mem_univ x) (mem_univ x₀)
    (show (0 : ℝ) ≤ 1 - s by linarith) hs0.le (by ring)
  simp only [smul_eq_mul] at hseg
  rw [show (1 - s) • x + s • x₀ = x + s • (x₀ - x) by module] at hseg
  have hlt2 := mul_lt_mul_of_pos_left hs_lt hs0
  rw [← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul] at hlt2; linarith

end SublevelSets
end Papers.arxiv_2609_28503
