module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Normalized Orbit Frames and
   Essential Spectrum", arXiv:2609.23804, https://arxiv.org/abs/2609.23804. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Complex.Determinant
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Poincaré Disk Geometry, Hyperbolic Area, and Distortion Estimates

Formalization of the hyperbolic disk geometry, Möbius-invariant area measure, radial/tail/strip
area integrals, and boundary distortion estimates from Section 4 of James Tian,
*Normalized Orbit Frames and Essential Spectrum* (`arXiv:2609.23804`).
-/

namespace Papers.arxiv_2609_23804

open MeasureTheory Set Filter
open scoped ENNReal Topology

public section

/-! ### 1. Poincaré distance on the open unit disk -/

/-- The Poincaré hyperbolic distance $d_{\mathbb{D}}(z, w)$ on the open unit disk $\mathbb{D}$,
normalized so that $\tanh(d_{\mathbb{D}}(z, w)/2) = |(z - w)/(1 - \overline{w}z)|$. -/
@[expose] noncomputable def poincareDist (z w : ℂ) : ℝ :=
  2 * TauCeti.hyperbolicDist z w

/-- Definitional unfolding of `poincareDist` in terms of `TauCeti.hyperbolicDist`. -/
lemma poincareDist_def (z w : ℂ) :
    poincareDist z w = 2 * TauCeti.hyperbolicDist z w :=
  rfl

/-- Nonnegativity of `poincareDist`. -/
lemma poincareDist_nonneg (z w : ℂ) :
    0 ≤ poincareDist z w :=
  mul_nonneg two_pos.le (TauCeti.hyperbolicDist_nonneg z w)

/-- Zero self-distance for `poincareDist`. -/
@[simp]
lemma poincareDist_self (z : ℂ) :
    poincareDist z z = 0 := by
  simp [poincareDist_def, TauCeti.hyperbolicDist_self]

/-- Symmetry of `poincareDist`. -/
lemma poincareDist_comm (z w : ℂ) :
    poincareDist z w = poincareDist w z := by
  simp only [poincareDist_def, TauCeti.hyperbolicDist_comm]

/-- Definiteness of `poincareDist` on the open unit disk. -/
@[simp]
lemma poincareDist_eq_zero_iff {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    poincareDist z w = 0 ↔ z = w := by
  rw [poincareDist_def, mul_eq_zero]
  simp [TauCeti.hyperbolicDist_eq_zero_iff_of_mem_ball hz hw]

/-- Triangle inequality for `poincareDist` on the open unit disk. -/
theorem poincareDist_triangle {z w u : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    poincareDist z w ≤ poincareDist z u + poincareDist u w := by
  have h := TauCeti.hyperbolicDist_triangle hz hw hu
  simp only [poincareDist_def]
  linarith

/-- Normalization identity $\tanh(d_{\mathbb{D}}(z, w)/2) = |(z - w)/(1 - \overline{w}z)|$. -/
theorem tanh_poincareDist_half {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Real.tanh (poincareDist z w / 2) = ‖(z - w) / (1 - starRingEnd ℂ w * z)‖ := by
  have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hw1 : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  have hhalf : poincareDist z w / 2 = TauCeti.hyperbolicDist z w := by
    rw [poincareDist_def]; ring
  rw [hhalf, TauCeti.tanh_hyperbolicDist hz1 hw1, TauCeti.pseudoHyperbolicExpr_def]

/-- Closed-form identity for $\cosh(d_{\mathbb{D}}(z, w)/2)$ on the open unit disk. -/
theorem cosh_poincareDist_half {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Real.cosh (poincareDist z w / 2) =
      ‖1 - starRingEnd ℂ w * z‖ / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) := by
  have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hw1 : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  have hhalf : poincareDist z w / 2 = TauCeti.hyperbolicDist z w := by
    rw [poincareDist_def]; ring
  rw [hhalf, TauCeti.cosh_hyperbolicDist hz1 hw1]

/-- Logarithmic formula $d_{\mathbb{D}}(z, 0) = \log\frac{1 + |z|}{1 - |z|}$. -/
theorem poincareDist_zero_right {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    poincareDist z 0 = Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  rw [poincareDist_def, TauCeti.hyperbolicDist_zero_right_eq_half_log hz1]
  ring

/-- Möbius invariance of `poincareDist` under disk automorphisms
$\varphi_a(z) = (z - a)/(1 - \overline{a}z)$. -/
theorem poincareDist_moebius {a z w : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    poincareDist ((z - a) / (1 - starRingEnd ℂ a * z))
      ((w - a) / (1 - starRingEnd ℂ a * w)) = poincareDist z w := by
  have ha1 : ‖a‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using ha
  have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hw1 : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  let a' : Complex.UnitDisc := ⟨a, by simpa [Subsemigroup.unitBall] using ha1⟩
  let z' : Complex.UnitDisc := ⟨z, by simpa [Subsemigroup.unitBall] using hz1⟩
  let w' : Complex.UnitDisc := ⟨w, by simpa [Subsemigroup.unitBall] using hw1⟩
  have h := TauCeti.hyperbolicDist_unitDiscMoebius a' z' w'
  simp only [poincareDist_def]
  exact congrArg (2 * ·) h

/-- Elementary growth bound $\cosh((t + 1)/2) \le e^{1/2}\cosh(t/2)$ for $t \ge 0$. -/
theorem cosh_half_add_one_le {t : ℝ} (_ht : 0 ≤ t) :
    Real.cosh ((t + 1) / 2) ≤ Real.exp (1 / 2) * Real.cosh (t / 2) := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp ((t + 1) / 2) = Real.exp (1 / 2) * Real.exp (t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-((t + 1) / 2)) ≤ Real.exp (1 / 2) * Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  linarith

/-! ### 2. Hyperbolic area measure and Möbius invariance -/

/-- The hyperbolic area measure $dA_h(z) = \frac{4}{(1 - |z|^2)^2}\,dA(z)$ on $\mathbb{D}$. -/
noncomputable def hyperbolicArea : Measure ℂ :=
  (volume.restrict (Metric.ball (0 : ℂ) 1)).withDensity
    (fun z ↦ ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2))

/-- Definitional unfolding of `hyperbolicArea`. -/
lemma hyperbolicArea_def :
    hyperbolicArea =
      (volume.restrict (Metric.ball (0 : ℂ) 1)).withDensity
        (fun z ↦ ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2)) := by
  unfold hyperbolicArea
  rfl

private lemma measurable_hyperbolicAreaDensity :
    Measurable (fun z : ℂ ↦ ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2)) := by
  refine ENNReal.measurable_ofReal.comp (measurable_const.div ?_)
  exact (measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const 2

private lemma ioc_ae_eq_ioo_volume (a b : ℝ) :
    Ioc a b =ᵐ[volume] Ioo a b := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun x hx ↦ ?_) (by simp : volume ({b} : Set ℝ) = 0),
    measure_mono_null (fun x hx ↦ False.elim (hx.2 ⟨hx.1.1, hx.1.2.le⟩)) measure_empty⟩
  simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, not_and, not_lt] at hx
  simp [le_antisymm hx.1.2 (hx.2 hx.1.1)]

private lemma radial_integral_formula {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∫⁻ r in Ioo (0 : ℝ) ρ, ENNReal.ofReal (4 * r / (1 - r ^ 2) ^ 2)) =
      ENNReal.ofReal (2 * ρ ^ 2 / (1 - ρ ^ 2)) := by
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) ρ,
      HasDerivAt (fun x : ℝ ↦ 2 / (1 - x ^ 2)) (4 * r / (1 - r ^ 2) ^ 2) r := by
    intro r hr
    rw [uIcc_of_le hρ0] at hr
    have hr1 : r < 1 := lt_of_le_of_lt hr.2 hρ1
    have hr_neg : -1 < r := by linarith [hr.1]
    have hden : 1 - r ^ 2 ≠ 0 := by nlinarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).const_sub (1 : ℝ))
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2)⁻¹) (-(-2 * r) / (1 - r ^ 2) ^ 2) r :=
      hd1.inv hden
    convert hd2.const_mul 2 using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp [hden]; ring
  have hint : IntervalIntegrable (fun r : ℝ ↦ 4 * r / (1 - r ^ 2) ^ 2) volume 0 ρ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hρ0]
    refine (continuousOn_const.mul continuousOn_id).div ?_ ?_
    · exact (continuousOn_const.sub (continuousOn_id.pow 2)).pow 2
    · intro r hr
      have hr1 : r < 1 := lt_of_le_of_lt hr.2 hρ1
      have hr_neg : -1 < r := by linarith [hr.1]
      have h1m : 0 < 1 - r ^ 2 := by nlinarith
      exact pow_ne_zero 2 h1m.ne'
  have hftc : (∫ r in (0 : ℝ)..ρ, 4 * r / (1 - r ^ 2) ^ 2) = 2 * ρ ^ 2 / (1 - ρ ^ 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hden : 1 - ρ ^ 2 ≠ 0 := by nlinarith
    field_simp [hden]
    ring
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) ρ)] fun r : ℝ ↦ 4 * r / (1 - r ^ 2) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact div_nonneg (mul_nonneg zero_le_four hr.1.le) (sq_nonneg _)
  rw [← setLIntegral_congr (ioc_ae_eq_ioo_volume 0 ρ),
    ← ofReal_integral_eq_lintegral_ofReal hint.1 hnonneg,
    ← intervalIntegral.integral_of_le hρ0, hftc]

/-- Polar-coordinate radial integration formula on the open unit disk with respect to
`hyperbolicArea`. -/
theorem integral_radial_hyperbolicArea {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z in Metric.ball (0 : ℂ) 1, g ‖z‖ ∂hyperbolicArea) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * r / (1 - r ^ 2) ^ 2) * g r := by
  let w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2)
  have hw_meas : Measurable w := measurable_hyperbolicAreaDensity
  have hball_meas : MeasurableSet (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.measurableSet
  change (∫⁻ z in Metric.ball (0 : ℂ) 1, (g ∘ fun a : ℂ ↦ ‖a‖) z ∂hyperbolicArea) = _
  rw [hyperbolicArea_def,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hw_meas (hg.comp continuous_norm.measurable)
      hball_meas,
    Measure.restrict_restrict hball_meas, inter_self, ← lintegral_indicator hball_meas]
  change (∫⁻ a : ℂ, (Metric.ball (0 : ℂ) 1).indicator (fun p ↦ w p * g ‖p‖) a ∂volume) = _
  rw [← Complex.lintegral_comp_polarCoord_symm
    (f := (Metric.ball (0 : ℂ) 1).indicator (fun a ↦ w a * g ‖a‖))]
  have h_eq : ∀ p ∈ Complex.polarCoord.target,
      ENNReal.ofReal p.1 * (Metric.ball (0 : ℂ) 1).indicator (fun z ↦ w z * g ‖z‖)
        (Complex.polarCoord.symm p) =
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal (4 * q.1 / (1 - q.1 ^ 2) ^ 2) * g q.1) p := by
    intro p hp
    rw [Complex.polarCoord_target] at hp
    have hp1_pos : 0 < p.1 := hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1_pos]
    by_cases hp1_lt : p.1 < 1
    · have hmem1 : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hp1_lt
      have hmem2 : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hp1_pos, hp1_lt⟩, hp.2⟩
      simp only [indicator_of_mem hmem1, indicator_of_mem hmem2, w, hnorm]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hp1_pos.le]
      congr 2
      ring
    · have hmem1 : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hp1_lt
      have hmem2 : p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hp1_lt h.1.2
      simp only [indicator_of_notMem hmem1, indicator_of_notMem hmem2, mul_zero]
  simp_rw [smul_eq_mul]
  refine (setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet h_eq).trans ?_
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact prod_mono Ioo_subset_Ioi_self Subset.rfl
  rw [← lintegral_indicator Complex.polarCoord.open_target.measurableSet]
  have h_supp : ∀ p : ℝ × ℝ,
      (Complex.polarCoord.target).indicator
        ((Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun q : ℝ × ℝ ↦ ENNReal.ofReal (4 * q.1 / (1 - q.1 ^ 2) ^ 2) * g q.1)) p =
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal (4 * q.1 / (1 - q.1 ^ 2) ^ 2) * g q.1) p := by
    intro p
    by_cases hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
    · simp [indicator_of_mem hp, indicator_of_mem (hsub hp)]
    · by_cases hpt : p ∈ Complex.polarCoord.target
      · simp [indicator_of_notMem hp, indicator_of_mem hpt]
      · simp [indicator_of_notMem hp, indicator_of_notMem hpt]
  simp_rw [h_supp]
  rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Measure.volume_eq_prod, setLIntegral_prod]
  · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    have hpi : ENNReal.ofReal (Real.pi - -Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
      congr 1; ring
    rw [hpi, lintegral_mul_const _ (by measurability), mul_comm]
  · refine ((ENNReal.measurable_ofReal.comp ?_).mul (hg.comp measurable_fst)).aemeasurable
    exact (measurable_const.mul measurable_fst).div
      ((measurable_const.sub (measurable_fst.pow_const 2)).pow_const 2)

private lemma poincareDist_zero_right_lt_iff {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {R : ℝ} (_hR : 0 < R) :
    poincareDist z 0 < R ↔ ‖z‖ < Real.tanh (R / 2) := by
  have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have h1 : poincareDist z 0 < R ↔ Real.artanh ‖z‖ < R / 2 := by
    rw [poincareDist_def, TauCeti.hyperbolicDist_zero_right]
    constructor <;> intro h <;> linarith
  have hmem : ‖z‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hz1⟩
  rw [h1, ← Real.tanh_lt_tanh_iff, Real.tanh_artanh hmem]

private lemma poincareDist_zero_right_gt_iff {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {R : ℝ} (_hR : 0 < R) :
    R < poincareDist z 0 ↔ Real.tanh (R / 2) < ‖z‖ := by
  have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have h1 : R < poincareDist z 0 ↔ R / 2 < Real.artanh ‖z‖ := by
    rw [poincareDist_def, TauCeti.hyperbolicDist_zero_right]
    constructor <;> intro h <;> linarith
  have hmem : ‖z‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hz1⟩
  rw [h1, ← Real.tanh_lt_tanh_iff, Real.tanh_artanh hmem]

private lemma hyperbolicArea_radial_ball {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    hyperbolicArea {z ∈ Metric.ball (0 : ℂ) 1 | ‖z‖ < ρ} =
      ENNReal.ofReal (2 * Real.pi * (2 * ρ ^ 2 / (1 - ρ ^ 2))) := by
  have hmeas_set : MeasurableSet {z ∈ Metric.ball (0 : ℂ) 1 | ‖z‖ < ρ} :=
    Metric.isOpen_ball.measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  rw [← lintegral_indicator_one hmeas_set]
  have h_ind : ∀ z : ℂ, ({w ∈ Metric.ball (0 : ℂ) 1 | ‖w‖ < ρ}.indicator (1 : ℂ → ℝ≥0∞)) z =
      (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ (Iio ρ).indicator (fun _ ↦ (1 : ℝ≥0∞)) ‖w‖) z := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · by_cases hr : ‖z‖ < ρ
      · have hmem : z ∈ {w ∈ Metric.ball (0 : ℂ) 1 | ‖w‖ < ρ} := ⟨hz, hr⟩
        simp only [indicator_of_mem hmem, indicator_of_mem hz, indicator_of_mem (mem_Iio.mpr hr)]
        rfl
      · have hnot : z ∉ {w ∈ Metric.ball (0 : ℂ) 1 | ‖w‖ < ρ} := fun h ↦ hr h.2
        simp only [indicator_of_notMem hnot, indicator_of_mem hz,
          indicator_of_notMem (mem_Iio.not.mpr hr)]
    · have hnot : z ∉ {w ∈ Metric.ball (0 : ℂ) 1 | ‖w‖ < ρ} := fun h ↦ hz h.1
      simp only [indicator_of_notMem hnot, indicator_of_notMem hz]
  simp_rw [h_ind]
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
    integral_radial_hyperbolicArea (g := (Iio ρ).indicator (fun _ ↦ (1 : ℝ≥0∞)))
      (measurable_const.indicator measurableSet_Iio)]
  have h_ioo : (∫⁻ r in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (4 * r / (1 - r ^ 2) ^ 2) * (Iio ρ).indicator (fun _ ↦ (1 : ℝ≥0∞)) r) =
      ∫⁻ r in Ioo (0 : ℝ) ρ, ENNReal.ofReal (4 * r / (1 - r ^ 2) ^ 2) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    congr 1; ext r
    by_cases hr1 : r ∈ Ioo (0 : ℝ) 1
    · by_cases hr2 : r < ρ
      · have hmem : r ∈ Ioo (0 : ℝ) ρ := ⟨hr1.1, hr2⟩
        simp [indicator_of_mem hr1, indicator_of_mem hmem, indicator_of_mem (mem_Iio.mpr hr2)]
      · have hnmem : r ∉ Ioo (0 : ℝ) ρ := fun h ↦ hr2 h.2
        simp [indicator_of_mem hr1, indicator_of_notMem hnmem,
          indicator_of_notMem (mem_Iio.not.mpr hr2)]
    · have hnmem : r ∉ Ioo (0 : ℝ) ρ := fun h ↦ hr1 ⟨h.1, lt_trans h.2 hρ1⟩
      simp [indicator_of_notMem hr1, indicator_of_notMem hnmem]
  rw [h_ioo, radial_integral_formula hρ0 hρ1, ← ENNReal.ofReal_mul (by positivity)]

/-- Exact hyperbolic area of the Poincaré disk centered at $0$ of radius $R > 0$:
$\mathrm{Area}_h(\{z \in \mathbb{D} : d_{\mathbb{D}}(z, 0) < R\}) = 4\pi \sinh^2(R/2)$. -/
theorem hyperbolicArea_poincareBall_zero {R : ℝ} (hR : 0 < R) :
    hyperbolicArea {z ∈ Metric.ball (0 : ℂ) 1 | poincareDist z 0 < R} =
      ENNReal.ofReal (4 * Real.pi * Real.sinh (R / 2) ^ 2) := by
  set ρ := Real.tanh (R / 2)
  have hρ0 : 0 < ρ := by
    simpa only [ρ, Real.tanh_zero] using Real.tanh_lt_tanh_iff.mpr (half_pos hR)
  have hρ1 : ρ < 1 := Real.tanh_lt_one (R / 2)
  have hset : {z ∈ Metric.ball (0 : ℂ) 1 | poincareDist z 0 < R} =
      {z ∈ Metric.ball (0 : ℂ) 1 | ‖z‖ < ρ} := by
    ext z
    simp only [mem_sep_iff]
    exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, (poincareDist_zero_right_lt_iff hz hR).mp h⟩,
      fun ⟨hz, h⟩ ↦ ⟨hz, (poincareDist_zero_right_lt_iff hz hR).mpr h⟩⟩
  rw [hset, hyperbolicArea_radial_ball hρ0.le hρ1]
  congr 1
  have hcosh_ne : Real.cosh (R / 2) ≠ 0 := (Real.cosh_pos (R / 2)).ne'
  have hident : 1 - ρ ^ 2 = 1 / Real.cosh (R / 2) ^ 2 := by
    simp only [ρ, Real.tanh_eq_sinh_div_cosh]
    have hcs := Real.cosh_sq_sub_sinh_sq (R / 2)
    field_simp [hcosh_ne]
    linarith
  rw [hident]
  simp only [ρ, Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh_ne]
  ring

/-- Positivity of the real hyperbolic area of a Poincaré disk of radius $R > 0$. -/
theorem hyperbolicArea_poincareBall_zero_toReal_pos {R : ℝ} (hR : 0 < R) :
    0 < (hyperbolicArea {z ∈ Metric.ball (0 : ℂ) 1 | poincareDist z 0 < R}).toReal := by
  rw [hyperbolicArea_poincareBall_zero hR, ENNReal.toReal_ofReal (by positivity)]
  have hsinh : 0 < Real.sinh (R / 2) := Real.sinh_pos_iff.mpr (half_pos hR)
  positivity

private lemma moebius_det_mul_density {a z : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let φ : ℂ → ℂ := fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w)
    let c : ℂ := (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) ^ 2
    ENNReal.ofReal |(((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det)| *
      ENNReal.ofReal (4 / (1 - ‖φ z‖ ^ 2) ^ 2) =
      ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2) := by
  intro φ c
  have ha1 : ‖a‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using ha
  have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hdet : (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c).restrictScalars ℝ).det) =
      ‖c‖ ^ 2 :=
    ContinuousLinearMap.det_restrictScalars_smulRight_one c
  rw [hdet, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  have hden_ne : 1 - starRingEnd ℂ a * z ≠ 0 := by
    intro h0
    have heq : starRingEnd ℂ a * z = 1 := sub_eq_zero.mp h0 |>.symm
    have hnorm : ‖starRingEnd ℂ a * z‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, Complex.norm_conj] at hnorm
    nlinarith [norm_nonneg a, norm_nonneg z]
  have hnum_a : 1 - starRingEnd ℂ a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
  have hc_norm : ‖c‖ ^ 2 = (1 - ‖a‖ ^ 2) ^ 2 / ‖1 - starRingEnd ℂ a * z‖ ^ 4 := by
    simp only [c, hnum_a, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [norm_nonneg a] : 0 ≤ 1 - ‖a‖ ^ 2)]
    ring
  have hφ_norm : 1 - ‖φ z‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
    have h1 := TauCeti.one_sub_pseudoHyperbolicExpr_sq hz1 ha1
    simpa [φ, TauCeti.pseudoHyperbolicExpr_def] using h1
  have hda : 1 - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a]
  have hdz : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  have hdn : ‖1 - starRingEnd ℂ a * z‖ ≠ 0 := norm_ne_zero_iff.mpr hden_ne
  rw [hc_norm, hφ_norm]
  field_simp [hda, hdz, hdn]

/-- Möbius invariance of `hyperbolicArea` under every disk automorphism
$\varphi_a(z) = (z - a)/(1 - \overline{a}z)$ for $a \in \mathbb{D}$. -/
theorem hyperbolicArea_map_moebius {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) :
    Measure.map (fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z)) hyperbolicArea = hyperbolicArea := by
  have ha1 : ‖a‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using ha
  let φ : ℂ → ℂ := fun z ↦ (z - a) / (1 - starRingEnd ℂ a * z)
  let ψ : ℂ → ℂ := fun z ↦ (z - (-a)) / (1 - starRingEnd ℂ (-a) * z)
  have hφ_meas : Measurable φ :=
    (measurable_id.sub measurable_const).div
      (measurable_const.sub (measurable_const.mul measurable_id))
  have hmaps : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha1
  have hmaps_neg : MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using ha1)
  have hleft : LeftInvOn ψ φ (Metric.ball (0 : ℂ) 1) :=
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha1
  have hright : LeftInvOn φ ψ (Metric.ball (0 : ℂ) 1) := by
    simpa [φ, ψ] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -a) (by simpa using ha1)
  have hinj : InjOn φ (Metric.ball (0 : ℂ) 1) := hleft.injOn
  have himg : φ '' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨ψ y, hmaps_neg hy, hright hy⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact hmaps hz
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) ^ 2)).restrictScalars ℝ
  have hf' : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasFDerivWithinAt φ (f' z) (Metric.ball (0 : ℂ) 1) z := by
    intro z hz
    have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hden_ne : 1 - starRingEnd ℂ a * z ≠ 0 := by
      intro h0
      have heq : starRingEnd ℂ a * z = 1 := sub_eq_zero.mp h0 |>.symm
      have hnorm : ‖starRingEnd ℂ a * z‖ = 1 := by rw [heq, norm_one]
      rw [norm_mul, Complex.norm_conj] at hnorm
      nlinarith [norm_nonneg a, norm_nonneg z]
    have hd : HasFDerivWithinAt (fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w))
        (ContinuousLinearMap.toSpanSingleton ℂ
          ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) ^ 2))
        (Metric.ball (0 : ℂ) 1) z :=
      (TauCeti.hasDerivAt_unitDiscMoebiusFormula a z hden_ne).hasFDerivAt.hasFDerivWithinAt
    have hspan : ContinuousLinearMap.toSpanSingleton ℂ
        ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) ^ 2) =
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          ((1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) ^ 2) := by
      ext
      simp [mul_comm]
    rw [hspan] at hd
    exact hd.restrictScalars ℝ
  ext A hA
  rw [Measure.map_apply hφ_meas hA]
  have hball_meas : MeasurableSet (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.measurableSet
  rw [hyperbolicArea_def, withDensity_apply _ (hφ_meas hA), withDensity_apply _ hA,
    Measure.restrict_restrict (hφ_meas hA), Measure.restrict_restrict hA,
    ← lintegral_indicator ((hφ_meas hA).inter hball_meas)]
  conv_rhs =>
    rw [← setLIntegral_indicator hA, ← himg]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hball_meas hf' hinj,
    ← lintegral_indicator hball_meas]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · by_cases hzA : φ z ∈ A
    · have h1 : z ∈ φ ⁻¹' A ∩ Metric.ball (0 : ℂ) 1 := ⟨hzA, hz⟩
      simp only [indicator_of_mem h1, indicator_of_mem hz, indicator_of_mem hzA]
      exact (moebius_det_mul_density ha hz).symm
    · have h1 : z ∉ φ ⁻¹' A ∩ Metric.ball (0 : ℂ) 1 := fun h ↦ hzA h.1
      simp [indicator_of_notMem h1, indicator_of_mem hz, indicator_of_notMem hzA]
  · have h1 : z ∉ φ ⁻¹' A ∩ Metric.ball (0 : ℂ) 1 := fun h ↦ hz h.2
    simp [indicator_of_notMem h1, indicator_of_notMem hz]

private lemma hyperbolicArea_inter_ball {S : Set ℂ} (hS : MeasurableSet S) :
    hyperbolicArea (S ∩ Metric.ball (0 : ℂ) 1) = hyperbolicArea S := by
  have hball : MeasurableSet (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.measurableSet
  rw [hyperbolicArea_def, withDensity_apply _ (hS.inter hball), withDensity_apply _ hS,
    Measure.restrict_restrict (hS.inter hball), Measure.restrict_restrict hS]
  congr 2
  ext z; simp

private lemma measurable_artanh_aux : Measurable Real.artanh := by
  unfold Real.artanh
  exact Real.measurable_log.comp
    (((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)).sqrt)

private lemma measurable_poincareDist_left (z : ℂ) :
    Measurable (fun ζ : ℂ ↦ poincareDist z ζ) := by
  have heq : (fun ζ : ℂ ↦ poincareDist z ζ) =
      fun ζ : ℂ ↦ 2 * Real.artanh ‖(z - ζ) / (1 - starRingEnd ℂ ζ * z)‖ := by
    ext ζ
    rw [poincareDist_def, TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def]
  rw [heq]
  refine measurable_const.mul (measurable_artanh_aux.comp ?_)
  fun_prop

private lemma measurable_poincareDist_right (w : ℂ) :
    Measurable (fun ζ : ℂ ↦ poincareDist ζ w) := by
  have heq : (fun ζ : ℂ ↦ poincareDist ζ w) =
      fun ζ : ℂ ↦ 2 * Real.artanh ‖(ζ - w) / (1 - starRingEnd ℂ w * ζ)‖ := by
    ext ζ
    rw [poincareDist_def, TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def]
  rw [heq]
  refine measurable_const.mul (measurable_artanh_aux.comp ?_)
  fun_prop

/-- Translation invariance of the hyperbolic area of Poincaré disks: for every $z \in \mathbb{D}$
and $R \in \mathbb{R}$,
$\mathrm{Area}_h(\{\zeta \in \mathbb{D} : d_{\mathbb{D}}(z, \zeta) < R\}) =
  \mathrm{Area}_h(\{\zeta \in \mathbb{D} : d_{\mathbb{D}}(\zeta, 0) < R\})$. -/
theorem hyperbolicArea_poincareBall {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (R : ℝ) :
    hyperbolicArea {ζ ∈ Metric.ball (0 : ℂ) 1 | poincareDist z ζ < R} =
      hyperbolicArea {ζ ∈ Metric.ball (0 : ℂ) 1 | poincareDist ζ 0 < R} := by
  let φ : ℂ → ℂ := fun ζ ↦ (ζ - z) / (1 - starRingEnd ℂ z * ζ)
  have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hmaps : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz1
  have hφ_meas : Measurable φ :=
    (measurable_id.sub measurable_const).div
      (measurable_const.sub (measurable_const.mul measurable_id))
  have hS0_meas : MeasurableSet {ζ ∈ Metric.ball (0 : ℂ) 1 | poincareDist ζ 0 < R} :=
    Metric.isOpen_ball.measurableSet.inter
      (measurableSet_lt (measurable_poincareDist_right 0) measurable_const)
  have hpre : (φ ⁻¹' {w ∈ Metric.ball (0 : ℂ) 1 | poincareDist w 0 < R}) ∩ Metric.ball (0 : ℂ) 1 =
      {ζ ∈ Metric.ball (0 : ℂ) 1 | poincareDist z ζ < R} := by
    ext ζ
    simp only [mem_inter_iff, mem_preimage, mem_sep_iff]
    constructor
    · rintro ⟨⟨_, hdist⟩, hζ⟩
      have hφz : φ z = 0 := by simp [φ]
      have hinv : poincareDist (φ ζ) 0 = poincareDist z ζ := by
        have h := poincareDist_moebius hz hζ hz
        change poincareDist (φ ζ) (φ z) = poincareDist ζ z at h
        rw [hφz] at h
        rw [poincareDist_comm ζ z] at h
        exact h
      exact ⟨hζ, hinv ▸ hdist⟩
    · rintro ⟨hζ, hdist⟩
      have hφz : φ z = 0 := by simp [φ]
      have hinv : poincareDist (φ ζ) 0 = poincareDist z ζ := by
        have h := poincareDist_moebius hz hζ hz
        change poincareDist (φ ζ) (φ z) = poincareDist ζ z at h
        rw [hφz] at h
        rw [poincareDist_comm ζ z] at h
        exact h
      exact ⟨⟨hmaps hζ, hinv.symm ▸ hdist⟩, hζ⟩
  conv_rhs =>
    rw [← hyperbolicArea_map_moebius hz, Measure.map_apply hφ_meas hS0_meas,
      ← hyperbolicArea_inter_ball (hφ_meas hS0_meas), hpre]

private lemma tail_radial_lintegral {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) :
    (∫⁻ r in Ioo r₀ 1, ENNReal.ofReal (4 * r / Real.sqrt (1 - r ^ 2))) =
      ENNReal.ofReal (4 * Real.sqrt (1 - r₀ ^ 2)) := by
  let b : ℕ → ℝ := fun n ↦ 1 - (1 - r₀) / ((n : ℝ) + 2)
  have hb_gt : ∀ n : ℕ, r₀ < b n := by
    intro n
    dsimp [b]
    have hpos : 0 < 1 - r₀ := sub_pos.mpr hr₀1
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : (1 - r₀) / ((n : ℝ) + 2) < 1 - r₀ := div_lt_self hpos hden
    linarith
  have hb_lt1 : ∀ n : ℕ, b n < 1 := by
    intro n
    dsimp [b]
    have hpos : 0 < (1 - r₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hr₀1) (by positivity)
    linarith
  have hb_mono : Monotone b := by
    intro m n hmn
    dsimp [b]
    have hle : (1 - r₀) / ((n : ℝ) + 2) ≤ (1 - r₀) / ((m : ℝ) + 2) := by
      apply div_le_div_of_nonneg_left (sub_pos.mpr hr₀1).le (by positivity)
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    linarith
  have hb_tendsto : Tendsto b atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 - r₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [b] using tendsto_const_nhds.sub h1
  have h_finite : ∀ n : ℕ,
      (∫⁻ r in Ioo r₀ (b n), ENNReal.ofReal (4 * r / Real.sqrt (1 - r ^ 2))) =
        ENNReal.ofReal (4 * Real.sqrt (1 - r₀ ^ 2) - 4 * Real.sqrt (1 - (b n) ^ 2)) := by
    intro n
    have hbn0 : r₀ ≤ b n := (hb_gt n).le
    have hbn1 : b n < 1 := hb_lt1 n
    have hderiv : ∀ r ∈ uIcc r₀ (b n),
        HasDerivAt (fun x : ℝ ↦ -4 * Real.sqrt (1 - x ^ 2))
          (4 * r / Real.sqrt (1 - r ^ 2)) r := by
      intro r hr
      rw [uIcc_of_le hbn0] at hr
      have hr1 : r < 1 := lt_of_le_of_lt hr.2 hbn1
      have hr_neg : -1 < r := by linarith [hr.1]
      have hpos : 0 < 1 - r ^ 2 := by nlinarith
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
        simpa using ((hasDerivAt_pow 2 r).const_sub (1 : ℝ))
      have hd2 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
          ((-2 * r) / (2 * Real.sqrt (1 - r ^ 2))) r :=
        hd1.sqrt hpos.ne'
      convert hd2.const_mul (-4) using 1
      have hsq_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsq_ne]
    have hint : IntervalIntegrable (fun r : ℝ ↦ 4 * r / Real.sqrt (1 - r ^ 2)) volume r₀ (b n) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hbn0]
      refine (continuousOn_const.mul continuousOn_id).div ?_ ?_
      · exact (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
      · intro r hr
        have hr1 : r < 1 := lt_of_le_of_lt hr.2 hbn1
        have hr_neg : -1 < r := by linarith [hr.1]
        have hpos : 0 < 1 - r ^ 2 := by nlinarith
        exact (Real.sqrt_pos.mpr hpos).ne'
    have hftc : (∫ r in r₀..(b n), 4 * r / Real.sqrt (1 - r ^ 2)) =
        4 * Real.sqrt (1 - r₀ ^ 2) - 4 * Real.sqrt (1 - (b n) ^ 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      ring
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc r₀ (b n))]
        fun r : ℝ ↦ 4 * r / Real.sqrt (1 - r ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 ≤ r := le_trans hr₀0.le hr.1.le
      exact div_nonneg (mul_nonneg zero_le_four hr0) (Real.sqrt_nonneg _)
    rw [← setLIntegral_congr (ioc_ae_eq_ioo_volume r₀ (b n)),
      ← ofReal_integral_eq_lintegral_ofReal hint.1 hnonneg,
      ← intervalIntegral.integral_of_le hbn0, hftc]
  have hunion : Ioo r₀ 1 = ⋃ n : ℕ, Ioo r₀ (b n) := by
    ext r
    simp only [mem_Ioo, mem_iUnion]
    constructor
    · rintro ⟨hr0, hr1⟩
      have hev : ∀ᶠ n : ℕ in atTop, r < b n :=
        (tendsto_order.1 hb_tendsto).1 r hr1
      obtain ⟨n, hn⟩ := hev.exists
      exact ⟨n, hr0, hn⟩
    · rintro ⟨n, hr0, hrn⟩
      exact ⟨hr0, lt_trans hrn (hb_lt1 n)⟩
  let g : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Ioo r₀ (b n)).indicator (fun r : ℝ ↦ ENNReal.ofReal (4 * r / Real.sqrt (1 - r ^ 2)))
  have hg_meas : ∀ n : ℕ, Measurable (g n) := by
    intro n
    refine (ENNReal.measurable_ofReal.comp ?_).indicator measurableSet_Ioo
    exact (measurable_const.mul measurable_id).div
      ((measurable_const.sub (measurable_id.pow_const 2)).sqrt)
  have hg_mono : Monotone g := by
    intro m n hmn r
    by_cases hr : r ∈ Ioo r₀ (b m)
    · have hr' : r ∈ Ioo r₀ (b n) := ⟨hr.1, lt_of_lt_of_le hr.2 (hb_mono hmn)⟩
      simp [g, indicator_of_mem hr, indicator_of_mem hr']
    · simp [g, indicator_of_notMem hr]
  have hg_sup : (⨆ n : ℕ, g n) =
      (Ioo r₀ 1).indicator (fun r : ℝ ↦ ENNReal.ofReal (4 * r / Real.sqrt (1 - r ^ 2))) := by
    ext r
    simp only [iSup_apply]
    by_cases hr : r ∈ Ioo r₀ 1
    · rw [indicator_of_mem hr]
      rw [hunion, mem_iUnion] at hr
      obtain ⟨n₀, hn₀⟩ := hr
      refine le_antisymm (iSup_le fun n ↦ ?_) ?_
      · by_cases hn : r ∈ Ioo r₀ (b n)
        · simp [g, indicator_of_mem hn]
        · simp [g, indicator_of_notMem hn]
      · exact le_iSup_of_le n₀ (by simp [g, indicator_of_mem hn₀])
    · rw [indicator_of_notMem hr]
      have hnall : ∀ n : ℕ, r ∉ Ioo r₀ (b n) := by
        intro n hn
        apply hr
        rw [hunion, mem_iUnion]
        exact ⟨n, hn⟩
      simp [g, hnall]
  have h_apply : (∫⁻ r, (⨆ n, g n) r) = ∫⁻ r, ⨆ n, g n r := by
    simp only [iSup_apply]
  rw [← lintegral_indicator measurableSet_Ioo, ← hg_sup, h_apply, lintegral_iSup hg_meas hg_mono]
  have h_sup_vals : (⨆ n : ℕ, ∫⁻ r, g n r) = ENNReal.ofReal (4 * Real.sqrt (1 - r₀ ^ 2)) := by
    have h_eq_seq : (fun n : ℕ ↦ ∫⁻ r, g n r) = fun n : ℕ ↦
        ENNReal.ofReal (4 * Real.sqrt (1 - r₀ ^ 2) - 4 * Real.sqrt (1 - (b n) ^ 2)) := by
      ext n
      dsimp [g]
      rw [lintegral_indicator measurableSet_Ioo, h_finite n]
    rw [h_eq_seq]
    have hlim : Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal (4 * Real.sqrt (1 - r₀ ^ 2) - 4 * Real.sqrt (1 - (b n) ^ 2)))
        atTop (𝓝 (ENNReal.ofReal (4 * Real.sqrt (1 - r₀ ^ 2)))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ ↦ 4 * Real.sqrt (1 - (b n) ^ 2)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun n : ℕ ↦ 1 - (b n) ^ 2) atTop (𝓝 (1 - (1 : ℝ) ^ 2)) :=
          tendsto_const_nhds.sub (hb_tendsto.pow 2)
        rw [show (1 : ℝ) - 1 ^ 2 = 0 by ring] at hsq
        simpa using tendsto_const_nhds.mul (hsq.sqrt)
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ ?_) hlim
    apply ENNReal.ofReal_le_ofReal
    have hle : 1 - (b n) ^ 2 ≤ 1 - (b m) ^ 2 := by
      have hm0 : 0 ≤ b m := le_trans hr₀0.le (hb_gt m).le
      nlinarith [hb_mono hmn]
    linarith [Real.sqrt_le_sqrt hle]
  exact h_sup_vals

/-- Exact hyperbolic tail integral for $\cosh^{-3}(d_{\mathbb{D}}(z, \zeta)/2)$ outside the
Poincaré ball of radius $M - 1$ ($M > 2$):
$\int_{\{\zeta \in \mathbb{D} : d_{\mathbb{D}}(z, \zeta) > M - 1\}}
  \frac{dA_h(\zeta)}{\cosh^3(d_{\mathbb{D}}(z, \zeta)/2)} = \frac{8\pi}{\cosh((M - 1)/2)}$. -/
theorem integral_cosh_cubed_tail {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {M : ℝ} (hM : 2 < M) :
    (∫ ζ in {ζ ∈ Metric.ball (0 : ℂ) 1 | M - 1 < poincareDist z ζ},
        1 / Real.cosh (poincareDist z ζ / 2) ^ 3 ∂hyperbolicArea) =
      8 * Real.pi / Real.cosh ((M - 1) / 2) := by
  have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hneg_z : -z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_neg]; exact hz1
  let φ : ℂ → ℂ := fun w ↦ (w - z) / (1 - starRingEnd ℂ z * w)
  let ψ : ℂ → ℂ := fun w ↦ (w - (-z)) / (1 - starRingEnd ℂ (-z) * w)
  have hmaps_neg : MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using hz1)
  have hright : LeftInvOn φ ψ (Metric.ball (0 : ℂ) 1) := by
    simpa [φ, ψ] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -z) (by simpa using hz1)
  have hψ_meas : Measurable ψ :=
    (measurable_id.sub measurable_const).div
      (measurable_const.sub (measurable_const.mul measurable_id))
  let Sz : Set ℂ := {ζ ∈ Metric.ball (0 : ℂ) 1 | M - 1 < poincareDist z ζ}
  let S0 : Set ℂ := {w ∈ Metric.ball (0 : ℂ) 1 | M - 1 < poincareDist w 0}
  have hSz_meas : MeasurableSet Sz :=
    Metric.isOpen_ball.measurableSet.inter
      (measurableSet_lt measurable_const (measurable_poincareDist_left z))
  have hS0_meas : MeasurableSet S0 :=
    Metric.isOpen_ball.measurableSet.inter
      (measurableSet_lt measurable_const (measurable_poincareDist_right 0))
  have h_aesm : AEStronglyMeasurable
      (fun ζ : ℂ ↦ 1 / Real.cosh (poincareDist z ζ / 2) ^ 3)
      (Measure.map ψ hyperbolicArea) := by
    rw [hyperbolicArea_map_moebius hneg_z]
    refine (measurable_const.div
      ((Real.measurable_cosh.comp
        ((measurable_poincareDist_left z).div_const 2)).pow_const 3)).aestronglyMeasurable
  have hpre_ball : (ψ ⁻¹' Sz) ∩ Metric.ball (0 : ℂ) 1 = S0 := by
    ext w
    simp only [Sz, S0, mem_inter_iff, mem_preimage, mem_sep_iff]
    constructor
    · rintro ⟨⟨_, hdist⟩, hw⟩
      have hφz : φ z = 0 := by simp [φ]
      have hinv : poincareDist w 0 = poincareDist z (ψ w) := by
        have h := poincareDist_moebius hz hz (hmaps_neg hw)
        change poincareDist (φ z) (φ (ψ w)) = poincareDist z (ψ w) at h
        rw [hφz, hright hw, poincareDist_comm] at h
        exact h
      exact ⟨hw, hinv ▸ hdist⟩
    · rintro ⟨hw, hdist⟩
      have hφz : φ z = 0 := by simp [φ]
      have hinv : poincareDist w 0 = poincareDist z (ψ w) := by
        have h := poincareDist_moebius hz hz (hmaps_neg hw)
        change poincareDist (φ z) (φ (ψ w)) = poincareDist z (ψ w) at h
        rw [hφz, hright hw, poincareDist_comm] at h
        exact h
      exact ⟨⟨hmaps_neg hw, hinv.symm ▸ hdist⟩, hw⟩
  have h_null_compl : hyperbolicArea (Metric.ball (0 : ℂ) 1)ᶜ = 0 := by
    rw [hyperbolicArea_def, withDensity_apply _ Metric.isOpen_ball.measurableSet.compl,
      Measure.restrict_restrict Metric.isOpen_ball.measurableSet.compl, compl_inter_self]
    simp
  have h_reduce : (∫ ζ in Sz, 1 / Real.cosh (poincareDist z ζ / 2) ^ 3 ∂hyperbolicArea) =
      ∫ w in S0, 1 / Real.cosh (poincareDist w 0 / 2) ^ 3 ∂hyperbolicArea := by
    let f : ℂ → ℝ := fun ζ ↦ 1 / Real.cosh (poincareDist z ζ / 2) ^ 3
    conv_lhs =>
      rw [← hyperbolicArea_map_moebius hneg_z, setIntegral_map hSz_meas h_aesm hψ_meas.aemeasurable,
        ← integral_indicator (hψ_meas hSz_meas)]
    have h_ae2 : (fun w ↦ (ψ ⁻¹' Sz).indicator (f ∘ ψ) w) =ᵐ[hyperbolicArea]
        (fun w ↦ (Metric.ball (0 : ℂ) 1).indicator ((ψ ⁻¹' Sz).indicator (f ∘ ψ)) w) := by
      filter_upwards [compl_mem_ae_iff.mpr h_null_compl] with w hw
      rw [compl_compl] at hw
      simp only [indicator_of_mem hw]
    have h_ind_eq :
        (∫ x : ℂ, (ψ ⁻¹' Sz).indicator (f ∘ ψ) x ∂hyperbolicArea) =
        ∫ x : ℂ, (Metric.ball (0 : ℂ) 1).indicator
          ((ψ ⁻¹' Sz).indicator (f ∘ ψ)) x ∂hyperbolicArea :=
      integral_congr_ae h_ae2
    change (∫ x : ℂ, (ψ ⁻¹' Sz).indicator (f ∘ ψ) x ∂hyperbolicArea) = _
    rw [h_ind_eq, integral_indicator Metric.isOpen_ball.measurableSet,
      setIntegral_indicator (hψ_meas hSz_meas), Set.inter_comm (Metric.ball (0 : ℂ) 1) (ψ ⁻¹' Sz),
      hpre_ball]
    refine setIntegral_congr_fun hS0_meas fun w hw ↦ ?_
    have hφz : φ z = 0 := by simp [φ]
    have hinv : poincareDist w 0 = poincareDist z (ψ w) := by
      have h := poincareDist_moebius hz hz (hmaps_neg hw.1)
      change poincareDist (φ z) (φ (ψ w)) = poincareDist z (ψ w) at h
      rw [hφz, hright hw.1, poincareDist_comm] at h
      exact h
    dsimp [f, Function.comp]
    rw [← hinv]
  rw [h_reduce]
  have hM1 : 0 < M - 1 := by linarith
  set r₀ := Real.tanh ((M - 1) / 2)
  have hr₀0 : 0 < r₀ := by
    simpa only [r₀, Real.tanh_zero] using Real.tanh_lt_tanh_iff.mpr (half_pos hM1)
  have hr₀1 : r₀ < 1 := Real.tanh_lt_one ((M - 1) / 2)
  have hS0_eq : S0 = {w ∈ Metric.ball (0 : ℂ) 1 | r₀ < ‖w‖} := by
    ext w
    simp only [S0, mem_sep_iff]
    exact ⟨fun ⟨hw, h⟩ ↦ ⟨hw, (poincareDist_zero_right_gt_iff hw hM1).mp h⟩,
      fun ⟨hw, h⟩ ↦ ⟨hw, (poincareDist_zero_right_gt_iff hw hM1).mpr h⟩⟩
  have h_integrand_eq : EqOn (fun w : ℂ ↦ 1 / Real.cosh (poincareDist w 0 / 2) ^ 3)
      (fun w : ℂ ↦ (Real.sqrt (1 - ‖w‖ ^ 2)) ^ 3) S0 := by
    intro w hw
    dsimp only
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := hw.1
    rw [cosh_poincareDist_half hw_ball (Metric.mem_ball_self zero_lt_one)]
    simp only [norm_zero, sq, mul_zero, sub_zero, mul_one, starRingEnd_apply, star_zero, zero_mul,
      norm_one]
    have hsqrt_ne : Real.sqrt (1 - ‖w‖ ^ 2) ≠ 0 := by
      have hw1 : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw_ball
      have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      exact (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsqrt_ne]
  rw [setIntegral_congr_fun hS0_meas h_integrand_eq]
  have h_lint : (∫⁻ w in S0, ENNReal.ofReal ((Real.sqrt (1 - ‖w‖ ^ 2)) ^ 3) ∂hyperbolicArea) =
      ENNReal.ofReal (8 * Real.pi / Real.cosh ((M - 1) / 2)) := by
    have hS0_inter : S0 = Metric.ball (0 : ℂ) 1 ∩ {w | r₀ < ‖w‖} := hS0_eq
    rw [hS0_inter, ← lintegral_indicator
      (Metric.isOpen_ball.measurableSet.inter
        (isOpen_lt continuous_const continuous_norm).measurableSet)]
    have h_ind : ∀ w : ℂ,
        ((Metric.ball (0 : ℂ) 1 ∩ {u | r₀ < ‖u‖}).indicator
          (fun u : ℂ ↦ ENNReal.ofReal ((Real.sqrt (1 - ‖u‖ ^ 2)) ^ 3))) w =
        (Metric.ball (0 : ℂ) 1).indicator
          (fun u : ℂ ↦ (Ioi r₀).indicator
            (fun r : ℝ ↦ ENNReal.ofReal ((Real.sqrt (1 - r ^ 2)) ^ 3)) ‖u‖) w := by
      intro w
      by_cases hw : w ∈ Metric.ball (0 : ℂ) 1
      · by_cases hr : r₀ < ‖w‖
        · have hmem : w ∈ Metric.ball (0 : ℂ) 1 ∩ {u | r₀ < ‖u‖} := ⟨hw, hr⟩
          simp [indicator_of_mem hmem, indicator_of_mem hw, indicator_of_mem (mem_Ioi.mpr hr)]
        · have hnot : w ∉ Metric.ball (0 : ℂ) 1 ∩ {u | r₀ < ‖u‖} := fun h ↦ hr h.2
          simp [indicator_of_notMem hnot, indicator_of_mem hw,
            indicator_of_notMem (mem_Ioi.not.mpr hr)]
      · have hnot : w ∉ Metric.ball (0 : ℂ) 1 ∩ {u | r₀ < ‖u‖} := fun h ↦ hw h.1
        simp [indicator_of_notMem hnot, indicator_of_notMem hw]
    simp_rw [h_ind]
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
      integral_radial_hyperbolicArea
        (g := (Ioi r₀).indicator (fun r : ℝ ↦ ENNReal.ofReal ((Real.sqrt (1 - r ^ 2)) ^ 3)))
        ((ENNReal.measurable_ofReal.comp
          (((measurable_const.sub (measurable_id.pow_const 2)).sqrt).pow_const 3)).indicator
            measurableSet_Ioi)]
    have h_ioo : (∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (4 * r / (1 - r ^ 2) ^ 2) *
          (Ioi r₀).indicator (fun t : ℝ ↦ ENNReal.ofReal ((Real.sqrt (1 - t ^ 2)) ^ 3)) r) =
        ∫⁻ r in Ioo r₀ 1, ENNReal.ofReal (4 * r / Real.sqrt (1 - r ^ 2)) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext r
      by_cases hr1 : r ∈ Ioo (0 : ℝ) 1
      · by_cases hr2 : r₀ < r
        · have hmem : r ∈ Ioo r₀ 1 := ⟨hr2, hr1.2⟩
          simp only [indicator_of_mem hr1, indicator_of_mem hmem,
            indicator_of_mem (mem_Ioi.mpr hr2)]
          have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr1.1, hr1.2]
          rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg zero_le_four hr1.1.le) (sq_nonneg _))]
          congr 1
          have hsq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hpos.le
          have hsq_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          calc 4 * r / (1 - r ^ 2) ^ 2 * Real.sqrt (1 - r ^ 2) ^ 3
              = 4 * r / (Real.sqrt (1 - r ^ 2) ^ 2) ^ 2 * Real.sqrt (1 - r ^ 2) ^ 3 := by rw [hsq]
            _ = 4 * r / Real.sqrt (1 - r ^ 2) := by field_simp [hsq_ne]
        · have hnmem : r ∉ Ioo r₀ 1 := fun h ↦ hr2 h.1
          simp [indicator_of_mem hr1, indicator_of_notMem hnmem,
            indicator_of_notMem (mem_Ioi.not.mpr hr2)]
      · have hnmem : r ∉ Ioo r₀ 1 := fun h ↦ hr1 ⟨lt_trans hr₀0 h.1, h.2⟩
        simp [indicator_of_notMem hr1, indicator_of_notMem hnmem]
    rw [h_ioo, tail_radial_lintegral hr₀0 hr₀1, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hcosh_ne : Real.cosh ((M - 1) / 2) ≠ 0 := (Real.cosh_pos ((M - 1) / 2)).ne'
    have hident : 1 - r₀ ^ 2 = (1 / Real.cosh ((M - 1) / 2)) ^ 2 := by
      simp only [r₀, Real.tanh_eq_sinh_div_cosh]
      have hcs := Real.cosh_sq_sub_sinh_sq ((M - 1) / 2)
      field_simp [hcosh_ne]
      linarith
    rw [hident, Real.sqrt_sq (by positivity)]
    ring
  have h_nn : 0 ≤ᵐ[hyperbolicArea.restrict S0] fun w : ℂ ↦ (Real.sqrt (1 - ‖w‖ ^ 2)) ^ 3 := by
    filter_upwards with w
    exact pow_nonneg (Real.sqrt_nonneg _) 3
  rw [integral_eq_lintegral_of_nonneg_ae h_nn
    ((((continuous_const.sub (continuous_norm.pow 2)).sqrt).pow 3).aestronglyMeasurable),
    h_lint, ENNReal.toReal_ofReal (by positivity)]

/-- Boundary-strip hyperbolic area bound: for $0 < c \le C$ and $s > 0$,
$\mathrm{Area}_h(\{z \in \mathbb{D} : cs < 1 - |z|^2 < Cs\}) \le \frac{4\pi}{cs}$. -/
theorem hyperbolicArea_delta_strip_le {c C s : ℝ}
    (hc : 0 < c) (hcC : c ≤ C) (hs : 0 < s) :
    (hyperbolicArea {z ∈ Metric.ball (0 : ℂ) 1 |
        c * s < 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 < C * s}).toReal ≤
      4 * Real.pi / (c * s) := by
  have hC_pos : 0 < C := lt_of_lt_of_le hc hcC
  have hsub : {z ∈ Metric.ball (0 : ℂ) 1 | c * s < 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 < C * s} ⊆
      {z ∈ Metric.ball (0 : ℂ) 1 | c * s < 1 - ‖z‖ ^ 2} :=
    fun z ⟨hz, h1, _⟩ ↦ ⟨hz, h1⟩
  have hcs_pos : 0 < c * s := mul_pos hc hs
  by_cases hcs1 : 1 ≤ c * s
  · have hempty : {z ∈ Metric.ball (0 : ℂ) 1 | c * s < 1 - ‖z‖ ^ 2} = ∅ := by
      ext z
      simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hz
      have : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
      linarith
    have hzero : hyperbolicArea {z ∈ Metric.ball (0 : ℂ) 1 |
        c * s < 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 < C * s} = 0 := by
      apply measure_mono_null hsub
      rw [hempty, measure_empty]
    rw [hzero, ENNReal.toReal_zero]
    positivity
  · push Not at hcs1
    set ρ := Real.sqrt (1 - c * s)
    have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (sub_pos.mpr hcs1)
    have hρ1 : ρ < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (sub_nonneg.mpr hcs1.le) (by linarith)
    have hset : {z ∈ Metric.ball (0 : ℂ) 1 | c * s < 1 - ‖z‖ ^ 2} =
        {z ∈ Metric.ball (0 : ℂ) 1 | ‖z‖ < ρ} := by
      ext z
      simp only [mem_sep_iff]
      refine ⟨fun ⟨hz, h⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, h⟩ ↦ ⟨hz, ?_⟩⟩
      · have hsq : ‖z‖ ^ 2 < 1 - c * s := by linarith
        calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
          _ < Real.sqrt (1 - c * s) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      · have hsq : ‖z‖ ^ 2 < ρ ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg z), abs_of_pos hρ0]; exact h)
        rw [Real.sq_sqrt (sub_nonneg.mpr hcs1.le)] at hsq
        linarith
    have hmono : hyperbolicArea {z ∈ Metric.ball (0 : ℂ) 1 |
        c * s < 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 < C * s} ≤
        ENNReal.ofReal (4 * Real.pi / (c * s)) := by
      calc hyperbolicArea {z ∈ Metric.ball (0 : ℂ) 1 |
              c * s < 1 - ‖z‖ ^ 2 ∧ 1 - ‖z‖ ^ 2 < C * s}
          ≤ hyperbolicArea {z ∈ Metric.ball (0 : ℂ) 1 | c * s < 1 - ‖z‖ ^ 2} :=
            measure_mono hsub
        _ = hyperbolicArea {z ∈ Metric.ball (0 : ℂ) 1 | ‖z‖ < ρ} := by rw [hset]
        _ = ENNReal.ofReal (2 * Real.pi * (2 * ρ ^ 2 / (1 - ρ ^ 2))) :=
            hyperbolicArea_radial_ball hρ0.le hρ1
        _ ≤ ENNReal.ofReal (4 * Real.pi / (c * s)) := by
            apply ENNReal.ofReal_le_ofReal
            have hρsq : ρ ^ 2 = 1 - c * s := Real.sq_sqrt (sub_nonneg.mpr hcs1.le)
            rw [hρsq, show 1 - (1 - c * s) = c * s by ring]
            have hle1 : 1 - c * s ≤ 1 := by linarith
            calc 2 * Real.pi * (2 * (1 - c * s) / (c * s))
                = 4 * Real.pi * (1 - c * s) / (c * s) := by ring
              _ ≤ 4 * Real.pi * 1 / (c * s) := by
                  gcongr
              _ = 4 * Real.pi / (c * s) := by ring
    rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi / (c * s))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono

/-! ### 3. Boundary distance $\delta(z) = 1 - |z|^2$ and distortion estimates -/

/-- The boundary distance weight $\delta(z) = 1 - |z|^2$ on the open unit disk $\mathbb{D}$. -/
@[expose] noncomputable def diskDelta (z : ℂ) : ℝ :=
  1 - ‖z‖ ^ 2

/-- Definitional unfolding of `diskDelta`. -/
lemma diskDelta_def (z : ℂ) :
    diskDelta z = 1 - ‖z‖ ^ 2 :=
  rfl

/-- Simplification lemma for `diskDelta`. -/
@[simp]
lemma diskDelta_apply (z : ℂ) :
    diskDelta z = 1 - ‖z‖ ^ 2 :=
  rfl

/-- Positivity of $\delta(z) = 1 - |z|^2$ on the open unit disk. -/
lemma diskDelta_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < diskDelta z := by
  have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  rw [diskDelta_def]
  nlinarith [norm_nonneg z]

private lemma exp_poincareDist_zero_right {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Real.exp (poincareDist z 0) = (1 + ‖z‖) ^ 2 / diskDelta z := by
  have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  rw [poincareDist_zero_right hz, Real.exp_log (div_pos (by linarith) h1z)]
  rw [diskDelta_def]
  have hden : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith
  field_simp [h1z.ne', hden]
  ring

/-- Boundary distance comparison (`eq:d-5`): for any $z, w \in \mathbb{D}$ with
$d_{\mathbb{D}}(z, w) < M$ ($M > 0$),
$\frac{e^{-M}}{4}\delta(z) \le \delta(w) \le 4e^{M}\delta(z)$. -/
theorem hyperbolicDist_delta_ratio {z w : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1)
    {M : ℝ} (_hM : 0 < M) (hzw : poincareDist z w < M) :
    Real.exp (-M) / 4 * diskDelta z ≤ diskDelta w ∧
      diskDelta w ≤ 4 * Real.exp M * diskDelta z := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have h_one_side : ∀ {u v : ℂ}, u ∈ Metric.ball (0 : ℂ) 1 → v ∈ Metric.ball (0 : ℂ) 1 →
      poincareDist u v < M → diskDelta v ≤ 4 * Real.exp M * diskDelta u := by
    intro u v hu hv huv
    have hu1 : ‖u‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hu
    have hv1 : ‖v‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hv
    have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
    have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
    have hdu : 0 < diskDelta u := diskDelta_pos hu
    have hdv : 0 < diskDelta v := diskDelta_pos hv
    have htri : poincareDist u 0 ≤ M + poincareDist v 0 := by
      have ht := poincareDist_triangle hu h0 hv
      linarith
    have hexp := Real.exp_le_exp.mpr htri
    rw [exp_poincareDist_zero_right hu, Real.exp_add, exp_poincareDist_zero_right hv] at hexp
    have hv_sq : (1 + ‖v‖) ^ 2 ≤ 4 := by nlinarith
    have hu_sq : 1 ≤ (1 + ‖u‖) ^ 2 := by nlinarith
    have h1 : 1 / diskDelta u ≤ (1 + ‖u‖) ^ 2 / diskDelta u :=
      div_le_div_of_nonneg_right hu_sq hdu.le
    have h2 : Real.exp M * ((1 + ‖v‖) ^ 2 / diskDelta v) ≤ Real.exp M * (4 / diskDelta v) := by
      gcongr
    have h3 : 1 / diskDelta u ≤ Real.exp M * (4 / diskDelta v) := le_trans (le_trans h1 hexp) h2
    rw [div_le_iff₀ hdu] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hdv.le
    have hdv_ne : diskDelta v ≠ 0 := hdv.ne'
    have hmul : diskDelta v * (Real.exp M * (4 / diskDelta v) * diskDelta u) =
        4 * Real.exp M * diskDelta u := by
      field_simp [hdv_ne]
    linarith
  have hupper : diskDelta w ≤ 4 * Real.exp M * diskDelta z :=
    h_one_side hz hw hzw
  have hlower_raw : diskDelta z ≤ 4 * Real.exp M * diskDelta w :=
    h_one_side hw hz (poincareDist_comm w z ▸ hzw)
  have hlower : Real.exp (-M) / 4 * diskDelta z ≤ diskDelta w := by
    have hpos : 0 < Real.exp (-M) / 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlower_raw hpos.le
    have hexp_cancel : Real.exp (-M) / 4 * (4 * Real.exp M * diskDelta w) = diskDelta w := by
      calc Real.exp (-M) / 4 * (4 * Real.exp M * diskDelta w)
          = (Real.exp (-M) * Real.exp M) * diskDelta w := by ring
        _ = Real.exp (-M + M) * diskDelta w := by rw [← Real.exp_add]
        _ = diskDelta w := by simp
    linarith
  exact ⟨hlower, hupper⟩

/-- Angular and chordal boundary distortion bound (`eq:d-6`): for $z, w \in \mathbb{D}$ with
$|z| > 1/2$, $|w| > 1/2$, and $d_{\mathbb{D}}(z, w) < M$ ($M > 0$), there exists $b_M > 0$
depending only on $M$ such that
$|z/|z| - w/|w|| \le b_M \delta(z)$ and
$2 \arcsin(|z/|z| - w/|w|| / 2) \le \frac{\pi}{2} b_M \delta(z)$. -/
theorem hyperbolicDist_angular_bound {M : ℝ} (hM : 0 < M) :
    ∃ b_M > 0, ∀ {z w : ℂ},
      z ∈ Metric.ball (0 : ℂ) 1 → w ∈ Metric.ball (0 : ℂ) 1 →
      1 / 2 < ‖z‖ → 1 / 2 < ‖w‖ → poincareDist z w < M →
      ‖z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ)‖ ≤ b_M * diskDelta z ∧
        2 * Real.arcsin (‖z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ)‖ / 2) ≤
          (Real.pi / 2) * b_M * diskDelta z := by
  refine ⟨8 * Real.sqrt (Real.exp M) * Real.cosh (M / 2), by positivity, ?_⟩
  intro z w hz hw hz_half hw_half hzw
  have hz1 : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hw1 : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  have hdz : 0 < diskDelta z := diskDelta_pos hz
  have hdw : 0 < diskDelta w := diskDelta_pos hw
  have hdw_le : diskDelta w ≤ 4 * Real.exp M * diskDelta z :=
    (hyperbolicDist_delta_ratio hz hw hM hzw).2
  set ρ := Real.tanh (poincareDist z w / 2)
  have hρ_eq : ρ = ‖(z - w) / (1 - starRingEnd ℂ w * z)‖ :=
    tanh_poincareDist_half hz hw
  have hρ0 : 0 ≤ ρ := by
    rcases eq_or_lt_of_le (div_nonneg (poincareDist_nonneg z w) zero_le_two) with h0 | hpos
    · simp [ρ, ← h0]
    · exact le_of_lt (by simpa only [ρ, Real.tanh_zero] using Real.tanh_lt_tanh_iff.mpr hpos)
  have hρ_le : ρ ≤ Real.tanh (M / 2) := by
    rcases eq_or_lt_of_le (show poincareDist z w / 2 ≤ M / 2 by linarith) with heq | hlt
    · simp [ρ, heq]
    · exact le_of_lt (Real.tanh_lt_tanh_iff.mpr hlt)
  have hρ1 : ρ < 1 := Real.tanh_lt_one _
  have hden_ne : 1 - starRingEnd ℂ w * z ≠ 0 := by
    intro h0
    have heq : starRingEnd ℂ w * z = 1 := sub_eq_zero.mp h0 |>.symm
    have hnorm : ‖starRingEnd ℂ w * z‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, Complex.norm_conj] at hnorm
    nlinarith [norm_nonneg w, norm_nonneg z]
  have hdn_pos : 0 < ‖1 - starRingEnd ℂ w * z‖ := norm_pos_iff.mpr hden_ne
  have h1_sub_ρ : 1 - ρ ^ 2 = diskDelta z * diskDelta w / ‖1 - starRingEnd ℂ w * z‖ ^ 2 := by
    have h1 := TauCeti.one_sub_pseudoHyperbolicExpr_sq hz1 hw1
    simpa [ρ, hρ_eq, TauCeti.pseudoHyperbolicExpr_def, diskDelta_def] using h1
  have h1_sub_ρ_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hcosh_ne : Real.cosh (M / 2) ≠ 0 := (Real.cosh_pos (M / 2)).ne'
  have h1_sub_tanh : 1 - Real.tanh (M / 2) ^ 2 = (1 / Real.cosh (M / 2)) ^ 2 := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    have hcs := Real.cosh_sq_sub_sinh_sq (M / 2)
    field_simp [hcosh_ne]
    linarith
  have h1_sub_ge : (1 / Real.cosh (M / 2)) ^ 2 ≤ 1 - ρ ^ 2 := by
    rw [← h1_sub_tanh]
    nlinarith
  have hden_sq : ‖1 - starRingEnd ℂ w * z‖ ^ 2 = diskDelta z * diskDelta w / (1 - ρ ^ 2) := by
    rw [h1_sub_ρ]
    field_simp [hdn_pos.ne', hdz.ne', hdw.ne']
  have hden_sq_le : ‖1 - starRingEnd ℂ w * z‖ ^ 2 ≤
      (2 * Real.sqrt (Real.exp M) * Real.cosh (M / 2) * diskDelta z) ^ 2 := by
    rw [hden_sq]
    have hinv_le : 1 / (1 - ρ ^ 2) ≤ Real.cosh (M / 2) ^ 2 := by
      have hpos : 0 < (1 / Real.cosh (M / 2)) ^ 2 := by positivity
      calc 1 / (1 - ρ ^ 2) ≤ 1 / ((1 / Real.cosh (M / 2)) ^ 2) :=
            one_div_le_one_div_of_le hpos h1_sub_ge
        _ = Real.cosh (M / 2) ^ 2 := by field_simp [hcosh_ne]
    calc diskDelta z * diskDelta w / (1 - ρ ^ 2)
        = diskDelta z * diskDelta w * (1 / (1 - ρ ^ 2)) := by ring
      _ ≤ diskDelta z * (4 * Real.exp M * diskDelta z) * Real.cosh (M / 2) ^ 2 := by
          gcongr
      _ = 4 * Real.exp M * Real.cosh (M / 2) ^ 2 * diskDelta z ^ 2 := by ring
      _ = (2 * Real.sqrt (Real.exp M) * Real.cosh (M / 2) * diskDelta z) ^ 2 := by
          have hsq_exp : Real.sqrt (Real.exp M) ^ 2 = Real.exp M :=
            Real.sq_sqrt (Real.exp_pos M).le
          calc 4 * Real.exp M * Real.cosh (M / 2) ^ 2 * diskDelta z ^ 2
              = 4 * (Real.sqrt (Real.exp M) ^ 2) * Real.cosh (M / 2) ^ 2 * diskDelta z ^ 2 := by
                  rw [hsq_exp]
            _ = (2 * Real.sqrt (Real.exp M) * Real.cosh (M / 2) * diskDelta z) ^ 2 := by ring
  have hden_le : ‖1 - starRingEnd ℂ w * z‖ ≤
      2 * Real.sqrt (Real.exp M) * Real.cosh (M / 2) * diskDelta z := by
    have hnonneg : 0 ≤ 2 * Real.sqrt (Real.exp M) * Real.cosh (M / 2) * diskDelta z := by positivity
    nlinarith [hdn_pos]
  have hzw_norm : ‖z - w‖ ≤ 2 * Real.sqrt (Real.exp M) * Real.cosh (M / 2) * diskDelta z := by
    have hdiv : ‖z - w‖ = ρ * ‖1 - starRingEnd ℂ w * z‖ := by
      rw [hρ_eq, norm_div, div_mul_cancel₀ _ hdn_pos.ne']
    rw [hdiv]
    calc ρ * ‖1 - starRingEnd ℂ w * z‖
        ≤ 1 * ‖1 - starRingEnd ℂ w * z‖ := by gcongr
      _ ≤ 2 * Real.sqrt (Real.exp M) * Real.cosh (M / 2) * diskDelta z := by linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have hz_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
  have hw_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
  have h_decomp : z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ) =
      (z - w) / (‖z‖ : ℂ) + (w / (‖w‖ : ℂ)) * (((‖w‖ - ‖z‖ : ℝ) : ℂ) / (‖z‖ : ℂ)) := by
    rw [Complex.ofReal_sub]
    field_simp [hz_ne, hw_ne]
    ring
  have h_chord : ‖z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ)‖ ≤
      8 * Real.sqrt (Real.exp M) * Real.cosh (M / 2) * diskDelta z := by
    rw [h_decomp]
    have hunit : ‖w / (‖w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le, div_self hw_pos.ne']
    have hrev : |‖w‖ - ‖z‖| ≤ ‖z - w‖ := by
      simpa [norm_sub_rev] using abs_norm_sub_norm_le w z
    have hinv_z : ‖z‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hz_pos two_pos]
      linarith
    calc ‖(z - w) / (‖z‖ : ℂ) + (w / (‖w‖ : ℂ)) * (((‖w‖ - ‖z‖ : ℝ) : ℂ) / (‖z‖ : ℂ))‖
        ≤ ‖(z - w) / (‖z‖ : ℂ)‖ +
            ‖(w / (‖w‖ : ℂ)) * (((‖w‖ - ‖z‖ : ℝ) : ℂ) / (‖z‖ : ℂ))‖ := norm_add_le _ _
      _ = ‖z - w‖ * ‖z‖⁻¹ + |‖w‖ - ‖z‖| * ‖z‖⁻¹ := by
          rw [norm_mul, hunit, one_mul, norm_div, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hz_pos.le, Complex.norm_real, Real.norm_eq_abs,
            div_eq_mul_inv, div_eq_mul_inv]
      _ ≤ ‖z - w‖ * 2 + ‖z - w‖ * 2 := by gcongr
      _ = 4 * ‖z - w‖ := by ring
      _ ≤ 4 * (2 * Real.sqrt (Real.exp M) * Real.cosh (M / 2) * diskDelta z) := by gcongr
      _ = 8 * Real.sqrt (Real.exp M) * Real.cosh (M / 2) * diskDelta z := by ring
  refine ⟨h_chord, ?_⟩
  set d := ‖z / (‖z‖ : ℂ) - w / (‖w‖ : ℂ)‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hd2 : d ≤ 2 := by
    have hzu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']
    have hwu : ‖w / (‖w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le, div_self hw_pos.ne']
    calc d ≤ ‖z / (‖z‖ : ℂ)‖ + ‖w / (‖w‖ : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hzu, hwu]; norm_num
  have hx0 : 0 ≤ d / 2 := by linarith
  have hx1 : d / 2 ≤ 1 := by linarith
  have hθ0 : 0 ≤ Real.arcsin (d / 2) := Real.arcsin_nonneg.mpr hx0
  have hθpi : Real.arcsin (d / 2) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hjordan : (2 / Real.pi) * Real.arcsin (d / 2) ≤ d / 2 := by
    have h := Real.mul_le_sin hθ0 hθpi
    rwa [Real.sin_arcsin (by linarith) hx1] at h
  have harcsin_le : Real.arcsin (d / 2) ≤ (Real.pi / 2) * (d / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hjordan (by positivity : 0 ≤ Real.pi / 2)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcancel : Real.pi / 2 * (2 / Real.pi * Real.arcsin (d / 2)) = Real.arcsin (d / 2) := by
      field_simp [hpi_ne]
    linarith
  calc 2 * Real.arcsin (d / 2)
      ≤ 2 * ((Real.pi / 2) * (d / 2)) := by gcongr
    _ = (Real.pi / 2) * d := by ring
    _ ≤ (Real.pi / 2) * (8 * Real.sqrt (Real.exp M) * Real.cosh (M / 2) * diskDelta z) := by
        gcongr
    _ = (Real.pi / 2) * (8 * Real.sqrt (Real.exp M) * Real.cosh (M / 2)) * diskDelta z := by
        ring

end

end Papers.arxiv_2609_23804
