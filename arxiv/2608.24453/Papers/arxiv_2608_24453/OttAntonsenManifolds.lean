module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Giacomo Landi, "Unstable
   Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold",
   arXiv:2608.24453, https://arxiv.org/abs/2608.24453. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ott–Antonsen Manifold, Circle Wasserstein Tools, and Lipschitz Regularity

Formalizes the Ott–Antonsen (OA) invariant manifold $\mathcal{M}_{\mathrm{OA}}$ for the
Kuramoto mean-field limit (`arXiv:2608.24453`), the reduced OA trajectory $\beta(t)$,
$p$-Wasserstein estimates and exponent comparison on $\mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$,
and Lipschitz regularity of $(\alpha, \beta) \mapsto f_{\alpha, \beta}\,\mathrm{d}\theta$
(`\label{lips_wrt_wass}`).

Main declarations: `oaDensityReal`, `oaDensity`, `oaMeasure`, `oaWasserstein`,
`diracWasserstein`, `oaManifold`, `oaBeta`, `dist_addCircle_le_pi`,
`wassersteinEDist_dirac_rpow_le_integral`, `wassersteinEDist_withDensity_rpow_le_l1`,
`wassersteinEDist_mono_of_le`, `wassersteinEDist_le_pi_mul_rpow_of_le`,
`oaMeasure_lipschitz_wasserstein_explicit`, `oaMeasure_lipschitz_wasserstein`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_24453

/-- Positivity of `2 * π` for the circle `AddCircle (2 * Real.pi)`. -/
local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Ott–Antonsen Density, Measure, Wasserstein Space, and Reduced ODE -/

section OADensity

/-- Poisson-kernel Ott–Antonsen density on `ℝ`:
`f_{α, β}(θ) = (1 / (2π)) * (1 - β^2) / (1 - 2 β cos (α + θ) + β^2)`. -/
noncomputable def oaDensityReal (α β θ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ((1 - β ^ 2) / (1 - 2 * β * Real.cos (α + θ) + β ^ 2))

theorem oaDensityReal_def (α β θ : ℝ) :
    oaDensityReal α β θ =
      (1 / (2 * Real.pi)) * ((1 - β ^ 2) / (1 - 2 * β * Real.cos (α + θ) + β ^ 2)) := by rfl

@[simp] theorem oaDensityReal_beta_zero (α θ : ℝ) :
    oaDensityReal α 0 θ = (2 * Real.pi)⁻¹ := by simp [oaDensityReal_def]

theorem oaDensityReal_add_left (α β θ : ℝ) :
    oaDensityReal α β θ = oaDensityReal 0 β (α + θ) := by simp [oaDensityReal_def]

theorem oaDensityReal_neg (β θ : ℝ) :
    oaDensityReal 0 β (-θ) = oaDensityReal 0 β θ := by simp [oaDensityReal_def, Real.cos_neg]

theorem oaDensityReal_periodic (α β : ℝ) :
    Function.Periodic (oaDensityReal α β) (2 * Real.pi) := fun θ ↦ by
  rw [oaDensityReal_def, oaDensityReal_def,
    show α + (θ + 2 * Real.pi) = (α + θ) + 2 * Real.pi by ring, Real.cos_add_two_pi]

private theorem oaDensityReal_denom_ge {β : ℝ} (hβ0 : 0 ≤ β) (x : ℝ) :
    (1 - β) ^ 2 ≤ 1 - 2 * β * Real.cos x + β ^ 2 := by nlinarith [Real.cos_le_one x]

theorem oaDensityReal_denom_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x : ℝ) :
    0 < 1 - 2 * β * Real.cos x + β ^ 2 :=
  lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hβ1)) (oaDensityReal_denom_ge hβ0 x)

theorem oaDensityReal_pos (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ : ℝ) :
    0 < oaDensityReal α β θ := by
  rw [oaDensityReal_def]
  have : 0 < 1 - β ^ 2 := by nlinarith
  have := oaDensityReal_denom_pos hβ0 hβ1 (α + θ); positivity

theorem oaDensityReal_nonneg (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ : ℝ) :
    0 ≤ oaDensityReal α β θ := (oaDensityReal_pos α hβ0 hβ1 θ).le

@[continuity, fun_prop]
theorem continuous_oaDensityReal (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Continuous (oaDensityReal α β) := by
  simp_rw [funext (oaDensityReal_def α β)]
  exact continuous_const.mul (Continuous.div continuous_const (by fun_prop)
    fun θ ↦ (oaDensityReal_denom_pos hβ0 hβ1 (α + θ)).ne')

private lemma integral_oaDensityReal_zero {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), oaDensityReal 0 β θ = 1 := by
  let w : ℂ := (β : ℂ)
  have havg := (diffContOnCl_const (s := Metric.ball (0 : ℂ) 1)
    (c := (1 : ℂ))).circleAverage_poissonKernel_smul' (w := w)
    (by simpa [w, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hβ0] using hβ1)
  have hker : ∀ θ : ℝ,
      ((‖circleMap 0 1 θ - 0‖ ^ 2 - ‖w - 0‖ ^ 2) / ‖(circleMap 0 1 θ - 0) - (w - 0)‖ ^ 2) =
        2 * Real.pi * oaDensityReal 0 β θ := fun θ ↦ by
    have hdiff : ‖circleMap 0 1 θ - w‖ ^ 2 = 1 - 2 * β * Real.cos θ + β ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, w, Complex.sub_re,
        Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    simp only [sub_zero, norm_circleMap_zero, abs_one, one_pow, w, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hβ0, hdiff, oaDensityReal_def, zero_add]
    field_simp [Real.two_pi_pos.ne']
  have hca : Real.circleAverage
      (fun z ↦ ((‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2) / ‖(z - 0) - (w - 0)‖ ^ 2) • (1 : ℂ)) 0 1 =
      (((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi * oaDensityReal 0 β θ) : ℝ) : ℂ) := by
    rw [Real.circleAverage_def, Complex.real_smul]
    simp_rw [hker, Complex.real_smul, mul_one, intervalIntegral.integral_ofReal]; push_cast; ring
  have hre := congrArg Complex.re (havg.symm.trans hca)
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne',
    one_mul] at hre
  exact hre.symm

theorem integral_oaDensityReal (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), oaDensityReal α β θ = 1 := by
  rw [show (fun θ ↦ oaDensityReal α β θ) = fun θ ↦ oaDensityReal 0 β (θ + α) from
      funext fun θ ↦ by rw [oaDensityReal_add_left, add_comm],
    intervalIntegral.integral_comp_add_right _ α, zero_add, add_comm (2 * Real.pi) α,
    (oaDensityReal_periodic 0 β).intervalIntegral_add_eq α 0, zero_add]
  exact integral_oaDensityReal_zero hβ0 hβ1

theorem integral_oaDensityReal_eq_one (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (a : ℝ) :
    ∫ θ in a..(a + 2 * Real.pi), oaDensityReal α β θ = 1 := by
  rw [(oaDensityReal_periodic α β).intervalIntegral_add_eq a 0, zero_add]
  exact integral_oaDensityReal α hβ0 hβ1

theorem integral_oaDensityReal_neg_pi_pi (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∫ θ in (-Real.pi)..Real.pi, oaDensityReal α β θ = 1 := by
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    integral_oaDensityReal_eq_one α hβ0 hβ1 (-Real.pi)

/-- Ott–Antonsen density descended to the circle `AddCircle (2 * Real.pi)`. -/
noncomputable def oaDensity (α β : ℝ) : AddCircle (2 * Real.pi) → ℝ :=
  (oaDensityReal_periodic α β).lift

theorem oaDensity_def (α β : ℝ) : oaDensity α β = (oaDensityReal_periodic α β).lift := by rfl

@[simp] theorem oaDensity_mk (α β θ : ℝ) :
    oaDensity α β (θ : AddCircle (2 * Real.pi)) = oaDensityReal α β θ := by
  rw [oaDensity_def, Function.Periodic.lift_coe]

@[simp] theorem oaDensity_beta_zero (α : ℝ) (θ : AddCircle (2 * Real.pi)) :
    oaDensity α 0 θ = (2 * Real.pi)⁻¹ := by
  induction θ using QuotientAddGroup.induction_on with | H x => simp

theorem oaDensity_add_const (α β : ℝ) (θ : AddCircle (2 * Real.pi)) :
    oaDensity 0 β (θ + (α : AddCircle (2 * Real.pi))) = oaDensity α β θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    rw [← QuotientAddGroup.mk_add, oaDensity_mk, oaDensity_mk, add_comm, ← oaDensityReal_add_left]

theorem oaDensity_pos (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ : AddCircle (2 * Real.pi)) : 0 < oaDensity α β θ := by
  induction θ using QuotientAddGroup.induction_on with | H x => exact oaDensityReal_pos α hβ0 hβ1 x

theorem oaDensity_nonneg (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ : AddCircle (2 * Real.pi)) : 0 ≤ oaDensity α β θ := (oaDensity_pos α hβ0 hβ1 θ).le

@[continuity, fun_prop]
theorem continuous_oaDensity (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Continuous (oaDensity α β) := by
  rw [continuous_coinduced_dom]
  change Continuous fun θ : ℝ ↦ oaDensity α β (θ : AddCircle (2 * Real.pi))
  simp_rw [oaDensity_mk]; exact continuous_oaDensityReal α hβ0 hβ1

theorem integrable_oaDensity (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Integrable (oaDensity α β) (volume : Measure (AddCircle (2 * Real.pi))) :=
  (continuous_oaDensity α hβ0 hβ1).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_oaDensity (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∫ θ : AddCircle (2 * Real.pi), oaDensity α β θ ∂volume = 1 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (oaDensity α β), zero_add]
  simpa only [oaDensity_mk] using integral_oaDensityReal α hβ0 hβ1

end OADensity

section OAMeasure

/-- The Ott–Antonsen probability measure `f_{α, β}(θ) dθ` on `AddCircle (2 * Real.pi)`. -/
noncomputable def oaMeasure (α β : ℝ) : Measure (AddCircle (2 * Real.pi)) :=
  (volume : Measure (AddCircle (2 * Real.pi))).withDensity
    (fun θ ↦ ENNReal.ofReal (oaDensity α β θ))

theorem oaMeasure_def (α β : ℝ) :
    oaMeasure α β = (volume : Measure (AddCircle (2 * Real.pi))).withDensity
      (fun θ ↦ ENNReal.ofReal (oaDensity α β θ)) := by rfl

theorem oaMeasure_apply (α β : ℝ) {s : Set (AddCircle (2 * Real.pi))} (hs : MeasurableSet s) :
    oaMeasure α β s = ∫⁻ θ in s, ENNReal.ofReal (oaDensity α β θ) := by
  rw [oaMeasure_def, withDensity_apply _ hs]

theorem isProbabilityMeasure_oaMeasure (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    IsProbabilityMeasure (oaMeasure α β) := ⟨by
  rw [oaMeasure_apply α β MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_oaDensity α hβ0 hβ1)
      (.of_forall fun θ ↦ oaDensity_nonneg α hβ0 hβ1 θ),
    integral_oaDensity α hβ0 hβ1, ENNReal.ofReal_one]⟩

@[simp] theorem oaMeasure_univ (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    oaMeasure α β Set.univ = 1 :=
  @measure_univ _ _ (oaMeasure α β) (isProbabilityMeasure_oaMeasure α hβ0 hβ1)

theorem oaMeasure_beta_zero (α : ℝ) : oaMeasure α 0 = AddCircle.haarAddCircle := by
  rw [oaMeasure_def]; simp only [oaDensity_beta_zero, withDensity_const]
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one, one_smul]

theorem oaMeasure_add_int_mul_two_pi (α β : ℝ) (k : ℤ) :
    oaMeasure (α + k * (2 * Real.pi)) β = oaMeasure α β := by
  rw [oaMeasure_def, oaMeasure_def]; congr 1; ext θ
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    simp only [oaDensity_mk, oaDensityReal_def]
    rw [show α + k * (2 * Real.pi) + x = (α + x) + (k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]

theorem oaMeasure_map_sub_const (α β : ℝ) :
    (oaMeasure 0 β).map (fun θ : AddCircle (2 * Real.pi) ↦ θ - (α : AddCircle (2 * Real.pi))) =
      oaMeasure α β := by
  ext s hs
  have hmeas : Measurable (fun θ : AddCircle (2 * Real.pi) ↦ θ - (α : AddCircle (2 * Real.pi))) :=
    measurable_id.sub measurable_const
  rw [Measure.map_apply hmeas hs, oaMeasure_apply 0 β (hmeas hs), oaMeasure_apply α β hs,
    ← lintegral_indicator (hmeas hs), ← (measurePreserving_add_right
      (volume : Measure (AddCircle (2 * Real.pi))) (α : AddCircle (2 * Real.pi))).lintegral_comp_emb
      (MeasurableEquiv.addRight (α : AddCircle (2 * Real.pi))).measurableEmbedding,
    ← lintegral_indicator hs]
  refine lintegral_congr fun θ ↦ ?_; by_cases hθ : θ ∈ s <;> simp [hθ, oaDensity_add_const]

theorem hasFiniteMoment_oaMeasure (p : ℝ≥0∞) (α β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    TauCeti.HasFiniteMoment p (oaMeasure α β) := by
  have : IsProbabilityMeasure (oaMeasure α β) := isProbabilityMeasure_oaMeasure α hβ0 hβ1
  exact TauCeti.hasFiniteMoment_of_boundedSpace (p := p) (oaMeasure α β)

theorem hasFiniteMoment_diracProba (p : ℝ≥0∞) (q : AddCircle (2 * Real.pi)) :
    TauCeti.HasFiniteMoment p
      ((MeasureTheory.diracProba q : ProbabilityMeasure (AddCircle (2 * Real.pi))) :
        Measure (AddCircle (2 * Real.pi))) := by
  simpa only [MeasureTheory.diracProba, ProbabilityMeasure.coe_mk] using
    TauCeti.hasFiniteMoment_dirac p q

/-- The Ott–Antonsen measure as an element of `TauCeti.WassersteinSpace p (AddCircle (2 * π))`. -/
noncomputable def oaWasserstein (p : ℝ≥0∞) (α β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    TauCeti.WassersteinSpace p (AddCircle (2 * Real.pi)) :=
  TauCeti.WassersteinSpace.mk ⟨oaMeasure α β, isProbabilityMeasure_oaMeasure α hβ0 hβ1⟩
    (hasFiniteMoment_oaMeasure p α β hβ0 hβ1)

theorem oaWasserstein_def (p : ℝ≥0∞) (α β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    oaWasserstein p α β hβ0 hβ1 = TauCeti.WassersteinSpace.mk
      ⟨oaMeasure α β, isProbabilityMeasure_oaMeasure α hβ0 hβ1⟩
      (hasFiniteMoment_oaMeasure p α β hβ0 hβ1) := by rfl

@[simp] theorem oaWasserstein_apply (p : ℝ≥0∞) (α β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (oaWasserstein p α β hβ0 hβ1 : ProbabilityMeasure (AddCircle (2 * Real.pi))) =
      ⟨oaMeasure α β, isProbabilityMeasure_oaMeasure α hβ0 hβ1⟩ := by
  rw [oaWasserstein_def]
  exact TauCeti.WassersteinSpace.coe_mk
    (⟨oaMeasure α β, isProbabilityMeasure_oaMeasure α hβ0 hβ1⟩ :
      ProbabilityMeasure (AddCircle (2 * Real.pi))) _

/-- The Dirac measure at `q ∈ AddCircle (2 * π)` as an element of `TauCeti.WassersteinSpace`. -/
noncomputable def diracWasserstein (p : ℝ≥0∞) (q : AddCircle (2 * Real.pi)) :
    TauCeti.WassersteinSpace p (AddCircle (2 * Real.pi)) :=
  TauCeti.WassersteinSpace.mk (MeasureTheory.diracProba q) (hasFiniteMoment_diracProba p q)

theorem diracWasserstein_def (p : ℝ≥0∞) (q : AddCircle (2 * Real.pi)) : diracWasserstein p q =
    TauCeti.WassersteinSpace.mk (MeasureTheory.diracProba q) (hasFiniteMoment_diracProba p q) := by
  rfl

@[simp] theorem diracWasserstein_apply (p : ℝ≥0∞) (q : AddCircle (2 * Real.pi)) :
    (diracWasserstein p q : ProbabilityMeasure (AddCircle (2 * Real.pi))) =
      MeasureTheory.diracProba q := by rw [diracWasserstein_def, TauCeti.WassersteinSpace.coe_mk]

/-- The Ott–Antonsen manifold restricted to `β ∈ [0, βtilde]`, embedded in
`TauCeti.WassersteinSpace p (AddCircle (2 * Real.pi))`. -/
def oaManifold (p : ℝ≥0∞) (βtilde : ℝ) (hβtilde : βtilde < 1) :
    Set (TauCeti.WassersteinSpace p (AddCircle (2 * Real.pi))) :=
  { μ | ∃ α ∈ Set.Icc (-Real.pi) Real.pi, ∃ β : ℝ, ∃ hβ0 : 0 ≤ β, ∃ hβle : β ≤ βtilde,
    μ = oaWasserstein p α β hβ0 (lt_of_le_of_lt hβle hβtilde) }

theorem oaManifold_def (p : ℝ≥0∞) (βtilde : ℝ) (hβtilde : βtilde < 1) :
    oaManifold p βtilde hβtilde =
      { μ | ∃ α ∈ Set.Icc (-Real.pi) Real.pi, ∃ β : ℝ, ∃ hβ0 : 0 ≤ β, ∃ hβle : β ≤ βtilde,
        μ = oaWasserstein p α β hβ0 (lt_of_le_of_lt hβle hβtilde) } := by rfl

@[simp] theorem mem_oaManifold_iff (p : ℝ≥0∞) (βtilde : ℝ) (hβtilde : βtilde < 1)
    (μ : TauCeti.WassersteinSpace p (AddCircle (2 * Real.pi))) :
    μ ∈ oaManifold p βtilde hβtilde ↔
      ∃ α ∈ Set.Icc (-Real.pi) Real.pi, ∃ β : ℝ, ∃ hβ0 : 0 ≤ β, ∃ hβle : β ≤ βtilde,
        μ = oaWasserstein p α β hβ0 (lt_of_le_of_lt hβle hβtilde) := by rfl

end OAMeasure

section OAReducedODE

/-- Explicit trajectory `β(t) = β₀ / √(β₀^2 + (1 - β₀^2) e^{-K t})` solving the reduced
Ott–Antonsen ODE `\dot{β} = (K / 2) β (1 - β^2)`. -/
noncomputable def oaBeta (K β₀ t : ℝ) : ℝ :=
  β₀ / Real.sqrt (β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-K * t))

theorem oaBeta_def (K β₀ t : ℝ) :
    oaBeta K β₀ t = β₀ / Real.sqrt (β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-K * t)) := by rfl

@[simp] theorem oaBeta_zero (K β₀ : ℝ) : oaBeta K β₀ 0 = β₀ := by simp [oaBeta_def]
@[simp] theorem oaBeta_beta_zero (K t : ℝ) : oaBeta K 0 t = 0 := by simp [oaBeta_def]

theorem oaBeta_radicand_pos (K : ℝ) {β₀ : ℝ} (hβ0 : 0 ≤ β₀) (hβ1 : β₀ < 1) (t : ℝ) :
    0 < β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-K * t) := by
  have : 0 < (1 - β₀ ^ 2) * Real.exp (-K * t) := mul_pos (by nlinarith) (Real.exp_pos _)
  nlinarith [sq_nonneg β₀]

theorem oaBeta_pos {K β₀ : ℝ} (hβ0 : 0 < β₀) (hβ1 : β₀ < 1) (t : ℝ) : 0 < oaBeta K β₀ t :=
  div_pos hβ0 (Real.sqrt_pos.mpr (oaBeta_radicand_pos K hβ0.le hβ1 t))

theorem oaBeta_nonneg {K β₀ : ℝ} (hβ0 : 0 ≤ β₀) (t : ℝ) : 0 ≤ oaBeta K β₀ t :=
  div_nonneg hβ0 (Real.sqrt_nonneg _)

theorem oaBeta_lt_one {K β₀ : ℝ} (hβ0 : 0 ≤ β₀) (hβ1 : β₀ < 1) (t : ℝ) : oaBeta K β₀ t < 1 := by
  rw [oaBeta_def, div_lt_one (Real.sqrt_pos.mpr (oaBeta_radicand_pos K hβ0 hβ1 t))]
  have h1 : 0 < 1 - β₀ ^ 2 := by nlinarith
  exact Real.lt_sqrt_of_sq_lt (by linarith [mul_pos h1 (Real.exp_pos (-K * t))])

theorem oaBeta_mem_Ioo {K β₀ : ℝ} (hβ0 : 0 < β₀) (hβ1 : β₀ < 1) (t : ℝ) :
    oaBeta K β₀ t ∈ Set.Ioo 0 1 := ⟨oaBeta_pos hβ0 hβ1 t, oaBeta_lt_one hβ0.le hβ1 t⟩

theorem hasDerivAt_oaBeta (K : ℝ) {β₀ : ℝ} (hβ0 : 0 ≤ β₀) (hβ1 : β₀ < 1) (t : ℝ) :
    HasDerivAt (oaBeta K β₀) ((K / 2) * oaBeta K β₀ t * (1 - oaBeta K β₀ t ^ 2)) t := by
  rcases eq_or_lt_of_le hβ0 with rfl | hpos
  · simp_rw [funext (oaBeta_beta_zero K)]; simpa using hasDerivAt_const t (0 : ℝ)
  have hrad := oaBeta_radicand_pos K hβ0 hβ1 t
  have hexp : HasDerivAt (fun s ↦ Real.exp (-K * s)) (Real.exp (-K * t) * (-K)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-K)).exp
  refine ((((((hexp.const_mul (1 - β₀ ^ 2)).const_add (β₀ ^ 2)).sqrt hrad.ne').inv
    (Real.sqrt_pos.mpr hrad).ne').const_mul β₀).congr_of_eventuallyEq
    (.of_forall fun s ↦ by simp only [oaBeta_def, div_eq_mul_inv, Pi.inv_apply])).congr_deriv ?_
  rw [oaBeta_def, div_pow, Real.sq_sqrt hrad.le, one_sub_div hrad.ne']
  field_simp [(Real.sqrt_pos.mpr hrad).ne', hrad.ne']; ring

theorem one_sub_oaBeta_sq_le {K β₀ : ℝ} (hβ0 : 0 < β₀) (hβ1 : β₀ < 1) (t : ℝ) :
    1 - oaBeta K β₀ t ^ 2 ≤ ((1 - β₀ ^ 2) / β₀ ^ 2) * Real.exp (-K * t) := by
  have hrad := oaBeta_radicand_pos K hβ0.le hβ1 t
  rw [oaBeta_def, div_pow, Real.sq_sqrt hrad.le, one_sub_div hrad.ne',
    show β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-K * t) - β₀ ^ 2 =
      (1 - β₀ ^ 2) * Real.exp (-K * t) by ring, div_mul_eq_mul_div]
  have hnum : 0 ≤ (1 - β₀ ^ 2) * Real.exp (-K * t) := mul_nonneg (by nlinarith) (Real.exp_pos _).le
  exact div_le_div_of_nonneg_left hnum (sq_pos_of_pos hβ0) (le_add_of_nonneg_right hnum)

theorem one_sub_oaBeta_le {K β₀ : ℝ} (hβ0 : 0 < β₀) (hβ1 : β₀ < 1) (t : ℝ) :
    1 - oaBeta K β₀ t ≤ ((1 - β₀ ^ 2) / β₀ ^ 2) * Real.exp (-K * t) := by
  have h0 := oaBeta_nonneg (K := K) hβ0.le t; have h1 := oaBeta_lt_one (K := K) hβ0.le hβ1 t
  exact (sub_le_sub_left (by nlinarith : oaBeta K β₀ t ^ 2 ≤ oaBeta K β₀ t) 1).trans
    (one_sub_oaBeta_sq_le hβ0 hβ1 t)

theorem tendsto_oaBeta_atBot {K β₀ : ℝ} (hK : 0 < K) (hβ0 : 0 ≤ β₀) (hβ1 : β₀ < 1) :
    Tendsto (oaBeta K β₀) atBot (𝓝 0) := by
  rcases eq_or_lt_of_le hβ0 with rfl | hpos
  · simp_rw [funext (oaBeta_beta_zero K)]; exact tendsto_const_nhds
  have hrad := tendsto_atTop_add_const_left _ (β₀ ^ 2)
    ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg
      (neg_lt_zero.mpr hK))).const_mul_atTop (by nlinarith : 0 < 1 - β₀ ^ 2))
  rw [funext (oaBeta_def K β₀)]
  exact (tendsto_const_nhds (x := β₀)).div_atTop
    ((Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun _ hx ↦
      (Real.le_sqrt_of_sq_le hx).trans' (le_max_right 0 b)⟩).comp hrad)

theorem tendsto_oaBeta_atTop {K β₀ : ℝ} (hK : 0 < K) (hβ0 : 0 < β₀) :
    Tendsto (oaBeta K β₀) atTop (𝓝 1) := by
  have hrad := (tendsto_const_nhds (x := β₀ ^ 2)).add
    ((tendsto_const_nhds (x := 1 - β₀ ^ 2)).mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hK))))
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-K * t)))
      atTop (𝓝 β₀) := by
    simpa only [Function.comp_def, id_eq, mul_zero, add_zero, Real.sqrt_sq hβ0.le] using
      (Real.continuous_sqrt.tendsto _).comp hrad
  rw [funext (oaBeta_def K β₀)]
  simpa only [div_eq_mul_inv, mul_inv_cancel₀ hβ0.ne'] using
    (tendsto_const_nhds (x := β₀)).mul (hsqrt.inv₀ hβ0.ne')

end OAReducedODE

/-! ### 2. General Circle Wasserstein Bounds and Exponent Comparison -/

section CircleWasserstein

theorem dist_addCircle_le_pi (x y : AddCircle (2 * Real.pi)) : dist x y ≤ Real.pi := by
  rw [dist_eq_norm]; simpa [abs_of_pos Real.two_pi_pos] using
    AddCircle.norm_le_half_period (2 * Real.pi) Real.two_pi_pos.ne' (x := x - y)

private lemma edist_addCircle_le_pi (x y : AddCircle (2 * Real.pi)) :
    edist x y ≤ ENNReal.ofReal Real.pi := by
  rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (dist_addCircle_le_pi x y)

theorem wassersteinEDist_dirac_rpow_eq_integral (μ : Measure (AddCircle (2 * Real.pi)))
    [IsProbabilityMeasure μ] (q : AddCircle (2 * Real.pi)) {p : ℝ} (hp : 1 ≤ p) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (Measure.dirac q)).toReal ^ p =
      ∫ θ, dist θ q ^ p ∂μ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hrpow : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (Measure.dirac q) ^ p =
      ∫⁻ θ, edist θ q ^ p ∂μ := by
    have he := TauCeti.eLpNorm_rpow_eq_lintegral (ENNReal.ofReal_ne_zero_iff.mpr hp_pos)
      ENNReal.ofReal_ne_top (μ := μ)
      (@measurable_edist_left (AddCircle (2 * Real.pi)) _ _ _ q).aemeasurable
    rw [← TauCeti.wassersteinEDist_dirac_right measurable_edist (ENNReal.ofReal p) μ q] at he
    simpa only [ENNReal.toReal_ofReal hp_pos.le] using he
  have hint : Integrable (fun θ : AddCircle (2 * Real.pi) ↦ dist θ q ^ p) μ :=
    ((continuous_id.dist continuous_const).rpow_const fun _ ↦
      Or.inr hp_pos.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ENNReal.toReal_rpow, hrpow,
    show ∫⁻ θ, edist θ q ^ p ∂μ = ENNReal.ofReal (∫ θ, dist θ q ^ p ∂μ) by
      rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
      exact lintegral_congr fun θ ↦ by
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp_pos.le],
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]

theorem wassersteinEDist_dirac_rpow_le_integral (μ : Measure (AddCircle (2 * Real.pi)))
    [IsProbabilityMeasure μ] (q : AddCircle (2 * Real.pi)) {p : ℝ} (hp : 1 ≤ p) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (Measure.dirac q)).toReal ^ p ≤
      ∫ θ, dist θ q ^ p ∂μ := (wassersteinEDist_dirac_rpow_eq_integral μ q hp).le

theorem wassersteinEDist_withDensity_rpow_le_l1 {f₁ f₂ : AddCircle (2 * Real.pi) → ℝ}
    (hf₁_int : Integrable f₁ (volume : Measure (AddCircle (2 * Real.pi))))
    (hf₂_int : Integrable f₂ (volume : Measure (AddCircle (2 * Real.pi))))
    (hf₁_nn : ∀ θ, 0 ≤ f₁ θ) (hf₂_nn : ∀ θ, 0 ≤ f₂ θ)
    (hf₁_one : ∫ θ : AddCircle (2 * Real.pi), f₁ θ ∂volume = 1)
    (hf₂_one : ∫ θ : AddCircle (2 * Real.pi), f₂ θ ∂volume = 1) {p : ℝ} (hp : 1 ≤ p) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      ((volume : Measure (AddCircle (2 * Real.pi))).withDensity (fun θ ↦ ENNReal.ofReal (f₁ θ)))
      ((volume : Measure (AddCircle (2 * Real.pi))).withDensity
        (fun θ ↦ ENNReal.ofReal (f₂ θ)))).toReal ^ p ≤
      (Real.pi ^ p / 2) * ∫ θ : AddCircle (2 * Real.pi), |f₁ θ - f₂ θ| ∂volume := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let ν₀ : Measure (AddCircle (2 * Real.pi)) := volume
  let h : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ min (f₁ θ) (f₂ θ)
  let r₁ : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ f₁ θ - h θ
  let r₂ : AddCircle (2 * Real.pi) → ℝ := fun θ ↦ f₂ θ - h θ
  have hh_nn : ∀ θ, 0 ≤ h θ := fun θ ↦ le_min (hf₁_nn θ) (hf₂_nn θ)
  have hr₁_nn : ∀ θ, 0 ≤ r₁ θ := fun θ ↦ sub_nonneg.mpr (min_le_left _ _)
  have hr₂_nn : ∀ θ, 0 ≤ r₂ θ := fun θ ↦ sub_nonneg.mpr (min_le_right _ _)
  have hh_int : Integrable h ν₀ :=
    hf₁_int.mono' (hf₁_int.aestronglyMeasurable.inf hf₂_int.aestronglyMeasurable)
      (.of_forall fun θ ↦ by rw [Real.norm_of_nonneg (hh_nn θ)]; exact min_le_left _ _)
  have hr₁_int : Integrable r₁ ν₀ := hf₁_int.sub hh_int
  have hr₂_int : Integrable r₂ ν₀ := hf₂_int.sub hh_int
  have habs_eq : ∀ θ, |f₁ θ - f₂ θ| = r₁ θ + r₂ θ := fun θ ↦ by
    rcases le_total (f₁ θ) (f₂ θ) with hle | hle
    · simp only [r₁, r₂, h, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · simp only [r₁, r₂, h, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
  have hr_eq : ∫ θ, r₁ θ ∂ν₀ = ∫ θ, r₂ θ ∂ν₀ := by
    rw [integral_sub hf₁_int hh_int, integral_sub hf₂_int hh_int, hf₁_one, hf₂_one]
  let m : ℝ := ∫ θ, r₁ θ ∂ν₀
  have hm_nn : 0 ≤ m := integral_nonneg hr₁_nn
  have hm_eq : 2 * m = ∫ θ, |f₁ θ - f₂ θ| ∂ν₀ := by
    rw [show 2 * m = ∫ θ, r₁ θ ∂ν₀ + ∫ θ, r₂ θ ∂ν₀ by dsimp [m]; linarith,
      ← integral_add hr₁_int hr₂_int]; simp_rw [habs_eq]
  let σ := ν₀.withDensity (fun θ ↦ ENNReal.ofReal (h θ))
  let τ₁ := ν₀.withDensity (fun θ ↦ ENNReal.ofReal (r₁ θ))
  let τ₂ := ν₀.withDensity (fun θ ↦ ENNReal.ofReal (r₂ θ))
  have hsplit : ∀ {f r : AddCircle (2 * Real.pi) → ℝ}, (∀ θ, 0 ≤ r θ) → (∀ θ, h θ + r θ = f θ) →
      ν₀.withDensity (fun θ ↦ ENNReal.ofReal (f θ)) =
        σ + ν₀.withDensity (fun θ ↦ ENNReal.ofReal (r θ)) := fun hr_nn hfr ↦ by
    ext s hs; simp only [σ, add_apply, withDensity_apply _ hs]
    rw [← lintegral_add_left' hh_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal.restrict]
    exact setLIntegral_congr_fun hs fun θ _ ↦ by
      rw [← ENNReal.ofReal_add (hh_nn θ) (hr_nn θ), hfr θ]
  have hμ₁_split : ν₀.withDensity (fun θ ↦ ENNReal.ofReal (f₁ θ)) = σ + τ₁ :=
    hsplit hr₁_nn fun θ ↦ by dsimp [r₁]; ring
  have hμ₂_split : ν₀.withDensity (fun θ ↦ ENNReal.ofReal (f₂ θ)) = σ + τ₂ :=
    hsplit hr₂_nn fun θ ↦ by dsimp [r₂]; ring
  have hτ₁_univ : τ₁ Set.univ = ENNReal.ofReal m := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hr₁_int (.of_forall hr₁_nn)]
  have hτ₂_univ : τ₂ Set.univ = ENNReal.ofReal m := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hr₂_int (.of_forall hr₂_nn), ← hr_eq]
  have : IsFiniteMeasure τ₁ := ⟨hτ₁_univ.symm ▸ ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure τ₂ := ⟨hτ₂_univ.symm ▸ ENNReal.ofReal_lt_top⟩
  rcases eq_or_lt_of_le hm_nn with hm0 | hmpos
  · have hτ₁0 : τ₁ = 0 := Measure.measure_univ_eq_zero.mp (by simp [hτ₁_univ, ← hm0])
    have hτ₂0 : τ₂ = 0 := Measure.measure_univ_eq_zero.mp (by simp [hτ₂_univ, ← hm0])
    change (TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (ν₀.withDensity fun θ ↦ ENNReal.ofReal (f₁ θ))
      (ν₀.withDensity fun θ ↦ ENNReal.ofReal (f₂ θ))).toReal ^ p ≤ _
    rw [hμ₁_split, hμ₂_split, hτ₁0, hτ₂0, add_zero, TauCeti.wassersteinEDist_self,
      ENNReal.toReal_zero, Real.zero_rpow hp_pos.ne']
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
  · let π_off := (τ₁ Set.univ)⁻¹ • (τ₁.prod τ₂)
    have hc_off := TauCeti.isCoupling_inv_smul_prod (hτ₁_univ.trans hτ₂_univ.symm)
    have hdiag_m : Measurable (fun θ : AddCircle (2 * Real.pi) ↦ (θ, θ)) :=
      measurable_id.prodMk measurable_id
    have hcoup : TauCeti.IsCoupling (σ.map (fun θ ↦ (θ, θ)) + π_off)
        (ν₀.withDensity fun θ ↦ ENNReal.ofReal (f₁ θ))
        (ν₀.withDensity fun θ ↦ ENNReal.ofReal (f₂ θ)) := by
      have hc_diag : TauCeti.IsCoupling (σ.map fun θ ↦ (θ, θ)) σ σ :=
        ⟨by rw [Measure.fst, Measure.map_map measurable_fst hdiag_m, Function.comp_def]; simp,
         by rw [Measure.snd, Measure.map_map measurable_snd hdiag_m, Function.comp_def]; simp⟩
      rw [hμ₁_split, hμ₂_split]
      exact ⟨by rw [Measure.fst_add, hc_diag.fst_eq, hc_off.fst_eq],
        by rw [Measure.snd_add, hc_diag.snd_eq, hc_off.snd_eq]⟩
    have hW := TauCeti.wassersteinEDist_rpow_le_lintegral (X := AddCircle (2 * Real.pi))
      measurable_edist (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top hcoup
    rw [ENNReal.toReal_ofReal hp_pos.le, lintegral_add_measure,
      show ∫⁻ z, edist z.1 z.2 ^ p ∂(σ.map fun θ ↦ (θ, θ)) = 0 by
        rw [lintegral_map (measurable_edist.pow_const p) hdiag_m]
        simp [ENNReal.zero_rpow_of_pos hp_pos], zero_add] at hW
    have hoff_int : ∫⁻ z, edist z.1 z.2 ^ p ∂π_off ≤ ENNReal.ofReal (Real.pi ^ p * m) := by
      dsimp [π_off]; rw [lintegral_smul_measure]
      refine (mul_le_mul_right ((lintegral_mono (μ := τ₁.prod τ₂) fun z ↦
        ENNReal.rpow_le_rpow (edist_addCircle_le_pi z.1 z.2) hp_pos.le).trans_eq
        (by rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod])) _).trans_eq ?_
      rw [hτ₁_univ, hτ₂_univ, show (ENNReal.ofReal m)⁻¹ * ((ENNReal.ofReal Real.pi) ^ p *
          (ENNReal.ofReal m * ENNReal.ofReal m)) = (ENNReal.ofReal Real.pi) ^ p *
          ((ENNReal.ofReal m)⁻¹ * ENNReal.ofReal m * ENNReal.ofReal m) by ring,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hmpos) ENNReal.ofReal_ne_top,
        one_mul, ENNReal.ofReal_rpow_of_nonneg Real.pi_pos.le hp_pos.le,
        ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.toReal_rpow]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) (hW.trans hoff_int)).trans_eq
      (by rw [← hm_eq]; ring)

theorem wassersteinEDist_mono_of_le {μ ν : Measure (AddCircle (2 * Real.pi))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p₁ p₂ : ℝ}
    (hp₁₂ : p₁ ≤ p₂) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p₁) μ ν).toReal ≤
      (TauCeti.wassersteinEDist (ENNReal.ofReal p₂) μ ν).toReal := by
  have hne : TauCeti.wassersteinEDist (ENNReal.ofReal p₂) μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (TauCeti.hasFiniteMoment_of_boundedSpace μ)).mp (TauCeti.hasFiniteMoment_of_boundedSpace ν)
  exact ENNReal.toReal_mono hne (TauCeti.wassersteinEDist_mono_exponent
    (ENNReal.ofReal_le_ofReal hp₁₂) μ ν)

theorem wassersteinEDist_le_pi_mul_rpow_of_le {μ ν : Measure (AddCircle (2 * Real.pi))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {p₁ p₂ : ℝ} (hp₂ : 1 ≤ p₂)
    (hp₂₁ : p₂ ≤ p₁) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p₁) μ ν).toReal ≤
      Real.pi ^ (1 - p₂ / p₁) *
        (TauCeti.wassersteinEDist (ENNReal.ofReal p₂) μ ν).toReal ^ (p₂ / p₁) := by
  have hp₁ : 1 ≤ p₁ := hp₂.trans hp₂₁
  have hp₁_pos : 0 < p₁ := lt_of_lt_of_le zero_lt_one hp₁
  have hp₂_pos : 0 < p₂ := lt_of_lt_of_le zero_lt_one hp₂
  set w₁ := TauCeti.wassersteinEDist (ENNReal.ofReal p₁) μ ν
  set w₂ := TauCeti.wassersteinEDist (ENNReal.ofReal p₂) μ ν
  have hw₂_ne : w₂ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (TauCeti.hasFiniteMoment_of_boundedSpace μ)).mp (TauCeti.hasFiniteMoment_of_boundedSpace ν)
  have hm :
      Measurable (fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ edist z.1 z.2) :=
    measurable_edist
  have heps : ∀ ε : ℝ, 0 < ε → w₁.toReal ^ p₁ ≤ Real.pi ^ (p₁ - p₂) * (w₂.toReal + ε) ^ p₂ := by
    intro ε hε
    have hw₂_lt : w₂ < ENNReal.ofReal (w₂.toReal + ε) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hw₂_ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hε)
    obtain ⟨π, hc, hπ⟩ := TauCeti.wassersteinEDist_lt_iff.mp hw₂_lt
    have hW := TauCeti.wassersteinEDist_rpow_le_lintegral hm
      (ENNReal.ofReal_ne_zero_iff.mpr hp₁_pos) ENNReal.ofReal_ne_top hc
    rw [ENNReal.toReal_ofReal hp₁_pos.le] at hW
    have hpt : ∀ z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi),
        edist z.1 z.2 ^ p₁ ≤ (ENNReal.ofReal Real.pi) ^ (p₁ - p₂) * edist z.1 z.2 ^ p₂ := fun z ↦ by
      conv_lhs => rw [show p₁ = (p₁ - p₂) + p₂ by ring,
        ENNReal.rpow_add_of_nonneg (p₁ - p₂) p₂ (sub_nonneg.mpr hp₂₁) hp₂_pos.le]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (edist_addCircle_le_pi z.1 z.2)
        (sub_nonneg.mpr hp₂₁)) _
    have hr := TauCeti.eLpNorm_rpow_eq_lintegral (ENNReal.ofReal_ne_zero_iff.mpr hp₂_pos)
      ENNReal.ofReal_ne_top (μ := π) hm.aemeasurable
    rw [ENNReal.toReal_ofReal hp₂_pos.le] at hr
    have hint_le : ∫⁻ z, edist z.1 z.2 ^ p₁ ∂π ≤
        (ENNReal.ofReal Real.pi) ^ (p₁ - p₂) * ENNReal.ofReal (w₂.toReal + ε) ^ p₂ := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_const_mul _ (hm.pow_const p₂), ← hr]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow hπ.le hp₂_pos.le) _
    rw [ENNReal.toReal_rpow]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((hW.trans hint_le).trans_eq (by
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg Real.pi_pos.le (sub_nonneg.mpr hp₂₁),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₂_pos.le]))
  have htend : Tendsto (fun ε : ℝ ↦ Real.pi ^ (p₁ - p₂) * (w₂.toReal + ε) ^ p₂)
      (𝓝[>] 0) (𝓝 (Real.pi ^ (p₁ - p₂) * w₂.toReal ^ p₂)) := by
    have hcont : Continuous fun ε : ℝ ↦ Real.pi ^ (p₁ - p₂) * (w₂.toReal + ε) ^ p₂ :=
      continuous_const.mul ((continuous_const.add continuous_id).rpow_const
        fun _ ↦ Or.inr hp₂_pos.le)
    simpa only [add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpow_le : w₁.toReal ^ p₁ ≤ Real.pi ^ (p₁ - p₂) * w₂.toReal ^ p₂ :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (eventually_nhdsWithin_of_forall fun _ hε ↦ heps _ hε)
  have hroot := Real.rpow_le_rpow (by positivity) hpow_le (one_div_nonneg.mpr hp₁_pos.le)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp₁_pos.ne', Real.rpow_one] at hroot
  refine hroot.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul Real.pi_pos.le,
    ← Real.rpow_mul ENNReal.toReal_nonneg]
  congr 2 <;> [field_simp [hp₁_pos.ne']; ring]

end CircleWasserstein

/-! ### 3. Wasserstein Lipschitz Regularity of the Ott–Antonsen Parametrization -/

section LipWrtWass

theorem hasDerivAt_oaDensityReal_alpha (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ : ℝ) :
    HasDerivAt (fun a ↦ oaDensityReal a β θ)
      (β * (β ^ 2 - 1) * Real.sin (α + θ) /
        (Real.pi * (1 - 2 * β * Real.cos (α + θ) + β ^ 2) ^ 2)) α := by
  have hden := (oaDensityReal_denom_pos hβ0 hβ1 (α + θ)).ne'
  have hcos : HasDerivAt (fun a ↦ Real.cos (a + θ)) (-Real.sin (α + θ)) α := by
    simpa using ((hasDerivAt_id' α).add_const θ).cos
  have hD : HasDerivAt (fun a ↦ 1 - 2 * β * Real.cos (a + θ) + β ^ 2)
      (2 * β * Real.sin (α + θ)) α :=
    (((hasDerivAt_const α 1).sub (hcos.const_mul (2 * β))).add_const (β ^ 2)).congr_deriv (by ring)
  rw [show (fun a ↦ oaDensityReal a β θ) =
      fun a ↦ (1 / (2 * Real.pi)) * (1 - β ^ 2) * (1 - 2 * β * Real.cos (a + θ) + β ^ 2)⁻¹ from
    funext fun a ↦ by rw [oaDensityReal_def, div_eq_mul_inv]; ring]
  refine ((hD.inv hden).const_mul ((1 / (2 * Real.pi)) * (1 - β ^ 2))).congr_deriv ?_
  field_simp [Real.pi_pos.ne', hden]; ring

theorem hasDerivAt_oaDensityReal_beta (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ : ℝ) :
    HasDerivAt (fun b ↦ oaDensityReal α b θ)
      (((β ^ 2 + 1) * Real.cos (α + θ) - 2 * β) /
        (Real.pi * (1 - 2 * β * Real.cos (α + θ) + β ^ 2) ^ 2)) β := by
  have hden := (oaDensityReal_denom_pos hβ0 hβ1 (α + θ)).ne'
  have hsq : HasDerivAt (fun b : ℝ ↦ b ^ 2) (2 * β) β := by simpa using hasDerivAt_pow 2 β
  have hD : HasDerivAt (fun b ↦ 1 - 2 * b * Real.cos (α + θ) + b ^ 2)
      (2 * β - 2 * Real.cos (α + θ)) β := by
    have hadd := (((hasDerivAt_id' β).const_mul (2 * Real.cos (α + θ))).const_sub 1).fun_add hsq
    refine (hadd.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)
  rw [show (fun b ↦ oaDensityReal α b θ) =
      fun b ↦ (1 / (2 * Real.pi)) * ((1 - b ^ 2) / (1 - 2 * b * Real.cos (α + θ) + b ^ 2)) from
    funext fun b ↦ oaDensityReal_def α b θ]
  refine (((hsq.const_sub 1).div hD hden).const_mul (1 / (2 * Real.pi))).congr_deriv ?_
  field_simp [Real.pi_pos.ne', hden]; ring

private lemma abs_div_pi_denom_sq_le {α β βtilde num : ℝ} (hβ0 : 0 ≤ β) (hβle : β ≤ βtilde)
    (hβt : βtilde < 1) (θ : ℝ) (hnum : |num| ≤ 1 - 2 * β * Real.cos (α + θ) + β ^ 2) :
    |num / (Real.pi * (1 - 2 * β * Real.cos (α + θ) + β ^ 2) ^ 2)| ≤
      1 / (Real.pi * (1 - βtilde) ^ 2) := by
  set D := 1 - 2 * β * Real.cos (α + θ) + β ^ 2
  have hD_ge : (1 - βtilde) ^ 2 ≤ D :=
    (pow_le_pow_left₀ (sub_nonneg.mpr hβt.le) (sub_le_sub_left hβle 1) 2).trans
      (oaDensityReal_denom_ge hβ0 (α + θ))
  have hD_pos : 0 < D := oaDensityReal_denom_pos hβ0 (lt_of_le_of_lt hβle hβt) (α + θ)
  rw [abs_div, abs_of_pos (mul_pos Real.pi_pos (sq_pos_of_pos hD_pos))]
  calc |num| / (Real.pi * D ^ 2) ≤ D / (Real.pi * D ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (Real.pi * D) := by field_simp [Real.pi_pos.ne', hD_pos.ne']
    _ ≤ 1 / (Real.pi * (1 - βtilde) ^ 2) := one_div_le_one_div_of_le
        (mul_pos Real.pi_pos (sq_pos_of_pos (sub_pos.mpr hβt)))
        (mul_le_mul_of_nonneg_left hD_ge Real.pi_pos.le)

theorem abs_deriv_alpha_oaDensityReal_le {α β βtilde : ℝ} (hβ0 : 0 ≤ β) (hβle : β ≤ βtilde)
    (hβt : βtilde < 1) (θ : ℝ) :
    |β * (β ^ 2 - 1) * Real.sin (α + θ) /
      (Real.pi * (1 - 2 * β * Real.cos (α + θ) + β ^ 2) ^ 2)| ≤
      1 / (Real.pi * (1 - βtilde) ^ 2) := by
  have hD_pos := oaDensityReal_denom_pos hβ0 (lt_of_le_of_lt hβle hβt) (α + θ)
  have hnum_sq : (β * (β ^ 2 - 1) * Real.sin (α + θ)) ^ 2 ≤
      (1 - 2 * β * Real.cos (α + θ) + β ^ 2) ^ 2 := by
    have hsin : Real.sin (α + θ) ^ 2 = 1 - Real.cos (α + θ) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (α + θ)]
    have hid : (β * (β ^ 2 - 1) * Real.sin (α + θ)) ^ 2 =
        (β * (1 + β) ^ 2 * (1 + Real.cos (α + θ)) / 2) *
          ((1 - β) ^ 2 * (2 * β * (1 - Real.cos (α + θ)))) := by rw [mul_pow, mul_pow, hsin]; ring
    have hβ1 : β ≤ 1 := hβle.trans hβt.le
    have hu : β * (1 + β) ^ 2 * (1 + Real.cos (α + θ)) / 2 ≤ 4 := by
      have h1 : β * (1 + β) ^ 2 ≤ 4 := by nlinarith
      have h2 : 1 + Real.cos (α + θ) ≤ 2 := by linarith [Real.cos_le_one (α + θ)]
      have h3 : 0 ≤ 1 + Real.cos (α + θ) := by linarith [Real.neg_one_le_cos (α + θ)]
      linarith [mul_le_mul h1 h2 h3 (by norm_num)]
    have hprod_nn : 0 ≤ (1 - β) ^ 2 * (2 * β * (1 - Real.cos (α + θ))) := by
      have := Real.cos_le_one (α + θ); positivity
    have hamgm : 4 * ((1 - β) ^ 2 * (2 * β * (1 - Real.cos (α + θ)))) ≤
        (1 - 2 * β * Real.cos (α + θ) + β ^ 2) ^ 2 := by
      rw [show 1 - 2 * β * Real.cos (α + θ) + β ^ 2 =
        (1 - β) ^ 2 + 2 * β * (1 - Real.cos (α + θ)) by ring]
      nlinarith [sq_nonneg ((1 - β) ^ 2 - 2 * β * (1 - Real.cos (α + θ)))]
    rw [hid]; exact (mul_le_mul_of_nonneg_right hu hprod_nn).trans hamgm
  exact abs_div_pi_denom_sq_le hβ0 hβle hβt θ (abs_le.mpr (abs_le_of_sq_le_sq' hnum_sq hD_pos.le))

theorem abs_deriv_beta_oaDensityReal_le {α β βtilde : ℝ} (hβ0 : 0 ≤ β) (hβle : β ≤ βtilde)
    (hβt : βtilde < 1) (θ : ℝ) :
    |((β ^ 2 + 1) * Real.cos (α + θ) - 2 * β) /
      (Real.pi * (1 - 2 * β * Real.cos (α + θ) + β ^ 2) ^ 2)| ≤
      1 / (Real.pi * (1 - βtilde) ^ 2) := by
  refine abs_div_pi_denom_sq_le hβ0 hβle hβt θ (abs_le.mpr ⟨?_, ?_⟩)
  · have : 0 ≤ (1 - β) ^ 2 * (1 + Real.cos (α + θ)) :=
      mul_nonneg (sq_nonneg _) (by linarith [Real.neg_one_le_cos (α + θ)])
    linarith
  · have : 0 ≤ (1 + β) ^ 2 * (1 - Real.cos (α + θ)) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.cos_le_one (α + θ)))
    linarith

theorem abs_oaDensityReal_sub_le {βtilde : ℝ} (hβt1 : βtilde < 1)
    (α₁ α₂ : ℝ) {β₁ β₂ : ℝ} (hβ₁ : β₁ ∈ Set.Icc 0 βtilde) (hβ₂ : β₂ ∈ Set.Icc 0 βtilde)
    (θ : ℝ) :
    |oaDensityReal α₁ β₁ θ - oaDensityReal α₂ β₂ θ| ≤
      (1 / (Real.pi * (1 - βtilde) ^ 2)) * (|α₂ - α₁| + |β₂ - β₁|) := by
  let C := 1 / (Real.pi * (1 - βtilde) ^ 2)
  have hα : |oaDensityReal α₁ β₁ θ - oaDensityReal α₂ β₁ θ| ≤ C * |α₂ - α₁| := by
    simpa only [Real.norm_eq_abs, abs_sub_comm] using
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun a ↦ oaDensityReal a β₁ θ)
        (fun a _ ↦ (hasDerivAt_oaDensityReal_alpha a hβ₁.1
          (lt_of_le_of_lt hβ₁.2 hβt1) θ).hasDerivWithinAt)
        (fun a _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_deriv_alpha_oaDensityReal_le hβ₁.1 hβ₁.2 hβt1 θ)
        (mem_univ α₂) (mem_univ α₁)
  have hβ : |oaDensityReal α₂ β₁ θ - oaDensityReal α₂ β₂ θ| ≤ C * |β₂ - β₁| := by
    simpa only [Real.norm_eq_abs, abs_sub_comm] using
      (convex_Icc 0 βtilde).norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Set.Icc 0 βtilde) (f := fun b ↦ oaDensityReal α₂ b θ)
        (fun b hb ↦ (hasDerivAt_oaDensityReal_beta α₂ hb.1
          (lt_of_le_of_lt hb.2 hβt1) θ).hasDerivWithinAt)
        (fun b hb ↦ by
          rw [Real.norm_eq_abs]; exact abs_deriv_beta_oaDensityReal_le hb.1 hb.2 hβt1 θ)
        hβ₂ hβ₁
  exact (abs_sub_le _ _ _).trans ((add_le_add hα hβ).trans_eq (by ring))

theorem integral_const_one_addCircle :
    ∫ _ : AddCircle (2 * Real.pi), (1 : ℝ) ∂volume = 2 * Real.pi := by
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun _ ↦ (1 : ℝ)), zero_add,
    intervalIntegral.integral_const]; simp

theorem oaMeasure_lipschitz_wasserstein_explicit {p βtilde : ℝ} (hp : 1 ≤ p)
    (hβt1 : βtilde < 1) (α₁ α₂ : ℝ) {β₁ β₂ : ℝ}
    (hβ₁ : β₁ ∈ Set.Icc 0 βtilde) (hβ₂ : β₂ ∈ Set.Icc 0 βtilde) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) (oaMeasure α₁ β₁) (oaMeasure α₂ β₂)).toReal ^ p ≤
      (Real.pi ^ (p + 1) / (Real.pi * (1 - βtilde) ^ 2)) * (|α₂ - α₁| + |β₂ - β₁|) := by
  have hβ₁_lt := lt_of_le_of_lt hβ₁.2 hβt1; have hβ₂_lt := lt_of_le_of_lt hβ₂.2 hβt1
  have hW := wassersteinEDist_withDensity_rpow_le_l1
    (integrable_oaDensity α₁ hβ₁.1 hβ₁_lt) (integrable_oaDensity α₂ hβ₂.1 hβ₂_lt)
    (oaDensity_nonneg α₁ hβ₁.1 hβ₁_lt) (oaDensity_nonneg α₂ hβ₂.1 hβ₂_lt)
    (integral_oaDensity α₁ hβ₁.1 hβ₁_lt) (integral_oaDensity α₂ hβ₂.1 hβ₂_lt) hp
  rw [← oaMeasure_def α₁ β₁, ← oaMeasure_def α₂ β₂] at hW
  let C := (1 / (Real.pi * (1 - βtilde) ^ 2)) * (|α₂ - α₁| + |β₂ - β₁|)
  have hl1 : ∫ θ : AddCircle (2 * Real.pi), |oaDensity α₁ β₁ θ - oaDensity α₂ β₂ θ| ∂volume ≤
      2 * Real.pi * C :=
    (integral_mono ((integrable_oaDensity α₁ hβ₁.1 hβ₁_lt).sub
      (integrable_oaDensity α₂ hβ₂.1 hβ₂_lt)).abs (integrable_const C) fun θ ↦ by
        induction θ using QuotientAddGroup.induction_on with
        | H x =>
          simpa only [Pi.sub_apply, oaDensity_mk] using
            abs_oaDensityReal_sub_le hβt1 α₁ α₂ hβ₁ hβ₂ x
      ).trans_eq (by rw [show (fun _ : AddCircle (2 * Real.pi) ↦ C) = fun _ ↦ C * 1 by ext; ring,
        integral_const_mul, integral_const_one_addCircle]; ring)
  refine hW.trans ((mul_le_mul_of_nonneg_left hl1 (by positivity)).trans_eq ?_)
  dsimp [C]; rw [Real.rpow_add Real.pi_pos, Real.rpow_one]; ring

theorem oaMeasure_lipschitz_wasserstein {p : ℝ} (hp : 1 ≤ p) :
    ∃ E_p > 0, ∀ {βtilde : ℝ}, 0 ≤ βtilde → βtilde < 1 → ∀ α₁ α₂ : ℝ, ∀ {β₁ β₂ : ℝ},
      β₁ ∈ Set.Icc 0 βtilde → β₂ ∈ Set.Icc 0 βtilde →
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (oaMeasure α₁ β₁) (oaMeasure α₂ β₂)).toReal ^ p ≤
        (E_p / (Real.pi * (1 - βtilde) ^ 2)) * (|α₂ - α₁| + |β₂ - β₁|) :=
  ⟨Real.pi ^ (p + 1), Real.rpow_pos_of_pos Real.pi_pos (p + 1),
    fun _ hβt1 α₁ α₂ _ _ hβ₁ hβ₂ ↦
      oaMeasure_lipschitz_wasserstein_explicit hp hβt1 α₁ α₂ hβ₁ hβ₂⟩

end LipWrtWass

end Papers.arxiv_2608_24453
