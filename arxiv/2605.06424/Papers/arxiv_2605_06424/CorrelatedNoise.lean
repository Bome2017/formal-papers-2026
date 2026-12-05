module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Henry Alston, Thibault
   Bertrand, "Finite-Time Optimal Control by Noisy Traps", arXiv:2605.06424 (v1),
   https://arxiv.org/abs/2605.06424v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import Papers.arxiv_2605_06424.OptimalTransport
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Extension to Exponentially Correlated Probe Noise and Noncommuting Limits

This module formalizes the active/correlated-bath transport theory and limit noncommutativity of
`arXiv:2605.06424v1` ("Finite-Time Optimal Control by Noisy Traps" by Luca Cocconi, Henry Alston,
and Thibault Bertrand) under standard Lean axioms:
1. Exponentially correlated bath kernel `correlatedBathKernel` (`exp(-|t - t'| / τ) / (2 τ)`),
   unit-mass normalization, stationary two-time Ornstein-Uhlenbeck law on `ℝ × ℝ`, and
   unconditional pathwise continuous stationary Ornstein-Uhlenbeck process on `ℝ`.
2. Pathwise mild trajectory `coloredLangevinProcess` from `x(0) = 0`, its overdamped Langevin ODE,
   mean ODE, exact position-noise correlation integral, and exact second-moment ODE.
3. Fast-switching correlated-noise source `correlatedNoiseSource`, variance integral
   `correlatedVarianceIntegral`, constant-speed extremal `correlatedExtremalW`, stationarity under
   `TauCeti.eulerLagrange1D`, and global optimality over smooth trajectories from `(0, 0)`.
4. Constant-speed correlated work `correlatedTransportWorkConstSpeed`, speed-optimized work
   `optimizedCorrelatedTransportWork`, strictly negative initial slope at `T = 0` for all
   `0 ≤ sigSq`, existence of a finite optimal duration `T* > 0`, and noncommutativity of the
   short-time (`T → 0⁺`) and fast-noise (`τ → 0⁺`) limits.

## Main declarations

* Bath kernel and stationary realizations: `correlatedBathKernel`,
  `integral_correlatedBathKernel`, `ornsteinUhlenbeck_twoTime_covariance`,
  `exists_stationaryOrnsteinUhlenbeckProcess`.
* Pathwise colored-noise dynamics and exact moment ODEs: `coloredLangevinProcess`,
  `hasDerivAt_coloredLangevinProcess`, `hasDerivAt_probeMean_coloredLangevinProcess`,
  `integral_coloredLangevinProcess_mul_noise`,
  `hasDerivAt_probeSecondMoment_coloredLangevinProcess`.
* Fast-switching extremals and protocol optimality: `correlatedNoiseSource`,
  `correlatedVarianceIntegral`, `correlatedExtremalW`, `SolvesCorrelatedTransportMomentODEs`,
  `eulerLagrange1D_correlatedTransport`, `correlatedTransportWorkConstSpeed`,
  `correlatedTransportWorkConstSpeed_le_fastTransportTotalWork`.
* Suppression of zero-time collapse and noncommuting limits:
  `optimizedCorrelatedTransportWork`, `hasDerivAt_optimizedCorrelatedTransportWork_zero`,
  `zero_not_isLocalMinOn_optimizedCorrelatedTransportWork`,
  `exists_pos_isMinOn_optimizedCorrelatedTransportWork`,
  `correlatedNoiseSource_iterated_limits_noncommuting`.

## Source correspondence

* `main_rework.tex` (`arXiv:2605.06424v1`), Subsection "Extension
  to correlated probe noise" (lines 301–337) and Section "Conclusion"
  (line 451).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2605_06424

open MeasureTheory Filter Topology Asymptotics
open scoped NNReal ProbabilityTheory

/-! ### Exponentially correlated bath kernel and Ornstein-Uhlenbeck realizations -/

/-- Two-time covariance kernel `exp(-|t - t'| / τ) / (2 τ)` of an exponentially correlated thermal
or active bath with correlation time `τ`. -/
noncomputable def correlatedBathKernel (τ t t' : ℝ) : ℝ :=
  Real.exp (-|t - t'| / τ) / (2 * τ)

/-- Definitional expansion of `correlatedBathKernel`. -/
lemma correlatedBathKernel_def (τ t t' : ℝ) :
    correlatedBathKernel τ t t' = Real.exp (-|t - t'| / τ) / (2 * τ) := by rfl

/-- Pointwise evaluation of `correlatedBathKernel`. -/
@[simp]
lemma correlatedBathKernel_apply (τ t t' : ℝ) :
    correlatedBathKernel τ t t' = Real.exp (-|t - t'| / τ) / (2 * τ) := by rfl

/-- Symmetry of the correlated bath kernel in its two time arguments. -/
theorem correlatedBathKernel_symm (τ t t' : ℝ) :
    correlatedBathKernel τ t t' = correlatedBathKernel τ t' t := by
  simp only [correlatedBathKernel_apply, abs_sub_comm]

/-- For positive correlation time `0 < τ`, `correlatedBathKernel τ t t'` is strictly positive. -/
theorem correlatedBathKernel_pos {τ : ℝ} (hτ : 0 < τ) (t t' : ℝ) :
    0 < correlatedBathKernel τ t t' :=
  div_pos (Real.exp_pos _) (by positivity)

/-- Equal-time variance `1 / (2 τ)` of the exponentially correlated bath kernel. -/
theorem correlatedBathKernel_self (τ t : ℝ) :
    correlatedBathKernel τ t t = 1 / (2 * τ) := by
  simp [correlatedBathKernel_apply]

/-- Continuity of `correlatedBathKernel τ` jointly in `(t, t')`. -/
theorem continuous_uncurry_correlatedBathKernel (τ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ correlatedBathKernel τ p.1 p.2) := by
  simp only [correlatedBathKernel_apply]; fun_prop

/-- Unit-mass normalization `∫ s, correlatedBathKernel τ t s = 1` for `0 < τ`, confirming that
`correlatedBathKernel τ t` integrates to unit white-noise weight for every `τ > 0`. -/
theorem integral_correlatedBathKernel {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    (∫ s : ℝ, correlatedBathKernel τ t s) = 1 := by
  have heq : (fun s : ℝ ↦ correlatedBathKernel τ t s) =
      fun s : ℝ ↦ (1 / (2 * τ)) * Real.exp (-(τ⁻¹ * |s - t|)) := by
    ext s; rw [correlatedBathKernel_apply, abs_sub_comm]; ring_nf
  rw [heq, integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(τ⁻¹ * |u|))) t,
    TauCeti.integral_exp_neg_mul_abs (inv_pos.mpr hτ)]
  have := hτ.ne'; field_simp

/-- Stationary two-time Ornstein-Uhlenbeck realization on `ℝ × ℝ` via
`ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure (1 / τ) 0 (1 / τ)` and
`ProbabilityTheory.ornsteinUhlenbeckKernel (1 / τ) 0 (1 / τ) |t - t'|`: for `0 < τ` and any times
`t, t' : ℝ`, both coordinates have mean `0` and second moment `1 / (2 τ)`, and their covariance
equals `correlatedBathKernel τ t t'`. -/
theorem ornsteinUhlenbeck_twoTime_covariance {τ : ℝ} (hτ : 0 < τ) (t t' : ℝ) :
    let π := ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure (1 / τ) 0 (1 / τ)
    let κ := ProbabilityTheory.ornsteinUhlenbeckKernel (1 / τ) 0 (1 / τ) |t - t'|
    let μ₂ := π ⊗ₘ κ
    IsProbabilityMeasure μ₂ ∧ (∫ p, p.1 ∂μ₂ = 0) ∧ (∫ p, p.2 ∂μ₂ = 0) ∧
      (∫ p, p.1 ^ 2 ∂μ₂ = 1 / (2 * τ)) ∧ (∫ p, p.2 ^ 2 ∂μ₂ = 1 / (2 * τ)) ∧
      (∫ p, p.1 * p.2 ∂μ₂ = correlatedBathKernel τ t t') := by
  intro π κ μ₂
  have hτ_ne : τ ≠ 0 := hτ.ne'
  let v₀ : ℝ≥0 := Real.toNNReal (1 / (2 * τ))
  have hπ_eq : π = ProbabilityTheory.gaussianReal 0 v₀ := by
    dsimp [π, v₀]; rw [ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure_def]
    congr 2; field_simp
  have hfst : μ₂.map Prod.fst = π := Measure.fst_compProd π κ
  have hsnd : μ₂.map Prod.snd = π := by
    change μ₂.snd = π; rw [Measure.snd_compProd]
    exact (ProbabilityTheory.invariant_ornsteinUhlenbeckKernel
      (one_div_pos.mpr hτ) (abs_nonneg _) 0 (1 / τ)).def
  have hid_L2 : MemLp (id : ℝ → ℝ) 2 π :=
    hπ_eq ▸ ProbabilityTheory.memLp_id_gaussianReal (2 : ℝ≥0)
  have hp1_L2 : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 μ₂ :=
    (memLp_map_measure_iff (by rw [hfst]; exact hid_L2.aestronglyMeasurable)
      measurable_fst.aemeasurable).mp (by rwa [hfst])
  have hp2_L2 : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 μ₂ :=
    (memLp_map_measure_iff (by rw [hsnd]; exact hid_L2.aestronglyMeasurable)
      measurable_snd.aemeasurable).mp (by rwa [hsnd])
  have hmean_π : (∫ x, x ∂π) = 0 := by rw [hπ_eq, ProbabilityTheory.integral_id_gaussianReal]
  have hsq_π : (∫ x, x ^ 2 ∂π) = 1 / (2 * τ) := by
    rw [hπ_eq, TauCeti.Probability.integral_sq_gaussianReal,
      Real.coe_toNNReal _ (by positivity)]; ring
  have hmap_int {g : ℝ → ℝ} (hg : Continuous g) :
      (∫ p, g p.1 ∂μ₂ = ∫ x, g x ∂π) ∧ (∫ p, g p.2 ∂μ₂ = ∫ x, g x ∂π) := by
    have h1 := integral_map measurable_fst.aemeasurable (f := g)
      (by rw [hfst]; exact hg.aestronglyMeasurable)
    have h2 := integral_map measurable_snd.aemeasurable (f := g)
      (by rw [hsnd]; exact hg.aestronglyMeasurable)
    rw [hfst] at h1; rw [hsnd] at h2; exact ⟨h1.symm, h2.symm⟩
  refine ⟨inferInstance, (hmap_int continuous_id).1.trans hmean_π,
    (hmap_int continuous_id).2.trans hmean_π, (hmap_int (continuous_pow 2)).1.trans hsq_π,
    (hmap_int (continuous_pow 2)).2.trans hsq_π, ?_⟩
  have hint : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) μ₂ := hp1_L2.integrable_mul hp2_L2
  rw [Measure.integral_compProd hint]
  have hinner : ∀ x : ℝ, (∫ y, x * y ∂κ x) = Real.exp (-|t - t'| / τ) * x ^ 2 := fun x ↦ by
    dsimp [κ]; rw [ProbabilityTheory.ornsteinUhlenbeckKernel_apply, integral_const_mul,
      ProbabilityTheory.integral_id_gaussianReal, ProbabilityTheory.ornsteinUhlenbeckMean_apply]
    rw [show -(1 / τ) * |t - t'| = -|t - t'| / τ by ring]; ring
  simp_rw [hinner, integral_const_mul, hsq_π, correlatedBathKernel_apply]; ring

private noncomputable def ouTimeScale (τ t : ℝ) : ℝ≥0 :=
  ⟨Real.exp (2 * t / τ), (Real.exp_pos _).le⟩

@[simp]
private lemma coe_ouTimeScale (τ t : ℝ) : (ouTimeScale τ t : ℝ) = Real.exp (2 * t / τ) := rfl

/-- Unconditional existence of a pathwise continuous, measurable, centered stationary
Ornstein-Uhlenbeck process `η : ℝ → Ω → ℝ` on a probability space `(Ω, μ)` with two-time covariance
`correlatedBathKernel τ t t'` for all `t, t' : ℝ` whenever `0 < τ`. -/
theorem exists_stationaryOrnsteinUhlenbeckProcess {τ : ℝ} (hτ : 0 < τ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ μ)
      (η : ℝ → Ω → ℝ),
      (∀ ω, Continuous fun t ↦ η t ω) ∧ (∀ t, @Measurable Ω ℝ mΩ _ (η t)) ∧
      (∀ t, ∫ ω, η t ω ∂μ = 0) ∧
      (∀ t t', ∫ ω, η t ω * η t' ω ∂μ = correlatedBathKernel τ t t') := by
  let μ := ProbabilityTheory.stdWienerInfinitePi
  let B := ProbabilityTheory.gluedWienerProcess
  let η : ℝ → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦
    (Real.exp (-t / τ) / Real.sqrt (2 * τ)) * B (ouTimeScale τ t) ω
  have hB := ProbabilityTheory.isPreBrownianReal_gluedWienerProcess
  have hB_L2 : ∀ u : ℝ≥0, MemLp (B u) 2 μ := fun u ↦ by
    have hlaw := (hB.hasLaw_eval u).map_eq
    have hid := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := u) (2 : ℝ≥0)
    exact (memLp_map_measure_iff (by rw [hlaw]; exact hid.aestronglyMeasurable)
      (ProbabilityTheory.measurable_gluedWienerProcess u).aemeasurable).mp (by rwa [hlaw])
  refine ⟨_, inferInstance, μ, inferInstance, η, fun ω ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun t t' ↦ ?_⟩
  · exact (by fun_prop : Continuous fun t ↦ Real.exp (-t / τ) / Real.sqrt (2 * τ)).mul
      ((ProbabilityTheory.continuous_gluedWienerProcess ω).comp
        (Continuous.subtype_mk (by fun_prop) _))
  · exact measurable_const.mul (ProbabilityTheory.measurable_gluedWienerProcess _)
  · dsimp [η]; rw [integral_const_mul, hB.integral_eval, mul_zero]
  · set u₁ := ouTimeScale τ t; set u₂ := ouTimeScale τ t'
    have hprod : (fun ω ↦ η t ω * η t' ω) = fun ω ↦
        (Real.exp (-(t + t') / τ) / (2 * τ)) * (B u₁ ω * B u₂ ω) := by
      ext ω; dsimp [η, u₁, u₂]
      have hsq : Real.sqrt (2 * τ) * Real.sqrt (2 * τ) = 2 * τ := Real.mul_self_sqrt (by positivity)
      rw [mul_mul_mul_comm, div_mul_div_comm, hsq, ← Real.exp_add]; congr 2; ring
    have hcov_B : (∫ ω, B u₁ ω * B u₂ ω ∂μ) = min (u₁ : ℝ) (u₂ : ℝ) := by
      have hsub := ProbabilityTheory.covariance_eq_sub (hB_L2 u₁) (hB_L2 u₂)
      rw [hB.integral_eval u₁, hB.integral_eval u₂, mul_zero, sub_zero] at hsub
      exact hsub.symm.trans (hB.covariance_eval u₁ u₂)
    rw [hprod, integral_const_mul, hcov_B, coe_ouTimeScale, coe_ouTimeScale,
      correlatedBathKernel_apply]
    rcases le_total t t' with htt' | ht't
    · rw [min_eq_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hτ.le)),
        abs_of_nonpos (sub_nonpos.mpr htt'), div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
    · rw [min_eq_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hτ.le)),
        abs_of_nonneg (sub_nonneg.mpr ht't), div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring

/-! ### Pathwise colored-noise Langevin dynamics, noise-position correlation, and variance ODE -/

/-- Pathwise mild solution starting from `x(0) = 0` of the overdamped Langevin equation
`x'(t) = -k(t) (x(t) - λ(t)) + √(2 D) η(t)` driven by a continuous stiffness trajectory `k`,
protocol `lam`, diffusivity `D`, and colored noise realization `η`. -/
noncomputable def coloredLangevinProcess {Ω : Type*} (k lam : ℝ → ℝ) (D : ℝ)
    (η : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..t, k s) *
    ∫ s in (0 : ℝ)..t,
      (k s * lam s + Real.sqrt (2 * D) * η s ω) * Real.exp (∫ r in (0 : ℝ)..s, k r)

/-- Definitional expansion of `coloredLangevinProcess`. -/
lemma coloredLangevinProcess_def {Ω : Type*} (k lam : ℝ → ℝ) (D : ℝ)
    (η : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    coloredLangevinProcess k lam D η t ω =
      Real.exp (-∫ s in (0 : ℝ)..t, k s) *
        ∫ s in (0 : ℝ)..t,
          (k s * lam s + Real.sqrt (2 * D) * η s ω) * Real.exp (∫ r in (0 : ℝ)..s, k r) := by rfl

/-- At `t = 0`, `coloredLangevinProcess` vanishes identically for every noise realization `ω`. -/
@[simp]
theorem coloredLangevinProcess_zero {Ω : Type*} (k lam : ℝ → ℝ) (D : ℝ)
    (η : ℝ → Ω → ℝ) (ω : Ω) :
    coloredLangevinProcess k lam D η 0 ω = 0 := by simp [coloredLangevinProcess_def]

/-- Decomposition of `coloredLangevinProcess` as an instance of `langevinMildProcess` from `x₀ = 0`
into its deterministic protocol response plus zero-mean integrated colored noise. -/
theorem coloredLangevinProcess_eq_langevinMildProcess {Ω : Type*} {k lam : ℝ → ℝ} (D : ℝ)
    {η : ℝ → Ω → ℝ} (hk : Continuous k) (hlam : Continuous lam) (ω : Ω)
    (hη : Continuous fun s ↦ η s ω) (t : ℝ) :
    coloredLangevinProcess k lam D η t ω =
      langevinMildProcess k lam (fun _ ↦ 0)
        (fun r ω' ↦ Real.sqrt (2 * D) * Real.exp (-∫ s in (0 : ℝ)..r, k s) *
          ∫ s in (0 : ℝ)..r, η s ω' * Real.exp (∫ u in (0 : ℝ)..s, k u)) t ω := by
  let A : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, k r
  have hA : Continuous A :=
    intervalIntegral.continuous_primitive (fun a b ↦ hk.intervalIntegrable a b) 0
  have hi1 : IntervalIntegrable (fun s ↦ k s * lam s * Real.exp (A s)) volume 0 t :=
    ((hk.mul hlam).mul (Real.continuous_exp.comp hA)).intervalIntegrable 0 t
  have hi2 : IntervalIntegrable
      (fun s ↦ Real.sqrt (2 * D) * (η s ω * Real.exp (A s))) volume 0 t :=
    (continuous_const.mul (hη.mul (Real.continuous_exp.comp hA))).intervalIntegrable 0 t
  have hexp : (fun s ↦ (k s * lam s + Real.sqrt (2 * D) * η s ω) * Real.exp (A s)) =
      fun s ↦ k s * lam s * Real.exp (A s) +
        Real.sqrt (2 * D) * (η s ω * Real.exp (A s)) := by ext s; ring
  rw [coloredLangevinProcess_def, langevinMildProcess_def]; dsimp only [A] at hi1 hi2 hexp
  rw [hexp, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]; ring

/-- Pathwise overdamped Langevin ODE: for continuous `k`, `lam`, and sample path `s ↦ η s ω`,
`s ↦ coloredLangevinProcess k lam D η s ω` satisfies
`x'(t) = -k(t) (x(t) - λ(t)) + √(2 D) η(t, ω)` at every `t : ℝ`. -/
theorem hasDerivAt_coloredLangevinProcess {Ω : Type*} {k lam : ℝ → ℝ} (D : ℝ)
    {η : ℝ → Ω → ℝ} (hk : Continuous k) (hlam : Continuous lam) (ω : Ω)
    (hη : Continuous fun s ↦ η s ω) (t : ℝ) :
    HasDerivAt (fun s ↦ coloredLangevinProcess k lam D η s ω)
      (-k t * (coloredLangevinProcess k lam D η t ω - lam t) +
        Real.sqrt (2 * D) * η t ω) t := by
  let A : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, k r
  have hA_cont : Continuous A :=
    intervalIntegral.continuous_primitive (fun a b ↦ hk.intervalIntegrable a b) 0
  have hA_deriv : HasDerivAt (fun s ↦ -A s) (-k t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
      (hk.stronglyMeasurableAtFilter volume (𝓝 t)) hk.continuousAt).neg
  let F : ℝ → ℝ := fun s ↦ (k s * lam s + Real.sqrt (2 * D) * η s ω) * Real.exp (A s)
  have hF_cont : Continuous F :=
    ((hk.mul hlam).add (continuous_const.mul hη)).mul (Real.continuous_exp.comp hA_cont)
  have hI_deriv := intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 t)
    (hF_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hF_cont.continuousAt
  have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-A s)) (Real.exp (-A t) * (-k t)) t :=
    hA_deriv.exp
  have hcancel : Real.exp (-A t) * Real.exp (A t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hFt : Real.exp (-A t) * F t = k t * lam t + Real.sqrt (2 * D) * η t ω := by
    dsimp [F]; rw [← mul_assoc, mul_comm (Real.exp (-A t)), mul_assoc, hcancel, mul_one]
  refine (hexp_deriv.mul hI_deriv).congr_deriv ?_
  change Real.exp (-A t) * (-k t) * (∫ x in (0 : ℝ)..t, F x) + Real.exp (-A t) * F t =
    -k t * (Real.exp (-A t) * (∫ x in (0 : ℝ)..t, F x) - lam t) + Real.sqrt (2 * D) * η t ω
  rw [hFt]; ring

section ColoredMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma memLp_and_bounds_of_cov {τ : ℝ} (hτ : 0 < τ) {η : ℝ → Ω → ℝ}
    (hη_meas : ∀ s, Measurable (η s))
    (hη_cov : ∀ s s', ∫ ω, η s ω * η s' ω ∂μ = correlatedBathKernel τ s s') :
    (∀ s, MemLp (η s) 2 μ) ∧ (∀ s, (∫ ω, ‖η s ω‖ ∂μ) ≤ (1 / (2 * τ) + 1) / 2) ∧
      (∀ s₁ s₂, (∫ ω, ‖η s₁ ω * η s₂ ω‖ ∂μ) ≤ 1 / (2 * τ)) := by
  have hsq_int : ∀ s, Integrable (fun ω ↦ η s ω ^ 2) μ := fun s ↦ by
    have hpos : (∫ ω, η s ω * η s ω ∂μ) ≠ 0 := by
      rw [hη_cov s s, correlatedBathKernel_self]; exact (div_pos zero_lt_one (by positivity)).ne'
    exact (by simpa [sq] using fun hni ↦ hpos (integral_undef hni) : ¬¬_) |> not_not.mp
  have hL2 : ∀ s, MemLp (η s) 2 μ := fun s ↦
    (memLp_two_iff_integrable_sq (hη_meas s).aestronglyMeasurable).mpr (hsq_int s)
  have hss : ∀ s, (∫ ω, η s ω ^ 2 ∂μ) = 1 / (2 * τ) := fun s ↦ by
    simpa [sq, correlatedBathKernel_self] using hη_cov s s
  refine ⟨hL2, fun s ↦ ?_, fun s₁ s₂ ↦ ?_⟩
  · have hsum1 : Integrable (fun ω ↦ η s ω ^ 2 + 1) μ := (hsq_int s).add (integrable_const 1)
    refine (integral_mono (((hL2 s).integrable one_le_two).norm)
      (hsum1.div_const 2) fun ω ↦ ?_).trans_eq ?_
    · change |η s ω| ≤ (η s ω ^ 2 + 1) / 2
      nlinarith [sq_nonneg (|η s ω| - 1), sq_abs (η s ω)]
    · rw [integral_div, integral_add (hsq_int s) (integrable_const 1), integral_const, hss s]; simp
  · have hsum_int : Integrable (fun ω ↦ η s₁ ω ^ 2 + η s₂ ω ^ 2) μ :=
      (hsq_int s₁).add (hsq_int s₂)
    refine (integral_mono (((hL2 s₁).integrable_mul (hL2 s₂)).norm)
      (hsum_int.div_const 2) fun ω ↦ ?_).trans_eq ?_
    · change |η s₁ ω * η s₂ ω| ≤ (η s₁ ω ^ 2 + η s₂ ω ^ 2) / 2
      rw [abs_mul]; nlinarith [sq_nonneg (|η s₁ ω| - |η s₂ ω|), sq_abs (η s₁ ω), sq_abs (η s₂ ω)]
    · rw [integral_div, integral_add (hsq_int s₁) (hsq_int s₂), hss s₁, hss s₂]; ring

private lemma integrable_and_integral_intervalIntegral_comm {F : ℝ → Ω → ℝ} {a b B : ℝ}
    (hF_cont : ∀ ω, Continuous fun s ↦ F s ω) (hF_meas : ∀ s, Measurable (F s))
    (hF_int : ∀ s ∈ Set.uIcc a b, Integrable (F s) μ)
    (hF_bnd : ∀ s ∈ Set.uIcc a b, (∫ ω, ‖F s ω‖ ∂μ) ≤ B) :
    Integrable (fun ω ↦ ∫ s in a..b, F s ω) μ ∧
      (∫ ω, (∫ s in a..b, F s ω) ∂μ) = ∫ s in a..b, ∫ ω, F s ω ∂μ := by
  let ν : Measure ℝ := volume.restrict (Set.uIoc a b)
  have : Fact (volume (Set.uIoc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hunc := measurable_uncurry_of_continuous_of_measurable hF_cont hF_meas
  have hprod : Integrable (Function.uncurry F) (ν.prod μ) := by
    rw [integrable_prod_iff hunc.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' measurableSet_uIoc).mpr
      (ae_of_all _ fun s hs ↦ hF_int s (Set.uIoc_subset_uIcc hs)),
      Integrable.mono' (integrable_const (max B 0))
        hunc.norm.aestronglyMeasurable.integral_prod_right'
        ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          exact (hF_bnd s (Set.uIoc_subset_uIcc hs)).trans (le_max_left B 0)))⟩
  set sgn : ℝ := if a ≤ b then 1 else -1
  have heq : (fun ω ↦ ∫ s in a..b, F s ω) = fun ω ↦ sgn * ∫ s, F s ω ∂ν := funext fun ω ↦ by
    simpa [ν, sgn, smul_eq_mul] using
      intervalIntegral.intervalIntegral_eq_integral_uIoc (fun s ↦ F s ω) a b volume
  refine ⟨by rw [heq]; exact hprod.integral_prod_right.const_mul sgn, ?_⟩
  rw [heq, integral_const_mul,
    MeasureTheory.integral_integral_swap (f := fun ω s ↦ F s ω) hprod.swap,
    intervalIntegral.intervalIntegral_eq_integral_uIoc (fun s ↦ ∫ ω, F s ω ∂μ) a b volume]
  simp [ν, sgn, smul_eq_mul]

private lemma hasDerivAt_double_intervalIntegral_symm {K : ℝ → ℝ → ℝ}
    (hK_cont : Continuous (Function.uncurry K)) (hK_symm : ∀ x y, K x y = K y x) (t : ℝ) :
    HasDerivAt (fun r ↦ ∫ s₁ in (0 : ℝ)..r, ∫ s₂ in (0 : ℝ)..r, K s₁ s₂)
      (2 * ∫ s in (0 : ℝ)..t, K t s) t := by
  let Q : ℝ → ℝ := fun r ↦ ∫ s₁ in (0 : ℝ)..r, ∫ s₂ in (0 : ℝ)..r, K s₁ s₂
  let G : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..t, K u s
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK_cont 0 t
  have hinner_cont : ∀ a b : ℝ, Continuous (fun u ↦ ∫ v in a..b, K u v) := fun a b ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK_cont a b
  have hK_row : ∀ u, Continuous (K u) := fun u ↦
    hK_cont.comp (continuous_const.prodMk continuous_id)
  have hQ_sub : ∀ r : ℝ, Q r - Q t =
      2 * (∫ u in t..r, G u) + ∫ u in t..r, ∫ v in t..r, K u v := fun r ↦ by
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      ((hinner_cont 0 r).intervalIntegrable (μ := volume) 0 t)
      ((hinner_cont 0 r).intervalIntegrable (μ := volume) t r)).symm
    have hcongr1 : (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..r, K s₁ s₂) =
        fun s₁ ↦ G s₁ + ∫ s₂ in t..r, K s₁ s₂ := funext fun s₁ ↦
      (intervalIntegral.integral_add_adjacent_intervals
        ((hK_row s₁).intervalIntegrable (μ := volume) 0 t)
        ((hK_row s₁).intervalIntegrable (μ := volume) t r)).symm
    have hswap : (∫ s₁ in (0 : ℝ)..t, ∫ s₂ in t..r, K s₁ s₂) = ∫ u in t..r, G u := by
      rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
        (hK_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc) |>.mono_set
          (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))]
      exact intervalIntegral.integral_congr fun u _ ↦
        intervalIntegral.integral_congr fun s _ ↦ hK_symm s u
    dsimp only [Q]; rw [hsplit1]; simp_rw [hcongr1]
    rw [intervalIntegral.integral_add (hG_cont.intervalIntegrable (μ := volume) 0 t)
        ((hinner_cont t r).intervalIntegrable (μ := volume) 0 t),
      intervalIntegral.integral_add (hG_cont.intervalIntegrable (μ := volume) t r)
        ((hinner_cont t r).intervalIntegrable (μ := volume) t r), hswap]; dsimp only [G]; ring
  have hd1 : HasDerivAt (fun r ↦ 2 * ∫ u in t..r, G u) (2 * G t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable t t)
      (hG_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hG_cont.continuousAt).const_mul 2
  have hd2 : HasDerivAt (fun r ↦ ∫ u in t..r, ∫ v in t..r, K u v) 0 t := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [intervalIntegral.integral_same, smul_zero, sub_zero]
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := t - 1) (b := t + 1)).prod
      (isCompact_Icc (a := t - 1) (b := t + 1)) |>.exists_bound_of_continuousOn hK_cont.continuousOn
    refine isLittleO_iff.mpr fun c hc ↦ ?_
    set B := max M 0 + 1
    have hB_pos : 0 < B := by positivity
    set δ := min 1 (c / B)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc hB_pos)
    filter_upwards [Ioo_mem_nhds (sub_lt_self t hδ_pos) (lt_add_of_pos_right t hδ_pos)] with r hr
    have hrt : |r - t| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hsub : Set.uIoc t r ⊆ Set.Icc (t - 1) (t + 1) := fun x hx ↦ by
      rcases Set.uIoc_subset_uIcc hx with ⟨h1, h2⟩
      have hd1' : δ ≤ 1 := min_le_left _ _
      exact ⟨by rcases min_le_iff.mp h1 with h | h <;> linarith [hr.1],
        by rcases le_max_iff.mp h2 with h | h <;> linarith [hr.2]⟩
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := r) fun u hu ↦
      intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := r) fun v hv ↦
        (hM (u, v) ⟨hsub hu, hsub hv⟩).trans (le_max_left M 0)
    rw [Real.norm_eq_abs] at hbnd ⊢
    have hle1 : max M 0 * |r - t| ≤ c := by
      calc max M 0 * |r - t| ≤ B * δ :=
            mul_le_mul (by simp [B]) hrt (abs_nonneg _) hB_pos.le
        _ ≤ B * (c / B) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB_pos.le
        _ = c := mul_div_cancel₀ c hB_pos.ne'
    calc |∫ u in t..r, ∫ v in t..r, K u v|
        ≤ max M 0 * |r - t| * |r - t| := by simpa [mul_assoc] using hbnd
      _ ≤ c * |r - t| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
  change HasDerivAt Q (2 * G t) t
  rw [show Q = fun r ↦ Q t + (2 * (∫ u in t..r, G u) + ∫ u in t..r, ∫ v in t..r, K u v) from
    funext fun r ↦ by linarith [hQ_sub r]]
  simpa [Pi.add_def] using (hd1.add hd2).const_add (Q t)

/-- Exact formula for the thermal-noise mean `probeMean μ (coloredLangevinProcess k lam D η) t`:
averaging over centered colored noise eliminates the stochastic integral and leaves the
deterministic protocol response. -/
theorem probeMean_coloredLangevinProcess {k lam : ℝ → ℝ} (D : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {η : ℝ → Ω → ℝ} (hk : Continuous k) (hlam : Continuous lam)
    (hη_cont : ∀ ω, Continuous fun s ↦ η s ω) (hη_meas : ∀ s, Measurable (η s))
    (hη_mean : ∀ s, ∫ ω, η s ω ∂μ = 0)
    (hη_cov : ∀ s s', ∫ ω, η s ω * η s' ω ∂μ = correlatedBathKernel τ s s') (t : ℝ) :
    probeMean μ (coloredLangevinProcess k lam D η) t =
      Real.exp (-∫ s in (0 : ℝ)..t, k s) *
        ∫ s in (0 : ℝ)..t, k s * lam s * Real.exp (∫ r in (0 : ℝ)..s, k r) := by
  obtain ⟨hL2, hbnd, _⟩ := memLp_and_bounds_of_cov hτ hη_meas hη_cov
  let A : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, k r
  have hA_cont : Continuous A :=
    intervalIntegral.continuous_primitive (fun a b ↦ hk.intervalIntegrable a b) 0
  let F : ℝ → Ω → ℝ := fun s ω ↦ η s ω * Real.exp (A s)
  obtain ⟨M, hM⟩ := isCompact_uIcc (a := 0) (b := t) |>.exists_bound_of_continuousOn
    (Real.continuous_exp.comp hA_cont).continuousOn
  obtain ⟨hint_F, hswap⟩ := integrable_and_integral_intervalIntegral_comm (F := F) (a := 0) (b := t)
    (B := ((1 / (2 * τ) + 1) / 2) * max M 0)
    (fun ω ↦ (hη_cont ω).mul (Real.continuous_exp.comp hA_cont))
    (fun s ↦ (hη_meas s).mul measurable_const)
    (fun s _ ↦ ((hL2 s).integrable one_le_two).mul_const _)
    (fun s hs ↦ by
      rw [show (fun ω ↦ ‖F s ω‖) = fun ω ↦ ‖η s ω‖ * ‖Real.exp (A s)‖ from
        funext fun _ ↦ norm_mul _ _, integral_mul_const]
      exact mul_le_mul (hbnd s) ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _) (by positivity))
  have hzero : (∫ ω, (∫ s in (0 : ℝ)..t, F s ω) ∂μ) = 0 := by
    rw [hswap]; simp [F, integral_mul_const, hη_mean]
  have hdecomp : (fun ω ↦ coloredLangevinProcess k lam D η t ω) =
      fun ω ↦ Real.exp (-A t) * (∫ s in (0 : ℝ)..t, k s * lam s * Real.exp (A s)) +
        (Real.sqrt (2 * D) * Real.exp (-A t)) * ∫ s in (0 : ℝ)..t, F s ω := funext fun ω ↦ by
    rw [coloredLangevinProcess_eq_langevinMildProcess D hk hlam ω (hη_cont ω) t,
      langevinMildProcess_def]; dsimp [A, F]; ring
  rw [probeMean_apply, hdecomp, integral_add (integrable_const _) (hint_F.const_mul _),
    integral_const, integral_const_mul, hzero]; simp [A]

/-- Mean ODE under exponentially correlated probe noise: the first moment
`u(t) = probeMean μ (coloredLangevinProcess k lam D η) t` obeys the unchanged relaxation law
`u'(t) = -k(t) (u(t) - λ(t))` at every `t : ℝ`. -/
theorem hasDerivAt_probeMean_coloredLangevinProcess {k lam : ℝ → ℝ} (D : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {η : ℝ → Ω → ℝ} (hk : Continuous k) (hlam : Continuous lam)
    (hη_cont : ∀ ω, Continuous fun s ↦ η s ω) (hη_meas : ∀ s, Measurable (η s))
    (hη_mean : ∀ s, ∫ ω, η s ω ∂μ = 0)
    (hη_cov : ∀ s s', ∫ ω, η s ω * η s' ω ∂μ = correlatedBathKernel τ s s') (t : ℝ) :
    HasDerivAt (probeMean μ (coloredLangevinProcess k lam D η))
      (-k t * (probeMean μ (coloredLangevinProcess k lam D η) t - lam t)) t := by
  have heq : probeMean μ (coloredLangevinProcess k lam D η) =
      fun s ↦ coloredLangevinProcess k lam 0 (fun _ _ ↦ (0 : ℝ)) s () := funext fun s ↦ by
    rw [probeMean_coloredLangevinProcess D hτ hk hlam hη_cont hη_meas hη_mean hη_cov s,
      coloredLangevinProcess_def]; simp
  rw [heq]
  simpa using hasDerivAt_coloredLangevinProcess (Ω := Unit) 0 (η := fun _ _ ↦ 0) hk hlam ()
    continuous_const t

/-- Exact position-noise correlation integral under exponentially correlated bath noise: for
`0 ≤ D` and `0 < τ`,
`𝔼_η[x(t) η(t)] = ∫_0^t √(D / (2 τ²)) exp(-|t - t'| / τ - ∫_{t'}^t k(t'') dt'') dt'`. -/
theorem integral_coloredLangevinProcess_mul_noise {k lam : ℝ → ℝ} {D τ : ℝ}
    (hD : 0 ≤ D) (hτ : 0 < τ) {η : ℝ → Ω → ℝ} (hk : Continuous k) (hlam : Continuous lam)
    (hη_cont : ∀ ω, Continuous fun s ↦ η s ω) (hη_meas : ∀ s, Measurable (η s))
    (hη_mean : ∀ s, ∫ ω, η s ω ∂μ = 0)
    (hη_cov : ∀ s s', ∫ ω, η s ω * η s' ω ∂μ = correlatedBathKernel τ s s') (t : ℝ) :
    (∫ ω, coloredLangevinProcess k lam D η t ω * η t ω ∂μ) =
      ∫ t' in (0 : ℝ)..t,
        Real.sqrt (D / (2 * τ ^ 2)) *
          Real.exp (-|t - t'| / τ - ∫ t'' in t'..t, k t'') := by
  obtain ⟨hL2, _, hprod_bnd⟩ := memLp_and_bounds_of_cov hτ hη_meas hη_cov
  let A : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, k r
  have hA_cont : Continuous A :=
    intervalIntegral.continuous_primitive (fun a b ↦ hk.intervalIntegrable a b) 0
  let G : ℝ → Ω → ℝ := fun t' ω ↦ (η t' ω * η t ω) * Real.exp (A t')
  obtain ⟨M, hM⟩ := isCompact_uIcc (a := 0) (b := t) |>.exists_bound_of_continuousOn
    (Real.continuous_exp.comp hA_cont).continuousOn
  obtain ⟨hint_G, hswap⟩ := integrable_and_integral_intervalIntegral_comm (F := G) (a := 0) (b := t)
    (B := (1 / (2 * τ)) * max M 0)
    (fun ω ↦ ((hη_cont ω).mul continuous_const).mul (Real.continuous_exp.comp hA_cont))
    (fun t' ↦ ((hη_meas t').mul (hη_meas t)).mul measurable_const)
    (fun t' _ ↦ ((hL2 t').integrable_mul (hL2 t)).mul_const _)
    (fun t' ht' ↦ by
      rw [show (fun ω ↦ ‖G t' ω‖) = fun ω ↦ ‖η t' ω * η t ω‖ * ‖Real.exp (A t')‖ from
        funext fun _ ↦ norm_mul _ _, integral_mul_const]
      exact mul_le_mul (hprod_bnd t' t) ((hM t' ht').trans (le_max_left M 0))
        (norm_nonneg _) (by positivity))
  let udet := Real.exp (-A t) * ∫ s in (0 : ℝ)..t, k s * lam s * Real.exp (A s)
  have hdecomp : (fun ω ↦ coloredLangevinProcess k lam D η t ω * η t ω) =
      fun ω ↦ udet * η t ω +
        (Real.sqrt (2 * D) * Real.exp (-A t)) * ∫ t' in (0 : ℝ)..t, G t' ω := funext fun ω ↦ by
    rw [coloredLangevinProcess_eq_langevinMildProcess D hk hlam ω (hη_cont ω) t,
      langevinMildProcess_def]
    have hmul : (∫ s in (0 : ℝ)..t, η s ω * Real.exp (A s)) * η t ω =
        ∫ t' in (0 : ℝ)..t, G t' ω := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun t' _ ↦ by dsimp [G]; ring
    dsimp [udet, A] at hmul ⊢
    linear_combination Real.sqrt (2 * D) * Real.exp (-∫ s in (0 : ℝ)..t, k s) * hmul
  have hsqrt : Real.sqrt (2 * D) / (2 * τ) = Real.sqrt (D / (2 * τ ^ 2)) := by
    rw [show 2 * τ = Real.sqrt ((2 * τ) ^ 2) from (Real.sqrt_sq (by positivity)).symm,
      ← Real.sqrt_div (by positivity)]
    congr 1; have := hτ.ne'; field_simp
  rw [hdecomp, integral_add (((hL2 t).integrable one_le_two).const_mul _) (hint_G.const_mul _),
    integral_const_mul, hη_mean t, mul_zero, zero_add, integral_const_mul, hswap,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t' _ ↦ ?_
  dsimp [G]; rw [integral_mul_const, hη_cov t' t, correlatedBathKernel_symm τ t' t,
    correlatedBathKernel_apply]
  have hA_diff : A t' - A t = -∫ t'' in t'..t, k t'' := by
    dsimp [A]; linarith [intervalIntegral.integral_add_adjacent_intervals
      (hk.intervalIntegrable (μ := volume) 0 t') (hk.intervalIntegrable (μ := volume) t' t)]
  rw [show Real.sqrt (2 * D) * Real.exp (-A t) *
      (Real.exp (-|t - t'| / τ) / (2 * τ) * Real.exp (A t')) =
      (Real.sqrt (2 * D) / (2 * τ)) *
        (Real.exp (-|t - t'| / τ) * (Real.exp (-A t) * Real.exp (A t'))) by ring,
    hsqrt, ← Real.exp_add, ← Real.exp_add]
  congr 2; linarith

private lemma probeSecondMoment_coloredLangevinProcess_eq {k lam : ℝ → ℝ} {D τ : ℝ}
    (hD : 0 ≤ D) (hτ : 0 < τ) {η : ℝ → Ω → ℝ} (hk : Continuous k) (hlam : Continuous lam)
    (hη_cont : ∀ ω, Continuous fun s ↦ η s ω) (hη_meas : ∀ s, Measurable (η s))
    (hη_mean : ∀ s, ∫ ω, η s ω ∂μ = 0)
    (hη_cov : ∀ s s', ∫ ω, η s ω * η s' ω ∂μ = correlatedBathKernel τ s s') (t : ℝ) :
    let A := fun s ↦ ∫ r in (0 : ℝ)..s, k r
    probeSecondMoment μ (coloredLangevinProcess k lam D η) t =
      probeMean μ (coloredLangevinProcess k lam D η) t ^ 2 +
        2 * D * Real.exp (-2 * A t) *
          ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..t,
            correlatedBathKernel τ s₁ s₂ * Real.exp (A s₁ + A s₂) := by
  intro A
  obtain ⟨hL2, hbnd, hprod_bnd⟩ := memLp_and_bounds_of_cov hτ hη_meas hη_cov
  have hA_cont : Continuous A :=
    intervalIntegral.continuous_primitive (fun a b ↦ hk.intervalIntegrable a b) 0
  let uVal := probeMean μ (coloredLangevinProcess k lam D η) t
  have huVal := probeMean_coloredLangevinProcess D hτ hk hlam hη_cont hη_meas hη_mean hη_cov t
  let F : ℝ → Ω → ℝ := fun s ω ↦ η s ω * Real.exp (A s)
  let I : Ω → ℝ := fun ω ↦ ∫ s in (0 : ℝ)..t, F s ω
  let c := Real.sqrt (2 * D) * Real.exp (-A t)
  obtain ⟨M, hM⟩ := isCompact_uIcc (a := 0) (b := t) |>.exists_bound_of_continuousOn
    (Real.continuous_exp.comp hA_cont).continuousOn
  set M' := max M 0
  obtain ⟨hI_int, hI_swap⟩ := integrable_and_integral_intervalIntegral_comm (F := F)
    (a := 0) (b := t) (B := ((1 / (2 * τ) + 1) / 2) * M')
    (fun ω ↦ (hη_cont ω).mul (Real.continuous_exp.comp hA_cont))
    (fun s ↦ (hη_meas s).mul measurable_const)
    (fun s _ ↦ ((hL2 s).integrable one_le_two).mul_const _)
    (fun s hs ↦ by
      rw [show (fun ω ↦ ‖F s ω‖) = fun ω ↦ ‖η s ω‖ * ‖Real.exp (A s)‖ from
        funext fun _ ↦ norm_mul _ _, integral_mul_const]
      exact mul_le_mul (hbnd s) ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _) (by positivity))
  have hI_zero : (∫ ω, I ω ∂μ) = 0 := by
    dsimp [I]; rw [hI_swap]; simp [F, integral_mul_const, hη_mean]
  let ν : Measure ℝ := volume.restrict (Set.uIoc 0 t)
  have : Fact (volume (Set.uIoc 0 t) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hFunc := measurable_uncurry_of_continuous_of_measurable
    (fun ω ↦ (hη_cont ω).mul (Real.continuous_exp.comp hA_cont))
    (fun s ↦ (hη_meas s).mul measurable_const)
  let Φ : (ℝ × ℝ) × Ω → ℝ := fun q ↦ F q.1.1 q.2 * F q.1.2 q.2
  have hΦ_meas : Measurable Φ :=
    (hFunc.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hFunc.comp (measurable_fst.snd.prodMk measurable_snd))
  have hΦ_int : Integrable Φ ((ν.prod ν).prod μ) := by
    rw [integrable_prod_iff hΦ_meas.aestronglyMeasurable]
    have hae : ∀ᵐ p ∂(ν.prod ν), p.1 ∈ Set.uIcc 0 t ∧ p.2 ∈ Set.uIcc 0 t := by
      dsimp [ν]; rw [Measure.prod_restrict]
      exact (ae_restrict_iff' (measurableSet_uIoc.prod measurableSet_uIoc)).mpr
        (ae_of_all _ fun p hp ↦ ⟨Set.uIoc_subset_uIcc hp.1, Set.uIoc_subset_uIcc hp.2⟩)
    refine ⟨hae.mono fun p _ ↦ ?_, Integrable.mono' (integrable_const ((1 / (2 * τ)) * M' ^ 2))
      hΦ_meas.norm.aestronglyMeasurable.integral_prod_right' (hae.mono fun p hp ↦ ?_)⟩
    · rw [show (fun ω ↦ Φ (p, ω)) =
        fun ω ↦ (η p.1 ω * η p.2 ω) * (Real.exp (A p.1) * Real.exp (A p.2)) by
          ext ω; dsimp [Φ, F]; ring]
      exact ((hL2 p.1).integrable_mul (hL2 p.2)).mul_const _
    · have hnormΦ : (fun ω ↦ ‖Φ (p, ω)‖) =
          fun ω ↦ ‖η p.1 ω * η p.2 ω‖ * (‖Real.exp (A p.1)‖ * ‖Real.exp (A p.2)‖) :=
        funext fun ω ↦ by
          change ‖(η p.1 ω * Real.exp (A p.1)) * (η p.2 ω * Real.exp (A p.2))‖ = _
          rw [show (η p.1 ω * Real.exp (A p.1)) * (η p.2 ω * Real.exp (A p.2)) =
            (η p.1 ω * η p.2 ω) * (Real.exp (A p.1) * Real.exp (A p.2)) by ring,
            norm_mul, norm_mul, norm_mul]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnormΦ,
        integral_mul_const, sq M']
      exact mul_le_mul (hprod_bnd p.1 p.2)
        (mul_le_mul ((hM p.1 hp.1).trans (le_max_left M 0))
          ((hM p.2 hp.2).trans (le_max_left M 0)) (norm_nonneg _) (le_max_right M 0))
        (by positivity) (by positivity)
  set sgn : ℝ := if (0 : ℝ) ≤ t then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by simp only [sgn]; split_ifs <;> norm_num
  have hI_sq_eq : ∀ ω, I ω ^ 2 = ∫ p : ℝ × ℝ, Φ (p, ω) ∂(ν.prod ν) := fun ω ↦ by
    have h1 : I ω = sgn * ∫ s, F s ω ∂ν := by
      simpa [I, ν, sgn, smul_eq_mul] using
        intervalIntegral.intervalIntegral_eq_integral_uIoc (fun s ↦ F s ω) 0 t volume
    rw [h1, show (sgn * ∫ s, F s ω ∂ν) ^ 2 =
      (sgn * sgn) * ((∫ s, F s ω ∂ν) * ∫ s, F s ω ∂ν) by ring,
      hsgn_sq, one_mul, ← MeasureTheory.integral_prod_mul]
  have hI_sq_int : Integrable (fun ω ↦ I ω ^ 2) μ := by
    simp_rw [hI_sq_eq]; exact hΦ_int.integral_prod_right
  let K : ℝ → ℝ → ℝ := fun s₁ s₂ ↦ correlatedBathKernel τ s₁ s₂ * Real.exp (A s₁ + A s₂)
  have hK_cont : Continuous (Function.uncurry K) :=
    (continuous_uncurry_correlatedBathKernel τ).mul
      (Real.continuous_exp.comp ((hA_cont.comp continuous_fst).add (hA_cont.comp continuous_snd)))
  have hK_int : Integrable (Function.uncurry K) (ν.prod ν) := by
    have h := hK_cont.continuousOn.integrableOn_compact (μ := volume.prod volume)
      (isCompact_uIcc (a := 0) (b := t) |>.prod (isCompact_uIcc (a := 0) (b := t))) |>.mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    rwa [IntegrableOn, ← Measure.prod_restrict] at h
  have hI_sq_val : (∫ ω, I ω ^ 2 ∂μ) = ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..t, K s₁ s₂ := by
    simp_rw [hI_sq_eq]
    rw [MeasureTheory.integral_integral_swap (f := fun ω p ↦ Φ (p, ω)) hΦ_int.swap]
    have hslice : ∀ p : ℝ × ℝ, (∫ ω, Φ (p, ω) ∂μ) = K p.1 p.2 := fun p ↦ by
      rw [show (fun ω ↦ Φ (p, ω)) = fun ω ↦ (η p.1 ω * η p.2 ω) * Real.exp (A p.1 + A p.2) by
        ext ω; dsimp [Φ, F]; rw [Real.exp_add]; ring, integral_mul_const, hη_cov p.1 p.2]
    simp_rw [hslice]; rw [MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ K p.1 p.2) hK_int]
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc
      (fun s₁ ↦ ∫ s₂ in (0 : ℝ)..t, K s₁ s₂) 0 t volume]
    have hin : ∀ s₁, (∫ s₂ in (0 : ℝ)..t, K s₁ s₂) = sgn * ∫ s₂, K s₁ s₂ ∂ν := fun s₁ ↦ by
      simpa [ν, sgn, smul_eq_mul] using
        intervalIntegral.intervalIntegral_eq_integral_uIoc (fun s₂ ↦ K s₁ s₂) 0 t volume
    simp_rw [hin, integral_const_mul]; rw [smul_eq_mul, ← mul_assoc, hsgn_sq, one_mul]
  have hexp_sq : (fun ω ↦ (coloredLangevinProcess k lam D η t ω) ^ 2) =
      fun ω ↦ (uVal ^ 2 + (2 * uVal * c) * I ω) + c ^ 2 * (I ω ^ 2) := funext fun ω ↦ by
    rw [coloredLangevinProcess_eq_langevinMildProcess D hk hlam ω (hη_cont ω) t,
      langevinMildProcess_def, ← huVal]; dsimp [uVal, A, c, I, F]; ring
  have hc_sq : c ^ 2 = 2 * D * Real.exp (-2 * A t) := by
    dsimp [c]; rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]; congr 1; ring
  have hi_lin : Integrable (fun ω ↦ uVal ^ 2 + (2 * uVal * c) * I ω) μ :=
    (integrable_const (uVal ^ 2)).add (hI_int.const_mul (2 * uVal * c))
  rw [probeSecondMoment_apply, hexp_sq, integral_add hi_lin (hI_sq_int.const_mul (c ^ 2)),
    integral_add (integrable_const (uVal ^ 2)) (hI_int.const_mul (2 * uVal * c)),
    integral_const, integral_const_mul, hI_zero, integral_const_mul, hI_sq_val, hc_sq]
  dsimp [uVal, K]; simp only [measureReal_def, measure_univ, ENNReal.toReal_one]; ring

/-- Second-moment ODE under exponentially correlated probe noise: for `0 ≤ D` and `0 < τ`,
`w(t) = probeSecondMoment μ (coloredLangevinProcess k lam D η) t` satisfies
`w'(t) = -2 k(t) (w(t) - λ(t) u(t)) + √(8 D) 𝔼_η[x(t) η(t)]` at every `t : ℝ`. -/
theorem hasDerivAt_probeSecondMoment_coloredLangevinProcess {k lam : ℝ → ℝ} {D τ : ℝ}
    (hD : 0 ≤ D) (hτ : 0 < τ) {η : ℝ → Ω → ℝ} (hk : Continuous k) (hlam : Continuous lam)
    (hη_cont : ∀ ω, Continuous fun s ↦ η s ω) (hη_meas : ∀ s, Measurable (η s))
    (hη_mean : ∀ s, ∫ ω, η s ω ∂μ = 0)
    (hη_cov : ∀ s s', ∫ ω, η s ω * η s' ω ∂μ = correlatedBathKernel τ s s') (t : ℝ) :
    HasDerivAt (probeSecondMoment μ (coloredLangevinProcess k lam D η))
      (-2 * k t * (probeSecondMoment μ (coloredLangevinProcess k lam D η) t -
          lam t * probeMean μ (coloredLangevinProcess k lam D η) t) +
        Real.sqrt (8 * D) *
          ∫ ω, coloredLangevinProcess k lam D η t ω * η t ω ∂μ) t := by
  let A : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, k r
  have hA_cont : Continuous A :=
    intervalIntegral.continuous_primitive (fun a b ↦ hk.intervalIntegrable a b) 0
  have hA_deriv : HasDerivAt A (k t) t :=
    intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 0 t)
      (hk.stronglyMeasurableAtFilter volume (𝓝 t)) hk.continuousAt
  let K : ℝ → ℝ → ℝ := fun s₁ s₂ ↦ correlatedBathKernel τ s₁ s₂ * Real.exp (A s₁ + A s₂)
  have hK_cont : Continuous (Function.uncurry K) :=
    (continuous_uncurry_correlatedBathKernel τ).mul
      (Real.continuous_exp.comp ((hA_cont.comp continuous_fst).add (hA_cont.comp continuous_snd)))
  have hQ_deriv : HasDerivAt (fun r ↦ ∫ s₁ in (0 : ℝ)..r, ∫ s₂ in (0 : ℝ)..r, K s₁ s₂)
      (2 * ∫ s in (0 : ℝ)..t, K t s) t :=
    hasDerivAt_double_intervalIntegral_symm hK_cont
      (fun x y ↦ by dsimp [K]; rw [correlatedBathKernel_symm, add_comm]) t
  let u := probeMean μ (coloredLangevinProcess k lam D η)
  have hu2_deriv : HasDerivAt (fun r ↦ u r ^ 2) (2 * u t * (-k t * (u t - lam t))) t := by
    convert (hasDerivAt_probeMean_coloredLangevinProcess D hτ hk hlam
      hη_cont hη_meas hη_mean hη_cov t).pow 2 using 1; ring
  have hexp_deriv : HasDerivAt (fun r ↦ 2 * D * Real.exp (-2 * A r))
      (2 * D * (Real.exp (-2 * A t) * (-2 * k t))) t :=
    (hA_deriv.const_mul (-2)).exp.const_mul (2 * D)
  have hw_fun : probeSecondMoment μ (coloredLangevinProcess k lam D η) =
      fun r ↦ u r ^ 2 + (2 * D * Real.exp (-2 * A r)) *
        ∫ s₁ in (0 : ℝ)..r, ∫ s₂ in (0 : ℝ)..r, K s₁ s₂ :=
    funext fun r ↦ probeSecondMoment_coloredLangevinProcess_eq hD hτ hk hlam
      hη_cont hη_meas hη_mean hη_cov r
  have hsqrt8 : Real.sqrt (8 * D) * Real.sqrt (D / (2 * τ ^ 2)) = 2 * D / τ := by
    rw [← Real.sqrt_mul (by positivity),
      show 8 * D * (D / (2 * τ ^ 2)) = (2 * D / τ) ^ 2 by have := hτ.ne'; field_simp; ring,
      Real.sqrt_sq (by positivity)]
  have hsource_eq : 2 * D * Real.exp (-2 * A t) * (2 * ∫ s in (0 : ℝ)..t, K t s) =
      Real.sqrt (8 * D) * ∫ ω, coloredLangevinProcess k lam D η t ω * η t ω ∂μ := by
    have hlhs : 2 * D * Real.exp (-2 * A t) * (2 * ∫ s in (0 : ℝ)..t, K t s) =
        ∫ t' in (0 : ℝ)..t, (4 * D * Real.exp (-2 * A t)) * K t t' := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [hlhs,
      integral_coloredLangevinProcess_mul_noise hD hτ hk hlam hη_cont hη_meas hη_mean hη_cov t,
      ← intervalIntegral.integral_const_mul (Real.sqrt (8 * D))]
    refine intervalIntegral.integral_congr fun t' _ ↦ ?_
    dsimp [K]; rw [correlatedBathKernel_apply]
    have hA_diff : -2 * A t + (A t + A t') = -∫ t'' in t'..t, k t'' := by
      dsimp [A]; linarith [intervalIntegral.integral_add_adjacent_intervals
        (hk.intervalIntegrable (μ := volume) 0 t') (hk.intervalIntegrable (μ := volume) t' t)]
    rw [show 4 * D * Real.exp (-2 * A t) *
        (Real.exp (-|t - t'| / τ) / (2 * τ) * Real.exp (A t + A t')) =
        (2 * D / τ) * (Real.exp (-|t - t'| / τ) *
          (Real.exp (-2 * A t) * Real.exp (A t + A t'))) by have := hτ.ne'; field_simp; ring,
      ← hsqrt8, ← Real.exp_add, hA_diff, ← Real.exp_add, mul_assoc, ← sub_eq_add_neg]
  have hwt : probeSecondMoment μ (coloredLangevinProcess k lam D η) t =
      u t ^ 2 + (2 * D * Real.exp (-2 * A t)) *
        ∫ s₁ in (0 : ℝ)..t, ∫ s₂ in (0 : ℝ)..t, K s₁ s₂ := congrFun hw_fun t
  rw [hwt, hw_fun]
  convert hu2_deriv.add (hexp_deriv.mul hQ_deriv) using 1
  rw [hsource_eq]; dsimp [u]; ring

end ColoredMoments

/-! ### Fast-switching correlated-noise variance ODE, Euler-Lagrange extremals, and optimality -/

private lemma integral_exp_mul_eq {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Real.exp (a * s)) = (Real.exp (a * t) - 1) / a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ Real.exp (a * s) / a) (fun s _ ↦ ?_)
    ((by fun_prop : Continuous _).intervalIntegrable 0 t) |>.trans (by simp [sub_div])
  convert (((hasDerivAt_id' s).const_mul a).exp).div_const a using 1
  field_simp [ha]

/-- Fast-switching correlated-noise variance source term
`(2 D / (1 + k̄ τ)) (1 - exp(-(k̄ + τ⁻¹) t))`. -/
noncomputable def correlatedNoiseSource (D kBar τ t : ℝ) : ℝ :=
  (2 * D / (1 + kBar * τ)) * (1 - Real.exp (-(kBar + τ⁻¹) * t))

/-- Definitional expansion of `correlatedNoiseSource`. -/
lemma correlatedNoiseSource_def (D kBar τ t : ℝ) :
    correlatedNoiseSource D kBar τ t =
      (2 * D / (1 + kBar * τ)) * (1 - Real.exp (-(kBar + τ⁻¹) * t)) := by rfl

/-- Pointwise evaluation of `correlatedNoiseSource`. -/
@[simp]
lemma correlatedNoiseSource_apply (D kBar τ t : ℝ) :
    correlatedNoiseSource D kBar τ t =
      (2 * D / (1 + kBar * τ)) * (1 - Real.exp (-(kBar + τ⁻¹) * t)) := by rfl

/-- Short-time vanishing of the correlated-noise variance source at `t = 0`, contrasting with the
positive constant white-noise forcing `2 D`. -/
theorem correlatedNoiseSource_zero (D kBar τ : ℝ) :
    correlatedNoiseSource D kBar τ 0 = 0 := by simp [correlatedNoiseSource_apply]

/-- Initial slope `2 D / τ` of `correlatedNoiseSource` at `t = 0` whenever `τ ≠ 0` and
`1 + kBar * τ ≠ 0`. -/
theorem hasDerivAt_correlatedNoiseSource_zero {D kBar τ : ℝ}
    (hτ : τ ≠ 0) (hden : 1 + kBar * τ ≠ 0) :
    HasDerivAt (correlatedNoiseSource D kBar τ) (2 * D / τ) 0 := by
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-(kBar + τ⁻¹) * t)) (-(kBar + τ⁻¹)) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul (-(kBar + τ⁻¹))).exp using 1; simp
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(kBar + τ⁻¹) * t)) (kBar + τ⁻¹) 0 := by
    simpa using he.const_sub (1 : ℝ)
  rw [show correlatedNoiseSource D kBar τ =
    fun t ↦ (2 * D / (1 + kBar * τ)) * (1 - Real.exp (-(kBar + τ⁻¹) * t)) by rfl]
  convert hsub.const_mul (2 * D / (1 + kBar * τ)) using 1
  have hden' : 1 + τ * kBar ≠ 0 := by rwa [mul_comm]
  field_simp; ring

/-- Closed-form evaluation of the scaled noise-position correlation integral for constant trap
stiffness `k(t'') ≡ kBar` on `0 ≤ t`, yielding `correlatedNoiseSource D kBar τ t`. -/
theorem sqrt_eight_mul_integral_const_stiffness_eq_correlatedNoiseSource
    {D kBar τ t : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ) (hden : 1 + kBar * τ ≠ 0) (ht : 0 ≤ t) :
    Real.sqrt (8 * D) *
      (∫ t' in (0 : ℝ)..t,
        Real.sqrt (D / (2 * τ ^ 2)) *
          Real.exp (-|t - t'| / τ - ∫ _ in t'..t, kBar)) =
      correlatedNoiseSource D kBar τ t := by
  have hτ_ne : τ ≠ 0 := hτ.ne'
  set α := kBar + τ⁻¹
  have hα_eq : α = (1 + kBar * τ) / τ := by simp only [α]; field_simp; ring
  have hα_ne : α ≠ 0 := hα_eq ▸ div_ne_zero hden hτ_ne
  have hsqrt8 : Real.sqrt (8 * D) * Real.sqrt (D / (2 * τ ^ 2)) = 2 * D / τ := by
    rw [← Real.sqrt_mul (by positivity),
      show 8 * D * (D / (2 * τ ^ 2)) = (2 * D / τ) ^ 2 by field_simp; ring,
      Real.sqrt_sq (by positivity)]
  have hcongr : Set.EqOn
      (fun t' ↦ Real.sqrt (D / (2 * τ ^ 2)) *
        Real.exp (-|t - t'| / τ - ∫ _ in t'..t, kBar))
      (fun t' ↦ (Real.sqrt (D / (2 * τ ^ 2)) * Real.exp (-α * t)) * Real.exp (α * t'))
      (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]; intro t' ht'; dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr ht'.2), intervalIntegral.integral_const, smul_eq_mul,
      mul_assoc, ← Real.exp_add]; congr 2; simp only [α]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_exp_mul_eq hα_ne t]
  have hexp : Real.exp (-α * t) * (Real.exp (α * t) - 1) = 1 - Real.exp (-α * t) := by
    rw [mul_sub, ← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero, mul_one]
  calc
    Real.sqrt (8 * D) * (Real.sqrt (D / (2 * τ ^ 2)) * Real.exp (-α * t) *
        ((Real.exp (α * t) - 1) / α))
        = ((Real.sqrt (8 * D) * Real.sqrt (D / (2 * τ ^ 2))) / α) *
            (Real.exp (-α * t) * (Real.exp (α * t) - 1)) := by ring
    _ = (2 * D / (1 + kBar * τ)) * (1 - Real.exp (-α * t)) := by
          rw [hsqrt8, hexp]; congr 1; rw [hα_eq]; field_simp [hτ_ne, hden]
    _ = correlatedNoiseSource D kBar τ t := by simp only [correlatedNoiseSource_apply, α]

/-- Fast-switching variance integral
`∫_0^t correlatedNoiseSource D kBar τ t' * exp(-2 k̄ (t - t')) dt'`. -/
noncomputable def correlatedVarianceIntegral (D kBar τ t : ℝ) : ℝ :=
  ∫ t' in (0 : ℝ)..t, correlatedNoiseSource D kBar τ t' * Real.exp (-2 * kBar * (t - t'))

/-- Definitional expansion of `correlatedVarianceIntegral`. -/
lemma correlatedVarianceIntegral_def (D kBar τ t : ℝ) :
    correlatedVarianceIntegral D kBar τ t =
      ∫ t' in (0 : ℝ)..t,
        correlatedNoiseSource D kBar τ t' * Real.exp (-2 * kBar * (t - t')) := by rfl

/-- At `t = 0`, `correlatedVarianceIntegral` vanishes. -/
@[simp]
theorem correlatedVarianceIntegral_zero (D kBar τ : ℝ) :
    correlatedVarianceIntegral D kBar τ 0 = 0 := by simp [correlatedVarianceIntegral_def]

/-- Linear ODE satisfied by `correlatedVarianceIntegral`:
`v'(t) = -2 k̄ v(t) + correlatedNoiseSource D kBar τ t` for every `t : ℝ`. -/
theorem hasDerivAt_correlatedVarianceIntegral (D kBar τ t : ℝ) :
    HasDerivAt (correlatedVarianceIntegral D kBar τ)
      (-2 * kBar * correlatedVarianceIntegral D kBar τ t +
        correlatedNoiseSource D kBar τ t) t := by
  let F : ℝ → ℝ := fun t' ↦ correlatedNoiseSource D kBar τ t' * Real.exp (2 * kBar * t')
  have hF_cont : Continuous F := by simp only [F, correlatedNoiseSource_apply]; fun_prop
  have heq : correlatedVarianceIntegral D kBar τ =
      fun s ↦ Real.exp (-2 * kBar * s) * ∫ t' in (0 : ℝ)..s, F t' := funext fun s ↦ by
    rw [correlatedVarianceIntegral_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t' _ ↦ by
      dsimp [F]; rw [show -2 * kBar * (s - t') = -2 * kBar * s + 2 * kBar * t' by ring,
        Real.exp_add]; ring
  have he_deriv : HasDerivAt (fun s ↦ Real.exp (-2 * kBar * s))
      (Real.exp (-2 * kBar * t) * (-2 * kBar)) t := by
    convert ((hasDerivAt_id' t).const_mul (-2 * kBar)).exp using 1; ring
  have hI_deriv := intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable 0 t)
    (hF_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hF_cont.continuousAt
  rw [heq]; convert he_deriv.mul hI_deriv using 1; dsimp [F]
  have hcancel : Real.exp (-2 * kBar * t) * Real.exp (2 * kBar * t) = 1 := by
    rw [← Real.exp_add, show -2 * kBar * t + 2 * kBar * t = 0 by ring, Real.exp_zero]
  linear_combination correlatedNoiseSource D kBar τ t * hcancel.symm

/-- Continuity of `t ↦ correlatedVarianceIntegral D kBar τ t` on `ℝ`. -/
theorem continuous_correlatedVarianceIntegral (D kBar τ : ℝ) :
    Continuous (correlatedVarianceIntegral D kBar τ) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_correlatedVarianceIntegral D kBar τ t).continuousAt

/-- Extremal second positional moment `w(t) = c² t² + correlatedVarianceIntegral D kBar τ t`
along a constant-speed transport trajectory `u(t) = c t` starting from `x(0) = 0`. -/
noncomputable def correlatedExtremalW (D kBar τ c t : ℝ) : ℝ :=
  c ^ 2 * t ^ 2 + correlatedVarianceIntegral D kBar τ t

/-- Definitional expansion of `correlatedExtremalW`. -/
lemma correlatedExtremalW_def (D kBar τ c t : ℝ) :
    correlatedExtremalW D kBar τ c t =
      c ^ 2 * t ^ 2 + correlatedVarianceIntegral D kBar τ t := by rfl

/-- At `t = 0`, `correlatedExtremalW` vanishes. -/
@[simp]
theorem correlatedExtremalW_zero (D kBar τ c : ℝ) :
    correlatedExtremalW D kBar τ c 0 = 0 := by simp [correlatedExtremalW_def]

/-- Predicate expressing that `(u, w)` solves the coupled fast-switching correlated-noise moment
ODEs `u'(t) = -k̄ (u(t) - λ(t))` and
`w'(t) = -2 k̄ (w(t) - λ(t) u(t)) + correlatedNoiseSource D kBar τ t` on a time domain `s`. -/
def SolvesCorrelatedTransportMomentODEs (kBar : ℝ) (lam : ℝ → ℝ) (D τ : ℝ)
    (u w : ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ t ∈ s, HasDerivAt u (-kBar * (u t - lam t)) t) ∧
    (∀ t ∈ s, HasDerivAt w
      (-2 * kBar * (w t - lam t * u t) + correlatedNoiseSource D kBar τ t) t)

/-- Definitional expansion of `SolvesCorrelatedTransportMomentODEs`. -/
lemma solvesCorrelatedTransportMomentODEs_def (kBar : ℝ) (lam : ℝ → ℝ) (D τ : ℝ)
    (u w : ℝ → ℝ) (s : Set ℝ) :
    SolvesCorrelatedTransportMomentODEs kBar lam D τ u w s ↔
      (∀ t ∈ s, HasDerivAt u (-kBar * (u t - lam t)) t) ∧
        (∀ t ∈ s, HasDerivAt w
          (-2 * kBar * (w t - lam t * u t) + correlatedNoiseSource D kBar τ t) t) := by rfl

/-- Pointwise equivalence for `SolvesCorrelatedTransportMomentODEs`. -/
@[simp]
lemma solvesCorrelatedTransportMomentODEs_iff {kBar : ℝ} {lam : ℝ → ℝ} {D τ : ℝ}
    {u w : ℝ → ℝ} {s : Set ℝ} :
    SolvesCorrelatedTransportMomentODEs kBar lam D τ u w s ↔
      (∀ t ∈ s, HasDerivAt u (-kBar * (u t - lam t)) t) ∧
        (∀ t ∈ s, HasDerivAt w
          (-2 * kBar * (w t - lam t * u t) + correlatedNoiseSource D kBar τ t) t) := by rfl

/-- For constant stiffness `k ≡ kBar` on `[0, ∞)`, the colored-noise Langevin moments `(probeMean,
probeSecondMoment)` satisfy `SolvesCorrelatedTransportMomentODEs` on `Set.Ici 0`. -/
theorem solvesCorrelatedTransportMomentODEs_coloredLangevinProcess_const_stiffness
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {kBar D τ : ℝ} {lam : ℝ → ℝ} {η : ℝ → Ω → ℝ}
    (hD : 0 ≤ D) (hτ : 0 < τ) (hden : 1 + kBar * τ ≠ 0) (hlam : Continuous lam)
    (hη_cont : ∀ ω, Continuous fun s ↦ η s ω) (hη_meas : ∀ s, Measurable (η s))
    (hη_mean : ∀ s, ∫ ω, η s ω ∂μ = 0)
    (hη_cov : ∀ s s', ∫ ω, η s ω * η s' ω ∂μ = correlatedBathKernel τ s s') :
    SolvesCorrelatedTransportMomentODEs kBar lam D τ
      (probeMean μ (coloredLangevinProcess (fun _ ↦ kBar) lam D η))
      (probeSecondMoment μ (coloredLangevinProcess (fun _ ↦ kBar) lam D η)) (Set.Ici 0) := by
  refine ⟨fun t _ ↦ hasDerivAt_probeMean_coloredLangevinProcess D hτ continuous_const hlam
    hη_cont hη_meas hη_mean hη_cov t, fun t ht ↦ ?_⟩
  have hw := hasDerivAt_probeSecondMoment_coloredLangevinProcess (k := fun _ ↦ kBar) hD hτ
    continuous_const hlam hη_cont hη_meas hη_mean hη_cov t
  rwa [integral_coloredLangevinProcess_mul_noise hD hτ continuous_const hlam
    hη_cont hη_meas hη_mean hη_cov t,
    sqrt_eight_mul_integral_const_stiffness_eq_correlatedNoiseSource hD hτ hden ht] at hw

/-- The constant-speed pair `u(t) = c t`, `w(t) = correlatedExtremalW D kBar τ c t` driven by the
interior protocol `λ(t) = c t + c / k̄` solves `SolvesCorrelatedTransportMomentODEs` on all of `ℝ`
with initial values `u(0) = 0` and `w(0) = 0`. -/
theorem solvesCorrelatedTransportMomentODEs_constSpeed {kBar D τ c : ℝ} (hk : 0 < kBar) :
    SolvesCorrelatedTransportMomentODEs kBar (fun t ↦ c * t + c / kBar) D τ
      (fun t ↦ c * t) (correlatedExtremalW D kBar τ c) Set.univ ∧
      (fun t ↦ c * t) 0 = 0 ∧ correlatedExtremalW D kBar τ c 0 = 0 := by
  have hk_ne : kBar ≠ 0 := hk.ne'
  refine ⟨⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩, by ring, correlatedExtremalW_zero D kBar τ c⟩
  · convert (hasDerivAt_id' t).const_mul c using 1; field_simp; ring
  · have ht2 : HasDerivAt (fun s : ℝ ↦ c ^ 2 * s ^ 2) (c ^ 2 * (2 * t)) t := by
      convert ((hasDerivAt_id' t).pow 2).const_mul (c ^ 2) using 1; ring
    have hw_eq : correlatedExtremalW D kBar τ c =
        fun s ↦ c ^ 2 * s ^ 2 + correlatedVarianceIntegral D kBar τ s :=
      funext fun s ↦ correlatedExtremalW_def D kBar τ c s
    rw [hw_eq]
    convert ht2.add (hasDerivAt_correlatedVarianceIntegral D kBar τ t) using 1
    field_simp; ring

private lemma eulerLagrange1D_sub_timeFn (L : ℝ × ℝ × ℝ → ℝ) (g y : ℝ → ℝ) (t : ℝ) :
    TauCeti.eulerLagrange1D (fun p ↦ L p - g p.2.2) y t = TauCeti.eulerLagrange1D L y t := by
  let L' : ℝ × ℝ × ℝ → ℝ := fun p ↦ L p - g p.2.2
  have hmom : TauCeti.lagrangianMomentum L' y = TauCeti.lagrangianMomentum L y := by
    ext s; rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianMomentum_def,
      TauCeti.lagrangianVelDeriv_def, TauCeti.lagrangianVelDeriv_def]
    exact deriv_sub_const (g s)
  have hpos : TauCeti.lagrangianPosDeriv L' (deriv y t) (y t) t =
      TauCeti.lagrangianPosDeriv L (deriv y t) (y t) t := by
    rw [TauCeti.lagrangianPosDeriv_def, TauCeti.lagrangianPosDeriv_def]
    exact deriv_sub_const (g t)
  change TauCeti.eulerLagrange1D L' y t = TauCeti.eulerLagrange1D L y t
  rw [TauCeti.eulerLagrange1D_def, TauCeti.eulerLagrange1D_def, hmom, hpos]

/-- Pointwise Euler-Lagrange operator `TauCeti.eulerLagrange1D` in `u` and `w` for the
correlated-noise Lagrange integrand, showing that `u(t) = c t` and any exponential multiplier
`Λ_w(t) = Λ_0 exp(2 k̄ t) - σ_k² / (2 k̄)` annihilate both variational derivatives identically. -/
theorem eulerLagrange1D_correlatedTransport {kBar sigSq D τ c lam0Const t : ℝ} (hk : 0 < kBar) :
    let lamW := fun s ↦ lam0Const * Real.exp (2 * kBar * s) - sigSq / (2 * kBar)
    let w := correlatedExtremalW D kBar τ c
    TauCeti.eulerLagrange1D
      (fun (udot, uval, s) ↦
        (1 + sigSq / kBar ^ 2) * udot ^ 2 + sigSq * (w s - uval ^ 2) +
          lamW s * (deriv w s + 2 * kBar * w s - 2 * uval * udot -
            2 * kBar * uval ^ 2 - correlatedNoiseSource D kBar τ s))
      (fun s ↦ c * s) t = 0 ∧
    TauCeti.eulerLagrange1D
      (fun (wdot, wval, s) ↦
        (1 + sigSq / kBar ^ 2) * deriv (fun r ↦ c * r) s ^ 2 + sigSq * (wval - (c * s) ^ 2) +
          lamW s * (wdot + 2 * kBar * wval - 2 * (c * s) * deriv (fun r ↦ c * r) s -
            2 * kBar * (c * s) ^ 2 - correlatedNoiseSource D kBar τ s))
      w t = 0 := by
  intro lamW w
  have hmul_ode := transportMultiplier_deriv_eq_zero (sigSq := sigSq) hk lam0Const t
  let L0 : ℝ × ℝ × ℝ → ℝ := fun (udot, uval, s) ↦
    (1 + sigSq / kBar ^ 2) * udot ^ 2 + sigSq * (w s - uval ^ 2) +
      lamW s * (deriv w s + 2 * kBar * w s - 2 * uval * udot - 2 * kBar * uval ^ 2 - 2 * 0)
  let Lw0 : ℝ × ℝ × ℝ → ℝ := fun (wdot, wval, s) ↦
    (1 + sigSq / kBar ^ 2) * deriv (fun r ↦ c * r) s ^ 2 + sigSq * (wval - (c * s) ^ 2) +
      lamW s * (wdot + 2 * kBar * wval - 2 * (c * s) * deriv (fun r ↦ c * r) s -
        2 * kBar * (c * s) ^ 2 - 2 * 0)
  have hL1 : (fun (udot, uval, s) ↦
      (1 + sigSq / kBar ^ 2) * udot ^ 2 + sigSq * (w s - uval ^ 2) +
        lamW s * (deriv w s + 2 * kBar * w s - 2 * uval * udot -
          2 * kBar * uval ^ 2 - correlatedNoiseSource D kBar τ s)) =
      fun p ↦ L0 p - lamW p.2.2 * correlatedNoiseSource D kBar τ p.2.2 := by
    ext ⟨v, q, s⟩; simp only [L0]; ring
  have hL2 : (fun (wdot, wval, s) ↦
      (1 + sigSq / kBar ^ 2) * deriv (fun r ↦ c * r) s ^ 2 + sigSq * (wval - (c * s) ^ 2) +
        lamW s * (wdot + 2 * kBar * wval - 2 * (c * s) * deriv (fun r ↦ c * r) s -
          2 * kBar * (c * s) ^ 2 - correlatedNoiseSource D kBar τ s)) =
      fun p ↦ Lw0 p - lamW p.2.2 * correlatedNoiseSource D kBar τ p.2.2 := by
    ext ⟨v, q, s⟩; simp only [Lw0]; ring
  refine ⟨?_, ?_⟩
  · rw [hL1, eulerLagrange1D_sub_timeFn L0 (fun s ↦ lamW s * correlatedNoiseSource D kBar τ s),
      eulerLagrange1D_transportMean (D := 0) w (by fun_prop) (by dsimp [lamW]; fun_prop), hmul_ode]
    have hd1 : deriv (fun s : ℝ ↦ c * s) = fun _ ↦ c :=
      funext fun s ↦ ((hasDerivAt_id' s).const_mul c |>.congr_deriv (by ring)).deriv
    rw [hd1]; simp
  · rw [hL2, eulerLagrange1D_sub_timeFn Lw0 (fun s ↦ lamW s * correlatedNoiseSource D kBar τ s),
      eulerLagrange1D_transportSecondMoment kBar sigSq 0 (fun r ↦ c * r) w lamW t]
    exact hmul_ode

/-- Protocol-independence of positional variance under correlated probe noise: for any trajectory
`(u, w)` solving `SolvesCorrelatedTransportMomentODEs` on `[0, T]` with initial variance
`w(0) - u(0)² = 0`, `w(t) - u(t)² = correlatedVarianceIntegral D kBar τ t` throughout `[0, T]`. -/
theorem correlatedTransportVariance_eq_integral {kBar D τ T : ℝ} {lam u w : ℝ → ℝ}
    (hode : SolvesCorrelatedTransportMomentODEs kBar lam D τ u w (Set.Icc 0 T))
    (hvar0 : w 0 - u 0 ^ 2 = 0) :
    ∀ t ∈ Set.Icc 0 T, w t - u t ^ 2 = correlatedVarianceIntegral D kBar τ t := by
  obtain ⟨hu_ode, hw_ode⟩ := hode
  intro t ht
  let F : ℝ → ℝ := fun s ↦
    (w s - u s ^ 2 - correlatedVarianceIntegral D kBar τ s) * Real.exp (2 * kBar * s)
  have hF_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt F 0 (Set.Icc 0 T) s := fun s hs ↦ by
    have hu2 : HasDerivAt (fun r ↦ u r ^ 2) (2 * u s * (-kBar * (u s - lam s))) s := by
      convert (hu_ode s hs).pow 2 using 1; ring
    have hv := ((hw_ode s hs).sub hu2).sub (hasDerivAt_correlatedVarianceIntegral D kBar τ s)
    have he : HasDerivAt (fun r ↦ Real.exp (2 * kBar * r))
        (Real.exp (2 * kBar * s) * (2 * kBar)) s := by
      convert ((hasDerivAt_id' s).const_mul (2 * kBar)).exp using 1; ring
    exact (by convert hv.mul he using 1; simp only [Pi.sub_apply]; ring : HasDerivAt F 0 s)
      |>.hasDerivWithinAt
  have hFt : F t = 0 := (isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hF_deriv ht
    ⟨le_rfl, ht.1.trans ht.2⟩).trans (by simp [F, hvar0])
  linarith [(mul_eq_zero.mp hFt).resolve_right (Real.exp_ne_zero (2 * kBar * t))]

/-! ### Constant-speed correlated work, suppression of zero-time transition, and limits -/

/-- Mean transport work along a constant-speed trajectory `u(t) = c t` of duration `T` under
exponentially correlated probe noise starting from `x(0) = 0`, adding the integrated correlated
variance penalty to the deterministic dragging and endpoint-jump costs. -/
noncomputable def correlatedTransportWorkConstSpeed (kBar sigSq D τ lamT T c : ℝ) : ℝ :=
  (1 + sigSq / kBar ^ 2) * c ^ 2 * T +
    sigSq * (∫ t in (0 : ℝ)..T, correlatedVarianceIntegral D kBar τ t) +
    (kBar / 2) * (lamT - c * T) ^ 2

/-- Definitional expansion of `correlatedTransportWorkConstSpeed`. -/
lemma correlatedTransportWorkConstSpeed_def (kBar sigSq D τ lamT T c : ℝ) :
    correlatedTransportWorkConstSpeed kBar sigSq D τ lamT T c =
      (1 + sigSq / kBar ^ 2) * c ^ 2 * T +
        sigSq * (∫ t in (0 : ℝ)..T, correlatedVarianceIntegral D kBar τ t) +
        (kBar / 2) * (lamT - c * T) ^ 2 := by rfl

/-- Additive decomposition relating `correlatedTransportWorkConstSpeed` to zero-diffusivity
`transportWorkConstSpeed` plus the speed-independent correlated variance contribution. -/
theorem correlatedTransportWorkConstSpeed_eq_zero_noise_add (kBar sigSq D τ lamT T c : ℝ) :
    correlatedTransportWorkConstSpeed kBar sigSq D τ lamT T c =
      transportWorkConstSpeed kBar sigSq 0 lamT T c +
        sigSq * ∫ t in (0 : ℝ)..T, correlatedVarianceIntegral D kBar τ t := by
  rw [correlatedTransportWorkConstSpeed_def, transportWorkConstSpeed_def]; ring

/-- Along `u(t) = c t`, `w(t) = correlatedExtremalW D kBar τ c t`, and `λ(t) = c t + c / k̄`,
total fast-switching transport work equals `correlatedTransportWorkConstSpeed`. -/
theorem fastTransportTotalWork_correlatedConstSpeed {kBar sigSq D τ lamT T c : ℝ} (hk : 0 < kBar) :
    fastTransportTotalWork kBar sigSq 0 lamT (fun t ↦ c * t + c / kBar)
      (fun t ↦ c * t) (correlatedExtremalW D kBar τ c) T =
      correlatedTransportWorkConstSpeed kBar sigSq D τ lamT T c := by
  have hk_ne : kBar ≠ 0 := hk.ne'
  have hdlam : ∀ t, deriv (fun s ↦ c * s + c / kBar) t = c := fun t ↦
    (((hasDerivAt_id' t).const_mul c).add_const (c / kBar) |>.congr_deriv (by ring)).deriv
  have hcongr : (fun t ↦
      kBar * deriv (fun s ↦ c * s + c / kBar) t * ((c * t + c / kBar) - c * t) +
        sigSq * ((c * t + c / kBar) ^ 2 + correlatedExtremalW D kBar τ c t -
          2 * (c * t + c / kBar) * (c * t))) =
      fun t ↦ (1 + sigSq / kBar ^ 2) * c ^ 2 + sigSq * correlatedVarianceIntegral D kBar τ t := by
    ext t; rw [hdlam t, correlatedExtremalW_def]; field_simp; ring
  have hint_v :=
    (continuous_correlatedVarianceIntegral D kBar τ).intervalIntegrable (μ := volume) 0 T
  rw [fastTransportTotalWork_def, fastTransportInteriorWork_def, hcongr,
    intervalIntegral.integral_add intervalIntegrable_const (hint_v.const_mul sigSq),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    correlatedTransportWorkConstSpeed_def]
  simp only [trapJumpWork_def, sub_zero, smul_eq_mul]; field_simp; ring

/-- Global variational optimality over all smooth protocols under correlated probe noise: for any
`C¹` protocol `lam` and moment pair `(u, w)` solving `SolvesCorrelatedTransportMomentODEs` on
`[0, T]` (`0 < T`) from `u(0) = 0, w(0) = 0`, the constant-speed protocol of speed `c = u(T) / T`
achieves less or equal total transport work. -/
theorem correlatedTransportWorkConstSpeed_le_fastTransportTotalWork
    {kBar sigSq D τ lamT T : ℝ} {lam u w : ℝ → ℝ}
    (hk : 0 < kBar) (hsig : 0 ≤ sigSq) (hT : 0 < T) (hlam : ContDiff ℝ 1 lam)
    (hode : SolvesCorrelatedTransportMomentODEs kBar lam D τ u w (Set.Icc 0 T))
    (hu0 : u 0 = 0) (hw0 : w 0 = 0) :
    correlatedTransportWorkConstSpeed kBar sigSq D τ lamT T (u T / T) ≤
      fastTransportTotalWork kBar sigSq 0 lamT lam u w T := by
  have hvar := correlatedTransportVariance_eq_integral hode (by simp [hu0, hw0])
  obtain ⟨hu_ode, _⟩ := hode
  have hw0_ode : SolvesTransportMomentODEs (fun _ ↦ kBar) lam 0 u (fun t ↦ u t ^ 2) (Set.Icc 0 T) :=
    solvesTransportMomentODEs_iff.mpr
      ⟨hu_ode, fun t ht ↦ by convert (hu_ode t ht).pow 2 using 1; ring⟩
  have hwork_split : fastTransportTotalWork kBar sigSq 0 lamT lam u w T =
      fastTransportTotalWork kBar sigSq 0 lamT lam u (fun t ↦ u t ^ 2) T +
        sigSq * ∫ t in (0 : ℝ)..T, correlatedVarianceIntegral D kBar τ t := by
    have huIcc : Set.uIcc 0 T = Set.Icc 0 T := Set.uIcc_of_le hT.le
    have hu_cont : ContinuousOn u (Set.Icc 0 T) := fun t ht ↦
      (hu_ode t ht).continuousAt.continuousWithinAt
    have hdlam_cont : Continuous (deriv lam) := by simpa using hlam.continuous_deriv le_rfl
    have hi0 : IntervalIntegrable (fun t ↦ kBar * deriv lam t * (lam t - u t) +
        sigSq * (lam t ^ 2 + u t ^ 2 - 2 * lam t * u t)) volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_; rw [huIcc]
      exact ((continuousOn_const.mul hdlam_cont.continuousOn).mul
        (hlam.continuous.continuousOn.sub hu_cont)).add
        (continuousOn_const.mul (((hlam.continuous.continuousOn.pow 2).add (hu_cont.pow 2)).sub
          ((continuousOn_const.mul hlam.continuous.continuousOn).mul hu_cont)))
    have hiv : IntervalIntegrable
        (fun t ↦ sigSq * correlatedVarianceIntegral D kBar τ t) volume 0 T :=
      (continuous_const.mul (continuous_correlatedVarianceIntegral D kBar τ)).intervalIntegrable 0 T
    have hcongr : Set.EqOn
        (fun t ↦ kBar * deriv lam t * (lam t - u t) + sigSq * (lam t ^ 2 + w t - 2 * lam t * u t))
        (fun t ↦ (kBar * deriv lam t * (lam t - u t) +
          sigSq * (lam t ^ 2 + u t ^ 2 - 2 * lam t * u t)) +
          sigSq * correlatedVarianceIntegral D kBar τ t) (Set.uIcc 0 T) := by
      rw [huIcc]; intro t ht; dsimp only
      rw [show w t = u t ^ 2 + correlatedVarianceIntegral D kBar τ t by linarith [hvar t ht]]; ring
    rw [fastTransportTotalWork_def, fastTransportInteriorWork_def,
      intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hi0 hiv,
      intervalIntegral.integral_const_mul, fastTransportTotalWork_def,
      fastTransportInteriorWork_def]; ring
  rw [correlatedTransportWorkConstSpeed_eq_zero_noise_add, hwork_split]
  linarith [transportWorkConstSpeed_le_fastTransportTotalWork (D := 0) (lamT := lamT)
    hk hsig hT hlam hw0_ode hu0 (by simp [hu0])]

/-- Speed-optimized unconstrained transport work under exponentially correlated probe noise:
`correlatedTransportWorkConstSpeed` evaluated at `optimalTransportSpeed kBar sigSq lamT T`. -/
noncomputable def optimizedCorrelatedTransportWork (kBar sigSq D τ lamT T : ℝ) : ℝ :=
  correlatedTransportWorkConstSpeed kBar sigSq D τ lamT T (optimalTransportSpeed kBar sigSq lamT T)

/-- Definitional expansion of `optimizedCorrelatedTransportWork`. -/
lemma optimizedCorrelatedTransportWork_def (kBar sigSq D τ lamT T : ℝ) :
    optimizedCorrelatedTransportWork kBar sigSq D τ lamT T =
      correlatedTransportWorkConstSpeed kBar sigSq D τ lamT T
        (optimalTransportSpeed kBar sigSq lamT T) := by rfl

/-- Decomposition of `optimizedCorrelatedTransportWork` into zero-diffusivity
`optimizedTransportWork` plus the integrated correlated variance term. -/
theorem optimizedCorrelatedTransportWork_eq_zero_noise_add (kBar sigSq D τ lamT T : ℝ) :
    optimizedCorrelatedTransportWork kBar sigSq D τ lamT T =
      optimizedTransportWork kBar sigSq 0 lamT T +
        sigSq * ∫ t in (0 : ℝ)..T, correlatedVarianceIntegral D kBar τ t := by
  rw [optimizedCorrelatedTransportWork_def, correlatedTransportWorkConstSpeed_eq_zero_noise_add,
    optimizedTransportWork_def]

/-- At `T = 0`, `optimizedCorrelatedTransportWork` equals the quench cost `k̄ λ_T² / 2`. -/
@[simp]
theorem optimizedCorrelatedTransportWork_zero (kBar sigSq D τ lamT : ℝ) :
    optimizedCorrelatedTransportWork kBar sigSq D τ lamT 0 = kBar * lamT ^ 2 / 2 := by
  rw [optimizedCorrelatedTransportWork_eq_zero_noise_add]; simp

/-- For `0 < kBar`, `0 ≤ sigSq`, and `0 < T`, `optimalTransportSpeed` is the strict unique global
minimizer of `c ↦ correlatedTransportWorkConstSpeed kBar sigSq D τ lamT T c` over all `c : ℝ`. -/
theorem isMinOn_correlatedTransportWorkConstSpeed {kBar sigSq D τ lamT T : ℝ}
    (hk : 0 < kBar) (hsig : 0 ≤ sigSq) (hT : 0 < T) :
    IsMinOn (correlatedTransportWorkConstSpeed kBar sigSq D τ lamT T) Set.univ
        (optimalTransportSpeed kBar sigSq lamT T) ∧
      ∀ c : ℝ, c ≠ optimalTransportSpeed kBar sigSq lamT T →
        optimizedCorrelatedTransportWork kBar sigSq D τ lamT T <
          correlatedTransportWorkConstSpeed kBar sigSq D τ lamT T c := by
  obtain ⟨hmin, hstrict⟩ := isMinOn_transportWorkConstSpeed (D := 0) (lamT := lamT) hk hsig hT
  refine ⟨isMinOn_iff.mpr fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rw [correlatedTransportWorkConstSpeed_eq_zero_noise_add,
      correlatedTransportWorkConstSpeed_eq_zero_noise_add]; linarith [isMinOn_iff.mp hmin c hc]
  · rw [optimizedCorrelatedTransportWork_eq_zero_noise_add,
      correlatedTransportWorkConstSpeed_eq_zero_noise_add]; linarith [hstrict c hc]

/-- Initial slope of `optimizedCorrelatedTransportWork` at `T = 0`: for `0 < kBar` and `0 ≤ sigSq`,
the noisy-controller linear term vanishes identically because `correlatedVarianceIntegral` is `0` at
`t = 0`, leaving `-k̄⁴ λ_T² / (4 (k̄² + σ_k²))`, which is strictly negative whenever `lamT ≠ 0`. -/
theorem hasDerivAt_optimizedCorrelatedTransportWork_zero {kBar sigSq D τ lamT : ℝ}
    (hk : 0 < kBar) (hsig : 0 ≤ sigSq) :
    HasDerivAt (optimizedCorrelatedTransportWork kBar sigSq D τ lamT)
        (-kBar ^ 4 * lamT ^ 2 / (4 * (kBar ^ 2 + sigSq))) 0 ∧
      (lamT ≠ 0 → -kBar ^ 4 * lamT ^ 2 / (4 * (kBar ^ 2 + sigSq)) < 0) := by
  set r := (kBar ^ 2 + sigSq) / kBar ^ 3
  have hr_pos : 0 < r := by positivity
  have hks_pos : 0 < kBar ^ 2 + sigSq := by positivity
  let fRat : ℝ → ℝ := fun T ↦
    (kBar ^ 2 + sigSq) * kBar * lamT ^ 2 / (2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T)
  have hev : fRat =ᶠ[𝓝 0] optimizedTransportWork kBar sigSq 0 lamT := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos] with T hT
    have hlt := mul_lt_mul_of_pos_left hT.1 (pow_pos hk 3)
    rw [show kBar ^ 3 * (-r) = -(kBar ^ 2 + sigSq) by simp only [r]; have := hk.ne'; field_simp]
      at hlt
    simpa [fRat] using
      (optimizedTransportWork_eq_rat_of_ne (D := 0) (lamT := lamT) hk (by linarith)).symm
  have hfRat : HasDerivAt fRat (-kBar ^ 4 * lamT ^ 2 / (4 * (kBar ^ 2 + sigSq))) 0 := by
    have hd_den : HasDerivAt (fun T ↦ 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T) (kBar ^ 3) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (kBar ^ 3)).const_add (2 * (kBar ^ 2 + sigSq))
    convert (hasDerivAt_const (0 : ℝ) ((kBar ^ 2 + sigSq) * kBar * lamT ^ 2)).div
      hd_den (by positivity) using 1
    have := hks_pos.ne'; field_simp; ring
  have hv_cont := continuous_correlatedVarianceIntegral D kBar τ
  have hd_int : HasDerivAt
      (fun T ↦ sigSq * ∫ t in (0 : ℝ)..T, correlatedVarianceIntegral D kBar τ t) 0 0 := by
    convert (intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 0)
      (hv_cont.stronglyMeasurableAtFilter volume (𝓝 0)) hv_cont.continuousAt).const_mul sigSq
      using 1; simp
  have hd_tot : HasDerivAt (optimizedCorrelatedTransportWork kBar sigSq D τ lamT)
      (-kBar ^ 4 * lamT ^ 2 / (4 * (kBar ^ 2 + sigSq))) 0 := by
    rw [funext (optimizedCorrelatedTransportWork_eq_zero_noise_add kBar sigSq D τ lamT)]
    simpa [Pi.add_def] using (hfRat.congr_of_eventuallyEq hev.symm).add hd_int
  refine ⟨hd_tot, fun hlamT ↦ div_neg_of_neg_of_pos ?_ (by positivity)⟩
  linarith [mul_pos (pow_pos hk 4) (sq_pos_of_ne_zero hlamT)]

/-- Suppression of the zero-time transition: for ALL `0 ≤ sigSq` (including arbitrarily large
controller variance) whenever `0 < kBar` and `lamT ≠ 0`, `T = 0` is strictly suboptimal and fails
to be even a local minimizer of `optimizedCorrelatedTransportWork` on `[0, ∞)`. -/
theorem zero_not_isLocalMinOn_optimizedCorrelatedTransportWork
    {kBar sigSq D τ lamT : ℝ} (hk : 0 < kBar) (hsig : 0 ≤ sigSq) (hlamT : lamT ≠ 0) :
    (∃ T > 0,
      optimizedCorrelatedTransportWork kBar sigSq D τ lamT T <
        optimizedCorrelatedTransportWork kBar sigSq D τ lamT 0) ∧
      ¬ IsLocalMinOn (optimizedCorrelatedTransportWork kBar sigSq D τ lamT) (Set.Ici 0) 0 ∧
      ¬ IsMinOn (optimizedCorrelatedTransportWork kBar sigSq D τ lamT) (Set.Ici 0) 0 := by
  let f := optimizedCorrelatedTransportWork kBar sigSq D τ lamT
  obtain ⟨hd, hneg⟩ := hasDerivAt_optimizedCorrelatedTransportWork_zero (D := D) (τ := τ) hk hsig
  set s := -kBar ^ 4 * lamT ^ 2 / (4 * (kBar ^ 2 + sigSq))
  have hs_neg : s < 0 := hneg hlamT
  have hev : ∀ᶠ T in 𝓝[>] (0 : ℝ), T⁻¹ * (f T - f 0) < s / 2 := by
    simpa [f, zero_add, smul_eq_mul] using
      hd.tendsto_slope_zero_right.eventually (gt_mem_nhds (show s < s / 2 by linarith))
  have hex : ∃ T > 0, f T < f 0 := by
    rcases (hev.and self_mem_nhdsWithin).exists with ⟨T, hslope, hT_pos : 0 < T⟩
    have hm := mul_lt_mul_of_pos_left hslope hT_pos
    rw [mul_inv_cancel_left₀ hT_pos.ne'] at hm
    exact ⟨T, hT_pos, by linarith [mul_neg_of_pos_of_neg hT_pos (show s / 2 < 0 by linarith)]⟩
  have hnot_loc : ¬ IsLocalMinOn f (Set.Ici 0) 0 := fun hloc ↦ by
    have hge : ∀ᶠ T in 𝓝[>] (0 : ℝ), f 0 ≤ f T := nhdsWithin_mono 0 Set.Ioi_subset_Ici_self hloc
    rcases (hev.and (hge.and self_mem_nhdsWithin)).exists with ⟨T, hlt, hle, hT_pos : 0 < T⟩
    linarith [mul_nonneg (inv_nonneg.mpr hT_pos.le) (sub_nonneg.mpr hle)]
  exact ⟨hex, hnot_loc, fun hmin ↦ hnot_loc hmin.isLocalMinOn⟩

/-- Long-time convergence of `correlatedVarianceIntegral D kBar τ t` to the stationary active-bath
variance `D / (k̄ (1 + k̄ τ))` as `t → +∞` when `0 < kBar` and `0 < τ`. -/
theorem tendsto_correlatedVarianceIntegral_atTop {D kBar τ : ℝ} (hk : 0 < kBar) (hτ : 0 < τ) :
    Tendsto (correlatedVarianceIntegral D kBar τ) atTop (𝓝 (D / (kBar * (1 + kBar * τ)))) := by
  have hk_ne : kBar ≠ 0 := hk.ne'
  have hden_pos : 0 < 1 + kBar * τ := by positivity
  set C := 2 * D / (1 + kBar * τ); set α := kBar + τ⁻¹; set β := 2 * kBar - α
  have hsplit : ∀ t : ℝ, correlatedVarianceIntegral D kBar τ t =
      (D / (kBar * (1 + kBar * τ))) * (1 - Real.exp (-2 * kBar * t)) -
        C * Real.exp (-2 * kBar * t) * ∫ t' in (0 : ℝ)..t, Real.exp (β * t') := fun t ↦ by
    have hi1 := (by fun_prop : Continuous fun t' ↦ C * Real.exp (-2 * kBar * (t - t')))
      |>.intervalIntegrable (μ := volume) 0 t
    have hi2 := (by fun_prop : Continuous fun t' ↦ C * Real.exp (-2 * kBar * t) * Real.exp (β * t'))
      |>.intervalIntegrable (μ := volume) 0 t
    have hcongr : (fun t' ↦ correlatedNoiseSource D kBar τ t' * Real.exp (-2 * kBar * (t - t'))) =
        fun t' ↦ C * Real.exp (-2 * kBar * (t - t')) -
          C * Real.exp (-2 * kBar * t) * Real.exp (β * t') := by
      ext t'; simp only [correlatedNoiseSource_apply, C, α, β]
      have hexp : Real.exp (-(kBar + τ⁻¹) * t') * Real.exp (-2 * kBar * (t - t')) =
          Real.exp (-2 * kBar * t) * Real.exp ((2 * kBar - (kBar + τ⁻¹)) * t') := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      linear_combination (2 * D / (1 + kBar * τ)) * hexp.symm
    have hftc1 : (∫ t' in (0 : ℝ)..t, C * Real.exp (-2 * kBar * (t - t'))) =
        (D / (kBar * (1 + kBar * τ))) * (1 - Real.exp (-2 * kBar * t)) := by
      have heq1 : (fun t' ↦ C * Real.exp (-2 * kBar * (t - t'))) =
          fun t' ↦ (C * Real.exp (-2 * kBar * t)) * Real.exp (2 * kBar * t') := by
        ext t'; rw [show -2 * kBar * (t - t') = -2 * kBar * t + 2 * kBar * t' by ring,
          Real.exp_add]; ring
      rw [heq1, intervalIntegral.integral_const_mul,
        integral_exp_mul_eq (mul_ne_zero two_ne_zero hk_ne) t]
      have hmul : Real.exp (-2 * kBar * t) * (Real.exp (2 * kBar * t) - 1) =
          1 - Real.exp (-2 * kBar * t) := by
        rw [mul_sub, ← Real.exp_add, show -2 * kBar * t + 2 * kBar * t = 0 by ring,
          Real.exp_zero, mul_one]
      rw [show C * Real.exp (-2 * kBar * t) * ((Real.exp (2 * kBar * t) - 1) / (2 * kBar)) =
        (C / (2 * kBar)) * (Real.exp (-2 * kBar * t) * (Real.exp (2 * kBar * t) - 1)) by ring, hmul]
      congr 1; simp only [C]; have := hden_pos.ne'; field_simp
    rw [correlatedVarianceIntegral_def, hcongr, intervalIntegral.integral_sub hi1 hi2,
      hftc1, intervalIntegral.integral_const_mul]
  have hexp2k : Tendsto (fun t : ℝ ↦ Real.exp (-2 * kBar * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
  have ht1 : Tendsto (fun t : ℝ ↦ (D / (kBar * (1 + kBar * τ))) *
      (1 - Real.exp (-2 * kBar * t))) atTop (𝓝 (D / (kBar * (1 + kBar * τ)))) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp2k).const_mul
      (D / (kBar * (1 + kBar * τ)))
  have ht2 : Tendsto (fun t : ℝ ↦ C * Real.exp (-2 * kBar * t) *
      ∫ t' in (0 : ℝ)..t, Real.exp (β * t')) atTop (𝓝 0) := by
    by_cases hβ : β = 0
    · simp only [hβ, zero_mul, Real.exp_zero, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_one]
      have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * kBar) tendsto_id)
      have heq : (fun t : ℝ ↦ C * Real.exp (-2 * kBar * t) * t) =
          fun t ↦ (C / (2 * kBar)) * ((2 * kBar * t) ^ 1 * Real.exp (-(2 * kBar * t))) := by
        ext t; rw [show -(2 * kBar * t) = -2 * kBar * t by ring]; field_simp [hk_ne]
      rw [heq]; simpa using hcomp.const_mul (C / (2 * kBar))
    · have heq : (fun t : ℝ ↦ C * Real.exp (-2 * kBar * t) *
          ∫ t' in (0 : ℝ)..t, Real.exp (β * t')) =
          fun t ↦ (C / β) * (Real.exp (-α * t) - Real.exp (-2 * kBar * t)) := by
        ext t; rw [integral_exp_mul_eq hβ t]
        have hm : Real.exp (-2 * kBar * t) * (Real.exp (β * t) - 1) =
            Real.exp (-α * t) - Real.exp (-2 * kBar * t) := by
          rw [mul_sub, ← Real.exp_add, mul_one]; congr 2; simp only [β]; ring
        rw [show C * Real.exp (-2 * kBar * t) * ((Real.exp (β * t) - 1) / β) =
          (C / β) * (Real.exp (-2 * kBar * t) * (Real.exp (β * t) - 1)) by ring, hm]
      have hα_pos : 0 < α := by simp only [α]; positivity
      have he1 : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      rw [heq]; simpa using (he1.sub hexp2k).const_mul (C / β)
  rw [funext hsplit]; simpa using ht1.sub ht2

/-- Persistence of finite-time optimality without zero-time collapse: for `0 < kBar`, `0 < sigSq`,
`0 < D`, `0 < τ`, and `lamT ≠ 0`, `optimizedCorrelatedTransportWork` attains its global minimum over
`[0, ∞)` at a finite, strictly positive protocol duration `0 < T*`. -/
theorem exists_pos_isMinOn_optimizedCorrelatedTransportWork
    {kBar sigSq D τ lamT : ℝ}
    (hk : 0 < kBar) (hsig : 0 < sigSq) (hD : 0 < D) (hτ : 0 < τ) (hlamT : lamT ≠ 0) :
    ∃ Tstar : ℝ, 0 < Tstar ∧
      IsMinOn (optimizedCorrelatedTransportWork kBar sigSq D τ lamT) (Set.Ici 0) Tstar := by
  let f := optimizedCorrelatedTransportWork kBar sigSq D τ lamT
  obtain ⟨⟨T₁, hT₁_pos, hT₁_lt⟩, _, _⟩ :=
    zero_not_isLocalMinOn_optimizedCorrelatedTransportWork (D := D) (τ := τ) hk hsig.le hlamT
  set veq := D / (kBar * (1 + kBar * τ))
  have hveq_pos : 0 < veq := by simp only [veq]; positivity
  have hv_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ correlatedVarianceIntegral D kBar τ t := fun t ht ↦ by
    rw [correlatedVarianceIntegral_def]
    refine intervalIntegral.integral_nonneg ht fun t' ht' ↦ mul_nonneg ?_ (Real.exp_nonneg _)
    rw [correlatedNoiseSource_apply]
    have hpref : 0 ≤ 2 * D / (1 + kBar * τ) := by positivity
    have hle : -(kBar + τ⁻¹) * t' ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [inv_pos.mpr hτ]) ht'.1
    have hexp_le : Real.exp (-(kBar + τ⁻¹) * t') ≤ 1 := Real.exp_le_one_iff.mpr hle
    exact mul_nonneg hpref (by linarith)
  have hv_cont := continuous_correlatedVarianceIntegral D kBar τ
  obtain ⟨t₀_raw, ht₀_raw⟩ := Filter.eventually_atTop.mp
    ((tendsto_correlatedVarianceIntegral_atTop (D := D) hk hτ).eventually
      (lt_mem_nhds (half_lt_self hveq_pos)))
  set t₀ := max t₀_raw 0
  have ht₀_nn : 0 ≤ t₀ := le_max_right _ _
  have hf_atTop : Tendsto f atTop atTop := by
    have hev : (fun T : ℝ ↦ sigSq * (veq / 2) * (T - t₀)) ≤ᶠ[atTop] f := by
      filter_upwards [Filter.eventually_ge_atTop t₀] with T hT
      have hT_nn : 0 ≤ T := ht₀_nn.trans hT
      rw [show f T = _ from optimizedCorrelatedTransportWork_eq_zero_noise_add
        kBar sigSq D τ lamT T]
      have h0_nn : 0 ≤ optimizedTransportWork kBar sigSq 0 lamT T := by
        rw [optimizedTransportWork_eq_rat (D := 0) (lamT := lamT) hk hsig.le hT_nn]
        simp only [mul_zero, zero_div, zero_mul, add_zero]; positivity
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hv_cont.intervalIntegrable (μ := volume) 0 t₀)
        (hv_cont.intervalIntegrable (μ := volume) t₀ T)).symm
      have hint1_nn : 0 ≤ ∫ t in (0 : ℝ)..t₀, correlatedVarianceIntegral D kBar τ t :=
        intervalIntegral.integral_nonneg ht₀_nn fun t ht ↦ hv_nn t ht.1
      have hint2_ge : (T - t₀) * (veq / 2) ≤
          ∫ t in t₀..T, correlatedVarianceIntegral D kBar τ t := by
        rw [show (T - t₀) * (veq / 2) = ∫ _ in t₀..T, veq / 2 by
          rw [intervalIntegral.integral_const, smul_eq_mul]]
        exact intervalIntegral.integral_mono_on hT intervalIntegrable_const
          (hv_cont.intervalIntegrable t₀ T) fun t ht ↦ (ht₀_raw t ((le_max_left _ _).trans ht.1)).le
      rw [hsplit]
      nlinarith [mul_le_mul_of_nonneg_left hint2_ge hsig.le, mul_nonneg hsig.le hint1_nn]
    exact tendsto_atTop_mono' atTop hev
      (Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id))
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hf_atTop.eventually_gt_atTop (f 0))
  set M := max M₀ T₁
  have hM_pos : 0 < M := lt_of_lt_of_le hT₁_pos (le_max_right _ _)
  have hf_cont : ContinuousOn f (Set.Ici 0) := by
    have h1 : ContinuousOn (optimizedTransportWork kBar sigSq 0 lamT) (Set.Ici 0) :=
      ContinuousOn.congr (f := fun T ↦
          (kBar ^ 2 + sigSq) * kBar * lamT ^ 2 / (2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T))
        (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          fun T (hT : 0 ≤ T) ↦ (by positivity : 0 < 2 * (kBar ^ 2 + sigSq) + kBar ^ 3 * T).ne')
        fun T (hT : 0 ≤ T) ↦ by
          simpa using optimizedTransportWork_eq_rat (D := 0) (lamT := lamT) hk hsig.le hT
    have h2 : Continuous (fun T ↦ sigSq * ∫ t in (0 : ℝ)..T,
        correlatedVarianceIntegral D kBar τ t) :=
      continuous_const.mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hv_cont.intervalIntegrable a b) 0)
    rw [show f = _ from funext
      (optimizedCorrelatedTransportWork_eq_zero_noise_add kBar sigSq D τ lamT)]
    exact h1.add h2.continuousOn
  obtain ⟨Tstar, hTstar_mem, hTstar_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hM_pos.le) (hf_cont.mono Set.Icc_subset_Ici_self)
  have hlt0 : f Tstar < f 0 :=
    (isMinOn_iff.mp hTstar_min T₁ ⟨hT₁_pos.le, le_max_right M₀ T₁⟩).trans_lt hT₁_lt
  refine ⟨Tstar, lt_of_le_of_ne hTstar_mem.1 fun heq ↦ hlt0.ne (by rw [← heq]),
    isMinOn_iff.mpr fun T (hT : 0 ≤ T) ↦ ?_⟩
  rcases le_or_gt T M with hle | hgt
  · exact isMinOn_iff.mp hTstar_min T ⟨hT, hle⟩
  · exact hlt0.le.trans (hM₀ T ((le_max_left M₀ T₁).trans hgt.le)).le

/-- Explicit noncommutativity of the short-time (`T → 0⁺`) and fast-noise (`τ → 0⁺`) limits:
1. Sending `T → 0⁺` first and then `τ → 0⁺` on the time-averaged correlated noise source
   `T⁻¹ ∫_0^T correlatedNoiseSource D kBar τ t dt` yields `0`, whereas sending `τ → 0⁺` first and
   then `T → 0⁺` yields `2 D` (`≠ 0` whenever `D ≠ 0`);
2. Sending `τ → 0⁺` in the short-time slope `deriv (optimizedCorrelatedTransportWork ...) 0` gives
   `-k̄⁴ λ_T² / (4 (k̄² + σ_k²))`, which differs from the white-noise equilibrium slope
   `smallTTransportSlope kBar sigSq D lamT` by `σ_k² D / k̄`. -/
theorem correlatedNoiseSource_iterated_limits_noncommuting
    {D kBar sigSq lamT : ℝ} (hk : 0 < kBar) (hsig : 0 < sigSq) :
    (∀ τ : ℝ, 0 < τ →
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, correlatedNoiseSource D kBar τ t)
        (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0) ∧
    (∀ T : ℝ, 0 < T →
      Tendsto (fun τ : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, correlatedNoiseSource D kBar τ t)
        (𝓝[>] 0) (𝓝 (2 * D))) ∧
    Tendsto (fun _ : ℝ ↦ 2 * D) (𝓝[>] 0) (𝓝 (2 * D)) ∧
    (D ≠ 0 → (0 : ℝ) ≠ 2 * D) ∧
    Tendsto (fun τ : ℝ ↦ deriv (optimizedCorrelatedTransportWork kBar sigSq D τ lamT) 0)
      (𝓝[>] 0) (𝓝 (-kBar ^ 4 * lamT ^ 2 / (4 * (kBar ^ 2 + sigSq)))) ∧
    smallTTransportSlope kBar sigSq D lamT -
        (-kBar ^ 4 * lamT ^ 2 / (4 * (kBar ^ 2 + sigSq))) =
      sigSq * D / kBar := by
  refine ⟨fun τ _ ↦ ?_, tendsto_const_nhds, fun T hT ↦ ?_, tendsto_const_nhds,
    fun hD h0 ↦ hD (by linarith), ?_, ?_⟩
  · have hcont : Continuous (correlatedNoiseSource D kBar τ) := by
      rw [show correlatedNoiseSource D kBar τ =
        fun t ↦ (2 * D / (1 + kBar * τ)) * (1 - Real.exp (-(kBar + τ⁻¹) * t)) by rfl]
      fun_prop
    have hd := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 0)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 0)) hcont.continuousAt
    rw [correlatedNoiseSource_zero] at hd; simpa using hd.tendsto_slope_zero_right
  · have hT_ne : T ≠ 0 := hT.ne'
    have hev : (fun τ : ℝ ↦ (2 * D / (1 + kBar * τ)) *
          (1 - (1 - Real.exp (-(kBar + τ⁻¹) * T)) / (T * (kBar + τ⁻¹)))) =ᶠ[𝓝[>] 0]
        fun τ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, correlatedNoiseSource D kBar τ t := by
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      set α := kBar + τ⁻¹
      have hα_pos : 0 < α := by simp only [α]; positivity
      have hcongr : (fun t ↦ correlatedNoiseSource D kBar τ t) =
          fun t ↦ (2 * D / (1 + kBar * τ)) -
            (2 * D / (1 + kBar * τ)) * Real.exp (-α * t) := by
        ext t; simp only [correlatedNoiseSource_apply, α]; ring
      rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous _).intervalIntegrable 0 T),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_exp_mul_eq (neg_ne_zero.mpr hα_pos.ne') T]
      simp only [sub_zero, smul_eq_mul, α]
      have hden_ne : 1 + kBar * τ ≠ 0 := by positivity
      have hα_ne : kBar + τ⁻¹ ≠ 0 := hα_pos.ne'
      field_simp [hT_ne, hα_ne, hden_ne]; ring
    have hα_atTop : Tendsto (fun τ : ℝ ↦ kBar + τ⁻¹) (𝓝[>] 0) atTop :=
      tendsto_const_nhds.add_atTop tendsto_inv_nhdsGT_zero
    have hexp0 : Tendsto (fun τ : ℝ ↦ Real.exp (-(kBar + τ⁻¹) * T)) (𝓝[>] 0) (𝓝 0) := by
      rw [show (fun τ : ℝ ↦ Real.exp (-(kBar + τ⁻¹) * T)) =
          fun τ ↦ Real.exp ((-T) * (kBar + τ⁻¹)) by ext τ; congr 1; ring]
      exact Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hT) hα_atTop)
    have hrem0 : Tendsto
        (fun τ : ℝ ↦ (1 - Real.exp (-(kBar + τ⁻¹) * T)) / (T * (kBar + τ⁻¹)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).div_atTop
        (Filter.Tendsto.const_mul_atTop hT hα_atTop)
    have hpref : Tendsto (fun τ : ℝ ↦ 2 * D / (1 + kBar * τ)) (𝓝[>] 0) (𝓝 (2 * D)) := by
      have hcont : ContinuousAt (fun τ : ℝ ↦ 2 * D / (1 + kBar * τ)) 0 :=
        continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (by norm_num)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact (by simpa using hpref.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hrem0) :
      Tendsto _ _ (𝓝 (2 * D))).congr' hev
  · rw [show (fun τ : ℝ ↦ deriv (optimizedCorrelatedTransportWork kBar sigSq D τ lamT) 0) =
        fun _ ↦ -kBar ^ 4 * lamT ^ 2 / (4 * (kBar ^ 2 + sigSq)) from funext fun τ ↦
      (hasDerivAt_optimizedCorrelatedTransportWork_zero (D := D) (τ := τ) hk hsig.le).1.deriv]
    exact tendsto_const_nhds
  · rw [smallTTransportSlope_def]
    have := hk.ne'; have := hsig.ne'; have : kBar ^ 2 + sigSq ≠ 0 := by positivity
    field_simp; ring

end Papers.arxiv_2605_06424
