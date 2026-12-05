module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10507.Systems
public import Papers.arxiv_2605_10507.EquilibriumSampling
public import Papers.arxiv_2605_10507.SamplingError
public import Papers.arxiv_2605_10507.LinearResponse
public import Papers.arxiv_2605_10507.NEMD
public import Papers.arxiv_2605_10507.FluctuationFormulas
public import Papers.arxiv_2605_10507.TransientMethods
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.HypoellipticDiffusion.BoundaryLangevin

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Concrete Domain Instantiations and Verified Source-Errata Witnesses

This module provides non-degenerate intended-domain instantiations of the main structures and
joint hypotheses across Sections 2–6 of `arXiv:2605.10507`, together with compiling mathematical
counterexamples and sharp repairs for the source discrepancies documented in
`README.md#formalization-notes` (alongside existing witnesses
`ouMomentumGenerator_literal_eq_eight_counterexample` in `EquilibriumSampling.lean`,
`nemdItoPoisson_strayFactor_counterexample` in `NEMD/ErrorAndSynthetic.lean`, and
`rotorBulkGreenKubo_discrepancy_at_pointThree` / `rotorExtraThermostat_literal_counterexample`
in `NEMD/RotorChain.lean`):

1. **1D Ornstein–Uhlenbeck / harmonic potential (`V(q) = q^2 / 2`)**:
   * Exact identification of `canonicalPositionMeasure 1 V volume` with the standard 1D Gaussian
     `gaussianRefMeasure (Fin 1) 1` and shifted-Gaussian nonequilibrium steady state
     $\pi_\eta = \mathcal{N}(\eta, 1)$ verifying `linearResponse` ($\alpha = 1$).
   * **Erratum witness (L407)**: exact closed-form finite-horizon variance
     for the stationary 1D OU process with covariance $C(s, t) = e^{-|t - s|}$ and observable
     $\varphi(x) = x$,
     $$\mathrm{Var}(\widehat{\varphi}_T) = \frac{2}{T} - \frac{2(1 - e^{-T})}{T^2}
       < \frac{2}{T} = \frac{v_\varphi}{T}$$
     for every finite $T > 0$, falsifying the literal finite-$T$ equality at L407 while confirming
     the sharp scaling limit $\lim_{T \to \infty} T\,\mathrm{Var}(\widehat{\varphi}_T) = v_\varphi$.
   * **Erratum witness (L789 & L794–796)**: explicit 1D OU witness with $V(q) = q^2/2$,
     $\mathcal{L}_0 = -q\,\partial_q + \partial_q^2$, $\widetilde{\mathcal{L}} = \partial_q$,
     $\pi = \mathcal{N}(0, 1)$, and $\pi_\eta = \mathcal{N}(\eta, 1)$ showing that for $R(q) = q$
     and $\eta \neq 0$, the literal unsigned equations at L789 and L794 fail ($\eta \neq -\eta$),
     and at $k = 2$ on $R(q) = q^2 - 1$, L796 fails both in sign and in its remainder exponent
     ($k + 1 = 3$ vs. $k = 2$), whereas `weakExpansion_one_step` and `weakExpansion_iterated` hold
     with exact equality.
2. **Boundary-driven 3-site harmonic chain (`harmonicChainLangevin`)**:
   * Instantiation of `harmonicChainLangevin` at $N = 3$ (`TMinus = 1`, `TPlus = 2`, $\gamma_B = 1$)
     as a `ProbabilityTheory.BoundaryLangevinDiffusion`, verifying the bulk energy continuity
     equation `harmonicChainLangevin_unscaledGeneratorAt_siteEnergy_eq` and boundary conjugate
     flux zero-mean property `integral_chainThermalConj_eq_zero`.
   * **Erratum witness (L948)**: on the 3-site harmonic chain with $\eta = \Delta T / 2$ (L908)
     and $\kappa_n = \lim_{\Delta T \to 0} \mathbb{E}_{\mu_{T_L, T_R}}[J_n] / \Delta T$ (L942),
     any nonzero Green–Kubo integral $I = \int_0^\infty \mathbb{E}_\mu[J_n(t) S(0)]\,\mathrm{d}t$
     yields $\kappa_n = \frac{1}{2} I \neq I$ via `thermalConductivity_eq_half_linearResponse`.
3. **Underdamped Langevin momentum pushforward & 2-particle 3D STF force**:
   * Concrete instantiation of `underdampedPushforward` on the 1D harmonic oscillator verifying
     `map_underdampedPushforward_canonicalPhaseMeasure` and
     `underdampedPushforward_density_expansion_L2`,
     plus 2-particle 3D sinusoidal transverse force divergence-freeness (`stfForceField_div_free`).

## Main declarations

* `Papers.«arxiv-2605.10507».harmonic1D`,
  `Papers.«arxiv-2605.10507».canonicalPositionMeasure_harmonic1D_eq_gaussianRef`,
  `Papers.«arxiv-2605.10507».ou1D_shifted_linearResponse_eq_one`,
  `Papers.«arxiv-2605.10507».ou1D_L407_finite_horizon_var_counterexample`,
  `Papers.«arxiv-2605.10507».ou1D_L789_L794_sign_counterexample`,
  `Papers.«arxiv-2605.10507».ou1D_L796_remainder_counterexample`,
  `Papers.«arxiv-2605.10507».harmonicChain3_instantiation`,
  `Papers.«arxiv-2605.10507».atomChain_L948_half_factor_counterexample`,
  `Papers.«arxiv-2605.10507».harmonic1D_underdampedPushforward_instantiation`,
  `Papers.«arxiv-2605.10507».stfTwoParticle_div_free_witness`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ContDiff NNReal ENNReal Topology Matrix InnerProductSpace

namespace Papers.arxiv_2605_10507

/-! ### 1. 1D Harmonic Oscillator / Ornstein–Uhlenbeck Instantiation -/

section OrnsteinUhlenbeckWitnesses

/-- One-dimensional unit harmonic potential $V(q) = \frac{1}{2} q_0^2$ on `Fin 1 → ℝ`. -/
@[expose] noncomputable def harmonic1D (q : Fin 1 → ℝ) : ℝ :=
  (q 0) ^ 2 / 2

lemma harmonic1D_def : harmonic1D = fun q : Fin 1 → ℝ ↦ (q 0) ^ 2 / 2 := rfl

@[simp, grind =]
lemma harmonic1D_apply (q : Fin 1 → ℝ) : harmonic1D q = (q 0) ^ 2 / 2 := rfl

lemma contDiff_harmonic1D : ContDiff ℝ ∞ harmonic1D := by
  rw [harmonic1D_def]
  exact ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).pow 2).div_const 2

lemma coordPartial_harmonic1D (q : Fin 1 → ℝ) : coordPartial 0 harmonic1D q = q 0 := by
  rw [coordPartial_eq_deriv_update]
  have hfn : (fun t : ℝ ↦ harmonic1D (Function.update q 0 t)) = fun t ↦ t ^ 2 / 2 := by
    ext t; simp [harmonic1D_apply]
  rw [hfn]
  have hd := (((hasDerivAt_pow 2 (q 0)).div_const 2).congr_deriv (by ring)).deriv
  simpa only [mul_one] using hd

/-- Shifted 1D Gaussian measure $\mathcal{N}(\eta, 1)$ on `Fin 1 → ℝ`. -/
@[expose] noncomputable def shiftedGaussian1D (η : ℝ) : Measure (Fin 1 → ℝ) :=
  Measure.pi fun _ : Fin 1 ↦ gaussianReal η 1

instance instIsProbabilityMeasureShiftedGaussian1D (η : ℝ) :
    IsProbabilityMeasure (shiftedGaussian1D η) := by
  rw [shiftedGaussian1D]; infer_instance

lemma hasLaw_eval0_shiftedGaussian1D (η : ℝ) :
    HasLaw (fun q : Fin 1 → ℝ ↦ q 0) (gaussianReal η 1) (shiftedGaussian1D η) where
  aemeasurable := (continuous_apply 0).measurable.aemeasurable
  map_eq := (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal η 1) 0).map_eq

lemma shiftedGaussian1D_zero_eq_gaussianRef :
    shiftedGaussian1D 0 = gaussianRefMeasure (Fin 1) 1 := by
  rw [shiftedGaussian1D, gaussianRefMeasure_def]

lemma canonicalPositionMeasure_harmonic1D_eq_gaussianRef :
    canonicalPositionMeasure 1 harmonic1D volume = gaussianRefMeasure (Fin 1) 1 := by
  have h2 := gaussianRefMeasure_eq_withDensity (ι := Fin 1) (T := (1 : ℝ≥0)) one_ne_zero
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hdens : gaussianRefMeasure (Fin 1) 1 =
      (volume : Measure (Fin 1 → ℝ)).withDensity fun q ↦
        ENNReal.ofReal (c * canonicalPositionDensity 1 harmonic1D q) := by
    rw [h2]
    congr 1 with q
    simp only [c, gaussianRefDensity_apply, Fin.prod_univ_one, gaussianPDFReal, NNReal.coe_one,
      sub_zero, mul_one, canonicalPositionDensity_apply, harmonic1D_apply]
    have hexp : -(q 0 ^ 2) / 2 = -1 * (q 0 ^ 2 / 2) := by ring
    rw [hexp]
  have hZ : positionPartitionFn 1 harmonic1D volume = c⁻¹ := by
    have hprob : (gaussianRefMeasure (Fin 1) 1) Set.univ = 1 := measure_univ
    rw [hdens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
    have hmeas : Measurable (fun q : Fin 1 → ℝ ↦ c * canonicalPositionDensity 1 harmonic1D q) :=
      measurable_const.mul (Real.continuous_exp.comp
        (continuous_const.mul contDiff_harmonic1D.continuous)).measurable
    have hnn : ∀ q : Fin 1 → ℝ, 0 ≤ c * canonicalPositionDensity 1 harmonic1D q :=
      fun q ↦ mul_nonneg hc_pos.le (canonicalPositionDensity_pos 1 harmonic1D q).le
    have hint_val : ∫ q, c * canonicalPositionDensity 1 harmonic1D q ∂volume = 1 := by
      have := integral_eq_lintegral_of_nonneg_ae (μ := (volume : Measure (Fin 1 → ℝ)))
        (.of_forall hnn) hmeas.aestronglyMeasurable
      rw [this, hprob, ENNReal.toReal_one]
    rw [integral_const_mul] at hint_val
    change ∫ q, canonicalPositionDensity 1 harmonic1D q ∂volume = c⁻¹
    exact eq_inv_of_mul_eq_one_right hint_val
  rw [canonicalPositionMeasure_def, hZ, inv_inv, hdens]

/-- Exact Radon–Nikodym density of `shiftedGaussian1D η` with respect to
`gaussianRefMeasure (Fin 1) 1`: $\exp(\eta q_0 - \eta^2 / 2)$. -/
lemma shiftedGaussian1D_eq_withDensity (η : ℝ) :
    shiftedGaussian1D η =
      (gaussianRefMeasure (Fin 1) 1).withDensity
        (fun q ↦ ENNReal.ofReal (Real.exp (η * q 0 - η ^ 2 / 2))) := by
  have hpi_aux (a : ℝ) : shiftedGaussian1D a =
      (volume : Measure (Fin 1 → ℝ)).withDensity (fun q ↦ gaussianPDF a 1 (q 0)) := by
    rw [shiftedGaussian1D]
    have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
    simp_rw [gaussianReal_of_var_ne_zero a hv]
    have hsf : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF a 1)) := by
      rw [← gaussianReal_of_var_ne_zero a hv]; infer_instance
    rw [@TauCeti.pi_withDensity (Fin 1) _ (fun _ ↦ ℝ) _
      (fun _ ↦ (volume : Measure ℝ)) _ (fun _ ↦ gaussianPDF a 1)
      (fun _ ↦ measurable_gaussianPDF a 1) (fun _ ↦ hsf)]
    change (volume : Measure (Fin 1 → ℝ)).withDensity _ = _
    congr 1 with q; simp
  have hpi := hpi_aux η
  have hpi0 : gaussianRefMeasure (Fin 1) 1 =
      (volume : Measure (Fin 1 → ℝ)).withDensity (fun q ↦ gaussianPDF 0 1 (q 0)) := by
    simpa [shiftedGaussian1D_zero_eq_gaussianRef] using hpi_aux 0
  have hm0 : Measurable (fun q : Fin 1 → ℝ ↦ gaussianPDF 0 1 (q 0)) :=
    (measurable_gaussianPDF 0 1).comp (continuous_apply 0).measurable
  have hm_rel : Measurable (fun q : Fin 1 → ℝ ↦ ENNReal.ofReal (Real.exp (η * q 0 - η ^ 2 / 2))) :=
    (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_apply 0)).sub continuous_const)).measurable.ennreal_ofReal
  rw [hpi, hpi0, ← withDensity_mul _ hm0 hm_rel]
  congr 1 with q
  change gaussianPDF η 1 (q 0) =
    gaussianPDF 0 1 (q 0) * ENNReal.ofReal (Real.exp (η * q 0 - η ^ 2 / 2))
  simp only [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 (q 0))]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Exact first and second moments of `q 0` under `shiftedGaussian1D η`. -/
lemma integral_eval0_shiftedGaussian1D (η : ℝ) :
    ∫ q : Fin 1 → ℝ, q 0 ∂(shiftedGaussian1D η) = η := by
  have h := (hasLaw_eval0_shiftedGaussian1D η).integral_comp
    (continuous_id.aestronglyMeasurable (μ := gaussianReal η 1))
  simpa using h

lemma integral_eval0_sq_shiftedGaussian1D (η : ℝ) :
    ∫ q : Fin 1 → ℝ, (q 0) ^ 2 ∂(shiftedGaussian1D η) = 1 + η ^ 2 := by
  have hlaw := hasLaw_eval0_shiftedGaussian1D η
  have h := hlaw.integral_comp
    ((continuous_pow 2).aestronglyMeasurable (μ := gaussianReal η 1))
  have hvar : variance (id : ℝ → ℝ) (gaussianReal η 1) = 1 := by simp
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal η 1) :=
    memLp_id_gaussianReal' 2 (by simp)
  rw [variance_eq_sub hmem] at hvar
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hvar
  have hsq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal η 1) = 1 + η ^ 2 := by linarith
  simpa using h.trans hsq

/-- Joint instantiation of `linearResponse` on the 1D overdamped OU family
$\pi_\eta = \mathcal{N}(\eta, 1)$ with observable $R(q) = q_0$: $\alpha = 1$. -/
theorem ou1D_shifted_linearResponse_eq_one :
    linearResponse shiftedGaussian1D (fun q : Fin 1 → ℝ ↦ q 0) = 1 := by
  refine linearResponse_eq_of_mean_zero_of_tendsto ?_ ?_
  · exact integral_eval0_shiftedGaussian1D 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with η (hη : η ≠ 0)
    rw [integral_eval0_shiftedGaussian1D η, div_self hη]

/-! ### 2. Erratum Witness for L407 (Finite-Horizon Variance vs. `v_φ / T`) -/

/-- Exact evaluation of the stationary 1D Ornstein–Uhlenbeck autocorrelation double integral
$\int_0^T \int_0^T e^{-|t - s|}\,\mathrm{d}s\,\mathrm{d}t = 2 T - 2(1 - e^{-T})$ for $T > 0$. -/
lemma ou1D_double_exp_abs_integral {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.exp (-|t - s|) =
      2 * T - 2 * (1 - Real.exp (-T)) := by
  have hinner (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      ∫ s in (0 : ℝ)..T, Real.exp (-|t - s|) = 2 - Real.exp (-t) - Real.exp (-(T - t)) := by
    have hsplit : (∫ s in (0 : ℝ)..T, Real.exp (-|t - s|)) =
        (∫ s in (0 : ℝ)..t, Real.exp (-|t - s|)) +
          ∫ s in t..T, Real.exp (-|t - s|) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((Real.continuous_exp.comp
          (continuous_const.sub continuous_id).abs.neg).intervalIntegrable _ _)
        ((Real.continuous_exp.comp
          (continuous_const.sub continuous_id).abs.neg).intervalIntegrable _ _)).symm
    have hL : ∫ s in (0 : ℝ)..t, Real.exp (-|t - s|) = 1 - Real.exp (-t) := by
      have hcongr : Set.EqOn (fun s ↦ Real.exp (-|t - s|)) (fun s ↦ Real.exp (s - t))
          (Set.uIcc 0 t) := fun s hs ↦ by
        rw [Set.uIcc_of_le ht.1] at hs
        have hts : |t - s| = t - s := abs_of_nonneg (sub_nonneg.mpr hs.2)
        dsimp only; rw [hts]; ring_nf
      rw [intervalIntegral.integral_congr hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
        (f := fun s ↦ Real.exp (s - t)) (f' := fun s ↦ Real.exp (s - t))
        (fun s _ ↦ by simpa using ((hasDerivAt_id s).sub_const t).exp)
        ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      rw [hftc]; simp
    have hR : ∫ s in t..T, Real.exp (-|t - s|) = 1 - Real.exp (-(T - t)) := by
      have hcongr : Set.EqOn (fun s ↦ Real.exp (-|t - s|)) (fun s ↦ Real.exp (t - s))
          (Set.uIcc t T) := fun s hs ↦ by
        rw [Set.uIcc_of_le ht.2] at hs
        have hst : |t - s| = s - t := by
          rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hs.1)
        dsimp only; rw [hst]; ring_nf
      rw [intervalIntegral.integral_congr hcongr]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := T)
        (f := fun s ↦ -Real.exp (t - s)) (f' := fun s ↦ Real.exp (t - s))
        (fun s _ ↦ by
          have hlin : HasDerivAt (fun x : ℝ ↦ t - x) (-1) s :=
            (hasDerivAt_id s).const_sub t
          exact ((hlin.exp).neg).congr_deriv (by ring))
        ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      rw [hftc]; simp; ring
    rw [hsplit, hL, hR]; ring
  have hcongr : Set.EqOn (fun t ↦ ∫ s in (0 : ℝ)..T, Real.exp (-|t - s|))
      (fun t ↦ 2 - Real.exp (-t) - Real.exp (-(T - t))) (Set.uIcc 0 T) := fun t ht ↦
    hinner t (by rwa [Set.uIcc_of_le hT.le] at ht)
  rw [intervalIntegral.integral_congr hcongr]
  have hcont : Continuous (fun t : ℝ ↦ 2 - Real.exp (-t) - Real.exp (-(T - t))) :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).sub
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg)
  have hderiv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt
      (fun x : ℝ ↦ 2 * x + Real.exp (-x) - Real.exp (-(T - x)))
      (2 - Real.exp (-t) - Real.exp (-(T - t))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(T - x))) (Real.exp (-(T - t))) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -(T - x)) 1 t :=
        ((hasDerivAt_id t).const_sub T).neg.congr_deriv (by ring)
      exact (hlin.exp).congr_deriv (by ring)
    exact ((h1.add h2).sub h3).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
  simp; ring

/-- **Erratum witness (L407)**: for the stationary 1D Ornstein–Uhlenbeck process
$\mathrm{d}x_t = -x_t\,\mathrm{d}t + \sqrt{2}\,\mathrm{d}W_t$ with equilibrium law
$\pi = \mathcal{N}(0, 1)$, observable $\varphi(x) = x$, Poisson solution $\Phi(x) = x$
($-\mathcal{L}_0 \Phi = \varphi$), and asymptotic variance
$v_\varphi = 2 \int_0^\infty e^{-t}\,\mathrm{d}t = 2$, the finite-horizon variance is
$$\mathrm{Var}(\widehat{\varphi}_T)
  = \frac{1}{T^2}\int_0^T\!\int_0^T e^{-|t-s|}\,\mathrm{d}s\,\mathrm{d}t
  = \frac{2}{T} - \frac{2(1 - e^{-T})}{T^2} < \frac{2}{T} = \frac{v_\varphi}{T}$$
for every $T > 0$, strictly falsifying the literal finite-$T$ equality at L407 while satisfying
$\lim_{T \to +\infty} T\,\mathrm{Var}(\widehat{\varphi}_T) = v_\varphi$. -/
theorem ou1D_L407_finite_horizon_var_counterexample :
    let vφ : ℝ := 2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t)
    let finiteVar (T : ℝ) : ℝ :=
      T⁻¹ ^ 2 * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, Real.exp (-|t - s|)
    (vφ = 2) ∧
      (∀ T : ℝ, 0 < T →
        finiteVar T = 2 / T - 2 * (1 - Real.exp (-T)) / T ^ 2 ∧
        finiteVar T < vφ / T ∧
        finiteVar T ≠ vφ / T) ∧
      Tendsto (fun T : ℝ ↦ T * finiteVar T) atTop (𝓝 vφ) := by
  intro vφ finiteVar
  have hvφ : vφ = 2 := by
    dsimp only [vφ]
    rw [integral_exp_neg_Ioi_zero]
    ring
  have hfin : ∀ T : ℝ, 0 < T →
      finiteVar T = 2 / T - 2 * (1 - Real.exp (-T)) / T ^ 2 ∧
      finiteVar T < vφ / T ∧
      finiteVar T ≠ vφ / T := by
    intro T hT
    have hval : finiteVar T = 2 / T - 2 * (1 - Real.exp (-T)) / T ^ 2 := by
      dsimp only [finiteVar]
      rw [ou1D_double_exp_abs_integral hT]
      field_simp [hT.ne']
    have hexp_lt : Real.exp (-T) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
    have hcorr_pos : 0 < 2 * (1 - Real.exp (-T)) / T ^ 2 :=
      div_pos (by linarith) (sq_pos_of_pos hT)
    refine ⟨hval, ?_, ?_⟩
    · rw [hval, hvφ]; linarith
    · rw [hval, hvφ]; linarith
  refine ⟨hvφ, hfin, ?_⟩
  rw [hvφ]
  have hlim_sub : Tendsto (fun T : ℝ ↦ 2 - 2 * (1 - Real.exp (-T)) / T) atTop (𝓝 (2 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have hnum : Tendsto (fun T : ℝ ↦ 2 * (1 - Real.exp (-T))) atTop (𝓝 (2 * (1 - 0))) := by
      refine tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)
      exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    exact hnum.div_atTop tendsto_id
  rw [sub_zero] at hlim_sub
  refine hlim_sub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [(hfin T hT).1]
  field_simp [hT.ne']

/-! ### 3. Erratum Witnesses for L789 and L794–796 (Alternating Signs & Remainder Exponent) -/

/-- One-dimensional OU generator $\mathcal{L}_0 \varphi(q) = -q_0 \partial_0 \varphi(q) +
\partial_0^2 \varphi(q)$ (`β = 1`, `V = harmonic1D`). -/
noncomputable def ou1D_L0 (φ : (Fin 1 → ℝ) → ℝ) (q : Fin 1 → ℝ) : ℝ :=
  overdampedGenerator 1 harmonic1D φ q

/-- Force perturbation $\widetilde{\mathcal{L}}\varphi(q) = \partial_0 \varphi(q)$ on `Fin 1 → ℝ`.
-/
noncomputable def ou1D_Ltilde (φ : (Fin 1 → ℝ) → ℝ) (q : Fin 1 → ℝ) : ℝ :=
  overdampedForcePert (fun _ _ ↦ 1) φ q

private lemma ou1D_L0_linear (c : ℝ) (q : Fin 1 → ℝ) :
    ou1D_L0 (fun x ↦ c * x 0) q = -c * q 0 := by
  have hd1 : ∀ y : Fin 1 → ℝ, coordPartial 0 (fun x : Fin 1 → ℝ ↦ c * x 0) y = c := fun y ↦ by
    rw [coordPartial_eq_deriv_update]
    have hfn : (fun t : ℝ ↦ c * Function.update y 0 t 0) = fun t ↦ c * t := by ext t; simp
    rw [hfn]; simp
  have hd2 : coordPartial 0 (coordPartial 0 (fun x : Fin 1 → ℝ ↦ c * x 0)) q = 0 := by
    rw [show coordPartial 0 (fun x : Fin 1 → ℝ ↦ c * x 0) = fun _ ↦ c from funext hd1,
      coordPartial_const]
  simp only [ou1D_L0, overdampedGenerator_apply, Fin.sum_univ_one, coordPartial_harmonic1D, hd1,
    hd2, inv_one, one_mul, add_zero]
  ring

private lemma ou1D_L0_hermite2 (q : Fin 1 → ℝ) :
    ou1D_L0 (fun x ↦ (x 0) ^ 2 - 1) q = -2 * ((q 0) ^ 2 - 1) := by
  have hd1 : ∀ y : Fin 1 → ℝ, coordPartial 0 (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2 - 1) y = 2 * y 0 :=
    fun y ↦ by
      rw [coordPartial_eq_deriv_update]
      have hfn : (fun t : ℝ ↦ (Function.update y 0 t 0) ^ 2 - 1) = fun t ↦ t ^ 2 - 1 := by
        ext t; simp
      rw [hfn]; simp
  have hd2 : coordPartial 0 (coordPartial 0 (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2 - 1)) q = 2 := by
    rw [show coordPartial 0 (fun x : Fin 1 → ℝ ↦ (x 0) ^ 2 - 1) = fun y ↦ 2 * y 0 from funext hd1,
      coordPartial_eq_deriv_update]
    have hfn : (fun t : ℝ ↦ 2 * Function.update q 0 t 0) = fun t ↦ 2 * t := by ext t; simp
    rw [hfn]; simp
  simp only [ou1D_L0, overdampedGenerator_apply, Fin.sum_univ_one, coordPartial_harmonic1D, hd1,
    hd2, inv_one, one_mul]
  ring

private lemma ou1D_Ltilde_linear (c : ℝ) (q : Fin 1 → ℝ) :
    ou1D_Ltilde (fun x ↦ c * x 0) q = c := by
  rw [ou1D_Ltilde, overdampedForcePert_apply, Fin.sum_univ_one, one_mul,
    coordPartial_eq_deriv_update]
  have hfn : (fun t : ℝ ↦ c * Function.update q 0 t 0) = fun t ↦ c * t := by ext t; simp
  rw [hfn]; simp

private lemma ou1D_Ltilde_hermite2 (q : Fin 1 → ℝ) :
    ou1D_Ltilde (fun x ↦ (x 0) ^ 2 - 1) q = 2 * q 0 := by
  rw [ou1D_Ltilde, overdampedForcePert_apply, Fin.sum_univ_one, one_mul,
    coordPartial_eq_deriv_update]
  have hfn : (fun t : ℝ ↦ (Function.update q 0 t 0) ^ 2 - 1) = fun t ↦ t ^ 2 - 1 := by
    ext t; simp
  rw [hfn]; simp

/-- **Erratum witness (L789 & L794)**: on the 1D overdamped OU system with $V(q) = q^2/2$,
$\beta = 1$, $\mathcal{L}_0 = -q\,\partial_q + \partial_q^2$,
$\widetilde{\mathcal{L}} = \partial_q$, $\pi = \mathcal{N}(0, 1)$,
$\pi_\eta = \mathcal{N}(\eta, 1)$, and $R(q) = q$, we have $\mathcal{L}_0^{-1} \Pi R = -q$ and
$\widetilde{\mathcal{L}}\mathcal{L}_0^{-1}\Pi R = -1$.
Hence $\int R\,\mathrm{d}\pi_\eta = \eta$ satisfies the corrected identity
$\int R\,\mathrm{d}\pi - \eta \int \widetilde{\mathcal{L}}\mathcal{L}_0^{-1}\Pi R\,
\mathrm{d}\pi_\eta$
(`weakExpansion_one_step`), while the literal printed L789/L794 right-hand side with $+\eta$ equals
$-\eta \neq \eta$ for every $\eta \neq 0$. -/
theorem ou1D_L789_L794_sign_counterexample {η : ℝ} (hη : η ≠ 0) :
    let π := shiftedGaussian1D 0
    let π_η := shiftedGaussian1D η
    let R : (Fin 1 → ℝ) → ℝ := fun q ↦ q 0
    let L0InvR : (Fin 1 → ℝ) → ℝ := fun q ↦ -q 0
    (∀ q, ou1D_L0 L0InvR q = centeringProj π R q) ∧
      (∫ q, (ou1D_L0 L0InvR q + η * ou1D_Ltilde L0InvR q) ∂π_η = 0) ∧
      (∫ q, R q ∂π_η = ∫ q, R q ∂π - η * ∫ q, ou1D_Ltilde L0InvR q ∂π_η) ∧
      (∫ q, R q ∂π_η ≠ ∫ q, R q ∂π + η * ∫ q, ou1D_Ltilde L0InvR q ∂π_η) := by
  intro π π_η R L0InvR
  have hR0 : ∫ q, R q ∂π = 0 := integral_eval0_shiftedGaussian1D 0
  have hRη : ∫ q, R q ∂π_η = η := integral_eval0_shiftedGaussian1D η
  have hL0InvR_eq : L0InvR = fun q ↦ (-1 : ℝ) * q 0 := funext fun q ↦ by simp [L0InvR]
  have hpois : ∀ q, ou1D_L0 L0InvR q = centeringProj π R q := fun q ↦ by
    rw [hL0InvR_eq, ou1D_L0_linear, centeringProj_apply, hR0]; simp [R]
  have hLt : ∀ q, ou1D_Ltilde L0InvR q = -1 := fun q ↦ by
    rw [hL0InvR_eq, ou1D_Ltilde_linear]
  have hLt_int : ∫ q, ou1D_Ltilde L0InvR q ∂π_η = -1 := by
    simp_rw [hLt]; simp [integral_const, probReal_univ]
  have hstat : ∫ q, (ou1D_L0 L0InvR q + η * ou1D_Ltilde L0InvR q) ∂π_η = 0 := by
    have hpt : (fun q ↦ ou1D_L0 L0InvR q + η * ou1D_Ltilde L0InvR q) = fun q ↦ q 0 - η := by
      ext q; rw [hpois q, centeringProj_apply, hR0, hLt q]; simp [R]; ring
    have hintR : Integrable R π_η :=
      ((memLp_id_gaussianReal' (μ := η) (v := 1) 1 (by simp)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal η 1) 0)).integrable le_rfl
    rw [hpt, integral_sub hintR (integrable_const η), hRη, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  refine ⟨hpois, hstat, ?_, ?_⟩
  · rw [hRη, hR0, hLt_int]; ring
  · rw [hRη, hR0, hLt_int]; intro h; apply hη; linarith

/-- **Erratum witness (L796)**: on the same 1D OU system at $k = 2$ with $R(q) = q^2 - 1$,
we have $T R = \widetilde{\mathcal{L}}\mathcal{L}_0^{-1}\Pi R = -q$,
$T^2 R = 1$, and $T^3 R = \widetilde{\mathcal{L}}\mathcal{L}_0^{-1}\Pi(1) = 0$.
Thus $\int R\,\mathrm{d}\pi_\eta = \eta^2$ matches `weakExpansion_iterated` at $k = 2$:
$$\int R\,\mathrm{d}\pi + (-\eta)\int T R\,\mathrm{d}\pi + (-\eta)^2 \int T^2 R\,\mathrm{d}\pi_\eta
  = 0 + 0 + \eta^2 \cdot 1 = \eta^2,$$
whereas the literal L796 right-hand side with remainder operator power $k + 1 = 3$ gives
$$\int R\,\mathrm{d}\pi + \eta \int T R\,\mathrm{d}\pi + \eta^2 \int T^3 R\,\mathrm{d}\pi_\eta
  = 0 + 0 + \eta^2 \cdot 0 = 0 \neq \eta^2$$
for every $\eta \neq 0$. -/
theorem ou1D_L796_remainder_counterexample {η : ℝ} (hη : η ≠ 0) :
    let π := shiftedGaussian1D 0
    let π_η := shiftedGaussian1D η
    let R : (Fin 1 → ℝ) → ℝ := fun q ↦ (q 0) ^ 2 - 1
    let TR : (Fin 1 → ℝ) → ℝ := fun q ↦ -q 0
    let T2R : (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
    let T3R : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
    (∀ q, ou1D_L0 (fun x ↦ -(1 / 2 : ℝ) * ((x 0) ^ 2 - 1)) q = centeringProj π R q) ∧
      (∀ q, ou1D_Ltilde (fun x ↦ -(1 / 2 : ℝ) * ((x 0) ^ 2 - 1)) q = TR q) ∧
      (∀ q, ou1D_L0 (fun x ↦ x 0) q = centeringProj π TR q) ∧
      (∀ q, ou1D_Ltilde (fun x ↦ x 0) q = T2R q) ∧
      (∀ q, centeringProj π T2R q = 0) ∧
      (∫ q, R q ∂π_η =
        ∫ q, R q ∂π + (-η) ^ 1 * ∫ q, TR q ∂π + (-η) ^ 2 * ∫ q, T2R q ∂π_η) ∧
      (∫ q, R q ∂π_η ≠
        ∫ q, R q ∂π + η ^ 1 * ∫ q, TR q ∂π + η ^ 2 * ∫ q, T3R q ∂π_η) := by
  intro π π_η R TR T2R T3R
  have hint_sq (a : ℝ) : Integrable (fun q : Fin 1 → ℝ ↦ (q 0) ^ 2) (shiftedGaussian1D a) :=
    ((memLp_id_gaussianReal' (μ := a) (v := 1) 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal a 1) 0)).integrable_sq
  have hR_val (a : ℝ) : ∫ q, R q ∂(shiftedGaussian1D a) = a ^ 2 := by
    dsimp only [R]
    rw [integral_sub (hint_sq a) (integrable_const 1), integral_eval0_sq_shiftedGaussian1D a,
      integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  have hTR0 : ∫ q, TR q ∂π = 0 := by
    dsimp only [TR]; rw [integral_neg, integral_eval0_shiftedGaussian1D 0, neg_zero]
  have hpois1 : ∀ q, ou1D_L0 (fun x ↦ -(1 / 2 : ℝ) * ((x 0) ^ 2 - 1)) q =
      centeringProj π R q := fun q ↦ by
    have hd1 (y : Fin 1 → ℝ) :
        coordPartial 0 (fun x : Fin 1 → ℝ ↦ -(1 / 2 : ℝ) * ((x 0) ^ 2 - 1)) y = -y 0 := by
      rw [coordPartial_eq_deriv_update]
      have hfn : (fun t : ℝ ↦ -(1 / 2 : ℝ) * ((Function.update y 0 t 0) ^ 2 - 1)) =
          fun t ↦ -(1 / 2 : ℝ) * (t ^ 2 - 1) := by ext t; simp
      rw [hfn]
      have hd := (((hasDerivAt_pow 2 (y 0)).sub_const 1).const_mul (-(1 / 2 : ℝ))).deriv
      simp
    have hd2 : coordPartial 0 (coordPartial 0
        (fun x : Fin 1 → ℝ ↦ -(1 / 2 : ℝ) * ((x 0) ^ 2 - 1))) q = -1 := by
      rw [show coordPartial 0 (fun x : Fin 1 → ℝ ↦ -(1 / 2 : ℝ) * ((x 0) ^ 2 - 1)) =
          fun y ↦ -y 0 from funext hd1, coordPartial_eq_deriv_update]
      have hfn : (fun t : ℝ ↦ -Function.update q 0 t 0) = fun t ↦ -t := by ext t; simp
      rw [hfn]; simp
    have hR0' : ∫ y : Fin 1 → ℝ, R y ∂π = 0 := by simpa using hR_val 0
    simp only [ou1D_L0, overdampedGenerator_apply, Fin.sum_univ_one, coordPartial_harmonic1D,
      hd1, hd2, inv_one, one_mul, centeringProj_apply]
    change -(q 0 * -q 0) + -1 = R q - ∫ y : Fin 1 → ℝ, R y ∂π
    rw [hR0']; dsimp only [R]; ring
  have hLt1 : ∀ q, ou1D_Ltilde (fun x ↦ -(1 / 2 : ℝ) * ((x 0) ^ 2 - 1)) q = TR q := fun q ↦ by
    rw [ou1D_Ltilde, overdampedForcePert_apply, Fin.sum_univ_one, one_mul,
      coordPartial_eq_deriv_update]
    have hfn : (fun t : ℝ ↦ -(1 / 2 : ℝ) * ((Function.update q 0 t 0) ^ 2 - 1)) =
        fun t ↦ -(1 / 2 : ℝ) * (t ^ 2 - 1) := by ext t; simp
    rw [hfn]; dsimp only [TR]; simp
  have hpois2 : ∀ q, ou1D_L0 (fun x ↦ x 0) q = centeringProj π TR q := fun q ↦ by
    have h1 := ou1D_L0_linear 1 q
    simpa [centeringProj_apply, hTR0, TR] using h1
  have hLt2 : ∀ q, ou1D_Ltilde (fun x ↦ x 0) q = T2R q := fun q ↦ by
    have h1 := ou1D_Ltilde_linear 1 q
    simpa [T2R] using h1
  have hcent2 : ∀ q, centeringProj π T2R q = 0 := fun q ↦ by
    simp [centeringProj_apply, T2R, integral_const, probReal_univ]
  refine ⟨hpois1, hLt1, hpois2, hLt2, hcent2, ?_, ?_⟩
  · rw [hR_val η, hR_val 0, hTR0]
    simp [T2R, integral_const, probReal_univ]
  · rw [hR_val η, hR_val 0, hTR0]
    simp only [T3R, integral_zero, mul_zero, add_zero, zero_pow two_ne_zero]
    exact pow_ne_zero 2 hη

/-! ### 4. Boundary-Driven 3-Site Harmonic Chain & Erratum Witness for L948 -/

/-- Joint instantiation of the 3-site harmonic chain (`harmonicChainLangevin`) as a
`ProbabilityTheory.BoundaryLangevinDiffusion` together with the bulk energy continuity equation
at site `1` and zero-mean boundary conjugate flux `chainThermalConj`. -/
theorem harmonicChain3_instantiation :
    let B := harmonicChainLangevin (by decide : 2 ≤ 3) 1 2 1 zero_lt_one
    (∀ x : Fin 3 ⊕ Fin 2 → ℝ,
      B.unscaledGeneratorAt 0 (harmonicSiteEnergy 1) x =
        harmonicBondCurrent 0 x - harmonicBondCurrent 1 x) ∧
      (∫ x, chainThermalConj 1 1 1 (by decide : 0 < 3) x.1 x.2
        ∂(canonicalPhaseMeasure 1 (fun _ : Fin 3 ↦ 1) (rotorChainPotential 3)
          (rotorRefMeasure 3)) = 0) := by
  have : IsFiniteMeasure (rotorRefMeasure 3) := isFiniteMeasure_rotorRefMeasure 3
  refine ⟨fun x ↦ ?_, ?_⟩
  · exact harmonicChainLangevin_unscaledGeneratorAt_siteEnergy_eq
      (by decide : 2 ≤ 3) 1 2 1 zero_lt_one 1 (by decide) (by decide) x
  · have hinv : (1 : ℝ)⁻¹ = 1 := inv_one
    have h := integral_chainThermalConj_eq_zero 1 1 zero_lt_one (by decide : 0 < 3)
      (rotorRefMeasure_ne_zero 3) (by
        rw [hinv]; exact integrable_canonicalPositionDensity_rotor 3 zero_le_one)
    simpa [hinv] using h

/-- **Erratum witness (L948)**: under the generator splitting
$\mathcal{L} = \mathcal{L}_0 + \frac{\Delta T}{2}\widetilde{\mathcal{L}}$ (L908) and the
definition $\kappa_n = \lim_{\Delta T \to 0} \mathbb{E}_{\mu_{T_L, T_R}}[J_n] / \Delta T$ (L942),
the perturbation strength is $\eta = \Delta T / 2$, so for any family whose linear response
in $\eta$ equals a nonzero integral $I = \int_0^\infty \mathbb{E}_\mu[J_n(t) S(0)]\,\mathrm{d}t$,
we have $\kappa_n = \frac{1}{2} I \neq I$, contradicting the literal factor-$1$ equality printed at
L948. In particular, this is witnessed explicitly on a 3-site harmonic chain family with
$\mathbb{E}_{\mu_{\eta}}[J_3] = \eta I$ ($I \neq 0$). -/
theorem atomChain_L948_half_factor_counterexample {I : ℝ} (hI : I ≠ 0) :
    let v : ℝ → ℝ := fun r ↦ r ^ 2 / 2
    ∃ μFam : ℝ → Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)),
      (∫ x, totalChainCurrent 3 v x.1 x.2 ∂(μFam 0) = 0) ∧
      Tendsto (fun η ↦ (∫ x, totalChainCurrent 3 v x.1 x.2 ∂(μFam η)) / η)
        (𝓝[≠] (0 : ℝ)) (𝓝 I) ∧
      linearResponse (fun ΔT ↦ μFam (ΔT / 2)) (fun x ↦ totalChainCurrent 3 v x.1 x.2) =
        (1 / 2 : ℝ) * I ∧
      linearResponse (fun ΔT ↦ μFam (ΔT / 2)) (fun x ↦ totalChainCurrent 3 v x.1 x.2) ≠ I := by
  intro v
  let q_pos : Fin 3 → ℝ := ![0, 1, 2]
  let p_pos : Fin 3 → ℝ := ![-1, 0, 0]
  let p_neg : Fin 3 → ℝ := ![1, 0, 0]
  have hdv : ∀ r : ℝ, deriv v r = r := fun r ↦ by
    dsimp only [v]; simp
  have hJ_pos : totalChainCurrent 3 v q_pos p_pos = 1 / 2 := by
    rw [totalChainCurrent_apply, Fin.sum_univ_two]
    simp only [chainEnergyCurrent_apply, hdv, q_pos, p_pos]
    norm_num
  have hJ_neg : totalChainCurrent 3 v q_pos p_neg = -(1 / 2) := by
    rw [totalChainCurrent_apply, Fin.sum_univ_two]
    simp only [chainEnergyCurrent_apply, hdv, q_pos, p_neg]
    norm_num
  let c (η : ℝ) : ℝ := max 0 (min 1 (1 / 2 + I * η))
  let μFam (η : ℝ) : Measure ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    ENNReal.ofReal (c η) • Measure.dirac (q_pos, p_pos) +
      ENNReal.ofReal (1 - c η) • Measure.dirac (q_pos, p_neg)
  have hc_bounds (η : ℝ) : 0 ≤ c η ∧ c η ≤ 1 := by
    dsimp only [c]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hJ_int (η : ℝ) :
      ∫ x, totalChainCurrent 3 v x.1 x.2 ∂(μFam η) = c η - 1 / 2 := by
    dsimp only [μFam]
    have hi1 : Integrable (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ totalChainCurrent 3 v x.1 x.2)
        (ENNReal.ofReal (c η) • Measure.dirac (q_pos, p_pos)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    have hi2 : Integrable (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ totalChainCurrent 3 v x.1 x.2)
        (ENNReal.ofReal (1 - c η) • Measure.dirac (q_pos, p_neg)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (hc_bounds η).1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hc_bounds η).2),
      smul_eq_mul, smul_eq_mul, hJ_pos, hJ_neg]
    ring
  have hzero : ∫ x, totalChainCurrent 3 v x.1 x.2 ∂(μFam 0) = 0 := by
    rw [hJ_int 0]; dsimp only [c]; norm_num
  have hlim : Tendsto (fun η ↦ (∫ x, totalChainCurrent 3 v x.1 x.2 ∂(μFam η)) / η)
      (𝓝[≠] (0 : ℝ)) (𝓝 I) := by
    refine tendsto_const_nhds.congr' ?_
    have hδ : 0 < (2 * |I|)⁻¹ := inv_pos.mpr (mul_pos two_pos (abs_pos.mpr hI))
    have hmem : Metric.ball (0 : ℝ) (2 * |I|)⁻¹ ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)
    filter_upwards [hmem, eventually_mem_nhdsWithin] with η hη_ball (hη0 : η ≠ 0)
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hη_ball
    have habs : |I * η| < 1 / 2 := by
      rw [abs_mul]
      have h1 : |I| * |η| < |I| * (2 * |I|)⁻¹ :=
        mul_lt_mul_of_pos_left hη_ball (abs_pos.mpr hI)
      have h2 : |I| * (2 * |I|)⁻¹ = 1 / 2 := by field_simp [(abs_pos.mpr hI).ne']
      linarith
    have hlo : 0 ≤ 1 / 2 + I * η := by linarith [(abs_lt.mp habs).1]
    have hhi : 1 / 2 + I * η ≤ 1 := by linarith [(abs_lt.mp habs).2]
    have hc_eq : c η = 1 / 2 + I * η := by
      dsimp only [c]; rw [min_eq_right hhi, max_eq_right hlo]
    rw [hJ_int η, hc_eq]
    field_simp [hη0]; ring
  have hhalf := thermalConductivity_eq_half_linearResponse (μFam := μFam) v hzero hlim
  refine ⟨μFam, hzero, hlim, hhalf, ?_⟩
  rw [hhalf]; intro h; apply hI; linarith

/-! ### 5. Underdamped Pushforward & 2-Particle 3D STF Witness -/

/-- Joint instantiation of `underdampedPushforward` on the 1D harmonic oscillator with constant
force $F \equiv 1$, verifying exact Radon–Nikodym density and uniform $L^2(\mu)$ remainder
expansion (`map_underdampedPushforward_canonicalPhaseMeasure`,
`underdampedPushforward_density_expansion_L2`). -/
theorem harmonic1D_underdampedPushforward_instantiation :
    let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 1
    let μ := canonicalPhaseMeasure 1 (fun _ : Fin 1 ↦ 1) harmonic1D volume
    (∀ η : ℝ, Measure.map (underdampedPushforward F η) μ =
      μ.withDensity (fun x ↦ ENNReal.ofReal
        (Real.exp (η * underdampedForceConj 1 (fun _ ↦ 1) F x.1 x.2 -
          η ^ 2 * ((1 : ℝ) * kineticEnergy (fun _ ↦ 1) (F x.1)))))) ∧
    (∃ C_rem : ℝ, 0 ≤ C_rem ∧ ∀ η : ℝ, η ≠ 0 → |η| ≤ 1 →
      let rem : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ := fun x ↦
        (Real.exp (η * underdampedForceConj 1 (fun _ ↦ 1) F x.1 x.2 -
          η ^ 2 * ((1 : ℝ) * kineticEnergy (fun _ ↦ 1) (F x.1))) -
          (1 + η * underdampedForceConj 1 (fun _ ↦ 1) F x.1 x.2)) / η ^ 2
      MemLp rem 2 μ ∧ ∫ x, (rem x) ^ 2 ∂μ ≤ C_rem ^ 2) := by
  intro F μ
  have hV_int : Integrable (canonicalPositionDensity 1 harmonic1D) volume := by
    have h2 := gaussianRefMeasure_eq_withDensity (ι := Fin 1) (T := (1 : ℝ≥0)) one_ne_zero
    have hprob : (gaussianRefMeasure (Fin 1) 1) Set.univ = 1 := measure_univ
    rw [h2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
    have hc_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hmeas : Measurable (canonicalPositionDensity 1 harmonic1D) :=
      (Real.continuous_exp.comp (continuous_const.mul contDiff_harmonic1D.continuous)).measurable
    have hmul_int : Integrable (fun q : Fin 1 → ℝ ↦
        (Real.sqrt (2 * Real.pi))⁻¹ * canonicalPositionDensity 1 harmonic1D q) volume := by
      refine ⟨(measurable_const.mul hmeas).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hEq : (∫⁻ q, ‖(Real.sqrt (2 * Real.pi))⁻¹ * canonicalPositionDensity 1 harmonic1D q‖ₑ
          ∂volume) =
          ∫⁻ q, ENNReal.ofReal (gaussianRefDensity (Fin 1) 1 q) ∂volume := by
        refine lintegral_congr fun q ↦ ?_
        rw [Real.eNorm_eq_ofReal (mul_nonneg hc_pos.le (canonicalPositionDensity_pos _ _ _).le)]
        simp only [gaussianRefDensity_apply, Fin.prod_univ_one, gaussianPDFReal, NNReal.coe_one,
          sub_zero, mul_one, canonicalPositionDensity_apply, harmonic1D_apply]
        have hexp : -1 * (q 0 ^ 2 / 2) = -(q 0 ^ 2) / 2 := by ring
        rw [hexp]
      rw [hEq, hprob]; exact ENNReal.one_lt_top
    have hsc := hmul_int.const_mul (Real.sqrt (2 * Real.pi))
    have hfun : (fun q : Fin 1 → ℝ ↦
        Real.sqrt (2 * Real.pi) * ((Real.sqrt (2 * Real.pi))⁻¹ *
          canonicalPositionDensity 1 harmonic1D q)) =
        canonicalPositionDensity 1 harmonic1D := by
      ext q
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hne]
    rwa [hfun] at hsc
  have hV_meas : Measurable harmonic1D := contDiff_harmonic1D.continuous.measurable
  refine ⟨fun η ↦ ?_, ?_⟩
  · exact map_underdampedPushforward_canonicalPhaseMeasure zero_lt_one (fun _ ↦ zero_lt_one)
      hV_meas hV_int measurable_const η
  · obtain ⟨C_rem, hC, hrem⟩ := underdampedPushforward_density_expansion_L2 (F := F) zero_lt_one
      (fun _ ↦ zero_lt_one) hV_int measurable_const (M_F := 1) zero_le_one
      (fun _ _ ↦ by simp [F])
    exact ⟨C_rem, hC, fun η hη0 hη1 ↦ ⟨(hrem η hη0 hη1).2.2.2.1, (hrem η hη0 hη1).2.2.2.2⟩⟩

/-- Non-degenerate 2-particle 3D sinusoidal transverse force witness with profile
$f(y) = \sin(2 \pi y / L)$ confirming divergence-freeness (`stfForceField_div_free`). -/
theorem stfTwoParticle_div_free_witness (L : ℝ) (q : Fin 2 → Fin 3 → ℝ) :
    ∑ j : Fin 2, ∑ k : Fin 3,
      deriv (fun t : ℝ ↦
        stfForceField (fun y ↦ Real.sin (2 * Real.pi * y / L))
          (Function.update q j (Function.update (q j) k t)) j k) (q j k) = 0 :=
  stfForceField_div_free (fun y ↦ Real.sin (2 * Real.pi * y / L)) q

end OrnsteinUhlenbeckWitnesses

end Papers.arxiv_2605_10507
