module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Jeschke, Dirk Lorenz, "Enhanced
   attenuation modelling for multispectral computed tomography", arXiv:2609.25926,
   https://arxiv.org/abs/2609.25926, DOI: https://doi.org/10.1007/s11220-026-00873-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.PlanarProjection
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Multispectral CT Forward Model and Three-Step Spectral Factorization

This module formalizes the multispectral computed tomography (MSCT) forward attenuation model,
the photoelectric K/L/M-shell attenuation spectrum representation, and the three-step
factorization into the Radon transform, the material-energy matrix $A$, and the nonlinear
bin-reading map $\Psi$.

## Main declarations

- `sensorDomain`, `totalAttenuation`, `lineAttenuationForward`, `msctForward`, `binSinogram`,
  `negLogBinSinogramJac`: the continuous MSCT forward model and log-bin Jacobian.
- `shellAttenuation`, `spectralInterval`, `materialEnergyMatrixOfShells`, `piecewiseAttenuation`,
  `binReading`, `spectralAbsorption`, `comptonBinReading`: photoelectric shell decomposition,
  spectral intervals, the nonlinear bin-reading map $\Psi$, and the Compton-extended variant.
- `lineAttenuationForward_totalAttenuation_eq_msctForward`, `hasFDerivAt_negLogBinSinogram`,
  `shellAttenuation_eq_piecewiseAttenuation`,
  `binSinogram_piecewiseAttenuation_eq_subinterval_add_binReading`,
  `binSinogram_piecewiseAttenuation_eq_binReading`,
  `msctForward_approach_one_eq_approach_two`: forward model factorization, Jacobian derivative,
  spectral interval decomposition, and equivalence of the sinogram-space and image-space
  three-step formulations via linearity of `MeasureTheory.planarRadonTransform`.

## Source correspondence

- `article_revised.tex`:
  - `subsec:msct-model`, `eq:forward-model-emax`, `eq:M-sum`, `eq:MSCT-forward-model`, `eq:Phi`,
    `eq:DPhi`.
  - `sec:attenuation-model`, `eq:material-attenuation-spectrum-shells`,
    `eq:material-attenuation-spectrum`, `eq:new-MSCT-forward-model`, `eq:new-Phi`, `eq:A`, `eq:Psi`,
    `eq:Phi_Psi_A`, `eq:Y_Phi_Psi_A`, `eq:new-MSCT-forward-model_2`, `eq:Y_Psi_R_A`.

## Formalization Notes

- Rewriting the full integral $\int_0^{E_{\max}}$ of `eq:Phi` as the spectral-interval sum
  `eq:new-Phi` and factorizing $\Phi(z) = \Psi(Az)$ (`eq:Phi_Psi_A`) requires the sub-edge
  sensitivity integral $\int_0^{E_1} s_b(E)\,dE$ to vanish; in general
  `binSinogram_piecewiseAttenuation_eq_subinterval_add_binReading` includes this constant
  offset.
- The piecewise shell-coefficient range in `eq:material-attenuation-spectrum` omits $0$ on
  spectral intervals lying below a material's lowest binding energy and reverses the standard
  physical shell ordering $E_m^{(M)} < E_m^{(L)} < E_m^{(K)}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_25926

open MeasureTheory Set Filter Matrix
open scoped Topology

/-! ### MSCT Forward Model, Sinogram Map, and Log-Sinogram Jacobian -/

section ForwardModelDefs

/-- The parallel-beam sinogram parameter domain $S = [0, \pi) \times \mathbb{R}$. -/
def sensorDomain : Set (ℝ × ℝ) := Set.Ico 0 Real.pi ×ˢ Set.univ

/-- Function-level unfolding of `sensorDomain`. -/
lemma sensorDomain_def : sensorDomain = Set.Ico 0 Real.pi ×ˢ Set.univ := by
  unfold sensorDomain; rfl

/-- Membership characterization for `sensorDomain`. -/
@[simp] lemma mem_sensorDomain {p : ℝ × ℝ} : p ∈ sensorDomain ↔ 0 ≤ p.1 ∧ p.1 < Real.pi := by
  unfold sensorDomain; simp

/-- Total space- and energy-dependent attenuation coefficient
$\mu(x, E) = \sum_{m} \mu_m(E) f_m(x)$. -/
def totalAttenuation {n_mat : ℕ} (μ : Fin n_mat → ℝ → ℝ)
    (f : Fin n_mat → ℝ × ℝ → ℝ) (x : ℝ × ℝ) (E : ℝ) : ℝ :=
  ∑ m : Fin n_mat, μ m E * f m x

/-- Function-level unfolding of `totalAttenuation`. -/
lemma totalAttenuation_def {n_mat : ℕ} (μ : Fin n_mat → ℝ → ℝ)
    (f : Fin n_mat → ℝ × ℝ → ℝ) :
    totalAttenuation μ f = fun x E ↦ ∑ m : Fin n_mat, μ m E * f m x := by
  unfold totalAttenuation; rfl

/-- Pointwise evaluation of `totalAttenuation`. -/
@[simp] lemma totalAttenuation_apply {n_mat : ℕ} (μ : Fin n_mat → ℝ → ℝ)
    (f : Fin n_mat → ℝ × ℝ → ℝ) (x : ℝ × ℝ) (E : ℝ) :
    totalAttenuation μ f x E = ∑ m : Fin n_mat, μ m E * f m x := by
  unfold totalAttenuation; rfl

/-- Raw MSCT line-attenuation measurement $Y_b(\theta, r)$ along the planar Radon line
$\ell_{\theta, r}$ integrated over $[0, E_{\max})$. -/
def lineAttenuationForward {n_bin : ℕ} (E_max : ℝ) (s : Fin n_bin → ℝ → ℝ)
    (μ : ℝ × ℝ → ℝ → ℝ) (θ r : ℝ) (b : Fin n_bin) : ℝ :=
  ∫ E in Set.Ico 0 E_max, s b E * Real.exp (-(∫ t : ℝ, μ (planarRadonLinePoint θ r t) E))

/-- Function-level unfolding of `lineAttenuationForward`. -/
lemma lineAttenuationForward_def {n_bin : ℕ} (E_max : ℝ) (s : Fin n_bin → ℝ → ℝ)
    (μ : ℝ × ℝ → ℝ → ℝ) (θ r : ℝ) :
    lineAttenuationForward E_max s μ θ r =
      fun b ↦ ∫ E in Set.Ico 0 E_max,
        s b E * Real.exp (-(∫ t : ℝ, μ (planarRadonLinePoint θ r t) E)) := by
  unfold lineAttenuationForward; rfl

/-- Pointwise evaluation of `lineAttenuationForward`. -/
@[simp] lemma lineAttenuationForward_apply {n_bin : ℕ} (E_max : ℝ) (s : Fin n_bin → ℝ → ℝ)
    (μ : ℝ × ℝ → ℝ → ℝ) (θ r : ℝ) (b : Fin n_bin) :
    lineAttenuationForward E_max s μ θ r b =
      ∫ E in Set.Ico 0 E_max,
        s b E * Real.exp (-(∫ t : ℝ, μ (planarRadonLinePoint θ r t) E)) := by
  unfold lineAttenuationForward; rfl

/-- MSCT forward operator expressed directly via the planar Radon transforms $\mathcal{R} f_m$
of the material densities. -/
def msctForward {n_mat n_bin : ℕ} (E_max : ℝ) (s : Fin n_bin → ℝ → ℝ)
    (μ : Fin n_mat → ℝ → ℝ) (f : Fin n_mat → ℝ × ℝ → ℝ) (θ r : ℝ) (b : Fin n_bin) : ℝ :=
  ∫ E in Set.Ico 0 E_max,
    s b E * Real.exp (-(∑ m : Fin n_mat, μ m E * planarRadonTransform (f m) θ r))

/-- Function-level unfolding of `msctForward`. -/
lemma msctForward_def {n_mat n_bin : ℕ} (E_max : ℝ) (s : Fin n_bin → ℝ → ℝ)
    (μ : Fin n_mat → ℝ → ℝ) (f : Fin n_mat → ℝ × ℝ → ℝ) (θ r : ℝ) :
    msctForward E_max s μ f θ r =
      fun b ↦ ∫ E in Set.Ico 0 E_max,
        s b E * Real.exp (-(∑ m : Fin n_mat, μ m E * planarRadonTransform (f m) θ r)) := by
  unfold msctForward; rfl

/-- Pointwise evaluation of `msctForward`. -/
@[simp] lemma msctForward_apply {n_mat n_bin : ℕ} (E_max : ℝ) (s : Fin n_bin → ℝ → ℝ)
    (μ : Fin n_mat → ℝ → ℝ) (f : Fin n_mat → ℝ × ℝ → ℝ) (θ r : ℝ) (b : Fin n_bin) :
    msctForward E_max s μ f θ r b =
      ∫ E in Set.Ico 0 E_max,
        s b E * Real.exp (-(∑ m : Fin n_mat, μ m E * planarRadonTransform (f m) θ r)) := by
  unfold msctForward; rfl

/-- The bin-sinogram map $\Phi : \mathbb{R}^{n_{\mathrm{mat}}} \to \mathbb{R}^{n_{\mathrm{bin}}}$
defined by $\Phi_b(z) = \int_0^{E_{\max}} s_b(E)\,\exp(-\sum_m \mu_m(E) z_m)\,dE$. -/
def binSinogram {n_mat n_bin : ℕ} (E_max : ℝ) (s : Fin n_bin → ℝ → ℝ)
    (μ : Fin n_mat → ℝ → ℝ) (z : Fin n_mat → ℝ) (b : Fin n_bin) : ℝ :=
  ∫ E in Set.Ico 0 E_max, s b E * Real.exp (-(∑ m : Fin n_mat, μ m E * z m))

/-- Function-level unfolding of `binSinogram`. -/
lemma binSinogram_def {n_mat n_bin : ℕ} (E_max : ℝ) (s : Fin n_bin → ℝ → ℝ)
    (μ : Fin n_mat → ℝ → ℝ) :
    binSinogram E_max s μ =
      fun z b ↦ ∫ E in Set.Ico 0 E_max,
        s b E * Real.exp (-(∑ m : Fin n_mat, μ m E * z m)) := by
  unfold binSinogram; rfl

/-- Pointwise evaluation of `binSinogram`. -/
@[simp] lemma binSinogram_apply {n_mat n_bin : ℕ} (E_max : ℝ) (s : Fin n_bin → ℝ → ℝ)
    (μ : Fin n_mat → ℝ → ℝ) (z : Fin n_mat → ℝ) (b : Fin n_bin) :
    binSinogram E_max s μ z b =
      ∫ E in Set.Ico 0 E_max, s b E * Real.exp (-(∑ m : Fin n_mat, μ m E * z m)) := by
  unfold binSinogram; rfl

/-- Entry $(b, m)$ of the Jacobian matrix $J(z) = D(-\ln \Phi)(z)$. -/
def negLogBinSinogramJac {n_mat n_bin : ℕ} (E_max : ℝ) (s : Fin n_bin → ℝ → ℝ)
    (μ : Fin n_mat → ℝ → ℝ) (z : Fin n_mat → ℝ) (b : Fin n_bin) (m : Fin n_mat) : ℝ :=
  (binSinogram E_max s μ z b)⁻¹ *
    ∫ E in Set.Ico 0 E_max, s b E * μ m E * Real.exp (-(∑ m' : Fin n_mat, μ m' E * z m'))

/-- Function-level unfolding of `negLogBinSinogramJac`. -/
lemma negLogBinSinogramJac_def {n_mat n_bin : ℕ} (E_max : ℝ) (s : Fin n_bin → ℝ → ℝ)
    (μ : Fin n_mat → ℝ → ℝ) (z : Fin n_mat → ℝ) :
    negLogBinSinogramJac E_max s μ z =
      fun b m ↦ (binSinogram E_max s μ z b)⁻¹ *
        ∫ E in Set.Ico 0 E_max,
          s b E * μ m E * Real.exp (-(∑ m' : Fin n_mat, μ m' E * z m')) := by
  unfold negLogBinSinogramJac; rfl

/-- Pointwise evaluation of `negLogBinSinogramJac`. -/
@[simp] lemma negLogBinSinogramJac_apply {n_mat n_bin : ℕ} (E_max : ℝ)
    (s : Fin n_bin → ℝ → ℝ) (μ : Fin n_mat → ℝ → ℝ) (z : Fin n_mat → ℝ)
    (b : Fin n_bin) (m : Fin n_mat) :
    negLogBinSinogramJac E_max s μ z b m =
      (binSinogram E_max s μ z b)⁻¹ *
        ∫ E in Set.Ico 0 E_max,
          s b E * μ m E * Real.exp (-(∑ m' : Fin n_mat, μ m' E * z m')) := by
  unfold negLogBinSinogramJac; rfl

end ForwardModelDefs

section ForwardModelFacts

/-- Writing `binSinogram` over $[0, E_{\max})$ as an interval integral when $0 \le E_{\max}$. -/
theorem binSinogram_eq_intervalIntegral {n_mat n_bin : ℕ} {E_max : ℝ} (hE : 0 ≤ E_max)
    (s : Fin n_bin → ℝ → ℝ) (μ : Fin n_mat → ℝ → ℝ) (z : Fin n_mat → ℝ) (b : Fin n_bin) :
    binSinogram E_max s μ z b =
      ∫ E in (0 : ℝ)..E_max, s b E * Real.exp (-(∑ m : Fin n_mat, μ m E * z m)) := by
  rw [binSinogram_apply, integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hE]

/-- Factoring the line integral of `totalAttenuation` through `planarRadonTransform` expresses
`lineAttenuationForward` directly as `msctForward`. -/
theorem lineAttenuationForward_totalAttenuation_eq_msctForward {n_mat n_bin : ℕ}
    (E_max : ℝ) (s : Fin n_bin → ℝ → ℝ) (μ : Fin n_mat → ℝ → ℝ)
    (f : Fin n_mat → ℝ × ℝ → ℝ) (θ r : ℝ)
    (hf : ∀ m : Fin n_mat, Integrable (fun t : ℝ ↦ f m (planarRadonLinePoint θ r t))) :
    lineAttenuationForward E_max s (totalAttenuation μ f) θ r = msctForward E_max s μ f θ r := by
  ext b
  simp only [lineAttenuationForward_apply, msctForward_apply]
  refine setIntegral_congr_fun measurableSet_Ico fun E _ ↦ ?_
  have hlin : (∫ t : ℝ, totalAttenuation μ f (planarRadonLinePoint θ r t) E) =
      ∑ m : Fin n_mat, μ m E * planarRadonTransform (f m) θ r := by
    simp only [totalAttenuation_apply]
    rw [integral_finsetSum Finset.univ fun m _ ↦ (hf m).const_mul (μ m E)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, planarRadonTransform_apply]
  rw [hlin]

/-- The MSCT forward model equals the bin-sinogram map evaluated on the material sinograms
$\mathcal{R} f_m$. -/
theorem msctForward_eq_binSinogram {n_mat n_bin : ℕ} (E_max : ℝ) (s : Fin n_bin → ℝ → ℝ)
    (μ : Fin n_mat → ℝ → ℝ) (f : Fin n_mat → ℝ × ℝ → ℝ) (θ r : ℝ) :
    msctForward E_max s μ f θ r =
      binSinogram E_max s μ (fun m ↦ planarRadonTransform (f m) θ r) := by
  ext b; simp only [msctForward_apply, binSinogram_apply]

/-- Positivity of `binSinogram` when $s_b \ge 0$ has nonzero integral on $[0, E_{\max})$ and the
attenuated integrand is integrable. -/
theorem binSinogram_pos {n_mat n_bin : ℕ} {E_max : ℝ} {s : Fin n_bin → ℝ → ℝ}
    {μ : Fin n_mat → ℝ → ℝ} {z : Fin n_mat → ℝ} {b : Fin n_bin}
    (hs_nonneg : ∀ x ∈ Set.Ico 0 E_max, 0 ≤ s b x)
    (hs_ne : (∫ x in Set.Ico 0 E_max, s b x) ≠ 0)
    (hint : IntegrableOn (fun x ↦ s b x * Real.exp (-(∑ m : Fin n_mat, μ m x * z m)))
      (Set.Ico 0 E_max)) :
    0 < binSinogram E_max s μ z b := by
  rw [binSinogram_apply]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ico 0 E_max)]
      fun x ↦ s b x * Real.exp (-(∑ m : Fin n_mat, μ m x * z m)) :=
    (ae_restrict_mem measurableSet_Ico).mono fun x hx ↦
      mul_nonneg (hs_nonneg x hx) (Real.exp_pos _).le
  have hint_pos : 0 ≤ ∫ x in Set.Ico 0 E_max,
      s b x * Real.exp (-(∑ m : Fin n_mat, μ m x * z m)) :=
    integral_nonneg_of_ae hnonneg
  refine lt_of_le_of_ne hint_pos fun hzero ↦ ?_
  have hae : (fun x ↦ s b x * Real.exp (-(∑ m : Fin n_mat, μ m x * z m))) =ᵐ[
      volume.restrict (Set.Ico 0 E_max)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1 hzero.symm
  have hs0 : s b =ᵐ[volume.restrict (Set.Ico 0 E_max)] 0 := hae.mono fun x hx ↦ by
    simpa [(Real.exp_pos _).ne'] using hx
  exact hs_ne (integral_eq_zero_of_ae hs0)

/-- The bin-sinogram integrand is integrable on $[0, E_{\max})$ when $s_b$ is integrable and
each $\mu_m$ is measurable and bounded on $[0, E_{\max})$. -/
theorem integrableOn_binSinogram {n_mat n_bin : ℕ} {E_max : ℝ} {s : Fin n_bin → ℝ → ℝ}
    {μ : Fin n_mat → ℝ → ℝ} (z : Fin n_mat → ℝ) {b : Fin n_bin}
    (hs_int : IntegrableOn (s b) (Set.Ico 0 E_max))
    (hμ_meas : ∀ m : Fin n_mat, AEStronglyMeasurable (μ m) (volume.restrict (Set.Ico 0 E_max)))
    (hμ_bdd : ∀ m : Fin n_mat, ∃ M : ℝ, ∀ E ∈ Set.Ico 0 E_max, |μ m E| ≤ M) :
    IntegrableOn (fun E ↦ s b E * Real.exp (-(∑ m : Fin n_mat, μ m E * z m)))
      (Set.Ico 0 E_max) := by
  choose M hM using hμ_bdd
  let K : ℝ := ∑ m : Fin n_mat, M m * |z m|
  have hmeas_sum : AEStronglyMeasurable
      (fun E ↦ Real.exp (-(∑ m : Fin n_mat, μ m E * z m)))
      (volume.restrict (Set.Ico 0 E_max)) := by
    refine Continuous.comp_aestronglyMeasurable Real.continuous_exp ?_
    refine AEStronglyMeasurable.neg ?_
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦ (hμ_meas m).mul_const (z m)
  refine hs_int.mul_bdd (c := Real.exp K) hmeas_sum ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with E hE
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  calc
    -(∑ m : Fin n_mat, μ m E * z m) ≤ |∑ m : Fin n_mat, μ m E * z m| := neg_le_abs _
    _ ≤ ∑ m : Fin n_mat, |μ m E * z m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ K := Finset.sum_le_sum fun m _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM m E hE) (abs_nonneg _)

/-- Fréchet differentiability of the bin-sinogram component $z \mapsto \Phi_b(z)$ when $s_b$ is
integrable and the attenuation spectra $\mu_m$ are measurable and bounded on $[0, E_{\max})$. -/
theorem hasFDerivAt_binSinogram {n_mat n_bin : ℕ} {E_max : ℝ} {s : Fin n_bin → ℝ → ℝ}
    {μ : Fin n_mat → ℝ → ℝ} (z : Fin n_mat → ℝ) (b : Fin n_bin)
    (hs_int : IntegrableOn (s b) (Set.Ico 0 E_max))
    (hμ_meas : ∀ m : Fin n_mat, AEStronglyMeasurable (μ m) (volume.restrict (Set.Ico 0 E_max)))
    (hμ_bdd : ∀ m : Fin n_mat, ∃ M : ℝ, ∀ E ∈ Set.Ico 0 E_max, |μ m E| ≤ M) :
    HasFDerivAt (fun w ↦ binSinogram E_max s μ w b)
      (∑ m : Fin n_mat,
        (-(∫ E in Set.Ico 0 E_max,
            s b E * μ m E * Real.exp (-(∑ m' : Fin n_mat, μ m' E * z m')))) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin n_mat) (φ := fun _ ↦ ℝ) m)
      z := by
  choose M hM using hμ_bdd
  let M' : Fin n_mat → ℝ := fun m ↦ max (M m) 0
  have hM' : ∀ m, ∀ E ∈ Set.Ico 0 E_max, |μ m E| ≤ M' m := fun m E hE ↦
    le_trans (hM m E hE) (le_max_left _ _)
  let C : ℝ := ∑ m : Fin n_mat, M' m
  let K : ℝ := ∑ m : Fin n_mat, M' m * (‖z‖ + 1)
  let F : (Fin n_mat → ℝ) → ℝ → ℝ :=
    fun w E ↦ s b E * Real.exp (-(∑ m : Fin n_mat, μ m E * w m))
  let F' : ℝ → (Fin n_mat → ℝ) →L[ℝ] ℝ := fun E ↦
    ∑ m : Fin n_mat, (-(s b E * μ m E * Real.exp (-(∑ m' : Fin n_mat, μ m' E * z m')))) •
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin n_mat) (φ := fun _ ↦ ℝ) m
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) (volume.restrict (Set.Ico 0 E_max)) :=
    Eventually.of_forall fun w ↦ (integrableOn_binSinogram w hs_int hμ_meas
      fun m ↦ ⟨M m, hM m⟩).aestronglyMeasurable
  have hF_int : Integrable (F z) (volume.restrict (Set.Ico 0 E_max)) :=
    integrableOn_binSinogram z hs_int hμ_meas fun m ↦ ⟨M m, hM m⟩
  have hF'_meas_term : ∀ m : Fin n_mat, AEStronglyMeasurable
      (fun E ↦ (-(s b E * μ m E * Real.exp (-(∑ m' : Fin n_mat, μ m' E * z m')))) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin n_mat) (φ := fun _ ↦ ℝ) m)
      (volume.restrict (Set.Ico 0 E_max)) := fun m ↦ by
    have hcoeff : AEStronglyMeasurable
        (fun E ↦ -(s b E * μ m E * Real.exp (-(∑ m' : Fin n_mat, μ m' E * z m'))))
        (volume.restrict (Set.Ico 0 E_max)) := by
      refine AEStronglyMeasurable.neg ?_
      have h1 := hs_int.aestronglyMeasurable.mul (hμ_meas m)
      have h2 : AEStronglyMeasurable
          (fun E ↦ Real.exp (-(∑ m' : Fin n_mat, μ m' E * z m')))
          (volume.restrict (Set.Ico 0 E_max)) :=
        Real.continuous_exp.comp_aestronglyMeasurable <| AEStronglyMeasurable.neg <|
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun m' _ ↦
            (hμ_meas m').mul_const (z m')
      exact h1.mul h2
    exact hcoeff.smul_const _
  have hF'_meas : AEStronglyMeasurable F' (volume.restrict (Set.Ico 0 E_max)) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ ↦ hF'_meas_term m
  have hbound_int : Integrable (fun E ↦ |s b E| * (Real.exp K * C))
      (volume.restrict (Set.Ico 0 E_max)) :=
    hs_int.norm.mul_const (Real.exp K * C)
  have hderiv_pt : ∀ E : ℝ, ∀ w : Fin n_mat → ℝ, HasFDerivAt (fun u ↦ F u E)
      (∑ m : Fin n_mat, (-(s b E * μ m E * Real.exp (-(∑ m' : Fin n_mat, μ m' E * w m')))) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin n_mat) (φ := fun _ ↦ ℝ) m)
      w := fun E w ↦ by
    let lin : (Fin n_mat → ℝ) →L[ℝ] ℝ :=
      ∑ m : Fin n_mat, (-(μ m E)) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin n_mat) (φ := fun _ ↦ ℝ) m
    have hlin : (fun u : Fin n_mat → ℝ ↦ -(∑ m : Fin n_mat, μ m E * u m)) = fun u ↦ lin u := by
      ext u
      simp [lin, sum_apply, Finset.sum_neg_distrib]
    have hlin_deriv : HasFDerivAt (fun u ↦ -(∑ m : Fin n_mat, μ m E * u m)) lin w := by
      rw [hlin]; exact lin.hasFDerivAt
    have hexp : HasFDerivAt (fun u ↦ Real.exp (-(∑ m : Fin n_mat, μ m E * u m)))
        (Real.exp (-(∑ m : Fin n_mat, μ m E * w m)) • lin) w :=
      (Real.hasDerivAt_exp _).comp_hasFDerivAt w hlin_deriv
    have hF_deriv := hexp.const_mul (s b E)
    convert hF_deriv using 1
    ext h
    simp only [neg_smul, Finset.sum_neg_distrib, neg_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, smul_neg, Finset.mul_sum, neg_inj, lin]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hlip : ∀ᵐ E ∂(volume.restrict (Set.Ico 0 E_max)),
      LipschitzOnWith (Real.nnabs (|s b E| * (Real.exp K * C))) (fun w ↦ F w E)
        (Metric.ball z 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with E hE
    rw [lipschitzOnWith_iff_norm_sub_le]
    have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun m _ ↦ le_max_right _ _
    have hbound_nonneg : 0 ≤ |s b E| * (Real.exp K * C) := by positivity
    rw [Real.coe_nnabs, abs_of_nonneg hbound_nonneg]
    intro w₁ hw₁ w₂ hw₂
    have hsub := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w ↦ F w E) (C := |s b E| * (Real.exp K * C))
      (fun w _ ↦ (hderiv_pt E w).hasFDerivWithinAt)
      (fun w hw ↦ by
        rw [ContinuousLinearMap.opNorm_le_iff hbound_nonneg]
        intro v
        have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
          calc
            ‖w‖ = ‖(w - z) + z‖ := by simp
            _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
            _ ≤ 1 + ‖z‖ := by linarith [Metric.mem_ball.1 hw, dist_eq_norm w z]
            _ = ‖z‖ + 1 := add_comm _ _
        have hexp_le : Real.exp (-(∑ m' : Fin n_mat, μ m' E * w m')) ≤ Real.exp K := by
          refine Real.exp_le_exp.mpr ?_
          calc
            -(∑ m' : Fin n_mat, μ m' E * w m') ≤ |∑ m' : Fin n_mat, μ m' E * w m'| :=
              neg_le_abs _
            _ ≤ ∑ m' : Fin n_mat, |μ m' E * w m'| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ K := Finset.sum_le_sum fun m' _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (hM' m' E hE) ((norm_le_pi_norm w m').trans hw_norm)
                (abs_nonneg _) (le_max_right _ _)
        simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          Real.norm_eq_abs]
        calc
          |∑ m : Fin n_mat,
              -(s b E * μ m E * Real.exp (-(∑ m' : Fin n_mat, μ m' E * w m'))) * v m|
              ≤ ∑ m : Fin n_mat,
                  |-(s b E * μ m E * Real.exp (-(∑ m' : Fin n_mat, μ m' E * w m'))) * v m| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m : Fin n_mat, |s b E| * (Real.exp K * M' m) * ‖v‖ := by
                refine Finset.sum_le_sum fun m _ ↦ ?_
                rw [abs_mul, abs_neg, abs_mul, abs_mul,
                  abs_of_pos (Real.exp_pos _)]
                have h1 : |s b E| * |μ m E| * Real.exp (-(∑ m' : Fin n_mat, μ m' E * w m')) ≤
                    |s b E| * (Real.exp K * M' m) := by
                  rw [mul_assoc, mul_comm (Real.exp K) (M' m)]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul (hM' m E hE) hexp_le (Real.exp_pos _).le (le_max_right _ _))
                    (abs_nonneg _)
                exact mul_le_mul h1 (norm_le_pi_norm v m) (abs_nonneg _)
                  (mul_nonneg (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (le_max_right _ _)))
          _ = |s b E| * (Real.exp K * C) * ‖v‖ := by
                simp only [C, Finset.mul_sum, Finset.sum_mul])
      (convex_ball z 1) hw₂ hw₁
    simpa [norm_sub_rev] using hsub
  have hmain := (hasFDerivAt_integral_of_dominated_loc_of_lip
    (Metric.ball_mem_nhds z one_pos) hF_meas hF_int hF'_meas hlip hbound_int
    (Eventually.of_forall fun E ↦ hderiv_pt E z)).2
  have hsum_int :
      (∫ E in Set.Ico 0 E_max, F' E) = ∑ m : Fin n_mat,
        (-(∫ E in Set.Ico 0 E_max,
            s b E * μ m E * Real.exp (-(∑ m' : Fin n_mat, μ m' E * z m')))) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin n_mat) (φ := fun _ ↦ ℝ) m := by
    have hterm_int : ∀ m : Fin n_mat, Integrable
        (fun E ↦ (-(s b E * μ m E * Real.exp (-(∑ m' : Fin n_mat, μ m' E * z m')))) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin n_mat) (φ := fun _ ↦ ℝ) m)
        (volume.restrict (Set.Ico 0 E_max)) := fun m ↦ by
      refine Integrable.smul_const ?_ _
      refine Integrable.neg ?_
      have hint_mul : Integrable (fun E ↦ s b E * μ m E *
          Real.exp (-(∑ m' : Fin n_mat, μ m' E * z m')))
          (volume.restrict (Set.Ico 0 E_max)) := by
        have hbase := Integrable.mul_bdd (c := M' m) (integrableOn_binSinogram z hs_int hμ_meas
          fun m' ↦ ⟨M m', hM m'⟩) (hμ_meas m) <| by
          filter_upwards [ae_restrict_mem measurableSet_Ico] with E hE
          exact (hM m E hE).trans (le_max_left _ _)
        refine IntegrableOn.congr_fun hbase ?_ measurableSet_Ico
        intro E _; dsimp only; ring
      exact hint_mul
    rw [integral_finsetSum Finset.univ fun m _ ↦ hterm_int m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_smul_const, integral_neg]
  have hmain' :
      HasFDerivAt (fun w ↦ binSinogram E_max s μ w b) (∫ E in Set.Ico 0 E_max, F' E) z := by
    simpa only [F, binSinogram_apply] using hmain
  rwa [hsum_int] at hmain'

/-- Fréchet derivative of $-\ln \Phi_b(z)$ expressed via the Jacobian entries
`negLogBinSinogramJac`. -/
theorem hasFDerivAt_negLogBinSinogram {n_mat n_bin : ℕ} {E_max : ℝ} {s : Fin n_bin → ℝ → ℝ}
    {μ : Fin n_mat → ℝ → ℝ} (z : Fin n_mat → ℝ) (b : Fin n_bin)
    (hs_nonneg : ∀ E ∈ Set.Ico 0 E_max, 0 ≤ s b E)
    (hs_int : IntegrableOn (s b) (Set.Ico 0 E_max))
    (hs_ne : (∫ E in Set.Ico 0 E_max, s b E) ≠ 0)
    (hμ_meas : ∀ m : Fin n_mat, AEStronglyMeasurable (μ m) (volume.restrict (Set.Ico 0 E_max)))
    (hμ_bdd : ∀ m : Fin n_mat, ∃ M : ℝ, ∀ E ∈ Set.Ico 0 E_max, |μ m E| ≤ M) :
    HasFDerivAt (fun w ↦ -Real.log (binSinogram E_max s μ w b))
      (∑ m : Fin n_mat, negLogBinSinogramJac E_max s μ z b m •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin n_mat) (φ := fun _ ↦ ℝ) m)
      z := by
  have hΦ_pos : 0 < binSinogram E_max s μ z b :=
    binSinogram_pos hs_nonneg hs_ne (integrableOn_binSinogram z hs_int hμ_meas hμ_bdd)
  have hΦ_deriv := hasFDerivAt_binSinogram z b hs_int hμ_meas hμ_bdd
  have hlog := (Real.hasDerivAt_log hΦ_pos.ne').comp_hasFDerivAt z hΦ_deriv
  have hneg : HasFDerivAt (fun w ↦ -Real.log (binSinogram E_max s μ w b))
      (-((binSinogram E_max s μ z b)⁻¹ • ∑ m : Fin n_mat,
        (-(∫ E in Set.Ico 0 E_max,
            s b E * μ m E * Real.exp (-(∑ m' : Fin n_mat, μ m' E * z m')))) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin n_mat) (φ := fun _ ↦ ℝ) m))
      z := hlog.neg
  refine hneg.congr_fderiv ?_
  ext h
  simp only [neg_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    negLogBinSinogramJac_apply, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

end ForwardModelFacts

/-! ### Photoelectric Shell Spectra, Spectral Intervals, and Bin-Reading Map $\Psi$ -/

section SpectralModelDefs

/-- Photoelectric K/L/M-shell attenuation spectrum:
$\mu_m(E) = E^{-c}\bigl(a_m^{(K)}\mathbf{1}_{\ge E_m^{(K)}}(E) +
a_m^{(L)}\mathbf{1}_{\ge E_m^{(L)}}(E) + a_m^{(M)}\mathbf{1}_{\ge E_m^{(M)}}(E)\bigr)$. -/
def shellAttenuation {n_mat : ℕ} (c : ℝ) (EK EL EM aK aL aM : Fin n_mat → ℝ)
    (m : Fin n_mat) (E : ℝ) : ℝ :=
  E ^ (-c) *
    (aK m * (Set.Ici (EK m)).indicator (fun _ ↦ (1 : ℝ)) E +
     aL m * (Set.Ici (EL m)).indicator (fun _ ↦ (1 : ℝ)) E +
     aM m * (Set.Ici (EM m)).indicator (fun _ ↦ (1 : ℝ)) E)

/-- Function-level unfolding of `shellAttenuation`. -/
lemma shellAttenuation_def {n_mat : ℕ} (c : ℝ) (EK EL EM aK aL aM : Fin n_mat → ℝ)
    (m : Fin n_mat) :
    shellAttenuation c EK EL EM aK aL aM m = fun E ↦
      E ^ (-c) *
        (aK m * (Set.Ici (EK m)).indicator (fun _ ↦ (1 : ℝ)) E +
         aL m * (Set.Ici (EL m)).indicator (fun _ ↦ (1 : ℝ)) E +
         aM m * (Set.Ici (EM m)).indicator (fun _ ↦ (1 : ℝ)) E) := by
  unfold shellAttenuation; rfl

/-- Pointwise evaluation of `shellAttenuation`. -/
@[simp] lemma shellAttenuation_apply {n_mat : ℕ} (c : ℝ) (EK EL EM aK aL aM : Fin n_mat → ℝ)
    (m : Fin n_mat) (E : ℝ) :
    shellAttenuation c EK EL EM aK aL aM m E =
      E ^ (-c) *
        (aK m * (Set.Ici (EK m)).indicator (fun _ ↦ (1 : ℝ)) E +
         aL m * (Set.Ici (EL m)).indicator (fun _ ↦ (1 : ℝ)) E +
         aM m * (Set.Ici (EM m)).indicator (fun _ ↦ (1 : ℝ)) E) := by
  unfold shellAttenuation; rfl

/-- The $i$-th half-open spectral interval $I_i = [E_i, E_{i+1})$ associated with an ordered grid
$E : \mathrm{Fin}(n_{\mathrm{spec}} + 1) \to \mathbb{R}$. -/
def spectralInterval {n_spec : ℕ} (E : Fin (n_spec + 1) → ℝ) (i : Fin n_spec) : Set ℝ :=
  Set.Ico (E i.castSucc) (E i.succ)

/-- Function-level unfolding of `spectralInterval`. -/
lemma spectralInterval_def {n_spec : ℕ} (E : Fin (n_spec + 1) → ℝ) :
    spectralInterval E = fun i : Fin n_spec ↦ Set.Ico (E i.castSucc) (E i.succ) := by
  unfold spectralInterval; rfl

/-- Membership characterization for `spectralInterval`. -/
@[simp] lemma mem_spectralInterval {n_spec : ℕ} (E : Fin (n_spec + 1) → ℝ)
    (i : Fin n_spec) {x : ℝ} :
    x ∈ spectralInterval E i ↔ E i.castSucc ≤ x ∧ x < E i.succ := by
  unfold spectralInterval; rfl

/-- Every `spectralInterval` is measurable. -/
lemma measurableSet_spectralInterval {n_spec : ℕ} (E : Fin (n_spec + 1) → ℝ) (i : Fin n_spec) :
    MeasurableSet (spectralInterval E i) := by
  unfold spectralInterval; exact measurableSet_Ico

/-- The material-energy matrix $A \in \mathbb{R}^{n_{\mathrm{spec}} \times n_{\mathrm{mat}}}$
induced by K/L/M shell energies and absorption factors on a spectral grid $E$. -/
def materialEnergyMatrixOfShells {n_spec n_mat : ℕ} (EK EL EM aK aL aM : Fin n_mat → ℝ)
    (E : Fin (n_spec + 1) → ℝ) : Matrix (Fin n_spec) (Fin n_mat) ℝ :=
  fun i m ↦
    (if EK m ≤ E i.castSucc then aK m else 0) +
    (if EL m ≤ E i.castSucc then aL m else 0) +
    (if EM m ≤ E i.castSucc then aM m else 0)

/-- Function-level unfolding of `materialEnergyMatrixOfShells`. -/
lemma materialEnergyMatrixOfShells_def {n_spec n_mat : ℕ} (EK EL EM aK aL aM : Fin n_mat → ℝ)
    (E : Fin (n_spec + 1) → ℝ) :
    materialEnergyMatrixOfShells EK EL EM aK aL aM E = fun i m ↦
      (if EK m ≤ E i.castSucc then aK m else 0) +
      (if EL m ≤ E i.castSucc then aL m else 0) +
      (if EM m ≤ E i.castSucc then aM m else 0) := by
  unfold materialEnergyMatrixOfShells; rfl

/-- Pointwise evaluation of `materialEnergyMatrixOfShells`. -/
@[simp] lemma materialEnergyMatrixOfShells_apply {n_spec n_mat : ℕ}
    (EK EL EM aK aL aM : Fin n_mat → ℝ) (E : Fin (n_spec + 1) → ℝ)
    (i : Fin n_spec) (m : Fin n_mat) :
    materialEnergyMatrixOfShells EK EL EM aK aL aM E i m =
      (if EK m ≤ E i.castSucc then aK m else 0) +
      (if EL m ≤ E i.castSucc then aL m else 0) +
      (if EM m ≤ E i.castSucc then aM m else 0) := by
  unfold materialEnergyMatrixOfShells; rfl

/-- Piecewise attenuation spectrum:
$\mu_m(E) = E^{-c} \sum_{i} A_{i, m} \mathbf{1}_{I_i}(E)$. -/
def piecewiseAttenuation {n_spec n_mat : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (A : Matrix (Fin n_spec) (Fin n_mat) ℝ) (m : Fin n_mat) (x : ℝ) : ℝ :=
  x ^ (-c) * ∑ i : Fin n_spec, A i m * (spectralInterval E i).indicator (fun _ ↦ (1 : ℝ)) x

/-- Function-level unfolding of `piecewiseAttenuation`. -/
lemma piecewiseAttenuation_def {n_spec n_mat : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (A : Matrix (Fin n_spec) (Fin n_mat) ℝ) (m : Fin n_mat) :
    piecewiseAttenuation c E A m = fun x ↦
      x ^ (-c) * ∑ i : Fin n_spec,
        A i m * (spectralInterval E i).indicator (fun _ ↦ (1 : ℝ)) x := by
  unfold piecewiseAttenuation; rfl

/-- Pointwise evaluation of `piecewiseAttenuation`. -/
@[simp] lemma piecewiseAttenuation_apply {n_spec n_mat : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (A : Matrix (Fin n_spec) (Fin n_mat) ℝ) (m : Fin n_mat) (x : ℝ) :
    piecewiseAttenuation c E A m x =
      x ^ (-c) * ∑ i : Fin n_spec,
        A i m * (spectralInterval E i).indicator (fun _ ↦ (1 : ℝ)) x := by
  unfold piecewiseAttenuation; rfl

/-- The nonlinear bin-reading function $\Psi : \mathbb{R}^{n_{\mathrm{spec}}} \to
\mathbb{R}^{n_{\mathrm{bin}}}$:
$\Psi_b(v) = \sum_{i} \int_{I_i} s_b(E)\,\exp(-E^{-c} v_i)\,dE$. -/
def binReading {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (v : Fin n_spec → ℝ) (b : Fin n_bin) : ℝ :=
  ∑ i : Fin n_spec, ∫ x in spectralInterval E i, s b x * Real.exp (-x ^ (-c) * v i)

/-- Function-level unfolding of `binReading`. -/
lemma binReading_def {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) :
    binReading c E s = fun v b ↦
      ∑ i : Fin n_spec, ∫ x in spectralInterval E i, s b x * Real.exp (-x ^ (-c) * v i) := by
  unfold binReading; rfl

/-- Pointwise evaluation of `binReading`. -/
@[simp] lemma binReading_apply {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (v : Fin n_spec → ℝ) (b : Fin n_bin) :
    binReading c E s v b =
      ∑ i : Fin n_spec, ∫ x in spectralInterval E i, s b x * Real.exp (-x ^ (-c) * v i) := by
  unfold binReading; rfl

/-- Compton-extended bin-reading function incorporating an additional energy-independent Compton
variable $v_{\mathrm{C}}$ via the overall multiplicative factor $\exp(-v_{\mathrm{C}})$. -/
def comptonBinReading {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (v : Fin n_spec → ℝ) (vCompton : ℝ) (b : Fin n_bin) : ℝ :=
  Real.exp (-vCompton) * binReading c E s v b

/-- Function-level unfolding of `comptonBinReading`. -/
lemma comptonBinReading_def {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) :
    comptonBinReading c E s = fun v vCompton b ↦
      Real.exp (-vCompton) * binReading c E s v b := by
  unfold comptonBinReading; rfl

/-- Pointwise evaluation of `comptonBinReading`. -/
@[simp] lemma comptonBinReading_apply {n_spec n_bin : ℕ} (c : ℝ) (E : Fin (n_spec + 1) → ℝ)
    (s : Fin n_bin → ℝ → ℝ) (v : Fin n_spec → ℝ) (vCompton : ℝ) (b : Fin n_bin) :
    comptonBinReading c E s v vCompton b = Real.exp (-vCompton) * binReading c E s v b := by
  unfold comptonBinReading; rfl

/-- The spectral absorption function $f_{E_i}(x) = \sum_{m} A_{i,m} f_m(x)$ on $\mathbb{R}^2$. -/
def spectralAbsorption {n_spec n_mat : ℕ} (A : Matrix (Fin n_spec) (Fin n_mat) ℝ)
    (f : Fin n_mat → ℝ × ℝ → ℝ) (i : Fin n_spec) (x : ℝ × ℝ) : ℝ :=
  ∑ m : Fin n_mat, A i m * f m x

/-- Function-level unfolding of `spectralAbsorption`. -/
lemma spectralAbsorption_def {n_spec n_mat : ℕ} (A : Matrix (Fin n_spec) (Fin n_mat) ℝ)
    (f : Fin n_mat → ℝ × ℝ → ℝ) :
    spectralAbsorption A f = fun i x ↦ ∑ m : Fin n_mat, A i m * f m x := by
  unfold spectralAbsorption; rfl

/-- Pointwise evaluation of `spectralAbsorption`. -/
@[simp] lemma spectralAbsorption_apply {n_spec n_mat : ℕ} (A : Matrix (Fin n_spec) (Fin n_mat) ℝ)
    (f : Fin n_mat → ℝ × ℝ → ℝ) (i : Fin n_spec) (x : ℝ × ℝ) :
    spectralAbsorption A f i x = ∑ m : Fin n_mat, A i m * f m x := by
  unfold spectralAbsorption; rfl

end SpectralModelDefs

section SpectralIntervalFacts

/-- For an increasing spectral grid $E$, the intervals $I_i = [E_i, E_{i+1})$ are pairwise
disjoint. -/
theorem pairwise_disjoint_spectralInterval {n_spec : ℕ} {E : Fin (n_spec + 1) → ℝ}
    (hE : Monotone E) :
    (Set.univ : Set (Fin n_spec)).Pairwise fun i j ↦
      Disjoint (spectralInterval E i) (spectralInterval E j) := by
  intro i _ j _ hij
  rw [Set.disjoint_iff]
  intro x ⟨hxi, hxj⟩
  simp only [mem_spectralInterval] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hsucc : i.succ ≤ j.castSucc := Nat.succ_le_of_lt (Fin.lt_def.1 hlt)
    exact not_lt_of_ge hxj.1 (lt_of_lt_of_le hxi.2 (hE hsucc))
  · have hsucc : j.succ ≤ i.castSucc := Nat.succ_le_of_lt (Fin.lt_def.1 hlt)
    exact not_lt_of_ge hxi.1 (lt_of_lt_of_le hxj.2 (hE hsucc))

/-- On any monotone grid $E$, the union $\bigcup_{i} I_i$ equals $[E_0, E_{n_{\mathrm{spec}}})$.
-/
theorem biUnion_spectralInterval {n_spec : ℕ} {E : Fin (n_spec + 1) → ℝ} (hE : Monotone E) :
    (⋃ i : Fin n_spec, spectralInterval E i) = Set.Ico (E 0) (E (Fin.last n_spec)) := by
  ext x
  simp only [Set.mem_iUnion, mem_spectralInterval, Set.mem_Ico]
  constructor
  · rintro ⟨i, hlo, hhi⟩
    exact ⟨(hE (Fin.zero_le _)).trans hlo, lt_of_lt_of_le hhi (hE (Fin.le_last _))⟩
  · intro ⟨hxlo, hxhi⟩
    induction n_spec with
    | zero => exact absurd (lt_of_le_of_lt hxlo hxhi) (lt_irrefl _)
    | succ k ih =>
        have hxlo' : E 0 ≤ x := hxlo
        by_cases hlast : E (Fin.castSucc (Fin.last k)) ≤ x
        · exact ⟨Fin.last k, hlast, hxhi⟩
        · have hlt : x < E (Fin.castSucc (Fin.last k)) := lt_of_not_ge hlast
          have hE' : Monotone (E ∘ Fin.castSucc) :=
            hE.comp Fin.strictMono_castSucc.monotone
          obtain ⟨i, hi1, hi2⟩ := ih hE' hxlo' (by simpa [Fin.last] using hlt)
          exact ⟨i.castSucc, hi1, hi2⟩

/-- The sub-edge interval $[0, E_0)$ is disjoint from every spectral interval $I_i$. -/
theorem disjoint_Ico_zero_spectralInterval {n_spec : ℕ} {E : Fin (n_spec + 1) → ℝ}
    (hE : Monotone E) (i : Fin n_spec) :
    Disjoint (Set.Ico 0 (E 0)) (spectralInterval E i) := by
  rw [Set.disjoint_iff]
  intro x ⟨hx0, hxi⟩
  rw [mem_spectralInterval] at hxi
  exact not_lt_of_ge ((hE (Fin.zero_le _)).trans hxi.1) hx0.2

/-- Partition of $[0, E_{\max})$ into $[0, E_0)$ and $\bigcup_i I_i$ when $0 \le E_0$. -/
theorem Ico_zero_eq_Ico_union_biUnion {n_spec : ℕ} {E : Fin (n_spec + 1) → ℝ}
    (hE : Monotone E) (hE0 : 0 ≤ E 0) :
    Set.Ico 0 (E (Fin.last n_spec)) =
      Set.Ico 0 (E 0) ∪ ⋃ i : Fin n_spec, spectralInterval E i := by
  rw [biUnion_spectralInterval hE]
  ext x
  simp only [Set.mem_union, Set.mem_Ico]
  constructor
  · intro ⟨hx0, hxmax⟩
    rcases lt_or_ge x (E 0) with h | h
    · exact Or.inl ⟨hx0, h⟩
    · exact Or.inr ⟨h, hxmax⟩
  · rintro (⟨hx0, hxE0⟩ | ⟨hxE0, hxmax⟩)
    · exact ⟨hx0, lt_of_lt_of_le hxE0 (hE (Fin.zero_le _))⟩
    · exact ⟨hE0.trans hxE0, hxmax⟩

/-- Value of `piecewiseAttenuation` strictly below $E_0$. -/
theorem piecewiseAttenuation_eq_zero_of_lt {n_spec n_mat : ℕ} (c : ℝ)
    {E : Fin (n_spec + 1) → ℝ} (hE : Monotone E) (A : Matrix (Fin n_spec) (Fin n_mat) ℝ)
    (m : Fin n_mat) {x : ℝ} (hx : x < E 0) :
    piecewiseAttenuation c E A m x = 0 := by
  have hzero : ∀ i : Fin n_spec, x ∉ spectralInterval E i := fun i hxi ↦ by
    rw [mem_spectralInterval] at hxi
    exact not_lt_of_ge ((hE (Fin.zero_le _)).trans hxi.1) hx
  simp [piecewiseAttenuation_apply, Set.indicator_of_notMem, hzero]

/-- On the $i$-th spectral interval $I_i$, `piecewiseAttenuation` evaluates to $x^{-c} A_{i, m}$. -/
theorem piecewiseAttenuation_eq_on_spectralInterval {n_spec n_mat : ℕ} (c : ℝ)
    {E : Fin (n_spec + 1) → ℝ} (hE : Monotone E) (A : Matrix (Fin n_spec) (Fin n_mat) ℝ)
    (m : Fin n_mat) {i : Fin n_spec} {x : ℝ} (hx : x ∈ spectralInterval E i) :
    piecewiseAttenuation c E A m x = x ^ (-c) * A i m := by
  rw [piecewiseAttenuation_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_of_mem hx]
  · intro j _ hji
    have hnot : x ∉ spectralInterval E j :=
      Set.disjoint_left.1 (pairwise_disjoint_spectralInterval hE (Set.mem_univ i)
        (Set.mem_univ j) hji.symm) hx
    simp [Set.indicator_of_notMem hnot]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Equivalence of the K/L/M shell attenuation spectrum and its spectral-interval rewrite on
$[0, E_{\max})$ when $E$ enumerates all binding energies below $E_{\max}$ in increasing order. -/
theorem shellAttenuation_eq_piecewiseAttenuation {n_spec n_mat : ℕ} (c : ℝ)
    (EK EL EM aK aL aM : Fin n_mat → ℝ) {E : Fin (n_spec + 1) → ℝ} (hE : StrictMono E)
    (hE_pos : 0 ≤ E 0)
    (hcover : ∀ m : Fin n_mat,
      (EK m < E (Fin.last n_spec) → ∃ i : Fin n_spec, EK m = E i.castSucc) ∧
      (EL m < E (Fin.last n_spec) → ∃ i : Fin n_spec, EL m = E i.castSucc) ∧
      (EM m < E (Fin.last n_spec) → ∃ i : Fin n_spec, EM m = E i.castSucc))
    (m : Fin n_mat) {x : ℝ} (hx : x ∈ Set.Ico 0 (E (Fin.last n_spec))) :
    shellAttenuation c EK EL EM aK aL aM m x =
      piecewiseAttenuation c E (materialEnergyMatrixOfShells EK EL EM aK aL aM E) m x := by
  have hE_mono : Monotone E := hE.monotone
  rw [Ico_zero_eq_Ico_union_biUnion hE_mono hE_pos] at hx
  have aux : ∀ (e : ℝ) (he : e < E (Fin.last n_spec) → ∃ i : Fin n_spec, e = E i.castSucc)
      {i : Fin n_spec} (hxi : x ∈ spectralInterval E i),
      (e ≤ x ↔ e ≤ E i.castSucc) := by
    intro e he i hxi
    rw [mem_spectralInterval] at hxi
    constructor
    · intro hex
      by_contra hlt
      push Not at hlt
      have hemax : e < E (Fin.last n_spec) :=
        lt_of_le_of_lt hex (lt_of_lt_of_le hxi.2 (hE_mono (Fin.le_last _)))
      obtain ⟨j, rfl⟩ := he hemax
      have hj_gt : i.castSucc < j.castSucc := hE.lt_iff_lt.1 hlt
      have hj_ge : i.succ ≤ j.castSucc :=
        Nat.succ_le_of_lt (Fin.castSucc_lt_castSucc_iff.1 hj_gt)
      linarith [hE_mono hj_ge, hxi.2]
    · exact fun h ↦ h.trans hxi.1
  rcases hx with ⟨_, hxlt⟩ | hxU
  · have hlt_all : ∀ (e : ℝ),
        (e < E (Fin.last n_spec) → ∃ i : Fin n_spec, e = E i.castSucc) → ¬ e ≤ x := by
      intro e he hex
      have hemax : e < E (Fin.last n_spec) :=
        hex.trans_lt (hxlt.trans_le (hE_mono (Fin.zero_le _)))
      obtain ⟨j, rfl⟩ := he hemax
      exact not_lt_of_ge ((hE_mono (Fin.zero_le _)).trans hex) hxlt
    rw [piecewiseAttenuation_eq_zero_of_lt c hE_mono _ m hxlt, shellAttenuation_apply]
    simp [Set.indicator_of_notMem, hlt_all (EK m) (hcover m).1,
      hlt_all (EL m) (hcover m).2.1, hlt_all (EM m) (hcover m).2.2]
  · obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hxU
    rw [piecewiseAttenuation_eq_on_spectralInterval c hE_mono _ m hxi, shellAttenuation_apply]
    congr 1
    simp only [materialEnergyMatrixOfShells_apply, Set.indicator_apply, Set.mem_Ici, mul_ite,
      mul_one, mul_zero]
    rw [if_congr (aux (EK m) (hcover m).1 hxi) rfl rfl,
        if_congr (aux (EL m) (hcover m).2.1 hxi) rfl rfl,
        if_congr (aux (EM m) (hcover m).2.2 hxi) rfl rfl]

/-- Under ordered shell energies $E_m^{(L)} \le E_m^{(M)}$ and $E_m^{(K)} \le E_i$,
the entry $A_{i, m}$ belongs to $\{a_m^{(K)}, a_m^{(K)} + a_m^{(L)},
a_m^{(K)} + a_m^{(L)} + a_m^{(M)}\}$. -/
theorem materialEnergyMatrixOfShells_mem_ordered {n_spec n_mat : ℕ}
    (EK EL EM aK aL aM : Fin n_mat → ℝ) (E : Fin (n_spec + 1) → ℝ)
    {i : Fin n_spec} {m : Fin n_mat}
    (hLM : EL m ≤ EM m) (hK_le : EK m ≤ E i.castSucc) :
    materialEnergyMatrixOfShells EK EL EM aK aL aM E i m ∈
      ({aK m, aK m + aL m, aK m + aL m + aM m} : Set ℝ) := by
  simp only [materialEnergyMatrixOfShells_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hL : EL m ≤ E i.castSucc
  · by_cases hM : EM m ≤ E i.castSucc
    · right; right; simp [hK_le, hL, hM, add_assoc]
    · right; left; simp [hK_le, hL, hM]
  · have hM : ¬ EM m ≤ E i.castSucc := fun h ↦ hL (hLM.trans h)
    left; simp [hK_le, hL, hM]

end SpectralIntervalFacts

/-! ### Spectral Interval Decomposition, Approach 1 = Approach 2, and Interval Helpers -/

section SpectralDecompositionAndHelpers

/-- On $[E_i, E_{i+1})$ with $0 < E_0$ and $0 < c$, the inverse power $x^{-c}$ is bounded above
by $E_i^{-c}$ and below by $E_{i+1}^{-c}$. -/
theorem exp_neg_rpow_bounds_on_spectralInterval {n_spec : ℕ} {c : ℝ} (hc : 0 < c)
    {E : Fin (n_spec + 1) → ℝ} (hE : StrictMono E) (hE_pos : 0 < E 0) (i : Fin n_spec)
    {x : ℝ} (hx : x ∈ spectralInterval E i) :
    0 < x ∧ E i.succ ^ (-c) ≤ x ^ (-c) ∧ x ^ (-c) ≤ E i.castSucc ^ (-c) := by
  rw [mem_spectralInterval] at hx
  have hEi_pos : 0 < E i.castSucc := lt_of_lt_of_le hE_pos (hE.monotone (Fin.zero_le _))
  have hx_pos : 0 < x := lt_of_lt_of_le hEi_pos hx.1
  refine ⟨hx_pos, ?_, ?_⟩
  · exact Real.rpow_le_rpow_of_nonpos hx_pos hx.2.le (by linarith)
  · exact Real.rpow_le_rpow_of_nonpos hEi_pos hx.1 (by linarith)

/-- Exponential integrand $g(x) \exp(-x^{-c} t)$ is integrable on `spectralInterval E i` whenever
$g$ is integrable on `spectralInterval E i` and $0 < E_0$. -/
theorem integrableOn_spectralInterval_mul_exp {n_spec : ℕ} (c t : ℝ)
    {E : Fin (n_spec + 1) → ℝ} (hE : StrictMono E) (hE_pos : 0 < E 0) (i : Fin n_spec)
    {g : ℝ → ℝ} (hg : IntegrableOn g (spectralInterval E i)) :
    IntegrableOn (fun x ↦ g x * Real.exp (-x ^ (-c) * t)) (spectralInterval E i) := by
  rw [spectralInterval_def] at hg ⊢
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-x ^ (-c) * t))
      (Set.Icc (E i.castSucc) (E i.succ)) := by
    refine Real.continuous_exp.comp_continuousOn
      (ContinuousOn.mul (ContinuousOn.neg ?_) continuousOn_const)
    exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (lt_of_lt_of_le hE_pos ((hE.monotone (Fin.zero_le _)).trans hx.1)).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-x ^ (-c) * t))
      (volume.restrict (Set.Ico (E i.castSucc) (E i.succ))) :=
    (hcont.mono Set.Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico
  refine Integrable.mul_bdd (c := M) hg hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact hM x (Set.Ico_subset_Icc_self hx)

/-- Weighted exponential integrand $g(x) x^{p} \exp(-x^{-c} t)$ is integrable on
`spectralInterval E i` whenever $g$ is integrable on `spectralInterval E i` and $0 < E_0$. -/
theorem integrableOn_spectralInterval_mul_rpow_mul_exp {n_spec : ℕ} (c p t : ℝ)
    {E : Fin (n_spec + 1) → ℝ} (hE : StrictMono E) (hE_pos : 0 < E 0) (i : Fin n_spec)
    {g : ℝ → ℝ} (hg : IntegrableOn g (spectralInterval E i)) :
    IntegrableOn (fun x ↦ g x * x ^ p * Real.exp (-x ^ (-c) * t)) (spectralInterval E i) := by
  have hint1 := integrableOn_spectralInterval_mul_exp c t hE hE_pos i hg
  rw [spectralInterval_def] at hint1 ⊢
  have hcont_pow : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Icc (E i.castSucc) (E i.succ)) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (lt_of_lt_of_le hE_pos ((hE.monotone (Fin.zero_le _)).trans hx.1)).ne'
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_pow
  have hmeas_pow : AEStronglyMeasurable (fun x : ℝ ↦ x ^ p)
      (volume.restrict (Set.Ico (E i.castSucc) (E i.succ))) :=
    (hcont_pow.mono Set.Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico
  have hint2 := Integrable.mul_bdd (c := Mp) hint1 hmeas_pow <| by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact hMp x (Set.Ico_subset_Icc_self hx)
  refine IntegrableOn.congr_fun hint2 ?_ measurableSet_Ico
  intro x _; dsimp only; ring

/-- If a nonnegative integrable function $g$ on $I_i$ has integral $0$, then $\int_{I_i} g h = 0$
for any function $h$. -/
theorem integral_spectralInterval_mul_eq_zero {n_spec : ℕ} {E : Fin (n_spec + 1) → ℝ}
    {i : Fin n_spec} {g : ℝ → ℝ} (h : ℝ → ℝ)
    (hg_nonneg : ∀ x ∈ spectralInterval E i, 0 ≤ g x)
    (hg_int : IntegrableOn g (spectralInterval E i))
    (hg_zero : (∫ x in spectralInterval E i, g x) = 0) :
    (∫ x in spectralInterval E i, g x * h x) = 0 := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (spectralInterval E i)] g :=
    (ae_restrict_mem (measurableSet_spectralInterval E i)).mono hg_nonneg
  have hae : g =ᵐ[volume.restrict (spectralInterval E i)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hg_int).1 hg_zero
  have hae_mul : (fun x ↦ g x * h x) =ᵐ[volume.restrict (spectralInterval E i)] 0 :=
    hae.mono fun x hx ↦ by simp [hx]
  exact integral_eq_zero_of_ae hae_mul

/-- If $s \ge 0$ on $I_i$ has nonzero integral and $h > 0$ on $I_i$, with $s h$ integrable on
$I_i$, then $0 < \int_{I_i} s h$. -/
theorem integral_spectralInterval_mul_pos {n_spec : ℕ} {E : Fin (n_spec + 1) → ℝ}
    {i : Fin n_spec} {s h : ℝ → ℝ}
    (hs_nonneg : ∀ x ∈ spectralInterval E i, 0 ≤ s x)
    (hs_ne : (∫ x in spectralInterval E i, s x) ≠ 0)
    (hh_pos : ∀ x ∈ spectralInterval E i, 0 < h x)
    (hsh_int : IntegrableOn (fun x ↦ s x * h x) (spectralInterval E i)) :
    0 < ∫ x in spectralInterval E i, s x * h x := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (spectralInterval E i)] (fun x ↦ s x * h x) :=
    (ae_restrict_mem (measurableSet_spectralInterval E i)).mono fun x hx ↦
      mul_nonneg (hs_nonneg x hx) (hh_pos x hx).le
  have hint_ge : 0 ≤ ∫ x in spectralInterval E i, s x * h x := integral_nonneg_of_ae hnonneg
  refine lt_of_le_of_ne hint_ge fun hzero ↦ ?_
  have hae : (fun x ↦ s x * h x) =ᵐ[volume.restrict (spectralInterval E i)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hsh_int).1 hzero.symm
  have hs0 : s =ᵐ[volume.restrict (spectralInterval E i)] 0 := by
    filter_upwards [hae, ae_restrict_mem (measurableSet_spectralInterval E i)] with x hxh hxI
    exact (mul_eq_zero.1 hxh).resolve_right (hh_pos x hxI).ne'
  exact hs_ne (integral_eq_zero_of_ae hs0)

/-- Positivity of $\int_{I_i} s(x)\exp(-x^{-c} t)\,dx$ whenever $s \ge 0$ is integrable on $I_i$
with nonzero integral. -/
theorem integral_spectralInterval_mul_exp_pos {n_spec : ℕ} (c t : ℝ)
    {E : Fin (n_spec + 1) → ℝ} (hE : StrictMono E) (hE_pos : 0 < E 0) {i : Fin n_spec}
    {s : ℝ → ℝ} (hs_nonneg : ∀ x ∈ spectralInterval E i, 0 ≤ s x)
    (hs_int : IntegrableOn s (spectralInterval E i))
    (hs_ne : (∫ x in spectralInterval E i, s x) ≠ 0) :
    0 < ∫ x in spectralInterval E i, s x * Real.exp (-x ^ (-c) * t) :=
  integral_spectralInterval_mul_pos hs_nonneg hs_ne (fun _ _ ↦ Real.exp_pos _)
    (integrableOn_spectralInterval_mul_exp c t hE hE_pos i hs_int)

/-- Positivity of `binReading` when $s_b \ge 0$ is integrable on every $I_i$ and has nonzero
integral on at least one spectral interval. -/
theorem binReading_pos {n_spec n_bin : ℕ} (c : ℝ) {E : Fin (n_spec + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ}
    (v : Fin n_spec → ℝ) {b : Fin n_bin}
    (hs_nonneg : ∀ i : Fin n_spec, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ i : Fin n_spec, IntegrableOn (s b) (spectralInterval E i))
    (hs_exists : ∃ i : Fin n_spec, (∫ x in spectralInterval E i, s b x) ≠ 0) :
    0 < binReading c E s v b := by
  obtain ⟨i₀, hi₀⟩ := hs_exists
  rw [binReading_apply]
  refine Finset.sum_pos' (fun i _ ↦ integral_nonneg_of_ae <|
    (ae_restrict_mem (measurableSet_spectralInterval E i)).mono fun x hx ↦
      mul_nonneg (hs_nonneg i x hx) (Real.exp_pos _).le) ?_
  exact ⟨i₀, Finset.mem_univ i₀,
    integral_spectralInterval_mul_exp_pos c (v i₀) hE hE_pos (hs_nonneg i₀) (hs_int i₀) hi₀⟩

/-- Rewriting each spectral integral in `binReading` as an interval integral. -/
theorem binReading_eq_intervalIntegral {n_spec n_bin : ℕ} (c : ℝ) {E : Fin (n_spec + 1) → ℝ}
    (hE : Monotone E) (s : Fin n_bin → ℝ → ℝ) (v : Fin n_spec → ℝ) (b : Fin n_bin) :
    binReading c E s v b =
      ∑ i : Fin n_spec,
        ∫ x in (E i.castSucc)..(E i.succ), s b x * Real.exp (-x ^ (-c) * v i) := by
  rw [binReading_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spectralInterval_def, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le (hE i.castSucc_le_succ)]

private lemma piecewiseAttenuation_sum_eq_on_spectralInterval {n_spec n_mat : ℕ} (c : ℝ)
    {E : Fin (n_spec + 1) → ℝ} (hE : Monotone E) (A : Matrix (Fin n_spec) (Fin n_mat) ℝ)
    (z : Fin n_mat → ℝ) {i : Fin n_spec} {x : ℝ} (hx : x ∈ spectralInterval E i) :
    ∑ m : Fin n_mat, piecewiseAttenuation c E A m x * z m = x ^ (-c) * (A *ᵥ z) i := by
  simp_rw [piecewiseAttenuation_eq_on_spectralInterval c hE A _ hx]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- General decomposition of `binSinogram` with `piecewiseAttenuation` into the constant
sub-edge term $\int_0^{E_0} s_b(x)\,dx$ plus `binReading c E s (A *ᵥ z) b`. -/
theorem binSinogram_piecewiseAttenuation_eq_subinterval_add_binReading
    {n_spec n_bin n_mat : ℕ} (c : ℝ) {E : Fin (n_spec + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) (s : Fin n_bin → ℝ → ℝ)
    (A : Matrix (Fin n_spec) (Fin n_mat) ℝ) (z : Fin n_mat → ℝ) (b : Fin n_bin)
    (hs_int : IntegrableOn (s b) (Set.Ico 0 (E (Fin.last n_spec)))) :
    binSinogram (E (Fin.last n_spec)) s (piecewiseAttenuation c E A) z b =
      (∫ x in Set.Ico 0 (E 0), s b x) + binReading c E s (A *ᵥ z) b := by
  have hE_mono : Monotone E := hE.monotone
  have hsub_int : IntegrableOn (s b) (Set.Ico 0 (E 0)) :=
    hs_int.mono_set (Set.Ico_subset_Ico_right (hE_mono (Fin.zero_le _)))
  have hspec_int : ∀ i : Fin n_spec, IntegrableOn (s b) (spectralInterval E i) := fun i ↦ by
    rw [spectralInterval_def]
    exact hs_int.mono_set (Set.Ico_subset_Ico (hE_pos.le.trans (hE_mono (Fin.zero_le _)))
      (hE_mono (Fin.le_last _)))
  have hsub_integrand : IntegrableOn
      (fun x ↦ s b x * Real.exp (-(∑ m : Fin n_mat, piecewiseAttenuation c E A m x * z m)))
      (Set.Ico 0 (E 0)) := by
    refine hsub_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ico
    simp_rw [piecewiseAttenuation_eq_zero_of_lt c hE_mono A _ hx.2]
    simp
  have hi_integrand : ∀ i : Fin n_spec, IntegrableOn
      (fun x ↦ s b x * Real.exp (-(∑ m : Fin n_mat, piecewiseAttenuation c E A m x * z m)))
      (spectralInterval E i) := fun i ↦ by
    refine (integrableOn_spectralInterval_mul_exp c ((A *ᵥ z) i) hE hE_pos i
      (hspec_int i)).congr_fun (fun x hx ↦ ?_) (measurableSet_spectralInterval E i)
    dsimp only
    rw [piecewiseAttenuation_sum_eq_on_spectralInterval c hE_mono A z hx, neg_mul]
  have hU_eq : (⋃ i : Fin n_spec, spectralInterval E i) =
      ⋃ i ∈ (Finset.univ : Finset (Fin n_spec)), spectralInterval E i := by simp
  have hU_integrand : IntegrableOn
      (fun x ↦ s b x * Real.exp (-(∑ m : Fin n_mat, piecewiseAttenuation c E A m x * z m)))
      (⋃ i : Fin n_spec, spectralInterval E i) := by
    rw [hU_eq, integrableOn_finset_iUnion]
    intro i _
    exact hi_integrand i
  rw [binSinogram_apply, Ico_zero_eq_Ico_union_biUnion hE_mono hE_pos.le,
    setIntegral_union (Set.disjoint_iUnion_right.2 (disjoint_Ico_zero_spectralInterval hE_mono))
      (MeasurableSet.iUnion fun i ↦ measurableSet_spectralInterval E i) hsub_integrand
      hU_integrand]
  have hleft :
      (∫ x in Set.Ico 0 (E 0), s b x * Real.exp
        (-(∑ m : Fin n_mat, piecewiseAttenuation c E A m x * z m))) =
        ∫ x in Set.Ico 0 (E 0), s b x := by
    refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
    simp_rw [piecewiseAttenuation_eq_zero_of_lt c hE_mono A _ hx.2]
    simp
  have hright :
      (∫ x in ⋃ i : Fin n_spec, spectralInterval E i,
        s b x * Real.exp (-(∑ m : Fin n_mat, piecewiseAttenuation c E A m x * z m))) =
        binReading c E s (A *ᵥ z) b := by
    rw [hU_eq, integral_biUnion_finset Finset.univ (fun i _ ↦ measurableSet_spectralInterval E i)
        (fun i _ j _ hij ↦ pairwise_disjoint_spectralInterval hE_mono (Set.mem_univ i)
          (Set.mem_univ j) hij)
        (fun i _ ↦ hi_integrand i),
      binReading_apply]
    refine Finset.sum_congr rfl fun i _ ↦
      setIntegral_congr_fun (measurableSet_spectralInterval E i) fun x hx ↦ ?_
    rw [piecewiseAttenuation_sum_eq_on_spectralInterval c hE_mono A z hx, neg_mul]
  rw [hleft, hright]

/-- Conditional spectral factorization $\Phi(z) = \Psi(Az)$ when the sub-edge integral
$\int_0^{E_0} s_b(E)\,dE = 0$. -/
theorem binSinogram_piecewiseAttenuation_eq_binReading
    {n_spec n_bin n_mat : ℕ} (c : ℝ) {E : Fin (n_spec + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) (s : Fin n_bin → ℝ → ℝ)
    (A : Matrix (Fin n_spec) (Fin n_mat) ℝ) (z : Fin n_mat → ℝ) (b : Fin n_bin)
    (hs_int : IntegrableOn (s b) (Set.Ico 0 (E (Fin.last n_spec))))
    (hsub : (∫ x in Set.Ico 0 (E 0), s b x) = 0) :
    binSinogram (E (Fin.last n_spec)) s (piecewiseAttenuation c E A) z b =
      binReading c E s (A *ᵥ z) b := by
  rw [binSinogram_piecewiseAttenuation_eq_subinterval_add_binReading c hE hE_pos s A z b hs_int,
    hsub, zero_add]

/-- Factorization of the Compton-scattering attenuation model when adding an energy-independent
Compton term $\mu_m^{\mathrm{Compton}}$ to each `piecewiseAttenuation` spectrum and
$\int_0^{E_0} s_b = 0$. -/
theorem binSinogram_compton_eq_comptonBinReading
    {n_spec n_bin n_mat : ℕ} (c : ℝ) {E : Fin (n_spec + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) (s : Fin n_bin → ℝ → ℝ)
    (A : Matrix (Fin n_spec) (Fin n_mat) ℝ) (μCompton : Fin n_mat → ℝ)
    (z : Fin n_mat → ℝ) (b : Fin n_bin)
    (hs_int : IntegrableOn (s b) (Set.Ico 0 (E (Fin.last n_spec))))
    (hsub : (∫ x in Set.Ico 0 (E 0), s b x) = 0) :
    binSinogram (E (Fin.last n_spec)) s (fun m x ↦ piecewiseAttenuation c E A m x + μCompton m)
        z b =
      comptonBinReading c E s (A *ᵥ z) (∑ m : Fin n_mat, μCompton m * z m) b := by
  have hfac : ∀ x : ℝ,
      s b x * Real.exp
          (-(∑ m : Fin n_mat, (piecewiseAttenuation c E A m x + μCompton m) * z m)) =
        Real.exp (-(∑ m : Fin n_mat, μCompton m * z m)) *
          (s b x * Real.exp (-(∑ m : Fin n_mat, piecewiseAttenuation c E A m x * z m))) :=
    fun x ↦ by
      have hsplit : -(∑ m : Fin n_mat, (piecewiseAttenuation c E A m x + μCompton m) * z m) =
          -(∑ m : Fin n_mat, μCompton m * z m) +
            -(∑ m : Fin n_mat, piecewiseAttenuation c E A m x * z m) := by
        simp_rw [add_mul, Finset.sum_add_distrib]; ring
      rw [hsplit, Real.exp_add]
      ring
  rw [comptonBinReading_apply, ← binSinogram_piecewiseAttenuation_eq_binReading c hE hE_pos s A z b
    hs_int hsub, binSinogram_apply, binSinogram_apply]
  simp_rw [hfac, integral_const_mul]

/-- Commutativity of $A$ with the planar Radon transform: $(A (\mathcal{R} f))_i =
\mathcal{R} (f_{E_i})$. -/
theorem spectralAbsorption_radon_eq_mulVec_radon {n_spec n_mat : ℕ}
    (A : Matrix (Fin n_spec) (Fin n_mat) ℝ) (f : Fin n_mat → ℝ × ℝ → ℝ)
    (θ r : ℝ) (hf : ∀ m : Fin n_mat, Integrable (fun t : ℝ ↦ f m (planarRadonLinePoint θ r t)))
    (i : Fin n_spec) :
    planarRadonTransform (spectralAbsorption A f i) θ r =
      (A *ᵥ fun m ↦ planarRadonTransform (f m) θ r) i := by
  rw [planarRadonTransform_apply]
  simp only [spectralAbsorption_apply]
  rw [integral_finsetSum Finset.univ fun m _ ↦ (hf m).const_mul (A i m)]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, planarRadonTransform_apply]

/-- Equivalence of the sinogram-space three-step forward representation and the image-space
three-step representation via linearity of `MeasureTheory.planarRadonTransform`. -/
theorem msctForward_approach_one_eq_approach_two {n_spec n_bin n_mat : ℕ}
    (c : ℝ) (E : Fin (n_spec + 1) → ℝ) (s : Fin n_bin → ℝ → ℝ)
    (A : Matrix (Fin n_spec) (Fin n_mat) ℝ) (f : Fin n_mat → ℝ × ℝ → ℝ) (θ r : ℝ)
    (hf : ∀ m : Fin n_mat, Integrable (fun t : ℝ ↦ f m (planarRadonLinePoint θ r t))) :
    binReading c E s (A *ᵥ fun m ↦ planarRadonTransform (f m) θ r) =
      binReading c E s (fun i ↦ planarRadonTransform (spectralAbsorption A f i) θ r) := by
  congr 1
  ext i
  exact (spectralAbsorption_radon_eq_mulVec_radon A f θ r hf i).symm

end SpectralDecompositionAndHelpers

end Papers.arxiv_2609_25926

end
