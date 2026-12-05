module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2609_02614.FoldKramersAsymptotics

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# 1D Fold Harmonic Well Linearization and Dirichlet Eigenfunction Spectral Bounds

Section 7 (`\label{sec:1D_fold_example}`, Eqs. 119, 126b, 136--139, and
`\label{eq:fold_killed_eigenvalue_kramers}`) of Chekroun and Lucarini (`arXiv:2609.02614v1`):

1. `HarmonicWellLinearization`: linearization `foldHarmonicDrift`/`foldHarmonicGenerator` of
   `foldQGenerator` around `leftWell ε`, exact cubic Taylor discrepancy, Gaussian invariant
   measure `foldHarmonicMeasure`, and Fourier Lorentzian PSD identity
   `foldHarmonicAutocorr_fourier_eq_localLorentzianPSD`.
2. `DirichletEigenvalueKramersBridge`: Feller IBP, strict positivity and strict antitonicity
   of bounded positive `C²` Dirichlet eigenfunctions on `(-∞, b]`, uniqueness of positive
   eigenvalues, and the Sturm--Liouville Feller lower bound
   `dirichlet_eigenvalue_ge_fellerEscapeRate`. (The Picone upper bound and Kramers asymptotic
   bridge continue in `FoldDirichletAsymptotics`.)

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2609_02614

/-- Continuity of the Boltzmann exponential `y ↦ exp(s U_ε(y) / σ²)`. -/
lemma continuous_exp_fold (ε s σ : ℝ) :
    Continuous (fun y ↦ Real.exp (s * foldPotential ε y / σ ^ 2)) :=
  Real.continuous_exp.comp (((continuous_foldPotential ε).const_mul s).div_const _)

/-- Half-line integrability of `y ↦ exp(-2 (U_ε(y) - c) / σ²)` on `(-∞, b]` for `σ ≠ 0`. -/
lemma integrableOn_Iic_exp_neg_sub (ε c : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (b : ℝ) :
    IntegrableOn (fun y ↦ Real.exp (-2 * (foldPotential ε y - c) / σ ^ 2)) (Iic b) := by
  refine ((integrable_unnormStationaryWeight ε hσ).const_mul
    (Real.exp (2 * c / σ ^ 2))).integrableOn.congr_fun (fun y _ ↦ ?_) measurableSet_Iic
  dsimp only; rw [unnormStationaryWeight_apply, ← Real.exp_add]; congr 1; ring

/-! ### 1. Harmonic Well Linearization of `foldQGenerator` and Lorentzian PSD (Eqs. 119, 136--139)
-/

section HarmonicWellLinearization

/-- Linearized OU drift around the left well:
`b_ε^{lin}(x) = λ_{loc}^{(-)}(ε) (x - x_-^ε) = (1 - 3(x_-^ε)^2)(x - x_-^ε)`. -/
@[expose] def foldHarmonicDrift (ε x : ℝ) : ℝ := localLinearRate ε * (x - leftWell ε)

lemma foldHarmonicDrift_def (ε : ℝ) :
    foldHarmonicDrift ε = fun x ↦ localLinearRate ε * (x - leftWell ε) := rfl

/-- Harmonic-well linearized generator around `x_-^ε`:
`K_ε^{har} f = λ_{loc}^{(-)}(ε)(x - x_-^ε) f' + (σ^2/2) f''`. -/
@[expose] def foldHarmonicGenerator (ε σ : ℝ) : (ℝ → ℝ) → (ℝ → ℝ) :=
  ProbabilityTheory.diffusionGenerator (foldHarmonicDrift ε) (fun _ ↦ σ ^ 2)

lemma foldHarmonicGenerator_def (ε σ : ℝ) :
    foldHarmonicGenerator ε σ =
      ProbabilityTheory.diffusionGenerator (foldHarmonicDrift ε) (fun _ ↦ σ ^ 2) := rfl

theorem deriv_foldDrift_leftWell (ε : ℝ) : deriv (foldDrift ε) (leftWell ε) = localLinearRate ε :=
  deriv_foldDrift ε (leftWell ε)

/-- Exact cubic Taylor discrepancy around `x_-^ε`:
`b_ε(x) - b_ε^{lin}(x) = -3 x_-^ε (x - x_-^ε)^2 - (x - x_-^ε)^3`. -/
theorem foldDrift_sub_foldHarmonicDrift {ε : ℝ} (hε : |ε| < epsCrit) (x : ℝ) :
    foldDrift ε x - foldHarmonicDrift ε x =
      -3 * leftWell ε * (x - leftWell ε) ^ 2 - (x - leftWell ε) ^ 3 := by
  have hr : ε + leftWell ε - leftWell ε ^ 3 = 0 := by
    linarith [(leftWell_spec hε).2, foldDrift_apply ε (leftWell ε)]
  rw [foldDrift_apply, foldHarmonicDrift, localLinearRate_def]
  linear_combination hr

/-- Hermite-1 eigenfunction equation for the linearized well generator
(`eq:fold_local_linear_rate`, TeX line 2118):
`K_ε^{har}(x - x_-^ε) = λ_{loc}^{(-)}(ε)(x - x_-^ε)`. -/
theorem foldHarmonicGenerator_linear_eigen (ε σ x : ℝ) :
    foldHarmonicGenerator ε σ (fun y ↦ y - leftWell ε) x =
      localLinearRate ε * (x - leftWell ε) := by
  rw [foldHarmonicGenerator_def, ProbabilityTheory.diffusionGenerator_apply]
  have hd1 : deriv (fun y : ℝ ↦ y - leftWell ε) = fun _ ↦ (1 : ℝ) := funext fun y ↦
    ((hasDerivAt_id y).sub_const (leftWell ε)).deriv
  have hd2 : deriv (deriv (fun y : ℝ ↦ y - leftWell ε)) x = 0 := by
    rw [hd1]; exact deriv_const x 1
  rw [hd2, hd1]; simp [foldHarmonicDrift]

/-- Decomposition of the conditioned Doob generator `foldQGenerator` around `x_-^ε`:
`K_ε^Q = K_ε^{har} + ((b_ε - b_ε^{lin}) + σ^2 (h'/h)) ∂_x` (TeX lines 2116--2120). -/
theorem foldQGenerator_eq_harmonic_add_pert (ε σ : ℝ) (h f : ℝ → ℝ) (x : ℝ) :
    foldQGenerator ε σ h f x = foldHarmonicGenerator ε σ f x +
      ((foldDrift ε x - foldHarmonicDrift ε x) + σ ^ 2 * (deriv h x / h x)) * deriv f x := by
  rw [foldQGenerator_apply, foldHarmonicGenerator_def, ProbabilityTheory.diffusionGenerator_apply]
  ring

/-- Harmonic Gaussian invariant measure `𝒩(x_-^ε, σ^2 / (2 Δ_{loc}^{(-)}(ε)))` (Eq. 138). -/
def foldHarmonicMeasure (ε σ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (leftWell ε) (harmonicWellVariance ε σ).toNNReal

theorem foldHarmonicMeasure_def (ε σ : ℝ) :
    foldHarmonicMeasure ε σ =
      ProbabilityTheory.gaussianReal (leftWell ε) (harmonicWellVariance ε σ).toNNReal := by
  rw [foldHarmonicMeasure]

/-- `foldHarmonicMeasure ε σ` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureFoldHarmonicMeasure (ε σ : ℝ) :
    IsProbabilityMeasure (foldHarmonicMeasure ε σ) := by
  rw [foldHarmonicMeasure_def]; infer_instance

/-- Mean centering `∫ (x - x_-^ε) dμ_ε^{har} = 0`. -/
theorem foldHarmonicMeasure_mean (ε σ : ℝ) :
    ∫ x, (x - leftWell ε) ∂(foldHarmonicMeasure ε σ) = 0 := by
  have hint : Integrable (fun x : ℝ ↦ x) (foldHarmonicMeasure ε σ) := by
    rw [foldHarmonicMeasure_def]
    exact (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_sub hint (integrable_const _), foldHarmonicMeasure_def,
    ProbabilityTheory.integral_id_gaussianReal, integral_const]
  simp [measureReal_def]

/-- Harmonic-well variance identity (Eq. 138):
`∫ (x - x_-^ε)^2 dμ_ε^{har} = harmonicWellVariance ε σ` for `|ε| < epsCrit`. -/
theorem foldHarmonicMeasure_variance {ε : ℝ} (hε : |ε| < epsCrit) (σ : ℝ) :
    ∫ x, (x - leftWell ε) ^ 2 ∂(foldHarmonicMeasure ε σ) = harmonicWellVariance ε σ := by
  have hvar_nn : 0 ≤ harmonicWellVariance ε σ := by
    rw [harmonicWellVariance_def]
    exact div_nonneg (sq_nonneg σ) (mul_pos two_pos (localLinearGap_pos hε)).le
  have hint1 : Integrable (fun x : ℝ ↦ x) (foldHarmonicMeasure ε σ) := by
    rw [foldHarmonicMeasure_def]
    exact (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (foldHarmonicMeasure ε σ) := by
    rw [foldHarmonicMeasure_def]
    simpa [Real.norm_eq_abs, sq_abs] using
      (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have heq : (fun x : ℝ ↦ (x - leftWell ε) ^ 2) =
      fun x ↦ (x ^ 2 - (2 * leftWell ε) * x) + leftWell ε ^ 2 := funext fun x ↦ by ring
  have h12 : Integrable (fun x : ℝ ↦ x ^ 2 - (2 * leftWell ε) * x) (foldHarmonicMeasure ε σ) :=
    hint2.sub (hint1.const_mul _)
  rw [heq, integral_add h12 (integrable_const _),
    integral_sub hint2 (hint1.const_mul (2 * leftWell ε)), integral_const_mul,
    foldHarmonicMeasure_def, TauCeti.Probability.integral_sq_gaussianReal,
    ProbabilityTheory.integral_id_gaussianReal, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul]
  rw [Real.coe_toNNReal _ hvar_nn]; ring

/-- Invariance of `foldHarmonicMeasure` on the centered linear mode `x ↦ x - x_-^ε`. -/
theorem foldHarmonicGenerator_invariant_linear (ε σ : ℝ) :
    ∫ x, foldHarmonicGenerator ε σ (fun y ↦ y - leftWell ε) x ∂(foldHarmonicMeasure ε σ) = 0 := by
  simp_rw [foldHarmonicGenerator_linear_eigen]
  rw [integral_const_mul, foldHarmonicMeasure_mean, mul_zero]

/-- Invariance of `foldHarmonicMeasure` on the quadratic mode `x ↦ (x - x_-^ε)^2`. -/
theorem foldHarmonicGenerator_invariant_sq {ε : ℝ} (hε : |ε| < epsCrit) (σ : ℝ) :
    ∫ x, foldHarmonicGenerator ε σ (fun y ↦ (y - leftWell ε) ^ 2) x
        ∂(foldHarmonicMeasure ε σ) = 0 := by
  have hd1 : deriv (fun y : ℝ ↦ (y - leftWell ε) ^ 2) = fun y ↦ 2 * (y - leftWell ε) :=
    funext fun y ↦ (((hasDerivAt_id y).sub_const _).pow 2).congr_deriv (by simp) |>.deriv
  have hd2 : ∀ x, deriv (deriv (fun y : ℝ ↦ (y - leftWell ε) ^ 2)) x = 2 := fun x ↦ by
    rw [hd1]
    exact (((hasDerivAt_id x).sub_const _).const_mul 2).congr_deriv (by ring) |>.deriv
  have hfn : (fun x ↦ foldHarmonicGenerator ε σ (fun y ↦ (y - leftWell ε) ^ 2) x) =
      fun x ↦ (2 * localLinearRate ε) * (x - leftWell ε) ^ 2 + σ ^ 2 := funext fun x ↦ by
    rw [foldHarmonicGenerator_def, ProbabilityTheory.diffusionGenerator_apply, hd2, hd1,
      foldHarmonicDrift]
    ring
  have hint_sq : Integrable (fun x : ℝ ↦ (x - leftWell ε) ^ 2) (foldHarmonicMeasure ε σ) := by
    have h1 : Integrable (fun x : ℝ ↦ x) (foldHarmonicMeasure ε σ) := by
      rw [foldHarmonicMeasure_def]
      exact (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (foldHarmonicMeasure ε σ) := by
      rw [foldHarmonicMeasure_def]
      simpa [Real.norm_eq_abs, sq_abs] using
        (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
    refine ((h2.sub (h1.const_mul (2 * leftWell ε))).add
        (integrable_const (leftWell ε ^ 2))).congr
      (ae_of_all _ fun x ↦ by dsimp; ring)
  rw [hfn, integral_add (hint_sq.const_mul _) (integrable_const _), integral_const_mul,
    foldHarmonicMeasure_variance hε σ, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    foldHarmonicMeasure_def, harmonicWellVariance_def]
  have hrate : localLinearRate ε ≠ 0 := by
    have hgap := (localLinearGap_pos hε).ne'
    rw [localLinearGap_def] at hgap
    exact neg_ne_zero.mp hgap
  rw [localLinearGap_def]; field_simp [hrate]; ring

/-- Harmonic autocorrelation of `x - x_-^ε` (Eq. 136):
`C_{har}(t) = Var_{har}(ε, σ) exp(-Δ_{loc}^{(-)}(ε) t)`. -/
@[expose] def foldHarmonicAutocorr (ε σ t : ℝ) : ℝ :=
  harmonicWellVariance ε σ * Real.exp (-localLinearGap ε * t)

lemma foldHarmonicAutocorr_def (ε σ t : ℝ) :
    foldHarmonicAutocorr ε σ t =
      harmonicWellVariance ε σ * Real.exp (-localLinearGap ε * t) := rfl

/-- Fourier transform of `foldHarmonicAutocorr` yields `localLorentzianPSD` (Eqs. 136--138). -/
theorem foldHarmonicAutocorr_fourier_eq_localLorentzianPSD {ε : ℝ} (hε : |ε| < epsCrit)
    (σ ω : ℝ) :
    ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) *
        (foldHarmonicAutocorr ε σ |t| : ℂ) =
      (localLorentzianPSD (harmonicWellVariance ε σ) (localLinearGap ε) ω : ℂ) := by
  have hlor := lorentzian_fourier_eq (localLinearGap_pos hε) ω (harmonicWellVariance ε σ)
  simp only [foldHarmonicAutocorr_def, Complex.ofReal_mul, Complex.ofReal_exp,
    localLorentzianPSD_def] at hlor ⊢
  exact hlor

/-- Zero-frequency evaluation `S_{har}(0) = σ^2 / Δ_{loc}^{(-)}(ε)^2` (Eq. 139). -/
theorem foldHarmonicAutocorr_fourier_zero {ε : ℝ} (hε : |ε| < epsCrit) (σ : ℝ) :
    ∫ t : ℝ, (foldHarmonicAutocorr ε σ |t| : ℂ) =
      ((σ ^ 2 / localLinearGap ε ^ 2 : ℝ) : ℂ) := by
  have h := foldHarmonicAutocorr_fourier_eq_localLorentzianPSD hε σ 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h
  rwa [harmonicZeroFreqPower_eq hε σ] at h

end HarmonicWellLinearization

/-! ### 2. Principal Dirichlet Eigenvalue--Kramers Bridge (Eq. 126b) -/

section DirichletEigenvalueKramersBridge

private lemma hasDerivAt_deriv_mul_foldStationaryDensity {ε σ κ b x : ℝ} (hσ : σ ≠ 0)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (heig : ∀ y ≤ b, foldGenerator ε σ h y = -κ * h y)
    (hx : x ≤ b) :
    HasDerivAt (fun y ↦ deriv h y * foldStationaryDensity ε σ y)
      (-(2 * κ / σ ^ 2) * (h x * foldStationaryDensity ε σ x)) x := by
  have hdh_da : HasDerivAt (deriv h) (deriv (deriv h) x) x :=
    (hh.differentiable_deriv_two x).hasDerivAt
  have hρ_da := hasDerivAt_foldStationaryDensity ε σ x
  refine (hdh_da.mul hρ_da).congr_deriv ?_
  have he := heig x hx
  have hgen : (2 / σ ^ 2) * (foldGenerator ε σ h x * foldStationaryDensity ε σ x) =
      deriv (deriv h) x * foldStationaryDensity ε σ x +
        deriv h x * ((2 * foldDrift ε x / σ ^ 2) * foldStationaryDensity ε σ x) := by
    rw [foldGenerator_apply]; field_simp [hσ]; ring
  rw [← hgen, he]; ring

/-- Weighted Feller integration by parts for a $C^2$ Dirichlet eigenfunction $h$ against any $C^1$
test function $g$ on $[a, c]$. -/
lemma feller_eigen_ibp_on_Icc {ε σ κ a c : ℝ} (hσ : σ ≠ 0) (hac : a ≤ c)
    {h g g' : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hg_cont : ContinuousOn g (Icc a c))
    (hg'_cont : ContinuousOn g' (Icc a c)) (hg_deriv : ∀ x ∈ Icc a c, HasDerivAt g (g' x) x)
    (heig : ∀ x ∈ Icc a c, foldGenerator ε σ h x = -κ * h x) :
    κ * ∫ x in a..c, g x * h x * foldStationaryDensity ε σ x =
      (σ ^ 2 / 2) * (g a * deriv h a * foldStationaryDensity ε σ a -
        g c * deriv h c * foldStationaryDensity ε σ c +
        ∫ x in a..c, g' x * deriv h x * foldStationaryDensity ε σ x) := by
  let ρ := foldStationaryDensity ε σ
  have hρ_c : Continuous ρ := (continuous_unnormStationaryWeight ε σ).div_const _
  have hc_h := hh.continuous
  have hdh := hh.continuous_deriv one_le_two
  have hfd : ∀ x ∈ uIcc a c, HasDerivAt (fun y ↦ g y * deriv h y * ρ y)
      (g' x * deriv h x * ρ x - (2 / σ ^ 2 * κ) * (g x * h x * ρ x)) x := fun x hx ↦ by
    rw [uIcc_of_le hac] at hx
    have hdh_da : HasDerivAt (deriv h) (deriv (deriv h) x) x :=
      (hh.differentiable_deriv_two x).hasDerivAt
    have hρ_da := hasDerivAt_foldStationaryDensity ε σ x
    have hmul1 : HasDerivAt (fun y ↦ deriv h y * ρ y)
        ((2 / σ ^ 2) * (foldGenerator ε σ h x * ρ x)) x := by
      refine (hdh_da.mul hρ_da).congr_deriv ?_
      rw [foldGenerator_apply]; field_simp [hσ]; ring
    refine ((hg_deriv x hx).mul hmul1).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; ring) |>.congr_deriv ?_
    rw [heig x hx]; ring
  have h1c : ContinuousOn (fun x ↦ g x * h x * ρ x) (Icc a c) :=
    (hg_cont.mul hc_h.continuousOn).mul hρ_c.continuousOn
  have h2c : ContinuousOn (fun x ↦ g' x * deriv h x * ρ x) (Icc a c) :=
    (hg'_cont.mul hdh.continuousOn).mul hρ_c.continuousOn
  have h1_int : IntervalIntegrable (fun x ↦ g x * h x * ρ x) volume a c :=
    h1c.intervalIntegrable_of_Icc hac
  have h2_int : IntervalIntegrable (fun x ↦ g' x * deriv h x * ρ x) volume a c :=
    h2c.intervalIntegrable_of_Icc hac
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hfd
    (h2_int.sub (h1_int.const_mul (2 / σ ^ 2 * κ)))
  rw [intervalIntegral.integral_sub h2_int (h1_int.const_mul (2 / σ ^ 2 * κ)),
    intervalIntegral.integral_const_mul] at hftc
  have hmul : (2 / σ ^ 2 * κ) * ∫ x in a..c, g x * h x * ρ x =
      (∫ x in a..c, g' x * deriv h x * ρ x) -
        (g c * deriv h c * ρ c - g a * deriv h a * ρ a) := by linarith
  have hm := congrArg (fun t ↦ (σ ^ 2 / 2) * t) hmul
  rw [← mul_assoc, show (σ ^ 2 / 2) * (2 / σ ^ 2 * κ) = κ by field_simp [hσ]] at hm
  dsimp [ρ] at hm; linarith

/-- Positivity of the integral of a continuous nonnegative function on `(-∞, b]` that is strictly
positive at some `x₀ < b`. -/
lemma setIntegral_Iic_pos_of_cont {f : ℝ → ℝ} (b : ℝ) (hf_cont : Continuous f)
    (hf_nn : ∀ x ≤ b, 0 ≤ f x) (hf_pos : ∃ x₀ < b, 0 < f x₀)
    (hf_int : IntegrableOn f (Iic b)) : 0 < ∫ x in Iic b, f x := by
  obtain ⟨x₀, hx₀b, hx₀pos⟩ := hf_pos
  have hsub : 0 < ∫ x in x₀..b, f x := intervalIntegral.integral_pos hx₀b hf_cont.continuousOn
    (fun x hx ↦ hf_nn x hx.2) ⟨x₀, ⟨le_rfl, hx₀b.le⟩, hx₀pos⟩
  rw [intervalIntegral.integral_of_le hx₀b.le] at hsub
  refine hsub.trans_le (setIntegral_mono_set hf_int ?_ (Eventually.of_forall fun _ hy ↦ hy.2))
  exact (ae_restrict_iff' measurableSet_Iic).mpr (ae_of_all _ fun x hx ↦ hf_nn x hx)

private lemma exists_inv_foldStationaryDensity_ge_one (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (b : ℝ) :
    ∃ L ≤ b, ∀ x ≤ L, 1 ≤ (foldStationaryDensity ε σ x)⁻¹ := by
  set R := Real.log (stationaryPartition ε σ)⁻¹
  set s := 2 * (4 + ε ^ 2 / 4 + max R 0 * σ ^ 2 / 2) + 1
  set L := min b (-Real.sqrt s - 1)
  refine ⟨L, min_le_left _ _, fun x hx ↦ ?_⟩
  have hx1 : x ≤ -Real.sqrt s - 1 := hx.trans (min_le_right _ _)
  have hrad : 0 ≤ s := by positivity
  have hx_neg : Real.sqrt s < -x := by linarith
  have hsq : s < x ^ 2 := by
    have hle := sq_lt_sq' (by linarith [Real.sqrt_nonneg s]) hx_neg
    rwa [Real.sq_sqrt hrad, neg_sq] at hle
  have hpot : x ^ 2 / 2 - (4 + ε ^ 2 / 4) ≤ foldPotential ε x := by
    rw [foldPotential_apply]; nlinarith [sq_nonneg (x ^ 2 / 2 - 2), sq_nonneg (x - ε / 2)]
  have hpot_ge : R * σ ^ 2 / 2 ≤ foldPotential ε x := by
    have h1 : max R 0 * σ ^ 2 / 2 ≤ foldPotential ε x := by dsimp [s] at hsq; linarith
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left R 0) (sq_nonneg σ)) zero_le_two) h1
  have hexp_ge : R ≤ 2 * foldPotential ε x / σ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_ne_zero hσ)]; linarith
  have hZ := stationaryPartition_pos ε hσ
  have hexp : (stationaryPartition ε σ)⁻¹ ≤ Real.exp (2 * foldPotential ε x / σ ^ 2) :=
    calc (stationaryPartition ε σ)⁻¹
        = Real.exp R := (Real.exp_log (inv_pos.mpr hZ)).symm
      _ ≤ Real.exp (2 * foldPotential ε x / σ ^ 2) := Real.exp_le_exp.mpr hexp_ge
  rw [foldStationaryDensity_def, inv_div, unnormStationaryWeight_apply,
    show -2 * foldPotential ε x / σ ^ 2 = -(2 * foldPotential ε x / σ ^ 2) by ring,
    Real.exp_neg, div_inv_eq_mul]
  calc 1 = stationaryPartition ε σ * (stationaryPartition ε σ)⁻¹ := (mul_inv_cancel₀ hZ.ne').symm
    _ ≤ stationaryPartition ε σ * Real.exp (2 * foldPotential ε x / σ ^ 2) :=
        mul_le_mul_of_nonneg_left hexp hZ.le

/-- Strict positivity $0 < \kappa$ of any positive $C^2$ Dirichlet eigenfunction's eigenvalue on
$(-\infty, b]$ under decay/integrability boundary hypotheses. -/
theorem dirichlet_eigenvalue_pos_Iic (ε : ℝ) {σ κ b : ℝ} (hσ : σ ≠ 0) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hb0 : h b = 0) (hpos : ∀ x < b, 0 < h x)
    (heig : ∀ x ≤ b, foldGenerator ε σ h x = -κ * h x)
    (hbd : Tendsto (fun l ↦ h l * deriv h l * foldStationaryDensity ε σ l) atBot (𝓝 0))
    (hint1 : IntegrableOn (fun x ↦ h x ^ 2 * foldStationaryDensity ε σ x) (Iic b))
    (hint2 : IntegrableOn (fun x ↦ deriv h x ^ 2 * foldStationaryDensity ε σ x) (Iic b)) :
    0 < κ := by
  let ρ := foldStationaryDensity ε σ
  have hρ_c : Continuous ρ := (continuous_unnormStationaryWeight ε σ).div_const _
  have hray := rayleigh_dirichlet_eigenfunction_Iic ε hσ hh hb0 heig hbd hint1 hint2
  have hl_pos : 0 < ∫ x in Iic b, h x ^ 2 * ρ x :=
    setIntegral_Iic_pos_of_cont b (hh.continuous.pow 2 |>.mul hρ_c)
      (fun x _ ↦ mul_nonneg (sq_nonneg _) (foldStationaryDensity_pos ε hσ x).le)
      ⟨b - 1, by linarith, mul_pos (sq_pos_of_pos (hpos (b - 1) (by linarith)))
        (foldStationaryDensity_pos ε hσ _)⟩ hint1
  obtain ⟨x₀, hx₀, hslope⟩ := exists_hasDerivAt_eq_slope h (deriv h) (by linarith : b - 1 < b)
    hh.continuous.continuousOn (fun x _ ↦ (hh.differentiable two_ne_zero x).hasDerivAt)
  have hdh_ne : deriv h x₀ ≠ 0 := by
    have hpos1 : 0 < h (b - 1) := hpos (b - 1) (by linarith)
    rw [hb0, zero_sub, show b - (b - 1) = 1 by ring, div_one] at hslope
    have hlt0 : deriv h x₀ < 0 := by rw [hslope]; linarith
    exact hlt0.ne
  have hr_pos : 0 < ∫ x in Iic b, deriv h x ^ 2 * ρ x :=
    setIntegral_Iic_pos_of_cont b ((hh.continuous_deriv one_le_two).pow 2 |>.mul hρ_c)
      (fun x _ ↦ mul_nonneg (sq_nonneg _) (foldStationaryDensity_pos ε hσ x).le)
      ⟨x₀, hx₀.2, mul_pos (sq_pos_of_ne_zero hdh_ne) (foldStationaryDensity_pos ε hσ x₀)⟩ hint2
  have hprod_pos : 0 < κ * ∫ x in Iic b, h x ^ 2 * ρ x :=
    hray ▸ mul_pos (div_pos (sq_pos_of_ne_zero hσ) zero_lt_two) hr_pos
  exact (mul_pos_iff_of_pos_right hl_pos).mp hprod_pos

/-- Strict negativity $h'(y) < 0$ for all $y \le b$ under Feller flux decay at $-\infty$. -/
theorem deriv_dirichlet_eigenfunction_neg_Iic (ε : ℝ) {σ κ b : ℝ} (hσ : σ ≠ 0) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hκ : 0 < κ) (hpos : ∀ x < b, 0 < h x)
    (heig : ∀ x ≤ b, foldGenerator ε σ h x = -κ * h x)
    (hbd : Tendsto (fun l ↦ deriv h l * foldStationaryDensity ε σ l) atBot (𝓝 0))
    (hint : IntegrableOn (fun x ↦ h x * foldStationaryDensity ε σ x) (Iic b))
    {y : ℝ} (hy : y ≤ b) : deriv h y < 0 := by
  let ρ := foldStationaryDensity ε σ
  have hρ_c : Continuous ρ := (continuous_unnormStationaryWeight ε σ).div_const _
  have hint_y : IntegrableOn (fun x ↦ h x * ρ x) (Iic y) :=
    hint.mono_set (Iic_subset_Iic.mpr hy)
  have hflux := feller_flux_dirichlet_eigenfunction_Iic ε hσ hh
    (fun x hx ↦ heig x (hx.trans hy)) hbd hint_y
  have hhb_nn : 0 ≤ h b * ρ b := by
    have hcont : Continuous (fun z ↦ h z * ρ z) := hh.continuous.mul hρ_c
    exact ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun z (hz : z ∈ Iio b) ↦
        mul_nonneg (hpos z hz).le (foldStationaryDensity_pos ε hσ z).le)
  have hI_pos : 0 < ∫ x in Iic y, h x * ρ x :=
    setIntegral_Iic_pos_of_cont y (hh.continuous.mul hρ_c)
      (fun x hx ↦ by
        rcases lt_or_eq_of_le (hx.trans hy) with hlt | rfl
        · exact mul_nonneg (hpos x hlt).le (foldStationaryDensity_pos ε hσ x).le
        · exact hhb_nn)
      ⟨y - 1, by linarith, mul_pos (hpos (y - 1) (by linarith))
        (foldStationaryDensity_pos ε hσ _)⟩ hint_y
  have hlhs_pos : 0 < -(σ ^ 2 / 2) * deriv h y * ρ y := hflux ▸ mul_pos hκ hI_pos
  have hsig : 0 < (σ ^ 2 / 2) * ρ y :=
    mul_pos (div_pos (sq_pos_of_ne_zero hσ) zero_lt_two) (foldStationaryDensity_pos ε hσ y)
  nlinarith

/-- Strict antitonicity of a positive Dirichlet eigenfunction on $(-\infty, b]$. -/
theorem strictAntiOn_dirichlet_eigenfunction_Iic (ε : ℝ) {σ κ b : ℝ} (hσ : σ ≠ 0) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hκ : 0 < κ) (hpos : ∀ x < b, 0 < h x)
    (heig : ∀ x ≤ b, foldGenerator ε σ h x = -κ * h x)
    (hbd : Tendsto (fun l ↦ deriv h l * foldStationaryDensity ε σ l) atBot (𝓝 0))
    (hint : IntegrableOn (fun x ↦ h x * foldStationaryDensity ε σ x) (Iic b)) :
    StrictAntiOn h (Iic b) :=
  strictAntiOn_of_deriv_neg (convex_Iic b) hh.continuous.continuousOn fun y hy ↦ by
    rw [interior_Iic] at hy
    exact deriv_dirichlet_eigenfunction_neg_Iic ε hσ hh hκ hpos heig hbd hint hy.le

/-- Unconditional strict negativity $h'(y) < 0$ for all $y < b$ whenever $0 < \kappa$ and $h > 0$
on $(-\infty, b)$ with $h(b) = 0$, requiring no growth or integrability conditions at $-\infty$. -/
theorem deriv_dirichlet_eigenfunction_neg_of_pos (ε : ℝ) {σ κ b : ℝ} (hσ : σ ≠ 0) (hκ : 0 < κ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hb0 : h b = 0) (hpos : ∀ x < b, 0 < h x)
    (heig : ∀ x ≤ b, foldGenerator ε σ h x = -κ * h x) {y : ℝ} (hy : y < b) :
    deriv h y < 0 := by
  let ρ := foldStationaryDensity ε σ
  let J : ℝ → ℝ := fun x ↦ deriv h x * ρ x
  have hρ_c : Continuous ρ := (continuous_unnormStationaryWeight ε σ).div_const _
  have hJ_c : Continuous J := (hh.continuous_deriv one_le_two).mul hρ_c
  have hJ_anti : StrictAntiOn J (Iic b) := fun u hu v hv huv ↦ by
    have hfd : ∀ x ∈ uIcc u v, HasDerivAt J (-(2 * κ / σ ^ 2) * (h x * ρ x)) x := fun x hx ↦ by
      rw [uIcc_of_le huv.le] at hx
      exact hasDerivAt_deriv_mul_foldStationaryDensity hσ hh heig (hx.2.trans hv)
    have hint_c : Continuous (fun x ↦ -(2 * κ / σ ^ 2) * (h x * ρ x)) :=
      continuous_const.mul (hh.continuous.mul hρ_c)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hfd
      (hint_c.intervalIntegrable _ _)
    have hint_pos : 0 < ∫ x in u..v, h x * ρ x :=
      intervalIntegral.integral_pos huv (hh.continuous.mul hρ_c).continuousOn
        (fun x hx ↦ by
          rcases lt_or_eq_of_le (hx.2.trans hv) with hlt | heq
          · exact mul_nonneg (hpos x hlt).le (foldStationaryDensity_pos ε hσ x).le
          · rw [heq, hb0, zero_mul])
        ⟨u, ⟨le_rfl, huv.le⟩, mul_pos (hpos u (huv.trans_le hv)) (foldStationaryDensity_pos ε hσ u)⟩
    have heq_neg : ∫ x in u..v, -(2 * κ / σ ^ 2) * (h x * ρ x) =
        -(2 * κ / σ ^ 2) * ∫ x in u..v, h x * ρ x := intervalIntegral.integral_const_mul _ _
    rw [heq_neg] at hftc
    have hneg : J v - J u < 0 := by
      rw [← hftc]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (mul_pos two_pos hκ)
        (sq_pos_of_ne_zero hσ))) hint_pos
    linarith
  by_contra! hnn
  have hJy : 0 ≤ J y := mul_nonneg hnn (foldStationaryDensity_pos ε hσ y).le
  set x₀ := y - 1
  have hc : 0 < J x₀ := hJy.trans_lt (hJ_anti (by linarith : x₀ ≤ b) hy.le (by linarith))
  obtain ⟨L, hLx, hL⟩ := exists_inv_foldStationaryDensity_ge_one ε hσ x₀
  set a := L - (h x₀ / J x₀ + 1)
  have haL : a < L := by
    have : 0 < h x₀ / J x₀ + 1 := add_pos (div_pos (hpos x₀ (by linarith)) hc) zero_lt_one
    linarith
  have hda : ∀ x ∈ uIcc a x₀, HasDerivAt h (deriv h x) x := fun x _ ↦
    (hh.differentiable two_ne_zero x).hasDerivAt
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x (_ : x ∈ uIcc a L) ↦
    (hh.differentiable two_ne_zero x).hasDerivAt)
    ((hh.continuous_deriv one_le_two).intervalIntegrable a L)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x (_ : x ∈ uIcc L x₀) ↦
    (hh.differentiable two_ne_zero x).hasDerivAt)
    ((hh.continuous_deriv one_le_two).intervalIntegrable L x₀)
  have h1_ge : J x₀ * (L - a) ≤ ∫ x in a..L, deriv h x := by
    have hc_int : ∫ _ in a..L, J x₀ = J x₀ * (L - a) := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hc_int]
    refine intervalIntegral.integral_mono_on haL.le intervalIntegrable_const
      ((hh.continuous_deriv one_le_two).intervalIntegrable _ _) fun x hx ↦ ?_
    have hJx : J x₀ ≤ J x := by
      rcases eq_or_lt_of_le (hx.2.trans hLx) with rfl | hlt
      · exact le_rfl
      · exact (hJ_anti (hx.2.trans (hLx.trans (by linarith : x₀ ≤ b)))
          (by linarith : x₀ ≤ b) hlt).le
    have h1 : 1 ≤ (ρ x)⁻¹ := hL x hx.2
    have hJx_pos : 0 < J x := hc.trans_le hJx
    calc J x₀ ≤ J x := hJx
      _ = J x * 1 := (mul_one _).symm
      _ ≤ J x * (ρ x)⁻¹ := mul_le_mul_of_nonneg_left h1 hJx_pos.le
      _ = deriv h x := by
          dsimp [J]; rw [mul_assoc, mul_inv_cancel₀ (foldStationaryDensity_pos ε hσ x).ne', mul_one]
  have h2_ge : 0 ≤ ∫ x in L..x₀, deriv h x :=
    intervalIntegral.integral_nonneg hLx fun x hx ↦ by
      have hJx : J x₀ ≤ J x := by
        rcases eq_or_lt_of_le hx.2 with rfl | hlt
        · exact le_rfl
        · exact (hJ_anti (hx.2.trans (by linarith : x₀ ≤ b)) (by linarith : x₀ ≤ b) hlt).le
      exact (mul_nonneg_iff_of_pos_right (foldStationaryDensity_pos ε hσ x)).mp (hc.le.trans hJx)
  have hha_neg : h a < 0 := by
    have hprod : J x₀ * (L - a) = h x₀ + J x₀ := by dsimp [a]; field_simp [hc.ne']; ring
    linarith
  exact absurd (hpos a (by linarith)) hha_neg.not_gt

/-- Automatic strict eigenvalue positivity and flux decay at $-\infty$ for any bounded-above
positive $C^2$ Dirichlet eigenfunction of $K_\epsilon$ on $(-\infty, b]$ with $0 \le \kappa$. -/
theorem dirichlet_eigenvalue_pos_and_flux_tendsto_of_bddAbove (ε : ℝ) {σ κ b M : ℝ}
    (hσ : σ ≠ 0) (hκ : 0 ≤ κ) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hb0 : h b = 0)
    (hpos : ∀ x < b, 0 < h x) (hbdd : ∀ x ≤ b, h x ≤ M)
    (heig : ∀ x ≤ b, foldGenerator ε σ h x = -κ * h x) :
    0 < κ ∧
    Tendsto (fun l ↦ deriv h l * foldStationaryDensity ε σ l) atBot (𝓝 0) ∧
    IntegrableOn (fun x ↦ h x * foldStationaryDensity ε σ x) (Iic b) := by
  let ρ := foldStationaryDensity ε σ
  let J : ℝ → ℝ := fun x ↦ deriv h x * ρ x
  have hρ_c : Continuous ρ := (continuous_unnormStationaryWeight ε σ).div_const _
  have hint_prod : IntegrableOn (fun x ↦ h x * ρ x) (Iic b) := by
    have hρ_int : IntegrableOn ρ (Iic b) := by
      have heq : (ρ : ℝ → ℝ) =
          fun x ↦ (stationaryPartition ε σ)⁻¹ * unnormStationaryWeight ε σ x :=
        funext fun x ↦ by
          dsimp only [ρ]; rw [foldStationaryDensity_def]; exact div_eq_inv_mul _ _
      rw [heq]; exact (integrable_unnormStationaryWeight ε hσ).integrableOn.const_mul _
    refine (hρ_int.const_mul (max M 0)).mono'
      (hh.continuous.mul hρ_c).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Iic]
    refine ae_of_all _ fun x hx ↦ ?_
    have hhx : 0 ≤ h x := by
      rcases lt_or_eq_of_le hx with hlt | rfl
      · exact (hpos x hlt).le
      · rw [hb0]
    rw [Real.norm_of_nonneg (mul_nonneg hhx (foldStationaryDensity_pos ε hσ x).le)]
    exact mul_le_mul_of_nonneg_right ((hbdd x hx).trans (le_max_left M 0))
      (foldStationaryDensity_pos ε hσ x).le
  have hκ_pos : 0 < κ := by
    by_contra! hkle
    have hκ0 : κ = 0 := le_antisymm hkle hκ
    have hJ_const : ∀ x ≤ b, J x = J b := fun x hxb ↦ by
      have hfd : ∀ y ∈ uIcc x b, HasDerivAt J 0 y := fun y hy ↦ by
        rw [uIcc_of_le hxb] at hy
        simpa [hκ0] using hasDerivAt_deriv_mul_foldStationaryDensity hσ hh heig hy.2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hfd intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hftc
      linarith
    rcases lt_trichotomy (J b) 0 with hJneg | hJ0 | hJpos
    · obtain ⟨L, hLb, hL⟩ := exists_inv_foldStationaryDensity_ge_one ε hσ (b - 1)
      set a := L - (M - h L + 1) / (-J b)
      have haL : a < L := by
        dsimp [a]
        have h1 : 0 < M - h L + 1 := by linarith [hbdd L (by linarith [hLb])]
        have h2 : 0 < -J b := neg_pos.mpr hJneg
        linarith [div_pos h1 h2]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x (_ : x ∈ uIcc a L) ↦
        (hh.differentiable two_ne_zero x).hasDerivAt.neg)
        ((hh.continuous_deriv one_le_two).neg.intervalIntegrable a L)
      have hint_ge : (-J b) * (L - a) ≤ ∫ x in a..L, -deriv h x := by
        have hc : ∫ _ in a..L, -J b = (-J b) * (L - a) := by
          simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [← hc]
        refine intervalIntegral.integral_mono_on haL.le intervalIntegrable_const
          ((hh.continuous_deriv one_le_two).neg.intervalIntegrable _ _) fun x hx ↦ ?_
        have hJx : J x = J b := hJ_const x (by linarith [hx.2, hLb])
        have hdh : -deriv h x = (-J b) * (ρ x)⁻¹ := by
          have hJx' : deriv h x * ρ x = J b := hJx
          rw [← hJx', neg_mul, mul_assoc,
            mul_inv_cancel₀ (foldStationaryDensity_pos ε hσ x).ne', mul_one]
        rw [hdh]
        exact le_mul_of_one_le_right (neg_pos.mpr hJneg).le (hL x hx.2)
      have hprod : (-J b) * (L - a) = M - h L + 1 := by
        dsimp [a]; field_simp [hJneg.ne]; ring
      dsimp only [Pi.neg_apply] at hftc
      linarith [hbdd a (show a ≤ b by linarith [haL, hLb])]
    · have hd0 : ∀ x ∈ uIcc (b - 1) b, HasDerivAt h 0 x := fun x hx ↦ by
        rw [uIcc_of_le (by linarith)] at hx
        have hJx := hJ_const x hx.2
        rw [hJ0] at hJx
        have hdx : deriv h x = 0 := (mul_eq_zero.mp hJx).resolve_right
          (foldStationaryDensity_pos ε hσ x).ne'
        exact hdx ▸ (hh.differentiable two_ne_zero x).hasDerivAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd0 intervalIntegrable_const
      simp only [intervalIntegral.integral_zero, hb0, zero_sub] at hftc
      have hb1 := hpos (b - 1) (by linarith)
      linarith
    · obtain ⟨L, hLb, hL⟩ := exists_inv_foldStationaryDensity_ge_one ε hσ (b - 1)
      set a := L - (h L / J b + 1)
      have haL : a < L := by
        dsimp [a]
        have h1 : 0 < h L / J b + 1 :=
          add_pos (div_pos (hpos L (by linarith [hLb])) hJpos) zero_lt_one
        linarith
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x (_ : x ∈ uIcc a L) ↦
        (hh.differentiable two_ne_zero x).hasDerivAt)
        ((hh.continuous_deriv one_le_two).intervalIntegrable a L)
      have hint_ge : J b * (L - a) ≤ ∫ x in a..L, deriv h x := by
        have hc : ∫ _ in a..L, J b = J b * (L - a) := by
          simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [← hc]
        refine intervalIntegral.integral_mono_on haL.le intervalIntegrable_const
          ((hh.continuous_deriv one_le_two).intervalIntegrable _ _) fun x hx ↦ ?_
        have hJx : J x = J b := hJ_const x (by linarith [hx.2, hLb])
        have hdh : deriv h x = J b * (ρ x)⁻¹ := by
          have hJx' : deriv h x * ρ x = J b := hJx
          rw [← hJx', mul_assoc,
            mul_inv_cancel₀ (foldStationaryDensity_pos ε hσ x).ne', mul_one]
        rw [hdh]
        exact le_mul_of_one_le_right hJpos.le (hL x hx.2)
      have hprod : J b * (L - a) = h L + J b := by
        dsimp [a]; field_simp [hJpos.ne']; ring
      have hha : h a < 0 := by linarith
      exact absurd (hpos a (by linarith [haL, hLb])) hha.not_gt
  have hJ_anti : AntitoneOn J (Iic b) := fun u hu v hv huv ↦ by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · have hfd : ∀ x ∈ uIcc u v, HasDerivAt J (-(2 * κ / σ ^ 2) * (h x * ρ x)) x := fun x hx ↦ by
        rw [uIcc_of_le hlt.le] at hx
        exact hasDerivAt_deriv_mul_foldStationaryDensity hσ hh heig (hx.2.trans hv)
      have hint_c : Continuous (fun x ↦ -(2 * κ / σ ^ 2) * (h x * ρ x)) :=
        continuous_const.mul (hh.continuous.mul hρ_c)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hfd
        (hint_c.intervalIntegrable _ _)
      have hnn : 0 ≤ ∫ x in u..v, h x * ρ x :=
        intervalIntegral.integral_nonneg hlt.le fun x hx ↦ by
          rcases lt_or_eq_of_le (hx.2.trans hv) with hltx | rfl
          · exact mul_nonneg (hpos x hltx).le (foldStationaryDensity_pos ε hσ x).le
          · rw [hb0, zero_mul]
      have heq_neg : ∫ x in u..v, -(2 * κ / σ ^ 2) * (h x * ρ x) =
          -(2 * κ / σ ^ 2) * ∫ x in u..v, h x * ρ x := intervalIntegral.integral_const_mul _ _
      rw [heq_neg] at hftc
      have hle0 : J v - J u ≤ 0 := by
        rw [← hftc]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos (mul_pos two_pos hκ_pos)
          (sq_pos_of_ne_zero hσ)).le) hnn
      linarith
  have hJ_neg : ∀ x < b, J x < 0 := fun x hx ↦
    mul_neg_of_neg_of_pos (deriv_dirichlet_eigenfunction_neg_of_pos ε hσ hκ_pos hh hb0 hpos heig hx)
      (foldStationaryDensity_pos ε hσ x)
  have hS_ne : (J '' Iio b).Nonempty := ⟨J (b - 1), b - 1, show b - 1 < b by linarith, rfl⟩
  have hS_bdd : BddAbove (J '' Iio b) := ⟨0, fun _ ⟨x, hx, he⟩ ↦ he ▸ (hJ_neg x hx).le⟩
  set Llim := sSup (J '' Iio b)
  have hLlim_le : Llim ≤ 0 := csSup_le hS_ne fun _ ⟨x, hx, he⟩ ↦ he ▸ (hJ_neg x hx).le
  have htend_L : Tendsto J atBot (𝓝 Llim) := by
    rw [Metric.tendsto_nhds]
    intro ε₁ hε₁
    obtain ⟨_, ⟨y, hyb, rfl⟩, hy_lt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self Llim hε₁)
    filter_upwards [eventually_le_atBot y] with l hly
    have hyl : J y ≤ J l := hJ_anti (hly.trans (le_of_lt hyb)) (le_of_lt hyb) hly
    have hlL : J l ≤ Llim := le_csSup hS_bdd ⟨l, hly.trans_lt hyb, rfl⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlL)]
    linarith
  have hLlim0 : Llim = 0 := by
    by_contra! hne
    have hLneg : Llim < 0 := lt_of_le_of_ne hLlim_le hne
    obtain ⟨L₀, hL₀, hinv⟩ := exists_inv_foldStationaryDensity_ge_one ε hσ (b - 1)
    set a := L₀ - (M - h L₀ + 1) / (-Llim)
    have haL : a < L₀ := by
      dsimp [a]
      have h1 : 0 < M - h L₀ + 1 := by linarith [hbdd L₀ (by linarith [hL₀])]
      have h2 : 0 < -Llim := neg_pos.mpr hLneg
      linarith [div_pos h1 h2]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x (_ : x ∈ uIcc a L₀) ↦
      (hh.differentiable two_ne_zero x).hasDerivAt.neg)
      ((hh.continuous_deriv one_le_two).neg.intervalIntegrable a L₀)
    have hint_ge : (-Llim) * (L₀ - a) ≤ ∫ x in a..L₀, -deriv h x := by
      have hc : ∫ _ in a..L₀, -Llim = (-Llim) * (L₀ - a) := by
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      refine intervalIntegral.integral_mono_on haL.le intervalIntegrable_const
        ((hh.continuous_deriv one_le_two).neg.intervalIntegrable _ _) fun x hx ↦ ?_
      have hJx : J x ≤ Llim := le_csSup hS_bdd ⟨x, show x < b by linarith [hx.2, hL₀], rfl⟩
      have hdh : -deriv h x = (-J x) * (ρ x)⁻¹ := by
        dsimp [J]
        rw [neg_mul, mul_assoc, mul_inv_cancel₀ (foldStationaryDensity_pos ε hσ x).ne', mul_one]
      rw [hdh]
      exact (mul_le_mul_of_nonneg_right (by linarith) (foldStationaryDensity_pos ε hσ x
        |> inv_pos.mpr |>.le)).trans' (le_mul_of_one_le_right (neg_pos.mpr hLneg).le
        (hinv x hx.2))
    have hprod : (-Llim) * (L₀ - a) = M - h L₀ + 1 := by
      dsimp [a]; field_simp [(neg_pos.mpr hLneg).ne']; ring
    dsimp only [Pi.neg_apply] at hftc
    linarith [hbdd a (show a ≤ b by linarith [haL, hL₀])]
  rw [hLlim0] at htend_L
  exact ⟨hκ_pos, htend_L, hint_prod⟩

/-- Uniqueness of the positive Dirichlet eigenvalue on $(-\infty, b]$ via Feller IBP. -/
theorem dirichlet_eigenvalue_eq_of_positive (ε : ℝ) {σ κ₁ κ₂ b : ℝ} (hσ : σ ≠ 0)
    {h₁ h₂ : ℝ → ℝ} (hh₁ : ContDiff ℝ 2 h₁) (hh₂ : ContDiff ℝ 2 h₂)
    (hb₁ : h₁ b = 0) (hb₂ : h₂ b = 0) (hpos₁ : ∀ x < b, 0 < h₁ x) (hpos₂ : ∀ x < b, 0 < h₂ x)
    (heig₁ : ∀ x ≤ b, foldGenerator ε σ h₁ x = -κ₁ * h₁ x)
    (heig₂ : ∀ x ≤ b, foldGenerator ε σ h₂ x = -κ₂ * h₂ x)
    (hbd₁ : Tendsto (fun l ↦ h₂ l * deriv h₁ l * foldStationaryDensity ε σ l) atBot (𝓝 0))
    (hbd₂ : Tendsto (fun l ↦ h₁ l * deriv h₂ l * foldStationaryDensity ε σ l) atBot (𝓝 0))
    (hint : IntegrableOn (fun x ↦ h₁ x * h₂ x * foldStationaryDensity ε σ x) (Iic b)) :
    κ₁ = κ₂ := by
  let ρ := foldStationaryDensity ε σ
  have hd_int : (fun l : ℝ ↦ (κ₁ - κ₂) * ∫ x in l..b, h₁ x * h₂ x * ρ x) =ᶠ[atBot]
      fun l ↦ (σ ^ 2 / 2) * (h₂ l * deriv h₁ l * ρ l - h₁ l * deriv h₂ l * ρ l) :=
    (eventually_le_atBot b).mono fun l hlb ↦ by
      have hi1 := feller_eigen_ibp_on_Icc hσ hlb hh₁ hh₂.continuous.continuousOn
        (hh₂.continuous_deriv one_le_two).continuousOn
        (fun x _ ↦ (hh₂.differentiable two_ne_zero x).hasDerivAt)
        (fun x hx ↦ heig₁ x hx.2)
      have hi2 := feller_eigen_ibp_on_Icc hσ hlb hh₂ hh₁.continuous.continuousOn
        (hh₁.continuous_deriv one_le_two).continuousOn
        (fun x _ ↦ (hh₁.differentiable two_ne_zero x).hasDerivAt)
        (fun x hx ↦ heig₂ x hx.2)
      rw [hb₂, zero_mul, zero_mul, sub_zero] at hi1
      rw [hb₁, zero_mul, zero_mul, sub_zero] at hi2
      have hcomm1 : ∫ x in l..b, h₂ x * h₁ x * ρ x = ∫ x in l..b, h₁ x * h₂ x * ρ x :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      have hcomm2 : ∫ x in l..b, deriv h₂ x * deriv h₁ x * ρ x =
          ∫ x in l..b, deriv h₁ x * deriv h₂ x * ρ x :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hcomm1, hcomm2] at hi1
      linarith
  have hl := ((intervalIntegral_tendsto_integral_Iic b hint tendsto_id).const_mul (κ₁ - κ₂)).congr'
    hd_int
  have hr : Tendsto (fun l ↦ (σ ^ 2 / 2) * (h₂ l * deriv h₁ l * ρ l - h₁ l * deriv h₂ l * ρ l))
      atBot (𝓝 0) := by
    simpa using (hbd₁.sub hbd₂).const_mul (σ ^ 2 / 2)
  have h0 := tendsto_nhds_unique hl hr
  have hρ_c : Continuous ρ := (continuous_unnormStationaryWeight ε σ).div_const _
  have hpos_int : 0 < ∫ x in Iic b, h₁ x * h₂ x * ρ x :=
    setIntegral_Iic_pos_of_cont b ((hh₁.continuous.mul hh₂.continuous).mul hρ_c)
      (fun x hx ↦ by
        rcases lt_or_eq_of_le hx with hlt | rfl
        · exact mul_nonneg (mul_nonneg (hpos₁ x hlt).le (hpos₂ x hlt).le)
            (foldStationaryDensity_pos ε hσ x).le
        · simp [hb₁, hb₂])
      ⟨b - 1, by linarith, mul_pos (mul_pos (hpos₁ (b - 1) (by linarith))
        (hpos₂ (b - 1) (by linarith))) (foldStationaryDensity_pos ε hσ _)⟩ hint
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hpos_int.ne')

/-- Sturm--Liouville Feller flux identity in scale/speed coordinates on $(-\infty, y]$. -/
lemma feller_dirichlet_flux_scaleSpeed_eq (ε : ℝ) {σ κ b : ℝ} (hσ : σ ≠ 0)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (heig : ∀ x ≤ b, foldGenerator ε σ h x = -κ * h x)
    (hbd : Tendsto (fun l ↦ deriv h l * foldStationaryDensity ε σ l) atBot (𝓝 0))
    (hint : IntegrableOn (fun x ↦ h x * foldStationaryDensity ε σ x) (Iic b))
    {y : ℝ} (hy : y ≤ b) :
    -deriv h y = κ * ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε) y *
      ∫ z in Iic y, ProbabilityTheory.speedDensity (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε) z *
        h z := by
  let s' := ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε)
  let m := ProbabilityTheory.speedDensity (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε)
  have hf := feller_flux_dirichlet_eigenfunction_Iic ε hσ hh
    (fun x hx ↦ heig x (hx.trans hy)) hbd (hint.mono_set (Iic_subset_Iic.mpr hy))
  have hsm : ∀ z, foldStationaryDensity ε σ z =
      (foldStationaryDensity ε σ y * s' y) * ((σ ^ 2 / 2) * m z) := fun z ↦ by
    dsimp only [m, s']
    rw [speedDensity_foldDrift ε hσ, scaleDeriv_foldDrift, foldStationaryDensity_def]
    dsimp only
    simp only [unnormStationaryWeight_apply]
    have hZ := (stationaryPartition_pos ε hσ).ne'
    have hexp : Real.exp (-2 * foldPotential ε z / σ ^ 2) =
        (Real.exp (-2 * foldPotential ε y / σ ^ 2) *
          Real.exp (2 * (foldPotential ε y - foldPotential ε (leftWell ε)) / σ ^ 2)) *
        Real.exp (-2 * (foldPotential ε z - foldPotential ε (leftWell ε)) / σ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hexp]; field_simp [hσ, hZ]
  have hcongr : ∫ z in Iic y, h z * foldStationaryDensity ε σ z =
      (foldStationaryDensity ε σ y * s' y * (σ ^ 2 / 2)) * ∫ z in Iic y, m z * h z := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun z _ ↦ ?_
    rw [hsm z]; ring
  rw [hcongr] at hf
  have hres : -(σ ^ 2 / 2 * foldStationaryDensity ε σ y) * deriv h y =
      (σ ^ 2 / 2 * foldStationaryDensity ε σ y) * (κ * s' y * ∫ z in Iic y, m z * h z) := by
    calc -(σ ^ 2 / 2 * foldStationaryDensity ε σ y) * deriv h y
        = -(σ ^ 2 / 2) * deriv h y * foldStationaryDensity ε σ y := by ring
      _ = κ * ((foldStationaryDensity ε σ y * s' y * (σ ^ 2 / 2)) *
            ∫ z in Iic y, m z * h z) := hf.symm
      _ = (σ ^ 2 / 2 * foldStationaryDensity ε σ y) *
            (κ * s' y * ∫ z in Iic y, m z * h z) := by ring
  nlinarith [mul_pos (div_pos (sq_pos_of_ne_zero hσ) zero_lt_two)
    (foldStationaryDensity_pos ε hσ y)]

/-- Sturm--Liouville Feller integral representation of a Dirichlet eigenfunction on `(-∞, b]` and
lower bound on `κ` in terms of `foldFellerEscapeRate`. -/
theorem dirichlet_eigenvalue_ge_fellerEscapeRate (ε : ℝ) {σ κ b H₀ : ℝ} (hσ : σ ≠ 0)
    (hb : leftWell ε < b) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hb0 : h b = 0)
    (hκ : 0 < κ) (heig : ∀ x ≤ b, foldGenerator ε σ h x = -κ * h x)
    (hbd : Tendsto (fun l ↦ deriv h l * foldStationaryDensity ε σ l) atBot (𝓝 0))
    (hint : IntegrableOn (fun x ↦ h x * foldStationaryDensity ε σ x) (Iic b))
    (hH₀_pos : 0 < H₀) (hH₀ : ∀ z ≤ b, h z ≤ H₀) :
    (h (leftWell ε) / H₀) * foldFellerEscapeRate ε σ b ≤ κ := by
  let s' := ProbabilityTheory.scaleDeriv (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε)
  let m := ProbabilityTheory.speedDensity (foldDrift ε) (fun _ ↦ σ ^ 2) (leftWell ε)
  have hflux_eq : ∀ y ≤ b, -deriv h y = κ * s' y * ∫ z in Iic y, m z * h z := fun y hy ↦
    feller_dirichlet_flux_scaleSpeed_eq ε hσ hh heig hbd hint hy
  have hm_eq : m = fun z ↦ (2 / σ ^ 2 * Real.exp (2 * foldPotential ε (leftWell ε) / σ ^ 2)) *
      Real.exp (-2 * foldPotential ε z / σ ^ 2) := funext fun z ↦ by
    dsimp [m]; rw [speedDensity_foldDrift ε hσ, mul_assoc, ← Real.exp_add]
    congr 2; simp only [foldPotential_apply]; ring
  have hm_pos : ∀ z, 0 < m z := fun z ↦ by rw [hm_eq]; positivity
  have hI_le : ∀ y ≤ b, ∫ z in Iic y, m z * h z ≤ H₀ * ∫ z in Iic b, m z := fun y hy ↦ by
    have hm_int : IntegrableOn m (Iic b) := by
      rw [hm_eq]
      exact ((integrableOn_Iic_exp_neg_sub ε 0 hσ b).congr_fun
        (fun z _ ↦ by congr 1; ring) measurableSet_Iic).const_mul _
    have hmh_int : IntegrableOn (fun z ↦ m z * h z) (Iic y) := by
      have : (fun z ↦ m z * h z) = fun z ↦
          ((2 / σ ^ 2) * Real.exp (2 * foldPotential ε (leftWell ε) / σ ^ 2) *
            stationaryPartition ε σ) * (h z * foldStationaryDensity ε σ z) := funext fun z ↦ by
        rw [hm_eq, foldStationaryDensity_def]; dsimp only; rw [unnormStationaryWeight_apply]
        have hZ := (stationaryPartition_pos ε hσ).ne'
        field_simp [hZ, hσ]
      rw [this]
      exact (hint.mono_set (Iic_subset_Iic.mpr hy)).const_mul _
    calc ∫ z in Iic y, m z * h z
        ≤ ∫ z in Iic y, H₀ * m z := by
          refine setIntegral_mono_on hmh_int
            (hm_int.mono_set (Iic_subset_Iic.mpr hy) |>.const_mul _)
            measurableSet_Iic fun z (hz : z ≤ y) ↦ ?_
          exact (mul_le_mul_of_nonneg_left (hH₀ z (hz.trans hy)) (hm_pos z).le).trans_eq
            (mul_comm _ _)
      _ = H₀ * ∫ z in Iic y, m z := integral_const_mul _ _
      _ ≤ H₀ * ∫ z in Iic b, m z := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hm_int ?_
            (Eventually.of_forall (Iic_subset_Iic.mpr hy))) hH₀_pos.le
          exact (ae_restrict_iff' measurableSet_Iic).mpr (ae_of_all _ fun z _ ↦ (hm_pos z).le)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ (hh.differentiable two_ne_zero y).hasDerivAt.neg)
    ((hh.continuous_deriv one_le_two).neg.intervalIntegrable (leftWell ε) b)
  dsimp only [Pi.neg_apply] at hftc
  rw [hb0, neg_zero, zero_sub, neg_neg] at hftc
  have hs_c : Continuous s' :=
    ProbabilityTheory.continuous_scaleDeriv (continuous_foldDrift ε) continuous_const
      (fun _ ↦ sq_pos_of_ne_zero hσ) (leftWell ε)
  have hle_top : h (leftWell ε) ≤ (κ * H₀ * ∫ z in Iic b, m z) * ∫ y in leftWell ε..b, s' y := by
    calc h (leftWell ε)
        = ∫ y in leftWell ε..b, -deriv h y := hftc.symm
      _ ≤ ∫ y in leftWell ε..b, κ * s' y * (H₀ * ∫ z in Iic b, m z) := by
          refine intervalIntegral.integral_mono_on hb.le
            ((hh.continuous_deriv one_le_two).neg.intervalIntegrable _ _)
            (((hs_c.const_mul κ).mul_const _).intervalIntegrable _ _) fun y hy ↦ ?_
          rw [hflux_eq y hy.2]
          exact mul_le_mul_of_nonneg_left (hI_le y hy.2)
            (mul_nonneg hκ.le (ProbabilityTheory.scaleDeriv_pos _ _ _ _).le)
      _ = (κ * H₀ * ∫ z in Iic b, m z) * ∫ y in leftWell ε..b, s' y := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hs_pos : 0 < ∫ y in leftWell ε..b, s' y :=
    intervalIntegral.integral_pos hb hs_c.continuousOn
      (fun y _ ↦ (ProbabilityTheory.scaleDeriv_pos _ _ _ _).le)
      ⟨leftWell ε, ⟨le_rfl, hb.le⟩, ProbabilityTheory.scaleDeriv_pos _ _ _ _⟩
  have hm_int_pos : 0 < ∫ z in Iic b, m z := by
    rw [hm_eq, integral_const_mul]
    have h2 : 0 < ∫ z in Iic b, Real.exp (-2 * foldPotential ε z / σ ^ 2) :=
      setIntegral_Iic_pos_of_cont b (continuous_exp_fold ε (-2) σ)
        (fun _ _ ↦ (Real.exp_pos _).le) ⟨b - 1, by linarith, Real.exp_pos _⟩
        ((integrableOn_Iic_exp_neg_sub ε 0 hσ b).congr_fun
          (fun z _ ↦ by simp [sub_zero]) measurableSet_Iic)
    positivity
  rw [foldFellerEscapeRate_def]
  change (h (leftWell ε) / H₀) * ((∫ y in leftWell ε..b, s' y) * ∫ z in Iic b, m z)⁻¹ ≤ κ
  have hden_pos : 0 < H₀ * ((∫ y in leftWell ε..b, s' y) * ∫ z in Iic b, m z) :=
    mul_pos hH₀_pos (mul_pos hs_pos hm_int_pos)
  have h1 : (h (leftWell ε) / H₀) * ((∫ y in leftWell ε..b, s' y) * ∫ z in Iic b, m z)⁻¹ =
      h (leftWell ε) / (H₀ * ((∫ y in leftWell ε..b, s' y) * ∫ z in Iic b, m z)) := by ring
  rw [h1, div_le_iff₀ hden_pos]
  linarith

end DirichletEigenvalueKramersBridge

end Papers.arxiv_2609_02614
end
end
