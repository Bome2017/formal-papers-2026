module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Felipe Quintino, "Exact
   finite-sample bias, variance, and MSE of normalized scale-invariant inequality indices under
   Gamma mixture models", arXiv:2610.05621, https://arxiv.org/abs/2610.05621. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.ConeHom
public import PaperLib.Statistics.Asymptotic.UStatisticMoment
public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Mixture.Basic

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Pi

/-!
# Gamma Mixture Models and Normalized Scale-Invariant Inequality Indices

Core definitions and foundational properties for normalized scale-invariant inequality indices
(NSIIs) and their $U$-statistic ratio estimators under finite Gamma mixture models with a common
rate parameter (`arXiv:2610.05621`).

## Main declarations

- `IsGammaMixtureParams`, `gammaMixturePDFReal`, `gammaMixtureMeasure`: valid finite Gamma mixture
  parameters $(\pi, \alpha, \lambda)$, probability density function, and canonical mixture measure
  built on `TauCeti.Probability.finiteMixtureMeasure` and `ProbabilityTheory.gammaMeasure`.
- `latentGammaPairMeasure`, `IsLatentGammaMixtureSample`, `IsGammaMixtureSample`,
  `hasLaw_pair_sum_ite_gamma`, `hasLaw_sum_ite_gamma_eq_gammaMixtureMeasure`,
  `isLatentGammaMixtureSample_of_sum_ite_gamma`: joint latent categorical-Gamma coupling
  $(Y_i, X_i)$, i.i.d. Gamma mixture sample predicates, canonical product-measure realizations, and
  the latent stochastic sum representation $X_i = \sum_{r=1}^\ell \mathbf{1}_{\{Y_i = r\}} Z_{ir}$.
- `posOrthant`, `nsiiConst`, `IsNSIIGenerator`, `posSymKernel`: positive orthant $(0, \infty)^m$
  (via `Real.openPosOrthant`), sharp normalizing constant $C_g$, NSII generator conditions
  `(A1)`--`(A2)`, and canonical nonnegative symmetric extension.
- `nsii`, `sampleMean`, `uStat`, `nsiiEstimator`, `nsiiEstimatorBias`, `nsiiEstimatorMSE`,
  `dirichletExpectation`: population NSII $I(g)$, sample mean $\overline{X}$ (via
  `ProbabilityTheory.sampleMean`), $U$-statistic $U_n(g)$, natural estimator $\widehat{I(g)}$,
  finite-sample bias and MSE, and Dirichlet expectation functional.
- `nsii_nonneg`, `nsii_le_one`, `nsii_dirac_eq_zero`, `nsii_map_ae_const_eq_zero`,
  `nsii_map_const_mul`: normalization bounds $0 \le I(g) \le 1$, vanishing under degenerate
  positive laws, and scale invariance $I(g; cX) = I(g; X)$.

## Source correspondence

Source: `NPRI_paper.tex` (`arXiv:2610.05621`).

- Equation `\label{eq:gamma-mixture}`, mean formula, and latent sum representation
  `\label{representation-X-i}` (lines 257--323): `IsGammaMixtureParams`, `gammaMixturePDFReal`,
  `gammaMixtureMeasure`, `gammaMixturePDFReal_of_pos`, `integral_id_gammaMixtureMeasure`,
  `IsLatentGammaMixtureSample`, `IsGammaMixtureSample`, `hasLaw_pair_sum_ite_gamma`,
  `hasLaw_sum_ite_gamma_eq_gammaMixtureMeasure`, `isLatentGammaMixtureSample_of_sum_ite_gamma`.
- Conditions `(A1)`--`(A2)` and Equation `\label{eq:index}` (lines 325--380): `nsiiConst`,
  `IsNSIIGenerator`, `nsii`, `nsii_nonneg`, `nsii_le_one`, `nsii_dirac_eq_zero`,
  `nsii_map_ae_const_eq_zero`, `nsii_map_const_mul`.
- Equations `\label{eq:Us}` and `\label{eq:Tn}` (lines 513--530): `uStat`, `sampleMean`,
  `nsiiEstimator`, `nsiiEstimatorBias`, `nsiiEstimatorMSE`, `dirichletExpectation`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_05621

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Finite Gamma Mixture Model with Common Rate -/

/-- Valid parameter tuple $(\pi, \alpha, \lambda)$ for a finite $\ell$-component Gamma mixture
with strictly positive mixing weights $\pi_r > 0$ ($\sum_{r=1}^\ell \pi_r = 1$), strictly positive
shape parameters $\alpha_r > 0$, and common rate $\lambda > 0$. -/
structure IsGammaMixtureParams {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ)
    (lam : ℝ) : Prop where
  /-- Every component mixing weight is strictly positive. -/
  weights_pos : ∀ r : Fin ℓ, 0 < π.weights r
  /-- Every component shape parameter is strictly positive. -/
  alpha_pos : ∀ r : Fin ℓ, 0 < α r
  /-- The common rate parameter is strictly positive. -/
  lam_pos : 0 < lam

/-- Defining characterization of `IsGammaMixtureParams`. -/
theorem isGammaMixtureParams_def {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ}
    {lam : ℝ} :
    IsGammaMixtureParams π α lam ↔
      (∀ r : Fin ℓ, 0 < π.weights r) ∧ (∀ r : Fin ℓ, 0 < α r) ∧ 0 < lam :=
  ⟨fun h ↦ ⟨h.weights_pos, h.alpha_pos, h.lam_pos⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

@[simp]
theorem isGammaMixtureParams_iff {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ}
    {lam : ℝ} :
    IsGammaMixtureParams π α lam ↔
      (∀ r : Fin ℓ, 0 < π.weights r) ∧ (∀ r : Fin ℓ, 0 < α r) ∧ 0 < lam :=
  isGammaMixtureParams_def

theorem sum_pi_weights_real {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ)) :
    ∑ r : Fin ℓ, (π.weights r : ℝ) = 1 := by
  exact_mod_cast π.total_of_fintype

theorem IsGammaMixtureParams.pi_real_pos {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) (r : Fin ℓ) :
    0 < (π.weights r : ℝ) :=
  NNReal.coe_pos.mpr (hθ.weights_pos r)

theorem IsGammaMixtureParams.nonempty_fin {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (_hθ : IsGammaMixtureParams π α lam) : Nonempty (Fin ℓ) :=
  π.nonempty

theorem IsGammaMixtureParams.ell_pos {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) : 0 < ℓ :=
  Fin.pos hθ.nonempty_fin.some

theorem IsGammaMixtureParams.weighted_alpha_pos {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) :
    0 < ∑ r : Fin ℓ, (π.weights r : ℝ) * α r := by
  obtain ⟨r₀⟩ := hθ.nonempty_fin
  exact Finset.sum_pos (fun r _ ↦ mul_pos (hθ.pi_real_pos r) (hθ.alpha_pos r))
    ⟨r₀, Finset.mem_univ _⟩

theorem IsGammaMixtureParams.alpha_min_pos {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) :
    ∃ a_min : ℝ, 0 < a_min ∧ ∀ r : Fin ℓ, a_min ≤ α r := by
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty :=
    let ⟨r₀⟩ := hθ.nonempty_fin; ⟨r₀, Finset.mem_univ r₀⟩
  refine ⟨Finset.univ.inf' hne α, ?_, fun r ↦ Finset.inf'_le α (Finset.mem_univ r)⟩
  rw [Finset.lt_inf'_iff]
  intro r _
  exact hθ.alpha_pos r

/-- Real probability density function $f_X(x; \boldsymbol{\theta})$ of the finite Gamma mixture
model with mixing weights $\pi$, shape parameters $\alpha$, and common rate $\lambda$. -/
noncomputable def gammaMixturePDFReal {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ)
    (lam x : ℝ) : ℝ :=
  ∑ r : Fin ℓ, (π.weights r : ℝ) * gammaPDFReal (α r) lam x

/-- Defining formula for `gammaMixturePDFReal`. -/
theorem gammaMixturePDFReal_def {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ)
    (lam x : ℝ) :
    gammaMixturePDFReal π α lam x =
      ∑ r : Fin ℓ, (π.weights r : ℝ) * gammaPDFReal (α r) lam x := by rfl

@[simp]
theorem gammaMixturePDFReal_apply {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ)
    (lam x : ℝ) :
    gammaMixturePDFReal π α lam x =
      ∑ r : Fin ℓ, (π.weights r : ℝ) * gammaPDFReal (α r) lam x := by rfl

/-- Explicit form of `gammaMixturePDFReal` on $(0, \infty)$ matching `\label{eq:gamma-mixture}`. -/
theorem gammaMixturePDFReal_of_pos {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ)
    (lam : ℝ) {x : ℝ} (hx : 0 < x) :
    gammaMixturePDFReal π α lam x =
      ∑ r : Fin ℓ, (π.weights r : ℝ) *
        (lam ^ α r / Real.Gamma (α r) * x ^ (α r - 1) * Real.exp (-(lam * x))) := by
  simp_rw [gammaMixturePDFReal_def, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]

/-- Canonical probability measure of the finite Gamma mixture $\mathrm{GM}(\boldsymbol{\theta})$,
defined as `TauCeti.Probability.finiteMixtureMeasure` of `ProbabilityTheory.gammaMeasure`. -/
noncomputable def gammaMixtureMeasure {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ)
    (lam : ℝ) : Measure ℝ :=
  finiteMixtureMeasure π (fun r ↦ gammaMeasure (α r) lam)

/-- Defining formula for `gammaMixtureMeasure`. -/
theorem gammaMixtureMeasure_def {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ)
    (lam : ℝ) :
    gammaMixtureMeasure π α lam = finiteMixtureMeasure π (fun r ↦ gammaMeasure (α r) lam) := by rfl

theorem isProbabilityMeasure_gammaMixtureMeasure {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) :
    IsProbabilityMeasure (gammaMixtureMeasure π α lam) := by
  have hprob : ∀ r : Fin ℓ, IsProbabilityMeasure (gammaMeasure (α r) lam) :=
    fun r ↦ isProbabilityMeasure_gammaMeasure (hθ.alpha_pos r) hθ.lam_pos
  rw [gammaMixtureMeasure_def]
  infer_instance

/-- The finite Gamma mixture measure has Lebesgue density `gammaMixturePDFReal`. -/
theorem gammaMixtureMeasure_eq_withDensity_ofReal {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) :
    gammaMixtureMeasure π α lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (gammaMixturePDFReal π α lam x) := by
  rw [gammaMixtureMeasure_def, finiteMixtureMeasure_def]
  ext s hs
  rw [_root_.sum_apply, withDensity_apply _ hs]
  simp_rw [_root_.smul_apply, smul_eq_mul,
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal, withDensity_apply _ hs]
  have h_ae_sum :
      (fun x ↦ ENNReal.ofReal (gammaMixturePDFReal π α lam x)) =
        fun x ↦ ∑ r : Fin ℓ, (π.weights r : ℝ≥0∞) *
          ENNReal.ofReal (gammaPDFReal (α r) lam x) := by
    ext x
    rw [gammaMixturePDFReal_def, ENNReal.ofReal_sum_of_nonneg (fun r _ ↦
      mul_nonneg (NNReal.coe_nonneg _) (gammaPDFReal_nonneg (hθ.alpha_pos r) hθ.lam_pos x))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rw [h_ae_sum, lintegral_finsetSum _ fun r _ ↦
    (measurable_gammaPDFReal (α r) lam).ennreal_ofReal.const_mul _]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [lintegral_const_mul _ (measurable_gammaPDFReal (α r) lam).ennreal_ofReal]

/-- A random variable drawn from `gammaMixtureMeasure` is almost surely strictly positive. -/
theorem ae_pos_gammaMixtureMeasure {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ)
    (lam : ℝ) : ∀ᵐ x ∂gammaMixtureMeasure π α lam, 0 < x := by
  rw [ae_iff, gammaMixtureMeasure_def, finiteMixtureMeasure_def, _root_.sum_apply]
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left, _root_.smul_apply,
    smul_eq_mul, mul_eq_zero]
  intro r
  right
  have hpos := TauCeti.Probability.ae_pos_gammaMeasure (α r) lam
  rwa [ae_iff] at hpos

/-- Every finite Gamma mixture has finite $L^p$ moments of all finite orders $p < \infty$. -/
theorem memLp_id_gammaMixtureMeasure {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp id p (gammaMixtureMeasure π α lam) := by
  rw [gammaMixtureMeasure_def]
  refine TauCeti.Probability.memLp_finiteMixtureMeasure fun r _ ↦ ?_
  obtain ⟨k, hpk⟩ : ∃ k : ℕ, p ≤ k := by
    lift p to ℝ≥0 using hp
    exact ⟨⌈(p : ℝ)⌉₊, mod_cast Nat.le_ceil (p : ℝ)⟩
  have hprob : IsProbabilityMeasure (gammaMeasure (α r) lam) :=
    isProbabilityMeasure_gammaMeasure (hθ.alpha_pos r) hθ.lam_pos
  have hmk : MemLp id (k : ℝ≥0∞) (gammaMeasure (α r) lam) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [aestronglyMeasurable_id]
    · rw [← integrable_norm_rpow_iff aestronglyMeasurable_id (Nat.cast_ne_zero.mpr hk0)
        (ENNReal.natCast_ne_top k)]
      simp only [ENNReal.toReal_natCast, Real.rpow_natCast, id_eq]
      have hint := TauCeti.Probability.integrable_pow_gammaMeasure (hθ.alpha_pos r) hθ.lam_pos k
      refine hint.mono' (aestronglyMeasurable_id.norm.pow k) ?_
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (α r) lam] with x hx
      simp [Real.norm_of_nonneg hx.le, Real.norm_of_nonneg (pow_nonneg hx.le k)]
  exact hmk.mono_exponent hpk

theorem integrable_id_gammaMixtureMeasure {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) :
    Integrable id (gammaMixtureMeasure π α lam) :=
  memLp_one_iff_integrable.mp (memLp_id_gammaMixtureMeasure hθ ENNReal.one_ne_top)

/-- Exact population mean $\mu = \mathbb{E}[X] = \lambda^{-1} \sum_{r=1}^\ell \pi_r \alpha_r$ of
the finite Gamma mixture model. -/
theorem integral_id_gammaMixtureMeasure {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) :
    ∫ x, x ∂gammaMixtureMeasure π α lam =
      (∑ r : Fin ℓ, (π.weights r : ℝ) * α r) / lam := by
  have hint : Integrable id (finiteMixtureMeasure π (fun r ↦ gammaMeasure (α r) lam)) :=
    integrable_id_gammaMixtureMeasure hθ
  rw [gammaMixtureMeasure_def]
  change ∫ x, id x ∂finiteMixtureMeasure π (fun r ↦ gammaMeasure (α r) lam) = _
  rw [TauCeti.Probability.integral_finiteMixtureMeasure hint]
  simp only [id_eq, smul_eq_mul]
  calc
    ∑ r : Fin ℓ, (π.weights r : ℝ) * ∫ x, x ∂gammaMeasure (α r) lam
      = ∑ r : Fin ℓ, (π.weights r : ℝ) * (α r / lam) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [TauCeti.Probability.integral_id_gammaMeasure (hθ.alpha_pos r) hθ.lam_pos]
    _ = ∑ r : Fin ℓ, ((π.weights r : ℝ) * α r) / lam :=
          Finset.sum_congr rfl fun r _ ↦ (mul_div_assoc _ _ _).symm
    _ = (∑ r : Fin ℓ, (π.weights r : ℝ) * α r) / lam := (Finset.sum_div _ _ _).symm

theorem integral_id_gammaMixtureMeasure_pos {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) :
    0 < ∫ x, x ∂gammaMixtureMeasure π α lam := by
  rw [integral_id_gammaMixtureMeasure hθ]
  exact div_pos hθ.weighted_alpha_pos hθ.lam_pos

/-- When $\ell = 1$, `gammaMixtureMeasure` reduces to the single `gammaMeasure (α 0) lam`. -/
@[simp]
theorem gammaMixtureMeasure_fin_one (π : StdSimplex ℝ≥0 (Fin 1)) (α : Fin 1 → ℝ) (lam : ℝ) :
    gammaMixtureMeasure π α lam = gammaMeasure (α 0) lam := by
  rw [gammaMixtureMeasure_def, finiteMixtureMeasure_def, Fin.sum_univ_one,
    π.weights_apply_eq_one 0]
  simp

/-! ### 2. Latent Categorical-Gamma Coupling and i.i.d. Mixture Samples -/

/-- Joint law of a single latent component label $Y \in \mathrm{Fin}\,\ell$ with
$\mathbb{P}(Y = r) = \pi_r$ and observation
$X \mid \{Y = r\} \sim \mathrm{Gamma}(\alpha_r, \lambda)$. -/
noncomputable def latentGammaPairMeasure {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ)
    (lam : ℝ) : Measure (Fin ℓ × ℝ) :=
  (categoricalMeasure π).bind fun r ↦ (Measure.dirac r).prod (gammaMeasure (α r) lam)

/-- Defining formula for `latentGammaPairMeasure`. -/
theorem latentGammaPairMeasure_def {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ)
    (lam : ℝ) :
    latentGammaPairMeasure π α lam =
      (categoricalMeasure π).bind fun r ↦ (Measure.dirac r).prod (gammaMeasure (α r) lam) := by
  rfl

theorem latentGammaPairMeasure_eq_sum {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ)
    (lam : ℝ) :
    latentGammaPairMeasure π α lam =
      ∑ r : Fin ℓ, (π.weights r : ℝ≥0∞) • ((Measure.dirac r).prod (gammaMeasure (α r) lam)) := by
  rw [latentGammaPairMeasure_def, ← finiteMixtureMeasure_eq_bind, finiteMixtureMeasure_def]

theorem isProbabilityMeasure_latentGammaPairMeasure {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) :
    IsProbabilityMeasure (latentGammaPairMeasure π α lam) := by
  have hprob : ∀ r : Fin ℓ,
      IsProbabilityMeasure ((Measure.dirac r).prod (gammaMeasure (α r) lam)) :=
    fun r ↦ by
      have := isProbabilityMeasure_gammaMeasure (hθ.alpha_pos r) hθ.lam_pos
      infer_instance
  rw [latentGammaPairMeasure_eq_sum, ← finiteMixtureMeasure_def]
  infer_instance

theorem map_fst_latentGammaPairMeasure {ℓ : ℕ} {π : StdSimplex ℝ≥0 (Fin ℓ)}
    {α : Fin ℓ → ℝ} {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) :
    (latentGammaPairMeasure π α lam).map Prod.fst = categoricalMeasure π := by
  rw [latentGammaPairMeasure_eq_sum, categoricalMeasure_def]
  ext s hs
  rw [Measure.map_apply measurable_fst hs, _root_.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hprob := isProbabilityMeasure_gammaMeasure (hθ.alpha_pos r) hθ.lam_pos
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext p; simp
  rw [_root_.smul_apply, _root_.smul_apply, hpre, Measure.prod_prod, measure_univ, mul_one]

theorem map_snd_latentGammaPairMeasure {ℓ : ℕ} (π : StdSimplex ℝ≥0 (Fin ℓ))
    (α : Fin ℓ → ℝ) (lam : ℝ) :
    (latentGammaPairMeasure π α lam).map Prod.snd = gammaMixtureMeasure π α lam := by
  rw [latentGammaPairMeasure_eq_sum, gammaMixtureMeasure_def, finiteMixtureMeasure_def]
  ext s hs
  rw [Measure.map_apply measurable_snd hs, _root_.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hpre : Prod.snd ⁻¹' s = (univ : Set (Fin ℓ)) ×ˢ s := by ext p; simp
  rw [_root_.smul_apply, _root_.smul_apply, hpre, Measure.prod_prod,
    measure_univ, one_mul]

/-- An $\iota$-indexed i.i.d. sample $X = (X_i)_{i \in \iota}$ from the finite Gamma mixture
$\mathrm{GM}(\boldsymbol{\theta})$ on $(\Omega, \mathbb{P})$. -/
structure IsGammaMixtureSample {ι : Type*} {ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ) (lam : ℝ)
    (X : ι → Ω → ℝ) : Prop where
  /-- Each observation $X_i$ is measurable. -/
  measurable_X : ∀ i : ι, Measurable (X i)
  /-- The observations $(X_i)_{i \in \iota}$ are mutually independent under $\mathbb{P}$. -/
  indep_X : iIndepFun X P
  /-- Each observation $X_i$ has marginal law `gammaMixtureMeasure π α lam`. -/
  hasLaw_X : ∀ i : ι, HasLaw (X i) (gammaMixtureMeasure π α lam) P

/-- Defining characterization of `IsGammaMixtureSample`. -/
theorem isGammaMixtureSample_def {ι : Type*} {ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    {X : ι → Ω → ℝ} :
    IsGammaMixtureSample P π α lam X ↔
      (∀ i : ι, Measurable (X i)) ∧ iIndepFun X P ∧
        ∀ i : ι, HasLaw (X i) (gammaMixtureMeasure π α lam) P :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

@[simp]
theorem isGammaMixtureSample_iff {ι : Type*} {ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    {X : ι → Ω → ℝ} :
    IsGammaMixtureSample P π α lam X ↔
      (∀ i : ι, Measurable (X i)) ∧ iIndepFun X P ∧
        ∀ i : ι, HasLaw (X i) (gammaMixtureMeasure π α lam) P :=
  isGammaMixtureSample_def

theorem IsGammaMixtureSample.restrict {ι κ : Type*} {ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    {X : ι → Ω → ℝ} (hX : IsGammaMixtureSample P π α lam X) (e : κ ↪ ι) :
    IsGammaMixtureSample P π α lam (fun k ↦ X (e k)) where
  measurable_X k := hX.measurable_X (e k)
  indep_X := hX.indep_X.precomp e.injective
  hasLaw_X k := hX.hasLaw_X (e k)

/-- Joint law of a finite i.i.d. Gamma mixture sample equals the product measure
`(gammaMixtureMeasure π α lam)^⊗κ`. -/
theorem IsGammaMixtureSample.hasLaw_pi {κ : Type*} [Fintype κ] {ℓ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {X : κ → Ω → ℝ}
    (hX : IsGammaMixtureSample P π α lam X) :
    HasLaw (fun ω (i : κ) ↦ X i ω) (Measure.pi fun _ : κ ↦ gammaMixtureMeasure π α lam) P where
  aemeasurable := (measurable_pi_iff.mpr hX.measurable_X).aemeasurable
  map_eq := by
    have hprob := isProbabilityMeasure_gammaMixtureMeasure hθ
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX.measurable_X i).aemeasurable).mp hX.indep_X]
    congr 1; funext i; exact (hX.hasLaw_X i).map_eq

/-- An $\iota$-indexed latent-coupled i.i.d. Gamma mixture sample $(Y_i, X_i)_{i \in \iota}$ where
$\mathbb{P}(Y_i = r) = \pi_r$ and $X_i \mid \{Y_i = r\} \sim \mathrm{Gamma}(\alpha_r, \lambda)$. -/
structure IsLatentGammaMixtureSample {ι : Type*} {ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ) (lam : ℝ)
    (Y : ι → Ω → Fin ℓ) (X : ι → Ω → ℝ) : Prop where
  /-- Each latent label $Y_i$ is measurable. -/
  measurable_Y : ∀ i : ι, Measurable (Y i)
  /-- Each observation $X_i$ is measurable. -/
  measurable_X : ∀ i : ι, Measurable (X i)
  /-- The pairs $(Y_i, X_i)_{i \in \iota}$ are mutually independent under $\mathbb{P}$. -/
  indep_pair : iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P
  /-- Each pair $(Y_i, X_i)$ has joint law `latentGammaPairMeasure π α lam`. -/
  hasLaw_pair : ∀ i : ι, HasLaw (fun ω ↦ (Y i ω, X i ω)) (latentGammaPairMeasure π α lam) P

/-- Defining characterization of `IsLatentGammaMixtureSample`. -/
theorem isLatentGammaMixtureSample_def {ι : Type*} {ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    {Y : ι → Ω → Fin ℓ} {X : ι → Ω → ℝ} :
    IsLatentGammaMixtureSample P π α lam Y X ↔
      (∀ i : ι, Measurable (Y i)) ∧ (∀ i : ι, Measurable (X i)) ∧
        iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P ∧
        ∀ i : ι, HasLaw (fun ω ↦ (Y i ω, X i ω)) (latentGammaPairMeasure π α lam) P :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

@[simp]
theorem isLatentGammaMixtureSample_iff {ι : Type*} {ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    {Y : ι → Ω → Fin ℓ} {X : ι → Ω → ℝ} :
    IsLatentGammaMixtureSample P π α lam Y X ↔
      (∀ i : ι, Measurable (Y i)) ∧ (∀ i : ι, Measurable (X i)) ∧
        iIndepFun (fun i ω ↦ (Y i ω, X i ω)) P ∧
        ∀ i : ι, HasLaw (fun ω ↦ (Y i ω, X i ω)) (latentGammaPairMeasure π α lam) P :=
  isLatentGammaMixtureSample_def

theorem IsLatentGammaMixtureSample.restrict {ι κ : Type*} {ℓ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ}
    {lam : ℝ} {Y : ι → Ω → Fin ℓ} {X : ι → Ω → ℝ}
    (hYX : IsLatentGammaMixtureSample P π α lam Y X) (e : κ ↪ ι) :
    IsLatentGammaMixtureSample P π α lam (fun k ↦ Y (e k)) (fun k ↦ X (e k)) where
  measurable_Y k := hYX.measurable_Y (e k)
  measurable_X k := hYX.measurable_X (e k)
  indep_pair := hYX.indep_pair.precomp e.injective
  hasLaw_pair k := hYX.hasLaw_pair (e k)

theorem IsLatentGammaMixtureSample.indep_Y {ι : Type*} {ℓ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ}
    {lam : ℝ} {Y : ι → Ω → Fin ℓ} {X : ι → Ω → ℝ}
    (hYX : IsLatentGammaMixtureSample P π α lam Y X) : iIndepFun Y P :=
  hYX.indep_pair.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)

theorem IsLatentGammaMixtureSample.hasLaw_Y {ι : Type*} {ℓ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ}
    {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) {Y : ι → Ω → Fin ℓ} {X : ι → Ω → ℝ}
    (hYX : IsLatentGammaMixtureSample P π α lam Y X) (i : ι) :
    HasLaw (Y i) (categoricalMeasure π) P where
  aemeasurable := (hYX.measurable_Y i).aemeasurable
  map_eq := by
    have hcomp := (hYX.hasLaw_pair i).map_eq
    rw [show Y i = Prod.fst ∘ fun ω ↦ (Y i ω, X i ω) from rfl,
      ← Measure.map_map measurable_fst ((hYX.measurable_Y i).prodMk (hYX.measurable_X i)),
      hcomp, map_fst_latentGammaPairMeasure hθ]

theorem IsLatentGammaMixtureSample.isGammaMixtureSample {ι : Type*} {ℓ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ}
    {lam : ℝ} {Y : ι → Ω → Fin ℓ} {X : ι → Ω → ℝ}
    (hYX : IsLatentGammaMixtureSample P π α lam Y X) :
    IsGammaMixtureSample P π α lam X where
  measurable_X := hYX.measurable_X
  indep_X := hYX.indep_pair.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  hasLaw_X i := {
    aemeasurable := (hYX.measurable_X i).aemeasurable
    map_eq := by
      rw [show X i = Prod.snd ∘ fun ω ↦ (Y i ω, X i ω) from rfl,
        ← Measure.map_map measurable_snd ((hYX.measurable_Y i).prodMk (hYX.measurable_X i)),
        (hYX.hasLaw_pair i).map_eq, map_snd_latentGammaPairMeasure]
  }

/-- Canonical finite-sample product measure realizing `IsLatentGammaMixtureSample` on
`Fin n → Fin ℓ × ℝ`. -/
noncomputable def canonicalLatentSampleMeasure {ℓ : ℕ} (n : ℕ)
    (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ) (lam : ℝ) :
    Measure (Fin n → Fin ℓ × ℝ) :=
  Measure.pi fun _ : Fin n ↦ latentGammaPairMeasure π α lam

theorem isProbabilityMeasure_canonicalLatentSampleMeasure {ℓ : ℕ} (n : ℕ)
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) :
    IsProbabilityMeasure (canonicalLatentSampleMeasure n π α lam) := by
  have := isProbabilityMeasure_latentGammaPairMeasure hθ
  rw [canonicalLatentSampleMeasure]
  infer_instance

theorem isLatentGammaMixtureSample_canonical {ℓ : ℕ} (n : ℕ)
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) :
    IsLatentGammaMixtureSample (canonicalLatentSampleMeasure n π α lam) π α lam
      (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) := by
  have hprob := isProbabilityMeasure_latentGammaPairMeasure hθ
  refine ⟨fun i ↦ measurable_fst.comp (measurable_pi_apply i),
    fun i ↦ measurable_snd.comp (measurable_pi_apply i), ?_, fun i ↦ ?_⟩
  · rw [canonicalLatentSampleMeasure]
    simpa using iIndepFun_pi (μ := fun _ : Fin n ↦ latentGammaPairMeasure π α lam)
      (fun _ ↦ measurable_id.aemeasurable)
  · rw [canonicalLatentSampleMeasure]
    simpa using (measurePreserving_eval (fun _ : Fin n ↦ latentGammaPairMeasure π α lam) i).hasLaw

/-- Canonical infinite-sequence product measure realizing `IsLatentGammaMixtureSample` on
`ℕ → Fin ℓ × ℝ`. -/
noncomputable def canonicalInfiniteLatentMeasure {ℓ : ℕ}
    (π : StdSimplex ℝ≥0 (Fin ℓ)) (α : Fin ℓ → ℝ) (lam : ℝ) :
    Measure (ℕ → Fin ℓ × ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ latentGammaPairMeasure π α lam

theorem isProbabilityMeasure_canonicalInfiniteLatentMeasure {ℓ : ℕ}
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) :
    IsProbabilityMeasure (canonicalInfiniteLatentMeasure π α lam) := by
  have := isProbabilityMeasure_latentGammaPairMeasure hθ
  rw [canonicalInfiniteLatentMeasure]
  infer_instance

theorem isLatentGammaMixtureSample_canonicalInfinite {ℓ : ℕ}
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) :
    IsLatentGammaMixtureSample (canonicalInfiniteLatentMeasure π α lam) π α lam
      (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) := by
  have hprob := isProbabilityMeasure_latentGammaPairMeasure hθ
  refine ⟨fun i ↦ measurable_fst.comp (measurable_pi_apply i),
    fun i ↦ measurable_snd.comp (measurable_pi_apply i), ?_, fun i ↦ ?_⟩
  · rw [canonicalInfiniteLatentMeasure]
    simpa using iIndepFun_infinitePi (P := fun _ : ℕ ↦ latentGammaPairMeasure π α lam)
      (fun _ ↦ measurable_id)
  · rw [canonicalInfiniteLatentMeasure]
    simpa using (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ latentGammaPairMeasure π α lam) i).hasLaw

/-- Stochastic latent sum representation: if
$Y \sim \mathrm{Cat}(\pi)$ is independent of $(Z_1, \ldots, Z_\ell)$ with
$Z_r \sim \mathrm{Gamma}(\alpha_r, \lambda)$, then
$(Y, \sum_{r=1}^\ell \mathbf{1}_{\{Y = r\}} Z_r)$ has joint law `latentGammaPairMeasure π α lam`. -/
theorem hasLaw_pair_sum_ite_gamma {ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Y : Ω → Fin ℓ} (hY_meas : Measurable Y)
    (hY_law : HasLaw Y (categoricalMeasure π) P) {Z : Fin ℓ → Ω → ℝ}
    (hZ_meas : ∀ r, Measurable (Z r)) (hZ_law : ∀ r, HasLaw (Z r) (gammaMeasure (α r) lam) P)
    (hYZ : IndepFun Y (fun ω r ↦ Z r ω) P) :
    HasLaw (fun ω ↦ (Y ω, ∑ r : Fin ℓ, if Y ω = r then Z r ω else 0))
      (latentGammaPairMeasure π α lam) P := by
  have hsum_meas : Measurable (fun ω ↦ ∑ r : Fin ℓ, if Y ω = r then Z r ω else 0) :=
    Finset.measurable_sum Finset.univ fun r _ ↦
      (hZ_meas r).ite (hY_meas (measurableSet_singleton r)) measurable_const
  refine ⟨(hY_meas.prodMk hsum_meas).aemeasurable, ?_⟩
  rw [latentGammaPairMeasure_eq_sum]
  ext s hs
  rw [Measure.map_apply (hY_meas.prodMk hsum_meas) hs, _root_.sum_apply]
  have hpart :
      ((fun ω ↦ (Y ω, ∑ r : Fin ℓ, if Y ω = r then Z r ω else 0)) ⁻¹' s) =
        ⋃ r : Fin ℓ, (Y ⁻¹' {r}) ∩ ((Z r) ⁻¹' (Prod.mk r ⁻¹' s)) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    constructor
    · intro hω
      refine ⟨Y ω, rfl, ?_⟩
      simpa [Finset.sum_ite_eq'] using hω
    · rintro ⟨r, rfl, hω⟩
      simpa [Finset.sum_ite_eq'] using hω
  have hdisj : Pairwise fun r₁ r₂ : Fin ℓ ↦
      Disjoint ((Y ⁻¹' {r₁}) ∩ ((Z r₁) ⁻¹' (Prod.mk r₁ ⁻¹' s)))
        ((Y ⁻¹' {r₂}) ∩ ((Z r₂) ⁻¹' (Prod.mk r₂ ⁻¹' s))) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)
  have hmeas_piece : ∀ r : Fin ℓ,
      MeasurableSet ((Y ⁻¹' {r}) ∩ ((Z r) ⁻¹' (Prod.mk r ⁻¹' s))) := fun r ↦
    (hY_meas (measurableSet_singleton r)).inter ((hZ_meas r) (measurable_prodMk_left hs))
  rw [hpart, measure_iUnion hdisj hmeas_piece, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hYZr : IndepFun Y (Z r) P :=
    hYZ.comp measurable_id (measurable_pi_apply r)
  have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp hYZr)
    {r} (Prod.mk r ⁻¹' s) (measurableSet_singleton r) (measurable_prodMk_left hs)
  have hYr : P (Y ⁻¹' {r}) = (π.weights r : ℝ≥0∞) := by
    rw [← Measure.map_apply hY_meas (measurableSet_singleton r), hY_law.map_eq,
      categoricalMeasure_singleton]
  have hZr : P ((Z r) ⁻¹' (Prod.mk r ⁻¹' s)) = gammaMeasure (α r) lam (Prod.mk r ⁻¹' s) := by
    rw [← Measure.map_apply (hZ_meas r) (measurable_prodMk_left hs), (hZ_law r).map_eq]
  have hprob_r := isProbabilityMeasure_gammaMeasure (hθ.alpha_pos r) hθ.lam_pos
  rw [hind, hYr, hZr, _root_.smul_apply, smul_eq_mul, Measure.prod_apply hs, lintegral_dirac]

/-- Marginal law of the latent stochastic sum:
$\sum_{r=1}^\ell \mathbf{1}_{\{Y = r\}} Z_r \sim \mathrm{GM}(\boldsymbol{\theta})$. -/
theorem hasLaw_sum_ite_gamma_eq_gammaMixtureMeasure {ℓ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ}
    {lam : ℝ} (hθ : IsGammaMixtureParams π α lam) {Y : Ω → Fin ℓ} (hY_meas : Measurable Y)
    (hY_law : HasLaw Y (categoricalMeasure π) P) {Z : Fin ℓ → Ω → ℝ}
    (hZ_meas : ∀ r, Measurable (Z r)) (hZ_law : ∀ r, HasLaw (Z r) (gammaMeasure (α r) lam) P)
    (hYZ : IndepFun Y (fun ω r ↦ Z r ω) P) :
    HasLaw (fun ω ↦ ∑ r : Fin ℓ, if Y ω = r then Z r ω else 0)
      (gammaMixtureMeasure π α lam) P := by
  have hpair := hasLaw_pair_sum_ite_gamma hθ hY_meas hY_law hZ_meas hZ_law hYZ
  have hsnd : HasLaw Prod.snd (gammaMixtureMeasure π α lam) (latentGammaPairMeasure π α lam) :=
    ⟨measurable_snd.aemeasurable, map_snd_latentGammaPairMeasure π α lam⟩
  exact hsnd.fun_comp hpair

/-- An i.i.d. sequence of latent categorical labels $(Y_i)_{i \in \iota}$ and Gamma component
vectors $(Z_{ir})_{i \in \iota}$ realizes a latent Gamma mixture sample
$(Y_i, \sum_{r=1}^\ell \mathbf{1}_{\{Y_i = r\}} Z_{ir})_{i \in \iota}$. -/
theorem isLatentGammaMixtureSample_of_sum_ite_gamma {ι : Type*} {ℓ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {π : StdSimplex ℝ≥0 (Fin ℓ)} {α : Fin ℓ → ℝ} {lam : ℝ}
    (hθ : IsGammaMixtureParams π α lam) {Y : ι → Ω → Fin ℓ} (hY_meas : ∀ i, Measurable (Y i))
    (hY_law : ∀ i, HasLaw (Y i) (categoricalMeasure π) P) {Z : ι → Fin ℓ → Ω → ℝ}
    (hZ_meas : ∀ i r, Measurable (Z i r))
    (hZ_law : ∀ i r, HasLaw (Z i r) (gammaMeasure (α r) lam) P)
    (hYZ_indep : ∀ i, IndepFun (Y i) (fun ω r ↦ Z i r ω) P)
    (h_iid : iIndepFun (fun i ω ↦ (Y i ω, fun r ↦ Z i r ω)) P) :
    IsLatentGammaMixtureSample P π α lam Y
      (fun i ω ↦ ∑ r : Fin ℓ, if Y i ω = r then Z i r ω else 0) where
  measurable_Y := hY_meas
  measurable_X i := Finset.measurable_sum Finset.univ fun r _ ↦
    (hZ_meas i r).ite (hY_meas i (measurableSet_singleton r)) measurable_const
  indep_pair := by
    let φ : Fin ℓ × (Fin ℓ → ℝ) → Fin ℓ × ℝ :=
      fun p ↦ (p.1, ∑ r : Fin ℓ, if p.1 = r then p.2 r else 0)
    have hφ : Measurable φ := measurable_fst.prodMk
      (Finset.measurable_sum Finset.univ fun r _ ↦
        ((measurable_pi_apply r).comp measurable_snd).ite
          (measurable_fst (measurableSet_singleton r)) measurable_const)
    exact h_iid.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  hasLaw_pair i :=
    hasLaw_pair_sum_ite_gamma hθ (hY_meas i) (hY_law i) (hZ_meas i) (hZ_law i) (hYZ_indep i)

/-! ### 3. NSII Generators, Sharp Constant $C_g$, and Basic Index Properties -/

/-- The strictly positive orthant $(0, \infty)^m = \{x : \mathrm{Fin}\,m \to \mathbb{R} \mid
\forall i, 0 < x_i\}$, defined via `Real.openPosOrthant`. -/
public abbrev posOrthant (m : ℕ) : Set (Fin m → ℝ) :=
  Real.openPosOrthant (Fin m)

/-- Defining formula for `posOrthant`. -/
theorem posOrthant_def (m : ℕ) :
    posOrthant m = {x : Fin m → ℝ | ∀ i : Fin m, 0 < x i} :=
  Real.openPosOrthant_def (Fin m)

theorem mem_posOrthant_iff {m : ℕ} {x : Fin m → ℝ} :
    x ∈ posOrthant m ↔ ∀ i : Fin m, 0 < x i :=
  Real.mem_openPosOrthant_iff

theorem measurableSet_posOrthant (m : ℕ) : MeasurableSet (posOrthant m) := by
  have h : posOrthant m = ⋂ i : Fin m, (fun x : Fin m → ℝ ↦ x i) ⁻¹' Ioi (0 : ℝ) := by
    ext x; simp
  rw [h]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Ioi.preimage (measurable_pi_apply i)

theorem posOrthant_nonempty (m : ℕ) : (posOrthant m).Nonempty :=
  Real.nonempty_openPosOrthant (Fin m)

theorem sum_pos_of_mem_posOrthant {m : ℕ} (hm : 1 ≤ m) {x : Fin m → ℝ}
    (hx : x ∈ posOrthant m) : 0 < ∑ i : Fin m, x i :=
  Finset.sum_pos (fun i _ ↦ hx i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

theorem smul_mem_posOrthant {m : ℕ} {c : ℝ} (hc : 0 < c) {x : Fin m → ℝ}
    (hx : x ∈ posOrthant m) : (c • x) ∈ posOrthant m :=
  fun i ↦ mul_pos hc (hx i)

theorem comp_perm_mem_posOrthant {m : ℕ} (σ : Equiv.Perm (Fin m)) {x : Fin m → ℝ}
    (hx : x ∈ posOrthant m) : (x ∘ σ) ∈ posOrthant m :=
  fun i ↦ hx (σ i)

/-- Sharp normalizing constant $C_g = \sup_{x \in (0, \infty)^m} \frac{g(x)}{\sum_{i=1}^m x_i}$
from condition `(A2)`. -/
noncomputable def nsiiConst {m : ℕ} (g : (Fin m → ℝ) → ℝ) : ℝ :=
  sSup ((fun x : Fin m → ℝ ↦ g x / ∑ i : Fin m, x i) '' posOrthant m)

/-- Defining formula for `nsiiConst`. -/
theorem nsiiConst_def {m : ℕ} (g : (Fin m → ℝ) → ℝ) :
    nsiiConst g = sSup ((fun x : Fin m → ℝ ↦ g x / ∑ i : Fin m, x i) '' posOrthant m) := by rfl

/-- Generator conditions for a normalized scale-invariant inequality index (NSII):
measurability, nonnegativity on $(0, \infty)^m$, permutation symmetry on $(0, \infty)^m$,
degree-one positive homogeneity `(A1)`, and bounded positive sharp constant $C_g \in (0, \infty)$
`(A2)`. -/
structure IsNSIIGenerator (m : ℕ) (g : (Fin m → ℝ) → ℝ) : Prop where
  /-- Measurability of $g$. -/
  measurable : Measurable g
  /-- Nonnegativity $g(x) \ge 0$ on $(0, \infty)^m$. -/
  nonneg_on : ∀ ⦃x : Fin m → ℝ⦄, x ∈ posOrthant m → 0 ≤ g x
  /-- Permutation symmetry $g(x \circ \sigma) = g(x)$ on $(0, \infty)^m$. -/
  symm_on : ∀ (σ : Equiv.Perm (Fin m)) ⦃x : Fin m → ℝ⦄, x ∈ posOrthant m → g (x ∘ σ) = g x
  /-- Positive homogeneity of degree one `(A1)` on $(0, \infty)^m$. -/
  homog_on : ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃x : Fin m → ℝ⦄, x ∈ posOrthant m → g (c • x) = c * g x
  /-- Finiteness of the supremum in `(A2)`. -/
  bddAbove_ratio : BddAbove ((fun x : Fin m → ℝ ↦ g x / ∑ i : Fin m, x i) '' posOrthant m)
  /-- Strict positivity $C_g > 0$ in `(A2)`. -/
  nsiiConst_pos : 0 < nsiiConst g

/-- Defining characterization of `IsNSIIGenerator`. -/
theorem isNSIIGenerator_def {m : ℕ} {g : (Fin m → ℝ) → ℝ} :
    IsNSIIGenerator m g ↔
      Measurable g ∧
      (∀ ⦃x : Fin m → ℝ⦄, x ∈ posOrthant m → 0 ≤ g x) ∧
      (∀ (σ : Equiv.Perm (Fin m)) ⦃x : Fin m → ℝ⦄, x ∈ posOrthant m → g (x ∘ σ) = g x) ∧
      (∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃x : Fin m → ℝ⦄, x ∈ posOrthant m → g (c • x) = c * g x) ∧
      BddAbove ((fun x : Fin m → ℝ ↦ g x / ∑ i : Fin m, x i) '' posOrthant m) ∧
      0 < nsiiConst g :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
   fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

@[simp]
theorem isNSIIGenerator_iff {m : ℕ} {g : (Fin m → ℝ) → ℝ} :
    IsNSIIGenerator m g ↔
      Measurable g ∧
      (∀ ⦃x : Fin m → ℝ⦄, x ∈ posOrthant m → 0 ≤ g x) ∧
      (∀ (σ : Equiv.Perm (Fin m)) ⦃x : Fin m → ℝ⦄, x ∈ posOrthant m → g (x ∘ σ) = g x) ∧
      (∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃x : Fin m → ℝ⦄, x ∈ posOrthant m → g (c • x) = c * g x) ∧
      BddAbove ((fun x : Fin m → ℝ ↦ g x / ∑ i : Fin m, x i) '' posOrthant m) ∧
      0 < nsiiConst g :=
  isNSIIGenerator_def

theorem IsNSIIGenerator.m_pos {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g) :
    1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
  subst hm0
  have hzero : ((fun x : Fin 0 → ℝ ↦ g x / ∑ i : Fin 0, x i) '' posOrthant 0) = {0} := by
    ext y; simp [posOrthant, eq_comm]
  have hc : nsiiConst g = 0 := by rw [nsiiConst_def, hzero, csSup_singleton]
  linarith [hg.nsiiConst_pos]

/-- Pointwise linear dominance $g(x) \le C_g \sum_{i=1}^m x_i$ on $(0, \infty)^m$ from `(A2)`. -/
theorem IsNSIIGenerator.le_nsiiConst_mul_sum {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {x : Fin m → ℝ} (hx : x ∈ posOrthant m) :
    g x ≤ nsiiConst g * ∑ i : Fin m, x i := by
  have hsum : 0 < ∑ i : Fin m, x i := sum_pos_of_mem_posOrthant hg.m_pos hx
  rw [← div_le_iff₀ hsum, nsiiConst_def]
  exact le_csSup hg.bddAbove_ratio ⟨x, hx, rfl⟩

/-- Characterization of `nsiiConst g = C` via upper bound and $\varepsilon$-approximability on
$(0, \infty)^m$. -/
theorem nsiiConst_eq_of_bounds {m : ℕ} (hm : 1 ≤ m) {g : (Fin m → ℝ) → ℝ} {C : ℝ}
    (hub : ∀ x ∈ posOrthant m, g x ≤ C * ∑ i : Fin m, x i)
    (hlb : ∀ ε : ℝ, 0 < ε → ∃ x ∈ posOrthant m, (C - ε) * ∑ i : Fin m, x i ≤ g x) :
    BddAbove ((fun x : Fin m → ℝ ↦ g x / ∑ i : Fin m, x i) '' posOrthant m) ∧
      nsiiConst g = C := by
  have hbdd : BddAbove ((fun x : Fin m → ℝ ↦ g x / ∑ i : Fin m, x i) '' posOrthant m) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (div_le_iff₀ (sum_pos_of_mem_posOrthant hm hx)).mpr (hub x hx)
  refine ⟨hbdd, ?_⟩
  rw [nsiiConst_def]
  apply le_antisymm
  · refine csSup_le ((posOrthant_nonempty m).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (div_le_iff₀ (sum_pos_of_mem_posOrthant hm hx)).mpr (hub x hx)
  · by_contra hlt
    push Not at hlt
    set s := (fun x : Fin m → ℝ ↦ g x / ∑ i : Fin m, x i) '' posOrthant m
    obtain ⟨x, hx, hxge⟩ := hlb ((C - sSup s) / 2) (by linarith)
    have hsum := sum_pos_of_mem_posOrthant hm hx
    have hxle : g x / ∑ i : Fin m, x i ≤ sSup s := le_csSup hbdd ⟨x, hx, rfl⟩
    have hxge' : C - (C - sSup s) / 2 ≤ g x / ∑ i : Fin m, x i :=
      (le_div_iff₀ hsum).mpr hxge
    linarith

/-- Canonical zero-outside-`posOrthant` extension of $g$, globally nonnegative and symmetric on
`Fin m → ℝ` while agreeing identically with $g$ on $(0, \infty)^m$. -/
noncomputable def posSymKernel {m : ℕ} (g : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  have := Classical.decPred (· ∈ posOrthant m)
  if x ∈ posOrthant m then g x else 0

theorem posSymKernel_of_mem {m : ℕ} (g : (Fin m → ℝ) → ℝ) {x : Fin m → ℝ}
    (hx : x ∈ posOrthant m) : posSymKernel g x = g x := by
  simp [posSymKernel, hx]

theorem posSymKernel_of_notMem {m : ℕ} (g : (Fin m → ℝ) → ℝ) {x : Fin m → ℝ}
    (hx : x ∉ posOrthant m) : posSymKernel g x = 0 := by
  simp [posSymKernel, hx]

theorem IsNSIIGenerator.measurable_posSymKernel {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) : Measurable (posSymKernel g) := by
  classical
  exact hg.measurable.ite (measurableSet_posOrthant m) measurable_const

theorem IsNSIIGenerator.isSymmetricKernel_posSymKernel {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) : IsSymmetricKernel (posSymKernel g) := by
  intro σ x
  by_cases hx : x ∈ posOrthant m
  · rw [posSymKernel_of_mem g (comp_perm_mem_posOrthant σ hx), posSymKernel_of_mem g hx,
      hg.symm_on σ hx]
  · have hxσ : (x ∘ σ) ∉ posOrthant m := fun h ↦
      hx (by simpa [Function.comp_def] using comp_perm_mem_posOrthant σ.symm h)
    rw [posSymKernel_of_notMem g hxσ, posSymKernel_of_notMem g hx]

theorem IsNSIIGenerator.posSymKernel_nonneg {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) (x : Fin m → ℝ) : 0 ≤ posSymKernel g x := by
  by_cases hx : x ∈ posOrthant m
  · rw [posSymKernel_of_mem g hx]; exact hg.nonneg_on hx
  · rw [posSymKernel_of_notMem g hx]

theorem IsNSIIGenerator.posSymKernel_le {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) (x : Fin m → ℝ) :
    posSymKernel g x ≤ nsiiConst g * ∑ i : Fin m, |x i| := by
  by_cases hx : x ∈ posOrthant m
  · rw [posSymKernel_of_mem g hx]
    refine (hg.le_nsiiConst_mul_sum hx).trans (mul_le_mul_of_nonneg_left ?_ hg.nsiiConst_pos.le)
    exact Finset.sum_le_sum fun i _ ↦ le_abs_self (x i)
  · rw [posSymKernel_of_notMem g hx]
    exact mul_nonneg hg.nsiiConst_pos.le (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))

/-- Population normalized scale-invariant inequality index
$I(g; \mu_X) = \frac{\mathbb{E}[g(X_1, \ldots, X_m)]}{m C_g \mu}$. -/
noncomputable def nsii {m : ℕ} (g : (Fin m → ℝ) → ℝ) (μX : Measure ℝ) : ℝ :=
  (∫ x, g x ∂Measure.pi (fun _ : Fin m ↦ μX)) /
    ((m : ℝ) * nsiiConst g * ∫ t, t ∂μX)

/-- Defining formula for `nsii`. -/
theorem nsii_def {m : ℕ} (g : (Fin m → ℝ) → ℝ) (μX : Measure ℝ) :
    nsii g μX =
      (∫ x, g x ∂Measure.pi (fun _ : Fin m ↦ μX)) /
        ((m : ℝ) * nsiiConst g * ∫ t, t ∂μX) := by rfl

/-- For an i.i.d. sample $X_1, \ldots, X_m$ with common law $\mu_X$, `nsii g μX` equals
$\frac{\mathbb{E}[g(X_1, \ldots, X_m)]}{m C_g \mathbb{E}[X_1]}$. -/
theorem nsii_eq_of_iid {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (g : (Fin m → ℝ) → ℝ) {μX : Measure ℝ}
    (hg : Measurable g) {X : Fin m → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_ind : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μX P) (i₀ : Fin m) :
    nsii g μX =
      (∫ ω, g (fun i ↦ X i ω) ∂P) / ((m : ℝ) * nsiiConst g * ∫ ω, X i₀ ω ∂P) := by
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi (fun _ : Fin m ↦ μX) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable).mp hX_ind]
    congr 1; funext i; exact (hX_law i).map_eq
  have hmean : ∫ t : ℝ, t ∂μX = ∫ ω, X i₀ ω ∂P := by
    rw [← (hX_law i₀).map_eq]
    change ∫ t : ℝ, id t ∂(P.map (X i₀)) = ∫ ω, id (X i₀ ω) ∂P
    exact integral_map (hX_meas i₀).aemeasurable aestronglyMeasurable_id
  rw [nsii_def, ← hpi, integral_map (measurable_pi_iff.mpr hX_meas).aemeasurable
    hg.aestronglyMeasurable, hmean]

private lemma ae_posOrthant_pi {m : ℕ} {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hpos : ∀ᵐ t ∂μX, 0 < t) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin m ↦ μX), x ∈ posOrthant m := by
  simp_rw [mem_posOrthant_iff]
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin m ↦ μX) i).quasiMeasurePreserving.ae hpos

private lemma integrable_sum_coord_pi (m : ℕ) {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hint : Integrable id μX) :
    Integrable (fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i) (Measure.pi fun _ : Fin m ↦ μX) :=
  integrable_finsetSum _ fun i _ ↦
    (measurePreserving_eval (fun _ : Fin m ↦ μX) i).integrable_comp_of_integrable hint

theorem IsNSIIGenerator.integrable_pi {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hpos : ∀ᵐ t ∂μX, 0 < t)
    (hint : Integrable id μX) :
    Integrable g (Measure.pi fun _ : Fin m ↦ μX) := by
  refine ((integrable_sum_coord_pi m hint).const_mul (nsiiConst g)).mono'
    hg.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_posOrthant_pi hpos] with x hx
  rw [Real.norm_of_nonneg (hg.nonneg_on hx)]
  exact hg.le_nsiiConst_mul_sum hx

theorem IsNSIIGenerator.memLp_pi {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hpos : ∀ᵐ t ∂μX, 0 < t)
    {p : ℝ≥0∞} (hmem : MemLp id p μX) :
    MemLp g p (Measure.pi fun _ : Fin m ↦ μX) := by
  have hsum : MemLp (fun x : Fin m → ℝ ↦ nsiiConst g * ∑ i : Fin m, x i) p
      (Measure.pi fun _ : Fin m ↦ μX) := by
    refine MemLp.const_mul ?_ (nsiiConst g)
    exact memLp_finsetSum Finset.univ fun i _ ↦
      hmem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m ↦ μX) i)
  refine hsum.mono hg.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_posOrthant_pi hpos] with x hx
  have hsum_pos : 0 ≤ ∑ i : Fin m, x i := Finset.sum_nonneg fun i _ ↦ (hx i).le
  rw [Real.norm_of_nonneg (hg.nonneg_on hx),
    Real.norm_of_nonneg (mul_nonneg hg.nsiiConst_pos.le hsum_pos)]
  exact hg.le_nsiiConst_mul_sum hx

/-- Nonnegativity $0 \le I(g; \mu_X)$ for any positive-supported law $\mu_X$. -/
theorem nsii_nonneg {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hpos : ∀ᵐ t ∂μX, 0 < t) :
    0 ≤ nsii g μX := by
  rw [nsii_def]
  have hmean_nonneg : 0 ≤ ∫ t, t ∂μX := integral_nonneg_of_ae (hpos.mono fun _ ht ↦ ht.le)
  refine div_nonneg
    (integral_nonneg_of_ae ((ae_posOrthant_pi hpos).mono fun _ hx ↦ hg.nonneg_on hx))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) hg.nsiiConst_pos.le) hmean_nonneg)

/-- Normalization upper bound $I(g; \mu_X) \le 1$ for any positive-supported integrable law
$\mu_X$. -/
theorem nsii_le_one {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hpos : ∀ᵐ t ∂μX, 0 < t)
    (hint : Integrable id μX) : nsii g μX ≤ 1 := by
  rw [nsii_def]
  by_cases hmean : (∫ t, t ∂μX) ≤ 0
  · have hmean0 : (∫ t, t ∂μX) = 0 :=
      le_antisymm hmean (integral_nonneg_of_ae (hpos.mono fun _ ht ↦ ht.le))
    simp [hmean0]
  · push Not at hmean
    have hden : 0 < (m : ℝ) * nsiiConst g * ∫ t, t ∂μX :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hg.m_pos) hg.nsiiConst_pos) hmean
    rw [div_le_one hden]
    have hle : ∫ x, g x ∂Measure.pi (fun _ : Fin m ↦ μX) ≤
        ∫ x, (nsiiConst g * ∑ i : Fin m, x i) ∂Measure.pi (fun _ : Fin m ↦ μX) :=
      integral_mono_ae (hg.integrable_pi hpos hint)
        ((integrable_sum_coord_pi m hint).const_mul (nsiiConst g))
        ((ae_posOrthant_pi hpos).mono fun _ hx ↦ hg.le_nsiiConst_mul_sum hx)
    refine hle.trans_eq ?_
    have hint_coord (i : Fin m) :
        Integrable (fun x : Fin m → ℝ ↦ x i) (Measure.pi fun _ : Fin m ↦ μX) :=
      (measurePreserving_eval (fun _ : Fin m ↦ μX) i).integrable_comp_of_integrable (g := id) hint
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_coord i]
    have heval : ∀ i : Fin m, (∫ x : Fin m → ℝ, x i ∂Measure.pi (fun _ ↦ μX)) = ∫ t, t ∂μX :=
      fun i ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin m ↦ μX) i
        calc
          (∫ x : Fin m → ℝ, x i ∂Measure.pi (fun _ ↦ μX))
            = ∫ x : Fin m → ℝ, id (Function.eval i x) ∂Measure.pi (fun _ ↦ μX) := rfl
          _ = ∫ y : ℝ, id y ∂(Measure.pi fun _ : Fin m ↦ μX).map (Function.eval i) :=
                (integral_map (measurable_pi_apply i :
                  Measurable (Function.eval i : (Fin m → ℝ) → ℝ)).aemeasurable
                  aestronglyMeasurable_id).symm
          _ = ∫ t, t ∂μX := by rw [hmp.map_eq]; rfl
    simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- If $g(x, \ldots, x) = 0$ for every $x > 0$, then $I(g; \delta_c) = 0$ for every degenerate
positive point mass $\delta_c$ ($c > 0$). -/
theorem nsii_dirac_eq_zero {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hdiag : ∀ c : ℝ, 0 < c → g (fun _ : Fin m ↦ c) = 0) {c : ℝ} (hc : 0 < c) :
    nsii g (Measure.dirac c) = 0 := by
  have hpi : (Measure.pi fun _ : Fin m ↦ Measure.dirac c) = Measure.dirac (fun _ : Fin m ↦ c) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    by_cases hmem : ∀ i, c ∈ s i
    · have hprod : ∀ i : Fin m, Measure.dirac c (s i) = 1 := fun i ↦ by
        rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hmem i), Pi.one_apply]
      rw [Finset.prod_eq_one (fun i _ ↦ hprod i), Set.indicator_of_mem (Set.mem_univ_pi.mpr hmem),
        Pi.one_apply]
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_univ_pi] using hmem)]
      push Not at hmem
      obtain ⟨i₀, hi₀⟩ := hmem
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [Measure.dirac_apply' _ (hs i₀), Set.indicator_of_notMem hi₀]
  rw [nsii_def, hpi, integral_dirac, hdiag c hc, zero_div]

/-- If $g(x, \ldots, x) = 0$ for every $x > 0$ and $X = c$ almost surely for some $c > 0$, then
$I(g; X) = 0$. -/
theorem nsii_map_ae_const_eq_zero {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hdiag : ∀ x : ℝ, 0 < x → g (fun _ : Fin m ↦ x) = 0) {c : ℝ} (hc : 0 < c)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_ae : ∀ᵐ ω ∂P, X ω = c) :
    nsii g (P.map X) = 0 := by
  have hmap : P.map X = Measure.dirac c := by
    ext s hs
    rw [Measure.map_apply hX_meas hs, Measure.dirac_apply' _ hs]
    have hset : (X ⁻¹' s : Set Ω) =ᵐ[P] ((fun _ : Ω ↦ c) ⁻¹' s : Set Ω) :=
      hX_ae.mono fun ω hω ↦ by simp [hω]
    rw [measure_congr hset]
    by_cases hcs : c ∈ s
    · have hpre : ((fun _ : Ω ↦ c) ⁻¹' s) = Set.univ := by ext; simp [hcs]
      rw [hpre, measure_univ, Set.indicator_of_mem hcs, Pi.one_apply]
    · have hpre : ((fun _ : Ω ↦ c) ⁻¹' s) = ∅ := by ext; simp [hcs]
      rw [hpre, measure_empty, Set.indicator_of_notMem hcs]
  rw [hmap, nsii_dirac_eq_zero hdiag hc]

/-- Scale invariance $I(g; c X) = I(g; X)$ (`nsii g (μX.map (c * ·)) = nsii g μX`) for all
$c > 0$. -/
theorem nsii_map_const_mul {m : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g)
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hpos : ∀ᵐ t ∂μX, 0 < t)
    (hint : Integrable id μX) {c : ℝ} (hc : 0 < c) :
    nsii g (μX.map (c * ·)) = nsii g μX := by
  have hprob_c : IsProbabilityMeasure (μX.map (c * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul c).aemeasurable).mpr inferInstance
  have hmp_pi : Measure.pi (fun _ : Fin m ↦ μX.map (c * ·)) =
      (Measure.pi fun _ : Fin m ↦ μX).map (fun x : Fin m → ℝ ↦ c • x) := by
    rw [← Measure.pi_map_pi (fun _ : Fin m ↦ (measurable_const_mul c).aemeasurable)]
    rfl
  have hint_g : AEStronglyMeasurable g ((Measure.pi fun _ : Fin m ↦ μX).map (fun x ↦ c • x)) := by
    have hpos_c : ∀ᵐ t ∂μX.map (c * ·), 0 < t := by
      rw [ae_map_iff (measurable_const_mul c).aemeasurable measurableSet_Ioi]
      exact hpos.mono fun x hx ↦ mul_pos hc hx
    have hint_c : Integrable id (μX.map (c * ·)) := by
      rw [integrable_map_measure aestronglyMeasurable_id (measurable_const_mul c).aemeasurable]
      exact hint.const_mul c
    rw [← hmp_pi]
    exact (hg.integrable_pi hpos_c hint_c).aestronglyMeasurable
  have hmean_c : (∫ t, t ∂μX.map (c * ·)) = c * ∫ t, t ∂μX := by
    change (∫ t, id t ∂μX.map (c * ·)) = c * ∫ t, id t ∂μX
    rw [integral_map (measurable_const_mul c).aemeasurable aestronglyMeasurable_id]
    exact integral_const_mul c _
  rw [nsii_def, hmp_pi, integral_map (measurable_const_smul c).aemeasurable hint_g, hmean_c]
  have hhom : (∫ x : Fin m → ℝ, g (c • x) ∂Measure.pi (fun _ ↦ μX)) =
      c * ∫ x : Fin m → ℝ, g x ∂Measure.pi (fun _ ↦ μX) := by
    rw [← integral_const_mul]
    exact integral_congr_ae ((ae_posOrthant_pi hpos).mono fun x hx ↦ hg.homog_on hc hx)
  rw [hhom, nsii_def]
  have hcx : c ≠ 0 := hc.ne'
  calc
    (c * ∫ x, g x ∂Measure.pi fun _ : Fin m ↦ μX) /
        ((m : ℝ) * nsiiConst g * (c * ∫ x, x ∂μX))
      = (c * ∫ x, g x ∂Measure.pi fun _ : Fin m ↦ μX) /
          (c * ((m : ℝ) * nsiiConst g * ∫ x, x ∂μX)) := by ring_nf
    _ = (∫ x, g x ∂Measure.pi fun _ : Fin m ↦ μX) /
          ((m : ℝ) * nsiiConst g * ∫ x, x ∂μX) := mul_div_mul_left _ _ hcx

/-! ### 4. $U$-Statistic, Estimator $\widehat{I(g)}$, Bias, MSE, and Dirichlet Expectation -/

/-- Sample mean $\overline{X} = \frac{1}{n} \sum_{i=1}^n x_i$, defined via
`ProbabilityTheory.sampleMean`. -/
public noncomputable abbrev sampleMean {n : ℕ} : (Fin n → ℝ) → ℝ :=
  ProbabilityTheory.sampleMean

/-- Defining formula for `sampleMean`. -/
theorem sampleMean_def {n : ℕ} (x : Fin n → ℝ) :
    sampleMean x = (∑ i : Fin n, x i) / (n : ℝ) := by
  rw [sampleMean, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]

/-- Pointwise evaluation of `sampleMean`. -/
theorem sampleMean_apply {n : ℕ} (x : Fin n → ℝ) :
    sampleMean x = (∑ i : Fin n, x i) / (n : ℝ) := by
  rw [sampleMean, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]

/-- The $U$-statistic $U_n(g) = \binom{n}{m}^{-1} \sum_{1 \le i_1 < \cdots < i_m \le n}
g(x_{i_1}, \ldots, x_{i_m})$, represented canonically via
`ProbabilityTheory.empiricalUStat`. -/
noncomputable def uStat {m n : ℕ} (g : (Fin m → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  empiricalUStat m g x

/-- Defining formula for `uStat`. -/
theorem uStat_def {m n : ℕ} (g : (Fin m → ℝ) → ℝ) (x : Fin n → ℝ) :
    uStat g x = empiricalUStat m g x := by rfl

theorem uStat_eq_sum_orderEmbedding {m n : ℕ} (g : (Fin m → ℝ) → ℝ) (x : Fin n → ℝ) :
    uStat g x = (n.choose m : ℝ)⁻¹ * ∑ e : Fin m ↪o Fin n, g (x ∘ e) :=
  empiricalUStat_def m g x

/-- Natural $U$-statistic ratio estimator $\widehat{I(g)} = \frac{U_n(g)}{m C_g \overline{X}}$. -/
noncomputable def nsiiEstimator {m n : ℕ} (g : (Fin m → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  uStat g x / ((m : ℝ) * nsiiConst g * sampleMean x)

/-- Defining formula for `nsiiEstimator`. -/
theorem nsiiEstimator_def {m n : ℕ} (g : (Fin m → ℝ) → ℝ) (x : Fin n → ℝ) :
    nsiiEstimator g x = uStat g x / ((m : ℝ) * nsiiConst g * sampleMean x) := by rfl

theorem measurable_sampleMean {n : ℕ} : Measurable (sampleMean (n := n)) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i).div_const
    (Fintype.card (Fin n) : ℝ)

theorem measurable_uStat {m n : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : Measurable g) :
    Measurable (uStat (n := n) g) :=
  measurable_empiricalUStat hg (fun i ↦ measurable_pi_apply i)

theorem measurable_nsiiEstimator {m n : ℕ} {g : (Fin m → ℝ) → ℝ} (hg : Measurable g) :
    Measurable (nsiiEstimator (n := n) g) :=
  (measurable_uStat hg).div (measurable_sampleMean.const_mul ((m : ℝ) * nsiiConst g))

/-- On positive samples $x \in (0, \infty)^n$ with $n \ge 1$, a degree-one homogeneous generator
$g$ satisfies $\widehat{I(g)}(x) = \frac{n}{m C_g} U_n(g)(x / S)$ where $S = \sum_{i=1}^n x_i$. -/
theorem nsiiEstimator_eq_uStat_dirichletNormalize {m n : ℕ} (hn : 1 ≤ n)
    {g : (Fin m → ℝ) → ℝ} (hg : IsNSIIGenerator m g) {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) :
    nsiiEstimator g x =
      ((n : ℝ) / ((m : ℝ) * nsiiConst g)) * uStat g (dirichletNormalize x).ofLp := by
  have hS_pos : 0 < ∑ i : Fin n, x i := sum_pos_of_mem_posOrthant hn hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC_pos : 0 < nsiiConst g := hg.nsiiConst_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hg.m_pos
  rw [nsiiEstimator_def, sampleMean_def, uStat_eq_sum_orderEmbedding, uStat_eq_sum_orderEmbedding]
  have hsum_hom :
      ∑ e : Fin m ↪o Fin n, g (x ∘ e) =
        (∑ i : Fin n, x i) * ∑ e : Fin m ↪o Fin n, g ((dirichletNormalize x).ofLp ∘ e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have he_pos : ((dirichletNormalize x).ofLp ∘ e) ∈ posOrthant m := by
      intro k
      change 0 < dirichletNormalize x (e k)
      rw [dirichletNormalize_apply]
      exact div_pos (hx (e k)) hS_pos
    have hxe : (x ∘ e) = (∑ i : Fin n, x i) • ((dirichletNormalize x).ofLp ∘ e) := by
      ext k
      change x (e k) = (∑ i : Fin n, x i) * dirichletNormalize x (e k)
      rw [dirichletNormalize_apply, mul_div_cancel₀ _ hS_pos.ne']
    rw [hxe, hg.homog_on hS_pos he_pos]
  rw [hsum_hom]
  field_simp [hS_pos.ne', hn_pos.ne', hC_pos.ne', hm_pos.ne']

/-- Pointwise bound $0 \le \widehat{I(g)}(x) \le 1$ on $(0, \infty)^n$ for $n \ge m$. -/
theorem nsiiEstimator_mem_Icc {m n : ℕ} (hmn : m ≤ n) {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    nsiiEstimator g x ∈ Icc (0 : ℝ) 1 := by
  have hn : 1 ≤ n := hg.m_pos.trans hmn
  have hS_pos : 0 < ∑ i : Fin n, x i := sum_pos_of_mem_posOrthant hn hx
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hg.m_pos
  have hC_pos : 0 < nsiiConst g := hg.nsiiConst_pos
  have hchoose_pos : (0 : ℝ) < n.choose m := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  constructor
  · rw [nsiiEstimator_def, sampleMean_def, uStat_eq_sum_orderEmbedding]
    refine div_nonneg (mul_nonneg (inv_nonneg.mpr hchoose_pos.le)
      (Finset.sum_nonneg fun e _ ↦ hg.nonneg_on fun k ↦ hx (e k))) ?_
    exact mul_nonneg (mul_nonneg hm_pos.le hC_pos.le) (div_nonneg hS_pos.le hn_pos.le)
  · rw [nsiiEstimator_def, sampleMean_def, uStat_eq_sum_orderEmbedding,
      div_le_one (mul_pos (mul_pos hm_pos hC_pos) (div_pos hS_pos hn_pos))]
    have hbound :
        ∑ e : Fin m ↪o Fin n, g (x ∘ e) ≤
          nsiiConst g * ∑ e : Fin m ↪o Fin n, ∑ k : Fin m, x (e k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ ↦ hg.le_nsiiConst_mul_sum fun k ↦ hx (e k)
    have hcount :
        ∑ e : Fin m ↪o Fin n, ∑ k : Fin m, x (e k) =
          ((n - 1).choose (m - 1) : ℝ) * ∑ j : Fin n, x j := by
      have hswap :
          ∑ e : Fin m ↪o Fin n, ∑ k : Fin m, x (e k) =
            ∑ j : Fin n, ((Finset.univ.filter fun e : Fin m ↪o Fin n ↦
              j ∈ Finset.univ.image e).card : ℝ) * x j := by
        calc
          ∑ e : Fin m ↪o Fin n, ∑ k : Fin m, x (e k)
            = ∑ e : Fin m ↪o Fin n, ∑ j ∈ Finset.univ.image e, x j := by
                refine Finset.sum_congr rfl fun e _ ↦ ?_
                rw [Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
          _ = ∑ e : Fin m ↪o Fin n, ∑ j : Fin n, if j ∈ Finset.univ.image e then x j else 0 := by
                refine Finset.sum_congr rfl fun e _ ↦ ?_
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ j : Fin n, ∑ e : Fin m ↪o Fin n, if j ∈ Finset.univ.image e then x j else 0 :=
                Finset.sum_comm
          _ = ∑ j : Fin n, ((Finset.univ.filter fun e : Fin m ↪o Fin n ↦
                j ∈ Finset.univ.image e).card : ℝ) * x j := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ProbabilityTheory.card_orderEmbedding_mem_range hg.m_pos j]
    have hchoose_id : n * (n - 1).choose (m - 1) = m * n.choose m := by
      have h1 := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
      rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hg.m_pos, mul_comm (n.choose m) m] at h1
    have hchoose_real : (n : ℝ) * ((n - 1).choose (m - 1) : ℝ) = (m : ℝ) * (n.choose m : ℝ) := by
      exact_mod_cast hchoose_id
    calc
      (n.choose m : ℝ)⁻¹ * ∑ e : Fin m ↪o Fin n, g (x ∘ e)
        ≤ (n.choose m : ℝ)⁻¹ *
            (nsiiConst g * (((n - 1).choose (m - 1) : ℝ) * ∑ j : Fin n, x j)) := by
            rw [← hcount]
            exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hchoose_pos.le)
      _ = (m : ℝ) * nsiiConst g * ((∑ i : Fin n, x i) / (n : ℝ)) := by
            field_simp [hchoose_pos.ne', hn_pos.ne']
            linarith [congrArg (fun t ↦ t * nsiiConst g * ∑ j : Fin n, x j) hchoose_real]

/-- Finite-sample bias $\mathrm{Bias}(\widehat{I(g)}, I(g)) = \mathbb{E}[\widehat{I(g)}] - I(g)$. -/
noncomputable def nsiiEstimatorBias {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (g : (Fin m → ℝ) → ℝ) (μX : Measure ℝ) (X : Fin n → Ω → ℝ) : ℝ :=
  (∫ ω, nsiiEstimator g (fun i ↦ X i ω) ∂P) - nsii g μX

/-- Defining formula for `nsiiEstimatorBias`. -/
theorem nsiiEstimatorBias_def {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (g : (Fin m → ℝ) → ℝ) (μX : Measure ℝ) (X : Fin n → Ω → ℝ) :
    nsiiEstimatorBias P g μX X =
      (∫ ω, nsiiEstimator g (fun i ↦ X i ω) ∂P) - nsii g μX := by rfl

/-- Finite-sample mean squared error $\mathrm{MSE}[\widehat{I(g)}] =
\mathbb{E}[(\widehat{I(g)} - I(g))^2]$. -/
noncomputable def nsiiEstimatorMSE {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (g : (Fin m → ℝ) → ℝ) (μX : Measure ℝ) (X : Fin n → Ω → ℝ) : ℝ :=
  ∫ ω, (nsiiEstimator g (fun i ↦ X i ω) - nsii g μX) ^ 2 ∂P

/-- Defining formula for `nsiiEstimatorMSE`. -/
theorem nsiiEstimatorMSE_def {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (g : (Fin m → ℝ) → ℝ) (μX : Measure ℝ) (X : Fin n → Ω → ℝ) :
    nsiiEstimatorMSE P g μX X =
      ∫ ω, (nsiiEstimator g (fun i ↦ X i ω) - nsii g μX) ^ 2 ∂P := by rfl

/-- Expectation $\mathbb{E}_{\mathrm{Dir}(a)}[f(V_1, \ldots, V_k)]$ of a function
$f : (\mathrm{Fin}\,k \to \mathbb{R}) \to \mathbb{R}$ under `dirichletMeasure a`. -/
noncomputable def dirichletExpectation {k : ℕ} (a : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ v, f v.ofLp ∂dirichletMeasure a

/-- Defining formula for `dirichletExpectation`. -/
theorem dirichletExpectation_def {k : ℕ} (a : Fin k → ℝ) (f : (Fin k → ℝ) → ℝ) :
    dirichletExpectation a f = ∫ v, f v.ofLp ∂dirichletMeasure a := by rfl

theorem ae_posOrthant_dirichletMeasure {k : ℕ} (a : Fin k → ℝ) :
    ∀ᵐ v ∂dirichletMeasure a, v.ofLp ∈ posOrthant k := by
  filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a)] with v hv i
  exact hv i

theorem IsNSIIGenerator.integrable_dirichletMeasure {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) :
    Integrable (fun v : EuclideanSpace ℝ (Fin m) ↦ g v.ofLp) (dirichletMeasure a) := by
  have : Nonempty (Fin m) := ⟨⟨0, hg.m_pos⟩⟩
  have hprob := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  refine (integrable_const (nsiiConst g)).mono'
    (hg.measurable.comp (EuclideanSpace.equiv (Fin m) ℝ).continuous.measurable).aestronglyMeasurable
    ?_
  filter_upwards [ae_posOrthant_dirichletMeasure a,
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := a)] with v hv hsum
  rw [Real.norm_of_nonneg (hg.nonneg_on hv)]
  calc
    g v.ofLp ≤ nsiiConst g * ∑ i : Fin m, v.ofLp i := hg.le_nsiiConst_mul_sum hv
    _ = nsiiConst g := by
          have hsum' : ∑ i : Fin m, v.ofLp i = 1 := hsum
          rw [hsum', mul_one]

theorem IsNSIIGenerator.dirichletExpectation_nonneg {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    (hg : IsNSIIGenerator m g) (a : Fin m → ℝ) : 0 ≤ dirichletExpectation a g :=
  integral_nonneg_of_ae ((ae_posOrthant_dirichletMeasure a).mono fun _ hv ↦ hg.nonneg_on hv)

end Papers.arxiv_2610_05621
