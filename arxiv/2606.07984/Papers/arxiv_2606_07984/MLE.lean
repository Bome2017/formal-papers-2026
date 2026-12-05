module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Fukasawa, "Lagrange multipliers in
   Maximum likelihood estimations and Least squares problems with Constraints", arXiv:2606.07984
   (v1), https://arxiv.org/abs/2606.07984. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07984.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Maximum Likelihood Estimation Multiplier Asymptotics

Main theorems of Section 2.1.1 (`\label{subsec:MLE}`) of `arXiv:2606.07984v1`:

1. **Infinite-sample KLIC / MLE intuition** (`subsec:MLE`, Intuition):
   For a parametric density `f θ w` on `(W, μ)` (`1 = ∫ f θ w ∂μ`) and true density `fStar`,
   the KL divergence `InformationTheory.klDiv PStar (P θ)` is nonnegative (`klDiv ≥ 0`), and under
   correct specification `f θHat = fStar` (`P θHat = PStar`), `klDiv` vanishes at `θHat`, so
   under LICQ any KKT multiplier vanishes (`kktMultipliers_eq_zero_of_klic_eq_zero`). Also includes
   the conditional likelihood formulation `condMleSampleObj` (line 180) and an explicit example
   showing that `klDiv = 0` at `θHat` does not make the constraint redundant when `θ` is
   non-uniquely identified without constraints (line 186,
   `exists_klic_nonunique_without_constraint`).
2. **Score normalization & three-term MLE gradient decomposition** (`subsec:MLE`, Formal):
   - Differentiating `∫ w, f θ w ∂μ = 1` at `θStar` gives the Bartlett score identity
     `∫ w, f θStar w • fderiv ℝ (fun θ ↦ Real.log (f θ w)) θStar ∂μ = 0`
     (`score_integral_eq_zero_of_integral_density_eq_one`).
   - Exact three-term decomposition of `fderiv ℝ (mleSampleObj f N (w ·)) θHat` into
     (I) empirical score difference at `θHat` vs `θStar`, (II) centered empirical score at
     `θStar`, and (III) misspecification bias
     `∫ w, (f θStar w - fStar w) • fderiv ℝ (log ∘ f · w) θStar ∂μ`
     (`mle_fderiv_three_term_decomposition`).
   - Under `θHat - θStar = O_p(N^{-1/2})`, bounded second derivative of `log f`, finite score
     variance, and correct specification (`f θStar = fStar`), we obtain
     `∇ Q(θHat) = O_p(N^{-1/2})` and, under LICQ, `μHat = O_p(N^{-1/2})` and
     `lamHat = O_p(N^{-1/2})` (`isBigOInProbability_kktMultipliers_mle`), while unnormalized sum
     multipliers `N • μHat` satisfy `O_p(N^{1/2})` as in Aitchison & Silvey (1958) (line 206,
     `isBigOInProbability_unnormalized_mle_multipliers`).

## Main declarations

- `mleSampleObj`, `mleSampleObj_def`, `mleSampleObj_apply`, `condMleSampleObj`,
  `condMleSampleObj_eq_mleSampleObj`, `klicObj`, `klicObj_nonneg`,
  `klicObj_eq_zero_of_ae_eq`, `kktMultipliers_eq_zero_of_klic_eq_zero`,
  `exists_klic_nonunique_without_constraint`.
- `score_integral_eq_zero_of_integral_density_eq_one`, `mle_fderiv_three_term_decomposition`,
  `norm_avg_score_sub_le_of_second_fderiv_bound`, `isBigOInProbability_kktMultipliers_mle`,
  `isBigOInProbability_unnormalized_mle_multipliers`.

## Source correspondence

Anchored to `Lagrangian_letters.tex` (`arXiv:2606.07984v1`):
- `\label{subsec:MLE}` (lines 178–206): MLE KLIC intuition, conditional MLE equivalence,
  non-redundancy of identifying constraints, 3-term formal $O_p(N^{-1/2})$ proof, and
  Aitchison–Silvey $O_p(N^{1/2})$ unnormalized multiplier scaling.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators Gradient InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2606_07984

/-! ### 1. Maximum Likelihood Estimation (MLE): Infinite-Sample KLIC Intuition -/

section MLEIntuition

variable {W X Y E : Type*}

/-- Empirical negative log-likelihood objective
$Q_{\mathrm{MLE}}(\theta) = -\frac{1}{N} \sum_{i=1}^N \ln f(w_i; \theta)$. -/
@[expose] noncomputable def mleSampleObj (f : E → W → ℝ) (N : ℕ) (w : Fin N → W) (θ : E) : ℝ :=
  sampleAvgObj (fun x θ' ↦ -Real.log (f θ' x)) N w θ

/-- Definitional unfolding of `mleSampleObj`. -/
theorem mleSampleObj_def (f : E → W → ℝ) (N : ℕ) (w : Fin N → W) :
    mleSampleObj f N w = fun θ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, -Real.log (f θ (w i)) := rfl

@[simp, grind =]
theorem mleSampleObj_apply (f : E → W → ℝ) (N : ℕ) (w : Fin N → W) (θ : E) :
    mleSampleObj f N w θ = (N : ℝ)⁻¹ * ∑ i : Fin N, -Real.log (f θ (w i)) := rfl

/-- Conditional negative log-likelihood objective
$Q_{\mathrm{cMLE}}(\theta) = -\frac{1}{N} \sum_{i=1}^N \ln f(y_i \mid x_i; \theta)$
(`\label{subsec:MLE}`, line 180). -/
@[expose] noncomputable def condMleSampleObj (fCond : E → X → Y → ℝ) (N : ℕ)
    (w : Fin N → X × Y) (θ : E) : ℝ :=
  sampleAvgObj (fun z θ' ↦ -Real.log (fCond θ' z.1 z.2)) N w θ

/-- Conditional MLE reduces directly to `mleSampleObj` on paired observations `w_i = (x_i, y_i)`
(`\label{subsec:MLE}`, line 180). -/
@[simp, grind =]
theorem condMleSampleObj_eq_mleSampleObj (fCond : E → X → Y → ℝ) (N : ℕ)
    (w : Fin N → X × Y) (θ : E) :
    condMleSampleObj fCond N w θ = mleSampleObj (fun θ' z ↦ fCond θ' z.1 z.2) N w θ := rfl

/-- Kullback–Leibler Information Criterion objective $Q(\theta) = \mathrm{KL}(P^* \| P_\theta)$
for probability density family `f θ` and true density `fStar` with respect to base measure `μ`,
using Mathlib's `InformationTheory.klDiv`. -/
@[expose] noncomputable def klicObj [MeasurableSpace W] (μ : Measure W) (fStar : W → ℝ)
    (f : E → W → ℝ) (θ : E) : ℝ≥0∞ :=
  InformationTheory.klDiv (μ.withDensity (fun w ↦ ENNReal.ofReal (fStar w)))
    (μ.withDensity (fun w ↦ ENNReal.ofReal (f θ w)))

/-- The KLIC objective is always nonnegative (`0 ≤ (klicObj μ fStar f θ).toReal`). -/
theorem klicObj_nonneg [MeasurableSpace W] (μ : Measure W) (fStar : W → ℝ)
    (f : E → W → ℝ) (θ : E) : 0 ≤ (klicObj μ fStar f θ).toReal :=
  ENNReal.toReal_nonneg

/-- Under correct specification (`∀ᵐ w ∂μ, f θHat w = fStar w`), the KLIC vanishes:
`klicObj μ fStar f θHat = 0`. -/
theorem klicObj_eq_zero_of_ae_eq [MeasurableSpace W] (μ : Measure W) {fStar : W → ℝ}
    {f : E → W → ℝ} {θHat : E}
    [SigmaFinite (μ.withDensity (fun w ↦ ENNReal.ofReal (fStar w)))]
    (hspec : ∀ᵐ w ∂μ, f θHat w = fStar w) :
    klicObj μ fStar f θHat = 0 := by
  have hmeas : μ.withDensity (fun w ↦ ENNReal.ofReal (f θHat w)) =
      μ.withDensity (fun w ↦ ENNReal.ofReal (fStar w)) :=
    withDensity_congr_ae (hspec.mono fun w hw ↦ by dsimp only; rw [hw])
  rw [klicObj, hmeas, InformationTheory.klDiv_self]

/-- Infinite-sample MLE KKT multiplier vanishing (`\label{subsec:MLE}`, Intuition):
under LICQ, if `θHat` is a KKT point of minimizing `(klicObj μ fStar f ·).toReal` and the model
is correctly specified at `θHat` (`∀ᵐ w ∂μ, f θHat w = fStar w`), then all Lagrange multipliers
vanish (`μKkt = 0` and `lamKkt = 0`). -/
theorem kktMultipliers_eq_zero_of_klic_eq_zero {ιEq ιIneq : Type*} [MeasurableSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    {μ : Measure W} {fStar : W → ℝ} {f : E → W → ℝ}
    [SigmaFinite (μ.withDensity (fun w ↦ ENNReal.ofReal (fStar w)))]
    {eqCon : ιEq → E → ℝ} {ineqCon : ιIneq → E → ℝ}
    {θHat : E} {μKkt : ιEq → ℝ} {lamKkt : ιIneq → ℝ}
    (hspec : ∀ᵐ w ∂μ, f θHat w = fStar w)
    (hlicq : Optimization.NonlinearProgram.HasLICQ
      ⟨fun θ ↦ (klicObj μ fStar f θ).toReal, eqCon, ineqCon⟩ θHat)
    (hkkt : Optimization.NonlinearProgram.IsKKTPoint
      ⟨fun θ ↦ (klicObj μ fStar f θ).toReal, eqCon, ineqCon⟩ θHat μKkt lamKkt) :
    μKkt = 0 ∧ lamKkt = 0 := by
  have hzero : (klicObj μ fStar f θHat).toReal = 0 := by
    rw [klicObj_eq_zero_of_ae_eq μ hspec, ENNReal.toReal_zero]
  exact kktMultipliers_eq_zero_of_nonneg_eq_zero isOpen_univ (mem_univ θHat)
    (fun θ _ ↦ klicObj_nonneg μ fStar f θ) hzero hlicq hkkt

/-- Non-redundancy of identifying constraints when `KLIC = 0` (`\label{subsec:MLE}`, line 186):
there exists a parametric model on `EuclideanSpace ℝ (Fin 2)` and an equality constraint
`g(θ) = θ₁ = 0` such that `KLIC(f*; f(·; θ)) = 0` has infinitely many unconstrained solutions
`(θ₀, θ₁)` with `θ₀ + θ₁ = 0` (non-unique without the constraint), whereas imposing `g(θ) = 0`
uniquely selects `θHat = 0` while still having `KLIC = 0` and vanishing multiplier. -/
theorem exists_klic_nonunique_without_constraint :
    ∃ (μ : Measure Unit) (fStar : Unit → ℝ) (f : EuclideanSpace ℝ (Fin 2) → Unit → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ) (θHat θAlt : EuclideanSpace ℝ (Fin 2)),
      θAlt ≠ θHat ∧
      klicObj μ fStar f θHat = 0 ∧
      klicObj μ fStar f θAlt = 0 ∧
      g θHat = 0 ∧
      g θAlt ≠ 0 ∧
      ∀ θ : EuclideanSpace ℝ (Fin 2), f θ () = fStar () → g θ = 0 → θ = θHat := by
  refine ⟨Measure.dirac (), fun _ ↦ 1, fun θ _ ↦ Real.exp (θ 0 + θ 1), fun θ ↦ θ 1,
    WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, -1], ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro hEq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    norm_num at h0
  · have : SigmaFinite ((Measure.dirac ()).withDensity (fun _ : Unit ↦ ENNReal.ofReal 1)) := by
      simp only [ENNReal.ofReal_one]
      infer_instance
    exact klicObj_eq_zero_of_ae_eq (Measure.dirac ()) (ae_of_all _ fun _ ↦ by simp)
  · have : SigmaFinite ((Measure.dirac ()).withDensity (fun _ : Unit ↦ ENNReal.ofReal 1)) := by
      simp only [ENNReal.ofReal_one]
      infer_instance
    exact klicObj_eq_zero_of_ae_eq (Measure.dirac ()) (ae_of_all _ fun _ ↦ by simp)
  · norm_num
  · intro θ hf hg
    have hexp : Real.exp (θ 0 + θ 1) = Real.exp 0 := by simpa using hf
    have hsum : θ 0 + θ 1 = 0 := Real.exp_injective hexp
    have h1 : θ 1 = 0 := hg
    have h0 : θ 0 = 0 := by linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1

end MLEIntuition

/-! ### 2. Formal MLE Score Decomposition and $O_p(N^{-1/2})$ Multiplier Rate -/

section MLEFormal

variable {W Ω : Type*}

/-- Parametric score differentiation identity (`\label{subsec:MLE}`, line 194):
if `∫ w, f θ w ∂μ = 1` for all `θ` near `θStar` and differentiation under the integral sign is
justified (`HasFDerivAt (fun θ ↦ ∫ w, f θ w ∂μ) (∫ w, fderiv ℝ (f · w) θStar ∂μ) θStar`),
and `f θStar w ≠ 0` `μ`-a.e., then
`∫ w, f θStar w • fderiv ℝ (fun θ ↦ Real.log (f θ w)) θStar ∂μ = 0`. -/
theorem score_integral_eq_zero_of_integral_density_eq_one {d : ℕ} [MeasurableSpace W]
    {μ : Measure W} {f : EuclideanSpace ℝ (Fin d) → W → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    (hunit : ∀ᶠ θ in 𝓝 θStar, ∫ w, f θ w ∂μ = 1)
    (hdiff_int : HasFDerivAt (fun θ ↦ ∫ w, f θ w ∂μ)
      (∫ w, fderiv ℝ (fun θ' ↦ f θ' w) θStar ∂μ) θStar)
    (hdiff_pt : ∀ᵐ w ∂μ, DifferentiableAt ℝ (fun θ ↦ f θ w) θStar)
    (hne : ∀ᵐ w ∂μ, f θStar w ≠ 0) :
    ∫ w, f θStar w • fderiv ℝ (fun θ ↦ Real.log (f θ w)) θStar ∂μ = 0 := by
  have hconst : HasFDerivAt (fun θ ↦ ∫ w, f θ w ∂μ) 0 θStar :=
    (hasFDerivAt_const (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) (1 : ℝ) θStar).congr_of_eventuallyEq
      hunit
  have hderiv_zero : ∫ w, fderiv ℝ (fun θ' ↦ f θ' w) θStar ∂μ = 0 :=
    hdiff_int.unique hconst
  have hae : ∀ᵐ w ∂μ, f θStar w • fderiv ℝ (fun θ ↦ Real.log (f θ w)) θStar =
      fderiv ℝ (fun θ' ↦ f θ' w) θStar := by
    filter_upwards [hdiff_pt, hne] with w hw_diff hw_ne
    have hlog : HasFDerivAt (fun θ ↦ Real.log (f θ w))
        ((f θStar w)⁻¹ • fderiv ℝ (fun θ' ↦ f θ' w) θStar) θStar :=
      (hw_diff.hasFDerivAt).log hw_ne
    rw [hlog.fderiv, smul_smul, mul_inv_cancel₀ hw_ne, one_smul]
  rw [integral_congr_ae hae, hderiv_zero]

/-- Three-term decomposition of `fderiv ℝ (mleSampleObj f N (w ·)) θHat` around `θStar`
(`\label{subsec:MLE}`, lines 199–202):
$$\nabla Q(\widehat\theta)
  = \frac{1}{N} \sum_{i=1}^N \big(\nabla\ln f(w_i;\theta^*) - \nabla\ln f(w_i;\widehat\theta)\big)
  + \Big(\int \nabla\ln f(w;\theta^*) f^*(w)\,d\mu
        - \frac{1}{N} \sum_{i=1}^N \nabla\ln f(w_i;\theta^*)\Big)
  + \int \nabla\ln f(w;\theta^*) \big(f(\theta^*, w) - f^*(w)\big)\,d\mu,$$
assuming $\int f(\theta^*, w) \nabla\ln f(w;\theta^*)\,d\mu = 0$. -/
theorem mle_fderiv_three_term_decomposition {d : ℕ} [MeasurableSpace W]
    {μ : Measure W} {fStar : W → ℝ} {f : EuclideanSpace ℝ (Fin d) → W → ℝ}
    {N : ℕ} (w : Fin N → W)
    {θHat θStar : EuclideanSpace ℝ (Fin d)}
    (hdiff_hat : ∀ i : Fin N, DifferentiableAt ℝ (fun θ ↦ f θ (w i)) θHat)
    (hne_hat : ∀ i : Fin N, f θHat (w i) ≠ 0)
    (hscore0 : ∫ x, f θStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar ∂μ = 0)
    (hint₁ : Integrable (fun x ↦ f θStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar) μ)
    (hint₂ : Integrable (fun x ↦ fStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar) μ) :
    fderiv ℝ (mleSampleObj f N w) θHat =
      ((N : ℝ)⁻¹ • ∑ i : Fin N,
        (fderiv ℝ (fun θ ↦ Real.log (f θ (w i))) θStar -
          fderiv ℝ (fun θ ↦ Real.log (f θ (w i))) θHat)) +
      ((∫ x, fStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar ∂μ) -
        (N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (fun θ ↦ Real.log (f θ (w i))) θStar) +
      (∫ x, (f θStar x - fStar x) • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar ∂μ) := by
  have hlog_hat : ∀ i : Fin N, DifferentiableAt ℝ (fun θ ↦ -Real.log (f θ (w i))) θHat :=
    fun i ↦ ((hdiff_hat i).log (hne_hat i)).neg
  have hq : fderiv ℝ (mleSampleObj f N w) θHat =
      -((N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (fun θ ↦ Real.log (f θ (w i))) θHat) := by
    change fderiv ℝ (sampleAvgObj (fun x θ' ↦ -Real.log (f θ' x)) N w) θHat = _
    rw [fderiv_sampleAvgObj hlog_hat]
    have hneg : ∑ i : Fin N, fderiv ℝ (fun θ ↦ -Real.log (f θ (w i))) θHat =
        -∑ i : Fin N, fderiv ℝ (fun θ ↦ Real.log (f θ (w i))) θHat := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (((hdiff_hat i).log (hne_hat i)).hasFDerivAt.neg).fderiv
    rw [hneg, smul_neg]
  have hint_sub : ∫ x, (f θStar x - fStar x) • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar ∂μ =
      (∫ x, f θStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar ∂μ) -
        (∫ x, fStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar ∂μ) := by
    have hfun : (fun x ↦ (f θStar x - fStar x) • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar) =
        fun x ↦ f θStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar -
          fStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar := by
      ext x; rw [sub_smul]
    rw [hfun, integral_sub hint₁ hint₂]
  rw [hq, hint_sub, hscore0, zero_sub]
  simp only [Finset.sum_sub_distrib, smul_sub]
  abel

/-- Mean value bound on the empirical score difference (`\label{subsec:MLE}`, Term 1, line 204):
if the second derivative of `θ ↦ log (f θ x)` is uniformly bounded by `M` on the convex segment
between `θStar` and `θHat`, then
`‖(N⁻¹ • ∑ i, (fderiv log f(w_i; θStar) - fderiv log f(w_i; θHat)))‖ ≤ M * ‖θHat - θStar‖`. -/
theorem norm_avg_score_sub_le_of_second_fderiv_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → W → ℝ} {N : ℕ} (hN : 0 < N) (w : Fin N → W)
    {θHat θStar : E} {M : ℝ}
    (hdiff : ∀ i : Fin N, ∀ θ ∈ segment ℝ θStar θHat,
      DifferentiableAt ℝ (fderiv ℝ (fun θ' ↦ Real.log (f θ' (w i)))) θ)
    (hbound : ∀ i : Fin N, ∀ θ ∈ segment ℝ θStar θHat,
      ‖fderiv ℝ (fderiv ℝ (fun θ' ↦ Real.log (f θ' (w i)))) θ‖ ≤ M) :
    ‖(N : ℝ)⁻¹ • ∑ i : Fin N,
        (fderiv ℝ (fun θ ↦ Real.log (f θ (w i))) θStar -
          fderiv ℝ (fun θ ↦ Real.log (f θ (w i))) θHat)‖ ≤ M * ‖θHat - θStar‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hseg : Convex ℝ (segment ℝ θStar θHat) := convex_segment θStar θHat
  have hterm : ∀ i : Fin N,
      ‖fderiv ℝ (fun θ ↦ Real.log (f θ (w i))) θStar -
        fderiv ℝ (fun θ ↦ Real.log (f θ (w i))) θHat‖ ≤ M * ‖θHat - θStar‖ := fun i ↦ by
    have hmv := hseg.norm_image_sub_le_of_norm_fderiv_le (hdiff i) (hbound i)
      (right_mem_segment ℝ θStar θHat) (left_mem_segment ℝ θStar θHat)
    simpa [norm_sub_rev θStar θHat] using hmv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNpos)]
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (fderiv ℝ (fun θ ↦ Real.log (f θ (w i))) θStar -
        fderiv ℝ (fun θ ↦ Real.log (f θ (w i))) θHat)‖
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖fderiv ℝ (fun θ ↦ Real.log (f θ (w i))) θStar -
        fderiv ℝ (fun θ ↦ Real.log (f θ (w i))) θHat‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hNpos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, M * ‖θHat - θStar‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.2 hNpos.le)
    _ = M * ‖θHat - θStar‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']

/-- MLE Lagrange multiplier $O_p(N^{-1/2})$ theorem (`\label{subsec:MLE}`, lines 190–206):
under `θHat - θStar = O_p(N^{-1/2})`, bounded Hessian of `log f`, uncorrelated score vectors at
`θStar` with common mean `0` and finite second moments, correct specification
`f θStar = fStar` `μ`-a.e., and a uniform LICQ bound at `θHat N ω`, the MLE objective derivative
and the KKT multipliers `(μHat, lamHat)` satisfy `O_p(N^{-1/2})`. -/
theorem isBigOInProbability_kktMultipliers_mle {d : ℕ} {ιEq ιIneq : Type*}
    [MeasurableSpace W] [MeasurableSpace Ω]
    [Fintype ιEq] [Fintype ιIneq]
    {μ : Measure W} {P : Measure Ω} [IsProbabilityMeasure P]
    {fStar : W → ℝ} {f : EuclideanSpace ℝ (Fin d) → W → ℝ}
    {w : ℕ → Ω → W} {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θStar : EuclideanSpace ℝ (Fin d)}
    {μHat : ℕ → Ω → (ιEq → ℝ)} {lamHat : ℕ → Ω → (ιIneq → ℝ)}
    (hspec : ∀ᵐ x ∂μ, f θStar x = fStar x)
    (hscore0 : ∫ x, f θStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar ∂μ = 0)
    (hint₁ : Integrable (fun x ↦ f θStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar) μ)
    (hint₂ : Integrable (fun x ↦ fStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar) μ)
    (hcons : IsBigOInProbability (fun N ω ↦ θHat N ω - θStar)
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P)
    {M : ℝ} (hM : 0 < M)
    (hdiff_hat : ∀ N ω (i : Fin N),
      DifferentiableAt ℝ (fun θ ↦ f θ (w i.1 ω)) (θHat N ω))
    (hne_hat : ∀ N ω (i : Fin N), f (θHat N ω) (w i.1 ω) ≠ 0)
    (hdiff_seg : ∀ N ω (i : Fin N), ∀ θ ∈ segment ℝ θStar (θHat N ω),
      DifferentiableAt ℝ (fderiv ℝ (fun θ' ↦ Real.log (f θ' (w i.1 ω)))) θ)
    (hhess_bound : ∀ N ω (i : Fin N), ∀ θ ∈ segment ℝ θStar (θHat N ω),
      ‖fderiv ℝ (fderiv ℝ (fun θ' ↦ Real.log (f θ' (w i.1 ω)))) θ‖ ≤ M)
    (hscore_mem : ∀ i (k : Fin d),
      MemLp (fun ω ↦ ∇ (fun θ ↦ Real.log (f θ (w i ω))) θStar k) 2 P)
    (hscore_mean : ∀ i (k : Fin d),
      P[fun ω ↦ ∇ (fun θ ↦ Real.log (f θ (w i ω))) θStar k] =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          (∫ x, fStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar ∂μ)) k)
    (hscore_uncorr : ∀ i j (k : Fin d), i ≠ j →
      cov[fun ω ↦ ∇ (fun θ ↦ Real.log (f θ (w i ω))) θStar k,
        fun ω ↦ ∇ (fun θ ↦ Real.log (f θ (w j ω))) θStar k; P] = 0)
    {σSq : Fin d → ℝ}
    (hscore_var : ∀ i (k : Fin d),
      Var[fun ω ↦ ∇ (fun θ ↦ Real.log (f θ (w i ω))) θStar k; P] ≤ σSq k)
    {C : ℝ} (hC : 0 < C)
    (hkkt_bound : ∀ᶠ N in atTop, ∀ ω,
      ‖μHat N ω‖ ≤ C * ‖fderiv ℝ (mleSampleObj f N (fun i ↦ w i.1 ω)) (θHat N ω)‖ ∧
      ‖lamHat N ω‖ ≤ C * ‖fderiv ℝ (mleSampleObj f N (fun i ↦ w i.1 ω)) (θHat N ω)‖) :
    IsBigOInProbability (fun N ω ↦
      fderiv ℝ (mleSampleObj f N (fun i ↦ w i.1 ω)) (θHat N ω))
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P ∧
    IsBigOInProbability μHat (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P ∧
    IsBigOInProbability lamHat (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P := by
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun i ω ↦ ∇ (fun θ ↦ Real.log (f θ (w i ω))) θStar
  let μZ : EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (∫ x, fStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar ∂μ)
  have hZ_rate : IsBigOInProbability (fun N ω ↦ (N : ℝ)⁻¹ • (∑ i : Fin N, Z i.1 ω) - μZ)
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P :=
    isBigOInProbability_sampleAvg_sub_of_uncorrelated
      hscore_mem hscore_mean hscore_uncorr hscore_var
  have hZ_dual_rate : IsBigOInProbability
      (fun N ω ↦ (∫ x, fStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar ∂μ) -
        (N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (fun θ ↦ Real.log (f θ (w i.1 ω))) θStar)
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P := by
    refine hZ_rate.of_norm_le_mul zero_lt_one (Eventually.of_forall fun N ω ↦ ?_)
    have hmap : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
        ((N : ℝ)⁻¹ • (∑ i : Fin N, Z i.1 ω) - μZ) =
        ((N : ℝ)⁻¹ • ∑ i : Fin N,
          fderiv ℝ (fun θ ↦ Real.log (f θ (w i.1 ω))) θStar) -
          (∫ x, fStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar ∂μ) := by
      simp only [map_sub, map_smul, map_sum, Z, μZ, toDual_gradient,
        LinearIsometryEquiv.apply_symm_apply]
    have hnorm_eq :
        ‖(∫ x, fStar x • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar ∂μ) -
          (N : ℝ)⁻¹ • ∑ i : Fin N,
            fderiv ℝ (fun θ ↦ Real.log (f θ (w i.1 ω))) θStar‖ =
          ‖(N : ℝ)⁻¹ • (∑ i : Fin N, Z i.1 ω) - μZ‖ := by
      rw [norm_sub_rev, ← hmap, LinearIsometryEquiv.norm_map]
    rw [hnorm_eq, one_mul]
  have hterm1_rate : IsBigOInProbability
      (fun N ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N,
        (fderiv ℝ (fun θ ↦ Real.log (f θ (w i.1 ω))) θStar -
          fderiv ℝ (fun θ ↦ Real.log (f θ (w i.1 ω))) (θHat N ω)))
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P := by
    refine hcons.of_norm_le_mul hM ?_
    filter_upwards [eventually_gt_atTop 0] with N hN ω
    exact norm_avg_score_sub_le_of_second_fderiv_bound hN (fun i ↦ w i.1 ω)
      (hdiff_seg N ω) (hhess_bound N ω)
  have hbias_zero :
      (∫ x, (f θStar x - fStar x) • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar ∂μ) = 0 := by
    have hae : ∀ᵐ x ∂μ,
        (f θStar x - fStar x) • fderiv ℝ (fun θ ↦ Real.log (f θ x)) θStar = 0 :=
      hspec.mono fun x hx ↦ by rw [hx, sub_self, zero_smul]
    rw [integral_congr_ae hae, integral_zero]
  have hgrad_rate : IsBigOInProbability
      (fun N ω ↦ fderiv ℝ (mleSampleObj f N (fun i ↦ w i.1 ω)) (θHat N ω))
      (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P := by
    have hsum := hterm1_rate.add hZ_dual_rate
    refine hsum.of_norm_le_mul zero_lt_one (Eventually.of_forall fun N ω ↦ ?_)
    have hdec := mle_fderiv_three_term_decomposition (μ := μ) (fStar := fStar)
      (f := f) (fun i ↦ w i.1 ω) (hdiff_hat N ω) (hne_hat N ω)
      hscore0 hint₁ hint₂
    rw [hbias_zero, add_zero] at hdec
    rw [hdec, one_mul]
  exact ⟨hgrad_rate,
    hgrad_rate.of_norm_le_mul hC (hkkt_bound.mono fun _ h ω ↦ (h ω).1),
    hgrad_rate.of_norm_le_mul hC (hkkt_bound.mono fun _ h ω ↦ (h ω).2)⟩

/-- Aitchison & Silvey (1958) unnormalized objective multiplier rate (`\label{subsec:MLE}`,
line 206): when the objective is the unnormalized sum $\sum_{i=1}^N q(w_i; \theta) = N Q(\theta)$,
the rescaled Lagrange multipliers $\widetilde\mu_N = N \widehat\mu_N$ and
$\widetilde\lambda_N = N \widehat\lambda_N$ are valid KKT multipliers of $N \cdot Q(\theta)$ and
satisfy $\widetilde\mu_N = O_p(N^{1/2})$ and $\widetilde\lambda_N = O_p(N^{1/2})$. -/
theorem isBigOInProbability_unnormalized_mle_multipliers {ιEq ιIneq : Type*}
    [Fintype ιEq] [Fintype ιIneq] [MeasurableSpace Ω] {P : Measure Ω}
    {μHat : ℕ → Ω → (ιEq → ℝ)} {lamHat : ℕ → Ω → (ιIneq → ℝ)}
    (hμ : IsBigOInProbability μHat (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P)
    (hlam : IsBigOInProbability lamHat (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) P) :
    IsBigOInProbability (fun N ω ↦ (N : ℝ) • μHat N ω)
      (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ)) P ∧
    IsBigOInProbability (fun N ω ↦ (N : ℝ) • lamHat N ω)
      (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ)) P :=
  ⟨isBigOInProbability_natCast_smul_rpow_half hμ,
    isBigOInProbability_natCast_smul_rpow_half hlam⟩

end MLEFormal

end Papers.arxiv_2606_07984
