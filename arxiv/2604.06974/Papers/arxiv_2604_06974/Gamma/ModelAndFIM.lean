module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Pierre Delmas and Habti Abeida, "The Gaussian data assumption does not always lead to the
largest CRB" (arXiv metadata title: "The Gaussian data assumption does not always lead to the
largest Cramér-Rao bound"), arXiv:2604.06974 (v2), https://arxiv.org/abs/2604.06974. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gamma

import PaperLib.Probability.Distributions.GammaScoreMoments
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Gamma Observation Model, Reparameterization Jacobian, and Fisher Information Matrices

Formalization of the Gamma observation model, parameter bijection, score vector derivatives, and
integral Fisher information matrices from Section IV-C (`paper4.tex`, lines 375–398) of
Delmas and Abeida, *"The Gaussian data assumption does not always lead to the largest CRB"*
(`arXiv:2604.06974v2`).

## Main declarations

- `gammaObsPDF`, `gammaObsPDF_eq_gammaPDFReal`, `withDensity_gammaObsPDF_eq_gammaMeasure`,
  `gammaJointPDF`, `gammaSampleMeasure`: univariate and $n$-sample Gamma densities and product
  sample measure linked to `ProbabilityTheory.gammaMeasure` (rate $r = \beta^{-1}$).
- `integral_gammaObsPDF`, `integral_mul_gammaObsPDF`, `integral_sq_mul_gammaObsPDF`,
  `integral_var_gammaObsPDF`, `gammaObsPDF_not_symmetric_about_mean`: moments and non-symmetry.
- `gammaToMeanVar`, `meanVarToGamma`, `gammaReparamJacobian`, `gammaReparamFDeriv`,
  `meanVarToGamma_hasFDerivAt`: $(\alpha, \beta) \leftrightarrow (m, \sigma^2)$ bijection and
  joint Fréchet derivative.
- `gammaScoreAlpha`, `gammaScoreBeta`, `gammaAlphaBetaScoreVec`, `gammaMeanVarScoreVec`,
  `hasFDerivAt_log_gammaJointPDF_alphaBeta`, `hasFDerivAt_log_gammaJointPDF_meanVar`: score
  vectors and multivariate chain-rule log-likelihood derivatives.
- `gammaFIMAlphaBeta`, `gammaFIMAlphaBeta_eq`, `gammaFIMMeanVar`,
  `gammaFIMMeanVar_eq_jacobian_conj`, `gammaFIMMeanVar_eq_explicit`: integral Fisher information
  matrices under `gammaSampleMeasure`, closed forms, and congruence transformation.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_06974

open Filter MeasureTheory Matrix Set
open scoped Matrix Topology

/-! ### 1. Gamma Observation Model, Canonical Measure Link, Moments, and Non-Symmetry -/

/-- Univariate $\mathrm{Gamma}(\alpha, \beta)$ p.d.f. on $\mathbb{R}$ with shape $\alpha > 0$
and scale $\beta > 0$. -/
def gammaObsPDF (α β x : ℝ) : ℝ :=
  if 0 < x then (Real.Gamma α * β ^ α)⁻¹ * x ^ (α - 1) * Real.exp (-x / β) else 0

/-- On $(0, \infty)$, `gammaObsPDF` evaluates to $(\Gamma(\alpha)\beta^\alpha)^{-1} x^{\alpha-1}
e^{-x/\beta}$. -/
@[simp, grind =]
theorem gammaObsPDF_of_pos {α β x : ℝ} (hx : 0 < x) :
    gammaObsPDF α β x = (Real.Gamma α * β ^ α)⁻¹ * x ^ (α - 1) * Real.exp (-x / β) := by
  simp [gammaObsPDF, hx]

/-- On $(-\infty, 0]$, `gammaObsPDF` vanishes. -/
@[simp, grind =]
theorem gammaObsPDF_of_nonpos {α β x : ℝ} (hx : x ≤ 0) : gammaObsPDF α β x = 0 := by
  simp [gammaObsPDF, hx]

/-- Strict positivity of `gammaObsPDF α β x` for $\alpha > 0$, $\beta > 0$, $x > 0$. -/
theorem gammaObsPDF_pos {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    0 < gammaObsPDF α β x := by
  rw [gammaObsPDF_of_pos hx]; have hΓ := Real.Gamma_pos_of_pos hα; positivity

/-- Nonnegativity of `gammaObsPDF α β x` for $\alpha > 0$, $\beta > 0$. -/
theorem gammaObsPDF_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ gammaObsPDF α β x := by
  by_cases hx : 0 < x
  · exact (gammaObsPDF_pos hα hβ hx).le
  · rw [gammaObsPDF_of_nonpos (not_lt.mp hx)]

/-- For $\beta > 0$ and $x \neq 0$, `gammaObsPDF α β x` equals
`ProbabilityTheory.gammaPDFReal α β⁻¹ x` (which uses rate $r = \beta^{-1}$). -/
theorem gammaObsPDF_eq_gammaPDFReal {α β x : ℝ} (hβ : 0 < β) (hx : x ≠ 0) :
    gammaObsPDF α β x = ProbabilityTheory.gammaPDFReal α β⁻¹ x := by
  rcases hx.lt_or_gt with hxneg | hxpos
  · simp [gammaObsPDF_of_nonpos hxneg.le, ProbabilityTheory.gammaPDFReal, hxneg]
  · rw [gammaObsPDF_of_pos hxpos, TauCeti.Probability.gammaPDFReal_of_nonneg hxpos.le,
      Real.inv_rpow hβ.le, mul_inv, div_eq_mul_inv, show -x * β⁻¹ = -(β⁻¹ * x) by ring]
    ring

/-- Almost-everywhere equality of `gammaObsPDF α β` and `ProbabilityTheory.gammaPDFReal α β⁻¹`. -/
theorem gammaObsPDF_ae_eq_gammaPDFReal {α β : ℝ} (hβ : 0 < β) :
    gammaObsPDF α β =ᵐ[volume] ProbabilityTheory.gammaPDFReal α β⁻¹ := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  exact gammaObsPDF_eq_gammaPDFReal hβ hx

/-- For $\beta > 0$, `volume.withDensity (ofReal ∘ gammaObsPDF α β) = gammaMeasure α β⁻¹`. -/
theorem withDensity_gammaObsPDF_eq_gammaMeasure {α β : ℝ} (hβ : 0 < β) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (gammaObsPDF α β x)) =
      ProbabilityTheory.gammaMeasure α β⁻¹ := by
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  exact withDensity_congr_ae
    (by filter_upwards [gammaObsPDF_ae_eq_gammaPDFReal hβ] with x hx; rw [hx])

/-- Joint p.d.f. of $n$ i.i.d. $\mathrm{Gamma}(\alpha, \beta)$ observations $\mathbf{x}$. -/
def gammaJointPDF (n : ℕ) (α β : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, gammaObsPDF α β (x k)

/-- Strict positivity of `gammaJointPDF` when $\alpha > 0$, $\beta > 0$, and all $x_k > 0$. -/
theorem gammaJointPDF_pos {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) : 0 < gammaJointPDF n α β x :=
  Finset.prod_pos fun k _ ↦ gammaObsPDF_pos hα hβ (hx k)

/-- Nonnegativity of `gammaJointPDF` for $\alpha > 0$ and $\beta > 0$. -/
theorem gammaJointPDF_nonneg (n : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : Fin n → ℝ) :
    0 ≤ gammaJointPDF n α β x :=
  Finset.prod_nonneg fun k _ ↦ gammaObsPDF_nonneg hα hβ (x k)

/-- Canonical $n$-fold i.i.d. $\mathrm{Gamma}(\alpha, \beta)$ sample measure on $\mathbb{R}^n$. -/
def gammaSampleMeasure (n : ℕ) (α β : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β⁻¹)

/-- For $\alpha > 0$ and $\beta > 0$, `gammaSampleMeasure n α β` is a probability measure. -/
theorem isProbabilityMeasure_gammaSampleMeasure (n : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (gammaSampleMeasure n α β) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα (inv_pos.mpr hβ)
  rw [gammaSampleMeasure]; infer_instance

private theorem integrableOn_Ioi_mul_gammaObsPDF_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : ℝ → ℝ) :
    IntegrableOn (fun x : ℝ ↦ f x * gammaObsPDF α β x) (Ioi 0) ↔
      Integrable f (ProbabilityTheory.gammaMeasure α β⁻¹) := by
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hα (inv_pos.mpr hβ) f]
  refine integrableOn_congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul, mul_comm _ (f x), ← TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
    ← gammaObsPDF_eq_gammaPDFReal hβ hx.ne']

private theorem setIntegral_Ioi_mul_gammaObsPDF_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (f : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), f x * gammaObsPDF α β x) =
      ∫ x, f x ∂ProbabilityTheory.gammaMeasure α β⁻¹ := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα (inv_pos.mpr hβ) f]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [smul_eq_mul, mul_comm _ (f x), ← TauCeti.Probability.gammaPDFReal_of_nonneg hx.le,
    ← gammaObsPDF_eq_gammaPDFReal hβ hx.ne']

/-- `gammaObsPDF α β` is integrable on $(0, \infty)$ for $\alpha > 0$ and $\beta > 0$. -/
theorem integrableOn_gammaObsPDF {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (gammaObsPDF α β) (Ioi 0) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα (inv_pos.mpr hβ)
  exact ((integrableOn_Ioi_mul_gammaObsPDF_iff hα hβ (fun _ ↦ 1)).mpr
    (integrable_const 1)).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi

/-- **Normalization of the Gamma density**: $\int_0^\infty p(x; \alpha, \beta)\,dx = 1$. -/
theorem integral_gammaObsPDF {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), gammaObsPDF α β x = 1 := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα (inv_pos.mpr hβ)
  rw [show ∫ x in Ioi (0 : ℝ), gammaObsPDF α β x =
      ∫ x in Ioi (0 : ℝ), (1 : ℝ) * gammaObsPDF α β x from
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ (one_mul _).symm,
    setIntegral_Ioi_mul_gammaObsPDF_eq hα hβ (fun _ ↦ 1)]
  simp

/-- Integrability of $x \mapsto x \, p(x; \alpha, \beta)$ on $(0, \infty)$. -/
theorem integrableOn_mul_gammaObsPDF {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ x * gammaObsPDF α β x) (Ioi 0) :=
  (integrableOn_Ioi_mul_gammaObsPDF_iff hα hβ (fun x ↦ x)).mpr
    ((TauCeti.Probability.integrable_pow_gammaMeasure hα (inv_pos.mpr hβ) 1).congr
      (Eventually.of_forall fun _ ↦ pow_one _))

/-- **Mean of the Gamma distribution** (Section IV-C, line 381): $\mathbb{E}[X] = \alpha\beta$. -/
theorem integral_mul_gammaObsPDF {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), x * gammaObsPDF α β x = α * β := by
  rw [setIntegral_Ioi_mul_gammaObsPDF_eq hα hβ (fun x ↦ x),
    TauCeti.Probability.integral_id_gammaMeasure hα (inv_pos.mpr hβ), div_inv_eq_mul]

/-- Integrability of $x \mapsto x^2 \, p(x; \alpha, \beta)$ on $(0, \infty)$. -/
theorem integrableOn_sq_mul_gammaObsPDF {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2 * gammaObsPDF α β x) (Ioi 0) :=
  (integrableOn_Ioi_mul_gammaObsPDF_iff hα hβ (fun x ↦ x ^ 2)).mpr
    (TauCeti.Probability.integrable_pow_gammaMeasure hα (inv_pos.mpr hβ) 2)

/-- **Second moment of the Gamma distribution**: $\mathbb{E}[X^2] = \alpha(\alpha+1)\beta^2$. -/
theorem integral_sq_mul_gammaObsPDF {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * gammaObsPDF α β x = α * (α + 1) * β ^ 2 := by
  rw [setIntegral_Ioi_mul_gammaObsPDF_eq hα hβ (fun x ↦ x ^ 2),
    TauCeti.Probability.integral_sq_gammaMeasure hα (inv_pos.mpr hβ), inv_pow, div_inv_eq_mul]

/-- Integrability of $x \mapsto (x - \alpha\beta)^2 \, p(x; \alpha, \beta)$ on $(0, \infty)$. -/
theorem integrableOn_var_gammaObsPDF {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ (x - α * β) ^ 2 * gammaObsPDF α β x) (Ioi 0) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα (inv_pos.mpr hβ)
  have hmem : MemLp (fun x : ℝ ↦ x - α * β) 2 (ProbabilityTheory.gammaMeasure α β⁻¹) :=
    (TauCeti.Probability.memLp_id_gammaMeasure hα (inv_pos.mpr hβ)).sub (memLp_const _)
  exact (integrableOn_Ioi_mul_gammaObsPDF_iff hα hβ (fun x ↦ (x - α * β) ^ 2)).mpr
    (by simpa using hmem.integrable_sq)

/-- **Variance of the Gamma distribution** (Section IV-C, line 381):
$\mathrm{Var}(X) = \alpha \beta^2$. -/
theorem integral_var_gammaObsPDF {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), (x - α * β) ^ 2 * gammaObsPDF α β x = α * β ^ 2 := by
  have hr := inv_pos.mpr hβ
  have hmean : (∫ x, x ∂ProbabilityTheory.gammaMeasure α β⁻¹) = α * β := by
    rw [TauCeti.Probability.integral_id_gammaMeasure hα hr, div_inv_eq_mul]
  have hvar : ProbabilityTheory.variance (fun a : ℝ ↦ a) (ProbabilityTheory.gammaMeasure α β⁻¹) =
      α / β⁻¹ ^ 2 := TauCeti.Probability.variance_id_gammaMeasure hα hr
  rw [setIntegral_Ioi_mul_gammaObsPDF_eq hα hβ (fun x ↦ (x - α * β) ^ 2), ← hmean,
    ← ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable, hvar, inv_pow,
    div_inv_eq_mul]

/-- **Non-symmetry of the Gamma density around its mean** $m = \alpha\beta$ (Section IV-C, lines
375 and 406): there exists $u > 0$ with $p(\alpha\beta + u; \alpha, \beta) \ne
p(\alpha\beta - u; \alpha, \beta)$. -/
theorem gammaObsPDF_not_symmetric_about_mean {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ u > 0, gammaObsPDF α β (α * β + u) ≠ gammaObsPDF α β (α * β - u) := by
  refine ⟨α * β + 1, by positivity, ?_⟩
  have hpos := gammaObsPDF_pos hα hβ (by positivity : 0 < α * β + (α * β + 1))
  have hzero := gammaObsPDF_of_nonpos (α := α) (β := β) (by linarith : α * β - (α * β + 1) ≤ 0)
  linarith

/-! ### 2. Reparameterization Bijection and Multivariate Fréchet Derivative -/

/-- Forward parameter mapping $(\alpha, \beta) \mapsto (\alpha\beta, \alpha\beta^2)$. -/
def gammaToMeanVar (α β : ℝ) : ℝ × ℝ := (α * β, α * β ^ 2)

/-- First component $m = \alpha\beta$ of `gammaToMeanVar`. -/
@[simp, grind =]
theorem gammaToMeanVar_fst (α β : ℝ) : (gammaToMeanVar α β).1 = α * β := (rfl)

/-- Second component $\sigma^2 = \alpha\beta^2$ of `gammaToMeanVar`. -/
@[simp, grind =]
theorem gammaToMeanVar_snd (α β : ℝ) : (gammaToMeanVar α β).2 = α * β ^ 2 := (rfl)

/-- Inverse parameter mapping $(m, \sigma^2) \mapsto (m^2 / \sigma^2, \sigma^2 / m)$. -/
def meanVarToGamma (m σSq : ℝ) : ℝ × ℝ := (m ^ 2 / σSq, σSq / m)

/-- First component $\alpha = m^2 / \sigma^2$ of `meanVarToGamma`. -/
@[simp, grind =]
theorem meanVarToGamma_fst (m σSq : ℝ) : (meanVarToGamma m σSq).1 = m ^ 2 / σSq := (rfl)

/-- Second component $\beta = \sigma^2 / m$ of `meanVarToGamma`. -/
@[simp, grind =]
theorem meanVarToGamma_snd (m σSq : ℝ) : (meanVarToGamma m σSq).2 = σSq / m := (rfl)

/-- `gammaToMeanVar` maps $(0, \infty)^2$ into $(0, \infty)^2$. -/
theorem pos_of_gammaToMeanVar {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < (gammaToMeanVar α β).1 ∧ 0 < (gammaToMeanVar α β).2 :=
  ⟨by simp only [gammaToMeanVar_fst]; positivity, by simp only [gammaToMeanVar_snd]; positivity⟩

/-- `meanVarToGamma` maps $(0, \infty)^2$ into $(0, \infty)^2$. -/
theorem pos_of_meanVarToGamma {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq) :
    0 < (meanVarToGamma m σSq).1 ∧ 0 < (meanVarToGamma m σSq).2 :=
  ⟨by simp only [meanVarToGamma_fst]; positivity, by simp only [meanVarToGamma_snd]; positivity⟩

/-- Left-inverse identity for $(\alpha, \beta) \leftrightarrow (m, \sigma^2)$ on $(0, \infty)^2$. -/
@[grind =]
theorem meanVarToGamma_gammaToMeanVar {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    meanVarToGamma (gammaToMeanVar α β).1 (gammaToMeanVar α β).2 = (α, β) := by
  ext <;> simp only [gammaToMeanVar_fst, gammaToMeanVar_snd, meanVarToGamma_fst,
    meanVarToGamma_snd] <;> field_simp [hα.ne', hβ.ne']

/-- Right-inverse identity for $(\alpha, \beta) \leftrightarrow (m, \sigma^2)$ on
$(0, \infty)^2$. -/
@[grind =]
theorem gammaToMeanVar_meanVarToGamma {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq) :
    gammaToMeanVar (meanVarToGamma m σSq).1 (meanVarToGamma m σSq).2 = (m, σSq) := by
  ext <;> simp only [gammaToMeanVar_fst, gammaToMeanVar_snd, meanVarToGamma_fst,
    meanVarToGamma_snd] <;> field_simp [hm.ne', hσ.ne']

/-- The $2 \times 2$ Jacobian matrix $\mathbf{J}(m, \sigma^2) = \frac{\partial(\alpha, \beta)}
{\partial(m, \sigma^2)}$ of `meanVarToGamma`, defined from coordinate partial derivatives. -/
def gammaReparamJacobian (m σSq : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![deriv (fun m' ↦ (meanVarToGamma m' σSq).1) m,
      deriv (fun s ↦ (meanVarToGamma m s).1) σSq],
    ![deriv (fun m' ↦ (meanVarToGamma m' σSq).2) m,
      deriv (fun s ↦ (meanVarToGamma m s).2) σSq]]

/-- `(0, 0)` entry $\partial \alpha / \partial m = 2m / \sigma^2$ of `gammaReparamJacobian`. -/
@[simp, grind =]
theorem gammaReparamJacobian_zero_zero (m σSq : ℝ) :
    gammaReparamJacobian m σSq 0 0 = 2 * m / σSq := by
  simp [gammaReparamJacobian, meanVarToGamma_fst]

/-- `(0, 1)` entry $\partial \alpha / \partial(\sigma^2) = -m^2 / \sigma^4$. -/
@[simp, grind =]
theorem gammaReparamJacobian_zero_one (m σSq : ℝ) :
    gammaReparamJacobian m σSq 0 1 = -m ^ 2 / σSq ^ 2 := by
  simp [gammaReparamJacobian, meanVarToGamma_fst]

/-- `(1, 0)` entry $\partial \beta / \partial m = -\sigma^2 / m^2$. -/
@[simp, grind =]
theorem gammaReparamJacobian_one_zero (m σSq : ℝ) :
    gammaReparamJacobian m σSq 1 0 = -σSq / m ^ 2 := by
  simp [gammaReparamJacobian, meanVarToGamma_snd]

/-- `(1, 1)` entry $\partial \beta / \partial(\sigma^2) = 1 / m$. -/
@[simp, grind =]
theorem gammaReparamJacobian_one_one (m σSq : ℝ) :
    gammaReparamJacobian m σSq 1 1 = 1 / m := by
  simp [gammaReparamJacobian, meanVarToGamma_snd]

/-- Closed-form matrix presentation of `gammaReparamJacobian`. -/
theorem gammaReparamJacobian_eq (m σSq : ℝ) : gammaReparamJacobian m σSq =
    Matrix.of ![![2 * m / σSq, -m ^ 2 / σSq ^ 2], ![-σSq / m ^ 2, 1 / m]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Continuous linear map on $\mathbb{R} \times \mathbb{R}$ represented by
`gammaReparamJacobian`. -/
def gammaReparamFDeriv (m σSq : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (gammaReparamJacobian m σSq 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    gammaReparamJacobian m σSq 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (gammaReparamJacobian m σSq 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      gammaReparamJacobian m σSq 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Action of `gammaReparamFDeriv m σSq` on tangent vectors in $\mathbb{R} \times \mathbb{R}$. -/
@[simp, grind =]
theorem gammaReparamFDeriv_apply (m σSq : ℝ) (v : ℝ × ℝ) :
    gammaReparamFDeriv m σSq v =
      (gammaReparamJacobian m σSq 0 0 * v.1 + gammaReparamJacobian m σSq 0 1 * v.2,
        gammaReparamJacobian m σSq 1 0 * v.1 + gammaReparamJacobian m σSq 1 1 * v.2) := by
  simp [gammaReparamFDeriv]

/-- In the standard basis of $\mathbb{R} \times \mathbb{R}$, the matrix of `gammaReparamFDeriv`
equals `gammaReparamJacobian`. -/
theorem gammaReparamFDeriv_toMatrix (m σSq : ℝ) :
    LinearMap.toMatrix'
        ((LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap ∘ₗ
          (gammaReparamFDeriv m σSq : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) ∘ₗ
          (LinearEquiv.finTwoArrow ℝ ℝ).toLinearMap) =
      gammaReparamJacobian m σSq := by
  ext i j; rw [LinearMap.toMatrix'_apply]; fin_cases i <;> fin_cases j <;> simp

/-- **Joint multivariate Fréchet differentiability of `meanVarToGamma`**: for $m \ne 0$ and
$\sigma^2 \ne 0$, `meanVarToGamma` is Fréchet differentiable at `(m, σSq)` with derivative
`gammaReparamFDeriv m σSq`. -/
theorem meanVarToGamma_hasFDerivAt {m σSq : ℝ} (hm : m ≠ 0) (hσ : σSq ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ meanVarToGamma p.1 p.2)
      (gammaReparamFDeriv m σSq) (m, σSq) := by
  have hp1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (m, σSq) :=
    hasFDerivAt_fst
  have hp2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (m, σSq) :=
    hasFDerivAt_snd
  have hp1sq : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      ((2 * m) • ContinuousLinearMap.fst ℝ ℝ ℝ) (m, σSq) :=
    (hp1.pow 2).congr_fderiv (g' := (2 * m) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 / p.2)
      (gammaReparamJacobian m σSq 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        gammaReparamJacobian m σSq 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (m, σSq) := by
    have hmul := (hp1sq.fun_mul ((hasFDerivAt_inv hσ).comp (m, σSq) hp2)).congr_fderiv
      (g' := gammaReparamJacobian m σSq 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        gammaReparamJacobian m σSq 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; field_simp [hσ]; ring)
    simpa only [div_eq_mul_inv, Function.comp_apply] using hmul
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 / p.1)
      (gammaReparamJacobian m σSq 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        gammaReparamJacobian m σSq 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (m, σSq) := by
    have hmul := (hp2.fun_mul ((hasFDerivAt_inv hm).comp (m, σSq) hp1)).congr_fderiv
      (g' := gammaReparamJacobian m σSq 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        gammaReparamJacobian m σSq 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; field_simp [hm])
    simpa only [div_eq_mul_inv, Function.comp_apply] using hmul
  exact hfst.prodMk hsnd

/-! ### 3. Score Vectors, Chain Rule, and Integral Fisher Information Matrices -/

/-- Shape score $s_x(\alpha) = \sum_{k=1}^n (\ln x_k - \psi(\alpha) - \ln \beta)$
(Section IV-C, line 385). -/
def gammaScoreAlpha (n : ℕ) (α β : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, (Real.log (x k) - Real.digamma α - Real.log β)

/-- Scale score $s_x(\beta) = \sum_{k=1}^n (x_k / \beta^2 - \alpha / \beta)$
(Section IV-C, line 387). -/
def gammaScoreBeta (n : ℕ) (α β : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, (x k / β ^ 2 - α / β)

/-- Two-dimensional $(\alpha, \beta)$ score vector $(s_x(\alpha), s_x(\beta))^T$. -/
def gammaAlphaBetaScoreVec (n : ℕ) (α β : ℝ) (x : Fin n → ℝ) : Fin 2 → ℝ :=
  ![gammaScoreAlpha n α β x, gammaScoreBeta n α β x]

/-- First component of `gammaAlphaBetaScoreVec`. -/
@[simp, grind =]
theorem gammaAlphaBetaScoreVec_zero (n : ℕ) (α β : ℝ) (x : Fin n → ℝ) :
    gammaAlphaBetaScoreVec n α β x 0 = gammaScoreAlpha n α β x := (rfl)

/-- Second component of `gammaAlphaBetaScoreVec`. -/
@[simp, grind =]
theorem gammaAlphaBetaScoreVec_one (n : ℕ) (α β : ℝ) (x : Fin n → ℝ) :
    gammaAlphaBetaScoreVec n α β x 1 = gammaScoreBeta n α β x := (rfl)

private theorem log_gammaObsPDF_eq {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    Real.log (gammaObsPDF α β x) =
      (α - 1) * Real.log x - Real.log (Real.Gamma α) - α * Real.log β - x / β := by
  have hΓ := Real.Gamma_pos_of_pos hα
  have hβa := Real.rpow_pos_of_pos hβ α
  have hxa := Real.rpow_pos_of_pos hx (α - 1)
  rw [gammaObsPDF_of_pos hx,
    Real.log_mul (mul_pos (inv_pos.mpr (mul_pos hΓ hβa)) hxa).ne' (Real.exp_pos _).ne',
    Real.log_mul (inv_pos.mpr (mul_pos hΓ hβa)).ne' hxa.ne',
    Real.log_inv, Real.log_mul hΓ.ne' hβa.ne', Real.log_rpow hβ, Real.log_rpow hx, Real.log_exp]
  ring

/-- Single-observation shape score derivative in $\alpha$ (Section IV-C, line 385). -/
theorem hasDerivAt_log_gammaObsPDF_alpha {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (fun a : ℝ ↦ Real.log (gammaObsPDF a β x))
      (Real.log x - Real.digamma α - Real.log β) α := by
  have hpoles : ∀ m : ℕ, α ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd := (((((hasDerivAt_id α).sub_const 1).mul_const (Real.log x)).sub
    (Real.hasDerivAt_log_Gamma hpoles)).sub ((hasDerivAt_id α).mul_const (Real.log β))).sub
    (hasDerivAt_const α (x / β))
  refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hα] with a ha
  exact log_gammaObsPDF_eq ha hβ hx

/-- Single-observation scale score derivative in $\beta$ (Section IV-C, line 387). -/
theorem hasDerivAt_log_gammaObsPDF_beta {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    HasDerivAt (fun b : ℝ ↦ Real.log (gammaObsPDF α b x)) (x / β ^ 2 - α / β) β := by
  have hd3 : HasDerivAt (fun b : ℝ ↦ x / b) (x * (-(β ^ 2)⁻¹)) β := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hβ.ne').const_mul x
  have hd := (((hasDerivAt_const β ((α - 1) * Real.log x - Real.log (Real.Gamma α))).sub
      ((Real.hasDerivAt_log hβ.ne').const_mul α)).sub hd3).congr_deriv
    (g' := x / β ^ 2 - α / β) (by field_simp [hβ.ne']; ring)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hβ] with b hb
  exact log_gammaObsPDF_eq hα hb hx

/-- Joint Fréchet derivative of $(\alpha, \beta) \mapsto \ln p_x(\mathbf{x}; \alpha, \beta)$ on
$(0, \infty)^2$. -/
theorem hasFDerivAt_log_gammaJointPDF_alphaBeta {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log (gammaJointPDF n q.1 q.2 x))
      (gammaScoreAlpha n α β x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        gammaScoreBeta n α β x • ContinuousLinearMap.snd ℝ ℝ ℝ) (α, β) := by
  have hpoles : ∀ m : ℕ, α ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hq1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (α, β) :=
    hasFDerivAt_fst
  have hq2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (α, β) :=
    hasFDerivAt_snd
  have hcoord : ∀ k : Fin n, HasFDerivAt
      (fun q : ℝ × ℝ ↦ (q.1 - 1) * Real.log (x k) - Real.log (Real.Gamma q.1) -
        q.1 * Real.log q.2 - x k / q.2)
      ((Real.log (x k) - Real.digamma α - Real.log β) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (x k / β ^ 2 - α / β) • ContinuousLinearMap.snd ℝ ℝ ℝ) (α, β) := fun k ↦ by
    have hd1 := (hq1.sub_const 1).fun_mul (hasFDerivAt_const (Real.log (x k)) (α, β))
    have hd2 := (Real.hasDerivAt_log_Gamma hpoles).hasFDerivAt.comp (α, β) hq1
    have hd3 := hq1.fun_mul ((Real.hasDerivAt_log hβ.ne').hasFDerivAt.comp (α, β) hq2)
    have hd4 : HasFDerivAt (fun q : ℝ × ℝ ↦ x k / q.2)
        ((-x k / β ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) (α, β) := by
      have hm := ((hasFDerivAt_const (x k) (α, β)).fun_mul
        ((hasFDerivAt_inv hβ.ne').comp (α, β) hq2)).congr_fderiv
        (g' := (-x k / β ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
      simpa only [div_eq_mul_inv, Function.comp_apply] using hm
    refine (((hd1.sub hd2).sub hd3).sub hd4).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]; field_simp [hβ.ne']; ring
  have hsum : HasFDerivAt
      (fun q : ℝ × ℝ ↦ ∑ k : Fin n, ((q.1 - 1) * Real.log (x k) - Real.log (Real.Gamma q.1) -
        q.1 * Real.log q.2 - x k / q.2))
      (gammaScoreAlpha n α β x • ContinuousLinearMap.fst ℝ ℝ ℝ +
        gammaScoreBeta n α β x • ContinuousLinearMap.snd ℝ ℝ ℝ) (α, β) :=
    (HasFDerivAt.fun_sum fun k _ ↦ hcoord k).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by
        simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          gammaScoreAlpha, gammaScoreBeta, Finset.sum_add_distrib, Finset.sum_mul])
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hα, hβ⟩] with q hq
  rw [gammaJointPDF, Real.log_prod fun k _ ↦ (gammaObsPDF_pos hq.1 hq.2 (hx k)).ne']
  exact Finset.sum_congr rfl fun k _ ↦ log_gammaObsPDF_eq hq.1 hq.2 (hx k)

/-- Joint shape score `gammaScoreAlpha n α β x` as partial derivative in $\alpha$
(Section IV-C, line 385). -/
theorem hasDerivAt_log_gammaJointPDF_alpha {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) :
    HasDerivAt (fun a : ℝ ↦ Real.log (gammaJointPDF n a β x)) (gammaScoreAlpha n α β x) α := by
  have hd : HasDerivAt (fun a : ℝ ↦ (a, β)) (1, 0) α :=
    (hasDerivAt_id α).prodMk (hasDerivAt_const α β)
  exact ((hasFDerivAt_log_gammaJointPDF_alphaBeta hα hβ hx).comp_hasDerivAt α hd).congr_deriv
    (g' := gammaScoreAlpha n α β x) (by simp [smul_eq_mul])

/-- Joint scale score `gammaScoreBeta n α β x` as partial derivative in $\beta$
(Section IV-C, line 387). -/
theorem hasDerivAt_log_gammaJointPDF_beta {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) :
    HasDerivAt (fun b : ℝ ↦ Real.log (gammaJointPDF n α b x)) (gammaScoreBeta n α β x) β := by
  have hd : HasDerivAt (fun b : ℝ ↦ (α, b)) (0, 1) β :=
    (hasDerivAt_const β α).prodMk (hasDerivAt_id β)
  exact ((hasFDerivAt_log_gammaJointPDF_alphaBeta hα hβ hx).comp_hasDerivAt β hd).congr_deriv
    (g' := gammaScoreBeta n α β x) (by simp [smul_eq_mul])

/-- Fisher information matrix of $n$ i.i.d. $\mathrm{Gamma}(\alpha, \beta)$ observations in
$(\alpha, \beta)$ coordinates, defined as the score outer-product expectation under
`gammaSampleMeasure n α β` (Section IV-C, lines 389–391). -/
def gammaFIMAlphaBeta (n : ℕ) (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    ∫ x, gammaAlphaBetaScoreVec n α β x i * gammaAlphaBetaScoreVec n α β x j
      ∂(gammaSampleMeasure n α β)

/-- `gammaFIMAlphaBeta` is symmetric. -/
theorem gammaFIMAlphaBeta_isSymm (n : ℕ) (α β : ℝ) : (gammaFIMAlphaBeta n α β).IsSymm := by
  ext i j; simp only [gammaFIMAlphaBeta, Matrix.transpose_apply, Matrix.of_apply, mul_comm]

private theorem eval_mul_eval_eq_prod {n : ℕ} {k l : Fin n} (hkl : k ≠ l) (f g : ℝ → ℝ) :
    (fun x : Fin n → ℝ ↦ f (x k) * g (x l)) =
      fun x ↦ ∏ i : Fin n, (if i = k then f else if i = l then g else fun _ ↦ 1) (x i) := by
  ext x
  let h : Fin n → ℝ → ℝ := fun i ↦ if i = k then f else if i = l then g else fun _ ↦ 1
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ h i (x i)) (Finset.mem_univ k),
    ← Finset.mul_prod_erase (Finset.univ.erase k) (fun i ↦ h i (x i))
      (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩)]
  have hrest : (∏ i ∈ (Finset.univ.erase k).erase l, h i (x i)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      simp [h, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1]
  simp [h, hkl.symm, hrest]

private theorem integrable_eval_mul_eval_pi_gamma {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f g : ℝ → ℝ} (hf : Integrable f (ProbabilityTheory.gammaMeasure α β⁻¹))
    (hg : Integrable g (ProbabilityTheory.gammaMeasure α β⁻¹))
    (hfg : Integrable (fun t ↦ f t * g t) (ProbabilityTheory.gammaMeasure α β⁻¹))
    (k l : Fin n) :
    Integrable (fun x : Fin n → ℝ ↦ f (x k) * g (x l)) (gammaSampleMeasure n α β) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα (inv_pos.mpr hβ)
  rw [gammaSampleMeasure]
  rcases eq_or_ne k l with rfl | hkl
  · exact MeasureTheory.integrable_comp_eval
      (μ := fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β⁻¹)
      (i := k) (f := fun t : ℝ ↦ f t * g t) hfg
  · rw [eval_mul_eval_eq_prod hkl f g]
    refine MeasureTheory.Integrable.fintype_prod fun i ↦ ?_
    split_ifs
    · exact hf
    · exact hg
    · exact integrable_const 1

private theorem integrable_sum_mul_sum_pi_gammaMeasure (n : ℕ) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {f g : ℝ → ℝ} (hf : Integrable f (ProbabilityTheory.gammaMeasure α β⁻¹))
    (hg : Integrable g (ProbabilityTheory.gammaMeasure α β⁻¹))
    (hfg : Integrable (fun t ↦ f t * g t) (ProbabilityTheory.gammaMeasure α β⁻¹)) :
    Integrable (fun x : Fin n → ℝ ↦ (∑ k : Fin n, f (x k)) * (∑ l : Fin n, g (x l)))
      (gammaSampleMeasure n α β) :=
  (MeasureTheory.integrable_finsetSum _ fun k _ ↦ MeasureTheory.integrable_finsetSum _ fun l _ ↦
    integrable_eval_mul_eval_pi_gamma hα hβ hf hg hfg k l).congr
    (Eventually.of_forall fun _ ↦ (Finset.sum_mul_sum _ _ _ _).symm)

private theorem integral_sum_mul_sum_pi_gammaMeasure (n : ℕ) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {f g : ℝ → ℝ} (hf : Integrable f (ProbabilityTheory.gammaMeasure α β⁻¹))
    (hg : Integrable g (ProbabilityTheory.gammaMeasure α β⁻¹))
    (hfg : Integrable (fun t ↦ f t * g t) (ProbabilityTheory.gammaMeasure α β⁻¹))
    (hf0 : (∫ t, f t ∂ProbabilityTheory.gammaMeasure α β⁻¹) = 0) :
    (∫ x : Fin n → ℝ, (∑ k : Fin n, f (x k)) * (∑ l : Fin n, g (x l))
        ∂gammaSampleMeasure n α β) =
      (n : ℝ) * ∫ t, f t * g t ∂ProbabilityTheory.gammaMeasure α β⁻¹ := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα (inv_pos.mpr hβ)
  have hterm_int := integrable_eval_mul_eval_pi_gamma (n := n) hα hβ hf hg hfg
  have hterm_val : ∀ k l : Fin n,
      (∫ x : Fin n → ℝ, f (x k) * g (x l) ∂gammaSampleMeasure n α β) =
        if k = l then ∫ t, f t * g t ∂ProbabilityTheory.gammaMeasure α β⁻¹ else 0 := fun k l ↦ by
    rcases eq_or_ne k l with rfl | hkl
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), gammaSampleMeasure]
      exact MeasureTheory.integral_comp_eval
        (μ := fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure α β⁻¹)
        (i := k) (f := fun t : ℝ ↦ f t * g t) hfg.aestronglyMeasurable
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hkl h).elim), eval_mul_eval_eq_prod hkl f g,
        gammaSampleMeasure, MeasureTheory.integral_fintype_prod_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simpa using hf0)
  rw [show (fun x : Fin n → ℝ ↦ (∑ k, f (x k)) * (∑ l, g (x l))) =
      fun x ↦ ∑ k, ∑ l, f (x k) * g (x l) from funext fun _ ↦ Finset.sum_mul_sum _ _ _ _,
    MeasureTheory.integral_finsetSum _ fun k _ ↦ MeasureTheory.integrable_finsetSum _ fun l _ ↦
      hterm_int k l]
  simp_rw [MeasureTheory.integral_finsetSum _ fun l _ ↦ hterm_int _ l, hterm_val,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private theorem integrable_log_gammaMeasure' {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable Real.log (ProbabilityTheory.gammaMeasure a r) := by
  simpa using PaperLib.ProbabilityTheory.integrable_log_pow_gammaMeasure ha hr 1

private theorem integral_log_gammaMeasure' {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, Real.log x ∂ProbabilityTheory.gammaMeasure a r) = Real.digamma a - Real.log r := by
  have h := PaperLib.ProbabilityTheory.integral_pow_mul_log_gammaMeasure ha hr 0
  simpa [(Real.Gamma_pos_of_pos ha).ne'] using h

private theorem integrable_scoreAlphaOne {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun t : ℝ ↦ Real.log t - Real.digamma α - Real.log β)
      (ProbabilityTheory.gammaMeasure α β⁻¹) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα (inv_pos.mpr hβ)
  exact ((integrable_log_gammaMeasure' hα (inv_pos.mpr hβ)).sub
    (integrable_const _)).sub (integrable_const _)

private theorem integrable_scoreBetaOne {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun t : ℝ ↦ t / β ^ 2 - α / β) (ProbabilityTheory.gammaMeasure α β⁻¹) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα (inv_pos.mpr hβ)
  have hid := (TauCeti.Probability.integrable_pow_gammaMeasure hα (inv_pos.mpr hβ) 1).congr
    (Eventually.of_forall fun _ ↦ pow_one _)
  exact (hid.div_const (β ^ 2)).sub (integrable_const _)

private theorem integrable_sq_scoreAlphaOne {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun t : ℝ ↦ (Real.log t - Real.digamma α - Real.log β) *
        (Real.log t - Real.digamma α - Real.log β))
      (ProbabilityTheory.gammaMeasure α β⁻¹) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα (inv_pos.mpr hβ)
  have hmem : MemLp (fun t : ℝ ↦ Real.log t - (Real.digamma α + Real.log β)) 2
      (ProbabilityTheory.gammaMeasure α β⁻¹) :=
    (PaperLib.ProbabilityTheory.memLp_log_nat_gammaMeasure hα (inv_pos.mpr hβ) 2).sub
      (memLp_const _)
  exact hmem.integrable_sq.congr (Eventually.of_forall fun _ ↦ by dsimp [Pi.pow_apply]; ring)

private theorem integrable_sq_scoreBetaOne {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun t : ℝ ↦ (t / β ^ 2 - α / β) * (t / β ^ 2 - α / β))
      (ProbabilityTheory.gammaMeasure α β⁻¹) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα (inv_pos.mpr hβ)
  have hmem : MemLp (fun t : ℝ ↦ (β ^ 2)⁻¹ * t - α / β) 2
      (ProbabilityTheory.gammaMeasure α β⁻¹) :=
    ((TauCeti.Probability.memLp_id_gammaMeasure hα (inv_pos.mpr hβ)).const_mul _).sub
      (memLp_const _)
  exact hmem.integrable_sq.congr (Eventually.of_forall fun _ ↦ by
    dsimp [Pi.pow_apply]; rw [← div_eq_inv_mul]; ring)

private theorem integrable_scoreAlphaOne_mul_scoreBetaOne {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun t : ℝ ↦ (Real.log t - Real.digamma α - Real.log β) * (t / β ^ 2 - α / β))
      (ProbabilityTheory.gammaMeasure α β⁻¹) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα (inv_pos.mpr hβ)
  have hr := inv_pos.mpr hβ
  have h1 :=
    (PaperLib.ProbabilityTheory.integrable_id_mul_log_gammaMeasure hα hr).const_mul (β ^ 2)⁻¹
  have hid := (TauCeti.Probability.integrable_pow_gammaMeasure hα hr 1).congr
    (Eventually.of_forall fun _ ↦ pow_one _)
  have h2 := hid.const_mul ((Real.digamma α + Real.log β) / β ^ 2)
  have h3 := (integrable_log_gammaMeasure' hα hr).const_mul (α / β)
  have h4 := integrable_const (α / β * (Real.digamma α + Real.log β))
    (μ := ProbabilityTheory.gammaMeasure α β⁻¹)
  exact (((h1.sub h2).sub h3).add h4).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)

/-- **Closed-form Fisher information matrix in $(\alpha, \beta)$ coordinates** (Section IV-C,
lines 389–391). -/
theorem gammaFIMAlphaBeta_eq (n : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    gammaFIMAlphaBeta n α β =
      Matrix.of fun i j ↦ (n : ℝ) *
        ![![Real.polygamma 1 α, 1 / β], ![1 / β, α / β ^ 2]] i j := by
  have hr := inv_pos.mpr hβ
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hr
  have hα₁ := integrable_scoreAlphaOne hα hβ
  have hβ₁ := integrable_scoreBetaOne hα hβ
  have hα0 : (∫ t, (Real.log t - Real.digamma α - Real.log β)
      ∂ProbabilityTheory.gammaMeasure α β⁻¹) = 0 := by
    rw [show (fun t : ℝ ↦ Real.log t - Real.digamma α - Real.log β) =
        fun t ↦ Real.log t - (Real.digamma α + Real.log β) from funext fun _ ↦ by ring,
      integral_sub (integrable_log_gammaMeasure' hα hr) (integrable_const _),
      integral_log_gammaMeasure' hα hr, Real.log_inv,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hβ0 : (∫ t, (t / β ^ 2 - α / β) ∂ProbabilityTheory.gammaMeasure α β⁻¹) = 0 := by
    have hid := (TauCeti.Probability.integrable_pow_gammaMeasure hα hr 1).congr
      (Eventually.of_forall fun _ ↦ pow_one _)
    rw [integral_sub (hid.div_const _) (integrable_const _), integral_div,
      TauCeti.Probability.integral_id_gammaMeasure hα hr, integral_const,
      probReal_univ, smul_eq_mul, one_mul, div_inv_eq_mul]
    field_simp [hβ.ne']; ring
  have h00 : (∫ t, (Real.log t - Real.digamma α - Real.log β) *
        (Real.log t - Real.digamma α - Real.log β) ∂ProbabilityTheory.gammaMeasure α β⁻¹) =
      Real.polygamma 1 α := by
    have hmean : (∫ y, Real.log y ∂ProbabilityTheory.gammaMeasure α β⁻¹) =
        Real.digamma α + Real.log β := by
      rw [integral_log_gammaMeasure' hα hr, Real.log_inv]; ring
    rw [show (fun t : ℝ ↦ (Real.log t - Real.digamma α - Real.log β) *
          (Real.log t - Real.digamma α - Real.log β)) =
        fun t ↦ (Real.log t - ∫ y, Real.log y ∂ProbabilityTheory.gammaMeasure α β⁻¹) ^ 2 from
        funext fun _ ↦ by rw [hmean]; ring,
      ← ProbabilityTheory.variance_eq_integral Real.measurable_log.aemeasurable,
      PaperLib.ProbabilityTheory.variance_log_gammaMeasure_eq_polygamma hα hr]
  have h01 : (∫ t, (Real.log t - Real.digamma α - Real.log β) * (t / β ^ 2 - α / β)
        ∂ProbabilityTheory.gammaMeasure α β⁻¹) = 1 / β := by
    rw [show (fun t : ℝ ↦ (Real.log t - Real.digamma α - Real.log β) * (t / β ^ 2 - α / β)) =
        fun t ↦ (β⁻¹) ^ 2 *
          ((t - α / β⁻¹) * (Real.log t - (Real.digamma α - Real.log β⁻¹))) from
        funext fun _ ↦ by rw [Real.log_inv]; field_simp [hβ.ne']; ring,
      integral_const_mul,
      PaperLib.ProbabilityTheory.integral_id_sub_mul_log_sub_gammaMeasure hα hr]
    field_simp [hβ.ne']
  have h11 : (∫ t, (t / β ^ 2 - α / β) * (t / β ^ 2 - α / β)
        ∂ProbabilityTheory.gammaMeasure α β⁻¹) = α / β ^ 2 := by
    have hmean : (∫ y, y ∂ProbabilityTheory.gammaMeasure α β⁻¹) = α * β := by
      rw [TauCeti.Probability.integral_id_gammaMeasure hα hr, div_inv_eq_mul]
    have hvar : ProbabilityTheory.variance (fun a : ℝ ↦ a) (ProbabilityTheory.gammaMeasure α β⁻¹) =
        α / β⁻¹ ^ 2 := TauCeti.Probability.variance_id_gammaMeasure hα hr
    rw [show (fun t : ℝ ↦ (t / β ^ 2 - α / β) * (t / β ^ 2 - α / β)) =
        fun t ↦ (1 / β ^ 4) * (t - ∫ y, y ∂ProbabilityTheory.gammaMeasure α β⁻¹) ^ 2 from
        funext fun _ ↦ by rw [hmean]; field_simp [hβ.ne'],
      integral_const_mul, ← ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
      hvar, inv_pow, div_inv_eq_mul]
    field_simp [hβ.ne']
  ext i j; fin_cases i <;> fin_cases j <;>
    dsimp [gammaFIMAlphaBeta, gammaAlphaBetaScoreVec, gammaScoreAlpha, gammaScoreBeta]
  · rw [integral_sum_mul_sum_pi_gammaMeasure n hα hβ hα₁ hα₁
      (integrable_sq_scoreAlphaOne hα hβ) hα0, h00]
  · rw [integral_sum_mul_sum_pi_gammaMeasure n hα hβ hα₁ hβ₁
      (integrable_scoreAlphaOne_mul_scoreBetaOne hα hβ) hα0, h01]
  · rw [integral_sum_mul_sum_pi_gammaMeasure n hα hβ hβ₁ hα₁
      ((integrable_scoreAlphaOne_mul_scoreBetaOne hα hβ).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)) hβ0,
      show (∫ t, (t / β ^ 2 - α / β) * (Real.log t - Real.digamma α - Real.log β)
        ∂ProbabilityTheory.gammaMeasure α β⁻¹) = 1 / β by simpa only [mul_comm] using h01]
  · rw [integral_sum_mul_sum_pi_gammaMeasure n hα hβ hβ₁ hβ₁ (integrable_sq_scoreBetaOne hα hβ) hβ0,
      h11]

/-- `(0, 0)` entry of `gammaFIMAlphaBeta`: $\mathbb{E}[s_x^2(\alpha)] = n \psi'(\alpha)$. -/
theorem gammaFIMAlphaBeta_zero_zero (n : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    gammaFIMAlphaBeta n α β 0 0 = (n : ℝ) * Real.polygamma 1 α := by
  rw [gammaFIMAlphaBeta_eq n hα hβ]; rfl

/-- `(0, 1)` entry of `gammaFIMAlphaBeta`: $\mathbb{E}[s_x(\alpha)s_x(\beta)] = n / \beta$. -/
theorem gammaFIMAlphaBeta_zero_one (n : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    gammaFIMAlphaBeta n α β 0 1 = (n : ℝ) * (1 / β) := by
  rw [gammaFIMAlphaBeta_eq n hα hβ]; rfl

/-- `(1, 0)` entry of `gammaFIMAlphaBeta`: $\mathbb{E}[s_x(\beta)s_x(\alpha)] = n / \beta$. -/
theorem gammaFIMAlphaBeta_one_zero (n : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    gammaFIMAlphaBeta n α β 1 0 = (n : ℝ) * (1 / β) := by
  rw [gammaFIMAlphaBeta_eq n hα hβ]; rfl

/-- `(1, 1)` entry of `gammaFIMAlphaBeta`: $\mathbb{E}[s_x^2(\beta)] = n \alpha / \beta^2$. -/
theorem gammaFIMAlphaBeta_one_one (n : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    gammaFIMAlphaBeta n α β 1 1 = (n : ℝ) * (α / β ^ 2) := by
  rw [gammaFIMAlphaBeta_eq n hα hβ]; rfl

/-- Score vector in $(m, \sigma^2)$ coordinates via Jacobian pullback. -/
def gammaMeanVarScoreVec (n : ℕ) (m σSq : ℝ) (x : Fin n → ℝ) : Fin 2 → ℝ :=
  (gammaReparamJacobian m σSq)ᵀ *ᵥ gammaAlphaBetaScoreVec n (m ^ 2 / σSq) (σSq / m) x

/-- Componentwise expansion of `gammaMeanVarScoreVec`. -/
theorem gammaMeanVarScoreVec_apply (n : ℕ) (m σSq : ℝ) (x : Fin n → ℝ) (i : Fin 2) :
    gammaMeanVarScoreVec n m σSq x i =
      ∑ a : Fin 2, gammaReparamJacobian m σSq a i *
        gammaAlphaBetaScoreVec n (m ^ 2 / σSq) (σSq / m) x a := by
  simp [gammaMeanVarScoreVec, Matrix.mulVec, dotProduct]

/-- **Multivariate chain rule for the $(m, \sigma^2)$ log-likelihood**. -/
theorem hasFDerivAt_log_gammaJointPDF_meanVar {n : ℕ} {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq)
    {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) :
    HasFDerivAt
      (fun p : ℝ × ℝ ↦
        Real.log (gammaJointPDF n (meanVarToGamma p.1 p.2).1 (meanVarToGamma p.1 p.2).2 x))
      (gammaMeanVarScoreVec n m σSq x 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        gammaMeanVarScoreVec n m σSq x 1 • ContinuousLinearMap.snd ℝ ℝ ℝ) (m, σSq) := by
  have hpos := pos_of_meanVarToGamma hm hσ
  refine ((hasFDerivAt_log_gammaJointPDF_alphaBeta hpos.1 hpos.2 hx).comp (m, σSq)
    (meanVarToGamma_hasFDerivAt hm.ne' hσ.ne')).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [gammaMeanVarScoreVec_apply, Fin.sum_univ_two, smul_eq_mul]
  ring

/-- Fisher information matrix $\mathbf{I}(m, \sigma^2)$ of $n$ i.i.d. Gamma observations, defined
genuinely as the score outer-product expectation under `gammaSampleMeasure`
(Section IV-C, lines 392–398). -/
def gammaFIMMeanVar (n : ℕ) (m σSq : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    ∫ x, gammaMeanVarScoreVec n m σSq x i * gammaMeanVarScoreVec n m σSq x j
      ∂(gammaSampleMeasure n (m ^ 2 / σSq) (σSq / m))

/-- `gammaFIMMeanVar` is symmetric. -/
theorem gammaFIMMeanVar_isSymm (n : ℕ) (m σSq : ℝ) : (gammaFIMMeanVar n m σSq).IsSymm := by
  ext i j; simp only [gammaFIMMeanVar, Matrix.transpose_apply, Matrix.of_apply, mul_comm]

/-- **Reparameterization congruence identity for `gammaFIMMeanVar`** (Section IV-C,
lines 392–398): $\mathbf{I}(m, \sigma^2) = \mathbf{J}^T \mathbf{I}(\alpha, \beta) \mathbf{J}$. -/
theorem gammaFIMMeanVar_eq_jacobian_conj (n : ℕ) {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq) :
    gammaFIMMeanVar n m σSq =
      (gammaReparamJacobian m σSq)ᵀ *
        gammaFIMAlphaBeta n (m ^ 2 / σSq) (σSq / m) *
        gammaReparamJacobian m σSq := by
  have hα : 0 < m ^ 2 / σSq := by positivity
  have hβ : 0 < σSq / m := by positivity
  let J := gammaReparamJacobian m σSq
  let s := gammaAlphaBetaScoreVec n (m ^ 2 / σSq) (σSq / m)
  let μn := gammaSampleMeasure n (m ^ 2 / σSq) (σSq / m)
  have hint : ∀ a b : Fin 2, Integrable (fun x ↦ s x a * s x b) μn := fun a b ↦ by
    have hα₁ := integrable_scoreAlphaOne hα hβ
    have hβ₁ := integrable_scoreBetaOne hα hβ
    fin_cases a <;> fin_cases b
    · exact integrable_sum_mul_sum_pi_gammaMeasure n hα hβ hα₁ hα₁
        (integrable_sq_scoreAlphaOne hα hβ)
    · exact integrable_sum_mul_sum_pi_gammaMeasure n hα hβ hα₁ hβ₁
        (integrable_scoreAlphaOne_mul_scoreBetaOne hα hβ)
    · exact (integrable_sum_mul_sum_pi_gammaMeasure n hα hβ hα₁ hβ₁
        (integrable_scoreAlphaOne_mul_scoreBetaOne hα hβ)).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    · exact integrable_sum_mul_sum_pi_gammaMeasure n hα hβ hβ₁ hβ₁
        (integrable_sq_scoreBetaOne hα hβ)
  ext i j
  have hcongr : (fun x : Fin n → ℝ ↦
      gammaMeanVarScoreVec n m σSq x i * gammaMeanVarScoreVec n m σSq x j) =
      fun x ↦ ∑ a : Fin 2, ∑ b : Fin 2, (J a i * J b j) * (s x a * s x b) := by
    ext x; simp only [gammaMeanVarScoreVec_apply, s, J]; rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [gammaFIMMeanVar, Matrix.of_apply, hcongr, MeasureTheory.integral_finsetSum _ fun a _ ↦
    MeasureTheory.integrable_finsetSum _ fun b _ ↦ (hint a b).const_mul _]
  simp_rw [MeasureTheory.integral_finsetSum _ fun b _ ↦ (hint _ b).const_mul _,
    integral_const_mul, Matrix.mul_assoc, Matrix.mul_apply, Matrix.transpose_apply,
    gammaFIMAlphaBeta, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by dsimp [s, J, μn]; ring

/-- **Closed-form Fisher information matrix in $(m, \sigma^2)$ coordinates** (Section IV-C,
lines 393–398). -/
theorem gammaFIMMeanVar_eq_explicit (n : ℕ) {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq) :
    gammaFIMMeanVar n m σSq =
      Matrix.of fun i j ↦ (n : ℝ) *
        ![![4 * m ^ 2 / σSq ^ 2 * Real.polygamma 1 (m ^ 2 / σSq) - 3 / σSq,
            -2 * m ^ 3 / σSq ^ 3 * Real.polygamma 1 (m ^ 2 / σSq) + 2 * m / σSq ^ 2],
          ![-2 * m ^ 3 / σSq ^ 3 * Real.polygamma 1 (m ^ 2 / σSq) + 2 * m / σSq ^ 2,
            m ^ 4 / σSq ^ 4 * Real.polygamma 1 (m ^ 2 / σSq) - m ^ 2 / σSq ^ 3]] i j := by
  have hα : 0 < m ^ 2 / σSq := by positivity
  have hβ : 0 < σSq / m := by positivity
  rw [gammaFIMMeanVar_eq_jacobian_conj n hm hσ, gammaFIMAlphaBeta_eq n hα hβ,
    gammaReparamJacobian_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two]
      dsimp
      field_simp [hm.ne', hσ.ne']
      ring

/-- `(0, 0)` entry of `gammaFIMMeanVar`. -/
theorem gammaFIMMeanVar_zero_zero (n : ℕ) {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq) :
    gammaFIMMeanVar n m σSq 0 0 =
      (n : ℝ) * (4 * m ^ 2 / σSq ^ 2 * Real.polygamma 1 (m ^ 2 / σSq) - 3 / σSq) := by
  rw [gammaFIMMeanVar_eq_explicit n hm hσ]; rfl

/-- `(0, 1)` entry of `gammaFIMMeanVar`. -/
theorem gammaFIMMeanVar_zero_one (n : ℕ) {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq) :
    gammaFIMMeanVar n m σSq 0 1 =
      (n : ℝ) * (-2 * m ^ 3 / σSq ^ 3 * Real.polygamma 1 (m ^ 2 / σSq) + 2 * m / σSq ^ 2) := by
  rw [gammaFIMMeanVar_eq_explicit n hm hσ]; rfl

/-- `(1, 0)` entry of `gammaFIMMeanVar`. -/
theorem gammaFIMMeanVar_one_zero (n : ℕ) {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq) :
    gammaFIMMeanVar n m σSq 1 0 =
      (n : ℝ) * (-2 * m ^ 3 / σSq ^ 3 * Real.polygamma 1 (m ^ 2 / σSq) + 2 * m / σSq ^ 2) := by
  rw [gammaFIMMeanVar_eq_explicit n hm hσ]; rfl

/-- `(1, 1)` entry of `gammaFIMMeanVar`. -/
theorem gammaFIMMeanVar_one_one (n : ℕ) {m σSq : ℝ} (hm : 0 < m) (hσ : 0 < σSq) :
    gammaFIMMeanVar n m σSq 1 1 =
      (n : ℝ) * (m ^ 4 / σSq ^ 4 * Real.polygamma 1 (m ^ 2 / σSq) - m ^ 2 / σSq ^ 3) := by
  rw [gammaFIMMeanVar_eq_explicit n hm hσ]; rfl

end Papers.arxiv_2604_06974
