module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Soft GRAND under Channel
   Switching and Drift", arXiv:2608.22685 (v2), https://arxiv.org/abs/2608.22685. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2608_22685.DynamicReliability
public import Papers.arxiv_2608_22685.PilotTracking
/-! # BPSK with Generalized-Gaussian Noise, Posterior Regularity, and Drift Reliability
Formalizes Section V-A (`\label{eq:ggn}`, Lemma 1 `\label{lem:ggnreg}`, uniform self-information
moment and Chebyshev concentration bounds, and
Corollary 3 `\label{cor:ggrel}`) of Behrooz Razeghi, *Soft GRAND under Channel Switching and Drift*
(`arXiv:2608.22685v2`, `main_arXiv_v2.tex` lines `483–557`).

## Main definitions
- `ggnDensity`, `ggnBpskPosterior`, `ggnLogOdds`: GGN density, binary correction
  posterior, and natural-log odds.
- `ggnParamBox`, `ggnParamPosterior`, `ggnParamLogOdds`, `ggnBlockPosterior`: compact parameter
  box $\Theta_0 = [\beta_0, \beta_1] \times [\eta_0, \eta_1]$ and block product posterior.
- `ggnEnvelopeConst`, `ggnMinGamma`, `ggnDensityEnvelope`, `ggnUniformCubicMoment`,
  `ggnNoiseMeasure`, `ggnPosteriorSensitivityConst`, `ggnCondPosLogMismatch`: explicit uniform
  posterior sensitivity constants and noise measure.
- `ggnSelfInfoSecondMomentBound`, `ggnChebyshevTailBound`, `ggnCondSelfInfoMean`,
  `ggnCondSelfInfoTail`, `ggnBlockTailProb`, `ggnBlockExpectedMismatch`,
  `ggnBlockEnsembleError`: self-information moment/Chebyshev bounds and block reliability
  functionals.

## Main results
- `log_div_ggnBpskPosterior`, `ggnBpskPosterior_true_eq_logistic`: natural-log odds identity and
  logistic form.
- `ggnBlockPosterior_pos`, `ggn_expectedPosLogMismatch_le`, `exists_ggn_posteriorSensitivity`:
  common support and uniform posterior sensitivity on $\Theta_0$ (Lemma 1 `\label{lem:ggnreg}`).
- `integral_ggnDensity_eq_one`, `isProbabilityMeasure_ggnNoiseMeasure`: normalization of
  `ggnDensity` and probability measure instance for `ggnNoiseMeasure`.
- `binarySelfInfo_exp_moment_le_two_rpow`, `binarySelfInfo_sq_sum_le`,
  `ggnBlockTailProb_le_chebyshev`: uniform exponential-moment, second-moment, and Chebyshev
  self-information upper-tail concentration bounds.
- `ggnBlockEnsembleError_le_dynamic_bound`, `tendsto_ggn_timeAvgEnsembleError_zero`,
  `tendsto_pilotSymbolFraction_zero_iff`, `cor_ggrel_example_limits`: Corollary 3 asymptotic
  reliability and explicit schedule limits.
- `ggnDrift_nonvacuity_witness`: unconditional non-degenerate witness inhabiting Section V-A. -/
public section
noncomputable section
open scoped BigOperators
open Filter MeasureTheory ProbabilityTheory Finset
open Real (exp log logb Gamma sqrt Gamma_nonneg_of_nonneg Gamma_one Gamma_pos_of_pos
    Gamma_strictAntiOn_Ioc add_one_le_exp continuous_exp div_rpow exp_add exp_le_exp exp_le_one_iff
    exp_log exp_mul exp_nat_mul exp_neg exp_pos exp_sub exp_zero log_div log_exp log_inv log_le_log
    log_le_sub_one_of_pos log_mul log_nonneg log_nonpos log_pos log_prod logb_nonpos mul_rpow
    norm_eq_abs norm_of_nonneg one_le_exp rpow_add rpow_def_of_pos rpow_le_one
    rpow_le_rpow_of_exponent_ge rpow_le_rpow_of_exponent_le rpow_logb rpow_mul rpow_neg rpow_nonneg
    rpow_one rpow_two sqrt_eq_rpow zero_rpow)

namespace Papers.arxiv_2608_22685
variable {β σ β' σ' r β₀ β₁ η₀ η₁ : ℝ} {ϑ ϑ' : EuclideanSpace ℝ (Fin 2)}

/-! ### 1. Generalized-Gaussian noise (GGN) density -/
/-- Generalized-Gaussian noise (GGN) density (`\label{eq:ggn}`, `main_arXiv_v2.tex:487–492`). -/
@[expose] def ggnDensity (β σ z : ℝ) : ℝ :=
  (β / (2 * σ * Gamma (1 / β))) * exp (-((|z| / σ) ^ β))
/-- For `0 < β` and `0 < σ`, `ggnDensity β σ z` is strictly positive for all `z : ℝ`. -/
theorem ggnDensity_pos (hβ : 0 < β) (hσ : 0 < σ) (z : ℝ) : 0 < ggnDensity β σ z := by
  rw [ggnDensity]; have := (Gamma_pos_of_pos (div_pos one_pos hβ)); exact (mul_pos (div_pos hβ
    (by positivity)) (exp_pos _))
/-- Even symmetry of the GGN density: $f_{\beta,\sigma}(-z) = f_{\beta,\sigma}(z)$. -/
@[simp, grind =] theorem ggnDensity_neg (β σ z : ℝ) : ggnDensity β σ (-z) = ggnDensity β σ z := by
  simp [ggnDensity, abs_neg]
/-- Value of the GGN density at `z = 0` for `0 < β`. -/
theorem ggnDensity_zero (hβ : 0 < β) : ggnDensity β σ 0 = β / (2 * σ * Gamma (1 / β)) := by
  rw [ggnDensity, abs_zero, zero_div, zero_rpow hβ.ne', neg_zero, exp_zero, mul_one]
/-- The GGN density is bounded above by its peak at zero $\beta / (2 \sigma \Gamma(1/\beta))$. -/
theorem ggnDensity_le_peak (hβ : 0 < β) (hσ : 0 < σ) (z : ℝ) : ggnDensity β σ z ≤ β / (2 * σ *
    Gamma (1 / β)) := by
  rw [ggnDensity]; have := (Gamma_pos_of_pos (div_pos one_pos hβ)); have hexp : (exp (-((|z| / σ) ^
    β)) ≤ 1) := (exp_le_one_iff.mpr (neg_nonpos.mpr (rpow_nonneg (div_nonneg (abs_nonneg z) hσ.le)
    β))); exact ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _))

/-! ### 2. BPSK sign-reference posterior and natural-log odds -/
/-- BPSK binary correction posterior $p_{\beta,\sigma}(E = e \mid r)$
(`main_arXiv_v2.tex:496–503`). -/
@[expose] def ggnBpskPosterior (β σ r : ℝ) (e : Bool) : ℝ :=
  (if e then ggnDensity β σ (r + 1) else ggnDensity β σ |r - 1|) /
    (ggnDensity β σ |r - 1| + ggnDensity β σ (r + 1))
@[simp, grind =] theorem ggnBpskPosterior_false (β σ r : ℝ) : ggnBpskPosterior β σ r false =
    ggnDensity β σ |r - 1| / (ggnDensity β σ |r - 1| + ggnDensity β σ (r + 1)) := rfl
@[simp, grind =] theorem ggnBpskPosterior_true (β σ r : ℝ) : ggnBpskPosterior β σ r true =
    ggnDensity β σ (r + 1) / (ggnDensity β σ |r - 1| + ggnDensity β σ (r + 1)) := rfl
/-- Both binary correction posterior probabilities are strictly positive
(`main_arXiv_v2.tex:514`). -/
theorem ggnBpskPosterior_pos (hβ : 0 < β) (hσ : 0 < σ) (r : ℝ) (e : Bool) : 0 < ggnBpskPosterior β
    σ r e := by
  have := (ggnDensity_pos hβ hσ |r - 1|); have := (ggnDensity_pos hβ hσ (r + 1)); cases e <;> simp
    only [ggnBpskPosterior_false, ggnBpskPosterior_true] <;> positivity
/-- Binary normalization $p_{\beta,\sigma}(E = 0 \mid r) + p_{\beta,\sigma}(E = 1 \mid r) = 1$. -/
theorem ggnBpskPosterior_sum_eq_one (hβ : 0 < β) (hσ : 0 < σ) (r : ℝ) : ggnBpskPosterior β σ r
    false + ggnBpskPosterior β σ r true = 1 := by
  have := (ggnDensity_pos hβ hσ |r - 1|); have := (ggnDensity_pos hβ hσ (r + 1));
    rw [ggnBpskPosterior_false, ggnBpskPosterior_true, ← add_div, div_self (by positivity)]
/-- Finite-sum normalization $\sum_{e : \mathrm{Bool}} p_{\beta,\sigma}(e \mid r) = 1$. -/
theorem sum_ggnBpskPosterior_eq_one (hβ : 0 < β) (hσ : 0 < σ) (r : ℝ) : (∑ e : Bool,
    ggnBpskPosterior β σ r e) = 1 := by
  rw [Fintype.sum_bool, add_comm, ggnBpskPosterior_sum_eq_one hβ hσ r]
/-- Natural-log odds $\lambda_{\beta,\sigma}(r)$ (`\label{eq:ggnllr}`,
`main_arXiv_v2.tex:498–503`). -/
@[expose] def ggnLogOdds (β σ r : ℝ) : ℝ := σ ^ (-β) * ((r + 1) ^ β - |r - 1| ^ β)
/-- Ratio $p_{\beta,\sigma}(E = 0 \mid r) / p_{\beta,\sigma}(E = 1 \mid r) = e^{\lambda(r)}$. -/
theorem div_ggnBpskPosterior_eq_exp_ggnLogOdds (hβ : 0 < β) (hσ : 0 < σ) (hr : 0 ≤ r) :
    ggnBpskPosterior β σ r false / ggnBpskPosterior β σ r true = exp (ggnLogOdds β σ r) := by
  have hden := ((add_pos (ggnDensity_pos hβ hσ |r - 1|) (ggnDensity_pos hβ hσ (r + 1))).ne');
    have hΓ := (Gamma_pos_of_pos (div_pos one_pos hβ)); have hpref : (β / (2 * σ * Gamma (1 / β)) ≠
    0) := ((by positivity)); have hr1 : (0 < r + 1) := ((by linarith)); rw [ggnBpskPosterior_false,
    ggnBpskPosterior_true, div_div_div_cancel_right₀ hden, ggnDensity, ggnDensity, mul_div_mul_left
    _ _ hpref, ← exp_sub, abs_abs, abs_of_pos hr1]; congr 1; rw [ggnLogOdds, div_rpow (abs_nonneg
    _) hσ.le, div_rpow hr1.le hσ.le, rpow_neg hσ.le]; ring
/-- **Exact natural-log odds identity (`\label{eq:ggnllr}`, `main_arXiv_v2.tex:498–503`)**. -/
theorem log_div_ggnBpskPosterior (hβ : 0 < β) (hσ : 0 < σ) (hr : 0 ≤ r) : log (ggnBpskPosterior β σ
    r false / ggnBpskPosterior β σ r true) = ggnLogOdds β σ r := by
  rw [div_ggnBpskPosterior_eq_exp_ggnLogOdds hβ hσ hr, log_exp]
/-- Logistic representation of $p_{\beta,\sigma}(E = 1 \mid r) = 1 / (1 + e^{\lambda(r)})$. -/
theorem ggnBpskPosterior_true_eq_logistic (hβ : 0 < β) (hσ : 0 < σ) (hr : 0 ≤ r) : ggnBpskPosterior
    β σ r true = 1 / (1 + exp (ggnLogOdds β σ r)) := by
  have hp1 := ((ggnBpskPosterior_pos hβ hσ r true).ne'); have hp0 : (ggnBpskPosterior β σ r false =
    ggnBpskPosterior β σ r true * exp (ggnLogOdds β σ r)) := ((by rw [←
    div_ggnBpskPosterior_eq_exp_ggnLogOdds hβ hσ hr, mul_div_cancel₀ _ hp1]));
    have hsum := (ggnBpskPosterior_sum_eq_one hβ hσ r); have hexp : (0 < 1 + exp (ggnLogOdds β σ
    r)) := ((by have := (exp_pos (ggnLogOdds β σ r)); positivity)); rw [hp0] at hsum;
    rw [eq_div_iff hexp.ne']; linarith
/-- Logistic representation of $p_{\beta,\sigma}(E = 0 \mid r) = 1 / (1 + e^{-\lambda(r)})$. -/
theorem ggnBpskPosterior_false_eq_logistic (hβ : 0 < β) (hσ : 0 < σ) (hr : 0 ≤ r) :
    ggnBpskPosterior β σ r false = 1 / (1 + exp (-ggnLogOdds β σ r)) := by
  let L := (ggnLogOdds β σ r); have hsum := (ggnBpskPosterior_sum_eq_one hβ hσ r);
    have hp1 := (ggnBpskPosterior_true_eq_logistic hβ hσ hr); have : (0 < 1 + exp
    L) := ((by have := exp_pos L; linarith)); have : (0 < 1 + exp
    (-L)) := ((by have := exp_pos (-L); linarith)); have : (exp L * exp (-L) =
    1) := ((by rw [← exp_add, add_neg_cancel, exp_zero])); have : (1 - 1 / (1 + exp L) = 1 / (1 +
    exp (-L))) := ((by field_simp; linarith)); linarith

/-! ### 3. Compact parameter box $\Theta_0$ and Lemma 1 -/
/-- Compact parameter box $\Theta_0 = [\beta_0, \beta_1] \times [\eta_0, \eta_1]$. -/
@[expose] def ggnParamBox (β₀ β₁ η₀ η₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ϑ | β₀ ≤ ϑ 0 ∧ ϑ 0 ≤ β₁ ∧ η₀ ≤ ϑ 1 ∧ ϑ 1 ≤ η₁}
@[simp, grind =] theorem mem_ggnParamBox : ϑ ∈ ggnParamBox β₀ β₁ η₀ η₁ ↔ β₀ ≤ ϑ 0 ∧ ϑ 0 ≤ β₁ ∧ η₀ ≤
    ϑ 1 ∧ ϑ 1 ≤ η₁ := Iff.rfl
/-- Single-symbol BPSK-GGN posterior $p_\vartheta(e \mid r) = p_{\beta, e^\eta}(e \mid r)$. -/
@[expose] def ggnParamPosterior (ϑ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (e : Bool) : ℝ :=
  ggnBpskPosterior (ϑ 0) (exp (ϑ 1)) r e
theorem ggnParamPosterior_pos (hβ : 0 < ϑ 0) (r : ℝ) (e : Bool) : 0 < ggnParamPosterior ϑ r e :=
    ggnBpskPosterior_pos hβ (exp_pos (ϑ 1)) r e
/-- Single-symbol BPSK-GGN natural-log odds $\lambda_\vartheta(r) = \lambda_{\beta, e^\eta}(r)$. -/
@[expose] def ggnParamLogOdds (ϑ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  ggnLogOdds (ϑ 0) (exp (ϑ 1)) r
theorem ggnParamLogOdds_eq (ϑ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ggnParamLogOdds ϑ r = exp (-(ϑ
    0 * ϑ 1)) * ((r + 1) ^ (ϑ 0) - |r - 1| ^ (ϑ 0)) := by
  rw [ggnParamLogOdds, ggnLogOdds, ← exp_mul, show ϑ 1 * -ϑ 0 = -(ϑ 0 * ϑ 1) by ring]
/-- Product $n$-symbol BPSK-GGN correction posterior $p_{\vartheta,n}(e \mid r)$. -/
@[expose] def ggnBlockPosterior (n : ℕ) (ϑ : EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ)
    (e : Fin n → Bool) : ℝ := ∏ i : Fin n, ggnParamPosterior ϑ (r i) (e i)
/-- **Lemma 1, Part 1 (`\label{lem:ggnreg}`: Common full support)**. -/
theorem ggnBlockPosterior_pos {n : ℕ} (hβ : 0 < ϑ 0) (r : Fin n → ℝ) (e : Fin n → Bool) : 0 <
    ggnBlockPosterior n ϑ r e := prod_pos fun i _ ↦ ggnParamPosterior_pos hβ (r i) (e i)
theorem ggnBlockPosterior_nonneg {n : ℕ} (hβ : 0 < ϑ 0) (r : Fin n → ℝ) (e : Fin n → Bool) : 0 ≤
    ggnBlockPosterior n ϑ r e := (ggnBlockPosterior_pos hβ r e).le
/-- Normalization $\sum_{e : \mathrm{Fin}\,n \to \mathrm{Bool}} p_{\vartheta,n}(e \mid r) = 1$. -/
theorem sum_ggnBlockPosterior_eq_one {n : ℕ} (hβ : 0 < ϑ 0) (r : Fin n → ℝ) : (∑ e : Fin n → Bool,
    ggnBlockPosterior n ϑ r e) = 1 := by
  simp_rw [ggnBlockPosterior]; rw [← Fintype.prod_sum]; exact (prod_eq_one fun i _ ↦
    sum_ggnBpskPosterior_eq_one hβ (exp_pos (ϑ 1)) (r i))
private lemma log_add_exp_sub_le {u v : ℝ} (huv : u ≤ v) : 0 ≤ log (1 + exp v) - log (1 + exp u) ∧
    log (1 + exp v) - log (1 + exp u) ≤ v - u := by
  have hu : (0 < 1 + exp u) := ((by have := exp_pos u; positivity)); have hv : (0 < 1 + exp
    v) := ((by have := exp_pos v; positivity)); refine (⟨sub_nonneg.mpr (log_le_log hu
    (by linarith [exp_le_exp.mpr huv])), ?_⟩); have h1 : ((1 : ℝ) ≤ exp (v - u)) := (one_le_exp
    (sub_nonneg.mpr huv)); have hexp : (exp v = exp (v - u) * exp
    u) := ((by rw [← exp_add, sub_add_cancel])); have hlog := (log_le_log hv
    (by nlinarith [exp_pos u] : 1 + exp v ≤ exp (v - u) * (1 + exp u))); rw [log_mul (exp_pos
    _).ne' hu.ne', log_exp] at hlog; linarith
/-- The softplus function $u \mapsto \ln(1 + e^u)$ is $1$-Lipschitz on $\mathbb{R}$. -/
theorem abs_log_one_add_exp_sub_le (u v : ℝ) : |log (1 + exp u) - log (1 + exp v)| ≤ |u - v| := by
  rcases (le_total u v) with huv | hvu; {
    rcases (log_add_exp_sub_le huv) with ⟨h0, hle⟩; rw [abs_sub_comm, abs_of_nonneg h0,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]; exact (hle) }; {
    rcases (log_add_exp_sub_le hvu) with ⟨h0, hle⟩; rw [abs_of_nonneg h0, abs_of_nonneg
    (sub_nonneg.mpr hvu)]; exact (hle) }
/-- The log-logistic function $u \mapsto \ln(1 / (1 + e^u))$ is $1$-Lipschitz on $\mathbb{R}$. -/
theorem abs_log_logistic_sub_le (u v : ℝ) : |log (1 / (1 + exp u)) - log (1 / (1 + exp v))| ≤ |u -
    v| := by
  simp only [one_div, log_inv]; rw [show -log (1 + exp u) - -log (1 + exp v) = -(log (1 + exp u) -
    log (1 + exp v)) by ring, abs_neg]; exact (abs_log_one_add_exp_sub_le u v)
/-- Single-symbol log posterior $\ln p_{\beta,\sigma}(e \mid r)$ is $1$-Lipschitz in $\lambda$. -/
theorem abs_log_ggnBpskPosterior_sub_le (hβ : 0 < β) (hσ : 0 < σ) (hβ' : 0 < β') (hσ' : 0 < σ') (hr
    : 0 ≤ r) (e : Bool) : |log (ggnBpskPosterior β σ r e) - log (ggnBpskPosterior β' σ' r e)| ≤
    |ggnLogOdds β σ r - ggnLogOdds β' σ' r| := by
  cases e; {
    rw [ggnBpskPosterior_false_eq_logistic hβ hσ hr, ggnBpskPosterior_false_eq_logistic hβ' hσ'
    hr]; refine ((abs_log_logistic_sub_le (-ggnLogOdds β σ r) (-ggnLogOdds β' σ' r)).trans_eq ?_);
    rw [show -ggnLogOdds β σ r - -ggnLogOdds β' σ' r = -(ggnLogOdds β σ r - ggnLogOdds β' σ' r) by
    ring, abs_neg] }; {
    rw [ggnBpskPosterior_true_eq_logistic hβ hσ hr, ggnBpskPosterior_true_eq_logistic hβ' hσ' hr];
    exact (abs_log_logistic_sub_le _ _) }
private lemma exp_sub_le {x y : ℝ} (hxy : x ≤ y) : 0 ≤ exp y - exp x ∧ exp y - exp x ≤ exp y * (y -
    x) := by
  refine (⟨sub_nonneg.mpr (exp_le_exp.mpr hxy), ?_⟩); have h1 := (add_one_le_exp (x - y));
    have hprod : (exp (x - y) * exp y = exp x) := ((by rw [← exp_add, sub_add_cancel]));
    linarith [(mul_le_mul_of_nonneg_right h1 (exp_pos y).le)]
private lemma abs_exp_sub_le (x y : ℝ) : |exp x - exp y| ≤ max (exp x) (exp y) * |x - y| := by
  rcases (le_total x y) with hxy | hyx; {
    rcases (exp_sub_le hxy) with ⟨h0, hle⟩; rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hxy)]; exact (hle.trans (mul_le_mul_of_nonneg_right (le_max_right
    _ _) (sub_nonneg.mpr hxy))) }; {
    rcases (exp_sub_le hyx) with ⟨h0, hle⟩; rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr
    hyx)]; exact (hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hyx))) }
private lemma cube_bds {a : ℝ} (ha : 0 ≤ a) : 1 ≤ (1 + a) ^ 3 ∧ a ^ 2 ≤ (1 + a) ^ 3 ∧ a ^ 2 * a ≤
    (1 + a) ^ 3 := by
  have h2 : (0 ≤ a ^ 2) := (sq_nonneg a); have h3 : (0 ≤ a ^ 2 * a) := (mul_nonneg h2 ha);
    have : ((1 + a) ^ 3 = 1 + 3 * a + 3 * a ^ 2 + a ^ 2 * a) := ((by ring)); exact (⟨by linarith,
    by linarith, by linarith⟩)
private lemma rpow_abs_log_le {a β : ℝ} (ha : 0 < a) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2) : a ^ β * |log a|
    ≤ (1 + a) ^ 3 := by
  rcases (cube_bds ha.le) with ⟨hc1, _, hc3⟩; rcases (le_total a 1) with ha1 | ha1; {
    have hlog : (log a ≤ 0) := (log_nonpos ha.le ha1); have hrpow := ((rpow_le_rpow_of_exponent_ge
    ha ha1 hβ1).trans_eq (rpow_one a)); have hexp := (add_one_le_exp (-log a)); rw [exp_neg,
    exp_log ha] at hexp; have hmul := (mul_le_mul_of_nonneg_left hexp ha.le); rw [mul_inv_cancel₀
    ha.ne'] at hmul; rw [abs_of_nonpos hlog]; linarith [(mul_le_mul_of_nonneg_right hrpow
    (neg_nonneg.mpr hlog))] }; {
    have hlog : (0 ≤ log a) := (log_nonneg ha1); have hrpow := ((rpow_le_rpow_of_exponent_le ha1
    hβ2).trans_eq (rpow_two a)); have hlog_le : (log a ≤ a) := ((log_le_sub_one_of_pos ha).trans
    (by linarith)); rw [abs_of_nonneg hlog]; linarith [(mul_le_mul hrpow hlog_le hlog
    (by positivity))] }
private lemma abs_rpow_sub_le {a β β' : ℝ} (ha : 0 ≤ a) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2) (hβ'1 : 1 ≤ β')
    (hβ'2 : β' ≤ 2) : |a ^ β - a ^ β'| ≤ (1 + a) ^ 3 * |β - β'| := by
  rcases (eq_or_lt_of_le ha) with rfl | ha_pos; {
    rw [zero_rpow (by linarith), zero_rpow (by linarith), sub_self, abs_zero]; positivity }; {
    rw [rpow_def_of_pos ha_pos β, rpow_def_of_pos ha_pos β']; refine ((abs_exp_sub_le (log a * β)
    (log a * β')).trans ?_); rw [← rpow_def_of_pos ha_pos β, ← rpow_def_of_pos ha_pos β', show log
    a * β - log a * β' = log a * (β - β') by ring, abs_mul, ← mul_assoc];
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)); rw [max_mul_of_nonneg _ _ (abs_nonneg
    _)]; exact (max_le (rpow_abs_log_le ha_pos hβ1 hβ2) (rpow_abs_log_le ha_pos hβ'1 hβ'2)) }
private lemma rpow_le_cube {a β : ℝ} (ha : 0 ≤ a) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2) : a ^ β ≤ (1 + a) ^ 3
    := by
  rcases (cube_bds ha) with ⟨hc1, hc2, _⟩; rcases (le_total a 1) with ha1 | ha1;
    { exact ((rpow_le_one ha ha1 (by linarith)).trans hc1) };
    { exact (((rpow_le_rpow_of_exponent_le ha1 hβ2).trans_eq (rpow_two a)).trans hc2) }
/-- Explicit uniform polynomial-envelope constant $C_0(\eta_0, \eta_1) > 0$. -/
@[expose] def ggnEnvelopeConst (η₀ η₁ : ℝ) : ℝ :=
  16 * exp (2 * max |η₀| |η₁|) * (max |η₀| |η₁| + 3)
theorem ggnEnvelopeConst_pos (η₀ η₁ : ℝ) : 0 < ggnEnvelopeConst η₀ η₁ := by
  rw [ggnEnvelopeConst]; have : (0 ≤ max |η₀| |η₁|) := (le_max_of_le_left (abs_nonneg η₀));
    positivity
private lemma coord_sub_le (ϑ ϑ' : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |ϑ i - ϑ' i| ≤ ‖ϑ - ϑ'‖
    := by simpa [norm_eq_abs] using PiLp.norm_apply_le (ϑ - ϑ') i
private lemma abs_eta_le (hϑ : ϑ ∈ ggnParamBox β₀ β₁ η₀ η₁) : |ϑ 1| ≤ max |η₀| |η₁| := by
  rcases (hϑ) with ⟨_, _, hη1, hη2⟩; refine (abs_le.mpr ⟨?_, ?_⟩);
    { linarith [(neg_abs_le η₀), (neg_le_neg (le_max_left |η₀| |η₁|))] };
    { linarith [(le_abs_self η₁), (le_max_right |η₀| |η₁|)] }
/-- **Pointwise log-odds Lipschitz envelope on $\Theta_0$**. -/
theorem abs_ggnParamLogOdds_sub_le (hβ₀ : 1 ≤ β₀) (hβ₁ : β₁ ≤ 2) (hϑ : ϑ ∈ ggnParamBox β₀ β₁ η₀ η₁)
    (hϑ' : ϑ' ∈ ggnParamBox β₀ β₁ η₀ η₁) (hr : 0 ≤ r) : |ggnParamLogOdds ϑ r - ggnParamLogOdds ϑ'
    r| ≤ ggnEnvelopeConst η₀ η₁ * (1 + r) ^ 3 * ‖ϑ - ϑ'‖ := by
  let M := (max |η₀| |η₁|); have hM0 : (0 ≤ M) := (le_max_of_le_left (abs_nonneg η₀));
    have hβ0_1 : (1 ≤ ϑ 0) := (hβ₀.trans hϑ.1); have hβ0_2 : (ϑ 0 ≤ 2) := (hϑ.2.1.trans hβ₁);
    have hβ'0_1 : (1 ≤ ϑ' 0) := (hβ₀.trans hϑ'.1); have hβ'0_2 : (ϑ' 0 ≤ 2) := (hϑ'.2.1.trans hβ₁);
    have hη : (|ϑ 1| ≤ M) := (abs_eta_le hϑ); have hc0 := (coord_sub_le ϑ ϑ' 0);
    have hc1 := (coord_sub_le ϑ ϑ' 1); have hexp_le (v) (hv : v ∈ ggnParamBox β₀ β₁ η₀ η₁) : (exp
    (-(v 0 * v 1)) ≤ exp (2 * M)) := ((by
    have hv0 : (0 ≤ v 0) := ((by linarith [hβ₀.trans hv.1])); refine (exp_le_exp.mpr ((le_abs_self
    _).trans ?_)); rw [abs_neg, abs_mul, abs_of_nonneg hv0]; exact (mul_le_mul (hv.2.1.trans hβ₁)
    (abs_eta_le hv) (abs_nonneg _) (by positivity)))); let E := (exp (-(ϑ 0 * ϑ 1)));
    let E' := (exp (-(ϑ' 0 * ϑ' 1))); have hexp_ϑ : (E ≤ exp (2 * M)) := (hexp_le ϑ hϑ);
    have hexp_ϑ' : (E' ≤ exp (2 * M)) := (hexp_le ϑ' hϑ'); have hprod_diff : (|-(ϑ 0 * ϑ 1) - -(ϑ'
    0 * ϑ' 1)| ≤ (M + 2) * ‖ϑ - ϑ'‖) := ((by
    rw [show -(ϑ 0 * ϑ 1) - -(ϑ' 0 * ϑ' 1) = -(ϑ 0 - ϑ' 0) * ϑ 1 - ϑ' 0 * (ϑ 1 - ϑ' 1) by ring];
    have hϑ'0_abs : (|ϑ' 0| ≤ 2) := ((by rw [abs_of_nonneg (by linarith)]; exact hβ'0_2));
    have hsub := (abs_sub (-(ϑ 0 - ϑ' 0) * ϑ 1) (ϑ' 0 * (ϑ 1 - ϑ' 1))); simp only [abs_mul,
    abs_neg] at hsub; linarith [(mul_le_mul hc0 hη (abs_nonneg _) (norm_nonneg _)), (mul_le_mul
    hϑ'0_abs hc1 (abs_nonneg _) (by positivity))])); have hexp_diff : (|E - E'| ≤ exp (2 * M) * (M
    + 2) * ‖ϑ - ϑ'‖) := ((by
    refine ((abs_exp_sub_le _ _).trans ?_); rw [mul_assoc]; exact (mul_le_mul (max_le hexp_ϑ
    hexp_ϑ') hprod_diff (abs_nonneg _) (by positivity)))); let g (β : ℝ) := ((r + 1) ^ β - |r - 1|
    ^ β); have hcube {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ r + 1) : ((1 + x) ^ 3 ≤ 8 * (1 + r) ^
    3) := ((pow_le_pow_left₀ (b := 2 * (1 + r)) (by positivity) (by linarith) 3).trans_eq
    (by ring)); have hr1_c := (hcube (by positivity) le_rfl); have hrm1_c := (hcube (abs_nonneg (r
    - 1)) (abs_le.mpr ⟨by linarith, by linarith⟩))
  have hg_bound : |g (ϑ 0)| ≤ 16 * (1 + r) ^ 3 := by
    have h1 := (rpow_le_cube (by positivity : 0 ≤ r + 1) hβ0_1 hβ0_2); have h2 := (rpow_le_cube
      (abs_nonneg (r - 1)) hβ0_1 hβ0_2)
    have h3 : |g (ϑ 0)| ≤ (r + 1) ^ (ϑ 0) + |r - 1| ^ (ϑ 0) := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (rpow_nonneg (by positivity) _), abs_of_nonneg (rpow_nonneg (abs_nonneg _)
        _)])
    linarith
  have hg_diff : (|g (ϑ 0) - g (ϑ' 0)| ≤ 16 * (1 + r) ^ 3 * ‖ϑ - ϑ'‖) := ((by
    let d1 := ((r + 1) ^ (ϑ 0) - (r + 1) ^ (ϑ' 0)); let d2 := (|r - 1| ^ (ϑ 0) - |r - 1| ^ (ϑ' 0));
    have h1 : (|d1| ≤ (1 + (r + 1)) ^ 3 * |ϑ 0 - ϑ' 0|) := (abs_rpow_sub_le (by positivity) hβ0_1
    hβ0_2 hβ'0_1 hβ'0_2); have h2 : (|d2| ≤ (1 + |r - 1|) ^ 3 * |ϑ 0 - ϑ' 0|) := (abs_rpow_sub_le
    (abs_nonneg _) hβ0_1 hβ0_2 hβ'0_1 hβ'0_2); have h3 : (|g (ϑ 0) - g (ϑ' 0)| ≤ |d1| +
    |d2|) := ((by
    rw [show g (ϑ 0) - g (ϑ' 0) = d1 - d2 by simp [g, d1, d2]; ring]; exact abs_sub d1 d2));
    exact ((by nlinarith [(abs_nonneg (ϑ 0 - ϑ' 0))] : |g (ϑ 0) - g (ϑ' 0)| ≤ 16 * (1 + r) ^ 3 * |ϑ
    0 - ϑ' 0|).trans (mul_le_mul_of_nonneg_left hc0 (by positivity))))); rw [ggnParamLogOdds_eq,
    ggnParamLogOdds_eq]; change (|E * g (ϑ 0) - E' * g (ϑ' 0)| ≤ _); have htri : (|E * g (ϑ 0) - E'
    * g (ϑ' 0)| ≤ |E - E'| * |g (ϑ 0)| + E' * |g (ϑ 0) - g (ϑ' 0)|) := ((by
    rw [show E * g (ϑ 0) - E' * g (ϑ' 0) = (E - E') * g (ϑ 0) + E' * (g (ϑ 0) - g (ϑ' 0)) by ring];
    refine ((abs_add_le _ _).trans_eq ?_); rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]));
    have hm1 := (mul_le_mul hexp_diff hg_bound (abs_nonneg _) (by positivity));
    have hm2 := (mul_le_mul hexp_ϑ' hg_diff (abs_nonneg _) (exp_pos _).le); exact ((htri.trans
    (add_le_add hm1 hm2)).trans_eq (by simp [ggnEnvelopeConst, M]; ring))
/-- **Pointwise log-posterior Lipschitz envelope on $\Theta_0$**. -/
theorem abs_log_ggnParamPosterior_sub_le (hβ₀ : 1 ≤ β₀) (hβ₁ : β₁ ≤ 2) (hϑ : ϑ ∈ ggnParamBox β₀ β₁
    η₀ η₁) (hϑ' : ϑ' ∈ ggnParamBox β₀ β₁ η₀ η₁) (hr : 0 ≤ r) (e : Bool) : |log (ggnParamPosterior ϑ
    r e) - log (ggnParamPosterior ϑ' r e)| ≤ ggnEnvelopeConst η₀ η₁ * (1 + r) ^ 3 * ‖ϑ - ϑ'‖ :=
    (abs_log_ggnBpskPosterior_sub_le (by linarith [hϑ.1]) (exp_pos _) (by linarith [hϑ'.1])
    (exp_pos _) hr e).trans (abs_ggnParamLogOdds_sub_le hβ₀ hβ₁ hϑ hϑ' hr)
/-- **Blockwise positive log-posterior mismatch bound on $\Theta_0$**. -/
theorem ggnBlock_posLogMismatch_le {n : ℕ} (hβ₀ : 1 ≤ β₀) (hβ₁ : β₁ ≤ 2) (hϑ : ϑ ∈ ggnParamBox β₀
    β₁ η₀ η₁) (hϑ' : ϑ' ∈ ggnParamBox β₀ β₁ η₀ η₁) {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (e : Fin n →
    Bool) : posLogMismatch 2 (ggnBlockPosterior n ϑ r) (ggnBlockPosterior n ϑ' r) e ≤
    (ggnEnvelopeConst η₀ η₁ / log 2) * (∑ i : Fin n, (1 + r i) ^ 3) * ‖ϑ - ϑ'‖ := by
  have hβ0 : (0 < ϑ 0) := ((by linarith [hϑ.1])); have hβ'0 : (0 < ϑ'
    0) := ((by linarith [hϑ'.1])); have hln2 : (0 < log 2) := (log_pos one_lt_two); let P (i : Fin
    n) := (ggnParamPosterior ϑ (r i) (e i)); let Q (i : Fin n) := (ggnParamPosterior ϑ' (r i) (e
    i)); have hP (i) : (P i ≠ 0) := ((ggnParamPosterior_pos hβ0 (r i) (e i)).ne'); have hQ (i) : (Q
    i ≠ 0) := ((ggnParamPosterior_pos hβ'0 (r i) (e i)).ne'); have hlog_div : (logb 2
    (ggnBlockPosterior n ϑ r e / ggnBlockPosterior n ϑ' r e) = ∑ i : Fin n, (log (P i) - log (Q i))
    / log 2) := ((by
    rw [logb, ggnBlockPosterior, ggnBlockPosterior, ← prod_div_distrib, log_prod fun i _ ↦
    div_ne_zero (hP i) (hQ i), sum_div]; exact (sum_congr rfl fun i _ ↦
    (by rw [log_div (hP i) (hQ i)]))))
  have hsum_le : (∑ i : Fin n, |(log (P i) - log (Q i)) / log 2|) ≤ ∑ i : Fin n, (ggnEnvelopeConst
    η₀ η₁ * (1 + r i) ^ 3 * ‖ϑ - ϑ'‖) / log 2 := sum_le_sum fun i _ ↦ by
      rw [abs_div, abs_of_pos hln2]; exact div_le_div_of_nonneg_right
        (abs_log_ggnParamPosterior_sub_le hβ₀ hβ₁ hϑ hϑ' (hr i) (e i)) hln2.le
  rw [posLogMismatch_def, hlog_div]; refine ((posPart_sum_le_sum_abs univ _).trans
    (hsum_le.trans_eq ?_)); rw [← sum_div]; simp_rw [mul_assoc, ← mul_sum, ← sum_mul]; ring
/-- Conditional expected positive log-posterior mismatch given block observation `r`. -/
@[expose] def ggnCondPosLogMismatch (n : ℕ) (ϑ ϑ' : EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) :
    ℝ := ∑ e : Fin n → Bool,
  ggnBlockPosterior n ϑ r e * posLogMismatch 2 (ggnBlockPosterior n ϑ r)
    (ggnBlockPosterior n ϑ' r) e
theorem ggnCondPosLogMismatch_nonneg {n : ℕ} (hβ : 0 < ϑ 0) (r : Fin n → ℝ) : 0 ≤
    ggnCondPosLogMismatch n ϑ ϑ' r := sum_nonneg fun e _ ↦ mul_nonneg (ggnBlockPosterior_nonneg hβ
    r e) (posLogMismatch_nonneg 2 _ _ e)
/-- Conditional positive log-posterior mismatch bound given `r : Fin n → [0, ∞)` on $\Theta_0$. -/
theorem ggnCondPosLogMismatch_le {n : ℕ} (hβ₀ : 1 ≤ β₀) (hβ₁ : β₁ ≤ 2) (hϑ : ϑ ∈ ggnParamBox β₀ β₁
    η₀ η₁) (hϑ' : ϑ' ∈ ggnParamBox β₀ β₁ η₀ η₁) {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) :
    ggnCondPosLogMismatch n ϑ ϑ' r ≤ ((ggnEnvelopeConst η₀ η₁ / log 2) * ‖ϑ - ϑ'‖) * (∑ i : Fin n,
    (1 + r i) ^ 3) := by
  have hβ0 : (0 < ϑ 0) := ((by linarith [hϑ.1])); refine ((sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (ggnBlock_posLogMismatch_le hβ₀ hβ₁ hϑ hϑ' hr e)
    (ggnBlockPosterior_nonneg hβ0 r e)).trans_eq ?_); rw [← sum_mul, sum_ggnBlockPosterior_eq_one
    hβ0 r, one_mul]; ring
private lemma condMismatch_bpsk_le {n : ℕ} (hβ₀ : 1 ≤ β₀) (hβ₁ : β₁ ≤ 2) (hϑ : ϑ ∈ ggnParamBox β₀
    β₁ η₀ η₁) (hϑ' : ϑ' ∈ ggnParamBox β₀ β₁ η₀ η₁) {z r : Fin n → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hrz : ∀
    i, r i ≤ 1 + |z i|) : ggnCondPosLogMismatch n ϑ ϑ' r ≤ ((ggnEnvelopeConst η₀ η₁ / log 2) * ‖ϑ -
    ϑ'‖) * ∑ i : Fin n, (2 + |z i|) ^ 3 := by
  have := (ggnEnvelopeConst_pos η₀ η₁); have := (log_pos one_lt_two);
    exact ((ggnCondPosLogMismatch_le hβ₀ hβ₁ hϑ hϑ' hr0).trans <| mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by linarith [hr0 i]) (by linarith [hrz i]) 3)
    (by positivity))
/-- Infimum of $\Gamma(1 / \beta)$ over $\beta \in [\beta_0, \beta_1]$. -/
@[expose] def ggnMinGamma (β₀ β₁ : ℝ) : ℝ := sInf (Gamma '' Set.Icc (1 / β₁) (1 / β₀))
theorem one_le_ggnMinGamma (hβ₀ : 1 ≤ β₀) (hβl : β₀ ≤ β₁) : 1 ≤ ggnMinGamma β₀ β₁ := by
  have hβ_pos : (0 < β₀) := (lt_of_lt_of_le zero_lt_one hβ₀); have hβ_max : (0 <
    β₁) := (hβ_pos.trans_le hβl); have h1 : (1 / β₁ ≤ 1 / β₀) := (one_div_le_one_div_of_le hβ_pos
    hβl); refine (le_csInf ((Set.nonempty_Icc.mpr h1).image Gamma) ?_); rintro _ ⟨s, ⟨hs1, hs2⟩,
    rfl⟩; have hs_pos : (0 < s) := ((one_div_pos.mpr hβ_max).trans_le hs1); have hs_le1 : (s ≤
    1) := (hs2.trans (div_le_one_of_le₀ hβ₀ hβ_pos.le)); simpa only
    [Gamma_one] using (Gamma_strictAntiOn_Ioc.antitoneOn ⟨hs_pos, hs_le1⟩ ⟨zero_lt_one, le_rfl⟩
    hs_le1)
theorem ggnMinGamma_pos (hβ₀ : 1 ≤ β₀) (hβl : β₀ ≤ β₁) : 0 < ggnMinGamma β₀ β₁ :=
    zero_lt_one.trans_le (one_le_ggnMinGamma hβ₀ hβl)
theorem ggnMinGamma_le_Gamma_one_div {β₀ β₁ β : ℝ} (hβ₀ : 1 ≤ β₀) (hβ1 : β₀ ≤ β) (hβ2 : β ≤ β₁) :
    ggnMinGamma β₀ β₁ ≤ Gamma (1 / β) := by
  refine (csInf_le ⟨0, ?_⟩ ⟨1 / β, ⟨one_div_le_one_div_of_le (by linarith) hβ2,
    one_div_le_one_div_of_le (by linarith) hβ1⟩, rfl⟩); rintro _ ⟨s, ⟨hs1, _⟩, rfl⟩;
    exact (Gamma_nonneg_of_nonneg ((div_pos one_pos (by linarith)).le.trans hs1))
/-- Dominating exponential envelope for `ggnDensity (ϑ 0) (exp (ϑ 1))` on $\Theta_0$. -/
@[expose] def ggnDensityEnvelope (β₀ β₁ η₀ η₁ z : ℝ) : ℝ :=
  (β₁ / (2 * exp η₀ * ggnMinGamma β₀ β₁)) * exp (1 - |z| / exp η₁)
theorem ggnDensity_le_ggnDensityEnvelope (hβ₀ : 1 ≤ β₀) (hϑ : ϑ ∈ ggnParamBox β₀ β₁ η₀ η₁) (z : ℝ)
    : ggnDensity (ϑ 0) (exp (ϑ 1)) z ≤ ggnDensityEnvelope β₀ β₁ η₀ η₁ z := by
  have hβ1 : (1 ≤ ϑ 0) := (hβ₀.trans hϑ.1); have hβ_max : (0 ≤
    β₁) := ((by linarith [hβ1, hϑ.2.1])); have hΓ_pos := (ggnMinGamma_pos hβ₀ (hϑ.1.trans hϑ.2.1));
    have hΓ_le := (ggnMinGamma_le_Gamma_one_div hβ₀ hϑ.1 hϑ.2.1); let u := (|z| / exp (ϑ 1));
    have hu0 : (0 ≤ u) := ((by positivity)); have hu_ge : (|z| / exp η₁ ≤
    u) := (div_le_div_of_nonneg_left (abs_nonneg z) (exp_pos _) (exp_le_exp.mpr hϑ.2.2.2));
    have hrpow : (u - 1 ≤ u ^ (ϑ 0)) := ((by
    rcases (le_total u 1) with hu1 | hu1; { linarith [(rpow_nonneg hu0 (ϑ 0))] };
    { linarith [(rpow_one u).symm.le.trans (rpow_le_rpow_of_exponent_le hu1 hβ1)] }));
    have hexp : (exp (-(u ^ (ϑ 0))) ≤ exp (1 - |z| / exp η₁)) := (exp_le_exp.mpr (by linarith));
    have hden : (2 * exp η₀ * ggnMinGamma β₀ β₁ ≤ 2 * exp (ϑ 1) * Gamma (1 / (ϑ 0))) := (mul_le_mul
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hϑ.2.2.1) zero_le_two) hΓ_le hΓ_pos.le
    (by positivity)); exact (mul_le_mul (div_le_div₀ hβ_max hϑ.2.1 (by positivity) hden) hexp
    (exp_pos _).le (by positivity))
private lemma integrable_exp_abs {c : ℝ} (hc : 0 < c) : Integrable (fun z : ℝ ↦ exp (-c * |z|))
    volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union];
    refine (⟨(integrableOn_exp_mul_Iic hc 0).congr_fun (fun z hz ↦ ?_) measurableSet_Iic,
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun (fun z hz ↦ ?_)
    measurableSet_Ioi⟩); { rw [abs_of_nonpos hz]; ring_nf }; { rw [abs_of_pos hz] }
/-- The cubic envelope times `ggnDensityEnvelope` is integrable on $\mathbb{R}$. -/
theorem integrable_cubic_mul_ggnDensityEnvelope (hβ₀ : 1 ≤ β₀) (hβl : β₀ ≤ β₁) (η₀ η₁ : ℝ) :
    Integrable (fun z : ℝ ↦ (2 + |z|) ^ 3 * ggnDensityEnvelope β₀ β₁ η₀ η₁ z) volume := by
  have hβ_max : (0 ≤ β₁) := ((by linarith)); let σ₁ := (exp η₁); have hσ : (0 < σ₁) := (exp_pos
    η₁); let A := (β₁ / (2 * exp η₀ * ggnMinGamma β₀ β₁)); have hΓ := (ggnMinGamma_pos hβ₀ hβl);
    have hA : (0 ≤ A) := ((by positivity)); let C := (A * (2 + 6 * σ₁) ^ 3 * exp 1);
    have hint := ((integrable_exp_abs (div_pos one_pos (mul_pos two_pos hσ))).const_mul C);
    have hcont : (Continuous (fun z : ℝ ↦ (2 + |z|) ^ 3 * ggnDensityEnvelope β₀ β₁ η₀ η₁
    z)) := (((continuous_const.add continuous_abs).pow 3).mul (continuous_const.mul
    (continuous_exp.comp (continuous_const.sub (continuous_abs.div_const _))))); refine (hint.mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)); let u := (|z| / (6 * σ₁));
    have hu : (0 ≤ u) := ((by positivity)); have h2z : (2 + |z| ≤ (2 + 6 * σ₁) * exp u) := ((by
    have : (|z| = 6 * σ₁ * u) := ((by simp [u]; field_simp));
    exact ((by nlinarith : 2 + |z| ≤ (2 + 6 * σ₁) * (u + 1)).trans (mul_le_mul_of_nonneg_left
    (add_one_le_exp u) (by positivity))))); have hcube : ((2 + |z|) ^ 3 ≤ (2 + 6 * σ₁) ^ 3 * exp
    (|z| / (2 * σ₁))) := ((pow_le_pow_left₀ (by positivity) h2z 3).trans_eq
    (by rw [mul_pow, ← exp_nat_mul]; congr 1; simp [u]; ring)); have hnonneg : (0 ≤ (2 + |z|) ^ 3 *
    ggnDensityEnvelope β₀ β₁ η₀ η₁ z) := ((by
    rw [ggnDensityEnvelope]; exact (mul_nonneg (by positivity) (mul_nonneg hA (exp_pos _).le))));
    rw [norm_of_nonneg hnonneg, ggnDensityEnvelope]; have hm : ((2 + |z|) ^ 3 * (A * exp (1 - |z| /
    σ₁)) ≤ A * ((2 + 6 * σ₁) ^ 3 * exp (|z| / (2 * σ₁)) * exp (1 - |z| / σ₁))) := ((by ring : (2 +
    |z|) ^ 3 * (A * exp (1 - |z| / σ₁)) = A * ((2 + |z|) ^ 3 * exp (1 - |z| / σ₁))).le.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcube (exp_pos _).le) hA));
    refine (hm.trans_eq ?_); simp only [C]; rw [mul_assoc ((2 + 6 * σ₁) ^ 3), ← exp_add, show |z| /
    (2 * σ₁) + (1 - |z| / σ₁) = 1 + -(1 / (2 * σ₁)) * |z| by ring, exp_add]; ring
private lemma cont_ggnDensity (hβ : 0 < β) : Continuous (ggnDensity β σ) := continuous_const.mul
    (continuous_exp.comp (((continuous_abs.div_const _).rpow_const fun _ ↦ Or.inr hβ.le).neg))
/-- Cubic envelope times `ggnDensity` is integrable on $\mathbb{R}$ for $\vartheta \in \Theta_0$. -/
theorem integrable_cubic_mul_ggnDensity (hβ₀ : 1 ≤ β₀) (hϑ : ϑ ∈ ggnParamBox β₀ β₁ η₀ η₁) :
    Integrable (fun z : ℝ ↦ (2 + |z|) ^ 3 * ggnDensity (ϑ 0) (exp (ϑ 1)) z) volume := by
  have hβ0 : (0 < ϑ 0) := ((by linarith [hϑ.1])); refine ((integrable_cubic_mul_ggnDensityEnvelope
    hβ₀ (hϑ.1.trans hϑ.2.1) η₀ η₁).mono' (((continuous_const.add continuous_abs).pow 3).mul
    (cont_ggnDensity hβ0)).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_));
    rw [norm_of_nonneg (mul_nonneg (by positivity) (ggnDensity_pos hβ0 (exp_pos _) z).le)];
    exact (mul_le_mul_of_nonneg_left (ggnDensity_le_ggnDensityEnvelope hβ₀ hϑ z) (by positivity))
/-- Concrete uniform cubic-envelope moment bound $M_0$ over $\vartheta \in \Theta_0$. -/
@[expose] def ggnUniformCubicMoment (β₀ β₁ η₀ η₁ : ℝ) : ℝ :=
  ∫ z : ℝ, (2 + |z|) ^ 3 * ggnDensityEnvelope β₀ β₁ η₀ η₁ z
theorem ggnUniformCubicMoment_nonneg (hβ₀ : 1 ≤ β₀) (hβl : β₀ ≤ β₁) (η₀ η₁ : ℝ) : 0 ≤
    ggnUniformCubicMoment β₀ β₁ η₀ η₁ := by
  have : (0 ≤ β₁) := ((by linarith)); have := (ggnMinGamma_pos hβ₀ hβl); exact (integral_nonneg fun
    z ↦ (by rw [ggnDensityEnvelope]; positivity))
/-- For every $\vartheta \in \Theta_0$, $\int (2 + |z|)^3 f_{\vartheta}(z)\,\mathrm{d}z \le M_0$. -/
theorem ggnDensity_cubic_moment_le (hβ₀ : 1 ≤ β₀) (hϑ : ϑ ∈ ggnParamBox β₀ β₁ η₀ η₁) : (∫ z : ℝ, (2
    + |z|) ^ 3 * ggnDensity (ϑ 0) (exp (ϑ 1)) z) ≤ ggnUniformCubicMoment β₀ β₁ η₀ η₁ :=
    integral_mono (integrable_cubic_mul_ggnDensity hβ₀ hϑ) (integrable_cubic_mul_ggnDensityEnvelope
    hβ₀ (hϑ.1.trans hϑ.2.1) η₀ η₁) fun z ↦ mul_le_mul_of_nonneg_left
    (ggnDensity_le_ggnDensityEnvelope hβ₀ hϑ z) (by positivity)
/-- Single-symbol GGN noise measure on `ℝ` with density `ggnDensity (ϑ 0) (exp (ϑ 1))`. -/
@[expose] def ggnNoiseMeasure (ϑ : EuclideanSpace ℝ (Fin 2)) : Measure ℝ :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (ggnDensity (ϑ 0) (exp (ϑ 1)) z))
private lemma integrable_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι) {f :
    ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  induction s using cons_induction with | empty => simp | cons a s ha ih =>
    simp_rw [sum_cons]; exact ((hf a (mem_cons_self a s)).add (ih fun i hi ↦ hf i (mem_cons_of_mem
      hi)))
private lemma integral_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι) {f : ι
    → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) : (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω
    ∂μ := by
  induction s using cons_induction with | empty => simp | cons a s ha ih =>
    have hs := (integrable_sum s fun i hi ↦ hf i (mem_cons_of_mem hi)); have h1 : ((fun ω ↦ ∑ i ∈
      cons a s ha, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω) := (funext fun _ ↦ sum_cons _); rw [h1,
      sum_cons, integral_add (hf a (mem_cons_self a s)) hs, ih fun i hi ↦ hf i (mem_cons_of_mem
      hi)]
/-- If each coordinate `Z(·, i)` has law `ggnNoiseMeasure ϑ` for $\vartheta \in \Theta_0$, then
`fun ω ↦ ∑ i, (2 + |Z ω i|) ^ 3` is integrable and its expectation is at most $n M_0$. -/
theorem ggn_cubic_envelope_integral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} (hβ₀
    : 1 ≤ β₀) (hϑ : ϑ ∈ ggnParamBox β₀ β₁ η₀ η₁) (Z : Ω → Fin n → ℝ) (hZm : ∀ i, Measurable (fun ω
    ↦ Z ω i)) (hZl : ∀ i, Measure.map (fun ω ↦ Z ω i) μ = ggnNoiseMeasure ϑ) : Integrable (fun ω ↦
    ∑ i : Fin n, (2 + |Z ω i|) ^ 3) μ ∧ (∫ ω, (∑ i : Fin n, (2 + |Z ω i|) ^ 3) ∂μ) ≤ (n : ℝ) *
    ggnUniformCubicMoment β₀ β₁ η₀ η₁ := by
  have hβ0 : (0 < ϑ 0) := ((by linarith [hϑ.1])); let f (z : ℝ) := (ggnDensity (ϑ 0) (exp (ϑ 1))
    z); let g (z : ℝ) := ((2 + |z|) ^ 3); have hf_pos (z : ℝ) : (0 ≤ f z) := ((ggnDensity_pos hβ0
    (exp_pos _) z).le); have hf_meas : (Measurable (fun z : ℝ ↦ ENNReal.ofReal (f
    z))) := ((cont_ggnDensity hβ0).measurable.ennreal_ofReal); have hg_cont : (Continuous
    g) := ((continuous_const.add continuous_abs).pow 3); have hint_wd : (Integrable g
    (ggnNoiseMeasure ϑ)) := ((by
    rw [ggnNoiseMeasure, integrable_withDensity_iff hf_meas (Eventually.of_forall fun _ ↦
    ENNReal.ofReal_lt_top)]; refine ((integrable_cubic_mul_ggnDensity hβ₀ hϑ).congr
    (Eventually.of_forall fun z ↦ ?_)); dsimp only [f, g]; rw [ENNReal.toReal_ofReal (hf_pos z)]));
    have hint_coord (i : Fin n) : (Integrable (fun ω ↦ g (Z ω i)) μ) := ((integrable_map_measure
    hg_cont.aestronglyMeasurable (hZm i).aemeasurable).mp (by rwa [hZl i])); have hint_le (i : Fin
    n) : ((∫ ω, g (Z ω i) ∂μ) ≤ ggnUniformCubicMoment β₀ β₁ η₀ η₁) := ((by
    refine ((?_ : (∫ ω, g (Z ω i) ∂μ) = ∫ z : ℝ, g z * f z).le.trans (ggnDensity_cubic_moment_le
    hβ₀ hϑ)); rw [← integral_map (hZm i).aemeasurable hg_cont.aestronglyMeasurable, hZl i,
    ggnNoiseMeasure, integral_withDensity_eq_integral_toReal_smul hf_meas (Eventually.of_forall fun
    _ ↦ ENNReal.ofReal_lt_top)]; refine (integral_congr_ae (Eventually.of_forall fun z ↦ ?_));
    dsimp only [f, g]; rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_pos z), mul_comm]));
    refine (⟨integrable_sum _ fun i _ ↦ hint_coord i, ?_⟩); rw [integral_sum _ fun i _ ↦ hint_coord
    i]; refine ((sum_le_sum fun i _ ↦ hint_le i).trans_eq ?_); rw [sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
/-- Concrete posterior sensitivity constant $L_{\mathrm{post}} = C_0 M_0 / \ln 2$ on $\Theta_0$. -/
@[expose] def ggnPosteriorSensitivityConst (β₀ β₁ η₀ η₁ : ℝ) : ℝ :=
  ggnEnvelopeConst η₀ η₁ * ggnUniformCubicMoment β₀ β₁ η₀ η₁ / log 2
theorem ggnPosteriorSensitivityConst_nonneg (hβ₀ : 1 ≤ β₀) (hβl : β₀ ≤ β₁) (η₀ η₁ : ℝ) : 0 ≤
    ggnPosteriorSensitivityConst β₀ β₁ η₀ η₁ := by
  rw [ggnPosteriorSensitivityConst]; have := (ggnEnvelopeConst_pos η₀ η₁); have := (log_pos
    one_lt_two); have := (ggnUniformCubicMoment_nonneg hβ₀ hβl η₀ η₁); positivity
/-- **Lemma 1, Part 2 (`\label{lem:ggnreg}`, `\label{eq:sens}`: Uniform posterior sensitivity)**. -/
theorem ggn_expectedPosLogMismatch_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} (hn :
    0 < n) (hβ₀ : 1 ≤ β₀) (hβ₁ : β₁ ≤ 2) (hϑ : ϑ ∈ ggnParamBox β₀ β₁ η₀ η₁) (hϑ' : ϑ' ∈ ggnParamBox
    β₀ β₁ η₀ η₁) (Z R : Ω → Fin n → ℝ) (hZm : ∀ i, Measurable (fun ω ↦ Z ω i)) (hZl : ∀ i,
    Measure.map (fun ω ↦ Z ω i) μ = ggnNoiseMeasure ϑ) (hR0 : ∀ ω i, 0 ≤ R ω i) (hRb : ∀ ω i, R ω i
    ≤ 1 + |Z ω i|) : (∫ ω, ggnCondPosLogMismatch n ϑ ϑ' (R ω) ∂μ) / (n : ℝ) ≤
    ggnPosteriorSensitivityConst β₀ β₁ η₀ η₁ * ‖ϑ - ϑ'‖ := by
  have hn_pos : ((0 : ℝ) < (n : ℝ)) := (Nat.cast_pos.mpr hn); have hβ0 : (0 < ϑ
    0) := ((by linarith [hϑ.1])); have hln2 := (log_pos one_lt_two);
    have hC0 := (ggnEnvelopeConst_pos η₀ η₁); rcases (ggn_cubic_envelope_integral_le μ hβ₀ hϑ Z hZm
    hZl) with ⟨hint_Z, hZ_le⟩; have hint_le := (integral_mono_of_nonneg (Eventually.of_forall fun ω
    ↦ ggnCondPosLogMismatch_nonneg hβ0 (R ω)) (hint_Z.const_mul ((ggnEnvelopeConst η₀ η₁ / log 2) *
    ‖ϑ - ϑ'‖)) (Eventually.of_forall fun ω ↦ condMismatch_bpsk_le hβ₀ hβ₁ hϑ hϑ' (hR0 ω) (hRb ω)));
    rw [integral_const_mul] at hint_le; rw [div_le_iff₀ hn_pos]; exact ((hint_le.trans
    (mul_le_mul_of_nonneg_left hZ_le (by positivity))).trans_eq
    (by rw [ggnPosteriorSensitivityConst]; ring))
/-- **Lemma 1 existential summary (`\label{lem:ggnreg}`, `main_arXiv_v2.tex:505–510`)**. -/
theorem exists_ggn_posteriorSensitivity {β₀ β₁ η₀ η₁ : ℝ} (hβ₀ : 1 ≤ β₀) (hβl : β₀ ≤ β₁) (hβ₁ : β₁
    ≤ 2) : (∀ (n : ℕ), ∀ ϑ ∈ ggnParamBox β₀ β₁ η₀ η₁, ∀ (r : Fin n → ℝ) (e : Fin n → Bool), 0 <
    ggnBlockPosterior n ϑ r e) ∧ ∃ L_post ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n
    : ℕ}, 0 < n → ∀ {ϑ ϑ' : EuclideanSpace ℝ (Fin 2)}, ϑ ∈ ggnParamBox β₀ β₁ η₀ η₁ → ϑ' ∈
    ggnParamBox β₀ β₁ η₀ η₁ → ∀ (Z R : Ω → Fin n → ℝ), (∀ i, Measurable (fun ω ↦ Z ω i)) → (∀ i,
    Measure.map (fun ω ↦ Z ω i) μ = ggnNoiseMeasure ϑ) → (∀ ω i, 0 ≤ R ω i) → (∀ ω i, R ω i ≤ 1 +
    |Z ω i|) → (∫ ω, ggnCondPosLogMismatch n ϑ ϑ' (R ω) ∂μ) / (n : ℝ) ≤ L_post * ‖ϑ - ϑ'‖ := ⟨fun _
    _ hϑ r e ↦ ggnBlockPosterior_pos (by linarith [hϑ.1]) r e, ggnPosteriorSensitivityConst β₀ β₁
    η₀ η₁, ggnPosteriorSensitivityConst_nonneg hβ₀ hβl η₀ η₁, fun μ _ hn _ _ hϑ hϑ' Z R hZm hZl hR0
    hRb ↦ ggn_expectedPosLogMismatch_le μ hn hβ₀ hβ₁ hϑ hϑ' Z R hZm hZl hR0 hRb⟩

/-! ### 4. Uniform exponential-moment, second-moment, and Chebyshev bounds for $Z_\vartheta$ -/
/-- Exponential moment identity $\sum_e p(e) \, 2^{t (-\log_2 p(e))} = \sum_e p(e)^{1 - t}$
(`main_arXiv_v2.tex:530–535`). -/
theorem binarySelfInfo_exp_moment_eq {p : Bool → ℝ} (hp : ∀ e, 0 < p e) (t : ℝ) : (∑ e : Bool, p e
    * (2 : ℝ) ^ (t * selfInfo 2 p e)) = ∑ e : Bool, (p e) ^ (1 - t) := by
  refine (sum_congr rfl fun e _ ↦ ?_); have hpe := (hp e); rw [selfInfo_def, mul_neg, rpow_neg
    zero_le_two, mul_comm t, rpow_mul zero_le_two, rpow_logb zero_lt_two (by norm_num) hpe, ←
    rpow_neg hpe.le]
  conv_lhs => enter [1]; rw [← rpow_one (p e)]
  rw [← rpow_add hpe, sub_eq_add_neg]
private lemma rpow_one_sub_le {u t : ℝ} (hu : 0 < u) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : u ^ (1 - t) ≤ (1
    - t) * u + t := by
  let L := (log u); have h1 := (add_one_le_exp (t * L)); have h2 := (add_one_le_exp ((t - 1) * L));
    have hlin : ((1 : ℝ) ≤ (1 - t) * exp (t * L) + t * exp ((t - 1) * L)) := ((by
    have : ((1 : ℝ) = (1 - t) * (t * L + 1) + t * ((t - 1) * L + 1)) := ((by ring)); nlinarith));
    have hmul := (mul_le_mul_of_nonneg_left hlin (exp_pos ((1 - t) * L)).le); rw [mul_one, show exp
    ((1 - t) * L) * ((1 - t) * exp (t * L) + t * exp ((t - 1) * L)) = (1 - t) * (exp ((1 - t) * L)
    * exp (t * L)) + t * (exp ((1 - t) * L) * exp ((t - 1) * L)) by ring, ← exp_add, ← exp_add,
    show (1 - t) * L + t * L = L by ring, show (1 - t) * L + (t - 1) * L = 0 by ring, exp_zero,
    mul_one, exp_log hu, show (1 - t) * L = L * (1 - t) by ring, ← rpow_def_of_pos hu (1 -
    t)] at hmul; exact (hmul)
/-- **Uniform binary self-information exponential-moment bound (`main_arXiv_v2.tex:531–534`)**. -/
theorem binarySelfInfo_exp_moment_le_two_rpow {p : Bool → ℝ} (hp : ∀ e, 0 < p e) (hsum : (∑ e :
    Bool, p e) = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (∑ e : Bool, p e * (2 : ℝ) ^ (t *
    selfInfo 2 p e)) ≤ (2 : ℝ) ^ t := by
  rw [binarySelfInfo_exp_moment_eq hp t]; have hpt (e : Bool) : ((p e) ^ (1 - t) ≤ (2 : ℝ) ^ t *
    ((1 - t) * p e + t / 2)) := ((by
    have hpe := (hp e); have hle := (rpow_one_sub_le (by positivity : 0 < 2 * p e) ht0 ht1);
    rw [mul_rpow zero_le_two hpe.le] at hle; have h2prod : ((2 : ℝ) ^ t * (2 : ℝ) ^ (1 - t) =
    2) := ((by rw [← rpow_add zero_lt_two, add_sub_cancel, rpow_one]));
    have hmul := (mul_le_mul_of_nonneg_left hle (rpow_nonneg zero_le_two t)); rw [← mul_assoc,
    h2prod] at hmul; linarith)); refine ((sum_le_sum fun e _ ↦ hpt e).trans_eq ?_); rw [show (∑ e :
    Bool, (2 : ℝ) ^ t * ((1 - t) * p e + t / 2)) = (2 : ℝ) ^ t * ((1 - t) * (∑ e : Bool, p e) + t)
    by simp only [Fintype.sum_bool]; ring, hsum]; ring
private lemma sq_le_rpow_half {z : ℝ} (hz : 0 ≤ z) : z ^ 2 ≤ (16 / (log 2) ^ 2) * (2 : ℝ) ^ ((1 / 2
    : ℝ) * z) := by
  have hln2 : (0 < log 2) := (log_pos one_lt_two); let x := ((log 2 / 4) * z); have hx_nonneg : (0
    ≤ x) := ((by positivity)); have h1 : (x ≤ exp x) := ((le_add_of_nonneg_right zero_le_one).trans
    (add_one_le_exp x)); have hsq : (x ^ 2 ≤ (exp x) ^
    2) := ((by simpa only [sq] using mul_self_le_mul_self hx_nonneg h1)); have hexp2 : ((exp x) ^ 2
    = (2 : ℝ) ^ ((1 / 2 : ℝ) * z)) := ((by
    rw [sq, ← exp_add, rpow_def_of_pos zero_lt_two]; congr 1; simp only [x]; ring));
    rw [hexp2] at hsq; have hx_sq : (x ^ 2 = ((log 2) ^ 2 / 16) * z ^
    2) := ((by simp only [x]; ring)); rw [hx_sq, div_mul_eq_mul_div, div_le_iff₀
    (by norm_num)] at hsq; rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos hln2)]; linarith
/-- Uniform second-moment bound $V_{\mathrm{ggn}} = 16 \sqrt{2} / (\ln 2)^2 > 0$. -/
@[expose] def ggnSelfInfoSecondMomentBound : ℝ := 16 * sqrt 2 / (log 2) ^ 2
theorem ggnSelfInfoSecondMomentBound_pos : 0 < ggnSelfInfoSecondMomentBound := by
  rw [ggnSelfInfoSecondMomentBound]; have := (log_pos one_lt_two); positivity
private lemma binarySelfInfo_nonneg {p : Bool → ℝ} (hp : ∀ e, 0 < p e) (hsum : (∑ e : Bool, p e) =
    1) (e : Bool) : 0 ≤ selfInfo 2 p e := by
  rw [selfInfo_def, neg_nonneg]; refine (logb_nonpos one_lt_two (hp e).le ?_); have := (hp false);
    have := (hp true); rw [Fintype.sum_bool] at hsum; cases e <;> linarith
/-- **Uniform binary self-information second-moment bound (`main_arXiv_v2.tex:535`)**. -/
theorem binarySelfInfo_sq_sum_le {p : Bool → ℝ} (hp : ∀ e, 0 < p e) (hsum : (∑ e : Bool, p e) = 1)
    : (∑ e : Bool, p e * (selfInfo 2 p e) ^ 2) ≤ ggnSelfInfoSecondMomentBound := by
  have hln2 : (0 < log 2) := (log_pos one_lt_two); have h1 : ((∑ e : Bool, p e * (selfInfo 2 p e) ^
    2) ≤ (16 / (log 2) ^ 2) * ∑ e : Bool, p e * (2 : ℝ) ^ ((1 / 2 : ℝ) * selfInfo 2 p
    e)) := ((sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (sq_le_rpow_half (binarySelfInfo_nonneg
    hp hsum e)) (hp e).le).trans_eq (by rw [mul_sum]; exact sum_congr rfl fun e _ ↦ by ring));
    have h2 := (mul_le_mul_of_nonneg_left (binarySelfInfo_exp_moment_le_two_rpow (t := 1 / 2) hp
    hsum (by norm_num) (by norm_num)) (by positivity : 0 ≤ 16 / (log 2) ^ 2)); exact ((h1.trans
    h2).trans_eq (by rw [ggnSelfInfoSecondMomentBound, ← sqrt_eq_rpow, div_mul_eq_mul_div]))
/-- Specialization of `binarySelfInfo_sq_sum_le` to $p_\vartheta(\cdot \mid r)$. -/
theorem ggnParamPosterior_selfInfo_sq_sum_le (hβ : 0 < ϑ 0) (r : ℝ) : (∑ e : Bool,
    ggnParamPosterior ϑ r e * (selfInfo 2 (ggnParamPosterior ϑ r) e) ^ 2) ≤
    ggnSelfInfoSecondMomentBound := binarySelfInfo_sq_sum_le (ggnBpskPosterior_pos hβ (exp_pos _)
    r) (sum_ggnBpskPosterior_eq_one hβ (exp_pos _) r)
/-- Chebyshev upper-tail bound $V / (n \epsilon^2)$ (`main_arXiv_v2.tex:535–541`). -/
@[expose] def ggnChebyshevTailBound (V : ℝ) (n : ℕ) (ε : ℝ) : ℝ := V / ((n : ℝ) * ε ^ 2)
/-- **Uniform Chebyshev self-information upper-tail concentration
(`main_arXiv_v2.tex:535–541`)**. -/
theorem chebyshev_selfInfo_upper_tail_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {n : ℕ} (hn : 0 < n) {h_bar ε μ_J V : ℝ} (hε : 0 < ε) (hmean : μ_J ≤ (n :
    ℝ) * h_bar) {J_n : Ω → ℝ} (hint : Integrable (fun ω ↦ (J_n ω - μ_J) ^ 2) μ) (hvar : (∫ ω, (J_n
    ω - μ_J) ^ 2 ∂μ) ≤ (n : ℝ) * V) : μ.real {ω | (n : ℝ) * (h_bar + ε) < J_n ω} ≤
    ggnChebyshevTailBound V n ε := by
  have hn_pos : ((0 : ℝ) < (n : ℝ)) := (Nat.cast_pos.mpr hn); have hne_pos : (0 < (n : ℝ) *
    ε) := (mul_pos hn_pos hε)
  have hsub : {ω | (n : ℝ) * (h_bar + ε) < J_n ω} ⊆ {ω | ((n : ℝ) * ε) ^ 2 < (J_n ω - μ_J) ^ 2} :=
    fun ω (hω : (n : ℝ) * (h_bar + ε) < J_n ω) ↦ by
      have hdiff : ((n : ℝ) * ε < J_n ω - μ_J) := ((by linarith)); change (((n : ℝ) * ε) ^ 2 < (J_n
        ω - μ_J) ^ 2); simpa only [sq] using (mul_self_lt_mul_self hne_pos.le hdiff)
  refine ((measureReal_mono hsub).trans ((measureReal_gt_le_integral_div (fun _ ↦ sq_nonneg _) hint
    (sq_pos_of_pos hne_pos)).trans ((div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans_eq ?_)));
    rw [ggnChebyshevTailBound, mul_pow, sq (n : ℝ), mul_assoc, mul_div_mul_left V ((n : ℝ) * ε ^ 2)
    hn_pos.ne']
/-- The Chebyshev tail bound $V / (n \epsilon^2)$ converges to `0` as $n \to \infty$. -/
theorem tendsto_ggnChebyshevTailBound_zero (V ε : ℝ) : Tendsto (fun n : ℕ ↦ ggnChebyshevTailBound V
    n ε) atTop (nhds 0) := by
  have h1 : (Tendsto (fun n : ℕ ↦ (V / ε ^ 2) * ((n : ℝ)⁻¹)) atTop (nhds ((V / ε ^ 2) *
    0))) := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (V / ε ^ 2));
    rw [mul_zero] at h1; exact (h1.congr fun n ↦ (by rw [ggnChebyshevTailBound]; ring))
private lemma tendsto_avgTail_zero (V ε : ℝ) (B : ℕ → ℕ) (hB : ∀ n, 0 < B n) (tP : ℕ → ℕ → ℝ)
    (hnonneg : ∀ n, ∀ b ∈ range (B n), 0 ≤ tP n b) (hle : ∀ᶠ n in atTop, ∀ b ∈ range (B n), tP n b
    ≤ ggnChebyshevTailBound V n ε) : Tendsto (fun n ↦ timeAvgTailProb (B n) (tP n)) atTop (nhds 0)
    := by
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_ggnChebyshevTailBound_zero V ε) (Eventually.of_forall fun n ↦ div_nonneg (sum_nonneg
    (hnonneg n)) (Nat.cast_nonneg _)) ?_); filter_upwards [hle] with n hlen;
    rw [timeAvgTailProb_def, div_le_iff₀ (Nat.cast_pos.mpr (hB n))]; refine ((sum_le_sum
    hlen).trans_eq ?_); rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-! ### 5. Corollary 3 (`\label{cor:ggrel}`: Reliability under Generalized-Gaussian Drift) -/
/-- Additivity of block self-information across coordinates for `ggnBlockPosterior`. -/
theorem selfInfo_ggnBlockPosterior {n : ℕ} (hβ : 0 < ϑ 0) (r : Fin n → ℝ) (e : Fin n → Bool) :
    selfInfo 2 (ggnBlockPosterior n ϑ r) e = ∑ i : Fin n, selfInfo 2 (ggnParamPosterior ϑ (r i)) (e
    i) := by
  simp only [selfInfo_def, logb, ggnBlockPosterior]; rw [log_prod fun i _ ↦ (ggnParamPosterior_pos
    hβ (r i) (e i)).ne', sum_div, ← sum_neg_distrib]
/-- Single-symbol conditional self-information mean $h_\vartheta(r)$ (`main_arXiv_v2.tex:530`). -/
@[expose] def ggnCondSelfInfoMean (ϑ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  ∑ e : Bool, ggnParamPosterior ϑ r e * selfInfo 2 (ggnParamPosterior ϑ r) e
/-- Conditional self-information upper-tail probability given block observation `r`. -/
@[expose] def ggnCondSelfInfoTail (n : ℕ) (ϑ : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (r : Fin n → ℝ) : ℝ := ∑ e : Fin n → Bool,
  ggnBlockPosterior n ϑ r e * (if (n : ℝ) * t < selfInfo 2 (ggnBlockPosterior n ϑ r) e then
    (1 : ℝ) else 0)
theorem ggnCondSelfInfoTail_nonneg {n : ℕ} (hβ : 0 < ϑ 0) (t : ℝ) (r : Fin n → ℝ) : 0 ≤
    ggnCondSelfInfoTail n ϑ t r := sum_nonneg fun e _ ↦ mul_nonneg (ggnBlockPosterior_nonneg hβ r
    e) (by split_ifs <;> norm_num)
private lemma condMean_bds (hβ : 0 < ϑ 0) (r : ℝ) : 0 ≤ ggnCondSelfInfoMean ϑ r ∧
    ggnCondSelfInfoMean ϑ r ≤ 1 + ggnSelfInfoSecondMomentBound := by
  have hp_pos := (fun e ↦ ggnParamPosterior_pos hβ r e); have hsum : ((∑ a : Bool,
    ggnParamPosterior ϑ r a) = 1) := (sum_ggnBpskPosterior_eq_one hβ (exp_pos (ϑ 1)) r);
    refine (⟨sum_nonneg fun e _ ↦ mul_nonneg (hp_pos e).le (binarySelfInfo_nonneg hp_pos hsum e),
    ?_⟩); have hle : (ggnCondSelfInfoMean ϑ r ≤ ∑ e : Bool, ggnParamPosterior ϑ r e * (1 +
    (selfInfo 2 (ggnParamPosterior ϑ r) e) ^ 2)) := (sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (selfInfo 2 (ggnParamPosterior ϑ r) e - 1 / 2)]) (hp_pos e).le);
    simp_rw [mul_add, mul_one, sum_add_distrib] at hle;
    linarith [(ggnParamPosterior_selfInfo_sq_sum_le hβ r)]
private lemma cont_paramPost (hβ : 0 < ϑ 0) (e : Bool) : Continuous (fun r : ℝ ↦ ggnParamPosterior
    ϑ r e) := by
  have hd : (Continuous (ggnDensity (ϑ 0) (exp (ϑ 1)))) := (cont_ggnDensity hβ);
    have h0 : (Continuous fun r ↦ ggnDensity (ϑ 0) (exp (ϑ 1)) |r - 1|) := (hd.comp
    (continuous_id.sub continuous_const).abs); have h1 : (Continuous fun r ↦ ggnDensity (ϑ 0) (exp
    (ϑ 1)) (r + 1)) := (hd.comp (continuous_id.add continuous_const)); have hden (r :
    ℝ) : (ggnDensity (ϑ 0) (exp (ϑ 1)) |r - 1| + ggnDensity (ϑ 0) (exp (ϑ 1)) (r + 1) ≠
    0) := ((add_pos (ggnDensity_pos hβ (exp_pos _) _) (ggnDensity_pos hβ (exp_pos _) _)).ne');
    cases e <;> [exact h0.div (h0.add h1) hden; exact h1.div (h0.add h1) hden]
private lemma meas_paramPost {Ω : Type*} [MeasurableSpace Ω] {ϑ : Ω → EuclideanSpace ℝ (Fin 2)} {r
    : Ω → ℝ} (hϑ : Measurable ϑ) (hr : Measurable r) (hβ : ∀ ω, 0 < ϑ ω 0) (hr0 : ∀ ω, 0 ≤ r ω) (e
    : Bool) : Measurable (fun ω ↦ ggnParamPosterior (ϑ ω) (r ω) e) := by
  have h0 : (Measurable (fun ω ↦ ϑ ω 0)) := ((PiLp.continuous_apply 2 _ 0).measurable.comp hϑ);
    have h1 : (Measurable (fun ω ↦ ϑ ω 1)) := ((PiLp.continuous_apply 2 _ 1).measurable.comp hϑ);
    have hlo : (Measurable (fun ω ↦ ggnParamLogOdds (ϑ ω) (r ω))) := ((by
    simp_rw [ggnParamLogOdds_eq]; exact (h0.mul h1).neg.exp.mul (((hr.add measurable_const).pow
    h0).sub ((continuous_abs.measurable.comp (hr.sub measurable_const)).pow h0)))); cases e; {
    rw [show (fun ω ↦ ggnParamPosterior (ϑ ω) (r ω) false) = fun ω ↦ 1 / (1 + exp (-ggnParamLogOdds
    (ϑ ω) (r ω))) from funext fun ω ↦ ggnBpskPosterior_false_eq_logistic (hβ ω) (exp_pos _) (hr0
    ω)]; exact (measurable_const.div (measurable_const.add hlo.neg.exp)) }; {
    rw [show (fun ω ↦ ggnParamPosterior (ϑ ω) (r ω) true) = fun ω ↦ 1 / (1 + exp (ggnParamLogOdds
    (ϑ ω) (r ω))) from funext fun ω ↦ ggnBpskPosterior_true_eq_logistic (hβ ω) (exp_pos _) (hr0
    ω)]; exact (measurable_const.div (measurable_const.add hlo.exp)) }
private lemma prod_sum_sq_eq {n : ℕ} {p : Fin n → Bool → ℝ} (hp : ∀ k, (∑ a : Bool, p k a) = 1) (f
    : Fin n → Bool → ℝ) : (∑ e : Fin n → Bool, (∏ k : Fin n, p k (e k)) * (∑ i : Fin n, f i (e i))
    ^ 2) = ∑ i : Fin n, ∑ j : Fin n, (if i = j then ∑ a : Bool, p i a * (f i a) ^ 2 else (∑ a :
    Bool, p i a * f i a) * (∑ a : Bool, p j a * f j a)) := by
  have hpair (i j : Fin n) : ((∑ e : Fin n → Bool, (∏ k : Fin n, p k (e k)) * (f i (e i) * f j (e
    j))) = if i = j then ∑ a : Bool, p i a * (f i a) ^ 2 else (∑ a : Bool, p i a * f i a) * (∑ a :
    Bool, p j a * f j a)) := ((by
    let g (k : Fin n) (a : Bool) := (p k a * (if k = i then f i a else 1) * (if k = j then f j a
    else 1)); have hrew (e : Fin n → Bool) : ((∏ k : Fin n, p k (e k)) * (f i (e i) * f j (e j)) =
    ∏ k : Fin n, g k (e k)) := ((by
    dsimp only [g]; simp_rw [prod_mul_distrib, prod_ite_eq' univ, mem_univ, ite_true, mul_assoc]));
    simp_rw [hrew]; rw [← Fintype.prod_sum g]; dsimp only [g]; split_ifs with hij
    · subst hij
      rw [prod_eq_single i (fun k _ hk ↦ by simp only [hk, ↓reduceIte, mul_one, hp k]) (by simp)]
      simp [← sq, mul_assoc]
    · have hi : (∑ a, p i a * f i a) = ∏ k : Fin n, if k = i then ∑ a, p i a * f i a else 1 := by
        simp
      have hj : (∑ a, p j a * f j a) = ∏ k : Fin n, if k = j then ∑ a, p j a * f j a else 1 := by
        simp
      rw [hi, hj, ← prod_mul_distrib]
      refine prod_congr rfl fun k _ ↦ ?_
      by_cases hki : k = i <;> by_cases hkj : k = j
      · exact (hij (hki.symm.trans hkj)).elim
      · subst hki; simp [hkj]
      · subst hkj; simp [hki]
      · simp only [hki, hkj, ↓reduceIte, mul_one, hp k])); have
    hexp (e : Fin n → Bool) : ((∏ k : Fin n, p k (e k)) * (∑ i : Fin n, f i (e i)) ^ 2 = ∑ i : Fin
    n, ∑ j : Fin n, (∏ k : Fin n, p k (e k)) * (f i (e i) * f j (e j))) := ((by
    rw [sq, sum_mul, mul_sum]; exact (sum_congr rfl fun i _ ↦ (by rw [mul_sum, mul_sum]))));
    simp_rw [hexp, ← hpair]; rw [sum_comm]; exact (sum_congr rfl fun _ _ ↦ sum_comm)
private lemma sum_sub_sq {p u : Bool → ℝ} (hp : (∑ a : Bool, p a) = 1) (c : ℝ) : (∑ a : Bool, p a *
    (u a - c) ^ 2) = (∑ a : Bool, p a * (u a) ^ 2) - 2 * c * (∑ a : Bool, p a * u a) + c ^ 2 := by
  simp only [Fintype.sum_bool] at hp ⊢; linear_combination (c ^ 2) * hp
private lemma sum_sub {p u : Bool → ℝ} (hp : (∑ a : Bool, p a) = 1) (c : ℝ) : (∑ a : Bool, p a * (u
    a - c)) = (∑ a : Bool, p a * u a) - c := by
  simp only [Fintype.sum_bool] at hp ⊢; linear_combination -c * hp
/-- Expected self-information upper-tail probability in a block under matched parameter `ϑ`. -/
@[expose] def ggnBlockTailProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ)
    (ϑ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (R_b : Ω → Fin n → ℝ) : ℝ :=
  ∫ ω, ggnCondSelfInfoTail n ϑ t (R_b ω) ∂μ
theorem ggnBlockTailProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} (hβ : 0 < ϑ
    0) (t : ℝ) (R_b : Ω → Fin n → ℝ) : 0 ≤ ggnBlockTailProb μ n ϑ t R_b := integral_nonneg fun ω ↦
    ggnCondSelfInfoTail_nonneg hβ t (R_b ω)
/-- **Chebyshev upper-tail bound on `ggnBlockTailProb` (`main_arXiv_v2.tex:530–541`)**. -/
theorem ggnBlockTailProb_le_chebyshev {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (hβ : 0 < ϑ 0) {h_bar ε : ℝ} (hε : 0 < ε) (R_b :
    Ω → Fin n → ℝ) (hRm : ∀ i, Measurable (fun ω ↦ R_b ω i)) (hRi : Pairwise fun i j ↦ IndepFun
    (fun ω ↦ R_b ω i) (fun ω ↦ R_b ω j) μ) (hmean : ∀ i : Fin n, (∫ ω, ggnCondSelfInfoMean ϑ (R_b ω
    i) ∂μ) ≤ h_bar) : ggnBlockTailProb μ n ϑ (h_bar + ε) R_b ≤ ggnChebyshevTailBound
    ggnSelfInfoSecondMomentBound n ε := by
  have hn_pos : ((0 : ℝ) < (n : ℝ)) := (Nat.cast_pos.mpr hn); have hne_pos : (0 < (n : ℝ) *
    ε) := (mul_pos hn_pos hε); let P (r : ℝ) := (ggnParamPosterior ϑ r); let u (r : ℝ) (a :
    Bool) := (selfInfo 2 (P r) a); let h (i : Fin n) := (∫ ω, ggnCondSelfInfoMean ϑ (R_b ω i) ∂μ);
    let m (i : Fin n) (ω : Ω) := (ggnCondSelfInfoMean ϑ (R_b ω i)); let s (i : Fin n) (ω : Ω) := (∑
    a : Bool, P (R_b ω i) a * (u (R_b ω i) a) ^ 2); let M (i : Fin n) (ω : Ω) := (m i ω - h i); let
    F (i j : Fin n) (ω : Ω) := (if i = j then s i ω - 2 * h i * m i ω + (h i) ^ 2 else M i ω * M j
    ω); have hsum_h : ((∑ i : Fin n, h i) ≤ (n : ℝ) * h_bar) := ((sum_le_sum fun i _ ↦ hmean
    i).trans_eq (by simp)); have hu_cont (a : Bool) : Continuous (fun r : ℝ ↦ u r a) := ((by
    simp_rw [u, selfInfo_def, logb]; exact (((cont_paramPost hβ a).log fun r ↦
      (ggnParamPosterior_pos hβ r a).ne').div_const _).neg));
    have hm_cont : (Continuous (ggnCondSelfInfoMean ϑ)) := ((by
    unfold ggnCondSelfInfoMean; simp_rw [Fintype.sum_bool]; exact (((cont_paramPost hβ true).mul
    (hu_cont true)).add ((cont_paramPost hβ false).mul (hu_cont false)))));
    have hs_cont : (Continuous (fun r : ℝ ↦ ∑ a : Bool, P r a * (u r a) ^ 2)) := ((by
    simp_rw [Fintype.sum_bool]; exact (((cont_paramPost hβ true).mul ((hu_cont true).pow 2)).add
    ((cont_paramPost hβ false).mul ((hu_cont false).pow 2))))); have hint_bdd {g : ℝ → ℝ} {C : ℝ}
    (hg : Continuous g) (h0 : ∀ r, 0 ≤ g r) (hC : ∀ r, g r ≤ C) (i : Fin n) : (Integrable (fun ω ↦
    g (R_b ω i)) μ) := ((integrable_const C).mono' (hg.measurable.comp (hRm
    i)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [norm_of_nonneg (h0 _)]; exact hC _)); have hm_int := (hint_bdd hm_cont (fun r ↦
    (condMean_bds hβ r).1) (fun r ↦ (condMean_bds hβ
    r).2)); have hs_int := (hint_bdd hs_cont (fun _ ↦ sum_nonneg fun a _ ↦ mul_nonneg
    (ggnParamPosterior_pos hβ _ a).le (sq_nonneg _)) (ggnParamPosterior_selfInfo_sq_sum_le hβ));
    have hM_int (i : Fin n) : (Integrable (M i) μ) := ((hm_int i).sub (integrable_const _)); have
    hM_indep {i j : Fin n} (hij : i ≠ j) : (IndepFun (M i) (M j) μ) := ((hRi hij).comp (hm_cont.sub
    continuous_const).measurable (hm_cont.sub continuous_const).measurable); have hF_int (i j : Fin
    n) : (Integrable (F i j) μ) := ((by
    dsimp only [F]; split_ifs with hij; { exact (((hs_int i).sub ((hm_int i).const_mul (2 * h
    i))).add (integrable_const _)) };
    { exact ((hM_indep hij).integrable_mul (hM_int i) (hM_int j)) })); have hF_le (i j : Fin
    n) : ((∫ ω, F i j ω ∂μ) ≤ if i = j then ggnSelfInfoSecondMomentBound else 0) := ((by
    dsimp only [F]; split_ifs with hij; {
    have hsi : ((∫ ω, s i ω ∂μ) ≤ ggnSelfInfoSecondMomentBound) := ((integral_mono (hs_int i)
    (integrable_const _) fun ω ↦ ggnParamPosterior_selfInfo_sq_sum_le hβ (R_b ω i)).trans_eq
    (by simp)); have h3 : (Integrable (fun ω ↦ 2 * h i * m i ω) μ) := ((hm_int i).const_mul (2 * h
    i)); have h1 : (Integrable (fun ω ↦ s i ω - 2 * h i * m i ω) μ) := ((hs_int i).sub h3);
    rw [integral_add h1 (integrable_const _), integral_sub (hs_int i) h3, integral_const_mul,
    integral_const, probReal_univ, one_smul]; change ((∫ ω, s i ω ∂μ) - (2 * h i) * h i + (h i) ^ 2
    ≤ _); nlinarith [(sq_nonneg (h i))] }; {
    rw [(hM_indep hij).integral_fun_mul_eq_mul_integral (hM_int i).aestronglyMeasurable (hM_int
    j).aestronglyMeasurable]; dsimp only [M]; rw [integral_sub (hm_int i) (integrable_const _),
    integral_const, probReal_univ, one_smul, sub_self (h i), zero_mul] })); have hpt (ω :
    Ω) : (ggnCondSelfInfoTail n ϑ (h_bar + ε) (R_b ω) ≤ (∑ i : Fin n, ∑ j : Fin n, F i j ω) / ((n :
    ℝ) * ε) ^ 2) := ((by
    let f (i : Fin n) (a : Bool) := (u (R_b ω i) a - h i); have hp (k : Fin n) : ((∑ a : Bool, P
    (R_b ω k) a) = 1) := (sum_ggnBpskPosterior_eq_one hβ (exp_pos _) (R_b ω k));
    have htail_le : (ggnCondSelfInfoTail n ϑ (h_bar + ε) (R_b ω) ≤ (∑ e : Fin n → Bool,
    ggnBlockPosterior n ϑ (R_b ω) e * (∑ i : Fin n, f i (e i)) ^ 2) / ((n : ℝ) * ε) ^ 2) := ((by
    rw [ggnCondSelfInfoTail, sum_div]; refine (sum_le_sum fun e _ ↦ ?_); rw [mul_div_assoc];
    refine (mul_le_mul_of_nonneg_left ?_ (ggnBlockPosterior_nonneg hβ (R_b ω) e));
    split_ifs with hgt; {
    rw [le_div_iff₀ (sq_pos_of_pos hne_pos), one_mul]; rw [selfInfo_ggnBlockPosterior hβ] at hgt;
    have hdiff : ((n : ℝ) * ε < ∑ i : Fin n, f i (e
    i)) := ((by dsimp only [f, u, P]; rw [sum_sub_distrib]; linarith)); simpa only
    [sq] using ((mul_self_lt_mul_self hne_pos.le hdiff).le) };
    { exact (div_nonneg (sq_nonneg _) (sq_nonneg _)) })); refine (htail_le.trans_eq ?_); congr 1;
    change ((∑ e : Fin n → Bool, (∏ k : Fin n, P (R_b ω k) (e k)) * (∑ i : Fin n, f i (e i)) ^ 2) =
    _); rw [prod_sum_sq_eq hp f]; refine (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_);
    dsimp only [F, M, m, s, f]; split_ifs with hij; { exact (sum_sub_sq (hp i) (h i)) };
    { rw [sum_sub (hp i) (h i), sum_sub (hp j) (h j)]; rfl })); have hsum_int : (Integrable (fun ω
    ↦ ∑ i : Fin n, ∑ j : Fin n, F i j ω) μ) := (integrable_sum _ fun i _ ↦ integrable_sum _ fun j _
    ↦ hF_int i j); have hint_le := (integral_mono_of_nonneg (Eventually.of_forall fun ω ↦
    ggnCondSelfInfoTail_nonneg hβ _ (R_b ω)) (hsum_int.div_const (((n : ℝ) * ε) ^ 2))
    (Eventually.of_forall hpt)); have hI : ((∫ ω, (∑ i : Fin n, ∑ j : Fin n, F i j ω) / ((n : ℝ) *
    ε) ^ 2 ∂μ) ≤ ((n : ℝ) * ggnSelfInfoSecondMomentBound) / ((n : ℝ) * ε) ^ 2) := ((by
    rw [integral_div]; refine (div_le_div_of_nonneg_right ?_ (sq_nonneg _)); rw [integral_sum _ fun
    i _ ↦ integrable_sum _ fun j _ ↦ hF_int i j]; refine ((sum_le_sum (g := fun _ ↦
    ggnSelfInfoSecondMomentBound) fun i _ ↦ ?_).trans_eq (by simp)); rw [integral_sum _ fun j _ ↦
    hF_int i j]; exact ((sum_le_sum fun j _ ↦ hF_le i j).trans_eq (by simp))));
    exact ((hint_le.trans hI).trans_eq (by rw [ggnChebyshevTailBound]; field_simp))
/-- Expected positive log-posterior mismatch $\mathbb{E}[\Delta_{b,n}^+]$ in a block. -/
@[expose] def ggnBlockExpectedMismatch {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ)
    (ϑ : EuclideanSpace ℝ (Fin 2)) (ϑ_hat : Ω → EuclideanSpace ℝ (Fin 2))
    (R_b : Ω → Fin n → ℝ) : ℝ := ∫ ω, ggnCondPosLogMismatch n ϑ (ϑ_hat ω) (R_b ω) ∂μ
theorem ggnBlockExpectedMismatch_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} (hβ
    : 0 < ϑ 0) (ϑ_hat : Ω → EuclideanSpace ℝ (Fin 2)) (R_b : Ω → Fin n → ℝ) : 0 ≤
    ggnBlockExpectedMismatch μ n ϑ ϑ_hat R_b := integral_nonneg fun ω ↦
    ggnCondPosLogMismatch_nonneg hβ (R_b ω)
private lemma norm_sub_box_le (hϑ : ϑ ∈ ggnParamBox β₀ β₁ η₀ η₁) (hϑ' : ϑ' ∈ ggnParamBox β₀ β₁ η₀
    η₁) : ‖ϑ - ϑ'‖ ≤ (β₁ - β₀) + (η₁ - η₀) := by
  have h0 : (|ϑ 0 - ϑ' 0| ≤ β₁ - β₀) := (abs_le.mpr ⟨by linarith [hϑ.1, hϑ'.2.1], by
    linarith [hϑ.2.1, hϑ'.1]⟩); have h1 : (|ϑ 1 - ϑ' 1| ≤ η₁ - η₀) := (abs_le.mpr ⟨by
    linarith [hϑ.2.2.1, hϑ'.2.2.2], by linarith [hϑ.2.2.2, hϑ'.2.2.1]⟩); have hsq : (‖ϑ - ϑ'‖ ^ 2 ≤
    ((β₁ - β₀) + (η₁ - η₀)) ^ 2) := ((by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [PiLp.sub_apply, norm_eq_abs];
    have := (pow_le_pow_left₀ (abs_nonneg _) h0 2); have := (pow_le_pow_left₀ (abs_nonneg _) h1 2);
    have : (0 ≤ (β₁ - β₀) * (η₁ - η₀)) := (mul_nonneg (by linarith [hϑ.1, hϑ.2.1])
    (by linarith [hϑ.2.2.1, hϑ.2.2.2])); nlinarith)); exact (nonneg_le_nonneg_of_sq_le_sq
    (by linarith [hϑ.1, hϑ.2.1, hϑ.2.2.1, hϑ.2.2.2]) (by simpa only [sq] using hsq))
private lemma integrable_norm_sub_box {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (hϑ : ϑ ∈ ggnParamBox β₀ β₁ η₀ η₁) {ϑ_hat : Ω → EuclideanSpace ℝ (Fin 2)}
    (h_meas : Measurable ϑ_hat) (h_box : ∀ ω, ϑ_hat ω ∈ ggnParamBox β₀ β₁ η₀ η₁) : Integrable (fun
    ω ↦ ‖ϑ - ϑ_hat ω‖) μ := (integrable_const ((β₁ - β₀) + (η₁ - η₀))).mono' ((measurable_const.sub
    h_meas).norm).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [norm_of_nonneg (norm_nonneg _)]; exact norm_sub_box_le hϑ (h_box ω))
/-- **Block posterior sensitivity bound with random pilot parameter**. -/
theorem ggnBlockExpectedMismatch_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {n : ℕ} (hn : 0 < n) (hβ₀ : 1 ≤ β₀) (hβ₁ : β₁ ≤ 2) (hϑ : ϑ ∈ ggnParamBox β₀
    β₁ η₀ η₁) (ϑ_hat : Ω → EuclideanSpace ℝ (Fin 2)) (hϑm : Measurable ϑ_hat) (hϑb : ∀ ω, ϑ_hat ω ∈
    ggnParamBox β₀ β₁ η₀ η₁) (Z R_b : Ω → Fin n → ℝ) (hZm : ∀ i, Measurable (fun ω ↦ Z ω i)) (hZl :
    ∀ i, Measure.map (fun ω ↦ Z ω i) μ = ggnNoiseMeasure ϑ) (hR0 : ∀ ω i, 0 ≤ R_b ω i) (hRb : ∀ ω
    i, R_b ω i ≤ 1 + |Z ω i|) (h_indep : IndepFun ϑ_hat Z μ) : ggnBlockExpectedMismatch μ n ϑ ϑ_hat
    R_b / (n : ℝ) ≤ ggnPosteriorSensitivityConst β₀ β₁ η₀ η₁ * ∫ ω, ‖ϑ - ϑ_hat ω‖ ∂μ := by
  have hn_pos : ((0 : ℝ) < (n : ℝ)) := (Nat.cast_pos.mpr hn); have hβ0 : (0 < ϑ
    0) := ((by linarith [hϑ.1])); have hln2 := (log_pos one_lt_two);
    have hC0 := (ggnEnvelopeConst_pos η₀ η₁); rcases (ggn_cubic_envelope_integral_le μ hβ₀ hϑ Z hZm
    hZl) with ⟨hint_Y, hY_le⟩; let X (ω : Ω) := (‖ϑ - ϑ_hat ω‖); let Y (ω : Ω) := (∑ i : Fin n, (2
    + |Z ω i|) ^ 3); have hint_X := (integrable_norm_sub_box μ hϑ hϑm hϑb);
    have hXY_indep : (IndepFun X Y μ) := (h_indep.comp (continuous_const.sub
    continuous_id).norm.measurable (measurable_sum _ fun i _ ↦ ((measurable_const.add
    (continuous_abs.measurable.comp (measurable_pi_apply i))).pow_const 3)));
    have hint_XY : (Integrable (fun ω ↦ X ω * Y ω) μ) := (hXY_indep.integrable_mul hint_X hint_Y);
    have hint_le := (integral_mono_of_nonneg (Eventually.of_forall fun ω ↦
    ggnCondPosLogMismatch_nonneg hβ0 (R_b ω)) (hint_XY.const_mul (ggnEnvelopeConst η₀ η₁ / log 2))
    (Eventually.of_forall fun ω ↦ (condMismatch_bpsk_le hβ₀ hβ₁ hϑ (hϑb ω) (hR0 ω) (hRb
    ω)).trans_eq (by dsimp only [X, Y]; ring))); rw [integral_const_mul,
    hXY_indep.integral_fun_mul_eq_mul_integral hint_X.aestronglyMeasurable
    hint_Y.aestronglyMeasurable] at hint_le; rw [ggnBlockExpectedMismatch, div_le_iff₀ hn_pos];
    have hX0 : (0 ≤ ∫ ω, X ω ∂μ) := (integral_nonneg fun _ ↦ norm_nonneg _); exact ((hint_le.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY_le hX0) (by positivity))).trans_eq
    (by rw [ggnPosteriorSensitivityConst]; ring))
/-- Expected random-subset GRANDAB decoding-error probability $P_{e,b}$ in a block. -/
@[expose] def ggnBlockEnsembleError {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ)
    (R γ : ℝ) (ϑ : EuclideanSpace ℝ (Fin 2)) (ϑ_hat : Ω → EuclideanSpace ℝ (Fin 2))
    (R_b : Ω → Fin n → ℝ) : ℝ := ∫ ω,
  condEnsembleError (codebookSize 2 n R) (queryBudget 2 n γ)
    (ggnBlockPosterior n (ϑ_hat ω) (R_b ω)) (ggnBlockPosterior n ϑ (R_b ω)) ∂μ
theorem ggnBlockEnsembleError_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} (R γ :
    ℝ) (hβ : 0 < ϑ 0) (ϑ_hat : Ω → EuclideanSpace ℝ (Fin 2)) (R_b : Ω → Fin n → ℝ) : 0 ≤
    ggnBlockEnsembleError μ n R γ ϑ ϑ_hat R_b := integral_nonneg fun ω ↦ condEnsembleError_nonneg _
    _ _ (ggnBlockPosterior_nonneg hβ (R_b ω))
/-- **Single-block BPSK-GGN dynamic decoding-error bound**. -/
theorem ggnBlockEnsembleError_le_dynamic_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {β₀ β₁ η₀ η₁ R γ h_bar δ : ℝ} (hβ₀ : 1 ≤ β₀) (hβ₁
    : β₁ ≤ 2) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hgap : 0 < γ - h_bar - δ) (hϑ : ϑ ∈ ggnParamBox β₀ β₁ η₀
    η₁) (ϑ_hat : Ω → EuclideanSpace ℝ (Fin 2)) (hϑm : Measurable ϑ_hat) (hϑb : ∀ ω, ϑ_hat ω ∈
    ggnParamBox β₀ β₁ η₀ η₁) (Z R_b : Ω → Fin n → ℝ) (hZm : ∀ i, Measurable (fun ω ↦ Z ω i)) (hZl :
    ∀ i, Measure.map (fun ω ↦ Z ω i) μ = ggnNoiseMeasure ϑ) (hRm : ∀ i, Measurable (fun ω ↦ R_b ω
    i)) (hRn : ∀ ω i, 0 ≤ R_b ω i) (hRb : ∀ ω i, R_b ω i ≤ 1 + |Z ω i|) : ggnBlockEnsembleError μ n
    R γ ϑ ϑ_hat R_b ≤ ggnBlockTailProb μ n ϑ (h_bar + δ) R_b + ggnBlockExpectedMismatch μ n ϑ ϑ_hat
    R_b / ((n : ℝ) * (γ - h_bar - δ)) + falseAcceptCollisionBound 2 n (codebookSize 2 n R)
    (queryBudget 2 n γ) := by
  have hβ0 : (0 < ϑ 0) := ((by linarith [hϑ.1])); have hβ_hat (ω : Ω) : (0 < ϑ_hat ω
    0) := ((by linarith [(hϑb ω).1])); have hcard : (Fintype.card (Fin n → Bool) = 2 ^
    n) := ((by simp)); have hN : (2 ≤ Fintype.card (Fin n → Bool)) := ((by
    rw [hcard]; exact ((by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right zero_lt_two hn))));
    have hbp (v : Ω → EuclideanSpace ℝ (Fin 2)) (hv : Measurable v) (hv0 : ∀ ω, 0 < v ω 0) (e : Fin
    n → Bool) : (Measurable (fun ω ↦ ggnBlockPosterior n (v ω) (R_b ω) e)) := (measurable_prod _
    fun i _ ↦ meas_paramPost hv (hRm i) hv0 (fun ω ↦ hRn ω i) (e i)); have hbp0 := (hbp _
    measurable_const fun _ ↦ hβ0); have hbp1 := (hbp _ hϑm hβ_hat); let f1 (ω :
    Ω) := (ggnCondSelfInfoTail n ϑ (h_bar + δ) (R_b ω)); let f2 (ω : Ω) := (ggnCondPosLogMismatch n
    ϑ (ϑ_hat ω) (R_b ω) / ((n : ℝ) * (γ - h_bar - δ))); let c := (falseAcceptCollisionBound 2 n
    (codebookSize 2 n R) (queryBudget 2 n γ))
  have hf1_eq : f1 = fun ω ↦ ∑ e : Fin n → Bool, ggnBlockPosterior n ϑ (R_b ω) e *
      (if (n : ℝ) * (h_bar + δ) < -(log (ggnBlockPosterior n ϑ (R_b ω) e) / log 2) then
        (1 : ℝ) else 0) :=
    funext fun ω ↦ by simp only [f1, ggnCondSelfInfoTail, selfInfo_def, logb]
  have h1 : Integrable f1 μ := by
    rw [hf1_eq]
    refine (integrable_const (1 : ℝ)).mono' (measurable_sum _ fun e _ ↦ (hbp0 e).mul
      (Measurable.ite (measurableSet_lt measurable_const (((hbp0 e).log.div_const _).neg))
        measurable_const measurable_const)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ ∑ e : Fin n → Bool, ggnBlockPosterior n ϑ (R_b ω) e *
        (if (n : ℝ) * (h_bar + δ) < -(log (ggnBlockPosterior n ϑ (R_b ω) e) / log 2) then
          (1 : ℝ) else 0) :=
      sum_nonneg fun e _ ↦ mul_nonneg (ggnBlockPosterior_nonneg hβ0 (R_b ω) e)
        (by split_ifs <;> norm_num)
    rw [norm_of_nonneg hnn]
    exact (sum_le_sum fun e _ ↦ mul_le_of_le_one_right (ggnBlockPosterior_nonneg hβ0 (R_b ω) e)
      (by split_ifs <;> norm_num)).trans_eq (sum_ggnBlockPosterior_eq_one hβ0 (R_b ω))
  rcases (ggn_cubic_envelope_integral_le μ hβ₀ hϑ Z hZm hZl) with ⟨hint_Z, _⟩
  have hmis_eq : (fun ω ↦ ggnCondPosLogMismatch n ϑ (ϑ_hat ω) (R_b ω)) = fun ω ↦
      ∑ e : Fin n → Bool, ggnBlockPosterior n ϑ (R_b ω) e *
        max (log (ggnBlockPosterior n ϑ (R_b ω) e / ggnBlockPosterior n (ϑ_hat ω) (R_b ω) e) /
          log 2) 0 :=
    funext fun ω ↦ by simp only [ggnCondPosLogMismatch, posLogMismatch_def, posPart_def, logb]
  have hmis_int : Integrable (fun ω ↦ ggnCondPosLogMismatch n ϑ (ϑ_hat ω) (R_b ω)) μ := by
    rw [hmis_eq]
    refine (hint_Z.const_mul ((ggnEnvelopeConst η₀ η₁ / log 2) * ((β₁ - β₀) + (η₁ - η₀)))).mono'
      (measurable_sum _ fun e _ ↦ (hbp0 e).mul ((((hbp0 e).div (hbp1 e)).log.div_const _).max
        measurable_const)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have := ggnEnvelopeConst_pos η₀ η₁
    have := log_pos one_lt_two
    have hmis_ω : ggnCondPosLogMismatch n ϑ (ϑ_hat ω) (R_b ω) =
        ∑ e : Fin n → Bool, ggnBlockPosterior n ϑ (R_b ω) e *
          max (log (ggnBlockPosterior n ϑ (R_b ω) e / ggnBlockPosterior n (ϑ_hat ω) (R_b ω) e) /
            log 2) 0 :=
      congrFun hmis_eq ω
    have hnn : 0 ≤ ∑ e : Fin n → Bool, ggnBlockPosterior n ϑ (R_b ω) e *
        max (log (ggnBlockPosterior n ϑ (R_b ω) e / ggnBlockPosterior n (ϑ_hat ω) (R_b ω) e) /
          log 2) 0 := by
      rw [← hmis_ω]; exact ggnCondPosLogMismatch_nonneg hβ0 (R_b ω)
    rw [norm_of_nonneg hnn]
    calc (∑ e : Fin n → Bool, ggnBlockPosterior n ϑ (R_b ω) e *
          max (log (ggnBlockPosterior n ϑ (R_b ω) e / ggnBlockPosterior n (ϑ_hat ω) (R_b ω) e) /
            log 2) 0)
        = ggnCondPosLogMismatch n ϑ (ϑ_hat ω) (R_b ω) := hmis_ω.symm
      _ ≤ (ggnEnvelopeConst η₀ η₁ / log 2 * ‖ϑ - ϑ_hat ω‖) *
            ∑ i : Fin n, (2 + |Z ω i|) ^ 3 :=
          condMismatch_bpsk_le hβ₀ hβ₁ hϑ (hϑb ω) (hRn ω) (hRb ω)
      _ ≤ (ggnEnvelopeConst η₀ η₁ / log 2 * ((β₁ - β₀) + (η₁ - η₀))) *
            ∑ i : Fin n, (2 + |Z ω i|) ^ 3 := by
          gcongr; exact norm_sub_box_le hϑ (hϑb ω)
  have h2 : (Integrable f2 μ) := (hmis_int.div_const _); have h12 : (Integrable (fun ω ↦ f1 ω + f2
    ω) μ) := (h1.add h2); have h12c : (Integrable (fun ω ↦ (f1 ω + f2 ω) + c) μ) := (h12.add
    (integrable_const c))
  have hint_le := integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ condEnsembleError_nonneg _
    _ _ (ggnBlockPosterior_nonneg hβ0 (R_b ω))) h12c (Eventually.of_forall fun ω ↦ by
      simpa only [f1, f2, c, ggnCondSelfInfoTail, ggnCondPosLogMismatch,
        falseAcceptCollisionBound_def, hcard,
        Nat.cast_ofNat] using (condEnsembleError_le_dynamic_bound (a := 2) le_rfl hn hN
        (one_le_codebookSize one_le_two hR0)
        (by rw [hcard]; exact codebookSize_le_pow one_le_two hR1) hgap (ggnBlockPosterior_nonneg
        hβ0 (R_b ω)) (sum_ggnBlockPosterior_eq_one hβ0 (R_b ω)).le (ggnBlockPosterior_nonneg
        (hβ_hat ω) (R_b ω)) (sum_ggnBlockPosterior_eq_one (hβ_hat ω) (R_b ω)).le (fun e _ ↦
        ggnBlockPosterior_pos (hβ_hat ω) (R_b ω) e)))
  rw [ggnBlockEnsembleError]; rwa [integral_add h12 (integrable_const c), integral_add h1 h2,
    integral_div, integral_const, probReal_univ, one_smul] at hint_le
private lemma tendsto_avgMismatch_zero {C_est L_post : ℝ} (B q m : ℕ → ℕ) (ϑ : ℕ → ℕ →
    EuclideanSpace ℝ (Fin 2)) (eM : ℕ → ℕ → ℝ) (hnonneg : ∀ᶠ n in atTop, 0 ≤ timeAvgMismatch (B n)
    n (eM n)) (hbound : ∀ᶠ n in atTop, timeAvgMismatch (B n) n (eM n) ≤ L_post * (C_est * (m n : ℝ)
    ^ (-(1 : ℝ) / 2) + (q n : ℝ) * totalParamVariation (B n) (ϑ n) / (B n : ℝ))) (hm : Tendsto (fun
    n ↦ (m n : ℝ)) atTop atTop) (hdrift : Tendsto (fun n ↦ (q n : ℝ) * totalParamVariation (B n) (ϑ
    n) / (B n : ℝ)) atTop (nhds 0)) : Tendsto (fun n ↦ timeAvgMismatch (B n) n (eM n)) atTop (nhds
    0) := by
  have hm_rpow : Tendsto (fun n ↦ (m n : ℝ) ^ (-(1 : ℝ) / 2)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hm |>.congr fun n ↦ by
      rw [Function.comp_apply, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring]
  have hRHS : (Tendsto (fun n ↦ L_post * (C_est * (m n : ℝ) ^ (-(1 : ℝ) / 2) + (q n : ℝ) *
    totalParamVariation (B n) (ϑ n) / (B n : ℝ))) atTop (nhds
    0)) := ((by simpa using (((hm_rpow.const_mul C_est).add hdrift).const_mul L_post)));
    exact (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRHS hnonneg hbound)
/-- **Corollary 3 (`\label{cor:ggrel}`: Reliability under Generalized-Gaussian Drift)**. -/
theorem tendsto_ggn_timeAvgEnsembleError_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {β₀ β₁ η₀ η₁ C_est h_bar R γ : ℝ} (hβ₀ : 1 < β₀) (hβl : β₀ < β₁) (hβ₁
    : β₁ < 2) (hR0 : 0 ≤ R) (hγ_gt : h_bar < γ) (hγ_lt : γ
    < 1 - R) (B q m : ℕ → ℕ) (hB : ∀ n, 0 < B n) (hq : ∀ n, 0 < q n) (ϑ : ℕ → ℕ → EuclideanSpace ℝ
    (Fin 2)) (ϑ_t : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (hϑb : ∀ n b, ϑ n b ∈ ggnParamBox β₀ β₁
    η₀ η₁) (hϑ_tm : ∀ n t, Measurable (ϑ_t n t)) (hϑ_tb : ∀ n t ω, ϑ_t n t ω ∈ ggnParamBox β₀ β₁ η₀
    η₁) (Z R_obs : ∀ n : ℕ, ℕ → Ω → Fin n → ℝ) (hZm : ∀ n b i, Measurable (fun ω ↦ Z n b ω i)) (hZl
    : ∀ n b i, Measure.map (fun ω ↦ Z n b ω i) μ = ggnNoiseMeasure (ϑ n b)) (hRm : ∀ n b i,
    Measurable (fun ω ↦ R_obs n b ω i)) (hRn : ∀ n b ω i, 0 ≤ R_obs n b ω i) (hRb : ∀ n b ω i,
    R_obs n b ω i ≤ 1 + |Z n b ω i|) (hRi : ∀ n b, Pairwise fun i j ↦ IndepFun (fun ω ↦ R_obs n b ω
    i) (fun ω ↦ R_obs n b ω j) μ) (hmean : ∀ n b i, (∫ ω, ggnCondSelfInfoMean (ϑ n b) (R_obs n b ω
    i) ∂μ) ≤ h_bar) (h_pind : ∀ n t b, IndepFun (ϑ_t n t) (Z n b) μ) (hrootm : ∀ᶠ n in atTop, ∀ t ∈
    refreshBlockFinset (B n) (q n), (∫ ω, ‖ϑ n t - ϑ_t n t ω‖ ∂μ) ≤ C_est * (m n : ℝ) ^ (-(1 : ℝ) /
    2)) (hm : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop) (hdrift : Tendsto (fun n ↦ (q n : ℝ) *
    totalParamVariation (B n) (ϑ n) / (B n : ℝ)) atTop (nhds 0)) : Tendsto (fun n ↦ timeAvgTailProb
    (B n) (fun b ↦ ggnBlockTailProb μ n (ϑ n b) (h_bar + (γ - h_bar) / 2) (R_obs n b))) atTop (nhds
    0) ∧ Tendsto (fun n ↦ timeAvgMismatch (B n) n (fun b ↦ ggnBlockExpectedMismatch μ n (ϑ n b)
    (fun ω ↦ trackedEst (q n) (fun t ↦ ϑ_t n t ω) b) (R_obs n b))) atTop (nhds 0) ∧ Tendsto (fun n
    ↦ timeAvgBlockError (B n) (fun b ↦ ggnBlockEnsembleError μ n R γ (ϑ n b) (fun ω ↦ trackedEst (q
    n) (fun t ↦ ϑ_t n t ω) b) (R_obs n b))) atTop (nhds 0) := by
  have hβ0 (n b : ℕ) : (0 < ϑ n b
    0) := ((by linarith [(hϑb n b).1])); have hh0 : (0 ≤ h_bar) := ((integral_nonneg fun ω ↦
    (condMean_bds (hβ0 1 0) _).1).trans (hmean 1 0 ⟨0, zero_lt_one⟩)); have hR1 : (R ≤
    1) := ((by linarith)); have hL := (ggnPosteriorSensitivityConst_nonneg hβ₀.le hβl.le η₀ η₁);
    let ϑ_hat (n b : ℕ) (ω : Ω) := (trackedEst (q n) (fun t ↦ ϑ_t n t ω) b);
    have hhat_eq (n b : ℕ) : (ϑ_hat n b = ϑ_t n (latestRefresh (q n) b)) := (funext fun ω ↦
      trackedEst_def (q n) (fun t ↦ ϑ_t n t ω) b);
    have hhat_m (n b : ℕ) : (Measurable (ϑ_hat n b)) := ((by
      rw [hhat_eq]; exact hϑ_tm n (latestRefresh (q n) b)));
    have hhat_b (n b : ℕ) (ω : Ω) : (ϑ_hat n b ω ∈ ggnParamBox β₀ β₁ η₀ η₁) := ((by
      rw [hhat_eq]; exact hϑ_tb n (latestRefresh (q n) b) ω));
    let tP (n b : ℕ) := (ggnBlockTailProb μ n (ϑ n b) (h_bar + (γ - h_bar) / 2) (R_obs n b));
    let eM (n b : ℕ) := (ggnBlockExpectedMismatch μ n (ϑ n b) (ϑ_hat n b) (R_obs n b));
    have hA : (Tendsto (fun n ↦ timeAvgTailProb (B n) (tP n)) atTop (nhds 0)) := ((by
    refine (tendsto_avgTail_zero ggnSelfInfoSecondMomentBound ((γ - h_bar) / 2) B hB tP (fun n b _
    ↦ ggnBlockTailProb_nonneg μ (hβ0 n b) _ _) ?_); filter_upwards [(eventually_ge_atTop
    1)] with n hn b _; exact (ggnBlockTailProb_le_chebyshev μ hn (hβ0 n b) (by linarith) (R_obs n
    b) (hRm n b) (hRi n b) (hmean n b)))); have hD_nonneg : (∀ᶠ n in atTop, 0 ≤ timeAvgMismatch (B
    n) n (eM n)) := (Eventually.of_forall fun n ↦ div_nonneg (sum_nonneg fun b _ ↦
    ggnBlockExpectedMismatch_nonneg μ (hβ0 n b) _ _) (by positivity)); have hD_bound : (∀ᶠ n in
    atTop, timeAvgMismatch (B n) n (eM n) ≤ ggnPosteriorSensitivityConst β₀ β₁ η₀ η₁ * (C_est * (m
    n : ℝ) ^ (-(1 : ℝ) / 2) + (q n : ℝ) * totalParamVariation (B n) (ϑ n) / (B n : ℝ))) := ((by
    filter_upwards [(eventually_ge_atTop 1), hrootm] with n hn hrm; let eT (b : ℕ) := (∫ ω, ‖ϑ n b
    - ϑ_hat n b ω‖ ∂μ); let eR (t : ℕ) := (∫ ω, ‖ϑ n t - ϑ_t n t ω‖ ∂μ); have htrack (b : ℕ) (_ : b
    < B n) : (eT b ≤ eR (latestRefresh (q n) b) + ∑ j ∈ Ico (latestRefresh (q n) b) b, ‖ϑ n (j + 1)
    - ϑ n j‖) := ((by
    let t := (latestRefresh (q n) b); let c := (∑ j ∈ Ico t b, ‖ϑ n (j + 1) - ϑ n j‖);
    have hint_t := (integrable_norm_sub_box μ (hϑb n b) (hhat_m n b) (hhat_b n b));
    have hint_r := (integrable_norm_sub_box μ (hϑb n t) (hϑ_tm n t) (hϑ_tb n t));
    have hle := (integral_mono hint_t (hint_r.add (integrable_const c)) fun ω ↦
    norm_sub_trackedEst_le (q n) (ϑ n) (fun s ↦ ϑ_t n s ω) b); change (eT b ≤ ∫ ω, (‖ϑ n t - ϑ_t n
    t ω‖ + c) ∂μ) at hle; rwa [integral_add hint_r (integrable_const c), integral_const,
    probReal_univ, one_smul] at hle)); have hsens (b : ℕ) (_ : b < B n) : (eM n b / (n : ℝ) ≤
    ggnPosteriorSensitivityConst β₀ β₁ η₀ η₁ * eT b) := (ggnBlockExpectedMismatch_le μ hn hβ₀.le
    hβ₁.le (hϑb n b) (ϑ_hat n b) (hhat_m n b) (hhat_b n b) (Z n b) (R_obs n b) (hZm n b) (hZl n b)
    (hRn n b) (hRb n b) (by rw [hhat_eq]; exact h_pind n (latestRefresh (q n) b) b));
    rw [timeAvgMismatch_def, ← avgExpectedPosLogMismatch_def]; exact (pilot_mismatch_bound (hB n)
    (hq n) (ϑ n) hL htrack hrm hsens))); have hD :=
    (tendsto_avgMismatch_zero B q m ϑ eM hD_nonneg hD_bound hm hdrift); have hRHS : (Tendsto (fun n
    ↦ timeAvgTailProb (B n) (tP n) + timeAvgMismatch (B n) n (eM n) / (γ - h_bar - (γ - h_bar) / 2)
    + falseAcceptCollisionBound 2 n (codebookSize 2 n R) (queryBudget 2 n γ)) atTop (nhds 0)) :=
    ((by have hD_div : (Tendsto (fun n ↦ timeAvgMismatch (B n) n (eM n) / (γ - h_bar - (γ - h_bar) /
    2)) atTop (nhds 0)) := ((by simpa using hD.div_const _)); simpa
    [falseAcceptCollisionBound_def] using ((hA.add hD_div).add
    (tendsto_falseAcceptCollisionBound_zero (a := 2) le_rfl (by linarith))))); refine (⟨hA, hD,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRHS (Eventually.of_forall fun n
    ↦ timeAvgBlockError_nonneg (B n) fun b _ ↦ ggnBlockEnsembleError_nonneg μ R γ (hβ0 n b) _ _)
    ?_⟩); filter_upwards [(eventually_ge_atTop 1)] with n hn; have hB_pos : ((0 : ℝ) < (B n :
    ℝ)) := (Nat.cast_pos.mpr (hB n)); have hsum := (sum_le_sum fun b (_ : b ∈ range (B n)) ↦
    ggnBlockEnsembleError_le_dynamic_bound μ hn hβ₀.le hβ₁.le hR0 hR1
    (by linarith : 0 < γ - h_bar - (γ - h_bar) / 2) (hϑb n b) (ϑ_hat n b) (hhat_m n b) (hhat_b n b)
    (Z n b) (R_obs n b) (hZm n b) (hZl n b) (hRm n b) (hRn n b) (hRb n b));
    refine ((div_le_div_of_nonneg_right hsum hB_pos.le).trans_eq ?_); rw [timeAvgTailProb_def,
    timeAvgMismatch_def]; simp_rw [sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul];
    rw [add_div, add_div, mul_div_cancel_left₀ _ hB_pos.ne']; congr 2; rw [div_div, div_div]; congr
    1; ring
/-- **Pilot-overhead asymptotic equivalence (`\label{cor:ggrel}`, `main_arXiv_v2.tex:551–554`)**. -/
theorem tendsto_pilotSymbolFraction_zero_iff {m q : ℕ → ℝ} (hm : ∀ᶠ n : ℕ in atTop, 0 ≤ m n) (hnq :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * q n) : Tendsto (fun n : ℕ ↦ pilotSymbolFraction (m n) (n : ℝ)
    (q n)) atTop (nhds 0) ↔ Tendsto (fun n : ℕ ↦ m n / ((n : ℝ) * q n)) atTop (nhds 0) := by
  let f (n : ℕ) := (pilotSymbolFraction (m n) (n : ℝ) (q n)); constructor; {
    intro hf; have h1_sub : (Tendsto (fun n : ℕ ↦ 1 - f n) atTop (nhds (1 -
    0))) := (tendsto_const_nhds.sub hf); rw [sub_zero] at h1_sub; have hquot : (Tendsto (fun n : ℕ
    ↦ f n / (1 - f n)) atTop (nhds (0 / 1))) := (hf.div h1_sub one_ne_zero);
    rw [zero_div] at hquot; refine (hquot.congr' ?_); filter_upwards [hm, hnq] with n hmn hnqn;
    dsimp only [f]; rw [pilotSymbolFraction_def]; have : (0 < m n + (n : ℝ) * q
    n) := ((by linarith)); field_simp; ring }; {
    intro hr; refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_); {
    filter_upwards [hm, hnq] with n hmn hnqn; rw [pilotSymbolFraction_def]; exact (div_nonneg hmn
    (by linarith)) }; {
    filter_upwards [hm, hnq] with n hmn hnqn; rw [pilotSymbolFraction_def];
    exact (div_le_div_of_nonneg_left hmn hnqn (by linarith)) } }

/-- Normalization of the generalized-Gaussian density:
$\int_{-\infty}^{\infty} f_{\beta,\sigma}(z)\,\mathrm{d}z = 1$ for $\beta \ge 1, \sigma > 0$. -/
theorem integral_ggnDensity_eq_one {β σ : ℝ} (hβ : 1 ≤ β) (hσ : 0 < σ) :
    ∫ z : ℝ, ggnDensity β σ z = 1 := by
  have hβ0 : 0 < β := by linarith
  let c := β / (2 * σ * Gamma (1 / β))
  let g : ℝ → ℝ := fun z ↦ exp (-((|z| / σ) ^ β))
  have hIoi_eq : ∫ z in Set.Ioi (0 : ℝ), g z = (σ / β) * Gamma (1 / β) := by
    let φ : ℝ → ℝ := fun t ↦ σ * t ^ (1 / β)
    let φ' : ℝ → ℝ := fun t ↦ σ * ((1 / β) * t ^ (1 / β - 1))
    have h_img : φ '' Set.Ioi 0 = Set.Ioi 0 := by
      ext z; simp only [Set.mem_image, Set.mem_Ioi, φ]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact mul_pos hσ (Real.rpow_pos_of_pos ht _)
      · intro hz; refine ⟨(z / σ) ^ β, Real.rpow_pos_of_pos (div_pos hz hσ) _, ?_⟩
        rw [← rpow_mul (div_pos hz hσ).le, mul_one_div_cancel hβ0.ne', rpow_one,
          mul_div_cancel₀ _ hσ.ne']
    have h_inj : Set.InjOn φ (Set.Ioi 0) := by
      intro x hx y hy hxy; dsimp only [φ] at hxy
      have hxy' : x ^ (1 / β) = y ^ (1 / β) := mul_left_cancel₀ hσ.ne' hxy
      have hpow := congrArg (fun u ↦ u ^ β) hxy'
      rwa [← rpow_mul (Set.mem_Ioi.mp hx).le, ← rpow_mul (Set.mem_Ioi.mp hy).le,
        one_div_mul_cancel hβ0.ne', rpow_one, rpow_one] at hpow
    have h_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Set.Ioi 0) t := fun t ht ↦
      ((Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp ht).ne')).const_mul
        σ).hasDerivWithinAt
    have h_chg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h_deriv h_inj g
    rw [h_img] at h_chg
    rw [h_chg]
    have h_congr : (∫ t in Set.Ioi (0 : ℝ), |φ' t| • g (φ t)) =
        ∫ t in Set.Ioi (0 : ℝ), (σ / β) * (exp (-t) * t ^ (1 / β - 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := ht
      have hφ'_pos : 0 < φ' t := by dsimp only [φ']; positivity
      have hφ_pos : 0 < φ t := by dsimp only [φ]; positivity
      rw [smul_eq_mul, abs_of_pos hφ'_pos]
      dsimp only [φ', g, φ]
      rw [abs_of_pos hφ_pos, mul_div_cancel_left₀ _ hσ.ne',
        ← rpow_mul ht0.le, one_div_mul_cancel hβ0.ne', rpow_one]
      ring
    rw [h_congr, integral_const_mul, ← Real.Gamma_eq_integral (div_pos one_pos hβ0)]
  have hIic_eq : ∫ z in (Set.Ioi (0 : ℝ))ᶜ, g z = ∫ z in Set.Ioi (0 : ℝ), g z := by
    have h_even : ∀ z, g (-z) = g z := fun z ↦ by simp only [g, abs_neg]
    have h_compl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
    rw [h_compl, integral_Iic_eq_integral_Iio]
    have h_img : (fun z : ℝ ↦ -z) '' Set.Ioi 0 = Set.Iio 0 := by
      ext z; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
      exact ⟨fun ⟨t, ht, htz⟩ ↦ by linarith, fun hz ↦ ⟨-z, by linarith, by ring⟩⟩
    have h_chg := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
      (fun t _ ↦ (hasDerivAt_neg t).hasDerivWithinAt) (fun _ _ _ _ h ↦ neg_inj.mp h) g
    rw [h_img] at h_chg
    rw [h_chg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [abs_neg, h_even]
  have hint_exp : Integrable (fun z : ℝ ↦ exp (1 - (1 / σ) * |z|)) volume := by
    have h1 : Integrable (fun z : ℝ ↦ exp (-(1 / σ) * |z|)) volume := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      refine ⟨(integrableOn_exp_mul_Iic (div_pos one_pos hσ) 0).congr_fun (fun z hz ↦ ?_)
        measurableSet_Iic,
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (div_pos one_pos hσ)) 0).congr_fun
          (fun z hz ↦ ?_) measurableSet_Ioi⟩
      · rw [abs_of_nonpos hz]; ring_nf
      · rw [abs_of_pos hz]
    simpa [exp_sub, exp_neg, div_eq_mul_inv] using h1.const_mul (exp 1)
  have hint_g : Integrable g volume := by
    have hg_cont : Continuous g :=
      continuous_exp.comp (((continuous_abs.div_const _).rpow_const fun _ ↦ Or.inr hβ0.le).neg)
    refine hint_exp.mono' hg_cont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    have hg_pos : 0 < g z := exp_pos _
    rw [norm_of_nonneg hg_pos.le]
    refine exp_le_exp.mpr ?_
    let u := |z| / σ
    have hu0 : 0 ≤ u := by positivity
    have h1 : u - 1 ≤ u ^ β := by
      rcases le_total u 1 with hu1 | hu1
      · linarith [rpow_nonneg hu0 β]
      · linarith [(rpow_one u).symm.le.trans (rpow_le_rpow_of_exponent_le hu1 hβ)]
    dsimp only [u] at h1
    linarith [show (1 / σ) * |z| = |z| / σ by ring]
  have h_all : ∫ z : ℝ, g z = 2 * ((σ / β) * Gamma (1 / β)) := by
    rw [← integral_add_compl measurableSet_Ioi hint_g, hIic_eq, hIoi_eq]; ring
  change ∫ z : ℝ, c * g z = 1
  rw [integral_const_mul, h_all]
  have hΓ := (Gamma_pos_of_pos (div_pos one_pos hβ0)).ne'
  dsimp only [c]
  field_simp [hβ0.ne', hσ.ne', hΓ]

/-- For `1 ≤ ϑ 0`, `ggnNoiseMeasure ϑ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_ggnNoiseMeasure (hβ : 1 ≤ ϑ 0) :
    IsProbabilityMeasure (ggnNoiseMeasure ϑ) := by
  have hβ0 : 0 < ϑ 0 := by linarith
  have hσ : 0 < exp (ϑ 1) := exp_pos _
  have hint : Integrable (ggnDensity (ϑ 0) (exp (ϑ 1))) volume := by
    have h_env : Integrable (ggnDensityEnvelope (ϑ 0) (ϑ 0) (ϑ 1) (ϑ 1)) volume := by
      have hint1 := (integrable_exp_abs (div_pos one_pos hσ)).const_mul
        ((ϑ 0 / (2 * exp (ϑ 1) * ggnMinGamma (ϑ 0) (ϑ 0))) * exp 1)
      refine hint1.congr (Eventually.of_forall fun z ↦ ?_)
      rw [ggnDensityEnvelope, show 1 - |z| / exp (ϑ 1) = 1 + -(1 / exp (ϑ 1)) * |z| by ring,
        exp_add]
      ring
    refine h_env.mono' (cont_ggnDensity hβ0).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [norm_of_nonneg (ggnDensity_pos hβ0 hσ z).le]
    exact ggnDensity_le_ggnDensityEnvelope hβ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ z
  refine ⟨?_⟩
  rw [ggnNoiseMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z ↦ (ggnDensity_pos hβ0 hσ z).le),
    integral_ggnDensity_eq_one hβ hσ, ENNReal.ofReal_one]

/-- **Explicit Corollary 3 schedule example (`\label{cor:ggrel}`, `main_arXiv_v2.tex:555`)**:
$B_n = n$, $q_n = \lceil n^{1/4} \rceil$, $m_n = \lceil n^{1/2} \rceil$, and $V_{B_n} =
\mathcal{O}(1)$
satisfy $m_n \to \infty$, $q_n V_{B_n} / B_n \to 0$, and $m_n / (n q_n) \to 0$. -/
theorem cor_ggrel_example_limits {C : ℝ} {V : ℕ → ℝ} (hV : ∀ n, 0 ≤ V n ∧ V n ≤ C) :
    let B : ℕ → ℕ := fun n ↦ n
    let q : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (1 / 4 : ℝ))
    let m : ℕ → ℕ := fun n ↦ Nat.ceil ((n : ℝ) ^ (1 / 2 : ℝ))
    Tendsto (fun n ↦ (m n : ℝ)) atTop atTop ∧
      Tendsto (fun n ↦ (q n : ℝ) * V n / (B n : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ (m n : ℝ) / ((n : ℝ) * (q n : ℝ))) atTop (nhds 0) := by
  intro B q m
  have hC : 0 ≤ C := (hV 0).1.trans (hV 0).2
  have hm_lim : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_ceil _)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  have h34 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 4 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
  have hqV_lim : Tendsto (fun n ↦ (q n : ℝ) * V n / (B n : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h34.const_mul (2 * C))
      (Eventually.of_forall fun n ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hV n).1)
        (Nat.cast_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hr14 : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hq_le : (q n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have := Nat.ceil_lt_add_one (rpow_nonneg hn0.le (1 / 4 : ℝ))
      linarith
    calc (q n : ℝ) * V n / (B n : ℝ)
        ≤ (2 * (n : ℝ) ^ (1 / 4 : ℝ)) * C / (n : ℝ) := by
          gcongr
          · exact (hV n).1
          · exact (hV n).2
      _ = (2 * C) * ((n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 : ℝ)) := by rw [rpow_one]; ring
      _ = (2 * C) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [← Real.rpow_sub hn0]; norm_num
  have hmq_lim : Tendsto (fun n ↦ (m n : ℝ) / ((n : ℝ) * (q n : ℝ))) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h34.const_mul 2)
      (Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hr12 : 1 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hr14_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn0 _
    have hm_le : (m n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have := Nat.ceil_lt_add_one (rpow_nonneg hn0.le (1 / 2 : ℝ))
      linarith
    have hq_ge : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (q n : ℝ) := Nat.le_ceil _
    calc (m n : ℝ) / ((n : ℝ) * (q n : ℝ))
        ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) / ((n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
          gcongr
      _ = 2 * ((n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)) := by
          rw [show (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) by
            rw [rpow_one], ← rpow_add hn0]; norm_num; ring
      _ = 2 * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [← Real.rpow_sub hn0]; norm_num
  exact ⟨hm_lim, hqV_lim, hmq_lim⟩

/-- Unconditional non-degenerate witness inhabiting the Section V-A parameter box
`ggnParamBox (5 / 4) (7 / 4) (-1 / 2) (1 / 2)` (`1 < β₀ < β₁ < 2`), two distinct parameters
`ϑ ≠ ϑ'`, probability measure `ggnNoiseMeasure ϑ`, Lemma 1 (`exists_ggn_posteriorSensitivity`
and `ggn_expectedPosLogMismatch_le`), and the single-block dynamic reliability bound
(`ggnBlockEnsembleError_le_dynamic_bound`). -/
theorem ggnDrift_nonvacuity_witness :
    let ϑ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 4, 0]
    let ϑ' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 4, 0]
    let μ : Measure ℝ := ggnNoiseMeasure ϑ
    let R_b : ℝ → Fin 1 → ℝ := fun z _ ↦ |z|
    ϑ ∈ ggnParamBox (5 / 4) (7 / 4) (-1 / 2) (1 / 2) ∧
      ϑ' ∈ ggnParamBox (5 / 4) (7 / 4) (-1 / 2) (1 / 2) ∧
      ϑ ≠ ϑ' ∧
      IsProbabilityMeasure μ ∧
      0 < ggnBlockPosterior 1 ϑ (fun _ ↦ 1) (fun _ ↦ true) ∧
      (∫ ω, ggnCondPosLogMismatch 1 ϑ ϑ' (R_b ω) ∂μ) / (1 : ℝ) ≤
        ggnPosteriorSensitivityConst (5 / 4) (7 / 4) (-1 / 2) (1 / 2) * ‖ϑ - ϑ'‖ ∧
      ggnBlockEnsembleError μ 1 0 (3 / 4) ϑ (fun _ ↦ ϑ') R_b ≤
        ggnBlockTailProb μ 1 ϑ (1 / 2 + 1 / 8) R_b +
          ggnBlockExpectedMismatch μ 1 ϑ (fun _ ↦ ϑ') R_b / ((1 : ℝ) * (3 / 4 - 1 / 2 - 1 / 8)) +
          falseAcceptCollisionBound 2 1 (codebookSize 2 1 0) (queryBudget 2 1 (3 / 4)) := by
  intro ϑ ϑ' μ R_b
  let Z : ℝ → Fin 1 → ℝ := fun z _ ↦ z
  have hϑ : ϑ ∈ ggnParamBox (5 / 4) (7 / 4) (-1 / 2) (1 / 2) := by
    rw [mem_ggnParamBox]; norm_num [ϑ]
  have hϑ' : ϑ' ∈ ggnParamBox (5 / 4) (7 / 4) (-1 / 2) (1 / 2) := by
    rw [mem_ggnParamBox]; norm_num [ϑ']
  have hne : ϑ ≠ ϑ' := by
    intro h
    have h0 : ϑ 0 = ϑ' 0 := congrArg (fun v ↦ v 0) h
    norm_num [ϑ, ϑ'] at h0
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_ggnNoiseMeasure (by norm_num [ϑ])
  have hpos : 0 < ggnBlockPosterior 1 ϑ (fun _ ↦ 1) (fun _ ↦ true) :=
    ggnBlockPosterior_pos (by norm_num [ϑ]) _ _
  have hZm : ∀ i : Fin 1, Measurable (fun ω : ℝ ↦ Z ω i) := fun _ ↦ measurable_id
  have hZl : ∀ i : Fin 1, Measure.map (fun ω : ℝ ↦ Z ω i) μ = ggnNoiseMeasure ϑ :=
    fun _ ↦ Measure.map_id
  have hRm : ∀ i : Fin 1, Measurable (fun ω : ℝ ↦ R_b ω i) := fun _ ↦ continuous_abs.measurable
  have hRn : ∀ ω (i : Fin 1), 0 ≤ R_b ω i := fun ω _ ↦ abs_nonneg ω
  have hRb : ∀ ω (i : Fin 1), R_b ω i ≤ 1 + |Z ω i| := fun ω _ ↦ by dsimp [R_b, Z]; linarith
  have hsens : (∫ ω, ggnCondPosLogMismatch 1 ϑ ϑ' (R_b ω) ∂μ) / (1 : ℝ) ≤
      ggnPosteriorSensitivityConst (5 / 4) (7 / 4) (-1 / 2) (1 / 2) * ‖ϑ - ϑ'‖ := by
    simpa using ggn_expectedPosLogMismatch_le μ (by decide : 0 < 1) (by norm_num) (by norm_num)
      hϑ hϑ' Z R_b hZm hZl hRn hRb
  have hdyn : ggnBlockEnsembleError μ 1 0 (3 / 4) ϑ (fun _ ↦ ϑ') R_b ≤
      ggnBlockTailProb μ 1 ϑ (1 / 2 + 1 / 8) R_b +
        ggnBlockExpectedMismatch μ 1 ϑ (fun _ ↦ ϑ') R_b / ((1 : ℝ) * (3 / 4 - 1 / 2 - 1 / 8)) +
        falseAcceptCollisionBound 2 1 (codebookSize 2 1 0) (queryBudget 2 1 (3 / 4)) := by
    simpa using ggnBlockEnsembleError_le_dynamic_bound μ (by decide : 0 < 1) (by norm_num)
      (by norm_num) le_rfl (by norm_num) (by norm_num : (0 : ℝ) < 3 / 4 - 1 / 2 - 1 / 8)
      hϑ (fun _ ↦ ϑ') measurable_const (fun _ ↦ hϑ') Z R_b hZm hZl hRm hRn hRb
  exact ⟨hϑ, hϑ', hne, hprob, hpos, hsens, hdyn⟩

end Papers.arxiv_2608_22685
end
