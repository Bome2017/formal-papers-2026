module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy R. Lederman, David Silva-Sánchez,
   Ziling Chen, Gilles Mordant, Amnon Balanov, Tamir Bendory, "The Catastrophic Failure of The
   k-Means Algorithm in High Dimensions, and How Hartigan's Algorithm Avoids It",
   arXiv:2602.09936 (v1), https://arxiv.org/abs/2602.09936. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09936.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Chi-Squared Difference Tail Bound and Cluster Distance Laws

Exact distributional laws for squared distances from a sample to the current and competing
empirical cluster centroids under the two-component isotropic Gaussian mixture model, together
with the Chernoff exponential tail bound for differences of correlated scaled chi-squared
variables and the extremal ("most favorable") scale comparisons.

## Main declarations

- `chiBoundRho`, `chiBoundRho_eq_four_mul_div`, `chiBoundRho_mono`,
  `chiSquared_diff_tail_bound`: Chernoff upper tail bound for $Y_1 - Y_2 \le m$ with scaled
  $\chi^2_d$ marginals (`\label{lem:chibound}`, `\label{eq:chibound}`).
- `alphaCur`, `alphaAlt`, `omegaCur`, `omegaAlt`: variance-scale parameters for sample-to-centroid
  squared distances and their extremal single-misassignment / pure-cluster values.
- `gmmSample_sub_clusterCentroid_cur_eq`, `hasLaw_gmmSample_sub_clusterCentroid_cur`,
  `hasLaw_norm_sq_sub_clusterCentroid_cur`: decomposition, Gaussian law, and scaled $\chi^2_d$
  law for $\|x_i - \widehat{\mu}_j\|^2$ (`\label{lem:dist:casec_full:dist}`).
- `gmmSample_sub_clusterCentroid_alt_eq`, `hasLaw_gmmSample_sub_clusterCentroid_alt`,
  `hasLaw_norm_sq_sub_clusterCentroid_alt`: decomposition, Gaussian law, and scaled $\chi^2_d$
  law for $\|x_i - \widehat{\mu}_{\overline{j}}\|^2$ (`\label{lem:dist:caset_full:dist}`).
- `alphaCur_le_omegaCur`, `omegaAlt_le_alphaAlt`: extremal purity bounds
  (`\label{lem:most_favorable_case}`, `\label{lem:most_favorable_case_T}`).

## Source correspondence (`main.tex`)

- `\label{lem:dist:casec_full:dist}`, `\label{eq:dist:casec_full:dist}`:
  `gmmSample_sub_clusterCentroid_cur_eq`, `hasLaw_gmmSample_sub_clusterCentroid_cur`,
  `hasLaw_norm_sq_sub_clusterCentroid_cur`, `alphaCur`.
- `\label{lem:dist:caset_full:dist}`, `\label{eq:dist:caset_full:dist}`:
  `gmmSample_sub_clusterCentroid_alt_eq`, `hasLaw_gmmSample_sub_clusterCentroid_alt`,
  `hasLaw_norm_sq_sub_clusterCentroid_alt`, `alphaAlt`.
- `\label{lem:chibound}`, `\label{eq:chibound}`: `chiBoundRho`, `chiSquared_diff_tail_bound`.
- `\label{lem:most_favorable_case}`, `\label{eq:dist:casec:a}`: `omegaCur`,
  `alphaCur_le_omegaCur`.
- `\label{lem:most_favorable_case_T}`, `\label{eq:dist:caset:a}`: `omegaAlt`,
  `omegaAlt_le_alphaAlt`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2602_09936

/-! ### Chernoff Bound for Differences of Scaled Chi-Squared Variables -/

/-- Decay base $\rho(b_1, b_2) = 1 - \bigl((b_1 - b_2)/(b_1 + b_2)\bigr)^2$ appearing in the
exponential tail bound `\label{lem:chibound}` (`\label{eq:chibound}`). -/
def chiBoundRho (b₁ b₂ : ℝ) : ℝ := 1 - ((b₁ - b₂) / (b₁ + b₂)) ^ 2

/-- Unfolding lemma for `chiBoundRho`. -/
lemma chiBoundRho_def (b₁ b₂ : ℝ) :
    chiBoundRho b₁ b₂ = 1 - ((b₁ - b₂) / (b₁ + b₂)) ^ 2 := by rfl

/-- Rational identity `chiBoundRho b₁ b₂ = 4 * b₁ * b₂ / (b₁ + b₂) ^ 2` when `b₁ + b₂ ≠ 0`. -/
lemma chiBoundRho_eq_four_mul_div {b₁ b₂ : ℝ} (h : b₁ + b₂ ≠ 0) :
    chiBoundRho b₁ b₂ = 4 * b₁ * b₂ / (b₁ + b₂) ^ 2 := by
  rw [chiBoundRho_def]; field_simp; ring

/-- Nonnegativity of `chiBoundRho` for nonnegative scale parameters. -/
lemma chiBoundRho_nonneg {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    0 ≤ chiBoundRho b₁ b₂ := by
  rcases eq_or_lt_of_le (add_nonneg hb₁ hb₂) with h0 | hpos
  · simp [chiBoundRho_def, show b₁ = 0 by linarith, show b₂ = 0 by linarith]
  · rw [chiBoundRho_eq_four_mul_div hpos.ne']; positivity

/-- Positivity of `chiBoundRho` for positive scale parameters. -/
lemma chiBoundRho_pos {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    0 < chiBoundRho b₁ b₂ := by
  rw [chiBoundRho_eq_four_mul_div (by positivity)]; positivity

/-- Upper bound `chiBoundRho b₁ b₂ ≤ 1`. -/
lemma chiBoundRho_le_one (b₁ b₂ : ℝ) : chiBoundRho b₁ b₂ ≤ 1 := by
  rw [chiBoundRho_def]; linarith [sq_nonneg ((b₁ - b₂) / (b₁ + b₂))]

/-- Strict upper bound `chiBoundRho b₁ b₂ < 1` when `0 < b₂ < b₁`. -/
lemma chiBoundRho_lt_one {b₁ b₂ : ℝ} (hb₂ : 0 < b₂) (hb₁ : b₂ < b₁) :
    chiBoundRho b₁ b₂ < 1 := by
  rw [chiBoundRho_def]
  linarith [sq_pos_of_pos (div_pos (sub_pos.mpr hb₁) (by linarith : 0 < b₁ + b₂))]

/-- Weak monotonicity of `chiBoundRho`: shrinking `[b₂, b₁]` to `[b₂', b₁']` increases
`chiBoundRho`. -/
lemma chiBoundRho_mono_le {b₁ b₂ b₁' b₂' : ℝ}
    (hb₂ : 0 < b₂) (hb₂' : b₂ ≤ b₂') (hmid : b₂' ≤ b₁') (hb₁ : b₁' ≤ b₁) :
    chiBoundRho b₁ b₂ ≤ chiBoundRho b₁' b₂' := by
  have hb₁_pos : 0 < b₁ := by linarith
  have hb₁'_pos : 0 < b₁' := by linarith
  have hb₂'_pos : 0 < b₂' := by linarith
  rw [chiBoundRho_eq_four_mul_div (by positivity), chiBoundRho_eq_four_mul_div (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ b₁ * b₂' - b₁' * b₂ by nlinarith)
    (show 0 ≤ b₁ * b₁' - b₂ * b₂' by nlinarith)]

/-- Monotonicity of `chiBoundRho` for `0 < b₂ ≤ b₂' < b₁' ≤ b₁`. -/
lemma chiBoundRho_mono {b₁ b₂ b₁' b₂' : ℝ}
    (hb₂ : 0 < b₂) (hb₂' : b₂ ≤ b₂') (hmid : b₂' < b₁') (hb₁ : b₁' ≤ b₁) :
    chiBoundRho b₁ b₂ ≤ chiBoundRho b₁' b₂' :=
  chiBoundRho_mono_le hb₂ hb₂' hmid.le hb₁

/-- Chernoff tail bound for the difference of two (possibly dependent) scaled $\chi^2_d$ random
variables (`\label{lem:chibound}`, `\label{eq:chibound}`): for `0 < b₂ < b₁` and `m : ℝ`,
`P.real {ω | Y₁ ω - Y₂ ω ≤ m} ≤ exp (m * (b₁ - b₂) / (8 * b₁ * b₂)) * ρ ^ (d / 4)`.
-/
theorem chiSquared_diff_tail_bound {d : ℕ} {b₁ b₂ : ℝ} (hb₂ : 0 < b₂) (hb₁ : b₂ < b₁) (m : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y₁ Y₂ : Ω → ℝ}
    (hY₁ : HasLaw Y₁ ((chiSquaredMeasure d).map (b₁ * ·)) P)
    (hY₂ : HasLaw Y₂ ((chiSquaredMeasure d).map (b₂ * ·)) P) :
    P.real {ω | Y₁ ω - Y₂ ω ≤ m} ≤
      Real.exp (m * (b₁ - b₂) / (8 * b₁ * b₂)) * (chiBoundRho b₁ b₂) ^ ((d : ℝ) / 4) := by
  have hb₁_pos : 0 < b₁ := hb₂.trans hb₁
  let t : ℝ := (b₁ - b₂) / (8 * b₁ * b₂)
  have ht_pos : 0 < t := div_pos (sub_pos.mpr hb₁) (by positivity)
  have hs1 : b₁ * (-2 * t) < 2⁻¹ := by
    have heq : b₁ * (-2 * t) = -(b₁ - b₂) / (4 * b₂) := by dsimp [t]; field_simp; ring
    rw [heq]
    linarith [div_neg_of_neg_of_pos (show -(b₁ - b₂) < 0 by linarith)
      (show (0 : ℝ) < 4 * b₂ by positivity)]
  have hs2 : b₂ * (2 * t) < 2⁻¹ := by
    have heq : b₂ * (2 * t) = (b₁ - b₂) / (4 * b₁) := by dsimp [t]; field_simp; ring
    rw [heq, div_lt_iff₀ (by positivity)]
    linarith
  have hmgf1 : mgf Y₁ P (-2 * t) = (1 + 4 * t * b₁) ^ (-((d : ℝ) / 2)) := by
    have hm := congrFun (mgf_id_map hY₁.aemeasurable) (-2 * t)
    have hmul := congrFun (mgf_id_map
      (by fun_prop : AEMeasurable (b₁ * ·) (chiSquaredMeasure d))) (-2 * t)
    rw [← hm, hY₁.map_eq, hmul, mgf_const_mul]
    change mgf id (chiSquaredMeasure d) (b₁ * (-2 * t)) = _
    rw [mgf_id_chiSquaredMeasure (Nat.cast_nonneg d) hs1]; congr 1; ring
  have hmgf2 : mgf Y₂ P (2 * t) = (1 - 4 * t * b₂) ^ (-((d : ℝ) / 2)) := by
    have hm := congrFun (mgf_id_map hY₂.aemeasurable) (2 * t)
    have hmul := congrFun (mgf_id_map
      (by fun_prop : AEMeasurable (b₂ * ·) (chiSquaredMeasure d))) (2 * t)
    rw [← hm, hY₂.map_eq, hmul, mgf_const_mul]
    change mgf id (chiSquaredMeasure d) (b₂ * (2 * t)) = _
    rw [mgf_id_chiSquaredMeasure (Nat.cast_nonneg d) hs2]; congr 1; ring
  have hpos1 : 0 < 1 + 4 * t * b₁ := by positivity
  have hpos2 : 0 < 1 - 4 * t * b₂ := by
    rw [show 1 - 4 * t * b₂ = (b₁ + b₂) / (2 * b₁) by dsimp [t]; field_simp; ring]; positivity
  have hint1 : Integrable (fun ω ↦ Real.exp ((-2 * t) * Y₁ ω)) P :=
    mgf_pos_iff.mp (by rw [hmgf1]; positivity)
  have hint2 : Integrable (fun ω ↦ Real.exp ((2 * t) * Y₂ ω)) P :=
    mgf_pos_iff.mp (by rw [hmgf2]; positivity)
  let f₁ : Ω → ℝ := fun ω ↦ Real.exp (-t * Y₁ ω)
  let f₂ : Ω → ℝ := fun ω ↦ Real.exp (t * Y₂ ω)
  have hf₁_sq : (fun ω ↦ f₁ ω ^ 2) = fun ω ↦ Real.exp ((-2 * t) * Y₁ ω) := by
    funext ω; dsimp [f₁]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hf₂_sq : (fun ω ↦ f₂ ω ^ 2) = fun ω ↦ Real.exp ((2 * t) * Y₂ ω) := by
    funext ω; dsimp [f₂]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hf₁ : MemLp f₁ 2 P := (memLp_two_iff_integrable_sq
    (Real.measurable_exp.comp_aemeasurable
      (aemeasurable_const.mul hY₁.aemeasurable)).aestronglyMeasurable).mpr (hf₁_sq ▸ hint1)
  have hf₂ : MemLp f₂ 2 P := (memLp_two_iff_integrable_sq
    (Real.measurable_exp.comp_aemeasurable
      (aemeasurable_const.mul hY₂.aemeasurable)).aestronglyMeasurable).mpr (hf₂_sq ▸ hint2)
  have hfun_eq : (fun ω ↦ Real.exp (-t * (Y₁ ω - Y₂ ω - m))) =
      fun ω ↦ Real.exp (t * m) * (f₁ ω * f₂ ω) := by
    funext ω; dsimp [f₁, f₂]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hint : Integrable (fun ω ↦ Real.exp (-t * (Y₁ ω - Y₂ ω - m))) P := by
    rw [hfun_eq]; exact (hf₁.integrable_mul hf₂).const_mul _
  have hset : {ω | Y₁ ω - Y₂ ω ≤ m} = {ω | 1 ≤ Real.exp (-t * (Y₁ ω - Y₂ ω - m))} := by
    ext ω; simp only [Set.mem_ofPred_eq, Real.one_le_exp_iff]
    exact ⟨fun hω ↦ by nlinarith, fun hω ↦ by nlinarith⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hint 1
  rw [one_mul, ← hset, hfun_eq, integral_const_mul] at hmarkov
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)
    (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)
    (by simpa using hf₁ : MemLp f₁ (ENNReal.ofReal 2) P)
    (by simpa using hf₂ : MemLp f₂ (ENNReal.ofReal 2) P)
  have hrpow1 : (fun ω ↦ f₁ ω ^ (2 : ℝ)) = fun ω ↦ Real.exp ((-2 * t) * Y₁ ω) := by
    funext ω; rw [Real.rpow_two]; exact congrFun hf₁_sq ω
  have hrpow2 : (fun ω ↦ f₂ ω ^ (2 : ℝ)) = fun ω ↦ Real.exp ((2 * t) * Y₂ ω) := by
    funext ω; rw [Real.rpow_two]; exact congrFun hf₂_sq ω
  rw [hrpow1, hrpow2] at hcs
  change (∫ ω, f₁ ω * f₂ ω ∂P) ≤
      (mgf Y₁ P (-2 * t)) ^ (1 / (2 : ℝ)) * (mgf Y₂ P (2 * t)) ^ (1 / (2 : ℝ)) at hcs
  rw [hmgf1, hmgf2, ← Real.rpow_mul hpos1.le, ← Real.rpow_mul hpos2.le] at hcs
  have hexp_simpl :
      (1 + 4 * t * b₁) ^ (-((d : ℝ) / 2) * (1 / 2)) *
        (1 - 4 * t * b₂) ^ (-((d : ℝ) / 2) * (1 / 2)) =
      (chiBoundRho b₁ b₂) ^ ((d : ℝ) / 4) := by
    have hprod : (1 + 4 * t * b₁) * (1 - 4 * t * b₂) = (chiBoundRho b₁ b₂)⁻¹ := by
      rw [chiBoundRho_eq_four_mul_div (by positivity), inv_div]
      dsimp [t]; field_simp; ring
    have hρ_pos := chiBoundRho_pos hb₁_pos hb₂
    rw [show -((d : ℝ) / 2) * (1 / 2) = -((d : ℝ) / 4) by ring,
      ← Real.mul_rpow hpos1.le hpos2.le, hprod, Real.inv_rpow hρ_pos.le,
      Real.rpow_neg hρ_pos.le, inv_inv]
  rw [hexp_simpl] at hcs
  have hle : P.real {ω | Y₁ ω - Y₂ ω ≤ m} ≤
      Real.exp (t * m) * (chiBoundRho b₁ b₂) ^ ((d : ℝ) / 4) :=
    hmarkov.trans (mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le)
  simpa only [show t * m = m * (b₁ - b₂) / (8 * b₁ * b₂) by dsimp [t]; ring] using hle

/-! ### Variance-Scale Parameters for Cluster Distances -/

/-- Scale parameter $\alpha_{\mathrm{cur}} = 2 \tau^2 (1 - R_j^\ell)^2 + (1 - 1 / |C_j|) \sigma^2$
for $\|x_i - \widehat{\mu}_j\|^2$ in `\label{lem:dist:casec_full:dist}`. -/
def alphaCur (τ σ c Rlj : ℝ) : ℝ := 2 * τ ^ 2 * (1 - Rlj) ^ 2 + (1 - 1 / c) * σ ^ 2

/-- Unfolding lemma for `alphaCur`. -/
lemma alphaCur_def (τ σ c Rlj : ℝ) :
    alphaCur τ σ c Rlj = 2 * τ ^ 2 * (1 - Rlj) ^ 2 + (1 - 1 / c) * σ ^ 2 := by rfl

/-- Scale parameter $\alpha_{\mathrm{alt}} = 2 \tau^2 (1 - R_{\overline{j}}^\ell)^2 +
(1 + 1 / |C_{\overline{j}}|) \sigma^2$ for $\|x_i - \widehat{\mu}_{\overline{j}}\|^2$ in
`\label{lem:dist:caset_full:dist}`. -/
def alphaAlt (τ σ cBar RljBar : ℝ) : ℝ :=
  2 * τ ^ 2 * (1 - RljBar) ^ 2 + (1 + 1 / cBar) * σ ^ 2

/-- Unfolding lemma for `alphaAlt`. -/
lemma alphaAlt_def (τ σ cBar RljBar : ℝ) :
    alphaAlt τ σ cBar RljBar = 2 * τ ^ 2 * (1 - RljBar) ^ 2 + (1 + 1 / cBar) * σ ^ 2 := by rfl

/-- Extremal ("most favorable") current-cluster scale
$\omega_{\mathrm{cur}} = (1 - 1 / c) \sigma^2 + 2 \tau^2 (c - 1)^2 / c^2$ in
`\label{lem:most_favorable_case}`. -/
def omegaCur (τ σ c : ℝ) : ℝ := (1 - 1 / c) * σ ^ 2 + 2 * τ ^ 2 * (c - 1) ^ 2 / c ^ 2

/-- Unfolding lemma for `omegaCur`. -/
lemma omegaCur_def (τ σ c : ℝ) :
    omegaCur τ σ c = (1 - 1 / c) * σ ^ 2 + 2 * τ ^ 2 * (c - 1) ^ 2 / c ^ 2 := by rfl

/-- Extremal ("most favorable") competing-cluster scale
$\omega_{\mathrm{alt}} = (1 + 1 / \overline{c}) \sigma^2$ in
`\label{lem:most_favorable_case_T}`. -/
def omegaAlt (σ cBar : ℝ) : ℝ := (1 + 1 / cBar) * σ ^ 2

/-- Unfolding lemma for `omegaAlt`. -/
lemma omegaAlt_def (σ cBar : ℝ) : omegaAlt σ cBar = (1 + 1 / cBar) * σ ^ 2 := by rfl

lemma alphaCur_nonneg {τ σ c Rlj : ℝ} (hc : 1 ≤ c) : 0 ≤ alphaCur τ σ c Rlj := by
  have h1 : 0 ≤ 1 - 1 / c := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hc)
  rw [alphaCur_def]; positivity

lemma alphaCur_pos_of_one_lt {τ σ c Rlj : ℝ} (hc : 1 < c) (hσ : 0 < σ) :
    0 < alphaCur τ σ c Rlj := by
  have h1 : 0 < 1 - 1 / c := sub_pos.mpr ((div_lt_one (by linarith)).mpr hc)
  rw [alphaCur_def]; positivity

lemma alphaAlt_nonneg {τ σ cBar RljBar : ℝ} (hcBar : 0 ≤ cBar) :
    0 ≤ alphaAlt τ σ cBar RljBar := by rw [alphaAlt_def]; positivity

lemma alphaAlt_pos {τ σ cBar RljBar : ℝ} (hcBar : 0 ≤ cBar) (hσ : 0 < σ) :
    0 < alphaAlt τ σ cBar RljBar := by
  have h1 : 0 < 1 + 1 / cBar := by positivity
  rw [alphaAlt_def]; positivity

lemma omegaCur_nonneg {τ σ c : ℝ} (hc : 1 ≤ c) : 0 ≤ omegaCur τ σ c := by
  have h1 : 0 ≤ 1 - 1 / c := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hc)
  rw [omegaCur_def]; positivity

lemma omegaCur_pos_of_one_lt {τ σ c : ℝ} (hc : 1 < c) (hτ : 0 < τ) : 0 < omegaCur τ σ c := by
  have h1 : 0 ≤ 1 - 1 / c := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hc.le)
  have h2 : 0 < 2 * τ ^ 2 * (c - 1) ^ 2 / c ^ 2 := by
    have hc1 : 0 < c - 1 := sub_pos.mpr hc; positivity
  rw [omegaCur_def]; linarith [mul_nonneg h1 (sq_nonneg σ)]

lemma omegaAlt_nonneg {σ cBar : ℝ} (hcBar : 0 ≤ cBar) : 0 ≤ omegaAlt σ cBar := by
  rw [omegaAlt_def]; positivity

lemma omegaAlt_pos {σ cBar : ℝ} (hcBar : 0 ≤ cBar) (hσ : 0 < σ) : 0 < omegaAlt σ cBar := by
  have h1 : 0 < 1 + 1 / cBar := by positivity
  rw [omegaAlt_def]; positivity

lemma alphaCur_one_one (τ σ : ℝ) : alphaCur τ σ 1 1 = 0 := by simp [alphaCur_def]

lemma omegaCur_one (τ σ : ℝ) : omegaCur τ σ 1 = 0 := by simp [omegaCur_def]

lemma alphaAlt_one (τ σ cBar : ℝ) : alphaAlt τ σ cBar 1 = omegaAlt σ cBar := by
  simp [alphaAlt_def, omegaAlt_def]

/-- When a cluster has cardinality 1, sample `i` forces purity `1` and `alphaCur` vanishes. -/
lemma alphaCur_eq_zero_of_card_one {n : ℕ} {z zStar : Fin n → Fin 2} {i : Fin n}
    (hcard : (cluster z (z i)).card = 1) (τ σ : ℝ) :
    alphaCur τ σ ((cluster z (z i)).card : ℝ) (clusterPurity z zStar (z i) (zStar i)) = 0 := by
  have hle := clusterPurity_le_one z zStar (z i) (zStar i)
  have hge := inv_card_le_clusterPurity_of_mem (z := z) (zStar := zStar) (i := i) rfl rfl
  rw [hcard] at hge ⊢; norm_num at hge ⊢
  rw [le_antisymm hle hge]; exact alphaCur_one_one τ σ

/-! ### Deterministic Centroid-Difference Decompositions -/

private lemma inv_card_smul_sum_muStar {n d : ℕ}
    (μStar : Fin 2 → EuclideanSpace ℝ (Fin d)) {z : Fin n → Fin 2} (zStar : Fin n → Fin 2)
    {j : Fin 2} (hj : (cluster z j).Nonempty) (l : Fin 2) :
    ((cluster z j).card : ℝ)⁻¹ • ∑ k ∈ cluster z j, μStar (zStar k) =
      clusterPurity z zStar j l • μStar l +
        (1 - clusterPurity z zStar j l) • μStar (otherLabel l) := by
  let s₁ := cluster z j ∩ cluster zStar l
  let s₂ := cluster z j ∩ cluster zStar (otherLabel l)
  have hdisj : Disjoint s₁ s₂ :=
    (cluster_disjoint_other zStar l).mono Finset.inter_subset_right Finset.inter_subset_right
  have hunion : s₁ ∪ s₂ = cluster z j := by
    dsimp [s₁, s₂]; rw [← Finset.inter_union_distrib_left, cluster_union_other, Finset.inter_univ]
  have hs_const (r : Fin 2) :
      ∑ k ∈ cluster z j ∩ cluster zStar r, μStar (zStar k) =
        ((cluster z j ∩ cluster zStar r).card : ℝ) • μStar r := by
    have hcongr : ∑ k ∈ cluster z j ∩ cluster zStar r, μStar (zStar k) =
        ∑ _k ∈ cluster z j ∩ cluster zStar r, μStar r :=
      Finset.sum_congr rfl fun k hk ↦ by rw [(mem_cluster_iff zStar r k).mp (mem_inter.mp hk).2]
    rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  have hsum : ∑ k ∈ cluster z j, μStar (zStar k) =
      (s₁.card : ℝ) • μStar l + (s₂.card : ℝ) • μStar (otherLabel l) := by
    rw [← hunion, Finset.sum_union hdisj, hs_const l, hs_const (otherLabel l)]
  rw [hsum, smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div,
    ← clusterPurity_def z zStar j l, ← clusterPurity_def z zStar j (otherLabel l),
    ← one_sub_clusterPurity hj zStar l]

/-- Deterministic decomposition of `x_i - \widehat{\mu}_{z_i}` into the class-center difference
and centered noise terms (`\label{lem:dist:casec_full:dist}`). -/
lemma gmmSample_sub_clusterCentroid_cur_eq {Ω : Type*} {n d : ℕ}
    (μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    {z zStar : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n) (ω : Ω) :
    gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (z i) =
      (1 - clusterPurity z zStar (z i) (zStar i)) •
          (μStar (zStar i) ω - μStar (otherLabel (zStar i)) ω) +
        (1 - ((cluster z (z i)).card : ℝ)⁻¹) • ξ i ω -
        ((cluster z (z i)).card : ℝ)⁻¹ • ∑ k ∈ (cluster z (z i)).erase i, ξ k ω := by
  have hj := hz.nonempty (z i)
  have hi_mem : i ∈ cluster z (z i) := (mem_cluster_iff z (z i) i).mpr rfl
  rw [gmmSample_apply, clusterCentroid_eq_inv_smul_sum hj]
  have hsum_split : ∑ k ∈ cluster z (z i), gmmSample μStar ξ zStar k ω =
      (∑ k ∈ cluster z (z i), μStar (zStar k) ω) + ∑ k ∈ cluster z (z i), ξ k ω := by
    simp only [gmmSample_apply, Finset.sum_add_distrib]
  have hxi_split : ∑ k ∈ cluster z (z i), ξ k ω =
      ξ i ω + ∑ k ∈ (cluster z (z i)).erase i, ξ k ω :=
    (Finset.add_sum_erase (cluster z (z i)) (fun k ↦ ξ k ω) hi_mem).symm
  rw [hsum_split, hxi_split, smul_add, smul_add,
    inv_card_smul_sum_muStar (fun r ↦ μStar r ω) zStar hj (zStar i)]
  simp only [sub_smul, one_smul, smul_sub]; abel

/-- Deterministic decomposition of `x_i - \widehat{\mu}_{\overline{z_i}}` into the
class-center difference and centered noise terms (`\label{lem:dist:caset_full:dist}`). -/
lemma gmmSample_sub_clusterCentroid_alt_eq {Ω : Type*} {n d : ℕ}
    (μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    {z zStar : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n) (ω : Ω) :
    gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (otherLabel (z i)) =
      (1 - clusterPurity z zStar (otherLabel (z i)) (zStar i)) •
          (μStar (zStar i) ω - μStar (otherLabel (zStar i)) ω) +
        ξ i ω -
        ((cluster z (otherLabel (z i))).card : ℝ)⁻¹ •
          ∑ k ∈ cluster z (otherLabel (z i)), ξ k ω := by
  have hj := hz.nonempty (otherLabel (z i))
  rw [gmmSample_apply, clusterCentroid_eq_inv_smul_sum hj]
  have hsum_split : ∑ k ∈ cluster z (otherLabel (z i)), gmmSample μStar ξ zStar k ω =
      (∑ k ∈ cluster z (otherLabel (z i)), μStar (zStar k) ω) +
        ∑ k ∈ cluster z (otherLabel (z i)), ξ k ω := by
    simp only [gmmSample_apply, Finset.sum_add_distrib]
  rw [hsum_split, smul_add, inv_card_smul_sum_muStar (fun r ↦ μStar r ω) zStar hj (zStar i)]
  simp only [sub_smul, one_smul, smul_sub]; abel

/-! ### Gaussian and Scaled Chi-Squared Laws of Centroid Differences -/

private lemma hasLaw_smul_multivariateGaussian_zero {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ (Fin d)} {v : ℝ} (hv : 0 ≤ v)
    (hY : HasLaw Y (multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) P) (c : ℝ) :
    HasLaw (fun ω ↦ c • Y ω)
      (multivariateGaussian 0 ((c ^ 2 * v) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hcomp : HasLaw (fun ω ↦ 0 + c • Y ω)
      ((multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))).map
        (fun w ↦ 0 + c • w)) P :=
    (hasLaw_map (X := fun w ↦ 0 + c • w) (by fun_prop)).fun_comp hY
  have hmap := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    (Matrix.PosSemidef.one.smul hv) (0 : EuclideanSpace ℝ (Fin d)) c
  rw [hmap, smul_zero, add_zero, smul_smul] at hcomp
  simpa only [zero_add] using hcomp

private lemma hasLaw_linearComb_gmm {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ) (a : Fin 2 → ℝ) (b : Fin n → ℝ) :
    HasLaw (fun ω ↦ ∑ s : Fin 2 ⊕ Fin n, Sum.elim a b s • Sum.elim μStar ξ s ω)
      (multivariateGaussian 0
        (((∑ k : Fin 2, a k ^ 2) * τ ^ 2 + (∑ k : Fin n, b k ^ 2) * σ ^ 2) •
          (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  let coeff : Fin 2 ⊕ Fin n → ℝ := Sum.elim a b
  let base : Fin 2 ⊕ Fin n → Ω → EuclideanSpace ℝ (Fin d) := Sum.elim μStar ξ
  let X : Fin 2 ⊕ Fin n → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ coeff s • base s ω
  let varCoeff : Fin 2 ⊕ Fin n → ℝ :=
    Sum.elim (fun k ↦ a k ^ 2 * τ ^ 2) (fun k ↦ b k ^ 2 * σ ^ 2)
  have hindep : iIndepFun X P :=
    h.iIndepFun.comp (fun s v ↦ coeff s • v) fun s ↦ measurable_id.const_smul (coeff s)
  have hlaw : ∀ s, HasLaw (X s)
      (multivariateGaussian 0 (varCoeff s • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
    intro s; cases s with
    | inl k => exact hasLaw_smul_multivariateGaussian_zero (sq_nonneg τ) (h.hasLaw_mu k) (a k)
    | inr k => exact hasLaw_smul_multivariateGaussian_zero (sq_nonneg σ) (h.hasLaw_xi k) (b k)
  have hS : ∀ s, (varCoeff s • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    intro s; cases s with
    | inl k =>
        exact Matrix.PosSemidef.one.smul (by simp only [varCoeff, Sum.elim_inl]; positivity)
    | inr k =>
        exact Matrix.PosSemidef.one.smul (by simp only [varCoeff, Sum.elim_inr]; positivity)
  have hsum := hindep.hasLaw_sum_multivariateGaussian_zero hlaw hS
  have hcov : (∑ s : Fin 2 ⊕ Fin n, varCoeff s • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      ((∑ k : Fin 2, a k ^ 2) * τ ^ 2 + (∑ k : Fin n, b k ^ 2) * σ ^ 2) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← Finset.sum_smul]; congr 1; dsimp [varCoeff]; rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.sum_mul]
  have hfun : (∑ s : Fin 2 ⊕ Fin n, X s) =
      fun ω ↦ ∑ s : Fin 2 ⊕ Fin n, coeff s • base s ω := by
    funext ω; simp [Finset.sum_apply, X]
  rwa [hfun, hcov] at hsum

private lemma hasLaw_norm_sq_of_hasLaw_multivariateGaussian_smul_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {α : ℝ} (hα : 0 ≤ α)
    (hX : HasLaw X (multivariateGaussian 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ))) P) :
    HasLaw (fun ω ↦ ‖X ω‖ ^ 2) ((chiSquaredMeasure d).map (α * ·)) P := by
  rcases hα.eq_or_lt' with rfl | hα_pos
  · rw [zero_smul, multivariateGaussian_zero_right] at hX
    have hX0 : X =ᵐ[P] fun _ ↦ 0 := hX.ae_eq_of_dirac
    have hnorm0 : (fun ω ↦ ‖X ω‖ ^ 2) =ᵐ[P] fun _ ↦ 0 := by
      filter_upwards [hX0] with ω hω using by simp [hω]
    have _ : IsProbabilityMeasure (chiSquaredMeasure (d : ℝ)) :=
      isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)
    have hmap0 : (chiSquaredMeasure d).map ((0 : ℝ) * ·) = Measure.dirac 0 := by
      simp only [zero_mul, Measure.map_const, measure_univ, one_smul]
    rw [hmap0]
    exact hasLaw_dirac_of_ae_eq hnorm0
  · let s : ℝ := Real.sqrt α
    have hs2 : s ^ 2 = α := Real.sq_sqrt hα
    have hlaw_norm : HasLaw (fun ω ↦ ‖X ω‖ ^ 2)
        ((multivariateGaussian 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ))).map
          (fun x ↦ ‖x‖ ^ 2)) P :=
      (hasLaw_map (X := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
        (by fun_prop)).comp hX
    have hgauss_scale : multivariateGaussian 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ s • z) := by
      have hmap := map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one
        (0 : EuclideanSpace ℝ (Fin d)) s
      rw [smul_zero, add_zero, hs2, multivariateGaussian_zero_one] at hmap
      simpa only [zero_add] using hmap.symm
    have hdist : ((multivariateGaussian 0 (α • (1 : Matrix (Fin d) (Fin d) ℝ))).map
        (fun x ↦ ‖x‖ ^ 2)) = (chiSquaredMeasure d).map (α * ·) := by
      rw [hgauss_scale, Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp : ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ∘ fun z ↦ s • z) =
          (α * ·) ∘ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) := by
        funext z
        simp only [Function.comp_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hs2]
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin d)), finrank_euclideanSpace_fin]
    rwa [hdist] at hlaw_norm

private lemma sum_a_sq (l : Fin 2) (R : ℝ) :
    ∑ k : Fin 2, (if k = l then (1 - R) else -(1 - R)) ^ 2 = 2 * (1 - R) ^ 2 := by
  rw [fin2_sum_other l]; simp [otherLabel_ne l]; ring

private lemma sum_a_smul {d : ℕ} (μ : Fin 2 → EuclideanSpace ℝ (Fin d)) (l : Fin 2) (R : ℝ) :
    ∑ k : Fin 2, (if k = l then (1 - R) else -(1 - R)) • μ k =
      (1 - R) • (μ l - μ (otherLabel l)) := by
  rw [fin2_sum_other l]; simp [otherLabel_ne l, sub_smul, smul_sub]; abel

private lemma sum_b_sq {n : ℕ} (i : Fin n) {s : Finset (Fin n)} (hi : i ∉ s) (w₀ w₁ : ℝ) :
    ∑ k : Fin n, (if k = i then w₀ else if k ∈ s then w₁ else 0) ^ 2 =
      w₀ ^ 2 + (s.card : ℝ) * w₁ ^ 2 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hsub : s ⊆ Finset.univ.erase i :=
    fun k hk ↦ Finset.mem_erase.mpr ⟨fun hki ↦ hi (hki ▸ hk), Finset.mem_univ k⟩
  have hrest : ∑ k ∈ Finset.univ.erase i,
      (if k = i then w₀ else if k ∈ s then w₁ else 0) ^ 2 = ∑ _k ∈ s, w₁ ^ 2 := by
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun k hk ↦ by
        simp only [show k ≠ i from fun hki ↦ hi (hki ▸ hk), hk, ↓reduceIte]
    · intro k hk hnk
      simp only [(Finset.mem_erase.mp hk).1, hnk, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
  simp only [↓reduceIte, hrest, Finset.sum_const, nsmul_eq_mul]

private lemma sum_b_smul {n d : ℕ} (i : Fin n) {s : Finset (Fin n)} (hi : i ∉ s) (w₀ w₁ : ℝ)
    (ξ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin n, (if k = i then w₀ else if k ∈ s then w₁ else 0) • ξ k =
      w₀ • ξ i + w₁ • ∑ k ∈ s, ξ k := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hsub : s ⊆ Finset.univ.erase i :=
    fun k hk ↦ Finset.mem_erase.mpr ⟨fun hki ↦ hi (hki ▸ hk), Finset.mem_univ k⟩
  have hrest : ∑ k ∈ Finset.univ.erase i,
      (if k = i then w₀ else if k ∈ s then w₁ else 0) • ξ k = w₁ • ∑ k ∈ s, ξ k := by
    rw [← Finset.sum_subset hsub, Finset.smul_sum]
    · exact Finset.sum_congr rfl fun k hk ↦ by
        simp only [show k ≠ i from fun hki ↦ hi (hki ▸ hk), hk, ↓reduceIte]
    · intro k hk hnk; simp only [(Finset.mem_erase.mp hk).1, hnk, ↓reduceIte, zero_smul]
  simp only [↓reduceIte, hrest]

/-- Multivariate Gaussian law of `x_i - \widehat{\mu}_{z_i}`
(`\label{lem:dist:casec_full:dist}`). -/
theorem hasLaw_gmmSample_sub_clusterCentroid_cur {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n) :
    HasLaw
      (fun ω ↦ gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (z i))
      (multivariateGaussian 0
        (alphaCur τ σ (cluster z (z i)).card (clusterPurity z zStar (z i) (zStar i)) •
          (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  let j : Fin 2 := z i
  let l : Fin 2 := zStar i
  let c : ℝ := (cluster z j).card
  let R : ℝ := clusterPurity z zStar j l
  have hc_pos : 0 < c := Nat.cast_pos.mpr (hz.card_pos j)
  have hi_mem : i ∈ cluster z j := (mem_cluster_iff z j i).mpr rfl
  let s : Finset (Fin n) := (cluster z j).erase i
  let a : Fin 2 → ℝ := fun k ↦ if k = l then (1 - R) else -(1 - R)
  let b : Fin n → ℝ := fun k ↦ if k = i then (1 - c⁻¹) else if k ∈ s then -c⁻¹ else 0
  have hlin := hasLaw_linearComb_gmm h a b
  have hb_sq : ∑ k : Fin n, b k ^ 2 = 1 - 1 / c := by
    rw [sum_b_sq i (Finset.notMem_erase i _),
      show (s.card : ℝ) = c - 1 by
        rw [Finset.card_erase_of_mem hi_mem, Nat.cast_sub (hz.card_pos j), Nat.cast_one]]
    field_simp [hc_pos.ne']; ring
  have hcoeff : (∑ k : Fin 2, a k ^ 2) * τ ^ 2 + (∑ k : Fin n, b k ^ 2) * σ ^ 2 =
      alphaCur τ σ c R := by rw [sum_a_sq l R, hb_sq, alphaCur_def]; ring
  have hfun : (fun ω ↦ ∑ s₀ : Fin 2 ⊕ Fin n, Sum.elim a b s₀ • Sum.elim μStar ξ s₀ ω) =
      fun ω ↦ gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) j := by
    funext ω
    rw [gmmSample_sub_clusterCentroid_cur_eq μStar ξ hz i ω, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [sum_a_smul (fun r ↦ μStar r ω) l R, sum_b_smul i (Finset.notMem_erase i _),
      neg_smul, ← sub_eq_add_neg]; abel
  rwa [hfun, hcoeff] at hlin

/-- Scaled $\chi^2_d$ law of $\|x_i - \widehat{\mu}_{z_i}\|^2$
(`\label{lem:dist:casec_full:dist}`, `\label{eq:dist:casec_full:dist}`). -/
theorem hasLaw_norm_sq_sub_clusterCentroid_cur {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n) :
    HasLaw
      (fun ω ↦ ‖gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (z i)‖ ^ 2)
      ((chiSquaredMeasure d).map
        (alphaCur τ σ (cluster z (z i)).card (clusterPurity z zStar (z i) (zStar i)) * ·)) P := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 : (1 : ℝ) ≤ (cluster z (z i)).card := by exact_mod_cast hz.card_pos (z i)
  exact hasLaw_norm_sq_of_hasLaw_multivariateGaussian_smul_one (alphaCur_nonneg h1)
    (hasLaw_gmmSample_sub_clusterCentroid_cur h hz i)

/-- Multivariate Gaussian law of `x_i - \widehat{\mu}_{\overline{z_i}}`
(`\label{lem:dist:caset_full:dist}`). -/
theorem hasLaw_gmmSample_sub_clusterCentroid_alt {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n) :
    HasLaw
      (fun ω ↦ gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (otherLabel (z i)))
      (multivariateGaussian 0
        (alphaAlt τ σ (cluster z (otherLabel (z i))).card
          (clusterPurity z zStar (otherLabel (z i)) (zStar i)) •
          (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  let jBar : Fin 2 := otherLabel (z i)
  let l : Fin 2 := zStar i
  let cBar : ℝ := (cluster z jBar).card
  let RBar : ℝ := clusterPurity z zStar jBar l
  have hcBar_pos : 0 < cBar := Nat.cast_pos.mpr (hz.card_pos jBar)
  have hi_nmem : i ∉ cluster z jBar := by
    rw [mem_cluster_iff]; exact (otherLabel_ne (z i)).symm
  let a : Fin 2 → ℝ := fun k ↦ if k = l then (1 - RBar) else -(1 - RBar)
  let b : Fin n → ℝ := fun k ↦ if k = i then 1 else if k ∈ cluster z jBar then -cBar⁻¹ else 0
  have hlin := hasLaw_linearComb_gmm h a b
  have hb_sq : ∑ k : Fin n, b k ^ 2 = 1 + 1 / cBar := by
    rw [sum_b_sq i hi_nmem]; change 1 ^ 2 + cBar * (-cBar⁻¹) ^ 2 = 1 + 1 / cBar
    field_simp [hcBar_pos.ne']
  have hcoeff : (∑ k : Fin 2, a k ^ 2) * τ ^ 2 + (∑ k : Fin n, b k ^ 2) * σ ^ 2 =
      alphaAlt τ σ cBar RBar := by rw [sum_a_sq l RBar, hb_sq, alphaAlt_def]; ring
  have hfun : (fun ω ↦ ∑ s₀ : Fin 2 ⊕ Fin n, Sum.elim a b s₀ • Sum.elim μStar ξ s₀ ω) =
      fun ω ↦ gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) jBar := by
    funext ω
    rw [gmmSample_sub_clusterCentroid_alt_eq μStar ξ hz i ω, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [sum_a_smul (fun r ↦ μStar r ω) l RBar, sum_b_smul i hi_nmem,
      one_smul, neg_smul, ← sub_eq_add_neg]; abel
  rwa [hfun, hcoeff] at hlin

/-- Scaled $\chi^2_d$ law of $\|x_i - \widehat{\mu}_{\overline{z_i}}\|^2$
(`\label{lem:dist:caset_full:dist}`, `\label{eq:dist:caset_full:dist}`). -/
theorem hasLaw_norm_sq_sub_clusterCentroid_alt {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n) :
    HasLaw
      (fun ω ↦ ‖gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (otherLabel (z i))‖ ^ 2)
      ((chiSquaredMeasure d).map
        (alphaAlt τ σ (cluster z (otherLabel (z i))).card
          (clusterPurity z zStar (otherLabel (z i)) (zStar i)) * ·)) P := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact hasLaw_norm_sq_of_hasLaw_multivariateGaussian_smul_one
    (alphaAlt_nonneg (Nat.cast_nonneg _)) (hasLaw_gmmSample_sub_clusterCentroid_alt h hz i)

/-! ### Most Favorable Case Bounds -/

/-- Algebraic equality `alphaCur τ σ c (1 / c) = omegaCur τ σ c` when `c ≠ 0`. -/
lemma alphaCur_eq_omegaCur_of_purity_eq (τ σ : ℝ) {c Rlj : ℝ} (hc : c ≠ 0) (hR : Rlj = 1 / c) :
    alphaCur τ σ c Rlj = omegaCur τ σ c := by
  rw [alphaCur_def, omegaCur_def, hR]; field_simp [hc]; ring

/-- Algebraic bound `alphaCur τ σ c Rlj ≤ omegaCur τ σ c` for `1 / c ≤ Rlj ≤ 1` (`0 < c`). -/
lemma alphaCur_le_omegaCur_real (τ σ : ℝ) {c Rlj : ℝ}
    (hc : 0 < c) (hlow : 1 / c ≤ Rlj) (hhigh : Rlj ≤ 1) :
    alphaCur τ σ c Rlj ≤ omegaCur τ σ c := by
  have hsq : (1 - Rlj) ^ 2 ≤ (1 - 1 / c) ^ 2 :=
    sq_le_sq' (by linarith [sub_nonneg.mpr hhigh]) (sub_le_sub_left hlow 1)
  have heq : 2 * τ ^ 2 * (1 - 1 / c) ^ 2 = 2 * τ ^ 2 * (c - 1) ^ 2 / c ^ 2 := by
    field_simp [hc.ne']
  rw [alphaCur_def, omegaCur_def]
  linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * τ ^ 2)]

/-- Most favorable case for the current cluster (`\label{lem:most_favorable_case}`): since
$i \in C_{z_i} \cap S^\star_{z^\star_i}$ gives $1 / |C_{z_i}| \le R_{z_i}^{z^\star_i} \le 1$,
we have $\alpha_{\mathrm{cur}} \le \omega_{\mathrm{cur}}$. -/
theorem alphaCur_le_omegaCur {n : ℕ} (z zStar : Fin n → Fin 2) (i : Fin n) (τ σ : ℝ) :
    alphaCur τ σ (cluster z (z i)).card (clusterPurity z zStar (z i) (zStar i)) ≤
      omegaCur τ σ (cluster z (z i)).card := by
  have hi : i ∈ cluster z (z i) := (mem_cluster_iff z (z i) i).mpr rfl
  have hc : (0 : ℝ) < (cluster z (z i)).card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
  exact alphaCur_le_omegaCur_real τ σ hc
    (inv_card_le_clusterPurity_of_mem rfl rfl) (clusterPurity_le_one z zStar (z i) (zStar i))

/-- Most favorable case law for the current cluster when `R_{z_i}^{z^\star_i} = 1 / |C_{z_i}|`. -/
theorem hasLaw_norm_sq_sub_clusterCentroid_cur_of_purity_eq {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n)
    (hR : clusterPurity z zStar (z i) (zStar i) = 1 / ((cluster z (z i)).card : ℝ)) :
    HasLaw
      (fun ω ↦ ‖gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (z i)‖ ^ 2)
      ((chiSquaredMeasure d).map (omegaCur τ σ (cluster z (z i)).card * ·)) P := by
  have hc : ((cluster z (z i)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hz.card_pos (z i)).ne'
  simpa only [alphaCur_eq_omegaCur_of_purity_eq τ σ hc hR] using
    hasLaw_norm_sq_sub_clusterCentroid_cur h hz i

/-- Algebraic lower bound `omegaAlt σ cBar ≤ alphaAlt τ σ cBar RljBar`. -/
lemma omegaAlt_le_alphaAlt_real (τ σ cBar RljBar : ℝ) :
    omegaAlt σ cBar ≤ alphaAlt τ σ cBar RljBar := by
  rw [omegaAlt_def, alphaAlt_def]; linarith [show 0 ≤ 2 * τ ^ 2 * (1 - RljBar) ^ 2 by positivity]

/-- Most favorable case for the competing cluster (`\label{lem:most_favorable_case_T}`):
$\omega_{\mathrm{alt}} \le \alpha_{\mathrm{alt}}$, with equality when the competing cluster is pure
($R_{\overline{z_i}}^{z^\star_i} = 1$). -/
theorem omegaAlt_le_alphaAlt {n : ℕ} (z zStar : Fin n → Fin 2) (i : Fin n) (τ σ : ℝ) :
    omegaAlt σ (cluster z (otherLabel (z i))).card ≤
      alphaAlt τ σ (cluster z (otherLabel (z i))).card
        (clusterPurity z zStar (otherLabel (z i)) (zStar i)) :=
  omegaAlt_le_alphaAlt_real τ σ _ _

/-- Most favorable case law for the competing cluster when
`R_{\overline{z_i}}^{z^\star_i} = 1`. -/
theorem hasLaw_norm_sq_sub_clusterCentroid_alt_of_purity_one {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} {P : Measure Ω}
    {μStar : Fin 2 → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    {zStar : Fin n → Fin 2} {τ σ : ℝ}
    (h : IsTwoClusterGMM P μStar ξ zStar τ σ)
    {z : Fin n → Fin 2} (hz : IsNonemptyBipartition z) (i : Fin n)
    (hR : clusterPurity z zStar (otherLabel (z i)) (zStar i) = 1) :
    HasLaw
      (fun ω ↦ ‖gmmSample μStar ξ zStar i ω -
        clusterCentroid z (fun k ↦ gmmSample μStar ξ zStar k ω) (otherLabel (z i))‖ ^ 2)
      ((chiSquaredMeasure d).map (omegaAlt σ (cluster z (otherLabel (z i))).card * ·)) P := by
  simpa only [hR, alphaAlt_one] using hasLaw_norm_sq_sub_clusterCentroid_alt h hz i

end Papers.arxiv_2602_09936

end
