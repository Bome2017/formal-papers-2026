module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Complex AWGN Finite-Blocklength Error Bounds and First-Order Asymptotic Limits

This module formalizes the complex AWGN capacity $C(\rho)$, channel dispersion $V(\rho)$, total
information-density variance $V_{\mathrm{tot}}(\rho)$, Gallager random-coding exponent, normal
approximation bound $\mathcal{E}_{\mathrm{nor}}(n, R, \rho)$, error-exponent bound
$\mathcal{E}_{\mathrm{exp}}(n, R, \rho)$, combined finite-blocklength error bound
$\mathcal{E}(n, R, \rho)$, and their first-order and sequential blocklength limits from Section II
and Appendix D of Adeel Mahmood, *"Weighted Unequal Error Protection over a Rayleigh Fading
Channel"* (`arXiv:2602.24225v2`).

## Main declarations

* `Papers.arxiv_2602_24225.stdNormalCDF`: standard Gaussian cumulative distribution function
  $\Phi(x)$ defined on `ProbabilityTheory.gaussianReal 0 1`.
* `Papers.arxiv_2602_24225.awgnCapacity`, `awgnDispersion`, `awgnTotalVar`: complex AWGN capacity
  $C(\rho) = \log_2(1 + \rho)$, dispersion $V(\rho)$, and total information-density variance
  $V_{\mathrm{tot}}(\rho)$, with variance decomposition `awgnTotalVar_eq_awgnDispersion_add`.
* `Papers.arxiv_2602_24225.gallagerObj`, `gallagerExp`, `expErrorBound`, `normalErrorBound`,
  `blockErrorBound`: non-asymptotic error bounds $\mathcal{E}_{\mathrm{exp}}$,
  $\mathcal{E}_{\mathrm{nor}}$, and $\mathcal{E}$.
* `Papers.arxiv_2602_24225.tendsto_blockErrorBound_of_lt`, `tendsto_blockErrorBound_of_eq`,
  `tendsto_blockErrorBound_of_gt`, `tendsto_blockErrorBound_seq_of_lt_capacity`,
  `tendsto_blockErrorBound_seq_of_gt_capacity`: first-order asymptotic step limit and sequential
  blocklength limits.

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`):
  - Section II: lines 639--695, `\label{firstorderapproxRconstant}`.
  - Appendix D: lines 2594--2609, sequential limits
    of $\mathcal{E}(n, R, \rho_n)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter ProbabilityTheory Real Set
open scoped NNReal Topology

/-- Standard Gaussian cumulative distribution function
$\Phi(x) = \mathrm{cdf}(\mathcal{N}(0, 1))(x)$. -/
def stdNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

theorem stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := rfl

theorem stdNormalCDF_nonneg (x : ℝ) : 0 ≤ stdNormalCDF x :=
  ProbabilityTheory.cdf_nonneg _ x

theorem stdNormalCDF_le_one (x : ℝ) : stdNormalCDF x ≤ 1 :=
  ProbabilityTheory.cdf_le_one _ x

theorem monotone_stdNormalCDF : Monotone stdNormalCDF :=
  ProbabilityTheory.monotone_cdf _

theorem continuous_stdNormalCDF : Continuous stdNormalCDF := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

@[simp]
theorem stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  rw [stdNormalCDF_def]
  exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

theorem tendsto_stdNormalCDF_atTop : Tendsto stdNormalCDF atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_cdf_atTop _

theorem tendsto_stdNormalCDF_atBot : Tendsto stdNormalCDF atBot (𝓝 0) :=
  ProbabilityTheory.tendsto_cdf_atBot _

/-- Complex AWGN capacity $C(\rho) = \log_2(1 + \rho)$ in bits per channel use
(`main.tex:641`). -/
def awgnCapacity (ρ : ℝ) : ℝ :=
  Real.logb 2 (1 + ρ)

theorem awgnCapacity_def (ρ : ℝ) : awgnCapacity ρ = Real.logb 2 (1 + ρ) := rfl

@[simp, grind =]
theorem awgnCapacity_zero : awgnCapacity 0 = 0 := by simp [awgnCapacity_def]

/-- Complex AWGN channel dispersion $V(\rho) = (\log_2 e)^2 \frac{\rho(\rho + 2)}{(\rho + 1)^2}$
(`main.tex:642`). -/
def awgnDispersion (ρ : ℝ) : ℝ :=
  (Real.logb 2 (Real.exp 1)) ^ 2 * (ρ * (ρ + 2) / (ρ + 1) ^ 2)

theorem awgnDispersion_def (ρ : ℝ) :
    awgnDispersion ρ = (Real.logb 2 (Real.exp 1)) ^ 2 * (ρ * (ρ + 2) / (ρ + 1) ^ 2) := rfl

/-- Total information-density variance $V_{\mathrm{tot}}(\rho) = (\log_2 e)^2 \frac{2\rho}{1+\rho}$
for an i.i.d. $\mathcal{CN}(0, \rho \mathbf{I}_n)$ codebook (`main.tex:651, 655`). -/
def awgnTotalVar (ρ : ℝ) : ℝ :=
  (Real.logb 2 (Real.exp 1)) ^ 2 * (2 * ρ / (1 + ρ))

theorem awgnTotalVar_def (ρ : ℝ) :
    awgnTotalVar ρ = (Real.logb 2 (Real.exp 1)) ^ 2 * (2 * ρ / (1 + ρ)) := rfl

theorem awgnTotalVar_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < awgnTotalVar ρ := by
  rw [awgnTotalVar_def]
  have hlog : Real.logb 2 (Real.exp 1) ≠ 0 := by
    rw [Real.logb, Real.log_exp]
    exact div_ne_zero one_ne_zero (Real.log_pos (by norm_num)).ne'
  exact mul_pos (sq_pos_of_ne_zero hlog) (div_pos (by linarith) (by linarith))

/-- Variance decomposition
$V_{\mathrm{tot}}(\rho) = V(\rho) + (\log_2 e)^2 \frac{\rho^2}{(1+\rho)^2}$ (`main.tex:655`). -/
theorem awgnTotalVar_eq_awgnDispersion_add {ρ : ℝ} (hρ : 1 + ρ ≠ 0) :
    awgnTotalVar ρ =
      awgnDispersion ρ + (Real.logb 2 (Real.exp 1)) ^ 2 * (ρ ^ 2 / (1 + ρ) ^ 2) := by
  rw [awgnTotalVar_def, awgnDispersion_def]
  have hρ' : ρ + 1 ≠ 0 := by rwa [add_comm]
  field_simp [hρ, hρ']
  ring

/-- Gallager exponent inner objective
$\lambda \ln(1 + \frac{\rho}{1+\lambda}) - \lambda R \ln 2$. -/
def gallagerObj (R ρ lam : ℝ) : ℝ :=
  lam * Real.log (1 + ρ / (1 + lam)) - lam * R * Real.log 2

theorem gallagerObj_def (R ρ lam : ℝ) :
    gallagerObj R ρ lam = lam * Real.log (1 + ρ / (1 + lam)) - lam * R * Real.log 2 := rfl

@[simp]
theorem gallagerObj_zero_right (R ρ : ℝ) : gallagerObj R ρ 0 = 0 := by
  simp [gallagerObj_def]

theorem continuousOn_gallagerObj (R : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ContinuousOn (gallagerObj R ρ) (Icc 0 1) := by
  rw [show gallagerObj R ρ =
      fun lam ↦ lam * Real.log (1 + ρ / (1 + lam)) - lam * R * Real.log 2 from rfl]
  refine ContinuousOn.sub (continuousOn_id.mul ?_) ((continuousOn_id.mul continuousOn_const).mul
    continuousOn_const)
  refine ContinuousOn.log ?_ ?_
  · refine continuousOn_const.add
      (continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_)
    intro x hx
    linarith [hx.1]
  · intro x hx
    have hpos : 0 < 1 + ρ / (1 + x) := by
      have : 0 ≤ ρ / (1 + x) := div_nonneg hρ (by linarith [hx.1])
      linarith
    exact hpos.ne'

/-- Gallager random-coding exponent $\max_{\lambda \in [0, 1]} E_0(\lambda, R, \rho)$. -/
def gallagerExp (R ρ : ℝ) : ℝ :=
  sSup (gallagerObj R ρ '' Icc 0 1)

theorem gallagerExp_def (R ρ : ℝ) :
    gallagerExp R ρ = sSup (gallagerObj R ρ '' Icc 0 1) := rfl

theorem gallagerObj_le_gallagerExp {R ρ lam : ℝ} (hρ : 0 ≤ ρ) (hlam : lam ∈ Icc 0 1) :
    gallagerObj R ρ lam ≤ gallagerExp R ρ :=
  le_csSup (isCompact_Icc.image_of_continuousOn (continuousOn_gallagerObj R hρ)).bddAbove
    ⟨lam, hlam, rfl⟩

theorem gallagerExp_nonneg (R : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ gallagerExp R ρ := by
  simpa using gallagerObj_le_gallagerExp (R := R) hρ ⟨le_rfl, zero_le_one⟩

theorem gallagerExp_eq_zero_of_capacity_le {R ρ : ℝ} (hρ : 0 ≤ ρ) (hR : awgnCapacity ρ ≤ R) :
    gallagerExp R ρ = 0 := by
  apply le_antisymm _ (gallagerExp_nonneg R hρ)
  rw [gallagerExp_def]
  refine csSup_le ⟨gallagerObj R ρ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  rw [gallagerObj_def]
  have hdiv_nn : 0 ≤ ρ / (1 + lam) := div_nonneg hρ (by linarith [hlam.1])
  have h1 : 1 + ρ / (1 + lam) ≤ 1 + ρ := by
    have : ρ / (1 + lam) ≤ ρ := div_le_self hρ (by linarith [hlam.1])
    linarith
  have hlog : Real.log (1 + ρ / (1 + lam)) ≤ R * Real.log 2 := by
    have hlog1 : Real.log (1 + ρ / (1 + lam)) ≤ Real.log (1 + ρ) :=
      Real.log_le_log (by linarith) h1
    rw [awgnCapacity_def, Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))] at hR
    linarith
  nlinarith [hlam.1]

theorem gallagerExp_pos_of_lt_capacity {R ρ : ℝ} (hρ : 0 ≤ ρ) (hR0 : 0 ≤ R)
    (hR : R < awgnCapacity ρ) : 0 < gallagerExp R ρ := by
  have hρ_pos : 0 < ρ := by
    by_contra hle
    push Not at hle
    have hρ0 : ρ = 0 := le_antisymm hle hρ
    subst hρ0
    simp at hR
    linarith
  have hgap : R * Real.log 2 < Real.log (1 + ρ) := by
    rwa [awgnCapacity_def, Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num))] at hR
  have hcont : ContinuousAt (fun lam : ℝ ↦ Real.log (1 + ρ / (1 + lam))) 0 := by
    refine ContinuousAt.log ?_ (by positivity)
    exact continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.add continuousAt_id) (by norm_num))
  have hevt : ∀ᶠ lam in 𝓝 (0 : ℝ), R * Real.log 2 < Real.log (1 + ρ / (1 + lam)) :=
    hcont.eventually (Ioi_mem_nhds (by simpa using hgap))
  rw [Metric.eventually_nhds_iff] at hevt
  obtain ⟨ε, hε, hball⟩ := hevt
  let lam := min (1 : ℝ) (ε / 2)
  have hlam_pos : 0 < lam := lt_min zero_lt_one (half_pos hε)
  have hlam_mem : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam_pos.le, min_le_left _ _⟩
  have hdist : dist lam 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  have hgt : R * Real.log 2 < Real.log (1 + ρ / (1 + lam)) := hball hdist
  have hobj_pos : 0 < gallagerObj R ρ lam := by
    rw [gallagerObj_def]
    nlinarith
  exact hobj_pos.trans_le (gallagerObj_le_gallagerExp hρ hlam_mem)

/-- Non-asymptotic error-exponent upper bound $\mathcal{E}_{\mathrm{exp}}(n, R, \rho)$
(`main.tex:684`), extended continuously by $1$ when $n \le 0$ or $\rho \le 0$. -/
def expErrorBound (n R ρ : ℝ) : ℝ :=
  if n ≤ 0 ∨ ρ ≤ 0 then 1 else Real.exp (-n * gallagerExp R ρ)

theorem expErrorBound_def (n R ρ : ℝ) :
    expErrorBound n R ρ = if n ≤ 0 ∨ ρ ≤ 0 then 1 else Real.exp (-n * gallagerExp R ρ) := rfl

theorem expErrorBound_of_pos {n R ρ : ℝ} (hn : 0 < n) (hρ : 0 < ρ) :
    expErrorBound n R ρ = Real.exp (-n * gallagerExp R ρ) := by
  rw [expErrorBound_def]
  split_ifs with h
  · rcases h with hn0 | hρ0 <;> linarith
  · rfl

/-- On the valid domain $n \ge 0$, $\rho \ge 0$, $R \ge 0$, `expErrorBound` agrees identically with
$\exp(-n \max_{\lambda \in [0, 1]} E_0(\lambda, R, \rho))$. -/
theorem expErrorBound_eq_exp {n R ρ : ℝ} (hn : 0 ≤ n) (hR : 0 ≤ R) (hρ : 0 ≤ ρ) :
    expErrorBound n R ρ = Real.exp (-n * gallagerExp R ρ) := by
  rw [expErrorBound_def]
  split_ifs with h
  · rcases h with hn0 | hρ0
    · have : n = 0 := le_antisymm hn0 hn
      simp [this]
    · have : ρ = 0 := le_antisymm hρ0 hρ
      subst this
      rw [gallagerExp_eq_zero_of_capacity_le le_rfl (by simpa using hR)]
      simp
  · rfl

/-- Non-asymptotic normal-approximation upper bound $\mathcal{E}_{\mathrm{nor}}(n, R, \rho)$
(`\label{noreps}`, `main.tex:683`), continuously extended by $1$ when $n \le 0$ or $\rho \le 0$. -/
def normalErrorBound (n R ρ : ℝ) : ℝ :=
  if n ≤ 0 ∨ ρ ≤ 0 then 1
  else
    min 1 (stdNormalCDF ((Real.sqrt n * (R - awgnCapacity ρ) +
      Real.logb 2 n / (2 * Real.sqrt n)) / Real.sqrt (awgnTotalVar ρ)) + 2 / Real.sqrt n)

theorem normalErrorBound_def (n R ρ : ℝ) :
    normalErrorBound n R ρ =
      if n ≤ 0 ∨ ρ ≤ 0 then 1
      else
        min 1 (stdNormalCDF ((Real.sqrt n * (R - awgnCapacity ρ) +
          Real.logb 2 n / (2 * Real.sqrt n)) / Real.sqrt (awgnTotalVar ρ)) + 2 / Real.sqrt n) :=
  rfl

theorem normalErrorBound_of_pos {n R ρ : ℝ} (hn : 0 < n) (hρ : 0 < ρ) :
    normalErrorBound n R ρ =
      min 1 (stdNormalCDF ((Real.sqrt n * (R - awgnCapacity ρ) +
        Real.logb 2 n / (2 * Real.sqrt n)) / Real.sqrt (awgnTotalVar ρ)) + 2 / Real.sqrt n) := by
  rw [normalErrorBound_def]
  split_ifs with h
  · rcases h with hn0 | hρ0 <;> linarith
  · rfl

/-- Combined non-asymptotic AWGN error probability upper bound $\mathcal{E}(n, R, \rho)$
(`\label{finitelengthupperbound}`, `main.tex:685`). -/
def blockErrorBound (n R ρ : ℝ) : ℝ :=
  min (normalErrorBound n R ρ) (expErrorBound n R ρ)

theorem blockErrorBound_def (n R ρ : ℝ) :
    blockErrorBound n R ρ = min (normalErrorBound n R ρ) (expErrorBound n R ρ) := rfl

@[simp, grind =]
theorem blockErrorBound_zero_left (R ρ : ℝ) : blockErrorBound 0 R ρ = 1 := by
  simp [blockErrorBound_def, normalErrorBound_def, expErrorBound_def]

@[simp, grind =]
theorem blockErrorBound_zero_right (n R : ℝ) : blockErrorBound n R 0 = 1 := by
  simp [blockErrorBound_def, normalErrorBound_def, expErrorBound_def]

theorem blockErrorBound_of_nonpos_left {n : ℝ} (hn : n ≤ 0) (R ρ : ℝ) :
    blockErrorBound n R ρ = 1 := by
  simp [blockErrorBound_def, normalErrorBound_def, expErrorBound_def, hn]

theorem blockErrorBound_of_nonpos_right (n R : ℝ) {ρ : ℝ} (hρ : ρ ≤ 0) :
    blockErrorBound n R ρ = 1 := by
  simp [blockErrorBound_def, normalErrorBound_def, expErrorBound_def, hρ]

theorem blockErrorBound_nonneg (n R ρ : ℝ) : 0 ≤ blockErrorBound n R ρ := by
  rw [blockErrorBound_def]
  refine le_min ?_ ?_
  · rw [normalErrorBound_def]
    split_ifs with h
    · norm_num
    · push Not at h
      exact le_min zero_le_one (add_nonneg (stdNormalCDF_nonneg _) (by positivity))
  · rw [expErrorBound_def]
    split_ifs
    · norm_num
    · exact (Real.exp_pos _).le

theorem blockErrorBound_le_one (n R ρ : ℝ) : blockErrorBound n R ρ ≤ 1 := by
  rw [blockErrorBound_def]
  refine (min_le_left _ _).trans ?_
  rw [normalErrorBound_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  refine (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x ↦ ?_
  exact (Real.sqrt_eq_rpow x).symm

private lemma tendsto_logb_div_sqrt_atTop :
    Tendsto (fun n : ℝ ↦ Real.logb 2 n / (2 * Real.sqrt n)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℝ ↦ Real.log n / n ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have heq : (fun n : ℝ ↦ Real.logb 2 n / (2 * Real.sqrt n)) =ᶠ[atTop]
      fun n : ℝ ↦ (2 * Real.log 2)⁻¹ * (Real.log n / n ^ (1 / 2 : ℝ)) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with n _
    rw [Real.logb, Real.sqrt_eq_rpow]
    ring
  rw [tendsto_congr' heq, show (0 : ℝ) = (2 * Real.log 2)⁻¹ * 0 by ring]
  exact hlog.const_mul _

/-- First-order asymptotic limit of $\mathcal{E}(n, R, \rho)$ below capacity
($R < \log_2(1 + \rho)$, `main.tex:688--695`). -/
theorem tendsto_blockErrorBound_of_lt {R ρ : ℝ} (hρ : 0 ≤ ρ) (hR0 : 0 ≤ R)
    (hR : R < awgnCapacity ρ) :
    Tendsto (fun n : ℕ ↦ blockErrorBound (n : ℝ) R ρ) atTop (𝓝 0) := by
  have hρ_pos : 0 < ρ := by
    by_contra hle; push Not at hle
    have : ρ = 0 := le_antisymm hle hρ
    subst this; simp at hR; linarith
  have hexp_pos : 0 < gallagerExp R ρ := gallagerExp_pos_of_lt_capacity hρ hR0 hR
  refine squeeze_zero (fun n ↦ blockErrorBound_nonneg _ _ _) (fun n ↦ min_le_right _ _) ?_
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * gallagerExp R ρ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ -(n : ℝ) * gallagerExp R ρ) atTop atBot := by
      refine (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hexp_pos)).congr fun n ↦ ?_
      dsimp
      ring
    exact Real.tendsto_exp_atBot.comp hmul
  refine hlim.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact (expErrorBound_of_pos hn_pos hρ_pos).symm

/-- First-order asymptotic limit of $\mathcal{E}(n, R, \rho)$ at capacity
($R = \log_2(1 + \rho)$, `main.tex:688--695`). -/
theorem tendsto_blockErrorBound_of_eq {R ρ : ℝ} (hρ : 0 ≤ ρ) (hR0 : 0 < R)
    (hR : R = awgnCapacity ρ) :
    Tendsto (fun n : ℕ ↦ blockErrorBound (n : ℝ) R ρ) atTop (𝓝 (1 / 2)) := by
  have hρ_pos : 0 < ρ := by
    by_contra hle; push Not at hle
    have : ρ = 0 := le_antisymm hle hρ
    subst this; simp [awgnCapacity_zero] at hR; linarith
  have harg : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) * (R - awgnCapacity ρ) +
      Real.logb 2 (n : ℝ) / (2 * Real.sqrt (n : ℝ))) / Real.sqrt (awgnTotalVar ρ)) atTop (𝓝 0) := by
    simp only [hR, sub_self, mul_zero, zero_add]
    simpa using (tendsto_logb_div_sqrt_atTop.comp tendsto_natCast_atTop_atTop).div_const
      (Real.sqrt (awgnTotalVar ρ))
  have htwo : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hnor : Tendsto (fun n : ℕ ↦ min (1 : ℝ) (stdNormalCDF ((Real.sqrt (n : ℝ) *
      (R - awgnCapacity ρ) + Real.logb 2 (n : ℝ) / (2 * Real.sqrt (n : ℝ))) /
      Real.sqrt (awgnTotalVar ρ)) + 2 / Real.sqrt (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    have hsum := (continuous_stdNormalCDF.tendsto 0 |>.comp harg).add htwo
    rw [stdNormalCDF_zero, add_zero] at hsum
    have hm := (tendsto_const_nhds (x := (1 : ℝ))).min hsum
    rwa [show min (1 : ℝ) (1 / 2) = 1 / 2 by norm_num] at hm
  refine hnor.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [blockErrorBound_def, normalErrorBound_of_pos hn_pos hρ_pos,
    expErrorBound_of_pos hn_pos hρ_pos,
    gallagerExp_eq_zero_of_capacity_le hρ_pos.le hR.symm.le, mul_zero, Real.exp_zero,
    min_eq_left (min_le_left _ _)]

/-- First-order asymptotic limit of $\mathcal{E}(n, R, \rho)$ above capacity
($R > \log_2(1 + \rho)$, `main.tex:688--695`). -/
theorem tendsto_blockErrorBound_of_gt {R ρ : ℝ} (hρ : 0 ≤ ρ) (hR : awgnCapacity ρ < R) :
    Tendsto (fun n : ℕ ↦ blockErrorBound (n : ℝ) R ρ) atTop (𝓝 1) := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · simp [blockErrorBound_zero_right]
  have hv_pos : 0 < Real.sqrt (awgnTotalVar ρ) := Real.sqrt_pos.mpr (awgnTotalVar_pos hρ_pos)
  have hdiff : 0 < R - awgnCapacity ρ := sub_pos.mpr hR
  have harg : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) * (R - awgnCapacity ρ) +
      Real.logb 2 (n : ℝ) / (2 * Real.sqrt (n : ℝ))) / Real.sqrt (awgnTotalVar ρ)) atTop atTop := by
    refine Tendsto.atTop_div_const hv_pos ?_
    exact ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
      hdiff).atTop_add (tendsto_logb_div_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have htwo : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hnor : Tendsto (fun n : ℕ ↦ min (1 : ℝ) (stdNormalCDF ((Real.sqrt (n : ℝ) *
      (R - awgnCapacity ρ) + Real.logb 2 (n : ℝ) / (2 * Real.sqrt (n : ℝ))) /
      Real.sqrt (awgnTotalVar ρ)) + 2 / Real.sqrt (n : ℝ))) atTop (𝓝 1) := by
    have hsum := (tendsto_stdNormalCDF_atTop.comp harg).add htwo
    rw [add_zero] at hsum
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min hsum
  refine hnor.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [blockErrorBound_def, normalErrorBound_of_pos hn_pos hρ_pos,
    expErrorBound_of_pos hn_pos hρ_pos,
    gallagerExp_eq_zero_of_capacity_le hρ_pos.le hR.le, mul_zero, Real.exp_zero,
    min_eq_left (min_le_left _ _)]

/-- Sequential limit of $\mathcal{E}(n, R, \rho_n) \to 0$ when $\rho_n \to \rho$ with
$R < \log_2(1 + \rho)$ (used in Appendix D,
`main.tex:2601--2605`). -/
theorem tendsto_blockErrorBound_seq_of_lt_capacity {R ρ : ℝ} {ρSeq : ℕ → ℝ} (hR0 : 0 ≤ R)
    (hρ : 0 ≤ ρ) (hR : R < awgnCapacity ρ) (hconv : Tendsto ρSeq atTop (𝓝 ρ)) :
    Tendsto (fun n : ℕ ↦ blockErrorBound (n : ℝ) R (ρSeq n)) atTop (𝓝 0) := by
  have hρ_pos : 0 < ρ := by
    by_contra hle; push Not at hle
    have : ρ = 0 := le_antisymm hle hρ
    subst this; simp at hR; linarith
  have hthresh : (2 : ℝ) ^ R - 1 < ρ := by
    rw [awgnCapacity_def] at hR
    have := (Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)).mp hR
    linarith
  let ρ' : ℝ := (max 0 ((2 : ℝ) ^ R - 1) + ρ) / 2
  have hρ'_def : ρ' = (max 0 ((2 : ℝ) ^ R - 1) + ρ) / 2 := rfl
  have hρ'_pos : 0 < ρ' := by
    have h0 : 0 ≤ max 0 ((2 : ℝ) ^ R - 1) := le_max_left _ _
    linarith [hρ'_def]
  have hρ'_lt : ρ' < ρ := by
    have hm : max 0 ((2 : ℝ) ^ R - 1) < ρ := max_lt hρ_pos hthresh
    linarith [hρ'_def]
  have hR_ρ' : R < awgnCapacity ρ' := by
    rw [awgnCapacity_def, Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
    have hm : (2 : ℝ) ^ R - 1 ≤ max 0 ((2 : ℝ) ^ R - 1) := le_max_right _ _
    linarith [hρ'_def]
  have hexp_pos : 0 < gallagerExp R ρ' := gallagerExp_pos_of_lt_capacity hρ'_pos.le hR0 hR_ρ'
  refine squeeze_zero (fun n ↦ blockErrorBound_nonneg _ _ _)
    (fun n ↦ min_le_right _ _) ?_
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * gallagerExp R ρ')) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ -(n : ℝ) * gallagerExp R ρ') atTop atBot := by
      refine (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hexp_pos)).congr fun n ↦ ?_
      dsimp
      ring
    exact Real.tendsto_exp_atBot.comp hmul
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun n ↦ by
      rw [expErrorBound_def]; split_ifs <;> positivity
  · filter_upwards [Ici_mem_atTop 1, hconv.eventually (Ioi_mem_nhds hρ'_lt)] with n hn hgt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [expErrorBound_of_pos hn_pos (hρ'_pos.trans hgt)]
    apply Real.exp_le_exp.mpr
    have hmono : gallagerExp R ρ' ≤ gallagerExp R (ρSeq n) := by
      rw [gallagerExp_def]
      refine csSup_le ⟨gallagerObj R ρ' 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩
      refine le_trans ?_ (gallagerObj_le_gallagerExp (hρ'_pos.trans hgt).le hlam)
      rw [gallagerObj_def, gallagerObj_def]
      have hgt' : ρ' < ρSeq n := hgt
      have hdiv_pos : 0 < 1 + ρ' / (1 + lam) := by
        have : 0 ≤ ρ' / (1 + lam) := div_nonneg hρ'_pos.le (by linarith [hlam.1])
        linarith
      have hlog : Real.log (1 + ρ' / (1 + lam)) ≤ Real.log (1 + ρSeq n / (1 + lam)) :=
        Real.log_le_log hdiv_pos (by
          have : ρ' / (1 + lam) ≤ ρSeq n / (1 + lam) :=
            div_le_div_of_nonneg_right hgt'.le (by linarith [hlam.1])
          linarith)
      nlinarith [hlam.1]
    nlinarith

/-- Sequential limit of $\mathcal{E}(n, R, \rho_n) \to 1$ when $\rho_n \to \rho \ge 0$ with
$\log_2(1 + \rho) < R$ (used in Appendix D, `main.tex:2601--2605`, including when $\rho = 0$ and
$\rho_n \to 0^+$). -/
theorem tendsto_blockErrorBound_seq_of_gt_capacity {R ρ : ℝ} {ρSeq : ℕ → ℝ}
    (hρ : 0 ≤ ρ) (hR : awgnCapacity ρ < R) (hconv : Tendsto ρSeq atTop (𝓝 ρ)) :
    Tendsto (fun n : ℕ ↦ blockErrorBound (n : ℝ) R (ρSeq n)) atTop (𝓝 1) := by
  have hthresh : ρ < (2 : ℝ) ^ R - 1 := by
    rw [awgnCapacity_def] at hR
    have := (Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)).mp hR
    linarith
  let ρ' : ℝ := (ρ + ((2 : ℝ) ^ R - 1)) / 2
  have hρ'_def : ρ' = (ρ + ((2 : ℝ) ^ R - 1)) / 2 := rfl
  have hρ_lt : ρ < ρ' := by linarith [hρ'_def]
  have hρ'_pos : 0 < ρ' := by linarith [hρ'_def]
  have hR_gt : awgnCapacity ρ' < R := by
    rw [awgnCapacity_def, Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
    linarith [hρ'_def]
  let δ : ℝ := R - awgnCapacity ρ'
  have hδ_def : δ = R - awgnCapacity ρ' := rfl
  have hδ : 0 < δ := sub_pos.mpr hR_gt
  let M : ℝ := Real.sqrt (awgnTotalVar ρ')
  have hM : 0 < M := Real.sqrt_pos.mpr (awgnTotalVar_pos hρ'_pos)
  have hlow : Tendsto (fun n : ℕ ↦ min (1 : ℝ) (stdNormalCDF (Real.sqrt (n : ℝ) * δ / M)))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * δ / M) atTop atTop :=
      ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hδ).atTop_div_const hM
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min (tendsto_stdNormalCDF_atTop.comp harg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ blockErrorBound_le_one _ _ _)
  filter_upwards [Ici_mem_atTop 1, hconv.eventually (Iio_mem_nhds hρ_lt)] with n hn hlt
  have hlt' : ρSeq n < ρ' := hlt
  rcases le_or_gt (ρSeq n) 0 with hnp | hpos
  · rw [blockErrorBound_of_nonpos_right _ _ hnp]
    exact min_le_left _ _
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [blockErrorBound_def, normalErrorBound_of_pos hn_pos hpos,
      expErrorBound_of_pos hn_pos hpos]
    have hcap_le : awgnCapacity (ρSeq n) ≤ awgnCapacity ρ' := by
      rw [awgnCapacity_def, awgnCapacity_def]
      exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    have hexp_eq : Real.exp (-(n : ℝ) * gallagerExp R (ρSeq n)) = 1 := by
      rw [gallagerExp_eq_zero_of_capacity_le hpos.le (hcap_le.trans hR_gt.le), mul_zero,
        Real.exp_zero]
    rw [hexp_eq, min_eq_left (min_le_left _ _)]
    refine min_le_min le_rfl ?_
    have hv_le : Real.sqrt (awgnTotalVar (ρSeq n)) ≤ M := by
      apply Real.sqrt_le_sqrt
      rw [awgnTotalVar_def, awgnTotalVar_def]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hv_pos : 0 < Real.sqrt (awgnTotalVar (ρSeq n)) :=
      Real.sqrt_pos.mpr (awgnTotalVar_pos hpos)
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) / (2 * Real.sqrt (n : ℝ)) :=
      div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)) (by positivity)
    have hnum_ge : Real.sqrt (n : ℝ) * δ ≤ Real.sqrt (n : ℝ) * (R - awgnCapacity (ρSeq n)) +
        Real.logb 2 (n : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
      have hdiff_le : δ ≤ R - awgnCapacity (ρSeq n) := by linarith [hδ_def]
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hquot : Real.sqrt (n : ℝ) * δ / M ≤
        (Real.sqrt (n : ℝ) * (R - awgnCapacity (ρSeq n)) +
          Real.logb 2 (n : ℝ) / (2 * Real.sqrt (n : ℝ))) /
          Real.sqrt (awgnTotalVar (ρSeq n)) := by
      calc Real.sqrt (n : ℝ) * δ / M
          ≤ Real.sqrt (n : ℝ) * δ / Real.sqrt (awgnTotalVar (ρSeq n)) :=
            div_le_div_of_nonneg_left (by positivity) hv_pos hv_le
        _ ≤ _ := div_le_div_of_nonneg_right hnum_ge hv_pos.le
    have hcdf := monotone_stdNormalCDF hquot
    have htwo_nn : (0 : ℝ) ≤ 2 / Real.sqrt (n : ℝ) := by positivity
    linarith

end Papers.arxiv_2602_24225
