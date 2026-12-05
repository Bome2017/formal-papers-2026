module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "On the
   integro-differential equation arising in the ruin problem for annuity payment models",
   arXiv:2601.01447v1, https://arxiv.org/abs/2601.01447v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01447.CanonicalReserve
public import Papers.arxiv_2601_01447.GlobalReducedIDE
public import Papers.arxiv_2601_01447.InteriorVolterra
public import Papers.arxiv_2601_01447.MartingaleVerification
public import Papers.arxiv_2601_01447.Model
public import Papers.arxiv_2601_01447.ReserveModel
public import Papers.arxiv_2601_01447.RuinProbability
public import Papers.arxiv_2601_01447.SurvivalCandidate
public import Papers.arxiv_2601_01447.TailIDE

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Theorem, Canonical Witness, and Source Discrepancy Counterexamples

Top-level assembly for Platon Promyslov's *"On the integro-differential equation arising in the
ruin problem for annuity payment models"* (`arXiv:2601.01447`):

1. `main_theorem` and `main_theorem_asymptotic_constant`: Theorem `\ref{main}`, establishing that
   for any valid `AnnuityParams` `p` with $\gamma > 1$, valid jump-size distribution $\nu$, and
   valid stochastic reserve model `m`, the infinite-horizon survival probability
   $\Phi = \mathrm{infSurvivalProb}\;p\;m$ lies in $C([0, \infty)) \cap C^2((0, \infty))$,
   satisfies the second-order ruin integro-differential equation (\ref{int-diff}) with boundary
   conditions $\Phi(0) = 0$ and $\Phi(\infty) = 1$, and satisfies the exact power-law ruin
   asymptotic $\lim_{u \to \infty} u^{\gamma - 1}\Psi(u) = C > 0$ with
   $C = \big((\gamma - 1) \int_0^\infty \hat{g}(y)\,dy\big)^{-1}$.
2. `main_theorem_canonical_witness`: non-vacuity instantiation of `main_theorem` on the canonical
   product-space realization `canonicalReserveModel standardAnnuityParams (expMeasure 1)`.
3. Genuine-carrier counterexamples documenting the four compiled TeX errata in
   `arXiv:2601.01447v1` (`erratum_line142_gamma_factor_two`,
   `erratum_line268_interiorSourceH_zero`, `erratum_line304_volterraKernel_bound`, and
   `erratum_line343_discountBase_vol`).

## Main declarations

* `Papers.«arxiv-2601.01447».main_theorem_asymptotic_constant`,
  `Papers.«arxiv-2601.01447».main_theorem`,
  `Papers.«arxiv-2601.01447».main_theorem_canonical_witness`,
  `Papers.«arxiv-2601.01447».erratum_line142_gamma_factor_two`,
  `Papers.«arxiv-2601.01447».erratum_line268_interiorSourceH_zero`,
  `Papers.«arxiv-2601.01447».erratum_line304_volterraKernel_bound`,
  `Papers.«arxiv-2601.01447».erratum_line343_discountBase_vol`.

## Source correspondence

* Section 1, Theorem \ref{main} (lines 139–144) and Section 3 (line 379):
  `main_theorem`, `main_theorem_asymptotic_constant`, `main_theorem_canonical_witness`.
* Section 1, Theorem \ref{main} (line 142): `erratum_line142_gamma_factor_two`.
* Section 2, Lemma 2 proof (eq. (\ref{H0}), line 268): `erratum_line268_interiorSourceH_zero`.
* Section 2, Lemma 2 proof (line 304): `erratum_line304_volterraKernel_bound`.
* Section 3, Lemma 3 proof (line 343): `erratum_line343_discountBase_vol`.

## Formalization notes

* Line 142 omits the factor $2$ in the numerator of $\gamma$: verified in
  `erratum_line142_gamma_factor_two`.
* Line 268 (`\ref{H0}`) asserts $H(0) > 0$, failing when $\nu = \delta_1$ and $u_0 = 3$: verified
  in `erratum_line268_interiorSourceH_zero`.
* Line 304 asserts $K(u, y) \le \frac{\mu}{\gamma - 1} y^{\gamma - 1}$ for $0 < u \le y \le u_0$,
  failing at $u = 1/4$, $y = 1/2$ for `standardAnnuityParams` and $\nu = \delta_1$: verified in
  `erratum_line304_volterraKernel_bound`.
* Line 343 writes $\sigma\,dW_t$ instead of $\kappa\sigma\,dW_t$ in the SDE for $Z_t$: verified in
  `erratum_line343_discountBase_vol`.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2601_01447

/-! ### 1. Main Theorem (`\ref{main}`) -/

/-- Explicit integral formula for the asymptotic ruin constant $C$ in Theorem \ref{main}
(Section 1, lines 143–146 and Section 3, line 379):
$$C = \left((\gamma - 1) \int_0^\infty \hat{g}(y)\,dy\right)^{-1} > 0,$$
with $\lim_{u \to \infty} u^{\gamma - 1} \Psi(u) = C$. -/
theorem main_theorem_asymptotic_constant {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma) {u₀ : ℝ} (hu₀ : p.mu * ∫ y, y ∂ν < u₀)
    {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) :
    0 < ((p.gamma - 1) *
        ∫ y in Ioi (0 : ℝ), globalReducedSolution p hp hν hγ hu₀ y)⁻¹ ∧
      Tendsto (fun u ↦ u ^ (p.gamma - 1) * infRuinProb p m u) atTop
        (𝓝 (((p.gamma - 1) *
          ∫ y in Ioi (0 : ℝ), globalReducedSolution p hp hν hγ hu₀ y)⁻¹)) := by
  have hγ1 : 0 < p.gamma - 1 := sub_pos.mpr hγ
  have hint_pos : 0 < ∫ y in Ioi (0 : ℝ), globalReducedSolution p hp hν hγ hu₀ y :=
    integral_globalReducedSolution_pos hp hν hγ hu₀
  have hC_pos : 0 < ((p.gamma - 1) *
      ∫ y in Ioi (0 : ℝ), globalReducedSolution p hp hν hγ hu₀ y)⁻¹ :=
    inv_pos.mpr (mul_pos hγ1 hint_pos)
  have hPhi_eq : infSurvivalProb p m = survivalCandidate p hp hν hγ hu₀ :=
    funext fun u ↦
      (survivalCandidate_eq_infSurvivalProb (hp := hp) (hν := hν) (hγ := hγ) (hu₀ := hu₀)
        (hm := hm) (u := u)).symm
  have hPsi_eq : infRuinProb p m = fun u ↦ 1 - survivalCandidate p hp hν hγ hu₀ u := by
    ext u
    have hsum := infSurvivalProb_add_infRuinProb hν hm u
    rw [hPhi_eq] at hsum
    linarith
  rw [hPsi_eq]
  exact ⟨hC_pos, tendsto_one_sub_survivalCandidate_asymptotic hp hν hγ hu₀⟩

/-- **Theorem \ref{main}**: Suppose that $F(0) = \nu((-\infty, 0]) = 0$, $\mathbb{E}[\xi] < \infty$,
and $\gamma := \frac{2((a - r)\kappa + r)}{\kappa^2 \sigma^2} > 1$. Then for every valid filtered
stochastic reserve model `m`, the infinite-horizon survival probability $\Phi(u)$ belongs to
$C([0, \infty)) \cap C^2((0, \infty))$, satisfies the second-order ruin integro-differential
equation (\ref{int-diff}) on $(0, \infty)$ with boundary conditions $\Phi(0) = 0$ and
$\Phi(\infty) = 1$, and there exists a constant $C > 0$ such that
$\lim_{u \to \infty} u^{\gamma - 1}\Psi(u) = C$. -/
theorem main_theorem {Ω : Type*} [MeasurableSpace Ω]
    {p : AnnuityParams} (hp : IsValidAnnuityParams p)
    {ν : Measure ℝ} (hν : IsValidJumpMeasure ν)
    (hγ : 1 < p.gamma)
    {m : ReserveModel Ω} (hm : IsValidReserveModel p ν m) :
    ContinuousOn (infSurvivalProb p m) (Ici 0) ∧
      ContDiffOn ℝ 2 (infSurvivalProb p m) (Ioi 0) ∧
      SatisfiesRuinsIDE p ν (infSurvivalProb p m) ∧
      infSurvivalProb p m 0 = 0 ∧
      Tendsto (infSurvivalProb p m) atTop (𝓝 1) ∧
      ∃ C > 0, Tendsto (fun u ↦ u ^ (p.gamma - 1) * infRuinProb p m u) atTop (𝓝 C) := by
  let u₀ : ℝ := tailThreshold p ν
  have hu₀ : p.mu * ∫ y, y ∂ν < u₀ := tailThreshold_gt p ν
  have hPhi_eq : infSurvivalProb p m = survivalCandidate p hp hν hγ hu₀ :=
    funext fun u ↦
      (survivalCandidate_eq_infSurvivalProb (hp := hp) (hν := hν) (hγ := hγ) (hu₀ := hu₀)
        (hm := hm) (u := u)).symm
  obtain ⟨hC_pos, hlim_ruin⟩ := main_theorem_asymptotic_constant hp hν hγ hu₀ hm
  refine ⟨?_, ?_, ?_, ?_, ?_, _, hC_pos, hlim_ruin⟩
  · rw [hPhi_eq]
    exact (survivalCandidate_continuous hp hν hγ hu₀).continuousOn
  · rw [hPhi_eq]
    exact survivalCandidate_contDiffOn hp hν hγ hu₀
  · rw [hPhi_eq]
    exact survivalCandidate_satisfiesRuinsIDE hp hν hγ hu₀
  · rw [hPhi_eq]
    exact survivalCandidate_zero hp hν hγ hu₀
  · rw [hPhi_eq]
    exact tendsto_survivalCandidate_atTop hp hν hγ hu₀

/-! ### 2. Non-Vacuity Canonical Product-Space Witness -/

/-- Non-vacuity witness instantiating Theorem \ref{main} on the canonical product-space reserve
model `canonicalReserveModel standardAnnuityParams (expMeasure 1)` with parameters
$(c, \kappa, a, r, \sigma, \lambda) = (1, 1, 2, 0, 1, 1)$ ($\gamma = 4 > 1$) and unit exponential
jump sizes $\nu = \mathrm{Exp}(1)$. -/
theorem main_theorem_canonical_witness :
    ContinuousOn
        (infSurvivalProb standardAnnuityParams
          (canonicalReserveModel standardAnnuityParams (expMeasure 1)))
        (Ici 0) ∧
      ContDiffOn ℝ 2
        (infSurvivalProb standardAnnuityParams
          (canonicalReserveModel standardAnnuityParams (expMeasure 1)))
        (Ioi 0) ∧
      SatisfiesRuinsIDE standardAnnuityParams (expMeasure 1)
        (infSurvivalProb standardAnnuityParams
          (canonicalReserveModel standardAnnuityParams (expMeasure 1))) ∧
      infSurvivalProb standardAnnuityParams
        (canonicalReserveModel standardAnnuityParams (expMeasure 1)) 0 = 0 ∧
      Tendsto
        (infSurvivalProb standardAnnuityParams
          (canonicalReserveModel standardAnnuityParams (expMeasure 1)))
        atTop (𝓝 1) ∧
      ∃ C > 0, Tendsto
        (fun u ↦ u ^ (standardAnnuityParams.gamma - 1) *
          infRuinProb standardAnnuityParams
            (canonicalReserveModel standardAnnuityParams (expMeasure 1)) u)
        atTop (𝓝 C) :=
  main_theorem isValidAnnuityParams_standard (isValidJumpMeasure_expMeasure zero_lt_one)
    gamma_standardAnnuityParams
    (canonicalReserveModel_isValid isValidAnnuityParams_standard
      (isValidJumpMeasure_expMeasure zero_lt_one))

/-! ### 3. Genuine-Carrier Counterexamples for Compiled Source Discrepancies -/

private lemma standardAnnuityParams_eq : standardAnnuityParams = ⟨1, 1, 2, 0, 1, 1⟩ := rfl

private lemma isValidJumpMeasure_dirac_one : IsValidJumpMeasure (Measure.dirac (1 : ℝ)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Iic,
      indicator_of_notMem (by norm_num : (1 : ℝ) ∉ Iic 0)]
  · exact integrable_dirac (by simp)

/-- Erratum 1 (Theorem \ref{main}, line 142): the printed formula
$((a - r)\kappa + r)/(\kappa^2 \sigma^2)$ omits the factor of $2$ in the numerator required by
Section 2 (line 166) and the power-law decay exponent $-\gamma + 1$. On `standardAnnuityParams`
($p.\gamma = 4$), the misprinted formula gives $2 \ne 4$, and on the valid parameter tuple
$(c, \kappa, a, r, \sigma, \lambda) = (1, 1, 3/4, 0, 1, 1)$ we have $p.\gamma = 3/2 > 1$ while
the unscaled ratio is $3/4 \le 1$. -/
theorem erratum_line142_gamma_factor_two :
    ((standardAnnuityParams.a - standardAnnuityParams.r) * standardAnnuityParams.κ +
        standardAnnuityParams.r) /
      (standardAnnuityParams.κ ^ 2 * standardAnnuityParams.σ ^ 2) ≠
        standardAnnuityParams.gamma ∧
      ∃ p : AnnuityParams, IsValidAnnuityParams p ∧ 1 < p.gamma ∧
        ((p.a - p.r) * p.κ + p.r) / (p.κ ^ 2 * p.σ ^ 2) ≤ 1 := by
  refine ⟨?_, ⟨1, 1, 3 / 4, 0, 1, 1⟩, ?_, ?_, ?_⟩
  · rw [standardAnnuityParams_eq]
    norm_num [AnnuityParams.gamma_def]
  · rw [isValidAnnuityParams_iff]
    norm_num
  · norm_num [AnnuityParams.gamma_def]
  · norm_num

/-- Erratum 2 (Section 2, eq. (\ref{H0}), line 268): the paper asserts $H(0) > 0$, which fails
when the jump distribution is supported inside $(0, u_0]$. For $p = \mathrm{standardAnnuityParams}$,
$\nu = \delta_1$, and $u_0 = \mu \mathbb{E}[\xi] + 1 = 3$, every $y > u_0$ satisfies
$\bar{F}(y - 0) = \delta_1((y, \infty)) = 0$, so $H(0) = 0$. -/
theorem erratum_line268_interiorSourceH_zero :
    IsValidJumpMeasure (Measure.dirac (1 : ℝ)) ∧
      standardAnnuityParams.mu * ∫ y, y ∂(Measure.dirac (1 : ℝ)) <
        tailThreshold standardAnnuityParams (Measure.dirac (1 : ℝ)) ∧
      interiorSourceH standardAnnuityParams (Measure.dirac (1 : ℝ))
        (tailThreshold standardAnnuityParams (Measure.dirac (1 : ℝ))) 0 = 0 := by
  refine ⟨isValidJumpMeasure_dirac_one, tailThreshold_gt _ _, ?_⟩
  have hu₀_eq : tailThreshold standardAnnuityParams (Measure.dirac (1 : ℝ)) = 3 := by
    rw [tailThreshold_def, integral_dirac, standardAnnuityParams_eq]
    norm_num [AnnuityParams.mu_def]
  rw [interiorSourceH_apply, hu₀_eq]
  have hint0 : (∫ y in Ioi (3 : ℝ),
      tailSolution standardAnnuityParams (Measure.dirac 1) 3 y *
        tailCdf (Measure.dirac 1) (y - 0)) = 0 := by
    calc (∫ y in Ioi (3 : ℝ),
          tailSolution standardAnnuityParams (Measure.dirac 1) 3 y *
            tailCdf (Measure.dirac 1) (y - 0))
        = ∫ _ in Ioi (3 : ℝ), (0 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 3 < y) ↦ ?_
          have hnot : (1 : ℝ) ∉ Ioi (y - 0) := by
            simp only [mem_Ioi, sub_zero, not_lt]
            linarith
          rw [tailCdf_def, Measure.real_def, Measure.dirac_apply' _ measurableSet_Ioi,
            indicator_of_notMem hnot]
          simp
      _ = 0 := integral_zero _ _
  rw [hint0, mul_zero]

/-- Erratum 3 (Section 2, Lemma 2 proof, line 304): the paper asserts
$K(u, y) \le \frac{\mu}{\gamma - 1} y^{\gamma - 1}$ for $0 < u \le y \le u_0$. For
$p = \mathrm{standardAnnuityParams}$ ($\gamma = 4$, $\alpha = 2$, $\mu = 2$), $\nu = \delta_1$,
$u = 1/4$, and $y = 1/2 \le u_0 = 3$, the right-hand side equals $1/12$, whereas
$K(1/4, 1/2) \ge 8 e^{-4} > 8/81 > 1/12$. -/
theorem erratum_line304_volterraKernel_bound :
    (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 / 2 ∧
      (1 / 2 : ℝ) ≤ tailThreshold standardAnnuityParams (Measure.dirac (1 : ℝ)) ∧
      ¬ (volterraKernel standardAnnuityParams (Measure.dirac (1 : ℝ)) (1 / 4) (1 / 2) ≤
        (standardAnnuityParams.mu / (standardAnnuityParams.gamma - 1)) *
          (1 / 2 : ℝ) ^ (standardAnnuityParams.gamma - 1)) := by
  have hu₀_eq : tailThreshold standardAnnuityParams (Measure.dirac (1 : ℝ)) = 3 := by
    rw [tailThreshold_def, integral_dirac, standardAnnuityParams_eq]
    norm_num [AnnuityParams.mu_def]
  refine ⟨by norm_num, by norm_num, by rw [hu₀_eq]; norm_num, not_le.mpr ?_⟩
  have hp_gamma : standardAnnuityParams.gamma = 4 := by
    rw [standardAnnuityParams_eq]
    norm_num [AnnuityParams.gamma_def]
  have hp_alpha : standardAnnuityParams.alpha = 2 := by
    rw [standardAnnuityParams_eq]
    norm_num [AnnuityParams.alpha_def]
  have hp_mu : standardAnnuityParams.mu = 2 := by
    rw [standardAnnuityParams_eq]
    norm_num [AnnuityParams.mu_def]
  have hrhs : (standardAnnuityParams.mu / (standardAnnuityParams.gamma - 1)) *
      (1 / 2 : ℝ) ^ (standardAnnuityParams.gamma - 1) = 1 / 12 := by
    rw [hp_mu, hp_gamma, show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hrhs, volterraKernel_apply, integratingFactor_def, hp_mu, hp_gamma, hp_alpha]
  have hM : (1 / 4 : ℝ) ^ (4 : ℝ) * Real.exp (2 / (1 / 4)) = (1 / 256) * Real.exp 8 := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hM]
  have hint_eq : (∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ),
        t ^ ((4 : ℝ) - 2) * Real.exp (2 / t) *
          tailCdf (Measure.dirac (1 : ℝ)) (1 / 2 - t)) =
      ∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ), t ^ (2 : ℕ) * Real.exp (2 / t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ht
    have hmem : (1 : ℝ) ∈ Ioi (1 / 2 - t) := by
      simp only [mem_Ioi]
      linarith [ht.1]
    have htail : tailCdf (Measure.dirac (1 : ℝ)) (1 / 2 - t) = 1 := by
      rw [tailCdf_def, Measure.real_def, Measure.dirac_apply_of_mem hmem]
      simp
    rw [htail, mul_one, show (4 : ℝ) - 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [hint_eq]
  have hψ_cont : ContinuousOn (fun t : ℝ ↦ t ^ (2 : ℕ) * Real.exp (2 / t))
      (uIcc (1 / 4) (1 / 2)) := by
    refine (continuousOn_pow 2).mul (Real.continuous_exp.comp_continuousOn ?_)
    refine continuousOn_const.div continuousOn_id fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ht
    linarith [ht.1]
  have hint_ge : (1 / 2 - 1 / 4) * ((1 / 16 : ℝ) * Real.exp 4) ≤
      ∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ), t ^ (2 : ℕ) * Real.exp (2 / t) := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_const (μ := volume) (c := (1 / 16 : ℝ) * Real.exp 4))
      hψ_cont.intervalIntegrable fun t ht ↦ ?_
    · simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
    · have ht_pos : 0 < t := by linarith [ht.1]
      have hsq : (1 / 16 : ℝ) ≤ t ^ (2 : ℕ) := by nlinarith [ht.1]
      have hexp : Real.exp 4 ≤ Real.exp (2 / t) :=
        Real.exp_le_exp.mpr (by rw [le_div_iff₀ ht_pos]; linarith [ht.2])
      exact mul_le_mul hsq hexp (Real.exp_pos 4).le (sq_nonneg t)
  have hexp8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by
    rw [← Real.exp_add]
    norm_num
  have hexp4_pos : 0 < Real.exp 4 := Real.exp_pos 4
  have hexp4_lt : Real.exp 4 < 81 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hpow : (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
    norm_num at hpow
    exact hpow
  have hpre_pos : 0 < (2 : ℝ) / ((1 / 256) * Real.exp 8) := by positivity
  have hlow : 8 / Real.exp 4 ≤
      (2 / ((1 / 256) * Real.exp 8)) *
        ∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ), t ^ (2 : ℕ) * Real.exp (2 / t) := by
    calc 8 / Real.exp 4
        = (2 / ((1 / 256) * (Real.exp 4 * Real.exp 4))) *
            ((1 / 2 - 1 / 4) * ((1 / 16 : ℝ) * Real.exp 4)) := by
          field_simp [hexp4_pos.ne']
          ring
      _ = (2 / ((1 / 256) * Real.exp 8)) *
            ((1 / 2 - 1 / 4) * ((1 / 16 : ℝ) * Real.exp 4)) := by
          rw [hexp8]
      _ ≤ (2 / ((1 / 256) * Real.exp 8)) *
            ∫ t in (1 / 4 : ℝ)..(1 / 2 : ℝ), t ^ (2 : ℕ) * Real.exp (2 / t) :=
          mul_le_mul_of_nonneg_left hint_ge hpre_pos.le
  have hlt : (1 / 12 : ℝ) < 8 / Real.exp 4 := by
    rw [div_lt_div_iff₀ (by norm_num) hexp4_pos]
    linarith
  exact hlt.trans_le hlow

/-- Erratum 4 (Section 3, Lemma 3 proof, line 343): the informal display for $dZ_t$ writes
$\sigma\,dW_t$ instead of $\kappa\sigma\,dW_t$, omitting the risky allocation fraction $\kappa$.
For the valid parameter tuple $(c, \kappa, a, r, \sigma, \lambda) = (1, 2, 2, 0, 1, 1)$
($\gamma = 2 > 1$), the true diffusion coefficient is
$p.\mathrm{vol} = \kappa\sigma = 2 \ne 1 = p.\sigma$. -/
theorem erratum_line343_discountBase_vol :
    IsValidAnnuityParams ⟨1, 2, 2, 0, 1, 1⟩ ∧
      1 < (⟨1, 2, 2, 0, 1, 1⟩ : AnnuityParams).gamma ∧
      (⟨1, 2, 2, 0, 1, 1⟩ : AnnuityParams).vol =
        (⟨1, 2, 2, 0, 1, 1⟩ : AnnuityParams).κ * (⟨1, 2, 2, 0, 1, 1⟩ : AnnuityParams).σ ∧
      (⟨1, 2, 2, 0, 1, 1⟩ : AnnuityParams).vol ≠
        (⟨1, 2, 2, 0, 1, 1⟩ : AnnuityParams).σ := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [isValidAnnuityParams_iff]
    norm_num
  · norm_num [AnnuityParams.gamma_def]
  · norm_num [AnnuityParams.vol_def]

end Papers.arxiv_2601_01447

end

end
