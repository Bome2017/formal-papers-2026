module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "MISO
   Downlink with Fluid Antenna Multiple Access", arXiv:2605.23260 (v1),
   https://arxiv.org/abs/2605.23260. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.BetaPrime.Basic
public import TauCeti.Probability.Distributions.BetaPrime.Gamma
public import TauCeti.Probability.Distributions.BetaPrime.Moments
public import TauCeti.Probability.Distributions.Binomial.Tail
public import TauCeti.Probability.Distributions.Gamma.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Per-Port Statistical SIR Analysis and Cross-Port Correlation

This module formalizes the per-port signal-to-interference ratio (SIR) distribution, closed-form
finite-sum cumulative distribution function (CDF) representations, and cross-port SIR correlation
analysis for a multi-user multiple-input single-output (MISO) downlink system with Fluid Antenna
Multiple Access (FAMA) under maximum-ratio transmission (MRT) and zero-forcing (ZF) linear
precoding under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23260.PrecoderScheme` and `Papers.arxiv_2605_23260.effectiveDim`:
  linear precoding scheme tag (`.mrt` or `.zf`) and effective desired-signal dimension
  $M_{\mathrm{eff}} = M$ for MRT and $M_{\mathrm{eff}} = M - U + 1$ for ZF.
* `Papers.arxiv_2605_23260.hasLaw_sir_betaPrimeMeasure`,
  `Papers.arxiv_2605_23260.hasLaw_mrtSir_betaPrimeMeasure`,
  `Papers.arxiv_2605_23260.hasLaw_zfSir_betaPrimeMeasure`, and
  `Papers.arxiv_2605_23260.betaPrimePDFReal_eq_div_beta`:
  Beta-prime law and density of the per-port SIR $X_{u,k} = U_k / V_k$ from independent Gamma
  desired-signal and interference powers.
* `Papers.arxiv_2605_23260.singlePortOutage`, `Papers.arxiv_2605_23260.mrtSirCdf`,
  `Papers.arxiv_2605_23260.zfSirCdf`, `Papers.arxiv_2605_23260.schemeSirCdf`,
  `Papers.arxiv_2605_23260.prob_lt_eq_singlePortOutage`, and
  `Papers.arxiv_2605_23260.prob_ge_eq_one_sub_singlePortOutage`:
  per-port SIR CDF and outage probability $I_{\gamma/(1+\gamma)}(a, b)$ together with exact
  measure-theoretic probability identities.
* `Papers.arxiv_2605_23260.regularizedIncompleteBeta_nat_eq_one_sub_sum`,
  `Papers.arxiv_2605_23260.singlePortOutage_nat_eq_finiteSum`,
  `Papers.arxiv_2605_23260.mrtSirCdf_eq_finiteSum`,
  `Papers.arxiv_2605_23260.zfSirCdf_eq_finiteSum`, and
  `Papers.arxiv_2605_23260.mrtSirCdf_lt_zfSirCdf`:
  closed-form finite-sum binomial representations of the incomplete Beta and per-port SIR CDFs
  and strict stochastic dominance of MRT over ZF per-port SIR.
* `Papers.arxiv_2605_23260.rhoU`, `Papers.arxiv_2605_23260.decomposedGain`,
  `Papers.arxiv_2605_23260.integral_decomposedGain`,
  `Papers.arxiv_2605_23260.variance_decomposedGain`,
  `Papers.arxiv_2605_23260.covariance_decomposedGain`, and
  `Papers.arxiv_2605_23260.covariance_decomposedGain_div_eq_rhoU`:
  cross-port desired-signal gain correlation $\rho_U(k, \ell)$ and its common-component additive
  Gamma model.
* `Papers.arxiv_2605_23260.rhoX`, `Papers.arxiv_2605_23260.linearizedSirVar`,
  `Papers.arxiv_2605_23260.linearizedSirCov`, `Papers.arxiv_2605_23260.mrtRhoX`,
  `Papers.arxiv_2605_23260.zfRhoX`, `Papers.arxiv_2605_23260.rhoX_lt_rhoX_iff`,
  `Papers.arxiv_2605_23260.mrtRhoX_lt_zfRhoX_iff`,
  `Papers.arxiv_2605_23260.mrtRhoX_lt_zfRhoX_benchmark_M8_U4`, and
  `Papers.arxiv_2605_23260.counterexample_mrtRhoX_gt_zfRhoX_M4_U4`:
  first-order Taylor linearized cross-port SIR correlation $\rho_X(k, \ell)$ and the exact
  regime characterization comparing MRT and ZF cross-port SIR correlation.

## Source correspondence

* Section III.A.1, Eqs. (24)–(29): `hasLaw_sir_betaPrimeMeasure`, `betaPrimePDFReal_eq_div_beta`,
  `singlePortOutage`, `singlePortOutage_eq_integral_div_beta`, `mrtSirCdf`,
  `regularizedIncompleteBeta_nat_eq_one_sub_sum`, `singlePortOutage_nat_eq_finiteSum`,
  `mrtSirCdf_eq_finiteSum`.
* Section III.B.1, Eqs. (37)–(38) & Remark 1: `zfSirCdf`, `zfSirCdf_eq_finiteSum`,
  `singlePortOutage_add_one_left_lt`, `singlePortOutage_strictAnti_nat_left`,
  `mrtSirCdf_lt_zfSirCdf`.
* Section IV.A, Eq. (39) & effective dimension display: `PrecoderScheme`, `effectiveDim`,
  `schemeSirCdf`.
* Section IV.C, Lemmas 1–2, Eqs. (42)–(43) & Appendices B–C, Eqs. (65)–(88): `rhoU`,
  `decomposedGain`, `integral_of_hasLaw_gammaMeasure_unit`,
  `variance_of_hasLaw_gammaMeasure_unit`, `integral_sq_of_hasLaw_gammaMeasure_unit`,
  `integral_sq_div_variance_of_hasLaw_gammaMeasure_unit`, `integral_decomposedGain`,
  `variance_decomposedGain`, `covariance_decomposedGain`,
  `covariance_decomposedGain_div_eq_rhoU`, `rhoX`, `linearizedSirVar`, `linearizedSirCov`,
  `linearizedSirCov_div_sqrt_var_eq`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Papers.arxiv_2605_23260

/-! ### 1. Precoder Scheme and Effective Signal Dimension -/

/-- Linear precoding scheme at the base station: maximum-ratio transmission (`.mrt`) or
zero-forcing (`.zf`). -/
inductive PrecoderScheme : Type
  | mrt
  | zf

/-- Effective desired-signal dimension $M_{\mathrm{eff}}$ determined by the linear precoder:
$M$ for MRT and $M - U + 1$ for ZF. -/
@[expose, nolint defsWithUnderscore]
def effectiveDim (scheme : PrecoderScheme) (M U : ℕ) : ℕ :=
  match scheme with
  | .mrt => M
  | .zf => M - U + 1

/-- Definitional expansion of `effectiveDim`. -/
theorem effectiveDim_def (scheme : PrecoderScheme) (M U : ℕ) :
    effectiveDim scheme M U =
      match scheme with
      | .mrt => M
      | .zf => M - U + 1 := rfl

/-- Under MRT precoding, the effective desired-signal dimension is the full array size $M$. -/
@[simp]
theorem effectiveDim_mrt (M U : ℕ) : effectiveDim .mrt M U = M := rfl

/-- Under ZF precoding, the effective desired-signal dimension is $M - U + 1$. -/
@[simp]
theorem effectiveDim_zf (M U : ℕ) : effectiveDim .zf M U = M - U + 1 := rfl

/-- When $1 \le U \le M$, the effective signal dimension is strictly positive for both MRT and
ZF precoding. -/
theorem effectiveDim_pos (scheme : PrecoderScheme) {M U : ℕ} (hU : 1 ≤ U) (hUM : U ≤ M) :
    0 < effectiveDim scheme M U := by
  cases scheme <;> simp
  omega

/-- For multi-user operation $1 < U \le M$, ZF strictly reduces the effective signal dimension
relative to MRT. -/
theorem effectiveDim_zf_lt_mrt {M U : ℕ} (hU : 1 < U) (hUM : U ≤ M) :
    effectiveDim .zf M U < effectiveDim .mrt M U := by
  simp
  omega

/-- The array-gain reduction from MRT to ZF equals the number of co-channel interferers
$L = U - 1$. -/
theorem effectiveDim_mrt_sub_zf {M U : ℕ} (hU : 1 ≤ U) (hUM : U ≤ M) :
    effectiveDim .mrt M U - effectiveDim .zf M U = U - 1 := by
  simp
  omega

/-! ### 2. Per-Port SIR Beta-Prime Law, PDF, and CDF -/

private instance (a b : ℝ) : NullSingletonClass (TauCeti.Probability.betaPrimeMeasure a b) := by
  rw [TauCeti.Probability.betaPrimeMeasure_eq_withDensity]
  infer_instance

/-- If the desired-signal power $U_k \sim \Gamma(a, 1)$ and interference power
$V_k \sim \Gamma(b, 1)$ are independent with positive shape parameters $a, b > 0$, their ratio
$X_{u,k} = U_k / V_k$ follows the Beta-prime distribution $\beta'(a, b)$. -/
theorem hasLaw_sir_betaPrimeMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U_k V_k : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hIndep : IndepFun U_k V_k P)
    (hU : HasLaw U_k (gammaMeasure a 1) P)
    (hV : HasLaw V_k (gammaMeasure b 1) P) :
    HasLaw (fun ω ↦ U_k ω / V_k ω) (TauCeti.Probability.betaPrimeMeasure a b) P :=
  TauCeti.Probability.hasLaw_betaPrime_of_gammaMeasure ha hb one_pos hIndep hU hV

/-- Under MRT precoding, if $U_k \sim \Gamma(M, 1)$ and $V_k \sim \Gamma(L, 1)$ are independent
with $1 \le M$ and $1 \le L$, the per-port SIR $U_k / V_k$ follows the Beta-prime law
$\beta'(M, L)$. -/
theorem hasLaw_mrtSir_betaPrimeMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U_k V_k : Ω → ℝ} {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    (hIndep : IndepFun U_k V_k P)
    (hU : HasLaw U_k (gammaMeasure (M : ℝ) 1) P)
    (hV : HasLaw V_k (gammaMeasure (L : ℝ) 1) P) :
    HasLaw (fun ω ↦ U_k ω / V_k ω) (TauCeti.Probability.betaPrimeMeasure (M : ℝ) (L : ℝ)) P := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast ( by omega : 0 < M )
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast ( by omega : 0 < L )
  exact hasLaw_sir_betaPrimeMeasure hM_pos hL_pos hIndep hU hV

/-- Under ZF precoding, if $U_k \sim \Gamma(M - U + 1, 1)$ and $V_k \sim \Gamma(L, 1)$ are
independent with $1 \le U \le M$ and $1 \le L$, the per-port SIR $U_k / V_k$ follows the
Beta-prime law $\beta'(M - U + 1, L)$. -/
theorem hasLaw_zfSir_betaPrimeMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U_k V_k : Ω → ℝ} {M U L : ℕ} (hU_pos : 1 ≤ U) (hUM : U ≤ M) (hL : 1 ≤ L)
    (hIndep : IndepFun U_k V_k P)
    (hU : HasLaw U_k (gammaMeasure ((M - U + 1 : ℕ) : ℝ) 1) P)
    (hV : HasLaw V_k (gammaMeasure (L : ℝ) 1) P) :
    HasLaw (fun ω ↦ U_k ω / V_k ω)
      (TauCeti.Probability.betaPrimeMeasure ((M - U + 1 : ℕ) : ℝ) (L : ℝ)) P := by
  have hMeff_pos : (0 : ℝ) < ((M - U + 1 : ℕ) : ℝ) := by
    exact_mod_cast effectiveDim_pos .zf hU_pos hUM
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast ( by omega : 0 < L )
  exact hasLaw_sir_betaPrimeMeasure hMeff_pos hL_pos hIndep hU hV

/-- For positive shape parameters $a, b > 0$ and argument $x > 0$, the real Beta-prime probability
density function is $f_X(x) = x^{a - 1} (1 + x)^{-(a + b)} / B(a, b)$. -/
theorem betaPrimePDFReal_eq_div_beta {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    TauCeti.Probability.betaPrimePDFReal a b x =
      x ^ (a - 1) * (1 + x) ^ (-(a + b)) / ProbabilityTheory.beta a b := by
  have hexp : -a - b = -(a + b) := by ring
  rw [TauCeti.Probability.betaPrimePDFReal_of_pos ha hb hx, hexp]

/-- Single-port SIR cumulative distribution function (outage probability)
$F_X(\gamma) = I_{\gamma / (1 + \gamma)}(a, b)$ for Beta-prime shape parameters $(a, b)$ and SIR
threshold $\gamma$. -/
@[expose, nolint defsWithUnderscore]
def singlePortOutage (a b gamma : ℝ) : ℝ :=
  TauCeti.regularizedIncompleteBeta a b (gamma / (1 + gamma))

/-- Definitional expansion of `singlePortOutage`. -/
theorem singlePortOutage_def (a b gamma : ℝ) :
    singlePortOutage a b gamma =
      TauCeti.regularizedIncompleteBeta a b (gamma / (1 + gamma)) := rfl

/-- Per-port SIR cumulative distribution function $F_X^{\mathrm{MRT}}(\gamma) =
I_{\gamma / (1 + \gamma)}(M, L)$ under MRT precoding. -/
@[expose, nolint defsWithUnderscore]
def mrtSirCdf (M L : ℕ) (gamma : ℝ) : ℝ :=
  singlePortOutage (M : ℝ) (L : ℝ) gamma

/-- Definitional expansion of `mrtSirCdf`. -/
theorem mrtSirCdf_def (M L : ℕ) (gamma : ℝ) :
    mrtSirCdf M L gamma = singlePortOutage (M : ℝ) (L : ℝ) gamma := rfl

/-- Per-port SIR cumulative distribution function $F_X^{\mathrm{ZF}}(\gamma) =
I_{\gamma / (1 + \gamma)}(M - U + 1, L)$ under ZF precoding. -/
@[expose, nolint defsWithUnderscore]
def zfSirCdf (M U L : ℕ) (gamma : ℝ) : ℝ :=
  singlePortOutage ((M - U + 1 : ℕ) : ℝ) (L : ℝ) gamma

/-- Definitional expansion of `zfSirCdf`. -/
theorem zfSirCdf_def (M U L : ℕ) (gamma : ℝ) :
    zfSirCdf M U L gamma = singlePortOutage ((M - U + 1 : ℕ) : ℝ) (L : ℝ) gamma := rfl

/-- Unified per-port SIR cumulative distribution function
$P_{\mathrm{out}}^{(1)}(\gamma) = I_{\gamma / (1 + \gamma)}(M_{\mathrm{eff}}, L)$ parameterized
by the precoding scheme. -/
@[expose, nolint defsWithUnderscore]
def schemeSirCdf (scheme : PrecoderScheme) (M U L : ℕ) (gamma : ℝ) : ℝ :=
  singlePortOutage (effectiveDim scheme M U : ℝ) (L : ℝ) gamma

/-- Definitional expansion of `schemeSirCdf`. -/
theorem schemeSirCdf_def (scheme : PrecoderScheme) (M U L : ℕ) (gamma : ℝ) :
    schemeSirCdf scheme M U L gamma =
      singlePortOutage (effectiveDim scheme M U : ℝ) (L : ℝ) gamma := rfl

/-- Under `.mrt`, `schemeSirCdf` reduces to `mrtSirCdf`. -/
@[simp]
theorem schemeSirCdf_mrt (M U L : ℕ) (gamma : ℝ) :
    schemeSirCdf .mrt M U L gamma = mrtSirCdf M L gamma := rfl

/-- Under `.zf`, `schemeSirCdf` reduces to `zfSirCdf`. -/
@[simp]
theorem schemeSirCdf_zf (M U L : ℕ) (gamma : ℝ) :
    schemeSirCdf .zf M U L gamma = zfSirCdf M U L gamma := rfl

/-- The single-port outage probability is always nonnegative. -/
theorem singlePortOutage_nonneg (a b gamma : ℝ) : 0 ≤ singlePortOutage a b gamma :=
  TauCeti.regularizedIncompleteBeta_nonneg a b (gamma / (1 + gamma))

/-- The single-port outage probability is at most $1$. -/
theorem singlePortOutage_le_one (a b gamma : ℝ) : singlePortOutage a b gamma ≤ 1 :=
  TauCeti.regularizedIncompleteBeta_le_one a b (gamma / (1 + gamma))

private lemma div_one_add_mem_Icc {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    gamma / (1 + gamma) ∈ Icc (0 : ℝ) 1 := by
  have hden : 0 < 1 + gamma := by linarith
  refine ⟨div_nonneg hgamma hden.le, (div_le_one hden).mpr (by linarith)⟩

private lemma one_sub_div_one_add {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    1 - gamma / (1 + gamma) = 1 / (1 + gamma) := by
  have hden : 1 + gamma ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- For positive shape parameters $a, b > 0$ and nonnegative threshold $\gamma \ge 0$, the
single-port outage probability equals the normalized incomplete Beta integral up to
$\gamma / (1 + \gamma)$. -/
theorem singlePortOutage_eq_integral_div_beta {a b gamma : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hgamma : 0 ≤ gamma) :
    singlePortOutage a b gamma =
      (∫ t in (0 : ℝ)..(gamma / (1 + gamma)), t ^ (a - 1) * (1 - t) ^ (b - 1)) /
        ProbabilityTheory.beta a b :=
  TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb (div_one_add_mem_Icc hgamma)

/-- For $a, b > 0$ and $\gamma > 0$, the cumulative distribution function of
`betaPrimeMeasure a b` at $\gamma$ equals `singlePortOutage a b gamma`. -/
theorem cdf_betaPrimeMeasure_of_pos {a b gamma : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hgamma : 0 < gamma) :
    ProbabilityTheory.cdf (TauCeti.Probability.betaPrimeMeasure a b) gamma =
      singlePortOutage a b gamma := by
  rw [TauCeti.Probability.cdf_betaPrimeMeasure_eq ha hb gamma,
    ite_eq_right (not_le.mpr hgamma), singlePortOutage]

/-- If $X$ has law `betaPrimeMeasure a b` under $P$ with $a, b > 0$, then for any threshold
$\gamma > 0$, $P(X \le \gamma) = I_{\gamma / (1 + \gamma)}(a, b)$. -/
theorem prob_le_eq_singlePortOutage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b gamma : ℝ} (ha : 0 < a) (hb : 0 < b) (hgamma : 0 < gamma)
    (hX : HasLaw X (TauCeti.Probability.betaPrimeMeasure a b) P) :
    P.real {ω | X ω ≤ gamma} = singlePortOutage a b gamma := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y ≤ gamma) measurableSet_Iic, Set.Iic_def,
    ← cdf_eq_real, cdf_betaPrimeMeasure_of_pos ha hb hgamma]

/-- If $X$ has law `betaPrimeMeasure a b` under $P$ with $a, b > 0$, then for any threshold
$\gamma > 0$, $P(X < \gamma) = I_{\gamma / (1 + \gamma)}(a, b)$ because the Beta-prime law is
atomless. -/
theorem prob_lt_eq_singlePortOutage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b gamma : ℝ} (ha : 0 < a) (hb : 0 < b) (hgamma : 0 < gamma)
    (hX : HasLaw X (TauCeti.Probability.betaPrimeMeasure a b) P) :
    P.real {ω | X ω < gamma} = singlePortOutage a b gamma := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y < gamma) measurableSet_Iio, Set.Iio_def,
    measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, cdf_betaPrimeMeasure_of_pos ha hb hgamma]

/-- If $X$ has law `betaPrimeMeasure a b` under $P$ with $a, b > 0$, then for any threshold
$\gamma > 0$, the complementary reliability probability satisfies
$P(\gamma \le X) = 1 - I_{\gamma / (1 + \gamma)}(a, b)$. -/
theorem prob_ge_eq_one_sub_singlePortOutage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b gamma : ℝ} (ha : 0 < a) (hb : 0 < b) (hgamma : 0 < gamma)
    (hX : HasLaw X (TauCeti.Probability.betaPrimeMeasure a b) P) :
    P.real {ω | gamma ≤ X ω} = 1 - singlePortOutage a b gamma := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ gamma ≤ y) measurableSet_Ici, Set.Ici_def,
    ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
    measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, cdf_betaPrimeMeasure_of_pos ha hb hgamma]

/-- If $X$ has law `betaPrimeMeasure a b` under $P$ with $a, b > 0$, then for any threshold
$\gamma > 0$, $P(\gamma < X) = 1 - I_{\gamma / (1 + \gamma)}(a, b)$. -/
theorem prob_gt_eq_one_sub_singlePortOutage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b gamma : ℝ} (ha : 0 < a) (hb : 0 < b) (hgamma : 0 < gamma)
    (hX : HasLaw X (TauCeti.Probability.betaPrimeMeasure a b) P) :
    P.real {ω | gamma < X ω} = 1 - singlePortOutage a b gamma := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ gamma < y) measurableSet_Ioi, Set.Ioi_def,
    ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_betaPrimeMeasure_of_pos ha hb hgamma]

/-! ### 3. Closed-Form Finite-Sum CDF Representations and MRT vs. ZF Comparison -/

/-- Upper-tail binomial sum representation of the regularized incomplete Beta function for
positive integer shape parameters $a, b \ge 1$ and $y \in [0, 1]$:
$I_y(a, b) = \sum_{j = a}^{a + b - 1} \binom{a + b - 1}{j} y^j (1 - y)^{a + b - 1 - j}$. -/
theorem regularizedIncompleteBeta_nat_eq_sum_Icc {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    TauCeti.regularizedIncompleteBeta (a : ℝ) (b : ℝ) y =
      ∑ j ∈ Finset.Icc a (a + b - 1),
        ((a + b - 1).choose j : ℝ) * y ^ j * (1 - y) ^ (a + b - 1 - j) := by
  have htail := TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta
    (m := a) (n := a + b - 1) ⟨y, hy⟩
  have hab : 1 ≤ a + b := by omega
  have hparam : ((a + b - 1 : ℕ) : ℝ) - (a : ℝ) + 1 = (b : ℝ) := by
    rw [Nat.cast_sub hab, Nat.cast_add, Nat.cast_one]
    ring
  rw [hparam] at htail
  exact htail.symm

/-- Complementary lower finite-sum expansion of the regularized incomplete Beta function for
positive integer shape parameters $a, b \ge 1$ and $y \in [0, 1]$:
$I_y(a, b) = 1 - \sum_{j = 0}^{a - 1} \binom{a + b - 1}{j} y^j (1 - y)^{a + b - 1 - j}$. -/
theorem regularizedIncompleteBeta_nat_eq_one_sub_sum {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    TauCeti.regularizedIncompleteBeta (a : ℝ) (b : ℝ) y =
      1 - ∑ j ∈ Finset.range a,
        ((a + b - 1).choose j : ℝ) * y ^ j * (1 - y) ^ (a + b - 1 - j) := by
  rw [regularizedIncompleteBeta_nat_eq_sum_Icc ha hb hy]
  set n := a + b - 1
  have hn1 : n + 1 = a + b := by omega
  have hsplit : Finset.range a ∪ Finset.Icc a n = Finset.range (n + 1) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range a) (Finset.Icc a n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2
    omega
  have htotal :
      ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℝ) * y ^ j * (1 - y) ^ (n - j)) = 1 := by
    have hbinom := add_pow y (1 - y) n
    rw [add_sub_cancel, one_pow] at hbinom
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hbinom.symm
    ring
  have hsum_union := Finset.sum_union hdisj
    (f := fun j ↦ ((n.choose j : ℝ) * y ^ j * (1 - y) ^ (n - j)))
  rw [hsplit, htotal] at hsum_union
  linarith

/-- Closed-form finite-sum representation of the Beta-prime single-port outage probability for
positive integer shape parameters $a, b \ge 1$ and threshold $\gamma \ge 0$:
$I_{\gamma / (1 + \gamma)}(a, b) =
1 - (1 + \gamma)^{-(a + b - 1)} \sum_{j = 0}^{a - 1} \binom{a + b - 1}{j} \gamma^j$. -/
theorem singlePortOutage_nat_eq_finiteSum {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    singlePortOutage (a : ℝ) (b : ℝ) gamma =
      1 - (1 / (1 + gamma) ^ (a + b - 1)) *
        ∑ j ∈ Finset.range a, ((a + b - 1).choose j : ℝ) * gamma ^ j := by
  rw [singlePortOutage,
    regularizedIncompleteBeta_nat_eq_one_sub_sum ha hb (div_one_add_mem_Icc hgamma),
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ a + b - 1 := by
    have hj_lt : j < a := Finset.mem_range.mp hj
    omega
  rw [one_sub_div_one_add hgamma, div_pow, div_pow, one_pow,
    div_eq_mul_inv (gamma ^ j), div_eq_mul_inv (1 : ℝ), div_eq_mul_inv (1 : ℝ)]
  have hpow : ((1 + gamma) ^ j)⁻¹ * ((1 + gamma) ^ (a + b - 1 - j))⁻¹ =
      ((1 + gamma) ^ (a + b - 1))⁻¹ := by
    rw [← mul_inv, ← pow_add, Nat.add_sub_of_le hj_le]
  calc
    ((a + b - 1).choose j : ℝ) * (gamma ^ j * ((1 + gamma) ^ j)⁻¹) *
        ((1 : ℝ) * ((1 + gamma) ^ (a + b - 1 - j))⁻¹) =
      ((a + b - 1).choose j : ℝ) * gamma ^ j *
        (((1 + gamma) ^ j)⁻¹ * ((1 + gamma) ^ (a + b - 1 - j))⁻¹) := by ring
    _ = ((a + b - 1).choose j : ℝ) * gamma ^ j * ((1 + gamma) ^ (a + b - 1))⁻¹ := by rw [hpow]
    _ = (1 : ℝ) * ((1 + gamma) ^ (a + b - 1))⁻¹ *
        (((a + b - 1).choose j : ℝ) * gamma ^ j) := by ring

/-- Closed-form finite-sum representation of the per-port SIR cumulative distribution function
under MRT precoding for integer parameters $M, L \ge 1$ and threshold $\gamma \ge 0$. -/
theorem mrtSirCdf_eq_finiteSum {M L : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    mrtSirCdf M L gamma =
      1 - (1 / (1 + gamma) ^ (M + L - 1)) *
        ∑ j ∈ Finset.range M, ((M + L - 1).choose j : ℝ) * gamma ^ j :=
  singlePortOutage_nat_eq_finiteSum hM hL hgamma

/-- Closed-form finite-sum representation of the per-port SIR cumulative distribution function
under ZF precoding for integer parameters $1 \le U \le M$, $L \ge 1$, and threshold
$\gamma \ge 0$. -/
theorem zfSirCdf_eq_finiteSum {M U L : ℕ} (hU : 1 ≤ U) (hUM : U ≤ M) (hL : 1 ≤ L)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    zfSirCdf M U L gamma =
      1 - (1 / (1 + gamma) ^ (M - U + L)) *
        ∑ j ∈ Finset.range (M - U + 1), ((M - U + L).choose j : ℝ) * gamma ^ j := by
  have ha : 1 ≤ M - U + 1 := effectiveDim_pos .zf hU hUM
  have hsum : M - U + 1 + L - 1 = M - U + L := by omega
  simpa only [zfSirCdf, hsum] using singlePortOutage_nat_eq_finiteSum ha hL hgamma

/-- Increasing the desired-signal shape parameter $a$ by $1$ strictly decreases the single-port
outage probability at every positive SIR threshold $\gamma > 0$. -/
theorem singlePortOutage_add_one_left_lt {a b gamma : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hgamma : 0 < gamma) :
    singlePortOutage (a + 1) b gamma < singlePortOutage a b gamma := by
  have hden : 0 < 1 + gamma := by linarith
  have hy0 : 0 < gamma / (1 + gamma) := div_pos hgamma hden
  have hy1 : 0 < 1 - gamma / (1 + gamma) := by
    rw [one_sub_div_one_add hgamma.le]
    exact div_pos one_pos hden
  have hmem := div_one_add_mem_Icc hgamma.le
  rw [singlePortOutage, singlePortOutage,
    TauCeti.regularizedIncompleteBeta_add_one_left ha hb hmem.1 hmem.2]
  have hterm : 0 < (gamma / (1 + gamma)) ^ a * (1 - gamma / (1 + gamma)) ^ b /
      (a * ProbabilityTheory.beta a b) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hy0 a) (Real.rpow_pos_of_pos hy1 b))
      (mul_pos ha (ProbabilityTheory.beta_pos ha hb))
  linarith

/-- The single-port outage probability is strictly decreasing in the integer desired-signal shape
parameter $a \ge 1$ for any $b > 0$ and $\gamma > 0$. -/
theorem singlePortOutage_strictAnti_nat_left {a₁ a₂ : ℕ} {b gamma : ℝ}
    (ha₁ : 1 ≤ a₁) (hlt : a₁ < a₂) (hb : 0 < b) (hgamma : 0 < gamma) :
    singlePortOutage (a₂ : ℝ) b gamma < singlePortOutage (a₁ : ℝ) b gamma := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  induction k with
  | zero =>
    have ha₁_pos : (0 : ℝ) < (a₁ : ℝ) := by exact_mod_cast (by omega : 0 < a₁)
    simpa [Nat.cast_add, Nat.cast_one] using singlePortOutage_add_one_left_lt ha₁_pos hb hgamma
  | succ k ih =>
    have ha_k : (0 : ℝ) < ((a₁ + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < a₁ + k + 1)
    have hstep : singlePortOutage (((a₁ + (k + 1) + 1 : ℕ) : ℝ)) b gamma <
        singlePortOutage (((a₁ + k + 1 : ℕ) : ℝ)) b gamma := by
      have hcast : (((a₁ + (k + 1) + 1 : ℕ) : ℝ)) = ((a₁ + k + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        ring
      rw [hcast]
      exact singlePortOutage_add_one_left_lt ha_k hb hgamma
    exact hstep.trans (ih (by omega))

/-- For multi-user downlink transmission ($1 < U \le M$, $L \ge 1$) and any positive SIR
threshold $\gamma > 0$, MRT yields a strictly smaller per-port outage probability than ZF
precoding: $F_X^{\mathrm{MRT}}(\gamma) < F_X^{\mathrm{ZF}}(\gamma)$. -/
theorem mrtSirCdf_lt_zfSirCdf {M U L : ℕ} {gamma : ℝ}
    (hU : 1 < U) (hUM : U ≤ M) (hL : 1 ≤ L) (hgamma : 0 < gamma) :
    mrtSirCdf M L gamma < zfSirCdf M U L gamma := by
  have ha₁ : 1 ≤ M - U + 1 := by omega
  have hlt : M - U + 1 < M := by omega
  have hb : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  exact singlePortOutage_strictAnti_nat_left ha₁ hlt hb hgamma

/-! ### 4. Cross-Port Desired-Signal Gain Correlation (Section IV.C & Appendix B) -/

/-- Approximate cross-port correlation coefficient of the desired-signal gains $U_k$ and
$U_\ell$ between ports $k$ and $\ell$:
$\rho_U(k, \ell) = \mu_k^2 \mu_\ell^2 \frac{M_{\mathrm{eff}}}{M_{\mathrm{eff}} + L}$. -/
@[expose, nolint defsWithUnderscore]
def rhoU (mu_k mu_l M_eff L : ℝ) : ℝ :=
  mu_k ^ 2 * mu_l ^ 2 * (M_eff / (M_eff + L))

/-- Definitional expansion of `rhoU`. -/
theorem rhoU_def (mu_k mu_l M_eff L : ℝ) :
    rhoU mu_k mu_l M_eff L = mu_k ^ 2 * mu_l ^ 2 * (M_eff / (M_eff + L)) := rfl

/-- Cross-port desired-signal correlation $\rho_U(k, \ell)$ is symmetric in the port correlation
parameters $\mu_k$ and $\mu_\ell$. -/
theorem rhoU_comm (mu_k mu_l M_eff L : ℝ) :
    rhoU mu_k mu_l M_eff L = rhoU mu_l mu_k M_eff L := by
  simp only [rhoU]
  ring

/-- For nonnegative $M_{\mathrm{eff}}, L \ge 0$, the cross-port desired-signal correlation
$\rho_U(k, \ell)$ is nonnegative. -/
theorem rhoU_nonneg (mu_k mu_l : ℝ) {M_eff L : ℝ} (hM : 0 ≤ M_eff) (hL : 0 ≤ L) :
    0 ≤ rhoU mu_k mu_l M_eff L := by
  unfold rhoU
  positivity

/-- When $|\mu_k| \le 1$, $|\mu_\ell| \le 1$, $M_{\mathrm{eff}} \ge 0$, $L \ge 0$, and
$M_{\mathrm{eff}} + L > 0$, the cross-port desired-signal correlation satisfies
$\rho_U(k, \ell) \le 1$. -/
theorem rhoU_le_one {mu_k mu_l M_eff L : ℝ}
    (hk : |mu_k| ≤ 1) (hl : |mu_l| ≤ 1) (hM : 0 ≤ M_eff) (hL : 0 ≤ L)
    (hML : 0 < M_eff + L) :
    rhoU mu_k mu_l M_eff L ≤ 1 := by
  unfold rhoU
  have hk2 : mu_k ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg mu_k]
  have hl2 : mu_l ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg mu_l]
  have hfrac : M_eff / (M_eff + L) ≤ 1 := (div_le_one hML).mpr (by linarith)
  have hprod1 : mu_k ^ 2 * mu_l ^ 2 ≤ 1 := by nlinarith [sq_nonneg mu_k, sq_nonneg mu_l]
  have hfrac_nonneg : 0 ≤ M_eff / (M_eff + L) := div_nonneg hM hML.le
  nlinarith

/-- For nonzero spatial overlap $\mu_k \mu_\ell \neq 0$ and $L > 0$, the cross-port
desired-signal correlation $\rho_U$ is strictly increasing in the effective signal dimension
$M_{\mathrm{eff}} > 0$. -/
theorem rhoU_strictMono_M_eff {mu_k mu_l m₁ m₂ L : ℝ}
    (hmu : mu_k * mu_l ≠ 0) (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (hL : 0 < L) :
    rhoU mu_k mu_l m₁ L < rhoU mu_k mu_l m₂ L := by
  unfold rhoU
  have hmu_pos : 0 < mu_k ^ 2 * mu_l ^ 2 := by
    have hsq : mu_k ^ 2 * mu_l ^ 2 = (mu_k * mu_l) ^ 2 := by ring
    rw [hsq]
    exact sq_pos_of_ne_zero hmu
  refine mul_lt_mul_of_pos_left ?_ hmu_pos
  have hd1 : 0 < m₁ + L := by linarith
  have hd2 : 0 < m₂ + L := by linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

/-- Common-component additive model for the per-port desired-signal power:
$U_k = \mu_k^2 S_{\mathrm{c}} + S_k$, where $S_{\mathrm{c}}$ is the shared common-component
power and $S_k$ is the port-specific local scattering power. -/
@[expose, nolint defsWithUnderscore]
def decomposedGain {Ω : Type*} (mu_k : ℝ) (S_c S_k : Ω → ℝ) (ω : Ω) : ℝ :=
  mu_k ^ 2 * S_c ω + S_k ω

/-- Definitional evaluation of `decomposedGain`. -/
@[simp]
theorem decomposedGain_apply {Ω : Type*} (mu_k : ℝ) (S_c S_k : Ω → ℝ) (ω : Ω) :
    decomposedGain mu_k S_c S_k ω = mu_k ^ 2 * S_c ω + S_k ω := rfl

/-- Mean of a unit-rate Gamma random variable $X \sim \Gamma(a, 1)$ with $a > 0$:
$\mathbb{E}[X] = a$. -/
theorem integral_of_hasLaw_gammaMeasure_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hX : HasLaw X (gammaMeasure a 1) P) :
    ∫ ω, X ω ∂P = a := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_gammaMeasure ha one_pos, div_one]

/-- Variance of a unit-rate Gamma random variable $X \sim \Gamma(a, 1)$ with $a > 0$:
$\mathrm{Var}(X) = a$. -/
theorem variance_of_hasLaw_gammaMeasure_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hX : HasLaw X (gammaMeasure a 1) P) :
    ProbabilityTheory.variance X P = a := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_gammaMeasure ha one_pos]
  ring

/-- Second raw moment of a unit-rate Gamma random variable $X \sim \Gamma(a, 1)$ with $a > 0$:
$\mathbb{E}[X^2] = a (a + 1)$. -/
theorem integral_sq_of_hasLaw_gammaMeasure_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hX : HasLaw X (gammaMeasure a 1) P) :
    ∫ ω, (X ω) ^ 2 ∂P = a * (a + 1) := by
  have hcomp := hX.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  simp only [Function.comp_apply] at hcomp
  rw [hcomp, TauCeti.Probability.integral_sq_gammaMeasure ha one_pos]
  ring

/-- Ratio of the second raw moment to the variance for $U_k \sim \Gamma(M_{\mathrm{eff}}, 1)$
with $M_{\mathrm{eff}} > 0$: $\mathbb{E}[U_k^2] / \mathrm{Var}(U_k) = M_{\mathrm{eff}} + 1$. -/
theorem integral_sq_div_variance_of_hasLaw_gammaMeasure_unit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U_k : Ω → ℝ} {M_eff : ℝ} (hM : 0 < M_eff)
    (hU : HasLaw U_k (gammaMeasure M_eff 1) P) :
    (∫ ω, (U_k ω) ^ 2 ∂P) / ProbabilityTheory.variance U_k P = M_eff + 1 := by
  rw [integral_sq_of_hasLaw_gammaMeasure_unit hM hU,
    variance_of_hasLaw_gammaMeasure_unit hM hU, mul_div_cancel_left₀ _ hM.ne']

/-- Expected value of the common-component decomposed desired-signal gain
$U_k = \mu_k^2 S_{\mathrm{c}} + S_k$ when $S_{\mathrm{c}} \sim \Gamma(M_{\mathrm{eff}}, 1)$ and
$S_k \sim \Gamma(L, 1)$: $\mathbb{E}[U_k] = \mu_k^2 M_{\mathrm{eff}} + L$. -/
theorem integral_decomposedGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S_c S_k : Ω → ℝ} (mu_k : ℝ) {M_eff L : ℝ} (hM : 0 < M_eff) (hL : 0 < L)
    (hSc : HasLaw S_c (gammaMeasure M_eff 1) P)
    (hSk : HasLaw S_k (gammaMeasure L 1) P) :
    ∫ ω, decomposedGain mu_k S_c S_k ω ∂P = mu_k ^ 2 * M_eff + L := by
  let _ : IsProbabilityMeasure (gammaMeasure M_eff 1) :=
    isProbabilityMeasure_gammaMeasure hM one_pos
  let _ : IsProbabilityMeasure P := hSc.isProbabilityMeasure
  have hSc_int : Integrable S_c P :=
    (hSc.memLp (TauCeti.Probability.memLp_id_gammaMeasure hM one_pos)).integrable one_le_two
  have hSk_int : Integrable S_k P :=
    (hSk.memLp (TauCeti.Probability.memLp_id_gammaMeasure hL one_pos)).integrable one_le_two
  simp only [decomposedGain]
  rw [integral_add (hSc_int.const_mul (mu_k ^ 2)) hSk_int, integral_const_mul,
    integral_of_hasLaw_gammaMeasure_unit hM hSc, integral_of_hasLaw_gammaMeasure_unit hL hSk]

/-- Variance of the common-component decomposed desired-signal gain
$U_k = \mu_k^2 S_{\mathrm{c}} + S_k$ when $S_{\mathrm{c}} \sim \Gamma(M_{\mathrm{eff}}, 1)$ and
$S_k \sim \Gamma(L, 1)$ are independent:
$\mathrm{Var}(U_k) = \mu_k^4 M_{\mathrm{eff}} + L$. -/
theorem variance_decomposedGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S_c S_k : Ω → ℝ} (mu_k : ℝ) {M_eff L : ℝ} (hM : 0 < M_eff) (hL : 0 < L)
    (hSc : HasLaw S_c (gammaMeasure M_eff 1) P)
    (hSk : HasLaw S_k (gammaMeasure L 1) P)
    (hIndep : IndepFun S_c S_k P) :
    ProbabilityTheory.variance (decomposedGain mu_k S_c S_k) P = mu_k ^ 4 * M_eff + L := by
  have hSc_lp : MemLp S_c 2 P :=
    hSc.memLp (TauCeti.Probability.memLp_id_gammaMeasure hM one_pos)
  have hSk_lp : MemLp S_k 2 P :=
    hSk.memLp (TauCeti.Probability.memLp_id_gammaMeasure hL one_pos)
  have hIndep_scaled : IndepFun (fun ω ↦ mu_k ^ 2 * S_c ω) S_k P :=
    hIndep.comp (measurable_const_mul (mu_k ^ 2)) measurable_id
  change ProbabilityTheory.variance (fun ω ↦ mu_k ^ 2 * S_c ω + S_k ω) P = _
  rw [hIndep_scaled.variance_fun_add (hSc_lp.const_mul (mu_k ^ 2)) hSk_lp,
    variance_const_mul, variance_of_hasLaw_gammaMeasure_unit hM hSc,
    variance_of_hasLaw_gammaMeasure_unit hL hSk]
  ring

/-- Cross-covariance of the common-component decomposed desired-signal gains
$U_k = \mu_k^2 S_{\mathrm{c}} + S_k$ and $U_\ell = \mu_\ell^2 S_{\mathrm{c}} + S_\ell$ when
$S_{\mathrm{c}} \sim \Gamma(M_{\mathrm{eff}}, 1)$ and $S_k, S_\ell \sim \Gamma(L, 1)$ are
pairwise independent: $\mathrm{Cov}(U_k, U_\ell) = \mu_k^2 \mu_\ell^2 M_{\mathrm{eff}}$. -/
theorem covariance_decomposedGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S_c S_k S_l : Ω → ℝ} (mu_k mu_l : ℝ) {M_eff L : ℝ} (hM : 0 < M_eff) (hL : 0 < L)
    (hSc : HasLaw S_c (gammaMeasure M_eff 1) P)
    (hSk : HasLaw S_k (gammaMeasure L 1) P)
    (hSl : HasLaw S_l (gammaMeasure L 1) P)
    (hIndep_ck : IndepFun S_c S_k P)
    (hIndep_cl : IndepFun S_c S_l P)
    (hIndep_kl : IndepFun S_k S_l P) :
    ProbabilityTheory.covariance
        (decomposedGain mu_k S_c S_k) (decomposedGain mu_l S_c S_l) P =
      mu_k ^ 2 * mu_l ^ 2 * M_eff := by
  let _ : IsProbabilityMeasure (gammaMeasure M_eff 1) :=
    isProbabilityMeasure_gammaMeasure hM one_pos
  let _ : IsProbabilityMeasure P := hSc.isProbabilityMeasure
  have hSc_lp : MemLp S_c 2 P :=
    hSc.memLp (TauCeti.Probability.memLp_id_gammaMeasure hM one_pos)
  have hSk_lp : MemLp S_k 2 P :=
    hSk.memLp (TauCeti.Probability.memLp_id_gammaMeasure hL one_pos)
  have hSl_lp : MemLp S_l 2 P :=
    hSl.memLp (TauCeti.Probability.memLp_id_gammaMeasure hL one_pos)
  have hSc_k : MemLp (fun ω ↦ mu_k ^ 2 * S_c ω) 2 P := hSc_lp.const_mul (mu_k ^ 2)
  have hSc_l : MemLp (fun ω ↦ mu_l ^ 2 * S_c ω) 2 P := hSc_lp.const_mul (mu_l ^ 2)
  change ProbabilityTheory.covariance
    ((fun ω ↦ mu_k ^ 2 * S_c ω) + S_k) ((fun ω ↦ mu_l ^ 2 * S_c ω) + S_l) P = _
  rw [covariance_add_left hSc_k hSk_lp (hSc_l.add hSl_lp),
    covariance_add_right hSc_k hSc_l hSl_lp,
    covariance_add_right hSk_lp hSc_l hSl_lp,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_self hSc_lp.aemeasurable,
    hIndep_cl.covariance_eq_zero hSc_lp hSl_lp,
    hIndep_ck.symm.covariance_eq_zero hSk_lp hSc_lp,
    hIndep_kl.covariance_eq_zero hSk_lp hSl_lp,
    variance_of_hasLaw_gammaMeasure_unit hM hSc]
  ring

/-- Normalizing the cross-covariance $\mathrm{Cov}(U_k, U_\ell)$ of the decomposed desired-signal
gains by the dominant variance scale $M_{\mathrm{eff}} + L$ recovers the cross-port desired-signal
correlation formula
$\rho_U(k, \ell) = \mu_k^2 \mu_\ell^2 M_{\mathrm{eff}} / (M_{\mathrm{eff}} + L)$. -/
theorem covariance_decomposedGain_div_eq_rhoU {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S_c S_k S_l : Ω → ℝ} (mu_k mu_l : ℝ) {M_eff L : ℝ} (hM : 0 < M_eff) (hL : 0 < L)
    (hSc : HasLaw S_c (gammaMeasure M_eff 1) P)
    (hSk : HasLaw S_k (gammaMeasure L 1) P)
    (hSl : HasLaw S_l (gammaMeasure L 1) P)
    (hIndep_ck : IndepFun S_c S_k P)
    (hIndep_cl : IndepFun S_c S_l P)
    (hIndep_kl : IndepFun S_k S_l P) :
    ProbabilityTheory.covariance
        (decomposedGain mu_k S_c S_k) (decomposedGain mu_l S_c S_l) P / (M_eff + L) =
      rhoU mu_k mu_l M_eff L := by
  rw [covariance_decomposedGain mu_k mu_l hM hL hSc hSk hSl hIndep_ck hIndep_cl hIndep_kl,
    rhoU, mul_div_assoc]

/-! ### 5. Cross-Port SIR Correlation and First-Order Taylor Linearization (Appendix C) -/

/-- Approximate cross-port SIR correlation coefficient between fluid-antenna ports $k$ and $\ell$:
$\rho_X(k, \ell) = \rho_U(k, \ell) \frac{L}{L + M_{\mathrm{eff}} + 1}$. -/
@[expose, nolint defsWithUnderscore]
def rhoX (mu_k mu_l M_eff L : ℝ) : ℝ :=
  rhoU mu_k mu_l M_eff L * (L / (L + M_eff + 1))

/-- Definitional expansion of `rhoX`. -/
theorem rhoX_def (mu_k mu_l M_eff L : ℝ) :
    rhoX mu_k mu_l M_eff L = rhoU mu_k mu_l M_eff L * (L / (L + M_eff + 1)) := rfl

/-- Explicit product form of `rhoX` in terms of $\mu_k, \mu_\ell, M_{\mathrm{eff}}, L$. -/
theorem rhoX_eq_mul (mu_k mu_l M_eff L : ℝ) :
    rhoX mu_k mu_l M_eff L =
      mu_k ^ 2 * mu_l ^ 2 * (M_eff / (M_eff + L)) * (L / (L + M_eff + 1)) := rfl

/-- Cross-port SIR correlation $\rho_X(k, \ell)$ is symmetric in the port correlation parameters
$\mu_k$ and $\mu_\ell$. -/
theorem rhoX_comm (mu_k mu_l M_eff L : ℝ) :
    rhoX mu_k mu_l M_eff L = rhoX mu_l mu_k M_eff L := by
  rw [rhoX, rhoU_comm, ← rhoX]

/-- For nonnegative $M_{\mathrm{eff}}, L \ge 0$, the cross-port SIR correlation $\rho_X(k, \ell)$
is nonnegative. -/
theorem rhoX_nonneg (mu_k mu_l : ℝ) {M_eff L : ℝ} (hM : 0 ≤ M_eff) (hL : 0 ≤ L) :
    0 ≤ rhoX mu_k mu_l M_eff L := by
  unfold rhoX
  have hU := rhoU_nonneg mu_k mu_l hM hL
  positivity

/-- For $M_{\mathrm{eff}} \ge 0$ and $L > 0$, interference fluctuations strictly attenuate the
SIR correlation relative to the numerator gain correlation:
$\rho_X(k, \ell) \le \rho_U(k, \ell)$. -/
theorem rhoX_le_rhoU (mu_k mu_l : ℝ) {M_eff L : ℝ} (hM : 0 ≤ M_eff) (hL : 0 < L) :
    rhoX mu_k mu_l M_eff L ≤ rhoU mu_k mu_l M_eff L := by
  unfold rhoX
  have hU := rhoU_nonneg mu_k mu_l hM hL.le
  have hden : 0 < L + M_eff + 1 := by linarith
  have hatten : L / (L + M_eff + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
  nlinarith

/-- First-order Taylor linearized variance functional of the per-port SIR $X_{u,k} = U_k / V_k$
around the mean interference $\bar{V}$:
$\mathrm{Var}_{\mathrm{lin}}(X_{u,k}) = \frac{\mathrm{Var}(U_k)}{\bar{V}^2}
\left(1 + \frac{\mathrm{Var}(V_k)}{\bar{V}^2}
\frac{\mathbb{E}[U_k^2]}{\mathrm{Var}(U_k)}\right)$. -/
@[expose, nolint defsWithUnderscore]
def linearizedSirVar (varU meanU2 meanV varV : ℝ) : ℝ :=
  (varU / meanV ^ 2) * (1 + (varV / meanV ^ 2) * (meanU2 / varU))

/-- Definitional expansion of `linearizedSirVar`. -/
theorem linearizedSirVar_def (varU meanU2 meanV varV : ℝ) :
    linearizedSirVar varU meanU2 meanV varV =
      (varU / meanV ^ 2) * (1 + (varV / meanV ^ 2) * (meanU2 / varU)) := rfl

/-- First-order Taylor linearized cross-covariance functional of the per-port SIRs
$X_{u,k} = U_k / V_k$ and $X_{u,\ell} = U_\ell / V_\ell$ around the mean interference $\bar{V}$:
$\mathrm{Cov}_{\mathrm{lin}}(X_{u,k}, X_{u,\ell}) = \mathrm{Cov}(U_k, U_\ell) / \bar{V}^2$. -/
@[expose, nolint defsWithUnderscore]
def linearizedSirCov (covU meanV : ℝ) : ℝ :=
  covU / meanV ^ 2

/-- Definitional expansion of `linearizedSirCov`. -/
theorem linearizedSirCov_def (covU meanV : ℝ) :
    linearizedSirCov covU meanV = covU / meanV ^ 2 := rfl

/-- Evaluating `linearizedSirVar` at the Gamma moments $\mathrm{Var}(U_k) = M_{\mathrm{eff}}$,
$\mathbb{E}[U_k^2] = M_{\mathrm{eff}}(M_{\mathrm{eff}} + 1)$, $\bar{V} = L$, and
$\mathrm{Var}(V_k) = L$ yields
$\frac{M_{\mathrm{eff}}}{L^2}\left(1 + \frac{M_{\mathrm{eff}} + 1}{L}\right)$. -/
theorem linearizedSirVar_gamma {M_eff L : ℝ} (hM : 0 < M_eff) (hL : 0 < L) :
    linearizedSirVar M_eff (M_eff * (M_eff + 1)) L L =
      (M_eff / L ^ 2) * (1 + (M_eff + 1) / L) := by
  unfold linearizedSirVar
  have hM_ne : M_eff ≠ 0 := hM.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  field_simp [hM_ne, hL_ne]

/-- Factored form of the linearized SIR variance at Gamma moments:
$\mathrm{Var}_{\mathrm{lin}}(X_{u,k}) =
\frac{M_{\mathrm{eff}}}{L^2} \frac{L + M_{\mathrm{eff}} + 1}{L}$. -/
theorem linearizedSirVar_gamma_factored {M_eff L : ℝ} (hM : 0 < M_eff) (hL : 0 < L) :
    linearizedSirVar M_eff (M_eff * (M_eff + 1)) L L =
      (M_eff / L ^ 2) * ((L + M_eff + 1) / L) := by
  rw [linearizedSirVar_gamma hM hL]
  have hL_ne : L ≠ 0 := hL.ne'
  field_simp [hL_ne]
  ring

/-- The ratio of the linearized SIR covariance to the geometric mean of the linearized SIR
variances cancels the $1 / L^2$ interference-mean factor and attenuates the normalized numerator
covariance by $L / (L + M_{\mathrm{eff}} + 1)$. -/
theorem linearizedSirCov_div_sqrt_var_eq (covU : ℝ) {M_eff L : ℝ}
    (hM : 0 < M_eff) (hL : 0 < L) :
    linearizedSirCov covU L /
        Real.sqrt (linearizedSirVar M_eff (M_eff * (M_eff + 1)) L L *
          linearizedSirVar M_eff (M_eff * (M_eff + 1)) L L) =
      (covU / M_eff) * (L / (L + M_eff + 1)) := by
  have hvar_pos : 0 < linearizedSirVar M_eff (M_eff * (M_eff + 1)) L L := by
    rw [linearizedSirVar_gamma_factored hM hL]
    positivity
  rw [Real.sqrt_mul_self hvar_pos.le, linearizedSirCov,
    linearizedSirVar_gamma_factored hM hL]
  have hM_ne : M_eff ≠ 0 := hM.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  have hsum_ne : L + M_eff + 1 ≠ 0 := by linarith
  field_simp [hM_ne, hL_ne, hsum_ne]

/-- Substituting the numerator correlation $\rho_U(k, \ell)$ into the linearized SIR correlation
ratio yields $\rho_X(k, \ell)$. -/
theorem linearizedSirCorr_eq_rhoX (mu_k mu_l : ℝ) {M_eff L : ℝ}
    (hM : 0 < M_eff) (hL : 0 < L) :
    linearizedSirCov (M_eff * rhoU mu_k mu_l M_eff L) L /
        Real.sqrt (linearizedSirVar M_eff (M_eff * (M_eff + 1)) L L *
          linearizedSirVar M_eff (M_eff * (M_eff + 1)) L L) =
      rhoX mu_k mu_l M_eff L := by
  rw [linearizedSirCov_div_sqrt_var_eq _ hM hL, mul_div_cancel_left₀ _ hM.ne', rhoX]

/-! ### 6. MRT vs. ZF Cross-Port SIR Correlation Comparison -/

/-- Cross-port SIR correlation coefficient $\rho_X^{\mathrm{MRT}}(k, \ell)$ under MRT precoding
($M_{\mathrm{eff}} = M$). -/
@[expose, nolint defsWithUnderscore]
def mrtRhoX (mu_k mu_l : ℝ) (M L : ℕ) : ℝ :=
  rhoX mu_k mu_l (M : ℝ) (L : ℝ)

/-- Definitional expansion of `mrtRhoX`. -/
theorem mrtRhoX_def (mu_k mu_l : ℝ) (M L : ℕ) :
    mrtRhoX mu_k mu_l M L = rhoX mu_k mu_l (M : ℝ) (L : ℝ) := rfl

/-- Cross-port SIR correlation coefficient $\rho_X^{\mathrm{ZF}}(k, \ell)$ under ZF precoding
($M_{\mathrm{eff}} = M - U + 1$). -/
@[expose, nolint defsWithUnderscore]
def zfRhoX (mu_k mu_l : ℝ) (M U L : ℕ) : ℝ :=
  rhoX mu_k mu_l ((M - U + 1 : ℕ) : ℝ) (L : ℝ)

/-- Definitional expansion of `zfRhoX`. -/
theorem zfRhoX_def (mu_k mu_l : ℝ) (M U L : ℕ) :
    zfRhoX mu_k mu_l M U L = rhoX mu_k mu_l ((M - U + 1 : ℕ) : ℝ) (L : ℝ) := rfl

/-- For nonzero spatial overlap $\mu_k \mu_\ell \neq 0$, $0 < m_1 < m_2$, and $L > 0$, the larger
effective dimension $m_2$ yields a strictly smaller cross-port SIR correlation than $m_1$ if and
only if $L (L + 1) < m_1 m_2$. -/
theorem rhoX_lt_rhoX_iff {mu_k mu_l m₁ m₂ L : ℝ}
    (hmu : mu_k * mu_l ≠ 0) (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (hL : 0 < L) :
    rhoX mu_k mu_l m₂ L < rhoX mu_k mu_l m₁ L ↔ L * (L + 1) < m₁ * m₂ := by
  simp only [rhoX, rhoU]
  have hm₂ : 0 < m₂ := hm₁.trans hm₁₂
  have hmu_pos : 0 < mu_k ^ 2 * mu_l ^ 2 := by
    have hsq : mu_k ^ 2 * mu_l ^ 2 = (mu_k * mu_l) ^ 2 := by ring
    rw [hsq]
    exact sq_pos_of_ne_zero hmu
  have hd1 : 0 < (m₁ + L) * (L + m₁ + 1) := by positivity
  have hd2 : 0 < (m₂ + L) * (L + m₂ + 1) := by positivity
  have hrew (m : ℝ) :
      mu_k ^ 2 * mu_l ^ 2 * (m / (m + L)) * (L / (L + m + 1)) =
        (mu_k ^ 2 * mu_l ^ 2 * L) * (m / ((m + L) * (L + m + 1))) := by
    rw [mul_assoc (mu_k ^ 2 * mu_l ^ 2), div_mul_div_comm]
    ring
  rw [hrew m₂, hrew m₁, mul_lt_mul_iff_right₀ (mul_pos hmu_pos hL),
    div_lt_div_iff₀ hd2 hd1]
  have hdiff :
      m₁ * ((m₂ + L) * (L + m₂ + 1)) - m₂ * ((m₁ + L) * (L + m₁ + 1)) =
        (m₂ - m₁) * (m₁ * m₂ - L * (L + 1)) := by
    ring
  constructor
  · intro h
    have hpos : 0 < (m₂ - m₁) * (m₁ * m₂ - L * (L + 1)) := by linarith
    have hm_sub : 0 < m₂ - m₁ := by linarith
    have hfac : 0 < m₁ * m₂ - L * (L + 1) := pos_of_mul_pos_right hpos hm_sub.le
    linarith
  · intro h
    have hpos : 0 < (m₂ - m₁) * (m₁ * m₂ - L * (L + 1)) :=
      mul_pos (by linarith) (by linarith)
    linarith

/-- For nonzero spatial overlap $\mu_k \mu_\ell \neq 0$, $0 < m_1 < m_2$, and $L > 0$, the smaller
effective dimension $m_1$ yields a strictly smaller cross-port SIR correlation than $m_2$ if and
only if $m_1 m_2 < L (L + 1)$. -/
theorem rhoX_gt_rhoX_iff {mu_k mu_l m₁ m₂ L : ℝ}
    (hmu : mu_k * mu_l ≠ 0) (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (hL : 0 < L) :
    rhoX mu_k mu_l m₁ L < rhoX mu_k mu_l m₂ L ↔ m₁ * m₂ < L * (L + 1) := by
  simp only [rhoX, rhoU]
  have hm₂ : 0 < m₂ := hm₁.trans hm₁₂
  have hmu_pos : 0 < mu_k ^ 2 * mu_l ^ 2 := by
    have hsq : mu_k ^ 2 * mu_l ^ 2 = (mu_k * mu_l) ^ 2 := by ring
    rw [hsq]
    exact sq_pos_of_ne_zero hmu
  have hd1 : 0 < (m₁ + L) * (L + m₁ + 1) := by positivity
  have hd2 : 0 < (m₂ + L) * (L + m₂ + 1) := by positivity
  have hrew (m : ℝ) :
      mu_k ^ 2 * mu_l ^ 2 * (m / (m + L)) * (L / (L + m + 1)) =
        (mu_k ^ 2 * mu_l ^ 2 * L) * (m / ((m + L) * (L + m + 1))) := by
    rw [mul_assoc (mu_k ^ 2 * mu_l ^ 2), div_mul_div_comm]
    ring
  rw [hrew m₁, hrew m₂, mul_lt_mul_iff_right₀ (mul_pos hmu_pos hL),
    div_lt_div_iff₀ hd1 hd2]
  have hdiff :
      m₂ * ((m₁ + L) * (L + m₁ + 1)) - m₁ * ((m₂ + L) * (L + m₂ + 1)) =
        (m₂ - m₁) * (L * (L + 1) - m₁ * m₂) := by
    ring
  constructor
  · intro h
    have hpos : 0 < (m₂ - m₁) * (L * (L + 1) - m₁ * m₂) := by linarith
    have hm_sub : 0 < m₂ - m₁ := by linarith
    have hfac : 0 < L * (L + 1) - m₁ * m₂ := pos_of_mul_pos_right hpos hm_sub.le
    linarith
  · intro h
    have hpos : 0 < (m₂ - m₁) * (L * (L + 1) - m₁ * m₂) :=
      mul_pos (by linarith) (by linarith)
    linarith

/-- For multi-user operation $1 < U \le M$ with $L = U - 1$ interfering streams and nonzero
spatial overlap $\mu_k \mu_\ell \neq 0$, MRT induces strictly weaker cross-port SIR correlation
than ZF ($\rho_X^{\mathrm{MRT}} < \rho_X^{\mathrm{ZF}}$) if and only if
$(U - 1) U < (M - U + 1) M$. -/
theorem mrtRhoX_lt_zfRhoX_iff {mu_k mu_l : ℝ} {M U L : ℕ}
    (hmu : mu_k * mu_l ≠ 0) (hU : 1 < U) (hUM : U ≤ M) (hL : L = U - 1) :
    mrtRhoX mu_k mu_l M L < zfRhoX mu_k mu_l M U L ↔ (U - 1) * U < (M - U + 1) * M := by
  subst hL
  unfold mrtRhoX zfRhoX
  have hm₁ : (0 : ℝ) < ((M - U + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - U + 1)
  have hm₁₂ : ((M - U + 1 : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : M - U + 1 < M)
  have hL_pos : (0 : ℝ) < ((U - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < U - 1)
  rw [rhoX_lt_rhoX_iff hmu hm₁ hm₁₂ hL_pos]
  have hL1 : ((U - 1 : ℕ) : ℝ) + 1 = (U : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_one, sub_add_cancel]
  rw [hL1, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_lt]

/-- At the benchmark system setup $M = 8, U = 4, L = 3$, MRT induces strictly weaker cross-port
SIR correlation than ZF ($\frac{2}{11} \mu_k^2 \mu_\ell^2 < \frac{5}{24} \mu_k^2 \mu_\ell^2$)
for any nonzero spatial overlap $\mu_k \mu_\ell \neq 0$. -/
theorem mrtRhoX_lt_zfRhoX_benchmark_M8_U4 {mu_k mu_l : ℝ} (hmu : mu_k * mu_l ≠ 0) :
    mrtRhoX mu_k mu_l 8 3 < zfRhoX mu_k mu_l 8 4 3 := by
  rw [mrtRhoX_lt_zfRhoX_iff (M := 8) (U := 4) (L := 3) hmu (by decide) (by decide) rfl]
  decide

/-- Counterexample at the simulation setup $M = 4, U = 4, L = 3$: because
$(M - U + 1) M = 4 < 12 = (U - 1) U$, ZF has strictly smaller cross-port SIR correlation than MRT
($\rho_X^{\mathrm{ZF}} = \frac{3}{20} \mu_k^2 \mu_\ell^2 <
\frac{3}{14} \mu_k^2 \mu_\ell^2 = \rho_X^{\mathrm{MRT}}$) whenever $\mu_k \mu_\ell \neq 0$. -/
theorem counterexample_mrtRhoX_gt_zfRhoX_M4_U4 {mu_k mu_l : ℝ} (hmu : mu_k * mu_l ≠ 0) :
    zfRhoX mu_k mu_l 4 4 3 < mrtRhoX mu_k mu_l 4 3 ∧
      zfRhoX mu_k mu_l 4 4 3 = mu_k ^ 2 * mu_l ^ 2 * (3 / 20) ∧
      mrtRhoX mu_k mu_l 4 3 = mu_k ^ 2 * mu_l ^ 2 * (3 / 14) := by
  have hzf : zfRhoX mu_k mu_l 4 4 3 = mu_k ^ 2 * mu_l ^ 2 * (3 / 20) := by
    simp only [zfRhoX, rhoX, rhoU]
    norm_num
    ring
  have hmrt : mrtRhoX mu_k mu_l 4 3 = mu_k ^ 2 * mu_l ^ 2 * (3 / 14) := by
    simp only [mrtRhoX, rhoX, rhoU]
    norm_num
    ring
  refine ⟨?_, hzf, hmrt⟩
  rw [hzf, hmrt]
  have hmu_pos : 0 < mu_k ^ 2 * mu_l ^ 2 := by
    have hsq : mu_k ^ 2 * mu_l ^ 2 = (mu_k * mu_l) ^ 2 := by ring
    rw [hsq]
    exact sq_pos_of_ne_zero hmu
  exact mul_lt_mul_of_pos_left (by norm_num) hmu_pos

end Papers.arxiv_2605_23260
