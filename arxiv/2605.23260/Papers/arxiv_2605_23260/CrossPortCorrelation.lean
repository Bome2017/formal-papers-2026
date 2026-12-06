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

public import Papers.arxiv_2605_23260.SystemModel
public import Papers.arxiv_2605_23260.StatisticalSIR

import Mathlib.Probability.Independence.Integration

/-!
# Spatial Cross-Port SIR Correlation, Reference-Port Coupling, and Linearized SIR Laws

This module bridges the fluid-antenna spatial channel and precoding model of `SystemModel` with
the Beta-prime per-port signal-to-interference ratio (SIR) and correlation functionals of
`StatisticalSIR`, and establishes the measure-theoretic random-variable derivation of the
first-order Taylor linearized cross-port SIR correlation for Papazafeiropoulos, *"MISO Downlink
with Fluid Antenna Multiple Access"* (`arXiv:2605.23260v1`), under standard Lean axioms.

## Main declarations

- **Geometric Spatial-to-SIR Cross-Port Correlation**:
  - `portRhoU`, `portRhoX`, `mrtPortRhoX`, `zfPortRhoX`: spatial cross-port desired-gain and
    SIR correlation coefficients instantiated at the Bessel reference-port correlations
    $\mu_k = J_0\!\left(2\pi W \frac{k - 1}{N - 1}\right)$.
  - `portRhoU_comm`, `portRhoX_comm`, `portRhoU_nonneg`, `portRhoU_le_one`, `portRhoX_nonneg`,
    `portRhoX_le_portRhoU`, `portRhoX_le_one`, `portRhoU_one_one`, `portRhoX_one_one`:
    port-index symmetry, unconditional $[0, 1]$ correlation bounds from $|J_0| \le 1$, and
    reference-port specializations.
  - `mrtPortRhoX_lt_zfPortRhoX_iff`, `mrtPortRhoX_one_one_lt_zfPortRhoX_one_one_iff`,
    `cos_abs_le_besselJ_zero`, `besselJ_zero_pos_of_abs_lt_pi_div_two`, `portCorrelationMu_pos`,
    `mrtPortRhoX_lt_zfPortRhoX_benchmark_W025_N8_M8_U4`,
    `counterexample_mrtPortRhoX_gt_zfPortRhoX_W025_N8_M4_U4`: exact aperture-coupled regime
    characterization comparing MRT and ZF cross-port SIR correlation, Bessel $J_0$ positivity on
    $(-\pi/2, \pi/2)$, and distinct-port $(k, \ell) = (1, 2)$ benchmark and counterexample
    instantiations at $W = 1 / 4, N = 8$.
- **End-to-End Per-Port SIR Law and Reference-Port MRT Cauchy–Schwarz Coupling**:
  - `hasLaw_portSIR_betaPrimeMeasure`: Beta-prime law of `portSIR` from independent Gamma
    `desiredPower` and `interferencePower`.
  - `interferencePower_mrt_ref_le`, `inv_sub_one_le_portSIR_mrt_ref`,
    `ae_pos_interferencePower_mrt_ref`, `prob_portSIR_mrt_ref_lt_eq_zero_lt_mrtSirCdf`,
    `mrtRefCounterexampleMeasure`, `counterexample_mrt_ref_outage_M8_U4`,
    `hasLaw_desiredPower_displaced_zero_mrt`: deterministic Cauchy–Schwarz coupling at the
    reference port $k = 1$ under MRT beamforming ($V_1^{\mathrm{MRT}} \le (U - 1)
    U_1^{\mathrm{MRT}}$), almost-sure interference positivity under mutually independent
    $\mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ reference-port channels, zero reference-port MRT
    outage probability for $0 < \gamma < \frac{1}{U - 1}$ strictly below
    `mrtSirCdf M (U - 1) gamma > 0`, explicit product-measure witness at $M = 8, U = 4$, and
    unconditional $\Gamma(1, 1)$ law for the random MRT precoder at an uncorrelated port.
- **Random-Variable First-Order Taylor Linearized SIR Correlation**:
  - `relInterferenceFluctuation`, `linearizedSirRV`, `div_sub_linearizedSirRV`: relative
    interference fluctuation $\delta_k = (V_k - \bar{V}) / \bar{V}$, first-order linearized SIR
    random variable $\frac{U_k}{\bar{V}} - \frac{U_k}{\bar{V}} \delta_k$, and exact quadratic
    Taylor remainder identity.
  - `integral_relInterferenceFluctuation_eq_zero`, `memLp_relInterferenceFluctuation`,
    `variance_relInterferenceFluctuation`: zero mean, $L^2$ integrability, and $1 / L$ variance
    of $\delta_k$ under $V_k \sim \Gamma(L, 1)$.
  - `covariance_gain_mul_relInterferenceFluctuation_right`,
    `covariance_gain_mul_relInterferenceFluctuation_left`,
    `covariance_mul_relInterferenceFluctuation_mul`: vanishing of all three mixed covariance
    terms on a probability space.
  - `covariance_linearizedSirRV`, `covariance_linearizedSirRV_eq_linearizedSirCov`,
    `variance_linearizedSirRV`, `variance_linearizedSirRV_eq_linearizedSirVar`,
    `variance_linearizedSirRV_gamma`, `pearsonCorr_linearizedSirRV_eq`: exact random-variable
    covariance, variance, and Pearson correlation of the linearized per-port SIRs.

## Source correspondence

- Section II.A Eq. (5) & Section IV.C Lemmas 1–2, Eqs. (42)–(43): `portRhoU` through
  `counterexample_mrtPortRhoX_gt_zfPortRhoX_W025_N8_M4_U4`.
- Section II.C.1 Eq. (11), Section II.D Eq. (19) & Section III.A.1 Eqs. (24), (27):
  `hasLaw_portSIR_betaPrimeMeasure` through `counterexample_mrt_ref_outage_M8_U4`.
- Appendix C, Eqs. (80)–(88): `relInterferenceFluctuation` through
  `pearsonCorr_linearizedSirRV_eq`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal

namespace Papers.arxiv_2605_23260

/-! ### 1. Geometric Spatial-to-SIR Cross-Port Correlation -/

/-- Geometric cross-port desired-signal gain correlation $\rho_U(k, \ell)$ between fluid-antenna
ports $k$ and $\ell$ on a normalized aperture of length $W$ with $N$ uniformly spaced ports and
effective signal and interference dimensions $(M_{\mathrm{eff}}, L)$. -/
@[nolint defsWithUnderscore]
def portRhoU (W : ℝ) (N k l : ℕ) (M_eff L : ℝ) : ℝ :=
  rhoU (portCorrelationMu W N k) (portCorrelationMu W N l) M_eff L

/-- Definitional expansion of `portRhoU`. -/
theorem portRhoU_def (W : ℝ) (N k l : ℕ) (M_eff L : ℝ) :
    portRhoU W N k l M_eff L =
      rhoU (portCorrelationMu W N k) (portCorrelationMu W N l) M_eff L := by rfl

/-- Geometric cross-port SIR correlation $\rho_X(k, \ell)$ between fluid-antenna ports $k$ and
$\ell$ on a normalized aperture of length $W$ with $N$ uniformly spaced ports. -/
@[nolint defsWithUnderscore]
def portRhoX (W : ℝ) (N k l : ℕ) (M_eff L : ℝ) : ℝ :=
  rhoX (portCorrelationMu W N k) (portCorrelationMu W N l) M_eff L

/-- Definitional expansion of `portRhoX`. -/
theorem portRhoX_def (W : ℝ) (N k l : ℕ) (M_eff L : ℝ) :
    portRhoX W N k l M_eff L =
      rhoX (portCorrelationMu W N k) (portCorrelationMu W N l) M_eff L := by rfl

/-- Geometric cross-port SIR correlation $\rho_X^{\mathrm{MRT}}(k, \ell)$ under MRT precoding
($M_{\mathrm{eff}} = M$). -/
@[nolint defsWithUnderscore]
def mrtPortRhoX (W : ℝ) (N k l M L : ℕ) : ℝ :=
  mrtRhoX (portCorrelationMu W N k) (portCorrelationMu W N l) M L

/-- Definitional expansion of `mrtPortRhoX`. -/
theorem mrtPortRhoX_def (W : ℝ) (N k l M L : ℕ) :
    mrtPortRhoX W N k l M L =
      mrtRhoX (portCorrelationMu W N k) (portCorrelationMu W N l) M L := by rfl

/-- Geometric cross-port SIR correlation $\rho_X^{\mathrm{ZF}}(k, \ell)$ under ZF precoding
($M_{\mathrm{eff}} = M - U + 1$). -/
@[nolint defsWithUnderscore]
def zfPortRhoX (W : ℝ) (N k l M U L : ℕ) : ℝ :=
  zfRhoX (portCorrelationMu W N k) (portCorrelationMu W N l) M U L

/-- Definitional expansion of `zfPortRhoX`. -/
theorem zfPortRhoX_def (W : ℝ) (N k l M U L : ℕ) :
    zfPortRhoX W N k l M U L =
      zfRhoX (portCorrelationMu W N k) (portCorrelationMu W N l) M U L := by rfl

/-- Symmetry of `portRhoU` in the port indices $k$ and $\ell$. -/
theorem portRhoU_comm (W : ℝ) (N k l : ℕ) (M_eff L : ℝ) :
    portRhoU W N k l M_eff L = portRhoU W N l k M_eff L := by
  rw [portRhoU_def, portRhoU_def]
  exact rhoU_comm (portCorrelationMu W N k) (portCorrelationMu W N l) M_eff L

/-- Symmetry of `portRhoX` in the port indices $k$ and $\ell$. -/
theorem portRhoX_comm (W : ℝ) (N k l : ℕ) (M_eff L : ℝ) :
    portRhoX W N k l M_eff L = portRhoX W N l k M_eff L := by
  rw [portRhoX_def, portRhoX_def]
  exact rhoX_comm (portCorrelationMu W N k) (portCorrelationMu W N l) M_eff L

/-- Nonnegativity of `portRhoU` for $M_{\mathrm{eff}} \ge 0$ and $L \ge 0$. -/
theorem portRhoU_nonneg (W : ℝ) (N k l : ℕ) {M_eff L : ℝ} (hM : 0 ≤ M_eff) (hL : 0 ≤ L) :
    0 ≤ portRhoU W N k l M_eff L := by
  rw [portRhoU_def]
  exact rhoU_nonneg (portCorrelationMu W N k) (portCorrelationMu W N l) hM hL

/-- Unconditional upper bound `portRhoU W N k l M_eff L ≤ 1` induced by the Bessel bound
$|\mu_k| \le 1$ when $M_{\mathrm{eff}} \ge 0$, $L \ge 0$, and $M_{\mathrm{eff}} + L > 0$. -/
theorem portRhoU_le_one (W : ℝ) (N k l : ℕ) {M_eff L : ℝ}
    (hM : 0 ≤ M_eff) (hL : 0 ≤ L) (hML : 0 < M_eff + L) :
    portRhoU W N k l M_eff L ≤ 1 := by
  rw [portRhoU_def]
  exact rhoU_le_one (abs_portCorrelationMu_le_one W N k) (abs_portCorrelationMu_le_one W N l)
    hM hL hML

/-- Nonnegativity of `portRhoX` for $M_{\mathrm{eff}} \ge 0$ and $L \ge 0$. -/
theorem portRhoX_nonneg (W : ℝ) (N k l : ℕ) {M_eff L : ℝ} (hM : 0 ≤ M_eff) (hL : 0 ≤ L) :
    0 ≤ portRhoX W N k l M_eff L := by
  rw [portRhoX_def]
  exact rhoX_nonneg (portCorrelationMu W N k) (portCorrelationMu W N l) hM hL

/-- Attenuation of geometric cross-port SIR correlation relative to desired-gain correlation:
`portRhoX W N k l M_eff L ≤ portRhoU W N k l M_eff L` for $M_{\mathrm{eff}} \ge 0$ and
$L > 0$. -/
theorem portRhoX_le_portRhoU (W : ℝ) (N k l : ℕ) {M_eff L : ℝ}
    (hM : 0 ≤ M_eff) (hL : 0 < L) :
    portRhoX W N k l M_eff L ≤ portRhoU W N k l M_eff L := by
  rw [portRhoX_def, portRhoU_def]
  exact rhoX_le_rhoU (portCorrelationMu W N k) (portCorrelationMu W N l) hM hL

/-- Unconditional upper bound `portRhoX W N k l M_eff L ≤ 1` for $M_{\mathrm{eff}} \ge 0$ and
$L > 0$. -/
theorem portRhoX_le_one (W : ℝ) (N k l : ℕ) {M_eff L : ℝ} (hM : 0 ≤ M_eff) (hL : 0 < L) :
    portRhoX W N k l M_eff L ≤ 1 :=
  (portRhoX_le_portRhoU W N k l hM hL).trans
    (portRhoU_le_one W N k l hM hL.le (by linarith))

/-- At the reference port pair $(k, \ell) = (1, 1)$, $\mu_1 = 1$ reduces `portRhoU` to
$M_{\mathrm{eff}} / (M_{\mathrm{eff}} + L)$. -/
@[simp]
theorem portRhoU_one_one (W : ℝ) (N : ℕ) (M_eff L : ℝ) :
    portRhoU W N 1 1 M_eff L = M_eff / (M_eff + L) := by
  simp [portRhoU_def, rhoU_def, portCorrelationMu_one]

/-- At the reference port pair $(k, \ell) = (1, 1)$, $\mu_1 = 1$ reduces `portRhoX` to
$\frac{M_{\mathrm{eff}}}{M_{\mathrm{eff}} + L} \frac{L}{L + M_{\mathrm{eff}} + 1}$. -/
@[simp]
theorem portRhoX_one_one (W : ℝ) (N : ℕ) (M_eff L : ℝ) :
    portRhoX W N 1 1 M_eff L = (M_eff / (M_eff + L)) * (L / (L + M_eff + 1)) := by
  simp [portRhoX_def, rhoX_def, rhoU_def, portCorrelationMu_one]

/-- For multiuser operation $1 < U \le M$ with $L = U - 1$ interferers and nonzero spatial
overlap $\mu_k \mu_\ell \neq 0$, MRT yields strictly smaller geometric cross-port SIR
correlation than ZF if and only if $(U - 1) U < (M - U + 1) M$. -/
theorem mrtPortRhoX_lt_zfPortRhoX_iff {W : ℝ} {N k l M U L : ℕ}
    (hmu : portCorrelationMu W N k * portCorrelationMu W N l ≠ 0)
    (hU : 1 < U) (hUM : U ≤ M) (hL : L = U - 1) :
    mrtPortRhoX W N k l M L < zfPortRhoX W N k l M U L ↔
      (U - 1) * U < (M - U + 1) * M := by
  rw [mrtPortRhoX_def, zfPortRhoX_def]
  exact mrtRhoX_lt_zfRhoX_iff hmu hU hUM hL

/-- At the reference port pair $(k, \ell) = (1, 1)$, MRT yields strictly smaller geometric
cross-port SIR correlation than ZF if and only if $(U - 1) U < (M - U + 1) M$, unconditionally
in the aperture $W$ and port count $N$. -/
theorem mrtPortRhoX_one_one_lt_zfPortRhoX_one_one_iff (W : ℝ) (N : ℕ) {M U L : ℕ}
    (hU : 1 < U) (hUM : U ≤ M) (hL : L = U - 1) :
    mrtPortRhoX W N 1 1 M L < zfPortRhoX W N 1 1 M U L ↔
      (U - 1) * U < (M - U + 1) * M := by
  refine mrtPortRhoX_lt_zfPortRhoX_iff ?_ hU hUM hL
  simp [portCorrelationMu_one]

/-- Lower bound $\cos |x| \le J_0(x)$ for $|x| \le \pi$ from the integral representation
$J_0(x) = \frac{1}{\pi} \int_0^\pi \cos(x \sin \theta)\,\mathrm{d}\theta$. -/
theorem cos_abs_le_besselJ_zero {x : ℝ} (hx : |x| ≤ Real.pi) :
    Real.cos |x| ≤ Real.besselJ 0 x := by
  have hb := Real.besselJ_int_eq_integral 0 x
  simp only [Int.cast_zero, zero_mul, sub_zero] at hb
  rw [hb]
  have hconst : Real.pi⁻¹ * (∫ _θ in (0 : ℝ)..Real.pi, Real.cos |x|) = Real.cos |x| := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      inv_mul_cancel_left₀ Real.pi_ne_zero]
  rw [← hconst]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Real.pi_pos.le
    intervalIntegrable_const ((Real.continuous_cos.comp
      (continuous_const.mul Real.continuous_sin)).intervalIntegrable 0 Real.pi) fun θ _ ↦ ?_)
    (inv_nonneg.mpr Real.pi_pos.le)
  have habs : |x * Real.sin θ| ≤ |x| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one θ)
  rw [← Real.cos_abs (x * Real.sin θ)]
  exact Real.antitoneOn_cos ⟨abs_nonneg _, habs.trans hx⟩ ⟨abs_nonneg _, hx⟩ habs

/-- Strict positivity $0 < J_0(x)$ on $(-\pi / 2, \pi / 2)$. -/
theorem besselJ_zero_pos_of_abs_lt_pi_div_two {x : ℝ} (hx : |x| < Real.pi / 2) :
    0 < Real.besselJ 0 x :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg x, Real.pi_pos], hx⟩).trans_le
    (cos_abs_le_besselJ_zero (by linarith [Real.pi_pos]))

/-- Strict positivity $0 < \mu_k$ of the Bessel reference-port correlation coefficient whenever
$\left|2\pi W \frac{k - 1}{N - 1}\right| < \frac{\pi}{2}$. -/
theorem portCorrelationMu_pos {W : ℝ} {N k : ℕ}
    (h : |2 * Real.pi * W * (((k : ℝ) - 1) / ((N : ℝ) - 1))| < Real.pi / 2) :
    0 < portCorrelationMu W N k := by
  rw [portCorrelationMu_def]; exact besselJ_zero_pos_of_abs_lt_pi_div_two h

private lemma portCorrelationMu_mul_ne_zero_W025_N8 :
    portCorrelationMu (1 / 4) 8 1 * portCorrelationMu (1 / 4) 8 2 ≠ 0 := by
  rw [portCorrelationMu_one, one_mul]
  refine (portCorrelationMu_pos ?_).ne'
  have harg : 2 * Real.pi * (1 / 4) * (((2 : ℕ) - 1 : ℝ) / ((8 : ℕ) - 1 : ℝ)) = Real.pi / 14 := by
    norm_num; ring
  rw [harg, abs_of_pos (by positivity)]
  linarith [Real.pi_pos]

/-- On distinct fluid-antenna ports $(k, \ell) = (1, 2)$ with compact aperture $W = 1 / 4$ and
$N = 8$, the baseline configuration $M = 8, U = 4, L = 3$ satisfies
$\rho_X^{\mathrm{MRT}}(1, 2) < \rho_X^{\mathrm{ZF}}(1, 2)$. -/
theorem mrtPortRhoX_lt_zfPortRhoX_benchmark_W025_N8_M8_U4 :
    mrtPortRhoX (1 / 4) 8 1 2 8 3 < zfPortRhoX (1 / 4) 8 1 2 8 4 3 := by
  rw [mrtPortRhoX_def, zfPortRhoX_def]
  exact mrtRhoX_lt_zfRhoX_benchmark_M8_U4 portCorrelationMu_mul_ne_zero_W025_N8

/-- On distinct fluid-antenna ports $(k, \ell) = (1, 2)$ with compact aperture $W = 1 / 4$ and
$N = 8$, the fully loaded configuration $M = 4, U = 4, L = 3$ reverses the ordering:
$\rho_X^{\mathrm{ZF}}(1, 2) < \rho_X^{\mathrm{MRT}}(1, 2)$. -/
theorem counterexample_mrtPortRhoX_gt_zfPortRhoX_W025_N8_M4_U4 :
    zfPortRhoX (1 / 4) 8 1 2 4 4 3 < mrtPortRhoX (1 / 4) 8 1 2 4 3 := by
  rw [mrtPortRhoX_def, zfPortRhoX_def]
  exact (counterexample_mrtRhoX_gt_zfRhoX_M4_U4 portCorrelationMu_mul_ne_zero_W025_N8).1

/-! ### 2. End-to-End Per-Port SIR Law and Reference-Port MRT Coupling -/

/-- If the per-port desired signal power `desiredPower (h_uk ω) (w ω u)` has law $\Gamma(a, 1)$
and the aggregate multiuser interference power `interferencePower u (h_uk ω) (w ω)` has law
$\Gamma(b, 1)$ independently ($a, b > 0$), then `portSIR u (h_uk ω) (w ω)` follows the
Beta-prime distribution $\beta'(a, b)$. -/
theorem hasLaw_portSIR_betaPrimeMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U M : ℕ} (u : Fin U) {h_uk : Ω → Fin M → ℂ} {w : Ω → Fin U → Fin M → ℂ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hIndep : IndepFun (fun ω ↦ desiredPower (h_uk ω) (w ω u))
      (fun ω ↦ interferencePower u (h_uk ω) (w ω)) P)
    (hU : HasLaw (fun ω ↦ desiredPower (h_uk ω) (w ω u)) (gammaMeasure a 1) P)
    (hV : HasLaw (fun ω ↦ interferencePower u (h_uk ω) (w ω)) (gammaMeasure b 1) P) :
    HasLaw (fun ω ↦ portSIR u (h_uk ω) (w ω)) (betaPrimeMeasure a b) P := by
  simp_rw [portSIR_def]
  exact hasLaw_sir_betaPrimeMeasure ha hb hIndep hU hV

/-- Deterministic Cauchy–Schwarz upper bound on reference-port MRT interference: for any user
$u$ and reference-port channel vectors $\mathbf{h}_{1,1}, \ldots, \mathbf{h}_{U,1} \in
\mathbb{C}^M$, the reference-port MRT interference power satisfies
$V_1^{\mathrm{MRT}} \le (U - 1) U_1^{\mathrm{MRT}}$. -/
theorem interferencePower_mrt_ref_le {U M : ℕ} (u : Fin U) (h1 : Fin U → Fin M → ℂ) :
    interferencePower u (h1 u) (fun i ↦ mrtPrecoder (h1 i)) ≤
      ((U - 1 : ℕ) : ℝ) * desiredPower (h1 u) (mrtPrecoder (h1 u)) := by
  rw [interferencePower_def, desiredPower_ref_mrtPrecoder]
  have hterm : ∀ i ∈ Finset.univ.erase u,
      ‖hermitianInner (h1 u) (mrtPrecoder (h1 i))‖ ^ 2 ≤ vecNormSq (h1 u) := by
    intro i _
    by_cases hi : h1 i = 0
    · rw [hi, mrtPrecoder_zero, hermitianInner_zero_right, norm_zero, zero_pow two_ne_zero]
      exact vecNormSq_nonneg (h1 u)
    · calc
        ‖hermitianInner (h1 u) (mrtPrecoder (h1 i))‖ ^ 2 ≤
            vecNormSq (h1 u) * vecNormSq (mrtPrecoder (h1 i)) :=
          norm_hermitianInner_sq_le (h1 u) (mrtPrecoder (h1 i))
        _ = vecNormSq (h1 u) := by rw [vecNormSq_mrtPrecoder hi, mul_one]
  calc
    ∑ i ∈ Finset.univ.erase u, ‖hermitianInner (h1 u) (mrtPrecoder (h1 i))‖ ^ 2 ≤
        ∑ _i ∈ Finset.univ.erase u, vecNormSq (h1 u) := Finset.sum_le_sum hterm
    _ = ((Finset.univ.erase u).card : ℝ) * vecNormSq (h1 u) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((U - 1 : ℕ) : ℝ) * vecNormSq (h1 u) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

/-- Deterministic lower bound on the reference-port MRT SIR: whenever $1 < U$ and the
reference-port MRT interference power is strictly positive, the reference-port SIR is bounded
below by $\frac{1}{U - 1}$. -/
theorem inv_sub_one_le_portSIR_mrt_ref {U M : ℕ} (hU : 1 < U) (u : Fin U)
    {h1 : Fin U → Fin M → ℂ}
    (hpos : 0 < interferencePower u (h1 u) (fun i ↦ mrtPrecoder (h1 i))) :
    1 / ((U - 1 : ℕ) : ℝ) ≤ portSIR u (h1 u) (fun i ↦ mrtPrecoder (h1 i)) := by
  rw [portSIR_def]
  have hU1 : (0 : ℝ) < ((U - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hU
  have hle := interferencePower_mrt_ref_le u h1
  rw [div_le_div_iff₀ hU1 hpos]
  linarith

private lemma prob_portSIR_mrt_ref_lt_eq_zero_lt_mrtSirCdf_of_ae_pos {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U M : ℕ} (hM : 1 ≤ M)
    (hU : 1 < U) (u : Fin U) {h1 : Ω → Fin U → Fin M → ℂ} {gamma : ℝ}
    (hgamma_pos : 0 < gamma) (hgamma_lt : gamma < 1 / ((U - 1 : ℕ) : ℝ))
    (hpos : ∀ᵐ ω ∂P, 0 < interferencePower u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i))) :
    P.real {ω | portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i)) < gamma} = 0 ∧
      P.real {ω | gamma ≤ portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i))} = 1 ∧
      P.real {ω | portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i)) < gamma} <
        mrtSirCdf M (U - 1) gamma := by
  have hae : ∀ᵐ ω ∂P, gamma ≤ portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i)) := by
    filter_upwards [hpos] with ω hω
    exact hgamma_lt.le.trans (inv_sub_one_le_portSIR_mrt_ref hU u hω)
  have hnull : P {ω | portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i)) < gamma} = 0 :=
    measure_mono_null (fun _ hω ↦ not_le.mpr hω) (ae_iff.mp hae)
  have hzero : P.real {ω | portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i)) < gamma} = 0 := by
    simp [Measure.real, hnull]
  have hfull : P {ω | gamma ≤ portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i))} = 1 := by
    have hcompl : P {ω | gamma ≤ portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i))}ᶜ = 0 :=
      ae_iff.mp hae
    refine le_antisymm prob_le_one ?_
    calc
      (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P ({ω | gamma ≤ portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i))} ∪
            {ω | gamma ≤ portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i))}ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ P {ω | gamma ≤ portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i))} +
            P {ω | gamma ≤ portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i))}ᶜ :=
          measure_union_le _ _
      _ = P {ω | gamma ≤ portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i))} := by
          rw [hcompl, add_zero]
  have hone : P.real {ω | gamma ≤ portSIR u (h1 ω u) (fun i ↦ mrtPrecoder (h1 ω i))} = 1 := by
    simp [Measure.real, hfull]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hL_pos : (0 : ℝ) < ((U - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hU
  have hcdf_pos : 0 < mrtSirCdf M (U - 1) gamma := by
    rw [mrtSirCdf_def, singlePortOutage_def,
      TauCeti.regularizedIncompleteBeta_pos_iff hM_pos hL_pos]
    exact div_pos hgamma_pos (by linarith)
  exact ⟨hzero, hone, hzero ▸ hcdf_pos⟩

/-- Under mutually independent standard circularly symmetric complex Gaussian reference-port
channels $\mathbf{h}_{1,1}, \ldots, \mathbf{h}_{U,1} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$
with $M \ge 1$ and $U > 1$, the reference-port MRT aggregate interference power
$V_1^{\mathrm{MRT}}$ is almost surely strictly positive. -/
theorem ae_pos_interferencePower_mrt_ref {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U M : ℕ} (hM : 1 ≤ M) (hU : 1 < U) (u : Fin U)
    {h1 : Fin U → Ω → Fin M → ℂ} (hIndep : iIndepFun h1 P)
    (hLaw : ∀ i : Fin U,
      HasLaw (h1 i) (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P) :
    ∀ᵐ ω ∂P, 0 < interferencePower u (h1 u ω) (fun i ↦ mrtPrecoder (h1 i ω)) := by
  have : IsProbabilityMeasure P := ⟨by
    have hmap := congrArg (· Set.univ) (hLaw u).map_eq
    rwa [Measure.map_apply_of_aemeasurable (hLaw u).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ (μ := properComplexGaussianMeasure (0 : Fin M → ℂ) 1)]
      at hmap⟩
  let j : Fin U := if u.1 = 0 then ⟨1, hU⟩ else ⟨0, by omega⟩
  have hju : j ≠ u := by
    intro h; by_cases hu0 : u.1 = 0 <;> simp [j, hu0, Fin.ext_iff] at h; omega
  have hle (ω : Ω) : desiredPower (h1 u ω) (mrtPrecoder (h1 j ω)) ≤
      interferencePower u (h1 u ω) (fun i ↦ mrtPrecoder (h1 i ω)) := by
    rw [interferencePower_def, desiredPower_def]
    exact Finset.single_le_sum
      (f := fun i ↦ ‖hermitianInner (h1 u ω) (mrtPrecoder (h1 i ω))‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_erase.mpr ⟨hju, Finset.mem_univ j⟩)
  have hG_meas : Measurable fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦
      desiredPower p.1 (mrtPrecoder p.2) := by
    simp_rw [desiredPower_def, hermitianInner_eq_sum, mrtPrecoder_def, vecNorm_def, vecNormSq_def]
    have hnorm : Measurable fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦
        Real.sqrt (∑ m : Fin M, ‖p.2 m‖ ^ 2) := by fun_prop
    refine (continuous_norm.pow 2).measurable.comp (Finset.measurable_sum Finset.univ fun m _ ↦ ?_)
    exact (by fun_prop : Measurable fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ star (p.1 m)).mul
      (((Complex.continuous_ofReal.measurable.comp hnorm).inv).mul
        (by fun_prop : Measurable fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ p.2 m))
  have hs : MeasurableSet {p : (Fin M → ℂ) × (Fin M → ℂ) |
      desiredPower p.1 (mrtPrecoder p.2) ≤ 0} := measurableSet_le hG_meas measurable_const
  have hPair_map : P.map (fun ω ↦ (h1 u ω, h1 j ω)) =
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1).prod
        (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hLaw u).aemeasurable
      (hLaw j).aemeasurable).mp (hIndep.indepFun hju.symm), (hLaw u).map_eq, (hLaw j).map_eq]
  have hprod_pos : ∀ᵐ p : (Fin M → ℂ) × (Fin M → ℂ) ∂
      (properComplexGaussianMeasure (0 : Fin M → ℂ) 1).prod
        (properComplexGaussianMeasure (0 : Fin M → ℂ) 1),
      0 < desiredPower p.1 (mrtPrecoder p.2) := by
    rw [ae_iff]
    have hEq : {p : (Fin M → ℂ) × (Fin M → ℂ) | ¬0 < desiredPower p.1 (mrtPrecoder p.2)} =
        {p | desiredPower p.1 (mrtPrecoder p.2) ≤ 0} := by ext p; simp
    rw [hEq, Measure.prod_apply_symm hs]
    have : NeZero M := ⟨by omega⟩
    have hlaw_ref := hasLaw_desiredPower_ref_mrt (M := M) ⟨aemeasurable_id, Measure.map_id⟩
    have hae_z2 : ∀ᵐ z₂ ∂properComplexGaussianMeasure (0 : Fin M → ℂ) 1,
        0 < desiredPower z₂ (mrtPrecoder z₂) :=
      (ae_map_iff hlaw_ref.aemeasurable (measurableSet_lt measurable_const measurable_id)).mp
        (hlaw_ref.map_eq ▸ ae_pos_gammaMeasure (M : ℝ) 1)
    have hae_sec : ∀ᵐ z₂ ∂properComplexGaussianMeasure (0 : Fin M → ℂ) 1,
        properComplexGaussianMeasure (0 : Fin M → ℂ) 1
          ((fun z₁ ↦ (z₁, z₂)) ⁻¹' {p | desiredPower p.1 (mrtPrecoder p.2) ≤ 0}) = 0 := by
      filter_upwards [hae_z2] with z₂ hz₂
      have hz₂_ne : z₂ ≠ 0 := fun h0 ↦ by simp [h0, desiredPower_def] at hz₂
      have hlaw1 := hasLaw_desiredPower_of_vecNormSq_eq_one (vecNormSq_mrtPrecoder hz₂_ne)
        ⟨aemeasurable_id, Measure.map_id⟩
      have hpos1 : ∀ᵐ z₁ ∂properComplexGaussianMeasure (0 : Fin M → ℂ) 1,
          0 < desiredPower z₁ (mrtPrecoder z₂) :=
        (ae_map_iff hlaw1.aemeasurable (measurableSet_lt measurable_const measurable_id)).mp
          (hlaw1.map_eq ▸ ae_pos_gammaMeasure 1 1)
      have hsub : ((fun z₁ : Fin M → ℂ ↦ (z₁, z₂)) ⁻¹'
          {p | desiredPower p.1 (mrtPrecoder p.2) ≤ 0}) ⊆
          {z₁ | ¬0 < desiredPower z₁ (mrtPrecoder z₂)} := fun _ hle0 hgt0 ↦ not_lt_of_ge hle0 hgt0
      exact measure_mono_null hsub (ae_iff.mp hpos1)
    rw [lintegral_congr_ae hae_sec, lintegral_zero]
  have hae_term : ∀ᵐ ω ∂P, 0 < desiredPower (h1 u ω) (mrtPrecoder (h1 j ω)) :=
    (ae_map_iff ((hLaw u).aemeasurable.prodMk (hLaw j).aemeasurable)
      (measurableSet_lt measurable_const hG_meas)).mp (hPair_map ▸ hprod_pos)
  filter_upwards [hae_term] with ω hω using hω.trans_le (hle ω)

/-- Under mutually independent standard circularly symmetric complex Gaussian reference-port
channels $\mathbf{h}_{1,1}, \ldots, \mathbf{h}_{U,1} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$
with $1 \le M$, $1 < U$, and $0 < \gamma < \frac{1}{U - 1}$, the true reference-port MRT outage
probability equals $0$ (with complementary reliability $1$), strictly smaller than the positive
Beta-prime single-port CDF `mrtSirCdf M (U - 1) gamma > 0`. -/
theorem prob_portSIR_mrt_ref_lt_eq_zero_lt_mrtSirCdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U M : ℕ} (hM : 1 ≤ M) (hU : 1 < U) (u : Fin U)
    {h1 : Fin U → Ω → Fin M → ℂ} (hIndep : iIndepFun h1 P)
    (hLaw : ∀ i : Fin U,
      HasLaw (h1 i) (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    {gamma : ℝ} (hgamma_pos : 0 < gamma)
    (hgamma_lt : gamma < 1 / ((U - 1 : ℕ) : ℝ)) :
    P.real {ω | portSIR u (h1 u ω) (fun i ↦ mrtPrecoder (h1 i ω)) < gamma} = 0 ∧
      P.real {ω | gamma ≤ portSIR u (h1 u ω) (fun i ↦ mrtPrecoder (h1 i ω))} = 1 ∧
      P.real {ω | portSIR u (h1 u ω) (fun i ↦ mrtPrecoder (h1 i ω)) < gamma} <
        mrtSirCdf M (U - 1) gamma := by
  have : IsProbabilityMeasure P := ⟨by
    have hmap := congrArg (· Set.univ) (hLaw u).map_eq
    rwa [Measure.map_apply_of_aemeasurable (hLaw u).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ (μ := properComplexGaussianMeasure (0 : Fin M → ℂ) 1)]
      at hmap⟩
  exact prob_portSIR_mrt_ref_lt_eq_zero_lt_mrtSirCdf_of_ae_pos hM hU u (h1 := fun ω i ↦ h1 i ω)
    hgamma_pos hgamma_lt (ae_pos_interferencePower_mrt_ref hM hU u hIndep hLaw)

/-- Product-measure probability law on $(\mathbb{C}^8)^4$ of four mutually independent
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_8)$ reference-port channel vectors for the $M = 8, U = 4$
multiuser configuration. -/
@[nolint defsWithUnderscore]
def mrtRefCounterexampleMeasure : Measure (Fin 4 → Fin 8 → ℂ) :=
  Measure.pi fun _ : Fin 4 ↦ properComplexGaussianMeasure (0 : Fin 8 → ℂ) 1

/-- Definitional expansion of `mrtRefCounterexampleMeasure`. -/
theorem mrtRefCounterexampleMeasure_def :
    mrtRefCounterexampleMeasure =
      Measure.pi fun _ : Fin 4 ↦ properComplexGaussianMeasure (0 : Fin 8 → ℂ) 1 := by rfl

/-- Explicit product-measure counterexample at $M = 8, U = 4, L = 3, \gamma = 1 / 6 < 1 / 3$:
under mutually independent $\mathcal{CN}(\mathbf{0}, \mathbf{I}_8)$ reference-port channels, the
true reference-port MRT outage probability vanishes while `mrtSirCdf 8 3 (1 / 6) > 0`. -/
theorem counterexample_mrt_ref_outage_M8_U4 :
    IsProbabilityMeasure mrtRefCounterexampleMeasure ∧
      mrtRefCounterexampleMeasure.real
        {H : Fin 4 → Fin 8 → ℂ |
          portSIR (0 : Fin 4) (H 0) (fun i ↦ mrtPrecoder (H i)) < 1 / 6} = 0 ∧
      mrtRefCounterexampleMeasure.real
        {H : Fin 4 → Fin 8 → ℂ |
          portSIR (0 : Fin 4) (H 0) (fun i ↦ mrtPrecoder (H i)) < 1 / 6} <
        mrtSirCdf 8 3 (1 / 6) := by
  rw [mrtRefCounterexampleMeasure_def]
  refine ⟨inferInstance, ?_⟩
  have hIndep : iIndepFun (fun (i : Fin 4) (H : Fin 4 → Fin 8 → ℂ) ↦ H i)
      (Measure.pi fun _ : Fin 4 ↦ properComplexGaussianMeasure (0 : Fin 8 → ℂ) 1) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hLaw (i : Fin 4) : HasLaw (fun H : Fin 4 → Fin 8 → ℂ ↦ H i)
      (properComplexGaussianMeasure (0 : Fin 8 → ℂ) 1)
      (Measure.pi fun _ : Fin 4 ↦ properComplexGaussianMeasure (0 : Fin 8 → ℂ) 1) :=
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval
        (fun _ : Fin 4 ↦ properComplexGaussianMeasure (0 : Fin 8 → ℂ) 1) i).map_eq⟩
  have hout := prob_portSIR_mrt_ref_lt_eq_zero_lt_mrtSirCdf (by omega) (by omega) (0 : Fin 4)
    hIndep hLaw (gamma := 1 / 6) (by norm_num) (by norm_num)
  exact ⟨hout.1, hout.2.2⟩

/-- At an uncorrelated non-reference port ($\mu_k = 0$) with $M \ge 1$ and independent
$\mathbf{x}_0, \mathbf{x}_k \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$, even using the random
MRT beamformer $\mathbf{w}_u^{\mathrm{MRT}} = \mathbf{x}_0 / \|\mathbf{x}_0\|$ unconditionally,
the squared projection $|\mathbf{g}_{u,k}^{\mathsf{H}}\mathbf{w}_u^{\mathrm{MRT}}|^2$ has law
$\mathrm{Exp}(1) = \Gamma(1, 1)$ rather than $\Gamma(M, 1)$. -/
theorem hasLaw_desiredPower_displaced_zero_mrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} [NeZero M] {x0 xk : Ω → Fin M → ℂ}
    (hx0 : HasLaw x0 (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hxk : HasLaw xk (properComplexGaussianMeasure (0 : Fin M → ℂ) 1) P)
    (hind : IndepFun x0 xk P) :
    HasLaw (fun ω ↦ desiredPower (displacedGaussianVec 0 (x0 ω) (xk ω)) (mrtPrecoder (x0 ω)))
      (gammaMeasure 1 1) P := by
  let μ := properComplexGaussianMeasure (0 : Fin M → ℂ) 1
  have : IsProbabilityMeasure P := ⟨by
    have hmap := congrArg (· Set.univ) hx0.map_eq
    rwa [Measure.map_apply_of_aemeasurable hx0.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ (μ := μ)] at hmap⟩
  have hJoint : HasLaw (fun ω ↦ (x0 ω, xk ω)) (μ.prod μ) P :=
    ⟨hx0.aemeasurable.prodMk hxk.aemeasurable,
      ((indepFun_iff_map_prod_eq_prod_map_map hx0.aemeasurable hxk.aemeasurable).mp hind).trans
        (by rw [hx0.map_eq, hxk.map_eq])⟩
  let F : (Fin M → ℂ) × (Fin M → ℂ) → ℝ := fun p ↦ desiredPower p.2 (mrtPrecoder p.1)
  have hF : Measurable F := by
    simp_rw [F, desiredPower_def, hermitianInner_eq_sum, mrtPrecoder_def, vecNorm_def,
      vecNormSq_def]
    have hnorm : Measurable fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦
        Real.sqrt (∑ m : Fin M, ‖p.1 m‖ ^ 2) := by fun_prop
    refine (continuous_norm.pow 2).measurable.comp (Finset.measurable_sum Finset.univ fun m _ ↦ ?_)
    exact (by fun_prop : Measurable fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ star (p.2 m)).mul
      (((Complex.continuous_ofReal.measurable.comp hnorm).inv).mul
        (by fun_prop : Measurable fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ p.1 m))
  have hProd : HasLaw F (gammaMeasure 1 1) (μ.prod μ) := by
    refine HasLaw.mk hF.aemeasurable (Measure.ext fun s hs ↦ ?_)
    rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs)]
    have hlaw_ref := hasLaw_desiredPower_ref_mrt (M := M) (P := μ) ⟨aemeasurable_id, Measure.map_id⟩
    have hae_pos : ∀ᵐ z ∂μ, 0 < desiredPower z (mrtPrecoder z) :=
      (ae_map_iff hlaw_ref.aemeasurable (measurableSet_lt measurable_const measurable_id)).mp
        (hlaw_ref.map_eq ▸ ae_pos_gammaMeasure (M : ℝ) 1)
    have hae_sec : ∀ᵐ z ∂μ, μ ((fun y ↦ (z, y)) ⁻¹' (F ⁻¹' s)) = gammaMeasure 1 1 s := by
      filter_upwards [hae_pos] with z hz
      have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0, desiredPower_def] at hz
      have hlaw1 := hasLaw_desiredPower_of_vecNormSq_eq_one (vecNormSq_mrtPrecoder hz_ne)
        (P := μ) ⟨aemeasurable_id, Measure.map_id⟩
      have hmeas1 : Measurable fun y : Fin M → ℂ ↦ desiredPower y (mrtPrecoder z) := by
        simp_rw [desiredPower_def, hermitianInner_eq_sum]
        fun_prop
      change μ ((fun y ↦ desiredPower y (mrtPrecoder z)) ⁻¹' s) = gammaMeasure 1 1 s
      rw [← Measure.map_apply hmeas1 hs]
      exact congrArg (· s) hlaw1.map_eq
    rw [lintegral_congr_ae hae_sec, lintegral_const, measure_univ, mul_one]
  simpa only [Function.comp_def, F, displacedGaussianVec_zero] using hProd.fun_comp hJoint

/-! ### 3. Random-Variable First-Order Taylor Linearized SIR Correlation -/

/-- Relative interference fluctuation $\delta_k(\omega) = (V_k(\omega) - \bar{V}) / \bar{V}$
around a reference interference level $\bar{V}$. -/
@[nolint defsWithUnderscore]
def relInterferenceFluctuation {Ω : Type*} (V_k : Ω → ℝ) (barV : ℝ) (ω : Ω) : ℝ :=
  (V_k ω - barV) / barV

/-- Unapplied definitional form of `relInterferenceFluctuation`. -/
theorem relInterferenceFluctuation_def {Ω : Type*} (V_k : Ω → ℝ) (barV : ℝ) :
    relInterferenceFluctuation V_k barV = fun ω ↦ (V_k ω - barV) / barV := by rfl

/-- Pointwise evaluation of `relInterferenceFluctuation`. -/
@[simp]
theorem relInterferenceFluctuation_apply {Ω : Type*} (V_k : Ω → ℝ) (barV : ℝ) (ω : Ω) :
    relInterferenceFluctuation V_k barV ω = (V_k ω - barV) / barV := by rfl

/-- First-order Taylor linearized per-port SIR random variable around $\bar{V}$:
$X_{u,k}^{\mathrm{lin}}(\omega) = \frac{U_k(\omega)}{\bar{V}} -
\frac{U_k(\omega)}{\bar{V}}\,\delta_k(\omega)$. -/
@[nolint defsWithUnderscore]
def linearizedSirRV {Ω : Type*} (U_k V_k : Ω → ℝ) (barV : ℝ) (ω : Ω) : ℝ :=
  (U_k ω / barV) - (U_k ω / barV) * relInterferenceFluctuation V_k barV ω

/-- Unapplied definitional form of `linearizedSirRV`. -/
theorem linearizedSirRV_def {Ω : Type*} (U_k V_k : Ω → ℝ) (barV : ℝ) :
    linearizedSirRV U_k V_k barV =
      fun ω ↦ (U_k ω / barV) - (U_k ω / barV) * relInterferenceFluctuation V_k barV ω := by rfl

/-- Pointwise evaluation of `linearizedSirRV`. -/
@[simp]
theorem linearizedSirRV_apply {Ω : Type*} (U_k V_k : Ω → ℝ) (barV : ℝ) (ω : Ω) :
    linearizedSirRV U_k V_k barV ω =
      (U_k ω / barV) - (U_k ω / barV) * relInterferenceFluctuation V_k barV ω := by rfl

/-- Exact second-order algebraic remainder between the true SIR $U_k(\omega) / V_k(\omega)$ and
its first-order Taylor linearization around $\bar{V}$ whenever $V_k(\omega) \neq 0$ and
$\bar{V} \neq 0$:
$\frac{U_k(\omega)}{V_k(\omega)} - X_{u,k}^{\mathrm{lin}}(\omega) =
\frac{U_k(\omega)}{\bar{V}^2 V_k(\omega)} (V_k(\omega) - \bar{V})^2$. -/
theorem div_sub_linearizedSirRV {Ω : Type*} (U_k V_k : Ω → ℝ) {barV : ℝ} {ω : Ω}
    (hV : V_k ω ≠ 0) (hbarV : barV ≠ 0) :
    U_k ω / V_k ω - linearizedSirRV U_k V_k barV ω =
      (U_k ω / (barV ^ 2 * V_k ω)) * (V_k ω - barV) ^ 2 := by
  simp only [linearizedSirRV_apply, relInterferenceFluctuation_apply]
  field_simp [hV, hbarV]
  ring

/-- Under $V_k \sim \Gamma(L, 1)$ with $L > 0$, the relative interference fluctuation
$\delta_k = (V_k - L) / L$ has zero expectation. -/
theorem integral_relInterferenceFluctuation_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V_k : Ω → ℝ} {L : ℝ} (hL : 0 < L)
    (hV : HasLaw V_k (gammaMeasure L 1) P) :
    ∫ ω, relInterferenceFluctuation V_k L ω ∂P = 0 := by
  let _ : IsProbabilityMeasure (gammaMeasure L 1) := isProbabilityMeasure_gammaMeasure hL one_pos
  let _ : IsProbabilityMeasure P := hV.isProbabilityMeasure
  have hV_int : Integrable V_k P :=
    (hV.memLp (memLp_id_gammaMeasure hL one_pos)).integrable one_le_two
  simp only [relInterferenceFluctuation_apply]
  rw [integral_div, integral_sub hV_int (integrable_const L),
    integral_of_hasLaw_gammaMeasure_unit hL hV]
  simp

/-- Under $V_k \sim \Gamma(L, 1)$ with $L > 0$, the relative interference fluctuation
$\delta_k = (V_k - L) / L$ belongs to $L^2(P)$. -/
theorem memLp_relInterferenceFluctuation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V_k : Ω → ℝ} {L : ℝ} (hL : 0 < L)
    (hV : HasLaw V_k (gammaMeasure L 1) P) :
    MemLp (relInterferenceFluctuation V_k L) 2 P := by
  let _ : IsProbabilityMeasure (gammaMeasure L 1) := isProbabilityMeasure_gammaMeasure hL one_pos
  let _ : IsProbabilityMeasure P := hV.isProbabilityMeasure
  have hV_lp : MemLp V_k 2 P := hV.memLp (memLp_id_gammaMeasure hL one_pos)
  have hrew : relInterferenceFluctuation V_k L = fun ω ↦ L⁻¹ * (V_k ω - L) := by
    ext ω; simp [relInterferenceFluctuation_apply, div_eq_inv_mul]
  rw [hrew]
  exact (hV_lp.sub (memLp_const L)).const_mul L⁻¹

/-- Under $V_k \sim \Gamma(L, 1)$ with $L > 0$, the variance of $\delta_k = (V_k - L) / L$
equals $1 / L$. -/
theorem variance_relInterferenceFluctuation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {V_k : Ω → ℝ} {L : ℝ} (hL : 0 < L)
    (hV : HasLaw V_k (gammaMeasure L 1) P) :
    ProbabilityTheory.variance (relInterferenceFluctuation V_k L) P = 1 / L := by
  let _ : IsProbabilityMeasure (gammaMeasure L 1) := isProbabilityMeasure_gammaMeasure hL one_pos
  let _ : IsProbabilityMeasure P := hV.isProbabilityMeasure
  have hV_lp : MemLp V_k 2 P := hV.memLp (memLp_id_gammaMeasure hL one_pos)
  have hrew : relInterferenceFluctuation V_k L = fun ω ↦ L⁻¹ * (V_k ω - L) := by
    ext ω; simp [relInterferenceFluctuation_apply, div_eq_inv_mul]
  rw [hrew, variance_const_mul, variance_sub_const hV_lp.aestronglyMeasurable L,
    variance_of_hasLaw_gammaMeasure_unit hL hV]
  field_simp [hL.ne']

private lemma indepFun_memLp_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    MemLp (fun ω ↦ X ω * Y ω) 2 P := by
  have hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := hX.integrable_norm_pow two_ne_zero
  have hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY.integrable_norm_pow two_ne_zero
  have hind2 : IndepFun (fun ω ↦ ‖X ω‖ ^ 2) (fun ω ↦ ‖Y ω‖ ^ 2) P :=
    hXY.comp (continuous_norm.pow 2).measurable (continuous_norm.pow 2).measurable
  have hprod : Integrable (fun ω ↦ ‖X ω * Y ω‖ ^ (2 : ℝ≥0∞).toReal) P := by
    refine (hind2.integrable_mul hX2 hY2).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [norm_mul, mul_pow]
  exact (integrable_norm_rpow_iff (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)
    two_ne_zero ENNReal.ofNat_ne_top).mp hprod

private lemma covariance_mul_zero_mean_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P)
    (hYZ : IndepFun Y Z P) (hXYZ : IndepFun (fun ω ↦ X ω * Y ω) Z P)
    (hZ0 : ∫ ω, Z ω ∂P = 0) :
    ProbabilityTheory.covariance X (fun ω ↦ Y ω * Z ω) P = 0 := by
  have hYZ_lp : MemLp (fun ω ↦ Y ω * Z ω) 2 P := indepFun_memLp_two_mul hYZ hY hZ
  rw [covariance_eq_sub hX hYZ_lp]
  change (∫ ω, X ω * (Y ω * Z ω) ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω * Z ω ∂P) = 0
  have h1 : ∫ ω, X ω * (Y ω * Z ω) ∂P = 0 := by
    have hassoc : (fun ω ↦ X ω * (Y ω * Z ω)) = fun ω ↦ (X ω * Y ω) * Z ω := by ext ω; ring
    rw [hassoc, hXYZ.integral_fun_mul_eq_mul_integral
      (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable) hZ.aestronglyMeasurable,
      hZ0, mul_zero]
  have h2 : ∫ ω, Y ω * Z ω ∂P = 0 := by
    rw [hYZ.integral_fun_mul_eq_mul_integral hY.aestronglyMeasurable hZ.aestronglyMeasurable,
      hZ0, mul_zero]
  rw [h1, h2, mul_zero, sub_zero]

/-- Vanishing of the right mixed covariance $\mathrm{Cov}(U_k, U_\ell \delta_\ell) = 0$ when
$(U_k, U_\ell)$ is independent of $V_\ell \sim \Gamma(L, 1)$ ($L > 0$) and
$U_k, U_\ell \in L^2(P)$. -/
theorem covariance_gain_mul_relInterferenceFluctuation_right {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U_k U_l V_l : Ω → ℝ} {L : ℝ} (hL : 0 < L)
    (hUk : MemLp U_k 2 P) (hUl : MemLp U_l 2 P)
    (hVl : HasLaw V_l (gammaMeasure L 1) P)
    (hUV : IndepFun (fun ω ↦ (U_k ω, U_l ω)) V_l P) :
    ProbabilityTheory.covariance U_k
      (fun ω ↦ U_l ω * relInterferenceFluctuation V_l L ω) P = 0 := by
  let _ : IsProbabilityMeasure (gammaMeasure L 1) := isProbabilityMeasure_gammaMeasure hL one_pos
  let _ : IsProbabilityMeasure P := hVl.isProbabilityMeasure
  have hδ_meas : Measurable (fun v : ℝ ↦ (v - L) / L) := by fun_prop
  exact covariance_mul_zero_mean_right hUk hUl (memLp_relInterferenceFluctuation hL hVl)
    (hUV.comp measurable_snd hδ_meas)
    (hUV.comp (measurable_fst.mul measurable_snd) hδ_meas)
    (integral_relInterferenceFluctuation_eq_zero hL hVl)

/-- Vanishing of the left mixed covariance $\mathrm{Cov}(U_k \delta_k, U_\ell) = 0$ when
$(U_k, U_\ell)$ is independent of $V_k \sim \Gamma(L, 1)$ ($L > 0$) and
$U_k, U_\ell \in L^2(P)$. -/
theorem covariance_gain_mul_relInterferenceFluctuation_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U_k U_l V_k : Ω → ℝ} {L : ℝ} (hL : 0 < L)
    (hUk : MemLp U_k 2 P) (hUl : MemLp U_l 2 P)
    (hVk : HasLaw V_k (gammaMeasure L 1) P)
    (hUV : IndepFun (fun ω ↦ (U_k ω, U_l ω)) V_k P) :
    ProbabilityTheory.covariance
      (fun ω ↦ U_k ω * relInterferenceFluctuation V_k L ω) U_l P = 0 := by
  rw [covariance_comm]
  exact covariance_gain_mul_relInterferenceFluctuation_right hL hUl hUk hVk
    (hUV.comp (measurable_snd.prodMk measurable_fst) measurable_id)

/-- Vanishing of the quadratic fluctuation covariance
$\mathrm{Cov}(U_k \delta_k, U_\ell \delta_\ell) = 0$ when $(U_k, U_\ell)$ is independent of
$(V_k, V_l)$ and $V_k, V_l \sim \Gamma(L, 1)$ ($L > 0$) are independent. -/
theorem covariance_mul_relInterferenceFluctuation_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U_k U_l V_k V_l : Ω → ℝ} {L : ℝ} (hL : 0 < L)
    (hUk : MemLp U_k 2 P) (hUl : MemLp U_l 2 P)
    (hVk : HasLaw V_k (gammaMeasure L 1) P) (hVl : HasLaw V_l (gammaMeasure L 1) P)
    (hUV : IndepFun (fun ω ↦ (U_k ω, U_l ω)) (fun ω ↦ (V_k ω, V_l ω)) P)
    (hVV : IndepFun V_k V_l P) :
    ProbabilityTheory.covariance
      (fun ω ↦ U_k ω * relInterferenceFluctuation V_k L ω)
      (fun ω ↦ U_l ω * relInterferenceFluctuation V_l L ω) P = 0 := by
  let _ : IsProbabilityMeasure (gammaMeasure L 1) := isProbabilityMeasure_gammaMeasure hL one_pos
  let _ : IsProbabilityMeasure P := hVk.isProbabilityMeasure
  let δ_k := relInterferenceFluctuation V_k L
  let δ_l := relInterferenceFluctuation V_l L
  have hδk_lp : MemLp δ_k 2 P := memLp_relInterferenceFluctuation hL hVk
  have hδl_lp : MemLp δ_l 2 P := memLp_relInterferenceFluctuation hL hVl
  have hδk_zero : ∫ ω, δ_k ω ∂P = 0 := integral_relInterferenceFluctuation_eq_zero hL hVk
  have hδl_zero : ∫ ω, δ_l ω ∂P = 0 := integral_relInterferenceFluctuation_eq_zero hL hVl
  have hδ_meas : Measurable (fun v : ℝ ↦ (v - L) / L) := by fun_prop
  have hUk_δk : IndepFun U_k δ_k P := hUV.comp measurable_fst (hδ_meas.comp measurable_fst)
  have hUl_δl : IndepFun U_l δ_l P := hUV.comp measurable_snd (hδ_meas.comp measurable_snd)
  have hδk_δl : IndepFun δ_k δ_l P := hVV.comp hδ_meas hδ_meas
  have hUU_δδ : IndepFun (fun ω ↦ U_k ω * U_l ω) (fun ω ↦ δ_k ω * δ_l ω) P :=
    hUV.comp (measurable_fst.mul measurable_snd)
      ((hδ_meas.comp measurable_fst).mul (hδ_meas.comp measurable_snd))
  have h1_lp : MemLp (fun ω ↦ U_k ω * δ_k ω) 2 P := indepFun_memLp_two_mul hUk_δk hUk hδk_lp
  have h2_lp : MemLp (fun ω ↦ U_l ω * δ_l ω) 2 P := indepFun_memLp_two_mul hUl_δl hUl hδl_lp
  change ProbabilityTheory.covariance (fun ω ↦ U_k ω * δ_k ω) (fun ω ↦ U_l ω * δ_l ω) P = 0
  rw [covariance_eq_sub h1_lp h2_lp]
  change (∫ ω, (U_k ω * δ_k ω) * (U_l ω * δ_l ω) ∂P) -
    (∫ ω, U_k ω * δ_k ω ∂P) * (∫ ω, U_l ω * δ_l ω ∂P) = 0
  have hint_k : ∫ ω, U_k ω * δ_k ω ∂P = 0 := by
    rw [hUk_δk.integral_fun_mul_eq_mul_integral hUk.aestronglyMeasurable
      hδk_lp.aestronglyMeasurable, hδk_zero, mul_zero]
  have hint_l : ∫ ω, U_l ω * δ_l ω ∂P = 0 := by
    rw [hUl_δl.integral_fun_mul_eq_mul_integral hUl.aestronglyMeasurable
      hδl_lp.aestronglyMeasurable, hδl_zero, mul_zero]
  have hint_prod : ∫ ω, (U_k ω * δ_k ω) * (U_l ω * δ_l ω) ∂P = 0 := by
    have hrew : (fun ω ↦ (U_k ω * δ_k ω) * (U_l ω * δ_l ω)) =
        fun ω ↦ (U_k ω * U_l ω) * (δ_k ω * δ_l ω) := by ext ω; ring
    rw [hrew, hUU_δδ.integral_fun_mul_eq_mul_integral
      (hUk.aestronglyMeasurable.mul hUl.aestronglyMeasurable)
      (hδk_lp.aestronglyMeasurable.mul hδl_lp.aestronglyMeasurable),
      hδk_δl.integral_fun_mul_eq_mul_integral hδk_lp.aestronglyMeasurable
      hδl_lp.aestronglyMeasurable, hδk_zero, zero_mul, mul_zero]
  rw [hint_prod, hint_k, hint_l, mul_zero, sub_zero]

/-- Exact covariance of the first-order Taylor linearized SIR random variables across ports $k$
and $\ell$:
$\mathrm{Cov}(X_{u,k}^{\mathrm{lin}}, X_{u,\ell}^{\mathrm{lin}}) =
\mathrm{Cov}(U_k, U_\ell) / L^2$. -/
theorem covariance_linearizedSirRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U_k U_l V_k V_l : Ω → ℝ} {L : ℝ} (hL : 0 < L)
    (hUk : MemLp U_k 2 P) (hUl : MemLp U_l 2 P)
    (hVk : HasLaw V_k (gammaMeasure L 1) P) (hVl : HasLaw V_l (gammaMeasure L 1) P)
    (hUV : IndepFun (fun ω ↦ (U_k ω, U_l ω)) (fun ω ↦ (V_k ω, V_l ω)) P)
    (hVV : IndepFun V_k V_l P) :
    ProbabilityTheory.covariance
      (linearizedSirRV U_k V_k L) (linearizedSirRV U_l V_l L) P =
        ProbabilityTheory.covariance U_k U_l P / L ^ 2 := by
  let _ : IsProbabilityMeasure (gammaMeasure L 1) := isProbabilityMeasure_gammaMeasure hL one_pos
  let _ : IsProbabilityMeasure P := hVk.isProbabilityMeasure
  have hδ_meas : Measurable (fun v : ℝ ↦ (v - L) / L) := by fun_prop
  have hUk_δk : IndepFun U_k (relInterferenceFluctuation V_k L) P :=
    hUV.comp measurable_fst (hδ_meas.comp measurable_fst)
  have hUl_δl : IndepFun U_l (relInterferenceFluctuation V_l L) P :=
    hUV.comp measurable_snd (hδ_meas.comp measurable_snd)
  have h1_lp : MemLp (fun ω ↦ U_k ω * relInterferenceFluctuation V_k L ω) 2 P :=
    indepFun_memLp_two_mul hUk_δk hUk (memLp_relInterferenceFluctuation hL hVk)
  have h2_lp : MemLp (fun ω ↦ U_l ω * relInterferenceFluctuation V_l L ω) 2 P :=
    indepFun_memLp_two_mul hUl_δl hUl (memLp_relInterferenceFluctuation hL hVl)
  have hlin_k : linearizedSirRV U_k V_k L =
      fun ω ↦ L⁻¹ * (U_k ω - U_k ω * relInterferenceFluctuation V_k L ω) := by
    ext ω; simp [linearizedSirRV_apply, div_eq_inv_mul]; ring
  have hlin_l : linearizedSirRV U_l V_l L =
      fun ω ↦ L⁻¹ * (U_l ω - U_l ω * relInterferenceFluctuation V_l L ω) := by
    ext ω; simp [linearizedSirRV_apply, div_eq_inv_mul]; ring
  rw [hlin_k, hlin_l, covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sub_fun_sub hUk h1_lp hUl h2_lp,
    covariance_gain_mul_relInterferenceFluctuation_right hL hUk hUl hVl
      (hUV.comp measurable_id measurable_snd),
    covariance_gain_mul_relInterferenceFluctuation_left hL hUk hUl hVk
      (hUV.comp measurable_id measurable_fst),
    covariance_mul_relInterferenceFluctuation_mul hL hUk hUl hVk hVl hUV hVV]
  ring

/-- Identification of the random-variable linearized SIR covariance with the moment functional
`linearizedSirCov`. -/
theorem covariance_linearizedSirRV_eq_linearizedSirCov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U_k U_l V_k V_l : Ω → ℝ} {L : ℝ} (hL : 0 < L)
    (hUk : MemLp U_k 2 P) (hUl : MemLp U_l 2 P)
    (hVk : HasLaw V_k (gammaMeasure L 1) P) (hVl : HasLaw V_l (gammaMeasure L 1) P)
    (hUV : IndepFun (fun ω ↦ (U_k ω, U_l ω)) (fun ω ↦ (V_k ω, V_l ω)) P)
    (hVV : IndepFun V_k V_l P) :
    ProbabilityTheory.covariance
      (linearizedSirRV U_k V_k L) (linearizedSirRV U_l V_l L) P =
        linearizedSirCov (ProbabilityTheory.covariance U_k U_l P) L := by
  rw [covariance_linearizedSirRV hL hUk hUl hVk hVl hUV hVV, linearizedSirCov_def]

/-- Exact variance of the first-order Taylor linearized SIR random variable when $U_k \sim
\Gamma(M_{\mathrm{eff}}, 1)$ and $V_k \sim \Gamma(L, 1)$ ($M_{\mathrm{eff}}, L > 0$) are
independent:
$\mathrm{Var}(X_{u,k}^{\mathrm{lin}}) = \frac{\mathrm{Var}(U_k)}{L^2}
\left(1 + \frac{\mathbb{E}[U_k^2]}{\mathrm{Var}(U_k)\,L}\right)$. -/
theorem variance_linearizedSirRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U_k V_k : Ω → ℝ} {M_eff L : ℝ} (hM : 0 < M_eff) (hL : 0 < L)
    (hIndep : IndepFun U_k V_k P)
    (hU : HasLaw U_k (gammaMeasure M_eff 1) P)
    (hV : HasLaw V_k (gammaMeasure L 1) P) :
    ProbabilityTheory.variance (linearizedSirRV U_k V_k L) P =
      (ProbabilityTheory.variance U_k P / L ^ 2) *
        (1 + (∫ ω, (U_k ω) ^ 2 ∂P) / (ProbabilityTheory.variance U_k P * L)) := by
  let _ : IsProbabilityMeasure (gammaMeasure L 1) := isProbabilityMeasure_gammaMeasure hL one_pos
  let _ : IsProbabilityMeasure P := hV.isProbabilityMeasure
  let δ_k := relInterferenceFluctuation V_k L
  have hU_lp : MemLp U_k 2 P := hU.memLp (memLp_id_gammaMeasure hM one_pos)
  have hδ_lp : MemLp δ_k 2 P := memLp_relInterferenceFluctuation hL hV
  have hδ_zero : ∫ ω, δ_k ω ∂P = 0 := integral_relInterferenceFluctuation_eq_zero hL hV
  have hδ_meas : Measurable (fun v : ℝ ↦ (v - L) / L) := by fun_prop
  have hU_δ : IndepFun U_k δ_k P := hIndep.comp measurable_id hδ_meas
  have hUδ_lp : MemLp (fun ω ↦ U_k ω * δ_k ω) 2 P := indepFun_memLp_two_mul hU_δ hU_lp hδ_lp
  have hlin : linearizedSirRV U_k V_k L = fun ω ↦ L⁻¹ * (U_k ω - U_k ω * δ_k ω) := by
    ext ω; simp [linearizedSirRV_apply, δ_k, div_eq_inv_mul]; ring
  have hcov : ProbabilityTheory.covariance U_k (fun ω ↦ U_k ω * δ_k ω) P = 0 :=
    covariance_gain_mul_relInterferenceFluctuation_right hL hU_lp hU_lp hV
      (hIndep.comp (measurable_id.prodMk measurable_id) measurable_id)
  have hUδ_zero : ∫ ω, U_k ω * δ_k ω ∂P = 0 := by
    rw [hU_δ.integral_fun_mul_eq_mul_integral hU_lp.aestronglyMeasurable
      hδ_lp.aestronglyMeasurable, hδ_zero, mul_zero]
  have hvar_prod : ProbabilityTheory.variance (fun ω ↦ U_k ω * δ_k ω) P =
      (∫ ω, (U_k ω) ^ 2 ∂P) * (1 / L) := by
    rw [variance_of_integral_eq_zero hUδ_lp.aemeasurable hUδ_zero]
    have hsq : (fun ω ↦ (U_k ω * δ_k ω) ^ 2) = fun ω ↦ (U_k ω) ^ 2 * (δ_k ω) ^ 2 := by
      ext ω; ring
    have hU2_δ2 : IndepFun (fun ω ↦ (U_k ω) ^ 2) (fun ω ↦ (δ_k ω) ^ 2) P :=
      hU_δ.comp (continuous_pow 2).measurable (continuous_pow 2).measurable
    rw [hsq, hU2_δ2.integral_fun_mul_eq_mul_integral (hU_lp.aestronglyMeasurable.pow 2)
      (hδ_lp.aestronglyMeasurable.pow 2),
      ← variance_of_integral_eq_zero hδ_lp.aemeasurable hδ_zero,
      variance_relInterferenceFluctuation hL hV]
  have hvarU_ne : ProbabilityTheory.variance U_k P ≠ 0 := by
    rw [variance_of_hasLaw_gammaMeasure_unit hM hU]
    exact hM.ne'
  rw [hlin, variance_const_mul, variance_fun_sub hU_lp hUδ_lp, hcov, hvar_prod]
  field_simp [hvarU_ne, hL.ne']
  ring

/-- Identification of the random-variable linearized SIR variance with the moment functional
`linearizedSirVar`. -/
theorem variance_linearizedSirRV_eq_linearizedSirVar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U_k V_k : Ω → ℝ} {M_eff L : ℝ} (hM : 0 < M_eff) (hL : 0 < L)
    (hIndep : IndepFun U_k V_k P)
    (hU : HasLaw U_k (gammaMeasure M_eff 1) P)
    (hV : HasLaw V_k (gammaMeasure L 1) P) :
    ProbabilityTheory.variance (linearizedSirRV U_k V_k L) P =
      linearizedSirVar (ProbabilityTheory.variance U_k P)
        (∫ ω, (U_k ω) ^ 2 ∂P) L (ProbabilityTheory.variance V_k P) := by
  rw [variance_linearizedSirRV hM hL hIndep hU hV, linearizedSirVar_def,
    variance_of_hasLaw_gammaMeasure_unit hL hV]
  have hvarU_ne : ProbabilityTheory.variance U_k P ≠ 0 := by
    rw [variance_of_hasLaw_gammaMeasure_unit hM hU]
    exact hM.ne'
  field_simp [hvarU_ne, hL.ne']

/-- Closed-form Gamma moment evaluation of the linearized SIR random-variable variance when
$U_k \sim \Gamma(M_{\mathrm{eff}}, 1)$ and $V_k \sim \Gamma(L, 1)$ ($M_{\mathrm{eff}}, L > 0$)
are independent:
$\mathrm{Var}(X_{u,k}^{\mathrm{lin}}) = \frac{M_{\mathrm{eff}}}{L^2}
\frac{L + M_{\mathrm{eff}} + 1}{L}$. -/
theorem variance_linearizedSirRV_gamma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U_k V_k : Ω → ℝ} {M_eff L : ℝ} (hM : 0 < M_eff) (hL : 0 < L)
    (hIndep : IndepFun U_k V_k P)
    (hU : HasLaw U_k (gammaMeasure M_eff 1) P)
    (hV : HasLaw V_k (gammaMeasure L 1) P) :
    ProbabilityTheory.variance (linearizedSirRV U_k V_k L) P =
      (M_eff / L ^ 2) * ((L + M_eff + 1) / L) := by
  rw [variance_linearizedSirRV hM hL hIndep hU hV,
    variance_of_hasLaw_gammaMeasure_unit hM hU,
    integral_sq_of_hasLaw_gammaMeasure_unit hM hU]
  field_simp [hM.ne', hL.ne']
  ring

/-- Exact Pearson correlation identity for the first-order Taylor linearized SIR random
variables across ports $k$ and $\ell$: under $U_k, U_\ell \sim \Gamma(M_{\mathrm{eff}}, 1)$ and
independent $V_k, V_\ell \sim \Gamma(L, 1)$ ($M_{\mathrm{eff}}, L > 0$) with $(U_k, U_\ell)$
independent of $(V_k, V_\ell)$,
$\frac{\mathrm{Cov}(X_{u,k}^{\mathrm{lin}}, X_{u,\ell}^{\mathrm{lin}})}
{\sqrt{\mathrm{Var}(X_{u,k}^{\mathrm{lin}})\,\mathrm{Var}(X_{u,\ell}^{\mathrm{lin}})}} =
\frac{\mathrm{Cov}(U_k, U_\ell)}{M_{\mathrm{eff}}} \frac{L}{L + M_{\mathrm{eff}} + 1}$. -/
theorem pearsonCorr_linearizedSirRV_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U_k U_l V_k V_l : Ω → ℝ} {M_eff L : ℝ} (hM : 0 < M_eff) (hL : 0 < L)
    (hUk : HasLaw U_k (gammaMeasure M_eff 1) P)
    (hUl : HasLaw U_l (gammaMeasure M_eff 1) P)
    (hVk : HasLaw V_k (gammaMeasure L 1) P)
    (hVl : HasLaw V_l (gammaMeasure L 1) P)
    (hUV : IndepFun (fun ω ↦ (U_k ω, U_l ω)) (fun ω ↦ (V_k ω, V_l ω)) P)
    (hVV : IndepFun V_k V_l P) :
    ProbabilityTheory.covariance
        (linearizedSirRV U_k V_k L) (linearizedSirRV U_l V_l L) P /
      Real.sqrt (ProbabilityTheory.variance (linearizedSirRV U_k V_k L) P *
        ProbabilityTheory.variance (linearizedSirRV U_l V_l L) P) =
      (ProbabilityTheory.covariance U_k U_l P / M_eff) * (L / (L + M_eff + 1)) := by
  have hUk_lp : MemLp U_k 2 P := hUk.memLp (memLp_id_gammaMeasure hM one_pos)
  have hUl_lp : MemLp U_l 2 P := hUl.memLp (memLp_id_gammaMeasure hM one_pos)
  have hUkVk : IndepFun U_k V_k P := hUV.comp measurable_fst measurable_fst
  have hUlVl : IndepFun U_l V_l P := hUV.comp measurable_snd measurable_snd
  rw [covariance_linearizedSirRV hL hUk_lp hUl_lp hVk hVl hUV hVV,
    variance_linearizedSirRV_gamma hM hL hUkVk hUk hVk,
    variance_linearizedSirRV_gamma hM hL hUlVl hUl hVl]
  have hvar_pos : 0 < (M_eff / L ^ 2) * ((L + M_eff + 1) / L) := by positivity
  rw [Real.sqrt_mul_self hvar_pos.le]
  have hsum_ne : L + M_eff + 1 ≠ 0 := by linarith
  field_simp [hM.ne', hL.ne', hsum_ne]

end Papers.arxiv_2605_23260
