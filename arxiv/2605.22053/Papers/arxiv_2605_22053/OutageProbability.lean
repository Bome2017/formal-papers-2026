module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "Stacked
   Intelligent Metasurface-Assisted Fluid Antenna Systems: Outage Probability", arXiv:2605.22053
   (v1), https://arxiv.org/abs/2605.22053. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22053.ChannelStatistics
import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder

/-!
# Closed-Form Outage Probability and Analytical Monotonicity for SIM–FAS

Formalizes the first-order Marcum $Q$-function representation of the conditional port CDF on
canonical `ProbabilityTheory.marcumQ1`, the exact measure-theoretic derivation of the BDMA joint
CDF (Eq. (15), `\label{eq:cdf_An}`) and closed-form outage probability (Eqs. (9) and (16),
`\label{eq:Pout_final}`) directly from the joint complex Gaussian channel law `bdmaChannelMeasure`,
and the analytical performance and monotonicity laws for stacked intelligent metasurface
(SIM)-assisted fluid antenna systems (FAS):

1. **First-order Marcum $Q$-function, BDMA joint CDF, and closed-form outage probability**:
   identifies the Marcum $Q_1(a, b)$ integrand with `noncentralChiPDFReal 2 a.toNNReal 1`,
   proves that $1 - Q_1(a, b)$ equals
   $\mathrm{cdf}(\mathrm{noncentralChiMeasure}\;2\;a.\mathrm{toNNReal}\;1)\;b$, derives the
   conditional CDF integral identity
   $\int_0^{r_k} f_{C_k \mid \Delta_b}(t \mid r_b)\,\mathrm{d}t =
   1 - Q_1(\kappa_b r_b, \kappa_b r_k)$, proves directly on `bdmaChannelMeasure` that the joint
   port-envelope CDF equals `bdmaJointCDF` (Eq. (15)) and the rate-outage probability
   $\Pr[\log_2(1 + \gamma) < R]$ equals `outageProbability` (Eqs. (9) and (16)), and proves
   $P_{\mathrm{out}} \in [0, 1]$ together with a counterexample refuting the Appendix A Eq. (20)
   typographical placement of $r_b$ inside $\sqrt{\cdot}$.
2. **Analytical monotonicity and benchmark properties**:
   proves that outage probability is nondecreasing in the SNR threshold $\gamma_{\mathrm{th}}$ and
   target rate $R$, nonincreasing in the transmit power $P$, and nonincreasing in each BDMA block
   size $L_b$ (spatial diversity gain), and characterizes the single-port ("Without FAS")
   benchmark $B = 1, L_1 = 1$.

## Main declarations

* `Papers.«arxiv-2605.22053».marcumIntegrand_eq_noncentralChiPDFReal`,
  `Papers.«arxiv-2605.22053».one_sub_marcumQ1_eq_cdf`,
  `Papers.«arxiv-2605.22053».one_sub_marcumQ1_eq_integral_Ioc`,
  `Papers.«arxiv-2605.22053».integral_condPortEnvelopePDF_Ioc_eq_one_sub_marcumQ1`,
  `Papers.«arxiv-2605.22053».bdmaJointCDF_const_eq_outageProbability`,
  `Papers.«arxiv-2605.22053».bdmaChannelMeasure_portEnvelopes_le_eq_bdmaJointCDF`,
  `Papers.«arxiv-2605.22053».bdmaChannelMeasure_portEnvelopes_lt_eq_bdmaJointCDF`,
  `Papers.«arxiv-2605.22053».bdmaChannelMeasure_rateOutage_eq_outageProbability`,
  `Papers.«arxiv-2605.22053».eq20_sqrt_rb_inside_radical_counterexample`.
* `Papers.«arxiv-2605.22053».integrableOn_blockOutageIntegrand`,
  `Papers.«arxiv-2605.22053».blockOutageIntegral_nonneg`,
  `Papers.«arxiv-2605.22053».blockOutageIntegral_le_one`,
  `Papers.«arxiv-2605.22053».outageProbability_nonneg`,
  `Papers.«arxiv-2605.22053».outageProbability_le_one`,
  `Papers.«arxiv-2605.22053».blockOutageIntegral_zero_threshold`,
  `Papers.«arxiv-2605.22053».outageProbability_zero_threshold`.
* `Papers.«arxiv-2605.22053».blockOutageIntegral_mono_γth`,
  `Papers.«arxiv-2605.22053».outageProbability_mono_γth`,
  `Papers.«arxiv-2605.22053».outageProbability_anti_power`,
  `Papers.«arxiv-2605.22053».outageProbability_mono_rate`,
  `Papers.«arxiv-2605.22053».blockOutageIntegral_anti_Lb`,
  `Papers.«arxiv-2605.22053».outageProbability_anti_L`,
  `Papers.«arxiv-2605.22053».blockOutageIntegral_zero_ports`,
  `Papers.«arxiv-2605.22053».outageProbability_singleBlock_singlePort`.

## Source correspondence

* `FAS_SIM_SPL.tex` (`arXiv:2605.22053v1`, Section III, Section V,
  and Appendix A):
  - Eq. (15) (`\label{eq:cdf_An}`): `one_sub_marcumQ1_eq_cdf`, `one_sub_marcumQ1_eq_integral_Ioc`,
    `integral_condPortEnvelopePDF_Ioc_eq_one_sub_marcumQ1`,
    `bdmaJointCDF_eq_prod_integral_condPortEnvelopePDF`,
    `bdmaChannelMeasure_portEnvelopes_le_eq_bdmaJointCDF`,
    `bdmaChannelMeasure_portEnvelopes_lt_eq_bdmaJointCDF`.
  - Eqs. (9) and (16) (`\label{eq:Pout_final}`): `bdmaJointCDF_const_eq_outageProbability`,
    `bdmaChannelMeasure_rateOutage_eq_outageProbability`,
    `blockOutageIntegral_nonneg`, `blockOutageIntegral_pos`, `blockOutageIntegral_ne_zero`,
    `blockOutageIntegral_le_one`, `outageProbability_nonneg`, `outageProbability_pos`,
    `outageProbability_ne_zero`, `outageProbability_le_one`,
    `outageProbability_zero_threshold`.
  - Eq. (20) (`\label{eq:Jb_sigma}`): `eq20_sqrt_rb_inside_radical_counterexample`.
  - `\label{Fig01}`, `\label{Fig02}`, `\label{Fig03}`: `blockOutageIntegral_mono_γth`,
    `outageProbability_mono_γth`, `outageProbability_anti_power`,
    `outageProbability_mono_rate`, `blockOutageIntegral_anti_Lb`,
    `outageProbability_anti_L`, `blockOutageIntegral_zero_ports`,
    `outageProbability_singleBlock_singlePort`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_22053

open MeasureTheory ProbabilityTheory Filter Set Complex Matrix TauCeti.Probability
open scoped BigOperators Matrix ComplexOrder Real Topology ENNReal NNReal

/-! ### 1. First-order Marcum $Q$-function, joint CDF, and outage probability -/

section MarcumAndOutage

private theorem one_sub_sq_pos_of_abs_lt_one {μb : ℝ} (hμ : |μb| < 1) :
    0 < 1 - μb ^ 2 := by
  rw [sub_pos, ← sq_abs]
  nlinarith [abs_nonneg μb]

private theorem integral_noncentralChiPDFReal_Ioc_eq_cdf (k : ℝ) (hk : 0 < k) (δ : ℝ≥0)
    {s : ℝ} (hs : 0 < s) (b : ℝ) :
    ∫ x in Ioc (0 : ℝ) b, noncentralChiPDFReal k δ s x =
      cdf (noncentralChiMeasure k δ s) b := by
  have := isProbabilityMeasure_noncentralChiMeasure (δ := δ) hk.le hs
  rw [setIntegral_noncentralChiPDFReal_eq_measureReal k hk δ hs (Ioc 0 b) measurableSet_Ioc,
    cdf_eq_real]
  apply measureReal_congr
  filter_upwards [ae_pos_noncentralChiMeasure hk δ s] with x hx
  simp [hx]

/-- For $a \ge 0$ and $x > 0$, the integrand $x \exp(-(x^2 + a^2)/2) I_0(a x)$ of the first-order
Marcum $Q$-function coincides with the unit-scale Rice density
`noncentralChiPDFReal 2 a.toNNReal 1 x`. -/
theorem marcumIntegrand_eq_noncentralChiPDFReal {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x) =
      noncentralChiPDFReal 2 a.toNNReal 1 x := by
  rw [noncentralChiPDFReal_two_eq_besselI a.toNNReal zero_lt_one hx,
    Real.coe_toNNReal a ha, div_one, one_pow, div_one, div_one]

/-- For $a \ge 0$ and $b \ge 0$, $1 - Q_1(a, b)$ equals the cumulative distribution function of
`noncentralChiMeasure 2 a.toNNReal 1` evaluated at $b$. -/
theorem one_sub_marcumQ1_eq_cdf {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - marcumQ1 a b = cdf (noncentralChiMeasure 2 a.toNNReal 1) b := by
  rw [marcumQ1_of_nonneg hb, sub_sub_cancel, cdf_noncentralChiMeasure_eq zero_lt_one,
    ite_eq_right (not_lt.mpr hb), div_one]
  have hnn : (a ^ 2).toNNReal = a.toNNReal ^ 2 := by
    ext
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg a), Real.coe_toNNReal _ ha]
  rw [hnn]

/-- Complementary integral representation of the first-order Marcum $Q$-function on $(0, b]$:
$1 - Q_1(a, b) = \int_0^b x \exp(-(x^2 + a^2)/2) I_0(a x)\,\mathrm{d}x$ for $a \ge 0$ and
$b \ge 0$. -/
theorem one_sub_marcumQ1_eq_integral_Ioc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - marcumQ1 a b =
      ∫ x in Ioc (0 : ℝ) b, x * Real.exp (-(x ^ 2 + a ^ 2) / 2) * Real.besselI 0 (a * x) := by
  rw [one_sub_marcumQ1_eq_cdf ha hb,
    ← integral_noncentralChiPDFReal_Ioc_eq_cdf 2 two_pos a.toNNReal zero_lt_one b]
  exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
    (marcumIntegrand_eq_noncentralChiPDFReal ha hx.1).symm

/-- Nonnegativity of $1 - Q_1(a, b)$ for $a \ge 0$ and $b \ge 0$. -/
theorem one_sub_marcumQ1_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ 1 - marcumQ1 a b := by
  rw [one_sub_marcumQ1_eq_cdf ha hb]
  exact cdf_nonneg _ b

/-- Upper bound $1 - Q_1(a, b) \le 1$ for $a \ge 0$ and $b \ge 0$. -/
theorem one_sub_marcumQ1_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - marcumQ1 a b ≤ 1 := by
  rw [one_sub_marcumQ1_eq_cdf ha hb]
  exact cdf_le_one _ b

/-- Strict positivity $0 < 1 - Q_1(a, b)$ for $a \ge 0$ and $b > 0$. -/
theorem one_sub_marcumQ1_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 < 1 - marcumQ1 a b := by
  rw [one_sub_marcumQ1_eq_cdf ha hb.le, cdf_noncentralChiMeasure_eq zero_lt_one,
    ite_eq_right (not_lt.mpr hb.le), div_one]
  exact cdf_noncentralChiSquaredMeasure_pos _ (sq_pos_of_pos hb)

/-- Strict upper bound $1 - Q_1(a, b) < 1$ for $a \ge 0$ and $b \ge 0$. -/
theorem one_sub_marcumQ1_lt_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 - marcumQ1 a b < 1 := by
  rw [one_sub_marcumQ1_eq_cdf ha hb, cdf_noncentralChiMeasure_eq zero_lt_one,
    ite_eq_right (not_lt.mpr hb), div_one]
  exact cdf_noncentralChiSquaredMeasure_lt_one two_pos.le (Or.inl two_ne_zero) (b ^ 2)

/-- Strict positivity $0 < Q_1(a, b)$ for $a \ge 0$ and $b \ge 0$. -/
theorem marcumQ1_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < marcumQ1 a b := by
  linarith [one_sub_marcumQ1_lt_one ha hb]

/-- Strict upper bound $Q_1(a, b) < 1$ for $a \ge 0$ and $b > 0$. -/
theorem marcumQ1_lt_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    marcumQ1 a b < 1 := by
  linarith [one_sub_marcumQ1_pos ha hb]

/-- The cumulative probability $1 - Q_1(a, b)$ is nondecreasing in the upper threshold $b \ge 0$. -/
theorem one_sub_marcumQ1_mono_right {a b₁ b₂ : ℝ} (ha : 0 ≤ a) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    1 - marcumQ1 a b₁ ≤ 1 - marcumQ1 a b₂ := by
  rw [one_sub_marcumQ1_eq_cdf ha hb₁, one_sub_marcumQ1_eq_cdf ha (hb₁.trans hb)]
  exact (cdf (noncentralChiMeasure 2 a.toNNReal 1)).mono hb

/-- The first-order Marcum $Q$-function $Q_1(a, b)$ is nonincreasing in $b \ge 0$. -/
theorem marcumQ1_anti_right {a b₁ b₂ : ℝ} (ha : 0 ≤ a) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    marcumQ1 a b₂ ≤ marcumQ1 a b₁ := by
  linarith [one_sub_marcumQ1_mono_right ha hb₁ hb]

/-- The cumulative probability $1 - Q_1(a, b)$ is nonincreasing in the noncentrality $a \ge 0$. -/
theorem one_sub_marcumQ1_anti_left {a₁ a₂ b : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb : 0 ≤ b) :
    1 - marcumQ1 a₂ b ≤ 1 - marcumQ1 a₁ b := by
  rw [one_sub_marcumQ1_eq_cdf (ha₁.trans ha) hb, one_sub_marcumQ1_eq_cdf ha₁ hb,
    cdf_noncentralChiMeasure_eq zero_lt_one, cdf_noncentralChiMeasure_eq zero_lt_one,
    ite_eq_right (not_lt.mpr hb), ite_eq_right (not_lt.mpr hb)]
  refine cdf_noncentralChiSquaredMeasure_le two_pos.le le_rfl ?_ ((b / 1) ^ 2)
  exact pow_le_pow_left' (Real.toNNReal_mono ha) 2

/-- The Marcum scale $\kappa_b = \sqrt{\frac{2}{\tilde{\sigma}^2(1 - \mu_b^2)}}$ is strictly
positive for $\tilde{\sigma}^2 > 0$ and $|\mu_b| < 1$. -/
theorem marcumScale_pos {σTildeSq μb : ℝ} (hσ : 0 < σTildeSq) (hμ : |μb| < 1) :
    0 < marcumScale σTildeSq μb := by
  rw [marcumScale_def]
  exact Real.sqrt_pos.mpr (div_pos two_pos (mul_pos hσ (one_sub_sq_pos_of_abs_lt_one hμ)))

/-- Conditional port envelope CDF identity: integrating $f_{C_k \mid \Delta_b}(t \mid r_b)$ over
$(0, r_k]$ yields $1 - Q_1(\kappa_b r_b, \kappa_b r_k)$ with
$\kappa_b = \sqrt{\frac{2}{\tilde{\sigma}^2(1 - \mu_b^2)}}$. -/
theorem integral_condPortEnvelopePDF_Ioc_eq_one_sub_marcumQ1 {σTildeSq μb rb rk : ℝ}
    (hσ : 0 < σTildeSq) (hμ : |μb| < 1) (hrb : 0 ≤ rb) (hrk : 0 ≤ rk) :
    ∫ t in Ioc (0 : ℝ) rk, condPortEnvelopePDF σTildeSq μb rb t =
      1 - marcumQ1 (marcumScale σTildeSq μb * rb) (marcumScale σTildeSq μb * rk) := by
  have hvar : 0 < σTildeSq * (1 - μb ^ 2) := mul_pos hσ (one_sub_sq_pos_of_abs_lt_one hμ)
  set s := Real.sqrt (σTildeSq * (1 - μb ^ 2) / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (half_pos hvar)
  have hκ : marcumScale σTildeSq μb = s⁻¹ := by
    rw [marcumScale_def, ← Real.sqrt_inv, inv_div]
  have hκrb : 0 ≤ marcumScale σTildeSq μb * rb :=
    mul_nonneg (marcumScale_pos hσ hμ).le hrb
  have hκrk : 0 ≤ marcumScale σTildeSq μb * rk :=
    mul_nonneg (marcumScale_pos hσ hμ).le hrk
  rw [setIntegral_congr_fun measurableSet_Ioc
    (fun t ht ↦ condPortEnvelopePDF_eq_noncentralChiPDFReal hσ hμ hrb ht.1),
    integral_noncentralChiPDFReal_Ioc_eq_cdf 2 two_pos _ hs rk,
    one_sub_marcumQ1_eq_cdf hκrb hκrk,
    cdf_noncentralChiMeasure_eq hs, cdf_noncentralChiMeasure_eq zero_lt_one,
    ite_eq_right (not_lt.mpr hrk), ite_eq_right (not_lt.mpr hκrk)]
  have h1 : (marcumScale σTildeSq μb * rb).toNNReal = rb.toNNReal / s.toNNReal := by
    rw [hκ, inv_mul_eq_div, Real.toNNReal_div hrb]
  have h2 : marcumScale σTildeSq μb * rk / 1 = rk / s := by
    rw [hκ, div_one, inv_mul_eq_div]
  rw [h1, h2]

/-- Under the BDMA independence approximation, the joint CDF $F_{C_1,\ldots,C_N}$ equals the
product over blocks $b$ of the marginal average of the product of conditional port CDF integrals
$\int_0^{r_{b,k}} f_{C_k \mid \Delta_b}(t \mid r_b)\,\mathrm{d}t$. -/
theorem bdmaJointCDF_eq_prod_integral_condPortEnvelopePDF {B : ℕ} (L : Fin B → ℕ)
    {σTildeSq : ℝ} (hσ : 0 < σTildeSq) (absDelta : ℝ) {μ : Fin B → ℝ} (hμ : ∀ b, |μ b| < 1)
    {r : (b : Fin B) → Fin (L b) → ℝ} (hr : ∀ b k, 0 ≤ r b k) :
    bdmaJointCDF L σTildeSq absDelta μ r =
      ∏ b : Fin B, ∫ rb in Ioi (0 : ℝ),
        blockCommonEnvelopePDF σTildeSq (μ b) absDelta rb *
          ∏ k : Fin (L b), ∫ t in Ioc (0 : ℝ) (r b k),
            condPortEnvelopePDF σTildeSq (μ b) rb t := by
  rw [bdmaJointCDF_def]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun rb hrb ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact (integral_condPortEnvelopePDF_Ioc_eq_one_sub_marcumQ1 hσ (hμ b)
    (mem_Ioi.mp hrb).le (hr b k)).symm

/-- Evaluating the BDMA joint CDF at the uniform threshold $r_{b,k} = \sqrt{\gamma_{\mathrm{th}}}$
for all blocks $b$ and ports $k$ yields the closed-form outage probability $P_{\mathrm{out}}$. -/
theorem bdmaJointCDF_const_eq_outageProbability {B : ℕ} (L : Fin B → ℕ)
    (σTildeSq absDelta : ℝ) {γth : ℝ} (hγ : 0 ≤ γth) (μ : Fin B → ℝ) :
    bdmaJointCDF L σTildeSq absDelta μ (fun _ _ ↦ Real.sqrt γth) =
      outageProbability L σTildeSq absDelta γth μ := by
  rw [bdmaJointCDF_def, outageProbability_def]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [blockOutageIntegral_def]
  congr 1
  ext rb
  congr 1
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2
  rw [marcumScale_def, ← Real.sqrt_mul' _ hγ, div_mul_eq_mul_div]

private theorem aestronglyMeasurable_one_sub_marcumQ1_pow (Lb : ℕ) (κ b₀ : ℝ) :
    AEStronglyMeasurable (fun rb : ℝ ↦ (1 - marcumQ1 (κ * rb) b₀) ^ Lb)
      (volume.restrict (Ioi 0)) :=
  (by fun_prop : Measurable fun rb : ℝ ↦ (1 - marcumQ1 (κ * rb) b₀) ^ Lb).aestronglyMeasurable

/-- Integrability of the single-block outage integrand on $(0, \infty)$. -/
theorem integrableOn_blockOutageIntegrand (Lb : ℕ) {σTildeSq μb absDelta γth : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hδ : 0 ≤ absDelta) :
    IntegrableOn
      (fun rb : ℝ ↦
        blockCommonEnvelopePDF σTildeSq μb absDelta rb *
          (1 - marcumQ1 (marcumScale σTildeSq μb * rb)
            (Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))))) ^ Lb)
      (Ioi 0) := by
  have hpdf := integrableOn_blockCommonEnvelopePDF_Ioi hσ hμ₀ hδ
  have hκ : 0 ≤ marcumScale σTildeSq μb := (marcumScale_pos hσ hμ).le
  have hb₀ : 0 ≤ Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))) := Real.sqrt_nonneg _
  refine hpdf.mono'
    (hpdf.aestronglyMeasurable.mul
      (aestronglyMeasurable_one_sub_marcumQ1_pow Lb (marcumScale σTildeSq μb)
        (Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2)))))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with rb hrb
  have hrb0 : 0 ≤ rb := (mem_Ioi.mp hrb).le
  have hpdf_nn := blockCommonEnvelopePDF_nonneg hσ hμ₀ absDelta hrb0
  have hQ_nn := one_sub_marcumQ1_nonneg (mul_nonneg hκ hrb0) hb₀
  have hQ_le := one_sub_marcumQ1_le_one (mul_nonneg hκ hrb0) hb₀
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nn,
    abs_of_nonneg (pow_nonneg hQ_nn Lb)]
  exact mul_le_of_le_one_right hpdf_nn (pow_le_one₀ hQ_nn hQ_le)

/-- Nonnegativity of the single-block outage integral $J_b \ge 0$. -/
theorem blockOutageIntegral_nonneg (Lb : ℕ) {σTildeSq μb : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (absDelta γth : ℝ) :
    0 ≤ blockOutageIntegral Lb σTildeSq μb absDelta γth := by
  rw [blockOutageIntegral_def]
  refine setIntegral_nonneg measurableSet_Ioi fun rb hrb ↦ ?_
  have hrb0 : 0 ≤ rb := (mem_Ioi.mp hrb).le
  exact mul_nonneg (blockCommonEnvelopePDF_nonneg hσ hμ₀ absDelta hrb0)
    (pow_nonneg (one_sub_marcumQ1_nonneg
      (mul_nonneg (marcumScale_pos hσ hμ).le hrb0) (Real.sqrt_nonneg _)) Lb)

/-- For $\tilde{\sigma}^2 > 0$, $\mu_b \ne 0$, $|\mu_b| < 1$, $|\delta| \ge 0$, and
$\gamma_{\mathrm{th}} > 0$, the single-block outage integral $J_b$ is strictly positive. -/
theorem blockOutageIntegral_pos (Lb : ℕ) {σTildeSq μb absDelta γth : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hδ : 0 ≤ absDelta) (hγ : 0 < γth) :
    0 < blockOutageIntegral Lb σTildeSq μb absDelta γth := by
  have hint := integrableOn_blockOutageIntegrand Lb hσ hμ₀ hμ hδ (γth := γth)
  have hvar : 0 < σTildeSq * (1 - μb ^ 2) := mul_pos hσ (one_sub_sq_pos_of_abs_lt_one hμ)
  have hσμ : 0 < σTildeSq * μb ^ 2 := mul_pos hσ (sq_pos_of_ne_zero hμ₀)
  set κ := marcumScale σTildeSq μb
  have hκ : 0 < κ := marcumScale_pos hσ hμ
  set b₀ := Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2)))
  have hb₀ : 0 < b₀ := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hγ) hvar)
  set c₀ := 2 / (σTildeSq * μb ^ 2) * Real.exp (-(4 + absDelta ^ 2) / (σTildeSq * μb ^ 2)) *
    (1 - marcumQ1 (κ * 2) b₀) ^ Lb
  have hc₀ : 0 < c₀ :=
    mul_pos (mul_pos (div_pos two_pos hσμ) (Real.exp_pos _))
      (pow_pos (one_sub_marcumQ1_pos (mul_nonneg hκ.le zero_le_two) hb₀) Lb)
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun x hx ↦ zero_lt_one.trans_le hx.1
  have hle1 : ∫ _ in Icc (1 : ℝ) 2, c₀ ≤
      ∫ rb in Icc (1 : ℝ) 2, blockCommonEnvelopePDF σTildeSq μb absDelta rb *
        (1 - marcumQ1 (κ * rb) b₀) ^ Lb := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Icc fun rb hrb ↦ ?_
    have hrb1 : 1 ≤ rb := hrb.1
    have hrb2 : rb ≤ 2 := hrb.2
    have hpdf_ge : 2 / (σTildeSq * μb ^ 2) *
        Real.exp (-(4 + absDelta ^ 2) / (σTildeSq * μb ^ 2)) ≤
        blockCommonEnvelopePDF σTildeSq μb absDelta rb := by
      rw [blockCommonEnvelopePDF_def]
      have h1 : 2 / (σTildeSq * μb ^ 2) ≤ 2 * rb / (σTildeSq * μb ^ 2) := by
        gcongr; linarith
      have h2 : Real.exp (-(4 + absDelta ^ 2) / (σTildeSq * μb ^ 2)) ≤
          Real.exp (-(rb ^ 2 + absDelta ^ 2) / (σTildeSq * μb ^ 2)) := by
        apply Real.exp_le_exp.mpr
        rw [div_le_div_iff_of_pos_right hσμ]
        nlinarith
      have h3 : 1 ≤ Real.besselI 0 (2 * rb * absDelta / (σTildeSq * μb ^ 2)) :=
        Real.one_le_besselI_zero_left _
      calc
        2 / (σTildeSq * μb ^ 2) * Real.exp (-(4 + absDelta ^ 2) / (σTildeSq * μb ^ 2)) =
            (2 / (σTildeSq * μb ^ 2) * Real.exp (-(4 + absDelta ^ 2) / (σTildeSq * μb ^ 2))) * 1 :=
          (mul_one _).symm
        _ ≤ (2 * rb / (σTildeSq * μb ^ 2) *
              Real.exp (-(rb ^ 2 + absDelta ^ 2) / (σTildeSq * μb ^ 2))) *
            Real.besselI 0 (2 * rb * absDelta / (σTildeSq * μb ^ 2)) :=
          mul_le_mul (mul_le_mul h1 h2 (Real.exp_pos _).le (div_nonneg (by positivity) hσμ.le))
            h3 zero_le_one (mul_nonneg (div_nonneg (by linarith) hσμ.le) (Real.exp_pos _).le)
    have hQ_ge : (1 - marcumQ1 (κ * 2) b₀) ^ Lb ≤ (1 - marcumQ1 (κ * rb) b₀) ^ Lb :=
      pow_le_pow_left₀ (one_sub_marcumQ1_nonneg (mul_nonneg hκ.le zero_le_two) hb₀.le)
        (one_sub_marcumQ1_anti_left (mul_nonneg hκ.le (by linarith))
          (mul_le_mul_of_nonneg_left hrb2 hκ.le) hb₀.le) Lb
    exact mul_le_mul hpdf_ge hQ_ge
      (pow_nonneg (one_sub_marcumQ1_nonneg (mul_nonneg hκ.le zero_le_two) hb₀.le) Lb)
      (blockCommonEnvelopePDF_nonneg hσ hμ₀ absDelta (by linarith))
  have hle2 : ∫ rb in Icc (1 : ℝ) 2, blockCommonEnvelopePDF σTildeSq μb absDelta rb *
        (1 - marcumQ1 (κ * rb) b₀) ^ Lb ≤
      blockOutageIntegral Lb σTildeSq μb absDelta γth := by
    rw [blockOutageIntegral_def]
    refine setIntegral_mono_set hint ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with rb hrb
    have hrb0 : 0 ≤ rb := (mem_Ioi.mp hrb).le
    exact mul_nonneg (blockCommonEnvelopePDF_nonneg hσ hμ₀ absDelta hrb0)
      (pow_nonneg (one_sub_marcumQ1_nonneg (mul_nonneg hκ.le hrb0) hb₀.le) Lb)
  have hconst : ∫ _ in Icc (1 : ℝ) 2, c₀ = c₀ := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2),
      show (2 : ℝ) - 1 = 1 by ring, one_smul]
  exact hc₀.trans_le (hconst ▸ hle1.trans hle2)

/-- For $\tilde{\sigma}^2 > 0$, $\mu_b \ne 0$, $|\mu_b| < 1$, $|\delta| \ge 0$, and
$\gamma_{\mathrm{th}} > 0$, the single-block outage integral $J_b$ is nonzero. -/
theorem blockOutageIntegral_ne_zero (Lb : ℕ) {σTildeSq μb absDelta γth : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hδ : 0 ≤ absDelta) (hγ : 0 < γth) :
    blockOutageIntegral Lb σTildeSq μb absDelta γth ≠ 0 :=
  (blockOutageIntegral_pos Lb hσ hμ₀ hμ hδ hγ).ne'

/-- For $\tilde{\sigma}^2 > 0$, $|\delta| \ge 0$, $\gamma_{\mathrm{th}} > 0$, and
$0 < |\mu_b| < 1$, the overall BDMA outage probability $P_{\mathrm{out}}$ is strictly positive. -/
theorem outageProbability_pos {B : ℕ} (L : Fin B → ℕ) {σTildeSq absDelta γth : ℝ}
    (hσ : 0 < σTildeSq) (hδ : 0 ≤ absDelta) (hγ : 0 < γth) {μ : Fin B → ℝ}
    (hμ₀ : ∀ b, μ b ≠ 0) (hμ : ∀ b, |μ b| < 1) :
    0 < outageProbability L σTildeSq absDelta γth μ := by
  rw [outageProbability_def]
  exact Finset.prod_pos fun b _ ↦
    blockOutageIntegral_pos (L b) hσ (hμ₀ b) (hμ b) hδ hγ

/-- For $\tilde{\sigma}^2 > 0$, $|\delta| \ge 0$, $\gamma_{\mathrm{th}} > 0$, and
$0 < |\mu_b| < 1$, the overall BDMA outage probability $P_{\mathrm{out}}$ is nonzero. -/
theorem outageProbability_ne_zero {B : ℕ} (L : Fin B → ℕ) {σTildeSq absDelta γth : ℝ}
    (hσ : 0 < σTildeSq) (hδ : 0 ≤ absDelta) (hγ : 0 < γth) {μ : Fin B → ℝ}
    (hμ₀ : ∀ b, μ b ≠ 0) (hμ : ∀ b, |μ b| < 1) :
    outageProbability L σTildeSq absDelta γth μ ≠ 0 :=
  (outageProbability_pos L hσ hδ hγ hμ₀ hμ).ne'

/-- Upper bound $J_b \le 1$ on the single-block outage integral. -/
theorem blockOutageIntegral_le_one (Lb : ℕ) {σTildeSq μb absDelta : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hδ : 0 ≤ absDelta) (γth : ℝ) :
    blockOutageIntegral Lb σTildeSq μb absDelta γth ≤ 1 := by
  calc
    blockOutageIntegral Lb σTildeSq μb absDelta γth ≤
        ∫ rb in Ioi (0 : ℝ), blockCommonEnvelopePDF σTildeSq μb absDelta rb := by
      rw [blockOutageIntegral_def]
      refine setIntegral_mono_on
        (integrableOn_blockOutageIntegrand Lb hσ hμ₀ hμ hδ)
        (integrableOn_blockCommonEnvelopePDF_Ioi hσ hμ₀ hδ)
        measurableSet_Ioi fun rb hrb ↦ ?_
      have hrb0 : 0 ≤ rb := (mem_Ioi.mp hrb).le
      have hκrb : 0 ≤ marcumScale σTildeSq μb * rb :=
        mul_nonneg (marcumScale_pos hσ hμ).le hrb0
      have hb₀ : 0 ≤ Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))) := Real.sqrt_nonneg _
      exact mul_le_of_le_one_right (blockCommonEnvelopePDF_nonneg hσ hμ₀ absDelta hrb0)
        (pow_le_one₀ (one_sub_marcumQ1_nonneg hκrb hb₀) (one_sub_marcumQ1_le_one hκrb hb₀))
    _ = 1 := integral_blockCommonEnvelopePDF_eq_one hσ hμ₀ hδ

/-- The overall BDMA outage probability satisfies $0 \le P_{\mathrm{out}}$. -/
theorem outageProbability_nonneg {B : ℕ} (L : Fin B → ℕ) {σTildeSq : ℝ}
    (hσ : 0 < σTildeSq) (absDelta γth : ℝ) {μ : Fin B → ℝ}
    (hμ₀ : ∀ b, μ b ≠ 0) (hμ : ∀ b, |μ b| < 1) :
    0 ≤ outageProbability L σTildeSq absDelta γth μ := by
  rw [outageProbability_def]
  exact Finset.prod_nonneg fun b _ ↦
    blockOutageIntegral_nonneg (L b) hσ (hμ₀ b) (hμ b) absDelta γth

/-- The overall BDMA outage probability satisfies $P_{\mathrm{out}} \le 1$. -/
theorem outageProbability_le_one {B : ℕ} (L : Fin B → ℕ) {σTildeSq absDelta : ℝ}
    (hσ : 0 < σTildeSq) (hδ : 0 ≤ absDelta) (γth : ℝ) {μ : Fin B → ℝ}
    (hμ₀ : ∀ b, μ b ≠ 0) (hμ : ∀ b, |μ b| < 1) :
    outageProbability L σTildeSq absDelta γth μ ≤ 1 := by
  rw [outageProbability_def]
  exact Finset.prod_le_one₀
    (fun b _ ↦ blockOutageIntegral_nonneg (L b) hσ (hμ₀ b) (hμ b) absDelta γth)
    (fun b _ ↦ blockOutageIntegral_le_one (L b) hσ (hμ₀ b) (hμ b) hδ γth)

/-- At zero SNR threshold $\gamma_{\mathrm{th}} = 0$, any block with $L_b \ge 1$ ports has zero
outage integral: $J_b(\tilde{\sigma}^2, |\delta|, 0) = 0$. -/
@[simp, grind =]
theorem blockOutageIntegral_zero_threshold {Lb : ℕ} (hLb : 0 < Lb)
    (σTildeSq μb absDelta : ℝ) :
    blockOutageIntegral Lb σTildeSq μb absDelta 0 = 0 := by
  rw [blockOutageIntegral_def, mul_zero, zero_div, Real.sqrt_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun rb _ ↦ ?_
  rw [marcumQ1_zero_right, sub_self, zero_pow hLb.ne', mul_zero]

/-- At zero SNR threshold $\gamma_{\mathrm{th}} = 0$, the overall outage probability vanishes
whenever at least one BDMA block contains $L_b \ge 1$ ports. -/
theorem outageProbability_zero_threshold {B : ℕ} {L : Fin B → ℕ}
    (hL : ∃ b, 0 < L b) (σTildeSq absDelta : ℝ) (μ : Fin B → ℝ) :
    outageProbability L σTildeSq absDelta 0 μ = 0 := by
  rcases hL with ⟨b, hb⟩
  rw [outageProbability_def]
  exact Finset.prod_eq_zero (Finset.mem_univ b)
    (blockOutageIntegral_zero_threshold hb σTildeSq (μ b) absDelta)

private theorem noncentralChiMeasure_Iic_eq_ofReal_one_sub_marcumQ1
    {σTildeSq μb rb rk : ℝ} (hσ : 0 < σTildeSq) (hμ : |μb| < 1)
    (hrb : 0 ≤ rb) (hrk : 0 ≤ rk) :
    noncentralChiMeasure 2
      (rb.toNNReal / (Real.sqrt (σTildeSq * (1 - μb ^ 2) / 2)).toNNReal)
      (Real.sqrt (σTildeSq * (1 - μb ^ 2) / 2)) (Iic rk) =
      ENNReal.ofReal
        (1 - marcumQ1 (marcumScale σTildeSq μb * rb) (marcumScale σTildeSq μb * rk)) := by
  have hvar : 0 < σTildeSq * (1 - μb ^ 2) := mul_pos hσ (one_sub_sq_pos_of_abs_lt_one hμ)
  set s := Real.sqrt (σTildeSq * (1 - μb ^ 2) / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (half_pos hvar)
  have hprob := isProbabilityMeasure_noncentralChiMeasure
    (δ := rb.toNNReal / s.toNNReal) two_pos.le hs
  have hκ : marcumScale σTildeSq μb = s⁻¹ := by
    rw [marcumScale_def, ← Real.sqrt_inv, inv_div]
  have hκrb : 0 ≤ marcumScale σTildeSq μb * rb := mul_nonneg (marcumScale_pos hσ hμ).le hrb
  have hκrk : 0 ≤ marcumScale σTildeSq μb * rk := mul_nonneg (marcumScale_pos hσ hμ).le hrk
  have hcdf : cdf (noncentralChiMeasure 2 (rb.toNNReal / s.toNNReal) s) rk =
      1 - marcumQ1 (marcumScale σTildeSq μb * rb) (marcumScale σTildeSq μb * rk) := by
    rw [one_sub_marcumQ1_eq_cdf hκrb hκrk, cdf_noncentralChiMeasure_eq hs,
      cdf_noncentralChiMeasure_eq zero_lt_one,
      ite_eq_right (not_lt.mpr hrk), ite_eq_right (not_lt.mpr hκrk)]
    have h1 : (marcumScale σTildeSq μb * rb).toNNReal = rb.toNNReal / s.toNNReal := by
      rw [hκ, inv_mul_eq_div, Real.toNNReal_div hrb]
    have h2 : marcumScale σTildeSq μb * rk / 1 = rk / s := by
      rw [hκ, div_one, inv_mul_eq_div]
    rw [h1, h2]
  rw [← hcdf, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem integrableOn_bdmaBlockIntegrand {Lb : ℕ} {σTildeSq μb absDelta : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hδ : 0 ≤ absDelta)
    {r : Fin Lb → ℝ} (hr : ∀ k, 0 ≤ r k) :
    IntegrableOn
      (fun rb : ℝ ↦
        blockCommonEnvelopePDF σTildeSq μb absDelta rb *
          ∏ k : Fin Lb,
            (1 - marcumQ1 (marcumScale σTildeSq μb * rb) (marcumScale σTildeSq μb * r k)))
      (Ioi 0) := by
  have hpdf := integrableOn_blockCommonEnvelopePDF_Ioi hσ hμ₀ hδ
  have hκ : 0 ≤ marcumScale σTildeSq μb := (marcumScale_pos hσ hμ).le
  have hmeas_prod : Measurable fun rb : ℝ ↦
      ∏ k : Fin Lb,
        (1 - marcumQ1 (marcumScale σTildeSq μb * rb) (marcumScale σTildeSq μb * r k)) := by
    refine Finset.measurable_prod _ fun k _ ↦ ?_
    fun_prop
  refine hpdf.mono' (hpdf.aestronglyMeasurable.mul hmeas_prod.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with rb hrb
  have hrb0 : 0 ≤ rb := (mem_Ioi.mp hrb).le
  have hpdf_nn := blockCommonEnvelopePDF_nonneg hσ hμ₀ absDelta hrb0
  have hfac_nn : ∀ k : Fin Lb,
      0 ≤ 1 - marcumQ1 (marcumScale σTildeSq μb * rb) (marcumScale σTildeSq μb * r k) :=
    fun k ↦ one_sub_marcumQ1_nonneg (mul_nonneg hκ hrb0) (mul_nonneg hκ (hr k))
  have hfac_le : ∀ k : Fin Lb,
      1 - marcumQ1 (marcumScale σTildeSq μb * rb) (marcumScale σTildeSq μb * r k) ≤ 1 :=
    fun k ↦ one_sub_marcumQ1_le_one (mul_nonneg hκ hrb0) (mul_nonneg hκ (hr k))
  have hprod_nn : 0 ≤ ∏ k : Fin Lb,
      (1 - marcumQ1 (marcumScale σTildeSq μb * rb) (marcumScale σTildeSq μb * r k)) :=
    Finset.prod_nonneg fun k _ ↦ hfac_nn k
  have hprod_le : ∏ k : Fin Lb,
      (1 - marcumQ1 (marcumScale σTildeSq μb * rb) (marcumScale σTildeSq μb * r k)) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ ↦ hfac_nn k) (fun k _ ↦ hfac_le k)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nn, abs_of_nonneg hprod_nn]
  exact mul_le_of_le_one_right hpdf_nn hprod_le

private theorem bdmaBlockMeasure_portEnvelopes_eq_ofReal_integral {M Lb : ℕ} {α K μb : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1)
    (hBar : Fin M → ℂ) {gSIM : Fin M → ℂ} (hg : gSIM ≠ 0)
    {r : Fin Lb → ℝ} (hr : ∀ k, 0 ≤ r k)
    (S : Set ((Fin M → ℂ) × (Fin Lb → Fin M → ℂ))) (hS : MeasurableSet S)
    (hSlice : ∀ z1 : Fin M → ℂ,
      (Measure.pi fun _ : Fin Lb ↦ nlosVecMeasure M α K) (Prod.mk z1 ⁻¹' S) =
        ∏ k : Fin Lb,
          noncentralChiMeasure 2
            (‖losComponent α K hBar gSIM + (μb : ℂ) * (z1 ⬝ᵥ gSIM)‖₊ /
              (Real.sqrt (effectiveVariance α K gSIM * (1 - μb ^ 2) / 2)).toNNReal)
            (Real.sqrt (effectiveVariance α K gSIM * (1 - μb ^ 2) / 2)) (Iic (r k))) :
    bdmaBlockMeasure M Lb α K S =
      ENNReal.ofReal
        (∫ rb in Ioi (0 : ℝ),
          blockCommonEnvelopePDF (effectiveVariance α K gSIM) μb
            ‖losComponent α K hBar gSIM‖ rb *
            ∏ k : Fin Lb,
              (1 - marcumQ1 (marcumScale (effectiveVariance α K gSIM) μb * rb)
                (marcumScale (effectiveVariance α K gSIM) μb * r k))) := by
  have hσ : 0 < effectiveVariance α K gSIM := effectiveVariance_pos hα hK hg
  have hκ_pos : 0 < marcumScale (effectiveVariance α K gSIM) μb := marcumScale_pos hσ hμ
  rw [bdmaBlockMeasure_def, Measure.prod_apply hS]
  let g : ℝ → ℝ≥0∞ := fun rb ↦
    ENNReal.ofReal
      (∏ k : Fin Lb,
        (1 - marcumQ1 (marcumScale (effectiveVariance α K gSIM) μb * rb)
          (marcumScale (effectiveVariance α K gSIM) μb * r k)))
  have hslice_eq : ∀ z1 : Fin M → ℂ,
      (Measure.pi fun _ : Fin Lb ↦ nlosVecMeasure M α K) (Prod.mk z1 ⁻¹' S) =
        g ‖losComponent α K hBar gSIM + (μb : ℂ) * (z1 ⬝ᵥ gSIM)‖ := by
    intro z1
    rw [hSlice z1]
    set w := losComponent α K hBar gSIM + (μb : ℂ) * (z1 ⬝ᵥ gSIM)
    have hnn : ‖w‖₊ = (‖w‖).toNNReal := by
      ext
      simp
    calc
      ∏ k : Fin Lb,
          noncentralChiMeasure 2
            (‖w‖₊ / (Real.sqrt (effectiveVariance α K gSIM * (1 - μb ^ 2) / 2)).toNNReal)
            (Real.sqrt (effectiveVariance α K gSIM * (1 - μb ^ 2) / 2)) (Iic (r k))
        = ∏ k : Fin Lb, ENNReal.ofReal
            (1 - marcumQ1 (marcumScale (effectiveVariance α K gSIM) μb * ‖w‖)
              (marcumScale (effectiveVariance α K gSIM) μb * r k)) := by
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            rw [hnn]
            exact noncentralChiMeasure_Iic_eq_ofReal_one_sub_marcumQ1 hσ hμ (norm_nonneg w) (hr k)
      _ = g ‖w‖ := by
            dsimp only [g]
            rw [ENNReal.ofReal_prod_of_nonneg]
            intro k _
            exact one_sub_marcumQ1_nonneg
              (mul_nonneg hκ_pos.le (norm_nonneg w)) (mul_nonneg hκ_pos.le (hr k))
  simp_rw [hslice_eq]
  have hg_meas : Measurable g := by
    dsimp only [g]
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun k _ ↦ ?_)
    fun_prop
  have hmap_meas : Measurable
      (fun z1 : Fin M → ℂ ↦ ‖losComponent α K hBar gSIM + (μb : ℂ) * (z1 ⬝ᵥ gSIM)‖) := by
    fun_prop
  rw [← lintegral_map hg_meas hmap_meas, nlosVecMeasure_def,
    map_blockCommonEnvelope_properComplexGaussianMeasure hα hK hμ₀ hBar hg]
  set s₀ := Real.sqrt (effectiveVariance α K gSIM * μb ^ 2 / 2)
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (half_pos (mul_pos hσ (sq_pos_of_ne_zero hμ₀)))
  set ν := noncentralChiMeasure 2 (‖losComponent α K hBar gSIM‖₊ / s₀.toNNReal) s₀
  have hIoi : ∫⁻ rb, g rb ∂ν = ∫⁻ rb in Ioi (0 : ℝ), g rb ∂ν := by
    rw [← setLIntegral_univ]
    refine setLIntegral_congr ?_
    have hae := ae_pos_noncentralChiMeasure two_pos
      (‖losComponent α K hBar gSIM‖₊ / s₀.toNNReal) s₀
    filter_upwards [hae] with rb hrb
    exact ⟨fun _ ↦ hrb, fun _ ↦ mem_univ rb⟩
  rw [hIoi]
  have hdens : ν = volume.withDensity
      (noncentralChiPDF 2 (‖losComponent α K hBar gSIM‖₊ / s₀.toNNReal) s₀) :=
    noncentralChiMeasure_eq_withDensity two_pos hs₀
  rw [hdens, setLIntegral_withDensity_eq_setLIntegral_mul _
    (measurable_noncentralChiPDF 2 _ s₀) hg_meas measurableSet_Ioi]
  have hintegrand :
      ∫⁻ rb in Ioi (0 : ℝ),
          (noncentralChiPDF 2 (‖losComponent α K hBar gSIM‖₊ / s₀.toNNReal) s₀ * g) rb =
        ∫⁻ rb in Ioi (0 : ℝ),
          ENNReal.ofReal
            (blockCommonEnvelopePDF (effectiveVariance α K gSIM) μb
              ‖losComponent α K hBar gSIM‖ rb *
              ∏ k : Fin Lb,
                (1 - marcumQ1 (marcumScale (effectiveVariance α K gSIM) μb * rb)
                  (marcumScale (effectiveVariance α K gSIM) μb * r k))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun rb hrb ↦ ?_
    have hrb_pos : 0 < rb := mem_Ioi.mp hrb
    have hδ_nn : ‖losComponent α K hBar gSIM‖₊ = (‖losComponent α K hBar gSIM‖).toNNReal := by
      ext
      simp
    simp only [Pi.mul_apply]
    rw [noncentralChiPDF_eq_ofReal, hδ_nn,
      ← blockCommonEnvelopePDF_eq_noncentralChiPDFReal hσ hμ₀
        (norm_nonneg (losComponent α K hBar gSIM)) hrb_pos]
    dsimp only [g]
    rw [← ENNReal.ofReal_mul (blockCommonEnvelopePDF_nonneg hσ hμ₀ _ hrb_pos.le)]
  rw [hintegrand]
  have hint := integrableOn_bdmaBlockIntegrand hσ hμ₀ hμ
    (norm_nonneg (losComponent α K hBar gSIM)) hr
  refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with rb hrb
  have hrb0 : 0 ≤ rb := (mem_Ioi.mp hrb).le
  exact mul_nonneg (blockCommonEnvelopePDF_nonneg hσ hμ₀ _ hrb0)
    (Finset.prod_nonneg fun k _ ↦
      one_sub_marcumQ1_nonneg (mul_nonneg hκ_pos.le hrb0) (mul_nonneg hκ_pos.le (hr k)))

/-- **Exact BDMA joint CDF theorem (Eq. (15), `\label{eq:cdf_An}`)**: under the joint BDMA complex
Gaussian channel law `bdmaChannelMeasure`, the joint probability that all $N = \sum_{b=1}^{B} L_b$
port envelopes satisfy $C_{b,k} \le r_{b,k}$ equals the closed-form Marcum $Q_1$ integral product
`bdmaJointCDF`. -/
theorem bdmaChannelMeasure_portEnvelopes_le_eq_bdmaJointCDF {B M : ℕ} (L : Fin B → ℕ)
    {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K) {μ : Fin B → ℝ} (hμ₀ : ∀ b, μ b ≠ 0)
    (hμ : ∀ b, |μ b| < 1) (hBar : Fin M → ℂ) {gSIM : Fin M → ℂ} (hg : gSIM ≠ 0)
    {r : (b : Fin B) → Fin (L b) → ℝ} (hr : ∀ b k, 0 ≤ r b k) :
    (bdmaChannelMeasure M L α K).real
      {ω | ∀ b (k : Fin (L b)), ‖bdmaPortGain α K (μ b) hBar gSIM (ω b) k‖ ≤ r b k} =
      bdmaJointCDF L (effectiveVariance α K gSIM) ‖losComponent α K hBar gSIM‖ μ r := by
  have hσ : 0 < effectiveVariance α K gSIM := effectiveVariance_pos hα hK hg
  have hset :
      {ω : ∀ b : Fin B, (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) |
        ∀ b (k : Fin (L b)), ‖bdmaPortGain α K (μ b) hBar gSIM (ω b) k‖ ≤ r b k} =
      Set.univ.pi (fun b : Fin B ↦
        {ωb : (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) |
          ∀ k : Fin (L b), ‖bdmaPortGain α K (μ b) hBar gSIM ωb k‖ ≤ r b k}) := by
    ext ω
    simp
  rw [measureReal_def, hset, bdmaChannelMeasure_def, Measure.pi_pi, ENNReal.toReal_prod,
    bdmaJointCDF_def]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  have hS : MeasurableSet
      {ωb : (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) |
        ∀ k : Fin (L b), ‖bdmaPortGain α K (μ b) hBar gSIM ωb k‖ ≤ r b k} := by
    have hEq :
        {ωb : (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) |
          ∀ k : Fin (L b), ‖bdmaPortGain α K (μ b) hBar gSIM ωb k‖ ≤ r b k} =
        ⋂ k : Fin (L b),
          {ωb | ‖bdmaPortGain α K (μ b) hBar gSIM ωb k‖ ≤ r b k} := by
      ext ωb; simp
    rw [hEq]
    refine MeasurableSet.iInter fun k ↦ measurableSet_le ?_ measurable_const
    have hfun : (fun ωb : (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) ↦
        ‖bdmaPortGain α K (μ b) hBar gSIM ωb k‖) =
        fun ωb ↦ ‖losComponent α K hBar gSIM + (μ b : ℂ) * (ωb.1 ⬝ᵥ gSIM) +
          (Real.sqrt (1 - (μ b) ^ 2) : ℂ) * (ωb.2 k ⬝ᵥ gSIM)‖ := by
      ext ωb
      rw [bdmaPortGain_def, portComplexGain_bdmaEquivChannel]
    rw [hfun]
    fun_prop
  have hblock := bdmaBlockMeasure_portEnvelopes_eq_ofReal_integral hα hK (hμ₀ b) (hμ b) hBar hg
    (hr b) _ hS (fun z1 ↦ by
      have hpre :
          Prod.mk z1 ⁻¹'
            {ωb : (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) |
              ∀ k : Fin (L b), ‖bdmaPortGain α K (μ b) hBar gSIM ωb k‖ ≤ r b k} =
          {e : Fin (L b) → Fin M → ℂ |
            ∀ k : Fin (L b),
              ‖(losComponent α K hBar gSIM + (μ b : ℂ) * (z1 ⬝ᵥ gSIM)) +
                (Real.sqrt (1 - (μ b) ^ 2) : ℂ) * (e k ⬝ᵥ gSIM)‖ ≤ r b k} := by
        ext e
        simp only [mem_preimage, mem_ofPred_eq, bdmaPortGain_def,
          portComplexGain_bdmaEquivChannel]
      rw [hpre]
      exact condPortEnvelopes_measure_le hα hK (hμ b) _ hg (r b))
  rw [hblock, ENNReal.toReal_ofReal]
  refine setIntegral_nonneg measurableSet_Ioi fun rb hrb ↦ ?_
  have hrb0 : 0 ≤ rb := (mem_Ioi.mp hrb).le
  have hκ_nn : 0 ≤ marcumScale (effectiveVariance α K gSIM) (μ b) :=
    (marcumScale_pos hσ (hμ b)).le
  exact mul_nonneg (blockCommonEnvelopePDF_nonneg hσ (hμ₀ b) _ hrb0)
    (Finset.prod_nonneg fun k _ ↦
      one_sub_marcumQ1_nonneg (mul_nonneg hκ_nn hrb0) (mul_nonneg hκ_nn (hr b k)))

/-- Strict-inequality counterpart of `bdmaChannelMeasure_portEnvelopes_le_eq_bdmaJointCDF`:
replacing $C_{b,k} \le r_{b,k}$ by $C_{b,k} < r_{b,k}$ leaves the joint probability equal to
`bdmaJointCDF`. -/
theorem bdmaChannelMeasure_portEnvelopes_lt_eq_bdmaJointCDF {B M : ℕ} (L : Fin B → ℕ)
    {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K) {μ : Fin B → ℝ} (hμ₀ : ∀ b, μ b ≠ 0)
    (hμ : ∀ b, |μ b| < 1) (hBar : Fin M → ℂ) {gSIM : Fin M → ℂ} (hg : gSIM ≠ 0)
    {r : (b : Fin B) → Fin (L b) → ℝ} (hr : ∀ b k, 0 ≤ r b k) :
    (bdmaChannelMeasure M L α K).real
      {ω | ∀ b (k : Fin (L b)), ‖bdmaPortGain α K (μ b) hBar gSIM (ω b) k‖ < r b k} =
      bdmaJointCDF L (effectiveVariance α K gSIM) ‖losComponent α K hBar gSIM‖ μ r := by
  have hσ : 0 < effectiveVariance α K gSIM := effectiveVariance_pos hα hK hg
  have hset :
      {ω : ∀ b : Fin B, (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) |
        ∀ b (k : Fin (L b)), ‖bdmaPortGain α K (μ b) hBar gSIM (ω b) k‖ < r b k} =
      Set.univ.pi (fun b : Fin B ↦
        {ωb : (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) |
          ∀ k : Fin (L b), ‖bdmaPortGain α K (μ b) hBar gSIM ωb k‖ < r b k}) := by
    ext ω
    simp
  rw [measureReal_def, hset, bdmaChannelMeasure_def, Measure.pi_pi, ENNReal.toReal_prod,
    bdmaJointCDF_def]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  have hS : MeasurableSet
      {ωb : (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) |
        ∀ k : Fin (L b), ‖bdmaPortGain α K (μ b) hBar gSIM ωb k‖ < r b k} := by
    have hEq :
        {ωb : (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) |
          ∀ k : Fin (L b), ‖bdmaPortGain α K (μ b) hBar gSIM ωb k‖ < r b k} =
        ⋂ k : Fin (L b),
          {ωb | ‖bdmaPortGain α K (μ b) hBar gSIM ωb k‖ < r b k} := by
      ext ωb; simp
    rw [hEq]
    refine MeasurableSet.iInter fun k ↦ measurableSet_lt ?_ measurable_const
    have hfun : (fun ωb : (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) ↦
        ‖bdmaPortGain α K (μ b) hBar gSIM ωb k‖) =
        fun ωb ↦ ‖losComponent α K hBar gSIM + (μ b : ℂ) * (ωb.1 ⬝ᵥ gSIM) +
          (Real.sqrt (1 - (μ b) ^ 2) : ℂ) * (ωb.2 k ⬝ᵥ gSIM)‖ := by
      ext ωb
      rw [bdmaPortGain_def, portComplexGain_bdmaEquivChannel]
    rw [hfun]
    fun_prop
  have hblock := bdmaBlockMeasure_portEnvelopes_eq_ofReal_integral hα hK (hμ₀ b) (hμ b) hBar hg
    (hr b) _ hS (fun z1 ↦ by
      have hpre :
          Prod.mk z1 ⁻¹'
            {ωb : (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) |
              ∀ k : Fin (L b), ‖bdmaPortGain α K (μ b) hBar gSIM ωb k‖ < r b k} =
          {e : Fin (L b) → Fin M → ℂ |
            ∀ k : Fin (L b),
              ‖(losComponent α K hBar gSIM + (μ b : ℂ) * (z1 ⬝ᵥ gSIM)) +
                (Real.sqrt (1 - (μ b) ^ 2) : ℂ) * (e k ⬝ᵥ gSIM)‖ < r b k} := by
        ext e
        simp only [mem_preimage, mem_ofPred_eq, bdmaPortGain_def,
          portComplexGain_bdmaEquivChannel]
      rw [hpre]
      exact condPortEnvelopes_measure_lt hα hK (hμ b) _ hg (r b))
  rw [hblock, ENNReal.toReal_ofReal]
  refine setIntegral_nonneg measurableSet_Ioi fun rb hrb ↦ ?_
  have hrb0 : 0 ≤ rb := (mem_Ioi.mp hrb).le
  have hκ_nn : 0 ≤ marcumScale (effectiveVariance α K gSIM) (μ b) :=
    (marcumScale_pos hσ (hμ b)).le
  exact mul_nonneg (blockCommonEnvelopePDF_nonneg hσ (hμ₀ b) _ hrb0)
    (Finset.prod_nonneg fun k _ ↦
      one_sub_marcumQ1_nonneg (mul_nonneg hκ_nn hrb0) (mul_nonneg hκ_nn (hr b k)))

/-- **Exact closed-form BDMA outage probability theorem (Eqs. (9) and (16),
`\label{eq:Pout_final}`)**: under the joint BDMA complex Gaussian channel measure
`bdmaChannelMeasure`, the rate-outage probability
$\Pr\bigl[\log_2(1 + \gamma) < R\bigr]$ for post-selection SNR
$\gamma = (P / \sigma^2)\max_{b, k} |g_{\mathrm{eq}, b, k}|^2$ equals the closed-form product of
single-block Marcum $Q_1$ integrals `outageProbability`. -/
theorem bdmaChannelMeasure_rateOutage_eq_outageProbability {B M : ℕ} (L : Fin B → ℕ)
    [Nonempty (Σ b : Fin B, Fin (L b))]
    {α K P σSq R : ℝ} (hα : 0 < α) (hK : 0 ≤ K) (hP : 0 < P) (hσSq : 0 < σSq) (hR : 0 ≤ R)
    {μ : Fin B → ℝ} (hμ₀ : ∀ b, μ b ≠ 0) (hμ : ∀ b, |μ b| < 1)
    (hBar : Fin M → ℂ) {gSIM : Fin M → ℂ} (hg : gSIM ≠ 0) :
    (bdmaChannelMeasure M L α K).real
      {ω | Real.logb 2 (1 + postSelectionSNR P σSq
          (bdmaPortGainVec α K μ hBar gSIM ω)) < R} =
      outageProbability L (effectiveVariance α K gSIM) ‖losComponent α K hBar gSIM‖
        (snrThreshold R σSq P) μ := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hL_pos : ∃ b : Fin B, 0 < L b := by
      rcases ‹Nonempty (Σ b : Fin B, Fin (L b))› with ⟨⟨b, k⟩⟩
      exact ⟨b, k.pos⟩
    have hempty :
        {ω : ∀ b : Fin B, (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) |
          Real.logb 2 (1 + postSelectionSNR P σSq
            (bdmaPortGainVec α K μ hBar gSIM ω)) < 0} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have hsnr : 0 ≤ postSelectionSNR P σSq (bdmaPortGainVec α K μ hBar gSIM ω) := by
        rw [postSelectionSNR_def]
        exact div_nonneg (mul_nonneg hP.le (sq_nonneg _)) hσSq.le
      exact Real.logb_nonneg (by norm_num) (by linarith)
    rw [hempty, measureReal_empty, snrThreshold_def, Real.rpow_zero, sub_self, zero_mul, zero_div,
      outageProbability_zero_threshold hL_pos]
  · have hγ_pos : 0 < snrThreshold R σSq P := snrThreshold_pos hR_pos hσSq hP
    have hset :
        {ω : ∀ b : Fin B, (Fin M → ℂ) × (Fin (L b) → Fin M → ℂ) |
          Real.logb 2 (1 + postSelectionSNR P σSq
            (bdmaPortGainVec α K μ hBar gSIM ω)) < R} =
        {ω | ∀ b (k : Fin (L b)),
          ‖bdmaPortGain α K (μ b) hBar gSIM (ω b) k‖ < Real.sqrt (snrThreshold R σSq P)} := by
      ext ω
      simp only [mem_ofPred_eq]
      rw [outage_rate_lt_iff_forall hP hσSq (bdmaPortGainVec α K μ hBar gSIM ω)]
      constructor
      · intro h b k
        simpa only [bdmaPortGainVec_apply] using h ⟨b, k⟩
      · intro h ⟨b, k⟩
        simpa only [bdmaPortGainVec_apply] using h b k
    rw [hset, bdmaChannelMeasure_portEnvelopes_lt_eq_bdmaJointCDF L hα hK hμ₀ hμ hBar hg
      (fun _ _ ↦ Real.sqrt_nonneg _),
      bdmaJointCDF_const_eq_outageProbability L _ _ hγ_pos.le μ]

/-- **Erratum 4 counterexample (Eq. (20), `\label{eq:Jb_sigma}`, line 452)**: Appendix A Eq. (20)
prints the first Marcum argument as $\sqrt{\frac{2 r_b}{\tilde{\sigma}^2(1-\mu_b^2)}}$ (placing
$r_b$ inside the square root) rather than $\sqrt{\frac{2}{\tilde{\sigma}^2(1-\mu_b^2)}}\,r_b$ as in
Eq. (16) (`\label{eq:Pout_final}`, line 304). On the physical domain $\tilde{\sigma}^2 = 1$,
$\mu_b = 1/2$, $\gamma_{\mathrm{th}} = 1$, $r_b = 4$, the printed Eq. (20) Marcum value is strictly
smaller than the true Eq. (16) Marcum value, so the $(1 - Q_1)^{L_b}$ integrand factor for any
$L_b \ge 1$ strictly disagrees. -/
theorem eq20_sqrt_rb_inside_radical_counterexample (Lb : ℕ) (hLb : 0 < Lb) :
    let σTildeSq : ℝ := 1
    let μb : ℝ := 1 / 2
    let γth : ℝ := 1
    let rb : ℝ := 4
    let aPrinted := Real.sqrt (2 * rb / (σTildeSq * (1 - μb ^ 2)))
    let aTrue := marcumScale σTildeSq μb * rb
    let b0 := Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2)))
    aPrinted < aTrue ∧
    marcumQ1 aPrinted b0 < marcumQ1 aTrue b0 ∧
    (1 - marcumQ1 aTrue b0) ^ Lb < (1 - marcumQ1 aPrinted b0) ^ Lb := by
  dsimp only
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  have hμ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hvar : (0 : ℝ) < 1 * (1 - (1 / 2 : ℝ) ^ 2) := by norm_num
  have hb0 : 0 < Real.sqrt (2 * 1 / (1 * (1 - (1 / 2 : ℝ) ^ 2))) :=
    Real.sqrt_pos.mpr (div_pos (by norm_num) hvar)
  have hκ_pos : 0 < marcumScale 1 (1 / 2) := marcumScale_pos hσ hμ
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have ha_eq :
      Real.sqrt (2 * (4 : ℝ) / (1 * (1 - (1 / 2 : ℝ) ^ 2))) = marcumScale 1 (1 / 2) * 2 := by
    calc
      Real.sqrt (2 * (4 : ℝ) / (1 * (1 - (1 / 2 : ℝ) ^ 2)))
        = Real.sqrt (2 / (1 * (1 - (1 / 2 : ℝ) ^ 2)) * 4) := by
            rw [div_mul_eq_mul_div]
      _ = Real.sqrt (2 / (1 * (1 - (1 / 2 : ℝ) ^ 2))) * Real.sqrt 4 :=
            Real.sqrt_mul (div_nonneg zero_le_two hvar.le) 4
      _ = marcumScale 1 (1 / 2) * 2 := by
            rw [marcumScale_def, hsqrt4]
  have ha_lt :
      Real.sqrt (2 * (4 : ℝ) / (1 * (1 - (1 / 2 : ℝ) ^ 2))) < marcumScale 1 (1 / 2) * 4 := by
    rw [ha_eq]
    nlinarith
  have hQ_lt :
      marcumQ1 (Real.sqrt (2 * (4 : ℝ) / (1 * (1 - (1 / 2 : ℝ) ^ 2))))
        (Real.sqrt (2 * 1 / (1 * (1 - (1 / 2 : ℝ) ^ 2)))) <
      marcumQ1 (marcumScale 1 (1 / 2) * 4)
        (Real.sqrt (2 * 1 / (1 * (1 - (1 / 2 : ℝ) ^ 2)))) :=
    strictMonoOn_marcumQ1_left hb0 (Real.sqrt_nonneg _) (mul_nonneg hκ_pos.le (by norm_num)) ha_lt
  refine ⟨ha_lt, hQ_lt, ?_⟩
  have hnn : 0 ≤ 1 - marcumQ1 (marcumScale 1 (1 / 2) * 4)
      (Real.sqrt (2 * 1 / (1 * (1 - (1 / 2 : ℝ) ^ 2)))) :=
    one_sub_marcumQ1_nonneg (mul_nonneg hκ_pos.le (by norm_num)) hb0.le
  exact pow_lt_pow_left₀ (by linarith) hnn hLb.ne'

end MarcumAndOutage

/-! ### 2. Analytical monotonicity and benchmark properties -/

section MonotonicityAndBenchmarks

/-- The single-block outage integral $J_b$ is nondecreasing in the SNR threshold
$\gamma_{\mathrm{th}}$. -/
theorem blockOutageIntegral_mono_γth (Lb : ℕ) {σTildeSq μb absDelta γ₁ γ₂ : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hδ : 0 ≤ absDelta)
    (hγ : γ₁ ≤ γ₂) :
    blockOutageIntegral Lb σTildeSq μb absDelta γ₁ ≤
      blockOutageIntegral Lb σTildeSq μb absDelta γ₂ := by
  rw [blockOutageIntegral_def, blockOutageIntegral_def]
  refine setIntegral_mono_on
    (integrableOn_blockOutageIntegrand Lb hσ hμ₀ hμ hδ)
    (integrableOn_blockOutageIntegrand Lb hσ hμ₀ hμ hδ)
    measurableSet_Ioi fun rb hrb ↦ ?_
  have hrb0 : 0 ≤ rb := (mem_Ioi.mp hrb).le
  have hκrb : 0 ≤ marcumScale σTildeSq μb * rb :=
    mul_nonneg (marcumScale_pos hσ hμ).le hrb0
  have hvar : 0 < σTildeSq * (1 - μb ^ 2) := mul_pos hσ (one_sub_sq_pos_of_abs_lt_one hμ)
  have hb₁ : 0 ≤ Real.sqrt (2 * γ₁ / (σTildeSq * (1 - μb ^ 2))) := Real.sqrt_nonneg _
  have hb_le : Real.sqrt (2 * γ₁ / (σTildeSq * (1 - μb ^ 2))) ≤
      Real.sqrt (2 * γ₂ / (σTildeSq * (1 - μb ^ 2))) := by
    gcongr
  refine mul_le_mul_of_nonneg_left ?_ (blockCommonEnvelopePDF_nonneg hσ hμ₀ absDelta hrb0)
  exact pow_le_pow_left₀ (one_sub_marcumQ1_nonneg hκrb hb₁)
    (one_sub_marcumQ1_mono_right hκrb hb₁ hb_le) Lb

/-- The overall outage probability $P_{\mathrm{out}}$ is nondecreasing in the SNR threshold
$\gamma_{\mathrm{th}}$. -/
theorem outageProbability_mono_γth {B : ℕ} (L : Fin B → ℕ) {σTildeSq absDelta γ₁ γ₂ : ℝ}
    (hσ : 0 < σTildeSq) (hδ : 0 ≤ absDelta) (hγ : γ₁ ≤ γ₂)
    {μ : Fin B → ℝ} (hμ₀ : ∀ b, μ b ≠ 0) (hμ : ∀ b, |μ b| < 1) :
    outageProbability L σTildeSq absDelta γ₁ μ ≤
      outageProbability L σTildeSq absDelta γ₂ μ := by
  rw [outageProbability_def, outageProbability_def]
  exact Finset.prod_le_prod₀
    (fun b _ ↦ blockOutageIntegral_nonneg (L b) hσ (hμ₀ b) (hμ b) absDelta γ₁)
    (fun b _ ↦ blockOutageIntegral_mono_γth (L b) hσ (hμ₀ b) (hμ b) hδ hγ)

/-- Increasing the transmit power $P > 0$ decreases the SNR threshold
$\gamma_{\mathrm{th}} = (2^R - 1)\sigma^2 / P$. -/
theorem snrThreshold_anti_power {R σSq P₁ P₂ : ℝ}
    (hR : 0 ≤ R) (hσ : 0 ≤ σSq) (hP₁ : 0 < P₁) (hP : P₁ ≤ P₂) :
    snrThreshold R σSq P₂ ≤ snrThreshold R σSq P₁ := by
  rw [snrThreshold_def, snrThreshold_def]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ R := Real.one_le_rpow (by norm_num) hR
  exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr h2) hσ) hP₁ hP

/-- Increasing the target rate $R \ge 0$ increases the SNR threshold
$\gamma_{\mathrm{th}} = (2^R - 1)\sigma^2 / P$. -/
theorem snrThreshold_mono_rate {R₁ R₂ σSq P : ℝ}
    (hR : R₁ ≤ R₂) (hσ : 0 ≤ σSq) (hP : 0 < P) :
    snrThreshold R₁ σSq P ≤ snrThreshold R₂ σSq P := by
  rw [snrThreshold_def, snrThreshold_def]
  have h2 : (2 : ℝ) ^ R₁ ≤ (2 : ℝ) ^ R₂ :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hR
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hσ) hP.le

/-- Outage probability is nonincreasing in the BS transmit power $P > 0$. -/
theorem outageProbability_anti_power {B : ℕ} (L : Fin B → ℕ)
    {σTildeSq absDelta R σSq P₁ P₂ : ℝ}
    (hσTilde : 0 < σTildeSq) (hδ : 0 ≤ absDelta) (hR : 0 ≤ R) (hσ : 0 ≤ σSq)
    (hP₁ : 0 < P₁) (hP : P₁ ≤ P₂) {μ : Fin B → ℝ}
    (hμ₀ : ∀ b, μ b ≠ 0) (hμ : ∀ b, |μ b| < 1) :
    outageProbability L σTildeSq absDelta (snrThreshold R σSq P₂) μ ≤
      outageProbability L σTildeSq absDelta (snrThreshold R σSq P₁) μ :=
  outageProbability_mono_γth L hσTilde hδ
    (snrThreshold_anti_power hR hσ hP₁ hP) hμ₀ hμ

/-- Outage probability is nondecreasing in the target transmission rate $R$. -/
theorem outageProbability_mono_rate {B : ℕ} (L : Fin B → ℕ)
    {σTildeSq absDelta R₁ R₂ σSq P : ℝ}
    (hσTilde : 0 < σTildeSq) (hδ : 0 ≤ absDelta) (hR : R₁ ≤ R₂)
    (hσ : 0 ≤ σSq) (hP : 0 < P) {μ : Fin B → ℝ}
    (hμ₀ : ∀ b, μ b ≠ 0) (hμ : ∀ b, |μ b| < 1) :
    outageProbability L σTildeSq absDelta (snrThreshold R₁ σSq P) μ ≤
      outageProbability L σTildeSq absDelta (snrThreshold R₂ σSq P) μ :=
  outageProbability_mono_γth L hσTilde hδ
    (snrThreshold_mono_rate hR hσ hP) hμ₀ hμ

/-- Spatial diversity gain within a BDMA block: increasing the number of ports $L_b$ in block $b$
decreases the single-block outage integral $J_b$. -/
theorem blockOutageIntegral_anti_Lb {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {σTildeSq μb absDelta : ℝ}
    (hσ : 0 < σTildeSq) (hμ₀ : μb ≠ 0) (hμ : |μb| < 1) (hδ : 0 ≤ absDelta) (γth : ℝ) :
    blockOutageIntegral L₂ σTildeSq μb absDelta γth ≤
      blockOutageIntegral L₁ σTildeSq μb absDelta γth := by
  rw [blockOutageIntegral_def, blockOutageIntegral_def]
  refine setIntegral_mono_on
    (integrableOn_blockOutageIntegrand L₂ hσ hμ₀ hμ hδ)
    (integrableOn_blockOutageIntegrand L₁ hσ hμ₀ hμ hδ)
    measurableSet_Ioi fun rb hrb ↦ ?_
  have hrb0 : 0 ≤ rb := (mem_Ioi.mp hrb).le
  have hκrb : 0 ≤ marcumScale σTildeSq μb * rb :=
    mul_nonneg (marcumScale_pos hσ hμ).le hrb0
  have hb₀ : 0 ≤ Real.sqrt (2 * γth / (σTildeSq * (1 - μb ^ 2))) := Real.sqrt_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (blockCommonEnvelopePDF_nonneg hσ hμ₀ absDelta hrb0)
  exact pow_le_pow_of_le_one (one_sub_marcumQ1_nonneg hκrb hb₀)
    (one_sub_marcumQ1_le_one hκrb hb₀) hL

/-- Spatial diversity gain across the FAS aperture: increasing the block port counts $L_b$
pointwise decreases the overall outage probability $P_{\mathrm{out}}$. -/
theorem outageProbability_anti_L {B : ℕ} {L₁ L₂ : Fin B → ℕ} (hL : ∀ b, L₁ b ≤ L₂ b)
    {σTildeSq absDelta : ℝ} (hσ : 0 < σTildeSq) (hδ : 0 ≤ absDelta) (γth : ℝ)
    {μ : Fin B → ℝ} (hμ₀ : ∀ b, μ b ≠ 0) (hμ : ∀ b, |μ b| < 1) :
    outageProbability L₂ σTildeSq absDelta γth μ ≤
      outageProbability L₁ σTildeSq absDelta γth μ := by
  rw [outageProbability_def, outageProbability_def]
  exact Finset.prod_le_prod₀
    (fun b _ ↦ blockOutageIntegral_nonneg (L₂ b) hσ (hμ₀ b) (hμ b) absDelta γth)
    (fun b _ ↦ blockOutageIntegral_anti_Lb (hL b) hσ (hμ₀ b) (hμ b) hδ γth)

/-- A degenerate zero-port block has unit outage integral $J_b = 1$, contributing a neutral
multiplicative factor to $P_{\mathrm{out}}$. -/
@[simp, grind =]
theorem blockOutageIntegral_zero_ports {σTildeSq μb absDelta : ℝ}
    (hσ : 0 < σTildeSq) (hμ : μb ≠ 0) (hδ : 0 ≤ absDelta) (γth : ℝ) :
    blockOutageIntegral 0 σTildeSq μb absDelta γth = 1 := by
  rw [blockOutageIntegral_def]
  simp only [pow_zero, mul_one]
  exact integral_blockCommonEnvelopePDF_eq_one hσ hμ hδ

/-- Single-port ("Without FAS") benchmark specialization ($B = 1$, $L_1 = 1$), and its dominance
over an $N$-port single-block FAS ($N \ge 1$). -/
theorem outageProbability_singleBlock_singlePort {N : ℕ} (hN : 1 ≤ N)
    {σTildeSq absDelta : ℝ} (hσ : 0 < σTildeSq) (hδ : 0 ≤ absDelta) (γth : ℝ)
    {μ : Fin 1 → ℝ} (hμ₀ : μ 0 ≠ 0) (hμ : |μ 0| < 1) :
    outageProbability (fun _ : Fin 1 ↦ 1) σTildeSq absDelta γth μ =
      blockOutageIntegral 1 σTildeSq (μ 0) absDelta γth ∧
    outageProbability (fun _ : Fin 1 ↦ N) σTildeSq absDelta γth μ ≤
      outageProbability (fun _ : Fin 1 ↦ 1) σTildeSq absDelta γth μ := by
  refine ⟨by simp [outageProbability_def], ?_⟩
  exact outageProbability_anti_L (fun _ ↦ hN) hσ hδ γth
    (fun i ↦ by fin_cases i; exact hμ₀) (fun i ↦ by fin_cases i; exact hμ)

end MonotonicityAndBenchmarks

end Papers.arxiv_2605_22053
