module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Behjoo, "The Risk-Sensitive
   Schrödinger Bridge: Is Not a KL Projection", arXiv:2609.27250 (v1),
   https://arxiv.org/abs/2609.27250v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27250.ForwardDecoupling
public import Papers.arxiv_2609_27250.GaussianShooting
public import Papers.arxiv_2609_27250.StaticReduction

import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# No KL Dual for the Risk-Sensitive Schrödinger Bridge

This module formalizes Section IV-C, Section IV-D, and Theorem 1 of
Hamidreza Behjoo, *The Risk-Sensitive Schrödinger Bridge Is Not a KL Projection*
(`arXiv:2609.27250v1`):

1. Regular one-dimensional marginals (`IsRegularMarginal`), KL-dual representability
   (`RepresentsBridgeKL`), and Gaussian bridge-value agreement (`AgreesWithBrownianGaussianValue`)
   together with non-vacuity (`exists_agreesWithBrownianGaussianValue`);
2. Point-mass KL reduction (`point_mass_kl_diff_eq_of_representsBridgeKL`), yielding the pinned
   KL identity `\eqref{eq:kl-form}`;
3. **Proposition 2**: no single endpoint-regular reference (in
   particular, no fixed Markov reference with Lipschitz linear-growth drift and bounded potential)
   represents $J_\theta$ for two distinct values of $\theta \in [0, 1)$;
4. **Gaussian smoothing heat equation (`\eqref{eq:heat}`)**: for any measurable function $g$ of at
   most quadratic growth, its Gaussian smoothing satisfies $\partial_{s^2} u = \frac{1}{2}
   \partial_m^2 u$ for all $m \in \mathbb{R}$ and $s^2 > 0$;
5. **Explicit $\theta / 2$ heat-equation defect** of the deconvolution test function $L_\theta$ at
   $(m, s^2) = (0, 1)$, vanishing at $\theta = 0$ and obstructing every $\theta \in (0, 1)$;
6. **Proposition 3**: no endpoint-regular probability measure $R_\theta$ on
   $C([0,1]; \mathbb{R})$ and additive normalisation $C(\mu_0)$ represents $J_\theta$ for
   $\theta \in (0, 1)$;
7. **Theorem 1**: the flagship three-part No KL Dual theorem combining
   circularity (Lemma 1), non-uniformity in $\theta$ (Proposition 2), and non-existence of any
   fixed endpoint-regular reference (Proposition 3).

All results are proved under standard Lean axioms.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_27250

/-! ### Section 1: Regular marginals and KL-dual representability -/

/-- Admissible marginal class in Theorem 1(iii) and Proposition 3 (`letter.tex:376,564-565`):
absolutely continuous probability measures on $\mathbb{R}$ with full support and finite second
moment. -/
structure IsRegularMarginal {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (μ : Measure E) : Prop where
  isProb : IsProbabilityMeasure μ
  absCont : μ ≪ (volume : Measure E)
  fullSupport : ∀ U : Set E, IsOpen U → U.Nonempty → 0 < μ U
  finiteSecondMoment : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ

/-- Every non-degenerate real Gaussian $\mathcal{N}(m, v)$ ($v > 0$) is a regular marginal. -/
theorem isRegularMarginal_gaussianReal (m : ℝ) {v : ℝ} (hv : 0 < v) :
    IsRegularMarginal (gaussianReal m (⟨v, hv.le⟩ : ℝ≥0)) := by
  let v' : ℝ≥0 := ⟨v, hv.le⟩
  change IsRegularMarginal (gaussianReal m v')
  have hv_ne : v' ≠ 0 := fun h ↦ hv.ne' (congrArg Subtype.val h)
  refine ⟨inferInstance, ?_, fun U hU hne ↦ ?_, integrable_sq_gaussianReal m v'⟩
  · rw [gaussianReal_of_var_ne_zero m hv_ne]
    exact withDensity_absolutelyContinuous _ _
  · rw [gaussianReal_of_var_ne_zero m hv_ne, withDensity_apply _ hU.measurableSet]
    have hvol : (volume : Measure ℝ) U ≠ 0 := (hU.measure_pos volume hne).ne'
    rw [pos_iff_ne_zero, ne_eq,
      lintegral_eq_zero_iff' (measurable_gaussianPDF m v').aemeasurable.restrict]
    intro hae
    have hzero : ∀ᵐ y ∂(volume.restrict U), False := by
      filter_upwards [hae] with y hy
      exact (gaussianPDF_pos m hv_ne y).ne' hy
    rw [ae_iff] at hzero
    simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hzero
    exact hvol hzero

/-- A path-space measure $R$ on $C([0,1]; E)$ with additive initial-marginal normalisation
$C(\mu_0)$ represents a bridge value functional $J$ on all regular marginals if
$I_R(\mu_0, \mu_1) < \infty$ and $J(\mu_0, \mu_1) = I_R(\mu_0, \mu_1) + C(\mu_0)$
(`letter.tex:375,563`). -/
def RepresentsBridgeKL {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [MeasurableSpace C(I, E)] (R : Measure C(I, E))
    (C : Measure E → ℝ) (J : Measure E → Measure E → ℝ) : Prop :=
  ∀ μ₀ μ₁ : Measure E, IsRegularMarginal μ₀ → IsRegularMarginal μ₁ →
    pathKLInf R μ₀ μ₁ ≠ ∞ ∧ J μ₀ μ₁ = (pathKLInf R μ₀ μ₁).toReal + C μ₀

/-- Definitional equality for `RepresentsBridgeKL`. -/
lemma representsBridgeKL_def {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [MeasurableSpace C(I, E)] (R : Measure C(I, E))
    (C : Measure E → ℝ) (J : Measure E → Measure E → ℝ) :
    RepresentsBridgeKL R C J =
      (∀ μ₀ μ₁ : Measure E, IsRegularMarginal μ₀ → IsRegularMarginal μ₁ →
        pathKLInf R μ₀ μ₁ ≠ ∞ ∧ J μ₀ μ₁ = (pathKLInf R μ₀ μ₁).toReal + C μ₀) := by rfl

/-- A bridge-value functional $J$ agrees with the scalar Brownian Gaussian bridge value
$J_\theta(\mathcal{N}(0, \varepsilon) \to \mathcal{N}(m, s^2))$ of Section IV-B and Section V on
all non-degenerate Gaussian pairs. -/
def AgreesWithBrownianGaussianValue (θ : ℝ) (J : Measure ℝ → Measure ℝ → ℝ) : Prop :=
  ∀ (ε : ℝ) (hε : 0 < ε) (m sSq : ℝ) (hsSq : 0 < sSq),
    J (gaussianReal 0 (⟨ε, hε.le⟩ : ℝ≥0)) (gaussianReal m (⟨sSq, hsSq.le⟩ : ℝ≥0)) =
      brownianGaussianBridgeValue θ ε m sSq

/-- Definitional equality for `AgreesWithBrownianGaussianValue`. -/
lemma agreesWithBrownianGaussianValue_def (θ : ℝ) (J : Measure ℝ → Measure ℝ → ℝ) :
    AgreesWithBrownianGaussianValue θ J =
      (∀ (ε : ℝ) (hε : 0 < ε) (m sSq : ℝ) (hsSq : 0 < sSq),
        J (gaussianReal 0 (⟨ε, hε.le⟩ : ℝ≥0)) (gaussianReal m (⟨sSq, hsSq.le⟩ : ℝ≥0)) =
          brownianGaussianBridgeValue θ ε m sSq) := by rfl

/-- Non-vacuity of `AgreesWithBrownianGaussianValue`: the moment-evaluated functional recovers
`brownianGaussianBridgeValue θ` on every non-degenerate Gaussian pair. -/
theorem exists_agreesWithBrownianGaussianValue (θ : ℝ) :
    ∃ J : Measure ℝ → Measure ℝ → ℝ, AgreesWithBrownianGaussianValue θ J := by
  refine ⟨fun μ₀ μ₁ ↦ brownianGaussianBridgeValue θ
    (∫ x : ℝ, x ^ 2 ∂μ₀) (∫ x : ℝ, x ∂μ₁) (∫ x : ℝ, (x - ∫ y : ℝ, y ∂μ₁) ^ 2 ∂μ₁), ?_⟩
  rw [agreesWithBrownianGaussianValue_def]
  intro ε hε m sSq hsSq
  let vε : ℝ≥0 := ⟨ε, hε.le⟩
  let vs : ℝ≥0 := ⟨sSq, hsSq.le⟩
  have hvε : (vε : ℝ) = ε := rfl
  have hvs : (vs : ℝ) = sSq := rfl
  have h0 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 vε) = ε := by
    simpa [hvε] using TauCeti.Probability.integral_sq_gaussianReal (0 : ℝ) vε
  have hm : ∫ x : ℝ, x ∂(gaussianReal m vs) = m :=
    integral_id_gaussianReal (μ := m) (v := vs)
  have hs : ∫ x : ℝ, (x - m) ^ 2 ∂(gaussianReal m vs) = sSq := by
    simpa [hvs] using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m vs 1
  change brownianGaussianBridgeValue θ
    (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 vε)) (∫ x : ℝ, x ∂(gaussianReal m vs))
    (∫ x : ℝ, (x - ∫ y : ℝ, y ∂(gaussianReal m vs)) ^ 2 ∂(gaussianReal m vs)) = _
  rw [h0, hm, hs]

/-! ### Section 2: Point-mass KL reduction and Proposition 2 -/

private lemma quadratic_log_bound_of_twoSidedGaussian {c Λ : ℝ} (hc : 0 < c) (hΛ : 0 < Λ)
    {m₀_0 : ℝ} {ρ : ℝ → ℝ}
    (hbounds : ∀ y : ℝ,
      c⁻¹ * Real.exp (-Λ * ‖y - m₀_0‖ ^ 2) ≤ ρ y ∧
        ρ y ≤ c * Real.exp (-Λ⁻¹ * ‖y - m₀_0‖ ^ 2)) :
    (∀ y, 0 < ρ y) ∧ ∃ A B : ℝ, ∀ y : ℝ, |Real.log (ρ y)| ≤ A + B * y ^ 2 := by
  have hpos : ∀ y, 0 < ρ y := fun y ↦
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hc) (Real.exp_pos _)) (hbounds y).1
  refine ⟨hpos, |Real.log c| + 2 * (Λ + Λ⁻¹) * m₀_0 ^ 2, 2 * (Λ + Λ⁻¹), fun y ↦ ?_⟩
  have hnorm : ‖y - m₀_0‖ ^ 2 = (y - m₀_0) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  have hsq : (y - m₀_0) ^ 2 ≤ 2 * y ^ 2 + 2 * m₀_0 ^ 2 := by
    nlinarith [sq_nonneg (y + m₀_0)]
  have hlo : -Real.log c - Λ * (y - m₀_0) ^ 2 ≤ Real.log (ρ y) := by
    have h1 := Real.log_le_log (mul_pos (inv_pos.mpr hc) (Real.exp_pos _)) (hbounds y).1
    rw [Real.log_mul (inv_ne_zero hc.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
      hnorm] at h1
    linarith
  have hhi : Real.log (ρ y) ≤ Real.log c - Λ⁻¹ * (y - m₀_0) ^ 2 := by
    have h1 := Real.log_le_log (hpos y) (hbounds y).2
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, hnorm] at h1
    linarith
  have hΛinv : 0 < Λ⁻¹ := inv_pos.mpr hΛ
  rw [abs_le]
  constructor
  · have : Real.log c ≤ |Real.log c| := le_abs_self _
    nlinarith [sq_nonneg (y - m₀_0), sq_nonneg y, sq_nonneg m₀_0]
  · have : Real.log c ≤ |Real.log c| := le_abs_self _
    nlinarith [sq_nonneg (y - m₀_0), sq_nonneg y, sq_nonneg m₀_0]

/-- **Step 1 of Propositions 2 and 3 (`\eqref{eq:kl-form}`, `letter.tex:532-543,569-580`)**:
If an endpoint-regular reference $R$ (with transition kernel $r$) represents $J$ up to an additive
$\mu_0$-dependent normalisation $C(\mu_0)$ and $J$ agrees with the Brownian Gaussian bridge value
for $\theta \in [0, 1)$, then the pinned terminal density $\rho_0(dy) = r(0, y)\,dy$ satisfies
$v_\theta(m, s^2) = \mathrm{KL}(\mathcal{N}(m, s^2) \| \rho_0) -
\mathrm{KL}(\mathcal{N}(0, 1) \| \rho_0)$ for every $m \in \mathbb{R}$ and $s^2 > 0$. -/
theorem point_mass_kl_diff_eq_of_representsBridgeKL
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
    ∀ {R : Measure C(I, ℝ)} [IsProbabilityMeasure R]
      {r : ℝ → ℝ → ℝ} {m₀ : ℝ → ℝ} {c Λ A B : ℝ}, 0 < c → 0 < Λ →
      Continuous (fun p : ℝ × ℝ ↦ r p.1 p.2) →
      (∀ x, ‖m₀ x‖ ≤ A + B * ‖x‖) →
      (∀ x y, c⁻¹ * Real.exp (-Λ * ‖y - m₀ x‖ ^ 2) ≤ r x y ∧
        r x y ≤ c * Real.exp (-Λ⁻¹ * ‖y - m₀ x‖ ^ 2)) →
      (∀ x, ∫⁻ y, ENNReal.ofReal (r x y) ∂volume = 1) →
      (R.map evalEndpoints =
        ((R.map evalZero).prod (volume : Measure ℝ)).withDensity
          (fun p ↦ ENNReal.ofReal (r p.1 p.2))) →
      ∀ {C : Measure ℝ → ℝ} {J : Measure ℝ → Measure ℝ → ℝ},
        RepresentsBridgeKL R C J → AgreesWithBrownianGaussianValue θ J →
        ∀ (m : ℝ) {sSq : ℝ} (hsSq : 0 < sSq),
          let ρ₀ := (volume : Measure ℝ).withDensity (fun y ↦ ENNReal.ofReal (r 0 y))
          pmValue θ m sSq =
            (klDiv (gaussianReal m (⟨sSq, hsSq.le⟩ : ℝ≥0)) ρ₀).toReal -
              (klDiv (gaussianReal 0 1) ρ₀).toReal := by
  intro _
  have : BorelSpace C(I, ℝ) := ⟨rfl⟩
  intro R hR_prob r m₀ c Λ A B hc hΛ hr_cont hm₀_lin hr_bounds hr_int hR_end C J hrep hagree
    m sSq hsSq ρ₀
  let vs : ℝ≥0 := ⟨sSq, hsSq.le⟩
  change pmValue θ m sSq =
    (klDiv (gaussianReal m vs) ρ₀).toReal - (klDiv (gaussianReal 0 1) ρ₀).toReal
  have h1_nn : (⟨1, zero_lt_one.le⟩ : ℝ≥0) = 1 := rfl
  have hρ_cont : Continuous (fun y : ℝ ↦ r 0 y) :=
    hr_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨hρ_pos, hρ_quad⟩ := quadratic_log_bound_of_twoSidedGaussian hc hΛ (hr_bounds 0)
  have hkl_target : klDiv (gaussianReal m vs) ρ₀ ≠ ∞ :=
    (klDiv_gaussianReal_withDensity_eq m hsSq hρ_pos hρ_cont (hr_int 0) hρ_quad).1
  have hkl_std : klDiv (gaussianReal 0 1) ρ₀ ≠ ∞ := by
    have h := (klDiv_gaussianReal_withDensity_eq 0 zero_lt_one hρ_pos hρ_cont
      (hr_int 0) hρ_quad).1
    exact h1_nn ▸ h
  let μ₀ : ℝ → Measure ℝ := fun ε ↦ gaussianReal 0 (Real.toNNReal ε)
  have hμ₀_prob : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsProbabilityMeasure (μ₀ ε) :=
    Filter.Eventually.of_forall fun _ ↦ inferInstance
  have hμ₀_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) (μ₀ ε) :=
    Filter.Eventually.of_forall fun ε ↦ integrable_sq_gaussianReal 0 (Real.toNNReal ε)
  have hμ₀_sq : Tendsto (fun ε ↦ ∫ x : ℝ, ‖x‖ ^ 2 ∂(μ₀ ε)) (𝓝[>] 0) (𝓝 0) := by
    refine (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [id_eq, μ₀, integral_sq_gaussianReal_zero, Real.coe_toNNReal ε hε.le]
  have hμ₀_kl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), klDiv (μ₀ ε) (R.map evalZero) ≠ ∞ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hnn : Real.toNNReal ε = (⟨ε, hε.le⟩ : ℝ≥0) := Real.toNNReal_of_nonneg hε.le
    have hreg0 : IsRegularMarginal (μ₀ ε) := by
      rw [show μ₀ ε = gaussianReal 0 (⟨ε, hε.le⟩ : ℝ≥0) by simp [μ₀, hnn]]
      exact isRegularMarginal_gaussianReal 0 hε
    have hreg1 : IsRegularMarginal (gaussianReal 0 1) :=
      h1_nn ▸ isRegularMarginal_gaussianReal 0 zero_lt_one
    have hfin := (hrep (μ₀ ε) (gaussianReal 0 1) hreg0 hreg1).1
    exact ne_top_of_le_ne_top hfin (klDiv_fst_le_pathKLInf R (μ₀ ε) (gaussianReal 0 1))
  have hrhs : Tendsto
      (fun ε ↦ (pathKLInf R (μ₀ ε) (gaussianReal m vs)).toReal -
        (pathKLInf R (μ₀ ε) (gaussianReal 0 1)).toReal)
      (𝓝[>] 0)
      (𝓝 ((klDiv (gaussianReal m vs) ρ₀).toReal -
        (klDiv (gaussianReal 0 1) ρ₀).toReal)) :=
    lemma_point_mass_limit_sub R hc hΛ hr_cont hm₀_lin hr_bounds hr_int hR_end
      hμ₀_prob hμ₀_kl hμ₀_int hμ₀_sq
      (gaussianReal m vs) (gaussianReal 0 1)
      hkl_target (integrable_sq_gaussianReal m vs)
      hkl_std (integrable_sq_gaussianReal 0 1)
  have hlhs : Tendsto
      (fun ε ↦ brownianGaussianBridgeValue θ ε m sSq - brownianGaussianBridgeValue θ ε 0 1)
      (𝓝[>] 0) (𝓝 (pmValue θ m sSq)) := by
    have h1 := tendsto_brownianGaussianBridgeValue_nhdsGT_zero hθ0 hθ1 m hsSq
    have h2 := tendsto_brownianGaussianBridgeValue_nhdsGT_zero hθ0 hθ1 0 zero_lt_one
    rw [pmValue_zero_one hθ0 hθ1] at h2
    simpa only [sub_zero] using h1.sub h2
  have heq :
      (fun ε ↦ brownianGaussianBridgeValue θ ε m sSq - brownianGaussianBridgeValue θ ε 0 1) =ᶠ[
        𝓝[>] 0]
      (fun ε ↦ (pathKLInf R (μ₀ ε) (gaussianReal m vs)).toReal -
        (pathKLInf R (μ₀ ε) (gaussianReal 0 1)).toReal) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hnn : Real.toNNReal ε = (⟨ε, hε.le⟩ : ℝ≥0) := Real.toNNReal_of_nonneg hε.le
    have hμeq : μ₀ ε = gaussianReal 0 (⟨ε, hε.le⟩ : ℝ≥0) := by simp [μ₀, hnn]
    have hreg0 : IsRegularMarginal (gaussianReal 0 (⟨ε, hε.le⟩ : ℝ≥0)) :=
      isRegularMarginal_gaussianReal 0 hε
    have hreg1 : IsRegularMarginal (gaussianReal m vs) :=
      isRegularMarginal_gaussianReal m hsSq
    have hreg2 : IsRegularMarginal (gaussianReal 0 1) :=
      h1_nn ▸ isRegularMarginal_gaussianReal 0 zero_lt_one
    have hJ1 := (hrep _ _ hreg0 hreg1).2
    have hJ2 := (hrep _ _ hreg0 hreg2).2
    have ha1 := hagree ε hε m sSq hsSq
    have ha2 : J (gaussianReal 0 (⟨ε, hε.le⟩ : ℝ≥0)) (gaussianReal 0 1) =
        brownianGaussianBridgeValue θ ε 0 1 := by
      have h := hagree ε hε 0 1 zero_lt_one
      exact h1_nn ▸ h
    rw [hμeq, ← ha1, ← ha2, hJ1, hJ2]; ring
  exact tendsto_nhds_unique hlhs (hrhs.congr' heq.symm)

/-- **Proposition 2 (`\label{prop:no-uniform}` — No $\theta$-uniform KL dual,
`letter.tex:519-550`)**:
No single endpoint-regular reference $R$ on $C([0,1]; \mathbb{R})$ (in particular, no fixed Markov
reference $P^{h, U}$ with Lipschitz linear-growth drift and bounded potential) represents the
risk-sensitive bridge value for two distinct risk parameters $\theta_1, \theta_2 \in [0, 1)$, even
allowing $\theta$- and $\mu_0$-dependent additive normalisations $C_1(\mu_0), C_2(\mu_0)$. -/
theorem prop_no_uniform_kl_dual
    {θ₁ θ₂ : ℝ} (hθ₁0 : 0 ≤ θ₁) (hθ₁1 : θ₁ < 1)
    (hθ₂0 : 0 ≤ θ₂) (hθ₂1 : θ₂ < 1) (hne : θ₁ ≠ θ₂)
    {J₁ J₂ : Measure ℝ → Measure ℝ → ℝ}
    (hJ₁ : AgreesWithBrownianGaussianValue θ₁ J₁)
    (hJ₂ : AgreesWithBrownianGaussianValue θ₂ J₂) :
    let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
    ¬ ∃ (R : Measure C(I, ℝ)) (C₁ C₂ : Measure ℝ → ℝ),
      IsEndpointRegular R ∧ RepresentsBridgeKL R C₁ J₁ ∧ RepresentsBridgeKL R C₂ J₂ := by
  intro _
  rintro ⟨R, C₁, C₂, hreg, hrep₁, hrep₂⟩
  have : IsProbabilityMeasure R := hreg.isProb
  obtain ⟨r, m₀, c, Λ, A, B, hc, hΛ, _, _, hr_cont, _, hm₀_lin, hr_bounds, hr_int, hR_end⟩ :=
    hreg.exists_kernel
  have hv₁ := point_mass_kl_diff_eq_of_representsBridgeKL hθ₁0 hθ₁1 hc hΛ hr_cont hm₀_lin
    hr_bounds hr_int hR_end hrep₁ hJ₁ 1 zero_lt_one
  have hv₂ := point_mass_kl_diff_eq_of_representsBridgeKL hθ₂0 hθ₂1 hc hΛ hr_cont hm₀_lin
    hr_bounds hr_int hR_end hrep₂ hJ₂ 1 zero_lt_one
  have heq : pmValue θ₁ 1 1 = pmValue θ₂ 1 1 := hv₁.trans hv₂.symm
  rw [pmValue_at_unit_variance hθ₁0 hθ₁1 1, pmValue_at_unit_variance hθ₂0 hθ₂1 1] at heq
  exact hne (by linarith)

/-- **Proposition 2 (marginal-independent constant specialisation, `letter.tex:523-528`)**:
specialisation of `prop_no_uniform_kl_dual` to marginal-independent additive constants
$C_{\theta_1}, C_{\theta_2} \in \mathbb{R}$. -/
theorem prop_no_uniform_kl_dual_const
    {θ₁ θ₂ : ℝ} (hθ₁0 : 0 ≤ θ₁) (hθ₁1 : θ₁ < 1)
    (hθ₂0 : 0 ≤ θ₂) (hθ₂1 : θ₂ < 1) (hne : θ₁ ≠ θ₂)
    {J₁ J₂ : Measure ℝ → Measure ℝ → ℝ}
    (hJ₁ : AgreesWithBrownianGaussianValue θ₁ J₁)
    (hJ₂ : AgreesWithBrownianGaussianValue θ₂ J₂) :
    let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
    ¬ ∃ (R : Measure C(I, ℝ)) (C₁ C₂ : ℝ),
      IsEndpointRegular R ∧
        RepresentsBridgeKL R (fun _ ↦ C₁) J₁ ∧ RepresentsBridgeKL R (fun _ ↦ C₂) J₂ := by
  intro _
  rintro ⟨R, C₁, C₂, hreg, hrep₁, hrep₂⟩
  exact prop_no_uniform_kl_dual hθ₁0 hθ₁1 hθ₂0 hθ₂1 hne hJ₁ hJ₂
    ⟨R, fun _ ↦ C₁, fun _ ↦ C₂, hreg, hrep₁, hrep₂⟩

/-! ### Section 3: Gaussian smoothing and the heat equation (`\eqref{eq:heat}`) -/

/-- One-dimensional Gaussian density kernel
$(2\pi s^2)^{-1/2} \exp(-(y - m)^2 / (2 s^2))$ as a real function of $(m, s^2, y)$. -/
noncomputable def gaussianKernel (m sSq y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * sSq))⁻¹ * Real.exp (-(y - m) ^ 2 / (2 * sSq))

/-- Definitional equality for `gaussianKernel`. -/
lemma gaussianKernel_def (m sSq y : ℝ) :
    gaussianKernel m sSq y =
      (Real.sqrt (2 * Real.pi * sSq))⁻¹ * Real.exp (-(y - m) ^ 2 / (2 * sSq)) := by rfl

/-- Pointwise evaluation of `gaussianKernel`. -/
@[simp] lemma gaussianKernel_apply (m sSq y : ℝ) :
    gaussianKernel m sSq y =
      (Real.sqrt (2 * Real.pi * sSq))⁻¹ * Real.exp (-(y - m) ^ 2 / (2 * sSq)) := by rfl

/-- For $s^2 > 0$, `gaussianKernel` agrees with Mathlib's `gaussianPDFReal`. -/
lemma gaussianKernel_eq_gaussianPDFReal (m : ℝ) {sSq : ℝ} (hsSq : 0 < sSq) (y : ℝ) :
    gaussianKernel m sSq y = gaussianPDFReal m (⟨sSq, hsSq.le⟩ : ℝ≥0) y := by
  let vs : ℝ≥0 := ⟨sSq, hsSq.le⟩
  change gaussianKernel m sSq y = gaussianPDFReal m vs y
  rw [gaussianKernel_apply, gaussianPDFReal_def]
  rfl

/-- Gaussian smoothing of a function $g : \mathbb{R} \to \mathbb{R}$ at mean $m$ and variance
$s^2$: $\mathbb{E}_{Y \sim \mathcal{N}(m, s^2)}[g(Y)] = \int_{\mathbb{R}} \varphi(m, s^2; y)\,
g(y)\,dy$. -/
noncomputable def gaussianSmooth (g : ℝ → ℝ) (m sSq : ℝ) : ℝ :=
  ∫ y : ℝ, gaussianKernel m sSq y * g y

/-- Definitional equality for `gaussianSmooth`. -/
lemma gaussianSmooth_def (g : ℝ → ℝ) (m sSq : ℝ) :
    gaussianSmooth g m sSq = ∫ y : ℝ, gaussianKernel m sSq y * g y := by rfl

/-- For $s^2 > 0$, `gaussianSmooth g m sSq` equals the expectation
$\int_{\mathbb{R}} g(y)\,d\mathcal{N}(m, s^2)(y)$. -/
theorem gaussianSmooth_eq_integral_gaussianReal (g : ℝ → ℝ) (m : ℝ) {sSq : ℝ} (hsSq : 0 < sSq) :
    gaussianSmooth g m sSq = ∫ y : ℝ, g y ∂(gaussianReal m (⟨sSq, hsSq.le⟩ : ℝ≥0)) := by
  let vs : ℝ≥0 := ⟨sSq, hsSq.le⟩
  have hv_ne : vs ≠ 0 := fun h ↦ hsSq.ne' (congrArg Subtype.val h)
  change gaussianSmooth g m sSq = ∫ y : ℝ, g y ∂(gaussianReal m vs)
  rw [gaussianReal_of_var_ne_zero m hv_ne,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF m vs)
      (Filter.Eventually.of_forall fun y ↦ gaussianPDF_lt_top),
    gaussianSmooth_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [gaussianKernel_eq_gaussianPDFReal m hsSq y, gaussianPDF_def,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg m vs y), smul_eq_mul]

private lemma integrable_poly4_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) (C₀ C₁ C₂ : ℝ) :
    Integrable (fun y : ℝ ↦ (C₀ + C₁ * y ^ 2 + C₂ * y ^ 4) * Real.exp (-c * y ^ 2)) := by
  set a : ℝ := c / 4 with ha_def
  have ha : 0 < a := by positivity
  have hdom : Integrable (fun y : ℝ ↦
      (|C₀| + |C₁| * a⁻¹ + |C₂| * a⁻¹ ^ 2) * Real.exp (-(c / 2) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < c / 2)).const_mul _
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
  have hy2_exp : y ^ 2 ≤ a⁻¹ * Real.exp (a * y ^ 2) := by
    have h1 : a * y ^ 2 ≤ Real.exp (a * y ^ 2) := by linarith [Real.add_one_le_exp (a * y ^ 2)]
    calc y ^ 2 = a⁻¹ * (a * y ^ 2) := by field_simp [ha.ne']
      _ ≤ a⁻¹ * Real.exp (a * y ^ 2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha.le)
  have hy4_exp : y ^ 4 ≤ a⁻¹ ^ 2 * Real.exp (2 * a * y ^ 2) := by
    have hsq : (y ^ 2) ^ 2 ≤ (a⁻¹ * Real.exp (a * y ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg y) hy2_exp 2
    have hexp : (Real.exp (a * y ^ 2)) ^ 2 = Real.exp (2 * a * y ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ ≤ (a⁻¹ * Real.exp (a * y ^ 2)) ^ 2 := hsq
      _ = a⁻¹ ^ 2 * Real.exp (2 * a * y ^ 2) := by rw [mul_pow, hexp]
  have he0 : Real.exp (-c * y ^ 2) ≤ Real.exp (-(c / 2) * y ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])
  have he1 : y ^ 2 * Real.exp (-c * y ^ 2) ≤ a⁻¹ * Real.exp (-(c / 2) * y ^ 2) := by
    calc y ^ 2 * Real.exp (-c * y ^ 2)
        ≤ a⁻¹ * Real.exp (a * y ^ 2) * Real.exp (-c * y ^ 2) :=
          mul_le_mul_of_nonneg_right hy2_exp (Real.exp_pos _).le
      _ = a⁻¹ * Real.exp ((a - c) * y ^ 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ a⁻¹ * Real.exp (-(c / 2) * y ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y, ha_def]))
            (inv_nonneg.mpr ha.le)
  have he2 : y ^ 4 * Real.exp (-c * y ^ 2) ≤ a⁻¹ ^ 2 * Real.exp (-(c / 2) * y ^ 2) := by
    calc y ^ 4 * Real.exp (-c * y ^ 2)
        ≤ a⁻¹ ^ 2 * Real.exp (2 * a * y ^ 2) * Real.exp (-c * y ^ 2) :=
          mul_le_mul_of_nonneg_right hy4_exp (Real.exp_pos _).le
      _ = a⁻¹ ^ 2 * Real.exp (-(c / 2) * y ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; rw [ha_def]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have htri : |C₀ + C₁ * y ^ 2 + C₂ * y ^ 4| ≤ |C₀| + |C₁| * y ^ 2 + |C₂| * y ^ 4 := by
    have h1 := abs_add_le (C₀ + C₁ * y ^ 2) (C₂ * y ^ 4)
    have h2 := abs_add_le C₀ (C₁ * y ^ 2)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ y ^ 4)] at h1
    rw [abs_mul, abs_of_nonneg (sq_nonneg y)] at h2
    linarith
  calc |C₀ + C₁ * y ^ 2 + C₂ * y ^ 4| * Real.exp (-c * y ^ 2)
      ≤ (|C₀| + |C₁| * y ^ 2 + |C₂| * y ^ 4) * Real.exp (-c * y ^ 2) :=
        mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
    _ = |C₀| * Real.exp (-c * y ^ 2) + |C₁| * (y ^ 2 * Real.exp (-c * y ^ 2)) +
          |C₂| * (y ^ 4 * Real.exp (-c * y ^ 2)) := by ring
    _ ≤ |C₀| * Real.exp (-(c / 2) * y ^ 2) + |C₁| * (a⁻¹ * Real.exp (-(c / 2) * y ^ 2)) +
          |C₂| * (a⁻¹ ^ 2 * Real.exp (-(c / 2) * y ^ 2)) := by gcongr
    _ = (|C₀| + |C₁| * a⁻¹ + |C₂| * a⁻¹ ^ 2) * Real.exp (-(c / 2) * y ^ 2) := by ring

private lemma gaussianKernel_le_of_box {m₀ s₀ x v : ℝ} (hs₀ : 0 < s₀)
    (hx : |x| ≤ |m₀| + 1) (hv_lo : s₀ / 2 < v) (hv_hi : v < 2 * s₀) (y : ℝ) :
    gaussianKernel x v y ≤
      (Real.sqrt (Real.pi * s₀))⁻¹ * Real.exp ((|m₀| + 1) ^ 2 / (4 * s₀)) *
        Real.exp (-(1 / (8 * s₀)) * y ^ 2) := by
  have hv : 0 < v := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_le : (Real.sqrt (2 * Real.pi * v))⁻¹ ≤ (Real.sqrt (Real.pi * s₀))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by nlinarith))
  have hsq : -(y - x) ^ 2 ≤ -y ^ 2 / 2 + (|m₀| + 1) ^ 2 := by
    have hx2 : x ^ 2 ≤ (|m₀| + 1) ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
    nlinarith [sq_nonneg (y - 2 * x)]
  have hexp_arg : -(y - x) ^ 2 / (2 * v) ≤
      (|m₀| + 1) ^ 2 / (4 * s₀) + -(1 / (8 * s₀)) * y ^ 2 := by
    have h1 : -(y - x) ^ 2 / (2 * v) ≤ -(y - x) ^ 2 / (4 * s₀) := by
      have hdiv : (4 * s₀)⁻¹ ≤ (2 * v)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      have hmul := mul_le_mul_of_nonpos_left hdiv (neg_nonpos.mpr (sq_nonneg (y - x)))
      simpa [div_eq_mul_inv] using hmul
    have h2 : -(y - x) ^ 2 / (4 * s₀) ≤ (-y ^ 2 / 2 + (|m₀| + 1) ^ 2) / (4 * s₀) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    calc -(y - x) ^ 2 / (2 * v)
        ≤ (-y ^ 2 / 2 + (|m₀| + 1) ^ 2) / (4 * s₀) := h1.trans h2
      _ = (|m₀| + 1) ^ 2 / (4 * s₀) + -(1 / (8 * s₀)) * y ^ 2 := by ring
  rw [gaussianKernel_apply]
  calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * v))
      ≤ (Real.sqrt (Real.pi * s₀))⁻¹ *
          Real.exp ((|m₀| + 1) ^ 2 / (4 * s₀) + -(1 / (8 * s₀)) * y ^ 2) :=
        mul_le_mul hsqrt_le (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
    _ = (Real.sqrt (Real.pi * s₀))⁻¹ * Real.exp ((|m₀| + 1) ^ 2 / (4 * s₀)) *
          Real.exp (-(1 / (8 * s₀)) * y ^ 2) := by rw [Real.exp_add, mul_assoc]

private lemma integrable_gaussianDom {m sSq A B C₀ C₁ : ℝ} (hsSq : 0 < sSq) :
    Integrable (fun y : ℝ ↦
      ((Real.sqrt (Real.pi * sSq))⁻¹ * Real.exp ((|m| + 1) ^ 2 / (4 * sSq))) *
        (C₀ * max A 0 + (C₀ * max B 0 + C₁ * max A 0) * y ^ 2 + C₁ * max B 0 * y ^ 4) *
        Real.exp (-(1 / (8 * sSq)) * y ^ 2)) := by
  set K : ℝ := (Real.sqrt (Real.pi * sSq))⁻¹ * Real.exp ((|m| + 1) ^ 2 / (4 * sSq))
  have h := integrable_poly4_mul_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * sSq))
    (K * (C₀ * max A 0)) (K * (C₀ * max B 0 + C₁ * max A 0)) (K * (C₁ * max B 0))
  refine h.congr (Filter.Eventually.of_forall fun y ↦ ?_); ring

private lemma norm_mul_gaussianKernel_mul_le {g : ℝ → ℝ} {A B m sSq x v C₀ C₁ c y : ℝ}
    (hsSq : 0 < sSq) (hg_bound : ∀ u : ℝ, |g u| ≤ A + B * u ^ 2)
    (hx : |x| ≤ |m| + 1) (hv_lo : sSq / 2 < v) (hv_hi : v < 2 * sSq)
    (hc : |c| ≤ C₀ + C₁ * y ^ 2) :
    ‖c * gaussianKernel x v y * g y‖ ≤
      ((Real.sqrt (Real.pi * sSq))⁻¹ * Real.exp ((|m| + 1) ^ 2 / (4 * sSq))) *
        (C₀ * max A 0 + (C₀ * max B 0 + C₁ * max A 0) * y ^ 2 + C₁ * max B 0 * y ^ 4) *
        Real.exp (-(1 / (8 * sSq)) * y ^ 2) := by
  set K : ℝ := (Real.sqrt (Real.pi * sSq))⁻¹ * Real.exp ((|m| + 1) ^ 2 / (4 * sSq))
  have hK : 0 ≤ K := by positivity
  have hA' : 0 ≤ max A 0 := le_max_right A 0
  have hB' : 0 ≤ max B 0 := le_max_right B 0
  have hg' : |g y| ≤ max A 0 + max B 0 * y ^ 2 :=
    (hg_bound y).trans (add_le_add (le_max_left A 0)
      (mul_le_mul_of_nonneg_right (le_max_left B 0) (sq_nonneg y)))
  have hkl := gaussianKernel_le_of_box hsSq hx hv_lo hv_hi y
  have hkn : 0 ≤ gaussianKernel x v y := by rw [gaussianKernel_apply]; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hkn]
  calc |c| * gaussianKernel x v y * |g y|
      ≤ (C₀ + C₁ * y ^ 2) * (K * Real.exp (-(1 / (8 * sSq)) * y ^ 2)) *
          (max A 0 + max B 0 * y ^ 2) := by
        have h1 := mul_le_mul hc hkl hkn (by linarith [abs_nonneg c])
        exact mul_le_mul h1 hg' (abs_nonneg _)
          (mul_nonneg ((abs_nonneg c).trans hc) (by positivity))
    _ = K * (C₀ * max A 0 + (C₀ * max B 0 + C₁ * max A 0) * y ^ 2 + C₁ * max B 0 * y ^ 4) *
          Real.exp (-(1 / (8 * sSq)) * y ^ 2) := by ring

private lemma integrable_gaussianKernel_mul_quad {g : ℝ → ℝ} (hg_meas : Measurable g)
    {A B : ℝ} (hg_bound : ∀ y : ℝ, |g y| ≤ A + B * y ^ 2)
    (m : ℝ) {sSq : ℝ} (hsSq : 0 < sSq) :
    Integrable (fun y : ℝ ↦ gaussianKernel m sSq y * g y) := by
  have hc : Continuous (fun y : ℝ ↦ gaussianKernel m sSq y) := by
    simp only [gaussianKernel_apply]; fun_prop
  refine (integrable_gaussianDom (m := m) (A := A) (B := B) (C₀ := 1) (C₁ := 0) hsSq).mono'
    (hc.measurable.mul hg_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  simpa only [one_mul] using norm_mul_gaussianKernel_mul_le hsSq hg_bound
    (by linarith : |m| ≤ |m| + 1) (by linarith : sSq / 2 < sSq) (by linarith : sSq < 2 * sSq)
    (C₀ := 1) (C₁ := 0) (c := 1) (by simp)

private lemma hasDerivAt_gaussianKernel_var (m : ℝ) {v : ℝ} (hv : 0 < v) (y : ℝ) :
    HasDerivAt (fun s ↦ gaussianKernel m s y)
      (((y - m) ^ 2 / (2 * v ^ 2) - (2 * v)⁻¹) * gaussianKernel m v y) v := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pv : 0 < 2 * Real.pi * v := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (2 * Real.pi * s))⁻¹)
      (-(2 * v)⁻¹ * (Real.sqrt (2 * Real.pi * v))⁻¹) v := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) v := by
      simpa using (hasDerivAt_id v).const_mul (2 * Real.pi)
    have hsq := hlin.sqrt h2pv.ne'
    have hinv := hsq.inv (Real.sqrt_pos.mpr h2pv).ne'
    refine hinv.congr_deriv ?_
    have hsq2 : Real.sqrt (2 * Real.pi * v) ^ 2 = 2 * Real.pi * v := Real.sq_sqrt h2pv.le
    have hsqne : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr h2pv).ne'
    field_simp [hsqne, hpi.ne', hv.ne']
    nlinarith [hsq2]
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(y - m) ^ 2 / (2 * s)))
      ((y - m) ^ 2 / (2 * v ^ 2) * Real.exp (-(y - m) ^ 2 / (2 * v))) v := by
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 v := by
      simpa using (hasDerivAt_id v).const_mul 2
    have hdiv : HasDerivAt (fun s : ℝ ↦ -(y - m) ^ 2 / (2 * s))
        ((0 * (2 * v) - -(y - m) ^ 2 * 2) / (2 * v) ^ 2) v :=
      (hasDerivAt_const v (-(y - m) ^ 2)).div hden (by linarith)
    refine hdiv.exp.congr_deriv ?_
    field_simp [hv.ne']; ring
  have hprod := h1.mul h2
  have hfun : (fun s ↦ gaussianKernel m s y) =
      fun s ↦ (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(y - m) ^ 2 / (2 * s)) := by
    ext s; exact gaussianKernel_apply m s y
  rw [hfun]
  refine hprod.congr_deriv ?_
  rw [gaussianKernel_apply]; ring

private lemma hasDerivAt_gaussianKernel_mean (m : ℝ) {v : ℝ} (hv : 0 < v) (y : ℝ) :
    HasDerivAt (fun x ↦ gaussianKernel x v y)
      ((y - m) / v * gaussianKernel m v y) m := by
  have hsub : HasDerivAt (fun x : ℝ ↦ y - x) (-1) m := by
    simpa using (hasDerivAt_id m).const_sub y
  have harg : HasDerivAt (fun x : ℝ ↦ -(y - x) ^ 2 / (2 * v)) ((y - m) / v) m := by
    have hp := (hsub.pow 2).neg.div_const (2 * v)
    refine hp.congr_deriv ?_; field_simp [hv.ne']; ring
  have hfun : (fun x ↦ gaussianKernel x v y) =
      fun x ↦ (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * v)) := by
    ext x; exact gaussianKernel_apply x v y
  rw [hfun]
  refine (harg.exp.const_mul (Real.sqrt (2 * Real.pi * v))⁻¹).congr_deriv ?_
  rw [gaussianKernel_apply]; ring

private lemma hasDerivAt_gaussianKernel_mean_second (m : ℝ) {v : ℝ} (hv : 0 < v) (y : ℝ) :
    HasDerivAt (fun x ↦ (y - x) / v * gaussianKernel x v y)
      (((y - m) ^ 2 / v ^ 2 - v⁻¹) * gaussianKernel m v y) m := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (y - x) / v) (-v⁻¹) m := by
    have hsub : HasDerivAt (fun x : ℝ ↦ y - x) (-1) m := by
      simpa using (hasDerivAt_id m).const_sub y
    refine (hsub.div_const v).congr_deriv ?_; ring
  refine (hlin.mul (hasDerivAt_gaussianKernel_mean m hv y)).congr_deriv ?_
  field_simp [hv.ne']; ring

/-- **Variance derivative of Gaussian smoothing (`letter.tex:587-593`)**:
for any measurable $g : \mathbb{R} \to \mathbb{R}$ with at most quadratic growth,
$\partial_{s^2} \mathbb{E}_{\mathcal{N}(m, s^2)}[g(Y)] = \int_{\mathbb{R}}
\left(\frac{(y-m)^2}{2 (s^2)^2} - \frac{1}{2 s^2}\right) \varphi(m, s^2; y)\,g(y)\,dy$. -/
theorem hasDerivAt_gaussianSmooth_var {g : ℝ → ℝ} (hg_meas : Measurable g)
    {A B : ℝ} (hg_bound : ∀ y : ℝ, |g y| ≤ A + B * y ^ 2)
    (m : ℝ) {sSq : ℝ} (hsSq : 0 < sSq) :
    HasDerivAt (fun v ↦ gaussianSmooth g m v)
      (∫ y : ℝ, ((y - m) ^ 2 / (2 * sSq ^ 2) - (2 * sSq)⁻¹) *
        gaussianKernel m sSq y * g y) sSq := by
  set M : ℝ := |m| + 1
  set C_p0 : ℝ := 4 * M ^ 2 / sSq ^ 2 + sSq⁻¹
  set C_p1 : ℝ := 4 / sSq ^ 2
  have hs : Ioo (sSq / 2) (2 * sSq) ∈ 𝓝 sSq := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ v : ℝ, Measurable (fun y : ℝ ↦ gaussianKernel m v y * g y) := fun v ↦
    ((continuous_const.mul (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).neg.div_const (2 * v)))).measurable).mul hg_meas
  have hF'_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ ((y - m) ^ 2 / (2 * sSq ^ 2) - (2 * sSq)⁻¹) *
        gaussianKernel m sSq y * g y) volume := by
    have hc : Continuous (fun y : ℝ ↦ ((y - m) ^ 2 / (2 * sSq ^ 2) - (2 * sSq)⁻¹) *
        gaussianKernel m sSq y) := by simp only [gaussianKernel_apply]; fun_prop
    exact (hc.measurable.mul hg_meas).aestronglyMeasurable
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun v y ↦ gaussianKernel m v y * g y)
    (F' := fun v y ↦ ((y - m) ^ 2 / (2 * v ^ 2) - (2 * v)⁻¹) * gaussianKernel m v y * g y)
    hs (Filter.Eventually.of_forall fun v ↦ (hF_meas v).aestronglyMeasurable)
    (integrable_gaussianKernel_mul_quad hg_meas hg_bound m hsSq) hF'_meas
    (Filter.Eventually.of_forall fun y v hv ↦ ?_)
    (integrable_gaussianDom (m := m) (A := A) (B := B) (C₀ := C_p0) (C₁ := C_p1) hsSq)
    (Filter.Eventually.of_forall fun y v hv ↦
      (hasDerivAt_gaussianKernel_var m (by linarith [hv.1]) y).mul_const (g y))
  · exact hres.2
  · have hv_pos : 0 < v := by linarith [hv.1]
    refine norm_mul_gaussianKernel_mul_le hsSq hg_bound (by linarith : |m| ≤ |m| + 1)
      hv.1 hv.2 (C₀ := C_p0) (C₁ := C_p1) ?_
    have htri : |(y - m) ^ 2 / (2 * v ^ 2) - (2 * v)⁻¹| ≤
        (y - m) ^ 2 / (2 * v ^ 2) + (2 * v)⁻¹ :=
      (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    have h1 : (y - m) ^ 2 ≤ 2 * y ^ 2 + 2 * M ^ 2 := by
      have hm2 : m ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs m]; exact pow_le_pow_left₀ (abs_nonneg m) (by linarith : |m| ≤ M) 2
      nlinarith [sq_nonneg (y + m)]
    have h2 : (2 * v ^ 2)⁻¹ ≤ 2 / sSq ^ 2 := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      have : sSq ^ 2 / 4 ≤ v ^ 2 := by nlinarith [hv.1]
      have hinv : (2 / sSq ^ 2)⁻¹ = sSq ^ 2 / 2 := by field_simp [hsSq.ne']
      linarith
    have h3 : (2 * v)⁻¹ ≤ sSq⁻¹ := inv_anti₀ (by positivity) (by linarith [hv.1])
    have h4 : (y - m) ^ 2 / (2 * v ^ 2) ≤ (2 * y ^ 2 + 2 * M ^ 2) * (2 / sSq ^ 2) := by
      rw [div_eq_mul_inv]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have h5 : (2 * y ^ 2 + 2 * M ^ 2) * (2 / sSq ^ 2) + sSq⁻¹ = C_p0 + C_p1 * y ^ 2 := by
      simp only [C_p0, C_p1]; ring
    linarith

/-- **First spatial derivative of Gaussian smoothing (`letter.tex:587-593`)**. -/
theorem hasDerivAt_gaussianSmooth_mean {g : ℝ → ℝ} (hg_meas : Measurable g)
    {A B : ℝ} (hg_bound : ∀ y : ℝ, |g y| ≤ A + B * y ^ 2)
    (m : ℝ) {sSq : ℝ} (hsSq : 0 < sSq) :
    HasDerivAt (fun x ↦ gaussianSmooth g x sSq)
      (∫ y : ℝ, ((y - m) / sSq) * gaussianKernel m sSq y * g y) m := by
  set M : ℝ := |m| + 1
  set C_p0 : ℝ := (1 + 2 * M ^ 2) / sSq
  set C_p1 : ℝ := 2 / sSq
  have hs : Ioo (m - 1) (m + 1) ∈ 𝓝 m := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ x : ℝ, Measurable (fun y : ℝ ↦ gaussianKernel x sSq y * g y) := fun x ↦ by
    have hc : Continuous (fun y : ℝ ↦ gaussianKernel x sSq y) := by
      simp only [gaussianKernel_apply]; fun_prop
    exact hc.measurable.mul hg_meas
  have hF'_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ ((y - m) / sSq) * gaussianKernel m sSq y * g y) volume := by
    have hc : Continuous (fun y : ℝ ↦ ((y - m) / sSq) * gaussianKernel m sSq y) := by
      simp only [gaussianKernel_apply]; fun_prop
    exact (hc.measurable.mul hg_meas).aestronglyMeasurable
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x y ↦ gaussianKernel x sSq y * g y)
    (F' := fun x y ↦ ((y - x) / sSq) * gaussianKernel x sSq y * g y)
    hs (Filter.Eventually.of_forall fun x ↦ (hF_meas x).aestronglyMeasurable)
    (integrable_gaussianKernel_mul_quad hg_meas hg_bound m hsSq) hF'_meas
    (Filter.Eventually.of_forall fun y x hx ↦ ?_)
    (integrable_gaussianDom (m := m) (A := A) (B := B) (C₀ := C_p0) (C₁ := C_p1) hsSq)
    (Filter.Eventually.of_forall fun y x _ ↦
      (hasDerivAt_gaussianKernel_mean x hsSq y).mul_const (g y))
  · exact hres.2
  · have hx_abs : |x| ≤ M := by
      rw [abs_le] at *; constructor <;> linarith [hx.1, hx.2, neg_abs_le m, le_abs_self m]
    refine norm_mul_gaussianKernel_mul_le hsSq hg_bound hx_abs
      (by linarith : sSq / 2 < sSq) (by linarith : sSq < 2 * sSq) (C₀ := C_p0) (C₁ := C_p1) ?_
    rw [abs_div, abs_of_pos hsSq]
    have hx2 : x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    have h1 : |y - x| ≤ 1 + (y - x) ^ 2 := by
      nlinarith [sq_nonneg (|y - x| - 1), sq_abs (y - x)]
    have h2 : (y - x) ^ 2 ≤ 2 * y ^ 2 + 2 * M ^ 2 := by nlinarith [sq_nonneg (y + x)]
    have h3 : (1 + 2 * y ^ 2 + 2 * M ^ 2) / sSq = C_p0 + C_p1 * y ^ 2 := by
      simp only [C_p0, C_p1]; ring
    rw [← h3]
    exact div_le_div_of_nonneg_right (by linarith) hsSq.le

/-- **Second spatial derivative of Gaussian smoothing (`letter.tex:587-593`)**. -/
theorem hasDerivAt_gaussianSmooth_mean_second {g : ℝ → ℝ} (hg_meas : Measurable g)
    {A B : ℝ} (hg_bound : ∀ y : ℝ, |g y| ≤ A + B * y ^ 2)
    (m : ℝ) {sSq : ℝ} (hsSq : 0 < sSq) :
    HasDerivAt (fun x ↦ deriv (fun u ↦ gaussianSmooth g u sSq) x)
      (∫ y : ℝ, ((y - m) ^ 2 / sSq ^ 2 - sSq⁻¹) * gaussianKernel m sSq y * g y) m := by
  have hderiv_eq : (fun x ↦ deriv (fun u ↦ gaussianSmooth g u sSq) x) =
      fun x ↦ ∫ y : ℝ, ((y - x) / sSq) * gaussianKernel x sSq y * g y :=
    funext fun x ↦ (hasDerivAt_gaussianSmooth_mean hg_meas hg_bound x hsSq).deriv
  rw [hderiv_eq]
  set M : ℝ := |m| + 1
  set C_p0 : ℝ := 2 * M ^ 2 / sSq ^ 2 + sSq⁻¹
  set C_p1 : ℝ := 2 / sSq ^ 2
  have hs : Ioo (m - 1) (m + 1) ∈ 𝓝 m := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ x : ℝ,
      Measurable (fun y : ℝ ↦ ((y - x) / sSq) * gaussianKernel x sSq y * g y) := fun x ↦ by
    have hc : Continuous (fun y : ℝ ↦ ((y - x) / sSq) * gaussianKernel x sSq y) := by
      simp only [gaussianKernel_apply]; fun_prop
    exact hc.measurable.mul hg_meas
  have hF_int : Integrable (fun y : ℝ ↦ ((y - m) / sSq) * gaussianKernel m sSq y * g y) := by
    set D0 : ℝ := (1 + 2 * M ^ 2) / sSq; set D1 : ℝ := 2 / sSq
    refine (integrable_gaussianDom (m := m) (A := A) (B := B) (C₀ := D0) (C₁ := D1) hsSq).mono'
      (hF_meas m).aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    refine norm_mul_gaussianKernel_mul_le hsSq hg_bound (by linarith : |m| ≤ |m| + 1)
      (by linarith : sSq / 2 < sSq) (by linarith : sSq < 2 * sSq) (C₀ := D0) (C₁ := D1) ?_
    rw [abs_div, abs_of_pos hsSq]
    have hm2 : m ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs m]; exact pow_le_pow_left₀ (abs_nonneg m) (by linarith : |m| ≤ M) 2
    have h1 : |y - m| ≤ 1 + (y - m) ^ 2 := by
      nlinarith [sq_nonneg (|y - m| - 1), sq_abs (y - m)]
    have h2 : (y - m) ^ 2 ≤ 2 * y ^ 2 + 2 * M ^ 2 := by nlinarith [sq_nonneg (y + m)]
    have h3 : (1 + 2 * y ^ 2 + 2 * M ^ 2) / sSq = D0 + D1 * y ^ 2 := by
      simp only [D0, D1]; ring
    rw [← h3]
    exact div_le_div_of_nonneg_right (by linarith) hsSq.le
  have hF'_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ ((y - m) ^ 2 / sSq ^ 2 - sSq⁻¹) * gaussianKernel m sSq y * g y) volume := by
    have hc : Continuous (fun y : ℝ ↦ ((y - m) ^ 2 / sSq ^ 2 - sSq⁻¹) *
        gaussianKernel m sSq y) := by simp only [gaussianKernel_apply]; fun_prop
    exact (hc.measurable.mul hg_meas).aestronglyMeasurable
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x y ↦ ((y - x) / sSq) * gaussianKernel x sSq y * g y)
    (F' := fun x y ↦ ((y - x) ^ 2 / sSq ^ 2 - sSq⁻¹) * gaussianKernel x sSq y * g y)
    hs (Filter.Eventually.of_forall fun x ↦ (hF_meas x).aestronglyMeasurable)
    hF_int hF'_meas
    (Filter.Eventually.of_forall fun y x hx ↦ ?_)
    (integrable_gaussianDom (m := m) (A := A) (B := B) (C₀ := C_p0) (C₁ := C_p1) hsSq)
    (Filter.Eventually.of_forall fun y x _ ↦
      (hasDerivAt_gaussianKernel_mean_second x hsSq y).mul_const (g y))
  · exact hres.2
  · have hx_abs : |x| ≤ M := by
      rw [abs_le] at *; constructor <;> linarith [hx.1, hx.2, neg_abs_le m, le_abs_self m]
    refine norm_mul_gaussianKernel_mul_le hsSq hg_bound hx_abs
      (by linarith : sSq / 2 < sSq) (by linarith : sSq < 2 * sSq) (C₀ := C_p0) (C₁ := C_p1) ?_
    have htri : |(y - x) ^ 2 / sSq ^ 2 - sSq⁻¹| ≤ (y - x) ^ 2 / sSq ^ 2 + sSq⁻¹ :=
      (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    have hx2 : x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
    have h1 : (y - x) ^ 2 ≤ 2 * y ^ 2 + 2 * M ^ 2 := by nlinarith [sq_nonneg (y + x)]
    have h2 : (y - x) ^ 2 / sSq ^ 2 ≤ (2 * y ^ 2 + 2 * M ^ 2) / sSq ^ 2 :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : (2 * y ^ 2 + 2 * M ^ 2) / sSq ^ 2 + sSq⁻¹ = C_p0 + C_p1 * y ^ 2 := by
      simp only [C_p0, C_p1]; ring
    linarith

/-- **Gaussian smoothing heat equation (`\eqref{eq:heat}`, `letter.tex:587-593`)**:
for any measurable function $g : \mathbb{R} \to \mathbb{R}$ with at most quadratic growth, its
Gaussian smoothing $u(m, s^2) = \mathbb{E}_{Y \sim \mathcal{N}(m, s^2)}[g(Y)]$ obeys
$\partial_{s^2} u(m, s^2) = \frac{1}{2} \partial_m^2 u(m, s^2)$ for all $m \in \mathbb{R}$ and
$s^2 > 0$. -/
theorem gaussianSmooth_satisfies_heat_eq {g : ℝ → ℝ} (hg_meas : Measurable g)
    {A B : ℝ} (hg_bound : ∀ y : ℝ, |g y| ≤ A + B * y ^ 2)
    (m : ℝ) {sSq : ℝ} (hsSq : 0 < sSq) :
    deriv (fun v ↦ gaussianSmooth g m v) sSq =
      2⁻¹ * iteratedDeriv 2 (fun x ↦ gaussianSmooth g x sSq) m := by
  have hv := (hasDerivAt_gaussianSmooth_var hg_meas hg_bound m hsSq).deriv
  have hm2 : iteratedDeriv 2 (fun x ↦ gaussianSmooth g x sSq) m =
      ∫ y : ℝ, ((y - m) ^ 2 / sSq ^ 2 - sSq⁻¹) * gaussianKernel m sSq y * g y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_gaussianSmooth_mean_second hg_meas hg_bound m hsSq).deriv
  rw [hv, hm2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  ring

/-! ### Section 4: Deconvolution test function, $\theta / 2$ defect, and Proposition 3 -/

/-- Deconvolution test function
$L_\theta(m, s^2) := -v_\theta(m, s^2) - \frac{1}{2}\log(2\pi s^2) - \frac{1}{2}$
(`letter.tex:585`). -/
noncomputable def deconvolutionFunc (θ m sSq : ℝ) : ℝ :=
  -pmValue θ m sSq - 2⁻¹ * Real.log (2 * Real.pi * sSq) - 2⁻¹

/-- Definitional equality for `deconvolutionFunc`. -/
lemma deconvolutionFunc_def (θ m sSq : ℝ) :
    deconvolutionFunc θ m sSq =
      -pmValue θ m sSq - 2⁻¹ * Real.log (2 * Real.pi * sSq) - 2⁻¹ := by rfl

/-- Pointwise evaluation of `deconvolutionFunc`. -/
@[simp] lemma deconvolutionFunc_apply (θ m sSq : ℝ) :
    deconvolutionFunc θ m sSq =
      -pmValue θ m sSq - 2⁻¹ * Real.log (2 * Real.pi * sSq) - 2⁻¹ := by rfl

/-- At unit variance $s^2 = 1$, $L_\theta(m, 1) = -\frac{1+\theta}{2} m^2 -
\frac{1}{2}\log(2\pi) - \frac{1}{2}$ (`letter.tex:595-597`). -/
theorem deconvolutionFunc_at_unit_variance {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (m : ℝ) :
    deconvolutionFunc θ m 1 = -(1 + θ) / 2 * m ^ 2 - 2⁻¹ * Real.log (2 * Real.pi) - 2⁻¹ := by
  rw [deconvolutionFunc_apply, pmValue_at_unit_variance hθ0 hθ1 m, mul_one]; ring

/-- Second $m$-derivative of $L_\theta(m, 1)$ equals $-(1 + \theta)$ (`letter.tex:596-597`). -/
theorem iteratedDeriv_two_deconvolutionFunc_mean_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (m : ℝ) :
    iteratedDeriv 2 (fun u ↦ deconvolutionFunc θ u 1) m = -(1 + θ) := by
  have hfun : (fun u ↦ deconvolutionFunc θ u 1) =
      fun u ↦ -(1 + θ) / 2 * u ^ 2 - 2⁻¹ * Real.log (2 * Real.pi) - 2⁻¹ :=
    funext (deconvolutionFunc_at_unit_variance hθ0 hθ1)
  have hd1 : ∀ u : ℝ, deriv (fun x ↦ deconvolutionFunc θ x 1) u = -(1 + θ) * u := fun u ↦ by
    rw [hfun]
    have h : HasDerivAt
        (fun x : ℝ ↦ -(1 + θ) / 2 * x ^ 2 - 2⁻¹ * Real.log (2 * Real.pi) - 2⁻¹)
        (-(1 + θ) * u) u := by
      have hsq := ((hasDerivAt_pow 2 u).const_mul (-(1 + θ) / 2)).sub_const
        (2⁻¹ * Real.log (2 * Real.pi)) |>.sub_const (2⁻¹ : ℝ)
      refine hsq.congr_deriv ?_; ring
    exact h.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]
  simp

/-- Variance derivative of $L_\theta(0, s^2)$ at $s^2 = 1$ equals $-1/2$
(`letter.tex:598-603`). -/
theorem hasDerivAt_deconvolutionFunc_var_zero_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    HasDerivAt (fun sSq ↦ deconvolutionFunc θ 0 sSq) (-2⁻¹) 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hv := (hasDerivAt_pmValue_zero_one hθ0 hθ1).neg
  have hlog : HasDerivAt (fun sSq : ℝ ↦ 2⁻¹ * Real.log (2 * Real.pi * sSq)) (2⁻¹) 1 := by
    have hlin : HasDerivAt (fun sSq : ℝ ↦ 2 * Real.pi * sSq) (2 * Real.pi) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul (2 * Real.pi)
    refine ((hlin.log (by positivity)).const_mul (2⁻¹ : ℝ)).congr_deriv ?_
    field_simp [hpi.ne']
  have hsub := (hv.sub hlog).sub_const (2⁻¹ : ℝ)
  have hfun : (fun sSq ↦ deconvolutionFunc θ 0 sSq) =
      fun sSq ↦ -pmValue θ 0 sSq - 2⁻¹ * Real.log (2 * Real.pi * sSq) - 2⁻¹ := by
    ext sSq; exact deconvolutionFunc_apply θ 0 sSq
  rw [hfun]
  refine hsub.congr_deriv ?_; ring

/-- **Explicit $\theta / 2$ heat-equation defect (`letter.tex:603-608`)**:
at $(m, s^2) = (0, 1)$,
$\partial_{s^2} L_\theta(0, 1) - \frac{1}{2} \partial_m^2 L_\theta(0, 1) = \frac{\theta}{2}$. -/
theorem deconvolutionFunc_heat_defect_zero_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    deriv (fun sSq ↦ deconvolutionFunc θ 0 sSq) 1 -
      2⁻¹ * iteratedDeriv 2 (fun m ↦ deconvolutionFunc θ m 1) 0 = θ / 2 := by
  rw [(hasDerivAt_deconvolutionFunc_var_zero_one hθ0 hθ1).deriv,
    iteratedDeriv_two_deconvolutionFunc_mean_one hθ0 hθ1 0]
  ring

/-- Sanity check at $\theta = 0$ (`letter.tex:607-608`): the heat-equation defect vanishes. -/
theorem deconvolutionFunc_heat_defect_zero_one_at_zero :
    deriv (fun sSq ↦ deconvolutionFunc 0 0 sSq) 1 -
      2⁻¹ * iteratedDeriv 2 (fun m ↦ deconvolutionFunc 0 m 1) 0 = 0 := by
  simpa using deconvolutionFunc_heat_defect_zero_one le_rfl zero_lt_one

/-- **Density-level deconvolution obstruction (`letter.tex:576-606`)**:
for every $\theta \in (0, 1)$, there is no positive continuous probability density $\rho$ on
$\mathbb{R}$ with at most quadratic $|\log \rho|$ and no constant $c_0 \in \mathbb{R}$ such that
$v_\theta(m, s^2) = \mathrm{KL}(\mathcal{N}(m, s^2) \| \rho) + c_0$ for all $m \in \mathbb{R}$ and
$s^2 > 0$. -/
theorem not_exists_density_kl_form {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ¬ ∃ (ρ : ℝ → ℝ) (c₀ : ℝ),
      (∀ y, 0 < ρ y) ∧ Continuous ρ ∧ (∫⁻ y, ENNReal.ofReal (ρ y) ∂volume = 1) ∧
      (∃ A B : ℝ, ∀ y : ℝ, |Real.log (ρ y)| ≤ A + B * y ^ 2) ∧
      ∀ (m : ℝ) (sSq : ℝ) (hsSq : 0 < sSq),
        pmValue θ m sSq =
          (klDiv (gaussianReal m (⟨sSq, hsSq.le⟩ : ℝ≥0))
            ((volume : Measure ℝ).withDensity (fun y ↦ ENNReal.ofReal (ρ y)))).toReal + c₀ := by
  rintro ⟨ρ, c₀, hρ_pos, hρ_cont, hρ_int, ⟨A, B, hρ_quad⟩, hkl_eq⟩
  have hL_eq : ∀ (m : ℝ) {sSq : ℝ}, 0 < sSq →
      deconvolutionFunc θ m sSq = gaussianSmooth (fun y ↦ Real.log (ρ y)) m sSq - c₀ :=
    fun m sSq hsSq ↦ by
      have hkl := (klDiv_gaussianReal_withDensity_eq m hsSq hρ_pos hρ_cont hρ_int
        ⟨A, B, hρ_quad⟩).2
      rw [deconvolutionFunc_apply, hkl_eq m sSq hsSq, hkl,
        gaussianSmooth_eq_integral_gaussianReal (fun y ↦ Real.log (ρ y)) m hsSq]
      ring
  have hlog_meas : Measurable (fun y : ℝ ↦ Real.log (ρ y)) := hρ_cont.measurable.log
  have hvar_eq : deriv (fun sSq ↦ deconvolutionFunc θ 0 sSq) 1 =
      deriv (fun sSq ↦ gaussianSmooth (fun y ↦ Real.log (ρ y)) 0 sSq) 1 := by
    have hev : (fun sSq ↦ deconvolutionFunc θ 0 sSq) =ᶠ[𝓝 (1 : ℝ)]
        fun sSq ↦ gaussianSmooth (fun y ↦ Real.log (ρ y)) 0 sSq - c₀ := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with sSq hsSq
      exact hL_eq 0 hsSq
    rw [hev.deriv_eq]
    exact ((hasDerivAt_gaussianSmooth_var hlog_meas hρ_quad 0 zero_lt_one).sub_const c₀).deriv.trans
      (hasDerivAt_gaussianSmooth_var hlog_meas hρ_quad 0 zero_lt_one).deriv.symm
  have hmean_eq : iteratedDeriv 2 (fun m ↦ deconvolutionFunc θ m 1) 0 =
      iteratedDeriv 2 (fun m ↦ gaussianSmooth (fun y ↦ Real.log (ρ y)) m 1) 0 := by
    have hfun : (fun m ↦ deconvolutionFunc θ m 1) =
        fun m ↦ gaussianSmooth (fun y ↦ Real.log (ρ y)) m 1 - c₀ :=
      funext fun m ↦ hL_eq m zero_lt_one
    rw [hfun, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun m ↦ gaussianSmooth (fun y ↦ Real.log (ρ y)) m 1 - c₀) =
        deriv (fun m ↦ gaussianSmooth (fun y ↦ Real.log (ρ y)) m 1) :=
      funext fun m ↦
        ((hasDerivAt_gaussianSmooth_mean hlog_meas hρ_quad m zero_lt_one).sub_const c₀).deriv.trans
          (hasDerivAt_gaussianSmooth_mean hlog_meas hρ_quad m zero_lt_one).deriv.symm
    rw [hd1]
  have hheat := gaussianSmooth_satisfies_heat_eq hlog_meas hρ_quad 0 zero_lt_one
  have hdefect := deconvolutionFunc_heat_defect_zero_one hθ0.le hθ1
  rw [hvar_eq, hmean_eq, hheat, sub_self] at hdefect
  linarith

/-- **Proposition 3 (`\label{prop:no-kl}` — No endpoint-regular reference,
`letter.tex:558-609`)**:
In the scalar Brownian setting ($d = 1$, $f \equiv 0$, $\kappa = 1$, $V \equiv 0$) with
$\theta \in (0, 1)$, there exists no endpoint-regular probability measure $R_\theta$ on
$C([0,1]; \mathbb{R})$ and no map $\mu_0 \mapsto C(\mu_0)$ such that
$J_\theta(\mu_0 \to \mu_1) = \inf_{Q : Q_0 = \mu_0,\, Q_1 = \mu_1} \mathrm{KL}(Q \| R_\theta) +
C(\mu_0)$ for all absolutely continuous marginals $\mu_0, \mu_1$ with full support and finite
second moment. -/
theorem prop_no_endpoint_regular_reference
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {J : Measure ℝ → Measure ℝ → ℝ}
    (hJ : AgreesWithBrownianGaussianValue θ J) :
    let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
    ¬ ∃ (R : Measure C(I, ℝ)) (C : Measure ℝ → ℝ),
      IsEndpointRegular R ∧ RepresentsBridgeKL R C J := by
  intro _
  have : BorelSpace C(I, ℝ) := ⟨rfl⟩
  rintro ⟨R, C, hreg, hrep⟩
  have : IsProbabilityMeasure R := hreg.isProb
  obtain ⟨r, m₀, c, Λ, A, B, hc, hΛ, _, _, hr_cont, _, hm₀_lin, hr_bounds, hr_int, hR_end⟩ :=
    hreg.exists_kernel
  have hρ_cont : Continuous (fun y : ℝ ↦ r 0 y) :=
    hr_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨hρ_pos, hρ_quad⟩ := quadratic_log_bound_of_twoSidedGaussian hc hΛ (hr_bounds 0)
  let ρ₀ : Measure ℝ := (volume : Measure ℝ).withDensity (fun y ↦ ENNReal.ofReal (r 0 y))
  refine not_exists_density_kl_form hθ0 hθ1
    ⟨fun y ↦ r 0 y, -(klDiv (gaussianReal 0 1) ρ₀).toReal, hρ_pos, hρ_cont, hr_int 0, hρ_quad,
      fun m sSq hsSq ↦ ?_⟩
  have hdiff := point_mass_kl_diff_eq_of_representsBridgeKL hθ0.le hθ1 hc hΛ hr_cont hm₀_lin
    hr_bounds hr_int hR_end hrep hJ m hsSq
  linarith

/-! ### Section 5: Theorem 1 — Flagship No KL Dual Theorem -/

/-- **Theorem 1 (`\label{thm:flagship}` — No KL dual, `letter.tex:357-383`)**:
For any risk parameter $\theta \in (0, 1)$, the fixed-point risk-sensitive Schrödinger bridge
value $J_\theta$ admits no genuine KL-projection representation:
1. **(Circularity, Lemma 1 `\label{lem:match}`)**: for any problem data $(f, \kappa, V)$, terminal
   cost $\lambda$, and Markov reference $(h, U)$ with unique classical HJB solutions,
   $S_0^{h, U} = S_\theta$ if and only if $U$ satisfies the solution-dependent matching condition
   `\eqref{eq:match}`; when $h = f$, this forces $U = V_{\mathrm{eff}}$ and equal optimal drifts;
2. **(No $\theta$-uniform reference, Proposition 2 `\label{prop:no-uniform}`)**: no single
   endpoint-regular reference $R$ represents the bridge value for two distinct risk parameters
   $\theta_1, \theta_2 \in [0, 1)$;
3. **(No fixed reference at all, Proposition 3 `\label{prop:no-kl}`)**: no endpoint-regular
   probability measure $R_\theta$ on $C([0,1]; \mathbb{R})$ and additive normalisation
   $C(\mu_0)$ represents $J_\theta$ on all absolutely continuous marginals with full support and
   finite second moment. -/
theorem thm_no_kl_dual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : BridgeProblemData E) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
    (∀ (lam : E → ℝ) (h : ℝ → E → E) (U : ℝ → E → ℝ) (S₀ S_θ : ℝ → E → ℝ),
      SolvesStandardHJB ⟨h, D.diffusivity, U⟩ lam S₀ →
      SolvesRiskSensitiveHJB D θ lam S_θ →
      (∀ S₁ S₂, SolvesStandardHJB ⟨h, D.diffusivity, U⟩ lam S₁ →
        SolvesStandardHJB ⟨h, D.diffusivity, U⟩ lam S₂ → S₁ = S₂) →
      (S₀ = S_θ ↔ ∀ t x, U t x = matchingPotential D θ h S_θ t x)) ∧
    (∀ (S_θ : ℝ → E → ℝ) (t : ℝ) (x : E), DifferentiableAt ℝ (S_θ t) x →
      matchingPotential D θ D.drift S_θ t x =
        effectivePotential D θ (coleHopfTransform θ S_θ) t x ∧
      D.drift t x - D.diffusivity t • spatialGrad S_θ t x =
        D.drift t x + optimalFeedbackControl D θ (coleHopfTransform θ S_θ) t x) ∧
    (∀ (θ₁ θ₂ : ℝ), 0 ≤ θ₁ → θ₁ < 1 → 0 ≤ θ₂ → θ₂ < 1 → θ₁ ≠ θ₂ →
      ∀ (J₁ J₂ : Measure ℝ → Measure ℝ → ℝ),
        AgreesWithBrownianGaussianValue θ₁ J₁ → AgreesWithBrownianGaussianValue θ₂ J₂ →
        ¬ ∃ (R : Measure C(I, ℝ)) (C₁ C₂ : Measure ℝ → ℝ),
          IsEndpointRegular R ∧ RepresentsBridgeKL R C₁ J₁ ∧ RepresentsBridgeKL R C₂ J₂) ∧
    (∀ (J : Measure ℝ → Measure ℝ → ℝ), AgreesWithBrownianGaussianValue θ J →
      ¬ ∃ (R : Measure C(I, ℝ)) (C : Measure ℝ → ℝ),
        IsEndpointRegular R ∧ RepresentsBridgeKL R C J) :=
  let _ : MeasurableSpace C(I, ℝ) := borel C(I, ℝ)
  ⟨fun lam h U _ _ hS₀ hS_θ huniq ↦
      lemma_matching_condition_iff_eq D θ lam h U hS₀ hS_θ huniq,
    fun _ _ _ hS ↦
      ⟨matchingPotential_self_drift_eq_effectivePotential D hθ1 hS,
       referenceOptimalTotalDrift_eq_riskSensitiveTotalDrift D hθ1 hS⟩,
    fun _ _ h10 h11 h20 h21 hne _ _ hJ₁ hJ₂ ↦
      prop_no_uniform_kl_dual h10 h11 h20 h21 hne hJ₁ hJ₂,
    fun _ hJ ↦ prop_no_endpoint_regular_reference hθ0 hθ1 hJ⟩

end Papers.arxiv_2609_27250
