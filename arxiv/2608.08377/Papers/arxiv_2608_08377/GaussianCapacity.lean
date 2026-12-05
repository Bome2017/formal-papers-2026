module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brieuc Le roux Tardif, "Price Information
   Is Not Enough: Ordering and Decision Rules in Storage Bidding", arXiv:2608.08377 (v1),
   https://arxiv.org/abs/2608.08377. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.HeteroscedasticAWGN
public import PaperLib.Statistics.Bayesian.DiagonalGaussianPosterior
public import Papers.arxiv_2608_08377.InformationBound

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.Probability.Distributions.Gaussian.Concentration

/-!
# Isotropic AWGN Signals, Gaussian Capacity Ceiling, and Working-Model Shrinkage

This module formalizes Sections V.B–V.C and the Gaussian-capacity falsification specializations of
Section VI.H of Brieuc Le Roux-Tardif, *Price Information Is Not Enough:
Ordering and Decision Rules in Storage Bidding* (`arXiv:2608.08377v1`), verified under standard
Lean axioms. It connects `Papers.arxiv_2608_08377.InformationBound` to
`PaperLib.InformationTheory.ChannelCapacity.HeteroscedasticAWGN` and
`PaperLib.Statistics.Bayesian.DiagonalGaussianPosterior`.

## Main declarations

* `Papers.arxiv_2608_08377.HasIsotropicAWGN`: isotropic additive white Gaussian noise signal
  model $S = \Pi + \varepsilon$ with $\varepsilon \sim \mathcal{N}(0, \sigma^2 I_n)$
  independent of $(C, \Pi)$ and $\sigma > 0$, together with unfolding lemmas and accessors.
* `Papers.arxiv_2608_08377.condMutualInfoRV_awgn_heteroscedastic_le`,
  `Papers.arxiv_2608_08377.condMutualInfoRV_awgn_pooled_le`,
  `Papers.arxiv_2608_08377.condMutualInfoRV_awgn_pooled_of_avg_le`,
  `Papers.arxiv_2608_08377.condMutualInfoRV_awgn_anti`,
  `Papers.arxiv_2608_08377.condMutualInfoRV_awgn_nested_anti`: Section V.B per-interval and
  pooled AWGN capacity upper bounds, isotropic noise-variance monotonicity, and nested garbling.
* `Papers.arxiv_2608_08377.euros_per_nat_bound_of_mi_le`,
  `Papers.arxiv_2608_08377.expectedRevenue_sub_baselineValue_le_of_mi_le`,
  `Papers.arxiv_2608_08377.euros_per_nat_bound_awgn_heteroscedastic`,
  `Papers.arxiv_2608_08377.euros_per_nat_bound_awgn_pooled`: upper-bound plug-in soundness for
  Equation 5 (, Section V.B) and Section VI.H policy falsification.
* `Papers.arxiv_2608_08377.isSubgaussianPriceLaw_of_condDistrib_pi_gaussianReal`,
  `Papers.arxiv_2608_08377.gaussianWorkingPosterior_eq`,
  `Papers.arxiv_2608_08377.condExp_gaussianWorkingModel_eq`,
  `Papers.arxiv_2608_08377.bayesValue_gaussianWorkingModel`: Section V.C conjugate diagonal
  Gaussian posterior kernel, closed-form linear shrinkage conditional expectation, and Bayes-value
  attainment under a well-specified Gaussian working model.
* `Papers.arxiv_2608_08377.exists_joint_gaussianCapacity_witness`: joint non-vacuity witness on
  `physicalStorageSetWithExclusion` for `n = 2` with a `Bool` context.
-/

public section

namespace Papers.arxiv_2608_08377

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

/-! ### Section V.B: Isotropic AWGN signal model and accessors -/

section IsotropicAWGN

variable {n : ℕ} {Ω Ctx : Type*} [MeasurableSpace Ω] [MeasurableSpace Ctx]

/-- Isotropic additive white Gaussian noise (AWGN) signal model $S = \Pi + \varepsilon$ with
$\sigma > 0$, $\varepsilon \sim \mathcal{N}(0, \sigma^2 I_n)$, and $(C, \Pi) \perp \varepsilon$
under probability measure $P$ (Section V.B, lines 418–421). -/
def HasIsotropicAWGN (C : Ω → Ctx) (π S ε : Ω → Fin n → ℝ) (σ : ℝ) (P : Measure Ω) : Prop :=
  0 < σ ∧
  Measurable C ∧
  Measurable π ∧
  Measurable ε ∧
  S = (fun ω ↦ π ω + ε ω) ∧
  HasLaw ε (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P ∧
  IndepFun (fun ω ↦ (C ω, π ω)) ε P

/-- Definitional unfolding of `HasIsotropicAWGN`. -/
theorem hasIsotropicAWGN_def (C : Ω → Ctx) (π S ε : Ω → Fin n → ℝ) (σ : ℝ)
    (P : Measure Ω) :
    HasIsotropicAWGN C π S ε σ P =
      (0 < σ ∧
      Measurable C ∧
      Measurable π ∧
      Measurable ε ∧
      S = (fun ω ↦ π ω + ε ω) ∧
      HasLaw ε (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P ∧
      IndepFun (fun ω ↦ (C ω, π ω)) ε P) := by rfl

/-- Logical equivalence unfolding `HasIsotropicAWGN`. -/
@[simp, grind =]
theorem hasIsotropicAWGN_iff (C : Ω → Ctx) (π S ε : Ω → Fin n → ℝ) (σ : ℝ)
    (P : Measure Ω) :
    HasIsotropicAWGN C π S ε σ P ↔
      0 < σ ∧
      Measurable C ∧
      Measurable π ∧
      Measurable ε ∧
      S = (fun ω ↦ π ω + ε ω) ∧
      HasLaw ε (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P ∧
      IndepFun (fun ω ↦ (C ω, π ω)) ε P := by rfl

/-- Positivity of the AWGN noise standard deviation $\sigma > 0$. -/
theorem HasIsotropicAWGN.pos {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ} {P : Measure Ω}
    (h : HasIsotropicAWGN C π S ε σ P) : 0 < σ := h.1

/-- Measurability of the calendar context $C$ in an isotropic AWGN model. -/
theorem HasIsotropicAWGN.measurable_context {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    {P : Measure Ω} (h : HasIsotropicAWGN C π S ε σ P) : Measurable C := h.2.1

/-- Measurability of the settlement price $\Pi$ in an isotropic AWGN model. -/
theorem HasIsotropicAWGN.measurable_price {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    {P : Measure Ω} (h : HasIsotropicAWGN C π S ε σ P) : Measurable π := h.2.2.1

/-- Measurability of the noise $\varepsilon$ in an isotropic AWGN model. -/
theorem HasIsotropicAWGN.measurable_noise {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    {P : Measure Ω} (h : HasIsotropicAWGN C π S ε σ P) : Measurable ε := h.2.2.2.1

/-- Functional decomposition $S = \Pi + \varepsilon$ of the AWGN signal. -/
theorem HasIsotropicAWGN.signal_eq {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    {P : Measure Ω} (h : HasIsotropicAWGN C π S ε σ P) :
    S = fun ω ↦ π ω + ε ω := h.2.2.2.2.1

/-- Pointwise additive signal identity $S(\omega) = \Pi(\omega) + \varepsilon(\omega)$. -/
theorem HasIsotropicAWGN.signal_apply {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    {P : Measure Ω} (h : HasIsotropicAWGN C π S ε σ P) (ω : Ω) :
    S ω = π ω + ε ω := congrFun h.signal_eq ω

/-- Measurability of the AWGN signal $S = \Pi + \varepsilon$. -/
theorem HasIsotropicAWGN.measurable_signal {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    {P : Measure Ω} (h : HasIsotropicAWGN C π S ε σ P) : Measurable S := by
  rw [h.signal_eq]
  exact h.measurable_price.add h.measurable_noise

/-- Product Gaussian law $\varepsilon \sim \mathcal{N}(0, \sigma^2 I_n)$ of the noise. -/
theorem HasIsotropicAWGN.hasLaw_noise {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    {P : Measure Ω} (h : HasIsotropicAWGN C π S ε σ P) :
    HasLaw ε (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P :=
  h.2.2.2.2.2.1

/-- Independence $(C, \Pi) \perp \varepsilon$ under $P$. -/
theorem HasIsotropicAWGN.indepFun {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    {P : Measure Ω} (h : HasIsotropicAWGN C π S ε σ P) :
    IndepFun (fun ω ↦ (C ω, π ω)) ε P := h.2.2.2.2.2.2

/-- Nonzero variance $\sigma^2 \neq 0$ as an element of `ℝ≥0`. -/
theorem HasIsotropicAWGN.noiseVar_ne_zero {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    {P : Measure Ω} (h : HasIsotropicAWGN C π S ε σ P) :
    NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 :=
  NNReal.coe_ne_zero.mp (sq_pos_of_pos h.pos).ne'

end IsotropicAWGN

/-! ### Section V.B: Gaussian channel capacity upper bounds and garbling monotonicity -/

section GaussianCapacityBounds

variable {n : ℕ} {Ω Ctx : Type*} [MeasurableSpace Ω] [MeasurableSpace Ctx]

private lemma integrable_of_memLp_coord {P : Measure Ω} [IsFiniteMeasure P] {π : Ω → Fin n → ℝ}
    (hmem : ∀ t : Fin n, MemLp (fun ω ↦ π ω t) 2 P) : Integrable π P :=
  integrable_pi_iff.mpr fun t ↦ (hmem t).integrable one_le_two

private lemma integral_sq_sub_condExp_proj_eq {P : Measure Ω}
    {C : Ω → Ctx} {π : Ω → Fin n → ℝ} (hInt : Integrable π P) (t : Fin n) :
    ∫ ω, (π ω t - P[fun ω' ↦ π ω' t | sigmaContext C] ω) ^ 2 ∂P =
      ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P := by
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.proj (R := ℝ) t).comp_condExp_comm
    (m := sigmaContext C) hInt] with ω hω
  have hω' : P[π | sigmaContext C] ω t = P[fun ω' ↦ π ω' t | sigmaContext C] ω := hω
  rw [hω']

/-- **Section V.B AWGN channel capacity upper bound (coordinate-variance form)**: for any
isotropic AWGN signal $S = \Pi + \varepsilon$ with $\varepsilon \sim \mathcal{N}(0, \sigma^2 I_n)$
independent of $(C, \Pi)$, if each price coordinate is in $L^2(P)$ and has conditional residual
variance $\mathbb{E}[(\Pi_t - \mathbb{E}[\Pi_t \mid C])^2] \le v_t$, then
$I(S; \Pi \mid C) \le \sum_{t=0}^{n-1} \frac{1}{2} \log(1 + v_t / \sigma^2)$. -/
theorem condMutualInfoRV_awgn_heteroscedastic_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    (hmem : ∀ t : Fin n, MemLp (fun ω ↦ π ω t) 2 P)
    {v : Fin n → ℝ}
    (hvar : ∀ t : Fin n,
      ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P ≤ v t) :
    InformationTheory.condMutualInfoRV S π C P ≤
      ENNReal.ofReal (∑ t : Fin n, 2⁻¹ * Real.log (1 + v t / σ ^ 2)) := by
  have hcomm :
      InformationTheory.condMutualInfoRV S π C P =
        InformationTheory.condMutualInfoRV π S C P :=
    InformationTheory.condMutualInfoRV_comm hawgn.measurable_signal.aemeasurable
      hawgn.measurable_price.aemeasurable hawgn.measurable_context.aemeasurable
  have hπ_int := integrable_of_memLp_coord hmem
  have hvar' : ∀ t : Fin n,
      ∫ ω, (π ω t - P[fun ω' ↦ π ω' t | MeasurableSpace.comap C inferInstance] ω) ^ 2 ∂P ≤
        v t := by
    intro t
    rw [← sigmaContext_def C, integral_sq_sub_condExp_proj_eq hπ_int t]
    exact hvar t
  have hle := InformationTheory.condMutualInfoRV_add_heteroscedastic_gaussian_le
    (vN := fun _ : Fin n ↦ NNReal.mk (σ ^ 2) (sq_nonneg σ))
    hawgn.measurable_price hawgn.measurable_noise hawgn.measurable_context
    hawgn.hasLaw_noise (fun _ ↦ hawgn.noiseVar_ne_zero) hawgn.indepFun hmem hvar'
  rw [hcomm, hawgn.signal_eq]
  exact hle

/-- Symmetric (`condMutualInfoRV π S C P`) form of `condMutualInfoRV_awgn_heteroscedastic_le`. -/
theorem condMutualInfoRV_pi_awgn_heteroscedastic_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    (hmem : ∀ t : Fin n, MemLp (fun ω ↦ π ω t) 2 P)
    {v : Fin n → ℝ}
    (hvar : ∀ t : Fin n,
      ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P ≤ v t) :
    InformationTheory.condMutualInfoRV π S C P ≤
      ENNReal.ofReal (∑ t : Fin n, 2⁻¹ * Real.log (1 + v t / σ ^ 2)) := by
  rw [InformationTheory.condMutualInfoRV_comm hawgn.measurable_price.aemeasurable
    hawgn.measurable_signal.aemeasurable hawgn.measurable_context.aemeasurable]
  exact condMutualInfoRV_awgn_heteroscedastic_le hawgn hmem hvar

/-- **Section V.B pooled-variance AWGN channel capacity bound**: when every coordinate conditional
residual variance is bounded by a pooled variance $\bar v$,
$I(S; \Pi \mid C) \le \frac{n}{2} \log(1 + \bar v / \sigma^2)$. -/
theorem condMutualInfoRV_awgn_pooled_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ vbar : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    (hmem : ∀ t : Fin n, MemLp (fun ω ↦ π ω t) 2 P)
    (hvar : ∀ t : Fin n,
      ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P ≤ vbar) :
    InformationTheory.condMutualInfoRV S π C P ≤
      ENNReal.ofReal ((n : ℝ) / 2 * Real.log (1 + vbar / σ ^ 2)) := by
  have hle := condMutualInfoRV_awgn_heteroscedastic_le hawgn hmem (v := fun _ ↦ vbar) hvar
  have hsum :
      (∑ _t : Fin n, 2⁻¹ * Real.log (1 + vbar / σ ^ 2)) =
        (n : ℝ) / 2 * Real.log (1 + vbar / σ ^ 2) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rwa [hsum] at hle

private lemma concaveOn_log_one_add_div_sigmaSq {σ : ℝ} (hσ : 0 < σ) :
    ConcaveOn ℝ (Ici 0) (fun u : ℝ ↦ Real.log (1 + u / σ ^ 2)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h1x : 0 < 1 + x / σ ^ 2 := by
    have := div_nonneg (show 0 ≤ x from hx) hσ2.le
    linarith
  have h1y : 0 < 1 + y / σ ^ 2 := by
    have := div_nonneg (show 0 ≤ y from hy) hσ2.le
    linarith
  have hlin : 1 + (a * x + b * y) / σ ^ 2 = a * (1 + x / σ ^ 2) + b * (1 + y / σ ^ 2) := by
    calc 1 + (a * x + b * y) / σ ^ 2
        = (a + b) + (a * x + b * y) / σ ^ 2 := by rw [hab]
      _ = a * (1 + x / σ ^ 2) + b * (1 + y / σ ^ 2) := by ring
  simpa only [smul_eq_mul, ← hlin] using strictConcaveOn_log_Ioi.concaveOn.2 h1x h1y ha hb hab

/-- **Average-variance pooled AWGN capacity bound**: by concavity of
$u \mapsto \log(1 + u / \sigma^2)$ on $[0, \infty)$, bounding the average conditional residual
variance $\frac{1}{n} \sum_t \mathbb{E}[(\Pi_t - \mathbb{E}[\Pi_t \mid C])^2] \le \bar v$
already yields $I(S; \Pi \mid C) \le \frac{n}{2} \log(1 + \bar v / \sigma^2)$. -/
theorem condMutualInfoRV_awgn_pooled_of_avg_le
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ vbar : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    (hmem : ∀ t : Fin n, MemLp (fun ω ↦ π ω t) 2 P)
    (havg : ∑ t : Fin n, ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P ≤ (n : ℝ) * vbar) :
    InformationTheory.condMutualInfoRV S π C P ≤
      ENNReal.ofReal ((n : ℝ) / 2 * Real.log (1 + vbar / σ ^ 2)) := by
  let v : Fin n → ℝ := fun t ↦ ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P
  have hle := condMutualInfoRV_awgn_heteroscedastic_le hawgn hmem (v := v) (fun _ ↦ le_rfl)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [Finset.sum_empty] using hle
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hconc := (concaveOn_log_one_add_div_sigmaSq hawgn.pos).le_map_sum
      (t := (Finset.univ : Finset (Fin n))) (w := fun _ ↦ (n : ℝ)⁻¹) (p := v)
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) (by simp [mul_inv_cancel₀ hn_ne])
      (fun t _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have havg_w : ∑ t : Fin n, (n : ℝ)⁻¹ • v t ≤ vbar := by
      simp only [smul_eq_mul, ← Finset.mul_sum]
      calc (n : ℝ)⁻¹ * ∑ t : Fin n, v t
          ≤ (n : ℝ)⁻¹ * ((n : ℝ) * vbar) :=
            mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr hn_pos.le)
        _ = vbar := by field_simp
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hawgn.pos
    have havg_nn : 0 ≤ ∑ t : Fin n, (n : ℝ)⁻¹ • v t :=
      Finset.sum_nonneg fun t _ ↦
        smul_nonneg (inv_nonneg.mpr hn_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hlog_mono :
        Real.log (1 + (∑ t : Fin n, (n : ℝ)⁻¹ • v t) / σ ^ 2) ≤ Real.log (1 + vbar / σ ^ 2) := by
      refine Real.log_le_log ?_ ?_
      · linarith [div_nonneg havg_nn hσ2.le]
      · linarith [div_le_div_of_nonneg_right havg_w hσ2.le]
    have hsum_le :
        (∑ t : Fin n, 2⁻¹ * Real.log (1 + v t / σ ^ 2)) ≤
          (n : ℝ) / 2 * Real.log (1 + vbar / σ ^ 2) := by
      have hj := hconc.trans hlog_mono
      simp only [smul_eq_mul, ← Finset.mul_sum] at hj
      have hmul := mul_le_mul_of_nonneg_left hj (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
      calc (∑ t : Fin n, 2⁻¹ * Real.log (1 + v t / σ ^ 2))
          = (n : ℝ) / 2 * ((n : ℝ)⁻¹ * ∑ t : Fin n, Real.log (1 + v t / σ ^ 2)) := by
            rw [← Finset.mul_sum]
            field_simp
        _ ≤ (n : ℝ) / 2 * Real.log (1 + vbar / σ ^ 2) := hmul
    exact hle.trans (ENNReal.ofReal_le_ofReal hsum_le)

/-- Finiteness of `condMutualInfoRV S π C P` in any $L^2$ isotropic AWGN model. -/
theorem condMutualInfoRV_awgn_ne_top
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    (hmem : ∀ t : Fin n, MemLp (fun ω ↦ π ω t) 2 P) :
    InformationTheory.condMutualInfoRV S π C P ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (condMutualInfoRV_awgn_heteroscedastic_le hawgn hmem
      (v := fun t ↦ ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P) (fun _ ↦ le_rfl))

/-- **Isotropic AWGN noise-variance monotonicity**: if $S_1 = \Pi + \varepsilon_1$ and
$S_2 = \Pi + \varepsilon_2$ are isotropic AWGN models with $0 < \sigma_1 \le \sigma_2$, then
$I(S_2; \Pi \mid C) \le I(S_1; \Pi \mid C)$. -/
theorem condMutualInfoRV_awgn_anti
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S₁ S₂ ε₁ ε₂ : Ω → Fin n → ℝ} {σ₁ σ₂ : ℝ}
    (h1 : HasIsotropicAWGN C π S₁ ε₁ σ₁ P)
    (h2 : HasIsotropicAWGN C π S₂ ε₂ σ₂ P)
    (hσ : σ₁ ≤ σ₂) :
    InformationTheory.condMutualInfoRV S₂ π C P ≤
      InformationTheory.condMutualInfoRV S₁ π C P := by
  let s₁ : ℝ≥0 := NNReal.mk σ₁ h1.pos.le
  let s₂ : ℝ≥0 := NNReal.mk σ₂ h2.pos.le
  have hs_le : s₁ ≤ s₂ := NNReal.coe_le_coe.mp hσ
  have hlaw₁ : HasLaw ε₁ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (s₁ ^ 2)) P := by
    simpa only [show s₁ ^ 2 = NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁) from NNReal.eq (by simp [s₁])]
      using h1.hasLaw_noise
  have hlaw₂ : HasLaw ε₂ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (s₂ ^ 2)) P := by
    simpa only [show s₂ ^ 2 = NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂) from NNReal.eq (by simp [s₂])]
      using h2.hasLaw_noise
  have hanti := InformationTheory.condMutualInfoRV_add_isotropic_gaussian_anti
    h1.measurable_price h1.measurable_noise h2.measurable_noise h1.measurable_context
    hlaw₁ hlaw₂ h1.indepFun h2.indepFun hs_le
  rw [InformationTheory.condMutualInfoRV_comm h2.measurable_signal.aemeasurable
      h2.measurable_price.aemeasurable h2.measurable_context.aemeasurable,
    InformationTheory.condMutualInfoRV_comm h1.measurable_signal.aemeasurable
      h1.measurable_price.aemeasurable h1.measurable_context.aemeasurable,
    h1.signal_eq, h2.signal_eq]
  exact hanti

/-- **Nested garbling monotonicity for isotropic AWGN**: if $S_1 = \Pi + \varepsilon_1$ is an
isotropic AWGN model at noise $\sigma_1 > 0$, $\sigma_1 \le \sigma_2$, and $\delta \sim
\mathcal{N}(0, (\sigma_2^2 - \sigma_1^2) I_n)$ is independent of $\varepsilon_1$ and $(C, \Pi)$,
then $\varepsilon_2 = \varepsilon_1 + \delta$ yields an isotropic AWGN model for $S_2 = \Pi +
\varepsilon_2$ at noise $\sigma_2$ satisfying $I(S_2; \Pi \mid C) \le I(S_1; \Pi \mid C)$. -/
theorem condMutualInfoRV_awgn_nested_anti
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S₁ S₂ ε₁ ε₂ δ : Ω → Fin n → ℝ} {σ₁ σ₂ : ℝ}
    (h1 : HasIsotropicAWGN C π S₁ ε₁ σ₁ P)
    (hσ : σ₁ ≤ σ₂)
    (hδ : Measurable δ)
    (hδ_law : HasLaw δ
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0
        (NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2) (sub_nonneg.mpr (pow_le_pow_left₀ h1.pos.le hσ 2))))
      P)
    (hind_cx : IndepFun (fun ω ↦ (C ω, π ω)) (fun ω ↦ (ε₁ ω, δ ω)) P)
    (hind_n : IndepFun ε₁ δ P)
    (hε₂ : ε₂ = fun ω ↦ ε₁ ω + δ ω)
    (hS₂ : S₂ = fun ω ↦ π ω + ε₂ ω) :
    HasIsotropicAWGN C π S₂ ε₂ σ₂ P ∧
      InformationTheory.condMutualInfoRV S₂ π C P ≤
        InformationTheory.condMutualInfoRV S₁ π C P := by
  have hσ₂_pos : 0 < σ₂ := lt_of_lt_of_le h1.pos hσ
  let s₁ : ℝ≥0 := NNReal.mk σ₁ h1.pos.le
  let s₂ : ℝ≥0 := NNReal.mk σ₂ hσ₂_pos.le
  have hs_le : s₁ ≤ s₂ := NNReal.coe_le_coe.mp hσ
  have hlaw₁ : HasLaw ε₁ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (s₁ ^ 2)) P := by
    simpa only [show s₁ ^ 2 = NNReal.mk (σ₁ ^ 2) (sq_nonneg σ₁) from NNReal.eq (by simp [s₁])]
      using h1.hasLaw_noise
  have hlawδ : HasLaw δ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (s₂ ^ 2 - s₁ ^ 2)) P := by
    have hdiff : s₂ ^ 2 - s₁ ^ 2 =
        NNReal.mk (σ₂ ^ 2 - σ₁ ^ 2) (sub_nonneg.mpr (pow_le_pow_left₀ h1.pos.le hσ 2)) :=
      NNReal.eq (by rw [NNReal.coe_sub (pow_le_pow_left' hs_le 2)]; simp [s₁, s₂])
    simpa only [hdiff] using hδ_law
  obtain ⟨hlaw₁₂, hanti⟩ := InformationTheory.condMutualInfoRV_add_isotropic_awgn_anti
    hs_le h1.measurable_price h1.measurable_noise hδ h1.measurable_context
    hlaw₁ hlawδ hind_cx hind_n
  have hlaw_ε₂ : HasLaw ε₂
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 (NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂))) P := by
    rw [hε₂]
    simpa only [show s₂ ^ 2 = NNReal.mk (σ₂ ^ 2) (sq_nonneg σ₂) from NNReal.eq (by simp [s₂])]
      using hlaw₁₂
  have hind_ε₂ : IndepFun (fun ω ↦ (C ω, π ω)) ε₂ P := by
    rw [hε₂]
    exact hind_cx.comp measurable_id (measurable_fst.add measurable_snd)
  have h2 : HasIsotropicAWGN C π S₂ ε₂ σ₂ P :=
    ⟨hσ₂_pos, h1.measurable_context, h1.measurable_price, hε₂ ▸ h1.measurable_noise.add hδ, hS₂,
      hlaw_ε₂, hind_ε₂⟩
  refine ⟨h2, ?_⟩
  rw [InformationTheory.condMutualInfoRV_comm h2.measurable_signal.aemeasurable
      h2.measurable_price.aemeasurable h2.measurable_context.aemeasurable,
    InformationTheory.condMutualInfoRV_comm h1.measurable_signal.aemeasurable
      h1.measurable_price.aemeasurable h1.measurable_context.aemeasurable,
    h1.signal_eq, hS₂, hε₂]
  have heq : (fun ω ↦ π ω + (ε₁ ω + δ ω)) = fun ω ↦ π ω + ε₁ ω + δ ω := by
    funext ω
    exact (add_assoc _ _ _).symm
  rwa [heq]

end GaussianCapacityBounds

/-! ### Section V.B & Section VI.H: Upper-bound plug-in soundness -/

section UpperBoundPlugin

variable {n : ℕ} {Ω Ctx α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ctx]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]

/-- **Upper-bound plug-in soundness for Euros per nat** (Section V.B, lines 426–428): replacing
the true conditional mutual information $I(S; \Pi \mid C)$ in Equation 5 by
any nonnegative upper bound $I_{\mathrm{ub}} \ge 0$ with $I(S; \Pi \mid C) \le I_{\mathrm{ub}}$
keeps $V(S \mid C) - V_0 \le L(X) \, s \, \sqrt{2 I_{\mathrm{ub}}}$ valid. -/
theorem euros_per_nat_bound_of_mi_le
    {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {S : Ω → α} (hC : Measurable C) (hS : Measurable S)
    {π : Ω → Fin n → ℝ} (hInt : Integrable π P)
    {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s)
    {I_ub : ℝ} (hI_nn : 0 ≤ I_ub)
    (hI_le : InformationTheory.condMutualInfoRV S π C P ≤ ENNReal.ofReal I_ub) :
    bayesValue X P C S π - baselineValue X P C π ≤
      throughput X * s * Real.sqrt (2 * I_ub) := by
  have hI_fin : InformationTheory.condMutualInfoRV S π C P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI_le
  have hbound := (euros_per_nat_bound hX_comp hX_ne hC hS hInt hsub hI_fin).2.trans
    (min_le_right _ _)
  have hI_real : (InformationTheory.condMutualInfoRV S π C P).toReal ≤ I_ub := by
    calc (InformationTheory.condMutualInfoRV S π C P).toReal
        ≤ (ENNReal.ofReal I_ub).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI_le
      _ = I_ub := ENNReal.toReal_ofReal hI_nn
  have hLs_nn : 0 ≤ throughput X * s :=
    mul_nonneg (throughput_nonneg hX_comp hX_ne) hsub.pos.le
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hI_real zero_le_two)) hLs_nn)

/-- **Section VI.H first falsification clause with upper-bound plug-in**:
any $\sigma(C, S)$-measurable feasible policy $g(\omega) \in X$ satisfies
$J(g, S) - V_0 \le L(X) \, s \, \sqrt{2 I_{\mathrm{ub}}}$ whenever $I(S; \Pi \mid C) \le
I_{\mathrm{ub}}$. -/
theorem expectedRevenue_sub_baselineValue_le_of_mi_le
    {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {S : Ω → α} (hC : Measurable C) (hS : Measurable S)
    {g : Ω → Fin n → ℝ} (hg_meas : AEStronglyMeasurable[sigmaSignalContext C S] g P)
    (hg_mem : ∀ ω, g ω ∈ X)
    {π : Ω → Fin n → ℝ} (hInt : Integrable π P)
    {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s)
    {I_ub : ℝ} (hI_nn : 0 ≤ I_ub)
    (hI_le : InformationTheory.condMutualInfoRV S π C P ≤ ENNReal.ofReal I_ub) :
    expectedRevenue P g π - baselineValue X P C π ≤
      throughput X * s * Real.sqrt (2 * I_ub) :=
  (sub_le_sub_right (expectedRevenue_le_bayesValue hX_comp hC hS hg_meas hg_mem hInt) _).trans
    (euros_per_nat_bound_of_mi_le hX_comp hX_ne hC hS hInt hsub hI_nn hI_le)

/-- Borel decision-rule form of `expectedRevenue_sub_baselineValue_le_of_mi_le`. -/
theorem expectedRevenue_rule_sub_baselineValue_le_of_mi_le
    {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {S : Ω → α} (hC : Measurable C) (hS : Measurable S)
    {g : Ctx × α → Fin n → ℝ} (hg_meas : Measurable g) (hg_mem : ∀ p, g p ∈ X)
    {π : Ω → Fin n → ℝ} (hInt : Integrable π P)
    {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s)
    {I_ub : ℝ} (hI_nn : 0 ≤ I_ub)
    (hI_le : InformationTheory.condMutualInfoRV S π C P ≤ ENNReal.ofReal I_ub) :
    expectedRevenue P (fun ω ↦ g (C ω, S ω)) π - baselineValue X P C π ≤
      throughput X * s * Real.sqrt (2 * I_ub) :=
  expectedRevenue_sub_baselineValue_le_of_mi_le hX_comp hX_ne hC hS
    (measurable_comp_sigmaSignalContext hg_meas).aestronglyMeasurable
    (fun ω ↦ hg_mem (C ω, S ω)) hInt hsub hI_nn hI_le

/-- **Section V.B heteroscedastic AWGN Euros-per-nat plug-in bound**: under `HasIsotropicAWGN`
and per-interval residual variance bounds $v_t$,
$V(S \mid C) - V_0 \le L(X) \, s \, \sqrt{2 \sum_t \frac{1}{2} \log(1 + v_t / \sigma^2)}$. -/
theorem euros_per_nat_bound_awgn_heteroscedastic
    {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    (hmem : ∀ t : Fin n, MemLp (fun ω ↦ π ω t) 2 P)
    {v : Fin n → ℝ}
    (hvar : ∀ t : Fin n,
      ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P ≤ v t)
    {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s) :
    bayesValue X P C S π - baselineValue X P C π ≤
      throughput X * s * Real.sqrt (2 * ∑ t : Fin n, 2⁻¹ * Real.log (1 + v t / σ ^ 2)) := by
  have hI_nn : 0 ≤ ∑ t : Fin n, 2⁻¹ * Real.log (1 + v t / σ ^ 2) := by
    refine Finset.sum_nonneg fun t _ ↦ mul_nonneg (by positivity) (Real.log_nonneg ?_)
    have hv_nn : 0 ≤ v t := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hvar t)
    have := div_nonneg hv_nn (sq_nonneg σ)
    linarith
  exact euros_per_nat_bound_of_mi_le hX_comp hX_ne hawgn.measurable_context
    hawgn.measurable_signal (integrable_of_memLp_coord hmem) hsub hI_nn
    (condMutualInfoRV_awgn_heteroscedastic_le hawgn hmem hvar)

/-- **Section V.B pooled AWGN Euros-per-nat plug-in bound**: under `HasIsotropicAWGN` and pooled
residual variance bound $\bar v$,
$V(S \mid C) - V_0 \le L(X) \, s \, \sqrt{n \log(1 + \bar v / \sigma^2)}$. -/
theorem euros_per_nat_bound_awgn_pooled
    {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ vbar : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    (hmem : ∀ t : Fin n, MemLp (fun ω ↦ π ω t) 2 P)
    (hvar : ∀ t : Fin n,
      ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P ≤ vbar)
    {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s) :
    bayesValue X P C S π - baselineValue X P C π ≤
      throughput X * s * Real.sqrt ((n : ℝ) * Real.log (1 + vbar / σ ^ 2)) := by
  have hbound := euros_per_nat_bound_awgn_heteroscedastic hX_comp hX_ne hawgn hmem
    (v := fun _ ↦ vbar) hvar hsub
  have hsum :
      2 * ∑ _t : Fin n, 2⁻¹ * Real.log (1 + vbar / σ ^ 2) =
        (n : ℝ) * Real.log (1 + vbar / σ ^ 2) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  rwa [hsum] at hbound

/-- **Section VI.H first falsification clause (heteroscedastic AWGN ceiling)**: every
$\sigma(C, S)$-measurable feasible policy satisfies $J(g, S) - V_0 \le
L(X) \, s \, \sqrt{2 \sum_t \frac{1}{2} \log(1 + v_t / \sigma^2)}$. -/
theorem expectedRevenue_sub_baselineValue_le_awgn_heteroscedastic
    {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    (hmem : ∀ t : Fin n, MemLp (fun ω ↦ π ω t) 2 P)
    {v : Fin n → ℝ}
    (hvar : ∀ t : Fin n,
      ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P ≤ v t)
    {g : Ω → Fin n → ℝ} (hg_meas : AEStronglyMeasurable[sigmaSignalContext C S] g P)
    (hg_mem : ∀ ω, g ω ∈ X)
    {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s) :
    expectedRevenue P g π - baselineValue X P C π ≤
      throughput X * s * Real.sqrt (2 * ∑ t : Fin n, 2⁻¹ * Real.log (1 + v t / σ ^ 2)) :=
  (sub_le_sub_right (expectedRevenue_le_bayesValue hX_comp hawgn.measurable_context
    hawgn.measurable_signal hg_meas hg_mem (integrable_of_memLp_coord hmem)) _).trans
    (euros_per_nat_bound_awgn_heteroscedastic hX_comp hX_ne hawgn hmem hvar hsub)

/-- **Section VI.H first falsification clause (pooled AWGN ceiling)**: every
$\sigma(C, S)$-measurable feasible policy satisfies $J(g, S) - V_0 \le
L(X) \, s \, \sqrt{n \log(1 + \bar v / \sigma^2)}$. -/
theorem expectedRevenue_sub_baselineValue_le_awgn_pooled
    {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ vbar : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    (hmem : ∀ t : Fin n, MemLp (fun ω ↦ π ω t) 2 P)
    (hvar : ∀ t : Fin n,
      ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P ≤ vbar)
    {g : Ω → Fin n → ℝ} (hg_meas : AEStronglyMeasurable[sigmaSignalContext C S] g P)
    (hg_mem : ∀ ω, g ω ∈ X)
    {s : ℝ} (hsub : IsSubgaussianPriceLaw P C π s) :
    expectedRevenue P g π - baselineValue X P C π ≤
      throughput X * s * Real.sqrt ((n : ℝ) * Real.log (1 + vbar / σ ^ 2)) :=
  (sub_le_sub_right (expectedRevenue_le_bayesValue hX_comp hawgn.measurable_context
    hawgn.measurable_signal hg_meas hg_mem (integrable_of_memLp_coord hmem)) _).trans
    (euros_per_nat_bound_awgn_pooled hX_comp hX_ne hawgn hmem hvar hsub)

end UpperBoundPlugin

/-! ### Section V.C: Gaussian working model posterior, shrinkage, and Bayes attainment -/

section GaussianWorkingModel

variable {n : ℕ} {Ω Ctx : Type*} [MeasurableSpace Ω] [MeasurableSpace Ctx]

private lemma hasSubgaussianMGF_pi_gaussianReal_of_le {m : Fin n → ℝ} {v : Fin n → ℝ≥0}
    {s : ℝ} (hs : 0 ≤ s) (hv : ∀ t : Fin n, (v t : ℝ) ≤ s ^ 2)
    {f : (Fin n → ℝ) → ℝ} (hf : LipschitzWith 1 f) :
    HasSubgaussianMGF
      (fun p ↦ f p - ∫ q, f q ∂(Measure.pi fun t ↦ gaussianReal (m t) (v t)))
      (Real.toNNReal ((Real.pi / 2 * s) ^ 2))
      (Measure.pi fun t ↦ gaussianReal (m t) (v t)) := by
  let Q : Measure (Fin n → ℝ) := Measure.pi fun t ↦ gaussianReal (m t) (v t)
  let γ : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
  let T : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) :=
    fun z t ↦ m t + Real.sqrt (v t) * z.ofLp t
  have hT_cont : Continuous T :=
    continuous_pi fun t ↦ continuous_const.add (continuous_const.mul (PiLp.continuous_apply 2 _ t))
  have hT_meas : Measurable T := hT_cont.measurable
  have hT_map : γ.map T = Q := by
    have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
      WithLp.measurable_toLp 2 _
    have hφ_meas : ∀ t : Fin n, Measurable (fun x : ℝ ↦ m t + Real.sqrt (v t) * x) :=
      fun t ↦ measurable_const.add (measurable_const.mul measurable_id)
    have hcoord (t : Fin n) :
        (gaussianReal 0 1).map (fun x : ℝ ↦ m t + Real.sqrt (v t) * x) =
          gaussianReal (m t) (v t) := by
      have hcomp : (fun x : ℝ ↦ m t + Real.sqrt (v t) * x) =
          (fun x ↦ m t + x) ∘ (fun x ↦ Real.sqrt (v t) * x) := rfl
      rw [hcomp, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
        gaussianReal_map_const_mul, gaussianReal_map_const_add]
      congr 1
      · simp
      · apply NNReal.eq
        simp [Real.sq_sqrt (v t).coe_nonneg]
    have : ∀ t : Fin n,
        SigmaFinite ((gaussianReal 0 1).map (fun x : ℝ ↦ m t + Real.sqrt (v t) * x)) :=
      fun t ↦ by rw [hcoord t]; infer_instance
    dsimp [γ, Q]
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian, Measure.map_map hT_meas htoLp_meas]
    have hT_comp : T ∘ (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) =
        fun x t ↦ m t + Real.sqrt (v t) * x t := by
      ext x t
      simp [T]
    rw [hT_comp, Measure.pi_map_pi (fun t ↦ (hφ_meas t).aemeasurable)]
    simp_rw [hcoord]
  have hT_lip : LipschitzWith (Real.toNNReal s) T := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal s hs]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hs (norm_nonneg (x - y)))).mpr fun t ↦ ?_
    have hsub : (T x - T y) t = Real.sqrt (v t) * (x - y).ofLp t := by
      simp only [Pi.sub_apply, T, PiLp.sub_apply]
      ring
    rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul ((Real.sqrt_le_sqrt (hv t)).trans_eq (Real.sqrt_sq hs))
      (PiLp.norm_apply_le (x - y) t) (abs_nonneg _) hs
  have hfT_lip : LipschitzWith (Real.toNNReal s) (f ∘ T) := by
    simpa only [one_mul] using hf.comp hT_lip
  have hg_exists : ∀ k : ℕ,
      ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ LipschitzWith (Real.toNNReal s) g ∧
          ∀ z, dist (g z) (f (T z)) < 1 / ((k : ℝ) + 1) :=
    fun k ↦ hfT_lip.exists_contDiff_lipschitzWith_dist_lt (by positivity)
  choose g hg_smooth hg_lip hg_dist using hg_exists
  have hg1 : ∀ k, ContDiff ℝ 1 (g k) := fun k ↦ (hg_smooth k).of_le (by simp)
  have hg_sub : ∀ k,
      HasSubgaussianMGF (fun z ↦ g k z - ∫ y, g k y ∂γ)
        (NNReal.pi ^ 2 / 4 * Real.toNNReal s ^ 2) γ :=
    fun k ↦ TauCeti.Probability.hasSubgaussianMGF_stdGaussian_sub_integral (hg1 k)
      fun z ↦ norm_fderiv_le_of_lipschitz ℝ (hg_lip k)
  have hg_abs_le : ∀ k z, |g k z - f (T z)| ≤ 1 := fun k z ↦ by
    have h1 : dist (g k z) (f (T z)) < 1 / ((k : ℝ) + 1) := hg_dist k z
    have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact (Real.dist_eq (g k z) (f (T z)) ▸ h1.le).trans h2
  have hg0_int : Integrable (g 0) γ := by
    have h0 : (fun z ↦ (g 0 z - ∫ y, g 0 y ∂γ) + ∫ y, g 0 y ∂γ) = g 0 := by
      ext z
      ring
    exact h0 ▸ ((hg_sub 0).integrable.add (integrable_const (∫ y, g 0 y ∂γ)))
  have hfT_int : Integrable (fun z ↦ f (T z)) γ := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hg0_int.norm)
      (hf.continuous.comp hT_cont).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    have htri : |f (T z)| ≤ 1 + |g 0 z| := by
      calc |f (T z)| = |(f (T z) - g 0 z) + g 0 z| := by ring_nf
        _ ≤ |f (T z) - g 0 z| + |g 0 z| := abs_add_le _ _
        _ = |g 0 z - f (T z)| + |g 0 z| := by rw [abs_sub_comm]
        _ ≤ 1 + |g 0 z| := add_le_add_left (hg_abs_le 0 z) _
    simpa [Real.norm_eq_abs] using htri
  have hg_int : ∀ k, Integrable (g k) γ := fun k ↦ by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hfT_int.norm)
      (hg1 k).continuous.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    have htri : |g k z| ≤ 1 + |f (T z)| := by
      calc |g k z| = |(g k z - f (T z)) + f (T z)| := by ring_nf
        _ ≤ |g k z - f (T z)| + |f (T z)| := abs_add_le _ _
        _ ≤ 1 + |f (T z)| := add_le_add_left (hg_abs_le k z) _
    simpa [Real.norm_eq_abs] using htri
  have hg_tendsto_pt : ∀ z, Tendsto (fun k ↦ g k z) atTop (𝓝 (f (T z))) := fun z ↦ by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hg_dist k z).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hg_int_tendsto : Tendsto (fun k ↦ ∫ z, g k z ∂γ) atTop (𝓝 (∫ z, f (T z) ∂γ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun z ↦ 1 + |f (T z)|)
      (fun k ↦ (hg1 k).continuous.aestronglyMeasurable)
        ((integrable_const (1 : ℝ)).add hfT_int.norm)
      (fun k ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall hg_tendsto_pt)
    have htri : |g k z| ≤ 1 + |f (T z)| := by
      calc |g k z| = |(g k z - f (T z)) + f (T z)| := by ring_nf
        _ ≤ |g k z - f (T z)| + |f (T z)| := abs_add_le _ _
        _ ≤ 1 + |f (T z)| := add_le_add_left (hg_abs_le k z) _
    simpa [Real.norm_eq_abs] using htri
  have hmean_diff : ∀ k, |∫ y, g k y ∂γ - ∫ y, f (T y) ∂γ| ≤ 1 := fun k ↦ by
    rw [← integral_sub (hg_int k) hfT_int]
    calc |∫ y, (g k y - f (T y)) ∂γ|
        ≤ ∫ y, |g k y - f (T y)| ∂γ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ g k y - f (T y))
      _ ≤ ∫ _y, (1 : ℝ) ∂γ :=
          integral_mono ((hg_int k).sub hfT_int).norm (integrable_const 1)
            (fun y ↦ hg_abs_le k y)
      _ = 1 := by simp
  have hsub_γ : HasSubgaussianMGF (fun z ↦ f (T z) - ∫ y, f (T y) ∂γ)
      (NNReal.pi ^ 2 / 4 * Real.toNNReal s ^ 2) γ := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · refine Integrable.mono' (((hg_sub 0).integrable_exp_mul t).const_mul (Real.exp (2 * |t|)))
        (Real.continuous_exp.comp (continuous_const.mul
          ((hf.continuous.comp hT_cont).sub continuous_const))).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      have hdiff : t * (f (T z) - ∫ y, f (T y) ∂γ) ≤
          2 * |t| + t * (g 0 z - ∫ y, g 0 y ∂γ) := by
        have h1 : |t * ((f (T z) - ∫ y, f (T y) ∂γ) - (g 0 z - ∫ y, g 0 y ∂γ))| ≤
            |t| * 2 := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
          calc |(f (T z) - ∫ y, f (T y) ∂γ) - (g 0 z - ∫ y, g 0 y ∂γ)|
              = |(f (T z) - g 0 z) + (∫ y, g 0 y ∂γ - ∫ y, f (T y) ∂γ)| := by ring_nf
            _ ≤ |f (T z) - g 0 z| + |∫ y, g 0 y ∂γ - ∫ y, f (T y) ∂γ| := abs_add_le _ _
            _ = |g 0 z - f (T z)| + |∫ y, g 0 y ∂γ - ∫ y, f (T y) ∂γ| := by rw [abs_sub_comm]
            _ ≤ 1 + 1 := add_le_add (hg_abs_le 0 z) (hmean_diff 0)
            _ = 2 := by norm_num
        linarith [(le_abs_self _).trans h1]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hdiff
    · rw [mgf]
      have hdom : ∀ k z,
          ‖Real.exp (t * (g k z - ∫ y, g k y ∂γ))‖ ≤
            Real.exp (4 * |t|) * Real.exp (t * (g 0 z - ∫ y, g 0 y ∂γ)) := fun k z ↦ by
        have hdiff : t * (g k z - ∫ y, g k y ∂γ) ≤
            4 * |t| + t * (g 0 z - ∫ y, g 0 y ∂γ) := by
          have h1 : |t * ((g k z - ∫ y, g k y ∂γ) - (g 0 z - ∫ y, g 0 y ∂γ))| ≤
              |t| * 4 := by
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
            calc |(g k z - ∫ y, g k y ∂γ) - (g 0 z - ∫ y, g 0 y ∂γ)|
                = |((g k z - f (T z)) + (f (T z) - g 0 z)) +
                    ((∫ y, f (T y) ∂γ - ∫ y, g k y ∂γ) +
                      (∫ y, g 0 y ∂γ - ∫ y, f (T y) ∂γ))| := by
                  ring_nf
              _ ≤ |(g k z - f (T z)) + (f (T z) - g 0 z)| +
                    |(∫ y, f (T y) ∂γ - ∫ y, g k y ∂γ) +
                      (∫ y, g 0 y ∂γ - ∫ y, f (T y) ∂γ)| :=
                  abs_add_le _ _
              _ ≤ (|g k z - f (T z)| + |f (T z) - g 0 z|) +
                    (|∫ y, f (T y) ∂γ - ∫ y, g k y ∂γ| +
                      |∫ y, g 0 y ∂γ - ∫ y, f (T y) ∂γ|) :=
                  add_le_add (abs_add_le _ _) (abs_add_le _ _)
              _ ≤ (1 + 1) + (1 + 1) := by
                  rw [abs_sub_comm (f (T z)) (g 0 z),
                    abs_sub_comm (∫ y, f (T y) ∂γ) (∫ y, g k y ∂γ)]
                  exact add_le_add (add_le_add (hg_abs_le k z) (hg_abs_le 0 z))
                    (add_le_add (hmean_diff k) (hmean_diff 0))
              _ = 4 := by norm_num
          linarith [(le_abs_self _).trans h1]
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        exact Real.exp_le_exp.mpr hdiff
      have htend :
          Tendsto (fun k ↦ ∫ z, Real.exp (t * (g k z - ∫ y, g k y ∂γ)) ∂γ) atTop
            (𝓝 (∫ z, Real.exp (t * (f (T z) - ∫ y, f (T y) ∂γ)) ∂γ)) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun z ↦ Real.exp (4 * |t|) * Real.exp (t * (g 0 z - ∫ y, g 0 y ∂γ)))
          (fun k ↦ (Real.continuous_exp.comp
            (continuous_const.mul ((hg1 k).continuous.sub continuous_const))).aestronglyMeasurable)
          (((hg_sub 0).integrable_exp_mul t).const_mul (Real.exp (4 * |t|)))
          (fun k ↦ Eventually.of_forall (hdom k)) (Eventually.of_forall fun z ↦ ?_)
        exact Real.continuous_exp.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul ((hg_tendsto_pt z).sub hg_int_tendsto))
      exact le_of_tendsto htend (Eventually.of_forall fun k ↦ by
        simpa only [mgf] using (hg_sub k).mgf_le t)
  have hparam :
      NNReal.pi ^ 2 / 4 * Real.toNNReal s ^ 2 = Real.toNNReal ((Real.pi / 2 * s) ^ 2) := by
    apply NNReal.eq
    push_cast [NNReal.coe_real_pi]
    rw [Real.coe_toNNReal s hs, Real.coe_toNNReal ((Real.pi / 2 * s) ^ 2) (sq_nonneg _)]
    ring
  rw [hparam] at hsub_γ
  have hmean_Q : ∫ q, f q ∂Q = ∫ z, f (T z) ∂γ := by
    rw [← hT_map, integral_map hT_meas.aemeasurable hf.continuous.aestronglyMeasurable]
  change HasSubgaussianMGF (fun p ↦ f p - ∫ q, f q ∂Q) (Real.toNNReal ((Real.pi / 2 * s) ^ 2)) Q
  simp_rw [hmean_Q]
  rw [← hT_map]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hm : AEStronglyMeasurable
        (fun p ↦ Real.exp (t * (f p - ∫ z, f (T z) ∂γ))) (γ.map T) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (hf.continuous.sub continuous_const))).aestronglyMeasurable
    rw [integrable_map_measure hm hT_meas.aemeasurable]
    exact hsub_γ.integrable_exp_mul t
  · have hm : AEStronglyMeasurable
        (fun p ↦ Real.exp (t * (f p - ∫ z, f (T z) ∂γ))) (γ.map T) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (hf.continuous.sub continuous_const))).aestronglyMeasurable
    rw [mgf, integral_map hT_meas.aemeasurable hm]
    have hle := hsub_γ.mgf_le t
    rw [mgf] at hle
    exact hle

/-- **Sub-Gaussian price law from a bounded-variance Gaussian prior**: if
`condDistrib π C P` is almost everywhere a product Gaussian `⊗_t N(μ₀ c t, v₀ c t)` whose
coordinate variances satisfy `∀ t, (v₀ c t : ℝ) ≤ s ^ 2` (`0 < s`), then Maurey–Pisier
Gaussian concentration and smooth Lipschitz approximation imply
`IsSubgaussianPriceLaw P C π (Real.pi / 2 * s)`. -/
theorem isSubgaussianPriceLaw_of_condDistrib_pi_gaussianReal
    {P : Measure Ω} [IsProbabilityMeasure P] {C : Ω → Ctx} {π : Ω → Fin n → ℝ}
    {μ₀ : Ctx → Fin n → ℝ} {v₀ : Ctx → Fin n → ℝ≥0} {s : ℝ} (hs : 0 < s)
    (hv_le : ∀ᵐ c ∂(P.map C), ∀ t : Fin n, (v₀ c t : ℝ) ≤ s ^ 2)
    (hcond : condDistrib π C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun t ↦ gaussianReal (μ₀ c t) (v₀ c t)) :
    IsSubgaussianPriceLaw P C π (Real.pi / 2 * s) := by
  refine isSubgaussianPriceLaw_iff.mpr ⟨mul_pos (div_pos Real.pi_pos zero_lt_two) hs, ?_⟩
  filter_upwards [hcond, hv_le] with c hc hvc f hf
  rw [hc]
  exact hasSubgaussianMGF_pi_gaussianReal_of_le hs.le hvc hf

/-- **Section V.C Gaussian working-model posterior distribution**: when the conditional price
prior given calendar context $C = c$ is product Gaussian $\bigotimes_t \mathcal{N}(\mu_0(c)_t,
v_0(c)_t)$ with almost-surely positive variances and $S = \Pi + \varepsilon$ follows
`HasIsotropicAWGN`, the regular conditional distribution `condDistrib π (C, S) P` coincides almost
surely with `ProbabilityTheory.diagonalGaussianPosteriorKernel`. -/
theorem gaussianWorkingPosterior_eq
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    {μ₀ : Ctx → Fin n → ℝ} {v₀ : Ctx → Fin n → ℝ≥0}
    (hμ₀ : Measurable μ₀) (hv₀_meas : Measurable v₀)
    (hv₀ : ∀ᵐ c ∂(P.map C), ∀ t : Fin n, v₀ c t ≠ 0)
    (hcond : condDistrib π C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun t ↦ gaussianReal (μ₀ c t) (v₀ c t)) :
    condDistrib π (fun ω ↦ (C ω, S ω)) P =ᵐ[P.map (fun ω ↦ (C ω, S ω))]
      fun p ↦ ProbabilityTheory.diagonalGaussianPosteriorKernel (Fin n)
        (μ₀ p.1) (v₀ p.1) (fun _ ↦ NNReal.mk (σ ^ 2) (sq_nonneg σ)) p.2 := by
  rw [hawgn.signal_eq]
  exact ProbabilityTheory.condDistrib_pair_add_diagonal_gaussian
    hawgn.measurable_context hawgn.measurable_price.aemeasurable hμ₀ hv₀_meas hv₀
    (fun _ ↦ hawgn.noiseVar_ne_zero) hcond hawgn.indepFun hawgn.hasLaw_noise

/-- **Section V.C posterior mean in `diagonalGaussianPosteriorMean` form**: under a conditional
Gaussian prior and `HasIsotropicAWGN`, the conditional expectation $\mathbb{E}[\Pi \mid C, S]$
agrees $P$-almost surely with `ProbabilityTheory.diagonalGaussianPosteriorMean`. -/
theorem condExp_gaussianWorkingModel_eq_posteriorMean
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    {μ₀ : Ctx → Fin n → ℝ} {v₀ : Ctx → Fin n → ℝ≥0}
    (hμ₀ : Measurable μ₀) (hv₀_meas : Measurable v₀)
    (hv₀ : ∀ᵐ c ∂(P.map C), ∀ t : Fin n, v₀ c t ≠ 0)
    (hcond : condDistrib π C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun t ↦ gaussianReal (μ₀ c t) (v₀ c t))
    (hInt : Integrable π P) :
    P[π | sigmaSignalContext C S] =ᵐ[P]
      fun ω ↦ ProbabilityTheory.diagonalGaussianPosteriorMean
        (μ₀ (C ω)) (v₀ (C ω)) (fun _ ↦ NNReal.mk (σ ^ 2) (sq_nonneg σ)) (S ω) := by
  rw [sigmaSignalContext_def, hawgn.signal_eq]
  exact ProbabilityTheory.condExp_pair_add_diagonal_gaussian
    hawgn.measurable_context hawgn.measurable_price hawgn.measurable_noise hμ₀ hv₀_meas hv₀
    (fun _ ↦ hawgn.noiseVar_ne_zero) hcond hawgn.indepFun hawgn.hasLaw_noise hInt

/-- **Section V.C closed-form linear shrinkage posterior mean**: under a conditional Gaussian
prior $\Pi \mid C = c \sim \bigotimes_t \mathcal{N}(\mu_0(c)_t, v_0(c)_t)$ and
`HasIsotropicAWGN`, the posterior mean $\mathbb{E}[\Pi \mid \sigma(C, S)]$ agrees $P$-almost
surely with coordinatewise linear shrinkage
$\mu_0(C)_t + \frac{v_0(C)_t}{v_0(C)_t + \sigma^2}(S_t - \mu_0(C)_t)$. -/
theorem condExp_gaussianWorkingModel_eq
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    {μ₀ : Ctx → Fin n → ℝ} {v₀ : Ctx → Fin n → ℝ≥0}
    (hμ₀ : Measurable μ₀) (hv₀_meas : Measurable v₀)
    (hv₀ : ∀ᵐ c ∂(P.map C), ∀ t : Fin n, v₀ c t ≠ 0)
    (hcond : condDistrib π C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun t ↦ gaussianReal (μ₀ c t) (v₀ c t))
    (hInt : Integrable π P) :
    P[π | sigmaSignalContext C S] =ᵐ[P]
      fun ω t ↦ μ₀ (C ω) t +
        (v₀ (C ω) t : ℝ) / ((v₀ (C ω) t : ℝ) + σ ^ 2) * (S ω t - μ₀ (C ω) t) := by
  filter_upwards [condExp_gaussianWorkingModel_eq_posteriorMean hawgn hμ₀ hv₀_meas hv₀ hcond hInt]
    with ω hω
  rw [hω]
  ext t
  rw [ProbabilityTheory.diagonalGaussianPosteriorMean_apply]
  rfl

/-- **Section V.C Bayes-value attainment under a well-specified Gaussian working model**:
composing `optSchedule X` with the diagonal Gaussian linear shrinkage map attains the exact
optimal signal value $V(S \mid C)$ (`bayesValue X P C S π`). -/
theorem bayesValue_gaussianWorkingModel
    {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    {μ₀ : Ctx → Fin n → ℝ} {v₀ : Ctx → Fin n → ℝ≥0}
    (hμ₀ : Measurable μ₀) (hv₀_meas : Measurable v₀)
    (hv₀ : ∀ᵐ c ∂(P.map C), ∀ t : Fin n, v₀ c t ≠ 0)
    (hcond : condDistrib π C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun t ↦ gaussianReal (μ₀ c t) (v₀ c t))
    (hInt : Integrable π P) :
    expectedRevenue P
      (fun ω ↦ optSchedule X fun t ↦ μ₀ (C ω) t +
        (v₀ (C ω) t : ℝ) / ((v₀ (C ω) t : ℝ) + σ ^ 2) * (S ω t - μ₀ (C ω) t))
      π = bayesValue X P C S π := by
  let shrink : Ctx × (Fin n → ℝ) → Fin n → ℝ :=
    fun p ↦ ProbabilityTheory.diagonalGaussianPosteriorMean
      (μ₀ p.1) (v₀ p.1) (fun _ ↦ NNReal.mk (σ ^ 2) (sq_nonneg σ)) p.2
  have hshrink_eq : ∀ ω, shrink (C ω, S ω) =
      fun t ↦ μ₀ (C ω) t +
        (v₀ (C ω) t : ℝ) / ((v₀ (C ω) t : ℝ) + σ ^ 2) * (S ω t - μ₀ (C ω) t) := fun ω ↦ by
    funext t
    dsimp [shrink]
    rw [ProbabilityTheory.diagonalGaussianPosteriorMean_apply]
    rfl
  have hshrink_meas : Measurable shrink :=
    ProbabilityTheory.measurable_diagonalGaussianPosteriorMean
      (fun _ ↦ NNReal.mk (σ ^ 2) (sq_nonneg σ)) hμ₀ hv₀_meas
  let g : Ω → Fin n → ℝ := fun ω ↦ optSchedule X (shrink (C ω, S ω))
  have hg_meas : Measurable[sigmaSignalContext C S] g :=
    measurable_comp_sigmaSignalContext ((measurable_optSchedule hX_comp hX_ne).comp hshrink_meas)
  have hg_mem : ∀ ω, g ω ∈ X := fun ω ↦ optSchedule_mem hX_comp hX_ne _
  have hg_eq :
      (fun ω ↦ optSchedule X fun t ↦ μ₀ (C ω) t +
        (v₀ (C ω) t : ℝ) / ((v₀ (C ω) t : ℝ) + σ ^ 2) * (S ω t - μ₀ (C ω) t)) = g := by
    funext ω
    exact congrArg (optSchedule X) (hshrink_eq ω).symm
  rw [hg_eq]
  change expectedRevenue P g π = bayesValue X P C S π
  rw [expectedRevenue_eq_condExp
    (sigmaSignalContext_le hawgn.measurable_context hawgn.measurable_signal)
    hX_comp hg_meas.aestronglyMeasurable hg_mem hInt, expectedRevenue_def, bayesValue_def]
  refine integral_congr_ae ?_
  filter_upwards [condExp_gaussianWorkingModel_eq_posteriorMean hawgn hμ₀ hv₀_meas hv₀ hcond hInt]
    with ω hω
  have hω' : P[π | sigmaSignalContext C S] ω = shrink (C ω, S ω) := hω
  rw [hω', revenue_optSchedule hX_comp hX_ne]

/-- Pooled-variance specialization of `bayesValue_gaussianWorkingModel` (Section V.C,
lines 442–444). -/
theorem bayesValue_gaussianWorkingModel_pooled
    {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} {π S ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hawgn : HasIsotropicAWGN C π S ε σ P)
    {μ₀ : Ctx → Fin n → ℝ} (hμ₀ : Measurable μ₀) {vbar : ℝ≥0} (hvbar : vbar ≠ 0)
    (hcond : condDistrib π C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun t ↦ gaussianReal (μ₀ c t) vbar)
    (hInt : Integrable π P) :
    expectedRevenue P
      (fun ω ↦ optSchedule X fun t ↦ μ₀ (C ω) t +
        (vbar : ℝ) / ((vbar : ℝ) + σ ^ 2) * (S ω t - μ₀ (C ω) t))
      π = bayesValue X P C S π :=
  bayesValue_gaussianWorkingModel hX_comp hX_ne hawgn hμ₀ measurable_const
    (Eventually.of_forall fun _ _ ↦ hvbar) hcond hInt

end GaussianWorkingModel

/-! ### Joint intended-domain non-vacuity witness -/

section NonVacuity

/-- **Joint intended-domain non-vacuity witness**: constructs a concrete probability space with
`Bool` context $C$, heteroscedastic conditional Gaussian price prior $\Pi \mid C = c \sim
\bigotimes_{t} \mathcal{N}(\mu_0(c)_t, v_0(c)_t)$ on $\mathbb{R}^2$, independent isotropic AWGN
$S = \Pi + \varepsilon$ ($\sigma = 1$), and the non-convex storage asset
`physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1`, jointly satisfying
`HasIsotropicAWGN`, `IsSubgaussianPriceLaw` (with $s = 5$), strict positivity and finiteness of
$I(S; \Pi \mid C)$, the AWGN capacity plug-in bound, conjugate posterior identification, and
Gaussian working-model Bayes attainment. -/
theorem exists_joint_gaussianCapacity_witness :
    let Ω := (Bool × (Fin 2 → ℝ)) × (Fin 2 → ℝ)
    ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (C : Ω → Bool) (π S ε : Ω → Fin 2 → ℝ)
      (μ₀ : Bool → Fin 2 → ℝ) (v₀ : Bool → Fin 2 → ℝ≥0)
      (vbar : Fin 2 → ℝ) (X : Set (Fin 2 → ℝ)),
      X = physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1 ∧
        IsCompact X ∧ X.Nonempty ∧ 0 < throughput X ∧
        μ₀ true ≠ μ₀ false ∧ v₀ true ≠ v₀ false ∧ (∀ b, v₀ b 0 ≠ v₀ b 1) ∧
        (∃ ω₁ ω₂, C ω₁ ≠ C ω₂) ∧
        HasIsotropicAWGN C π S ε 1 P ∧
        (∀ t : Fin 2, MemLp (fun ω ↦ π ω t) 2 P) ∧ Integrable π P ∧
        (∀ t : Fin 2, ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P ≤ vbar t) ∧
        IsSubgaussianPriceLaw P C π 5 ∧
        condDistrib π C P =ᵐ[P.map C]
          (fun c ↦ Measure.pi fun t ↦ gaussianReal (μ₀ c t) (v₀ c t)) ∧
        0 < InformationTheory.condMutualInfoRV S π C P ∧
        InformationTheory.condMutualInfoRV S π C P ≤
          ENNReal.ofReal (∑ t : Fin 2, 2⁻¹ * Real.log (1 + vbar t / 1 ^ 2)) ∧
        condDistrib π (fun ω ↦ (C ω, S ω)) P =ᵐ[P.map (fun ω ↦ (C ω, S ω))]
          (fun p ↦ ProbabilityTheory.diagonalGaussianPosteriorKernel (Fin 2)
            (μ₀ p.1) (v₀ p.1) (fun _ ↦ NNReal.mk (1 ^ 2) (sq_nonneg 1)) p.2) ∧
        P[π | sigmaSignalContext C S] =ᵐ[P]
          (fun ω t ↦ μ₀ (C ω) t +
            (v₀ (C ω) t : ℝ) / ((v₀ (C ω) t : ℝ) + 1 ^ 2) * (S ω t - μ₀ (C ω) t)) ∧
        expectedRevenue P
          (fun ω ↦ optSchedule X fun t ↦ μ₀ (C ω) t +
            (v₀ (C ω) t : ℝ) / ((v₀ (C ω) t : ℝ) + 1 ^ 2) * (S ω t - μ₀ (C ω) t))
          π = bayesValue X P C S π ∧
        bayesValue X P C S π - baselineValue X P C π ≤
          throughput X * 5 *
            Real.sqrt (2 * ∑ t : Fin 2, 2⁻¹ * Real.log (1 + vbar t / 1 ^ 2)) := by
  dsimp only
  let Ω := (Bool × (Fin 2 → ℝ)) × (Fin 2 → ℝ)
  let μ₀ : Bool → Fin 2 → ℝ := fun b ↦ if b then ![0, 0] else ![2, -2]
  let v₀ : Bool → Fin 2 → ℝ≥0 := fun b ↦ if b then ![1, 2] else ![3, 9]
  let vbar : Fin 2 → ℝ := ![2, 11 / 2]
  let PC : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
  have hPC : IsProbabilityMeasure PC := ⟨by
    simp only [PC, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let κ₀ : Kernel Bool (Fin 2 → ℝ) :=
    { toFun := fun b ↦ Measure.pi fun t ↦ gaussianReal (μ₀ b t) (v₀ b t)
      measurable' := Measurable.of_discrete }
  have hκ₀ : IsMarkovKernel κ₀ := ⟨fun b ↦ by dsimp [κ₀]; infer_instance⟩
  let νN : Measure (Fin 2 → ℝ) :=
    Measure.pi fun _ ↦ gaussianReal 0 (NNReal.mk (1 ^ 2) (sq_nonneg 1))
  have hνN : IsProbabilityMeasure νN := by dsimp [νN]; infer_instance
  let P : Measure Ω := (PC ⊗ₘ κ₀).prod νN
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let C : Ω → Bool := fun ω ↦ ω.1.1
  let π : Ω → Fin 2 → ℝ := fun ω ↦ ω.1.2
  let ε : Ω → Fin 2 → ℝ := fun ω ↦ ω.2
  let S : Ω → Fin 2 → ℝ := fun ω ↦ π ω + ε ω
  let X : Set (Fin 2 → ℝ) := physicalStorageSetWithExclusion (n := 2) 1 1 2 1 (1 / 2) 1
  have hX_comp : IsCompact X := isCompact_physicalStorageSetWithExclusion _ _ _ _ _ _
  have hX_ne : X.Nonempty :=
    physicalStorageSetWithExclusion_nonempty
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL_pos : 0 < throughput X :=
    throughput_physicalStorageSetWithExclusion_pos (n := 2) (le_refl 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hC : Measurable C := measurable_fst.comp measurable_fst
  have hπ : Measurable π := measurable_snd.comp measurable_fst
  have hε : Measurable ε := measurable_snd
  have hCπ_map : P.map (fun ω ↦ (C ω, π ω)) = PC ⊗ₘ κ₀ := by
    change P.map Prod.fst = _
    simp [P]
  have hC_map : P.map C = PC := by
    have h1 : P.map C = (P.map (fun ω ↦ (C ω, π ω))).fst := by
      rw [Measure.fst, Measure.map_map measurable_fst (hC.prodMk hπ)]
      rfl
    rw [h1, hCπ_map, Measure.fst_compProd]
  have hcond : condDistrib π C P =ᵐ[P.map C]
      fun c ↦ Measure.pi fun t ↦ gaussianReal (μ₀ c t) (v₀ c t) :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (κ := κ₀) hC hπ
      (by rw [hCπ_map, hC_map])
  have hind : IndepFun (fun ω ↦ (C ω, π ω)) ε P := indepFun_prod measurable_id measurable_id
  have hε_law : HasLaw ε νN P := by
    refine ⟨hε.aemeasurable, ?_⟩
    change P.map Prod.snd = _
    simp [P]
  have hawgn : HasIsotropicAWGN C π S ε 1 P :=
    ⟨by norm_num, hC, hπ, hε, rfl, hε_law, hind⟩
  have hπ_int : Integrable π P := by
    change Integrable (Prod.snd ∘ Prod.fst) P
    rw [← integrable_map_measure measurable_snd.aestronglyMeasurable measurable_fst.aemeasurable,
      show P.map Prod.fst = PC ⊗ₘ κ₀ from hCπ_map,
      Measure.integrable_compProd_iff measurable_snd.aestronglyMeasurable]
    exact ⟨Eventually.of_forall fun b ↦
      ProbabilityTheory.integrable_id_pi_gaussianReal (μ₀ b) (v₀ b), Integrable.of_finite⟩
  have hπ_mem2 : ∀ t : Fin 2, MemLp (fun ω ↦ π ω t) 2 P := fun t ↦ by
    refine (memLp_two_iff_integrable_sq
      ((measurable_pi_apply t).comp hπ).aestronglyMeasurable).mpr ?_
    have hmsq : Measurable fun q : Bool × (Fin 2 → ℝ) ↦ (q.2 t) ^ 2 :=
      ((measurable_pi_apply t).comp measurable_snd).pow_const 2
    change Integrable ((fun q : Bool × (Fin 2 → ℝ) ↦ (q.2 t) ^ 2) ∘ Prod.fst) P
    rw [← integrable_map_measure hmsq.aestronglyMeasurable measurable_fst.aemeasurable,
      show P.map Prod.fst = PC ⊗ₘ κ₀ from hCπ_map,
      Measure.integrable_compProd_iff hmsq.aestronglyMeasurable]
    exact ⟨Eventually.of_forall fun b ↦
      ((ProbabilityTheory.memLp_id_pi_gaussianReal (μ₀ b) (v₀ b) 2).eval t).integrable_sq,
      Integrable.of_finite⟩
  have hce_C : P[π | sigmaContext C] =ᵐ[P] fun ω ↦ μ₀ (C ω) := by
    have h1 := integral_condDistrib_context_ae_eq_condExp hC hπ_int
    have h2 : ∀ᵐ ω ∂P, condDistrib π C P (C ω) = κ₀ (C ω) :=
      ae_of_ae_map hC.aemeasurable hcond
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [← hω1, hω2]
    exact ProbabilityTheory.integral_id_pi_gaussianReal (μ₀ (C ω)) (v₀ (C ω))
  have hvar : ∀ t : Fin 2,
      ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P ≤ vbar t := fun t ↦ by
    have hcongr : ∫ ω, (π ω t - P[π | sigmaContext C] ω t) ^ 2 ∂P =
        ∫ ω, (π ω t - μ₀ (C ω) t) ^ 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hce_C] with ω hω
      rw [hω]
    have hμ₀_m : Measurable μ₀ := Measurable.of_discrete (α := Bool)
    have hmeas_res : Measurable fun q : Bool × (Fin 2 → ℝ) ↦ (q.2 t - μ₀ q.1 t) ^ 2 :=
      (((measurable_pi_apply t).comp measurable_snd).sub
        ((measurable_pi_apply t).comp (hμ₀_m.comp measurable_fst))).pow_const 2
    have hint_res : ∀ b : Bool,
        Integrable (fun x : Fin 2 → ℝ ↦ (x t - μ₀ b t) ^ 2) (κ₀ b) := fun b ↦
      (((ProbabilityTheory.memLp_id_pi_gaussianReal (μ₀ b) (v₀ b) 2).eval t).sub
        (memLp_const (μ₀ b t))).integrable_sq
    have hvar_b (b : Bool) :
        ∫ x : Fin 2 → ℝ, (x t - μ₀ b t) ^ 2 ∂(κ₀ b) = (v₀ b t : ℝ) := by
      have hmp := measurePreserving_eval (fun j ↦ gaussianReal (μ₀ b j) (v₀ b j)) t
      have hm_sq : Measurable (fun y : ℝ ↦ (y - μ₀ b t) ^ 2) :=
        (measurable_id.sub_const _).pow_const 2
      have heq : ∫ y : ℝ, (y - μ₀ b t) ^ 2 ∂gaussianReal (μ₀ b t) (v₀ b t) =
          ∫ x : Fin 2 → ℝ, (x t - μ₀ b t) ^ 2 ∂(κ₀ b) := by
        rw [← hmp.map_eq, integral_map (measurable_pi_apply t).aemeasurable
          hm_sq.aestronglyMeasurable]
        rfl
      have hmean : ∫ y : ℝ, y ∂gaussianReal (μ₀ b t) (v₀ b t) = μ₀ b t :=
        integral_id_gaussianReal
      have hgv := variance_id_gaussianReal (μ := μ₀ b t) (v := v₀ b t)
      rw [variance_eq_integral measurable_id.aemeasurable] at hgv
      simp only [id_eq] at hgv
      rw [hmean] at hgv
      exact heq.symm.trans hgv
    have hint_prod_res :
        Integrable (fun q : Bool × (Fin 2 → ℝ) ↦ (q.2 t - μ₀ q.1 t) ^ 2) (PC ⊗ₘ κ₀) := by
      rw [Measure.integrable_compProd_iff hmeas_res.aestronglyMeasurable]
      exact ⟨Eventually.of_forall fun b ↦ hint_res b, Integrable.of_finite⟩
    rw [hcongr]
    change ∫ ω, (fun q : Bool × (Fin 2 → ℝ) ↦ (q.2 t - μ₀ q.1 t) ^ 2) (C ω, π ω) ∂P ≤ vbar t
    rw [← integral_map (hC.prodMk hπ).aemeasurable hmeas_res.aestronglyMeasurable,
      hCπ_map, Measure.integral_compProd hint_prod_res]
    simp_rw [hvar_b]
    rw [integral_add_measure
        ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    fin_cases t <;> norm_num [v₀, vbar]
  have hsub : IsSubgaussianPriceLaw P C π 5 := by
    have hpi3 : (3 : ℝ) ≤ 10 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_d2])
    have h9 : (9 : ℝ) ≤ (10 / Real.pi) ^ 2 := by nlinarith
    have h5 : Real.pi / 2 * (10 / Real.pi) = 5 := by
      field_simp [Real.pi_ne_zero]
      norm_num
    rw [← h5]
    refine isSubgaussianPriceLaw_of_condDistrib_pi_gaussianReal
      (div_pos (by norm_num) Real.pi_pos) (Eventually.of_forall fun c t ↦ ?_) hcond
    have hv9 : (v₀ c t : ℝ) ≤ 9 := by cases c <;> fin_cases t <;> norm_num [v₀]
    exact hv9.trans h9
  have hI_pos : 0 < InformationTheory.condMutualInfoRV S π C P := by
    rw [InformationTheory.condMutualInfoRV_comm hawgn.measurable_signal.aemeasurable
      hπ.aemeasurable hC.aemeasurable, hawgn.signal_eq,
      InformationTheory.condMutualInfoRV_eq_lintegral_sampleCondMutualInfo
        (Y := fun ω ↦ π ω + ε ω) hπ.aemeasurable (hπ.add hε).aemeasurable hC.aemeasurable]
    have hae := InformationTheory.sampleCondMutualInfo_add_heteroscedastic_gaussian_ae
      hπ hε hC hε_law hind
    have hpos_c : ∀ c : Bool,
        0 < InformationTheory.channelMutualInfo (κ₀ c)
          (InformationTheory.heteroscedasticAwgnKernel (Fin 2)
            (fun _ ↦ NNReal.mk (1 ^ 2) (sq_nonneg 1))) := fun c ↦ by
      rw [show κ₀ c = Measure.pi fun t ↦ gaussianReal (μ₀ c t) (v₀ c t) from rfl,
        InformationTheory.channelMutualInfo_pi_gaussianReal_eq _ _
          (fun _ ↦ hawgn.noiseVar_ne_zero),
        ENNReal.ofReal_pos, Fin.sum_univ_two]
      cases c
      · have h0 : 0 < Real.log (1 + (3 : ℝ) / 1) := Real.log_pos (by norm_num)
        have h1 : 0 < Real.log (1 + (9 : ℝ) / 1) := Real.log_pos (by norm_num)
        simp only [v₀, Bool.false_eq_true, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, NNReal.coe_ofNat, NNReal.coe_mk, one_pow]
        linarith
      · have h0 : 0 < Real.log (1 + (1 : ℝ) / 1) := Real.log_pos (by norm_num)
        have h1 : 0 < Real.log (1 + (2 : ℝ) / 1) := Real.log_pos (by norm_num)
        simp only [v₀, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_mk, one_pow]
        linarith
    have hcongr_mi :
        ∫⁻ c, InformationTheory.sampleCondMutualInfo π (fun ω ↦ π ω + ε ω) C P c ∂(P.map C) =
          ∫⁻ c, InformationTheory.channelMutualInfo (κ₀ c)
            (InformationTheory.heteroscedasticAwgnKernel (Fin 2)
              (fun _ ↦ NNReal.mk (1 ^ 2) (sq_nonneg 1))) ∂PC := by
      rw [hC_map]
      refine lintegral_congr_ae ?_
      filter_upwards [hC_map ▸ hae, hC_map ▸ hcond] with c hc1 hc2
      rw [hc1, hc2]
      rfl
    rw [hcongr_mi]
    simp only [PC, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]
    exact lt_of_lt_of_le
      (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) (hpos_c true).ne')
      le_self_add
  have hv₀_ne : ∀ᵐ c ∂(P.map C), ∀ t : Fin 2, v₀ c t ≠ 0 :=
    Eventually.of_forall fun c t ↦ by cases c <;> fin_cases t <;> norm_num [v₀]
  refine ⟨P, hP, C, π, S, ε, μ₀, v₀, vbar, X, rfl, hX_comp, hX_ne, hL_pos,
    fun h ↦ by have h0 := congrFun h 0; simp [μ₀] at h0,
    fun h ↦ by have h0 := congrFun h 0; simp [v₀] at h0,
    fun b h ↦ by
      have hc := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h
      cases b <;> norm_num [v₀] at hc,
    ⟨((false, 0), 0), ((true, 0), 0), by decide⟩,
    hawgn, hπ_mem2, hπ_int, hvar, hsub, hcond, hI_pos,
    condMutualInfoRV_awgn_heteroscedastic_le hawgn hπ_mem2 hvar,
    gaussianWorkingPosterior_eq hawgn Measurable.of_discrete Measurable.of_discrete hv₀_ne hcond,
    condExp_gaussianWorkingModel_eq hawgn Measurable.of_discrete Measurable.of_discrete
      hv₀_ne hcond hπ_int,
    bayesValue_gaussianWorkingModel hX_comp hX_ne hawgn Measurable.of_discrete
      Measurable.of_discrete hv₀_ne hcond hπ_int,
    euros_per_nat_bound_awgn_heteroscedastic hX_comp hX_ne hawgn hπ_mem2 hvar hsub⟩

end NonVacuity

end Papers.arxiv_2608_08377
