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

public import Papers.arxiv_2608_08377.GaussianCapacity

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Plug-In Decision Rules and Large-Noise Convergence

This module formalizes Section V.C ("Three decision rules"), Section VI.C (large-noise convergence
of shrinkage plug-in policies to climatology), and Section VI.H (pre-registered convergence check)
of Brieuc Le Roux-Tardif, *Price Information Is Not Enough: Ordering and Decision Rules in Storage
Bidding* (`arXiv:2608.08377v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_08377.naiveBid`, `Papers.arxiv_2608_08377.pooledShrinkageBid`,
  `Papers.arxiv_2608_08377.heteroscedasticShrinkageBid`: the three Section V.C plug-in price
  estimators (naive signal, pooled-variance Gaussian linear shrinkage, and
  interval-heteroscedastic Gaussian linear shrinkage), measurability of the induced
  `optSchedule X` rules, and the bridge to `ProbabilityTheory.diagonalGaussianPosteriorMean`.
* `Papers.arxiv_2608_08377.tendsto_shrinkageBid_atTop`,
  `Papers.arxiv_2608_08377.tendsto_expectedRevenue_shrinkage_eq_baselineValue`: pointwise and
  expected-revenue convergence of heteroscedastic shrinkage plug-in policies to the climatological
  value $V_0$ as $\sigma \to \infty$, proved for arbitrary compact nonempty feasible sets $X$
  without any unique-argmax assumption.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators Matrix

namespace Papers.arxiv_2608_08377

/-! ### Section V.C: Naive, pooled shrinkage, and heteroscedastic shrinkage decision rules -/

section ThreeDecisionRules

variable {n : ℕ} {Ctx : Type*} [MeasurableSpace Ctx]

/-- Naive plug-in price bid rule $\hat p^{\mathrm{naive}}(s) = s$, bidding the raw signal
directly as a price vector without shrinkage (Section V.C, lines 440–441). -/
def naiveBid (s : Fin n → ℝ) : Fin n → ℝ := s

/-- Definitional unfolding of `naiveBid`. -/
theorem naiveBid_def (s : Fin n → ℝ) : naiveBid s = s := by rfl

/-- Coordinatewise evaluation of `naiveBid`. -/
@[simp, grind =]
theorem naiveBid_apply (s : Fin n → ℝ) (t : Fin n) : naiveBid s t = s t := by rfl

/-- Borel measurability of `naiveBid`. -/
theorem measurable_naiveBid : Measurable (naiveBid : (Fin n → ℝ) → Fin n → ℝ) :=
  measurable_id

/-- Pooled-variance Gaussian linear shrinkage bid rule
$\hat p^{\mathrm{pool}}_t = \mu_{0,t} + \frac{\bar v}{\bar v + \sigma^2}(s_t - \mu_{0,t})$
shrinking signal $s$ towards climatology $\mu_0$ with pooled residual variance $\bar v$ and noise
variance $\sigma^2$ (Section V.C, lines 442–444). -/
noncomputable def pooledShrinkageBid (μ₀ : Fin n → ℝ) (vbar σ2 : ℝ) (s : Fin n → ℝ) :
    Fin n → ℝ :=
  fun t ↦ μ₀ t + (vbar / (vbar + σ2)) * (s t - μ₀ t)

/-- Definitional unfolding of `pooledShrinkageBid`. -/
theorem pooledShrinkageBid_def (μ₀ : Fin n → ℝ) (vbar σ2 : ℝ) (s : Fin n → ℝ) :
    pooledShrinkageBid μ₀ vbar σ2 s =
      fun t ↦ μ₀ t + (vbar / (vbar + σ2)) * (s t - μ₀ t) := by rfl

/-- Coordinatewise evaluation of `pooledShrinkageBid`. -/
@[simp, grind =]
theorem pooledShrinkageBid_apply (μ₀ : Fin n → ℝ) (vbar σ2 : ℝ) (s : Fin n → ℝ) (t : Fin n) :
    pooledShrinkageBid μ₀ vbar σ2 s t = μ₀ t + (vbar / (vbar + σ2)) * (s t - μ₀ t) := by rfl

/-- Heteroscedastic Gaussian linear shrinkage bid rule
$\hat p^{\mathrm{het}}_t = \mu_{0,t} + \frac{v_t}{v_t + \sigma^2}(s_t - \mu_{0,t})$ using
per-interval residual variances $v : \mathrm{Fin}\,n \to \mathbb{R}$ and noise variance $\sigma^2$
(Section V.C, lines 445–447). -/
noncomputable def heteroscedasticShrinkageBid (μ₀ v : Fin n → ℝ) (σ2 : ℝ) (s : Fin n → ℝ) :
    Fin n → ℝ :=
  fun t ↦ μ₀ t + (v t / (v t + σ2)) * (s t - μ₀ t)

/-- Definitional unfolding of `heteroscedasticShrinkageBid`. -/
theorem heteroscedasticShrinkageBid_def (μ₀ v : Fin n → ℝ) (σ2 : ℝ) (s : Fin n → ℝ) :
    heteroscedasticShrinkageBid μ₀ v σ2 s =
      fun t ↦ μ₀ t + (v t / (v t + σ2)) * (s t - μ₀ t) := by rfl

/-- Coordinatewise evaluation of `heteroscedasticShrinkageBid`. -/
@[simp, grind =]
theorem heteroscedasticShrinkageBid_apply (μ₀ v : Fin n → ℝ) (σ2 : ℝ) (s : Fin n → ℝ)
    (t : Fin n) :
    heteroscedasticShrinkageBid μ₀ v σ2 s t =
      μ₀ t + (v t / (v t + σ2)) * (s t - μ₀ t) := by rfl

/-- When all interval residual variances equal a constant $\bar v$, `heteroscedasticShrinkageBid`
reduces to `pooledShrinkageBid`. -/
theorem heteroscedasticShrinkageBid_const (μ₀ : Fin n → ℝ) (vbar σ2 : ℝ) (s : Fin n → ℝ) :
    heteroscedasticShrinkageBid μ₀ (fun _ ↦ vbar) σ2 s =
      pooledShrinkageBid μ₀ vbar σ2 s := by rfl

/-- At zero noise variance (`σ2 = 0`), pooled shrinkage with `vbar ≠ 0` reduces to `naiveBid`. -/
theorem pooledShrinkageBid_zero_noise (μ₀ : Fin n → ℝ) {vbar : ℝ} (hv : vbar ≠ 0)
    (s : Fin n → ℝ) :
    pooledShrinkageBid μ₀ vbar 0 s = naiveBid s := by
  ext t
  simp [pooledShrinkageBid_apply, div_self hv]

/-- At zero noise variance (`σ2 = 0`), heteroscedastic shrinkage with nonzero coordinate variances
reduces to `naiveBid`. -/
theorem heteroscedasticShrinkageBid_zero_noise (μ₀ : Fin n → ℝ) {v : Fin n → ℝ}
    (hv : ∀ t, v t ≠ 0) (s : Fin n → ℝ) :
    heteroscedasticShrinkageBid μ₀ v 0 s = naiveBid s := by
  ext t
  simp [heteroscedasticShrinkageBid_apply, div_self (hv t)]

/-- Bridge from `heteroscedasticShrinkageBid` to `ProbabilityTheory.diagonalGaussianPosteriorMean`
with `ℝ≥0` variances. -/
theorem heteroscedasticShrinkageBid_eq_diagonalGaussianPosteriorMean (μ₀ : Fin n → ℝ)
    (v₀ : Fin n → ℝ≥0) (σ2 : ℝ≥0) (s : Fin n → ℝ) :
    heteroscedasticShrinkageBid μ₀ (fun t ↦ (v₀ t : ℝ)) (σ2 : ℝ) s =
      ProbabilityTheory.diagonalGaussianPosteriorMean μ₀ v₀ (fun _ ↦ σ2) s := by
  ext t
  simp [heteroscedasticShrinkageBid_apply, ProbabilityTheory.diagonalGaussianPosteriorMean_apply]

/-- Bridge from `pooledShrinkageBid` to `ProbabilityTheory.diagonalGaussianPosteriorMean` with
isotropic `ℝ≥0` variances. -/
theorem pooledShrinkageBid_eq_diagonalGaussianPosteriorMean (μ₀ : Fin n → ℝ) (vbar σ2 : ℝ≥0)
    (s : Fin n → ℝ) :
    pooledShrinkageBid μ₀ (vbar : ℝ) (σ2 : ℝ) s =
      ProbabilityTheory.diagonalGaussianPosteriorMean μ₀ (fun _ ↦ vbar) (fun _ ↦ σ2) s := by
  ext t
  simp [pooledShrinkageBid_apply, ProbabilityTheory.diagonalGaussianPosteriorMean_apply]

/-- Joint Borel measurability of `heteroscedasticShrinkageBid` with respect to `(C, S)` when `μ₀`
and `v` are measurable. -/
theorem measurable_heteroscedasticShrinkageBid_pair {μ₀ v : Ctx → Fin n → ℝ} (hμ₀ : Measurable μ₀)
    (hv : Measurable v) (σ2 : ℝ) :
    Measurable fun p : Ctx × (Fin n → ℝ) ↦
      heteroscedasticShrinkageBid (μ₀ p.1) (v p.1) σ2 p.2 := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  simp only [heteroscedasticShrinkageBid_apply]
  have hμt : Measurable fun p : Ctx × (Fin n → ℝ) ↦ μ₀ p.1 t :=
    (measurable_pi_apply t).comp (hμ₀.comp measurable_fst)
  have hvt : Measurable fun p : Ctx × (Fin n → ℝ) ↦ v p.1 t :=
    (measurable_pi_apply t).comp (hv.comp measurable_fst)
  have hst : Measurable fun p : Ctx × (Fin n → ℝ) ↦ p.2 t :=
    (measurable_pi_apply t).comp measurable_snd
  exact hμt.add ((hvt.div (hvt.add measurable_const)).mul (hst.sub hμt))

/-- Borel measurability of `s ↦ heteroscedasticShrinkageBid μ₀ v σ2 s`. -/
theorem measurable_heteroscedasticShrinkageBid (μ₀ v : Fin n → ℝ) (σ2 : ℝ) :
    Measurable (heteroscedasticShrinkageBid μ₀ v σ2) := by
  refine measurable_pi_iff.mpr fun t ↦ ?_
  simp only [heteroscedasticShrinkageBid_apply]
  exact measurable_const.add (measurable_const.mul ((measurable_pi_apply t).sub measurable_const))

/-- Joint Borel measurability of `pooledShrinkageBid` with respect to `(C, S)` when `μ₀` is
measurable. -/
theorem measurable_pooledShrinkageBid_pair {μ₀ : Ctx → Fin n → ℝ} (hμ₀ : Measurable μ₀)
    (vbar σ2 : ℝ) :
    Measurable fun p : Ctx × (Fin n → ℝ) ↦ pooledShrinkageBid (μ₀ p.1) vbar σ2 p.2 := by
  simpa only [← heteroscedasticShrinkageBid_const] using
    measurable_heteroscedasticShrinkageBid_pair hμ₀ measurable_const σ2

/-- Borel measurability of `s ↦ pooledShrinkageBid μ₀ vbar σ2 s`. -/
theorem measurable_pooledShrinkageBid (μ₀ : Fin n → ℝ) (vbar σ2 : ℝ) :
    Measurable (pooledShrinkageBid μ₀ vbar σ2) :=
  measurable_heteroscedasticShrinkageBid μ₀ (fun _ ↦ vbar) σ2

/-- Borel measurability of the naive plug-in schedule rule `s ↦ optSchedule X (naiveBid s)`. -/
theorem measurable_optSchedule_naiveBid {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) :
    Measurable fun s : Fin n → ℝ ↦ optSchedule X (naiveBid s) :=
  (measurable_optSchedule hX_comp hX_ne).comp measurable_naiveBid

/-- Joint Borel measurability of the pooled-shrinkage plug-in schedule rule
`(c, s) ↦ optSchedule X (pooledShrinkageBid (μ₀ c) vbar σ2 s)`. -/
theorem measurable_optSchedule_pooledShrinkageBid {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) {μ₀ : Ctx → Fin n → ℝ} (hμ₀ : Measurable μ₀) (vbar σ2 : ℝ) :
    Measurable fun p : Ctx × (Fin n → ℝ) ↦
      optSchedule X (pooledShrinkageBid (μ₀ p.1) vbar σ2 p.2) :=
  (measurable_optSchedule hX_comp hX_ne).comp (measurable_pooledShrinkageBid_pair hμ₀ vbar σ2)

/-- Joint Borel measurability of the heteroscedastic-shrinkage plug-in schedule rule
`(c, s) ↦ optSchedule X (heteroscedasticShrinkageBid (μ₀ c) (v c) σ2 s)`. -/
theorem measurable_optSchedule_heteroscedasticShrinkageBid {X : Set (Fin n → ℝ)}
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty) {μ₀ v : Ctx → Fin n → ℝ}
    (hμ₀ : Measurable μ₀) (hv : Measurable v) (σ2 : ℝ) :
    Measurable fun p : Ctx × (Fin n → ℝ) ↦
      optSchedule X (heteroscedasticShrinkageBid (μ₀ p.1) (v p.1) σ2 p.2) :=
  (measurable_optSchedule hX_comp hX_ne).comp
    (measurable_heteroscedasticShrinkageBid_pair hμ₀ hv σ2)

/-- `sigmaSignalContext C S`-measurability of the heteroscedastic-shrinkage plug-in policy. -/
theorem measurable_sigmaSignalContext_optSchedule_heteroscedasticShrinkageBid
    {Ω : Type*} {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) {C : Ω → Ctx} {S : Ω → Fin n → ℝ}
    {μ₀ v : Ctx → Fin n → ℝ} (hμ₀ : Measurable μ₀) (hv : Measurable v) (σ2 : ℝ) :
    Measurable[sigmaSignalContext C S] fun ω ↦
      optSchedule X (heteroscedasticShrinkageBid (μ₀ (C ω)) (v (C ω)) σ2 (S ω)) :=
  measurable_comp_sigmaSignalContext
    (measurable_optSchedule_heteroscedasticShrinkageBid hX_comp hX_ne hμ₀ hv σ2)

end ThreeDecisionRules

/-! ### Section VI.C & VI.H: Pointwise and expected-revenue large-noise convergence -/

section LargeNoiseConvergence

variable {n : ℕ} {Ω Ctx : Type*} [MeasurableSpace Ω] [MeasurableSpace Ctx]

/-- Large-noise pointwise convergence of `pooledShrinkageBid μ₀ vbar σ2 s` to `μ₀` as
`σ2 → +∞` (Section VI.C, lines 513–517). -/
theorem tendsto_pooledShrinkageBid_atTop (μ₀ : Fin n → ℝ) (vbar : ℝ) (s : Fin n → ℝ) :
    Tendsto (fun σ2 : ℝ ↦ pooledShrinkageBid μ₀ vbar σ2 s) atTop (𝓝 μ₀) := by
  rw [tendsto_pi_nhds]
  intro t
  have hdenom : Tendsto (fun σ2 : ℝ ↦ vbar + σ2) atTop atTop :=
    tendsto_atTop_add_const_left atTop vbar tendsto_id
  have hweight : Tendsto (fun σ2 : ℝ ↦ vbar / (vbar + σ2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hdenom)
  have hprod : Tendsto (fun σ2 : ℝ ↦ (vbar / (vbar + σ2)) * (s t - μ₀ t)) atTop (𝓝 0) := by
    simpa using hweight.mul tendsto_const_nhds
  simpa [pooledShrinkageBid_apply] using tendsto_const_nhds.add hprod

/-- Large-noise pointwise convergence of `heteroscedasticShrinkageBid μ₀ v σ2 s` to `μ₀` as
`σ2 → +∞` (Section VI.C, lines 513–517). -/
theorem tendsto_heteroscedasticShrinkageBid_atTop (μ₀ v : Fin n → ℝ) (s : Fin n → ℝ) :
    Tendsto (fun σ2 : ℝ ↦ heteroscedasticShrinkageBid μ₀ v σ2 s) atTop (𝓝 μ₀) := by
  rw [tendsto_pi_nhds]
  intro t
  simpa [heteroscedasticShrinkageBid_apply, pooledShrinkageBid_apply] using
    (tendsto_pi_nhds.mp (tendsto_pooledShrinkageBid_atTop μ₀ (v t) s) t)

/-- Large-noise pointwise convergence of `pooledShrinkageBid μ₀ vbar (σ ^ 2) s` to `μ₀` as
`σ → +∞`. -/
theorem tendsto_pooledShrinkageBid_sq_atTop (μ₀ : Fin n → ℝ) (vbar : ℝ) (s : Fin n → ℝ) :
    Tendsto (fun σ : ℝ ↦ pooledShrinkageBid μ₀ vbar (σ ^ 2) s) atTop (𝓝 μ₀) :=
  (tendsto_pooledShrinkageBid_atTop μ₀ vbar s).comp (tendsto_pow_atTop (by norm_num))

/-- Large-noise pointwise convergence of `heteroscedasticShrinkageBid μ₀ v (σ ^ 2) s` to `μ₀` as
`σ → +∞`. -/
theorem tendsto_heteroscedasticShrinkageBid_sq_atTop (μ₀ v : Fin n → ℝ) (s : Fin n → ℝ) :
    Tendsto (fun σ : ℝ ↦ heteroscedasticShrinkageBid μ₀ v (σ ^ 2) s) atTop (𝓝 μ₀) :=
  (tendsto_heteroscedasticShrinkageBid_atTop μ₀ v s).comp (tendsto_pow_atTop (by norm_num))

/-- Bundled large-noise pointwise convergence of both pooled and heteroscedastic shrinkage bids to
the climatological mean `μ₀` both in `σ2 → +∞` and at `σ ^ 2` as `σ → +∞` (Section VI.C,
lines 513–517). -/
theorem tendsto_shrinkageBid_atTop (μ₀ v : Fin n → ℝ) (vbar : ℝ) (s : Fin n → ℝ) :
    Tendsto (fun σ2 : ℝ ↦ pooledShrinkageBid μ₀ vbar σ2 s) atTop (𝓝 μ₀) ∧
      Tendsto (fun σ2 : ℝ ↦ heteroscedasticShrinkageBid μ₀ v σ2 s) atTop (𝓝 μ₀) ∧
      Tendsto (fun σ : ℝ ↦ pooledShrinkageBid μ₀ vbar (σ ^ 2) s) atTop (𝓝 μ₀) ∧
      Tendsto (fun σ : ℝ ↦ heteroscedasticShrinkageBid μ₀ v (σ ^ 2) s) atTop (𝓝 μ₀) :=
  ⟨tendsto_pooledShrinkageBid_atTop μ₀ vbar s,
    tendsto_heteroscedasticShrinkageBid_atTop μ₀ v s,
    tendsto_pooledShrinkageBid_sq_atTop μ₀ vbar s,
    tendsto_heteroscedasticShrinkageBid_sq_atTop μ₀ v s⟩

private lemma tendsto_heteroscedasticShrinkageBid_linearSignal_atTop
    (μ₀ v z : Fin n → ℝ) :
    Tendsto (fun σ : ℝ ↦ heteroscedasticShrinkageBid μ₀ v (σ ^ 2) (σ • z)) atTop (𝓝 μ₀) := by
  rw [tendsto_pi_nhds]
  intro t
  have hinv : Tendsto (fun σ : ℝ ↦ σ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hdenom : Tendsto (fun σ : ℝ ↦ v t * (σ⁻¹ ^ 2) + 1) atTop (𝓝 (v t * 0 ^ 2 + 1)) :=
    (tendsto_const_nhds.mul (hinv.pow 2)).add tendsto_const_nhds
  have hratio : Tendsto (fun σ : ℝ ↦ (v t * σ⁻¹) / (v t * σ⁻¹ ^ 2 + 1)) atTop (𝓝 0) := by
    have h : Tendsto (fun σ : ℝ ↦ (v t * σ⁻¹) / (v t * σ⁻¹ ^ 2 + 1)) atTop
        (𝓝 ((v t * 0) / (v t * 0 ^ 2 + 1))) :=
      (tendsto_const_nhds.mul hinv).div hdenom (by norm_num)
    rwa [mul_zero, zero_div] at h
  have hterm1 : Tendsto (fun σ : ℝ ↦ (v t * σ / (v t + σ ^ 2)) * z t) atTop (𝓝 0) := by
    have hev : (fun σ : ℝ ↦ (v t * σ⁻¹) / (v t * σ⁻¹ ^ 2 + 1)) =ᶠ[atTop]
        fun σ : ℝ ↦ v t * σ / (v t + σ ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
      field_simp [hσ.ne']
    simpa using (hratio.congr' hev).mul tendsto_const_nhds
  have hw : Tendsto (fun σ : ℝ ↦ v t / (v t + σ ^ 2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (v t)
        (tendsto_pow_atTop (by norm_num))))
  have hrew : ∀ σ : ℝ, heteroscedasticShrinkageBid μ₀ v (σ ^ 2) (σ • z) t =
      μ₀ t + (v t * σ / (v t + σ ^ 2)) * z t - (v t / (v t + σ ^ 2)) * μ₀ t := fun σ ↦ by
    simp only [heteroscedasticShrinkageBid_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hrew]
  simpa using (tendsto_const_nhds.add hterm1).sub (hw.mul tendsto_const_nhds)

private lemma abs_revenue_optSchedule_le {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) (q p : Fin n → ℝ) :
    |revenue (optSchedule X q) p| ≤ throughput X * ‖p‖ :=
  (abs_revenue_le_l1Norm_mul_norm _ _).trans
    (mul_le_mul_of_nonneg_right
      (l1Norm_le_throughput hX_comp (optSchedule_mem hX_comp hX_ne q)) (norm_nonneg _))

private lemma abs_revenue_optSchedule_sub_supportFun_le {X : Set (Fin n → ℝ)}
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty) (pHat p₀ : Fin n → ℝ) :
    |revenue (optSchedule X pHat) p₀ - supportFun X p₀| ≤
      2 * throughput X * ‖pHat - p₀‖ := by
  have hrev_le := revenue_le_supportFun hX_comp (optSchedule_mem hX_comp hX_ne pHat) p₀
  have h1 : supportFun X p₀ - supportFun X pHat ≤ throughput X * ‖pHat - p₀‖ := by
    rw [norm_sub_rev pHat p₀]
    exact (le_abs_self _).trans (abs_supportFun_sub_le hX_comp hX_ne p₀ pHat)
  have h2 : revenue (optSchedule X pHat) pHat - revenue (optSchedule X pHat) p₀ ≤
      throughput X * ‖pHat - p₀‖ := by
    rw [← revenue_sub_right]
    exact (le_abs_self _).trans (abs_revenue_optSchedule_le hX_comp hX_ne pHat (pHat - p₀))
  have hopt := revenue_optSchedule hX_comp hX_ne pHat
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hrev_le)]
  linarith

private lemma measurable_revenue_pair {α : Type*} [MeasurableSpace α]
    {g h : α → Fin n → ℝ} (hg : Measurable g) (hh : Measurable h) :
    Measurable fun a ↦ revenue (g a) (h a) := by
  simp_rw [revenue_eq_sum]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    ((measurable_pi_apply t).comp hg).mul ((measurable_pi_apply t).comp hh)

private lemma map_pi_gaussian_const_add (a : Fin n → ℝ) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (fun z ↦ a + z) =
      Measure.pi fun t : Fin n ↦ gaussianReal (a t) 1 := by
  change (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (fun z t ↦ (a t + ·) (z t)) = _
  rw [Measure.pi_map_pi fun t ↦ (measurable_const_add (a t)).aemeasurable]
  congr 1; funext t; rw [ProbabilityTheory.gaussianReal_map_const_add, zero_add]

private lemma norm_integral_revenue_optSchedule_le {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X)
    (hX_ne : X.Nonempty) {ν : Measure (Fin n → ℝ)} [IsProbabilityMeasure ν]
    {q : (Fin n → ℝ) → Fin n → ℝ} (hq : Measurable q) (p : Fin n → ℝ) :
    ‖∫ z, revenue (optSchedule X (q z)) p ∂ν‖ ≤ throughput X * ‖p‖ := by
  rw [Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans ?_
  have hint : Integrable (fun z ↦ |revenue (optSchedule X (q z)) p|) ν :=
    (integrable_const (throughput X * ‖p‖)).mono'
      (continuous_abs.measurable.comp ((continuous_revenue_left p).measurable.comp
        ((measurable_optSchedule hX_comp hX_ne).comp hq))).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact abs_revenue_optSchedule_le hX_comp hX_ne (q z) p)
  exact (integral_mono hint (integrable_const _) fun z ↦
    abs_revenue_optSchedule_le hX_comp hX_ne (q z) p).trans_eq (by simp)

private lemma abs_integral_sub_integral_le_mul_tvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {h : α → ℝ} (hh_meas : Measurable h) {B : ℝ} (hh_bound : ∀ x, |h x| ≤ B) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ B * tvDist μ ν := by
  have hh_int : ∀ (τ : Measure α) [IsFiniteMeasure τ], Integrable h τ := fun τ _ ↦
    (integrable_const B).mono' hh_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hh_bound x)
  have hpart : ∀ (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
      {t : Set α}, μ₁.restrict t ≤ μ₂.restrict t →
      |∫ x in t, h x ∂μ₁ - ∫ x in t, h x ∂μ₂| ≤ B * (μ₂.real t - μ₁.real t) := by
    intro μ₁ μ₂ _ _ t ht
    let δ : Measure α := μ₂.restrict t - μ₁.restrict t
    have hδ_fin : IsFiniteMeasure δ := isFiniteMeasure_of_le (μ₂.restrict t) Measure.sub_le
    have hadd : ∫ x in t, h x ∂μ₂ = ∫ x, h x ∂δ + ∫ x in t, h x ∂μ₁ := by
      calc ∫ x in t, h x ∂μ₂
          = ∫ x, h x ∂(δ + μ₁.restrict t) := by rw [Measure.sub_add_cancel_of_le ht]
        _ = ∫ x, h x ∂δ + ∫ x in t, h x ∂μ₁ :=
            integral_add_measure (hh_int δ) (hh_int (μ₁.restrict t))
    have hδ_real : δ.real univ = μ₂.real t - μ₁.real t := by
      have hle : μ₁ t ≤ μ₂ t := by simpa using ht univ
      simp only [δ, Measure.real, Measure.sub_apply .univ ht, Measure.restrict_apply_univ]
      exact ENNReal.toReal_sub_of_le hle (measure_ne_top μ₂ t)
    rw [abs_sub_comm, show ∫ x in t, h x ∂μ₂ - ∫ x in t, h x ∂μ₁ = ∫ x, h x ∂δ by linarith]
    calc |∫ x, h x ∂δ|
        ≤ ∫ x, |h x| ∂δ := abs_integral_le_integral_abs
      _ ≤ ∫ _, B ∂δ := integral_mono (hh_int δ).abs (integrable_const B) hh_bound
      _ = B * (μ₂.real t - μ₁.real t) := by
          rw [integral_const, smul_eq_mul, hδ_real, mul_comm]
  obtain ⟨s, hs⟩ := MeasureTheory.exists_isHahnDecomposition μ ν
  have hs_meas : MeasurableSet s := hs.measurableSet
  have hsplit : ∫ x, h x ∂μ - ∫ x, h x ∂ν =
      (∫ x in s, h x ∂μ - ∫ x in s, h x ∂ν) +
        (∫ x in sᶜ, h x ∂μ - ∫ x in sᶜ, h x ∂ν) := by
    rw [← integral_add_compl hs_meas (hh_int μ), ← integral_add_compl hs_meas (hh_int ν)]
    ring
  calc |∫ x, h x ∂μ - ∫ x, h x ∂ν|
      = |(∫ x in s, h x ∂μ - ∫ x in s, h x ∂ν) +
          (∫ x in sᶜ, h x ∂μ - ∫ x in sᶜ, h x ∂ν)| := by rw [hsplit]
    _ ≤ |∫ x in s, h x ∂μ - ∫ x in s, h x ∂ν| +
          |∫ x in sᶜ, h x ∂μ - ∫ x in sᶜ, h x ∂ν| := abs_add_le _ _
    _ ≤ B * (ν.real s - μ.real s) + B * (μ.real sᶜ - ν.real sᶜ) := by
        refine add_le_add (hpart μ ν hs.le_on) ?_
        rw [abs_sub_comm]
        exact hpart ν μ hs.ge_on_compl
    _ = B * (ν.real s - μ.real s + (μ.real sᶜ - ν.real sᶜ)) := by ring
    _ = B * tvDist μ ν := by rw [hs.tvDist_eq]

/-- **Pre-registered large-noise convergence check** (Section VI.C, lines 513–517; Section VI.H,
line 686): for **any** compact nonempty feasible set $X \subset \mathbb{R}^n$ (without any
unique-argmax assumption), any probability space $(\Omega, P)$, measurable context $C$, integrable
prices $\Pi$, isotropic standard normal innovation $Z \sim \mathcal{N}(0, I_n)$ independent of
$(C, \Pi)$, and measurable context mean/variance maps $\mu_0, v$ with $\mu_0(C) = \mathbb{E}[\Pi
\mid C]$ almost surely, the expected revenue of the heteroscedastic shrinkage plug-in rule
converges to the climatological bidder value $V_0 = \mathbb{E}[h_X(\mathbb{E}[\Pi \mid C])]$ as
$\sigma \to \infty$. -/
theorem tendsto_expectedRevenue_shrinkage_eq_baselineValue
    {X : Set (Fin n → ℝ)} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → Ctx} (hC : Measurable C)
    {π : Ω → Fin n → ℝ} (hπ_int : Integrable π P)
    {Z : Ω → Fin n → ℝ} (hZ_meas : Measurable Z)
    (hZ_law : HasLaw Z (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) P)
    (hIndep : IndepFun (fun ω ↦ (C ω, π ω)) Z P)
    {μ₀ v : Ctx → Fin n → ℝ} (hμ₀ : Measurable μ₀) (hv : Measurable v)
    (hμ₀_eq : (fun ω ↦ μ₀ (C ω)) =ᵐ[P] P[π | sigmaContext C]) :
    Tendsto (fun σ : ℝ ↦
      expectedRevenue P (fun ω ↦
        optSchedule X (heteroscedasticShrinkageBid (μ₀ (C ω)) (v (C ω)) (σ ^ 2)
          (π ω + σ • Z ω))) π)
      atTop (𝓝 (baselineValue X P C π)) := by
  let π' : Ω → Fin n → ℝ := hπ_int.aemeasurable.mk π
  have hπ'_ae : π =ᵐ[P] π' := hπ_int.aemeasurable.ae_eq_mk
  have hπ'_meas : Measurable π' := hπ_int.aemeasurable.measurable_mk
  have hπ'_int : Integrable π' P := hπ_int.congr hπ'_ae
  have hIndep' : IndepFun (fun ω ↦ (C ω, π' ω)) Z P :=
    hIndep.congr (hπ'_ae.mono fun ω hω ↦ by simp [hω]) EventuallyEq.rfl
  have hμ₀_eq' : (fun ω ↦ μ₀ (C ω)) =ᵐ[P] P[π' | sigmaContext C] :=
    hμ₀_eq.trans (condExp_congr_ae hπ'_ae)
  have hexp_congr : ∀ σ : ℝ,
      expectedRevenue P (fun ω ↦ optSchedule X (heteroscedasticShrinkageBid
        (μ₀ (C ω)) (v (C ω)) (σ ^ 2) (π ω + σ • Z ω))) π =
      expectedRevenue P (fun ω ↦ optSchedule X (heteroscedasticShrinkageBid
        (μ₀ (C ω)) (v (C ω)) (σ ^ 2) (π' ω + σ • Z ω))) π' := fun σ ↦
    expectedRevenue_congr_ae (hπ'_ae.mono fun ω hω ↦ by simp [hω]) hπ'_ae
  have hbase_congr : baselineValue X P C π = baselineValue X P C π' := by
    rw [baselineValue_def, baselineValue_def]
    exact integral_congr_ae
      ((condExp_congr_ae (m := sigmaContext C) hπ'_ae).mono fun _ hω ↦
        congrArg (supportFun X) hω)
  simp_rw [hexp_congr]
  rw [hbase_congr]
  let νZ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hνZ : IsProbabilityMeasure νZ := by dsimp [νZ]; infer_instance
  let ψ : ℝ → Ctx → (Fin n → ℝ) → Fin n → ℝ :=
    fun σ c s ↦ optSchedule X (heteroscedasticShrinkageBid (μ₀ c) (v c) (σ ^ 2) s)
  have hψ_meas : ∀ σ : ℝ, Measurable (Function.uncurry (ψ σ)) := fun σ ↦
    measurable_optSchedule_heteroscedasticShrinkageBid hX_comp hX_ne hμ₀ hv (σ ^ 2)
  have hCπ_meas : Measurable (fun ω ↦ (C ω, π' ω)) := hC.prodMk hπ'_meas
  let qmap : Ω × (Fin n → ℝ) → (Ctx × (Fin n → ℝ)) × (Fin n → ℝ) :=
    fun q ↦ ((C q.1, π' q.1), q.2)
  have hqmap : Measurable qmap := (hCπ_meas.comp measurable_fst).prodMk measurable_snd
  have hmap_prod : P.map (fun ω ↦ ((C ω, π' ω), Z ω)) = (P.prod νZ).map qmap := by
    rw [hIndep'.map_prod_eq_prod_map_map hCπ_meas.aemeasurable hZ_meas.aemeasurable,
      hZ_law.map_eq]
    conv_lhs =>
      rw [show (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = νZ from rfl,
        ← Measure.map_id (μ := νZ), Measure.map_prod_map P νZ hCπ_meas measurable_id]
    rfl
  let L : ℝ := throughput X
  have hL_nn : 0 ≤ L := throughput_nonneg hX_comp hX_ne
  let F : ℝ → Ω × (Fin n → ℝ) → ℝ :=
    fun σ q ↦ revenue (ψ σ (C q.1) (π' q.1 + σ • q.2)) (π' q.1)
  let G : ℝ → Ω × (Fin n → ℝ) → ℝ :=
    fun σ q ↦ revenue (ψ σ (C q.1) (σ • q.2)) (π' q.1)
  let H : ℝ → Ω × (Fin n → ℝ) → ℝ :=
    fun σ q ↦ revenue (ψ σ (C q.1) (σ • q.2)) (μ₀ (C q.1))
  have hF_meas : ∀ σ : ℝ, Measurable (F σ) := fun σ ↦
    measurable_revenue_pair ((hψ_meas σ).comp ((hC.comp measurable_fst).prodMk
      ((hπ'_meas.comp measurable_fst).add (measurable_snd.const_smul σ))))
      (hπ'_meas.comp measurable_fst)
  have hG_meas : ∀ σ : ℝ, Measurable (G σ) := fun σ ↦
    measurable_revenue_pair
      ((hψ_meas σ).comp ((hC.comp measurable_fst).prodMk (measurable_snd.const_smul σ)))
      (hπ'_meas.comp measurable_fst)
  have hH_meas : ∀ σ : ℝ, Measurable (H σ) := fun σ ↦
    measurable_revenue_pair
      ((hψ_meas σ).comp ((hC.comp measurable_fst).prodMk (measurable_snd.const_smul σ)))
      ((hμ₀.comp hC).comp measurable_fst)
  have hπ_prod_int : Integrable (fun q : Ω × (Fin n → ℝ) ↦ L * ‖π' q.1‖) (P.prod νZ) :=
    (hπ'_int.norm.const_mul L).comp_fst νZ
  have hF_int : ∀ σ : ℝ, Integrable (F σ) (P.prod νZ) := fun σ ↦
    hπ_prod_int.mono' (hF_meas σ).aestronglyMeasurable (Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs]; exact abs_revenue_optSchedule_le hX_comp hX_ne _ _)
  have hG_int : ∀ σ : ℝ, Integrable (G σ) (P.prod νZ) := fun σ ↦
    hπ_prod_int.mono' (hG_meas σ).aestronglyMeasurable (Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs]; exact abs_revenue_optSchedule_le hX_comp hX_ne _ _)
  have hμ₀_int : Integrable (fun ω ↦ μ₀ (C ω)) P := integrable_condExp.congr hμ₀_eq'.symm
  have hμ₀_prod_int : Integrable (fun q : Ω × (Fin n → ℝ) ↦ L * ‖μ₀ (C q.1)‖) (P.prod νZ) :=
    (hμ₀_int.norm.const_mul L).comp_fst νZ
  have hH_int : ∀ σ : ℝ, Integrable (H σ) (P.prod νZ) := fun σ ↦
    hμ₀_prod_int.mono' (hH_meas σ).aestronglyMeasurable (Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs]; exact abs_revenue_optSchedule_le hX_comp hX_ne _ _)
  have hexp_eq : ∀ σ : ℝ, expectedRevenue P (fun ω ↦ ψ σ (C ω) (π' ω + σ • Z ω)) π' =
      ∫ ω, ∫ z, F σ (ω, z) ∂νZ ∂P := fun σ ↦ by
    let φ : (Ctx × (Fin n → ℝ)) × (Fin n → ℝ) → ℝ :=
      fun p ↦ revenue (ψ σ p.1.1 (p.1.2 + σ • p.2)) p.1.2
    have hφ_meas : Measurable φ := measurable_revenue_pair
      ((hψ_meas σ).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).add (measurable_snd.const_smul σ))))
      (measurable_snd.comp measurable_fst)
    rw [expectedRevenue_def,
      ← integral_map (hCπ_meas.prodMk hZ_meas).aemeasurable hφ_meas.aestronglyMeasurable,
      hmap_prod, integral_map hqmap.aemeasurable hφ_meas.aestronglyMeasurable,
      integral_prod _ (hF_int σ)]
  let D : ℝ → Ω → ℝ := fun σ ω ↦ (∫ z, F σ (ω, z) ∂νZ) - (∫ z, G σ (ω, z) ∂νZ)
  have hD_meas : ∀ σ : ℝ, AEStronglyMeasurable (D σ) P := fun σ ↦
    (hF_int σ).integral_prod_left.1.sub (hG_int σ).integral_prod_left.1
  have hD_bound : ∀ σ ω, ‖D σ ω‖ ≤ 2 * L * ‖π' ω‖ := fun σ ω ↦ by
    have h1 := norm_integral_revenue_optSchedule_le hX_comp hX_ne (ν := νZ)
      (q := fun z ↦ heteroscedasticShrinkageBid (μ₀ (C ω)) (v (C ω)) (σ ^ 2) (π' ω + σ • z))
      (measurable_heteroscedasticShrinkageBid _ _ _ |>.comp
        (measurable_const_add _ |>.comp (measurable_id.const_smul σ))) (π' ω)
    have h2 := norm_integral_revenue_optSchedule_le hX_comp hX_ne (ν := νZ)
      (q := fun z ↦ heteroscedasticShrinkageBid (μ₀ (C ω)) (v (C ω)) (σ ^ 2) (σ • z))
      (measurable_heteroscedasticShrinkageBid _ _ _ |>.comp (measurable_id.const_smul σ)) (π' ω)
    calc ‖D σ ω‖ ≤ ‖∫ z, F σ (ω, z) ∂νZ‖ + ‖∫ z, G σ (ω, z) ∂νZ‖ := norm_sub_le _ _
      _ ≤ L * ‖π' ω‖ + L * ‖π' ω‖ := add_le_add h1 h2
      _ = 2 * L * ‖π' ω‖ := by ring
  have hD_tendsto_zero : Tendsto (fun σ : ℝ ↦ ∫ ω, D σ ω ∂P) atTop (𝓝 0) := by
    have hpt : ∀ ω : Ω, Tendsto (fun σ : ℝ ↦ D σ ω) atTop (𝓝 0) := fun ω ↦ by
      have hdom : Tendsto (fun σ : ℝ ↦ 2 * (L * ‖π' ω‖) *
          Real.sqrt ((∑ t : Fin n, (σ⁻¹ * π' ω t) ^ 2) / 2 / 2)) atTop (𝓝 0) := by
        have hsum_eq : (fun σ : ℝ ↦ ∑ t : Fin n, (σ⁻¹ * π' ω t) ^ 2) =
            fun σ : ℝ ↦ (σ ^ 2)⁻¹ * ∑ t : Fin n, (π' ω t) ^ 2 := by
          ext σ; simp_rw [mul_pow, inv_pow, ← Finset.mul_sum]
        have hsum : Tendsto (fun σ : ℝ ↦ ∑ t : Fin n, (σ⁻¹ * π' ω t) ^ 2) atTop (𝓝 0) := by
          rw [hsum_eq]
          simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).mul
            (tendsto_const_nhds (x := ∑ t : Fin n, (π' ω t) ^ 2))
        have harg : Tendsto (fun σ : ℝ ↦ (∑ t : Fin n, (σ⁻¹ * π' ω t) ^ 2) / 2 / 2)
            atTop (𝓝 0) := by
          simpa using (hsum.div_const 2).div_const 2
        have hsqrt : Tendsto (fun σ : ℝ ↦
            Real.sqrt ((∑ t : Fin n, (σ⁻¹ * π' ω t) ^ 2) / 2 / 2)) atTop (𝓝 0) := by
          simpa only [Real.sqrt_zero, Function.comp_def] using
            (Real.continuous_sqrt.tendsto 0).comp harg
        simpa using tendsto_const_nhds.mul hsqrt
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
      let a : Fin n → ℝ := σ⁻¹ • π' ω
      let hfn : (Fin n → ℝ) → ℝ := fun u ↦ revenue (ψ σ (C ω) (σ • u)) (π' ω)
      have hh_meas : Measurable hfn :=
        (continuous_revenue_left (π' ω)).measurable.comp
          ((hψ_meas σ).comp (measurable_const.prodMk (measurable_id.const_smul σ)))
      have hh_bound : ∀ u, |hfn u| ≤ L * ‖π' ω‖ := fun u ↦
        abs_revenue_optSchedule_le hX_comp hX_ne _ _
      have hshift : ∀ z : Fin n → ℝ, F σ (ω, z) = hfn (a + z) := fun z ↦ by
        dsimp [F, hfn, a]; congr 2
        rw [smul_add, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
      have hF_eq : ∫ z, F σ (ω, z) ∂νZ =
          ∫ u, hfn u ∂(Measure.pi fun t : Fin n ↦ gaussianReal (a t) 1) := by
        simp_rw [hshift]; rw [← map_pi_gaussian_const_add a]
        exact (integral_map (measurable_const_add a).aemeasurable
          hh_meas.aestronglyMeasurable).symm
      let μa : Measure (Fin n → ℝ) := Measure.pi fun t : Fin n ↦ gaussianReal (a t) 1
      have hμa_prob : IsProbabilityMeasure μa := by dsimp [μa]; infer_instance
      have htv : |D σ ω| ≤ 2 * (L * ‖π' ω‖) * (tvDist μa νZ / 2) := by
        rw [show D σ ω = ∫ u, hfn u ∂μa - ∫ u, hfn u ∂νZ from by dsimp [D]; rw [hF_eq],
          show 2 * (L * ‖π' ω‖) * (tvDist μa νZ / 2) = (L * ‖π' ω‖) * tvDist μa νZ by ring]
        exact abs_integral_sub_integral_le_mul_tvDist μa νZ hh_meas hh_bound
      have hνZ_eq : νZ = Measure.pi fun t : Fin n ↦ gaussianReal ((0 : Fin n → ℝ) t) 1 := rfl
      have hkl_fin : klDiv μa νZ ≠ ∞ := hνZ_eq ▸
        klDiv_pi_gaussianReal_ne_top a 0 (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)
      have hpinsker : tvDist μa νZ / 2 ≤ Real.sqrt ((klDiv μa νZ).toReal / 2) := by
        have hsq := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hkl_fin)
          (TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μa) (ν := νZ))
        rw [← ofReal_tvDist μa νZ, ← ENNReal.ofReal_pow tvDist_nonneg,
          ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hsq
        refine Real.le_sqrt_of_sq_le ?_
        calc (tvDist μa νZ / 2) ^ 2 = tvDist μa νZ ^ 2 / 4 := by ring
          _ ≤ (2 * (klDiv μa νZ).toReal) / 4 := by gcongr
          _ = (klDiv μa νZ).toReal / 2 := by ring
      have hkl_eq : (klDiv μa νZ).toReal = (∑ t : Fin n, (σ⁻¹ * π' ω t) ^ 2) / 2 := by
        rw [hνZ_eq, toReal_klDiv_pi_gaussianReal a 0 (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)]
        simp only [NNReal.coe_one, div_one, Real.log_one, zero_add, Pi.zero_apply, sub_zero,
          add_sub_cancel_left, a, Pi.smul_apply, smul_eq_mul]; ring
      rw [hkl_eq] at hpinsker
      rw [Real.norm_eq_abs]
      exact htv.trans (mul_le_mul_of_nonneg_left hpinsker
        (mul_nonneg (by norm_num) (mul_nonneg hL_nn (norm_nonneg _))))
    simpa using tendsto_integral_filter_of_dominated_convergence (fun ω ↦ 2 * L * ‖π' ω‖)
      (Eventually.of_forall hD_meas) (Eventually.of_forall fun σ ↦ Eventually.of_forall
        (hD_bound σ)) (hπ'_int.norm.const_mul (2 * L)) (Eventually.of_forall hpt)
  have hG_eq_H : ∀ σ : ℝ, (∫ ω, ∫ z, G σ (ω, z) ∂νZ ∂P) = ∫ q, H σ q ∂(P.prod νZ) := fun σ ↦ by
    rw [integral_integral_swap (hG_int σ)]
    have hinner : ∀ z : Fin n → ℝ, (∫ ω, G σ (ω, z) ∂P) = ∫ ω, H σ (ω, z) ∂P := fun z ↦ by
      have hg_meas : Measurable[sigmaContext C] (fun ω ↦ ψ σ (C ω) (σ • z)) :=
        measurable_comp_sigmaContext ((hψ_meas σ).comp (measurable_id.prodMk measurable_const))
      have hce := expectedRevenue_eq_condExp (sigmaContext_le hC) hX_comp
        hg_meas.aestronglyMeasurable (fun _ ↦ optSchedule_mem hX_comp hX_ne _) hπ'_int
      rw [expectedRevenue_def, expectedRevenue_def] at hce
      change ∫ ω, G σ (ω, z) ∂P = ∫ ω, H σ (ω, z) ∂P
      rw [hce]
      exact integral_congr_ae (hμ₀_eq'.mono fun ω hω ↦ by simp only [H, hω])
    simp_rw [hinner]
    exact (integral_prod_symm (H σ) (hH_int σ)).symm
  have hbase_eq : baselineValue X P C π' = ∫ q : Ω × (Fin n → ℝ),
      supportFun X (μ₀ (C q.1)) ∂(P.prod νZ) := by
    rw [baselineValue_def, integral_congr_ae (hμ₀_eq'.mono fun ω hω ↦ by rw [← hω])]
    have hint_sup : Integrable (fun q : Ω × (Fin n → ℝ) ↦
        supportFun X (μ₀ (C q.1))) (P.prod νZ) :=
      (integrable_supportFun_of_integrable hX_comp hX_ne hμ₀_int).comp_fst νZ
    rw [integral_prod _ hint_sup]
    simp [integral_const, probReal_univ]
  have hH_tendsto :
      Tendsto (fun σ : ℝ ↦ ∫ q, H σ q ∂(P.prod νZ)) atTop (𝓝 (baselineValue X P C π')) := by
    rw [hbase_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun q ↦ L * ‖μ₀ (C q.1)‖)
      (Eventually.of_forall fun σ ↦ (hH_meas σ).aestronglyMeasurable)
      (Eventually.of_forall fun σ ↦ Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs]; exact abs_revenue_optSchedule_le hX_comp hX_ne _ _)
      hμ₀_prod_int (Eventually.of_forall fun q ↦ ?_)
    have hnorm : Tendsto (fun σ : ℝ ↦ 2 * L *
        ‖heteroscedasticShrinkageBid (μ₀ (C q.1)) (v (C q.1)) (σ ^ 2) (σ • q.2) -
          μ₀ (C q.1)‖) atTop (𝓝 0) := by
      have ht := ((tendsto_heteroscedasticShrinkageBid_linearSignal_atTop
        (μ₀ (C q.1)) (v (C q.1)) q.2).sub (tendsto_const_nhds (x := μ₀ (C q.1)))).norm
      simp only [sub_self, norm_zero] at ht
      simpa using tendsto_const_nhds.mul ht
    have hdiff := squeeze_zero_norm (fun σ ↦ by
      rw [Real.norm_eq_abs]; exact abs_revenue_optSchedule_sub_supportFun_le hX_comp hX_ne _ _)
      hnorm
    simpa [sub_add_cancel] using hdiff.add
      (tendsto_const_nhds (x := supportFun X (μ₀ (C q.1))))
  have hsplit : ∀ σ : ℝ,
      expectedRevenue P (fun ω ↦ optSchedule X (heteroscedasticShrinkageBid
        (μ₀ (C ω)) (v (C ω)) (σ ^ 2) (π' ω + σ • Z ω))) π' =
        (∫ ω, D σ ω ∂P) + ∫ q, H σ q ∂(P.prod νZ) := fun σ ↦ by
    change expectedRevenue P (fun ω ↦ ψ σ (C ω) (π' ω + σ • Z ω)) π' = _
    rw [hexp_eq σ, ← hG_eq_H σ]
    dsimp only [D]
    rw [integral_sub (hF_int σ).integral_prod_left (hG_int σ).integral_prod_left]
    ring
  simp_rw [hsplit]
  simpa using hD_tendsto_zero.add hH_tendsto

end LargeNoiseConvergence

end Papers.arxiv_2608_08377

