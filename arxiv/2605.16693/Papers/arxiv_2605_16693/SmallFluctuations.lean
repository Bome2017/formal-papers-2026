module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aanjaneya Kumar, James Holehouse,
   "Branching under First-Passage Resetting", arXiv:2605.16693 (v1),
   https://arxiv.org/abs/2605.16693v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_16693/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_16693.TimeDependentKL
public import TauCeti.Probability.Distributions.InverseGaussian.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Restrict
import Papers.arxiv_2605_16693.Optimization
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Small-Fluctuation Expansion for Time-Dependent Branching Yield

Formalizes the small-fluctuation expansion and universal growth-enhancement criteria from
Aanjaneya Kumar and James Holehouse, *Branching under First-Passage Resetting*
(`arXiv:2605.16693v1`), proved under standard Lean axioms.

## Source correspondence

- **Main Text Eqs. (12)--(13) and Supplemental Material Section S2**:
  - `detLogGrowthRate`, `detGrowthRate_eq_detLogGrowthRate`, `IsLogEulerLotka`,
    `IsYieldEulerLotka`, `isYieldEulerLotka_iff_isGenEulerLotka`: perturbed Euler--Lotka carriers
    and bridge to `IsGenEulerLotka` and `detGrowthRate` from `TimeDependentKL`.
  - `existsUnique_isLogEulerLotka_near`, `smallFluctuation_delta_isBigO_sq`,
    `smallFluctuation_delta_expansion`, `smallFluctuation_enhances_of_criterion_pos`,
    `smallFluctuation_reduces_of_criterion_neg`, `smallFluctuation_yield_delta_expansion`:
    existence, global uniqueness across `ℝ`, automatic `O(σ^2)` bound, asymptotic expansion
    `δ(σ) = (σ^2 / (2μ)) ((M'(μ) - λ_det)^2 + M''(μ)) + O(σ^3)`, and universal sign criteria
    for general positively supported clocks with `O(σ^3)` third absolute moment and tail control.
- **Main Text Eq. (14), Supplemental Material Section S2, and Fig. 3(a)--(b)**:
  - `existsUnique_isYieldEulerLotka_powerLaw_near`, `smallFluctuation_powerLaw_delta_expansion`,
    `smallFluctuation_powerLaw_enhances_of_gt`, `smallFluctuation_powerLaw_reduces_of_lt`,
    `powerLawCriterion_matchedSlope`, `exponential_yield_growthRate_eq`: supercritical power-law
    criteria without compact-support or external tail binders, matched-slope suppression, and
    exponential-yield fluctuation neutrality.
  - `driftDiffusionPerturb`, `driftDiffusionPerturb_satisfies_hypotheses`,
    `fig3a_driftDiffusion_enhances_pointTwo`, `fig3a_driftDiffusion_reduces_onePointTwo`:
    Fig. 3(a) instantiations directly on `inverseGaussianMeasure 1 (1 / σ^2)` (`m₀ = 3, μ = 1`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_16693

open MeasureTheory Set Filter Asymptotics TauCeti.Probability
open scoped Topology ENNReal

public section

/-! ### Perturbed Euler--Lotka Carriers and Bridges to `TimeDependentKL` (Eq. 8, SM S2) -/

/-- Deterministic growth rate `M(μ) / μ` associated with a logarithmic yield `M`. -/
noncomputable def detLogGrowthRate (M : ℝ → ℝ) (μ : ℝ) : ℝ := M μ / μ

theorem detLogGrowthRate_def : detLogGrowthRate = fun M μ ↦ M μ / μ := by rfl

@[simp] theorem detLogGrowthRate_apply (M : ℝ → ℝ) (μ : ℝ) :
    detLogGrowthRate M μ = M μ / μ := by rfl

/-- Agreement between `detGrowthRate m μ` and `detLogGrowthRate (log ∘ m) μ`. -/
theorem detGrowthRate_eq_detLogGrowthRate (m : ℝ → ℝ) (μ : ℝ) :
    detGrowthRate m μ = detLogGrowthRate (fun t ↦ Real.log (m t)) μ := by
  rw [detGrowthRate_apply, detLogGrowthRate_apply]

/-- Perturbed log-yield Euler--Lotka equation `∫ exp(M(μ + ε) - lam * (μ + ε)) dP_ε = 1`. -/
def IsLogEulerLotka (P_ε : Measure ℝ) (M : ℝ → ℝ) (μ lam : ℝ) : Prop :=
  (∫ ε, Real.exp (M (μ + ε) - lam * (μ + ε)) ∂P_ε) = 1

theorem isLogEulerLotka_def : IsLogEulerLotka = fun P_ε M μ lam ↦
    (∫ ε, Real.exp (M (μ + ε) - lam * (μ + ε)) ∂P_ε) = 1 := by rfl

@[simp] theorem isLogEulerLotka_iff (P_ε : Measure ℝ) (M : ℝ → ℝ) (μ lam : ℝ) :
    IsLogEulerLotka P_ε M μ lam ↔
      (∫ ε, Real.exp (M (μ + ε) - lam * (μ + ε)) ∂P_ε) = 1 := Iff.rfl

/-- Perturbed yield-form Euler--Lotka equation `∫ exp(-lam * (μ + ε)) * m(μ + ε) dP_ε = 1`. -/
def IsYieldEulerLotka (P_ε : Measure ℝ) (m : ℝ → ℝ) (μ lam : ℝ) : Prop :=
  (∫ ε, Real.exp (-lam * (μ + ε)) * m (μ + ε) ∂P_ε) = 1

theorem isYieldEulerLotka_def : IsYieldEulerLotka = fun P_ε m μ lam ↦
    (∫ ε, Real.exp (-lam * (μ + ε)) * m (μ + ε) ∂P_ε) = 1 := by rfl

@[simp] theorem isYieldEulerLotka_iff (P_ε : Measure ℝ) (m : ℝ → ℝ) (μ lam : ℝ) :
    IsYieldEulerLotka P_ε m μ lam ↔
      (∫ ε, Real.exp (-lam * (μ + ε)) * m (μ + ε) ∂P_ε) = 1 := Iff.rfl

/-- Equivalence between `IsYieldEulerLotka` and `IsLogEulerLotka` when `m(μ + ε) > 0` a.e. -/
theorem isYieldEulerLotka_iff_isLogEulerLotka {P_ε : Measure ℝ} {m : ℝ → ℝ} {μ lam : ℝ}
    (hm : ∀ᵐ ε ∂P_ε, 0 < m (μ + ε)) :
    IsYieldEulerLotka P_ε m μ lam ↔ IsLogEulerLotka P_ε (fun t ↦ Real.log (m t)) μ lam := by
  simp only [isYieldEulerLotka_iff, isLogEulerLotka_iff]
  have h_eq : (fun ε ↦ Real.exp (-lam * (μ + ε)) * m (μ + ε)) =ᵐ[P_ε]
      fun ε ↦ Real.exp (Real.log (m (μ + ε)) - lam * (μ + ε)) := hm.mono fun _ hε ↦ by
    dsimp only; rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hε, neg_mul, mul_comm]
  rw [integral_congr_ae h_eq]

/-- Equivalence between `IsYieldEulerLotka P_ε m μ lam` and `IsGenEulerLotka` on the shifted
first-passage law `P_ε.map (fun ε ↦ μ + ε)` for measurable `m`. -/
theorem isYieldEulerLotka_iff_isGenEulerLotka {P_ε : Measure ℝ} {m : ℝ → ℝ}
    (hm : Measurable m) (μ lam : ℝ) :
    IsYieldEulerLotka P_ε m μ lam ↔ IsGenEulerLotka (P_ε.map (fun ε ↦ μ + ε)) m lam := by
  rw [isYieldEulerLotka_iff, isGenEulerLotka_iff]
  let g : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * m t
  have hg : Measurable g := (measurable_id.const_mul (-lam)).exp.mul hm
  have hshift : AEMeasurable (fun ε : ℝ ↦ μ + ε) P_ε := (by fun_prop : Measurable _).aemeasurable
  by_cases hint : Integrable g (P_ε.map (fun ε ↦ μ + ε))
  · rw [integral_map hshift hg.aestronglyMeasurable]
  · have hint' : ¬ Integrable (fun ε ↦ g (μ + ε)) P_ε := by
      rwa [integrable_map_measure hg.aestronglyMeasurable hshift] at hint
    rw [integral_undef hint', integral_undef hint]

/-- Universal small-fluctuation sign criterion `(M'(μ) - M(μ) / μ)^2 + M''(μ)`. -/
noncomputable def smallFluctCriterion (M : ℝ → ℝ) (μ : ℝ) : ℝ :=
  (deriv M μ - detLogGrowthRate M μ) ^ 2 + deriv (deriv M) μ

theorem smallFluctCriterion_def : smallFluctCriterion = fun M μ ↦
    (deriv M μ - detLogGrowthRate M μ) ^ 2 + deriv (deriv M) μ := by rfl

@[simp] theorem smallFluctCriterion_apply (M : ℝ → ℝ) (μ : ℝ) :
    smallFluctCriterion M μ = (deriv M μ - detLogGrowthRate M μ) ^ 2 + deriv (deriv M) μ := by rfl

/-- Power-law small-fluctuation sign criterion `(β - log (m₀ * μ ^ β)) ^ 2 - β`. -/
noncomputable def powerLawCriterion (m₀ β μ : ℝ) : ℝ := (β - Real.log (m₀ * μ ^ β)) ^ 2 - β

theorem powerLawCriterion_def :
    powerLawCriterion = fun m₀ β μ ↦ (β - Real.log (m₀ * μ ^ β)) ^ 2 - β := by rfl

@[simp] theorem powerLawCriterion_apply (m₀ β μ : ℝ) :
    powerLawCriterion m₀ β μ = (β - Real.log (m₀ * μ ^ β)) ^ 2 - β := by rfl

/-! ### Analytical Taylor, Moment Domination, and Tail Decomposition Lemmas -/

private lemma eventually_Ioo_nhdsGT {r : ℝ} (hr : 0 < r) : ∀ᶠ σ in 𝓝[>] 0, σ ∈ Ioo 0 r :=
  Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hr))

private lemma integrable_id_of_abs_cube {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (h3 : Integrable (fun ε : ℝ ↦ |ε| ^ 3) Q) : Integrable (fun ε : ℝ ↦ ε) Q :=
  ((integrable_const (1 : ℝ)).add h3).mono' measurable_id.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ε ↦ by
      rw [Real.norm_eq_abs]; change |ε| ≤ 1 + |ε| ^ 3
      rcases le_or_gt |ε| 1 with h | h
      · linarith [pow_nonneg (abs_nonneg ε) 3]
      · have : 1 ≤ |ε| ^ 2 := by nlinarith
        nlinarith)

private lemma integrable_sq_of_abs_cube {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (h3 : Integrable (fun ε : ℝ ↦ |ε| ^ 3) Q) : Integrable (fun ε : ℝ ↦ ε ^ 2) Q :=
  ((integrable_const (1 : ℝ)).add h3).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun ε ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]; change ε ^ 2 ≤ 1 + |ε| ^ 3
      rcases le_or_gt |ε| 1 with h | h
      · have : ε ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ε]
        linarith [pow_nonneg (abs_nonneg ε) 3]
      · have : |ε| ^ 2 ≤ |ε| ^ 3 := by nlinarith
        rw [← sq_abs]; linarith)

private lemma abs_exp_sub_quadratic_le (x : ℝ) :
    |Real.exp x - (1 + x + x ^ 2 / 2)| ≤ Real.exp |x| * |x| ^ 3 / 6 := by
  by_cases hx : x = 0
  · simp [hx]
  have hbd := TauCeti.abs_sub_taylorWithinEval_le (f := Real.exp) (n := 2) (M := Real.exp |x|)
    (fun _ _ ↦ Real.contDiff_exp.contDiffAt) fun t ht ↦ by
      have h3 : iteratedDeriv 3 Real.exp t = Real.exp t := by
        simpa using congrArg (fun f : ℝ → ℝ ↦ f t) (iteratedDeriv_exp_const_mul 3 1)
      rw [show (2 + 1 : ℕ) = 3 from rfl, h3, abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_exp.mpr (ht.2.le.trans (max_le (abs_nonneg x) (le_abs_self x)))
  have htay : taylorWithinEval Real.exp 2 univ 0 x = 1 + x + x ^ 2 / 2 := by
    rw [TauCeti.taylorWithinEval_univ_two]; simp only [Real.exp_zero, Real.deriv_exp, sub_zero]
    ring
  rw [htay] at hbd; simpa [sub_zero, Nat.factorial] using hbd

private lemma exists_taylor_two_remainder_bound {μ δ₀ : ℝ} {M : ℝ → ℝ} (hδ₀ : 0 < δ₀)
    (hM : ContDiffOn ℝ 3 M (Icc (μ - δ₀) (μ + δ₀))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (-δ₀) δ₀,
      |M (μ + ε) - (M μ + deriv M μ * ε + 1 / 2 * deriv (deriv M) μ * ε ^ 2)| ≤ C * |ε| ^ 3 := by
  let S : Set ℝ := Icc (μ - δ₀) (μ + δ₀)
  have huS : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by linarith)
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn ⟨μ, by linarith, by linarith⟩
    (hM.continuousOn_iteratedDerivWithin le_rfl huS).abs
  let C₀ := |iteratedDerivWithin 3 M S y₀|
  refine ⟨C₀ / 6, div_nonneg (abs_nonneg _) (by norm_num), fun ε hε ↦ ?_⟩
  by_cases hε0 : ε = 0
  · simp [hε0]
  have hx : μ ≠ μ + ε := fun h ↦ hε0 (by linarith)
  have hμ_mem : μ ∈ S := ⟨by linarith, by linarith⟩
  have hμε_mem : μ + ε ∈ S := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hM_sub := hM.mono (uIcc_subset_Icc hμ_mem hμε_mem)
  have hu_diff : UniqueDiffOn ℝ (uIcc μ (μ + ε)) := uniqueDiffOn_uIcc hx
  obtain ⟨x', hx', hlag⟩ := taylor_mean_remainder_lagrange hx (hM_sub.of_le (by norm_num))
    ((hM_sub.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num) hu_diff).mono
      Ioo_subset_Icc_self)
  have htay : taylorWithinEval M 2 (uIcc μ (μ + ε)) μ (μ + ε) =
      M μ + deriv M μ * ε + 1 / 2 * deriv (deriv M) μ * ε ^ 2 := by
    rw [TauCeti.taylorWithinEval_uIcc_eq_univ hx
        ((hM.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le (by norm_num)),
      TauCeti.taylorWithinEval_univ_two]
    simp only [add_sub_cancel_left]
  have hx'_Ioo : x' ∈ Ioo (μ - δ₀) (μ + δ₀) :=
    ⟨lt_of_le_of_lt (le_min hμ_mem.1 hμε_mem.1) hx'.1,
      lt_of_lt_of_le hx'.2 (max_le hμ_mem.2 hμε_mem.2)⟩
  have hM_at_x' : ContDiffAt ℝ 3 M x' := hM.contDiffAt (Icc_mem_nhds hx'_Ioo.1 hx'_Ioo.2)
  have hbd : |iteratedDerivWithin 3 M (uIcc μ (μ + ε)) x'| ≤ C₀ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu_diff hM_at_x' (Ioo_subset_Icc_self hx'),
      ← iteratedDerivWithin_eq_iteratedDeriv huS hM_at_x' (Ioo_subset_Icc_self hx'_Ioo)]
    exact hy₀ (Ioo_subset_Icc_self hx'_Ioo)
  have habs := congrArg abs hlag
  rw [htay, add_sub_cancel_left] at habs; norm_num [Nat.factorial] at habs
  rw [habs, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6),
    show C₀ / 6 * |ε| ^ 3 = C₀ * |ε| ^ 3 / 6 by ring]
  gcongr

private lemma ne_zero_integral_of_pos_ae {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {g : ℝ → ℝ} (hg : Integrable g Q) (hpos : ∀ᵐ ε ∂Q, 0 < g ε) : ∫ ε, g ε ∂Q ≠ 0 := by
  intro heq
  rw [integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hg] at heq
  have hbad : ∀ᵐ ε ∂Q, False := by filter_upwards [heq, hpos] with ε h1 h2; exact h2.ne' h1
  exact (ae_neBot.mpr (IsProbabilityMeasure.ne_zero Q)).ne (ae_eq_bot.mpr (by simpa using hbad))

private lemma integrable_logEulerLotka_of_ge {Q : Measure ℝ} {M : ℝ → ℝ} {μ lam₀ lam : ℝ}
    (hpos : ∀ᵐ ε ∂Q, 0 < μ + ε)
    (hint₀ : Integrable (fun ε ↦ Real.exp (M (μ + ε) - lam₀ * (μ + ε))) Q) (hlam : lam₀ ≤ lam) :
    Integrable (fun ε ↦ Real.exp (M (μ + ε) - lam * (μ + ε))) Q := by
  have h_eq : (fun ε ↦ Real.exp (M (μ + ε) - lam * (μ + ε))) =
      fun ε ↦ Real.exp (M (μ + ε) - lam₀ * (μ + ε)) * Real.exp (-(lam - lam₀) * (μ + ε)) := by
    ext ε; rw [← Real.exp_add]; congr 1; ring
  have hmeas : AEStronglyMeasurable (fun ε ↦ Real.exp (M (μ + ε) - lam * (μ + ε))) Q := by
    rw [h_eq]; exact hint₀.aestronglyMeasurable.mul (by fun_prop)
  refine hint₀.mono' hmeas (hpos.mono fun ε hε ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (by nlinarith)

private lemma integrable_of_isLogEulerLotka {Q : Measure ℝ} {M : ℝ → ℝ} {μ lam : ℝ}
    (hEL : IsLogEulerLotka Q M μ lam) :
    Integrable (fun ε ↦ Real.exp (M (μ + ε) - lam * (μ + ε))) Q := by
  by_contra hnot; rw [isLogEulerLotka_iff, integral_undef hnot] at hEL; norm_num at hEL

private lemma continuousOn_logEulerLotka_Ici {Q : Measure ℝ} {M : ℝ → ℝ} {μ lam₀ : ℝ}
    (hpos : ∀ᵐ ε ∂Q, 0 < μ + ε)
    (hint₀ : Integrable (fun ε ↦ Real.exp (M (μ + ε) - lam₀ * (μ + ε))) Q) :
    ContinuousOn (fun lam ↦ ∫ ε, Real.exp (M (μ + ε) - lam * (μ + ε)) ∂Q) (Ici lam₀) := by
  refine continuousOn_of_dominated (bound := fun ε ↦ Real.exp (M (μ + ε) - lam₀ * (μ + ε)))
    (fun lam hlam ↦ (integrable_logEulerLotka_of_ge hpos hint₀ hlam).1) ?_ hint₀
    (Filter.Eventually.of_forall fun _ ↦ by fun_prop)
  intro lam hlam; filter_upwards [hpos] with ε hε
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hlam])

private lemma strictAntiOn_logEulerLotka {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {M : ℝ → ℝ} {μ : ℝ} (hpos : ∀ᵐ ε ∂Q, 0 < μ + ε) :
    StrictAntiOn (fun lam ↦ ∫ ε, Real.exp (M (μ + ε) - lam * (μ + ε)) ∂Q)
      {lam | Integrable (fun ε ↦ Real.exp (M (μ + ε) - lam * (μ + ε))) Q} := by
  intro lam₁ h₁ lam₂ h₂ hlt
  have hlt_ae : ∀ᵐ ε ∂Q,
      Real.exp (M (μ + ε) - lam₂ * (μ + ε)) < Real.exp (M (μ + ε) - lam₁ * (μ + ε)) :=
    hpos.mono fun _ hε ↦ Real.exp_strictMono (by nlinarith)
  have hne := ne_zero_integral_of_pos_ae (h₁.sub h₂) (hlt_ae.mono fun _ h ↦ sub_pos.mpr h)
  have hpos_int := lt_of_le_of_ne
    (integral_nonneg_of_ae (hlt_ae.mono fun _ h ↦ sub_nonneg.mpr h.le)) hne.symm
  rw [integral_sub h₁ h₂] at hpos_int; linarith

private lemma logEulerLotka_pointwise_bound {μ δ₀ C_M : ℝ} (hμ : 0 < μ) (hδ₀ : 0 < δ₀)
    (hCM_nn : 0 ≤ C_M) {M : ℝ → ℝ}
    (hCM : ∀ ε ∈ Icc (-δ₀) δ₀,
      |M (μ + ε) - (M μ + deriv M μ * ε + (1 / 2) * deriv (deriv M) μ * ε ^ 2)| ≤
        C_M * |ε| ^ 3) :
    ∃ K₃ K₂ K₀ : ℝ, 0 ≤ K₃ ∧ 0 ≤ K₂ ∧ 0 ≤ K₀ ∧
      ∀ δ ε : ℝ, |δ| ≤ 1 → ε ∈ Icc (-δ₀) δ₀ →
        |Real.exp (M (μ + ε) - (M μ / μ + δ) * (μ + ε)) -
          (1 + (deriv M μ - M μ / μ) * ε - δ * (μ + ε) +
            (1 / 2) * deriv (deriv M) μ * ε ^ 2 +
            (1 / 2) * (deriv M μ - M μ / μ) ^ 2 * ε ^ 2 -
            ((deriv M μ - M μ / μ) - δ) * (δ * μ) * ε)| ≤
          K₃ * |ε| ^ 3 + K₂ * |δ| * ε ^ 2 + K₀ * δ ^ 2 := by
  let a₁ := deriv M μ - M μ / μ; let a₂ := (1 / 2 : ℝ) * deriv (deriv M) μ
  let C_W := |a₂| + C_M * δ₀; let C₁ := |a₁| + C_W * δ₀; let B₀ := C₁ * δ₀ + (μ + δ₀)
  let K₃ := C_M + (|a₁| + 1) * C_W + (1 / 2) * C_W ^ 2 * δ₀ + (Real.exp B₀ / 6) * 4 * C₁ ^ 3
  let K₂ := |a₁| + 1 / 2 + μ * C_W
  let K₀ := μ ^ 2 / 2 + (Real.exp B₀ / 6) * 4 * (μ + δ₀) ^ 3
  refine ⟨K₃, K₂, K₀, by positivity, by positivity, by positivity, fun δ ε hδ1 hε ↦ ?_⟩
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hε_abs : |ε| ≤ δ₀ := abs_le.mpr hε
  let R_M := M (μ + ε) - (M μ + deriv M μ * ε + a₂ * ε ^ 2)
  let W := a₂ * ε ^ 2 + R_M; let X := M (μ + ε) - (M μ / μ + δ) * (μ + ε)
  let main := 1 + a₁ * ε - δ * (μ + ε) + a₂ * ε ^ 2 + (1 / 2) * a₁ ^ 2 * ε ^ 2 -
    (a₁ - δ) * (δ * μ) * ε
  have hW : |W| ≤ C_W * ε ^ 2 := by
    have hε3 : |ε| ^ 3 ≤ δ₀ * ε ^ 2 := by
      calc |ε| ^ 3 = |ε| * |ε| ^ 2 := by ring
        _ ≤ δ₀ * ε ^ 2 := by rw [sq_abs]; gcongr
    have hRM := hCM ε hε
    calc |W| ≤ |a₂ * ε ^ 2| + |R_M| := abs_add_le _ _
      _ ≤ |a₂| * ε ^ 2 + C_M * |ε| ^ 3 := by rw [abs_mul, abs_sq]; gcongr
      _ ≤ |a₂| * ε ^ 2 + C_M * (δ₀ * ε ^ 2) := by gcongr
      _ = C_W * ε ^ 2 := by simp only [C_W]; ring
  have hX_eq : X = (a₁ - δ) * ε + W - δ * μ := by
    simp only [X, W, R_M, a₁]; field_simp [hμ.ne']; ring
  have hX_abs : |X| ≤ C₁ * |ε| + |δ| * (μ + δ₀) := by
    rw [show X = a₁ * ε + W - δ * (μ + ε) by rw [hX_eq]; ring]
    have hW' : |W| ≤ C_W * (δ₀ * |ε|) := hW.trans (by
      gcongr; rw [← sq_abs ε, sq]; exact mul_le_mul_of_nonneg_right hε_abs (abs_nonneg _))
    have hμε : |μ + ε| ≤ μ + δ₀ := (abs_add_le μ ε).trans (by rw [abs_of_pos hμ]; linarith)
    calc |a₁ * ε + W - δ * (μ + ε)| ≤ |a₁ * ε + W| + |δ * (μ + ε)| := abs_sub _ _
      _ ≤ (|a₁| * |ε| + C_W * (δ₀ * |ε|)) + |δ| * (μ + δ₀) :=
          add_le_add ((abs_add_le _ _).trans (by rw [abs_mul]; gcongr)) (by rw [abs_mul]; gcongr)
      _ = C₁ * |ε| + |δ| * (μ + δ₀) := by simp only [C₁]; ring
  have hX_B₀ : |X| ≤ B₀ := hX_abs.trans (add_le_add
    (mul_le_mul_of_nonneg_left hε_abs hC₁_nn) (mul_le_of_le_one_left (by positivity) hδ1))
  have hexp_rem : |Real.exp X - (1 + X + X ^ 2 / 2)| ≤
      (Real.exp B₀ / 6) * 4 * (C₁ ^ 3 * |ε| ^ 3 + (μ + δ₀) ^ 3 * δ ^ 2) := by
    have hδ3 : |δ| ^ 3 ≤ δ ^ 2 := by
      calc |δ| ^ 3 = |δ| * |δ| ^ 2 := by ring
        _ ≤ 1 * δ ^ 2 := by rw [sq_abs]; gcongr
        _ = δ ^ 2 := one_mul _
    have h4 : (C₁ * |ε| + |δ| * (μ + δ₀)) ^ 3 ≤
        4 * (C₁ ^ 3 * |ε| ^ 3 + (μ + δ₀) ^ 3 * |δ| ^ 3) := by
      nlinarith [sq_nonneg (C₁ * |ε| - |δ| * (μ + δ₀)),
        mul_nonneg hC₁_nn (abs_nonneg ε), mul_nonneg (abs_nonneg δ) (by positivity : 0 ≤ μ + δ₀)]
    have hsum3 : |X| ^ 3 ≤ 4 * (C₁ ^ 3 * |ε| ^ 3 + (μ + δ₀) ^ 3 * δ ^ 2) :=
      (pow_le_pow_left₀ (abs_nonneg _) hX_abs 3).trans (h4.trans (by gcongr))
    calc |Real.exp X - (1 + X + X ^ 2 / 2)| ≤ Real.exp |X| * |X| ^ 3 / 6 :=
          abs_exp_sub_quadratic_le X
      _ ≤ Real.exp B₀ * (4 * (C₁ ^ 3 * |ε| ^ 3 + (μ + δ₀) ^ 3 * δ ^ 2)) / 6 := by gcongr
      _ = _ := by ring
  have hpoly_diff : 1 + X + X ^ 2 / 2 - main = R_M + (1 / 2) * (-2 * a₁ * δ + δ ^ 2) * ε ^ 2 +
      (1 / 2) * (δ * μ) ^ 2 + ((a₁ - δ) * ε - δ * μ) * W + (1 / 2) * W ^ 2 := by
    rw [hX_eq]; simp only [main, W, R_M]; ring
  have h_t2 : |(1 / 2) * (-2 * a₁ * δ + δ ^ 2) * ε ^ 2| ≤ (|a₁| + 1 / 2) * |δ| * ε ^ 2 := by
    have hδsq : δ ^ 2 ≤ |δ| := by
      rw [← sq_abs δ, sq]; exact mul_le_of_le_one_left (abs_nonneg _) hδ1
    have hsq : |-2 * a₁ * δ + δ ^ 2| ≤ 2 * |a₁| * |δ| + |δ| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_neg, abs_two, abs_sq]; gcongr)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_sq]; nlinarith [sq_nonneg ε]
  have h_t4 : |((a₁ - δ) * ε - δ * μ) * W| ≤
      (|a₁| + 1) * C_W * |ε| ^ 3 + μ * C_W * |δ| * ε ^ 2 := by
    have h1 : |a₁ - δ| ≤ |a₁| + 1 := by linarith [abs_sub a₁ δ, hδ1]
    have hlin : |(a₁ - δ) * ε - δ * μ| ≤ (|a₁| + 1) * |ε| + μ * |δ| :=
      (abs_sub _ _).trans (by rw [abs_mul, abs_mul, abs_of_pos hμ, mul_comm |δ| μ]; gcongr)
    rw [abs_mul]
    calc |(a₁ - δ) * ε - δ * μ| * |W| ≤ ((|a₁| + 1) * |ε| + μ * |δ|) * (C_W * ε ^ 2) :=
          mul_le_mul hlin hW (abs_nonneg _) (by positivity)
      _ = (|a₁| + 1) * C_W * |ε| ^ 3 + μ * C_W * |δ| * ε ^ 2 := by rw [← sq_abs ε]; ring
  have h_t5 : |(1 / 2) * W ^ 2| ≤ (1 / 2) * C_W ^ 2 * δ₀ * |ε| ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    calc (1 / 2) * W ^ 2 = (1 / 2) * |W| ^ 2 := by rw [sq_abs]
      _ ≤ (1 / 2) * (C_W * ε ^ 2) ^ 2 := by gcongr
      _ = (1 / 2) * C_W ^ 2 * (|ε| * |ε| ^ 3) := by rw [← sq_abs ε]; ring
      _ ≤ (1 / 2) * C_W ^ 2 * (δ₀ * |ε| ^ 3) := by gcongr
      _ = _ := by ring
  have h_t3 : |(1 / 2) * (δ * μ) ^ 2| = (μ ^ 2 / 2) * δ ^ 2 := by
    rw [abs_of_nonneg (by positivity)]; ring
  have htri : |R_M + (1 / 2) * (-2 * a₁ * δ + δ ^ 2) * ε ^ 2 + (1 / 2) * (δ * μ) ^ 2 +
      ((a₁ - δ) * ε - δ * μ) * W + (1 / 2) * W ^ 2| ≤
      |R_M| + |(1 / 2) * (-2 * a₁ * δ + δ ^ 2) * ε ^ 2| + |(1 / 2) * (δ * μ) ^ 2| +
        |((a₁ - δ) * ε - δ * μ) * W| + |(1 / 2) * W ^ 2| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  have hpoly_bd : |1 + X + X ^ 2 / 2 - main| ≤
      (C_M + (|a₁| + 1) * C_W + (1 / 2) * C_W ^ 2 * δ₀) * |ε| ^ 3 +
        K₂ * |δ| * ε ^ 2 + (μ ^ 2 / 2) * δ ^ 2 := by
    have hRM := hCM ε hε; rw [hpoly_diff]; simp only [K₂]; linarith
  calc |Real.exp X - main|
      = |(Real.exp X - (1 + X + X ^ 2 / 2)) + (1 + X + X ^ 2 / 2 - main)| := by ring_nf
    _ ≤ |Real.exp X - (1 + X + X ^ 2 / 2)| + |1 + X + X ^ 2 / 2 - main| := abs_add_le _ _
    _ ≤ _ := by simp only [K₃, K₀]; linarith

private lemma main_poly_tail_bound {μ δ₀ a₁ a₂ δ ε : ℝ} (hμ : 0 < μ) (hδ₀ : 0 < δ₀)
    (hδ1 : |δ| ≤ 1) (hε : δ₀ < |ε|) :
    |1 + a₁ * ε - δ * (μ + ε) + a₂ * ε ^ 2 + (1 / 2) * a₁ ^ 2 * ε ^ 2 -
        (a₁ - δ) * (δ * μ) * ε| ≤
      ((1 + μ) / δ₀ ^ 3 + (|a₁| + 1) * (1 + μ) / δ₀ ^ 2 + (|a₂| + (1 / 2) * a₁ ^ 2) / δ₀) *
        |ε| ^ 3 := by
  let c₀ := 1 - δ * μ; let c₁ := (a₁ - δ) * (1 - δ * μ); let c₂ := a₂ + (1 / 2) * a₁ ^ 2
  have hc₀ : |c₀| ≤ 1 + μ := (abs_sub _ _).trans (by
    rw [abs_one, abs_mul, abs_of_pos hμ]; linarith [mul_le_of_le_one_left hμ.le hδ1])
  have hc₁ : |c₁| ≤ (|a₁| + 1) * (1 + μ) := by
    rw [abs_mul]; exact mul_le_mul (by linarith [abs_sub a₁ δ, hδ1]) hc₀ (abs_nonneg _)
      (by positivity)
  have hc₂ : |c₂| ≤ |a₂| + (1 / 2) * a₁ ^ 2 := (abs_add_le _ _).trans (by
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * a₁ ^ 2)])
  have h1 : 1 ≤ |ε| ^ 3 / δ₀ ^ 3 := (one_le_div (by positivity)).mpr
    (pow_le_pow_left₀ hδ₀.le hε.le 3)
  have h2 : |ε| ≤ |ε| ^ 3 / δ₀ ^ 2 := (le_div_iff₀ (by positivity)).mpr (by
    calc |ε| * δ₀ ^ 2 ≤ |ε| * |ε| ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₀.le hε.le 2) (abs_nonneg _)
      _ = |ε| ^ 3 := by ring)
  have h3 : ε ^ 2 ≤ |ε| ^ 3 / δ₀ := (le_div_iff₀ hδ₀).mpr (by
    calc ε ^ 2 * δ₀ = |ε| ^ 2 * δ₀ := by rw [sq_abs]
      _ ≤ |ε| ^ 2 * |ε| := mul_le_mul_of_nonneg_left hε.le (by positivity)
      _ = |ε| ^ 3 := by ring)
  rw [show 1 + a₁ * ε - δ * (μ + ε) + a₂ * ε ^ 2 + (1 / 2) * a₁ ^ 2 * ε ^ 2 -
      (a₁ - δ) * (δ * μ) * ε = c₀ + c₁ * ε + c₂ * ε ^ 2 by simp only [c₀, c₁, c₂]; ring]
  have htri : |c₀ + c₁ * ε + c₂ * ε ^ 2| ≤ |c₀| + |c₁| * |ε| + |c₂| * ε ^ 2 := by
    have ha := abs_add_le (c₀ + c₁ * ε) (c₂ * ε ^ 2)
    have hb := abs_add_le c₀ (c₁ * ε)
    rw [abs_mul c₁ ε] at hb; rw [abs_mul c₂ (ε ^ 2), abs_sq] at ha; linarith
  calc |c₀ + c₁ * ε + c₂ * ε ^ 2| ≤ |c₀| + |c₁| * |ε| + |c₂| * ε ^ 2 := htri
    _ ≤ (1 + μ) * 1 + ((|a₁| + 1) * (1 + μ)) * |ε| + (|a₂| + (1 / 2) * a₁ ^ 2) * ε ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right hc₁ (abs_nonneg ε),
          mul_le_mul_of_nonneg_right hc₂ (sq_nonneg ε)]
    _ ≤ (1 + μ) * (|ε| ^ 3 / δ₀ ^ 3) + ((|a₁| + 1) * (1 + μ)) * (|ε| ^ 3 / δ₀ ^ 2) +
          (|a₂| + (1 / 2) * a₁ ^ 2) * (|ε| ^ 3 / δ₀) := by gcongr
    _ = _ := by ring

private lemma logEulerLotka_approx_bound {μ δ₀ η : ℝ} (hμ : 0 < μ) (hδ₀ : 0 < δ₀)
    {M : ℝ → ℝ} (hM : ContDiffOn ℝ 3 M (Icc (μ - δ₀) (μ + δ₀))) :
    ∃ K₃ K₂ K₀ : ℝ, 0 ≤ K₃ ∧ 0 ≤ K₂ ∧ 0 ≤ K₀ ∧
      ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q] (σ δ : ℝ),
        (∀ᵐ ε ∂Q, 0 < μ + ε) → Integrable (fun ε : ℝ ↦ |ε| ^ 3) Q →
        Integrable (fun ε ↦ Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε))) Q →
        (∫ ε, ε ∂Q) = 0 → (∫ ε, ε ^ 2 ∂Q) = σ ^ 2 → |δ| ≤ 1 → -η ≤ δ →
        |(∫ ε, Real.exp (M (μ + ε) - (M μ / μ + δ) * (μ + ε)) ∂Q) -
          (1 - δ * μ + (σ ^ 2 / 2) * ((deriv M μ - M μ / μ) ^ 2 + deriv (deriv M) μ))| ≤
          K₃ * (∫ ε, |ε| ^ 3 ∂Q) + K₂ * |δ| * σ ^ 2 + K₀ * δ ^ 2 +
            ∫ ε in {ε | δ₀ < |ε|},
              Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε)) ∂Q := by
  obtain ⟨C_M, hCM_nn, hCM⟩ := exists_taylor_two_remainder_bound hδ₀ hM
  obtain ⟨K₃₀, K₂, K₀, hK₃₀, hK₂, hK₀, hpt_all⟩ := logEulerLotka_pointwise_bound hμ hδ₀ hCM_nn hCM
  let a₁ := deriv M μ - M μ / μ; let a₂ := (1 / 2 : ℝ) * deriv (deriv M) μ
  let K_main := (1 + μ) / δ₀ ^ 3 + (|a₁| + 1) * (1 + μ) / δ₀ ^ 2 + (|a₂| + (1 / 2) * a₁ ^ 2) / δ₀
  have hKm_nn : 0 ≤ K_main := by positivity
  refine ⟨K₃₀ + K_main, K₂, K₀, by positivity, hK₂, hK₀, ?_⟩
  intro Q hprob σ δ hpos hint_abs3 hint₀ hmean hvar hδ1 hηδ
  let X : ℝ → ℝ := fun ε ↦ M (μ + ε) - (M μ / μ + δ) * (μ + ε)
  let main : ℝ → ℝ := fun ε ↦
    1 + a₁ * ε - δ * (μ + ε) + a₂ * ε ^ 2 + (1 / 2) * a₁ ^ 2 * ε ^ 2 - (a₁ - δ) * (δ * μ) * ε
  have hint_exp : Integrable (fun ε ↦ Real.exp (X ε)) Q :=
    integrable_logEulerLotka_of_ge hpos hint₀ (by simp only [detLogGrowthRate_apply]; linarith)
  have hint_id := integrable_id_of_abs_cube hint_abs3
  have hint_sq := integrable_sq_of_abs_cube hint_abs3
  let c₁ := a₁ - δ - (a₁ - δ) * (δ * μ); let c₂ := a₂ + (1 / 2) * a₁ ^ 2
  have hsplit : main = fun ε ↦ ((1 - δ * μ) + c₁ * ε) + c₂ * ε ^ 2 := by
    ext ε; simp only [main, c₁, c₂]; ring
  have hi01 : Integrable (fun ε : ℝ ↦ (1 - δ * μ) + c₁ * ε) Q :=
    (integrable_const _).add (hint_id.const_mul c₁)
  have hint_main : Integrable main Q := by rw [hsplit]; exact hi01.add (hint_sq.const_mul c₂)
  have h_int_main :
      (∫ ε, main ε ∂Q) = 1 - δ * μ + (σ ^ 2 / 2) * (a₁ ^ 2 + deriv (deriv M) μ) := by
    rw [hsplit, integral_add hi01 (hint_sq.const_mul c₂),
      integral_add (integrable_const _) (hint_id.const_mul c₁),
      integral_const, probReal_univ, one_smul, integral_const_mul c₁ _, hmean, mul_zero,
      add_zero, integral_const_mul c₂ _, hvar]
    simp only [c₂, a₂]; ring
  let S : Set ℝ := Icc (-δ₀) δ₀
  have hSc : Sᶜ = {ε : ℝ | δ₀ < |ε|} := by
    ext ε; simp only [S, mem_compl_iff, mem_Icc, ← abs_le, not_le]; rfl
  have hdiff_split : (∫ ε, (Real.exp (X ε) - main ε) ∂Q) =
      (∫ ε in S, (Real.exp (X ε) - main ε) ∂Q) +
        ((∫ ε in Sᶜ, Real.exp (X ε) ∂Q) - ∫ ε in Sᶜ, main ε ∂Q) := by
    have h1 : (∫ ε in S, (Real.exp (X ε) - main ε) ∂Q) +
        (∫ ε in Sᶜ, (Real.exp (X ε) - main ε) ∂Q) = ∫ ε, (Real.exp (X ε) - main ε) ∂Q :=
      integral_add_compl (s := S) (f := fun ε ↦ Real.exp (X ε) - main ε) measurableSet_Icc
        (hint_exp.sub hint_main)
    have h2 : (∫ ε in Sᶜ, (Real.exp (X ε) - main ε) ∂Q) =
        (∫ ε in Sᶜ, Real.exp (X ε) ∂Q) - ∫ ε in Sᶜ, main ε ∂Q :=
      integral_sub (μ := Q.restrict Sᶜ) hint_exp.integrableOn hint_main.integrableOn
    linarith
  rw [← h_int_main, ← integral_sub hint_exp hint_main, hdiff_split]
  let B : ℝ → ℝ := fun ε ↦ K₃₀ * |ε| ^ 3 + K₂ * |δ| * ε ^ 2 + K₀ * δ ^ 2
  have h12 : Integrable (fun ε ↦ K₃₀ * |ε| ^ 3 + K₂ * |δ| * ε ^ 2) Q :=
    (hint_abs3.const_mul K₃₀).add (hint_sq.const_mul (K₂ * |δ|))
  have hB_int : Integrable B Q := h12.add (integrable_const _)
  have hS_bd : |∫ ε in S, (Real.exp (X ε) - main ε) ∂Q| ≤
      K₃₀ * (∫ ε, |ε| ^ 3 ∂Q) + K₂ * |δ| * σ ^ 2 + K₀ * δ ^ 2 := by
    calc |∫ ε in S, (Real.exp (X ε) - main ε) ∂Q|
        ≤ ∫ ε in S, |Real.exp (X ε) - main ε| ∂Q := abs_integral_le_integral_abs
      _ ≤ ∫ ε in S, B ε ∂Q := setIntegral_mono_on (hint_exp.sub hint_main).abs.integrableOn
          hB_int.integrableOn measurableSet_Icc (fun ε hε ↦ hpt_all δ ε hδ1 hε)
      _ ≤ ∫ ε, B ε ∂Q := setIntegral_le_integral hB_int
          (Filter.Eventually.of_forall fun _ ↦ by dsimp only [B]; positivity)
      _ = K₃₀ * (∫ ε, |ε| ^ 3 ∂Q) + K₂ * |δ| * σ ^ 2 + K₀ * δ ^ 2 := by
          dsimp only [B]
          rw [integral_add h12 (integrable_const _),
            integral_add (hint_abs3.const_mul K₃₀) (hint_sq.const_mul (K₂ * |δ|)),
            integral_const_mul K₃₀ _, integral_const_mul (K₂ * |δ|) _, hvar, integral_const,
            probReal_univ, one_smul]
  have htail_exp : |∫ ε in Sᶜ, Real.exp (X ε) ∂Q| ≤
      ∫ ε in {ε | δ₀ < |ε|},
        Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε)) ∂Q := by
    rw [hSc]
    calc |∫ ε in {ε | δ₀ < |ε|}, Real.exp (X ε) ∂Q|
        ≤ ∫ ε in {ε | δ₀ < |ε|}, |Real.exp (X ε)| ∂Q := abs_integral_le_integral_abs
      _ ≤ _ := integral_mono_ae hint_exp.abs.integrableOn hint₀.integrableOn
          ((ae_restrict_of_ae hpos).mono fun ε hε ↦ by
            dsimp only; rw [abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr (by simp only [X, detLogGrowthRate_apply]; nlinarith))
  have htail_main : |∫ ε in Sᶜ, main ε ∂Q| ≤ K_main * (∫ ε, |ε| ^ 3 ∂Q) := by
    rw [hSc]
    have hmeas_tail : MeasurableSet {ε : ℝ | δ₀ < |ε|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    calc |∫ ε in {ε | δ₀ < |ε|}, main ε ∂Q|
        ≤ ∫ ε in {ε | δ₀ < |ε|}, |main ε| ∂Q := abs_integral_le_integral_abs
      _ ≤ ∫ ε in {ε | δ₀ < |ε|}, K_main * |ε| ^ 3 ∂Q :=
          setIntegral_mono_on hint_main.abs.integrableOn
            (hint_abs3.const_mul K_main).integrableOn hmeas_tail
            (fun ε hε ↦ main_poly_tail_bound hμ hδ₀ hδ1 hε)
      _ ≤ ∫ ε, K_main * |ε| ^ 3 ∂Q := setIntegral_le_integral (hint_abs3.const_mul K_main)
          (Filter.Eventually.of_forall fun _ ↦ by dsimp only; positivity)
      _ = K_main * (∫ ε, |ε| ^ 3 ∂Q) := integral_const_mul K_main _
  linarith [abs_add_le (∫ ε in S, (Real.exp (X ε) - main ε) ∂Q)
      ((∫ ε in Sᶜ, Real.exp (X ε) ∂Q) - ∫ ε in Sᶜ, main ε ∂Q),
    abs_sub (∫ ε in Sᶜ, Real.exp (X ε) ∂Q) (∫ ε in Sᶜ, main ε ∂Q)]

/-! ### Core Small-Fluctuation Existence, Uniqueness, and Expansion (Eqs. 12--13, SM S2) -/

private lemma eventually_bracket_isLogEulerLotka {μ δ₀ η : ℝ} (hμ : 0 < μ) (hδ₀ : 0 < δ₀)
    (hη : 0 < η) {M : ℝ → ℝ} (hM : ContDiffOn ℝ 3 M (Icc (μ - δ₀) (μ + δ₀))) {P : ℝ → Measure ℝ}
    (hprob : ∀ᶠ σ in 𝓝[>] 0, IsProbabilityMeasure (P σ))
    (hpos : ∀ᶠ σ in 𝓝[>] 0, ∀ᵐ ε ∂(P σ), 0 < μ + ε)
    (hmom3_int : ∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε : ℝ ↦ |ε| ^ 3) (P σ))
    (hmean : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ∂(P σ)) = 0)
    (hvar : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ^ 2 ∂(P σ)) = σ ^ 2)
    (hmom3 : (fun σ ↦ ∫ ε, |ε| ^ 3 ∂(P σ)) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3))
    (htail_int : ∀ᶠ σ in 𝓝[>] 0,
      Integrable (fun ε ↦ Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε))) (P σ))
    (htail_O : (fun σ ↦ ∫ ε in {ε | δ₀ < |ε|},
      Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε)) ∂(P σ)) =O[𝓝[>] 0]
        (fun σ ↦ σ ^ 3)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ σ in 𝓝[>] 0, K * σ ^ 2 ≤ min 1 η ∧
      (1 < ∫ ε, Real.exp (M (μ + ε) - (detLogGrowthRate M μ - K * σ ^ 2) * (μ + ε)) ∂(P σ)) ∧
      (∫ ε, Real.exp (M (μ + ε) - (detLogGrowthRate M μ + K * σ ^ 2) * (μ + ε)) ∂(P σ) < 1) := by
  obtain ⟨K₃, K₂, K₀, hK₃, hK₂, hK₀, hbound⟩ := logEulerLotka_approx_bound (η := η) hμ hδ₀ hM
  obtain ⟨C₃, _, hC₃⟩ := isBigO_iff'.mp hmom3; obtain ⟨C_t, _, hCt⟩ := isBigO_iff'.mp htail_O
  let crit := smallFluctCriterion M μ; let K : ℝ := (|crit| / 2 + 1) / μ
  have hK_pos : 0 < K := by positivity
  have hKμ : K * μ = |crit| / 2 + 1 := by simp only [K]; field_simp [hμ.ne']
  let A : ℝ := K₃ * C₃ + C_t + K₂ * K + K₀ * K ^ 2 + 1
  have hA_pos : 0 < A := by positivity
  have hm_pos : 0 < min 1 η := lt_min zero_lt_one hη
  have hsmall := eventually_Ioo_nhdsGT (lt_min zero_lt_one
    (lt_min (by positivity : 0 < 1 / (2 * A)) (by positivity : 0 < min 1 η / (K + 1))))
  refine ⟨K, hK_pos, ?_⟩
  filter_upwards [hprob, hpos, hmom3_int, hmean, hvar, htail_int, hC₃, hCt, hsmall] with
    σ hp hps hm3i hm hv hti hc3 hct hσ
  have hσ_pos : 0 < σ := hσ.1; have hσ_lt1 : σ < 1 := hσ.2.trans_le (min_le_left _ _)
  have hσ_ltA : σ < 1 / (2 * A) := hσ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_ltK : σ < min 1 η / (K + 1) :=
    hσ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hKσ2_le : K * σ ^ 2 ≤ min 1 η := by
    have : (K + 1) * σ ≤ min 1 η := (le_div_iff₀' (by positivity)).mp hσ_ltK.le
    nlinarith [sq_nonneg σ]
  have hmom_le : ∫ ε, |ε| ^ 3 ∂(P σ) ≤ C₃ * σ ^ 3 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by dsimp only; positivity),
      Real.norm_eq_abs, abs_pow, abs_of_pos hσ_pos] at hc3
  have htail_le : ∫ ε in {ε | δ₀ < |ε|},
      Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε)) ∂(P σ) ≤ C_t * σ ^ 3 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by dsimp only; positivity),
      Real.norm_eq_abs, abs_pow, abs_of_pos hσ_pos] at hct
  have herr_le : ∀ δ : ℝ, |δ| = K * σ ^ 2 →
      |(∫ ε, Real.exp (M (μ + ε) - (M μ / μ + δ) * (μ + ε)) ∂(P σ)) -
        (1 - δ * μ + (σ ^ 2 / 2) * crit)| ≤ (1 / 2) * σ ^ 2 := by
    intro δ hδ
    have hδ_min : |δ| ≤ min 1 η := by rw [hδ]; exact hKσ2_le
    have hb := hbound (P σ) σ δ hps hm3i hti hm hv (hδ_min.trans (min_le_left _ _))
      (by linarith [(abs_le.mp (hδ_min.trans (min_le_right _ _))).1])
    rw [hδ] at hb
    have hσ4 : σ ^ 4 ≤ σ ^ 3 := by nlinarith [pow_pos hσ_pos 3]
    have hδ2 : δ ^ 2 = K ^ 2 * σ ^ 4 := by rw [← sq_abs δ, hδ]; ring
    have hAσ : A * σ ≤ 1 / 2 := by
      have : (2 * A) * σ ≤ 1 := (le_div_iff₀' (by positivity)).mp hσ_ltA.le; linarith
    calc _ ≤ K₃ * (∫ ε, |ε| ^ 3 ∂(P σ)) + K₂ * (K * σ ^ 2) * σ ^ 2 + K₀ * δ ^ 2 +
            ∫ ε in {ε | δ₀ < |ε|},
              Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε)) ∂(P σ) := hb
      _ ≤ K₃ * (C₃ * σ ^ 3) + K₂ * K * σ ^ 3 + (K₀ * K ^ 2) * σ ^ 3 + C_t * σ ^ 3 := by
          rw [hδ2]; nlinarith [mul_nonneg hK₂ (mul_nonneg hK_pos.le (sub_nonneg.mpr hσ4)),
            mul_nonneg hK₀ (mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hσ4))]
      _ ≤ (A * σ) * σ ^ 2 := by simp only [A]; nlinarith [pow_nonneg hσ_pos.le 3]
      _ ≤ (1 / 2) * σ ^ 2 := by gcongr
  have herr_neg := (abs_le.mp (herr_le (-(K * σ ^ 2))
    (by rw [abs_neg, abs_of_pos (by positivity)]))).1
  have herr_pos := (abs_le.mp (herr_le (K * σ ^ 2) (abs_of_pos (by positivity)))).2
  have hKσ2μ : K * σ ^ 2 * μ = (|crit| / 2 + 1) * σ ^ 2 := by
    calc K * σ ^ 2 * μ = (K * μ) * σ ^ 2 := by ring
      _ = (|crit| / 2 + 1) * σ ^ 2 := by rw [hKμ]
  have hc1 : -((σ ^ 2 / 2) * |crit|) ≤ (σ ^ 2 / 2) * crit := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le crit) (by positivity)
  have hc2 : (σ ^ 2 / 2) * crit ≤ (σ ^ 2 / 2) * |crit| :=
    mul_le_mul_of_nonneg_left (le_abs_self crit) (by positivity)
  have hsq_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ_pos
  refine ⟨hKσ2_le, ?_, ?_⟩
  · simp only [detLogGrowthRate_apply]; rw [sub_eq_add_neg (M μ / μ) (K * σ ^ 2)]; linarith
  · simp only [detLogGrowthRate_apply]; linarith

/-- For sufficiently small `σ > 0`, there exists a unique growth rate `lam : ℝ` solving the
perturbed log-yield Euler--Lotka equation `IsLogEulerLotka (P σ) M μ lam`. -/
theorem existsUnique_isLogEulerLotka_near {μ δ₀ : ℝ} (hμ : 0 < μ) (hδ₀ : 0 < δ₀)
    {M : ℝ → ℝ} (hM : ContDiffOn ℝ 3 M (Icc (μ - δ₀) (μ + δ₀))) {P : ℝ → Measure ℝ}
    (hprob : ∀ᶠ σ in 𝓝[>] 0, IsProbabilityMeasure (P σ))
    (hpos : ∀ᶠ σ in 𝓝[>] 0, ∀ᵐ ε ∂(P σ), 0 < μ + ε)
    (hmom3_int : ∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε : ℝ ↦ |ε| ^ 3) (P σ))
    (hmean : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ∂(P σ)) = 0)
    (hvar : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ^ 2 ∂(P σ)) = σ ^ 2)
    (hmom3 : (fun σ ↦ ∫ ε, |ε| ^ 3 ∂(P σ)) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3))
    (htail : ∃ η > 0, (∀ᶠ σ in 𝓝[>] 0,
        Integrable (fun ε ↦ Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε))) (P σ)) ∧
      (fun σ ↦ ∫ ε in {ε | δ₀ < |ε|},
        Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε)) ∂(P σ)) =O[𝓝[>] 0]
          (fun σ ↦ σ ^ 3)) :
    ∀ᶠ σ in 𝓝[>] 0, ∃! lam : ℝ, IsLogEulerLotka (P σ) M μ lam := by
  obtain ⟨η, hη, htail_int, htail_O⟩ := htail
  obtain ⟨K, hK_pos, hbr⟩ := eventually_bracket_isLogEulerLotka hμ hδ₀ hη hM hprob hpos hmom3_int
    hmean hvar hmom3 htail_int htail_O
  filter_upwards [hprob, hpos, htail_int, hbr, self_mem_nhdsWithin] with σ hp hps hti hσ hσ_pos
  have hab : detLogGrowthRate M μ - K * σ ^ 2 ≤ detLogGrowthRate M μ + K * σ ^ 2 := by
    linarith [mul_pos hK_pos (sq_pos_of_pos hσ_pos)]
  have hlo_ge : detLogGrowthRate M μ - η ≤ detLogGrowthRate M μ - K * σ ^ 2 := by
    linarith [hσ.1.trans (min_le_right 1 η)]
  have hcont : ContinuousOn (fun lam ↦ ∫ ε, Real.exp (M (μ + ε) - lam * (μ + ε)) ∂(P σ))
      (Icc (detLogGrowthRate M μ - K * σ ^ 2) (detLogGrowthRate M μ + K * σ ^ 2)) :=
    (continuousOn_logEulerLotka_Ici hps hti).mono fun _ hl ↦ mem_Ici.mpr (hlo_ge.trans hl.1)
  obtain ⟨lam, _, hlam⟩ := intermediate_value_Icc' hab hcont ⟨hσ.2.2.le, hσ.2.1.le⟩
  have hEL : IsLogEulerLotka (P σ) M μ lam := (isLogEulerLotka_iff _ _ _ _).mpr hlam
  refine ⟨lam, hEL, fun lam' hEL' ↦ ?_⟩
  have hanti := strictAntiOn_logEulerLotka (M := M) hps
  have hi := integrable_of_isLogEulerLotka hEL; have hi' := integrable_of_isLogEulerLotka hEL'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti hi' hi hlt; rw [isLogEulerLotka_iff] at hEL hEL'; linarith
  · have := hanti hi hi' hgt; rw [isLogEulerLotka_iff] at hEL hEL'; linarith

/-- Any solution `lam` of `IsLogEulerLotka` automatically satisfies
`lam σ - detLogGrowthRate M μ = O(σ^2)` as `σ → 0⁺`. -/
theorem smallFluctuation_delta_isBigO_sq {μ δ₀ : ℝ} (hμ : 0 < μ) (hδ₀ : 0 < δ₀)
    {M : ℝ → ℝ} (hM : ContDiffOn ℝ 3 M (Icc (μ - δ₀) (μ + δ₀))) {P : ℝ → Measure ℝ}
    {lam : ℝ → ℝ} (hprob : ∀ᶠ σ in 𝓝[>] 0, IsProbabilityMeasure (P σ))
    (hpos : ∀ᶠ σ in 𝓝[>] 0, ∀ᵐ ε ∂(P σ), 0 < μ + ε)
    (hmom3_int : ∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε : ℝ ↦ |ε| ^ 3) (P σ))
    (hmean : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ∂(P σ)) = 0)
    (hvar : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ^ 2 ∂(P σ)) = σ ^ 2)
    (hmom3 : (fun σ ↦ ∫ ε, |ε| ^ 3 ∂(P σ)) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3))
    (htail : ∃ η > 0, (∀ᶠ σ in 𝓝[>] 0,
        Integrable (fun ε ↦ Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε))) (P σ)) ∧
      (fun σ ↦ ∫ ε in {ε | δ₀ < |ε|},
        Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε)) ∂(P σ)) =O[𝓝[>] 0]
          (fun σ ↦ σ ^ 3))
    (hlam : ∀ᶠ σ in 𝓝[>] 0, IsLogEulerLotka (P σ) M μ (lam σ)) :
    (fun σ ↦ lam σ - detLogGrowthRate M μ) =O[𝓝[>] 0] (fun σ ↦ σ ^ 2) := by
  obtain ⟨η, hη, htail_int, htail_O⟩ := htail
  obtain ⟨K, hK_pos, hbr⟩ := eventually_bracket_isLogEulerLotka hμ hδ₀ hη hM hprob hpos hmom3_int
    hmean hvar hmom3 htail_int htail_O
  refine IsBigO.of_bound K ?_
  filter_upwards [hprob, hpos, htail_int, hbr, hlam, self_mem_nhdsWithin] with
    σ hp hps hti hσ hsol hσ_pos
  have hanti := strictAntiOn_logEulerLotka (M := M) hps
  have hi_sol := integrable_of_isLogEulerLotka hsol
  have hKσ_pos : 0 < K * σ ^ 2 := mul_pos hK_pos (sq_pos_of_pos hσ_pos)
  have hi_lo := integrable_logEulerLotka_of_ge hps hti
    (by linarith [hσ.1.trans (min_le_right 1 η)] :
      detLogGrowthRate M μ - η ≤ detLogGrowthRate M μ - K * σ ^ 2)
  have hi_hi := integrable_logEulerLotka_of_ge hps hti
    (by linarith [hσ.1.trans (min_le_right 1 η), hKσ_pos] :
      detLogGrowthRate M μ - η ≤ detLogGrowthRate M μ + K * σ ^ 2)
  have heq := (isLogEulerLotka_iff _ _ _ _).mp hsol
  have h_lo : detLogGrowthRate M μ - K * σ ^ 2 < lam σ := by
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with he | hlt
    · rw [he] at heq; linarith [hσ.2.1]
    · have := hanti hi_sol hi_lo hlt; linarith [hσ.2.1]
  have h_hi : lam σ < detLogGrowthRate M μ + K * σ ^ 2 := by
    by_contra hle; rcases eq_or_lt_of_le (not_lt.mp hle) with he | hlt
    · rw [← he] at heq; linarith [hσ.2.2]
    · have := hanti hi_hi hi_sol hlt; linarith [hσ.2.2]
  simp only [detLogGrowthRate_apply] at h_lo h_hi
  simpa [Real.norm_eq_abs, abs_sq] using abs_le.mpr ⟨by linarith, by linarith⟩

/-- Asymptotic small-fluctuation expansion of the log-yield Euler--Lotka root:
`lam σ - detLogGrowthRate M μ = (σ^2 / (2μ)) * smallFluctCriterion M μ + O(σ^3)` as `σ → 0⁺`. -/
theorem smallFluctuation_delta_expansion {μ δ₀ : ℝ} (hμ : 0 < μ) (hδ₀ : 0 < δ₀)
    {M : ℝ → ℝ} (hM : ContDiffOn ℝ 3 M (Icc (μ - δ₀) (μ + δ₀))) {P : ℝ → Measure ℝ}
    {lam : ℝ → ℝ} (hprob : ∀ᶠ σ in 𝓝[>] 0, IsProbabilityMeasure (P σ))
    (hpos : ∀ᶠ σ in 𝓝[>] 0, ∀ᵐ ε ∂(P σ), 0 < μ + ε)
    (hmom3_int : ∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε : ℝ ↦ |ε| ^ 3) (P σ))
    (hmean : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ∂(P σ)) = 0)
    (hvar : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ^ 2 ∂(P σ)) = σ ^ 2)
    (hmom3 : (fun σ ↦ ∫ ε, |ε| ^ 3 ∂(P σ)) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3))
    (htail : ∃ η > 0, (∀ᶠ σ in 𝓝[>] 0,
        Integrable (fun ε ↦ Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε))) (P σ)) ∧
      (fun σ ↦ ∫ ε in {ε | δ₀ < |ε|},
        Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε)) ∂(P σ)) =O[𝓝[>] 0]
          (fun σ ↦ σ ^ 3))
    (hlam : ∀ᶠ σ in 𝓝[>] 0, IsLogEulerLotka (P σ) M μ (lam σ)) :
    (fun σ ↦ (lam σ - detLogGrowthRate M μ) -
      (σ ^ 2 / (2 * μ)) * smallFluctCriterion M μ) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3) := by
  obtain ⟨K, hK_pos, hK⟩ := isBigO_iff'.mp
    (smallFluctuation_delta_isBigO_sq hμ hδ₀ hM hprob hpos hmom3_int hmean hvar hmom3 htail hlam)
  obtain ⟨η, hη, htail_int, htail_O⟩ := htail
  obtain ⟨K₃, K₂, K₀, hK₃, hK₂, hK₀, hbound⟩ := logEulerLotka_approx_bound (η := η) hμ hδ₀ hM
  obtain ⟨C₃, _, hC₃⟩ := isBigO_iff'.mp hmom3; obtain ⟨C_t, _, hCt⟩ := isBigO_iff'.mp htail_O
  have hm_pos : 0 < min 1 η := lt_min zero_lt_one hη
  have hσ_small := eventually_Ioo_nhdsGT
    (lt_min zero_lt_one (by positivity : 0 < min 1 η / (K + 1)))
  let C_fin : ℝ := (K₃ * C₃ + C_t + K₂ * K + K₀ * K ^ 2) / μ
  refine IsBigO.of_bound C_fin ?_
  filter_upwards [hprob, hpos, hmom3_int, hmean, hvar, htail_int, hlam, hK, hC₃, hCt, hσ_small]
    with σ hp hps hm3i hm hv hti hsol hKσ hC₃σ hCtσ hσ
  have hσ_pos : 0 < σ := hσ.1; have hσ_lt1 : σ < 1 := hσ.2.trans_le (min_le_left _ _)
  have hσ_ltK : σ < min 1 η / (K + 1) := hσ.2.trans_le (min_le_right _ _)
  let δ := lam σ - detLogGrowthRate M μ
  have hδ_le : |δ| ≤ K * σ ^ 2 := by simpa [δ, Real.norm_eq_abs, abs_sq] using hKσ
  have hδ_min : |δ| ≤ min 1 η := by
    have : (K + 1) * σ ≤ min 1 η := (le_div_iff₀' (by positivity)).mp hσ_ltK.le
    nlinarith [sq_nonneg σ]
  have h_el : (∫ ε, Real.exp (M (μ + ε) - (M μ / μ + δ) * (μ + ε)) ∂(P σ)) = 1 := by
    rw [show M μ / μ + δ = lam σ by simp only [δ, detLogGrowthRate_apply]; ring]
    exact (isLogEulerLotka_iff _ _ _ _).mp hsol
  have hb := hbound (P σ) σ δ hps hm3i hti hm hv (hδ_min.trans (min_le_left _ _))
    (by linarith [(abs_le.mp (hδ_min.trans (min_le_right _ _))).1])
  rw [h_el] at hb
  have hmom_le : ∫ ε, |ε| ^ 3 ∂(P σ) ≤ C₃ * σ ^ 3 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by dsimp only; positivity),
      Real.norm_eq_abs, abs_pow, abs_of_pos hσ_pos] at hC₃σ
  have htail_le : ∫ ε in {ε | δ₀ < |ε|},
      Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε)) ∂(P σ) ≤ C_t * σ ^ 3 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by dsimp only; positivity),
      Real.norm_eq_abs, abs_pow, abs_of_pos hσ_pos] at hCtσ
  have h_eq : |1 - (1 - δ * μ + (σ ^ 2 / 2) * smallFluctCriterion M μ)| =
      μ * |δ - (σ ^ 2 / (2 * μ)) * smallFluctCriterion M μ| := by
    rw [show 1 - (1 - δ * μ + (σ ^ 2 / 2) * smallFluctCriterion M μ) =
        μ * (δ - (σ ^ 2 / (2 * μ)) * smallFluctCriterion M μ) by field_simp [hμ.ne']; ring,
      abs_mul, abs_of_pos hμ]
  have hδ2 : δ ^ 2 ≤ (K * σ ^ 2) ^ 2 := by
    rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg _) hδ_le 2
  have hσ4 : σ ^ 4 ≤ σ ^ 3 := by nlinarith [pow_pos hσ_pos 3]
  have h_est : μ * |δ - (σ ^ 2 / (2 * μ)) * smallFluctCriterion M μ| ≤
      (K₃ * C₃ + C_t + K₂ * K + K₀ * K ^ 2) * σ ^ 3 := by
    rw [← h_eq]
    calc _ ≤ K₃ * (∫ ε, |ε| ^ 3 ∂(P σ)) + K₂ * |δ| * σ ^ 2 + K₀ * δ ^ 2 +
            ∫ ε in {ε | δ₀ < |ε|},
              Real.exp (M (μ + ε) - (detLogGrowthRate M μ - η) * (μ + ε)) ∂(P σ) := hb
      _ ≤ K₃ * (C₃ * σ ^ 3) + K₂ * (K * σ ^ 2) * σ ^ 2 + K₀ * (K * σ ^ 2) ^ 2 + C_t * σ ^ 3 := by
          gcongr
      _ = (K₃ * C₃ + C_t) * σ ^ 3 + (K₂ * K + K₀ * K ^ 2) * σ ^ 4 := by ring
      _ ≤ (K₃ * C₃ + C_t) * σ ^ 3 + (K₂ * K + K₀ * K ^ 2) * σ ^ 3 := by gcongr
      _ = _ := by ring
  have h_div : |δ - (σ ^ 2 / (2 * μ)) * smallFluctCriterion M μ| ≤ C_fin * σ ^ 3 := by
    rw [show C_fin * σ ^ 3 = ((K₃ * C₃ + C_t + K₂ * K + K₀ * K ^ 2) * σ ^ 3) / μ by
      simp only [C_fin]; ring]
    exact (le_div_iff₀' hμ).mpr h_est
  simpa [δ, Real.norm_eq_abs, abs_of_pos hσ_pos] using h_div

private lemma eventually_pos_of_sq_mul_sub_isBigO {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hexp : (fun σ ↦ f σ - σ ^ 2 * c) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3)) :
    ∀ᶠ σ in 𝓝[>] 0, 0 < f σ := by
  obtain ⟨C, hC_pos, hC⟩ := isBigO_iff'.mp hexp
  filter_upwards [hC, eventually_Ioo_nhdsGT (r := c / C) (by positivity)] with σ hCσ hσ
  have hσ_pos : 0 < σ := hσ.1
  have h_abs : |f σ - σ ^ 2 * c| ≤ C * σ ^ 3 := by
    simpa [Real.norm_eq_abs, abs_of_pos hσ_pos] using hCσ
  have h_strict : C * σ < c := by
    calc C * σ < C * (c / C) := by gcongr; exact hσ.2
      _ = c := mul_div_cancel₀ c hC_pos.ne'
  nlinarith [(abs_le.mp h_abs).1, sq_pos_of_pos hσ_pos]

/-- Universal enhancement criterion: if `smallFluctCriterion M μ > 0`, weak timing fluctuations
strictly increase the growth rate above `detLogGrowthRate M μ` for sufficiently small `σ > 0`. -/
theorem smallFluctuation_enhances_of_criterion_pos {μ : ℝ} (hμ : 0 < μ)
    {M : ℝ → ℝ} {lam : ℝ → ℝ}
    (hexp : (fun σ ↦ (lam σ - detLogGrowthRate M μ) -
      (σ ^ 2 / (2 * μ)) * smallFluctCriterion M μ) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3))
    (hcrit : 0 < smallFluctCriterion M μ) :
    ∀ᶠ σ in 𝓝[>] 0, detLogGrowthRate M μ < lam σ := by
  have hexp_pos : (fun σ ↦ (lam σ - detLogGrowthRate M μ) -
      σ ^ 2 * (smallFluctCriterion M μ / (2 * μ))) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3) := by
    convert hexp using 2 with σ; ring
  exact (eventually_pos_of_sq_mul_sub_isBigO
    (div_pos hcrit (by positivity : 0 < 2 * μ)) hexp_pos).mono fun _ h ↦ sub_pos.mp h

/-- Universal suppression criterion: if `smallFluctCriterion M μ < 0`, weak timing fluctuations
strictly reduce the growth rate below `detLogGrowthRate M μ` for sufficiently small `σ > 0`. -/
theorem smallFluctuation_reduces_of_criterion_neg {μ : ℝ} (hμ : 0 < μ)
    {M : ℝ → ℝ} {lam : ℝ → ℝ}
    (hexp : (fun σ ↦ (lam σ - detLogGrowthRate M μ) -
      (σ ^ 2 / (2 * μ)) * smallFluctCriterion M μ) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3))
    (hcrit : smallFluctCriterion M μ < 0) :
    ∀ᶠ σ in 𝓝[>] 0, lam σ < detLogGrowthRate M μ := by
  have hexp_neg : (fun σ ↦ (detLogGrowthRate M μ - lam σ) -
      σ ^ 2 * (-smallFluctCriterion M μ / (2 * μ))) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3) := by
    convert hexp.neg_left using 2 with σ; ring
  exact (eventually_pos_of_sq_mul_sub_isBigO
    (div_pos (neg_pos.mpr hcrit) (by positivity : 0 < 2 * μ)) hexp_neg).mono fun _ h ↦
      sub_pos.mp h

/-- Yield-form small-fluctuation expansion around `detGrowthRate m μ` for a positive `m` that is
`C^3` on `[μ - δ₀, μ + δ₀]`. -/
theorem smallFluctuation_yield_delta_expansion {μ δ₀ : ℝ} (hμ : 0 < μ) (hδ₀ : 0 < δ₀)
    {m : ℝ → ℝ} (hm_pos : ∀ t ∈ Icc (μ - δ₀) (μ + δ₀), 0 < m t)
    (hm_cd : ContDiffOn ℝ 3 m (Icc (μ - δ₀) (μ + δ₀))) {P : ℝ → Measure ℝ} {lam : ℝ → ℝ}
    (hprob : ∀ᶠ σ in 𝓝[>] 0, IsProbabilityMeasure (P σ))
    (hpos : ∀ᶠ σ in 𝓝[>] 0, ∀ᵐ ε ∂(P σ), 0 < μ + ε)
    (hm_pos_ae : ∀ᶠ σ in 𝓝[>] 0, ∀ᵐ ε ∂(P σ), 0 < m (μ + ε))
    (hmom3_int : ∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε : ℝ ↦ |ε| ^ 3) (P σ))
    (hmean : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ∂(P σ)) = 0)
    (hvar : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ^ 2 ∂(P σ)) = σ ^ 2)
    (hmom3 : (fun σ ↦ ∫ ε, |ε| ^ 3 ∂(P σ)) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3))
    (htail : ∃ η > 0, (∀ᶠ σ in 𝓝[>] 0,
        Integrable (fun ε ↦ Real.exp (-(detGrowthRate m μ - η) * (μ + ε)) * m (μ + ε)) (P σ)) ∧
      (fun σ ↦ ∫ ε in {ε | δ₀ < |ε|},
        Real.exp (-(detGrowthRate m μ - η) * (μ + ε)) * m (μ + ε) ∂(P σ)) =O[𝓝[>] 0]
          (fun σ ↦ σ ^ 3))
    (hlam : ∀ᶠ σ in 𝓝[>] 0, IsYieldEulerLotka (P σ) m μ (lam σ)) :
    (fun σ ↦ (lam σ - detGrowthRate m μ) -
      (σ ^ 2 / (2 * μ)) * smallFluctCriterion (fun t ↦ Real.log (m t)) μ) =O[𝓝[>] 0]
        (fun σ ↦ σ ^ 3) := by
  have hlog_cd : ContDiffOn ℝ 3 (fun t ↦ Real.log (m t)) (Icc (μ - δ₀) (μ + δ₀)) :=
    Real.contDiffOn_log.comp hm_cd fun t ht ↦ (hm_pos t ht).ne'
  obtain ⟨η, hη, hti, htO⟩ := htail
  have hae_eq : ∀ {Q : Measure ℝ} {l : ℝ}, (∀ᵐ ε ∂Q, 0 < m (μ + ε)) →
      (fun ε ↦ Real.exp (-l * (μ + ε)) * m (μ + ε)) =ᵐ[Q]
        fun ε ↦ Real.exp (Real.log (m (μ + ε)) - l * (μ + ε)) := fun hmp ↦
    hmp.mono fun _ hε ↦ by
      dsimp only; rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hε, neg_mul, mul_comm]
  have htail_log : ∃ η > 0, (∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε ↦ Real.exp (Real.log (m (μ + ε)) -
        (detLogGrowthRate (fun t ↦ Real.log (m t)) μ - η) * (μ + ε))) (P σ)) ∧
      (fun σ ↦ ∫ ε in {ε | δ₀ < |ε|}, Real.exp (Real.log (m (μ + ε)) -
        (detLogGrowthRate (fun t ↦ Real.log (m t)) μ - η) * (μ + ε)) ∂(P σ)) =O[𝓝[>] 0]
          (fun σ ↦ σ ^ 3) :=
    ⟨η, hη, by filter_upwards [hm_pos_ae, hti] with σ hmp hi
               rw [← detGrowthRate_eq_detLogGrowthRate]; exact hi.congr (hae_eq hmp),
      htO.congr' (by filter_upwards [hm_pos_ae] with σ hmp
                     rw [← detGrowthRate_eq_detLogGrowthRate]
                     exact integral_congr_ae (ae_restrict_of_ae (hae_eq hmp)))
        Filter.EventuallyEq.rfl⟩
  have hlam_log : ∀ᶠ σ in 𝓝[>] 0, IsLogEulerLotka (P σ) (fun t ↦ Real.log (m t)) μ (lam σ) := by
    filter_upwards [hm_pos_ae, hlam] with σ hmp hl
    exact (isYieldEulerLotka_iff_isLogEulerLotka hmp).mp hl
  simpa [detGrowthRate_eq_detLogGrowthRate] using
    smallFluctuation_delta_expansion hμ hδ₀ hlog_cd hprob hpos hmom3_int hmean hvar hmom3
      htail_log hlam_log

/-! ### Supercritical Power-Law Yield and Exponential Neutrality (Eq. 14, Fig. 3, SM S2) -/

/-- For `m₀ > 0`, `t ↦ log (m₀ * t ^ β)` is `C^3` on `(0, ∞)`. -/
theorem powerLaw_log_contDiffOn {m₀ β : ℝ} (hm₀ : 0 < m₀) :
    ContDiffOn ℝ 3 (fun t ↦ Real.log (m₀ * t ^ β)) (Ioi 0) :=
  (contDiffOn_const.add (contDiffOn_const.mul
    (Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt ht))).congr fun t ht ↦ by
      rw [Real.log_mul hm₀.ne' (Real.rpow_pos_of_pos ht β).ne', Real.log_rpow ht β]

/-- First derivative of `t ↦ log (m₀ * t ^ β)` at `μ > 0` equals `β / μ`. -/
theorem powerLaw_deriv {m₀ β μ : ℝ} (hm₀ : 0 < m₀) (hμ : 0 < μ) :
    deriv (fun t ↦ Real.log (m₀ * t ^ β)) μ = β / μ := by
  have hev : (fun t ↦ Real.log (m₀ * t ^ β)) =ᶠ[𝓝 μ] fun t ↦ Real.log m₀ + β * Real.log t := by
    filter_upwards [isOpen_Ioi.mem_nhds hμ] with t ht
    rw [Real.log_mul hm₀.ne' (Real.rpow_pos_of_pos ht β).ne', Real.log_rpow ht β]
  rw [hev.deriv_eq]
  exact ((hasDerivAt_const μ (Real.log m₀)).add
    ((Real.hasDerivAt_log hμ.ne').const_mul β)).deriv.trans (by ring)

/-- Second derivative of `t ↦ log (m₀ * t ^ β)` at `μ > 0` equals `-β / μ^2`. -/
theorem powerLaw_secondDeriv {m₀ β μ : ℝ} (hm₀ : 0 < m₀) (hμ : 0 < μ) :
    deriv (deriv (fun t ↦ Real.log (m₀ * t ^ β))) μ = -β / μ ^ 2 := by
  have hev : deriv (fun t ↦ Real.log (m₀ * t ^ β)) =ᶠ[𝓝 μ] fun t ↦ β * t⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hμ] with t ht
    rw [powerLaw_deriv hm₀ ht, div_eq_mul_inv]
  rw [hev.deriv_eq]
  exact ((hasDerivAt_inv hμ.ne').const_mul β).deriv.trans (by ring)

/-- Algebraic identity relating `smallFluctCriterion` to `powerLawCriterion` for `m₀ * t ^ β`. -/
theorem smallFluctCriterion_powerLaw {m₀ β μ : ℝ} (hm₀ : 0 < m₀) (hμ : 0 < μ) :
    smallFluctCriterion (fun t ↦ Real.log (m₀ * t ^ β)) μ = powerLawCriterion m₀ β μ / μ ^ 2 := by
  simp only [smallFluctCriterion_apply, detLogGrowthRate_apply, powerLawCriterion_apply]
  rw [powerLaw_deriv hm₀ hμ, powerLaw_secondDeriv hm₀ hμ]; field_simp [hμ.ne']; ring

/-- Small-fluctuation asymptotic expansion for general power-law yield `m(t) = m₀ * t ^ β`
(`0 < m₀`, arbitrary `β : ℝ`, `0 < δ₀ < μ`) under tail control outside `|ε| ≤ δ₀`. -/
theorem smallFluctuation_powerLaw_delta_expansion_of_tail {m₀ β μ δ₀ : ℝ} (hm₀ : 0 < m₀)
    (hμ : 0 < μ) (hδ₀ : 0 < δ₀) (hδ₀_lt : δ₀ < μ) {P : ℝ → Measure ℝ} {lam : ℝ → ℝ}
    (hprob : ∀ᶠ σ in 𝓝[>] 0, IsProbabilityMeasure (P σ))
    (hpos : ∀ᶠ σ in 𝓝[>] 0, ∀ᵐ ε ∂(P σ), 0 < μ + ε)
    (hmom3_int : ∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε : ℝ ↦ |ε| ^ 3) (P σ))
    (hmean : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ∂(P σ)) = 0)
    (hvar : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ^ 2 ∂(P σ)) = σ ^ 2)
    (hmom3 : (fun σ ↦ ∫ ε, |ε| ^ 3 ∂(P σ)) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3))
    (htail : ∃ η > 0, (∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε ↦ Real.exp (-(Real.log (m₀ * μ ^ β) / μ -
          η) * (μ + ε)) * (m₀ * (μ + ε) ^ β)) (P σ)) ∧
      (fun σ ↦ ∫ ε in {ε | δ₀ < |ε|}, Real.exp (-(Real.log (m₀ * μ ^ β) / μ - η) * (μ + ε)) *
          (m₀ * (μ + ε) ^ β) ∂(P σ)) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3))
    (hlam : ∀ᶠ σ in 𝓝[>] 0, IsYieldEulerLotka (P σ) (fun t ↦ m₀ * t ^ β) μ (lam σ)) :
    (fun σ ↦ (lam σ - Real.log (m₀ * μ ^ β) / μ) -
      (σ ^ 2 / (2 * μ ^ 3)) * powerLawCriterion m₀ β μ) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3) := by
  have hcd : ContDiffOn ℝ 3 (fun t ↦ Real.log (m₀ * t ^ β)) (Icc (μ - δ₀) (μ + δ₀)) :=
    (powerLaw_log_contDiffOn hm₀).mono fun _ ht ↦ by rw [mem_Ioi]; linarith [ht.1, hδ₀_lt]
  obtain ⟨η, hη, hti, htO⟩ := htail
  have hae_eq : ∀ {Q : Measure ℝ} {l : ℝ}, (∀ᵐ ε ∂Q, 0 < μ + ε) →
      (fun ε ↦ Real.exp (-l * (μ + ε)) * (m₀ * (μ + ε) ^ β)) =ᵐ[Q]
        fun ε ↦ Real.exp (Real.log (m₀ * (μ + ε) ^ β) - l * (μ + ε)) := fun hps ↦
    hps.mono fun _ hε ↦ by
      have hm_p : 0 < m₀ * (μ + _) ^ β := mul_pos hm₀ (Real.rpow_pos_of_pos hε β)
      dsimp only; rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hm_p, neg_mul, mul_comm]
  have htail_log : ∃ η > 0, (∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε ↦
        Real.exp (Real.log (m₀ * (μ + ε) ^ β) -
          (detLogGrowthRate (fun t ↦ Real.log (m₀ * t ^ β)) μ - η) * (μ + ε))) (P σ)) ∧
      (fun σ ↦ ∫ ε in {ε | δ₀ < |ε|}, Real.exp (Real.log (m₀ * (μ + ε) ^ β) -
          (detLogGrowthRate (fun t ↦ Real.log (m₀ * t ^ β)) μ - η) * (μ + ε)) ∂(P σ)) =O[𝓝[>] 0]
        (fun σ ↦ σ ^ 3) :=
    ⟨η, hη, by filter_upwards [hpos, hti] with σ hps hi
               simpa only [detLogGrowthRate_apply] using hi.congr (hae_eq hps),
      htO.congr' (by filter_upwards [hpos] with σ hps
                     simpa only [detLogGrowthRate_apply] using
                       integral_congr_ae (ae_restrict_of_ae (hae_eq hps)))
        Filter.EventuallyEq.rfl⟩
  have hlam_log : ∀ᶠ σ in 𝓝[>] 0,
      IsLogEulerLotka (P σ) (fun t ↦ Real.log (m₀ * t ^ β)) μ (lam σ) := by
    filter_upwards [hpos, hlam] with σ hps hl
    exact (isYieldEulerLotka_iff_isLogEulerLotka (m := fun t ↦ m₀ * t ^ β)
      (hps.mono fun _ hε ↦ mul_pos hm₀ (Real.rpow_pos_of_pos hε β))).mp hl
  have hexp := smallFluctuation_delta_expansion hμ hδ₀ hcd hprob hpos hmom3_int hmean hvar hmom3
    htail_log hlam_log
  have hcoef : ∀ σ, (σ ^ 2 / (2 * μ)) * smallFluctCriterion (fun t ↦ Real.log (m₀ * t ^ β)) μ =
      (σ ^ 2 / (2 * μ ^ 3)) * powerLawCriterion m₀ β μ := fun σ ↦ by
    rw [smallFluctCriterion_powerLaw hm₀ hμ]; ring
  simpa only [detLogGrowthRate_apply, hcoef] using hexp

private lemma powerLaw_tail_control {m₀ β μ : ℝ} (hm₀ : 0 < m₀) (hβ : 0 ≤ β) (hμ : 0 < μ)
    (hsuper : 1 < m₀ * μ ^ β) {P : ℝ → Measure ℝ}
    (hprob : ∀ᶠ σ in 𝓝[>] 0, IsProbabilityMeasure (P σ))
    (hpos : ∀ᶠ σ in 𝓝[>] 0, ∀ᵐ ε ∂(P σ), 0 < μ + ε)
    (hmom3_int : ∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε : ℝ ↦ |ε| ^ 3) (P σ))
    (hmom3 : (fun σ ↦ ∫ ε, |ε| ^ 3 ∂(P σ)) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3)) :
    ∃ η > 0, (∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε ↦ Real.exp (Real.log (m₀ * (μ + ε) ^ β) -
        (detLogGrowthRate (fun t ↦ Real.log (m₀ * t ^ β)) μ - η) * (μ + ε))) (P σ)) ∧
      (fun σ ↦ ∫ ε in {ε | μ / 2 < |ε|}, Real.exp (Real.log (m₀ * (μ + ε) ^ β) -
        (detLogGrowthRate (fun t ↦ Real.log (m₀ * t ^ β)) μ - η) * (μ + ε)) ∂(P σ)) =O[𝓝[>] 0]
          (fun σ ↦ σ ^ 3) := by
  let M : ℝ → ℝ := fun t ↦ Real.log (m₀ * t ^ β)
  let η : ℝ := detLogGrowthRate M μ / 2
  have hη : 0 < η := div_pos (div_pos (Real.log_pos hsuper) hμ) zero_lt_two
  have hlam₀ : detLogGrowthRate M μ - η = η := by simp only [η]; ring
  have hB_ex : ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 < t → Real.exp (M t - η * t) ≤ B := by
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · refine ⟨m₀, hm₀, fun t ht ↦ ?_⟩
      simp only [M, Real.rpow_zero, mul_one]
      exact (Real.exp_le_exp.mpr (by nlinarith)).trans_eq (Real.exp_log hm₀)
    · let c := Real.log m₀ - β - β * Real.log (η / β)
      refine ⟨Real.exp c, Real.exp_pos c, fun t ht ↦ Real.exp_le_exp.mpr ?_⟩
      have hlog := Real.log_le_sub_one_of_pos (mul_pos (div_pos hη hβ_pos) ht)
      rw [Real.log_mul (div_pos hη hβ_pos).ne' ht.ne'] at hlog
      have hmul : β * Real.log t ≤ η * t - β - β * Real.log (η / β) := by
        calc β * Real.log t ≤ β * ((η / β) * t - 1 - Real.log (η / β)) :=
              mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le
          _ = β * (η / β) * t - β - β * Real.log (η / β) := by ring
          _ = η * t - β - β * Real.log (η / β) := by rw [mul_div_cancel₀ η hβ_pos.ne']
      dsimp only [M, c]
      rw [Real.log_mul hm₀.ne' (Real.rpow_pos_of_pos ht β).ne', Real.log_rpow ht β]; linarith
  obtain ⟨B, hB_pos, hB⟩ := hB_ex
  have hf_meas : Measurable (fun ε : ℝ ↦ Real.exp (M (μ + ε) - η * (μ + ε))) := by
    have hm_c : Continuous (fun t : ℝ ↦ m₀ * t ^ β) :=
      continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hβ)
    have hshift : Measurable (fun ε : ℝ ↦ μ + ε) := by fun_prop
    exact ((Real.measurable_log.comp (hm_c.measurable.comp hshift)).sub
      (measurable_const.mul hshift)).exp
  have hint_B : ∀ {Q : Measure ℝ} [IsProbabilityMeasure Q], (∀ᵐ ε ∂Q, 0 < μ + ε) →
      Integrable (fun ε ↦ Real.exp (M (μ + ε) - η * (μ + ε))) Q := fun hps ↦
    (integrable_const B).mono' hf_meas.aestronglyMeasurable (hps.mono fun ε hε ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hB (μ + ε) hε)
  refine ⟨η, hη, by filter_upwards [hprob, hpos] with σ hp hps; rw [hlam₀]; exact hint_B hps, ?_⟩
  obtain ⟨C₃, _, hC₃⟩ := isBigO_iff'.mp hmom3
  let δ₀ := μ / 2; have hδ₀ : 0 < δ₀ := by positivity
  refine IsBigO.of_bound ((B / δ₀ ^ 3) * C₃) ?_
  filter_upwards [hprob, hpos, hmom3_int, hC₃, self_mem_nhdsWithin] with
    σ hp hps hm3i hc3 (hσ_pos : 0 < σ)
  rw [hlam₀]
  have hmom_le : ∫ ε, |ε| ^ 3 ∂(P σ) ≤ C₃ * σ ^ 3 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by dsimp only; positivity),
      Real.norm_eq_abs, abs_pow, abs_of_pos hσ_pos] at hc3
  have hmeas_t : MeasurableSet {ε : ℝ | δ₀ < |ε|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hbd : ∫ ε in {ε | δ₀ < |ε|}, Real.exp (M (μ + ε) - η * (μ + ε)) ∂(P σ) ≤
      (B / δ₀ ^ 3) * (∫ ε, |ε| ^ 3 ∂(P σ)) := by
    calc ∫ ε in {ε | δ₀ < |ε|}, Real.exp (M (μ + ε) - η * (μ + ε)) ∂(P σ)
        ≤ ∫ ε in {ε | δ₀ < |ε|}, (B / δ₀ ^ 3) * |ε| ^ 3 ∂(P σ) :=
          integral_mono_ae (hint_B hps).integrableOn (hm3i.const_mul (B / δ₀ ^ 3)).integrableOn
            ((ae_restrict_of_ae hps).and (ae_restrict_mem hmeas_t) |>.mono fun ε ⟨hε, hδ⟩ ↦ by
              change δ₀ < |ε| at hδ
              have h1 : 1 ≤ |ε| ^ 3 / δ₀ ^ 3 := (one_le_div (by positivity)).mpr
                (pow_le_pow_left₀ hδ₀.le hδ.le 3)
              calc Real.exp (M (μ + ε) - η * (μ + ε)) ≤ B * 1 := by rw [mul_one]; exact hB _ hε
                _ ≤ B * (|ε| ^ 3 / δ₀ ^ 3) := by gcongr
                _ = (B / δ₀ ^ 3) * |ε| ^ 3 := by ring)
      _ ≤ ∫ ε, (B / δ₀ ^ 3) * |ε| ^ 3 ∂(P σ) := setIntegral_le_integral
          (hm3i.const_mul (B / δ₀ ^ 3)) (Filter.Eventually.of_forall fun _ ↦ by dsimp; positivity)
      _ = (B / δ₀ ^ 3) * (∫ ε, |ε| ^ 3 ∂(P σ)) := integral_const_mul _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by dsimp only; positivity),
    Real.norm_eq_abs, abs_pow, abs_of_pos hσ_pos]
  exact hbd.trans (by rw [mul_assoc]; gcongr)

/-- Existence and global uniqueness of the Euler--Lotka growth rate for supercritical power-law
yield `m(t) = m₀ * t ^ β` (`1 < m₀ * μ ^ β`) under any positively supported fluctuation family
with finite third absolute moment `O(σ^3)`. -/
theorem existsUnique_isYieldEulerLotka_powerLaw_near {m₀ β μ : ℝ} (hm₀ : 0 < m₀) (hβ : 0 ≤ β)
    (hμ : 0 < μ) (hsuper : 1 < m₀ * μ ^ β) {P : ℝ → Measure ℝ}
    (hprob : ∀ᶠ σ in 𝓝[>] 0, IsProbabilityMeasure (P σ))
    (hpos : ∀ᶠ σ in 𝓝[>] 0, ∀ᵐ ε ∂(P σ), 0 < μ + ε)
    (hmom3_int : ∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε : ℝ ↦ |ε| ^ 3) (P σ))
    (hmean : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ∂(P σ)) = 0)
    (hvar : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ^ 2 ∂(P σ)) = σ ^ 2)
    (hmom3 : (fun σ ↦ ∫ ε, |ε| ^ 3 ∂(P σ)) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3)) :
    ∀ᶠ σ in 𝓝[>] 0, ∃! lam : ℝ, IsYieldEulerLotka (P σ) (fun t ↦ m₀ * t ^ β) μ lam := by
  have hcd : ContDiffOn ℝ 3 (fun t ↦ Real.log (m₀ * t ^ β)) (Icc (μ - μ / 2) (μ + μ / 2)) :=
    (powerLaw_log_contDiffOn hm₀).mono fun _ ht ↦ by rw [mem_Ioi]; linarith [ht.1]
  have hex := existsUnique_isLogEulerLotka_near hμ (half_pos hμ) hcd hprob hpos hmom3_int hmean
    hvar hmom3 (powerLaw_tail_control hm₀ hβ hμ hsuper hprob hpos hmom3_int hmom3)
  filter_upwards [hpos, hex] with σ hps ⟨lam, hlam, huniq⟩
  have hm_ae : ∀ᵐ ε ∂(P σ), 0 < m₀ * (μ + ε) ^ β :=
    hps.mono fun _ hε ↦ mul_pos hm₀ (Real.rpow_pos_of_pos hε β)
  have hiff : ∀ l, IsYieldEulerLotka (P σ) (fun t ↦ m₀ * t ^ β) μ l ↔
      IsLogEulerLotka (P σ) (fun t ↦ Real.log (m₀ * t ^ β)) μ l :=
    fun _ ↦ isYieldEulerLotka_iff_isLogEulerLotka (m := fun t ↦ m₀ * t ^ β) hm_ae
  exact ⟨lam, (hiff lam).mpr hlam, fun lam' hlam' ↦ huniq lam' ((hiff lam').mp hlam')⟩

/-- Small-fluctuation asymptotic expansion for supercritical power-law yield `m(t) = m₀ * t ^ β`:
`lam σ - log(m₀ * μ^β) / μ = (σ^2 / (2 μ^3)) * ((β - log(m₀ * μ^β))^2 - β) + O(σ^3)`. -/
theorem smallFluctuation_powerLaw_delta_expansion {m₀ β μ : ℝ} (hm₀ : 0 < m₀) (hβ : 0 ≤ β)
    (hμ : 0 < μ) (hsuper : 1 < m₀ * μ ^ β) {P : ℝ → Measure ℝ} {lam : ℝ → ℝ}
    (hprob : ∀ᶠ σ in 𝓝[>] 0, IsProbabilityMeasure (P σ))
    (hpos : ∀ᶠ σ in 𝓝[>] 0, ∀ᵐ ε ∂(P σ), 0 < μ + ε)
    (hmom3_int : ∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε : ℝ ↦ |ε| ^ 3) (P σ))
    (hmean : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ∂(P σ)) = 0)
    (hvar : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ^ 2 ∂(P σ)) = σ ^ 2)
    (hmom3 : (fun σ ↦ ∫ ε, |ε| ^ 3 ∂(P σ)) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3))
    (hlam : ∀ᶠ σ in 𝓝[>] 0, IsYieldEulerLotka (P σ) (fun t ↦ m₀ * t ^ β) μ (lam σ)) :
    (fun σ ↦ (lam σ - Real.log (m₀ * μ ^ β) / μ) -
      (σ ^ 2 / (2 * μ ^ 3)) * powerLawCriterion m₀ β μ) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3) := by
  have hcd : ContDiffOn ℝ 3 (fun t ↦ Real.log (m₀ * t ^ β)) (Icc (μ - μ / 2) (μ + μ / 2)) :=
    (powerLaw_log_contDiffOn hm₀).mono fun _ ht ↦ by rw [mem_Ioi]; linarith [ht.1]
  have hlam_log : ∀ᶠ σ in 𝓝[>] 0,
      IsLogEulerLotka (P σ) (fun t ↦ Real.log (m₀ * t ^ β)) μ (lam σ) := by
    filter_upwards [hpos, hlam] with σ hps hl
    exact (isYieldEulerLotka_iff_isLogEulerLotka (m := fun t ↦ m₀ * t ^ β)
      (hps.mono fun _ hε ↦ mul_pos hm₀ (Real.rpow_pos_of_pos hε β))).mp hl
  have hexp := smallFluctuation_delta_expansion hμ (half_pos hμ) hcd hprob hpos hmom3_int hmean
    hvar hmom3 (powerLaw_tail_control hm₀ hβ hμ hsuper hprob hpos hmom3_int hmom3) hlam_log
  have hcoef : ∀ σ, (σ ^ 2 / (2 * μ)) * smallFluctCriterion (fun t ↦ Real.log (m₀ * t ^ β)) μ =
      (σ ^ 2 / (2 * μ ^ 3)) * powerLawCriterion m₀ β μ := fun σ ↦ by
    rw [smallFluctCriterion_powerLaw hm₀ hμ]; ring
  simpa only [detLogGrowthRate_apply, hcoef] using hexp

/-- Small timing fluctuations enhance growth for supercritical power-law yield `m(t) = m₀ * t ^ β`
whenever `β < (β - log (m₀ * μ ^ β)) ^ 2`. -/
theorem smallFluctuation_powerLaw_enhances_of_gt {m₀ β μ : ℝ} (hm₀ : 0 < m₀) (hβ : 0 ≤ β)
    (hμ : 0 < μ) (hsuper : 1 < m₀ * μ ^ β) {P : ℝ → Measure ℝ} {lam : ℝ → ℝ}
    (hprob : ∀ᶠ σ in 𝓝[>] 0, IsProbabilityMeasure (P σ))
    (hpos : ∀ᶠ σ in 𝓝[>] 0, ∀ᵐ ε ∂(P σ), 0 < μ + ε)
    (hmom3_int : ∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε : ℝ ↦ |ε| ^ 3) (P σ))
    (hmean : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ∂(P σ)) = 0)
    (hvar : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ^ 2 ∂(P σ)) = σ ^ 2)
    (hmom3 : (fun σ ↦ ∫ ε, |ε| ^ 3 ∂(P σ)) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3))
    (hlam : ∀ᶠ σ in 𝓝[>] 0, IsYieldEulerLotka (P σ) (fun t ↦ m₀ * t ^ β) μ (lam σ))
    (hgt : β < (β - Real.log (m₀ * μ ^ β)) ^ 2) :
    ∀ᶠ σ in 𝓝[>] 0, Real.log (m₀ * μ ^ β) / μ < lam σ := by
  have hexp := smallFluctuation_powerLaw_delta_expansion hm₀ hβ hμ hsuper hprob hpos hmom3_int
    hmean hvar hmom3 hlam
  have hexp_pos : (fun σ ↦ (lam σ - Real.log (m₀ * μ ^ β) / μ) -
      σ ^ 2 * (powerLawCriterion m₀ β μ / (2 * μ ^ 3))) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3) := by
    convert hexp using 2 with σ; ring
  exact (eventually_pos_of_sq_mul_sub_isBigO
    (div_pos (sub_pos.mpr hgt) (by positivity : 0 < 2 * μ ^ 3)) hexp_pos).mono fun _ h ↦
      sub_pos.mp h

/-- Small timing fluctuations reduce growth for supercritical power-law yield `m(t) = m₀ * t ^ β`
whenever `(β - log (m₀ * μ ^ β)) ^ 2 < β`. -/
theorem smallFluctuation_powerLaw_reduces_of_lt {m₀ β μ : ℝ} (hm₀ : 0 < m₀) (hβ : 0 ≤ β)
    (hμ : 0 < μ) (hsuper : 1 < m₀ * μ ^ β) {P : ℝ → Measure ℝ} {lam : ℝ → ℝ}
    (hprob : ∀ᶠ σ in 𝓝[>] 0, IsProbabilityMeasure (P σ))
    (hpos : ∀ᶠ σ in 𝓝[>] 0, ∀ᵐ ε ∂(P σ), 0 < μ + ε)
    (hmom3_int : ∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε : ℝ ↦ |ε| ^ 3) (P σ))
    (hmean : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ∂(P σ)) = 0)
    (hvar : ∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ^ 2 ∂(P σ)) = σ ^ 2)
    (hmom3 : (fun σ ↦ ∫ ε, |ε| ^ 3 ∂(P σ)) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3))
    (hlam : ∀ᶠ σ in 𝓝[>] 0, IsYieldEulerLotka (P σ) (fun t ↦ m₀ * t ^ β) μ (lam σ))
    (hlt : (β - Real.log (m₀ * μ ^ β)) ^ 2 < β) :
    ∀ᶠ σ in 𝓝[>] 0, lam σ < Real.log (m₀ * μ ^ β) / μ := by
  have hexp := smallFluctuation_powerLaw_delta_expansion hm₀ hβ hμ hsuper hprob hpos hmom3_int
    hmean hvar hmom3 hlam
  have hexp_neg : (fun σ ↦ (Real.log (m₀ * μ ^ β) / μ - lam σ) -
      σ ^ 2 * (-powerLawCriterion m₀ β μ / (2 * μ ^ 3))) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3) := by
    convert hexp.neg_left using 2 with σ; ring
  exact (eventually_pos_of_sq_mul_sub_isBigO
    (div_pos (neg_pos.mpr (sub_neg.mpr hlt)) (by positivity : 0 < 2 * μ ^ 3)) hexp_neg).mono
      fun _ h ↦ sub_pos.mp h

/-- Along the matched-slope locus `log (m₀ * μ ^ β) = β` with `β > 0`, `powerLawCriterion` is
strictly negative (`-β < 0`). -/
theorem powerLawCriterion_matchedSlope {m₀ β μ : ℝ} (hβ : 0 < β)
    (hmatch : Real.log (m₀ * μ ^ β) = β) : powerLawCriterion m₀ β μ < 0 := by
  simp only [powerLawCriterion_apply, hmatch, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_sub, Left.neg_neg_iff]
  exact hβ

/-- For linear logarithmic yield `M(t) = ω * t` corresponding to exponential yield `exp (ω * t)`,
`smallFluctCriterion` vanishes identically whenever `μ ≠ 0`. -/
theorem smallFluctCriterion_exponential (ω : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    smallFluctCriterion (fun t ↦ ω * t) μ = 0 := by
  have hd1 : deriv (fun t ↦ ω * t) μ = ω := by simp
  have hd2 : deriv (deriv (fun t ↦ ω * t)) μ = 0 := by
    rw [show deriv (fun t ↦ ω * t) = fun _ ↦ ω from funext fun _ ↦ by simp, deriv_const]
  simp only [smallFluctCriterion_apply, detLogGrowthRate_apply, hd1, hd2, add_zero]
  rw [mul_div_cancel_right₀ ω hμ, sub_self]; norm_num

/-- Fluctuation neutrality of exponential yield: for `m(t) = exp (ω * t)` and any probability
perturbation law `P_ε` with `μ + ε > 0` a.e., every solution of `IsYieldEulerLotka` equals `ω`. -/
theorem exponential_yield_growthRate_eq {P_ε : Measure ℝ} [IsProbabilityMeasure P_ε]
    {ω μ lam : ℝ} (hpos : ∀ᵐ ε ∂P_ε, 0 < μ + ε)
    (hEL : IsYieldEulerLotka P_ε (fun t ↦ Real.exp (ω * t)) μ lam) : lam = ω := by
  let μ_T : Measure ℝ := P_ε.map (fun ε ↦ μ + ε)
  have hshift : Measurable (fun ε : ℝ ↦ μ + ε) := by fun_prop
  have : IsProbabilityMeasure μ_T :=
    (Measure.isProbabilityMeasure_map_iff hshift.aemeasurable).mpr inferInstance
  have hsupp : μ_T (Iic 0) = 0 := by
    rw [Measure.map_apply hshift measurableSet_Iic]
    have hpre : (fun ε : ℝ ↦ μ + ε) ⁻¹' Iic 0 = {ε : ℝ | ¬ 0 < μ + ε} := by
      ext ε; simp only [mem_preimage, mem_Iic, not_lt]; rfl
    rw [hpre]; exact ae_iff.mp hpos
  exact (isGenEulerLotka_exp_iff hsupp ω lam).mp
    ((isYieldEulerLotka_iff_isGenEulerLotka (by fun_prop) μ lam).mp hEL)

/-! ### Drift-Diffusion Clock Instantiation and Fig. 3(a) Benchmarks (`arxiv.tex:715-731`) -/

/-- Centered first-passage time perturbation `ε = T_L - 1` of the unit-mean drift-diffusion
clock `inverseGaussianMeasure 1 (1 / σ ^ 2)` with squared coefficient of variation `σ ^ 2`. -/
noncomputable def driftDiffusionPerturb (σ : ℝ) : Measure ℝ :=
  (inverseGaussianMeasure 1 (1 / σ ^ 2)).map (fun t ↦ t - 1)

theorem driftDiffusionPerturb_def : driftDiffusionPerturb = fun σ ↦
    (inverseGaussianMeasure 1 (1 / σ ^ 2)).map (fun t ↦ t - 1) := by rfl

@[simp] theorem driftDiffusionPerturb_apply (σ : ℝ) :
    driftDiffusionPerturb σ = (inverseGaussianMeasure 1 (1 / σ ^ 2)).map (fun t ↦ t - 1) := by rfl

/-- Shifting `driftDiffusionPerturb σ` by `1 + ·` recovers the unit-mean inverse Gaussian law. -/
theorem map_add_one_driftDiffusionPerturb (σ : ℝ) :
    (driftDiffusionPerturb σ).map (fun ε ↦ 1 + ε) = inverseGaussianMeasure 1 (1 / σ ^ 2) := by
  rw [driftDiffusionPerturb_apply, Measure.map_map (by fun_prop) (by fun_prop)]
  have hid : ((fun ε : ℝ ↦ 1 + ε) ∘ fun t : ℝ ↦ t - 1) = id := by ext t; simp
  rw [hid, Measure.map_id]

private lemma besselK_five_halves {x : ℝ} (hx : 0 < x) :
    Real.besselK (5 / 2) x = √(Real.pi / (2 * x)) * Real.exp (-x) * (1 + 3 / x + 3 / x ^ 2) := by
  have hrec := Real.besselK_add_one_sub_besselK_sub_one (3 / 2) hx
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
    Real.besselK_one_half hx, Real.besselK_three_halves hx] at hrec
  have hrew : Real.besselK (5 / 2) x = √(Real.pi / (2 * x)) * Real.exp (-x) +
      2 * (3 / 2) / x * (√(Real.pi / (2 * x)) * Real.exp (-x) * (1 + 1 / x)) := by linarith
  rw [hrew]; field_simp [hx.ne']; ring

private lemma besselK_seven_halves {x : ℝ} (hx : 0 < x) :
    Real.besselK (7 / 2) x =
      √(Real.pi / (2 * x)) * Real.exp (-x) * (1 + 6 / x + 15 / x ^ 2 + 15 / x ^ 3) := by
  have hrec := Real.besselK_add_one_sub_besselK_sub_one (5 / 2) hx
  rw [show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num,
    Real.besselK_three_halves hx, besselK_five_halves hx] at hrec
  have hrew : Real.besselK (7 / 2) x = √(Real.pi / (2 * x)) * Real.exp (-x) * (1 + 1 / x) +
      2 * (5 / 2) / x * (√(Real.pi / (2 * x)) * Real.exp (-x) * (1 + 3 / x + 3 / x ^ 2)) := by
    linarith
  rw [hrew]; field_simp [hx.ne']; ring

private lemma ig_unit_nat_moment {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k) (inverseGaussianMeasure 1 (1 / σ ^ 2)) ∧
      (∫ t, t ^ k ∂inverseGaussianMeasure 1 (1 / σ ^ 2)) =
        (Real.exp (1 / σ ^ 2) / √(Real.pi / (2 * (1 / σ ^ 2)))) *
          Real.besselK ((k : ℝ) - 1 / 2) (1 / σ ^ 2) := by
  have hD : 0 < σ ^ 2 / 2 := by positivity
  have hm := driftDiffusion_powerLaw_momentLaplace (L := 1) (v_d := 1) (D := σ ^ 2 / 2)
    zero_lt_one zero_lt_one hD (k : ℝ) (lam := 0) (neg_neg_of_pos (by positivity))
  have h2 : (1 : ℝ) ^ 2 / (2 * (σ ^ 2 / 2)) = 1 / σ ^ 2 := by field_simp [hσ.ne']
  have hfun : (fun t : ℝ ↦ t ^ (k : ℝ) * Real.exp (-0 * t)) = fun t : ℝ ↦ t ^ k := by
    ext t; simp [Real.rpow_natCast]
  rw [div_one 1, h2, hfun] at hm
  refine ⟨hm.1, hm.2.trans ?_⟩
  have h3 : (1 : ℝ) * (1 : ℝ) / (2 * (σ ^ 2 / 2)) = 1 / σ ^ 2 := by field_simp [hσ.ne']
  have h4 : (1 : ℝ) ^ 2 / ((1 : ℝ) ^ 2 + 4 * (σ ^ 2 / 2) * 0) = 1 := by norm_num
  have h5 : (1 : ℝ) / (2 * (σ ^ 2 / 2)) * √((1 : ℝ) ^ 2 + 4 * (σ ^ 2 / 2) * 0) = 1 / σ ^ 2 := by
    rw [mul_zero, add_zero, one_pow, Real.sqrt_one, mul_one]; field_simp [hσ.ne']
  have h6 : Real.pi * (σ ^ 2 / 2) = Real.pi / (2 * (1 / σ ^ 2)) := by field_simp [hσ.ne']
  rw [one_mul, h3, h4, Real.one_rpow, mul_one, h5, h6]

private lemma driftDiffusionPerturb_moments {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun ε : ℝ ↦ ε ^ 4) (driftDiffusionPerturb σ) ∧
    (∫ ε, ε ∂(driftDiffusionPerturb σ)) = 0 ∧
    (∫ ε, ε ^ 2 ∂(driftDiffusionPerturb σ)) = σ ^ 2 ∧
    (∫ ε, ε ^ 4 ∂(driftDiffusionPerturb σ)) = 3 * σ ^ 4 + 15 * σ ^ 6 := by
  let x := 1 / σ ^ 2; have hx : 0 < x := by positivity
  let Q := inverseGaussianMeasure 1 (1 / σ ^ 2)
  have : IsProbabilityMeasure Q := isProbabilityMeasure_inverseGaussianMeasure zero_lt_one hx
  have hrad : √(Real.pi / (2 * x)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcancel : ∀ P : ℝ,
      (Real.exp x / √(Real.pi / (2 * x))) * (√(Real.pi / (2 * x)) * Real.exp (-x) * P) = P :=
    fun P ↦ by
      calc (Real.exp x / √(Real.pi / (2 * x))) * (√(Real.pi / (2 * x)) * Real.exp (-x) * P)
          = (Real.exp x * Real.exp (-x)) * P := by field_simp [hrad]
        _ = P := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have ⟨hi1_pow, hm1⟩ := ig_unit_nat_moment hσ 1; have ⟨hi2, hm2⟩ := ig_unit_nat_moment hσ 2
  have ⟨hi3, hm3⟩ := ig_unit_nat_moment hσ 3; have ⟨hi4, hm4⟩ := ig_unit_nat_moment hσ 4
  have hi1 : Integrable (fun t : ℝ ↦ t) Q := hi1_pow.congr (Filter.Eventually.of_forall pow_one)
  have hi2' : Integrable (fun t : ℝ ↦ t ^ 2) Q := hi2
  have hi3' : Integrable (fun t : ℝ ↦ t ^ 3) Q := hi3
  have hi4' : Integrable (fun t : ℝ ↦ t ^ 4) Q := hi4
  have hm1' : (∫ t, t ∂Q) = 1 := by
    simp only [pow_one] at hm1
    rw [Nat.cast_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.besselK_one_half hx] at hm1
    exact hm1.trans (by simpa only [mul_one] using hcancel 1)
  have hm2' : (∫ t, t ^ 2 ∂Q) = 1 + σ ^ 2 := by
    rw [Nat.cast_ofNat, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num, Real.besselK_three_halves hx]
      at hm2
    exact (hm2.trans (hcancel _)).trans (by dsimp [x]; field_simp [hσ.ne'])
  have hm3' : (∫ t, t ^ 3 ∂Q) = 1 + 3 * σ ^ 2 + 3 * σ ^ 4 := by
    rw [Nat.cast_ofNat, show (3 : ℝ) - 1 / 2 = 5 / 2 by norm_num, besselK_five_halves hx] at hm3
    exact (hm3.trans (hcancel _)).trans (by dsimp [x]; field_simp [hσ.ne'])
  have hm4' : (∫ t, t ^ 4 ∂Q) = 1 + 6 * σ ^ 2 + 15 * σ ^ 4 + 15 * σ ^ 6 := by
    rw [Nat.cast_ofNat, show (4 : ℝ) - 1 / 2 = 7 / 2 by norm_num, besselK_seven_halves hx] at hm4
    exact (hm4.trans (hcancel _)).trans (by dsimp [x]; field_simp [hσ.ne'])
  have hshift : AEMeasurable (fun t : ℝ ↦ t - 1) Q := (by fun_prop : Measurable _).aemeasurable
  have hexp2 : (fun t : ℝ ↦ (t - 1) ^ 2) = fun t : ℝ ↦ (t ^ 2 - 2 * t) + 1 := by ext t; ring
  have hexp4 : (fun t : ℝ ↦ (t - 1) ^ 4) =
      fun t : ℝ ↦ (((t ^ 4 - 4 * t ^ 3) + 6 * t ^ 2) - 4 * t) + 1 := by ext t; ring
  have hint_sub4 : Integrable (fun t : ℝ ↦ (t - 1) ^ 4) Q := by
    rw [hexp4]
    exact ((((hi4'.sub (hi3'.const_mul 4)).add (hi2'.const_mul 6)).sub (hi1.const_mul 4)).add
      (integrable_const 1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [driftDiffusionPerturb_apply]
    exact (integrable_map_measure (by fun_prop) hshift).mpr hint_sub4
  · rw [driftDiffusionPerturb_apply, integral_map hshift (f := fun ε : ℝ ↦ ε) (by fun_prop),
      integral_sub hi1 (integrable_const 1), hm1', integral_const, probReal_univ, one_smul,
      sub_self]
  · rw [driftDiffusionPerturb_apply, integral_map hshift (f := fun ε : ℝ ↦ ε ^ 2) (by fun_prop)]
    change (∫ t, (t - 1) ^ 2 ∂Q) = _
    have hsub21 : Integrable (fun t : ℝ ↦ t ^ 2 - 2 * t) Q := hi2'.sub (hi1.const_mul 2)
    rw [hexp2, integral_add (f := fun t ↦ t ^ 2 - 2 * t) (g := fun _ ↦ 1) hsub21
        (integrable_const 1),
      integral_sub (f := fun t ↦ t ^ 2) (g := fun t ↦ 2 * t) hi2' (hi1.const_mul 2),
      integral_const_mul 2 _, integral_const, probReal_univ, one_smul, hm1', hm2']
    ring
  · rw [driftDiffusionPerturb_apply, integral_map hshift (f := fun ε : ℝ ↦ ε ^ 4) (by fun_prop)]
    change (∫ t, (t - 1) ^ 4 ∂Q) = _
    have hs43 : Integrable (fun t : ℝ ↦ t ^ 4 - 4 * t ^ 3) Q := hi4'.sub (hi3'.const_mul 4)
    have ha432 : Integrable (fun t : ℝ ↦ (t ^ 4 - 4 * t ^ 3) + 6 * t ^ 2) Q :=
      hs43.add (hi2'.const_mul 6)
    have hs4321 : Integrable (fun t : ℝ ↦ ((t ^ 4 - 4 * t ^ 3) + 6 * t ^ 2) - 4 * t) Q :=
      ha432.sub (hi1.const_mul 4)
    rw [hexp4,
      integral_add (f := fun t ↦ ((t ^ 4 - 4 * t ^ 3) + 6 * t ^ 2) - 4 * t) (g := fun _ ↦ 1)
        hs4321 (integrable_const 1),
      integral_sub (f := fun t ↦ (t ^ 4 - 4 * t ^ 3) + 6 * t ^ 2) (g := fun t ↦ 4 * t)
        ha432 (hi1.const_mul 4),
      integral_add (f := fun t ↦ t ^ 4 - 4 * t ^ 3) (g := fun t ↦ 6 * t ^ 2)
        hs43 (hi2'.const_mul 6),
      integral_sub (f := fun t ↦ t ^ 4) (g := fun t ↦ 4 * t ^ 3) hi4' (hi3'.const_mul 4),
      integral_const_mul 4 _, integral_const_mul 6 _, integral_const_mul 4 _,
      integral_const, probReal_univ, one_smul, hm1', hm2', hm3', hm4']
    ring

/-- The unit-mean drift-diffusion perturbation family `driftDiffusionPerturb` satisfies all
hypotheses of the small-fluctuation expansion simultaneously as `σ → 0⁺`. -/
theorem driftDiffusionPerturb_satisfies_hypotheses :
    (∀ᶠ σ in 𝓝[>] 0, IsProbabilityMeasure (driftDiffusionPerturb σ)) ∧
    (∀ᶠ σ in 𝓝[>] 0, ∀ᵐ ε ∂(driftDiffusionPerturb σ), 0 < 1 + ε) ∧
    (∀ᶠ σ in 𝓝[>] 0, Integrable (fun ε : ℝ ↦ |ε| ^ 3) (driftDiffusionPerturb σ)) ∧
    (∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ∂(driftDiffusionPerturb σ)) = 0) ∧
    (∀ᶠ σ in 𝓝[>] 0, (∫ ε, ε ^ 2 ∂(driftDiffusionPerturb σ)) = σ ^ 2) ∧
    ((fun σ ↦ ∫ ε, |ε| ^ 3 ∂(driftDiffusionPerturb σ)) =O[𝓝[>] 0] (fun σ ↦ σ ^ 3)) := by
  have hshift_m : Measurable (fun t : ℝ ↦ t - 1) := by fun_prop
  have hp : ∀ σ : ℝ, 0 < σ → IsProbabilityMeasure (driftDiffusionPerturb σ) := fun σ hσ ↦ by
    have : IsProbabilityMeasure (inverseGaussianMeasure 1 (1 / σ ^ 2)) :=
      isProbabilityMeasure_inverseGaussianMeasure zero_lt_one (by positivity)
    rw [driftDiffusionPerturb_apply]
    exact (Measure.isProbabilityMeasure_map_iff hshift_m.aemeasurable).mpr inferInstance
  have hpos_all : ∀ σ : ℝ, ∀ᵐ ε ∂(driftDiffusionPerturb σ), 0 < 1 + ε := fun σ ↦ by
    rw [driftDiffusionPerturb_apply,
      ae_map_iff hshift_m.aemeasurable (measurableSet_lt measurable_const (by fun_prop))]
    exact (ae_pos_inverseGaussianMeasure 1 (1 / σ ^ 2)).mono fun t ht ↦ by linarith
  have hi3 : ∀ σ : ℝ, 0 < σ → Integrable (fun ε : ℝ ↦ |ε| ^ 3) (driftDiffusionPerturb σ) := by
    intro σ hσ; have := hp σ hσ
    refine ((integrable_const (1 : ℝ)).add (driftDiffusionPerturb_moments hσ).1).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun ε ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; change |ε| ^ 3 ≤ 1 + ε ^ 4
    rcases le_or_gt |ε| 1 with h | h
    · linarith [pow_le_one₀ (n := 3) (abs_nonneg ε) h, show 0 ≤ ε ^ 4 by positivity]
    · have h2 : |ε| ^ 3 ≤ |ε| ^ 4 := by
        calc |ε| ^ 3 = |ε| ^ 3 * 1 := (mul_one _).symm
          _ ≤ |ε| ^ 3 * |ε| := mul_le_mul_of_nonneg_left h.le (by positivity)
          _ = |ε| ^ 4 := by ring
      have h4 : |ε| ^ 4 = ε ^ 4 := by
        calc |ε| ^ 4 = (|ε| ^ 2) ^ 2 := by ring
          _ = (ε ^ 2) ^ 2 := by rw [sq_abs]
          _ = ε ^ 4 := by ring
      linarith
  refine ⟨by filter_upwards [self_mem_nhdsWithin] with σ hσ using hp σ hσ,
    Filter.Eventually.of_forall hpos_all,
    by filter_upwards [self_mem_nhdsWithin] with σ hσ using hi3 σ hσ,
    by filter_upwards [self_mem_nhdsWithin] with σ hσ
       exact (driftDiffusionPerturb_moments hσ).2.1,
    by filter_upwards [self_mem_nhdsWithin] with σ hσ
       exact (driftDiffusionPerturb_moments hσ).2.2.1, ?_⟩
  refine IsBigO.of_bound (19 / 2) ?_
  filter_upwards [eventually_Ioo_nhdsGT zero_lt_one] with σ hσ
  have hσ_pos : 0 < σ := hσ.1; have := hp σ hσ_pos
  have hi2 := integrable_sq_of_abs_cube (hi3 σ hσ_pos)
  have ⟨hi4, _, hv, hm4⟩ := driftDiffusionPerturb_moments hσ_pos
  have hpt : ∀ ε : ℝ, |ε| ^ 3 ≤ (σ / 2) * ε ^ 2 + (1 / (2 * σ)) * ε ^ 4 := fun ε ↦ by
    have hsq : 0 ≤ (σ * |ε| - ε ^ 2) ^ 2 := sq_nonneg _
    have hexp_sq : (σ * |ε| - ε ^ 2) ^ 2 = σ ^ 2 * ε ^ 2 - 2 * σ * |ε| ^ 3 + ε ^ 4 := by
      have : |ε| ^ 2 = ε ^ 2 := sq_abs ε
      calc (σ * |ε| - ε ^ 2) ^ 2 = σ ^ 2 * |ε| ^ 2 - 2 * σ * (|ε| * ε ^ 2) + ε ^ 4 := by ring
        _ = σ ^ 2 * ε ^ 2 - 2 * σ * |ε| ^ 3 + ε ^ 4 := by rw [this, ← this]; ring
    have hmul : 2 * σ * |ε| ^ 3 ≤ σ ^ 2 * ε ^ 2 + ε ^ 4 := by linarith
    calc |ε| ^ 3 = (2 * σ * |ε| ^ 3) / (2 * σ) := by field_simp [hσ_pos.ne']
      _ ≤ (σ ^ 2 * ε ^ 2 + ε ^ 4) / (2 * σ) := by gcongr
      _ = (σ / 2) * ε ^ 2 + (1 / (2 * σ)) * ε ^ 4 := by field_simp [hσ_pos.ne']
  have h53 : σ ^ 5 ≤ σ ^ 3 := by
    calc σ ^ 5 = σ ^ 3 * σ ^ 2 := by ring
      _ ≤ σ ^ 3 * 1 := mul_le_mul_of_nonneg_left (by nlinarith [hσ.2.le]) (by positivity)
      _ = σ ^ 3 := mul_one _
  have hbd : ∫ ε, |ε| ^ 3 ∂(driftDiffusionPerturb σ) ≤ (19 / 2) * σ ^ 3 := by
    calc ∫ ε, |ε| ^ 3 ∂(driftDiffusionPerturb σ)
        ≤ ∫ ε, ((σ / 2) * ε ^ 2 + (1 / (2 * σ)) * ε ^ 4) ∂(driftDiffusionPerturb σ) :=
          integral_mono_ae (hi3 σ hσ_pos) ((hi2.const_mul _).add (hi4.const_mul _))
            (Filter.Eventually.of_forall hpt)
      _ = (σ / 2) * σ ^ 2 + (1 / (2 * σ)) * (3 * σ ^ 4 + 15 * σ ^ 6) := by
          rw [integral_add (hi2.const_mul _) (hi4.const_mul _), integral_const_mul,
            integral_const_mul, hv, hm4]
      _ = 2 * σ ^ 3 + (15 / 2) * σ ^ 5 := by field_simp [hσ_pos.ne']; ring
      _ ≤ (19 / 2) * σ ^ 3 := by linarith
  have hnn : 0 ≤ ∫ ε, |ε| ^ 3 ∂(driftDiffusionPerturb σ) :=
    integral_nonneg fun _ ↦ by dsimp only; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_pow, abs_of_pos hσ_pos]
  exact hbd

/-- Positivity of `powerLawCriterion 3 (1 / 5) 1`: `(1 / 5 - log 3)^2 > 1 / 5`. -/
theorem fig3a_powerLawCriterion_pointTwo_pos : 0 < powerLawCriterion 3 (1 / 5) 1 := by
  simp only [powerLawCriterion_apply, Real.one_rpow, mul_one]
  nlinarith [Real.log_three_gt_d9]

/-- Negativity of `powerLawCriterion 3 (6 / 5) 1`: `(6 / 5 - log 3)^2 < 6 / 5`. -/
theorem fig3a_powerLawCriterion_onePointTwo_neg : powerLawCriterion 3 (6 / 5) 1 < 0 := by
  simp only [powerLawCriterion_apply, Real.one_rpow, mul_one]
  nlinarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma fig3a_driftDiffusion_root {β : ℝ} (hβ : 0 ≤ β) : ∃ lam : ℝ → ℝ,
    ∀ᶠ σ in 𝓝[>] 0,
      IsYieldEulerLotka (driftDiffusionPerturb σ) (fun t ↦ 3 * t ^ β) 1 (lam σ) := by
  classical
  have ⟨hp, hpos, hm3i, hm, hv, hm3⟩ := driftDiffusionPerturb_satisfies_hypotheses
  have hex := existsUnique_isYieldEulerLotka_powerLaw_near (m₀ := 3) (β := β) (μ := 1)
    (by norm_num) hβ zero_lt_one (by simp) hp hpos hm3i hm hv hm3
  let lam : ℝ → ℝ := fun σ ↦
    if h : ∃! l : ℝ, IsYieldEulerLotka (driftDiffusionPerturb σ) (fun t ↦ 3 * t ^ β) 1 l
    then h.choose else 0
  exact ⟨lam, hex.mono fun σ hσ ↦ by dsimp only [lam]; split_ifs; exact hσ.choose_spec.1⟩

/-- For the unit-mean drift-diffusion clock `inverseGaussianMeasure 1 (1 / σ ^ 2)` with power-law
yield `m(t) = 3 * t ^ (1 / 5)`, weak timing fluctuations strictly enhance the generalized
Euler--Lotka growth rate above `log 3` as `σ → 0⁺`. -/
theorem fig3a_driftDiffusion_enhances_pointTwo :
    ∃ lam : ℝ → ℝ,
      (∀ᶠ σ in 𝓝[>] 0,
        IsGenEulerLotka (inverseGaussianMeasure 1 (1 / σ ^ 2))
          (fun t ↦ 3 * t ^ (1 / 5 : ℝ)) (lam σ)) ∧
      (∀ᶠ σ in 𝓝[>] 0, Real.log 3 < lam σ) := by
  have ⟨hp, hpos, hm3i, hm, hv, hm3⟩ := driftDiffusionPerturb_satisfies_hypotheses
  obtain ⟨lam, hlam⟩ := fig3a_driftDiffusion_root (β := 1 / 5) (by norm_num)
  have hgt : (1 / 5 : ℝ) < (1 / 5 - Real.log (3 * (1 : ℝ) ^ (1 / 5 : ℝ))) ^ 2 := by
    simpa [powerLawCriterion_apply] using sub_pos.mp fig3a_powerLawCriterion_pointTwo_pos
  have henh := smallFluctuation_powerLaw_enhances_of_gt (m₀ := 3) (β := 1 / 5) (μ := 1)
    (by norm_num) (by norm_num) zero_lt_one (by simp) hp hpos hm3i hm hv hm3 hlam hgt
  have hm_meas : Measurable (fun t : ℝ ↦ 3 * t ^ (1 / 5 : ℝ)) :=
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).measurable
  refine ⟨lam, hlam.mono fun σ hσ ↦ ?_, by simpa using henh⟩
  rwa [isYieldEulerLotka_iff_isGenEulerLotka hm_meas, map_add_one_driftDiffusionPerturb] at hσ

/-- For the unit-mean drift-diffusion clock `inverseGaussianMeasure 1 (1 / σ ^ 2)` with power-law
yield `m(t) = 3 * t ^ (6 / 5)`, weak timing fluctuations strictly reduce the generalized
Euler--Lotka growth rate below `log 3` as `σ → 0⁺`. -/
theorem fig3a_driftDiffusion_reduces_onePointTwo :
    ∃ lam : ℝ → ℝ,
      (∀ᶠ σ in 𝓝[>] 0,
        IsGenEulerLotka (inverseGaussianMeasure 1 (1 / σ ^ 2))
          (fun t ↦ 3 * t ^ (6 / 5 : ℝ)) (lam σ)) ∧
      (∀ᶠ σ in 𝓝[>] 0, lam σ < Real.log 3) := by
  have ⟨hp, hpos, hm3i, hm, hv, hm3⟩ := driftDiffusionPerturb_satisfies_hypotheses
  obtain ⟨lam, hlam⟩ := fig3a_driftDiffusion_root (β := 6 / 5) (by norm_num)
  have hlt : (6 / 5 - Real.log (3 * (1 : ℝ) ^ (6 / 5 : ℝ))) ^ 2 < (6 / 5 : ℝ) := by
    simpa [powerLawCriterion_apply] using sub_neg.mp fig3a_powerLawCriterion_onePointTwo_neg
  have hred := smallFluctuation_powerLaw_reduces_of_lt (m₀ := 3) (β := 6 / 5) (μ := 1)
    (by norm_num) (by norm_num) zero_lt_one (by simp) hp hpos hm3i hm hv hm3 hlam hlt
  have hm_meas : Measurable (fun t : ℝ ↦ 3 * t ^ (6 / 5 : ℝ)) :=
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).measurable
  refine ⟨lam, hlam.mono fun σ hσ ↦ ?_, by simpa using hred⟩
  rwa [isYieldEulerLotka_iff_isGenEulerLotka hm_meas, map_add_one_driftDiffusionPerturb] at hσ

end

end Papers.arxiv_2605_16693
