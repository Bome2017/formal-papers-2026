module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Eduardo Nakano, Chang C. Y.
   Dorea, "Unified formulas for conditional quantities and transportation functionals",
   arXiv:2606.06346, https://arxiv.org/abs/2606.06346. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ConvexOrder.QuantileTransport
public import Papers.arxiv_2606_06346.ConditionalQuantities
public import Papers.arxiv_2606_06346.DistributionalDerivatives
public import Papers.arxiv_2606_06346.MomentBounds
public import Papers.arxiv_2606_06346.TransportationFunctionals

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Bernoulli
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Quantile
import TauCeti.Probability.Distributions.Bernoulli.Support
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Counterexamples and Sharp Repairs for Statement Discrepancies in arXiv:2606.06346

Compiling genuine-carrier counterexamples and sharp repaired theorems for four compiled-source
discrepancies in `On_conditional_expectations.tex`
(`arXiv:2606.06346`):

1. **Discrete `1/Δt` pointwise limits & hazard**: on `X = Y ~ Ber(1, 0, 1/2)` cast to `ℝ` with
   `g(x, y) = 1` and `t = 0 ∈ Supp(Y)`, dividing by `Δt` makes the localized expectation,
   interval probability, and discrete hazard quotient diverge to `+∞` as `Δt → 0⁺`. Omitting
   `1/Δt` pointwise or pairing against test functions restores convergence
   (`Papers.«arxiv-2606.06346».ConditionalQuantities`).
2. **Power-`r` (`r > 1`) CDF & survival formulas**: for every `1 < r`, non-degenerate two-point and
   Bernoulli laws refute the `L^r` CDF Wasserstein identity, `L^r` survival upper transportation
   identity, and both `L^r` survival bounds; we bridge the true `r = 1` survival/CDF identities and
   general `r ≥ 1` quantile identities (`Papers.«arxiv-2606.06346».MomentBounds`,
   `Papers.«arxiv-2606.06346».TransportationFunctionals`).
3. **Standardized sums without uncorrelatedness**: for dependent `X₁ = X₂ ~ Ber(1, 0, 1/2)`,
   `Var(Z₂) = 2 ≠ 1`, violating the unit-variance formulas in terms of `γ₂`; we prove the sharp
   repaired identities `W₂² = Var(id; ρ) + 1 - 2 γ₂` and `W̄₂² = Var(id; ρ) + 1 + 2 γ₂`.
4. **Limit–integral interchange in Heaviside difference-quotient proofs**: away from `x₀`,
   `heavisideDiffQuot x₀ ε x → 0` as `ε → 0⁺`, hence a.e. under `volume` and `gaussianReal 0 1`.
   The inside-limit integral vanishes, contrasting with the valid outside-limit formulas in
   `Papers.«arxiv-2606.06346».DistributionalDerivatives` and `ConditionalQuantities`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.06346»`:

* `discrete_div_tendsto_atTop_bernoulli`,
  `repaired_discrete_pointwise_of_countable`,
  `repaired_discrete_distributional_of_countable`,
  `repaired_discrete_bernoulli_witness`
* `bernoulli_wassersteinDist_ne_integral_cdf_of_one_lt`,
  `twoPointMeasure_antithetic_ne_integral_cdf_of_one_lt`,
  `shifted_twoPointMeasure_lt_integral_survival_of_one_lt`,
  `repaired_survival_cdf_sandwich_of_one`,
  `repaired_quantile_sandwich_of_one_le`
* `wasserstein_two_sq_gaussianReal_of_centered`,
  `standardized_sum_bernoulli_dependent_counterexample`
* `tendsto_heavisideDiffQuot_of_ne`,
  `tendsto_heavisideDiffQuot_self`,
  `ae_tendsto_heavisideDiffQuot_of_nullSingleton`,
  `integral_limUnder_heavisideDiffQuot_mul_eq_zero`,
  `heavisideDiffQuot_interchange_counterexample`,
  `gaussianReal_heavisideDiffQuot_interchange_counterexample`

## Source correspondence

* `On_conditional_expectations.tex` (`arXiv:2606.06346`):
  * `\label{prop-disc-1}` (L555–577), `\label{prop-disc-2}` (L668–687), Subsection 3.4
    `\label{The risk function}` (L867–901):
    `discrete_div_tendsto_atTop_bernoulli`,
    `repaired_discrete_pointwise_of_countable`,
    `repaired_discrete_distributional_of_countable`.
  * `\label{ine-geral-r}` (L1735–1868), `\eqref{1-id}` (L1831–1842), `\eqref{2-id}` (L1845–1863),
    `\label{Wasserstein distance}` (L1992–2004), `\label{Wasserstein distance-1}` (L2049–2066):
    `bernoulli_wassersteinDist_ne_integral_cdf_of_one_lt`,
    `twoPointMeasure_antithetic_ne_integral_cdf_of_one_lt`,
    `shifted_twoPointMeasure_lt_integral_survival_of_one_lt`,
    `repaired_survival_cdf_sandwich_of_one`,
    `repaired_quantile_sandwich_of_one_le`.
  * `\label{rem-pre}` (L2356–2377) with standardized sum setup (L2288–2296):
    `wasserstein_two_sq_gaussianReal_of_centered`,
    `standardized_sum_bernoulli_dependent_counterexample`.
  * Proof of `\label{pro-main}` (L260–300, `\eqref{eq-lim}`) and proof of `\label{prop-2}`
    (L485–499): `heavisideDiffQuot_interchange_counterexample`,
    `gaussianReal_heavisideDiffQuot_interchange_counterexample`.
-/

public section

noncomputable section

open Distribution Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Distributions ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2606_06346

/-! ### Erratum 1: Discrete `1/Δt` Pointwise Limits and Hazard Rate -/

section Erratum1Discrete

private lemma not_exists_tendsto_nhds_of_tendsto_atTop {α : Type*} {f : α → ℝ}
    {l : Filter α} [NeBot l] (hf : Tendsto f l atTop) :
    ¬ ∃ L : ℝ, Tendsto f l (𝓝 L) := by
  rintro ⟨L, hL⟩
  obtain ⟨x, hx1, hx2⟩ :=
    ((hf.eventually (eventually_gt_atTop (L + 1))).and
      (hL.eventually (eventually_lt_nhds (lt_add_one L)))).exists
  linarith

private lemma integral_ite_one_eq_measureReal_err {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hY : Measurable Y) (t Δt : ℝ) :
    ∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then (1 : ℝ) else 0) ∂P =
      P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} := by
  let s : Set Ω := {ω | t ≤ Y ω ∧ Y ω < t + Δt}
  have hs : MeasurableSet s :=
    (measurableSet_le measurable_const hY).inter (measurableSet_lt hY measurable_const)
  rw [← integral_indicator_one hs]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    by_cases hω : t ≤ Y ω ∧ Y ω < t + Δt <;> simp [s, hω])

/-- **Counterexample for `\label{prop-disc-1}`, `\label{prop-disc-2}`, and Subsection 3.4**:
for `X = Y ~ Ber((1 : ℕ), 0, 1/2)` cast to `ℝ`, `g(x, y) = 1`, and `t = 0 ∈ Supp(Y)`, the
`1/Δt`-normalized localized expectation, interval probability, and discrete hazard quotient all
diverge to `+∞` as `Δt → 0⁺` and admit no finite real limit. -/
theorem discrete_div_tendsto_atTop_bernoulli :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let P : Measure ℕ := Ber((1 : ℕ), 0, p)
    let Y : ℕ → ℝ := Nat.cast
    HasLaw Y Ber((1 : ℝ), 0, p) P ∧
    (0 : ℝ) ∈ (P.map Y).support ∧
    P.real {ω | Y ω = 0} = 1 / 2 ∧
    0 < P.real {ω | Y ω = 0} ∧
    0 < P.real {ω | 0 ≤ Y ω} ∧
    Tendsto (fun Δt : ℝ ↦
      (∫ ω, (if 0 ≤ Y ω ∧ Y ω < 0 + Δt then (1 : ℝ) else 0) ∂P) / Δt)
      (𝓝[>] 0) atTop ∧
    (¬ ∃ L : ℝ, Tendsto (fun Δt : ℝ ↦
      (∫ ω, (if 0 ≤ Y ω ∧ Y ω < 0 + Δt then (1 : ℝ) else 0) ∂P) / Δt)
      (𝓝[>] 0) (𝓝 L)) ∧
    Tendsto (fun Δt : ℝ ↦ P.real {ω | 0 ≤ Y ω ∧ Y ω < 0 + Δt} / Δt)
      (𝓝[>] 0) atTop ∧
    (¬ ∃ L : ℝ, Tendsto (fun Δt : ℝ ↦ P.real {ω | 0 ≤ Y ω ∧ Y ω < 0 + Δt} / Δt)
      (𝓝[>] 0) (𝓝 L)) ∧
    Tendsto (fun Δt : ℝ ↦
      ((P[| {ω | 0 ≤ Y ω}]).real {ω | 0 ≤ Y ω ∧ Y ω < 0 + Δt}) / Δt)
      (𝓝[>] 0) atTop ∧
    (¬ ∃ L : ℝ, Tendsto (fun Δt : ℝ ↦
      ((P[| {ω | 0 ≤ Y ω}]).real {ω | 0 ≤ Y ω ∧ Y ω < 0 + Δt}) / Δt)
      (𝓝[>] 0) (𝓝 L)) := by
  intro p P Y
  have hY : Measurable Y := Measurable.of_discrete
  have hLaw : HasLaw Y Ber((1 : ℝ), 0, p) P :=
    TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p
  have hsupp0 : (0 : ℝ) ∈ (P.map Y).support := by
    have hp0 : p ≠ 0 := fun h ↦ by have hv := congrArg Subtype.val h; norm_num [p] at hv
    have hp1 : p ≠ 1 := fun h ↦ by have hv := congrArg Subtype.val h; norm_num [p] at hv
    rw [hLaw.map_eq, TauCeti.Probability.support_bernoulliMeasure]; simp [hp0, hp1]
  have hsing : P.real {ω | Y ω = 0} = 1 / 2 := by
    rw [show {ω : ℕ | Y ω = 0} = {0} from by ext ω; simp [Y],
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by decide) rfl]
    norm_num [p]
  have hsurv_val : P.real {ω | 0 ≤ Y ω} = 1 := by
    rw [show {ω : ℕ | 0 ≤ Y ω} = Set.univ from by ext ω; simp [Y], probReal_univ]
  have hev_prob : (fun Δt : ℝ ↦ P.real {ω | 0 ≤ Y ω ∧ Y ω < 0 + Δt} / Δt) =ᶠ[𝓝[>] 0]
      (fun Δt : ℝ ↦ (1 / 2 : ℝ) * Δt⁻¹) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with Δt hΔt
    have hset : {ω : ℕ | 0 ≤ Y ω ∧ Y ω < 0 + Δt} = {0} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, zero_add, Y]
      refine ⟨fun ⟨_, hlt⟩ ↦ by_contradiction fun hne ↦ ?_,
        fun h ↦ h ▸ ⟨Nat.cast_nonneg 0, by simpa using hΔt.1⟩⟩
      have h1 : (1 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      linarith [hΔt.2]
    have hzero : P.real ({0} : Set ℕ) = 1 / 2 := by
      rw [← hsing]; congr 1; ext ω; simp [Y]
    rw [hset, hzero, div_eq_mul_inv]
  have htop_prob : Tendsto (fun Δt : ℝ ↦ P.real {ω | 0 ≤ Y ω ∧ Y ω < 0 + Δt} / Δt)
      (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)).congr' hev_prob.symm
  have htop_int : Tendsto (fun Δt : ℝ ↦
      (∫ ω, (if 0 ≤ Y ω ∧ Y ω < 0 + Δt then (1 : ℝ) else 0) ∂P) / Δt) (𝓝[>] 0) atTop :=
    htop_prob.congr fun Δt ↦ by rw [integral_ite_one_eq_measureReal_err hY 0 Δt]
  have htop_haz : Tendsto (fun Δt : ℝ ↦
      ((P[| {ω | 0 ≤ Y ω}]).real {ω | 0 ≤ Y ω ∧ Y ω < 0 + Δt}) / Δt) (𝓝[>] 0) atTop :=
    htop_prob.congr fun Δt ↦ by
      rw [cond_real_of_subset (t := {ω | 0 ≤ Y ω ∧ Y ω < 0 + Δt}) .of_discrete (fun _ h ↦ h.1),
        hsurv_val, div_one]
  exact ⟨hLaw, hsupp0, hsing, by linarith, by linarith,
    htop_int, not_exists_tendsto_nhds_of_tendsto_atTop htop_int,
    htop_prob, not_exists_tendsto_nhds_of_tendsto_atTop htop_prob,
    htop_haz, not_exists_tendsto_nhds_of_tendsto_atTop htop_haz⟩

/-- **Sharp pointwise repair for `\label{prop-disc-1}`, `\label{prop-disc-2}`, and Subsection 3.4**:
omitting the `1/Δt` denominator restores valid pointwise `Δt → 0⁺` convergence for every countable
discrete pair `(X, Y)`. -/
theorem repaired_discrete_pointwise_of_countable {Ω I J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Countable I] {X Y : Ω → ℝ} {g : ℝ × ℝ → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hg_int : Integrable (fun ω ↦ g (X ω, Y ω)) P)
    {x : I → ℝ} (hx_inj : Injective x) (y : J → ℝ)
    (hsupp : ∀ᵐ ω ∂P, ∃ i j, X ω = x i ∧ Y ω = y j) {t : ℝ}
    (hsurv_pos : 0 < P.real {ω | t ≤ Y ω}) :
    Tendsto (fun Δt : ℝ ↦ ∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then g (X ω, Y ω) else 0) ∂P)
      (𝓝[>] 0) (𝓝 (@ite _ (∃ j, y j = t) (Classical.propDecidable _)
        (∑' i : I, g (x i, t) * P.real {ω | X ω = x i ∧ Y ω = t}) 0)) ∧
    Tendsto (fun Δt : ℝ ↦ P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt}) (𝓝[>] 0)
      (𝓝 (@ite _ (∃ j, y j = t) (Classical.propDecidable _) (P.real {ω | Y ω = t}) 0)) ∧
    Tendsto (fun Δt : ℝ ↦ (P[| {ω | t ≤ Y ω}]).real {ω | t ≤ Y ω ∧ Y ω < t + Δt})
      (𝓝[>] 0) (𝓝 ((@ite _ (∃ j, y j = t) (Classical.propDecidable _)
        (P.real {ω | Y ω = t}) 0) / (P.real {ω | Y ω = t} + (1 - cdf (P.map Y) t)))) := by
  have hYsupp : ∀ᵐ ω ∂P, ∃ j, Y ω = y j := hsupp.mono fun _ ⟨_, j, _, hj⟩ ↦ ⟨j, hj⟩
  exact ⟨tendsto_integral_Ico_of_countable hX hY hg_int hx_inj y hsupp t,
    tendsto_measureReal_Ico_of_countable hY y hYsupp t,
    tendsto_hazard_Ico_of_countable hY y hYsupp hsurv_pos⟩

/-- **Sharp distributional `1/Δt` repair for `\label{prop-disc-1}` and `\label{prop-disc-2}`**:
pairing the `1/Δt`-normalized localized quantities against any test function
`φ : 𝓓((⊤ : Opens ℝ), ℝ)` yields valid convergence as `Δt → 0⁺`. -/
theorem repaired_discrete_distributional_of_countable {Ω I J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Countable I] [Countable J] {X Y : Ω → ℝ}
    {g : ℝ × ℝ → ℝ} (hX : Measurable X) (hY : Measurable Y) (hg : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (X ω, Y ω)) P) {x : I → ℝ} (hx_inj : Injective x)
    {y : J → ℝ} (hy_inj : Injective y) (hsupp : ∀ᵐ ω ∂P, ∃ i j, X ω = x i ∧ Y ω = y j)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Tendsto (fun Δt : ℝ ↦
      ∫ t, (∫ ω, (if t ≤ Y ω ∧ Y ω < t + Δt then g (X ω, Y ω) else 0) ∂P) / Δt * φ t)
      (𝓝[>] 0) (𝓝 (∑' p : I × J,
        g (x p.1, y p.2) * P.real {ω | X ω = x p.1 ∧ Y ω = y p.2} * φ (y p.2))) ∧
    Tendsto (fun Δt : ℝ ↦ ∫ t, P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} / Δt * φ t)
      (𝓝[>] 0) (𝓝 (∑' j : J, P.real {ω | Y ω = y j} * φ (y j))) :=
  ⟨tendsto_integral_div_mul_testFunction_of_countable hX hY hg hg_int hx_inj hy_inj hsupp φ,
    tendsto_measureReal_div_mul_testFunction_of_countable hY hy_inj
      (hsupp.mono fun _ ⟨_, j, _, hj⟩ ↦ ⟨j, hj⟩) φ⟩

/-- **Evaluation of both repairs on `Ber((1 : ℕ), 0, 1/2)` at `t = 0`**: without `1/Δt` the
localized probability and discrete hazard converge to `1/2`, and with `1/Δt` paired against
`φ : 𝓓((⊤ : Opens ℝ), ℝ)` the limit is `(1/2) * φ 0 + (1/2) * φ 1`. -/
theorem repaired_discrete_bernoulli_witness (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let P : Measure ℕ := Ber((1 : ℕ), 0, p)
    let Y : ℕ → ℝ := Nat.cast
    Tendsto (fun Δt : ℝ ↦ P.real {ω | 0 ≤ Y ω ∧ Y ω < 0 + Δt}) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun Δt : ℝ ↦ (P[| {ω | 0 ≤ Y ω}]).real {ω | 0 ≤ Y ω ∧ Y ω < 0 + Δt})
      (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) ∧
    Tendsto (fun Δt : ℝ ↦ ∫ t, P.real {ω | t ≤ Y ω ∧ Y ω < t + Δt} / Δt * φ t)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * φ 0 + (1 / 2 : ℝ) * φ 1)) := by
  classical
  intro p P Y
  have hY : Measurable Y := Measurable.of_discrete
  have hsupp : ∀ᵐ ω ∂P, ∃ j : ℕ, Y ω = (j : ℝ) := ae_of_all _ fun ω ↦ ⟨ω, rfl⟩
  have hsing : P.real {ω | Y ω = 0} = 1 / 2 := by
    rw [show {ω : ℕ | Y ω = 0} = {0} from by ext ω; simp [Y],
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by decide) rfl]
    norm_num [p]
  have hsurv : P.real {ω | 0 ≤ Y ω} = 1 := by
    rw [show {ω : ℕ | 0 ≤ Y ω} = Set.univ from by ext ω; simp [Y], probReal_univ]
  have hpt := tendsto_measureReal_Ico_of_countable (P := P) (Y := Y) hY Nat.cast hsupp 0
  rw [ite_eq_left (⟨0, Nat.cast_zero⟩ : ∃ j : ℕ, (j : ℝ) = 0), hsing] at hpt
  have hhaz := tendsto_hazard_Ico_of_countable (P := P) (Y := Y) hY Nat.cast hsupp
    (by rw [hsurv]; norm_num)
  have hcdf0 : cdf (P.map Y) 0 = 1 / 2 := by
    rw [(TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p).map_eq,
      TauCeti.Probability.cdf_bernoulliMeasure]
    norm_num [p]
  rw [ite_eq_left (⟨0, Nat.cast_zero⟩ : ∃ j : ℕ, (j : ℝ) = 0), hsing, hcdf0] at hhaz
  have hhaz' : Tendsto (fun Δt : ℝ ↦ (P[| {ω | 0 ≤ Y ω}]).real {ω | 0 ≤ Y ω ∧ Y ω < 0 + Δt})
      (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
    simpa only [show (1 / 2 : ℝ) / (1 / 2 + (1 - 1 / 2)) = 1 / 2 by norm_num] using hhaz
  have hdist := tendsto_measureReal_div_mul_testFunction_of_countable (P := P) (Y := Y) hY
    Nat.cast_injective hsupp φ
  have htsum : (∑' j : ℕ, P.real {ω | Y ω = (j : ℝ)} * φ (j : ℝ)) =
      (1 / 2 : ℝ) * φ 0 + (1 / 2 : ℝ) * φ 1 := by
    have hterm : ∀ j : ℕ, P.real {ω | Y ω = (j : ℝ)} * φ (j : ℝ) =
        if j = 0 then (1 / 2 : ℝ) * φ 0 else if j = 1 then (1 / 2 : ℝ) * φ 1 else 0 := fun j ↦ by
      rw [show {ω : ℕ | Y ω = (j : ℝ)} = {j} from by ext ω; simp [Y]]
      rcases j with _ | _ | j
      · rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0)
          (by decide) rfl]; norm_num [p]
      · rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1)
          rfl (by decide)]; norm_num [p]
      · rw [bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton (j + 2))
          (by simp) (by simp), zero_mul]; simp
    simp_rw [hterm]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [hj.1, hj.2]]
    simp
  rw [htsum] at hdist
  exact ⟨hpt, hhaz', hdist⟩

end Erratum1Discrete

/-! ### Erratum 2: CDF and Survival Integral Formulas for `r > 1` -/

section Erratum2CdfPower

private lemma quantile_twoPointMeasure_of_le_half' {a b u : ℝ} (hab : a < b) (hu0 : 0 < u)
    (hu : u ≤ 1 / 2) : (twoPointMeasure a b).quantile u = a := by
  have hu1 : u < 1 := by linarith
  refine le_antisymm ((Measure.quantile_le_iff _ hu0 hu1).mpr ?_) ?_
  · rw [cdf_twoPointMeasure hab a]; simp [hab]; linarith
  · by_contra hlt; push Not at hlt
    have hc : cdf (twoPointMeasure a b) ((twoPointMeasure a b).quantile u) < u := by
      rw [cdf_twoPointMeasure hab]; simp [hlt, hu0]
    exact lt_irrefl _ ((Measure.lt_quantile_iff (twoPointMeasure a b) hu0 hu1).mpr hc)

private lemma quantile_twoPointMeasure_of_half_lt' {a b u : ℝ} (hab : a < b) (hu : 1 / 2 < u)
    (hu1 : u < 1) : (twoPointMeasure a b).quantile u = b := by
  have hu0 : 0 < u := by linarith
  refine le_antisymm ((Measure.quantile_le_iff _ hu0 hu1).mpr ?_) ?_
  · rw [cdf_twoPointMeasure hab b]; simp [hab.not_gt, hu1.le]
  · by_contra hlt; push Not at hlt
    have hc : cdf (twoPointMeasure a b) ((twoPointMeasure a b).quantile u) < u := by
      rw [cdf_twoPointMeasure hab]
      split_ifs <;> linarith
    exact lt_irrefl _ ((Measure.lt_quantile_iff (twoPointMeasure a b) hu0 hu1).mpr hc)

private lemma memLp_bernoulliMeasure_real (p : unitInterval) (r : ℝ) :
    MemLp id (ENNReal.ofReal r) Ber((1 : ℝ), 0, p) :=
  (TauCeti.hasFiniteMoment_bernoulliMeasure (ENNReal.ofReal r) (1 : ℝ) 0 p).memLp_id

private lemma memLp_twoPointMeasure_of_bounds {a b : ℝ} (hab : a ≤ b) (r : ℝ) :
    MemLp id (ENNReal.ofReal r) (twoPointMeasure a b) := by
  have hsupp : ∀ᵐ x ∂(twoPointMeasure a b), x ∈ Set.Icc a b := by
    rw [ae_iff, show {x : ℝ | x ∉ Set.Icc a b} = (Set.Icc a b)ᶜ from rfl, twoPointMeasure_def,
      add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Icc.compl,
      Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [hab]
  refine MemLp.of_bound aestronglyMeasurable_id (max |a| |b|) (hsupp.mono fun x hx ↦ ?_)
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
    hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

private lemma integral_twoPointMeasure' (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x, f x ∂(twoPointMeasure a b) = (f a + f b) / 2 := by
  have hhalf : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  rw [twoPointMeasure_def, integral_add_measure ((integrable_dirac (by simp)).smul_measure hhalf)
      ((integrable_dirac (by simp)).smul_measure hhalf),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]
  norm_num; ring

private lemma variance_twoPointMeasure_pos {a b : ℝ} (hab : a < b) :
    0 < variance id (twoPointMeasure a b) := by
  have hmem2 : MemLp id 2 (twoPointMeasure a b) := by
    simpa only [ENNReal.ofReal_ofNat] using memLp_twoPointMeasure_of_bounds hab.le 2
  rw [variance_eq_sub hmem2]
  change (∫ x, x ^ 2 ∂(twoPointMeasure a b)) - (∫ x, x ∂(twoPointMeasure a b)) ^ 2 > 0
  rw [integral_twoPointMeasure' (fun x ↦ x ^ 2) a b, integral_twoPointMeasure' (fun x ↦ x) a b]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hab)]

/-- **Counterexample 2(a) for `\label{Wasserstein distance}` and `\eqref{2-id}`**:
for every `1 < r`, on the non-degenerate Bernoulli laws `μ = Ber(1, 0, 1/4)` and
`ν = Ber(1, 0, 3/4)`, we have
`W_r^r(μ, ν) = ∫₀¹ |F_μ⁻¹(u) - F_ν⁻¹(u)|^r du = 1/2 ≠ (1/2)^r = ∫ |F_μ(t) - F_ν(t)|^r dt`. -/
theorem bernoulli_wassersteinDist_ne_integral_cdf_of_one_lt {r : ℝ} (hr : 1 < r) :
    let p₁ : unitInterval := ⟨1 / 4, by norm_num⟩
    let p₂ : unitInterval := ⟨3 / 4, by norm_num⟩
    let μ : Measure ℝ := Ber((1 : ℝ), 0, p₁)
    let ν : Measure ℝ := Ber((1 : ℝ), 0, p₂)
    0 < variance id μ ∧ 0 < variance id ν ∧
    (TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν).toReal ^ r = 1 / 2 ∧
    (∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| ^ r) = 1 / 2 ∧
    (∫ t : ℝ, |cdf μ t - cdf ν t| ^ r) = (1 / 2 : ℝ) ^ r ∧
    (∫ t : ℝ, |(1 - cdf μ t) - (1 - cdf ν t)| ^ r) = (1 / 2 : ℝ) ^ r ∧
    (TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν).toReal ^ r ≠
      ∫ t : ℝ, |cdf μ t - cdf ν t| ^ r ∧
    (∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| ^ r) ≠
      ∫ t : ℝ, |cdf μ t - cdf ν t| ^ r := by
  intro p₁ p₂ μ ν
  have hv1 : 0 < variance id μ := by
    rw [TauCeti.Probability.variance_id_bernoulliMeasure]; norm_num [p₁]
  have hv2 : 0 < variance id ν := by
    rw [TauCeti.Probability.variance_id_bernoulliMeasure]; norm_num [p₂]
  have hmem1 := memLp_bernoulliMeasure_real p₁ r
  have hmem2 := memLp_bernoulliMeasure_real p₂ r
  have hp1 : (p₁ : ℝ) = 1 / 4 := rfl
  have hp2 : (p₂ : ℝ) = 3 / 4 := rfl
  have hq_val : (∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| ^ r) = 1 / 2 := by
    rw [← integral_unitUniformMeasure]
    have hfun : (fun u : ℝ ↦ |μ.quantile u - ν.quantile u| ^ r) =ᵐ[unitUniformMeasure]
        (Set.Ioc (1 / 4 : ℝ) (3 / 4)).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
      have hq1 : μ.quantile u = if u ≤ 3 / 4 then 0 else 1 := by
        dsimp only [μ]
        rw [quantile_bernoulliMeasure_one_zero (by norm_num [p₁]) hu.1 hu.2, hp1]
        norm_num
      have hq2 : ν.quantile u = if u ≤ 1 / 4 then 0 else 1 := by
        dsimp only [ν]
        rw [quantile_bernoulliMeasure_one_zero (by norm_num [p₂]) hu.1 hu.2, hp2]
        norm_num
      rw [hq1, hq2, Set.indicator_apply]
      by_cases h1 : u ≤ 1 / 4
      · rw [ite_eq_left h1, ite_eq_left (by linarith : u ≤ 3 / 4),
          ite_eq_right (fun h : u ∈ Set.Ioc (1 / 4 : ℝ) (3 / 4) ↦ h1.not_gt h.1)]
        simp [Real.zero_rpow (by linarith : r ≠ 0)]
      · by_cases h2 : u ≤ 3 / 4
        · have hmem : u ∈ Set.Ioc (1 / 4 : ℝ) (3 / 4) := ⟨lt_of_not_ge h1, h2⟩
          rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left hmem]; simp
        · rw [ite_eq_right h2, ite_eq_right h1,
            ite_eq_right (fun h : u ∈ Set.Ioc (1 / 4 : ℝ) (3 / 4) ↦ h2 h.2)]
          simp [Real.zero_rpow (by linarith : r ≠ 0)]
    rw [integral_congr_ae hfun, integral_indicator measurableSet_Ioc, setIntegral_const,
      unitUniformMeasure_def, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      show Set.Ioc (1 / 4 : ℝ) (3 / 4) ∩ Set.Icc 0 1 = Set.Ioc (1 / 4) (3 / 4) from by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith [h.1], by linarith [h.2]⟩⟩,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, mul_one]
    norm_num
  have hW_val : (TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν).toReal ^ r = 1 / 2 := by
    rw [wassersteinDist_rpow_eq_intervalIntegral_quantile_sub hr.le hmem1 hmem2, hq_val]
  have hcdf_val : (∫ t : ℝ, |cdf μ t - cdf ν t| ^ r) = (1 / 2 : ℝ) ^ r := by
    have hfun : (fun t : ℝ ↦ |cdf μ t - cdf ν t| ^ r) =
        (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 / 2 : ℝ) ^ r) := by
      ext t; dsimp only [μ, ν]
      rw [cdf_bernoulliMeasure_one_zero, cdf_bernoulliMeasure_one_zero, hp1, hp2]
      by_cases ht0 : t < 0
      · rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ico (0 : ℝ) 1 ↦ ht0.not_ge h.1)]
        simp [ht0, Real.zero_rpow (by linarith : r ≠ 0)]
      · by_cases ht1 : t < 1
        · rw [Set.indicator_of_mem (⟨not_lt.mp ht0, ht1⟩ : t ∈ Set.Ico (0 : ℝ) 1)]
          simp [ht0, ht1]; norm_num
        · rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ico (0 : ℝ) 1 ↦ ht1 h.2)]
          simp [ht0, ht1, Real.zero_rpow (by linarith : r ≠ 0)]
    rw [hfun, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le zero_le_one, sub_zero, one_mul]
  have hsurv_val : (∫ t : ℝ, |(1 - cdf μ t) - (1 - cdf ν t)| ^ r) = (1 / 2 : ℝ) ^ r := by
    rw [← hcdf_val]; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [show (1 - cdf μ t) - (1 - cdf ν t) = -(cdf μ t - cdf ν t) by ring, abs_neg]
  have hlt : (1 / 2 : ℝ) ^ r < 1 / 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hr
  exact ⟨hv1, hv2, hW_val, hq_val, hcdf_val, hsurv_val,
    by rw [hW_val, hcdf_val]; exact hlt.ne', by rw [hq_val, hcdf_val]; exact hlt.ne'⟩

/-- **Counterexample 2(b) for `\label{ine-geral-r}` upper bound, `\eqref{1-id}`, and
`\label{Wasserstein distance-1}`**: for every `1 < r`, on the non-degenerate equal-marginal law
`μ = twoPointMeasure 0 2` under `π = μ.antitheticCoupling μ`, we have
`∫ (1 - |(1 - cdf μ t) + (1 - cdf μ t) - 1|^r) dt = 2 < 2^r = E_π|X - Y|^r = W̄_r^r(μ, μ)`. -/
theorem twoPointMeasure_antithetic_ne_integral_cdf_of_one_lt {r : ℝ} (hr : 1 < r) :
    let μ : Measure ℝ := twoPointMeasure 0 2
    let π : Measure (ℝ × ℝ) := μ.antitheticCoupling μ
    TauCeti.IsCoupling π μ μ ∧
    0 < variance id μ ∧
    (∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) = (2 : ℝ) ^ r ∧
    (∫ u in (0 : ℝ)..1, |μ.quantile u - μ.quantile (1 - u)| ^ r) = (2 : ℝ) ^ r ∧
    upperWassersteinDist r μ μ ^ r = (2 : ℝ) ^ r ∧
    (∫ t : ℝ, (1 - |(1 - cdf μ t) + (1 - cdf μ t) - 1| ^ r)) = 2 ∧
    (∫ t : ℝ, (1 - |cdf μ t + cdf μ t - 1| ^ r)) = 2 ∧
    (∫ t : ℝ, (1 - |(1 - cdf μ t) + (1 - cdf μ t) - 1| ^ r)) <
      ∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π ∧
    (∫ u in (0 : ℝ)..1, |μ.quantile u - μ.quantile (1 - u)| ^ r) ≠
      ∫ t : ℝ, (1 - |cdf μ t + cdf μ t - 1| ^ r) ∧
    upperWassersteinDist r μ μ ^ r ≠
      ∫ t : ℝ, (1 - |cdf μ t + cdf μ t - 1| ^ r) := by
  intro μ π
  have hcoup : TauCeti.IsCoupling π μ μ := μ.isCoupling_antitheticCoupling μ
  have hvar : 0 < variance id μ := variance_twoPointMeasure_pos zero_lt_two
  have hq_val : (∫ u in (0 : ℝ)..1, |μ.quantile u - μ.quantile (1 - u)| ^ r) = (2 : ℝ) ^ r := by
    rw [← integral_unitUniformMeasure]
    have hnot_half : ∀ᵐ u ∂unitUniformMeasure, u ≠ (1 / 2 : ℝ) := by rw [ae_iff]; simp
    have hae : (fun u : ℝ ↦ |μ.quantile u - μ.quantile (1 - u)| ^ r) =ᵐ[unitUniformMeasure]
        fun _ ↦ (2 : ℝ) ^ r := by
      filter_upwards [ae_mem_Ioo_unitUniformMeasure, hnot_half] with u hu hne
      rcases lt_trichotomy u (1 / 2) with hlt | rfl | hgt
      · rw [quantile_twoPointMeasure_of_le_half' zero_lt_two hu.1 hlt.le,
          quantile_twoPointMeasure_of_half_lt' zero_lt_two (by linarith) (by linarith [hu.1])]
        norm_num
      · exact absurd rfl hne
      · rw [quantile_twoPointMeasure_of_half_lt' zero_lt_two hgt hu.2,
          quantile_twoPointMeasure_of_le_half' zero_lt_two (by linarith [hu.2]) (by linarith)]
        norm_num
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hpi_val : (∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) = (2 : ℝ) ^ r := by
    rw [integral_rpow_abs_sub_antitheticCoupling μ μ r, hq_val]
  have hmem := memLp_twoPointMeasure_of_bounds zero_le_two r
  have hW_val : upperWassersteinDist r μ μ ^ r = (2 : ℝ) ^ r := by
    rw [upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub hr.le hmem hmem,
      hq_val]
  have hcdf_val : (∫ t : ℝ, (1 - |cdf μ t + cdf μ t - 1| ^ r)) = 2 := by
    have hfun : (fun t : ℝ ↦ 1 - |cdf μ t + cdf μ t - 1| ^ r) =
        (Set.Ico (0 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      dsimp only [μ]
      rw [cdf_twoPointMeasure zero_lt_two, Set.indicator_apply]
      by_cases h0 : t < 0
      · have hnot : t ∉ Set.Ico (0 : ℝ) 2 := fun h ↦ h0.not_ge h.1
        simp [h0, hnot]
      · by_cases h2 : t < 2
        · have hmemI : t ∈ Set.Ico (0 : ℝ) 2 := ⟨not_lt.mp h0, h2⟩
          simp [h0, h2, hmemI]
          norm_num [Real.zero_rpow (by linarith : r ≠ 0)]
        · have hnot : t ∉ Set.Ico (0 : ℝ) 2 := fun h ↦ h2 h.2
          simp [h0, h2, hnot]
    rw [hfun, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le zero_le_two, sub_zero, mul_one]
  have hsurv_val : (∫ t : ℝ, (1 - |(1 - cdf μ t) + (1 - cdf μ t) - 1| ^ r)) = 2 := by
    rw [← hcdf_val]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [show (1 - cdf μ t) + (1 - cdf μ t) - 1 = -(cdf μ t + cdf μ t - 1) by ring, abs_neg]
  have hlt : (2 : ℝ) < (2 : ℝ) ^ r := by
    simpa only [Real.rpow_one] using Real.strictMono_rpow_of_base_gt_one one_lt_two hr
  exact ⟨hcoup, hvar, hpi_val, hq_val, hW_val, hsurv_val, hcdf_val,
    by rw [hsurv_val, hpi_val]; exact hlt,
    by rw [hq_val, hcdf_val]; exact hlt.ne',
    by rw [hW_val, hcdf_val]; exact hlt.ne'⟩

/-- **Counterexample 2(c) for `\label{ine-geral-r}` lower bound**:
for every `1 < r`, with `δ = (1 / 4 : ℝ) ^ (1 / (r - 1))`, `X ~ twoPointMeasure 0 (δ / 2)`,
and `Y = X + δ ~ twoPointMeasure δ (δ + δ / 2)`, both marginals are non-degenerate two-point laws
and `E|X - Y|^r = δ^r = δ / 4 < δ / 2 ≤ ∫ |(1 - cdf μ t) - (1 - cdf ν t)|^r dt`. -/
theorem shifted_twoPointMeasure_lt_integral_survival_of_one_lt {r : ℝ} (hr : 1 < r) :
    let δ : ℝ := (1 / 4 : ℝ) ^ (1 / (r - 1))
    let μ : Measure ℝ := twoPointMeasure 0 (δ / 2)
    let ν : Measure ℝ := twoPointMeasure δ (δ + δ / 2)
    let X : ℝ → ℝ := id
    let Y : ℝ → ℝ := fun x ↦ x + δ
    0 < δ ∧
    HasLaw X μ μ ∧
    HasLaw Y ν μ ∧
    0 < variance id μ ∧
    0 < variance id ν ∧
    (∫ x, |X x - Y x| ^ r ∂μ) = δ ^ r ∧
    δ ^ r = δ / 4 ∧
    Integrable (fun t : ℝ ↦ |(1 - cdf μ t) - (1 - cdf ν t)| ^ r) volume ∧
    δ / 2 ≤ ∫ t : ℝ, |(1 - cdf μ t) - (1 - cdf ν t)| ^ r ∧
    (∫ x, |X x - Y x| ^ r ∂μ) < ∫ t : ℝ, |(1 - cdf μ t) - (1 - cdf ν t)| ^ r := by
  intro δ μ ν X Y
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hr0 : 0 < r := by linarith
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
  have hδ_r_sub : δ ^ (r - 1) = 1 / 4 := by
    dsimp only [δ]; rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hr1.ne', Real.rpow_one]
  have hδ_r : δ ^ r = δ / 4 := by
    calc δ ^ r = δ ^ (1 + (r - 1)) := by congr 1; ring
      _ = δ ^ (1 : ℝ) * δ ^ (r - 1) := Real.rpow_add hδ_pos _ _
      _ = δ / 4 := by rw [Real.rpow_one, hδ_r_sub]; ring
  have hLawX : HasLaw X μ μ := HasLaw.id
  have hLawY : HasLaw Y ν μ := by
    refine ⟨(measurable_id.add_const δ).aemeasurable, ?_⟩
    have hm : Measurable Y := measurable_id.add_const δ
    dsimp only [μ, ν]
    rw [twoPointMeasure_def, twoPointMeasure_def, Measure.map_add _ _ hm, Measure.map_smul,
      Measure.map_smul, Measure.map_dirac' hm, Measure.map_dirac' hm]
    · simp only [Y, zero_add, add_comm (δ / 2) δ]
    · exact hm.aemeasurable
    · exact hm.aemeasurable
  have hexp : (∫ x, |X x - Y x| ^ r ∂μ) = δ ^ r := by
    rw [show (fun x : ℝ ↦ |X x - Y x| ^ r) = fun _ ↦ δ ^ r from funext fun x ↦ by
        simp [X, Y, abs_of_pos hδ_pos], integral_const, probReal_univ, one_smul]
  let f : ℝ → ℝ := fun t ↦ |(1 - cdf μ t) - (1 - cdf ν t)| ^ r
  have hf_meas : Measurable f := (continuous_abs.measurable.comp
    ((measurable_const.sub (monotone_cdf μ).measurable).sub
      (measurable_const.sub (monotone_cdf ν).measurable))).pow_const r
  have hab1 : (0 : ℝ) < δ / 2 := by linarith
  have hab2 : δ < δ + δ / 2 := by linarith
  have hf_bound : ∀ t : ℝ, f t ≤ (Set.Ico (0 : ℝ) (δ + δ / 2)).indicator (fun _ ↦ (1 : ℝ)) t :=
    fun t ↦ by
      dsimp only [f, μ, ν]
      rw [show (1 - cdf (twoPointMeasure 0 (δ / 2)) t) -
            (1 - cdf (twoPointMeasure δ (δ + δ / 2)) t) =
          cdf (twoPointMeasure δ (δ + δ / 2)) t - cdf (twoPointMeasure 0 (δ / 2)) t by ring]
      by_cases ht0 : t < 0
      · rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ico (0 : ℝ) (δ + δ / 2) ↦ ht0.not_ge h.1),
          cdf_twoPointMeasure hab1, cdf_twoPointMeasure hab2]
        simp [ht0, (by linarith : t < δ), Real.zero_rpow hr0.ne']
      · by_cases ht3 : t < δ + δ / 2
        · rw [Set.indicator_of_mem (⟨not_lt.mp ht0, ht3⟩ : t ∈ Set.Ico (0 : ℝ) (δ + δ / 2))]
          have hc1 := cdf_le_one (twoPointMeasure 0 (δ / 2)) t
          have hc2 := cdf_nonneg (twoPointMeasure δ (δ + δ / 2)) t
          have hc3 := cdf_nonneg (twoPointMeasure 0 (δ / 2)) t
          have hc4 := cdf_le_one (twoPointMeasure δ (δ + δ / 2)) t
          exact Real.rpow_le_one (abs_nonneg _)
            (abs_le.mpr ⟨by linarith, by linarith⟩) hr0.le
        · rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ico (0 : ℝ) (δ + δ / 2) ↦ ht3 h.2),
            cdf_twoPointMeasure hab1, cdf_twoPointMeasure hab2]
          simp [ht0, (by linarith : ¬ t < δ / 2), (by linarith : ¬ t < δ), ht3,
            Real.zero_rpow hr0.ne']
  have hf_int : Integrable f volume :=
    ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ico_lt_top.ne)).integrable_indicator
      measurableSet_Ico).mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun t ↦
        (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)).trans_le (hf_bound t))
  have hlow_fun : ∀ t : ℝ, (Set.Ico (δ / 2) δ).indicator (fun _ ↦ (1 : ℝ)) t ≤ f t := fun t ↦ by
    rw [Set.indicator_apply]
    by_cases ht : t ∈ Set.Ico (δ / 2) δ
    · dsimp only [f, μ, ν]; rw [cdf_twoPointMeasure hab1, cdf_twoPointMeasure hab2]
      simp [ht, (by linarith [ht.1] : ¬ t < 0), not_lt.mpr ht.1, ht.2]
    · simp only [ht, ↓reduceIte]; exact Real.rpow_nonneg (abs_nonneg _) r
  have hlo_int : δ / 2 ≤ ∫ t : ℝ, f t := by
    have hle := integral_mono ((integrableOn_const
      (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico) hf_int hlow_fun
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le (by linarith), mul_one, show δ - δ / 2 = δ / 2 by ring] at hle
    exact hle
  exact ⟨hδ_pos, hLawX, hLawY, variance_twoPointMeasure_pos (by linarith),
    variance_twoPointMeasure_pos (by linarith), hexp, hδ_r, hf_int, hlo_int,
    by rw [hexp, hδ_r]; linarith⟩

/-- **Sharp `r = 1` repair of `\label{ine-geral-r}`, `\eqref{1-id}`, `\eqref{2-id}`,
`\label{Wasserstein distance}`, and `\label{Wasserstein distance-1}`**: at `r = 1`, both the
survival/CDF Wasserstein identities and the marginal survival bounds hold for all probability
laws with finite first moments. -/
theorem repaired_survival_cdf_sandwich_of_one {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal = ∫ t : ℝ, |(1 - cdf μ t) - (1 - cdf ν t)| ∧
    upperWassersteinDist 1 μ ν = ∫ t : ℝ, (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|) ∧
    (∫ t : ℝ, |(1 - cdf μ t) - (1 - cdf ν t)|) ≤ (∫ z : ℝ × ℝ, |z.1 - z.2| ∂π) ∧
    (∫ z : ℝ × ℝ, |z.1 - z.2| ∂π) ≤ ∫ t : ℝ, (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|) := by
  have hμ1 : MemLp id (ENNReal.ofReal 1) μ :=
    ENNReal.ofReal_one.symm ▸ memLp_one_iff_integrable.mpr hμ
  have hν1 : MemLp id (ENNReal.ofReal 1) ν :=
    ENNReal.ofReal_one.symm ▸ memLp_one_iff_integrable.mpr hν
  have hW : (TauCeti.wassersteinEDist 1 μ ν).toReal =
      ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| := by
    simpa only [ENNReal.ofReal_one, Real.rpow_one] using
      wassersteinDist_rpow_eq_intervalIntegral_quantile_sub le_rfl hμ1 hν1
  have hU : upperWassersteinDist 1 μ ν =
      ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile (1 - u)| := by
    simpa only [Real.rpow_one] using
      upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub le_rfl hμ1 hν1
  have hlo : (∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u|) ≤ ∫ z : ℝ × ℝ, |z.1 - z.2| ∂π := by
    have h0 := integral_rpow_abs_sub_quantileCoupling_le hπ le_rfl hμ1 hν1
    rw [integral_rpow_abs_sub_quantileCoupling] at h0; simpa only [Real.rpow_one] using h0
  have hhi : (∫ z : ℝ × ℝ, |z.1 - z.2| ∂π) ≤
      ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile (1 - u)| := by
    have h0 := integral_rpow_abs_sub_le_antitheticCoupling hπ le_rfl hμ1 hν1
    rw [integral_rpow_abs_sub_antitheticCoupling] at h0; simpa only [Real.rpow_one] using h0
  rw [intervalIntegral_abs_quantile_sub_eq_integral_abs_one_sub_cdf hμ hν] at hW hlo
  rw [intervalIntegral_abs_quantile_sub_one_sub_eq_integral_one_sub_abs_one_sub_cdf_add hμ hν]
    at hU hhi
  exact ⟨hW, hU, hlo, hhi⟩

/-- **Sharp general-`r` (`1 ≤ r`) quantile repair**: for every `1 ≤ r`, the lower and upper
transportation functionals and coupling bounds hold in the quantile formulation under `L^r`
moment assumptions. -/
theorem repaired_quantile_sandwich_of_one_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r : ℝ} (hr : 1 ≤ r)
    (hμ : MemLp id (ENNReal.ofReal r) μ) (hν : MemLp id (ENNReal.ofReal r) ν)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal r) μ ν).toReal ^ r =
      ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| ^ r ∧
    upperWassersteinDist r μ ν ^ r =
      ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile (1 - u)| ^ r ∧
    (∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| ^ r) ≤
      (∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) ∧
    (∫ z : ℝ × ℝ, |z.1 - z.2| ^ r ∂π) ≤
      ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile (1 - u)| ^ r := by
  refine ⟨wassersteinDist_rpow_eq_intervalIntegral_quantile_sub hr hμ hν,
    upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub hr hμ hν, ?_, ?_⟩
  · simpa only [integral_rpow_abs_sub_quantileCoupling] using
      integral_rpow_abs_sub_quantileCoupling_le hπ hr hμ hν
  · simpa only [integral_rpow_abs_sub_antitheticCoupling] using
      integral_rpow_abs_sub_le_antitheticCoupling hπ hr hμ hν

end Erratum2CdfPower

/-! ### Erratum 3: Remark `\label{rem-pre}` Unit Variance Without Uncorrelatedness -/

section Erratum3RemPre

private lemma quantile_gaussianReal_zero_one_one_sub {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).quantile (1 - u) = -(gaussianReal 0 1).quantile u := by
  have hmono : StrictMono (cdf (gaussianReal 0 1)) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have h_noAtom : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  refine Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1) (hmono.strictMonoOn _) ?_
    ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hu.1 hu.2]

/-- **Sharp repair of Remark `\label{rem-pre}` for any centered `L²` probability law**:
for any `ρ : Measure ℝ` with `MemLp id 2 ρ` and `∫ x, x ∂ρ = 0`, letting `γ₂` be the quantile
correlation `∫ u in 0..1, ρ.quantile u * (gaussianReal 0 1).quantile u`, we have
`W₂²(ρ, N(0,1)) = Var(id; ρ) + 1 - 2 γ₂` and `W̄₂²(ρ, N(0,1)) = Var(id; ρ) + 1 + 2 γ₂`. -/
theorem wasserstein_two_sq_gaussianReal_of_centered (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : MemLp id 2 ρ) (hmean : ∫ x, x ∂ρ = 0) :
    IntervalIntegrable (fun u ↦ ρ.quantile u * (gaussianReal 0 1).quantile u) volume 0 1 ∧
    (TauCeti.wassersteinEDist 2 ρ (gaussianReal 0 1)).toReal ^ 2 =
      variance id ρ + 1 -
        2 * ∫ u in (0 : ℝ)..1, ρ.quantile u * (gaussianReal 0 1).quantile u ∧
    upperWassersteinDist 2 ρ (gaussianReal 0 1) ^ 2 =
      variance id ρ + 1 +
        2 * ∫ u in (0 : ℝ)..1, ρ.quantile u * (gaussianReal 0 1).quantile u := by
  let ν : Measure ℝ := gaussianReal 0 1
  have hν : MemLp id 2 ν := memLp_id_gaussianReal 2
  have hρ_r : MemLp id (ENNReal.ofReal 2) ρ := by simpa only [ENNReal.ofReal_ofNat] using hρ
  have hν_r : MemLp id (ENNReal.ofReal 2) ν := by simpa only [ENNReal.ofReal_ofNat] using hν
  have hqρ : MemLp ρ.quantile 2 unitUniformMeasure :=
    unitUniformMeasure_eq_Ioo ▸ hρ.comp_measurePreserving (Measure.measurePreserving_quantile ρ)
  have hqν : MemLp ν.quantile 2 unitUniformMeasure :=
    unitUniformMeasure_eq_Ioo ▸ hν.comp_measurePreserving (Measure.measurePreserving_quantile ν)
  have hint_prod : Integrable (fun u ↦ ρ.quantile u * ν.quantile u) unitUniformMeasure :=
    hqρ.integrable_mul hqν
  have hI_prod : IntervalIntegrable (fun u ↦ ρ.quantile u * ν.quantile u) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one, IntegrableOn,
      ← unitUniformMeasure_eq_Ioo]; exact hint_prod
  have hρ_sq : ∫ u in (0 : ℝ)..1, ρ.quantile u ^ 2 = variance id ρ := by
    rw [← integral_unitUniformMeasure, unitUniformMeasure_eq_Ioo,
      ← integral_map (Measure.measurable_quantile ρ).aemeasurable
        (continuous_pow 2).aestronglyMeasurable,
      Measure.map_quantile_volume_Ioo, variance_eq_sub hρ]
    simp only [Pi.pow_apply, id_eq, hmean]; norm_num
  have hν_sq : ∫ u in (0 : ℝ)..1, ν.quantile u ^ 2 = 1 := by
    rw [← integral_unitUniformMeasure, unitUniformMeasure_eq_Ioo,
      ← integral_map (Measure.measurable_quantile ν).aemeasurable
        (continuous_pow 2).aestronglyMeasurable, Measure.map_quantile_volume_Ioo]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hW_expand :
      (∫ u in (0 : ℝ)..1, |ρ.quantile u - ν.quantile u| ^ (2 : ℝ)) =
        variance id ρ + 1 - 2 * ∫ u in (0 : ℝ)..1, ρ.quantile u * ν.quantile u := by
    rw [← integral_unitUniformMeasure]
    have hsub : (fun u : ℝ ↦ |ρ.quantile u - ν.quantile u| ^ (2 : ℝ)) =
        fun u ↦ (ρ.quantile u ^ 2 + ν.quantile u ^ 2) - 2 * (ρ.quantile u * ν.quantile u) :=
      funext fun u ↦ by rw [Real.rpow_two, sq_abs]; ring
    rw [hsub, integral_sub (f := fun u ↦ ρ.quantile u ^ 2 + ν.quantile u ^ 2)
        (g := fun u ↦ 2 * (ρ.quantile u * ν.quantile u))
        (hqρ.integrable_sq.add hqν.integrable_sq) (hint_prod.const_mul 2),
      integral_add (f := fun u ↦ ρ.quantile u ^ 2) (g := fun u ↦ ν.quantile u ^ 2)
        hqρ.integrable_sq hqν.integrable_sq, integral_const_mul,
      integral_unitUniformMeasure, integral_unitUniformMeasure, integral_unitUniformMeasure,
      hρ_sq, hν_sq]
  have hU_expand :
      (∫ u in (0 : ℝ)..1, |ρ.quantile u - ν.quantile (1 - u)| ^ (2 : ℝ)) =
        variance id ρ + 1 + 2 * ∫ u in (0 : ℝ)..1, ρ.quantile u * ν.quantile u := by
    rw [← integral_unitUniformMeasure]
    have hae : (fun u : ℝ ↦ |ρ.quantile u - ν.quantile (1 - u)| ^ (2 : ℝ)) =ᵐ[unitUniformMeasure]
        fun u ↦ (ρ.quantile u ^ 2 + ν.quantile u ^ 2) + 2 * (ρ.quantile u * ν.quantile u) := by
      filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
      rw [quantile_gaussianReal_zero_one_one_sub hu, Real.rpow_two, sq_abs]; ring
    rw [integral_congr_ae hae, integral_add (f := fun u ↦ ρ.quantile u ^ 2 + ν.quantile u ^ 2)
        (g := fun u ↦ 2 * (ρ.quantile u * ν.quantile u))
        (hqρ.integrable_sq.add hqν.integrable_sq) (hint_prod.const_mul 2),
      integral_add (f := fun u ↦ ρ.quantile u ^ 2) (g := fun u ↦ ν.quantile u ^ 2)
        hqρ.integrable_sq hqν.integrable_sq, integral_const_mul,
      integral_unitUniformMeasure, integral_unitUniformMeasure, integral_unitUniformMeasure,
      hρ_sq, hν_sq]
  have hW_eq : (TauCeti.wassersteinEDist 2 ρ ν).toReal ^ 2 =
      variance id ρ + 1 - 2 * ∫ u in (0 : ℝ)..1, ρ.quantile u * ν.quantile u := by
    simpa only [ENNReal.ofReal_ofNat, Real.rpow_two] using
      (wassersteinDist_rpow_eq_intervalIntegral_quantile_sub one_le_two hρ_r hν_r).trans hW_expand
  have hU_eq : upperWassersteinDist 2 ρ ν ^ 2 =
      variance id ρ + 1 + 2 * ∫ u in (0 : ℝ)..1, ρ.quantile u * ν.quantile u := by
    simpa only [Real.rpow_two] using
      (upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub
        one_le_two hρ_r hν_r).trans hU_expand
  exact ⟨hI_prod, hW_eq, hU_eq⟩

/-- **Counterexample for Remark `\label{rem-pre}`**:
for `n = 2` and identically distributed nonnegative integer-valued variables
`X₁ = X₂ ~ Ber(1, 0, 1/2)` (`μ = 1/2`, `σ = 1/2 > 0`), the standardized sum
`Z₂ = (X₁ + X₂ - 2 μ) / (σ * √2)` has mean `0` and variance `2 ≠ 1`, so
`W₂²(P.map Z₂, N(0,1)) = 3 - 2 γ₂ ≠ 2 (1 - γ₂)` and
`W̄₂²(P.map Z₂, N(0,1)) = 3 + 2 γ₂ ≠ 2 (1 + γ₂)`. -/
theorem standardized_sum_bernoulli_dependent_counterexample :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    let P : Measure ℕ := Ber((1 : ℕ), 0, p)
    let X : Fin 2 → ℕ → ℝ := fun _ n ↦ (n : ℝ)
    let μ : ℝ := 1 / 2
    let σ : ℝ := 1 / 2
    let Z₂ : ℕ → ℝ := fun ω ↦ (X 0 ω + X 1 ω - 2 * μ) / (σ * √2)
    let γ₂ : ℝ := ∫ u in (0 : ℝ)..1, (P.map Z₂).quantile u * (gaussianReal 0 1).quantile u
    (∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P) ∧
    (∀ i, ∫ ω, X i ω ∂P = μ) ∧
    (∀ i, variance (X i) P = σ ^ 2) ∧
    0 < σ ∧
    ∫ ω, Z₂ ω ∂P = 0 ∧
    variance Z₂ P = 2 ∧
    variance Z₂ P ≠ 1 ∧
    IntervalIntegrable (fun u ↦ (P.map Z₂).quantile u * (gaussianReal 0 1).quantile u)
      volume 0 1 ∧
    (TauCeti.wassersteinEDist 2 (P.map Z₂) (gaussianReal 0 1)).toReal ^ 2 = 3 - 2 * γ₂ ∧
    (TauCeti.wassersteinEDist 2 (P.map Z₂) (gaussianReal 0 1)).toReal ^ 2 ≠ 2 * (1 - γ₂) ∧
    upperWassersteinDist 2 (P.map Z₂) (gaussianReal 0 1) ^ 2 = 3 + 2 * γ₂ ∧
    upperWassersteinDist 2 (P.map Z₂) (gaussianReal 0 1) ^ 2 ≠ 2 * (1 + γ₂) := by
  intro p P X μ σ Z₂ γ₂
  have hLawX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P :=
    fun _ ↦ TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p
  have hmeanX : ∀ i, ∫ ω, X i ω ∂P = μ := fun i ↦ by
    rw [TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLawX i)]
  have hvarX : ∀ i, variance (X i) P = σ ^ 2 := fun i ↦ by
    rw [TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hLawX i)]
    norm_num [p, σ]
  have hs2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hZ0 : Z₂ 0 = -√2 := by
    dsimp only [Z₂, X, μ, σ]; norm_num
    calc -1 / (1 / 2 * √2) = -((√2 * √2) / √2) := by
          rw [Real.mul_self_sqrt zero_le_two]; ring
      _ = -√2 := by rw [mul_div_cancel_right₀ _ hs2]
  have hZ1 : Z₂ 1 = √2 := by
    dsimp only [Z₂, X, μ, σ]; norm_num
    calc (√2)⁻¹ * 2 = (√2)⁻¹ * (√2 * √2) := by rw [Real.mul_self_sqrt zero_le_two]
      _ = √2 := by rw [← mul_assoc, inv_mul_cancel₀ hs2, one_mul]
  have hmeanZ : ∫ ω, Z₂ ω ∂P = 0 := by
    dsimp only [P]; rw [integral_bernoulliMeasure, hZ1, hZ0]; norm_num [p]
  have hvarZ : variance Z₂ P = 2 := by
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hmeanZ]
    dsimp only [P]; rw [integral_bernoulliMeasure, hZ1, hZ0]; norm_num [p]
  have hZ_mem : MemLp Z₂ 2 P :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
      (integrable_bernoulliMeasure (1 : ℕ) 0 p _)
  have hLawZ : HasLaw Z₂ (P.map Z₂) P := hasLaw_map Measurable.of_discrete.aemeasurable
  have hmap_prob : IsProbabilityMeasure (P.map Z₂) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hmap_mem : MemLp id 2 (P.map Z₂) :=
    (memLp_map_measure_iff aestronglyMeasurable_id Measurable.of_discrete.aemeasurable).mpr hZ_mem
  have hmap_mean : ∫ x, x ∂(P.map Z₂) = 0 := by rw [← hLawZ.integral_eq, hmeanZ]
  have hmap_var : variance id (P.map Z₂) = 2 := by rw [← hLawZ.variance_eq, hvarZ]
  obtain ⟨hI, hW, hU⟩ := wasserstein_two_sq_gaussianReal_of_centered (P.map Z₂) hmap_mem hmap_mean
  rw [hmap_var] at hW hU
  have hW' :
      (TauCeti.wassersteinEDist 2 (P.map Z₂) (gaussianReal 0 1)).toReal ^ 2 = 3 - 2 * γ₂ := by
    simpa only [γ₂] using hW.trans (by ring)
  have hU' : upperWassersteinDist 2 (P.map Z₂) (gaussianReal 0 1) ^ 2 = 3 + 2 * γ₂ := by
    simpa only [γ₂] using hU.trans (by ring)
  exact ⟨hLawX, hmeanX, hvarX, by norm_num [σ], hmeanZ, hvarZ, by rw [hvarZ]; norm_num,
    hI, hW', by rw [hW']; intro h; linarith, hU', by rw [hU']; intro h; linarith⟩

end Erratum3RemPre

/-! ### Erratum 4: Limit–Integral Interchange in `\label{pro-main}` and `\label{prop-2}` -/

section Erratum4LimitInterchange

private lemma heavisideDiffQuot_eventually_zero_of_ne (x₀ : ℝ) {x : ℝ} (hx : x ≠ x₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, heavisideDiffQuot x₀ ε x = 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hnot : x ∉ Set.Ico x₀ (x₀ + ε) := fun h ↦ hlt.not_ge h.1
    rw [heavisideDiffQuot_eq_indicator x₀ hε, Set.indicator_of_notMem hnot]
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hgt)] with ε hε
    have hnot : x ∉ Set.Ico x₀ (x₀ + ε) := fun h ↦ h.2.not_ge (by linarith [hε.2])
    rw [heavisideDiffQuot_eq_indicator x₀ hε.1, Set.indicator_of_notMem hnot]

/-- Away from `x₀`, the forward Heaviside difference quotient converges pointwise to `0` as
`ε → 0⁺`. -/
theorem tendsto_heavisideDiffQuot_of_ne (x₀ : ℝ) {x : ℝ} (hx : x ≠ x₀) :
    Tendsto (fun ε : ℝ ↦ heavisideDiffQuot x₀ ε x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_nhds.congr' ((heavisideDiffQuot_eventually_zero_of_ne x₀ hx).mono fun _ h ↦ h.symm)

/-- At `x₀`, the forward Heaviside difference quotient equals `ε⁻¹` for `ε > 0` and diverges to
`+∞` as `ε → 0⁺` (preventing domination by an integrable function). -/
theorem tendsto_heavisideDiffQuot_self (x₀ : ℝ) :
    Tendsto (fun ε : ℝ ↦ heavisideDiffQuot x₀ ε x₀) (𝓝[>] 0) atTop := by
  refine tendsto_inv_nhdsGT_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hmem : x₀ ∈ Set.Ico x₀ (x₀ + ε) := ⟨le_rfl, lt_add_of_pos_right _ (mem_Ioi.mp hε)⟩
  rw [heavisideDiffQuot_eq_indicator x₀ hε, Set.indicator_of_mem hmem]

/-- Against any atomless measure `μ` on `ℝ` (including Lebesgue `volume` and `gaussianReal 0 1`),
`heavisideDiffQuot x₀ ε x → 0` as `ε → 0⁺` for `μ`-almost every `x`, so `limUnder` vanishes
`μ`-almost everywhere. -/
theorem ae_tendsto_heavisideDiffQuot_of_nullSingleton (x₀ : ℝ) (μ : Measure ℝ)
    [NullSingletonClass μ] :
    (∀ᵐ x ∂μ, Tendsto (fun ε : ℝ ↦ heavisideDiffQuot x₀ ε x) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ᵐ x ∂μ, Filter.limUnder (𝓝[>] (0 : ℝ)) (fun ε : ℝ ↦ heavisideDiffQuot x₀ ε x) = 0) := by
  have hne : ∀ᵐ x ∂μ, x ≠ x₀ := by rw [ae_iff]; simp [measure_singleton x₀]
  exact ⟨hne.mono fun _ hx ↦ tendsto_heavisideDiffQuot_of_ne x₀ hx,
    hne.mono fun _ hx ↦ (tendsto_heavisideDiffQuot_of_ne x₀ hx).limUnder_eq⟩

/-- For any atomless measure `μ` on `ℝ` and any function `f : ℝ → ℝ`, taking `ε → 0⁺` inside the
integral yields `0`. -/
theorem integral_limUnder_heavisideDiffQuot_mul_eq_zero (x₀ : ℝ) (μ : Measure ℝ)
    [NullSingletonClass μ] (f : ℝ → ℝ) :
    ∫ x : ℝ,
      Filter.limUnder (𝓝[>] (0 : ℝ)) (fun ε : ℝ ↦ heavisideDiffQuot x₀ ε x) * f x ∂μ = 0 :=
  integral_eq_zero_of_ae
    ((ae_tendsto_heavisideDiffQuot_of_nullSingleton x₀ μ).2.mono fun _ hx ↦ by simp [hx])

private def unitBumpTestFunction (x₀ : ℝ) : 𝓓((⊤ : Opens ℝ), ℝ) :=
  let b : ContDiffBump x₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  ⟨b, b.contDiff, b.hasCompactSupport, fun _ _ ↦ trivial⟩

private lemma unitBumpTestFunction_apply (x₀ x : ℝ) :
    unitBumpTestFunction x₀ x =
      (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump x₀) x := rfl

/-- **Counterexample for the limit–integral interchange in `\label{pro-main}` (L260–300)**:
for every `x₀ : ℝ`, on a smooth bump `φ ∈ 𝓓(ℝ, ℝ)` with `φ x₀ = 1`, `heavisideDiffQuot x₀ ε → 0`
`volume`-a.e., so the inside-limit integral evaluates to `0 ≠ 1 = φ x₀`, whereas the valid
outside-limit distributional integral converges to `φ x₀ = delta x₀ φ`. -/
theorem heavisideDiffQuot_interchange_counterexample (x₀ : ℝ) :
    ∃ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      φ x₀ = 1 ∧
      (∀ᵐ x ∂volume, Tendsto (fun ε : ℝ ↦ heavisideDiffQuot x₀ ε x) (𝓝[>] 0) (𝓝 0)) ∧
      ∫ x : ℝ, Filter.limUnder (𝓝[>] (0 : ℝ)) (fun ε : ℝ ↦ heavisideDiffQuot x₀ ε x) * φ x = 0 ∧
      (∫ x : ℝ, Filter.limUnder (𝓝[>] (0 : ℝ)) (fun ε : ℝ ↦ heavisideDiffQuot x₀ ε x) * φ x) ≠
        φ x₀ ∧
      Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, heavisideDiffQuot x₀ ε x * φ x) (𝓝[>] 0) (𝓝 (φ x₀)) ∧
      Tendsto (fun ε : ℝ ↦ ofFun (⊤ : Opens ℝ) (heavisideDiffQuot x₀ ε) volume ⊤ φ)
        (𝓝[>] 0) (𝓝 (delta x₀ φ)) := by
  let φ := unitBumpTestFunction x₀
  let b : ContDiffBump x₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hφ_center : φ x₀ = 1 :=
    (unitBumpTestFunction_apply x₀ x₀).symm ▸
      b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hzero := integral_limUnder_heavisideDiffQuot_mul_eq_zero x₀ volume φ
  refine ⟨φ, hφ_center, (ae_tendsto_heavisideDiffQuot_of_nullSingleton x₀ volume).1, hzero,
    by rw [hzero, hφ_center]; norm_num,
    tendsto_integral_heavisideDiffQuot_mul x₀ φ,
    tendsto_ofFun_heavisideDiffQuot_delta_apply x₀ φ⟩

/-- **Counterexample for the limit–integral interchange in `\label{prop-2}` (L485–499)**:
for `Y ~ gaussianReal 0 1` (an atomless law) and every `x₀ : ℝ`, `heavisideDiffQuot x₀ Δt ω → 0`
almost surely, so the inside-limit integral against any test function `φ` vanishes. Taking a smooth
bump `φ` strictly positive on `Metric.ball x₀ 1` with `φ x₀ = 1`, we have `0 < ∫ ω, 1 * φ ω ∂N(0,1)`
and `0 < gaussianPDFReal 0 1 x₀`, separating the inside-limit value `0` from both the valid
outside-limit distributional formula (`ConditionalQuantities.tendsto_integral_div_mul_testFunction`)
and the valid outside-limit pointwise density formula
(`ConditionalQuantities.tendsto_measureReal_Ico_div_of_continuousAt_withDensity`). -/
theorem gaussianReal_heavisideDiffQuot_interchange_counterexample (x₀ : ℝ) :
    ∃ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      φ x₀ = 1 ∧
      (∀ x ∈ Metric.ball x₀ 1, 0 < φ x) ∧
      (∀ᵐ ω ∂gaussianReal 0 1,
        Tendsto (fun Δt : ℝ ↦ heavisideDiffQuot x₀ Δt ω) (𝓝[>] 0) (𝓝 0)) ∧
      (∫ ω : ℝ, Filter.limUnder (𝓝[>] (0 : ℝ)) (fun Δt : ℝ ↦ heavisideDiffQuot x₀ Δt ω) * φ ω
        ∂gaussianReal 0 1) = 0 ∧
      0 < (∫ ω : ℝ, (1 : ℝ) * φ ω ∂gaussianReal 0 1) ∧
      (∫ ω : ℝ, Filter.limUnder (𝓝[>] (0 : ℝ)) (fun Δt : ℝ ↦ heavisideDiffQuot x₀ Δt ω) * φ ω
        ∂gaussianReal 0 1) ≠ (∫ ω : ℝ, (1 : ℝ) * φ ω ∂gaussianReal 0 1) ∧
      Tendsto (fun Δt : ℝ ↦
        ∫ t : ℝ, (∫ ω : ℝ, (if t ≤ ω ∧ ω < t + Δt then (1 : ℝ) else 0) ∂gaussianReal 0 1) /
          Δt * φ t)
        (𝓝[>] 0) (𝓝 (∫ ω : ℝ, (1 : ℝ) * φ ω ∂gaussianReal 0 1)) ∧
      (∫ ω : ℝ, Filter.limUnder (𝓝[>] (0 : ℝ)) (fun Δt : ℝ ↦ heavisideDiffQuot x₀ Δt ω) *
        (1 : ℝ) ∂gaussianReal 0 1) ≠ ProbabilityTheory.gaussianPDFReal 0 1 x₀ ∧
      Tendsto (fun Δt : ℝ ↦ (gaussianReal 0 1).real {ω : ℝ | x₀ ≤ ω ∧ ω < x₀ + Δt} / Δt)
        (𝓝[>] 0) (𝓝 (ProbabilityTheory.gaussianPDFReal 0 1 x₀)) := by
  have instNull : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  let φ := unitBumpTestFunction x₀
  let b : ContDiffBump x₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hφ_center : φ x₀ = 1 :=
    (unitBumpTestFunction_apply x₀ x₀).symm ▸
      b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  have hφ_ball : ∀ x ∈ Metric.ball x₀ 1, 0 < φ x := fun x hx ↦
    (unitBumpTestFunction_apply x₀ x).symm ▸ b.pos_of_mem_ball hx
  have hφ_nonneg : ∀ x : ℝ, 0 ≤ φ x := fun x ↦
    (unitBumpTestFunction_apply x₀ x).symm ▸ b.nonneg
  have hφ_int : Integrable (fun ω : ℝ ↦ (1 : ℝ) * φ ω) (gaussianReal 0 1) := by
    obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    refine Integrable.of_bound (continuous_const.mul φ.continuous).aestronglyMeasurable
      (max C 0) (ae_of_all _ fun x ↦ ?_)
    rw [one_mul, Real.norm_eq_abs]; exact (hC x).trans (le_max_left C 0)
  have hpos_int : 0 < ∫ ω : ℝ, (1 : ℝ) * φ ω ∂gaussianReal 0 1 := by
    have hball_pos : 0 < (gaussianReal 0 1).real (Metric.closedBall x₀ (1 / 2)) := by
      refine TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
        (l := ((x₀ - 1 / 2 : ℝ) : EReal)) (r := ((x₀ + 1 / 2 : ℝ) : EReal))
        (EReal.coe_lt_coe_iff.mpr (by linarith)) fun x hx ↦ ?_
      rw [EReal.preimage_coe_Ioo] at hx; rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsub : (∫ ω in Metric.closedBall x₀ (1 / 2), (1 : ℝ) * φ ω ∂gaussianReal 0 1) =
        (gaussianReal 0 1).real (Metric.closedBall x₀ (1 / 2)) := by
      have hcongr : Set.EqOn (fun ω : ℝ ↦ (1 : ℝ) * φ ω) (fun _ ↦ (1 : ℝ))
          (Metric.closedBall x₀ (1 / 2)) := fun x hx ↦ by
        dsimp only; rw [one_mul, unitBumpTestFunction_apply]; exact b.one_of_mem_closedBall hx
      rw [setIntegral_congr_fun measurableSet_closedBall hcongr, setIntegral_const, smul_eq_mul,
        mul_one]
    calc 0 < (gaussianReal 0 1).real (Metric.closedBall x₀ (1 / 2)) := hball_pos
      _ = ∫ ω in Metric.closedBall x₀ (1 / 2), (1 : ℝ) * φ ω ∂gaussianReal 0 1 := hsub.symm
      _ ≤ ∫ ω : ℝ, (1 : ℝ) * φ ω ∂gaussianReal 0 1 :=
        setIntegral_le_integral hφ_int
          (ae_of_all _ fun x ↦ by dsimp only; rw [one_mul]; exact hφ_nonneg x)
  have hzero_phi := integral_limUnder_heavisideDiffQuot_mul_eq_zero x₀ (gaussianReal 0 1) φ
  have hzero_one :=
    integral_limUnder_heavisideDiffQuot_mul_eq_zero x₀ (gaussianReal 0 1) (fun _ ↦ 1)
  have hYmap : (gaussianReal (0 : ℝ) 1).map id =
      volume.withDensity (fun t ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 t)) := by
    rw [Measure.map_id, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  have hpdf_cont : ContinuousAt (ProbabilityTheory.gaussianPDFReal 0 1) x₀ :=
    (ProbabilityTheory.gaussianPDFReal_def (μ := 0) (v := 1) ▸
      show Continuous fun x : ℝ ↦
        (√(2 * Real.pi * (1 : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ))) by fun_prop)
      |>.continuousAt
  have hpdf_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 x₀ :=
    ProbabilityTheory.gaussianPDFReal_pos 0 1 x₀ one_ne_zero
  refine ⟨φ, hφ_center, hφ_ball,
    (ae_tendsto_heavisideDiffQuot_of_nullSingleton x₀ (gaussianReal 0 1)).1,
    hzero_phi, hpos_int, by rw [hzero_phi]; exact hpos_int.ne,
    tendsto_integral_div_mul_testFunction measurable_id measurable_id
      (g := fun _ ↦ (1 : ℝ)) measurable_const (integrable_const (1 : ℝ)) φ,
    by rw [hzero_one]; exact hpdf_pos.ne,
    tendsto_measureReal_Ico_div_of_continuousAt_withDensity measurable_id
      (ProbabilityTheory.measurable_gaussianPDFReal 0 1)
      (ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 1)) hYmap hpdf_cont⟩

end Erratum4LimitInterchange

end Papers.arxiv_2606_06346
