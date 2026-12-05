module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roberto Vila and Frederico Almeida,
"Characterizations of independence between order statistics and rank indicators",
arXiv:2608.05428 (v1), https://arxiv.org/abs/2608.05428. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Survival.CoxPartialLikelihood
public import Papers.arxiv_2608_05428.OrderRank
public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Probability.Distributions.Geometric.Cdf
import TauCeti.Probability.Hazard

/-!
# Multiple Right-Censoring, Geometric Censoring, and Proportional Hazards Characterizations

Specialization of the order-statistic and rank-indicator framework to multiple right-censoring
$Z = \min\{Y, C_1, \ldots, C_n\}$ and $\delta = \mathbf{1}_{\{Y \le C_j \;\forall j\}}$. Under
mutual independence and a.e. nonnegativity, $Z$ and $\delta$ are independent iff the reweighted law
$\mathbb{P}^*$ tilted by $W(y) = \prod_{j=1}^n S_{C_j}(y^-)$ satisfies
$S^*(z) = S_Y(z) \prod_{j=1}^n S_{C_j}(z)$ for all $z \ge 0$. Geometric lifetimes on $\mathbb{N}$
remain geometric under $\mathbb{P}^*$, whereas for absolutely continuous nonnegative lifetimes,
proportional hazards $h_{C_j} = \alpha_j h_Y$ ($\alpha_j > 0$) suffices for all $n$ and
characterizes independence for $n = 1$ whenever $0 < \mathbb{P}(Y \le C) < 1$.

## Main declarations

- `Papers.arxiv_2608_05428.rightCensoredTime`, `Papers.arxiv_2608_05428.rightCensoredIndicator`,
  `Papers.arxiv_2608_05428.rightCensoredWeight`,
  `Papers.arxiv_2608_05428.rightReweightedMeasure`,
  `Papers.arxiv_2608_05428.survivalFun_rightReweightedMeasure_eq_iff_indepFun`.
- `Papers.arxiv_2608_05428.geometricCensoredParam`,
  `Papers.arxiv_2608_05428.rightReweightedMeasure_geometricMeasure`,
  `Papers.arxiv_2608_05428.survivalFun_rightReweightedMeasure_geometricMeasure`,
  `Papers.arxiv_2608_05428.indepFun_rightCensored_geometricMeasure`,
  `Papers.arxiv_2608_05428.cond_rightCensoredIndicator_eq_one_geometricMeasure`.
- `Papers.arxiv_2608_05428.hazardRate`,
  `Papers.arxiv_2608_05428.ae_hazardRate_eq_mul_iff_hasProportionalHazards`,
  `Papers.arxiv_2608_05428.setIntegral_survivalFun_rpow_Ioi`,
  `Papers.arxiv_2608_05428.integral_survivalFun_rpow`.
- `Papers.arxiv_2608_05428.indepFun_rightCensored_of_proportional_hazardRate`,
  `Papers.arxiv_2608_05428.indepFun_rightCensored_of_forall_hazardRate_eq`,
  `Papers.arxiv_2608_05428.indepFun_rightCensored_of_hasProportionalHazards`,
  `Papers.arxiv_2608_05428.measureReal_rightCensoredIndicator_of_hasProportionalHazards`.
- `Papers.arxiv_2608_05428.indepFun_min_indicator_iff_exists_proportional_hazardRate`,
  `Papers.arxiv_2608_05428.indepFun_min_indicator_iff_exists_hasProportionalHazards`,
  `Papers.arxiv_2608_05428.indepFun_min_indicator_iff_degenerate_or_proportional_hazardRate`,
  `Papers.arxiv_2608_05428.erratum_prop31_indepFun_without_proportional_hazardRate_one`,
  `Papers.arxiv_2608_05428.erratum_prop31_indepFun_without_proportional_hazardRate_zero`.

## Source correspondence

Formalizes Section 3.1 and Section 3.2 (core proportional-hazards theorems) of
`main.tex` (`arXiv:2608.05428`):
- `\label{cor:multiple-censoring}`: `rightCensoredTime`, `rightCensoredIndicator`,
  `rightCensoredWeight`, `rightReweightedMeasure`,
  `survivalFun_rightReweightedMeasure_eq_iff_indepFun`.
- Multiple geometric censoring (`main.tex`, lines 734–785): `geometricCensoredParam`,
  `rightReweightedMeasure_geometricMeasure`, `survivalFun_rightReweightedMeasure_geometricMeasure`,
  `indepFun_rightCensored_geometricMeasure`, `cond_rightCensoredIndicator_eq_one_geometricMeasure`.
- `\label{thm:multiple-PH}`: `hazardRate`, `ae_hazardRate_eq_mul_iff_hasProportionalHazards`,
  `setIntegral_survivalFun_rpow_Ioi`, `integral_survivalFun_rpow`,
  `indepFun_rightCensored_of_proportional_hazardRate`,
  `indepFun_rightCensored_of_forall_hazardRate_eq`,
  `indepFun_rightCensored_of_hasProportionalHazards`,
  `measureReal_rightCensoredIndicator_of_hasProportionalHazards`.
- `\label{thm:PH-characterization}`: `indepFun_min_indicator_iff_exists_proportional_hazardRate`,
  `indepFun_min_indicator_iff_exists_hasProportionalHazards`,
  `indepFun_min_indicator_iff_degenerate_or_proportional_hazardRate`.

## Formalization Notes

- In `\label{thm:PH-characterization}` (`main.tex`, lines 1011–1065), setting
  $\alpha = (1 / \mathbb{E}[S_C(Y)]) - 1 > 0$ implicitly assumes $0 < \mathbb{P}(Y \le C) < 1$. At
  $\mathbb{P}(Y \le C) \in \{0, 1\}$ (e.g. disjoint uniform laws on $(0, 1)$ and $(2, 3)$),
  $\delta = \mathbf{1}_{\{Y \le C\}}$ is a.s. constant and independent of $Z = \min\{Y, C\}$,
  while no $\alpha > 0$ satisfies $h_C = \alpha h_Y$ a.e. on $[0, \infty)$. The non-degenerate
  equivalence, unconditional trichotomy, and both boundary witnesses are formalized below.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_05428

/-! ### Multiple right-censoring model and reweighted-survival characterization -/

section MultipleRightCensoringDefs
variable {n : ℕ} {Ω : Type*}
/-- Observed minimum lifetime $Z(\omega) = \min\{Y(\omega), C_1(\omega), \ldots, C_n(\omega)\}$. -/
noncomputable def rightCensoredTime (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  kthOrderStat (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 ω
theorem rightCensoredTime_def (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (ω : Ω) :
    rightCensoredTime Y C ω = kthOrderStat (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 ω := by rfl
/-- Sample-minimum representation of `rightCensoredTime Y C ω` over `Fin (n + 1)`. -/
theorem rightCensoredTime_eq_inf' (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (ω : Ω) :
    rightCensoredTime Y C ω = Finset.univ.inf' Finset.univ_nonempty
      (fun j : Fin (n + 1) ↦ Fin.cons (α := fun _ ↦ Ω → ℝ) Y C j ω) :=
  kthOrderStat_one_eq_inf' (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) ω
@[simp, grind =] theorem rightCensoredTime_zero (Y : Ω → ℝ) (C : Fin 0 → Ω → ℝ) (ω : Ω) :
    rightCensoredTime Y C ω = Y ω := by rw [rightCensoredTime_eq_inf']; simp
@[simp, grind =] theorem rightCensoredTime_one (Y : Ω → ℝ) (C : Fin 1 → Ω → ℝ) (ω : Ω) :
    rightCensoredTime Y C ω = min (Y ω) (C 0 ω) := by
  rw [rightCensoredTime_eq_inf']
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [huniv]
theorem le_rightCensoredTime_iff {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} {ω : Ω} {z : ℝ} :
    z ≤ rightCensoredTime Y C ω ↔ z ≤ Y ω ∧ ∀ j, z ≤ C j ω := by
  rw [rightCensoredTime_eq_inf', Finset.le_inf'_iff]
  simpa using Fin.forall_fin_succ (P := fun j ↦ z ≤ Fin.cons (α := fun _ ↦ Ω → ℝ) Y C j ω)
theorem lt_rightCensoredTime_iff {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} {ω : Ω} {z : ℝ} :
    z < rightCensoredTime Y C ω ↔ z < Y ω ∧ ∀ j, z < C j ω := by
  rw [rightCensoredTime_eq_inf', Finset.lt_inf'_iff]
  simpa using Fin.forall_fin_succ (P := fun j ↦ z < Fin.cons (α := fun _ ↦ Ω → ℝ) Y C j ω)
/-- `rightCensoredTime Y C ω` is bounded above by `Y ω`. -/
theorem rightCensoredTime_le_left (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (ω : Ω) :
    rightCensoredTime Y C ω ≤ Y ω := (le_rightCensoredTime_iff.mp le_rfl).1
/-- `rightCensoredTime Y C ω` is bounded above by `C j ω`. -/
theorem rightCensoredTime_le_right (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (j : Fin n) (ω : Ω) :
    rightCensoredTime Y C ω ≤ C j ω := (le_rightCensoredTime_iff.mp le_rfl).2 j
/-- Uncensored event indicator $\delta(\omega) = \mathbf{1}_{\{Y(\omega) \le C_j(\omega)\}}$. -/
noncomputable def rightCensoredIndicator (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  Set.indicator {ω' | ∀ j : Fin n, Y ω' ≤ C j ω'} 1 ω
theorem rightCensoredIndicator_def (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (ω : Ω) :
    rightCensoredIndicator Y C ω = Set.indicator {ω' | ∀ j : Fin n, Y ω' ≤ C j ω'} 1 ω := by rfl
theorem rightCensoredIndicator_apply (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (ω : Ω) :
    rightCensoredIndicator Y C ω = if ∀ j : Fin n, Y ω ≤ C j ω then 1 else 0 := by
  classical simp [rightCensoredIndicator_def, Set.indicator_apply]
@[simp, grind =] theorem rightCensoredIndicator_zero (Y : Ω → ℝ) (C : Fin 0 → Ω → ℝ) (ω : Ω) :
    rightCensoredIndicator Y C ω = 1 := by simp [rightCensoredIndicator_apply]
@[simp, grind =] theorem rightCensoredIndicator_one (Y : Ω → ℝ) (C : Fin 1 → Ω → ℝ) (ω : Ω) :
    rightCensoredIndicator Y C ω = Set.indicator {ω' | Y ω' ≤ C 0 ω'} 1 ω := by
  classical simp [rightCensoredIndicator_def, Set.indicator_apply]
@[simp, grind =] theorem rightCensoredIndicator_eq_one_iff {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} {ω : Ω} :
    rightCensoredIndicator Y C ω = 1 ↔ ∀ j : Fin n, Y ω ≤ C j ω := by
  classical simp [rightCensoredIndicator_apply]
@[simp, grind =]
theorem rightCensoredIndicator_eq_zero_iff {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} {ω : Ω} :
    rightCensoredIndicator Y C ω = 0 ↔ ∃ j : Fin n, C j ω < Y ω := by
  classical rw [rightCensoredIndicator_apply, ite_eq_right_iff]
  simp only [one_ne_zero, imp_false]; push Not; rfl
/-- Identification of `rightCensoredIndicator Y C ω` with `rankIndicator (Fin.cons Y C) 1 0 ω`. -/
theorem rightCensoredIndicator_eq_rankIndicator (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (ω : Ω) :
    rightCensoredIndicator Y C ω = rankIndicator (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 0 ω := by
  have hiff : (∀ j : Fin n, Y ω ≤ C j ω) ↔
      rankIndicator (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 0 ω = 1 := by
    rw [rankIndicator_one_eq_one_iff_forall, Fin.forall_fin_succ]; simp
  by_cases h : ∀ j : Fin n, Y ω ≤ C j ω
  · rw [rightCensoredIndicator_eq_one_iff.mpr h, hiff.mp h]
  · have h0 : rightCensoredIndicator Y C ω = 0 := by
      classical rw [rightCensoredIndicator_apply, ite_eq_right h]
    rcases rankIndicator_eq_one_or_zero (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 0 ω with hr1 | hr0
    · exact absurd (hiff.mpr hr1) h
    · rw [h0, hr0]
/-- `rightCensoredIndicator` is everywhere nonnegative. -/
theorem rightCensoredIndicator_nonneg (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (ω : Ω) :
    0 ≤ rightCensoredIndicator Y C ω := by
  rw [rightCensoredIndicator_eq_rankIndicator]; exact rankIndicator_nonneg _ 1 0 ω
/-- `rightCensoredIndicator` is everywhere bounded above by `1`. -/
theorem rightCensoredIndicator_le_one (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) (ω : Ω) :
    rightCensoredIndicator Y C ω ≤ 1 := by
  rw [rightCensoredIndicator_eq_rankIndicator]; exact rankIndicator_le_one _ 1 0 ω
end MultipleRightCensoringDefs

section MultipleRightCensoringMeasure
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
/-- Borel measurability of `rightCensoredTime Y C`. -/
@[fun_prop] theorem measurable_rightCensoredTime (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j)) : Measurable (rightCensoredTime Y C) :=
  measurable_kthOrderStat (Fin.forall_fin_succ.mpr ⟨hmeasY, hmeasC⟩) 1
/-- Almost-sure nonnegativity of `rightCensoredTime Y C`. -/
theorem ae_nonneg_rightCensoredTime (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω) : ∀ᵐ ω ∂P, 0 ≤ rightCensoredTime Y C ω :=
  ae_nonneg_kthOrderStat (Fin.forall_fin_succ.mpr ⟨hnnY, hnnC⟩) 1
/-- Borel measurability of `rightCensoredIndicator Y C`. -/
@[fun_prop] theorem measurable_rightCensoredIndicator (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j)) : Measurable (rightCensoredIndicator Y C) := by
  rw [show rightCensoredIndicator Y C = rankIndicator (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 0 from
    funext (rightCensoredIndicator_eq_rankIndicator Y C)]
  exact measurable_rankIndicator (Fin.forall_fin_succ.mpr ⟨hmeasY, hmeasC⟩) 1 0
/-- Product left-limit censoring survival weight $W(y) = \prod_{j=1}^n S_{C_j}(y^-)$. -/
noncomputable def rightCensoredWeight (P : Measure Ω) (C : Fin n → Ω → ℝ) (y : ℝ) : ℝ :=
  ∏ j : Fin n, leftLim (survivalFun (P.map (C j))) y
theorem rightCensoredWeight_def (P : Measure Ω) (C : Fin n → Ω → ℝ) (y : ℝ) :
    rightCensoredWeight P C y = ∏ j : Fin n, leftLim (survivalFun (P.map (C j))) y := by rfl
@[simp, grind =] theorem rightCensoredWeight_zero (P : Measure Ω) (C : Fin 0 → Ω → ℝ) (y : ℝ) :
    rightCensoredWeight P C y = 1 := by simp [rightCensoredWeight_def]
@[simp, grind =] theorem rightCensoredWeight_one (P : Measure Ω) (C : Fin 1 → Ω → ℝ) (y : ℝ) :
    rightCensoredWeight P C y = leftLim (survivalFun (P.map (C 0))) y := by
  simp [rightCensoredWeight_def]
private lemma leftLim_survivalFun_eq_one_sub_leftLim_cdf (μ : Measure ℝ) (y : ℝ) :
    leftLim (survivalFun μ) y = 1 - leftLim (cdf μ) y := by
  rw [show survivalFun μ = fun x ↦ 1 - cdf μ x from funext (survivalFun_def μ)]
  exact leftLim_eq_of_tendsto (tendsto_const_nhds.sub ((cdf μ).mono.tendsto_leftLim y))
private lemma leftLim_survivalFun_nonneg (μ : Measure ℝ) (y : ℝ) :
    0 ≤ leftLim (survivalFun μ) y := by
  rw [leftLim_survivalFun_eq_one_sub_leftLim_cdf, sub_nonneg]
  exact le_of_tendsto ((cdf μ).mono.tendsto_leftLim y) (Eventually.of_forall (cdf_le_one μ))
private lemma leftLim_survivalFun_le_one (μ : Measure ℝ) (y : ℝ) :
    leftLim (survivalFun μ) y ≤ 1 := by
  rw [leftLim_survivalFun_eq_one_sub_leftLim_cdf, sub_le_self_iff]
  exact ge_of_tendsto ((cdf μ).mono.tendsto_leftLim y) (Eventually.of_forall (cdf_nonneg μ))
/-- `rightCensoredWeight` is everywhere nonnegative. -/
theorem rightCensoredWeight_nonneg (P : Measure Ω) (C : Fin n → Ω → ℝ) (y : ℝ) :
    0 ≤ rightCensoredWeight P C y :=
  Finset.prod_nonneg fun j _ ↦ leftLim_survivalFun_nonneg (P.map (C j)) y
/-- `rightCensoredWeight` is everywhere bounded above by `1`. -/
theorem rightCensoredWeight_le_one (P : Measure Ω) (C : Fin n → Ω → ℝ) (y : ℝ) :
    rightCensoredWeight P C y ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ ↦ leftLim_survivalFun_nonneg (P.map (C j)) y)
    fun j _ ↦ leftLim_survivalFun_le_one (P.map (C j)) y
/-- `rightCensoredWeight P C` is antitone on `ℝ`. -/
theorem antitone_rightCensoredWeight (P : Measure Ω) (C : Fin n → Ω → ℝ) :
    Antitone (rightCensoredWeight P C) := fun _ y hxy ↦
  Finset.prod_le_prod₀ (fun j _ ↦ leftLim_survivalFun_nonneg (P.map (C j)) y) fun j _ ↦ by
    rw [leftLim_survivalFun_eq_one_sub_leftLim_cdf, leftLim_survivalFun_eq_one_sub_leftLim_cdf]
    exact sub_le_sub_left ((cdf (P.map (C j))).mono.leftLim hxy) 1
/-- `rightCensoredWeight P C` is Borel measurable. -/
@[fun_prop] theorem measurable_rightCensoredWeight (P : Measure Ω) (C : Fin n → Ω → ℝ) :
    Measurable (rightCensoredWeight P C) := (antitone_rightCensoredWeight P C).measurable
/-- Reweighted Borel measure $\mathbb{P}^*(A) = \mathbb{E}[W(Y)\mathbf{1}_A(Y)] / \mathbb{E}[W(Y)]$.
-/
noncomputable def rightReweightedMeasure (P : Measure Ω) (Y : Ω → ℝ)
    (C : Fin n → Ω → ℝ) : Measure ℝ :=
  (ENNReal.ofReal (∫ ω, rightCensoredWeight P C (Y ω) ∂P))⁻¹ •
    (P.withDensity fun ω ↦ ENNReal.ofReal (rightCensoredWeight P C (Y ω))).map Y
theorem rightReweightedMeasure_def (P : Measure Ω) (Y : Ω → ℝ) (C : Fin n → Ω → ℝ) :
    rightReweightedMeasure P Y C = (ENNReal.ofReal (∫ ω, rightCensoredWeight P C (Y ω) ∂P))⁻¹ •
      (P.withDensity fun ω ↦ ENNReal.ofReal (rightCensoredWeight P C (Y ω))).map Y := by rfl
/-- `rightReweightedMeasure P Y C` is a probability measure whenever its normalizing integral is
positive. -/
theorem isProbabilityMeasure_rightReweightedMeasure (hmeasY : Measurable Y)
    (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) :
    IsProbabilityMeasure (rightReweightedMeasure P Y C) := by
  have hint : Integrable (fun ω ↦ rightCensoredWeight P C (Y ω)) P := by
    contrapose! hpos; rw [integral_undef hpos]
  refine ⟨?_⟩
  rw [rightReweightedMeasure_def, smul_apply, Measure.map_apply hmeasY MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω ↦ rightCensoredWeight_nonneg P C (Y ω)),
    smul_eq_mul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
/-- Expectation of a measurable function `g : ℝ → ℝ` under `rightReweightedMeasure P Y C`. -/
theorem integral_rightReweightedMeasure (hmeasY : Measurable Y)
    (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ y, g y ∂(rightReweightedMeasure P Y C) =
      (∫ ω, rightCensoredWeight P C (Y ω) * g (Y ω) ∂P) /
        (∫ ω, rightCensoredWeight P C (Y ω) ∂P) := by
  have hw_meas : Measurable fun ω ↦ ENNReal.ofReal (rightCensoredWeight P C (Y ω)) :=
    ((measurable_rightCensoredWeight P C).comp hmeasY).ennreal_ofReal
  rw [rightReweightedMeasure_def, integral_smul_measure,
    integral_map hmeasY.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, smul_eq_mul, div_eq_inv_mul]
  congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (rightCensoredWeight_nonneg P C (Y ω))]
/-- Real evaluation formula for `rightReweightedMeasure` on any Borel set `A`. -/
theorem rightReweightedMeasure_real_apply (hmeasY : Measurable Y)
    (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) {A : Set ℝ} (hA : MeasurableSet A) :
    (rightReweightedMeasure P Y C).real A =
      (∫ ω, rightCensoredWeight P C (Y ω) * A.indicator 1 (Y ω) ∂P) /
        (∫ ω, rightCensoredWeight P C (Y ω) ∂P) := by
  have _ : IsProbabilityMeasure (rightReweightedMeasure P Y C) :=
    isProbabilityMeasure_rightReweightedMeasure hmeasY hpos
  rw [← integral_indicator_one hA]
  exact integral_rightReweightedMeasure hmeasY hpos (measurable_const.indicator hA)
/-- When `Y` is measurable and `P`-a.e. nonnegative, `rightReweightedMeasure` vanishes on `(-∞, 0)`.
-/
theorem rightReweightedMeasure_Iio_zero (hmeasY : Measurable Y) (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) :
    rightReweightedMeasure P Y C (Set.Iio 0) = 0 := by
  rw [rightReweightedMeasure_def, smul_apply, Measure.map_apply hmeasY measurableSet_Iio,
    withDensity_absolutelyContinuous P _
      (measure_eq_zero_iff_ae_notMem.mpr (hnnY.mono fun _ hω hlt ↦ not_lt_of_ge hω hlt)), smul_zero]
/-- Ratio-of-expectations representation of `survivalFun (rightReweightedMeasure P Y C) z`. -/
theorem survivalFun_rightReweightedMeasure_eq_div (hmeasY : Measurable Y)
    (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) (z : ℝ) :
    survivalFun (rightReweightedMeasure P Y C) z =
      (∫ ω in {ω | z < Y ω}, rightCensoredWeight P C (Y ω) ∂P) /
        (∫ ω, rightCensoredWeight P C (Y ω) ∂P) := by
  have _ : IsProbabilityMeasure (rightReweightedMeasure P Y C) :=
    isProbabilityMeasure_rightReweightedMeasure hmeasY hpos
  rw [survivalFun_eq_measureReal_Ioi,
    rightReweightedMeasure_real_apply hmeasY hpos measurableSet_Ioi]
  congr 1; change _ = ∫ ω in Y ⁻¹' Set.Ioi z, rightCensoredWeight P C (Y ω) ∂P
  rw [← integral_indicator (hmeasY measurableSet_Ioi)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  by_cases hz : z < Y ω <;> simp [Set.mem_Ioi, hz]
/-- Pushforward tail-integral formula for `survivalFun (rightReweightedMeasure P Y C) z`. -/
theorem survivalFun_rightReweightedMeasure_eq_setIntegral_map_div (hmeasY : Measurable Y)
    (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) (z : ℝ) :
    survivalFun (rightReweightedMeasure P Y C) z =
      (∫ y in Set.Ioi z, rightCensoredWeight P C y ∂(P.map Y)) /
        (∫ y, rightCensoredWeight P C y ∂(P.map Y)) := by
  rw [survivalFun_rightReweightedMeasure_eq_div hmeasY hpos z,
    setIntegral_map measurableSet_Ioi (measurable_rightCensoredWeight P C).aestronglyMeasurable
      hmeasY.aemeasurable,
    integral_map hmeasY.aemeasurable (measurable_rightCensoredWeight P C).aestronglyMeasurable]; rfl
end MultipleRightCensoringMeasure

section MultipleRightCensoringProb
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → ℝ} {C : Fin n → Ω → ℝ}
/-- Marginal survival function $S_Z(z) = S_Y(z) \prod_{j=1}^n S_{C_j}(z)$ under independence. -/
theorem survivalFun_map_rightCensoredTime_eq_prod (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P) (z : ℝ) :
    survivalFun (P.map (rightCensoredTime Y C)) z =
      survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z := by
  have hfun : rightCensoredTime Y C = kthOrderStat (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 := rfl
  rw [hfun, survivalFun_map_firstOrderStat_eq_prod
    (Fin.forall_fin_succ.mpr ⟨hmeasY, hmeasC⟩) hindep (Nat.succ_pos n) z, Fin.prod_univ_succ]; simp
/-- Product tail-probability representation $W(y) = \prod_{j=1}^n \mathbb{P}(y \le C_j)$. -/
theorem rightCensoredWeight_eq_prod_measureReal (hmeasC : ∀ j, Measurable (C j)) (y : ℝ) :
    rightCensoredWeight P C y = ∏ j : Fin n, P.real {ω | y ≤ C j ω} := by
  rw [rightCensoredWeight_def]
  exact Finset.prod_congr rfl fun j _ ↦ leftLim_survivalFun_map_eq (hmeasC j) y
/-- When every `P.map (C j)` is atomless, `rightCensoredWeight P C y` equals
`∏ j, survivalFun (P.map (C j)) y`. -/
theorem rightCensoredWeight_of_noAtoms [∀ j, NullSingletonClass (P.map (C j))] (y : ℝ) :
    rightCensoredWeight P C y = ∏ j : Fin n, survivalFun (P.map (C j)) y := by
  rw [rightCensoredWeight_def]
  exact Finset.prod_congr rfl fun j _ ↦ leftLim_survivalFun_of_noAtoms (P.map (C j)) y
/-- Under mutual independence of `Fin.cons Y C`, `rightCensoredWeight P C y` equals
`rankWeight P (Fin.cons Y C) 1 0 y`. -/
theorem rightCensoredWeight_eq_rankWeight (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P) (y : ℝ) :
    rightCensoredWeight P C y = rankWeight P (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 0 y := by
  rw [rankWeight_one_eq_prod (Fin.forall_fin_succ.mpr ⟨hmeasY, hmeasC⟩) hindep 0 y,
    rightCensoredWeight_def]
  have herase : (Finset.univ.erase (0 : Fin (n + 1))) =
      Finset.univ.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun hj ↦ ⟨j.pred hj, Fin.succ_pred j hj⟩, fun ⟨i, hi⟩ ↦ hi ▸ Fin.succ_ne_zero i⟩
  rw [herase, Finset.prod_map]; rfl
/-- Under mutual independence of `Fin.cons Y C`, `∫ ω, rightCensoredWeight P C (Y ω) ∂P` equals
`P.real {ω | rightCensoredIndicator Y C ω = 1}`. -/
theorem integral_rightCensoredWeight_eq_measureReal (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j)) (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P) :
    ∫ ω, rightCensoredWeight P C (Y ω) ∂P = P.real {ω | rightCensoredIndicator Y C ω = 1} := by
  simp_rw [rightCensoredWeight_eq_rankWeight hmeasY hmeasC hindep,
    rightCensoredIndicator_eq_rankIndicator]
  exact integral_rankWeight_eq_measureReal (Fin.forall_fin_succ.mpr ⟨hmeasY, hmeasC⟩) hindep 1 0
/-- Under mutual independence of `Fin.cons Y C`, `rightReweightedMeasure P Y C` equals
`reweightedMeasure P (Fin.cons Y C) 1 0`. -/
theorem rightReweightedMeasure_eq_reweightedMeasure (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j)) (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P) :
    rightReweightedMeasure P Y C = reweightedMeasure P (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 0 := by
  rw [rightReweightedMeasure_def, reweightedMeasure_def]
  simp_rw [Fin.cons_zero, rightCensoredWeight_eq_rankWeight hmeasY hmeasC hindep]
/-- Conditional-law identification of `rightReweightedMeasure P Y C` with the law of
`rightCensoredTime Y C` given `rightCensoredIndicator Y C = 1`. -/
theorem rightReweightedMeasure_eq_map_cond (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j))
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) :
    rightReweightedMeasure P Y C =
      (ProbabilityTheory.cond P {ω | rightCensoredIndicator Y C ω = 1}).map
        (rightCensoredTime Y C) := by
  have hpos' : 0 < ∫ ω, rankWeight P (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 0 (Y ω) ∂P := by
    simpa only [← rightCensoredWeight_eq_rankWeight hmeasY hmeasC hindep] using hpos
  rw [rightReweightedMeasure_eq_reweightedMeasure hmeasY hmeasC hindep,
    reweightedMeasure_eq_map_cond (Fin.forall_fin_succ.mpr ⟨hmeasY, hmeasC⟩) hindep le_rfl
      (Nat.succ_pos n) 0 (by simpa using hpos')]
  simp_rw [← rightCensoredIndicator_eq_rankIndicator]; rfl
/-- Reweighted-survival characterization of independent multiple right-censoring on `[0, ∞)`. -/
theorem survivalFun_rightReweightedMeasure_eq_iff_indepFun (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j)) (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P) :
    (∀ z ≥ 0, survivalFun (rightReweightedMeasure P Y C) z =
        survivalFun (P.map Y) z * ∏ j : Fin n, survivalFun (P.map (C j)) z) ↔
      IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P := by
  have hpos' : 0 < ∫ ω, rankWeight P (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 0 (Y ω) ∂P := by
    simpa only [← rightCensoredWeight_eq_rankWeight hmeasY hmeasC hindep] using hpos
  have hZ : rightCensoredTime Y C = kthOrderStat (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 := rfl
  have hδ : rightCensoredIndicator Y C = rankIndicator (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) 1 0 :=
    funext (rightCensoredIndicator_eq_rankIndicator Y C)
  rw [rightReweightedMeasure_eq_reweightedMeasure hmeasY hmeasC hindep, hZ, hδ,
    ← survivalFun_reweightedMeasure_eq_iff_indepFun (Fin.forall_fin_succ.mpr ⟨hmeasY, hmeasC⟩)
      hindep (Fin.forall_fin_succ.mpr ⟨hnnY, hnnC⟩) le_rfl (Nat.succ_pos n) 0
      (by simpa using hpos')]
  exact forall₂_congr fun z _ ↦ by
    rw [← hZ, survivalFun_map_rightCensoredTime_eq_prod hmeasY hmeasC hindep z]
end MultipleRightCensoringProb

/-! ### Multiple geometric censoring -/

section GeometricCensoringParam
/-- Combined success parameter $p^* = 1 - (1 - p_Y)\prod_{j=1}^n (1 - p_{C_j}) \in [0, 1]$ of the
reweighted and minimum geometric laws under multiple geometric censoring. -/
noncomputable def geometricCensoredParam {n : ℕ} (pY : unitInterval)
    (pC : Fin n → unitInterval) : unitInterval :=
  ⟨1 - (1 - (pY : ℝ)) * ∏ j : Fin n, (1 - (pC j : ℝ)),
    ⟨sub_nonneg.mpr ((mul_le_of_le_one_right (sub_nonneg.mpr pY.2.2)
        (Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (pC j).2.2)
          fun j _ ↦ sub_le_self 1 (pC j).2.1)).trans (sub_le_self 1 pY.2.1)),
      sub_le_self 1 (mul_nonneg (sub_nonneg.mpr pY.2.2)
        (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (pC j).2.2))⟩⟩
theorem geometricCensoredParam_def {n : ℕ} (pY : unitInterval) (pC : Fin n → unitInterval) :
    (geometricCensoredParam pY pC).val =
      1 - (1 - (pY : ℝ)) * ∏ j : Fin n, (1 - (pC j : ℝ)) := by rfl
@[simp, grind =] theorem coe_geometricCensoredParam {n : ℕ} (pY : unitInterval)
    (pC : Fin n → unitInterval) : ((geometricCensoredParam pY pC : unitInterval) : ℝ) =
      1 - (1 - (pY : ℝ)) * ∏ j : Fin n, (1 - (pC j : ℝ)) := by rfl
/-- Complementary survival parameter `1 - geometricCensoredParam pY pC`. -/
@[grind =] theorem one_sub_coe_geometricCensoredParam {n : ℕ} (pY : unitInterval)
    (pC : Fin n → unitInterval) : 1 - ((geometricCensoredParam pY pC : unitInterval) : ℝ) =
      (1 - (pY : ℝ)) * ∏ j : Fin n, (1 - (pC j : ℝ)) := by
  rw [coe_geometricCensoredParam, sub_sub_cancel]
/-- Whenever `pY ≠ 0`, `geometricCensoredParam pY pC ≠ 0`. -/
theorem geometricCensoredParam_ne_zero {n : ℕ} {pY : unitInterval} (hpY0 : pY ≠ 0)
    (pC : Fin n → unitInterval) : geometricCensoredParam pY pC ≠ 0 := by
  have hpY_pos : 0 < (pY : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hpY0)
  have hmul_le : (1 - (pY : ℝ)) * (∏ j : Fin n, (1 - (pC j : ℝ))) ≤ 1 - (pY : ℝ) :=
    mul_le_of_le_one_right (sub_nonneg.mpr pY.2.2)
      (Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (pC j).2.2)
        fun j _ ↦ sub_le_self 1 (pC j).2.1)
  intro hzero
  have hcoe : ((geometricCensoredParam pY pC : unitInterval) : ℝ) = 0 := by rw [hzero]; rfl
  rw [coe_geometricCensoredParam] at hcoe; linarith
private lemma ae_nonneg_of_hasLaw_map_natCast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ν : Measure ℕ} (hmeasX : Measurable X)
    (hlaw : HasLaw X (ν.map (Nat.cast : ℕ → ℝ)) P) : ∀ᵐ ω ∂P, 0 ≤ X ω :=
  ae_of_ae_map hmeasX.aemeasurable (hlaw.map_eq ▸
    (ae_map_iff (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
      measurableSet_Ici).mpr (ae_of_all _ Nat.cast_nonneg))
end GeometricCensoringParam

section GeometricCensoringLaws
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} {pY : unitInterval} {pC : Fin n → unitInterval}
private lemma rightCensoredWeight_natCast_geometricMeasure (hmeasC : ∀ j, Measurable (C j))
    (hlawC : ∀ j, HasLaw (C j) ((geometricMeasure (pC j)).map (Nat.cast : ℕ → ℝ)) P)
    (hpC0 : ∀ j, pC j ≠ 0) (k : ℕ) :
    rightCensoredWeight P C (k : ℝ) = (∏ j : Fin n, (1 - (pC j : ℝ))) ^ k := by
  rw [rightCensoredWeight_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [leftLim_survivalFun_map_eq (hmeasC j) (k : ℝ)]
  change P.real (C j ⁻¹' Set.Ici (k : ℝ)) = _
  rw [← map_measureReal_apply (hmeasC j) measurableSet_Ici, (hlawC j).map_eq,
    map_measureReal_apply (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))) measurableSet_Ici,
    show (Nat.cast : ℕ → ℝ) ⁻¹' Set.Ici (k : ℝ) = {m : ℕ | k ≤ m} by ext m; simp,
    TauCeti.Probability.geometricMeasure_real_Ici (hpC0 j) k]
private lemma integral_rightCensoredWeight_mul_geometricMeasure (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j))
    (hlawY : HasLaw Y ((geometricMeasure pY).map (Nat.cast : ℕ → ℝ)) P)
    (hlawC : ∀ j, HasLaw (C j) ((geometricMeasure (pC j)).map (Nat.cast : ℕ → ℝ)) P)
    (hpY0 : pY ≠ 0) (hpC0 : ∀ j, pC j ≠ 0) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, rightCensoredWeight P C (Y ω) * g (Y ω) ∂P =
      ((pY : ℝ) / (geometricCensoredParam pY pC : ℝ)) *
        ∫ y, g y ∂((geometricMeasure (geometricCensoredParam pY pC)).map (Nat.cast : ℕ → ℝ)) := by
  let pStar := geometricCensoredParam pY pC
  have hpStar0 : pStar ≠ 0 := geometricCensoredParam_ne_zero hpY0 pC
  have hpStar_pos : 0 < (pStar : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hpStar0)
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hm : Measurable fun y : ℝ ↦ rightCensoredWeight P C y * g y :=
    (measurable_rightCensoredWeight P C).mul hg
  rw [← integral_map hmeasY.aemeasurable hm.aestronglyMeasurable, hlawY.map_eq,
    integral_map hcast.aemeasurable hm.aestronglyMeasurable, integral_geometricMeasure hpY0,
    integral_map hcast.aemeasurable hg.aestronglyMeasurable, integral_geometricMeasure hpStar0,
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, rightCensoredWeight_natCast_geometricMeasure hmeasC hlawC hpC0 k,
    one_sub_coe_geometricCensoredParam, mul_pow]
  dsimp only [pStar] at hpStar_pos ⊢; field_simp [hpStar_pos.ne']
private lemma integral_rightCensoredWeight_geometricMeasure (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j))
    (hlawY : HasLaw Y ((geometricMeasure pY).map (Nat.cast : ℕ → ℝ)) P)
    (hlawC : ∀ j, HasLaw (C j) ((geometricMeasure (pC j)).map (Nat.cast : ℕ → ℝ)) P)
    (hpY0 : pY ≠ 0) (hpC0 : ∀ j, pC j ≠ 0) :
    ∫ ω, rightCensoredWeight P C (Y ω) ∂P = (pY : ℝ) / (geometricCensoredParam pY pC : ℝ) := by
  simpa using integral_rightCensoredWeight_mul_geometricMeasure hmeasY hmeasC hlawY hlawC hpY0
    hpC0 (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ))
/-- Under multiple geometric censoring on $\{0, 1, 2, \ldots\}$, `rightReweightedMeasure P Y C`
equals `(geometricMeasure (geometricCensoredParam pY pC)).map Nat.cast`. -/
theorem rightReweightedMeasure_geometricMeasure (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j))
    (hlawY : HasLaw Y ((geometricMeasure pY).map (Nat.cast : ℕ → ℝ)) P)
    (hlawC : ∀ j, HasLaw (C j) ((geometricMeasure (pC j)).map (Nat.cast : ℕ → ℝ)) P)
    (hpY0 : pY ≠ 0) (hpC0 : ∀ j, pC j ≠ 0) : rightReweightedMeasure P Y C =
      (geometricMeasure (geometricCensoredParam pY pC)).map (Nat.cast : ℕ → ℝ) := by
  let pStar := geometricCensoredParam pY pC
  have hpY_pos : 0 < (pY : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hpY0)
  have hpStar_pos : 0 < (pStar : ℝ) := unitInterval.coe_pos.mpr
    (unitInterval.pos_iff_ne_zero.mpr (geometricCensoredParam_ne_zero hpY0 pC))
  have hint_eq := integral_rightCensoredWeight_geometricMeasure hmeasY hmeasC hlawY hlawC hpY0 hpC0
  have hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P := hint_eq ▸ div_pos hpY_pos hpStar_pos
  have _ : IsProbabilityMeasure (rightReweightedMeasure P Y C) :=
    isProbabilityMeasure_rightReweightedMeasure hmeasY hpos
  ext A hA
  rw [← ENNReal.ofReal_toReal (measure_ne_top (rightReweightedMeasure P Y C) A),
    ← ENNReal.ofReal_toReal (measure_ne_top ((geometricMeasure pStar).map (Nat.cast : ℕ → ℝ)) A)]
  congr 1; change (rightReweightedMeasure P Y C).real A =
    ((geometricMeasure pStar).map (Nat.cast : ℕ → ℝ)).real A
  rw [rightReweightedMeasure_real_apply hmeasY hpos hA, hint_eq,
    integral_rightCensoredWeight_mul_geometricMeasure (g := A.indicator 1) hmeasY hmeasC hlawY
      hlawC hpY0 hpC0 (measurable_const.indicator hA),
    mul_div_cancel_left₀ _ (div_pos hpY_pos hpStar_pos).ne', integral_indicator_one hA]
/-- Survival function of `rightReweightedMeasure P Y C` on `[0, ∞)` under geometric censoring. -/
theorem survivalFun_rightReweightedMeasure_geometricMeasure_of_nonneg (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j))
    (hlawY : HasLaw Y ((geometricMeasure pY).map (Nat.cast : ℕ → ℝ)) P)
    (hlawC : ∀ j, HasLaw (C j) ((geometricMeasure (pC j)).map (Nat.cast : ℕ → ℝ)) P)
    (hpY0 : pY ≠ 0) (hpC0 : ∀ j, pC j ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    survivalFun (rightReweightedMeasure P Y C) z =
      ((1 - (pY : ℝ)) * ∏ j : Fin n, (1 - (pC j : ℝ))) ^ (⌊z⌋₊ + 1) := by
  rw [rightReweightedMeasure_geometricMeasure hmeasY hmeasC hlawY hlawC hpY0 hpC0, survivalFun_def,
    TauCeti.Probability.cdf_map_cast_geometricMeasure (geometricCensoredParam_ne_zero hpY0 pC) hz,
    one_sub_coe_geometricCensoredParam, sub_sub_cancel]
/-- Survival function $S^*(k) = ((1 - p_Y)\prod_j (1 - p_{C_j}))^{k + 1}$ at `k : ℕ`. -/
theorem survivalFun_rightReweightedMeasure_geometricMeasure (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j))
    (hlawY : HasLaw Y ((geometricMeasure pY).map (Nat.cast : ℕ → ℝ)) P)
    (hlawC : ∀ j, HasLaw (C j) ((geometricMeasure (pC j)).map (Nat.cast : ℕ → ℝ)) P)
    (hpY0 : pY ≠ 0) (hpC0 : ∀ j, pC j ≠ 0) (k : ℕ) : survivalFun (rightReweightedMeasure P Y C) k =
      ((1 - (pY : ℝ)) * ∏ j : Fin n, (1 - (pC j : ℝ))) ^ (k + 1) := by
  rw [survivalFun_rightReweightedMeasure_geometricMeasure_of_nonneg hmeasY hmeasC hlawY hlawC
    hpY0 hpC0 (Nat.cast_nonneg k), Nat.floor_natCast]
/-- Under multiple geometric censoring, `rightCensoredTime Y C` has geometric law with parameter
`geometricCensoredParam pY pC`. -/
theorem hasLaw_rightCensoredTime_geometricMeasure (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j)) (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hlawY : HasLaw Y ((geometricMeasure pY).map (Nat.cast : ℕ → ℝ)) P)
    (hlawC : ∀ j, HasLaw (C j) ((geometricMeasure (pC j)).map (Nat.cast : ℕ → ℝ)) P)
    (hpY0 : pY ≠ 0) (hpC0 : ∀ j, pC j ≠ 0) : HasLaw (rightCensoredTime Y C)
      ((geometricMeasure (geometricCensoredParam pY pC)).map (Nat.cast : ℕ → ℝ)) P := by
  refine ⟨(measurable_rightCensoredTime hmeasY hmeasC).aemeasurable,
    (survivalFun_eq_iff _ _).mp fun z ↦ ?_⟩
  rcases lt_or_ge z 0 with hz | hz
  · have hZ0 : (P.map (rightCensoredTime Y C)) (Set.Iio 0) = 0 :=
      map_kthOrderStat_Iio_zero (Fin.forall_fin_succ.mpr ⟨hmeasY, hmeasC⟩)
        (Fin.forall_fin_succ.mpr ⟨ae_nonneg_of_hasLaw_map_natCast hmeasY hlawY,
          fun j ↦ ae_nonneg_of_hasLaw_map_natCast (hmeasC j) (hlawC j)⟩) 1
    rw [survivalFun_eq_one_of_measure_Iic_eq_zero
        (measure_mono_null (fun _ hy ↦ hy.trans_lt hz) hZ0),
      survivalFun_def, Measure.cdf_map_natCast_of_neg _ hz, sub_zero]
  · rw [survivalFun_map_rightCensoredTime_eq_prod hmeasY hmeasC hindep z, hlawY.map_eq,
      survivalFun_def, TauCeti.Probability.cdf_map_cast_geometricMeasure hpY0 hz, sub_sub_cancel,
      survivalFun_def,
      TauCeti.Probability.cdf_map_cast_geometricMeasure (geometricCensoredParam_ne_zero hpY0 pC) hz,
      one_sub_coe_geometricCensoredParam, sub_sub_cancel, mul_pow, ← Finset.prod_pow]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [(hlawC j).map_eq, survivalFun_def,
      TauCeti.Probability.cdf_map_cast_geometricMeasure (hpC0 j) hz, sub_sub_cancel]
/-- Independence of `rightCensoredTime Y C` and `rightCensoredIndicator Y C` under geometric
censoring. -/
theorem indepFun_rightCensored_geometricMeasure (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j)) (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hlawY : HasLaw Y ((geometricMeasure pY).map (Nat.cast : ℕ → ℝ)) P)
    (hlawC : ∀ j, HasLaw (C j) ((geometricMeasure (pC j)).map (Nat.cast : ℕ → ℝ)) P)
    (hpY0 : pY ≠ 0) (hpC0 : ∀ j, pC j ≠ 0) :
    IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P := by
  have hpY_pos : 0 < (pY : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hpY0)
  have hpStar_pos : 0 < (geometricCensoredParam pY pC : ℝ) := unitInterval.coe_pos.mpr
    (unitInterval.pos_iff_ne_zero.mpr (geometricCensoredParam_ne_zero hpY0 pC))
  have hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P :=
    integral_rightCensoredWeight_geometricMeasure hmeasY hmeasC hlawY hlawC hpY0 hpC0 ▸
      div_pos hpY_pos hpStar_pos
  refine (survivalFun_rightReweightedMeasure_eq_iff_indepFun hmeasY hmeasC hindep
    (ae_nonneg_of_hasLaw_map_natCast hmeasY hlawY)
    (fun j ↦ ae_nonneg_of_hasLaw_map_natCast (hmeasC j) (hlawC j)) hpos).mp fun z hz ↦ ?_
  rw [survivalFun_rightReweightedMeasure_geometricMeasure_of_nonneg hmeasY hmeasC hlawY hlawC
      hpY0 hpC0 hz, ← survivalFun_map_rightCensoredTime_eq_prod hmeasY hmeasC hindep z,
    (hasLaw_rightCensoredTime_geometricMeasure hmeasY hmeasC hindep hlawY hlawC hpY0 hpC0).map_eq,
    survivalFun_def,
    TauCeti.Probability.cdf_map_cast_geometricMeasure (geometricCensoredParam_ne_zero hpY0 pC) hz,
    one_sub_coe_geometricCensoredParam, sub_sub_cancel]
/-- Non-degenerate conditional invariance $\mathbb{P}(\delta = 1 \mid Z = k) = \mathbb{P}(\delta=1)$
under multiple geometric censoring (`0 < pY < 1` and `0 < pC j < 1`). -/
theorem cond_rightCensoredIndicator_eq_one_geometricMeasure (hmeasY : Measurable Y)
    (hmeasC : ∀ j, Measurable (C j)) (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hlawY : HasLaw Y ((geometricMeasure pY).map (Nat.cast : ℕ → ℝ)) P)
    (hlawC : ∀ j, HasLaw (C j) ((geometricMeasure (pC j)).map (Nat.cast : ℕ → ℝ)) P)
    (hpY0 : pY ≠ 0) (hpY1 : (pY : ℝ) < 1) (hpC0 : ∀ j, pC j ≠ 0) (hpC1 : ∀ j, (pC j : ℝ) < 1)
    (k : ℕ) : (ProbabilityTheory.cond P {ω | rightCensoredTime Y C ω = (k : ℝ)}).real
      {ω | rightCensoredIndicator Y C ω = 1} = P.real {ω | rightCensoredIndicator Y C ω = 1} := by
  let pStar := geometricCensoredParam pY pC
  have hpStar0 : pStar ≠ 0 := geometricCensoredParam_ne_zero hpY0 pC
  have hpStar1 : pStar ≠ 1 := fun h1 ↦ by
    have hcoe : ((pStar : unitInterval) : ℝ) = 1 := by rw [h1]; rfl
    have hpos : 0 < (1 - (pY : ℝ)) * ∏ j : Fin n, (1 - (pC j : ℝ)) :=
      mul_pos (sub_pos.mpr hpY1) (Finset.prod_pos fun j _ ↦ sub_pos.mpr (hpC1 j))
    have hsub := one_sub_coe_geometricCensoredParam pY pC
    change 1 - (pStar : ℝ) = _ at hsub; linarith
  have hZ : Measurable (rightCensoredTime Y C) := measurable_rightCensoredTime hmeasY hmeasC
  have hlawZ := hasLaw_rightCensoredTime_geometricMeasure hmeasY hmeasC hindep hlawY hlawC hpY0 hpC0
  have hZk_pos : 0 < P.real (rightCensoredTime Y C ⁻¹' {(k : ℝ)}) := by
    rw [← map_measureReal_apply hZ (measurableSet_singleton (k : ℝ)), hlawZ.map_eq,
      map_measureReal_apply (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))
        (measurableSet_singleton (k : ℝ)),
      show (Nat.cast : ℕ → ℝ) ⁻¹' {(k : ℝ)} = {k} by ext m; simp]
    exact geometricMeasure_real_singleton_pos hpStar0 hpStar1 k
  have hZk_ne : P (rightCensoredTime Y C ⁻¹' {(k : ℝ)}) ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hZk_pos; exact lt_irrefl 0 hZk_pos
  have hInd := indepFun_rightCensored_geometricMeasure hmeasY hmeasC hindep hlawY hlawC hpY0 hpC0
  have hpreZ : {ω | rightCensoredTime Y C ω = (k : ℝ)} = rightCensoredTime Y C ⁻¹' {(k : ℝ)} := rfl
  have hpreδ : {ω | rightCensoredIndicator Y C ω = 1} = rightCensoredIndicator Y C ⁻¹' {1} := rfl
  rw [hpreZ, hpreδ, measureReal_def, cond_apply (hZ (measurableSet_singleton (k : ℝ))),
    hInd.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton (k : ℝ))
      (measurableSet_singleton 1),
    ← mul_assoc, ENNReal.inv_mul_cancel hZk_ne (measure_ne_top P _), one_mul, ← measureReal_def]
end GeometricCensoringLaws

/-! ### Hazard rate, proportional hazards equivalence, and multiple proportional hazards -/

section HazardRateAPI
/-- Lebesgue Radon–Nikodym **hazard rate** $h_\mu(t) = f_\mu(t) / S_\mu(t)$ of `μ : Measure ℝ`. -/
noncomputable def hazardRate (μ : Measure ℝ) (t : ℝ) : ℝ :=
  (μ.rnDeriv volume t).toReal / survivalFun μ t
theorem hazardRate_def (μ : Measure ℝ) (t : ℝ) :
    hazardRate μ t = (μ.rnDeriv volume t).toReal / survivalFun μ t := by rfl
/-- Where `survivalFun μ t = 0`, `hazardRate μ t` evaluates to `0`. -/
theorem hazardRate_of_survivalFun_eq_zero {μ : Measure ℝ} {t : ℝ} (ht : survivalFun μ t = 0) :
    hazardRate μ t = 0 := by simp [hazardRate_def, ht]
/-- `hazardRate μ` is everywhere nonnegative. -/
theorem hazardRate_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ hazardRate μ t :=
  div_nonneg ENNReal.toReal_nonneg (survivalFun_nonneg μ t)
/-- `hazardRate μ` is Borel measurable. -/
@[fun_prop] theorem measurable_hazardRate (μ : Measure ℝ) : Measurable (hazardRate μ) :=
  (Measure.measurable_rnDeriv μ volume).ennreal_toReal.div (measurable_survivalFun μ)
/-- Almost-everywhere density evaluation of `hazardRate` on `volume.withDensity (ofReal ∘ f)`. -/
theorem hazardRate_withDensity_ae_eq {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hfm : AEMeasurable f) (hnn : 0 ≤ᵐ[volume] f) :
    hazardRate μ =ᵐ[volume] fun t ↦ f t / survivalFun μ t := by
  filter_upwards [hμ ▸ Measure.rnDeriv_withDensity₀ volume hfm.ennreal_ofReal, hnn] with t ht hnt
  rw [hazardRate_def, ht, ENNReal.toReal_ofReal hnt]
private lemma nullSingletonClass_of_ac {μ : Measure ℝ} (hac : μ ≪ volume) :
    NullSingletonClass μ := ⟨fun x ↦ hac (measure_singleton x)⟩
private lemma eq_withDensity_toReal_rnDeriv {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hac : μ ≪ volume) :
    μ = volume.withDensity fun t ↦ ENNReal.ofReal (μ.rnDeriv volume t).toReal := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ volume hac]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top μ volume] with t ht
  exact (ENNReal.ofReal_toReal ht.ne).symm
private lemma ae_hasDerivAt_survivalFun_rnDeriv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) :
    ∀ᵐ t ∂volume, HasDerivAt (survivalFun μ) (-(μ.rnDeriv volume t).toReal) t := by
  filter_upwards [TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity
    (eq_withDensity_toReal_rnDeriv hac)
    (Measure.measurable_rnDeriv μ volume).ennreal_toReal.aemeasurable
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)] with t ht
  rw [show survivalFun μ = fun s ↦ 1 - cdf μ s from funext (survivalFun_def μ)]
  simpa only [zero_sub] using ht.const_sub (1 : ℝ)
private lemma setIntegral_Ioc_eq_intervalIntegral_rnDeriv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ x in Set.Ioc a b, g x ∂μ = ∫ t in a..b, (μ.rnDeriv volume t).toReal * g t := by
  let f : ℝ → ℝ := fun t ↦ (μ.rnDeriv volume t).toReal
  change ∫ x in Set.Ioc a b, g x ∂μ = ∫ t in a..b, f t * g t
  rw [← integral_indicator measurableSet_Ioc, eq_withDensity_toReal_rnDeriv hac,
    TauCeti.Probability.integral_withDensity_ofReal
      (Measure.measurable_rnDeriv μ volume).ennreal_toReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
    intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); by_cases ht : t ∈ Set.Ioc a b <;> simp [f, ht]
private lemma survivalFun_eq_exp_neg_integral_hazardRate {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (h0 : μ (Set.Iio 0) = 0) {x : ℝ} (hSx : 0 < survivalFun μ x) :
    survivalFun μ x = Real.exp (-∫ t in (0 : ℝ)..x, hazardRate μ t) := by
  simpa only [survivalFun_def, hazardRate_def] using
    TauCeti.Probability.one_sub_cdf_eq_exp_neg_integral_rnDeriv hac h0
      (survivalFun_pos_iff_cdf_lt_one.mp hSx)
private lemma hasProportionalHazards_of_ae_hazardRate_on_pos {μC μY : Measure ℝ}
    [IsProbabilityMeasure μC] [IsProbabilityMeasure μY] (hacC : μC ≪ volume) (hacY : μY ≪ volume)
    (h0C : μC (Set.Iio 0) = 0) (h0Y : μY (Set.Iio 0) = 0) {α : ℝ} (hα : 0 < α)
    (hhaz : ∀ᵐ t ∂volume, 0 < t → 0 < survivalFun μC t → 0 < survivalFun μY t →
      hazardRate μC t = α * hazardRate μY t) : HasProportionalHazards μC μY α := by
  let _ : NullSingletonClass μC := nullSingletonClass_of_ac hacC
  let _ : NullSingletonClass μY := nullSingletonClass_of_ac hacY
  have pos_of : ∀ {μ : Measure ℝ} {t : ℝ}, (survivalFun μ t = 0 → False) → 0 < survivalFun μ t :=
    fun h ↦ lt_of_le_of_ne (survivalFun_nonneg _ _) (Ne.symm h)
  have heq : ∀ x ≥ 0, 0 < survivalFun μC x → 0 < survivalFun μY x →
      survivalFun μC x = survivalFun μY x ^ α := fun x hx hposC hposY ↦ by
    rw [survivalFun_eq_exp_neg_integral_hazardRate hacC h0C hposC,
      survivalFun_eq_exp_neg_integral_hazardRate hacY h0Y hposY, ← Real.exp_mul]; congr 1
    have hcongr : ∫ t in (0 : ℝ)..x, hazardRate μC t = ∫ t in (0 : ℝ)..x, α * hazardRate μY t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hhaz] with t ht hmem
      rw [Set.uIoc_of_le hx] at hmem
      exact ht hmem.1 (hposC.trans_le (antitone_survivalFun μC hmem.2))
        (hposY.trans_le (antitone_survivalFun μY hmem.2))
    rw [hcongr, intervalIntegral.integral_const_mul]; ring
  refine hasProportionalHazards_iff.mpr ⟨hα, fun x ↦ ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have hsub : Set.Iic x ⊆ Set.Iio (0 : ℝ) := fun _ hy ↦ hy.trans_lt hx
    rw [survivalFun_eq_one_of_measure_Iic_eq_zero (measure_mono_null hsub h0C),
      survivalFun_eq_one_of_measure_Iic_eq_zero (measure_mono_null hsub h0Y), Real.one_rpow]
  · let B : Set ℝ := Set.Icc 0 x ∩ {t | survivalFun μC t = 0 ∨ survivalFun μY t = 0}
    by_cases hB : B.Nonempty
    · have hcontC : Continuous (survivalFun μC) := continuous_survivalFun_of_noAtoms μC
      have hcontY : Continuous (survivalFun μY) := continuous_survivalFun_of_noAtoms μY
      have hcompB : IsCompact B := isCompact_Icc.inter_right
        ((isClosed_singleton.preimage hcontC).union (isClosed_singleton.preimage hcontY))
      let t₀ : ℝ := sInf B
      have ht₀_mem : t₀ ∈ B := hcompB.sInf_mem hB
      have h0_notMem : (0 : ℝ) ∉ B := by
        rintro ⟨_, h0 | h0⟩
        · linarith [survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0C]
        · linarith [survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0Y]
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h ↦ h0_notMem (h ▸ ht₀_mem)
      have heq_lt : ∀ᶠ t in 𝓝[<] t₀, survivalFun μC t = survivalFun μY t ^ α := by
        filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with t ht
        have ht_notMem : t ∉ B := notMem_of_lt_csInf ht.2 ⟨0, fun _ hy ↦ hy.1.1⟩
        exact heq t ht.1.le
          (pos_of fun h0 ↦ ht_notMem ⟨⟨ht.1.le, ht.2.le.trans ht₀_mem.1.2⟩, Or.inl h0⟩)
          (pos_of fun h0 ↦ ht_notMem ⟨⟨ht.1.le, ht.2.le.trans ht₀_mem.1.2⟩, Or.inr h0⟩)
      have ht₀_eq : survivalFun μC t₀ = survivalFun μY t₀ ^ α :=
        tendsto_nhds_unique ((hcontC.tendsto t₀).mono_left nhdsWithin_le_nhds)
          ((((hcontY.rpow_const fun _ ↦ Or.inr hα.le).tendsto t₀).mono_left
            nhdsWithin_le_nhds).congr' (heq_lt.mono fun _ h ↦ h.symm))
      have both_zero : survivalFun μC t₀ = 0 ∧ survivalFun μY t₀ = 0 := by
        rcases ht₀_mem.2 with hC0 | hY0
        · exact ⟨hC0, by_contra fun hYne ↦ by linarith [Real.rpow_pos_of_pos (pos_of hYne) α]⟩
        · rw [hY0, Real.zero_rpow hα.ne'] at ht₀_eq; exact ⟨ht₀_eq, hY0⟩
      rw [le_antisymm ((antitone_survivalFun μC ht₀_mem.1.2).trans_eq both_zero.1)
          (survivalFun_nonneg μC x),
        le_antisymm ((antitone_survivalFun μY ht₀_mem.1.2).trans_eq both_zero.2)
          (survivalFun_nonneg μY x), Real.zero_rpow hα.ne']
    · rw [Set.not_nonempty_iff_eq_empty] at hB
      have hx_notMem : x ∉ B := hB ▸ Set.notMem_empty x
      exact heq x hx (pos_of fun h0 ↦ hx_notMem ⟨⟨hx, le_rfl⟩, Or.inl h0⟩)
        (pos_of fun h0 ↦ hx_notMem ⟨⟨hx, le_rfl⟩, Or.inr h0⟩)
/-- Equivalence between a.e. proportional hazard rates on `[0, ∞)` and `HasProportionalHazards`. -/
theorem ae_hazardRate_eq_mul_iff_hasProportionalHazards {μC μY : Measure ℝ}
    [IsProbabilityMeasure μC] [IsProbabilityMeasure μY] (hacC : μC ≪ volume) (hacY : μY ≪ volume)
    (h0C : μC (Set.Iio 0) = 0) (h0Y : μY (Set.Iio 0) = 0) {α : ℝ} (hα : 0 < α) :
    (∀ᵐ t ∂volume, 0 ≤ t → hazardRate μC t = α * hazardRate μY t) ↔
      HasProportionalHazards μC μY α := by
  refine ⟨fun hhaz ↦ hasProportionalHazards_of_ae_hazardRate_on_pos hacC hacY h0C h0Y hα
    (hhaz.mono fun _ ht hpos _ _ ↦ ht hpos.le), fun hPH ↦ ?_⟩
  filter_upwards [ae_hasDerivAt_survivalFun_rnDeriv hacC,
    ae_hasDerivAt_survivalFun_rnDeriv hacY] with t hSC hSY _
  rcases (survivalFun_nonneg μY t).eq_or_lt with hY0 | hYpos
  · have hC0 : survivalFun μC t = 0 := by
      rw [hPH.survivalFun_eq t, ← hY0, Real.zero_rpow hPH.pos.ne']
    rw [hazardRate_of_survivalFun_eq_zero hC0, hazardRate_of_survivalFun_eq_zero hY0.symm, mul_zero]
  · have hSpow := hSY.rpow_const (p := α) (Or.inl hYpos.ne')
    rw [funext hPH.survivalFun_eq] at hSC
    have hf_eq := hSC.unique hSpow
    have hfC : (μC.rnDeriv volume t).toReal =
        α * (μY.rnDeriv volume t).toReal * survivalFun μY t ^ (α - 1) := by linarith
    have hrpow : survivalFun μY t ^ α = survivalFun μY t * survivalFun μY t ^ (α - 1) := by
      conv_lhs => rw [show α = 1 + (α - 1) by ring]
      rw [Real.rpow_add hYpos, Real.rpow_one]
    have hpow_ne : survivalFun μY t ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
    rw [hazardRate_def, hazardRate_def, hPH.survivalFun_eq t, hrpow, hfC]
    field_simp [hYpos.ne', hpow_ne]

private lemma tendsto_setIntegral_survivalFun_rpow {μY : Measure ℝ} [IsProbabilityMeasure μY]
    {α : ℝ} (hα : 0 ≤ α) {s : ℝ → Set ℝ} {t : Set ℝ} {l : Filter ℝ} [l.IsCountablyGenerated]
    (hs : ∀ r, MeasurableSet (s r)) (ht : MeasurableSet t)
    (hpt : ∀ y, Tendsto (fun r ↦ (s r).indicator (fun u ↦ survivalFun μY u ^ α) y) l
      (𝓝 (t.indicator (fun u ↦ survivalFun μY u ^ α) y))) :
    Tendsto (fun r ↦ ∫ y in s r, survivalFun μY y ^ α ∂μY) l
      (𝓝 (∫ y in t, survivalFun μY y ^ α ∂μY)) := by
  have hg : Measurable fun y : ℝ ↦ survivalFun μY y ^ α := (measurable_survivalFun μY).pow_const α
  simp_rw [← integral_indicator (hs _), ← integral_indicator ht]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun r ↦ hg.aestronglyMeasurable.indicator (hs r))
    (Eventually.of_forall fun r ↦ ae_of_all _ fun y ↦ ?_) (integrable_const 1) (ae_of_all _ hpt)
  by_cases hy : y ∈ s r
  · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (Real.rpow_nonneg (survivalFun_nonneg μY y) α)]
    exact Real.rpow_le_one (survivalFun_nonneg μY y) (survivalFun_le_one μY y) hα
  · simp [hy]

/-- Tail change-of-variable identity
$\int_{(z, \infty)} S_{\mu_Y}(y)^\alpha\,\mathrm{d}\mu_Y(y) = S_{\mu_Y}(z)^{1+\alpha}/(1+\alpha)$.
-/
theorem setIntegral_survivalFun_rpow_Ioi {μY : Measure ℝ} [IsProbabilityMeasure μY]
    (hacY : μY ≪ volume) {α : ℝ} (hα : 0 ≤ α) (z : ℝ) :
    ∫ y in Set.Ioi z, survivalFun μY y ^ α ∂μY = survivalFun μY z ^ (1 + α) / (1 + α) := by
  let fY : ℝ → ℝ := fun t ↦ (μY.rnDeriv volume t).toReal
  have h1α_pos : 0 < 1 + α := by linarith
  have hφ : ContDiff ℝ 1 (fun u : ℝ ↦ u ^ (1 + α)) :=
    Real.contDiff_rpow_const_of_le (n := 1) (by simp [hα])
  have hd_S := ae_hasDerivAt_survivalFun_rnDeriv hacY
  have htrunc : ∀ T ≥ z, ∫ y in Set.Ioc z T, survivalFun μY y ^ α ∂μY =
      (survivalFun μY z ^ (1 + α) - survivalFun μY T ^ (1 + α)) / (1 + α) := fun T hTz ↦ by
    have hac_S : AbsolutelyContinuousOnInterval (survivalFun μY) z T := by
      rw [show survivalFun μY = fun s ↦ 1 - cdf μY s from funext (survivalFun_def μY)]
      exact ((LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).sub
        (TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity
          (eq_withDensity_toReal_rnDeriv hacY)
          (Measure.measurable_rnDeriv μY volume).ennreal_toReal.aemeasurable
          (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) z T)
    have hftc := hac_S.integral_fderiv_apply_eq_sub (hd_S.mono fun _ ht _ ↦ ht) hφ
    have hcongr : (∫ t in z..T, fderiv ℝ (fun u : ℝ ↦ u ^ (1 + α)) (survivalFun μY t) (-fY t)) =
        -(1 + α) * ∫ t in z..T, fY t * survivalFun μY t ^ α := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [(Real.hasDerivAt_rpow_const (x := survivalFun μY t) (p := 1 + α)
        (Or.inr (by linarith))).hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, add_sub_cancel_left]; ring
    rw [hcongr] at hftc
    rw [setIntegral_Ioc_eq_intervalIntegral_rnDeriv hacY hTz, eq_div_iff h1α_pos.ne']; linarith
  have hlim_lhs := tendsto_setIntegral_survivalFun_rpow (μY := μY) hα
    (s := Set.Ioc z) (t := Set.Ioi z) (l := atTop) (fun _ ↦ measurableSet_Ioc) measurableSet_Ioi
    fun y ↦ by
      by_cases hy : z < y
      · refine tendsto_const_nhds.congr' ?_; filter_upwards [Ici_mem_atTop y] with T hT
        rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hy, hT⟩), Set.indicator_of_mem hy]
      · refine tendsto_const_nhds.congr' ?_; filter_upwards [Ici_mem_atTop z] with T _
        have hnot : y ∉ Set.Ioc z T := fun h ↦ hy h.1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy]
  have hpow0 : Tendsto (fun T : ℝ ↦ survivalFun μY T ^ (1 + α)) atTop (𝓝 ((0 : ℝ) ^ (1 + α))) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr h1α_pos.le).tendsto 0).comp
      (tendsto_survivalFun_atTop μY)
  rw [Real.zero_rpow h1α_pos.ne'] at hpow0
  have hlim_rhs : Tendsto
      (fun T : ℝ ↦ (survivalFun μY z ^ (1 + α) - survivalFun μY T ^ (1 + α)) / (1 + α))
      atTop (𝓝 (survivalFun μY z ^ (1 + α) / (1 + α))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hpow0).div_const (1 + α)
  exact tendsto_nhds_unique hlim_lhs
    (hlim_rhs.congr' (Filter.Eventually.mono (Ici_mem_atTop z) fun T hT ↦ (htrunc T hT).symm))
/-- Full survival-power expectation $\int S_{\mu_Y}(y)^\alpha\,\mathrm{d}\mu_Y(y) = 1/(1 + \alpha)$.
-/
theorem integral_survivalFun_rpow {μY : Measure ℝ} [IsProbabilityMeasure μY]
    (hacY : μY ≪ volume) {α : ℝ} (hα : 0 ≤ α) :
    ∫ y, survivalFun μY y ^ α ∂μY = 1 / (1 + α) := by
  have hlim_lhs := tendsto_setIntegral_survivalFun_rpow (μY := μY) hα
    (s := Set.Ioi) (t := Set.univ) (l := atBot) (fun _ ↦ measurableSet_Ioi) MeasurableSet.univ
    fun y ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [Iio_mem_atBot y] with z (hz : z < y)
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hz), Set.indicator_univ]
  rw [Measure.restrict_univ] at hlim_lhs
  have h1α_pos : 0 < 1 + α := by linarith
  have hpow1 : Tendsto (fun z : ℝ ↦ survivalFun μY z ^ (1 + α)) atBot (𝓝 ((1 : ℝ) ^ (1 + α))) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr h1α_pos.le).tendsto 1).comp
      (tendsto_survivalFun_atBot μY)
  rw [Real.one_rpow] at hpow1
  exact tendsto_nhds_unique hlim_lhs
    ((hpow1.div_const (1 + α)).congr' (Eventually.of_forall fun z ↦
      (setIntegral_survivalFun_rpow_Ioi hacY hα z).symm))
private lemma map_Iio_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hmeasX : Measurable X) (hnnX : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    (P.map X) (Set.Iio 0) = 0 := by
  rw [Measure.map_apply hmeasX measurableSet_Iio]
  exact measure_eq_zero_iff_ae_notMem.mpr (hnnX.mono fun _ hω hlt ↦ not_lt_of_ge hω hlt)
end HazardRateAPI

section MultipleProportionalHazards
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Ω → ℝ} {C : Fin n → Ω → ℝ} {α : Fin n → ℝ}
private lemma nullSingletonClass_of_hasProportionalHazards {μ μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    {θ : ℝ} (h : HasProportionalHazards μ μ₀ θ) : NullSingletonClass μ := by
  refine ⟨fun t ↦ (continuousAt_survivalFun_iff μ t).mp ?_⟩
  have hcont : Continuous (survivalFun μ) := by
    rw [funext h.survivalFun_eq]
    exact (continuous_survivalFun_of_noAtoms μ₀).rpow_const fun _ ↦ Or.inr h.pos.le
  exact hcont.continuousAt
private lemma rightCensoredWeight_eq_rpow_of_hasProportionalHazards [HasPDF Y P]
    (hPH : ∀ j, HasProportionalHazards (P.map (C j)) (P.map Y) (α j)) (y : ℝ) :
    rightCensoredWeight P C y = survivalFun (P.map Y) y ^ (∑ j : Fin n, α j) := by
  let _ : NullSingletonClass (P.map Y) := nullSingletonClass_of_ac HasPDF.absolutelyContinuous
  let _ : ∀ j, NullSingletonClass (P.map (C j)) :=
    fun j ↦ nullSingletonClass_of_hasProportionalHazards (hPH j)
  rw [rightCensoredWeight_of_noAtoms y,
    show (∏ j : Fin n, survivalFun (P.map (C j)) y) =
      ∏ j : Fin n, survivalFun (P.map Y) y ^ α j from
      Finset.prod_congr rfl fun j _ ↦ (hPH j).survivalFun_eq y,
    ← Real.rpow_sum_of_nonneg (survivalFun_nonneg (P.map Y) y) fun j _ ↦ (hPH j).pos.le]
/-- Uncensored event probability $\mathbb{P}(\delta = 1) = (1 + \sum_{j=1}^n \alpha_j)^{-1}$ under
multiple proportional hazards. -/
theorem measureReal_rightCensoredIndicator_of_hasProportionalHazards
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j)) [HasPDF Y P]
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hPH : ∀ j, HasProportionalHazards (P.map (C j)) (P.map Y) (α j)) :
    P.real {ω | rightCensoredIndicator Y C ω = 1} = (1 + ∑ j : Fin n, α j)⁻¹ := by
  rw [← integral_rightCensoredWeight_eq_measureReal hmeasY hmeasC hindep,
    ← integral_map hmeasY.aemeasurable (measurable_rightCensoredWeight P C).aestronglyMeasurable]
  simp_rw [rightCensoredWeight_eq_rpow_of_hasProportionalHazards hPH]
  rw [integral_survivalFun_rpow HasPDF.absolutelyContinuous
      (Finset.sum_nonneg fun j _ ↦ (hPH j).pos.le), one_div]
/-- Independence of `rightCensoredTime Y C` and `rightCensoredIndicator Y C` under
`HasProportionalHazards (P.map (C j)) (P.map Y) (α j)`. -/
theorem indepFun_rightCensored_of_hasProportionalHazards
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j)) [HasPDF Y P]
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P) (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω)
    (hPH : ∀ j, HasProportionalHazards (P.map (C j)) (P.map Y) (α j)) :
    IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P := by
  let A : ℝ := ∑ j : Fin n, α j
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ (hPH j).pos.le
  have h1A_pos : 0 < 1 + A := by linarith
  have hpos : 0 < ∫ ω, rightCensoredWeight P C (Y ω) ∂P := by
    rw [integral_rightCensoredWeight_eq_measureReal hmeasY hmeasC hindep,
      measureReal_rightCensoredIndicator_of_hasProportionalHazards hmeasY hmeasC hindep hPH]
    exact inv_pos.mpr h1A_pos
  refine (survivalFun_rightReweightedMeasure_eq_iff_indepFun hmeasY hmeasC hindep hnnY hnnC
    hpos).mp fun z _ ↦ ?_
  rw [survivalFun_rightReweightedMeasure_eq_setIntegral_map_div hmeasY hpos z]
  simp_rw [rightCensoredWeight_eq_rpow_of_hasProportionalHazards hPH]
  rw [setIntegral_survivalFun_rpow_Ioi HasPDF.absolutelyContinuous hA_nn z,
    integral_survivalFun_rpow HasPDF.absolutelyContinuous hA_nn,
    div_div_div_cancel_right₀ h1A_pos.ne', div_one,
    Real.rpow_add' (survivalFun_nonneg (P.map Y) z) h1A_pos.ne', Real.rpow_one]; congr 1
  rw [Real.rpow_sum_of_nonneg (survivalFun_nonneg (P.map Y) z) fun j _ ↦ (hPH j).pos.le]
  exact Finset.prod_congr rfl fun j _ ↦ ((hPH j).survivalFun_eq z).symm
/-- Proportional-hazards theorem for multiple right-censoring (a.e. `hazardRate` formulation). -/
theorem indepFun_rightCensored_of_proportional_hazardRate
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j)) [HasPDF Y P] [∀ j, HasPDF (C j) P]
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω) (hα : ∀ j, 0 < α j)
    (hhaz : ∀ j, ∀ᵐ t ∂volume, 0 ≤ t →
      hazardRate (P.map (C j)) t = α j * hazardRate (P.map Y) t) :
    IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P :=
  indepFun_rightCensored_of_hasProportionalHazards hmeasY hmeasC hindep hnnY hnnC fun j ↦
    (ae_hazardRate_eq_mul_iff_hasProportionalHazards HasPDF.absolutelyContinuous
      HasPDF.absolutelyContinuous (map_Iio_zero_eq_zero (hmeasC j) (hnnC j))
      (map_Iio_zero_eq_zero hmeasY hnnY) (hα j)).mp (hhaz j)
/-- Pointwise hazard-rate formulation of multiple proportional-hazards right-censoring. -/
theorem indepFun_rightCensored_of_forall_hazardRate_eq
    (hmeasY : Measurable Y) (hmeasC : ∀ j, Measurable (C j)) [HasPDF Y P] [∀ j, HasPDF (C j) P]
    (hindep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C) P)
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ j, ∀ᵐ ω ∂P, 0 ≤ C j ω) (hα : ∀ j, 0 < α j)
    (hhaz : ∀ j, ∀ t ≥ 0, hazardRate (P.map (C j)) t = α j * hazardRate (P.map Y) t) :
    IndepFun (rightCensoredTime Y C) (rightCensoredIndicator Y C) P :=
  indepFun_rightCensored_of_proportional_hazardRate hmeasY hmeasC hindep hnnY hnnC hα
    fun j ↦ ae_of_all _ (hhaz j)
end MultipleProportionalHazards

/-! ### Classical single right-censoring characterization and boundary counterexamples -/

section SingleRightCensoringCharacterization
private lemma iIndepFun_cons_fin_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y C : Ω → ℝ} (hindep : IndepFun Y C P) :
    iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y (fun _ : Fin 1 ↦ C)) P := by
  let X : Fin 2 → Ω → ℝ := Fin.cons (α := fun _ ↦ Ω → ℝ) Y (fun _ : Fin 1 ↦ C)
  change iIndepFun X P; rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets hsets
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
  · rw [show s = {0, 1} by ext j; fin_cases j <;> simp [h0, h1],
      show (⋂ i ∈ ({0, 1} : Finset (Fin 2)), X i ⁻¹' sets i) = Y ⁻¹' sets 0 ∩ C ⁻¹' sets 1 by
        ext ω; simp [X], Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    exact hindep.measure_inter_preimage_eq_mul _ _ (hsets 0 h0) (hsets 1 h1)
  · rw [show s = {0} by ext j; fin_cases j <;> simp [h0, h1],
      show (⋂ i ∈ ({0} : Finset (Fin 2)), X i ⁻¹' sets i) = X 0 ⁻¹' sets 0 by ext ω; simp,
      Finset.prod_singleton]
  · rw [show s = {1} by ext j; fin_cases j <;> simp [h0, h1],
      show (⋂ i ∈ ({1} : Finset (Fin 2)), X i ⁻¹' sets i) = X 1 ⁻¹' sets 1 by ext ω; simp,
      Finset.prod_singleton]
  · rw [show s = ∅ by ext j; fin_cases j <;> simp [h0, h1],
      show (⋂ i ∈ (∅ : Finset (Fin 2)), X i ⁻¹' sets i) = Set.univ by ext ω; simp,
      Finset.prod_empty, measure_univ]

/-- Proportional-hazards characterization (`HasProportionalHazards` form) in the classical single
right-censoring model under `0 < P.real {ω | Y ω ≤ C ω} < 1`. -/
theorem indepFun_min_indicator_iff_exists_hasProportionalHazards
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y C : Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : Measurable C) [HasPDF Y P] [HasPDF C P]
    (hindep : IndepFun Y C P) (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω)
    (hpos : 0 < P.real {ω | Y ω ≤ C ω}) (hlt : P.real {ω | Y ω ≤ C ω} < 1) :
    IndepFun (fun ω ↦ min (Y ω) (C ω)) (Set.indicator {ω | Y ω ≤ C ω} (1 : Ω → ℝ)) P ↔
      ∃ α > 0, HasProportionalHazards (P.map C) (P.map Y) α := by
  let C₁ : Fin 1 → Ω → ℝ := fun _ ↦ C
  have hindep' : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Y C₁) P := iIndepFun_cons_fin_one hindep
  have hZ_eq : rightCensoredTime Y C₁ = fun ω ↦ min (Y ω) (C ω) :=
    funext (rightCensoredTime_one Y C₁)
  have hδ_eq : rightCensoredIndicator Y C₁ = Set.indicator {ω | Y ω ≤ C ω} (1 : Ω → ℝ) :=
    funext (rightCensoredIndicator_one Y C₁)
  constructor
  · intro hInd
    have hacY : P.map Y ≪ volume := HasPDF.absolutelyContinuous
    have hacC : P.map C ≪ volume := HasPDF.absolutelyContinuous
    let _ : NullSingletonClass (P.map Y) := nullSingletonClass_of_ac hacY
    let _ : NullSingletonClass (P.map C) := nullSingletonClass_of_ac hacC
    have h0Y : (P.map Y) (Set.Iio 0) = 0 := map_Iio_zero_eq_zero hmeasY hnnY
    have h0C : (P.map C) (Set.Iio 0) = 0 := map_Iio_zero_eq_zero hmeasC hnnC
    let p : ℝ := P.real {ω | Y ω ≤ C ω}
    have hp_int : ∫ ω, rightCensoredWeight P C₁ (Y ω) ∂P = p := by
      rw [integral_rightCensoredWeight_eq_measureReal hmeasY (fun _ ↦ hmeasC) hindep']
      congr 1; ext ω; classical simp [Set.indicator_apply]
    have hposW : 0 < ∫ ω, rightCensoredWeight P C₁ (Y ω) ∂P := hp_int ▸ hpos
    rw [← hZ_eq, ← hδ_eq] at hInd
    have hsurv_eq := (survivalFun_rightReweightedMeasure_eq_iff_indepFun hmeasY (fun _ ↦ hmeasC)
      hindep' hnnY (fun _ ↦ hnnC) hposW).mpr hInd
    have hW_eq : rightCensoredWeight P C₁ = survivalFun (P.map C) := by
      ext y; rw [rightCensoredWeight_of_noAtoms (C := C₁) y, Fin.prod_univ_one]
    have htail : ∀ t ≥ 0, ∫ x in Set.Ioi t, survivalFun (P.map C) x ∂(P.map Y) =
        p * (survivalFun (P.map Y) t * survivalFun (P.map C) t) := fun t ht ↦ by
      have hs := hsurv_eq t ht
      rw [survivalFun_rightReweightedMeasure_eq_setIntegral_map_div hmeasY hposW t,
        hW_eq, Fin.prod_univ_one, show ∫ y, survivalFun (P.map C) y ∂(P.map Y) = p by
          rw [← hp_int, integral_map hmeasY.aemeasurable
            (measurable_survivalFun (P.map C)).aestronglyMeasurable, hW_eq],
        div_eq_iff hpos.ne'] at hs
      linarith
    let fY : ℝ → ℝ := fun x ↦ ((P.map Y).rnDeriv volume x).toReal
    let fC : ℝ → ℝ := fun x ↦ ((P.map C).rnDeriv volume x).toReal
    have hg_int : Integrable (fun x ↦ fY x * survivalFun (P.map C) x) volume :=
      (TauCeti.Probability.integrable_of_eq_withDensity (eq_withDensity_toReal_rnDeriv hacY)
        (Measure.measurable_rnDeriv (P.map Y) volume).ennreal_toReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)).mono'
        ((Measure.measurable_rnDeriv (P.map Y) volume).ennreal_toReal.aestronglyMeasurable.mul
          (measurable_survivalFun (P.map C)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg
            (mul_nonneg ENNReal.toReal_nonneg (survivalFun_nonneg (P.map C) x))]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (survivalFun_le_one (P.map C) x))
    have hSC_int : Integrable (survivalFun (P.map C)) (P.map Y) :=
      (integrable_const (1 : ℝ)).mono' (measurable_survivalFun (P.map C)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (survivalFun_nonneg _ x)]; exact survivalFun_le_one _ x)
    have hIoc_eq : ∀ t ≥ 0, ∫ x in (0 : ℝ)..t, fY x * survivalFun (P.map C) x =
        p * (1 - survivalFun (P.map Y) t * survivalFun (P.map C) t) := fun t ht ↦ by
      have hsplit := Set.Ioc_union_Ioi_eq_Ioi ht ▸ (setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi hSC_int.integrableOn hSC_int.integrableOn).symm
      have ht0 := htail 0 le_rfl
      rw [survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0Y,
        survivalFun_zero_eq_one_of_measure_Iio_eq_zero h0C, mul_one, mul_one] at ht0
      rw [← setIntegral_Ioc_eq_intervalIntegral_rnDeriv hacY ht]; linarith [htail t ht]
    have hα_pos : 0 < (1 - p) / p := div_pos (sub_pos.mpr hlt) hpos
    refine ⟨(1 - p) / p, hα_pos, hasProportionalHazards_of_ae_hazardRate_on_pos hacC hacY h0C h0Y
      hα_pos ?_⟩
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hg_int.locallyIntegrable,
      ae_hasDerivAt_survivalFun_rnDeriv hacY,
      ae_hasDerivAt_survivalFun_rnDeriv hacC] with t ht_int hSY hSC ht_pos htC_pos htY_pos
    have hd2 : HasDerivAt (fun s ↦ p * (1 - survivalFun (P.map Y) s * survivalFun (P.map C) s))
        (p * (fY t * survivalFun (P.map C) t + survivalFun (P.map Y) t * fC t)) t := by
      convert ((hSY.mul hSC).const_sub (1 : ℝ)).const_mul p using 1; ring
    have hev : (fun s ↦ ∫ x in (0 : ℝ)..s, fY x * survivalFun (P.map C) x) =ᶠ[𝓝 t]
        fun s ↦ p * (1 - survivalFun (P.map Y) s * survivalFun (P.map C) s) := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs using hIoc_eq s hs.le
    have hode := ((ht_int 0).congr_of_eventuallyEq hev.symm).unique hd2
    rw [hazardRate_def, hazardRate_def, div_mul_div_comm,
      div_eq_div_iff htC_pos.ne' (mul_pos hpos htY_pos).ne']
    change fC t * (p * survivalFun (P.map Y) t) = (1 - p) * fY t * survivalFun (P.map C) t
    linarith
  · rintro ⟨α, _, hPH⟩; rw [← hZ_eq, ← hδ_eq]
    exact indepFun_rightCensored_of_hasProportionalHazards hmeasY (fun _ ↦ hmeasC) hindep'
      hnnY (fun _ ↦ hnnC) fun _ ↦ hPH
/-- Proportional-hazards characterization (a.e. `hazardRate` form) in the classical single
right-censoring model under `0 < P.real {ω | Y ω ≤ C ω} < 1`. -/
theorem indepFun_min_indicator_iff_exists_proportional_hazardRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y C : Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : Measurable C) [HasPDF Y P] [HasPDF C P]
    (hindep : IndepFun Y C P) (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω)
    (hpos : 0 < P.real {ω | Y ω ≤ C ω}) (hlt : P.real {ω | Y ω ≤ C ω} < 1) :
    IndepFun (fun ω ↦ min (Y ω) (C ω)) (Set.indicator {ω | Y ω ≤ C ω} (1 : Ω → ℝ)) P ↔
      ∃ α > 0, ∀ᵐ t ∂volume, 0 ≤ t →
        hazardRate (P.map C) t = α * hazardRate (P.map Y) t := by
  rw [indepFun_min_indicator_iff_exists_hasProportionalHazards hmeasY hmeasC hindep hnnY hnnC
    hpos hlt]
  exact exists_congr fun α ↦ and_congr_right fun hα ↦
    (ae_hazardRate_eq_mul_iff_hasProportionalHazards HasPDF.absolutelyContinuous
      HasPDF.absolutelyContinuous (map_Iio_zero_eq_zero hmeasC hnnC)
      (map_Iio_zero_eq_zero hmeasY hnnY) hα).symm
/-- Unconditional trichotomy for independent single right-censoring of absolutely continuous
nonnegative lifetimes. -/
theorem indepFun_min_indicator_iff_degenerate_or_proportional_hazardRate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y C : Ω → ℝ}
    (hmeasY : Measurable Y) (hmeasC : Measurable C) [HasPDF Y P] [HasPDF C P]
    (hindep : IndepFun Y C P) (hnnY : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hnnC : ∀ᵐ ω ∂P, 0 ≤ C ω) :
    IndepFun (fun ω ↦ min (Y ω) (C ω)) (Set.indicator {ω | Y ω ≤ C ω} (1 : Ω → ℝ)) P ↔
      P.real {ω | Y ω ≤ C ω} = 0 ∨ P.real {ω | Y ω ≤ C ω} = 1 ∨
        ∃ α > 0, ∀ᵐ t ∂volume, 0 ≤ t →
          hazardRate (P.map C) t = α * hazardRate (P.map Y) t := by
  let E : Set Ω := {ω | Y ω ≤ C ω}
  have hE_meas : MeasurableSet E := measurableSet_le hmeasY hmeasC
  constructor
  · intro hInd
    rcases (measureReal_nonneg (μ := P) (s := E)).eq_or_lt with h0 | hpos
    · exact Or.inl h0.symm
    · rcases (measureReal_le_one (μ := P) (s := E)).eq_or_lt with h1 | hlt
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr
          ((indepFun_min_indicator_iff_exists_proportional_hazardRate hmeasY hmeasC hindep
            hnnY hnnC hpos hlt).mp hInd))
  · rintro (h0 | h1 | ⟨α, hα, hhaz⟩)
    · have hPE : P E = 0 := (measureReal_eq_zero_iff (μ := P) (s := E)).mp h0
      have hae0 : (fun _ : Ω ↦ (0 : ℝ)) =ᵐ[P] E.indicator (1 : Ω → ℝ) := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hPE] with ω hω
        rw [Set.indicator_of_notMem hω]
      exact (indepFun_const_right (fun ω ↦ min (Y ω) (C ω)) (0 : ℝ)).congr EventuallyEq.rfl hae0
    · have hPEc : P Eᶜ = 0 := (measureReal_eq_zero_iff (μ := P) (s := Eᶜ)).mp
        (by rw [probReal_compl_eq_one_sub hE_meas, h1, sub_self])
      have hae1 : (fun _ : Ω ↦ (1 : ℝ)) =ᵐ[P] E.indicator (1 : Ω → ℝ) := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hPEc] with ω hω
        rw [Set.indicator_of_mem (not_notMem.mp hω), Pi.one_apply]
      exact (indepFun_const_right (fun ω ↦ min (Y ω) (C ω)) (1 : ℝ)).congr EventuallyEq.rfl hae1
    · let C₁ : Fin 1 → Ω → ℝ := fun _ ↦ C
      rw [← funext (rightCensoredTime_one Y C₁), ← funext (rightCensoredIndicator_one Y C₁)]
      exact indepFun_rightCensored_of_proportional_hazardRate hmeasY (fun _ ↦ hmeasC)
        (iIndepFun_cons_fin_one hindep) hnnY (fun _ ↦ hnnC) (fun _ ↦ hα) (fun _ ↦ hhaz)

private lemma uniformProd_setup {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    let P : Measure (ℝ × ℝ) :=
      (TauCeti.Probability.uniformMeasure a₁ b₁).prod (TauCeti.Probability.uniformMeasure a₂ b₂)
    IsProbabilityMeasure P ∧
      HasLaw (Prod.fst : ℝ × ℝ → ℝ) (TauCeti.Probability.uniformMeasure a₁ b₁) P ∧
      HasLaw (Prod.snd : ℝ × ℝ → ℝ) (TauCeti.Probability.uniformMeasure a₂ b₂) P ∧
      HasPDF (Prod.fst : ℝ × ℝ → ℝ) P ∧ HasPDF (Prod.snd : ℝ × ℝ → ℝ) P ∧
      IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P ∧
      (∀ᵐ ω ∂P, ω.1 ∈ Set.Ioc a₁ b₁ ∧ ω.2 ∈ Set.Ioc a₂ b₂) ∧
      (∀ᵐ ω ∂P, 0 ≤ ω.1) ∧ (∀ᵐ ω ∂P, 0 ≤ ω.2) := by
  intro P
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a₁ b₁) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab₁
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a₂ b₂) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab₂
  have hlaw1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (TauCeti.Probability.uniformMeasure a₁ b₁) P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hlaw2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (TauCeti.Probability.uniformMeasure a₂ b₂) P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hae1 : ∀ᵐ ω ∂P, ω.1 ∈ Set.Ioc a₁ b₁ := ae_of_ae_map measurable_fst.aemeasurable
    (hlaw1.map_eq.symm ▸ TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
  have hae2 : ∀ᵐ ω ∂P, ω.2 ∈ Set.Ioc a₂ b₂ := ae_of_ae_map measurable_snd.aemeasurable
    (hlaw2.map_eq.symm ▸ TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
  exact ⟨inferInstance, hlaw1, hlaw2,
    TauCeti.Probability.hasPDF_of_hasLaw_uniformMeasure hlaw1,
    TauCeti.Probability.hasPDF_of_hasLaw_uniformMeasure hlaw2,
    indepFun_prod measurable_id measurable_id, hae1.and hae2,
    hae1.mono fun _ h ↦ ha₁.trans h.1.le, hae2.mono fun _ h ↦ ha₂.trans h.1.le⟩
private lemma survivalFun_uniform_three_halves :
    survivalFun (TauCeti.Probability.uniformMeasure 0 1) (3 / 2) = 0 ∧
      survivalFun (TauCeti.Probability.uniformMeasure 2 3) (3 / 2) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 1),
      ite_eq_right (by norm_num), ite_eq_left (by norm_num), sub_self]
  · rw [survivalFun_def, TauCeti.Probability.cdf_uniformMeasure (by norm_num : (2 : ℝ) < 3),
      ite_eq_left (by norm_num), sub_zero]
private lemma not_exists_proportional_hazardRate_of_not_hasPH {P : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure P] [HasPDF (Prod.fst : ℝ × ℝ → ℝ) P] [HasPDF (Prod.snd : ℝ × ℝ → ℝ) P]
    (hnnY : ∀ᵐ ω ∂P, 0 ≤ ω.1) (hnnC : ∀ᵐ ω ∂P, 0 ≤ ω.2)
    (hnoPH : ¬ ∃ α > 0, HasProportionalHazards (P.map Prod.snd) (P.map Prod.fst) α) :
    ¬ ∃ α > 0, ∀ᵐ t ∂volume, 0 ≤ t →
      hazardRate (P.map Prod.snd) t = α * hazardRate (P.map Prod.fst) t := fun ⟨α, hα, hhaz⟩ ↦
  hnoPH ⟨α, hα, (ae_hazardRate_eq_mul_iff_hasProportionalHazards HasPDF.absolutelyContinuous
    HasPDF.absolutelyContinuous (map_Iio_zero_eq_zero measurable_snd hnnC)
    (map_Iio_zero_eq_zero measurable_fst hnnY) hα).mp hhaz⟩
/-- Boundary counterexample with `P(Y ≤ C) = 1` ($Y \sim \mathrm{Unif}(0, 1)$,
$C \sim \mathrm{Unif}(2, 3)$): independence holds without proportional hazards. -/
theorem erratum_prop31_indepFun_without_proportional_hazardRate_one :
    let P : Measure (ℝ × ℝ) :=
      (TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 2 3)
    let Y : ℝ × ℝ → ℝ := Prod.fst; let C : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧ HasPDF Y P ∧ HasPDF C P ∧ IndepFun Y C P ∧
      (∀ᵐ ω ∂P, 0 ≤ Y ω) ∧ (∀ᵐ ω ∂P, 0 ≤ C ω) ∧ P.real {ω | Y ω ≤ C ω} = 1 ∧
      IndepFun (fun ω ↦ min (Y ω) (C ω)) (Set.indicator {ω | Y ω ≤ C ω} (1 : ℝ × ℝ → ℝ)) P ∧
      (¬ ∃ α > 0, HasProportionalHazards (P.map C) (P.map Y) α) ∧
      (¬ ∃ α > 0, ∀ᵐ t ∂volume, 0 ≤ t → hazardRate (P.map C) t = α * hazardRate (P.map Y) t) := by
  intro P Y C
  rcases uniformProd_setup (a₁ := 0) (b₁ := 1) (a₂ := 2) (b₂ := 3)
    (by norm_num) (by norm_num) le_rfl (by norm_num) with
    ⟨instP, hlawY, hlawC, hpdfY, hpdfC, hindep, haeIoc, hnnY, hnnC⟩
  have hprob1 : P.real {ω : ℝ × ℝ | ω.1 ≤ ω.2} = 1 := by
    have hcompl : P {ω : ℝ × ℝ | ω.1 ≤ ω.2}ᶜ = 0 := measure_eq_zero_iff_ae_notMem.mpr
      (haeIoc.mono fun _ ⟨h1, h2⟩ (hnot : ¬ _ ≤ _) ↦
        hnot (by linarith [(Set.mem_Ioc.mp h1).2, (Set.mem_Ioc.mp h2).1]))
    have hc := probReal_compl_eq_one_sub (μ := P) (measurableSet_le measurable_fst measurable_snd)
    rw [measureReal_def, hcompl, ENNReal.toReal_zero] at hc; linarith
  have hnoPH : ¬ ∃ α > 0, HasProportionalHazards (P.map C) (P.map Y) α := fun ⟨α, hα, hPH⟩ ↦ by
    have hmid := hPH.survivalFun_eq (3 / 2 : ℝ)
    rw [hlawC.map_eq, hlawY.map_eq, survivalFun_uniform_three_halves.2,
      survivalFun_uniform_three_halves.1, Real.zero_rpow hα.ne'] at hmid
    exact one_ne_zero hmid
  exact ⟨instP, hpdfY, hpdfC, hindep, hnnY, hnnC, hprob1,
    (indepFun_min_indicator_iff_degenerate_or_proportional_hazardRate measurable_fst measurable_snd
      hindep hnnY hnnC).mpr (Or.inr (Or.inl hprob1)),
    hnoPH, not_exists_proportional_hazardRate_of_not_hasPH hnnY hnnC hnoPH⟩
/-- Boundary counterexample with `P(Y ≤ C) = 0` ($Y \sim \mathrm{Unif}(2, 3)$,
$C \sim \mathrm{Unif}(0, 1)$): independence holds without proportional hazards. -/
theorem erratum_prop31_indepFun_without_proportional_hazardRate_zero :
    let P : Measure (ℝ × ℝ) :=
      (TauCeti.Probability.uniformMeasure 2 3).prod (TauCeti.Probability.uniformMeasure 0 1)
    let Y : ℝ × ℝ → ℝ := Prod.fst; let C : ℝ × ℝ → ℝ := Prod.snd
    IsProbabilityMeasure P ∧ HasPDF Y P ∧ HasPDF C P ∧ IndepFun Y C P ∧
      (∀ᵐ ω ∂P, 0 ≤ Y ω) ∧ (∀ᵐ ω ∂P, 0 ≤ C ω) ∧ P.real {ω | Y ω ≤ C ω} = 0 ∧
      IndepFun (fun ω ↦ min (Y ω) (C ω)) (Set.indicator {ω | Y ω ≤ C ω} (1 : ℝ × ℝ → ℝ)) P ∧
      (¬ ∃ α > 0, HasProportionalHazards (P.map C) (P.map Y) α) ∧
      (¬ ∃ α > 0, ∀ᵐ t ∂volume, 0 ≤ t → hazardRate (P.map C) t = α * hazardRate (P.map Y) t) := by
  intro P Y C
  rcases uniformProd_setup (a₁ := 2) (b₁ := 3) (a₂ := 0) (b₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) le_rfl with
    ⟨instP, hlawY, hlawC, hpdfY, hpdfC, hindep, haeIoc, hnnY, hnnC⟩
  have hprob0 : P.real {ω : ℝ × ℝ | ω.1 ≤ ω.2} = 0 := by
    have hzero : P {ω : ℝ × ℝ | ω.1 ≤ ω.2} = 0 := measure_eq_zero_iff_ae_notMem.mpr
      (haeIoc.mono fun _ ⟨h1, h2⟩ (hle : _ ≤ _) ↦
        by linarith [(Set.mem_Ioc.mp h1).1, (Set.mem_Ioc.mp h2).2])
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  have hnoPH : ¬ ∃ α > 0, HasProportionalHazards (P.map C) (P.map Y) α := fun ⟨_, _, hPH⟩ ↦ by
    have hmid := hPH.survivalFun_eq (3 / 2 : ℝ)
    rw [hlawC.map_eq, hlawY.map_eq, survivalFun_uniform_three_halves.1,
      survivalFun_uniform_three_halves.2, Real.one_rpow] at hmid
    exact zero_ne_one hmid
  exact ⟨instP, hpdfY, hpdfC, hindep, hnnY, hnnC, hprob0,
    (indepFun_min_indicator_iff_degenerate_or_proportional_hazardRate measurable_fst measurable_snd
      hindep hnnY hnnC).mpr (Or.inl hprob0),
    hnoPH, not_exists_proportional_hazardRate_of_not_hasPH hnnY hnnC hnoPH⟩
end SingleRightCensoringCharacterization

end Papers.arxiv_2608_05428
