module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fauss, H. Vincent Poor, and
   Abdelhak M. Zoubir, "The Nonparametric Kiefer--Weiss Problem", arXiv:2605.31465 (v1),
   https://arxiv.org/abs/2605.31465. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_31465.LimitedRandomness
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Nonparametric Kiefer–Weiss Problem: Bellman Equations and Optimal Budget Policy

This module formalizes the unlimited-randomness limit, the Bellman integral equations, piecewise
linearity and convexity of the optimal cost, and the optimal sample-budget policy of
Michael Fauss, H. Vincent Poor, and Abdelhak M. Zoubir, *The Nonparametric Kiefer–Weiss Problem*
(`arXiv:2605.31465v1`, Sections 4.2 & 5, Appendices F–H), verified under standard Lean axioms.

## Main declarations

* `tendsto_finiteRandStoppingCost_minimalStoppingCost`,
  `minimalStoppingCost_eq_iInf_finiteRandStoppingCost`: Lemma 4.5 (`\label{lm:rho_limit}`) limit
  `lim_{k → ∞} \rho_k(z, c) = \rho(z, c)`.
* `continuousOn_minimalStoppingCost_c`, `continuousOn_minimalStoppingCost_z`,
  `continuousOn_minimalStoppingCost`: joint continuity of `\rho(z, c)` on `[0, ∞) × [0, ∞)`.
* `unlimitedRandGain`, `supUnlimitedRandGain`, `exists_unlimitedRandGain_eq_supUnlimitedRandGain`,
  `minimalStoppingCost_bellman`, `minimalStoppingCost_eq_of_bellman`: Lemma 4.6
  (`\label{lm:integral_equation}`, `\label{eq:rho_bellman}`) Bellman integral equation and
  uniqueness.
* `concaveOn_minimalStoppingCost_c_Icc`, `minimalStoppingCost_linear_Icc`,
  `minimalStoppingCost_eq_of_mem_Icc`: Lemma 4.7 (`\label{lm:rho_properties}`) piecewise linearity
  on `[n, n + 1]`, proved directly by induction on `n` from Bellman Eq. (17) and convexity.
* `minimalStoppingCost_bellman_nat`, `minimalStoppingCost_nat_eq_of_bellman`: Corollary 4.8
  (`\label{eq:rho_bellman_discrete}`).
* `logStepLR`, `minimalStoppingCostLLR`, `minimalStoppingCostLLR_bellman`,
  `minimalStoppingCostLLR_eq_of_bellman`: Section 5 log-likelihood ratio formulation Eq. (21)
  (`\label{eq:rho_bellman_discrete_llr}`, `\label{eq:llr}`).
* `mStar`, `budgetStepState`, `budgetState`, `budgetStoppingPolicy`: optimal integer budget
  selector `\label{eq:m_opt}` and budget-tracking stopping rule `\label{eq:stopping_rule}`.

## Source correspondence

* Section 4.2 & Appendix F (`\label{lm:rho_limit}`, `\label{lm:integral_equation}`,
  `\label{eq:rho_bellman}`): `finiteRandStoppingCost_sub_minimalStoppingCost_le`,
  `tendsto_finiteRandStoppingCost_minimalStoppingCost`, `unlimitedRandGain`,
  `supUnlimitedRandGain`, `minimalStoppingCost_bellman`, `minimalStoppingCost_eq_of_bellman`.
* Section 4.2 (`\label{lm:rho_properties}`): `concaveOn_minimalStoppingCost_c_Icc`,
  `minimalStoppingCost_linear_Icc`, `minimalStoppingCost_eq_of_mem_Icc`. (Combined with
  `convexOn_minimalStoppingCost_c` and Lemma 4.1 analogues in `DecisionReduction.lean`.)
* Section 4.2 (`\label{eq:rho_bellman_discrete}`): `supUnlimitedRandGain_nat_eq`,
  `minimalStoppingCost_bellman_nat`, `minimalStoppingCost_nat_eq_of_bellman`.
* Section 5 (`\label{eq:rho_bellman_discrete_llr}`, `\label{eq:llr}`): `logStepLR`,
  `minimalStoppingCostLLR`, `ae_stepLR_pos_of_ac`, `minimalStoppingCostLLR_bellman`,
  `minimalStoppingCostLLR_eq_of_bellman`.
* Section 4.2 & Theorem 4.9 (`\label{eq:m_opt}`, `\label{eq:stopping_rule}`): `mStar`,
  `one_le_mStar`, `unlimitedRandGain_mStar_eq_supUnlimitedRandGain`, `measurable_mStar`,
  `budgetStepState`, `budgetState`, `budgetStoppingPolicy`,
  `shiftStoppingPolicy_budgetStoppingPolicy`.

## Formalization notes

Appendix G (`\label{apx:rho_properties}`) proves piecewise linearity of `\rho(z, \bullet)` by
introducing `\tilde{\rho}_k` and claiming `\tilde{\rho}_k(z, \bullet)` is piecewise linear on
`[n, n + 1]` for every `k` (`manuscript.tex:996-1020`), which is false for finite `k` because a
minimum of two distinct affine branches on `[n, n + 1]` can switch inside `(n, n + 1)`. We prove
the true statement (Lemma 4.7, `minimalStoppingCost_linear_Icc`) directly by induction on `n : ℕ`
from Bellman Eq. (17) and `convexOn_minimalStoppingCost_c`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_31465

/-! ### 1. Lemma 4.5 (`\label{lm:rho_limit}`) & Joint Continuity of `minimalStoppingCost` -/

section RhoLimitAndContinuity

variable {X : Type*} [MeasurableSpace X]

/-- Truncation gap bound `\rho_K(z, c) \le \rho(z, c) + c / K` for `z, c \ge 0` and `K \ge 1`. -/
theorem finiteRandStoppingCost_sub_minimalStoppingCost_le {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) {K : ℕ} (hK : 1 ≤ K) :
    finiteRandStoppingCost P₀ P₁ z c K ≤ minimalStoppingCost P₀ P₁ z c + c / (K : ℝ) := by
  rw [← sub_le_iff_le_add, minimalStoppingCost_def]
  refine le_csInf ((nonempty_feasibleStoppingPolicies hc).image _) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  have h1 := finiteRandStoppingCost_le_stoppingCost P₀ P₁ hz
    (truncateStoppingPolicy_mem_finiteRandStoppingPolicies hψ K)
  have h2 := (le_abs_self _).trans (stoppingCost_truncateStoppingPolicy_sub_le P₀ P₁ hz hc hψ hK)
  dsimp only at h1 ⊢; linarith

/-- Nonnegativity of the gap `\rho_k(z, c) - \rho(z, c)` for `z \ge 0`. -/
theorem finiteRandStoppingCost_sub_minimalStoppingCost_nonneg (P₀ P₁ : Measure X)
    {z : ℝ} (hz : 0 ≤ z) (c : ℝ) (k : ℕ) :
    0 ≤ finiteRandStoppingCost P₀ P₁ z c k - minimalStoppingCost P₀ P₁ z c :=
  sub_nonneg.mpr (minimalStoppingCost_le_finiteRandStoppingCost P₀ P₁ hz c k)

/-- Convergence `\rho_k(z, c) \to \rho(z, c)` pointwise as `k \to \infty` for `z, c \ge 0`. -/
theorem tendsto_finiteRandStoppingCost_minimalStoppingCost (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) :
    Tendsto (fun k ↦ finiteRandStoppingCost P₀ P₁ z c k) atTop
      (𝓝 (minimalStoppingCost P₀ P₁ z c)) := by
  have hupper : Tendsto (fun k : ℕ ↦ minimalStoppingCost P₀ P₁ z c + c / (k : ℝ)) atTop
      (𝓝 (minimalStoppingCost P₀ P₁ z c)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := minimalStoppingCost P₀ P₁ z c)).add
      ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun k ↦ minimalStoppingCost_le_finiteRandStoppingCost P₀ P₁ hz c k)
    ((eventually_ge_atTop 1).mono fun _ hk ↦
      finiteRandStoppingCost_sub_minimalStoppingCost_le hz hc hk)

/-- Infimum representation `\rho(z, c) = \inf_{k \ge 0} \rho_k(z, c)` for `z, c \ge 0`. -/
theorem minimalStoppingCost_eq_iInf_finiteRandStoppingCost (P₀ P₁ : Measure X)
    [IsProbabilityMeasure P₀] {z c : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) :
    minimalStoppingCost P₀ P₁ z c = ⨅ k : ℕ, finiteRandStoppingCost P₀ P₁ z c k :=
  tendsto_nhds_unique (tendsto_finiteRandStoppingCost_minimalStoppingCost P₀ P₁ hz hc)
    (tendsto_atTop_ciInf (antitone_finiteRandStoppingCost_k P₀ P₁ hz c)
      ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ finiteRandStoppingCost_nonneg P₀ P₁ hz c k⟩)

/-- Continuity of `c \mapsto \rho(z, c)` on `[0, \infty)` when `P₁ \ll P₀` and `z \ge 0`. -/
theorem continuousOn_minimalStoppingCost_c {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) :
    ContinuousOn (fun c ↦ minimalStoppingCost P₀ P₁ z c) (Set.Ici 0) := by
  refine Metric.continuousOn_iff.mpr fun c₀ hc₀ ε hε ↦ ?_
  let C : ℝ := c₀ + 1
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * C / ε)
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hCdiv : C / ((k + 1 : ℕ) : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hkpos]
    have hlt : 3 * C / ε < ((k + 1 : ℕ) : ℝ) := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
    linarith [(div_lt_iff₀ hε).mp hlt]
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuousOn_iff.mp
    (continuousOn_finiteRandStoppingCost_c hP k hz) c₀ hc₀ (ε / 3) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun c hc hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hcC : c ≤ C := by linarith [le_abs_self (c - c₀), min_le_right δ₀ 1]
  have hmid : |finiteRandStoppingCost P₀ P₁ z c (k + 1) -
      finiteRandStoppingCost P₀ P₁ z c₀ (k + 1)| < ε / 3 := by
    simpa [Real.dist_eq] using hcont c hc
      (by rw [Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_left _ _))
  have hgap_c := finiteRandStoppingCost_sub_minimalStoppingCost_le (P₀ := P₀) (P₁ := P₁)
    hz (Set.mem_Ici.mp hc) (Nat.succ_pos k)
  have hgap_c₀ := finiteRandStoppingCost_sub_minimalStoppingCost_le (P₀ := P₀) (P₁ := P₁)
    hz (Set.mem_Ici.mp hc₀) (Nat.succ_pos k)
  have hlo_c := minimalStoppingCost_le_finiteRandStoppingCost P₀ P₁ hz c (k + 1)
  have hlo_c₀ := minimalStoppingCost_le_finiteRandStoppingCost P₀ P₁ hz c₀ (k + 1)
  have hdiv_c := div_le_div_of_nonneg_right hcC hkpos.le
  have hdiv_c₀ := div_le_div_of_nonneg_right (show c₀ ≤ C by linarith) hkpos.le
  rw [abs_lt] at hmid ⊢; constructor <;> linarith

/-- Continuity of `z \mapsto \rho(z, c)` on `[0, \infty)` when `P₁ \ll P₀`. -/
theorem continuousOn_minimalStoppingCost_z {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (c : ℝ) :
    ContinuousOn (fun z ↦ minimalStoppingCost P₀ P₁ z c) (Set.Ici 0) :=
  Metric.continuousOn_iff.mpr fun z hz ε hε ↦ ⟨ε, hε, fun _ hw hzw ↦ by
    rw [Real.dist_eq] at hzw ⊢; exact (abs_minimalStoppingCost_sub_le hP hw hz c).trans_lt hzw⟩

/-- Joint continuity of `(z, c) \mapsto \rho(z, c)` on `[0, \infty) \times [0, \infty)` when
`P₁ \ll P₀`. -/
theorem continuousOn_minimalStoppingCost {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ minimalStoppingCost P₀ P₁ p.1 p.2)
      (Set.Ici 0 ×ˢ Set.Ici 0) := by
  refine Metric.continuousOn_iff.mpr fun p₀ hp₀ ε hε ↦ ?_
  obtain ⟨δc, hδc, hcont_c⟩ := Metric.continuousOn_iff.mp
    (continuousOn_minimalStoppingCost_c hP hp₀.1) p₀.2 hp₀.2 (ε / 2) (half_pos hε)
  refine ⟨min (ε / 2) δc, lt_min (half_pos hε) hδc, fun p hp hdist ↦ ?_⟩
  have hz : |minimalStoppingCost P₀ P₁ p.1 p.2 - minimalStoppingCost P₀ P₁ p₀.1 p.2| < ε / 2 :=
    (abs_minimalStoppingCost_sub_le hP hp.1 hp₀.1 p.2).trans_lt (by
      rw [← Real.dist_eq]
      exact (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _)))
  have hc : |minimalStoppingCost P₀ P₁ p₀.1 p.2 - minimalStoppingCost P₀ P₁ p₀.1 p₀.2| <
      ε / 2 := by
    simpa only [Real.dist_eq] using hcont_c p.2 hp.2
      ((le_max_right (dist p.1 p₀.1) _).trans_lt (hdist.trans_le (min_le_right _ _)))
  rw [Real.dist_eq]
  exact (abs_sub_le _ (minimalStoppingCost P₀ P₁ p₀.1 p.2) _).trans_lt
    (by linarith [add_lt_add hz hc])

/-- Measurability of `x₀ \mapsto \rho(z \cdot \mathrm{stepLR}(x₀), d)` for `z \ge 0` under
`P₁ \ll P₀`. -/
@[fun_prop]
theorem measurable_minimalStoppingCost_stepLR {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) (d : ℝ) :
    Measurable (fun x₀ ↦ minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d) :=
  ((continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_minimalStoppingCost_z hP d)).measurable).comp
    ((measurable_const.mul (measurable_stepLR P₀ P₁)).subtype_mk :
      Measurable fun x₀ : X ↦ (⟨z * stepLR P₀ P₁ x₀,
        mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)⟩ : Set.Ici (0 : ℝ)))

/-- `P₀`-integrability of `x₀ \mapsto \rho(z \cdot \mathrm{stepLR}(x₀), d)` for `z \ge 0` under
`P₁ \ll P₀`. -/
theorem integrable_minimalStoppingCost_stepLR {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) (d : ℝ) :
    Integrable (fun x₀ ↦ minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d) P₀ :=
  Integrable.of_mem_Icc 0 1 (measurable_minimalStoppingCost_stepLR hP hz d).aemeasurable
    (Eventually.of_forall fun x₀ ↦
      ⟨minimalStoppingCost_nonneg P₀ P₁ (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) d,
        minimalStoppingCost_le_one P₀ P₁ (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) d⟩)

private lemma measurable_finiteRandStoppingCost_stepLR {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z)
    (d : ℝ) (k : ℕ) :
    Measurable (fun x₀ ↦ finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d k) :=
  ((continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_finiteRandStoppingCost_z hP d k)).measurable).comp
    ((measurable_const.mul (measurable_stepLR P₀ P₁)).subtype_mk :
      Measurable fun x₀ : X ↦ (⟨z * stepLR P₀ P₁ x₀,
        mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)⟩ : Set.Ici (0 : ℝ)))

private lemma integrable_finiteRandStoppingCost_stepLR {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z)
    (d : ℝ) (k : ℕ) :
    Integrable (fun x₀ ↦ finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d k) P₀ :=
  Integrable.of_mem_Icc 0 1 (measurable_finiteRandStoppingCost_stepLR hP hz d k).aemeasurable
    (Eventually.of_forall fun x₀ ↦ ⟨finiteRandStoppingCost_nonneg P₀ P₁
      (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) d k,
      finiteRandStoppingCost_le_one P₀ P₁ (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) d k⟩)

private lemma integral_minimalStoppingCost_stepLR_le_kwCap {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z)
    (d : ℝ) :
    ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) d ∂P₀ ≤ kwCap z :=
  (integral_mono (integrable_minimalStoppingCost_stepLR hP hz d)
    (Integrable.of_mem_Icc 0 1 (measurable_kwCap.comp
      (measurable_const.mul (measurable_stepLR P₀ P₁))).aemeasurable
      (Eventually.of_forall fun x₀ ↦ ⟨kwCap_nonneg (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)),
        kwCap_le_one _⟩))
    fun x₀ ↦ minimalStoppingCost_le_kwCap hP (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) d).trans
    (kwCap_expectation_le P₀ (integrable_stepLR P₀ P₁) (stepLR_nonneg P₀ P₁)
      (integral_stepLR_eq_one hP).le hz)

end RhoLimitAndContinuity

/-! ### 2. Unlimited Randomization Gain & Lemma 4.6 (`\label{lm:integral_equation}`) -/

section UnlimitedRandGainAndBellman

variable {X : Type*} [MeasurableSpace X]

/-- Unlimited-randomization gain
`r(z, b) = (g(z) - \mathbb{E}_0[\rho(z \cdot \mathrm{stepLR}(X_0), b - 1)]) / b`. -/
noncomputable def unlimitedRandGain (P₀ P₁ : Measure X) (z b : ℝ) : ℝ :=
  (kwCap z - ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀) / b

/-- Definitional unfolding of `unlimitedRandGain`. -/
theorem unlimitedRandGain_def (P₀ P₁ : Measure X) (z : ℝ) :
    unlimitedRandGain P₀ P₁ z = fun b ↦
      (kwCap z - ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀) / b := by
  rfl

/-- Pointwise evaluation of `unlimitedRandGain`. -/
@[simp, grind =]
theorem unlimitedRandGain_apply (P₀ P₁ : Measure X) (z b : ℝ) :
    unlimitedRandGain P₀ P₁ z b =
      (kwCap z - ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀) / b := by
  rfl

/-- Nonnegativity `0 \le r(z, b)` for `z, b \ge 0` under `P₁ \ll P₀`. -/
theorem unlimitedRandGain_nonneg {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z b : ℝ} (hz : 0 ≤ z) (hb : 0 ≤ b) :
    0 ≤ unlimitedRandGain P₀ P₁ z b := by
  rw [unlimitedRandGain_apply]
  exact div_nonneg (sub_nonneg.mpr
    (integral_minimalStoppingCost_stepLR_le_kwCap hP hz (b - 1))) hb

/-- Upper bound `r(z, b) \le g(z) / b` for `z \ge 0` and `b > 0`. -/
theorem unlimitedRandGain_le_div (P₀ P₁ : Measure X) {z b : ℝ} (hz : 0 ≤ z) (hb : 0 < b) :
    unlimitedRandGain P₀ P₁ z b ≤ kwCap z / b := by
  rw [unlimitedRandGain_apply]
  exact div_le_div_of_nonneg_right (sub_le_self _ (integral_nonneg fun x₀ ↦
    minimalStoppingCost_nonneg P₀ P₁ (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) (b - 1))) hb.le

/-- Upper bound `r(z, b) \le 1 / b` for `z \ge 0` and `b > 0`. -/
theorem unlimitedRandGain_le_inv (P₀ P₁ : Measure X) {z b : ℝ} (hz : 0 ≤ z) (hb : 0 < b) :
    unlimitedRandGain P₀ P₁ z b ≤ 1 / b :=
  (unlimitedRandGain_le_div P₀ P₁ hz hb).trans (div_le_div_of_nonneg_right (kwCap_le_one z) hb.le)

/-- Upper bound `r(z, b) \le 1` for `z \ge 0` and `b \ge 1`. -/
theorem unlimitedRandGain_le_one (P₀ P₁ : Measure X) {z b : ℝ} (hz : 0 ≤ z) (hb : 1 ≤ b) :
    unlimitedRandGain P₀ P₁ z b ≤ 1 :=
  (unlimitedRandGain_le_inv P₀ P₁ hz (zero_lt_one.trans_le hb)).trans (div_le_self zero_le_one hb)

/-- Cancellation identity `g(z) - b r(z, b) = \mathbb{E}_0[\rho(z \cdot \mathrm{stepLR}, b - 1)]`
for `b \ne 0`. -/
theorem unlimitedRandGain_self (P₀ P₁ : Measure X) (z : ℝ) {b : ℝ} (hb : b ≠ 0) :
    kwCap z - b * unlimitedRandGain P₀ P₁ z b =
      ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀ := by
  rw [unlimitedRandGain_apply, mul_div_cancel₀ _ hb]; ring

/-- Decay at infinity: `r(z, b) \to 0` as `b \to \infty` for `z \ge 0` under `P₁ \ll P₀`. -/
theorem tendsto_unlimitedRandGain_atTop {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun b ↦ unlimitedRandGain P₀ P₁ z b) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hb ↦
      unlimitedRandGain_nonneg hP hz (zero_le_one.trans hb))
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hb ↦
      unlimitedRandGain_le_inv P₀ P₁ hz (zero_lt_one.trans_le hb))

/-- Continuity of `z \mapsto r(z, b)` on `[0, \infty)` under `P₁ \ll P₀`. -/
theorem continuousOn_unlimitedRandGain_z {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (b : ℝ) :
    ContinuousOn (fun z ↦ unlimitedRandGain P₀ P₁ z b) (Set.Ici 0) := by
  let I : ℝ → ℝ := fun w ↦ ∫ x₀, minimalStoppingCost P₀ P₁ (w * stepLR P₀ P₁ x₀) (b - 1) ∂P₀
  have hint_lip : ∀ {z₁ z₂ : ℝ}, 0 ≤ z₁ → 0 ≤ z₂ → |I z₁ - I z₂| ≤ |z₁ - z₂| := by
    intro z₁ z₂ hz₁ hz₂
    have hi₁ := integrable_minimalStoppingCost_stepLR hP hz₁ (b - 1)
    have hi₂ := integrable_minimalStoppingCost_stepLR hP hz₂ (b - 1)
    dsimp only [I]; rw [← integral_sub hi₁ hi₂]
    refine abs_integral_le_integral_abs.trans ((integral_mono (hi₁.sub hi₂).abs
      ((integrable_stepLR P₀ P₁).const_mul |z₁ - z₂|) fun x₀ ↦
      (abs_minimalStoppingCost_sub_le hP (mul_nonneg hz₁ (stepLR_nonneg P₀ P₁ x₀))
        (mul_nonneg hz₂ (stepLR_nonneg P₀ P₁ x₀)) (b - 1)).trans_eq
        (by rw [← sub_mul, abs_mul, abs_of_nonneg (stepLR_nonneg P₀ P₁ x₀)])).trans_eq
      (by rw [integral_const_mul, integral_stepLR_eq_one hP, mul_one]))
  refine Metric.continuousOn_iff.mpr fun z₀ hz₀ ε hε ↦ ?_
  by_cases hb0 : b = 0
  · exact ⟨1, zero_lt_one, fun z _ _ ↦ by simp [unlimitedRandGain_apply, hb0, hε]⟩
  · refine ⟨ε * |b| / 2, by positivity, fun z hz hzz₀ ↦ ?_⟩
    rw [Real.dist_eq] at hzz₀ ⊢; rw [unlimitedRandGain_apply, unlimitedRandGain_apply, ← sub_div,
      abs_div, div_lt_iff₀ (abs_pos.mpr hb0)]
    have h1 := abs_kwCap_sub_kwCap_le z z₀; have h2 := hint_lip hz hz₀
    have h3 : |(kwCap z - I z) - (kwCap z₀ - I z₀)| ≤ |kwCap z - kwCap z₀| + |I z - I z₀| := by
      rw [show (kwCap z - I z) - (kwCap z₀ - I z₀) = (kwCap z - kwCap z₀) - (I z - I z₀) by ring]
      exact abs_sub _ _
    linarith

/-- Continuity of `b \mapsto r(z, b)` on `[1, \infty)` under `P₁ \ll P₀` and `z \ge 0`. -/
theorem continuousOn_unlimitedRandGain_b {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) :
    ContinuousOn (fun b ↦ unlimitedRandGain P₀ P₁ z b) (Set.Ici 1) := by
  have hcont_int : ContinuousOn (fun b ↦
      ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀) (Set.Ici 1) := by
    refine fun b₀ hb₀ ↦ tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun b ↦
        (measurable_minimalStoppingCost_stepLR hP hz (b - 1)).aestronglyMeasurable)
      (Eventually.of_forall fun b ↦ Eventually.of_forall fun x₀ ↦ by
        have hw := mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)
        rw [Real.norm_of_nonneg (minimalStoppingCost_nonneg P₀ P₁ hw (b - 1))]
        exact minimalStoppingCost_le_one P₀ P₁ hw (b - 1))
      (integrable_const 1) (Eventually.of_forall fun x₀ ↦
        ((continuousOn_minimalStoppingCost_c hP (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀))).comp
          (continuous_sub_right (1 : ℝ)).continuousOn
          fun _ hb ↦ sub_nonneg.mpr hb).continuousWithinAt hb₀)
  exact ((continuousOn_const.sub hcont_int).div continuousOn_id
    fun b hb ↦ (zero_lt_one.trans_le hb).ne').congr fun b _ ↦
      (unlimitedRandGain_apply P₀ P₁ z b).symm

/-- Supremum unlimited-randomization gain `\sup_{b \ge a} r(z, b)` over `b \in [a, \infty)`. -/
noncomputable def supUnlimitedRandGain (P₀ P₁ : Measure X) (z a : ℝ) : ℝ :=
  ⨆ b ∈ Set.Ici a, unlimitedRandGain P₀ P₁ z b

/-- Definitional unfolding of `supUnlimitedRandGain`. -/
theorem supUnlimitedRandGain_def (P₀ P₁ : Measure X) (z a : ℝ) :
    supUnlimitedRandGain P₀ P₁ z a = ⨆ b ∈ Set.Ici a, unlimitedRandGain P₀ P₁ z b := by rfl

/-- Every `b \ge a \ge 1` gives `r(z, b) \le \sup_{b' \ge a} r(z, b')`. -/
theorem unlimitedRandGain_le_supUnlimitedRandGain (P₀ P₁ : Measure X) {z a b : ℝ} (hz : 0 ≤ z)
    (ha : 1 ≤ a) (hb : b ∈ Set.Ici a) :
    unlimitedRandGain P₀ P₁ z b ≤ supUnlimitedRandGain P₀ P₁ z a := by
  rw [supUnlimitedRandGain_def]
  have hbdd : BddAbove
      (Set.range fun b' : ℝ ↦ ⨆ (_ : b' ∈ Set.Ici a), unlimitedRandGain P₀ P₁ z b') :=
    ⟨1, fun _ ⟨_, h⟩ ↦ h ▸
      Real.iSup_le (fun hb' ↦ unlimitedRandGain_le_one P₀ P₁ hz (ha.trans hb')) zero_le_one⟩
  exact (by rw [ciSup_pos hb] : unlimitedRandGain P₀ P₁ z b ≤ _).trans (le_ciSup hbdd b)

/-- Nonnegativity `0 \le \sup_{b \ge a} r(z, b)` for `z \ge 0`, `a \ge 1` under `P₁ \ll P₀`. -/
theorem supUnlimitedRandGain_nonneg {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a) :
    0 ≤ supUnlimitedRandGain P₀ P₁ z a :=
  (unlimitedRandGain_nonneg hP hz (zero_le_one.trans ha)).trans
    (unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz ha (Set.mem_Ici.mpr le_rfl))

/-- Upper bound principle for `supUnlimitedRandGain P₀ P₁ z a`. -/
theorem supUnlimitedRandGain_le (P₀ P₁ : Measure X) (z a : ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ b ∈ Set.Ici a, unlimitedRandGain P₀ P₁ z b ≤ B) :
    supUnlimitedRandGain P₀ P₁ z a ≤ B := by
  rw [supUnlimitedRandGain_def]
  exact Real.iSup_le (fun b ↦ Real.iSup_le (fun hb ↦ hB b hb) hB0) hB0

/-- Upper bound `supUnlimitedRandGain P₀ P₁ z a \le 1` for `z \ge 0` and `a \ge 1`. -/
theorem supUnlimitedRandGain_le_one (P₀ P₁ : Measure X) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a) :
    supUnlimitedRandGain P₀ P₁ z a ≤ 1 :=
  supUnlimitedRandGain_le P₀ P₁ z a zero_le_one fun _ hb ↦
    unlimitedRandGain_le_one P₀ P₁ hz (ha.trans hb)

/-- Antitonicity of `a \mapsto \sup_{b \ge a} r(z, b)` on `[1, \infty)`. -/
theorem antitoneOn_supUnlimitedRandGain {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) :
    AntitoneOn (fun a ↦ supUnlimitedRandGain P₀ P₁ z a) (Set.Ici 1) := fun _ ha₁ _ _ hle ↦
  supUnlimitedRandGain_le P₀ P₁ z _ (supUnlimitedRandGain_nonneg hP hz ha₁) fun _ hb ↦
    unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz ha₁
      (Set.mem_Ici.mpr (hle.trans (Set.mem_Ici.mp hb)))

/-- Nonnegativity `0 \le r(z, b) - r_k(z, b)` for `z \ge 0` and `b \ge 1`. -/
theorem unlimitedRandGain_sub_randGain_nonneg {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z b : ℝ} (hz : 0 ≤ z) (hb : 1 ≤ b) (k : ℕ) :
    0 ≤ unlimitedRandGain P₀ P₁ z b - randGain P₀ P₁ k z b := by
  rw [unlimitedRandGain_apply, randGain_apply, ← sub_div]
  refine div_nonneg (sub_nonneg.mpr ?_) (zero_le_one.trans hb)
  have hint := integral_mono (integrable_minimalStoppingCost_stepLR hP hz (b - 1))
    (integrable_finiteRandStoppingCost_stepLR hP hz (b - 1) k) fun x₀ ↦
      minimalStoppingCost_le_finiteRandStoppingCost P₀ P₁
        (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) (b - 1) k
  linarith

/-- Uniform convergence bound `r(z, b) - r_k(z, b) \le 1 / k` for `z \ge 0`, `b \ge 1`, and
`k \ge 1`. -/
theorem unlimitedRandGain_sub_randGain_le {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z b : ℝ} (hz : 0 ≤ z) (hb : 1 ≤ b)
    {k : ℕ} (hk : 1 ≤ k) :
    unlimitedRandGain P₀ P₁ z b - randGain P₀ P₁ k z b ≤ (1 : ℝ) / (k : ℝ) := by
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hi₁ := integrable_finiteRandStoppingCost_stepLR hP hz (b - 1) k
  have hi₂ := integrable_minimalStoppingCost_stepLR hP hz (b - 1)
  have hint : ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) k ∂P₀ -
      ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀ ≤ (b - 1) / (k : ℝ) := by
    rw [← integral_sub hi₁ hi₂]
    refine (integral_mono (hi₁.sub hi₂) (integrable_const ((b - 1) / (k : ℝ))) fun x₀ ↦ ?_
      ).trans_eq (by simp)
    have hpt := finiteRandStoppingCost_sub_minimalStoppingCost_le (P₀ := P₀) (P₁ := P₁)
      (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) (sub_nonneg.mpr hb) hk
    dsimp only [Pi.sub_apply]; linarith
  have hdiff : unlimitedRandGain P₀ P₁ z b - randGain P₀ P₁ k z b =
      (∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) k ∂P₀ -
        ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀) / b := by
    rw [unlimitedRandGain_apply, randGain_apply]; ring
  rw [hdiff]
  calc (∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) k ∂P₀ -
          ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀) / b
      ≤ ((b - 1) / (k : ℝ)) / b := div_le_div_of_nonneg_right hint hbpos.le
    _ = ((b - 1) / b) * ((1 : ℝ) / (k : ℝ)) := by ring
    _ ≤ 1 * ((1 : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right ((div_le_one hbpos).mpr (by linarith)) (by positivity)
    _ = (1 : ℝ) / (k : ℝ) := one_mul _

/-- Monotonicity `supRandGain k \le supUnlimitedRandGain` for `z \ge 0` and `a \ge 1`. -/
theorem supRandGain_le_supUnlimitedRandGain {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (k : ℕ) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a) :
    supRandGain P₀ P₁ k z a ≤ supUnlimitedRandGain P₀ P₁ z a :=
  supRandGain_le P₀ P₁ k z a (supUnlimitedRandGain_nonneg hP hz ha) fun b hb ↦ by
    linarith [unlimitedRandGain_sub_randGain_nonneg hP hz (ha.trans hb) k,
      unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz ha hb]

/-- Uniform supremum-gain convergence bound `\sup_{b \ge a} r(z, b) - \sup_{b \ge a} r_k(z, b) \le
1 / k` for `z \ge 0`, `a \ge 1`, and `k \ge 1`. -/
theorem supUnlimitedRandGain_sub_supRandGain_le {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a)
    {k : ℕ} (hk : 1 ≤ k) :
    supUnlimitedRandGain P₀ P₁ z a - supRandGain P₀ P₁ k z a ≤ (1 : ℝ) / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  rw [sub_le_iff_le_add']
  refine supUnlimitedRandGain_le P₀ P₁ z a
    (add_nonneg (supRandGain_nonneg hP hz ha k) (by positivity)) fun b hb ↦ ?_
  linarith [unlimitedRandGain_sub_randGain_le hP hz (ha.trans hb) hk,
    randGain_le_supRandGain P₀ P₁ hz ha hb k]

/-- Convergence `\sup_{b \ge a} r_k(z, b) \to \sup_{b \ge a} r(z, b)` as `k \to \infty` for
`z \ge 0` and `a \ge 1`. -/
theorem tendsto_supRandGain_supUnlimitedRandGain {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z a : ℝ} (hz : 0 ≤ z) (ha : 1 ≤ a) :
    Tendsto (fun k ↦ supRandGain P₀ P₁ k z a) atTop (𝓝 (supUnlimitedRandGain P₀ P₁ z a)) := by
  have hlo : Tendsto (fun k : ℕ ↦ supUnlimitedRandGain P₀ P₁ z a - (1 : ℝ) / (k : ℝ)) atTop
      (𝓝 (supUnlimitedRandGain P₀ P₁ z a)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := supUnlimitedRandGain P₀ P₁ z a)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun _ hk ↦ by
      linarith [supUnlimitedRandGain_sub_supRandGain_le hP hz ha hk])
    (Eventually.of_forall fun k ↦ supRandGain_le_supUnlimitedRandGain hP k hz ha)

/-- Attainment of the supremum in `\sup_{b \ge a} r(z, b)` for `z \ge 0` and `a \ge 1`. -/
theorem exists_unlimitedRandGain_eq_supUnlimitedRandGain {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z a : ℝ} (hz : 0 ≤ z)
    (ha : 1 ≤ a) :
    ∃ bStar ∈ Set.Ici a, unlimitedRandGain P₀ P₁ z bStar = supUnlimitedRandGain P₀ P₁ z a := by
  let S := supUnlimitedRandGain P₀ P₁ z a
  rcases eq_or_lt_of_le (supUnlimitedRandGain_nonneg hP hz ha) with hS0 | hSpos
  · exact ⟨a, Set.mem_Ici.mpr le_rfl, le_antisymm
      (unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz ha (Set.mem_Ici.mpr le_rfl))
      (hS0 ▸ unlimitedRandGain_nonneg hP hz (zero_le_one.trans ha))⟩
  · have hb_half : ∃ b₁ ∈ Set.Ici a, S / 2 < unlimitedRandGain P₀ P₁ z b₁ := by
      by_contra hnone; push Not at hnone
      linarith [supUnlimitedRandGain_le P₀ P₁ z a (half_pos hSpos).le hnone]
    obtain ⟨b₁, hb₁_mem, hb₁⟩ := hb_half
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      ((tendsto_unlimitedRandGain_atTop hP hz).eventually (Iio_mem_nhds (half_pos hSpos)))
    let M := max M₀ (max a b₁)
    have haM : a ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hb₁M : b₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨bStar, hbStar_mem, hbStar_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, haM⟩
      ((continuousOn_unlimitedRandGain_b hP hz).mono fun b hb ↦ ha.trans hb.1)
    refine ⟨bStar, hbStar_mem.1, le_antisymm
      (unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz ha hbStar_mem.1)
      (supUnlimitedRandGain_le P₀ P₁ z a ((unlimitedRandGain_nonneg hP hz
        (zero_le_one.trans ha)).trans (hbStar_max ⟨le_rfl, haM⟩)) fun b hb ↦ ?_)⟩
    by_cases hbM : b ≤ M
    · exact hbStar_max ⟨hb, hbM⟩
    · dsimp only [S] at hb₁
      have h2 : unlimitedRandGain P₀ P₁ z b₁ ≤ unlimitedRandGain P₀ P₁ z bStar :=
        hbStar_max ⟨hb₁_mem, hb₁M⟩
      linarith [hM₀ b ((le_max_left _ _).trans (lt_of_not_ge hbM).le), h2]

/-- Bellman cost form `\rho(z, c) = g(z) - c \sup_{b \ge \max\{1, c\}} r(z, b)` for `z, c \ge 0`.
-/
theorem minimalStoppingCost_eq_sub_mul_supUnlimitedRandGain {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z)
    (hc : 0 ≤ c) :
    minimalStoppingCost P₀ P₁ z c = kwCap z - c * supUnlimitedRandGain P₀ P₁ z (max 1 c) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [minimalStoppingCost_zero_right]
  · have hlim_lhs : Tendsto (fun k : ℕ ↦ finiteRandStoppingCost P₀ P₁ z c (k + 1)) atTop
        (𝓝 (minimalStoppingCost P₀ P₁ z c)) :=
      (tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_finiteRandStoppingCost_minimalStoppingCost P₀ P₁ hz hc)
    by_cases hc1 : c < 1
    · have hlim_rhs : Tendsto (fun k : ℕ ↦ kwCap z - c * supRandGain P₀ P₁ k z 1) atTop
          (𝓝 (kwCap z - c * supUnlimitedRandGain P₀ P₁ z 1)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul
          (tendsto_supRandGain_supUnlimitedRandGain hP hz le_rfl))
      rw [max_eq_left hc1.le]
      exact tendsto_nhds_unique ((show (fun k : ℕ ↦ finiteRandStoppingCost P₀ P₁ z c (k + 1)) =
          fun k : ℕ ↦ kwCap z - c * supRandGain P₀ P₁ k z 1 from
        funext fun k ↦ finiteRandStoppingCost_succ_lt_one hP hz hc hc1 k) ▸ hlim_lhs) hlim_rhs
    · have hc_ge1 : 1 ≤ c := le_of_not_gt hc1
      have hlim_int : Tendsto (fun k : ℕ ↦
          ∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) (k + 1) ∂P₀)
          atTop (𝓝 (∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) ∂P₀)) :=
        tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun k ↦ (measurable_finiteRandStoppingCost_stepLR hP hz (c - 1)
            (k + 1)).aestronglyMeasurable)
          (integrable_const 1) (fun k ↦ Eventually.of_forall fun x₀ ↦ by
            have hw := mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)
            rw [Real.norm_of_nonneg (finiteRandStoppingCost_nonneg P₀ P₁ hw (c - 1) (k + 1))]
            exact finiteRandStoppingCost_le_one P₀ P₁ hw (c - 1) (k + 1))
          (Eventually.of_forall fun x₀ ↦ (tendsto_add_atTop_iff_nat 1).mpr
            (tendsto_finiteRandStoppingCost_minimalStoppingCost P₀ P₁
              (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) (sub_nonneg.mpr hc_ge1)))
      have hlim_rhs := hlim_int.min ((tendsto_const_nhds (x := kwCap z)).sub
        ((tendsto_const_nhds (x := c)).mul
          (tendsto_supRandGain_supUnlimitedRandGain hP hz hc_ge1)))
      have hmin := tendsto_nhds_unique ((show (fun k : ℕ ↦
          finiteRandStoppingCost P₀ P₁ z c (k + 1)) = fun k : ℕ ↦
          min (∫ x₀, finiteRandStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) (k + 1) ∂P₀)
            (kwCap z - c * supRandGain P₀ P₁ k z c) from
        funext fun k ↦ finiteRandStoppingCost_succ_one_le hP hz hc_ge1 k) ▸ hlim_lhs) hlim_rhs
      have hself : kwCap z - c * supUnlimitedRandGain P₀ P₁ z c ≤
          ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (c - 1) ∂P₀ := by
        rw [← unlimitedRandGain_self P₀ P₁ z hc_pos.ne']
        exact sub_le_sub_left (mul_le_mul_of_nonneg_left
          (unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz hc_ge1 (Set.mem_Ici.mpr le_rfl))
          hc_pos.le) _
      rw [max_eq_right hc_ge1, hmin, min_eq_right hself]

/-- Bellman integral equation `(g(z) - \rho(z, c)) / c = \sup_{b \ge \max\{1, c\}} r(z, b)`
for `z \ge 0` and `c > 0`. -/
theorem minimalStoppingCost_bellman {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z c : ℝ} (hz : 0 ≤ z) (hc : 0 < c) :
    (kwCap z - minimalStoppingCost P₀ P₁ z c) / c = supUnlimitedRandGain P₀ P₁ z (max 1 c) := by
  rw [minimalStoppingCost_eq_sub_mul_supUnlimitedRandGain hP hz hc.le]
  field_simp [hc.ne']; ring

private lemma iSup_dom_nonneg {ι : Type*} {s : Set ι} {val : ι → ℝ} {f : ι → ℝ}
    (hlo : ∀ j ∈ s, 1 ≤ val j ∧ -(1 / val j) ≤ f j) (hhi : ∀ j ∈ s, f j ≤ 1)
    (hlarge : ∀ M : ℝ, ∃ j ∈ s, M ≤ val j) : 0 ≤ ⨆ j ∈ s, f j := by
  have hbdd : BddAbove (Set.range fun j : ι ↦ ⨆ (_ : j ∈ s), f j) :=
    ⟨1, fun _ ⟨_, hj⟩ ↦ hj ▸ Real.iSup_le (fun h ↦ hhi _ h) zero_le_one⟩
  by_contra hlt
  let ε : ℝ := -(⨆ j ∈ s, f j)
  have hε : 0 < ε := neg_pos.mpr (lt_of_not_ge hlt)
  obtain ⟨j, hj, hj_large⟩ := hlarge (2 / ε)
  have hj_pos : 0 < val j := zero_lt_one.trans_le (hlo j hj).1
  have hinv : 1 / val j ≤ ε / 2 := by
    rw [div_le_div_iff₀ hj_pos zero_lt_two, one_mul]; linarith [(div_le_iff₀ hε).mp hj_large]
  have h2 : f j ≤ ⨆ j' ∈ s, f j' := (by rw [ciSup_pos hj] : f j ≤ _).trans (le_ciSup hbdd j)
  linarith [(hlo j hj).2]

private lemma abs_iSup_dom_sub_le {ι : Type*} {s : Set ι} {val f₁ f₂ : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hlo₁ : ∀ j ∈ s, 1 ≤ val j ∧ -(1 / val j) ≤ f₁ j)
    (hhi₁ : ∀ j ∈ s, f₁ j ≤ 1) (hlo₂ : ∀ j ∈ s, 1 ≤ val j ∧ -(1 / val j) ≤ f₂ j)
    (hhi₂ : ∀ j ∈ s, f₂ j ≤ 1) (hlarge : ∀ R : ℝ, ∃ j ∈ s, R ≤ val j)
    (hdiff : ∀ j ∈ s, |f₁ j - f₂ j| ≤ M) :
    |(⨆ j ∈ s, f₁ j) - (⨆ j ∈ s, f₂ j)| ≤ M := by
  let S₁ := ⨆ j ∈ s, f₁ j; let S₂ := ⨆ j ∈ s, f₂ j
  have hS₁ : 0 ≤ S₁ := iSup_dom_nonneg hlo₁ hhi₁ hlarge
  have hS₂ : 0 ≤ S₂ := iSup_dom_nonneg hlo₂ hhi₂ hlarge
  have hbdd₁ : BddAbove (Set.range fun j : ι ↦ ⨆ (_ : j ∈ s), f₁ j) :=
    ⟨1, fun _ ⟨_, hj⟩ ↦ hj ▸ Real.iSup_le (fun h ↦ hhi₁ _ h) zero_le_one⟩
  have hbdd₂ : BddAbove (Set.range fun j : ι ↦ ⨆ (_ : j ∈ s), f₂ j) :=
    ⟨1, fun _ ⟨_, hj⟩ ↦ hj ▸ Real.iSup_le (fun h ↦ hhi₂ _ h) zero_le_one⟩
  have h12 : S₁ ≤ S₂ + M := Real.iSup_le (fun j ↦ Real.iSup_le (fun hj ↦ by
    have hfb := (by rw [ciSup_pos hj] : f₂ j ≤ _).trans (le_ciSup hbdd₂ j)
    linarith [(le_abs_self _).trans (hdiff j hj)]) (add_nonneg hS₂ hM)) (add_nonneg hS₂ hM)
  have h21 : S₂ ≤ S₁ + M := Real.iSup_le (fun j ↦ Real.iSup_le (fun hj ↦ by
    have hfb := (by rw [ciSup_pos hj] : f₁ j ≤ _).trans (le_ciSup hbdd₁ j)
    linarith [(neg_le_abs _).trans (hdiff j hj)]) (add_nonneg hS₁ hM)) (add_nonneg hS₁ hM)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma bellman_eq_of_contraction {α ι : Type*} {P₀ : Measure X} [IsProbabilityMeasure P₀]
    (S : α → Prop) (step : α → X → α) (hstep_inv : ∀ u, S u → ∀ x₀, S (step u x₀))
    (cap : α → ℝ) (hcap : ∀ u, S u → cap u ∈ Set.Icc (0 : ℝ) 1)
    (D : ι → Prop) (val : ι → ℝ) (pre : ι → ι) (dom : ι → Set ι)
    (hD_nonneg : ∀ i, D i → 0 ≤ val i)
    (hdom_pre : ∀ i, D i → 0 < val i → ∀ j ∈ dom i, D (pre j) ∧ 1 ≤ val j ∧
      val (pre j) = val j - 1)
    (hdom_large : ∀ i, D i → 0 < val i → ∀ R : ℝ, ∃ j ∈ dom i, R ≤ val j)
    (G₁ G₂ : α → ι → ℝ)
    (hG₁_int : ∀ u, S u → ∀ j, D j → Integrable (fun x₀ ↦ G₁ (step u x₀) j) P₀)
    (hG₂_int : ∀ u, S u → ∀ j, D j → Integrable (fun x₀ ↦ G₂ (step u x₀) j) P₀)
    (hG₁_icc : ∀ u, S u → ∀ j, D j → G₁ u j ∈ Set.Icc (0 : ℝ) 1)
    (hG₂_icc : ∀ u, S u → ∀ j, D j → G₂ u j ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ u, S u → ∀ i, D i → val i = 0 → G₁ u i = G₂ u i)
    (hbell₁ : ∀ u, S u → ∀ i, D i → 0 < val i →
      (cap u - G₁ u i) / val i =
        ⨆ j ∈ dom i, (cap u - ∫ x₀, G₁ (step u x₀) (pre j) ∂P₀) / val j)
    (hbell₂ : ∀ u, S u → ∀ i, D i → 0 < val i →
      (cap u - G₂ u i) / val i =
        ⨆ j ∈ dom i, (cap u - ∫ x₀, G₂ (step u x₀) (pre j) ∂P₀) / val j) :
    ∀ u, S u → ∀ i, D i → G₁ u i = G₂ u i := by
  have hstep_gen : ∀ (K : ℕ),
      (∀ u, S u → ∀ i, D i → |G₁ u i - G₂ u i| ≤
        if K = 0 then 1 else min 1 (val i / (K : ℝ))) →
      ∀ u, S u → ∀ i, D i → |G₁ u i - G₂ u i| ≤ min 1 (val i / ((K + 1 : ℕ) : ℝ)) := by
    intro K hK u hu i hi
    refine le_min ?_ ?_
    · have h1 := hG₁_icc u hu i hi; have h2 := hG₂_icc u hu i hi
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · rcases eq_or_lt_of_le (hD_nonneg i hi) with h0 | hipos
      · rw [hzero u hu i hi h0.symm, sub_self, abs_zero, ← h0, zero_div]
      · let R₁ : ι → ℝ := fun j ↦ (cap u - ∫ x₀, G₁ (step u x₀) (pre j) ∂P₀) / val j
        let R₂ : ι → ℝ := fun j ↦ (cap u - ∫ x₀, G₂ (step u x₀) (pre j) ∂P₀) / val j
        have hlo : ∀ (G : α → ι → ℝ),
            (∀ u, S u → ∀ j, D j → Integrable (fun x₀ ↦ G (step u x₀) j) P₀) →
            (∀ u, S u → ∀ j, D j → G u j ∈ Set.Icc (0 : ℝ) 1) →
            ∀ j ∈ dom i, 1 ≤ val j ∧
              -(1 / val j) ≤ (cap u - ∫ x₀, G (step u x₀) (pre j) ∂P₀) / val j := by
          intro G hGi hGicc j hj
          obtain ⟨hpre, hj1, _⟩ := hdom_pre i hi hipos j hj
          have hint1 : ∫ x₀, G (step u x₀) (pre j) ∂P₀ ≤ 1 :=
            (integral_mono (hGi u hu (pre j) hpre) (integrable_const 1) fun x₀ ↦
              (hGicc _ (hstep_inv u hu x₀) (pre j) hpre).2).trans_eq (by simp)
          refine ⟨hj1, ?_⟩; rw [← neg_div]
          exact div_le_div_of_nonneg_right (by linarith [(hcap u hu).1])
            (zero_lt_one.trans_le hj1).le
        have hhi : ∀ (G : α → ι → ℝ),
            (∀ u, S u → ∀ j, D j → G u j ∈ Set.Icc (0 : ℝ) 1) →
            ∀ j ∈ dom i, (cap u - ∫ x₀, G (step u x₀) (pre j) ∂P₀) / val j ≤ 1 := by
          intro G hGicc j hj
          obtain ⟨hpre, hj1, _⟩ := hdom_pre i hi hipos j hj
          have hint0 : 0 ≤ ∫ x₀, G (step u x₀) (pre j) ∂P₀ :=
            integral_nonneg fun x₀ ↦ (hGicc _ (hstep_inv u hu x₀) (pre j) hpre).1
          exact (div_le_div_of_nonneg_right (by linarith [(hcap u hu).2])
            (zero_lt_one.trans_le hj1).le).trans (div_le_self zero_le_one hj1)
        have hdiff : ∀ j ∈ dom i, |R₁ j - R₂ j| ≤ 1 / ((K + 1 : ℕ) : ℝ) := by
          intro j hj
          obtain ⟨hpre, hj1, hjpre⟩ := hdom_pre i hi hipos j hj
          have hjpos : 0 < val j := zero_lt_one.trans_le hj1
          have hi₁ := hG₁_int u hu (pre j) hpre; have hi₂ := hG₂_int u hu (pre j) hpre
          have hR : R₁ j - R₂ j =
              (∫ x₀, (G₂ (step u x₀) (pre j) - G₁ (step u x₀) (pre j)) ∂P₀) / val j := by
            dsimp only [R₁, R₂]; rw [integral_sub hi₂ hi₁]; ring
          rw [hR, abs_div, abs_of_pos hjpos]
          have habs_int : |∫ x₀, (G₂ (step u x₀) (pre j) - G₁ (step u x₀) (pre j)) ∂P₀| ≤
              if K = 0 then 1 else min 1 (val (pre j) / (K : ℝ)) :=
            abs_integral_le_integral_abs.trans ((integral_mono (hi₂.sub hi₁).abs
              (integrable_const _) fun x₀ ↦ by
                dsimp only [Pi.sub_apply]; rw [abs_sub_comm]
                exact hK _ (hstep_inv u hu x₀) (pre j) hpre).trans_eq (by simp))
          have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
          refine (div_le_div_of_nonneg_right habs_int hjpos.le).trans ?_
          rcases Nat.eq_zero_or_pos K with rfl | hKpos
          · simpa using div_le_div_of_nonneg_left zero_le_one zero_lt_one hj1
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hKpos.ne', hjpre]
            have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
            by_cases hjK : val j ≤ (K : ℝ) + 1
            · calc min 1 ((val j - 1) / (K : ℝ)) / val j
                  ≤ ((val j - 1) / (K : ℝ)) / val j :=
                    div_le_div_of_nonneg_right (min_le_right _ _) hjpos.le
                _ = (val j - 1) / ((K : ℝ) * val j) := by ring
                _ ≤ 1 / ((K + 1 : ℕ) : ℝ) := by
                    rw [div_le_div_iff₀ (mul_pos hKr hjpos) hK1pos, one_mul]; push_cast; nlinarith
            · exact (div_le_div_of_nonneg_right (min_le_left _ _) hjpos.le).trans
                (div_le_div_of_nonneg_left zero_le_one hK1pos
                  (by push_cast; exact le_of_not_ge hjK))
        have hsup := abs_iSup_dom_sub_le (by positivity)
          (hlo G₁ hG₁_int hG₁_icc) (hhi G₁ hG₁_icc)
          (hlo G₂ hG₂_int hG₂_icc) (hhi G₂ hG₂_icc) (hdom_large i hi hipos) hdiff
        have hcf : G₁ u i - G₂ u i =
            val i * ((⨆ j ∈ dom i, R₂ j) - (⨆ j ∈ dom i, R₁ j)) := by
          have h1 := congrArg (val i * ·) (hbell₁ u hu i hi hipos)
          have h2 := congrArg (val i * ·) (hbell₂ u hu i hi hipos)
          rw [mul_div_cancel₀ _ hipos.ne'] at h1 h2; dsimp only [R₁, R₂]; linarith
        rw [hcf, abs_mul, abs_of_pos hipos, abs_sub_comm]
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hsup hipos.le
  have hbound : ∀ (N : ℕ) (u : α), S u → ∀ (i : ι), D i →
      |G₁ u i - G₂ u i| ≤ min 1 (val i / ((N + 1 : ℕ) : ℝ)) := by
    intro N; induction N with
    | zero =>
      exact hstep_gen 0 fun u hu i hi ↦ by
        have h1 := hG₁_icc u hu i hi; have h2 := hG₂_icc u hu i hi
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    | succ N ih =>
      exact hstep_gen (N + 1) fun u hu i hi ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero N)]; exact ih u hu i hi
  intro u hu i hi
  rw [← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((tendsto_const_nhds (x := val i)).div_atTop
      ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))) fun N ↦
    (hbound N u hu i hi).trans (min_le_right _ _)) (abs_nonneg _)

private lemma bellman_nat_eq_of_contraction {α : Type*} {P₀ : Measure X} [IsProbabilityMeasure P₀]
    (S : α → Prop) (step : α → X → α) (hstep_inv : ∀ u, S u → ∀ x₀, S (step u x₀))
    (cap : α → ℝ) (hcap : ∀ u, S u → cap u ∈ Set.Icc (0 : ℝ) 1) (G₁ G₂ : α → ℕ → ℝ)
    (hG₁_int : ∀ u, S u → ∀ n : ℕ, Integrable (fun x₀ ↦ G₁ (step u x₀) n) P₀)
    (hG₂_int : ∀ u, S u → ∀ n : ℕ, Integrable (fun x₀ ↦ G₂ (step u x₀) n) P₀)
    (hG₁_icc : ∀ u, S u → ∀ n : ℕ, G₁ u n ∈ Set.Icc (0 : ℝ) 1)
    (hG₂_icc : ∀ u, S u → ∀ n : ℕ, G₂ u n ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ u, S u → G₁ u 0 = G₂ u 0)
    (hbell₁ : ∀ u, S u → ∀ n : ℕ, 1 ≤ n → (cap u - G₁ u n) / (n : ℝ) =
      ⨆ m ∈ Set.Ici n, (cap u - ∫ x₀, G₁ (step u x₀) (m - 1) ∂P₀) / (m : ℝ))
    (hbell₂ : ∀ u, S u → ∀ n : ℕ, 1 ≤ n → (cap u - G₂ u n) / (n : ℝ) =
      ⨆ m ∈ Set.Ici n, (cap u - ∫ x₀, G₂ (step u x₀) (m - 1) ∂P₀) / (m : ℝ)) :
    ∀ u, S u → ∀ n : ℕ, G₁ u n = G₂ u n := fun u hu n ↦
  bellman_eq_of_contraction S step hstep_inv cap hcap (fun _ : ℕ ↦ True) Nat.cast
    (fun m ↦ m - 1) Set.Ici (fun m _ ↦ Nat.cast_nonneg m)
    (fun i _ hipos m hm ↦ by
      have hm1 : 1 ≤ m := Nat.lt_of_lt_of_le (Nat.cast_pos.mp hipos) hm
      exact ⟨trivial, by exact_mod_cast hm1, by rw [Nat.cast_sub hm1, Nat.cast_one]⟩)
    (fun i _ _ R ↦ by obtain ⟨K, hK⟩ := exists_nat_gt R; exact ⟨max i K, le_max_left i K,
      hK.le.trans (by exact_mod_cast le_max_right i K)⟩)
    G₁ G₂ (fun u hu n _ ↦ hG₁_int u hu n) (fun u hu n _ ↦ hG₂_int u hu n)
    (fun u hu n _ ↦ hG₁_icc u hu n) (fun u hu n _ ↦ hG₂_icc u hu n)
    (fun u hu i _ hi0 ↦ by obtain rfl : i = 0 := Nat.cast_eq_zero.mp hi0; exact hzero u hu)
    (fun u hu i _ hipos ↦ hbell₁ u hu i (Nat.cast_pos.mp hipos))
    (fun u hu i _ hipos ↦ hbell₂ u hu i (Nat.cast_pos.mp hipos)) u hu n trivial

/-- Uniqueness of the bounded measurable solution to the Bellman integral equation with boundary
condition `f(z, 0) = g(z)` on `[0, \infty)^2`. -/
theorem minimalStoppingCost_eq_of_bellman {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (f : ℝ → ℝ → ℝ)
    (hf_meas : ∀ c ≥ 0, Measurable (fun z ↦ f z c))
    (hf_icc : ∀ z ≥ 0, ∀ c ≥ 0, f z c ∈ Set.Icc (0 : ℝ) 1)
    (hf_zero : ∀ z ≥ 0, f z 0 = kwCap z)
    (hf_bell : ∀ z ≥ 0, ∀ c > 0, (kwCap z - f z c) / c =
      ⨆ b ∈ Set.Ici (max 1 c),
        (kwCap z - ∫ x₀, f (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀) / b) :
    ∀ z ≥ 0, ∀ c ≥ 0, f z c = minimalStoppingCost P₀ P₁ z c :=
  bellman_eq_of_contraction (fun z ↦ 0 ≤ z) (fun z x₀ ↦ z * stepLR P₀ P₁ x₀)
    (fun z hz x₀ ↦ mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) kwCap
    (fun z hz ↦ ⟨kwCap_nonneg hz, kwCap_le_one z⟩) (fun c : ℝ ↦ 0 ≤ c) id (fun b ↦ b - 1)
    (fun c ↦ Set.Ici (max 1 c)) (fun _ hc ↦ hc)
    (fun _ _ _ b hb ↦ ⟨sub_nonneg.mpr ((le_max_left 1 _).trans hb),
      (le_max_left 1 _).trans hb, rfl⟩)
    (fun c _ _ R ↦ ⟨max (max 1 c) R, le_max_left _ R, le_max_right _ R⟩)
    f (minimalStoppingCost P₀ P₁)
    (fun z hz d hd ↦ Integrable.of_mem_Icc 0 1
      ((hf_meas d hd).comp (measurable_const.mul (measurable_stepLR P₀ P₁))).aemeasurable
      (Eventually.of_forall fun x₀ ↦ hf_icc _ (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) d hd))
    (fun z hz d _ ↦ integrable_minimalStoppingCost_stepLR hP hz d)
    hf_icc (fun z hz d _ ↦ ⟨minimalStoppingCost_nonneg P₀ P₁ hz d,
      minimalStoppingCost_le_one P₀ P₁ hz d⟩)
    (fun z hz c _ hc0 ↦ by
      change c = 0 at hc0; rw [hc0, hf_zero z hz, minimalStoppingCost_zero_right])
    (fun z hz c _ hc_pos ↦ hf_bell z hz c hc_pos)
    (fun z hz c _ hc_pos ↦ by
      simp only [id_eq] at hc_pos ⊢
      rw [minimalStoppingCost_bellman hP hz hc_pos, supUnlimitedRandGain_def]; rfl)

end UnlimitedRandGainAndBellman

/-! ### 3. Lemma 4.7 (`\label{lm:rho_properties}`): Convexity and Piecewise Linearity -/

section PiecewiseLinearity

variable {X : Type*} [MeasurableSpace X]

private lemma concaveOn_of_eq_min_affine {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    {A₁ B₁ A₂ B₂ : ℝ} (hf : ∀ c ∈ s, f c = min (A₁ + B₁ * c) (A₂ + B₂ * c)) :
    ConcaveOn ℝ s f := by
  refine ⟨hs, fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦ ?_⟩
  have hmem : a • c₁ + b • c₂ ∈ s := hs hc₁ hc₂ ha hb hab
  simp only [smul_eq_mul] at hmem ⊢
  rw [hf c₁ hc₁, hf c₂ hc₂, hf (a * c₁ + b * c₂) hmem]
  have hlin₁ : a * (A₁ + B₁ * c₁) + b * (A₁ + B₁ * c₂) = A₁ + B₁ * (a * c₁ + b * c₂) := by
    linear_combination A₁ * hab
  have hlin₂ : a * (A₂ + B₂ * c₁) + b * (A₂ + B₂ * c₂) = A₂ + B₂ * (a * c₁ + b * c₂) := by
    linear_combination A₂ * hab
  exact le_min
    (by linarith [mul_le_mul_of_nonneg_left (min_le_left (A₁ + B₁ * c₁) (A₂ + B₂ * c₁)) ha,
      mul_le_mul_of_nonneg_left (min_le_left (A₁ + B₁ * c₂) (A₂ + B₂ * c₂)) hb])
    (by linarith [mul_le_mul_of_nonneg_left (min_le_right (A₁ + B₁ * c₁) (A₂ + B₂ * c₁)) ha,
      mul_le_mul_of_nonneg_left (min_le_right (A₁ + B₁ * c₂) (A₂ + B₂ * c₂)) hb])

private lemma unlimitedRandGain_affine_on_Icc {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) (k : ℕ)
    (hlin : ∀ {w : ℝ}, 0 ≤ w → ∀ {d : ℝ}, d ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
      minimalStoppingCost P₀ P₁ w d =
        (1 - (d - (k : ℝ))) * minimalStoppingCost P₀ P₁ w (k : ℝ) +
          (d - (k : ℝ)) * minimalStoppingCost P₀ P₁ w ((k + 1 : ℕ) : ℝ)) :
    let d₀ : ℝ := ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (k : ℝ) ∂P₀
    let d₁ : ℝ := ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) ((k + 1 : ℕ) : ℝ) ∂P₀
    let B : ℝ := d₁ - d₀
    let A : ℝ := d₀ - ((k + 1 : ℕ) : ℝ) * B
    (∀ b ∈ Set.Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
        ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀ = A + B * b) ∧
      (∀ {c b : ℝ}, c ∈ Set.Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) →
        b ∈ Set.Icc c ((k + 2 : ℕ) : ℝ) →
        unlimitedRandGain P₀ P₁ z b ≤ max (unlimitedRandGain P₀ P₁ z c)
          (unlimitedRandGain P₀ P₁ z ((k + 2 : ℕ) : ℝ))) := by
  intro d₀ d₁ B A
  have hint₀ := integrable_minimalStoppingCost_stepLR hP hz (k : ℝ)
  have hint₁ := integrable_minimalStoppingCost_stepLR hP hz ((k + 1 : ℕ) : ℝ)
  have haff : ∀ b ∈ Set.Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ),
      ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀ = A + B * b := by
    intro b hb
    have hb1_mem : b - 1 ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      have hlo : ((k + 1 : ℕ) : ℝ) ≤ b := hb.1
      have hhi : b ≤ ((k + 2 : ℕ) : ℝ) := hb.2
      push_cast at hlo hhi ⊢; exact ⟨by linarith, by linarith⟩
    have hpt : ∀ x₀ : X, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) =
        (1 - (b - 1 - (k : ℝ))) * minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (k : ℝ) +
          (b - 1 - (k : ℝ)) *
            minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) ((k + 1 : ℕ) : ℝ) :=
      fun x₀ ↦ hlin (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀)) hb1_mem
    have hint_eq : ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀ =
        (1 - (b - 1 - (k : ℝ))) * d₀ + (b - 1 - (k : ℝ)) * d₁ := by
      simp_rw [hpt]
      rw [integral_add (hint₀.const_mul _) (hint₁.const_mul _), integral_const_mul,
        integral_const_mul]
    rw [hint_eq]; dsimp only [A, B]; push_cast; ring
  refine ⟨haff, fun {c b} hc hb ↦ ?_⟩
  have hb_mem : b ∈ Set.Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := ⟨hc.1.trans hb.1, hb.2⟩
  have hcpos : (0 : ℝ) < c :=
    (by exact_mod_cast Nat.succ_pos k : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)).trans_le hc.1
  have hbpos : (0 : ℝ) < b := hcpos.trans_le hb.1
  have hn2pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (k + 1)
  have hrc : unlimitedRandGain P₀ P₁ z c = (kwCap z - A) / c - B := by
    rw [unlimitedRandGain_apply, haff c hc]; field_simp [hcpos.ne']; ring
  have hrb : unlimitedRandGain P₀ P₁ z b = (kwCap z - A) / b - B := by
    rw [unlimitedRandGain_apply, haff b hb_mem]; field_simp [hbpos.ne']; ring
  have hrn2 : unlimitedRandGain P₀ P₁ z ((k + 2 : ℕ) : ℝ) =
      (kwCap z - A) / ((k + 2 : ℕ) : ℝ) - B := by
    rw [unlimitedRandGain_apply, haff _ ⟨by exact_mod_cast Nat.le_succ (k + 1), le_rfl⟩]
    field_simp [hn2pos.ne']; ring
  rcases le_total 0 (kwCap z - A) with hnum | hnum
  · refine le_max_of_le_left ?_; rw [hrb, hrc]
    exact sub_le_sub_right (div_le_div_of_nonneg_left hnum hcpos hb.1) B
  · refine le_max_of_le_right ?_; rw [hrb, hrn2]
    have hdiv := div_le_div_of_nonneg_left (neg_nonneg.mpr hnum) hbpos hb.2
    rw [neg_div, neg_div] at hdiv; linarith

private lemma sub_mul_max_eq_min {a c x y : ℝ} (hc : 0 ≤ c) :
    a - c * max x y = min (a - c * x) (a - c * y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (sub_le_sub_left (mul_le_mul_of_nonneg_left h hc) a)]
  · rw [max_eq_left h, min_eq_left (sub_le_sub_left (mul_le_mul_of_nonneg_left h hc) a)]

/-- Concavity of `c \mapsto \rho(z, c)` on each unit integer interval `[n, n + 1]` for
`z \ge 0`. -/
theorem concaveOn_minimalStoppingCost_c_Icc {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    ConcaveOn ℝ (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) (fun c ↦ minimalStoppingCost P₀ P₁ z c) := by
  induction n generalizing z with
  | zero =>
    refine concaveOn_of_eq_min_affine (convex_Icc _ _)
      (A₁ := kwCap z) (B₁ := -supUnlimitedRandGain P₀ P₁ z 1)
      (A₂ := kwCap z) (B₂ := -supUnlimitedRandGain P₀ P₁ z 1) fun c hc ↦ ?_
    rw [Nat.cast_zero, Nat.cast_one] at hc
    rw [minimalStoppingCost_eq_sub_mul_supUnlimitedRandGain hP hz hc.1,
      max_eq_left hc.2, min_self]
    ring
  | succ n ih =>
    have hlin : ∀ {w : ℝ}, 0 ≤ w → ∀ {d : ℝ}, d ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) →
        minimalStoppingCost P₀ P₁ w d =
          (1 - (d - (n : ℝ))) * minimalStoppingCost P₀ P₁ w (n : ℝ) +
            (d - (n : ℝ)) * minimalStoppingCost P₀ P₁ w ((n + 1 : ℕ) : ℝ) := by
      intro w hw d hd
      let t := d - (n : ℝ)
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
        have hlo : (n : ℝ) ≤ d := hd.1; have hhi : d ≤ ((n + 1 : ℕ) : ℝ) := hd.2
        push_cast at hhi; exact ⟨sub_nonneg.mpr hlo, by dsimp only [t]; linarith⟩
      have hcv := (convexOn_minimalStoppingCost_c P₀ P₁ hw).2 (Nat.cast_nonneg n)
        (Nat.cast_nonneg (n + 1)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hcc := (ih hw).2 ⟨le_rfl, by exact_mod_cast Nat.le_succ n⟩
        ⟨by exact_mod_cast Nat.le_succ n, le_rfl⟩ (sub_nonneg.mpr ht.2) ht.1 (by ring)
      simp only [smul_eq_mul] at hcv hcc
      have hd_eq : (1 - t) * (n : ℝ) + t * ((n + 1 : ℕ) : ℝ) = d := by
        dsimp only [t]; push_cast; ring
      rw [hd_eq] at hcv hcc; exact le_antisymm hcv hcc
    obtain ⟨haff, hr_bound⟩ := unlimitedRandGain_affine_on_Icc hP hz n hlin
    let d₀ : ℝ := ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (n : ℝ) ∂P₀
    let d₁ : ℝ := ∫ x₀, minimalStoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) ((n + 1 : ℕ) : ℝ) ∂P₀
    let B : ℝ := d₁ - d₀; let A : ℝ := d₀ - ((n + 1 : ℕ) : ℝ) * B
    have hsup_eq : ∀ c ∈ Set.Icc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        supUnlimitedRandGain P₀ P₁ z c = max (unlimitedRandGain P₀ P₁ z c)
          (supUnlimitedRandGain P₀ P₁ z ((n + 2 : ℕ) : ℝ)) := by
      intro c hc
      have hc1 : 1 ≤ c :=
        (by exact_mod_cast Nat.succ_pos n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)).trans hc.1
      have hn2_ge1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (n + 1)
      refine le_antisymm ?_ (max_le
        (unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz hc1 (Set.mem_Ici.mpr le_rfl))
        (antitoneOn_supUnlimitedRandGain hP hz hc1 hn2_ge1 hc.2))
      refine supUnlimitedRandGain_le P₀ P₁ z c
        (le_max_of_le_right (supUnlimitedRandGain_nonneg hP hz hn2_ge1)) fun b hb ↦ ?_
      by_cases hbn2 : b ≤ ((n + 2 : ℕ) : ℝ)
      · exact (hr_bound hc ⟨hb, hbn2⟩).trans (max_le_max_left _
          (unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz hn2_ge1 (Set.mem_Ici.mpr le_rfl)))
      · exact le_max_of_le_right
          (unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz hn2_ge1 (le_of_not_ge hbn2))
    refine concaveOn_of_eq_min_affine (convex_Icc _ _) (A₁ := A) (B₁ := B) (A₂ := kwCap z)
      (B₂ := -supUnlimitedRandGain P₀ P₁ z ((n + 2 : ℕ) : ℝ)) fun c hc ↦ ?_
    have hc1 : 1 ≤ c :=
      (by exact_mod_cast Nat.succ_pos n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)).trans hc.1
    have hc0 : 0 ≤ c := zero_le_one.trans hc1
    rw [minimalStoppingCost_eq_sub_mul_supUnlimitedRandGain hP hz hc0, max_eq_right hc1,
      hsup_eq c hc, sub_mul_max_eq_min hc0,
      unlimitedRandGain_self P₀ P₁ z (zero_lt_one.trans_le hc1).ne', haff c hc]
    congr 1; ring

/-- Piecewise linearity of `c \mapsto \rho(z, c)` on `[n, n + 1]`:
`\rho(z, (1 - t) n + t (n + 1)) = (1 - t) \rho(z, n) + t \rho(z, n + 1)`. -/
theorem minimalStoppingCost_linear_Icc {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    minimalStoppingCost P₀ P₁ z ((1 - t) * (n : ℝ) + t * ((n + 1 : ℕ) : ℝ)) =
      (1 - t) * minimalStoppingCost P₀ P₁ z (n : ℝ) +
        t * minimalStoppingCost P₀ P₁ z ((n + 1 : ℕ) : ℝ) := by
  have hcv := (convexOn_minimalStoppingCost_c P₀ P₁ hz).2 (Nat.cast_nonneg n)
    (Nat.cast_nonneg (n + 1)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hcc := (concaveOn_minimalStoppingCost_c_Icc hP hz n).2
    ⟨le_rfl, by exact_mod_cast Nat.le_succ n⟩ ⟨by exact_mod_cast Nat.le_succ n, le_rfl⟩
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul] at hcv hcc; exact le_antisymm hcv hcc

/-- Explicit linear interpolation of `\rho(z, c)` for `c \in [n, n + 1]`. -/
theorem minimalStoppingCost_eq_of_mem_Icc {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) {n : ℕ} {c : ℝ}
    (hc : c ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :
    minimalStoppingCost P₀ P₁ z c =
      (1 - (c - (n : ℝ))) * minimalStoppingCost P₀ P₁ z (n : ℝ) +
        (c - (n : ℝ)) * minimalStoppingCost P₀ P₁ z ((n + 1 : ℕ) : ℝ) := by
  have ht : c - (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 : (n : ℝ) ≤ c := hc.1; have h2 : c ≤ ((n + 1 : ℕ) : ℝ) := hc.2
    push_cast at h2; exact ⟨sub_nonneg.mpr h1, by linarith⟩
  have hc_eq : (1 - (c - (n : ℝ))) * (n : ℝ) + (c - (n : ℝ)) * ((n + 1 : ℕ) : ℝ) = c := by
    push_cast; ring
  simpa only [hc_eq] using minimalStoppingCost_linear_Icc hP hz n ht

end PiecewiseLinearity

/-! ### 4. Corollary 4.8 (`\label{eq:rho_bellman_discrete}`) & Log-LR Eq. (21) -/

section DiscreteAndLogLikelihoodBellman

variable {X : Type*} [MeasurableSpace X]

/-- On every unit integer interval `[m, m + 1]` (`m \ge 1`), `r(z, b)` is bounded by the larger
of its values at the integer endpoints `m` and `m + 1`. -/
theorem unlimitedRandGain_le_max_endpoints {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) {m : ℕ} (hm : 1 ≤ m)
    {b : ℝ} (hb : b ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :
    unlimitedRandGain P₀ P₁ z b ≤
      max (unlimitedRandGain P₀ P₁ z (m : ℝ))
        (unlimitedRandGain P₀ P₁ z ((m + 1 : ℕ) : ℝ)) := by
  let k := m - 1
  have hm_eq : m = k + 1 := (Nat.sub_add_cancel hm).symm
  have hm1_eq : k + 2 = m + 1 := by omega
  obtain ⟨_, hr_bound⟩ := unlimitedRandGain_affine_on_Icc hP hz k
    (fun {w} hw {d} hd ↦ minimalStoppingCost_eq_of_mem_Icc hP hw hd)
  have hb' : b ∈ Set.Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := by
    rw [← hm_eq, hm1_eq]; exact hb
  have hc' : ((k + 1 : ℕ) : ℝ) ∈ Set.Icc ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) :=
    ⟨le_rfl, by exact_mod_cast Nat.le_succ (k + 1)⟩
  have hres := hr_bound hc' ⟨hb'.1, hb'.2⟩
  rwa [← hm_eq, hm1_eq] at hres

/-- Discrete supremum identity: for `z \ge 0` and `n \ge 1`,
`\sup_{b \ge n} r(z, b) = \sup_{m \ge n} r(z, m)`. -/
theorem supUnlimitedRandGain_nat_eq {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) {n : ℕ} (hn : 1 ≤ n) :
    supUnlimitedRandGain P₀ P₁ z (n : ℝ) =
      ⨆ m ∈ Set.Ici n, unlimitedRandGain P₀ P₁ z (m : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbdd : BddAbove
      (Set.range fun m : ℕ ↦ ⨆ (_ : m ∈ Set.Ici n), unlimitedRandGain P₀ P₁ z (m : ℝ)) :=
    ⟨1, fun _ ⟨_, hm⟩ ↦ hm ▸ Real.iSup_le (fun hm' ↦ unlimitedRandGain_le_one P₀ P₁ hz
      (by exact_mod_cast (hn.trans hm'))) zero_le_one⟩
  have hsup_nonneg : 0 ≤ ⨆ m ∈ Set.Ici n, unlimitedRandGain P₀ P₁ z (m : ℝ) :=
    (unlimitedRandGain_nonneg hP hz (zero_le_one.trans hn1)).trans
      ((by rw [ciSup_pos (Set.mem_Ici.mpr le_rfl)] :
        unlimitedRandGain P₀ P₁ z (n : ℝ) ≤ _).trans (le_ciSup hbdd n))
  refine le_antisymm ?_ ?_
  · refine supUnlimitedRandGain_le P₀ P₁ z (n : ℝ) hsup_nonneg fun b hb ↦ ?_
    let m := ⌊b⌋₊
    have hnm : n ≤ m := Nat.le_floor hb
    have hb_icc : b ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
      ⟨Nat.floor_le ((zero_le_one.trans hn1).trans hb),
        by push_cast; exact (Nat.lt_floor_add_one b).le⟩
    have hm_le := (by rw [ciSup_pos (Set.mem_Ici.mpr hnm)] :
      unlimitedRandGain P₀ P₁ z (m : ℝ) ≤ _).trans (le_ciSup hbdd m)
    have hm1_le := (by rw [ciSup_pos (Set.mem_Ici.mpr (hnm.trans (Nat.le_succ m)))] :
      unlimitedRandGain P₀ P₁ z ((m + 1 : ℕ) : ℝ) ≤ _).trans (le_ciSup hbdd (m + 1))
    exact (unlimitedRandGain_le_max_endpoints hP hz (hn.trans hnm) hb_icc).trans
      (max_le hm_le hm1_le)
  · refine Real.iSup_le (fun m ↦ Real.iSup_le (fun hm ↦
      unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz hn1
        (Set.mem_Ici.mpr (by exact_mod_cast (Set.mem_Ici.mp hm))))
      (supUnlimitedRandGain_nonneg hP hz hn1)) (supUnlimitedRandGain_nonneg hP hz hn1)

/-- Discrete Bellman equation on `\Rbb_{\ge 0} \times \Nbb_{\ge 1}`. -/
theorem minimalStoppingCost_bellman_nat {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) {n : ℕ} (hn : 1 ≤ n) :
    (kwCap z - minimalStoppingCost P₀ P₁ z (n : ℝ)) / (n : ℝ) =
      ⨆ m ∈ Set.Ici n, unlimitedRandGain P₀ P₁ z (m : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [minimalStoppingCost_bellman hP hz (zero_lt_one.trans_le hn1), max_eq_right hn1,
    supUnlimitedRandGain_nat_eq hP hz hn]

/-- Uniqueness of the bounded measurable solution to the discrete Bellman equation on
`\Rbb_{\ge 0} \times \Nbb_{\ge 0}`. -/
theorem minimalStoppingCost_nat_eq_of_bellman {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (f : ℝ → ℕ → ℝ)
    (hf_meas : ∀ n : ℕ, Measurable (fun z ↦ f z n))
    (hf_icc : ∀ z ≥ 0, ∀ n : ℕ, f z n ∈ Set.Icc (0 : ℝ) 1)
    (hf_zero : ∀ z ≥ 0, f z 0 = kwCap z)
    (hf_bell : ∀ z ≥ 0, ∀ n : ℕ, 1 ≤ n → (kwCap z - f z n) / (n : ℝ) =
      ⨆ m ∈ Set.Ici n,
        (kwCap z - ∫ x₀, f (z * stepLR P₀ P₁ x₀) (m - 1) ∂P₀) / (m : ℝ)) :
    ∀ z ≥ 0, ∀ n : ℕ, f z n = minimalStoppingCost P₀ P₁ z (n : ℝ) :=
  bellman_nat_eq_of_contraction (fun w : ℝ ↦ 0 ≤ w) (fun w x₀ ↦ w * stepLR P₀ P₁ x₀)
    (fun w hw x₀ ↦ mul_nonneg hw (stepLR_nonneg P₀ P₁ x₀)) kwCap
    (fun w hw ↦ ⟨kwCap_nonneg hw, kwCap_le_one w⟩) f
    (fun w m ↦ minimalStoppingCost P₀ P₁ w (m : ℝ))
    (fun w hw n ↦ Integrable.of_mem_Icc 0 1
      ((hf_meas n).comp (measurable_const.mul (measurable_stepLR P₀ P₁))).aemeasurable
      (Eventually.of_forall fun x₀ ↦ hf_icc _ (mul_nonneg hw (stepLR_nonneg P₀ P₁ x₀)) n))
    (fun w hw n ↦ integrable_minimalStoppingCost_stepLR hP hw (n : ℝ)) hf_icc
    (fun w hw n ↦ ⟨minimalStoppingCost_nonneg P₀ P₁ hw (n : ℝ),
      minimalStoppingCost_le_one P₀ P₁ hw (n : ℝ)⟩)
    (fun w hw ↦ by
      rw [hf_zero w hw, Nat.cast_zero, minimalStoppingCost_zero_right]) hf_bell
    (fun w hw n hn ↦ by
      rw [minimalStoppingCost_bellman_nat hP hw hn]
      refine iSup_congr fun m ↦ ?_
      by_cases hm : m ∈ Set.Ici n
      · rw [ciSup_pos hm, ciSup_pos hm, unlimitedRandGain_apply,
          Nat.cast_sub (hn.trans hm), Nat.cast_one]
      · simp [hm])

/-- Base-`a` log-likelihood ratio `\ell_a(x) = \log_a((dP₁/dP₀)(x))`. -/
noncomputable def logStepLR (P₀ P₁ : Measure X) (a : ℝ) (x : X) : ℝ :=
  Real.logb a (stepLR P₀ P₁ x)

/-- Definitional unfolding of `logStepLR`. -/
theorem logStepLR_def (P₀ P₁ : Measure X) (a : ℝ) :
    logStepLR P₀ P₁ a = fun x ↦ Real.logb a (stepLR P₀ P₁ x) := by rfl

/-- Pointwise evaluation of `logStepLR`. -/
@[simp, grind =]
theorem logStepLR_apply (P₀ P₁ : Measure X) (a : ℝ) (x : X) :
    logStepLR P₀ P₁ a x = Real.logb a (stepLR P₀ P₁ x) := by rfl

/-- Measurability of `logStepLR P₀ P₁ a`. -/
@[fun_prop]
theorem measurable_logStepLR (P₀ P₁ : Measure X) (a : ℝ) : Measurable (logStepLR P₀ P₁ a) := by
  rw [logStepLR_def]
  exact (Real.measurable_log.comp (measurable_stepLR P₀ P₁)).div_const (Real.log a)

/-- Log-domain optimal Kiefer–Weiss cost `\varrho(\lambda, n) = \rho(a^\lambda, n)`. -/
noncomputable def minimalStoppingCostLLR (P₀ P₁ : Measure X) (a lam : ℝ) (n : ℕ) : ℝ :=
  minimalStoppingCost P₀ P₁ (a ^ lam) (n : ℝ)

/-- Definitional unfolding of `minimalStoppingCostLLR`. -/
theorem minimalStoppingCostLLR_def (P₀ P₁ : Measure X) (a : ℝ) :
    minimalStoppingCostLLR P₀ P₁ a =
      fun (lam : ℝ) (n : ℕ) ↦ minimalStoppingCost P₀ P₁ (a ^ lam) (n : ℝ) := by
  rfl

/-- Pointwise evaluation of `minimalStoppingCostLLR`. -/
@[simp, grind =]
theorem minimalStoppingCostLLR_apply (P₀ P₁ : Measure X) (a lam : ℝ) (n : ℕ) :
    minimalStoppingCostLLR P₀ P₁ a lam n = minimalStoppingCost P₀ P₁ (a ^ lam) (n : ℝ) := by rfl

/-- Under `P₀ \ll P₁`, the likelihood ratio `stepLR P₀ P₁` is strictly positive `P₀`-a.e. -/
theorem ae_stepLR_pos_of_ac {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP₀ : P₀ ≪ P₁) :
    ∀ᵐ x ∂P₀, 0 < stepLR P₀ P₁ x := by
  have hlt : ∀ᵐ x ∂P₀, P₁.rnDeriv P₀ x < ⊤ := Measure.rnDeriv_lt_top P₁ P₀
  let A : Set X := {x : X | P₁.rnDeriv P₀ x = 0}
  have hA_meas : MeasurableSet A := (Measure.measurable_rnDeriv P₁ P₀) (measurableSet_singleton 0)
  obtain ⟨S, hS_meas, hS_sing, hS_P₀⟩ := Measure.mutuallySingular_singularPart P₁ P₀
  have hB_sing : (P₁.singularPart P₀) (A ∩ S) = 0 :=
    measure_mono_null Set.inter_subset_right hS_sing
  have hB_dens : (P₀.withDensity (P₁.rnDeriv P₀)) (A ∩ S) = 0 := by
    rw [withDensity_apply _ (hA_meas.inter hS_meas)]
    exact (setLIntegral_eq_zero_iff' (hA_meas.inter hS_meas)
      (Measure.measurable_rnDeriv P₁ P₀).aemeasurable).mpr (ae_of_all _ fun x hx ↦ hx.1)
  have hB_P₁ : P₁ (A ∩ S) = 0 := by
    have hdecomp := Measure.haveLebesgueDecomposition_add P₁ P₀
    have hsum : (P₁.singularPart P₀ + P₀.withDensity (P₁.rnDeriv P₀)) (A ∩ S) = 0 :=
      show (P₁.singularPart P₀) (A ∩ S) + (P₀.withDensity (P₁.rnDeriv P₀)) (A ∩ S) = 0 by
        rw [hB_sing, hB_dens, add_zero]
    rwa [← hdecomp] at hsum
  have hA_P₀ : P₀ A = 0 := measure_mono_null (s := A) (t := (A ∩ S) ∪ Sᶜ)
    (fun x hx ↦ by by_cases hxS : x ∈ S <;> [exact Or.inl ⟨hx, hxS⟩; exact Or.inr hxS])
    (measure_union_null (hP₀ hB_P₁) hS_P₀)
  have hne0 : ∀ᵐ x ∂P₀, P₁.rnDeriv P₀ x ≠ 0 := ae_iff.mpr (by simpa [A] using hA_P₀)
  filter_upwards [hne0, hlt] with x hx0 hxtop
  rw [stepLR_apply]; exact ENNReal.toReal_pos hx0 hxtop.ne

/-- Discrete Bellman equation in the log-likelihood ratio domain. -/
theorem minimalStoppingCostLLR_bellman {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hP₀ : P₀ ≪ P₁) {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (kwCap (a ^ lam) - minimalStoppingCostLLR P₀ P₁ a lam n) / (n : ℝ) =
      ⨆ m ∈ Set.Ici n,
        (kwCap (a ^ lam) -
          ∫ x₀, minimalStoppingCostLLR P₀ P₁ a (lam + logStepLR P₀ P₁ a x₀) (m - 1) ∂P₀) /
          (m : ℝ) := by
  have hae : ∀ x₀, 0 < stepLR P₀ P₁ x₀ →
      a ^ (lam + logStepLR P₀ P₁ a x₀) = a ^ lam * stepLR P₀ P₁ x₀ := fun x₀ hx₀ ↦ by
    rw [Real.rpow_add ha, logStepLR_apply, Real.rpow_logb ha ha1 hx₀]
  rw [minimalStoppingCostLLR_apply,
    minimalStoppingCost_bellman_nat hP (Real.rpow_nonneg ha.le lam) hn]
  refine iSup_congr fun m ↦ ?_
  by_cases hm : m ∈ Set.Ici n
  · rw [ciSup_pos hm, ciSup_pos hm, unlimitedRandGain_apply]
    have hcongr : ∫ x₀, minimalStoppingCost P₀ P₁ (a ^ lam * stepLR P₀ P₁ x₀) ((m : ℝ) - 1) ∂P₀ =
        ∫ x₀, minimalStoppingCostLLR P₀ P₁ a (lam + logStepLR P₀ P₁ a x₀) (m - 1) ∂P₀ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_stepLR_pos_of_ac hP₀] with x₀ hx₀
      rw [minimalStoppingCostLLR_apply, hae x₀ hx₀, Nat.cast_sub (hn.trans hm), Nat.cast_one]
    rw [hcongr]
  · simp [hm]

/-- Uniqueness of the bounded measurable solution to the log-likelihood ratio Bellman equation. -/
theorem minimalStoppingCostLLR_eq_of_bellman {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) (hP₀ : P₀ ≪ P₁) {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1)
    (g : ℝ → ℕ → ℝ) (hg_meas : ∀ n : ℕ, Measurable (fun lam ↦ g lam n))
    (hg_icc : ∀ lam : ℝ, ∀ n : ℕ, g lam n ∈ Set.Icc (0 : ℝ) 1)
    (hg_zero : ∀ lam : ℝ, g lam 0 = kwCap (a ^ lam))
    (hg_bell : ∀ lam : ℝ, ∀ n : ℕ, 1 ≤ n →
      (kwCap (a ^ lam) - g lam n) / (n : ℝ) =
        ⨆ m ∈ Set.Ici n,
          (kwCap (a ^ lam) - ∫ x₀, g (lam + logStepLR P₀ P₁ a x₀) (m - 1) ∂P₀) / (m : ℝ)) :
    ∀ lam : ℝ, ∀ n : ℕ, g lam n = minimalStoppingCostLLR P₀ P₁ a lam n := fun lam n ↦
  bellman_nat_eq_of_contraction (fun _ ↦ True) (fun lam x₀ ↦ lam + logStepLR P₀ P₁ a x₀)
    (fun _ _ _ ↦ trivial) (fun lam ↦ kwCap (a ^ lam))
    (fun lam _ ↦ ⟨kwCap_nonneg (Real.rpow_nonneg ha.le lam), kwCap_le_one _⟩)
    g (minimalStoppingCostLLR P₀ P₁ a)
    (fun _ _ n ↦ Integrable.of_mem_Icc 0 1
      ((hg_meas n).comp (measurable_const.add (measurable_logStepLR P₀ P₁ a))).aemeasurable
      (Eventually.of_forall fun x₀ ↦ hg_icc _ n))
    (fun lam _ n ↦ by
      have harg : Measurable (fun x₀ : X ↦ (⟨a ^ (lam + logStepLR P₀ P₁ a x₀),
          Real.rpow_nonneg ha.le _⟩ : Set.Ici (0 : ℝ))) :=
        ((continuous_const.rpow continuous_id (fun _ ↦ Or.inl ha.ne')).measurable.comp
          (measurable_const.add (measurable_logStepLR P₀ P₁ a))).subtype_mk
      have hcomp : Measurable (fun x₀ : X ↦
          minimalStoppingCostLLR P₀ P₁ a (lam + logStepLR P₀ P₁ a x₀) n) :=
        ((continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_minimalStoppingCost_z hP (n : ℝ))).measurable).comp harg
      exact Integrable.of_mem_Icc 0 1 hcomp.aemeasurable (Eventually.of_forall fun x₀ ↦ by
        rw [minimalStoppingCostLLR_apply]
        exact ⟨minimalStoppingCost_nonneg P₀ P₁ (Real.rpow_nonneg ha.le _) (n : ℝ),
          minimalStoppingCost_le_one P₀ P₁ (Real.rpow_nonneg ha.le _) (n : ℝ)⟩))
    (fun lam _ n ↦ hg_icc lam n)
    (fun lam _ n ↦ ⟨minimalStoppingCost_nonneg P₀ P₁ (Real.rpow_nonneg ha.le lam) (n : ℝ),
      minimalStoppingCost_le_one P₀ P₁ (Real.rpow_nonneg ha.le lam) (n : ℝ)⟩)
    (fun lam _ ↦ by
      rw [hg_zero lam, minimalStoppingCostLLR_apply, Nat.cast_zero,
        minimalStoppingCost_zero_right])
    (fun lam _ n hn ↦ hg_bell lam n hn)
    (fun lam _ n hn ↦ minimalStoppingCostLLR_bellman hP hP₀ ha ha1 lam hn) lam trivial n

end DiscreteAndLogLikelihoodBellman

/-! ### 5. Optimal Budget `mStar` (`\label{eq:m_opt}`) & `budgetStoppingPolicy` -/

section OptimalBudgetAndPolicy

variable {X : Type*} [MeasurableSpace X]

/-- Attainment of `\sup_{b \ge 1} r(z, b)` at a positive integer `m \ge 1`. -/
theorem exists_nat_unlimitedRandGain_eq_supUnlimitedRandGain {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) :
    ∃ m : ℕ, 1 ≤ m ∧
      unlimitedRandGain P₀ P₁ z (m : ℝ) = supUnlimitedRandGain P₀ P₁ z 1 := by
  obtain ⟨bStar, hbStar_ge1, hbStar_eq⟩ :=
    exists_unlimitedRandGain_eq_supUnlimitedRandGain hP hz (a := 1) le_rfl
  let m := ⌊bStar⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by norm_num; exact hbStar_ge1)
  have hle := unlimitedRandGain_le_max_endpoints hP hz hm
    (⟨Nat.floor_le (zero_le_one.trans hbStar_ge1),
      by push_cast; exact (Nat.lt_floor_add_one bStar).le⟩ :
        bStar ∈ Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ))
  rw [hbStar_eq] at hle
  have hm_le := unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz le_rfl
    (Set.mem_Ici.mpr (by exact_mod_cast hm : (1 : ℝ) ≤ (m : ℝ)))
  have hm1_le := unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz le_rfl
    (Set.mem_Ici.mpr (by exact_mod_cast hm.trans (Nat.le_succ m) :
      (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)))
  by_cases hcmp : unlimitedRandGain P₀ P₁ z (m : ℝ) ≤
      unlimitedRandGain P₀ P₁ z ((m + 1 : ℕ) : ℝ)
  · rw [max_eq_right hcmp] at hle; exact ⟨m + 1, hm.trans (Nat.le_succ m), le_antisymm hm1_le hle⟩
  · rw [max_eq_left (le_of_not_ge hcmp)] at hle; exact ⟨m, hm, le_antisymm hm_le hle⟩

/-- Optimal integer continuation budget `m^*(z)`: the smallest positive integer `m \ge 1`
maximizing `r(z, m)` for `z \ge 0` (and `1` for `z < 0`). -/
noncomputable def mStar (P₀ P₁ : Measure X) (z : ℝ) : ℕ :=
  max 1 (sInf {m : ℕ | 0 ≤ z ∧ 1 ≤ m ∧
    unlimitedRandGain P₀ P₁ z (m : ℝ) = supUnlimitedRandGain P₀ P₁ z 1})

/-- Definitional unfolding of `mStar`. -/
theorem mStar_def (P₀ P₁ : Measure X) (z : ℝ) :
    mStar P₀ P₁ z = max 1 (sInf {m : ℕ | 0 ≤ z ∧ 1 ≤ m ∧
      unlimitedRandGain P₀ P₁ z (m : ℝ) = supUnlimitedRandGain P₀ P₁ z 1}) := by rfl

/-- Positivity `1 \le m^*(z)` for all `z : \Rbb`. -/
theorem one_le_mStar (P₀ P₁ : Measure X) (z : ℝ) : 1 ≤ mStar P₀ P₁ z := by
  rw [mStar_def]; exact le_max_left 1 _

/-- `m^*(z)` attains the supremum `\sup_{b \ge 1} r(z, b)` for `z \ge 0` under `P₁ \ll P₀`. -/
theorem unlimitedRandGain_mStar_eq_supUnlimitedRandGain {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z) :
    unlimitedRandGain P₀ P₁ z (mStar P₀ P₁ z : ℝ) = supUnlimitedRandGain P₀ P₁ z 1 := by
  let S : Set ℕ := {m : ℕ | 0 ≤ z ∧ 1 ≤ m ∧
    unlimitedRandGain P₀ P₁ z (m : ℝ) = supUnlimitedRandGain P₀ P₁ z 1}
  obtain ⟨m, hm, heq⟩ := exists_nat_unlimitedRandGain_eq_supUnlimitedRandGain hP hz
  have hmem := Nat.sInf_mem (s := S) ⟨m, hz, hm, heq⟩
  rw [mStar_def, max_eq_right hmem.2.1]; exact hmem.2.2

/-- Minimality of `m^*(z)` among positive-integer maximizers of `r(z, \bullet)` for `z \ge 0`. -/
theorem mStar_le_of_unlimitedRandGain_eq {P₀ P₁ : Measure X} {z : ℝ} (hz : 0 ≤ z) {m : ℕ}
    (hm : 1 ≤ m) (heq : unlimitedRandGain P₀ P₁ z (m : ℝ) = supUnlimitedRandGain P₀ P₁ z 1) :
    mStar P₀ P₁ z ≤ m := by
  rw [mStar_def]; exact max_le hm (Nat.sInf_le ⟨hz, hm, heq⟩)

/-- Borel measurability of `m^*(P₀, P₁) : \Rbb \to \Nbb` under `P₁ \ll P₀`. -/
@[fun_prop]
theorem measurable_mStar {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    (hP : P₁ ≪ P₀) : Measurable (mStar P₀ P₁) := by
  let g : ℕ → ℝ → ℝ := fun k z ↦ unlimitedRandGain P₀ P₁ (max 0 z) (k : ℝ)
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦
    ((continuousOn_unlimitedRandGain_z hP (k : ℝ)).comp_continuous
      (continuous_const.max continuous_id) fun z ↦ le_max_left 0 z).measurable
  have hg_eq : ∀ {k : ℕ} {z : ℝ}, 0 ≤ z → g k z = unlimitedRandGain P₀ P₁ z (k : ℝ) :=
    fun {k z} hz ↦ by dsimp only [g]; rw [max_eq_right hz]
  have hmStar_neg : ∀ {z : ℝ}, z < 0 → mStar P₀ P₁ z = 1 := fun {z} hz ↦ by
    have hemp : {m : ℕ | 0 ≤ z ∧ 1 ≤ m ∧
        unlimitedRandGain P₀ P₁ z (m : ℝ) = supUnlimitedRandGain P₀ P₁ z 1} = ∅ := by
      ext m; simp [not_le.mpr hz]
    rw [mStar_def, hemp, Nat.sInf_empty, max_eq_left zero_le_one]
  have hchar : ∀ {z : ℝ} {n : ℕ}, 0 ≤ z → 1 ≤ n → (mStar P₀ P₁ z = n ↔
        (∀ k : ℕ, 1 ≤ k → g k z ≤ g n z) ∧ (∀ m ∈ Finset.Ico 1 n, g m z < g n z)) := by
    intro z n hz hn; constructor
    · rintro rfl; refine ⟨fun k hk ↦ ?_, fun m hm ↦ ?_⟩
      · rw [hg_eq hz, hg_eq hz, unlimitedRandGain_mStar_eq_supUnlimitedRandGain hP hz]
        exact unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz le_rfl
          (Set.mem_Ici.mpr (by exact_mod_cast hk))
      · rw [Finset.mem_Ico] at hm
        rw [hg_eq hz, hg_eq hz, unlimitedRandGain_mStar_eq_supUnlimitedRandGain hP hz]
        refine lt_of_le_of_ne (unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz le_rfl
          (Set.mem_Ici.mpr (by exact_mod_cast hm.1))) fun heq ↦ ?_
        have hle := mStar_le_of_unlimitedRandGain_eq hz hm.1 heq; omega
    · rintro ⟨hmax, hstrict⟩
      have hatt : unlimitedRandGain P₀ P₁ z (n : ℝ) = supUnlimitedRandGain P₀ P₁ z 1 := by
        refine le_antisymm (unlimitedRandGain_le_supUnlimitedRandGain P₀ P₁ hz le_rfl
          (Set.mem_Ici.mpr (by exact_mod_cast hn))) ?_
        have hnat := supUnlimitedRandGain_nat_eq hP hz (n := 1) le_rfl
        rw [Nat.cast_one] at hnat; rw [hnat]
        refine Real.iSup_le (fun k ↦ Real.iSup_le (fun hk ↦ by
          rw [← hg_eq hz, ← hg_eq hz]; exact hmax k hk)
          (unlimitedRandGain_nonneg hP hz (Nat.cast_nonneg n)))
          (unlimitedRandGain_nonneg hP hz (Nat.cast_nonneg n))
      refine le_antisymm (mStar_le_of_unlimitedRandGain_eq hz hn hatt) (not_lt.mp fun hlt ↦ ?_)
      have hlt' := hstrict (mStar P₀ P₁ z) (Finset.mem_Ico.mpr ⟨one_le_mStar P₀ P₁ z, hlt⟩)
      rw [hg_eq hz, hg_eq hz, unlimitedRandGain_mStar_eq_supUnlimitedRandGain hP hz, hatt] at hlt'
      exact lt_irrefl _ hlt'
  refine measurable_to_countable' fun n ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0
    have hemp : (mStar P₀ P₁) ⁻¹' {0} = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      exact (Nat.succ_le_iff.mp (one_le_mStar P₀ P₁ z)).ne'
    rw [hemp]; exact MeasurableSet.empty
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let S_n : Set ℝ := Set.Ici 0 ∩ (⋂ (k : ℕ) (_ : 1 ≤ k), {z : ℝ | g k z ≤ g n z}) ∩
      (⋂ m ∈ Finset.Ico 1 n, {z : ℝ | g m z < g n z})
    have hS_n : MeasurableSet S_n := (measurableSet_Ici.inter (MeasurableSet.iInter fun k ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le (hg_meas k) (hg_meas n))).inter
      (Finset.measurableSet_biInter (Finset.Ico 1 n) fun m _ ↦
        measurableSet_lt (hg_meas m) (hg_meas n))
    have hS_iff : ∀ {z : ℝ}, 0 ≤ z → (mStar P₀ P₁ z = n ↔ z ∈ S_n) := fun {z} hz ↦ by
      simp only [S_n, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter, Set.mem_ofPred_eq,
        Finset.mem_Ico]
      rw [hchar hz hn1]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hz, h1⟩, fun m hm ↦ h2 m (Finset.mem_Ico.mpr hm)⟩,
        fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, fun m hm ↦ h2 m (Finset.mem_Ico.mp hm)⟩⟩
    by_cases hn1eq : n = 1
    · subst hn1eq
      have hpre : (mStar P₀ P₁) ⁻¹' {1} = Set.Iio 0 ∪ S_n := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio]
        by_cases hz : 0 ≤ z
        · simp only [not_lt.mpr hz, false_or]; exact hS_iff hz
        · have hzlt : z < 0 := lt_of_not_ge hz; simp [hmStar_neg hzlt, hzlt]
      rw [hpre]; exact measurableSet_Iio.union hS_n
    · have hpre : (mStar P₀ P₁) ⁻¹' {n} = S_n := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        by_cases hz : 0 ≤ z
        · exact hS_iff hz
        · have hzlt : z < 0 := lt_of_not_ge hz
          simp [hmStar_neg hzlt, Ne.symm hn1eq, S_n, hz]
      rw [hpre]; exact hS_n

/-- One-step state transition `(z, c) \mapsto (z \cdot \mathrm{stepLR}(x₀), \max\{c, m(z)\} - 1)`.
-/
noncomputable def budgetStepState (m : ℝ → ℕ) (P₀ P₁ : Measure X) (z c : ℝ) (x₀ : X) : ℝ × ℝ :=
  (z * stepLR P₀ P₁ x₀, max c (m z : ℝ) - 1)

/-- Definitional unfolding of `budgetStepState`. -/
theorem budgetStepState_def (m : ℝ → ℕ) (P₀ P₁ : Measure X) (z c : ℝ) :
    budgetStepState m P₀ P₁ z c = fun x₀ ↦ (z * stepLR P₀ P₁ x₀, max c (m z : ℝ) - 1) := by
  rfl

/-- Pointwise evaluation of `budgetStepState`. -/
@[simp, grind =]
theorem budgetStepState_apply (m : ℝ → ℕ) (P₀ P₁ : Measure X) (z c : ℝ) (x₀ : X) :
    budgetStepState m P₀ P₁ z c x₀ = (z * stepLR P₀ P₁ x₀, max c (m z : ℝ) - 1) := by rfl

/-- Trajectory-indexed `(z_t, c_t)` test statistic induced by budget selector `m` starting from
`(z₀, c₀)`. -/
noncomputable def budgetState (P₀ P₁ : Measure X) (m : ℝ → ℕ) (z₀ c₀ : ℝ) :
    (t : ℕ) → (Fin t → X) → ℝ × ℝ
  | 0, _ => (z₀, c₀)
  | t + 1, u =>
    let s := budgetState P₀ P₁ m z₀ c₀ t (Fin.init u)
    budgetStepState m P₀ P₁ s.1 s.2 (u (Fin.last t))

/-- Initial state `budgetState P₀ P₁ m z₀ c₀ 0 u = (z₀, c₀)`. -/
@[simp, grind =]
theorem budgetState_zero (P₀ P₁ : Measure X) (m : ℝ → ℕ) (z₀ c₀ : ℝ) (u : Fin 0 → X) :
    budgetState P₀ P₁ m z₀ c₀ 0 u = (z₀, c₀) := by rfl

/-- One-step recursive unfolding of `budgetState`. -/
theorem budgetState_succ (P₀ P₁ : Measure X) (m : ℝ → ℕ) (z₀ c₀ : ℝ) (t : ℕ)
    (u : Fin (t + 1) → X) :
    budgetState P₀ P₁ m z₀ c₀ (t + 1) u =
      let s := budgetState P₀ P₁ m z₀ c₀ t (Fin.init u)
      budgetStepState m P₀ P₁ s.1 s.2 (u (Fin.last t)) := by rfl

/-- Nonnegativity of the tracked likelihood ratio `(budgetState ...).1` when `0 \le z₀`. -/
theorem budgetState_fst_nonneg (P₀ P₁ : Measure X) (m : ℝ → ℕ) {z₀ : ℝ} (hz₀ : 0 ≤ z₀)
    (c₀ : ℝ) : ∀ (t : ℕ) (u : Fin t → X), 0 ≤ (budgetState P₀ P₁ m z₀ c₀ t u).1 := by
  intro t; induction t with
  | zero => intro u; simp [hz₀]
  | succ t ih =>
    intro u; rw [budgetState_succ, budgetStepState_apply]
    exact mul_nonneg (ih (Fin.init u)) (stepLR_nonneg P₀ P₁ _)

/-- Nonnegativity of the tracked sample budget `(budgetState ...).2` when `0 \le c₀` and
`\forall z, 1 \le m z`. -/
theorem budgetState_snd_nonneg (P₀ P₁ : Measure X) {m : ℝ → ℕ} (hm_pos : ∀ z, 1 ≤ m z)
    (z₀ : ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    ∀ (t : ℕ) (u : Fin t → X), 0 ≤ (budgetState P₀ P₁ m z₀ c₀ t u).2 := by
  intro t; induction t with
  | zero => intro u; simp [hc₀]
  | succ t _ =>
    intro u; rw [budgetState_succ, budgetStepState_apply]
    exact sub_nonneg.mpr
      ((by exact_mod_cast hm_pos _ : (1 : ℝ) ≤ (m _ : ℝ)).trans (le_max_right _ _))

/-- Measurability of `budgetState P₀ P₁ m z₀ c₀ t` whenever `m` is measurable. -/
@[fun_prop]
theorem measurable_budgetState (P₀ P₁ : Measure X) {m : ℝ → ℕ} (hm_meas : Measurable m)
    (z₀ c₀ : ℝ) (t : ℕ) : Measurable (budgetState P₀ P₁ m z₀ c₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hinit : Measurable (Fin.init : (Fin (t + 1) → X) → (Fin t → X)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    have hs := ih.comp hinit
    have hs1 := measurable_fst.comp hs; have hs2 := measurable_snd.comp hs
    have hlast : Measurable (fun u : Fin (t + 1) → X ↦ stepLR P₀ P₁ (u (Fin.last t))) :=
      (measurable_stepLR P₀ P₁).comp (measurable_pi_apply (Fin.last t))
    have hm_cast : Measurable (fun u : Fin (t + 1) → X ↦
        ((m (budgetState P₀ P₁ m z₀ c₀ t (Fin.init u)).1 : ℕ) : ℝ)) :=
      measurable_from_top.comp (hm_meas.comp hs1)
    exact (hs1.mul hlast).prodMk ((hs2.max hm_cast).sub measurable_const)

omit [MeasurableSpace X] in
private lemma fin_init_cons {t : ℕ} (x₀ : X) (u : Fin (t + 1) → X) :
    Fin.init (Fin.cons (α := fun _ ↦ X) x₀ u) = Fin.cons (α := fun _ ↦ X) x₀ (Fin.init u) := by
  ext i; refine Fin.cases rfl (fun j ↦ ?_) i; simp [Fin.init]

omit [MeasurableSpace X] in
private lemma fin_cons_last {t : ℕ} (x₀ : X) (u : Fin (t + 1) → X) :
    Fin.cons (α := fun _ ↦ X) x₀ u (Fin.last (t + 1)) = u (Fin.last t) := by
  rw [show (Fin.last (t + 1) : Fin (t + 2)) = (Fin.last t).succ from rfl, Fin.cons_succ]

/-- Shift property of `budgetState` along `Fin.cons x₀ u`. -/
theorem budgetState_cons (P₀ P₁ : Measure X) (m : ℝ → ℕ) (z₀ c₀ : ℝ) (x₀ : X) :
    ∀ (t : ℕ) (u : Fin t → X),
      budgetState P₀ P₁ m z₀ c₀ (t + 1) (Fin.cons x₀ u) =
        budgetState P₀ P₁ m (z₀ * stepLR P₀ P₁ x₀) (max c₀ (m z₀ : ℝ) - 1) t u := by
  intro t; induction t with
  | zero =>
    intro u; rw [budgetState_succ, budgetState_zero, budgetStepState_apply, budgetState_zero]; rfl
  | succ t ih =>
    intro u
    rw [budgetState_succ, fin_init_cons, ih (Fin.init u), budgetState_succ, fin_cons_last]

/-- Budget-tracking stopping rule `\psi_t = 1 - c_t / \max\{c_t, m(z_t)\}` for any measurable
selector `m : \Rbb \to \Nbb_{\ge 1}`. -/
noncomputable def budgetStoppingPolicy (P₀ P₁ : Measure X) (m : ℝ → ℕ)
    (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀) :
    StoppingPolicy X where
  prob t u :=
    let s := budgetState P₀ P₁ m z₀ c₀ t u
    1 - s.2 / max s.2 (m s.1 : ℝ)
  measurable_prob t := by
    have hs := measurable_budgetState P₀ P₁ hm_meas z₀ c₀ t
    have hs2 := measurable_snd.comp hs
    have hm_cast : Measurable (fun u ↦ ((m (budgetState P₀ P₁ m z₀ c₀ t u).1 : ℕ) : ℝ)) :=
      measurable_from_top.comp (hm_meas.comp (measurable_fst.comp hs))
    exact measurable_const.sub (hs2.div (hs2.max hm_cast))
  prob_mem_Icc t u := by
    dsimp only; set s := budgetState P₀ P₁ m z₀ c₀ t u
    have hs2 : 0 ≤ s.2 := budgetState_snd_nonneg P₀ P₁ hm_pos z₀ hc₀ t u
    have hm1 : (1 : ℝ) ≤ (m s.1 : ℝ) := by exact_mod_cast hm_pos s.1
    have hmax_pos : 0 < max s.2 (m s.1 : ℝ) :=
      (zero_lt_one.trans_le hm1).trans_le (le_max_right _ _)
    exact ⟨sub_nonneg.mpr ((div_le_one hmax_pos).mpr (le_max_left _ _)),
      sub_le_self 1 (div_nonneg hs2 hmax_pos.le)⟩

/-- Stage-`t` conditional stopping probability of `budgetStoppingPolicy`. -/
@[simp, grind =]
theorem budgetStoppingPolicy_prob (P₀ P₁ : Measure X) (m : ℝ → ℕ)
    (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (t : ℕ) (u : Fin t → X) :
    (budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀).prob t u =
      let s := budgetState P₀ P₁ m z₀ c₀ t u
      1 - s.2 / max s.2 (m s.1 : ℝ) := by rfl

/-- Initial stopping probability of `budgetStoppingPolicy` at `t = 0`. -/
theorem budgetStoppingPolicy_prob_zero (P₀ P₁ : Measure X) (m : ℝ → ℕ)
    (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (u : Fin 0 → X) :
    (budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀).prob 0 u =
      1 - c₀ / max c₀ (m z₀ : ℝ) := by rfl

/-- Shifting `budgetStoppingPolicy` by `x₀` produces `budgetStoppingPolicy` started from the
updated state `(z₀ \cdot \mathrm{stepLR}(x₀), \max\{c₀, m(z₀)\} - 1)`. -/
theorem shiftStoppingPolicy_budgetStoppingPolicy (P₀ P₁ : Measure X) (m : ℝ → ℕ)
    (hm_meas : Measurable m) (hm_pos : ∀ z, 1 ≤ m z) (z₀ c₀ : ℝ) (hc₀ : 0 ≤ c₀) (x₀ : X) :
    shiftStoppingPolicy (budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos z₀ c₀ hc₀) x₀ =
      budgetStoppingPolicy P₀ P₁ m hm_meas hm_pos (z₀ * stepLR P₀ P₁ x₀)
        (max c₀ (m z₀ : ℝ) - 1)
        (sub_nonneg.mpr ((by exact_mod_cast hm_pos z₀ : (1 : ℝ) ≤ (m z₀ : ℝ)).trans
          (le_max_right _ _))) := by
  ext t u
  rw [shiftStoppingPolicy_prob, budgetStoppingPolicy_prob, budgetStoppingPolicy_prob,
    budgetState_cons]

end OptimalBudgetAndPolicy

end Papers.arxiv_2605_31465
