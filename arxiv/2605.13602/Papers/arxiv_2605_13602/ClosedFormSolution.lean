module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Abeyaratne, Roberto Paroni, Marco
   Picchi Scardaoni, "Surface Growth Driven by an Optimality Criterion", arXiv:2605.13602 (v1),
   https://arxiv.org/abs/2605.13602v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_13602.ConvexityAnalysis
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Analytical Solution for the Baseline Cantilever Case

Formalization of the Lagrangian and Karush--Kuhn--Tucker (KKT) optimality conditions for the
zero-prestrain compliance minimization problem, global optimality sufficiency via convexity,
active-set characterization of optimal height profiles, and the closed-form step-1 analytical
solution under uniform distributed load.

## Main declarations

- `baselineLagrangian`, `IsBaselineKKT`: Lagrangian functional and five-equation KKT optimality
  system for the baseline compliance problem.
- `isBaselineMinimizer_of_isBaselineKKT`, `isGrowthMinimizer_of_isBaselineKKT`: global
  optimality sufficiency theorems showing that any positive KKT profile globally minimizes
  baseline compliance over all admissible profiles.
- `activeGrowthSet`, `baselineKKT_height_eq`, `baselineKKT_uniformLoad_height_eq`: active-set
  formula $h_i(x) = \max\!\big(h_{i-1}(x),\,(36M(x)^2/(E\lambda_i))^{1/4}\big)$ and affine
  specialization under uniform distributed load $M(x) = \frac{p}{2}(\ell - x)^2$.
- `stepOneSlopePlus`, `stepOneSlopeMinus`, `growthCutoff`, `stepOneMultiplier`,
  `stepOneOptimalHeight`, `stepOneOptimalMultiplier`: closed-form step-1 slopes $\alpha_\pm$,
  cutoff $\hat{x}$, Lagrange multipliers $\lambda_1, \mu_1(x)$, and piecewise-affine height
  profile $h_1(x)$.
- `stepOneSlope_quadratic_roots`, `stepOneOptimalHeight_isBaselineKKT`,
  `stepOneOptimalHeight_is_global_minimizer`: quadratic root selection $\alpha_+$, complete KKT
  verification, and global optimality of $h_1(x)$ for $m_1 > m_0 = h_0 \ell > 0$.

## Source correspondence

- Section 6 (`app1`), equations `\label{prob_app}` and `(i)`--`(xvii)` (`arXiv:2605.13602v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_13602

open MeasureTheory Set

/-! ### Auxiliary Fourth-Power and Interval-Integral Helpers -/

private lemma fourth_rpow_pow_four {b : ℝ} (hb : 0 ≤ b) :
    (b ^ (1 / 4 : ℝ)) ^ 4 = b := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
  norm_num

private lemma fourth_rpow_eq_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a = b ^ (1 / 4 : ℝ) ↔ a ^ 4 = b := by
  constructor
  · rintro rfl
    exact fourth_rpow_pow_four hb
  · intro h
    have hpow : a ^ 4 = (b ^ (1 / 4 : ℝ)) ^ 4 := h.trans (fourth_rpow_pow_four hb).symm
    exact (pow_left_inj₀ ha (Real.rpow_nonneg hb _) (by decide)).mp hpow

private lemma le_fourth_rpow_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ b ^ (1 / 4 : ℝ) ↔ a ^ 4 ≤ b := by
  conv_rhs => rw [← fourth_rpow_pow_four hb]
  exact (pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hb _) (by decide)).symm

private lemma intervalIntegrable_congr_Ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (heq : EqOn f g (Ioc a b)) :
    IntervalIntegrable g volume a b := by
  refine ⟨hf.1.congr_fun heq measurableSet_Ioc, ?_⟩
  rw [Ioc_eq_empty (not_lt.mpr hab)]
  exact integrableOn_empty

private lemma integral_linear_sub_zero_to_xhat (α ℓ xhat : ℝ) :
    (∫ x in (0 : ℝ)..xhat, α * (ℓ - x)) = (α / 2) * (ℓ ^ 2 - (ℓ - xhat) ^ 2) := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) xhat,
      HasDerivAt (fun t ↦ -(α / 2) * (ℓ - t) ^ 2) (α * (ℓ - x)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ ℓ - t) (-1) x := by
      have hd : HasDerivAt ((fun _ : ℝ ↦ ℓ) - id) (0 - 1) x :=
        (hasDerivAt_const x ℓ).sub (hasDerivAt_id x)
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by ring)
    exact (((hlin.pow 2).const_mul (-(α / 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x ↦ α * (ℓ - x)) volume 0 xhat :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 xhat
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-! ### Lagrangian and Karush--Kuhn--Tucker Optimality System -/

/-- Lagrangian functional
$\mathcal{L}(h_i, \mu_i, \lambda_i) = \int_0^\ell \frac{12 M(x)^2}{E h_i(x)^3}\,dx
+ \int_0^\ell \mu_i(x)(h_{i-1}(x) - h_i(x))\,dx
+ \lambda_i\left(\int_0^\ell h_i(x)\,dx - m_i\right)$
for the baseline compliance minimization problem. -/
noncomputable def baselineLagrangian (E ℓ mᵢ : ℝ) (M hPrev h μ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..ℓ, baselineComplianceDensity E (M x) (h x)) +
    (∫ x in (0 : ℝ)..ℓ, μ x * (hPrev x - h x)) +
    lam * ((∫ x in (0 : ℝ)..ℓ, h x) - mᵢ)

theorem baselineLagrangian_def (E ℓ mᵢ : ℝ) (M hPrev h μ : ℝ → ℝ) (lam : ℝ) :
    baselineLagrangian E ℓ mᵢ M hPrev h μ lam =
      (∫ x in (0 : ℝ)..ℓ, baselineComplianceDensity E (M x) (h x)) +
        (∫ x in (0 : ℝ)..ℓ, μ x * (hPrev x - h x)) +
        lam * ((∫ x in (0 : ℝ)..ℓ, h x) - mᵢ) :=
  rfl

/-- Karush--Kuhn--Tucker (KKT) optimality conditions for the baseline compliance problem:
stationarity $-\frac{36 M(x)^2}{E h(x)^4} - \mu(x) + \lambda = 0$, primal feasibility
$h_{\mathrm{prev}}(x) - h(x) \le 0$ and $\int_0^\ell h(x)\,dx - m_i = 0$, dual non-negativity
$\mu(x) \ge 0$, and complementary slackness $\mu(x)(h_{\mathrm{prev}}(x) - h(x)) = 0$ on
$[0,\ell]$. -/
def IsBaselineKKT (E ℓ mᵢ : ℝ) (M hPrev h μ : ℝ → ℝ) (lam : ℝ) : Prop :=
  (∀ x ∈ Icc (0 : ℝ) ℓ, -36 * M x ^ 2 / (E * h x ^ 4) - μ x + lam = 0) ∧
  (∀ x ∈ Icc (0 : ℝ) ℓ, hPrev x - h x ≤ 0) ∧
  (∫ x in (0 : ℝ)..ℓ, h x) - mᵢ = 0 ∧
  (∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ μ x) ∧
  ∀ x ∈ Icc (0 : ℝ) ℓ, μ x * (hPrev x - h x) = 0

theorem isBaselineKKT_def (E ℓ mᵢ : ℝ) (M hPrev h μ : ℝ → ℝ) (lam : ℝ) :
    IsBaselineKKT E ℓ mᵢ M hPrev h μ lam ↔
      (∀ x ∈ Icc (0 : ℝ) ℓ, -36 * M x ^ 2 / (E * h x ^ 4) - μ x + lam = 0) ∧
      (∀ x ∈ Icc (0 : ℝ) ℓ, hPrev x - h x ≤ 0) ∧
      (∫ x in (0 : ℝ)..ℓ, h x) - mᵢ = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) ℓ, 0 ≤ μ x) ∧
      ∀ x ∈ Icc (0 : ℝ) ℓ, μ x * (hPrev x - h x) = 0 :=
  Iff.rfl

/-- At any KKT point $(h, \mu, \lambda)$ on $[0,\ell]$ ($0 \le \ell$), complementary slackness and
mass balance eliminate the multiplier terms, so the Lagrangian equals the baseline compliance
objective. -/
theorem baselineLagrangian_eq_compliance_of_isBaselineKKT {E ℓ mᵢ : ℝ} (hℓ : 0 ≤ ℓ)
    {M hPrev h μ : ℝ → ℝ} {lam : ℝ} (hkkt : IsBaselineKKT E ℓ mᵢ M hPrev h μ lam) :
    baselineLagrangian E ℓ mᵢ M hPrev h μ lam =
      ∫ x in (0 : ℝ)..ℓ, baselineComplianceDensity E (M x) (h x) := by
  rcases hkkt with ⟨_, _, hmass, _, hcomp⟩
  have hcompInt : (∫ x in (0 : ℝ)..ℓ, μ x * (hPrev x - h x)) = 0 := by
    have hzero : (∫ x in (0 : ℝ)..ℓ, μ x * (hPrev x - h x)) = ∫ _ in (0 : ℝ)..ℓ, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hℓ] at hx
      exact hcomp x hx
    rw [hzero, intervalIntegral.integral_zero]
  rw [baselineLagrangian_def, hcompInt, hmass]
  ring

private lemma inv_cube_sub_ge_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / b ^ 3 - 1 / a ^ 3 ≥ -3 / a ^ 4 * (b - a) := by
  have hden : 0 < a ^ 4 * b ^ 3 := by positivity
  have hnum : 0 ≤ (b - a) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) := by positivity
  have hdiff : 1 / b ^ 3 - 1 / a ^ 3 - -3 / a ^ 4 * (b - a) =
      (b - a) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) / (a ^ 4 * b ^ 3) := by
    field_simp [ne_of_gt ha, ne_of_gt hb]
    ring
  linarith [div_nonneg hnum (le_of_lt hden)]

/-- Global optimality sufficiency of the KKT system: if $h > 0$ satisfies `IsBaselineKKT` on
$[0,\ell]$ ($0 \le \ell$, $E > 0$), then $h$ globally minimizes the baseline compliance
$\int_0^\ell \frac{12 M(x)^2}{E \tilde{h}(x)^3}\,dx$ over every positive admissible height profile
$\tilde{h}$ satisfying $\int_0^\ell \tilde{h}(x)\,dx = m_i$ and $h_{\mathrm{prev}} \le \tilde{h}$
on $[0,\ell]$. -/
theorem isBaselineMinimizer_of_isBaselineKKT {E ℓ mᵢ : ℝ} (hE : 0 < E) (hℓ : 0 ≤ ℓ)
    {M hPrev h μ : ℝ → ℝ} {lam : ℝ}
    (hkkt : IsBaselineKKT E ℓ mᵢ M hPrev h μ lam)
    (hh_pos : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 < h x)
    (hh_int : IntervalIntegrable h volume 0 ℓ)
    (hobj_h : IntervalIntegrable (fun x ↦ baselineComplianceDensity E (M x) (h x)) volume 0 ℓ)
    {hTilde : ℝ → ℝ}
    (hhTilde_pos : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 < hTilde x)
    (hhTilde_int : IntervalIntegrable hTilde volume 0 ℓ)
    (hobj_hTilde :
      IntervalIntegrable (fun x ↦ baselineComplianceDensity E (M x) (hTilde x)) volume 0 ℓ)
    (hmass_hTilde : (∫ x in (0 : ℝ)..ℓ, hTilde x) = mᵢ)
    (hirrev_hTilde : ∀ x ∈ Icc (0 : ℝ) ℓ, hPrev x ≤ hTilde x) :
    (∫ x in (0 : ℝ)..ℓ, baselineComplianceDensity E (M x) (h x)) ≤
      ∫ x in (0 : ℝ)..ℓ, baselineComplianceDensity E (M x) (hTilde x) := by
  rcases hkkt with ⟨hstat, _, hmass_h, hμ_nonneg, hcomp⟩
  have hpoint : ∀ x ∈ Icc (0 : ℝ) ℓ,
      baselineComplianceDensity E (M x) (h x) - lam * (hTilde x - h x) ≤
        baselineComplianceDensity E (M x) (hTilde x) := by
    intro x hx
    have hhx : 0 < h x := hh_pos x hx
    have hhTx : 0 < hTilde x := hhTilde_pos x hx
    have hconv := inv_cube_sub_ge_tangent hhx hhTx
    have hcoeff : 0 ≤ 12 * M x ^ 2 / E := by positivity
    have hmul := mul_le_mul_of_nonneg_left hconv hcoeff
    have hrewrite :
        (12 * M x ^ 2 / E) * (1 / hTilde x ^ 3 - 1 / h x ^ 3) =
          baselineComplianceDensity E (M x) (hTilde x) -
            baselineComplianceDensity E (M x) (h x) := by
      rw [baselineComplianceDensity_def, baselineComplianceDensity_def]
      field_simp [ne_of_gt hE, ne_of_gt hhx, ne_of_gt hhTx]
    have hgrad :
        (12 * M x ^ 2 / E) * (-3 / h x ^ 4 * (hTilde x - h x)) =
          (-36 * M x ^ 2 / (E * h x ^ 4)) * (hTilde x - h x) := by
      field_simp [ne_of_gt hE, ne_of_gt hhx]
      ring
    have hstat_x : -36 * M x ^ 2 / (E * h x ^ 4) = μ x - lam := by
      linarith [hstat x hx]
    have hcomp_x : μ x * (hTilde x - h x) = μ x * (hTilde x - hPrev x) := by
      have hid : μ x * (hTilde x - h x) =
          μ x * (hTilde x - hPrev x) + μ x * (hPrev x - h x) := by ring
      rw [hid, hcomp x hx, add_zero]
    have hdual_nonneg : 0 ≤ μ x * (hTilde x - hPrev x) :=
      mul_nonneg (hμ_nonneg x hx) (sub_nonneg.mpr (hirrev_hTilde x hx))
    rw [hrewrite, hgrad, hstat_x] at hmul
    have hsplit : (μ x - lam) * (hTilde x - h x) =
        μ x * (hTilde x - h x) - lam * (hTilde x - h x) := by ring
    rw [hsplit, hcomp_x] at hmul
    linarith
  have hint_lhs :
      IntervalIntegrable
        (fun x ↦ baselineComplianceDensity E (M x) (h x) - lam * (hTilde x - h x))
        volume 0 ℓ :=
    hobj_h.sub ((hhTilde_int.sub hh_int).const_mul lam)
  have hint_mono := intervalIntegral.integral_mono_on hℓ hint_lhs hobj_hTilde hpoint
  have hint_sub :
      (∫ x in (0 : ℝ)..ℓ, (baselineComplianceDensity E (M x) (h x) - lam * (hTilde x - h x))) =
        (∫ x in (0 : ℝ)..ℓ, baselineComplianceDensity E (M x) (h x)) -
          lam * ((∫ x in (0 : ℝ)..ℓ, hTilde x) - ∫ x in (0 : ℝ)..ℓ, h x) := by
    rw [intervalIntegral.integral_sub hobj_h ((hhTilde_int.sub hh_int).const_mul lam),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hhTilde_int hh_int]
  rw [hint_sub, hmass_hTilde, sub_eq_zero.mp hmass_h, sub_self, mul_zero, sub_zero] at hint_mono
  exact hint_mono

/-- Packaging `isBaselineMinimizer_of_isBaselineKKT` in terms of `AdmissibleHeights` and
`IsGrowthMinimizer` when $h_{\mathrm{prev}}(x) > 0$ on $[0,\ell]$. -/
theorem isGrowthMinimizer_of_isBaselineKKT {E ℓ mᵢ : ℝ} (hE : 0 < E) (hℓ : 0 ≤ ℓ)
    {M hPrev h μ : ℝ → ℝ} {lam : ℝ}
    (hkkt : IsBaselineKKT E ℓ mᵢ M hPrev h μ lam)
    (hhPrev_pos : ∀ x ∈ Icc (0 : ℝ) ℓ, 0 < hPrev x)
    (hh_int : IntervalIntegrable h volume 0 ℓ)
    (hobj_int : ∀ u ∈ AdmissibleHeights ℓ hPrev mᵢ,
      IntervalIntegrable (fun x ↦ baselineComplianceDensity E (M x) (u x)) volume 0 ℓ) :
    IsGrowthMinimizer ℓ mᵢ
      (fun u ↦ ∫ x in (0 : ℝ)..ℓ, baselineComplianceDensity E (M x) (u x)) hPrev h := by
  have hh_adm : h ∈ AdmissibleHeights ℓ hPrev mᵢ := by
    refine ⟨hh_int, ?_, fun x hx ↦ sub_nonpos.mp (hkkt.2.1 x hx)⟩
    rw [beamMass_def]
    exact sub_eq_zero.mp hkkt.2.2.1
  refine ⟨hh_adm, fun hTilde hhTilde ↦ ?_⟩
  exact isBaselineMinimizer_of_isBaselineKKT hE hℓ hkkt
    (fun x hx ↦ lt_of_lt_of_le (hhPrev_pos x hx) (hh_adm.2.2 x hx))
    hh_int (hobj_int h hh_adm)
    (fun x hx ↦ lt_of_lt_of_le (hhPrev_pos x hx) (hhTilde.2.2 x hx))
    hhTilde.1 (hobj_int hTilde hhTilde) hhTilde.2.1 hhTilde.2.2

/-! ### Active-Set Characterization of KKT Solutions -/

/-- Active growth region $I_i = \{x \in [0,\ell] \mid (36 M(x)^2 / (E \lambda_i))^{1/4} \ge
h_{i-1}(x)\}$ where new material is deposited in the baseline KKT problem. -/
def activeGrowthSet (E ℓ : ℝ) (M hPrev : ℝ → ℝ) (lam : ℝ) : Set ℝ :=
  {x ∈ Icc (0 : ℝ) ℓ | hPrev x ≤ (36 * M x ^ 2 / (E * lam)) ^ (1 / 4 : ℝ)}

theorem activeGrowthSet_def (E ℓ : ℝ) (M hPrev : ℝ → ℝ) (lam : ℝ) :
    activeGrowthSet E ℓ M hPrev lam =
      {x ∈ Icc (0 : ℝ) ℓ | hPrev x ≤ (36 * M x ^ 2 / (E * lam)) ^ (1 / 4 : ℝ)} :=
  rfl

@[simp]
theorem mem_activeGrowthSet_iff {E ℓ lam x : ℝ} {M hPrev : ℝ → ℝ} :
    x ∈ activeGrowthSet E ℓ M hPrev lam ↔
      x ∈ Icc (0 : ℝ) ℓ ∧ hPrev x ≤ (36 * M x ^ 2 / (E * lam)) ^ (1 / 4 : ℝ) :=
  Iff.rfl

/-- On the active growth set $I_i$ (with $E > 0$, $\lambda > 0$, $h(x) > 0$), a KKT solution
satisfies $h(x) = (36 M(x)^2 / (E \lambda))^{1/4}$ and $\mu(x) = 0$. -/
theorem baselineKKT_height_eq_of_mem_activeGrowthSet {E ℓ mᵢ lam x : ℝ}
    (hE : 0 < E) (hlam : 0 < lam) {M hPrev h μ : ℝ → ℝ}
    (hkkt : IsBaselineKKT E ℓ mᵢ M hPrev h μ lam)
    (hh_pos : ∀ y ∈ Icc (0 : ℝ) ℓ, 0 < h y)
    (hx : x ∈ activeGrowthSet E ℓ M hPrev lam) :
    h x = (36 * M x ^ 2 / (E * lam)) ^ (1 / 4 : ℝ) ∧ μ x = 0 := by
  rcases hkkt with ⟨hstat, _, _, hμ_nonneg, hcomp⟩
  rcases hx with ⟨hxIcc, hge⟩
  have hhx : 0 < h x := hh_pos x hxIcc
  have hnonneg : 0 ≤ 36 * M x ^ 2 / (E * lam) := by positivity
  rcases mul_eq_zero.mp (hcomp x hxIcc) with hμ0 | hdiff0
  · have hstat0 : 36 * M x ^ 2 / (E * h x ^ 4) = lam := by
      have hs := hstat x hxIcc
      have hneg : -36 * M x ^ 2 / (E * h x ^ 4) = -(36 * M x ^ 2 / (E * h x ^ 4)) := by ring
      linarith
    have hpow : h x ^ 4 = 36 * M x ^ 2 / (E * lam) := by
      have hmul : 36 * M x ^ 2 = lam * (E * h x ^ 4) :=
        (div_eq_iff (mul_ne_zero hE.ne' (pow_ne_zero 4 hhx.ne'))).mp hstat0
      field_simp [hE.ne', hlam.ne']
      linarith
    exact ⟨(fourth_rpow_eq_iff (le_of_lt hhx) hnonneg).mpr hpow, hμ0⟩
  · have hheq : h x = hPrev x := by linarith
    have hstat_le : 36 * M x ^ 2 / (E * hPrev x ^ 4) ≤ lam := by
      have hμx := hμ_nonneg x hxIcc
      have hs := hstat x hxIcc
      rw [hheq] at hs
      have hneg : -36 * M x ^ 2 / (E * hPrev x ^ 4) =
          -(36 * M x ^ 2 / (E * hPrev x ^ 4)) := by ring
      linarith
    have hpow_ge : 36 * M x ^ 2 / (E * lam) ≤ hPrev x ^ 4 := by
      have hden : 0 < E * hPrev x ^ 4 := by
        rw [← hheq]
        positivity
      have hmul : 36 * M x ^ 2 ≤ lam * (E * hPrev x ^ 4) := (div_le_iff₀ hden).mp hstat_le
      rw [div_le_iff₀ (mul_pos hE hlam)]
      linarith
    have hpow_le : hPrev x ^ 4 ≤ 36 * M x ^ 2 / (E * lam) :=
      (le_fourth_rpow_iff (by rw [← hheq]; exact le_of_lt hhx) hnonneg).mp hge
    have hpow_eq : h x ^ 4 = 36 * M x ^ 2 / (E * lam) := by
      rw [hheq]
      exact le_antisymm hpow_le hpow_ge
    have hh_rpow := (fourth_rpow_eq_iff (le_of_lt hhx) hnonneg).mpr hpow_eq
    have hμ0 : μ x = 0 := by
      have hs := hstat x hxIcc
      rw [hpow_eq] at hs
      have hdiv : 36 * M x ^ 2 / (E * (36 * M x ^ 2 / (E * lam))) = lam := by
        by_cases hMx : M x = 0
        · exfalso
          have h0 : h x ^ 4 = 0 := by rw [hpow_eq, hMx]; ring
          exact pow_ne_zero 4 hhx.ne' h0
        · field_simp [hE.ne', hlam.ne', hMx]
      have hneg : -36 * M x ^ 2 / (E * (36 * M x ^ 2 / (E * lam))) =
          -(36 * M x ^ 2 / (E * (36 * M x ^ 2 / (E * lam)))) := by ring
      linarith
    exact ⟨hh_rpow, hμ0⟩

/-- On the inactive region $[0,\ell] \setminus I_i$, a KKT solution preserves the previous height
profile $h(x) = h_{\mathrm{prev}}(x)$ and satisfies
$\mu(x) = \lambda - \frac{36 M(x)^2}{E h_{\mathrm{prev}}(x)^4}$. -/
theorem baselineKKT_height_eq_of_notMem_activeGrowthSet {E ℓ mᵢ lam x : ℝ}
    (hE : 0 < E) (hlam : 0 < lam) {M hPrev h μ : ℝ → ℝ}
    (hkkt : IsBaselineKKT E ℓ mᵢ M hPrev h μ lam)
    (hh_pos : ∀ y ∈ Icc (0 : ℝ) ℓ, 0 < h y)
    (hxIcc : x ∈ Icc (0 : ℝ) ℓ) (hxNot : x ∉ activeGrowthSet E ℓ M hPrev lam) :
    h x = hPrev x ∧ μ x = lam - 36 * M x ^ 2 / (E * hPrev x ^ 4) := by
  have hlt : (36 * M x ^ 2 / (E * lam)) ^ (1 / 4 : ℝ) < hPrev x := by
    by_contra hle
    exact hxNot ⟨hxIcc, not_lt.mp hle⟩
  rcases hkkt with ⟨hstat, hirrev, _, _, hcomp⟩
  have hhx : 0 < h x := hh_pos x hxIcc
  have hnonneg : 0 ≤ 36 * M x ^ 2 / (E * lam) := by positivity
  have hheq : h x = hPrev x := by
    rcases mul_eq_zero.mp (hcomp x hxIcc) with hμ0 | hdiff0
    · have hstat0 : 36 * M x ^ 2 / (E * h x ^ 4) = lam := by
        have hs := hstat x hxIcc
        have hneg : -36 * M x ^ 2 / (E * h x ^ 4) = -(36 * M x ^ 2 / (E * h x ^ 4)) := by ring
        linarith
      have hpow : h x ^ 4 = 36 * M x ^ 2 / (E * lam) := by
        have hmul : 36 * M x ^ 2 = lam * (E * h x ^ 4) :=
          (div_eq_iff (mul_ne_zero hE.ne' (pow_ne_zero 4 hhx.ne'))).mp hstat0
        field_simp [hE.ne', hlam.ne']
        linarith
      have hhrpow := (fourth_rpow_eq_iff (le_of_lt hhx) hnonneg).mpr hpow
      linarith [hirrev x hxIcc]
    · linarith
  have hμeq : μ x = lam - 36 * M x ^ 2 / (E * hPrev x ^ 4) := by
    have hs := hstat x hxIcc
    rw [hheq] at hs
    have hneg : -36 * M x ^ 2 / (E * hPrev x ^ 4) =
        -(36 * M x ^ 2 / (E * hPrev x ^ 4)) := by ring
    linarith
  exact ⟨hheq, hμeq⟩

/-- Active-set envelope formula `(x)` for any positive baseline KKT solution on $[0,\ell]$:
$h_i(x) = \max\!\big(h_{i-1}(x),\,(36 M(x)^2 / (E \lambda_i))^{1/4}\big)$, equaling
$(36 M(x)^2 / (E \lambda_i))^{1/4}$ on $I_i$ and $h_{i-1}(x)$ on $[0,\ell] \setminus I_i$. -/
theorem baselineKKT_height_eq {E ℓ mᵢ lam x : ℝ}
    (hE : 0 < E) (hlam : 0 < lam) {M hPrev h μ : ℝ → ℝ}
    (hkkt : IsBaselineKKT E ℓ mᵢ M hPrev h μ lam)
    (hh_pos : ∀ y ∈ Icc (0 : ℝ) ℓ, 0 < h y)
    (hxIcc : x ∈ Icc (0 : ℝ) ℓ) :
    h x = max (hPrev x) ((36 * M x ^ 2 / (E * lam)) ^ (1 / 4 : ℝ)) := by
  by_cases hx : x ∈ activeGrowthSet E ℓ M hPrev lam
  · rw [(baselineKKT_height_eq_of_mem_activeGrowthSet hE hlam hkkt hh_pos hx).1,
      max_eq_right hx.2]
  · have hlt : (36 * M x ^ 2 / (E * lam)) ^ (1 / 4 : ℝ) < hPrev x := by
      by_contra hle
      exact hx ⟨hxIcc, not_lt.mp hle⟩
    rw [(baselineKKT_height_eq_of_notMem_activeGrowthSet hE hlam hkkt hh_pos hxIcc hx).1,
      max_eq_left (le_of_lt hlt)]

/-- Closed-form specialization `(xi)` under uniform distributed load
$M(x) = \frac{p}{2}(\ell - x)^2$: $h_i(x) = \left(\frac{9 p^2}{E \lambda_i}\right)^{1/4}(\ell - x)$
for $x \in I_i$, and $h_i(x) = h_{i-1}(x)$ for $x \in [0,\ell] \setminus I_i$. -/
theorem baselineKKT_uniformLoad_height_eq {E p ℓ mᵢ lam x : ℝ}
    (hE : 0 < E) (hlam : 0 < lam) {hPrev h μ : ℝ → ℝ}
    (hkkt : IsBaselineKKT E ℓ mᵢ (uniformLoadMoment p ℓ) hPrev h μ lam)
    (hh_pos : ∀ y ∈ Icc (0 : ℝ) ℓ, 0 < h y)
    (hxIcc : x ∈ Icc (0 : ℝ) ℓ) :
    h x = max (hPrev x) ((9 * p ^ 2 / (E * lam)) ^ (1 / 4 : ℝ) * (ℓ - x)) ∧
      (x ∈ activeGrowthSet E ℓ (uniformLoadMoment p ℓ) hPrev lam →
        h x = (9 * p ^ 2 / (E * lam)) ^ (1 / 4 : ℝ) * (ℓ - x)) ∧
      (x ∉ activeGrowthSet E ℓ (uniformLoadMoment p ℓ) hPrev lam →
        h x = hPrev x) := by
  have hrpow : (36 * (uniformLoadMoment p ℓ x) ^ 2 / (E * lam)) ^ (1 / 4 : ℝ) =
      (9 * p ^ 2 / (E * lam)) ^ (1 / 4 : ℝ) * (ℓ - x) := by
    have hrhs_nonneg : 0 ≤ (9 * p ^ 2 / (E * lam)) ^ (1 / 4 : ℝ) * (ℓ - x) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (sub_nonneg.mpr hxIcc.2)
    have hlhs_nonneg : 0 ≤ 36 * (uniformLoadMoment p ℓ x) ^ 2 / (E * lam) := by positivity
    refine ((fourth_rpow_eq_iff hrhs_nonneg hlhs_nonneg).mpr ?_).symm
    rw [mul_pow, fourth_rpow_pow_four (by positivity), uniformLoadMoment_def]
    field_simp [hE.ne', hlam.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [baselineKKT_height_eq hE hlam hkkt hh_pos hxIcc, hrpow]
  · intro hx
    rw [(baselineKKT_height_eq_of_mem_activeGrowthSet hE hlam hkkt hh_pos hx).1, hrpow]
  · intro hx
    exact (baselineKKT_height_eq_of_notMem_activeGrowthSet hE hlam hkkt hh_pos hxIcc hx).1

/-! ### Closed-Form Step-1 Analytical Solution under Uniform Load -/

/-- Upper root $\alpha_+ = \frac{m_1 + \sqrt{m_1^2 - m_0^2}}{\ell^2}$ of the step-1 mass-balance
quadratic equation `(xiv)`. -/
noncomputable def stepOneSlopePlus (ℓ m₀ m₁ : ℝ) : ℝ :=
  (m₁ + Real.sqrt (m₁ ^ 2 - m₀ ^ 2)) / ℓ ^ 2

theorem stepOneSlopePlus_def (ℓ m₀ m₁ : ℝ) :
    stepOneSlopePlus ℓ m₀ m₁ = (m₁ + Real.sqrt (m₁ ^ 2 - m₀ ^ 2)) / ℓ ^ 2 :=
  rfl

/-- Lower root $\alpha_- = \frac{m_1 - \sqrt{m_1^2 - m_0^2}}{\ell^2}$ of the step-1 mass-balance
quadratic equation `(xiv)`. -/
noncomputable def stepOneSlopeMinus (ℓ m₀ m₁ : ℝ) : ℝ :=
  (m₁ - Real.sqrt (m₁ ^ 2 - m₀ ^ 2)) / ℓ ^ 2

theorem stepOneSlopeMinus_def (ℓ m₀ m₁ : ℝ) :
    stepOneSlopeMinus ℓ m₀ m₁ = (m₁ - Real.sqrt (m₁ ^ 2 - m₀ ^ 2)) / ℓ ^ 2 :=
  rfl

/-- Quadratic root verification and root selection `(xiv)`--`(xv)`: for $0 < \ell$ and
$0 < m_0 < m_1$ (with $m_0 = h_0 \ell$), both $\alpha_+$ and $\alpha_-$ satisfy
$\alpha^2 - \frac{2 m_1}{\ell^2}\alpha + \frac{m_0^2}{\ell^4} = 0$, while only $\alpha_+$ satisfies
the admissibility bound $\alpha \ge h_0 / \ell$ needed for $\hat{x} = \ell - h_0 / \alpha \ge 0$. -/
theorem stepOneSlope_quadratic_roots {ℓ h₀ m₁ : ℝ}
    (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hm : h₀ * ℓ < m₁) :
    let m₀ := h₀ * ℓ
    let αp := stepOneSlopePlus ℓ m₀ m₁
    let αm := stepOneSlopeMinus ℓ m₀ m₁
    αp ^ 2 - (2 * m₁ / ℓ ^ 2) * αp + m₀ ^ 2 / ℓ ^ 4 = 0 ∧
      αm ^ 2 - (2 * m₁ / ℓ ^ 2) * αm + m₀ ^ 2 / ℓ ^ 4 = 0 ∧
      αm < h₀ / ℓ ∧ h₀ / ℓ < αp := by
  dsimp only
  set m₀ := h₀ * ℓ
  have hm₀_pos : 0 < m₀ := mul_pos hh₀ hℓ
  have hdisc_pos : 0 < m₁ ^ 2 - m₀ ^ 2 := by nlinarith
  have hsq : Real.sqrt (m₁ ^ 2 - m₀ ^ 2) ^ 2 = m₁ ^ 2 - m₀ ^ 2 :=
    Real.sq_sqrt (le_of_lt hdisc_pos)
  have hsqrt_pos : 0 < Real.sqrt (m₁ ^ 2 - m₀ ^ 2) := Real.sqrt_pos.mpr hdisc_pos
  have hsqrt_lt : Real.sqrt (m₁ ^ 2 - m₀ ^ 2) < m₁ := by
    have hlt2 : Real.sqrt (m₁ ^ 2 - m₀ ^ 2) ^ 2 < m₁ ^ 2 := by nlinarith
    exact (abs_lt_of_sq_lt_sq' hlt2 (by linarith)).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [stepOneSlopePlus]
    field_simp [hℓ.ne']
    nlinarith [hsq]
  · simp only [stepOneSlopeMinus]
    field_simp [hℓ.ne']
    nlinarith [hsq]
  · simp only [stepOneSlopeMinus]
    have hprod : (m₁ - Real.sqrt (m₁ ^ 2 - m₀ ^ 2)) * (m₁ + Real.sqrt (m₁ ^ 2 - m₀ ^ 2)) =
        m₀ ^ 2 := by nlinarith [hsq]
    have hnum_lt : m₁ - Real.sqrt (m₁ ^ 2 - m₀ ^ 2) < m₀ := by
      have hgt : m₀ < m₁ + Real.sqrt (m₁ ^ 2 - m₀ ^ 2) := by linarith
      nlinarith
    rw [div_lt_div_iff₀ (pow_pos hℓ 2) hℓ]
    have hmul : (m₁ - Real.sqrt (m₁ ^ 2 - m₀ ^ 2)) * ℓ < m₀ * ℓ :=
      mul_lt_mul_of_pos_right hnum_lt hℓ
    have hm₀_eq : m₀ * ℓ = h₀ * ℓ ^ 2 := by dsimp [m₀]; ring
    linarith
  · simp only [stepOneSlopePlus]
    rw [div_lt_div_iff₀ hℓ (pow_pos hℓ 2)]
    have hnum_gt : m₀ < m₁ + Real.sqrt (m₁ ^ 2 - m₀ ^ 2) := by linarith
    have hmul : m₀ * ℓ < (m₁ + Real.sqrt (m₁ ^ 2 - m₀ ^ 2)) * ℓ :=
      mul_lt_mul_of_pos_right hnum_gt hℓ
    have hm₀_eq : m₀ * ℓ = h₀ * ℓ ^ 2 := by dsimp [m₀]; ring
    linarith

private lemma stepOneDenom_pos {ℓ h₀ m₁ : ℝ}
    (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hm : h₀ * ℓ < m₁) :
    0 < m₁ + Real.sqrt (m₁ ^ 2 - (h₀ * ℓ) ^ 2) := by
  have hm₀_pos : 0 < h₀ * ℓ := mul_pos hh₀ hℓ
  have hsqrt : 0 ≤ Real.sqrt (m₁ ^ 2 - (h₀ * ℓ) ^ 2) := Real.sqrt_nonneg _
  linarith

/-- Closed-form step-1 growth front $\hat{x} = \left(1 - \frac{m_0}{m_1 + \sqrt{m_1^2 - m_0^2}}
\right)\ell$ with $m_0 = h_0 \ell$ `(xvii)`. -/
noncomputable def growthCutoff (ℓ h₀ m₁ : ℝ) : ℝ :=
  (1 - (h₀ * ℓ) / (m₁ + Real.sqrt (m₁ ^ 2 - (h₀ * ℓ) ^ 2))) * ℓ

theorem growthCutoff_def (ℓ h₀ m₁ : ℝ) :
    growthCutoff ℓ h₀ m₁ =
      (1 - (h₀ * ℓ) / (m₁ + Real.sqrt (m₁ ^ 2 - (h₀ * ℓ) ^ 2))) * ℓ :=
  rfl

/-- Closed-form step-1 Lagrange multiplier
$\lambda_1 = \frac{9 p^2}{E \alpha_+^4} = \frac{9 p^2 \ell^8}{E (m_1 + \sqrt{m_1^2 - m_0^2})^4}$
`(xv)`. -/
noncomputable def stepOneMultiplier (E p ℓ h₀ m₁ : ℝ) : ℝ :=
  9 * p ^ 2 / (E * (stepOneSlopePlus ℓ (h₀ * ℓ) m₁) ^ 4)

theorem stepOneMultiplier_def (E p ℓ h₀ m₁ : ℝ) :
    stepOneMultiplier E p ℓ h₀ m₁ =
      9 * p ^ 2 / (E * (stepOneSlopePlus ℓ (h₀ * ℓ) m₁) ^ 4) :=
  rfl

/-- Exact fourth-root identity `(xv)`:
$\left(\frac{9 p^2}{E \lambda_1}\right)^{1/4}
= \frac{m_1 + \sqrt{m_1^2 - m_0^2}}{\ell^2} = \alpha_+$
for $E > 0$, $p \ne 0$, $\ell > 0$, $h_0 > 0$, and $m_1 > h_0 \ell$. -/
theorem stepOneMultiplier_rpow_eq {E p ℓ h₀ m₁ : ℝ}
    (hE : 0 < E) (hp : p ≠ 0) (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hm : h₀ * ℓ < m₁) :
    (9 * p ^ 2 / (E * stepOneMultiplier E p ℓ h₀ m₁)) ^ (1 / 4 : ℝ) =
      stepOneSlopePlus ℓ (h₀ * ℓ) m₁ := by
  have hαp : 0 < stepOneSlopePlus ℓ (h₀ * ℓ) m₁ := by
    have h := (stepOneSlope_quadratic_roots hℓ hh₀ hm).2.2.2
    exact lt_trans (div_pos hh₀ hℓ) h
  have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
  have hlam_pos : 0 < stepOneMultiplier E p ℓ h₀ m₁ := by
    rw [stepOneMultiplier_def]
    positivity
  refine ((fourth_rpow_eq_iff (le_of_lt hαp) (by positivity)).mpr ?_).symm
  rw [stepOneMultiplier_def]
  field_simp [hE.ne', hp2.ne', hαp.ne']

/-- Relation `(xiii)` between the growth cutoff $\hat{x}$ and the Lagrange multiplier $\lambda_1$:
$\hat{x} = \ell - h_0 \left(\frac{E \lambda_1}{9 p^2}\right)^{1/4}$. -/
theorem growthCutoff_eq_sub_rpow {E p ℓ h₀ m₁ : ℝ}
    (hE : 0 < E) (hp : p ≠ 0) (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hm : h₀ * ℓ < m₁) :
    growthCutoff ℓ h₀ m₁ =
      ℓ - h₀ * (E * stepOneMultiplier E p ℓ h₀ m₁ / (9 * p ^ 2)) ^ (1 / 4 : ℝ) := by
  have hαp : 0 < stepOneSlopePlus ℓ (h₀ * ℓ) m₁ := by
    have h := (stepOneSlope_quadratic_roots hℓ hh₀ hm).2.2.2
    exact lt_trans (div_pos hh₀ hℓ) h
  have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
  have hlam_pos : 0 < stepOneMultiplier E p ℓ h₀ m₁ := by
    rw [stepOneMultiplier_def]
    positivity
  have hrpow : (E * stepOneMultiplier E p ℓ h₀ m₁ / (9 * p ^ 2)) ^ (1 / 4 : ℝ) =
      (stepOneSlopePlus ℓ (h₀ * ℓ) m₁)⁻¹ := by
    refine ((fourth_rpow_eq_iff (inv_nonneg.mpr (le_of_lt hαp)) (by positivity)).mpr ?_).symm
    rw [stepOneMultiplier_def, inv_pow]
    field_simp [hE.ne', hp2.ne', hαp.ne']
  rw [hrpow, growthCutoff_def, stepOneSlopePlus_def]
  have hden := stepOneDenom_pos hℓ hh₀ hm
  field_simp [hℓ.ne', hden.ne']

/-- Interior location of the growth front $\hat{x} \in (0, \ell)$ whenever $0 < \ell$, $0 < h_0$,
and $m_0 = h_0 \ell < m_1$. -/
theorem growthCutoff_mem_Ioo {ℓ h₀ m₁ : ℝ}
    (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hm : h₀ * ℓ < m₁) :
    growthCutoff ℓ h₀ m₁ ∈ Ioo (0 : ℝ) ℓ := by
  have hm₀_pos : 0 < h₀ * ℓ := mul_pos hh₀ hℓ
  have hsqrt : 0 ≤ Real.sqrt (m₁ ^ 2 - (h₀ * ℓ) ^ 2) := Real.sqrt_nonneg _
  have hden_gt : h₀ * ℓ < m₁ + Real.sqrt (m₁ ^ 2 - (h₀ * ℓ) ^ 2) := by linarith
  have hden_pos := stepOneDenom_pos hℓ hh₀ hm
  have hratio_pos : 0 < (h₀ * ℓ) / (m₁ + Real.sqrt (m₁ ^ 2 - (h₀ * ℓ) ^ 2)) :=
    div_pos hm₀_pos hden_pos
  have hratio_lt : (h₀ * ℓ) / (m₁ + Real.sqrt (m₁ ^ 2 - (h₀ * ℓ) ^ 2)) < 1 :=
    (div_lt_one hden_pos).mpr hden_gt
  rw [growthCutoff_def, mem_Ioo]
  constructor
  · exact mul_pos (sub_pos.mpr hratio_lt) hℓ
  · nlinarith

/-- Closed-form step-1 optimal height profile `(xvi)` for a uniform initial cross-section $h_0$:
$$h_1(x) = \begin{cases}
h_0 \frac{m_1 + \sqrt{m_1^2 - m_0^2}}{m_0}\frac{\ell - x}{\ell} & 0 \le x \le \hat{x},\\
h_0 & \hat{x} < x \le \ell.
\end{cases}$$ -/
noncomputable def stepOneOptimalHeight (ℓ h₀ m₁ x : ℝ) : ℝ :=
  if x ≤ growthCutoff ℓ h₀ m₁ then
    h₀ * ((m₁ + Real.sqrt (m₁ ^ 2 - (h₀ * ℓ) ^ 2)) / (h₀ * ℓ)) * ((ℓ - x) / ℓ)
  else
    h₀

theorem stepOneOptimalHeight_def (ℓ h₀ m₁ x : ℝ) :
    stepOneOptimalHeight ℓ h₀ m₁ x =
      if x ≤ growthCutoff ℓ h₀ m₁ then
        h₀ * ((m₁ + Real.sqrt (m₁ ^ 2 - (h₀ * ℓ) ^ 2)) / (h₀ * ℓ)) * ((ℓ - x) / ℓ)
      else
        h₀ :=
  rfl

/-- Associated step-1 dual Lagrange multiplier
$\mu_1(x) = \max\!\left(0,\, \lambda_1 - \frac{36 M(x)^2}{E h_0^4}\right)$ vanishing on
$[0, \hat{x}]$ and positive on $(\hat{x}, \ell]$. -/
noncomputable def stepOneOptimalMultiplier (E p ℓ h₀ m₁ x : ℝ) : ℝ :=
  max 0 (stepOneMultiplier E p ℓ h₀ m₁ - 36 * (uniformLoadMoment p ℓ x) ^ 2 / (E * h₀ ^ 4))

theorem stepOneOptimalMultiplier_def (E p ℓ h₀ m₁ x : ℝ) :
    stepOneOptimalMultiplier E p ℓ h₀ m₁ x =
      max 0 (stepOneMultiplier E p ℓ h₀ m₁ - 36 * (uniformLoadMoment p ℓ x) ^ 2 / (E * h₀ ^ 4)) :=
  rfl

private lemma stepOneOptimalHeight_eq_slope_mul {ℓ h₀ m₁ x : ℝ}
    (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hx : x ≤ growthCutoff ℓ h₀ m₁) :
    stepOneOptimalHeight ℓ h₀ m₁ x = stepOneSlopePlus ℓ (h₀ * ℓ) m₁ * (ℓ - x) := by
  simp only [stepOneOptimalHeight_def, hx, ↓reduceIte, stepOneSlopePlus_def]
  field_simp [hℓ.ne', hh₀.ne']

private lemma stepOneOptimalHeight_at_cutoff {ℓ h₀ m₁ : ℝ}
    (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hm : h₀ * ℓ < m₁) :
    stepOneOptimalHeight ℓ h₀ m₁ (growthCutoff ℓ h₀ m₁) = h₀ := by
  rw [stepOneOptimalHeight_eq_slope_mul hℓ hh₀ le_rfl, growthCutoff_def, stepOneSlopePlus_def]
  have hden := stepOneDenom_pos hℓ hh₀ hm
  have hden' : m₁ + Real.sqrt (m₁ ^ 2 - h₀ ^ 2 * ℓ ^ 2) ≠ 0 := by
    convert hden.ne' using 3
    ring
  field_simp [hℓ.ne', hden']
  ring

private lemma growthCutoff_eq_sub_div_slope {ℓ h₀ m₁ : ℝ}
    (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hm : h₀ * ℓ < m₁) :
    growthCutoff ℓ h₀ m₁ = ℓ - h₀ / stepOneSlopePlus ℓ (h₀ * ℓ) m₁ := by
  rw [growthCutoff_def, stepOneSlopePlus_def]
  have hden := stepOneDenom_pos hℓ hh₀ hm
  have hden' : m₁ + Real.sqrt (m₁ ^ 2 - h₀ ^ 2 * ℓ ^ 2) ≠ 0 := by
    convert hden.ne' using 3
    ring
  field_simp [hℓ.ne', hden']

/-- Non-ablation bound $h_0 \le h_1(x)$ on $[0,\ell]$ for the closed-form step-1 profile. -/
theorem stepOneOptimalHeight_ge {ℓ h₀ m₁ x : ℝ}
    (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hm : h₀ * ℓ < m₁) :
    h₀ ≤ stepOneOptimalHeight ℓ h₀ m₁ x := by
  by_cases hx : x ≤ growthCutoff ℓ h₀ m₁
  · have hαp : 0 < stepOneSlopePlus ℓ (h₀ * ℓ) m₁ := by
      have h := (stepOneSlope_quadratic_roots hℓ hh₀ hm).2.2.2
      exact lt_trans (div_pos hh₀ hℓ) h
    calc h₀ = stepOneOptimalHeight ℓ h₀ m₁ (growthCutoff ℓ h₀ m₁) :=
          (stepOneOptimalHeight_at_cutoff hℓ hh₀ hm).symm
      _ = stepOneSlopePlus ℓ (h₀ * ℓ) m₁ * (ℓ - growthCutoff ℓ h₀ m₁) :=
          stepOneOptimalHeight_eq_slope_mul hℓ hh₀ le_rfl
      _ ≤ stepOneSlopePlus ℓ (h₀ * ℓ) m₁ * (ℓ - x) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hαp)
      _ = stepOneOptimalHeight ℓ h₀ m₁ x :=
          (stepOneOptimalHeight_eq_slope_mul hℓ hh₀ hx).symm
  · simp [stepOneOptimalHeight_def, hx]

/-- Interval integrability of `stepOneOptimalHeight ℓ h₀ m₁` on $[0,\ell]$. -/
theorem intervalIntegrable_stepOneOptimalHeight {ℓ h₀ m₁ : ℝ}
    (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hm : h₀ * ℓ < m₁) :
    IntervalIntegrable (stepOneOptimalHeight ℓ h₀ m₁) volume 0 ℓ := by
  set xhat := growthCutoff ℓ h₀ m₁
  have hxhat := growthCutoff_mem_Ioo hℓ hh₀ hm
  have hint1 : IntervalIntegrable (stepOneOptimalHeight ℓ h₀ m₁) volume 0 xhat := by
    have hbase : IntervalIntegrable (fun x ↦ stepOneSlopePlus ℓ (h₀ * ℓ) m₁ * (ℓ - x))
        volume 0 xhat :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 xhat
    refine intervalIntegrable_congr_Ioc (le_of_lt hxhat.1) hbase fun x hx ↦ ?_
    exact (stepOneOptimalHeight_eq_slope_mul hℓ hh₀ hx.2).symm
  have hint2 : IntervalIntegrable (stepOneOptimalHeight ℓ h₀ m₁) volume xhat ℓ := by
    have hbase : IntervalIntegrable (fun _ : ℝ ↦ h₀) volume xhat ℓ := intervalIntegrable_const
    refine intervalIntegrable_congr_Ioc (le_of_lt hxhat.2) hbase fun x hx ↦ ?_
    have hnot : ¬ x ≤ growthCutoff ℓ h₀ m₁ := not_le.mpr hx.1
    simp [stepOneOptimalHeight_def, hnot]
  exact hint1.trans hint2

/-- Active-set characterization `(xii)` for $i = 1$:
$I_1 = \left\{x \in [0,\ell] \;\middle|\; \left(\frac{9 p^2}{E \lambda_1}\right)^{1/4}(\ell - x)
\ge h_0\right\} = [0, \hat{x}]$. -/
theorem stepOneOptimalHeight_activeGrowthSet {E p ℓ h₀ m₁ : ℝ}
    (hE : 0 < E) (hp : p ≠ 0) (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hm : h₀ * ℓ < m₁) :
    activeGrowthSet E ℓ (uniformLoadMoment p ℓ) (fun _ ↦ h₀)
        (stepOneMultiplier E p ℓ h₀ m₁) =
      Icc (0 : ℝ) (growthCutoff ℓ h₀ m₁) := by
  have hαp : 0 < stepOneSlopePlus ℓ (h₀ * ℓ) m₁ := by
    have h := (stepOneSlope_quadratic_roots hℓ hh₀ hm).2.2.2
    exact lt_trans (div_pos hh₀ hℓ) h
  have hlam_pos : 0 < stepOneMultiplier E p ℓ h₀ m₁ := by
    rw [stepOneMultiplier_def]
    have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
    positivity
  have hrpow_on : ∀ {x : ℝ}, x ≤ ℓ →
      (36 * (uniformLoadMoment p ℓ x) ^ 2 /
        (E * stepOneMultiplier E p ℓ h₀ m₁)) ^ (1 / 4 : ℝ) =
      stepOneSlopePlus ℓ (h₀ * ℓ) m₁ * (ℓ - x) := by
    intro x hxℓ
    have hrhs_nonneg : 0 ≤ stepOneSlopePlus ℓ (h₀ * ℓ) m₁ * (ℓ - x) :=
      mul_nonneg (le_of_lt hαp) (sub_nonneg.mpr hxℓ)
    refine ((fourth_rpow_eq_iff hrhs_nonneg (by positivity)).mpr ?_).symm
    rw [mul_pow, stepOneMultiplier_def, uniformLoadMoment_def]
    field_simp [hE.ne', hp, hαp.ne']
    ring
  ext x
  simp only [mem_activeGrowthSet_iff, mem_Icc]
  constructor
  · rintro ⟨⟨hx0, hxℓ⟩, hge⟩
    refine ⟨hx0, ?_⟩
    rw [hrpow_on hxℓ] at hge
    have hsub : h₀ / stepOneSlopePlus ℓ (h₀ * ℓ) m₁ ≤ ℓ - x :=
      (div_le_iff₀' hαp).mpr hge
    have hxhat_eq := growthCutoff_eq_sub_div_slope hℓ hh₀ hm
    linarith
  · rintro ⟨hx0, hxxhat⟩
    have hxhat := growthCutoff_mem_Ioo hℓ hh₀ hm
    have hxℓ : x ≤ ℓ := le_trans hxxhat (le_of_lt hxhat.2)
    refine ⟨⟨hx0, hxℓ⟩, ?_⟩
    have hge_h : h₀ ≤ stepOneSlopePlus ℓ (h₀ * ℓ) m₁ * (ℓ - x) := by
      have h := stepOneOptimalHeight_ge hℓ hh₀ hm (x := x)
      rwa [stepOneOptimalHeight_eq_slope_mul hℓ hh₀ hxxhat] at h
    rwa [hrpow_on hxℓ]

/-- Exact mass-conservation identity `(iv)` for the closed-form step-1 profile:
$\int_0^\ell h_1(x)\,dx = m_1$. -/
theorem beamMass_stepOneOptimalHeight {ℓ h₀ m₁ : ℝ}
    (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hm : h₀ * ℓ < m₁) :
    beamMass ℓ (stepOneOptimalHeight ℓ h₀ m₁) = m₁ := by
  set xhat := growthCutoff ℓ h₀ m₁
  set αp := stepOneSlopePlus ℓ (h₀ * ℓ) m₁
  have hxhat := growthCutoff_mem_Ioo hℓ hh₀ hm
  have hint1 : IntervalIntegrable (stepOneOptimalHeight ℓ h₀ m₁) volume 0 xhat := by
    have hbase : IntervalIntegrable (fun x ↦ αp * (ℓ - x)) volume 0 xhat :=
      (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 xhat
    refine intervalIntegrable_congr_Ioc (le_of_lt hxhat.1) hbase fun x hx ↦ ?_
    exact (stepOneOptimalHeight_eq_slope_mul hℓ hh₀ hx.2).symm
  have hint2 : IntervalIntegrable (stepOneOptimalHeight ℓ h₀ m₁) volume xhat ℓ := by
    have hbase : IntervalIntegrable (fun _ : ℝ ↦ h₀) volume xhat ℓ := intervalIntegrable_const
    refine intervalIntegrable_congr_Ioc (le_of_lt hxhat.2) hbase fun x hx ↦ ?_
    have hnot : ¬ x ≤ growthCutoff ℓ h₀ m₁ := not_le.mpr hx.1
    simp [stepOneOptimalHeight_def, hnot]
  rw [beamMass_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hi1 : (∫ x in (0 : ℝ)..xhat, stepOneOptimalHeight ℓ h₀ m₁ x) =
      (αp / 2) * (ℓ ^ 2 - (ℓ - xhat) ^ 2) := by
    have heq : (∫ x in (0 : ℝ)..xhat, stepOneOptimalHeight ℓ h₀ m₁ x) =
        ∫ x in (0 : ℝ)..xhat, αp * (ℓ - x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (le_of_lt hxhat.1)] at hx
      exact stepOneOptimalHeight_eq_slope_mul hℓ hh₀ hx.2
    rw [heq, integral_linear_sub_zero_to_xhat]
  have hi2 : (∫ x in xhat..ℓ, stepOneOptimalHeight ℓ h₀ m₁ x) = (ℓ - xhat) * h₀ := by
    have heq : (∫ x in xhat..ℓ, stepOneOptimalHeight ℓ h₀ m₁ x) = ∫ _ in xhat..ℓ, h₀ := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
      rw [uIoc_of_le (le_of_lt hxhat.2)] at hx
      have hnot : ¬ x ≤ growthCutoff ℓ h₀ m₁ := not_le.mpr hx.1
      simp [stepOneOptimalHeight_def, hnot]
    rw [heq, intervalIntegral.integral_const, smul_eq_mul]
  rw [hi1, hi2]
  have hαp_pos : 0 < αp := lt_trans (div_pos hh₀ hℓ)
    (stepOneSlope_quadratic_roots hℓ hh₀ hm).2.2.2
  have hdiff_xhat : ℓ - xhat = h₀ / αp := by
    linarith [growthCutoff_eq_sub_div_slope hℓ hh₀ hm]
  rw [hdiff_xhat]
  have hquad := (stepOneSlope_quadratic_roots hℓ hh₀ hm).1
  change αp ^ 2 - 2 * m₁ / ℓ ^ 2 * αp + (h₀ * ℓ) ^ 2 / ℓ ^ 4 = 0 at hquad
  field_simp [hℓ.ne'] at hquad
  field_simp [hαp_pos.ne', hℓ.ne']
  linarith [hquad]

/-- Complete KKT verification for the closed-form step-1 profile `stepOneOptimalHeight ℓ h₀ m₁`,
multiplier `stepOneMultiplier E p ℓ h₀ m₁`, and dual function
`stepOneOptimalMultiplier E p ℓ h₀ m₁`. -/
theorem stepOneOptimalHeight_isBaselineKKT {E p ℓ h₀ m₁ : ℝ}
    (hE : 0 < E) (hp : p ≠ 0) (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hm : h₀ * ℓ < m₁) :
    IsBaselineKKT E ℓ m₁ (uniformLoadMoment p ℓ) (fun _ ↦ h₀)
      (stepOneOptimalHeight ℓ h₀ m₁)
      (stepOneOptimalMultiplier E p ℓ h₀ m₁)
      (stepOneMultiplier E p ℓ h₀ m₁) := by
  set xhat := growthCutoff ℓ h₀ m₁
  set αp := stepOneSlopePlus ℓ (h₀ * ℓ) m₁
  set lam := stepOneMultiplier E p ℓ h₀ m₁
  have hαp_pos : 0 < αp := lt_trans (div_pos hh₀ hℓ)
    (stepOneSlope_quadratic_roots hℓ hh₀ hm).2.2.2
  have hxhat := growthCutoff_mem_Ioo hℓ hh₀ hm
  have hdiff_xhat : ℓ - xhat = h₀ / αp := by
    linarith [growthCutoff_eq_sub_div_slope hℓ hh₀ hm]
  have hμ_zero_on : ∀ x ≤ xhat, stepOneOptimalMultiplier E p ℓ h₀ m₁ x = 0 := by
    intro x hx
    rw [stepOneOptimalMultiplier_def, max_eq_left_iff, sub_nonpos]
    have hge_diff : h₀ / αp ≤ ℓ - x := by linarith
    have hge_mul : h₀ ≤ αp * (ℓ - x) := (div_le_iff₀' hαp_pos).mp hge_diff
    have hpow4 : h₀ ^ 4 ≤ αp ^ 4 * (ℓ - x) ^ 4 := by
      have h1 : h₀ ^ 4 ≤ (αp * (ℓ - x)) ^ 4 :=
        pow_le_pow_left₀ (le_of_lt hh₀) hge_mul 4
      linarith [mul_pow αp (ℓ - x) 4]
    rw [stepOneMultiplier_def, uniformLoadMoment_def]
    have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
    have hden1 : 0 < E * αp ^ 4 := by positivity
    have hden2 : 0 < E * h₀ ^ 4 := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hmul : 9 * p ^ 2 * (E * h₀ ^ 4) ≤ 9 * p ^ 2 * (E * (αp ^ 4 * (ℓ - x) ^ 4)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpow4 (le_of_lt hE)) (by positivity)
    linarith [show 36 * ((p / 2) * (ℓ - x) ^ 2) ^ 2 * (E * αp ^ 4) =
      9 * p ^ 2 * (E * (αp ^ 4 * (ℓ - x) ^ 4)) by ring]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hxIcc
    by_cases hx : x ≤ xhat
    · have hhx : stepOneOptimalHeight ℓ h₀ m₁ x = αp * (ℓ - x) :=
        stepOneOptimalHeight_eq_slope_mul hℓ hh₀ hx
      have hsub_pos : 0 < ℓ - x := by linarith [hxhat.2]
      rw [hμ_zero_on x hx, hhx, uniformLoadMoment_def]
      have hlam_eq : lam = 9 * p ^ 2 / (E * αp ^ 4) := rfl
      rw [hlam_eq]
      field_simp [hE.ne', hαp_pos.ne', hsub_pos.ne']
      ring
    · have hnot : ¬ x ≤ growthCutoff ℓ h₀ m₁ := hx
      have hhx : stepOneOptimalHeight ℓ h₀ m₁ x = h₀ := by
        simp [stepOneOptimalHeight_def, hnot]
      have hlt_diff : ℓ - x < h₀ / αp := by linarith [not_le.mp hx]
      have hlt_mul : αp * (ℓ - x) < h₀ := (lt_div_iff₀' hαp_pos).mp hlt_diff
      have hnonneg_sub : 0 ≤ ℓ - x := sub_nonneg.mpr hxIcc.2
      have hpow4 : αp ^ 4 * (ℓ - x) ^ 4 ≤ h₀ ^ 4 := by
        have h1 : (αp * (ℓ - x)) ^ 4 ≤ h₀ ^ 4 :=
          pow_le_pow_left₀ (mul_nonneg (le_of_lt hαp_pos) hnonneg_sub) (le_of_lt hlt_mul) 4
        linarith [mul_pow αp (ℓ - x) 4]
      have hμ_ge : 0 ≤ lam - 36 * (uniformLoadMoment p ℓ x) ^ 2 / (E * h₀ ^ 4) := by
        rw [sub_nonneg]
        dsimp only [lam]
        rw [stepOneMultiplier_def, uniformLoadMoment_def]
        have hden1 : 0 < E * h₀ ^ 4 := by positivity
        have hden2 : 0 < E * αp ^ 4 := by positivity
        rw [div_le_div_iff₀ hden1 hden2]
        have hmul : 9 * p ^ 2 * (E * (αp ^ 4 * (ℓ - x) ^ 4)) ≤ 9 * p ^ 2 * (E * h₀ ^ 4) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow4 (le_of_lt hE)) (by positivity)
        linarith [show 36 * ((p / 2) * (ℓ - x) ^ 2) ^ 2 * (E * αp ^ 4) =
          9 * p ^ 2 * (E * (αp ^ 4 * (ℓ - x) ^ 4)) by ring]
      rw [stepOneOptimalMultiplier_def, max_eq_right hμ_ge, hhx]
      ring
  · intro x _
    exact sub_nonpos.mpr (stepOneOptimalHeight_ge hℓ hh₀ hm)
  · exact sub_eq_zero.mpr (beamMass_stepOneOptimalHeight hℓ hh₀ hm)
  · intro x _
    rw [stepOneOptimalMultiplier_def]
    exact le_max_left _ _
  · intro x _
    by_cases hx : x ≤ xhat
    · rw [hμ_zero_on x hx, zero_mul]
    · have hnot : ¬ x ≤ growthCutoff ℓ h₀ m₁ := hx
      have hhx : stepOneOptimalHeight ℓ h₀ m₁ x = h₀ := by
        simp [stepOneOptimalHeight_def, hnot]
      rw [hhx, sub_self, mul_zero]

private lemma intervalIntegrable_baselineCompliance_uniformLoad {E p ℓ h₀ m₁ : ℝ}
    (hE : 0 < E) (hℓ : 0 ≤ ℓ) (hh₀ : 0 < h₀)
    {u : ℝ → ℝ} (hu : u ∈ AdmissibleHeights ℓ (fun _ ↦ h₀) m₁) :
    IntervalIntegrable
      (fun x ↦ baselineComplianceDensity E (uniformLoadMoment p ℓ x) (u x)) volume 0 ℓ := by
  refine ⟨?_, ?_⟩
  · have hM_meas : AEStronglyMeasurable
        (fun x ↦ 12 * (uniformLoadMoment p ℓ x) ^ 2) (volume.restrict (Ioc 0 ℓ)) :=
      (continuous_const.mul ((continuous_const.mul
        ((continuous_const.sub continuous_id).pow 2)).pow 2)).aestronglyMeasurable
    have hinv_meas : AEStronglyMeasurable
        (fun x ↦ (E * u x ^ 3)⁻¹) (volume.restrict (Ioc 0 ℓ)) :=
      (((measurable_const.mul (measurable_id.pow_const 3)).inv).comp_aemeasurable
        hu.1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable
        (fun x ↦ baselineComplianceDensity E (uniformLoadMoment p ℓ x) (u x))
        (volume.restrict (Ioc 0 ℓ)) := by
      have hfun : (fun x ↦ baselineComplianceDensity E (uniformLoadMoment p ℓ x) (u x)) =
          ((fun x ↦ 12 * (uniformLoadMoment p ℓ x) ^ 2) * fun x ↦ (E * u x ^ 3)⁻¹) := by
        ext x
        simp [baselineComplianceDensity_def, div_eq_mul_inv]
      rw [hfun]
      exact hM_meas.mul hinv_meas
    have hconst : IntegrableOn
        (fun _ : ℝ ↦ 12 * ((|p| / 2) * ℓ ^ 2) ^ 2 / (E * h₀ ^ 3)) (Ioc 0 ℓ) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hconst.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
    have hxIcc : x ∈ Icc (0 : ℝ) ℓ := Ioc_subset_Icc_self hx
    have hux_ge : h₀ ≤ u x := hu.2.2 x hxIcc
    have hux_pos : 0 < u x := lt_of_lt_of_le hh₀ hux_ge
    have hsub_le : ℓ - x ≤ ℓ := by linarith [hxIcc.1]
    have hsub_nonneg : 0 ≤ ℓ - x := sub_nonneg.mpr hxIcc.2
    have hsq_le : (ℓ - x) ^ 2 ≤ ℓ ^ 2 := sq_le_sq' (by linarith) hsub_le
    have hM_le : |uniformLoadMoment p ℓ x| ≤ (|p| / 2) * ℓ ^ 2 := by
      rw [uniformLoadMoment_def, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (sq_nonneg (ℓ - x))]
      exact mul_le_mul_of_nonneg_left hsq_le (div_nonneg (abs_nonneg p) (by norm_num))
    have hM2_le : (uniformLoadMoment p ℓ x) ^ 2 ≤ ((|p| / 2) * ℓ ^ 2) ^ 2 := by
      rw [← sq_abs (uniformLoadMoment p ℓ x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hM_le 2
    rw [baselineComplianceDensity_def, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (by positivity : 0 ≤ 12 * (uniformLoadMoment p ℓ x) ^ 2),
      abs_of_pos (mul_pos hE (pow_pos hux_pos 3))]
    exact div_le_div₀ (by positivity) (by linarith)
      (mul_pos hE (pow_pos hh₀ 3))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hh₀) hux_ge 3) (le_of_lt hE))
  · rw [Ioc_eq_empty (not_lt.mpr hℓ)]
    exact integrableOn_empty

/-- Global optimality of the closed-form step-1 profile `stepOneOptimalHeight ℓ h₀ m₁`: for every
$E > 0$, $p \ne 0$, $\ell > 0$, $h_0 > 0$, and $m_1 > h_0 \ell$, the piecewise-affine profile
$h_1(x)$ globally minimizes the baseline mean compliance (both in density form and as the coupled
2D functional `oneLayerMeanCompliance`) over the entire admissible set
`AdmissibleHeights ℓ (fun _ ↦ h₀) m₁`. -/
theorem stepOneOptimalHeight_is_global_minimizer {E p ℓ h₀ m₁ : ℝ}
    (hE : 0 < E) (hp : p ≠ 0) (hℓ : 0 < ℓ) (hh₀ : 0 < h₀) (hm : h₀ * ℓ < m₁) :
    IsGrowthMinimizer ℓ m₁
      (fun u ↦ ∫ x in (0 : ℝ)..ℓ, baselineComplianceDensity E (uniformLoadMoment p ℓ x) (u x))
      (fun _ ↦ h₀) (stepOneOptimalHeight ℓ h₀ m₁) ∧
    IsGrowthMinimizer ℓ m₁
      (oneLayerMeanCompliance E ℓ (uniformLoadMoment p ℓ) (fun _ ↦ h₀) (fun _ ↦ 0) (fun _ ↦ 0))
      (fun _ ↦ h₀) (stepOneOptimalHeight ℓ h₀ m₁) := by
  have hbase : IsGrowthMinimizer ℓ m₁
      (fun u ↦ ∫ x in (0 : ℝ)..ℓ, baselineComplianceDensity E (uniformLoadMoment p ℓ x) (u x))
      (fun _ ↦ h₀) (stepOneOptimalHeight ℓ h₀ m₁) :=
    isGrowthMinimizer_of_isBaselineKKT hE (le_of_lt hℓ)
      (stepOneOptimalHeight_isBaselineKKT hE hp hℓ hh₀ hm)
      (fun _ _ ↦ hh₀)
      (intervalIntegrable_stepOneOptimalHeight hℓ hh₀ hm)
      (fun _ hu ↦ intervalIntegrable_baselineCompliance_uniformLoad hE (le_of_lt hℓ) hh₀ hu)
  refine ⟨hbase, hbase.1, fun hTilde hhTilde ↦ ?_⟩
  have heq_opt :
      oneLayerMeanCompliance E ℓ (uniformLoadMoment p ℓ) (fun _ ↦ h₀) (fun _ ↦ 0) (fun _ ↦ 0)
        (stepOneOptimalHeight ℓ h₀ m₁) =
      ∫ x in (0 : ℝ)..ℓ,
        baselineComplianceDensity E (uniformLoadMoment p ℓ x)
          (stepOneOptimalHeight ℓ h₀ m₁ x) := by
    rw [← multiLayerMeanCompliance_one_eq_oneLayerMeanCompliance E ℓ (uniformLoadMoment p ℓ)
      (fun _ _ ↦ h₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0)]
    exact multiLayerMeanCompliance_zero_prestrain_eq hE.ne' (le_of_lt hℓ) _ _ 1
      (fun x hx ↦ ne_of_gt (lt_of_lt_of_le hh₀ (hbase.1.2.2 x hx)))
  have heq_tilde :
      oneLayerMeanCompliance E ℓ (uniformLoadMoment p ℓ) (fun _ ↦ h₀) (fun _ ↦ 0) (fun _ ↦ 0)
        hTilde =
      ∫ x in (0 : ℝ)..ℓ,
        baselineComplianceDensity E (uniformLoadMoment p ℓ x) (hTilde x) := by
    rw [← multiLayerMeanCompliance_one_eq_oneLayerMeanCompliance E ℓ (uniformLoadMoment p ℓ)
      (fun _ _ ↦ h₀) (fun _ _ ↦ 0) (fun _ _ ↦ 0)]
    exact multiLayerMeanCompliance_zero_prestrain_eq hE.ne' (le_of_lt hℓ) _ _ 1
      (fun x hx ↦ ne_of_gt (lt_of_lt_of_le hh₀ (hhTilde.2.2 x hx)))
  rw [heq_opt, heq_tilde]
  exact hbase.2 hTilde hhTilde

end Papers.arxiv_2605_13602

end
