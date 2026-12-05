module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Ang, Sungyoon Kim, Mert Pilanci,
   "Optimal Scalar Quantization for Matrix Multiplication: Closed-Form Density and Phase
   Transition", arXiv:2603.19559 (v1), https://arxiv.org/abs/2603.19559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19559.CellMomentBounds
public import Papers.arxiv_2603_19559.CompandingQuantizer
public import Papers.arxiv_2603_19559.ScalarHighRate
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Counterexamples to Unqualified Statements and Proof Steps in arXiv:2603.19559v1

Explicit counterexamples under standard Lean axioms to two unqualified results in
`arXiv:2603.19559v1`:
1. **Lemma 3 (`\label{lem:first_moment}`, lines 790–798) without tail integrability**: with
   `logisticDensity` (`IsPointDensity`, `HasRegularCompandingTail`), `skewHeavyDensity`, and
   `skewHeavyWeight x = x ^ 3` (`ContDiff ℝ 2`, finite fifth moments, `E[g(X)^2] < ∞`),
   `K^2 * |E[g(X)(X - Q_{K,λ}(X))]| → ∞` (`lem_first_moment_counterexample`).
2. **Lemma 4 (`\label{lem:mixed_cell_bound}`, lines 998–1002) proof step**: `mixedSumWitness`
   is `o(K_X^{-2} K_Y^{-2})`, while `K_X K_Y · mixedSumWitness` diverges relative to
   `K_X^{-2} K_Y^{-2}` (`lem_mixed_sum_order_counterexample`).

## Main declarations
- `Papers.«arxiv-2603.19559».logisticDensity`, `Papers.«arxiv-2603.19559».logisticCDF`,
  `Papers.«arxiv-2603.19559».isPointDensity_logisticDensity`,
  `Papers.«arxiv-2603.19559».hasRegularCompandingTail_logisticDensity`,
  `Papers.«arxiv-2603.19559».compressorInv_logisticDensity`,
  `Papers.«arxiv-2603.19559».skewHeavyRaw`, `Papers.«arxiv-2603.19559».skewHeavyDensity`,
  `Papers.«arxiv-2603.19559».skewHeavyWeight`, `Papers.«arxiv-2603.19559».skewHeavy_regularity`,
  `Papers.«arxiv-2603.19559».lem_first_moment_counterexample`,
  `Papers.«arxiv-2603.19559».mixedSumWitness`,
  `Papers.«arxiv-2603.19559».lem_mixed_sum_order_counterexample`.
-/

public section
noncomputable section
namespace Papers.arxiv_2603_19559
open MeasureTheory Filter Topology Set

/-! ### Part 1: Logistic Point Density and Compander Formulas -/

/-- Logistic probability density `λ(x) = e^x / (1 + e^x)^2`. -/
def logisticDensity (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x) ^ 2

theorem logisticDensity_def (x : ℝ) :
    logisticDensity x = Real.exp x / (1 + Real.exp x) ^ 2 := by rfl

/-- Closed-form logistic cumulative distribution function `1 / (1 + e^{-x})`. -/
def logisticCDF (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

theorem logisticCDF_def (x : ℝ) : logisticCDF x = 1 / (1 + Real.exp (-x)) := by rfl

theorem logisticDensity_pos (x : ℝ) : 0 < logisticDensity x := by
  rw [logisticDensity_def]; positivity

private theorem hasDerivAt_logisticCDF (x : ℝ) : HasDerivAt logisticCDF (logisticDensity x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using ((hasDerivAt_neg x).exp).const_add 1
  refine ((h1.inv (by positivity)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [logisticCDF_def])).congr_deriv ?_
  rw [logisticDensity_def, Real.exp_neg]; have hexp := (Real.exp_pos x).ne'; field_simp; ring

private theorem integrable_logisticDensity : Integrable logisticDensity := by
  have hcont : Continuous logisticDensity := by
    change Continuous fun x : ℝ ↦ Real.exp x / (1 + Real.exp x) ^ 2
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)
  have hbot : IntegrableOn logisticDensity (Set.Iic 0) := by
    refine (integrableOn_exp_Iic 0).mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x _
    rw [Real.norm_eq_abs, abs_of_pos (logisticDensity_pos x), logisticDensity_def]
    exact div_le_self (Real.exp_pos x).le (by nlinarith [(Real.exp_pos x).le])
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) :=
    (by simpa [Set.preimage] using (integrableOn_exp_Iic (0 : ℝ)).comp_neg :
      IntegrableOn (fun x ↦ Real.exp (-x)) (Set.Ici 0)).mono_set Set.Ioi_subset_Ici_self
  have htop : IntegrableOn logisticDensity (Set.Ioi 0) := by
    refine hneg.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_eq_abs, abs_of_pos (logisticDensity_pos x), logisticDensity_def,
      Real.exp_neg, div_le_iff₀ (by positivity)]
    have hpos := Real.exp_pos x; nlinarith [mul_inv_cancel₀ hpos.ne', hpos.le]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hbot.union htop

private theorem tendsto_logisticCDF_atBot : Tendsto logisticCDF atBot (𝓝 (0 : ℝ)) :=
  (tendsto_inv_atTop_zero.comp ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
    (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))).congr
    fun x ↦ by simp [logisticCDF_def, one_div]

/-- `logisticDensity` is a valid `IsPointDensity` with `∫ λ = 1`. -/
theorem isPointDensity_logisticDensity : IsPointDensity logisticDensity := by
  rw [isPointDensity_iff]; refine ⟨?_, logisticDensity_pos, integrable_logisticDensity, ?_⟩
  · change ContDiff ℝ 1 fun x : ℝ ↦ Real.exp x / (1 + Real.exp x) ^ 2
    exact ContDiff.div (by fun_prop) (by fun_prop) (fun _ ↦ by positivity)
  · have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num); norm_num at hlim
    rw [integral_of_hasDerivAt_of_tendsto hasDerivAt_logisticCDF integrable_logisticDensity
      tendsto_logisticCDF_atBot (hlim.congr fun x ↦ by simp [logisticCDF_def]), sub_zero]

/-- Exact closed form for `compressorCDF logisticDensity`. -/
theorem compressorCDF_logisticDensity (x : ℝ) :
    compressorCDF logisticDensity x = logisticCDF x := by
  rw [compressorCDF_def, integral_Iic_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_logisticCDF t) integrable_logisticDensity.integrableOn
    tendsto_logisticCDF_atBot, sub_zero]

private theorem logisticDensity_eq_cdf_mul_one_sub (x : ℝ) :
    logisticDensity x = logisticCDF x * (1 - logisticCDF x) := by
  rw [logisticDensity_def, logisticCDF_def, Real.exp_neg]
  have hexp := (Real.exp_pos x).ne'; field_simp; ring

/-- `logisticDensity` satisfies `HasRegularCompandingTail` with constant `1 / 4`. -/
theorem hasRegularCompandingTail_logisticDensity : HasRegularCompandingTail logisticDensity := by
  refine ⟨1 / 4, by norm_num, fun x y hlow hhigh ↦ ?_⟩
  simp_rw [compressorCDF_logisticDensity] at hlow hhigh
  rw [logisticDensity_eq_cdf_mul_one_sub x, logisticDensity_eq_cdf_mul_one_sub y]
  have hy0 : 0 ≤ logisticCDF y := by rw [logisticCDF_def]; positivity
  have hx1 : 0 ≤ 1 - logisticCDF x := by
    rw [logisticCDF_def, sub_nonneg, div_le_one (by positivity)]; linarith [Real.exp_pos (-x)]
  nlinarith [mul_le_mul hlow (by linarith : (1 - logisticCDF x) / 2 ≤ 1 - logisticCDF y)
    (div_nonneg hx1 (by norm_num)) hy0]

/-- Explicit inverse formula `G⁻¹(u) = log(u / (1 - u))` for `logisticDensity` on `(0, 1)`. -/
theorem compressorInv_logisticDensity {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    compressorInv logisticDensity u = Real.log (u / (1 - u)) := by
  apply (strictMono_compressorCDF isPointDensity_logisticDensity).injective
  rw [compressorCDF_compressorInv isPointDensity_logisticDensity hu,
    compressorCDF_logisticDensity, logisticCDF_def, Real.exp_neg,
    Real.exp_log (div_pos hu.1 (sub_pos.2 hu.2))]
  have hu0 := hu.1.ne'; have hu1 := (sub_pos.2 hu.2).ne'; field_simp; ring

/-! ### Part 2: Counterexample to Lemma 3 Without Tail Integrability -/

/-- Unnormalized polynomial-tailed asymmetric density `1 / ((1 + x^2)^4 * (1 + e^{-3x}))`. -/
def skewHeavyRaw (x : ℝ) : ℝ := 1 / ((1 + x ^ 2) ^ 4 * (1 + Real.exp (-3 * x)))

theorem skewHeavyRaw_def (x : ℝ) :
    skewHeavyRaw x = 1 / ((1 + x ^ 2) ^ 4 * (1 + Real.exp (-3 * x))) := by rfl

private theorem skewHeavyRaw_pos (x : ℝ) : 0 < skewHeavyRaw x := by
  rw [skewHeavyRaw_def]; positivity

private theorem integrable_skewHeavyRaw_mul_rpow {p : ℝ} (hp0 : 0 ≤ p) (hp6 : p ≤ 6) :
    Integrable fun x : ℝ ↦ |x| ^ p * skewHeavyRaw x := by
  have hcont : Continuous fun x : ℝ ↦ |x| ^ p * skewHeavyRaw x := by
    change Continuous fun x : ℝ ↦ |x| ^ p * (1 / ((1 + x ^ 2) ^ 4 * (1 + Real.exp (-3 * x))))
    exact (continuous_abs.rpow_const fun _ ↦ Or.inr hp0).mul
      (continuous_const.div (by fun_prop) fun _ ↦ by positivity)
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (skewHeavyRaw_pos x).le), skewHeavyRaw_def, mul_one_div, inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : |x| ^ p ≤ (1 + x ^ 2) ^ 3 := by
    rcases le_or_gt |x| 1 with hx1 | hx1
    · exact (Real.rpow_le_one (abs_nonneg _) hx1 hp0).trans
        (one_le_pow₀ (by linarith [sq_nonneg x]))
    · refine (Real.rpow_le_rpow_of_exponent_le hx1.le hp6).trans ?_
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |x| ^ 6 = (x ^ 2) ^ 3 by rw [← sq_abs x]; ring]
      exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) 3
  calc |x| ^ p * (1 + x ^ 2) ≤ (1 + x ^ 2) ^ 3 * (1 + x ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (1 + x ^ 2) ^ 4 := by ring
    _ ≤ 1 * ((1 + x ^ 2) ^ 4 * (1 + Real.exp (-3 * x))) := by
        rw [one_mul]
        exact le_mul_of_one_le_right (by positivity) (by linarith [Real.exp_pos (-3 * x)])

private theorem skewHeavyNorm_pos : 0 < ∫ x : ℝ, skewHeavyRaw x := by
  have hint : Integrable skewHeavyRaw := by
    simpa using integrable_skewHeavyRaw_mul_rpow (p := 0) le_rfl (by norm_num)
  exact (integral_pos_iff_support_of_nonneg (fun x ↦ (skewHeavyRaw_pos x).le) hint).2 (by
    rw [Function.support_eq_univ (fun x ↦ (skewHeavyRaw_pos x).ne')]; simp)

/-- Normalized $C^2$ polynomial-tailed density with finite fifth moments. -/
def skewHeavyDensity (x : ℝ) : ℝ := skewHeavyRaw x / ∫ t : ℝ, skewHeavyRaw t

theorem skewHeavyDensity_def (x : ℝ) :
    skewHeavyDensity x = skewHeavyRaw x / ∫ t : ℝ, skewHeavyRaw t := by rfl

/-- Weight function `g(x) = x^3` for the Lemma 3 counterexample (`E[g(X)^2] < ∞`). -/
def skewHeavyWeight (x : ℝ) : ℝ := x ^ 3

theorem skewHeavyWeight_def (x : ℝ) : skewHeavyWeight x = x ^ 3 := by rfl

/-- Regularity properties of `(skewHeavyDensity, skewHeavyWeight)` matching Lemma 3 plus finite
fifth moments and `E[g(X)^2] < ∞`. -/
theorem skewHeavy_regularity :
    (∀ x, 0 < skewHeavyDensity x) ∧ (∫ x : ℝ, skewHeavyDensity x) = 1 ∧
    ContDiff ℝ 2 skewHeavyDensity ∧ ContDiff ℝ 1 skewHeavyWeight ∧
    ContDiff ℝ 2 (fun x ↦ skewHeavyWeight x * skewHeavyDensity x) ∧
    Integrable (fun x : ℝ ↦ |x| ^ (5 : ℝ) * skewHeavyDensity x) ∧
    Integrable (fun x : ℝ ↦ skewHeavyWeight x ^ 2 * skewHeavyDensity x) := by
  have hnorm := skewHeavyNorm_pos
  have hc_dens : ContDiff ℝ 2 skewHeavyDensity := by
    have hc_raw : ContDiff ℝ 2 skewHeavyRaw := by
      change ContDiff ℝ 2 fun x : ℝ ↦ 1 / ((1 + x ^ 2) ^ 4 * (1 + Real.exp (-3 * x)))
      exact ContDiff.div contDiff_const (by fun_prop) fun _ ↦ by positivity
    exact hc_raw.div_const _
  have hc_wt2 : ContDiff ℝ 2 skewHeavyWeight := by change ContDiff ℝ 2 fun x : ℝ ↦ x ^ 3; fun_prop
  refine ⟨fun x ↦ div_pos (skewHeavyRaw_pos x) hnorm, ?_, hc_dens, hc_wt2.of_le (by norm_num),
    hc_wt2.mul hc_dens, ?_, ?_⟩
  · simp_rw [skewHeavyDensity_def]; rw [integral_div, div_self hnorm.ne']
  · simpa [skewHeavyDensity_def, mul_div_assoc] using
      (integrable_skewHeavyRaw_mul_rpow (p := 5) (by norm_num) (by norm_num)).div_const _
  · have heq : (fun x : ℝ ↦ skewHeavyWeight x ^ 2 * skewHeavyDensity x) =
        fun x ↦ (|x| ^ (6 : ℝ) * skewHeavyRaw x) / ∫ t : ℝ, skewHeavyRaw t := by
      ext x; rw [skewHeavyWeight_def, skewHeavyDensity_def,
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |x| ^ 6 = (x ^ 2) ^ 3 by rw [← sq_abs x]; ring]; ring
    rw [heq]; exact (integrable_skewHeavyRaw_mul_rpow (p := 6) (by norm_num) le_rfl).div_const _

private theorem compandingQuantizer_logisticDensity_tail {K : ℕ} (hK : 2 ≤ K) {x : ℝ}
    (hx : Real.log ((K : ℝ) - 1) ≤ x) :
    compandingQuantizer logisticDensity K x = Real.log (2 * (K : ℝ) - 1) := by
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hK1 : 0 < (K : ℝ) - 1 := by linarith
  have hc1 : ((K - 1 : ℕ) : ℝ) / (K : ℝ) ≤ logisticCDF x := by
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one, logisticCDF_def]
    have hex : Real.exp (-x) ≤ ((K : ℝ) - 1)⁻¹ := by
      rw [← Real.exp_log hK1, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
    rw [div_le_div_iff₀ hK_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hex 1) hK1.le).trans_eq
      (by have hne := hK1.ne'; field_simp; ring)
  have hc2 : logisticCDF x < 1 := by
    rw [← compressorCDF_logisticDensity]
    exact compressorCDF_lt_one isPointDensity_logisticDensity x
  have hfl : Int.floor ((K : ℝ) * compressorCDF logisticDensity x) = (K : ℤ) - 1 := by
    rw [compressorCDF_logisticDensity, Int.floor_eq_iff]; push_cast
    have h1 := (div_le_iff₀ hK_pos).1 hc1
    rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at h1; exact ⟨by linarith, by nlinarith⟩
  rw [compandingQuantizer_def, hfl, compressorInv_logisticDensity (by
    push_cast; exact ⟨div_pos (by linarith) hK_pos, (div_lt_one hK_pos).2 (by linarith)⟩)]
  congr 1; push_cast; field_simp; ring

private theorem logisticDensity_ge_quarter_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) / 4 ≤ logisticDensity x := by
  rw [logisticDensity_def, Real.exp_neg, div_le_div_iff₀ (by positivity) (by positivity)]
  have he1 := Real.one_le_exp hx
  have hsq : (1 + Real.exp x) ^ 2 ≤ 4 * Real.exp x ^ 2 := by nlinarith [Real.exp_pos x]
  linarith [(mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
    (by field_simp : (Real.exp x)⁻¹ * (4 * Real.exp x ^ 2) = 4 * Real.exp x)]

private theorem abs_sub_logistic_quantizer_le {c_tail : ℝ} (hc_tail : 0 < c_tail)
    (hbd : ∀ K ≥ 2, ∀ x : ℝ, |x - compandingQuantizer logisticDensity K x| ≤
      1 / (2 * c_tail * (K : ℝ) * logisticDensity x))
    {K : ℕ} (hK : 2 ≤ K) {x A : ℝ} (hx : 0 ≤ x) (hAx : Real.exp x ≤ A) :
    |x - compandingQuantizer logisticDensity K x| ≤ 2 * A / (c_tail * (K : ℝ)) := by
  have hA := (Real.exp_pos x).trans_le hAx
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hexp : 1 / A ≤ Real.exp (-x) := by
    rw [one_div, Real.exp_neg]; exact inv_anti₀ (Real.exp_pos x) hAx
  have hlam : 1 / (4 * A) ≤ logisticDensity x :=
    ((by ring : 1 / (4 * A) = (1 / A) / 4).trans_le
      (div_le_div_of_nonneg_right hexp (by positivity))).trans
      (logisticDensity_ge_quarter_exp_neg hx)
  refine (hbd K hK x).trans ?_
  rw [one_div_le (mul_pos (by positivity) (logisticDensity_pos x)) (by positivity),
    show 1 / (2 * A / (c_tail * (K : ℝ))) = 2 * c_tail * (K : ℝ) * (1 / (4 * A)) by
      field_simp; norm_num]
  exact mul_le_mul_of_nonneg_left hlam (by positivity)

private theorem tendsto_log_cube_div_rpow {p : ℝ} (hp : 0 < p) :
    Tendsto (fun K : ℕ ↦ Real.log (K : ℝ) ^ 3 / (K : ℝ) ^ p) atTop (𝓝 0) := by
  refine ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) hp).comp_tendsto
    tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K _
  simp only [Function.comp_apply]
  exact congrArg (· / (K : ℝ) ^ p) (by rw [← Real.rpow_natCast]; norm_num)

private theorem eventually_log_cube_mul_div_rpow_le {p : ℝ} (hp : 0 < p) (A B : ℝ) (hB : 0 < B) :
    ∀ᶠ K : ℕ in atTop, Real.log (K : ℝ) ^ 3 * (A / (K : ℝ) ^ p) ≤ B := by
  have hlim : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ) ^ 3 * (A / (K : ℝ) ^ p)) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_log_cube_div_rpow hp).const_mul A).congr'
      (Eventually.of_forall fun K ↦ by ring)
  exact ((tendsto_order.1 hlim).2 B hB).mono fun _ h ↦ h.le

private theorem skewHeavy_q_integrable :
    Integrable fun x : ℝ ↦ skewHeavyWeight x * skewHeavyDensity x := by
  have hnorm_pos := skewHeavyNorm_pos; have hc := skewHeavy_regularity.2.2.2.2.1.continuous
  refine ((integrable_skewHeavyRaw_mul_rpow (p := 3) (by norm_num) (by norm_num)).div_const
    (∫ t : ℝ, skewHeavyRaw t)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, skewHeavyWeight_def, skewHeavyDensity_def, abs_mul, abs_div, abs_pow,
    abs_of_pos (skewHeavyRaw_pos x), abs_of_pos hnorm_pos,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_div_assoc]

private theorem skewHeavy_q_rpow_le {x : ℝ} (hx : 0 < x) :
    skewHeavyWeight x * skewHeavyDensity x ≤ (1 / ∫ t : ℝ, skewHeavyRaw t) * x ^ (-5 : ℝ) := by
  have hnorm_pos := skewHeavyNorm_pos; set N : ℝ := ∫ t : ℝ, skewHeavyRaw t
  rw [skewHeavyWeight_def, skewHeavyDensity_def, skewHeavyRaw_def]
  have hden : x ^ 8 ≤ (1 + x ^ 2) ^ 4 * (1 + Real.exp (-3 * x)) :=
    ((by ring : x ^ 8 = (x ^ 2) ^ 4).trans_le
      (pow_le_pow_left₀ (sq_nonneg _) (by linarith) 4)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [Real.exp_pos (-3 * x)]))
  rw [Real.rpow_neg hx.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, ← mul_div_assoc, ← mul_div_assoc, mul_one, div_div, div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc x ^ 3 * (N * x ^ 5) = N * x ^ 8 := by ring
    _ ≤ 1 * ((1 + x ^ 2) ^ 4 * (1 + Real.exp (-3 * x)) * N) := by
        rw [one_mul]; exact (mul_le_mul_of_nonneg_left hden hnorm_pos.le).trans_eq (by ring)

private theorem integrable_skewHeavy_quant_err {K : ℕ} (hK : 1 ≤ K) :
    Integrable fun x : ℝ ↦ skewHeavyWeight x * skewHeavyDensity x *
      (x - compandingQuantizer logisticDensity K x) := by
  have hnorm_pos := skewHeavyNorm_pos; set N : ℝ := ∫ t : ℝ, skewHeavyRaw t
  obtain ⟨S, _, hS⟩ :=
    exists_finset_range_compandingQuantizer_subset isPointDensity_logisticDensity hK
  let CS : ℝ := S.sup' ⟨compandingQuantizer logisticDensity K 0, hS ⟨0, rfl⟩⟩ fun s ↦ |s|
  have hm : Measurable fun x : ℝ ↦ skewHeavyWeight x * skewHeavyDensity x *
      (x - compandingQuantizer logisticDensity K x) :=
    skewHeavy_regularity.2.2.2.2.1.continuous.measurable.mul
      (measurable_id.sub (measurable_compandingQuantizer isPointDensity_logisticDensity K))
  have hdom : Integrable fun x : ℝ ↦
      (|x| ^ (4 : ℝ) * skewHeavyRaw x + CS * (|x| ^ (3 : ℝ) * skewHeavyRaw x)) / N :=
    ((integrable_skewHeavyRaw_mul_rpow (p := 4) (by norm_num) (by norm_num)).add
      ((integrable_skewHeavyRaw_mul_rpow (p := 3) (by norm_num) (by norm_num)).const_mul
        CS)).div_const N
  refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hxd : |x - compandingQuantizer logisticDensity K x| ≤ |x| + CS :=
    (abs_sub x _).trans (by gcongr; exact Finset.le_sup' (fun s ↦ |s|) (hS ⟨x, rfl⟩))
  have hq_nn : 0 ≤ |x| ^ (3 : ℝ) * skewHeavyRaw x / N := div_nonneg
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (skewHeavyRaw_pos x).le) hnorm_pos.le
  have hq_eq : |skewHeavyWeight x * skewHeavyDensity x| = |x| ^ (3 : ℝ) * skewHeavyRaw x / N := by
    rw [skewHeavyWeight_def, skewHeavyDensity_def, abs_mul, abs_div, abs_pow,
      abs_of_pos (skewHeavyRaw_pos x), abs_of_pos hnorm_pos, ← mul_div_assoc,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc |skewHeavyWeight x * skewHeavyDensity x| * |x - compandingQuantizer logisticDensity K x|
      ≤ (|x| ^ (3 : ℝ) * skewHeavyRaw x / N) * (|x| + CS) := by
        rw [hq_eq]; exact mul_le_mul_of_nonneg_left hxd hq_nn
    _ = (|x| ^ (4 : ℝ) * skewHeavyRaw x + CS * (|x| ^ (3 : ℝ) * skewHeavyRaw x)) / N := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]; ring

private theorem skewHeavy_neg_tail_bound :
    ∃ C1 > 0, ∀ K ≥ 2, |∫ x in Set.Iic (0 : ℝ), (skewHeavyWeight x * skewHeavyDensity x) *
      (x - compandingQuantizer logisticDensity K x)| ≤ C1 / (K : ℝ) := by
  have hnorm_pos := skewHeavyNorm_pos; set N : ℝ := ∫ t : ℝ, skewHeavyRaw t
  let q : ℝ → ℝ := fun x ↦ skewHeavyWeight x * skewHeavyDensity x
  have hq_cont : Continuous q := skewHeavy_regularity.2.2.2.2.1.continuous
  have h_int_qlam : IntegrableOn (fun x ↦ |q x| / logisticDensity x) (Set.Iic 0) := by
    refine ((integrableOn_exp_Iic 0).const_mul (4 / N)).mono'
      ((hq_cont.abs.div isPointDensity_logisticDensity.continuous
        (fun x ↦ (logisticDensity_pos x).ne')).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos (logisticDensity_pos x)]
    have h_raw_bd : skewHeavyRaw x ≤ Real.exp (3 * x) / (1 + x ^ 2) ^ 4 := by
      rw [skewHeavyRaw_def, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hex : Real.exp (3 * x) * Real.exp (-3 * x) = 1 := by rw [← Real.exp_add]; simp
      have hx4 : 0 < (1 + x ^ 2) ^ 4 := by positivity
      nlinarith [Real.exp_pos (3 * x)]
    have h_lam_bd : Real.exp x / 4 ≤ logisticDensity x := by
      rw [logisticDensity_def]; have he1 := Real.exp_le_one_iff.2 hx
      exact div_le_div_of_nonneg_left (Real.exp_pos x).le (by positivity)
        (by nlinarith [Real.exp_pos x])
    have h_poly : |x| ^ 3 ≤ (1 + x ^ 2) ^ 4 :=
      (pow_le_pow_left₀ (abs_nonneg _) (by nlinarith [sq_nonneg (|x| - 1), sq_abs x]) 3).trans
        (pow_le_pow_right₀ (by linarith [sq_nonneg x]) (by norm_num : 3 ≤ 4))
    have h_q : |q x| ≤ |x| ^ 3 * (Real.exp (3 * x) / (1 + x ^ 2) ^ 4) / N := by
      dsimp [q]; rw [skewHeavyWeight_def, skewHeavyDensity_def, abs_mul, abs_div, abs_pow,
        abs_of_pos (skewHeavyRaw_pos x), abs_of_pos hnorm_pos, ← mul_div_assoc]; gcongr
    calc |q x| / logisticDensity x ≤
          (|x| ^ 3 * (Real.exp (3 * x) / (1 + x ^ 2) ^ 4) / N) / (Real.exp x / 4) :=
        div_le_div₀ (by positivity) h_q (by positivity) h_lam_bd
      _ = (4 / N) * ((|x| ^ 3 / (1 + x ^ 2) ^ 4) * (Real.exp (3 * x) / Real.exp x)) := by
        field_simp
      _ ≤ (4 / N) * (1 * Real.exp x) := by
        gcongr; · exact (div_le_one (by positivity)).2 h_poly
        · rw [← Real.exp_sub]; exact Real.exp_le_exp.2 (by linarith [mem_Iic.1 hx])
      _ = (4 / N) * Real.exp x := by ring
  obtain ⟨c, hc, hbd⟩ := abs_tail_first_moment_le isPointDensity_logisticDensity
    hasRegularCompandingTail_logisticDensity hq_cont.measurable h_int_qlam
  set I_neg : ℝ := ∫ x in Set.Iic (0 : ℝ), |q x| / logisticDensity x
  have hI_nn : 0 ≤ I_neg := setIntegral_nonneg measurableSet_Iic
    fun x _ ↦ div_nonneg (abs_nonneg _) (logisticDensity_pos x).le
  refine ⟨(1 / (2 * c)) * I_neg + 1, by positivity, fun K hK ↦ (hbd K hK).trans ?_⟩
  rw [show (1 / (2 * c * (K : ℝ))) * I_neg = ((1 / (2 * c)) * I_neg) / (K : ℝ) by ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem skewHeavy_Ioc_zero_bound {c_tail : ℝ} (hc_tail : 0 < c_tail)
    (h_err_bd : ∀ K ≥ 2, ∀ x : ℝ, |x - compandingQuantizer logisticDensity K x| ≤
      1 / (2 * c_tail * (K : ℝ) * logisticDensity x)) {K : ℕ} (hK : 100 ≤ K) :
    |∫ x in Set.Ioc (0 : ℝ) ((1 / 4 : ℝ) * Real.log (K : ℝ)),
      (skewHeavyWeight x * skewHeavyDensity x) * (x - compandingQuantizer logisticDensity K x)| ≤
      (2 * (∫ x in Set.Ioi (0 : ℝ), skewHeavyWeight x * skewHeavyDensity x) / c_tail) /
        (K : ℝ) ^ (3 / 4 : ℝ) := by
  let q : ℝ → ℝ := fun x ↦ skewHeavyWeight x * skewHeavyDensity x
  have hq_nn : ∀ x ≥ 0, 0 ≤ q x := fun x hx ↦
    mul_nonneg (pow_nonneg hx 3) (skewHeavy_regularity.1 x).le
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  set xm : ℝ := (1 / 4 : ℝ) * Real.log (K : ℝ); let C2 : ℝ := 2 / (c_tail * (K : ℝ) ^ (3 / 4 : ℝ))
  have hpt : ∀ x ∈ Set.Ioc (0 : ℝ) xm,
      ‖q x * (x - compandingQuantizer logisticDensity K x)‖ ≤ C2 * q x := fun x hx ↦ by
    have hexp : Real.exp x ≤ (K : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hK_pos, mul_comm]; exact Real.exp_le_exp.2 hx.2
    have hK_split : (K : ℝ) = (K : ℝ) ^ (3 / 4 : ℝ) * (K : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hK_pos]; norm_num
    have herr : |x - compandingQuantizer logisticDensity K x| ≤ C2 :=
      (abs_sub_logistic_quantizer_le hc_tail h_err_bd (K := K) (by omega) hx.1.le hexp).trans_eq
        (by dsimp [C2]; nth_rw 2 [hK_split]; field_simp)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn x hx.1.le), mul_comm C2]
    exact mul_le_mul_of_nonneg_left herr (hq_nn x hx.1.le)
  have hq_sub : (∫ x in Set.Ioc (0 : ℝ) xm, q x) ≤ ∫ x in Set.Ioi (0 : ℝ), q x :=
    setIntegral_mono_set skewHeavy_q_integrable.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hq_nn x hx.le)
      Set.Ioc_subset_Ioi_self.eventuallySubset
  have hm_int := setIntegral_mono_on
    (integrable_skewHeavy_quant_err (K := K) (by omega)).integrableOn.norm
    (skewHeavy_q_integrable.const_mul C2).integrableOn measurableSet_Ioc hpt
  rw [integral_const_mul] at hm_int
  exact ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
    ((hm_int.trans (mul_le_mul_of_nonneg_left hq_sub (by positivity))).trans_eq
      (by dsimp [C2]; ring))

private theorem skewHeavy_Ioc_mid_bound {c_tail : ℝ} (hc_tail : 0 < c_tail)
    (h_err_bd : ∀ K ≥ 2, ∀ x : ℝ, |x - compandingQuantizer logisticDensity K x| ≤
      1 / (2 * c_tail * (K : ℝ) * logisticDensity x))
    {K : ℕ} (hK : 100 ≤ K) (hlog4 : 4 ≤ Real.log (K : ℝ)) :
    |∫ x in Set.Ioc ((1 / 4 : ℝ) * Real.log (K : ℝ)) (Real.log (2 * (K : ℝ) - 1)),
      (skewHeavyWeight x * skewHeavyDensity x) * (x - compandingQuantizer logisticDensity K x)| ≤
      256 / (c_tail * (∫ t : ℝ, skewHeavyRaw t) * Real.log (K : ℝ) ^ 4) := by
  have hnorm_pos := skewHeavyNorm_pos; set N : ℝ := ∫ t : ℝ, skewHeavyRaw t
  set xm : ℝ := (1 / 4 : ℝ) * Real.log (K : ℝ); set rK : ℝ := Real.log (2 * (K : ℝ) - 1)
  have hK_100 : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hxm_pos : 0 < xm := by dsimp [xm]; linarith
  let q : ℝ → ℝ := fun x ↦ skewHeavyWeight x * skewHeavyDensity x
  have hq_nn : ∀ x ≥ 0, 0 ≤ q x := fun x hx ↦
    mul_nonneg (pow_nonneg hx 3) (skewHeavy_regularity.1 x).le
  have hpt : ∀ x ∈ Set.Ioc xm rK,
      ‖q x * (x - compandingQuantizer logisticDensity K x)‖ ≤
        (4 / (c_tail * N)) * x ^ (-5 : ℝ) := fun x hx ↦ by
    have hxpos := hxm_pos.trans hx.1
    have hexp : Real.exp x ≤ 2 * (K : ℝ) :=
      (Real.exp_le_exp.2 hx.2).trans ((Real.exp_log (by linarith)).le.trans (by linarith))
    have herr : |x - compandingQuantizer logisticDensity K x| ≤ 4 / c_tail :=
      (abs_sub_logistic_quantizer_le hc_tail h_err_bd (K := K) (by omega) hxpos.le hexp).trans_eq
        (by field_simp; norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn x hxpos.le)]
    exact (mul_le_mul (skewHeavy_q_rpow_le hxpos) herr (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have h_int_rpow : IntegrableOn (fun x : ℝ ↦ (4 / (c_tail * N)) * x ^ (-5 : ℝ)) (Set.Ioi xm) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) hxm_pos).const_mul _
  have hm_int := setIntegral_mono_on
    (integrable_skewHeavy_quant_err (K := K) (by omega)).integrableOn.norm
    (h_int_rpow.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hpt
  have h_sub := setIntegral_mono_set h_int_rpow
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      mul_nonneg (by positivity) (Real.rpow_nonneg (hxm_pos.trans hx).le _))
    (Set.Ioc_subset_Ioi_self : Set.Ioc xm rK ⊆ Set.Ioi xm).eventuallySubset
  have h_eval : (∫ x in Set.Ioi xm, (4 / (c_tail * N)) * x ^ (-5 : ℝ)) =
      256 / (c_tail * N * Real.log (K : ℝ) ^ 4) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hxm_pos,
      show (-5 + 1 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg hxm_pos.le, Real.rpow_natCast]
    have hlog_ne : Real.log (K : ℝ) ≠ 0 := by linarith
    dsimp [xm]; field_simp; norm_num
  exact ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
    (hm_int.trans (h_sub.trans h_eval.le))

private theorem skewHeavy_Ioi_tail_bound {K : ℕ} (hK : 100 ≤ K) (hlog4 : 4 ≤ Real.log (K : ℝ)) :
    (1 / (12288 * ∫ t : ℝ, skewHeavyRaw t)) / Real.log (K : ℝ) ^ 3 ≤
      ∫ x in Set.Ioi (Real.log (2 * (K : ℝ) - 1)),
        (skewHeavyWeight x * skewHeavyDensity x) *
          (x - compandingQuantizer logisticDensity K x) := by
  have hnorm_pos := skewHeavyNorm_pos; set N : ℝ := ∫ t : ℝ, skewHeavyRaw t
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_100 : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  set rK : ℝ := Real.log (2 * (K : ℝ) - 1)
  have hrK_ge4 : 4 ≤ rK := hlog4.trans (Real.log_le_log hK_pos (by linarith))
  have h_rK_ge : Real.log ((K : ℝ) - 1) ≤ rK := Real.log_le_log (by linarith) (by linarith)
  have hrK_le : rK ≤ 2 * Real.log (K : ℝ) :=
    (Real.log_le_log (by linarith) (by nlinarith : 2 * (K : ℝ) - 1 ≤ (K : ℝ) ^ 2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  let F : ℝ → ℝ := fun x ↦
    (skewHeavyWeight x * skewHeavyDensity x) * (x - compandingQuantizer logisticDensity K x)
  have hF_def : ∀ x, F x =
      (skewHeavyWeight x * skewHeavyDensity x) *
        (x - compandingQuantizer logisticDensity K x) := fun _ ↦ rfl
  have hq_nn : ∀ x ≥ 0, 0 ≤ skewHeavyWeight x * skewHeavyDensity x := fun x hx ↦
    mul_nonneg (pow_nonneg hx 3) (skewHeavy_regularity.1 x).le
  have hF_nn : ∀ x ∈ Set.Ioi rK, 0 ≤ F x := fun x hx ↦ by
    rw [hF_def, compandingQuantizer_logisticDensity_tail (by omega)
      (h_rK_ge.trans (mem_Ioi.1 hx).le)]
    exact mul_nonneg (hq_nn x (by linarith [mem_Ioi.1 hx])) (sub_nonneg.2 (mem_Ioi.1 hx).le)
  have hF_int := integrable_skewHeavy_quant_err (K := K) (by omega)
  have h_sub := setIntegral_mono_set hF_int.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ioi hF_nn)
    (Set.Ioi_subset_Ioi
      (le_mul_of_one_le_left ((by norm_num : (0 : ℝ) ≤ 4).trans hrK_ge4)
        (by norm_num : (1 : ℝ) ≤ 2))).eventuallySubset
  have h_pt4 : ∀ x ∈ Set.Ioi (2 * rK), (1 / (64 * N)) * x ^ (-4 : ℝ) ≤ F x := fun x hx ↦ by
    have hxpos : 0 < x := by linarith [mem_Ioi.1 hx]
    have hx1 : 1 ≤ x := by linarith [mem_Ioi.1 hx]
    have hq_lb : (1 / (32 * N)) * x ^ (-5 : ℝ) ≤ skewHeavyWeight x * skewHeavyDensity x := by
      rw [skewHeavyWeight_def, skewHeavyDensity_def, skewHeavyRaw_def]
      have h1x8 : (1 + x ^ 2) ^ 4 ≤ 16 * x ^ 8 :=
        (pow_le_pow_left₀ (by positivity) (by nlinarith : 1 + x ^ 2 ≤ 2 * x ^ 2) 4).trans_eq
          (by ring)
      have hex : 1 + Real.exp (-3 * x) ≤ 2 := by
        linarith [Real.exp_le_one_iff.2 (by linarith : -3 * x ≤ 0)]
      rw [Real.rpow_neg hxpos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← div_eq_mul_inv, ← mul_div_assoc, ← mul_div_assoc, mul_one, div_div, div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * ((1 + x ^ 2) ^ 4 * (1 + Real.exp (-3 * x)) * N)
          ≤ (16 * x ^ 8) * 2 * N := by rw [one_mul]; gcongr
        _ = x ^ 3 * (32 * N * x ^ 5) := by ring
    have hx4_eq : x ^ (-5 : ℝ) * x = x ^ (-4 : ℝ) := by
      nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_add hxpos]; norm_num
    rw [hF_def, compandingQuantizer_logisticDensity_tail (by omega)
      (h_rK_ge.trans (by linarith [mem_Ioi.1 hx]))]
    calc (1 / (64 * N)) * x ^ (-4 : ℝ) = ((1 / (32 * N)) * x ^ (-5 : ℝ)) * (x / 2) := by
          rw [← hx4_eq]; ring
      _ ≤ skewHeavyWeight x * skewHeavyDensity x * (x - rK) :=
          mul_le_mul hq_lb (by linarith [mem_Ioi.1 hx]) (by positivity) (hq_nn x hxpos.le)
  have h_int4 : IntegrableOn (fun x : ℝ ↦ (1 / (64 * N)) * x ^ (-4 : ℝ)) (Set.Ioi (2 * rK)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) (by linarith)).const_mul _
  have h_mono4 := setIntegral_mono_on h_int4 hF_int.integrableOn measurableSet_Ioi h_pt4
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (by linarith : 0 < 2 * rK),
    show (-4 + 1 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg (by linarith),
    Real.rpow_natCast] at h_mono4
  have h_c0_le : (1 / (12288 * N)) / Real.log (K : ℝ) ^ 3 ≤
      (1 / (64 * N)) * (-((2 * rK) ^ 3)⁻¹ / -((3 : ℕ) : ℝ)) := by
    rw [show (1 / (64 * N)) * (-((2 * rK) ^ 3)⁻¹ / -((3 : ℕ) : ℝ)) = 1 / (1536 * N * rK ^ 3) by
        norm_num; field_simp; ring,
      show (1 / (12288 * N)) / Real.log (K : ℝ) ^ 3 =
        1 / (1536 * N * (8 * Real.log (K : ℝ) ^ 3)) by ring]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith) hrK_le 3).trans_eq (by ring))
        (mul_nonneg (by norm_num) hnorm_pos.le))
  exact h_c0_le.trans (h_mono4.trans h_sub)

/-- Divergence of `K^2 * |E[g(X)(X - Q_{K,λ}(X))]|` for `(skewHeavyDensity, skewHeavyWeight)`
with `logisticDensity`, demonstrating why Lemma 3 fails without `|g f| / λ ∈ L^1`. -/
theorem lem_first_moment_counterexample :
    Tendsto (fun K : ℕ ↦ (K : ℝ) ^ 2 *
      |∫ x : ℝ, skewHeavyWeight x * skewHeavyDensity x *
        (x - compandingQuantizer logisticDensity K x)|) atTop atTop := by
  have hnorm_pos := skewHeavyNorm_pos; set N : ℝ := ∫ t : ℝ, skewHeavyRaw t
  let q : ℝ → ℝ := fun x ↦ skewHeavyWeight x * skewHeavyDensity x
  obtain ⟨C1, _, hneg_bd⟩ := skewHeavy_neg_tail_bound
  obtain ⟨c_tail, hc_tail_pos, h_err_bd⟩ := abs_sub_compandingQuantizer_le
    isPointDensity_logisticDensity hasRegularCompandingTail_logisticDensity
  have h_main_tendsto : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ 2 / Real.log (K : ℝ) ^ 3) atTop atTop := by
    have h_pos : ∀ᶠ K : ℕ in atTop, 0 < Real.log (K : ℝ) ^ 3 / (K : ℝ) ^ (2 : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with K hK
      have hK1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
      have hlog := Real.log_pos hK1; positivity
    refine (Filter.Tendsto.comp tendsto_inv_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_log_cube_div_rpow (by norm_num : (0 : ℝ) < 2)) h_pos)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with K _
    simp only [Function.comp_apply, inv_div, Real.rpow_two]
  let c0 : ℝ := 1 / (12288 * N); set I_pos : ℝ := ∫ x in Set.Ioi (0 : ℝ), q x
  have h_log_ge : ∀ᶠ K : ℕ in atTop, 4 ≤ Real.log (K : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have h_b1_ev : ∀ᶠ K : ℕ in atTop, Real.log (K : ℝ) ^ 3 * (C1 / (K : ℝ)) ≤ c0 / 4 := by
    simpa [Real.rpow_one] using
      eventually_log_cube_mul_div_rpow_le zero_lt_one C1 (c0 / 4) (by positivity)
  have h_b2_ev := eventually_log_cube_mul_div_rpow_le (by norm_num : (0 : ℝ) < 3 / 4)
    (2 * I_pos / c_tail) (c0 / 4) (by positivity)
  have h_b3_ev : ∀ᶠ K : ℕ in atTop,
      Real.log (K : ℝ) ^ 3 * (256 / (c_tail * N * Real.log (K : ℝ) ^ 4)) ≤ c0 / 4 := by
    have hlim : Tendsto (fun K : ℕ ↦ (256 / (c_tail * N)) / Real.log (K : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hlim' : Tendsto (fun K : ℕ ↦
        Real.log (K : ℝ) ^ 3 * (256 / (c_tail * N * Real.log (K : ℝ) ^ 4))) atTop (𝓝 0) := by
      refine hlim.congr' (by
        filter_upwards [eventually_ge_atTop 2] with K hK
        have hK1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 1 < K)
        have hlog : Real.log (K : ℝ) ≠ 0 := (Real.log_pos hK1).ne'
        field_simp)
    exact ((tendsto_order.1 hlim').2 (c0 / 4) (by positivity)).mono fun _ h ↦ h.le
  have h_ev : ∀ᶠ K : ℕ in atTop, (c0 / 4) / Real.log (K : ℝ) ^ 3 ≤
      |∫ x : ℝ, q x * (x - compandingQuantizer logisticDensity K x)| := by
    filter_upwards [eventually_ge_atTop 100, h_log_ge, h_b1_ev, h_b2_ev, h_b3_ev] with
      K hK hlog4 h_b1 h_b2 h_b3
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hK_100 : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    set xm : ℝ := (1 / 4 : ℝ) * Real.log (K : ℝ); set rK : ℝ := Real.log (2 * (K : ℝ) - 1)
    have hxm_pos : 0 < xm := by dsimp [xm]; linarith
    have hxm_le_rK : xm ≤ rK :=
      (by dsimp [xm]; linarith : xm ≤ Real.log (K : ℝ)).trans (Real.log_le_log hK_pos (by linarith))
    let F : ℝ → ℝ := fun x ↦ q x * (x - compandingQuantizer logisticDensity K x)
    have hF_int := integrable_skewHeavy_quant_err (K := K) (by omega)
    have h_iic : ∀ {a b : ℝ}, a ≤ b → ∫ x in Set.Iic b, F x =
        (∫ x in Set.Iic a, F x) + ∫ x in Set.Ioc a b, F x := fun hab ↦ by
      rw [← Set.Iic_union_Ioc_eq_Iic hab]
      exact setIntegral_union (Set.disjoint_iff.2 fun _ ⟨h1, h2⟩ ↦ h2.1.not_ge h1)
        measurableSet_Ioc hF_int.integrableOn hF_int.integrableOn
    have hall : ∫ x : ℝ, F x = (∫ x in Set.Iic rK, F x) + ∫ x in Set.Ioi rK, F x := by
      rw [← setIntegral_univ (f := F), ← Set.Iic_union_Ioi (a := rK)]
      exact setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hF_int.integrableOn hF_int.integrableOn
    have hsplit : (∫ x : ℝ, F x) = (∫ x in Set.Iic (0 : ℝ), F x) +
        (∫ x in Set.Ioc (0 : ℝ) xm, F x) + (∫ x in Set.Ioc xm rK, F x) +
        (∫ x in Set.Ioi rK, F x) := by linarith [h_iic hxm_pos.le, h_iic hxm_le_rK]
    have hlog3_pos : 0 < Real.log (K : ℝ) ^ 3 := by positivity
    have h_low : (c0 / 4) / Real.log (K : ℝ) ^ 3 ≤ ∫ x : ℝ, F x := by
      linarith [(abs_le.1 (hneg_bd K (by omega))).1,
        (abs_le.1 (skewHeavy_Ioc_zero_bound hc_tail_pos h_err_bd hK)).1,
        (abs_le.1 (skewHeavy_Ioc_mid_bound hc_tail_pos h_err_bd hK hlog4)).1,
        (le_div_iff₀' hlog3_pos).2 h_b1, (le_div_iff₀' hlog3_pos).2 h_b2,
        (le_div_iff₀' hlog3_pos).2 h_b3, skewHeavy_Ioi_tail_bound hK hlog4,
        (by ring : c0 / Real.log (K : ℝ) ^ 3 = 4 * ((c0 / 4) / Real.log (K : ℝ) ^ 3))]
    exact h_low.trans (le_abs_self _)
  have h_scaled : Tendsto (fun K : ℕ ↦ (c0 / 4) * ((K : ℝ) ^ 2 / Real.log (K : ℝ) ^ 3))
      atTop atTop := Tendsto.const_mul_atTop (by positivity) h_main_tendsto
  refine tendsto_atTop_mono' atTop ?_ h_scaled
  filter_upwards [h_ev] with K hK_ev
  exact (mul_le_mul_of_nonneg_left hK_ev (sq_nonneg (K : ℝ))).trans_eq' (by ring)

/-! ### Part 3: Counterexample to Lemma 4 Proof-Step Asymptotic Fallacy -/

/-- Witness `a(K_X, K_Y) = 1 / (K_X^2 K_Y^2 √(K_X K_Y))` showing `o(K_X^{-2} K_Y^{-2})` does not
imply `K_X K_Y · a(K_X, K_Y) = O(K_X^{-2} K_Y^{-2})`. -/
def mixedSumWitness (K_X K_Y : ℕ) : ℝ :=
  1 / ((K_X : ℝ) ^ 2 * (K_Y : ℝ) ^ 2 * Real.sqrt ((K_X : ℝ) * (K_Y : ℝ)))

theorem mixedSumWitness_def (K_X K_Y : ℕ) :
    mixedSumWitness K_X K_Y =
      1 / ((K_X : ℝ) ^ 2 * (K_Y : ℝ) ^ 2 * Real.sqrt ((K_X : ℝ) * (K_Y : ℝ))) := by rfl

/-- Counterexample to the proof step `O(K_X K_Y) o(K_X^{-2} K_Y^{-2}) = O(K_X^{-2} K_Y^{-2})` in
Appendix A.4 Lemma 4 (`\label{lem:mixed_cell_bound}`, lines 998–1002). -/
theorem lem_mixed_sum_order_counterexample :
    Tendsto (fun p : ℕ × ℕ ↦
        mixedSumWitness p.1 p.2 / (1 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)))
      (atTop ×ˢ atTop) (𝓝 0) ∧
    Tendsto (fun p : ℕ × ℕ ↦
        ((p.1 : ℝ) * (p.2 : ℝ) * mixedSumWitness p.1 p.2) /
          (1 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)))
      (atTop ×ˢ atTop) atTop := by
  have hprod : Tendsto (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ)) (atTop ×ˢ atTop) atTop := by
    rw [tendsto_atTop]; intro B
    filter_upwards [(eventually_ge_atTop (max 1 (Nat.ceil B))).prod_mk
      (eventually_ge_atTop 1)] with p hp
    have h1 : B ≤ (p.1 : ℝ) :=
      (Nat.le_ceil B).trans (by exact_mod_cast (le_max_right 1 _ |>.trans hp.1))
    have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (le_max_left 1 _ |>.trans hp.1)
    have hp2 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2
    nlinarith
  have hsqrt : Tendsto (fun p : ℕ × ℕ ↦ Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)))
      (atTop ×ˢ atTop) atTop := Real.tendsto_sqrt_atTop.comp hprod
  have h_eq : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      mixedSumWitness p.1 p.2 / (1 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) =
        1 / Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)) ∧
      ((p.1 : ℝ) * (p.2 : ℝ) * mixedSumWitness p.1 p.2) /
          (1 / ((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2)) =
        Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)) := fun p hp1 hp2 ↦ by
    have h1 : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp1
    have h2 : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hp2
    have hs : Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (mul_pos h1 h2)).ne'
    rw [mixedSumWitness_def]
    exact ⟨by field_simp, by field_simp; rw [Real.sq_sqrt (mul_pos h1 h2).le]⟩
  have hpos : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, 1 ≤ p.1 ∧ 1 ≤ p.2 :=
    (eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)
  refine ⟨(tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt |>.congr' ?_, hsqrt.congr' ?_⟩
  · filter_upwards [hpos] with p hp; exact (h_eq p hp.1 hp.2).1.symm
  · filter_upwards [hpos] with p hp; exact (h_eq p hp.1 hp.2).2.symm

end Papers.arxiv_2603_19559
