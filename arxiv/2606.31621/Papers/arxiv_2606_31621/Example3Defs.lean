module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wilkinson, Christopher Ferro,
   "Calibrated Probability Forecast Sequences and Measure-Valued Martingales", arXiv:2606.31621,
   https://arxiv.org/abs/2606.31621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2606_31621.Defs
public import «Papers».arxiv_2606_31621.RevisionCore
public import «Papers».arxiv_2606_31621.GaussianCalc

/-!
# Deterministic Distributions and Forecast Functions for Example 6.3

This module defines and establishes the deterministic analytic and measurability properties of the
distributions and cumulative distribution functions used in Example 6.3 (`main.tex`, lines
680–851) of Wilkinson and Ferro, *Calibrated Probability Forecast Sequences and Measure-Valued
Martingales* (`arXiv:2606.31621v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `ex3BernoulliHalf`: symmetric Bernoulli distribution on `Fin 2` with probability `1 / 2` on `0`
  and `1`.
* `ex3F3`: Dirac forecast `F_3` concentrated at `y_0`, with quantile inverse `F_3⁻¹(u) = y_0`.
* `ex3FDefault`: default distribution function built from the inverse cubic `G = ex3Inv` on
  `[0, 1]`, with continuity, strict monotonicity on `[0, 1]`, and quantile `ex3Cubic`.
* `ex3F2` and `ex3F1`: piecewise affine / default random distribution functions for `F_2` and
  `F_1`, together with their `@[simp]` evaluation lemmas, global continuity, joint measurability,
  quantile formulas, and sublevel integral identities on `(0, 1]`.
-/

public section

namespace Papers.arxiv_2606_31621

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ## Section 1: Symmetric Bernoulli Measure and `ex3F3` -/

/-- The symmetric Bernoulli distribution $\mathrm{Bernoulli}(1/2)$ on `Fin 2`
(Example 6.3, line 683). -/
noncomputable def ex3BernoulliHalf : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- Unfolding characterization of `ex3BernoulliHalf`. -/
theorem ex3BernoulliHalf_def :
    ex3BernoulliHalf = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
  unfold ex3BernoulliHalf
  rfl

instance instIsProbabilityMeasureEx3BernoulliHalf : IsProbabilityMeasure ex3BernoulliHalf :=
  ⟨by
    rw [ex3BernoulliHalf_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, mul_one, ENNReal.add_halves]⟩

/-- Expectation against `ex3BernoulliHalf`. -/
theorem integral_ex3BernoulliHalf (f : Fin 2 → ℝ) :
    ∫ a, f a ∂ex3BernoulliHalf = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  have h0 : ex3BernoulliHalf.real {(0 : Fin 2)} = (1 / 2 : ℝ) := by
    rw [Measure.real, ex3BernoulliHalf_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    norm_num
  have h1 : ex3BernoulliHalf.real {(1 : Fin 2)} = (1 / 2 : ℝ) := by
    rw [Measure.real, ex3BernoulliHalf_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    norm_num
  rw [h0, h1, smul_eq_mul, smul_eq_mul]

private lemma quantileCdf_eq_of_le_of_forall_lt {F : CdfFun} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {q : ℝ} (hq_ge : u ≤ F q) (hq_lt : ∀ y < q, F y < u) :
    quantileCdf F u = q := by
  refine le_antisymm ((quantileCdf_le_iff F hu q).mpr hq_ge) (not_lt.mp fun hlt ↦ ?_)
  have h1 : u ≤ F (quantileCdf F u) := (quantileCdf_le_iff F hu (quantileCdf F u)).mp le_rfl
  linarith [hq_lt _ hlt]

private lemma ite_le_eq_ite_lt (a : ℝ) (f g : ℝ → ℝ) (hfg : f a = g a) (y : ℝ) :
    (if y ≤ a then f y else g y) = if y < a then f y else g y := by
  rcases lt_trichotomy y a with h | rfl | h
  · simp only [h, h.le, ↓reduceIte]
  · simp only [le_refl, lt_self_iff_false, ↓reduceIte, hfg]
  · simp only [not_le_of_gt h, not_lt_of_gt h, ↓reduceIte]

private lemma monotone_if_le {a : ℝ} {f g : ℝ → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfg : f a ≤ g a) :
    Monotone (fun y ↦ if y ≤ a then f y else g y) := by
  intro x y hxy
  by_cases hy : y ≤ a
  · simp only [hxy.trans hy, hy, ↓reduceIte]; exact hf hxy
  · push Not at hy
    by_cases hx : x ≤ a
    · simp only [hx, not_le_of_gt hy, ↓reduceIte]; exact (hf hx).trans (hfg.trans (hg hy.le))
    · simp only [hx, not_le_of_gt hy, ↓reduceIte]; exact hg hxy

private lemma continuous_and_monotone_if_le (a : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f ∧ Monotone f) (hg : Continuous g ∧ Monotone g) (hfg : f a = g a) :
    Continuous (fun y ↦ if y ≤ a then f y else g y) ∧
      Monotone (fun y ↦ if y ≤ a then f y else g y) :=
  ⟨Continuous.if_le hf.1 hg.1 continuous_id continuous_const fun _ hy ↦ hy ▸ hfg,
    monotone_if_le hf.2 hg.2 hfg.le⟩

private noncomputable def mkUnitCdf (f : ℝ → ℝ) (hc : Continuous f) (hm : Monotone f)
    (h0 : ∀ y ≤ 0, f y = 0) (h1 : ∀ y ≥ 1, f y = 1) : CdfFun where
  toStieltjes :=
    { toFun := f
      mono' := hm
      right_continuous' := fun y ↦ hc.continuousAt.continuousWithinAt }
  tendsto_atBot := tendsto_const_nhds.congr'
    (by filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy; exact (h0 y hy).symm)
  tendsto_atTop := tendsto_const_nhds.congr'
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy; exact (h1 y hy).symm)

/-- The point-mass distribution function $F_3$ at $y_0$ (Example 6.3, Eqs. 687–690). -/
noncomputable def ex3F3 (y₀ : ℝ) : CdfFun :=
  phiCdf (diracProbMeasure y₀)

/-- Unfolding characterization of `ex3F3`. -/
theorem ex3F3_def (y₀ : ℝ) : ex3F3 y₀ = phiCdf (diracProbMeasure y₀) := by
  unfold ex3F3
  rfl

/-- Evaluation of `ex3F3 y₀` at `y : ℝ` (Example 6.3, Eqs. 687–690). -/
@[simp]
theorem ex3F3_apply (y₀ y : ℝ) :
    ex3F3 y₀ y = if y < y₀ then 0 else 1 := by
  rw [ex3F3_def, phiCdf_apply_eq_real, diracProbMeasure_real_apply y₀ measurableSet_Iic]
  by_cases hy : y < y₀
  · have hnot : y₀ ∉ Iic y := by simp only [mem_Iic, not_le]; exact hy
    rw [ite_eq_left hy, Set.indicator_of_notMem hnot]
  · have hmem : y₀ ∈ Iic y := by simp only [mem_Iic]; exact le_of_not_gt hy
    rw [ite_eq_right hy, Set.indicator_of_mem hmem]

/-- Measurability of `y₀ ↦ ex3F3 y₀`. -/
theorem measurable_ex3F3 : Measurable ex3F3 := by
  have h_eq : ex3F3 = fun y₀ ↦ phiCdf (diracProbMeasure y₀) := funext ex3F3_def
  rw [h_eq]
  exact phiCdf.measurable.comp measurable_diracProbMeasure

/-- Quantile inverse of `ex3F3 y₀` on `(0, 1)`: $F_3^{-1}(u) = y_0$. -/
theorem quantileCdf_ex3F3 (y₀ : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantileCdf (ex3F3 y₀) u = y₀ :=
  quantileCdf_eq_of_le_of_forall_lt hu (by simp [hu.2.le])
    fun y hy ↦ by rw [ex3F3_apply, ite_eq_left hy]; exact hu.1

/-! ## Section 2: Default Inverse-Cubic CDF `ex3FDefault` -/

private noncomputable def ex3FDefaultFun (y : ℝ) : ℝ :=
  ex3Inv (max 0 (min 1 y))

private lemma ex3FDefaultFun_eq_ite (y : ℝ) :
    ex3FDefaultFun y = if y < 0 then 0 else if y < 1 then ex3Inv y else 1 := by
  dsimp only [ex3FDefaultFun]
  by_cases hy0 : y < 0
  · rw [min_eq_right (hy0.le.trans zero_le_one), max_eq_left hy0.le, ex3Inv_zero, ite_eq_left hy0]
  · push Not at hy0
    by_cases hy1 : y < 1
    · rw [min_eq_right hy1.le, max_eq_right hy0, ite_eq_right (not_lt_of_ge hy0), ite_eq_left hy1]
    · push Not at hy1
      rw [min_eq_left hy1, max_eq_right zero_le_one, ex3Inv_one,
        ite_eq_right (not_lt_of_ge (zero_le_one.trans hy1)), ite_eq_right (not_lt_of_ge hy1)]

private lemma monotone_ex3FDefaultFun : Monotone ex3FDefaultFun := fun a b hab ↦
  strictMonoOn_ex3Inv.monotoneOn
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 a)⟩
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 b)⟩
    (max_le_max le_rfl (min_le_min le_rfl hab))

private lemma continuous_ex3FDefaultFun : Continuous ex3FDefaultFun :=
  continuousOn_ex3Inv.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    fun y ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 y)⟩

/-- The default cumulative distribution function built from `G = ex3Inv` on `[0, 1]`
(Example 6.3, Eqs. 705–709 & 766–770). -/
noncomputable def ex3FDefault : CdfFun :=
  mkUnitCdf ex3FDefaultFun continuous_ex3FDefaultFun monotone_ex3FDefaultFun
    (fun y hy ↦ by
      rw [ex3FDefaultFun_eq_ite]
      rcases lt_or_eq_of_le hy with h | rfl
      · exact ite_eq_left h
      · rw [ite_eq_right (lt_irrefl _), ite_eq_left zero_lt_one, ex3Inv_zero])
    (fun y hy ↦ by
      rw [ex3FDefaultFun_eq_ite, ite_eq_right (not_lt_of_ge (zero_le_one.trans hy)),
        ite_eq_right (not_lt_of_ge hy)])

/-- Evaluation of `ex3FDefault` at `y : ℝ`. -/
@[simp]
theorem ex3FDefault_apply (y : ℝ) :
    ex3FDefault y = if y < 0 then 0 else if y < 1 then ex3Inv y else 1 :=
  ex3FDefaultFun_eq_ite y

/-- Continuity of `ex3FDefault` on all of `ℝ`. -/
theorem continuous_ex3FDefault : Continuous ex3FDefault :=
  continuous_ex3FDefaultFun

/-- Strict monotonicity of `ex3FDefault` on `[0, 1]`. -/
theorem strictMonoOn_ex3FDefault : StrictMonoOn ex3FDefault (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have ha' : ex3FDefault a = ex3Inv a := by
    rw [ex3FDefault_apply, ite_eq_right (not_lt_of_ge ha.1), ite_eq_left (hab.trans_le hb.2)]
  have hb' : ex3FDefault b = ex3Inv b := by
    rw [ex3FDefault_apply, ite_eq_right (not_lt_of_ge hb.1)]
    by_cases hb1 : b < 1
    · rw [ite_eq_left hb1]
    · rw [ite_eq_right hb1, le_antisymm hb.2 (le_of_not_gt hb1), ex3Inv_one]
  rw [ha', hb']
  exact strictMonoOn_ex3Inv ha hb hab

/-- Quantile inverse of `ex3FDefault` on `(0, 1)`:
$G^{-1}(u) = \frac{5}{3}u - u^2 + \frac{1}{3}u^3$. -/
theorem quantileCdf_ex3FDefault {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantileCdf ex3FDefault u = ex3Cubic u := by
  have hc_mem : ex3Cubic u ∈ Ioo (0 : ℝ) 1 :=
    ⟨ex3Cubic_zero ▸ strictMono_ex3Cubic hu.1, ex3Cubic_one ▸ strictMono_ex3Cubic hu.2⟩
  have hval : ex3FDefault (ex3Cubic u) = u := by
    rw [ex3FDefault_apply, ite_eq_right (not_lt_of_ge hc_mem.1.le), ite_eq_left hc_mem.2,
      ex3Inv_ex3Cubic]
  refine quantileCdf_eq_of_le_of_forall_lt hu hval.ge fun y hy ↦ ?_
  by_cases hy0 : y < 0
  · rw [ex3FDefault_apply, ite_eq_left hy0]; exact hu.1
  · push Not at hy0
    rw [← hval]
    exact strictMonoOn_ex3FDefault ⟨hy0, hy.le.trans hc_mem.2.le⟩ ⟨hc_mem.1.le, hc_mem.2.le⟩ hy

/-- Evaluation of `ex3FDefault` at its quantile `quantileCdf ex3FDefault u` for `u ∈ (0, 1)`. -/
theorem ex3FDefault_quantileCdf {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ex3FDefault (quantileCdf ex3FDefault u) = u := by
  have hc_mem : ex3Cubic u ∈ Ioo (0 : ℝ) 1 :=
    ⟨ex3Cubic_zero ▸ strictMono_ex3Cubic hu.1, ex3Cubic_one ▸ strictMono_ex3Cubic hu.2⟩
  rw [quantileCdf_ex3FDefault hu, ex3FDefault_apply, ite_eq_right (not_lt_of_ge hc_mem.1.le),
    ite_eq_left hc_mem.2, ex3Inv_ex3Cubic]

/-! ## Section 3: Piecewise Construction of `ex3F2` -/

private lemma cont_mono_if_lt (a : ℝ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hmf : Monotone f)
    (hg : Continuous g) (hmg : Monotone g) (hfg : f a = g a) :
    Continuous (fun y ↦ if y < a then f y else g y) ∧
      Monotone (fun y ↦ if y < a then f y else g y) := by
  have heq : (fun y ↦ if y < a then f y else g y) = fun y ↦ if y ≤ a then f y else g y :=
    funext fun y ↦ (ite_le_eq_ite_lt a f g hfg y).symm
  rw [heq]
  exact continuous_and_monotone_if_le a ⟨hf, hmf⟩ ⟨hg, hmg⟩ hfg

private noncomputable def ex3F2Branch1Fun (x y : ℝ) : ℝ :=
  if y < 0 then 0
  else if y < 2 * x ^ 2 / 3 then (3 / (2 * x)) * y
  else if y < x then x
  else if y < 1 then y
  else 1

private lemma cont_mono_ex3F2Branch1Fun {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Continuous (ex3F2Branch1Fun x) ∧ Monotone (ex3F2Branch1Fun x) := by
  have hx0 : 0 < x := hx.1
  have h23 : 2 * x ^ 2 / 3 < x := by nlinarith [hx.2]
  have h4 := cont_mono_if_lt 1 (f := fun y : ℝ ↦ y) (g := fun _ ↦ 1)
    continuous_id monotone_id continuous_const monotone_const rfl
  have h3 := cont_mono_if_lt x (f := fun _ ↦ x) continuous_const monotone_const
    h4.1 h4.2 (ite_eq_left hx.2).symm
  have h2 := cont_mono_if_lt (2 * x ^ 2 / 3) (f := fun y : ℝ ↦ (3 / (2 * x)) * y)
    (by fun_prop) (monotone_id.const_mul (by positivity)) h3.1 h3.2
    (by rw [ite_eq_left h23]; field_simp [hx0.ne'])
  exact cont_mono_if_lt 0 (f := fun _ ↦ 0) continuous_const monotone_const h2.1 h2.2
    (by rw [ite_eq_left (show (0 : ℝ) < 2 * x ^ 2 / 3 by positivity), mul_zero])

private noncomputable def ex3F2Branch1 (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : CdfFun :=
  mkUnitCdf (ex3F2Branch1Fun x) (cont_mono_ex3F2Branch1Fun hx).1
    (cont_mono_ex3F2Branch1Fun hx).2
    (fun y hy ↦ by
      rcases lt_or_eq_of_le hy with hlt | rfl
      · simp only [ex3F2Branch1Fun, ite_eq_left hlt]
      · have hx0 : 0 < x := hx.1
        rw [ex3F2Branch1Fun, ite_eq_right (lt_irrefl _),
          ite_eq_left (show (0 : ℝ) < 2 * x ^ 2 / 3 by positivity), mul_zero])
    (fun y hy ↦ by
      have hx0 : 0 < x := hx.1
      rw [ex3F2Branch1Fun, ite_eq_right (by linarith : ¬ y < 0),
        ite_eq_right (by nlinarith [hx.2] : ¬ y < 2 * x ^ 2 / 3),
        ite_eq_right (by linarith [hx.2] : ¬ y < x), ite_eq_right (not_lt_of_ge hy)])

/-- The second random forecast distribution function $F_2(b, x)$ in Example 6.3
(Eqs. 695–709). -/
noncomputable def ex3F2 (b : Fin 2) (x : ℝ) : CdfFun :=
  if h : b = 1 ∧ x ∈ Ioo (0 : ℝ) 1 then ex3F2Branch1 x h.2 else ex3FDefault

/-- Evaluation of `ex3F2 b x` at `y : ℝ` (Example 6.3, Eqs. 695–709). -/
@[simp]
theorem ex3F2_apply (b : Fin 2) (x y : ℝ) :
    ex3F2 b x y =
      if b = 1 ∧ x ∈ Ioo (0 : ℝ) 1 then
        if y < 0 then 0
        else if y < 2 * x ^ 2 / 3 then (3 / (2 * x)) * y
        else if y < x then x
        else if y < 1 then y
        else 1
      else ex3FDefault y := by
  by_cases h : b = 1 ∧ x ∈ Ioo (0 : ℝ) 1
  · have h1 : ex3F2 b x = ex3F2Branch1 x h.2 := by unfold ex3F2; exact dite_eq_left h
    rw [h1, ite_eq_left h]; rfl
  · have h1 : ex3F2 b x = ex3FDefault := by unfold ex3F2; exact dite_eq_right h
    rw [h1, ite_eq_right h]

/-- In the complementary branch `¬ (b = 1 ∧ x ∈ Ioo 0 1)`, `ex3F2 b x = ex3FDefault`. -/
theorem ex3F2_eq_ex3FDefault {b : Fin 2} {x : ℝ} (h : ¬ (b = 1 ∧ x ∈ Ioo (0 : ℝ) 1)) :
    ex3F2 b x = ex3FDefault := by
  unfold ex3F2; exact dite_eq_right h

/-- Continuity of `ex3F2 b x` on `ℝ` for every `b : Fin 2` and `x : ℝ`. -/
theorem continuous_ex3F2 (b : Fin 2) (x : ℝ) : Continuous (ex3F2 b x) := by
  unfold ex3F2
  split_ifs with h
  · exact (cont_mono_ex3F2Branch1Fun h.2).1
  · exact continuous_ex3FDefault

/-- Joint measurability of `(b, x) ↦ ex3F2 b x`. -/
theorem measurable_ex3F2 :
    Measurable (fun p : Fin 2 × ℝ ↦ ex3F2 p.1 p.2) := by
  refine measurable_to_cdfFun fun y ↦ ?_
  have h_eq : (fun p : Fin 2 × ℝ ↦ ex3F2 p.1 p.2 y) =
      fun p : Fin 2 × ℝ ↦
        if p.1 = 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
          if y < 0 then 0
          else if y < 2 * p.2 ^ 2 / 3 then (3 / (2 * p.2)) * y
          else if y < p.2 then p.2
          else if y < 1 then y
          else 1
        else ex3FDefault y := by
    ext ⟨b, x⟩; exact ex3F2_apply b x y
  rw [h_eq]
  have hs : MeasurableSet {p : Fin 2 × ℝ | p.1 = 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1} :=
    (measurable_fst (measurableSet_singleton 1)).inter (measurable_snd measurableSet_Ioo)
  refine Measurable.ite hs ?_ measurable_const
  refine Measurable.ite (MeasurableSet.const _) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_const
    ((measurable_const.mul (measurable_snd.pow_const 2)).div_const 3))
    ((measurable_const.div (measurable_const.mul measurable_snd)).mul measurable_const) ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_snd
    measurable_const

/-- Quantile inverse of `ex3F2 1 x` for `x ∈ (0, 1)` and `u ∈ (0, 1)`. -/
theorem quantileCdf_ex3F2_branch1 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantileCdf (ex3F2 1 x) u =
      if u < x then (2 * x / 3) * u else if u = x then 2 * x ^ 2 / 3 else u := by
  have hx0 : 0 < x := hx.1
  have h23 : 2 * x ^ 2 / 3 < x := by nlinarith [hx.2]
  by_cases hux : u < x
  · rw [ite_eq_left hux]
    have hq0 : ¬ (2 * x / 3) * u < 0 := not_lt_of_ge (mul_nonneg (by positivity) hu.1.le)
    have hq2 : (2 * x / 3) * u < 2 * x ^ 2 / 3 := by nlinarith
    have hval : ex3F2 1 x ((2 * x / 3) * u) = u := by
      rw [ex3F2_apply, ite_eq_left ⟨rfl, hx⟩, ite_eq_right hq0, ite_eq_left hq2]
      field_simp [hx0.ne']
    refine quantileCdf_eq_of_le_of_forall_lt hu hval.ge fun y hy ↦ ?_
    rw [ex3F2_apply, ite_eq_left ⟨rfl, hx⟩]
    by_cases hy0 : y < 0
    · rw [ite_eq_left hy0]; exact hu.1
    · rw [ite_eq_right hy0, ite_eq_left (hy.trans hq2)]
      have hmul := mul_lt_mul_of_pos_left hy (show (0 : ℝ) < 3 / (2 * x) by positivity)
      have hqeq : (3 / (2 * x)) * ((2 * x / 3) * u) = u := by field_simp [hx0.ne']
      linarith
  · rw [ite_eq_right hux]
    by_cases heq : u = x
    · subst heq
      rw [ite_eq_left rfl]
      have hval : ex3F2 1 u (2 * u ^ 2 / 3) = u := by
        rw [ex3F2_apply, ite_eq_left ⟨rfl, hx⟩,
          ite_eq_right (not_lt_of_ge (by positivity : (0 : ℝ) ≤ 2 * u ^ 2 / 3)),
          ite_eq_right (lt_irrefl _), ite_eq_left h23]
      refine quantileCdf_eq_of_le_of_forall_lt hu hval.ge fun y hy ↦ ?_
      rw [ex3F2_apply, ite_eq_left ⟨rfl, hx⟩]
      by_cases hy0 : y < 0
      · rw [ite_eq_left hy0]; exact hu.1
      · rw [ite_eq_right hy0, ite_eq_left hy]
        have hmul := mul_lt_mul_of_pos_left hy (show (0 : ℝ) < 3 / (2 * u) by positivity)
        have hqeq : (3 / (2 * u)) * (2 * u ^ 2 / 3) = u := by field_simp [hx0.ne']
        linarith
    · rw [ite_eq_right heq]
      have hxu : x < u := lt_of_le_of_ne (le_of_not_gt hux) (Ne.symm heq)
      have hval : ex3F2 1 x u = u := by
        rw [ex3F2_apply, ite_eq_left ⟨rfl, hx⟩, ite_eq_right (not_lt_of_gt hu.1),
          ite_eq_right (not_lt_of_gt (h23.trans hxu)), ite_eq_right (not_lt_of_gt hxu),
          ite_eq_left hu.2]
      refine quantileCdf_eq_of_le_of_forall_lt hu hval.ge fun y hy ↦ ?_
      rw [ex3F2_apply, ite_eq_left ⟨rfl, hx⟩]
      by_cases hy0 : y < 0
      · rw [ite_eq_left hy0]; exact hu.1
      · rw [ite_eq_right hy0]
        by_cases hy2 : y < 2 * x ^ 2 / 3
        · rw [ite_eq_left hy2]
          have hmul := mul_lt_mul_of_pos_left hy2 (show (0 : ℝ) < 3 / (2 * x) by positivity)
          have hqeq : (3 / (2 * x)) * (2 * x ^ 2 / 3) = x := by field_simp [hx0.ne']
          linarith
        · rw [ite_eq_right hy2]
          by_cases hyx : y < x
          · rw [ite_eq_left hyx]; exact hxu
          · rw [ite_eq_right hyx, ite_eq_left (hy.trans hu.2)]; exact hy

/-- Quantile inverse of `ex3F2 b x` in the default branch `¬ (b = 1 ∧ x ∈ Ioo 0 1)`. -/
theorem quantileCdf_ex3F2_default {b : Fin 2} {x : ℝ} (h : ¬ (b = 1 ∧ x ∈ Ioo (0 : ℝ) 1))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    quantileCdf (ex3F2 b x) u = ex3Cubic u := by
  rw [ex3F2_eq_ex3FDefault h, quantileCdf_ex3FDefault hu]

/-! ## Section 4: First Forecast Distribution Function `ex3F1` -/

private noncomputable def ex3F1Branch01Fun (x y : ℝ) : ℝ :=
  if y < 0 then 0
  else if y < 2 * x ^ 2 / 3 then (1 / x) * y
  else if y < x then (y + 2 * x - 2 * x ^ 2) / (3 - 2 * x)
  else if y < 1 then y
  else 1

private lemma cont_mono_ex3F1Branch01Fun {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Continuous (ex3F1Branch01Fun x) ∧ Monotone (ex3F1Branch01Fun x) := by
  have hx0 : 0 < x := hx.1
  have h32x : 0 < 3 - 2 * x := by linarith [hx.2]
  have h23 : 2 * x ^ 2 / 3 < x := by nlinarith [hx.2]
  have h4 := cont_mono_if_lt 1 (f := fun y : ℝ ↦ y) (g := fun _ ↦ 1)
    continuous_id monotone_id continuous_const monotone_const rfl
  have h3 := cont_mono_if_lt x (f := fun y : ℝ ↦ (y + 2 * x - 2 * x ^ 2) / (3 - 2 * x))
    (by fun_prop) (fun _ _ hab ↦ div_le_div_of_nonneg_right (by linarith) h32x.le)
    h4.1 h4.2 (by rw [ite_eq_left hx.2, div_eq_iff h32x.ne']; ring)
  have h2 := cont_mono_if_lt (2 * x ^ 2 / 3) (f := fun y : ℝ ↦ (1 / x) * y)
    (by fun_prop) (monotone_id.const_mul (by positivity)) h3.1 h3.2
    (by rw [ite_eq_left h23, eq_div_iff h32x.ne']; field_simp [hx0.ne']; ring)
  exact cont_mono_if_lt 0 (f := fun _ ↦ 0) continuous_const monotone_const h2.1 h2.2
    (by rw [ite_eq_left (show (0 : ℝ) < 2 * x ^ 2 / 3 by positivity), mul_zero])

private noncomputable def ex3F1Branch01 (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : CdfFun :=
  mkUnitCdf (ex3F1Branch01Fun x) (cont_mono_ex3F1Branch01Fun hx).1
    (cont_mono_ex3F1Branch01Fun hx).2
    (fun y hy ↦ by
      rcases lt_or_eq_of_le hy with hlt | rfl
      · simp only [ex3F1Branch01Fun, ite_eq_left hlt]
      · have hx0 : 0 < x := hx.1
        rw [ex3F1Branch01Fun, ite_eq_right (lt_irrefl _),
          ite_eq_left (show (0 : ℝ) < 2 * x ^ 2 / 3 by positivity), mul_zero])
    (fun y hy ↦ by
      have hx0 : 0 < x := hx.1
      rw [ex3F1Branch01Fun, ite_eq_right (by linarith : ¬ y < 0),
        ite_eq_right (by nlinarith [hx.2] : ¬ y < 2 * x ^ 2 / 3),
        ite_eq_right (by linarith [hx.2] : ¬ y < x), ite_eq_right (not_lt_of_ge hy)])

private noncomputable def ex3F1Branch11Fun (x y : ℝ) : ℝ :=
  if y < 0 then 0
  else if y < 2 * x ^ 2 / 9 then (3 / x) * y
  else if y < 2 * x ^ 2 / 3 then (3 / (4 * x)) * y + x / 2
  else if y < x then x
  else if y < 1 then y
  else 1

private lemma cont_mono_ex3F1Branch11Fun {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Continuous (ex3F1Branch11Fun x) ∧ Monotone (ex3F1Branch11Fun x) := by
  have hx0 : 0 < x := hx.1
  have h29 : 2 * x ^ 2 / 9 < 2 * x ^ 2 / 3 := by nlinarith
  have h23 : 2 * x ^ 2 / 3 < x := by nlinarith [hx.2]
  have h5 := cont_mono_if_lt 1 (f := fun y : ℝ ↦ y) (g := fun _ ↦ 1)
    continuous_id monotone_id continuous_const monotone_const rfl
  have h4 := cont_mono_if_lt x (f := fun _ ↦ x) continuous_const monotone_const
    h5.1 h5.2 (ite_eq_left hx.2).symm
  have h3 := cont_mono_if_lt (2 * x ^ 2 / 3) (f := fun y : ℝ ↦ (3 / (4 * x)) * y + x / 2)
    (by fun_prop) ((monotone_id.const_mul (by positivity)).add_const _) h4.1 h4.2
    (by rw [ite_eq_left h23]; field_simp [hx0.ne']; ring)
  have h2 := cont_mono_if_lt (2 * x ^ 2 / 9) (f := fun y : ℝ ↦ (3 / x) * y)
    (by fun_prop) (monotone_id.const_mul (by positivity)) h3.1 h3.2
    (by rw [ite_eq_left h29]; field_simp [hx0.ne']; ring)
  exact cont_mono_if_lt 0 (f := fun _ ↦ 0) continuous_const monotone_const h2.1 h2.2
    (by rw [ite_eq_left (show (0 : ℝ) < 2 * x ^ 2 / 9 by positivity), mul_zero])

private noncomputable def ex3F1Branch11 (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : CdfFun :=
  mkUnitCdf (ex3F1Branch11Fun x) (cont_mono_ex3F1Branch11Fun hx).1
    (cont_mono_ex3F1Branch11Fun hx).2
    (fun y hy ↦ by
      rcases lt_or_eq_of_le hy with hlt | rfl
      · simp only [ex3F1Branch11Fun, ite_eq_left hlt]
      · have hx0 : 0 < x := hx.1
        rw [ex3F1Branch11Fun, ite_eq_right (lt_irrefl _),
          ite_eq_left (show (0 : ℝ) < 2 * x ^ 2 / 9 by positivity), mul_zero])
    (fun y hy ↦ by
      have hx0 : 0 < x := hx.1
      rw [ex3F1Branch11Fun, ite_eq_right (by linarith : ¬ y < 0),
        ite_eq_right (by nlinarith [hx.2] : ¬ y < 2 * x ^ 2 / 9),
        ite_eq_right (by nlinarith [hx.2] : ¬ y < 2 * x ^ 2 / 3),
        ite_eq_right (by linarith [hx.2] : ¬ y < x), ite_eq_right (not_lt_of_ge hy)])

/-- The first random forecast distribution function $F_1(a, b, x)$ in Example 6.3
(Eqs. 745–770). -/
noncomputable def ex3F1 (a b : Fin 2) (x : ℝ) : CdfFun :=
  if h0 : a = 0 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1 then ex3F1Branch01 x h0.2.2
  else if h1 : a = 1 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1 then ex3F1Branch11 x h1.2.2
  else ex3FDefault

/-- Evaluation of `ex3F1 a b x` at `y : ℝ` (Example 6.3, Eqs. 745–770). -/
@[simp]
theorem ex3F1_apply (a b : Fin 2) (x y : ℝ) :
    ex3F1 a b x y =
      if a = 0 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1 then
        if y < 0 then 0
        else if y < 2 * x ^ 2 / 3 then (1 / x) * y
        else if y < x then (y + 2 * x - 2 * x ^ 2) / (3 - 2 * x)
        else if y < 1 then y
        else 1
      else if a = 1 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1 then
        if y < 0 then 0
        else if y < 2 * x ^ 2 / 9 then (3 / x) * y
        else if y < 2 * x ^ 2 / 3 then (3 / (4 * x)) * y + x / 2
        else if y < x then x
        else if y < 1 then y
        else 1
      else ex3FDefault y := by
  by_cases h0 : a = 0 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1
  · have h_eq : ex3F1 a b x = ex3F1Branch01 x h0.2.2 := by unfold ex3F1; exact dite_eq_left h0
    rw [h_eq, ite_eq_left h0]; rfl
  · rw [ite_eq_right h0]
    by_cases h1 : a = 1 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1
    · have h_eq : ex3F1 a b x = ex3F1Branch11 x h1.2.2 := by
        unfold ex3F1; rw [dite_eq_right h0, dite_eq_left h1]
      rw [h_eq, ite_eq_left h1]; rfl
    · have h_eq : ex3F1 a b x = ex3FDefault := by
        unfold ex3F1; rw [dite_eq_right h0, dite_eq_right h1]
      rw [h_eq, ite_eq_right h1]

/-- In the complementary branch `¬ (b = 1 ∧ x ∈ Ioo 0 1)`, `ex3F1 a b x = ex3FDefault`. -/
theorem ex3F1_eq_ex3FDefault {a b : Fin 2} {x : ℝ} (h : ¬ (b = 1 ∧ x ∈ Ioo (0 : ℝ) 1)) :
    ex3F1 a b x = ex3FDefault := by
  unfold ex3F1; rw [dite_eq_right (fun h0 ↦ h h0.2), dite_eq_right (fun h1 ↦ h h1.2)]

/-- Continuity of `ex3F1 a b x` on `ℝ` for all `a b : Fin 2` and `x : ℝ`. -/
theorem continuous_ex3F1 (a b : Fin 2) (x : ℝ) : Continuous (ex3F1 a b x) := by
  unfold ex3F1
  split_ifs with h0 h1
  · exact (cont_mono_ex3F1Branch01Fun h0.2.2).1
  · exact (cont_mono_ex3F1Branch11Fun h1.2.2).1
  · exact continuous_ex3FDefault

/-- Joint measurability of `((a, b), x) ↦ ex3F1 a b x`. -/
theorem measurable_ex3F1 :
    Measurable (fun p : (Fin 2 × Fin 2) × ℝ ↦ ex3F1 p.1.1 p.1.2 p.2) := by
  refine measurable_to_cdfFun fun y ↦ ?_
  have h_eq : (fun p : (Fin 2 × Fin 2) × ℝ ↦ ex3F1 p.1.1 p.1.2 p.2 y) =
      fun p : (Fin 2 × Fin 2) × ℝ ↦
        if p.1.1 = 0 ∧ p.1.2 = 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
          if y < 0 then 0
          else if y < 2 * p.2 ^ 2 / 3 then (1 / p.2) * y
          else if y < p.2 then (y + 2 * p.2 - 2 * p.2 ^ 2) / (3 - 2 * p.2)
          else if y < 1 then y
          else 1
        else if p.1.1 = 1 ∧ p.1.2 = 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 then
          if y < 0 then 0
          else if y < 2 * p.2 ^ 2 / 9 then (3 / p.2) * y
          else if y < 2 * p.2 ^ 2 / 3 then (3 / (4 * p.2)) * y + p.2 / 2
          else if y < p.2 then p.2
          else if y < 1 then y
          else 1
        else ex3FDefault y := by
    ext ⟨⟨a, b⟩, x⟩; exact ex3F1_apply a b x y
  rw [h_eq]
  have hs0 : MeasurableSet {p : (Fin 2 × Fin 2) × ℝ |
      p.1.1 = 0 ∧ p.1.2 = 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1} :=
    ((measurable_fst.comp measurable_fst) (measurableSet_singleton 0)).inter
      (((measurable_snd.comp measurable_fst) (measurableSet_singleton 1)).inter
        (measurable_snd measurableSet_Ioo))
  have hs1 : MeasurableSet {p : (Fin 2 × Fin 2) × ℝ |
      p.1.1 = 1 ∧ p.1.2 = 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1} :=
    ((measurable_fst.comp measurable_fst) (measurableSet_singleton 1)).inter
      (((measurable_snd.comp measurable_fst) (measurableSet_singleton 1)).inter
        (measurable_snd measurableSet_Ioo))
  refine Measurable.ite hs0 ?_ (Measurable.ite hs1 ?_ measurable_const)
  · refine Measurable.ite (MeasurableSet.const _) measurable_const ?_
    refine Measurable.ite (measurableSet_lt measurable_const
      ((measurable_const.mul (measurable_snd.pow_const 2)).div_const 3))
      ((measurable_const.div measurable_snd).mul measurable_const) ?_
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (((measurable_const.add (measurable_const.mul measurable_snd)).sub
        (measurable_const.mul (measurable_snd.pow_const 2))).div
        (measurable_const.sub (measurable_const.mul measurable_snd))) measurable_const
  · refine Measurable.ite (MeasurableSet.const _) measurable_const ?_
    refine Measurable.ite (measurableSet_lt measurable_const
      ((measurable_const.mul (measurable_snd.pow_const 2)).div_const 9))
      ((measurable_const.div measurable_snd).mul measurable_const) ?_
    refine Measurable.ite (measurableSet_lt measurable_const
      ((measurable_const.mul (measurable_snd.pow_const 2)).div_const 3))
      (((measurable_const.div (measurable_const.mul measurable_snd)).mul measurable_const).add
        (measurable_snd.div_const 2)) ?_
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_snd
      measurable_const

/-! ## Section 5: Conditional CDF Formulas and Sublevel Integrals on `(0, 1]` -/

/-- Conditional CDF $\mathbb{P}(F_1(F_2^{-1}(U_2)) \le t \mid A, B, X)$ in the branch
$A = 0, B = 1, X = x \in (0, 1)$ (Example 6.3, Eqs. 777–783). -/
noncomputable def ex3CondCdf12Branch01 (x t : ℝ) : ℝ :=
  if t < 0 then 0 else if t < 2 * x / 3 then (3 / 2 : ℝ) * t else if t < x then x
  else if t < 1 then t else 1

/-- Application lemma for `ex3CondCdf12Branch01`. -/
@[simp]
theorem ex3CondCdf12Branch01_apply (x t : ℝ) :
    ex3CondCdf12Branch01 x t =
      if t < 0 then 0 else if t < 2 * x / 3 then (3 / 2 : ℝ) * t else if t < x then x
      else if t < 1 then t else 1 := by
  rw [ex3CondCdf12Branch01]

/-- Conditional CDF $\mathbb{P}(F_1(F_2^{-1}(U_2)) \le t \mid A, B, X)$ in the branch
$A = 1, B = 1, X = x \in (0, 1)$ (Example 6.3, Eqs. 787–793). -/
noncomputable def ex3CondCdf12Branch11 (x t : ℝ) : ℝ :=
  if t < 0 then 0 else if t < 2 * x / 3 then (1 / 2 : ℝ) * t else if t < x then 2 * t - x
  else if t < 1 then t else 1

/-- Application lemma for `ex3CondCdf12Branch11`. -/
@[simp]
theorem ex3CondCdf12Branch11_apply (x t : ℝ) :
    ex3CondCdf12Branch11 x t =
      if t < 0 then 0 else if t < 2 * x / 3 then (1 / 2 : ℝ) * t else if t < x then 2 * t - x
      else if t < 1 then t else 1 := by
  rw [ex3CondCdf12Branch11]

/-- Average of the two `ex3CondCdf12` branches over $A \sim \mathrm{Bernoulli}(1/2)$
for $x \in (0, 1)$ (Example 6.3, Eqs. 805–812). -/
theorem ex3CondCdf12_avg_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    (1 / 2 : ℝ) * ex3CondCdf12Branch01 x t + (1 / 2 : ℝ) * ex3CondCdf12Branch11 x t =
      if t < 0 then 0 else if t < 1 then t else 1 := by
  by_cases ht0 : t < 0
  · simp [ht0]
  push Not at ht0
  by_cases ht23 : t < 2 * x / 3
  · have ht1 : t < 1 := (by linarith [hx.1] : t < x).trans hx.2
    simp only [ex3CondCdf12Branch01_apply, ex3CondCdf12Branch11_apply,
      ite_eq_right (not_lt_of_ge ht0), ite_eq_left ht23, ite_eq_left ht1]; ring
  · push Not at ht23
    by_cases htx : t < x
    · simp only [ex3CondCdf12Branch01_apply, ex3CondCdf12Branch11_apply,
        ite_eq_right (not_lt_of_ge ht0), ite_eq_right (not_lt_of_ge ht23),
        ite_eq_left htx, ite_eq_left (htx.trans hx.2)]; ring
    · push Not at htx
      by_cases ht1 : t < 1
      · simp only [ex3CondCdf12Branch01_apply, ex3CondCdf12Branch11_apply,
          ite_eq_right (not_lt_of_ge ht0), ite_eq_right (not_lt_of_ge ht23),
          ite_eq_right (not_lt_of_ge htx), ite_eq_left ht1]; ring
      · push Not at ht1
        simp only [ex3CondCdf12Branch01_apply, ex3CondCdf12Branch11_apply,
          ite_eq_right (not_lt_of_ge ht0), ite_eq_right (not_lt_of_ge ht23),
          ite_eq_right (not_lt_of_ge htx), ite_eq_right (not_lt_of_ge ht1)]; norm_num

private lemma setIntegral_Ioc_unit_of_iff_le {S : Set ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hS : ∀ y ∈ Ioo (0 : ℝ) 1, y ∈ S ↔ y ≤ r) :
    ∫ y in Ioc (0 : ℝ) 1, S.indicator (fun _ ↦ (1 : ℝ)) y = r := by
  rw [integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo, Set.indicator_indicator]
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · have heq : Ioo (0 : ℝ) 1 ∩ S = Ioo (0 : ℝ) 1 := by
      ext y; simp only [mem_inter_iff, mem_Ioo, and_iff_left_iff_imp]
      exact fun hy ↦ (hS y hy).mpr hy.2.le
    rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  · have heq : Ioo (0 : ℝ) 1 ∩ S = Ioc (0 : ℝ) r := by
      ext y; simp only [mem_inter_iff, mem_Ioo, mem_Ioc]
      exact ⟨fun ⟨hy, hyS⟩ ↦ ⟨hy.1, (hS y hy).mp hyS⟩,
        fun ⟨hy0, hyr⟩ ↦ ⟨⟨hy0, hyr.trans_lt hr1'⟩, (hS y ⟨hy0, hyr.trans_lt hr1'⟩).mpr hyr⟩⟩
    rw [heq, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hr0]

private lemma setIntegral_Ioc_unit_zero {φ : ℝ → ℝ} {t : ℝ}
    (h : ∀ y ∈ Ioo (0 : ℝ) 1, t < φ y) :
    ∫ y in Ioc (0 : ℝ) 1, ({y : ℝ | φ y ≤ t}).indicator (fun _ ↦ (1 : ℝ)) y = 0 :=
  setIntegral_Ioc_unit_of_iff_le le_rfl zero_le_one fun y hy ↦ by
    rw [Set.mem_ofPred_eq]
    exact ⟨fun hle ↦ absurd (h y hy) (not_lt_of_ge hle), fun hy0 ↦ absurd hy0 (not_le_of_gt hy.1)⟩

private lemma setIntegral_Ioc_unit_one {φ : ℝ → ℝ} {t : ℝ}
    (h : ∀ y ∈ Ioo (0 : ℝ) 1, φ y ≤ t) :
    ∫ y in Ioc (0 : ℝ) 1, ({y : ℝ | φ y ≤ t}).indicator (fun _ ↦ (1 : ℝ)) y = 1 :=
  setIntegral_Ioc_unit_of_iff_le zero_le_one le_rfl fun y hy ↦ by
    rw [Set.mem_ofPred_eq]; exact ⟨fun _ ↦ hy.2.le, fun _ ↦ h y hy⟩

private lemma setIntegral_Ioc_unit_of_mono_lt {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Ioo (0 : ℝ) 1))
    {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h_le : 0 < r → φ r ≤ t) (h_gt : ∀ y ∈ Ioo (0 : ℝ) 1, r < y → t < φ y) :
    ∫ y in Ioc (0 : ℝ) 1, ({y : ℝ | φ y ≤ t}).indicator (fun _ ↦ (1 : ℝ)) y = r :=
  setIntegral_Ioc_unit_of_iff_le hr0 hr1.le fun y hy ↦ by
    rw [Set.mem_ofPred_eq]
    exact ⟨fun hle ↦ not_lt.mp fun hlt ↦ absurd hle (not_le_of_gt (h_gt y hy hlt)),
      fun hyr ↦ (hφ hy ⟨hy.1.trans_le hyr, hr1⟩ hyr).trans (h_le (hy.1.trans_le hyr))⟩

private lemma integral_Ioc_ex3FDefault_le (t : ℝ) :
    ∫ y in Ioc (0 : ℝ) 1, ({y : ℝ | ex3FDefault y ≤ t}).indicator (fun _ ↦ (1 : ℝ)) y =
      ex3CondCdf23Branch0 t := by
  by_cases ht0 : t < 0
  · rw [ex3CondCdf23Branch0_apply, ite_eq_left ht0]
    refine setIntegral_Ioc_unit_zero fun y hy ↦ ?_
    have hz : ex3FDefault 0 = 0 := by
      rw [ex3FDefault_apply, ite_eq_right (lt_irrefl _), ite_eq_left zero_lt_one, ex3Inv_zero]
    exact ht0.trans (hz ▸ strictMonoOn_ex3FDefault ⟨le_rfl, zero_le_one⟩ ⟨hy.1.le, hy.2.le⟩ hy.1)
  · push Not at ht0
    by_cases ht1 : t < 1
    · rw [ex3CondCdf23Branch0_apply, ite_eq_right (not_lt_of_ge ht0), ite_eq_left ht1]
      have hc0 : 0 ≤ ex3Cubic t := ex3Cubic_zero ▸ strictMono_ex3Cubic.monotone ht0
      have hc1 : ex3Cubic t < 1 := ex3Cubic_one ▸ strictMono_ex3Cubic ht1
      refine setIntegral_Ioc_unit_of_mono_lt (ex3FDefault.mono.monotoneOn _) hc0 hc1
        (fun h0 ↦ by rw [ex3FDefault_apply, ite_eq_right (not_lt_of_gt h0),
          ite_eq_left hc1, ex3Inv_ex3Cubic])
        fun y hy hlt ↦ ?_
      rw [ex3FDefault_apply, ite_eq_right (not_lt_of_gt hy.1), ite_eq_left hy.2]
      calc t = ex3Inv (ex3Cubic t) := (ex3Inv_ex3Cubic t).symm
        _ < ex3Inv y := strictMonoOn_ex3Inv ⟨hc0, hc1.le⟩ ⟨hy.1.le, hy.2.le⟩ hlt
    · push Not at ht1
      rw [ex3CondCdf23Branch0_apply, ite_eq_right (not_lt_of_ge ht0),
        ite_eq_right (not_lt_of_ge ht1)]
      exact setIntegral_Ioc_unit_one fun y _ ↦ (ex3FDefault.le_one y).trans ht1

/-- Deterministic conditional CDF integral for `ex3F2` against `𝒰((0, 1])`
(Example 6.3, Eqs. 715–730). -/
theorem integral_Ioc_indicator_ex3F2_le (b : Fin 2) (x t : ℝ) :
    ∫ y in Ioc (0 : ℝ) 1, ({y : ℝ | ex3F2 b x y ≤ t}).indicator (fun _ ↦ (1 : ℝ)) y =
      if b = 1 ∧ x ∈ Ioo (0 : ℝ) 1 then ex3CondCdf23Branch1 x t else ex3CondCdf23Branch0 t := by
  by_cases h : b = 1 ∧ x ∈ Ioo (0 : ℝ) 1
  · rw [ite_eq_left h]
    have hx := h.2
    have hx0 : 0 < x := hx.1
    have h23 : 2 * x ^ 2 / 3 < x := by nlinarith [hx.2]
    by_cases ht0 : t < 0
    · rw [ex3CondCdf23Branch1_apply, ite_eq_left ht0]
      refine setIntegral_Ioc_unit_zero fun y hy ↦ ?_
      rw [ex3F2_apply, ite_eq_left h, ite_eq_right (not_lt_of_gt hy.1)]
      have hy0 : 0 < y := hy.1
      split_ifs <;> linarith [show (0 : ℝ) < 3 / (2 * x) * y by positivity]
    · push Not at ht0
      by_cases htx : t < x
      · rw [ex3CondCdf23Branch1_apply, ite_eq_right (not_lt_of_ge ht0), ite_eq_left htx]
        have hr0 : 0 ≤ (2 * x / 3) * t := mul_nonneg (by positivity) ht0
        have hr1 : (2 * x / 3) * t < 1 := by nlinarith [hx.2]
        refine setIntegral_Ioc_unit_of_mono_lt ((ex3F2 b x).mono.monotoneOn _) hr0 hr1
          (fun _ ↦ by
            rw [ex3F2_apply, ite_eq_left h, ite_eq_right (not_lt_of_ge hr0),
              ite_eq_left (by nlinarith [hx.2] : (2 * x / 3) * t < 2 * x ^ 2 / 3)]
            exact (show (3 / (2 * x)) * ((2 * x / 3) * t) = t by field_simp [hx0.ne']).le)
          fun y hy hlt ↦ ?_
        rw [ex3F2_apply, ite_eq_left h, ite_eq_right (not_lt_of_gt hy.1)]
        by_cases hy2 : y < 2 * x ^ 2 / 3
        · rw [ite_eq_left hy2]
          have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 3 / (2 * x) by positivity)
          have heq : (3 / (2 * x)) * ((2 * x / 3) * t) = t := by field_simp [hx0.ne']
          linarith
        · rw [ite_eq_right hy2]
          by_cases hyx : y < x
          · rw [ite_eq_left hyx]; exact htx
          · rw [ite_eq_right hyx, ite_eq_left hy.2]; exact htx.trans_le (le_of_not_gt hyx)
      · push Not at htx
        by_cases ht1 : t < 1
        · rw [ex3CondCdf23Branch1_apply, ite_eq_right (not_lt_of_ge ht0),
            ite_eq_right (not_lt_of_ge htx), ite_eq_left ht1]
          refine setIntegral_Ioc_unit_of_mono_lt ((ex3F2 b x).mono.monotoneOn _) ht0 ht1
            (fun _ ↦ by
              rw [ex3F2_apply, ite_eq_left h, ite_eq_right (not_lt_of_ge ht0),
                ite_eq_right (not_lt_of_ge (h23.le.trans htx)), ite_eq_right (not_lt_of_ge htx),
                ite_eq_left ht1])
            fun y hy hlt ↦ by
              rw [ex3F2_apply, ite_eq_left h, ite_eq_right (not_lt_of_gt hy.1),
                ite_eq_right (not_lt_of_gt (h23.trans (htx.trans_lt hlt))),
                ite_eq_right (not_lt_of_gt (htx.trans_lt hlt)), ite_eq_left hy.2]; exact hlt
        · push Not at ht1
          rw [ex3CondCdf23Branch1_apply, ite_eq_right (not_lt_of_ge ht0),
            ite_eq_right (not_lt_of_ge htx), ite_eq_right (not_lt_of_ge ht1)]
          exact setIntegral_Ioc_unit_one fun y _ ↦ ((ex3F2 b x).le_one y).trans ht1
  · rw [ite_eq_right h]; simp_rw [ex3F2_eq_ex3FDefault h]; exact integral_Ioc_ex3FDefault_le t

private lemma integral_Ioc_ex3F1_branch01 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    ∫ y in Ioc (0 : ℝ) 1, ({y : ℝ | ex3F1 0 1 x y ≤ t}).indicator (fun _ ↦ (1 : ℝ)) y =
      ex3CondCdf13Branch01 x t := by
  have hx0 : 0 < x := hx.1
  have h32x : 0 < 3 - 2 * x := by linarith [hx.2]
  have h23 : 2 * x ^ 2 / 3 < x := by nlinarith [hx.2]
  have h01 : (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 ∧ x ∈ Ioo (0 : ℝ) 1 := ⟨rfl, rfl, hx⟩
  by_cases ht0 : t < 0
  · rw [ex3CondCdf13Branch01_apply, ite_eq_left ht0]
    refine setIntegral_Ioc_unit_zero fun y hy ↦ ?_
    rw [ex3F1_apply, ite_eq_left h01, ite_eq_right (not_lt_of_gt hy.1)]
    have hy0 : 0 < y := hy.1
    split_ifs with h1 h2
    · linarith [show (0 : ℝ) < 1 / x * y by positivity]
    · exact ht0.trans (div_pos (by nlinarith [hx.2, not_lt.mp h1]) h32x)
    · exact ht0.trans hy.1
    · exact ht0.trans zero_lt_one
  · push Not at ht0
    by_cases ht23 : t < 2 * x / 3
    · rw [ex3CondCdf13Branch01_apply, ite_eq_right (not_lt_of_ge ht0), ite_eq_left ht23]
      have hr0 : 0 ≤ x * t := mul_nonneg hx0.le ht0
      have hr1 : x * t < 1 := by nlinarith [hx.2]
      refine setIntegral_Ioc_unit_of_mono_lt ((ex3F1 0 1 x).mono.monotoneOn _) hr0 hr1
        (fun _ ↦ by
          rw [ex3F1_apply, ite_eq_left h01, ite_eq_right (not_lt_of_ge hr0),
            ite_eq_left (by nlinarith [hx.2] : x * t < 2 * x ^ 2 / 3)]
          exact (show (1 / x) * (x * t) = t by field_simp [hx0.ne']).le)
        fun y hy hlt ↦ ?_
      rw [ex3F1_apply, ite_eq_left h01, ite_eq_right (not_lt_of_gt hy.1)]
      by_cases hy2 : y < 2 * x ^ 2 / 3
      · rw [ite_eq_left hy2]
        have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 1 / x by positivity)
        have heq : (1 / x) * (x * t) = t := by field_simp [hx0.ne']
        linarith
      · rw [ite_eq_right hy2]
        by_cases hyx : y < x
        · rw [ite_eq_left hyx]
          exact lt_of_lt_of_le ht23 ((le_div_iff₀ h32x).mpr (by nlinarith [not_lt.mp hy2]))
        · rw [ite_eq_right hyx, ite_eq_left hy.2]; linarith [not_lt.mp hyx]
    · push Not at ht23
      by_cases htx : t < x
      · rw [ex3CondCdf13Branch01_apply, ite_eq_right (not_lt_of_ge ht0),
          ite_eq_right (not_lt_of_ge ht23), ite_eq_left htx]
        have hr_ge : 2 * x ^ 2 / 3 ≤ 3 * t - 2 * x * t - 2 * x + 2 * x ^ 2 := by nlinarith [hx.2]
        have hr_lt : 3 * t - 2 * x * t - 2 * x + 2 * x ^ 2 < x := by nlinarith [hx.2]
        have hr0 : 0 < 3 * t - 2 * x * t - 2 * x + 2 * x ^ 2 :=
          lt_of_lt_of_le (by positivity) hr_ge
        refine setIntegral_Ioc_unit_of_mono_lt ((ex3F1 0 1 x).mono.monotoneOn _) hr0.le
          (hr_lt.trans hx.2)
          (fun _ ↦ by
            rw [ex3F1_apply, ite_eq_left h01, ite_eq_right (not_lt_of_gt hr0),
              ite_eq_right (not_lt_of_ge hr_ge), ite_eq_left hr_lt, div_le_iff₀ h32x]; linarith)
          fun y hy hlt ↦ ?_
        rw [ex3F1_apply, ite_eq_left h01, ite_eq_right (not_lt_of_gt hy.1),
          ite_eq_right (not_lt_of_gt (hr_ge.trans_lt hlt))]
        by_cases hyx : y < x
        · rw [ite_eq_left hyx, lt_div_iff₀ h32x]; linarith
        · rw [ite_eq_right hyx, ite_eq_left hy.2]; exact htx.trans_le (le_of_not_gt hyx)
      · push Not at htx
        by_cases ht1 : t < 1
        · rw [ex3CondCdf13Branch01_apply, ite_eq_right (not_lt_of_ge ht0),
            ite_eq_right (not_lt_of_ge ht23), ite_eq_right (not_lt_of_ge htx), ite_eq_left ht1]
          refine setIntegral_Ioc_unit_of_mono_lt ((ex3F1 0 1 x).mono.monotoneOn _) ht0 ht1
            (fun _ ↦ by
              rw [ex3F1_apply, ite_eq_left h01, ite_eq_right (not_lt_of_ge ht0),
                ite_eq_right (not_lt_of_ge (h23.le.trans htx)), ite_eq_right (not_lt_of_ge htx),
                ite_eq_left ht1])
            fun y hy hlt ↦ by
              rw [ex3F1_apply, ite_eq_left h01, ite_eq_right (not_lt_of_gt hy.1),
                ite_eq_right (not_lt_of_gt (h23.trans (htx.trans_lt hlt))),
                ite_eq_right (not_lt_of_gt (htx.trans_lt hlt)), ite_eq_left hy.2]; exact hlt
        · push Not at ht1
          rw [ex3CondCdf13Branch01_apply, ite_eq_right (not_lt_of_ge ht0),
            ite_eq_right (not_lt_of_ge ht23), ite_eq_right (not_lt_of_ge htx),
            ite_eq_right (not_lt_of_ge ht1)]
          exact setIntegral_Ioc_unit_one fun y _ ↦ ((ex3F1 0 1 x).le_one y).trans ht1

private lemma integral_Ioc_ex3F1_branch11 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    ∫ y in Ioc (0 : ℝ) 1, ({y : ℝ | ex3F1 1 1 x y ≤ t}).indicator (fun _ ↦ (1 : ℝ)) y =
      ex3CondCdf13Branch11 x t := by
  have hx0 : 0 < x := hx.1
  have h29 : 2 * x ^ 2 / 9 < 2 * x ^ 2 / 3 := by nlinarith
  have h23 : 2 * x ^ 2 / 3 < x := by nlinarith [hx.2]
  have h01 : ¬ ((1 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 ∧ x ∈ Ioo (0 : ℝ) 1) := fun h ↦ by cases h.1
  have h11 : (1 : Fin 2) = 1 ∧ (1 : Fin 2) = 1 ∧ x ∈ Ioo (0 : ℝ) 1 := ⟨rfl, rfl, hx⟩
  by_cases ht0 : t < 0
  · rw [ex3CondCdf13Branch11_apply, ite_eq_left ht0]
    refine setIntegral_Ioc_unit_zero fun y hy ↦ ?_
    rw [ex3F1_apply, ite_eq_right h01, ite_eq_left h11, ite_eq_right (not_lt_of_gt hy.1)]
    have hy0 : 0 < y := hy.1
    split_ifs <;> linarith [show (0 : ℝ) < 3 / x * y by positivity,
      show (0 : ℝ) < 3 / (4 * x) * y + x / 2 by positivity]
  · push Not at ht0
    by_cases ht23 : t < 2 * x / 3
    · rw [ex3CondCdf13Branch11_apply, ite_eq_right (not_lt_of_ge ht0), ite_eq_left ht23]
      have hr0 : 0 ≤ (x / 3) * t := mul_nonneg (by positivity) ht0
      have hr1 : (x / 3) * t < 1 := by nlinarith [hx.2]
      refine setIntegral_Ioc_unit_of_mono_lt ((ex3F1 1 1 x).mono.monotoneOn _) hr0 hr1
        (fun _ ↦ by
          rw [ex3F1_apply, ite_eq_right h01, ite_eq_left h11, ite_eq_right (not_lt_of_ge hr0),
            ite_eq_left (by nlinarith [hx.2] : (x / 3) * t < 2 * x ^ 2 / 9)]
          exact (show (3 / x) * ((x / 3) * t) = t by field_simp [hx0.ne']).le)
        fun y hy hlt ↦ ?_
      rw [ex3F1_apply, ite_eq_right h01, ite_eq_left h11, ite_eq_right (not_lt_of_gt hy.1)]
      by_cases hy9 : y < 2 * x ^ 2 / 9
      · rw [ite_eq_left hy9]
        have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 3 / x by positivity)
        have heq : (3 / x) * ((x / 3) * t) = t := by field_simp [hx0.ne']
        linarith
      · rw [ite_eq_right hy9]
        by_cases hy3 : y < 2 * x ^ 2 / 3
        · rw [ite_eq_left hy3]
          have := mul_le_mul_of_nonneg_left (not_lt.mp hy9)
            (show (0 : ℝ) ≤ 3 / (4 * x) by positivity)
          have heq : (3 / (4 * x)) * (2 * x ^ 2 / 9) + x / 2 = 2 * x / 3 := by
            field_simp [hx0.ne']; ring
          linarith
        · rw [ite_eq_right hy3]
          by_cases hyx : y < x
          · rw [ite_eq_left hyx]; linarith
          · rw [ite_eq_right hyx, ite_eq_left hy.2]; linarith [not_lt.mp hyx]
    · push Not at ht23
      by_cases htx : t < x
      · rw [ex3CondCdf13Branch11_apply, ite_eq_right (not_lt_of_ge ht0),
          ite_eq_right (not_lt_of_ge ht23), ite_eq_left htx]
        have hr_ge : 2 * x ^ 2 / 9 ≤ (4 * x / 3) * t - 2 * x ^ 2 / 3 := by nlinarith [hx0]
        have hr_lt : (4 * x / 3) * t - 2 * x ^ 2 / 3 < 2 * x ^ 2 / 3 := by nlinarith [hx0]
        have hr0 : 0 < (4 * x / 3) * t - 2 * x ^ 2 / 3 := lt_of_lt_of_le (by positivity) hr_ge
        refine setIntegral_Ioc_unit_of_mono_lt ((ex3F1 1 1 x).mono.monotoneOn _) hr0.le
          (hr_lt.trans (h23.trans hx.2))
          (fun _ ↦ by
            rw [ex3F1_apply, ite_eq_right h01, ite_eq_left h11, ite_eq_right (not_lt_of_gt hr0),
              ite_eq_right (not_lt_of_ge hr_ge), ite_eq_left hr_lt]
            exact (show (3 / (4 * x)) * ((4 * x / 3) * t - 2 * x ^ 2 / 3) + x / 2 = t by
              field_simp [hx0.ne']; ring).le)
          fun y hy hlt ↦ ?_
        rw [ex3F1_apply, ite_eq_right h01, ite_eq_left h11, ite_eq_right (not_lt_of_gt hy.1),
          ite_eq_right (not_lt_of_gt (hr_ge.trans_lt hlt))]
        by_cases hy3 : y < 2 * x ^ 2 / 3
        · rw [ite_eq_left hy3]
          have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 3 / (4 * x) by positivity)
          have heq : (3 / (4 * x)) * ((4 * x / 3) * t - 2 * x ^ 2 / 3) + x / 2 = t := by
            field_simp [hx0.ne']; ring
          linarith
        · rw [ite_eq_right hy3]
          by_cases hyx : y < x
          · rw [ite_eq_left hyx]; exact htx
          · rw [ite_eq_right hyx, ite_eq_left hy.2]; exact htx.trans_le (le_of_not_gt hyx)
      · push Not at htx
        by_cases ht1 : t < 1
        · rw [ex3CondCdf13Branch11_apply, ite_eq_right (not_lt_of_ge ht0),
            ite_eq_right (not_lt_of_ge ht23), ite_eq_right (not_lt_of_ge htx), ite_eq_left ht1]
          refine setIntegral_Ioc_unit_of_mono_lt ((ex3F1 1 1 x).mono.monotoneOn _) ht0 ht1
            (fun _ ↦ by
              rw [ex3F1_apply, ite_eq_right h01, ite_eq_left h11, ite_eq_right (not_lt_of_ge ht0),
                ite_eq_right (not_lt_of_ge ((h29.trans h23).le.trans htx)),
                ite_eq_right (not_lt_of_ge (h23.le.trans htx)), ite_eq_right (not_lt_of_ge htx),
                ite_eq_left ht1])
            fun y hy hlt ↦ by
              rw [ex3F1_apply, ite_eq_right h01, ite_eq_left h11, ite_eq_right (not_lt_of_gt hy.1),
                ite_eq_right (not_lt_of_gt (h29.trans (h23.trans (htx.trans_lt hlt)))),
                ite_eq_right (not_lt_of_gt (h23.trans (htx.trans_lt hlt))),
                ite_eq_right (not_lt_of_gt (htx.trans_lt hlt)), ite_eq_left hy.2]; exact hlt
        · push Not at ht1
          rw [ex3CondCdf13Branch11_apply, ite_eq_right (not_lt_of_ge ht0),
            ite_eq_right (not_lt_of_ge ht23), ite_eq_right (not_lt_of_ge htx),
            ite_eq_right (not_lt_of_ge ht1)]
          exact setIntegral_Ioc_unit_one fun y _ ↦ ((ex3F1 1 1 x).le_one y).trans ht1

/-- Deterministic conditional CDF integral for `ex3F1` against `𝒰((0, 1])`
(Example 6.3, Eqs. 817–842). -/
theorem integral_Ioc_indicator_ex3F1_le (a b : Fin 2) (x t : ℝ) :
    ∫ y in Ioc (0 : ℝ) 1, ({y : ℝ | ex3F1 a b x y ≤ t}).indicator (fun _ ↦ (1 : ℝ)) y =
      if a = 0 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1 then ex3CondCdf13Branch01 x t
      else if a = 1 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1 then ex3CondCdf13Branch11 x t
      else ex3CondCdf23Branch0 t := by
  by_cases h0 : a = 0 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1
  · rcases h0 with ⟨rfl, rfl, hx⟩
    rw [ite_eq_left ⟨rfl, rfl, hx⟩]; exact integral_Ioc_ex3F1_branch01 hx t
  · rw [ite_eq_right h0]
    by_cases h1 : a = 1 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1
    · rcases h1 with ⟨rfl, rfl, hx⟩
      rw [ite_eq_left ⟨rfl, rfl, hx⟩]; exact integral_Ioc_ex3F1_branch11 hx t
    · rw [ite_eq_right h1]
      have hnot : ¬ (b = 1 ∧ x ∈ Ioo (0 : ℝ) 1) := fun hb ↦ by
        fin_cases a <;> [exact h0 ⟨rfl, hb⟩; exact h1 ⟨rfl, hb⟩]
      simp_rw [ex3F1_eq_ex3FDefault hnot]; exact integral_Ioc_ex3FDefault_le t

private lemma ex3F1_quantile_ex3F2_branch01 {x u : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ex3F1 0 1 x (quantileCdf (ex3F2 1 x) u) = if u ≤ x then (2 / 3 : ℝ) * u else u := by
  have hx0 : 0 < x := hx.1
  have h32x : 3 - 2 * x ≠ 0 := by linarith [hx.2]
  have h23 : 2 * x ^ 2 / 3 < x := by nlinarith [hx.2]
  rw [quantileCdf_ex3F2_branch1 hx hu]
  by_cases hux : u < x
  · rw [ite_eq_left hux, ite_eq_left hux.le, ex3F1_apply, ite_eq_left ⟨rfl, rfl, hx⟩,
      ite_eq_right (not_lt_of_ge (mul_nonneg (by positivity) hu.1.le : 0 ≤ (2 * x / 3) * u)),
      ite_eq_left (by nlinarith : (2 * x / 3) * u < 2 * x ^ 2 / 3)]
    field_simp [hx0.ne']
  · rw [ite_eq_right hux]
    by_cases heq : u = x
    · subst heq
      rw [ite_eq_left rfl, ite_eq_left le_rfl, ex3F1_apply, ite_eq_left ⟨rfl, rfl, hx⟩,
        ite_eq_right (not_lt_of_ge (by positivity : (0 : ℝ) ≤ 2 * u ^ 2 / 3)),
        ite_eq_right (lt_irrefl _), ite_eq_left h23, div_eq_iff h32x]; ring
    · have hxu : x < u := lt_of_le_of_ne (le_of_not_gt hux) (Ne.symm heq)
      rw [ite_eq_right heq, ite_eq_right (not_le_of_gt hxu), ex3F1_apply,
        ite_eq_left ⟨rfl, rfl, hx⟩, ite_eq_right (not_lt_of_gt hu.1),
        ite_eq_right (not_lt_of_gt (h23.trans hxu)), ite_eq_right (not_lt_of_gt hxu),
        ite_eq_left hu.2]

private lemma ex3F1_quantile_ex3F2_branch11 {x u : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ex3F1 1 1 x (quantileCdf (ex3F2 1 x) u) =
      if u < x / 3 then 2 * u else if u ≤ x then (u + x) / 2 else u := by
  have hx0 : 0 < x := hx.1
  have h29 : 2 * x ^ 2 / 9 < 2 * x ^ 2 / 3 := by nlinarith
  have h23 : 2 * x ^ 2 / 3 < x := by nlinarith [hx.2]
  have h01 : ¬ ((1 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 ∧ x ∈ Ioo (0 : ℝ) 1) := fun h ↦ by cases h.1
  rw [quantileCdf_ex3F2_branch1 hx hu]
  by_cases hux : u < x
  · rw [ite_eq_left hux, ex3F1_apply, ite_eq_right h01, ite_eq_left ⟨rfl, rfl, hx⟩,
      ite_eq_right (not_lt_of_ge (mul_nonneg (by positivity) hu.1.le : 0 ≤ (2 * x / 3) * u))]
    by_cases hu3 : u < x / 3
    · rw [ite_eq_left (by nlinarith : (2 * x / 3) * u < 2 * x ^ 2 / 9), ite_eq_left hu3]
      field_simp [hx0.ne']
    · rw [ite_eq_right (by nlinarith [not_lt.mp hu3] : ¬ (2 * x / 3) * u < 2 * x ^ 2 / 9),
        ite_eq_left (by nlinarith : (2 * x / 3) * u < 2 * x ^ 2 / 3),
        ite_eq_right hu3, ite_eq_left hux.le]
      field_simp [hx0.ne']; ring
  · rw [ite_eq_right hux, ite_eq_right (by linarith [not_lt.mp hux, hx.1] : ¬ u < x / 3)]
    by_cases heq : u = x
    · subst heq
      rw [ite_eq_left rfl, ite_eq_left le_rfl, ex3F1_apply, ite_eq_right h01,
        ite_eq_left ⟨rfl, rfl, hx⟩,
        ite_eq_right (not_lt_of_ge (by positivity : (0 : ℝ) ≤ 2 * u ^ 2 / 3)),
        ite_eq_right (not_lt_of_gt h29), ite_eq_right (lt_irrefl _), ite_eq_left h23]; ring
    · have hxu : x < u := lt_of_le_of_ne (le_of_not_gt hux) (Ne.symm heq)
      rw [ite_eq_right heq, ite_eq_right (not_le_of_gt hxu), ex3F1_apply, ite_eq_right h01,
        ite_eq_left ⟨rfl, rfl, hx⟩, ite_eq_right (not_lt_of_gt hu.1),
        ite_eq_right (not_lt_of_gt (h29.trans (h23.trans hxu))),
        ite_eq_right (not_lt_of_gt (h23.trans hxu)), ite_eq_right (not_lt_of_gt hxu),
        ite_eq_left hu.2]

private lemma mono_ex3F1_quantile_ex3F2 (a b : Fin 2) (x : ℝ) :
    MonotoneOn (fun u ↦ ex3F1 a b x (quantileCdf (ex3F2 b x) u)) (Ioo (0 : ℝ) 1) :=
  fun _ hu _ hv huv ↦ (ex3F1 a b x).mono (monotoneOn_quantileCdf (ex3F2 b x) hu hv huv)

private lemma integral_Ioc_ex3F1_quantile_branch01 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    ∫ u in Ioc (0 : ℝ) 1,
        ({u : ℝ | ex3F1 0 1 x (quantileCdf (ex3F2 1 x) u) ≤ t}).indicator (fun _ ↦ (1 : ℝ)) u =
      ex3CondCdf12Branch01 x t := by
  have hm := mono_ex3F1_quantile_ex3F2 0 1 x
  by_cases ht0 : t < 0
  · rw [ex3CondCdf12Branch01_apply, ite_eq_left ht0]
    refine setIntegral_Ioc_unit_zero fun u hu ↦ ?_
    rw [ex3F1_quantile_ex3F2_branch01 hx hu]; split_ifs <;> linarith [hu.1]
  · push Not at ht0
    by_cases ht23 : t < 2 * x / 3
    · rw [ex3CondCdf12Branch01_apply, ite_eq_right (not_lt_of_ge ht0), ite_eq_left ht23]
      have hr0 : 0 ≤ (3 / 2 : ℝ) * t := mul_nonneg (by norm_num) ht0
      have hr1 : (3 / 2 : ℝ) * t < x := by linarith
      refine setIntegral_Ioc_unit_of_mono_lt hm hr0 (hr1.trans hx.2)
        (fun h0 ↦ by
          rw [ex3F1_quantile_ex3F2_branch01 hx ⟨h0, hr1.trans hx.2⟩, ite_eq_left hr1.le]
          linarith)
        fun u hu hlt ↦ by rw [ex3F1_quantile_ex3F2_branch01 hx hu]; split_ifs <;> linarith [hx.1]
    · push Not at ht23
      by_cases htx : t < x
      · rw [ex3CondCdf12Branch01_apply, ite_eq_right (not_lt_of_ge ht0),
          ite_eq_right (not_lt_of_ge ht23), ite_eq_left htx]
        refine setIntegral_Ioc_unit_of_mono_lt hm hx.1.le hx.2
          (fun _ ↦ by rw [ex3F1_quantile_ex3F2_branch01 hx hx, ite_eq_left le_rfl]; linarith)
          fun u hu hlt ↦ by
            rw [ex3F1_quantile_ex3F2_branch01 hx hu, ite_eq_right (not_le_of_gt hlt)]; linarith
      · push Not at htx
        by_cases ht1 : t < 1
        · rw [ex3CondCdf12Branch01_apply, ite_eq_right (not_lt_of_ge ht0),
            ite_eq_right (not_lt_of_ge ht23), ite_eq_right (not_lt_of_ge htx), ite_eq_left ht1]
          refine setIntegral_Ioc_unit_of_mono_lt hm ht0 ht1
            (fun h0 ↦ by rw [ex3F1_quantile_ex3F2_branch01 hx ⟨h0, ht1⟩]; split_ifs <;> linarith)
            fun u hu hlt ↦ by
              rw [ex3F1_quantile_ex3F2_branch01 hx hu, ite_eq_right (by linarith)]; exact hlt
        · push Not at ht1
          rw [ex3CondCdf12Branch01_apply, ite_eq_right (not_lt_of_ge ht0),
            ite_eq_right (not_lt_of_ge ht23), ite_eq_right (not_lt_of_ge htx),
            ite_eq_right (not_lt_of_ge ht1)]
          exact setIntegral_Ioc_unit_one fun u _ ↦ ((ex3F1 0 1 x).le_one _).trans ht1

private lemma integral_Ioc_ex3F1_quantile_branch11 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    ∫ u in Ioc (0 : ℝ) 1,
        ({u : ℝ | ex3F1 1 1 x (quantileCdf (ex3F2 1 x) u) ≤ t}).indicator (fun _ ↦ (1 : ℝ)) u =
      ex3CondCdf12Branch11 x t := by
  have hm := mono_ex3F1_quantile_ex3F2 1 1 x
  by_cases ht0 : t < 0
  · rw [ex3CondCdf12Branch11_apply, ite_eq_left ht0]
    refine setIntegral_Ioc_unit_zero fun u hu ↦ ?_
    rw [ex3F1_quantile_ex3F2_branch11 hx hu]; split_ifs <;> linarith [hu.1, hx.1]
  · push Not at ht0
    by_cases ht23 : t < 2 * x / 3
    · rw [ex3CondCdf12Branch11_apply, ite_eq_right (not_lt_of_ge ht0), ite_eq_left ht23]
      have hr0 : 0 ≤ (1 / 2 : ℝ) * t := mul_nonneg (by norm_num) ht0
      have hr1 : (1 / 2 : ℝ) * t < x / 3 := by linarith
      refine setIntegral_Ioc_unit_of_mono_lt hm hr0 (hr1.trans (by linarith [hx.2]))
        (fun h0 ↦ by
          rw [ex3F1_quantile_ex3F2_branch11 hx ⟨h0, hr1.trans (by linarith [hx.2])⟩,
            ite_eq_left hr1]; linarith)
        fun u hu hlt ↦ by rw [ex3F1_quantile_ex3F2_branch11 hx hu]; split_ifs <;> linarith [hx.1]
    · push Not at ht23
      by_cases htx : t < x
      · rw [ex3CondCdf12Branch11_apply, ite_eq_right (not_lt_of_ge ht0),
          ite_eq_right (not_lt_of_ge ht23), ite_eq_left htx]
        have hr_ge : x / 3 ≤ 2 * t - x := by linarith
        have hr_lt : 2 * t - x < x := by linarith
        have hr0 : 0 < 2 * t - x := by linarith [hx.1]
        refine setIntegral_Ioc_unit_of_mono_lt hm hr0.le (hr_lt.trans hx.2)
          (fun _ ↦ by
            rw [ex3F1_quantile_ex3F2_branch11 hx ⟨hr0, hr_lt.trans hx.2⟩,
              ite_eq_right (not_lt_of_ge hr_ge), ite_eq_left hr_lt.le]; linarith)
          fun u hu hlt ↦ by
            rw [ex3F1_quantile_ex3F2_branch11 hx hu,
              ite_eq_right (not_lt_of_gt (hr_ge.trans_lt hlt))]
            split_ifs <;> linarith
      · push Not at htx
        by_cases ht1 : t < 1
        · rw [ex3CondCdf12Branch11_apply, ite_eq_right (not_lt_of_ge ht0),
            ite_eq_right (not_lt_of_ge ht23), ite_eq_right (not_lt_of_ge htx), ite_eq_left ht1]
          refine setIntegral_Ioc_unit_of_mono_lt hm ht0 ht1
            (fun h0 ↦ by rw [ex3F1_quantile_ex3F2_branch11 hx ⟨h0, ht1⟩]; split_ifs <;> linarith)
            fun u hu hlt ↦ by
              rw [ex3F1_quantile_ex3F2_branch11 hx hu, ite_eq_right (by linarith),
                ite_eq_right (by linarith)]; exact hlt
        · push Not at ht1
          rw [ex3CondCdf12Branch11_apply, ite_eq_right (not_lt_of_ge ht0),
            ite_eq_right (not_lt_of_ge ht23), ite_eq_right (not_lt_of_ge htx),
            ite_eq_right (not_lt_of_ge ht1)]
          exact setIntegral_Ioc_unit_one fun u _ ↦ ((ex3F1 1 1 x).le_one _).trans ht1

/-- Deterministic conditional CDF integral for `ex3F1 (quantileCdf ex3F2 u)` against `𝒰((0, 1])`
(Example 6.3, Eqs. 777–802). -/
theorem integral_Ioc_indicator_ex3F1_quantile_ex3F2_le (a b : Fin 2) (x t : ℝ) :
    ∫ u in Ioc (0 : ℝ) 1,
        ({u : ℝ | ex3F1 a b x (quantileCdf (ex3F2 b x) u) ≤ t}).indicator (fun _ ↦ (1 : ℝ)) u =
      if a = 0 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1 then ex3CondCdf12Branch01 x t
      else if a = 1 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1 then ex3CondCdf12Branch11 x t
      else if t < 0 then 0 else if t < 1 then t else 1 := by
  by_cases h0 : a = 0 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1
  · rcases h0 with ⟨rfl, rfl, hx⟩
    rw [ite_eq_left ⟨rfl, rfl, hx⟩]; exact integral_Ioc_ex3F1_quantile_branch01 hx t
  · rw [ite_eq_right h0]
    by_cases h1 : a = 1 ∧ b = 1 ∧ x ∈ Ioo (0 : ℝ) 1
    · rcases h1 with ⟨rfl, rfl, hx⟩
      rw [ite_eq_left ⟨rfl, rfl, hx⟩]; exact integral_Ioc_ex3F1_quantile_branch11 hx t
    · rw [ite_eq_right h1]
      have hnot : ¬ (b = 1 ∧ x ∈ Ioo (0 : ℝ) 1) := fun hb ↦ by
        fin_cases a <;> [exact h0 ⟨rfl, hb⟩; exact h1 ⟨rfl, hb⟩]
      have heq_fn : ∀ u ∈ Ioo (0 : ℝ) 1,
          ex3F1 a b x (quantileCdf (ex3F2 b x) u) = u := fun u hu ↦ by
        rw [ex3F1_eq_ex3FDefault hnot, ex3F2_eq_ex3FDefault hnot, ex3FDefault_quantileCdf hu]
      by_cases ht0 : t < 0
      · rw [ite_eq_left ht0]
        exact setIntegral_Ioc_unit_zero fun u hu ↦ by rw [heq_fn u hu]; exact ht0.trans hu.1
      · push Not at ht0
        by_cases ht1 : t < 1
        · rw [ite_eq_right (not_lt_of_ge ht0), ite_eq_left ht1]
          refine setIntegral_Ioc_unit_of_iff_le ht0 ht1.le fun u hu ↦ ?_
          rw [Set.mem_ofPred_eq, heq_fn u hu]
        · push Not at ht1
          rw [ite_eq_right (not_lt_of_ge ht0), ite_eq_right (not_lt_of_ge ht1)]
          exact setIntegral_Ioc_unit_one fun u hu ↦ by
            rw [heq_fn u hu]; exact hu.2.le.trans ht1

end Papers.arxiv_2606_31621
