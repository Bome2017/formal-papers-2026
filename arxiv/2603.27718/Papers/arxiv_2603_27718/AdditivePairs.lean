module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27718.Defs
import Papers.arxiv_2603_27718.PairMeasures

/-!
# Additive Exponential Matched-Pair Model

This module formalizes the additive exponential matched-pair model (Section 6.1,
`exampleAdditiveRate`, `conditionalDist`, `inducedRepl20261115.tex`, lines 525–533) from
H. S. Battey and N. Reid, *Induced replication and the assessment of models*
(`arXiv:2603.27718v3`), under standard Lean axioms: the joint law
`pairLaw_additiveExpPairDensity`, sufficiency factorization (`additiveExp_condDensity_eq`,
`additiveExpCondPDF`), cumulative distribution properties (`additiveExpCondCDF_eq_integral`,
`continuous_additiveExpCondCDF`, `monotone_and_bijOn_additiveExpCondCDF`,
`strictMono_param_additiveExpCondCDF`), and bounded change-of-variables
(`additiveExp_integral_stat_change_bdd`).
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

/-! ### Additive exponential matched pairs (`exampleAdditiveRate`, `conditionalDist`) -/

/-- `pairLaw (additiveExpPairDensity γ Δ_star)` coincides with `additiveExpPairMeasure γ Δ_star`. -/
theorem pairLaw_additiveExpPairDensity {γ Δ_star : ℝ} (hγ : 0 < γ) (hγΔ : 0 < γ + Δ_star) :
    pairLaw (additiveExpPairDensity γ Δ_star) = additiveExpPairMeasure γ Δ_star := by
  rw [additiveExpPairDensity_def, additiveExpPairMeasure_def]
  exact pairLaw_prod_gamma zero_lt_one hγΔ zero_lt_one hγ

/-- `additiveExpPairDensity γ Δ_star` (`0 < γ`, `0 < γ + Δ_star`) is a density on `(0, ∞)²`. -/
theorem isSupportedJointDensity_additiveExpPairDensity {γ Δ_star : ℝ} (hγ : 0 < γ)
    (hγΔ : 0 < γ + Δ_star) :
    IsSupportedJointDensity (Ioi 0 ×ˢ Ioi 0) (additiveExpPairDensity γ Δ_star) := by
  rw [additiveExpPairDensity_def]
  exact isSupportedJointDensity_prod_gamma zero_lt_one hγΔ zero_lt_one hγ

/-- Conditional density of `Y₁` given `Y₁ + Y₀ = s > 0` in the additive exponential model. -/
noncomputable def additiveExpCondPDF (Δ s y : ℝ) : ℝ :=
  if y ∈ Ioo 0 s then
    if Δ = 0 then s⁻¹ else Δ * Real.exp (-Δ * y) / (1 - Real.exp (-Δ * s))
  else 0

theorem additiveExpCondPDF_def (Δ s : ℝ) :
    additiveExpCondPDF Δ s = fun y ↦
      if y ∈ Ioo 0 s then
        if Δ = 0 then s⁻¹ else Δ * Real.exp (-Δ * y) / (1 - Real.exp (-Δ * s))
      else 0 := by rfl

@[simp] theorem additiveExpCondPDF_apply (Δ s y : ℝ) :
    additiveExpCondPDF Δ s y =
      if y ∈ Ioo 0 s then
        if Δ = 0 then s⁻¹ else Δ * Real.exp (-Δ * y) / (1 - Real.exp (-Δ * s))
      else 0 := by rfl

/-- Interior formula `(1 - exp (-Δ y)) / (1 - exp (-Δ s))` for `additiveExpCondCDF Δ s y`. -/
theorem additiveExpCondCDF_of_ne_zero {Δ s y : ℝ} (hΔ : Δ ≠ 0) (hy : y ∈ Ioo 0 s) :
    additiveExpCondCDF Δ s y = (1 - Real.exp (-Δ * y)) / (1 - Real.exp (-Δ * s)) := by
  rw [additiveExpCondCDF_def]; simp [not_le.mpr hy.1, not_le.mpr hy.2, hΔ]

/-- Derivative of `x ↦ exp (a * x)` at `w`. -/
private theorem hasDerivAt_exp_const_mul (a w : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (a * x)) (a * Real.exp (a * w)) w := by
  have h : HasDerivAt (fun x : ℝ ↦ a * x) a w := by simpa using (hasDerivAt_id w).const_mul a
  simpa [mul_comm] using h.exp

/-- Positivity of `(1 - exp (-Δ * s)) / Δ` for `Δ ≠ 0` and `0 < s`. -/
private theorem one_sub_exp_neg_mul_div_pos {Δ s : ℝ} (hΔ : Δ ≠ 0) (hs : 0 < s) :
    0 < (1 - Real.exp (-Δ * s)) / Δ := by
  rcases lt_or_gt_of_ne hΔ with hlt | hgt
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith))) hlt
  · exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) hgt

/-- Nonvanishing of `1 - exp (-Δ * s)` for `Δ ≠ 0` and `0 < s`. -/
private theorem one_sub_exp_neg_mul_ne_zero {Δ s : ℝ} (hΔ : Δ ≠ 0) (hs : 0 < s) :
    1 - Real.exp (-Δ * s) ≠ 0 := fun h0 ↦ by
  have hq := one_sub_exp_neg_mul_div_pos hΔ hs
  have h0' : 1 - Real.exp (-(Δ * s)) = 0 := by simpa [neg_mul] using h0
  rw [neg_mul, h0', zero_div] at hq; exact lt_irrefl 0 hq

/-- Sufficiency factorization of `additiveExpPairDensity γ Δ_star` with respect to `pairSumStat`. -/
theorem additiveExp_condDensity_eq {γ Δ_star s : ℝ} (hγ : 0 < γ) (hγΔ : 0 < γ + Δ_star)
    (hs : 0 < s) :
    0 < (∫ w in Ioo 0 s, additiveExpPairDensity γ Δ_star (w, s - w) * |(-1 : ℝ)|) ∧
      ∀ y₁ ∈ Ioo 0 s,
        (additiveExpPairDensity γ Δ_star (y₁, s - y₁) * |(-1 : ℝ)|) /
          (∫ w in Ioo 0 s, additiveExpPairDensity γ Δ_star (w, s - w) * |(-1 : ℝ)|) =
          additiveExpCondPDF Δ_star s y₁ := by
  simp only [abs_neg, abs_one, mul_one]
  have hval : ∀ w ∈ Ioo 0 s, additiveExpPairDensity γ Δ_star (w, s - w) =
      γ * (γ + Δ_star) * Real.exp (-γ * s) * Real.exp (-Δ_star * w) := by
    intro w hw; have hw₀ : 0 < s - w := sub_pos.mpr hw.2
    rw [additiveExpPairDensity_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hw.1, hw₀⟩).elim]
    simp only [exponentialPDFReal, gammaPDFReal, hw.1.le, hw₀.le, ↓reduceIte, Real.rpow_one,
      Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
    calc (γ + Δ_star) * Real.exp (-((γ + Δ_star) * w)) * (γ * Real.exp (-(γ * (s - w))))
        = γ * (γ + Δ_star) * (Real.exp (-((γ + Δ_star) * w)) * Real.exp (-(γ * (s - w)))) := by
          ring
      _ = γ * (γ + Δ_star) * Real.exp (-γ * s) * Real.exp (-Δ_star * w) := by
          rw [← Real.exp_add, show -((γ + Δ_star) * w) + -(γ * (s - w)) = -γ * s + -Δ_star * w by
            ring, Real.exp_add]; ring
  set c := γ * (γ + Δ_star) * Real.exp (-γ * s); have hc : 0 < c := by positivity
  by_cases hΔ : Δ_star = 0
  · subst hΔ
    have hint : (∫ w in Ioo 0 s, additiveExpPairDensity γ 0 (w, s - w)) = c * s := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ by simpa using hval w hw,
        setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hs.le,
        smul_eq_mul, mul_comm]
    rw [hint]; refine ⟨mul_pos hc hs, fun y₁ hy₁ ↦ ?_⟩
    rw [hval y₁ hy₁, additiveExpCondPDF_apply, ite_eq_left_iff.mpr fun h ↦ (h hy₁).elim]
    simp only [↓reduceIte, neg_zero, zero_mul, Real.exp_zero, mul_one]; field_simp [hc.ne', hs.ne']
  · have hint_exp : ∫ w in Ioo 0 s, Real.exp (-Δ_star * w) =
        (1 - Real.exp (-Δ_star * s)) / Δ_star := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun w ↦ -Real.exp (-Δ_star * w) / Δ_star)
          (fun w _ ↦ by
            convert (hasDerivAt_exp_const_mul (-Δ_star) w).neg.div_const Δ_star using 1
            field_simp [hΔ])
          (Continuous.intervalIntegrable (by fun_prop) 0 s)]; simp; ring
    rw [show (∫ w in Ioo 0 s, additiveExpPairDensity γ Δ_star (w, s - w)) =
        c * ((1 - Real.exp (-Δ_star * s)) / Δ_star) by
      rw [setIntegral_congr_fun measurableSet_Ioo hval, integral_const_mul, hint_exp]]
    refine ⟨mul_pos hc (one_sub_exp_neg_mul_div_pos hΔ hs), fun y₁ hy₁ ↦ ?_⟩
    rw [hval y₁ hy₁, additiveExpCondPDF_apply, ite_eq_left_iff.mpr fun h ↦ (h hy₁).elim,
      ite_eq_right_iff.mpr fun h ↦ (hΔ h).elim]
    field_simp [hc.ne', hΔ, one_sub_exp_neg_mul_ne_zero hΔ hs]

/-- Exact integral of `additiveExpCondPDF Δ s` over `(0, b)` for `0 ≤ b ≤ s`. -/
theorem integral_Ioo_additiveExpCondPDF (Δ : ℝ) {s b : ℝ} (hb0 : 0 ≤ b) (hbs : b ≤ s) :
    ∫ w in Ioo 0 b, additiveExpCondPDF Δ s w =
      if Δ = 0 then b / s else (1 - Real.exp (-Δ * b)) / (1 - Real.exp (-Δ * s)) := by
  have heq : EqOn (additiveExpCondPDF Δ s)
      (fun w ↦ if Δ = 0 then s⁻¹ else Δ * Real.exp (-Δ * w) / (1 - Real.exp (-Δ * s)))
      (Ioo 0 b) := fun w hw ↦ by
    rw [additiveExpCondPDF_apply,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨hw.1, lt_of_lt_of_le hw.2 hbs⟩).elim]
  rw [setIntegral_congr_fun measurableSet_Ioo heq, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hb0]
  by_cases hΔ : Δ = 0
  · simp [hΔ, div_eq_mul_inv]
  · simp only [hΔ, ↓reduceIte]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w ↦ (1 - Real.exp (-Δ * w)) / (1 - Real.exp (-Δ * s)))
      (fun w _ ↦ by
        convert ((hasDerivAt_const w (1 : ℝ)).sub
          (hasDerivAt_exp_const_mul (-Δ) w)).div_const (1 - Real.exp (-Δ * s)) using 1
        ring)
      (Continuous.intervalIntegrable (by fun_prop) 0 b)]
    simp

/-- `additiveExpCondCDF Δ s` equals the cumulative integral of `additiveExpCondPDF Δ s` (`0 < s`).
-/
theorem additiveExpCondCDF_eq_integral (Δ : ℝ) {s : ℝ} (hs : 0 < s) (y₁ : ℝ) :
    additiveExpCondCDF Δ s y₁ = ∫ w in Iic y₁, additiveExpCondPDF Δ s w := by
  rw [additiveExpCondCDF_def]
  by_cases hy0 : y₁ ≤ 0
  · simp only [hy0, ↓reduceIte]; symm
    exact setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ by
      rw [additiveExpCondPDF_apply,
        ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (le_trans hw hy0) h.1).elim]
  · simp only [hy0, ↓reduceIte]; push Not at hy0
    by_cases hsy : s ≤ y₁
    · simp only [hsy, ↓reduceIte]
      have hsub : ∫ w in Iic y₁, additiveExpCondPDF Δ s w =
          ∫ w in Ioo 0 s, additiveExpCondPDF Δ s w := by
        rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioo]
        congr 1 with w
        by_cases hw : w ∈ Ioo 0 s
        · simp [additiveExpCondPDF_apply, hw, le_trans hw.2.le hsy]
        · simp [additiveExpCondPDF_apply, hw]
      rw [hsub, integral_Ioo_additiveExpCondPDF Δ hs.le le_rfl]
      split_ifs with hΔ
      · exact (div_self hs.ne').symm
      · exact (div_self (one_sub_exp_neg_mul_ne_zero hΔ hs)).symm
    · simp only [hsy, ↓reduceIte]; push Not at hsy
      have hsub : ∫ w in Iic y₁, additiveExpCondPDF Δ s w =
          ∫ w in Ioc 0 y₁, additiveExpCondPDF Δ s w := by
        rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
        congr 1 with w; by_cases hw : w ∈ Ioo 0 s
        · by_cases hwy : w ≤ y₁ <;> simp [hw, hw.1, hwy]
        · simp [additiveExpCondPDF_apply, hw,
            show w ∉ Ioc 0 y₁ from fun hm ↦ hw ⟨hm.1, lt_of_le_of_lt hm.2 hsy⟩]
      rw [hsub, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
        integral_Ioo_additiveExpCondPDF Δ hy0.le hsy.le]

/-- Continuity of `y ↦ additiveExpCondCDF Δ s y` for `0 < s`. -/
theorem continuous_additiveExpCondCDF (Δ : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (additiveExpCondCDF Δ s) := by
  let g : ℝ → ℝ := fun y ↦
    if Δ = 0 then y / s else (1 - Real.exp (-Δ * y)) / (1 - Real.exp (-Δ * s))
  have hg_cont : Continuous g := by dsimp [g]; split_ifs <;> fun_prop
  have hg_s : g s = 1 := by
    dsimp [g]; split_ifs with hΔ
    exacts [div_self hs.ne', div_self (one_sub_exp_neg_mul_ne_zero hΔ hs)]
  have hinner : Continuous (fun y ↦ if s ≤ y then (1 : ℝ) else g y) :=
    continuous_if_le continuous_const continuous_id continuousOn_const hg_cont.continuousOn
      fun y hy ↦ by subst hy; exact hg_s.symm
  rw [show additiveExpCondCDF Δ s = fun y ↦ if y ≤ 0 then (0 : ℝ) else if s ≤ y then 1 else g y by
    ext y; rw [additiveExpCondCDF_def]]
  exact continuous_if_le continuous_id continuous_const continuousOn_const hinner.continuousOn
    fun y hy ↦ by subst hy; simp [not_le.mpr hs, g]

private theorem strictMonoOn_additiveExpCondCDF (Δ : ℝ) {s : ℝ} (hs : 0 < s) :
    StrictMonoOn (additiveExpCondCDF Δ s) (Icc 0 s) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 s)
    (continuous_additiveExpCondCDF Δ hs).continuousOn fun y hy ↦ ?_
  rw [interior_Icc] at hy
  have hderiv : HasDerivAt (additiveExpCondCDF Δ s) (additiveExpCondPDF Δ s y) y := by
    have heq : (fun w ↦ if Δ = 0 then w / s
        else (1 - Real.exp (-Δ * w)) / (1 - Real.exp (-Δ * s))) =ᶠ[𝓝 y]
        additiveExpCondCDF Δ s := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with w hw
      rw [additiveExpCondCDF_def]; simp [not_le.mpr hw.1, not_le.mpr hw.2]
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq.symm
    by_cases hΔ : Δ = 0
    · simp only [hΔ, ↓reduceIte, additiveExpCondPDF_apply, hy]
      simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const s
    · simp only [hΔ, ↓reduceIte, additiveExpCondPDF_apply, hy]
      convert ((hasDerivAt_const y (1 : ℝ)).sub
        (hasDerivAt_exp_const_mul (-Δ) y)).div_const (1 - Real.exp (-Δ * s)) using 1; ring
  rw [hderiv.deriv, additiveExpCondPDF_apply, ite_eq_left_iff.mpr fun h ↦ (h hy).elim]
  split_ifs with hΔ
  · positivity
  · rw [mul_div_right_comm]
    exact mul_pos (by simpa [inv_div] using inv_pos.mpr (one_sub_exp_neg_mul_div_pos hΔ hs))
      (Real.exp_pos _)

/-- Monotonicity, `(0, 1)` preimage, and `(0, s) → (0, 1)` bijectivity of `additiveExpCondCDF Δ s`.
-/
theorem monotone_and_bijOn_additiveExpCondCDF (Δ : ℝ) {s : ℝ} (hs : 0 < s) :
    Monotone (additiveExpCondCDF Δ s) ∧
      additiveExpCondCDF Δ s ⁻¹' Ioo 0 1 = Ioo 0 s ∧
      BijOn (additiveExpCondCDF Δ s) (Ioo 0 s) (Ioo 0 1) := by
  have hsm := strictMonoOn_additiveExpCondCDF Δ hs
  have h0 : additiveExpCondCDF Δ s 0 = 0 := by rw [additiveExpCondCDF_def]; simp
  have hs1 : additiveExpCondCDF Δ s s = 1 := by rw [additiveExpCondCDF_def]; simp [not_le.mpr hs]
  have hclamp : ∀ y, additiveExpCondCDF Δ s y = additiveExpCondCDF Δ s (max 0 (min s y)) := by
    intro y; by_cases hy0 : y ≤ 0
    · rw [min_eq_right (le_trans hy0 hs.le), max_eq_left hy0, h0, additiveExpCondCDF_def]
      simp [hy0]
    · by_cases hsy : s ≤ y
      · rw [min_eq_left hsy, max_eq_right hs.le, hs1, additiveExpCondCDF_def]; simp [hy0, hsy]
      · rw [min_eq_right (not_le.mp hsy).le, max_eq_right (not_le.mp hy0).le]
  have hmono : Monotone (additiveExpCondCDF Δ s) := fun a b hab ↦ by
    rw [hclamp a, hclamp b]
    exact hsm.monotoneOn ⟨le_max_left _ _, max_le hs.le (min_le_left _ _)⟩
      ⟨le_max_left _ _, max_le hs.le (min_le_left _ _)⟩ (max_le_max_left 0 (min_le_min_left s hab))
  have hpre : additiveExpCondCDF Δ s ⁻¹' Ioo 0 1 = Ioo 0 s := by
    ext y; simp only [mem_preimage, mem_Ioo]; constructor
    · intro hm; refine ⟨not_le.mp fun hy0 ↦ ?_, not_le.mp fun hsy ↦ ?_⟩
      · rw [additiveExpCondCDF_def, ite_eq_left_iff.mpr fun h ↦ (h hy0).elim] at hm
        exact lt_irrefl 0 hm.1
      · rw [additiveExpCondCDF_def,
          ite_eq_right_iff.mpr fun h ↦ (not_le.mpr (lt_of_lt_of_le hs hsy) h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hsy).elim] at hm
        exact lt_irrefl 1 hm.2
    · exact fun hy ↦ ⟨h0 ▸ hsm ⟨le_rfl, hs.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1,
        hs1 ▸ hsm ⟨hy.1.le, hy.2.le⟩ ⟨hs.le, le_rfl⟩ hy.2⟩
  refine ⟨hmono, hpre,
    ⟨fun y hy ↦ by rwa [← mem_preimage, hpre], (hsm.mono Ioo_subset_Icc_self).injOn, ?_⟩⟩
  simpa [SurjOn, h0, hs1] using
    intermediate_value_Ioo hs.le (continuous_additiveExpCondCDF Δ hs).continuousOn

/-- Strict monotonicity of `Δ ↦ additiveExpCondCDF Δ s y₁` for `0 < s` and `y₁ ∈ (0, s)`. -/
theorem strictMono_param_additiveExpCondCDF {s y₁ : ℝ} (hs : 0 < s) (hy₁ : y₁ ∈ Ioo 0 s) :
    StrictMono (fun Δ ↦ additiveExpCondCDF Δ s y₁) := by
  intro Δ₁ Δ₂ hlt
  let k : ℝ → ℝ := fun Δ ↦ if Δ = 0 then s⁻¹ else Δ / (1 - Real.exp (-Δ * s))
  have hk_pos : ∀ Δ, 0 < k Δ := fun Δ ↦ by
    dsimp [k]; split_ifs with hΔ
    · exact inv_pos.mpr hs
    · simpa [inv_div] using inv_pos.mpr (one_sub_exp_neg_mul_div_pos hΔ hs)
  have hpdf : ∀ Δ, ∀ w ∈ Ioo 0 s, additiveExpCondPDF Δ s w = k Δ * Real.exp (-Δ * w) := by
    intro Δ w hw; dsimp [k]; rw [additiveExpCondPDF_apply, ite_eq_left_iff.mpr fun h ↦ (h hw).elim]
    split_ifs with hΔ; · subst hΔ; simp
    · ring
  have hint : ∀ Δ, IntegrableOn (additiveExpCondPDF Δ s) (Ioo 0 s) volume := fun Δ ↦
    ((Continuous.integrableOn_Icc (f := fun w ↦ k Δ * Real.exp (-Δ * w)) (by fun_prop)).mono_set
      Ioo_subset_Icc_self).congr_fun (fun w hw ↦ (hpdf Δ w hw).symm) measurableSet_Ioo
  have hlow : ∀ Δ, ∀ z ∈ Ioo 0 s,
      additiveExpCondCDF Δ s z = ∫ w in Ioo 0 z, additiveExpCondPDF Δ s w := fun Δ z hz ↦ by
    rw [integral_Ioo_additiveExpCondPDF Δ hz.1.le hz.2.le, additiveExpCondCDF_def]
    simp [not_le.mpr hz.1, not_le.mpr hz.2]
  have hhigh : ∀ Δ, ∀ z ∈ Ioo 0 s,
      1 - additiveExpCondCDF Δ s z = ∫ w in Ioo z s, additiveExpCondPDF Δ s w := by
    intro Δ z hz
    have hunion : Ioc 0 z ∪ Ioo z s = Ioo 0 s := Ioc_union_Ioo_eq_Ioo hz.1.le hz.2
    have hdisj : Disjoint (Ioc 0 z) (Ioo z s) :=
      disjoint_left.mpr fun w hw1 hw2 ↦ not_lt_of_ge hw1.2 hw2.1
    have htot : ∫ w in Ioo 0 s, additiveExpCondPDF Δ s w = 1 := by
      rw [integral_Ioo_additiveExpCondPDF Δ hs.le le_rfl]
      split_ifs with hΔ
      exacts [div_self hs.ne', div_self (one_sub_exp_neg_mul_ne_zero hΔ hs)]
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioo
      ((hint Δ).mono_set (hunion ▸ subset_union_left))
      ((hint Δ).mono_set (hunion ▸ subset_union_right)),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, ← hlow Δ z hz] at htot
    linarith
  let r := k Δ₂ / k Δ₁ * Real.exp (-(Δ₂ - Δ₁) * y₁)
  have hr_pos : 0 < r := mul_pos (div_pos (hk_pos Δ₂) (hk_pos Δ₁)) (Real.exp_pos _)
  have hF_le : r * additiveExpCondCDF Δ₁ s y₁ ≤ additiveExpCondCDF Δ₂ s y₁ := by
    rw [hlow Δ₁ y₁ hy₁, hlow Δ₂ y₁ hy₁, ← integral_const_mul]
    refine setIntegral_mono_on (((hint Δ₁).mono_set (Ioo_subset_Ioo_right hy₁.2.le)).const_mul r)
      ((hint Δ₂).mono_set (Ioo_subset_Ioo_right hy₁.2.le)) measurableSet_Ioo fun w hw ↦ ?_
    rw [hpdf Δ₁ w ⟨hw.1, lt_trans hw.2 hy₁.2⟩, hpdf Δ₂ w ⟨hw.1, lt_trans hw.2 hy₁.2⟩]
    have hexp : Real.exp (-(Δ₂ - Δ₁) * y₁) * Real.exp (-Δ₁ * w) ≤ Real.exp (-Δ₂ * w) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hw.2])
    calc r * (k Δ₁ * Real.exp (-Δ₁ * w))
        = k Δ₂ * (Real.exp (-(Δ₂ - Δ₁) * y₁) * Real.exp (-Δ₁ * w)) := by
          dsimp [r]; field_simp [(hk_pos Δ₁).ne']
      _ ≤ k Δ₂ * Real.exp (-Δ₂ * w) := mul_le_mul_of_nonneg_left hexp (hk_pos Δ₂).le
  let m := (y₁ + s) / 2
  have hm_mem : m ∈ Ioo y₁ s := ⟨by dsimp [m]; linarith [hy₁.2], by dsimp [m]; linarith [hy₁.2]⟩
  let q := Real.exp (-(Δ₂ - Δ₁) * (m - y₁))
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hm_mem.1])
  have hunion2 : Ioc y₁ m ∪ Ioo m s = Ioo y₁ s := Ioc_union_Ioo_eq_Ioo hm_mem.1.le hm_mem.2
  have hdisj2 : Disjoint (Ioc y₁ m) (Ioo m s) :=
    disjoint_left.mpr fun w hw1 hw2 ↦ not_lt_of_ge hw1.2 hw2.1
  have hsub_L : Ioc y₁ m ⊆ Ioo 0 s :=
    (hunion2 ▸ subset_union_left).trans (Ioo_subset_Ioo_left hy₁.1.le)
  have hsub_R : Ioo m s ⊆ Ioo 0 s :=
    (hunion2 ▸ subset_union_right).trans (Ioo_subset_Ioo_left hy₁.1.le)
  have hle_L : ∫ w in Ioc y₁ m, additiveExpCondPDF Δ₂ s w ≤
      r * ∫ w in Ioc y₁ m, additiveExpCondPDF Δ₁ s w := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hint Δ₂).mono_set hsub_L) (((hint Δ₁).mono_set hsub_L).const_mul r)
      measurableSet_Ioc fun w hw ↦ ?_
    rw [hpdf Δ₁ w (hsub_L hw), hpdf Δ₂ w (hsub_L hw)]
    have hexp : Real.exp (-Δ₂ * w) ≤ Real.exp (-(Δ₂ - Δ₁) * y₁) * Real.exp (-Δ₁ * w) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hw.1])
    calc k Δ₂ * Real.exp (-Δ₂ * w)
        ≤ k Δ₂ * (Real.exp (-(Δ₂ - Δ₁) * y₁) * Real.exp (-Δ₁ * w)) :=
          mul_le_mul_of_nonneg_left hexp (hk_pos Δ₂).le
      _ = r * (k Δ₁ * Real.exp (-Δ₁ * w)) := by dsimp [r]; field_simp [(hk_pos Δ₁).ne']
  have hle_R : ∫ w in Ioo m s, additiveExpCondPDF Δ₂ s w ≤
      (q * r) * ∫ w in Ioo m s, additiveExpCondPDF Δ₁ s w := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hint Δ₂).mono_set hsub_R)
      (((hint Δ₁).mono_set hsub_R).const_mul (q * r)) measurableSet_Ioo fun w hw ↦ ?_
    rw [hpdf Δ₁ w (hsub_R hw), hpdf Δ₂ w (hsub_R hw)]
    have hexp : Real.exp (-Δ₂ * w) ≤ q * Real.exp (-(Δ₂ - Δ₁) * y₁) * Real.exp (-Δ₁ * w) := by
      dsimp [q]; rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hw.1])
    calc k Δ₂ * Real.exp (-Δ₂ * w)
        ≤ k Δ₂ * (q * Real.exp (-(Δ₂ - Δ₁) * y₁) * Real.exp (-Δ₁ * w)) :=
          mul_le_mul_of_nonneg_left hexp (hk_pos Δ₂).le
      _ = q * r * (k Δ₁ * Real.exp (-Δ₁ * w)) := by dsimp [r]; field_simp [(hk_pos Δ₁).ne']
  have hpos_R : 0 < ∫ w in Ioo m s, additiveExpCondPDF Δ₁ s w := by
    have hm_s : m ∈ Ioo 0 s := ⟨lt_trans hy₁.1 hm_mem.1, hm_mem.2⟩
    rw [← hhigh Δ₁ m hm_s]
    have hm_in : additiveExpCondCDF Δ₁ s m ∈ Ioo 0 1 := by
      rwa [← mem_preimage, (monotone_and_bijOn_additiveExpCondCDF Δ₁ hs).2.1]
    linarith [hm_in.2]
  have hstrict_R : (q * r) * ∫ w in Ioo m s, additiveExpCondPDF Δ₁ s w <
      r * ∫ w in Ioo m s, additiveExpCondPDF Δ₁ s w :=
    mul_lt_mul_of_pos_right (by nlinarith) hpos_R
  have h1F_lt : 1 - additiveExpCondCDF Δ₂ s y₁ < r * (1 - additiveExpCondCDF Δ₁ s y₁) := by
    rw [hhigh Δ₁ y₁ hy₁, hhigh Δ₂ y₁ hy₁, ← hunion2,
      setIntegral_union hdisj2 measurableSet_Ioo ((hint Δ₂).mono_set hsub_L)
        ((hint Δ₂).mono_set hsub_R),
      setIntegral_union hdisj2 measurableSet_Ioo ((hint Δ₁).mono_set hsub_L)
        ((hint Δ₁).mono_set hsub_R)]
    linarith
  have hy₁_in : additiveExpCondCDF Δ₁ s y₁ ∈ Ioo 0 1 := by
    rwa [← mem_preimage, (monotone_and_bijOn_additiveExpCondCDF Δ₁ hs).2.1]
  nlinarith [hy₁_in.1, hy₁_in.2]

/-- Bounded change-of-variables formula for `(Y₁, pairSumStat (Y₁, Y₀))` on `(0, ∞)²`. -/
theorem additiveExp_integral_stat_change_bdd {g : ℝ × ℝ → ℝ}
    (hg : IsSupportedJointDensity (Ioi 0 ×ˢ Ioi 0) g) {h : ℝ × ℝ → ℝ} (hh : Measurable h)
    (hnn : ∀ p, 0 ≤ h p) (hle : ∀ p, h p ≤ 1) :
    ∫ y, h (y.1, pairSumStat y) * g y =
      ∫ sv in Ioi 0, ∫ y₁ in Ioo 0 sv, h (y₁, sv) * (g (y₁, sv - y₁) * |(-1 : ℝ)|) := by
  have h := propExp_integral_stat_change_bdd zero_lt_one hg hh hnn hle
  have hstat : pairSumStat = propExpSuffStat 1 := by ext y; simp [add_comm]
  simpa [hstat] using h

end Papers.arxiv_2603_27718
