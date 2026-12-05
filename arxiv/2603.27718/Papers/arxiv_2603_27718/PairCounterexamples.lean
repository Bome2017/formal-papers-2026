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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2603_27718.AdditivePairs
public import Papers.arxiv_2603_27718.Defs
public import Papers.arxiv_2603_27718.TwoGroupStrata
public import TauCeti.Probability.Distributions.FisherSnedecor.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2603_27718.EquivClassesCoSuff
import Papers.arxiv_2603_27718.PairMeasures

/-!
# Smooth Positive Counterexample Separating Marginal Uniformity and Equivalence Classes

This module constructs and verifies the smooth, strictly positive bivariate joint density
`counterexamplePairDensity` on `(0, ∞)²`, refuting the marginal-uniformity converse of
Proposition 6.1 (`propPairs`, Section 6.1, `inducedRepl20261115.tex`, lines 566–585; Appendix D–E,
lines 1053–1118) for both co-sufficiency structures
(`not_propPairs_marginal_converse_struct1`, `not_propPairs_marginal_converse_struct2`) while
establishing joint non-vacuity of all standing and local hypotheses
(`propPairs_standingHypotheses_nonempty`), from H. S. Battey and N. Reid, *Induced replication
and the assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

private theorem uniformMeasure_zero_one_eq_restrict_Icc :
    uniformMeasure 0 1 = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

private theorem one_sub_exp_neg_mul_div_pos {Δ s : ℝ} (hΔ : Δ ≠ 0) (hs : 0 < s) :
    0 < (1 - Real.exp (-Δ * s)) / Δ := by
  rcases lt_or_gt_of_ne hΔ with hlt | hgt
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_exp_iff.mpr (by nlinarith))) hlt
  · exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) hgt

/-- Smooth positive bivariate joint density on `(0, ∞)²` whose induced replicates
`additiveExpReplicate 0` and `propExpReplicate 1` are marginally `Uniform(0, 1)` while lying
outside every conditional equivalence class `equivClass1` and `equivClass2`. -/
noncomputable def counterexamplePairDensity (y : ℝ × ℝ) : ℝ :=
  if 0 < y.1 ∧ 0 < y.2 then
    ((1 + (2 * (y.1 / (y.1 + y.2)) - 1) * (Real.exp (-(y.1 + y.2)) - 1 / 2)) *
      Real.exp (-(y.1 + y.2))) / (y.1 + y.2)
  else 0

theorem counterexamplePairDensity_def :
    counterexamplePairDensity = fun y : ℝ × ℝ ↦
      if 0 < y.1 ∧ 0 < y.2 then
        ((1 + (2 * (y.1 / (y.1 + y.2)) - 1) * (Real.exp (-(y.1 + y.2)) - 1 / 2)) *
          Real.exp (-(y.1 + y.2))) / (y.1 + y.2)
      else 0 := by rfl

@[simp]
theorem counterexamplePairDensity_apply (y : ℝ × ℝ) :
    counterexamplePairDensity y =
      if 0 < y.1 ∧ 0 < y.2 then
        ((1 + (2 * (y.1 / (y.1 + y.2)) - 1) * (Real.exp (-(y.1 + y.2)) - 1 / 2)) *
          Real.exp (-(y.1 + y.2))) / (y.1 + y.2)
      else 0 := by rfl

private theorem counterexample_factor_pos {u s : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) :
    0 < 1 + (2 * u - 1) * (Real.exp (-s) - 1 / 2) := by
  have h1 : |2 * u - 1| < 1 := abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h2 : |Real.exp (-s) - 1 / 2| < 1 / 2 :=
    abs_lt.mpr ⟨by linarith [Real.exp_pos (-s)],
      by linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)]⟩
  have hprod : |(2 * u - 1) * (Real.exp (-s) - 1 / 2)| < 1 / 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (2 * u - 1), abs_nonneg (Real.exp (-s) - 1 / 2)]
  linarith [(abs_lt.mp hprod).1]

/-- Strict positivity of `counterexamplePairDensity` on `(0, ∞) × (0, ∞)`. -/
theorem counterexamplePairDensity_pos :
    ∀ y ∈ Ioi (0 : ℝ) ×ˢ Ioi 0, 0 < counterexamplePairDensity y := by
  rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
  have hy₁' : 0 < y₁ := hy₁; have hy₂' : 0 < y₂ := hy₂; have hs : 0 < y₁ + y₂ := by linarith
  rw [counterexamplePairDensity_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hy₁', hy₂'⟩).elim]
  have hu : y₁ / (y₁ + y₂) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hy₁' hs, (div_lt_one hs).mpr (by linarith)⟩
  exact div_pos (mul_pos (counterexample_factor_pos hu hs) (Real.exp_pos _)) hs

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `counterexamplePairDensity` on `(0, ∞) × (0, ∞)`. -/
theorem contDiffOn_counterexamplePairDensity :
    ContDiffOn ℝ ⊤ counterexamplePairDensity (Ioi 0 ×ˢ Ioi 0) := by
  have hsum : ContDiffOn ℝ ⊤ (fun y : ℝ × ℝ ↦ y.1 + y.2) (Ioi 0 ×ˢ Ioi 0) :=
    contDiffOn_fst.add contDiffOn_snd
  have hne : ∀ y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), y.1 + y.2 ≠ 0 := fun y hy ↦
    (add_pos (mem_Ioi.mp hy.1) (mem_Ioi.mp hy.2)).ne'
  have hu : ContDiffOn ℝ ⊤ (fun y : ℝ × ℝ ↦ y.1 / (y.1 + y.2)) (Ioi 0 ×ˢ Ioi 0) :=
    contDiffOn_fst.div hsum hne
  have hexp : ContDiffOn ℝ ⊤ (fun y : ℝ × ℝ ↦ Real.exp (-(y.1 + y.2))) (Ioi 0 ×ˢ Ioi 0) :=
    hsum.neg.exp
  have hnum : ContDiffOn ℝ ⊤ (fun y : ℝ × ℝ ↦
      (1 + (2 * (y.1 / (y.1 + y.2)) - 1) * (Real.exp (-(y.1 + y.2)) - 1 / 2)) *
        Real.exp (-(y.1 + y.2))) (Ioi 0 ×ˢ Ioi 0) :=
    ((contDiffOn_const.add (((contDiffOn_const.mul hu).sub contDiffOn_const).mul
      (hexp.sub contDiffOn_const))).mul hexp)
  exact (hnum.div hsum hne).congr fun y hy ↦ by
    rw [Pi.div_apply, counterexamplePairDensity_apply,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨mem_Ioi.mp hy.1, mem_Ioi.mp hy.2⟩).elim]

private def sumShearEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toEquiv :=
    { toFun := fun p ↦ (p.1, p.2 - p.1)
      invFun := fun y ↦ (y.1, y.2 + y.1)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun y ↦ by ext <;> simp }
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private theorem measurePreserving_sumShearEquiv :
    MeasurePreserving sumShearEquiv (volume.prod volume) (volume.prod volume) :=
  (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun y₁ sv ↦ sv - y₁)
    (by fun_prop) (Eventually.of_forall fun y₁ ↦ by
      simpa [sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℝ) (-y₁))

private theorem integral_Ioo_counterexamplePairDensity {s b : ℝ} (_hs : 0 < s) (hb0 : 0 ≤ b)
    (hbs : b ≤ s) :
    ∫ y₁ in Ioo 0 b, counterexamplePairDensity (y₁, s - y₁) =
      (b / s) * Real.exp (-s) +
        (b / s) * (b / s - 1) * (Real.exp (-2 * s) - (1 / 2) * Real.exp (-s)) := by
  let a : ℝ := Real.exp (-s)
  let d : ℝ := (a - 1 / 2) * a
  let F : ℝ → ℝ := fun y₁ ↦ a * (y₁ / s) + d * ((y₁ / s) ^ 2 - y₁ / s)
  have hEq : EqOn (fun y₁ ↦ counterexamplePairDensity (y₁, s - y₁))
      (fun y₁ ↦ a / s + d * ((2 * (y₁ / s) - 1) / s)) (Ioo 0 b) := fun y₁ hy₁ ↦ by
    have hy₂ : 0 < s - y₁ := sub_pos.mpr (lt_of_lt_of_le hy₁.2 hbs)
    dsimp only
    rw [counterexamplePairDensity_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hy₁.1, hy₂⟩).elim]
    have hsum : y₁ + (s - y₁) = s := by ring
    rw [hsum]; dsimp only [a, d]; ring
  have hderiv : ∀ y₁ ∈ uIcc 0 b,
      HasDerivAt F (a / s + d * ((2 * (y₁ / s) - 1) / s)) y₁ := fun y₁ _ ↦ by
    have hdiv : HasDerivAt (fun w : ℝ ↦ w / s) (1 / s) y₁ := by
      simpa [one_div] using (hasDerivAt_id y₁).div_const s
    have hsq : HasDerivAt (fun w : ℝ ↦ (w / s) ^ 2 - w / s)
        (2 * (y₁ / s) ^ 1 * (1 / s) - 1 / s) y₁ :=
      (hdiv.pow 2).sub hdiv
    convert (hdiv.const_mul a).add (hsq.const_mul d) using 1
    simp only [pow_one]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hEq, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hb0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 b)]
  have hF0 : F 0 = 0 := by simp [F]
  have ha2 : a * a = Real.exp (-2 * s) := by
    dsimp only [a]; rw [← Real.exp_add]; congr 1; ring
  rw [hF0, sub_zero]; dsimp only [F, d]; rw [show d * ((b / s) ^ 2 - b / s) =
      (b / s) * (b / s - 1) * (a * a - (1 / 2) * a) by dsimp only [d]; ring, ha2]
  dsimp only [a]; ring

/-- `counterexamplePairDensity` is a valid joint probability density supported on `(0, ∞) × (0, ∞)`.
-/
theorem isSupportedJointDensity_counterexamplePairDensity :
    IsSupportedJointDensity (Ioi 0 ×ˢ Ioi 0) counterexamplePairDensity := by
  let g := counterexamplePairDensity
  have hg_meas : Measurable g := by
    dsimp only [g]; rw [counterexamplePairDensity_def]
    exact Measurable.ite (measurableSet_Ioi.prod measurableSet_Ioi) (by fun_prop) measurable_const
  have hg_nn : ∀ y, 0 ≤ g y := fun ⟨y₁, y₂⟩ ↦ by
    by_cases h : (y₁, y₂) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    · exact (counterexamplePairDensity_pos _ h).le
    · have hnot : ¬(0 < y₁ ∧ 0 < y₂) := h
      simp [g, counterexamplePairDensity_apply, hnot]
  have hlint : ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (g y) = 1 := by
    change ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (g y) ∂(volume.prod volume) = 1
    rw [← measurePreserving_sumShearEquiv.lintegral_comp_emb sumShearEquiv.measurableEmbedding
        (fun y ↦ ENNReal.ofReal (g y)),
      lintegral_prod_symm (fun a ↦ ENNReal.ofReal (g (sumShearEquiv a)))
        (hg_meas.comp sumShearEquiv.measurable).ennreal_ofReal.aemeasurable]
    have hinner : ∀ sv : ℝ,
        (∫⁻ y₁ : ℝ, ENNReal.ofReal (g (sumShearEquiv (y₁, sv)))) =
          if 0 < sv then ENNReal.ofReal (Real.exp (-sv)) else 0 := fun sv ↦ by
      simp only [sumShearEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      by_cases hsv : 0 < sv
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hsv).elim]
        have hcomp0 : ∀ y₁ ∉ Ioo 0 sv, ENNReal.ofReal (g (y₁, sv - y₁)) = 0 := fun y₁ hy₁ ↦ by
          have hnot : ¬(0 < y₁ ∧ 0 < sv - y₁) := fun h ↦ hy₁ ⟨h.1, sub_pos.mp h.2⟩
          dsimp only [g]
          rw [counterexamplePairDensity_apply, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
            ENNReal.ofReal_zero]
        have hintOn : IntegrableOn (fun y₁ ↦ g (y₁, sv - y₁)) (Ioo 0 sv) volume := by
          have heq : EqOn (fun y₁ ↦ g (y₁, sv - y₁))
              (fun y₁ ↦ ((1 + (2 * (y₁ / sv) - 1) * (Real.exp (-sv) - 1 / 2)) *
                Real.exp (-sv)) / sv) (Ioo 0 sv) := fun y₁ hy₁ ↦ by
            have hy₂ : 0 < sv - y₁ := sub_pos.mpr hy₁.2
            simp [g, counterexamplePairDensity_apply, hy₁.1, hy₂, add_sub_cancel]
          exact ((Continuous.integrableOn_Icc (f := fun y₁ ↦
            ((1 + (2 * (y₁ / sv) - 1) * (Real.exp (-sv) - 1 / 2)) * Real.exp (-sv)) / sv)
            (by fun_prop)).mono_set Ioo_subset_Icc_self).congr_fun (fun w hw ↦ (heq hw).symm)
            measurableSet_Ioo
        rw [← setLIntegral_eq_of_support_subset (s := Ioo 0 sv)
            (fun y₁ hy₁ ↦ by_contra fun hnot ↦ hy₁ (hcomp0 y₁ hnot)),
          ← ofReal_integral_eq_lintegral_ofReal hintOn
            (Eventually.of_forall fun y₁ ↦ hg_nn (y₁, sv - y₁)),
          integral_Ioo_counterexamplePairDensity hsv hsv.le le_rfl]
        simp [div_self hsv.ne']
      · rw [ite_eq_right_iff.mpr fun h ↦ (hsv h).elim]
        refine (lintegral_eq_zero_iff
          (hg_meas.comp
            (measurable_id.prodMk (measurable_const.sub measurable_id))).ennreal_ofReal).mpr
          (Eventually.of_forall fun y₁ ↦ ?_)
        have hnot : ¬(0 < y₁ ∧ 0 < sv - y₁) := fun h ↦ hsv (by linarith)
        dsimp only [g, Function.comp_apply, Pi.sub_apply, id_eq]
        rw [counterexamplePairDensity_apply, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
          ENNReal.ofReal_zero, Pi.zero_apply]
    simp_rw [hinner]
    have hI1 : IntegrableOn (fun sv : ℝ ↦ Real.exp (-sv)) (Ioi 0) volume := by
      simpa using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
    rw [show (fun sv ↦ if 0 < sv then ENNReal.ofReal (Real.exp (-sv)) else 0) =
        (Ioi 0).indicator (fun sv ↦ ENNReal.ofReal (Real.exp (-sv))) by
        ext sv; by_cases hsv : 0 < sv <;> simp [hsv],
      lintegral_indicator measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal hI1 (Eventually.of_forall fun sv ↦ (Real.exp_pos _).le),
      integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
  have hg_int : Integrable g volume := ⟨hg_meas.aestronglyMeasurable, by
    rw [HasFiniteIntegral, show (fun y ↦ ‖g y‖ₑ) = fun y ↦ ENNReal.ofReal (g y) by
      ext y; exact Real.eNorm_of_nonneg (hg_nn y), hlint]
    exact ENNReal.one_lt_top⟩
  have hg_one : ∫ y, g y = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn)
      hg_meas.aestronglyMeasurable, hlint, ENNReal.toReal_one]
  rw [isSupportedJointDensity_iff, isJointDensity_iff]
  exact ⟨⟨hg_meas, hg_nn, hg_one⟩, fun y hy ↦ by
    simp only [mem_prod, mem_Ioi] at hy
    rw [counterexamplePairDensity_apply, ite_eq_right_iff.mpr fun h ↦ (hy h).elim]⟩

private theorem pairLaw_counterexample_compl_eq_zero :
    (pairLaw counterexamplePairDensity) (Ioi (0 : ℝ) ×ˢ Ioi 0)ᶜ = 0 := by
  have hg_jd := ((isSupportedJointDensity_iff _ _).mp
    isSupportedJointDensity_counterexamplePairDensity).1
  have _ := isProbabilityMeasure_pairLaw hg_jd
  have hr : (pairLaw counterexamplePairDensity).real (Ioi (0 : ℝ) ×ˢ Ioi 0)ᶜ = 0 := by
    rw [pairLaw_real_eq_integral_indicator hg_jd (measurableSet_Ioi.prod measurableSet_Ioi).compl]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ by
      by_cases hy : y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
      · simp [hy]
      · dsimp only; rw [indicator_of_mem (mem_compl hy), one_mul]
        exact ((isSupportedJointDensity_iff _ _).mp
          isSupportedJointDensity_counterexamplePairDensity).2 y hy)
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hr
  exact hr.resolve_right (measure_ne_top _ _)

/-- Under `pairLaw counterexamplePairDensity`, `additiveExpReplicate 0` has the `Uniform(0, 1)`
law. -/
theorem hasLaw_additiveExpReplicate_zero_counterexample :
    HasLaw (additiveExpReplicate 0) (uniformMeasure 0 1)
      (pairLaw counterexamplePairDensity) := by
  let g := counterexamplePairDensity
  have hg := isSupportedJointDensity_counterexamplePairDensity
  have hg_jd := ((isSupportedJointDensity_iff _ _).mp hg).1
  have _ := isProbabilityMeasure_pairLaw hg_jd
  have hm_rep : Measurable (additiveExpReplicate 0) := by
    rw [additiveExpReplicate_def]
    exact ((isCoSufficientStat_additiveExp le_rfl).measurable_condCDF ⟨0, by norm_num⟩).comp
      (measurable_fst.prodMk (isCoSufficientStat_additiveExp le_rfl).measurable_stat)
  have _ : IsProbabilityMeasure ((pairLaw g).map (additiveExpReplicate 0)) :=
    ⟨by rw [Measure.map_apply hm_rep MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hpos_val : ∀ y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      additiveExpReplicate 0 y = y.1 / (y.1 + y.2) := fun y hy ↦ by
    have hy₁ : 0 < y.1 := hy.1; have hy₂ : 0 < y.2 := hy.2
    rw [additiveExpReplicate_apply, additiveExpCondCDF_def]
    simp [not_le.mpr hy₁, not_le.mpr hy₂]
  refine ⟨hm_rep.aemeasurable, Measure.ext_of_Iic _ _ fun u ↦ ?_⟩
  rw [Measure.map_apply hm_rep measurableSet_Iic]
  by_cases hu0 : u ≤ 0
  · have hsub : additiveExpReplicate 0 ⁻¹' Iic u ⊆ (Ioi (0 : ℝ) ×ˢ Ioi 0)ᶜ := fun y hy hy_pos ↦ by
      rw [mem_preimage, mem_Iic, hpos_val y hy_pos] at hy
      exact not_lt.mpr (le_trans hy hu0) (div_pos hy_pos.1 (add_pos hy_pos.1 hy_pos.2))
    rw [measure_mono_null hsub pairLaw_counterexample_compl_eq_zero,
      uniformMeasure_zero_one_eq_restrict_Icc, Measure.restrict_apply measurableSet_Iic]
    have hinter : Iic u ∩ Icc (0 : ℝ) 1 ⊆ {0} := fun x hx ↦
      le_antisymm (le_trans hx.1 hu0) hx.2.1
    rw [measure_mono_null hinter (measure_singleton 0)]
  · push Not at hu0
    by_cases hu1 : 1 ≤ u
    · have hsub : (additiveExpReplicate 0 ⁻¹' Iic u)ᶜ ⊆ (Ioi (0 : ℝ) ×ˢ Ioi 0)ᶜ :=
          fun y hy hy_pos ↦ by
        rw [mem_compl_iff, mem_preimage, mem_Iic, hpos_val y hy_pos] at hy
        exact hy (((div_lt_one (add_pos hy_pos.1 hy_pos.2)).mpr (by
          linarith [mem_Ioi.mp hy_pos.2])).le.trans hu1)
      have h1 : (pairLaw g) (additiveExpReplicate 0 ⁻¹' Iic u) = 1 :=
        (prob_compl_eq_zero_iff (hm_rep measurableSet_Iic)).mp
          (measure_mono_null hsub pairLaw_counterexample_compl_eq_zero)
      rw [h1, uniformMeasure_zero_one_eq_restrict_Icc, Measure.restrict_apply measurableSet_Iic,
        inter_eq_self_of_subset_right (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hu1)),
        Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
    · push Not at hu1
      have hreal : (pairLaw g).real (additiveExpReplicate 0 ⁻¹' Iic u) = u := by
        rw [pairLaw_real_eq_integral_indicator hg_jd (hm_rep measurableSet_Iic)]
        let h : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ u * p.2 then 1 else 0
        have hint : Integrable (fun y : ℝ × ℝ ↦ h (y.1, y.2 + 1 * y.1) * g y) volume := by
          have hg_int := integrable_of_isJointDensity hg_jd
          refine hg_int.bdd_mul (Measurable.ite (measurableSet_le measurable_fst
            (measurable_const.mul (measurable_snd.add (measurable_const.mul measurable_fst))))
            measurable_const measurable_const).aestronglyMeasurable
            (Eventually.of_forall fun y ↦ show ‖h (y.1, y.2 + 1 * y.1)‖ ≤ (1 : ℝ) from by
              dsimp only [h]; split_ifs <;> norm_num)
        have heq_f : (fun y : ℝ × ℝ ↦
            (additiveExpReplicate 0 ⁻¹' Iic u).indicator (fun _ ↦ (1 : ℝ)) y * g y) =
            fun y ↦ h (y.1, y.2 + 1 * y.1) * g y := by
          ext y; by_cases hy : y ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
          · have hiff : y.1 / (y.1 + y.2) ≤ u ↔ y.1 ≤ u * (y.1 + y.2) :=
              div_le_iff₀ (add_pos hy.1 hy.2)
            by_cases hle : y.1 ≤ u * (y.1 + y.2)
            · have hmem : y ∈ additiveExpReplicate 0 ⁻¹' Iic u := by
                rw [mem_preimage, mem_Iic, hpos_val y hy]; exact hiff.mpr hle
              rw [indicator_of_mem hmem, one_mul]; simp [h, hle, add_comm]
            · have hnmem : y ∉ additiveExpReplicate 0 ⁻¹' Iic u := by
                rw [mem_preimage, mem_Iic, hpos_val y hy, hiff]; exact hle
              rw [indicator_of_notMem hnmem, zero_mul]; simp [h, hle, add_comm]
          · rw [show g y = 0 from ((isSupportedJointDensity_iff _ _).mp hg).2 y hy,
              mul_zero, mul_zero]
        rw [heq_f, shear_stat_integral_change zero_lt_one hg hint]
        simp only [div_one, one_mul]
        have hinner : ∀ sv ∈ Ioi (0 : ℝ),
            (∫ y₁ in Ioo 0 sv, h (y₁, sv) * g (y₁, sv - y₁)) =
              u * Real.exp (-sv) +
                u * (u - 1) * (Real.exp (-2 * sv) - (1 / 2) * Real.exp (-sv)) := fun sv hsv ↦ by
          have hsv' : 0 < sv := hsv
          have husv0 : 0 ≤ u * sv := mul_nonneg hu0.le hsv'.le
          have husvs : u * sv ≤ sv := (mul_le_iff_le_one_left hsv').mpr hu1.le
          have heq_in : EqOn (fun y₁ ↦ h (y₁, sv) * g (y₁, sv - y₁))
              ((Ioc 0 (u * sv)).indicator (fun y₁ ↦ g (y₁, sv - y₁))) (Ioo 0 sv) := by
            intro y₁ hy₁; by_cases hyu : y₁ ≤ u * sv
            · simp [h, hyu, hy₁.1]
            · simp [h, hyu]
          have hsub_set : Ioc 0 (u * sv) ⊆ Ioo 0 sv := fun y₁ hy₁ ↦
            ⟨hy₁.1, hy₁.2.trans_lt ((mul_lt_iff_lt_one_left hsv').mpr hu1)⟩
          rw [setIntegral_congr_fun measurableSet_Ioo heq_in,
            setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub_set,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
            integral_Ioo_counterexamplePairDensity hsv' husv0 husvs,
            mul_div_cancel_right₀ u hsv'.ne']
        rw [setIntegral_congr_fun measurableSet_Ioi hinner]
        have hI1 : IntegrableOn (fun sv : ℝ ↦ Real.exp (-sv)) (Ioi 0) volume := by
          simpa using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
        have hI2 : IntegrableOn (fun sv : ℝ ↦ Real.exp (-2 * sv)) (Ioi 0) volume :=
          integrableOn_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0
        have hI3 : IntegrableOn
            (fun sv : ℝ ↦ u * (u - 1) * (Real.exp (-2 * sv) - 1 / 2 * Real.exp (-sv)))
            (Ioi 0) volume :=
          (hI2.sub (hI1.const_mul (1 / 2))).const_mul (u * (u - 1))
        have h1 : ∫ sv in Ioi (0 : ℝ), u * Real.exp (-sv) = u := by
          rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
        have h2 : ∫ sv in Ioi (0 : ℝ),
            u * (u - 1) * (Real.exp (-2 * sv) - (1 / 2) * Real.exp (-sv)) = 0 := by
          rw [integral_const_mul, integral_sub hI2 (hI1.const_mul (1 / 2)), integral_const_mul,
            integral_exp_neg_Ioi_zero, integral_exp_mul_Ioi (a := (-2 : ℝ)) (by norm_num) 0]
          norm_num
        rw [integral_add (hI1.const_mul u) hI3, h1, h2, add_zero]
      rw [← ENNReal.ofReal_toReal (measure_ne_top (pairLaw g) _), ← Measure.real_def, hreal,
        uniformMeasure_zero_one_eq_restrict_Icc, Measure.restrict_apply measurableSet_Iic,
        show Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 u by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
          exact ⟨fun ⟨hxu, hx0, _⟩ ↦ ⟨hx0, hxu⟩, fun ⟨hx0, hxu⟩ ↦ ⟨hxu, hx0, hxu.trans hu1.le⟩⟩,
        Real.volume_Icc, sub_zero]

/-- Under `pairLaw counterexamplePairDensity`, `propExpReplicate 1` has the `Uniform(0, 1)` law.
-/
theorem hasLaw_propExpReplicate_one_counterexample :
    HasLaw (propExpReplicate 1) (uniformMeasure 0 1)
      (pairLaw counterexamplePairDensity) := by
  refine hasLaw_additiveExpReplicate_zero_counterexample.congr ?_
  filter_upwards [compl_mem_ae_iff.mpr pairLaw_counterexample_compl_eq_zero] with y hy
  simp only [mem_compl_iff, not_not] at hy
  have hy₁ : 0 < y.1 := hy.1; have hy₂ : 0 < y.2 := hy.2
  rw [propExpReplicate_apply, additiveExpReplicate_apply, additiveExpCondCDF_def]
  simp only [mul_one, not_le.mpr hy₁, ↓reduceIte, not_le.mpr (lt_add_of_pos_right y.1 hy₂)]
  ring

private theorem exists_Ioo_of_ae_restrict_Ioi {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {P : ℝ → Prop} (hP : ∀ᵐ sv ∂(volume.restrict (Ioi 0)), P sv) : ∃ sv ∈ Ioo a b, P sv := by
  by_contra hnone; push Not at hnone
  have h0 : (volume.restrict (Ioi 0)) (Ioo a b) = 0 :=
    measure_mono_null (fun sv hsv ↦ hnone sv hsv) (ae_iff.mp hP)
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha))] at h0
  exact (isOpen_Ioo.measure_pos (μ := volume) ⟨(a + b) / 2, by linarith, by linarith⟩).ne' h0

/-- `counterexamplePairDensity` lies outside every `equivClass1` equivalence class for the
additive exponential structure. -/
theorem not_mem_equivClass1_counterexample :
    ∀ Δ₀ : ℝ, counterexamplePairDensity ∉
      equivClass1 (Ioi 0 ×ˢ Ioi 0) (fun sv y₁ ↦ sv - y₁) (fun _ _ ↦ -1)
        (Ioi 0) (fun sv ↦ Ioo 0 sv) (fun Δ sv y₁ ↦ additiveExpCondPDF Δ sv y₁) Δ₀ := by
  intro Δ₀ hmem
  rw [mem_equivClass1_iff] at hmem
  obtain ⟨sv, hsv_mem, hae⟩ :=
    exists_Ioo_of_ae_restrict_Ioi le_rfl (Real.log_pos one_lt_two) hmem.2
  have hsv : 0 < sv := hsv_mem.1
  have hm_eq : (∫ w in Ioo 0 sv, counterexamplePairDensity (w, sv - w) * |(-1 : ℝ)|) =
      Real.exp (-sv) := by
    simp only [abs_neg, abs_one, mul_one]
    simpa [div_self hsv.ne'] using integral_Ioo_counterexamplePairDensity hsv hsv.le le_rfl
  have hm_pos : 0 < ∫ w in Ioo 0 sv, counterexamplePairDensity (w, sv - w) * |(-1 : ℝ)| := by
    rw [hm_eq]; exact Real.exp_pos _
  have hae_y := hae hm_pos
  let L : ℝ → ℝ := fun y₁ ↦ (1 + (2 * (y₁ / sv) - 1) * (Real.exp (-sv) - 1 / 2)) / sv
  let R : ℝ → ℝ := fun y₁ ↦
    if Δ₀ = 0 then sv⁻¹ else Δ₀ * Real.exp (-Δ₀ * y₁) / (1 - Real.exp (-Δ₀ * sv))
  have hae_LR : L =ᵐ[volume.restrict (Ioo 0 sv)] R := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_y] with y₁ hy₁ hEq
    have hy₂ : 0 < sv - y₁ := sub_pos.mpr hy₁.2
    have hL : (counterexamplePairDensity (y₁, sv - y₁) * |(-1 : ℝ)|) /
        (∫ w in Ioo 0 sv, counterexamplePairDensity (w, sv - w) * |(-1 : ℝ)|) = L y₁ := by
      rw [hm_eq, abs_neg, abs_one, mul_one, counterexamplePairDensity_apply,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨hy₁.1, hy₂⟩).elim]
      have hsum : y₁ + (sv - y₁) = sv := by ring
      rw [hsum]; dsimp only [L]; field_simp [(Real.exp_pos (-sv)).ne']
    have hR : additiveExpCondPDF Δ₀ sv y₁ = R y₁ := by
      rw [additiveExpCondPDF_apply, ite_eq_left_iff.mpr fun h ↦ (h hy₁).elim]
    rw [← hL, ← hR, hEq]
  have hL_cont : ContinuousOn L (Ioo 0 sv) := by dsimp only [L]; fun_prop
  have hR_cont : ContinuousOn R (Ioo 0 sv) := by
    dsimp only [R]; split_ifs <;> fun_prop
  have hEqOn : EqOn L R (Ioo 0 sv) := Measure.eqOn_of_ae_eq hae_LR hL_cont hR_cont
    (by rw [interior_Ioo]; exact subset_closure)
  have h1 : sv / 4 ∈ Ioo 0 sv := ⟨by linarith, by linarith⟩
  have h2 : sv / 2 ∈ Ioo 0 sv := ⟨by linarith, by linarith⟩
  have h3 : 3 * sv / 4 ∈ Ioo 0 sv := ⟨by linarith, by linarith⟩
  by_cases hΔ : Δ₀ = 0
  · have hEq13 := (hEqOn h1).trans (by simp [R, hΔ]) |>.trans (hEqOn h3).symm
    dsimp only [L] at hEq13
    have hcexp : (1 / 2 : ℝ) < Real.exp (-sv) := by
      have : Real.exp (-Real.log 2) < Real.exp (-sv) :=
        Real.exp_lt_exp.mpr (by linarith [hsv_mem.2])
      simpa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using this
    have hdiff : (Real.exp (-sv) - 1 / 2) * (1 / sv) = 0 := by
      have h' := congrArg (fun x ↦ sv * x) hEq13
      field_simp [hsv.ne'] at h'; linarith
    rcases mul_eq_zero.mp hdiff with hc | hsv0
    · linarith
    · exact hsv.ne' (by simpa [one_div] using hsv0)
  · have hL_aff : L (sv / 4) + L (3 * sv / 4) - 2 * L (sv / 2) = 0 := by
      dsimp only [L]; field_simp [hsv.ne']; ring
    have hR_zero : R (sv / 4) + R (3 * sv / 4) - 2 * R (sv / 2) = 0 := by
      rw [← hEqOn h1, ← hEqOn h2, ← hEqOn h3]; exact hL_aff
    let q : ℝ := Real.exp (-Δ₀ * sv / 4)
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_ne1 : q ≠ 1 := fun hq1 ↦ by
      have h0 : -Δ₀ * sv / 4 = 0 := Real.exp_injective (hq1.trans Real.exp_zero.symm)
      rcases mul_eq_zero.mp (by linarith : Δ₀ * sv = 0) with h | h
      exacts [hΔ h, hsv.ne' h]
    have hq2 : Real.exp (-Δ₀ * (sv / 2)) = q ^ 2 := by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hq3 : Real.exp (-Δ₀ * (3 * sv / 4)) = q ^ 3 := by
      dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hq1 : Real.exp (-Δ₀ * (sv / 4)) = q := by dsimp only [q]; congr 1; ring
    have hden_pos : 0 < Δ₀ / (1 - Real.exp (-Δ₀ * sv)) := by
      simpa [inv_div] using inv_pos.mpr (one_sub_exp_neg_mul_div_pos hΔ hsv)
    have hR_pos : 0 < R (sv / 4) + R (3 * sv / 4) - 2 * R (sv / 2) := by
      dsimp only [R]; rw [ite_eq_right_iff.mpr fun h ↦ (hΔ h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hΔ h).elim, ite_eq_right_iff.mpr fun h ↦ (hΔ h).elim,
        hq1, hq2, hq3]
      have hfac : Δ₀ * q / (1 - Real.exp (-Δ₀ * sv)) + Δ₀ * q ^ 3 / (1 - Real.exp (-Δ₀ * sv)) -
            2 * (Δ₀ * q ^ 2 / (1 - Real.exp (-Δ₀ * sv))) =
          (Δ₀ / (1 - Real.exp (-Δ₀ * sv))) * q * (q - 1) ^ 2 := by ring
      rw [hfac]
      exact mul_pos (mul_pos hden_pos hq_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hq_ne1))
    linarith

/-- `counterexamplePairDensity` lies outside every `equivClass2` equivalence class for the
proportional exponential structure. -/
theorem not_mem_equivClass2_counterexample :
    ∀ ψ₀ : ℝ, 0 < ψ₀ → counterexamplePairDensity ∉
      equivClass2 (Ioi 0 ×ˢ Ioi 0) (fun ψ sv y₁ ↦ sv - y₁ * ψ) (fun _ _ _ ↦ 1)
        (fun _ ↦ Ioi 0) (fun ψ sv ↦ Ioo 0 (sv / ψ))
        (fun ψ sv y₁ ↦ if y₁ ∈ Ioo 0 (sv / ψ) then ψ / sv else 0) ψ₀ := by
  intro ψ₀ hψ₀ hmem
  rw [mem_equivClass2_iff] at hmem
  have hconst_of : ∀ {sv : ℝ}, 0 < sv →
      (0 < ∫ w in Ioo 0 (sv / ψ₀), counterexamplePairDensity (w, sv - w * ψ₀) * |(1 : ℝ)| →
        ∀ᵐ y₁ ∂(volume.restrict (Ioo 0 (sv / ψ₀))),
          (counterexamplePairDensity (y₁, sv - y₁ * ψ₀) * |(1 : ℝ)|) /
            (∫ w in Ioo 0 (sv / ψ₀), counterexamplePairDensity (w, sv - w * ψ₀) * |(1 : ℝ)|) =
              if y₁ ∈ Ioo 0 (sv / ψ₀) then ψ₀ / sv else 0) →
      (3 / 2 - Real.exp (-sv)) * Real.exp (-sv) =
        ψ₀ * (1 / 2 + Real.exp (-sv / ψ₀)) * Real.exp (-sv / ψ₀) := by
    intro sv hsv himp
    let σ : ℝ → ℝ := fun w ↦ sv + (1 - ψ₀) * w
    have hσ_pos : ∀ w ∈ Icc 0 (sv / ψ₀), 0 < σ w := fun w hw ↦ by
      dsimp only [σ]
      by_cases hψ1 : ψ₀ ≤ 1
      · have : 0 ≤ (1 - ψ₀) * w := mul_nonneg (sub_nonneg.mpr hψ1) hw.1
        linarith
      · push Not at hψ1
        have : (1 - ψ₀) * (sv / ψ₀) ≤ (1 - ψ₀) * w :=
          mul_le_mul_of_nonpos_left hw.2 (sub_nonpos.mpr hψ1.le)
        have hcalc : sv + (1 - ψ₀) * (sv / ψ₀) = sv / ψ₀ := by field_simp [hψ₀.ne']; ring
        linarith [div_pos hsv hψ₀]
    have hσ_ne : ∀ w ∈ Icc 0 (sv / ψ₀), σ w ≠ 0 := fun w hw ↦ (hσ_pos w hw).ne'
    let f_sv : ℝ → ℝ := fun w ↦
      ((1 + (2 * (w / σ w) - 1) * (Real.exp (-σ w) - 1 / 2)) * Real.exp (-σ w)) / σ w
    have hf_cont : ContinuousOn f_sv (Icc 0 (sv / ψ₀)) := by
      dsimp only [f_sv]
      have hσ_cont : ContinuousOn σ (Icc 0 (sv / ψ₀)) := by dsimp only [σ]; fun_prop
      have hexp_cont : ContinuousOn (fun w ↦ Real.exp (-σ w)) (Icc 0 (sv / ψ₀)) :=
        Real.continuous_exp.comp_continuousOn hσ_cont.neg
      exact ((continuousOn_const.add (((continuousOn_const.mul
        (continuousOn_id.div hσ_cont hσ_ne)).sub continuousOn_const).mul
        (hexp_cont.sub continuousOn_const))).mul hexp_cont).div hσ_cont hσ_ne
    have hf_eq : EqOn (fun w ↦ counterexamplePairDensity (w, sv - w * ψ₀)) f_sv
        (Ioo 0 (sv / ψ₀)) := fun w hw ↦ by
      have hy₂ : 0 < sv - w * ψ₀ := sub_pos.mpr ((lt_div_iff₀ hψ₀).mp hw.2)
      dsimp only
      rw [counterexamplePairDensity_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hw.1, hy₂⟩).elim]
      have hsum : w + (sv - w * ψ₀) = σ w := by dsimp only [σ]; ring
      rw [hsum]
    have hg_int : IntegrableOn (fun w ↦ counterexamplePairDensity (w, sv - w * ψ₀))
        (Ioo 0 (sv / ψ₀)) volume :=
      (hf_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun w hw ↦ (hf_eq hw).symm) measurableSet_Ioo
    have hg_nn : ∀ w, 0 ≤ counterexamplePairDensity (w, sv - w * ψ₀) := fun w ↦ by
      rw [counterexamplePairDensity_apply]; split_ifs with h
      · have hp : (w, sv - w * ψ₀) ∈ Ioi (0 : ℝ) ×ˢ Ioi 0 := h
        have := counterexamplePairDensity_pos _ hp
        rw [counterexamplePairDensity_apply, ite_eq_left_iff.mpr fun h' ↦ (h' h).elim] at this
        exact this.le
      · exact le_rfl
    have hg_pos : 0 < ∫ w in Ioo 0 (sv / ψ₀), counterexamplePairDensity (w, sv - w * ψ₀) := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int).mpr ?_
      have hsub : Ioo 0 (sv / ψ₀) ⊆
          Function.support (fun w ↦ counterexamplePairDensity (w, sv - w * ψ₀)) ∩
            Ioo 0 (sv / ψ₀) := fun w hw ↦ by
        refine ⟨?_, hw⟩
        exact (counterexamplePairDensity_pos _ ⟨mem_Ioi.mpr hw.1,
          mem_Ioi.mpr (sub_pos.mpr ((lt_div_iff₀ hψ₀).mp hw.2))⟩).ne'
      exact lt_of_lt_of_le (isOpen_Ioo.measure_pos (μ := volume) ⟨sv / (2 * ψ₀),
        div_pos hsv (by positivity), div_lt_div_of_pos_left hsv hψ₀ (by linarith)⟩)
        (measure_mono hsub)
    let m : ℝ := ∫ w in Ioo 0 (sv / ψ₀), counterexamplePairDensity (w, sv - w * ψ₀) * |(1 : ℝ)|
    have hm_pos : 0 < m := by simpa [m] using hg_pos
    have hae_y := himp hm_pos
    have hae_f : f_sv =ᵐ[volume.restrict (Ioo 0 (sv / ψ₀))] fun _ ↦ m * (ψ₀ / sv) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_y] with y₁ hy₁ hEq
      rw [← hf_eq hy₁]; simp only [abs_one, mul_one] at hEq
      have hif : (if y₁ ∈ Ioo 0 (sv / ψ₀) then ψ₀ / sv else 0) = ψ₀ / sv :=
        ite_eq_left_iff.mpr fun h ↦ (h hy₁).elim
      rw [hif] at hEq
      calc counterexamplePairDensity (y₁, sv - y₁ * ψ₀)
          = (counterexamplePairDensity (y₁, sv - y₁ * ψ₀) / m) * m := by
            field_simp [hm_pos.ne']
        _ = (ψ₀ / sv) * m := by simpa [m] using congrArg (· * m) hEq
        _ = m * (ψ₀ / sv) := mul_comm _ _
    have hEq_Ioo : EqOn f_sv (fun _ ↦ m * (ψ₀ / sv)) (Ioo 0 (sv / ψ₀)) :=
      Measure.eqOn_of_ae_eq hae_f (hf_cont.mono Ioo_subset_Icc_self) continuousOn_const
        (by rw [interior_Ioo]; exact subset_closure)
    have hK_closed : IsClosed (Icc 0 (sv / ψ₀) ∩ f_sv ⁻¹' {m * (ψ₀ / sv)}) :=
      hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hIcc : Icc 0 (sv / ψ₀) ⊆ Icc 0 (sv / ψ₀) ∩ f_sv ⁻¹' {m * (ψ₀ / sv)} :=
      (closure_Ioo (div_pos hsv hψ₀).ne'.symm).symm.subset.trans
        (hK_closed.closure_subset_iff.mpr fun w hw ↦ ⟨Ioo_subset_Icc_self hw, hEq_Ioo hw⟩)
    have hf0 : f_sv 0 = m * (ψ₀ / sv) := (hIcc ⟨le_rfl, (div_pos hsv hψ₀).le⟩).2
    have hf1 : f_sv (sv / ψ₀) = m * (ψ₀ / sv) := (hIcc ⟨(div_pos hsv hψ₀).le, le_rfl⟩).2
    have hf_eq01 := hf0.trans hf1.symm
    have hσ0 : σ 0 = sv := by simp [σ]
    have hσ1 : σ (sv / ψ₀) = sv / ψ₀ := by dsimp only [σ]; field_simp [hψ₀.ne']; ring
    have hf0_val : f_sv 0 = (3 / 2 - Real.exp (-sv)) * Real.exp (-sv) / sv := by
      dsimp only [f_sv]; rw [hσ0, zero_div]; ring
    have hf1_val : f_sv (sv / ψ₀) =
        ψ₀ * (1 / 2 + Real.exp (-sv / ψ₀)) * Real.exp (-sv / ψ₀) / sv := by
      dsimp only [f_sv]; rw [hσ1, div_self (div_pos hsv hψ₀).ne', neg_div]
      field_simp [hψ₀.ne', hsv.ne']; ring
    rw [hf0_val, hf1_val] at hf_eq01
    simpa [div_mul_cancel₀ _ hsv.ne'] using congrArg (· * sv) hf_eq01
  rcases lt_trichotomy ψ₀ 1 with hlt | rfl | hgt
  · obtain ⟨sv, hsv_mem, hae⟩ :=
      exists_Ioo_of_ae_restrict_Ioi (Real.log_pos one_lt_two).le
        (lt_add_one (Real.log 2)) hmem.2
    have hsv_log : Real.log 2 < sv := hsv_mem.1
    have hsv : 0 < sv := lt_trans (Real.log_pos one_lt_two) hsv_log
    have hEq := hconst_of hsv hae
    have hexp_lt : Real.exp (-sv) < 1 / 2 := by
      have : Real.exp (-sv) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
      simpa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using this
    have hsv_div : sv < sv / ψ₀ := (lt_div_iff₀ hψ₀).mpr (by nlinarith)
    have hexp_div_lt : Real.exp (-sv / ψ₀) < Real.exp (-sv) := by
      rw [neg_div]; exact Real.exp_lt_exp.mpr (by linarith)
    have hlhs : Real.exp (-sv) < (3 / 2 - Real.exp (-sv)) * Real.exp (-sv) := by
      nlinarith [Real.exp_pos (-sv)]
    have hrhs : ψ₀ * (1 / 2 + Real.exp (-sv / ψ₀)) * Real.exp (-sv / ψ₀) < Real.exp (-sv) := by
      have h1 : 1 / 2 + Real.exp (-sv / ψ₀) < 1 := by linarith
      have h2 : ψ₀ * (1 / 2 + Real.exp (-sv / ψ₀)) < 1 := by
        nlinarith [Real.exp_pos (-sv / ψ₀)]
      nlinarith [Real.exp_pos (-sv / ψ₀)]
    linarith
  · obtain ⟨sv, hsv_mem, hae⟩ :=
      exists_Ioo_of_ae_restrict_Ioi le_rfl (Real.log_pos one_lt_two) hmem.2
    have hEq := hconst_of hsv_mem.1 hae
    simp only [div_one, one_mul] at hEq
    have hexp_gt : (1 / 2 : ℝ) < Real.exp (-sv) := by
      have : Real.exp (-Real.log 2) < Real.exp (-sv) :=
        Real.exp_lt_exp.mpr (by linarith [hsv_mem.2])
      simpa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using this
    have hdiff : (1 - 2 * Real.exp (-sv)) * Real.exp (-sv) = 0 := by linarith
    exact (Real.exp_pos (-sv)).ne' ((mul_eq_zero.mp hdiff).resolve_left (by linarith))
  · let M : ℝ := max 0 (Real.log (3 / ψ₀) / (1 - 1 / ψ₀))
    obtain ⟨sv, hsv_mem, hae⟩ :=
      exists_Ioo_of_ae_restrict_Ioi (le_max_left 0 _) (lt_add_one M) hmem.2
    have hsv_gt : Real.log (3 / ψ₀) / (1 - 1 / ψ₀) < sv :=
      lt_of_le_of_lt (le_max_right 0 _) hsv_mem.1
    have hsv : 0 < sv := lt_of_le_of_lt (le_max_left 0 _) hsv_mem.1
    have hEq := hconst_of hsv hae
    have h1ψ : 0 < 1 - 1 / ψ₀ := sub_pos.mpr ((div_lt_one hψ₀).mpr hgt)
    have hlog : Real.log (3 / ψ₀) < -sv / ψ₀ - (-sv) := by
      have hm := (div_lt_iff₀ h1ψ).mp hsv_gt
      linarith [show sv * (1 - 1 / ψ₀) = -sv / ψ₀ - (-sv) by ring]
    have hexp_ratio : 3 / ψ₀ < Real.exp (-sv / ψ₀) / Real.exp (-sv) := by
      rw [← Real.exp_sub, ← Real.exp_log (div_pos (by norm_num) hψ₀)]
      exact Real.exp_lt_exp.mpr hlog
    have hcmp : (3 / 2) * Real.exp (-sv) < (ψ₀ / 2) * Real.exp (-sv / ψ₀) := by
      have h1 := (lt_div_iff₀ (Real.exp_pos (-sv))).mp hexp_ratio
      have h2 := (div_lt_iff₀ hψ₀).mp (by simpa [div_mul_eq_mul_div] using h1)
      linarith
    have hlhs : (3 / 2 - Real.exp (-sv)) * Real.exp (-sv) < (3 / 2) * Real.exp (-sv) := by
      nlinarith [Real.exp_pos (-sv)]
    have hrhs : (ψ₀ / 2) * Real.exp (-sv / ψ₀) <
        ψ₀ * (1 / 2 + Real.exp (-sv / ψ₀)) * Real.exp (-sv / ψ₀) := by
      have hpos : 0 < ψ₀ * Real.exp (-sv / ψ₀) * Real.exp (-sv / ψ₀) := by positivity
      linarith
    linarith

universe u v in
/-- Disproof of the marginal-uniformity converse of Proposition 6.1 (`propPairs`, Section 6.1,
lines 566–585) for the first co-sufficiency structure (`IsCoSufficientStat`). -/
theorem not_propPairs_marginal_converse_struct1 :
    ¬ ∀ {Γ : Type u} {Ψ : Type v} {dom : Set (ℝ × ℝ)} {f : Γ → Ψ → ℝ × ℝ → ℝ}
      {s : ℝ × ℝ → ℝ} {y₀Inv jac : ℝ → ℝ → ℝ} {suppS : Set ℝ} {suppY₁ : ℝ → Set ℝ}
      {fCond FCond : Ψ → ℝ → ℝ → ℝ},
      IsCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond →
        ∀ (ψ₀ : Ψ) (g_star : ℝ × ℝ → ℝ),
          IsSupportedJointDensity dom g_star →
          ContDiffOn ℝ ⊤ g_star dom →
          (∀ y ∈ dom, 0 < g_star y) →
          HasLaw (replicate1 s FCond ψ₀) (uniformMeasure 0 1) (pairLaw g_star) →
          (∃ γ : Γ, g_star = f γ ψ₀) ∨
            g_star ∈ equivClass1 dom y₀Inv jac suppS suppY₁ fCond ψ₀ := by
  intro hforall
  let H0 := isCoSufficientStat_additiveExp (c := 0) le_rfl
  let H : IsCoSufficientStat (Γ := ULift.{u} {γ : ℝ // (0 : ℝ) < γ})
      (Ψ := ULift.{v} {Δ : ℝ // -(0 : ℝ) ≤ Δ}) (Ioi 0 ×ˢ Ioi 0)
      (fun γ ψ ↦ additiveExpPairDensity γ.down.1 ψ.down.1) pairSumStat
      (fun sv y₁ ↦ sv - y₁) (fun _ _ ↦ -1) (Ioi 0) (fun sv ↦ Ioo 0 sv)
      (fun ψ sv y₁ ↦ additiveExpCondPDF ψ.down.1 sv y₁)
      (fun ψ sv y₁ ↦ additiveExpCondCDF ψ.down.1 sv y₁) :=
    ⟨fun γ ψ ↦ H0.isSupportedDensity γ.down ψ.down, H0.measurable_stat,
      fun ψ ↦ H0.measurable_condCDF ψ.down, H0.integral_stat_change, H0.measurableSet_suppS,
      fun ψ ↦ H0.fCond_nonneg ψ.down, fun ψ ↦ H0.fCond_eq_zero_of_notMem ψ.down,
      fun γ ψ ↦ H0.condDensity_eq γ.down ψ.down, fun ψ ↦ H0.condCDF_eq_integral ψ.down,
      fun ψ ↦ H0.continuous_condCDF ψ.down, fun ψ ↦ H0.monotone_condCDF ψ.down,
      fun ψ ↦ H0.preimage_Ioo_eq ψ.down, fun ψ ↦ H0.bijOn_supp ψ.down, H0.suppS_pos,
      H0.isOpen_suppY₁, fun sv hsv y₁ hy₁ ψ₁ ψ₂ heq ↦ by
        cases ψ₁; cases ψ₂; congr 1; exact H0.injective_param sv hsv y₁ hy₁ heq⟩
  let ψ₀ : ULift.{v} {Δ : ℝ // -(0 : ℝ) ≤ Δ} := ULift.up ⟨0, by norm_num⟩
  have hlaw : HasLaw (replicate1 pairSumStat (fun ψ sv y₁ ↦ additiveExpCondCDF ψ.down.1 sv y₁) ψ₀)
      (uniformMeasure 0 1) (pairLaw counterexamplePairDensity) := by
    have hfun : replicate1 pairSumStat (fun ψ sv y₁ ↦ additiveExpCondCDF ψ.down.1 sv y₁) ψ₀ =
        additiveExpReplicate 0 := by
      ext y; rw [replicate1_apply, additiveExpReplicate_apply, pairSumStat_apply]
    rw [hfun]; exact hasLaw_additiveExpReplicate_zero_counterexample
  rcases hforall H ψ₀ counterexamplePairDensity isSupportedJointDensity_counterexamplePairDensity
      contDiffOn_counterexamplePairDensity counterexamplePairDensity_pos hlaw with
      ⟨γ, hEq⟩ | hmem
  · refine not_mem_equivClass1_counterexample 0 ?_
    rw [mem_equivClass1_iff]; refine ⟨isSupportedJointDensity_counterexamplePairDensity, ?_⟩
    filter_upwards [ae_restrict_mem H.measurableSet_suppS] with sv hsv _
    filter_upwards [ae_restrict_mem (H.isOpen_suppY₁ sv hsv).1.measurableSet] with y₁ hy₁
    simpa [hEq, ψ₀] using (H.condDensity_eq γ ψ₀ sv hsv).2 y₁ hy₁
  · refine not_mem_equivClass1_counterexample 0 ?_; rw [mem_equivClass1_iff] at hmem ⊢; exact hmem

universe u v in
/-- Disproof of the marginal-uniformity converse of Proposition 6.1 (`propPairs`, Section 6.1,
lines 566–585) for the second co-sufficiency structure (`IsParamCoSufficientStat`). -/
theorem not_propPairs_marginal_converse_struct2 :
    ¬ ∀ {Γ : Type u} {Ψ : Type v} {dom : Set (ℝ × ℝ)} {f : Γ → Ψ → ℝ × ℝ → ℝ}
      {s : Ψ → ℝ × ℝ → ℝ} {y₀Inv jac : Ψ → ℝ → ℝ → ℝ} {suppS : Ψ → Set ℝ}
      {suppY₁ : Ψ → ℝ → Set ℝ} {fCond FCond : Ψ → ℝ → ℝ → ℝ},
      IsParamCoSufficientStat dom f s y₀Inv jac suppS suppY₁ fCond FCond →
        ∀ (ψ₀ : Ψ) (g_star : ℝ × ℝ → ℝ),
          IsSupportedJointDensity dom g_star →
          ContDiffOn ℝ ⊤ g_star dom →
          (∀ y ∈ dom, 0 < g_star y) →
          HasLaw (replicate2 s FCond ψ₀) (uniformMeasure 0 1) (pairLaw g_star) →
          (∃ γ : Γ, g_star = f γ ψ₀) ∨
            g_star ∈ equivClass2 dom y₀Inv jac suppS suppY₁ fCond ψ₀ := by
  intro hforall
  let H0 := isParamCoSufficientStat_propExp
  let H : IsParamCoSufficientStat (Γ := ULift.{u} {γ : ℝ // 0 < γ})
      (Ψ := ULift.{v} {ψ : ℝ // 0 < ψ}) (Ioi 0 ×ˢ Ioi 0)
      (fun γ ψ ↦ propExpPairDensity γ.down.1 ψ.down.1) (fun ψ₀ ↦ propExpSuffStat ψ₀.down.1)
      (fun ψ₀ sv y₁ ↦ sv - y₁ * ψ₀.down.1) (fun _ _ _ ↦ 1) (fun _ ↦ Ioi 0)
      (fun ψ₀ sv ↦ Ioo 0 (sv / ψ₀.down.1))
      (fun ψ₀ sv y₁ ↦ if y₁ ∈ Ioo 0 (sv / ψ₀.down.1) then ψ₀.down.1 / sv else 0)
      (fun ψ₀ sv y₁ ↦
        if y₁ ≤ 0 then 0 else if sv / ψ₀.down.1 ≤ y₁ then 1 else y₁ * ψ₀.down.1 / sv) :=
    ⟨fun γ ψ ↦ H0.isSupportedDensity γ.down ψ.down, fun ψ₀ ↦ H0.measurable_stat ψ₀.down,
      fun ψ₀ ↦ H0.measurable_condCDF ψ₀.down, fun ψ₀ ↦ H0.integral_stat_change ψ₀.down,
      fun ψ₀ ↦ H0.measurableSet_suppS ψ₀.down, fun ψ₀ ↦ H0.fCond_nonneg ψ₀.down,
      fun ψ₀ ↦ H0.fCond_eq_zero_of_notMem ψ₀.down, fun γ ψ₀ ↦ H0.condDensity_diag γ.down ψ₀.down,
      fun ψ₀ ↦ H0.condCDF_eq_integral ψ₀.down, fun ψ₀ ↦ H0.continuous_condCDF ψ₀.down,
      fun ψ₀ ↦ H0.monotone_condCDF ψ₀.down, fun ψ₀ ↦ H0.preimage_Ioo_eq ψ₀.down,
      fun ψ₀ ↦ H0.bijOn_supp ψ₀.down, fun γ ψ_star ψ₀ hae ↦ by
        cases ψ_star; cases ψ₀; congr 1; exact H0.identifiable_param γ.down _ _ hae⟩
  let ψ₀ : ULift.{v} {ψ : ℝ // 0 < ψ} := ULift.up ⟨1, zero_lt_one⟩
  have hlaw : HasLaw (replicate2 (fun ψ ↦ propExpSuffStat ψ.down.1)
      (fun ψ sv y₁ ↦ if y₁ ≤ 0 then 0 else if sv / ψ.down.1 ≤ y₁ then 1 else y₁ * ψ.down.1 / sv)
      ψ₀) (uniformMeasure 0 1) (pairLaw counterexamplePairDensity) := by
    refine hasLaw_propExpReplicate_one_counterexample.congr ?_
    filter_upwards [compl_mem_ae_iff.mpr pairLaw_counterexample_compl_eq_zero] with y hy
    simp only [mem_compl_iff, not_not, mem_prod, mem_Ioi] at hy
    rw [propExpReplicate_apply, replicate2_apply, propExpSuffStat_apply]
    simp only [ψ₀, mul_one, div_one, not_le.mpr hy.1, ↓reduceIte,
      not_le.mpr (lt_add_of_pos_left y.1 hy.2)]
  rcases hforall H ψ₀ counterexamplePairDensity isSupportedJointDensity_counterexamplePairDensity
      contDiffOn_counterexamplePairDensity counterexamplePairDensity_pos hlaw with
      ⟨γ, hEq⟩ | hmem
  · refine not_mem_equivClass2_counterexample 1 zero_lt_one ?_
    rw [mem_equivClass2_iff]; refine ⟨isSupportedJointDensity_counterexamplePairDensity, ?_⟩
    filter_upwards [ae_restrict_mem (H.measurableSet_suppS ψ₀)] with sv hsv _
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y₁ hy₁
    simpa [hEq, ψ₀] using (H.condDensity_diag γ ψ₀ sv hsv).2 y₁ (by simpa [ψ₀] using hy₁)
  · refine not_mem_equivClass2_counterexample 1 zero_lt_one ?_
    rw [mem_equivClass2_iff] at hmem ⊢; simpa [ψ₀] using hmem

/-- Joint non-vacuity of all standing and local hypotheses of Proposition 6.1 (`propPairs`,
Section 6.1, lines 566–585) across Structures 1–4 and `counterexamplePairDensity`. -/
theorem propPairs_standingHypotheses_nonempty :
    Nontrivial {γ : ℝ // 0 < γ} ∧
    Nontrivial {Δ : ℝ // -(0 : ℝ) ≤ Δ} ∧
    Nontrivial {ψ : ℝ // 0 < ψ} ∧
    IsCoSufficientStat (Γ := {γ : ℝ // (0 : ℝ) < γ}) (Ψ := {Δ : ℝ // -(0 : ℝ) ≤ Δ})
      (Ioi 0 ×ˢ Ioi 0) (fun γ ψ ↦ additiveExpPairDensity γ.1 ψ.1) pairSumStat
      (fun sv y₁ ↦ sv - y₁) (fun _ _ ↦ -1) (Ioi 0) (fun sv ↦ Ioo 0 sv)
      (fun ψ sv y₁ ↦ additiveExpCondPDF ψ.1 sv y₁)
      (fun ψ sv y₁ ↦ additiveExpCondCDF ψ.1 sv y₁) ∧
    IsParamCoSufficientStat (Γ := {γ : ℝ // 0 < γ}) (Ψ := {ψ : ℝ // 0 < ψ})
      (Ioi 0 ×ˢ Ioi 0) (fun γ ψ ↦ propExpPairDensity γ.1 ψ.1)
      (fun ψ₀ ↦ propExpSuffStat ψ₀.1) (fun ψ₀ sv y₁ ↦ sv - y₁ * ψ₀.1) (fun _ _ _ ↦ 1)
      (fun _ ↦ Ioi 0) (fun ψ₀ sv ↦ Ioo 0 (sv / ψ₀.1))
      (fun ψ₀ sv y₁ ↦ if y₁ ∈ Ioo 0 (sv / ψ₀.1) then ψ₀.1 / sv else 0)
      (fun ψ₀ sv y₁ ↦ if y₁ ≤ 0 then 0 else if sv / ψ₀.1 ≤ y₁ then 1 else y₁ * ψ₀.1 / sv) ∧
    IsNuisanceFreeTransform (Γ := {γ : ℝ // 0 < γ}) (Ψ := {ψ : ℝ // 0 < ψ})
      (Ioi 0 ×ˢ Ioi 0) (fun γ ψ ↦ propExpPairDensity γ.1 ψ.1)
      ratioStat (Ioi 0) (fun ψ ↦ propExpRatioCDF ψ.1) ∧
    IsParamNuisanceFreeTransform (Γ := {γ : ℝ // 0 < γ}) (Ψ := {ψ : ℝ // 0 < ψ})
      (Ioi 0 ×ˢ Ioi 0) (fun γ ψ ↦ gammaStratumPairDensity 1 1 γ.1 ψ.1)
      (fun ψ₀ ↦ gammaStratumFStat 1 1 ψ₀.1) (fun _ ↦ Ioi 0)
      (fun _ ↦ ⇑(cdf (fisherSnedecorMeasure 2 2))) ∧
    IsSupportedJointDensity (Ioi 0 ×ˢ Ioi 0) counterexamplePairDensity ∧
    ContDiffOn ℝ ⊤ counterexamplePairDensity (Ioi 0 ×ˢ Ioi 0) ∧
    (∀ y ∈ Ioi (0 : ℝ) ×ˢ Ioi 0, 0 < counterexamplePairDensity y) ∧
    HasLaw (additiveExpReplicate 0) (uniformMeasure 0 1) (pairLaw counterexamplePairDensity) ∧
    HasLaw (propExpReplicate 1) (uniformMeasure 0 1) (pairLaw counterexamplePairDensity) :=
  ⟨⟨⟨⟨1, zero_lt_one⟩, ⟨2, zero_lt_two⟩, ne_of_apply_ne Subtype.val (by norm_num)⟩⟩,
   ⟨⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ne_of_apply_ne Subtype.val (by norm_num)⟩⟩,
   ⟨⟨⟨1, zero_lt_one⟩, ⟨2, zero_lt_two⟩, ne_of_apply_ne Subtype.val (by norm_num)⟩⟩,
   isCoSufficientStat_additiveExp (c := 0) le_rfl, isParamCoSufficientStat_propExp,
   isNuisanceFreeTransform_propExp,
   by simpa using isParamNuisanceFreeTransform_gammaStratum (r₁ := 1) (r₀ := 1) le_rfl le_rfl,
   isSupportedJointDensity_counterexamplePairDensity, contDiffOn_counterexamplePairDensity,
   counterexamplePairDensity_pos, hasLaw_additiveExpReplicate_zero_counterexample,
   hasLaw_propExpReplicate_one_counterexample⟩

end Papers.arxiv_2603_27718
