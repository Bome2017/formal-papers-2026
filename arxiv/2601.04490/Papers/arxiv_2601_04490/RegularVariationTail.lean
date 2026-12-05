module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Petrosyan, "A Weighted Kolmogorov
   Metric under Sub-Cubic Moments: Admissible Parameters and an Obstruction", arXiv:2601.04490
   (v2), https://arxiv.org/abs/2601.04490. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04490.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Probability.Density

/-!
# Tail Remainder Decay under Regular Variation: Counterexample and Sharp Repairs

This module formalizes the regularly varying tail-remainder analysis retained in Appendix A Item 8
of `esson_born.tex` (`arXiv:2601.04490v2`, `esson_born.tex:603-604`,
corresponding to `arXiv:2601.04490v1` Proposition 3.8) inside `namespace Papers.arxiv_2601_04490`.

## Main declarations

* `Papers.arxiv_2601_04490.exists_hasPaperRegVarTail_not_tailRemainder_le`:
  symmetric log-Pareto counterexample showing that regularly varying tails of index
  $\alpha > 2 + \delta$ can violate $O(R^{-(\alpha - (2 + \delta))})$ tail remainder decay when
  the slowly varying factor $L(x)$ is unbounded.
* `Papers.arxiv_2601_04490.tailRemainder_le_of_tail_rpow_le`:
  layer-cake tail remainder decay estimate from an eventual power-law tail bound.
* `Papers.arxiv_2601_04490.tailRemainder_le_of_bounded_slowlyVarying`:
  sharp tail-remainder bound when $x^\alpha \mathbb{P}(|X| > x)$ is eventually bounded above.
* `Papers.arxiv_2601_04490.tailRemainder_le_of_hasPaperRegVarTail_potter`:
  sharp tail-remainder bound via Potter's bound at exponent
  $-(\alpha - (2 + \delta) - \varepsilon)$.

## Source correspondence

Staged source: `esson_born.tex` (`arXiv:2601.04490v2`).
* Appendix A Item 8 (`esson_born.tex:603-604`, retaining `arXiv:2601.04490v1` Proposition 3.8):
  `exists_hasPaperRegVarTail_not_tailRemainder_le`, `tailRemainder_le_of_tail_rpow_le`,
  `tailRemainder_le_of_bounded_slowlyVarying`, and
  `tailRemainder_le_of_hasPaperRegVarTail_potter`.

## Formalization notes

For `arXiv:2601.04490v1` Proposition 3.8 (retained in `v2` Appendix A Item 8), exact-exponent
decay $-\eta = -(\alpha - (2 + \delta))$ requires boundedness of the slowly varying factor $L(x)$
(`tailRemainder_le_of_bounded_slowlyVarying`), whereas unbounded $L(x) \to \infty$ gives a
log-Pareto counterexample (`exists_hasPaperRegVarTail_not_tailRemainder_le`) and yields
$-(\eta - \varepsilon)$ via Potter's bound (`tailRemainder_le_of_hasPaperRegVarTail_potter`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_04490

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics ENNReal

private def logParetoDensity (x : ℝ) : ℝ :=
  if Real.exp 1 ≤ |x| then
    (1 / 2) * Real.exp 3 * |x| ^ (-4 : ℝ) * (3 * Real.log |x| - 1)
  else 0

private lemma logParetoDensity_nonneg (x : ℝ) : 0 ≤ logParetoDensity x := by
  dsimp only [logParetoDensity]
  split_ifs with h
  · have hlog : 1 ≤ Real.log |x| := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h
    have hfac : 0 ≤ 3 * Real.log |x| - 1 := by linarith
    have hrpow : 0 ≤ |x| ^ (-4 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    exact mul_nonneg (mul_nonneg (by positivity) hrpow) hfac
  · exact le_rfl

private lemma logParetoDensity_neg (x : ℝ) : logParetoDensity (-x) = logParetoDensity x := by
  simp only [logParetoDensity, abs_neg]

private lemma logParetoDensity_eq_zero_of_abs_lt {x : ℝ} (hx : |x| < Real.exp 1) :
    logParetoDensity x = 0 := by
  simp [logParetoDensity, not_le.mpr hx]

private lemma measurable_logParetoDensity : Measurable logParetoDensity := by
  have hm : Measurable (fun x : ℝ ↦
      (1 / 2) * Real.exp 3 * |x| ^ (-4 : ℝ) * (3 * Real.log |x| - 1)) :=
    (measurable_const.mul (continuous_abs.measurable.pow_const (-4 : ℝ))).mul
      (((Real.measurable_log.comp continuous_abs.measurable).const_mul 3).sub_const 1)
  exact Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable) hm
    measurable_const

private lemma integrableOn_Iio_neg_of_even {φ : ℝ → ℝ} {a : ℝ}
    (heven : ∀ x, φ (-x) = φ x) (hint_pos : IntegrableOn φ (Set.Ioi a) volume) :
    IntegrableOn φ (Set.Iio (-a)) volume ∧
      ∫ x in Set.Iio (-a), φ x = ∫ x in Set.Ioi a, φ x := by
  have hcomp_eq : (fun x : ℝ ↦ φ (-x)) = φ := funext heven
  let m : MeasurableEmbedding fun x : ℝ ↦ -x :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hint_iic : IntegrableOn φ (Set.Iic (-a)) volume := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), m.integrableOn_map_iff]
    simp only [Function.comp_def, hcomp_eq, neg_preimage, neg_Iic, neg_neg]
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  refine ⟨hint_iic.mono_set Set.Iio_subset_Iic_self, ?_⟩
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic, ← integral_comp_neg_Ioi a φ, hcomp_eq]

private lemma integrable_of_even_Ioi {φ : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (heven : ∀ x, φ (-x) = φ x) (hzero : ∀ x, |x| < a → φ x = 0)
    (hint_pos : IntegrableOn φ (Set.Ioi a) volume) :
    Integrable φ volume ∧ ∫ x, φ x = 2 * ∫ x in Set.Ioi a, φ x := by
  have ⟨hint_neg, hval_neg⟩ := integrableOn_Iio_neg_of_even heven hint_pos
  have hmid_ae : φ =ᵐ[volume.restrict (Set.Icc (-a) a)] 0 := by
    have hvol0 : volume ({-a, a} : Set ℝ) = 0 := (Set.toFinite {-a, a}).measure_zero volume
    have hae : ∀ᵐ x ∂volume, x ∉ ({-a, a} : Set ℝ) := by
      rw [ae_iff, ← hvol0]; congr 1; ext x; simp; tauto
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    refine hae.mono fun x hx hx_icc ↦ hzero x (abs_lt.mpr ⟨?_, ?_⟩)
    · exact lt_of_le_of_ne hx_icc.1 fun h ↦ hx (by simp [h])
    · exact lt_of_le_of_ne hx_icc.2 fun h ↦ hx (by simp [h])
  have hint_mid : IntegrableOn φ (Set.Icc (-a) a) volume :=
    integrableOn_zero.congr_fun_ae hmid_ae.symm
  have hval_mid : ∫ x in Set.Icc (-a) a, φ x = 0 := by
    rw [integral_congr_ae hmid_ae]; simp
  have hunion : Set.Iio (-a) ∪ Set.Icc (-a) a ∪ Set.Ioi a = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge x (-a) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt x a with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  have hdisj1 : Disjoint (Set.Iio (-a)) (Set.Icc (-a) a) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1 h2.1
  have hdisj2 : Disjoint (Set.Iio (-a) ∪ Set.Icc (-a) a) (Set.Ioi a) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Set.mem_Ioi] at h2
      rcases h1 with h1 | h1
      · rw [Set.mem_Iio] at h1; linarith
      · exact not_le_of_gt h2 h1.2
  refine ⟨by rw [← integrableOn_univ, ← hunion]; exact (hint_neg.union hint_mid).union hint_pos,
    ?_⟩
  rw [← setIntegral_univ, ← hunion,
    setIntegral_union hdisj2 measurableSet_Ioi (hint_neg.union hint_mid) hint_pos,
    setIntegral_union hdisj1 measurableSet_Icc hint_neg hint_mid, hval_neg, hval_mid]
  ring

private lemma integrableOn_Ioi_logParetoDensity {a : ℝ} (ha : Real.exp 1 ≤ a) :
    IntegrableOn logParetoDensity (Set.Ioi a) volume ∧
      ∫ x in Set.Ioi a, logParetoDensity x =
        (1 / 2) * Real.exp 3 * a ^ (-3 : ℝ) * Real.log a := by
  let g : ℝ → ℝ := fun x ↦ -(x ^ (-3 : ℝ) * Real.log x)
  let g' : ℝ → ℝ := fun x ↦ x ^ (-4 : ℝ) * (3 * Real.log x - 1)
  have ha_pos : 0 < a := (Real.exp_pos 1).trans_le ha
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx_pos : 0 < x := ha_pos.trans_le hx
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (-3 : ℝ)) ((-3 : ℝ) * x ^ (-3 - 1 : ℝ)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    refine ((h1.mul (Real.hasDerivAt_log hx_pos.ne')).neg).congr_deriv ?_
    have hexp4 : (-3 - 1 : ℝ) = -4 := by norm_num
    have hx_inv : x ^ (-3 : ℝ) * x⁻¹ = x ^ (-4 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx_pos]; norm_num
    rw [hexp4]; linarith
  have hg'_nn : ∀ x ∈ Set.Ioi a, 0 ≤ g' x := fun x hx ↦ by
    have hlog : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (ha.trans hx.le)
    exact mul_nonneg (Real.rpow_nonneg (ha_pos.trans hx).le _) (by linarith)
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hneg := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3)).tendsto_div_nhds_zero.neg
    rw [neg_zero] at hneg
    refine hneg.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [g]
    rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, mul_comm]
  have hint_g' : IntegrableOn g' (Set.Ioi a) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nn hg_lim
  have heq_g' : ∫ x in Set.Ioi a, g' x = a ^ (-3 : ℝ) * Real.log a := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nn hg_lim, zero_sub]; dsimp only [g]; ring
  have hcongr :
      Set.EqOn logParetoDensity (fun x ↦ ((1 / 2) * Real.exp 3) * g' x) (Set.Ioi a) :=
    fun x hx ↦ by
      have hx_pos : 0 < x := ha_pos.trans hx
      have hx_ge : Real.exp 1 ≤ x := ha.trans hx.le
      simp only [logParetoDensity, abs_of_pos hx_pos, hx_ge, ↓reduceIte, g']; ring
  refine ⟨IntegrableOn.congr_fun (hint_g'.const_mul _) hcongr.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, heq_g']; ring

private lemma integrableOn_Iio_neg_logParetoDensity {a : ℝ} (ha : Real.exp 1 ≤ a) :
    IntegrableOn logParetoDensity (Set.Iio (-a)) volume ∧
      ∫ x in Set.Iio (-a), logParetoDensity x =
        (1 / 2) * Real.exp 3 * a ^ (-3 : ℝ) * Real.log a := by
  have ⟨hint_pos, hint_val⟩ := integrableOn_Ioi_logParetoDensity ha
  have ⟨hint_neg, hval_neg⟩ := integrableOn_Iio_neg_of_even logParetoDensity_neg hint_pos
  exact ⟨hint_neg, hval_neg.trans hint_val⟩

private def logParetoMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (logParetoDensity x))

private lemma integrable_logParetoDensity :
    Integrable logParetoDensity volume ∧ ∫ x, logParetoDensity x = 1 := by
  let e : ℝ := Real.exp 1
  have ⟨hint_pos, hval_pos⟩ := integrableOn_Ioi_logParetoDensity (le_rfl : e ≤ e)
  have ⟨hint_all, hval_all⟩ := integrable_of_even_Ioi (Real.exp_pos 1).le
    logParetoDensity_neg (fun _ hx ↦ logParetoDensity_eq_zero_of_abs_lt hx) hint_pos
  have he_val : (1 / 2 : ℝ) * Real.exp 3 * e ^ (-3 : ℝ) * Real.log e = 1 / 2 := by
    dsimp only [e]
    rw [Real.log_exp 1, mul_one, ← Real.exp_mul, one_mul, mul_assoc, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, mul_one]
  refine ⟨hint_all, ?_⟩
  rw [hval_all, hval_pos, he_val]; norm_num

private lemma isProbabilityMeasure_logPareto : IsProbabilityMeasure logParetoMeasure := by
  refine ⟨?_⟩
  have ⟨hint, hval⟩ := integrable_logParetoDensity
  have hnn : 0 ≤ᵐ[volume] logParetoDensity := ae_of_all _ logParetoDensity_nonneg
  rw [logParetoMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, hval, ENNReal.ofReal_one]

private lemma integrable_rpow_logParetoMeasure :
    Integrable (fun x : ℝ ↦ |x| ^ (5 / 2 : ℝ)) logParetoMeasure := by
  have : IsProbabilityMeasure logParetoMeasure := isProbabilityMeasure_logPareto
  rw [logParetoMeasure, TauCeti.Probability.integrable_withDensity_ofReal_iff
    measurable_logParetoDensity.aemeasurable (ae_of_all _ logParetoDensity_nonneg)]
  let f : ℝ → ℝ := fun x ↦ logParetoDensity x * |x| ^ (5 / 2 : ℝ)
  change Integrable f volume
  let e : ℝ := Real.exp 1
  have he_pos : 0 < e := Real.exp_pos 1
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ (6 * Real.exp 3) * x ^ (-5 / 4 : ℝ))
      (Set.Ioi e) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 4 : ℝ) < -1) he_pos).const_mul _
  have hint_pos : IntegrableOn f (Set.Ioi e) volume := by
    refine hint_rpow.mono' ?_ ?_
    · exact ((measurable_logParetoDensity.mul (continuous_abs.measurable.pow_const
        (5 / 2 : ℝ))).aestronglyMeasurable).restrict
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx ↦ ?_
      have hx_pos : 0 < x := he_pos.trans hx
      have hlog_bd : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_rpow_div hx_pos.le (by norm_num : (0 : ℝ) < 1 / 4); linarith
      have hlog_ge : 1 ≤ Real.log x := by
        rw [← Real.log_exp 1]; exact Real.log_le_log he_pos (hx.le : e ≤ x)
      rw [Real.norm_of_nonneg (mul_nonneg (logParetoDensity_nonneg x)
        (Real.rpow_nonneg (abs_nonneg _) _))]
      have hx_ge : e ≤ |x| := (hx.le : e ≤ x).trans_eq (abs_of_pos hx_pos).symm
      dsimp only [f, logParetoDensity]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx_ge h), abs_of_pos hx_pos]
      have hfac : 3 * Real.log x - 1 ≤ 12 * x ^ (1 / 4 : ℝ) := by linarith
      have hrpow_eq :
          x ^ (-4 : ℝ) * (x ^ (1 / 4 : ℝ) * x ^ (5 / 2 : ℝ)) = x ^ (-5 / 4 : ℝ) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; norm_num
      calc (1 / 2) * Real.exp 3 * x ^ (-4 : ℝ) * (3 * Real.log x - 1) * x ^ (5 / 2 : ℝ)
          ≤ (1 / 2) * Real.exp 3 * x ^ (-4 : ℝ) * (12 * x ^ (1 / 4 : ℝ)) *
              x ^ (5 / 2 : ℝ) := by gcongr
        _ = (6 * Real.exp 3) * (x ^ (-4 : ℝ) * (x ^ (1 / 4 : ℝ) * x ^ (5 / 2 : ℝ))) := by ring
        _ = (6 * Real.exp 3) * x ^ (-5 / 4 : ℝ) := by rw [hrpow_eq]
  exact (integrable_of_even_Ioi he_pos.le
    (fun x ↦ by simp only [f, logParetoDensity_neg, abs_neg])
    (fun x hx ↦ by simp [f, logParetoDensity_eq_zero_of_abs_lt hx]) hint_pos).1

private lemma integral_id_logParetoMeasure : ∫ x : ℝ, x ∂logParetoMeasure = 0 := by
  have : IsProbabilityMeasure logParetoMeasure := isProbabilityMeasure_logPareto
  rw [logParetoMeasure, TauCeti.Probability.integral_withDensity_ofReal
    measurable_logParetoDensity.aemeasurable (ae_of_all _ logParetoDensity_nonneg)]
  let m : MeasurableEmbedding fun x : ℝ ↦ -x :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp m
    (fun x : ℝ ↦ logParetoDensity x * x)
  have heq : (∫ x : ℝ, logParetoDensity x * x) = -∫ x : ℝ, logParetoDensity x * x := by
    calc ∫ x : ℝ, logParetoDensity x * x
        = ∫ x : ℝ, logParetoDensity (-x) * (-x) := hcomp.symm
      _ = ∫ x : ℝ, -(logParetoDensity x * x) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by simp only [logParetoDensity_neg, mul_neg])
      _ = -∫ x : ℝ, logParetoDensity x * x := integral_neg _
  simp only [smul_eq_mul]; linarith

private lemma hasSubCubicMoment_logParetoMeasure :
    HasSubCubicMoment id logParetoMeasure (1 / 2) := by
  have : IsProbabilityMeasure logParetoMeasure := isProbabilityMeasure_logPareto
  have hrpow := integrable_rpow_logParetoMeasure
  have hmean : logParetoMeasure[id] = 0 := integral_id_logParetoMeasure
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) logParetoMeasure := by
    refine ((integrable_const (1 : ℝ)).add hrpow).mono'
      (measurable_id.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
    rcases le_or_gt |x| 1 with hle | hgt
    · have h2 : |x| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hle (n := 2)
      have h52 : 0 ≤ |x| ^ (5 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      linarith
    · have h2 : |x| ^ 2 ≤ |x| ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_natCast |x| 2, Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_le hgt.le (by norm_num)
      linarith
  have hae_ge : ∀ᵐ x ∂logParetoMeasure, (1 : ℝ) ≤ x ^ 2 := by
    rw [logParetoMeasure, ae_withDensity_iff (measurable_logParetoDensity.ennreal_ofReal)]
    refine ae_of_all _ fun x hx ↦ ?_
    have hnot : ¬ |x| < Real.exp 1 := fun hlt ↦ by
      simp [logParetoDensity, not_le.mpr hlt] at hx
    rw [← sq_abs]
    exact one_le_pow₀ ((Real.one_lt_exp_iff.mpr zero_lt_one).le.trans (not_lt.mp hnot))
  have hvar_pos : 0 < Var[id; logParetoMeasure] := by
    rw [variance_eq_integral aemeasurable_id, hmean]
    simp only [id_eq, sub_zero]
    have hle : (1 : ℝ) ≤ ∫ x : ℝ, x ^ 2 ∂logParetoMeasure := by
      calc (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂logParetoMeasure := by
            simp [integral_const, probReal_univ]
        _ ≤ ∫ x : ℝ, x ^ 2 ∂logParetoMeasure :=
            integral_mono_ae (integrable_const _) hsq hae_ge
    linarith
  refine hasSubCubicMoment_iff.mpr ⟨by norm_num, by norm_num, aemeasurable_id, ?_, hvar_pos⟩
  simpa only [id_eq, integral_id_logParetoMeasure, sub_zero,
    show (2 + 1 / 2 : ℝ) = 5 / 2 by norm_num] using hrpow

private lemma measureReal_abs_gt_logParetoMeasure {x : ℝ} (hx : Real.exp 1 ≤ x) :
    logParetoMeasure.real {y : ℝ | x < |y|} = Real.exp 3 * x ^ (-3 : ℝ) * Real.log x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have ⟨hint_pos, hval_pos⟩ := integrableOn_Ioi_logParetoDensity hx
  have ⟨hint_neg, hval_neg⟩ := integrableOn_Iio_neg_logParetoDensity hx
  have hsplit : {y : ℝ | x < |y|} = Set.Iio (-x) ∪ Set.Ioi x := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs, lt_neg]
    exact or_comm
  have hdisj : Disjoint (Set.Iio (-x)) (Set.Ioi x) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Set.mem_Iio] at h1; rw [Set.mem_Ioi] at h2; linarith
  have : IsProbabilityMeasure logParetoMeasure := isProbabilityMeasure_logPareto
  rw [hsplit, measureReal_union hdisj measurableSet_Ioi, logParetoMeasure,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ logParetoDensity_nonneg) measurableSet_Iio hint_neg.aemeasurable,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ logParetoDensity_nonneg) measurableSet_Ioi hint_pos.aemeasurable,
    hval_neg, hval_pos]
  ring

/-- Counterexample showing that a regularly varying tail of index $\alpha > 2 + \delta$ does not
in general yield an $O(R^{-(\alpha - (2 + \delta))})$ tail remainder bound when the slowly varying
factor $L(x)$ is unbounded: the symmetric log-Pareto law $\mu$ with density
$\frac{1}{2} e^3 |x|^{-4} (3\log|x| - 1)\mathbf{1}_{\{|x| \ge e\}}$ is a Borel probability
measure satisfying `HasSubCubicMoment id μ (1 / 2)` and `HasPaperRegVarTail μ 3`, yet
`tailRemainder abs id μ (1 / 2) R ≥ exp 3 * R ^ (-1 / 2 : ℝ) * Real.log R` for all `R ≥ exp 1`,
exceeding `K * R ^ (-1 / 2 : ℝ)` for every `K`. -/
theorem exists_hasPaperRegVarTail_not_tailRemainder_le :
    ∃ μ : Measure ℝ,
      IsProbabilityMeasure μ ∧
      HasSubCubicMoment id μ (1 / 2) ∧
      HasPaperRegVarTail μ 3 ∧
      ∀ K R₀ : ℝ, ∃ R ≥ R₀, 0 < R ∧
        K * R ^ (-1 / 2 : ℝ) < tailRemainder abs id μ (1 / 2) R := by
  have hprob := isProbabilityMeasure_logPareto
  have hsub := hasSubCubicMoment_logParetoMeasure
  have hrpow := integrable_rpow_logParetoMeasure
  let L : ℝ → ℝ := fun x ↦ Real.exp 3 * max 0 (Real.log x)
  have hL_nn : ∀ x : ℝ, 0 ≤ L x := fun x ↦ mul_nonneg (Real.exp_pos 3).le (le_max_left _ _)
  have hL_sv : Asymptotics.IsSlowlyVarying L := by
    have h1 : Asymptotics.IsSlowlyVarying (fun x : ℝ ↦ Real.exp 3 * Real.log x) :=
      Asymptotics.isSlowlyVarying_log.const_mul (Real.exp_pos 3)
    refine h1.congr ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [L]; rw [max_eq_right (Real.log_nonneg hx)]
  have hL_eq : ∀ᶠ x in atTop, logParetoMeasure.real {y : ℝ | x < |y|} = x ^ (-3 : ℝ) * L x := by
    refine (eventually_ge_atTop (Real.exp 1)).mono fun x hx ↦ ?_
    have h1 : 1 ≤ x := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hx
    rw [measureReal_abs_gt_logParetoMeasure hx]
    dsimp only [L]; rw [max_eq_right (Real.log_nonneg h1)]; ring
  have hRV : HasPaperRegVarTail logParetoMeasure 3 :=
    hasPaperRegVarTail_iff.mpr ⟨hprob, by norm_num, L, hL_nn, hL_sv, hL_eq⟩
  refine ⟨logParetoMeasure, hprob, hsub, hRV, fun K R₀ ↦ ?_⟩
  let R : ℝ := max (Real.exp 1) (max R₀ (Real.exp (K * Real.exp (-3) + 1)))
  have hR_e : Real.exp 1 ≤ R := le_max_left _ _
  have hR_R0 : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_exp : Real.exp (K * Real.exp (-3) + 1) ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hR_pos : 0 < R := (Real.exp_pos 1).trans_le hR_e
  refine ⟨R, hR_R0, hR_pos, ?_⟩
  have hmarkov : R ^ (5 / 2 : ℝ) * logParetoMeasure.real {y : ℝ | R < |y|} ≤
      tailRemainder abs id logParetoMeasure (1 / 2) R := by
    rw [tailRemainder_def]
    have hS_meas : MeasurableSet {y : ℝ | R < |y|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hpt : ∀ y : ℝ, {y' : ℝ | R < |y'|}.indicator (fun _ ↦ R ^ (5 / 2 : ℝ)) y ≤
        {y' : ℝ | R < |y'|}.indicator
          (fun z ↦ |z - logParetoMeasure[id]| ^ (2 + 1 / 2 : ℝ)) y := fun y ↦ by
      by_cases hm : y ∈ ({y' : ℝ | R < |y'|} : Set ℝ)
      · have hm' : R < |y| := hm
        simp only [Set.indicator_of_mem hm, id_eq, integral_id_logParetoMeasure, sub_zero,
          show (2 + 1 / 2 : ℝ) = 5 / 2 by norm_num]
        exact Real.rpow_le_rpow hR_pos.le hm'.le (by norm_num)
      · simp [Set.indicator_of_notMem hm]
    have hint_lhs : Integrable
        (fun y : ℝ ↦ {y' : ℝ | R < |y'|}.indicator (fun _ ↦ R ^ (5 / 2 : ℝ)) y)
        logParetoMeasure := (integrable_const _).indicator hS_meas
    have hint_rhs : Integrable
        (fun y : ℝ ↦ {y' : ℝ | R < |y'|}.indicator
          (fun z ↦ |z - logParetoMeasure[id]| ^ (2 + 1 / 2 : ℝ)) y) logParetoMeasure := by
      have h52 : Integrable (fun y : ℝ ↦ |y - logParetoMeasure[id]| ^ (2 + 1 / 2 : ℝ))
          logParetoMeasure := by
        simpa only [id_eq, integral_id_logParetoMeasure, sub_zero,
          show (2 + 1 / 2 : ℝ) = 5 / 2 by norm_num] using hrpow
      exact h52.indicator hS_meas
    have hm := integral_mono hint_lhs hint_rhs hpt
    rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm] at hm
    exact hm
  have hlog_gt : K * Real.exp (-3) < Real.log R := by
    have hle := Real.log_le_log (Real.exp_pos _) hR_exp
    rw [Real.log_exp] at hle; linarith
  have heq : R ^ (5 / 2 : ℝ) * logParetoMeasure.real {y : ℝ | R < |y|} =
      Real.exp 3 * R ^ (-1 / 2 : ℝ) * Real.log R := by
    rw [measureReal_abs_gt_logParetoMeasure hR_e,
      show R ^ (5 / 2 : ℝ) * (Real.exp 3 * R ^ (-3 : ℝ) * Real.log R) =
        Real.exp 3 * (R ^ (5 / 2 : ℝ) * R ^ (-3 : ℝ)) * Real.log R by ring,
      ← Real.rpow_add hR_pos, show (5 / 2 + -3 : ℝ) = -1 / 2 by norm_num]
  have hstrict : K * R ^ (-1 / 2 : ℝ) < Real.exp 3 * R ^ (-1 / 2 : ℝ) * Real.log R := by
    have hK_eq :
        K * R ^ (-1 / 2 : ℝ) = Real.exp 3 * R ^ (-1 / 2 : ℝ) * (K * Real.exp (-3)) := by
      calc K * R ^ (-1 / 2 : ℝ)
          = K * (Real.exp 3 * Real.exp (-3)) * R ^ (-1 / 2 : ℝ) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = Real.exp 3 * R ^ (-1 / 2 : ℝ) * (K * Real.exp (-3)) := by ring
    rw [hK_eq]
    exact mul_lt_mul_of_pos_left hlog_gt
      (mul_pos (Real.exp_pos 3) (Real.rpow_pos_of_pos hR_pos (-1 / 2)))
  linarith

private lemma lintegral_tail_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_aem : AEMeasurable Z P)
    {p γ C₁ T₁ u : ℝ} (hp : 0 < p) (hγ : p < γ) (hC₁ : 0 < C₁) (hT₁ : 0 < T₁) (hu : T₁ ≤ u)
    (htail : ∀ t ≥ T₁, P.real {ω | t < Z ω} ≤ C₁ * t ^ (-γ)) :
    (∫⁻ ω, ENNReal.ofReal (if u < Z ω then Z ω ^ p else 0) ∂P) ≤
      ENNReal.ofReal (C₁ * (1 + p / (γ - p)) * u ^ (-(γ - p))) := by
  have hu_pos : 0 < u := hT₁.trans_le hu
  let g : ℝ → ℝ := fun t ↦ if u < t then p * t ^ (p - 1) else 0
  have hg_nn : ∀ t > 0, 0 ≤ g t := fun t ht ↦ by
    dsimp only [g]; split_ifs
    · exact mul_nonneg hp.le (Real.rpow_nonneg ht.le _)
    · exact le_rfl
  have hg_intble : ∀ t > 0, IntervalIntegrable g volume 0 t := fun t ht ↦ by
    rcases le_or_gt t u with htu | hut
    · refine (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (0 : ℝ)) volume 0 t).congr
        fun s hs ↦ ?_
      rw [Set.uIoc_of_le ht.le] at hs; simp [g, not_lt.mpr (hs.2.trans htu)]
    · have h1 : IntervalIntegrable g volume 0 u := by
        refine (intervalIntegrable_const :
          IntervalIntegrable (fun _ ↦ (0 : ℝ)) volume 0 u).congr fun s hs ↦ ?_
        rw [Set.uIoc_of_le hu_pos.le] at hs; simp [g, not_lt.mpr hs.2]
      have h2 : IntervalIntegrable g volume u t := by
        have hcont : ContinuousOn (fun s : ℝ ↦ p * s ^ (p - 1)) (Set.uIcc u t) := by
          rw [Set.uIcc_of_le hut.le]
          refine ContinuousOn.mul continuousOn_const (ContinuousOn.rpow continuousOn_id
            continuousOn_const fun s hs ↦ Or.inl (hu_pos.trans_le hs.1).ne')
        refine hcont.intervalIntegrable.congr fun s hs ↦ ?_
        rw [Set.uIoc_of_le hut.le] at hs; simp [g, hs.1]
      exact h1.trans h2
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul P (ae_of_all _ hZ_nn) hZ_aem hg_intble
    (ae_restrict_of_forall_mem measurableSet_Ioi hg_nn)
  have hpt_split (ω : Ω) : (if u < Z ω then Z ω ^ p else 0) =
      (if u < Z ω then u ^ p else 0) + ∫ t in (0 : ℝ)..Z ω, g t := by
    rcases le_or_gt (Z ω) u with hle | hgt
    · have hz : ∫ t in (0 : ℝ)..Z ω, g t = 0 := by
        have heq : ∫ t in (0 : ℝ)..Z ω, g t = ∫ _ in (0 : ℝ)..Z ω, (0 : ℝ) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le (hZ_nn ω)] at ht; simp [g, not_lt.mpr (ht.2.trans hle)]
        rw [heq, intervalIntegral.integral_zero]
      simp [not_lt.mpr hle, hz]
    · have h1 : ∫ t in (0 : ℝ)..u, g t = 0 := by
        have heq : ∫ t in (0 : ℝ)..u, g t = ∫ _ in (0 : ℝ)..u, (0 : ℝ) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [Set.uIcc_of_le hu_pos.le] at ht; simp [g, not_lt.mpr ht.2]
        rw [heq, intervalIntegral.integral_zero]
      have h2 : ∫ t in u..Z ω, g t = Z ω ^ p - u ^ p := by
        have hid : ∫ t in u..Z ω, g t = ∫ t in u..Z ω, p * t ^ (p - 1) := by
          refine intervalIntegral.integral_congr_ae ?_
          rw [ae_iff]
          have hsub : {t : ℝ | t ∈ Set.uIoc u (Z ω) ∧ ¬ g t = p * t ^ (p - 1)} ⊆ ∅ := by
            rintro t ⟨ht, hne⟩
            rw [Set.uIoc_of_le hgt.le] at ht; exact hne (by simp [g, ht.1])
          simp [Set.subset_empty_iff.mp hsub]
        rw [hid]
        have hd : ∀ t ∈ Set.uIcc u (Z ω),
            HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t := fun t ht ↦ by
          rw [Set.uIcc_of_le hgt.le] at ht
          exact Real.hasDerivAt_rpow_const (Or.inl (hu_pos.trans_le ht.1).ne')
        have hint_p : IntervalIntegrable (fun t : ℝ ↦ p * t ^ (p - 1)) volume u (Z ω) := by
          have hcont : ContinuousOn (fun t : ℝ ↦ p * t ^ (p - 1)) (Set.uIcc u (Z ω)) := by
            rw [Set.uIcc_of_le hgt.le]
            refine ContinuousOn.mul continuousOn_const (ContinuousOn.rpow continuousOn_id
              continuousOn_const fun t ht ↦ Or.inl (hu_pos.trans_le ht.1).ne')
          exact hcont.intervalIntegrable
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_p
      have hsplit_int : ∫ t in (0 : ℝ)..Z ω, g t = (∫ t in (0 : ℝ)..u, g t) +
          ∫ t in u..Z ω, g t :=
        (intervalIntegral.integral_add_adjacent_intervals (hg_intble u hu_pos)
          ((hg_intble (Z ω) (hu_pos.trans hgt)).symm.trans (hg_intble u hu_pos)).symm).symm
      rw [hsplit_int, h1, h2]
      simp only [hgt, ↓reduceIte]; ring
  have hterm1 : (∫⁻ ω, ENNReal.ofReal (if u < Z ω then u ^ p else 0) ∂P) ≤
      ENNReal.ofReal (C₁ * u ^ (-(γ - p))) := by
    let S : Set Ω := {ω | u < Z ω}
    have hS_m : NullMeasurableSet S P :=
      hZ_aem.nullMeasurableSet_preimage (measurableSet_Ioi : MeasurableSet (Set.Ioi u))
    have hind : (fun ω ↦ ENNReal.ofReal (if u < Z ω then u ^ p else 0)) =
        S.indicator (fun _ ↦ ENNReal.ofReal (u ^ p)) := by
      ext ω; by_cases hm : u < Z ω <;> simp [S, hm]
    rw [hind, lintegral_indicator₀ hS_m, lintegral_const, Measure.restrict_apply_univ]
    have hP_le : P S ≤ ENNReal.ofReal (C₁ * u ^ (-γ)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P S)]; exact ENNReal.ofReal_le_ofReal (htail u hu)
    calc ENNReal.ofReal (u ^ p) * P S
        ≤ ENNReal.ofReal (u ^ p) * ENNReal.ofReal (C₁ * u ^ (-γ)) := mul_le_mul_right hP_le _
      _ = ENNReal.ofReal (u ^ p * (C₁ * u ^ (-γ))) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg hu_pos.le _)).symm
      _ = ENNReal.ofReal (C₁ * u ^ (-(γ - p))) := by
          congr 1; rw [mul_left_comm, ← Real.rpow_add hu_pos]; congr 2; ring
  have hterm2 : (∫⁻ t in Set.Ioi 0, P {ω | t < Z ω} * ENNReal.ofReal (g t)) ≤
      ENNReal.ofReal (C₁ * (p / (γ - p)) * u ^ (-(γ - p))) := by
    have hmono_pt : ∫⁻ t in Set.Ioi 0, P {ω | t < Z ω} * ENNReal.ofReal (g t) ≤
        ∫⁻ t in Set.Ioi 0,
          (Set.Ioi u).indicator (fun t ↦ ENNReal.ofReal (C₁ * p * t ^ (p - 1 - γ))) t := by
      refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
      by_cases htu : u < t
      · rw [Set.indicator_of_mem htu]
        have ht_ge : T₁ ≤ t := hu.trans htu.le
        have hP_le : P {ω | t < Z ω} ≤ ENNReal.ofReal (C₁ * t ^ (-γ)) := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
          exact ENNReal.ofReal_le_ofReal (htail t ht_ge)
        calc P {ω | t < Z ω} * ENNReal.ofReal (g t)
            ≤ ENNReal.ofReal (C₁ * t ^ (-γ)) * ENNReal.ofReal (p * t ^ (p - 1)) := by
              simp only [g, htu, ↓reduceIte]; exact mul_le_mul_left hP_le _
          _ = ENNReal.ofReal (C₁ * t ^ (-γ) * (p * t ^ (p - 1))) :=
              (ENNReal.ofReal_mul (mul_nonneg hC₁.le (Real.rpow_nonneg (hT₁.trans_le ht_ge).le
                _))).symm
          _ = ENNReal.ofReal (C₁ * p * t ^ (p - 1 - γ)) := by
              congr 1
              rw [mul_assoc C₁, mul_left_comm (t ^ (-γ)), ← mul_assoc,
                ← Real.rpow_add (hT₁.trans_le ht_ge)]
              congr 2; ring
      · simp [g, htu]
    have hind_eq :
        ∫⁻ t in Set.Ioi 0,
          (Set.Ioi u).indicator (fun t ↦ ENNReal.ofReal (C₁ * p * t ^ (p - 1 - γ))) t =
        ∫⁻ t in Set.Ioi u, ENNReal.ofReal (C₁ * p * t ^ (p - 1 - γ)) := by
      rw [← lintegral_indicator measurableSet_Ioi, Set.indicator_indicator,
        Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi hu_pos.le),
        lintegral_indicator measurableSet_Ioi]
    let H : ℝ → ℝ := fun t ↦ -(C₁ * p / (γ - p)) * t ^ (-(γ - p))
    have hH_deriv : ∀ t ∈ Set.Ici u, HasDerivAt H (C₁ * p * t ^ (p - 1 - γ)) t := fun t ht ↦ by
      have ht_pos : 0 < t := hu_pos.trans_le ht
      refine ((Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
        (p := -(γ - p))).const_mul (-(C₁ * p / (γ - p)))).congr_deriv ?_
      have hne : γ - p ≠ 0 := sub_ne_zero.mpr hγ.ne'
      rw [show -(γ - p) - 1 = p - 1 - γ by ring]; field_simp [hne]
    have hH'_nn : ∀ t ∈ Set.Ioi u, 0 ≤ C₁ * p * t ^ (p - 1 - γ) := fun t ht ↦
      mul_nonneg (mul_nonneg hC₁.le hp.le) (Real.rpow_nonneg (hu_pos.trans ht).le _)
    have hH_lim : Tendsto H atTop (𝓝 0) := by
      have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).const_mul (-(C₁ * p / (γ - p)))
      simpa only [mul_zero] using hlim
    have hint_rhs : IntegrableOn (fun t ↦ C₁ * p * t ^ (p - 1 - γ)) (Set.Ioi u) volume :=
      integrableOn_Ioi_deriv_of_nonneg' hH_deriv hH'_nn hH_lim
    have heq_rhs : ∫ t in Set.Ioi u, C₁ * p * t ^ (p - 1 - γ) =
        C₁ * (p / (γ - p)) * u ^ (-(γ - p)) := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hH_deriv hH'_nn hH_lim, zero_sub]
      dsimp only [H]; ring
    have hnn_rhs : ∀ᵐ t ∂(volume.restrict (Set.Ioi u)), 0 ≤ C₁ * p * t ^ (p - 1 - γ) :=
      ae_restrict_of_forall_mem measurableSet_Ioi hH'_nn
    calc ∫⁻ t in Set.Ioi 0, P {ω | t < Z ω} * ENNReal.ofReal (g t)
        ≤ ∫⁻ t in Set.Ioi u, ENNReal.ofReal (C₁ * p * t ^ (p - 1 - γ)) :=
          hmono_pt.trans_eq hind_eq
      _ = ENNReal.ofReal (∫ t in Set.Ioi u, C₁ * p * t ^ (p - 1 - γ)) :=
          (ofReal_integral_eq_lintegral_ofReal hint_rhs hnn_rhs).symm
      _ = ENNReal.ofReal (C₁ * (p / (γ - p)) * u ^ (-(γ - p))) := by rw [heq_rhs]
  have hsum_lintegral :
      ∫⁻ ω, ENNReal.ofReal (if u < Z ω then Z ω ^ p else 0) ∂P ≤
        (∫⁻ ω, ENNReal.ofReal (if u < Z ω then u ^ p else 0) ∂P) +
          ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..Z ω, g t) ∂P := by
    have hle_pt : ∀ ω, ENNReal.ofReal (if u < Z ω then Z ω ^ p else 0) ≤
        ENNReal.ofReal (if u < Z ω then u ^ p else 0) +
          ENNReal.ofReal (∫ t in (0 : ℝ)..Z ω, g t) := fun ω ↦ by
      rw [hpt_split ω]; exact ENNReal.ofReal_add_le
    have haem1 : AEMeasurable (fun ω ↦ ENNReal.ofReal (if u < Z ω then u ^ p else 0)) P :=
      ((Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const).ennreal_ofReal).comp_aemeasurable hZ_aem
    exact (lintegral_mono hle_pt).trans_eq (lintegral_add_left' haem1 _)
  have hadd : ENNReal.ofReal (C₁ * u ^ (-(γ - p))) +
      ENNReal.ofReal (C₁ * (p / (γ - p)) * u ^ (-(γ - p))) =
      ENNReal.ofReal (C₁ * (1 + p / (γ - p)) * u ^ (-(γ - p))) := by
    rw [← ENNReal.ofReal_add (mul_nonneg hC₁.le (Real.rpow_nonneg hu_pos.le _))
      (mul_nonneg (mul_nonneg hC₁.le (div_nonneg hp.le (sub_pos.mpr hγ).le))
        (Real.rpow_nonneg hu_pos.le _))]
    congr 1; ring
  calc ∫⁻ ω, ENNReal.ofReal (if u < Z ω then Z ω ^ p else 0) ∂P
      ≤ (∫⁻ ω, ENNReal.ofReal (if u < Z ω then u ^ p else 0) ∂P) +
          ∫⁻ t in Set.Ioi 0, P {ω | t < Z ω} * ENNReal.ofReal (g t) := by
        simpa only [hlayer] using hsum_lintegral
    _ ≤ ENNReal.ofReal (C₁ * u ^ (-(γ - p))) +
          ENNReal.ofReal (C₁ * (p / (γ - p)) * u ^ (-(γ - p))) := add_le_add hterm1 hterm2
    _ = ENNReal.ofReal (C₁ * (1 + p / (γ - p)) * u ^ (-(γ - p))) := hadd

/-- Tail-remainder power decay under an eventual power-law bound on the two-sided tail of
`P.map X`: if `(P.map X).real {y | x < |y|} ≤ C₀ * x ^ (-γ)` eventually with `γ > 2 + δ > 2`, and
`h` is a regular locally bounded exhaustion, then
`tailRemainder h X P δ R ≤ K * R ^ (-(γ - (2 + δ)))` for all sufficiently large `R`. -/
theorem tailRemainder_le_of_tail_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {h : ℝ → ℝ} {c₁ c₂ t₀ δ γ C₀ : ℝ}
    (hC₀ : 0 < C₀) (hγ : 2 + δ < γ) (hδ0 : 0 < δ)
    (hh : IsRegularExhaustion h c₁ c₂ t₀) (hlb : IsLocallyBoundedExhaustion h)
    (hX : Integrable X P)
    (htail : ∀ᶠ x in atTop, (P.map X).real {y : ℝ | x < |y|} ≤ C₀ * x ^ (-γ)) :
    ∃ K > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
      tailRemainder h X P δ R ≤ K * R ^ (-(γ - (2 + δ))) := by
  obtain ⟨hh_meas, _, _, _, hc₂, ht₀, hh_bd⟩ := isRegularExhaustion_iff.mp hh
  let μ : ℝ := P[X]
  let B : ℝ := sSup (h '' Set.Icc (-t₀) t₀)
  let p : ℝ := 2 + δ
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hγ_pos : 0 < γ := hp_pos.trans hγ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp htail
  let T₁ : ℝ := max 1 (max (2 * |μ|) (2 * T₀))
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le (le_max_left _ _)
  let C₁ : ℝ := C₀ * (2 : ℝ) ^ γ
  have hC₁_pos : 0 < C₁ := mul_pos hC₀ (Real.rpow_pos_of_pos two_pos γ)
  have hZ_tail : ∀ t ≥ T₁, P.real {ω | t < |X ω - μ|} ≤ C₁ * t ^ (-γ) := fun t ht ↦ by
    have ht_μ : 2 * |μ| ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
    have ht_T₀ : 2 * T₀ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
    have ht_pos : 0 < t := hT₁_pos.trans_le ht
    have hsub_set : {ω : Ω | t < |X ω - μ|} ⊆ {ω : Ω | t / 2 < |X ω|} := fun ω hω ↦ by
      change t < |X ω - μ| at hω; change t / 2 < |X ω|
      have htri : |X ω - μ| ≤ |X ω| + |μ| := abs_sub _ _; linarith
    have hle_map : P.real {ω | t < |X ω - μ|} ≤ (P.map X).real {y : ℝ | t / 2 < |y|} := by
      simp only [Measure.real, Measure.map_apply_of_aemeasurable hX.aemeasurable
        (measurableSet_lt measurable_const continuous_abs.measurable)]
      exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub_set)
    have hmap_bd : (P.map X).real {y : ℝ | t / 2 < |y|} ≤ C₀ * (t / 2) ^ (-γ) :=
      hT₀ (t / 2) (by linarith)
    have hrpow_eq : (t / 2) ^ (-γ) = (2 : ℝ) ^ γ * t ^ (-γ) := by
      rw [Real.div_rpow ht_pos.le (by norm_num), Real.rpow_neg ht_pos.le,
        Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm]
    calc P.real {ω | t < |X ω - μ|} ≤ C₀ * (t / 2) ^ (-γ) := hle_map.trans hmap_bd
      _ = C₁ * t ^ (-γ) := by rw [hrpow_eq]; dsimp only [C₁]; ring
  let K : ℝ := C₁ * (1 + p / (γ - p)) * (2 * c₂) ^ (γ - p)
  have hK_pos : 0 < K :=
    mul_pos (mul_pos hC₁_pos (by positivity [sub_pos.mpr hγ]))
      (Real.rpow_pos_of_pos (by positivity) _)
  let R₀ : ℝ := max 1 (max (max (B + 1) (2 * c₂ * |μ|)) (2 * c₂ * T₁))
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K, hK_pos, R₀, hR₀_pos, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := hR₀_pos.trans_le hR
  have hR_B : B + 1 ≤ R :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hR
  have hR_μ : 2 * c₂ * |μ| ≤ R :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hR
  have hR_T₁ : 2 * c₂ * T₁ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  let u : ℝ := (2 * c₂)⁻¹ * R
  have hu_ge : T₁ ≤ u := by
    rw [show u = R / (2 * c₂) from inv_mul_eq_div _ _]
    exact (le_div_iff₀' (by positivity)).mpr hR_T₁
  have hu_pos : 0 < u := hT₁_pos.trans_le hu_ge
  let Z : Ω → ℝ := fun ω ↦ |X ω - μ|
  let f : Ω → ℝ := fun ω ↦ if u < Z ω then Z ω ^ p else 0
  have hZ_aem : AEMeasurable Z P :=
    continuous_abs.measurable.comp_aemeasurable (hX.aemeasurable.sub_const _)
  have hf_aem : AEMeasurable f P :=
    ((measurable_id.pow_const p).ite (measurableSet_lt measurable_const measurable_id)
      measurable_const).comp_aemeasurable hZ_aem
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ by
    dsimp only [f]; split_ifs <;> [exact Real.rpow_nonneg (abs_nonneg _) _; exact le_rfl]
  have hf_lin := lintegral_tail_rpow_le (fun _ ↦ abs_nonneg _) hZ_aem hp_pos hγ hC₁_pos hT₁_pos
    hu_ge hZ_tail
  have hf_int : Integrable f P :=
    ⟨hf_aem.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)).mpr
      (hf_lin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hf_bd : ∫ ω, f ω ∂P ≤ C₁ * (1 + p / (γ - p)) * u ^ (-(γ - p)) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC₁_pos.le (by positivity))
      (Real.rpow_nonneg hu_pos.le _)),
      ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
    exact hf_lin
  have hsub_ind : ∀ ω, {y : ℝ | R < h y}.indicator (fun y ↦ |y - μ| ^ p) (X ω) ≤ f ω :=
    fun ω ↦ by
      by_cases hm : X ω ∈ ({y : ℝ | R < h y} : Set ℝ)
      · have hm' : R < h (X ω) := hm
        have ht_gt : t₀ < |X ω| := by
          by_contra! hle
          have hle_B : h (X ω) ≤ B :=
            le_csSup (isLocallyBoundedExhaustion_iff.mp hlb t₀ ht₀) ⟨X ω, abs_le.mp hle, rfl⟩
          linarith
        have hX_gt : R / c₂ < |X ω| :=
          (div_lt_iff₀' hc₂).mpr (hm'.trans_le (hh_bd (X ω) ht_gt.le).2)
        have hZ_gt : u < Z ω := by
          have htri : |X ω| ≤ |X ω - μ| + |μ| := by
            simpa only [sub_add_cancel] using abs_add_le (X ω - μ) μ
          have hμ_le : |μ| ≤ R / (2 * c₂) := (le_div_iff₀' (by positivity)).mpr hR_μ
          have hu_eq : u = R / (2 * c₂) := inv_mul_eq_div _ _
          linarith [show R / c₂ - R / (2 * c₂) = R / (2 * c₂) by field_simp [hc₂.ne']; ring]
        simp [Set.indicator_of_mem hm, f, hZ_gt, Z]
      · simp [Set.indicator_of_notMem hm, hf_nn ω]
  have htail_int : Integrable
      (fun ω ↦ {y : ℝ | R < h y}.indicator (fun y ↦ |y - μ| ^ p) (X ω)) P := by
    have hmeas_ind : Measurable ({y : ℝ | R < h y}.indicator (fun y : ℝ ↦ |y - μ| ^ p)) :=
      ((continuous_id.sub continuous_const).abs.rpow_const
        fun _ ↦ Or.inr hp_pos.le).measurable.indicator (measurableSet_lt measurable_const hh_meas)
    refine hf_int.mono' (hmeas_ind.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)]
    exact hsub_ind ω
  have hu_pow : u ^ (-(γ - p)) = (2 * c₂) ^ (γ - p) * R ^ (-(γ - p)) := by
    dsimp only [u]
    rw [Real.mul_rpow (by positivity) hR_pos.le, Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity), inv_inv]
  rw [tailRemainder_def]
  calc ∫ ω, {y : ℝ | R < h y}.indicator (fun y ↦ |y - P[X]| ^ (2 + δ)) (X ω) ∂P
      ≤ ∫ ω, f ω ∂P := integral_mono htail_int hf_int hsub_ind
    _ ≤ C₁ * (1 + p / (γ - p)) * u ^ (-(γ - p)) := hf_bd
    _ = K * R ^ (-(γ - (2 + δ))) := by rw [hu_pow]; dsimp only [K, p]; ring

/-- Sharp tail-remainder repair when the slowly varying factor is eventually bounded above: under
`HasPaperRegVarTail (P.map X) α` with `2 + δ < α`, `0 < δ ≤ 1`, `IsRegularExhaustion`,
`IsLocallyBoundedExhaustion`, `Integrable X P`, and an eventual upper bound
`x ^ α * (P.map X).real {y | x < |y|} ≤ M`, `tailRemainder h X P δ R ≤ K * R ^ (-(α - (2 + δ)))`
for all sufficiently large `R`. -/
theorem tailRemainder_le_of_bounded_slowlyVarying {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {h : ℝ → ℝ} {c₁ c₂ t₀ δ α : ℝ}
    (hRV : HasPaperRegVarTail (P.map X) α) (hα : 2 + δ < α) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hh : IsRegularExhaustion h c₁ c₂ t₀) (hlb : IsLocallyBoundedExhaustion h)
    (hX : Integrable X P)
    (hbdd : ∃ M : ℝ, ∀ᶠ x in atTop, x ^ α * (P.map X).real {y : ℝ | x < |y|} ≤ M) :
    ∃ K > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
      tailRemainder h X P δ R ≤ K * R ^ (-(α - (2 + δ))) := by
  rcases hasPaperRegVarTail_iff.mp hRV with ⟨_, _, L, _, _, hL_eq⟩
  obtain ⟨M, hM⟩ := hbdd
  let C₀ : ℝ := max M 1
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le (le_max_right M 1)
  have htail : ∀ᶠ x in atTop, (P.map X).real {y : ℝ | x < |y|} ≤ C₀ * x ^ (-α) := by
    filter_upwards [hM, hL_eq, eventually_gt_atTop (0 : ℝ)] with x hx hx_eq hx_pos
    have hx_inv : x ^ α * x ^ (-α) = 1 := by
      rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
    have hL_le : L x ≤ C₀ := by
      calc L x = x ^ α * (x ^ (-α) * L x) := by rw [← mul_assoc, hx_inv, one_mul]
        _ = x ^ α * (P.map X).real {y : ℝ | x < |y|} := by rw [hx_eq]
        _ ≤ M := hx
        _ ≤ C₀ := le_max_left M 1
    rw [hx_eq, mul_comm C₀]
    exact mul_le_mul_of_nonneg_left hL_le (Real.rpow_nonneg hx_pos.le (-α))
  exact tailRemainder_le_of_tail_rpow_le hC₀_pos hα hδ0 hh hlb hX htail

/-- Sharp tail-remainder repair via Potter's bound: under `HasPaperRegVarTail (P.map X) α`,
`0 < δ ≤ 1`, `IsRegularExhaustion`, `IsLocallyBoundedExhaustion`, and `Integrable X P`, for every
`0 < ε < α - (2 + δ)` there exist `K > 0` and `R₀ > 0` such that
`tailRemainder h X P δ R ≤ K * R ^ (-(α - (2 + δ) - ε))` for all `R ≥ R₀`. -/
theorem tailRemainder_le_of_hasPaperRegVarTail_potter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {h : ℝ → ℝ} {c₁ c₂ t₀ δ α ε : ℝ}
    (hRV : HasPaperRegVarTail (P.map X) α) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hε0 : 0 < ε) (hε_lt : ε < α - (2 + δ)) (hh : IsRegularExhaustion h c₁ c₂ t₀)
    (hlb : IsLocallyBoundedExhaustion h) (hX : Integrable X P) :
    ∃ K > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
      tailRemainder h X P δ R ≤ K * R ^ (-(α - (2 + δ) - ε)) := by
  rcases hasPaperRegVarTail_iff.mp hRV with ⟨_, _, L, _, hL_sv, hL_eq⟩
  let L₀ : ℝ → ℝ := fun x ↦ x ^ α * (P.map X).real {y : ℝ | x < |y|}
  have htail_anti : Antitone fun x : ℝ ↦ (P.map X).real {y : ℝ | x < |y|} :=
    fun _ _ hab ↦ measureReal_mono fun _ hy ↦ lt_of_le_of_lt hab hy
  have hL₀_meas : Measurable L₀ :=
    (measurable_id.pow_const α).mul htail_anti.measurable
  have hL₀_sv : Asymptotics.IsSlowlyVarying L₀ := by
    refine hL_sv.congr ?_
    filter_upwards [hL_eq, eventually_gt_atTop (0 : ℝ)] with x hx hx_pos
    dsimp only [L₀]
    rw [hx, ← mul_assoc, ← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  obtain ⟨T, hT_pos, hpos_L₀, hpot⟩ :=
    hL₀_sv.exists_potter_bound hL₀_meas one_lt_two hε0
  let C₀ : ℝ := 2 * L₀ T * T ^ (-ε)
  have hC₀_pos : 0 < C₀ :=
    mul_pos (mul_pos two_pos (hpos_L₀ T le_rfl)) (Real.rpow_pos_of_pos hT_pos _)
  have htail : ∀ᶠ x in atTop, (P.map X).real {y : ℝ | x < |y|} ≤ C₀ * x ^ (-(α - ε)) := by
    filter_upwards [eventually_ge_atTop T] with x hx
    have hx_pos : 0 < x := hT_pos.trans_le hx
    have hpot_x := hpot T le_rfl x hx
    have hxT_ge : 1 ≤ x / T := (one_le_div hT_pos).mpr hx
    rw [Asymptotics.max_rpow_eq_of_one_le hxT_ge hε0, Real.div_rpow hx_pos.le hT_pos.le]
      at hpot_x
    have hLx_le : L₀ x ≤ C₀ * x ^ ε := by
      have hmul := (div_le_iff₀ (hpos_L₀ T le_rfl)).mp hpot_x
      calc L₀ x ≤ 2 * (x ^ ε / T ^ ε) * L₀ T := hmul
        _ = C₀ * x ^ ε := by dsimp only [C₀]; rw [Real.rpow_neg hT_pos.le]; ring
    have hx_eq : (P.map X).real {y : ℝ | x < |y|} = x ^ (-α) * L₀ x := by
      dsimp only [L₀]
      rw [← mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    calc (P.map X).real {y : ℝ | x < |y|} = x ^ (-α) * L₀ x := hx_eq
      _ ≤ x ^ (-α) * (C₀ * x ^ ε) :=
          mul_le_mul_of_nonneg_left hLx_le (Real.rpow_nonneg hx_pos.le _)
      _ = C₀ * x ^ (-(α - ε)) := by
          rw [mul_left_comm, ← Real.rpow_add hx_pos]; congr 2; ring
  have hγ : 2 + δ < α - ε := by linarith
  have hres := tailRemainder_le_of_tail_rpow_le hC₀_pos hγ hδ0 hh hlb hX htail
  simpa only [show α - ε - (2 + δ) = α - (2 + δ) - ε by ring] using hres

end Papers.arxiv_2601_04490
