module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon, Jérôme
   Malick, "First-Order Methods for Wasserstein Distributionally Robust Constrained
   Optimization", arXiv:2607.11460 (v2), https://arxiv.org/abs/2607.11460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_11460.Defs

import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Moments.SubGaussian

/-!
# Empirical Risk Minimization Generalization in Finite Decision Sets

Formalization of empirical risk minimization (ERM) uniform convergence and generalization bounds
over finite decision sets (Appendix C) from Villuendas, Besançon, and Malick
(`arXiv:2607.11460v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_11460.trueRisk`, `Papers.arxiv_2607_11460.empRisk`,
  `Papers.arxiv_2607_11460.optTrueRisk`: population risk, empirical risk, and optimal true risk.
* `Papers.arxiv_2607_11460.optTrueRisk_le`,
  `Papers.arxiv_2607_11460.exists_optTrueRisk_eq`: optimality properties of `optTrueRisk`.
* `Papers.arxiv_2607_11460.erm_uniform_convergence`,
  `Papers.arxiv_2607_11460.measurableSet_erm_uniform_convergence`: Hoeffding uniform
  convergence event and probability lower bound.
* `Papers.arxiv_2607_11460.erm_generalization_bound`,
  `Papers.arxiv_2607_11460.erm_generalization_bound_of_identDistrib`: exact finite-set ERM
  generalization bound.
* `Papers.arxiv_2607_11460.erm_generalization_bound_approx`,
  `Papers.arxiv_2607_11460.erm_generalization_bound_approx_of_identDistrib`: `δ`-approximate
  finite-set ERM generalization bound.

## Source correspondence

* `wdro.tex:1312-1353` (`thm:ermgeneralize`): `trueRisk`, `empRisk`, `optTrueRisk`,
  `erm_uniform_convergence`, `erm_generalization_bound`,
  `erm_generalization_bound_of_identDistrib`, `erm_generalization_bound_approx`,
  `erm_generalization_bound_approx_of_identDistrib`.

## Formalization notes

None; the `M = 0` boundary in the Hoeffding bound and the measurability of the uniform
convergence subset are handled explicitly without extra hypotheses, and both exact (`δ = 0`) and
approximate-minimizer (`empRisk ξHat f ω (xERM ω) ≤ empRisk ξHat f ω x + δ`, which implies
`0 ≤ δ` on the probability space `Ω`, with failure probability `α ∈ (0, 1)`) forms of
`thm:ermgeneralize` are provided.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_11460

/-! ### 1. Risks and Hoeffding uniform convergence on finite sets -/

section ERMGeneralization

/-- Population risk `F(x) = ∫ ξ, f x ξ ∂P`. -/
def trueRisk {Ξ X : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (f : X → Ξ → ℝ) (x : X) : ℝ :=
  ∫ ξ, f x ξ ∂P

/-- Definitional unfolding of `trueRisk`. -/
theorem trueRisk_def {Ξ X : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (f : X → Ξ → ℝ) :
    trueRisk P f = fun x ↦ ∫ ξ, f x ξ ∂P := by
  rfl

/-- Evaluation formula for `trueRisk`. -/
@[simp]
theorem trueRisk_apply {Ξ X : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (f : X → Ξ → ℝ)
    (x : X) :
    trueRisk P f x = ∫ ξ, f x ξ ∂P := by
  rfl

/-- Empirical risk `F_N(x) = N⁻¹ ∑ k, f x (ξHat k ω)`. -/
def empRisk {N : ℕ} {Ω Ξ X : Type*} (ξHat : Fin N → Ω → Ξ) (f : X → Ξ → ℝ)
    (ω : Ω) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, f x (ξHat k ω)

/-- Definitional unfolding of `empRisk`. -/
theorem empRisk_def {N : ℕ} {Ω Ξ X : Type*} (ξHat : Fin N → Ω → Ξ) (f : X → Ξ → ℝ) :
    empRisk ξHat f = fun ω x ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, f x (ξHat k ω) := by
  rfl

/-- Evaluation formula for `empRisk`. -/
@[simp]
theorem empRisk_apply {N : ℕ} {Ω Ξ X : Type*} (ξHat : Fin N → Ω → Ξ) (f : X → Ξ → ℝ)
    (ω : Ω) (x : X) :
    empRisk ξHat f ω x = (N : ℝ)⁻¹ * ∑ k : Fin N, f x (ξHat k ω) := by
  rfl

/-- Optimal population risk `F⋆ = ⨅ x : X, trueRisk P f x`. -/
def optTrueRisk {Ξ X : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (f : X → Ξ → ℝ) : ℝ :=
  ⨅ x : X, trueRisk P f x

/-- Definitional unfolding of `optTrueRisk`. -/
theorem optTrueRisk_def {Ξ X : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) (f : X → Ξ → ℝ) :
    optTrueRisk P f = ⨅ x : X, trueRisk P f x := by
  rfl

/-- `optTrueRisk P f` is at most `trueRisk P f x` for any decision `x` in a finite set. -/
theorem optTrueRisk_le {Ξ X : Type*} [MeasurableSpace Ξ] [Finite X] (P : Measure Ξ)
    (f : X → Ξ → ℝ) (x : X) :
    optTrueRisk P f ≤ trueRisk P f x := by
  rw [optTrueRisk_def]
  exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) x

/-- Existence of a minimizer attaining `optTrueRisk P f` on a finite nonempty set `X`. -/
theorem exists_optTrueRisk_eq {Ξ X : Type*} [MeasurableSpace Ξ] [Finite X] [Nonempty X]
    (P : Measure Ξ) (f : X → Ξ → ℝ) :
    ∃ xStar : X, optTrueRisk P f = trueRisk P f xStar := by
  rw [optTrueRisk_def]
  obtain ⟨xStar, hx⟩ := exists_eq_ciInf_of_finite (f := fun x : X ↦ trueRisk P f x)
  exact ⟨xStar, hx.symm⟩

private lemma hoeffding_tail_bounds {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {N : ℕ} (hN : 0 < N) {P_samp : Measure Ω} [IsProbabilityMeasure P_samp]
    {P_true : Measure Ξ}
    {ξHat : Fin N → Ω → Ξ} (h_indep : iIndepFun ξHat P_samp)
    (h_law : ∀ k : Fin N, HasLaw (ξHat k) P_true P_samp)
    {g : Ξ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 < M) (hg_bound : ∀ ξ : Ξ, |g ξ| ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    P_samp.real {ω | t ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, g (ξHat k ω) - ∫ ξ, g ξ ∂P_true} ≤
        Real.exp (- (N : ℝ) * t ^ 2 / (2 * M ^ 2)) ∧
      P_samp.real {ω | t ≤ ∫ ξ, g ξ ∂P_true - (N : ℝ)⁻¹ * ∑ k : Fin N, g (ξHat k ω)} ≤
        Real.exp (- (N : ℝ) * t ^ 2 / (2 * M ^ 2)) := by
  let μg : ℝ := ∫ ξ, g ξ ∂P_true
  let Y : Fin N → Ω → ℝ := fun k ω ↦ g (ξHat k ω) - μg
  have hY_indep : iIndepFun Y P_samp :=
    h_indep.comp (fun _ ξ ↦ g ξ - μg) (fun _ ↦ hg_meas.sub_const μg)
  let cM : ℝ≥0 := ⟨M ^ 2, sq_nonneg M⟩
  have hcM : (cM : ℝ) = M ^ 2 := rfl
  have hc_eq : (‖M - -M‖₊ / 2) ^ 2 = cM := by
    ext
    rw [hcM]
    push_cast
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    ring
  have hY_subG : ∀ k : Fin N, HasSubgaussianMGF (Y k) cM P_samp := by
    intro k
    have h_ae : ∀ᵐ ω ∂P_samp, g (ξHat k ω) ∈ Set.Icc (-M) M :=
      ae_of_all _ fun ω ↦ abs_le.mp (hg_bound (ξHat k ω))
    have h_int_eq : ∫ ω, (g ∘ ξHat k) ω ∂P_samp = μg :=
      (h_law k).integral_comp hg_meas.aestronglyMeasurable
    have hsub := hasSubgaussianMGF_of_mem_Icc
      (hg_meas.comp_aemeasurable (h_law k).aemeasurable) h_ae
    rw [hc_eq, h_int_eq] at hsub
    exact hsub
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_cM : ((∑ _k : Fin N, cM : ℝ≥0) : ℝ) = (N : ℝ) * M ^ 2 := by
    simp [hcM]
  have h_pos_set : {ω | t ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, g (ξHat k ω) - μg} =
      {ω | (N : ℝ) * t ≤ ∑ k : Fin N, Y k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    constructor <;> intro h
    · have h1 : t + μg ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, g (ξHat k ω) := by linarith
      have h2 := (le_inv_mul_iff₀ hN_pos).mp h1
      nlinarith
    · have h2 : (N : ℝ) * (t + μg) ≤ ∑ k : Fin N, g (ξHat k ω) := by linarith
      have h1 := (le_inv_mul_iff₀ hN_pos).mpr h2
      linarith
  have h_neg_set : {ω | t ≤ μg - (N : ℝ)⁻¹ * ∑ k : Fin N, g (ξHat k ω)} =
      {ω | (N : ℝ) * t ≤ ∑ k : Fin N, (-Y k) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Y, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    constructor <;> intro h
    · have h1 : (N : ℝ)⁻¹ * ∑ k : Fin N, g (ξHat k ω) ≤ μg - t := by linarith
      have h2 := (inv_mul_le_iff₀ hN_pos).mp h1
      nlinarith
    · have h2 : ∑ k : Fin N, g (ξHat k ω) ≤ (N : ℝ) * (μg - t) := by linarith
      have h1 := (inv_mul_le_iff₀ hN_pos).mpr h2
      linarith
  have h_upper : P_samp.real {ω | t ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, g (ξHat k ω) - μg} ≤
      Real.exp (-(N : ℝ) * t ^ 2 / (2 * M ^ 2)) := by
    rw [h_pos_set]
    refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep
      (s := Finset.univ) (fun k _ ↦ hY_subG k) (mul_nonneg hN_pos.le ht)).trans_eq ?_
    congr 1
    rw [hsum_cM]
    field_simp
  have h_lower : P_samp.real {ω | t ≤ μg - (N : ℝ)⁻¹ * ∑ k : Fin N, g (ξHat k ω)} ≤
      Real.exp (-(N : ℝ) * t ^ 2 / (2 * M ^ 2)) := by
    rw [h_neg_set]
    have hneg_indep : iIndepFun (fun k ↦ -Y k) P_samp :=
      hY_indep.comp (fun _ r ↦ -r) (fun _ ↦ measurable_neg)
    have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hneg_indep
      (s := Finset.univ) (fun k _ ↦ (hY_subG k).neg) (mul_nonneg hN_pos.le ht)
    simp only [Pi.neg_apply] at hhoeff ⊢
    refine hhoeff.trans_eq ?_
    congr 1
    rw [hsum_cM]
    field_simp
  exact ⟨h_upper, h_lower⟩

/-- Uniform convergence event for empirical risk over a finite decision set `X`: it is
null-measurable and holds with probability at least `1 - δ`. -/
theorem erm_uniform_convergence {Ξ X Ω : Type*} [MeasurableSpace Ξ] [Fintype X] [Nonempty X]
    [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {P_samp : Measure Ω} [IsProbabilityMeasure P_samp]
    {P_true : Measure Ξ}
    {ξHat : Fin N → Ω → Ξ} (h_indep : iIndepFun ξHat P_samp)
    (h_law : ∀ k : Fin N, HasLaw (ξHat k) P_true P_samp)
    {f : X → Ξ → ℝ} (hf_meas : ∀ x : X, Measurable (f x))
    {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ x : X, ∀ ξ : Ξ, |f x ξ| ≤ M)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let t := M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / δ) / N)
    NullMeasurableSet {ω : Ω | ∀ x : X, |empRisk ξHat f ω x - trueRisk P_true f x| ≤ t} P_samp ∧
      1 - δ ≤ P_samp.real {ω : Ω | ∀ x : X, |empRisk ξHat f ω x - trueRisk P_true f x| ≤ t} := by
  intro t
  let E : Set Ω := {ω : Ω | ∀ x : X, |empRisk ξHat f ω x - trueRisk P_true f x| ≤ t}
  change NullMeasurableSet E P_samp ∧ 1 - δ ≤ P_samp.real E
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hE_univ : E = Set.univ := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_univ, iff_true, t, zero_mul]
      intro x
      have hf0 : ∀ ξ : Ξ, f x ξ = 0 := fun ξ ↦ abs_nonpos_iff.mp (hf_bound x ξ)
      have h_emp0 : empRisk ξHat f ω x = 0 := by
        simp [empRisk_apply, hf0]
      have h_true0 : trueRisk P_true f x = 0 := by
        simp [trueRisk_apply, hf0]
      rw [h_emp0, h_true0]
      simp
    rw [hE_univ]
    refine ⟨MeasurableSet.univ.nullMeasurableSet, ?_⟩
    rw [probReal_univ]
    linarith [hδ.1]
  · have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    have harg_gt : 1 < 2 * (Fintype.card X : ℝ) / δ := by
      have h1 : 1 ≤ (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
      have hδpos : 0 < δ := hδ.1
      have hδlt : δ < 1 := hδ.2
      rw [one_lt_div hδpos]
      linarith
    have hlog_pos : 0 < Real.log (2 * (Fintype.card X : ℝ) / δ) := Real.log_pos harg_gt
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have ht_nonneg : 0 ≤ t := by positivity
    let bad : Set Ω := ⋃ x : X,
      ({ω : Ω | t < empRisk ξHat f ω x - trueRisk P_true f x} ∪
        {ω : Ω | t < trueRisk P_true f x - empRisk ξHat f ω x})
    have hbad_compl : badᶜ = E := by
      ext ω
      simp only [bad, E, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq,
        not_exists, not_or, not_lt]
      refine forall_congr' fun x ↦ ?_
      rw [abs_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have h_aem : ∀ x : X, AEMeasurable (fun ω ↦ empRisk ξHat f ω x) P_samp := by
      intro x
      simp_rw [empRisk_apply]
      refine AEMeasurable.const_mul ?_ _
      refine Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_
      exact (hf_meas x).comp_aemeasurable (h_law k).aemeasurable
    have hbad_null : NullMeasurableSet bad P_samp := by
      refine NullMeasurableSet.iUnion fun x ↦ NullMeasurableSet.union ?_ ?_
      · exact nullMeasurableSet_lt aemeasurable_const ((h_aem x).sub_const _)
      · exact nullMeasurableSet_lt aemeasurable_const (aemeasurable_const.sub (h_aem x))
    have hE_null : NullMeasurableSet E P_samp := by
      rw [← hbad_compl]
      exact hbad_null.compl
    have hexp_val : Real.exp (-(N : ℝ) * t ^ 2 / (2 * M ^ 2)) =
        δ / (2 * (Fintype.card X : ℝ)) := by
      have ht_sq : t ^ 2 = M ^ 2 * (2 * Real.log (2 * (Fintype.card X : ℝ) / δ) / N) := by
        dsimp [t]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hexp_arg : -(N : ℝ) * t ^ 2 / (2 * M ^ 2) =
          -Real.log (2 * (Fintype.card X : ℝ) / δ) := by
        rw [ht_sq]
        field_simp
      rw [hexp_arg, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hbad_le : P_samp.real bad ≤ δ := by
      calc P_samp.real bad
          ≤ ∑ x : X, P_samp.real ({ω : Ω | t < empRisk ξHat f ω x - trueRisk P_true f x} ∪
              {ω : Ω | t < trueRisk P_true f x - empRisk ξHat f ω x}) :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ x : X, (P_samp.real {ω : Ω | t ≤ empRisk ξHat f ω x - trueRisk P_true f x} +
              P_samp.real {ω : Ω | t ≤ trueRisk P_true f x - empRisk ξHat f ω x}) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
            · exact measureReal_mono fun _ hω ↦ (Set.mem_ofPred_eq.mp hω).le
            · exact measureReal_mono fun _ hω ↦ (Set.mem_ofPred_eq.mp hω).le
        _ ≤ ∑ _x : X, (δ / (2 * (Fintype.card X : ℝ)) + δ / (2 * (Fintype.card X : ℝ))) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have htails := hoeffding_tail_bounds hN h_indep h_law (hf_meas x) hM_pos (hf_bound x)
              ht_nonneg
            have h1 : P_samp.real {ω : Ω | t ≤ empRisk ξHat f ω x - trueRisk P_true f x} ≤
                δ / (2 * (Fintype.card X : ℝ)) := by
              have hb := htails.1
              simp only [empRisk_apply, trueRisk_apply]
              exact hb.trans_eq hexp_val
            have h2 : P_samp.real {ω : Ω | t ≤ trueRisk P_true f x - empRisk ξHat f ω x} ≤
                δ / (2 * (Fintype.card X : ℝ)) := by
              have hb := htails.2
              simp only [empRisk_apply, trueRisk_apply]
              exact hb.trans_eq hexp_val
            linarith
        _ = δ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp
            ring
    refine ⟨hE_null, ?_⟩
    rw [← hbad_compl, probReal_compl_eq_one_sub₀ hbad_null]
    linarith

/-- If every sample `ξHat k` is measurable, then the uniform convergence event is measurable. -/
theorem measurableSet_erm_uniform_convergence {Ξ X Ω : Type*} [MeasurableSpace Ξ] [Finite X]
    [MeasurableSpace Ω] {N : ℕ} {P_true : Measure Ξ} {ξHat : Fin N → Ω → Ξ}
    (h_meas : ∀ k : Fin N, Measurable (ξHat k)) {f : X → Ξ → ℝ}
    (hf_meas : ∀ x : X, Measurable (f x)) (t : ℝ) :
    MeasurableSet {ω : Ω | ∀ x : X, |empRisk ξHat f ω x - trueRisk P_true f x| ≤ t} := by
  have h_emp_meas : ∀ x : X, Measurable (fun ω ↦ empRisk ξHat f ω x) := by
    intro x
    simp_rw [empRisk_apply]
    refine Measurable.const_mul ?_ _
    exact Finset.measurable_sum Finset.univ fun k _ ↦ (hf_meas x).comp (h_meas k)
  have heq : {ω : Ω | ∀ x : X, |empRisk ξHat f ω x - trueRisk P_true f x| ≤ t} =
      ⋂ x : X, {ω : Ω | |empRisk ξHat f ω x - trueRisk P_true f x| ≤ t} := by
    ext ω
    simp
  rw [heq]
  refine MeasurableSet.iInter fun x ↦ ?_
  exact measurableSet_le (continuous_abs.measurable.comp ((h_emp_meas x).sub_const _))
    measurable_const

/-- Finite-set ERM generalization bound: with probability at least `1 - δ`, any empirical risk
minimizer `xERM` has excess true risk at most `2 M √(2 log(2|X|/δ) / N)`. -/
theorem erm_generalization_bound {Ξ X Ω : Type*} [MeasurableSpace Ξ] [Fintype X] [Nonempty X]
    [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {P_samp : Measure Ω} [IsProbabilityMeasure P_samp]
    {P_true : Measure Ξ}
    {ξHat : Fin N → Ω → Ξ} (h_indep : iIndepFun ξHat P_samp)
    (h_law : ∀ k : Fin N, HasLaw (ξHat k) P_true P_samp)
    {f : X → Ξ → ℝ} (hf_meas : ∀ x : X, Measurable (f x))
    {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ x : X, ∀ ξ : Ξ, |f x ξ| ≤ M)
    {xERM : Ω → X} (hERM : ∀ ω : Ω, ∀ x : X, empRisk ξHat f ω (xERM ω) ≤ empRisk ξHat f ω x)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ P_samp.real {ω : Ω | trueRisk P_true f (xERM ω) - optTrueRisk P_true f ≤
      2 * M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / δ) / N)} := by
  let t := M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / δ) / N)
  have hunif := erm_uniform_convergence hN h_indep h_law hf_meas hM hf_bound hδ
  obtain ⟨xStar, hxStar⟩ := exists_optTrueRisk_eq P_true f
  have hsub : {ω : Ω | ∀ x : X, |empRisk ξHat f ω x - trueRisk P_true f x| ≤ t} ⊆
      {ω : Ω | trueRisk P_true f (xERM ω) - optTrueRisk P_true f ≤ 2 * t} := by
    intro ω hω
    have h1 := (abs_le.mp (hω (xERM ω))).1
    have h2 := (abs_le.mp (hω xStar)).2
    have h3 := hERM ω xStar
    simp only [Set.mem_ofPred_eq] at *
    linarith [hxStar]
  have h_eq : 2 * t = 2 * M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / δ) / N) := by
    dsimp [t]
    ring
  rw [← h_eq]
  exact hunif.2.trans (measureReal_mono hsub)

/-- Finite-set ERM generalization bound phrased using the pushforward law `P_samp.map (ξHat 0)`
and `IdentDistrib`. -/
theorem erm_generalization_bound_of_identDistrib {Ξ X Ω : Type*} [MeasurableSpace Ξ] [Fintype X]
    [Nonempty X] [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {P_samp : Measure Ω} [IsProbabilityMeasure P_samp]
    {ξHat : Fin N → Ω → Ξ} (h_meas : ∀ k : Fin N, Measurable (ξHat k))
    (h_indep : iIndepFun ξHat P_samp)
    (h_ident : ∀ k : Fin N, IdentDistrib (ξHat k) (ξHat ⟨0, hN⟩) P_samp P_samp)
    {f : X → Ξ → ℝ} (hf_meas : ∀ x : X, Measurable (f x))
    {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ x : X, ∀ ξ : Ξ, |f x ξ| ≤ M)
    {xERM : Ω → X} (hERM : ∀ ω : Ω, ∀ x : X, empRisk ξHat f ω (xERM ω) ≤ empRisk ξHat f ω x)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let P_true := P_samp.map (ξHat ⟨0, hN⟩)
    1 - δ ≤ P_samp.real {ω : Ω | trueRisk P_true f (xERM ω) - optTrueRisk P_true f ≤
      2 * M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / δ) / N)} := by
  have h_law : ∀ k : Fin N, HasLaw (ξHat k) (P_samp.map (ξHat ⟨0, hN⟩)) P_samp := fun k ↦
    ⟨(h_meas k).aemeasurable, (h_ident k).map_eq⟩
  exact erm_generalization_bound hN h_indep h_law hf_meas hM hf_bound hERM hδ

/-- Finite-set ERM generalization bound for a `δ`-approximate empirical risk minimizer: with
probability at least `1 - α`, any `xERM` satisfying
`empRisk ξHat f ω (xERM ω) ≤ empRisk ξHat f ω x + δ` for all `ω` and `x` (forcing `0 ≤ δ`
when `P_samp` is a probability measure) has excess true risk at most
`2 M √(2 log(2|X|/α) / N) + δ`. -/
theorem erm_generalization_bound_approx {Ξ X Ω : Type*} [MeasurableSpace Ξ] [Fintype X]
    [Nonempty X] [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {P_samp : Measure Ω} [IsProbabilityMeasure P_samp]
    {P_true : Measure Ξ}
    {ξHat : Fin N → Ω → Ξ} (h_indep : iIndepFun ξHat P_samp)
    (h_law : ∀ k : Fin N, HasLaw (ξHat k) P_true P_samp)
    {f : X → Ξ → ℝ} (hf_meas : ∀ x : X, Measurable (f x))
    {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ x : X, ∀ ξ : Ξ, |f x ξ| ≤ M)
    {xERM : Ω → X} {δ : ℝ}
    (hERM : ∀ ω : Ω, ∀ x : X, empRisk ξHat f ω (xERM ω) ≤ empRisk ξHat f ω x + δ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α ≤ P_samp.real {ω : Ω | trueRisk P_true f (xERM ω) - optTrueRisk P_true f ≤
      2 * M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / α) / N) + δ} := by
  let t := M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / α) / N)
  have hunif := erm_uniform_convergence hN h_indep h_law hf_meas hM hf_bound hα
  obtain ⟨xStar, hxStar⟩ := exists_optTrueRisk_eq P_true f
  have hsub : {ω : Ω | ∀ x : X, |empRisk ξHat f ω x - trueRisk P_true f x| ≤ t} ⊆
      {ω : Ω | trueRisk P_true f (xERM ω) - optTrueRisk P_true f ≤ 2 * t + δ} := by
    intro ω hω
    have h1 := (abs_le.mp (hω (xERM ω))).1
    have h2 := (abs_le.mp (hω xStar)).2
    have h3 := hERM ω xStar
    simp only [Set.mem_ofPred_eq] at *
    linarith [hxStar]
  have h_eq : 2 * t + δ =
      2 * M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / α) / N) + δ := by
    dsimp [t]
    ring
  rw [← h_eq]
  exact hunif.2.trans (measureReal_mono hsub)

/-- Finite-set ERM generalization bound for a `δ`-approximate empirical risk minimizer, phrased
using the pushforward law `P_samp.map (ξHat 0)` and `IdentDistrib`. -/
theorem erm_generalization_bound_approx_of_identDistrib {Ξ X Ω : Type*} [MeasurableSpace Ξ]
    [Fintype X] [Nonempty X] [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {P_samp : Measure Ω} [IsProbabilityMeasure P_samp]
    {ξHat : Fin N → Ω → Ξ} (h_meas : ∀ k : Fin N, Measurable (ξHat k))
    (h_indep : iIndepFun ξHat P_samp)
    (h_ident : ∀ k : Fin N, IdentDistrib (ξHat k) (ξHat ⟨0, hN⟩) P_samp P_samp)
    {f : X → Ξ → ℝ} (hf_meas : ∀ x : X, Measurable (f x))
    {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ x : X, ∀ ξ : Ξ, |f x ξ| ≤ M)
    {xERM : Ω → X} {δ : ℝ}
    (hERM : ∀ ω : Ω, ∀ x : X, empRisk ξHat f ω (xERM ω) ≤ empRisk ξHat f ω x + δ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let P_true := P_samp.map (ξHat ⟨0, hN⟩)
    1 - α ≤ P_samp.real {ω : Ω | trueRisk P_true f (xERM ω) - optTrueRisk P_true f ≤
      2 * M * Real.sqrt (2 * Real.log (2 * (Fintype.card X : ℝ) / α) / N) + δ} := by
  have h_law : ∀ k : Fin N, HasLaw (ξHat k) (P_samp.map (ξHat ⟨0, hN⟩)) P_samp := fun k ↦
    ⟨(h_meas k).aemeasurable, (h_ident k).map_eq⟩
  exact erm_generalization_bound_approx hN h_indep h_law hf_meas hM hf_bound hERM hα

end ERMGeneralization

end Papers.arxiv_2607_11460

end
