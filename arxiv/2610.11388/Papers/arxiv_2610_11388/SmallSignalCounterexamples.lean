module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, "Sequential
Conditional Independence Testing with Machine Learning Models", arXiv:2610.11388 (v1),
https://arxiv.org/abs/2610.11388v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_11388/README.md. -/

public import Papers.arxiv_2610_11388.SmallSignal

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.Variance

/-!
# Counterexamples for Small-Signal Marginal Variances and Non-Dominance

This module formalizes the concrete counterexamples accompanying Section 3.1.3 and Appendix E.3 of
Reyero-Lobo, Meziu, Arias, and Grünwald, *Sequential Conditional Independence Testing with Machine
Learning Models* (`arXiv:2610.11388v1`), under standard Lean axioms.

## Main declarations

- `thm_small_signal_marginal_variance_counterexample`: explicit non-degenerate family on
  `Bool × Bool × Unit` with `0 ≤ l ≤ 1` refuting all four literal marginal-variance asymptotic
  formulas in Theorem `\ref{thm:small_signal}` (`ml_e_values_AISTATS.tex:422-460`) and the
  identity `Var[cbDiff] + Δ^2 = σ_1^2 + Δ^2` in Appendix E.3 (`ml_e_values_AISTATS.tex:2160`),
  while instantiating the repaired theorems `thm_small_signal_repaired_exp` and
  `thm_small_signal_repaired_cb`.
- `cbRBEVal_beats_expEVal_concrete`: concrete bounded-loss setting (`0 ≤ l ≤ 1`) where the
  coin-betting e-variable `cbRBEVal K m l 1` strictly outperforms `expEVal K m l η` for every
  `η : ℝ`.
- `expEVal_beats_cbRBEVal_concrete`: concrete bounded-loss setting (`0 ≤ l ≤ 1`) where an
  exponential e-variable `expEVal K m l η` strictly outperforms `cbRBEVal K m l lam` for every
  nonnegative-valued `lam` (and in particular every `lam ∈ [-1, 1]`).

## Source correspondence

- Section 3.1.3 (`\label{thm:small_signal}`, `L422-466`) and Appendix E.3 (`L2130-2160`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2610_11388

/-! ### 1. Counterexample refuting the literal marginal-variance formulas (`thm:small_signal`) -/

section MarginalVarianceCounterexample

private noncomputable def mvK0 : Measure Bool :=
  bernoulliMeasure false true ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def mvK : Kernel Unit Bool := Kernel.const Unit mvK0

private def mvM : Bool × Unit → Bool := fun p ↦ p.1

private noncomputable def mvL : Bool × Bool → ℝ :=
  fun p ↦ (if p.1 then (1 / 2 : ℝ) else 0) + (if p.2 then (1 / 2 : ℝ) else 0)

private noncomputable def mvPX (ε : ℝ) : unitInterval :=
  ⟨max (min (1 / 2 + ε) (3 / 4)) (1 / 4), by
    constructor
    · exact le_max_of_le_right (by norm_num)
    · exact max_le ((min_le_right _ _).trans (by norm_num)) (by norm_num)⟩

private noncomputable def mvMuY : Measure Bool :=
  bernoulliMeasure false true ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def mvQ (ε : ℝ) : Measure (Bool × Bool × Unit) :=
  (bernoulliMeasure false true (mvPX ε)).prod (mvMuY.prod (Measure.dirac ()))

private lemma mvK0_isProb : IsProbabilityMeasure mvK0 := by
  dsimp only [mvK0]; infer_instance

private lemma mvK_isMarkov : IsMarkovKernel mvK := by
  have : IsProbabilityMeasure mvK0 := mvK0_isProb
  dsimp only [mvK]; infer_instance

private lemma mvMuY_isProb : IsProbabilityMeasure mvMuY := by
  dsimp only [mvMuY]; infer_instance

private lemma mvQ_isProb (ε : ℝ) : IsProbabilityMeasure (mvQ ε) := by
  have : IsProbabilityMeasure mvMuY := mvMuY_isProb
  dsimp only [mvQ]; infer_instance

private lemma mvPX_coe {ε : ℝ} (hε : ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    (mvPX ε : ℝ) = 1 / 2 + ε := by
  have hle : 1 / 2 + ε ≤ 3 / 4 := by linarith [hε.2]
  have hge : 1 / 4 ≤ 1 / 2 + ε := by linarith [hε.1]
  change max (min (1 / 2 + ε) (3 / 4)) (1 / 4) = 1 / 2 + ε
  rw [min_eq_left hle, max_eq_left hge]

private lemma mvK_integral (z : Unit) (f : Bool → ℝ) :
    ∫ x', f x' ∂mvK z = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  rw [mvK, Kernel.const_apply, mvK0, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  norm_num

private lemma mvQ_integral (ε : ℝ) (f : Bool × Bool × Unit → ℝ) :
    ∫ p, f p ∂mvQ ε =
      (mvPX ε : ℝ) * ((1 / 2 : ℝ) * f (false, false, ()) + (1 / 2 : ℝ) * f (false, true, ())) +
      (1 - (mvPX ε : ℝ)) *
        ((1 / 2 : ℝ) * f (true, false, ()) + (1 / 2 : ℝ) * f (true, true, ())) := by
  have : IsProbabilityMeasure mvMuY := mvMuY_isProb
  dsimp only [mvQ]
  rw [integral_prod _ .of_finite, integral_bernoulliMeasure]
  simp only [integral_prod _ .of_finite, integral_dirac, mvMuY, integral_bernoulliMeasure,
    smul_eq_mul]
  norm_num

private lemma mvM_measurable : Measurable mvM := measurable_fst

private lemma mvL_measurable : Measurable mvL := measurable_of_countable _

private lemma mvL_bounds (x y : Bool) (z : Unit) :
    0 ≤ mvL (mvM (x, z), y) ∧ mvL (mvM (x, z), y) ≤ 1 := by
  cases x <;> cases y <;> simp only [mvM, mvL] <;> norm_num

private lemma mv_condMean (y : Bool) (z : Unit) :
    ∫ x', mvL (mvM (x', z), y) ∂mvK z = if y then (3 / 4 : ℝ) else 1 / 4 := by
  rw [mvK_integral]
  cases y <;> simp only [mvM, mvL] <;> norm_num

private lemma mv_condVar (y : Bool) (z : Unit) :
    Var[fun x' ↦ mvL (mvM (x', z), y); mvK z] = 1 / 16 := by
  have : IsMarkovKernel mvK := mvK_isMarkov
  rw [variance_eq_sub (.of_discrete)]
  simp only [Pi.pow_apply, mvK_integral]
  cases y <;> simp only [mvM, mvL] <;> norm_num

private lemma mv_condLossVar (ε : ℝ) : condLossVar mvK mvM mvL (mvQ ε) = 1 / 16 := by
  have : IsProbabilityMeasure (mvQ ε) := mvQ_isProb ε
  rw [condLossVar_def]
  have hcon :
      (fun p : Bool × Bool × Unit ↦ Var[fun x' ↦ mvL (mvM (x', p.2.2), p.2.1); mvK p.2.2]) =
        fun _ ↦ (1 / 16 : ℝ) := funext fun p ↦ mv_condVar p.2.1 p.2.2
  rw [hcon, integral_const, probReal_univ, one_smul]

private lemma mv_cbDiff (x y : Bool) (z : Unit) :
    cbDiff mvK mvM mvL (x, y, z) = if x then -(1 / 4 : ℝ) else 1 / 4 := by
  rw [cbDiff_apply, mv_condMean]
  cases x <;> cases y <;> simp only [mvM, mvL] <;> norm_num

private lemma mv_signal {ε : ℝ} (hε : ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    kernelPredictivenessSignal mvK mvM mvL (mvQ ε) = ε / 2 := by
  have : IsProbabilityMeasure (mvQ ε) := mvQ_isProb ε
  rw [← integral_cbDiff_eq mvK mvM mvL .of_finite .of_finite, mvQ_integral]
  simp only [mv_cbDiff, mvPX_coe hε]
  norm_num; ring

private lemma mv_var_cbDiff {ε : ℝ} (hε : ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    Var[cbDiff mvK mvM mvL; mvQ ε] = 1 / 16 - (ε / 2) ^ 2 := by
  have : IsProbabilityMeasure (mvQ ε) := mvQ_isProb ε
  rw [variance_eq_sub (.of_discrete)]
  simp only [Pi.pow_apply, mvQ_integral, mv_cbDiff, mvPX_coe hε]
  norm_num; ring

private lemma mv_integral_cbDiff_sq (ε : ℝ) :
    ∫ p, cbDiff mvK mvM mvL p ^ 2 ∂mvQ ε = 1 / 16 := by
  rw [mvQ_integral]
  simp only [mv_cbDiff]
  norm_num; ring

private lemma mv_var_obs {ε : ℝ} (hε : ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    Var[fun p : Bool × Bool × Unit ↦ mvL (mvM (p.1, p.2.2), p.2.1); mvQ ε] =
      1 / 8 - (ε / 2) ^ 2 := by
  have : IsProbabilityMeasure (mvQ ε) := mvQ_isProb ε
  rw [variance_eq_sub (.of_discrete)]
  simp only [Pi.pow_apply, mvQ_integral, mvM, mvL, mvPX_coe hε]
  norm_num; ring

private lemma mv_var_dummyMarginal (ε : ℝ) :
    Var[fun p : Bool × Bool × Unit ↦ mvL (mvM (p.1, p.2.2), p.2.1); dummyMarginal mvK (mvQ ε)] =
      1 / 8 := by
  have : IsMarkovKernel mvK := mvK_isMarkov
  have : IsProbabilityMeasure (mvQ ε) := mvQ_isProb ε
  have htot := condLossVar_add_variance_condMean (K := mvK) (Q := mvQ ε) (M := 1)
    mvM_measurable mvL_measurable fun x y z ↦ by
      have hb := mvL_bounds x y z
      rw [abs_of_nonneg hb.1]
      exact hb.2
  have hcm : Var[fun yz : Bool × Unit ↦ ∫ x', mvL (mvM (x', yz.2), yz.1) ∂mvK yz.2;
      (mvQ ε).map Prod.snd] = 1 / 16 := by
    have hsm :
        Measurable (fun yz : Bool × Unit ↦ ∫ x', mvL (mvM (x', yz.2), yz.1) ∂mvK yz.2) :=
      measurable_of_countable _
    rw [variance_eq_sub (.of_discrete), Pi.pow_def,
      integral_map measurable_snd.aemeasurable (hsm.pow_const 2).aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hsm.aestronglyMeasurable]
    simp only [mvQ_integral, mv_condMean]
    norm_num; ring
  rw [mv_condLossVar, hcm] at htot
  linarith

private lemma mv_expEPower_eq {ε : ℝ} (hε : ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) (t : ℝ) :
    realEPower (mvQ ε) (expEVal mvK mvM mvL t) =
      Real.log 2 - Real.log (1 + Real.exp (-t / 2)) - (1 / 2 - ε) * (t / 2) := by
  have he : ∀ (x y : Bool) (z : Unit),
      expEVal mvK mvM mvL t (x, y, z) =
        if x then 2 * Real.exp (-t / 2) / (1 + Real.exp (-t / 2))
        else 2 / (1 + Real.exp (-t / 2)) := by
    intro x y z
    rw [expEVal_def, mvK_integral]
    have hpos_den : 0 < 1 + Real.exp (-t / 2) := by positivity
    have hexp_pos : 0 < Real.exp (-t / 2) := Real.exp_pos _
    have hexp_sq : Real.exp (-t) = Real.exp (-t / 2) * Real.exp (-t / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    cases x <;> cases y <;> simp only [mvM, mvL]
    · norm_num; field_simp [hpos_den.ne']
    · norm_num [hexp_sq]; field_simp [hpos_den.ne', hexp_pos.ne']
    · norm_num [show -t * (1 / 2 : ℝ) = -t / 2 by ring]; field_simp [hpos_den.ne']
    · norm_num [show -t * (1 / 2 : ℝ) = -t / 2 by ring, hexp_sq]
      field_simp [hpos_den.ne', hexp_pos.ne']
  rw [realEPower_def, mvQ_integral]
  simp only [he, mvPX_coe hε, Bool.false_eq_true, ↓reduceIte]
  have h1 : 0 < 1 + Real.exp (-t / 2) := by positivity
  have h2 : 0 < Real.exp (-t / 2) := Real.exp_pos _
  rw [Real.log_div (by positivity) h1.ne',
    Real.log_div (by positivity) h1.ne',
    Real.log_mul (by positivity) h2.ne', Real.log_exp]
  ring

private lemma mv_exp_isLocalMax_unique {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) {t : ℝ}
    (hmax : IsLocalMax (fun s ↦ realEPower (mvQ ε) (expEVal mvK mvM mvL s)) t) :
    t = -2 * Real.log ((1 / 2 - ε) / (1 / 2 + ε)) := by
  have hε' : ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith [hε.1], hε.2⟩
  have hfun : (fun s ↦ realEPower (mvQ ε) (expEVal mvK mvM mvL s)) =
      fun s ↦ Real.log 2 - Real.log (1 + Real.exp (-s / 2)) - (1 / 2 - ε) * (s / 2) :=
    funext (mv_expEPower_eq hε')
  rw [hfun] at hmax
  have hden_pos : 0 < 1 + Real.exp (-t / 2) := by positivity
  have hexp_d :
      HasDerivAt (fun s ↦ 1 + Real.exp (-s / 2)) (-(1 / 2) * Real.exp (-t / 2)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / 2) (-(1 / 2)) t :=
      ((hasDerivAt_id t).neg.div_const 2).congr_deriv (by norm_num)
    simpa [mul_comm] using (hlin.exp.const_add 1)
  have hlog_d : HasDerivAt (fun s ↦ Real.log (1 + Real.exp (-s / 2)))
      ((-(1 / 2) * Real.exp (-t / 2)) / (1 + Real.exp (-t / 2))) t :=
    hexp_d.log hden_pos.ne'
  have hlin2 : HasDerivAt (fun s ↦ (1 / 2 - ε) * (s / 2)) ((1 / 2 - ε) * (1 / 2)) t :=
    ((hasDerivAt_id t).div_const 2).const_mul (1 / 2 - ε)
  have hderiv := ((hasDerivAt_const t (Real.log 2)).sub hlog_d).sub hlin2
  have hd0 : 0 - (-(1 / 2) * Real.exp (-t / 2)) / (1 + Real.exp (-t / 2)) -
      (1 / 2 - ε) * (1 / 2) = 0 := by
    rw [← hderiv.deriv]; exact hmax.deriv_eq_zero
  have hp1 : 0 < 1 / 2 + ε := by linarith [hε.1]
  let E : ℝ := Real.exp (-t / 2)
  have hexp_eq : Real.exp (-t / 2) = (1 / 2 - ε) / (1 / 2 + ε) := by
    change 0 - (-(1 / 2) * E) / (1 + E) - (1 / 2 - ε) * (1 / 2) = 0 at hd0
    have h1 : E / (1 + E) = 1 / 2 - ε := by
      rw [show 0 - -(1 / 2) * E / (1 + E) - (1 / 2 - ε) * (1 / 2) =
        (1 / 2) * (E / (1 + E) - (1 / 2 - ε)) by ring] at hd0
      linarith
    have hmul : E = (1 / 2 - ε) * (1 + E) := (div_eq_iff hden_pos.ne').mp h1
    exact (eq_div_iff hp1.ne').mpr (by linarith)
  have hlog_eq := congrArg Real.log hexp_eq
  rw [Real.log_exp] at hlog_eq
  linarith

private lemma mv_cbRBEPower_eq {ε : ℝ} (hε : ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) {s : ℝ}
    (_hs : s ∈ Ioo (-4 : ℝ) 4) :
    realEPower (mvQ ε) (cbRBEVal mvK mvM mvL s) =
      (1 / 2 + ε) * Real.log (1 + s / 4) + (1 / 2 - ε) * Real.log (1 - s / 4) := by
  have he : ∀ (x y : Bool) (z : Unit),
      cbRBEVal mvK mvM mvL s (x, y, z) = if x then 1 - s / 4 else 1 + s / 4 := by
    intro x y z
    rw [cbRBEVal_def, show (∫ x', mvL (mvM (x', z), y) ∂mvK z) - mvL (mvM (x, z), y) =
      cbDiff mvK mvM mvL (x, y, z) from rfl, mv_cbDiff]
    cases x <;> simp <;> ring
  rw [realEPower_def, mvQ_integral]
  simp only [he, mvPX_coe hε, Bool.false_eq_true, ↓reduceIte]
  ring

private lemma mv_cb_isLocalMax_unique {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) {t : ℝ}
    (ht_pos : ∀ p, 0 < cbRBEVal mvK mvM mvL t p)
    (hmax : IsLocalMax (fun s ↦ realEPower (mvQ ε) (cbRBEVal mvK mvM mvL s)) t) :
    t = 8 * ε := by
  have hε' : ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith [hε.1], hε.2⟩
  have ht_f : 0 < 1 + t / 4 := by
    have h := ht_pos (false, false, ())
    rw [cbRBEVal_def, show (∫ x', mvL (mvM (x', ()), false) ∂mvK ()) -
      mvL (mvM (false, ()), false) = cbDiff mvK mvM mvL (false, false, ()) from rfl] at h
    simp only [mv_cbDiff, Bool.false_eq_true, ↓reduceIte] at h
    linarith
  have ht_t : 0 < 1 - t / 4 := by
    have h := ht_pos (true, false, ())
    rw [cbRBEVal_def, show (∫ x', mvL (mvM (x', ()), false) ∂mvK ()) -
      mvL (mvM (true, ()), false) = cbDiff mvK mvM mvL (true, false, ()) from rfl] at h
    simp only [mv_cbDiff, ↓reduceIte] at h
    linarith
  have ht_mem : t ∈ Ioo (-4 : ℝ) 4 := ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun s ↦
    (1 / 2 + ε) * Real.log (1 + s / 4) + (1 / 2 - ε) * Real.log (1 - s / 4)
  have heq : (fun s ↦ realEPower (mvQ ε) (cbRBEVal mvK mvM mvL s)) =ᶠ[𝓝 t] g := by
    filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
    exact mv_cbRBEPower_eq hε' hs
  have hmax_g : IsLocalMax g t := (heq.isLocalMax_iff).mp hmax
  have hda : HasDerivAt (fun s ↦ 1 + s / 4) (1 / 4) t := by
    simpa using ((hasDerivAt_id t).div_const 4).const_add 1
  have hdb : HasDerivAt (fun s ↦ 1 - s / 4) (-(1 / 4)) t := by
    simpa using ((hasDerivAt_id t).div_const 4).const_sub 1
  have hdg : HasDerivAt g
      ((1 / 2 + ε) * ((1 / 4) / (1 + t / 4)) + (1 / 2 - ε) * ((-(1 / 4)) / (1 - t / 4))) t :=
    ((hda.log ht_f.ne').const_mul (1 / 2 + ε)).add ((hdb.log ht_t.ne').const_mul (1 / 2 - ε))
  have hd0 : (1 / 2 + ε) * ((1 / 4) / (1 + t / 4)) +
      (1 / 2 - ε) * ((-(1 / 4)) / (1 - t / 4)) = 0 := by
    rw [← hdg.deriv]; exact hmax_g.deriv_eq_zero
  have h4p : 4 + t ≠ 0 := by linarith
  have h4m : 4 - t ≠ 0 := by linarith
  field_simp [ht_f.ne', ht_t.ne', h4p, h4m] at hd0
  linarith

private lemma not_isBigO_lin_of_pos_bound {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hlow : ∀ᶠ ε in 𝓝[>] 0, a * ε ≤ |f ε|)
    (hbig : f =O[𝓝[>] 0] (fun ε ↦ (ε / 2) ^ 2)) : False := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbig
  obtain ⟨u, hu_pos, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlow.and hC)
  let C₀ := max C 1
  let ε := min (u / 2) (2 * a / C₀)
  have hε_pos : 0 < ε := lt_min (by linarith [hu_pos.out]) (by positivity)
  have hε_lt : ε < u := (min_le_left _ _).trans_lt (by linarith [hu_pos.out])
  obtain ⟨h1, h2⟩ := hu ⟨hε_pos, hε_lt⟩
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos (by linarith : 0 < ε / 2)] at h2
  have h3 : a * ε ≤ C₀ * (ε / 2) ^ 2 :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hε_le : ε ≤ 2 * a / C₀ := min_le_right _ _
  have hC₀_pos : 0 < C₀ := by positivity
  have h4 : C₀ * ε ≤ 2 * a := (le_div_iff₀' hC₀_pos).mp hε_le
  nlinarith

private lemma not_isBigO_sq_of_pos_bound {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hlow : ∀ᶠ ε in 𝓝[>] 0, a * ε ^ 2 ≤ |f ε|)
    (hbig : f =O[𝓝[>] 0] (fun ε ↦ (ε / 2) ^ 3)) : False := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbig
  obtain ⟨u, hu_pos, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlow.and hC)
  let C₀ := max C 1
  let ε := min (u / 2) (4 * a / C₀)
  have hε_pos : 0 < ε := lt_min (by linarith [hu_pos.out]) (by positivity)
  have hε_lt : ε < u := (min_le_left _ _).trans_lt (by linarith [hu_pos.out])
  obtain ⟨h1, h2⟩ := hu ⟨hε_pos, hε_lt⟩
  simp only [Real.norm_eq_abs, abs_pow, abs_of_pos (by linarith : 0 < ε / 2)] at h2
  have h3 : a * ε ^ 2 ≤ C₀ * (ε / 2) ^ 3 :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hε_le : ε ≤ 4 * a / C₀ := min_le_right _ _
  have hC₀_pos : 0 < C₀ := by positivity
  have h4 : C₀ * ε ≤ 4 * a := (le_div_iff₀' hC₀_pos).mp hε_le
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have h5 : C₀ * (ε / 2) ^ 3 = (C₀ * ε / 8) * ε ^ 2 := by ring
  rw [h5] at h3
  have h6 : a ≤ C₀ * ε / 8 := (mul_le_mul_iff_left₀ hε2).mp (by linarith)
  linarith

/-- **Counterexample refuting the literal marginal-variance formulas of Theorem
`\ref{thm:small_signal}` (`ml_e_values_AISTATS.tex:422-460`) and Appendix E.3 (`L2160`)**:
on `Bool × Bool × Unit` with `0 ≤ l ≤ 1`, full-support kernel `K` and full-support family
`Q ε` (`ε ∈ (0, 1/4)`), `Δ(ε) = ε / 2 → 0⁺`, `condLossVar = 1/16` while the marginal dummy
variance is `1/8`, `Var[cbDiff] = 1/16 - (ε/2)^2 → 1/16` while the observed marginal variance
is `1/8 - (ε/2)^2 → 1/8`, and all four literal marginal-variance asymptotic formulas fail for
the local maximizers produced by `thm_small_signal_repaired_exp` and
`thm_small_signal_repaired_cb` (and for any local maximizers in the positive regime). -/
theorem thm_small_signal_marginal_variance_counterexample :
    ∃ (K : Kernel Unit Bool) (_ : IsMarkovKernel K)
      (m : Bool × Unit → Bool) (l : Bool × Bool → ℝ)
      (Q : ℝ → Measure (Bool × Bool × Unit)) (_ : ∀ ε, IsProbabilityMeasure (Q ε)),
      let Δ : ℝ → ℝ := fun ε ↦ kernelPredictivenessSignal K m l (Q ε)
      let σ0_marg_var : ℝ → ℝ := fun ε ↦
        Var[fun p : Bool × Bool × Unit ↦ l (m (p.1, p.2.2), p.2.1); dummyMarginal K (Q ε)]
      let σ1_marg_var : ℝ → ℝ := fun ε ↦
        Var[fun p : Bool × Bool × Unit ↦ l (m (p.1, p.2.2), p.2.1); Q ε]
      Measurable m ∧ Measurable l ∧
      (∀ x y z, 0 ≤ l (m (x, z), y) ∧ l (m (x, z), y) ≤ 1) ∧
      (∀ x : Bool, 0 < (K ()).real {x}) ∧
      (∀ ε ∈ Ioo (0 : ℝ) (1 / 4), ∀ x y : Bool, 0 < (Q ε).real {(x, y, ())}) ∧
      (∀ ε ∈ Ioo (0 : ℝ) (1 / 4), 0 < Δ ε) ∧
      Tendsto Δ (𝓝[>] 0) (𝓝 0) ∧
      (∃ c₀ σ₀_sq c₁ σ₁_sq : ℝ,
        0 < c₀ ∧ c₀ < σ₀_sq ∧ 0 < c₁ ∧ c₁ < σ₁_sq ∧
        Tendsto (fun ε ↦ condLossVar K m l (Q ε)) (𝓝[>] 0) (𝓝 c₀) ∧
        Tendsto σ0_marg_var (𝓝[>] 0) (𝓝 σ₀_sq) ∧
        Tendsto (fun ε ↦ Var[cbDiff K m l; Q ε]) (𝓝[>] 0) (𝓝 c₁) ∧
        Tendsto σ1_marg_var (𝓝[>] 0) (𝓝 σ₁_sq) ∧
        condLossVar K m l (Q (1 / 8)) < σ0_marg_var (1 / 8) ∧
        Var[cbDiff K m l; Q (1 / 8)] ≠ σ1_marg_var (1 / 8) ∧
        (∫ p, cbDiff K m l p ^ 2 ∂Q (1 / 8)) ≠ σ1_marg_var (1 / 8) + Δ (1 / 8) ^ 2 ∧
        (∃ R₀ > 0, ∃ ηstar : ℝ → ℝ,
          (∀ᶠ ε in 𝓝[>] 0, ηstar ε ∈ Ioo (-R₀) R₀ ∧
            IsMaxOn (fun t ↦ realEPower (Q ε) (expEVal K m l t)) (Icc (-R₀) R₀) (ηstar ε) ∧
            IsLocalMax (fun t ↦ realEPower (Q ε) (expEVal K m l t)) (ηstar ε)) ∧
          (∀ ηstar' : ℝ → ℝ,
            (∀ᶠ ε in 𝓝[>] 0,
              IsLocalMax (fun t ↦ realEPower (Q ε) (expEVal K m l t)) (ηstar' ε)) →
            ¬ ((fun ε ↦ ηstar' ε - Δ ε / σ₀_sq) =O[𝓝[>] 0] (fun ε ↦ Δ ε ^ 2)) ∧
            ¬ ((fun ε ↦ realEPower (Q ε) (expEVal K m l (ηstar' ε)) -
                Δ ε ^ 2 / (2 * σ₀_sq)) =O[𝓝[>] 0] (fun ε ↦ Δ ε ^ 3)))) ∧
        (∃ R₁ > 0, R₁ ≤ 1 / 5 ∧ ∃ lamstar : ℝ → ℝ,
          (∀ᶠ ε in 𝓝[>] 0, lamstar ε ∈ Ioo (-R₁) R₁ ∧
            IsMaxOn (fun t ↦ realEPower (Q ε) (cbRBEVal K m l t)) (Icc (-R₁) R₁) (lamstar ε) ∧
            IsLocalMax (fun t ↦ realEPower (Q ε) (cbRBEVal K m l t)) (lamstar ε)) ∧
          (∀ lamstar' : ℝ → ℝ,
            (∀ᶠ ε in 𝓝[>] 0, (∀ p, 0 < cbRBEVal K m l (lamstar' ε) p) ∧
              IsLocalMax (fun t ↦ realEPower (Q ε) (cbRBEVal K m l t))
                (lamstar' ε)) →
            ¬ ((fun ε ↦ lamstar' ε - Δ ε / (σ₁_sq + Δ ε ^ 2)) =O[𝓝[>] 0]
                (fun ε ↦ Δ ε ^ 2)) ∧
            ¬ ((fun ε ↦ realEPower (Q ε) (cbRBEVal K m l (lamstar' ε)) -
                Δ ε ^ 2 / (2 * (σ₁_sq + Δ ε ^ 2))) =O[𝓝[>] 0] (fun ε ↦ Δ ε ^ 3)) ∧
            ¬ ((fun ε ↦ lamstar' ε - Δ ε / (σ1_marg_var ε + Δ ε ^ 2)) =O[𝓝[>] 0]
                (fun ε ↦ Δ ε ^ 2)) ∧
            ¬ ((fun ε ↦ realEPower (Q ε) (cbRBEVal K m l (lamstar' ε)) -
                Δ ε ^ 2 / (2 * (σ1_marg_var ε + Δ ε ^ 2))) =O[𝓝[>] 0]
                (fun ε ↦ Δ ε ^ 3))))) := by
  have : IsMarkovKernel mvK := mvK_isMarkov
  have : ∀ ε, IsProbabilityMeasure (mvQ ε) := mvQ_isProb
  refine ⟨mvK, inferInstance, mvM, mvL, mvQ, fun _ ↦ inferInstance, ?_⟩
  dsimp only
  have hIoo_mem : Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  have hΔ_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), kernelPredictivenessSignal mvK mvM mvL (mvQ ε) = ε / 2 :=
    Eventually.mono hIoo_mem fun ε hε ↦ mv_signal ⟨by linarith [hε.1], hε.2⟩
  have hΔ_tend : Tendsto (fun ε ↦ kernelPredictivenessSignal mvK mvM mvL (mvQ ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝 (0 / 2)) :=
      (continuous_id.div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_div] at h0
    exact h0.congr' (hΔ_ev.mono fun _ h ↦ h.symm)
  have hK_supp : ∀ x : Bool, 0 < (mvK ()).real {x} := fun x ↦ by
    rw [← integral_indicator_one (measurableSet_singleton x), mvK_integral]
    cases x <;> simp
  have hQ_supp : ∀ ε ∈ Ioo (0 : ℝ) (1 / 4), ∀ x y : Bool, 0 < (mvQ ε).real {(x, y, ())} := by
    intro ε hε x y
    rw [← integral_indicator_one (measurableSet_singleton (x, y, ())), mvQ_integral]
    have h1 := hε.1
    have h2 := hε.2
    have hpx := mvPX_coe (ε := ε) ⟨by linarith, h2⟩
    cases x <;> cases y <;> simp [hpx] <;> nlinarith
  have h_bdd_abs : ∀ x y z, |mvL (mvM (x, z), y)| ≤ (1 : ℝ) := fun x y z ↦ by
    have hb := mvL_bounds x y z
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have hs0_O : (fun ε ↦ condLossVar mvK mvM mvL (mvQ ε) - (1 / 4 : ℝ) ^ 2) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ kernelPredictivenessSignal mvK mvM mvL (mvQ ε)) := by
    refine Asymptotics.IsBigO.of_bound 0 (Eventually.of_forall fun ε ↦ ?_)
    rw [mv_condLossVar, Real.norm_eq_abs]
    norm_num
  have hs1_O : (fun ε ↦ Var[cbDiff mvK mvM mvL; mvQ ε] - (1 / 4 : ℝ) ^ 2) =O[𝓝[>] (0 : ℝ)]
      (fun ε ↦ kernelPredictivenessSignal mvK mvM mvL (mvQ ε)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hIoo_mem] with ε hε
    have hε' : ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith [hε.1], hε.2⟩
    rw [mv_var_cbDiff hε', mv_signal hε', Real.norm_eq_abs, Real.norm_eq_abs,
      show (1 / 16 - (ε / 2) ^ 2) - (1 / 4 : ℝ) ^ 2 = -((ε / 2) ^ 2) by norm_num,
      abs_neg, abs_pow, one_mul, abs_of_pos (by linarith [hε.1] : 0 < ε / 2)]
    nlinarith [hε.1, hε.2]
  obtain ⟨R₀, hR₀, ηstar, hη_max, hη_opt, hη_pow⟩ :=
    thm_small_signal_repaired_exp (K := mvK) (m := mvM) (l := mvL) (Q := mvQ) (M := 1)
      (σ0_cond := 1 / 4) (F := 𝓝[>] (0 : ℝ)) mvM_measurable mvL_measurable h_bdd_abs
      (by norm_num) hΔ_tend hs0_O
  obtain ⟨R₁, hR₁, hR₁_le, lamstar, hlam_max, _, hlam_pow⟩ :=
    thm_small_signal_repaired_cb (K := mvK) (m := mvM) (l := mvL) (Q := mvQ) (M := 1)
      (σ1_diff := 1 / 4) (F := 𝓝[>] (0 : ℝ)) mvM_measurable mvL_measurable h_bdd_abs
      (by norm_num) hΔ_tend hs1_O
  refine ⟨mvM_measurable, mvL_measurable, mvL_bounds, hK_supp, hQ_supp,
    fun ε hε ↦ by rw [mv_signal ⟨by linarith [hε.1], hε.2⟩]; linarith [hε.1],
    hΔ_tend, 1 / 16, 1 / 8, 1 / 16, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h18_mem : (1 / 8 : ℝ) ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun ε ↦ (mv_condLossVar ε).symm)
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun ε ↦ (mv_var_dummyMarginal ε).symm)
  · have hc : ContinuousAt (fun ε : ℝ ↦ 1 / 16 - (ε / 2) ^ 2) 0 := by fun_prop
    have hlim : Tendsto (fun ε : ℝ ↦ 1 / 16 - (ε / 2) ^ 2) (𝓝[>] 0) (𝓝 (1 / 16)) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.congr' (Eventually.mono hIoo_mem fun ε hε ↦
      (mv_var_cbDiff ⟨by linarith [hε.1], hε.2⟩).symm)
  · have hc : ContinuousAt (fun ε : ℝ ↦ 1 / 8 - (ε / 2) ^ 2) 0 := by fun_prop
    have hlim : Tendsto (fun ε : ℝ ↦ 1 / 8 - (ε / 2) ^ 2) (𝓝[>] 0) (𝓝 (1 / 8)) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact hlim.congr' (Eventually.mono hIoo_mem fun ε hε ↦
      (mv_var_obs ⟨by linarith [hε.1], hε.2⟩).symm)
  · rw [mv_condLossVar, mv_var_dummyMarginal]; norm_num
  · rw [mv_var_cbDiff h18_mem, mv_var_obs h18_mem]; norm_num
  · rw [mv_integral_cbDiff_sq, mv_var_obs h18_mem, mv_signal h18_mem]; norm_num
  have hR₁_15 : R₁ ≤ 1 / 5 := hR₁_le.trans (by norm_num)
  refine ⟨⟨R₀, hR₀, ηstar, hη_max, ?_⟩, ⟨R₁, hR₁, hR₁_15, lamstar, hlam_max, ?_⟩⟩
  · intro ηstar' hloc'
    have heq_η : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ηstar' ε = ηstar ε := by
      filter_upwards [hIoo_mem, hη_max, hloc'] with ε hε hηm hlm'
      rw [mv_exp_isLocalMax_unique hε hlm', mv_exp_isLocalMax_unique hε hηm.2.2]
    have hη'_opt : (fun ε ↦ ηstar' ε - kernelPredictivenessSignal mvK mvM mvL (mvQ ε) /
        (1 / 4 : ℝ) ^ 2) =O[𝓝[>] (0 : ℝ)]
        (fun ε ↦ kernelPredictivenessSignal mvK mvM mvL (mvQ ε) ^ 2) :=
      hη_opt.congr' (heq_η.mono fun ε h ↦ by dsimp only; rw [h]) (Eventually.of_forall fun _ ↦ rfl)
    have hη'_pow : (fun ε ↦ realEPower (mvQ ε) (expEVal mvK mvM mvL (ηstar' ε)) -
        kernelPredictivenessSignal mvK mvM mvL (mvQ ε) ^ 2 / (2 * (1 / 4 : ℝ) ^ 2))
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ kernelPredictivenessSignal mvK mvM mvL (mvQ ε) ^ 3) :=
      hη_pow.congr' (heq_η.mono fun ε h ↦ by dsimp only; rw [h]) (Eventually.of_forall fun _ ↦ rfl)
    constructor
    · intro hbad
      have hdiff := hbad.sub hη'_opt
      have hlin : (fun ε ↦ (4 : ℝ) * ε) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ (ε / 2) ^ 2) := by
        refine hdiff.congr' (Eventually.mono hIoo_mem fun ε hε ↦ ?_)
          (Eventually.mono hIoo_mem fun ε hε ↦ ?_)
        · dsimp only; rw [mv_signal ⟨by linarith [hε.1], hε.2⟩]; ring
        · dsimp only; rw [mv_signal ⟨by linarith [hε.1], hε.2⟩]
      exact not_isBigO_lin_of_pos_bound (a := 4) (by norm_num)
        (Eventually.mono hIoo_mem fun ε hε ↦ by
          rw [abs_of_pos (by linarith [hε.1] : 0 < 4 * ε)]) hlin
    · intro hbad
      have hdiff := hbad.sub hη'_pow
      have hsq : (fun ε ↦ ε ^ 2) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ (ε / 2) ^ 3) := by
        refine hdiff.congr' (Eventually.mono hIoo_mem fun ε hε ↦ ?_)
          (Eventually.mono hIoo_mem fun ε hε ↦ ?_)
        · dsimp only; rw [mv_signal ⟨by linarith [hε.1], hε.2⟩]; ring
        · dsimp only; rw [mv_signal ⟨by linarith [hε.1], hε.2⟩]
      exact not_isBigO_sq_of_pos_bound (a := 1) (by norm_num)
        (Eventually.mono hIoo_mem fun ε hε ↦ by
          rw [one_mul, abs_of_pos (sq_pos_of_pos hε.1)]) hsq
  · intro lamstar' hloc'
    have heq_lam : ∀ᶠ ε in 𝓝[>] (0 : ℝ), lamstar' ε = 8 * ε := by
      filter_upwards [hIoo_mem, hloc'] with ε hε hlm'
      exact mv_cb_isLocalMax_unique hε hlm'.1 hlm'.2
    have hlam_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p, 0 < cbRBEVal mvK mvM mvL (lamstar ε) p := by
      filter_upwards [hlam_max] with ε hε p
      have hlt : |lamstar ε| < 1 / 5 := abs_lt.mpr
        ⟨by linarith [hε.1.1, hR₁_15], by linarith [hε.1.2, hR₁_15]⟩
      rw [cbRBEVal_def, show (∫ x', mvL (mvM (x', p.2.2), p.2.1) ∂mvK p.2.2) -
        mvL (mvM (p.1, p.2.2), p.2.1) = cbDiff mvK mvM mvL p from rfl, mv_cbDiff]
      cases p.1 <;> simp <;> nlinarith [abs_lt.mp hlt]
    have heq_lam0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), lamstar' ε = lamstar ε := by
      filter_upwards [hIoo_mem, hlam_max, hlam_pos, heq_lam] with ε hε hlm hpos h8
      rw [h8, mv_cb_isLocalMax_unique hε hpos hlm.2.2]
    have hlam'_pow : (fun ε ↦ realEPower (mvQ ε) (cbRBEVal mvK mvM mvL (lamstar' ε)) -
        kernelPredictivenessSignal mvK mvM mvL (mvQ ε) ^ 2 /
          (2 * ((1 / 4 : ℝ) ^ 2 + kernelPredictivenessSignal mvK mvM mvL (mvQ ε) ^ 2)))
        =O[𝓝[>] (0 : ℝ)] (fun ε ↦ kernelPredictivenessSignal mvK mvM mvL (mvQ ε) ^ 3) :=
      hlam_pow.congr' (heq_lam0.mono fun ε h ↦ by dsimp only; rw [h])
        (Eventually.of_forall fun _ ↦ rfl)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hbad
      have hdiff : (fun ε ↦ lamstar' ε - kernelPredictivenessSignal mvK mvM mvL (mvQ ε) /
          ((1 / 8 : ℝ) + kernelPredictivenessSignal mvK mvM mvL (mvQ ε) ^ 2))
          =O[𝓝[>] (0 : ℝ)] (fun ε ↦ (ε / 2) ^ 2) :=
        hbad.congr' (Eventually.of_forall fun _ ↦ rfl)
          (Eventually.mono hIoo_mem fun ε hε ↦ by
            dsimp only; rw [mv_signal ⟨by linarith [hε.1], hε.2⟩])
      refine not_isBigO_lin_of_pos_bound (a := 4) (by norm_num) ?_ hdiff
      filter_upwards [hIoo_mem, heq_lam] with ε hε h8
      have hε' : ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith [hε.1], hε.2⟩
      rw [h8, mv_signal hε']
      have hden_ge : (1 / 8 : ℝ) ≤ 1 / 8 + (ε / 2) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hdiv_le : (ε / 2) / (1 / 8 + (ε / 2) ^ 2) ≤ 4 * ε :=
        (div_le_div_of_nonneg_left (by linarith [hε.1]) (by norm_num) hden_ge).trans_eq (by ring)
      have hpos : 0 ≤ 8 * ε - (ε / 2) / (1 / 8 + (ε / 2) ^ 2) := by linarith [hε.1]
      rw [abs_of_nonneg hpos]
      linarith [hε.1]
    · intro hbad
      have hdiff := hlam'_pow.sub hbad
      have hsub_O : (fun ε ↦ kernelPredictivenessSignal mvK mvM mvL (mvQ ε) ^ 2 /
          (2 * ((1 / 8 : ℝ) + kernelPredictivenessSignal mvK mvM mvL (mvQ ε) ^ 2)) -
          kernelPredictivenessSignal mvK mvM mvL (mvQ ε) ^ 2 /
          (2 * ((1 / 4 : ℝ) ^ 2 + kernelPredictivenessSignal mvK mvM mvL (mvQ ε) ^ 2)))
          =O[𝓝[>] (0 : ℝ)] (fun ε ↦ (ε / 2) ^ 3) := by
        refine hdiff.congr' (Eventually.of_forall fun ε ↦ by dsimp only; ring)
          (Eventually.mono hIoo_mem fun ε hε ↦ by
            dsimp only; rw [mv_signal ⟨by linarith [hε.1], hε.2⟩])
      refine not_isBigO_sq_of_pos_bound (a := 1 / 4) (by norm_num) ?_ hsub_O
      filter_upwards [hIoo_mem] with ε hε
      have hε' : ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith [hε.1], hε.2⟩
      rw [mv_signal hε']
      have hΔ2 : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (by linarith [hε.1])
      have hΔ2_le : (ε / 2) ^ 2 ≤ 1 / 64 := by nlinarith [hε.1, hε.2]
      have hd1 : (0 : ℝ) < 2 * ((1 / 4 : ℝ) ^ 2 + (ε / 2) ^ 2) := by positivity
      have hd2 : (0 : ℝ) < 2 * ((1 / 8 : ℝ) + (ε / 2) ^ 2) := by positivity
      have hprod_le : 2 * ((1 / 4 : ℝ) ^ 2 + (ε / 2) ^ 2) * (2 * ((1 / 8 : ℝ) + (ε / 2) ^ 2))
          ≤ 1 / 16 := by nlinarith
      have hsub_eq : (ε / 2) ^ 2 / (2 * ((1 / 8 : ℝ) + (ε / 2) ^ 2)) -
          (ε / 2) ^ 2 / (2 * ((1 / 4 : ℝ) ^ 2 + (ε / 2) ^ 2)) =
          -((ε / 2) ^ 2 * (1 / 8) /
            (2 * ((1 / 4 : ℝ) ^ 2 + (ε / 2) ^ 2) * (2 * ((1 / 8 : ℝ) + (ε / 2) ^ 2)))) := by
        field_simp [hd1.ne', hd2.ne']; ring
      rw [hsub_eq, abs_neg, abs_of_pos (by positivity)]
      have hge : (1 / 2 : ℝ) * ε ^ 2 ≤
          (ε / 2) ^ 2 * (1 / 8) /
            (2 * ((1 / 4 : ℝ) ^ 2 + (ε / 2) ^ 2) * (2 * ((1 / 8 : ℝ) + (ε / 2) ^ 2))) :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_le).trans_eq' (by ring)
      linarith
    · intro hbad
      have hdiff : (fun ε ↦ lamstar' ε - kernelPredictivenessSignal mvK mvM mvL (mvQ ε) /
          (Var[fun p : Bool × Bool × Unit ↦ mvL (mvM (p.1, p.2.2), p.2.1); mvQ ε] +
            kernelPredictivenessSignal mvK mvM mvL (mvQ ε) ^ 2))
          =O[𝓝[>] (0 : ℝ)] (fun ε ↦ (ε / 2) ^ 2) :=
        hbad.congr' (Eventually.of_forall fun _ ↦ rfl)
          (Eventually.mono hIoo_mem fun ε hε ↦ by
            dsimp only; rw [mv_signal ⟨by linarith [hε.1], hε.2⟩])
      refine not_isBigO_lin_of_pos_bound (a := 4) (by norm_num) ?_ hdiff
      filter_upwards [hIoo_mem, heq_lam] with ε hε h8
      have hε' : ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith [hε.1], hε.2⟩
      rw [h8, mv_var_obs hε', mv_signal hε',
        show (1 / 8 - (ε / 2) ^ 2) + (ε / 2) ^ 2 = (1 / 8 : ℝ) by ring,
        show 8 * ε - (ε / 2) / (1 / 8) = 4 * ε by ring,
        abs_of_pos (by linarith [hε.1] : 0 < 4 * ε)]
    · intro hbad
      have hdiff := hbad.sub hlam'_pow
      have hsub_O : (fun ε ↦ (ε / 2) ^ 2 / (2 * ((1 / 4 : ℝ) ^ 2 + (ε / 2) ^ 2)) -
          (ε / 2) ^ 2 / (2 * (1 / 8 : ℝ))) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ (ε / 2) ^ 3) := by
        refine hdiff.congr' (Eventually.mono hIoo_mem fun ε hε ↦ ?_)
          (Eventually.mono hIoo_mem fun ε hε ↦ ?_)
        · dsimp only
          have hε' : ε ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith [hε.1], hε.2⟩
          rw [mv_var_obs hε', mv_signal hε',
            show (1 / 8 - (ε / 2) ^ 2) + (ε / 2) ^ 2 = (1 / 8 : ℝ) by ring]
          ring
        · dsimp only; rw [mv_signal ⟨by linarith [hε.1], hε.2⟩]
      refine not_isBigO_sq_of_pos_bound (a := 1 / 2) (by norm_num) ?_ hsub_O
      filter_upwards [hIoo_mem] with ε hε
      have hΔ2 : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (by linarith [hε.1])
      have hΔ2_le : (ε / 2) ^ 2 ≤ 1 / 64 := by nlinarith [hε.1, hε.2]
      have hd1 : (0 : ℝ) < 2 * ((1 / 4 : ℝ) ^ 2 + (ε / 2) ^ 2) := by positivity
      have hd1_le : 2 * ((1 / 4 : ℝ) ^ 2 + (ε / 2) ^ 2) ≤ 5 / 32 := by nlinarith
      have hge : (8 / 5 : ℝ) * ε ^ 2 ≤
          (ε / 2) ^ 2 / (2 * ((1 / 4 : ℝ) ^ 2 + (ε / 2) ^ 2)) :=
        (div_le_div_of_nonneg_left hΔ2.le hd1 hd1_le).trans_eq' (by ring)
      have hsub_val : (ε / 2) ^ 2 / (2 * (1 / 8 : ℝ)) = ε ^ 2 := by ring
      rw [hsub_val]
      have hdiff_pos : 0 ≤ (ε / 2) ^ 2 / (2 * ((1 / 4 : ℝ) ^ 2 + (ε / 2) ^ 2)) - ε ^ 2 := by
        linarith [sq_nonneg ε]
      rw [abs_of_nonneg hdiff_pos]
      linarith [sq_nonneg ε]

end MarginalVarianceCounterexample

/-! ### 2. Mutual non-dominance between `cbRBEVal` and `expEVal` (`L462-466`) -/

section NonDominance

private lemma fin3_measure_integral (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (f : Fin 3 → ℝ) :
    ∫ x, f x ∂(ENNReal.ofReal a • Measure.dirac (0 : Fin 3) +
      ENNReal.ofReal b • Measure.dirac (1 : Fin 3) +
      ENNReal.ofReal c • Measure.dirac (2 : Fin 3)) =
      a * f 0 + b * f 1 + c * f 2 := by
  have : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac (0 : Fin 3)) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal b • Measure.dirac (1 : Fin 3)) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac (2 : Fin 3)) := ⟨by simp⟩
  have hint0 : Integrable f (ENNReal.ofReal a • Measure.dirac (0 : Fin 3)) := .of_finite
  have hint1 : Integrable f (ENNReal.ofReal b • Measure.dirac (1 : Fin 3)) := .of_finite
  have hint2 : Integrable f (ENNReal.ofReal c • Measure.dirac (2 : Fin 3)) := .of_finite
  rw [integral_add_measure (hint0.add_measure hint1) hint2,
    integral_add_measure hint0 hint1,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal hc]
  simp only [smul_eq_mul]

private noncomputable def cbBeatsK0 : Measure (Fin 3) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
  ENNReal.ofReal 0 • Measure.dirac 1 +
  ENNReal.ofReal (1 / 2) • Measure.dirac 2

private lemma cbBeatsK0_isProb : IsProbabilityMeasure cbBeatsK0 := by
  refine ⟨?_⟩
  dsimp only [cbBeatsK0]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one, ENNReal.ofReal_zero, add_zero]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private noncomputable def cbBeatsL : Fin 3 × Unit → ℝ :=
  fun p ↦ if p.1 = 0 then 0 else if p.1 = 1 then 1 / 4 else 1

/-- **Coin-betting can strictly beat every exponential e-variable** (`ml_e_values_AISTATS.tex`,
Section 3.1.3, `L462-466`): on `Fin 3 × Unit × Unit` with `0 ≤ l ≤ 1`, `K` placing `1/2` each
on losses `0` and `1`, and `Q` concentrated on loss `1/4`, we have `Var[cbDiff] + Δ^2 = 1/16 <
1/4 = condLossVar`, `cbRBEVal K m l 1` is a valid positive e-variable for `modelXNull K`, and
`realEPower Q (expEVal K m l η) < realEPower Q (cbRBEVal K m l 1)` for every `η : ℝ`. -/
theorem cbRBEVal_beats_expEVal_concrete :
    ∃ (K : Kernel Unit (Fin 3)) (_ : IsMarkovKernel K)
      (m : Fin 3 × Unit → Fin 3) (l : Fin 3 × Unit → ℝ)
      (Q : Measure (Fin 3 × Unit × Unit)) (_ : IsProbabilityMeasure Q),
      Measurable m ∧ Measurable l ∧
      (∀ x y z, 0 ≤ l (m (x, z), y) ∧ l (m (x, z), y) ≤ 1) ∧
      0 < kernelPredictivenessSignal K m l Q ∧
      Var[cbDiff K m l; Q] + kernelPredictivenessSignal K m l Q ^ 2 < condLossVar K m l Q ∧
      IsEVariableFor (cbRBEVal K m l 1) (modelXNull K) ∧
      (∀ p, 0 < cbRBEVal K m l 1 p) ∧
      (∀ η : ℝ, IsEVariableFor (expEVal K m l η) (modelXNull K)) ∧
      ∀ η : ℝ, realEPower Q (expEVal K m l η) < realEPower Q (cbRBEVal K m l 1) := by
  have : IsProbabilityMeasure cbBeatsK0 := cbBeatsK0_isProb
  let K : Kernel Unit (Fin 3) := Kernel.const Unit cbBeatsK0
  let m : Fin 3 × Unit → Fin 3 := fun p ↦ p.1
  let Q : Measure (Fin 3 × Unit × Unit) := Measure.dirac (1, (), ())
  have hm : Measurable m := measurable_fst
  have hl : Measurable cbBeatsL := measurable_of_countable _
  have hl_bdd : ∀ x y z, 0 ≤ cbBeatsL (m (x, z), y) ∧ cbBeatsL (m (x, z), y) ≤ 1 := by
    intro x y z
    fin_cases x <;> simp only [m, cbBeatsL] <;> norm_num
  have hK_int : ∀ (y z : Unit) (f : Fin 3 → ℝ),
      ∫ x', f x' ∂K z = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 2 := by
    intro y z f
    dsimp only [K, cbBeatsK0]
    rw [Kernel.const_apply, fin3_measure_integral _ _ _ (by norm_num) (le_rfl) (by norm_num)]
    ring
  have hcond_mean : ∀ y z, ∫ x', cbBeatsL (m (x', z), y) ∂K z = 1 / 2 := fun y z ↦ by
    rw [hK_int y z]; simp [m, cbBeatsL]
  have hsig : kernelPredictivenessSignal K m cbBeatsL Q = 1 / 4 := by
    rw [kernelPredictivenessSignal_def, integral_dirac, integral_dirac, hcond_mean]
    simp [m, cbBeatsL]; norm_num
  have hcond_var : condLossVar K m cbBeatsL Q = 1 / 4 := by
    rw [condLossVar_def, integral_dirac, variance_eq_sub (.of_discrete), Pi.pow_def,
      hK_int () (), hK_int () ()]
    simp [m, cbBeatsL]; norm_num
  have hcb_var : Var[cbDiff K m cbBeatsL; Q] = 0 := by
    rw [variance_eq_sub (.of_discrete), Pi.pow_def, integral_dirac, integral_dirac]
    ring
  have hcb_eval : ∀ p, 0 < cbRBEVal K m cbBeatsL 1 p := fun ⟨x, y, z⟩ ↦ by
    rw [cbRBEVal_def, hcond_mean]
    fin_cases x <;> simp [m, cbBeatsL] <;> norm_num
  refine ⟨K, inferInstance, m, cbBeatsL, Q, inferInstance, hm, hl, hl_bdd, ?_, ?_, ?_,
    hcb_eval, ?_, ?_⟩
  · rw [hsig]; norm_num
  · rw [hcb_var, hsig, hcond_var]; norm_num
  · refine isEVariableFor_cbRBEVal hm hl one_pos (fun ⟨x', y'⟩ ↦ ?_) (by norm_num)
    simpa [m] using hl_bdd x' y' ()
  · intro η
    refine isEVariableFor_expEVal hm hl fun y z ↦ .of_finite
  · intro η
    have hcb_pow : realEPower Q (cbRBEVal K m cbBeatsL 1) = Real.log (5 / 4) := by
      rw [realEPower_def, integral_dirac, cbRBEVal_def, hcond_mean]
      simp [m, cbBeatsL]; norm_num
    have hexp_pow : realEPower Q (expEVal K m cbBeatsL η) =
        Real.log (2 * Real.exp (-η / 4) / (1 + Real.exp (-η))) := by
      rw [realEPower_def, integral_dirac, expEVal_def, hK_int () ()]
      simp only [m, cbBeatsL]
      norm_num
      congr 1
      have hden_pos : 0 < 1 + Real.exp (-η) := by positivity
      field_simp [hden_pos.ne']
    rw [hcb_pow, hexp_pow]
    let t : ℝ := Real.exp (-η / 4)
    have ht_pos : 0 < t := Real.exp_pos _
    have ht4 : Real.exp (-η) = t ^ 4 := by
      dsimp only [t]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [show Real.exp (-η / 4) = t from rfl, ht4]
    have h1t4 : 0 < 1 + t ^ 4 := by positivity
    have hlt_54 : 2 * t / (1 + t ^ 4) < 5 / 4 := by
      rw [div_lt_div_iff₀ h1t4 (by norm_num)]
      nlinarith [sq_nonneg (t ^ 2 - 3 / 5), sq_nonneg (t - 2 / 3)]
    exact Real.log_lt_log (div_pos (by positivity) h1t4) hlt_54

private noncomputable def expBeatsK0 : Measure (Fin 3) :=
  ENNReal.ofReal (1 / 4) • Measure.dirac 0 +
  ENNReal.ofReal (1 / 4) • Measure.dirac 1 +
  ENNReal.ofReal (1 / 2) • Measure.dirac 2

private lemma expBeatsK0_isProb : IsProbabilityMeasure expBeatsK0 := by
  refine ⟨?_⟩
  dsimp only [expBeatsK0]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private noncomputable def expBeatsL : Fin 3 × Unit → ℝ :=
  fun p ↦ if p.1 = 0 then 0 else if p.1 = 1 then 1 / 2 else 1

/-- **Exponential e-variable can strictly beat every coin-betting e-variable**
(`ml_e_values_AISTATS.tex`, Section 3.1.3, `L398` & `L462-466`): on `Fin 3 × Unit × Unit` with
`0 ≤ l ≤ 1`, full-support `K` placing `(1/4, 1/4, 1/2)` on losses `(0, 1/2, 1)`, and `Q`
concentrated on loss `0`, `expEVal K m l 10` is a valid e-variable for `modelXNull K` and achieves
strictly higher `realEPower Q` than `cbRBEVal K m l lam` for every `lam : ℝ` satisfying
pointwise nonnegativity (and in particular every `lam ∈ [-1, 1]`). -/
theorem expEVal_beats_cbRBEVal_concrete :
    ∃ (K : Kernel Unit (Fin 3)) (_ : IsMarkovKernel K)
      (m : Fin 3 × Unit → Fin 3) (l : Fin 3 × Unit → ℝ)
      (Q : Measure (Fin 3 × Unit × Unit)) (_ : IsProbabilityMeasure Q) (η : ℝ),
      Measurable m ∧ Measurable l ∧
      (∀ x y z, 0 ≤ l (m (x, z), y) ∧ l (m (x, z), y) ≤ 1) ∧
      0 < kernelPredictivenessSignal K m l Q ∧
      IsEVariableFor (expEVal K m l η) (modelXNull K) ∧
      (∀ lam ∈ Icc (-1 : ℝ) 1, IsEVariableFor (cbRBEVal K m l lam) (modelXNull K)) ∧
      (∀ lam : ℝ, (∀ p, 0 ≤ cbRBEVal K m l lam p) →
        realEPower Q (cbRBEVal K m l lam) < realEPower Q (expEVal K m l η)) ∧
      ∀ lam ∈ Icc (-1 : ℝ) 1,
        realEPower Q (cbRBEVal K m l lam) < realEPower Q (expEVal K m l η) := by
  have : IsProbabilityMeasure expBeatsK0 := expBeatsK0_isProb
  let K : Kernel Unit (Fin 3) := Kernel.const Unit expBeatsK0
  let m : Fin 3 × Unit → Fin 3 := fun p ↦ p.1
  let Q : Measure (Fin 3 × Unit × Unit) := Measure.dirac (0, (), ())
  have hm : Measurable m := measurable_fst
  have hl : Measurable expBeatsL := measurable_of_countable _
  have hl_bdd : ∀ x y z, 0 ≤ expBeatsL (m (x, z), y) ∧ expBeatsL (m (x, z), y) ≤ 1 := by
    intro x y z
    fin_cases x <;> simp only [m, expBeatsL] <;> norm_num
  have hK_int : ∀ (y z : Unit) (f : Fin 3 → ℝ),
      ∫ x', f x' ∂K z = (1 / 4 : ℝ) * f 0 + (1 / 4 : ℝ) * f 1 + (1 / 2 : ℝ) * f 2 := by
    intro y z f
    dsimp only [K, expBeatsK0]
    rw [Kernel.const_apply, fin3_measure_integral _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  have hcond_mean : ∀ y z, ∫ x', expBeatsL (m (x', z), y) ∂K z = 5 / 8 := fun y z ↦ by
    rw [hK_int y z]; simp [m, expBeatsL]; norm_num
  have hsig : kernelPredictivenessSignal K m expBeatsL Q = 5 / 8 := by
    rw [kernelPredictivenessSignal_def, integral_dirac, integral_dirac, hcond_mean]
    simp [m, expBeatsL]
  have hexp_eval : Real.log (36 / 11 : ℝ) ≤ realEPower Q (expEVal K m expBeatsL 10) := by
    rw [realEPower_def, integral_dirac, expEVal_def, hK_int () ()]
    simp only [m, expBeatsL]
    norm_num
    have h5 : (6 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
    have hm5 : Real.exp (-5) ≤ 1 / 6 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h5
    have hm10 : Real.exp (-10) ≤ 1 / 36 := by
      have heq : Real.exp (-10) = Real.exp (-5) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [heq]
      nlinarith [Real.exp_pos (-5)]
    have hden_pos : 0 < (1 / 4 : ℝ) + 1 / 4 * Real.exp (-5) + 1 / 2 * Real.exp (-10) := by
      positivity
    have hden_le : (1 / 4 : ℝ) + 1 / 4 * Real.exp (-5) + 1 / 2 * Real.exp (-10) ≤ 11 / 36 := by
      linarith
    have hinv : (36 / 11 : ℝ) ≤
        ((1 / 4 : ℝ) + 1 / 4 * Real.exp (-5) + 1 / 2 * Real.exp (-10))⁻¹ := by
      rw [show (36 / 11 : ℝ) = (11 / 36 : ℝ)⁻¹ by norm_num]
      exact (inv_anti₀ hden_pos hden_le)
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) hinv
  have hcb_beat : ∀ lam : ℝ, (∀ p, 0 ≤ cbRBEVal K m expBeatsL lam p) →
      realEPower Q (cbRBEVal K m expBeatsL lam) < realEPower Q (expEVal K m expBeatsL 10) := by
    intro lam hnn
    have h2 : 0 ≤ cbRBEVal K m expBeatsL lam (2, (), ()) := hnn (2, (), ())
    rw [cbRBEVal_def, hcond_mean] at h2
    simp only [m, expBeatsL] at h2
    norm_num at h2
    have hlam_le : lam ≤ 8 / 3 := by linarith
    have hval0 : cbRBEVal K m expBeatsL lam (0, (), ()) = 1 + lam * (5 / 8) := by
      rw [cbRBEVal_def, hcond_mean]; simp [m, expBeatsL]
    have h0_nn : 0 ≤ 1 + lam * (5 / 8) := hval0 ▸ hnn (0, (), ())
    have hcb_pow : realEPower Q (cbRBEVal K m expBeatsL lam) = Real.log (1 + lam * (5 / 8)) := by
      rw [realEPower_def, integral_dirac, hval0]
    rw [hcb_pow]
    rcases eq_or_lt_of_le h0_nn with hzero | hpos
    · rw [← hzero, Real.log_zero]
      exact lt_of_lt_of_le (Real.log_pos (by norm_num)) hexp_eval
    · have hlt : Real.log (1 + lam * (5 / 8)) < Real.log (36 / 11) :=
        Real.log_lt_log hpos (by linarith)
      exact lt_of_lt_of_le hlt hexp_eval
  have hcb_valid :
      ∀ lam ∈ Icc (-1 : ℝ) 1, IsEVariableFor (cbRBEVal K m expBeatsL lam) (modelXNull K) := by
    intro lam hlam
    refine isEVariableFor_cbRBEVal hm hl one_pos (fun ⟨x', y'⟩ ↦ ?_) ?_
    · simpa [m] using hl_bdd x' y' ()
    · rw [one_div, inv_one, abs_le]; exact hlam
  refine ⟨K, inferInstance, m, expBeatsL, Q, inferInstance, 10, hm, hl, hl_bdd, ?_, ?_,
    hcb_valid, hcb_beat, ?_⟩
  · rw [hsig]; norm_num
  · exact isEVariableFor_expEVal_of_nonneg hm hl (fun ⟨x', y'⟩ ↦ (hl_bdd x' y' ()).1) (by norm_num)
  · intro lam hlam
    refine hcb_beat lam fun ⟨x, y, z⟩ ↦ ?_
    rw [cbRBEVal_def, hcond_mean]
    fin_cases x <;> simp [m, expBeatsL] <;> nlinarith [hlam.1, hlam.2]

end NonDominance

end Papers.arxiv_2610_11388
