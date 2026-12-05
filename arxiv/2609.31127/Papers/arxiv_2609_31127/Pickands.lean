module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. van Parys,
   Bert Zwart, "Large and Moderate Deviations for Conservative Tail-Index Estimation",
   arXiv:2609.31127v1, https://arxiv.org/abs/2609.31127v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31127.Defs

import PaperLib.Probability.Concentration.ChernoffKL
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2609_31127.Coupling
import Papers.arxiv_2609_31127.GammaAndBinomial
import Papers.arxiv_2609_31127.MainHillBounds
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Large Deviations and Consistency of the Pickands Estimator

Formalizes the Pickands estimator analysis from Appendix A of Martijn Gösgens, Bart P. G. van
Parys, and Bert Zwart, *Large and Moderate Deviations for Conservative Tail-Index Estimation*
(`arXiv:2609.31127`), under standard Lean axioms.

## Main declarations

* `pickandsRateFun`, `pickandsRateFun_def`: Pickands large-deviation rate function
  $-\frac{\theta}{4}\log 2 - \frac{1}{4}\log(2 - 2^\theta)$.
* `lem_pickands_rate`: strict inequality `pickandsRateFun θ < rateFun θ` for $\theta \in (0, 1)$
  (`\label{lem:pickands-rate}`).
* `pickands_consistent`: weak consistency $P_{k,n} \stackrel{\mathbb{P}}{\to} 1/\alpha$ for
  $U \in \mathcal{RV}'_{1/\alpha}$ and intermediate sequences $k_n$ divisible by $4$.
* `thm_pickands_limsup`, `thm_pickands`: upper bound on the exponential decay rate of the rescaled
  Pickands estimator $\hat\alpha^{(P)}_{k,n}(\theta) = (1 - \theta)/P_{k,n}$ and strict
  suboptimality relative to the Hill rate (`\label{thm:pickands}`).
* `not_isConservativeAtRate_rescaledPickandsEstimator_of_gt`: failure of conservativeness of the
  rescaled Pickands estimator at any rate $k_n c$ with $c > \mathrm{pickandsRateFun}(\theta)$ (in
  particular at the Hill rate $k_n f(\theta)$).

## Source correspondence

Corresponds to `appendix.tex`: L1–7 (`\label{apx:pickands}`,
`\label{eq:pickands}`, consistency), L9–68 (`\label{thm:pickands}`), and L70–93
(`\label{lem:pickands-rate}`). The binomial Stirling lower bound (`\label{lem:bin-lower}`,
L96–124) is imported from `Papers.arxiv_2609_31127.GammaAndBinomial`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2609_31127

/-! ### 1. Pickands Rate Function and Comparison with the Hill Rate (`\label{lem:pickands-rate}`) -/

/-- Pickands large-deviation rate function
$\theta \mapsto -\frac{\theta}{4}\log 2 - \frac{1}{4}\log(2 - 2^\theta)$
(`\label{thm:pickands}`, `\label{lem:pickands-rate}`). -/
def pickandsRateFun (θ : ℝ) : ℝ :=
  -(θ / 4) * Real.log 2 - (1 / 4) * Real.log (2 - (2 : ℝ) ^ θ)

lemma pickandsRateFun_def (θ : ℝ) :
    pickandsRateFun θ = -(θ / 4) * Real.log 2 - (1 / 4) * Real.log (2 - (2 : ℝ) ^ θ) := (rfl)

private lemma rpow_two_sub_one_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (2 : ℝ) ^ t - 1 ≤ t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log two_pos] at hconv
  have hrpow : (2 : ℝ) ^ t = Real.exp (t * Real.log 2) := by
    rw [Real.rpow_def_of_pos two_pos, mul_comm]
  linarith

private lemma two_sub_rpow_two_pos {t : ℝ} (ht : t < 1) : 0 < 2 - (2 : ℝ) ^ t := by
  have hlt : (2 : ℝ) ^ t < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two ht
  rw [Real.rpow_one] at hlt
  linarith

private lemma pickandsRateFun_eq_half_binaryKLDiv {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    pickandsRateFun θ =
      (1 / 2 : ℝ) * InformationTheory.binaryKLDiv (1 / 2) (Real.exp (-(1 - θ) * Real.log 2)) := by
  have h2θ_pos : 0 < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos two_pos θ
  have h2m_pos : 0 < 2 - (2 : ℝ) ^ θ := two_sub_rpow_two_pos hθ.2
  have hp_eq : Real.exp (-(1 - θ) * Real.log 2) = (2 : ℝ) ^ θ / 2 := by
    rw [show -(1 - θ) * Real.log 2 = Real.log 2 * θ - Real.log 2 by ring,
      Real.exp_sub, Real.exp_log two_pos, ← Real.rpow_def_of_pos two_pos]
  rw [pickandsRateFun_def, InformationTheory.binaryKLDiv_def, hp_eq,
    show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, show 1 - (2 : ℝ) ^ θ / 2 = (2 - (2 : ℝ) ^ θ) / 2 by
      ring,
    show (1 / 2 : ℝ) / ((2 : ℝ) ^ θ / 2) = ((2 : ℝ) ^ θ)⁻¹ by field_simp [h2θ_pos.ne'],
    show (1 / 2 : ℝ) / ((2 - (2 : ℝ) ^ θ) / 2) = (2 - (2 : ℝ) ^ θ)⁻¹ by field_simp [h2m_pos.ne'],
    Real.log_inv, Real.log_inv, Real.log_rpow two_pos]
  ring

private lemma pickandsRateFun_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < pickandsRateFun θ := by
  rw [pickandsRateFun_eq_half_binaryKLDiv hθ]
  have hp_gt : (1 / 2 : ℝ) < Real.exp (-(1 - θ) * Real.log 2) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div]]
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.log_pos one_lt_two, hθ.1])
  have hp_lt : Real.exp (-(1 - θ) * Real.log 2) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith [hθ.2]) (Real.log_pos one_lt_two))
  have hkl_pos : 0 < InformationTheory.binaryKLDiv (1 / 2) (Real.exp (-(1 - θ) * Real.log 2)) :=
    (InformationTheory.binaryKLDiv_pos_iff (by norm_num) ⟨by linarith, hp_lt⟩).mpr hp_gt.ne
  positivity

/-- **Lemma (`\label{lem:pickands-rate}`)**: for every $\theta \in (0, 1)$, the Pickands
large-deviation rate is strictly smaller than the Hill rate
$f(\theta) = -\theta - \log(1-\theta)$. -/
theorem lem_pickands_rate {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    pickandsRateFun θ < rateFun θ := by
  let h : ℝ → ℝ := fun t ↦
    t * Real.log 2 + Real.log (2 - (2 : ℝ) ^ t) - 4 * t - 4 * Real.log (1 - t)
  have hrel : 4 * (rateFun θ - pickandsRateFun θ) = h θ := by
    rw [rateFun_def, pickandsRateFun_def]; dsimp only [h]; ring
  have h0 : h 0 = 0 := by norm_num [h]
  have hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt h
        (4 * t / (1 - t) - 2 * Real.log 2 * (((2 : ℝ) ^ t - 1) / (2 - (2 : ℝ) ^ t))) t := by
    intro t ht
    have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
    have h2mt : 0 < 2 - (2 : ℝ) ^ t := two_sub_rpow_two_pos ht.2
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * Real.log 2) (Real.log 2) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.log 2)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (2 - (2 : ℝ) ^ x))
        (-((2 : ℝ) ^ t * Real.log 2) / (2 - (2 : ℝ) ^ t)) t := by
      have hr : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ x) ((2 : ℝ) ^ t * Real.log 2) t := by
        have hexp := ((hasDerivAt_id t).mul_const (Real.log 2)).exp
        refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
        · rw [Real.rpow_def_of_pos two_pos, mul_comm]; rfl
        · simp only [id_eq, one_mul, Real.rpow_def_of_pos two_pos, mul_comm]
      have hs : HasDerivAt (fun x : ℝ ↦ 2 - (2 : ℝ) ^ x) (-((2 : ℝ) ^ t * Real.log 2)) t := by
        simpa using hr.const_sub 2
      exact hs.log h2mt.ne'
    have hd3 : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 t := by
      simpa using (hasDerivAt_id t).const_mul 4
    have hd4 : HasDerivAt (fun x : ℝ ↦ 4 * Real.log (1 - x)) (-(4 / (1 - t))) t := by
      have hs : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      exact ((hs.log h1mt.ne').const_mul 4).congr_deriv (by ring)
    have htot := ((hd1.add hd2).sub hd3).sub hd4
    refine htot.congr_deriv ?_
    field_simp [h1mt.ne', h2mt.ne']
    ring
  have hcont : ContinuousOn h (Set.Icc 0 θ) := fun t ht ↦
    (hderiv t ⟨ht.1, ht.2.trans_lt hθ.2⟩).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn h (Set.Icc 0 θ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 θ) hcont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht1 : t < 1 := ht.2.trans hθ.2
    rw [(hderiv t ⟨ht.1.le, ht1⟩).deriv]
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have h2mt : 0 < 2 - (2 : ℝ) ^ t := two_sub_rpow_two_pos ht1
    have hle_t : (2 : ℝ) ^ t - 1 ≤ t := rpow_two_sub_one_le ⟨ht.1.le, ht1.le⟩
    have hfrac : ((2 : ℝ) ^ t - 1) / (2 - (2 : ℝ) ^ t) ≤ t / (1 - t) := by
      have hden : 1 - t ≤ 2 - (2 : ℝ) ^ t := by linarith
      calc ((2 : ℝ) ^ t - 1) / (2 - (2 : ℝ) ^ t)
          ≤ t / (2 - (2 : ℝ) ^ t) := div_le_div_of_nonneg_right hle_t h2mt.le
        _ ≤ t / (1 - t) := div_le_div_of_nonneg_left ht.1.le h1mt hden
    have hlog2_lt : Real.log 2 < 2 := by
      have h1 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp two_pos]
        linarith [Real.add_one_lt_exp (one_ne_zero)]
      linarith
    have hmul : 2 * Real.log 2 * (((2 : ℝ) ^ t - 1) / (2 - (2 : ℝ) ^ t)) ≤
        2 * Real.log 2 * (t / (1 - t)) :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    have hpos : 0 < (4 - 2 * Real.log 2) * (t / (1 - t)) :=
      mul_pos (by linarith) (div_pos ht.1 h1mt)
    have hid : 4 * t / (1 - t) - 2 * Real.log 2 * (t / (1 - t)) =
        (4 - 2 * Real.log 2) * (t / (1 - t)) := by ring
    linarith
  have hθ_pos : 0 < h θ := by
    rw [← h0]
    exact hmono ⟨le_rfl, hθ.1.le⟩ ⟨hθ.1.le, le_rfl⟩ hθ.1
  linarith

/-! ### 2. Rényi Transport and Exponential Median / Order-Statistic Distribution -/

/-- Pickands statistic evaluated directly on a triple
`(a, b, c) = (X_{k/4,n}, X_{k/2,n}, X_{k,n})`. -/
private def pickandsOfTriple (a b c : ℝ) : EReal :=
  let r1 := a / b - 1
  let r2 := 1 - c / b
  if r2 ≤ 0 then ⊤
  else if r1 ≤ 0 then ⊥
  else (((Real.log r1 - Real.log r2) / Real.log 2 : ℝ) : EReal)

private lemma measurable_pickandsOfTriple_comp {α : Type*} [MeasurableSpace α]
    {a b c : α → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun x ↦ pickandsOfTriple (a x) (b x) (c x) := by
  let r1 : α → ℝ := fun x ↦ a x / b x - 1
  let r2 : α → ℝ := fun x ↦ 1 - c x / b x
  have hr1 : Measurable r1 := (ha.div hb).sub measurable_const
  have hr2 : Measurable r2 := measurable_const.sub (hc.div hb)
  have hreal : Measurable fun x ↦
      (((Real.log (r1 x) - Real.log (r2 x)) / Real.log 2 : ℝ) : EReal) :=
    continuous_coe_real_ereal.measurable.comp
      (((Real.measurable_log.comp hr1).sub (Real.measurable_log.comp hr2)).div_const _)
  refine Measurable.ite (hr2 measurableSet_Iic) measurable_const ?_
  exact Measurable.ite (hr1 measurableSet_Iic) measurable_const hreal

private lemma prob_rvLaw_pickandsStat_eq_renyi {U : ℝ → ℝ} (hmono : MonotoneOn U (Set.Ioi 1))
    {n k : ℕ} (hk4 : 4 ∣ k) (hk_ge : 4 ≤ k) (hkn : k ≤ n) {S : Set EReal} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin n ↦ rvLaw U) {x : Fin n → ℝ | pickandsStat k x ∈ S} =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1)
        {δ : Fin n → ℝ | pickandsOfTriple
          (tailRestrict U (Real.exp (renyiOrderDec n δ (k / 4))))
          (tailRestrict U (Real.exp (renyiOrderDec n δ (k / 2))))
          (tailRestrict U (Real.exp (renyiOrderDec n δ k))) ∈ S} := by
  let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let i1 : Fin n := ⟨k / 4 - 1, by omega⟩
  let i2 : Fin n := ⟨k / 2 - 1, by omega⟩
  let i3 : Fin n := ⟨k - 1, by omega⟩
  have hi1 : i1.1 + 1 = k / 4 := by dsimp only [i1]; omega
  have hi2 : i2.1 + 1 = k / 2 := by dsimp only [i2]; omega
  have hi3 : i3.1 + 1 = k := by dsimp only [i3]; omega
  let f : (Fin n → ℝ) → EReal := fun y ↦ pickandsOfTriple (y i1) (y i2) (y i3)
  have hf_meas : Measurable f :=
    measurable_pickandsOfTriple_comp (measurable_pi_apply i1) (measurable_pi_apply i2)
      (measurable_pi_apply i3)
  have hdec_meas : Measurable (fun x : Fin n → ℝ ↦ fun i : Fin n ↦ decOrderStatFin x (i.1 + 1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin n (i.1 + 1)
  have htr_meas : Measurable (fun δ : Fin n → ℝ ↦ fun i : Fin n ↦
      tailRestrict U (Real.exp (renyiOrderDec n δ (i.1 + 1)))) :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_tailRestrict hmono).comp Real.measurable_exp).comp
        (measurable_renyiOrderDec n (i.1 + 1))
  have hae_pos : ∀ᵐ δ ∂μE, ∀ j : Fin n, 0 < δ j :=
    ae_all_iff.mpr fun j ↦ (Measure.tendsto_eval_ae_ae (i := j)).eventually (ae_pos_expMeasure 1)
  have hae_eq : (fun δ (i : Fin n) ↦ U (Real.exp (renyiOrderDec n δ (i.1 + 1)))) =ᵐ[μE]
      (fun δ (i : Fin n) ↦ tailRestrict U (Real.exp (renyiOrderDec n δ (i.1 + 1)))) := by
    filter_upwards [hae_pos] with δ hδ; funext i
    have hE_pos : 0 < renyiOrderDec n δ (i.1 + 1) := by
      rw [renyiOrderDec_def]
      have hs := Finset.single_le_sum
        (f := fun j : Fin n ↦ if i.1 + 1 ≤ j.1 + 1 then δ j / ((j.1 : ℝ) + 1) else 0)
        (fun j _ ↦ by split_ifs <;> [exact div_nonneg (hδ j).le (by positivity); exact le_rfl])
        (Finset.mem_univ i)
      rw [ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)] at hs
      exact (div_pos (hδ i) (by positivity)).trans_le hs
    rw [tailRestrict_def, ite_eq_left_iff.mpr (fun h ↦ (h (Real.one_lt_exp_iff.mpr hE_pos)).elim)]
  have hcomp : pickandsStat (n := n) k =
      f ∘ (fun x (i : Fin n) ↦ decOrderStatFin x (i.1 + 1)) := by
    funext x; simp only [Function.comp_apply, f, pickandsStat_def, pickandsOfTriple, hi1, hi2, hi3]
  have h1 : (Measure.pi fun _ : Fin n ↦ rvLaw U) {x : Fin n → ℝ | pickandsStat k x ∈ S} =
      ((Measure.pi fun _ : Fin n ↦ rvLaw U).map (pickandsStat k)) S := by
    rw [Measure.map_apply (measurable_pickandsStat n k) hS]; rfl
  have h2 : (Measure.pi fun _ : Fin n ↦ rvLaw U).map (pickandsStat k) =
      μE.map (f ∘ fun δ (i : Fin n) ↦
        tailRestrict U (Real.exp (renyiOrderDec n δ (i.1 + 1)))) := by
    rw [hcomp, ← Measure.map_map hf_meas hdec_meas,
      map_decOrderStat_rvLaw_eq_map_renyiOrderDec hmono n,
      Measure.map_congr hae_eq, Measure.map_map hf_meas htr_meas]
  rw [h1, h2, Measure.map_apply (hf_meas.comp htr_meas) hS]
  congr 1
  ext δ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, f, hi1, hi2, hi3]

private lemma expMeasure_renyiOrderDec_sub_two_mul_eq (n r : ℕ) (hr : 1 ≤ r) (h2rn : 2 * r ≤ n)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1)
        {δ : Fin n → ℝ | renyiOrderDec n δ r - renyiOrderDec n δ (2 * r) ∈ S} =
      (Measure.pi fun _ : Fin (2 * r - 1) ↦ expMeasure 1)
        {y : Fin (2 * r - 1) → ℝ | decOrderStatFin y r ∈ S} := by
  let idx : Fin (2 * r - 1) := ⟨r - 1, by omega⟩
  have hid : idx.1 + 1 = r := by dsimp only [idx]; omega
  let T : Set (Fin (2 * r - 1) → ℝ) := {v | v idx ∈ S}
  have hT : MeasurableSet T := hS.preimage (measurable_pi_apply idx)
  have hlaw := hasLaw_renyiDiff_sub_orderStats n (2 * r) (by omega) h2rn
  have hmeas_lhs : Measurable
      (fun δ : Fin n → ℝ ↦ fun i : Fin (2 * r - 1) ↦
        renyiOrderDec n δ (i.1 + 1) - renyiOrderDec n δ (2 * r)) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_renyiOrderDec n (i.1 + 1)).sub (measurable_renyiOrderDec n (2 * r))
  have hmeas_rhs : Measurable
      (fun y : Fin (2 * r - 1) → ℝ ↦ fun i : Fin (2 * r - 1) ↦ decOrderStatFin y (i.1 + 1)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_decOrderStatFin (2 * r - 1) (i.1 + 1)
  have hmap := congrArg (fun μ ↦ μ T) hlaw.map_eq
  rw [Measure.map_apply hmeas_lhs hT, Measure.map_apply hmeas_rhs hT] at hmap
  simpa only [T, Set.preimage_ofPred_eq, hid] using hmap

private lemma expMeasure_Ici_eq {t : ℝ} (ht : 0 < t) :
    expMeasure 1 (Set.Ici t) = ENNReal.ofReal (Real.exp (-t)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hIci : (expMeasure 1).real (Set.Ici t) = Real.exp (-t) := by
    have hEq : (expMeasure 1).real (Set.Ici t) = (expMeasure 1).real (Set.Ioi t) := by
      refine le_antisymm ?_ (measureReal_mono Set.Ioi_subset_Ici_self)
      have hsub : Set.Ici t ⊆ ({t} : Set ℝ) ∪ Set.Ioi t := fun x (hx : t ≤ x) ↦
        hx.eq_or_lt.elim (fun h ↦ Or.inl h.symm) Or.inr
      have h0 : (expMeasure 1).real {t} = 0 := by
        rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
      linarith [measureReal_mono (μ := expMeasure 1) hsub,
        measureReal_union_le (μ := expMeasure 1) {t} (Set.Ioi t)]
    rw [hEq, measureReal_Ioi_expMeasure one_pos t,
      ite_eq_left_iff.mpr (fun h ↦ (h ht.le).elim), one_mul]
  rw [← hIci, ofReal_measureReal (measure_ne_top _ _)]

private lemma expMeasure_Iio_eq {t : ℝ} (ht : 0 < t) :
    expMeasure 1 (Set.Iio t) = ENNReal.ofReal (1 - Real.exp (-t)) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hIio : (expMeasure 1).real (Set.Iio t) = 1 - Real.exp (-t) := by
    rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ, measureReal_def,
      expMeasure_Ici_eq ht, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [← hIio, ofReal_measureReal (measure_ne_top _ _)]

private lemma measureReal_decOrderStatFin_lt_ge_binomial_singleton {N r : ℕ}
    (hr1 : 1 ≤ r) (hrN : r ≤ N) {t : ℝ} (ht : 0 < t) :
    (ProbabilityTheory.binomial N
      ⟨Real.exp (-t), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)⟩).real
        {r - 1} ≤
      (Measure.pi fun _ : Fin N ↦ expMeasure 1).real
        {y : Fin N → ℝ | decOrderStatFin y r < t} := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ expMeasure 1
  let p : ℝ := Real.exp (-t)
  have hp0 : 0 ≤ p := (Real.exp_pos _).le
  have hp1 : p ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  let rect : Finset (Fin N) → Set (Fin N → ℝ) := fun S ↦
    Set.univ.pi fun j : Fin N ↦ if j ∈ S then Set.Ici t else Set.Iio t
  let P : Finset (Finset (Fin N)) := Finset.powersetCard (r - 1) Finset.univ
  have hsub : (⋃ S ∈ P, rect S) ⊆ {y : Fin N → ℝ | decOrderStatFin y r < t} := by
    intro y hy
    simp only [Set.mem_iUnion, rect, Set.mem_univ_pi] at hy
    obtain ⟨S, hSP, hyS⟩ := hy
    have hScard : S.card = r - 1 := (Finset.mem_powersetCard.mp hSP).2
    have hfilt : (Finset.univ.filter fun j : Fin N ↦ y j < t) = Sᶜ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      have hj := hyS j
      by_cases hjs : j ∈ S
      · simp only [hjs, ↓reduceIte, Set.mem_Ici] at hj; simp [hjs, not_lt.mpr hj]
      · simp only [hjs, ↓reduceIte, Set.mem_Iio] at hj; simp [hjs, hj]
    simp only [Set.mem_ofPred_eq]
    rw [decOrderStatFin_of_mem y hr1 hrN, TauCeti.orderStatistic_lt_iff, hfilt, Finset.card_compl,
      Fintype.card_fin, hScard]
    dsimp only; omega
  have hdisj : Set.PairwiseDisjoint (↑P : Set (Finset (Fin N))) rect := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    ext j
    have h1 := hy₁ j (Set.mem_univ j)
    have h2 := hy₂ j (Set.mem_univ j)
    by_cases hj1 : j ∈ S₁ <;> by_cases hj2 : j ∈ S₂
    · simp [hj1, hj2]
    · simp only [hj1, ↓reduceIte, Set.mem_Ici] at h1
      simp only [hj2, ↓reduceIte, Set.mem_Iio] at h2
      linarith
    · simp only [hj1, ↓reduceIte, Set.mem_Iio] at h1
      simp only [hj2, ↓reduceIte, Set.mem_Ici] at h2
      linarith
    · simp [hj1, hj2]
  have hmeas_rect : ∀ S ∈ P, MeasurableSet (rect S) := fun S _ ↦
    MeasurableSet.univ_pi fun j ↦ by
      by_cases h : j ∈ S
      · simp [h]
      · simp [h]
  have hrect_val : ∀ S ∈ P,
      μ (rect S) = ENNReal.ofReal (p ^ (r - 1) * (1 - p) ^ (N - (r - 1))) := fun S hSP ↦ by
    have hScard : S.card = r - 1 := (Finset.mem_powersetCard.mp hSP).2
    have hfac : ∀ j : Fin N,
        (expMeasure 1) (if j ∈ S then Set.Ici t else Set.Iio t) =
          if j ∈ S then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := fun j ↦ by
      by_cases h : j ∈ S
      · simp [h, expMeasure_Ici_eq ht, p]
      · simp [h, expMeasure_Iio_eq ht, p]
    rw [show μ (rect S) = ∏ j : Fin N,
        (expMeasure 1) (if j ∈ S then Set.Ici t else Set.Iio t) from Measure.pi_pi _ _,
      Finset.prod_congr rfl (fun j _ ↦ hfac j),
      Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      show (Finset.univ.filter fun j : Fin N ↦ j ∈ S) = S by ext j; simp,
      show (Finset.univ.filter fun j : Fin N ↦ j ∉ S) = Sᶜ by ext j; simp,
      Finset.card_compl, Fintype.card_fin, hScard,
      ← ENNReal.ofReal_pow hp0, ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1),
      ← ENNReal.ofReal_mul (pow_nonneg hp0 _)]
  have hunion : μ (⋃ S ∈ P, rect S) =
      ENNReal.ofReal ((N.choose (r - 1) : ℝ) * p ^ (r - 1) * (1 - p) ^ (N - (r - 1))) := by
    rw [measure_biUnion_finset hdisj hmeas_rect, Finset.sum_congr rfl hrect_val,
      Finset.sum_const, nsmul_eq_mul,
      show P.card = N.choose (r - 1) by simp [P, Finset.card_powersetCard],
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
  have hreal_union : μ.real (⋃ S ∈ P, rect S) =
      (N.choose (r - 1) : ℝ) * p ^ (r - 1) * (1 - p) ^ (N - (r - 1)) := by
    rw [measureReal_def, hunion, ENNReal.toReal_ofReal (by positivity)]
  rw [ProbabilityTheory.binomial_real_singleton]
  exact hreal_union.symm.trans_le (measureReal_mono hsub)

private lemma continuousAt_binaryKLDiv_half {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousAt (fun x : ℝ ↦ InformationTheory.binaryKLDiv x q) (1 / 2) := by
  rw [show (fun x : ℝ ↦ InformationTheory.binaryKLDiv x q) =
      fun x ↦ x * Real.log (x / q) + (1 - x) * Real.log ((1 - x) / (1 - q))
    from funext fun x ↦ InformationTheory.binaryKLDiv_def x q]
  have h1 : (1 / 2 : ℝ) / q ≠ 0 := (div_pos (by norm_num) hq.1).ne'
  have h2 : (1 - (1 / 2 : ℝ)) / (1 - q) ≠ 0 := (div_pos (by norm_num) (sub_pos.mpr hq.2)).ne'
  exact (continuousAt_id.mul ((continuousAt_id.div_const q).log h1)).add
    ((continuousAt_const.sub continuousAt_id).mul
      (((continuousAt_const.sub continuousAt_id).div_const (1 - q)).log h2))

private lemma tendsto_div_two_mul_sub_one :
    Tendsto (fun r : ℕ ↦ (r : ℝ) / ((2 * r - 1 : ℕ) : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hlim : Tendsto (fun r : ℕ ↦ (2 - (r : ℝ)⁻¹)⁻¹) atTop (𝓝 (2 - 0)⁻¹) :=
    (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀
      (by norm_num)
  norm_num only [sub_zero, one_div] at hlim ⊢
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2r : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
  have hne : 2 * (r : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [h2r]; field_simp [hr0, hne]

private lemma measureReal_decOrderStatFin_ge_le_exp_neg_mul_binaryKLDiv {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) {b : ℝ} (hb : 0 < b) (hbk : Real.exp (-b) ≤ (k : ℝ) / (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {e : Fin n → ℝ | b ≤ decOrderStatFin e k} ≤
      Real.exp (-(n : ℝ) * InformationTheory.binaryKLDiv ((k : ℝ) / (n : ℝ)) (Real.exp (-b))) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let X : Fin n → (Fin n → ℝ) → ℝ := fun j e ↦ if b ≤ e j then 1 else 0
  have hindep : iIndepFun X μ :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ expMeasure 1) (fun _ ↦ aemeasurable_id)).comp
      (fun _ x ↦ if b ≤ x then (1 : ℝ) else 0)
      (fun _ ↦ Measurable.ite measurableSet_Ici measurable_const measurable_const)
  have hmeas : ∀ j ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X j) μ := fun j _ ↦
    ((Measurable.ite measurableSet_Ici measurable_const measurable_const).comp
      (measurable_pi_apply j)).aemeasurable
  have hbdd : ∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ e ∂μ, X j e ∈ Set.Icc (0 : ℝ) 1 :=
    fun j _ ↦ ae_of_all _ fun e ↦ by dsimp only [X]; split_ifs <;> norm_num
  have hmean_j : ∀ j : Fin n, ∫ e, X j e ∂μ = Real.exp (-b) := fun j ↦ by
    have hev := measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) j
    have hpre : X j = ((fun e : Fin n → ℝ ↦ e j) ⁻¹' Set.Ici b).indicator 1 := by
      ext e; by_cases hbe : b ≤ e j <;> simp [X, hbe]
    rw [hpre, integral_indicator_one (measurableSet_Ici.preimage (measurable_pi_apply j)),
      hev.measureReal_preimage measurableSet_Ici.nullMeasurableSet, measureReal_def,
      expMeasure_Ici_eq hb, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hmean : ∑ j ∈ (Finset.univ : Finset (Fin n)), ∫ e, X j e ∂μ ≤
      ((Finset.univ : Finset (Fin n)).card : ℝ) * Real.exp (-b) := by
    simp [hmean_j]
  have hsub : {e : Fin n → ℝ | b ≤ decOrderStatFin e k} ⊆
      {e : Fin n → ℝ | ((k : ℝ) / (n : ℝ)) * (n : ℝ) ≤
        ∑ j ∈ (Finset.univ : Finset (Fin n)), X j e} := fun e he ↦ by
    simp only [Set.mem_ofPred_eq] at he ⊢
    have hnot : ¬ decOrderStatFin e k < b := not_lt.mpr he
    rw [decOrderStatFin_of_mem e hk1 hkn, TauCeti.orderStatistic_lt_iff] at hnot
    dsimp only at hnot
    have hsplit : (Finset.univ.filter fun j : Fin n ↦ e j < b).card +
        (Finset.univ.filter fun j : Fin n ↦ b ≤ e j).card = n := by
      have h1 : ∀ j : Fin n, (if e j < b then 1 else 0) + (if b ≤ e j then 1 else 0) = 1 :=
        fun j ↦ by by_cases hjb : e j < b <;> simp [hjb, not_lt.mp]
      simpa [Finset.sum_add_distrib, Finset.sum_boole] using
        Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦ h1 j
    have hcard_ge : k ≤ (Finset.univ.filter fun j : Fin n ↦ b ≤ e j).card := by omega
    have hsum_eq : ∑ j : Fin n, X j e =
        ((Finset.univ.filter fun j : Fin n ↦ b ≤ e j).card : ℝ) := by
      simp [X, Finset.sum_boole]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk1.trans hkn)
    rw [hsum_eq, div_mul_cancel₀ _ hn_pos.ne']
    exact_mod_cast hcard_ge
  have hkn_le1 : (k : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (hk1.trans hkn))).mpr (by exact_mod_cast hkn)
  have hch := hindep.measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv hmeas hbdd
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)) hmean hbk hkn_le1
  simp only [Finset.card_univ, Fintype.card_fin] at hch
  exact (measureReal_mono (μ := μ) hsub).trans hch

private lemma tendsto_prob_abs_decOrderStatFin_sub_log_two_gt {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun r : ℕ ↦ (Measure.pi fun _ : Fin (2 * r - 1) ↦ expMeasure 1)
      {y : Fin (2 * r - 1) → ℝ | δ < |decOrderStatFin y r - Real.log 2|}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let δ' : ℝ := min δ (Real.log 2 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (half_pos (Real.log_pos one_lt_two))
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  let b₁ : ℝ := Real.log 2 - δ'
  let b₂ : ℝ := Real.log 2 + δ'
  have hb₁_pos : 0 < b₁ := by
    have : δ' ≤ Real.log 2 / 2 := min_le_right _ _
    dsimp only [b₁]; linarith [Real.log_pos one_lt_two]
  have hb₂_pos : 0 < b₂ := by linarith [Real.log_pos one_lt_two]
  have hq₁_gt : (1 / 2 : ℝ) < Real.exp (-b₁) := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div]]
    exact Real.exp_lt_exp.mpr (by dsimp only [b₁]; linarith)
  have hq₁_lt : Real.exp (-b₁) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb₁_pos)
  have hq₂_lt : Real.exp (-b₂) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div]]
    exact Real.exp_lt_exp.mpr (by dsimp only [b₂]; linarith)
  have h2rm1 : Tendsto (fun r : ℕ ↦ ((2 * r - 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_atTop.mpr fun M ↦
      ⟨M + 1, fun r hr ↦ by omega⟩)
  have hlo : Tendsto (fun r : ℕ ↦ (Measure.pi fun _ : Fin (2 * r - 1) ↦ expMeasure 1)
      {y : Fin (2 * r - 1) → ℝ | decOrderStatFin y r < b₁}) atTop (𝓝 0) := by
    have hkl : Tendsto (fun r : ℕ ↦ InformationTheory.binaryKLDiv
        ((r : ℝ) / ((2 * r - 1 : ℕ) : ℝ)) (Real.exp (-b₁))) atTop
        (𝓝 (InformationTheory.binaryKLDiv (1 / 2) (Real.exp (-b₁)))) :=
      (continuousAt_binaryKLDiv_half ⟨by linarith, hq₁_lt⟩).tendsto.comp tendsto_div_two_mul_sub_one
    have hkl_pos : 0 < InformationTheory.binaryKLDiv (1 / 2) (Real.exp (-b₁)) :=
      (InformationTheory.binaryKLDiv_pos_iff (by norm_num) ⟨by linarith, hq₁_lt⟩).mpr hq₁_gt.ne
    have hexp_zero : Tendsto (fun r : ℕ ↦ ENNReal.ofReal (Real.exp
        (-((2 * r - 1 : ℕ) : ℝ) * InformationTheory.binaryKLDiv
          ((r : ℝ) / ((2 * r - 1 : ℕ) : ℝ)) (Real.exp (-b₁))))) atTop (𝓝 0) := by
      have hprod : Tendsto (fun r : ℕ ↦ ((2 * r - 1 : ℕ) : ℝ) *
          InformationTheory.binaryKLDiv ((r : ℝ) / ((2 * r - 1 : ℕ) : ℝ)) (Real.exp (-b₁)))
          atTop atTop := h2rm1.atTop_mul_pos hkl_pos hkl
      have hneg := tendsto_neg_atTop_atBot.comp hprod
      simpa [neg_mul] using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hneg)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop 1,
      tendsto_div_two_mul_sub_one.eventually (Iio_mem_nhds hq₁_gt)] with r hr hlt
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_decOrderStatFin_lt_le_exp_neg_mul_binaryKLDiv hr (by omega) hb₁_pos hlt.le)
  have hhi : Tendsto (fun r : ℕ ↦ (Measure.pi fun _ : Fin (2 * r - 1) ↦ expMeasure 1)
      {y : Fin (2 * r - 1) → ℝ | b₂ ≤ decOrderStatFin y r}) atTop (𝓝 0) := by
    have hkl : Tendsto (fun r : ℕ ↦ InformationTheory.binaryKLDiv
        ((r : ℝ) / ((2 * r - 1 : ℕ) : ℝ)) (Real.exp (-b₂))) atTop
        (𝓝 (InformationTheory.binaryKLDiv (1 / 2) (Real.exp (-b₂)))) :=
      (continuousAt_binaryKLDiv_half ⟨Real.exp_pos _, by linarith⟩).tendsto.comp
        tendsto_div_two_mul_sub_one
    have hkl_pos : 0 < InformationTheory.binaryKLDiv (1 / 2) (Real.exp (-b₂)) :=
      (InformationTheory.binaryKLDiv_pos_iff (by norm_num)
        ⟨Real.exp_pos _, by linarith⟩).mpr hq₂_lt.ne'
    have hexp_zero : Tendsto (fun r : ℕ ↦ ENNReal.ofReal (Real.exp
        (-((2 * r - 1 : ℕ) : ℝ) * InformationTheory.binaryKLDiv
          ((r : ℝ) / ((2 * r - 1 : ℕ) : ℝ)) (Real.exp (-b₂))))) atTop (𝓝 0) := by
      have hprod : Tendsto (fun r : ℕ ↦ ((2 * r - 1 : ℕ) : ℝ) *
          InformationTheory.binaryKLDiv ((r : ℝ) / ((2 * r - 1 : ℕ) : ℝ)) (Real.exp (-b₂)))
          atTop atTop := h2rm1.atTop_mul_pos hkl_pos hkl
      have hneg := tendsto_neg_atTop_atBot.comp hprod
      simpa [neg_mul] using ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hneg)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop 1,
      tendsto_div_two_mul_sub_one.eventually (Ioi_mem_nhds hq₂_lt)] with r hr hgt
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_decOrderStatFin_ge_le_exp_neg_mul_binaryKLDiv hr (by omega) hb₂_pos hgt.le)
  have hsum : Tendsto (fun r : ℕ ↦
      (Measure.pi fun _ : Fin (2 * r - 1) ↦ expMeasure 1)
        {y : Fin (2 * r - 1) → ℝ | decOrderStatFin y r < b₁} +
      (Measure.pi fun _ : Fin (2 * r - 1) ↦ expMeasure 1)
        {y : Fin (2 * r - 1) → ℝ | b₂ ≤ decOrderStatFin y r}) atTop (𝓝 0) := by
    simpa using hlo.add hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun r ↦ ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro y hy
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hy ⊢
  rcases lt_or_ge (decOrderStatFin y r) b₁ with h1 | h1
  · exact Or.inl h1
  · right; dsimp only [b₁, b₂] at h1 ⊢
    rw [lt_abs] at hy
    rcases hy with hgt | hlt <;> linarith

private lemma tendsto_prob_renyiOrderDec_lt_log_div {k : ℕ → ℕ} (hk : IsIntermediateSeq k) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1)
      {δ : Fin n → ℝ | renyiOrderDec n δ (k n) <
        Real.log ((n : ℝ) / (k n : ℝ)) - Real.log 2}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hη : (1 : ℝ) < 2 := one_lt_two
  have hL : 0 < (2 : ℝ) - 1 - Real.log 2 := by
    linarith [Real.log_lt_sub_one_of_pos two_pos (by norm_num : (2 : ℝ) ≠ 1)]
  let r : ℝ := ((2 : ℝ) - 1 - Real.log 2) / 2
  have hr_pos : 0 < r := half_pos hL
  have hlam : Tendsto (fun n : ℕ ↦ r * (k n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1).const_mul_atTop hr_pos
  have hbd : ∀ᶠ n in atTop, r * (k n : ℝ) / (k n : ℝ) ≤ r := by
    filter_upwards [hk.eventually_le 1] with n hk1
    have hk0 : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel_right₀ _ hk0]
  have hld := intermediate_exp_orderStat_ld_of_eventually_le hk (hlam.eventually_gt_atTop 0) hη
    (by dsimp only [r]; linarith) hbd
  let G : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
    {e : Fin n → ℝ | Real.log ((n : ℝ) / (k n : ℝ)) - Real.log 2 ≤ decOrderStatFin e (k n)}
  have hGc_eq : ∀ n, (G n)ᶜ =
      {e : Fin n → ℝ | decOrderStatFin e (k n) < Real.log ((n : ℝ) / (k n : ℝ)) - Real.log 2} :=
    fun n ↦ by ext e; simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hG_meas : ∀ n, MeasurableSet (G n) := fun n ↦
    measurableSet_le measurable_const (measurable_decOrderStatFin n (k n))
  have hG_one := (tendsto_measure_one_of_compl_ld hG_meas hlam (by simpa [hGc_eq] using hld)).2
  have hcompl_real : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1).real (G n)ᶜ)
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1).real (G n)ᶜ) =
        fun n ↦ 1 - (Measure.pi fun _ : Fin n ↦ expMeasure 1).real (G n) := funext fun n ↦ by
      rw [measureReal_compl (hG_meas n), probReal_univ]
    rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hG_one
  have hcompl_enn : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1) (G n)ᶜ)
      atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal hcompl_real).congr fun n ↦
      ofReal_measureReal (measure_ne_top _ _)
  refine hcompl_enn.congr' ?_
  filter_upwards [hk.eventually_le 1, hk.eventually_lt] with n hk1 hkn
  rw [hGc_eq, expMeasure_renyiOrderDec_lt_eq n (k n) hk1 hkn.le]

/-! ### 3. Weak Consistency of the Pickands Estimator (`appendix.tex` L7) -/

/-- Weak consistency of the Pickands estimator: $P_{k,n} \stackrel{\mathbb{P}}{\to} 1/\alpha$ for
every $U \in \mathcal{RV}'_{1/\alpha}$ and every intermediate sequence $k_n$ eventually divisible
by $4$ (`appendix.tex` L7). -/
theorem pickands_consistent {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hk4 : ∀ᶠ n in atTop, 4 ∣ k n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ rvLaw U)
      {x : Fin n → ℝ | pickandsStat (k n) x ≤ (((1 / α - ε : ℝ) : EReal)) ∨
        (((1 / α + ε : ℝ) : EReal)) ≤ pickandsStat (k n) x}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let B : ℝ := (2 : ℝ) ^ (1 / α)
  have hB_gt1 : 1 < B := Real.one_lt_rpow one_lt_two (one_div_pos.mpr hα)
  have hB_pos : 0 < B := zero_lt_one.trans hB_gt1
  have h1mB_pos : 0 < 1 - B⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hB_gt1)
  have hF_val : (Real.log (B - 1) - Real.log (1 - B⁻¹)) / Real.log 2 = 1 / α := by
    have hdiv : (B - 1) / (1 - B⁻¹) = B := by field_simp [hB_pos.ne', h1mB_pos.ne']
    rw [← Real.log_div (sub_pos.mpr hB_gt1).ne' h1mB_pos.ne', hdiv,
      Real.log_rpow two_pos, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  let F : ℝ × ℝ → ℝ := fun p ↦ (Real.log (p.1 - 1) - Real.log (1 - p.2⁻¹)) / Real.log 2
  have hF_cont : ContinuousAt F (B, B) := by
    refine (((continuous_fst.sub continuous_const).continuousAt.log (sub_pos.mpr hB_gt1).ne').sub
      ((continuousAt_const.sub (continuous_snd.continuousAt.inv₀ hB_pos.ne')).log
        h1mB_pos.ne')).div_const _
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.continuousAt_iff.mp hF_cont ε hε
  let η' : ℝ := min (η / 2) ((B - 1) / 2)
  have hη'_pos : 0 < η' := lt_min (half_pos hη_pos) (half_pos (sub_pos.mpr hB_gt1))
  let gLo : ℝ × ℝ → ℝ := fun p ↦ (1 - p.1) * Real.exp ((1 - p.1) * p.2 / α)
  let gHi : ℝ × ℝ → ℝ := fun p ↦ (1 + p.1) * Real.exp ((1 + p.1) * p.2 / α)
  have hgLo_val : gLo (0, Real.log 2) = B := by
    dsimp only [gLo, B]; rw [sub_zero, one_mul, one_mul, Real.rpow_def_of_pos two_pos]
    congr 1; ring
  have hgHi_val : gHi (0, Real.log 2) = B := by
    dsimp only [gHi, B]; rw [add_zero, one_mul, one_mul, Real.rpow_def_of_pos two_pos]
    congr 1; ring
  have hgLo_cont : Continuous gLo :=
    (continuous_const.sub continuous_fst).mul
      (Real.continuous_exp.comp
        (((continuous_const.sub continuous_fst).mul continuous_snd).div_const α))
  have hgHi_cont : Continuous gHi :=
    (continuous_const.add continuous_fst).mul
      (Real.continuous_exp.comp
        (((continuous_const.add continuous_fst).mul continuous_snd).div_const α))
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.continuousAt_iff.mp
    (hgLo_cont.continuousAt (x := (0, Real.log 2))) η' hη'_pos
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.continuousAt_iff.mp
    (hgHi_cont.continuousAt (x := (0, Real.log 2))) η' hη'_pos
  let ρ : ℝ := min (min ρ₁ ρ₂) (Real.log 2 / 2)
  have hρ_pos : 0 < ρ := lt_min (lt_min hρ₁_pos hρ₂_pos) (half_pos (Real.log_pos one_lt_two))
  have hρ_le1 : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_le2 : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  let e₀ : ℝ := ρ / 2
  let δ₀ : ℝ := ρ / 2
  have he₀_pos : 0 < e₀ := half_pos hρ_pos
  have hδ₀_pos : 0 < δ₀ := half_pos hρ_pos
  have hδ₀_lt_log2 : δ₀ < Real.log 2 := by
    have : ρ ≤ Real.log 2 / 2 := min_le_right _ _
    dsimp only [δ₀]; linarith [Real.log_pos one_lt_two]
  have hpot := potterSet_nonempty_and_tendsto_potterRate hα hU.monotoneOn hU.isRegularlyVarying
  let bn : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) / (k n : ℝ)) - Real.log 2
  have hbn_atTop : Tendsto bn atTop atTop :=
    (Real.tendsto_log_atTop.comp hk.tendsto_div_atTop).atTop_add
      (tendsto_const_nhds (x := -Real.log 2))
  have hexp_bn_atTop : Tendsto (fun n ↦ Real.exp (bn n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hbn_atTop
  have hprob_bn : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ expMeasure 1)
      {δ : Fin n → ℝ | renyiOrderDec n δ (k n) < bn n}) atTop (𝓝 0) :=
    tendsto_prob_renyiOrderDec_lt_log_div hk
  have hm_atTop : Tendsto (fun n ↦ k n / 4) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hk.eventually_le (4 * M))
      exact ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
  have h2m_atTop : Tendsto (fun n ↦ 2 * (k n / 4)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hm_atTop.eventually (eventually_ge_atTop M))
      exact ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
  have hprob_M : Tendsto (fun n ↦ (Measure.pi fun _ : Fin (2 * (k n / 4) - 1) ↦ expMeasure 1)
      {y | δ₀ < |decOrderStatFin y (k n / 4) - Real.log 2|}) atTop (𝓝 0) :=
    (tendsto_prob_abs_decOrderStatFin_sub_log_two_gt hδ₀_pos).comp hm_atTop
  have hprob_N : Tendsto (fun n ↦ (Measure.pi fun _ : Fin (2 * (2 * (k n / 4)) - 1) ↦ expMeasure 1)
      {y | δ₀ < |decOrderStatFin y (2 * (k n / 4)) - Real.log 2|}) atTop (𝓝 0) :=
    (tendsto_prob_abs_decOrderStatFin_sub_log_two_gt hδ₀_pos).comp h2m_atTop
  have hsum_zero : Tendsto (fun n ↦
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) {δ | renyiOrderDec n δ (k n) < bn n} +
      (Measure.pi fun _ : Fin (2 * (k n / 4) - 1) ↦ expMeasure 1)
        {y | δ₀ < |decOrderStatFin y (k n / 4) - Real.log 2|} +
      (Measure.pi fun _ : Fin (2 * (2 * (k n / 4)) - 1) ↦ expMeasure 1)
        {y | δ₀ < |decOrderStatFin y (2 * (k n / 4)) - Real.log 2|}) atTop (𝓝 0) := by
    simpa using (hprob_bn.add hprob_M).add hprob_N
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hk4, hk.eventually_le 4, hk.eventually_lt,
    hbn_atTop.eventually_gt_atTop 0,
    hexp_bn_atTop.eventually hpot.1,
    (hpot.2.comp hexp_bn_atTop).eventually (Iio_mem_nhds he₀_pos)] with
    n hdiv hk_ge hkn hbn_pos hpot_ne hpot_lt
  set m : ℕ := k n / 4
  have hm1 : 1 ≤ m := by omega
  have h2m : 2 * m = k n / 2 := by omega
  have h4m : 4 * m = k n := by omega
  let S : Set EReal := Set.Iic (((1 / α - ε : ℝ) : EReal)) ∪ Set.Ici (((1 / α + ε : ℝ) : EReal))
  have hS : MeasurableSet S := measurableSet_Iic.union measurableSet_Ici
  rw [show {x : Fin n → ℝ | pickandsStat (k n) x ≤ (((1 / α - ε : ℝ) : EReal)) ∨
        (((1 / α + ε : ℝ) : EReal)) ≤ pickandsStat (k n) x} =
      {x | pickandsStat (k n) x ∈ S} from rfl,
    prob_rvLaw_pickandsStat_eq_renyi hU.monotoneOn hdiv hk_ge hkn.le hS]
  let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let B₁ : Set (Fin n → ℝ) := {δ | renyiOrderDec n δ (k n) < bn n}
  let B₂ : Set (Fin n → ℝ) :=
    {δ | δ₀ < |renyiOrderDec n δ m - renyiOrderDec n δ (2 * m) - Real.log 2|}
  let B₃ : Set (Fin n → ℝ) :=
    {δ | δ₀ < |renyiOrderDec n δ (2 * m) - renyiOrderDec n δ (4 * m) - Real.log 2|}
  have hinc : {δ : Fin n → ℝ | pickandsOfTriple
      (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 4))))
      (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 2))))
      (tailRestrict U (Real.exp (renyiOrderDec n δ (k n)))) ∈ S} ⊆ (B₁ ∪ B₂) ∪ B₃ := by
    intro δ hδ
    by_contra hnot
    simp only [Set.mem_union, not_or, B₁, B₂, B₃, Set.mem_ofPred_eq, not_lt] at hnot
    obtain ⟨⟨hE4, hM⟩, hN⟩ := hnot
    have hM_pos : 0 < renyiOrderDec n δ m - renyiOrderDec n δ (2 * m) := by
      linarith [(abs_le.mp hM).1]
    have hN_pos : 0 < renyiOrderDec n δ (2 * m) - renyiOrderDec n δ (4 * m) := by
      linarith [(abs_le.mp hN).1]
    have hE4_le_E2 : renyiOrderDec n δ (4 * m) ≤ renyiOrderDec n δ (2 * m) := by linarith
    have hE2_le_E1 : renyiOrderDec n δ (2 * m) ≤ renyiOrderDec n δ m := by linarith
    have hE4_ge : bn n ≤ renyiOrderDec n δ (4 * m) := by rwa [h4m]
    have hE4_pos : 0 < renyiOrderDec n δ (4 * m) := hbn_pos.trans_le hE4_ge
    have hE2_pos : 0 < renyiOrderDec n δ (2 * m) := hE4_pos.trans_le hE4_le_E2
    have hE1_pos : 0 < renyiOrderDec n δ m := hE2_pos.trans_le hE2_le_E1
    have htr1 : tailRestrict U (Real.exp (renyiOrderDec n δ m)) =
        U (Real.exp (renyiOrderDec n δ m)) := by
      rw [tailRestrict_def,
        ite_eq_left_iff.mpr (fun h ↦ (h (Real.one_lt_exp_iff.mpr hE1_pos)).elim)]
    have htr2 : tailRestrict U (Real.exp (renyiOrderDec n δ (2 * m))) =
        U (Real.exp (renyiOrderDec n δ (2 * m))) := by
      rw [tailRestrict_def,
        ite_eq_left_iff.mpr (fun h ↦ (h (Real.one_lt_exp_iff.mpr hE2_pos)).elim)]
    have htr4 : tailRestrict U (Real.exp (renyiOrderDec n δ (4 * m))) =
        U (Real.exp (renyiOrderDec n δ (4 * m))) := by
      rw [tailRestrict_def,
        ite_eq_left_iff.mpr (fun h ↦ (h (Real.one_lt_exp_iff.mpr hE4_pos)).elim)]
    set e : ℝ := potterRate U α (Real.exp (bn n))
    have he_nn : 0 ≤ e := potterRate_nonneg U α (Real.exp (bn n))
    have he_lt : e < e₀ := hpot_lt
    have hratio : ∀ {x y : ℝ}, bn n ≤ y → y ≤ x → |x - y - Real.log 2| ≤ δ₀ →
        |U (Real.exp x) / U (Real.exp y) - B| ≤ η' := fun {x y} hy hxy hd ↦ by
      have hbds := potterRate_bounds hpot_ne (Real.exp_pos y) (Real.exp_le_exp.mpr hy)
        (Real.exp_le_exp.mpr hxy)
      rw [← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        show (x - y) * ((1 - e) / α) = (1 - e) * (x - y) / α by ring,
        show (x - y) * ((1 + e) / α) = (1 + e) * (x - y) / α by ring] at hbds
      have hdist : dist (e, x - y) (0, Real.log 2) < ρ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg he_nn]
        exact max_lt (he_lt.trans (half_lt_self hρ_pos)) (hd.trans_lt (half_lt_self hρ_pos))
      have hlo_d := hρ₁ (hdist.trans_le hρ_le1)
      have hhi_d := hρ₂ (hdist.trans_le hρ_le2)
      rw [hgLo_val, Real.dist_eq, abs_lt] at hlo_d
      rw [hgHi_val, Real.dist_eq, abs_lt] at hhi_d
      rw [abs_le]; exact ⟨by linarith [hbds.1, hlo_d.1], by linarith [hbds.2, hhi_d.2]⟩
    set u : ℝ := U (Real.exp (renyiOrderDec n δ m)) / U (Real.exp (renyiOrderDec n δ (2 * m)))
    set v : ℝ := U (Real.exp (renyiOrderDec n δ (2 * m))) / U (Real.exp (renyiOrderDec n δ (4 * m)))
    have hu : |u - B| ≤ η' := hratio (hE4_ge.trans hE4_le_E2) hE2_le_E1 hM
    have hv : |v - B| ≤ η' := hratio hE4_ge hE4_le_E2 hN
    have hu_gt1 : 1 < u := by
      have : η' ≤ (B - 1) / 2 := min_le_right _ _
      linarith [(abs_le.mp hu).1]
    have hv_gt1 : 1 < v := by
      have : η' ≤ (B - 1) / 2 := min_le_right _ _
      linarith [(abs_le.mp hv).1]
    have hU2_pos : 0 < U (Real.exp (renyiOrderDec n δ (2 * m))) :=
      hU.pos (Real.one_lt_exp_iff.mpr hE2_pos)
    have hU4_pos : 0 < U (Real.exp (renyiOrderDec n δ (4 * m))) :=
      hU.pos (Real.one_lt_exp_iff.mpr hE4_pos)
    have hr1_pos : 0 < u - 1 := sub_pos.mpr hu_gt1
    have hr2_eq : 1 - U (Real.exp (renyiOrderDec n δ (4 * m))) /
        U (Real.exp (renyiOrderDec n δ (2 * m))) = 1 - v⁻¹ := by
      dsimp only [v]; rw [inv_div]
    have hr2_pos : 0 < 1 - v⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hv_gt1)
    have hF_dist : |F (u, v) - 1 / α| < ε := by
      have hdist : dist (u, v) (B, B) < η := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (hu.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη_pos)))
          (hv.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη_pos)))
      have := hη_ball hdist
      rwa [show F (B, B) = 1 / α from hF_val, Real.dist_eq] at this
    have hpick_eq : pickandsOfTriple
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 4))))
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 2))))
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n)))) = ((F (u, v) : ℝ) : EReal) := by
      rw [show k n / 4 = m from rfl, ← h2m, ← h4m, htr1, htr2, htr4]
      dsimp only [pickandsOfTriple, F]
      rw [hr2_eq, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hr2_pos h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hr1_pos h).elim)]
    simp only [Set.mem_ofPred_eq, hpick_eq, S, Set.mem_union, Set.mem_Iic, Set.mem_Ici,
      EReal.coe_le_coe_iff] at hδ
    rw [abs_sub_lt_iff] at hF_dist
    rcases hδ with h1 | h2 <;> linarith
  have hB2_eq : μE B₂ = (Measure.pi fun _ : Fin (2 * m - 1) ↦ expMeasure 1)
      {y | δ₀ < |decOrderStatFin y m - Real.log 2|} := by
    have hS2 : MeasurableSet {z : ℝ | δ₀ < |z - Real.log 2|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
    exact expMeasure_renyiOrderDec_sub_two_mul_eq n m hm1 (by omega) hS2
  have hB3_eq : μE B₃ = (Measure.pi fun _ : Fin (2 * (2 * m) - 1) ↦ expMeasure 1)
      {y | δ₀ < |decOrderStatFin y (2 * m) - Real.log 2|} := by
    have hS3 : MeasurableSet {z : ℝ | δ₀ < |z - Real.log 2|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const _))
    have hB3 : B₃ =
        {δ | renyiOrderDec n δ (2 * m) - renyiOrderDec n δ (2 * (2 * m)) ∈
          {z : ℝ | δ₀ < |z - Real.log 2|}} := by
      ext δ; simp only [B₃, Set.mem_ofPred_eq, show 2 * (2 * m) = 4 * m by omega]
    rw [hB3]
    exact expMeasure_renyiOrderDec_sub_two_mul_eq n (2 * m) (by omega) (by omega) hS3
  calc μE {δ : Fin n → ℝ | pickandsOfTriple
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 4))))
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 2))))
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n)))) ∈ S}
      ≤ μE ((B₁ ∪ B₂) ∪ B₃) := measure_mono hinc
    _ ≤ μE (B₁ ∪ B₂) + μE B₃ := measure_union_le _ _
    _ ≤ (μE B₁ + μE B₂) + μE B₃ := by gcongr; exact measure_union_le _ _
    _ = μE B₁ + (Measure.pi fun _ : Fin (2 * m - 1) ↦ expMeasure 1)
          {y | δ₀ < |decOrderStatFin y m - Real.log 2|} +
        (Measure.pi fun _ : Fin (2 * (2 * m) - 1) ↦ expMeasure 1)
          {y | δ₀ < |decOrderStatFin y (2 * m) - Real.log 2|} := by rw [hB2_eq, hB3_eq]

/-! ### 4. Large-Deviation Rate Bound (`\label{thm:pickands}`) and Failure of Conservativeness -/

private lemma indepFun_renyiDiff_mid_tail (n m : ℕ) (hm : 1 ≤ m) :
    IndepFun
      (fun δ : Fin n → ℝ ↦ renyiOrderDec n δ m - renyiOrderDec n δ (2 * m))
      (fun δ : Fin n → ℝ ↦ (renyiOrderDec n δ (4 * m),
        renyiOrderDec n δ (2 * m) - renyiOrderDec n δ (4 * m)))
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ m - 1 ≤ j.1 ∧ j.1 < 2 * m - 1
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 2 * m - 1 ≤ j.1
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun j hjS hjT ↦ by
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hjS hjT; omega
  let φ : (S → ℝ) → ℝ := fun f ↦ ∑ j : S, f j / ((j.1.1 : ℝ) + 1)
  let ψ : (T → ℝ) → ℝ × ℝ := fun g ↦
    (∑ j : T, if 4 * m ≤ j.1.1 + 1 then g j / ((j.1.1 : ℝ) + 1) else 0,
     ∑ j : T, if 2 * m ≤ j.1.1 + 1 ∧ j.1.1 + 1 < 4 * m then g j / ((j.1.1 : ℝ) + 1) else 0)
  have hφ : Measurable φ :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).div_const _
  have hψ : Measurable ψ := by
    refine Measurable.prodMk ?_ ?_
    · refine Finset.measurable_sum (Finset.univ : Finset T) fun j _ ↦ ?_
      by_cases h : 4 * m ≤ j.1.1 + 1
      · simpa [h] using (measurable_pi_apply j).div_const _
      · simp [h]
    · refine Finset.measurable_sum (Finset.univ : Finset T) fun j _ ↦ ?_
      by_cases h : 2 * m ≤ j.1.1 + 1 ∧ j.1.1 + 1 < 4 * m
      · simpa [h] using (measurable_pi_apply j).div_const _
      · simp [h]
  have hcomp1 : (fun δ : Fin n → ℝ ↦ renyiOrderDec n δ m - renyiOrderDec n δ (2 * m)) =
      φ ∘ fun δ (j : S) ↦ δ j.1 := by
    funext δ; simp only [Function.comp_apply, φ]
    rw [renyiOrderDec_sub_eq δ (by omega),
      Finset.sum_coe_sort S (fun j : Fin n ↦ δ j / ((j.1 : ℝ) + 1)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> first | rfl | omega
  have hcomp2 : (fun δ : Fin n → ℝ ↦ (renyiOrderDec n δ (4 * m),
        renyiOrderDec n δ (2 * m) - renyiOrderDec n δ (4 * m))) =
      ψ ∘ fun δ (j : T) ↦ δ j.1 := by
    funext δ; simp only [Function.comp_apply, ψ, Prod.mk.injEq]; constructor
    · rw [renyiOrderDec_def, Finset.sum_coe_sort T
        (fun j : Fin n ↦ if 4 * m ≤ j.1 + 1 then δ j / ((j.1 : ℝ) + 1) else 0),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> first | rfl | omega
    · rw [renyiOrderDec_sub_eq δ (by omega), Finset.sum_coe_sort T
        (fun j : Fin n ↦ if 2 * m ≤ j.1 + 1 ∧ j.1 + 1 < 4 * m then δ j / ((j.1 : ℝ) + 1) else 0),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> first | rfl | omega
  rw [hcomp1, hcomp2]
  exact (indepFun_finset_pi_expMeasure n hST).comp hφ hψ

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have hup : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (zero_le_one.trans hx)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlog : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      rw [Real.log_sqrt hx_pos.le] at h1
      linarith
    calc Real.log x / x ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right hlog hx_pos.le
      _ = 2 / Real.sqrt x := by
        rw [div_eq_div_iff hx_pos.ne' hsq_pos.ne']
        nlinarith [Real.mul_self_sqrt hx_pos.le]

/-- **Theorem (`\label{thm:pickands}`, decay-rate upper bound)**: for every $\theta \in (0, 1)$,
every $\alpha > 0$, every $U \in \mathcal{RV}'_{1/\alpha}$, and every intermediate sequence $k_n$
eventually divisible by $4$, the normalized log-exceedance rate of the rescaled Pickands estimator
is asymptotically at most `pickandsRateFun θ`. -/
theorem thm_pickands_limsup {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hk4 : ∀ᶠ n in atTop, 4 ∣ k n) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.limsup
      (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | ENNReal.ofReal α < rescaledPickandsEstimator θ (k n) n x})) /
          ((k n : ℝ) : EReal))
      atTop ≤ ((pickandsRateFun θ : ℝ) : EReal) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ.2
  let A : ℝ := (2 : ℝ) ^ ((1 - θ) / α)
  let B : ℝ := (2 : ℝ) ^ (1 / α)
  have hA_gt1 : 1 < A := Real.one_lt_rpow one_lt_two (div_pos h1mθ hα)
  have hA_lt_B : A < B := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    (div_lt_div_of_pos_right (by linarith [hθ.1]) hα)
  have hB_gt1 : 1 < B := hA_gt1.trans hA_lt_B
  have hB_pos : 0 < B := zero_lt_one.trans hB_gt1
  have h1mB_pos : 0 < 1 - B⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hB_gt1)
  have hlim_lt : (A - 1) / (1 - B⁻¹) < A := by
    rw [div_lt_iff₀ h1mB_pos]
    have hAB : A * B⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hB_pos]; exact hA_lt_B
    linarith [show A * (1 - B⁻¹) = A - A * B⁻¹ by ring]
  let numF : ℝ → ℝ := fun e ↦
    (1 + e) * Real.exp ((1 + e) * ((1 - θ) * Real.log 2) / α) - 1
  let denF : ℝ × ℝ → ℝ := fun p ↦
    1 - ((1 - p.1) * Real.exp ((1 - p.1) * p.2 / α))⁻¹
  let quoF : ℝ × ℝ → ℝ := fun p ↦ numF p.1 / denF p
  have hnum0 : numF 0 = A - 1 := by
    dsimp only [numF, A]; rw [add_zero, one_mul, one_mul, Real.rpow_def_of_pos two_pos]
    congr 2; ring
  have hden0 : denF (0, Real.log 2) = 1 - B⁻¹ := by
    dsimp only [denF, B]; rw [sub_zero, one_mul, one_mul, Real.rpow_def_of_pos two_pos]
    congr 3; ring
  have hquo0 : quoF (0, Real.log 2) = (A - 1) / (1 - B⁻¹) := by
    dsimp only [quoF]; rw [hnum0, hden0]
  have hden_cont : ContinuousAt denF (0, Real.log 2) := by
    have hmul : ContinuousAt (fun p : ℝ × ℝ ↦ (1 - p.1) * Real.exp ((1 - p.1) * p.2 / α))
        (0, Real.log 2) :=
      ((continuous_const.sub continuous_fst).mul
        (Real.continuous_exp.comp
          (((continuous_const.sub continuous_fst).mul continuous_snd).div_const α))).continuousAt
    have hne : (1 - (0 : ℝ)) * Real.exp ((1 - (0 : ℝ)) * Real.log 2 / α) ≠ 0 := by positivity
    exact continuousAt_const.sub (hmul.inv₀ hne)
  have hnum_cont : ContinuousAt (fun p : ℝ × ℝ ↦ numF p.1) (0, Real.log 2) :=
    (((continuous_const.add continuous_fst).mul
      (Real.continuous_exp.comp
        (((continuous_const.add continuous_fst).mul continuous_const).div_const α))).sub
      continuous_const).continuousAt
  have hquo_cont : ContinuousAt quoF (0, Real.log 2) :=
    hnum_cont.div hden_cont (by rw [hden0]; exact h1mB_pos.ne')
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.continuousAt_iff.mp hden_cont (1 - B⁻¹) h1mB_pos
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.continuousAt_iff.mp hquo_cont (A - (A - 1) / (1 - B⁻¹))
    (sub_pos.mpr hlim_lt)
  let ρ : ℝ := min (min ρ₁ ρ₂) (Real.log 2 / 2)
  have hρ_pos : 0 < ρ := lt_min (lt_min hρ₁_pos hρ₂_pos) (half_pos (Real.log_pos one_lt_two))
  let e₀ : ℝ := ρ / 2
  let δ₀ : ℝ := ρ / 2
  have he₀_pos : 0 < e₀ := half_pos hρ_pos
  have hδ₀_pos : 0 < δ₀ := half_pos hρ_pos
  have hδ₀_lt_log2 : δ₀ < Real.log 2 := by
    have : ρ ≤ Real.log 2 / 2 := min_le_right _ _
    dsimp only [δ₀]; linarith [Real.log_pos one_lt_two]
  have hpot := potterSet_nonempty_and_tendsto_potterRate hα hU.monotoneOn hU.isRegularlyVarying
  let bn : ℕ → ℝ := fun n ↦ Real.log ((n : ℝ) / (k n : ℝ)) - Real.log 2
  have hbn_atTop : Tendsto bn atTop atTop :=
    (Real.tendsto_log_atTop.comp hk.tendsto_div_atTop).atTop_add
      (tendsto_const_nhds (x := -Real.log 2))
  have hexp_bn_atTop : Tendsto (fun n ↦ Real.exp (bn n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hbn_atTop
  have hm_atTop : Tendsto (fun n ↦ k n / 4) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hk.eventually_le (4 * M))
      exact ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
  have h2m_atTop : Tendsto (fun n ↦ 2 * (k n / 4)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hm_atTop.eventually (eventually_ge_atTop M))
      exact ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
  have hG_bad_zero : Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) {δ | renyiOrderDec n δ (k n) < bn n} +
      (Measure.pi fun _ : Fin (2 * (2 * (k n / 4)) - 1) ↦ expMeasure 1)
        {y | δ₀ < |decOrderStatFin y (2 * (k n / 4)) - Real.log 2|}) atTop (𝓝 0) := by
    simpa using (tendsto_prob_renyiOrderDec_lt_log_div hk).add
      ((tendsto_prob_abs_decOrderStatFin_sub_log_two_gt hδ₀_pos).comp h2m_atTop)
  let tθ : ℝ := (1 - θ) * Real.log 2
  have htθ_pos : 0 < tθ := mul_pos h1mθ (Real.log_pos one_lt_two)
  let pθ : ℝ := Real.exp (-tθ)
  have hpθ_pos : 0 < pθ := Real.exp_pos _
  have hpθ_lt1 : pθ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr htθ_pos)
  let cSeq : ℕ → ℝ := fun n ↦
    let m := k n / 4
    (1 / 2 : ℝ) * (Real.exp (-1 / 6) / Real.sqrt (2 * Real.pi * ((m - 1 : ℕ) : ℝ))) *
      Real.exp (-((2 * m - 1 : ℕ) : ℝ) *
        InformationTheory.binaryKLDiv (((m - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) pθ)
  have hcSeq_lim : Tendsto (fun n ↦ -Real.log (cSeq n) / (k n : ℝ)) atTop
      (𝓝 (pickandsRateFun θ)) := by
    have hkR_atTop : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (isIntermediateSeq_iff.mp hk).1
    have hterm1 : Tendsto (fun n : ℕ ↦ (Real.log 2 + 1 / 6) / (k n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hkR_atTop
    have hm1_atTop : Tendsto (fun n : ℕ ↦ ((k n / 4 - 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_atTop.mpr fun M ↦ by
        obtain ⟨N, hN⟩ :=
          Filter.eventually_atTop.mp (hm_atTop.eventually (eventually_ge_atTop (M + 1)))
        exact ⟨N, fun n hn ↦ by have := hN n hn; omega⟩)
    have hterm2 : Tendsto (fun n : ℕ ↦
        ((1 / 2 : ℝ) * Real.log (2 * Real.pi * ((k n / 4 - 1 : ℕ) : ℝ))) / (k n : ℝ))
        atTop (𝓝 0) := by
      have harg_atTop : Tendsto (fun n : ℕ ↦ 2 * Real.pi * ((k n / 4 - 1 : ℕ) : ℝ)) atTop atTop :=
        hm1_atTop.const_mul_atTop (by positivity)
      have hlog_over_arg : Tendsto (fun n : ℕ ↦
          Real.log (2 * Real.pi * ((k n / 4 - 1 : ℕ) : ℝ)) /
            (2 * Real.pi * ((k n / 4 - 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
        tendsto_log_div_self_atTop.comp harg_atTop
      have hrat : Tendsto (fun n : ℕ ↦
          (2 * Real.pi * ((k n / 4 - 1 : ℕ) : ℝ)) / (k n : ℝ)) atTop (𝓝 (Real.pi / 2)) := by
        have h1 : Tendsto (fun n : ℕ ↦
            2 * Real.pi * (1 / 4 - ((k n : ℝ))⁻¹)) atTop (𝓝 (2 * Real.pi * (1 / 4 - 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hkR_atTop))
        rw [show 2 * Real.pi * (1 / 4 - (0 : ℝ)) = Real.pi / 2 by ring] at h1
        refine h1.congr' ?_
        filter_upwards [hk4, hk.eventually_le 8] with n hdiv hk8
        have hk0 : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcast : ((k n / 4 - 1 : ℕ) : ℝ) = (k n : ℝ) / 4 - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          have : 4 * (k n / 4) = k n := by omega
          have hR : 4 * ((k n / 4 : ℕ) : ℝ) = (k n : ℝ) := by exact_mod_cast this
          linarith
        rw [hcast]; field_simp [hk0]
      have hprod := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hlog_over_arg.mul hrat)
      rw [zero_mul, mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [hk.eventually_le 8] with n hk8
      have hm1_pos : (0 : ℝ) < ((k n / 4 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have harg_ne : 2 * Real.pi * ((k n / 4 - 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [harg_ne]
    have hratio_kl : Tendsto (fun n : ℕ ↦
        ((k n / 4 - 1 : ℕ) : ℝ) / ((2 * (k n / 4) - 1 : ℕ) : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 - ((k n / 4 : ℕ) : ℝ) / ((2 * (k n / 4) - 1 : ℕ) : ℝ))
          atTop (𝓝 (1 - 1 / 2)) :=
        tendsto_const_nhds.sub (tendsto_div_two_mul_sub_one.comp hm_atTop)
      norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
      refine h1.congr' ?_
      filter_upwards [hk.eventually_le 8] with n hk8
      have h2m_pos : (0 : ℝ) < ((2 * (k n / 4) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : ((2 * (k n / 4) - 1 : ℕ) : ℝ) - ((k n / 4 : ℕ) : ℝ) =
          ((k n / 4 - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]; norm_num; ring
      rw [one_sub_div h2m_pos.ne', hsub]
    have hkl_lim : Tendsto (fun n : ℕ ↦
        InformationTheory.binaryKLDiv
          (((k n / 4 - 1 : ℕ) : ℝ) / ((2 * (k n / 4) - 1 : ℕ) : ℝ)) pθ)
        atTop (𝓝 (InformationTheory.binaryKLDiv (1 / 2) pθ)) :=
      (continuousAt_binaryKLDiv_half ⟨hpθ_pos, hpθ_lt1⟩).tendsto.comp hratio_kl
    have hcoeff_lim : Tendsto (fun n : ℕ ↦ ((2 * (k n / 4) - 1 : ℕ) : ℝ) / (k n : ℝ))
        atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / 2 - ((k n : ℝ))⁻¹) atTop (𝓝 (1 / 2 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hkR_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hk4, hk.eventually_le 8] with n hdiv hk8
      have hk0 : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((2 * (k n / 4) - 1 : ℕ) : ℝ) = (k n : ℝ) / 2 - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
        have : 4 * (k n / 4) = k n := by omega
        have hR : 4 * ((k n / 4 : ℕ) : ℝ) = (k n : ℝ) := by exact_mod_cast this
        linarith
      rw [hcast]; field_simp [hk0]
    have hterm3 : Tendsto (fun n : ℕ ↦
        ((2 * (k n / 4) - 1 : ℕ) : ℝ) / (k n : ℝ) *
          InformationTheory.binaryKLDiv
            (((k n / 4 - 1 : ℕ) : ℝ) / ((2 * (k n / 4) - 1 : ℕ) : ℝ)) pθ)
        atTop (𝓝 (pickandsRateFun θ)) := by
      have hpθ_eq : pθ = Real.exp (-(1 - θ) * Real.log 2) := by
        dsimp only [pθ, tθ]; congr 1; ring
      rw [pickandsRateFun_eq_half_binaryKLDiv hθ, ← hpθ_eq]
      exact hcoeff_lim.mul hkl_lim
    have hcomb := (hterm1.add hterm2).add hterm3
    rw [zero_add, zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hk.eventually_le 8] with n hk8
    have hm1_pos : (0 : ℝ) < ((k n / 4 - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_pos : 0 < Real.sqrt (2 * Real.pi * ((k n / 4 - 1 : ℕ) : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hlog_c : Real.log (cSeq n) =
        -Real.log 2 - 1 / 6 - (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((k n / 4 - 1 : ℕ) : ℝ)) -
          ((2 * (k n / 4) - 1 : ℕ) : ℝ) *
            InformationTheory.binaryKLDiv
              (((k n / 4 - 1 : ℕ) : ℝ) / ((2 * (k n / 4) - 1 : ℕ) : ℝ)) pθ := by
      dsimp only [cSeq]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by norm_num) (by positivity),
        Real.log_div (Real.exp_pos _).ne' hsq_pos.ne',
        show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv, Real.log_exp,
        Real.log_sqrt (by positivity), Real.log_exp]
      ring
    rw [hlog_c]; ring
  have hbound_ev : ∀ᶠ n : ℕ in atTop,
      (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | ENNReal.ofReal α < rescaledPickandsEstimator θ (k n) n x})) /
          ((k n : ℝ) : EReal) ≤
        ((-Real.log (cSeq n) / (k n : ℝ) : ℝ) : EReal) := by
    filter_upwards [hk4, hk.eventually_le 8, hk.eventually_lt,
      hbn_atTop.eventually_gt_atTop 0,
      hexp_bn_atTop.eventually hpot.1,
      (hpot.2.comp hexp_bn_atTop).eventually (Iio_mem_nhds he₀_pos),
      hG_bad_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 2))] with
      n hdiv hk8 hkn hbn_pos hpot_ne hpot_lt hG_bad_lt
    set m : ℕ := k n / 4
    have hm2 : 2 ≤ m := by omega
    have hm1 : 1 ≤ m := by omega
    have h2m : 2 * m = k n / 2 := by omega
    have h4m : 4 * m = k n := by omega
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (by omega)
    let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
    have hset_eq : {x : Fin n → ℝ | ENNReal.ofReal α < rescaledPickandsEstimator θ (k n) n x} =
        {x : Fin n → ℝ | pickandsStat (k n) x ∈ Set.Iio (((1 - θ) / α : ℝ) : EReal)} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iio, rescaledPickandsEstimator_def]
      exact ofReal_lt_recipEstimatorEReal_iff h1mθ hα (pickandsStat (k n) x)
    rw [hset_eq, prob_rvLaw_pickandsStat_eq_renyi hU.monotoneOn hdiv (by omega) hkn.le
      measurableSet_Iio]
    let Aev : Set (Fin n → ℝ) :=
      {δ | 0 ≤ renyiOrderDec n δ m - renyiOrderDec n δ (2 * m) ∧
        renyiOrderDec n δ m - renyiOrderDec n δ (2 * m) < tθ}
    let Gev : Set (Fin n → ℝ) :=
      {δ | bn n ≤ renyiOrderDec n δ (4 * m) ∧
        |renyiOrderDec n δ (2 * m) - renyiOrderDec n δ (4 * m) - Real.log 2| ≤ δ₀}
    have hinc : Aev ∩ Gev ⊆ {δ : Fin n → ℝ | pickandsOfTriple
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 4))))
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 2))))
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n)))) ∈
          Set.Iio (((1 - θ) / α : ℝ) : EReal)} := by
      intro δ ⟨⟨hM0, hMlt⟩, ⟨hE4, hN⟩⟩
      have hN_pos : 0 < renyiOrderDec n δ (2 * m) - renyiOrderDec n δ (4 * m) := by
        linarith [(abs_le.mp hN).1]
      have hE4_le_E2 : renyiOrderDec n δ (4 * m) ≤ renyiOrderDec n δ (2 * m) := by linarith
      have hE2_le_E1 : renyiOrderDec n δ (2 * m) ≤ renyiOrderDec n δ m := by linarith
      have hE4_pos : 0 < renyiOrderDec n δ (4 * m) := hbn_pos.trans_le hE4
      have hE2_pos : 0 < renyiOrderDec n δ (2 * m) := hE4_pos.trans_le hE4_le_E2
      have hE1_pos : 0 < renyiOrderDec n δ m := hE2_pos.trans_le hE2_le_E1
      have htr1 : tailRestrict U (Real.exp (renyiOrderDec n δ m)) =
          U (Real.exp (renyiOrderDec n δ m)) := by
        rw [tailRestrict_def,
          ite_eq_left_iff.mpr (fun h ↦ (h (Real.one_lt_exp_iff.mpr hE1_pos)).elim)]
      have htr2 : tailRestrict U (Real.exp (renyiOrderDec n δ (2 * m))) =
          U (Real.exp (renyiOrderDec n δ (2 * m))) := by
        rw [tailRestrict_def,
          ite_eq_left_iff.mpr (fun h ↦ (h (Real.one_lt_exp_iff.mpr hE2_pos)).elim)]
      have htr4 : tailRestrict U (Real.exp (renyiOrderDec n δ (4 * m))) =
          U (Real.exp (renyiOrderDec n δ (4 * m))) := by
        rw [tailRestrict_def,
          ite_eq_left_iff.mpr (fun h ↦ (h (Real.one_lt_exp_iff.mpr hE4_pos)).elim)]
      set e : ℝ := potterRate U α (Real.exp (bn n))
      have he_nn : 0 ≤ e := potterRate_nonneg U α (Real.exp (bn n))
      set dN : ℝ := renyiOrderDec n δ (2 * m) - renyiOrderDec n δ (4 * m)
      have hdist : dist (e, dN) (0, Real.log 2) < ρ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg he_nn]
        exact max_lt (hpot_lt.trans (half_lt_self hρ_pos)) (hN.trans_lt (half_lt_self hρ_pos))
      have hden_pos : 0 < denF (e, dN) := by
        have hd := hρ₁ (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        rw [hden0, Real.dist_eq, abs_lt] at hd; linarith
      have hquo_lt : quoF (e, dN) < A := by
        have hd := hρ₂ (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        rw [hquo0, Real.dist_eq, abs_lt] at hd; linarith
      have hbds1 := (potterRate_bounds hpot_ne (Real.exp_pos _)
        (Real.exp_le_exp.mpr (hE4.trans hE4_le_E2)) (Real.exp_le_exp.mpr hE2_le_E1)).2
      have hbds2 := (potterRate_bounds hpot_ne (Real.exp_pos _)
        (Real.exp_le_exp.mpr hE4) (Real.exp_le_exp.mpr hE4_le_E2)).1
      rw [← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        show (renyiOrderDec n δ m - renyiOrderDec n δ (2 * m)) * ((1 + e) / α) =
          (1 + e) * (renyiOrderDec n δ m - renyiOrderDec n δ (2 * m)) / α by ring] at hbds1
      rw [← Real.exp_sub, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        show dN * ((1 - e) / α) = (1 - e) * dN / α by ring] at hbds2
      set r1 : ℝ := U (Real.exp (renyiOrderDec n δ m)) /
        U (Real.exp (renyiOrderDec n δ (2 * m))) - 1
      set r2 : ℝ := 1 - U (Real.exp (renyiOrderDec n δ (4 * m))) /
        U (Real.exp (renyiOrderDec n δ (2 * m)))
      have hr1_le : r1 ≤ numF e := by
        have hexp_le : Real.exp ((1 + e) * (renyiOrderDec n δ m - renyiOrderDec n δ (2 * m)) / α) ≤
            Real.exp ((1 + e) * tθ / α) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hMlt.le (by linarith)) hα.le)
        dsimp only [r1, numF]
        linarith [hbds1, mul_le_mul_of_nonneg_left hexp_le (by linarith : 0 ≤ 1 + e)]
      have hr2_ge : denF (e, dN) ≤ r2 := by
        have hlo_pos : 0 < (1 - e) * Real.exp ((1 - e) * dN / α) := by
          have : e < Real.log 2 / 2 :=
            hpot_lt.trans_le ((half_le_self hρ_pos.le).trans (min_le_right _ _))
          have hlog2 : Real.log 2 < 1 := by
            rw [Real.log_lt_iff_lt_exp two_pos]; linarith [Real.add_one_lt_exp one_ne_zero]
          have h1me : 0 < 1 - e := by linarith
          positivity
        have hinv := inv_anti₀ hlo_pos hbds2
        rw [inv_div] at hinv
        dsimp only [r2, denF]; linarith
      have hr2_pos : 0 < r2 := hden_pos.trans_le hr2_ge
      simp only [Set.mem_ofPred_eq, Set.mem_Iio]
      rw [show k n / 4 = m from rfl, ← h2m, ← h4m, htr1, htr2, htr4]
      dsimp only [pickandsOfTriple]
      rw [ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hr2_pos h).elim)]
      by_cases hr1 : r1 ≤ 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hr1).elim)]; exact EReal.bot_lt_coe _
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hr1 h).elim), EReal.coe_lt_coe_iff]
        have hr1_pos : 0 < r1 := lt_of_not_ge hr1
        have hdiv_lt : r1 / r2 < A := calc
          r1 / r2 ≤ numF e / r2 := div_le_div_of_nonneg_right hr1_le hr2_pos.le
          _ ≤ numF e / denF (e, dN) :=
              div_le_div_of_nonneg_left (hr1_pos.le.trans hr1_le) hden_pos hr2_ge
          _ < A := hquo_lt
        rw [div_lt_iff₀ (Real.log_pos one_lt_two), ← Real.log_div hr1_pos.ne' hr2_pos.ne']
        have hlogA : ((1 - θ) / α) * Real.log 2 = Real.log A := by
          dsimp only [A]; rw [Real.log_rpow two_pos]
        rw [hlogA]
        exact Real.log_lt_log (div_pos hr1_pos hr2_pos) hdiv_lt
    have hind := indepFun_renyiDiff_mid_tail n m hm1
    have hSA : MeasurableSet (Set.Ico (0 : ℝ) tθ) := measurableSet_Ico
    have hSG : MeasurableSet (Set.Ici (bn n) ×ˢ {z : ℝ | |z - Real.log 2| ≤ δ₀}) :=
      measurableSet_Ici.prod
        (measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub_const _))
          measurable_const)
    have hinter : μE (Aev ∩ Gev) = μE Aev * μE Gev :=
      hind.measure_inter_preimage_eq_mul _ _ hSA hSG
    have hG_ge_half : ENNReal.ofReal (1 / 2) ≤ μE Gev := by
      have hG_compl : Gevᶜ ⊆ {δ | renyiOrderDec n δ (k n) < bn n} ∪
          {δ | δ₀ < |renyiOrderDec n δ (2 * m) - renyiOrderDec n δ (4 * m) - Real.log 2|} := by
        intro δ hδ
        simp only [Gev, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le,
          Set.mem_union] at hδ ⊢
        rwa [← h4m]
      have hS3 : MeasurableSet {z : ℝ | δ₀ < |z - Real.log 2|} :=
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (measurable_id.sub_const _))
      have hN_eq :
          μE {δ | δ₀ < |renyiOrderDec n δ (2 * m) - renyiOrderDec n δ (4 * m) - Real.log 2|} =
            (Measure.pi fun _ : Fin (2 * (2 * m) - 1) ↦ expMeasure 1)
              {y | δ₀ < |decOrderStatFin y (2 * m) - Real.log 2|} := by
        have hSet :
            {δ : Fin n → ℝ |
              δ₀ < |renyiOrderDec n δ (2 * m) - renyiOrderDec n δ (4 * m) - Real.log 2|} =
            {δ | renyiOrderDec n δ (2 * m) - renyiOrderDec n δ (2 * (2 * m)) ∈
              {z : ℝ | δ₀ < |z - Real.log 2|}} := by
          ext δ; simp only [Set.mem_ofPred_eq, show 2 * (2 * m) = 4 * m by omega]
        rw [hSet]
        exact expMeasure_renyiOrderDec_sub_two_mul_eq n (2 * m) (by omega) (by omega) hS3
      have hGc_le : μE Gevᶜ < 1 / 2 := calc
        μE Gevᶜ ≤ μE {δ | renyiOrderDec n δ (k n) < bn n} +
            μE {δ | δ₀ < |renyiOrderDec n δ (2 * m) - renyiOrderDec n δ (4 * m) - Real.log 2|} :=
          (measure_mono hG_compl).trans (measure_union_le _ _)
        _ = μE {δ | renyiOrderDec n δ (k n) < bn n} +
            (Measure.pi fun _ : Fin (2 * (2 * m) - 1) ↦ expMeasure 1)
              {y | δ₀ < |decOrderStatFin y (2 * m) - Real.log 2|} := by rw [hN_eq]
        _ < 1 / 2 := hG_bad_lt
      have hG_meas : MeasurableSet Gev :=
        (measurableSet_le measurable_const (measurable_renyiOrderDec n (4 * m))).inter
          (measurableSet_le (continuous_abs.measurable.comp
            (((measurable_renyiOrderDec n (2 * m)).sub
              (measurable_renyiOrderDec n (4 * m))).sub_const _)) measurable_const)
      have hsum1 : μE Gev + μE Gevᶜ = 1 := by
        rw [measure_add_measure_compl hG_meas, measure_univ]
      have h12 : ENNReal.ofReal (1 / 2) = 1 / 2 := by
        rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos]; simp
      rw [h12]
      have hle : (1 / 2 : ℝ≥0∞) + μE Gevᶜ ≤ μE Gev + μE Gevᶜ := by
        rw [hsum1]
        have hlt1 : (1 / 2 : ℝ≥0∞) + μE Gevᶜ < (1 / 2 : ℝ≥0∞) + 1 / 2 :=
          ENNReal.add_lt_add_left (by norm_num) hGc_le
        rw [ENNReal.add_halves] at hlt1
        exact hlt1.le
      exact (ENNReal.add_le_add_iff_right (measure_ne_top μE _)).mp hle
    have hA_eq : μE Aev = (Measure.pi fun _ : Fin (2 * m - 1) ↦ expMeasure 1)
        {y : Fin (2 * m - 1) → ℝ | decOrderStatFin y m < tθ} := by
      have hae_pos : ∀ᵐ δ ∂μE, ∀ j : Fin n, 0 < δ j :=
        ae_all_iff.mpr fun j ↦
          (Measure.tendsto_eval_ae_ae (i := j)).eventually (ae_pos_expMeasure 1)
      have hae_A : Aev =ᵐ[μE]
          {δ : Fin n → ℝ | renyiOrderDec n δ m - renyiOrderDec n δ (2 * m) < tθ} := by
        filter_upwards [hae_pos] with δ hδ
        have hnn : 0 ≤ renyiOrderDec n δ m - renyiOrderDec n δ (2 * m) :=
          sub_nonneg.mpr (renyiOrderDec_antitone (fun j ↦ (hδ j).le) (by omega))
        exact ⟨And.right, fun h ↦ ⟨hnn, h⟩⟩
      rw [measure_congr hae_A]
      exact expMeasure_renyiOrderDec_sub_two_mul_eq n m hm1 (by omega) measurableSet_Iio
    have hA_ge : ENNReal.ofReal
        ((Real.exp (-1 / 6) / Real.sqrt (2 * Real.pi * ((m - 1 : ℕ) : ℝ))) *
          Real.exp (-((2 * m - 1 : ℕ) : ℝ) *
            InformationTheory.binaryKLDiv (((m - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) pθ)) ≤
        μE Aev := by
      rw [hA_eq, ← ofReal_measureReal (measure_ne_top _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbin_le := measureReal_decOrderStatFin_lt_ge_binomial_singleton (N := 2 * m - 1)
        (r := m) hm1 (by omega) htθ_pos
      have hstirl := binomial_real_singleton_ge_exp_neg_binaryKLDiv (n := 2 * m - 1)
        (k := m - 1) (by omega) (by omega)
        (p := ⟨pθ, hpθ_pos.le, hpθ_lt1.le⟩) hpθ_pos hpθ_lt1
      exact hstirl.trans hbin_le
    have hP_ge : ENNReal.ofReal (cSeq n) ≤ μE {δ : Fin n → ℝ | pickandsOfTriple
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 4))))
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 2))))
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n)))) ∈
          Set.Iio (((1 - θ) / α : ℝ) : EReal)} := calc
      ENNReal.ofReal (cSeq n)
          = ENNReal.ofReal ((Real.exp (-1 / 6) / Real.sqrt (2 * Real.pi * ((m - 1 : ℕ) : ℝ))) *
              Real.exp (-((2 * m - 1 : ℕ) : ℝ) *
                InformationTheory.binaryKLDiv (((m - 1 : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) pθ)) *
            ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [cSeq]; ring
      _ ≤ μE Aev * μE Gev := mul_le_mul' hA_ge hG_ge_half
      _ = μE (Aev ∩ Gev) := hinter.symm
      _ ≤ _ := measure_mono hinc
    have hc_pos : 0 < cSeq n := by
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp only [cSeq]; positivity
    have hlog_ge : ((Real.log (cSeq n) : ℝ) : EReal) ≤
        ENNReal.log (μE {δ : Fin n → ℝ | pickandsOfTriple
          (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 4))))
          (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 2))))
          (tailRestrict U (Real.exp (renyiOrderDec n δ (k n)))) ∈
            Set.Iio (((1 - θ) / α : ℝ) : EReal)}) := by
      rw [← ENNReal.log_ofReal_of_pos hc_pos]
      exact ENNReal.log_monotone hP_ge
    have hneg_le : -ENNReal.log (μE {δ : Fin n → ℝ | pickandsOfTriple
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 4))))
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 2))))
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n)))) ∈
          Set.Iio (((1 - θ) / α : ℝ) : EReal)}) ≤ ((-Real.log (cSeq n) : ℝ) : EReal) := by
      rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.mpr hlog_ge
    cases hX : -ENNReal.log (μE {δ : Fin n → ℝ | pickandsOfTriple
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 4))))
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n / 2))))
        (tailRestrict U (Real.exp (renyiOrderDec n δ (k n)))) ∈
          Set.Iio (((1 - θ) / α : ℝ) : EReal)}) with
    | bot =>
      rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hk_pos) (EReal.coe_ne_top _)]
      exact bot_le
    | top => rw [hX] at hneg_le; exact absurd hneg_le (by simp)
    | coe y =>
      rw [hX, EReal.coe_le_coe_iff] at hneg_le
      exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right hneg_le hk_pos.le)
  have hlim_ereal : Tendsto (fun n : ℕ ↦ ((-Real.log (cSeq n) / (k n : ℝ) : ℝ) : EReal))
      atTop (𝓝 ((pickandsRateFun θ : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hcSeq_lim
  calc Filter.limsup
        (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
          {x : Fin n → ℝ | ENNReal.ofReal α < rescaledPickandsEstimator θ (k n) n x})) /
            ((k n : ℝ) : EReal))
        atTop
      ≤ Filter.limsup (fun n ↦ ((-Real.log (cSeq n) / (k n : ℝ) : ℝ) : EReal)) atTop :=
        Filter.limsup_le_limsup hbound_ev (by isBoundedDefault) (by isBoundedDefault)
    _ = ((pickandsRateFun θ : ℝ) : EReal) := hlim_ereal.limsup_eq

/-- **Theorem (`\label{thm:pickands}`)**: the rescaled Pickands estimator
$\hat\alpha^{(P)}_{k,n}(\theta) = (1-\theta)/P_{k,n}$ has exponential decay rate at most
`pickandsRateFun θ`, which is strictly smaller than the Hill rate `rateFun θ` for every
$\theta \in (0, 1)$. -/
theorem thm_pickands {U : ℝ → ℝ} {α : ℝ} {k : ℕ → ℕ} (hα : 0 < α)
    (hU : IsTailQuantileClass U (1 / α)) (hk : IsIntermediateSeq k)
    (hk4 : ∀ᶠ n in atTop, 4 ∣ k n) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.limsup
      (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw U)
        {x : Fin n → ℝ | ENNReal.ofReal α < rescaledPickandsEstimator θ (k n) n x})) /
          ((k n : ℝ) : EReal))
      atTop ≤ ((pickandsRateFun θ : ℝ) : EReal) ∧
    pickandsRateFun θ < rateFun θ :=
  ⟨thm_pickands_limsup hα hU hk hk4 hθ, lem_pickands_rate hθ⟩

/-- Failure of conservativeness of the rescaled Pickands estimator at any linear rate $k_n c$ with
$c > \mathrm{pickandsRateFun}(\theta)$ (in particular at the Hill rate $c = f(\theta)$). -/
theorem not_isConservativeAtRate_rescaledPickandsEstimator_of_gt {k : ℕ → ℕ}
    (hk : IsIntermediateSeq k) (hk4 : ∀ᶠ n in atTop, 4 ∣ k n) {θ c : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hc : pickandsRateFun θ < c) :
    ¬ IsConservativeAtRate (fun n ↦ rescaledPickandsEstimator θ (k n) n)
      (fun n ↦ (k n : ℝ) * c) := by
  intro hcons
  have hc_pos : 0 < c := (pickandsRateFun_pos_of_mem_Ioo hθ).trans hc
  have hU : IsTailQuantileClass (id : ℝ → ℝ) (1 / 1) := by
    rw [isTailQuantileClass_iff, div_one]
    refine ⟨fun t ht ↦ zero_lt_one.trans ht, monotone_id.monotoneOn _,
      fun _ _ ↦ continuous_id.continuousWithinAt, ?_⟩
    exact (Asymptotics.isRegularlyVarying_rpow 1).congr
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ Real.rpow_one x)
  have hliminf := (isConservativeAtRate_def _ _ ▸ hcons).2.2 1 one_pos id hU
  have hlimsup := thm_pickands_limsup one_pos hU hk hk4 hθ
  let r : ℝ := (pickandsRateFun θ + c) / 2
  have hr_gt : pickandsRateFun θ < r := by dsimp only [r]; linarith
  have hr_lt : r < c := by dsimp only [r]; linarith
  have hev : ∀ᶠ n : ℕ in atTop,
      (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw id)
        {x : Fin n → ℝ | ENNReal.ofReal 1 < rescaledPickandsEstimator θ (k n) n x})) /
          (((k n : ℝ) * c : ℝ) : EReal) ≤
        ((r / c : ℝ) : EReal) := by
    filter_upwards [hk.eventually_le 1,
      Filter.eventually_lt_of_limsup_lt (hlimsup.trans_lt (EReal.coe_lt_coe_iff.mpr hr_gt))] with
      n hk1 hlt
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    cases hX : -ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw id)
        {x : Fin n → ℝ | ENNReal.ofReal 1 < rescaledPickandsEstimator θ (k n) n x}) with
    | bot =>
      rw [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr (mul_pos hk_pos hc_pos))
        (EReal.coe_ne_top _)]
      exact bot_le
    | top =>
      rw [hX, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hk_pos) (EReal.coe_ne_top _)] at hlt
      exact absurd hlt (not_lt_of_ge le_top)
    | coe y =>
      rw [hX] at hlt
      have hy : y / (k n : ℝ) < r := EReal.coe_lt_coe_iff.mp hlt
      exact EReal.coe_le_coe_iff.mpr (by
        rw [← div_eq_mul_inv, ← div_div]
        exact (div_lt_div_of_pos_right hy hc_pos).le)
  have hle : Filter.liminf
      (fun n ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ rvLaw id)
        {x : Fin n → ℝ | ENNReal.ofReal 1 < rescaledPickandsEstimator θ (k n) n x})) /
          (((k n : ℝ) * c : ℝ) : EReal)) atTop ≤ ((r / c : ℝ) : EReal) :=
    (Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (Filter.limsup_le_of_le (by isBoundedDefault) hev)
  have h1_le : (1 : ℝ) ≤ r / c := EReal.coe_le_coe_iff.mp (hliminf.trans hle)
  exact not_lt_of_ge h1_le ((div_lt_one hc_pos).mpr hr_lt)

end Papers.arxiv_2609_31127
