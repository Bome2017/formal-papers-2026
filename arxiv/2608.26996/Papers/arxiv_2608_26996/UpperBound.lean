module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Yehudayoff, "A note on shifting
   distributions via Poisson races", arXiv:2608.26996, https://arxiv.org/abs/2608.26996.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26996.PoissonCounts
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Cost Upper Bound for the Poisson Race Simulator

This module formalizes the expected index calculation and expected base-2 logarithmic cost
upper bound for the Poisson race simulator in Section 3.2 of Amir Yehudayoff's note
*"A note on shifting distributions via Poisson races"* (`arXiv:2608.26996`), under standard
Lean axioms.

## Main results

- `lintegral_poissonRaceIndex_on_fiber`: on each fiber $\{X_{I-1} = x\}$ with
  $x \in \mathrm{supp}(Q)$,
  $\int_{\{X_{I-1} = x\}} I \, d\mu = Q(x)\bigl(1 + \sum_y P(y)(R(x) - R(y))_+\bigr)
  = Q(x)\bigl(R(x) + \sum_y P(y)(R(y) - R(x))_+\bigr)$.
- `integrable_poissonRaceIndex` and `integrable_logb_poissonRaceIndex`: integrability of the
  Poisson race index $I$ and its base-2 logarithm $\log_2 I$.
- `expected_poissonRaceIndex_le`: Section 3.2 Remark showing
  $\mathbb{E}[I] \le 1 + \sum_x Q(x)^2 / P(x)$.
- `poissonRace_cost_upper_bound_sharp` and `poissonRace_cost_upper_bound`: Jensen's inequality
  for $\log_2$ combined with $\log_2(1 + \xi) \le \xi / \ln 2$ and symmetrization yields
  $\mathbb{E}[\log_2 I] \le D(Q \| P) + \|Q - P\|_1 / \ln 2 \le D(Q \| P) + 1.45 \|Q - P\|_1$.

## Source correspondence

- `Correlation_Expo.tex`, Section 3.2 (`L380-L441`) and
  Section 1 (`L188-L193`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_26996

section UpperBoundHelpers

variable {α : Type*}

private lemma sum_pmf_toReal_eq_one [Fintype α] (P : PMF α) :
    ∑ y : α, (P y).toReal = 1 := by
  have h := congrArg ENNReal.toReal P.tsum_coe
  rw [tsum_fintype, ENNReal.toReal_sum (fun y _ => P.apply_ne_top y)] at h
  simpa using h

private lemma likelihoodRatio_nonneg (Q P : PMF α) (x : α) :
    0 ≤ likelihoodRatio Q P x := by
  rw [likelihoodRatio_def]
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma sum_pmf_posPart_sub_comm [Fintype α]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) (x : α) :
    (∑ y : α, (P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0) -
      (∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) =
      likelihoodRatio Q P x - 1 := by
  have hpos_sub (a b : ℝ) : max (a - b) 0 - max (b - a) 0 = a - b := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right (sub_nonpos.mpr hab), max_eq_left (sub_nonneg.mpr hab)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hba), max_eq_right (sub_nonpos.mpr hba)]
      ring
  have hmul_Q : ∑ y : α, (P y).toReal * likelihoodRatio Q P y = 1 := by
    calc ∑ y : α, (P y).toReal * likelihoodRatio Q P y
      _ = ∑ y : α, (Q y).toReal := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [likelihoodRatio_def]
        by_cases hPy : P y = 0
        · have hyP : y ∉ P.support := fun hmem => (PMF.mem_support_iff P y).mp hmem hPy
          have hyQ : y ∉ Q.support := fun hmem => hyP (hsub hmem)
          have hQy : Q y = 0 := by
            by_contra hne
            exact hyQ ((PMF.mem_support_iff Q y).mpr hne)
          simp [hPy, hQy]
        · have hPy_pos : 0 < (P y).toReal := ENNReal.toReal_pos hPy (P.apply_ne_top y)
          exact mul_div_cancel₀ _ hPy_pos.ne'
      _ = 1 := sum_pmf_toReal_eq_one Q
  calc (∑ y : α, (P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0) -
        (∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0)
    _ = ∑ y : α, (P y).toReal *
          (max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0 -
            max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = ∑ y : α, (P y).toReal * (likelihoodRatio Q P x - likelihoodRatio Q P y) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hpos_sub]
    _ = (∑ y : α, (P y).toReal) * likelihoodRatio Q P x -
          ∑ y : α, (P y).toReal * likelihoodRatio Q P y := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = likelihoodRatio Q P x - 1 := by
        rw [sum_pmf_toReal_eq_one P, hmul_Q, one_mul]

private lemma sum_posPart_identity [Fintype α]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) (x : α) :
    1 + ∑ y : α, (P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0 =
      likelihoodRatio Q P x +
        ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0 := by
  linarith [sum_pmf_posPart_sub_comm hsub x]

private lemma sum_sum_P_mul_posPart_eq_half_abs [Fintype α] (P Q : PMF α) :
    ∑ x : α, ∑ y : α,
        (P x).toReal * (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0 =
      (1 / 2 : ℝ) * ∑ x : α, ∑ y : α,
        (P x).toReal * (P y).toReal * |likelihoodRatio Q P y - likelihoodRatio Q P x| := by
  have hswap :
      ∑ x : α, ∑ y : α,
          (P x).toReal * (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0 =
        ∑ x : α, ∑ y : α,
          (P x).toReal * (P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have hpos_add (a b : ℝ) : max (a - b) 0 + max (b - a) 0 = |a - b| := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right (sub_nonpos.mpr hab), max_eq_left (sub_nonneg.mpr hab),
        abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hba), max_eq_right (sub_nonpos.mpr hba),
        abs_of_nonneg (sub_nonneg.mpr hba)]
      ring
  have hdouble :
      2 * (∑ x : α, ∑ y : α,
        (P x).toReal * (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) =
      ∑ x : α, ∑ y : α,
        (P x).toReal * (P y).toReal * |likelihoodRatio Q P y - likelihoodRatio Q P x| := by
    calc 2 * (∑ x : α, ∑ y : α,
          (P x).toReal * (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0)
      _ = (∑ x : α, ∑ y : α,
            (P x).toReal * (P y).toReal *
              max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) +
          (∑ x : α, ∑ y : α,
            (P x).toReal * (P y).toReal *
              max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0) := by
          rw [two_mul]
          congr 1
      _ = ∑ x : α, ∑ y : α, (P x).toReal * (P y).toReal *
            (max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0 +
              max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
      _ = ∑ x : α, ∑ y : α,
            (P x).toReal * (P y).toReal * |likelihoodRatio Q P y - likelihoodRatio Q P x| := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hpos_add]
  linarith

private lemma sum_sum_P_mul_posPart_le_l1Dist [Fintype α]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) :
    ∑ x : α, ∑ y : α,
        (P x).toReal * (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0 ≤
      l1Dist Q P := by
  rw [sum_sum_P_mul_posPart_eq_half_abs]
  have htri :
      ∑ x : α, ∑ y : α,
          (P x).toReal * (P y).toReal * |likelihoodRatio Q P y - likelihoodRatio Q P x| ≤
        ∑ x : α, ∑ y : α,
          (P x).toReal * (P y).toReal *
            (|likelihoodRatio Q P y - 1| + |likelihoodRatio Q P x - 1|) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hsplit : likelihoodRatio Q P y - likelihoodRatio Q P x =
        (likelihoodRatio Q P y - 1) + (1 - likelihoodRatio Q P x) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans_eq (by rw [abs_sub_comm 1 (likelihoodRatio Q P x)])
  have hsep :
      ∑ x : α, ∑ y : α,
          (P x).toReal * (P y).toReal *
            (|likelihoodRatio Q P y - 1| + |likelihoodRatio Q P x - 1|) =
        2 * ∑ z : α, (P z).toReal * |likelihoodRatio Q P z - 1| := by
    have h1 :
        ∑ x : α, ∑ y : α, (P x).toReal * (P y).toReal * |likelihoodRatio Q P y - 1| =
          ∑ z : α, (P z).toReal * |likelihoodRatio Q P z - 1| := by
      have hterm :
          ∑ x : α, ∑ y : α, (P x).toReal * (P y).toReal * |likelihoodRatio Q P y - 1| =
            (∑ x : α, (P x).toReal) * ∑ y : α, (P y).toReal * |likelihoodRatio Q P y - 1| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [hterm, sum_pmf_toReal_eq_one P, one_mul]
    have h2 :
        ∑ x : α, ∑ y : α, (P x).toReal * (P y).toReal * |likelihoodRatio Q P x - 1| =
          ∑ z : α, (P z).toReal * |likelihoodRatio Q P z - 1| := by
      have hterm :
          ∑ x : α, ∑ y : α, (P x).toReal * (P y).toReal * |likelihoodRatio Q P x - 1| =
            (∑ x : α, (P x).toReal * |likelihoodRatio Q P x - 1|) * ∑ y : α, (P y).toReal := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hxy : ∀ y : α,
            (P x).toReal * (P y).toReal * |likelihoodRatio Q P x - 1| =
              ((P x).toReal * |likelihoodRatio Q P x - 1|) * (P y).toReal := fun y => by ring
        simp_rw [hxy, ← Finset.mul_sum]
      rw [hterm, sum_pmf_toReal_eq_one P, mul_one]
    calc ∑ x : α, ∑ y : α,
          (P x).toReal * (P y).toReal *
            (|likelihoodRatio Q P y - 1| + |likelihoodRatio Q P x - 1|)
      _ = (∑ x : α, ∑ y : α, (P x).toReal * (P y).toReal * |likelihoodRatio Q P y - 1|) +
          (∑ x : α, ∑ y : α, (P x).toReal * (P y).toReal * |likelihoodRatio Q P x - 1|) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ = 2 * ∑ z : α, (P z).toReal * |likelihoodRatio Q P z - 1| := by
          rw [h1, h2, two_mul]
  have hl1 : ∑ z : α, (P z).toReal * |likelihoodRatio Q P z - 1| = l1Dist Q P := by
    rw [l1Dist_def]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hPz : P z = 0
    · have hzP : z ∉ P.support := fun hmem => (PMF.mem_support_iff P z).mp hmem hPz
      have hzQ : z ∉ Q.support := fun hmem => hzP (hsub hmem)
      have hQz : Q z = 0 := by
        by_contra hne
        exact hzQ ((PMF.mem_support_iff Q z).mpr hne)
      simp [hPz, hQz]
    · have hPz_pos : 0 < (P z).toReal := ENNReal.toReal_pos hPz (P.apply_ne_top z)
      calc (P z).toReal * |likelihoodRatio Q P z - 1|
        _ = |(P z).toReal| * |likelihoodRatio Q P z - 1| := by
            rw [abs_of_pos hPz_pos]
        _ = |(P z).toReal * (likelihoodRatio Q P z - 1)| := (abs_mul _ _).symm
        _ = |(Q z).toReal - (P z).toReal| := by
            rw [mul_sub, mul_one, likelihoodRatio_def, mul_div_cancel₀ _ hPz_pos.ne']
  linarith

private lemma logb_two_one_add_le {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Real.logb 2 (1 + ξ) ≤ ξ / Real.log 2 := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1ξ : 0 < 1 + ξ := by linarith
  have hln : Real.log (1 + ξ) ≤ ξ := by
    have h := Real.log_le_sub_one_of_pos h1ξ
    linarith
  rw [Real.logb]
  exact div_le_div_of_nonneg_right hln hlog_pos.le

private lemma concaveOn_logb_two_Ioi : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Real.logb 2) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have hsmul := hconc.smul (inv_nonneg.mpr hlog_pos.le)
  have hfun : (fun x : ℝ => (Real.log 2)⁻¹ • Real.log x) = Real.logb 2 := by
    ext x
    rw [smul_eq_mul, Real.logb, div_eq_inv_mul]
  rwa [hfun] at hsmul

end UpperBoundHelpers

section FiberExpectation

variable {Ω α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω]

private lemma measurable_poissonRaceIndex_bound [Finite α]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    Measurable (poissonRaceIndex Q P X T) :=
  ((isSimulator_iff P Q μ X (poissonRaceIndex Q P X T)).mp
    (poissonRace_isSimulator hsub hX_meas hX_indep hX_law hT hXT_indep)).2.2.1

private lemma measurable_arrivals_bound
    {μ : Measure Ω} {T : ℕ → Ω → ℝ≥0} (hT : IsUnitPoissonArrivals μ T) :
    ∀ n, Measurable (T n) := by
  rcases (isUnitPoissonArrivals_iff μ T).mp hT with ⟨τ, hτ_meas, _, _, hT_eq⟩
  intro n
  rw [hT_eq n]
  exact TauCeti.Probability.measurable_arrival hτ_meas (n + 1)

private lemma measurable_stopped_winner
    {X : ℕ → Ω → α} {I : Ω → ℕ}
    (hX_meas : ∀ n, Measurable (X n)) (hI_meas : Measurable I) (x : α) :
    MeasurableSet {ω | X (I ω - 1) ω = x} :=
  (measurable_comp_nat_sub_one hX_meas hI_meas) (MeasurableSet.singleton x)

private lemma lintegral_poissonRaceIndex_on_fiber_first [Fintype α]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ)
    {x : α} (hx : x ∈ Q.support) :
    ∫⁻ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
        (poissonRaceIndex Q P X T ω : ℝ≥0∞) ∂μ =
      ENNReal.ofReal ((Q x).toReal *
        (1 + ∑ y : α, (P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0)) := by
  have hI_meas := measurable_poissonRaceIndex_bound hsub hX_meas hX_indep hX_law hT hXT_indep
  have hT_meas := measurable_arrivals_bound hT
  have hwin_law := hasLaw_poissonRace_winner hsub hX_meas hX_indep hX_law hT hXT_indep
  have hfib_meas : MeasurableSet {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x} :=
    measurable_stopped_winner hX_meas hI_meas x
  have hfib_vol : μ {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x} = Q x := by
    rw [hwin_law.measure_eq (MeasurableSet.singleton x)]
    simpa using Q.toMeasure_apply_singleton x MeasurableSet.of_discrete
  have hI_eq :
      (fun ω => (poissonRaceIndex Q P X T ω : ℝ≥0∞)) =ᵐ[μ]
        fun ω => 1 + ∑ y : α,
          markedSubprocess X T y ω (Iio (T (poissonRaceIndex Q P X T ω - 1) ω)) := by
    filter_upwards [ae_poissonRaceIndex_sub_one_eq_card hsub hX_meas hX_indep hX_law hT hXT_indep]
      with ω hcard
    have hge1 : 1 ≤ poissonRaceIndex Q P X T ω := one_le_poissonRaceIndex Q P X T ω
    have hnat : poissonRaceIndex Q P X T ω = 1 + (poissonRaceIndex Q P X T ω - 1) := by omega
    conv_lhs => rw [hnat, Nat.cast_add, Nat.cast_one, hcard]
  have hcount_meas : ∀ y : α,
      Measurable (fun ω =>
        markedSubprocess X T y ω (Iio (T (poissonRaceIndex Q P X T ω - 1) ω))) := by
    intro y
    have hB_meas : Measurable (fun ω => T (poissonRaceIndex Q P X T ω - 1) ω) :=
      measurable_comp_nat_sub_one hT_meas hI_meas
    exact measurable_eval_Iio (measurable_markedSubprocess hX_meas hT_meas y) hB_meas
  have hsum_step :
      ∫⁻ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
          (poissonRaceIndex Q P X T ω : ℝ≥0∞) ∂μ =
        Q x + ∑ y : α, ∫⁻ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
          markedSubprocess X T y ω (Iio (T (poissonRaceIndex Q P X T ω - 1) ω)) ∂μ := by
    rw [setLIntegral_congr_fun_ae hfib_meas (hI_eq.mono fun ω h _ => h)]
    rw [lintegral_add_left measurable_const, setLIntegral_const, hfib_vol, one_mul]
    congr 1
    rw [lintegral_finsetSum Finset.univ (fun y _ => hcount_meas y)]
  rw [hsum_step]
  have hfib_vals : ∀ y : α,
      ∫⁻ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
          markedSubprocess X T y ω (Iio (T (poissonRaceIndex Q P X T ω - 1) ω)) ∂μ =
        ENNReal.ofReal ((Q x).toReal *
          ((P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0)) :=
    fun y => lintegral_markedSubprocess_Iio_on_fiber hsub hX_meas hX_indep hX_law hT hXT_indep hx y
  simp_rw [hfib_vals]
  have hterm_nn : ∀ y : α,
      0 ≤ (Q x).toReal *
        ((P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0) :=
    fun y => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hterm_nn y)]
  have hsplit_Q :
      (Q x).toReal *
        (1 + ∑ y : α, (P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0) =
      (Q x).toReal +
        ∑ y : α, (Q x).toReal *
          ((P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0) := by
    rw [mul_add, mul_one, Finset.mul_sum]
  rw [hsplit_Q, ENNReal.ofReal_add ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun y _ => hterm_nn y), ENNReal.ofReal_toReal (Q.apply_ne_top x)]

/-- Expected value of the stopping index $I$ on the fiber $\{X_{I-1} = x\}$
($x \in \mathrm{supp}(Q)$):
$$
\int_{\{X_{I-1} = x\}} I \, d\mu
= Q(x)\Bigl(1 + \sum_y P(y)(R(x) - R(y))_+\Bigr)
= Q(x)\Bigl(R(x) + \sum_y P(y)(R(y) - R(x))_+\Bigr).
$$ -/
theorem lintegral_poissonRaceIndex_on_fiber [Fintype α]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ)
    {x : α} (hx : x ∈ Q.support) :
    ∫⁻ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
        (poissonRaceIndex Q P X T ω : ℝ≥0∞) ∂μ =
      ENNReal.ofReal ((Q x).toReal *
        (1 + ∑ y : α, (P y).toReal * max (likelihoodRatio Q P x - likelihoodRatio Q P y) 0)) ∧
    ∫⁻ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
        (poissonRaceIndex Q P X T ω : ℝ≥0∞) ∂μ =
      ENNReal.ofReal ((Q x).toReal *
        (likelihoodRatio Q P x +
          ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0)) := by
  have h1 := lintegral_poissonRaceIndex_on_fiber_first hsub hX_meas hX_indep hX_law hT hXT_indep hx
  refine ⟨h1, ?_⟩
  rw [h1, sum_posPart_identity hsub x]

private lemma ae_winner_mem_support [Finite α]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    ∀ᵐ ω ∂μ, X (poissonRaceIndex Q P X T ω - 1) ω ∈ Q.support := by
  have hI_meas := measurable_poissonRaceIndex_bound hsub hX_meas hX_indep hX_law hT hXT_indep
  have hwin_law := hasLaw_poissonRace_winner hsub hX_meas hX_indep hX_law hT hXT_indep
  have hsupp_meas : MeasurableSet (Q.support : Set α) := MeasurableSet.of_discrete
  have hprob : μ {ω | X (poissonRaceIndex Q P X T ω - 1) ω ∈ Q.support} = 1 := by
    rw [hwin_law.measure_eq (p := fun y => y ∈ Q.support) hsupp_meas]
    have : IsProbabilityMeasure Q.toMeasure := PMF.toMeasure.isProbabilityMeasure Q
    have h0 : Q.toMeasure (Q.support : Set α)ᶜ = 0 := by
      rw [Q.toMeasure_apply_eq_zero_iff hsupp_meas.compl]
      exact Set.disjoint_left.mpr fun _ h1 h2 => h2 h1
    have huniv : Q.toMeasure ((Q.support : Set α) ∪ (Q.support : Set α)ᶜ) = 1 := by
      rw [Set.union_compl_self, measure_univ]
    rw [measure_union disjoint_compl_right hsupp_meas.compl, h0, add_zero] at huniv
    exact huniv
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  have hwin_meas : Measurable (fun ω => X (poissonRaceIndex Q P X T ω - 1) ω) :=
    measurable_comp_nat_sub_one hX_meas hI_meas
  have hcompl_eq : {a : Ω | X (poissonRaceIndex Q P X T a - 1) a ∉ Q.support} =
      {ω : Ω | X (poissonRaceIndex Q P X T ω - 1) ω ∈ Q.support}ᶜ := rfl
  have hm_win : MeasurableSet {ω : Ω | X (poissonRaceIndex Q P X T ω - 1) ω ∈ Q.support} :=
    hwin_meas hsupp_meas
  refine ae_iff.mpr ?_
  rw [hcompl_eq, measure_compl hm_win (measure_ne_top μ _), hprob, measure_univ, tsub_self]

private lemma integrable_poissonRaceIndex_aux [Fintype α]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    ∫⁻ ω, (poissonRaceIndex Q P X T ω : ℝ≥0∞) ∂μ =
      ∑ x : α, ENNReal.ofReal ((Q x).toReal *
        (likelihoodRatio Q P x +
          ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0)) := by
  classical
  have hI_meas := measurable_poissonRaceIndex_bound hsub hX_meas hX_indep hX_law hT hXT_indep
  have hae_supp := ae_winner_mem_support hsub hX_meas hX_indep hX_law hT hXT_indep
  let S : Set Ω := ⋃ x ∈ Q.support.toFinset, {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x}
  have hae_S : S =ᵐ[μ] univ := by
    filter_upwards [hae_supp] with ω hω
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    exact mem_biUnion (Set.mem_toFinset.mpr hω) rfl
  have hfib_meas : ∀ x : α, MeasurableSet {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x} :=
    fun x => measurable_stopped_winner hX_meas hI_meas x
  have hdisj : Set.PairwiseDisjoint (Q.support.toFinset : Set α)
      fun x => {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x} := by
    intro x _ y _ hxy
    refine Set.disjoint_left.mpr fun ω hx hy => hxy ?_
    exact hx.symm.trans hy
  calc ∫⁻ ω, (poissonRaceIndex Q P X T ω : ℝ≥0∞) ∂μ
    _ = ∫⁻ ω in univ, (poissonRaceIndex Q P X T ω : ℝ≥0∞) ∂μ := (setLIntegral_univ _).symm
    _ = ∫⁻ ω in S, (poissonRaceIndex Q P X T ω : ℝ≥0∞) ∂μ :=
        (setLIntegral_congr hae_S).symm
    _ = ∑ x ∈ Q.support.toFinset,
          ∫⁻ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
            (poissonRaceIndex Q P X T ω : ℝ≥0∞) ∂μ :=
        lintegral_biUnion_finset hdisj (fun x _ => hfib_meas x) _
    _ = ∑ x ∈ Q.support.toFinset, ENNReal.ofReal ((Q x).toReal *
          (likelihoodRatio Q P x +
            ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        exact (lintegral_poissonRaceIndex_on_fiber hsub hX_meas hX_indep hX_law hT hXT_indep
          (Set.mem_toFinset.mp hx)).2
    _ = ∑ x : α, ENNReal.ofReal ((Q x).toReal *
          (likelihoodRatio Q P x +
            ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0)) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        rw [Set.mem_toFinset, PMF.mem_support_iff, not_not] at hx
        simp [hx]

/-- Integrability of the real-valued Poisson race stopping index
`(poissonRaceIndex Q P X T · : ℝ)`. -/
theorem integrable_poissonRaceIndex [Finite α]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    Integrable (fun ω => (poissonRaceIndex Q P X T ω : ℝ)) μ := by
  have : Fintype α := Fintype.ofFinite α
  have hI_meas := measurable_poissonRaceIndex_bound hsub hX_meas hX_indep hX_law hT hXT_indep
  have hI_real_meas : Measurable (fun ω => (poissonRaceIndex Q P X T ω : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hI_meas
  refine ⟨hI_real_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm_eq : (fun ω => ‖(poissonRaceIndex Q P X T ω : ℝ)‖ₑ) =
      fun ω => (poissonRaceIndex Q P X T ω : ℝ≥0∞) := by
    ext ω
    simp
  rw [hnorm_eq, integrable_poissonRaceIndex_aux hsub hX_meas hX_indep hX_law hT hXT_indep]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

/-- Integrability of `fun ω => Real.logb 2 (poissonRaceIndex Q P X T ω)`. -/
theorem integrable_logb_poissonRaceIndex [Finite α]
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    Integrable (fun ω => Real.logb 2 (poissonRaceIndex Q P X T ω)) μ := by
  have hI_meas := measurable_poissonRaceIndex_bound hsub hX_meas hX_indep hX_law hT hXT_indep
  have hlog_meas : Measurable (fun ω => Real.logb 2 (poissonRaceIndex Q P X T ω)) := by
    have hcont : Measurable (fun x : ℝ => Real.log x / Real.log 2) :=
      Real.measurable_log.div_const _
    exact (hcont.comp ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hI_meas))
  refine (integrable_poissonRaceIndex hsub hX_meas hX_indep hX_law hT hXT_indep).mono'
    hlog_meas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have hge1 : (1 : ℝ) ≤ (poissonRaceIndex Q P X T ω : ℝ) :=
    Nat.one_le_cast.mpr (one_le_poissonRaceIndex Q P X T ω)
  have hI_pos : (0 : ℝ) < (poissonRaceIndex Q P X T ω : ℝ) := by linarith
  have hnonneg : 0 ≤ Real.logb 2 (poissonRaceIndex Q P X T ω) :=
    Real.logb_nonneg (by norm_num) hge1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_half : Real.log ((poissonRaceIndex Q P X T ω : ℝ) / 2) ≤
      (poissonRaceIndex Q P X T ω : ℝ) / 2 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hI_pos (by norm_num))
  have hlog_div2 : Real.log ((poissonRaceIndex Q P X T ω : ℝ) / 2) =
      Real.log (poissonRaceIndex Q P X T ω) - Real.log 2 :=
    Real.log_div hI_pos.ne' (by norm_num)
  have hlog_le_half : Real.log (poissonRaceIndex Q P X T ω) ≤
      (poissonRaceIndex Q P X T ω : ℝ) / 2 := by
    linarith
  have hle_I : Real.logb 2 (poissonRaceIndex Q P X T ω) ≤ (poissonRaceIndex Q P X T ω : ℝ) := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    nlinarith
  rw [Real.norm_of_nonneg hnonneg]
  exact hle_I

end FiberExpectation

section UpperBoundTheorems

variable {Ω α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
  [MeasurableSpace Ω]

private lemma expected_poissonRaceIndex_eq
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    ∫ ω, (poissonRaceIndex Q P X T ω : ℝ) ∂μ =
      ∑ x : α, (Q x).toReal *
        (likelihoodRatio Q P x +
          ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) := by
  have hI_meas := measurable_poissonRaceIndex_bound hsub hX_meas hX_indep hX_law hT hXT_indep
  have hI_real_meas : Measurable (fun ω => (poissonRaceIndex Q P X T ω : ℝ)) :=
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hI_meas
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => Nat.cast_nonneg (α := ℝ) _) hI_real_meas.aestronglyMeasurable]
  have hfun : (fun ω => ENNReal.ofReal (poissonRaceIndex Q P X T ω : ℝ)) =
      fun ω => (poissonRaceIndex Q P X T ω : ℝ≥0∞) := by
    ext ω; exact ENNReal.ofReal_natCast _
  rw [hfun, integrable_poissonRaceIndex_aux hsub hX_meas hX_indep hX_law hT hXT_indep]
  have hnn : ∀ x : α,
      0 ≤ (Q x).toReal *
        (likelihoodRatio Q P x +
          ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) := by
    intro x
    by_cases hx : x ∈ Q.support
    · exact mul_nonneg ENNReal.toReal_nonneg
        (add_nonneg (likelihoodRatio_pos hsub hx).le
          (Finset.sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)))
    · have hQx0 : Q x = 0 := by
        by_contra hne
        exact hx ((PMF.mem_support_iff Q x).mpr hne)
      simp [hQx0]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hnn x),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ => hnn x)]

/-- Section 3.2 Remark (`arXiv:2608.26996`, `L398-L403`): the expected number of samples
inspected by the Poisson race simulator satisfies
$$
\mathbb{E}[I] \le 1 + \sum_{x \in \mathcal{X}} \frac{Q(x)^2}{P(x)}.
$$ -/
theorem expected_poissonRaceIndex_le
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    ∫ ω, (poissonRaceIndex Q P X T ω : ℝ) ∂μ ≤
      1 + ∑ x : α, ((Q x).toReal) ^ 2 / (P x).toReal := by
  rw [expected_poissonRaceIndex_eq hsub hX_meas hX_indep hX_law hT hXT_indep]
  have hsplit :
      ∑ x : α, (Q x).toReal *
          (likelihoodRatio Q P x +
            ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) =
        (∑ x : α, ((Q x).toReal) ^ 2 / (P x).toReal) +
          ∑ x : α, (Q x).toReal *
            ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [likelihoodRatio_def, sq, mul_div_assoc']
  have htail_le :
      (∑ x : α, (Q x).toReal *
          ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) ≤ 1 := by
    have hpt : ∀ x y : α,
        (Q x).toReal * ((P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) ≤
          (Q x).toReal * (Q y).toReal := by
      intro x y
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hyP : P y = 0
      · have hyP' : y ∉ P.support := fun hmem => (PMF.mem_support_iff P y).mp hmem hyP
        have hyQ' : y ∉ Q.support := fun hmem => hyP' (hsub hmem)
        have hyQ : Q y = 0 := by
          by_contra hne
          exact hyQ' ((PMF.mem_support_iff Q y).mpr hne)
        simp [hyP, hyQ]
      · have hPy_pos : 0 < (P y).toReal := ENNReal.toReal_pos hyP (P.apply_ne_top y)
        have hRx_nn : 0 ≤ likelihoodRatio Q P x := likelihoodRatio_nonneg Q P x
        have hRy_nn : 0 ≤ likelihoodRatio Q P y := likelihoodRatio_nonneg Q P y
        have hmax_le : max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0 ≤
            likelihoodRatio Q P y := by
          refine max_le ?_ hRy_nn
          linarith
        calc (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0
          _ ≤ (P y).toReal * likelihoodRatio Q P y :=
              mul_le_mul_of_nonneg_left hmax_le hPy_pos.le
          _ = (Q y).toReal := by
              rw [likelihoodRatio_def]
              exact mul_div_cancel₀ _ hPy_pos.ne'
    calc ∑ x : α, (Q x).toReal *
          ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0
      _ = ∑ x : α, ∑ y : α,
            (Q x).toReal * ((P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) :=
          Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ ≤ ∑ x : α, ∑ y : α, (Q x).toReal * (Q y).toReal :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
      _ = (∑ x : α, (Q x).toReal) * ∑ y : α, (Q y).toReal := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = 1 := by rw [sum_pmf_toReal_eq_one Q, mul_one]
  linarith

/-- Sharp upper bound on the Poisson race simulator cost (`arXiv:2608.26996`, Section 3.2):
$$
\mathbb{E}[\log_2 I] \le D(Q \| P) + \frac{\|Q - P\|_1}{\ln 2}.
$$ -/
theorem poissonRace_cost_upper_bound_sharp
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    simulatorCost μ (poissonRaceIndex Q P X T) ≤
      klDivBase2 Q P + l1Dist Q P / Real.log 2 := by
  classical
  have : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  have hI_meas := measurable_poissonRaceIndex_bound hsub hX_meas hX_indep hX_law hT hXT_indep
  have hwin_law := hasLaw_poissonRace_winner hsub hX_meas hX_indep hX_law hT hXT_indep
  have hint_log := integrable_logb_poissonRaceIndex hsub hX_meas hX_indep hX_law hT hXT_indep
  have hfib_meas : ∀ x : α, MeasurableSet {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x} :=
    fun x => measurable_stopped_winner hX_meas hI_meas x
  have hae_supp := ae_winner_mem_support hsub hX_meas hX_indep hX_law hT hXT_indep
  let S : Set Ω := ⋃ x ∈ Q.support.toFinset, {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x}
  have hae_S : S =ᵐ[μ] univ := by
    filter_upwards [hae_supp] with ω hω
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    exact mem_biUnion (Set.mem_toFinset.mpr hω) rfl
  have hdisj : Set.Pairwise (Q.support.toFinset : Set α)
      (Function.onFun Disjoint fun x => {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x}) := by
    intro x _ y _ hxy
    refine Set.disjoint_left.mpr fun ω hx hy => hxy ?_
    exact hx.symm.trans hy
  have hsplit_cost :
      simulatorCost μ (poissonRaceIndex Q P X T) =
        ∑ x ∈ Q.support.toFinset,
          ∫ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
            Real.logb 2 (poissonRaceIndex Q P X T ω) ∂μ := by
    rw [simulatorCost_def, ← setIntegral_univ, ← setIntegral_congr_set hae_S]
    exact integral_biUnion_finset Q.support.toFinset (fun x _ => hfib_meas x) hdisj
      (fun x _ => hint_log.integrableOn)
  have hjensen_fiber : ∀ x ∈ Q.support.toFinset,
      ∫ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
          Real.logb 2 (poissonRaceIndex Q P X T ω) ∂μ ≤
        (Q x).toReal * Real.logb 2
          (likelihoodRatio Q P x +
            ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) := by
    intro x hx_fin
    have hx : x ∈ Q.support := Set.mem_toFinset.mp hx_fin
    have hQx_pos : 0 < (Q x).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff Q x).mp hx) (Q.apply_ne_top x)
    have hfib_vol : μ {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x} = Q x := by
      rw [hwin_law.measure_eq (MeasurableSet.singleton x)]
      simp
    have hQx_ne0 : μ {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x} ≠ 0 := by
      rw [hfib_vol]; exact (PMF.mem_support_iff Q x).mp hx
    let μx : Measure Ω := μ[|{ω | X (poissonRaceIndex Q P X T ω - 1) ω = x}]
    have : IsProbabilityMeasure μx :=
      cond_isProbabilityMeasure hQx_ne0
    have hj_meas : Measurable (fun ω => (poissonRaceIndex Q P X T ω : ℝ)) :=
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp hI_meas
    have hI_fib_int :
        IntegrableOn (fun ω => (poissonRaceIndex Q P X T ω : ℝ))
          {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x} μ :=
      (integrable_poissonRaceIndex hsub hX_meas hX_indep hX_law hT hXT_indep).integrableOn
    have hlog_fib_int :
        IntegrableOn (fun ω => Real.logb 2 (poissonRaceIndex Q P X T ω))
          {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x} μ :=
      hint_log.integrableOn
    have hI_cond_int : Integrable (fun ω => (poissonRaceIndex Q P X T ω : ℝ)) μx := by
      dsimp only [μx]
      rw [ProbabilityTheory.cond, integrable_smul_measure]
      · exact hI_fib_int
      · rw [hfib_vol]; exact ENNReal.inv_ne_zero.mpr (Q.apply_ne_top x)
      · exact ENNReal.inv_ne_top.mpr hQx_ne0
    have hlog_cond_int : Integrable (fun ω => Real.logb 2 (poissonRaceIndex Q P X T ω)) μx := by
      dsimp only [μx]
      rw [ProbabilityTheory.cond, integrable_smul_measure]
      · exact hlog_fib_int
      · rw [hfib_vol]; exact ENNReal.inv_ne_zero.mpr (Q.apply_ne_top x)
      · exact ENNReal.inv_ne_top.mpr hQx_ne0
    have hconv_neg : ConvexOn ℝ (Set.Ici (1 : ℝ)) (fun t : ℝ => -Real.logb 2 t) := by
      refine (concaveOn_logb_two_Ioi.neg).subset (fun t ht => ?_) (convex_Ici 1)
      have : (1 : ℝ) ≤ t := ht
      exact Set.mem_Ioi.mpr (by linarith)
    have hcont_neg : ContinuousOn (fun t : ℝ => -Real.logb 2 t) (Set.Ici (1 : ℝ)) := by
      refine (Real.continuousOn_logb.neg).mono fun t ht => ?_
      have : (1 : ℝ) ≤ t := ht
      exact Set.mem_compl_singleton_iff.mpr (by linarith)
    have hjensen := hconv_neg.map_integral_le hcont_neg isClosed_Ici
      (ae_of_all _ fun ω =>
        Set.mem_Ici.mpr (Nat.one_le_cast.mpr (one_le_poissonRaceIndex Q P X T ω)))
      hI_cond_int hlog_cond_int.neg
    rw [integral_neg, neg_le_neg_iff] at hjensen
    have hcond_eq : ∀ {f : Ω → ℝ},
        ∫ ω, f ω ∂μx = ((Q x).toReal)⁻¹ *
          ∫ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x}, f ω ∂μ := by
      intro f
      dsimp only [μx]
      rw [ProbabilityTheory.cond, integral_smul_measure, hfib_vol, smul_eq_mul, ENNReal.toReal_inv]
    have hcond_I :
        ∫ ω, (poissonRaceIndex Q P X T ω : ℝ) ∂μx =
          likelihoodRatio Q P x +
            ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0 := by
      rw [hcond_eq (f := fun ω => (poissonRaceIndex Q P X T ω : ℝ))]
      have hnonneg : 0 ≤ᵐ[μ.restrict {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x}]
          fun ω => (poissonRaceIndex Q P X T ω : ℝ) :=
        ae_of_all _ fun ω => Nat.cast_nonneg _
      rw [integral_eq_lintegral_of_nonneg_ae hnonneg hj_meas.aestronglyMeasurable]
      have hfun : (fun ω => ENNReal.ofReal (poissonRaceIndex Q P X T ω : ℝ)) =
          fun ω => (poissonRaceIndex Q P X T ω : ℝ≥0∞) := by
        ext ω; exact ENNReal.ofReal_natCast _
      rw [hfun,
        (lintegral_poissonRaceIndex_on_fiber hsub hX_meas hX_indep hX_law hT hXT_indep hx).2]
      have hrhs_nn : 0 ≤ (Q x).toReal *
          (likelihoodRatio Q P x +
            ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) :=
        mul_nonneg hQx_pos.le (add_nonneg (likelihoodRatio_pos hsub hx).le
          (Finset.sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)))
      rw [ENNReal.toReal_ofReal hrhs_nn, inv_mul_cancel_left₀ hQx_pos.ne']
    rw [hcond_eq, hcond_I] at hjensen
    calc ∫ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
          Real.logb 2 (poissonRaceIndex Q P X T ω) ∂μ
      _ = (Q x).toReal * (((Q x).toReal)⁻¹ *
            ∫ ω in {ω | X (poissonRaceIndex Q P X T ω - 1) ω = x},
              Real.logb 2 (poissonRaceIndex Q P X T ω) ∂μ) := by
          rw [mul_inv_cancel_left₀ hQx_pos.ne']
      _ ≤ (Q x).toReal * Real.logb 2
            (likelihoodRatio Q P x +
              ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) :=
          mul_le_mul_of_nonneg_left hjensen hQx_pos.le
  have hsum_jensen :
      simulatorCost μ (poissonRaceIndex Q P X T) ≤
        ∑ x ∈ Q.support.toFinset, (Q x).toReal * Real.logb 2
          (likelihoodRatio Q P x +
            ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) := by
    rw [hsplit_cost]
    exact Finset.sum_le_sum hjensen_fiber
  have hlog_split :
      ∑ x ∈ Q.support.toFinset, (Q x).toReal * Real.logb 2
          (likelihoodRatio Q P x +
            ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) =
        klDivBase2 Q P + ∑ x ∈ Q.support.toFinset, (Q x).toReal * Real.logb 2
          (1 + (∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) /
            likelihoodRatio Q P x) := by
    have hterm : ∀ x ∈ Q.support.toFinset,
        (Q x).toReal * Real.logb 2
            (likelihoodRatio Q P x +
              ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) =
          (Q x).toReal * Real.logb 2 (likelihoodRatio Q P x) +
          (Q x).toReal * Real.logb 2
            (1 + (∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) /
              likelihoodRatio Q P x) := by
      intro x hx_fin
      have hx : x ∈ Q.support := Set.mem_toFinset.mp hx_fin
      have hRx_pos : 0 < likelihoodRatio Q P x := likelihoodRatio_pos hsub hx
      have hS_pos : 0 < 1 +
          (∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) /
            likelihoodRatio Q P x := by
        have hsum_nn : 0 ≤
            ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0 :=
          Finset.sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)
        linarith [div_nonneg hsum_nn hRx_pos.le]
      have harg :
          likelihoodRatio Q P x +
              ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0 =
            likelihoodRatio Q P x *
              (1 + (∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) /
                likelihoodRatio Q P x) := by
        field_simp [hRx_pos.ne']
      rw [harg, Real.logb_mul hRx_pos.ne' hS_pos.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    rw [klDivBase2_def]
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).trans ?_
    · intro x _ hx_not
      rw [Set.mem_toFinset, PMF.mem_support_iff, not_not] at hx_not
      simp [hx_not]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [likelihoodRatio_def]
  have hsecond_le :
      ∑ x ∈ Q.support.toFinset, (Q x).toReal * Real.logb 2
          (1 + (∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) /
            likelihoodRatio Q P x) ≤
        l1Dist Q P / Real.log 2 := by
    have hpt1 : ∀ x ∈ Q.support.toFinset,
        (Q x).toReal * Real.logb 2
            (1 + (∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) /
              likelihoodRatio Q P x) ≤
          (∑ y : α, (P x).toReal * (P y).toReal *
            max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) / Real.log 2 := by
      intro x hx_fin
      have hx : x ∈ Q.support := Set.mem_toFinset.mp hx_fin
      have hRx_pos : 0 < likelihoodRatio Q P x := likelihoodRatio_pos hsub hx
      have hPx_pos : 0 < (P x).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff P x).mp (hsub hx)) (P.apply_ne_top x)
      have hξ_nn : 0 ≤
          (∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) /
            likelihoodRatio Q P x :=
        div_nonneg
          (Finset.sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
          hRx_pos.le
      have hlog_le :=
        mul_le_mul_of_nonneg_left (logb_two_one_add_le hξ_nn) (ENNReal.toReal_nonneg (a := Q x))
      have hq_div : (Q x).toReal / likelihoodRatio Q P x = (P x).toReal := by
        have hQx_pos : 0 < (Q x).toReal :=
          ENNReal.toReal_pos ((PMF.mem_support_iff Q x).mp hx) (Q.apply_ne_top x)
        rw [likelihoodRatio_def]
        field_simp [hPx_pos.ne', hQx_pos.ne']
      calc (Q x).toReal * Real.logb 2
            (1 + (∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) /
              likelihoodRatio Q P x)
        _ ≤ (Q x).toReal *
              ((∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) /
                likelihoodRatio Q P x / Real.log 2) := hlog_le
        _ = ((Q x).toReal / likelihoodRatio Q P x) *
              (∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) /
                Real.log 2 := by ring
        _ = ((P x).toReal *
              ∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) /
                Real.log 2 := by rw [hq_div]
        _ = (∑ y : α, (P x).toReal * (P y).toReal *
              max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) / Real.log 2 := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            ring
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc ∑ x ∈ Q.support.toFinset, (Q x).toReal * Real.logb 2
          (1 + (∑ y : α, (P y).toReal * max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) /
            likelihoodRatio Q P x)
      _ ≤ ∑ x ∈ Q.support.toFinset,
            (∑ y : α, (P x).toReal * (P y).toReal *
              max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) / Real.log 2 :=
          Finset.sum_le_sum hpt1
      _ ≤ ∑ x : α,
            (∑ y : α, (P x).toReal * (P y).toReal *
              max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) / Real.log 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => ?_
          exact div_nonneg (Finset.sum_nonneg fun y _ =>
            mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (le_max_right _ _))
            hlog_pos.le
      _ = (∑ x : α, ∑ y : α, (P x).toReal * (P y).toReal *
            max (likelihoodRatio Q P y - likelihoodRatio Q P x) 0) / Real.log 2 :=
          (Finset.sum_div _ _ _).symm
      _ ≤ l1Dist Q P / Real.log 2 :=
          div_le_div_of_nonneg_right (sum_sum_P_mul_posPart_le_l1Dist hsub) hlog_pos.le
  linarith [hsum_jensen, hlog_split, hsecond_le]

/-- Main cost upper bound (`arXiv:2608.26996`, Section 1 Theorem): when
`Q.support ⊆ P.support` (equivalently $D(Q \| P) < \infty$), the Poisson race simulator satisfies
$$
\mathbb{E}[\log_2 I] \le D(Q \| P) + 1.45 \|Q - P\|_1.
$$ -/
theorem poissonRace_cost_upper_bound
    {P Q : PMF α} (hsub : Q.support ⊆ P.support) {μ : Measure Ω}
    {X : ℕ → Ω → α} {T : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ n, HasLaw (X n) P.toMeasure μ)
    (hT : IsUnitPoissonArrivals μ T)
    (hXT_indep : IndepFun (fun ω n => X n ω) (fun ω n => T n ω) μ) :
    simulatorCost μ (poissonRaceIndex Q P X T) ≤
      klDivBase2 Q P + 1.45 * l1Dist Q P := by
  have hsharp := poissonRace_cost_upper_bound_sharp hsub hX_meas hX_indep hX_law hT hXT_indep
  have hlog2_gt : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hdiv_le : l1Dist Q P / Real.log 2 ≤ 1.45 * l1Dist Q P := by
    rw [div_eq_mul_inv, mul_comm (l1Dist Q P)]
    refine mul_le_mul_of_nonneg_right ?_ (l1Dist_nonneg Q P)
    have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith
  linarith

end UpperBoundTheorems

end Papers.arxiv_2608_26996
