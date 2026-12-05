module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Dylan King, Clayton Mizgerd,
   "The online monotone array completion problem", arXiv:2606.32015 (v1),
   https://arxiv.org/abs/2606.32015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_32015.Potential

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.Independence.CondExp

/-!
# Online Monotone Array Completion: Lower Bound

Formalization of the potential-process progress estimates and asymptotic and high-probability
lower bounds for the without-replacement online monotone array completion game on arrays of
length $n$ with i.i.d. $\mathrm{Unif}[0, 1]$ observations:

- One-step conditional expected positive decrement bound
  $\mathbb{E}[(Q_t - Q_{t+1})_+ \mid \mathcal{F}_t] \le 2 Q_t / a$ (`potentialProc`,
  `condExp_posPart_potentialProc_sub_le`) for every adaptive randomized strategy.
- Logarithmic scale $\Phi(q) = \log(1 + q / 2)$ (`phi`), finite-horizon expectation progress
  bound (`expectation_phi_sub_le`), and exponential lower-tail bound (`tail_completionTime_le`).
- Parameterized and explicit expectation lower bounds (`lower_bound_of_param`,
  `sup_lower_bound_le_expectedTime`, `lowerBoundFun`, `lowerBoundFun_le_expectedTime`), asymptotic
  lower bound $T_S(n) \ge (1/2 - o(1)) n \log n$ (`tendsto_lowerBoundFun_div`,
  `lower_bound_asymptotic`), and polynomial-failure high-probability lower bound
  $\mathbb{P}(\tau_S \le (1/2 - \varepsilon) n \log n) \le n^{-2\varepsilon^2}$
  (`hp_lower_bound`).

## Main declarations

- `Papers.arxiv_2606_32015.potentialProc`,
  `Papers.arxiv_2606_32015.condExp_posPart_potentialProc_sub_le`,
  `Papers.arxiv_2606_32015.phi`, `Papers.arxiv_2606_32015.expectation_phi_sub_le`,
  `Papers.arxiv_2606_32015.tail_completionTime_le`,
  `Papers.arxiv_2606_32015.lower_bound_of_param`,
  `Papers.arxiv_2606_32015.sup_lower_bound_le_expectedTime`,
  `Papers.arxiv_2606_32015.optLowerParam`,
  `Papers.arxiv_2606_32015.lowerBoundFun`,
  `Papers.arxiv_2606_32015.lowerBoundFun_le_expectedTime`,
  `Papers.arxiv_2606_32015.tendsto_lowerBoundFun_div`,
  `Papers.arxiv_2606_32015.lower_bound_asymptotic`,
  `Papers.arxiv_2606_32015.hp_lower_bound`.

## Source correspondence

Corresponds to Section 2 of `main.tex`
(`arXiv:2606.32015v1`): ,
, , , and
.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Asymptotics

namespace Papers.arxiv_2606_32015

/-! ### Potential Process and One-Step Conditional Decrement -/

section ConditionalDecrement

variable {n : ℕ}

/-- The potential process $Q_t = Q(\text{stateSeq}_t)$ along adaptive play of strategy `S`. -/
noncomputable def potentialProc (S : Strategy n) (param : ℝ) (t : ℕ) (z : S.Υ × (ℕ → ℝ)) : ℝ :=
  (stateSeq S t z.1 z.2).potential param

lemma potentialProc_def (S : Strategy n) (param : ℝ) (t : ℕ) (z : S.Υ × (ℕ → ℝ)) :
    potentialProc S param t z = (stateSeq S t z.1 z.2).potential param := rfl

lemma measurable_potentialProc_filtration (S : Strategy n) (param : ℝ) (t : ℕ) :
    Measurable[(strategyFiltration S.Υ).seq t] (potentialProc S param t) :=
  (PartialArray.measurable_potential param).comp (measurable_stateSeq S t)

lemma measurable_potentialProc (S : Strategy n) (param : ℝ) (t : ℕ) :
    Measurable (potentialProc S param t) :=
  (measurable_potentialProc_filtration S param t).mono ((strategyFiltration S.Υ).le t) le_rfl

lemma potentialProc_nonneg (S : Strategy n) (param : ℝ) (t : ℕ) (z : S.Υ × (ℕ → ℝ)) :
    0 ≤ potentialProc S param t z := PartialArray.potential_nonneg param _

lemma potentialProc_le_add_one (S : Strategy n) {param : ℝ} (hparam : 0 ≤ param) (t : ℕ)
    (z : S.Υ × (ℕ → ℝ)) : potentialProc S param t z ≤ (n : ℝ) + 1 :=
  PartialArray.potential_le_add_one hparam _

lemma potentialProc_eq_zero_of_completionTime_le {S : Strategy n} (param : ℝ) {t : ℕ}
    {z : S.Υ × (ℕ → ℝ)} (ht : completionTime S z ≤ (t : ℕ∞)) :
    potentialProc S param t z = 0 :=
  PartialArray.potential_eq_zero_of_isComplete param (isComplete_stateSeq_of_ge_completionTime ht)

lemma potentialProc_sub_le_two (S : Strategy n) {param : ℝ} (hparam : 0 ≤ param) (t : ℕ)
    (z : S.Υ × (ℕ → ℝ)) : potentialProc S param t z - potentialProc S param (t + 1) z ≤ 2 :=
  PartialArray.potential_sub_le_two_of_isOneStepUpdate hparam (isOneStepUpdate_stateSeq S t z.1 z.2)

private noncomputable def badSlice (a : PartialArray n) (param : ℝ) (l : Fin n) : Set ℝ :=
  if a.blockCap l = 1 then Icc (a.blockLeftVal l) (a.blockRightVal l)
  else Ico (a.blockLeftVal l) (a.blockLeftVal l + 1 / param) ∪
      Ioc (a.blockRightVal l - 1 / param) (a.blockRightVal l)

private lemma measurableSet_badSlice (a : PartialArray n) (param : ℝ) (l : Fin n) :
    MeasurableSet (badSlice a param l) := by
  rw [badSlice]; split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico.union measurableSet_Ioc

private lemma unif01_real_mul_badSlice_le (a : PartialArray n) {param : ℝ} (hparam : 0 < param)
    (l : Fin n) :
    a.blockPotential param l * unif01.real (badSlice a param l) ≤
      2 * a.blockPotential param l / param := by
  have hunif : unif01 = volume.restrict (Ioc (0 : ℝ) 1) := by
    rw [unif01_def, TauCeti.Probability.uniformMeasure_eq_smul]; simp
  have hpot_nn := a.blockPotential_nonneg param l
  rw [badSlice]; split_ifs with hcap
  · by_cases hpos : 0 < a.blockPotential param l
    · have hlt : param * a.blockLen l < 2 := by
        rw [PartialArray.blockPotential_def, hcap] at hpos
        have hpos' : (0 : ℝ) < (1 : ℕ) + 1 - param * a.blockLen l := by
          by_contra hnot; rw [max_eq_right (le_of_not_gt hnot)] at hpos; exact lt_irrefl 0 hpos
        norm_num at hpos'; linarith
      rw [unif01_real_Icc (a.blockLeftVal_mem_Icc l).1 (a.blockRightVal_mem_Icc l).2
        (a.blockLeftVal_le_blockRightVal l), ← PartialArray.blockLen_def]
      exact (mul_le_mul_of_nonneg_left ((lt_div_iff₀' hparam).mpr hlt).le hpot_nn).trans_eq
        (by ring)
    · rw [le_antisymm (le_of_not_gt hpos) hpot_nn, zero_mul, mul_zero, zero_div]
  · have hIco : unif01 (Ico (a.blockLeftVal l) (a.blockLeftVal l + 1 / param)) ≤
        ENNReal.ofReal (1 / param) := by
      rw [hunif]; exact (Measure.restrict_le_self _).trans_eq (by rw [Real.volume_Ico]; ring_nf)
    have hIoc : unif01 (Ioc (a.blockRightVal l - 1 / param) (a.blockRightVal l)) ≤
        ENNReal.ofReal (1 / param) := by
      rw [hunif]; exact (Measure.restrict_le_self _).trans_eq (by rw [Real.volume_Ioc]; ring_nf)
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) ((measure_union_le _ _).trans
        (add_le_add hIco hIoc))
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (one_div_nonneg.mpr hparam.le)] at hto
    have hreal_le : unif01.real (Ico (a.blockLeftVal l) (a.blockLeftVal l + 1 / param) ∪
        Ioc (a.blockRightVal l - 1 / param) (a.blockRightVal l)) ≤ 2 / param :=
      hto.trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hreal_le hpot_nn).trans_eq (by ring)

private lemma decrement_pointwise_le_sum_badSlice (a : PartialArray n) {param : ℝ}
    (hparam : 0 < param) (mv : ℝ → Move n) (y : ℝ) :
    max (a.potential param - (a.applyMove y (mv y)).potential param) 0 ≤
      ∑ l ∈ a.blockStarts,
        (badSlice a param l).indicator (fun _ ↦ a.blockPotential param l) y := by
  classical
  by_cases hpos : 0 < a.potential param - (a.applyMove y (mv y)).potential param
  · rw [max_eq_left hpos.le]
    have hupd := PartialArray.isOneStepUpdate_applyMove a y (mv y)
    rw [PartialArray.isOneStepUpdate_def] at hupd
    rcases hupd with heq | ⟨j, hj, hy, ha'⟩
    · rw [heq, sub_self] at hpos; exact absurd hpos (lt_irrefl 0)
    · obtain ⟨l, hl, hlj, hjend⟩ := PartialArray.exists_blockStart_of_entries_none hj
      have hdrop : a.potential param - (a.applyMove y (mv y)).potential param ≤
          a.blockPotential param l ∧ y ∈ badSlice a param l := by
        have hle : l.val ≤ j.val := hlj
        rcases hle.eq_or_lt with hjl | hlj_lt
        · by_cases hj1 : j.val + 1 = a.blockEnd l
          · have hcap : a.blockCap l = 1 := by rw [PartialArray.blockCap_def]; omega
            simp only [badSlice, hcap, ↓reduceIte]
            exact ⟨(PartialArray.potential_sub_eq_of_singleton_update param ha' hl hjl.symm hj1).le,
              PartialArray.mem_Icc_block_of_update ha' hy hlj hjend⟩
          · have hedge := PartialArray.potential_sub_le_of_edge_update hparam.le hj hy ha' hl
              (Or.inl ⟨hjl.symm, by omega⟩)
            have hcap : a.blockCap l ≠ 1 := by rw [PartialArray.blockCap_def]; omega
            simp only [badSlice, hcap, ↓reduceIte]
            exact ⟨hedge.2.1, hedge.2.2 hparam (by linarith)⟩
        · by_cases hj1 : j.val + 1 = a.blockEnd l
          · have hedge := PartialArray.potential_sub_le_of_edge_update hparam.le hj hy ha' hl
              (Or.inr ⟨hlj_lt, hj1⟩)
            have hcap : a.blockCap l ≠ 1 := by rw [PartialArray.blockCap_def]; omega
            simp only [badSlice, hcap, ↓reduceIte]
            exact ⟨hedge.2.1, hedge.2.2 hparam (by linarith)⟩
          · exact absurd (sub_nonpos.mpr
              (PartialArray.potential_le_of_interior_update param ha' hl hlj_lt (by omega)))
              (not_le_of_gt hpos)
      calc a.potential param - (a.applyMove y (mv y)).potential param
          ≤ a.blockPotential param l := hdrop.1
        _ = (badSlice a param l).indicator (fun _ ↦ a.blockPotential param l) y := by
            rw [Set.indicator_of_mem hdrop.2]
        _ ≤ ∑ l' ∈ a.blockStarts,
              (badSlice a param l').indicator (fun _ ↦ a.blockPotential param l') y :=
            Finset.single_le_sum
              (fun l' _ ↦ Set.indicator_nonneg (fun _ _ ↦ a.blockPotential_nonneg param l') y) hl
  · rw [max_eq_right (le_of_not_gt hpos)]
    exact Finset.sum_nonneg fun l _ ↦
      Set.indicator_nonneg (fun _ _ ↦ a.blockPotential_nonneg param l) y

private def snocHist {t : ℕ} (h : Fin t → ℝ) (y : ℝ) : Fin (t + 1) → ℝ :=
  fun i ↦ if hi : i.val < t then h ⟨i.val, hi⟩ else y

private lemma snocHist_prefixHist (t : ℕ) (x : ℕ → ℝ) :
    snocHist (prefixHist t x) (x t) = prefixHist (t + 1) x := by
  ext i; simp only [snocHist, prefixHist_apply]; split_ifs with hi
  · rfl
  · rw [show i.val = t by omega]

private lemma measurable_snocHist_pair (S : Strategy n) (t : ℕ) :
    Measurable (fun q : (S.Υ × (Fin t → ℝ)) × ℝ ↦ (q.1.1, snocHist q.1.2 q.2)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
  by_cases hi : i.val < t
  · simp only [snocHist, hi, ↓reduceDIte]
    exact (measurable_pi_apply (⟨i.val, hi⟩ : Fin t)).comp (measurable_snd.comp measurable_fst)
  · simp only [snocHist, hi, ↓reduceDIte]; exact measurable_snd

private lemma stateSeqHist_snocHist (S : Strategy n) (t : ℕ) (u : S.Υ) (h : Fin t → ℝ) (y : ℝ) :
    stateSeqHist S (t + 1) (u, snocHist h y) =
      (stateSeqHist S t (u, h)).applyMove y (S.decide t u h y) := by
  have hi : Fin.init (snocHist h y) = h := by ext i; simp [Fin.init, snocHist, i.isLt]
  have hl : snocHist h y (Fin.last t) = y := by simp [snocHist]
  change (stateSeqHist S t (u, Fin.init (snocHist h y))).applyMove (snocHist h y (Fin.last t))
      (S.decide t u (Fin.init (snocHist h y)) (snocHist h y (Fin.last t))) =
    (stateSeqHist S t (u, h)).applyMove y (S.decide t u h y)
  rw [hi, hl]

/-- Key one-step conditional expected decrement estimate:
`E[(Q_t - Q_{t+1})_+ | ℱ_t] ≤ 2 Q_t / a` almost surely. -/
theorem condExp_posPart_potentialProc_sub_le (S : Strategy n) {param : ℝ} (hparam : 0 < param)
    (t : ℕ) :
    (S.ν.prod sampleLaw)[fun z ↦
        max (potentialProc S param t z - potentialProc S param (t + 1) z) 0 |
        (strategyFiltration S.Υ).seq t] ≤ᵐ[S.ν.prod sampleLaw]
      fun z ↦ 2 * potentialProc S param t z / param := by
  let μ := S.ν.prod sampleLaw
  let X : S.Υ × (ℕ → ℝ) → S.Υ × (Fin t → ℝ) := fun z ↦ (z.1, prefixHist t z.2)
  let Y : S.Υ × (ℕ → ℝ) → ℝ := fun z ↦ z.2 t
  let f : (S.Υ × (Fin t → ℝ)) × ℝ → ℝ := fun q ↦
    max ((stateSeqHist S t q.1).potential param -
      (stateSeqHist S (t + 1) (q.1.1, snocHist q.1.2 q.2)).potential param) 0
  have hf_meas : Measurable f :=
    (((PartialArray.measurable_potential param).comp
        ((measurable_stateSeqHist S t).comp measurable_fst)).sub
      ((PartialArray.measurable_potential param).comp
        ((measurable_stateSeqHist S (t + 1)).comp (measurable_snocHist_pair S t)))).max
      measurable_const
  have hcomp : (fun z ↦ f (X z, Y z)) =
      fun z ↦ max (potentialProc S param t z - potentialProc S param (t + 1) z) 0 := by
    funext z; dsimp only [f, X, Y]
    rw [stateSeqHist_apply, snocHist_prefixHist, stateSeqHist_apply]; rfl
  have hint : Integrable (fun z ↦ f (X z, Y z)) μ := by
    rw [hcomp]
    exact Integrable.of_bound (((measurable_potentialProc S param t).sub
        (measurable_potentialProc S param (t + 1))).max measurable_const).aestronglyMeasurable
      2 (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (potentialProc_sub_le_two S hparam.le t z) (by norm_num))
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((strategyFiltration S.Υ).le t) (Measurable.of_comap_le le_rfl)
    ((measurable_pi_apply t).comp measurable_snd) (indep_eval_strategyFiltration S.Υ S.ν t)
    hf_meas.stronglyMeasurable (hcomp ▸ hint)
  change μ[fun z ↦ f (X z, Y z) | (strategyFiltration S.Υ).seq t] =ᵐ[μ]
    fun z ↦ ∫ y, f (X z, y) ∂(μ.map Y) at hcond
  rw [hcomp] at hcond; filter_upwards [hcond] with z hz; rw [hz, map_eval_prod_sampleLaw]
  let p := X z; let a := stateSeqHist S t p
  have ha_eq : a = stateSeq S t z.1 z.2 := stateSeqHist_apply S t z.1 z.2
  have hf_int_unif : Integrable (fun y ↦ f (p, y)) unif01 :=
    Integrable.of_bound
      ((hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      2 (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]; dsimp only [f]; rw [stateSeqHist_snocHist]
        exact max_le (PartialArray.potential_sub_le_two_of_isOneStepUpdate hparam.le
          (PartialArray.isOneStepUpdate_applyMove _ _ _)) (by norm_num))
  have hsum_int : Integrable (fun y ↦ ∑ l ∈ a.blockStarts,
      (badSlice a param l).indicator (fun _ ↦ a.blockPotential param l) y) unif01 :=
    integrable_finsetSum _ fun l _ ↦
      (integrable_const (a.blockPotential param l)).indicator (measurableSet_badSlice a param l)
  calc ∫ y, f (p, y) ∂unif01
      ≤ ∫ y, (∑ l ∈ a.blockStarts,
          (badSlice a param l).indicator (fun _ ↦ a.blockPotential param l) y) ∂unif01 :=
        integral_mono hf_int_unif hsum_int fun y ↦ by
          dsimp only [f, a, p]; rw [stateSeqHist_snocHist]
          exact decrement_pointwise_le_sum_badSlice a hparam (fun y' ↦ S.decide t p.1 p.2 y') y
    _ = ∑ l ∈ a.blockStarts,
          ∫ y, (badSlice a param l).indicator (fun _ ↦ a.blockPotential param l) y ∂unif01 :=
        integral_finsetSum _ fun l _ ↦
          (integrable_const (a.blockPotential param l)).indicator (measurableSet_badSlice a param l)
    _ = ∑ l ∈ a.blockStarts, a.blockPotential param l * unif01.real (badSlice a param l) :=
        Finset.sum_congr rfl fun l _ ↦ by
          rw [integral_indicator_const _ (measurableSet_badSlice a param l), smul_eq_mul, mul_comm]
    _ ≤ ∑ l ∈ a.blockStarts, 2 * a.blockPotential param l / param :=
        Finset.sum_le_sum fun l _ ↦ unif01_real_mul_badSlice_le a hparam l
    _ = 2 * potentialProc S param t z / param := by
        rw [← Finset.sum_div, ← Finset.mul_sum, ← PartialArray.potential_def, ha_eq]; rfl

end ConditionalDecrement

/-! ### Logarithmic Scale, Finite-Horizon Progress, and Exponential Tail Bound -/

section PhiProgress

variable {n : ℕ}

/-- Logarithmic potential transform $\Phi(q) = \log(1 + q / 2)$. -/
noncomputable def phi (q : ℝ) : ℝ := Real.log (1 + q / 2)

lemma phi_def (q : ℝ) : phi q = Real.log (1 + q / 2) := rfl

@[simp]
lemma phi_zero : phi 0 = 0 := by simp [phi]

lemma phi_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ phi q := by
  rw [phi_def]; exact Real.log_nonneg (by linarith)

lemma phi_mono {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (h : q₁ ≤ q₂) : phi q₁ ≤ phi q₂ := by
  rw [phi_def, phi_def]; exact Real.log_le_log (by linarith) (by linarith)

lemma measurable_phi : Measurable phi :=
  Real.measurable_log.comp (measurable_const.add (measurable_id.div_const 2))

private lemma phi_sub_le_one_and_div {q q' : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (hstep : q - q' ≤ 2) :
    max (phi q - phi q') 0 ≤ 1 ∧ (0 < q → max (phi q - phi q') 0 ≤ max (q - q') 0 / q) := by
  by_cases hle : q ≤ q'
  · rw [max_eq_right (sub_nonpos.mpr (phi_mono hq hle))]
    exact ⟨zero_le_one, fun hpos ↦ div_nonneg (le_max_right _ _) hpos.le⟩
  · have hlt : q' < q := lt_of_not_ge hle
    have h1 : 0 < 1 + q / 2 := by linarith
    have h2 : 0 < 1 + q' / 2 := by linarith
    have hlog : phi q - phi q' ≤ (q - q') / (2 + q') := by
      rw [phi_def, phi_def, ← Real.log_div h1.ne' h2.ne']
      exact (Real.log_le_sub_one_of_pos (div_pos h1 h2)).trans_eq (by field_simp; ring)
    rw [max_eq_left (sub_nonneg.mpr (phi_mono hq' hlt.le))]
    refine ⟨hlog.trans ((div_le_div₀ (by norm_num) hstep (by norm_num)
      (by linarith : (2 : ℝ) ≤ 2 + q')).trans_eq (by norm_num)), fun hpos ↦ ?_⟩
    rw [max_eq_left (sub_nonneg.mpr hlt.le)]
    exact hlog.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hlt.le) hpos (by linarith))

private lemma measurable_phiProc (S : Strategy n) (param : ℝ) (t : ℕ) :
    Measurable[(strategyFiltration S.Υ).seq t] (fun z ↦ phi (potentialProc S param t z)) :=
  measurable_phi.comp (measurable_potentialProc_filtration S param t)

private lemma integrable_phi_decrement (S : Strategy n) {param : ℝ} (hparam : 0 ≤ param) (t : ℕ) :
    Integrable (fun z ↦ max (phi (potentialProc S param t z) -
      phi (potentialProc S param (t + 1) z)) 0) (S.ν.prod sampleLaw) :=
  Integrable.of_bound (((measurable_phi.comp (measurable_potentialProc S param t)).sub
      (measurable_phi.comp (measurable_potentialProc S param (t + 1)))).max
        measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact (phi_sub_le_one_and_div (potentialProc_nonneg S param t z)
      (potentialProc_nonneg S param (t + 1) z) (potentialProc_sub_le_two S hparam t z)).1)

private lemma condExp_phi_decrement_le (S : Strategy n) {param : ℝ} (hparam : 0 < param)
    (t : ℕ) :
    (S.ν.prod sampleLaw)[fun z ↦
        max (phi (potentialProc S param t z) - phi (potentialProc S param (t + 1) z)) 0 |
        (strategyFiltration S.Υ).seq t] ≤ᵐ[S.ν.prod sampleLaw]
      {z : S.Υ × (ℕ → ℝ) | (t : ℕ∞) < completionTime S z}.indicator (fun _ ↦ 2 / param) := by
  let μ := S.ν.prod sampleLaw; let Q := potentialProc S param
  let D : S.Υ × (ℕ → ℝ) → ℝ := fun z ↦ max (Q t z - Q (t + 1) z) 0
  let Z : S.Υ × (ℕ → ℝ) → ℝ := fun z ↦ max (phi (Q t z) - phi (Q (t + 1) z)) 0
  let invQ : S.Υ × (ℕ → ℝ) → ℝ := fun z ↦ if 0 < Q t z then (Q t z)⁻¹ else 0
  have hQ_meas := measurable_potentialProc_filtration S param t
  have hinvQ_meas : Measurable[(strategyFiltration S.Υ).seq t] invQ :=
    Measurable.ite (hQ_meas measurableSet_Ioi) hQ_meas.inv measurable_const
  have hD_meas : Measurable D := ((measurable_potentialProc S param t).sub
      (measurable_potentialProc S param (t + 1))).max measurable_const
  have hD_int : Integrable D μ := Integrable.of_bound hD_meas.aestronglyMeasurable 2
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (potentialProc_sub_le_two S hparam.le t z) (by norm_num))
  have hinvQD_int : Integrable (invQ * D) μ := Integrable.of_bound
    ((hinvQ_meas.mono ((strategyFiltration S.Υ).le t) le_rfl).mul hD_meas).aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ by
      change ‖(if 0 < Q t z then (Q t z)⁻¹ else 0) * D z‖ ≤ 1; split_ifs with h
      · rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr h.le) (le_max_right _ _)),
          inv_mul_le_iff₀ h, mul_one]
        exact max_le (by linarith [potentialProc_nonneg S param (t + 1) z]) h.le
      · simp)
  have hmono1 : μ[Z | (strategyFiltration S.Υ).seq t] ≤ᵐ[μ]
      μ[invQ * D | (strategyFiltration S.Υ).seq t] :=
    condExp_mono (integrable_phi_decrement S hparam.le t) hinvQD_int
      (Eventually.of_forall fun z ↦ by
      change Z z ≤ (if 0 < Q t z then (Q t z)⁻¹ else 0) * D z
      have h0 := potentialProc_nonneg S param t z; have h1 := potentialProc_nonneg S param (t + 1) z
      split_ifs with hpos
      · rw [inv_mul_eq_div]
        exact (phi_sub_le_one_and_div h0 h1 (potentialProc_sub_le_two S hparam.le t z)).2 hpos
      · rw [zero_mul]; dsimp only [Z]; rw [le_antisymm (le_of_not_gt hpos) h0, phi_zero]
        exact max_le (sub_nonpos.mpr (phi_nonneg h1)) le_rfl)
  have hpull :=
    condExp_mul_of_stronglyMeasurable_left hinvQ_meas.stronglyMeasurable hinvQD_int hD_int
  filter_upwards [hmono1, hpull, condExp_posPart_potentialProc_sub_le S hparam t] with z hz1 hz2 hz3
  have hmul : invQ z * μ[D | (strategyFiltration S.Υ).seq t] z ≤ invQ z * (2 * Q t z / param) :=
    mul_le_mul_of_nonneg_left hz3 (by dsimp only [invQ]; split_ifs with h <;> positivity)
  refine (hz1.trans_eq hz2 |>.trans hmul).trans ?_; by_cases hpos : 0 < Q t z
  · have hlt : (t : ℕ∞) < completionTime S z := by
      by_contra hnot
      have hz0 := potentialProc_eq_zero_of_completionTime_le param (le_of_not_gt hnot)
      change Q t z = 0 at hz0; linarith
    rw [show invQ z * (2 * Q t z / param) = 2 / param by
      dsimp only [invQ]; split_ifs; field_simp [hpos.ne'], Set.indicator_of_mem hlt]
  · rw [show invQ z * (2 * Q t z / param) = 0 by dsimp only [invQ]; split_ifs; rw [zero_mul]]
    exact Set.indicator_nonneg (fun _ _ ↦ div_nonneg (by norm_num) hparam.le) z

/-- Finite-horizon logarithmic potential progress bound in expectation. -/
theorem expectation_phi_sub_le (S : Strategy n) {param : ℝ} (hparam : 0 < param) {N : ℕ}
    (_hN : 1 ≤ N) :
    phi ((PartialArray.empty n).potential param) -
        ∫ z, phi (potentialProc S param N z) ∂(S.ν.prod sampleLaw) ≤
      (2 / param) * ∑ t ∈ Finset.range N,
        (S.ν.prod sampleLaw).real {z | (t : ℕ∞) < completionTime S z} := by
  let μ := S.ν.prod sampleLaw; let Q := potentialProc S param
  have hphi_int : ∀ t : ℕ, Integrable (fun z ↦ phi (Q t z)) μ := fun t ↦ Integrable.of_bound
    ((measurable_phi.comp (measurable_potentialProc S param t)).aestronglyMeasurable)
    (phi ((n : ℝ) + 1)) (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (phi_nonneg (potentialProc_nonneg S param t z))]
      exact phi_mono (potentialProc_nonneg S param t z) (potentialProc_le_add_one S hparam.le t z))
  have hstep_int : ∀ t : ℕ, ∫ z, max (phi (Q t z) - phi (Q (t + 1) z)) 0 ∂μ ≤
      (2 / param) * μ.real {z | (t : ℕ∞) < completionTime S z} := fun t ↦ by
    have hms : MeasurableSet {z : S.Υ × (ℕ → ℝ) | (t : ℕ∞) < completionTime S z} := by
      rw [show {z : S.Υ × (ℕ → ℝ) | (t : ℕ∞) < completionTime S z} =
          {z : S.Υ × (ℕ → ℝ) | completionTime S z ≤ (t : ℕ∞)}ᶜ by ext z; simp]
      exact ((strategyFiltration S.Υ).le t _ (isStoppingTime_completionTime S t)).compl
    have hle := integral_mono_ae integrable_condExp ((integrable_const (2 / param)).indicator hms)
      (condExp_phi_decrement_le S hparam t)
    rwa [integral_condExp ((strategyFiltration S.Υ).le t),
      integral_indicator_const _ hms, smul_eq_mul, mul_comm] at hle
  have h0 : ∫ z, phi (Q 0 z) ∂μ = phi ((PartialArray.empty n).potential param) := by
    rw [show (fun z ↦ phi (Q 0 z)) = fun _ ↦ phi ((PartialArray.empty n).potential param) from rfl,
      integral_const, smul_eq_mul]; simp [μ]
  have hsum_int := integral_finsetSum (μ := μ) (Finset.range N)
    fun t _ ↦ (hphi_int t).sub (hphi_int (t + 1))
  simp only [Pi.sub_apply] at hsum_int
  simp_rw [show ∀ z, ∑ t ∈ Finset.range N, (phi (Q t z) - phi (Q (t + 1) z)) =
      phi (Q 0 z) - phi (Q N z) from fun z ↦ by
    simpa using Finset.sum_range_sub' (fun t ↦ phi (Q t z)) N] at hsum_int
  rw [← h0, ← integral_sub (hphi_int 0) (hphi_int N), hsum_int, Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ (integral_mono ((hphi_int t).sub (hphi_int (t + 1)))
    (integrable_phi_decrement S hparam.le t) fun z ↦ le_max_left _ _).trans (hstep_int t)

/-- Exponential finite-horizon lower-tail bound on the completion time. -/
theorem tail_completionTime_le (S : Strategy n) {param : ℝ} (hparam : 0 < param) {N : ℕ}
    (_hN : 1 ≤ N) {θ : ℝ} (hθ : 0 < θ) :
    (S.ν.prod sampleLaw).real {z | completionTime S z ≤ (N : ℕ∞)} ≤
      Real.exp (-θ * phi ((PartialArray.empty n).potential param) +
        (2 * (N : ℝ) / param) * (Real.exp θ - 1)) := by
  let μ := S.ν.prod sampleLaw; let Q := potentialProc S param
  let Z : ℕ → S.Υ × (ℕ → ℝ) → ℝ := fun t z ↦ max (phi (Q t z) - phi (Q (t + 1) z)) 0
  let P : ℕ → S.Υ × (ℕ → ℝ) → ℝ := fun k z ↦ Real.exp (θ * ∑ t ∈ Finset.range k, Z t z)
  have hZb : ∀ t z, 0 ≤ Z t z ∧ Z t z ≤ 1 := fun t z ↦ ⟨le_max_right _ _,
    (phi_sub_le_one_and_div (potentialProc_nonneg S param t z)
      (potentialProc_nonneg S param (t + 1) z) (potentialProc_sub_le_two S hparam.le t z)).1⟩
  have hZm : ∀ t k : ℕ, t < k → Measurable[(strategyFiltration S.Υ).seq k] (Z t) := fun t k _ ↦
    (((measurable_phiProc S param t).mono ((strategyFiltration S.Υ).mono (by omega)) le_rfl).sub
      ((measurable_phiProc S param (t + 1)).mono
        ((strategyFiltration S.Υ).mono (by omega)) le_rfl)).max measurable_const
  have hPm : ∀ k : ℕ, Measurable[(strategyFiltration S.Υ).seq k] (P k) := fun k ↦
    Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum _ fun t ht ↦ hZm t k (Finset.mem_range.mp ht)))
  have hPi : ∀ k : ℕ, Integrable (P k) μ := fun k ↦ Integrable.of_bound
    ((hPm k).mono ((strategyFiltration S.Υ).le k) le_rfl).aestronglyMeasurable (Real.exp (θ * k))
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun t _ ↦
        (hZb t z).2).trans_eq (by simp)) hθ.le))
  have hexpZi : ∀ k : ℕ, Integrable (fun z ↦ Real.exp (θ * Z k z)) μ := fun k ↦
    Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul
      ((hZm k (k + 1) (lt_add_one k)).mono ((strategyFiltration S.Υ).le (k + 1))
        le_rfl))).aestronglyMeasurable (Real.exp θ) (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith [(hZb k z).2, hθ.le]))
  have hexp_lin : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → Real.exp (θ * u) ≤ 1 + (Real.exp θ - 1) * u :=
    fun hu0 hu1 ↦ by
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ) (sub_nonneg.mpr hu1) hu0
        (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
      rw [mul_comm θ _]; linarith
  have hP_bound : ∀ k : ℕ,
      ∫ z, P k z ∂μ ≤ Real.exp ((2 * (k : ℝ) / param) * (Real.exp θ - 1)) := fun k ↦ by
    induction k with
    | zero =>
      rw [show P 0 = fun _ ↦ 1 from funext fun _ ↦ by simp [P], integral_const, smul_eq_mul]
      simp [μ]
    | succ k ih =>
      have hP_succ : P (k + 1) = P k * fun z ↦ Real.exp (θ * Z k z) := by
        ext z; simp only [P, Pi.mul_apply, Finset.sum_range_succ, mul_add, Real.exp_add]
      have hZi : Integrable (Z k) μ := integrable_phi_decrement S hparam.le k
      have hprod_le : μ[P (k + 1) | (strategyFiltration S.Υ).seq k] ≤ᵐ[μ]
          fun z ↦ Real.exp ((2 / param) * (Real.exp θ - 1)) * P k z := by
        filter_upwards [hP_succ ▸ condExp_mul_of_stronglyMeasurable_left (hPm k).stronglyMeasurable
            (hP_succ ▸ hPi (k + 1)) (hexpZi k),
          condExp_mono (m := (strategyFiltration S.Υ).seq k) (hexpZi k)
            ((integrable_const 1).add (hZi.const_mul _))
            (Eventually.of_forall fun z ↦ hexp_lin (hZb k z).1 (hZb k z).2),
          condExp_add (integrable_const (1 : ℝ)) (hZi.const_mul (Real.exp θ - 1))
            ((strategyFiltration S.Υ).seq k),
          condExp_smul (μ := μ) (Real.exp θ - 1) (Z k) ((strategyFiltration S.Υ).seq k),
          condExp_phi_decrement_le S hparam k] with z hz1 hz_m hza hz2 h3
        have h3' : μ[Z k | (strategyFiltration S.Υ).seq k] z ≤ 2 / param := h3.trans (by
          by_cases hmem : (k : ℕ∞) < completionTime S z
          · rw [Set.indicator_of_mem hmem]
          · rw [Set.indicator_of_notMem hmem]; exact div_nonneg (by norm_num) hparam.le)
        have hadd_eq : μ[fun z' ↦ 1 + (Real.exp θ - 1) * Z k z' | (strategyFiltration S.Υ).seq k]
            z = 1 + (Real.exp θ - 1) * μ[Z k | (strategyFiltration S.Υ).seq k] z := by
          refine hza.trans ?_
          rw [Pi.add_apply, condExp_const ((strategyFiltration S.Υ).le k) 1]
          exact congrArg (1 + ·) hz2
        have hce_z : μ[fun z' ↦ Real.exp (θ * Z k z') | (strategyFiltration S.Υ).seq k] z ≤
            Real.exp ((2 / param) * (Real.exp θ - 1)) := by
          linarith [hz_m.trans_eq hadd_eq,
            mul_le_mul_of_nonneg_left h3' (sub_nonneg.mpr (Real.one_le_exp hθ.le)),
            Real.add_one_le_exp ((2 / param) * (Real.exp θ - 1))]
        rw [hz1, Pi.mul_apply, mul_comm (P k z)]
        exact mul_le_mul_of_nonneg_right hce_z (Real.exp_pos _).le
      have hstep_k : ∫ z, P (k + 1) z ∂μ ≤
          Real.exp ((2 / param) * (Real.exp θ - 1)) * ∫ z, P k z ∂μ := by
        rw [← integral_condExp ((strategyFiltration S.Υ).le k), ← integral_const_mul]
        exact integral_mono_ae integrable_condExp ((hPi k).const_mul _) hprod_le
      exact (hstep_k.trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)).trans_eq (by
        rw [← Real.exp_add]; congr 1; push_cast; ring)
  let E : Set (S.Υ × (ℕ → ℝ)) := {z | completionTime S z ≤ (N : ℕ∞)}
  have hE_meas : MeasurableSet E :=
    (strategyFiltration S.Υ).le N _ (isStoppingTime_completionTime S N)
  have hc_pos : 0 < Real.exp (θ * phi ((PartialArray.empty n).potential param)) := Real.exp_pos _
  have hmarkov :
      Real.exp (θ * phi ((PartialArray.empty n).potential param)) * μ.real E ≤ ∫ z, P N z ∂μ := by
    rw [← mul_comm (μ.real E), ← smul_eq_mul, ← integral_indicator_const _ hE_meas]
    refine integral_mono ((integrable_const _).indicator hE_meas) (hPi N) fun z ↦ ?_
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ.le)
      have hQN : Q N z = 0 := potentialProc_eq_zero_of_completionTime_le param hz
      rw [show phi ((PartialArray.empty n).potential param) = phi (Q 0 z) - phi (Q N z) by
        rw [hQN, phi_zero, sub_zero]; rfl,
        show phi (Q 0 z) - phi (Q N z) = ∑ t ∈ Finset.range N, (phi (Q t z) - phi (Q (t + 1) z))
          from by simpa using (Finset.sum_range_sub' (fun t ↦ phi (Q t z)) N).symm]
      exact Finset.sum_le_sum fun t _ ↦ le_max_left _ _
    · rw [Set.indicator_of_notMem hz]; exact (Real.exp_pos _).le
  exact ((mul_le_mul_of_nonneg_left (hmarkov.trans (hP_bound N)) (inv_nonneg.mpr hc_pos.le)).trans'
    (by rw [inv_mul_cancel_left₀ hc_pos.ne'])).trans_eq
    (by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring)

end PhiProgress

/-! ### Expectation and High-Probability Lower Bounds -/

section LowerBounds

variable {n : ℕ}

private lemma lintegral_completionTime_eq_tsum (S : Strategy n) :
    expectedTime S = ∑' t : ℕ, (S.ν.prod sampleLaw) {z | (t : ℕ∞) < completionTime S z} := by
  have hms : ∀ t : ℕ, MeasurableSet {z : S.Υ × (ℕ → ℝ) | (t : ℕ∞) < completionTime S z} :=
    fun t ↦ by
      rw [show {z : S.Υ × (ℕ → ℝ) | (t : ℕ∞) < completionTime S z} =
          {z : S.Υ × (ℕ → ℝ) | completionTime S z ≤ (t : ℕ∞)}ᶜ by ext z; simp]
      exact ((strategyFiltration S.Υ).le t _ (isStoppingTime_completionTime S t)).compl
  have hpoint : ∀ z : S.Υ × (ℕ → ℝ), (completionTime S z : ℝ≥0∞) = ∑' t : ℕ,
      {z' : S.Υ × (ℕ → ℝ) | (t : ℕ∞) < completionTime S z'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
    intro z; cases hτ : completionTime S z with
    | top =>
      simp_rw [show ∀ t : ℕ, {z' : S.Υ × (ℕ → ℝ) | (t : ℕ∞) < completionTime S z'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) z = 1 from fun t ↦ Set.indicator_of_mem (by simp [hτ]) _]
      rw [ENat.toENNReal_top, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
    | coe m =>
      rw [show (fun t : ℕ ↦ {z' : S.Υ × (ℕ → ℝ) | (t : ℕ∞) < completionTime S z'}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) z) = fun t : ℕ ↦ if t < m then (1 : ℝ≥0∞) else 0 from
          funext fun t ↦ by by_cases htm : t < m <;>
            simp [Set.indicator, hτ, htm],
        tsum_eq_sum (s := Finset.range m) fun t ht ↦ ite_eq_right (by simpa using ht)]
      rw [Finset.sum_congr rfl fun t ht ↦ ite_eq_left (Finset.mem_range.mp ht)]; simp
  rw [expectedTime_def, lintegral_congr hpoint, lintegral_tsum fun t ↦
    (measurable_const.indicator (hms t)).aemeasurable]
  exact tsum_congr fun t ↦ by rw [lintegral_indicator (hms t), setLIntegral_one]

/-- Parameterized expectation lower bound for every strategy. -/
theorem lower_bound_of_param (hn : 0 < n) {param : ℝ} (hparam0 : 0 < param)
    (hparam1 : param < (n : ℝ) + 1) (S : Strategy n) :
    ENNReal.ofReal ((param / 2) * Real.log (1 + ((n : ℝ) + 1 - param) / 2)) ≤
      expectedTime S := by
  by_cases htop : expectedTime S = ⊤; · rw [htop]; exact le_top
  let μ := S.ν.prod sampleLaw
  have hae_fin : ∀ᵐ z ∂μ, completionTime S z < ⊤ := by
    filter_upwards [ae_lt_top (measurable_completionTime S)
      (by simpa [expectedTime_def] using htop)] with z hz; exact ENat.toENNReal_lt_top.mp hz
  have htend_phi : Tendsto (fun N : ℕ ↦ ∫ z, phi (potentialProc S param N z) ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (S.Υ × (ℕ → ℝ)) ℝ]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ phi ((n : ℝ) + 1))
      (fun N ↦ (measurable_phi.comp (measurable_potentialProc S param N)).aestronglyMeasurable)
      (integrable_const _) (fun N ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (phi_nonneg (potentialProc_nonneg S param N z))]
        exact phi_mono (potentialProc_nonneg S param N z)
          (potentialProc_le_add_one S hparam0.le N z))
      (by filter_upwards [hae_fin] with z hz
          lift completionTime S z to ℕ using hz.ne with k hk
          exact tendsto_atTop_of_eventually_const (i₀ := k) fun N hN ↦ by
            rw [potentialProc_eq_zero_of_completionTime_le param
              (by rw [← hk, ENat.natCast_le_natCast]; exact hN), phi_zero])
  have hsum_le : ∀ N : ℕ, ∑ t ∈ Finset.range N, μ.real {z | (t : ℕ∞) < completionTime S z} ≤
      (expectedTime S).toReal := fun N ↦ by
    have hto := ENNReal.toReal_mono htop (show
        ∑ t ∈ Finset.range N, μ {z | (t : ℕ∞) < completionTime S z} ≤ expectedTime S by
      rw [lintegral_completionTime_eq_tsum S]; exact sum_le_tsum (Finset.range N))
    rwa [ENNReal.toReal_sum fun t _ ↦ measure_ne_top μ _] at hto
  have hlim_le :
      phi ((PartialArray.empty n).potential param) ≤ (2 / param) * (expectedTime S).toReal := by
    simpa only [sub_zero] using le_of_tendsto (tendsto_const_nhds.sub htend_phi)
      (eventually_atTop.mpr ⟨1, fun N hN ↦ (expectation_phi_sub_le S hparam0 hN).trans
        (mul_le_mul_of_nonneg_left (hsum_le N) (div_nonneg (by norm_num) hparam0.le))⟩)
  rw [PartialArray.potential_empty hn hparam0 hparam1, phi_def] at hlim_le
  exact (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hlim_le
    (by positivity)).trans_eq (by field_simp [hparam0.ne']))).trans_eq (ENNReal.ofReal_toReal htop)

/-- Supremum version of the parameterized lower bound on expected completion time. -/
theorem sup_lower_bound_le_expectedTime (hn : 0 < n) (S : Strategy n) :
    ⨆ param : {x : ℝ // x ∈ Ioo (0 : ℝ) ((n : ℝ) + 1)},
        ENNReal.ofReal ((param.1 / 2) * Real.log (1 + ((n : ℝ) + 1 - param.1) / 2)) ≤
      expectedTime S := iSup_le fun param ↦ lower_bound_of_param hn param.2.1 param.2.2 S

/-- Optimal parameter `n + 1 - n / log n` for `n ≥ 3` (and `1` for `n < 3`). -/
noncomputable def optLowerParam (n : ℕ) : ℝ :=
  if 3 ≤ n then (n : ℝ) + 1 - (n : ℝ) / Real.log n else 1

/-- Explicit real-valued lower bound function on expected completion time. -/
noncomputable def lowerBoundFun (n : ℕ) : ℝ :=
  if 1 ≤ n then
    (optLowerParam n / 2) * Real.log (1 + ((n : ℝ) + 1 - optLowerParam n) / 2)
  else 0

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) :=
  (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hn))

private lemma optLowerParam_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    optLowerParam n = (n : ℝ) + 1 - (n : ℝ) / Real.log n := by rw [optLowerParam]; split_ifs; rfl

private lemma lowerBoundFun_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    lowerBoundFun n =
      (optLowerParam n / 2) * Real.log (1 + ((n : ℝ) + 1 - optLowerParam n) / 2) := by
  rw [lowerBoundFun]; split_ifs; rfl

/-- Every strategy on an array of length `n ≥ 1` has expected completion time at least
`lowerBoundFun n`. -/
theorem lowerBoundFun_le_expectedTime {n : ℕ} (hn : 1 ≤ n) (S : Strategy n) :
    ENNReal.ofReal (lowerBoundFun n) ≤ expectedTime S := by
  have hm : optLowerParam n ∈ Ioo (0 : ℝ) ((n : ℝ) + 1) := by
    rw [optLowerParam]; split_ifs with h3
    · have hlog := one_lt_log_of_three_le h3; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hdiv_pos : 0 < (n : ℝ) / Real.log n := div_pos hn_pos (by linarith)
      have hdiv_lt : (n : ℝ) / Real.log n < (n : ℝ) :=
        (div_lt_iff₀ (by linarith)).mpr (lt_mul_of_one_lt_right hn_pos hlog)
      exact ⟨by linarith, by linarith⟩
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact ⟨one_pos, by linarith⟩
  rw [lowerBoundFun_of_one_le hn]; exact lower_bound_of_param hn hm.1 hm.2 S

private lemma tendsto_log_nat_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_one_add_div_log_atTop :
    Tendsto (fun n : ℕ ↦
        Real.log (1 + (n : ℝ) / (2 * Real.log (n : ℝ))) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hloglog :
      Tendsto (fun n : ℕ ↦ Real.log (2 * Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ ↦
        Real.log 2 / Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_log_nat_atTop).add
        (h1.comp tendsto_log_nat_atTop)
    refine hsum.congr' (eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [one_lt_log_of_three_le hn]
    dsimp only; rw [Real.log_mul two_ne_zero hlog_pos.ne', add_div]
  have h_upper : Tendsto (fun n : ℕ ↦ 1 + Real.log 2 / Real.log (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_log_nat_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hloglog) h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [one_lt_log_of_three_le hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hle := Real.log_le_log (div_pos hn_pos (mul_pos two_pos hlog_pos))
      (by linarith : (n : ℝ) / (2 * Real.log (n : ℝ)) ≤ 1 + (n : ℝ) / (2 * Real.log (n : ℝ)))
    rw [Real.log_div hn_pos.ne' (mul_pos two_pos hlog_pos).ne'] at hle
    simpa [sub_div, hlog_pos.ne'] using div_le_div_of_nonneg_right hle hlog_pos.le
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hle2 := Real.log_le_log (by positivity) (show 1 + (n : ℝ) / (2 * Real.log (n : ℝ)) ≤
        2 * (n : ℝ) by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 3) hn
      linarith [div_le_self hn_pos.le (by linarith : 1 ≤ 2 * Real.log (n : ℝ))])
    rw [Real.log_mul two_ne_zero hn_pos.ne'] at hle2
    simpa [add_div, add_comm, (by linarith : Real.log (n : ℝ) ≠ 0)] using
      div_le_div_of_nonneg_right hle2 (by linarith : 0 ≤ Real.log (n : ℝ))

/-- Asymptotic normalization of `lowerBoundFun`: `lowerBoundFun n / (n * log n) → 1 / 2`. -/
theorem tendsto_lowerBoundFun_div :
    Tendsto (fun n : ℕ ↦ lowerBoundFun n / ((n : ℝ) * Real.log (n : ℝ))) atTop (𝓝 (1 / 2)) := by
  have hparam_div :
      Tendsto (fun n : ℕ ↦ optLowerParam n / (2 * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + 1 / (n : ℝ) - 1 / Real.log (n : ℝ)) / 2)
        atTop (𝓝 ((1 + 0 - 0) / 2)) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_nat_atTop)).div_const 2
    norm_num at hlim; refine hlim.congr' (eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [one_lt_log_of_three_le hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    dsimp only; rw [optLowerParam_of_three_le hn]; field_simp [hn_pos.ne', hlog_pos.ne']
  have hprod : Tendsto (fun n : ℕ ↦
      (optLowerParam n / (2 * (n : ℝ))) *
        (Real.log (1 + (n : ℝ) / (2 * Real.log (n : ℝ))) / Real.log (n : ℝ)))
      atTop (𝓝 (1 / 2)) := by
    simpa using hparam_div.mul tendsto_log_one_add_div_log_atTop
  refine hprod.congr' (eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_)
  dsimp only
  rw [lowerBoundFun_of_one_le (le_trans (by norm_num) hn), optLowerParam_of_three_le hn,
    show (n : ℝ) + 1 - ((n : ℝ) + 1 - (n : ℝ) / Real.log (n : ℝ)) =
      (n : ℝ) / Real.log (n : ℝ) by ring]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [one_lt_log_of_three_le hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  field_simp [hn_pos.ne', hlog_pos.ne']

/-- Asymptotic expectation lower bound: for every `ε > 0`, eventually every strategy satisfies
`T_S(n) ≥ (1 / 2 - ε) n log n`, and `lowerBoundFun n = (1 / 2) n log n + o(n log n)`. -/
theorem lower_bound_asymptotic :
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ S : Strategy n,
      ENNReal.ofReal ((1 / 2 - ε) * (n : ℝ) * Real.log n) ≤ expectedTime S) ∧
    (∃ err : ℕ → ℝ, (err =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n) ∧
      ∀ n ≥ 1, ∀ S : Strategy n,
        ENNReal.ofReal ((1 / 2 : ℝ) * (n : ℝ) * Real.log n + err n) ≤ expectedTime S) := by
  refine ⟨fun ε hε ↦ ?_, fun n ↦ lowerBoundFun n - (1 / 2 : ℝ) * (n : ℝ) * Real.log n, ?_,
    fun n hn S ↦ ?_⟩
  · filter_upwards [tendsto_lowerBoundFun_div.eventually
      (Ici_mem_nhds (by linarith : 1 / 2 - ε < 1 / 2)), eventually_ge_atTop 3] with n hle hn S
    have hle' := (le_div_iff₀ (mul_pos (by positivity)
      (by linarith [one_lt_log_of_three_le hn]))).mp hle
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
      (lowerBoundFun_le_expectedTime (le_trans (by norm_num) hn) S)
  · refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn hzero
      exact absurd hzero (mul_pos (by positivity) (by linarith [one_lt_log_of_three_le hn])).ne'
    · refine (by simpa using tendsto_lowerBoundFun_div.sub (tendsto_const_nhds (x := (1 / 2 : ℝ))) :
        Tendsto (fun n : ℕ ↦ lowerBoundFun n / ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2)
          atTop (𝓝 0)).congr' (eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_)
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hl0 : Real.log (n : ℝ) ≠ 0 := by linarith [one_lt_log_of_three_le hn]
      dsimp only; field_simp [hn0, hl0]
  · rw [show (1 / 2 : ℝ) * (n : ℝ) * Real.log n +
        (lowerBoundFun n - (1 / 2 : ℝ) * (n : ℝ) * Real.log n) = lowerBoundFun n by ring]
    exact lowerBoundFun_le_expectedTime hn S

private lemma neg_log_one_sub_two_mul_gt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    2 * ε ^ 2 < -Real.log (1 - 2 * ε) - 2 * ε := by
  let g : ℝ → ℝ := fun x ↦ -Real.log (1 - 2 * x) - 2 * x - 2 * x ^ 2
  have hcont : ContinuousOn g (Icc 0 ε) :=
    (((ContinuousOn.log (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun x hx ↦ by change 1 - 2 * x ≠ 0; linarith [hx.1, hx.2, hε1]).neg).sub
      (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have hderiv : ∀ x ∈ Ioo 0 ε, HasDerivAt g (8 * x ^ 2 / (1 - 2 * x)) x := fun x hx ↦ by
    have h1x : 1 - 2 * x ≠ 0 := by linarith [hx.2, hε1]
    have h1x' : 1 - x * 2 ≠ 0 := fun h ↦ h1x (by linarith)
    have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2) using 1 <;>
        [ext t; norm_num]; simp
    have hd_rest : HasDerivAt (fun t : ℝ ↦ 2 * t + 2 * t ^ 2) (2 + 4 * x) x := by
      convert (by simpa using (hasDerivAt_id x).const_mul 2 :
          HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x).add
        (by convert (hasDerivAt_pow 2 x).const_mul 2 using 1; ring :
          HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x) using 1
    convert ((hd_lin.log h1x).neg).sub hd_rest using 1
    · ext t; simp [g]; ring
    · field_simp [h1x, h1x']; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hε0 hcont hderiv
  rw [show g 0 = 0 by simp [g], sub_zero, sub_zero] at hslope
  have hge : 0 < g ε := by
    rw [← (eq_div_iff hε0.ne').mp hslope]
    exact mul_pos (div_pos (mul_pos (by norm_num) (sq_pos_of_pos hc.1)) (by linarith [hc.2, hε1]))
      hε0
  dsimp only [g] at hge; linarith

/-- High-probability lower bound: for every `ε ∈ (0, 1/2)`, for all sufficiently large `n` and
every strategy `S`, `P(τ_S ≤ (1/2 - ε) n log n) ≤ n ^ (-2 ε^2)`. -/
theorem hp_lower_bound {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Strategy n,
      (S.ν.prod sampleLaw).real
          {z | (completionTime S z : ℝ≥0∞) ≤
            ENNReal.ofReal ((1 / 2 - ε) * (n : ℝ) * Real.log n)} ≤
        (n : ℝ) ^ (-2 * ε ^ 2) := by
  have hε0 : 0 < ε := hε.1; have hε1 : ε < 1 / 2 := hε.2; have h12 : 0 < 1 - 2 * ε := by linarith
  let θ : ℝ := -Real.log (1 - 2 * ε)
  have hθ : 0 < θ := neg_pos.mpr (Real.log_neg h12 (by linarith))
  have hexp_sub : Real.exp θ - 1 = 2 * ε / (1 - 2 * ε) := by
    dsimp only [θ]; rw [Real.exp_neg, Real.exp_log h12]; field_simp [h12.ne']; ring
  have hparam_div_n :
      Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1 - (n : ℝ) / Real.log (n : ℝ))) atTop (𝓝 1) := by
    have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ) - 1 / Real.log (n : ℝ)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_nat_atTop)
    refine (hden.inv₀ one_ne_zero).congr' (eventually_ge_atTop 3 |>.mono fun n hn ↦ ?_) |>.trans
      (by rw [inv_one])
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [one_lt_log_of_three_le hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    field_simp [hn_pos.ne', hlog_pos.ne']
  have hev_gap := (((tendsto_const_nhds (x := -θ)).mul tendsto_log_one_add_div_log_atTop).add
    ((tendsto_const_nhds (x := 2 * ε)).mul hparam_div_n)).eventually (Iic_mem_nhds (by
      simpa [θ] using show -(-Real.log (1 - 2 * ε)) + 2 * ε < -2 * ε ^ 2 by
        linarith [neg_log_one_sub_two_mul_gt hε0 hε1]))
  have hev_N : ∀ᶠ n : ℕ in atTop, 1 ≤ ((1 / 2 - ε) * (n : ℝ) * Real.log (n : ℝ)) :=
    ((Tendsto.const_mul_atTop (by linarith : 0 < 1 / 2 - ε)
      (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_log_nat_atTop)).eventually
        (eventually_ge_atTop 1)).mono fun n hn ↦ by linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hev_gap.and (hev_N.and (eventually_ge_atTop 3)))
  refine ⟨n₀, fun n hn S ↦ ?_⟩; rcases hn₀ n hn with ⟨hgap_n, hN_real, hn3⟩
  let N : ℕ := Nat.floor ((1 / 2 - ε) * (n : ℝ) * Real.log n)
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hN_real)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let param : ℝ := (n : ℝ) + 1 - (n : ℝ) / Real.log n
  have hparam0 : 0 < param := by
    have := (div_lt_iff₀ (by linarith)).mpr (lt_mul_of_one_lt_right hn_pos hlog_gt1)
    dsimp only [param]; linarith
  have hparam1 : param < (n : ℝ) + 1 := by
    dsimp only [param]; linarith [div_pos hn_pos (by linarith : 0 < Real.log (n : ℝ))]
  have hsub_event :
      {z : S.Υ × (ℕ → ℝ) | (completionTime S z : ℝ≥0∞) ≤
        ENNReal.ofReal ((1 / 2 - ε) * (n : ℝ) * Real.log n)} ⊆
      {z : S.Υ × (ℕ → ℝ) | completionTime S z ≤ (N : ℕ∞)} := fun z hz ↦ by
    simp only [mem_ofPred_eq] at hz ⊢
    lift completionTime S z to ℕ using
      (ENat.toENNReal_lt_top.mp (lt_of_le_of_lt hz ENNReal.ofReal_lt_top)).ne with k hk
    rw [ENat.natCast_le_natCast]; refine Nat.le_floor ?_
    have hk_le : (k : ℝ≥0∞) ≤ ENNReal.ofReal ((1 / 2 - ε) * (n : ℝ) * Real.log n) := by
      simpa only [← hk, ENat.toENNReal_coe] using hz
    rw [← ENNReal.ofReal_natCast k] at hk_le
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ (1 / 2 - ε) * (n : ℝ) * Real.log n)).mp
      hk_le
  have hpot_empty : (PartialArray.empty n).potential param = (n : ℝ) / Real.log n := by
    rw [PartialArray.potential_empty (by omega) hparam0 hparam1]; dsimp only [param]; ring
  have h2N_le : (2 * (N : ℝ) / param) * (Real.exp θ - 1) ≤ (2 * ε * (n / param)) * Real.log n := by
    rw [hexp_sub]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num)) hparam0.le)
      (div_nonneg (by positivity) h12.le)).trans_eq (by field_simp [h12.ne', hparam0.ne'])
  have hexp_bound : -θ * phi ((PartialArray.empty n).potential param) +
      (2 * (N : ℝ) / param) * (Real.exp θ - 1) ≤ -2 * ε ^ 2 * Real.log n := by
    rw [hpot_empty, phi_def, show (n : ℝ) / Real.log n / 2 = (n : ℝ) / (2 * Real.log n) by ring]
    have hmul_eq : (-θ * (Real.log (1 + (n : ℝ) / (2 * Real.log (n : ℝ))) / Real.log n) +
        2 * ε * (n / param)) * Real.log n =
      -θ * Real.log (1 + (n : ℝ) / (2 * Real.log n)) + (2 * ε * (n / param)) * Real.log n := by
      field_simp [(by linarith : Real.log (n : ℝ) ≠ 0)]
    have hgap' : (-θ * (Real.log (1 + (n : ℝ) / (2 * Real.log (n : ℝ))) / Real.log (n : ℝ)) +
        2 * ε * (n / param)) * Real.log (n : ℝ) ≤ (-2 * ε ^ 2) * Real.log (n : ℝ) := by
      dsimp only [param]
      exact (mul_le_mul_of_nonneg_right hgap_n (zero_le_one.trans hlog_gt1.le)).trans_eq (by ring)
    linarith [h2N_le, hmul_eq, hgap']
  exact ((measureReal_mono hsub_event).trans ((tail_completionTime_le S hparam0 hN1 hθ).trans
    (Real.exp_le_exp.mpr hexp_bound))).trans_eq
    (by rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n)])

end LowerBounds

end Papers.arxiv_2606_32015
