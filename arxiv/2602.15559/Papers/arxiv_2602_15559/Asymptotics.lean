module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Saco, "Fixed-Horizon
   Self-Normalized Inference for Adaptive Experiments via Martingale AIPW/DML with Logged
   Propensities", arXiv:2602.15559 (v1), https://arxiv.org/abs/2602.15559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.HallHeyde
public import Papers.arxiv_2602_15559.Feasibility
public import Papers.arxiv_2602_15559.Variance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Non-Studentized CLT, Variance Consistency, and Oracle Equivalence

This module formalizes Appendix C (`app:additional_results`) of Gabriel Saco, *Fixed-Horizon
Self-Normalized Inference for Adaptive Experiments via Martingale AIPW/DML with Logged
Propensities* (`arXiv:2602.15559v1`), under standard Lean axioms:

1. **Unconditional non-studentized CLT and variance consistency** (`cor:nonstudentized`,
   `ass:stab`): without assuming filtration nesting or conditional stabilization, deterministic
   variance stabilization `V_𝒯^2 / |𝒯_n| →^P V > 0` combined with quadratic-variation ratio
   consistency (`Q_𝒯 / V_𝒯^2 →^P 1`) and uniform `L⁴` bounds directly satisfies Hall–Heyde's
   optional-quadratic-variation martingale CLT
   (`ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_optQuadVar`), yielding
   both `√|𝒯_n| (θ̂_n - θ_{0,n}) ⇒ N(0, V)` and `V̂_n →^P V` (and hence the studentized limit
   `√|𝒯_n| (θ̂_n - θ_{0,n}) / √V̂_n ⇒ N(0, 1)`).
2. **Oracle equivalence** (`thm:oracle_equivalence`, `ass:l2`): `drScore_sub_oracle_eq`,
   conditional orthogonality and conditional variance of `φ̂_t - φ_t(m^\star)` given `𝒢_t` and
   `ℱ_{t-1}`, the `(2 ε^2)⁻¹` `L²` upper bound, and `√|𝒯_n| (θ̂_n - θ̂_n^\star) →^P 0` under
   average `L²` nuisance consistency. Once `m^\star` is fixed, SUTVA (`IsSUTVA`), exogeneity
   (`IsExogenousPropensity`), sequential randomization (`IsSeqRandomized`), outcome measurability,
   and outcome moments beyond `oracleReg X Ypot P a (X_t ·) ∈ L²` cancel algebraically from the
   difference score `φ_t(m_{t-1}) - φ_t(m^\star)`.

## Main declarations

* `Papers.«arxiv-2602.15559».tendstoInProbability_ateEst_sub_targetATE`: consistency `θ̂_n →^P θ_0`
  whenever `|𝒯_n| → ∞` (`rem:no_rates`).
* `Papers.«arxiv-2602.15559».tendstoInDistribution_sqrt_card_mul_ateEst_sub`: non-studentized
  Gaussian CLT and variance consistency `V̂_n →^P V` (`cor:nonstudentized`).
* `Papers.«arxiv-2602.15559».tendstoInDistribution_studentized_of_isVarStabilized`: studentized
  `N(0, 1)` limit under `IsVarStabilized`.
* `Papers.«arxiv-2602.15559».drScore_sub_oracle_eq`: algebraic oracle-difference identity.
* `Papers.«arxiv-2602.15559».memLp_two_drScore_sub_oracle`,
  `Papers.«arxiv-2602.15559».condExp_drScore_sub_oracle_preTreatSigma_ae_eq_zero`: `L²`
  membership, martingale difference property, conditional variance, and `L²` bound.
* `Papers.«arxiv-2602.15559».tendstoInProbability_sqrt_card_mul_ateEst_sub_oracle`: oracle
  equivalence `√|𝒯_n| (θ̂_n - θ̂_n^\star) →^P 0` (`thm:oracle_equivalence`).

## Source correspondence

Formalizes `manuscript3.tex` (`arXiv:2602.15559v1`):
* `\label{rem:no_rates}` (`manuscript3.tex:821-822`):
  `tendstoInProbability_ateEst_sub_targetATE`.
* `\label{ass:stab}`, `\label{cor:nonstudentized}` (`manuscript3.tex:1305-1325`):
  `tendstoInDistribution_sqrt_card_mul_ateEst_sub`,
  `tendstoInDistribution_studentized_of_isVarStabilized`.
* `\label{ass:l2}`, `\label{thm:oracle_equivalence}` (`manuscript3.tex:1331-1402`):
  `drScore_sub_oracle_eq`, `memLp_two_drScore_sub_oracle`,
  `condExp_drScore_sub_oracle_preTreatSigma_ae_eq_zero`,
  `tendstoInProbability_sqrt_card_mul_ateEst_sub_oracle`.

## Formalization notes

None for the statements of `cor:nonstudentized` and `thm:oracle_equivalence`. Unlike the paper's
proof of `cor:nonstudentized` (`manuscript3.tex:1313-1325`), which appeals to the nested/stabilized
studentized CLT `thm:studentized`, we prove `cor:nonstudentized` unconditionally without nesting
or conditional stabilization via `HallHeyde`'s optional-quadratic-variation CLT.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_15559

/-! ### Internal Helpers -/

section Helpers

private lemma sum_range_ite_succ_mem {Tn : Finset ℕ} {h : ℕ} (hDet : Tn ⊆ Finset.Icc 1 h)
    (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range h, (if j + 1 ∈ Tn then f (j + 1) else 0) = ∑ t ∈ Tn, f t := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ j + 1) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ hij ↦ by omega) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp (hDet ht)
  exact ⟨t - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    by rwa [Nat.sub_add_cancel ht1]⟩, by omega⟩

private lemma fold_max_zero_nonneg (s : Finset ℕ) (f : ℕ → ℝ) : 0 ≤ s.fold max (0 : ℝ) f := by
  classical induction s using Finset.induction with
  | empty => simp | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private lemma fold_max_zero_le (s : Finset ℕ) {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ j ∈ s, f j ≤ c) : s.fold max (0 : ℝ) f ≤ c := by
  classical induction s using Finset.induction with
  | empty => simpa using hc | insert a t _ ih =>
    rw [Finset.fold_insert_idem]; refine max_le (hf a (Finset.mem_insert_self a t)) ?_
    exact ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)

private lemma rpow_four_fold_max_zero_abs_le_sum (s : Finset ℕ) (f : ℕ → ℝ) :
    (s.fold max (0 : ℝ) (fun j ↦ |f j|)) ^ (4 : ℝ) ≤ ∑ j ∈ s, |f j| ^ (4 : ℝ) := by
  classical induction s using Finset.induction with
  | empty => simp | insert a t hat ih =>
    rw [Finset.fold_insert_idem, Finset.sum_insert hat]
    have ha : 0 ≤ |f a| ^ (4 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have ht : 0 ≤ ∑ j ∈ t, |f j| ^ (4 : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
    rcases le_total |f a| (t.fold max (0 : ℝ) (fun j ↦ |f j|)) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

private lemma fold_max_zero_sq_le_one_add_sum_rpow_four (s : Finset ℕ) (f : ℕ → ℝ) :
    s.fold max (0 : ℝ) (fun j ↦ f j ^ 2) ≤ 1 + ∑ j ∈ s, |f j| ^ (4 : ℝ) := by
  refine fold_max_zero_le s (add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ ↦ by positivity)) fun j hj ↦ ?_
  have h1 : f j ^ 2 ≤ 1 + |f j| ^ (4 : ℝ) := by
    rw [show |f j| ^ (4 : ℝ) = f j ^ 4 by
      norm_cast; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]]
    nlinarith [sq_nonneg (f j ^ 2 - 1)]
  linarith [Finset.single_le_sum (fun r _ ↦ Real.rpow_nonneg (abs_nonneg (f r)) 4) hj]

private lemma stronglyMeasurable_fold_max_zero {Ω : Type*} {m : MeasurableSpace Ω}
    (s : Finset ℕ) {f : ℕ → Ω → ℝ} (hf : ∀ j ∈ s, StronglyMeasurable[m] (f j)) :
    StronglyMeasurable[m] (fun ω ↦ s.fold max (0 : ℝ) (fun j ↦ f j ω)) := by
  classical induction s using Finset.induction with
  | empty => simp [stronglyMeasurable_const] | insert a t _ ih =>
    rw [show (fun ω ↦ (insert a t).fold max (0 : ℝ) (fun j ↦ f j ω)) = fun ω ↦ max (f a ω)
      (t.fold max (0 : ℝ) (fun j ↦ f j ω)) from funext fun _ ↦ Finset.fold_insert_idem]
    exact (hf a (Finset.mem_insert_self a t)).sup (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma to_prob_lt {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsFiniteMeasure (Pn n)]
    {X : (n : ℕ) → Ωs n → ℝ} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Pn n).real {ω | ε ≤ |X n ω - a|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ Pn n {ω | ε < |X n ω - a|}) atTop (𝓝 0) :=
  tendsto_prob_lt_iff_le.mpr fun ε hε ↦
    tendsto_measure_zero_iff_tendsto_measureReal_zero.mpr (h ε hε)

private lemma of_prob_lt {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsFiniteMeasure (Pn n)]
    {X : (n : ℕ) → Ωs n → ℝ} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ Pn n {ω | ε < |X n ω - a|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Pn n).real {ω | ε ≤ |X n ω - a|}) atTop (𝓝 0) :=
  fun ε hε ↦ tendsto_measure_zero_iff_tendsto_measureReal_zero.mp
    (tendsto_prob_lt_iff_le.mp h ε hε)

private lemma tendsto_prob_const_seq {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    {Pn : (n : ℕ) → Measure (Ωs n)} {c : ℕ → ℝ} {a : ℝ} (hc : Tendsto c atTop (𝓝 a)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ Pn n {_ω | ε < |c n - a|}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_const_nhds.congr' ((hc.eventually (Metric.ball_mem_nhds a hε)).mono fun n hn ↦ ?_)
  rw [Real.dist_eq] at hn; dsimp only
  rw [show {_ω : Ωs n | ε < |c n - a|} = ∅ by ext _; simp [not_lt.mpr hn.le], measure_empty]

private lemma integrable_abs_pow_four {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 P) : Integrable (fun ω ↦ |f ω| ^ (4 : ℕ)) P := by
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  exact ((hf.fun_mul hf : MemLp _ 2 P).integrable_sq).congr (.of_forall fun ω ↦ by
    dsimp only; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring)

private lemma memLp_top_ind {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Bool} (hA : Measurable A)
    (b : Bool) (P : Measure Ω) : MemLp ({ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ))) ∞ P :=
  memLp_top_of_bound (measurable_const.indicator
    (hA (measurableSet_singleton b))).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)

private lemma stronglyMeasurable_scored_of_mda {Ωs : ℕ → Type*} {mΩs : ∀ n, MeasurableSpace (Ωs n)}
    {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)} {Pn : (n : ℕ) → Measure (Ωs n)}
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {φn : (n : ℕ) → ℕ → Ωs n → ℝ} {θn : ℕ → ℝ}
    (hDet : IsDeterministicScoredSet Tn hn)
    (hMDS : IsMartingaleDiffArray (zeroPadScored Tn (fun n ↦ centeredScore (φn n) (θn n)))
      ℱn hn Pn) :
    ∀ n, ∀ t ∈ Tn n, StronglyMeasurable (φn n t) := fun n t ht ↦ by
  have hcc := Finset.mem_Icc.mp ((isDeterministicScoredSet_iff ..).mp hDet n ht)
  have hξsm : StronglyMeasurable (centeredScore (φn n) (θn n) t) := by
    rw [show centeredScore (φn n) (θn n) t =
        zeroPadScored Tn (fun n ↦ centeredScore (φn n) (θn n)) n (t - 1) from
      funext fun ω ↦ by simp [zeroPadScored_apply, show t - 1 + 1 = t by omega, ht]]
    exact hMDS.stronglyMeasurable_ambient n (by omega)
  rw [show φn n t = fun ω ↦ centeredScore (φn n) (θn n) t ω + θn n from
    funext fun ω ↦ by simp [centeredScore_apply]]
  exact hξsm.add stronglyMeasurable_const

end Helpers

/-! ### Unconditional Non-Studentized CLT and Variance Consistency (`cor:nonstudentized`) -/

section NonStudentizedCLT

private lemma tendsto_prob_realizedQuadVar_div_card {Ωs : ℕ → Type*}
    {mΩs : ∀ n, MeasurableSpace (Ωs n)} {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {ξn : (n : ℕ) → ℕ → Ωs n → ℝ} {vLow C4 V : ℝ}
    (hDet : IsDeterministicScoredSet Tn hn)
    (hMDS : IsMartingaleDiffArray (zeroPadScored Tn ξn) ℱn hn Pn)
    (hMem4 : ∀ n, ∀ t ∈ Tn n, MemLp (ξn n t) 4 (Pn n))
    (hBdd4 : ∀ n, ∀ t ∈ Tn n, ∫ ω, |ξn n t ω| ^ (4 : ℕ) ∂Pn n ≤ C4)
    (hVG : HasVarGrowth ℱn Pn Tn ξn vLow) (hStab : IsVarStabilized ℱn Pn Tn ξn V) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (Pn n).real {ω | ε ≤
      |realizedQuadVar (Tn n) (ξn n) ω / ((Tn n).card : ℝ) - V|}) atTop (𝓝 0) := by
  obtain ⟨_, hCard, _⟩ := (hasVarGrowth_iff ..).mp hVG
  obtain ⟨hV_pos, hStab_lim⟩ := (isVarStabilized_iff ..).mp hStab
  have hQ_div_V := to_prob_lt
    (tendstoInProbability_realizedQuadVar_div_predQuadVar hDet hMDS hMem4 hBdd4 hVG)
  have hV_div_T := to_prob_lt hStab_lim
  have hprod := tendsto_prob_mul hQ_div_V hV_div_T
  have hnonpos := tendsto_prob_nonpos_of_tendsto_prob_pos hV_pos hV_div_T
  refine of_prob_lt (X := fun n ω ↦ realizedQuadVar (Tn n) (ξn n) ω / ((Tn n).card : ℝ))
    (a := V) fun ε hε ↦ ?_
  have ht : Tendsto (fun n ↦ Pn n {ω | predQuadVar (ℱn n) (Pn n) (Tn n) (ξn n) ω /
      ((Tn n).card : ℝ) ≤ 0} + Pn n {ω | ε < |realizedQuadVar (Tn n) (ξn n) ω /
      predQuadVar (ℱn n) (Pn n) (Tn n) (ξn n) ω * (predQuadVar (ℱn n) (Pn n) (Tn n) (ξn n) ω /
      ((Tn n).card : ℝ)) - 1 * V|}) atTop (𝓝 0) := by
    simpa only [add_zero] using hnonpos.add (hprod ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hCard.eventually (eventually_ge_atTop 1)] with n h1n
  have hc_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr h1n
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
  have hV_ne : predQuadVar (ℱn n) (Pn n) (Tn n) (ξn n) ω ≠ 0 := by
    intro h0; have := (div_pos_iff_of_pos_right hc_pos).mp hnot.1; linarith
  have hid : realizedQuadVar (Tn n) (ξn n) ω / predQuadVar (ℱn n) (Pn n) (Tn n) (ξn n) ω *
      (predQuadVar (ℱn n) (Pn n) (Tn n) (ξn n) ω / ((Tn n).card : ℝ)) - 1 * V =
      realizedQuadVar (Tn n) (ξn n) ω / ((Tn n).card : ℝ) - V := by
    field_simp [hV_ne, hc_pos.ne']
  change ε < |realizedQuadVar (Tn n) (ξn n) ω / ((Tn n).card : ℝ) - V| at hω
  rw [← hid] at hω; exact not_le_of_gt hω hnot.2

private lemma tendsto_prob_ateEst_sub_sq_zero {Ωs : ℕ → Type*}
    {mΩs : ∀ n, MeasurableSpace (Ωs n)} {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {φn : (n : ℕ) → ℕ → Ωs n → ℝ} {θn : ℕ → ℝ} {C : ℝ}
    (hDet : IsDeterministicScoredSet Tn hn) (hCard : Tendsto (fun n ↦ (Tn n).card) atTop atTop)
    (hMDS : IsMartingaleDiffArray (zeroPadScored Tn (fun n ↦ centeredScore (φn n) (θn n)))
      ℱn hn Pn)
    (hMem4 : ∀ n, ∀ t ∈ Tn n, MemLp (centeredScore (φn n) (θn n) t) 4 (Pn n))
    (hBdd4 : ∀ n, ∀ t ∈ Tn n, ∫ ω, |centeredScore (φn n) (θn n) t ω| ^ (4 : ℕ) ∂Pn n ≤ C) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ Pn n {ω | ε < |(ateEst (Tn n) (φn n) ω - θn n) ^ 2 - 0|})
      atTop (𝓝 0) := by
  let ξn (n : ℕ) := centeredScore (φn n) (θn n)
  refine to_prob_lt (X := fun n ω ↦ (ateEst (Tn n) (φn n) ω - θn n) ^ 2) (a := 0) fun ε hε ↦ ?_
  have hrhs : Tendsto (fun n ↦ ((1 + C) / ε) * ((Tn n).card : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 + C) / ε)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hCard))
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hrhs
  refine (hCard.eventually (eventually_ge_atTop 1)).mono fun n h1n ↦ ?_
  have hc_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr h1n
  have hate_eq (ω : Ωs n) : ateEst (Tn n) (φn n) ω - θn n =
      ((Tn n).card : ℝ)⁻¹ * ∑ j ∈ Finset.range (hn n), zeroPadScored Tn ξn n j ω := by
    rw [sum_range_zeroPadScored_eq_scoreSum hDet, scoreSum_apply, ateEst_apply,
      show ∑ t ∈ Tn n, ξn n t ω = (∑ t ∈ Tn n, φn n t ω) - (Tn n).card * θn n by
        simp only [ξn, centeredScore_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]]
    field_simp [hc_pos.ne']
  have hsum_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range (hn n),
      zeroPadScored Tn ξn n j ω) ^ 2) (Pn n) :=
    (Finset.sum_induction (fun j ↦ zeroPadScored Tn ξn n j) (fun g ↦ MemLp g 2 (Pn n))
      (fun _ _ ha hb ↦ ha.add hb) MemLp.zero fun j hj ↦
      hMDS.memLp n (Finset.mem_range.mp hj)).integrable_sq.congr (.of_forall fun ω ↦ by simp)
  have hsq_int : Integrable (fun ω ↦ (ateEst (Tn n) (φn n) ω - θn n) ^ 2) (Pn n) := by
    simpa only [hate_eq, mul_pow] using hsum_int.const_mul (((Tn n).card : ℝ)⁻¹ ^ 2)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hsq_int ε
  have hrow_eq : ∫ ω, (∑ j ∈ Finset.range (hn n), zeroPadScored Tn ξn n j ω) ^ 2 ∂Pn n =
      ∑ j ∈ Finset.range (hn n), ∫ ω, zeroPadScored Tn ξn n j ω ^ 2 ∂Pn n := by
    rw [hMDS.integral_sum_sq_eq n]
    simp_rw [rowPredictableQuadVar_def]
    rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp]
    exact Finset.sum_congr rfl fun j _ ↦ integral_condExp ((ℱn n).le j)
  have hrow_le : ∑ j ∈ Finset.range (hn n), ∫ ω, zeroPadScored Tn ξn n j ω ^ 2 ∂Pn n ≤
      (1 + C) * ((Tn n).card : ℝ) := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq <|
      (sum_range_ite_succ_mem ((isDeterministicScoredSet_iff ..).mp hDet n)
        (fun _ ↦ 1 + C)).trans (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
    by_cases hjT : j + 1 ∈ Tn n
    · simp only [hjT, ↓reduceIte]
      have h4 := integrable_abs_pow_four (hMem4 n (j + 1) hjT)
      have hsq : Integrable (fun ω ↦ zeroPadScored Tn ξn n j ω ^ 2) (Pn n) :=
        ((hMem4 n (j + 1) hjT).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq.congr
          (.of_forall fun ω ↦ by simp [zeroPadScored_apply, hjT, ξn, centeredScore_apply])
      have hle := integral_mono hsq ((integrable_const (1 : ℝ)).add h4) fun ω ↦ by
        simp only [zeroPadScored_apply, hjT, ↓reduceIte, Pi.add_apply, ξn]
        have hpow : |centeredScore (φn n) (θn n) (j + 1) ω| ^ (4 : ℕ) =
            centeredScore (φn n) (θn n) (j + 1) ω ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        rw [hpow]; nlinarith [sq_nonneg (centeredScore (φn n) (θn n) (j + 1) ω ^ 2 - 1)]
      simp only [Pi.add_apply] at hle
      rw [integral_add (integrable_const (1 : ℝ)) h4, integral_const, probReal_univ, one_smul]
        at hle
      linarith [hBdd4 n (j + 1) hjT]
    · simp [hjT]
  have hint_le : ∫ ω, (ateEst (Tn n) (φn n) ω - θn n) ^ 2 ∂Pn n ≤
      (1 + C) * ((Tn n).card : ℝ)⁻¹ := by
    rw [show (fun ω ↦ (ateEst (Tn n) (φn n) ω - θn n) ^ 2) =
        fun ω ↦ ((Tn n).card : ℝ)⁻¹ ^ 2 * (∑ j ∈ Finset.range (hn n),
          zeroPadScored Tn ξn n j ω) ^ 2 by ext ω; rw [hate_eq, mul_pow],
      integral_const_mul, hrow_eq]
    exact (mul_le_mul_of_nonneg_left hrow_le (sq_nonneg _)).trans_eq (by field_simp [hc_pos.ne'])
  have hmeas_eq : (Pn n).real {ω | ε ≤ |(ateEst (Tn n) (φn n) ω - θn n) ^ 2 - 0|} =
      (Pn n).real {ω | ε ≤ (ateEst (Tn n) (φn n) ω - θn n) ^ 2} := by
    congr 1; ext ω; simp [sub_zero]
  rw [hmeas_eq]
  exact ((le_div_iff₀' hε).mpr (hmarkov.trans hint_le)).trans_eq (by ring)

/-- **Consistency of the predictable AIPW/DML estimator** (`rem:no_rates`,
`manuscript3.tex:821-822`): under the standing causal, logging, overlap, predictability, moment,
and nuisance-stability assumptions with `|𝒯_n| → ∞`, `θ̂_n →^P θ_{0,n}` without requiring
nuisance consistency, variance stabilization, or filtration nesting. -/
theorem tendstoInProbability_ateEst_sub_targetATE {Ωs : ℕ → Type*} {𝒳 : Type*}
    [mΩs : ∀ n, MeasurableSpace (Ωs n)] [∀ n, StandardBorelSpace (Ωs n)] [MeasurableSpace 𝒳]
    {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)}
    {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳} {An : (n : ℕ) → ℕ → Ωs n → Bool}
    {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ} {Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ}
    {m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {ε C_nuis M_Y : ℝ}
    (hXn : ∀ n s, Measurable (Xn n s)) (hAn : ∀ n s, Measurable (An n s))
    (hYpotn : ∀ n s a, Measurable (Ypotn n s a)) (hpin : ∀ n s, Measurable (pin n s))
    (hGn : ∀ n s, preTreatSigma (ℱn n) (Xn n) (pin n) s ≤ mΩs n)
    (hDet : IsDeterministicScoredSet Tn hn)
    (hCard : Tendsto (fun n ↦ (Tn n).card) atTop atTop)
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) (Pn n) (Tn n))
    (hIID : ∀ n, IsIIDArrivals (ℱn n) (Xn n) (Ypotn n) (Pn n) (Tn n))
    (hLog : ∀ n, IsLoggingIntegrity (ℱn n) (Xn n) (An n) (pin n) (Pn n) (Tn n))
    (hExog : ∀ n, IsExogenousPropensity (ℱn n) (Xn n) (Ypotn n) (pin n) (Pn n) (hXn n) (Tn n))
    (hSeq : ∀ n, IsSeqRandomized (ℱn n) (Xn n) (An n) (Ypotn n) (pin n) (Pn n) (hGn n) (Tn n))
    (hOverlap : ∀ n, HasOverlap (pin n) (Pn n) (Tn n) ε)
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) (Pn n))
    (hMY_nn : 0 ≤ M_Y) (hMY : ∀ n a, ∫ ω, |Ypotn n 1 a ω| ^ (4 : ℕ) ∂Pn n ≤ M_Y)
    (hPred : ∀ n, IsPredictableNuis (ℱn n) (m0n n) (m1n n) (Tn n))
    (hNuis : HasNuisStability Xn m0n m1n Pn Tn C_nuis)
    (hAdapt : ∀ n, ∀ t ∈ Tn n,
      Measurable[ℱn n t] (Xn n t) ∧ Measurable[ℱn n t] (An n t) ∧
      Measurable[ℱn n t] (Yn n t) ∧ Measurable[ℱn n t] (pin n t)) :
    ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ (Pn n).real {ω | η ≤
      |ateEst (Tn n) (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω -
        targetATE (Ypotn n) (Pn n)|}) atTop (𝓝 0) := by
  intro η hη
  let φn (n : ℕ) := scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)
  let θn (n : ℕ) := targetATE (Ypotn n) (Pn n)
  let ξn (n : ℕ) := centeredScore (φn n) (θn n)
  have hξ_mda : IsMartingaleDiffArray (zeroPadScored Tn ξn) ℱn hn Pn := by
    rw [zeroPadScored_def Tn ξn]
    exact isMartingaleDiffArray_centeredScore hXn hAn hYpotn hpin hGn hDet hSUTVA hIID hLog
      hExog hSeq hOverlap hMom hPred hNuis hAdapt
  obtain ⟨C, _, _, hcent⟩ := uniform_fourth_moment_bound
    (fun n t _ ↦ hAn n t) (fun n t _ ↦ (hpin n t).aestronglyMeasurable) hSUTVA
    (fun n t ht ↦ ((isIIDArrivals_iff ..).mp (hIID n) t ht).1) hMom hMY_nn hMY hOverlap hNuis
  have hsq := tendsto_measure_zero_iff_tendsto_measureReal_zero.mp
    (tendsto_prob_ateEst_sub_sq_zero hDet hCard hξ_mda (fun n t ht ↦ (hcent n t ht).1)
      (fun n t ht ↦ (hcent n t ht).2) (η ^ 2 / 2) (by positivity))
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) hsq
  refine measureReal_mono fun ω hω ↦ ?_
  change η ≤ |ateEst (Tn n) (φn n) ω - θn n| at hω
  change η ^ 2 / 2 < |(ateEst (Tn n) (φn n) ω - θn n) ^ 2 - 0|
  rw [sub_zero, abs_sq]
  have hsq_le : η ^ 2 ≤ (ateEst (Tn n) (φn n) ω - θn n) ^ 2 := by
    rw [← sq_abs (ateEst (Tn n) (φn n) ω - θn n)]
    exact pow_le_pow_left₀ hη.le hω 2
  linarith [sq_pos_of_pos hη]

/-- **Unconditional non-studentized CLT and variance consistency under variance stabilization**
(`cor:nonstudentized`, `ass:stab`): without requiring filtration nesting or conditional
stabilization, deterministic stabilization `V_𝒯^2 / |𝒯_n| →^P V > 0` together with the
standing causal, logging, overlap, predictability, moment, stability, and variance-growth
assumptions yields both `√|𝒯_n| (θ̂_n - θ_{0,n}) ⇒ N(0, V)` and `V̂_n →^P V` via
`HallHeyde`'s optional-quadratic-variation martingale CLT. -/
theorem tendstoInDistribution_sqrt_card_mul_ateEst_sub {Ωs : ℕ → Type*} {𝒳 : Type*}
    [mΩs : ∀ n, MeasurableSpace (Ωs n)] [∀ n, StandardBorelSpace (Ωs n)] [MeasurableSpace 𝒳]
    {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)}
    {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳} {An : (n : ℕ) → ℕ → Ωs n → Bool}
    {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ} {Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ}
    {m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {ε C_nuis M_Y vLow V : ℝ} {Z : Ω' → ℝ}
    (hXn : ∀ n s, Measurable (Xn n s)) (hAn : ∀ n s, Measurable (An n s))
    (hYpotn : ∀ n s a, Measurable (Ypotn n s a)) (hpin : ∀ n s, Measurable (pin n s))
    (hGn : ∀ n s, preTreatSigma (ℱn n) (Xn n) (pin n) s ≤ mΩs n)
    (hDet : IsDeterministicScoredSet Tn hn)
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) (Pn n) (Tn n))
    (hIID : ∀ n, IsIIDArrivals (ℱn n) (Xn n) (Ypotn n) (Pn n) (Tn n))
    (hLog : ∀ n, IsLoggingIntegrity (ℱn n) (Xn n) (An n) (pin n) (Pn n) (Tn n))
    (hExog : ∀ n, IsExogenousPropensity (ℱn n) (Xn n) (Ypotn n) (pin n) (Pn n) (hXn n) (Tn n))
    (hSeq : ∀ n, IsSeqRandomized (ℱn n) (Xn n) (An n) (Ypotn n) (pin n) (Pn n) (hGn n) (Tn n))
    (hOverlap : ∀ n, HasOverlap (pin n) (Pn n) (Tn n) ε)
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) (Pn n))
    (hMY_nn : 0 ≤ M_Y) (hMY : ∀ n a, ∫ ω, |Ypotn n 1 a ω| ^ (4 : ℕ) ∂Pn n ≤ M_Y)
    (hPred : ∀ n, IsPredictableNuis (ℱn n) (m0n n) (m1n n) (Tn n))
    (hNuis : HasNuisStability Xn m0n m1n Pn Tn C_nuis)
    (hAdapt : ∀ n, ∀ t ∈ Tn n,
      Measurable[ℱn n t] (Xn n t) ∧ Measurable[ℱn n t] (An n t) ∧
      Measurable[ℱn n t] (Yn n t) ∧ Measurable[ℱn n t] (pin n t))
    (hVG : HasVarGrowth ℱn Pn Tn (fun n ↦ centeredScore (scoredOutcome (An n) (Xn n) (Yn n)
      (m0n n) (m1n n) (pin n)) (targetATE (Ypotn n) (Pn n))) vLow)
    (hStab : IsVarStabilized ℱn Pn Tn (fun n ↦ centeredScore (scoredOutcome (An n) (Xn n) (Yn n)
      (m0n n) (m1n n) (pin n)) (targetATE (Ypotn n) (Pn n))) V)
    (hV : 0 < V) (hZ : HasLaw Z (gaussianReal 0 ⟨V, hV.le⟩) P') :
    TendstoInDistribution (fun n ω ↦ √((Tn n).card : ℝ) *
      (ateEst (Tn n) (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω -
        targetATE (Ypotn n) (Pn n))) atTop Z Pn P' ∧
    (∀ η : ℝ, 0 < η → Tendsto (fun n ↦ (Pn n).real {ω | η ≤ |sampleVarEst (Tn n)
      (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω - V|}) atTop (𝓝 0)) := by
  let φn (n : ℕ) := scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)
  let θn (n : ℕ) := targetATE (Ypotn n) (Pn n)
  let ξn (n : ℕ) := centeredScore (φn n) (θn n)
  have hξ_mda : IsMartingaleDiffArray (zeroPadScored Tn ξn) ℱn hn Pn := by
    rw [zeroPadScored_def Tn ξn]
    exact isMartingaleDiffArray_centeredScore hXn hAn hYpotn hpin hGn hDet hSUTVA hIID hLog
      hExog hSeq hOverlap hMom hPred hNuis hAdapt
  obtain ⟨_, hCard, _⟩ := (hasVarGrowth_iff ..).mp hVG
  obtain ⟨C, hC_nn, _, hcent⟩ := uniform_fourth_moment_bound
    (fun n t _ ↦ hAn n t) (fun n t _ ↦ (hpin n t).aestronglyMeasurable) hSUTVA
    (fun n t ht ↦ ((isIIDArrivals_iff ..).mp (hIID n) t ht).1) hMom hMY_nn hMY hOverlap hNuis
  have hMem4 : ∀ n, ∀ t ∈ Tn n, MemLp (ξn n t) 4 (Pn n) := fun n t ht ↦ (hcent n t ht).1
  have hBdd4 : ∀ n, ∀ t ∈ Tn n, ∫ ω, |ξn n t ω| ^ (4 : ℕ) ∂Pn n ≤ C :=
    fun n t ht ↦ (hcent n t ht).2
  let ζ : (n : ℕ) → ℕ → Ωs n → ℝ :=
    fun n j ω ↦ (√((Tn n).card : ℝ))⁻¹ * zeroPadScored Tn ξn n j ω
  have hζ_mda : IsMartingaleDiffArray ζ ℱn hn Pn := isMartingaleDiffArray_iff.mpr fun n j hj ↦ by
    let c : ℝ := (√((Tn n).card : ℝ))⁻¹
    refine ⟨(hξ_mda.stronglyMeasurable n hj).const_mul c, (hξ_mda.memLp n hj).const_mul c,
      (hξ_mda.integrable n hj).const_mul c, ?_⟩
    change (Pn n)[c • zeroPadScored Tn ξn n j | ℱn n j] =ᵐ[Pn n] 0
    refine (condExp_smul c (zeroPadScored Tn ξn n j) (ℱn n j)).trans ?_
    filter_upwards [hξ_mda.condExp_ae_eq_zero n hj] with ω hω
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hω ⊢; rw [hω, mul_zero]
  have hsum4_int (n : ℕ) : Integrable (fun ω ↦
      ∑ j ∈ Finset.range (hn n), |ζ n j ω| ^ (4 : ℝ)) (Pn n) :=
    integrable_finsetSum _ fun j hj ↦ by
      have hm4 : MemLp (ζ n j) 4 (Pn n) := by
        by_cases hjT : j + 1 ∈ Tn n
        · exact ((hMem4 n (j + 1) hjT).const_mul (√((Tn n).card : ℝ))⁻¹).ae_eq
            (.of_forall fun ω ↦ by simp [ζ, zeroPadScored_apply, hjT])
        · exact MemLp.zero.ae_eq (.of_forall fun ω ↦ by simp [ζ, zeroPadScored_apply, hjT])
      simpa only [Real.norm_eq_abs, show (4 : ℝ≥0∞).toReal = 4 by norm_num] using
        hm4.integrable_norm_rpow (by norm_num) (by norm_num)
  have hsum4_le (n : ℕ) :
      ∫ ω, ∑ j ∈ Finset.range (hn n), |ζ n j ω| ^ (4 : ℝ) ∂Pn n ≤
        C * ((Tn n).card : ℝ)⁻¹ := by
    by_cases hc : (Tn n).card = 0
    · simp only [ζ, hc, Nat.cast_zero, Real.sqrt_zero, inv_zero, zero_mul, abs_zero]
      simp [Real.zero_rpow (by norm_num : (4 : ℝ) ≠ 0)]
    · have hc_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      have hscale (j : ℕ) (ω : Ωs n) : |ζ n j ω| ^ (4 : ℝ) =
          ((Tn n).card : ℝ)⁻¹ ^ 2 * |zeroPadScored Tn ξn n j ω| ^ (4 : ℝ) := by
        have hsqrt_nn : 0 ≤ (√((Tn n).card : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
        rw [show ζ n j ω = (√((Tn n).card : ℝ))⁻¹ * zeroPadScored Tn ξn n j ω from rfl,
          abs_mul, abs_of_nonneg hsqrt_nn, Real.mul_rpow hsqrt_nn (abs_nonneg _),
          show (√((Tn n).card : ℝ))⁻¹ ^ (4 : ℝ) = ((Tn n).card : ℝ)⁻¹ ^ 2 by
            norm_cast; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, inv_pow,
              Real.sq_sqrt hc_pos.le]]
      simp_rw [hscale, ← Finset.mul_sum]
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ by
        by_cases hjT : j + 1 ∈ Tn n
        · exact (integrable_abs_pow_four (hMem4 n (j + 1) hjT)).congr (.of_forall fun ω ↦ by
            norm_cast; simp [zeroPadScored_apply, hjT])
        · exact (integrable_zero _ _ _).congr (.of_forall fun ω ↦ by
            simp [zeroPadScored_apply, hjT])]
      have hpad : ∑ j ∈ Finset.range (hn n), ∫ ω, |zeroPadScored Tn ξn n j ω| ^ (4 : ℝ) ∂Pn n ≤
          C * ((Tn n).card : ℝ) := by
        refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq <|
          (sum_range_ite_succ_mem ((isDeterministicScoredSet_iff ..).mp hDet n)
            (fun _ ↦ C)).trans (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
        by_cases hjT : j + 1 ∈ Tn n
        · simp only [hjT, ↓reduceIte]
          rw [show (fun ω ↦ |zeroPadScored Tn ξn n j ω| ^ (4 : ℝ)) =
              fun ω ↦ |ξn n (j + 1) ω| ^ (4 : ℕ) by
            ext ω; norm_cast; simp [zeroPadScored_apply, hjT]]
          exact hBdd4 n (j + 1) hjT
        · simp [hjT]
      exact (mul_le_mul_of_nonneg_left hpad (sq_nonneg _)).trans_eq (by field_simp [hc_pos.ne'])
  have hmax_prob : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ (Pn n).real {ω | η ≤
      (Finset.range (hn n)).fold max (0 : ℝ) (fun j ↦ |ζ n j ω|)}) atTop (𝓝 0) := by
    intro η hη
    refine squeeze_zero' (g := fun n ↦ (C / η ^ 4) * ((Tn n).card : ℝ)⁻¹)
      (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) ?_
    · have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (hsum4_int n) (η ^ 4)
      have hsub : (Pn n).real {ω | η ≤ (Finset.range (hn n)).fold max (0 : ℝ)
            (fun j ↦ |ζ n j ω|)} ≤ (Pn n).real {ω | η ^ 4 ≤
            ∑ j ∈ Finset.range (hn n), |ζ n j ω| ^ (4 : ℝ)} :=
        measureReal_mono fun ω hω ↦ (by norm_cast : η ^ 4 = η ^ (4 : ℝ)) ▸
          (Real.rpow_le_rpow hη.le hω (by norm_num)).trans
            (rpow_four_fold_max_zero_abs_le_sum (Finset.range (hn n)) _)
      exact ((le_div_iff₀' (by positivity : 0 < η ^ 4)).mpr (((mul_le_mul_of_nonneg_left hsub
        (by positivity)).trans hmarkov).trans (hsum4_le n))).trans_eq (by ring)
    · simpa only [mul_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := C / η ^ 4)).mul
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hCard))
  have hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.range (hn n)).fold max (0 : ℝ) (fun j ↦ ζ n j ω ^ 2) ∂Pn n ≤ B := by
    refine ⟨1 + C, fun n ↦ ?_⟩
    have hmax_int : Integrable (fun ω ↦
        (Finset.range (hn n)).fold max (0 : ℝ) (fun j ↦ ζ n j ω ^ 2)) (Pn n) :=
      ((integrable_const (1 : ℝ)).add (hsum4_int n)).mono' (stronglyMeasurable_fold_max_zero
        (Finset.range (hn n)) fun j hj ↦ (hζ_mda.stronglyMeasurable_ambient n
          (Finset.mem_range.mp hj)).pow 2).aestronglyMeasurable
        (.of_forall fun ω ↦ (Real.norm_of_nonneg (fold_max_zero_nonneg _ _)).symm ▸
          fold_max_zero_sq_le_one_add_sum_rpow_four _ _)
    have h1_int : ∫ ω, ((1 : ℝ) + ∑ j ∈ Finset.range (hn n), |ζ n j ω| ^ (4 : ℝ)) ∂Pn n =
        1 + ∫ ω, ∑ j ∈ Finset.range (hn n), |ζ n j ω| ^ (4 : ℝ) ∂Pn n :=
      (integral_add (integrable_const (1 : ℝ)) (hsum4_int n)).trans (by simp)
    have h4_le : C * ((Tn n).card : ℝ)⁻¹ ≤ C := by
      by_cases hc : (Tn n).card = 0
      · simp [hc, hC_nn]
      · exact mul_le_of_le_one_right hC_nn
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hc))
    linarith [(integral_mono hmax_int ((integrable_const (1 : ℝ)).add (hsum4_int n)) fun ω ↦
      fold_max_zero_sq_le_one_add_sum_rpow_four _ _).trans_eq h1_int, hsum4_le n]
  have hQ_div_card := tendsto_prob_realizedQuadVar_div_card hDet hξ_mda hMem4 hBdd4 hVG hStab
  have hQV_prob : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ (Pn n).real {ω | η ≤
      |(∑ j ∈ Finset.range (hn n), ζ n j ω ^ 2) - (⟨V, hV.le⟩ : ℝ≥0)|}) atTop (𝓝 0) := by
    intro η hη
    refine (hQ_div_card η hη).congr'
      ((hCard.eventually (eventually_ge_atTop 1)).mono fun n h1n ↦ ?_)
    have hc_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr h1n
    congr 1; ext ω
    have hsum_sq : ∑ j ∈ Finset.range (hn n), ζ n j ω ^ 2 =
        realizedQuadVar (Tn n) (ξn n) ω / ((Tn n).card : ℝ) := by
      simp_rw [ζ, mul_pow, ← Finset.mul_sum, sum_range_zeroPadScored_sq_eq_realizedQuadVar hDet,
        inv_pow, Real.sq_sqrt hc_pos.le, div_eq_inv_mul]
    simp only [Set.mem_ofPred_eq, hsum_sq]
  have hclt_sum := hζ_mda.tendstoInDistribution_sum_of_optQuadVar hmax_prob hQV_prob hmax_bdd hZ
  have hφ_sm := stronglyMeasurable_scored_of_mda hDet hξ_mda
  have hate_aem : ∀ n, AEMeasurable (fun ω ↦ √((Tn n).card : ℝ) *
      (ateEst (Tn n) (φn n) ω - θn n)) (Pn n) := fun n ↦ by
    rw [show (fun ω ↦ √((Tn n).card : ℝ) * (ateEst (Tn n) (φn n) ω - θn n)) =
        fun ω ↦ √((Tn n).card : ℝ) *
          (((Tn n).card : ℝ)⁻¹ * ∑ t ∈ Tn n, φn n t ω - θn n) from
      funext fun ω ↦ by simp [ateEst_apply]]
    exact (((Finset.stronglyMeasurable_fun_sum _ fun t ht ↦
      hφ_sm n t ht).const_mul _).sub stronglyMeasurable_const).const_mul
      _ |>.aestronglyMeasurable.aemeasurable
  have hclt : TendstoInDistribution (fun n ω ↦ √((Tn n).card : ℝ) *
      (ateEst (Tn n) (φn n) ω - θn n)) atTop Z Pn P' := by
    refine ⟨hate_aem, hclt_sum.aemeasurable_limit, hclt_sum.tendsto.congr' ?_⟩
    filter_upwards [hCard.eventually (eventually_ge_atTop 1)] with n h1n
    have hc_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr h1n
    congr 2; ext ω
    have hsum_eq : ∑ j ∈ Finset.range (hn n), ζ n j ω =
        √((Tn n).card : ℝ) * (ateEst (Tn n) (φn n) ω - θn n) := by
      simp_rw [ζ, ← Finset.mul_sum, sum_range_zeroPadScored_eq_scoreSum hDet, scoreSum_apply,
        ateEst_apply, show ∑ t ∈ Tn n, ξn n t ω = (∑ t ∈ Tn n, φn n t ω) - (Tn n).card * θn n by
          simp only [ξn, centeredScore_apply, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul]]
      field_simp [hc_pos.ne', (Real.sqrt_pos.mpr hc_pos).ne']
      rw [Real.sq_sqrt hc_pos.le]
    rw [hsum_eq]
  refine ⟨hclt, ?_⟩
  have hdiff := tendsto_prob_sub (to_prob_lt hQ_div_card)
    (tendsto_prob_ateEst_sub_sq_zero hDet hCard hξ_mda hMem4 hBdd4)
  have hc_lim : Tendsto (fun n ↦ ((Tn n).card : ℝ) / (((Tn n).card : ℝ) - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n ↦ ((Tn n).card : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hCard)
    have hden : Tendsto (fun n ↦ 1 - ((Tn n).card : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hden
    have hdiv : Tendsto (fun n ↦ (1 : ℝ) / (1 - ((Tn n).card : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa only [div_one, Pi.div_def] using
        (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
    refine hdiv.congr' ((hCard.eventually (eventually_ge_atTop 2)).mono fun n h2n ↦ ?_)
    have hc_ne : ((Tn n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hc_ne]
  have hmul := tendsto_prob_mul (tendsto_prob_const_seq hc_lim) hdiff
  simp only [one_mul, sub_zero] at hmul
  refine of_prob_lt fun η hη ↦ (hmul η hη).congr'
    ((hCard.eventually (eventually_ge_atTop 2)).mono fun n h2n ↦ ?_)
  congr 1; ext ω
  have hid := real_card_sub_one_mul_sampleVarEst_eq (φ := φn n) (θn n) (ω := ω) h2n
  have hVhat : sampleVarEst (Tn n) (φn n) ω = ((Tn n).card : ℝ) / (((Tn n).card : ℝ) - 1) *
      (realizedQuadVar (Tn n) (ξn n) ω / ((Tn n).card : ℝ) -
        (ateEst (Tn n) (φn n) ω - θn n) ^ 2) := by
    have h2r : (2 : ℝ) ≤ (Tn n).card := by exact_mod_cast h2n
    have hc_ne : ((Tn n).card : ℝ) ≠ 0 := by linarith
    have hm1_ne : ((Tn n).card : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hc_ne, hm1_ne]; linarith [hid]
  simp only [Set.mem_ofPred_eq, hVhat, φn]

/-- **Studentized CLT under variance stabilization** (`cor:nonstudentized`, studentized form):
deduces `√|𝒯_n| (θ̂_n - θ_{0,n}) / √V̂_n ⇒ N(0, 1)` from
`tendstoInDistribution_sqrt_card_mul_ateEst_sub` via Slutsky's theorem. -/
theorem tendstoInDistribution_studentized_of_isVarStabilized {Ωs : ℕ → Type*} {𝒳 : Type*}
    [mΩs : ∀ n, MeasurableSpace (Ωs n)] [∀ n, StandardBorelSpace (Ωs n)] [MeasurableSpace 𝒳]
    {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)}
    {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳} {An : (n : ℕ) → ℕ → Ωs n → Bool}
    {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ} {Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ}
    {m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {ε C_nuis M_Y vLow V : ℝ} {W : Ω'' → ℝ}
    (hXn : ∀ n s, Measurable (Xn n s)) (hAn : ∀ n s, Measurable (An n s))
    (hYpotn : ∀ n s a, Measurable (Ypotn n s a)) (hpin : ∀ n s, Measurable (pin n s))
    (hGn : ∀ n s, preTreatSigma (ℱn n) (Xn n) (pin n) s ≤ mΩs n)
    (hDet : IsDeterministicScoredSet Tn hn)
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) (Pn n) (Tn n))
    (hIID : ∀ n, IsIIDArrivals (ℱn n) (Xn n) (Ypotn n) (Pn n) (Tn n))
    (hLog : ∀ n, IsLoggingIntegrity (ℱn n) (Xn n) (An n) (pin n) (Pn n) (Tn n))
    (hExog : ∀ n, IsExogenousPropensity (ℱn n) (Xn n) (Ypotn n) (pin n) (Pn n) (hXn n) (Tn n))
    (hSeq : ∀ n, IsSeqRandomized (ℱn n) (Xn n) (An n) (Ypotn n) (pin n) (Pn n) (hGn n) (Tn n))
    (hOverlap : ∀ n, HasOverlap (pin n) (Pn n) (Tn n) ε)
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) (Pn n))
    (hMY_nn : 0 ≤ M_Y) (hMY : ∀ n a, ∫ ω, |Ypotn n 1 a ω| ^ (4 : ℕ) ∂Pn n ≤ M_Y)
    (hPred : ∀ n, IsPredictableNuis (ℱn n) (m0n n) (m1n n) (Tn n))
    (hNuis : HasNuisStability Xn m0n m1n Pn Tn C_nuis)
    (hAdapt : ∀ n, ∀ t ∈ Tn n,
      Measurable[ℱn n t] (Xn n t) ∧ Measurable[ℱn n t] (An n t) ∧
      Measurable[ℱn n t] (Yn n t) ∧ Measurable[ℱn n t] (pin n t))
    (hVG : HasVarGrowth ℱn Pn Tn (fun n ↦ centeredScore (scoredOutcome (An n) (Xn n) (Yn n)
      (m0n n) (m1n n) (pin n)) (targetATE (Ypotn n) (Pn n))) vLow)
    (hStab : IsVarStabilized ℱn Pn Tn (fun n ↦ centeredScore (scoredOutcome (An n) (Xn n) (Yn n)
      (m0n n) (m1n n) (pin n)) (targetATE (Ypotn n) (Pn n))) V)
    (hV : 0 < V) (hW : HasLaw W (gaussianReal 0 1) P'') :
    TendstoInDistribution (fun n ω ↦ √((Tn n).card : ℝ) *
      (ateEst (Tn n) (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω -
        targetATE (Ypotn n) (Pn n)) / √(sampleVarEst (Tn n)
          (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)) ω)) atTop W Pn P'' := by
  let φn (n : ℕ) := scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)
  let θn (n : ℕ) := targetATE (Ypotn n) (Pn n)
  let ξn (n : ℕ) := centeredScore (φn n) (θn n)
  have : IsProbabilityMeasure (gaussianReal 0 ⟨V, hV.le⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨V, hV.le⟩
  obtain ⟨hclt, hVhat⟩ := tendstoInDistribution_sqrt_card_mul_ateEst_sub
    hXn hAn hYpotn hpin hGn hDet hSUTVA hIID hLog hExog hSeq hOverlap hMom hMY_nn hMY hPred
    hNuis hAdapt hVG hStab hV (HasLaw.id (μ := gaussianReal 0 ⟨V, hV.le⟩))
  have hξ_mda : IsMartingaleDiffArray (zeroPadScored Tn ξn) ℱn hn Pn := by
    rw [zeroPadScored_def Tn ξn]
    exact isMartingaleDiffArray_centeredScore hXn hAn hYpotn hpin hGn hDet hSUTVA hIID hLog
      hExog hSeq hOverlap hMom hPred hNuis hAdapt
  have hφ_sm := stronglyMeasurable_scored_of_mda hDet hξ_mda
  have hsqrt_aem : ∀ n, AEMeasurable (fun ω ↦ √(sampleVarEst (Tn n) (φn n) ω)) (Pn n) := fun n ↦ by
    have hsm : StronglyMeasurable (sampleVarEst (Tn n) (φn n)) := by
      rw [show sampleVarEst (Tn n) (φn n) = fun ω ↦ (((Tn n).card : ℝ) - 1)⁻¹ *
          ∑ t ∈ Tn n, (φn n t ω - ((Tn n).card : ℝ)⁻¹ * ∑ s ∈ Tn n, φn n s ω) ^ 2 from
        funext fun ω ↦ by simp [sampleVarEst_apply, ateEst_apply]]
      exact (Finset.stronglyMeasurable_fun_sum _ fun t ht ↦
        ((hφ_sm n t ht).sub ((Finset.stronglyMeasurable_fun_sum _ fun s hs ↦
          hφ_sm n s hs).const_mul _)).pow 2).const_mul _
    exact Real.continuous_sqrt.measurable.comp_aemeasurable hsm.aestronglyMeasurable.aemeasurable
  have hsqrt_lt : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ Pn n
      {ω | η < |√(sampleVarEst (Tn n) (φn n) ω) - √V|}) atTop (𝓝 0) := by
    simpa only [Real.dist_eq] using tendsto_prob_continuousAt
      (X := fun n ω ↦ sampleVarEst (Tn n) (φn n) ω) (c := V) (g := Real.sqrt)
      (by simpa only [Real.dist_eq] using to_prob_lt hVhat) Real.continuous_sqrt.continuousAt
  have hZ_eq : (⟨(√V) ^ 2, sq_nonneg (√V)⟩ : ℝ≥0) = ⟨V, hV.le⟩ := by
    ext; exact Real.sq_sqrt hV.le
  exact tendstoInDistribution_div_gaussianReal_std (Real.sqrt_pos.mpr hV) hclt
    (hZ_eq ▸ (HasLaw.id (μ := gaussianReal 0 ⟨V, hV.le⟩))) hW hsqrt_aem (of_prob_lt hsqrt_lt)

end NonStudentizedCLT

/-! ### Oracle Equivalence (`thm:oracle_equivalence`, `ass:l2`) -/

section OracleEquivalence

private lemma drScore_sub_drScore_eq {Ω 𝒳 : Type*} {A : Ω → Bool} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {m0 m1 m0' m1' : Ω → 𝒳 → ℝ} {pi : Ω → ℝ} (ω : Ω) :
    drScore A X Y m0 m1 pi ω - drScore A X Y m0' m1' pi ω =
      (1 - {ω' | A ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω / pi ω) *
          (m1 ω (X ω) - m1' ω (X ω)) -
        (1 - {ω' | A ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω / (1 - pi ω)) *
          (m0 ω (X ω) - m0' ω (X ω)) := by
  simp only [drScore_apply]
  cases hA : A ω <;> simp [hA] <;> ring

/-- **Pointwise oracle score difference identity** (`thm:oracle_equivalence`): for `π_t ≠ 0, 1`,
`φ_t(m_{t-1}) - φ_t(m^\star) = -(A_t - π_t) (e_{t-1,1}(X_t) / π_t + e_{t-1,0}(X_t) / (1 - π_t))`,
canceling the observed outcome `Y_t` algebraically. -/
theorem drScore_sub_oracle_eq {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ} {Ypot : ℕ → Bool → Ω → ℝ}
    {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} {t : ℕ} {ω : Ω}
    (hpi0 : pi t ω ≠ 0) (hpi1 : pi t ω ≠ 1) :
    drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω -
      drScore (A t) (X t) (Y t) (fun _ ↦ oracleReg X Ypot P false)
        (fun _ ↦ oracleReg X Ypot P true) (pi t) ω =
      -(trtIndReal (A t) ω - pi t ω) *
        (nuisBiasAt X Ypot P (m1 t) true t ω / pi t ω +
          nuisBiasAt X Ypot P (m0 t) false t ω / (1 - pi t ω)) := by
  have h1pi : 1 - pi t ω ≠ 0 := sub_ne_zero.mpr hpi1.symm
  rw [drScore_apply, drScore_apply, trtIndReal_apply, nuisBiasAt_apply, nuisBiasAt_apply]
  cases hA : A t ω <;> simp only [hA, Set.mem_ofPred_eq, Bool.false_eq_true, Bool.true_eq_false,
    not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem, zero_div, zero_mul,
    sub_zero] <;> field_simp [hpi0, h1pi] <;> ring

/-- **Square integrability of the oracle score difference** `φ_t(m_{t-1}) - φ_t(m^\star)`: holds
under logging integrity, overlap, outcome moments, identical arrivals, predictability, and `L²`
nuisance evaluations (with SUTVA, exogeneity, and sequential randomization canceling). -/
theorem memLp_two_drScore_sub_oracle {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (ℱ : Filtration ℕ mΩ) {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ}
    {Ypot : ℕ → Bool → Ω → ℝ} {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {Tset : Finset ℕ} {t : ℕ} {ε : ℝ} (ht : t ∈ Tset) (hXt : Measurable (X t))
    (hAt : Measurable (A t)) (hpit : Measurable (pi t))
    (h_ident : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset) (hOverlap : HasOverlap pi P Tset ε)
    (hMom : HasOutcomeMoments Ypot P) (hm0_mem2 : MemLp (fun ω ↦ m0 t ω (X t ω)) 2 P)
    (hm1_mem2 : MemLp (fun ω ↦ m1 t ω (X t ω)) 2 P) :
    MemLp (fun ω ↦ drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω -
      drScore (A t) (X t) (Y t) (fun _ ↦ oracleReg X Ypot P false)
        (fun _ ↦ oracleReg X Ypot P true) (pi t) ω) 2 P := by
  have hG_t : preTreatSigma ℱ X pi t ≤ mΩ := preTreatSigma_le ℱ hXt hpit
  obtain ⟨_, hpi_open, _⟩ := (isLoggingIntegrity_iff ..).mp hLog t ht
  obtain ⟨hε, hoverlap⟩ := (hasOverlap_iff ..).mp hOverlap
  have hpi_sm : StronglyMeasurable[preTreatSigma ℱ X pi t] (pi t) :=
    ((comap_measurable (pi t)).mono (comap_pi_le_preTreatSigma ℱ X pi t) le_rfl).stronglyMeasurable
  have h1pi_sm : StronglyMeasurable[preTreatSigma ℱ X pi t] (fun ω ↦ 1 - pi t ω) :=
    stronglyMeasurable_const.sub hpi_sm
  have mkInv {f : Ω → ℝ} (hf : StronglyMeasurable[preTreatSigma ℱ X pi t] f)
      (hbd : ∀ᵐ ω ∂P, ε ≤ f ω) : MemLp (fun ω ↦ (f ω)⁻¹) ∞ P :=
    memLp_top_of_bound (measurable_inv.comp_aemeasurable
      (hf.mono hG_t).aemeasurable).aestronglyMeasurable ε⁻¹ (hbd.mono fun _ h ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hε.trans_le h).le)]; exact inv_anti₀ hε h)
  have hpi_top : MemLp (pi t) ∞ P := memLp_top_of_bound (hpi_sm.mono hG_t).aestronglyMeasurable 1
    (hpi_open.mono fun _ h ↦ by rw [Real.norm_of_nonneg h.1.le]; exact h.2.le)
  have hpi_inv := mkInv hpi_sm ((hoverlap t ht).mono fun _ h ↦ h.1)
  have h1pi_inv := mkInv h1pi_sm ((hoverlap t ht).mono fun _ h ↦ by linarith [h.2])
  have hm_2 (a : Bool) : MemLp (fun ω ↦ oracleReg X Ypot P a (X t ω)) 2 P :=
    (memLp_oracleReg_comp (by norm_num) a h_ident
      ((hasOutcomeMoments_iff ..).mp hMom a)).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hW_2 : MemLp (fun ω ↦ nuisBiasAt X Ypot P (m1 t) true t ω / pi t ω +
      nuisBiasAt X Ypot P (m0 t) false t ω / (1 - pi t ω)) 2 P :=
    (((hm1_mem2.sub (hm_2 true)).fun_mul hpi_inv : MemLp _ 2 P).ae_eq (.of_forall fun _ ↦ by
      simp [nuisBiasAt_apply, div_eq_mul_inv])).add
    (((hm0_mem2.sub (hm_2 false)).fun_mul h1pi_inv : MemLp _ 2 P).ae_eq (.of_forall fun _ ↦ by
      simp [nuisBiasAt_apply, div_eq_mul_inv]))
  have hind_sub : MemLp (fun ω ↦ -({ω' | A t ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω -
      pi t ω)) ∞ P := ((memLp_top_ind hAt true P).sub hpi_top : MemLp _ ∞ P).neg
  refine (hind_sub.fun_mul hW_2 : MemLp _ 2 P).ae_eq ?_
  filter_upwards [hpi_open] with ω hpiω
  rw [drScore_sub_oracle_eq hpiω.1.ne' hpiω.2.ne, trtIndReal_apply]

/-- **Conditional orthogonality, conditional variance, and `L²` bound for oracle difference**
(`thm:oracle_equivalence` core step): for `Δ_t = φ_t(m_{t-1}) - φ_t(m^\star)`, establishes
(1) `E[Δ_t | 𝒢_t] = 0` a.s., (2) `E[Δ_t | ℱ_{t-1}] = 0` a.s.,
(3) `E[Δ_t^2 | 𝒢_t] = π_t(1-π_t)(b_1/π_t + b_0/(1-π_t))^2` a.s., and
(4) `E[Δ_t^2] ≤ (2 ε^2)⁻¹ (E[b_1^2] + E[b_0^2])`. -/
theorem condExp_drScore_sub_oracle_preTreatSigma_ae_eq_zero {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒳] (ℱ : Filtration ℕ mΩ) {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool}
    {Y pi : ℕ → Ω → ℝ} {Ypot : ℕ → Bool → Ω → ℝ} {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] {Tset : Finset ℕ} {t : ℕ} {ε : ℝ} (ht : t ∈ Tset)
    (hXt : Measurable (X t)) (hAt : Measurable (A t)) (hpit : Measurable (pi t))
    (h_ident : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset) (hOverlap : HasOverlap pi P Tset ε)
    (hMom : HasOutcomeMoments Ypot P) (hPred : IsPredictableNuis ℱ m0 m1 Tset)
    (hm0_mem2 : MemLp (fun ω ↦ m0 t ω (X t ω)) 2 P)
    (hm1_mem2 : MemLp (fun ω ↦ m1 t ω (X t ω)) 2 P) :
    let Δ : Ω → ℝ := fun ω ↦ drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω -
      drScore (A t) (X t) (Y t) (fun _ ↦ oracleReg X Ypot P false)
        (fun _ ↦ oracleReg X Ypot P true) (pi t) ω
    P[Δ | preTreatSigma ℱ X pi t] =ᵐ[P] 0 ∧
    P[Δ | ℱ (t - 1)] =ᵐ[P] 0 ∧
    P[fun ω ↦ Δ ω ^ 2 | preTreatSigma ℱ X pi t] =ᵐ[P] (fun ω ↦
      pi t ω * (1 - pi t ω) *
        (nuisBiasAt X Ypot P (m1 t) true t ω / pi t ω +
          nuisBiasAt X Ypot P (m0 t) false t ω / (1 - pi t ω)) ^ 2) ∧
    ∫ ω, Δ ω ^ 2 ∂P ≤ (2 * ε ^ 2)⁻¹ *
      (∫ ω, nuisBiasAt X Ypot P (m1 t) true t ω ^ 2 ∂P +
        ∫ ω, nuisBiasAt X Ypot P (m0 t) false t ω ^ 2 ∂P) := by
  intro Δ
  have hG_t : preTreatSigma ℱ X pi t ≤ mΩ := preTreatSigma_le ℱ hXt hpit
  obtain ⟨_, hpi_open, hprop⟩ := (isLoggingIntegrity_iff ..).mp hLog t ht
  obtain ⟨hε, hoverlap⟩ := (hasOverlap_iff ..).mp hOverlap
  obtain ⟨hm0_sm, hm1_sm⟩ := (isPredictableNuis_iff ..).mp hPred t ht
  have hpi_sm : StronglyMeasurable[preTreatSigma ℱ X pi t] (pi t) :=
    ((comap_measurable (pi t)).mono (comap_pi_le_preTreatSigma ℱ X pi t) le_rfl).stronglyMeasurable
  have h1pi_sm : StronglyMeasurable[preTreatSigma ℱ X pi t] (fun ω ↦ 1 - pi t ω) :=
    stronglyMeasurable_const.sub hpi_sm
  have hm_sm (a : Bool) : StronglyMeasurable[preTreatSigma ℱ X pi t]
      (fun ω ↦ oracleReg X Ypot P a (X t ω)) :=
    ((stronglyMeasurable_oracleReg X Ypot P a).comp_measurable
      (comap_measurable (X t))).mono (comap_X_le_preTreatSigma ℱ X pi t)
  let W : Ω → ℝ := fun ω ↦ nuisBiasAt X Ypot P (m1 t) true t ω / pi t ω +
    nuisBiasAt X Ypot P (m0 t) false t ω / (1 - pi t ω)
  have hW_sm : StronglyMeasurable[preTreatSigma ℱ X pi t] W := by
    rw [show W = fun ω ↦ (m1 t ω (X t ω) - oracleReg X Ypot P true (X t ω)) / pi t ω +
        (m0 t ω (X t ω) - oracleReg X Ypot P false (X t ω)) / (1 - pi t ω) from
      funext fun ω ↦ by simp [W, nuisBiasAt_apply]]
    exact (((stronglyMeasurable_nuis_comp_preTreatSigma ℱ X pi t hm1_sm).sub
      (hm_sm true)).measurable.div hpi_sm.measurable).stronglyMeasurable.add
      (((stronglyMeasurable_nuis_comp_preTreatSigma ℱ X pi t hm0_sm).sub
        (hm_sm false)).measurable.div h1pi_sm.measurable).stronglyMeasurable
  have hm_2 (a : Bool) : MemLp (fun ω ↦ oracleReg X Ypot P a (X t ω)) 2 P :=
    (memLp_oracleReg_comp (by norm_num) a h_ident
      ((hasOutcomeMoments_iff ..).mp hMom a)).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have mkInv {f : Ω → ℝ} (hf : StronglyMeasurable[preTreatSigma ℱ X pi t] f)
      (hbd : ∀ᵐ ω ∂P, ε ≤ f ω) : MemLp (fun ω ↦ (f ω)⁻¹) ∞ P :=
    memLp_top_of_bound (measurable_inv.comp_aemeasurable
      (hf.mono hG_t).aemeasurable).aestronglyMeasurable ε⁻¹ (hbd.mono fun _ h ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hε.trans_le h).le)]; exact inv_anti₀ hε h)
  have hpi_top : MemLp (pi t) ∞ P := memLp_top_of_bound (hpi_sm.mono hG_t).aestronglyMeasurable 1
    (hpi_open.mono fun _ h ↦ by rw [Real.norm_of_nonneg h.1.le]; exact h.2.le)
  have hW_2 : MemLp W 2 P :=
    (((hm1_mem2.sub (hm_2 true)).fun_mul
      (mkInv hpi_sm ((hoverlap t ht).mono fun _ h ↦ h.1)) : MemLp _ 2 P).ae_eq
      (.of_forall fun _ ↦ by simp [nuisBiasAt_apply, div_eq_mul_inv])).add
    (((hm0_mem2.sub (hm_2 false)).fun_mul
      (mkInv h1pi_sm ((hoverlap t ht).mono fun _ h ↦ by linarith [h.2])) : MemLp _ 2 P).ae_eq
      (.of_forall fun _ ↦ by simp [nuisBiasAt_apply, div_eq_mul_inv]))
  let ind1 : Ω → ℝ := {ω' | A t ω' = true}.indicator (fun _ ↦ (1 : ℝ))
  have hΔ_ae : Δ =ᵐ[P] fun ω ↦ -(ind1 ω - pi t ω) * W ω := by
    filter_upwards [hpi_open] with ω hpiω
    exact (drScore_sub_oracle_eq hpiω.1.ne' hpiω.2.ne).trans (by simp [trtIndReal_apply, ind1, W])
  have hceG : P[Δ | preTreatSigma ℱ X pi t] =ᵐ[P] 0 := by
    have hD_top : MemLp (fun ω ↦ -(ind1 ω - pi t ω)) ∞ P :=
      ((memLp_top_ind hAt true P).sub hpi_top : MemLp _ ∞ P).neg
    have hprod_int : Integrable (fun ω ↦ -(ind1 ω - pi t ω) * W ω) P :=
      (hD_top.fun_mul hW_2 : MemLp _ 2 P).integrable one_le_two
    have hpull := condExp_mul_of_stronglyMeasurable_right hW_sm hprod_int
      (hD_top.integrable (by norm_num))
    have hce_D : P[fun ω ↦ -(ind1 ω - pi t ω) | preTreatSigma ℱ X pi t] =ᵐ[P] 0 := by
      refine (condExp_congr_ae (.of_forall fun ω ↦ show -(ind1 ω - pi t ω) =
          pi t ω - ind1 ω by ring)).trans ?_
      refine (condExp_sub (hpi_top.integrable (by norm_num))
        ((memLp_top_ind hAt true P).integrable (by norm_num)) _).trans ?_
      filter_upwards [hprop] with ω hω
      simp only [Pi.sub_apply, Pi.zero_apply]
      rw [show P[pi t | preTreatSigma ℱ X pi t] ω = pi t ω from
        congrFun (condExp_of_stronglyMeasurable hG_t hpi_sm (hpi_top.integrable (by norm_num))) ω]
      rw [propensityScore_def] at hω
      change pi t ω - P[{ω' | A t ω' = true}.indicator (fun _ ↦ (1 : ℝ)) |
        preTreatSigma ℱ X pi t] ω = 0
      rw [hω, sub_self]
    refine (condExp_congr_ae hΔ_ae).trans (hpull.trans ?_)
    filter_upwards [hce_D] with ω hω
    simp only [Pi.mul_apply, Pi.zero_apply] at hω ⊢; rw [hω, zero_mul]
  have hceF : P[Δ | ℱ (t - 1)] =ᵐ[P] 0 :=
    (condExp_condExp_of_le (filtration_pred_le_preTreatSigma ℱ X pi t) hG_t).symm.trans
      ((condExp_congr_ae hceG).trans (by rw [condExp_zero]))
  have hce_sq : P[fun ω ↦ Δ ω ^ 2 | preTreatSigma ℱ X pi t] =ᵐ[P]
      fun ω ↦ pi t ω * (1 - pi t ω) * W ω ^ 2 := by
    have hΔsq_ae : (fun ω ↦ Δ ω ^ 2) =ᵐ[P] fun ω ↦ (ind1 ω - pi t ω) ^ 2 * W ω ^ 2 :=
      hΔ_ae.mono fun ω hω ↦ by dsimp only; rw [hω]; ring
    have hD2_top : MemLp (fun ω ↦ (ind1 ω - pi t ω) ^ 2) ∞ P :=
      (((memLp_top_ind hAt true P).sub hpi_top : MemLp _ ∞ P).fun_mul
        ((memLp_top_ind hAt true P).sub hpi_top)).ae_eq
        (.of_forall fun ω ↦ by dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [← sq])
    have hW2_1 : Integrable (fun ω ↦ W ω ^ 2) P := hW_2.integrable_sq
    have hprod_int : Integrable (fun ω ↦ (ind1 ω - pi t ω) ^ 2 * W ω ^ 2) P :=
      memLp_one_iff_integrable.mp (hD2_top.fun_mul (memLp_one_iff_integrable.mpr hW2_1))
    have hpull := condExp_mul_of_stronglyMeasurable_right (hW_sm.pow 2) hprod_int
      (hD2_top.integrable (by norm_num))
    have hce_D2 : P[fun ω ↦ (ind1 ω - pi t ω) ^ 2 | preTreatSigma ℱ X pi t] =ᵐ[P]
        fun ω ↦ pi t ω * (1 - pi t ω) := by
      have hpi2_int : Integrable (fun ω ↦ pi t ω ^ 2) P :=
        (hpi_top.fun_mul hpi_top : MemLp _ ∞ P).integrable (by norm_num) |>.congr
          (.of_forall fun _ ↦ by simp [sq])
      have h12_int : Integrable (fun ω ↦ (1 - 2 * pi t ω) * ind1 ω) P :=
        (((memLp_const (1 : ℝ)).sub (hpi_top.const_mul 2) : MemLp _ ∞ P).fun_mul
          (memLp_top_ind hAt true P) : MemLp _ ∞ P).integrable (by norm_num)
      have hsplit : (fun ω ↦ (ind1 ω - pi t ω) ^ 2) = (fun ω ↦ pi t ω ^ 2) +
          (fun ω ↦ (1 - 2 * pi t ω) * ind1 ω) := by
        ext ω; simp only [Pi.add_apply]
        cases hAω : A t ω <;> simp [ind1, hAω]; ring
      have hpull1 : P[fun ω ↦ (1 - 2 * pi t ω) * ind1 ω | preTreatSigma ℱ X pi t] =ᵐ[P]
          fun ω ↦ (1 - 2 * pi t ω) * P[ind1 | preTreatSigma ℱ X pi t] ω :=
        condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.sub (hpi_sm.const_mul 2))
          h12_int ((memLp_top_ind hAt true P).integrable (by norm_num))
      refine (condExp_congr_ae (.of_eq hsplit)).trans ?_
      filter_upwards [condExp_add hpi2_int h12_int _, hpull1, hprop] with ω hadd h1 hω
      simp only [Pi.add_apply] at hadd ⊢
      rw [hadd, show P[fun ω ↦ pi t ω ^ 2 | preTreatSigma ℱ X pi t] ω = pi t ω ^ 2 from
        congrFun (condExp_of_stronglyMeasurable hG_t (hpi_sm.pow 2) hpi2_int) ω, h1]
      rw [propensityScore_def] at hω
      change pi t ω ^ 2 + (1 - 2 * pi t ω) * P[{ω' | A t ω' = true}.indicator (fun _ ↦ (1 : ℝ)) |
        preTreatSigma ℱ X pi t] ω = pi t ω * (1 - pi t ω)
      rw [hω]; ring
    refine (condExp_congr_ae hΔsq_ae).trans (hpull.trans ?_)
    filter_upwards [hce_D2] with ω hω
    simp only [Pi.mul_apply, Pi.pow_apply] at hω ⊢; rw [hω]
  refine ⟨hceG, hceF, hce_sq, ?_⟩
  have hb1_int : Integrable (fun ω ↦ nuisBiasAt X Ypot P (m1 t) true t ω ^ 2) P :=
    ((hm1_mem2.sub (hm_2 true)).integrable_sq).congr (.of_forall fun _ ↦ by
      simp [nuisBiasAt_apply])
  have hb0_int : Integrable (fun ω ↦ nuisBiasAt X Ypot P (m0 t) false t ω ^ 2) P :=
    ((hm0_mem2.sub (hm_2 false)).integrable_sq).congr (.of_forall fun _ ↦ by
      simp [nuisBiasAt_apply])
  have hrhs_int : Integrable (fun ω ↦ (2 * ε ^ 2)⁻¹ *
      (nuisBiasAt X Ypot P (m1 t) true t ω ^ 2 + nuisBiasAt X Ypot P (m0 t) false t ω ^ 2)) P :=
    (hb1_int.add hb0_int).const_mul _
  have hmono : ∫ ω, P[fun ω' ↦ Δ ω' ^ 2 | preTreatSigma ℱ X pi t] ω ∂P ≤
      ∫ ω, (2 * ε ^ 2)⁻¹ * (nuisBiasAt X Ypot P (m1 t) true t ω ^ 2 +
        nuisBiasAt X Ypot P (m0 t) false t ω ^ 2) ∂P := by
    refine integral_mono_ae integrable_condExp hrhs_int ?_
    filter_upwards [hce_sq, hoverlap t ht] with ω hω hlap
    rw [hω]
    set p := pi t ω
    set b1 := nuisBiasAt X Ypot P (m1 t) true t ω
    set b0 := nuisBiasAt X Ypot P (m0 t) false t ω
    have hp_pos : 0 < p := hε.trans_le hlap.1
    have h1p_pos : 0 < 1 - p := hε.trans_le (by linarith [hlap.2])
    have hp_prod : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * p - 1)]
    have hsq_sum : (b1 / p + b0 / (1 - p)) ^ 2 ≤ 2 * ((b1 / p) ^ 2 + (b0 / (1 - p)) ^ 2) := by
      nlinarith [sq_nonneg (b1 / p - b0 / (1 - p))]
    have hb1_le : (b1 / p) ^ 2 ≤ b1 ^ 2 / ε ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hε)
        (pow_le_pow_left₀ hε.le hlap.1 2)
    have hb0_le : (b0 / (1 - p)) ^ 2 ≤ b0 ^ 2 / ε ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hε)
        (pow_le_pow_left₀ hε.le (by linarith [hlap.2]) 2)
    have hW_le : W ω ^ 2 ≤ 2 * ((b1 ^ 2 + b0 ^ 2) / ε ^ 2) := by
      change (b1 / p + b0 / (1 - p)) ^ 2 ≤ _; linarith [add_div (b1 ^ 2) (b0 ^ 2) (ε ^ 2)]
    calc p * (1 - p) * W ω ^ 2
        ≤ (1 / 4) * (2 * ((b1 ^ 2 + b0 ^ 2) / ε ^ 2)) :=
          mul_le_mul hp_prod hW_le (sq_nonneg _) (by positivity)
      _ = (2 * ε ^ 2)⁻¹ * (b1 ^ 2 + b0 ^ 2) := by field_simp [hε.ne']; ring
  rw [← integral_condExp hG_t]
  exact hmono.trans_eq (by rw [integral_const_mul, integral_add hb1_int hb0_int])

/-- **Oracle equivalence** (`thm:oracle_equivalence`, `ass:l2`): under deterministic scored
sets, adapted `(X_t, A_t, π_t)`, i.i.d. arrivals (for `m_a^\star(X_t) ∈ L²`), outcome moments,
logging integrity, overlap, predictable nuisances in `L²`, and average `L²` nuisance consistency,
`√|𝒯_n| (θ̂_n - θ̂_n^\star) →^P 0`. Notice that `IsSUTVA`, `IsExogenousPropensity`,
`IsSeqRandomized`, and outcome measurability cancel algebraically once `m^\star` is fixed. -/
theorem tendstoInProbability_sqrt_card_mul_ateEst_sub_oracle {Ωs : ℕ → Type*} {𝒳 : Type*}
    [mΩs : ∀ n, MeasurableSpace (Ωs n)] [MeasurableSpace 𝒳]
    {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)}
    {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳} {An : (n : ℕ) → ℕ → Ωs n → Bool}
    {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ} {Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ}
    {m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {ε : ℝ}
    (hDet : IsDeterministicScoredSet Tn hn)
    (hAdapt : ∀ n, ∀ t ∈ Tn n,
      Measurable[ℱn n t] (Xn n t) ∧ Measurable[ℱn n t] (An n t) ∧
      Measurable[ℱn n t] (pin n t))
    (hIID : ∀ n, IsIIDArrivals (ℱn n) (Xn n) (Ypotn n) (Pn n) (Tn n))
    (hLog : ∀ n, IsLoggingIntegrity (ℱn n) (Xn n) (An n) (pin n) (Pn n) (Tn n))
    (hOverlap : ∀ n, HasOverlap (pin n) (Pn n) (Tn n) ε)
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) (Pn n))
    (hPred : ∀ n, IsPredictableNuis (ℱn n) (m0n n) (m1n n) (Tn n))
    (hm0_mem2 : ∀ n, ∀ t ∈ Tn n, MemLp (fun ω ↦ m0n n t ω (Xn n t ω)) 2 (Pn n))
    (hm1_mem2 : ∀ n, ∀ t ∈ Tn n, MemLp (fun ω ↦ m1n n t ω (Xn n t ω)) 2 (Pn n))
    (hL2 : HasL2NuisConsistency Xn Ypotn m0n m1n Pn Tn) :
    let φn := fun n ↦ scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)
    let φstar := fun n ↦ scoredOutcome (An n) (Xn n) (Yn n)
      (fun _ _ ↦ oracleReg (Xn n) (Ypotn n) (Pn n) false)
      (fun _ _ ↦ oracleReg (Xn n) (Ypotn n) (Pn n) true) (pin n)
    ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ (Pn n).real {ω | η ≤ |√((Tn n).card : ℝ) *
      (ateEst (Tn n) (φn n) ω - ateEst (Tn n) (φstar n) ω)|}) atTop (𝓝 0) := by
  intro φn φstar η hη
  have hε : 0 < ε := ((hasOverlap_iff ..).mp (hOverlap 0)).1
  let Δn (n t : ℕ) (ω : Ωs n) : ℝ := φn n t ω - φstar n t ω
  let δ : (n : ℕ) → ℕ → Ωs n → ℝ := fun n j ω ↦ if j + 1 ∈ Tn n then Δn n (j + 1) ω else 0
  have hΔ_sm (n t : ℕ) (ht : t ∈ Tn n) : StronglyMeasurable[ℱn n t] (Δn n t) := by
    obtain ⟨hXt, hAt, hpit⟩ := hAdapt n t ht
    obtain ⟨hm0_sm, hm1_sm⟩ := (isPredictableNuis_iff ..).mp (hPred n) t ht
    have hM0_sm := stronglyMeasurable_nuis_comp ((ℱn n).mono (Nat.sub_le t 1)) hXt hm0_sm
    have hM1_sm := stronglyMeasurable_nuis_comp ((ℱn n).mono (Nat.sub_le t 1)) hXt hm1_sm
    have hm0s_sm : StronglyMeasurable[ℱn n t]
        (fun ω ↦ oracleReg (Xn n) (Ypotn n) (Pn n) false (Xn n t ω)) :=
      (stronglyMeasurable_oracleReg (Xn n) (Ypotn n) (Pn n) false).comp_measurable hXt
    have hm1s_sm : StronglyMeasurable[ℱn n t]
        (fun ω ↦ oracleReg (Xn n) (Ypotn n) (Pn n) true (Xn n t ω)) :=
      (stronglyMeasurable_oracleReg (Xn n) (Ypotn n) (Pn n) true).comp_measurable hXt
    have hind (b : Bool) : StronglyMeasurable[ℱn n t]
        ({ω' | An n t ω' = b}.indicator (fun _ ↦ (1 : ℝ))) :=
      stronglyMeasurable_const.indicator (hAt (measurableSet_singleton b))
    rw [show Δn n t = fun ω ↦
        (1 - {ω' | An n t ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω / pin n t ω) *
          (m1n n t ω (Xn n t ω) - oracleReg (Xn n) (Ypotn n) (Pn n) true (Xn n t ω)) -
        (1 - {ω' | An n t ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω / (1 - pin n t ω)) *
          (m0n n t ω (Xn n t ω) - oracleReg (Xn n) (Ypotn n) (Pn n) false (Xn n t ω)) from
      funext fun ω ↦ by
        simp only [Δn, φn, φstar, scoredOutcome_apply]; exact drScore_sub_drScore_eq ω]
    exact ((stronglyMeasurable_const.sub ((hind true).measurable.div
      hpit).stronglyMeasurable).mul (hM1_sm.sub hm1s_sm)).sub
      ((stronglyMeasurable_const.sub ((hind false).measurable.div
        (measurable_const.sub hpit)).stronglyMeasurable).mul (hM0_sm.sub hm0s_sm))
  have hδ_mda : IsMartingaleDiffArray δ ℱn hn Pn := isMartingaleDiffArray_iff.mpr fun n j _ ↦ by
    by_cases hjT : j + 1 ∈ Tn n
    · obtain ⟨hXt, hAt, hpit⟩ := hAdapt n (j + 1) hjT
      have h_ident := ((isIIDArrivals_iff ..).mp (hIID n) (j + 1) hjT).1
      have hXt_m : Measurable (Xn n (j + 1)) := hXt.mono ((ℱn n).le (j + 1)) le_rfl
      have hAt_m : Measurable (An n (j + 1)) := hAt.mono ((ℱn n).le (j + 1)) le_rfl
      have hpit_m : Measurable (pin n (j + 1)) := hpit.mono ((ℱn n).le (j + 1)) le_rfl
      have hmem2 : MemLp (Δn n (j + 1)) 2 (Pn n) :=
        (memLp_two_drScore_sub_oracle (ℱn n) (Y := Yn n) hjT hXt_m hAt_m hpit_m h_ident (hLog n)
          (hOverlap n) (hMom n) (hm0_mem2 n (j + 1) hjT) (hm1_mem2 n (j + 1) hjT)).ae_eq
          (.of_forall fun ω ↦ by simp [Δn, φn, φstar, scoredOutcome_apply])
      have hce0 := (condExp_drScore_sub_oracle_preTreatSigma_ae_eq_zero (ℱn n) (Y := Yn n) hjT
        hXt_m hAt_m hpit_m h_ident (hLog n) (hOverlap n) (hMom n) (hPred n)
        (hm0_mem2 n (j + 1) hjT) (hm1_mem2 n (j + 1) hjT)).2.1
      simp only [Nat.add_sub_cancel] at hce0
      have hce : (Pn n)[Δn n (j + 1) | ℱn n j] =ᵐ[Pn n] 0 :=
        (condExp_congr_ae (.of_forall fun ω ↦ by
          simp [Δn, φn, φstar, scoredOutcome_apply])).trans hce0
      rw [show δ n j = Δn n (j + 1) by ext ω; simp [δ, hjT]]
      exact ⟨hΔ_sm n (j + 1) hjT, hmem2, hmem2.integrable one_le_two, hce⟩
    · rw [show δ n j = 0 by ext ω; simp [δ, hjT]]
      exact ⟨stronglyMeasurable_const, MemLp.zero, integrable_zero _ _ _, by rw [condExp_zero]⟩
  have hdiff_eq (n : ℕ) (hc : (Tn n).card ≠ 0) (ω : Ωs n) : √((Tn n).card : ℝ) *
      (ateEst (Tn n) (φn n) ω - ateEst (Tn n) (φstar n) ω) =
      (√((Tn n).card : ℝ))⁻¹ * ∑ j ∈ Finset.range (hn n), δ n j ω := by
    have hc_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    rw [ateEst_apply, ateEst_apply, ← mul_sub, ← Finset.sum_sub_distrib,
      sum_range_ite_succ_mem ((isDeterministicScoredSet_iff ..).mp hDet n) (fun t ↦ Δn n t ω)]
    simp only [Δn]; field_simp [hc_pos.ne', (Real.sqrt_pos.mpr hc_pos).ne']
    rw [Real.sq_sqrt hc_pos.le]
  have hL2_bound (n : ℕ) :
      ∫ ω, (√((Tn n).card : ℝ) * (ateEst (Tn n) (φn n) ω - ateEst (Tn n) (φstar n) ω)) ^ 2
        ∂Pn n ≤ (2 * ε ^ 2)⁻¹ * ((((Tn n).card : ℝ)⁻¹ * ∑ t ∈ Tn n,
          ∫ ω, (m0n n t ω (Xn n t ω) -
            oracleReg (Xn n) (Ypotn n) (Pn n) false (Xn n t ω)) ^ 2 ∂Pn n) +
          (((Tn n).card : ℝ)⁻¹ * ∑ t ∈ Tn n,
            ∫ ω, (m1n n t ω (Xn n t ω) -
              oracleReg (Xn n) (Ypotn n) (Pn n) true (Xn n t ω)) ^ 2 ∂Pn n)) := by
    by_cases hc : (Tn n).card = 0
    · simp [hc]
    · have hc_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      rw [show (fun ω ↦ (√((Tn n).card : ℝ) *
          (ateEst (Tn n) (φn n) ω - ateEst (Tn n) (φstar n) ω)) ^ 2) =
          fun ω ↦ ((Tn n).card : ℝ)⁻¹ * (∑ j ∈ Finset.range (hn n), δ n j ω) ^ 2 by
        ext ω; rw [hdiff_eq n hc ω, mul_pow, inv_pow, Real.sq_sqrt hc_pos.le],
        integral_const_mul, hδ_mda.integral_sum_sq_eq n]
      simp_rw [rowPredictableQuadVar_def]
      rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp,
        Finset.sum_congr rfl fun j _ ↦ integral_condExp ((ℱn n).le j)]
      have hterm : ∑ j ∈ Finset.range (hn n), ∫ ω, δ n j ω ^ 2 ∂Pn n ≤
          ∑ t ∈ Tn n, (2 * ε ^ 2)⁻¹ * (∫ ω, nuisBiasAt (Xn n) (Ypotn n) (Pn n) (m1n n t) true
            t ω ^ 2 ∂Pn n + ∫ ω, nuisBiasAt (Xn n) (Ypotn n) (Pn n) (m0n n t) false t ω ^ 2
            ∂Pn n) := by
        rw [← sum_range_ite_succ_mem ((isDeterministicScoredSet_iff ..).mp hDet n)]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hjT : j + 1 ∈ Tn n
        · simp only [hjT, ↓reduceIte, δ]
          obtain ⟨hXt, hAt, hpit⟩ := hAdapt n (j + 1) hjT
          have hle := (condExp_drScore_sub_oracle_preTreatSigma_ae_eq_zero (ℱn n) (Y := Yn n) hjT
            (hXt.mono ((ℱn n).le (j + 1)) le_rfl) (hAt.mono ((ℱn n).le (j + 1)) le_rfl)
            (hpit.mono ((ℱn n).le (j + 1)) le_rfl)
            ((isIIDArrivals_iff ..).mp (hIID n) (j + 1) hjT).1 (hLog n) (hOverlap n) (hMom n)
            (hPred n) (hm0_mem2 n (j + 1) hjT) (hm1_mem2 n (j + 1) hjT)).2.2.2
          exact (le_of_eq (integral_congr_ae (.of_forall fun ω ↦ by
            simp [Δn, φn, φstar, scoredOutcome_apply]))).trans hle
        · simp [hjT, δ]
      refine (mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hc_pos.le)).trans_eq ?_
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, nuisBiasAt_apply]; ring
  have hsq_int (n : ℕ) : Integrable (fun ω ↦ (√((Tn n).card : ℝ) *
      (ateEst (Tn n) (φn n) ω - ateEst (Tn n) (φstar n) ω)) ^ 2) (Pn n) := by
    by_cases hc : (Tn n).card = 0
    · simp [hc]
    · have hc_pos : (0 : ℝ) < (Tn n).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
      rw [show (fun ω ↦ (√((Tn n).card : ℝ) *
          (ateEst (Tn n) (φn n) ω - ateEst (Tn n) (φstar n) ω)) ^ 2) =
          fun ω ↦ ((Tn n).card : ℝ)⁻¹ * (∑ j ∈ Finset.range (hn n), δ n j ω) ^ 2 by
        ext ω; rw [hdiff_eq n hc ω, mul_pow, inv_pow, Real.sq_sqrt hc_pos.le]]
      exact ((Finset.sum_induction (fun j ↦ δ n j) (fun g ↦ MemLp g 2 (Pn n))
        (fun _ _ ha hb ↦ ha.add hb) MemLp.zero fun j hj ↦
        hδ_mda.memLp n (Finset.mem_range.mp hj)).integrable_sq.congr
        (.of_forall fun ω ↦ by simp)).const_mul _
  obtain ⟨hL2_0, hL2_1⟩ := (hasL2NuisConsistency_iff ..).mp hL2
  have hrhs_lim : Tendsto (fun n ↦ (η ^ 2)⁻¹ * ((2 * ε ^ 2)⁻¹ *
      ((((Tn n).card : ℝ)⁻¹ * ∑ t ∈ Tn n, ∫ ω, (m0n n t ω (Xn n t ω) -
        oracleReg (Xn n) (Ypotn n) (Pn n) false (Xn n t ω)) ^ 2 ∂Pn n) +
      (((Tn n).card : ℝ)⁻¹ * ∑ t ∈ Tn n, ∫ ω, (m1n n t ω (Xn n t ω) -
        oracleReg (Xn n) (Ypotn n) (Pn n) true (Xn n t ω)) ^ 2 ∂Pn n)))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using ((hL2_0.add hL2_1).const_mul _).const_mul _
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_) hrhs_lim
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
    (hsq_int n) (η ^ 2)
  have hmeas_eq : (Pn n).real {ω | η ≤ |√((Tn n).card : ℝ) *
      (ateEst (Tn n) (φn n) ω - ateEst (Tn n) (φstar n) ω)|} =
      (Pn n).real {ω | η ^ 2 ≤ (√((Tn n).card : ℝ) *
        (ateEst (Tn n) (φn n) ω - ateEst (Tn n) (φstar n) ω)) ^ 2} := by
    congr 1; ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sq_abs (√((Tn n).card : ℝ) * _)]
    exact ⟨fun h ↦ pow_le_pow_left₀ hη.le h 2, fun h ↦ by
      by_contra! hlt; exact not_le_of_gt (pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero) h⟩
  rw [hmeas_eq]
  exact ((le_div_iff₀' (sq_pos_of_pos hη)).mpr (hmarkov.trans (hL2_bound n))).trans_eq
    (div_eq_inv_mul _ _)

end OracleEquivalence

end Papers.arxiv_2602_15559

end
