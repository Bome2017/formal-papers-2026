module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunxiao Zhao, Changxiao Cai, "Adaptation to
   Intrinsic Dependence in Diffusion Language Models", arXiv:2602.20126 (v1),
   https://arxiv.org/abs/2602.20126v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Papers.arxiv_2602_20126.Process

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Training Objective, Optimality, Prediction-Sampling Decoupling, and Mixture Convexity

This module formalizes the masked log-likelihood training objective, the unique optimality of
$p^\star$, the exact decoupling between prediction error and intrinsic parallel sampling error, and
the schedule-mixture convexity bound from Zhao and Cai (*Adaptation to Intrinsic Dependence in
Diffusion Language Models*, `arXiv:2602.20126v1`):

1. **Training objective and optimality of $p^\star$** (`Section 2`, `Section 4`): the masked
   log-likelihood training objective $\mathcal{L}_{\mathrm{train}}(\widehat{p}; \pi)$, expected
   negative log-likelihood and log-likelihood, expected conditional token KL divergence, and unique
   optimality of $p^\star$.
2. **Prediction-sampling decoupling and schedule-mixture convexity** (`Section 3`, `Section 4`):
   prediction error $\varepsilon_{\mathrm{pred}}(\pi)$, uniform-subset exchangeability, the exact
   decoupling identity separating prediction error from intrinsic parallel sampling error, and the
   schedule-mixture convexity lower bound.

## Main declarations

- Training objective and prediction error: `maskProjRestrict`, `trainingObjectiveReal`,
  `negLogProb`, `expectedNegLogLik`, `expectedLogLik`, `condTokenKL`, `predErrorENNReal`,
  `predErrorReal`, `trainingObjectiveReal_le_trueMaskPredictor`,
  `trainingObjectiveReal_eq_trueMaskPredictor_iff`, `expectedNegLogLik_trueMaskPredictor_le`,
  `expectedLogLik_le_trueMaskPredictor`.
- Decoupling and schedule-mixture convexity: `HasUniformBatchExchangeability`,
  `klDiv_condSampleDist_eq_add`, `decoupling_eq_ennreal`, `decoupling_eq_real_sum`,
  `decoupling_eq_real`, `klDiv_marginalSampleDist_le`, `toReal_klDiv_marginalSampleDist_le`.

## Source correspondence

In `arXiv:2602.20126`:
- `problem.tex`: `trainingObjectiveReal`, `expectedNegLogLik`,
  `expectedLogLik`, `trainingObjectiveReal_le_trueMaskPredictor`,
  `trainingObjectiveReal_eq_trueMaskPredictor_iff`, `expectedNegLogLik_trueMaskPredictor_le`,
  `expectedLogLik_le_trueMaskPredictor`.
- `results.tex` (`\label{eq:estimate}` and Jensen mixture bound): `predErrorENNReal`,
  `predErrorReal`, `klDiv_marginalSampleDist_le`, `toReal_klDiv_marginalSampleDist_le`.
- `analysis.tex`, `proof-TC.tex`, and `proof-aux.tex`: `HasUniformBatchExchangeability`,
  `klDiv_condSampleDist_eq_add`, `decoupling_eq_ennreal`, `decoupling_eq_real`, and
  `decoupling_eq_real_sum`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2602_20126

private lemma tsum_pmf_eq_sum {α : Type*} (p : PMF α) {s : Finset α}
    (hs : p.support ⊆ s) (f : α → ℝ≥0∞) : (∑' a, p a * f a) = ∑ a ∈ s, p a * f a :=
  tsum_eq_sum fun a ha ↦ by simp [(p.apply_eq_zero_iff a).mpr fun hm ↦ ha (hs hm)]

private lemma toReal_tsum_pmf_eq_sum {α : Type*} (p : PMF α) {s : Finset α}
    (hs : p.support ⊆ s) (f : α → ℝ≥0∞) (hf : ∀ a ∈ s, f a ≠ ⊤) :
    (∑' a, p a * f a).toReal = ∑ a ∈ s, (p a).toReal * (f a).toReal := by
  rw [tsum_pmf_eq_sum p hs f, ENNReal.toReal_sum fun a ha ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top p a) (hf a ha)]
  exact Finset.sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

private lemma tsum_pmf_real_eq_sum {α : Type*} (p : PMF α) {s : Finset α}
    (hs : p.support ⊆ s) (f : α → ℝ) : (∑' a, (p a).toReal * f a) = ∑ a ∈ s, (p a).toReal * f a :=
  tsum_eq_sum fun a ha ↦ by simp [(p.apply_eq_zero_iff a).mpr fun hm ↦ ha (hs hm)]

/-! ### 6. Training Objective, Optimality of $p^\star$, Decoupling, and Mixture Convexity -/

section TrainingObjectiveAndDecoupling

variable {L : ℕ} {X : Type*}

/-- Partially masked sequence with unmasked values `z : ↥U → X` on $U$ and `none` outside $U$. -/
def maskProjRestrict (U : Finset (Fin L)) (z : ↥U → X) : Fin L → Option X :=
  fun j ↦ if hj : j ∈ U then some (z ⟨j, hj⟩) else none

/-- Unfolding formula for `maskProjRestrict`. -/
lemma maskProjRestrict_def (U : Finset (Fin L)) (z : ↥U → X) :
    maskProjRestrict U z = fun j ↦ if hj : j ∈ U then some (z ⟨j, hj⟩) else none := rfl

/-- Evaluating `maskProjRestrict U` at `U.restrict x` recovers `maskProj U x`. -/
@[simp, grind =]
lemma maskProjRestrict_restrict (U : Finset (Fin L)) (x : Fin L → X) :
    maskProjRestrict U (U.restrict x) = maskProj U x := by
  funext j; by_cases hj : j ∈ U <;> simp [maskProjRestrict, hj]

/-- Masked log-likelihood training objective $\mathcal{L}_{\mathrm{train}}(\widehat{p}; \pi)$. -/
noncomputable def trainingObjectiveReal [Fintype X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) : ℝ :=
  ∑' S, (π S).toReal * ∑ x : Fin L → X, (pData x).toReal *
    ∑ k ∈ Finset.range S.length,
      (((S.getD k ∅).card : ℝ) / (L : ℝ)) *
        ((L : ℝ) / ((cumulMasked S k).card : ℝ)) *
        ∑ i ∈ cumulMasked S k,
          Real.log (pHat i (maskProj (cumulUnmasked S k) x) (x i)).toReal

/-- Unfolding formula for `trainingObjectiveReal`. -/
lemma trainingObjectiveReal_def [Fintype X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) :
    trainingObjectiveReal pData pHat π =
      ∑' S, (π S).toReal * ∑ x : Fin L → X, (pData x).toReal *
        ∑ k ∈ Finset.range S.length,
          (((S.getD k ∅).card : ℝ) / (L : ℝ)) *
            ((L : ℝ) / ((cumulMasked S k).card : ℝ)) *
            ∑ i ∈ cumulMasked S k,
              Real.log (pHat i (maskProj (cumulUnmasked S k) x) (x i)).toReal := rfl

/-- Extended-real negative log-probability $-\log q \in [0, \infty]$ with $-\log 0 = \top$. -/
noncomputable def negLogProb (q : ℝ≥0∞) : ℝ≥0∞ :=
  if q = 0 then ⊤ else ENNReal.ofReal (-Real.log q.toReal)

/-- Unfolding formula for `negLogProb`. -/
lemma negLogProb_def (q : ℝ≥0∞) :
    negLogProb q = if q = 0 then ⊤ else ENNReal.ofReal (-Real.log q.toReal) := rfl

private lemma toReal_negLogProb {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq1 : q ≤ 1) :
    (negLogProb q).toReal = -Real.log q.toReal := by
  rw [negLogProb_def, ite_eq_right hq0, ENNReal.toReal_ofReal]
  exact neg_nonneg.mpr (Real.log_nonpos
    (ENNReal.toReal_pos hq0 (ne_top_of_le_ne_top ENNReal.one_ne_top hq1)).le
    (ENNReal.toReal_mono ENNReal.one_ne_top hq1))

private lemma negLogProb_ne_top_iff {q : ℝ≥0∞} : negLogProb q ≠ ⊤ ↔ q ≠ 0 := by
  rw [negLogProb_def]; split_ifs with hq <;> simp [hq]

/-- Expected negative log-likelihood (cross-entropy) of mask predictor $\widehat{p}$ under
data distribution $p_{\mathrm{data}}$ and unmasking schedule $\pi$, taking values in
$[0, \infty]$ so zero-probability predictions evaluate to $\top$. -/
noncomputable def expectedNegLogLik [Fintype X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) : ℝ≥0∞ :=
  ∑' S, π S * ∑ x : Fin L → X, pData x *
    ∑ k ∈ Finset.range S.length,
      (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) *
        ∑ i ∈ cumulMasked S k,
          negLogProb (pHat i (maskProj (cumulUnmasked S k) x) (x i))

/-- Unfolding formula for `expectedNegLogLik`. -/
lemma expectedNegLogLik_def [Fintype X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) :
    expectedNegLogLik pData pHat π =
      ∑' S, π S * ∑ x : Fin L → X, pData x *
        ∑ k ∈ Finset.range S.length,
          (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) *
            ∑ i ∈ cumulMasked S k,
              negLogProb (pHat i (maskProj (cumulUnmasked S k) x) (x i)) := rfl

/-- Expected masked log-likelihood of mask predictor $\widehat{p}$ in `EReal` (`[-∞, 0]`),
defined as `-expectedNegLogLik pData pHat π`. -/
noncomputable def expectedLogLik [Fintype X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) : EReal :=
  -(expectedNegLogLik pData pHat π : EReal)

/-- Unfolding formula for `expectedLogLik`. -/
lemma expectedLogLik_def [Fintype X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) :
    expectedLogLik pData pHat π = -(expectedNegLogLik pData pHat π : EReal) := rfl

/-- Expected conditional KL divergence
$\mathbb{E}_{z \sim p_{X_U}}[D(p_{X_i \mid X_U}(\cdot \mid z) \Vert
\widehat{p}_i(\cdot \mid \mathcal{P}_U(z)))]$
of coordinate $i$ given unmasked set $U$. -/
noncomputable def condTokenKL [Fintype X] [MeasurableSpace X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (U : Finset (Fin L)) (i : Fin L) : ℝ≥0∞ :=
  ∑ z : ↥U → X, pData.map U.restrict z *
    if hz : pData.map U.restrict z ≠ 0 then
      klDiv (condMarginalPMF pData U z hz i).toMeasure
        (pHat i (maskProjRestrict U z)).toMeasure
    else 0

/-- Unfolding formula for `condTokenKL`. -/
lemma condTokenKL_def [Fintype X] [MeasurableSpace X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (U : Finset (Fin L)) (i : Fin L) :
    condTokenKL pData pHat U i =
      ∑ z : ↥U → X, pData.map U.restrict z *
        if hz : pData.map U.restrict z ≠ 0 then
          klDiv (condMarginalPMF pData U z hz i).toMeasure
            (pHat i (maskProjRestrict U z)).toMeasure
        else 0 := rfl

private lemma condMarginalPMF_support_subset
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (U : Finset (Fin L)) (i : Fin L)
    (hsupp : ∀ x : Fin L → X, pData x ≠ 0 → pHat i (maskProj U x) (x i) ≠ 0)
    (z : ↥U → X) (hz : pData.map U.restrict z ≠ 0) :
    (condMarginalPMF pData U z hz i).support ⊆ (pHat i (maskProjRestrict U z)).support := by
  classical
  intro a ha
  rw [PMF.mem_support_iff, condMarginalPMF_def, PMF.map_apply] at ha
  obtain ⟨x, hx_fib, rfl⟩ : ∃ x, pData.fiberCond U.restrict z hz x ≠ 0 ∧ a = x i := by
    by_contra! hall; refine ha (tsum_eq_zero_iff.mpr fun x ↦ ?_)
    by_cases hax : a = x i
    · by_cases hfib : pData.fiberCond U.restrict z hz x = 0
      · simp [hax, hfib]
      · exact absurd hax (hall x hfib)
    · exact ite_eq_right hax
  rw [pmf_fiberCond_apply_eq] at hx_fib
  by_cases hxz : U.restrict x = z
  · rw [ite_eq_left hxz] at hx_fib
    rw [PMF.mem_support_iff, ← hxz, maskProjRestrict_restrict]
    exact hsupp x (left_ne_zero_of_mul hx_fib)
  · exact absurd (ite_eq_right hxz) hx_fib

/-- Finiteness characterization for `condTokenKL`: `condTokenKL pData pHat U i ≠ ⊤` iff
$\widehat{p}_i(x_i \mid \mathcal{P}_U(x)) > 0$ for every $x$ in the support of
$p_{\mathrm{data}}$. -/
theorem condTokenKL_ne_top_iff [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (U : Finset (Fin L)) (i : Fin L) :
    condTokenKL pData pHat U i ≠ ⊤ ↔
      ∀ x : Fin L → X, pData x ≠ 0 → pHat i (maskProj U x) (x i) ≠ 0 := by
  classical
  refine ⟨fun hne x hx ↦ ?_, fun hsupp ↦ ?_⟩
  · let z := U.restrict x
    have hz : pData.map U.restrict z ≠ 0 := by
      intro h0; have hle := pmf_le_map pData U.restrict x
      rw [h0, nonpos_iff_eq_zero] at hle; exact hx hle
    have hterm : pData.map U.restrict z *
        (if hz' : pData.map U.restrict z ≠ 0 then
          klDiv (condMarginalPMF pData U z hz' i).toMeasure
            (pHat i (maskProjRestrict U z)).toMeasure
        else 0) ≠ ⊤ := by
      intro htop; apply hne; rw [condTokenKL_def]
      exact ENNReal.sum_eq_top.mpr ⟨z, Finset.mem_univ z, htop⟩
    rw [dite_eq_left hz] at hterm
    have hkl : klDiv (condMarginalPMF pData U z hz i).toMeasure
        (pHat i (maskProjRestrict U z)).toMeasure ≠ ⊤ :=
      fun htop ↦ hterm (ENNReal.mul_eq_top.mpr (Or.inl ⟨hz, htop⟩))
    have hmem : x i ∈ (condMarginalPMF pData U z hz i).support := by
      rw [PMF.mem_support_iff, condMarginalPMF_def]; intro h0
      have hle := pmf_le_map (pData.fiberCond U.restrict z hz) (fun w : Fin L → X ↦ w i) x
      rw [h0, nonpos_iff_eq_zero, pmf_fiberCond_apply_eq, ite_eq_left rfl, mul_eq_zero] at hle
      exact hx (hle.resolve_right (ENNReal.inv_ne_zero.mpr (PMF.apply_ne_top _ z)))
    simpa [z] using (PMF.mem_support_iff _ (x i)).mp (((klDiv_pmf_ne_top_iff _ _).mp hkl) hmem)
  · rw [condTokenKL_def]
    refine ENNReal.sum_ne_top.mpr fun z _ ↦ ?_
    split_ifs with hz
    · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ z)
        ((klDiv_pmf_ne_top_iff _ _).mpr (condMarginalPMF_support_subset pData pHat U i hsupp z hz))
    · simp

/-- Real-valued expectation formula for `condTokenKL`. -/
theorem toReal_condTokenKL [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (U : Finset (Fin L)) (i : Fin L)
    (hsupp : ∀ x : Fin L → X, pData x ≠ 0 → pHat i (maskProj U x) (x i) ≠ 0) :
    (condTokenKL pData pHat U i).toReal =
      ∑ x : Fin L → X, (pData x).toReal *
        Real.log ((trueMaskPredictor pData i (maskProj U x) (x i)).toReal /
          (pHat i (maskProj U x) (x i)).toReal) := by
  classical
  rw [condTokenKL_def, ENNReal.toReal_sum]
  · have hterm : ∀ z : ↥U → X,
        (pData.map U.restrict z *
          if hz : pData.map U.restrict z ≠ 0 then
            klDiv (condMarginalPMF pData U z hz i).toMeasure
              (pHat i (maskProjRestrict U z)).toMeasure
          else 0).toReal =
        ∑ x : Fin L → X, if U.restrict x = z then
          (pData x).toReal *
            Real.log ((trueMaskPredictor pData i (maskProj U x) (x i)).toReal /
              (pHat i (maskProj U x) (x i)).toReal)
        else 0 := by
      intro z; by_cases hz : pData.map U.restrict z ≠ 0
      · rw [dite_eq_left hz, ENNReal.toReal_mul,
          toReal_klDiv_pmf_eq_sum_log (condMarginalPMF_support_subset pData pHat U i hsupp z hz),
          Finset.mul_sum]
        have ha_eq : ∀ a : X,
            (pData.map U.restrict z).toReal * ((condMarginalPMF pData U z hz i a).toReal *
              Real.log ((condMarginalPMF pData U z hz i a).toReal /
                (pHat i (maskProjRestrict U z) a).toReal)) =
            ∑ x : Fin L → X, if U.restrict x = z ∧ x i = a then
              (pData x).toReal *
                Real.log ((trueMaskPredictor pData i (maskProj U x) (x i)).toReal /
                  (pHat i (maskProj U x) (x i)).toReal)
            else 0 := by
          intro a
          have hprob_enn : pData.map U.restrict z * condMarginalPMF pData U z hz i a =
              ∑ x : Fin L → X, if U.restrict x = z ∧ x i = a then pData x else 0 := by
            rw [condMarginalPMF_def, PMF.map_apply (fun x : Fin L → X ↦ x i),
              ← ENNReal.tsum_mul_left, tsum_fintype]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hxz : U.restrict x = z
            · by_cases hax : a = x i
              · rw [ite_eq_left hax, ite_eq_left ⟨hxz, hax.symm⟩, pmf_fiberCond_apply_eq,
                  ite_eq_left hxz, mul_left_comm,
                  ENNReal.mul_inv_cancel hz (PMF.apply_ne_top _ z), mul_one]
              · simp [hax, show ¬ (U.restrict x = z ∧ x i = a) from fun h ↦ hax h.2.symm]
            · simp [hxz]
          have hprob : (pData.map U.restrict z).toReal *
              (condMarginalPMF pData U z hz i a).toReal =
              ∑ x : Fin L → X, if U.restrict x = z ∧ x i = a then (pData x).toReal else 0 := by
            rw [← ENNReal.toReal_mul, congrArg ENNReal.toReal hprob_enn,
              ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> simp
          rw [← mul_assoc, hprob, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hcond : U.restrict x = z ∧ x i = a
          · rw [ite_eq_left hcond, ite_eq_left hcond]
            have hz' : pData.map U.restrict (U.restrict x) ≠ 0 := by rwa [hcond.1]
            have hy' : pData.map (maskProj U) (maskProj U x) ≠ 0 := by
              rwa [map_maskProj_eq_map_restrict]
            have hcm : condMarginalPMF pData U z hz i a =
                trueMaskPredictor pData i (maskProj U x) (x i) := by
              have hsubst : condMarginalPMF pData U z hz i =
                  condMarginalPMF pData U (U.restrict x) hz' i := by cases hcond.1; rfl
              rw [hsubst, ← (trueMaskPredictor_maskProj pData U x i).1 hy' hz', hcond.2]
            have hph : pHat i (maskProjRestrict U z) a = pHat i (maskProj U x) (x i) := by
              rw [← hcond.1, maskProjRestrict_restrict, hcond.2]
            rw [hcm, hph]
          · simp [hcond]
        simp_rw [ha_eq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hxz : U.restrict x = z
        · rw [ite_eq_left hxz, Finset.sum_eq_single (x i)]
          · rw [ite_eq_left ⟨hxz, rfl⟩]
          · intro a _ hne; exact ite_eq_right fun h ↦ hne h.2.symm
          · intro hnot; exact absurd (Finset.mem_univ (x i)) hnot
        · rw [ite_eq_right hxz]
          exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ hxz h.1
      · rw [dite_eq_right hz, mul_zero, ENNReal.toReal_zero]
        push Not at hz
        symm; refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hxz : U.restrict x = z
        · have hle := pmf_le_map pData U.restrict x
          rw [hxz, hz, nonpos_iff_eq_zero] at hle; simp [hle]
        · exact ite_eq_right hxz
    simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (U.restrict x)]
    · rw [ite_eq_left rfl]
    · intro z _ hne; exact ite_eq_right fun h ↦ hne h.symm
    · intro hnot; exact absurd (Finset.mem_univ (U.restrict x)) hnot
  · intro z _; split_ifs with hz
    · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ z)
        ((klDiv_pmf_ne_top_iff _ _).mpr (condMarginalPMF_support_subset pData pHat U i hsupp z hz))
    · simp

private lemma toReal_condTokenKL_eq_sub [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (U : Finset (Fin L)) (i : Fin L)
    (hsupp : ∀ x : Fin L → X, pData x ≠ 0 → pHat i (maskProj U x) (x i) ≠ 0) :
    (condTokenKL pData pHat U i).toReal =
      (∑ x : Fin L → X, (pData x).toReal *
        Real.log (trueMaskPredictor pData i (maskProj U x) (x i)).toReal) -
      (∑ x : Fin L → X, (pData x).toReal *
        Real.log (pHat i (maskProj U x) (x i)).toReal) := by
  rw [toReal_condTokenKL pData pHat U i hsupp, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : pData x = 0
  · simp [hx]
  · have h1 := (ENNReal.toReal_pos (trueMaskPredictor_ne_zero_of_support hx U i)
      (PMF.apply_ne_top _ _)).ne'
    have h2 := (ENNReal.toReal_pos (hsupp x hx) (PMF.apply_ne_top _ _)).ne'
    rw [Real.log_div h1 h2, mul_sub]

/-- `condTokenKL pData pHat U i = 0` iff $\widehat{p}_i(\cdot \mid \mathcal{P}_U(x))$ agrees with
$p_i^\star(\cdot \mid \mathcal{P}_U(x))$ on every sequence $x$ in the support of
$p_{\mathrm{data}}$. -/
theorem condTokenKL_eq_zero_iff [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (U : Finset (Fin L)) (i : Fin L) :
    condTokenKL pData pHat U i = 0 ↔
      ∀ x : Fin L → X, pData x ≠ 0 →
        pHat i (maskProj U x) = trueMaskPredictor pData i (maskProj U x) := by
  classical
  refine ⟨fun h0 x hx ↦ ?_, fun hall ↦ ?_⟩
  · let z := U.restrict x
    have hz : pData.map U.restrict z ≠ 0 := by
      intro hzero; have hle := pmf_le_map pData U.restrict x
      rw [hzero, nonpos_iff_eq_zero] at hle; exact hx hle
    have hterm : pData.map U.restrict z *
        (if hz' : pData.map U.restrict z ≠ 0 then
          klDiv (condMarginalPMF pData U z hz' i).toMeasure
            (pHat i (maskProjRestrict U z)).toMeasure
        else 0) = 0 := Finset.sum_eq_zero_iff.mp h0 z (Finset.mem_univ z)
    rw [dite_eq_left hz, mul_eq_zero] at hterm
    have hmeas := (klDiv_eq_zero_iff).mp (hterm.resolve_left hz)
    have hy : pData.map (maskProj U) (maskProj U x) ≠ 0 := by
      rwa [map_maskProj_eq_map_restrict]
    rw [(trueMaskPredictor_maskProj pData U x i).1 hy hz]
    change pHat i (maskProjRestrict U z) = condMarginalPMF pData U z hz i
    ext a
    simpa [Measure.real, PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a),
      ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ a) (PMF.apply_ne_top _ a)] using
      (congrFun (congrArg Measure.real hmeas) {a}).symm
  · rw [condTokenKL_def]; refine Finset.sum_eq_zero fun z _ ↦ ?_
    split_ifs with hz
    · have hz_sum := hz; rw [PMF.map_apply] at hz_sum
      obtain ⟨x, hx, hxz⟩ : ∃ x, pData x ≠ 0 ∧ z = U.restrict x := by
        by_contra! hall; refine hz_sum (tsum_eq_zero_iff.mpr fun x ↦ ?_)
        by_cases hpx : pData x = 0
        · simp [hpx]
        · exact ite_eq_right (hall x hpx)
      have hz' : pData.map U.restrict (U.restrict x) ≠ 0 := by rwa [← hxz]
      have hy' : pData.map (maskProj U) (maskProj U x) ≠ 0 := by
        rwa [map_maskProj_eq_map_restrict]
      have heq_pmf : pHat i (maskProjRestrict U z) = condMarginalPMF pData U z hz i := by
        have hsubst : condMarginalPMF pData U z hz i =
            condMarginalPMF pData U (U.restrict x) hz' i := by cases hxz; rfl
        rw [hsubst, ← (trueMaskPredictor_maskProj pData U x i).1 hy' hz', hxz,
          maskProjRestrict_restrict, hall x hx]
      rw [heq_pmf, klDiv_self, mul_zero]
    · simp

/-- Prediction error $\varepsilon_{\mathrm{pred}}(\pi)$ in $[0, \infty]$ measuring the
expected KL suboptimality of $\widehat{p}$ relative to $p^\star$ along schedule $\pi$. -/
noncomputable def predErrorENNReal [Fintype X] [MeasurableSpace X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) : ℝ≥0∞ :=
  ∑' S, π S * ∑ k ∈ Finset.range S.length,
    (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) *
      ∑ i ∈ cumulMasked S k, condTokenKL pData pHat (cumulUnmasked S k) i

/-- Unfolding formula for `predErrorENNReal`. -/
lemma predErrorENNReal_def [Fintype X] [MeasurableSpace X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) :
    predErrorENNReal pData pHat π =
      ∑' S, π S * ∑ k ∈ Finset.range S.length,
        (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) *
          ∑ i ∈ cumulMasked S k, condTokenKL pData pHat (cumulUnmasked S k) i := rfl

/-- Real-valued prediction error $\varepsilon_{\mathrm{pred}}(\pi) \in \mathbb{R}$. -/
noncomputable def predErrorReal [Fintype X] [MeasurableSpace X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) : ℝ :=
  (predErrorENNReal pData pHat π).toReal

/-- Unfolding formula for `predErrorReal`. -/
lemma predErrorReal_def [Fintype X] [MeasurableSpace X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) :
    predErrorReal pData pHat π = (predErrorENNReal pData pHat π).toReal := rfl

/-- Under the optimal mask predictor $p^\star$, the prediction error vanishes identically for every
schedule $\pi$. -/
@[simp, grind =]
theorem predErrorENNReal_trueMaskPredictor [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (π : PMF (List (Finset (Fin L)))) :
    predErrorENNReal pData (trueMaskPredictor pData) π = 0 := by
  rw [predErrorENNReal_def]; refine tsum_eq_zero_iff.mpr fun S ↦ ?_
  suffices h0 : (∑ k ∈ Finset.range S.length,
      (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) *
        ∑ i ∈ cumulMasked S k,
          condTokenKL pData (trueMaskPredictor pData) (cumulUnmasked S k) i) = 0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  suffices h1 : (∑ i ∈ cumulMasked S k,
      condTokenKL pData (trueMaskPredictor pData) (cumulUnmasked S k) i) = 0 by rw [h1, mul_zero]
  exact Finset.sum_eq_zero fun i _ ↦ (condTokenKL_eq_zero_iff _ _ _ _).mpr fun _ _ ↦ rfl

/-- Under the optimal mask predictor $p^\star$, the real-valued prediction error vanishes
identically for every schedule $\pi$. -/
@[simp, grind =]
theorem predErrorReal_trueMaskPredictor [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (π : PMF (List (Finset (Fin L)))) :
    predErrorReal pData (trueMaskPredictor pData) π = 0 := by simp [predErrorReal]

private lemma batch_weight_ne_zero_and_ne_top {S : List (Finset (Fin L))}
    (hpart : IsPartitionOf Finset.univ S) {k : ℕ} (hk : k < S.length) :
    (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) ≠ 0 ∧
      (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) ≠ ⊤ := by
  have hne1 : ((S.getD k ∅).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (nonempty_getD_of_isPartitionOf hpart hk).card_pos.ne'
  have hne2 : ((cumulMasked S k).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (nonempty_cumulMasked_of_isPartitionOf hpart hk).card_pos.ne'
  exact ⟨ENNReal.div_ne_zero.mpr ⟨hne1, ENNReal.natCast_ne_top _⟩,
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hne2⟩

private lemma length_pos_of_isPartitionOf_univ {S : List (Finset (Fin L))}
    (hpart : IsPartitionOf Finset.univ S) {k : ℕ} (hk : k < S.length) : (L : ℝ) ≠ 0 := by
  have hcard_le : (S[k]).card ≤ L := (Finset.card_le_univ _).trans_eq (Fintype.card_fin L)
  have hpos : 0 < (S[k]).card := (hpart.1 S[k] (List.getElem_mem hk)).card_pos
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma predError_schedule_ne_top [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    {S : List (Finset (Fin L))} (hpart : IsPartitionOf Finset.univ S)
    (hsupp : ∀ k ∈ Finset.range S.length, ∀ i ∈ cumulMasked S k,
      ∀ x : Fin L → X, pData x ≠ 0 → pHat i (maskProj (cumulUnmasked S k) x) (x i) ≠ 0) :
    (∑ k ∈ Finset.range S.length,
      (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) *
        ∑ i ∈ cumulMasked S k, condTokenKL pData pHat (cumulUnmasked S k) i) ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun k hk ↦ ENNReal.mul_ne_top
    (batch_weight_ne_zero_and_ne_top hpart (Finset.mem_range.mp hk)).2
    (ENNReal.sum_ne_top.mpr fun i hi ↦ (condTokenKL_ne_top_iff _ _ _ _).mpr (hsupp k hk i hi))

private lemma toReal_predError_schedule [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    {S : List (Finset (Fin L))} (hpart : IsPartitionOf Finset.univ S)
    (hsupp : ∀ k ∈ Finset.range S.length, ∀ i ∈ cumulMasked S k,
      ∀ x : Fin L → X, pData x ≠ 0 → pHat i (maskProj (cumulUnmasked S k) x) (x i) ≠ 0) :
    (∑ k ∈ Finset.range S.length,
      (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) *
        ∑ i ∈ cumulMasked S k, condTokenKL pData pHat (cumulUnmasked S k) i).toReal =
    ∑ k ∈ Finset.range S.length,
      (((S.getD k ∅).card : ℝ) / ((cumulMasked S k).card : ℝ)) *
        ∑ i ∈ cumulMasked S k, (condTokenKL pData pHat (cumulUnmasked S k) i).toReal := by
  rw [ENNReal.toReal_sum (fun k hk ↦ ENNReal.mul_ne_top
    (batch_weight_ne_zero_and_ne_top hpart (Finset.mem_range.mp hk)).2
    (ENNReal.sum_ne_top.mpr fun i hi ↦ (condTokenKL_ne_top_iff _ _ _ _).mpr (hsupp k hk i hi)))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun i hi ↦ (condTokenKL_ne_top_iff _ _ _ _).mpr (hsupp k hk i hi))]

/-- Finiteness characterization for `predErrorENNReal` on schedules supported on partitions of
`Finset.univ`. -/
theorem predErrorENNReal_ne_top_iff [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) (hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S) :
    predErrorENNReal pData pHat π ≠ ⊤ ↔
      ∀ S ∈ π.support, ∀ k ∈ Finset.range S.length, ∀ i ∈ cumulMasked S k,
        ∀ x : Fin L → X, pData x ≠ 0 → pHat i (maskProj (cumulUnmasked S k) x) (x i) ≠ 0 := by
  have hπ_fin := finite_support_of_isPartitionOf hπ
  rw [predErrorENNReal_def, tsum_pmf_eq_sum π (fun _ h ↦ hπ_fin.mem_toFinset.mpr h)]
  refine ⟨fun hne S hS k hk i hi x hx ↦ ?_, fun hsupp ↦ ?_⟩
  · have hkl_ne : condTokenKL pData pHat (cumulUnmasked S k) i ≠ ⊤ := by
      intro htop; apply hne
      refine ENNReal.sum_eq_top.mpr ⟨S, hπ_fin.mem_toFinset.mpr hS,
        ENNReal.mul_eq_top.mpr (Or.inl ⟨hS, ?_⟩)⟩
      refine ENNReal.sum_eq_top.mpr ⟨k, hk, ENNReal.mul_eq_top.mpr (Or.inl
        ⟨(batch_weight_ne_zero_and_ne_top (hπ S hS) (Finset.mem_range.mp hk)).1, ?_⟩)⟩
      exact ENNReal.sum_eq_top.mpr ⟨i, hi, htop⟩
    exact (condTokenKL_ne_top_iff pData pHat (cumulUnmasked S k) i).mp hkl_ne x hx
  · refine ENNReal.sum_ne_top.mpr fun S hS ↦ ENNReal.mul_ne_top (PMF.apply_ne_top π S) ?_
    have hS_supp := hπ_fin.mem_toFinset.mp hS
    exact predError_schedule_ne_top pData pHat (hπ S hS_supp) (hsupp S hS_supp)

/-- Exact identity relating `predErrorReal` to the difference of expected masked log-likelihoods
$\mathcal{L}_{\mathrm{train}}(p^\star; \pi) - \mathcal{L}_{\mathrm{train}}(\widehat{p}; \pi)$. -/
theorem predErrorReal_eq_sub [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) (hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S)
    (hsupp : ∀ S ∈ π.support, ∀ k ∈ Finset.range S.length, ∀ i ∈ cumulMasked S k,
      ∀ x : Fin L → X, pData x ≠ 0 → pHat i (maskProj (cumulUnmasked S k) x) (x i) ≠ 0) :
    predErrorReal pData pHat π =
      trainingObjectiveReal pData (trueMaskPredictor pData) π -
        trainingObjectiveReal pData pHat π := by
  have hπ_fin := finite_support_of_isPartitionOf hπ
  have hsub_fin : π.support ⊆ hπ_fin.toFinset := fun _ h ↦ hπ_fin.mem_toFinset.mpr h
  rw [predErrorReal_def, predErrorENNReal_def, toReal_tsum_pmf_eq_sum π hsub_fin _ (fun S hS ↦
      predError_schedule_ne_top pData pHat (hπ S (hπ_fin.mem_toFinset.mp hS))
        (hsupp S (hπ_fin.mem_toFinset.mp hS))),
    trainingObjectiveReal_def, trainingObjectiveReal_def,
    tsum_pmf_real_eq_sum π hsub_fin, tsum_pmf_real_eq_sum π hsub_fin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS_supp := hπ_fin.mem_toFinset.mp hS
  have hpart := hπ S hS_supp
  rw [← mul_sub, toReal_predError_schedule pData pHat hpart (hsupp S hS_supp)]
  congr 1
  have hswap : ∀ p : MaskPredictor L X,
      (∑ x : Fin L → X, (pData x).toReal * ∑ k ∈ Finset.range S.length,
        (((S.getD k ∅).card : ℝ) / (L : ℝ)) * ((L : ℝ) / ((cumulMasked S k).card : ℝ)) *
          ∑ i ∈ cumulMasked S k, Real.log (p i (maskProj (cumulUnmasked S k) x) (x i)).toReal) =
      ∑ k ∈ Finset.range S.length,
        (((S.getD k ∅).card : ℝ) / ((cumulMasked S k).card : ℝ)) *
          ∑ i ∈ cumulMasked S k, ∑ x : Fin L → X, (pData x).toReal *
            Real.log (p i (maskProj (cumulUnmasked S k) x) (x i)).toReal := by
    intro p; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hL_ne := length_pos_of_isPartitionOf_univ hpart (Finset.mem_range.mp hk)
    have hwt : (((S.getD k ∅).card : ℝ) / (L : ℝ)) * ((L : ℝ) / ((cumulMasked S k).card : ℝ)) =
        ((S.getD k ∅).card : ℝ) / ((cumulMasked S k).card : ℝ) := by field_simp [hL_ne]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, mul_assoc (pData x).toReal, hwt]; ring
  rw [hswap (trueMaskPredictor pData), hswap pHat, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i hi ↦
    toReal_condTokenKL_eq_sub pData pHat (cumulUnmasked S k) i (hsupp S hS_supp k hk i hi))

/-- **Optimality of $p^\star$ for the training objective**: for any schedule $\pi$ supported on
partitions of `Finset.univ` and any mask predictor $\widehat{p}$ assigning positive probability to
observed tokens along $\pi$, $\mathcal{L}_{\mathrm{train}}(\widehat{p}; \pi) \le
\mathcal{L}_{\mathrm{train}}(p^\star; \pi)$. -/
theorem trainingObjectiveReal_le_trueMaskPredictor [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) (hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S)
    (hsupp : ∀ S ∈ π.support, ∀ k ∈ Finset.range S.length, ∀ i ∈ cumulMasked S k,
      ∀ x : Fin L → X, pData x ≠ 0 → pHat i (maskProj (cumulUnmasked S k) x) (x i) ≠ 0) :
    trainingObjectiveReal pData pHat π ≤
      trainingObjectiveReal pData (trueMaskPredictor pData) π := by
  have hnonneg : 0 ≤ predErrorReal pData pHat π := ENNReal.toReal_nonneg
  rw [predErrorReal_eq_sub pData pHat π hπ hsupp] at hnonneg; linarith

/-- **Unique optimality of $p^\star$**: equality $\mathcal{L}_{\mathrm{train}}(\widehat{p}; \pi) =
\mathcal{L}_{\mathrm{train}}(p^\star; \pi)$ holds iff
$\widehat{p}_i(\cdot \mid \mathcal{P}_{U^{(k)}}(x)) =
p_i^\star(\cdot \mid \mathcal{P}_{U^{(k)}}(x))$ for every reachable pair $(k, i)$ along $\pi$
and $x \in \mathrm{supp}(p_{\mathrm{data}})$. -/
theorem trainingObjectiveReal_eq_trueMaskPredictor_iff [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) (hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S)
    (hsupp : ∀ S ∈ π.support, ∀ k ∈ Finset.range S.length, ∀ i ∈ cumulMasked S k,
      ∀ x : Fin L → X, pData x ≠ 0 → pHat i (maskProj (cumulUnmasked S k) x) (x i) ≠ 0) :
    trainingObjectiveReal pData pHat π =
        trainingObjectiveReal pData (trueMaskPredictor pData) π ↔
      ∀ S ∈ π.support, ∀ k ∈ Finset.range S.length, ∀ i ∈ cumulMasked S k,
        ∀ x : Fin L → X, pData x ≠ 0 →
          pHat i (maskProj (cumulUnmasked S k) x) =
            trueMaskPredictor pData i (maskProj (cumulUnmasked S k) x) := by
  have hπ_fin := finite_support_of_isPartitionOf hπ
  have hfin := (predErrorENNReal_ne_top_iff pData pHat π hπ).mpr hsupp
  have hiff0 : trainingObjectiveReal pData pHat π =
      trainingObjectiveReal pData (trueMaskPredictor pData) π ↔
      trainingObjectiveReal pData (trueMaskPredictor pData) π -
        trainingObjectiveReal pData pHat π = 0 :=
    ⟨fun h ↦ by rw [h, sub_self], fun h ↦ (sub_eq_zero.mp h).symm⟩
  rw [hiff0, ← predErrorReal_eq_sub pData pHat π hπ hsupp, predErrorReal_def,
    ENNReal.toReal_eq_zero_iff, or_iff_left hfin, predErrorENNReal_def,
    tsum_pmf_eq_sum π (fun _ h ↦ hπ_fin.mem_toFinset.mpr h)]
  refine ⟨fun h0 S hS k hk i hi x hx ↦ ?_, fun hall ↦ ?_⟩
  · have hterm := Finset.sum_eq_zero_iff.mp h0 S (hπ_fin.mem_toFinset.mpr hS)
    have hk_term := Finset.sum_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hS) k hk
    have hw := (batch_weight_ne_zero_and_ne_top (hπ S hS) (Finset.mem_range.mp hk)).1
    have hi_term := Finset.sum_eq_zero_iff.mp ((mul_eq_zero.mp hk_term).resolve_left hw) i hi
    exact (condTokenKL_eq_zero_iff pData pHat (cumulUnmasked S k) i).mp hi_term x hx
  · refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hS_supp := hπ_fin.mem_toFinset.mp hS
    suffices h1 : (∑ k ∈ Finset.range S.length,
        (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) *
          ∑ i ∈ cumulMasked S k, condTokenKL pData pHat (cumulUnmasked S k) i) = 0 by
      rw [h1, mul_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    suffices h2 : (∑ i ∈ cumulMasked S k, condTokenKL pData pHat (cumulUnmasked S k) i) = 0 by
      rw [h2, mul_zero]
    exact Finset.sum_eq_zero fun i hi ↦
      (condTokenKL_eq_zero_iff _ _ _ _).mpr (hall S hS_supp k hk i hi)

/-- Unconditional optimality of $p^\star$ for `expectedNegLogLik` over all mask predictors
(including those assigning zero probability to observed tokens, where `expectedNegLogLik = ⊤`). -/
theorem expectedNegLogLik_trueMaskPredictor_le [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) (hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S) :
    expectedNegLogLik pData (trueMaskPredictor pData) π ≤ expectedNegLogLik pData pHat π := by
  by_cases hsupp : ∀ S ∈ π.support, ∀ k ∈ Finset.range S.length, ∀ i ∈ cumulMasked S k,
      ∀ x : Fin L → X, pData x ≠ 0 → pHat i (maskProj (cumulUnmasked S k) x) (x i) ≠ 0
  · have hπ_fin := finite_support_of_isPartitionOf hπ
    have hsub_fin : π.support ⊆ hπ_fin.toFinset := fun _ h ↦ hπ_fin.mem_toFinset.mpr h
    have hfin_of : ∀ p : MaskPredictor L X,
        (∀ S ∈ π.support, ∀ k ∈ Finset.range S.length, ∀ i ∈ cumulMasked S k,
          ∀ x : Fin L → X, pData x ≠ 0 → p i (maskProj (cumulUnmasked S k) x) (x i) ≠ 0) →
        expectedNegLogLik pData p π ≠ ⊤ ∧
          (expectedNegLogLik pData p π).toReal = -trainingObjectiveReal pData p π := by
      intro p hp
      have hx_ne : ∀ S ∈ π.support, ∀ x : Fin L → X, pData x * ∑ k ∈ Finset.range S.length,
          (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) *
            ∑ i ∈ cumulMasked S k,
              negLogProb (p i (maskProj (cumulUnmasked S k) x) (x i)) ≠ ⊤ := by
        intro S hS x; by_cases hx : pData x = 0
        · simp [hx]
        · exact ENNReal.mul_ne_top (PMF.apply_ne_top pData x) (ENNReal.sum_ne_top.mpr fun k hk ↦
            ENNReal.mul_ne_top
              (batch_weight_ne_zero_and_ne_top (hπ S hS) (Finset.mem_range.mp hk)).2
              (ENNReal.sum_ne_top.mpr fun i hi ↦
                negLogProb_ne_top_iff.mpr (hp S hS k hk i hi x hx)))
      have hS_ne : ∀ S ∈ hπ_fin.toFinset,
          (∑ x : Fin L → X, pData x * ∑ k ∈ Finset.range S.length,
            (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) *
              ∑ i ∈ cumulMasked S k,
                negLogProb (p i (maskProj (cumulUnmasked S k) x) (x i))) ≠ ⊤ :=
        fun S hS ↦ ENNReal.sum_ne_top.mpr fun x _ ↦ hx_ne S (hπ_fin.mem_toFinset.mp hS) x
      have hne : expectedNegLogLik pData p π ≠ ⊤ := by
        rw [expectedNegLogLik_def, tsum_pmf_eq_sum π hsub_fin]
        exact ENNReal.sum_ne_top.mpr fun S hS ↦
          ENNReal.mul_ne_top (PMF.apply_ne_top π S) (hS_ne S hS)
      refine ⟨hne, ?_⟩
      rw [expectedNegLogLik_def, toReal_tsum_pmf_eq_sum π hsub_fin _ hS_ne,
        trainingObjectiveReal_def, tsum_pmf_real_eq_sum π hsub_fin, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hS_supp := hπ_fin.mem_toFinset.mp hS
      have hpart := hπ S hS_supp
      rw [← mul_neg, ENNReal.toReal_sum (fun x _ ↦ hx_ne S hS_supp x)]
      congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : pData x = 0
      · simp [hx]
      · rw [ENNReal.toReal_mul, ← mul_neg, ENNReal.toReal_sum (fun k hk ↦ ENNReal.mul_ne_top
          (batch_weight_ne_zero_and_ne_top hpart (Finset.mem_range.mp hk)).2
          (ENNReal.sum_ne_top.mpr fun i hi ↦
            negLogProb_ne_top_iff.mpr (hp S hS_supp k hk i hi x hx)))]
        congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hL_ne := length_pos_of_isPartitionOf_univ hpart (Finset.mem_range.mp hk)
        have hwt : (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)).toReal =
            (((S.getD k ∅).card : ℝ) / (L : ℝ)) * ((L : ℝ) / ((cumulMasked S k).card : ℝ)) := by
          rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
          field_simp [hL_ne]
        rw [ENNReal.toReal_mul, hwt, ← mul_neg, ENNReal.toReal_sum (fun i hi ↦
          negLogProb_ne_top_iff.mpr (hp S hS_supp k hk i hi x hx))]
        congr 1; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact toReal_negLogProb (hp S hS_supp k hk i hi x hx) (PMF.coe_le_one _ _)
    have h1 := hfin_of (trueMaskPredictor pData) fun _ _ _ _ _ _ x hx ↦
      trueMaskPredictor_ne_zero_of_support hx _ _
    have h2 := hfin_of pHat hsupp
    rw [← ENNReal.ofReal_toReal h1.1, ← ENNReal.ofReal_toReal h2.1, h1.2, h2.2]
    exact ENNReal.ofReal_le_ofReal
      (neg_le_neg (trainingObjectiveReal_le_trueMaskPredictor pData pHat π hπ hsupp))
  · push Not at hsupp; obtain ⟨S, hS, k, hk, i, hi, x, hx, hp0⟩ := hsupp
    have hterm : π S * ∑ x' : Fin L → X, pData x' * ∑ k' ∈ Finset.range S.length,
        (((S.getD k' ∅).card : ℝ≥0∞) / ((cumulMasked S k').card : ℝ≥0∞)) *
          ∑ i' ∈ cumulMasked S k',
            negLogProb (pHat i' (maskProj (cumulUnmasked S k') x') (x' i')) = ⊤ := by
      refine ENNReal.mul_eq_top.mpr (Or.inl ⟨hS, ?_⟩)
      refine ENNReal.sum_eq_top.mpr ⟨x, Finset.mem_univ x,
        ENNReal.mul_eq_top.mpr (Or.inl ⟨hx, ?_⟩)⟩
      refine ENNReal.sum_eq_top.mpr ⟨k, hk, ENNReal.mul_eq_top.mpr (Or.inl
        ⟨(batch_weight_ne_zero_and_ne_top (hπ S hS) (Finset.mem_range.mp hk)).1, ?_⟩)⟩
      exact ENNReal.sum_eq_top.mpr ⟨i, hi, by simp [negLogProb_def, hp0]⟩
    have htop : expectedNegLogLik pData pHat π = ⊤ := by
      rw [expectedNegLogLik_def]
      exact top_le_iff.mp (hterm ▸ le_tsum (fun S' ↦ π S' * ∑ x' : Fin L → X, pData x' *
        ∑ k' ∈ Finset.range S'.length,
          (((S'.getD k' ∅).card : ℝ≥0∞) / ((cumulMasked S' k').card : ℝ≥0∞)) *
            ∑ i' ∈ cumulMasked S' k',
              negLogProb (pHat i' (maskProj (cumulUnmasked S' k') x') (x' i'))) S)
    rw [htop]; exact le_top

/-- Unconditional optimality of $p^\star$ for `expectedLogLik` in `EReal`. -/
theorem expectedLogLik_le_trueMaskPredictor [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) (hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S) :
    expectedLogLik pData pHat π ≤ expectedLogLik pData (trueMaskPredictor pData) π := by
  rw [expectedLogLik_def, expectedLogLik_def]
  exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (expectedNegLogLik_trueMaskPredictor_le pData pHat π hπ))

/-- Uniform-subset exchangeability property of a randomized unmasking schedule $\pi$:
for any coordinate-context weight $f(i, U)$, the expected sum of $f(i, U^{(k)})$ over the
newly unmasked batch $i \in S^{(k)}$ equals the expected sum over all currently masked
positions $i \in M^{(k)}$ weighted by $|S^{(k)}| / |M^{(k)}|$. -/
def HasUniformBatchExchangeability {L : ℕ} (π : PMF (List (Finset (Fin L)))) : Prop :=
  ∀ f : Fin L → Finset (Fin L) → ℝ,
    ∑' S, (π S).toReal *
      (∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅, f i (cumulUnmasked S k)) =
    ∑' S, (π S).toReal *
      (∑ k ∈ Finset.range S.length,
        (((S.getD k ∅).card : ℝ) / ((cumulMasked S k).card : ℝ)) *
          ∑ i ∈ cumulMasked S k, f i (cumulUnmasked S k))

/-- Unfolding formula for `HasUniformBatchExchangeability`. -/
lemma hasUniformBatchExchangeability_def {L : ℕ} (π : PMF (List (Finset (Fin L)))) :
    HasUniformBatchExchangeability π =
      (∀ f : Fin L → Finset (Fin L) → ℝ,
        ∑' S, (π S).toReal *
          (∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅, f i (cumulUnmasked S k)) =
        ∑' S, (π S).toReal *
          (∑ k ∈ Finset.range S.length,
            (((S.getD k ∅).card : ℝ) / ((cumulMasked S k).card : ℝ)) *
              ∑ i ∈ cumulMasked S k, f i (cumulUnmasked S k))) := rfl

/-- Per-schedule KL decomposition: for any partition $S$ of `Finset.univ`,
$D(p_{\mathrm{data}} \Vert p_{Y_{\mathrm{out}}^S}) =
D(p_{\mathrm{data}} \Vert p_{\overline{Y}_{\mathrm{out}}^S}) +
\sum_{k=0}^{|S|-1} \sum_{i \in S^{(k)}}
\mathrm{condTokenKL}(p_{\mathrm{data}}, \widehat{p}, U^{(k)}, i)$. -/
theorem klDiv_condSampleDist_eq_add [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    {S : List (Finset (Fin L))} (hpart : IsPartitionOf Finset.univ S) :
    klDiv pData.toMeasure (condSampleDist pHat S).toMeasure =
      klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure +
        ∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅,
          condTokenKL pData pHat (cumulUnmasked S k) i := by
  by_cases hsupp : ∀ x : Fin L → X, pData x ≠ 0 → condSampleDist pHat S x ≠ 0
  · have hsub1 : pData.support ⊆ (condSampleDist pHat S).support := fun x hx ↦
      (PMF.mem_support_iff _ x).mpr (hsupp x ((PMF.mem_support_iff _ x).mp hx))
    have hsub2 : pData.support ⊆ (condSampleDist (trueMaskPredictor pData) S).support :=
      fun x hx ↦ (PMF.mem_support_iff _ x).mpr
        (pData_mem_support_idealSampleDist ((PMF.mem_support_iff _ x).mp hx) hpart)
    have hsupp_tok : ∀ k ∈ Finset.range S.length, ∀ i ∈ S.getD k ∅,
        ∀ x : Fin L → X, pData x ≠ 0 → pHat i (maskProj (cumulUnmasked S k) x) (x i) ≠ 0 := by
      intro k hk i hi x hx
      have hprod := hsupp x hx
      rw [condSampleDist_apply pHat hpart x, Finset.prod_ne_zero_iff] at hprod
      exact Finset.prod_ne_zero_iff.mp (hprod k hk) i hi
    have hne1 := (klDiv_pmf_ne_top_iff _ _).mpr hsub1
    have hne2 := (klDiv_pmf_ne_top_iff _ _).mpr hsub2
    have hne3 : (∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅,
        condTokenKL pData pHat (cumulUnmasked S k) i) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun k hk ↦ ENNReal.sum_ne_top.mpr fun i hi ↦
        (condTokenKL_ne_top_iff _ _ _ _).mpr (hsupp_tok k hk i hi)
    rw [← ENNReal.toReal_eq_toReal_iff' hne1 (ENNReal.add_ne_top.mpr ⟨hne2, hne3⟩),
      ENNReal.toReal_add hne2 hne3, toReal_klDiv_pmf_eq_sum_log hsub1,
      toReal_klDiv_pmf_eq_sum_log hsub2, ENNReal.toReal_sum (fun k hk ↦
        ENNReal.sum_ne_top.mpr fun i hi ↦ (condTokenKL_ne_top_iff _ _ _ _).mpr
          (hsupp_tok k hk i hi))]
    have hsum_tok :
        (∑ k ∈ Finset.range S.length,
          (∑ i ∈ S.getD k ∅, condTokenKL pData pHat (cumulUnmasked S k) i).toReal) =
        ∑ x : Fin L → X, (pData x).toReal *
          ∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅,
            Real.log ((trueMaskPredictor pData i (maskProj (cumulUnmasked S k) x) (x i)).toReal /
              (pHat i (maskProj (cumulUnmasked S k) x) (x i)).toReal) := by
      have h1 : ∀ k ∈ Finset.range S.length,
          (∑ i ∈ S.getD k ∅, condTokenKL pData pHat (cumulUnmasked S k) i).toReal =
          ∑ x : Fin L → X, (pData x).toReal * ∑ i ∈ S.getD k ∅,
            Real.log ((trueMaskPredictor pData i (maskProj (cumulUnmasked S k) x) (x i)).toReal /
              (pHat i (maskProj (cumulUnmasked S k) x) (x i)).toReal) := by
        intro k hk
        rw [ENNReal.toReal_sum (fun i hi ↦ (condTokenKL_ne_top_iff _ _ _ _).mpr
          (hsupp_tok k hk i hi))]
        have hsum_eq : (∑ i ∈ S.getD k ∅, (condTokenKL pData pHat (cumulUnmasked S k) i).toReal) =
            ∑ i ∈ S.getD k ∅, ∑ x : Fin L → X, (pData x).toReal *
              Real.log ((trueMaskPredictor pData i (maskProj (cumulUnmasked S k) x) (x i)).toReal /
                (pHat i (maskProj (cumulUnmasked S k) x) (x i)).toReal) :=
          Finset.sum_congr rfl fun i hi ↦
            toReal_condTokenKL pData pHat (cumulUnmasked S k) i (hsupp_tok k hk i hi)
        rw [hsum_eq, Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsum_tok, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : pData x = 0
    · simp [hx]
    · rw [← mul_add]; congr 1
      have hA := (ENNReal.toReal_pos hx (PMF.apply_ne_top _ _)).ne'
      have hB := (ENNReal.toReal_pos (hsupp x hx) (PMF.apply_ne_top _ _)).ne'
      have hC := (ENNReal.toReal_pos (pData_mem_support_idealSampleDist hx hpart)
        (PMF.apply_ne_top _ _)).ne'
      have hdiv : (pData x).toReal / (condSampleDist pHat S x).toReal =
          ((pData x).toReal / (condSampleDist (trueMaskPredictor pData) S x).toReal) *
            ((condSampleDist (trueMaskPredictor pData) S x).toReal /
              (condSampleDist pHat S x).toReal) := by field_simp [hB, hC]
      rw [hdiv, Real.log_mul (div_ne_zero hA hC) (div_ne_zero hC hB)]; congr 1
      have hprod_eq : (condSampleDist (trueMaskPredictor pData) S x).toReal /
          (condSampleDist pHat S x).toReal =
          ∏ k ∈ Finset.range S.length, ∏ i ∈ S.getD k ∅,
            ((trueMaskPredictor pData i (maskProj (cumulUnmasked S k) x) (x i)).toReal /
              (pHat i (maskProj (cumulUnmasked S k) x) (x i)).toReal) := by
        rw [condSampleDist_apply (trueMaskPredictor pData) hpart x,
          condSampleDist_apply pHat hpart x, ENNReal.toReal_prod, ENNReal.toReal_prod,
          ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_div_distrib]
      rw [hprod_eq, Real.log_prod]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Real.log_prod]; intro i hi
        exact div_ne_zero
          (ENNReal.toReal_pos (trueMaskPredictor_ne_zero_of_support hx _ i)
            (PMF.apply_ne_top _ _)).ne'
          (ENNReal.toReal_pos (hsupp_tok k hk i hi x hx) (PMF.apply_ne_top _ _)).ne'
      · intro k hk; exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ div_ne_zero
          (ENNReal.toReal_pos (trueMaskPredictor_ne_zero_of_support hx _ i)
            (PMF.apply_ne_top _ _)).ne'
          (ENNReal.toReal_pos (hsupp_tok k hk i hi x hx) (PMF.apply_ne_top _ _)).ne'
  · push Not at hsupp; obtain ⟨x, hx, h0⟩ := hsupp
    rw [klDiv_pmf_eq_top_of_not_ac hx h0]
    rw [condSampleDist_apply pHat hpart x, Finset.prod_eq_zero_iff] at h0
    obtain ⟨k, hk, hki⟩ := h0; obtain ⟨i, hi, hp0⟩ := Finset.prod_eq_zero_iff.mp hki
    have htok_top : condTokenKL pData pHat (cumulUnmasked S k) i = ⊤ := by
      by_contra hne; exact (condTokenKL_ne_top_iff pData pHat (cumulUnmasked S k) i).mp hne x hx hp0
    have hsum_top : (∑ k' ∈ Finset.range S.length, ∑ i' ∈ S.getD k' ∅,
        condTokenKL pData pHat (cumulUnmasked S k') i') = ⊤ :=
      ENNReal.sum_eq_top.mpr ⟨k, hk, ENNReal.sum_eq_top.mpr ⟨i, hi, htok_top⟩⟩
    rw [hsum_top, add_top]

/-- **Prediction-sampling decoupling identity** (`ℝ≥0∞` form): for any schedule
$\pi$ supported on partitions of `Finset.univ` with uniform batch exchangeability,
$\mathbb{E}_{S \sim \pi}[D(p_{\mathrm{data}} \Vert p_{Y_{\mathrm{out}}^S})] =
\mathbb{E}_{S \sim \pi}[D(p_{\mathrm{data}} \Vert p_{\overline{Y}_{\mathrm{out}}^S})] +
\varepsilon_{\mathrm{pred}}(\pi)$. -/
theorem decoupling_eq_ennreal [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L))))
    (hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S)
    (hexch : HasUniformBatchExchangeability π) :
    ∑' S, π S * klDiv pData.toMeasure (condSampleDist pHat S).toMeasure =
      (∑' S, π S *
        klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure) +
        predErrorENNReal pData pHat π := by
  have hπ_fin := finite_support_of_isPartitionOf hπ
  have hsub_fin : π.support ⊆ hπ_fin.toFinset := fun _ h ↦ hπ_fin.mem_toFinset.mpr h
  have hstep : ∀ S, π S * klDiv pData.toMeasure (condSampleDist pHat S).toMeasure =
      π S * klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure +
        π S * ∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅,
          condTokenKL pData pHat (cumulUnmasked S k) i := by
    intro S; by_cases hS : S ∈ π.support
    · rw [klDiv_condSampleDist_eq_add pData pHat (hπ S hS), mul_add]
    · simp [(π.apply_eq_zero_iff S).mpr hS]
  simp_rw [hstep, tsum_add]; congr 1
  rw [predErrorENNReal_def, tsum_pmf_eq_sum π hsub_fin, tsum_pmf_eq_sum π hsub_fin]
  by_cases htop : ∃ S ∈ hπ_fin.toFinset, ∃ k ∈ Finset.range S.length, ∃ i ∈ S.getD k ∅,
      condTokenKL pData pHat (cumulUnmasked S k) i = ⊤
  · obtain ⟨S₀, hS₀, k₀, hk₀, i₀, hi₀, htok₀⟩ := htop
    have hS₀_supp := hπ_fin.mem_toFinset.mp hS₀
    have htop1 : (∑ S ∈ hπ_fin.toFinset, π S * ∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅,
        condTokenKL pData pHat (cumulUnmasked S k) i) = ⊤ :=
      ENNReal.sum_eq_top.mpr ⟨S₀, hS₀, ENNReal.mul_eq_top.mpr (Or.inl ⟨hS₀_supp,
        ENNReal.sum_eq_top.mpr ⟨k₀, hk₀, ENNReal.sum_eq_top.mpr ⟨i₀, hi₀, htok₀⟩⟩⟩)⟩
    have hi₀_masked : i₀ ∈ cumulMasked S₀ k₀ := by
      rw [cumulMasked_eq_union_of_lt (Finset.mem_range.mp hk₀)]
      exact Finset.mem_union_left _ hi₀
    have hw₀ := (batch_weight_ne_zero_and_ne_top (hπ S₀ hS₀_supp) (Finset.mem_range.mp hk₀)).1
    have htop2 : (∑ S ∈ hπ_fin.toFinset, π S * ∑ k ∈ Finset.range S.length,
        (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) *
          ∑ i ∈ cumulMasked S k, condTokenKL pData pHat (cumulUnmasked S k) i) = ⊤ :=
      ENNReal.sum_eq_top.mpr ⟨S₀, hS₀, ENNReal.mul_eq_top.mpr (Or.inl ⟨hS₀_supp,
        ENNReal.sum_eq_top.mpr ⟨k₀, hk₀, ENNReal.mul_eq_top.mpr (Or.inl ⟨hw₀,
          ENNReal.sum_eq_top.mpr ⟨i₀, hi₀_masked, htok₀⟩⟩)⟩⟩)⟩
    rw [htop1, htop2]
  · push Not at htop
    have hne1 : (∑ S ∈ hπ_fin.toFinset, π S * ∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅,
        condTokenKL pData pHat (cumulUnmasked S k) i) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun S hS ↦ ENNReal.mul_ne_top (PMF.apply_ne_top π S)
        (ENNReal.sum_ne_top.mpr fun k hk ↦ ENNReal.sum_ne_top.mpr fun i hi ↦ htop S hS k hk i hi)
    have hind := hexch (fun i U ↦ if condTokenKL pData pHat U i = ⊤ then (1 : ℝ) else 0)
    rw [tsum_pmf_real_eq_sum π hsub_fin, tsum_pmf_real_eq_sum π hsub_fin] at hind
    have hzero1 : (∑ S ∈ hπ_fin.toFinset, (π S).toReal *
        (∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅,
          if condTokenKL pData pHat (cumulUnmasked S k) i = ⊤ then (1 : ℝ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      suffices hinner : (∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅,
          if condTokenKL pData pHat (cumulUnmasked S k) i = ⊤ then (1 : ℝ) else 0) = 0 by
        rw [hinner, mul_zero]
      exact Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun i hi ↦
        ite_eq_right (htop S hS k hk i hi)
    rw [hzero1, eq_comm] at hind
    have htop_masked : ∀ S ∈ hπ_fin.toFinset, ∀ k ∈ Finset.range S.length, ∀ i ∈ cumulMasked S k,
        condTokenKL pData pHat (cumulUnmasked S k) i ≠ ⊤ := by
      have hallS := (Finset.sum_eq_zero_iff_of_nonneg (fun S _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num)))).mp hind
      intro S hS k hk i hi
      have hS_supp := hπ_fin.mem_toFinset.mp hS
      have hS_pos : 0 < (π S).toReal := ENNReal.toReal_pos hS_supp (PMF.apply_ne_top π S)
      have hallk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num))).mp
        ((mul_eq_zero.mp (hallS S hS)).resolve_left hS_pos.ne')
      have hk_lt := Finset.mem_range.mp hk
      have hw_pos : 0 < ((S.getD k ∅).card : ℝ) / ((cumulMasked S k).card : ℝ) :=
        div_pos (Nat.cast_pos.mpr (nonempty_getD_of_isPartitionOf (hπ S hS_supp) hk_lt).card_pos)
          (Nat.cast_pos.mpr (nonempty_cumulMasked_of_isPartitionOf (hπ S hS_supp) hk_lt).card_pos)
      have halli := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ by split_ifs <;> norm_num)).mp
        ((mul_eq_zero.mp (hallk k hk)).resolve_left hw_pos.ne')
      intro hcontra; have h1 := halli i hi; rw [ite_eq_left hcontra] at h1; exact one_ne_zero h1
    have hne2 : (∑ S ∈ hπ_fin.toFinset, π S * ∑ k ∈ Finset.range S.length,
        (((S.getD k ∅).card : ℝ≥0∞) / ((cumulMasked S k).card : ℝ≥0∞)) *
          ∑ i ∈ cumulMasked S k, condTokenKL pData pHat (cumulUnmasked S k) i) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun S hS ↦ ENNReal.mul_ne_top (PMF.apply_ne_top π S)
        (ENNReal.sum_ne_top.mpr fun k hk ↦ ENNReal.mul_ne_top
          (batch_weight_ne_zero_and_ne_top (hπ S (hπ_fin.mem_toFinset.mp hS))
            (Finset.mem_range.mp hk)).2
          (ENNReal.sum_ne_top.mpr fun i hi ↦ htop_masked S hS k hk i hi))
    rw [← ENNReal.toReal_eq_toReal_iff' hne1 hne2]
    have hval := hexch (fun i U ↦ (condTokenKL pData pHat U i).toReal)
    rw [tsum_pmf_real_eq_sum π hsub_fin, tsum_pmf_real_eq_sum π hsub_fin] at hval
    rw [ENNReal.toReal_sum (fun S hS ↦ ENNReal.mul_ne_top (PMF.apply_ne_top π S)
          (ENNReal.sum_ne_top.mpr fun k hk ↦
            ENNReal.sum_ne_top.mpr fun i hi ↦ htop S hS k hk i hi)),
        ENNReal.toReal_sum (fun S hS ↦ ENNReal.mul_ne_top (PMF.apply_ne_top π S)
          (ENNReal.sum_ne_top.mpr fun k hk ↦ ENNReal.mul_ne_top
            (batch_weight_ne_zero_and_ne_top (hπ S (hπ_fin.mem_toFinset.mp hS))
              (Finset.mem_range.mp hk)).2
            (ENNReal.sum_ne_top.mpr fun i hi ↦ htop_masked S hS k hk i hi)))]
    convert hval using 2 with S hS S hS
    · rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun k hk ↦
        ENNReal.sum_ne_top.mpr fun i hi ↦ htop S hS k hk i hi)]
      congr 1; exact Finset.sum_congr rfl fun k hk ↦ ENNReal.toReal_sum (htop S hS k hk)
    · rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun k hk ↦ ENNReal.mul_ne_top
        (batch_weight_ne_zero_and_ne_top (hπ S (hπ_fin.mem_toFinset.mp hS))
          (Finset.mem_range.mp hk)).2
        (ENNReal.sum_ne_top.mpr fun i hi ↦ htop_masked S hS k hk i hi))]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (htop_masked S hS k hk)]

/-- **Batch-sum decoupling identity** (`ℝ` form, without requiring exchangeability): for any
schedule $\pi$ supported on partitions of `Finset.univ`, when
`pData.support ⊆ (condSampleDist pHat S).support` for all $S \in \mathrm{supp}(\pi)$,
$\mathbb{E}_S[D(p_{\mathrm{data}} \Vert p_{Y_{\mathrm{out}}^S})] -
\mathbb{E}_S[D(p_{\mathrm{data}} \Vert p_{\overline{Y}_{\mathrm{out}}^S})] =
\mathbb{E}_S[\sum_k \sum_{i \in S^{(k)}}
\mathrm{condTokenKL}(p_{\mathrm{data}}, \widehat{p}, U^{(k)}, i)]$. -/
theorem decoupling_eq_real_sum [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L))))
    (hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S)
    (hsupp : ∀ S ∈ π.support, pData.support ⊆ (condSampleDist pHat S).support) :
    (∑' S, (π S).toReal *
        (klDiv pData.toMeasure (condSampleDist pHat S).toMeasure).toReal) -
      (∑' S, (π S).toReal *
        (klDiv pData.toMeasure
          (condSampleDist (trueMaskPredictor pData) S).toMeasure).toReal) =
      ∑' S, (π S).toReal * ∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅,
        (condTokenKL pData pHat (cumulUnmasked S k) i).toReal := by
  have hπ_fin := finite_support_of_isPartitionOf hπ
  have hsub_fin : π.support ⊆ hπ_fin.toFinset := fun _ h ↦ hπ_fin.mem_toFinset.mpr h
  rw [tsum_pmf_real_eq_sum π hsub_fin, tsum_pmf_real_eq_sum π hsub_fin,
    tsum_pmf_real_eq_sum π hsub_fin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS_supp := hπ_fin.mem_toFinset.mp hS
  have hpart := hπ S hS_supp
  have hsupp_tok : ∀ k ∈ Finset.range S.length, ∀ i ∈ S.getD k ∅,
      ∀ x : Fin L → X, pData x ≠ 0 → pHat i (maskProj (cumulUnmasked S k) x) (x i) ≠ 0 := by
    intro k hk i hi x hx
    have hprod := (PMF.mem_support_iff _ x).mp (hsupp S hS_supp ((PMF.mem_support_iff _ x).mpr hx))
    rw [condSampleDist_apply pHat hpart x, Finset.prod_ne_zero_iff] at hprod
    exact Finset.prod_ne_zero_iff.mp (hprod k hk) i hi
  have hne2 : klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure ≠ ⊤ :=
    (klDiv_pmf_ne_top_iff _ _).mpr fun x hx ↦ (PMF.mem_support_iff _ x).mpr
      (pData_mem_support_idealSampleDist ((PMF.mem_support_iff _ x).mp hx) hpart)
  have hne3 : (∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅,
      condTokenKL pData pHat (cumulUnmasked S k) i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun k hk ↦ ENNReal.sum_ne_top.mpr fun i hi ↦
      (condTokenKL_ne_top_iff _ _ _ _).mpr (hsupp_tok k hk i hi)
  rw [← mul_sub]; congr 1
  rw [sub_eq_iff_eq_add', klDiv_condSampleDist_eq_add pData pHat hpart,
    ENNReal.toReal_add hne2 hne3]
  congr 1
  rw [ENNReal.toReal_sum (fun k hk ↦ ENNReal.sum_ne_top.mpr fun i hi ↦
    (condTokenKL_ne_top_iff _ _ _ _).mpr (hsupp_tok k hk i hi))]
  exact Finset.sum_congr rfl fun k hk ↦
    ENNReal.toReal_sum (fun i hi ↦ (condTokenKL_ne_top_iff _ _ _ _).mpr (hsupp_tok k hk i hi))

/-- **Prediction-sampling decoupling identity** (`ℝ` form): for any schedule
$\pi$ supported on partitions of `Finset.univ` with uniform batch exchangeability and finite
prediction error,
$\mathbb{E}_{S \sim \pi}[D(p_{\mathrm{data}} \Vert p_{Y_{\mathrm{out}}^S})] -
\mathbb{E}_{S \sim \pi}[D(p_{\mathrm{data}} \Vert p_{\overline{Y}_{\mathrm{out}}^S})] =
\varepsilon_{\mathrm{pred}}(\pi)$. -/
theorem decoupling_eq_real [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L))))
    (hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S)
    (hexch : HasUniformBatchExchangeability π)
    (hfin : predErrorENNReal pData pHat π ≠ ⊤) :
    (∑' S, (π S).toReal *
        (klDiv pData.toMeasure (condSampleDist pHat S).toMeasure).toReal) -
      (∑' S, (π S).toReal *
        (klDiv pData.toMeasure
          (condSampleDist (trueMaskPredictor pData) S).toMeasure).toReal) =
      predErrorReal pData pHat π := by
  have hπ_fin := finite_support_of_isPartitionOf hπ
  have hsub_fin : π.support ⊆ hπ_fin.toFinset := fun _ h ↦ hπ_fin.mem_toFinset.mpr h
  have hsupp_tok := (predErrorENNReal_ne_top_iff pData pHat π hπ).mp hfin
  have hsupp : ∀ S ∈ π.support, pData.support ⊆ (condSampleDist pHat S).support := by
    intro S hS x hx
    rw [PMF.mem_support_iff, condSampleDist_apply pHat (hπ S hS) x, Finset.prod_ne_zero_iff]
    intro k hk; refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    have hi_masked : i ∈ cumulMasked S k := by
      rw [cumulMasked_eq_union_of_lt (Finset.mem_range.mp hk)]
      exact Finset.mem_union_left _ hi
    exact hsupp_tok S hS k hk i hi_masked x ((PMF.mem_support_iff _ x).mp hx)
  rw [decoupling_eq_real_sum pData pHat π hπ hsupp]
  have hval := hexch (fun i U ↦ (condTokenKL pData pHat U i).toReal)
  rw [tsum_pmf_real_eq_sum π hsub_fin, tsum_pmf_real_eq_sum π hsub_fin] at hval
  rw [tsum_pmf_real_eq_sum π hsub_fin (fun S ↦
    ∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅,
      (condTokenKL pData pHat (cumulUnmasked S k) i).toReal), hval,
    predErrorReal_def, predErrorENNReal_def,
    toReal_tsum_pmf_eq_sum π hsub_fin _ (fun S hS ↦
      predError_schedule_ne_top pData pHat (hπ S (hπ_fin.mem_toFinset.mp hS))
        (hsupp_tok S (hπ_fin.mem_toFinset.mp hS)))]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS_supp := hπ_fin.mem_toFinset.mp hS
  exact congrArg _ (toReal_predError_schedule pData pHat (hπ S hS_supp) (hsupp_tok S hS_supp)).symm

/-- **Schedule-mixture convexity lower bound** (`ℝ≥0∞` form):
$D(p_{\mathrm{data}} \Vert p_{Y_{\mathrm{out}}}) \le
\mathbb{E}_{S \sim \pi}[D(p_{\mathrm{data}} \Vert p_{Y_{\mathrm{out}}^S})]$. -/
theorem klDiv_marginalSampleDist_le [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L)))) :
    klDiv pData.toMeasure (marginalSampleDist pHat π).toMeasure ≤
      ∑' S, π S * klDiv pData.toMeasure (condSampleDist pHat S).toMeasure := by
  let _ : MeasurableSpace (List (Finset (Fin L))) := ⊤
  have _ : MeasurableSingletonClass (List (Finset (Fin L))) := ⟨fun _ ↦ trivial⟩
  let κ : Kernel (List (Finset (Fin L))) (Fin L → X) :=
    { toFun := fun _ ↦ pData.toMeasure, measurable' := measurable_const }
  let η : Kernel (List (Finset (Fin L))) (Fin L → X) :=
    { toFun := fun S ↦ (condSampleDist pHat S).toMeasure, measurable' := fun _ _ ↦ trivial }
  have _ : IsMarkovKernel κ := ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure pData⟩
  have _ : IsMarkovKernel η :=
    ⟨fun S ↦ PMF.toMeasure.isProbabilityMeasure (condSampleDist pHat S)⟩
  have hκ_comp : κ ∘ₘ π.toMeasure = pData.toMeasure := by
    ext s hs; rw [Measure.bind_apply hs κ.measurable.aemeasurable]; simp [κ, measure_univ]
  have hη_comp : η ∘ₘ π.toMeasure = (marginalSampleDist pHat π).toMeasure := by
    ext s hs
    rw [Measure.bind_apply hs η.measurable.aemeasurable, lintegral_countable',
      marginalSampleDist_def, PMF.toMeasure_bind_apply π (condSampleDist pHat) s hs]
    exact tsum_congr fun S ↦ by
      rw [π.toMeasure_apply_singleton S trivial, mul_comm]; rfl
  have hlint : (∫⁻ S, klDiv (κ S) (η S) ∂π.toMeasure) =
      ∑' S, π S * klDiv pData.toMeasure (condSampleDist pHat S).toMeasure := by
    rw [lintegral_countable']
    exact tsum_congr fun S ↦ by
      rw [π.toMeasure_apply_singleton S trivial, mul_comm]; rfl
  rw [← hlint, ← hκ_comp, ← hη_comp]; exact klDiv_comp_same_le_lintegral

/-- **Schedule-mixture convexity lower bound** (`ℝ` form). -/
theorem toReal_klDiv_marginalSampleDist_le [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (π : PMF (List (Finset (Fin L))))
    (hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S)
    (hsupp : ∀ S ∈ π.support, pData.support ⊆ (condSampleDist pHat S).support) :
    (klDiv pData.toMeasure (marginalSampleDist pHat π).toMeasure).toReal ≤
      ∑' S, (π S).toReal *
        (klDiv pData.toMeasure (condSampleDist pHat S).toMeasure).toReal := by
  have hπ_fin := finite_support_of_isPartitionOf hπ
  have hsub_fin : π.support ⊆ hπ_fin.toFinset := fun _ h ↦ hπ_fin.mem_toFinset.mpr h
  have hne : (∑' S, π S * klDiv pData.toMeasure (condSampleDist pHat S).toMeasure) ≠ ⊤ := by
    rw [tsum_pmf_eq_sum π hsub_fin]
    exact ENNReal.sum_ne_top.mpr fun S hS ↦ ENNReal.mul_ne_top (PMF.apply_ne_top π S)
      ((klDiv_pmf_ne_top_iff _ _).mpr (hsupp S (hπ_fin.mem_toFinset.mp hS)))
  refine (ENNReal.toReal_mono hne (klDiv_marginalSampleDist_le pData pHat π)).trans_eq ?_
  rw [toReal_tsum_pmf_eq_sum π hsub_fin _ (fun S hS ↦
    (klDiv_pmf_ne_top_iff _ _).mpr (hsupp S (hπ_fin.mem_toFinset.mp hS)))]
  exact (tsum_pmf_real_eq_sum π hsub_fin (fun S ↦
    (klDiv pData.toMeasure (condSampleDist pHat S).toMeasure).toReal)).symm

end TrainingObjectiveAndDecoupling

end Papers.arxiv_2602_20126
