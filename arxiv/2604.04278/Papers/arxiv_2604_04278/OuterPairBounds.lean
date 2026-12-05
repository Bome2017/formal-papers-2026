module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Mendo, "Efficient estimation of
   relative risk, odds ratio and their logarithms for rare events", arXiv:2604.04278 (v2),
   https://arxiv.org/abs/2604.04278, DOI: https://doi.org/10.1007/s44199-026-00191-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2604_04278.OuterDefs
public import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Analytic.Binomial

/-!
# Outer IBS Stage Laws, Sample-Count Moments, and Pair-Sampling Efficiency Bounds

Given an infinite sequence of independent inner-loop outputs `(T₁, T₂, Y) : ℕ × ℕ × Bool`
distributed according to `outerMeasure k p₁ p₂`, this module formalizes under standard Lean
axioms (`arXiv:2604.04278v2`):

* almost-sure termination of both outer inverse-binomial-sampling (IBS) stages (`outerHalts`) and
  the joint product negative-binomial law and statistical independence of `outerV₁ - (r + α)` and
  `outerV₂ - (r - α)` (hence of `outerV₁` and `outerV₂`);
* `L²` integrability of the cumulative sample counts `outerU₁`, `outerU₂`, and the pair count
  `outerPairs = max outerU₁ outerU₂` across all four estimator modes;
* exact expected input counts `E[U₁] = E[U₂]` for relative risk and log relative risk, and
  almost-sure equality `U₁ = U₂`, expected pair counts, and unit sampling efficiency `σ = 1` for
  odds ratio and log odds ratio;
* strict positivity of `E[U]` and universal bounds `1 / 2 ≤ σ ≤ 1` for `samplingEffFactor`;
* exact evaluation of `Var[U₁ - U₂]` via total variance, the strict Jensen inequality
  `E[|U₁ - U₂|] < √(Var[U₁ - U₂])`, the strict upper bound on `E[U]`, strict lower bounds on `σ`
  in `(p₁, p₂)` and `(φ, θ)` parameterizations, and the rare-event limit `σ → 1` as `φ → 0⁺`.

## Main declarations

* `Papers.«arxiv-2604.04278».outerMeasure_outerHalts`, `ae_outerMeasure_outerHalts`,
  `hasLaw_outerIBSCounts`, `hasLaw_outerV₁_sub`, `hasLaw_outerV₂_sub`,
  `indepFun_outerV₁_sub_outerV₂_sub`, `indepFun_outerV₁_outerV₂`.
* `Papers.«arxiv-2604.04278».memLp_outerU₁`, `memLp_outerU₂`, `memLp_outerPairs`,
  `integral_outerU₁_rr`, `integral_outerU₂_rr`, `ae_outerU₁_eq_outerU₂_or`,
  `integral_outerU₁_or`, `integral_outerU₂_or`, `integral_outerPairs_or`,
  `samplingEffFactor_or`, `integral_outerPairs_pos`, `samplingEffFactor_mem_Icc`.
* `Papers.«arxiv-2604.04278».variance_sub_outerU_rr`, `integral_abs_sub_outerU_lt_rr`,
  `integral_outerPairs_lt_rr`, `samplingEffFactor_gt_rr`, `samplingEffFactor_gt_rr_reparam`,
  `neBot_comap_geomMeanProb_nhdsWithin_zero`, `tendsto_samplingEffFactor_geomMeanProb_zero`,
  `tendsto_samplingEffFactor_reparam_zero`.

## Source correspondence

* `\label{algo: outer}` — `outerMeasure_outerHalts`, `ae_outerMeasure_outerHalts`,
  `hasLaw_outerIBSCounts`, `indepFun_outerV₁_outerV₂`.
* `\label{eq: sef}` — `integral_outerPairs_pos`, `samplingEffFactor_mem_Icc`.
* `\label{prop: outer RR LRR}`, `\label{eq: vanoi 1 RR LRR}`,
  `\label{eq: vanoi 1 cond vanoo' vanoo''}` — `integral_outerU₁_rr`, `integral_outerU₂_rr`.
* `\label{prop: E max cota RR LRR}`, `\label{eq: E max suma dif abs}`, `\label{eq: vanoi <}`,
  `\label{eq: Var vanoi 1 - vanoi 2}`, `\label{eq: var vanoi 1 - vanoi 2 cond}`,
  `\label{eq: E vanoi 1 - vanoi 2 cond}`, `\label{eq: Var vanoi 1 - vanoi 2 bis}`,
  `\label{eq: E vanoi < RR LRR}`, `\label{eq: sef >}`, `\label{eq: lim sef}` —
  `variance_sub_outerU_rr`, `integral_abs_sub_outerU_lt_rr`, `integral_outerPairs_lt_rr`,
  `samplingEffFactor_gt_rr`, `samplingEffFactor_gt_rr_reparam`,
  `neBot_comap_geomMeanProb_nhdsWithin_zero`, `tendsto_samplingEffFactor_geomMeanProb_zero`,
  `tendsto_samplingEffFactor_reparam_zero`.
* `\label{prop: outer OR LOR}`, `\label{eq: vanoi OR LOR}`, `\label{eq: E vanoi OR LOR proof}` —
  `ae_outerU₁_eq_outerU₂_or`, `integral_outerU₁_or`, `integral_outerU₂_or`,
  `integral_outerPairs_or`, `samplingEffFactor_or`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04278

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Finite rectangular and Boolean prefix cylinders on `OuterSample` -/

private def eventForBit (b : Bool) : Set (ℕ × ℕ × Bool) :=
  if b then innerRREventOne else innerRREventZero
private theorem mem_eventForBit (q : ℕ × ℕ × Bool) (b : Bool) : q ∈ eventForBit b ↔ q.2.2 = b := by
  cases b <;> simp [eventForBit]
private theorem innerMeasure_real_eventForBit (k : EstimatorKind) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) (b : Bool) :
    (innerMeasure k p₁ p₂).real (eventForBit b) =
      if b then transProb k p₁ p₂ else 1 - transProb k p₁ p₂ := by
  cases b <;> simp [eventForBit, hp₁, hp₂]
private theorem innerMeasure_eventForBit_ne_zero (k : EstimatorKind) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) (b : Bool) :
    innerMeasure k p₁ p₂ (eventForBit b) ≠ 0 := by
  rw [← measureReal_ne_zero_iff, innerMeasure_real_eventForBit k hp₁ hp₂]
  have hp := transProb_mem_Ioo k hp₁ hp₂
  cases b <;> [exact (sub_pos.mpr hp.2).ne'; exact hp.1.ne']
private theorem isProbabilityMeasure_cond_eventForBit (k : EstimatorKind) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) (b : Bool) :
    IsProbabilityMeasure (cond (innerMeasure k p₁ p₂) (eventForBit b)) :=
  cond_isProbabilityMeasure (innerMeasure_eventForBit_ne_zero k hp₁ hp₂ b)

private def outerRectCyl {n : ℕ} (A : Fin n → Set (ℕ × ℕ × Bool)) : Set OuterSample :=
  {ω | ∀ j : Fin n, ω j ∈ A j}
private theorem outerRectCyl_eq_pi {n : ℕ} (A : Fin n → Set (ℕ × ℕ × Bool)) :
    outerRectCyl A =
      Set.pi (Finset.range n) (fun j ↦ if hj : j < n then A ⟨j, hj⟩ else Set.univ) := by
  ext ω; simp only [outerRectCyl, mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  exact ⟨fun h j hj ↦ by simp only [hj, ↓reduceDIte]; exact h ⟨j, hj⟩,
    fun h j ↦ by simpa only [j.2, ↓reduceDIte, Fin.eta] using h j.1 j.2⟩
private theorem measurableSet_outerRectCyl {n : ℕ} (A : Fin n → Set (ℕ × ℕ × Bool)) :
    MeasurableSet (outerRectCyl A) := by
  rw [outerRectCyl_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete
private theorem outerMeasure_outerRectCyl (k : EstimatorKind) (p₁ p₂ : ℝ) {n : ℕ}
    (A : Fin n → Set (ℕ × ℕ × Bool)) :
    outerMeasure k p₁ p₂ (outerRectCyl A) = ∏ j : Fin n, innerMeasure k p₁ p₂ (A j) := by
  rw [outerRectCyl_eq_pi, outerMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun j _ ↦ by simp only [j.2, ↓reduceDIte, Fin.eta]
private theorem outerMeasure_real_outerRectCyl (k : EstimatorKind) (p₁ p₂ : ℝ) {n : ℕ}
    (A : Fin n → Set (ℕ × ℕ × Bool)) :
    (outerMeasure k p₁ p₂).real (outerRectCyl A) =
      ∏ j : Fin n, (innerMeasure k p₁ p₂).real (A j) := by
  rw [measureReal_def, outerMeasure_outerRectCyl, ENNReal.toReal_prod]; rfl

private def outerBoolCyl {n : ℕ} (b : Fin n → Bool) : Set OuterSample :=
  {ω | ∀ j : Fin n, outerYSeq ω j = b j}
private theorem outerBoolCyl_eq_rect {n : ℕ} (b : Fin n → Bool) :
    outerBoolCyl b = outerRectCyl (fun j ↦ eventForBit (b j)) := by
  ext ω; simp [outerBoolCyl, outerRectCyl, mem_eventForBit]
private theorem outerBoolCyl_inter_rect {n : ℕ} (b : Fin n → Bool)
    (A : Fin n → Set (ℕ × ℕ × Bool)) :
    outerBoolCyl b ∩ outerRectCyl A = outerRectCyl (fun j ↦ eventForBit (b j) ∩ A j) := by
  ext ω; simp [outerBoolCyl, outerRectCyl, mem_eventForBit, forall_and]
private theorem measurableSet_outerBoolCyl {n : ℕ} (b : Fin n → Bool) :
    MeasurableSet (outerBoolCyl b) := by
  rw [outerBoolCyl_eq_rect]; exact measurableSet_outerRectCyl _
private theorem outerMeasure_real_outerBoolCyl (k : EstimatorKind) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) {n : ℕ} (b : Fin n → Bool) :
    (outerMeasure k p₁ p₂).real (outerBoolCyl b) =
      ∏ j : Fin n, (if b j then transProb k p₁ p₂ else 1 - transProb k p₁ p₂) := by
  rw [outerBoolCyl_eq_rect, outerMeasure_real_outerRectCyl]
  exact Finset.prod_congr rfl fun j _ ↦ innerMeasure_real_eventForBit k hp₁ hp₂ (b j)
private theorem outerMeasure_outerBoolCyl_ne_zero (k : EstimatorKind) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) {n : ℕ} (b : Fin n → Bool) :
    outerMeasure k p₁ p₂ (outerBoolCyl b) ≠ 0 := by
  rw [← measureReal_ne_zero_iff, outerMeasure_real_outerBoolCyl k hp₁ hp₂]
  have hp := transProb_mem_Ioo k hp₁ hp₂
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  cases b j <;> [exact (sub_pos.mpr hp.2).ne'; exact hp.1.ne']
private theorem isProbabilityMeasure_cond_outerBoolCyl (k : EstimatorKind) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) {n : ℕ} (b : Fin n → Bool) :
    IsProbabilityMeasure (cond (outerMeasure k p₁ p₂) (outerBoolCyl b)) :=
  cond_isProbabilityMeasure (outerMeasure_outerBoolCyl_ne_zero k hp₁ hp₂ b)

private theorem hasLaw_prefix_cond_outerBoolCyl (k : EstimatorKind) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) {n : ℕ} (b : Fin n → Bool) :
    HasLaw (fun ω : OuterSample ↦ fun j : Fin n ↦ ω j)
      (Measure.pi (fun j : Fin n ↦ cond (innerMeasure k p₁ p₂) (eventForBit (b j))))
      (cond (outerMeasure k p₁ p₂) (outerBoolCyl b)) := by
  have _ : ∀ j : Fin n, IsProbabilityMeasure (cond (innerMeasure k p₁ p₂) (eventForBit (b j))) :=
    fun j ↦ isProbabilityMeasure_cond_eventForBit k hp₁ hp₂ (b j)
  let proj : OuterSample → (Fin n → ℕ × ℕ × Bool) := fun ω j ↦ ω j
  have hproj : Measurable proj := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j : ℕ)
  have hmap : Measure.pi (fun j : Fin n ↦ cond (innerMeasure k p₁ p₂) (eventForBit (b j))) =
      (cond (outerMeasure k p₁ p₂) (outerBoolCyl b)).map proj := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hpre : proj ⁻¹' Set.pi Set.univ s = outerRectCyl s := by
      ext ω; simp [proj, outerRectCyl, Set.mem_pi]
    rw [Measure.map_apply hproj (MeasurableSet.univ_pi hs), hpre,
      cond_apply (measurableSet_outerBoolCyl b), outerBoolCyl_inter_rect, outerBoolCyl_eq_rect,
      outerMeasure_outerRectCyl, outerMeasure_outerRectCyl,
      ENNReal.prod_inv_distrib (fun _ _ _ _ _ ↦ Or.inr (measure_ne_top _ _)),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (cond_apply MeasurableSet.of_discrete _ (s j)).symm
  rw [hmap]; exact hasLaw_map hproj.aemeasurable

/-! ### Combinatorics of stopping stage prefixes and negative-binomial weights -/

private def stagePrefixOfSet (target : Bool) {n : ℕ} (S : Finset (Fin n)) : Fin (n + 1) → Bool :=
  Fin.snoc (fun i : Fin n ↦ if i ∈ S then target else !target) target
private theorem stagePrefixOfSet_injective (target : Bool) {n : ℕ} :
    Function.Injective (stagePrefixOfSet target (n := n)) := by
  intro S₁ S₂ h; ext i
  have hi := congrFun h i.castSucc
  simp only [stagePrefixOfSet, Fin.snoc_castSucc] at hi
  cases target <;> by_cases h₁ : i ∈ S₁ <;> by_cases h₂ : i ∈ S₂ <;> simp_all
private theorem prod_stagePrefixOfSet (target : Bool) {n : ℕ} (S : Finset (Fin n)) (f : Bool → ℝ) :
    (∏ j : Fin (n + 1), f (stagePrefixOfSet target S j)) =
      f target ^ (S.card + 1) * f (!target) ^ (n - S.card) := by
  rw [Fin.prod_univ_castSucc]; simp only [stagePrefixOfSet, Fin.snoc_castSucc, Fin.snoc_last]
  have hsplit : (∏ i : Fin n, f (if i ∈ S then target else !target)) =
      (∏ i ∈ Finset.univ \ S, f (!target)) * (∏ i ∈ S, f target) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2])
      (Finset.prod_congr rfl fun i hi ↦ by simp [hi])
  rw [hsplit, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin, pow_succ]; ring
private theorem sum_stagePrefixOfSet (target : Bool) {n : ℕ} (S : Finset (Fin n)) (f : Bool → ℝ) :
    (∑ j : Fin (n + 1), f (stagePrefixOfSet target S j)) =
      ((S.card + 1 : ℕ) : ℝ) * f target + ((n - S.card : ℕ) : ℝ) * f (!target) := by
  rw [Fin.sum_univ_castSucc]; simp only [stagePrefixOfSet, Fin.snoc_castSucc, Fin.snoc_last]
  have hsplit : (∑ i : Fin n, f (if i ∈ S then target else !target)) =
      (∑ i ∈ Finset.univ \ S, f (!target)) + (∑ i ∈ S, f target) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2])
      (Finset.sum_congr rfl fun i hi ↦ by simp [hi])
  rw [hsplit, Finset.sum_const, Finset.sum_const,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin,
    nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
private theorem ibsMatchCount_eq_card_fin (target : Bool) (y : ℕ → Bool) (n : ℕ) :
    ibsMatchCount target y n =
      ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ y i = target)).card := by
  rw [ibsMatchCount_def]
  exact Finset.card_bij (fun j hj ↦ ⟨j, Finset.mem_range.mp (Finset.mem_filter.mp hj).1⟩)
    (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]) (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun i hi ↦ ⟨i.1, by simp [i.2, (Finset.mem_filter.mp hi).2]⟩)
private theorem ibsStageHalts_and_trials_eq_succ_iff {target : Bool} {m n : ℕ} (hm : 1 ≤ m)
    (y : ℕ → Bool) :
    (ibsStageHalts target m y ∧ ibsStageTrials target m y = n + 1) ↔
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - 1),
        ∀ j : Fin (n + 1), y j = stagePrefixOfSet target S j := by
  rw [ibsStageHalts_and_trials_eq_iff hm y, Nat.add_sub_cancel]
  simp only [Nat.le_add_left 1 n, true_and, Finset.mem_powersetCard, Finset.subset_univ]
  constructor
  · rintro ⟨hcnt, hlast⟩
    refine ⟨(Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ y i = target),
      by rwa [← ibsMatchCount_eq_card_fin], fun j ↦ ?_⟩
    refine Fin.lastCases (by simpa [stagePrefixOfSet] using hlast) (fun i ↦ ?_) j
    simp only [Fin.val_castSucc, stagePrefixOfSet, Fin.snoc_castSucc, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases hyi : y i <;> cases target <;> simp
  · rintro ⟨S, hScard, hy⟩
    refine ⟨?_, by simpa [stagePrefixOfSet] using hy (Fin.last n)⟩
    rw [ibsMatchCount_eq_card_fin]
    have hfil : (Finset.univ : Finset (Fin n)).filter (fun i : Fin n ↦ y i = target) = S := by
      ext i; have hi := hy i.castSucc
      simp only [Fin.val_castSucc, stagePrefixOfSet, Fin.snoc_castSucc] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi]
      cases target <;> by_cases hmem : i ∈ S <;> simp [hmem]
    rw [hfil, hScard]
private abbrev ValidPair (r α : ℕ) (x : ℕ × ℕ) : Type :=
  {S₁ : Finset (Fin (x.1 + (r + α - 1))) //
      S₁ ∈ (Finset.univ : Finset (Fin (x.1 + (r + α - 1)))).powersetCard (r + α - 1)} ×
    {S₂ : Finset (Fin (x.2 + (r - α - 1))) //
      S₂ ∈ (Finset.univ : Finset (Fin (x.2 + (r - α - 1)))).powersetCard (r - α - 1)}
private def stoppingPrefixBits (r α : ℕ) (x : ℕ × ℕ) (s : ValidPair r α x) :
    Fin ((x.1 + (r + α - 1) + 1) + (x.2 + (r - α - 1) + 1)) → Bool :=
  Fin.append (stagePrefixOfSet true s.1.1) (stagePrefixOfSet false s.2.1)
private def stoppingCyl (r α : ℕ) (x : ℕ × ℕ) (s : ValidPair r α x) : Set OuterSample :=
  outerBoolCyl (stoppingPrefixBits r α x s)
private def outerStageEvent (r α : ℕ) (x : ℕ × ℕ) : Set OuterSample :=
  {ω | outerHalts r α ω ∧ outerV₁ r α ω = x.1 + (r + α) ∧ outerV₂ r α ω = x.2 + (r - α)}
private theorem mem_stoppingCyl_imp {r α : ℕ} (hr1 : 1 ≤ r + α) (hr2 : 1 ≤ r - α)
    {x : ℕ × ℕ} {s : ValidPair r α x} {ω : OuterSample} (hω : ω ∈ stoppingCyl r α x s) :
    ω ∈ outerStageEvent r α x := by
  have h1 : outerStage1Halts r α ω ∧ outerV₁ r α ω = x.1 + (r + α - 1) + 1 := by
    rw [outerStage1Halts_def, outerV₁_def, ibsStageHalts_and_trials_eq_succ_iff hr1]
    exact ⟨s.1.1, s.1.2, fun j ↦ by
      simpa [stoppingPrefixBits, Fin.append_left] using hω (Fin.castAdd _ j)⟩
  have h2 : outerStage2Halts r α ω ∧ outerV₂ r α ω = x.2 + (r - α - 1) + 1 := by
    rw [outerStage2Halts_def, outerV₂_def, h1.2, ibsStageHalts_and_trials_eq_succ_iff hr2]
    exact ⟨s.2.1, s.2.2, fun j ↦ by
      simpa [stoppingPrefixBits, Fin.append_right] using hω (Fin.natAdd _ j)⟩
  exact ⟨(outerHalts_def r α ω).mpr ⟨h1.1, h2.1⟩, by omega, by omega⟩
private theorem outerStageEvent_eq_iUnion {r α : ℕ} (hr1 : 1 ≤ r + α) (hr2 : 1 ≤ r - α)
    (x : ℕ × ℕ) :
    outerStageEvent r α x = ⋃ s : ValidPair r α x, stoppingCyl r α x s := by
  have hv₁_eq : x.1 + (r + α - 1) + 1 = x.1 + (r + α) := by omega
  have hv₂_eq : x.2 + (r - α - 1) + 1 = x.2 + (r - α) := by omega
  ext ω; simp only [mem_iUnion]
  refine ⟨fun ⟨hh, hv₁, hv₂⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ mem_stoppingCyl_imp hr1 hr2 hs⟩
  rw [outerHalts_def, outerStage1Halts_def] at hh; rcases hh with ⟨h1, h2⟩
  have hv₁' : outerV₁ r α ω = x.1 + (r + α - 1) + 1 := hv₁.trans hv₁_eq.symm
  obtain ⟨S₁, hS₁, hy₁⟩ := (ibsStageHalts_and_trials_eq_succ_iff hr1 (outerYSeq ω)).mp
    ⟨h1, by rwa [← outerV₁_def]⟩
  obtain ⟨S₂, hS₂, hy₂⟩ := (ibsStageHalts_and_trials_eq_succ_iff hr2
    (fun j ↦ outerYSeq ω ((x.1 + (r + α - 1) + 1) + j))).mp
      ⟨by rwa [outerStage2Halts_def, hv₁'] at h2,
        by rw [outerV₂_def, hv₁'] at hv₂; exact hv₂.trans hv₂_eq.symm⟩
  refine ⟨(⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩), fun j ↦ Fin.addCases ?_ ?_ j⟩
  · intro i; simpa [stoppingPrefixBits, Fin.append_left] using hy₁ i
  · intro i; simpa [stoppingPrefixBits, Fin.append_right] using hy₂ i
private theorem pairwise_disjoint_stoppingCyl (r α : ℕ) (x : ℕ × ℕ) :
    Pairwise (Function.onFun Disjoint (stoppingCyl r α x)) := by
  intro s₁ s₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ω hω₁ hω₂; apply hne
  have hbits : stoppingPrefixBits r α x s₁ = stoppingPrefixBits r α x s₂ :=
    funext fun j ↦ (hω₁ j).symm.trans (hω₂ j)
  have hb₁ : stagePrefixOfSet true s₁.1.1 = stagePrefixOfSet true s₂.1.1 := funext fun i ↦ by
    simpa [stoppingPrefixBits, Fin.append_left] using congrFun hbits (Fin.castAdd _ i)
  have hb₂ : stagePrefixOfSet false s₁.2.1 = stagePrefixOfSet false s₂.2.1 := funext fun i ↦ by
    simpa [stoppingPrefixBits, Fin.append_right] using congrFun hbits (Fin.natAdd _ i)
  exact Prod.ext (Subtype.ext (stagePrefixOfSet_injective true hb₁))
    (Subtype.ext (stagePrefixOfSet_injective false hb₂))
private theorem measurableSet_stoppingCyl (r α : ℕ) (x : ℕ × ℕ) (s : ValidPair r α x) :
    MeasurableSet (stoppingCyl r α x s) := measurableSet_outerBoolCyl _
private theorem measurableSet_outerStageEvent {r α : ℕ} (hr1 : 1 ≤ r + α) (hr2 : 1 ≤ r - α)
    (x : ℕ × ℕ) : MeasurableSet (outerStageEvent r α x) := by
  rw [outerStageEvent_eq_iUnion hr1 hr2]
  exact MeasurableSet.iUnion (measurableSet_stoppingCyl r α x)
private theorem pairwise_disjoint_outerStageEvent (r α : ℕ) :
    Pairwise (Function.onFun Disjoint (outerStageEvent r α)) := by
  rintro ⟨k₁, k₂⟩ ⟨k₁', k₂'⟩ hne; rw [Function.onFun, Set.disjoint_left]
  rintro ω ⟨_, hv₁, hv₂⟩ ⟨_, hv₁', hv₂'⟩; apply hne; ext <;> omega
private theorem outerHalts_eq_iUnion_outerStageEvent (r α : ℕ) :
    {ω : OuterSample | outerHalts r α ω} = ⋃ x : ℕ × ℕ, outerStageEvent r α x := by
  ext ω; simp only [mem_ofPred_eq, mem_iUnion, outerStageEvent]
  exact ⟨fun h ↦ ⟨(outerV₁ r α ω - (r + α), outerV₂ r α ω - (r - α)), h,
    (Nat.sub_add_cancel (le_outerV₁ r α ω)).symm,
    (Nat.sub_add_cancel (le_outerV₂ r α ω)).symm⟩, fun ⟨_, h, _, _⟩ ↦ h⟩
private theorem negativeBinomialWeightReal_natCast {m : ℕ} (hm : 1 ≤ m) (q : ℝ) (k : ℕ) :
    TauCeti.Probability.negativeBinomialWeightReal (m : ℝ) q k =
      (Nat.choose (k + (m - 1)) (m - 1) : ℝ) * q ^ m * (1 - q) ^ k := by
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (Nat.cast_nonneg m),
    show q.rpow (m : ℝ) = q ^ m from Real.rpow_natCast q m, Ring.multichoose_eq,
    show (m : ℝ) + (k : ℝ) - 1 = (((m - 1) + k : ℕ) : ℝ) by
      rw [Nat.cast_add, Nat.cast_sub hm]; ring,
    Ring.choose_natCast, add_comm (m - 1) k, Nat.choose_symm_add]
private theorem card_validPair (r α : ℕ) (x : ℕ × ℕ) :
    Fintype.card (ValidPair r α x) =
      Nat.choose (x.1 + (r + α - 1)) (r + α - 1) * Nat.choose (x.2 + (r - α - 1)) (r - α - 1) := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_fin, Finset.card_fin]
private abbrev outerNegBinomProd (k : EstimatorKind) (r : ℕ) (p₁ p₂ : ℝ) : Measure (ℕ × ℕ) :=
  (TauCeti.Probability.negativeBinomialMeasure ((r + k.adjSuccesses : ℕ) : ℝ)
      (transProb k p₁ p₂)).prod
    (TauCeti.Probability.negativeBinomialMeasure ((r - k.adjSuccesses : ℕ) : ℝ)
      (1 - transProb k p₁ p₂))
private theorem isProbabilityMeasure_outerNegBinom (k : EstimatorKind) (r : ℕ)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure
        ((r + k.adjSuccesses : ℕ) : ℝ) (transProb k p₁ p₂)) ∧
      IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure
        ((r - k.adjSuccesses : ℕ) : ℝ) (1 - transProb k p₁ p₂)) := by
  have hp := transProb_mem_Ioo k hp₁ hp₂
  exact ⟨TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg _)
      hp.1 hp.2.le, TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (Nat.cast_nonneg _) (sub_pos.mpr hp.2) (by linarith [hp.1])⟩
private theorem outerMeasure_real_stoppingCyl (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) (x : ℕ × ℕ)
    (s : ValidPair r k.adjSuccesses x) :
    (outerMeasure k p₁ p₂).real (stoppingCyl r k.adjSuccesses x s) =
      (transProb k p₁ p₂) ^ (r + k.adjSuccesses + x.2) *
        (1 - transProb k p₁ p₂) ^ (x.1 + (r - k.adjSuccesses)) := by
  have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
  have hS₁ : s.1.1.card = r + k.adjSuccesses - 1 := (Finset.mem_powersetCard.mp s.1.2).2
  have hS₂ : s.2.1.card = r - k.adjSuccesses - 1 := (Finset.mem_powersetCard.mp s.2.2).2
  let f : Bool → ℝ := fun b ↦ if b then transProb k p₁ p₂ else 1 - transProb k p₁ p₂
  rw [stoppingCyl, outerMeasure_real_outerBoolCyl k hp₁ hp₂]
  change (∏ j, f (stoppingPrefixBits r k.adjSuccesses x s j)) = _
  rw [stoppingPrefixBits, Fin.prod_univ_add]; simp only [Fin.append_left, Fin.append_right]
  rw [prod_stagePrefixOfSet true s.1.1 f, prod_stagePrefixOfSet false s.2.1 f, hS₁, hS₂]
  simp only [f, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    show r + k.adjSuccesses - 1 + 1 = r + k.adjSuccesses by omega,
    show r - k.adjSuccesses - 1 + 1 = r - k.adjSuccesses by omega, Nat.add_sub_cancel, pow_add]
  ring
private theorem outerMeasure_real_outerStageEvent (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) (x : ℕ × ℕ) :
    (outerMeasure k p₁ p₂).real (outerStageEvent r k.adjSuccesses x) =
      (outerNegBinomProd k r p₁ p₂).real {x} := by
  have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
  have hr1 : 1 ≤ r + k.adjSuccesses := by omega
  have hr2 : 1 ≤ r - k.adjSuccesses := by omega
  have hp := transProb_mem_Ioo k hp₁ hp₂
  rw [outerStageEvent_eq_iUnion hr1 hr2,
    measureReal_iUnion_fintype (pairwise_disjoint_stoppingCyl r k.adjSuccesses x)
      (measurableSet_stoppingCyl r k.adjSuccesses x)]
  simp_rw [outerMeasure_real_stoppingCyl k hr hp₁ hp₂ x]
  rw [Finset.sum_const, Finset.card_univ, card_validPair, nsmul_eq_mul, Nat.cast_mul,
    show ({x} : Set (ℕ × ℕ)) = ({x.1} : Set ℕ) ×ˢ ({x.2} : Set ℕ) by ext ⟨_, _⟩; simp,
    measureReal_prod_prod,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton (Nat.cast_nonneg _) hp.1 hp.2.le,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton (Nat.cast_nonneg _)
      (sub_pos.mpr hp.2) (by linarith [hp.1]),
    negativeBinomialWeightReal_natCast hr1, negativeBinomialWeightReal_natCast hr2,
    pow_add, pow_add]
  ring
private theorem outerMeasure_outerStageEvent (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) (x : ℕ × ℕ) :
    outerMeasure k p₁ p₂ (outerStageEvent r k.adjSuccesses x) =
      outerNegBinomProd k r p₁ p₂ {x} := by
  obtain ⟨_, _⟩ := isProbabilityMeasure_outerNegBinom k r hp₁ hp₂
  have hreal := outerMeasure_real_outerStageEvent k hr hp₁ hp₂ x
  rw [measureReal_def, measureReal_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-! ### Termination and product negative-binomial law of `(outerV₁, outerV₂)` -/

/-- Both inverse-binomial-sampling stages of the outer estimation procedure halt with probability
`1` under `outerMeasure k p₁ p₂` when `r ≥ 2` and `p₁, p₂ ∈ (0, 1)`. -/
theorem outerMeasure_outerHalts (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    outerMeasure k p₁ p₂ {ω | outerHalts r k.adjSuccesses ω} = 1 := by
  have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
  have hr1 : 1 ≤ r + k.adjSuccesses := by omega
  have hr2 : 1 ≤ r - k.adjSuccesses := by omega
  obtain ⟨_, _⟩ := isProbabilityMeasure_outerNegBinom k r hp₁ hp₂
  rw [outerHalts_eq_iUnion_outerStageEvent,
    measure_iUnion (pairwise_disjoint_outerStageEvent _ _)
      (measurableSet_outerStageEvent hr1 hr2)]
  simp_rw [outerMeasure_outerStageEvent k hr hp₁ hp₂]
  have huniv : (⋃ x : ℕ × ℕ, ({x} : Set (ℕ × ℕ))) = Set.univ := by ext x; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun x : ℕ × ℕ ↦ ({x} : Set (ℕ × ℕ))) :=
    fun _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [← measure_iUnion hdisj (fun _ ↦ MeasurableSet.of_discrete), huniv, measure_univ]

/-- Almost-sure termination of both outer IBS stages under `outerMeasure k p₁ p₂` for `r ≥ 2` and
`p₁, p₂ ∈ (0, 1)`. -/
theorem ae_outerMeasure_outerHalts (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∀ᵐ ω ∂(outerMeasure k p₁ p₂), outerHalts r k.adjSuccesses ω := by
  have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
  have hr1 : 1 ≤ r + k.adjSuccesses := by omega
  rw [ae_iff]
  change outerMeasure k p₁ p₂ ({ω | outerHalts r k.adjSuccesses ω}ᶜ) = 0
  rw [measure_compl (measurableSet_outerHalts hr1) (measure_ne_top _ _),
    outerMeasure_outerHalts k hr hp₁ hp₂, measure_univ, tsub_self]

/-- Joint product negative-binomial distribution of `(outerV₁ - (r + α), outerV₂ - (r - α))` under
`outerMeasure k p₁ p₂` for `r ≥ 2` and `p₁, p₂ ∈ (0, 1)`. -/
theorem hasLaw_outerIBSCounts (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    HasLaw
      (fun ω ↦ (outerV₁ r k.adjSuccesses ω - (r + k.adjSuccesses),
        outerV₂ r k.adjSuccesses ω - (r - k.adjSuccesses)))
      ((TauCeti.Probability.negativeBinomialMeasure ((r + k.adjSuccesses : ℕ) : ℝ)
          (transProb k p₁ p₂)).prod
        (TauCeti.Probability.negativeBinomialMeasure ((r - k.adjSuccesses : ℕ) : ℝ)
          (1 - transProb k p₁ p₂)))
      (outerMeasure k p₁ p₂) := by
  have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
  have hr1 : 1 ≤ r + k.adjSuccesses := by omega
  have hr2 : 1 ≤ r - k.adjSuccesses := by omega
  let f : OuterSample → ℕ × ℕ :=
    fun ω ↦ (outerV₁ r k.adjSuccesses ω - (r + k.adjSuccesses),
      outerV₂ r k.adjSuccesses ω - (r - k.adjSuccesses))
  have hf : Measurable f :=
    ((measurable_outerV₁ hr1).sub measurable_const).prodMk
      ((measurable_outerV₂ hr1 hr2).sub measurable_const)
  refine ⟨hf.aemeasurable, Measure.ext_of_singleton fun x ↦ ?_⟩
  rw [Measure.map_apply hf MeasurableSet.of_discrete, ← outerMeasure_outerStageEvent k hr hp₁ hp₂]
  have hsub : f ⁻¹' {x} = outerStageEvent r k.adjSuccesses x ∪
      (f ⁻¹' {x} ∩ {ω | outerHalts r k.adjSuccesses ω}ᶜ) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
      mem_ofPred_eq, outerStageEvent, f, Prod.ext_iff]
    by_cases hh : outerHalts r k.adjSuccesses ω
    · have hle₁ := le_outerV₁ r k.adjSuccesses ω
      have hle₂ := le_outerV₂ r k.adjSuccesses ω
      simp only [hh, not_true_eq_false, and_false, or_false, true_and]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩
    · simp [hh]
  have hnull : outerMeasure k p₁ p₂ (f ⁻¹' {x} ∩ {ω | outerHalts r k.adjSuccesses ω}ᶜ) = 0 :=
    measure_mono_null Set.inter_subset_right
      ((ae_iff (μ := outerMeasure k p₁ p₂)).mp (ae_outerMeasure_outerHalts k hr hp₁ hp₂))
  rw [hsub]
  exact le_antisymm ((measure_union_le _ _).trans (by simp [hnull]))
    (measure_mono Set.subset_union_left)

/-- Marginal negative-binomial law of `outerV₁ - (r + α)` under `outerMeasure k p₁ p₂`. -/
theorem hasLaw_outerV₁_sub (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    HasLaw (fun ω ↦ outerV₁ r k.adjSuccesses ω - (r + k.adjSuccesses))
      (TauCeti.Probability.negativeBinomialMeasure ((r + k.adjSuccesses : ℕ) : ℝ)
        (transProb k p₁ p₂))
      (outerMeasure k p₁ p₂) := by
  obtain ⟨_, _⟩ := isProbabilityMeasure_outerNegBinom k r hp₁ hp₂
  exact MeasureTheory.measurePreserving_fst.fun_comp_hasLaw (hasLaw_outerIBSCounts k hr hp₁ hp₂)

/-- Marginal negative-binomial law of `outerV₂ - (r - α)` under `outerMeasure k p₁ p₂`. -/
theorem hasLaw_outerV₂_sub (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    HasLaw (fun ω ↦ outerV₂ r k.adjSuccesses ω - (r - k.adjSuccesses))
      (TauCeti.Probability.negativeBinomialMeasure ((r - k.adjSuccesses : ℕ) : ℝ)
        (1 - transProb k p₁ p₂))
      (outerMeasure k p₁ p₂) := by
  obtain ⟨_, _⟩ := isProbabilityMeasure_outerNegBinom k r hp₁ hp₂
  exact MeasureTheory.measurePreserving_snd.fun_comp_hasLaw (hasLaw_outerIBSCounts k hr hp₁ hp₂)

/-- Statistical independence of the shifted outer IBS counts `outerV₁ - (r + α)` and
`outerV₂ - (r - α)` under `outerMeasure k p₁ p₂`. -/
theorem indepFun_outerV₁_sub_outerV₂_sub (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    IndepFun (fun ω ↦ outerV₁ r k.adjSuccesses ω - (r + k.adjSuccesses))
      (fun ω ↦ outerV₂ r k.adjSuccesses ω - (r - k.adjSuccesses))
      (outerMeasure k p₁ p₂) :=
  (indepFun_iff_hasLaw_prodMk_prod (hasLaw_outerV₁_sub k hr hp₁ hp₂)
    (hasLaw_outerV₂_sub k hr hp₁ hp₂)).mpr (hasLaw_outerIBSCounts k hr hp₁ hp₂)

/-- Statistical independence of the outer IBS trial counts `outerV₁` and `outerV₂` under
`outerMeasure k p₁ p₂`. -/
theorem indepFun_outerV₁_outerV₂ (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    IndepFun (outerV₁ r k.adjSuccesses) (outerV₂ r k.adjSuccesses) (outerMeasure k p₁ p₂) := by
  have hind := (indepFun_outerV₁_sub_outerV₂_sub k hr hp₁ hp₂).comp
    (Measurable.of_discrete (f := fun n : ℕ ↦ n + (r + k.adjSuccesses)))
    (Measurable.of_discrete (f := fun n : ℕ ↦ n + (r - k.adjSuccesses)))
  have h₁ : ((fun n : ℕ ↦ n + (r + k.adjSuccesses)) ∘
      fun ω ↦ outerV₁ r k.adjSuccesses ω - (r + k.adjSuccesses)) = outerV₁ r k.adjSuccesses :=
    funext fun ω ↦ Nat.sub_add_cancel (le_outerV₁ _ _ ω)
  have h₂ : ((fun n : ℕ ↦ n + (r - k.adjSuccesses)) ∘
      fun ω ↦ outerV₂ r k.adjSuccesses ω - (r - k.adjSuccesses)) = outerV₂ r k.adjSuccesses :=
    funext fun ω ↦ Nat.sub_add_cancel (le_outerV₂ _ _ ω)
  rwa [h₁, h₂] at hind

/-! ### Unified conditional-product moment and variance engine for cumulative sums -/

private def outerCumSum (r α : ℕ) (g : ℕ × ℕ × Bool → ℝ) (ω : OuterSample) : ℝ :=
  ∑ j ∈ Finset.range (outerV₁ r α ω + outerV₂ r α ω), g (ω j)
private def stoppingCondLin (r α : ℕ) (a₁ a₀ : ℝ) (x : ℕ × ℕ) : ℝ :=
  ((r + α + x.2 : ℕ) : ℝ) * a₁ + ((x.1 + (r - α) : ℕ) : ℝ) * a₀
private theorem measurable_outerCumSum {r α : ℕ} (hr1 : 1 ≤ r + α) (hr2 : 1 ≤ r - α)
    (g : ℕ × ℕ × Bool → ℝ) : Measurable (outerCumSum r α g) := by
  have hpfx : ∀ n : ℕ, Measurable (fun ω : OuterSample ↦ ∑ j ∈ Finset.range n, g (ω j)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show (fun ω : OuterSample ↦ ∑ j ∈ Finset.range (n + 1), g (ω j)) =
        fun ω ↦ (∑ j ∈ Finset.range n, g (ω j)) + g (ω n) from
          funext fun ω ↦ Finset.sum_range_succ _ n]
      exact ih.add ((Measurable.of_discrete (f := g)).comp (measurable_pi_apply n))
  intro B hB
  rw [show outerCumSum r α g ⁻¹' B = ⋃ n : ℕ, {ω | outerV₁ r α ω + outerV₂ r α ω = n} ∩
      ((fun ω ↦ ∑ j ∈ Finset.range n, g (ω j)) ⁻¹' B) by ext ω; simp [outerCumSum]]
  exact MeasurableSet.iUnion fun n ↦
    (((measurable_outerV₁ hr1).add (measurable_outerV₂ hr1 hr2))
      (MeasurableSet.singleton n)).inter (hpfx n hB)
private theorem outerCumSum_ae_eq_on_stoppingCyl (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    (p₁ p₂ : ℝ) (g : ℕ × ℕ × Bool → ℝ) (x : ℕ × ℕ) (s : ValidPair r k.adjSuccesses x) :
    outerCumSum r k.adjSuccesses g =ᵐ[cond (outerMeasure k p₁ p₂)
        (stoppingCyl r k.adjSuccesses x s)]
      fun ω ↦ ∑ j : Fin ((x.1 + (r + k.adjSuccesses - 1) + 1) +
        (x.2 + (r - k.adjSuccesses - 1) + 1)), g (ω j) := by
  have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
  have hr1 : 1 ≤ r + k.adjSuccesses := by omega
  have hr2 : 1 ≤ r - k.adjSuccesses := by omega
  have hae : ∀ᵐ ω ∂(cond (outerMeasure k p₁ p₂) (stoppingCyl r k.adjSuccesses x s)),
      ω ∈ stoppingCyl r k.adjSuccesses x s := by
    rw [ae_iff, show {ω | ω ∉ stoppingCyl r k.adjSuccesses x s} =
      (stoppingCyl r k.adjSuccesses x s)ᶜ from rfl,
      cond_apply (measurableSet_stoppingCyl _ _ x s), Set.inter_compl_self, measure_empty, mul_zero]
  filter_upwards [hae] with ω hω
  obtain ⟨_, hv₁, hv₂⟩ := mem_stoppingCyl_imp hr1 hr2 hω
  rw [outerCumSum, show outerV₁ r k.adjSuccesses ω + outerV₂ r k.adjSuccesses ω =
    (x.1 + (r + k.adjSuccesses - 1) + 1) + (x.2 + (r - k.adjSuccesses - 1) + 1) by omega,
    ← Fin.sum_univ_eq_sum_range]
private theorem sum_stoppingPrefixBits {r α : ℕ} (hr1 : 1 ≤ r + α) (hr2 : 1 ≤ r - α)
    (x : ℕ × ℕ) (s : ValidPair r α x) (f : Bool → ℝ) :
    (∑ j, f (stoppingPrefixBits r α x s j)) = stoppingCondLin r α (f true) (f false) x := by
  have hS₁ : s.1.1.card = r + α - 1 := (Finset.mem_powersetCard.mp s.1.2).2
  have hS₂ : s.2.1.card = r - α - 1 := (Finset.mem_powersetCard.mp s.2.2).2
  rw [stoppingPrefixBits, Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
  rw [sum_stagePrefixOfSet true s.1.1 f, sum_stagePrefixOfSet false s.2.1 f, hS₁, hS₂]
  simp only [stoppingCondLin, Bool.not_true, Bool.not_false,
    show r + α - 1 + 1 = r + α by omega, show r - α - 1 + 1 = r - α by omega, Nat.add_sub_cancel]
  push_cast; ring
private theorem memLp_and_integral_fin_sum {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (f : Fin n → Ω → ℝ) (hf : ∀ j, MemLp (f j) 2 μ) :
    MemLp (fun z ↦ ∑ j : Fin n, f j z) 2 μ ∧
      ∫ z, (∑ j : Fin n, f j z) ∂μ = ∑ j : Fin n, ∫ z, f j z ∂μ := by
  induction n with
  | zero =>
    refine ⟨by simp, by simp⟩
  | succ n ih =>
    obtain ⟨hm, hi⟩ := ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
    have hsum : (fun z ↦ ∑ j : Fin (n + 1), f j z) =
        fun z ↦ (∑ i : Fin n, f i.castSucc z) + f (Fin.last n) z :=
      funext fun z ↦ Fin.sum_univ_castSucc _
    refine ⟨by rw [hsum]; exact hm.add (hf (Fin.last n)), ?_⟩
    rw [hsum, integral_add (hm.integrable one_le_two) ((hf (Fin.last n)).integrable one_le_two),
      hi, Fin.sum_univ_castSucc]
private theorem cond_stoppingCyl_moments (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) {g : ℕ × ℕ × Bool → ℝ}
    (hg₁ : MemLp g 2 (cond (innerMeasure k p₁ p₂) innerRREventOne))
    (hg₀ : MemLp g 2 (cond (innerMeasure k p₁ p₂) innerRREventZero))
    (x : ℕ × ℕ) (s : ValidPair r k.adjSuccesses x) :
    let μ := innerMeasure k p₁ p₂
    let ν := cond (outerMeasure k p₁ p₂) (stoppingCyl r k.adjSuccesses x s)
    MemLp (outerCumSum r k.adjSuccesses g) 2 ν ∧
      (∫ ω, outerCumSum r k.adjSuccesses g ω ∂ν = stoppingCondLin r k.adjSuccesses
        (∫ q, g q ∂(cond μ innerRREventOne)) (∫ q, g q ∂(cond μ innerRREventZero)) x) ∧
      (∫ ω, (outerCumSum r k.adjSuccesses g ω) ^ 2 ∂ν =
        stoppingCondLin r k.adjSuccesses (variance g (cond μ innerRREventOne))
          (variance g (cond μ innerRREventZero)) x +
        (stoppingCondLin r k.adjSuccesses (∫ q, g q ∂(cond μ innerRREventOne))
          (∫ q, g q ∂(cond μ innerRREventZero)) x) ^ 2) := by
  have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
  have hr1 : 1 ≤ r + k.adjSuccesses := by omega
  have hr2 : 1 ≤ r - k.adjSuccesses := by omega
  let N := (x.1 + (r + k.adjSuccesses - 1) + 1) + (x.2 + (r - k.adjSuccesses - 1) + 1)
  let b : Fin N → Bool := stoppingPrefixBits r k.adjSuccesses x s
  let μ := innerMeasure k p₁ p₂
  let ν := cond (outerMeasure k p₁ p₂) (stoppingCyl r k.adjSuccesses x s)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_cond_outerBoolCyl k hp₁ hp₂ b
  let μs : Fin N → Measure (ℕ × ℕ × Bool) := fun j ↦ cond μ (eventForBit (b j))
  let _ : ∀ j : Fin N, IsProbabilityMeasure (μs j) :=
    fun j ↦ isProbabilityMeasure_cond_eventForBit k hp₁ hp₂ (b j)
  have hlaw := hasLaw_prefix_cond_outerBoolCyl k hp₁ hp₂ b
  have hg_bit : ∀ bit : Bool, MemLp g 2 (cond μ (eventForBit bit)) := by
    rintro (_ | _) <;> [exact hg₀; exact hg₁]
  let F : (Fin N → ℕ × ℕ × Bool) → ℝ := fun z ↦ ∑ j : Fin N, g (z j)
  have hcoord : ∀ j : Fin N, MemLp (fun z : Fin N → ℕ × ℕ × Bool ↦ g (z j)) 2 (Measure.pi μs) :=
    fun j ↦ (MeasureTheory.measurePreserving_eval μs j).hasLaw.memLp_comp (hg_bit (b j))
  obtain ⟨hF_mem, hF_sum⟩ :=
    memLp_and_integral_fin_sum (fun j (z : Fin N → ℕ × ℕ × Bool) ↦ g (z j)) hcoord
  have hae := outerCumSum_ae_eq_on_stoppingCyl k hr p₁ p₂ g x s
  have hS_mem : MemLp (outerCumSum r k.adjSuccesses g) 2 ν :=
    (hlaw.memLp_comp hF_mem).ae_eq hae.symm
  have hF_int : ∫ z, F z ∂(Measure.pi μs) =
      stoppingCondLin r k.adjSuccesses (∫ q, g q ∂(cond μ innerRREventOne))
        (∫ q, g q ∂(cond μ innerRREventZero)) x := by
    rw [show F = fun z ↦ ∑ j : Fin N, g (z j) from rfl, hF_sum]
    have hterm : ∀ j : Fin N, (∫ z : Fin N → ℕ × ℕ × Bool, g (z j) ∂(Measure.pi μs)) =
        (if stoppingPrefixBits r k.adjSuccesses x s j then ∫ q, g q ∂(cond μ innerRREventOne)
          else ∫ q, g q ∂(cond μ innerRREventZero)) := fun j ↦ by
      rw [show (fun z : Fin N → ℕ × ℕ × Bool ↦ g (z j)) = g ∘ Function.eval j from rfl,
        (MeasureTheory.measurePreserving_eval μs j).hasLaw.integral_comp
          Measurable.of_discrete.aestronglyMeasurable]
      dsimp only [μs, b]; cases stoppingPrefixBits r k.adjSuccesses x s j <;> simp [eventForBit]
    simp_rw [hterm]
    exact sum_stoppingPrefixBits hr1 hr2 x s (fun bit ↦
      if bit then ∫ q, g q ∂(cond μ innerRREventOne) else ∫ q, g q ∂(cond μ innerRREventZero))
  have hS_int : ∫ ω, outerCumSum r k.adjSuccesses g ω ∂ν = ∫ z, F z ∂(Measure.pi μs) :=
    (integral_congr_ae hae).trans (hlaw.integral_comp hF_mem.aestronglyMeasurable)
  have hF_var : variance F (Measure.pi μs) =
      stoppingCondLin r k.adjSuccesses (variance g (cond μ innerRREventOne))
        (variance g (cond μ innerRREventZero)) x := by
    have hv := ProbabilityTheory.variance_sum_pi (μ := μs) (X := fun _ q ↦ g q)
      (fun j ↦ hg_bit (b j))
    have hterm : ∀ j : Fin N, variance g (μs j) =
        (if stoppingPrefixBits r k.adjSuccesses x s j then variance g (cond μ innerRREventOne)
          else variance g (cond μ innerRREventZero)) := fun j ↦ by
      dsimp only [μs, b]; cases stoppingPrefixBits r k.adjSuccesses x s j <;> simp [eventForBit]
    change variance (fun z ↦ ∑ j : Fin N, g (z j)) (Measure.pi μs) = _
    rw [show (fun z : Fin N → ℕ × ℕ × Bool ↦ ∑ j : Fin N, g (z j)) = ∑ j, fun z ↦ g (z j) by
      funext z; simp, hv]
    simp_rw [hterm]
    exact sum_stoppingPrefixBits hr1 hr2 x s (fun bit ↦
      if bit then variance g (cond μ innerRREventOne) else variance g (cond μ innerRREventZero))
  have hS_sq : ∫ ω, (outerCumSum r k.adjSuccesses g ω) ^ 2 ∂ν =
      variance F (Measure.pi μs) + (∫ z, F z ∂(Measure.pi μs)) ^ 2 := by
    have hae_sq : (fun ω ↦ (outerCumSum r k.adjSuccesses g ω) ^ 2) =ᵐ[ν]
        ((fun z ↦ (F z) ^ 2) ∘ fun ω j ↦ ω j) := hae.mono fun ω hω ↦ by dsimp; rw [hω]
    have hcomp := (integral_congr_ae hae_sq).trans
      (hlaw.integral_comp hF_mem.integrable_sq.aestronglyMeasurable)
    have hv := variance_eq_sub hF_mem
    dsimp [Pi.pow_apply] at hv; linarith
  exact ⟨hS_mem, hS_int.trans hF_int, by rw [hS_sq, hF_var, hF_int]⟩
private theorem restrict_stoppingCyl_eq_smul (k : EstimatorKind) {r : ℕ}
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) (x : ℕ × ℕ)
    (s : ValidPair r k.adjSuccesses x) :
    (outerMeasure k p₁ p₂).restrict (stoppingCyl r k.adjSuccesses x s) =
      outerMeasure k p₁ p₂ (stoppingCyl r k.adjSuccesses x s) •
        cond (outerMeasure k p₁ p₂) (stoppingCyl r k.adjSuccesses x s) := by
  have h0 : outerMeasure k p₁ p₂ (stoppingCyl r k.adjSuccesses x s) ≠ 0 :=
    outerMeasure_outerBoolCyl_ne_zero k hp₁ hp₂ (stoppingPrefixBits r k.adjSuccesses x s)
  ext A hA
  rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul,
    cond_apply (measurableSet_stoppingCyl _ _ x s), Set.inter_comm,
    ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
private theorem integral_eq_of_stoppingCyl (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    {H : OuterSample → ℝ} (hH : Integrable H (outerMeasure k p₁ p₂))
    {c : ℕ × ℕ → ℝ} (hc : Integrable c (outerNegBinomProd k r p₁ p₂))
    (hcyl : ∀ (x : ℕ × ℕ) (s : ValidPair r k.adjSuccesses x),
      Integrable H (cond (outerMeasure k p₁ p₂) (stoppingCyl r k.adjSuccesses x s)) ∧
        ∫ ω, H ω ∂(cond (outerMeasure k p₁ p₂) (stoppingCyl r k.adjSuccesses x s)) = c x) :
    ∫ ω, H ω ∂(outerMeasure k p₁ p₂) = ∫ x, c x ∂(outerNegBinomProd k r p₁ p₂) := by
  have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
  have hr1 : 1 ≤ r + k.adjSuccesses := by omega
  have hr2 : 1 ≤ r - k.adjSuccesses := by omega
  let P := outerMeasure k p₁ p₂; let ν := outerNegBinomProd k r p₁ p₂
  have hrest : P.restrict {ω | outerHalts r k.adjSuccesses ω} = P :=
    Measure.restrict_eq_self_of_ae_mem (ae_outerMeasure_outerHalts k hr hp₁ hp₂)
  have huniv_ν : (⋃ x : ℕ × ℕ, ({x} : Set (ℕ × ℕ))) = Set.univ := by ext x; simp
  have hdisj_ν : Pairwise (Function.onFun Disjoint fun x : ℕ × ℕ ↦ ({x} : Set (ℕ × ℕ))) :=
    fun _ _ hne ↦ Set.disjoint_singleton.mpr hne
  have hsum_P : HasSum (fun x : ℕ × ℕ ↦ ∫ ω in outerStageEvent r k.adjSuccesses x, H ω ∂P)
      (∫ ω, H ω ∂P) := by
    conv in ∫ ω, H ω ∂P => rw [← hrest, outerHalts_eq_iUnion_outerStageEvent]
    exact hasSum_integral_iUnion (measurableSet_outerStageEvent hr1 hr2)
      (pairwise_disjoint_outerStageEvent r k.adjSuccesses) hH.integrableOn
  have hsum_ν : HasSum (fun x : ℕ × ℕ ↦ ∫ y in ({x} : Set (ℕ × ℕ)), c y ∂ν) (∫ x, c x ∂ν) := by
    conv in ∫ x, c x ∂ν => rw [← Measure.restrict_univ (μ := ν), ← huniv_ν]
    exact hasSum_integral_iUnion (fun _ ↦ MeasurableSet.of_discrete) hdisj_ν hc.integrableOn
  refine hsum_P.unique (hsum_ν.congr_fun fun x ↦ ?_)
  rw [outerStageEvent_eq_iUnion hr1 hr2,
    integral_iUnion_fintype (measurableSet_stoppingCyl r k.adjSuccesses x)
      (pairwise_disjoint_stoppingCyl r k.adjSuccesses x) fun s ↦ by
        rw [IntegrableOn, restrict_stoppingCyl_eq_smul k hp₁ hp₂ x s]
        exact (hcyl x s).1.smul_measure (measure_ne_top _ _)]
  have hterm : ∀ s : ValidPair r k.adjSuccesses x,
      (∫ ω in stoppingCyl r k.adjSuccesses x s, H ω ∂P) =
        P.real (stoppingCyl r k.adjSuccesses x s) * c x := fun s ↦ by
    rw [restrict_stoppingCyl_eq_smul k hp₁ hp₂ x s, integral_smul_measure, smul_eq_mul,
      ← measureReal_def, (hcyl x s).2]
  simp_rw [hterm]
  rw [← Finset.sum_mul,
    ← measureReal_iUnion_fintype (pairwise_disjoint_stoppingCyl r k.adjSuccesses x)
      (measurableSet_stoppingCyl r k.adjSuccesses x),
    ← outerStageEvent_eq_iUnion hr1 hr2, outerMeasure_real_outerStageEvent k hr hp₁ hp₂ x,
    setIntegral_congr_fun MeasurableSet.of_discrete (g := fun _ ↦ c x)
      (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]),
    setIntegral_const, smul_eq_mul]
private theorem prodNegBinom_moments {r₁ r₂ p : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hp : p ∈ Ioo 0 1) :
    let ν := (TauCeti.Probability.negativeBinomialMeasure r₁ p).prod
      (TauCeti.Probability.negativeBinomialMeasure r₂ (1 - p))
    MemLp (fun x : ℕ × ℕ ↦ (x.1 : ℝ)) 2 ν ∧ MemLp (fun x : ℕ × ℕ ↦ (x.2 : ℝ)) 2 ν ∧
      IndepFun (fun x : ℕ × ℕ ↦ (x.1 : ℝ)) (fun x : ℕ × ℕ ↦ (x.2 : ℝ)) ν ∧
      (∫ x : ℕ × ℕ, (x.1 : ℝ) ∂ν = r₁ * (1 - p) / p) ∧
      (∫ x : ℕ × ℕ, (x.2 : ℝ) ∂ν = r₂ * p / (1 - p)) ∧
      (variance (fun x : ℕ × ℕ ↦ (x.1 : ℝ)) ν = r₁ * (1 - p) / p ^ 2) ∧
      (variance (fun x : ℕ × ℕ ↦ (x.2 : ℝ)) ν = r₂ * p / (1 - p) ^ 2) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have h1p_le : 1 - p ≤ 1 := by linarith [hp.1]
  let μ₁ := TauCeti.Probability.negativeBinomialMeasure r₁ p
  let μ₂ := TauCeti.Probability.negativeBinomialMeasure r₂ (1 - p)
  have _ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr₁ hp.1 hp.2.le
  have _ : IsProbabilityMeasure μ₂ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr₂ h1p h1p_le
  have hm_cast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hfst := (MeasureTheory.measurePreserving_fst (μ := μ₁) (ν := μ₂)).hasLaw
  have hsnd := (MeasureTheory.measurePreserving_snd (μ := μ₁) (ν := μ₂)).hasLaw
  have hlaw₁ := (hasLaw_map (P := μ₁) hm_cast.aemeasurable).fun_comp hfst
  have hlaw₂ := (hasLaw_map (P := μ₂) hm_cast.aemeasurable).fun_comp hsnd
  have hm₁ := hlaw₁.memLp
    (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2)
  have hm₂ := hlaw₂.memLp
    (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2)
  have hind := ((indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id).comp hm_cast hm_cast
  refine ⟨hm₁, hm₂, hind,
    TauCeti.Probability.integral_of_hasLaw_map_cast_negativeBinomialMeasure hlaw₁ hr₁ hp.1 hp.2.le,
    ?_, TauCeti.Probability.variance_of_hasLaw_map_cast_negativeBinomialMeasure
      hlaw₁ hr₁ hp.1 hp.2.le, ?_⟩
  · rw [TauCeti.Probability.integral_of_hasLaw_map_cast_negativeBinomialMeasure
      hlaw₂ hr₂ h1p h1p_le]; ring
  · rw [TauCeti.Probability.variance_of_hasLaw_map_cast_negativeBinomialMeasure
      hlaw₂ hr₂ h1p h1p_le]; ring
private theorem outerCumSum_total_moments (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) {g : ℕ × ℕ × Bool → ℝ}
    (hg₁ : MemLp g 2 (cond (innerMeasure k p₁ p₂) innerRREventOne))
    (hg₀ : MemLp g 2 (cond (innerMeasure k p₁ p₂) innerRREventZero)) :
    MemLp (outerCumSum r k.adjSuccesses g) 2 (outerMeasure k p₁ p₂) ∧
      (∫ ω, outerCumSum r k.adjSuccesses g ω ∂(outerMeasure k p₁ p₂) =
        ∫ x, stoppingCondLin r k.adjSuccesses
          (∫ q, g q ∂(cond (innerMeasure k p₁ p₂) innerRREventOne))
          (∫ q, g q ∂(cond (innerMeasure k p₁ p₂) innerRREventZero)) x
          ∂(outerNegBinomProd k r p₁ p₂)) ∧
      (variance (outerCumSum r k.adjSuccesses g) (outerMeasure k p₁ p₂) =
        (∫ x, stoppingCondLin r k.adjSuccesses
          (variance g (cond (innerMeasure k p₁ p₂) innerRREventOne))
          (variance g (cond (innerMeasure k p₁ p₂) innerRREventZero)) x
          ∂(outerNegBinomProd k r p₁ p₂)) +
        variance (stoppingCondLin r k.adjSuccesses
          (∫ q, g q ∂(cond (innerMeasure k p₁ p₂) innerRREventOne))
          (∫ q, g q ∂(cond (innerMeasure k p₁ p₂) innerRREventZero)))
          (outerNegBinomProd k r p₁ p₂)) := by
  have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
  have hr1 : 1 ≤ r + k.adjSuccesses := by omega
  have hr2 : 1 ≤ r - k.adjSuccesses := by omega
  obtain ⟨_, _⟩ := isProbabilityMeasure_outerNegBinom k r hp₁ hp₂
  obtain ⟨hmK₁, hmK₂, _, _, _, _, _⟩ :=
    prodNegBinom_moments (r₁ := ((r + k.adjSuccesses : ℕ) : ℝ))
      (r₂ := ((r - k.adjSuccesses : ℕ) : ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (transProb_mem_Ioo k hp₁ hp₂)
  let P := outerMeasure k p₁ p₂; let ν := outerNegBinomProd k r p₁ p₂
  let m₁ := ∫ q, g q ∂(cond (innerMeasure k p₁ p₂) innerRREventOne)
  let m₀ := ∫ q, g q ∂(cond (innerMeasure k p₁ p₂) innerRREventZero)
  let v₁ := variance g (cond (innerMeasure k p₁ p₂) innerRREventOne)
  let v₀ := variance g (cond (innerMeasure k p₁ p₂) innerRREventZero)
  let meanAt := stoppingCondLin r k.adjSuccesses m₁ m₀
  let varAt := stoppingCondLin r k.adjSuccesses v₁ v₀
  let sqAt : ℕ × ℕ → ℝ := fun x ↦ varAt x + (meanAt x) ^ 2
  have hmeanAt_mem : MemLp meanAt 2 ν := by
    refine ((((memLp_const ((r + k.adjSuccesses : ℕ) : ℝ)).add hmK₂).mul_const m₁).add
      ((hmK₁.add (memLp_const ((r - k.adjSuccesses : ℕ) : ℝ))).mul_const m₀)).ae_eq
        (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [meanAt, stoppingCondLin]; push_cast; ring
  have hvarAt_int : Integrable varAt ν := by
    refine ((((integrable_const ((r + k.adjSuccesses : ℕ) : ℝ)).add
      (hmK₂.integrable one_le_two)).mul_const v₁).add (((hmK₁.integrable one_le_two).add
        (integrable_const ((r - k.adjSuccesses : ℕ) : ℝ))).mul_const v₀)).congr
          (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [varAt, stoppingCondLin]; push_cast; ring
  have hsqAt_int : Integrable sqAt ν := hvarAt_int.add hmeanAt_mem.integrable_sq
  have hsqAt_nonneg : ∀ x, 0 ≤ sqAt x := fun x ↦ by
    have hv₁ : 0 ≤ v₁ := variance_nonneg _ _; have hv₀ : 0 ≤ v₀ := variance_nonneg _ _
    dsimp [sqAt, varAt, stoppingCondLin]; positivity
  have hrest : P.restrict {ω | outerHalts r k.adjSuccesses ω} = P :=
    Measure.restrict_eq_self_of_ae_mem (ae_outerMeasure_outerHalts k hr hp₁ hp₂)
  have huniv_ν : (⋃ x : ℕ × ℕ, ({x} : Set (ℕ × ℕ))) = Set.univ := by ext x; simp
  have hdisj_ν : Pairwise (Function.onFun Disjoint fun x : ℕ × ℕ ↦ ({x} : Set (ℕ × ℕ))) :=
    fun _ _ hne ↦ Set.disjoint_singleton.mpr hne
  have hmeas_S : Measurable (outerCumSum r k.adjSuccesses g) := measurable_outerCumSum hr1 hr2 g
  have hS_mem : MemLp (outerCumSum r k.adjSuccesses g) 2 P := by
    rw [memLp_two_iff_integrable_sq hmeas_S.aestronglyMeasurable]
    refine ⟨(hmeas_S.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← hrest, outerHalts_eq_iUnion_outerStageEvent,
      lintegral_iUnion (measurableSet_outerStageEvent hr1 hr2)
        (pairwise_disjoint_outerStageEvent r k.adjSuccesses)]
    have hterm_ν : ∀ x : ℕ × ℕ,
        (∫⁻ ω in outerStageEvent r k.adjSuccesses x,
            ENNReal.ofReal ((outerCumSum r k.adjSuccesses g ω) ^ 2) ∂P) =
          ∫⁻ y in ({x} : Set (ℕ × ℕ)), ENNReal.ofReal (sqAt y) ∂ν := fun x ↦ by
      rw [outerStageEvent_eq_iUnion hr1 hr2,
        lintegral_iUnion (measurableSet_stoppingCyl r k.adjSuccesses x)
          (pairwise_disjoint_stoppingCyl r k.adjSuccesses x)]
      have hcyl : ∀ s : ValidPair r k.adjSuccesses x,
          (∫⁻ ω in stoppingCyl r k.adjSuccesses x s,
              ENNReal.ofReal ((outerCumSum r k.adjSuccesses g ω) ^ 2) ∂P) =
            P (stoppingCyl r k.adjSuccesses x s) * ENNReal.ofReal (sqAt x) := fun s ↦ by
        obtain ⟨hmem, _, hsq⟩ := cond_stoppingCyl_moments k hr hp₁ hp₂ hg₁ hg₀ x s
        rw [restrict_stoppingCyl_eq_smul k hp₁ hp₂ x s, lintegral_smul_measure, smul_eq_mul,
          ← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hsq]
      simp_rw [hcyl]
      rw [ENNReal.tsum_mul_right,
        ← measure_iUnion (pairwise_disjoint_stoppingCyl r k.adjSuccesses x)
          (measurableSet_stoppingCyl r k.adjSuccesses x),
        ← outerStageEvent_eq_iUnion hr1 hr2, outerMeasure_outerStageEvent k hr hp₁ hp₂ x,
        setLIntegral_congr_fun MeasurableSet.of_discrete (g := fun _ ↦ ENNReal.ofReal (sqAt x))
          (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]),
        setLIntegral_const, mul_comm]
    simp_rw [hterm_ν]
    rw [← lintegral_iUnion (fun _ ↦ MeasurableSet.of_discrete) hdisj_ν, huniv_ν,
      Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hsqAt_nonneg)).mp hsqAt_int.2
  have hint_eq : ∫ ω, outerCumSum r k.adjSuccesses g ω ∂P = ∫ x, meanAt x ∂ν :=
    integral_eq_of_stoppingCyl k hr hp₁ hp₂ (hS_mem.integrable one_le_two)
      (hmeanAt_mem.integrable one_le_two) fun x s ↦ by
        obtain ⟨hm, hi, _⟩ := cond_stoppingCyl_moments k hr hp₁ hp₂ hg₁ hg₀ x s
        exact ⟨hm.integrable one_le_two, hi⟩
  have hsq_eq : ∫ ω, (outerCumSum r k.adjSuccesses g ω) ^ 2 ∂P = ∫ x, sqAt x ∂ν :=
    integral_eq_of_stoppingCyl k hr hp₁ hp₂ hS_mem.integrable_sq hsqAt_int fun x s ↦ by
      obtain ⟨hm, _, hsq⟩ := cond_stoppingCyl_moments k hr hp₁ hp₂ hg₁ hg₀ x s
      exact ⟨hm.integrable_sq, hsq⟩
  have hvar_eq :
      variance (outerCumSum r k.adjSuccesses g) P = (∫ x, varAt x ∂ν) + variance meanAt ν := by
    have hvP := variance_eq_sub hS_mem; have hvν := variance_eq_sub hmeanAt_mem
    dsimp [Pi.pow_apply] at hvP hvν
    rw [hvP, hsq_eq, hint_eq, hvν, integral_add hvarAt_int hmeanAt_mem.integrable_sq]; ring
  exact ⟨hS_mem, hint_eq, hvar_eq⟩

private theorem memLp_cond_innerMeasure (k : EstimatorKind) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp innerRRT₁ 2 (cond (innerMeasure k p₁ p₂) innerRREventOne) ∧
      MemLp innerRRT₁ 2 (cond (innerMeasure k p₁ p₂) innerRREventZero) ∧
      MemLp innerRRT₂ 2 (cond (innerMeasure k p₁ p₂) innerRREventOne) ∧
      MemLp innerRRT₂ 2 (cond (innerMeasure k p₁ p₂) innerRREventZero) := by
  cases k <;> simp only [innerMeasure_rr, innerMeasure_lrr, innerMeasure_oddsRat, innerMeasure_lor]
  case rr | lrr =>
    exact ⟨memLp_innerRRT₁_cond_eventOne hp₁ hp₂, memLp_innerRRT₁_cond_eventZero hp₁ hp₂,
      memLp_innerRRT₂_cond_eventOne hp₁ hp₂, memLp_innerRRT₂_cond_eventZero hp₁ hp₂⟩
  case oddsRat | lor =>
    exact ⟨memLp_innerRRT₁_cond_eventOne_innerORMeasure hp₁ hp₂,
      memLp_innerRRT₁_cond_eventZero_innerORMeasure hp₁ hp₂,
      memLp_innerRRT₂_cond_eventOne_innerORMeasure hp₁ hp₂,
      memLp_innerRRT₂_cond_eventZero_innerORMeasure hp₁ hp₂⟩
private theorem outerU₁_eq_outerCumSum (r α : ℕ) :
    (fun ω : OuterSample ↦ (outerU₁ r α ω : ℝ)) = outerCumSum r α innerRRT₁ := by
  funext ω; simp [outerU₁_def, outerCumSum, innerRRT₁_def]
private theorem outerU₂_eq_outerCumSum (r α : ℕ) :
    (fun ω : OuterSample ↦ (outerU₂ r α ω : ℝ)) = outerCumSum r α innerRRT₂ := by
  funext ω; simp [outerU₂_def, outerCumSum, innerRRT₂_def]
private theorem inner_eq_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr) (p₁ p₂ : ℝ) :
    innerMeasure k p₁ p₂ = innerRRMeasure p₁ p₂ ∧ transProb k p₁ p₂ = rrTransProb p₁ p₂ := by
  rcases hk with rfl | rfl <;> simp
private theorem inner_eq_or {k : EstimatorKind} (hk : k = .oddsRat ∨ k = .lor) (p₁ p₂ : ℝ) :
    innerMeasure k p₁ p₂ = innerORMeasure p₁ p₂ ∧ transProb k p₁ p₂ = orTransProb p₁ p₂ := by
  rcases hk with rfl | rfl <;> simp

/-! ### `L²` integrability, expected input counts, odds-ratio pair identity, and `σ` bounds -/

/-- `L²` integrability of `outerU₁` under `outerMeasure k p₁ p₂` for all four estimator modes. -/
theorem memLp_outerU₁ (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp (fun ω ↦ (outerU₁ r k.adjSuccesses ω : ℝ)) 2 (outerMeasure k p₁ p₂) := by
  obtain ⟨hg₁, hg₀, _, _⟩ := memLp_cond_innerMeasure k hp₁ hp₂
  rw [outerU₁_eq_outerCumSum]; exact (outerCumSum_total_moments k hr hp₁ hp₂ hg₁ hg₀).1

/-- `L²` integrability of `outerU₂` under `outerMeasure k p₁ p₂` for all four estimator modes. -/
theorem memLp_outerU₂ (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp (fun ω ↦ (outerU₂ r k.adjSuccesses ω : ℝ)) 2 (outerMeasure k p₁ p₂) := by
  obtain ⟨_, _, hg₁, hg₀⟩ := memLp_cond_innerMeasure k hp₁ hp₂
  rw [outerU₂_eq_outerCumSum]; exact (outerCumSum_total_moments k hr hp₁ hp₂ hg₁ hg₀).1

/-- `L²` integrability of `outerPairs = max outerU₁ outerU₂` under `outerMeasure k p₁ p₂` for all
four estimator modes. -/
theorem memLp_outerPairs (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    MemLp (fun ω ↦ (outerPairs r k.adjSuccesses ω : ℝ)) 2 (outerMeasure k p₁ p₂) := by
  have h₁ := memLp_outerU₁ k hr hp₁ hp₂
  have h₂ := memLp_outerU₂ k hr hp₁ hp₂
  refine (((h₁.add h₂).const_mul (1 / 2)).add
    ((h₁.sub h₂).norm.const_mul (1 / 2))).ae_eq (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp [Real.norm_eq_abs]; rw [outerPairs_def, Nat.cast_max, max_eq_avg_add_abs_sub]; ring
private theorem integral_stoppingCondLin (k : EstimatorKind) {r : ℕ}
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) (a b : ℝ) :
    ∫ x, stoppingCondLin r k.adjSuccesses a b x ∂(outerNegBinomProd k r p₁ p₂) =
      (((r + k.adjSuccesses : ℕ) : ℝ) +
          ((r - k.adjSuccesses : ℕ) : ℝ) * transProb k p₁ p₂ / (1 - transProb k p₁ p₂)) * a +
        (((r + k.adjSuccesses : ℕ) : ℝ) * (1 - transProb k p₁ p₂) / transProb k p₁ p₂ +
          ((r - k.adjSuccesses : ℕ) : ℝ)) * b := by
  obtain ⟨_, _⟩ := isProbabilityMeasure_outerNegBinom k r hp₁ hp₂
  obtain ⟨hm₁, hm₂, _, hi₁, hi₂, _, _⟩ :=
    prodNegBinom_moments (r₁ := ((r + k.adjSuccesses : ℕ) : ℝ))
      (r₂ := ((r - k.adjSuccesses : ℕ) : ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (transProb_mem_Ioo k hp₁ hp₂)
  let r₁ : ℝ := ((r + k.adjSuccesses : ℕ) : ℝ); let r₂ : ℝ := ((r - k.adjSuccesses : ℕ) : ℝ)
  let ν := (TauCeti.Probability.negativeBinomialMeasure r₁ (transProb k p₁ p₂)).prod
    (TauCeti.Probability.negativeBinomialMeasure r₂ (1 - transProb k p₁ p₂))
  change ∫ x : ℕ × ℕ, stoppingCondLin r k.adjSuccesses a b x ∂ν = _
  have h1 : Integrable (fun x : ℕ × ℕ ↦ r₁ + (x.2 : ℝ)) ν :=
    (integrable_const r₁).add (hm₂.integrable one_le_two)
  have h2 : Integrable (fun x : ℕ × ℕ ↦ (x.1 : ℝ) + r₂) ν :=
    (hm₁.integrable one_le_two).add (integrable_const r₂)
  have heq : (fun x : ℕ × ℕ ↦ stoppingCondLin r k.adjSuccesses a b x) =
      (fun x ↦ (r₁ + (x.2 : ℝ)) * a) + (fun x ↦ ((x.1 : ℝ) + r₂) * b) := by
    funext x; dsimp [stoppingCondLin, r₁, r₂]; push_cast; ring
  calc ∫ x : ℕ × ℕ, stoppingCondLin r k.adjSuccesses a b x ∂ν
      = ∫ x : ℕ × ℕ, ((fun x : ℕ × ℕ ↦ (r₁ + (x.2 : ℝ)) * a) +
          (fun x : ℕ × ℕ ↦ ((x.1 : ℝ) + r₂) * b)) x ∂ν := congrArg (integral ν) heq
    _ = (∫ x : ℕ × ℕ, (r₁ + (x.2 : ℝ)) * a ∂ν) +
          (∫ x : ℕ × ℕ, ((x.1 : ℝ) + r₂) * b ∂ν) := integral_add (h1.mul_const a) (h2.mul_const b)
    _ = (∫ x : ℕ × ℕ, (r₁ + (x.2 : ℝ)) ∂ν) * a +
          (∫ x : ℕ × ℕ, ((x.1 : ℝ) + r₂) ∂ν) * b := by rw [integral_mul_const, integral_mul_const]
    _ = ((∫ _ : ℕ × ℕ, r₁ ∂ν) + (∫ x : ℕ × ℕ, (x.2 : ℝ) ∂ν)) * a +
          ((∫ x : ℕ × ℕ, (x.1 : ℝ) ∂ν) + (∫ _ : ℕ × ℕ, r₂ ∂ν)) * b := by
        rw [integral_add (integrable_const r₁) (hm₂.integrable one_le_two),
          integral_add (hm₁.integrable one_le_two) (integrable_const r₂)]
    _ = _ := by rw [integral_const, integral_const, probReal_univ, one_smul, one_smul, hi₁, hi₂]

/-- Expected first-population sample count `E[U₁] = (r + α) / p₁ + (r - α) / p₂` for relative-risk
and log-relative-risk estimation. -/
theorem integral_outerU₁_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr) {r : ℕ} (hr : 2 ≤ r)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (outerU₁ r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) =
      ((r + k.adjSuccesses : ℕ) : ℝ) / p₁ + ((r - k.adjSuccesses : ℕ) : ℝ) / p₂ := by
  obtain ⟨hg₁, hg₀, _, _⟩ := memLp_cond_innerMeasure k hp₁ hp₂
  have hinner := inner_eq_rr hk p₁ p₂
  rw [outerU₁_eq_outerCumSum, (outerCumSum_total_moments k hr hp₁ hp₂ hg₁ hg₀).2.1,
    integral_stoppingCondLin k hp₁ hp₂, hinner.1, hinner.2,
    integral_innerRRT₁_cond_eventOne hp₁ hp₂, integral_innerRRT₁_cond_eventZero hp₁ hp₂,
    one_sub_rrTransProb hp₁ hp₂, rrTransProb_apply]
  field_simp [hp₁.1.ne', hp₂.1.ne', (add_pos hp₁.1 hp₂.1).ne']; ring

/-- Expected second-population sample count `E[U₂] = (r + α) / p₁ + (r - α) / p₂` for relative-risk
and log-relative-risk estimation. -/
theorem integral_outerU₂_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr) {r : ℕ} (hr : 2 ≤ r)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (outerU₂ r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) =
      ((r + k.adjSuccesses : ℕ) : ℝ) / p₁ + ((r - k.adjSuccesses : ℕ) : ℝ) / p₂ := by
  obtain ⟨_, _, hg₁, hg₀⟩ := memLp_cond_innerMeasure k hp₁ hp₂
  have hinner := inner_eq_rr hk p₁ p₂
  rw [outerU₂_eq_outerCumSum, (outerCumSum_total_moments k hr hp₁ hp₂ hg₁ hg₀).2.1,
    integral_stoppingCondLin k hp₁ hp₂, hinner.1, hinner.2,
    integral_innerRRT₂_cond_eventOne hp₁ hp₂, integral_innerRRT₂_cond_eventZero hp₁ hp₂,
    one_sub_rrTransProb hp₁ hp₂, rrTransProb_apply]
  field_simp [hp₁.1.ne', hp₂.1.ne', (add_pos hp₁.1 hp₂.1).ne']; ring

/-- Almost-sure equality `outerU₁ = outerU₂` under `outerMeasure k p₁ p₂` for odds-ratio and
log-odds-ratio estimation. -/
theorem ae_outerU₁_eq_outerU₂_or {k : EstimatorKind} (hk : k = .oddsRat ∨ k = .lor)
    (r : ℕ) (p₁ p₂ : ℝ) :
    ∀ᵐ ω ∂(outerMeasure k p₁ p₂), outerU₁ r k.adjSuccesses ω = outerU₂ r k.adjSuccesses ω := by
  have hinner := (inner_eq_or hk p₁ p₂).1
  have hcoord : ∀ j : ℕ, ∀ᵐ ω ∂(outerMeasure k p₁ p₂), (ω j).1 = (ω j).2.1 := fun j ↦ by
    rw [outerMeasure_def, hinner]
    have hae : ∀ᵐ q ∂(innerORMeasure p₁ p₂), q.1 = q.2.1 := by
      filter_upwards [ae_innerORT₁_eq_innerORT₂ p₁ p₂] with ⟨t₁, t₂, b⟩ hq
      rw [innerRRT₁_apply, innerRRT₂_apply] at hq; exact Nat.cast_inj.mp hq
    exact (measurePreserving_eval_infinitePi
      (μ := fun _ : ℕ ↦ innerORMeasure p₁ p₂) j).quasiMeasurePreserving.ae hae
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  rw [outerU₁_def, outerU₂_def]; exact Finset.sum_congr rfl fun j _ ↦ hω j

/-- Expected first-population sample count
`E[U₁] = (r + α) / (p₁(1 - p₂)) + (r - α) / (p₂(1 - p₁))` for odds-ratio and log-odds-ratio
estimation. -/
theorem integral_outerU₁_or {k : EstimatorKind} (hk : k = .oddsRat ∨ k = .lor) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (outerU₁ r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) =
      ((r + k.adjSuccesses : ℕ) : ℝ) / (p₁ * (1 - p₂)) +
        ((r - k.adjSuccesses : ℕ) : ℝ) / (p₂ * (1 - p₁)) := by
  obtain ⟨hg₁, hg₀, _, _⟩ := memLp_cond_innerMeasure k hp₁ hp₂
  have hinner := inner_eq_or hk p₁ p₂
  rw [outerU₁_eq_outerCumSum, (outerCumSum_total_moments k hr hp₁ hp₂ hg₁ hg₀).2.1,
    integral_stoppingCondLin k hp₁ hp₂, hinner.1, hinner.2,
    integral_innerRRT₁_cond_eventOne_innerORMeasure hp₁ hp₂,
    integral_innerRRT₁_cond_eventZero_innerORMeasure hp₁ hp₂,
    one_sub_orTransProb hp₁ hp₂, orTransProb_apply]
  have ha : 0 < p₁ * (1 - p₂) := mul_pos hp₁.1 (sub_pos.mpr hp₂.2)
  have hb : 0 < p₂ * (1 - p₁) := mul_pos hp₂.1 (sub_pos.mpr hp₁.2)
  field_simp [hp₁.1.ne', hp₂.1.ne', (sub_pos.mpr hp₁.2).ne', (sub_pos.mpr hp₂.2).ne',
    (add_pos ha hb).ne']

/-- Expected second-population sample count
`E[U₂] = (r + α) / (p₁(1 - p₂)) + (r - α) / (p₂(1 - p₁))` for odds-ratio and log-odds-ratio
estimation. -/
theorem integral_outerU₂_or {k : EstimatorKind} (hk : k = .oddsRat ∨ k = .lor) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (outerU₂ r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) =
      ((r + k.adjSuccesses : ℕ) : ℝ) / (p₁ * (1 - p₂)) +
        ((r - k.adjSuccesses : ℕ) : ℝ) / (p₂ * (1 - p₁)) := by
  have hae : (fun ω ↦ (outerU₂ r k.adjSuccesses ω : ℝ)) =ᵐ[outerMeasure k p₁ p₂]
      fun ω ↦ (outerU₁ r k.adjSuccesses ω : ℝ) :=
    (ae_outerU₁_eq_outerU₂_or hk r p₁ p₂).mono fun _ hω ↦ congrArg Nat.cast hω.symm
  rw [integral_congr_ae hae, integral_outerU₁_or hk hr hp₁ hp₂]

/-- Expected pair count `E[U] = (r + α) / (p₁(1 - p₂)) + (r - α) / (p₂(1 - p₁))` for odds-ratio and
log-odds-ratio estimation. -/
theorem integral_outerPairs_or {k : EstimatorKind} (hk : k = .oddsRat ∨ k = .lor) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) =
      ((r + k.adjSuccesses : ℕ) : ℝ) / (p₁ * (1 - p₂)) +
        ((r - k.adjSuccesses : ℕ) : ℝ) / (p₂ * (1 - p₁)) := by
  have hae : (fun ω ↦ (outerPairs r k.adjSuccesses ω : ℝ)) =ᵐ[outerMeasure k p₁ p₂]
      fun ω ↦ (outerU₁ r k.adjSuccesses ω : ℝ) :=
    (ae_outerU₁_eq_outerU₂_or hk r p₁ p₂).mono fun ω hω ↦ by
      dsimp only; rw [outerPairs_def, hω, max_self]
  rw [integral_congr_ae hae, integral_outerU₁_or hk hr hp₁ hp₂]

/-- Strictly positive expected pair count `0 < E[U]` across all four estimator modes when `r ≥ 2`
and `p₁, p₂ ∈ (0, 1)`. -/
theorem integral_outerPairs_pos (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    0 < ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) := by
  have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
  have hr1 : 0 < ((r + k.adjSuccesses : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + _)
  have hr2 : 0 < ((r - k.adjSuccesses : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - _)
  refine lt_of_lt_of_le ?_ (integral_mono ((memLp_outerU₁ k hr hp₁ hp₂).integrable one_le_two)
    ((memLp_outerPairs k hr hp₁ hp₂).integrable one_le_two) fun ω ↦ by
      rw [outerPairs_def]; exact_mod_cast le_max_left _ _)
  cases k
  case rr | lrr =>
    rw [integral_outerU₁_rr (by first | exact Or.inl rfl | exact Or.inr rfl) hr hp₁ hp₂]
    exact add_pos (div_pos hr1 hp₁.1) (div_pos hr2 hp₂.1)
  case oddsRat | lor =>
    rw [integral_outerU₁_or (by first | exact Or.inl rfl | exact Or.inr rfl) hr hp₁ hp₂]
    exact add_pos (div_pos hr1 (mul_pos hp₁.1 (sub_pos.mpr hp₂.2)))
      (div_pos hr2 (mul_pos hp₂.1 (sub_pos.mpr hp₁.2)))

/-- Unit sampling efficiency factor `σ = 1` for odds-ratio and log-odds-ratio estimation when
`r ≥ 2` and `p₁, p₂ ∈ (0, 1)`. -/
theorem samplingEffFactor_or {k : EstimatorKind} (hk : k = .oddsRat ∨ k = .lor) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    samplingEffFactor k r p₁ p₂ = 1 := by
  have hpos := integral_outerPairs_pos k hr hp₁ hp₂
  rw [samplingEffFactor_def,
    integral_add ((memLp_outerU₁ k hr hp₁ hp₂).integrable one_le_two)
      ((memLp_outerU₂ k hr hp₁ hp₂).integrable one_le_two),
    integral_outerU₁_or hk hr hp₁ hp₂, integral_outerU₂_or hk hr hp₁ hp₂,
    ← integral_outerPairs_or hk hr hp₁ hp₂]
  field_simp [hpos.ne']; ring

/-- Universal bounds `1 / 2 ≤ samplingEffFactor k r p₁ p₂ ≤ 1` for all four estimator modes when
`r ≥ 2` and `p₁, p₂ ∈ (0, 1)`. -/
theorem samplingEffFactor_mem_Icc (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    samplingEffFactor k r p₁ p₂ ∈ Icc (1 / 2) 1 := by
  have hden : 0 < 2 * ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) :=
    mul_pos two_pos (integral_outerPairs_pos k hr hp₁ hp₂)
  have hint_sum : Integrable
      (fun ω ↦ (outerU₁ r k.adjSuccesses ω : ℝ) + (outerU₂ r k.adjSuccesses ω : ℝ))
      (outerMeasure k p₁ p₂) :=
    ((memLp_outerU₁ k hr hp₁ hp₂).integrable one_le_two).add
      ((memLp_outerU₂ k hr hp₁ hp₂).integrable one_le_two)
  have hint_pairs := (memLp_outerPairs k hr hp₁ hp₂).integrable one_le_two
  rw [samplingEffFactor_def]
  refine ⟨(le_div_iff₀ hden).mpr ?_, (div_le_one hden).mpr ?_⟩
  · have hle := integral_mono hint_pairs hint_sum fun ω ↦ by
      rw [outerPairs_def, Nat.cast_max]
      exact max_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
        (le_add_of_nonneg_left (Nat.cast_nonneg _))
    linarith
  · rw [← integral_const_mul]
    exact integral_mono hint_sum (hint_pairs.const_mul 2) fun ω ↦ by
      rw [outerPairs_def, Nat.cast_max]
      linarith [le_max_left (outerU₁ r k.adjSuccesses ω : ℝ) (outerU₂ r k.adjSuccesses ω : ℝ),
        le_max_right (outerU₁ r k.adjSuccesses ω : ℝ) (outerU₂ r k.adjSuccesses ω : ℝ)]

/-! ### Difference variance, strict Jensen inequality, pair-count bound, and rare-event limit -/

/-- Exact variance `Var[U₁ - U₂] = 2 * ((r + α) / p₁ + (r - α) / p₂)` for relative-risk and
log-relative-risk estimation. -/
theorem variance_sub_outerU_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    variance (fun ω ↦ (outerU₁ r k.adjSuccesses ω : ℝ) - (outerU₂ r k.adjSuccesses ω : ℝ))
        (outerMeasure k p₁ p₂) =
      2 * (((r + k.adjSuccesses : ℕ) : ℝ) / p₁ + ((r - k.adjSuccesses : ℕ) : ℝ) / p₂) := by
  obtain ⟨hg₁₁, hg₁₀, hg₂₁, hg₂₀⟩ := memLp_cond_innerMeasure k hp₁ hp₂
  have hinner := inner_eq_rr hk p₁ p₂
  have hsub_eq : (fun ω : OuterSample ↦
      (outerU₁ r k.adjSuccesses ω : ℝ) - (outerU₂ r k.adjSuccesses ω : ℝ)) =
      outerCumSum r k.adjSuccesses (innerRRT₁ - innerRRT₂) := by
    funext ω; simp [outerU₁_def, outerU₂_def, outerCumSum, innerRRT₁_def, innerRRT₂_def,
      Finset.sum_sub_distrib]
  rw [hsub_eq, (outerCumSum_total_moments k hr hp₁ hp₂ (hg₁₁.sub hg₂₁) (hg₁₀.sub hg₂₀)).2.2,
    integral_stoppingCondLin k hp₁ hp₂]
  obtain ⟨_, _⟩ := isProbabilityMeasure_outerNegBinom k r hp₁ hp₂
  obtain ⟨hmK₁, hmK₂, hindK, _, _, hvK₁, hvK₂⟩ :=
    prodNegBinom_moments (r₁ := ((r + k.adjSuccesses : ℕ) : ℝ))
      (r₂ := ((r - k.adjSuccesses : ℕ) : ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (transProb_mem_Ioo k hp₁ hp₂)
  have hv₁ : variance (innerRRT₁ - innerRRT₂) (cond (innerMeasure k p₁ p₂) innerRREventOne) =
      2 * (p₁ * (1 - p₂) + p₂ * (1 - p₁)) / (p₁ + p₂) ^ 2 := by
    rw [hinner.1]; exact variance_sub_innerRR_cond_eventOne hp₁ hp₂
  have hv₀ : variance (innerRRT₁ - innerRRT₂) (cond (innerMeasure k p₁ p₂) innerRREventZero) =
      2 * (p₁ * (1 - p₂) + p₂ * (1 - p₁)) / (p₁ + p₂) ^ 2 := by
    rw [hinner.1]; exact variance_sub_innerRR_cond_eventZero hp₁ hp₂
  have hm₁ : (∫ q, (innerRRT₁ - innerRRT₂) q ∂(cond (innerMeasure k p₁ p₂) innerRREventOne)) =
      2 * p₂ / (p₁ + p₂) := by
    rw [hinner.1]
    change ∫ q, innerRRT₁ q - innerRRT₂ q ∂(cond (innerRRMeasure p₁ p₂) innerRREventOne) = _
    rw [integral_sub (memLp_innerRRT₁_cond_eventOne hp₁ hp₂ |>.integrable one_le_two)
      (memLp_innerRRT₂_cond_eventOne hp₁ hp₂ |>.integrable one_le_two),
      integral_innerRRT₁_cond_eventOne hp₁ hp₂, integral_innerRRT₂_cond_eventOne hp₁ hp₂]; ring
  have hm₀ : (∫ q, (innerRRT₁ - innerRRT₂) q ∂(cond (innerMeasure k p₁ p₂) innerRREventZero)) =
      -2 * p₁ / (p₁ + p₂) := by
    rw [hinner.1]
    change ∫ q, innerRRT₁ q - innerRRT₂ q ∂(cond (innerRRMeasure p₁ p₂) innerRREventZero) = _
    rw [integral_sub (memLp_innerRRT₁_cond_eventZero hp₁ hp₂ |>.integrable one_le_two)
      (memLp_innerRRT₂_cond_eventZero hp₁ hp₂ |>.integrable one_le_two),
      integral_innerRRT₁_cond_eventZero hp₁ hp₂, integral_innerRRT₂_cond_eventZero hp₁ hp₂]; ring
  let a₁ := -2 * p₁ / (p₁ + p₂)
  let a₂ := 2 * p₂ / (p₁ + p₂)
  have hmeanAt : stoppingCondLin r k.adjSuccesses
      (∫ q, (innerRRT₁ - innerRRT₂) q ∂(cond (innerMeasure k p₁ p₂) innerRREventOne))
      (∫ q, (innerRRT₁ - innerRRT₂) q ∂(cond (innerMeasure k p₁ p₂) innerRREventZero)) =
      fun x : ℕ × ℕ ↦ (a₁ * (x.1 : ℝ) + a₂ * (x.2 : ℝ)) +
        (((r + k.adjSuccesses : ℕ) : ℝ) * a₂ + ((r - k.adjSuccesses : ℕ) : ℝ) * a₁) := by
    funext x; rw [hm₁, hm₀]; dsimp [stoppingCondLin, a₁, a₂]; push_cast; ring
  have hind_lin : IndepFun (fun x : ℕ × ℕ ↦ a₁ * (x.1 : ℝ)) (fun x : ℕ × ℕ ↦ a₂ * (x.2 : ℝ))
      (outerNegBinomProd k r p₁ p₂) :=
    hindK.comp (measurable_const_mul a₁) (measurable_const_mul a₂)
  rw [hv₁, hv₀, hmeanAt, variance_add_const Measurable.of_discrete.aestronglyMeasurable,
    show (fun x : ℕ × ℕ ↦ a₁ * (x.1 : ℝ) + a₂ * (x.2 : ℝ)) =
      (fun x ↦ a₁ * (x.1 : ℝ)) + (fun x ↦ a₂ * (x.2 : ℝ)) from rfl,
    hind_lin.variance_add (hmK₁.const_mul a₁) (hmK₂.const_mul a₂),
    variance_const_mul, variance_const_mul, hvK₁, hvK₂]
  dsimp [a₁, a₂]
  rw [hinner.2, one_sub_rrTransProb hp₁ hp₂, rrTransProb_apply]
  field_simp [hp₁.1.ne', hp₂.1.ne', (add_pos hp₁.1 hp₂.1).ne']; ring

private theorem exists_witness_abs_sub_outerU_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr)
    {r : ℕ} (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ A : Set OuterSample, MeasurableSet A ∧ outerMeasure k p₁ p₂ A ≠ 0 ∧
      ∀ ω ∈ A, |(outerU₁ r k.adjSuccesses ω : ℝ) - (outerU₂ r k.adjSuccesses ω : ℝ)| =
        |(((r + k.adjSuccesses) * m : ℕ) : ℝ) - ((r - k.adjSuccesses : ℕ) : ℝ)| := by
  let α := k.adjSuccesses
  have hα : α ≤ 1 := k.adjSuccesses_le_one
  have hr1 : 1 ≤ r + α := by omega
  have hr2 : 1 ≤ r - α := by omega
  let w : Fin ((r + α) + (r - α)) → ℕ × ℕ × Bool :=
    Fin.append (fun _ : Fin (r + α) ↦ (m, 0, true)) (fun _ : Fin (r - α) ↦ (0, 1, false))
  refine ⟨outerRectCyl (fun j ↦ {w j}), measurableSet_outerRectCyl _, ?_, ?_⟩
  · rw [← measureReal_ne_zero_iff, outerMeasure_real_outerRectCyl]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    rw [(inner_eq_rr hk p₁ p₂).1, innerRRMeasure_real_singleton hp₁ hp₂]
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j
    · simp only [w, Fin.append_left, innerRRWeightReal_true, hm, ↓reduceIte]
      have hc : 0 < Nat.choose (m + 0 - 1) (m - 1) := Nat.choose_pos (by omega)
      have h1 : 0 < 1 - p₁ := sub_pos.mpr hp₁.2
      have hp₁0 : 0 < p₁ := hp₁.1
      positivity
    · simp only [w, Fin.append_right, innerRRWeightReal_false, le_rfl, ↓reduceIte]
      rw [show (Nat.choose (0 + 1 - 1) 0 : ℝ) * (1 - p₁) ^ 0 * (1 - p₂) ^ (1 - 1) * p₂ /
          2 ^ (0 + 1) = p₂ / 2 by norm_num]
      exact (div_pos hp₂.1 two_pos).ne'
  · intro ω hω
    have hω_eq : ∀ j : Fin ((r + α) + (r - α)), ω j = w j :=
      fun j ↦ Set.mem_singleton_iff.mp (hω j)
    have hc₁_eq : 0 + (r + α - 1) + 1 = r + α := by omega
    have hc₂_eq : 0 + (r - α - 1) + 1 = r - α := by omega
    have hcyl : ω ∈ stoppingCyl r α (0, 0)
        (⟨Finset.univ, by simp⟩, ⟨Finset.univ, by simp⟩) := fun j ↦ by
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · have hj := hω_eq (Fin.castAdd (r - α) (Fin.cast hc₁_eq i))
        have hval : (Fin.castAdd (0 + (r - α - 1) + 1) i : ℕ) =
            (Fin.castAdd (r - α) (Fin.cast hc₁_eq i) : ℕ) := rfl
        rw [stoppingPrefixBits, Fin.append_left, outerYSeq_apply, hval, hj]
        simp only [w, Fin.append_left]
        exact Fin.lastCases (by simp [stagePrefixOfSet]) (fun _ ↦ by simp [stagePrefixOfSet]) i
      · have hj := hω_eq (Fin.natAdd (r + α) (Fin.cast hc₂_eq i))
        have hval : (Fin.natAdd (0 + (r + α - 1) + 1) i : ℕ) =
            (Fin.natAdd (r + α) (Fin.cast hc₂_eq i) : ℕ) := by simp [Fin.val_natAdd]; omega
        rw [stoppingPrefixBits, Fin.append_right, outerYSeq_apply, hval, hj]
        simp only [w, Fin.append_right]
        exact Fin.lastCases (by simp [stagePrefixOfSet]) (fun _ ↦ by simp [stagePrefixOfSet]) i
    obtain ⟨_, hv₁, hv₂⟩ := mem_stoppingCyl_imp hr1 hr2 hcyl
    have hlen : outerV₁ r α ω + outerV₂ r α ω = (r + α) + (r - α) := by omega
    have hu₁ : outerU₁ r α ω = (r + α) * m := by
      rw [outerU₁_def, hlen, ← Fin.sum_univ_eq_sum_range,
        Finset.sum_congr rfl (fun j _ ↦ congrArg Prod.fst (hω_eq j)), Fin.sum_univ_add]
      simp [w, Fin.append_left, Fin.append_right]
    have hu₂ : outerU₂ r α ω = r - α := by
      rw [outerU₂_def, hlen, ← Fin.sum_univ_eq_sum_range,
        Finset.sum_congr rfl (fun j _ ↦ congrArg (fun q ↦ q.2.1) (hω_eq j)), Fin.sum_univ_add]
      simp [w, Fin.append_left, Fin.append_right]
    rw [hu₁, hu₂]
private theorem exists_mem_of_ae {P : Measure OuterSample} {A : Set OuterSample} (hA : P A ≠ 0)
    {p : OuterSample → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∃ ω ∈ A, p ω := by
  obtain ⟨ω, hω₁, hω₂⟩ := nonempty_iff_ne_empty.mpr fun hemp : A ∩ {ω | p ω} = ∅ ↦ hA <|
    measure_mono_null (Set.disjoint_iff_inter_eq_empty.mpr hemp |>.subset_compl_right)
      (ae_iff.mp hp)
  exact ⟨ω, hω₁, hω₂⟩

/-- Strict Jensen inequality `E[|U₁ - U₂|] < √(Var[U₁ - U₂])` for relative-risk and
log-relative-risk estimation when `r ≥ 2` and `p₁, p₂ ∈ (0, 1)`. -/
theorem integral_abs_sub_outerU_lt_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, |(outerU₁ r k.adjSuccesses ω : ℝ) - (outerU₂ r k.adjSuccesses ω : ℝ)|
        ∂(outerMeasure k p₁ p₂) <
      Real.sqrt
        (variance (fun ω ↦ (outerU₁ r k.adjSuccesses ω : ℝ) - (outerU₂ r k.adjSuccesses ω : ℝ))
          (outerMeasure k p₁ p₂)) := by
  let P := outerMeasure k p₁ p₂
  let D : OuterSample → ℝ :=
    fun ω ↦ (outerU₁ r k.adjSuccesses ω : ℝ) - (outerU₂ r k.adjSuccesses ω : ℝ)
  let Z : OuterSample → ℝ := fun ω ↦ |D ω|
  have hD_mem : MemLp D 2 P := (memLp_outerU₁ k hr hp₁ hp₂).sub (memLp_outerU₂ k hr hp₁ hp₂)
  have hZ_mem : MemLp Z 2 P := hD_mem.norm
  have hD_int : ∫ ω, D ω ∂P = 0 := by
    rw [integral_sub ((memLp_outerU₁ k hr hp₁ hp₂).integrable one_le_two)
      ((memLp_outerU₂ k hr hp₁ hp₂).integrable one_le_two),
      integral_outerU₁_rr hk hr hp₁ hp₂, integral_outerU₂_rr hk hr hp₁ hp₂, sub_self]
  have hvar_rel : variance Z P = variance D P - (∫ ω, Z ω ∂P) ^ 2 := by
    have hvZ := variance_eq_sub hZ_mem
    have hvD := variance_eq_sub hD_mem
    dsimp [Pi.pow_apply, Z] at hvZ hvD
    simp_rw [sq_abs] at hvZ; rw [hD_int] at hvD; linarith
  have hvarZ_ne : variance Z P ≠ 0 := fun h0 ↦ by
    have hae := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hZ_mem h0
    obtain ⟨A₁, _, hA₁_ne, hA₁_val⟩ := exists_witness_abs_sub_outerU_rr hk hr hp₁ hp₂ 1 le_rfl
    obtain ⟨A₂, _, hA₂_ne, hA₂_val⟩ := exists_witness_abs_sub_outerU_rr hk hr hp₁ hp₂ 2 (by omega)
    obtain ⟨ω₁, hω₁A, hω₁c⟩ := exists_mem_of_ae hA₁_ne hae
    obtain ⟨ω₂, hω₂A, hω₂c⟩ := exists_mem_of_ae hA₂_ne hae
    have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
    have hc₁ := (hA₁_val ω₁ hω₁A).symm.trans hω₁c
    have hc₂ := (hA₂_val ω₂ hω₂A).symm.trans hω₂c
    have hle₁ : ((r - k.adjSuccesses : ℕ) : ℝ) ≤ (((r + k.adjSuccesses) * 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r - k.adjSuccesses ≤ (r + k.adjSuccesses) * 1)
    have hle₂ : ((r - k.adjSuccesses : ℕ) : ℝ) ≤ (((r + k.adjSuccesses) * 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r - k.adjSuccesses ≤ (r + k.adjSuccesses) * 2)
    rw [abs_of_nonneg (sub_nonneg.mpr hle₁)] at hc₁
    rw [abs_of_nonneg (sub_nonneg.mpr hle₂)] at hc₂
    have hnat : (r + k.adjSuccesses) * 1 = (r + k.adjSuccesses) * 2 :=
      Nat.cast_inj.mp (by linarith : (((r + k.adjSuccesses) * 1 : ℕ) : ℝ) =
        (((r + k.adjSuccesses) * 2 : ℕ) : ℝ))
    omega
  have hvarZ_pos : 0 < variance Z P := lt_of_le_of_ne (variance_nonneg Z P) hvarZ_ne.symm
  have hZ_nonneg : 0 ≤ ∫ ω, Z ω ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  calc ∫ ω, Z ω ∂P = Real.sqrt ((∫ ω, Z ω ∂P) ^ 2) := (Real.sqrt_sq hZ_nonneg).symm
    _ < Real.sqrt (variance D P) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- Strict upper bound
`E[U] < (r + α) / p₁ + (r - α) / p₂ + √((r + α) / (2 p₁) + (r - α) / (2 p₂))` on the expected pair
count for relative-risk and log-relative-risk estimation. -/
theorem integral_outerPairs_lt_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂) <
      ((r + k.adjSuccesses : ℕ) : ℝ) / p₁ + ((r - k.adjSuccesses : ℕ) : ℝ) / p₂ +
        Real.sqrt (((r + k.adjSuccesses : ℕ) : ℝ) / (2 * p₁) +
          ((r - k.adjSuccesses : ℕ) : ℝ) / (2 * p₂)) := by
  let u₁ : OuterSample → ℝ := fun ω ↦ (outerU₁ r k.adjSuccesses ω : ℝ)
  let u₂ : OuterSample → ℝ := fun ω ↦ (outerU₂ r k.adjSuccesses ω : ℝ)
  have h₁ : Integrable u₁ (outerMeasure k p₁ p₂) :=
    (memLp_outerU₁ k hr hp₁ hp₂).integrable one_le_two
  have h₂ : Integrable u₂ (outerMeasure k p₁ p₂) :=
    (memLp_outerU₂ k hr hp₁ hp₂).integrable one_le_two
  have hsum : Integrable (fun ω ↦ u₁ ω + u₂ ω) (outerMeasure k p₁ p₂) := h₁.add h₂
  have habs : Integrable (fun ω ↦ |u₁ ω - u₂ ω|) (outerMeasure k p₁ p₂) :=
    ((memLp_outerU₁ k hr hp₁ hp₂).sub (memLp_outerU₂ k hr hp₁ hp₂)).norm.integrable one_le_two
  have heq : (fun ω ↦ (outerPairs r k.adjSuccesses ω : ℝ)) =
      fun ω ↦ (u₁ ω + u₂ ω) / 2 + |u₁ ω - u₂ ω| / 2 := by
    funext ω; rw [outerPairs_def, Nat.cast_max, max_eq_avg_add_abs_sub]
  rw [heq, integral_add (hsum.div_const 2) (habs.div_const 2),
    integral_div, integral_div, integral_add h₁ h₂]
  dsimp only [u₁, u₂]
  rw [integral_outerU₁_rr hk hr hp₁ hp₂, integral_outerU₂_rr hk hr hp₁ hp₂]
  have hlt := integral_abs_sub_outerU_lt_rr hk hr hp₁ hp₂
  rw [variance_sub_outerU_rr hk hr hp₁ hp₂] at hlt
  set S := ((r + k.adjSuccesses : ℕ) : ℝ) / p₁ + ((r - k.adjSuccesses : ℕ) : ℝ) / p₂
  have hS_nonneg : 0 ≤ S := add_nonneg (div_nonneg (Nat.cast_nonneg _) hp₁.1.le)
    (div_nonneg (Nat.cast_nonneg _) hp₂.1.le)
  have h4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  have hsqrt_div : Real.sqrt (2 * S) / 2 =
      Real.sqrt (((r + k.adjSuccesses : ℕ) : ℝ) / (2 * p₁) +
        ((r - k.adjSuccesses : ℕ) : ℝ) / (2 * p₂)) := by
    calc Real.sqrt (2 * S) / 2 = Real.sqrt (2 * S) / Real.sqrt 4 := by rw [← h4]
      _ = Real.sqrt ((2 * S) / 4) := (Real.sqrt_div (mul_nonneg two_pos.le hS_nonneg) 4).symm
      _ = _ := by congr 1; dsimp [S]; field_simp [hp₁.1.ne', hp₂.1.ne']; ring
  linarith [div_lt_div_of_pos_right hlt two_pos]

/-- Strict lower bound on `samplingEffFactor k r p₁ p₂` in terms of `(p₁, p₂)` for relative-risk and
log-relative-risk estimation. -/
theorem samplingEffFactor_gt_rr {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    1 / (1 + Real.sqrt (p₁ * p₂ /
        (2 * (((r + k.adjSuccesses : ℕ) : ℝ) * p₂ + ((r - k.adjSuccesses : ℕ) : ℝ) * p₁)))) <
      samplingEffFactor k r p₁ p₂ := by
  have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
  have hr1 : 0 < ((r + k.adjSuccesses : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + _)
  have hr2 : 0 < ((r - k.adjSuccesses : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - _)
  set S := ((r + k.adjSuccesses : ℕ) : ℝ) / p₁ + ((r - k.adjSuccesses : ℕ) : ℝ) / p₂
  have hS_pos : 0 < S := add_pos (div_pos hr1 hp₁.1) (div_pos hr2 hp₂.1)
  have hU_pos := integral_outerPairs_pos k hr hp₁ hp₂
  have hU_lt := integral_outerPairs_lt_rr hk hr hp₁ hp₂
  rw [samplingEffFactor_def,
    integral_add ((memLp_outerU₁ k hr hp₁ hp₂).integrable one_le_two)
      ((memLp_outerU₂ k hr hp₁ hp₂).integrable one_le_two),
    integral_outerU₁_rr hk hr hp₁ hp₂, integral_outerU₂_rr hk hr hp₁ hp₂]
  set R := Real.sqrt
    (((r + k.adjSuccesses : ℕ) : ℝ) / (2 * p₁) + ((r - k.adjSuccesses : ℕ) : ℝ) / (2 * p₂))
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hquot_lt : (S + S) / (2 * (S + R)) <
      (S + S) / (2 * ∫ ω, (outerPairs r k.adjSuccesses ω : ℝ) ∂(outerMeasure k p₁ p₂)) :=
    div_lt_div_of_pos_left (add_pos hS_pos hS_pos) (mul_pos two_pos hU_pos) (by linarith)
  have hrad_pos : 0 ≤ ((r + k.adjSuccesses : ℕ) : ℝ) / (2 * p₁) +
      ((r - k.adjSuccesses : ℕ) : ℝ) / (2 * p₂) :=
    add_nonneg (div_nonneg hr1.le (mul_pos two_pos hp₁.1).le)
      (div_nonneg hr2.le (mul_pos two_pos hp₂.1).le)
  have hRS : R / S = Real.sqrt (p₁ * p₂ /
      (2 * (((r + k.adjSuccesses : ℕ) : ℝ) * p₂ + ((r - k.adjSuccesses : ℕ) : ℝ) * p₁))) := by
    dsimp only [R]; rw [← Real.sqrt_sq hS_pos.le, ← Real.sqrt_div hrad_pos]
    congr 1; dsimp only [S]
    have hnum_pos : 0 < ((r + k.adjSuccesses : ℕ) : ℝ) * p₂ +
        ((r - k.adjSuccesses : ℕ) : ℝ) * p₁ :=
      add_pos (mul_pos hr1 hp₂.1) (mul_pos hr2 hp₁.1)
    field_simp [hp₁.1.ne', hp₂.1.ne', hnum_pos.ne']
  have hlhs : (S + S) / (2 * (S + R)) = 1 / (1 + R / S) := by
    field_simp [hS_pos.ne', (by linarith : S + R ≠ 0), (by positivity : 1 + R / S ≠ 0)]; ring
  rwa [hlhs, hRS] at hquot_lt

/-- Reparameterized strict lower bound on `samplingEffFactor k r p₁ p₂` in terms of
`φ = geomMeanProb p₁ p₂` and `θ = relativeRisk p₁ p₂` for relative-risk and log-relative-risk
estimation. -/
theorem samplingEffFactor_gt_rr_reparam {k : EstimatorKind} (hk : k = .rr ∨ k = .lrr) {r : ℕ}
    (hr : 2 ≤ r) {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    1 / (1 + Real.sqrt (geomMeanProb p₁ p₂ /
        (2 * (((r + k.adjSuccesses : ℕ) : ℝ) / Real.sqrt (relativeRisk p₁ p₂) +
          ((r - k.adjSuccesses : ℕ) : ℝ) * Real.sqrt (relativeRisk p₁ p₂))))) <
      samplingEffFactor k r p₁ p₂ := by
  have hα : k.adjSuccesses ≤ r := k.adjSuccesses_le_one.trans (by omega)
  have hrep := samplingEffBound_reparam hp₁ hp₂ r (k.adjSuccesses : ℝ)
  rw [← Nat.cast_add, ← Nat.cast_sub hα] at hrep
  rw [← hrep]; exact samplingEffFactor_gt_rr hk hr hp₁ hp₂

/-- Non-emptiness (`Filter.NeBot`) of the rare-event filter on `(0, 1) × (0, 1)` along which
`φ = geomMeanProb p₁ p₂ → 0⁺`. -/
theorem neBot_comap_geomMeanProb_nhdsWithin_zero :
    Filter.NeBot
      (Filter.comap (fun p : ℝ × ℝ ↦ geomMeanProb p.1 p.2) (𝓝[>] 0) ⊓
        𝓟 (Ioo 0 1 ×ˢ Ioo 0 1)) := by
  have hne : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_
    rw [closure_Ioo (zero_ne_one' ℝ)]; exact ⟨le_rfl, zero_le_one⟩
  have hmap : Filter.NeBot (Filter.map (fun x : ℝ ↦ (x, x)) (𝓝[Ioo (0 : ℝ) 1] 0)) :=
    Filter.map_neBot
  refine Filter.neBot_of_le (f := Filter.map (fun x : ℝ ↦ (x, x)) (𝓝[Ioo (0 : ℝ) 1] 0)) ?_
  rw [le_inf_iff, Filter.map_le_iff_le_comap, Filter.comap_comap, Filter.map_le_iff_le_comap,
    Filter.comap_principal, Filter.le_principal_iff, ← Filter.tendsto_iff_comap]
  refine ⟨?_, Filter.mem_of_superset self_mem_nhdsWithin fun x hx ↦ ⟨hx, hx⟩⟩
  change Filter.Tendsto (fun x : ℝ ↦ geomMeanProb x x) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[>] 0)
  have hid : Filter.Tendsto (id : ℝ → ℝ) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_mono_right (fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1) tendsto_id
  refine hid.congr' (eventuallyEq_nhdsWithin_of_eqOn fun x hx ↦ ?_)
  dsimp; rw [geomMeanProb_apply, ← sq, Real.sqrt_sq hx.1.le]

private theorem samplingEffFactor_ge_of_geomMeanProb (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) (hp₂ : p₂ ∈ Ioo 0 1) :
    1 / (1 + Real.sqrt (geomMeanProb p₁ p₂ / 4)) ≤ samplingEffFactor k r p₁ p₂ := by
  have hα : k.adjSuccesses ≤ 1 := k.adjSuccesses_le_one
  have hr1 : (1 : ℝ) ≤ ((r + k.adjSuccesses : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + _)
  have hr2 : (1 : ℝ) ≤ ((r - k.adjSuccesses : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - _)
  have hrr_case : ∀ hk : k = .rr ∨ k = .lrr,
      1 / (1 + Real.sqrt (geomMeanProb p₁ p₂ / 4)) ≤ samplingEffFactor k r p₁ p₂ := fun hk ↦ by
    refine le_trans ?_ (samplingEffFactor_gt_rr hk hr hp₁ hp₂).le
    set φ := geomMeanProb p₁ p₂
    have hφ_pos : 0 < φ := geomMeanProb_pos hp₁ hp₂
    have hφ_sq : φ ^ 2 = p₁ * p₂ := by
      dsimp [φ]; rw [geomMeanProb_apply, Real.sq_sqrt (mul_nonneg hp₁.1.le hp₂.1.le)]
    have hamgm : 2 * φ ≤ p₁ + p₂ := by
      have hsq : 0 ≤ (Real.sqrt p₁ - Real.sqrt p₂) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt p₁ - Real.sqrt p₂) ^ 2 = p₁ + p₂ - 2 * φ := by
        dsimp [φ]; rw [geomMeanProb_apply, Real.sqrt_mul hp₁.1.le]
        nlinarith [Real.sq_sqrt hp₁.1.le, Real.sq_sqrt hp₂.1.le]
      linarith
    have hden_ge : 4 * φ ≤
        2 * (((r + k.adjSuccesses : ℕ) : ℝ) * p₂ + ((r - k.adjSuccesses : ℕ) : ℝ) * p₁) := by
      nlinarith [hp₁.1, hp₂.1]
    have hden_pos : 0 <
        2 * (((r + k.adjSuccesses : ℕ) : ℝ) * p₂ + ((r - k.adjSuccesses : ℕ) : ℝ) * p₁) := by
      linarith
    have hquot : p₁ * p₂ /
        (2 * (((r + k.adjSuccesses : ℕ) : ℝ) * p₂ + ((r - k.adjSuccesses : ℕ) : ℝ) * p₁)) ≤
        φ / 4 := (div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)).mpr (by nlinarith)
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_right (Real.sqrt_le_sqrt hquot) 1)
  cases k
  case rr | lrr => exact hrr_case (by first | exact Or.inl rfl | exact Or.inr rfl)
  case oddsRat | lor =>
    rw [samplingEffFactor_or (by first | exact Or.inl rfl | exact Or.inr rfl) hr hp₁ hp₂]
    exact (div_le_one (by positivity)).mpr
      (by linarith [Real.sqrt_nonneg (geomMeanProb p₁ p₂ / 4)])

/-- Uniform rare-event limit `samplingEffFactor k r p₁ p₂ → 1` on `(0, 1) × (0, 1)` as
`φ = geomMeanProb p₁ p₂ → 0⁺`. -/
theorem tendsto_samplingEffFactor_geomMeanProb_zero (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ samplingEffFactor k r p.1 p.2)
      (Filter.comap (fun p : ℝ × ℝ ↦ geomMeanProb p.1 p.2) (𝓝[>] 0) ⊓
        𝓟 (Ioo 0 1 ×ˢ Ioo 0 1)) (𝓝 1) := by
  let L := Filter.comap (fun p : ℝ × ℝ ↦ geomMeanProb p.1 p.2) (𝓝[>] 0) ⊓ 𝓟 (Ioo 0 1 ×ˢ Ioo 0 1)
  have hcont : ContinuousAt (fun φ : ℝ ↦ 1 / (1 + Real.sqrt (φ / 4))) 0 :=
    continuousAt_const.div
      (continuous_const.add (Real.continuous_sqrt.comp (continuous_id.div_const 4))).continuousAt
      (by norm_num)
  have hlow₀ : Filter.Tendsto (fun φ : ℝ ↦ 1 / (1 + Real.sqrt (φ / 4))) (𝓝[>] 0) (𝓝 1) := by
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [show (1 : ℝ) / (1 + Real.sqrt ((0 : ℝ) / 4)) = 1 by norm_num] at ht
  have hlow : Filter.Tendsto
      (fun p : ℝ × ℝ ↦ 1 / (1 + Real.sqrt (geomMeanProb p.1 p.2 / 4))) L (𝓝 1) :=
    (hlow₀.comp Filter.tendsto_comap).mono_left inf_le_left
  have hmem : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∈ L :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (Filter.mem_of_superset hmem fun p hp ↦ samplingEffFactor_ge_of_geomMeanProb k hr hp.1 hp.2)
    (Filter.mem_of_superset hmem fun p hp ↦ (samplingEffFactor_mem_Icc k hr hp.1 hp.2).2)

/-- Fixed-relative-risk rare-event limit
`samplingEffFactor k r (φ √θ) (φ / √θ) → 1` as `φ → 0⁺` for any `θ > 0`. -/
theorem tendsto_samplingEffFactor_reparam_zero (k : EstimatorKind) {r : ℕ} (hr : 2 ≤ r)
    {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto (fun φ ↦ samplingEffFactor k r (φ * Real.sqrt θ) (φ / Real.sqrt θ))
      (𝓝[>] 0) (𝓝 1) := by
  set s := Real.sqrt θ
  have hs : 0 < s := Real.sqrt_pos.mpr hθ
  have hIoo : Ioo 0 (min (1 / s) s) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min (one_div_pos.mpr hs) hs)
  have h_curve : Filter.Tendsto (fun φ : ℝ ↦ (φ * s, φ / s)) (𝓝[>] 0)
      (Filter.comap (fun p : ℝ × ℝ ↦ geomMeanProb p.1 p.2) (𝓝[>] 0) ⊓
        𝓟 (Ioo 0 1 ×ˢ Ioo 0 1)) := by
    rw [tendsto_inf, Filter.tendsto_comap_iff, Filter.tendsto_principal]
    refine ⟨tendsto_id.congr' (Filter.mem_of_superset hIoo fun φ hφ ↦ ?_),
      Filter.mem_of_superset hIoo fun φ hφ ↦ ?_⟩
    · dsimp
      rw [geomMeanProb_apply, show φ * s * (φ / s) = φ ^ 2 by field_simp [hs.ne'],
        Real.sqrt_sq hφ.1.le]
    · exact ⟨⟨mul_pos hφ.1 hs, (lt_div_iff₀ hs).mp (hφ.2.trans_le (min_le_left _ _))⟩,
        ⟨div_pos hφ.1 hs, (div_lt_one hs).mpr (hφ.2.trans_le (min_le_right _ _))⟩⟩
  exact (tendsto_samplingEffFactor_geomMeanProb_zero k hr).comp h_curve

end Papers.arxiv_2604_04278

end
