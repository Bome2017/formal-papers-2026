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

public import PaperLib.InformationTheory.Entropy.TotalCorrelation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2602_20126.DTCScheme
public import Papers.arxiv_2602_20126.Decomposition
public import Papers.arxiv_2602_20126.Objective

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Convergence Analysis of the DTC-Adaptive Unmasking Scheme

This module formalizes the dual-total-correlation (DTC) convergence analysis from Zhao and Cai
(*Adaptation to Intrinsic Dependence in Diffusion Language Models*, `arXiv:2602.20126v1`):

1. **TC–DTC comparison inequality**: $\mathrm{TC}(X_I) \le (|I| - 1)\,\mathrm{DTC}(X_I)$ and its
   full-sequence specialization $\mathrm{TC}(p_{\mathrm{data}}) \le
   (L - 1)\,\mathrm{DTC}(p_{\mathrm{data}})$.
2. **Uniform batch exchangeability** of the DTC-adaptive unmasking schedule $\pi_{\mathrm{dtc}}$.
3. **Inductive KL error characterization**: the expected idealized KL divergence under
   $\pi_{\mathrm{dtc}}(K, I)$ is bounded by $f_{\mathrm{dtc}}(K, |I|)$ times
   $\frac{L - |I|}{|I|}\,\mathrm{TC} + \frac{L}{|I|}\,\mathrm{DTC}$, specializing on $I = [L]$ to
   $f_{\mathrm{dtc}}(K, L)\,\mathrm{DTC}(p_{\mathrm{data}})$.
4. **Main DTC convergence theorem and iteration complexity**: combining prediction-sampling
   decoupling, schedule-mixture convexity, and the harmonic upper bound on $f_{\mathrm{dtc}}(K, L)$
   for $H_{L-1} < K \le L$ yields the main KL error bound and logarithmic iteration complexity.

All results are proved under standard Lean axioms.

## Main declarations

- `tc_subset_le_pred_mul_dtc`, `tc_le_pred_mul_dtc`.
- `dtcSchedule_uniformBatchExchangeability`.
- `dtc_klDiv_le_fDTC_mul_combo`, `dtc_cond_klDiv_le_fDTC_mul_combo`,
  `dtc_ideal_klDiv_le_fDTC_mul_dtc_real`, `dtc_ideal_klDiv_le_fDTC_mul_dtc_ennreal`.
- `one_le_of_harmonic_lt`, `main_dtc_theorem_ennreal`, `main_dtc_theorem_real`,
  `main_dtc_log_bound_real`, `main_dtc_iteration_complexity`.

## Source correspondence

In `arXiv:2602.20126`:
- `proof-aux.tex`: `tc_subset_le_pred_mul_dtc`,
  `tc_le_pred_mul_dtc`.
- `analysis.tex` and
  `proof-DTC.tex`: `dtc_klDiv_le_fDTC_mul_combo`,
  `dtc_cond_klDiv_le_fDTC_mul_combo`, `dtc_ideal_klDiv_le_fDTC_mul_dtc_real`,
  `dtc_ideal_klDiv_le_fDTC_mul_dtc_ennreal`.
- `results.tex` (`\label{thm:main-dtc}`, iteration complexity) and
  `intro.tex` (logarithmic bound): `dtcSchedule_uniformBatchExchangeability`,
  `one_le_of_harmonic_lt`, `main_dtc_theorem_ennreal`, `main_dtc_theorem_real`,
  `main_dtc_log_bound_real`, `main_dtc_iteration_complexity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Finset

namespace Papers.arxiv_2602_20126

/-! ### Internal Bridges and Combinatorial Helpers -/

section Helpers

private abbrev subRestrict {L : ℕ} {X : Type*} {I J : Finset (Fin L)} (hJI : J ⊆ I)
    (z : ↥I → X) : ↥J → X :=
  fun j ↦ z ⟨j.1, hJI j.2⟩

private lemma wDTC_nonneg_bound {L : ℕ} :
    ∀ K L' ℓ, 2 ≤ K → K ≤ L' → L' ≤ L → 1 ≤ ℓ → ℓ ≤ L' - K + 1 → 0 ≤ wDTC L K L' ℓ :=
  fun _ _ _ hK' hKL' hLL' _ hℓ2 ↦ wDTC_nonneg hK' hKL' hLL' hℓ2

private lemma psiDTC_sum_pos {L : ℕ} :
    ∀ K L', 2 ≤ K → K ≤ L' → L' ≤ L → 0 < ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ :=
  fun K L' hK hKL hLL ↦ psiDTC_def L K L' ▸ psiDTC_pos hK hKL hLL

private abbrev dtcRec (L K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    PMF (List (Finset (Fin L))) :=
  recursiveSchedule L (wDTC L) wDTC_nonneg_bound psiDTC_sum_pos K I hK hKI

private lemma dtcSchedule_eq_dtcRec {L K : ℕ} (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    dtcSchedule L K I hK hKI = dtcRec L K I hK hKI := rfl

private noncomputable instance instFintypeSupportDtcSchedule (L K : ℕ) (I : Finset (Fin L))
    (hK : 1 ≤ K) (hKI : K ≤ I.card) : Fintype ↑(dtcSchedule L K I hK hKI).support :=
  instFintypeSupportRecursiveSchedule L (wDTC L) wDTC_nonneg_bound psiDTC_sum_pos K I hK hKI

private lemma isPartitionOf_of_mem_support_dtcSchedule {L K : ℕ} {I : Finset (Fin L)}
    {hK : 1 ≤ K} {hKI : K ≤ I.card} {S : List (Finset (Fin L))}
    (hS : S ∈ (dtcSchedule L K I hK hKI).support) : IsPartitionOf I S :=
  (mem_support_recursiveSchedule L (wDTC L) wDTC_nonneg_bound psiDTC_sum_pos K I hK hKI hS).2

private lemma tsum_toReal_mul_eq_sum_support {α : Type*} (p : PMF α) [Fintype ↑p.support]
    (g : α → ℝ) :
    (∑' a, (p a).toReal * g a) = ∑ a ∈ p.support.toFinset, (p a).toReal * g a :=
  tsum_eq_sum fun a ha ↦ by
    have hp0 : p a = 0 := by
      by_contra hne; exact ha (Set.mem_toFinset.mpr ((PMF.mem_support_iff p a).mpr hne))
    simp [hp0]

private lemma tsum_ennreal_mul_eq_sum_support {α : Type*} (p : PMF α) [Fintype ↑p.support]
    (g : α → ℝ≥0∞) :
    (∑' a, p a * g a) = ∑ a ∈ p.support.toFinset, p a * g a :=
  tsum_eq_sum fun a ha ↦ by
    have hp0 : p a = 0 := by
      by_contra hne; exact ha (Set.mem_toFinset.mpr ((PMF.mem_support_iff p a).mpr hne))
    simp [hp0]

private lemma measurable_finset_restrict {L : ℕ} {X : Type*} [MeasurableSpace X]
    (A : Finset (Fin L)) : Measurable (A.restrict : (Fin L → X) → (↥A → X)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

private lemma toReal_multiInfo_map_subRestrict {L : ℕ} {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (q : PMF (Fin L → X)) {I A : Finset (Fin L)} (hAI : A ⊆ I) :
    (multiInfo ((q.map I.restrict).map (subRestrict hAI)).toMeasure).toReal =
      pmfTotalCorrelationReal q A := by
  have hcomp : (q.map I.restrict).map (subRestrict hAI) = q.map A.restrict := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, toReal_multiInfo_eq_totalCorrelationReal, totalCorrelationReal_def,
    pmfTotalCorrelationReal_def, totalCorrelationReal_def]
  congr 1
  · refine Finset.sum_bij (fun (i : ↥A) _ ↦ i.1) (fun i _ ↦ i.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ ?_
    have hfun : (fun z : ↥A → X ↦ z i) ∘ A.restrict = fun x : Fin L → X ↦ x i.1 := rfl
    rw [PMF.toMeasure_map (fun z : ↥A → X ↦ z i) (q.map A.restrict) (measurable_pi_apply i),
      PMF.map_comp, hfun,
      ← PMF.toMeasure_map (fun x : Fin L → X ↦ x i.1) q (measurable_pi_apply i.1)]
  · rw [subsetEntropyReal_univ, subsetEntropyReal_eq_shannonEntropyReal,
      PMF.toMeasure_map A.restrict q (measurable_finset_restrict A)]

private lemma fiberCond_map_general {α β γ δ : Type*} (p : PMF α) (r : α → β)
    (f : β → γ) (g : β → δ) (c : γ) (hc : (p.map r).map f c ≠ 0) (hc' : p.map (f ∘ r) c ≠ 0) :
    ((p.map r).fiberCond f c hc).map g = (p.fiberCond (f ∘ r) c hc').map (g ∘ r) := by
  classical
  ext d; rw [PMF.map_apply, PMF.map_apply]
  have h1 : ∀ y : β, (if d = g y then (p.map r).fiberCond f c hc y else 0) =
      ∑' a : α, if y = r a then (if d = g y then
        (if f y = c then p a * (p.map (f ∘ r) c)⁻¹ else 0) else 0) else 0 := by
    intro y; rw [pmf_fiberCond_apply_eq, PMF.map_apply, PMF.map_comp]
    by_cases hd : d = g y
    · by_cases hf : f y = c
      · rw [ite_eq_left hd, ite_eq_left hf, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun a ↦ ?_
        by_cases hy : y = r a
        · subst hy; simp [hd, hf]
        · simp [hy]
      · simp [hd, hf]
    · simp [hd]
  simp_rw [h1]; rw [tsum_comm]; refine tsum_congr fun a ↦ ?_
  rw [tsum_eq_single (r a)]
  · by_cases hd : d = g (r a) <;> by_cases hf : f (r a) = c <;> simp [hd, hf]
  · intro y hy; exact ite_eq_right hy

private lemma fiberCond_subRestrict_sdiff {L : ℕ} {X : Type*} (q : PMF (Fin L → X))
    {I A : Finset (Fin L)} (hAI : A ⊆ I) (b : ↥A → X)
    (hb : (q.map I.restrict).map (subRestrict hAI) b ≠ 0) (hb' : q.map A.restrict b ≠ 0) :
    ((q.map I.restrict).fiberCond (subRestrict hAI) b hb).map (subRestrict Finset.sdiff_subset) =
      (q.fiberCond A.restrict b hb').map (I \ A).restrict :=
  fiberCond_map_general q I.restrict (subRestrict hAI) (subRestrict Finset.sdiff_subset) b hb hb'

private lemma sum_powersetCard_one {L : ℕ} (I : Finset (Fin L)) (Φ : Finset (Fin L) → ℝ) :
    ∑ A ∈ Finset.powersetCard 1 I, Φ A = ∑ i ∈ I, Φ {i} := by
  symm
  refine Finset.sum_bij (fun i _ ↦ {i})
    (fun i hi ↦ Finset.mem_powersetCard.2 ⟨Finset.singleton_subset_iff.2 hi,
      Finset.card_singleton i⟩)
    (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    (fun A hA ↦ by
      obtain ⟨hAI, hA1⟩ := Finset.mem_powersetCard.1 hA
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hA1
      exact ⟨i, Finset.singleton_subset_iff.1 hAI, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma mul_choose_pred_eq_choose_mul_sub {n ℓ : ℕ} (hℓ : ℓ < n) :
    n * Nat.choose (n - 1) ℓ = Nat.choose n ℓ * (n - ℓ) := by
  have h1 := Nat.add_one_mul_choose_eq (n - 1) (n - 1 - ℓ)
  rw [show (n - 1) + 1 = n by omega, show (n - 1 - ℓ) + 1 = n - ℓ by omega] at h1
  rwa [← Nat.choose_symm (by omega : ℓ ≤ n - 1), ← Nat.choose_symm (by omega : ℓ ≤ n)]

private lemma sum_Icc_telescope (u v : ℕ → ℝ) (M : ℕ)
    (hstep : ∀ ℓ ∈ Finset.Icc 1 M, v ℓ = u (ℓ + 1)) :
    ∑ ℓ ∈ Finset.Icc 1 (M + 1), (v ℓ - u ℓ) = v (M + 1) - u 1 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1 + 1) = insert (m + 1 + 1) (Finset.Icc 1 (m + 1)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hprev := ih fun ℓ hℓ ↦ hstep ℓ (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hℓ).1,
      by have := (Finset.mem_Icc.1 hℓ).2; omega⟩)
    have hlast := hstep (m + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    linarith

private lemma erase_sdiff_union_eq_erase {L : ℕ} {I A : Finset (Fin L)} {j : Fin L}
    (hAI : A ⊆ I) (hj : j ∈ I \ A) : ((I \ A).erase j) ∪ A = I.erase j := by
  obtain ⟨_, hjA⟩ := Finset.mem_sdiff.1 hj
  ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
  constructor
  · rintro (⟨hxj, hxI, _⟩ | hxA)
    · exact ⟨hxj, hxI⟩
    · exact ⟨fun h ↦ hjA (h ▸ hxA), hAI hxA⟩
  · rintro ⟨hxj, hxI⟩
    by_cases hxA : x ∈ A
    · exact Or.inr hxA
    · exact Or.inl ⟨hxj, hxI, hxA⟩

private lemma dtc_b_ell_eq {L : ℕ} {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (q : PMF (Fin L → X)) (I : Finset (Fin L)) {K' ℓ : ℕ}
    (hKI : K' + 2 ≤ I.card) (hℓ : ℓ ∈ Finset.Icc 1 (I.card - (K' + 2) + 1)) :
    let h := subsetEntropyReal q.toMeasure
    let L' := I.card
    let f := fDTC L (K' + 1) (L' - ℓ)
    (Nat.choose L' ℓ : ℝ)⁻¹ * ∑ A ∈ Finset.powersetCard ℓ I,
      (pmfTotalCorrelationReal q A +
        ((L : ℝ) - L' + ℓ) / ((L' : ℝ) - ℓ) * f *
          condTotalCorrelationReal q.toMeasure (I \ A) A +
        (L : ℝ) / ((L' : ℝ) - ℓ) * f *
          condDualTotalCorrelationReal q.toMeasure (I \ A) A) =
      ((ℓ : ℝ) / L') * (∑ i ∈ I, h {i}) + f * h I -
        ((L : ℝ) / L') * f * (∑ j ∈ I, (h I - h (I.erase j))) +
        ((((L : ℝ) - L' + ℓ) * f / (Nat.choose L' (ℓ + 1) : ℝ)) *
            (∑ B ∈ Finset.powersetCard (ℓ + 1) I, h B) -
          ((1 + ((L : ℝ) - L' + ℓ + 1) * f) / (Nat.choose L' ℓ : ℝ)) *
            (∑ A ∈ Finset.powersetCard ℓ I, h A)) := by
  intro h L' f
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.1 hℓ
  have hℓ_lt : ℓ < L' := by omega
  have hL'_ne : (L' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd_ne : (L' : ℝ) - ℓ ≠ 0 := by
    have : (ℓ : ℝ) < L' := by exact_mod_cast hℓ_lt
    linarith
  have hc_ne : (Nat.choose L' ℓ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hc1_ne : (Nat.choose L' (ℓ + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hterm : ∀ A ∈ Finset.powersetCard ℓ I,
      pmfTotalCorrelationReal q A +
        ((L : ℝ) - L' + ℓ) / ((L' : ℝ) - ℓ) * f *
          condTotalCorrelationReal q.toMeasure (I \ A) A +
        (L : ℝ) / ((L' : ℝ) - ℓ) * f *
          condDualTotalCorrelationReal q.toMeasure (I \ A) A =
      (∑ i ∈ A, h {i}) + f * h I -
        (L : ℝ) / ((L' : ℝ) - ℓ) * f * (∑ j ∈ I \ A, (h I - h (I.erase j))) +
        (((L : ℝ) - L' + ℓ) / ((L' : ℝ) - ℓ) * f * (∑ j ∈ I \ A, h (insert j A)) -
          (1 + ((L : ℝ) - L' + ℓ + 1) * f) * h A) := fun A hA ↦ by
    obtain ⟨hAI, hAcard⟩ := Finset.mem_powersetCard.1 hA
    have hsdiff_card : ((I \ A).card : ℝ) = (L' : ℝ) - ℓ := by
      rw [Finset.card_sdiff_of_subset hAI, hAcard, Nat.cast_sub hℓ_lt.le]
    have htcA : pmfTotalCorrelationReal q A = (∑ i ∈ A, h {i}) - h A := by
      rw [pmfTotalCorrelationReal_def, totalCorrelationReal_eq_polymatroidTC, polymatroidTC_def]
    have hctc : condTotalCorrelationReal q.toMeasure (I \ A) A =
        (∑ j ∈ I \ A, h (insert j A)) - ((L' : ℝ) - ℓ) * h A - (h I - h A) := by
      rw [condTotalCorrelationReal_eq_polymatroidTC q.toMeasure Finset.sdiff_disjoint,
        polymatroidTC_def, Finset.sdiff_union_of_subset hAI, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, hsdiff_card]
      simp_rw [Finset.singleton_union]; rfl
    have hcdtc : condDualTotalCorrelationReal q.toMeasure (I \ A) A =
        (h I - h A) - ∑ j ∈ I \ A, (h I - h (I.erase j)) := by
      rw [condDualTotalCorrelationReal_eq_polymatroidDTC q.toMeasure Finset.sdiff_disjoint,
        polymatroidDTC_def, Finset.sdiff_union_of_subset hAI]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [erase_sdiff_union_eq_erase hAI hj]; ring
    rw [htcA, hctc, hcdtc]; field_simp [hd_ne]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powersetCard,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_add, mul_sub, mul_add, mul_sub]
  have h1 : (Nat.choose L' ℓ : ℝ)⁻¹ * ∑ A ∈ Finset.powersetCard ℓ I, ∑ i ∈ A, h {i} =
      ((ℓ : ℝ) / L') * ∑ i ∈ I, h {i} :=
    inv_choose_mul_sum_powersetCard I hℓ1 hℓ_lt.le (fun i ↦ h {i})
  have h2 : (Nat.choose L' ℓ : ℝ)⁻¹ * ((Nat.choose L' ℓ : ℝ) * (f * h I)) = f * h I := by
    rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  have h3 : (Nat.choose L' ℓ : ℝ)⁻¹ *
      ((L : ℝ) / ((L' : ℝ) - ℓ) * f *
        ∑ A ∈ Finset.powersetCard ℓ I, ∑ j ∈ I \ A, (h I - h (I.erase j))) =
      (L : ℝ) / L' * f * ∑ j ∈ I, (h I - h (I.erase j)) := by
    rw [sum_powersetCard_sum_sdiff I ℓ (fun j ↦ h I - h (I.erase j))]
    have hbin : (L' : ℝ) * (Nat.choose (L' - 1) ℓ : ℝ) =
        (Nat.choose L' ℓ : ℝ) * ((L' : ℝ) - ℓ) := by
      have hcast : ((L' * Nat.choose (L' - 1) ℓ : ℕ) : ℝ) =
          ((Nat.choose L' ℓ * (L' - ℓ) : ℕ) : ℝ) := by
        exact_mod_cast mul_choose_pred_eq_choose_mul_sub hℓ_lt
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hℓ_lt.le] at hcast
    field_simp [hc_ne, hd_ne, hL'_ne]
    linear_combination (L : ℝ) * f * (∑ j ∈ I, (h I - h (I.erase j))) * hbin
  have h4 : (Nat.choose L' ℓ : ℝ)⁻¹ *
      (((L : ℝ) - L' + ℓ) / ((L' : ℝ) - ℓ) * f *
        ∑ A ∈ Finset.powersetCard ℓ I, ∑ j ∈ I \ A, h (insert j A)) =
      (((L : ℝ) - L' + ℓ) * f / (Nat.choose L' (ℓ + 1) : ℝ)) *
        ∑ B ∈ Finset.powersetCard (ℓ + 1) I, h B := by
    rw [sum_powersetCard_sum_insert I ℓ h]
    have hbin : (Nat.choose L' (ℓ + 1) : ℝ) * ((ℓ + 1 : ℕ) : ℝ) =
        (Nat.choose L' ℓ : ℝ) * ((L' : ℝ) - ℓ) := by
      have hcast : ((Nat.choose L' (ℓ + 1) * (ℓ + 1) : ℕ) : ℝ) =
          ((Nat.choose L' ℓ * (L' - ℓ) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq L' ℓ
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hℓ_lt.le] at hcast
    field_simp [hc_ne, hd_ne, hc1_ne]
    linear_combination ((L : ℝ) - L' + ℓ) * f * (∑ B ∈ Finset.powersetCard (ℓ + 1) I, h B) * hbin
  have h5 : (Nat.choose L' ℓ : ℝ)⁻¹ *
      ((1 + ((L : ℝ) - L' + ℓ + 1) * f) * ∑ A ∈ Finset.powersetCard ℓ I, h A) =
      ((1 + ((L : ℝ) - L' + ℓ + 1) * f) / (Nat.choose L' ℓ : ℝ)) *
        ∑ A ∈ Finset.powersetCard ℓ I, h A := by ring
  rw [h1, h2, h3, h4, h5]

private lemma dtc_weighted_sum_b_ell {L : ℕ} {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (q : PMF (Fin L → X)) (I : Finset (Fin L)) {K' : ℕ}
    (hKI : K' + 2 ≤ I.card) :
    let h := subsetEntropyReal q.toMeasure
    let L' := I.card
    let K := K' + 2
    ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ *
      (((ℓ : ℝ) / L') * (∑ i ∈ I, h {i}) + fDTC L (K' + 1) (L' - ℓ) * h I -
        ((L : ℝ) / L') * fDTC L (K' + 1) (L' - ℓ) * (∑ j ∈ I, (h I - h (I.erase j))) +
        ((((L : ℝ) - L' + ℓ) * fDTC L (K' + 1) (L' - ℓ) / (Nat.choose L' (ℓ + 1) : ℝ)) *
            (∑ B ∈ Finset.powersetCard (ℓ + 1) I, h B) -
          ((1 + ((L : ℝ) - L' + ℓ + 1) * fDTC L (K' + 1) (L' - ℓ)) / (Nat.choose L' ℓ : ℝ)) *
            (∑ A ∈ Finset.powersetCard ℓ I, h A))) =
      (-psiDTC L K L' + 1 + ((L : ℝ) - L' + 2) * fDTC L (K' + 1) (L' - 1)) *
        (((L : ℝ) - L') / L' * pmfTotalCorrelationReal q I +
          (L : ℝ) / L' * pmfDualTotalCorrelationReal q I) := by
  intro h L' K
  have hIL : L' ≤ L := (Finset.card_le_univ I).trans_eq (Fintype.card_fin L)
  have hK : 2 ≤ K := by omega
  have hL'_ne : (L' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let u : ℕ → ℝ := fun ℓ ↦
    wDTC L K L' ℓ *
      ((1 + ((L : ℝ) - L' + ℓ + 1) * fDTC L (K' + 1) (L' - ℓ)) / (Nat.choose L' ℓ : ℝ)) *
      ∑ A ∈ Finset.powersetCard ℓ I, h A
  let v : ℕ → ℝ := fun ℓ ↦
    wDTC L K L' ℓ *
      ((((L : ℝ) - L' + ℓ) * fDTC L (K' + 1) (L' - ℓ)) / (Nat.choose L' (ℓ + 1) : ℝ)) *
      ∑ B ∈ Finset.powersetCard (ℓ + 1) I, h B
  have hsplit : ∀ ℓ, wDTC L K L' ℓ *
      (((ℓ : ℝ) / L') * (∑ i ∈ I, h {i}) + fDTC L (K' + 1) (L' - ℓ) * h I -
        ((L : ℝ) / L') * fDTC L (K' + 1) (L' - ℓ) * (∑ j ∈ I, (h I - h (I.erase j))) +
        ((((L : ℝ) - L' + ℓ) * fDTC L (K' + 1) (L' - ℓ) / (Nat.choose L' (ℓ + 1) : ℝ)) *
            (∑ B ∈ Finset.powersetCard (ℓ + 1) I, h B) -
          ((1 + ((L : ℝ) - L' + ℓ + 1) * fDTC L (K' + 1) (L' - ℓ)) / (Nat.choose L' ℓ : ℝ)) *
            (∑ A ∈ Finset.powersetCard ℓ I, h A))) =
      ((1 / (L' : ℝ)) * (wDTC L K L' ℓ * (ℓ : ℝ)) * (∑ i ∈ I, h {i}) +
        (wDTC L K L' ℓ * fDTC L (K' + 1) (L' - ℓ)) * h I -
        ((L : ℝ) / L') * (wDTC L K L' ℓ * fDTC L (K' + 1) (L' - ℓ)) *
          (∑ j ∈ I, (h I - h (I.erase j)))) + (v ℓ - u ℓ) := fun _ ↦ by
    dsimp only [u, v]; ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  have htele : ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), (v ℓ - u ℓ) =
      -((1 + ((L : ℝ) - L' + 2) * fDTC L (K' + 1) (L' - 1)) / L') * (∑ i ∈ I, h {i}) := by
    rw [sum_Icc_telescope u v (L' - K) fun ℓ hℓ ↦ by
      obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.1 hℓ
      have hst := wDTC_telescope_step (L := L) hK hKI hIL hℓ1 hℓ2
      rw [show K - 1 = K' + 1 by omega] at hst
      dsimp only [u, v]; push_cast; rw [hst]]
    have hv_top : v (L' - K + 1) = 0 := by
      dsimp only [v]
      rw [show L' - (L' - K + 1) = K' + 1 by omega, fDTC_diag (by omega) (by omega)]; ring
    have hu1 : u 1 = ((1 + ((L : ℝ) - L' + 2) * fDTC L (K' + 1) (L' - 1)) / L') *
        (∑ i ∈ I, h {i}) := by
      dsimp only [u]; rw [wDTC_one, Nat.choose_one_right, sum_powersetCard_one]; push_cast; ring
    rw [hv_top, hu1]; ring
  have htop : ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ * fDTC L (K' + 1) (L' - ℓ) =
      -psiDTC L K L' + 1 + ((L : ℝ) - L' + 2) * fDTC L (K' + 1) (L' - 1) := by
    have h0 := sum_wDTC_mul_fDTC_Icc_top (L := L) hK hKI hIL
    rwa [show K - 1 = K' + 1 by omega] at h0
  have hzeta : (1 / (L' : ℝ)) * (∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ * (ℓ : ℝ)) -
      (1 + ((L : ℝ) - L' + 2) * fDTC L (K' + 1) (L' - 1)) / L' =
      (((L : ℝ) - L') / L') *
        (-psiDTC L K L' + 1 + ((L : ℝ) - L' + 2) * fDTC L (K' + 1) (L' - 1)) := by
    have h0 := sum_wDTC_mul_div_sub_zeta (L := L) hK hKI hIL
    rwa [show K - 1 = K' + 1 by omega] at h0
  have htc : pmfTotalCorrelationReal q I = (∑ i ∈ I, h {i}) - h I := by
    rw [pmfTotalCorrelationReal_def, totalCorrelationReal_eq_polymatroidTC, polymatroidTC_def]
  have hdtc : pmfDualTotalCorrelationReal q I = h I - ∑ j ∈ I, (h I - h (I.erase j)) := by
    rw [pmfDualTotalCorrelationReal_def, dualTotalCorrelationReal_eq_polymatroidDTC,
      polymatroidDTC_def]
  rw [htele, htop, htc, hdtc]
  have hrearr :
      ((1 / (L' : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ * (ℓ : ℝ)) *
          (∑ i ∈ I, h {i}) +
        (-psiDTC L K L' + 1 + ((L : ℝ) - L' + 2) * fDTC L (K' + 1) (L' - 1)) * h I -
        ((L : ℝ) / L') *
          (-psiDTC L K L' + 1 + ((L : ℝ) - L' + 2) * fDTC L (K' + 1) (L' - 1)) *
          (∑ j ∈ I, (h I - h (I.erase j))) +
        -((1 + ((L : ℝ) - L' + 2) * fDTC L (K' + 1) (L' - 1)) / L') * (∑ i ∈ I, h {i}) =
      ((1 / (L' : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wDTC L K L' ℓ * (ℓ : ℝ) -
          (1 + ((L : ℝ) - L' + 2) * fDTC L (K' + 1) (L' - 1)) / L') * (∑ i ∈ I, h {i}) +
        (-psiDTC L K L' + 1 + ((L : ℝ) - L' + 2) * fDTC L (K' + 1) (L' - 1)) * h I -
        ((L : ℝ) / L') *
          (-psiDTC L K L' + 1 + ((L : ℝ) - L' + 2) * fDTC L (K' + 1) (L' - 1)) *
          (∑ j ∈ I, (h I - h (I.erase j))) := by ring
  rw [hrearr, hzeta]; field_simp [hL'_ne]; ring

end Helpers

/-! ### 1. Relationship Between TC and DTC -/

section DTCTCRelation

/-- **TC–DTC comparison inequality on a subset**:
$\mathrm{TC}(X_I) \le (|I| - 1)\,\mathrm{DTC}(X_I)$ for any coordinate subset $I \subseteq [L]$. -/
theorem tc_subset_le_pred_mul_dtc {L : ℕ} {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (I : Finset (Fin L)) :
    pmfTotalCorrelationReal pData I ≤
      ((I.card : ℝ) - 1) * pmfDualTotalCorrelationReal pData I :=
  pmfTotalCorrelationReal_le_pred_mul_pmfDualTotalCorrelationReal pData I

/-- **TC–DTC comparison inequality**:
$\mathrm{TC}(p_{\mathrm{data}}) \le (L - 1)\,\mathrm{DTC}(p_{\mathrm{data}})$. -/
theorem tc_le_pred_mul_dtc {L : ℕ} {X : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) :
    pmfTotalCorrelationReal pData Finset.univ ≤
      ((L : ℝ) - 1) * pmfDualTotalCorrelationReal pData Finset.univ := by
  have h := tc_subset_le_pred_mul_dtc pData Finset.univ
  rwa [Finset.card_univ, Fintype.card_fin] at h

end DTCTCRelation

/-! ### 2. Uniform Batch Exchangeability of the DTC-Adaptive Schedule -/

section DTCExchangeability

/-- The DTC-adaptive unmasking schedule $\pi_{\mathrm{dtc}}(K, [L])$ satisfies uniform batch
exchangeability. -/
theorem dtcSchedule_uniformBatchExchangeability {L K : ℕ} (hK : 1 ≤ K)
    (hKL : K ≤ (Finset.univ : Finset (Fin L)).card) :
    HasUniformBatchExchangeability (dtcSchedule L K Finset.univ hK hKL) := by
  intro f
  let π := dtcSchedule L K Finset.univ hK hKL
  change ∑' S, (π S).toReal *
      (∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅, f i (cumulUnmasked S k)) =
    ∑' S, (π S).toReal *
      (∑ k ∈ Finset.range S.length,
        ((S.getD k ∅).card : ℝ) / ((cumulMasked S k).card : ℝ) *
          ∑ i ∈ cumulMasked S k, f i (cumulUnmasked S k))
  rw [tsum_toReal_mul_eq_sum_support π, tsum_toReal_mul_eq_sum_support π]
  have hexch := recursiveSchedule_sum_batch_eq_sum_masked L (wDTC L)
    (fun _ _ _ hK' hKL' hLL' _ hℓ2 ↦ wDTC_nonneg hK' hKL' hLL' hℓ2)
    (fun _ _ hK' hKL' hLL' ↦ psiDTC_pos hK' hKL' hLL')
    K Finset.univ hK hKL ∅ (Finset.disjoint_empty_left _) f
  simp only [Finset.empty_union] at hexch
  refine hexch.trans (Finset.sum_congr rfl fun S hS ↦ ?_)
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cumulMasked_eq_sdiff_cumulUnmasked
    (isPartitionOf_of_mem_support_dtcSchedule (Set.mem_toFinset.1 hS)) k]

end DTCExchangeability

/-! ### 3. Inductive KL Error Bound for the DTC-Adaptive Schedule -/

section DTCKLBound

private lemma klDiv_pmf_toMeasure_self {α : Type*} [MeasurableSpace α] (p : PMF α) :
    klDiv p.toMeasure p.toMeasure = 0 := by
  have h : ∀ (μ : Measure α) [IsProbabilityMeasure μ], klDiv μ μ = 0 := fun μ _ ↦ klDiv_self μ
  exact @h p.toMeasure (PMF.toMeasure.isProbabilityMeasure p)

/-- **General inductive KL error bound for the DTC-adaptive schedule**: for any joint distribution
`q` on `Fin L → X` and masked subset $I \subseteq [L]$ with $1 \le K \le |I|$, the expected KL
divergence of the idealized sub-batch sampler under $\pi_{\mathrm{dtc}}(K, I)$ is bounded by
$f_{\mathrm{dtc}}(K, |I|)\bigl(\frac{L - |I|}{|I|}\,\mathrm{TC}_q(I) +
\frac{L}{|I|}\,\mathrm{DTC}_q(I)\bigr)$. -/
theorem dtc_klDiv_le_fDTC_mul_combo {L : ℕ} {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (q : PMF (Fin L → X)) (K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    ∑' S, (dtcSchedule L K I hK hKI S).toReal *
      (klDiv (q.map I.restrict).toMeasure
        (idealSubBatchLaw (q.map I.restrict) S).toMeasure).toReal ≤
      fDTC L K I.card *
        (((L : ℝ) - I.card) / I.card * pmfTotalCorrelationReal q I +
          (L : ℝ) / I.card * pmfDualTotalCorrelationReal q I) := by
  induction K generalizing q I with
  | zero => omega
  | succ K_prev ih =>
    cases K_prev with
    | zero =>
      rw [dtcSchedule_eq_dtcRec, tsum_toReal_mul_eq_sum_support, recursiveSchedule_expectation_one]
      have hsingle :
          (klDiv (q.map I.restrict).toMeasure
            (idealSubBatchLaw (q.map I.restrict) [I]).toMeasure).toReal =
          pmfTotalCorrelationReal q I := by
        have hnil : IsPartitionOf (I \ I) ([] : List (Finset (Fin L))) :=
          (isPartitionOf_nil_iff (I \ I)).mpr (Finset.sdiff_self I)
        rw [toReal_idealSubBatchLaw_cons_klDiv (q.map I.restrict) (Finset.Subset.refl I) hnil,
          toReal_multiInfo_map_subRestrict q (Finset.Subset.refl I)]
        have h0 : (∑ b : ↥I → X,
            ((q.map I.restrict).map (subRestrict (Finset.Subset.refl I)) b).toReal *
              if hb : (q.map I.restrict).map (subRestrict (Finset.Subset.refl I)) b ≠ 0 then
                (klDiv (((q.map I.restrict).fiberCond _ b hb).map
                    (subRestrict (Finset.sdiff_subset (s := I) (t := I)))).toMeasure
                  (idealSubBatchLaw (((q.map I.restrict).fiberCond _ b hb).map
                    (subRestrict (Finset.sdiff_subset (s := I) (t := I)))) []).toMeasure).toReal
              else 0) = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by
            split_ifs with hb
            · rw [idealSubBatchLaw_nil, klDiv_pmf_toMeasure_self, ENNReal.toReal_zero, mul_zero]
            · rw [mul_zero]
        rw [h0, add_zero]
      rw [hsingle, fDTC_one]
      have hIL : I.card ≤ L := (Finset.card_le_univ I).trans_eq (Fintype.card_fin L)
      have hI_pos : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
      have hden_pos : (0 : ℝ) < (L : ℝ) - I.card + 1 := by
        have : (I.card : ℝ) ≤ L := by exact_mod_cast hIL
        linarith
      have hsplit : pmfTotalCorrelationReal q I =
          (((I.card : ℝ) - 1) * ((L : ℝ) - I.card) / (((L : ℝ) - I.card + 1) * I.card)) *
            pmfTotalCorrelationReal q I +
          ((L : ℝ) / (((L : ℝ) - I.card + 1) * I.card)) * pmfTotalCorrelationReal q I := by
        have hone : (((I.card : ℝ) - 1) * ((L : ℝ) - I.card) + L) /
            (((L : ℝ) - I.card + 1) * I.card) = 1 := by
          rw [div_eq_one_iff_eq (mul_pos hden_pos hI_pos).ne']
          ring
        rw [← add_mul, ← add_div, hone, one_mul]
      have hstep := mul_le_mul_of_nonneg_left
        (pmfTotalCorrelationReal_le_pred_mul_pmfDualTotalCorrelationReal q I)
        (div_nonneg (Nat.cast_nonneg L) (mul_pos hden_pos hI_pos).le)
      have hrhs_eq :
          (((I.card : ℝ) - 1) * ((L : ℝ) - I.card) / (((L : ℝ) - I.card + 1) * I.card)) *
            pmfTotalCorrelationReal q I +
          ((L : ℝ) / (((L : ℝ) - I.card + 1) * I.card)) *
            (((I.card : ℝ) - 1) * pmfDualTotalCorrelationReal q I) =
          (((I.card : ℝ) - 1) / ((L : ℝ) - I.card + 1)) *
            (((L : ℝ) - I.card) / I.card * pmfTotalCorrelationReal q I +
              (L : ℝ) / I.card * pmfDualTotalCorrelationReal q I) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
      linarith [hsplit, hstep, hrhs_eq]
    | succ K' =>
      have hIL : I.card ≤ L := (Finset.card_le_univ I).trans_eq (Fintype.card_fin L)
      have hpsi_pos : 0 < psiDTC L (K' + 2) I.card := psiDTC_pos (by omega) hKI hIL
      rw [dtcSchedule_eq_dtcRec, tsum_toReal_mul_eq_sum_support, recursiveSchedule_expectation_succ,
        ← psiDTC_def]
      have hA_le : ∀ ℓ ∈ Finset.Icc 1 (I.card - (K' + 2) + 1),
          ∀ A ∈ Finset.powersetCard ℓ I,
          (if h : K' + 1 ≤ (I \ A).card then
            ∑ rest ∈ (dtcRec L (K' + 1) (I \ A) (by omega) h).support.toFinset,
              (dtcRec L (K' + 1) (I \ A) (by omega) h rest).toReal *
                (klDiv (q.map I.restrict).toMeasure
                  (idealSubBatchLaw (q.map I.restrict) (A :: rest)).toMeasure).toReal
          else 0) ≤
          pmfTotalCorrelationReal q A +
            ((L : ℝ) - I.card + ℓ) / ((I.card : ℝ) - ℓ) * fDTC L (K' + 1) (I.card - ℓ) *
              condTotalCorrelationReal q.toMeasure (I \ A) A +
            (L : ℝ) / ((I.card : ℝ) - ℓ) * fDTC L (K' + 1) (I.card - ℓ) *
              condDualTotalCorrelationReal q.toMeasure (I \ A) A := by
        intro ℓ hℓ A hA
        obtain ⟨hAI, hAcard⟩ := Finset.mem_powersetCard.1 hA
        have hKI' : K' + 1 ≤ (I \ A).card := card_sdiff_ge_of_mem_powersetCard hKI hℓ hA
        rw [dite_eq_left hKI']
        let rPMF := dtcRec L (K' + 1) (I \ A) (by omega) hKI'
        have hcomp : (q.map I.restrict).map (subRestrict hAI) = q.map A.restrict := by
          rw [PMF.map_comp]; rfl
        have hrest_eq : ∀ rest ∈ rPMF.support.toFinset,
            (rPMF rest).toReal *
              (klDiv (q.map I.restrict).toMeasure
                (idealSubBatchLaw (q.map I.restrict) (A :: rest)).toMeasure).toReal =
            (rPMF rest).toReal * pmfTotalCorrelationReal q A +
              ∑ b : ↥A → X, if hb : q.map A.restrict b ≠ 0 then
                (q.map A.restrict b).toReal * ((rPMF rest).toReal *
                  (klDiv ((q.fiberCond A.restrict b hb).map (I \ A).restrict).toMeasure
                    (idealSubBatchLaw ((q.fiberCond A.restrict b hb).map (I \ A).restrict)
                      rest).toMeasure).toReal) else 0 := fun rest hrest ↦ by
          have hpart := isPartitionOf_of_mem_support_dtcSchedule (Set.mem_toFinset.1 hrest)
          rw [toReal_idealSubBatchLaw_cons_klDiv (q.map I.restrict) hAI hpart,
            toReal_multiInfo_map_subRestrict q hAI, mul_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hb : q.map A.restrict b = 0
          · have hb' : (q.map I.restrict).map (subRestrict hAI) b = 0 := by rw [hcomp, hb]
            simp [hb, hb']
          · have hb' : (q.map I.restrict).map (subRestrict hAI) b ≠ 0 := by rwa [hcomp]
            rw [dite_eq_left hb', dite_eq_left hb, hcomp,
              fiberCond_subRestrict_sdiff q hAI b hb' hb]
            ring
        rw [Finset.sum_congr rfl hrest_eq, Finset.sum_add_distrib, ← Finset.sum_mul,
          sum_support_toReal_eq_one rPMF, one_mul, Finset.sum_comm]
        have hsdiff_eq : (I \ A).card = I.card - ℓ := by
          rw [Finset.card_sdiff_of_subset hAI, hAcard]
        have hℓ_le : ℓ ≤ I.card := by have := (Finset.mem_Icc.1 hℓ).2; omega
        have hsum_b_le :
            (∑ b : ↥A → X, ∑ rest ∈ rPMF.support.toFinset,
              if hb : q.map A.restrict b ≠ 0 then
                (q.map A.restrict b).toReal * ((rPMF rest).toReal *
                  (klDiv ((q.fiberCond A.restrict b hb).map (I \ A).restrict).toMeasure
                    (idealSubBatchLaw ((q.fiberCond A.restrict b hb).map (I \ A).restrict)
                      rest).toMeasure).toReal) else 0) ≤
            ∑ b : ↥A → X, if hb : q.map A.restrict b ≠ 0 then
              (q.map A.restrict b).toReal * (fDTC L (K' + 1) (I.card - ℓ) *
                (((L : ℝ) - I.card + ℓ) / ((I.card : ℝ) - ℓ) *
                    pmfTotalCorrelationReal (q.fiberCond A.restrict b hb) (I \ A) +
                  (L : ℝ) / ((I.card : ℝ) - ℓ) *
                    pmfDualTotalCorrelationReal (q.fiberCond A.restrict b hb) (I \ A)))
              else 0 := Finset.sum_le_sum fun b _ ↦ by
          by_cases hb : q.map A.restrict b = 0
          · simp [hb]
          · simp_rw [dite_eq_left hb]; rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hih := ih (q.fiberCond A.restrict b hb) (I \ A) (by omega) hKI'
            rw [tsum_toReal_mul_eq_sum_support, hsdiff_eq,
              show ((I.card - ℓ : ℕ) : ℝ) = (I.card : ℝ) - ℓ from Nat.cast_sub hℓ_le,
              show (L : ℝ) - ((I.card : ℝ) - ℓ) = (L : ℝ) - I.card + ℓ by ring] at hih
            exact hih
        have hsplit_b : ∀ b : ↥A → X,
            (if hb : q.map A.restrict b ≠ 0 then
              (q.map A.restrict b).toReal * (fDTC L (K' + 1) (I.card - ℓ) *
                (((L : ℝ) - I.card + ℓ) / ((I.card : ℝ) - ℓ) *
                    pmfTotalCorrelationReal (q.fiberCond A.restrict b hb) (I \ A) +
                  (L : ℝ) / ((I.card : ℝ) - ℓ) *
                    pmfDualTotalCorrelationReal (q.fiberCond A.restrict b hb) (I \ A))) else 0) =
            ((L : ℝ) - I.card + ℓ) / ((I.card : ℝ) - ℓ) * fDTC L (K' + 1) (I.card - ℓ) *
              (if hb : q.map A.restrict b ≠ 0 then (q.map A.restrict b).toReal *
                pmfTotalCorrelationReal (q.fiberCond A.restrict b hb) (I \ A) else 0) +
            (L : ℝ) / ((I.card : ℝ) - ℓ) * fDTC L (K' + 1) (I.card - ℓ) *
              (if hb : q.map A.restrict b ≠ 0 then (q.map A.restrict b).toReal *
                pmfDualTotalCorrelationReal (q.fiberCond A.restrict b hb) (I \ A) else 0) := by
          intro b; by_cases hb : q.map A.restrict b = 0
          · simp [hb]
          · rw [dite_eq_left hb, dite_eq_left hb, dite_eq_left hb]; ring
        have hsum_b_eq :
            (∑ b : ↥A → X, if hb : q.map A.restrict b ≠ 0 then
              (q.map A.restrict b).toReal * (fDTC L (K' + 1) (I.card - ℓ) *
                (((L : ℝ) - I.card + ℓ) / ((I.card : ℝ) - ℓ) *
                    pmfTotalCorrelationReal (q.fiberCond A.restrict b hb) (I \ A) +
                  (L : ℝ) / ((I.card : ℝ) - ℓ) *
                    pmfDualTotalCorrelationReal (q.fiberCond A.restrict b hb) (I \ A)))
              else 0) =
            ((L : ℝ) - I.card + ℓ) / ((I.card : ℝ) - ℓ) * fDTC L (K' + 1) (I.card - ℓ) *
              condTotalCorrelationReal q.toMeasure (I \ A) A +
            (L : ℝ) / ((I.card : ℝ) - ℓ) * fDTC L (K' + 1) (I.card - ℓ) *
              condDualTotalCorrelationReal q.toMeasure (I \ A) A := by
          simp_rw [hsplit_b]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            condTotalCorrelationReal_pmf_eq_sum_fiber q (I \ A) A Finset.sdiff_disjoint,
            condDualTotalCorrelationReal_pmf_eq_sum_fiber q (I \ A) A Finset.sdiff_disjoint]
        linarith [hsum_b_le, hsum_b_eq]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ hℓ ↦
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (hA_le ℓ hℓ))
          (inv_nonneg.2 (Nat.cast_nonneg _)))
          (wDTC_nonneg (by omega) hKI hIL (Finset.mem_Icc.1 hℓ).2))
        (inv_nonneg.2 hpsi_pos.le)).trans_eq ?_
      rw [Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg (wDTC L (K' + 2) I.card ℓ * ·)
        (dtc_b_ell_eq q I hKI hℓ), dtc_weighted_sum_b_ell q I hKI, fDTC_succ_succ, ← mul_assoc]
      congr 1; simp only [div_eq_mul_inv]; linear_combination -(inv_mul_cancel₀ hpsi_pos.ne')

/-- **Conditional KL error bound for the DTC-adaptive schedule**: conditioned on the
already unmasked tokens $X_{I^c} = x_{I^c}$, the expected KL divergence of the idealized sub-batch
sampler under $\pi_{\mathrm{dtc}}(K, I)$ is bounded by
$f_{\mathrm{dtc}}(K, |I|)\bigl(\frac{L - |I|}{|I|}\,\mathrm{TC}(X_I \mid x_{I^c}) +
\frac{L}{|I|}\,\mathrm{DTC}(X_I \mid x_{I^c})\bigr)$. -/
theorem dtc_cond_klDiv_le_fDTC_mul_combo {L : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card)
    (x_Ic : ↥(Finset.univ \ I) → X) (hx : pData.map (Finset.univ \ I).restrict x_Ic ≠ 0) :
    let q := pData.fiberCond (Finset.univ \ I).restrict x_Ic hx
    ∑' S, (dtcSchedule L K I hK hKI S).toReal *
      (klDiv (q.map I.restrict).toMeasure
        (idealSubBatchLaw (q.map I.restrict) S).toMeasure).toReal ≤
      fDTC L K I.card *
        (((L : ℝ) - I.card) / I.card * pmfTotalCorrelationReal q I +
          (L : ℝ) / I.card * pmfDualTotalCorrelationReal q I) :=
  dtc_klDiv_le_fDTC_mul_combo (pData.fiberCond (Finset.univ \ I).restrict x_Ic hx) K I hK hKI

private lemma klDiv_idealSubBatchLaw_univ_eq {L : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) {S : List (Finset (Fin L))} (hpart : IsPartitionOf Finset.univ S) :
    klDiv (pData.map Finset.univ.restrict).toMeasure
      (idealSubBatchLaw (pData.map Finset.univ.restrict) S).toMeasure =
      klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure := by
  let e : (↥(Finset.univ : Finset (Fin L)) → X) ≃ (Fin L → X) :=
    { toFun := fun z i ↦ z ⟨i, Finset.mem_univ i⟩
      invFun := Finset.univ.restrict
      left_inv := fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← klDiv_pmf_map_equiv (pData.map Finset.univ.restrict)
    (idealSubBatchLaw (pData.map Finset.univ.restrict) S) e]
  have hp : (pData.map Finset.univ.restrict).map e = pData := by
    rw [PMF.map_comp]; exact PMF.map_id pData
  have h2 : (idealSubBatchLaw (pData.map Finset.univ.restrict) S).map e =
      condSampleDist (trueMaskPredictor pData) S :=
    idealSubBatchLaw_univ_eq_condSampleDist pData hpart
  rw [hp, h2]

/-- **Idealized KL error bound on the full sequence** (`ℝ` form):
$\mathbb{E}_{S \sim \pi_{\mathrm{dtc}}(K, [L])}[D(p_{\mathrm{data}} \Vert
p_{\overline{Y}_{\mathrm{out}}^S})] \le f_{\mathrm{dtc}}(K, L)\,\mathrm{DTC}(p_{\mathrm{data}})$. -/
theorem dtc_ideal_klDiv_le_fDTC_mul_dtc_real {L K : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (hK : 1 ≤ K) (hKL : K ≤ L) :
    ∑' S, (dtcSchedule L K Finset.univ hK
        (by rw [Finset.card_univ, Fintype.card_fin]; exact hKL) S).toReal *
      (klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure).toReal ≤
      fDTC L K L * pmfDualTotalCorrelationReal pData Finset.univ := by
  let hKL' : K ≤ (Finset.univ : Finset (Fin L)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hKL
  let π := dtcSchedule L K Finset.univ hK hKL'
  have hbound := dtc_klDiv_le_fDTC_mul_combo pData K Finset.univ hK hKL'
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hrhs : fDTC L K (Finset.univ : Finset (Fin L)).card *
      (((L : ℝ) - (Finset.univ : Finset (Fin L)).card) / (Finset.univ : Finset (Fin L)).card *
          pmfTotalCorrelationReal pData Finset.univ +
        (L : ℝ) / (Finset.univ : Finset (Fin L)).card *
          pmfDualTotalCorrelationReal pData Finset.univ) =
      fDTC L K L * pmfDualTotalCorrelationReal pData Finset.univ := by
    rw [Finset.card_univ, Fintype.card_fin, sub_self, zero_div, zero_mul, zero_add,
      div_self hL_ne, one_mul]
  rw [hrhs] at hbound
  refine le_trans (le_of_eq (tsum_congr fun S ↦ ?_)) hbound
  change (π S).toReal * _ = (π S).toReal * _
  by_cases hS : S ∈ π.support
  · rw [klDiv_idealSubBatchLaw_univ_eq pData (isPartitionOf_of_mem_support_dtcSchedule hS)]
  · simp [(π.apply_eq_zero_iff S).mpr hS]

/-- **Idealized KL error bound on the full sequence** (`ℝ≥0∞` form):
$\mathbb{E}_{S \sim \pi_{\mathrm{dtc}}(K, [L])}[D(p_{\mathrm{data}} \Vert
p_{\overline{Y}_{\mathrm{out}}^S})] \le \mathrm{ofReal}(f_{\mathrm{dtc}}(K, L)\,
\mathrm{DTC}(p_{\mathrm{data}}))$. -/
theorem dtc_ideal_klDiv_le_fDTC_mul_dtc_ennreal {L K : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (hK : 1 ≤ K) (hKL : K ≤ L) :
    ∑' S, dtcSchedule L K Finset.univ hK
        (by rw [Finset.card_univ, Fintype.card_fin]; exact hKL) S *
      klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure ≤
      ENNReal.ofReal (fDTC L K L * pmfDualTotalCorrelationReal pData Finset.univ) := by
  let hKL' : K ≤ (Finset.univ : Finset (Fin L)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hKL
  let π := dtcSchedule L K Finset.univ hK hKL'
  have hkl_ne : ∀ S ∈ π.support.toFinset,
      klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure ≠ ⊤ := by
    intro S hS
    refine (klDiv_pmf_ne_top_iff _ _).mpr fun x hx ↦ (PMF.mem_support_iff _ x).mpr ?_
    exact pData_mem_support_idealSampleDist ((PMF.mem_support_iff _ x).mp hx)
      (isPartitionOf_of_mem_support_dtcSchedule (Set.mem_toFinset.mp hS))
  have hne : (∑' S, π S *
      klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure) ≠ ⊤ := by
    rw [tsum_ennreal_mul_eq_sum_support π]
    exact ENNReal.sum_ne_top.mpr fun S hS ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top π S) (hkl_ne S hS)
  have htoReal : (∑' S, π S *
      klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure).toReal =
      ∑' S, (π S).toReal *
        (klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure).toReal := by
    rw [tsum_ennreal_mul_eq_sum_support π, tsum_toReal_mul_eq_sum_support π,
      ENNReal.toReal_sum fun S hS ↦ ENNReal.mul_ne_top (PMF.apply_ne_top π S) (hkl_ne S hS)]
    exact Finset.sum_congr rfl fun S _ ↦ ENNReal.toReal_mul
  rw [← ENNReal.ofReal_toReal hne, htoReal]
  exact ENNReal.ofReal_le_ofReal (dtc_ideal_klDiv_le_fDTC_mul_dtc_real pData hK hKL)

end DTCKLBound

/-! ### 4. Main DTC Convergence Theorem and Iteration Complexity -/

section MainDTCTheorem

/-- If $H_{L-1} < K$, then $1 \le K$ (since harmonic numbers are nonnegative). -/
lemma one_le_of_harmonic_lt {L K : ℕ} (hHK : (harmonic (L - 1) : ℝ) < K) : 1 ≤ K := by
  have hH_nn : (0 : ℝ) ≤ (harmonic (L - 1) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]; positivity
  exact Nat.cast_pos.mp (lt_of_le_of_lt hH_nn hHK)

/-- **Main KL sampling error bound for the DTC-adaptive schedule** (`ℝ≥0∞` form):
for any mask predictor $\widehat{p}$ and any $H_{L-1} < K \le L$,
$D(p_{\mathrm{data}} \Vert p_{Y_{\mathrm{out}}}) \le
\mathbb{E}_{S \sim \pi_{\mathrm{dtc}}}[D(p_{\mathrm{data}} \Vert p_{Y_{\mathrm{out}}^S})] \le
\frac{H_{L-1}}{K - H_{L-1}}\,\mathrm{DTC}(p_{\mathrm{data}}) +
\varepsilon_{\mathrm{pred}}(\pi_{\mathrm{dtc}})$. -/
theorem main_dtc_theorem_ennreal {L K : ℕ} {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (hKL : K ≤ L) (hHK : (harmonic (L - 1) : ℝ) < K) :
    let π := dtcSchedule L K Finset.univ (one_le_of_harmonic_lt hHK)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hKL)
    klDiv pData.toMeasure (marginalSampleDist pHat π).toMeasure ≤
      ∑' S, π S * klDiv pData.toMeasure (condSampleDist pHat S).toMeasure ∧
    ∑' S, π S * klDiv pData.toMeasure (condSampleDist pHat S).toMeasure ≤
      ENNReal.ofReal ((harmonic (L - 1) : ℝ) / ((K : ℝ) - (harmonic (L - 1) : ℝ)) *
        pmfDualTotalCorrelationReal pData Finset.univ) +
        predErrorENNReal pData pHat π := by
  intro π
  have hK : 1 ≤ K := one_le_of_harmonic_lt hHK
  have hKL' : K ≤ (Finset.univ : Finset (Fin L)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hKL
  have hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S := fun _ hS ↦
    isPartitionOf_of_mem_support_dtcSchedule hS
  refine ⟨klDiv_marginalSampleDist_le pData pHat π, ?_⟩
  rw [decoupling_eq_ennreal pData pHat π hπ (dtcSchedule_uniformBatchExchangeability hK hKL')]
  refine add_le_add ((dtc_ideal_klDiv_le_fDTC_mul_dtc_ennreal pData hK hKL).trans ?_) le_rfl
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (fDTC_top_le_harmonic_bound hK hKL hHK) (pmfDualTotalCorrelationReal_nonneg pData Finset.univ))

/-- **Main KL sampling error bound for the DTC-adaptive schedule** (`ℝ` form):
under finite prediction error, both the marginal and conditional expected KL divergences are
bounded by $\frac{H_{L-1}}{K - H_{L-1}}\,\mathrm{DTC}(p_{\mathrm{data}}) +
\varepsilon_{\mathrm{pred}}(\pi_{\mathrm{dtc}})$. -/
theorem main_dtc_theorem_real {L K : ℕ} {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    (hKL : K ≤ L) (hHK : (harmonic (L - 1) : ℝ) < K)
    (hfin : predErrorENNReal pData pHat
      (dtcSchedule L K Finset.univ (one_le_of_harmonic_lt hHK)
        (by rw [Finset.card_univ, Fintype.card_fin]; exact hKL)) ≠ ⊤) :
    let π := dtcSchedule L K Finset.univ (one_le_of_harmonic_lt hHK)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hKL)
    (klDiv pData.toMeasure (marginalSampleDist pHat π).toMeasure).toReal ≤
      ∑' S, (π S).toReal *
        (klDiv pData.toMeasure (condSampleDist pHat S).toMeasure).toReal ∧
    ∑' S, (π S).toReal *
      (klDiv pData.toMeasure (condSampleDist pHat S).toMeasure).toReal ≤
      (harmonic (L - 1) : ℝ) / ((K : ℝ) - (harmonic (L - 1) : ℝ)) *
        pmfDualTotalCorrelationReal pData Finset.univ +
        predErrorReal pData pHat π := by
  intro π
  have hK : 1 ≤ K := one_le_of_harmonic_lt hHK
  have hKL' : K ≤ (Finset.univ : Finset (Fin L)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hKL
  have hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S := fun _ hS ↦
    isPartitionOf_of_mem_support_dtcSchedule hS
  have hsupp_tok := (predErrorENNReal_ne_top_iff pData pHat π hπ).mp hfin
  have hsupp : ∀ S ∈ π.support, pData.support ⊆ (condSampleDist pHat S).support := by
    intro S hS x hx
    rw [PMF.mem_support_iff, condSampleDist_apply pHat (hπ S hS) x, Finset.prod_ne_zero_iff]
    intro k hk; refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    have hi_masked : i ∈ cumulMasked S k := by
      rw [cumulMasked_eq_union_of_lt (Finset.mem_range.mp hk)]; exact Finset.mem_union_left _ hi
    exact hsupp_tok S hS k hk i hi_masked x ((PMF.mem_support_iff _ x).mp hx)
  refine ⟨toReal_klDiv_marginalSampleDist_le pData pHat π hπ hsupp, ?_⟩
  have hdec := decoupling_eq_real pData pHat π hπ
    (dtcSchedule_uniformBatchExchangeability hK hKL') hfin
  have hideal := (dtc_ideal_klDiv_le_fDTC_mul_dtc_real pData hK hKL).trans
    (mul_le_mul_of_nonneg_right (fDTC_top_le_harmonic_bound hK hKL hHK)
      (pmfDualTotalCorrelationReal_nonneg pData Finset.univ))
  linarith

/-- **Logarithmic KL sampling error bound for the DTC-adaptive schedule**: under the optimal mask
predictor $p^\star$, for $2 \le L$, $K \le L$, and $\log(L - 1) + 1 < K$,
$D(p_{\mathrm{data}} \Vert p_{Y_{\mathrm{out}}}) \le
\frac{\mathrm{DTC}(p_{\mathrm{data}})}{K - \log(L - 1) - 1}\,(\log(L - 1) + 1)$. -/
theorem main_dtc_log_bound_real {L K : ℕ} {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (hL : 2 ≤ L) (hKL : K ≤ L)
    (hlogK : Real.log ((L : ℝ) - 1) + 1 < (K : ℝ)) :
    let hHK : (harmonic (L - 1) : ℝ) < K := (harmonic_pred_le_log_add_one hL).trans_lt hlogK
    let π := dtcSchedule L K Finset.univ (one_le_of_harmonic_lt hHK)
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hKL)
    (klDiv pData.toMeasure (marginalSampleDist (trueMaskPredictor pData) π).toMeasure).toReal ≤
      pmfDualTotalCorrelationReal pData Finset.univ /
        ((K : ℝ) - Real.log ((L : ℝ) - 1) - 1) * (Real.log ((L : ℝ) - 1) + 1) := by
  intro hHK π
  have hfin : predErrorENNReal pData (trueMaskPredictor pData) π ≠ ⊤ := by simp [π]
  obtain ⟨h1, h2⟩ := main_dtc_theorem_real pData (trueMaskPredictor pData) hKL hHK hfin
  rw [predErrorReal_trueMaskPredictor, add_zero] at h2
  refine (h1.trans h2).trans ?_
  have hH_le : (harmonic (L - 1) : ℝ) ≤ Real.log ((L : ℝ) - 1) + 1 :=
    harmonic_pred_le_log_add_one hL
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hfrac : (harmonic (L - 1) : ℝ) / ((K : ℝ) - (harmonic (L - 1) : ℝ)) ≤
      (Real.log ((L : ℝ) - 1) + 1) / ((K : ℝ) - Real.log ((L : ℝ) - 1) - 1) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hHK) (by linarith)]
    nlinarith
  refine (mul_le_mul_of_nonneg_right hfrac
    (pmfDualTotalCorrelationReal_nonneg pData Finset.univ)).trans_eq ?_
  ring

/-- **DTC iteration complexity corollary**: under the optimal mask predictor $p^\star$, for
$2 \le L$, $\varepsilon > 0$, and $H_{L-1} < K \le L$ satisfying
$(\mathrm{DTC}(p_{\mathrm{data}}) / \varepsilon + 1)\,(\log(L - 1) + 1) \le K$, the marginal
KL sampling error of $\pi_{\mathrm{dtc}}(K, [L])$ is at most $\varepsilon$. -/
theorem main_dtc_iteration_complexity {L K : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) {ε : ℝ} (hL : 2 ≤ L) (hε : 0 < ε)
    (hKL : K ≤ L) (hHK : (harmonic (L - 1) : ℝ) < K)
    (hiter : (pmfDualTotalCorrelationReal pData Finset.univ / ε + 1) *
      (Real.log ((L : ℝ) - 1) + 1) ≤ (K : ℝ)) :
    (klDiv pData.toMeasure
      (marginalSampleDist (trueMaskPredictor pData)
        (dtcSchedule L K Finset.univ (one_le_of_harmonic_lt hHK)
          (by rw [Finset.card_univ, Fintype.card_fin]; exact hKL))).toMeasure).toReal ≤ ε := by
  let π := dtcSchedule L K Finset.univ (one_le_of_harmonic_lt hHK)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hKL)
  have hfin : predErrorENNReal pData (trueMaskPredictor pData) π ≠ ⊤ := by simp [π]
  obtain ⟨h1, h2⟩ := main_dtc_theorem_real pData (trueMaskPredictor pData) hKL hHK hfin
  rw [predErrorReal_trueMaskPredictor, add_zero] at h2
  refine (h1.trans h2).trans ?_
  have hD_nn : 0 ≤ pmfDualTotalCorrelationReal pData Finset.univ :=
    pmfDualTotalCorrelationReal_nonneg pData Finset.univ
  have hH_le : (harmonic (L - 1) : ℝ) ≤ Real.log ((L : ℝ) - 1) + 1 :=
    harmonic_pred_le_log_add_one hL
  have hprod : (pmfDualTotalCorrelationReal pData Finset.univ / ε + 1) *
      (harmonic (L - 1) : ℝ) ≤ (K : ℝ) :=
    (mul_le_mul_of_nonneg_left hH_le (by positivity)).trans hiter
  have hmul : (pmfDualTotalCorrelationReal pData Finset.univ + ε) *
      (harmonic (L - 1) : ℝ) ≤ ε * (K : ℝ) := by
    have := mul_le_mul_of_nonneg_left hprod hε.le
    have hsimp : ε * ((pmfDualTotalCorrelationReal pData Finset.univ / ε + 1) *
        (harmonic (L - 1) : ℝ)) =
        (pmfDualTotalCorrelationReal pData Finset.univ + ε) * (harmonic (L - 1) : ℝ) := by
      field_simp [hε.ne']
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hHK)]
  linarith

end MainDTCTheorem

end Papers.arxiv_2602_20126
