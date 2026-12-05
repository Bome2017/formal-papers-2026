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
public import Papers.arxiv_2602_20126.Decomposition
public import Papers.arxiv_2602_20126.Objective
public import Papers.arxiv_2602_20126.Schedule

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Total-Correlation Analysis and Main Sampling Guarantee for the TC-Adaptive Scheme

This module formalizes the total-correlation (TC) convergence analysis and main sampling
theorem for the TC-adaptive randomized unmasking schedule $\pi_{\mathrm{tc}}$ from Zhao and Cai
(*Adaptation to Intrinsic Dependence in Diffusion Language Models*, `arXiv:2602.20126v1`), under
standard Lean axioms:

1. **Uniform batch exchangeability** (`tcSchedule_uniformBatchExchangeability`): the TC-adaptive
   schedule $\pi_{\mathrm{tc}}(K, [L])$ satisfies uniform-subset batch exchangeability.
2. **Exact inductive KL characterization** (`tc_klDiv_eq_fTC_mul_tc`,
   `tc_cond_klDiv_eq_fTC_mul_tc`, `tc_ideal_klDiv_eq_fTC_mul_tc_real`,
   `tc_ideal_klDiv_eq_fTC_mul_tc_ennreal`): the expected KL divergence of the idealized sub-batch
   sampler under $\pi_{\mathrm{tc}}(K, \mathcal{I})$ equals
   $f_{\mathrm{tc}}(K, |\mathcal{I}|)\,\mathrm{TC}(X_{\mathcal{I}} \mid x_{\mathcal{I}^c})$,
   proven by induction on $K$ via recursive KL decomposition, double counting, and telescoping
   weights.
3. **Main TC sampling theorem and iteration complexity** (`main_tc_theorem_ennreal`,
   `main_tc_theorem_real`, `main_tc_log_bound_real`, `main_tc_iteration_complexity`): combining
   schedule-mixture convexity, prediction-sampling decoupling, the exact TC identity, and the
   harmonic and logarithmic bounds on $f_{\mathrm{tc}}(K, L)$.

## Main declarations

- `tcSchedule_uniformBatchExchangeability`
- `tc_klDiv_eq_fTC_mul_tc`, `tc_cond_klDiv_eq_fTC_mul_tc`
- `tc_ideal_klDiv_eq_fTC_mul_tc_real`, `tc_ideal_klDiv_eq_fTC_mul_tc_ennreal`
- `main_tc_theorem_ennreal`, `main_tc_theorem_real`
- `main_tc_log_bound_real`, `main_tc_iteration_complexity`

## Source correspondence

In `arXiv:2602.20126`:
- `analysis.tex` (`lem:tc-f`, `eq:tc-f`, `eq:tc-f-final`) and `proof-TC.tex`:
  `tc_klDiv_eq_fTC_mul_tc`, `tc_cond_klDiv_eq_fTC_mul_tc`,
  `tc_ideal_klDiv_eq_fTC_mul_tc_real`, `tc_ideal_klDiv_eq_fTC_mul_tc_ennreal`.
- `results.tex` (`thm:main-tc`, `eq:main-results-tc`, iteration complexity):
  `tcSchedule_uniformBatchExchangeability`, `main_tc_theorem_ennreal`, `main_tc_theorem_real`,
  `main_tc_log_bound_real`, `main_tc_iteration_complexity`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2602_20126

/-! ### 1. Support and Uniform Batch Exchangeability of the TC Schedule -/

section Exchangeability

private lemma wTC_nonneg_bound {L : ℕ} :
    ∀ K L' ℓ, 2 ≤ K → K ≤ L' → L' ≤ L → 1 ≤ ℓ → ℓ ≤ L' - K + 1 → 0 ≤ wTC K L' ℓ :=
  fun _ _ _ hK' hKL' _ _ hℓ2 ↦ wTC_nonneg hK' hKL' hℓ2

private lemma psiTC_sum_pos {L : ℕ} :
    ∀ K L', 2 ≤ K → K ≤ L' → L' ≤ L → 0 < ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wTC K L' ℓ :=
  fun K L' hK hKL _ ↦ psiTC_def K L' ▸ psiTC_pos hK hKL

private abbrev tcRec (L K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    PMF (List (Finset (Fin L))) :=
  recursiveSchedule L wTC wTC_nonneg_bound psiTC_sum_pos K I hK hKI

private lemma tcSchedule_eq_tcRec {L K : ℕ} (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    tcSchedule L K I hK hKI = tcRec L K I hK hKI := rfl

private lemma mem_support_tcSchedule {L K : ℕ} {I : Finset (Fin L)} {hK : 1 ≤ K}
    {hKI : K ≤ I.card} {S : List (Finset (Fin L))}
    (hS : S ∈ (tcSchedule L K I hK hKI).support) :
    S.length = K ∧ IsPartitionOf I S := by
  rw [tcSchedule_eq_tcRec] at hS
  exact mem_support_recursiveSchedule L wTC wTC_nonneg_bound psiTC_sum_pos K I hK hKI hS

private lemma tsum_pmf_real_eq_sum_support {α : Type*} (p : PMF α) [Fintype ↑p.support]
    (f : α → ℝ) :
    (∑' a, (p a).toReal * f a) = ∑ a ∈ p.support.toFinset, (p a).toReal * f a :=
  tsum_eq_sum fun a ha ↦ by
    have h0 : p a = 0 := (p.apply_eq_zero_iff a).mpr fun hm ↦ ha (Set.mem_toFinset.mpr hm)
    simp [h0]

private lemma tsum_pmf_ennreal_eq_sum_support {α : Type*} (p : PMF α) [Fintype ↑p.support]
    (f : α → ℝ≥0∞) :
    (∑' a, p a * f a) = ∑ a ∈ p.support.toFinset, p a * f a :=
  tsum_eq_sum fun a ha ↦ by
    have h0 : p a = 0 := (p.apply_eq_zero_iff a).mpr fun hm ↦ ha (Set.mem_toFinset.mpr hm)
    simp [h0]

/-- The TC-adaptive randomized unmasking schedule on all coordinates satisfies uniform batch
exchangeability. -/
theorem tcSchedule_uniformBatchExchangeability {L K : ℕ} (hK : 1 ≤ K)
    (hKL : K ≤ (Finset.univ : Finset (Fin L)).card) :
    HasUniformBatchExchangeability (tcSchedule L K Finset.univ hK hKL) := by
  intro f
  rw [tcSchedule_eq_tcRec, tsum_pmf_real_eq_sum_support, tsum_pmf_real_eq_sum_support]
  have hexch := recursiveSchedule_sum_batch_eq_sum_masked L wTC wTC_nonneg_bound psiTC_sum_pos
    K Finset.univ hK hKL ∅ (Finset.disjoint_empty_left _) f
  simp only [Finset.empty_union] at hexch
  rw [hexch]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hpart : IsPartitionOf Finset.univ S :=
    (mem_support_recursiveSchedule L wTC wTC_nonneg_bound psiTC_sum_pos K Finset.univ hK hKL
      (Set.mem_toFinset.mp hS)).2
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cumulMasked_eq_sdiff_cumulUnmasked hpart k]

end Exchangeability

/-! ### 2. Combinatorial Telescoping and Probabilistic Bridges -/

section Helpers

variable {L : ℕ} {X : Type*}

private abbrev subRestrict {I J : Finset (Fin L)} (hJI : J ⊆ I) (z : ↥I → X) : ↥J → X :=
  fun j ↦ z ⟨j.1, hJI j.2⟩

private lemma measurable_finset_restrict_tc [MeasurableSpace X] (S : Finset (Fin L)) :
    Measurable (S.restrict : (Fin L → X) → (↥S → X)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

private lemma toReal_multiInfo_map_restrict [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (q : PMF (Fin L → X)) (A : Finset (Fin L)) :
    (multiInfo (q.map A.restrict).toMeasure).toReal = pmfTotalCorrelationReal q A := by
  rw [toReal_multiInfo_eq_totalCorrelationReal, totalCorrelationReal_def,
    pmfTotalCorrelationReal_def, totalCorrelationReal_def, subsetEntropyReal_univ,
    subsetEntropyReal_eq_shannonEntropyReal,
    ← PMF.toMeasure_map A.restrict q (measurable_finset_restrict_tc A)]
  congr 1
  have hmarg : ∀ i : ↥A,
      shannonEntropyReal ((q.toMeasure.map A.restrict).map (fun z ↦ z i)) =
        shannonEntropyReal (q.toMeasure.map (fun x ↦ x i.1)) := fun i ↦ by
    rw [Measure.map_map (measurable_pi_apply i) (measurable_finset_restrict_tc A)]
    rfl
  simp_rw [hmarg]
  exact Finset.sum_bij (fun (i : ↥A) _ ↦ i.1) (fun i _ ↦ i.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma fiberCond_map_general {α β γ δ : Type*} (p : PMF α) (r : α → β)
    (f : β → γ) (g : β → δ) (c : γ)
    (hc : (p.map r).map f c ≠ 0) (hc' : p.map (f ∘ r) c ≠ 0) :
    ((p.map r).fiberCond f c hc).map g = (p.fiberCond (f ∘ r) c hc').map (g ∘ r) := by
  classical
  ext d
  rw [PMF.map_apply, PMF.map_apply]
  have h1 : ∀ y : β, (if d = g y then (p.map r).fiberCond f c hc y else 0) =
      ∑' a : α, if y = r a then (if d = g y then
        (if f y = c then p a * (p.map (f ∘ r) c)⁻¹ else 0) else 0) else 0 := by
    intro y
    rw [pmf_fiberCond_apply_eq, PMF.map_apply, PMF.map_comp]
    by_cases hd : d = g y
    · by_cases hf : f y = c
      · simp only [hd, hf, ↓reduceIte, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun a ↦ ?_
        by_cases hy : y = r a
        · subst hy; simp
        · simp [hy]
      · simp [hd, hf]
    · simp [hd]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  rw [tsum_eq_single (r a)]
  · by_cases hd : d = g (r a) <;> by_cases hf : f (r a) = c <;> simp [hd, hf]
  · intro y hy; simp [hy]

private lemma sum_Icc_sub_succ (g : ℕ → ℝ) (n : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 n, (g (ℓ + 1) - g ℓ) = g (n + 1) - g 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih]
    ring

private lemma sum_Icc_succ_top (g : ℕ → ℝ) (n : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 (n + 1), g ℓ = (∑ ℓ ∈ Finset.Icc 1 n, g ℓ) + g (n + 1) := by
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), add_comm]

private lemma sum_powersetCard_one (I : Finset (Fin L)) (h : Finset (Fin L) → ℝ) :
    ∑ A ∈ Finset.powersetCard 1 I, h A = ∑ i ∈ I, h {i} := by
  classical
  symm
  refine Finset.sum_bij (fun i _ ↦ {i}) (fun i hi ↦ by simp [Finset.mem_powersetCard, hi])
    (fun _ _ _ _ heq ↦ Finset.singleton_injective heq)
    (fun A hA ↦ by
      obtain ⟨hAI, hcard⟩ := Finset.mem_powersetCard.mp hA
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨i, hAI (Finset.mem_singleton_self i), rfl⟩)
    (fun _ _ ↦ rfl)

private lemma tc_weighted_sum_telescoping {K : ℕ} (I : Finset (Fin L)) (hK : 2 ≤ K)
    (hKI : K ≤ I.card) (h : Finset (Fin L) → ℝ) :
    (psiTC K I.card)⁻¹ *
      ∑ ℓ ∈ Finset.Icc 1 (I.card - K + 1), wTC K I.card ℓ *
        ((Nat.choose I.card ℓ : ℝ)⁻¹ * ∑ A ∈ Finset.powersetCard ℓ I,
          ((∑ i ∈ A, h {i} - h A) +
            fTC (K - 1) (I.card - ℓ) *
              ((∑ j ∈ I \ A, (h (insert j A) - h A)) - (h I - h A)))) =
      fTC K I.card * (∑ i ∈ I, h {i} - h I) := by
  set L' := I.card
  set H₁ := ∑ i ∈ I, h {i}
  let S (m : ℕ) : ℝ := ∑ A ∈ Finset.powersetCard m I, h A
  let α (ℓ : ℕ) : ℝ :=
    (1 + ((L' : ℝ) - ℓ - 1) * fTC (K - 1) (L' - ℓ)) / (Nat.choose L' ℓ : ℝ)
  let β (ℓ : ℕ) : ℝ :=
    (((ℓ + 1 : ℕ) : ℝ) * fTC (K - 1) (L' - ℓ)) / (Nat.choose L' ℓ : ℝ)
  have hS1 : S 1 = H₁ := sum_powersetCard_one I h
  have ha_eq : ∀ ℓ ∈ Finset.Icc 1 (L' - K + 1),
      (Nat.choose L' ℓ : ℝ)⁻¹ * ∑ A ∈ Finset.powersetCard ℓ I,
        ((∑ i ∈ A, h {i} - h A) +
          fTC (K - 1) (L' - ℓ) *
            ((∑ j ∈ I \ A, (h (insert j A) - h A)) - (h I - h A))) =
      ((ℓ : ℝ) / L') * H₁ - fTC (K - 1) (L' - ℓ) * h I - α ℓ * S ℓ + β ℓ * S (ℓ + 1) := by
    intro ℓ hℓ
    obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp hℓ
    have hℓI : ℓ ≤ L' := by omega
    have hch_ne : (Nat.choose L' ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hℓI).ne'
    have hinner : ∀ A ∈ Finset.powersetCard ℓ I,
        (∑ i ∈ A, h {i} - h A) +
          fTC (K - 1) (L' - ℓ) * ((∑ j ∈ I \ A, (h (insert j A) - h A)) - (h I - h A)) =
        (∑ i ∈ A, h {i}) - fTC (K - 1) (L' - ℓ) * h I -
          (1 + ((L' : ℝ) - ℓ - 1) * fTC (K - 1) (L' - ℓ)) * h A +
          fTC (K - 1) (L' - ℓ) * ∑ j ∈ I \ A, h (insert j A) := by
      intro A hA
      obtain ⟨hAI, hAcard⟩ := Finset.mem_powersetCard.mp hA
      have hcard_sdiff : ((I \ A).card : ℝ) = (L' : ℝ) - ℓ := by
        rw [Finset.card_sdiff_of_subset hAI, hAcard, Nat.cast_sub hℓI]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_sdiff]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_powersetCard_sum_insert I ℓ h,
      mul_add, mul_sub, mul_sub, inv_choose_mul_sum_powersetCard I hℓ1 hℓI (fun i ↦ h {i})]
    have hconst : (Nat.choose L' ℓ : ℝ)⁻¹ *
        ((Nat.choose L' ℓ : ℝ) * (fTC (K - 1) (L' - ℓ) * h I)) =
        fTC (K - 1) (L' - ℓ) * h I := by
      rw [← mul_assoc, inv_mul_cancel₀ hch_ne, one_mul]
    rw [hconst]
    dsimp only [α, β, S]
    ring
  have hsum_split :
      (∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wTC K L' ℓ *
        ((Nat.choose L' ℓ : ℝ)⁻¹ * ∑ A ∈ Finset.powersetCard ℓ I,
          ((∑ i ∈ A, h {i} - h A) +
            fTC (K - 1) (L' - ℓ) *
              ((∑ j ∈ I \ A, (h (insert j A) - h A)) - (h I - h A))))) =
      (∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wTC K L' ℓ * ((ℓ : ℝ) / L')) * H₁ -
        (∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wTC K L' ℓ * fTC (K - 1) (L' - ℓ)) * h I +
        ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1),
          (wTC K L' ℓ * β ℓ * S (ℓ + 1) - wTC K L' ℓ * α ℓ * S ℓ) := by
    rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [ha_eq ℓ hℓ]]
    have hrew : ∀ ℓ ∈ Finset.Icc 1 (L' - K + 1),
        wTC K L' ℓ * (((ℓ : ℝ) / L') * H₁ - fTC (K - 1) (L' - ℓ) * h I -
            α ℓ * S ℓ + β ℓ * S (ℓ + 1)) =
        (wTC K L' ℓ * ((ℓ : ℝ) / L') * H₁ - wTC K L' ℓ * fTC (K - 1) (L' - ℓ) * h I) +
          (wTC K L' ℓ * β ℓ * S (ℓ + 1) - wTC K L' ℓ * α ℓ * S ℓ) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul]
  have htele :
      (∑ ℓ ∈ Finset.Icc 1 (L' - K + 1),
        (wTC K L' ℓ * β ℓ * S (ℓ + 1) - wTC K L' ℓ * α ℓ * S ℓ)) =
      -(wTC K L' 1 * α 1 * S 1) := by
    rw [sum_Icc_succ_top _ (L' - K)]
    have hβ_top : β (L' - K + 1) = 0 := by
      dsimp only [β]
      rw [show L' - (L' - K + 1) = K - 1 by omega, fTC_diag (by omega), mul_zero, zero_div]
    have hstep : ∀ ℓ ∈ Finset.Icc 1 (L' - K),
        wTC K L' ℓ * β ℓ * S (ℓ + 1) - wTC K L' ℓ * α ℓ * S ℓ =
        wTC K L' (ℓ + 1) * α (ℓ + 1) * S (ℓ + 1) - wTC K L' ℓ * α ℓ * S ℓ := by
      intro ℓ hℓ
      obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp hℓ
      have hw := wTC_telescope_step hK hKI hℓ1 hℓ2
      have hα_succ : α (ℓ + 1) =
          (1 + ((L' : ℝ) - (ℓ + 1) - 1) * fTC (K - 1) (L' - (ℓ + 1))) /
            (Nat.choose L' (ℓ + 1) : ℝ) := by
        dsimp only [α]; push_cast; rfl
      rw [hα_succ, ← hw]
    rw [Finset.sum_congr rfl hstep, sum_Icc_sub_succ (fun x ↦ wTC K L' x * α x * S x),
      hβ_top, mul_zero, zero_mul]
    ring
  have hα1 : α 1 = (1 + ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1)) / L' := by
    dsimp only [α]
    rw [Nat.choose_one_right, Nat.cast_one]
    congr 1; ring
  have hcoeff1 := sum_wTC_mul_div_sub_alpha hK hKI
  have hcoeff2 := sum_wTC_mul_fTC hK hKI
  have hpsi_ne : psiTC K L' ≠ 0 := (psiTC_pos hK hKI).ne'
  have hfTC_eq : fTC K L' =
      1 - (1 + ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1)) / psiTC K L' := by
    conv_lhs => rw [show K = (K - 2) + 2 by omega, fTC_succ_succ]
    simp only [show (K - 2) + 1 = K - 1 by omega, show (K - 2) + 2 = K by omega]
  rw [hsum_split, htele, hS1, hα1, hcoeff2]
  have hcomb :
      (∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wTC K L' ℓ * ((ℓ : ℝ) / L')) * H₁ -
        (psiTC K L' - 1 - ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1)) * h I +
        -(wTC K L' 1 * ((1 + ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1)) / L') * H₁) =
      (psiTC K L' - (1 + ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1))) * (H₁ - h I) := by
    linear_combination hcoeff1 * H₁
  rw [hcomb, ← mul_assoc, hfTC_eq]
  congr 1
  field_simp [hpsi_ne]

end Helpers

/-! ### 3. Exact Inductive Characterization of Idealized TC Sampling Error -/

section ExactTCIdentity

variable {L : ℕ} {X : Type*}

/-- Recursive KL divergence decomposition specialized directly to `recursiveSchedule` and
`firstBatchPMF`: for any weight family `(w, hw, hpsi)` and $2 \le K \le |I|$, conditioned on
already unmasked tokens $X_{I^c} = x_{I^c}$, the expected KL divergence of the idealized sub-batch
sampler decomposes into the expected first-batch conditional total correlation plus the expected
$(K - 1)$-step continuation KL divergence. -/
theorem recursiveSchedule_klDiv_decomposition_real [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (w : ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ K L' ℓ, 2 ≤ K → K ≤ L' → L' ≤ L → 1 ≤ ℓ → ℓ ≤ L' - K + 1 → 0 ≤ w K L' ℓ)
    (hpsi : ∀ K L', 2 ≤ K → K ≤ L' → L' ≤ L → 0 < ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), w K L' ℓ)
    (pData : PMF (Fin L → X)) {K : ℕ} (I : Finset (Fin L)) (hK : 2 ≤ K) (hKI : K ≤ I.card)
    (x_Ic : ↥(Finset.univ \ I) → X) (hx : pData.map (Finset.univ \ I).restrict x_Ic ≠ 0) :
    let q := pData.fiberCond (Finset.univ \ I).restrict x_Ic hx
    let pCond := q.map I.restrict
    let π := recursiveSchedule L w hw hpsi K I (by omega) hKI
    let π₁ := firstBatchPMF L w hw hpsi K I hK hKI
    ∑' S, (π S).toReal * (klDiv pCond.toMeasure (idealSubBatchLaw pCond S).toMeasure).toReal =
      ∑ S₁ : Finset (Fin L), (π₁ S₁).toReal *
        (if hS₁ : S₁ ⊆ I ∧ K - 1 ≤ (I \ S₁).card then
          pmfTotalCorrelationReal q S₁ +
            ∑ b : ↥S₁ → X, (q.map S₁.restrict b).toReal *
              (if hb : q.map S₁.restrict b ≠ 0 then
                let qRem := (q.fiberCond S₁.restrict b hb).map (I \ S₁).restrict
                let πRem := recursiveSchedule L w hw hpsi (K - 1) (I \ S₁) (by omega) hS₁.2
                ∑' rest, (πRem rest).toReal *
                  (klDiv qRem.toMeasure (idealSubBatchLaw qRem rest).toMeasure).toReal
              else 0)
        else 0) := by
  classical
  intro q pCond π π₁
  let π_rest : Finset (Fin L) → PMF (List (Finset (Fin L))) := fun S₁ ↦
    if h : K - 1 ≤ (I \ S₁).card then
      recursiveSchedule L w hw hpsi (K - 1) (I \ S₁) (by omega) h
    else PMF.pure []
  have hπ_eq : π = π₁.bind fun S₁ ↦ (π_rest S₁).map (S₁ :: ·) := by
    dsimp only [π, π₁, π_rest]
    rw [recursiveSchedule_eq_firstBatchPMF_bind L w hw hpsi K I hK hKI]
    ext S; simp only [PMF.bind_apply]
    refine tsum_congr fun S₁ ↦ ?_
    by_cases h0 : firstBatchPMF L w hw hpsi K I hK hKI S₁ = 0
    · simp [h0]
    · have hcard := (mem_support_firstBatchPMF L w hw hpsi ((PMF.mem_support_iff _ S₁).mpr h0)).2.2
      rw [dite_eq_left hcard, dite_eq_left hcard]
  have hπ₁_sub : ∀ S₁ ∈ π₁.support, S₁ ⊆ I :=
    fun _ hS₁ ↦ (mem_support_firstBatchPMF L w hw hpsi hS₁).2.1
  have hπ_rest_part : ∀ S₁ ∈ π₁.support, ∀ rest ∈ (π_rest S₁).support,
      IsPartitionOf (I \ S₁) rest := by
    intro S₁ hS₁ rest hrest
    have hcard := (mem_support_firstBatchPMF L w hw hpsi hS₁).2.2
    dsimp only [π_rest] at hrest
    rw [dite_eq_left hcard] at hrest
    exact (mem_support_recursiveSchedule L w hw hpsi (K - 1) (I \ S₁) (by omega) hcard hrest).2
  have hrec := recursive_klDiv_decomposition_real pData I x_Ic hx π₁ π_rest hπ₁_sub hπ_rest_part
  dsimp only at hrec
  rw [hπ_eq]
  refine hrec.trans (Finset.sum_congr rfl fun S₁ _ ↦ ?_)
  by_cases hS₁_supp : S₁ ∈ π₁.support
  · obtain ⟨_, hAI, hcard⟩ := mem_support_firstBatchPMF L w hw hpsi hS₁_supp
    rw [dite_eq_left hAI, dite_eq_left ⟨hAI, hcard⟩]
    congr 1
    have hmapA : pCond.map (subRestrict hAI) = q.map S₁.restrict := by
      dsimp only [pCond]; rw [PMF.map_comp]; rfl
    have hmi : (multiInfo (pCond.map (subRestrict hAI)).toMeasure).toReal =
        pmfTotalCorrelationReal q S₁ := by
      rw [hmapA, toReal_multiInfo_map_restrict q S₁]
    rw [hmi]; congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hbeq : pCond.map (subRestrict hAI) b = q.map S₁.restrict b := by rw [hmapA]
    by_cases hb' : q.map S₁.restrict b ≠ 0
    · have hb : pCond.map (subRestrict hAI) b ≠ 0 := by rwa [hbeq]
      rw [dite_eq_left hb, dite_eq_left hb', hbeq]
      congr 1
      have hfib : (pCond.fiberCond (subRestrict hAI) b hb).map (subRestrict Finset.sdiff_subset) =
          (q.fiberCond S₁.restrict b hb').map (I \ S₁).restrict :=
        fiberCond_map_general q I.restrict (subRestrict hAI) (subRestrict Finset.sdiff_subset)
          b hb hb'
      have hrest_eq : π_rest S₁ =
          recursiveSchedule L w hw hpsi (K - 1) (I \ S₁) (by omega) hcard := by
        dsimp only [π_rest]; rw [dite_eq_left hcard]
      dsimp only
      rw [hfib, hrest_eq]
    · have hb : ¬ (pCond.map (subRestrict hAI) b ≠ 0) := by rwa [hbeq]
      rw [dite_eq_right hb, dite_eq_right hb', mul_zero, mul_zero]
  · simp [(π₁.apply_eq_zero_iff S₁).mpr hS₁_supp]

private lemma klDiv_pmf_toMeasure_self {α : Type*} [MeasurableSpace α] (p : PMF α) :
    klDiv p.toMeasure p.toMeasure = 0 := by
  have h : ∀ (μ : Measure α) [IsProbabilityMeasure μ], klDiv μ μ = 0 := fun μ _ ↦ klDiv_self μ
  exact @h p.toMeasure (PMF.toMeasure.isProbabilityMeasure p)

/-- General inductive characterization of the expected KL divergence of the idealized sub-batch
sampler under the TC-adaptive schedule $\pi_{\mathrm{tc}}(K, I)$ on any distribution `q` over
length-$L$ token sequences. -/
theorem tc_klDiv_eq_fTC_mul_tc [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (q : PMF (Fin L → X)) (K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    ∑' S, (tcSchedule L K I hK hKI S).toReal *
      (klDiv (q.map I.restrict).toMeasure
        (idealSubBatchLaw (q.map I.restrict) S).toMeasure).toReal =
      fTC K I.card * pmfTotalCorrelationReal q I := by
  classical
  induction K generalizing q I with
  | zero => omega
  | succ K' ih =>
    cases K' with
    | zero =>
      rw [tcSchedule_eq_tcRec, tsum_pmf_real_eq_sum_support, recursiveSchedule_expectation_one]
      have hrest : IsPartitionOf (I \ I) [] :=
        (isPartitionOf_nil_iff (I \ I)).mpr (Finset.sdiff_self I)
      rw [toReal_idealSubBatchLaw_cons_klDiv (q.map I.restrict) (Finset.Subset.refl I) hrest]
      have htail :
          (∑ b : ↥I → X, ((q.map I.restrict).map (subRestrict (Finset.Subset.refl I)) b).toReal *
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
      have hid : (q.map I.restrict).map (fun z (i : ↥I) ↦ z ⟨i.1, (Finset.Subset.refl I) i.2⟩) =
          q.map I.restrict := by rw [PMF.map_comp]; rfl
      rw [htail, add_zero, hid, toReal_multiInfo_map_restrict q I]
      by_cases hcard : I.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
        rw [Finset.card_singleton, fTC_one_one, zero_mul, pmfTotalCorrelationReal_def,
          totalCorrelationReal_eq_polymatroidTC, polymatroidTC_singleton]
      · rw [fTC_one_of_two_le (by omega), one_mul]
    | succ K'' =>
      rw [tcSchedule_eq_tcRec, tsum_pmf_real_eq_sum_support, recursiveSchedule_expectation_succ]
      change (psiTC (K'' + 2) I.card)⁻¹ *
          ∑ ℓ ∈ Finset.Icc 1 (I.card - (K'' + 2) + 1), wTC (K'' + 2) I.card ℓ *
            ((Nat.choose I.card ℓ : ℝ)⁻¹ * ∑ A ∈ Finset.powersetCard ℓ I,
              if h : K'' + 1 ≤ (I \ A).card then
                ∑ rest ∈ (tcRec L (K'' + 1) (I \ A) (by omega) h).support.toFinset,
                  (tcRec L (K'' + 1) (I \ A) (by omega) h rest).toReal *
                    (klDiv (q.map I.restrict).toMeasure
                      (idealSubBatchLaw (q.map I.restrict) (A :: rest)).toMeasure).toReal
              else 0) =
        fTC (K'' + 2) I.card * pmfTotalCorrelationReal q I
      have hterm : ∀ ℓ ∈ Finset.Icc 1 (I.card - (K'' + 2) + 1),
          ∀ A ∈ Finset.powersetCard ℓ I,
          (if h : K'' + 1 ≤ (I \ A).card then
            ∑ rest ∈ (tcRec L (K'' + 1) (I \ A) (by omega) h).support.toFinset,
              (tcRec L (K'' + 1) (I \ A) (by omega) h rest).toReal *
                (klDiv (q.map I.restrict).toMeasure
                  (idealSubBatchLaw (q.map I.restrict) (A :: rest)).toMeasure).toReal
          else 0) =
          (∑ i ∈ A, subsetEntropyReal q.toMeasure {i} - subsetEntropyReal q.toMeasure A) +
            fTC ((K'' + 2) - 1) (I.card - ℓ) *
              ((∑ j ∈ I \ A, (subsetEntropyReal q.toMeasure (insert j A) -
                  subsetEntropyReal q.toMeasure A)) -
                (subsetEntropyReal q.toMeasure I - subsetEntropyReal q.toMeasure A)) := by
        intro ℓ hℓ A hA
        have hKI' : K'' + 1 ≤ (I \ A).card := card_sdiff_ge_of_mem_powersetCard hKI hℓ hA
        obtain ⟨hAI, hAcard⟩ := Finset.mem_powersetCard.mp hA
        have hcard_sdiff : (I \ A).card = I.card - ℓ := by
          rw [Finset.card_sdiff_of_subset hAI, hAcard]
        rw [dite_eq_left hKI']
        let πSub := tcRec L (K'' + 1) (I \ A) (by omega) hKI'
        have hmapA : (q.map I.restrict).map (subRestrict hAI) = q.map A.restrict := by
          rw [PMF.map_comp]; rfl
        have hstep_rest : ∀ rest ∈ πSub.support.toFinset,
            (πSub rest).toReal *
              (klDiv (q.map I.restrict).toMeasure
                (idealSubBatchLaw (q.map I.restrict) (A :: rest)).toMeasure).toReal =
            (πSub rest).toReal * pmfTotalCorrelationReal q A +
              ∑ b : ↥A → X,
                if hb' : q.map A.restrict b ≠ 0 then
                  let q' := (q.fiberCond A.restrict b hb').map (I \ A).restrict
                  (q.map A.restrict b).toReal * ((πSub rest).toReal *
                    (klDiv q'.toMeasure (idealSubBatchLaw q' rest).toMeasure).toReal)
                else 0 := by
          intro rest hrest
          have hpart : IsPartitionOf (I \ A) rest :=
            (mem_support_recursiveSchedule L wTC wTC_nonneg_bound psiTC_sum_pos
              (K'' + 1) (I \ A) (by omega) hKI' (Set.mem_toFinset.mp hrest)).2
          have hmi : (multiInfo ((q.map I.restrict).map (subRestrict hAI)).toMeasure).toReal =
              pmfTotalCorrelationReal q A := by
            rw [hmapA, toReal_multiInfo_map_restrict q A]
          rw [toReal_idealSubBatchLaw_cons_klDiv (q.map I.restrict) hAI hpart,
            hmi, mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hbeq : (q.map I.restrict).map (subRestrict hAI) b = q.map A.restrict b := by
            rw [hmapA]
          by_cases hb' : q.map A.restrict b ≠ 0
          · have hb : (q.map I.restrict).map (subRestrict hAI) b ≠ 0 := by rwa [hbeq]
            rw [dite_eq_left hb, dite_eq_left hb', hbeq]
            have hfib : ((q.map I.restrict).fiberCond (subRestrict hAI) b hb).map
                (subRestrict Finset.sdiff_subset) =
                (q.fiberCond A.restrict b hb').map (I \ A).restrict :=
              fiberCond_map_general q I.restrict (subRestrict hAI)
                (subRestrict Finset.sdiff_subset) b hb hb'
            rw [hfib]; ring
          · have hb : ¬ ((q.map I.restrict).map (subRestrict hAI) b ≠ 0) := by rwa [hbeq]
            rw [dite_eq_right hb, dite_eq_right hb', mul_zero, mul_zero]
        have hsum_eq :
            (∑ rest ∈ πSub.support.toFinset, (πSub rest).toReal *
              (klDiv (q.map I.restrict).toMeasure
                (idealSubBatchLaw (q.map I.restrict) (A :: rest)).toMeasure).toReal) =
            pmfTotalCorrelationReal q A +
              fTC (K'' + 1) (I.card - ℓ) * condTotalCorrelationReal q.toMeasure (I \ A) A := by
          rw [Finset.sum_congr rfl hstep_rest, Finset.sum_add_distrib, ← Finset.sum_mul,
            sum_support_toReal_eq_one πSub, one_mul, Finset.sum_comm]
          congr 1
          have hb_sum : ∀ b : ↥A → X,
              (∑ rest ∈ πSub.support.toFinset,
                if hb' : q.map A.restrict b ≠ 0 then
                  let q' := (q.fiberCond A.restrict b hb').map (I \ A).restrict
                  (q.map A.restrict b).toReal * ((πSub rest).toReal *
                    (klDiv q'.toMeasure (idealSubBatchLaw q' rest).toMeasure).toReal)
                else 0) =
              fTC (K'' + 1) (I.card - ℓ) *
                if hb' : q.map A.restrict b ≠ 0 then
                  (q.map A.restrict b).toReal *
                    pmfTotalCorrelationReal (q.fiberCond A.restrict b hb') (I \ A)
                else 0 := by
            intro b
            by_cases hb' : q.map A.restrict b ≠ 0
            · simp only [dite_eq_left hb']
              rw [← Finset.mul_sum, ← tsum_pmf_real_eq_sum_support πSub]
              have hih := ih (q.fiberCond A.restrict b hb') (I \ A) (by omega) hKI'
              rw [tcSchedule_eq_tcRec, hcard_sdiff] at hih
              rw [hih]; ring
            · simp only [dite_eq_right hb', Finset.sum_const_zero, mul_zero]
          simp_rw [hb_sum]
          rw [← Finset.mul_sum,
            condTotalCorrelationReal_pmf_eq_sum_fiber q (I \ A) A Finset.sdiff_disjoint]
        rw [hsum_eq, pmfTotalCorrelationReal_def, totalCorrelationReal_eq_polymatroidTC,
          polymatroidTC_def, condTotalCorrelationReal_eq_polymatroidTC q.toMeasure
            Finset.sdiff_disjoint, polymatroidTC_def, Finset.sdiff_union_of_subset hAI]
        simp_rw [Finset.singleton_union]
        rfl
      rw [show (psiTC (K'' + 2) I.card)⁻¹ *
            ∑ ℓ ∈ Finset.Icc 1 (I.card - (K'' + 2) + 1), wTC (K'' + 2) I.card ℓ *
              ((Nat.choose I.card ℓ : ℝ)⁻¹ * ∑ A ∈ Finset.powersetCard ℓ I,
                if h : K'' + 1 ≤ (I \ A).card then
                  ∑ rest ∈ (tcRec L (K'' + 1) (I \ A) (by omega) h).support.toFinset,
                    (tcRec L (K'' + 1) (I \ A) (by omega) h rest).toReal *
                      (klDiv (q.map I.restrict).toMeasure
                        (idealSubBatchLaw (q.map I.restrict) (A :: rest)).toMeasure).toReal
                else 0) =
          (psiTC (K'' + 2) I.card)⁻¹ *
            ∑ ℓ ∈ Finset.Icc 1 (I.card - (K'' + 2) + 1), wTC (K'' + 2) I.card ℓ *
              ((Nat.choose I.card ℓ : ℝ)⁻¹ * ∑ A ∈ Finset.powersetCard ℓ I,
                ((∑ i ∈ A, subsetEntropyReal q.toMeasure {i} - subsetEntropyReal q.toMeasure A) +
                  fTC ((K'' + 2) - 1) (I.card - ℓ) *
                    ((∑ j ∈ I \ A, (subsetEntropyReal q.toMeasure (insert j A) -
                        subsetEntropyReal q.toMeasure A)) -
                      (subsetEntropyReal q.toMeasure I - subsetEntropyReal q.toMeasure A)))) from
        congrArg _ (Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg _
          (congrArg _ (Finset.sum_congr rfl (hterm ℓ hℓ))))]
      rw [tc_weighted_sum_telescoping I (by omega : 2 ≤ K'' + 2) hKI
        (subsetEntropyReal q.toMeasure), pmfTotalCorrelationReal_def,
        totalCorrelationReal_eq_polymatroidTC, polymatroidTC_def]

/-- Exact characterization of the expected KL sampling error of the idealized sub-batch sampler
under $\pi_{\mathrm{tc}}(K, I)$ conditioned on the already revealed tokens $X_{I^c} = x_{I^c}$. -/
theorem tc_cond_klDiv_eq_fTC_mul_tc [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card)
    (x_Ic : ↥(Finset.univ \ I) → X) (hx : pData.map (Finset.univ \ I).restrict x_Ic ≠ 0) :
    let q := pData.fiberCond (Finset.univ \ I).restrict x_Ic hx
    ∑' S, (tcSchedule L K I hK hKI S).toReal *
      (klDiv (q.map I.restrict).toMeasure
        (idealSubBatchLaw (q.map I.restrict) S).toMeasure).toReal =
      fTC K I.card * pmfTotalCorrelationReal q I :=
  tc_klDiv_eq_fTC_mul_tc (pData.fiberCond (Finset.univ \ I).restrict x_Ic hx) K I hK hKI

private def univRestrictEquiv (L : ℕ) (X : Type*) :
    (↥(Finset.univ : Finset (Fin L)) → X) ≃ (Fin L → X) where
  toFun z i := z ⟨i, Finset.mem_univ i⟩
  invFun x := Finset.univ.restrict x
  left_inv z := by funext ⟨i, _⟩; rfl
  right_inv _ := rfl

private lemma klDiv_idealSubBatchLaw_univ_eq [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) {S : List (Finset (Fin L))}
    (hpart : IsPartitionOf Finset.univ S) :
    klDiv (pData.map Finset.univ.restrict).toMeasure
        (idealSubBatchLaw (pData.map Finset.univ.restrict) S).toMeasure =
      klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure := by
  have h1 : (pData.map Finset.univ.restrict).map (univRestrictEquiv L X) = pData := by
    rw [PMF.map_comp]
    exact PMF.map_id pData
  have h2 : (idealSubBatchLaw (pData.map Finset.univ.restrict) S).map (univRestrictEquiv L X) =
      condSampleDist (trueMaskPredictor pData) S :=
    idealSubBatchLaw_univ_eq_condSampleDist pData hpart
  rw [← klDiv_pmf_map_equiv (pData.map Finset.univ.restrict)
    (idealSubBatchLaw (pData.map Finset.univ.restrict) S) (univRestrictEquiv L X), h1, h2]

/-- Exact real-valued formula for the expected KL sampling error of the idealized sampler under
the TC-adaptive schedule $\pi_{\mathrm{tc}}(K, [L])$. -/
theorem tc_ideal_klDiv_eq_fTC_mul_tc_real [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) {K : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L) :
    ∑' S, (tcSchedule L K Finset.univ hK (by simpa using hKL) S).toReal *
      (klDiv pData.toMeasure
        (condSampleDist (trueMaskPredictor pData) S).toMeasure).toReal =
      fTC K L * pmfTotalCorrelationReal pData Finset.univ := by
  have hKL' : K ≤ (Finset.univ : Finset (Fin L)).card := by simpa using hKL
  have hbase := tc_klDiv_eq_fTC_mul_tc pData K Finset.univ hK hKL'
  have hcard : (Finset.univ : Finset (Fin L)).card = L := by simp
  rw [hcard] at hbase
  rw [← hbase]
  refine tsum_congr fun S ↦ ?_
  by_cases hS : S ∈ (tcSchedule L K Finset.univ hK hKL').support
  · rw [klDiv_idealSubBatchLaw_univ_eq pData (mem_support_tcSchedule hS).2]
  · simp [(tcSchedule L K Finset.univ hK hKL' |>.apply_eq_zero_iff S).mpr hS]

/-- Exact extended-real formula for the expected KL sampling error of the idealized sampler under
the TC-adaptive schedule $\pi_{\mathrm{tc}}(K, [L])$. -/
theorem tc_ideal_klDiv_eq_fTC_mul_tc_ennreal [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) {K : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L) :
    ∑' S, tcSchedule L K Finset.univ hK (by simpa using hKL) S *
      klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure =
      ENNReal.ofReal (fTC K L * pmfTotalCorrelationReal pData Finset.univ) := by
  have hKL' : K ≤ (Finset.univ : Finset (Fin L)).card := by simpa using hKL
  let π := tcRec L K Finset.univ hK hKL'
  have hπ_ne : ∀ S ∈ π.support,
      klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure ≠ ⊤ :=
    fun S hS ↦ (klDiv_pmf_ne_top_iff _ _).mpr fun x hx ↦
      (PMF.mem_support_iff _ x).mpr
        (pData_mem_support_idealSampleDist ((PMF.mem_support_iff _ x).mp hx)
          (mem_support_tcSchedule hS).2)
  change (∑' S, π S *
      klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure) = _
  have htsum_eq :
      (∑' S, π S * klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure) =
      ∑ S ∈ π.support.toFinset,
        π S * klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure :=
    tsum_pmf_ennreal_eq_sum_support π _
  have hne_top :
      (∑' S, π S * klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure) ≠
        ⊤ := by
    rw [htsum_eq]
    refine ENNReal.sum_ne_top.mpr fun S hS ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top π S) (hπ_ne S (Set.mem_toFinset.mp hS))
  rw [← ENNReal.ofReal_toReal hne_top]
  congr 1
  rw [htsum_eq, ENNReal.toReal_sum fun S hS ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top π S) (hπ_ne S (Set.mem_toFinset.mp hS))]
  have hreal :
      (∑ S ∈ π.support.toFinset,
        (π S * klDiv pData.toMeasure
          (condSampleDist (trueMaskPredictor pData) S).toMeasure).toReal) =
      ∑' S, (π S).toReal *
        (klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure).toReal := by
    simp_rw [ENNReal.toReal_mul]
    exact (tsum_pmf_real_eq_sum_support π _).symm
  rw [hreal]
  exact tc_ideal_klDiv_eq_fTC_mul_tc_real pData hK hKL

end ExactTCIdentity

/-! ### 4. Main TC Sampling Error Bounds and Iteration Complexity -/

section MainTheorem

variable {L : ℕ} {X : Type*}

/-- Extended-real KL sampling error guarantee for the TC-adaptive randomized unmasking schedule
$\pi_{\mathrm{tc}}(K, [L])$ with an arbitrary factorized mask predictor $\widehat{p}$:
$$D(p_{\mathrm{data}} \Vert p_{Y_{\mathrm{out}}}) \le
\mathbb{E}_{S \sim \pi_{\mathrm{tc}}}[D(p_{\mathrm{data}} \Vert p_{Y_{\mathrm{out}}^S})] \le
\frac{H_{L - K + 1} - 1}{K + H_{L - K + 1} - 2}\,\mathrm{TC}(p_{\mathrm{data}}) +
\varepsilon_{\mathrm{pred}}(\pi_{\mathrm{tc}}).$$ -/
theorem main_tc_theorem_ennreal [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    {K : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L) :
    let π := tcSchedule L K Finset.univ (by omega) (by simpa using hKL)
    klDiv pData.toMeasure (marginalSampleDist pHat π).toMeasure ≤
      ∑' S, π S * klDiv pData.toMeasure (condSampleDist pHat S).toMeasure ∧
    ∑' S, π S * klDiv pData.toMeasure (condSampleDist pHat S).toMeasure ≤
      ENNReal.ofReal (((harmonic (L - K + 1) : ℝ) - 1) /
        ((K : ℝ) + (harmonic (L - K + 1) : ℝ) - 2) *
        pmfTotalCorrelationReal pData Finset.univ) +
        predErrorENNReal pData pHat π := by
  intro π
  refine ⟨klDiv_marginalSampleDist_le pData pHat π, ?_⟩
  have hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S :=
    fun _ hS ↦ (mem_support_tcSchedule hS).2
  have hexch : HasUniformBatchExchangeability π :=
    tcSchedule_uniformBatchExchangeability (by omega) (by simpa using hKL)
  rw [decoupling_eq_ennreal pData pHat π hπ hexch,
    tc_ideal_klDiv_eq_fTC_mul_tc_ennreal pData (by omega) hKL]
  exact add_le_add
    (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (fTC_le_harmonic_bound hK hKL)
        (pmfTotalCorrelationReal_nonneg pData Finset.univ))) le_rfl

/-- Real-valued KL sampling error guarantee for the TC-adaptive randomized unmasking schedule
$\pi_{\mathrm{tc}}(K, [L])$ when the prediction error is finite. -/
theorem main_tc_theorem_real [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) (pHat : MaskPredictor L X)
    {K : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L)
    (hfin : predErrorENNReal pData pHat
      (tcSchedule L K Finset.univ (by omega) (by simpa using hKL)) ≠ ⊤) :
    let π := tcSchedule L K Finset.univ (by omega) (by simpa using hKL)
    (klDiv pData.toMeasure (marginalSampleDist pHat π).toMeasure).toReal ≤
      ∑' S, (π S).toReal * (klDiv pData.toMeasure (condSampleDist pHat S).toMeasure).toReal ∧
    ∑' S, (π S).toReal * (klDiv pData.toMeasure (condSampleDist pHat S).toMeasure).toReal ≤
      ((harmonic (L - K + 1) : ℝ) - 1) /
        ((K : ℝ) + (harmonic (L - K + 1) : ℝ) - 2) *
        pmfTotalCorrelationReal pData Finset.univ +
        predErrorReal pData pHat π := by
  intro π
  have hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S :=
    fun _ hS ↦ (mem_support_tcSchedule hS).2
  have hexch : HasUniformBatchExchangeability π :=
    tcSchedule_uniformBatchExchangeability (by omega) (by simpa using hKL)
  have hsupp_tok := (predErrorENNReal_ne_top_iff pData pHat π hπ).mp hfin
  have hsupp : ∀ S ∈ π.support, pData.support ⊆ (condSampleDist pHat S).support := by
    intro S hS x hx
    rw [PMF.mem_support_iff, condSampleDist_apply pHat (hπ S hS) x, Finset.prod_ne_zero_iff]
    intro k hk
    refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    have hi_masked : i ∈ cumulMasked S k := by
      rw [cumulMasked_eq_union_of_lt (Finset.mem_range.mp hk)]
      exact Finset.mem_union_left _ hi
    exact hsupp_tok S hS k hk i hi_masked x ((PMF.mem_support_iff _ x).mp hx)
  refine ⟨toReal_klDiv_marginalSampleDist_le pData pHat π hπ hsupp, ?_⟩
  have hdec := decoupling_eq_real pData pHat π hπ hexch hfin
  have hideal := tc_ideal_klDiv_eq_fTC_mul_tc_real pData (by omega) hKL
  have hbound := mul_le_mul_of_nonneg_right (fTC_le_harmonic_bound hK hKL)
    (pmfTotalCorrelationReal_nonneg pData Finset.univ)
  linarith

/-- Logarithmic KL sampling error bound for the idealized sampler under the TC-adaptive schedule
$\pi_{\mathrm{tc}}(K, [L])$ in the regime $2 \le K$ and $K + 7 \le L$. -/
theorem main_tc_log_bound_real [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) {K : ℕ} (hK : 2 ≤ K) (hKL : K + 7 ≤ L) :
    let π := tcSchedule L K Finset.univ (by omega) (by simpa using (by omega : K ≤ L))
    (klDiv pData.toMeasure (marginalSampleDist (trueMaskPredictor pData) π).toMeasure).toReal ≤
      pmfTotalCorrelationReal pData Finset.univ / (K : ℝ) * Real.log L := by
  intro π
  have hπ : ∀ S ∈ π.support, IsPartitionOf Finset.univ S :=
    fun _ hS ↦ (mem_support_tcSchedule hS).2
  have hsupp : ∀ S ∈ π.support,
      pData.support ⊆ (condSampleDist (trueMaskPredictor pData) S).support :=
    fun S hS x hx ↦ (PMF.mem_support_iff _ x).mpr
      (pData_mem_support_idealSampleDist ((PMF.mem_support_iff _ x).mp hx) (hπ S hS))
  calc
    (klDiv pData.toMeasure (marginalSampleDist (trueMaskPredictor pData) π).toMeasure).toReal
      ≤ ∑' S, (π S).toReal *
          (klDiv pData.toMeasure (condSampleDist (trueMaskPredictor pData) S).toMeasure).toReal :=
        toReal_klDiv_marginalSampleDist_le pData (trueMaskPredictor pData) π hπ hsupp
    _ = fTC K L * pmfTotalCorrelationReal pData Finset.univ :=
        tc_ideal_klDiv_eq_fTC_mul_tc_real pData (by omega) (by omega)
    _ ≤ (Real.log L / (K : ℝ)) * pmfTotalCorrelationReal pData Finset.univ :=
        mul_le_mul_of_nonneg_right (fTC_le_log_div hK hKL)
          (pmfTotalCorrelationReal_nonneg pData Finset.univ)
    _ = pmfTotalCorrelationReal pData Finset.univ / (K : ℝ) * Real.log L := by ring

/-- Iteration complexity corollary for the TC-adaptive schedule with optimal mask predictor:
achieving $\varepsilon$-accuracy in KL divergence requires at most
$\frac{\mathrm{TC}(p_{\mathrm{data}})}{\varepsilon}\log L$ sampling iterations. -/
theorem main_tc_iteration_complexity [Fintype X] [DecidableEq X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pData : PMF (Fin L → X)) {K : ℕ} {ε : ℝ} (hε : 0 < ε) (hK : 2 ≤ K) (hKL : K + 7 ≤ L)
    (hiter : pmfTotalCorrelationReal pData Finset.univ / ε * Real.log L ≤ (K : ℝ)) :
    let π := tcSchedule L K Finset.univ (by omega) (by simpa using (by omega : K ≤ L))
    (klDiv pData.toMeasure (marginalSampleDist (trueMaskPredictor pData) π).toMeasure).toReal ≤
      ε := by
  intro π
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have h1 := main_tc_log_bound_real pData hK hKL
  have h2 : pmfTotalCorrelationReal pData Finset.univ * Real.log L ≤ (K : ℝ) * ε := by
    have hiter' : pmfTotalCorrelationReal pData Finset.univ * Real.log L / ε ≤ (K : ℝ) := by
      linarith [show pmfTotalCorrelationReal pData Finset.univ / ε * Real.log L =
        pmfTotalCorrelationReal pData Finset.univ * Real.log L / ε by ring]
    exact (div_le_iff₀ hε).mp hiter'
  have h3 : pmfTotalCorrelationReal pData Finset.univ / (K : ℝ) * Real.log L ≤ ε := by
    rw [show pmfTotalCorrelationReal pData Finset.univ / (K : ℝ) * Real.log L =
      pmfTotalCorrelationReal pData Finset.univ * Real.log L / (K : ℝ) by ring,
      div_le_iff₀ hKpos]
    linarith
  exact h1.trans h3

end MainTheorem

end Papers.arxiv_2602_20126
