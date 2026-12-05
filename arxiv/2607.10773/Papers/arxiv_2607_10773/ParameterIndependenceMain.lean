module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqin Tang, Qing-Long Zhou, "Weak
   Inhomogeneous Poissonian Pair Correlation and Equidistribution", arXiv:2607.10773,
   https://arxiv.org/abs/2607.10773. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10773.Defs
public import Papers.arxiv_2607_10773.ParameterIndependence
public import Mathlib.Probability.ProductMeasure

import Papers.arxiv_2607_10773.SubseqSandwich
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Probabilistic Step 2 and Theorem 1.3 for Parameter Independence of Weak Inhomogeneous PPC

Completes Section 4, Step 2 (`\label{thm3}`) and Theorem 1.3 (`\label{thm3}`) of Tang and Zhou
(`arXiv:2607.10773`): for $0 < \delta < 1$ and distinct $\gamma_1, \gamma_2 \in (0, 1/2]$, there
exists a sequence $y : \mathbb{N} \to \mathbb{R}$ having weak $\gamma_1$-PPC with parameter
$\delta$ while failing weak $\gamma_2$-PPC with parameter $\delta$.

## Main declarations

- `Papers.«arxiv-2607.10773».cumLen_sq_ratio_tendsto`: ratio $N_{(m+2)^2} / N_{(m+1)^2} \to 1$.
- `Papers.«arxiv-2607.10773».ae_circleHasWeakInhomPPC_blockSeq`: Step 2, almost-sure weak
  $\gamma_1$-PPC for `blockSeq δ γ₂ ω`.
- `Papers.«arxiv-2607.10773».exists_hasWeakInhomPPC_and_not_hasWeakInhomPPC`: Theorem 1.3.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2607_10773

/-! ### Finite-Sum, Cumulative-Length, and Indicator Helpers -/

private lemma sum_offDiag_eq (s : Finset ℕ) (g : ℕ × ℕ → ℝ) :
    ∑ p ∈ s.offDiag, g p = ∑ a ∈ s, ∑ b ∈ s, if a = b then 0 else g (a, b) := by
  classical
  have h1 : (∑ p ∈ s.diag, if p.1 = p.2 then (0 : ℝ) else g p) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by simp [(Finset.mem_diag.mp hp).2]
  have h2 := Finset.sum_union (Finset.disjoint_diag_offDiag s)
    (f := fun p : ℕ × ℕ ↦ if p.1 = p.2 then 0 else g p)
  rw [Finset.diag_union_offDiag, Finset.sum_product, h1, zero_add] at h2
  exact (Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_offDiag.mp hp).2.2]).trans h2.symm

private lemma sum_offDiag_add_diag (s : Finset ℕ) (h : ℕ → ℝ) :
    ∑ p ∈ s.offDiag, h p.1 * h p.2 + ∑ a ∈ s, h a ^ 2 = (∑ a ∈ s, h a) ^ 2 := by
  rw [sum_offDiag_eq, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hs1 := Finset.add_sum_erase s (fun b ↦ if a = b then (0 : ℝ) else h a * h b) ha
  have hs2 := Finset.add_sum_erase s (fun b ↦ h a * h b) ha
  simp only [ite_true, zero_add] at hs1
  rw [← hs1, ← hs2, sq, add_comm (h a * h a)]
  congr 1; exact Finset.sum_congr rfl fun b hb ↦ by simp [Ne.symm (Finset.mem_erase.mp hb).1]

private lemma sum_blockHalfSize_eq (δ : ℝ) (t : ℕ) :
    ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) = (cumLen δ t : ℝ) / 2 := by
  induction t with
  | zero => simp [cumLen_zero]
  | succ t ih => rw [Finset.sum_range_succ, cumLen_succ, ih]; push_cast; ring

private lemma cumLen_eq_add_sum_Ico (δ : ℝ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    cumLen δ t₂ = cumLen δ t₁ + ∑ b ∈ Finset.Ico t₁ t₂, 2 * blockHalfSize δ b := by
  induction h with
  | refl => simp
  | step _ ih => rename_i k hk; rw [cumLen_succ, ih, Finset.sum_Ico_succ_top hk]; ring

private noncomputable def ballInd (θ : UnitAddCircle) (r : ℝ) : UnitAddCircle → ℝ :=
  (Metric.closedBall θ r).indicator 1

private lemma measurable_ballInd (θ : UnitAddCircle) (r : ℝ) : Measurable (ballInd θ r) :=
  measurable_const.indicator measurableSet_closedBall

private lemma ballInd_nonneg (θ : UnitAddCircle) (r : ℝ) (y : UnitAddCircle) : 0 ≤ ballInd θ r y :=
  Set.indicator_apply_nonneg fun _ ↦ zero_le_one

private lemma ballInd_le_one (θ : UnitAddCircle) (r : ℝ) (y : UnitAddCircle) :
    ballInd θ r y ≤ 1 := by
  classical
  simp only [ballInd, Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num

private lemma ballInd_eq_of_norm_eq {a b θ₁ θ₂ : UnitAddCircle} {r : ℝ}
    (h : ‖a - θ₁‖ = ‖b - θ₂‖) : ballInd θ₁ r a = ballInd θ₂ r b := by
  classical
  simp only [ballInd, Set.indicator_apply, Pi.one_apply, Metric.mem_closedBall, dist_eq_norm, h]

private lemma ballInd_neg (θ : UnitAddCircle) (r : ℝ) (y : UnitAddCircle) :
    ballInd θ r (-y) = ballInd (-θ) r y :=
  ballInd_eq_of_norm_eq (by rw [← norm_neg]; congr 1; abel)

private lemma ballInd_eq_ite {a b θ : UnitAddCircle} {r : ℝ} :
    (if ‖a - b - θ‖ ≤ r then (1 : ℝ) else 0) = ballInd θ r (a - b) := by
  classical
  simp [ballInd, Set.indicator_apply, Metric.mem_closedBall, dist_eq_norm]

/-! ### Block-Sum Decomposition for `blockSeq` -/

private noncomputable def offBlockPairCorr (x : ℕ → UnitAddCircle) (θ : UnitAddCircle)
    (s δ : ℝ) (t : ℕ) : ℝ :=
  ((cumLen δ t : ℝ) ^ ((2 : ℝ) - δ))⁻¹ * ∑ p ∈ (Finset.range t).offDiag,
    (blockHalfSize δ p.1 : ℝ) * (blockHalfSize δ p.2 : ℝ) *
      ballInd θ (s / (cumLen δ t : ℝ) ^ δ) (x p.1 - x p.2)

private lemma range_cumLen_eq_biUnion (δ : ℝ) (t : ℕ) :
    Finset.range (cumLen δ t) =
      (Finset.range t).biUnion fun b ↦ Finset.Ico (cumLen δ b) (cumLen δ (b + 1)) := by
  ext k; simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ico]
  refine ⟨fun hk ↦ ⟨blockOfIdx δ k, ?_, cumLen_blockOfIdx_le δ k, lt_cumLen_blockOfIdx_succ δ k⟩,
    fun ⟨b, hb, _, hk⟩ ↦ hk.trans_le ((strictMono_cumLen δ).monotone hb)⟩
  exact (strictMono_cumLen δ).lt_iff_lt.mp ((cumLen_blockOfIdx_le δ k).trans_lt hk)

private lemma disjoint_blockIco {δ : ℝ} {b c : ℕ} (hbc : b ≠ c) :
    Disjoint (Finset.Ico (cumLen δ b) (cumLen δ (b + 1)))
      (Finset.Ico (cumLen δ c) (cumLen δ (c + 1))) := by
  rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Ico] at hk1 hk2
  rcases lt_or_gt_of_ne hbc with hlt | hgt
  · have := (strictMono_cumLen δ).monotone (by omega : b + 1 ≤ c); omega
  · have := (strictMono_cumLen δ).monotone (by omega : c + 1 ≤ b); omega

private lemma blockIco_eq_union (δ : ℝ) (b : ℕ) :
    Finset.Ico (cumLen δ b) (cumLen δ (b + 1)) =
      Finset.Ico (cumLen δ b) (cumLen δ b + blockHalfSize δ b) ∪
        Finset.Ico (cumLen δ b + blockHalfSize δ b) (cumLen δ (b + 1)) := by
  ext k; simp only [Finset.mem_Ico, Finset.mem_union]; rw [cumLen_succ]; omega

private lemma blockIco_disjoint (δ : ℝ) (b : ℕ) :
    Disjoint (Finset.Ico (cumLen δ b) (cumLen δ b + blockHalfSize δ b))
      (Finset.Ico (cumLen δ b + blockHalfSize δ b) (cumLen δ (b + 1))) := by
  rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Ico] at hk1 hk2; omega

private lemma same_block_norm_ge {δ : ℝ} {γ₁ γ₂ : UnitAddCircle} {x : ℕ → UnitAddCircle}
    {b k₁ k₂ : ℕ} (hk1 : k₁ ∈ Finset.Ico (cumLen δ b) (cumLen δ (b + 1)))
    (hk2 : k₂ ∈ Finset.Ico (cumLen δ b) (cumLen δ (b + 1))) :
    min ‖γ₁‖ (min ‖γ₁ - γ₂‖ ‖γ₁ + γ₂‖) ≤
      ‖blockSeq δ γ₂ x (k₁ + 1) - blockSeq δ γ₂ x (k₂ + 1) - γ₁‖ := by
  have hmem : ∀ k ∈ Finset.Ico (cumLen δ b) (cumLen δ (b + 1)),
      blockSeq δ γ₂ x (k + 1) = x b ∨ blockSeq δ γ₂ x (k + 1) = x b + γ₂ := fun k hk ↦ by
    have hk' := Finset.mem_Ico.mp hk
    by_cases h : k < cumLen δ b + blockHalfSize δ b
    · exact Or.inl (blockSeq_firstHalf hk'.1 h)
    · exact Or.inr (blockSeq_secondHalf (not_lt.mp h) hk'.2)
  rcases hmem k₁ hk1 with h1 | h1 <;> rcases hmem k₂ hk2 with h2 | h2 <;> rw [h1, h2]
  · rw [show x b - x b - γ₁ = -γ₁ by abel, norm_neg]; exact min_le_left _ _
  · rw [show x b - (x b + γ₂) - γ₁ = -(γ₁ + γ₂) by abel, norm_neg]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · rw [show x b + γ₂ - x b - γ₁ = -(γ₁ - γ₂) by abel, norm_neg]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [show x b + γ₂ - (x b + γ₂) - γ₁ = -γ₁ by abel, norm_neg]; exact min_le_left _ _

private lemma sum_halfBlock_eq {δ : ℝ} {γ₁ γ₂ : UnitAddCircle} {x : ℕ → UnitAddCircle}
    {A B : Finset ℕ} {c₁ c₂ : UnitAddCircle} {r : ℝ}
    (hA : ∀ k ∈ A, blockSeq δ γ₂ x (k + 1) = c₁)
    (hB : ∀ k ∈ B, blockSeq δ γ₂ x (k + 1) = c₂) :
    (∑ k₁ ∈ A, ∑ k₂ ∈ B,
        if ‖blockSeq δ γ₂ x (k₁ + 1) - blockSeq δ γ₂ x (k₂ + 1) - γ₁‖ ≤ r
        then (1 : ℝ) else 0) = (A.card : ℝ) * (B.card : ℝ) * ballInd γ₁ r (c₁ - c₂) := by
  rw [Finset.sum_congr rfl fun k₁ hk1 ↦ Finset.sum_congr rfl fun k₂ hk2 ↦ by
    rw [hA k₁ hk1, hB k₂ hk2, ballInd_eq_ite]]; simp [mul_assoc]

private lemma diff_block_sum_eq {δ : ℝ} {γ₁ γ₂ : UnitAddCircle} {x : ℕ → UnitAddCircle}
    {b c : ℕ} (hbc : b ≠ c) (r : ℝ) :
    (∑ k₁ ∈ Finset.Ico (cumLen δ b) (cumLen δ (b + 1)),
      ∑ k₂ ∈ Finset.Ico (cumLen δ c) (cumLen δ (c + 1)),
        if k₁ ≠ k₂ ∧ ‖blockSeq δ γ₂ x (k₁ + 1) - blockSeq δ γ₂ x (k₂ + 1) - γ₁‖ ≤ r
        then (1 : ℝ) else 0) =
      (blockHalfSize δ b : ℝ) * (blockHalfSize δ c : ℝ) *
        (2 * ballInd γ₁ r (x b - x c) + ballInd (γ₁ - γ₂) r (x b - x c) +
          ballInd (γ₁ + γ₂) r (x b - x c)) := by
  have hne : ∀ k₁ ∈ Finset.Ico (cumLen δ b) (cumLen δ (b + 1)),
      ∀ k₂ ∈ Finset.Ico (cumLen δ c) (cumLen δ (c + 1)), k₁ ≠ k₂ := fun k₁ hk1 k₂ hk2 heq ↦
    Finset.disjoint_left.mp (disjoint_blockIco hbc) hk1 (heq ▸ hk2)
  have hf : ∀ d k, k ∈ Finset.Ico (cumLen δ d) (cumLen δ d + blockHalfSize δ d) →
      blockSeq δ γ₂ x (k + 1) = x d := fun d k hk ↦
    blockSeq_firstHalf (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  have hs : ∀ d k, k ∈ Finset.Ico (cumLen δ d + blockHalfSize δ d) (cumLen δ (d + 1)) →
      blockSeq δ γ₂ x (k + 1) = x d + γ₂ := fun d k hk ↦
    blockSeq_secondHalf (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  have hcs : ∀ d, (Finset.Ico (cumLen δ d + blockHalfSize δ d) (cumLen δ (d + 1))).card =
      blockHalfSize δ d := fun d ↦ by rw [cumLen_succ, Nat.card_Ico]; omega
  trans ∑ k₁ ∈ Finset.Ico (cumLen δ b) (cumLen δ (b + 1)),
      ∑ k₂ ∈ Finset.Ico (cumLen δ c) (cumLen δ (c + 1)),
        if ‖blockSeq δ γ₂ x (k₁ + 1) - blockSeq δ γ₂ x (k₂ + 1) - γ₁‖ ≤ r then (1 : ℝ) else 0
  · exact Finset.sum_congr rfl fun k₁ hk1 ↦ Finset.sum_congr rfl fun k₂ hk2 ↦ by
      simp [hne k₁ hk1 k₂ hk2]
  rw [blockIco_eq_union δ b, Finset.sum_union (blockIco_disjoint δ b)]
  simp_rw [blockIco_eq_union δ c, Finset.sum_union (blockIco_disjoint δ c), Finset.sum_add_distrib]
  rw [sum_halfBlock_eq (hf b) (hf c), sum_halfBlock_eq (hf b) (hs c),
    sum_halfBlock_eq (hs b) (hf c), sum_halfBlock_eq (hs b) (hs c)]
  simp only [Nat.card_Ico, add_tsub_cancel_left, hcs]
  rw [ballInd_eq_of_norm_eq (congr_arg norm (by abel) :
        ‖x b - (x c + γ₂) - γ₁‖ = ‖x b - x c - (γ₁ + γ₂)‖),
    ballInd_eq_of_norm_eq (congr_arg norm (by abel) :
        ‖x b + γ₂ - x c - γ₁‖ = ‖x b - x c - (γ₁ - γ₂)‖),
    show x b + γ₂ - (x c + γ₂) = x b - x c by abel]; ring

private lemma circleWeakPairCorrFn_blockSeq_eq {δ s : ℝ} {γ₁ γ₂ : UnitAddCircle}
    (x : ℕ → UnitAddCircle) {t : ℕ}
    (hr : s / (cumLen δ t : ℝ) ^ δ < min ‖γ₁‖ (min ‖γ₁ - γ₂‖ ‖γ₁ + γ₂‖)) :
    circleWeakPairCorrFn (blockSeq δ γ₂ x) γ₁ s δ (cumLen δ t) =
      2 * offBlockPairCorr x γ₁ s δ t + offBlockPairCorr x (γ₁ - γ₂) s δ t +
        offBlockPairCorr x (γ₁ + γ₂) s δ t := by
  classical
  let r : ℝ := s / (cumLen δ t : ℝ) ^ δ
  let f : ℕ → ℕ → ℝ := fun k₁ k₂ ↦
    if k₁ ≠ k₂ ∧ ‖blockSeq δ γ₂ x (k₁ + 1) - blockSeq δ γ₂ x (k₂ + 1) - γ₁‖ ≤ r then 1 else 0
  rw [circleWeakPairCorrFn_def, div_eq_inv_mul]
  have hcard : (((Finset.Icc 1 (cumLen δ t)).offDiag.filter fun p ↦
        ‖blockSeq δ γ₂ x p.1 - blockSeq δ γ₂ x p.2 - γ₁‖ ≤ r).card : ℝ) =
      ∑ k₁ ∈ Finset.range (cumLen δ t), ∑ k₂ ∈ Finset.range (cumLen δ t), f k₁ k₂ := by
    rw [Finset.card_filter, Nat.cast_sum, sum_offDiag_eq]
    have hIcc : Finset.Icc 1 (cumLen δ t) = (Finset.range (cumLen δ t)).image (· + 1) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨a, ha, h⟩ ↦ ⟨by omega, by omega⟩⟩
    simp_rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [f]; split_ifs <;> simp_all
  have hpair : Set.PairwiseDisjoint (Finset.range t : Set ℕ)
      (fun b ↦ Finset.Ico (cumLen δ b) (cumLen δ (b + 1))) :=
    fun _ _ _ _ hne ↦ disjoint_blockIco hne
  rw [hcard, range_cumLen_eq_biUnion, Finset.sum_biUnion hpair]
  trans ((cumLen δ t : ℝ) ^ ((2 : ℝ) - δ))⁻¹ * ∑ p ∈ (Finset.range t).offDiag,
      (blockHalfSize δ p.1 : ℝ) * (blockHalfSize δ p.2 : ℝ) *
        (2 * ballInd γ₁ r (x p.1 - x p.2) + ballInd (γ₁ - γ₂) r (x p.1 - x p.2) +
          ballInd (γ₁ + γ₂) r (x p.1 - x p.2))
  · congr 1; rw [sum_offDiag_eq]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [Finset.sum_biUnion hpair]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hbc : b = c
    · subst hbc; simp only [ite_true]
      refine Finset.sum_eq_zero fun k₁ hk1 ↦ Finset.sum_eq_zero fun k₂ hk2 ↦ ?_
      have hmin := same_block_norm_ge (γ₁ := γ₁) (γ₂ := γ₂) (x := x) hk1 hk2
      have hnot : ¬ (‖blockSeq δ γ₂ x (k₁ + 1) - blockSeq δ γ₂ x (k₂ + 1) - γ₁‖ ≤ r) := by linarith
      simp [f, hnot]
    · simp only [hbc, ite_false]; exact diff_block_sum_eq hbc r
  · simp only [offBlockPairCorr, r, mul_add, Finset.sum_add_distrib]
    simp only [Finset.mul_sum]; congr 2
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Expectation and Variance of `offBlockPairCorr` -/

private noncomputable def seqCircleMeasure : Measure (ℕ → UnitAddCircle) :=
  Measure.infinitePi fun _ : ℕ ↦ (volume : Measure UnitAddCircle)

private lemma isProbabilityMeasure_volume_unitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp [AddCircle.measure_univ]⟩

private lemma isProbabilityMeasure_seqCircleMeasure : IsProbabilityMeasure seqCircleMeasure := by
  have := isProbabilityMeasure_volume_unitAddCircle; dsimp only [seqCircleMeasure]; infer_instance

private lemma iIndepFun_seqCircleMeasure :
    iIndepFun (fun (i : ℕ) (ω : ℕ → UnitAddCircle) ↦ ω i) seqCircleMeasure := by
  have := isProbabilityMeasure_volume_unitAddCircle
  simpa [seqCircleMeasure] using iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ (volume : Measure UnitAddCircle)) (X := fun _ x ↦ x) fun _ ↦ measurable_id

private lemma integral_ballInd (θ : UnitAddCircle) (r : ℝ) :
    ∫ y : UnitAddCircle, ballInd θ r y = volume.real (Metric.closedBall θ r) :=
  integral_indicator_one measurableSet_closedBall

private lemma volumeReal_closedBall_unitAddCircle (θ : UnitAddCircle) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall θ r) = min 1 (2 * r) := by
  rw [measureReal_def, AddCircle.volume_closedBall, ENNReal.toReal_ofReal]
  exact le_min zero_le_one (by linarith)

private lemma volumeReal_closedBall_neg (θ : UnitAddCircle) (r : ℝ) :
    volume.real (Metric.closedBall (-θ) r) = volume.real (Metric.closedBall θ r) := by
  simp only [measureReal_def, AddCircle.volume_closedBall]

private lemma memLp_ballInd_diff (θ : UnitAddCircle) (r : ℝ) (b c : ℕ) :
    MemLp (fun ω : ℕ → UnitAddCircle ↦ ballInd θ r (ω b - ω c)) 2 seqCircleMeasure := by
  have := isProbabilityMeasure_seqCircleMeasure
  have hm : Measurable (fun ω : ℕ → UnitAddCircle ↦ ballInd θ r (ω b - ω c)) :=
    (measurable_ballInd θ r).comp ((measurable_pi_apply b).sub (measurable_pi_apply c))
  refine MemLp.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (ballInd_nonneg θ r _)]; exact ballInd_le_one θ r _

private lemma memLp_offBlockPairCorr (θ : UnitAddCircle) (s δ : ℝ) (t : ℕ) :
    MemLp (fun ω : ℕ → UnitAddCircle ↦ offBlockPairCorr ω θ s δ t) 2 seqCircleMeasure := by
  have hsum : MemLp (∑ p ∈ (Finset.range t).offDiag, fun ω : ℕ → UnitAddCircle ↦
      (blockHalfSize δ p.1 : ℝ) * (blockHalfSize δ p.2 : ℝ) *
        ballInd θ (s / (cumLen δ t : ℝ) ^ δ) (ω p.1 - ω p.2)) 2 seqCircleMeasure :=
    memLp_finsetSum' _ fun p _ ↦
      (memLp_ballInd_diff θ (s / (cumLen δ t : ℝ) ^ δ) p.1 p.2).const_mul _
  convert hsum.const_mul (((cumLen δ t : ℝ) ^ ((2 : ℝ) - δ))⁻¹) using 1
  ext ω; simp [offBlockPairCorr, Finset.sum_apply]

private lemma integral_ballInd_prod_volume (θ : UnitAddCircle) (r : ℝ) :
    ∫ p : UnitAddCircle × UnitAddCircle, ballInd θ r (p.1 - p.2)
        ∂((volume : Measure UnitAddCircle).prod volume) = volume.real (Metric.closedBall θ r) := by
  have := isProbabilityMeasure_volume_unitAddCircle
  have hm := (measurable_ballInd θ r).comp (measurable_fst.sub measurable_snd)
  have hint : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦ ballInd θ r (p.1 - p.2))
      ((volume : Measure UnitAddCircle).prod volume) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ (Real.norm_of_nonneg (ballInd_nonneg θ r _)).symm ▸ ballInd_le_one θ r _)
  rw [integral_prod _ hint]
  have hinner (x : UnitAddCircle) :
      ∫ y : UnitAddCircle, ballInd θ r (x - y) = volume.real (Metric.closedBall θ r) := by
    rw [show (fun y : UnitAddCircle ↦ ballInd θ r (x - y)) = fun y ↦ ballInd (x - θ) r y from
        funext fun y ↦ ballInd_eq_of_norm_eq (by rw [← norm_neg]; congr 1; abel), integral_ballInd]
    simp only [measureReal_def, AddCircle.volume_closedBall]
  simp_rw [hinner]; simp

private lemma integral_ballInd_diff {θ : UnitAddCircle} {r : ℝ} {b c : ℕ} (hbc : b ≠ c) :
    ∫ ω, ballInd θ r (ω b - ω c) ∂seqCircleMeasure = volume.real (Metric.closedBall θ r) := by
  have := isProbabilityMeasure_volume_unitAddCircle
  have hmap : seqCircleMeasure.map (fun ω : ℕ → UnitAddCircle ↦ (ω b, ω c)) =
      (volume : Measure UnitAddCircle).prod volume := by
    simpa [seqCircleMeasure] using
      Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ (volume : Measure UnitAddCircle)) hbc
  rw [← integral_ballInd_prod_volume θ r, ← hmap, integral_map
    ((measurable_pi_apply b).prodMk (measurable_pi_apply c)).aemeasurable
    ((measurable_ballInd θ r).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable]

private lemma tendsto_integral_offBlockPairCorr {δ s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs : 0 < s) (θ : UnitAddCircle) :
    Tendsto (fun t ↦ ∫ ω, offBlockPairCorr ω θ s δ t ∂seqCircleMeasure) atTop (nhds (s / 2)) := by
  have := isProbabilityMeasure_seqCircleMeasure
  have hN_top : Tendsto (fun t : ℕ ↦ (cumLen δ t : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ by exact_mod_cast two_mul_le_cumLen δ t)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hrad_zero : Tendsto (fun t : ℕ ↦ 2 * s / (cumLen δ t : ℝ) ^ δ) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hδ0).comp hN_top))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hrad_zero (min 1 ε) (lt_min one_pos hε)
  refine ⟨max 1 T₀, fun t ht ↦ ?_⟩
  let N : ℝ := (cumLen δ t : ℝ); let r : ℝ := s / N ^ δ
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have hN_pos : 0 < N := by have := two_mul_le_cumLen δ t; exact Nat.cast_pos.mpr (by omega)
  have hrad_lt := hT₀ t ((le_max_right _ _).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrad_lt
  have h2r_le : 2 * r ≤ 1 := by
    simpa [r, mul_div_assoc] using (hrad_lt.trans_le (min_le_left _ _)).le
  have hvol : volume.real (Metric.closedBall θ r) = 2 * r := by
    rw [volumeReal_closedBall_unitAddCircle θ (by positivity), min_eq_right h2r_le]
  have hint : ∀ p ∈ (Finset.range t).offDiag, Integrable (fun ω : ℕ → UnitAddCircle ↦
      (blockHalfSize δ p.1 : ℝ) * (blockHalfSize δ p.2 : ℝ) * ballInd θ r (ω p.1 - ω p.2))
      seqCircleMeasure := fun p _ ↦
    ((memLp_ballInd_diff θ r p.1 p.2).integrable (by norm_num)).const_mul _
  have hrpow_eq : N ^ ((2 : ℝ) - δ) * N ^ δ = N ^ 2 := by
    rw [← Real.rpow_add hN_pos, sub_add_cancel, Real.rpow_two]
  have hN2_ne : N ^ 2 ≠ 0 := pow_ne_zero 2 hN_pos.ne'
  have hint_sub : ∫ ω, offBlockPairCorr ω θ s δ t ∂seqCircleMeasure =
      s / 2 - (2 * s / N ^ 2) * ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) ^ 2 := by
    simp only [offBlockPairCorr, integral_const_mul]; rw [integral_finsetSum _ hint]
    have hoff := sum_offDiag_add_diag (Finset.range t) (fun b ↦ (blockHalfSize δ b : ℝ))
    rw [sum_blockHalfSize_eq] at hoff
    have hoff' : ∑ p ∈ (Finset.range t).offDiag, (blockHalfSize δ p.1 : ℝ) *
        (blockHalfSize δ p.2 : ℝ) =
        N ^ 2 / 4 - ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) ^ 2 := by
      linarith [show (N / 2) ^ 2 = N ^ 2 / 4 by ring]
    have hsum_ev : (∑ p ∈ (Finset.range t).offDiag, ∫ ω, (blockHalfSize δ p.1 : ℝ) *
        (blockHalfSize δ p.2 : ℝ) * ballInd θ r (ω p.1 - ω p.2) ∂seqCircleMeasure) =
        2 * r * (N ^ 2 / 4 - ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) ^ 2) := by
      rw [← hvol, ← hoff', Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [integral_const_mul, integral_ballInd_diff (Finset.mem_offDiag.mp hp).2.2]; ring
    rw [hsum_ev, show (cumLen δ t : ℝ) = N from rfl]
    simp only [r]
    rw [show (N ^ ((2 : ℝ) - δ))⁻¹ * (2 * (s / N ^ δ) *
          (N ^ 2 / 4 - ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) ^ 2)) =
        (2 * s / (N ^ ((2 : ℝ) - δ) * N ^ δ)) *
          (N ^ 2 / 4 - ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) ^ 2) by field_simp, hrpow_eq]
    field_simp [hN2_ne]; ring
  have hbound : (2 * s / N ^ 2) * ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) ^ 2 ≤
      2 * s / N ^ δ :=
    (mul_le_mul_of_nonneg_left (sum_blockHalfSize_sq_le hδ0 hδ1 ht1) (by positivity)).trans_eq
      (by rw [show (cumLen δ t : ℝ) = N from rfl, ← hrpow_eq]; field_simp)
  rw [Real.dist_eq, hint_sub, show s / 2 - _ - s / 2 =
    -((2 * s / N ^ 2) * ∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) ^ 2) by ring,
    abs_neg, abs_of_nonneg (by positivity)]
  exact hbound.trans_lt (hrad_lt.trans_le (min_le_right _ _))

private lemma map_eval_triple {u v w : ℕ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    seqCircleMeasure.map (fun ω : ℕ → UnitAddCircle ↦ (ω u, (ω v, ω w))) =
      (volume : Measure UnitAddCircle).prod ((volume : Measure UnitAddCircle).prod volume) := by
  have := isProbabilityMeasure_volume_unitAddCircle; have := isProbabilityMeasure_seqCircleMeasure
  have hind : IndepFun (fun ω : ℕ → UnitAddCircle ↦ ω u)
      (fun ω : ℕ → UnitAddCircle ↦ (ω v, ω w)) seqCircleMeasure :=
    (iIndepFun_seqCircleMeasure.indepFun_prodMk (fun _ ↦ measurable_pi_apply _)
      v w u huv.symm huw.symm).symm
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply u).aemeasurable
    ((measurable_pi_apply v).prodMk (measurable_pi_apply w)).aemeasurable,
    show seqCircleMeasure.map (fun ω : ℕ → UnitAddCircle ↦ ω u) = volume by
      simpa [seqCircleMeasure] using
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (volume : Measure UnitAddCircle)) u,
    show seqCircleMeasure.map (fun ω : ℕ → UnitAddCircle ↦ (ω v, ω w)) =
        (volume : Measure UnitAddCircle).prod volume by
      simpa [seqCircleMeasure] using
        Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ (volume : Measure UnitAddCircle)) hvw]

private lemma integral_ballInd_mul_ballInd_triple {θ₁ θ₂ : UnitAddCircle} {r : ℝ}
    {u v w : ℕ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∫ ω, ballInd θ₁ r (ω u - ω v) * ballInd θ₂ r (ω v - ω w) ∂seqCircleMeasure =
      volume.real (Metric.closedBall θ₁ r) * volume.real (Metric.closedBall θ₂ r) := by
  have := isProbabilityMeasure_volume_unitAddCircle
  let F : UnitAddCircle × (UnitAddCircle × UnitAddCircle) → ℝ :=
    fun p ↦ ballInd θ₁ r (p.1 - p.2.1) * ballInd θ₂ r (p.2.1 - p.2.2)
  have hm_F : Measurable F :=
    ((measurable_ballInd θ₁ r).comp (measurable_fst.sub (measurable_fst.comp measurable_snd))).mul
      ((measurable_ballInd θ₂ r).comp ((measurable_fst.comp measurable_snd).sub
        (measurable_snd.comp measurable_snd)))
  have hm_eval : Measurable (fun ω : ℕ → UnitAddCircle ↦ (ω u, (ω v, ω w))) :=
    (measurable_pi_apply u).prodMk ((measurable_pi_apply v).prodMk (measurable_pi_apply w))
  have hint_F : Integrable F ((volume : Measure UnitAddCircle).prod
      ((volume : Measure UnitAddCircle).prod volume)) :=
    Integrable.of_bound hm_F.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (ballInd_nonneg _ _ _) (ballInd_nonneg _ _ _))]
      exact (mul_le_of_le_one_left (ballInd_nonneg _ _ _) (ballInd_le_one _ _ _)).trans
        (ballInd_le_one _ _ _))
  calc ∫ ω, ballInd θ₁ r (ω u - ω v) * ballInd θ₂ r (ω v - ω w) ∂seqCircleMeasure
      = ∫ p, F p ∂(seqCircleMeasure.map fun ω ↦ (ω u, (ω v, ω w))) :=
          (integral_map hm_eval.aemeasurable hm_F.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂(volume.prod (volume.prod volume)) := by rw [map_eval_triple huv huw hvw]
    _ = ∫ q : UnitAddCircle × UnitAddCircle, (∫ a : UnitAddCircle, F (a, q) ∂volume)
          ∂(volume.prod volume) := integral_prod_symm F hint_F
    _ = ∫ q : UnitAddCircle × UnitAddCircle,
          volume.real (Metric.closedBall θ₁ r) * ballInd θ₂ r (q.1 - q.2)
          ∂(volume.prod volume) := integral_congr_ae (ae_of_all _ fun q ↦ by
            dsimp only; simp only [F]
            rw [integral_mul_const, integral_sub_right_eq_self (ballInd θ₁ r) q.1,
              integral_ballInd])
    _ = volume.real (Metric.closedBall θ₁ r) * volume.real (Metric.closedBall θ₂ r) := by
          rw [integral_const_mul, integral_ballInd_prod_volume]

private lemma covariance_ballInd_diff_eq_zero {θ : UnitAddCircle} {r : ℝ}
    {b c b' c' : ℕ} (hbc : b ≠ c) (hbc' : b' ≠ c')
    (hne1 : (b, c) ≠ (b', c')) (hne2 : (b, c) ≠ (c', b')) :
    cov[fun ω : ℕ → UnitAddCircle ↦ ballInd θ r (ω b - ω c),
        fun ω : ℕ → UnitAddCircle ↦ ballInd θ r (ω b' - ω c'); seqCircleMeasure] = 0 := by
  have := isProbabilityMeasure_seqCircleMeasure
  have hm1 := memLp_ballInd_diff θ r b c; have hm2 := memLp_ballInd_diff θ r b' c'
  by_cases hdisj : Disjoint ({b, c} : Finset ℕ) {b', c'}
  · have hd : ∀ x ∈ ({b, c} : Finset ℕ), ∀ y ∈ ({b', c'} : Finset ℕ), x ≠ y :=
      fun x hx y hy h ↦ Finset.disjoint_left.mp hdisj hx (h ▸ hy)
    exact ((iIndepFun_seqCircleMeasure.indepFun_prodMk_prodMk (fun _ ↦ measurable_pi_apply _)
      b c b' c' (hd _ (by simp) _ (by simp)) (hd _ (by simp) _ (by simp))
      (hd _ (by simp) _ (by simp)) (hd _ (by simp) _ (by simp))).comp
      ((measurable_ballInd θ r).comp (measurable_fst.sub measurable_snd))
      ((measurable_ballInd θ r).comp (measurable_fst.sub measurable_snd))).covariance_eq_zero
      hm1 hm2
  · rw [covariance_eq_sub hm1 hm2, integral_ballInd_diff hbc, integral_ballInd_diff hbc']
    have hflip (u v : ℕ) (ω : ℕ → UnitAddCircle) :
        ballInd θ r (ω u - ω v) = ballInd (-θ) r (ω v - ω u) := by rw [← ballInd_neg, neg_sub]
    suffices ∫ ω, ballInd θ r (ω b - ω c) * ballInd θ r (ω b' - ω c') ∂seqCircleMeasure =
        volume.real (Metric.closedBall θ r) * volume.real (Metric.closedBall θ r) by
      dsimp only [Pi.mul_apply]; rw [this, sub_self]
    by_cases hb_mem : b = b' ∨ b = c'
    · have hc_mem : c ≠ b' ∧ c ≠ c' := by
        rcases hb_mem with rfl | rfl
        · exact ⟨hbc.symm, fun h ↦ hne1 (by simp [h])⟩
        · exact ⟨fun h ↦ hne2 (by simp [h]), hbc.symm⟩
      rcases hb_mem with rfl | rfl
      · simp_rw [hflip b c]; rw [integral_ballInd_mul_ballInd_triple hc_mem.1 hc_mem.2 hbc',
          volumeReal_closedBall_neg]
      · simp_rw [hflip b c, hflip b' b]
        rw [integral_ballInd_mul_ballInd_triple hc_mem.2 hc_mem.1 hbc'.symm,
          volumeReal_closedBall_neg]
    · push Not at hb_mem
      have hc_mem : c = b' ∨ c = c' := by
        rw [Finset.not_disjoint_iff] at hdisj; rcases hdisj with ⟨k, hk1, hk2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
        rcases hk1 with rfl | rfl <;> [exact False.elim (by tauto); exact hk2]
      rcases hc_mem with rfl | rfl
      · exact integral_ballInd_mul_ballInd_triple hb_mem.1 hb_mem.2 hbc'
      · simp_rw [hflip b' c]; rw [integral_ballInd_mul_ballInd_triple hb_mem.2 hb_mem.1 hbc'.symm,
          volumeReal_closedBall_neg]

private lemma covariance_ballInd_diff_le {θ : UnitAddCircle} {r : ℝ} (hr : 0 ≤ r)
    {b c b' c' : ℕ} (hbc : b ≠ c) (hbc' : b' ≠ c') :
    cov[fun ω : ℕ → UnitAddCircle ↦ ballInd θ r (ω b - ω c),
        fun ω : ℕ → UnitAddCircle ↦ ballInd θ r (ω b' - ω c'); seqCircleMeasure] ≤ 2 * r := by
  have := isProbabilityMeasure_seqCircleMeasure
  have hm1 := memLp_ballInd_diff θ r b c; have hm2 := memLp_ballInd_diff θ r b' c'
  rw [covariance_eq_sub hm1 hm2, integral_ballInd_diff hbc, integral_ballInd_diff hbc']
  have hle_int : ∫ ω, ballInd θ r (ω b - ω c) * ballInd θ r (ω b' - ω c') ∂seqCircleMeasure ≤
      ∫ ω, ballInd θ r (ω b - ω c) ∂seqCircleMeasure :=
    integral_mono (hm1.integrable_mul hm2) (hm1.integrable (by norm_num)) fun ω ↦
      mul_le_of_le_one_right (ballInd_nonneg _ _ _) (ballInd_le_one _ _ _)
  calc ∫ ω, ballInd θ r (ω b - ω c) * ballInd θ r (ω b' - ω c') ∂seqCircleMeasure -
        volume.real (Metric.closedBall θ r) * volume.real (Metric.closedBall θ r)
      ≤ ∫ ω, ballInd θ r (ω b - ω c) ∂seqCircleMeasure - 0 :=
        sub_le_sub hle_int (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = volume.real (Metric.closedBall θ r) := by rw [sub_zero, integral_ballInd_diff hbc]
    _ ≤ 2 * r := (volumeReal_closedBall_unitAddCircle θ hr).symm ▸ min_le_right _ _

private lemma variance_offBlockPairCorr_le {δ s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs : 0 < s)
    (θ : UnitAddCircle) {t : ℕ} (ht : 1 ≤ t) :
    variance (fun ω ↦ offBlockPairCorr ω θ s δ t) seqCircleMeasure ≤
      4 * s / (cumLen δ t : ℝ) ^ δ := by
  have := isProbabilityMeasure_seqCircleMeasure
  let r : ℝ := s / (cumLen δ t : ℝ) ^ δ; have hr : 0 ≤ r := by positivity
  let C : ℝ := ((cumLen δ t : ℝ) ^ ((2 : ℝ) - δ))⁻¹; let S := (Finset.range t).offDiag
  let a : ℕ × ℕ → ℝ := fun p ↦ (blockHalfSize δ p.1 : ℝ) * (blockHalfSize δ p.2 : ℝ)
  let Z : ℕ × ℕ → (ℕ → UnitAddCircle) → ℝ := fun p ω ↦ ballInd θ r (ω p.1 - ω p.2)
  have hm_term : ∀ p ∈ S, MemLp (fun ω ↦ a p * Z p ω) 2 seqCircleMeasure := fun p _ ↦
    (memLp_ballInd_diff θ r p.1 p.2).const_mul (a p)
  have hm_sum : MemLp (fun ω ↦ ∑ p ∈ S, a p * Z p ω) 2 seqCircleMeasure := by
    convert memLp_finsetSum' S hm_term; simp [Finset.sum_apply]
  have hvar_eq : variance (fun ω ↦ offBlockPairCorr ω θ s δ t) seqCircleMeasure =
      C ^ 2 * ∑ p ∈ S, ∑ q ∈ S, a p * a q * cov[Z p, Z q; seqCircleMeasure] := by
    have hW : (fun ω : ℕ → UnitAddCircle ↦ offBlockPairCorr ω θ s δ t) =
        fun ω ↦ C * ∑ p ∈ S, a p * Z p ω := by ext ω; simp [offBlockPairCorr, C, S, a, Z, r]
    rw [hW, ← covariance_self (hm_sum.const_mul C).aemeasurable, covariance_const_mul_left,
      covariance_const_mul_right, covariance_fun_sum_fun_sum' hm_term hm_term, ← mul_assoc, ← sq]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]; ring
  have hinner_le : ∀ p ∈ S, ∑ q ∈ S, a p * a q * cov[Z p, Z q; seqCircleMeasure] ≤
      4 * r * (a p) ^ 2 := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hp_swap : p.swap ∈ S := by
      simp only [S, Finset.mem_offDiag] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
    have hne_swap : p ≠ p.swap := fun h ↦ hp_ne (by simpa using congr_arg Prod.fst h)
    have hsum_two : ∑ q ∈ S, a p * a q * cov[Z p, Z q; seqCircleMeasure] =
        a p * a p * cov[Z p, Z p; seqCircleMeasure] +
          a p * a p.swap * cov[Z p, Z p.swap; seqCircleMeasure] := by
      rw [← Finset.add_sum_erase S _ hp,
        ← Finset.add_sum_erase (S.erase p) _ (Finset.mem_erase.mpr ⟨hne_swap.symm, hp_swap⟩)]
      have hrest :
          ∑ q ∈ (S.erase p).erase p.swap, a p * a q * cov[Z p, Z q; seqCircleMeasure] = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by
          have h1 := Finset.mem_erase.mp hq; have h2 := Finset.mem_erase.mp h1.2
          rw [covariance_ballInd_diff_eq_zero hp_ne (Finset.mem_offDiag.mp h2.2).2.2
            (fun h ↦ h2.1 (Prod.ext (congr_arg Prod.fst h) (congr_arg Prod.snd h)).symm)
            (fun h ↦ h1.1 (Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)).symm), mul_zero]
      rw [hrest, add_zero]
    have ha_sq : 0 ≤ a p * a p := mul_self_nonneg _
    calc ∑ q ∈ S, a p * a q * cov[Z p, Z q; seqCircleMeasure]
        = a p * a p * cov[Z p, Z p; seqCircleMeasure] +
            a p * a p * cov[Z p, Z p.swap; seqCircleMeasure] := by
              rw [hsum_two, show a p.swap = a p by simp [a, mul_comm]]
      _ ≤ a p * a p * (2 * r) + a p * a p * (2 * r) := by
          gcongr
          · exact covariance_ballInd_diff_le (θ := θ) hr hp_ne hp_ne
          · exact covariance_ballInd_diff_le (θ := θ) hr hp_ne hp_ne.symm
      _ = 4 * r * (a p) ^ 2 := by ring
  have hsum_a2 : ∑ p ∈ S, (a p) ^ 2 ≤ ((cumLen δ t : ℝ) ^ ((2 : ℝ) - δ)) ^ 2 := by
    calc ∑ p ∈ S, (a p) ^ 2 ≤ ∑ p ∈ Finset.range t ×ˢ Finset.range t, (a p) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_product.mpr
            ⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩) fun _ _ _ ↦ sq_nonneg _
      _ = (∑ b ∈ Finset.range t, (blockHalfSize δ b : ℝ) ^ 2) ^ 2 := by
          rw [Finset.sum_product, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by simp [a]; ring
      _ ≤ ((cumLen δ t : ℝ) ^ ((2 : ℝ) - δ)) ^ 2 := by
          gcongr; exact sum_blockHalfSize_sq_le hδ0 hδ1 ht
  have hC_cancel : C ^ 2 * ((cumLen δ t : ℝ) ^ ((2 : ℝ) - δ)) ^ 2 = 1 := by
    have hN_pos : 0 < (cumLen δ t : ℝ) :=
      Nat.cast_pos.mpr (by have := two_mul_le_cumLen δ t; omega)
    have hne : (cumLen δ t : ℝ) ^ ((2 : ℝ) - δ) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
    simp only [C]; field_simp
  calc variance (fun ω ↦ offBlockPairCorr ω θ s δ t) seqCircleMeasure
      ≤ C ^ 2 * ∑ p ∈ S, 4 * r * (a p) ^ 2 :=
        hvar_eq ▸ mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_le) (sq_nonneg _)
    _ ≤ C ^ 2 * (4 * r * ((cumLen δ t : ℝ) ^ ((2 : ℝ) - δ)) ^ 2) := by
        rw [← Finset.mul_sum]; gcongr
    _ = 4 * s / (cumLen δ t : ℝ) ^ δ := by
        rw [mul_left_comm, hC_cancel, mul_one]; simp only [r]; ring

private lemma variance_offBlockPairCorr_le_div {δ s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs : 0 < s) (θ : UnitAddCircle) {t : ℕ} (ht : 1 ≤ t) :
    variance (fun ω ↦ offBlockPairCorr ω θ s δ t) seqCircleMeasure ≤
      4 * s * subBlockCountConst δ / (t : ℝ) := by
  have hsub := subBlockCount_le_cumLen_rpow hδ0 hδ1 ht
  have hNd_pos : 0 < (cumLen δ t : ℝ) ^ δ := Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr (by have := two_mul_le_cumLen δ t; omega)) _
  have hinv_le : ((cumLen δ t : ℝ) ^ δ)⁻¹ ≤ subBlockCountConst δ / (t : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hNd_pos (Nat.cast_pos.mpr ht)]; linarith
  calc variance (fun ω ↦ offBlockPairCorr ω θ s δ t) seqCircleMeasure
      ≤ 4 * s * ((cumLen δ t : ℝ) ^ δ)⁻¹ := by
        simpa [div_eq_mul_inv] using variance_offBlockPairCorr_le hδ0 hδ1 hs θ ht
    _ ≤ 4 * s * (subBlockCountConst δ / (t : ℝ)) := by gcongr
    _ = 4 * s * subBlockCountConst δ / (t : ℝ) := by ring

/-! ### Subsequence Ratio, Borel–Cantelli, and Theorem 1.3 -/

/-- Ratio convergence $N_{(m+2)^2} / N_{(m+1)^2} \to 1$ along the squared sub-block
subsequence. -/
theorem cumLen_sq_ratio_tendsto {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun m : ℕ ↦ (cumLen δ ((m + 2) ^ 2) : ℝ) / (cumLen δ ((m + 1) ^ 2) : ℝ))
      atTop (nhds 1) := by
  have h2m_zero : Tendsto (fun m : ℕ ↦ 8 * subBlockCountConst δ / ((m : ℝ) + 2))
      atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hupper_zero : Tendsto
      (fun m : ℕ ↦ 4 * subBlockCountConst δ * (2 * (m : ℝ) + 3) / ((m : ℝ) + 2) ^ 2)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2m_zero
      (fun m ↦ by have := subBlockCountConst_pos hδ0 hδ1; positivity) (fun m ↦ ?_)
    have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
    calc 4 * subBlockCountConst δ * (2 * (m : ℝ) + 3) / ((m : ℝ) + 2) ^ 2
        ≤ 4 * subBlockCountConst δ * (2 * ((m : ℝ) + 2)) / ((m : ℝ) + 2) ^ 2 := by
          have := subBlockCountConst_pos hδ0 hδ1; gcongr; linarith
      _ = 8 * subBlockCountConst δ / ((m : ℝ) + 2) := by field_simp; ring
  have hsub_zero : Tendsto
      (fun m : ℕ ↦ 1 - (cumLen δ ((m + 1) ^ 2) : ℝ) / (cumLen δ ((m + 2) ^ 2) : ℝ))
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_zero
      (fun m ↦ ?_) (fun m ↦ ?_)
    · have hN_le : (cumLen δ ((m + 1) ^ 2) : ℝ) ≤ (cumLen δ ((m + 2) ^ 2) : ℝ) :=
        Nat.cast_le.mpr ((strictMono_cumLen δ).monotone (Nat.pow_le_pow_left (by omega) 2))
      have hN2_pos : 0 < (cumLen δ ((m + 2) ^ 2) : ℝ) := Nat.cast_pos.mpr (by
        have := two_mul_le_cumLen δ ((m + 2) ^ 2)
        have := Nat.one_le_pow 2 (m + 2) (by omega); omega)
      rw [sub_nonneg]; exact (div_le_one hN2_pos).mpr hN_le
    · let t₁ := (m + 1) ^ 2; let t₂ := (m + 2) ^ 2
      have ht12 : t₁ ≤ t₂ := Nat.pow_le_pow_left (by omega) 2
      have ht2_ge : 1 ≤ t₂ := Nat.one_le_pow _ _ (by omega)
      have hN2_pos : 0 < (cumLen δ t₂ : ℝ) :=
        Nat.cast_pos.mpr (by have := two_mul_le_cumLen δ t₂; omega)
      have hdiff_R : (cumLen δ t₂ : ℝ) - (cumLen δ t₁ : ℝ) =
          ∑ b ∈ Finset.Ico t₁ t₂, 2 * (blockHalfSize δ b : ℝ) := by
        have hadd := cumLen_eq_add_sum_Ico δ ht12
        rw [← Nat.cast_sub ((strictMono_cumLen δ).monotone ht12),
          show cumLen δ t₂ - cumLen δ t₁ = ∑ b ∈ Finset.Ico t₁ t₂, 2 * blockHalfSize δ b by omega,
          Nat.cast_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by push_cast; rfl
      have hcard : (Finset.Ico t₁ t₂).card = 2 * m + 3 := by
        have hsq : t₂ = t₁ + (2 * m + 3) := by simp only [t₁, t₂]; ring
        rw [Nat.card_Ico, hsq, add_tsub_cancel_left]
      have hdiff_le : (cumLen δ t₂ : ℝ) - (cumLen δ t₁ : ℝ) ≤
          4 * (2 * (m : ℝ) + 3) * (cumLen δ t₂ : ℝ) ^ (1 - δ) := by
        rw [hdiff_R]
        calc ∑ b ∈ Finset.Ico t₁ t₂, 2 * (blockHalfSize δ b : ℝ)
            ≤ ∑ _b ∈ Finset.Ico t₁ t₂, 4 * (cumLen δ t₂ : ℝ) ^ (1 - δ) :=
              Finset.sum_le_sum fun b hb ↦ by
                linarith [blockHalfSize_le_cumLen hδ0 hδ1 ht2_ge (Finset.mem_Ico.mp hb).2]
          _ = 4 * (2 * (m : ℝ) + 3) * (cumLen δ t₂ : ℝ) ^ (1 - δ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]; push_cast; ring
      have hNd_pos : 0 < (cumLen δ t₂ : ℝ) ^ δ := Real.rpow_pos_of_pos hN2_pos _
      have hinv_le : ((cumLen δ t₂ : ℝ) ^ δ)⁻¹ ≤ subBlockCountConst δ / ((m : ℝ) + 2) ^ 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ hNd_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 2) ^ 2)]
        linarith [show ((m : ℝ) + 2) ^ 2 ≤ subBlockCountConst δ * (cumLen δ t₂ : ℝ) ^ δ by
          simpa [t₂] using subBlockCount_le_cumLen_rpow hδ0 hδ1 ht2_ge]
      calc 1 - (cumLen δ t₁ : ℝ) / (cumLen δ t₂ : ℝ)
          = ((cumLen δ t₂ : ℝ) - (cumLen δ t₁ : ℝ)) / (cumLen δ t₂ : ℝ) := by
            field_simp [hN2_pos.ne']
        _ ≤ (4 * (2 * (m : ℝ) + 3) * (cumLen δ t₂ : ℝ) ^ (1 - δ)) / (cumLen δ t₂ : ℝ) :=
            div_le_div_of_nonneg_right hdiff_le hN2_pos.le
        _ = 4 * (2 * (m : ℝ) + 3) * ((cumLen δ t₂ : ℝ) ^ δ)⁻¹ := by
            field_simp [hN2_pos.ne', hNd_pos.ne']
            rw [← Real.rpow_add hN2_pos, sub_add_cancel, Real.rpow_one]
        _ ≤ 4 * (2 * (m : ℝ) + 3) * (subBlockCountConst δ / ((m : ℝ) + 2) ^ 2) := by gcongr
        _ = 4 * subBlockCountConst δ * (2 * (m : ℝ) + 3) / ((m : ℝ) + 2) ^ 2 := by ring
  have hinv_tendsto : Tendsto
      (fun m : ℕ ↦ (cumLen δ ((m + 1) ^ 2) : ℝ) / (cumLen δ ((m + 2) ^ 2) : ℝ)) atTop (nhds 1) := by
    rw [show (fun m : ℕ ↦ (cumLen δ ((m + 1) ^ 2) : ℝ) / (cumLen δ ((m + 2) ^ 2) : ℝ)) =
        fun m ↦ 1 - (1 - (cumLen δ ((m + 1) ^ 2) : ℝ) / (cumLen δ ((m + 2) ^ 2) : ℝ)) by
      ext m; ring]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub_zero
  simpa [inv_div] using hinv_tendsto.inv₀ one_ne_zero

private lemma ae_tendsto_offBlockPairCorr_sq {δ s : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hs : 0 < s) (θ : UnitAddCircle) :
    ∀ᵐ ω ∂seqCircleMeasure,
      Tendsto (fun m : ℕ ↦ offBlockPairCorr ω θ s δ ((m + 1) ^ 2)) atTop (nhds (s / 2)) := by
  have := isProbabilityMeasure_seqCircleMeasure
  let W : ℕ → (ℕ → UnitAddCircle) → ℝ := fun m ω ↦ offBlockPairCorr ω θ s δ ((m + 1) ^ 2)
  have hmean : Tendsto (fun m : ℕ ↦ seqCircleMeasure[W m]) atTop (nhds (s / 2)) :=
    (tendsto_integral_offBlockPairCorr hδ0 hδ1 hs θ).comp
      (tendsto_atTop_mono (fun m ↦ by nlinarith : ∀ m : ℕ, m ≤ (m + 1) ^ 2) tendsto_id)
  have hsumm_inv : Summable (fun m : ℕ ↦ (((m : ℝ) + 1) ^ 2)⁻¹) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))
  have hae_k : ∀ k : ℕ, ∀ᵐ ω ∂seqCircleMeasure,
      ∀ᶠ m in atTop, |W m ω - seqCircleMeasure[W m]| < ((k : ℝ) + 1)⁻¹ := by
    intro k
    let E : ℕ → Set (ℕ → UnitAddCircle) :=
      fun m ↦ {ω | ((k : ℝ) + 1)⁻¹ ≤ |W m ω - seqCircleMeasure[W m]|}
    have hE_le : ∀ m : ℕ, seqCircleMeasure.real (E m) ≤
        ((k : ℝ) + 1) ^ 2 * (4 * s * subBlockCountConst δ) * (((m : ℝ) + 1) ^ 2)⁻¹ := by
      intro m
      have hcheb := meas_ge_le_variance_div_sq (memLp_offBlockPairCorr θ s δ ((m + 1) ^ 2))
        (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)
      have hvar := variance_offBlockPairCorr_le_div hδ0 hδ1 hs θ (t := (m + 1) ^ 2)
        (Nat.one_le_pow 2 (m + 1) (by omega))
      rw [show (((m + 1) ^ 2 : ℕ) : ℝ) = ((m : ℝ) + 1) ^ 2 by push_cast; ring] at hvar
      calc seqCircleMeasure.real (E m)
          ≤ ((k : ℝ) + 1) ^ 2 * variance (W m) seqCircleMeasure := by
            rw [measureReal_def]
            exact (ENNReal.toReal_le_of_le_ofReal
              (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb).trans_eq
              (by rw [inv_pow, div_inv_eq_mul, mul_comm])
        _ ≤ ((k : ℝ) + 1) ^ 2 * (4 * s * subBlockCountConst δ / ((m : ℝ) + 1) ^ 2) := by gcongr
        _ = ((k : ℝ) + 1) ^ 2 * (4 * s * subBlockCountConst δ) * (((m : ℝ) + 1) ^ 2)⁻¹ := by
            rw [div_eq_mul_inv]; ring
    have hlim0 := ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal
      (Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) hE_le (hsumm_inv.mul_left _))
    rw [ae_iff]; refine measure_mono_null (fun ω hω ↦ ?_) hlim0
    rw [mem_limsup_iff_frequently_mem]; by_contra hnot
    exact hω ((not_frequently.mp hnot).mono fun m hm ↦ by simpa [E] using hm)
  filter_upwards [ae_all_iff.mpr hae_k] with ω hω
  have hzero : Tendsto (fun m : ℕ ↦ W m ω - seqCircleMeasure[W m]) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨M, hM⟩ := eventually_atTop.mp (hω k)
    exact ⟨M, fun m hm ↦ by
      rw [Real.dist_eq, sub_zero]; exact (hM m hm).trans (by simpa [one_div] using hk)⟩
  rw [show (fun m : ℕ ↦ W m ω) = fun m ↦ (W m ω - seqCircleMeasure[W m]) + seqCircleMeasure[W m]
      by ext m; ring]
  simpa using hzero.add hmean

/-- **Step 2**: Almost every sequence `ω` with respect to the product Haar measure on
`UnitAddCircle` makes `blockSeq δ γ₂ ω` satisfy weak $\gamma_1$-PPC with parameter $\delta$,
provided $\gamma_1, \gamma_1 - \gamma_2, \gamma_1 + \gamma_2 \ne 0$. -/
theorem ae_circleHasWeakInhomPPC_blockSeq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {γ₁ γ₂ : UnitAddCircle} (hγ₁ : γ₁ ≠ 0) (hsub : γ₁ - γ₂ ≠ 0) (hadd : γ₁ + γ₂ ≠ 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ (volume : Measure UnitAddCircle)),
      CircleHasWeakInhomPPC (blockSeq δ γ₂ ω) γ₁ δ := by
  have := isProbabilityMeasure_seqCircleMeasure
  let M : ℕ → ℕ := fun m ↦ cumLen δ ((m + 1) ^ 2)
  have hM_mono : Monotone M := fun m₁ m₂ hm ↦
    (strictMono_cumLen δ).monotone (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) 2)
  have hM_top : Tendsto M atTop atTop := tendsto_atTop_mono
    (fun m ↦ by have := two_mul_le_cumLen δ ((m + 1) ^ 2); nlinarith : ∀ m : ℕ, m ≤ M m) tendsto_id
  have hM_ratio : Tendsto (fun m : ℕ ↦ (M (m + 1) : ℝ) / (M m : ℝ)) atTop (nhds 1) := by
    simpa only [M, Nat.add_assoc] using cumLen_sq_ratio_tendsto hδ0 hδ1
  have hr0_pos : 0 < min ‖γ₁‖ (min ‖γ₁ - γ₂‖ ‖γ₁ + γ₂‖) :=
    lt_min (norm_pos_iff.mpr hγ₁) (lt_min (norm_pos_iff.mpr hsub) (norm_pos_iff.mpr hadd))
  have hae_rat : ∀ q : ℚ, ∀ᵐ ω ∂seqCircleMeasure, 0 < q →
      Tendsto (fun m : ℕ ↦ circleWeakPairCorrFn (blockSeq δ γ₂ ω) γ₁ (q : ℝ) δ (M m))
        atTop (nhds (2 * (q : ℝ))) := by
    intro q; by_cases hq : 0 < q
    · have hqR : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
      have hrad_zero : Tendsto (fun m : ℕ ↦ (q : ℝ) / (M m : ℝ) ^ δ) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
          ((tendsto_rpow_atTop hδ0).comp (tendsto_natCast_atTop_atTop.comp hM_top)))
      filter_upwards [ae_tendsto_offBlockPairCorr_sq hδ0 hδ1 hqR γ₁,
        ae_tendsto_offBlockPairCorr_sq hδ0 hδ1 hqR (γ₁ - γ₂),
        ae_tendsto_offBlockPairCorr_sq hδ0 hδ1 hqR (γ₁ + γ₂)] with ω hw1 hw2 hw3 _
      have hlim := ((hw1.const_mul 2).add hw2).add hw3
      rw [show 2 * ((q : ℝ) / 2) + (q : ℝ) / 2 + (q : ℝ) / 2 = 2 * (q : ℝ) by ring] at hlim
      exact hlim.congr' ((hrad_zero.eventually (eventually_lt_nhds hr0_pos)).mono
        fun m hm ↦ (circleWeakPairCorrFn_blockSeq_eq (x := ω) hm).symm)
    · exact ae_of_all _ fun _ hq' ↦ False.elim (hq hq')
  change ∀ᵐ ω ∂seqCircleMeasure, CircleHasWeakInhomPPC (blockSeq δ γ₂ ω) γ₁ δ
  filter_upwards [ae_all_iff.mpr hae_rat] with ω hω
  exact tendsto_circleWeakPairCorrFn_of_subseq hδ0 hδ1 (by norm_num : (0 : ℝ) ≤ 2)
    hM_mono hM_top hM_ratio hω

private lemma unitAddCircle_coe_ne_zero {x : ℝ} (hx0 : x ≠ 0) (hx_lt : |x| < 1) :
    (x : UnitAddCircle) ≠ 0 := by
  intro heq; rw [QuotientAddGroup.eq_zero_iff] at heq
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp heq; rw [zsmul_eq_mul, mul_one] at hn
  have hzero : n = 0 := by
    have h1 : (-1 : ℤ) < n := by exact_mod_cast (abs_lt.mp (hn ▸ hx_lt)).1
    have h2 : n < (1 : ℤ) := by exact_mod_cast (abs_lt.mp (hn ▸ hx_lt)).2
    omega
  rw [hzero, Int.cast_zero] at hn; exact hx0 hn.symm

/-- **Theorem 1.3** (`\label{thm3}`): For every $0 < \delta < 1$ and any distinct shifts
$\gamma_1, \gamma_2 \in (0, 1/2]$, there exists a sequence $y : \mathbb{N} \to \mathbb{R}$
having weak inhomogeneous $\gamma_1$-PPC with exponent $\delta$ while failing weak inhomogeneous
$\gamma_2$-PPC with exponent $\delta$. -/
theorem exists_hasWeakInhomPPC_and_not_hasWeakInhomPPC
    {γ₁ γ₂ δ : ℝ} (hγ₁0 : 0 < γ₁) (hγ₁1 : γ₁ ≤ 1 / 2)
    (hγ₂0 : 0 < γ₂) (hγ₂1 : γ₂ ≤ 1 / 2) (hne : γ₁ ≠ γ₂)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ y : ℕ → ℝ, HasWeakInhomPPC y γ₁ δ ∧ ¬ HasWeakInhomPPC y γ₂ δ := by
  have : IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure UnitAddCircle)) :=
    isProbabilityMeasure_seqCircleMeasure
  have hγ₁ : (γ₁ : UnitAddCircle) ≠ 0 :=
    unitAddCircle_coe_ne_zero hγ₁0.ne' (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hsub : (γ₁ : UnitAddCircle) - (γ₂ : UnitAddCircle) ≠ 0 := by
    change ((γ₁ - γ₂ : ℝ) : UnitAddCircle) ≠ 0
    exact unitAddCircle_coe_ne_zero (sub_ne_zero.mpr hne) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hadd : (γ₁ : UnitAddCircle) + (γ₂ : UnitAddCircle) ≠ 0 := by
    change ((γ₁ + γ₂ : ℝ) : UnitAddCircle) ≠ 0
    have hlt1 : γ₁ + γ₂ < 1 := by by_contra hge; apply hne; linarith
    exact unitAddCircle_coe_ne_zero (by linarith) (abs_lt.mpr ⟨by linarith, hlt1⟩)
  obtain ⟨ω, hω⟩ := (ae_circleHasWeakInhomPPC_blockSeq hδ0 hδ1 hγ₁ hsub hadd).exists
  refine ⟨circleLiftSeq (blockSeq δ (γ₂ : UnitAddCircle) ω),
    (hasWeakInhomPPC_circleLiftSeq_iff _ γ₁ δ).mpr hω, ?_⟩
  rw [hasWeakInhomPPC_circleLiftSeq_iff]; exact not_circleHasWeakInhomPPC_blockSeq hδ0 hδ1 _ ω

end Papers.arxiv_2607_10773
