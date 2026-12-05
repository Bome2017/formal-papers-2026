module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Haomin Bai, Zechao Li,
   "Last-Iterate Convergence of Clipped SGD with Linear Decay", arXiv:2610.18555 (v1),
   https://arxiv.org/abs/2610.18555v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18555.ConcentrationLemmas
public import Papers.arxiv_2610_18555.OptimizationLemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# High-Probability Last-Iterate Convergence for Smooth Convex Objectives

Smooth unconstrained last-iterate convergence guarantees from Wei Jiang, Haomin Bai, and Zechao Li,
*Last-Iterate Convergence of Clipped SGD with Linear Decay* (`arXiv:2610.18555v1`), Sections 2
and 4 and Appendices B and D:

* **Corollary 1**: `corrupted_clipped_sgd_budget_convergence`,
  high-probability last-iterate convergence for adversarially corrupted clipped SGD under
  predictable conditional `p`-th moment budgets `∑_{k < T} ν_k ≤ S`.
* **Theorem 4**: `corrupted_clipped_sgd_convergence`, last-iterate
  convergence and `2 * R` localization under uniform central `p`-th moment `σ ^ p` and at most
  `q` causal replacements.
* **Theorem 1**: `clipped_sgd_convergence`, clean smooth unconstrained
  last-iterate convergence of clipped SGD (`clippedSgdIter`).

## Main declarations

* `Papers.arxiv_2610_18555.corrupted_clipped_sgd_budget_convergence`
* `Papers.arxiv_2610_18555.corrupted_clipped_sgd_convergence`
* `Papers.arxiv_2610_18555.clipped_sgd_convergence`

## Source correspondence

* Section 4, Appendix D.2: `corrupted_clipped_sgd_budget_convergence`.
* Section 4, Appendix D.1: `corrupted_clipped_sgd_convergence`.
* Section 2, Appendix B: `clipped_sgd_convergence`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2610_18555

section Helpers

private lemma ite_of_pos {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by split_ifs; rfl
private lemma ite_of_neg {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by split_ifs; rfl

private lemma two_lt_log_eight_div {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    2 < Real.log (8 / δ) := by
  have hexp : Real.exp 2 < 8 := by
    have := Real.exp_one_lt_d9; rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [(Real.exp_pos 1).le]
  exact (Real.lt_log_iff_exp_lt (div_pos (by norm_num) hδ0)).mpr
    (hexp.trans ((lt_div_iff₀ hδ0).mpr (by nlinarith)))

private lemma integrable_of_rpow {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] {ε : Ω → E} {p : ℝ}
    (hε_meas : StronglyMeasurable[m0] ε) (hp1 : 1 < p)
    (hεp_int : Integrable (fun ω ↦ ‖ε ω‖ ^ p) μ) : Integrable ε μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hmem : MemLp ε (ENNReal.ofReal p) μ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
    · rw [ENNReal.toReal_ofReal hp0.le]
      have hlint : ∫⁻ ω, ‖ε ω‖ₑ ^ p ∂μ = ∫⁻ ω, ‖‖ε ω‖ ^ p‖ₑ ∂μ := lintegral_congr fun ω ↦ by
        rw [← ofReal_norm, ← ofReal_norm,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      exact hlint ▸ hεp_int.2
    · exact hε_meas.aestronglyMeasurable
  exact (hmem.mono_exponent (by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le)).integrable le_rfl

private lemma budget_rpow_split {S Γ p : ℝ} (hS : 0 ≤ S) (hΓ : 0 < Γ) (hp : 0 < p) :
    (S / Γ) ^ (1 / p) * Γ = S ^ (1 / p) * Γ ^ ((p - 1) / p) := by
  rw [Real.div_rpow hS hΓ.le, div_mul_eq_mul_div, mul_div_assoc]; congr 1
  calc Γ / Γ ^ (1 / p) = Γ ^ (1 : ℝ) / Γ ^ (1 / p) := by rw [Real.rpow_one]
    _ = Γ ^ (1 - 1 / p) := (Real.rpow_sub hΓ 1 (1 / p)).symm
    _ = Γ ^ ((p - 1) / p) := by congr 1; field_simp [hp.ne']

private lemma sigma_rpow_split {σ Γ p : ℝ} {T : ℕ}
    (hσ : 0 ≤ σ) (hp : 0 < p) (hΓ : 0 ≤ Γ) (hT : 1 ≤ T) :
    (σ ^ p * (T : ℝ)) ^ (1 / p) * Γ ^ ((p - 1) / p) / (T : ℝ) =
      σ * (Γ / (T : ℝ)) ^ ((p - 1) / p) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hsig : (σ ^ p * (T : ℝ)) ^ (1 / p) = σ * (T : ℝ) ^ (1 / p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hσ p) hT_pos.le, ← Real.rpow_mul hσ,
      mul_one_div_cancel hp.ne', Real.rpow_one]
  have hT_rpow : (T : ℝ) ^ (1 / p) / (T : ℝ) = ((T : ℝ) ^ ((p - 1) / p))⁻¹ := by
    conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_sub hT_pos, ← Real.rpow_neg hT_pos.le]; congr 1; field_simp [hp.ne']; ring
  rw [hsig, Real.div_rpow hΓ hT_pos.le, div_eq_mul_inv]
  calc σ * (T : ℝ) ^ (1 / p) * Γ ^ ((p - 1) / p) / (T : ℝ)
      = σ * Γ ^ ((p - 1) / p) * ((T : ℝ) ^ (1 / p) / (T : ℝ)) := by ring
    _ = σ * (Γ ^ ((p - 1) / p) * ((T : ℝ) ^ ((p - 1) / p))⁻¹) := by rw [hT_rpow]; ring

private lemma ncard_lt_le_exists_finset {E' : Type*} {T q : ℕ} {gTilde g : ℕ → E'}
    (hnc : {k : ℕ | k < T ∧ gTilde k ≠ g k}.ncard ≤ q) :
    ∃ I : Finset ℕ, I.card ≤ q ∧ ∀ k < T, k ∉ I → gTilde k = g k := by
  classical
  refine ⟨(Finset.range T).filter (fun k ↦ gTilde k ≠ g k), ?_, fun k hk hnot ↦ ?_⟩
  · have hcoe : (((Finset.range T).filter (fun k ↦ gTilde k ≠ g k) : Finset ℕ) : Set ℕ) =
        {k : ℕ | k < T ∧ gTilde k ≠ g k} := by ext k; simp [Finset.mem_range]
    simpa only [← Set.ncard_coe_finset, hcoe] using hnc
  · by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hne⟩)

private lemma probReal_ge_of_compl_sub_four {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Target A B C N : Set Ω} {δ : ℝ} (hT : MeasurableSet Target)
    (hsub : Targetᶜ ⊆ A ∪ B ∪ C ∪ N) (hA : μ.real A ≤ δ / 3) (hB : μ.real B ≤ δ / 3)
    (hC : μ.real C ≤ δ / 3) (hN : μ N = 0) : 1 - δ ≤ μ.real Target := by
  have hN0 : μ.real N = 0 := by simp [measureReal_def, hN]
  have := measureReal_union_le (μ := μ) (A ∪ B ∪ C) N
  have := measureReal_union_le (μ := μ) (A ∪ B) C
  have := measureReal_union_le (μ := μ) A B; have := measureReal_mono (μ := μ) hsub
  have := probReal_compl_eq_one_sub (μ := μ) hT; linarith

end Helpers

section HilbertSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev pathGoodPrefix (x : ℕ → E) (P : ℕ → ℝ) (xStar : E) (R : ℝ) (T k : ℕ) : Prop :=
  ∀ j ≤ k, ‖x j - xStar‖ ≤ 2 * R ∧ P j ≤ 4 * R ^ 2 / (T : ℝ) ^ 2

private def stopPrefixEvent {Ω : Type*}
    (x : ℕ → Ω → E) (P : ℕ → Ω → ℝ) (xStar : E) (R : ℝ) (T k : ℕ) : Set Ω :=
  {ω | pathGoodPrefix (fun j ↦ x j ω) (fun j ↦ P j ω) xStar R T k}

private lemma corrupted_iter_norm_sub_le {x₁ xStar : E} {gTilde : ℕ → E} {η lam R : ℝ} {T : ℕ}
    (hη : 0 ≤ η) (hlam : 0 ≤ lam) (hx₁ : ‖x₁ - xStar‖ ≤ R) :
    ∀ k, ‖corruptedClippedSgdIter x₁ gTilde η lam T k - xStar‖ ≤ R + (k : ℝ) * η * lam := by
  intro k; induction k with
  | zero => simpa using hx₁
  | succ m ih =>
    have hst : 0 ≤ linearDecayStepSize η T m := by rw [linearDecayStepSize_def]; positivity
    have hrew : corruptedClippedSgdIter x₁ gTilde η lam T (m + 1) - xStar =
        (corruptedClippedSgdIter x₁ gTilde η lam T m - xStar) -
          linearDecayStepSize η T m • clip (gTilde m) lam := by
      rw [corruptedClippedSgdIter_succ]; abel
    rw [hrew]
    refine (norm_sub_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hst]
    exact (add_le_add ih (mul_le_mul (linearDecayStepSize_le hη T m) (norm_clip_le hlam)
      (norm_nonneg _) hη)).trans_eq (by push_cast; ring)

private lemma norm_coeffVec_le {step v : ℕ → ℝ} {z x : ℕ → E} {η R : ℝ} {T k : ℕ}
    (hk : k < T) (hη : 0 < η) (hR : 0 ≤ R) (hstep_pos : 0 < step k) (hv_pos : 0 < v k)
    (hsqrt : step k * Real.sqrt (v k) ≤ Real.sqrt 2 * η / (T : ℝ))
    (hP : potential v z x k ≤ 4 * R ^ 2 / (T : ℝ) ^ 2) :
    ‖coeffVec step v z x k‖ ≤ 4 * η * R / (T : ℝ) ^ 2 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.zero_lt_of_lt hk)
  have hP_eq : 2 * potential v z x k = v k * ‖z k - x k‖ ^ 2 := by
    rw [potential_eq, bregmanHalfSq_def]; ring
  have hmul : 2 * potential v z x k ≤ 2 * (2 * R / (T : ℝ)) ^ 2 := by
    have : (2 * R / (T : ℝ)) ^ 2 = 4 * R ^ 2 / (T : ℝ) ^ 2 := by ring
    linarith
  have hP_le : Real.sqrt (2 * potential v z x k) ≤ Real.sqrt 2 * (2 * R / (T : ℝ)) :=
    (Real.sqrt_le_sqrt hmul).trans_eq
      (by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)])
  have hnorm_eq : ‖coeffVec step v z x k‖ =
      (step k * Real.sqrt (v k)) * Real.sqrt (2 * potential v z x k) := by
    rw [coeffVec_def, norm_smul, Real.norm_of_nonneg (mul_pos hstep_pos hv_pos).le,
      hP_eq, Real.sqrt_mul hv_pos.le, Real.sqrt_sq (norm_nonneg _), ← mul_assoc]
    congr 1; rw [mul_assoc, Real.mul_self_sqrt hv_pos.le]
  refine (hnorm_eq ▸ mul_le_mul hsqrt hP_le (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  rw [show (Real.sqrt 2 * η / (T : ℝ)) * (Real.sqrt 2 * (2 * R / (T : ℝ))) =
    (Real.sqrt 2 * Real.sqrt 2) * η * (2 * R) / (T : ℝ) ^ 2 by ring,
    Real.mul_self_sqrt zero_le_two]; ring

private lemma sum_inner_error_split (s : ℕ) (c : ℕ → ℝ) (e ξ' bd w : ℕ → E)
    (P_cond : ℕ → Prop) [DecidablePred P_cond]
    (hP : ∀ k < s, P_cond k) (he : ∀ k < s, e k = ξ' k + bd k) :
    ∑ k ∈ Finset.range s, c k * ⟪e k, w k⟫_ℝ =
      ∑ k ∈ Finset.range s, c k * ⟪(if P_cond k then w k else 0), ξ' k⟫_ℝ +
      ∑ k ∈ Finset.range s, c k * ⟪bd k, w k⟫_ℝ := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  rw [ite_of_pos (hP k hk'), he k hk', inner_add_left, real_inner_comm (ξ' k) (w k)]; ring

private lemma sum_scaled_inner_le (s : ℕ) (α : ℕ → ℝ) (u w : ℕ → E) {C_α B_w : ℝ} (hC : 0 ≤ C_α)
    (hα : ∀ k < s, |α k| ≤ C_α) (hw : ∀ k < s, ‖w k‖ ≤ B_w) :
    ∑ k ∈ Finset.range s, α k * ⟪u k, w k⟫_ℝ ≤ (C_α * B_w) * ∑ k ∈ Finset.range s, ‖u k‖ := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  refine ((le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul (hα k hk')
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hw k hk') (norm_nonneg _)))
    (abs_nonneg _) hC))).trans_eq (by ring)

private lemma smooth_error_sum_bounds {L R lam ℓ Γ S p : ℝ} {T q s : ℕ}
    {f : E → ℝ} {gradF : E → E} {xStar : E}
    (hf_smooth : TauCeti.HasLipschitzGrad L f gradF) (hL : 0 < L) (hsT : s ≤ T)
    (hlam : 0 < lam) (h4LR : 4 * L * R ≤ lam) (hℓ : 0 < ℓ) (hℓq : ℓ + (q : ℝ) = Γ)
    (hS : S ≤ lam ^ p * Γ) (hp_mul : lam ^ p * lam ^ (1 - p) = lam) (hlam_pos : 0 ≤ lam ^ (1 - p))
    (hgrad_star : gradF xStar = 0) {x g gTilde b' : ℕ → E} {P ν : ℕ → ℝ}
    (hcond : ∀ k < s, pathGoodPrefix x P xStar R T k)
    (hb'_bdd : ∀ k < T, pathGoodPrefix x P xStar R T k → ‖b' k‖ ≤ 2 * ν k * lam ^ (1 - p))
    (hν_nonneg : ∀ k < T, 0 ≤ ν k) (hν_sum : ∑ k ∈ Finset.range T, ν k ≤ S)
    {I : Finset ℕ} (hI_card : I.card ≤ q) (hI_clean : ∀ k < T, k ∉ I → gTilde k = g k)
    (hQ_bound : ∑ k ∈ Finset.range T,
      (if pathGoodPrefix x P xStar R T k then ‖clip (g k) lam - gradF (x k)‖ ^ 2 else 0) ≤
      4 * lam ^ 2 * Γ + 3 * lam ^ 2 * ℓ) :
    (∑ k ∈ Finset.range s, ‖clip (gTilde k) lam - gradF (x k)‖ ^ 2 ≤ 7 * lam ^ 2 * Γ) ∧
      (∑ k ∈ Finset.range s, ‖b' k + (clip (gTilde k) lam - clip (g k) lam)‖ ≤ 4 * lam * Γ) := by
  have hI_sum : ∑ k ∈ Finset.range s, (if k ∈ I then (1 : ℝ) else 0) ≤ (q : ℝ) := by
    have hcard : (((Finset.range s).filter (· ∈ I)).card : ℝ) ≤ (q : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card fun _ hk ↦ (Finset.mem_filter.mp hk).2).trans hI_card)
    simpa only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using hcard
  have hd_norm : ∀ k < s, ‖clip (gTilde k) lam - clip (g k) lam‖ ≤
      2 * lam * (if k ∈ I then (1 : ℝ) else 0) := fun k hk ↦ by
    by_cases hkI : k ∈ I
    · simp only [hkI, ↓reduceIte, mul_one]; exact (norm_sub_le _ _).trans
        ((add_le_add (norm_clip_le hlam.le) (norm_clip_le hlam.le)).trans_eq (by ring))
    · simp [hI_clean k (hk.trans_le hsT) hkI, hkI]
  refine ⟨?_, ?_⟩
  · have he_sq : ∀ k < s, ‖clip (gTilde k) lam - gradF (x k)‖ ^ 2 ≤
        (if pathGoodPrefix x P xStar R T k then ‖clip (g k) lam - gradF (x k)‖ ^ 2 else 0) +
        3 * lam ^ 2 * (if k ∈ I then (1 : ℝ) else 0) := fun k hk ↦ by
      rw [ite_of_pos (hcond k hk)]; by_cases hkI : k ∈ I
      · simp only [hkI, ↓reduceIte, mul_one]
        have hgrad_k : ‖gradF (x k)‖ ≤ lam / 2 := by
          rw [← sub_zero (gradF (x k)), ← hgrad_star]
          linarith [hf_smooth.lipschitz (x k) xStar,
            mul_le_mul_of_nonneg_left ((hcond k hk) k le_rfl).1 hL.le]
        have he_norm : ‖clip (gTilde k) lam - gradF (x k)‖ ≤ (3 / 2) * lam :=
          (norm_sub_le _ _).trans ((add_le_add (norm_clip_le hlam.le) hgrad_k).trans_eq (by ring))
        linarith [pow_le_pow_left₀ (norm_nonneg _) he_norm 2, sq_nonneg lam,
          sq_nonneg ‖clip (g k) lam - gradF (x k)‖]
      · simp [hI_clean k (hk.trans_le hsT) hkI, hkI]
    have h1 : ∑ k ∈ Finset.range s, ‖clip (gTilde k) lam - gradF (x k)‖ ^ 2 ≤
        ∑ k ∈ Finset.range s,
          (if pathGoodPrefix x P xStar R T k then ‖clip (g k) lam - gradF (x k)‖ ^ 2 else 0) +
        3 * lam ^ 2 * ∑ k ∈ Finset.range s, (if k ∈ I then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k hk ↦ he_sq k (Finset.mem_range.mp hk)
    exact h1.trans ((add_le_add ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsT)
      fun _ _ _ ↦ by split_ifs <;> positivity).trans hQ_bound)
      (mul_le_mul_of_nonneg_left hI_sum (by positivity))).trans_eq (by rw [← hℓq]; ring))
  · have hν_le : ∑ k ∈ Finset.range s, ν k ≤ S := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hsT) fun k hk _ ↦ hν_nonneg k (Finset.mem_range.mp hk)).trans hν_sum
    have h1 : ∑ k ∈ Finset.range s, ‖b' k + (clip (gTilde k) lam - clip (g k) lam)‖ ≤
        2 * lam ^ (1 - p) * ∑ k ∈ Finset.range s, ν k +
        2 * lam * ∑ k ∈ Finset.range s, (if k ∈ I then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt := Finset.mem_range.mp hk
      linarith [norm_add_le (b' k) (clip (gTilde k) lam - clip (g k) lam),
        hb'_bdd k (hk_lt.trans_le hsT) (hcond k hk_lt), hd_norm k hk_lt,
        show 2 * ν k * lam ^ (1 - p) = 2 * lam ^ (1 - p) * ν k by ring]
    refine h1.trans ((add_le_add
      (mul_le_mul_of_nonneg_left (hν_le.trans hS) (mul_nonneg zero_le_two hlam_pos))
      (mul_le_mul_of_nonneg_left (hI_sum.trans (by linarith : (q : ℝ) ≤ Γ))
        (by positivity))).trans_eq ?_)
    rw [show 2 * lam ^ (1 - p) * (lam ^ p * Γ) + 2 * lam * Γ =
      2 * (lam ^ p * lam ^ (1 - p)) * Γ + 2 * lam * Γ by ring, hp_mul]; ring

private lemma smooth_prox_setup [CompleteSpace E] {L R lam η : ℝ} {T : ℕ}
    {f : E → ℝ} {gradF : E → E} {xStar : E} {x gTilde : ℕ → E}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hL : 0 < L) (hmin : IsMinOn f Set.univ xStar) (hT : 1 ≤ T) (hη : 0 < η)
    (hηL : η ≤ 1 / (2 * L)) (hx0 : ‖x 0 - xStar‖ ≤ R)
    (hx_step : ∀ k < T, x (k + 1) = x k - linearDecayStepSize η T k • clip (gTilde k) lam) :
    let step := linearDecayStepSize η T; let v := weight step T
    let z := anchorSeq v x xStar; let P := potential v z x; let A := coeffVec step v z x
    let e : ℕ → E := fun k ↦ clip (gTilde k) lam - gradF (x k)
    (∀ k < T, 0 < step k) ∧ (∀ k < T, step k ≤ η) ∧ (∀ k ≤ T, 0 < v k) ∧ v T = 1 ∧
      step (T - 1) = η / (T : ℝ) ∧ P 0 ≤ R ^ 2 / (T : ℝ) ^ 2 ∧
      (∀ k < T, 2 * step k ^ 2 * v (k + 1) ≤ 4 * η ^ 2 / (T : ℝ) ^ 2) ∧
      (∀ k < T, step k * Real.sqrt (v k) ≤ Real.sqrt 2 * η / (T : ℝ)) ∧
      (∀ k < T, ‖x (k + 1) - xStar‖ ^ 2 ≤
        ‖x k - xStar‖ ^ 2 - 2 * step k * ⟪e k, x k - xStar⟫_ℝ + 2 * step k ^ 2 * ‖e k‖ ^ 2) ∧
      (∀ s, 1 ≤ s → s ≤ T → 0 ≤ P s ∧ 0 ≤ step (s - 1) * v s * (f (x s) - f xStar) ∧
        P s + step (s - 1) * v s * (f (x s) - f xStar) ≤ P 0 +
          ∑ k ∈ Finset.range s, v (k + 1) * (2 * step k ^ 2 * ‖e k‖ ^ 2) +
          ∑ k ∈ Finset.range s, ⟪e k, A k⟫_ℝ) := by
  intro step v z P A e
  let r0 : E → EReal := fun _ ↦ (0 : EReal)
  have hr_prop : VariationalAnalysis.IsProperPotential r0 :=
    ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩
  have hr_conv : Convex ℝ {q : E × ℝ | r0 q.1 ≤ q.2} := fun a ha b hb u v hu hv _ ↦ by
    simp only [r0, Set.mem_ofPred_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at ha hb ⊢
    exact add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hb)
  have hmin_comp : IsMinOn (TauCeti.erealCompositeObj f r0) Set.univ xStar := fun y _ ↦ by
    simpa only [TauCeti.erealCompositeObj_def, r0, add_zero, EReal.coe_le_coe_iff] using
      hmin (Set.mem_univ y)
  have hstep_pos : ∀ k < T, 0 < step k := fun k hk ↦ linearDecayStepSize_pos hη hk
  have hstep_le : ∀ k < T, step k ≤ η := fun k _ ↦ linearDecayStepSize_le hη.le T k
  obtain ⟨_, hv_pos, _⟩ := weight_pos_and_mono hT hstep_pos
  obtain ⟨_, hvT, hstep_last, hP0, hquad, hsqrt⟩ := linear_decay_weights hη hT hx0
  have hprox : ∀ k < T, x (k + 1) = prox r0 (step k) (x k - step k • (gradF (x k) + e k)) :=
    fun k hk ↦ by rw [prox_zero_reg (hstep_pos k hk), hx_step k hk]; congr 2; dsimp only [e]; abel
  refine ⟨hstep_pos, hstep_le, hv_pos, hvT, hstep_last, hP0, hquad, hsqrt, fun k hk ↦ ?_,
    fun s hs1 hsT ↦ ?_⟩
  · have hαL : step k ≤ 1 / L :=
      (hstep_le k hk).trans (hηL.trans (div_le_div_of_nonneg_left zero_le_one hL (by linarith)))
    simpa only [← hprox k hk] using prox_radius_recursion hf_conv hf_smooth hr_prop hr_conv
      lowerSemicontinuous_const hmin_comp hL (hstep_pos k hk) hαL (x k) (e k)
  · have hstep_smooth : ∀ k < T, ∀ u ∈ Set.univ, step k * (f (x (k + 1)) - f u) ≤
        bregmanHalfSq u (x k) - bregmanHalfSq u (x (k + 1)) +
          step k * ⟪e k, u - x k⟫_ℝ + 2 * step k ^ 2 * ‖e k‖ ^ 2 := fun k hk u _ ↦ by
      have hp := prox_step_smooth hf_conv hf_smooth hr_prop hr_conv lowerSemicontinuous_const
        hL (hstep_pos k hk) ((hstep_le k hk).trans hηL) (x k) (e k) u (EReal.coe_ne_top 0)
      dsimp only at hp; rw [← hprox k hk] at hp; simp only [r0, EReal.toReal_zero, add_zero] at hp
      linarith [sq_nonneg (step k * ‖e k‖)]
    have hpc := prefix_comparison convex_univ hf_conv hT hstep_pos (Set.mem_univ xStar)
      (fun k _ ↦ Set.mem_univ (x k)) (fun k _ ↦ hmin (Set.mem_univ (x k))) hstep_smooth s hs1 hsT
    dsimp only at hpc; exact ⟨hpc.1, hpc.2.1, by linarith [hpc.2.2.1, hpc.2.2.2]⟩

private lemma smooth_pathwise_induction [CompleteSpace E]
    {L R lam η ℓ Γ S p : ℝ} {T q : ℕ} {f : E → ℝ} {gradF : E → E} {xStar : E}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hL : 0 < L) (hmin : IsMinOn f Set.univ xStar) (hR : 0 < R) (hT : 1 ≤ T) (hlam : 0 < lam)
    (h4LR : 4 * L * R ≤ lam) (hη : 0 < η) (hηL : η ≤ 1 / (2 * L)) (hℓ : 0 < ℓ) (hΓ1 : 1 < Γ)
    (hℓq : ℓ + (q : ℝ) = Γ) (hS : S ≤ lam ^ p * Γ) (hp_mul : lam ^ p * lam ^ (1 - p) = lam)
    (hlam_pos : 0 ≤ lam ^ (1 - p)) (hη_eq : η = R / (128 * lam * Γ))
    {x g gTilde b' ξ' : ℕ → E} {ν P : ℕ → ℝ} {I : Finset ℕ} (hx0 : ‖x 0 - xStar‖ ≤ R)
    (hP_def : P = potential (weight (linearDecayStepSize η T) T)
      (anchorSeq (weight (linearDecayStepSize η T) T) x xStar) x)
    (hx_step : ∀ k < T, x (k + 1) = x k - linearDecayStepSize η T k • clip (gTilde k) lam)
    (hb'_eq : ∀ k < T, pathGoodPrefix x P xStar R T k → clip (g k) lam - gradF (x k) = b' k + ξ' k)
    (hb'_bdd : ∀ k < T, pathGoodPrefix x P xStar R T k → ‖b' k‖ ≤ 2 * ν k * lam ^ (1 - p))
    (hν_nonneg : ∀ k < T, 0 ≤ ν k) (hν_sum : ∑ k ∈ Finset.range T, ν k ≤ S)
    (hI_card : I.card ≤ q) (hI_clean : ∀ k < T, k ∉ I → gTilde k = g k)
    (hQ_bound : ∑ k ∈ Finset.range T,
      (if pathGoodPrefix x P xStar R T k then ‖clip (g k) lam - gradF (x k)‖ ^ 2 else 0) ≤
      4 * lam ^ 2 * Γ + 3 * lam ^ 2 * ℓ)
    (hMr_bound : ∀ s ≤ T, ∑ k ∈ Finset.range s, (-2 * linearDecayStepSize η T k) *
      ⟪(if pathGoodPrefix x P xStar R T k then x k - xStar else 0), ξ' k⟫_ℝ ≤ 32 * η * R * lam * Γ)
    (hMP_bound : ∀ s ≤ T, ∑ k ∈ Finset.range s,
      ⟪(if pathGoodPrefix x P xStar R T k then coeffVec (linearDecayStepSize η T)
        (weight (linearDecayStepSize η T) T)
        (anchorSeq (weight (linearDecayStepSize η T) T) x xStar) x k else 0), ξ' k⟫_ℝ ≤
      32 * η * R * lam * Γ / (T : ℝ) ^ 2) :
    (∀ k ≤ T, ‖x k - xStar‖ ≤ 2 * R) ∧ f (x T) - f xStar ≤ 256 * R * lam * Γ / (T : ℝ) := by
  subst hP_def
  let step := linearDecayStepSize η T; let v := weight step T
  let z := anchorSeq v x xStar; let P := potential v z x; let A := coeffVec step v z x
  let e : ℕ → E := fun k ↦ clip (gTilde k) lam - gradF (x k)
  let d : ℕ → E := fun k ↦ clip (gTilde k) lam - clip (g k) lam
  obtain ⟨hstep_pos, hstep_le, hv_pos, hvT, hstep_last, hP0, hquad, hsqrt, hrad_step, hpref⟩ :=
    smooth_prox_setup hf_conv hf_smooth hL hmin hT hη hηL hx0 hx_step
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hΓ_pos : 0 < Γ := zero_lt_one.trans hΓ1
  have hηlamΓ : η * lam * Γ = R / 128 := by rw [hη_eq]; field_simp [hlam.ne', hΓ_pos.ne']
  have hη2lam2Γ : η ^ 2 * lam ^ 2 * Γ = R ^ 2 / (128 ^ 2 * Γ) := by
    rw [hη_eq]; field_simp [hlam.ne', hΓ_pos.ne']
  have hnum28 : (1 + 48 / 128 + 28 / (128 ^ 2 * Γ) : ℝ) < 2 := by
    have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 28) (by positivity)
      (lt_mul_of_one_lt_right (by positivity : (0 : ℝ) < 128 ^ 2) hΓ1)
    linarith
  have hmain_ind : ∀ s ≤ T, ∀ j ≤ s, ‖x j - xStar‖ ^ 2 < 2 * R ^ 2 ∧
      P j < 2 * R ^ 2 / (T : ℝ) ^ 2 ∧
      (1 ≤ j → P j + step (j - 1) * v j * (f (x j) - f xStar) < 2 * R ^ 2 / (T : ℝ) ^ 2) := by
    intro s hsT; induction s with
    | zero =>
      intro j hj; obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      have hpos : 0 < R ^ 2 / (T : ℝ) ^ 2 := div_pos (sq_pos_of_pos hR) (sq_pos_of_pos hT_pos)
      exact ⟨by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx0 2, sq_pos_of_pos hR],
        by linarith [show 2 * (R ^ 2 / (T : ℝ) ^ 2) = 2 * R ^ 2 / (T : ℝ) ^ 2 by ring],
        fun h ↦ by omega⟩
    | succ m ih =>
      have hmT : m < T := Nat.lt_of_succ_le hsT; have ih' := ih hmT.le
      intro j hj; rcases Nat.lt_or_eq_of_le hj with hjm | rfl
      · exact ih' j (Nat.lt_succ_iff.mp hjm)
      · have hgood : pathGoodPrefix x P xStar R T m := fun k hk ↦ by
          obtain ⟨hr_k, hP_k, _⟩ := ih' k hk
          have hpos : 0 < R ^ 2 / (T : ℝ) ^ 2 := div_pos (sq_pos_of_pos hR) (sq_pos_of_pos hT_pos)
          have hsq : ‖x k - xStar‖ ^ 2 ≤ (2 * R) ^ 2 := by nlinarith [sq_pos_of_pos hR]
          exact ⟨by nlinarith [norm_nonneg (x k - xStar), hR],
            by linarith [show 2 * (R ^ 2 / (T : ℝ) ^ 2) = 2 * R ^ 2 / (T : ℝ) ^ 2 by ring,
              show 4 * (R ^ 2 / (T : ℝ) ^ 2) = 4 * R ^ 2 / (T : ℝ) ^ 2 by ring]⟩
        have hcond_m : ∀ k < m + 1, pathGoodPrefix x P xStar R T k :=
          fun k hk i hi ↦ hgood i (hi.trans (Nat.lt_succ_iff.mp hk))
        obtain ⟨hQe_sum, hbd_sum⟩ := smooth_error_sum_bounds hf_smooth hL hsT hlam h4LR hℓ hℓq
          hS hp_mul hlam_pos (hf_smooth.grad_eq_zero_of_isMin hmin) hcond_m hb'_bdd hν_nonneg
          hν_sum hI_card hI_clean hQ_bound
        have hek_split : ∀ k < m + 1, e k = ξ' k + (b' k + d k) := fun k hk ↦ by
          have h1 := hb'_eq k (hk.trans_le hsT) (hcond_m k hk); dsimp only [e, d] at h1 ⊢
          rw [show clip (gTilde k) lam - gradF (x k) =
            (clip (g k) lam - gradF (x k)) + (clip (gTilde k) lam - clip (g k) lam) by abel, h1]
          abel
        have hrad_bnd : ‖x (m + 1) - xStar‖ ^ 2 < 2 * R ^ 2 := by
          have htel := (Finset.sum_range_sub (fun k ↦ ‖x k - xStar‖ ^ 2) (m + 1)).symm
          have hsum_rad :
              ∑ k ∈ Finset.range (m + 1), (‖x (k + 1) - xStar‖ ^ 2 - ‖x k - xStar‖ ^ 2) ≤
                ∑ k ∈ Finset.range (m + 1), (-2 * step k * ⟪e k, x k - xStar⟫_ℝ) +
                2 * ∑ k ∈ Finset.range (m + 1), step k ^ 2 * ‖e k‖ ^ 2 := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun k hk ↦ by
              linarith [hrad_step k ((Finset.mem_range.mp hk).trans_le hsT)]
          have he_split_r := sum_inner_error_split (m + 1) (fun k ↦ -2 * step k) e ξ'
            (fun k ↦ b' k + d k) (fun k ↦ x k - xStar) (pathGoodPrefix x P xStar R T)
            hcond_m hek_split
          have hbias_rad :
              ∑ k ∈ Finset.range (m + 1), (-2 * step k) * ⟪b' k + d k, x k - xStar⟫_ℝ ≤
                16 * η * R * lam * Γ :=
            (sum_scaled_inner_le (m + 1) (fun k ↦ -2 * step k) (fun k ↦ b' k + d k)
              (fun k ↦ x k - xStar) (by positivity : 0 ≤ 2 * η)
              (fun k hk ↦ by
                have hkT := hk.trans_le hsT
                rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_of_pos (hstep_pos k hkT)]
                exact mul_le_mul_of_nonneg_left (hstep_le k hkT) zero_le_two)
              (fun k hk ↦ (hgood k (Nat.lt_succ_iff.mp hk)).1)).trans
              ((mul_le_mul_of_nonneg_left hbd_sum (by positivity)).trans_eq (by ring))
          have hq_rad : 2 * ∑ k ∈ Finset.range (m + 1), step k ^ 2 * ‖e k‖ ^ 2 ≤
              14 * η ^ 2 * lam ^ 2 * Γ := by
            have h1 : ∑ k ∈ Finset.range (m + 1), step k ^ 2 * ‖e k‖ ^ 2 ≤
                η ^ 2 * ∑ k ∈ Finset.range (m + 1), ‖e k‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (hstep_pos k ((Finset.mem_range.mp hk).trans_le hsT)).le
                  (hstep_le k ((Finset.mem_range.mp hk).trans_le hsT)) 2) (sq_nonneg _)
            linarith [mul_le_mul_of_nonneg_left hQe_sum (sq_nonneg η)]
          have hnum14 : (1 + 48 / 128 + 14 / (128 ^ 2 * Γ) : ℝ) < 2 := by
            have h1 : (14 / (128 ^ 2 * Γ) : ℝ) < 14 / (128 ^ 2 * 1) :=
              div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 14) (by positivity)
                (mul_lt_mul_of_pos_left hΓ1 (by positivity))
            linarith
          have hx0_sq := pow_le_pow_left₀ (norm_nonneg _) hx0 2
          have hMr := hMr_bound (m + 1) hsT
          calc ‖x (m + 1) - xStar‖ ^ 2
              ≤ R ^ 2 + 48 * (η * lam * Γ) * R + 14 * (η ^ 2 * lam ^ 2 * Γ) := by
                linarith [htel, hsum_rad, he_split_r, hMr, hbias_rad, hq_rad, hx0_sq]
            _ = (1 + 48 / 128 + 14 / (128 ^ 2 * Γ)) * R ^ 2 := by rw [hηlamΓ, hη2lam2Γ]; ring
            _ < 2 * R ^ 2 := mul_lt_mul_of_pos_right hnum14 (sq_pos_of_pos hR)
        have hp := hpref (m + 1) (Nat.succ_pos m) hsT
        have htot : P (m + 1) + step m * v (m + 1) * (f (x (m + 1)) - f xStar) <
            2 * R ^ 2 / (T : ℝ) ^ 2 := by
          have he_split_P := sum_inner_error_split (m + 1) (fun _ ↦ (1 : ℝ)) e ξ'
            (fun k ↦ b' k + d k) A (pathGoodPrefix x P xStar R T) hcond_m hek_split
          simp only [one_mul] at he_split_P
          have hbias_P : ∑ k ∈ Finset.range (m + 1), ⟪b' k + d k, A k⟫_ℝ ≤
              16 * η * R * lam * Γ / (T : ℝ) ^ 2 := by
            have h1 := sum_scaled_inner_le (m + 1) (fun _ ↦ (1 : ℝ)) (fun k ↦ b' k + d k) A
              zero_le_one (fun _ _ ↦ by norm_num) (fun k hk ↦ norm_coeffVec_le (hk.trans_le hsT)
                hη hR.le (hstep_pos k (hk.trans_le hsT)) (hv_pos k (hk.trans_le hsT).le)
                (hsqrt k (hk.trans_le hsT)) (hgood k (Nat.lt_succ_iff.mp hk)).2)
            simp only [one_mul] at h1
            exact h1.trans ((mul_le_mul_of_nonneg_left hbd_sum (by positivity)).trans_eq (by ring))
          have hq_P : ∑ k ∈ Finset.range (m + 1), v (k + 1) * (2 * step k ^ 2 * ‖e k‖ ^ 2) ≤
              28 * η ^ 2 * lam ^ 2 * Γ / (T : ℝ) ^ 2 := by
            have h1 : ∑ k ∈ Finset.range (m + 1), v (k + 1) * (2 * step k ^ 2 * ‖e k‖ ^ 2) ≤
                (4 * η ^ 2 / (T : ℝ) ^ 2) * ∑ k ∈ Finset.range (m + 1), ‖e k‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [show v (k + 1) * (2 * step k ^ 2 * ‖e k‖ ^ 2) =
                (2 * step k ^ 2 * v (k + 1)) * ‖e k‖ ^ 2 by ring]
              exact mul_le_mul_of_nonneg_right
                (hquad k ((Finset.mem_range.mp hk).trans_le hsT)) (sq_nonneg _)
            exact h1.trans ((mul_le_mul_of_nonneg_left hQe_sum (by positivity)).trans_eq (by ring))
          have hp22 : P (m + 1) + step m * v (m + 1) * (f (x (m + 1)) - f xStar) ≤
              P 0 + ∑ k ∈ Finset.range (m + 1), v (k + 1) * (2 * step k ^ 2 * ‖e k‖ ^ 2) +
                ∑ k ∈ Finset.range (m + 1), ⟪e k, A k⟫_ℝ := by
            simpa only [Nat.succ_sub_one] using hp.2.2
          calc P (m + 1) + step m * v (m + 1) * (f (x (m + 1)) - f xStar)
              ≤ R ^ 2 / (T : ℝ) ^ 2 + 28 * η ^ 2 * lam ^ 2 * Γ / (T : ℝ) ^ 2 +
                  (32 * η * R * lam * Γ / (T : ℝ) ^ 2 + 16 * η * R * lam * Γ / (T : ℝ) ^ 2) :=
                hp22.trans (add_le_add (add_le_add hP0 hq_P)
                  (he_split_P ▸ add_le_add (hMP_bound (m + 1) hsT) hbias_P))
            _ = (1 + 48 / 128 + 28 / (128 ^ 2 * Γ)) * (R ^ 2 / (T : ℝ) ^ 2) := by
                rw [show R ^ 2 / (T : ℝ) ^ 2 + 28 * η ^ 2 * lam ^ 2 * Γ / (T : ℝ) ^ 2 +
                  (32 * η * R * lam * Γ / (T : ℝ) ^ 2 + 16 * η * R * lam * Γ / (T : ℝ) ^ 2) =
                  R ^ 2 / (T : ℝ) ^ 2 + 48 * (η * lam * Γ) * R / (T : ℝ) ^ 2 +
                    28 * (η ^ 2 * lam ^ 2 * Γ) / (T : ℝ) ^ 2 by ring, hηlamΓ, hη2lam2Γ]; ring
            _ < 2 * R ^ 2 / (T : ℝ) ^ 2 := (mul_lt_mul_of_pos_right hnum28
                (div_pos (sq_pos_of_pos hR) (sq_pos_of_pos hT_pos))).trans_eq (by ring)
        have hgap : 0 ≤ step m * v (m + 1) * (f (x (m + 1)) - f xStar) := by
          simpa only [Nat.succ_sub_one] using hp.2.1
        exact ⟨hrad_bnd, by linarith, fun _ ↦ by simpa only [Nat.succ_sub_one] using htot⟩
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hsq : ‖x k - xStar‖ ^ 2 ≤ (2 * R) ^ 2 := by
      have h1 := (hmain_ind T le_rfl k hk).1
      linarith [sq_pos_of_pos hR, show (2 * R) ^ 2 = 4 * R ^ 2 by ring]
    exact le_of_sq_le_sq hsq (by positivity)
  · have hP_T : 0 ≤ P T := (hpref T hT le_rfl).1
    have hT_tot := (hmain_ind T le_rfl T le_rfl).2.2 hT
    have hmul_le : step (T - 1) * v T * (f (x T) - f xStar) ≤ 2 * R ^ 2 / (T : ℝ) ^ 2 := by linarith
    dsimp only [step, v] at hmul_le; rw [hstep_last, hvT, mul_one] at hmul_le
    have hrhs : (2 * R ^ 2 / (T : ℝ) ^ 2) / (η / (T : ℝ)) = 256 * R * lam * Γ / (T : ℝ) := by
      rw [hη_eq]; field_simp [hR.ne', hT_pos.ne', hlam.ne', hΓ_pos.ne']; ring
    exact ((le_div_iff₀' (div_pos hη hT_pos)).mpr hmul_le).trans_eq hrhs

end HilbertSpace

section StochasticSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0}

omit [CompleteSpace E] in
private lemma corrupted_iter_stronglyMeasurable {x₁ : E} {gTilde : ℕ → Ω → E} {η lam : ℝ} {T : ℕ}
    (hlam : 0 ≤ lam) (hgTilde : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (gTilde k)) :
    ∀ k ≤ T, StronglyMeasurable[ℱ k]
      (fun ω ↦ corruptedClippedSgdIter x₁ (fun j ↦ gTilde j ω) η lam T k) := by
  intro k hk; induction k with
  | zero => simp only [clippedSgdIter_zero]; exact stronglyMeasurable_const
  | succ m ih =>
    have hmT : m < T := Nat.lt_of_succ_le hk
    have heq : (fun ω ↦ corruptedClippedSgdIter x₁ (fun j ↦ gTilde j ω) η lam T (m + 1)) =
        (fun ω ↦ corruptedClippedSgdIter x₁ (fun j ↦ gTilde j ω) η lam T m) -
          linearDecayStepSize η T m • (fun ω ↦ clip (gTilde m ω) lam) := by
      ext ω; simp [clippedSgdIter_succ]
    rw [heq]; exact ((ih hmT.le).mono (ℱ.mono (Nat.le_succ m))).sub
      (((continuous_clip hlam).comp_stronglyMeasurable (hgTilde m hmT)).const_smul _)

omit [CompleteSpace E] in
private lemma anchorSeq_stronglyMeasurable (v : ℕ → ℝ) (x : ℕ → Ω → E) (xStar : E) {T : ℕ}
    (hx : ∀ k ≤ T, StronglyMeasurable[ℱ k] (x k)) :
    ∀ k ≤ T, StronglyMeasurable[ℱ k] (fun ω ↦ anchorSeq v (fun j ↦ x j ω) xStar k) := by
  intro k hk; induction k with
  | zero => simp only [anchorSeq_zero]; exact stronglyMeasurable_const
  | succ m ih =>
    have hmT : m < T := Nat.lt_of_succ_le hk
    have heq : (fun ω ↦ anchorSeq v (fun j ↦ x j ω) xStar (m + 1)) =
        (v m / v (m + 1)) • (fun ω ↦ anchorSeq v (fun j ↦ x j ω) xStar m) +
          (1 - v m / v (m + 1)) • x m := by ext ω; simp [anchorSeq_succ]
    rw [heq]; exact (((ih hmT.le).mono (ℱ.mono (Nat.le_succ m))).const_smul _).add
      (((hx m hmT.le).mono (ℱ.mono (Nat.le_succ m))).const_smul _)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma measurableSet_stopPrefixEvent (x : ℕ → Ω → E) (P : ℕ → Ω → ℝ)
    (xStar : E) (R : ℝ) (T : ℕ) (hx : ∀ j ≤ T, StronglyMeasurable[ℱ j] (x j))
    (hP : ∀ j ≤ T, StronglyMeasurable[ℱ j] (P j)) :
    ∀ k ≤ T, MeasurableSet[ℱ k] (stopPrefixEvent x P xStar R T k) := by
  intro k hk
  rw [show stopPrefixEvent x P xStar R T k = ⋂ j ∈ Finset.Iic k,
    ({ω | ‖x j ω - xStar‖ ≤ 2 * R} ∩ {ω | P j ω ≤ 4 * R ^ 2 / (T : ℝ) ^ 2}) by
      ext ω; simp [stopPrefixEvent, pathGoodPrefix, Finset.mem_Iic]]
  refine Finset.measurableSet_biInter (Finset.Iic k) fun j hj ↦ ?_
  have hjk : j ≤ k := Finset.mem_Iic.mp hj
  exact (measurableSet_le (((hx j (hjk.trans hk)).sub stronglyMeasurable_const).norm.mono
    (ℱ.mono hjk)).measurable measurable_const).inter
    (measurableSet_le ((hP j (hjk.trans hk)).mono (ℱ.mono hjk)).measurable measurable_const)

private lemma stopped_clipping_error_bounds {L R lam p η : ℝ} {T k : ℕ} {gradF : E → E} {xStar : E}
    (hL : 0 < L) (hlam : 0 < lam) (h4LR : 4 * L * R ≤ lam) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hgrad_star : gradF xStar = 0) (hgrad_lip : ∀ a b : E, ‖gradF a - gradF b‖ ≤ L * ‖a - b‖)
    (hgrad_cont : Continuous gradF) {x : ℕ → Ω → E} {P : ℕ → Ω → ℝ} {g : ℕ → Ω → E}
    {ν : ℕ → Ω → ℝ} (hx_meas : StronglyMeasurable[ℱ k] (x k))
    (hx_bdd : ∀ ω, ‖x k ω - xStar‖ ≤ R + (k : ℝ) * η * lam)
    (hE_meas : MeasurableSet[ℱ k] (stopPrefixEvent x P xStar R T k))
    (hg_meas : StronglyMeasurable[ℱ (k + 1)] (g k))
    (hg_int : Integrable (fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ p) μ)
    (hg_mean : μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ gradF (x k ω))
    (hν_nonneg : ∀ᵐ ω ∂μ, 0 ≤ ν k ω)
    (hg_moment : μ[fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ p | ℱ k] ≤ᵐ[μ] ν k) :
    let Ek := stopPrefixEvent x P xStar R T k
    let e' : Ω → E := Ek.indicator (fun ω ↦ clip (g k ω) lam - gradF (x k ω))
    let b' : Ω → E := μ[e' | ℱ k]
    let ξ' : Ω → E := fun ω ↦ e' ω - b' ω
    let ν' : Ω → ℝ := Ek.indicator (ν k)
    StronglyMeasurable[ℱ (k + 1)] e' ∧ StronglyMeasurable[ℱ (k + 1)] ξ' ∧
    Integrable e' μ ∧ Integrable ξ' μ ∧ (∀ᵐ ω ∂μ, ‖e' ω‖ ≤ (3 / 2) * lam) ∧
    (μ[fun ω ↦ ‖e' ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦ 2 * ν' ω * lam ^ (2 - p)) ∧
    (∀ᵐ ω ∂μ, ‖b' ω‖ ≤ 2 * ν' ω * lam ^ (1 - p)) ∧ (∀ᵐ ω ∂μ, ‖ξ' ω‖ ≤ 2 * lam) ∧
    (μ[fun ω ↦ ‖ξ' ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦ 2 * ν' ω * lam ^ (2 - p)) ∧
    (μ[ξ' | ℱ k] =ᵐ[μ] 0) := by
  intro Ek e' b' ξ' ν'
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hEk_succ : MeasurableSet[ℱ (k + 1)] Ek := ℱ.mono (Nat.le_succ k) _ hE_meas
  have hgradx_meas : StronglyMeasurable[ℱ k] (fun ω ↦ gradF (x k ω)) :=
    hgrad_cont.comp_stronglyMeasurable hx_meas
  have hgradx_int : Integrable (fun ω ↦ gradF (x k ω)) μ := Integrable.of_bound
    (hgradx_meas.mono (ℱ.le k)).aestronglyMeasurable (L * (R + (k : ℝ) * η * lam))
    (ae_of_all _ fun ω ↦ by
      rw [← sub_zero (gradF (x k ω)), ← hgrad_star]
      exact (hgrad_lip _ _).trans (mul_le_mul_of_nonneg_left (hx_bdd ω) hL.le))
  have hε_int : Integrable (fun ω ↦ g k ω - gradF (x k ω)) μ :=
    integrable_of_rpow ((hg_meas.mono (ℱ.le (k + 1))).sub (hgradx_meas.mono (ℱ.le k))) hp1 hg_int
  have hε_mean : μ[fun ω ↦ g k ω - gradF (x k ω) | ℱ k] =ᵐ[μ] 0 := by
    have hg_int' := (hε_int.add hgradx_int).congr (ae_of_all _ fun ω ↦ sub_add_cancel _ _)
    have hgrad_ce := condExp_of_stronglyMeasurable (ℱ.le k) hgradx_meas hgradx_int
    filter_upwards [condExp_sub hg_int' hgradx_int (ℱ k), hg_mean] with ω hsub hm
    change μ[(g k) - (fun ω' ↦ gradF (x k ω')) | ℱ k] ω = 0
    rw [hsub, Pi.sub_apply, hgrad_ce, hm, sub_self]
  let h' : Ω → E := Ek.indicator (fun ω ↦ gradF (x k ω))
  let g' : Ω → E := Ek.indicator (g k)
  let ε' : Ω → E := Ek.indicator (fun ω ↦ g k ω - gradF (x k ω))
  have hh'_bdd : ∀ᵐ ω ∂μ, ‖h' ω‖ ≤ lam / 2 := ae_of_all _ fun ω ↦ by
    dsimp only [h']; by_cases hω : ω ∈ Ek
    · rw [Set.indicator_of_mem hω, ← sub_zero (gradF (x k ω)), ← hgrad_star]
      linarith [hgrad_lip (x k ω) xStar, mul_le_mul_of_nonneg_left (hω k le_rfl).1 hL.le]
    · rw [Set.indicator_of_notMem hω, norm_zero]; linarith
  have hε'p_eq : (fun ω ↦ ‖ε' ω‖ ^ p) = Ek.indicator (fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ p) := by
    ext ω; by_cases hω : ω ∈ Ek <;> simp [ε', Ek, hω, Real.zero_rpow hp0.ne']
  have hε'_mean : μ[ε' | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [condExp_indicator hε_int hE_meas, hε_mean] with ω hind hm
    change μ[(stopPrefixEvent x P xStar R T k).indicator
      (fun ω' ↦ g k ω' - gradF (x k ω')) | ℱ k] ω = 0
    rw [hind]; by_cases hω : ω ∈ stopPrefixEvent x P xStar R T k <;> simp [hω, hm]
  have hε'p_cond : μ[fun ω ↦ ‖ε' ω‖ ^ p | ℱ k] ≤ᵐ[μ] ν' := by
    rw [hε'p_eq]; filter_upwards [condExp_indicator hg_int hE_meas, hg_moment] with ω hind hm
    change μ[(stopPrefixEvent x P xStar R T k).indicator
      (fun ω' ↦ ‖g k ω' - gradF (x k ω')‖ ^ p) | ℱ k] ω ≤ ν' ω
    rw [hind]; by_cases hω : ω ∈ stopPrefixEvent x P xStar R T k <;> simp [ν', Ek, hω, hm]
  have he'_eq : e' = fun ω ↦ clip (g' ω) lam - h' ω := by
    ext ω; by_cases hω : ω ∈ Ek <;> simp [e', g', h', Ek, hω, clip_zero]
  have hg'_eq : ∀ ω, g' ω = h' ω + ε' ω := fun ω ↦ by
    dsimp only [g', h', ε']; by_cases hω : ω ∈ Ek
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Set.indicator_of_mem hω]; abel
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]; simp
  have hclip := clipping_error_bounds_cond (ℱ.le k) hlam hp1 hp2 (hgradx_meas.indicator hE_meas)
    hh'_bdd ((hg_meas.indicator hEk_succ).mono (ℱ.le (k + 1))) hg'_eq
    (hε'p_eq ▸ hg_int.indicator ((ℱ.le k) _ hE_meas)) hε'_mean
    (by filter_upwards [hν_nonneg] with ω hω; exact Set.indicator_nonneg (fun _ _ ↦ hω) ω) hε'p_cond
  have he'_meas : StronglyMeasurable[ℱ (k + 1)] e' := by
    rw [he'_eq]; exact ((continuous_clip hlam.le).comp_stronglyMeasurable
      (hg_meas.indicator hEk_succ)).sub
      ((hgradx_meas.indicator hE_meas).mono (ℱ.mono (Nat.le_succ k)))
  have he'_int : Integrable e' μ := Integrable.of_bound
    (he'_meas.mono (ℱ.le (k + 1))).aestronglyMeasurable ((3 / 2) * lam) (he'_eq ▸ hclip.1)
  rw [← he'_eq] at hclip
  exact ⟨he'_meas, he'_meas.sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))),
    he'_int, he'_int.sub integrable_condExp, hclip⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma nonneg_stopped_sum_tail_bound (T : ℕ) (ℓ : ℝ) {lam p Γ S : ℝ}
    (hlam : 0 < lam) (hS : 0 ≤ S) (hS_le : S ≤ lam ^ p * Γ)
    {e' : ℕ → Ω → E} {ν' : ℕ → Ω → ℝ}
    (he'_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (e' k))
    (he'_bdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖e' k ω‖ ≤ (3 / 2) * lam)
    (he'2_cond : ∀ k < T, μ[fun ω ↦ ‖e' k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦ 2 * ν' k ω * lam ^ (2 - p))
    (hν'_meas : ∀ k < T, StronglyMeasurable[ℱ k] (ν' k))
    (hν'_nonneg : ∀ k < T, ∀ᵐ ω ∂μ, 0 ≤ ν' k ω)
    (hν'_sum : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range T, ν' k ω ≤ S) :
    μ.real {ω | 4 * lam ^ 2 * Γ + 3 * lam ^ 2 * ℓ < ∑ k ∈ Finset.range T, ‖e' k ω‖ ^ 2} ≤
      Real.exp (-ℓ) := by
  let H : ℝ := 3 * lam ^ 2; let A : ℝ := 2 * S * lam ^ (2 - p)
  have hm_sum : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range T, 2 * ν' k ω * lam ^ (2 - p) ≤ A := by
    filter_upwards [hν'_sum] with ω hω
    have heq : ∑ k ∈ Finset.range T, 2 * ν' k ω * lam ^ (2 - p) =
        (2 * lam ^ (2 - p)) * ∑ k ∈ Finset.range T, ν' k ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; dsimp only [A]; nlinarith [Real.rpow_nonneg hlam.le (2 - p)]
  have htail := (nonneg_adapted_sum_tail_bound T (H := H) (A := A) (u := ℓ) (by positivity)
    (mul_nonneg (mul_nonneg zero_le_two hS) (Real.rpow_nonneg hlam.le _))
    (X := fun k ω ↦ ‖e' k ω‖ ^ 2) (fun k hk ↦ (he'_meas k hk).norm.pow 2)
    (fun k hk ↦ by
      filter_upwards [he'_bdd k hk] with ω hω
      exact ⟨sq_nonneg _, by
        dsimp only [H]; linarith [pow_le_pow_left₀ (norm_nonneg _) hω 2, sq_nonneg lam]⟩)
    (fun k hk ↦ ((hν'_meas k hk).const_mul 2).mul_const _)
    (fun k hk ↦ by
      filter_upwards [hν'_nonneg k hk] with ω hω
      exact mul_nonneg (mul_nonneg zero_le_two hω) (Real.rpow_nonneg hlam.le _))
    he'2_cond hm_sum).1
  have h2A : 2 * A ≤ 4 * lam ^ 2 * Γ := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS_le (by norm_num : (0 : ℝ) ≤ 4))
      (Real.rpow_nonneg hlam.le (2 - p))
    have h2 : 4 * (lam ^ p * Γ) * lam ^ (2 - p) = 4 * lam ^ 2 * Γ := by
      rw [show 4 * (lam ^ p * Γ) * lam ^ (2 - p) = 4 * (lam ^ p * lam ^ (2 - p)) * Γ by ring,
        ← Real.rpow_add hlam, add_sub_cancel, Real.rpow_two]
    dsimp only [A]; linarith
  exact (measureReal_mono fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, H] at hω ⊢; linarith).trans htail

private lemma freedman_stopped_inner_bound (T : ℕ) {lam p ℓ Γ S C_c B_w : ℝ}
    (hlam : 0 < lam) (hℓ : 0 < ℓ) (hΓ : 0 < Γ) (hℓΓ : ℓ ≤ Γ)
    (hS_le : S ≤ lam ^ p * Γ) (hC_c : 0 ≤ C_c) (hB_w : 0 ≤ B_w)
    {c : ℕ → ℝ} (hc : ∀ k < T, |c k| ≤ C_c) {w ξ : ℕ → Ω → E}
    (hw_meas : ∀ k < T, StronglyMeasurable[ℱ k] (w k)) (hw_bdd : ∀ k < T, ∀ ω, ‖w k ω‖ ≤ B_w)
    (hξ_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_int : ∀ k < T, Integrable (ξ k) μ) (hξ_mean : ∀ k < T, μ[ξ k | ℱ k] =ᵐ[μ] 0)
    (hξ_bdd : ∀ k < T, ∀ᵐ ω ∂μ, ‖ξ k ω‖ ≤ 2 * lam) {ν' : ℕ → Ω → ℝ}
    (hξ_var : ∀ k < T, μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦ 2 * ν' k ω * lam ^ (2 - p))
    (hν'_sum : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range T, ν' k ω ≤ S) :
    μ.real {ω | ∃ s ≤ T,
      8 * C_c * B_w * lam * Γ < ∑ k ∈ Finset.range s, c k * ⟪w k ω, ξ k ω⟫_ℝ} ≤
      Real.exp (-ℓ) := by
  let a : ℝ := 3 * C_c * B_w * lam; let w_var : ℝ := 2 * C_c ^ 2 * B_w ^ 2 * lam ^ 2 * Γ
  let Y : ℕ → Ω → ℝ := fun k ω ↦ c k * ⟪w k ω, ξ k ω⟫_ℝ
  have hip_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ ⟪w k ω, ξ k ω⟫_ℝ) := fun k hk ↦
    Continuous.comp_stronglyMeasurable (g := fun q : E × E ↦ ⟪q.1, q.2⟫_ℝ) (by fun_prop)
      (((hw_meas k hk).mono (ℱ.mono (Nat.le_succ k))).prodMk (hξ_meas k hk))
  have hY_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (Y k) := fun k hk ↦
    (hip_meas k hk).const_mul (c k)
  have hip_int : ∀ k < T, Integrable (fun ω ↦ ⟪w k ω, ξ k ω⟫_ℝ) μ := fun k hk ↦
    ((hξ_int k hk).norm.const_mul B_w).mono
      ((hip_meas k hk).mono (ℱ.le (k + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hB_w (norm_nonneg _))]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hw_bdd k hk ω) (norm_nonneg _)))
  have hY_mean : ∀ k < T, μ[Y k | ℱ k] =ᵐ[μ] 0 := fun k hk ↦ by
    filter_upwards [condExp_smul (c k) (fun ω ↦ ⟪w k ω, ξ k ω⟫_ℝ) (ℱ k),
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) (hw_meas k hk)
        (hip_int k hk) (hξ_int k hk), hξ_mean k hk] with ω hs hb hm
    have hs' : μ[Y k | ℱ k] ω = c k * μ[fun ω' ↦ ⟪w k ω', ξ k ω'⟫_ℝ | ℱ k] ω := hs
    have hb' : μ[fun ω' ↦ ⟪w k ω', ξ k ω'⟫_ℝ | ℱ k] ω = ⟪w k ω, μ[ξ k | ℱ k] ω⟫_ℝ := hb
    rw [hs', hb', hm, Pi.zero_apply, inner_zero_right, mul_zero]; rfl
  have hY_bdd : ∀ k < T, ∀ᵐ ω ∂μ, |Y k ω| ≤ a := fun k hk ↦ by
    filter_upwards [hξ_bdd k hk] with ω hω
    refine ((abs_mul _ _).trans_le (mul_le_mul (hc k hk) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hw_bdd k hk ω) hω (norm_nonneg _) hB_w)) (abs_nonneg _) hC_c)).trans ?_
    dsimp only [a]; nlinarith [mul_nonneg hC_c (mul_nonneg hB_w hlam.le)]
  have hY_var : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range T, (μ[fun ω' ↦ (Y k ω') ^ 2 | ℱ k]) ω ≤ w_var := by
    have hall : ∀ k < T, μ[fun ω' ↦ (Y k ω') ^ 2 | ℱ k] ≤ᵐ[μ]
        fun ω ↦ 2 * C_c ^ 2 * B_w ^ 2 * lam ^ (2 - p) * ν' k ω := fun k hk ↦ by
      have hY2_int : Integrable (fun ω' ↦ (Y k ω') ^ 2) μ := Integrable.of_bound
        (((hY_meas k hk).mono (ℱ.le (k + 1))).pow 2).aestronglyMeasurable (a ^ 2) (by
          filter_upwards [hY_bdd k hk] with ω hω
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
      have hξ2_int : Integrable (fun ω' ↦ ‖ξ k ω'‖ ^ 2) μ := Integrable.of_bound
        (((hξ_meas k hk).mono (ℱ.le (k + 1))).norm.pow 2).aestronglyMeasurable ((2 * lam) ^ 2) (by
          filter_upwards [hξ_bdd k hk] with ω hω
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
      have hpt : (fun ω' ↦ (Y k ω') ^ 2) ≤ᵐ[μ] fun ω' ↦ (C_c ^ 2 * B_w ^ 2) * ‖ξ k ω'‖ ^ 2 :=
        ae_of_all _ fun ω' ↦ by
          have h1 : |Y k ω'| ≤ C_c * B_w * ‖ξ k ω'‖ :=
            (abs_mul _ _).trans_le ((mul_le_mul (hc k hk) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) hC_c).trans (by
                nlinarith [mul_le_mul_of_nonneg_right (hw_bdd k hk ω') (norm_nonneg (ξ k ω'))]))
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2; rw [sq_abs] at h2
          linarith [show (C_c * B_w * ‖ξ k ω'‖) ^ 2 = C_c ^ 2 * B_w ^ 2 * ‖ξ k ω'‖ ^ 2 by ring]
      filter_upwards [condExp_mono (m := ℱ k) hY2_int (hξ2_int.const_mul (C_c ^ 2 * B_w ^ 2)) hpt,
        condExp_smul (C_c ^ 2 * B_w ^ 2) (fun ω' ↦ ‖ξ k ω'‖ ^ 2) (ℱ k), hξ_var k hk]
        with ω hm hs hv
      have hs' : μ[fun ω' ↦ C_c ^ 2 * B_w ^ 2 * ‖ξ k ω'‖ ^ 2 | ℱ k] ω =
          C_c ^ 2 * B_w ^ 2 * μ[fun ω' ↦ ‖ξ k ω'‖ ^ 2 | ℱ k] ω := hs
      linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ C_c ^ 2 * B_w ^ 2)]
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun k hk ↦
      hall k (Finset.mem_range.mp hk), hν'_sum] with ω hω hsum
    refine ((le_of_le_of_eq (Finset.sum_le_sum fun k hk ↦ hω k hk)
      (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (hsum.trans hS_le) (by positivity))).trans_eq ?_
    dsimp only [w_var]
    rw [show 2 * C_c ^ 2 * B_w ^ 2 * lam ^ (2 - p) * (lam ^ p * Γ) =
      2 * C_c ^ 2 * B_w ^ 2 * (lam ^ (2 - p) * lam ^ p) * Γ by ring,
      ← Real.rpow_add hlam, sub_add_cancel, Real.rpow_two]
  have hr_le : Real.sqrt (2 * w_var * ℓ) + 2 * a * ℓ ≤ 8 * C_c * B_w * lam * Γ := by
    have hsqrt_le : Real.sqrt (2 * w_var * ℓ) ≤ 2 * C_c * B_w * lam * Γ := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓΓ hΓ.le)
        (by positivity : 0 ≤ 4 * C_c ^ 2 * B_w ^ 2 * lam ^ 2)
      linarith [show 2 * w_var * ℓ = 4 * C_c ^ 2 * B_w ^ 2 * lam ^ 2 * (Γ * ℓ) by
          dsimp only [w_var]; ring,
        show 4 * C_c ^ 2 * B_w ^ 2 * lam ^ 2 * (Γ * Γ) = (2 * C_c * B_w * lam * Γ) ^ 2 by ring]
    have := mul_le_mul_of_nonneg_left hℓΓ (by positivity : 0 ≤ 6 * C_c * B_w * lam)
    linarith [show 2 * a * ℓ = 6 * C_c * B_w * lam * ℓ by dsimp only [a]; ring]
  have hsub : {ω | ∃ s ≤ T, 8 * C_c * B_w * lam * Γ < ∑ k ∈ Finset.range s, Y k ω} ⊆
      {ω | ∃ s ≤ T, Real.sqrt (2 * w_var * ℓ) + 2 * a * ℓ < ∑ k ∈ Finset.range s, Y k ω} :=
    fun _ ⟨s, hs, hgt⟩ ↦ ⟨s, hs, hr_le.trans_lt hgt⟩
  exact (measureReal_mono hsub).trans
    (freedman_martingale_max_bound T (by positivity) (by positivity) hℓ
      hY_meas hY_mean hY_bdd hY_var).1

private lemma smooth_budget_param_bounds {L R p δ S : ℝ} {T q : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hp1 : 1 < p) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : 0 ≤ S) :
    let ℓ : ℝ := Real.log (8 / δ)
    let Γ : ℝ := ℓ + (q : ℝ)
    let lam : ℝ := max (4 * L * R) ((S / Γ) ^ (1 / p))
    let η : ℝ := R / (128 * lam * Γ)
    0 < ℓ ∧ 1 < Γ ∧ 0 < Γ ∧ ℓ ≤ Γ ∧ 4 * L * R ≤ lam ∧ 0 < lam ∧ S ≤ lam ^ p * Γ ∧
      0 < η ∧ η ≤ 1 / (2 * L) ∧
      256 * R * lam * Γ / (T : ℝ) ≤
        1024 * L * R ^ 2 * (Γ / (T : ℝ)) + 256 * R * S ^ (1 / p) * Γ ^ ((p - 1) / p) / (T : ℝ) := by
  intro ℓ Γ lam η
  have hℓ_pos : 0 < ℓ := by linarith [two_lt_log_eight_div hδ0 hδ1]
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hΓ1 : 1 < Γ := by dsimp only [Γ]; linarith [two_lt_log_eight_div hδ0 hδ1]
  have hΓ_pos : 0 < Γ := zero_lt_one.trans hΓ1
  have h4LR : 4 * L * R ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) h4LR
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hS_le : S ≤ lam ^ p * Γ := by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hS hΓ_pos.le) _)
      (le_max_right (4 * L * R) ((S / Γ) ^ (1 / p))) hp0.le
    rw [← Real.rpow_mul (div_nonneg hS hΓ_pos.le), one_div_mul_cancel hp0.ne', Real.rpow_one] at h2
    exact (div_le_iff₀ hΓ_pos).mp h2
  have hηL : η ≤ 1 / (2 * L) := by
    calc η ≤ R / (128 * (4 * L * R) * Γ) := div_le_div_of_nonneg_left hR.le (by positivity)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4LR (by norm_num)) hΓ_pos.le)
      _ = 1 / (512 * L * Γ) := by field_simp [hR.ne', hL.ne', hΓ_pos.ne']; ring
      _ ≤ 1 / (2 * L) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hlam_sum : lam ≤ 4 * L * R + (S / Γ) ^ (1 / p) :=
    max_le (le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg hS hΓ_pos.le) _))
      (le_add_of_nonneg_left (by positivity))
  have hdet_rate : 256 * R * lam * Γ / (T : ℝ) ≤
      1024 * L * R ^ 2 * (Γ / (T : ℝ)) + 256 * R * S ^ (1 / p) * Γ ^ ((p - 1) / p) / (T : ℝ) := by
    calc 256 * R * lam * Γ / (T : ℝ) = (256 * R * lam) * (Γ / (T : ℝ)) := by ring
      _ ≤ (256 * R * (4 * L * R + (S / Γ) ^ (1 / p))) * (Γ / (T : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_sum (by positivity))
            (div_nonneg hΓ_pos.le (Nat.cast_nonneg T))
      _ = 1024 * L * R ^ 2 * (Γ / (T : ℝ)) +
            256 * R * S ^ (1 / p) * Γ ^ ((p - 1) / p) / (T : ℝ) := by
          rw [show 256 * R * (4 * L * R + (S / Γ) ^ (1 / p)) * (Γ / (T : ℝ)) =
            1024 * L * R ^ 2 * (Γ / (T : ℝ)) + 256 * R * ((S / Γ) ^ (1 / p) * Γ) / (T : ℝ) by ring,
            budget_rpow_split hS hΓ_pos hp0]; ring
  exact ⟨hℓ_pos, hΓ1, hΓ_pos, by dsimp only [Γ]; linarith, h4LR, hlam_pos, hS_le,
    div_pos hR (by positivity), hηL, hdet_rate⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma measurableSet_budget_target {f : E → ℝ} {x : ℕ → Ω → E} {xStar : E}
    {R C1 C2 : ℝ} {T : ℕ} (hf_cont : Continuous f)
    (hx_meas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (x k)) :
    MeasurableSet {ω | f (x T ω) - f xStar ≤ C1 ∧ C1 ≤ C2 ∧ ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * R} := by
  have hf_m : Measurable (fun ω ↦ f (x T ω) - f xStar) :=
    (hf_cont.comp_stronglyMeasurable ((hx_meas T le_rfl).mono (ℱ.le T))).measurable.sub
      measurable_const
  have hball_m : MeasurableSet {ω | ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * R} := by
    rw [show {ω | ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * R} =
      ⋂ k ∈ Finset.Iic T, {ω | ‖x k ω - xStar‖ ≤ 2 * R} by ext ω; simp [Finset.mem_Iic]]
    exact Finset.measurableSet_biInter (Finset.Iic T) fun k hk ↦ measurableSet_le
      (((hx_meas k (Finset.mem_Iic.mp hk)).sub stronglyMeasurable_const).norm.mono
        (ℱ.le k)).measurable measurable_const
  have hmid : MeasurableSet {ω : Ω | C1 ≤ C2} := by
    by_cases h : C1 ≤ C2 <;>
      simp only [h, Set.ofPred_true, Set.ofPred_false, MeasurableSet.univ, MeasurableSet.empty]
  exact (measurableSet_le hf_m measurable_const).inter (hmid.inter hball_m)

/-- **Corollary 1**: High-probability last-iterate convergence for
adversarially corrupted clipped SGD with linear decay under predictable conditional `p`-th moment
budgets `ν_k` satisfying `∑_{k < T} ν_k ≤ S` almost surely and at most `q` adversarial gradient
replacements. -/
theorem corrupted_clipped_sgd_budget_convergence
    {L R p δ S : ℝ} {T q : ℕ} {f : E → ℝ} {gradF : E → E} {xStar x₁ : E}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hL : 0 < L) (hmin : IsMinOn f Set.univ xStar) (hR : 0 < R) (hx₁ : ‖x₁ - xStar‖ ≤ R)
    (hT : 1 ≤ T) (hp1 : 1 < p) (hp2 : p ≤ 2) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : 0 ≤ S)
    {g gTilde : ℕ → Ω → E} {ν : ℕ → Ω → ℝ}
    (hg_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hgTilde_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (gTilde k))
    (hν_meas : ∀ k < T, StronglyMeasurable[ℱ k] (ν k))
    (hν_nonneg : ∀ k < T, ∀ᵐ ω ∂μ, 0 ≤ ν k ω)
    (hν_sum : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range T, ν k ω ≤ S)
    (hq_sum : ∀ᵐ ω ∂μ, {k : ℕ | k < T ∧ gTilde k ω ≠ g k ω}.ncard ≤ q) :
    let ℓ : ℝ := Real.log (8 / δ)
    let Γ : ℝ := ℓ + (q : ℝ)
    let lam : ℝ := max (4 * L * R) ((S / Γ) ^ (1 / p))
    let η : ℝ := R / (128 * lam * Γ)
    let x : ℕ → Ω → E := fun k ω ↦ corruptedClippedSgdIter x₁ (fun j ↦ gTilde j ω) η lam T k
    (∀ k < T, Integrable (fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ p) μ) →
    (∀ k < T, μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ gradF (x k ω)) →
    (∀ k < T, μ[fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ p | ℱ k] ≤ᵐ[μ] ν k) →
    1 - δ ≤ μ.real {ω |
      f (x T ω) - f xStar ≤ 256 * R * lam * Γ / (T : ℝ) ∧
      256 * R * lam * Γ / (T : ℝ) ≤
        1024 * L * R ^ 2 * (Γ / (T : ℝ)) +
          256 * R * S ^ (1 / p) * Γ ^ ((p - 1) / p) / (T : ℝ) ∧
      ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * R} := by
  intro ℓ Γ lam η x hg_int hg_mean hg_moment
  obtain ⟨hℓ_pos, hΓ1, hΓ_pos, hℓΓ, h4LR, hlam_pos, hS_le, hη_pos, hηL, hdet_rate⟩ :=
    smooth_budget_param_bounds (T := T) (q := q) hL hR hp1 hδ0 hδ1 hS
  let step := linearDecayStepSize η T; let v := weight step T
  let z : ℕ → Ω → E := fun k ω ↦ anchorSeq v (fun j ↦ x j ω) xStar k
  let P : ℕ → Ω → ℝ := fun k ω ↦ potential v (fun j ↦ z j ω) (fun j ↦ x j ω) k
  let A : ℕ → Ω → E := fun k ω ↦ coeffVec step v (fun j ↦ z j ω) (fun j ↦ x j ω) k
  have hx_meas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (x k) :=
    corrupted_iter_stronglyMeasurable hlam_pos.le hgTilde_meas
  have hz_meas := anchorSeq_stronglyMeasurable v x xStar hx_meas
  have hP_meas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (P k) := fun k hk ↦ by
    have heq : P k = v k • (2 : ℝ)⁻¹ • (fun ω ↦ ‖z k ω - x k ω‖ ^ 2) := by
      ext ω; simp only [P, potential_eq, bregmanHalfSq_def, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]; exact (((hz_meas k hk).sub (hx_meas k hk)).norm.pow 2).const_mul _ |>.const_mul _
  have hA_meas : ∀ k ≤ T, StronglyMeasurable[ℱ k] (A k) := fun k hk ↦ by
    have heq : A k = (step k * v k) • (z k - x k) := by ext ω; simp [A, coeffVec_def]
    rw [heq]; exact ((hz_meas k hk).sub (hx_meas k hk)).const_smul (step k * v k)
  have hE_meas := measurableSet_stopPrefixEvent x P xStar R T hx_meas hP_meas
  let e' : ℕ → Ω → E := fun k ↦
    (stopPrefixEvent x P xStar R T k).indicator (fun ω ↦ clip (g k ω) lam - gradF (x k ω))
  let b' : ℕ → Ω → E := fun k ↦ μ[e' k | ℱ k]
  let ξ' : ℕ → Ω → E := fun k ω ↦ e' k ω - b' k ω
  let ν' : ℕ → Ω → ℝ := fun k ↦ (stopPrefixEvent x P xStar R T k).indicator (ν k)
  have hcond_all : ∀ k, (hk : k < T) → _ := fun k hk ↦
    stopped_clipping_error_bounds hL hlam_pos h4LR hp1 hp2
      (hf_smooth.grad_eq_zero_of_isMin hmin) hf_smooth.lipschitz hf_smooth.continuous_grad
      (hx_meas k hk.le) (fun _ ↦ corrupted_iter_norm_sub_le hη_pos.le hlam_pos.le hx₁ k)
      (hE_meas k hk.le) (hg_meas k hk) (hg_int k hk) (hg_mean k hk)
      (hν_nonneg k hk) (hg_moment k hk)
  have hν'_sum : ∀ᵐ ω ∂μ, ∑ k ∈ Finset.range T, ν' k ω ≤ S := by
    have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun k hk ↦
      hν_nonneg k (Finset.mem_range.mp hk)
    filter_upwards [hall, hν_sum] with ω hω hsum
    exact (Finset.sum_le_sum fun k hk ↦ by
      by_cases hmem : ω ∈ stopPrefixEvent x P xStar R T k <;> simp [ν', hmem, hω k hk]).trans hsum
  have hQ_tail := nonneg_stopped_sum_tail_bound T ℓ hlam_pos hS hS_le
    (fun k hk ↦ (hcond_all k hk).1) (fun k hk ↦ (hcond_all k hk).2.2.2.2.1)
    (fun k hk ↦ (hcond_all k hk).2.2.2.2.2.1)
    (fun k hk ↦ (hν_meas k hk).indicator (hE_meas k hk.le))
    (fun k hk ↦ by
      filter_upwards [hν_nonneg k hk] with ω hω
      exact Set.indicator_nonneg (fun _ _ ↦ hω) ω) hν'_sum
  have hstep_pos : ∀ k < T, 0 < step k := fun k hk ↦ linearDecayStepSize_pos hη_pos hk
  have hstep_le : ∀ k < T, step k ≤ η := fun k _ ↦ linearDecayStepSize_le hη_pos.le T k
  obtain ⟨_, hv_pos, _⟩ := weight_pos_and_mono hT hstep_pos
  have hsqrt_wt := (linear_decay_weights (x := fun _ ↦ x₁) hη_pos hT hx₁).2.2.2.2.2
  let freedman_app := fun {C_c B_w : ℝ} (hC : 0 ≤ C_c) (hB : 0 ≤ B_w) {c : ℕ → ℝ}
      (hc : ∀ k < T, |c k| ≤ C_c) {w : ℕ → Ω → E}
      (hw_m : ∀ k < T, StronglyMeasurable[ℱ k] (w k)) (hw_b : ∀ k < T, ∀ ω, ‖w k ω‖ ≤ B_w) ↦
    freedman_stopped_inner_bound T hlam_pos hℓ_pos hΓ_pos hℓΓ hS_le hC hB hc hw_m hw_b
      (fun k hk ↦ (hcond_all k hk).2.1) (fun k hk ↦ (hcond_all k hk).2.2.2.1)
      (fun k hk ↦ (hcond_all k hk).2.2.2.2.2.2.2.2.2)
      (fun k hk ↦ (hcond_all k hk).2.2.2.2.2.2.2.1)
      (fun k hk ↦ (hcond_all k hk).2.2.2.2.2.2.2.2.1) hν'_sum
  let w_r : ℕ → Ω → E := fun k ↦ (stopPrefixEvent x P xStar R T k).indicator (x k - fun _ ↦ xStar)
  have hMr_tail : μ.real {ω | ∃ s ≤ T, 32 * η * R * lam * Γ <
      ∑ k ∈ Finset.range s, (-2 * step k) * ⟪w_r k ω, ξ' k ω⟫_ℝ} ≤ Real.exp (-ℓ) := by
    have h1 : μ.real {ω | ∃ s ≤ T, 8 * (2 * η) * (2 * R) * lam * Γ <
        ∑ k ∈ Finset.range s, (-2 * step k) * ⟪w_r k ω, ξ' k ω⟫_ℝ} ≤ Real.exp (-ℓ) :=
      freedman_app (by positivity : 0 ≤ 2 * η) (by positivity : 0 ≤ 2 * R)
        (c := fun k ↦ -2 * step k)
        (fun k hk ↦ by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (hstep_pos k hk)]
          exact mul_le_mul_of_nonneg_left (hstep_le k hk) zero_le_two)
        (fun k hk ↦ ((hx_meas k hk.le).sub stronglyMeasurable_const).indicator (hE_meas k hk.le))
        (fun k _ ω ↦ by
          dsimp only [w_r]
          by_cases hmem : ω ∈ stopPrefixEvent x P xStar R T k
          · rw [Set.indicator_of_mem hmem]; exact (hmem k le_rfl).1
          · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity)
    rwa [show 8 * (2 * η) * (2 * R) * lam * Γ = 32 * η * R * lam * Γ by ring] at h1
  let w_P : ℕ → Ω → E := fun k ↦ (stopPrefixEvent x P xStar R T k).indicator (A k)
  have hMP_tail : μ.real {ω | ∃ s ≤ T, 32 * η * R * lam * Γ / (T : ℝ) ^ 2 <
      ∑ k ∈ Finset.range s, (1 : ℝ) * ⟪w_P k ω, ξ' k ω⟫_ℝ} ≤ Real.exp (-ℓ) := by
    have h1 : μ.real {ω | ∃ s ≤ T, 8 * 1 * (4 * η * R / (T : ℝ) ^ 2) * lam * Γ <
        ∑ k ∈ Finset.range s, (1 : ℝ) * ⟪w_P k ω, ξ' k ω⟫_ℝ} ≤ Real.exp (-ℓ) :=
      freedman_app zero_le_one (by positivity : 0 ≤ 4 * η * R / (T : ℝ) ^ 2)
        (c := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ by norm_num)
        (fun k hk ↦ (hA_meas k hk.le).indicator (hE_meas k hk.le))
        (fun k hk ω ↦ by
          dsimp only [w_P]
          by_cases hmem : ω ∈ stopPrefixEvent x P xStar R T k
          · rw [Set.indicator_of_mem hmem]
            exact norm_coeffVec_le hk hη_pos hR.le (hstep_pos k hk) (hv_pos k hk.le)
              (hsqrt_wt k hk) (hmem k le_rfl).2
          · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity)
    rwa [show 8 * 1 * (4 * η * R / (T : ℝ) ^ 2) * lam * Γ =
      32 * η * R * lam * Γ / (T : ℝ) ^ 2 by ring] at h1
  let Good_ae : Set Ω := {ω | (∀ k < T, 0 ≤ ν k ω) ∧ (∑ k ∈ Finset.range T, ν k ω ≤ S) ∧
    ({k : ℕ | k < T ∧ gTilde k ω ≠ g k ω}.ncard ≤ q) ∧
    (∀ k < T, ‖b' k ω‖ ≤ 2 * ν' k ω * lam ^ (1 - p))}
  have hGood_ae : ∀ᵐ ω ∂μ, ω ∈ Good_ae := by
    have hν_all := (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun k hk ↦
      hν_nonneg k (Finset.mem_range.mp hk)
    have hb_all := (ae_ball_iff (Finset.countable_toSet (Finset.range T))).mpr fun k hk ↦
      (hcond_all k (Finset.mem_range.mp hk)).2.2.2.2.2.2.1
    filter_upwards [hν_all, hν_sum, hq_sum, hb_all] with ω h1 h2 h3 h4
    exact ⟨fun k hk ↦ h1 k (Finset.mem_range.mpr hk), h2, h3,
      fun k hk ↦ h4 k (Finset.mem_range.mpr hk)⟩
  let Target : Set Ω := {ω | f (x T ω) - f xStar ≤ 256 * R * lam * Γ / (T : ℝ) ∧
    256 * R * lam * Γ / (T : ℝ) ≤ 1024 * L * R ^ 2 * (Γ / (T : ℝ)) +
      256 * R * S ^ (1 / p) * Γ ^ ((p - 1) / p) / (T : ℝ) ∧ ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * R}
  have hTarget_compl_sub : Targetᶜ ⊆
      {ω | 4 * lam ^ 2 * Γ + 3 * lam ^ 2 * ℓ < ∑ k ∈ Finset.range T, ‖e' k ω‖ ^ 2} ∪
      {ω | ∃ s ≤ T, 32 * η * R * lam * Γ <
        ∑ k ∈ Finset.range s, (-2 * step k) * ⟪w_r k ω, ξ' k ω⟫_ℝ} ∪
      {ω | ∃ s ≤ T, 32 * η * R * lam * Γ / (T : ℝ) ^ 2 <
        ∑ k ∈ Finset.range s, (1 : ℝ) * ⟪w_P k ω, ξ' k ω⟫_ℝ} ∪ Good_aeᶜ := by
    intro ω hnot; by_contra hmem
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hmem
    rcases hmem with ⟨⟨⟨hQ_no, hr_no⟩, hP_no⟩, hgood_ω⟩
    obtain ⟨I, hI_card, hI_clean⟩ := ncard_lt_le_exists_finset hgood_ω.2.2.1
    have hQ' : ∑ k ∈ Finset.range T, (if pathGoodPrefix (fun j ↦ x j ω) (fun j ↦ P j ω) xStar R T k
        then ‖clip (g k ω) lam - gradF (x k ω)‖ ^ 2 else 0) ≤
        4 * lam ^ 2 * Γ + 3 * lam ^ 2 * ℓ := by
      have heq : ∑ k ∈ Finset.range T,
          (if pathGoodPrefix (fun j ↦ x j ω) (fun j ↦ P j ω) xStar R T k
            then ‖clip (g k ω) lam - gradF (x k ω)‖ ^ 2 else 0) =
          ∑ k ∈ Finset.range T, ‖e' k ω‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
        by_cases hk : ω ∈ stopPrefixEvent x P xStar R T k
        · have hk' : pathGoodPrefix (fun j ↦ x j ω) (fun j ↦ P j ω) xStar R T k := hk
          rw [ite_of_pos hk']; dsimp only [e']; rw [Set.indicator_of_mem hk]
        · have hk' : ¬ pathGoodPrefix (fun j ↦ x j ω) (fun j ↦ P j ω) xStar R T k := hk
          rw [ite_of_neg hk']; dsimp only [e']; rw [Set.indicator_of_notMem hk]; simp
      exact heq ▸ not_lt.mp hQ_no
    have hrpow_mul : lam ^ p * lam ^ (1 - p) = lam := by
      rw [← Real.rpow_add hlam_pos, add_sub_cancel, Real.rpow_one]
    have hpath := smooth_pathwise_induction hf_conv hf_smooth hL hmin hR hT hlam_pos h4LR
      hη_pos hηL hℓ_pos hΓ1 rfl hS_le hrpow_mul (Real.rpow_nonneg hlam_pos.le _) rfl
      (by dsimp only [x]; rw [corruptedClippedSgdIter_zero]; exact hx₁) rfl
      (fun k _ ↦ by dsimp only [x]; rw [corruptedClippedSgdIter_succ])
      (g := fun k ↦ g k ω) (gTilde := fun k ↦ gTilde k ω)
      (b' := fun k ↦ b' k ω) (ξ' := fun k ↦ ξ' k ω)
      (fun k _ hcond ↦ by
        have hm : ω ∈ stopPrefixEvent x P xStar R T k := hcond
        dsimp only [ξ', e']; rw [Set.indicator_of_mem hm]; abel)
      (fun k hk hcond ↦ by
        simpa only [ν', Set.indicator_of_mem (show ω ∈ stopPrefixEvent x P xStar R T k from hcond)]
          using hgood_ω.2.2.2 k hk)
      hgood_ω.1 hgood_ω.2.1 hI_card hI_clean hQ'
      (fun s hs ↦ by
        simpa only [w_r, Set.indicator_apply, Pi.sub_apply, stopPrefixEvent, Set.mem_ofPred_eq]
          using not_lt.mp fun hlt ↦ hr_no ⟨s, hs, hlt⟩)
      (fun s hs ↦ by
        simpa only [one_mul, w_P, Set.indicator_apply, stopPrefixEvent, Set.mem_ofPred_eq]
          using not_lt.mp fun hlt ↦ hP_no ⟨s, hs, hlt⟩)
    exact hnot ⟨hpath.2, hdet_rate, hpath.1⟩
  have hexp_δ : Real.exp (-ℓ) ≤ δ / 3 := by
    have : Real.exp (-ℓ) = δ / 8 := by
      dsimp only [ℓ]; rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0)]; field_simp
    linarith
  exact probReal_ge_of_compl_sub_four (measurableSet_budget_target hf_smooth.continuous hx_meas)
    hTarget_compl_sub (hQ_tail.trans hexp_δ) (hMr_tail.trans hexp_δ) (hMP_tail.trans hexp_δ)
    hGood_ae

/-- **Theorem 4**: High-probability last-iterate convergence for
adversarially corrupted clipped SGD with linear decay under uniform conditional `p`-th moment
bound `σ ^ p` and at most `q` causal adversarial replacements. -/
theorem corrupted_clipped_sgd_convergence
    {L R p σ δ : ℝ} {T q : ℕ} {f : E → ℝ} {gradF : E → E} {xStar x₁ : E}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hL : 0 < L) (hmin : IsMinOn f Set.univ xStar) (hR : 0 < R) (hx₁ : ‖x₁ - xStar‖ ≤ R)
    (hT : 1 ≤ T) (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {g gTilde : ℕ → Ω → E}
    (hg_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hgTilde_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (gTilde k))
    (hq_sum : ∀ᵐ ω ∂μ, {k : ℕ | k < T ∧ gTilde k ω ≠ g k ω}.ncard ≤ q) :
    let ℓ : ℝ := Real.log (8 / δ)
    let Γ : ℝ := ℓ + (q : ℝ)
    let lam : ℝ := max (4 * L * R) (σ * ((T : ℝ) / Γ) ^ (1 / p))
    let η : ℝ := R / (128 * lam * Γ)
    let x : ℕ → Ω → E := fun k ω ↦ corruptedClippedSgdIter x₁ (fun j ↦ gTilde j ω) η lam T k
    (∀ k < T, Integrable (fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ p) μ) →
    (∀ k < T, μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ gradF (x k ω)) →
    (∀ k < T, μ[fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ p | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ p) →
    1 - δ ≤ μ.real {ω |
      f (x T ω) - f xStar ≤ 256 * R * lam * Γ / (T : ℝ) ∧
      256 * R * lam * Γ / (T : ℝ) ≤
        1024 * L * R ^ 2 * ((ℓ + (q : ℝ)) / (T : ℝ)) +
          256 * σ * R * ((ℓ + (q : ℝ)) / (T : ℝ)) ^ ((p - 1) / p) ∧
      ∀ k ≤ T, ‖x k ω - xStar‖ ≤ 2 * R} := by
  intro ℓ Γ lam η x hg_int hg_mean hg_moment
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hΓ_pos : 0 < Real.log (8 / δ) + (q : ℝ) := by linarith [two_lt_log_eight_div hδ0 hδ1]
  have hS : 0 ≤ σ ^ p * (T : ℝ) := mul_nonneg (Real.rpow_nonneg hσ p) (Nat.cast_nonneg T)
  have hlam_eq : max (4 * L * R) (((σ ^ p * (T : ℝ)) / (Real.log (8 / δ) + (q : ℝ))) ^ (1 / p)) =
      max (4 * L * R) (σ * ((T : ℝ) / (Real.log (8 / δ) + (q : ℝ))) ^ (1 / p)) := by
    rw [mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hσ p)
      (div_nonneg (Nat.cast_nonneg T) hΓ_pos.le), ← Real.rpow_mul hσ,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hrate_eq : 256 * R * (σ ^ p * (T : ℝ)) ^ (1 / p) *
        (Real.log (8 / δ) + (q : ℝ)) ^ ((p - 1) / p) / (T : ℝ) =
      256 * σ * R * ((Real.log (8 / δ) + (q : ℝ)) / (T : ℝ)) ^ ((p - 1) / p) := by
    rw [mul_assoc (256 * R), mul_div_assoc (256 * R), sigma_rpow_split hσ hp0 hΓ_pos.le hT]; ring
  have hbud := corrupted_clipped_sgd_budget_convergence (μ := μ) hf_conv hf_smooth hL hmin hR hx₁
    hT hp1 hp2 hδ0 hδ1 hS hg_meas hgTilde_meas (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ Real.rpow_nonneg hσ p)
    (ae_of_all _ fun _ ↦ by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, le_rfl]) hq_sum
  dsimp only at hbud; dsimp only [x, η, lam, Γ, ℓ] at hg_int hg_mean hg_moment ⊢
  rw [hlam_eq, hrate_eq] at hbud
  exact hbud hg_int hg_mean hg_moment

/-- **Theorem 1**: High-probability last-iterate convergence for clipped SGD
with linear decay in the smooth convex uncorrupted setting under bounded central `p`-th moment
`σ ^ p`. -/
theorem clipped_sgd_convergence
    {L R p σ δ : ℝ} {T : ℕ} {f : E → ℝ} {gradF : E → E} {xStar x₁ : E}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_smooth : TauCeti.HasLipschitzGrad L f gradF)
    (hL : 0 < L) (hmin : IsMinOn f Set.univ xStar) (hR : 0 < R) (hx₁ : ‖x₁ - xStar‖ ≤ R)
    (hT : 1 ≤ T) (hp1 : 1 < p) (hp2 : p ≤ 2) (hσ : 0 ≤ σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {g : ℕ → Ω → E} (hg_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (g k)) :
    let ℓ : ℝ := Real.log (8 / δ)
    let lam : ℝ := max (4 * L * R) (σ * ((T : ℝ) / ℓ) ^ (1 / p))
    let η : ℝ := R / (128 * lam * ℓ)
    let x : ℕ → Ω → E := fun k ω ↦ clippedSgdIter x₁ (fun j ↦ g j ω) η lam T k
    (∀ k < T, Integrable (fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ p) μ) →
    (∀ k < T, μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ gradF (x k ω)) →
    (∀ k < T, μ[fun ω ↦ ‖g k ω - gradF (x k ω)‖ ^ p | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ p) →
    1 - δ ≤ μ.real {ω |
      f (x T ω) - f xStar ≤ 256 * R * lam * ℓ / (T : ℝ) ∧
      256 * R * lam * ℓ / (T : ℝ) ≤
        1024 * L * R ^ 2 * ℓ / (T : ℝ) + 256 * σ * R * (ℓ / (T : ℝ)) ^ ((p - 1) / p)} := by
  intro ℓ lam η x hg_int hg_mean hg_moment
  have hcor := corrupted_clipped_sgd_convergence (μ := μ) (q := 0) hf_conv hf_smooth hL hmin hR hx₁
    hT hp1 hp2 hσ hδ0 hδ1 hg_meas hg_meas (ae_of_all _ fun _ ↦ by simp)
  dsimp only at hcor; simp only [Nat.cast_zero, add_zero] at hcor
  refine (hcor hg_int hg_mean hg_moment).trans (measureReal_mono fun ω ⟨h1, h2, _⟩ ↦ ⟨h1, ?_⟩)
  simpa only [mul_div_assoc] using h2

end StochasticSmooth

end Papers.arxiv_2610_18555

end
