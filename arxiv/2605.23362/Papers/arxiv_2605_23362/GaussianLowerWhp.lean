module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghyun Lee, Sanghwa Kim, Yassir Jedra,
   Alexandre Proutière, Se-Young Yun, "Instance-Optimal Estimation with Multiple LLM Judges on a
   Budget", arXiv:2605.23362 (v1), https://arxiv.org/abs/2605.23362v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23362.LowerWhp

import PaperLib.InformationTheory.KullbackLeibler.Gaussian

/-!
# Gaussian Local High-Probability Lower Bound (Theorem F.5)

Formalizes Theorem F.5 (`\label{thm:lower-bound-whp-gaussian}`, `906Gaussian.tex:97-108`) of
`arXiv:2605.23362v1` under standard Lean axioms, reusing the optimal hard-instance lemma
(`infimum_hard_lt_two`, `infimum_hard_ge_two`), binary KL lower bound
(`binaryKLDiv_ge_mul_log_inv_sub_log_two`), and sequential KL decomposition
(`toReal_klDiv_runMeasure_le_of_coord_le`) together with the exact Gaussian KL identity
(`toReal_klDiv_gaussianReal_same_var`).

## Source correspondence

- `906Gaussian.tex`: `whpGaussianLowerConst1`,
  `whpGaussianLowerConst2`, `lower_bound_whp_gaussian`, and `lower_bound_whp_gaussian_exists`.

## Formalization notes

- Theorem F.5 (`\label{thm:lower-bound-whp-gaussian}`, `906Gaussian.tex:99`) states
  `δ ∈ (0, 1/2]`. At `δ = 1/2` with `p ≥ 2`, `log(1/δ) = log 2 > 0` makes the lower bound
  strictly positive, yet a zero-query estimator outputting `±ε_p` with equal probability `1/2`
  achieves error `≤ ε_p` with probability `1/2 = 1 - δ` across the entire `2 ε_p`-ball for any
  `ε_p > 0`. The formalization proves `lower_bound_whp_gaussian` for `δ ∈ (0, e⁻²]` (matching
  Theorem 5.1) and formalizes the `δ = 1/2` counterexample in
  `lower_bound_whp_gaussian_half_counterexample`.
-/

public section

namespace Papers.arxiv_2605_23362

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-- Explicit universal constant `C₁ = 9 > 0` in `lower_bound_whp_gaussian` for `1 ≤ p < 2`. -/
def whpGaussianLowerConst1 : ℝ := 9
lemma whpGaussianLowerConst1_def : whpGaussianLowerConst1 = 9 := by rfl
lemma whpGaussianLowerConst1_pos : 0 < whpGaussianLowerConst1 := by
  norm_num [whpGaussianLowerConst1]

/-- Explicit universal constant `C₂ = 9 > 0` in `lower_bound_whp_gaussian` for `2 ≤ p ≤ ∞`. -/
def whpGaussianLowerConst2 : ℝ := 9
lemma whpGaussianLowerConst2_def : whpGaussianLowerConst2 = 9 := by rfl
lemma whpGaussianLowerConst2_pos : 0 < whpGaussianLowerConst2 := by
  norm_num [whpGaussianLowerConst2]

private lemma norm_toLp_piSingle_gauss {K : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : Fin K) (a : ℝ) :
    ‖WithLp.toLp p (Pi.single k a : Fin K → ℝ)‖ = |a| := by
  rw [PiLp.toLp_single, PiLp.norm_single, Real.norm_eq_abs]

private lemma exp_neg_two_lt_half_gauss : Real.exp (-2) < 1 / 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h2 : (4 : ℝ) < Real.exp 2 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

private lemma log_two_lt_three_quarters_gauss : Real.log 2 < 3 / 4 := by
  have hexp : (8 / 3 : ℝ) ≤ Real.exp 1 :=
    (show (8 / 3 : ℝ) = ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) by
      simp [Finset.sum_range_succ]; norm_num) ▸ Real.sum_le_exp_of_nonneg zero_le_one 4
  have hpow : (2 : ℝ) ^ 4 < Real.exp 3 := by
    calc (2 : ℝ) ^ 4 < (8 / 3 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith

private lemma two_le_log_inv_gauss {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2))) :
    2 ≤ Real.log (1 / δ) := by
  have hle : Real.exp 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ.1, ← le_div_iff₀' (Real.exp_pos 2), one_div, ← Real.exp_neg]
    exact hδ.2
  simpa using Real.log_le_log (Real.exp_pos 2) hle

private lemma binaryKLDiv_antitone_left_gauss {a₁ a₂ b : ℝ} (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (ha₂b : a₂ ≤ b) (hb : b < 1) : binaryKLDiv a₂ b ≤ binaryKLDiv a₁ b := by
  rcases ha₁₂.eq_or_lt with rfl | hlt; · exact le_rfl
  have ha₂_pos : 0 < a₂ := ha₁.trans_lt hlt
  have ha₂_lt1 : a₂ < 1 := ha₂b.trans_lt hb
  have hb_pos : 0 < b := ha₂_pos.trans_le ha₂b
  have h1a₂_pos : 0 < 1 - a₂ := sub_pos.mpr ha₂_lt1
  have h1b_pos : 0 < 1 - b := sub_pos.mpr hb
  have hdiv1 : a₁ * Real.log (a₁ / b) = a₁ * Real.log (a₁ / a₂) + a₁ * Real.log (a₂ / b) := by
    rcases ha₁.eq_or_lt with rfl | ha₁_pos; · simp
    rw [← mul_add, ← Real.log_mul (div_pos ha₁_pos ha₂_pos).ne' (div_pos ha₂_pos hb_pos).ne',
      div_mul_div_cancel₀ ha₂_pos.ne']
  have hdiv2 : (1 - a₁) * Real.log ((1 - a₁) / (1 - b)) =
      (1 - a₁) * Real.log ((1 - a₁) / (1 - a₂)) + (1 - a₁) * Real.log ((1 - a₂) / (1 - b)) := by
    have h1a₁_pos : 0 < 1 - a₁ := by linarith
    rw [← mul_add, ← Real.log_mul (div_pos h1a₁_pos h1a₂_pos).ne'
      (div_pos h1a₂_pos h1b_pos).ne', div_mul_div_cancel₀ h1a₂_pos.ne']
  have hid : binaryKLDiv a₁ b - binaryKLDiv a₂ b =
      binaryKLDiv a₁ a₂ + (a₂ - a₁) * (Real.log ((1 - a₂) / (1 - b)) - Real.log (a₂ / b)) := by
    simp only [binaryKLDiv_def, hdiv1, hdiv2]; ring
  have hkl_nn := binaryKLDiv_nonneg ⟨ha₁, hlt.le.trans ha₂_lt1.le⟩ ⟨ha₂_pos, ha₂_lt1⟩
  have hlog1 : Real.log (a₂ / b) ≤ 0 :=
    Real.log_nonpos (div_nonneg ha₂_pos.le hb_pos.le) ((div_le_one hb_pos).mpr ha₂b)
  have hlog2 : 0 ≤ Real.log ((1 - a₂) / (1 - b)) :=
    Real.log_nonneg ((one_le_div h1b_pos).mpr (by linarith))
  linarith [add_nonneg hkl_nn
    (mul_nonneg (sub_nonneg.mpr ha₁₂) (sub_nonneg.mpr (hlog1.trans hlog2)))]

private lemma binaryKLDiv_mono_right_gauss {c b₁ b₂ : ℝ} (hc : 0 ≤ c) (hcb₁ : c ≤ b₁)
    (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ < 1) :
    binaryKLDiv c b₁ ≤ binaryKLDiv c b₂ := by
  have hb₂_pos : 0 < b₂ := hb₁.trans_le hb₁₂
  have h1b₁_pos : 0 < 1 - b₁ := sub_pos.mpr (hb₁₂.trans_lt hb₂)
  have h1b₂_pos : 0 < 1 - b₂ := sub_pos.mpr hb₂
  have h1c_nn : 0 ≤ 1 - c := by linarith
  have hdiff1 : c * Real.log (c / b₂) - c * Real.log (c / b₁) = c * Real.log (b₁ / b₂) := by
    rcases hc.eq_or_lt with rfl | hc_pos; · simp
    rw [Real.log_div hc_pos.ne' hb₂_pos.ne', Real.log_div hc_pos.ne' hb₁.ne',
      Real.log_div hb₁.ne' hb₂_pos.ne']; ring
  have hdiff2 : (1 - c) * Real.log ((1 - c) / (1 - b₂)) -
      (1 - c) * Real.log ((1 - c) / (1 - b₁)) = (1 - c) * Real.log ((1 - b₁) / (1 - b₂)) := by
    rcases h1c_nn.eq_or_lt with h1c0 | h1c_pos; · simp [← h1c0]
    rw [Real.log_div h1c_pos.ne' h1b₂_pos.ne', Real.log_div h1c_pos.ne' h1b₁_pos.ne',
      Real.log_div h1b₁_pos.ne' h1b₂_pos.ne']; ring
  have hlog_ge1 : 1 - b₂ / b₁ ≤ Real.log (b₁ / b₂) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hb₂_pos hb₁)
    rw [Real.log_div hb₂_pos.ne' hb₁.ne'] at h; rw [Real.log_div hb₁.ne' hb₂_pos.ne']; linarith
  have hlog_ge2 : 1 - (1 - b₂) / (1 - b₁) ≤ Real.log ((1 - b₁) / (1 - b₂)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos h1b₂_pos h1b₁_pos)
    rw [Real.log_div h1b₂_pos.ne' h1b₁_pos.ne'] at h
    rw [Real.log_div h1b₁_pos.ne' h1b₂_pos.ne']; linarith
  have hlin : c * (1 - b₂ / b₁) + (1 - c) * (1 - (1 - b₂) / (1 - b₁)) =
      (b₂ - b₁) * (b₁ - c) / (b₁ * (1 - b₁)) := by field_simp [hb₁.ne', h1b₁_pos.ne']; ring
  have hrhs_nn : 0 ≤ (b₂ - b₁) * (b₁ - c) / (b₁ * (1 - b₁)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hb₁₂) (sub_nonneg.mpr hcb₁)) (mul_pos hb₁ h1b₁_pos).le
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hlog_ge1 hc)
    (mul_le_mul_of_nonneg_left hlog_ge2 h1c_nn)
  simp only [binaryKLDiv_def]; linarith

private lemma binaryKLDiv_half_one_sub_le_event_gauss {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₂ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {E : Set Ω}
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2))) (hkl : klDiv P₁ P₂ ≠ ⊤)
    (hE : MeasurableSet E) (hP₁ : P₁.real E ≤ 1 / 2) (hP₂ : 1 - δ ≤ P₂.real E) :
    binaryKLDiv (1 / 2) (1 - δ) ≤ (klDiv P₁ P₂).toReal := by
  have hδ_half : δ < 1 / 2 := hδ.2.trans_lt exp_neg_two_lt_half_gauss
  have hP₂_lt1 : P₂.real E < 1 := by
    by_contra hge
    have hP₂_compl : P₂ Eᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top P₂ Eᶜ)).mp (by
      rw [probReal_compl_eq_one_sub hE, le_antisymm measureReal_le_one (not_lt.mp hge), sub_self])
    have hP₁_compl : P₁ Eᶜ = 0 := (klDiv_ne_top_iff.mp hkl).1 hP₂_compl
    have hP₁_eq1 : P₁.real E = 1 := by
      have hmr : P₁.real Eᶜ = 0 := by simp [measureReal_def, hP₁_compl]
      linarith [probReal_compl_eq_one_sub (μ := P₁) hE]
    linarith
  exact (binaryKLDiv_mono_right_gauss (by norm_num) (by linarith) (by linarith) hP₂ hP₂_lt1).trans
    ((binaryKLDiv_antitone_left_gauss measureReal_nonneg hP₁ (by linarith) hP₂_lt1).trans
      (binaryKLDiv_event_le_toReal_klDiv hE ⟨by linarith, hP₂_lt1⟩ hkl))

private lemma binaryKLDiv_one_sub_le_log_inv_gauss {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2))) :
    binaryKLDiv (1 - δ) δ ≤ Real.log (1 / δ) := by
  have hδ_half : δ < 1 / 2 := hδ.2.trans_lt exp_neg_two_lt_half_gauss
  have hlog : Real.log ((1 - δ) / δ) ≤ Real.log (1 / δ) := Real.log_le_log
    (div_pos (by linarith) hδ.1) (div_le_div_of_nonneg_right (by linarith [hδ.1]) hδ.1.le)
  rw [binaryKLDiv_def, sub_sub_cancel, show δ / (1 - δ) = ((1 - δ) / δ)⁻¹ by rw [inv_div],
    Real.log_inv, show (1 - δ) * Real.log ((1 - δ) / δ) + δ * (-Real.log ((1 - δ) / δ)) =
      (1 - 2 * δ) * Real.log ((1 - δ) / δ) by ring]
  exact (mul_le_mul (by linarith [hδ.1]) hlog
    (Real.log_nonneg ((one_le_div hδ.1).mpr (by linarith))) zero_le_one).trans_eq (one_mul _)

private lemma log_inv_le_eight_mul_binaryKLDiv_half_gauss {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2))) :
    Real.log (1 / δ) ≤ 8 * binaryKLDiv (1 / 2) (1 - δ) := by
  have hδ_Ioo : δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨hδ.1, hδ.2.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  have hlb := binaryKLDiv_ge_mul_log_inv_sub_log_two
    (u := 1 / 2) (by constructor <;> norm_num) hδ_Ioo
  linarith [two_le_log_inv_gauss hδ, log_two_lt_three_quarters_gauss]

private lemma measurableSet_ball_gauss {K J T : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (s' : Fin K → ℝ)
    (ε_p : ℝ) :
    MeasurableSet {ω : Hist K J T × (Fin K → ℝ) | ‖WithLp.toLp p (ω.2 - s')‖ ≤ ε_p} := by
  have hcont : Continuous (fun v : Fin K → ℝ ↦ ‖WithLp.toLp p (v - s')‖) :=
    continuous_norm.comp ((PiLp.continuous_toLp p _).comp (continuous_id.sub continuous_const))
  exact measurableSet_le (hcont.measurable.comp measurable_snd) measurable_const

private lemma disjoint_ball_pm_gauss {K J T : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] {s Δ : Fin K → ℝ}
    {ε_p : ℝ} (hε : 0 < ε_p) (hnorm : ‖WithLp.toLp p Δ‖ = (3 / 2) * ε_p) :
    Disjoint
      {ω : Hist K J T × (Fin K → ℝ) | ‖WithLp.toLp p (ω.2 - (s + Δ))‖ ≤ ε_p}
      {ω : Hist K J T × (Fin K → ℝ) | ‖WithLp.toLp p (ω.2 - (s - Δ))‖ ≤ ε_p} := by
  refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
  simp only [Set.mem_ofPred_eq] at h1 h2
  have hdiff : WithLp.toLp p ((2 : ℝ) • Δ) =
      WithLp.toLp p (ω.2 - (s - Δ)) - WithLp.toLp p (ω.2 - (s + Δ)) := by ext k; simp; ring
  have htri := norm_sub_le (WithLp.toLp p (ω.2 - (s - Δ))) (WithLp.toLp p (ω.2 - (s + Δ)))
  rw [← hdiff, show WithLp.toLp p ((2 : ℝ) • Δ) = (2 : ℝ) • WithLp.toLp p Δ from rfl,
    norm_smul, Real.norm_of_nonneg (by norm_num), hnorm] at htri
  linarith

private lemma klDiv_gaussian_pair_bound {K J T : ℕ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {B δ ε_p : ℝ} {s Δ : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {alg : SequentialAlgorithm K J T}
    (hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2))) (hσ_pos : ∀ k j, 0 < σ k j)
    (hε_pos : 0 < ε_p) (hΔ_norm : ‖WithLp.toLp p Δ‖ = (3 / 2) * ε_p)
    (halg : ∀ s' : Fin K → ℝ, ‖WithLp.toLp p (s' - s)‖ ≤ 2 * ε_p →
      IsGaussianBudgetEfficient alg s' σ c p B δ ε_p) :
    binaryKLDiv (1 / 2) (1 - δ) ≤ (1 / 2) * ∑ k : Fin K,
      (∑ j : Fin J, (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg (gaussianScoreEnv s σ))) /
        (σ k j) ^ 2) * (Δ k) ^ 2 := by
  let ν₀ := gaussianScoreEnv s σ
  let P₀ := runMeasure alg ν₀
  let E_pos : Set (Hist K J T × (Fin K → ℝ)) := {ω | ‖WithLp.toLp p (ω.2 - (s + Δ))‖ ≤ ε_p}
  let E_neg : Set (Hist K J T × (Fin K → ℝ)) := {ω | ‖WithLp.toLp p (ω.2 - (s - Δ))‖ ≤ ε_p}
  have hsum_le : P₀.real E_pos + P₀.real E_neg ≤ 1 := by
    rw [← measureReal_union (disjoint_ball_pm_gauss p hε_pos hΔ_norm)
      (measurableSet_ball_gauss p (s - Δ) ε_p)]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hchoice : ∃ Δ' : Fin K → ℝ,
      (∀ k, (Δ' k) ^ 2 = (Δ k) ^ 2) ∧ ‖WithLp.toLp p ((s + Δ') - s)‖ ≤ 2 * ε_p ∧
      P₀.real {ω : Hist K J T × (Fin K → ℝ) | ‖WithLp.toLp p (ω.2 - (s + Δ'))‖ ≤ ε_p} ≤ 1 / 2 := by
    by_cases hp : P₀.real E_pos ≤ 1 / 2
    · exact ⟨Δ, fun _ ↦ rfl, by rw [add_sub_cancel_left, hΔ_norm]; linarith, hp⟩
    · refine ⟨-Δ, fun k ↦ by simp, ?_, ?_⟩
      · rw [add_sub_cancel_left, show ‖WithLp.toLp p (-Δ)‖ = ‖WithLp.toLp p Δ‖ from
          norm_neg (WithLp.toLp p Δ), hΔ_norm]; linarith
      · rw [← sub_eq_add_neg]; exact (by linarith : P₀.real E_neg ≤ 1 / 2)
  rcases hchoice with ⟨Δ', hΔ'_sq, hΔ'_ball, hP₀_le⟩
  let ν' := gaussianScoreEnv (s + Δ') σ
  have hP'_ge : 1 - δ ≤
      (runMeasure alg ν').real {ω | ‖WithLp.toLp p (ω.2 - (s + Δ'))‖ ≤ ε_p} :=
    (isEnvBudgetEfficient_iff.mp (isGaussianBudgetEfficient_iff.mp (halg (s + Δ') hΔ'_ball))).1
  have hv_ne : ∀ k j, (⟨(σ k j) ^ 2, sq_nonneg (σ k j)⟩ : ℝ≥0) ≠ 0 := fun k j h ↦
    pow_ne_zero 2 (hσ_pos k j).ne' (congrArg NNReal.toReal h)
  have hkl_coord : ∀ k j, klDiv (ν₀ k j) (ν' k j) ≠ ⊤ := fun k j ↦ by
    dsimp only [ν₀, ν']; rw [gaussianScoreEnv_apply, gaussianScoreEnv_apply]
    exact klDiv_gaussianReal_ne_top (hv_ne k j) (hv_ne k j)
  have hkl_le := binaryKLDiv_half_one_sub_le_event_gauss hδ (klDiv_runMeasure_ne_top alg hkl_coord)
    (measurableSet_ball_gauss p (s + Δ') ε_p) hP₀_le hP'_ge
  have hrun_le := toReal_klDiv_runMeasure_le_of_coord_le alg (σ := σ) (Δ := Δ')
    (C := 1 / 2) hkl_coord fun k j ↦ by
      dsimp only [ν₀, ν']
      rw [gaussianScoreEnv_apply, gaussianScoreEnv_apply,
        toReal_klDiv_gaussianReal_same_var (s k) ((s + Δ') k) (hv_ne k j)]
      simp only [Pi.add_apply, sub_add_cancel_left, neg_sq]
      change Δ' k ^ 2 / (2 * (σ k j) ^ 2) ≤ 1 / 2 * Δ' k ^ 2 / (σ k j) ^ 2
      exact le_of_eq (by ring)
  refine hkl_le.trans (hrun_le.trans_eq ?_)
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [hΔ'_sq k]

/-- **Theorem F.5 (`\label{thm:lower-bound-whp-gaussian}`, `906Gaussian.tex:97-108`)**:
high-probability local minimax lower bound under Gaussian scores for any `(B, δ, ℓ_p)`-budget
efficient algorithm with `δ ∈ (0, e⁻²]` across the `2 ε_p`-neighborhood of `s`, with explicit
universal constants `whpGaussianLowerConst1 = whpGaussianLowerConst2 = 9`. -/
theorem lower_bound_whp_gaussian {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {B δ ε_p : ℝ} {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
    {alg : SequentialAlgorithm K J T}
    (hB : 0 < B) (hδ : δ ∈ Ioc (0 : ℝ) (Real.exp (-2)))
    (hσ_pos : ∀ k j, 0 < σ k j) (hc : ∀ j, 0 < c j) (hε_pos : 0 < ε_p)
    (halg : ∀ s' : Fin K → ℝ, ‖WithLp.toLp p (s' - s)‖ ≤ 2 * ε_p →
      IsGaussianBudgetEfficient alg s' σ c p B δ ε_p) :
    (p < 2 → √(binaryKLDiv (1 - δ) δ / (whpGaussianLowerConst1 * B) *
      optimalAllocObj (dualWhpIndex p) σ c) ≤ ε_p) ∧
    (2 ≤ p → √(Real.log (1 / δ) / (whpGaussianLowerConst2 * B) *
      optimalAllocObj ⊤ σ c) ≤ ε_p) := by
  let ν₀ := gaussianScoreEnv s σ
  have hs_ball : ‖WithLp.toLp p (s - s)‖ ≤ 2 * ε_p := by
    rw [sub_self, show WithLp.toLp p (0 : Fin K → ℝ) = 0 from rfl, norm_zero]; positivity
  have hbudget : ∑ k : Fin K, ∑ j : Fin J,
      c j * (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν₀)) ≤ B :=
    expected_pullCount_cost_pairs_le_of_ae_runMeasure
      (isEnvBudgetEfficient_iff.mp (isGaussianBudgetEfficient_iff.mp (halg s hs_ball))).2
  let w : Fin K → ℝ := fun k ↦ ∑ j : Fin J,
    (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν₀)) / (σ k j) ^ 2
  have hδ_half : δ < 1 / 2 := hδ.2.trans_lt exp_neg_two_lt_half_gauss
  have hbkl_pos : 0 < binaryKLDiv (1 / 2) (1 - δ) :=
    (binaryKLDiv_pos_iff (by constructor <;> norm_num) ⟨by linarith, by linarith [hδ.1]⟩).mpr
      (by linarith)
  have hcoord : ∀ k : Fin K, binaryKLDiv (1 / 2) (1 - δ) ≤
      (1 / 2) * (9 / 4 * ε_p ^ 2 * w k) := fun k ↦ by
    have hsingle := klDiv_gaussian_pair_bound (Δ := Pi.single k ((3 / 2 : ℝ) * ε_p))
      hδ hσ_pos hε_pos (by rw [norm_toLp_piSingle_gauss, abs_of_pos (by positivity)]) halg
    have hsum_k : ∑ k' : Fin K,
        w k' * (Pi.single k ((3 / 2 : ℝ) * ε_p) : Fin K → ℝ) k' ^ 2 =
          9 / 4 * ε_p ^ 2 * w k := by
      rw [Finset.sum_eq_single k]; · simp; ring
      · intro k' _ hk'; simp [hk']
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rwa [hsum_k] at hsingle
  refine ⟨fun hp2 ↦ ?_, fun hp2 ↦ ?_⟩
  · have hw_pos : ∀ k, 0 < w k := fun k ↦
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦
        div_nonneg (integral_pullCount_nonneg _ k j) (sq_nonneg _)) fun h0 ↦ by
        have hk := hcoord k
        rw [← h0, mul_zero, mul_zero] at hk
        linarith
    let ε' : ℝ := (3 / 4) * ε_p
    obtain ⟨_, hΔ_norm, _, hΔ_eq⟩ :=
      infimum_hard_lt_two (Fact.out : 1 ≤ p) hp2 hw_pos s (by positivity : 0 < ε')
    set r : ℝ := p.toReal
    set S : ℝ := ∑ k : Fin K, (w k) ^ (-(r / (2 - r)))
    set Δ : Fin K → ℝ := fun k ↦ 2 * ε' * (w k) ^ (-(1 / (2 - r))) / S ^ (1 / r)
    have hpair := klDiv_gaussian_pair_bound (Δ := Δ) hδ hσ_pos hε_pos
      (hΔ_norm.trans (by dsimp [ε']; ring)) halg
    rw [hΔ_eq] at hpair
    have hp_top : p ≠ ⊤ := ne_of_lt (hp2.trans_le le_top)
    have hr1 : 1 ≤ r := by simpa [r] using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    have hr2 : r < 2 := by simpa [r] using ENNReal.toReal_strict_mono (by simp) hp2
    have hr_pos : 0 < r := by linarith
    have h2r_pos : 0 < 2 - r := sub_pos.mpr hr2
    let q : ℝ := 2 * r / (2 - r)
    have hq_ge2 : 2 ≤ q := by dsimp [q]; rw [le_div_iff₀ h2r_pos]; linarith
    have hdual_ge1 : 1 ≤ dualWhpIndex p := by
      rw [dualWhpIndex_def]; exact ENNReal.one_le_ofReal.mpr (by linarith)
    have hdual_top : dualWhpIndex p ≠ ⊤ := by
      rw [dualWhpIndex_def]; exact ENNReal.ofReal_ne_top
    have hdual_toReal : (dualWhpIndex p).toReal = q := by
      rw [dualWhpIndex_def, ENNReal.toReal_ofReal (by positivity)]
    let ω : Fin K → Fin J → ℝ := fun k j ↦
      c j * (∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν₀)) / B
    have hω_pos : ∀ k, ∃ j, 0 < ω k j := fun k ↦ by
      by_contra hno; push Not at hno
      have hle0 : w k ≤ 0 := (Finset.sum_eq_zero fun j _ ↦ by
        have h0 : ω k j = 0 := le_antisymm (hno j)
          (div_nonneg (mul_nonneg (hc j).le (integral_pullCount_nonneg _ k j)) hB.le)
        have hi0 : ∫ h, (pullCount h k j : ℝ) ∂(trajMeasure alg ν₀) = 0 := by
          simpa [ω, (hc j).ne', hB.ne'] using h0
        rw [hi0, zero_div]).le
      exact (hw_pos k).not_ge hle0
    have hinfo_eq : ∀ k, queryInfo σ c ω k = w k / B := fun k ↦ by
      rw [queryInfo_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [ω]; field_simp [(hc j).ne', hB.ne']
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hw_pos k) _) Finset.univ_nonempty
    have halloc_eq : allocObjective (dualWhpIndex p) σ c ω = B * S ^ ((2 - r) / r) := by
      rw [allocObjective_eq_rpow_sum hdual_ge1 hdual_top
        (fun k ↦ by rw [hinfo_eq k]; exact div_nonneg (hw_pos k).le hB.le), hdual_toReal]
      have hterm : ∀ k : Fin K, (queryInfo σ c ω k) ^ (-q / 2) =
          B ^ (r / (2 - r)) * (w k) ^ (-(r / (2 - r))) := fun k ↦ by
        rw [hinfo_eq k, div_eq_mul_inv, Real.mul_rpow (hw_pos k).le (inv_nonneg.mpr hB.le),
          Real.inv_rpow hB.le, ← Real.rpow_neg hB.le, mul_comm]
        congr 1 <;> congr 1 <;> [dsimp [q] ; dsimp [q]] <;> field_simp
      simp_rw [hterm, ← Finset.mul_sum]
      change (B ^ (r / (2 - r)) * S) ^ (2 / q) = B * S ^ ((2 - r) / r)
      rw [Real.mul_rpow (Real.rpow_nonneg hB.le _) hS_pos.le, ← Real.rpow_mul hB.le,
        show r / (2 - r) * (2 / q) = 1 by dsimp [q]; field_simp, Real.rpow_one,
        show 2 / q = (2 - r) / r by dsimp [q]; field_simp]
    have hopt_div : optimalAllocObj (dualWhpIndex p) σ c / B ≤ S ^ ((2 - r) / r) :=
      (div_le_iff₀ hB).mpr <| by
        rw [mul_comm, ← halloc_eq]
        exact @optimalAllocObj_le_allocObjective K J _ _ (dualWhpIndex p) ⟨hdual_ge1⟩ σ c ω
          hσ_pos hc (mem_knapsackSimplex_iff.mpr ⟨fun k j ↦
            div_nonneg (mul_nonneg (hc j).le (integral_pullCount_nonneg _ k j)) hB.le,
            by simp_rw [ω, ← Finset.sum_div]; exact (div_le_one hB).mpr hbudget⟩) hω_pos
    have hS_pow_pos : 0 < S ^ ((2 - r) / r) := Real.rpow_pos_of_pos hS_pos _
    have hkl_mul : binaryKLDiv (1 / 2) (1 - δ) * S ^ ((2 - r) / r) ≤
        (1 / 2) * (9 / 4 * ε_p ^ 2) := (le_div_iff₀ hS_pow_pos).mp <|
      hpair.trans_eq (by rw [show 4 * ε' ^ 2 = 9 / 4 * ε_p ^ 2 by dsimp [ε']; ring, mul_div_assoc'])
    have h1 := mul_le_mul ((binaryKLDiv_one_sub_le_log_inv_gauss hδ).trans
        (log_inv_le_eight_mul_binaryKLDiv_half_gauss hδ)) hopt_div
      (div_nonneg (optimalAllocObj_pos _ hσ_pos hc).le hB.le) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hkl_mul (by norm_num : (0 : ℝ) ≤ 8)
    have hmain : binaryKLDiv (1 - δ) δ * (optimalAllocObj (dualWhpIndex p) σ c / B) ≤
        whpGaussianLowerConst1 * ε_p ^ 2 := by
      rw [whpGaussianLowerConst1_def]; nlinarith [sq_nonneg ε_p]
    refine Real.sqrt_le_iff.mpr ⟨hε_pos.le, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos whpGaussianLowerConst1_pos hB)]
    have hmainB := mul_le_mul_of_nonneg_right hmain hB.le
    rw [mul_assoc, div_mul_cancel₀ _ hB.ne'] at hmainB
    linarith [show whpGaussianLowerConst1 * ε_p ^ 2 * B =
      ε_p ^ 2 * (whpGaussianLowerConst1 * B) by ring]
  · have hsum_gw : ∑ k : Fin K, minCostVar σ c k * w k ≤ B := hbudget.trans' <| by
      simp_rw [w, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [← mul_div_assoc, mul_comm (minCostVar σ c k), mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (sq_pos_of_pos (hσ_pos k j))).mpr (minCostVar_le σ c k j))
        (integral_pullCount_nonneg _ k j)
    have hsum_ineq : Real.log (1 / δ) * optimalAllocObj ⊤ σ c ≤
        whpGaussianLowerConst2 * ε_p ^ 2 * B := by
      have h1 : (8 * binaryKLDiv (1 / 2) (1 - δ)) * ∑ k : Fin K, minCostVar σ c k ≤
          9 * ε_p ^ 2 * ∑ k : Fin K, minCostVar σ c k * w k := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [mul_comm _ (minCostVar σ c k), ← mul_assoc _ (minCostVar σ c k),
          mul_comm _ (minCostVar σ c k), mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith [hcoord k]) (minCostVar_pos hσ_pos hc k).le
      have h2 := (mul_le_mul_of_nonneg_right (log_inv_le_eight_mul_binaryKLDiv_half_gauss hδ)
        (Finset.sum_nonneg fun k _ ↦ (minCostVar_pos hσ_pos hc k).le)).trans
        (h1.trans (mul_le_mul_of_nonneg_left hsum_gw (by positivity)))
      rw [optimalAllocObj_top, whpGaussianLowerConst2_def]
      exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε_p]) hB.le)
    refine Real.sqrt_le_iff.mpr ⟨hε_pos.le, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos whpGaussianLowerConst2_pos hB)]
    linarith [show whpGaussianLowerConst2 * ε_p ^ 2 * B =
      ε_p ^ 2 * (whpGaussianLowerConst2 * B) by ring]

/-- Existential-constant form of Theorem F.5 (`\label{thm:lower-bound-whp-gaussian}`,
`906Gaussian.tex:97-108`) for `δ ∈ (0, e⁻²]`. -/
theorem lower_bound_whp_gaussian_exists :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ {K J T : ℕ} [NeZero K] [NeZero J] {p : ℝ≥0∞} [Fact (1 ≤ p)]
        {B δ ε_p : ℝ} {s : Fin K → ℝ} {σ : Fin K → Fin J → ℝ} {c : Fin J → ℝ}
        {alg : SequentialAlgorithm K J T},
        0 < B → δ ∈ Ioc (0 : ℝ) (Real.exp (-2)) → (∀ k j, 0 < σ k j) → (∀ j, 0 < c j) →
        0 < ε_p →
        (∀ s' : Fin K → ℝ, ‖WithLp.toLp p (s' - s)‖ ≤ 2 * ε_p →
          IsGaussianBudgetEfficient alg s' σ c p B δ ε_p) →
        (p < 2 → √(binaryKLDiv (1 - δ) δ / (C₁ * B) *
          optimalAllocObj (dualWhpIndex p) σ c) ≤ ε_p) ∧
        (2 ≤ p → √(Real.log (1 / δ) / (C₂ * B) *
          optimalAllocObj ⊤ σ c) ≤ ε_p) :=
  ⟨whpGaussianLowerConst1, whpGaussianLowerConst1_pos,
    whpGaussianLowerConst2, whpGaussianLowerConst2_pos, lower_bound_whp_gaussian⟩

/-- **Counterexample for Theorem F.5 (`\label{thm:lower-bound-whp-gaussian}`, `δ = 1/2`)**:
for any `p ≥ 2` and any candidate constant `C₂ > 0`, at `K = 1, J = 1, B = 1, δ = 1/2, s = 0`,
`σ = 1, c = 1`, setting `ε_p = √(log 2 / C₂) / 2 > 0` and running the zero-query randomized
estimator returning `±ε_p` with probability `1/2` each gives `(1, 1/2, ℓ_p)`-budget efficiency
across the entire `2 ε_p`-ball while violating `√(log(1/δ) / (C₂ * B) * 𝒜_∞*(σ, c)) ≤ ε_p`. -/
theorem lower_bound_whp_gaussian_half_counterexample {p : ℝ≥0∞} [Fact (1 ≤ p)] (_hp : 2 ≤ p) :
    let K : ℕ := 1
    let J : ℕ := 1
    let B : ℝ := 1
    let δ : ℝ := 1 / 2
    let s : Fin K → ℝ := fun _ ↦ 0
    let σ : Fin K → Fin J → ℝ := fun _ _ ↦ 1
    let c : Fin J → ℝ := fun _ ↦ 1
    δ ∈ Ioc (0 : ℝ) (1 / 2) ∧
      ∀ C₂ > (0 : ℝ), ∃ ε_p > (0 : ℝ), ∃ T : ℕ, ∃ alg : SequentialAlgorithm K J T,
        (∀ s' : Fin K → ℝ, ‖WithLp.toLp p (s' - s)‖ ≤ 2 * ε_p →
          IsGaussianBudgetEfficient alg s' σ c p B δ ε_p) ∧
        ¬ (√(Real.log (1 / δ) / (C₂ * B) * optimalAllocObj ⊤ σ c) ≤ ε_p) := by
  intro K J B δ s σ c
  refine ⟨⟨by norm_num [δ], le_rfl⟩, fun C₂ hC₂ ↦ ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_pos : 0 < √(Real.log 2 / C₂) := Real.sqrt_pos.mpr (div_pos hlog2_pos hC₂)
  let ε_p : ℝ := √(Real.log 2 / C₂) / 2
  have hε_pos : 0 < ε_p := div_pos hsqrt_pos two_pos
  let μ_est : Measure (Fin K → ℝ) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac (fun _ ↦ -ε_p) + (2⁻¹ : ℝ≥0) • Measure.dirac (fun _ ↦ ε_p)
  have hμ_prob : IsProbabilityMeasure μ_est := ⟨by
    dsimp [μ_est]
    simp only [add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one,
      ← ENNReal.coe_add]
    norm_num⟩
  let alg : SequentialAlgorithm K J 0 :=
    { policy t := Fin.elim0 t
      isMarkovPolicy t := Fin.elim0 t
      estimator := Kernel.const (Hist K J 0) μ_est
      isMarkovEstimator := ⟨fun _ ↦ hμ_prob⟩ }
  refine ⟨ε_p, hε_pos, 0, alg, fun s' hs' ↦ ?_, ?_⟩
  · rw [isGaussianBudgetEfficient_iff, isEnvBudgetEfficient_iff]
    have hrun : runMeasure alg (gaussianScoreEnv s' σ) =
        (Measure.dirac (Fin.elim0 : Hist K J 0)).prod μ_est := by
      rw [runMeasure_def, trajMeasure_def, trajPrefixMeasure_zero]
      exact Measure.compProd_const
    refine ⟨?_, ?_⟩
    · let S : Set (Fin K → ℝ) := {v | ‖WithLp.toLp p (v - s')‖ ≤ ε_p}
      have hS_meas : MeasurableSet S := measurableSet_le
        ((continuous_norm.comp ((PiLp.continuous_toLp p _).comp
          (continuous_id.sub continuous_const))).measurable) measurable_const
      have hpre : {ω : Hist K J 0 × (Fin K → ℝ) | ‖WithLp.toLp p (ω.2 - s')‖ ≤ ε_p} =
          Set.univ ×ˢ S := by ext ω; simp [S]
      rw [hrun, measureReal_def, hpre, Measure.prod_prod, measure_univ, one_mul]
      have hnorm_fin1 : ∀ x : ℝ, ‖WithLp.toLp p (fun _ : Fin K ↦ x)‖ = |x| := fun x ↦ by
        have hsingle : (fun _ : Fin K ↦ x) = Pi.single (0 : Fin K) x := by
          ext k; simp [Fin.eq_zero k]
        rw [hsingle, norm_toLp_piSingle_gauss]
      have hs'_le : |s' 0| ≤ 2 * ε_p := by
        have h1 : ‖WithLp.toLp p (s' - s)‖ = |s' 0| := by
          rw [show s' - s = fun _ : Fin K ↦ s' 0 by ext k; simp [s, Fin.eq_zero k], hnorm_fin1]
        linarith
      have hmem : (fun _ : Fin K ↦ ε_p) ∈ S ∨ (fun _ : Fin K ↦ -ε_p) ∈ S := by
        rcases le_total 0 (s' 0) with hs_nn | hs_np
        · left
          have h1 : (fun _ : Fin K ↦ ε_p) - s' = fun _ : Fin K ↦ ε_p - s' 0 := by
            ext k; simp [Fin.eq_zero k]
          simp only [S, mem_ofPred_eq, h1, hnorm_fin1]
          have hs'_le' : s' 0 ≤ 2 * ε_p := (abs_of_nonneg hs_nn) ▸ hs'_le
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · right
          have h1 : (fun _ : Fin K ↦ -ε_p) - s' = fun _ : Fin K ↦ -ε_p - s' 0 := by
            ext k; simp [Fin.eq_zero k]
          simp only [S, mem_ofPred_eq, h1, hnorm_fin1]
          have hs'_ge : -(2 * ε_p) ≤ s' 0 := by
            have hs'_le' : -(s' 0) ≤ 2 * ε_p := (abs_of_nonpos hs_np) ▸ hs'_le
            linarith
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hmass : (2⁻¹ : ℝ≥0∞) ≤ μ_est S := by
        dsimp [μ_est]; rw [add_apply]
        rcases hmem with hpos | hneg
        · refine le_trans ?_ le_add_self
          have hd : Measure.dirac (fun _ : Fin K ↦ ε_p) S = 1 :=
            (Measure.dirac_apply' _ hS_meas).trans (Set.indicator_of_mem hpos _)
          rw [smul_apply, hd, ENNReal.smul_def, smul_eq_mul, mul_one]; norm_num
        · refine le_trans ?_ le_self_add
          have hd : Measure.dirac (fun _ : Fin K ↦ -ε_p) S = 1 :=
            (Measure.dirac_apply' _ hS_meas).trans (Set.indicator_of_mem hneg _)
          rw [smul_apply, hd, ENNReal.smul_def, smul_eq_mul, mul_one]; norm_num
      have hle_toReal := ENNReal.toReal_mono (measure_ne_top μ_est S) hmass
      have h2inv : ((2⁻¹ : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
      rw [h2inv] at hle_toReal; norm_num [δ]; exact hle_toReal
    · exact Filter.Eventually.of_forall fun ω ↦ by simp [totalCost_zero, B]
  · have hopt : optimalAllocObj ⊤ σ c = 1 := by
      rw [optimalAllocObj_top, Fin.sum_univ_one, minCostVar_def,
        Subsingleton.elim (optimalJudge σ c 0) 0]
      norm_num [σ, c]
    rw [hopt, show 1 / δ = 2 by norm_num [δ], mul_one, mul_one]
    exact not_le.mpr (by dsimp [ε_p]; linarith)

end Papers.arxiv_2605_23362
