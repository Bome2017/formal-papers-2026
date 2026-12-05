module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhe Wang, Hung-Hsu Chou, "Stability of
   Low-Rank Implicit Regularization in Perturbed Deep Matrix Factorization", arXiv:2605.28613,
   https://arxiv.org/abs/2605.28613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28613.JointWitnessBase
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Plateau and Approximation Regimes for Joint Witness (`arXiv:2605.28613`)

Proves the unsimplified (`N = 2, 3`) and simplified (`N = 2, 3`) plateau, spectral-time,
perturbation, and low-rank approximation bounds for any symmetric `(What, E)` witness with
`sortedEig hWhat = ![300, 225, 3 / 2]` and `sortedEig hWtilde = ![300, 225, 2]`.
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Filter Topology

namespace Papers.arxiv_2605_28613

private lemma log_64_lt : Real.log 64 < 42 / 10 := by
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]

/-! ### 1. Unsimplified `N = 2` Regime (`k₂ = 10000`) -/

private lemma N2_unsimp_gap_and_stars {lamNext : ℝ} (hlo : 3 / 2 ≤ lamNext) (hhi : lamNext ≤ 2) :
    (1 / kappaBound (1 / 8) (1 / 20000) 225 300) * (bFun (1 / 5) 300 - bFun (1 / 5) 225) ≤
        300 - 225 ∧ 1 / 5 < alphaStarRepaired 225 lamNext (1 / 8) (1 / 4) ∧
      1 / 20000 < etaStarRepaired 225 lamNext (1 / 8) (1 / 4) (1 / 5) := by
  have hb300 : bFun (1 / 5) 300 = 50 := by
    rw [bFun_def, show (300 : ℝ) / 3 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hs75_lo : (43 : ℝ) < 5 * Real.sqrt 75 := by
    nlinarith [Real.sqrt_nonneg 75, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 75)]
  have hs75_hi : 5 * Real.sqrt 75 < 44 := by
    nlinarith [Real.sqrt_nonneg 75, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 75)]
  have hb225 : bFun (1 / 5) 225 = 44 := by
    rw [bFun_def, show Real.sqrt (225 / 3) * (1 / ((1 : ℝ) / 5)) = 5 * Real.sqrt 75 by
      rw [show (225 : ℝ) / 3 = 75 by norm_num]; ring]
    have h43 : ((44 : ℤ) : ℝ) - 1 = 43 := by norm_num
    have h44 : ((44 : ℤ) : ℝ) = 44 := by norm_num
    exact_mod_cast Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hκ : 9 / 10 < kappaBound (1 / 8) (1 / 20000) 225 300 := by
    rw [kappaBound_def]
    have hlog_neg : Real.log (1 - 2 / 3 * (1 / 20000) * 300) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    have hlog_le : |Real.log (1 - 2 / 3 * (1 / 20000) * 300)| ≤ 1 / 99 := by
      rw [show (2 : ℝ) / 3 * (1 / 20000) * 300 = 1 / 100 by norm_num]
      rw [abs_of_neg (Real.log_neg (by norm_num) (by norm_num)), ← Real.log_inv,
        show (1 - 1 / 100 : ℝ)⁻¹ = 100 / 99 by norm_num]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)]
    have hsq_le : (Real.log (1 - 2 / 3 * (1 / 20000) * 300)) ^ 2 ≤ (1 / 99) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlog_le 2
    have hden_pos : 0 < 3 * (1 - 2 / 3 * (1 / 20000) * 225) *
        (Real.log (1 - 2 / 3 * (1 / 20000) * 300)) ^ 2 := by
      have hne : Real.log (1 - 2 / 3 * (1 / 20000) * 300) ≠ 0 := hlog_neg.ne; positivity
    have hden_le : 3 * (1 - 2 / 3 * (1 / 20000) * 225) *
        (Real.log (1 - 2 / 3 * (1 / 20000) * 300)) ^ 2 ≤ 3 * 1 * (1 / 99) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by norm_num) (by norm_num)) hsq_le
        (sq_nonneg _) (by norm_num)
    refine (lt_div_iff₀ hden_pos).mpr ?_; nlinarith [kEps_eighth_bounds.1]
  have hgap : (1 / kappaBound (1 / 8) (1 / 20000) 225 300) *
      (bFun (1 / 5) 300 - bFun (1 / 5) 225) ≤ 300 - 225 := by
    rw [hb300, hb225]
    have : 1 / kappaBound (1 / 8) (1 / 20000) 225 300 ≤ 10 / 9 :=
      (one_div_le (by linarith) (by norm_num)).mpr (by norm_num; linarith)
    nlinarith
  have hαstar : 1 / 5 < alphaStarRepaired 225 lamNext (1 / 8) (1 / 4) := by
    rw [alphaStarRepaired_def]
    have hlog_lo : -1 < Real.log (1 / 4 * lamNext) := by
      have h38 := Real.log_le_log (by norm_num) (by linarith : (3 / 8 : ℝ) ≤ 1 / 4 * lamNext)
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow] at h38
      push_cast at h38; linarith [Real.log_three_gt_d9, Real.log_two_lt_d9]
    have hlog225_lt : Real.log 225 < 542 / 100 := by
      rw [show (225 : ℝ) = 3 ^ 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      push_cast; linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]
    have hlog225 : 0 < Real.log 225 - Real.log 2 + 3 * kEps (1 / 8) ∧
        Real.log 225 - Real.log 2 + 3 * kEps (1 / 8) < 16 :=
      ⟨by linarith [Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < 225),
          kEps_eighth_bounds.1],
        by linarith [hlog225_lt, Real.log_two_gt_d9, kEps_eighth_bounds.2]⟩
    have hnum_ge : -257 < 225 * Real.log (1 / 4 * lamNext) -
        lamNext * (Real.log 225 - Real.log 2 + 3 * kEps (1 / 8)) := by
      have := mul_le_mul hhi hlog225.2.le hlog225.1.le (by norm_num); linarith
    have hdiv : -Real.log 5 < 1 / (2 * (225 - lamNext)) * (225 * Real.log (1 / 4 * lamNext) -
        lamNext * (Real.log 225 - Real.log 2 + 3 * kEps (1 / 8))) := by
      have hexp1 := div_lt_div_of_pos_right hnum_ge (by linarith : 0 < 2 * (225 - lamNext))
      have hexp2 : -257 / (446 : ℝ) ≤ -257 / (2 * (225 - lamNext)) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      rw [one_div_mul_eq_div]; linarith [Real.log_five_gt_d9]
    have hexp := Real.exp_lt_exp.mpr hdiv
    rwa [Real.exp_neg, Real.exp_log (by norm_num), ← one_div] at hexp
  have hηstar : 1 / 20000 < etaStarRepaired 225 lamNext (1 / 8) (1 / 4) (1 / 5) := by
    rw [etaStarRepaired_def, show (⌈Real.sqrt (225 / 3) * (1 / ((1 : ℝ) / 5))⌉ : ℝ) = 44 by
      simpa [bFun_def] using hb225]
    have hlog_next : 3 * Real.log 3 < Real.log (lamNext / (1 / 5) ^ 2 - 1) := by
      have hnum : (3 : ℝ) ^ (3 : ℕ) < lamNext / (1 / 5) ^ 2 - 1 := by norm_num; linarith
      have h := Real.log_lt_log (by norm_num) hnum
      rw [Real.log_pow] at h; push_cast at h; exact h
    have hterm1 : 1 < (1 / lamNext) * (Real.log (lamNext / (1 / 5) ^ 2 - 1) -
        Real.log (1 / (1 / 4) - 1)) := by
      rw [show Real.log (1 / (1 / 4 : ℝ) - 1) = Real.log 3 by norm_num]
      have hmul := mul_le_mul (one_div_le_one_div_of_le (by linarith) hhi)
        (by linarith : 2 * Real.log 3 ≤ Real.log (lamNext / (1 / 5) ^ 2 - 1) - Real.log 3)
        (by linarith [Real.log_three_gt_d9]) (by positivity)
      linarith [Real.log_three_gt_d9]
    have hterm2 : (1 / (225 : ℝ)) * (Real.log (225 / (1 / 5) ^ 2 - 1) - Real.log 2 +
        3 * kEps (1 / 8)) < 1 / 10 := by
      have h5624 := Real.log_lt_log (by norm_num)
        (by norm_num : (225 / (1 / 5 : ℝ) ^ 2 - 1) < 2 * 5 ^ 5)
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h5624
      push_cast at h5624; linarith [Real.log_five_lt_d9, kEps_eighth_bounds.2]
    linarith
  exact ⟨hgap, hαstar, hηstar⟩

private lemma N2_unsimp_thresholds :
    let lams : Fin 2 → ℝ := ![300, 225]
    t0Threshold (by decide : 0 < 2) lams (1 / 8) (1 / 5) (1 / 20000) ≤ 10000 ∧
      t0ThresholdN 2 (by decide : 0 < 2) lams (1 / 8) (1 / 5) (1 / 20000) ≤ 10000 ∧
      10000 ≤ t1Threshold (3 / 2) (1 / 4) (1 / 5) (1 / 20000) ∧
      10000 ≤ t1Threshold 2 (1 / 4) (1 / 5) (1 / 20000) ∧
      10000 ≤ t1ThresholdN 2 (3 / 2) (1 / 4) (1 / 5) (1 / 20000) ∧
      10000 ≤ t1ThresholdN 2 2 (1 / 4) (1 / 5) (1 / 20000) := by
  intro lams
  have hlogA_300 : Real.log (300 / (1 / 5 : ℝ) ^ 2 - 1) - Real.log 2 ≤ 9 := by
    have h1 := Real.log_lt_log (by norm_num)
      (by norm_num : (300 / (1 / 5 : ℝ) ^ 2 - 1) < 2 ^ 4 * 5 ^ 4)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h1
    push_cast at h1; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9, Real.log_two_gt_d9]
  have hlogA_225 : Real.log (225 / (1 / 5 : ℝ) ^ 2 - 1) - Real.log 2 ≤ 9 := by
    have h1 := Real.log_lt_log (by norm_num) (by norm_num : (225 / (1 / 5 : ℝ) ^ 2 - 1) < 2 * 5 ^ 5)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h1
    push_cast at h1; linarith [Real.log_five_lt_d9]
  have hB300 : (⌈Real.sqrt (300 / 3) * (1 / ((1 : ℝ) / 5))⌉ : ℝ) ≤ 50 := by
    rw [show (300 : ℝ) / 3 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hB225 : (⌈Real.sqrt (225 / 3) * (1 / ((1 : ℝ) / 5))⌉ : ℝ) ≤ 50 := by
    have hlt := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (225 : ℝ) / 3 < 9 ^ 2)
    exact_mod_cast (Int.ceil_le (z := (50 : ℤ))).mpr (by norm_num; linarith)
  have ht2_300 : t2Id 300 (Real.sqrt 300 / 8 * (1 / 8)) (1 / 5) (1 / 20000) ≤ 10000 :=
    le_trans (t2Id_le_of 64 9 360 (by norm_num) (by norm_num) (by positivity) (by norm_num)
      (by norm_num) hlogA_300 hB300
      (le_of_eq (by rw [sqrt_div_eighth_eq 300 (1 / 8) (by norm_num) (by norm_num)]; norm_num))
      (by rw [show (2 : ℝ) * (1 / 20000) * 300 / 3 = 1 / 100 by norm_num]; linarith [log_64_lt])
      (by norm_num)) (by norm_num)
  have ht2_225 : t2Id 225 (Real.sqrt 225 / 8 * (1 / 8)) (1 / 5) (1 / 20000) ≤ 10000 :=
    le_trans (t2Id_le_of 64 9 480 (by norm_num) (by norm_num) (by positivity) (by norm_num)
      (by norm_num) hlogA_225 hB225
      (le_of_eq (by rw [sqrt_div_eighth_eq 225 (1 / 8) (by norm_num) (by norm_num)]; norm_num))
      (by rw [show (2 : ℝ) * (1 / 20000) * 225 / 3 = 3 / 400 by norm_num]; linarith [log_64_lt])
      (by norm_num)) (by norm_num)
  have hsqrt300_lt : Real.sqrt 300 < 20 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ht0 : t0Threshold (by decide : 0 < 2) lams (1 / 8) (1 / 5) (1 / 20000) ≤ 10000 := by
    rw [t0Threshold_def]
    have hl0 : ∀ p, lams ⟨0, p⟩ = 300 := fun _ ↦ rfl
    rw [hl0 _]
    refine max_le (le_trans (t2Id_antitone_eps (by norm_num) (by norm_num)
      (by norm_num) (by positivity) (by linarith)) ht2_300)
      (Finset.sup'_le _ _ fun j _ ↦ by
        fin_cases j <;> dsimp [lams]
        · exact ht2_300
        · exact ht2_225)
  have ht0N : t0ThresholdN 2 (by decide : 0 < 2) lams (1 / 8) (1 / 5) (1 / 20000) ≤ 10000 := by
    rw [t0ThresholdN_def]; refine Finset.sup'_le _ _ fun j _ ↦ ?_; fin_cases j <;> dsimp [lams]
    · have hlog : Real.log (10 / (1 / 5 : ℝ)) ≤ 4 := by
        rw [show (10 / (1 / 5 : ℝ)) = 2 * 5 ^ 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
      have hq300 := sqrt_div_rpow2_eq 300 (1 / 8) (by norm_num) (by norm_num)
      push_cast at hq300
      exact le_trans (tNId_two_le_of 10 64 4 400 4901 360 (by norm_num) (by norm_num)
        (by positivity) (by norm_num) (by norm_num)
        (by rw [show (300 : ℝ) / 3 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
        hlog (by norm_num) (by norm_num)
        (le_of_eq (by rw [hq300]; norm_num))
        (by rw [show (2 : ℝ) / 3 * (1 / 20000) * 300 = 1 / 100 by norm_num]; linarith [log_64_lt])
        (by norm_num)) (by norm_num)
    · have hlog : Real.log (9 / (1 / 5 : ℝ)) ≤ 4 := by
        rw [show (9 / (1 / 5 : ℝ)) = 3 ^ 2 * 5 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast; linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]
      have hq225 := sqrt_div_rpow2_eq 225 (1 / 8) (by norm_num) (by norm_num)
      push_cast at hq225
      exact le_trans (tNId_two_le_of 9 64 4 534 5868 480 (by norm_num) (by norm_num)
        (by positivity) (by norm_num) (by norm_num)
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) hlog (by norm_num) (by norm_num)
        (le_of_eq (by rw [hq225]; norm_num))
        (by rw [show (2 : ℝ) / 3 * (1 / 20000) * 225 = 3 / 400 by norm_num]; linarith [log_64_lt])
        (by norm_num)) (by norm_num)
  have ht1_lb : ∀ lamNext : ℝ, 3 / 2 ≤ lamNext → lamNext ≤ 2 →
      10000 ≤ t1Threshold lamNext (1 / 4) (1 / 5) (1 / 20000) := fun lamNext hlo hhi ↦ by
    rw [t1Threshold_def]
    have hlog_ge : 2 < Real.log (lamNext / (1 / 5) ^ 2 - 1) - Real.log (1 / (1 / 4) - 1) := by
      have hnum : (3 : ℝ) ^ (3 : ℕ) < lamNext / (1 / 5) ^ 2 - 1 := by norm_num; linarith
      have h1 := Real.log_lt_log (by norm_num) hnum
      rw [Real.log_pow] at h1; push_cast at h1
      rw [show (1 / (1 / 4 : ℝ) - 1) = 3 by norm_num]
      linarith [Real.log_three_gt_d9]
    have hpre : 5000 ≤ 1 / (2 * ((1 : ℝ) / 20000) * lamNext) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    nlinarith
  have ht1_32 := ht1_lb (3 / 2) le_rfl (by norm_num)
  have ht1_2 := ht1_lb 2 (by norm_num) le_rfl
  exact ⟨ht0, ht0N, ht1_32, ht1_2,
    by
      rw [t1ThresholdN_two_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      exact ht1_32,
    by
      rw [t1ThresholdN_two_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      exact ht1_2⟩

/-- Unsimplified `N = 2` plateau, spectral-time, perturbation, and approximation bounds on the
`n = 3, L = 2` joint witness spectrum `(300, 225, 3/2)` and `(300, 225, 2)`. -/
theorem joint_N2_unsimp {What E : Matrix (Fin 3) (Fin 3) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hs_H : sortedEig hWhat = ![300, 225, 3 / 2]) (hs_T : sortedEig hWtilde = ![300, 225, 2])
    (hgap : spectralGap (sortedEig hWhat) = 75) (hE_ne : E ≠ 0)
    (hE_lt : Matrix.spectralNorm E < 9 / 10) (hWn : Matrix.spectralNorm (What + E) = 300) :
    let ε := (1 : ℝ) / 8; let ε' := (1 : ℝ) / 4; let α := (1 : ℝ) / 5
    let η := (1 : ℝ) / 20000; let k₂ := (10000 : ℕ)
    let lamsH : Fin 2 → ℝ := fun j ↦ sortedEig hWhat (Fin.castLE (by omega) j)
    let lamsT : Fin 2 → ℝ := fun j ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0
    let L'What := (Finset.univ.filter (fun i : Fin 3 ↦ α ^ 2 < ε' * sortedEig hWhat i)).card
    let L'Wt := (Finset.univ.filter
      (fun i : Fin 3 ↦ α ^ 2 < ε' * max (sortedEig hWtilde i) 0)).card
    let lam0 := sortedEig hWhat ⟨0, by decide⟩; let lam2 := sortedEig hWhat ⟨2, by decide⟩
    let mu0 := max (sortedEig hWtilde ⟨0, by decide⟩) 0
    let mu2 := max (sortedEig hWtilde ⟨2, by decide⟩) 0
    let rWhat := nuclearEffectiveRank (rankLTrunc hWhat 2)
    let rWtildeL := nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) 2)
    let Wk := dmfProdTraj 2 3 α η (What + E) k₂
    let δs := spectralGap (sortedEig hWhat); let En := Matrix.spectralNorm E
    let T0h := t0Threshold (by decide : 0 < 2) lamsH ε α η; let T1h := t1Threshold lam2 ε' α η
    let T0t := t0Threshold (by decide : 0 < 2) lamsT ε α η; let T1t := t1Threshold mu2 ε' α η
    (T0h ≤ (k₂ : ℝ) ∧ (k₂ : ℝ) ≤ T1h ∧ T0t ≤ (k₂ : ℝ) ∧ (k₂ : ℝ) ≤ T1t ∧
      t0ThresholdN 2 (by decide : 0 < 2) lamsH ε α η ≤ (k₂ : ℝ) ∧
      (k₂ : ℝ) ≤ t1ThresholdN 2 lam2 ε' α η ∧
      t0ThresholdN 2 (by decide : 0 < 2) lamsT ε α η ≤ (k₂ : ℝ) ∧
      (k₂ : ℝ) ≤ t1ThresholdN 2 mu2 ε' α η) ∧
    (|rWhat - nuclearEffectiveRank (dmfProdTraj 2 3 α η What k₂)| ≤
      ε * rWhat + (2 * ((L'What : ℝ) - 2) / cConst 2) * (lam2 / lam0) * ε' +
        (3 - (L'What : ℝ)) * (2 * α ^ 2 / (ε' * lam0))) ∧
    ((T0h = 1 / (2 * η * 225) * (Real.log (225 / α ^ 2 - 1) - Real.log 2) +
        (⌈Real.sqrt (225 / 3) * (1 / α)⌉ : ℝ) + kEps ε / |Real.log (1 - 2 * η * 225 / 3)| ∧
      T1h = 1 / (2 * η * lam2) * (Real.log (lam2 / α ^ 2 - 1) - Real.log (1 / ε' - 1)) ∧
      T0h < T1h) ∧
     (T0t = 1 / (2 * η * 225) * (Real.log (225 / α ^ 2 - 1) - Real.log 2) +
        (⌈Real.sqrt (225 / 3) * (1 / α)⌉ : ℝ) + kEps ε / |Real.log (1 - 2 * η * 225 / 3)| ∧
      T1t = 1 / (2 * η * mu2) * (Real.log (mu2 / α ^ 2 - 1) - Real.log (1 / ε' - 1)) ∧
      T0t < T1t)) ∧
    (|rWhat - nuclearEffectiveRank Wk| ≤
      2 * 2 * (En / lam0) + ε * rWtildeL +
        (2 * ((L'Wt : ℝ) - 2) / cConst 2) * (mu2 / mu0) * ε' +
        (3 - (L'Wt : ℝ)) * (2 * α ^ 2 / (ε' * mu0)) ∧
     Matrix.matrixFrobNorm (Matrix.bestRankApprox 2 Wk - Matrix.bestRankApprox 2 What) <
       (4 * Real.sqrt (2 * (2 : ℝ)) / δs * lam0 + Real.sqrt 2) * En +
         ε * Real.sqrt 2 * (lam0 + En) / 4) ∧
    (|T0t - T0h| <
      (En / (2 * η * (225 - En))) * (1 / (225 - En - α ^ 2) + |hFun α 225 - Real.log 2| / 225) +
      (En / (Real.sqrt 3 * α)) * (1 / (Real.sqrt (225 - En) + Real.sqrt 225)) +
      9 * kEps ε * En / (2 * η * 225 * (225 - En) * |3 - 2 * η * (225 + En)|) + 1 ∧
     |T1t - T1h| <
      (En / (2 * η * (lam2 - En))) *
        (1 / (lam2 - En - α ^ 2) + |hFun α lam2 - Real.log (1 / ε' - 1)| / lam2) ∧
     |T0t - T0h| <
      (En / (2 * η * (lam2 - En))) *
        (1 / (lam2 - En - α ^ 2) + |hFun α lam2 - Real.log 2| / lam2) +
      (En / (Real.sqrt 3 * α)) * (1 / (Real.sqrt (lam2 - En) + Real.sqrt lam2)) +
      9 * kEps ε * En / (2 * η * lam2 * (lam2 - En) * |3 - 2 * η * (lam2 + En)|) + 1) := by
  intro ε ε' α η k₂ lamsH lamsT L'What L'Wt lam0 lam2 mu0 mu2 rWhat rWtildeL Wk δs En
    T0h T1h T0t T1t
  have hH0 : ∀ p, sortedEig hWhat ⟨0, p⟩ = 300 := fun _ ↦ by rw [hs_H]; simp
  have hH1 : ∀ p, sortedEig hWhat ⟨1, p⟩ = 225 := fun _ ↦ by rw [hs_H]; simp
  have hH2 : ∀ p, sortedEig hWhat ⟨2, p⟩ = 3 / 2 := fun _ ↦ by rw [hs_H]; simp
  have hH0_nat : sortedEig hWhat 0 = 300 := by rw [hs_H]; norm_num
  have hH1_nat : sortedEig hWhat 1 = 225 := by rw [hs_H]; norm_num
  have hH2_nat : sortedEig hWhat 2 = 3 / 2 := by rw [hs_H]; norm_num
  have hT0 : ∀ p, max (sortedEig hWtilde ⟨0, p⟩) 0 = 300 := fun _ ↦ by rw [hs_T]; simp
  have hT1 : ∀ p, max (sortedEig hWtilde ⟨1, p⟩) 0 = 225 := fun _ ↦ by rw [hs_T]; simp
  have hT2 : ∀ p, max (sortedEig hWtilde ⟨2, p⟩) 0 = 2 := fun _ ↦ by rw [hs_T]; simp
  have hT0_nat : max (sortedEig hWtilde 0) 0 = 300 := by rw [hs_T]; norm_num
  have hT1_nat : max (sortedEig hWtilde 1) 0 = 225 := by rw [hs_T]; norm_num
  have hT2_nat : max (sortedEig hWtilde 2) 0 = 2 := by rw [hs_T]; norm_num
  have hnonneg : ∀ i, 0 ≤ sortedEig hWhat i := fun i ↦ by rw [hs_H]; fin_cases i <;> norm_num
  have hl2H : lamsH = ![300, 225] := top2_eig_eq 300 225 (3 / 2) hs_H
  have hl2T : lamsT = ![300, 225] := top2_pos_eig_eq 300 225 2 (by norm_num) (by norm_num) hs_T
  obtain ⟨ht0, ht0N, ht1_32, ht1_2, ht1N_32, ht1N_2⟩ := N2_unsimp_thresholds
  obtain ⟨hgap_val, hαstar_32, hηstar_32⟩ := N2_unsimp_gap_and_stars le_rfl (by norm_num)
  obtain ⟨_, hαstar_2, hηstar_2⟩ := N2_unsimp_gap_and_stars (by norm_num) le_rfl
  have hT0h_le : T0h ≤ k₂ := by dsimp [T0h]; rw [hl2H]; exact ht0
  have hT1h_ge : (k₂ : ℝ) ≤ T1h := by dsimp [T1h, lam2]; rw [hH2_nat]; exact ht1_32
  have hT0t_le : T0t ≤ k₂ := by dsimp [T0t]; rw [hl2T]; exact ht0
  have hT1t_ge : (k₂ : ℝ) ≤ T1t := by dsimp [T1t, mu2]; rw [hT2_nat]; exact ht1_2
  have hT0Nh_le : t0ThresholdN 2 (by decide : 0 < 2) lamsH ε α η ≤ k₂ := by rw [hl2H]; exact ht0N
  have hT1Nh_ge : (k₂ : ℝ) ≤ t1ThresholdN 2 lam2 ε' α η := by
    dsimp [lam2]; rw [hH2_nat]; exact ht1N_32
  have hT0Nt_le : t0ThresholdN 2 (by decide : 0 < 2) lamsT ε α η ≤ k₂ := by rw [hl2T]; exact ht0N
  have hT1Nt_ge : (k₂ : ℝ) ≤ t1ThresholdN 2 mu2 ε' α η := by
    dsimp [mu2]; rw [hT2_nat]; exact ht1N_2
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hα_sq_pos : 2 * (Real.exp 1 + 1) * α ^ 2 ≤ 225 := by
    have ha2 : α ^ 2 = 1 / 25 := by norm_num [α]
    rw [ha2]; linarith only [hexp_lt]
  have hc2 : cConst 2 = 1 / 3 := by rw [cConst_def]; norm_num
  have hprop_two := prop_EffectiveRankDiscretePSD_two (n := 3) (L := 2) (by decide) (by decide)
    hWhat hnonneg (by rw [hH2 _]; norm_num) (ε := ε) (ε' := ε') (α := α) (η := η) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hH2 _]; norm_num) (by norm_num)
    (by rw [hH0 _]; norm_num) hT0h_le hT1h_ge
  have hgap_h : ∀ l : Fin 1, (1 / kappaBound ε η (sortedEig hWhat ⟨l.1 + 1, by omega⟩)
      (sortedEig hWhat ⟨l.1, by omega⟩)) * (bFun α (sortedEig hWhat ⟨l.1, by omega⟩) -
        bFun α (sortedEig hWhat ⟨l.1 + 1, by omega⟩)) ≤
      sortedEig hWhat ⟨l.1, by omega⟩ - sortedEig hWhat ⟨l.1 + 1, by omega⟩ := fun l ↦ by
    obtain rfl : l = 0 := Subsingleton.elim l 0
    have h0 : ∀ p, sortedEig hWhat ⟨(0 : Fin 1).1, p⟩ = 300 := fun _ ↦ by rw [hs_H]; simp
    have h1 : ∀ p, sortedEig hWhat ⟨(0 : Fin 1).1 + 1, p⟩ = 225 := fun _ ↦ by rw [hs_H]; simp
    rw [h0 _, h1 _]; exact hgap_val
  have hgap_t : ∀ l : Fin 1, (1 / kappaBound ε η
      (max (sortedEig hWtilde ⟨l.1 + 1, by omega⟩) 0) (max (sortedEig hWtilde ⟨l.1, by omega⟩) 0)) *
      (bFun α (max (sortedEig hWtilde ⟨l.1, by omega⟩) 0) -
        bFun α (max (sortedEig hWtilde ⟨l.1 + 1, by omega⟩) 0)) ≤
      max (sortedEig hWtilde ⟨l.1, by omega⟩) 0 - max (sortedEig hWtilde ⟨l.1 + 1, by omega⟩) 0 :=
    fun l ↦ by
      obtain rfl : l = 0 := Subsingleton.elim l 0
      have h0 : ∀ p, max (sortedEig hWtilde ⟨(0 : Fin 1).1, p⟩) 0 = 300 :=
        fun _ ↦ by rw [hs_T]; simp
      have h1 : ∀ p, max (sortedEig hWtilde ⟨(0 : Fin 1).1 + 1, p⟩) 0 = 225 :=
        fun _ ↦ by rw [hs_T]; simp
      rw [h0 _, h1 _]; exact hgap_val
  have hantiH : Antitone (fun j : Fin 3 ↦ sortedEig hWhat (Fin.castLE le_rfl j)) :=
    fun _ _ h ↦ sortedEig_antitone hWhat (Fin.le_def.mpr h)
  have hantiT : Antitone (fun j : Fin 3 ↦ max (sortedEig hWtilde (Fin.castLE le_rfl j)) 0) :=
    fun _ _ h ↦ max_le_max_right 0 (sortedEig_antitone hWtilde (Fin.le_def.mpr h))
  have hexpl_h := thm_spectral_time_explicit (L := 2) (by decide)
    (fun j : Fin 3 ↦ sortedEig hWhat (Fin.castLE le_rfl j)) (ε := ε) (ε' := ε') (α := α)
    (η := η) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    hantiH (by dsimp; rw [hH0_nat]; norm_num) (by dsimp; rw [hH1_nat]; exact hα_sq_pos)
    (by dsimp; rw [hH2_nat]; norm_num) (by dsimp; rw [hH0_nat]; norm_num) hgap_h
  have hpos_h := thm_spectral_time_gap_pos (L := 2) (by decide)
    (fun j : Fin 3 ↦ sortedEig hWhat (Fin.castLE le_rfl j)) (ε := ε) (ε' := ε') (α := α)
    (η := η) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    hantiH (by dsimp; rw [hH0_nat]; norm_num) (by dsimp; rw [hH1_nat]; exact hα_sq_pos)
    (by dsimp; rw [hH2_nat]; norm_num) (by dsimp; rw [hH0_nat]; norm_num) hgap_h
    (by dsimp; rw [hH1_nat, hH2_nat]; norm_num) (by dsimp; rw [hH1_nat, hH2_nat]; exact hαstar_32)
    (by dsimp; rw [hH1_nat, hH2_nat]; exact hηstar_32)
  have hexpl_t := thm_spectral_time_explicit (L := 2) (by decide)
    (fun j : Fin 3 ↦ max (sortedEig hWtilde (Fin.castLE le_rfl j)) 0) (ε := ε) (ε' := ε')
    (α := α) (η := η) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    (by norm_num) hantiT (by dsimp; rw [hT0_nat]; norm_num)
    (by dsimp; rw [hT1_nat]; exact hα_sq_pos) (by dsimp; rw [hT2_nat]; norm_num)
    (by dsimp; rw [hT0_nat]; norm_num) hgap_t
  have hpos_t := thm_spectral_time_gap_pos (L := 2) (by decide)
    (fun j : Fin 3 ↦ max (sortedEig hWtilde (Fin.castLE le_rfl j)) 0) (ε := ε) (ε' := ε')
    (α := α) (η := η) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    (by norm_num) hantiT (by dsimp; rw [hT0_nat]; norm_num)
    (by dsimp; rw [hT1_nat]; exact hα_sq_pos) (by dsimp; rw [hT2_nat]; norm_num)
    (by dsimp; rw [hT0_nat]; norm_num) hgap_t (by dsimp; rw [hT1_nat, hT2_nat]; norm_num)
    (by dsimp; rw [hT1_nat, hT2_nat]; exact hαstar_2)
    (by dsimp; rw [hT1_nat, hT2_nat]; exact hηstar_2)
  have hnap_two := thm_noise_approx_two (n := 3) (L := 2) (by decide) (by decide) hWhat hE hWtilde
    hnonneg (by rw [hgap]; norm_num) (ε := ε) (ε' := ε') (α := α) (η := η) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [hT2 _]; norm_num) (by norm_num)
    (by rw [hWn]; norm_num) hT0t_le hT1t_ge
  have hE_lb : α ^ 2 < sortedEig hWhat ⟨2, by decide⟩ - En := by
    rw [hH2 _]; linarith only [hE_lt]
  have hsharp := thm_noise_ib_time_sharp (n := 3) (L := 2) (by decide) (by decide) hWhat hE hWtilde
    hnonneg (ε := ε) (ε' := ε') (α := α) (η := η) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by rw [hH0 _]; norm_num)
    (by rw [hH1 _]; exact hα_sq_pos) (by rw [hH2 _]; norm_num) (by rw [hH0 _]; norm_num) hgap_h
    (by rw [hT0 _]; norm_num) (by rw [hT1 _]; exact hα_sq_pos) (by rw [hT2 _]; norm_num)
    (by rw [hT0 _]; norm_num) hgap_t hE_lb
  have htime := thm_noise_ib_time (n := 3) (L := 2) (by decide) (by decide) hWhat hE hWtilde
    hnonneg (ε := ε) (ε' := ε') (α := α) (η := η) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by rw [hH0 _]; norm_num)
    (by rw [hH1 _]; exact hα_sq_pos) (by rw [hH2 _]; norm_num) (by rw [hH0 _]; norm_num) hgap_h
    (by rw [hT0 _]; norm_num) (by rw [hT1 _]; exact hα_sq_pos) (by rw [hT2 _]; norm_num)
    (by rw [hT0 _]; norm_num) hgap_t hE_lb
  dsimp only at hexpl_h hexpl_t hpos_h hpos_t hsharp htime
  have hH1_le : sortedEig hWhat (Fin.castLE le_rfl ⟨2 - 1, by omega⟩) = 225 := by
    rw [hs_H]; norm_num
  have hH2_le : sortedEig hWhat (Fin.castLE le_rfl ⟨2, by omega⟩) = lam2 := rfl
  have hT1_le : max (sortedEig hWtilde (Fin.castLE le_rfl ⟨2 - 1, by omega⟩)) 0 = 225 := by
    rw [hs_T]; norm_num
  have hT2_le : max (sortedEig hWtilde (Fin.castLE le_rfl ⟨2, by omega⟩)) 0 = mu2 := rfl
  rw [hH1_le, hH2_le] at hexpl_h
  rw [hH2_le] at hpos_h
  rw [hT1_le, hT2_le] at hexpl_t
  rw [hT2_le] at hpos_t
  have hH1' : sortedEig hWhat ⟨2 - 1, by omega⟩ = 225 := by rw [hs_H]; norm_num
  rw [hH1'] at hsharp
  exact ⟨⟨hT0h_le, hT1h_ge, hT0t_le, hT1t_ge, hT0Nh_le, hT1Nh_ge, hT0Nt_le, hT1Nt_ge⟩,
    hprop_two,
    ⟨⟨hexpl_h.1, hexpl_h.2, hpos_h⟩, ⟨hexpl_t.1, hexpl_t.2, hpos_t⟩⟩,
    hnap_two,
    ⟨hsharp, htime.2.1 hE_ne, htime.2.2⟩⟩

/-! ### 2. Unsimplified `N = 3` Regime (`k₃ = 10000`) -/

private lemma N3_unsimp_thresholds :
    let lams : Fin 2 → ℝ := ![300, 225]
    t0ThresholdN 3 (by decide : 0 < 2) lams (1 / 8) (1 / 3) (1 / 20000) ≤ 10000 ∧
      10000 ≤ t1ThresholdN 3 (3 / 2) (1 / 4) (1 / 3) (1 / 20000) ∧
      10000 ≤ t1ThresholdN 3 2 (1 / 4) (1 / 3) (1 / 20000) := by
  intro lams
  have hlog112 : Real.log 112 - 1 ≤ 4 := by
    have h1 := Real.log_lt_log (by norm_num) (by norm_num : (112 : ℝ) < 2 ^ 7)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]
  have ht0 : t0ThresholdN 3 (by decide : 0 < 2) lams (1 / 8) (1 / 3) (1 / 20000) ≤ 10000 := by
    rw [t0ThresholdN_def]; refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rcases j with ⟨idx, hidx⟩
    interval_cases idx <;> dsimp [lams]
    · exact le_trans (tNId_three_le_of 5 6 7 112 420 4668 38 (by norm_num) (by norm_num)
        (by positivity) (by norm_num) (rpow_third_le (by norm_num) (by norm_num) (by norm_num))
        (by norm_num) cbrt_300_lo cbrt_300_hi.le (by norm_num) (by norm_num) (by norm_num)
        ((cbrt_div_12_eps_le (by norm_num) cbrt_300_lo (by norm_num)).trans (by norm_num))
        (by rw [show (6 : ℝ) / 5 * (1 / 20000) * 300 * 6 = 27 / 250 by norm_num]; linarith)
        (by norm_num)) (by norm_num)
    · exact le_trans (tNId_three_le_of 5 6 7 112 420 6224 50 (by norm_num) (by norm_num)
        (by positivity) (by norm_num) (rpow_third_le (by norm_num) (by norm_num) (by norm_num))
        (by norm_num) cbrt_225_lo cbrt_225_hi (by norm_num) (by norm_num) (by norm_num)
        ((cbrt_div_12_eps_le (by norm_num) cbrt_225_lo (by norm_num)).trans (by norm_num))
        (by rw [show (6 : ℝ) / 5 * (1 / 20000) * 225 * 6 = 81 / 1000 by norm_num]; linarith)
        (by norm_num)) (by norm_num)
  exact ⟨ht0,
    t1ThresholdN_three_ge (5 / 9) 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by push_cast; exact ge_rpow_third (by norm_num) (by norm_num))
      (by norm_num),
    t1ThresholdN_three_ge (5 / 9) 10000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by push_cast; exact ge_rpow_third (by norm_num) (by norm_num))
      (by norm_num)⟩

/-- Unsimplified `N = 3` plateau, perturbation, and approximation bounds on the `n = 3, L = 2`
joint witness spectrum `(300, 225, 3/2)` and `(300, 225, 2)`. -/
theorem joint_N3_unsimp {What E : Matrix (Fin 3) (Fin 3) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hs_H : sortedEig hWhat = ![300, 225, 3 / 2]) (hs_T : sortedEig hWtilde = ![300, 225, 2])
    (hgap : spectralGap (sortedEig hWhat) = 75) (hWn : Matrix.spectralNorm (What + E) = 300) :
    let ε := (1 : ℝ) / 8; let ε' := (1 : ℝ) / 4; let α₃ := (1 : ℝ) / 3
    let η := (1 : ℝ) / 20000; let k₃ := (10000 : ℕ)
    let lamsH : Fin 2 → ℝ := fun j ↦ sortedEig hWhat (Fin.castLE (by omega) j)
    let lamsT : Fin 2 → ℝ := fun j ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0
    let L'What := (Finset.univ.filter
      (fun i : Fin 3 ↦ α₃ ^ 3 < ε' * sortedEig hWhat i)).card
    let L'Wt := (Finset.univ.filter
      (fun i : Fin 3 ↦ α₃ ^ 3 < ε' * max (sortedEig hWtilde i) 0)).card
    let lam0 := sortedEig hWhat ⟨0, by decide⟩; let lam2 := sortedEig hWhat ⟨2, by decide⟩
    let mu0 := max (sortedEig hWtilde ⟨0, by decide⟩) 0
    let mu2 := max (sortedEig hWtilde ⟨2, by decide⟩) 0
    let rWhat := nuclearEffectiveRank (rankLTrunc hWhat 2)
    let rWtildeL := nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) 2)
    let Wk := dmfProdTraj 3 3 α₃ η (What + E) k₃
    (t0ThresholdN 3 (by decide : 0 < 2) lamsH ε α₃ η ≤ (k₃ : ℝ) ∧
      (k₃ : ℝ) ≤ t1ThresholdN 3 lam2 ε' α₃ η ∧
      t0ThresholdN 3 (by decide : 0 < 2) lamsT ε α₃ η ≤ (k₃ : ℝ) ∧
      (k₃ : ℝ) ≤ t1ThresholdN 3 mu2 ε' α₃ η) ∧
    (|rWhat - nuclearEffectiveRank (dmfProdTraj 3 3 α₃ η What k₃)| ≤
      ε * rWhat + (2 * ((L'What : ℝ) - 2) / cConst 3) * (lam2 / lam0) * ε' +
        (3 - (L'What : ℝ)) * (2 * α₃ ^ 3 / (ε' * lam0))) ∧
    (|rWhat - nuclearEffectiveRank Wk| ≤
      2 * 2 * (Matrix.spectralNorm E / lam0) + ε * rWtildeL +
        (2 * ((L'Wt : ℝ) - 2) / cConst 3) * (mu2 / mu0) * ε' +
        (3 - (L'Wt : ℝ)) * (2 * α₃ ^ 3 / (ε' * mu0)) ∧
     Matrix.matrixFrobNorm (Matrix.bestRankApprox 2 Wk - Matrix.bestRankApprox 2 What) <
       (4 * Real.sqrt (2 * (2 : ℝ)) / spectralGap (sortedEig hWhat) * lam0 + Real.sqrt 2) *
         Matrix.spectralNorm E + ε * Real.sqrt 2 * (lam0 + Matrix.spectralNorm E) / 4) := by
  intro ε ε' α₃ η k₃ lamsH lamsT L'What L'Wt lam0 lam2 mu0 mu2 rWhat rWtildeL Wk
  have hH0 : sortedEig hWhat ⟨0, by decide⟩ = 300 := by rw [hs_H]; simp
  have hH0_nat : sortedEig hWhat 0 = 300 := by rw [hs_H]; norm_num
  have hH2 : ∀ p, sortedEig hWhat ⟨2, p⟩ = 3 / 2 := fun _ ↦ by rw [hs_H]; simp
  have hH2_nat : sortedEig hWhat 2 = 3 / 2 := by rw [hs_H]; norm_num
  have hT2 : ∀ p, max (sortedEig hWtilde ⟨2, p⟩) 0 = 2 := fun _ ↦ by rw [hs_T]; simp
  have hT2_nat : max (sortedEig hWtilde 2) 0 = 2 := by rw [hs_T]; norm_num
  have hnonneg : ∀ i, 0 ≤ sortedEig hWhat i := fun i ↦ by rw [hs_H]; fin_cases i <;> norm_num
  obtain ⟨ht0, ht1_32, ht1_2⟩ := N3_unsimp_thresholds
  have hc3 : cConst 3 = 2 / 5 := by rw [cConst_def]; norm_num
  have hT0h : t0ThresholdN 3 (by decide : 0 < 2) lamsH ε α₃ η ≤ k₃ := by
    have h := top2_eig_eq 300 225 (3 / 2) hs_H
    change lamsH = ![300, 225] at h
    rw [h]; exact ht0
  have hT1h : (k₃ : ℝ) ≤ t1ThresholdN 3 lam2 ε' α₃ η := by
    dsimp [lam2]; rw [hH2_nat]; exact ht1_32
  have hT0t : t0ThresholdN 3 (by decide : 0 < 2) lamsT ε α₃ η ≤ k₃ := by
    have h := top2_pos_eig_eq 300 225 2 (by norm_num) (by norm_num) hs_T
    change lamsT = ![300, 225] at h
    rw [h]; exact ht0
  have hT1t : (k₃ : ℝ) ≤ t1ThresholdN 3 mu2 ε' α₃ η := by
    dsimp [mu2]; rw [hT2_nat]; exact ht1_2
  have hprop := prop_EffectiveRankDiscretePSD (N := 3) (n := 3) (L := 2) (by decide) (by decide)
    (by decide) hWhat hnonneg (by rw [hH2 _]; norm_num) (ε := ε) (ε' := ε') (α := α₃) (η := η)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hc3]; norm_num) (by norm_num)
    (by rw [hH2 _]; norm_num) (by norm_num) (step_N3_bound (by norm_num) hH0_nat) hT0h hT1h
  have hnap := thm_noise_approx (N := 3) (n := 3) (L := 2) (by decide) (by decide) (by decide) hWhat
    hE hWtilde hnonneg (by rw [hgap]; norm_num) (ε := ε) (ε' := ε') (α := α₃) (η := η)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hc3]; norm_num) (by norm_num)
    (by rw [hT2 _]; norm_num) (by norm_num) (step_N3_bound (by norm_num) hWn) hT0t hT1t
  exact ⟨⟨hT0h, hT1h, hT0t, hT1t⟩, hprop, hnap⟩

/-! ### 3. Simplified `N = 2` and `N = 3` Regimes (`k_s = 7000`) -/

private lemma simplified_alpha_bounds :
    let α_s2 := Real.sqrt (91875 / 2097152)
    let α_s3 := (55125 / 1048576 : ℝ) ^ ((1 : ℝ) / 3)
    209 / 1000 < α_s2 ∧ α_s2 < 21 / 100 ∧ 37 / 100 < α_s3 ∧ α_s3 < 3 / 8 := by
  intro α_s2 α_s3
  have hs2 : α_s2 ^ 2 = 91875 / 2097152 := Real.sq_sqrt (by norm_num)
  exact ⟨by nlinarith [Real.sqrt_nonneg (91875 / 2097152)],
    by nlinarith [Real.sqrt_nonneg (91875 / 2097152)],
    lt_rpow_third (by norm_num) (by norm_num),
    rpow_third_lt (by norm_num) (by norm_num) (by norm_num)⟩

private lemma simplified_N2_thresholds :
    let lams : Fin 2 → ℝ := ![300, 225]
    let α_s2 := Real.sqrt (91875 / 2097152)
    t0Threshold (by decide : 0 < 2) lams (1 / 512) α_s2 (1 / 20000) ≤ 7000 ∧
      t0ThresholdN 2 (by decide : 0 < 2) lams (1 / 512) α_s2 (1 / 20000) ≤ 7000 ∧
      7000 ≤ t1Threshold 2 (175 / 2048) α_s2 (1 / 20000) ∧
      7000 ≤ t1ThresholdN 2 2 (175 / 2048) α_s2 (1 / 20000) := by
  intro lams α_s2
  obtain ⟨h2_lo, h2_hi, _, _⟩ := simplified_alpha_bounds
  change 209 / 1000 < α_s2 at h2_lo
  change α_s2 < 21 / 100 at h2_hi
  have hα2_pos : 0 < α_s2 := lt_trans (by norm_num) h2_lo
  have hs2_eq : α_s2 ^ 2 = 91875 / 2097152 := Real.sq_sqrt (by norm_num)
  have hs2_lt : (209 / 1000 : ℝ) ^ 2 < α_s2 ^ 2 := by nlinarith
  have hs2_hi : α_s2 ^ 2 < (21 / 100 : ℝ) ^ 2 := by nlinarith
  have hlog4096 : Real.log 4096 < 832 / 100 := by
    rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  have hlogA : ∀ μ : ℝ, 200 ≤ μ → μ ≤ 300 → Real.log (μ / α_s2 ^ 2 - 1) - Real.log 2 ≤ 9 := by
    intro μ hμ₀ hμ₁
    have hdiv := div_le_div_of_nonneg_left (by linarith : 0 ≤ μ) (by positivity) hs2_lt.le
    norm_num at hdiv
    have h1 : 1 < μ / α_s2 ^ 2 :=
      (one_lt_div (sq_pos_of_pos hα2_pos)).mpr (by norm_num at hs2_hi; linarith only [hs2_hi, hμ₀])
    have h2 := Real.log_le_log (sub_pos.mpr h1)
      (by linarith only [hdiv, hμ₁] : μ / α_s2 ^ 2 - 1 ≤ 2 * 4096)
    rw [Real.log_mul (by norm_num) (by norm_num)] at h2
    linarith [Real.log_two_gt_d9]
  have hinv_le : 1 / α_s2 ≤ 1000 / 209 := by
    simpa using one_div_le_one_div_of_le (by norm_num) h2_lo.le
  have hB300 : (⌈Real.sqrt (300 / 3) * (1 / α_s2)⌉ : ℝ) ≤ 50 := by
    rw [show (300 : ℝ) / 3 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h50 : 10 * (1 / α_s2) ≤ 50 := by nlinarith only [hinv_le]
    exact_mod_cast (Int.ceil_le (z := (50 : ℤ))).mpr (by exact_mod_cast h50)
  have hB225 : (⌈Real.sqrt (225 / 3) * (1 / α_s2)⌉ : ℝ) ≤ 50 := by
    have hs : Real.sqrt (225 / 3) ≤ 26 / 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h50 : Real.sqrt (225 / 3) * (1 / α_s2) ≤ 50 := by
      nlinarith only [hs, hinv_le, Real.sqrt_nonneg (225 / 3)]
    exact_mod_cast (Int.ceil_le (z := (50 : ℤ))).mpr (by exact_mod_cast h50)
  have ht2_300 : t2Id 300 (Real.sqrt 300 / 8 * (1 / 512)) α_s2 (1 / 20000) ≤ 7000 :=
    le_trans (t2Id_le_of 4096 9 770 hα2_pos (by norm_num) (by positivity)
      (by nlinarith) (by norm_num) (hlogA 300 (by norm_num) le_rfl) hB300
      (le_of_eq (by rw [sqrt_div_eighth_eq 300 (1 / 512) (by norm_num) (by norm_num)]; norm_num))
      (by rw [show (2 : ℝ) * (1 / 20000) * 300 / 3 = 1 / 100 by norm_num]; linarith [hlog4096])
      (by norm_num)) (by norm_num : (1 : ℝ) / (2 * (1 / 20000) * 300) * 9 + 50 + 770 ≤ 7000)
  have ht2_225 : t2Id 225 (Real.sqrt 225 / 8 * (1 / 512)) α_s2 (1 / 20000) ≤ 7000 :=
    le_trans (t2Id_le_of 4096 9 1020 hα2_pos (by norm_num) (by positivity)
      (by nlinarith) (by norm_num) (hlogA 225 (by norm_num) (by norm_num)) hB225
      (le_of_eq (by rw [sqrt_div_eighth_eq 225 (1 / 512) (by norm_num) (by norm_num)]; norm_num))
      (by rw [show (2 : ℝ) * (1 / 20000) * 225 / 3 = 3 / 400 by norm_num]; linarith [hlog4096])
      (by norm_num)) (by norm_num : (1 : ℝ) / (2 * (1 / 20000) * 225) * 9 + 50 + 1020 ≤ 7000)
  have hsqrt300_lt : Real.sqrt 300 < 20 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ht0_2 : t0Threshold (by decide : 0 < 2) lams (1 / 512) α_s2 (1 / 20000) ≤ 7000 := by
    rw [t0Threshold_def]
    have hl0 : ∀ p, lams ⟨0, p⟩ = 300 := fun _ ↦ rfl
    rw [hl0 _]
    refine max_le (le_trans (t2Id_antitone_eps (by norm_num) (by norm_num)
      (by norm_num) (by positivity) (by linarith)) ht2_300)
      (Finset.sup'_le _ _ fun j _ ↦ by
        fin_cases j <;> dsimp [lams]
        · exact ht2_300
        · exact ht2_225)
  have ht0N_2 : t0ThresholdN 2 (by decide : 0 < 2) lams (1 / 512) α_s2 (1 / 20000) ≤ 7000 := by
    rw [t0ThresholdN_def]; refine Finset.sup'_le _ _ fun j _ ↦ ?_; fin_cases j <;> dsimp [lams]
    · have hlog : Real.log (10 / α_s2) ≤ 42 / 10 := by
        have h1 : 10 / α_s2 ≤ 64 := by
          linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 10) (by norm_num) h2_lo.le]
        exact le_trans (Real.log_le_log (by positivity) h1) log_64_lt.le
      have hceil : (10 - α_s2) / ((1 / 20000) * α_s2 * (2 / 3) * 300) + 1 ≤ 4686 := by
        have hden : (1 / 20000 : ℝ) * (209 / 1000) * (2 / 3) * 300 ≤
            (1 / 20000) * α_s2 * (2 / 3) * 300 := by nlinarith
        have hdiv := div_le_div₀ (by norm_num)
          (by linarith only [h2_lo] : 10 - α_s2 ≤ 10 - 209 / 1000) (by positivity) hden
        linarith only [hdiv]
      have hq300 := sqrt_div_rpow2_eq 300 (1 / 512) (by norm_num) (by norm_num)
      push_cast at hq300
      exact le_trans (tNId_two_le_of 10 4096 (42 / 10) 420 4686 770 hα2_pos (by norm_num)
        (by positivity) (by nlinarith) (by norm_num)
        (by rw [show (300 : ℝ) / 3 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
        hlog (by norm_num) hceil (le_of_eq (by rw [hq300]; norm_num))
        (by rw [show (2 : ℝ) / 3 * (1 / 20000) * 300 = 1 / 100 by norm_num]; linarith [hlog4096])
        (by norm_num)) (by norm_num)
    · have hlog : Real.log ((26 / 3) / α_s2) ≤ 381 / 100 := by
        have h1 : (26 / 3) / α_s2 ≤ 45 := by
          linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 26 / 3)
            (by norm_num) h2_lo.le]
        have h2 := Real.log_le_log (by positivity) h1
        rw [show (45 : ℝ) = 3 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow] at h2
        push_cast at h2; linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]
      have hceil : (26 / 3 - α_s2) / ((1 / 20000) * α_s2 * (2 / 3) * 225) + 1 ≤ 5400 := by
        have hden : (1 / 20000 : ℝ) * (209 / 1000) * (2 / 3) * 225 ≤
            (1 / 20000) * α_s2 * (2 / 3) * 225 := by nlinarith
        have hdiv := div_le_div₀ (by norm_num)
          (by linarith only [h2_lo] : 26 / 3 - α_s2 ≤ 26 / 3 - 209 / 1000) (by positivity) hden
        linarith only [hdiv]
      have hq225 := sqrt_div_rpow2_eq 225 (1 / 512) (by norm_num) (by norm_num)
      push_cast at hq225
      exact le_trans (tNId_two_le_of (26 / 3) 4096 (381 / 100) 508 5400 1020 hα2_pos (by norm_num)
        (by positivity) (by nlinarith) (by norm_num)
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) hlog (by norm_num) hceil
        (le_of_eq (by rw [hq225]; norm_num))
        (by rw [show (2 : ℝ) / 3 * (1 / 20000) * 225 = 3 / 400 by norm_num]; linarith [hlog4096])
        (by norm_num)) (by norm_num)
  have ht1_2 : 7000 ≤ t1Threshold 2 (175 / 2048) α_s2 (1 / 20000) := by
    rw [t1Threshold_def, show 1 / (2 * ((1 : ℝ) / 20000) * 2) = 5000 by norm_num]
    have hq_ge : 41 / 10 < (2 / α_s2 ^ 2 - 1) / (1 / (175 / 2048 : ℝ) - 1) := by
      have hnum : 2 / (21 / 100 : ℝ) ^ 2 - 1 ≤ 2 / α_s2 ^ 2 - 1 := by
        linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (sq_pos_of_pos hα2_pos)
          hs2_hi.le]
      linarith [div_le_div_of_nonneg_right hnum (by norm_num : (0 : ℝ) ≤ 1 / (175 / 2048) - 1)]
    have hexp_lt : Real.exp (7 / 5) < 41 / 10 := by
      have h7 : Real.exp 7 < (41 / 10 : ℝ) ^ 5 := by
        have hpow : Real.exp ((7 : ℕ) * 1) < (2719 / 1000 : ℝ) ^ 7 := by
          rw [Real.exp_nat_mul]
          exact pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num))
            (Real.exp_pos 1).le (by decide)
        norm_num at hpow ⊢; linarith only [hpow]
      by_contra h; push Not at h
      have hp := pow_le_pow_left₀ (by norm_num) h 5; rw [← Real.exp_nat_mul] at hp
      norm_num at hp; linarith only [hp, h7]
    have hlog_sub : 7 / 5 < Real.log (2 / α_s2 ^ 2 - 1) - Real.log (1 / (175 / 2048) - 1) := by
      rw [← Real.log_div (sub_pos.mpr (by rw [one_lt_div (sq_pos_of_pos hα2_pos)]; nlinarith)).ne'
        (by norm_num)]
      have h1 := Real.log_lt_log (Real.exp_pos (7 / 5)) (lt_trans hexp_lt hq_ge)
      rwa [Real.log_exp] at h1
    nlinarith
  exact ⟨ht0_2, ht0N_2, ht1_2,
    by rw [t1ThresholdN_two_eq hα2_pos (by norm_num) (by norm_num) (by nlinarith)]; exact ht1_2⟩

private lemma simplified_N3_thresholds :
    let lams : Fin 2 → ℝ := ![300, 225]
    let α_s3 := (55125 / 1048576 : ℝ) ^ ((1 : ℝ) / 3)
    t0ThresholdN 3 (by decide : 0 < 2) lams (1 / 512) α_s3 (1 / 20000) ≤ 7000 ∧
      7000 ≤ t1ThresholdN 3 2 (105 / 1024) α_s3 (1 / 20000) := by
  intro lams α_s3
  obtain ⟨_, _, h3_lo, h3_hi⟩ := simplified_alpha_bounds
  change 37 / 100 < α_s3 at h3_lo
  change α_s3 < 3 / 8 at h3_hi
  have hα3_pos : 0 < α_s3 := lt_trans (by norm_num) h3_lo
  have hlog_8192 : Real.log 8192 - 1 ≤ 9 := by
    rw [show (8192 : ℝ) = 2 ^ 13 by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  have hp1_inv : 1 / α_s3 - 1 / 5 ≤ 100 / 37 - 1 / 5 := by
    linarith [one_div_le_one_div_of_le (by norm_num) h3_lo.le]
  have hden_lb : (37 / 100 : ℝ) ^ 2 ≤ α_s3 ^ 2 := by nlinarith
  have ht0N_3 : t0ThresholdN 3 (by decide : 0 < 2) lams (1 / 512) α_s3 (1 / 20000) ≤ 7000 := by
    rw [t0ThresholdN_def]; refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rcases j with ⟨idx, hidx⟩
    interval_cases idx <;> dsimp [lams]
    · have hceil : (5 - α_s3) / ((1 / 20000) * α_s3 ^ 2 * (3 / 5) * 300) + 1 ≤ 3760 := by
        have hden : (1 / 20000 : ℝ) * (37 / 100) ^ 2 * (3 / 5) * 300 ≤
            (1 / 20000) * α_s3 ^ 2 * (3 / 5) * 300 := by nlinarith
        have hdiv := div_le_div₀ (by norm_num)
          (by linarith only [h3_lo] : 5 - α_s3 ≤ 5 - 37 / 100) (by positivity) hden
        linarith only [hdiv]
      exact le_trans (tNId_three_le_of 5 6 7 8192 279 3760 84 hα3_pos (by norm_num) (by positivity)
        (by linarith [pow_lt_pow_left₀ h3_hi hα3_pos.le (by decide : 3 ≠ 0)])
        (rpow_third_le (by norm_num) (by norm_num) (by norm_num)) (by norm_num) cbrt_300_lo
        cbrt_300_hi.le (by norm_num) (by nlinarith) hceil
        ((cbrt_div_12_eps_le (by norm_num) cbrt_300_lo (by norm_num)).trans (by norm_num))
        (by rw [show (6 : ℝ) / 5 * (1 / 20000) * 300 * 6 = 27 / 250 by norm_num]; linarith)
        (by norm_num)) (by norm_num)
    · have hceil : (5 - α_s3) / ((1 / 20000) * α_s3 ^ 2 * (3 / 5) * 225) + 1 ≤ 5015 := by
        have hden : (1 / 20000 : ℝ) * (37 / 100) ^ 2 * (3 / 5) * 225 ≤
            (1 / 20000) * α_s3 ^ 2 * (3 / 5) * 225 := by nlinarith
        have hdiv := div_le_div₀ (by norm_num)
          (by linarith only [h3_lo] : 5 - α_s3 ≤ 5 - 37 / 100) (by positivity) hden
        linarith only [hdiv]
      exact le_trans (tNId_three_le_of 5 6 7 8192 371 5015 112 hα3_pos (by norm_num) (by positivity)
        (by linarith [pow_lt_pow_left₀ h3_hi hα3_pos.le (by decide : 3 ≠ 0)])
        (rpow_third_le (by norm_num) (by norm_num) (by norm_num)) (by norm_num) cbrt_225_lo
        cbrt_225_hi (by norm_num) (by nlinarith) hceil
        ((cbrt_div_12_eps_le (by norm_num) cbrt_225_lo (by norm_num)).trans (by norm_num))
        (by rw [show (6 : ℝ) / 5 * (1 / 20000) * 225 * 6 = 81 / 1000 by norm_num]; linarith)
        (by norm_num)) (by norm_num)
  have hinv_a : 8 / 3 < 1 / α_s3 :=
    (lt_one_div (by norm_num) hα3_pos).mpr (by rw [one_div_div]; exact h3_hi)
  have ht1N_3 : 7000 ≤ t1ThresholdN 3 2 (105 / 1024) α_s3 (1 / 20000) :=
    t1ThresholdN_three_ge (5 / 9) 7000 hα3_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by
        push_cast
        refine ge_rpow_third (by norm_num) ?_
        have h3 : α_s3 ^ 3 = 55125 / 1048576 :=
          rpow_one_div_pow_nat (N := 3) (by norm_num) (by decide)
        rw [h3]; norm_num)
      (by norm_num at hinv_a ⊢; linarith only [hinv_a])
  exact ⟨ht0N_3, ht1N_3⟩

/-- Simplified `N = 2` and `N = 3` perturbation bounds on the `n = 3, L = 2` joint witness
spectrum `(300, 225, 3/2)` and `(300, 225, 2)`. -/
theorem joint_simplified {What E : Matrix (Fin 3) (Fin 3) ℝ}
    (hWhat : What.IsHermitian) (hE : E.IsHermitian) (hWtilde : (What + E).IsHermitian)
    (hs_H : sortedEig hWhat = ![300, 225, 3 / 2]) (hs_T : sortedEig hWtilde = ![300, 225, 2])
    (hWn : Matrix.spectralNorm (What + E) = 300) :
    let ε_s := (1 : ℝ) / 512; let η := (1 : ℝ) / 20000; let k_s := (7000 : ℕ)
    let ε'_s2 := (175 : ℝ) / 2048; let α_s2 := Real.sqrt (91875 / 2097152)
    let ε'_s3 := (105 : ℝ) / 1024; let α_s3 := (55125 / 1048576 : ℝ) ^ ((1 : ℝ) / 3)
    let lamsT : Fin 2 → ℝ := fun j ↦ max (sortedEig hWtilde (Fin.castLE (by omega) j)) 0
    let rWhat := nuclearEffectiveRank (rankLTrunc hWhat 2)
    let rWtildeL := nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) 2)
    let lam0 := sortedEig hWhat ⟨0, by decide⟩; let mu2 := max (sortedEig hWtilde ⟨2, by decide⟩) 0
    (t0Threshold (by decide : 0 < 2) lamsT ε_s α_s2 η ≤ (k_s : ℝ) ∧
      (k_s : ℝ) ≤ t1Threshold mu2 ε'_s2 α_s2 η ∧
      t0ThresholdN 2 (by decide : 0 < 2) lamsT ε_s α_s2 η ≤ (k_s : ℝ) ∧
      (k_s : ℝ) ≤ t1ThresholdN 2 mu2 ε'_s2 α_s2 η ∧
      |rWhat - nuclearEffectiveRank (dmfProdTraj 2 3 α_s2 η (What + E) k_s)| ≤
        2 * 2 * (Matrix.spectralNorm E / lam0) + 3 * ε_s * rWtildeL) ∧
    (t0ThresholdN 3 (by decide : 0 < 2) lamsT ε_s α_s3 η ≤ (k_s : ℝ) ∧
      (k_s : ℝ) ≤ t1ThresholdN 3 mu2 ε'_s3 α_s3 η ∧
      |rWhat - nuclearEffectiveRank (dmfProdTraj 3 3 α_s3 η (What + E) k_s)| ≤
        2 * 2 * (Matrix.spectralNorm E / lam0) + 3 * ε_s * rWtildeL) := by
  intro ε_s η k_s ε'_s2 α_s2 ε'_s3 α_s3 lamsT rWhat rWtildeL lam0 mu2
  have hH0 : ∀ p, sortedEig hWhat ⟨0, p⟩ = 300 := fun _ ↦ by rw [hs_H]; simp
  have hH0_nat : sortedEig hWhat 0 = 300 := by rw [hs_H]; norm_num
  have hT0 : ∀ p, max (sortedEig hWtilde ⟨0, p⟩) 0 = 300 := fun _ ↦ by rw [hs_T]; simp
  have hT2 : ∀ p, max (sortedEig hWtilde ⟨2, p⟩) 0 = 2 := fun _ ↦ by rw [hs_T]; simp
  have hT2_nat : max (sortedEig hWtilde 2) 0 = 2 := by rw [hs_T]; norm_num
  have hnonneg : ∀ i, 0 ≤ sortedEig hWhat i := fun i ↦ by rw [hs_H]; fin_cases i <;> norm_num
  have hrW : nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) 2) = 7 / 4 := by
    rw [nuclearEffectiveRank_posPart_rankLTrunc (by decide) (by decide) hWtilde]
    simp only [Fin.sum_univ_two, hs_T]; norm_num
  obtain ⟨ht0_2, ht0N_2, ht1_2, ht1N_2⟩ := simplified_N2_thresholds
  obtain ⟨ht0N_3, ht1N_3⟩ := simplified_N3_thresholds
  have hc2 : cConst 2 = 1 / 3 := by rw [cConst_def]; norm_num
  have hc3 : cConst 3 = 2 / 5 := by rw [cConst_def]; norm_num
  have hl2T : lamsT = ![300, 225] := top2_pos_eig_eq 300 225 2 (by norm_num) (by norm_num) hs_T
  have hT0_2 : t0Threshold (by decide : 0 < 2) lamsT ε_s α_s2 η ≤ k_s := by
    rw [hl2T]; exact ht0_2
  have hT1_2 : (k_s : ℝ) ≤ t1Threshold mu2 ε'_s2 α_s2 η := by
    dsimp [mu2]; rw [hT2_nat]; exact ht1_2
  have hT0N_2 : t0ThresholdN 2 (by decide : 0 < 2) lamsT ε_s α_s2 η ≤ k_s := by
    rw [hl2T]; exact ht0N_2
  have hT1N_2 : (k_s : ℝ) ≤ t1ThresholdN 2 mu2 ε'_s2 α_s2 η := by
    dsimp [mu2]; rw [hT2_nat]; exact ht1N_2
  have hT0N_3 : t0ThresholdN 3 (by decide : 0 < 2) lamsT ε_s α_s3 η ≤ k_s := by
    rw [hl2T]; exact ht0N_3
  have hT1N_3 : (k_s : ℝ) ≤ t1ThresholdN 3 mu2 ε'_s3 α_s3 η := by
    dsimp [mu2]; rw [hT2_nat]; exact ht1N_3
  have hs_two := thm_gd_dp_ib_two_simplified (n := 3) (L := 2) (by decide) (by decide) hWhat hE
    hWtilde hnonneg (by rw [hH0 _]; norm_num) (by rw [hT2 _]; norm_num) (ε := ε_s)
    (by norm_num) (by norm_num) (η := η) (by norm_num) (by rw [hWn]; norm_num)
  have hε'2_eq : cConst 2 * min (max (sortedEig hWtilde ⟨0, by decide⟩) 0 /
      max (sortedEig hWtilde ⟨2, by decide⟩) 0 *
      (ε_s * nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) 2) /
        (2 * (((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ))))) 1 = ε'_s2 := by
    rw [hc2, hT0 _, hT2 _, hrW]; push_cast; norm_num [ε_s, ε'_s2]
  have hα2_eq : min (Real.sqrt (ε'_s2 * max (sortedEig hWtilde ⟨0, by decide⟩) 0 *
      (ε_s * nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) 2) /
        (2 * (((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ))))))
      (Real.sqrt (ε'_s2 * max (sortedEig hWtilde ⟨2, by decide⟩) 0)) = α_s2 := by
    rw [hT0 _, hT2 _, hrW]; push_cast
    rw [show ε'_s2 * 300 * (ε_s * (7 / 4) / (2 * ((3 : ℝ) - 2))) = 91875 / 2097152 by
      norm_num [ε'_s2, ε_s]]
    exact min_eq_left (Real.sqrt_le_sqrt (by norm_num [ε'_s2]))
  have hs_two_k := hs_two k_s
  rw [hε'2_eq, hα2_eq] at hs_two_k
  have hs_N3 := thm_gd_dp_ib_simplified (N := 3) (n := 3) (L := 2) (by decide) (by decide)
    (by decide) hWhat hE hWtilde hnonneg (by rw [hH0 _]; norm_num) (by rw [hT2 _]; norm_num)
    (ε := ε_s) (by norm_num) (by norm_num) (η := η) (by norm_num) (by
      rw [hWn, show (2 : ℝ) - 2 / ((3 : ℕ) : ℝ) = 1 + (1 : ℝ) / 3 by norm_num,
        Real.rpow_add (by norm_num), Real.rpow_one]
      refine (lt_div_iff₀ (by positivity)).mpr ?_; norm_num; nlinarith [cbrt_300_hi])
  have hε'3_eq : cConst 3 * min (max (sortedEig hWtilde ⟨0, by decide⟩) 0 /
      max (sortedEig hWtilde ⟨2, by decide⟩) 0 *
      (ε_s * nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) 2) /
        (2 * (((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ))))) 1 = ε'_s3 := by
    rw [hc3, hT0 _, hT2 _, hrW]; push_cast; norm_num [ε_s, ε'_s3]
  have hα3_eq : min ((ε'_s3 * max (sortedEig hWtilde ⟨0, by decide⟩) 0 *
      (ε_s * nuclearEffectiveRank (rankLTrunc (posPart_isHermitian hWtilde) 2) /
        (2 * (((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ))))) ^ ((1 : ℝ) / ((3 : ℕ) : ℝ)))
      ((ε'_s3 * max (sortedEig hWtilde ⟨2, by decide⟩) 0) ^ ((1 : ℝ) / ((3 : ℕ) : ℝ))) = α_s3 := by
    rw [hT0 _, hT2 _, hrW]; push_cast
    rw [show ε'_s3 * 300 * (ε_s * (7 / 4) / (2 * ((3 : ℝ) - 2))) = 55125 / 1048576 by
      norm_num [ε'_s3, ε_s]]
    exact min_eq_left (Real.rpow_le_rpow (by norm_num) (by norm_num [ε'_s3]) (by norm_num))
  have hs_N3_k := hs_N3 k_s
  rw [hε'3_eq, hα3_eq] at hs_N3_k
  exact ⟨⟨hT0_2, hT1_2, hT0N_2, hT1N_2, hs_two_k hT0_2 hT1_2⟩,
    ⟨hT0N_3, hT1N_3, hs_N3_k hT0N_3 hT1N_3⟩⟩

end Papers.arxiv_2605_28613
