module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueyang Zhong, Jun Li, Senthil
   Veeraraghavan, "Childcare Waitlists", arXiv:2610.12732v1, https://arxiv.org/abs/2610.12732.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12732.VerificationComposition
public import Mathlib.Analysis.Convex.Deriv

/-!
# Optimal Waitlist Verification Policy and Comparative Statics

Formalizes the calculus, strict convexity, accuracy threshold `phiMin`, and comparative statics
of the optimal verification frequency `optVerifyFreq` (`prop:optimal_review`) from Section 4 and
Appendix A.4 of Zhong, Li, and Veeraraghavan (`arXiv:2610.12732v1`).

## Main declarations

* `hasDerivAt_verifyCostOfThroughput`, `verifyCostOfThroughput_continuousOn`,
  `verifyCostOfThroughput_strictConvexOn`, `tendsto_verifyCostOfThroughput_atTop`:
  regularity, derivative, strict convexity, and boundary divergence of cost in throughput.
* `optVerifyFreq_nonneg`, `optVerifyFreq_isMinOn`, `optVerifyFreq_unique`: existence and
  uniqueness of the optimal verification frequency.
* `optVerifyFreq_pos_iff`, `optVerifyFreq_eq_zero_of_le`: accuracy threshold `phiMin`.
* `optVerifyFreq_monoOn_s`, `optVerifyFreq_strictMono_s`, `optVerifyFreq_monoOn_r`,
  `optVerifyFreq_strictMono_r`, `optVerifyFreq_antitoneOn_cNu`,
  `optVerifyFreq_strictAnti_cNu`: comparative statics in `s`, `r`, `c_ν`.
* `prop_optimal_review`, `prop_optimal_review_policy`: bundled optimal verification frequency
  statements (`prop:optimal_review`).

## Source correspondence

* `sec4-verification.tex` and `A4-verification.tex`:
  `prop:optimal_review` (`eq:review_threshold`, `eq:xQtotal-e`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_12732

open Filter Real Set Topology

/-! ### Cost Calculus, Strict Convexity, and Accuracy Threshold (`prop:optimal_review`) -/

private lemma verifyFreqOfThroughput_eq_zero {κ δ γ lam p₀ θ φ : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) :
    verifyFreqOfThroughput κ δ γ lam p₀ θ φ (verifyThroughputMin κ δ γ lam) = 0 := by
  rw [verifyFreqOfThroughput_def, verifyThroughputMin_def]
  have hn : lam - κ * γ + γ / δ * (δ * (κ - lam / γ)) = 0 := by
    field_simp [hδ.ne', hγ.ne']; ring
  rw [hn, zero_div]

private lemma deriv_factor_pos_on_Ico {κ δ γ lam p₀ e : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hγ : 0 < γ) (hlam : 0 < lam) (hp₀_le : p₀ ≤ 1) (hcap : κ * γ * δ / (γ + δ) < lam * p₀)
    (he : e ∈ Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ)) :
    0 < (1 + γ / δ) * ((κ * γ * δ / (γ + δ) * (lam - κ * γ * δ / (γ + δ))) /
      (κ * γ - (1 + γ / δ) * e) ^ 2 + (γ / (γ + δ)) ^ 2) := by
  have hm := lt_of_lt_of_le hcap (mul_le_of_le_one_right hlam.le hp₀_le)
  have hAsq := sq_pos_of_pos (aFactor_pos hδ hγ he.2)
  have hC₁ : 0 < κ * γ * δ / (γ + δ) * (lam - κ * γ * δ / (γ + δ)) :=
    mul_pos (by positivity) (sub_pos.mpr hm)
  positivity

private lemma tendsto_aFactor_nhdsGT {κ δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    Tendsto (fun e ↦ κ * γ - (1 + γ / δ) * e)
      (nhdsWithin (verifyThroughputMax κ δ γ) (Set.Iio (verifyThroughputMax κ δ γ)))
      (nhdsWithin 0 (Set.Ioi 0)) := by
  have hA_zero : κ * γ - (1 + γ / δ) * verifyThroughputMax κ δ γ = 0 := by
    rw [verifyThroughputMax_def]; field_simp [hδ.ne', (add_pos hγ hδ).ne']; ring
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (by filter_upwards [self_mem_nhdsWithin] with e he; exact aFactor_pos hδ hγ he)
  rw [← hA_zero]
  exact (by fun_prop : Continuous fun e ↦ κ * γ - (1 + γ / δ) * e).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds

/-- On `(-∞, eMax)`, `verifyCostOfThroughput` has explicit derivative `verifyCostDeriv`. -/
theorem hasDerivAt_verifyCostOfThroughput {κ δ γ lam φ s r cNu e : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (he : e < verifyThroughputMax κ δ γ) :
    HasDerivAt (fun e' ↦ verifyCostOfThroughput κ δ γ lam φ s r cNu e')
      (verifyCostDeriv κ δ γ lam φ s r cNu e) e := by
  have hA_pos := aFactor_pos hδ hγ he
  have hA : HasDerivAt (fun x ↦ κ * γ - (1 + γ / δ) * x) (-(1 + γ / δ)) e := by
    simpa using ((hasDerivAt_id e).const_mul (1 + γ / δ)).const_sub (κ * γ)
  set C₁ := κ * γ * δ / (γ + δ) * (lam - κ * γ * δ / (γ + δ))
  have h3b := ((hA.inv hA_pos.ne').const_mul C₁ |>.add (hasDerivAt_const e
    ((γ / (γ + δ)) * (lam - 2 * (κ * γ * δ / (γ + δ)))))).sub (hA.const_mul ((γ / (γ + δ)) ^ 2))
  have htot := ((hA.const_mul s).add
    ((((hasDerivAt_id e).div_const (κ * δ)).const_sub 1).const_mul (r * κ))).add
    (h3b.const_mul (cNu / φ))
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
  · rw [verifyCostOfThroughput_def]; simp only [div_eq_mul_inv]; rfl
  · rw [verifyCostDeriv_def]; dsimp only [C₁]
    set B := κ * γ - (1 + γ / δ) * e; have hB_ne : B ≠ 0 := hA_pos.ne'
    have h1 : r * κ * -(1 / (κ * δ)) = -(r / δ) := by field_simp [hκ.ne', hδ.ne']
    have h2 : C₁ * (-(-(1 + γ / δ)) / B ^ 2) + 0 - (γ / (γ + δ)) ^ 2 * -(1 + γ / δ) =
        (1 + γ / δ) * (C₁ / B ^ 2 + (γ / (γ + δ)) ^ 2) := by field_simp [hB_ne]; ring
    rw [h1, h2]; ring

/-- `verifyCostOfThroughput` is continuous on `[eMin, eMax)`. -/
theorem verifyCostOfThroughput_continuousOn {κ δ γ lam φ s r cNu : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) :
    ContinuousOn (fun e ↦ verifyCostOfThroughput κ δ γ lam φ s r cNu e)
      (Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ)) :=
  fun _ he ↦ (hasDerivAt_verifyCostOfThroughput hκ hδ hγ he.2).continuousAt.continuousWithinAt

private lemma verifyCostDeriv_strictMonoOn {κ δ γ lam p₀ φ s r cNu : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hγ : 0 < γ) (hlam : 0 < lam) (hp₀_le : p₀ ≤ 1) (hcap : κ * γ * δ / (γ + δ) < lam * p₀)
    (hφ : 0 < φ) (hcNu : 0 < cNu) :
    StrictMonoOn (fun e ↦ verifyCostDeriv κ δ γ lam φ s r cNu e)
      (Set.Iio (verifyThroughputMax κ δ γ)) := by
  intro e₁ he₁ e₂ he₂ hlt
  have hA₁ := aFactor_pos hδ hγ he₁; have hA₂ := aFactor_pos hδ hγ he₂
  have hC₁ : 0 < κ * γ * δ / (γ + δ) * (lam - κ * γ * δ / (γ + δ)) := mul_pos (by positivity)
    (sub_pos.mpr (lt_of_lt_of_le hcap (mul_le_of_le_one_right hlam.le hp₀_le)))
  have hA_lt : κ * γ - (1 + γ / δ) * e₂ < κ * γ - (1 + γ / δ) * e₁ := by
    linarith [mul_lt_mul_of_pos_left hlt (show 0 < 1 + γ / δ by positivity)]
  have hsq_lt : (κ * γ - (1 + γ / δ) * e₂) ^ 2 < (κ * γ - (1 + γ / δ) * e₁) ^ 2 := by nlinarith
  dsimp only; rw [verifyCostDeriv_def, verifyCostDeriv_def]
  have hdiv := div_lt_div_of_pos_left hC₁ (sq_pos_of_pos hA₂) hsq_lt
  linarith [mul_lt_mul_of_pos_left (add_lt_add_right hdiv ((γ / (γ + δ)) ^ 2))
    (show 0 < (cNu / φ) * (1 + γ / δ) by positivity)]

/-- `verifyCostOfThroughput` is strictly convex on `[eMin, eMax)`. -/
theorem verifyCostOfThroughput_strictConvexOn {κ δ γ lam p₀ φ s r cNu : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀_le : p₀ ≤ 1)
    (hcap : κ * γ * δ / (γ + δ) < lam * p₀) (hφ : 0 < φ) (hcNu : 0 < cNu) :
    StrictConvexOn ℝ (Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ))
      (fun e ↦ verifyCostOfThroughput κ δ γ lam φ s r cNu e) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ico _ _)
    (verifyCostOfThroughput_continuousOn hκ hδ hγ) fun e₁ he₁ e₂ he₂ hlt ↦ ?_
  rw [interior_Ico] at he₁ he₂
  rw [(hasDerivAt_verifyCostOfThroughput hκ hδ hγ he₁.2).deriv,
    (hasDerivAt_verifyCostOfThroughput hκ hδ hγ he₂.2).deriv]
  exact verifyCostDeriv_strictMonoOn hκ hδ hγ hlam hp₀_le hcap hφ hcNu he₁.2 he₂.2 hlt

/-- As `e → eMax⁻`, `verifyCostOfThroughput` diverges to `+∞`. -/
theorem tendsto_verifyCostOfThroughput_atTop {κ δ γ lam p₀ φ s r cNu : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀_le : p₀ ≤ 1)
    (hcap : κ * γ * δ / (γ + δ) < lam * p₀) (hφ : 0 < φ) (hcNu : 0 < cNu) :
    Tendsto (fun e ↦ verifyCostOfThroughput κ δ γ lam φ s r cNu e)
      (nhdsWithin (verifyThroughputMax κ δ γ) (Set.Iio (verifyThroughputMax κ δ γ))) atTop := by
  let eMax := verifyThroughputMax κ δ γ; let A : ℝ → ℝ := fun e ↦ κ * γ - (1 + γ / δ) * e
  have hC : 0 < cNu / φ * (κ * γ * δ / (γ + δ) * (lam - κ * γ * δ / (γ + δ))) :=
    mul_pos (div_pos hcNu hφ) (mul_pos (by positivity)
      (sub_pos.mpr (lt_of_lt_of_le hcap (mul_le_of_le_one_right hlam.le hp₀_le))))
  let rest : ℝ → ℝ := fun e ↦ s * A e + r * κ * (1 - e / (κ * δ)) +
    cNu / φ * (γ / (γ + δ) * (lam - 2 * (κ * γ * δ / (γ + δ))) - (γ / (γ + δ)) ^ 2 * A e)
  have hr : Tendsto rest (nhdsWithin eMax (Set.Iio eMax)) (nhds (rest eMax)) :=
    (by fun_prop : Continuous rest).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (((tendsto_inv_nhdsGT_zero.comp (tendsto_aFactor_nhdsGT (κ := κ) hδ hγ)).const_mul_atTop
    hC).atTop_add hr).congr fun e ↦ by rw [verifyCostOfThroughput_def]; dsimp [rest, A]; ring

private lemma tendsto_verifyCostDeriv_atTop {κ δ γ lam p₀ φ s r cNu : ℝ} (hκ : 0 < κ)
    (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀_le : p₀ ≤ 1)
    (hcap : κ * γ * δ / (γ + δ) < lam * p₀) (hφ : 0 < φ) (hcNu : 0 < cNu) :
    Tendsto (fun e ↦ verifyCostDeriv κ δ γ lam φ s r cNu e)
      (nhdsWithin (verifyThroughputMax κ δ γ) (Set.Iio (verifyThroughputMax κ δ γ))) atTop := by
  let eMax := verifyThroughputMax κ δ γ; let A : ℝ → ℝ := fun e ↦ κ * γ - (1 + γ / δ) * e
  have hA2 : Tendsto (fun e ↦ (A e) ^ 2)
      (nhdsWithin eMax (Set.Iio eMax)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using
        ((tendsto_aFactor_nhdsGT (κ := κ) hδ hγ).mono_right nhdsWithin_le_nhds).pow 2)
      (by filter_upwards [self_mem_nhdsWithin] with e he
          exact sq_pos_of_pos (aFactor_pos hδ hγ he))
  have hC : 0 < cNu / φ * (1 + γ / δ) * (κ * γ * δ / (γ + δ) * (lam - κ * γ * δ / (γ + δ))) :=
    mul_pos (by positivity) (mul_pos (by positivity)
      (sub_pos.mpr (lt_of_lt_of_le hcap (mul_le_of_le_one_right hlam.le hp₀_le))))
  refine (((tendsto_inv_nhdsGT_zero.comp hA2).const_mul_atTop hC).atTop_add
    (tendsto_const_nhds (x := -s * (1 + γ / δ) - r / δ +
      cNu / φ * (1 + γ / δ) * (γ / (γ + δ)) ^ 2))).congr fun e ↦ by
    rw [verifyCostDeriv_def]; dsimp [A]; ring

private lemma verifyCostDeriv_at_min_eq {κ δ γ lam p₀ φ s r cNu : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀_le : p₀ ≤ 1)
    (hcap : κ * γ * δ / (γ + δ) < lam * p₀) (hφ : 0 < φ) :
    verifyCostDeriv κ δ γ lam φ s r cNu (verifyThroughputMin κ δ γ lam) =
      (γ / δ) * (cNu / (φ * (1 - δ * (κ * γ - lam) / (lam * γ))) -
        verifyMarginalValue δ γ s r) := by
  have hm := (div_lt_iff₀ (add_pos hγ hδ)).mp
    (lt_of_lt_of_le hcap (mul_le_of_le_one_right hlam.le hp₀_le))
  let D := -(δ * γ * κ) + δ * lam + γ * lam
  have hd : D ≠ 0 := by dsimp [D]; linarith
  have h1α : 1 - δ * (κ * γ - lam) / (lam * γ) = D / (lam * γ) := by
    dsimp [D]; field_simp [hlam.ne', hγ.ne']; ring
  have hA : κ * γ - (1 + γ / δ) * verifyThroughputMin κ δ γ lam = D / γ := by
    dsimp [D]; rw [verifyThroughputMin_def]; field_simp [hδ.ne', hγ.ne']; ring
  have hC : lam - κ * γ * δ / (γ + δ) = D / (γ + δ) := by
    dsimp [D]; field_simp [(add_pos hγ hδ).ne']; ring
  have hp : (κ * γ * δ / (γ + δ) * (D / (γ + δ))) / (D / γ) ^ 2 + (γ / (γ + δ)) ^ 2 =
      γ ^ 2 * (κ * γ * δ + D) / (D * (γ + δ) ^ 2) := by
    field_simp [hd, hγ.ne', (add_pos hγ hδ).ne']
  have hs : κ * γ * δ + D = lam * (γ + δ) := by dsimp [D]; ring
  rw [verifyCostDeriv_def, verifyMarginalValue_def, hA, h1α, hC, hp, hs]
  field_simp [hδ.ne', hγ.ne', hlam.ne', hφ.ne', hd, (add_pos hγ hδ).ne']; ring

section OptimalReview

variable {κ δ γ lam p₀ θ φ s r cNu : ℝ}

private lemma optVerifyThroughput_spec (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam)
    (hp₀_le : p₀ ≤ 1) (hlam_lt : lam < κ * γ) (hcap : κ * γ * δ / (γ + δ) < lam * p₀)
    (hφ : 0 < φ) (hcNu : 0 < cNu) :
    optVerifyThroughput κ δ γ lam φ s r cNu ∈
        Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ) ∧
      (∀ e ∈ Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ),
        e < optVerifyThroughput κ δ γ lam φ s r cNu → verifyCostDeriv κ δ γ lam φ s r cNu e < 0) ∧
      (∀ e ∈ Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ),
        optVerifyThroughput κ δ γ lam φ s r cNu < e → 0 < verifyCostDeriv κ δ γ lam φ s r cNu e) ∧
      (verifyThroughputMin κ δ γ lam < optVerifyThroughput κ δ γ lam φ s r cNu ↔
        verifyCostDeriv κ δ γ lam φ s r cNu (verifyThroughputMin κ δ γ lam) < 0) ∧
      (verifyThroughputMin κ δ γ lam < optVerifyThroughput κ δ γ lam φ s r cNu →
        verifyCostDeriv κ δ γ lam φ s r cNu (optVerifyThroughput κ δ γ lam φ s r cNu) = 0) := by
  let eMin := verifyThroughputMin κ δ γ lam; let eMax := verifyThroughputMax κ δ γ
  let S := {e ∈ Set.Ico eMin eMax | 0 ≤ verifyCostDeriv κ δ γ lam φ s r cNu e}
  have ht := tendsto_verifyCostDeriv_atTop
    (φ := φ) (s := s) (r := r) hκ hδ hγ hlam hp₀_le hcap hφ hcNu
  have hml := (throughput_bounds hδ hγ hlam hp₀_le hlam_lt hcap).2
  obtain ⟨b, hb_pos, hb_mem⟩ := ((ht.eventually_gt_atTop 0).and (Ioo_mem_nhdsLT hml)).exists
  have hS_ne : S.Nonempty := ⟨b, ⟨hb_mem.1.le, hb_mem.2⟩, hb_pos.le⟩
  have hS_bdd : BddBelow S := ⟨eMin, fun _ he ↦ he.1.1⟩
  have hd_mono := verifyCostDeriv_strictMonoOn (s := s) (r := r) hκ hδ hγ hlam hp₀_le hcap hφ hcNu
  rw [optVerifyThroughput_def]
  rcases le_or_gt 0 (verifyCostDeriv κ δ γ lam φ s r cNu eMin) with h0 | h0
  · rw [le_antisymm (csInf_le hS_bdd ⟨⟨le_rfl, hml⟩, h0⟩) (le_csInf hS_ne fun _ h ↦ h.1.1)]
    exact ⟨⟨le_rfl, hml⟩, fun _ he hlt ↦ (hlt.not_ge he.1).elim,
      fun _ he hlt ↦ lt_of_le_of_lt h0 (hd_mono hml he.2 hlt),
      ⟨fun hlt ↦ (lt_irrefl eMin hlt).elim, fun hlt ↦ (h0.not_gt hlt).elim⟩,
      fun hlt ↦ (lt_irrefl eMin hlt).elim⟩
  · have hc : ContinuousOn (fun e ↦ verifyCostDeriv κ δ γ lam φ s r cNu e) (Set.Icc eMin b) :=
      ContinuousOn.add continuousOn_const (ContinuousOn.mul continuousOn_const
        (ContinuousOn.add (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx ↦
          pow_ne_zero 2 (aFactor_pos hδ hγ (lt_of_le_of_lt hx.2 hb_mem.2)).ne')
          continuousOn_const))
    obtain ⟨eStar, hm, hr⟩ := intermediate_value_Icc hb_mem.1.le hc ⟨h0.le, hb_pos.le⟩
    have hico : eStar ∈ Set.Ico eMin eMax := ⟨hm.1, lt_of_le_of_lt hm.2 hb_mem.2⟩
    have hmlt : eMin < eStar := hm.1.lt_of_ne fun h ↦ by rw [← h] at hr; linarith
    have hS_eq : S = Set.Ico eStar eMax := by
      ext e; constructor
      · intro ⟨hi, hn⟩; refine ⟨?_, hi.2⟩; by_contra! hlt; linarith [hd_mono hi.2 hico.2 hlt]
      · intro ⟨hg, hl⟩; refine ⟨⟨hm.1.trans hg, hl⟩, ?_⟩
        exact hg.eq_or_lt.elim (fun h ↦ h ▸ hr.ge) fun h ↦ (hd_mono hico.2 hl h).le.trans' hr.ge
    rw [show sInf S = eStar by rw [hS_eq]; exact csInf_Ico hico.2]
    exact ⟨hico, fun _ he hlt ↦ hr ▸ hd_mono he.2 hico.2 hlt,
      fun _ he hlt ↦ hr ▸ hd_mono hico.2 he.2 hlt, ⟨fun _ ↦ h0, fun _ ↦ hmlt⟩, fun _ ↦ hr⟩

private lemma optVerifyThroughput_isMinOn (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam)
    (hp₀_le : p₀ ≤ 1) (hlam_lt : lam < κ * γ) (hcap : κ * γ * δ / (γ + δ) < lam * p₀)
    (hφ : 0 < φ) (hcNu : 0 < cNu) :
    IsMinOn (fun e ↦ verifyCostOfThroughput κ δ γ lam φ s r cNu e)
      (Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ))
      (optVerifyThroughput κ δ γ lam φ s r cNu) := by
  obtain ⟨he_mem, hlt_neg, hgt_pos, _, _⟩ :=
    optVerifyThroughput_spec hκ hδ hγ hlam hp₀_le hlam_lt hcap hφ hcNu
  intro e he; let g := fun x ↦ verifyCostOfThroughput κ δ γ lam φ s r cNu x
  let eStar := optVerifyThroughput κ δ γ lam φ s r cNu; change g eStar ≤ g e
  rcases lt_trichotomy e eStar with hlt | heq | hgt
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g _ hlt
      ((verifyCostOfThroughput_continuousOn hκ hδ hγ).mono fun _ hx ↦
        ⟨he.1.trans hx.1, lt_of_le_of_lt hx.2 he_mem.2⟩)
      fun _ hx ↦ hasDerivAt_verifyCostOfThroughput hκ hδ hγ (lt_trans hx.2 he_mem.2)
    have hs := hceq ▸ hlt_neg c ⟨he.1.trans hc.1.le, lt_trans hc.2 he_mem.2⟩ hc.2
    rw [div_neg_iff] at hs; rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · rw [heq]
  · obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g _ hgt
      ((verifyCostOfThroughput_continuousOn hκ hδ hγ).mono fun _ hx ↦
        ⟨he_mem.1.trans hx.1, lt_of_le_of_lt hx.2 he.2⟩)
      fun _ hx ↦ hasDerivAt_verifyCostOfThroughput hκ hδ hγ (lt_trans hx.2 he.2)
    have hs := hceq ▸ hgt_pos c ⟨he_mem.1.trans hc.1.le, lt_trans hc.2 he.2⟩ hc.1
    rw [div_pos_iff] at hs; rcases hs with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- `optVerifyFreq` is nonnegative. -/
theorem optVerifyFreq_nonneg (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam)
    (hp₀_le : p₀ ≤ 1) (hθ : 0 < θ) (hlam_lt : lam < κ * γ)
    (hcap : κ * γ * δ / (γ + δ) < lam * p₀) (hφ : 0 < φ) (hcNu : 0 < cNu) :
    0 ≤ optVerifyFreq κ δ γ lam p₀ θ φ s r cNu := by
  rw [optVerifyFreq_def]
  exact verifyFreqOfThroughput_nonneg hκ hδ hγ hlam hp₀_le hθ hlam_lt hcap hφ
    (optVerifyThroughput_spec hκ hδ hγ hlam hp₀_le hlam_lt hcap hφ hcNu).1

variable (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀)
  (hp₀_le : p₀ ≤ 1) (hθ : 0 < θ) (hlam_lt : lam < κ * γ)
  (hcap : κ * γ * δ / (γ + δ) < lam * p₀) (hφ : 0 < φ)

include hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ

/-- `optVerifyFreq` minimizes total expected cost over all `ν ≥ 0`. -/
theorem optVerifyFreq_isMinOn (hcNu : 0 < cNu) :
    IsMinOn (fun ν ↦ verifyTotalCostAt κ δ γ lam p₀ θ φ ν s r cNu) (Set.Ici 0)
      (optVerifyFreq κ δ γ lam p₀ θ φ s r cNu) := by
  intro ν (hν : 0 ≤ ν)
  change verifyTotalCostAt κ δ γ lam p₀ θ φ (optVerifyFreq κ δ γ lam p₀ θ φ s r cNu) s r cNu ≤
    verifyTotalCostAt κ δ γ lam p₀ θ φ ν s r cNu
  have he_opt := (optVerifyThroughput_spec (s := s) (r := r)
    hκ hδ hγ hlam hp₀_le hlam_lt hcap hφ hcNu).1
  have hcomp : verifyThroughputAt κ δ γ lam p₀ θ φ (optVerifyFreq κ δ γ lam p₀ θ φ s r cNu) =
      optVerifyThroughput κ δ γ lam φ s r cNu := by
    rw [optVerifyFreq_def]
    exact verifyThroughputAt_comp_verifyFreqOfThroughput
      hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ he_opt
  rw [verifyTotalCostAt_eq_verifyCostOfThroughput
      hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap s r cNu hφ
      (optVerifyFreq_nonneg (s := s) (r := r) hκ hδ hγ hlam hp₀_le hθ hlam_lt hcap hφ hcNu),
    verifyTotalCostAt_eq_verifyCostOfThroughput
      hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap s r cNu hφ hν, hcomp]
  exact optVerifyThroughput_isMinOn hκ hδ hγ hlam hp₀_le hlam_lt hcap hφ hcNu
    (verifyThroughputAt_mem_Ico hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.le hν)

/-- `optVerifyFreq` is the unique minimizer of total expected cost on `[0, ∞)`. -/
theorem optVerifyFreq_unique (hcNu : 0 < cNu) {ν : ℝ} (hν : 0 ≤ ν)
    (hmin : IsMinOn (fun ν' ↦ verifyTotalCostAt κ δ γ lam p₀ θ φ ν' s r cNu) (Set.Ici 0) ν) :
    ν = optVerifyFreq κ δ γ lam p₀ θ φ s r cNu := by
  have he_opt := (optVerifyThroughput_spec (s := s) (r := r)
    hκ hδ hγ hlam hp₀_le hlam_lt hcap hφ hcNu).1
  have hbij := verifyThroughputAt_bijOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ
  have hsc := verifyCostOfThroughput_strictConvexOn (s := s) (r := r)
    hκ hδ hγ hlam hp₀_le hcap hφ hcNu
  have hmin_e : IsMinOn (fun e ↦ verifyCostOfThroughput κ δ γ lam φ s r cNu e)
      (Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ))
      (verifyThroughputAt κ δ γ lam p₀ θ φ ν) := by
    intro e he; obtain ⟨ν', hν', rfl⟩ := hbij.surjOn he
    have hle : verifyTotalCostAt κ δ γ lam p₀ θ φ ν s r cNu ≤
        verifyTotalCostAt κ δ γ lam p₀ θ φ ν' s r cNu := hmin hν'
    rwa [verifyTotalCostAt_eq_verifyCostOfThroughput
        hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap s r cNu hφ hν,
      verifyTotalCostAt_eq_verifyCostOfThroughput
        hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap s r cNu hφ hν'] at hle
  have he_eq := hsc.eq_of_isMinOn hmin_e
    (optVerifyThroughput_isMinOn hκ hδ hγ hlam hp₀_le hlam_lt hcap hφ hcNu)
    (hbij.mapsTo hν) he_opt
  have hcomp : verifyThroughputAt κ δ γ lam p₀ θ φ (optVerifyFreq κ δ γ lam p₀ θ φ s r cNu) =
      optVerifyThroughput κ δ γ lam φ s r cNu := by
    rw [optVerifyFreq_def]
    exact verifyThroughputAt_comp_verifyFreqOfThroughput
      hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ he_opt
  exact hbij.injOn hν (optVerifyFreq_nonneg (s := s) (r := r)
    hκ hδ hγ hlam hp₀_le hθ hlam_lt hcap hφ hcNu) (he_eq.trans hcomp.symm)

private lemma optVerifyFreq_pos_iff_throughput (hcNu : 0 < cNu) :
    0 < optVerifyFreq κ δ γ lam p₀ θ φ s r cNu ↔
      verifyThroughputMin κ δ γ lam < optVerifyThroughput κ δ γ lam φ s r cNu := by
  have he_opt := (optVerifyThroughput_spec (s := s) (r := r)
    hκ hδ hγ hlam hp₀_le hlam_lt hcap hφ hcNu).1
  rw [optVerifyFreq_def, ← verifyFreqOfThroughput_eq_zero (κ := κ) (p₀ := p₀) (θ := θ) (φ := φ)
    hδ hγ]
  exact ⟨fun hlt ↦ lt_of_le_of_ne he_opt.1
      (fun heq ↦ by rw [← heq] at hlt; exact lt_irrefl _ hlt),
    fun hlt ↦ verifyFreqOfThroughput_strictMonoOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ
      ⟨le_rfl, (throughput_bounds hδ hγ hlam hp₀_le hlam_lt hcap).2⟩ he_opt hlt⟩

/-- Verification is strictly beneficial (`0 < ν*`) if and only if `phiMin < φ`. -/
theorem optVerifyFreq_pos_iff (hs : 0 < s) (hr : 0 < r) (hcNu : 0 < cNu) :
    0 < optVerifyFreq κ δ γ lam p₀ θ φ s r cNu ↔ phiMin κ δ γ lam s r cNu < φ := by
  have hs1 := optVerifyFreq_pos_iff_throughput (s := s) (r := r)
    hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hcNu
  have hs2 := (optVerifyThroughput_spec
    (s := s) (r := r) hκ hδ hγ hlam hp₀_le hlam_lt hcap hφ hcNu).2.2.2.1
  have hs3 : verifyCostDeriv κ δ γ lam φ s r cNu (verifyThroughputMin κ δ γ lam) < 0 ↔
      phiMin κ δ γ lam s r cNu < φ := by
    rw [verifyCostDeriv_at_min_eq (p₀ := p₀) hδ hγ hlam hp₀_le hcap hφ, phiMin_def]
    have hV : 0 < verifyMarginalValue δ γ s r := by rw [verifyMarginalValue_def]; positivity
    have h1α : 0 < 1 - δ * (κ * γ - lam) / (lam * γ) := by
      have hm := (div_lt_iff₀ (add_pos hγ hδ)).mp
        (lt_of_lt_of_le hcap (mul_le_of_le_one_right hlam.le hp₀_le))
      have heq : 1 - δ * (κ * γ - lam) / (lam * γ) =
          (lam * (γ + δ) - κ * γ * δ) / (lam * γ) := by field_simp [hlam.ne', hγ.ne']; ring
      rw [heq]; positivity
    rw [← mul_zero (γ / δ), mul_lt_mul_iff_right₀ (div_pos hγ hδ), sub_neg,
      div_lt_iff₀ (mul_pos hφ h1α), div_lt_iff₀ (mul_pos hV h1α), mul_left_comm]
  exact hs1.trans (hs2.trans hs3)

/-- When accuracy does not exceed `phiMin`, zero verification (`ν* = 0`) is optimal. -/
theorem optVerifyFreq_eq_zero_of_le (hs : 0 < s) (hr : 0 < r) (hcNu : 0 < cNu)
    (hφ_le : φ ≤ phiMin κ δ γ lam s r cNu) : optVerifyFreq κ δ γ lam p₀ θ φ s r cNu = 0 := by
  have hnn := optVerifyFreq_nonneg (s := s) (r := r)
    hκ hδ hγ hlam hp₀_le hθ hlam_lt hcap hφ hcNu
  by_contra hne
  have hpos := (optVerifyFreq_pos_iff
    hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hs hr hcNu).mp (lt_of_le_of_ne hnn (Ne.symm hne))
  linarith

private lemma optVerifyFreq_le_of_deriv_le {s₁ r₁ c₁ s₂ r₂ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hd : ∀ e ∈ Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ),
      verifyCostDeriv κ δ γ lam φ s₂ r₂ c₂ e ≤ verifyCostDeriv κ δ γ lam φ s₁ r₁ c₁ e) :
    optVerifyFreq κ δ γ lam p₀ θ φ s₁ r₁ c₁ ≤ optVerifyFreq κ δ γ lam p₀ θ φ s₂ r₂ c₂ := by
  obtain ⟨he₁, _, _, _, hroot₁⟩ := optVerifyThroughput_spec
    (s := s₁) (r := r₁) hκ hδ hγ hlam hp₀_le hlam_lt hcap hφ hc₁
  obtain ⟨he₂, _, hgt₂, _, _⟩ := optVerifyThroughput_spec
    (s := s₂) (r := r₂) hκ hδ hγ hlam hp₀_le hlam_lt hcap hφ hc₂
  have he_le : optVerifyThroughput κ δ γ lam φ s₁ r₁ c₁ ≤
      optVerifyThroughput κ δ γ lam φ s₂ r₂ c₂ := by
    by_contra! hlt; linarith [hroot₁ (lt_of_le_of_lt he₂.1 hlt), hgt₂ _ he₁ hlt, hd _ he₁]
  rw [optVerifyFreq_def, optVerifyFreq_def]
  exact (verifyFreqOfThroughput_strictMonoOn
    hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ).monotoneOn he₁ he₂ he_le

private lemma optVerifyFreq_lt_of_deriv_lt {s₁ r₁ c₁ s₂ r₂ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hd : ∀ e ∈ Set.Ico (verifyThroughputMin κ δ γ lam) (verifyThroughputMax κ δ γ),
      verifyCostDeriv κ δ γ lam φ s₂ r₂ c₂ e < verifyCostDeriv κ δ γ lam φ s₁ r₁ c₁ e)
    (hpos₂ : 0 < optVerifyFreq κ δ γ lam p₀ θ φ s₂ r₂ c₂) :
    optVerifyFreq κ δ γ lam p₀ θ φ s₁ r₁ c₁ < optVerifyFreq κ δ γ lam p₀ θ φ s₂ r₂ c₂ := by
  obtain ⟨he₁, _, _, _, hroot₁⟩ := optVerifyThroughput_spec
    (s := s₁) (r := r₁) hκ hδ hγ hlam hp₀_le hlam_lt hcap hφ hc₁
  obtain ⟨he₂, _, _, _, hroot₂⟩ := optVerifyThroughput_spec
    (s := s₂) (r := r₂) hκ hδ hγ hlam hp₀_le hlam_lt hcap hφ hc₂
  have hm₂ := (optVerifyFreq_pos_iff_throughput (s := s₂) (r := r₂)
    hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hc₂).mp hpos₂
  have he_lt : optVerifyThroughput κ δ γ lam φ s₁ r₁ c₁ <
      optVerifyThroughput κ δ γ lam φ s₂ r₂ c₂ := by
    have hp₁ : 0 < verifyCostDeriv κ δ γ lam φ s₁ r₁ c₁
        (optVerifyThroughput κ δ γ lam φ s₂ r₂ c₂) := by linarith [hroot₂ hm₂, hd _ he₂]
    rcases he₁.1.eq_or_lt with hmin₁ | hgt₁
    · rwa [← hmin₁]
    · by_contra! hle; rcases hle.eq_or_lt with heq | hlt
      · rw [heq] at hp₁; linarith [hroot₁ hgt₁]
      · linarith [verifyCostDeriv_strictMonoOn (s := s₁) (r := r₁)
          hκ hδ hγ hlam hp₀_le hcap hφ hc₁ he₂.2 he₁.2 hlt, hroot₁ hgt₁]
  rw [optVerifyFreq_def, optVerifyFreq_def]
  exact verifyFreqOfThroughput_strictMonoOn
    hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ he₁ he₂ he_lt

/-- Optimal verification frequency is nondecreasing in wasted-offer cost `s`. -/
theorem optVerifyFreq_monoOn_s {r cNu : ℝ} (hcNu : 0 < cNu) :
    MonotoneOn (fun s ↦ optVerifyFreq κ δ γ lam p₀ θ φ s r cNu) (Set.Ioi 0) := by
  intro s₁ _ s₂ _ hle
  refine optVerifyFreq_le_of_deriv_le hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hcNu hcNu
    fun e _ ↦ by rw [verifyCostDeriv_def, verifyCostDeriv_def]; linarith
      [mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1 + γ / δ)]

/-- Optimal verification frequency strictly increases in wasted-offer cost `s` while positive. -/
theorem optVerifyFreq_strictMono_s {r cNu s₁ s₂ : ℝ} (hcNu : 0 < cNu)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hlt : s₁ < s₂)
    (hpos : 0 < optVerifyFreq κ δ γ lam p₀ θ φ s₁ r cNu ∨
      0 < optVerifyFreq κ δ γ lam p₀ θ φ s₂ r cNu) :
    optVerifyFreq κ δ γ lam p₀ θ φ s₁ r cNu < optVerifyFreq κ δ γ lam p₀ θ φ s₂ r cNu := by
  have hp₂ := hpos.elim (fun h ↦ lt_of_lt_of_le h (optVerifyFreq_monoOn_s
    hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hcNu hs₁ hs₂ hlt.le)) id
  refine optVerifyFreq_lt_of_deriv_lt hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hcNu hcNu
    (fun e _ ↦ by rw [verifyCostDeriv_def, verifyCostDeriv_def]; linarith
      [mul_lt_mul_of_pos_right hlt (by positivity : 0 < 1 + γ / δ)]) hp₂

/-- Optimal verification frequency is nondecreasing in idle-slot cost `r`. -/
theorem optVerifyFreq_monoOn_r {s cNu : ℝ} (hcNu : 0 < cNu) :
    MonotoneOn (fun r ↦ optVerifyFreq κ δ γ lam p₀ θ φ s r cNu) (Set.Ioi 0) := by
  intro r₁ _ r₂ _ hle
  refine optVerifyFreq_le_of_deriv_le hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hcNu hcNu
    fun e _ ↦ by rw [verifyCostDeriv_def, verifyCostDeriv_def]; linarith
      [div_le_div_of_nonneg_right hle hδ.le]

/-- Optimal verification frequency strictly increases in idle-slot cost `r` while positive. -/
theorem optVerifyFreq_strictMono_r {s cNu r₁ r₂ : ℝ} (hcNu : 0 < cNu)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hlt : r₁ < r₂)
    (hpos : 0 < optVerifyFreq κ δ γ lam p₀ θ φ s r₁ cNu ∨
      0 < optVerifyFreq κ δ γ lam p₀ θ φ s r₂ cNu) :
    optVerifyFreq κ δ γ lam p₀ θ φ s r₁ cNu < optVerifyFreq κ δ γ lam p₀ θ φ s r₂ cNu := by
  have hp₂ := hpos.elim (fun h ↦ lt_of_lt_of_le h (optVerifyFreq_monoOn_r
    hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hcNu hr₁ hr₂ hlt.le)) id
  refine optVerifyFreq_lt_of_deriv_lt hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hcNu hcNu
    (fun e _ ↦ by rw [verifyCostDeriv_def, verifyCostDeriv_def]; linarith
      [div_lt_div_of_pos_right hlt hδ]) hp₂

/-- Optimal verification frequency is nonincreasing in per-contact cost `c_ν`. -/
theorem optVerifyFreq_antitoneOn_cNu {s r : ℝ} :
    AntitoneOn (fun cNu ↦ optVerifyFreq κ δ γ lam p₀ θ φ s r cNu) (Set.Ioi 0) := by
  intro c₁ (hc₁ : 0 < c₁) c₂ (hc₂ : 0 < c₂) hle
  refine optVerifyFreq_le_of_deriv_le hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hc₂ hc₁
    fun e he ↦ ?_
  rw [verifyCostDeriv_def, verifyCostDeriv_def]
  linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hφ.le)
    (deriv_factor_pos_on_Ico hκ hδ hγ hlam hp₀_le hcap he).le]

/-- Optimal verification frequency strictly decreases in per-contact cost `c_ν` while positive. -/
theorem optVerifyFreq_strictAnti_cNu {s r c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlt : c₁ < c₂)
    (hpos : 0 < optVerifyFreq κ δ γ lam p₀ θ φ s r c₁ ∨
      0 < optVerifyFreq κ δ γ lam p₀ θ φ s r c₂) :
    optVerifyFreq κ δ γ lam p₀ θ φ s r c₂ < optVerifyFreq κ δ γ lam p₀ θ φ s r c₁ := by
  have hp₁ := hpos.elim id (fun h ↦ lt_of_lt_of_le h (optVerifyFreq_antitoneOn_cNu
    hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hc₁ hc₂ hlt.le))
  refine optVerifyFreq_lt_of_deriv_lt hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hc₂ hc₁
    (fun e he ↦ ?_) hp₁
  rw [verifyCostDeriv_def, verifyCostDeriv_def]
  linarith [mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt hφ)
    (deriv_factor_pos_on_Ico hκ hδ hγ hlam hp₀_le hcap he)]

end OptimalReview

/-- Existence, uniqueness, accuracy threshold, and comparative statics of the optimal
verification frequency (`prop:optimal_review`). -/
theorem prop_optimal_review {κ δ γ lam p₀ θ φ s r cNu : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hγ : 0 < γ) (hlam : 0 < lam) (hp₀ : 0 < p₀)
    (hp₀_le : p₀ ≤ 1) (hθ : 0 < θ) (hlam_lt : lam < κ * γ)
    (hcap : κ * γ * δ / (γ + δ) < lam * p₀) (hφ : φ ∈ Set.Ioc 0 1)
    (hs : 0 < s) (hr : 0 < r) (hcNu : 0 < cNu) :
    (0 ≤ optVerifyFreq κ δ γ lam p₀ θ φ s r cNu ∧
      IsMinOn (fun ν ↦ verifyTotalCostAt κ δ γ lam p₀ θ φ ν s r cNu) (Set.Ici 0)
        (optVerifyFreq κ δ γ lam p₀ θ φ s r cNu) ∧
      (∀ ν ∈ Set.Ici 0, IsMinOn (fun ν' ↦ verifyTotalCostAt κ δ γ lam p₀ θ φ ν' s r cNu)
        (Set.Ici 0) ν → ν = optVerifyFreq κ δ γ lam p₀ θ φ s r cNu)) ∧
    ((0 < optVerifyFreq κ δ γ lam p₀ θ φ s r cNu ↔ phiMin κ δ γ lam s r cNu < φ) ∧
      (φ ≤ phiMin κ δ γ lam s r cNu → optVerifyFreq κ δ γ lam p₀ θ φ s r cNu = 0)) ∧
    (MonotoneOn (fun s' ↦ optVerifyFreq κ δ γ lam p₀ θ φ s' r cNu) (Set.Ioi 0) ∧
      (∀ s₁ ∈ Set.Ioi 0, ∀ s₂ ∈ Set.Ioi 0, s₁ < s₂ →
        (0 < optVerifyFreq κ δ γ lam p₀ θ φ s₁ r cNu ∨
          0 < optVerifyFreq κ δ γ lam p₀ θ φ s₂ r cNu) →
        optVerifyFreq κ δ γ lam p₀ θ φ s₁ r cNu < optVerifyFreq κ δ γ lam p₀ θ φ s₂ r cNu) ∧
      MonotoneOn (fun r' ↦ optVerifyFreq κ δ γ lam p₀ θ φ s r' cNu) (Set.Ioi 0) ∧
      (∀ r₁ ∈ Set.Ioi 0, ∀ r₂ ∈ Set.Ioi 0, r₁ < r₂ →
        (0 < optVerifyFreq κ δ γ lam p₀ θ φ s r₁ cNu ∨
          0 < optVerifyFreq κ δ γ lam p₀ θ φ s r₂ cNu) →
        optVerifyFreq κ δ γ lam p₀ θ φ s r₁ cNu < optVerifyFreq κ δ γ lam p₀ θ φ s r₂ cNu) ∧
      AntitoneOn (fun c' ↦ optVerifyFreq κ δ γ lam p₀ θ φ s r c') (Set.Ioi 0) ∧
      (∀ c₁ ∈ Set.Ioi 0, ∀ c₂ ∈ Set.Ioi 0, c₁ < c₂ →
        (0 < optVerifyFreq κ δ γ lam p₀ θ φ s r c₁ ∨
          0 < optVerifyFreq κ δ γ lam p₀ θ φ s r c₂) →
        optVerifyFreq κ δ γ lam p₀ θ φ s r c₂ < optVerifyFreq κ δ γ lam p₀ θ φ s r c₁)) :=
  ⟨⟨optVerifyFreq_nonneg hκ hδ hγ hlam hp₀_le hθ hlam_lt hcap hφ.1 hcNu,
    optVerifyFreq_isMinOn hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1 hcNu,
    fun _ hν hmin ↦ optVerifyFreq_unique
      hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1 hcNu hν hmin⟩,
   ⟨optVerifyFreq_pos_iff hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1 hs hr hcNu,
    fun hle ↦ optVerifyFreq_eq_zero_of_le
      hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1 hs hr hcNu hle⟩,
   ⟨optVerifyFreq_monoOn_s hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1 hcNu,
    fun _ hs₁ _ hs₂ hlt hpos ↦ optVerifyFreq_strictMono_s
      hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1 hcNu hs₁ hs₂ hlt hpos,
    optVerifyFreq_monoOn_r hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1 hcNu,
    fun _ hr₁ _ hr₂ hlt hpos ↦ optVerifyFreq_strictMono_r
      hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1 hcNu hr₁ hr₂ hlt hpos,
    optVerifyFreq_antitoneOn_cNu hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1,
    fun _ hc₁ _ hc₂ hlt hpos ↦ optVerifyFreq_strictAnti_cNu
      hκ hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ.1 hc₁ hc₂ hlt hpos⟩⟩

/-- `ChildcareClassroom` and `VerificationPolicy` form of `prop_optimal_review`. -/
theorem prop_optimal_review_policy (c : ChildcareClassroom) (p : VerificationPolicy)
    (hK : 0 < c.slots) (hδ : 0 < c.departureRate) (hγ : 0 < c.offerRate)
    (hlam : 0 < c.arrivalRate) (hp₀ : 0 < c.initAcceptProb) (hp₀_le : c.initAcceptProb ≤ 1)
    (hθ : 0 < c.impatienceRate) (hlam_lt : c.arrivalRate < (c.slots : ℝ) * c.offerRate)
    (hcap : (c.slots : ℝ) * c.offerRate * c.departureRate /
      (c.offerRate + c.departureRate) < c.arrivalRate * c.initAcceptProb)
    (hφ : p.accuracy ∈ Set.Ioc 0 1) (hs : 0 < p.offerCost) (hr : 0 < p.idleCost)
    (hcNu : 0 < p.contactCost) :
    (0 ≤ optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb
        c.impatienceRate p.accuracy p.offerCost p.idleCost p.contactCost ∧
      IsMinOn (fun ν ↦ verifyTotalCostAt (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
          c.initAcceptProb c.impatienceRate p.accuracy ν p.offerCost p.idleCost p.contactCost)
        (Set.Ici 0)
        (optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb
          c.impatienceRate p.accuracy p.offerCost p.idleCost p.contactCost) ∧
      (∀ ν ∈ Set.Ici 0, IsMinOn (fun ν' ↦ verifyTotalCostAt (c.slots : ℝ) c.departureRate
          c.offerRate c.arrivalRate c.initAcceptProb c.impatienceRate p.accuracy ν' p.offerCost
          p.idleCost p.contactCost) (Set.Ici 0) ν →
        ν = optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
          c.initAcceptProb c.impatienceRate p.accuracy p.offerCost p.idleCost p.contactCost)) ∧
    ((0 < optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb
        c.impatienceRate p.accuracy p.offerCost p.idleCost p.contactCost ↔
      phiMin (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p.offerCost p.idleCost
        p.contactCost < p.accuracy) ∧
      (p.accuracy ≤ phiMin (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate p.offerCost
          p.idleCost p.contactCost →
        optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb
          c.impatienceRate p.accuracy p.offerCost p.idleCost p.contactCost = 0)) ∧
    (MonotoneOn (fun s' ↦ optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
        c.initAcceptProb c.impatienceRate p.accuracy s' p.idleCost p.contactCost) (Set.Ioi 0) ∧
      (∀ s₁ ∈ Set.Ioi 0, ∀ s₂ ∈ Set.Ioi 0, s₁ < s₂ →
        (0 < optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
            c.initAcceptProb c.impatienceRate p.accuracy s₁ p.idleCost p.contactCost ∨
          0 < optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
            c.initAcceptProb c.impatienceRate p.accuracy s₂ p.idleCost p.contactCost) →
        optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb
          c.impatienceRate p.accuracy s₁ p.idleCost p.contactCost <
        optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb
          c.impatienceRate p.accuracy s₂ p.idleCost p.contactCost) ∧
      MonotoneOn (fun r' ↦ optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
        c.initAcceptProb c.impatienceRate p.accuracy p.offerCost r' p.contactCost) (Set.Ioi 0) ∧
      (∀ r₁ ∈ Set.Ioi 0, ∀ r₂ ∈ Set.Ioi 0, r₁ < r₂ →
        (0 < optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
            c.initAcceptProb c.impatienceRate p.accuracy p.offerCost r₁ p.contactCost ∨
          0 < optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
            c.initAcceptProb c.impatienceRate p.accuracy p.offerCost r₂ p.contactCost) →
        optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb
          c.impatienceRate p.accuracy p.offerCost r₁ p.contactCost <
        optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb
          c.impatienceRate p.accuracy p.offerCost r₂ p.contactCost) ∧
      AntitoneOn (fun c' ↦ optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
        c.initAcceptProb c.impatienceRate p.accuracy p.offerCost p.idleCost c') (Set.Ioi 0) ∧
      (∀ c₁ ∈ Set.Ioi 0, ∀ c₂ ∈ Set.Ioi 0, c₁ < c₂ →
        (0 < optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
            c.initAcceptProb c.impatienceRate p.accuracy p.offerCost p.idleCost c₁ ∨
          0 < optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate
            c.initAcceptProb c.impatienceRate p.accuracy p.offerCost p.idleCost c₂) →
        optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb
          c.impatienceRate p.accuracy p.offerCost p.idleCost c₂ <
        optVerifyFreq (c.slots : ℝ) c.departureRate c.offerRate c.arrivalRate c.initAcceptProb
          c.impatienceRate p.accuracy p.offerCost p.idleCost c₁)) :=
  prop_optimal_review (Nat.cast_pos.mpr hK) hδ hγ hlam hp₀ hp₀_le hθ hlam_lt hcap hφ hs hr hcNu

end Papers.arxiv_2610_12732
