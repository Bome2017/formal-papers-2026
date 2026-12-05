module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.WorstCaseCounterexample

import all Papers.arxiv_2608_18391.WorstCaseCounterexample
import all Papers.arxiv_2608_18391.Method
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rational-to-Real Bridge and Initial Policy `init1` for `lem:worst-case`

This module bridges the certified rational model and admissible-box tables in
`Papers/arxiv_2608_18391/WorstCaseCounterexample.lean` to real-valued `cexFamily` probabilities
and `AQuTe-CUSUM` sliding-window MLEs (`Method.lean`), and exports the constant initial
quantization policy `init1`.

## Main declarations

- `Papers.arxiv_2608_18391.init1`, `Papers.arxiv_2608_18391.init1_def`: constant initial
  policy `(1, 1)` on `[0, 1]`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:MainResult`, Lemma `lem:worst-case` (`ITW_Final_Final.tex:514-522`): internal
  rational-to-real bridge lemmas used by the Markov-chain counterexample proof.
-/

namespace Papers.arxiv_2608_18391

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Rational-to-Real Bridge for `cexFamily`, MLEs, and Boxes -/

noncomputable def fin3Theta (k : Fin 3) : ℝ := (k.1 : ℝ) + 1

lemma fin3Theta_def (k : Fin 3) : fin3Theta k = (k.1 : ℝ) + 1 := (rfl)

lemma fin3Theta_mem (k : Fin 3) : fin3Theta k ∈ ({1, 2, 3} : Set ℝ) := by
  fin_cases k <;> norm_num [fin3Theta_def]

lemma exists_fin3Theta_of_mem {θ : ℝ} (hθ : θ ∈ ({1, 2, 3} : Set ℝ)) :
    ∃ k : Fin 3, θ = fin3Theta k := by
  rcases hθ with rfl | rfl | rfl
  · exact ⟨0, by norm_num [fin3Theta_def]⟩
  · exact ⟨1, by norm_num [fin3Theta_def]⟩
  · exact ⟨2, by norm_num [fin3Theta_def]⟩

lemma fin3Theta_inj {k₁ k₂ : Fin 3} (h : fin3Theta k₁ = fin3Theta k₂) : k₁ = k₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> simp [fin3Theta_def] at h ⊢

lemma aquteOptThresh_cexFamily_fin3 (k : Fin 3) :
    aquteOptThresh cexFamily 0 0 1 (fin3Theta k) = ((tauStarQ k).1 : ℝ) := by
  fin_cases k
  · simpa [fin3Theta_def, tauStarQ_def] using aquteOptThresh_cexFamily_one
  · norm_num [fin3Theta_def, tauStarQ_def]
    exact aquteOptThresh_cexFamily_two
  · norm_num [fin3Theta_def, tauStarQ_def]
    exact aquteOptThresh_cexFamily_three

lemma bitProb_boolToBit_cex (b : Bool) (θ τ : ℝ) :
    bitProb cexFamily (boolToBit b) θ τ =
      if b then cdf (cexFamily θ) τ else 1 - cdf (cexFamily θ) τ := by
  cases b <;> simp [boolToBit_def, bitProb_one, bitProb_neg_one]

lemma qReal_a0N (k : Fin 4) : qReal (a0N k) = cexA0 (k.1 : ℝ) := by
  fin_cases k <;> norm_num [a0N_def, qReal_def, cexA0_def]

lemma qReal_b0N (k : Fin 4) : qReal (b0N k) = cexB0 (k.1 : ℝ) := by
  fin_cases k <;> norm_num [b0N_def, qReal_def, cexB0_def]

lemma a0N_pos (k : Fin 4) :
    0 < (a0N k).1 ∧ (a0N k).1 < (a0N k).2 ∧ 0 < (a0N k).2 := by
  fin_cases k <;> decide

lemma b0N_pos (k : Fin 4) :
    0 < (b0N k).1 ∧ (b0N k).1 < (b0N k).2 ∧ 0 < (b0N k).2 := by
  fin_cases k <;> decide

lemma qN_valid {k : Fin 4} {t : QN} (ht1 : t.1 ≤ t.2) (ht2 : 0 < t.2) :
    0 < (qN k t).1 ∧ (qN k t).1 < (qN k t).2 ∧ 0 < (qN k t).2 := by
  have ha := a0N_pos k
  have hb := b0N_pos k
  rw [qN_def]
  dsimp only
  have h1 : 0 < (t.2 - t.1) * (a0N k).1 * (b0N k).2 + t.1 * (b0N k).1 * (a0N k).2 := by
    rcases Nat.eq_zero_or_pos t.1 with h0 | hpos
    · rw [h0, Nat.sub_zero]
      exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos ht2 ha.1) hb.2.2) _
    · exact Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos hpos hb.1) ha.2.2)
  have h2 : (t.2 - t.1) * (a0N k).1 * (b0N k).2 + t.1 * (b0N k).1 * (a0N k).2 <
      t.2 * (a0N k).2 * (b0N k).2 := by
    have ha1 : (t.2 - t.1) * (a0N k).1 * (b0N k).2 ≤
        (t.2 - t.1) * (a0N k).2 * (b0N k).2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha.2.1.le)
    have hb1 : t.1 * (b0N k).1 * (a0N k).2 ≤ t.1 * (b0N k).2 * (a0N k).2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb.2.1.le)
    have hsplit : (t.2 - t.1) * (a0N k).2 * (b0N k).2 + t.1 * (b0N k).2 * (a0N k).2 =
        t.2 * (a0N k).2 * (b0N k).2 := by
      calc (t.2 - t.1) * (a0N k).2 * (b0N k).2 + t.1 * (b0N k).2 * (a0N k).2
          = ((t.2 - t.1) + t.1) * ((a0N k).2 * (b0N k).2) := by ring
        _ = t.2 * (a0N k).2 * (b0N k).2 := by rw [Nat.sub_add_cancel ht1]; ring
    rcases Nat.eq_zero_or_pos t.1 with h0 | hpos
    · have ha_lt : (t.2 - t.1) * (a0N k).1 * (b0N k).2 <
          (t.2 - t.1) * (a0N k).2 * (b0N k).2 :=
        Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_left ha.2.1 (Nat.sub_pos_of_lt (h0 ▸ ht2))) hb.2.2
      omega
    · have hb_lt : t.1 * (b0N k).1 * (a0N k).2 < t.1 * (b0N k).2 * (a0N k).2 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hb.2.1 hpos) ha.2.2
      omega
  exact ⟨h1, h2, Nat.mul_pos (Nat.mul_pos ht2 ha.2.2) hb.2.2⟩

lemma pbN_valid (b : Bool) {k : Fin 4} {t : QN} (ht1 : t.1 ≤ t.2) (ht2 : 0 < t.2) :
    0 < (pbN b k t).1 ∧ (pbN b k t).1 < (pbN b k t).2 ∧ 0 < (pbN b k t).2 := by
  have hq := qN_valid (k := k) ht1 ht2
  cases b
  · rw [pbN_def]; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨Nat.sub_pos_of_lt hq.2.1, Nat.sub_lt hq.2.2 hq.1, hq.2.2⟩
  · simpa [pbN_def] using hq

lemma qReal_qN {k : Fin 4} {t : QN} (ht1 : t.1 ≤ t.2) (ht2 : 0 < t.2) :
    qReal (qN k t) = cdf (cexFamily (k.1 : ℝ)) (qReal t) := by
  have ha := a0N_pos k
  have hb := b0N_pos k
  have ht_mem : qReal t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [qReal_def]
    exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (Nat.cast_pos.mpr ht2)).mpr (Nat.cast_le.mpr ht1)⟩
  rw [cdf_cexFamily_of_mem ht_mem, ← qReal_a0N k, ← qReal_b0N k]
  simp only [qReal_def, qN_def]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub ht1, Nat.cast_mul, Nat.cast_mul]
  have ha2 : ((a0N k).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.2.2.ne'
  have hb2 : ((b0N k).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.2.2.ne'
  have ht2' : (t.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht2.ne'
  field_simp [ha2, hb2, ht2']

lemma qReal_pbN (b : Bool) {k : Fin 4} {t : QN} (ht1 : t.1 ≤ t.2) (ht2 : 0 < t.2) :
    qReal (pbN b k t) = bitProb cexFamily (boolToBit b) (k.1 : ℝ) (qReal t) := by
  have hq := qN_valid (k := k) ht1 ht2
  rw [bitProb_boolToBit_cex, ← qReal_qN (k := k) ht1 ht2]
  cases b
  · rw [pbN_def, qReal_def, qReal_def]
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hq.2.1.le]
    have hden : ((qN k t).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.2.2.ne'
    field_simp [hden]
  · simp [pbN_def]

lemma pbN_fin3 (b : Bool) (k : Fin 3) {t : QN} (ht1 : t.1 ≤ t.2) (ht2 : 0 < t.2) :
    qReal (pbN b (modelFin4 k) t) =
      bitProb cexFamily (boolToBit b) (fin3Theta k) (qReal t) := by
  rw [qReal_pbN b ht1 ht2]
  congr 1
  simp [modelFin4_def, fin3Theta_def]

lemma bitQN_valid (t : Fin 2) : (bitQN t).1 ≤ (bitQN t).2 ∧ 0 < (bitQN t).2 := by
  rw [bitQN_def]; dsimp; omega

lemma qReal_bitQN (t : Fin 2) : qReal (bitQN t) = (t.1 : ℝ) := by
  simp [bitQN_def, qReal_def]

lemma lrN_valid (k : Fin 3) (b : Bool) : 0 < (lrN k b).1 ∧ 0 < (lrN k b).2 := by
  have hv := bitQN_valid (tauStarQ k)
  have h1 := pbN_valid b (k := modelFin4 k) hv.1 hv.2
  have h0 := pbN_valid b (k := 0) hv.1 hv.2
  rw [lrN_def, qDiv_def]
  exact ⟨Nat.mul_pos h1.1 h0.2.2, Nat.mul_pos h1.2.2 h0.1⟩

lemma qReal_lrN (k : Fin 3) (b : Bool) :
    qReal (lrN k b) =
      bitProb cexFamily (boolToBit b) (fin3Theta k) ((tauStarQ k).1 : ℝ) /
        bitProb cexFamily (boolToBit b) 0 ((tauStarQ k).1 : ℝ) := by
  have hv := bitQN_valid (tauStarQ k)
  have h0 := pbN_valid b (k := 0) hv.1 hv.2
  rw [lrN_def, qReal_div h0.1.ne' h0.2.2.ne', pbN_fin3 b k hv.1 hv.2,
    qReal_pbN b (k := 0) hv.1 hv.2, qReal_bitQN]
  norm_num

lemma mlePairValN_pos (t₀ : Fin 2) (b₀ : Bool) (t₁ : Fin 2) (b₁ : Bool) (k : Fin 3) :
    0 < (mlePairValN t₀ b₀ t₁ b₁ k).1 ∧ 0 < (mlePairValN t₀ b₀ t₁ b₁ k).2 := by
  have hv0 := bitQN_valid t₀
  have hv1 := bitQN_valid t₁
  have h0 := pbN_valid b₀ (k := modelFin4 k) hv0.1 hv0.2
  have h1 := pbN_valid b₁ (k := modelFin4 k) hv1.1 hv1.2
  rw [mlePairValN_def, qMul_def]
  exact ⟨Nat.mul_pos h0.1 h1.1, Nat.mul_pos h0.2.2 h1.2.2⟩

lemma cex_mle_bit_table (t₀ : Fin 2) (b₀ : Bool) (t₁ : Fin 2) (b₁ : Bool) :
    aquteMLE cexFamily ({1, 2, 3} : Set ℝ) 2
        (fun i : Fin 2 ↦ if i = 0 then (t₀.1 : ℝ) else (t₁.1 : ℝ))
        (fun i : Fin 2 ↦ if i = 0 then boolToBit b₀ else boolToBit b₁) =
      fin3Theta (mleTable t₀ b₀ t₁ b₁) := by
  let τw : Fin 2 → ℝ := fun i ↦ if i = 0 then (t₀.1 : ℝ) else (t₁.1 : ℝ)
  let bw : Fin 2 → ℤ := fun i ↦ if i = 0 then boolToBit b₀ else boolToBit b₁
  let k_star := mleTable t₀ b₀ t₁ b₁
  refine aquteMLE_eq_of_strictMax (fin3Theta_mem k_star) fun θ' hθ' hne' ↦ ?_
  obtain ⟨k', rfl⟩ := exists_fin3Theta_of_mem hθ'
  have hkne : k' ≠ k_star := fun h ↦ hne' (congrArg fin3Theta h)
  have hltQ :
      qLt (mlePairValN t₀ b₀ t₁ b₁ k') (mlePairValN t₀ b₀ t₁ b₁ k_star) = true := by
    have h0 := (List.all_eq_true.mp mleTable_strictMax) t₀ (List.mem_finRange t₀)
    have h1 := (List.all_eq_true.mp h0) b₀ (by cases b₀ <;> simp)
    have h2 := (List.all_eq_true.mp h1) t₁ (List.mem_finRange t₁)
    have h3 := (List.all_eq_true.mp h2) b₁ (by cases b₁ <;> simp)
    have h4 := (List.all_eq_true.mp h3) k' (List.mem_finRange k')
    simpa [k_star, beq_iff_eq, hkne] using h4
  have hpos_k' := mlePairValN_pos t₀ b₀ t₁ b₁ k'
  have hpos_ks := mlePairValN_pos t₀ b₀ t₁ b₁ k_star
  have hltR : qReal (mlePairValN t₀ b₀ t₁ b₁ k') < qReal (mlePairValN t₀ b₀ t₁ b₁ k_star) :=
    (qLt_iff hpos_k'.2 hpos_ks.2).mp hltQ
  have hv0 := bitQN_valid t₀
  have hv1 := bitQN_valid t₁
  have hval : ∀ k : Fin 3, qReal (mlePairValN t₀ b₀ t₁ b₁ k) =
      bitProb cexFamily (bw 0) (fin3Theta k) (τw 0) *
        bitProb cexFamily (bw 1) (fin3Theta k) (τw 1) := fun k ↦ by
    rw [mlePairValN_def, qReal_mul, pbN_fin3 b₀ k hv0.1 hv0.2, pbN_fin3 b₁ k hv1.1 hv1.2,
      qReal_bitQN, qReal_bitQN]
    simp [τw, bw]
  have hp_pos : ∀ k : Fin 3, 0 < bitProb cexFamily (bw 0) (fin3Theta k) (τw 0) ∧
      0 < bitProb cexFamily (bw 1) (fin3Theta k) (τw 1) := fun k ↦ by
    have h0 := pbN_valid b₀ (k := modelFin4 k) hv0.1 hv0.2
    have h1 := pbN_valid b₁ (k := modelFin4 k) hv1.1 hv1.2
    have e0 := pbN_fin3 b₀ k hv0.1 hv0.2
    have e1 := pbN_fin3 b₁ k hv1.1 hv1.2
    rw [qReal_bitQN] at e0 e1
    change 0 < bitProb cexFamily (boolToBit b₀) (fin3Theta k) (t₀.1 : ℝ) ∧
      0 < bitProb cexFamily (boolToBit b₁) (fin3Theta k) (t₁.1 : ℝ)
    constructor
    · rw [← e0, qReal_def]
      exact div_pos (Nat.cast_pos.mpr h0.1) (Nat.cast_pos.mpr h0.2.2)
    · rw [← e1, qReal_def]
      exact div_pos (Nat.cast_pos.mpr h1.1) (Nat.cast_pos.mpr h1.2.2)
  rw [hval k', hval k_star] at hltR
  have hlog : Real.log (bitProb cexFamily (bw 0) (fin3Theta k') (τw 0) *
        bitProb cexFamily (bw 1) (fin3Theta k') (τw 1)) <
      Real.log (bitProb cexFamily (bw 0) (fin3Theta k_star) (τw 0) *
        bitProb cexFamily (bw 1) (fin3Theta k_star) (τw 1)) :=
    Real.log_lt_log (mul_pos (hp_pos k').1 (hp_pos k').2) hltR
  rw [windowLogLikSum_def, windowLogLikSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [Real.log_mul (hp_pos k').1.ne' (hp_pos k').2.ne',
    Real.log_mul (hp_pos k_star).1.ne' (hp_pos k_star).2.ne'] at hlog
  exact hlog

lemma bitProb_affine_interval_bounds (b : Bool) (k : Fin 4) {lo hi : QN}
    (hlo1 : lo.1 ≤ lo.2) (hlo2 : 0 < lo.2) (hhi1 : hi.1 ≤ hi.2) (hhi2 : 0 < hi.2)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (qReal lo) (qReal hi)) :
    qReal (pbMinN b k lo hi) ≤ bitProb cexFamily (boolToBit b) (k.1 : ℝ) τ ∧
      bitProb cexFamily (boolToBit b) (k.1 : ℝ) τ ≤ qReal (pbMaxN b k lo hi) := by
  have hplo := pbN_valid b (k := k) hlo1 hlo2
  have hphi := pbN_valid b (k := k) hhi1 hhi2
  rw [pbMinN_def, qReal_min hplo.2.2 hphi.2.2, pbMaxN_def, qReal_max hplo.2.2 hphi.2.2,
    qReal_pbN b hlo1 hlo2, qReal_pbN b hhi1 hhi2]
  have hlo0 : 0 ≤ qReal lo := by
    rw [qReal_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hhi1' : qReal hi ≤ 1 := by
    rw [qReal_def]; exact (div_le_one (Nat.cast_pos.mpr hhi2)).mpr (Nat.cast_le.mpr hhi1)
  have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hlo0.trans hτ.1, hτ.2.trans hhi1'⟩
  have hlo_mem : qReal lo ∈ Set.Icc (0 : ℝ) 1 := ⟨hlo0, (hτ.1.trans hτ.2).trans hhi1'⟩
  have hhi_mem : qReal hi ∈ Set.Icc (0 : ℝ) 1 := ⟨hlo0.trans (hτ.1.trans hτ.2), hhi1'⟩
  have haff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      bitProb cexFamily (boolToBit b) (k.1 : ℝ) t =
        (if b then cexA0 (k.1 : ℝ) else 1 - cexA0 (k.1 : ℝ)) +
          t * (if b then cexB0 (k.1 : ℝ) - cexA0 (k.1 : ℝ)
            else cexA0 (k.1 : ℝ) - cexB0 (k.1 : ℝ)) :=
    fun t ht ↦ by
      rw [bitProb_boolToBit_cex, cdf_cexFamily_of_mem ht]
      cases b <;> simp <;> ring
  rw [haff τ hτ_mem, haff (qReal lo) hlo_mem, haff (qReal hi) hhi_mem]
  set s : ℝ :=
    if b then cexB0 (k.1 : ℝ) - cexA0 (k.1 : ℝ) else cexA0 (k.1 : ℝ) - cexB0 (k.1 : ℝ)
  rcases le_total 0 s with hs | hs
  · constructor
    · exact (min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_right hτ.1 hs) _)
    · exact (add_le_add_right (mul_le_mul_of_nonneg_right hτ.2 hs) _).trans (le_max_right _ _)
  · constructor
    · exact (min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_right hτ.2 hs) _)
    · exact (add_le_add_right (mul_le_mul_of_nonpos_right hτ.1 hs) _).trans (le_max_left _ _)

lemma qReal_maxFin3Q (f : Fin 3 → QN) (hf : ∀ k : Fin 3, 0 < (f k).2) :
    ∀ k : Fin 3, qReal (f k) ≤ qReal (maxFin3Q f) := by
  have h12 : 0 < (qMax (f 1) (f 2)).2 := by
    rw [qMax_def]; split_ifs <;> [exact hf 2; exact hf 1]
  have hmax :
      qReal (maxFin3Q f) = max (qReal (f 0)) (max (qReal (f 1)) (qReal (f 2))) := by
    rw [maxFin3Q_def, qReal_max (hf 0) h12, qReal_max (hf 1) (hf 2)]
  intro k; rw [hmax]; fin_cases k
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma qReal_maxFin3Q_eq_sup (f : Fin 3 → QN) (hf : ∀ k : Fin 3, 0 < (f k).2) :
    0 < (maxFin3Q f).2 ∧
      qReal (maxFin3Q f) = max (qReal (f 0)) (max (qReal (f 1)) (qReal (f 2))) := by
  have h12 : 0 < (qMax (f 1) (f 2)).2 := by
    rw [qMax_def]; split_ifs <;> [exact hf 2; exact hf 1]
  have h012 : 0 < (maxFin3Q f).2 := by
    rw [maxFin3Q_def, qMax_def]; split_ifs <;> [exact h12; exact hf 0]
  exact ⟨h012, by rw [maxFin3Q_def, qReal_max (hf 0) h12, qReal_max (hf 1) (hf 2)]⟩

lemma maxFin3Q_le_of_all {f : Fin 3 → QN} {rhs : QN} (hf : ∀ k : Fin 3, 0 < (f k).2)
    (hle : ∀ k : Fin 3, qReal (f k) ≤ qReal rhs) :
    qReal (maxFin3Q f) ≤ qReal rhs := by
  obtain ⟨_, hmax⟩ := qReal_maxFin3Q_eq_sup f hf
  rw [hmax]
  exact max_le (hle 0) (max_le (hle 1) (hle 2))

lemma cex_mle_exists_adm2 {i j : Fin 10} {c₀ c₁ : ℝ}
    (hc₀ : c₀ ∈ Set.Icc ((i.1 : ℝ) / 10) (((i.1 : ℝ) + 1) / 10))
    (hc₁ : c₁ ∈ Set.Icc ((j.1 : ℝ) / 10) (((j.1 : ℝ) + 1) / 10))
    (b₀ b₁ : Bool) :
    ∃ k₂ : Fin 3,
      aquteMLE cexFamily ({1, 2, 3} : Set ℝ) 2
          (fun s : Fin 2 ↦ if s = 0 then c₀ else c₁)
          (fun s : Fin 2 ↦ if s = 0 then boolToBit b₀ else boolToBit b₁) = fin3Theta k₂ ∧
        adm2Bool b₀ b₁ i j k₂ = true := by
  let τw : Fin 2 → ℝ := fun s ↦ if s = 0 then c₀ else c₁
  let bw : Fin 2 → ℤ := fun s ↦ if s = 0 then boolToBit b₀ else boolToBit b₁
  have hex : ∃ θ ∈ ({1, 2, 3} : Set ℝ), ∀ θ' ∈ ({1, 2, 3} : Set ℝ),
      windowLogLikSum cexFamily 2 τw bw θ' ≤ windowLogLikSum cexFamily 2 τw bw θ := by
    obtain ⟨θ, hθ, hmax⟩ := Finset.exists_max_image ({1, 2, 3} : Finset ℝ)
      (windowLogLikSum cexFamily 2 τw bw) ⟨1, by simp⟩
    refine ⟨θ, by simpa using hθ, fun θ' hθ' ↦ hmax θ' (by simpa using hθ')⟩
  obtain ⟨k₂, hk₂_eq⟩ := exists_fin3Theta_of_mem (aquteMLE_mem hex)
  have hmax : ∀ θ' ∈ ({1, 2, 3} : Set ℝ),
      windowLogLikSum cexFamily 2 τw bw θ' ≤ windowLogLikSum cexFamily 2 τw bw (fin3Theta k₂) :=
    fun θ' hθ' ↦ hk₂_eq ▸ aquteMLE_max hex hθ'
  have hi0 : ((i.1, 10) : QN).1 ≤ ((i.1, 10) : QN).2 ∧ (0 : ℕ) < ((i.1, 10) : QN).2 := by
    dsimp; omega
  have hi1 :
      ((i.1 + 1, 10) : QN).1 ≤ ((i.1 + 1, 10) : QN).2 ∧ (0 : ℕ) < ((i.1 + 1, 10) : QN).2 := by
    dsimp; omega
  have hj0 : ((j.1, 10) : QN).1 ≤ ((j.1, 10) : QN).2 ∧ (0 : ℕ) < ((j.1, 10) : QN).2 := by
    dsimp; omega
  have hj1 :
      ((j.1 + 1, 10) : QN).1 ≤ ((j.1 + 1, 10) : QN).2 ∧ (0 : ℕ) < ((j.1 + 1, 10) : QN).2 := by
    dsimp; omega
  have hc₀_q : c₀ ∈ Set.Icc (qReal (i.1, 10)) (qReal (i.1 + 1, 10)) := by
    simpa [qReal_def, Nat.cast_add, Nat.cast_one] using hc₀
  have hc₁_q : c₁ ∈ Set.Icc (qReal (j.1, 10)) (qReal (j.1 + 1, 10)) := by
    simpa [qReal_def, Nat.cast_add, Nat.cast_one] using hc₁
  have hc₀_01 : c₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hc₀.1,
    hc₀.2.trans ((div_le_one (by norm_num)).mpr
      (by exact_mod_cast (show i.1 + 1 ≤ 10 by omega)))⟩
  have hc₁_01 : c₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hc₁.1,
    hc₁.2.trans ((div_le_one (by norm_num)).mpr
      (by exact_mod_cast (show j.1 + 1 ≤ 10 by omega)))⟩
  have hbp_pos :
      ∀ (k : Fin 3) (s : Fin 2), 0 < bitProb cexFamily (bw s) (fin3Theta k) (τw s) := by
    intro k s
    fin_cases s
    · change 0 < bitProb cexFamily (boolToBit b₀) (fin3Theta k) c₀
      rw [bitProb_boolToBit_cex]
      have h01 := cdf_cexFamily_mem_Ioo (θ := fin3Theta k) hc₀_01
      cases b₀ <;> simp [h01.1, sub_pos.mpr h01.2]
    · change 0 < bitProb cexFamily (boolToBit b₁) (fin3Theta k) c₁
      rw [bitProb_boolToBit_cex]
      have h01 := cdf_cexFamily_mem_Ioo (θ := fin3Theta k) hc₁_01
      cases b₁ <;> simp [h01.1, sub_pos.mpr h01.2]
  have hadm : ∀ k' : Fin 3, qReal (adm2Lo b₀ b₁ i j k') ≤ qReal (adm2Hi b₀ b₁ i j k₂) := by
    intro k'
    have hlog := hmax (fin3Theta k') (fin3Theta_mem k')
    rw [windowLogLikSum_def, windowLogLikSum_def, Fin.sum_univ_two, Fin.sum_univ_two,
      ← Real.log_mul (hbp_pos k' 0).ne' (hbp_pos k' 1).ne',
      ← Real.log_mul (hbp_pos k₂ 0).ne' (hbp_pos k₂ 1).ne'] at hlog
    have hprod_le : bitProb cexFamily (bw 0) (fin3Theta k') (τw 0) *
          bitProb cexFamily (bw 1) (fin3Theta k') (τw 1) ≤
        bitProb cexFamily (bw 0) (fin3Theta k₂) (τw 0) *
          bitProb cexFamily (bw 1) (fin3Theta k₂) (τw 1) :=
      (Real.log_le_log_iff (mul_pos (hbp_pos k' 0) (hbp_pos k' 1))
        (mul_pos (hbp_pos k₂ 0) (hbp_pos k₂ 1))).mp hlog
    have hb0' := bitProb_affine_interval_bounds b₀ (modelFin4 k') hi0.1 hi0.2 hi1.1 hi1.2 hc₀_q
    have hb1' := bitProb_affine_interval_bounds b₁ (modelFin4 k') hj0.1 hj0.2 hj1.1 hj1.2 hc₁_q
    have hb0₂ := bitProb_affine_interval_bounds b₀ (modelFin4 k₂) hi0.1 hi0.2 hi1.1 hi1.2 hc₀_q
    have hb1₂ := bitProb_affine_interval_bounds b₁ (modelFin4 k₂) hj0.1 hj0.2 hj1.1 hj1.2 hc₁_q
    have hfin_eq : ∀ k : Fin 3, ((modelFin4 k).1 : ℝ) = fin3Theta k := fun k ↦ by
      simp [modelFin4_def, fin3Theta_def]
    rw [hfin_eq k'] at hb0' hb1'
    rw [hfin_eq k₂] at hb0₂ hb1₂
    rw [adm2Lo_def, qReal_mul, adm2Hi_def, qReal_mul]
    calc qReal (pbMinN b₀ (modelFin4 k') (i.1, 10) (i.1 + 1, 10)) *
            qReal (pbMinN b₁ (modelFin4 k') (j.1, 10) (j.1 + 1, 10))
        ≤ bitProb cexFamily (boolToBit b₀) (fin3Theta k') c₀ *
            bitProb cexFamily (boolToBit b₁) (fin3Theta k') c₁ := by
          refine mul_le_mul hb0'.1 hb1'.1 ?_ (hbp_pos k' 0).le
          rw [qReal_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ bitProb cexFamily (boolToBit b₀) (fin3Theta k₂) c₀ *
            bitProb cexFamily (boolToBit b₁) (fin3Theta k₂) c₁ := hprod_le
      _ ≤ qReal (pbMaxN b₀ (modelFin4 k₂) (i.1, 10) (i.1 + 1, 10)) *
            qReal (pbMaxN b₁ (modelFin4 k₂) (j.1, 10) (j.1 + 1, 10)) := by
          refine mul_le_mul hb0₂.2 hb1₂.2 (hbp_pos k₂ 1).le ?_
          rw [qReal_def]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hadmLo_pos : ∀ k' : Fin 3, 0 < (adm2Lo b₀ b₁ i j k').2 := fun k' ↦ by
    have h0 : 0 < (pbMinN b₀ (modelFin4 k') (i.1, 10) (i.1 + 1, 10)).2 := by
      rw [pbMinN_def, qMin_def]; split_ifs
      · exact (pbN_valid b₀ hi0.1 hi0.2).2.2
      · exact (pbN_valid b₀ hi1.1 hi1.2).2.2
    have h1 : 0 < (pbMinN b₁ (modelFin4 k') (j.1, 10) (j.1 + 1, 10)).2 := by
      rw [pbMinN_def, qMin_def]; split_ifs
      · exact (pbN_valid b₁ hj0.1 hj0.2).2.2
      · exact (pbN_valid b₁ hj1.1 hj1.2).2.2
    rw [adm2Lo_def, qMul_def]
    exact Nat.mul_pos h0 h1
  have hadmHi_pos : 0 < (adm2Hi b₀ b₁ i j k₂).2 := by
    have h0 : 0 < (pbMaxN b₀ (modelFin4 k₂) (i.1, 10) (i.1 + 1, 10)).2 := by
      rw [pbMaxN_def, qMax_def]; split_ifs
      · exact (pbN_valid b₀ hi1.1 hi1.2).2.2
      · exact (pbN_valid b₀ hi0.1 hi0.2).2.2
    have h1 : 0 < (pbMaxN b₁ (modelFin4 k₂) (j.1, 10) (j.1 + 1, 10)).2 := by
      rw [pbMaxN_def, qMax_def]; split_ifs
      · exact (pbN_valid b₁ hj1.1 hj1.2).2.2
      · exact (pbN_valid b₁ hj0.1 hj0.2).2.2
    rw [adm2Hi_def, qMul_def]
    exact Nat.mul_pos h0 h1
  refine ⟨k₂, hk₂_eq, ?_⟩
  rw [adm2Bool_def, qLe_iff (qReal_maxFin3Q_eq_sup _ hadmLo_pos).1 hadmHi_pos]
  exact maxFin3Q_le_of_all hadmLo_pos hadm

lemma cex_mle_exists_adm3 {j : Fin 10} {c₁ : ℝ}
    (hc₁ : c₁ ∈ Set.Icc ((j.1 : ℝ) / 10) (((j.1 : ℝ) + 1) / 10))
    (b₁ : Bool) (t₂ : Fin 2) (b₂ : Bool) :
    ∃ k₃ : Fin 3,
      aquteMLE cexFamily ({1, 2, 3} : Set ℝ) 2
          (fun s : Fin 2 ↦ if s = 0 then c₁ else (t₂.1 : ℝ))
          (fun s : Fin 2 ↦ if s = 0 then boolToBit b₁ else boolToBit b₂) = fin3Theta k₃ ∧
        adm3Bool b₁ t₂ b₂ j k₃ = true := by
  let τw : Fin 2 → ℝ := fun s ↦ if s = 0 then c₁ else (t₂.1 : ℝ)
  let bw : Fin 2 → ℤ := fun s ↦ if s = 0 then boolToBit b₁ else boolToBit b₂
  have hex : ∃ θ ∈ ({1, 2, 3} : Set ℝ), ∀ θ' ∈ ({1, 2, 3} : Set ℝ),
      windowLogLikSum cexFamily 2 τw bw θ' ≤ windowLogLikSum cexFamily 2 τw bw θ := by
    obtain ⟨θ, hθ, hmax⟩ := Finset.exists_max_image ({1, 2, 3} : Finset ℝ)
      (windowLogLikSum cexFamily 2 τw bw) ⟨1, by simp⟩
    refine ⟨θ, by simpa using hθ, fun θ' hθ' ↦ hmax θ' (by simpa using hθ')⟩
  obtain ⟨k₃, hk₃_eq⟩ := exists_fin3Theta_of_mem (aquteMLE_mem hex)
  have hmax : ∀ θ' ∈ ({1, 2, 3} : Set ℝ),
      windowLogLikSum cexFamily 2 τw bw θ' ≤ windowLogLikSum cexFamily 2 τw bw (fin3Theta k₃) :=
    fun θ' hθ' ↦ hk₃_eq ▸ aquteMLE_max hex hθ'
  have hj0 : ((j.1, 10) : QN).1 ≤ ((j.1, 10) : QN).2 ∧ (0 : ℕ) < ((j.1, 10) : QN).2 := by
    dsimp; omega
  have hj1 :
      ((j.1 + 1, 10) : QN).1 ≤ ((j.1 + 1, 10) : QN).2 ∧ (0 : ℕ) < ((j.1 + 1, 10) : QN).2 := by
    dsimp; omega
  have hvt2 := bitQN_valid t₂
  have hc₁_q : c₁ ∈ Set.Icc (qReal (j.1, 10)) (qReal (j.1 + 1, 10)) := by
    simpa [qReal_def, Nat.cast_add, Nat.cast_one] using hc₁
  have hc₁_01 : c₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hc₁.1,
    hc₁.2.trans ((div_le_one (by norm_num)).mpr
      (by exact_mod_cast (show j.1 + 1 ≤ 10 by omega)))⟩
  have ht₂_01 : (t₂.1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> [exact Nat.cast_nonneg _; exact_mod_cast (show t₂.1 ≤ 1 by omega)]
  have hbp_pos :
      ∀ (k : Fin 3) (s : Fin 2), 0 < bitProb cexFamily (bw s) (fin3Theta k) (τw s) := by
    intro k s; fin_cases s
    · change 0 < bitProb cexFamily (boolToBit b₁) (fin3Theta k) c₁
      rw [bitProb_boolToBit_cex]
      have h01 := cdf_cexFamily_mem_Ioo (θ := fin3Theta k) hc₁_01
      cases b₁ <;> simp [h01.1, sub_pos.mpr h01.2]
    · change 0 < bitProb cexFamily (boolToBit b₂) (fin3Theta k) (t₂.1 : ℝ)
      rw [bitProb_boolToBit_cex]
      have h01 := cdf_cexFamily_mem_Ioo (θ := fin3Theta k) ht₂_01
      cases b₂ <;> simp [h01.1, sub_pos.mpr h01.2]
  have hadm : ∀ k' : Fin 3, qReal (adm3Lo b₁ t₂ b₂ j k') ≤ qReal (adm3Hi b₁ t₂ b₂ j k₃) := by
    intro k'
    have hlog := hmax (fin3Theta k') (fin3Theta_mem k')
    rw [windowLogLikSum_def, windowLogLikSum_def, Fin.sum_univ_two, Fin.sum_univ_two,
      ← Real.log_mul (hbp_pos k' 0).ne' (hbp_pos k' 1).ne',
      ← Real.log_mul (hbp_pos k₃ 0).ne' (hbp_pos k₃ 1).ne'] at hlog
    have hprod_le : bitProb cexFamily (bw 0) (fin3Theta k') (τw 0) *
          bitProb cexFamily (bw 1) (fin3Theta k') (τw 1) ≤
        bitProb cexFamily (bw 0) (fin3Theta k₃) (τw 0) *
          bitProb cexFamily (bw 1) (fin3Theta k₃) (τw 1) :=
      (Real.log_le_log_iff (mul_pos (hbp_pos k' 0) (hbp_pos k' 1))
        (mul_pos (hbp_pos k₃ 0) (hbp_pos k₃ 1))).mp hlog
    have hb1' := bitProb_affine_interval_bounds b₁ (modelFin4 k') hj0.1 hj0.2 hj1.1 hj1.2 hc₁_q
    have hb1₃ := bitProb_affine_interval_bounds b₁ (modelFin4 k₃) hj0.1 hj0.2 hj1.1 hj1.2 hc₁_q
    have hfin_eq : ∀ k : Fin 3, ((modelFin4 k).1 : ℝ) = fin3Theta k := fun k ↦ by
      simp [modelFin4_def, fin3Theta_def]
    rw [hfin_eq k'] at hb1'
    rw [hfin_eq k₃] at hb1₃
    have ht2' := pbN_fin3 b₂ k' hvt2.1 hvt2.2
    have ht2₃ := pbN_fin3 b₂ k₃ hvt2.1 hvt2.2
    rw [qReal_bitQN] at ht2' ht2₃
    rw [adm3Lo_def, qReal_mul, adm3Hi_def, qReal_mul, ht2', ht2₃]
    calc qReal (pbMinN b₁ (modelFin4 k') (j.1, 10) (j.1 + 1, 10)) *
            bitProb cexFamily (boolToBit b₂) (fin3Theta k') (t₂.1 : ℝ)
        ≤ bitProb cexFamily (boolToBit b₁) (fin3Theta k') c₁ *
            bitProb cexFamily (boolToBit b₂) (fin3Theta k') (t₂.1 : ℝ) :=
          mul_le_mul_of_nonneg_right hb1'.1 (hbp_pos k' 1).le
      _ ≤ bitProb cexFamily (boolToBit b₁) (fin3Theta k₃) c₁ *
            bitProb cexFamily (boolToBit b₂) (fin3Theta k₃) (t₂.1 : ℝ) := hprod_le
      _ ≤ qReal (pbMaxN b₁ (modelFin4 k₃) (j.1, 10) (j.1 + 1, 10)) *
            bitProb cexFamily (boolToBit b₂) (fin3Theta k₃) (t₂.1 : ℝ) :=
          mul_le_mul_of_nonneg_right hb1₃.2 (hbp_pos k₃ 1).le
  have hadmLo_pos : ∀ k' : Fin 3, 0 < (adm3Lo b₁ t₂ b₂ j k').2 := fun k' ↦ by
    have h1 : 0 < (pbMinN b₁ (modelFin4 k') (j.1, 10) (j.1 + 1, 10)).2 := by
      rw [pbMinN_def, qMin_def]; split_ifs
      · exact (pbN_valid b₁ hj0.1 hj0.2).2.2
      · exact (pbN_valid b₁ hj1.1 hj1.2).2.2
    rw [adm3Lo_def, qMul_def]
    exact Nat.mul_pos h1 (pbN_valid b₂ (k := modelFin4 k') hvt2.1 hvt2.2).2.2
  have hadmHi_pos : 0 < (adm3Hi b₁ t₂ b₂ j k₃).2 := by
    have h1 : 0 < (pbMaxN b₁ (modelFin4 k₃) (j.1, 10) (j.1 + 1, 10)).2 := by
      rw [pbMaxN_def, qMax_def]; split_ifs
      · exact (pbN_valid b₁ hj1.1 hj1.2).2.2
      · exact (pbN_valid b₁ hj0.1 hj0.2).2.2
    rw [adm3Hi_def, qMul_def]
    exact Nat.mul_pos h1 (pbN_valid b₂ (k := modelFin4 k₃) hvt2.1 hvt2.2).2.2
  refine ⟨k₃, hk₃_eq, ?_⟩
  rw [adm3Bool_def, qLe_iff (qReal_maxFin3Q_eq_sup _ hadmLo_pos).1 hadmHi_pos]
  exact maxFin3Q_le_of_all hadmLo_pos hadm

end Papers.arxiv_2608_18391

public section

namespace Papers.arxiv_2608_18391

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-- Constant initial quantization policy `(1, 1)` on `[0, 1]`. -/
noncomputable def init1 : QuantizationPolicy 0 1 :=
  constPrefixPolicy 2 (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (by norm_num)

/-- Definitional formula for `init1`. -/
theorem init1_def :
    init1 = constPrefixPolicy 2 (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (by norm_num) :=
  (rfl)

end Papers.arxiv_2608_18391
