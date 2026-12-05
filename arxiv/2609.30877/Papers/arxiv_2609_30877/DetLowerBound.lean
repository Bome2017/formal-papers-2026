module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihao Zhou, "Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax
Optimization", arXiv:2609.30877 (v1), https://arxiv.org/abs/2609.30877. Original paper copyright
(c) 2026 Qihao Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_30877.DetChainInstance

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Deterministic $\Omega(\sqrt{\kappa} L \Delta \varepsilon^{-2})$ Minimax Lower Bound

Proves that the deterministic tridiagonal hard instance `detHardProblem` from
`DetChainInstance.lean` belongs to `InClassF L μ Δ` and establishes the unconditional
$\Omega(\sqrt{\kappa} L \Delta \varepsilon^{-2})$ primal-gradient and complexity lower bounds of
Li, Tian, Zhang, and Jadbabaie (2021, Theorem 1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30877.detHardProblem_inClassF`: membership of `detHardProblem L μ Δ ε`
  in `InClassF L μ Δ`.
* `Papers.arxiv_2609_30877.detHardProblem_trajOutput_last_eq_zero`: zero-chain last-coordinate
  invariance over `N ≤ (T - 1)(K + 1)` exact gradient oracle queries.
* `Papers.arxiv_2609_30877.det_primal_grad_lower_bound`,
  `Papers.arxiv_2609_30877.det_worstCaseGradComplexity_lower_bound`: deterministic minimax
  stationarity and complexity lower bounds.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Gradient

namespace Papers.arxiv_2609_30877

private abbrev PVec (T : ℕ) := EuclideanSpace ℝ (Fin T)
private abbrev DVec (T K : ℕ) := EuclideanSpace ℝ (Fin (2 * (T - 1) * K))
private abbrev blk (T K : ℕ) (b : Fin (2 * (T - 1))) (y : DVec T K) :
    EuclideanSpace ℝ (Fin K) :=
  blockSlice (2 * (T - 1)) K b y

/-! ### 1. Joint Smoothness, Strong Concavity, and Problem-Class Membership -/

section ClassMembership

private lemma twoEndVec_sub {K : ℕ} (hK : 1 ≤ K) (a b a' b' : ℝ) :
    twoEndVec hK a b - twoEndVec hK a' b' = twoEndVec hK (a - a') (b - b') := by
  ext k; simp [twoEndVec_def]; split_ifs <;> ring

private lemma twoEndVec_norm_sq_le {K : ℕ} (hK : 1 ≤ K) (a b : ℝ) :
    ‖twoEndVec hK a b‖ ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  by_cases hK1 : K = 1
  · subst hK1; simp [twoEndVec_def]; nlinarith [sq_nonneg (a - b)]
  · have hne : (⟨K - 1, by omega⟩ : Fin K) ≠ ⟨0, hK⟩ := fun h ↦ by
      have := congr_arg Fin.val h; dsimp at this; omega
    rw [Finset.sum_eq_add (f := fun k : Fin K ↦ twoEndVec hK a b k ^ 2)
      ⟨0, hK⟩ ⟨K - 1, by omega⟩ hne.symm
      (fun k _ hk ↦ by simp [twoEndVec_def, hk.1, hk.2])
      (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [twoEndVec_def, hne, hne.symm, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    nlinarith [sq_nonneg a, sq_nonneg b]

private lemma norm_couplingDualGrad_det_sub_le (T K : ℕ) (hK : 1 ≤ K) {γ : ℝ} (hγ : 0 ≤ γ)
    (u u' : PVec T) :
    ‖couplingDualGrad_det T K hK γ u - couplingDualGrad_det T K hK γ u'‖ ≤ 10 * γ * ‖u - u'‖ := by
  have hsq_le : ∀ {a b : ℝ}, |a| ≤ b → a ^ 2 ≤ b ^ 2 := fun h ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_eq_sum_blockSlice, sum_fin_two_mul]
  have hsum_le :
      (∑ i : Fin (T - 1),
        (‖blk T K ⟨2 * i.1, by omega⟩
            (couplingDualGrad_det T K hK γ u - couplingDualGrad_det T K hK γ u')‖ ^ 2 +
          ‖blk T K ⟨2 * i.1 + 1, by omega⟩
            (couplingDualGrad_det T K hK γ u - couplingDualGrad_det T K hK γ u')‖ ^ 2)) ≤
      ∑ i : Fin (T - 1),
        (4 * γ ^ 2 * 4.46 ^ 2 * ((u - u') ⟨i.1, by omega⟩) ^ 2 +
          4 * γ ^ 2 * 1.65 ^ 2 * ((u - u') ⟨i.1 + 1, by omega⟩) ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [blk, map_sub, couplingDualGrad_det_def, blockSlice_blockAssemble]
    simp only [show (2 * i.1) / 2 = i.1 by omega, show (2 * i.1) % 2 = 0 by omega, ↓reduceIte,
      show (2 * i.1 + 1) / 2 = i.1 by omega, show ¬ (2 * i.1 + 1) % 2 = 0 by omega,
      twoEndVec_sub, ← mul_sub]
    have hb1 := twoEndVec_norm_sq_le hK
      (γ * (chainPsi (u ⟨i.1, by omega⟩) - chainPsi (u' ⟨i.1, by omega⟩)))
      (-γ * (chainBarPhi (u ⟨i.1 + 1, by omega⟩) - chainBarPhi (u' ⟨i.1 + 1, by omega⟩)))
    have hb2 := twoEndVec_norm_sq_le hK
      (γ * (chainPsi (-u ⟨i.1, by omega⟩) - chainPsi (-u' ⟨i.1, by omega⟩)))
      (γ * (chainBarPhi (-u ⟨i.1 + 1, by omega⟩) - chainBarPhi (-u' ⟨i.1 + 1, by omega⟩)))
    have hp1 := hsq_le (abs_chainPsi_sub_le (u ⟨i.1, by omega⟩) (u' ⟨i.1, by omega⟩))
    have hp2 : (chainPsi (-u ⟨i.1, by omega⟩) - chainPsi (-u' ⟨i.1, by omega⟩)) ^ 2 ≤
        4.46 ^ 2 * (u ⟨i.1, by omega⟩ - u' ⟨i.1, by omega⟩) ^ 2 := by
      have h := hsq_le (abs_chainPsi_sub_le (-u ⟨i.1, by omega⟩) (-u' ⟨i.1, by omega⟩))
      simp only [mul_pow, sq_abs] at h ⊢
      rwa [show (-u ⟨i.1, by omega⟩ - -u' ⟨i.1, by omega⟩) ^ 2 =
        (u ⟨i.1, by omega⟩ - u' ⟨i.1, by omega⟩) ^ 2 by ring] at h
    have hbp1 := hsq_le
      (abs_chainBarPhi_sub_le (u ⟨i.1 + 1, by omega⟩) (u' ⟨i.1 + 1, by omega⟩))
    have hbp2 : (chainBarPhi (-u ⟨i.1 + 1, by omega⟩) - chainBarPhi (-u' ⟨i.1 + 1, by omega⟩)) ^ 2 ≤
        1.65 ^ 2 * (u ⟨i.1 + 1, by omega⟩ - u' ⟨i.1 + 1, by omega⟩) ^ 2 := by
      have h := hsq_le (abs_chainBarPhi_sub_le (-u ⟨i.1 + 1, by omega⟩) (-u' ⟨i.1 + 1, by omega⟩))
      simp only [mul_pow, sq_abs] at h ⊢
      rwa [show (-u ⟨i.1 + 1, by omega⟩ - -u' ⟨i.1 + 1, by omega⟩) ^ 2 =
        (u ⟨i.1 + 1, by omega⟩ - u' ⟨i.1 + 1, by omega⟩) ^ 2 by ring] at h
    simp only [mul_pow, neg_sq, mul_add, ← mul_assoc] at hb1 hb2
    simp only [PiLp.sub_apply, mul_pow, sq_abs] at hp1 hbp1 ⊢
    nlinarith [sq_nonneg γ,
      mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ 2 * γ ^ 2),
      mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ 2 * γ ^ 2),
      mul_le_mul_of_nonneg_left hbp1 (by positivity : 0 ≤ 2 * γ ^ 2),
      mul_le_mul_of_nonneg_left hbp2 (by positivity : 0 ≤ 2 * γ ^ 2)]
  have hs1 := sum_shift_sq_le_norm_sq 0 (fun i ↦ by omega) (u - u')
  have hs2 := sum_shift_sq_le_norm_sq 1 (fun i ↦ by omega) (u - u')
  simp only [Nat.add_zero] at hs1
  conv_rhs at hsum_le => rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  dsimp only [blk] at hsum_le
  nlinarith [sq_nonneg γ, sq_nonneg ‖u - u'‖]

private lemma abs_mul_sub_mul_le {a a' z R : ℝ} (hz : |z| ≤ R) :
    |a * z - a' * z| ≤ |a - a'| * R := by
  rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

private lemma abs_deriv_chainPsi_pair_sub_le (t t' y₁ y₂ R : ℝ)
    (hR : 0 ≤ R) (hy₁ : |y₁| ≤ R) (hy₂ : |y₂| ≤ R) :
    |deriv chainPsi t * y₁ - deriv chainPsi t' * y₁| +
      |deriv chainPsi (-t) * y₂ - deriv chainPsi (-t') * y₂| ≤ 32.5 * R * |t - t'| := by
  have h1 := abs_mul_sub_mul_le (a := deriv chainPsi t) (a' := deriv chainPsi t') hy₁
  have h2 := abs_mul_sub_mul_le (a := deriv chainPsi (-t)) (a' := deriv chainPsi (-t')) hy₂
  by_cases hc1 : t ≤ 1 / 2 ∧ t' ≤ 1 / 2
  · rw [deriv_chainPsi_of_le hc1.1, deriv_chainPsi_of_le hc1.2]
    simp only [zero_mul, sub_self, abs_zero, zero_add]
    have h := abs_deriv_chainPsi_sub_le (-t) (-t')
    rw [show |-t - -t'| = |t - t'| by rw [← abs_neg]; ring_nf] at h; nlinarith
  · by_cases hc2 : -t ≤ 1 / 2 ∧ -t' ≤ 1 / 2
    · rw [deriv_chainPsi_of_le hc2.1, deriv_chainPsi_of_le hc2.2]
      simp only [zero_mul, sub_self, abs_zero, add_zero]
      have h := abs_deriv_chainPsi_sub_le t t'; nlinarith
    · have hgt : 1 < |t - t'| := by
        rw [not_and_or, not_le, not_le] at hc1 hc2
        rcases hc1 with ht | ht' <;> rcases hc2 with hnt | hnt'
        · linarith
        · exact (by linarith : 1 < t - t').trans_le (le_abs_self _)
        · exact (by linarith : 1 < t' - t).trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
        · linarith
      have hb : ∀ s₁ s₂ : ℝ, |deriv chainPsi s₁ - deriv chainPsi s₂| ≤ 8.92 := fun s₁ s₂ ↦ by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (deriv_chainPsi_nonneg s₁), abs_of_nonneg (deriv_chainPsi_nonneg s₂)]
        linarith [(deriv_chainPsi_lt s₁).le, (deriv_chainPsi_lt s₂).le]
      nlinarith [hb t t', hb (-t) (-t')]

private lemma abs_deriv_chainPhi_pair_sub_le (t t' y₁ y₂ R : ℝ)
    (hR : 0 ≤ R) (hy₁ : |y₁| ≤ R) (hy₂ : |y₂| ≤ R) :
    |-deriv chainPhi t * y₁ - -deriv chainPhi t' * y₁| +
      |deriv chainPhi (-t) * y₂ - deriv chainPhi (-t') * y₂| ≤ 2 * R * |t - t'| := by
  have h1 := abs_deriv_chainPhi_sub_le t t'
  have h2 := abs_deriv_chainPhi_sub_le (-t) (-t')
  rw [show |-t - -t'| = |t - t'| by rw [← abs_neg]; ring_nf] at h2
  have ht1 := abs_mul_sub_mul_le (a := -deriv chainPhi t) (a' := -deriv chainPhi t') hy₁
  have ht2 := abs_mul_sub_mul_le (a := deriv chainPhi (-t)) (a' := deriv chainPhi (-t')) hy₂
  rw [show -deriv chainPhi t - -deriv chainPhi t' = -(deriv chainPhi t - deriv chainPhi t')
    by ring, abs_neg] at ht1
  nlinarith [abs_nonneg (deriv chainPhi t - deriv chainPhi t'),
    abs_nonneg (deriv chainPhi (-t) - deriv chainPhi (-t'))]

private lemma norm_couplingPrimalGrad_det_sub_fst_le (T K : ℕ) (hK : 1 ≤ K) {γ R : ℝ}
    (hγ : 0 ≤ γ) (hR : 0 ≤ R) {y : DVec T K} (hy : ∀ idx, |y idx| ≤ R) (u u' : PVec T) :
    ‖couplingPrimalGrad_det T K hK γ u y - couplingPrimalGrad_det T K hK γ u' y‖ ≤
      34.5 * γ * R * ‖u - u'‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [PiLp.sub_apply, couplingPrimalGrad_det_apply]
  have ha :
      |(if h : k.1 + 1 < T then
          γ * (deriv chainPsi (u k) *
                blockSlice (2 * (T - 1)) K (bPlus ⟨k.1, by omega⟩) y ⟨0, hK⟩ -
              deriv chainPsi (-u k) *
                blockSlice (2 * (T - 1)) K (bMinus ⟨k.1, by omega⟩) y ⟨0, hK⟩)
        else 0) -
       (if h : k.1 + 1 < T then
          γ * (deriv chainPsi (u' k) *
                blockSlice (2 * (T - 1)) K (bPlus ⟨k.1, by omega⟩) y ⟨0, hK⟩ -
              deriv chainPsi (-u' k) *
                blockSlice (2 * (T - 1)) K (bMinus ⟨k.1, by omega⟩) y ⟨0, hK⟩)
        else 0)| ≤ γ * (32.5 * R * |u k - u' k|) := by
    split_ifs with h
    · rw [← mul_sub, abs_mul, abs_of_nonneg hγ]
      refine mul_le_mul_of_nonneg_left ?_ hγ
      set y₁ := blockSlice (2 * (T - 1)) K (bPlus ⟨k.1, by omega⟩) y ⟨0, hK⟩
      set y₂ := blockSlice (2 * (T - 1)) K (bMinus ⟨k.1, by omega⟩) y ⟨0, hK⟩
      calc |(deriv chainPsi (u k) * y₁ - deriv chainPsi (-u k) * y₂) -
            (deriv chainPsi (u' k) * y₁ - deriv chainPsi (-u' k) * y₂)|
          = |(deriv chainPsi (u k) * y₁ - deriv chainPsi (u' k) * y₁) -
              (deriv chainPsi (-u k) * y₂ - deriv chainPsi (-u' k) * y₂)| := by congr 1; ring
        _ ≤ |deriv chainPsi (u k) * y₁ - deriv chainPsi (u' k) * y₁| +
              |deriv chainPsi (-u k) * y₂ - deriv chainPsi (-u' k) * y₂| := abs_sub _ _
        _ ≤ 32.5 * R * |u k - u' k| :=
            abs_deriv_chainPsi_pair_sub_le (u k) (u' k) y₁ y₂ R hR
              (by dsimp [y₁]; rw [blockSlice_apply]; exact hy _)
              (by dsimp [y₂]; rw [blockSlice_apply]; exact hy _)
    · simp only [sub_self, abs_zero]; positivity
  have hb :
      |(if h : 0 < k.1 then
          γ * (-deriv chainPhi (u k) *
                blockSlice (2 * (T - 1)) K
                  (bPlus ⟨k.1 - 1, by have := k.2; omega⟩) y ⟨K - 1, by omega⟩ -
              deriv chainPhi (-u k) *
                blockSlice (2 * (T - 1)) K
                  (bMinus ⟨k.1 - 1, by have := k.2; omega⟩) y ⟨K - 1, by omega⟩)
        else 0) -
       (if h : 0 < k.1 then
          γ * (-deriv chainPhi (u' k) *
                blockSlice (2 * (T - 1)) K
                  (bPlus ⟨k.1 - 1, by have := k.2; omega⟩) y ⟨K - 1, by omega⟩ -
              deriv chainPhi (-u' k) *
                blockSlice (2 * (T - 1)) K
                  (bMinus ⟨k.1 - 1, by have := k.2; omega⟩) y ⟨K - 1, by omega⟩)
        else 0)| ≤ γ * (2 * R * |u k - u' k|) := by
    split_ifs with h
    · rw [← mul_sub, abs_mul, abs_of_nonneg hγ]
      refine mul_le_mul_of_nonneg_left ?_ hγ
      set y₁ := blockSlice (2 * (T - 1)) K
        (bPlus ⟨k.1 - 1, by have := k.2; omega⟩) y ⟨K - 1, by omega⟩
      set y₂ := blockSlice (2 * (T - 1)) K
        (bMinus ⟨k.1 - 1, by have := k.2; omega⟩) y ⟨K - 1, by omega⟩
      calc |(-deriv chainPhi (u k) * y₁ - deriv chainPhi (-u k) * y₂) -
            (-deriv chainPhi (u' k) * y₁ - deriv chainPhi (-u' k) * y₂)|
          = |(-deriv chainPhi (u k) * y₁ - -deriv chainPhi (u' k) * y₁) -
              (deriv chainPhi (-u k) * y₂ - deriv chainPhi (-u' k) * y₂)| := by congr 1; ring
        _ ≤ |-deriv chainPhi (u k) * y₁ - -deriv chainPhi (u' k) * y₁| +
              |deriv chainPhi (-u k) * y₂ - deriv chainPhi (-u' k) * y₂| := abs_sub _ _
        _ ≤ 2 * R * |u k - u' k| :=
            abs_deriv_chainPhi_pair_sub_le (u k) (u' k) y₁ y₂ R hR
              (by dsimp [y₁]; rw [blockSlice_apply]; exact hy _)
              (by dsimp [y₂]; rw [blockSlice_apply]; exact hy _)
    · simp only [sub_self, abs_zero]; positivity
  have hcoord : |couplingPrimalGradCoord_det T K hK γ y k (u k) -
      couplingPrimalGradCoord_det T K hK γ y k (u' k)| ≤ 34.5 * γ * R * |u k - u' k| := by
    rw [couplingPrimalGradCoord_det_def, couplingPrimalGradCoord_det_def, add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith)
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hcoord 2
  rw [sq_abs, mul_pow, sq_abs] at hpow; exact hpow

private lemma sum_blk_coord_sq_le {T K : ℕ} (v : DVec T K) (j : Fin K) :
    (∑ i : Fin (T - 1), (blk T K (bPlus i) v j ^ 2 + blk T K (bMinus i) v j ^ 2)) ≤ ‖v‖ ^ 2 := by
  rw [norm_sq_eq_sum_blockSlice, sum_fin_two_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle (b : Fin (2 * (T - 1))) : blk T K b v j ^ 2 ≤ ‖blk T K b v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  exact add_le_add (hle (bPlus i)) (hle (bMinus i))

private lemma weighted_pair_sq_le {γ c₁ c₂ z₁ z₂ M : ℝ}
    (hc₁ : c₁ ^ 2 ≤ M) (hc₂ : c₂ ^ 2 ≤ M) :
    2 * (γ * (c₁ * z₁ - c₂ * z₂)) ^ 2 ≤ 4 * γ ^ 2 * M * (z₁ ^ 2 + z₂ ^ 2) := by
  have h1 : (c₁ * z₁ + (-c₂ * z₂)) ^ 2 ≤ 2 * (c₁ * z₁) ^ 2 + 2 * (-c₂ * z₂) ^ 2 := by
    nlinarith [sq_nonneg (c₁ * z₁ + c₂ * z₂)]
  rw [mul_pow, sub_eq_add_neg]; simp only [neg_sq, mul_pow] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * γ ^ 2)
  rw [neg_mul] at h1 h2
  nlinarith [sq_nonneg γ, sq_nonneg z₁, sq_nonneg z₂,
    mul_le_mul_of_nonneg_left hc₁ (by positivity : 0 ≤ 4 * γ ^ 2 * z₁ ^ 2),
    mul_le_mul_of_nonneg_left hc₂ (by positivity : 0 ≤ 4 * γ ^ 2 * z₂ ^ 2)]

private lemma norm_couplingPrimalGrad_det_sub_snd_le (T K : ℕ) (hK : 1 ≤ K) {γ : ℝ} (hγ : 0 ≤ γ)
    (u : PVec T) (y y' : DVec T K) :
    ‖couplingPrimalGrad_det T K hK γ u y - couplingPrimalGrad_det T K hK γ u y'‖ ≤
      10 * γ * ‖y - y'‖ := by
  have hdiff : couplingPrimalGrad_det T K hK γ u y - couplingPrimalGrad_det T K hK γ u y' =
      couplingPrimalGrad_det T K hK γ u (y - y') := by
    ext k
    simp only [PiLp.sub_apply, couplingPrimalGrad_det_apply,
      couplingPrimalGradCoord_det_def, map_sub]
    by_cases h1 : k.1 + 1 < T <;> by_cases h2 : 0 < k.1 <;> simp only [h1, h2, ↓reduceDIte] <;> ring
  rw [hdiff]; set v := y - y'
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  have hcoord_sum : (∑ k : Fin T, (couplingPrimalGrad_det T K hK γ u v k) ^ 2) ≤
      (∑ k : Fin T, if h : k.1 + 1 < T then 4 * γ ^ 2 * 4.46 ^ 2 *
        (blk T K (bPlus ⟨k.1, by omega⟩) v ⟨0, hK⟩ ^ 2 +
          blk T K (bMinus ⟨k.1, by omega⟩) v ⟨0, hK⟩ ^ 2) else 0) +
      (∑ k : Fin T, if h : 0 < k.1 then 4 * γ ^ 2 * 1.65 ^ 2 *
        (blk T K (bPlus ⟨k.1 - 1, by have := k.2; omega⟩) v ⟨K - 1, by omega⟩ ^ 2 +
          blk T K (bMinus ⟨k.1 - 1, by have := k.2; omega⟩) v ⟨K - 1, by omega⟩ ^ 2) else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [couplingPrimalGrad_det_apply]
    rw [couplingPrimalGradCoord_det_def]
    have hadd_sq : ∀ A B : ℝ, (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := fun A B ↦ by
      nlinarith [sq_nonneg (A - B)]
    refine (hadd_sq _ _).trans (add_le_add ?_ ?_)
    · by_cases h : k.1 + 1 < T
      · simp only [h, ↓reduceDIte]
        exact weighted_pair_sq_le (γ := γ) (M := 4.46 ^ 2)
          (c₁ := deriv chainPsi (u k)) (c₂ := deriv chainPsi (-u k))
          (z₁ := blk T K (bPlus ⟨k.1, by omega⟩) v ⟨0, hK⟩)
          (z₂ := blk T K (bMinus ⟨k.1, by omega⟩) v ⟨0, hK⟩)
          (pow_le_pow_left₀ (deriv_chainPsi_nonneg _) (deriv_chainPsi_lt _).le 2)
          (pow_le_pow_left₀ (deriv_chainPsi_nonneg _) (deriv_chainPsi_lt _).le 2)
      · simp [h]
    · by_cases h : 0 < k.1
      · simp only [h, ↓reduceDIte]
        have hphi_sq : ∀ s : ℝ, deriv chainPhi s ^ 2 ≤ 1.65 ^ 2 := fun s ↦
          pow_le_pow_left₀ (deriv_chainPhi_pos s).le
            ((deriv_chainPhi_le s).trans sqrt_exp_one_lt.le) 2
        exact weighted_pair_sq_le (γ := γ) (M := 1.65 ^ 2)
          (c₁ := -deriv chainPhi (u k)) (c₂ := deriv chainPhi (-u k))
          (z₁ := blk T K (bPlus ⟨k.1 - 1, by have := k.2; omega⟩) v ⟨K - 1, by omega⟩)
          (z₂ := blk T K (bMinus ⟨k.1 - 1, by have := k.2; omega⟩) v ⟨K - 1, by omega⟩)
          (by simpa [neg_sq] using hphi_sq (u k)) (hphi_sq (-u k))
      · simp [h]
  rw [sum_fin_init_dite, sum_fin_tail_dite, ← Finset.mul_sum, ← Finset.mul_sum] at hcoord_sum
  simp only [
    show ∀ i : Fin (T - 1), (⟨i.1 + 1 - 1, by omega⟩ : Fin (T - 1)) = i from
      fun i ↦ Fin.ext (Nat.add_sub_cancel _ _)] at hcoord_sum
  have hny1 := sum_blk_coord_sq_le v ⟨0, hK⟩; have hny2 := sum_blk_coord_sq_le v ⟨K - 1, by omega⟩
  nlinarith [sq_nonneg γ, sq_nonneg ‖v‖]

private lemma isJointlySmoothOn_detHardProblem {L μ Δ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hε : 0 < ε) (hκ : 370 ≤ L / μ) (hreg : ε ^ 2 ≤ L * Δ / (96 * 370)) :
    IsJointlySmoothOn (detHardProblem L μ Δ ε).f (detHardProblem L μ Δ ε).Y L := by
  let T := T_det L Δ ε; let K := K_det L μ; let L0 := L0_det L
  let lam := lam_det L ε; let γ := gamma_det L μ ε; let R := R_det L μ ε
  have hK : 1 ≤ K := one_le_K_det hκ
  refine ⟨hL.le, ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩, ?_⟩
  · rw [show Function.uncurry (detHardProblem L μ Δ ε).f = fun p : PVec T × DVec T K ↦
        L0 * lam ^ 2 * H_det L μ T (lam⁻¹ • p.1) +
          couplingTerm_det T K hK γ (lam⁻¹ • p.1) p.2 -
          (1 / 2) * ∑ idx, blockTridiagOp T K (alpha_det L) μ p.2 idx * p.2 idx from
        funext fun p ↦ by
          dsimp only [Function.uncurry]
          rw [detHardProblem_f_eq L μ Δ ε hκ p.1 p.2, PiLp.inner_apply]
          simp [RCLike.inner_apply, T, K, L0, lam, γ],
      contDiffOn_univ]
    let px : Fin T → (PVec T × DVec T K →L[ℝ] ℝ) :=
      fun j ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin T ↦ ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _)
    let py : Fin (2 * (T - 1)) → Fin K → (PVec T × DVec T K →L[ℝ] ℝ) := fun b j ↦
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin K ↦ ℝ) j).comp
        ((blockSlice (2 * (T - 1)) K b).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ _ _))
    let qy : Fin (2 * (T - 1) * K) → (PVec T × DVec T K →L[ℝ] ℝ) := fun idx ↦
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (2 * (T - 1) * K) ↦ ℝ) idx).comp
        (ContinuousLinearMap.snd ℝ _ _)
    let qAy : Fin (2 * (T - 1) * K) → (PVec T × DVec T K →L[ℝ] ℝ) := fun idx ↦
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (2 * (T - 1) * K) ↦ ℝ) idx).comp
        ((blockTridiagOp T K (alpha_det L) μ).toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ _ _))
    have hsc : ∀ j : Fin T, ContDiff ℝ 1 (fun p : PVec T × DVec T K ↦ (lam⁻¹ • p.1) j) :=
      fun j ↦ contDiff_const.mul (px j).contDiff
    have hH_cd : ContDiff ℝ 1 (fun p : PVec T × DVec T K ↦ H_det L μ T (lam⁻¹ • p.1)) :=
      (contDiff_H_det_nat_infty L μ T (n := 1)).comp
        (lam⁻¹ • ContinuousLinearMap.fst ℝ (PVec T) (DVec T K)).contDiff
    refine ((contDiff_const.mul hH_cd).add
      (contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_))).sub
      (contDiff_const.mul (ContDiff.sum fun idx _ ↦ (qAy idx).contDiff.mul (qy idx).contDiff))
    exact (((((contDiff_chainPsi_nat_infty (n := 1)).comp (hsc ⟨i.1, by omega⟩)).mul
        (py (bPlus i) ⟨0, hK⟩).contDiff).sub
      (((contDiff_chainBarPhi_nat_infty (n := 1)).comp (hsc ⟨i.1 + 1, by omega⟩)).mul
        (py (bPlus i) ⟨K - 1, by omega⟩).contDiff)).add
      (((contDiff_chainPsi_nat_infty (n := 1)).comp (hsc ⟨i.1, by omega⟩).neg).mul
        (py (bMinus i) ⟨0, hK⟩).contDiff)).add
      (((contDiff_chainBarPhi_nat_infty (n := 1)).comp (hsc ⟨i.1 + 1, by omega⟩).neg).mul
        (py (bMinus i) ⟨K - 1, by omega⟩).contDiff)
  · intro x x' y hy y' hy'
    rw [gradX_detHardProblem_eq hL hε hκ hreg, gradX_detHardProblem_eq hL hε hκ hreg,
      gradY_detHardProblem_eq hκ, gradY_detHardProblem_eq hκ]
    have hlam_pos := lam_det_pos hL hε; have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    have hγ_pos := gamma_det_pos hL hμ hε hκ; have hR_pos := R_det_pos hL hμ hε hκ
    have hL0_pos := L0_det_pos hL; have hth_le := theta_det_le hL hμ hκ
    have hγ_lam := gamma_det_div_lam_det_lt hL hμ hε hκ
    have h10 : 10 * (γ / lam) ≤ 12.2 * L0 := by linarith
    have hγR_lam := gamma_det_mul_R_det_div_lam_sq hL hμ hε hκ
    have hsc_norm : ∀ a b : PVec T, ‖lam⁻¹ • a - lam⁻¹ • b‖ = lam⁻¹ * ‖a - b‖ := fun a b ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
    have hy_coord : ∀ idx, |y' idx| ≤ R := fun idx ↦ by
      rw [detHardProblem_Y, BoxProjection.mem_extendedBox_iff] at hy'
      exact abs_le.mpr ⟨by exact_mod_cast (hy' idx).1, by exact_mod_cast (hy' idx).2⟩
    have hgx_bound : ‖gradX_det L μ Δ ε hκ x y - gradX_det L μ Δ ε hκ x' y'‖ ≤
        359.7 * L0 * ‖x - x'‖ + 12.2 * L0 * ‖y - y'‖ := by
      let cp := couplingPrimalGrad_det T K hK γ
      have hsplit : gradX_det L μ Δ ε hκ x y - gradX_det L μ Δ ε hκ x' y' =
          (L0 * lam) • (gradH_det L μ T (lam⁻¹ • x) - gradH_det L μ T (lam⁻¹ • x')) +
            (lam⁻¹ • (cp (lam⁻¹ • x) y - cp (lam⁻¹ • x) y') +
             lam⁻¹ • (cp (lam⁻¹ • x) y' - cp (lam⁻¹ • x') y')) := by
        rw [gradX_det_def, gradX_det_def]; dsimp [cp]; module
      have ht1 : ‖(L0 * lam) • (gradH_det L μ T (lam⁻¹ • x) - gradH_det L μ T (lam⁻¹ • x'))‖ ≤
          188.5 * L0 * ‖x - x'‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 := (norm_gradH_det_sub_le hL hμ hκ T (lam⁻¹ • x) (lam⁻¹ • x')).trans_eq
          (by rw [hsc_norm])
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L0 * lam)
        nlinarith [norm_nonneg (x - x'),
          show L0 * lam * (188.5 * (lam⁻¹ * ‖x - x'‖)) = 188.5 * L0 * ‖x - x'‖ by
            field_simp [hlam_ne]]
      have ht2 : ‖lam⁻¹ • (cp (lam⁻¹ • x) y - cp (lam⁻¹ • x) y')‖ ≤ 12.2 * L0 * ‖y - y'‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
        have h1 := norm_couplingPrimalGrad_det_sub_snd_le T K hK hγ_pos.le (lam⁻¹ • x) y y'
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam_pos.le)
        nlinarith [norm_nonneg (y - y'),
          show lam⁻¹ * (10 * γ * ‖y - y'‖) = (10 * (γ / lam)) * ‖y - y'‖ by ring]
      have ht3 : ‖lam⁻¹ • (cp (lam⁻¹ • x) y' - cp (lam⁻¹ • x') y')‖ ≤ 171.2 * L0 * ‖x - x'‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
        have h1 := (norm_couplingPrimalGrad_det_sub_fst_le T K hK hγ_pos.le
          hR_pos.le hy_coord (lam⁻¹ • x) (lam⁻¹ • x')).trans_eq (by rw [hsc_norm])
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam_pos.le)
        have h3 : lam⁻¹ * (34.5 * γ * R * (lam⁻¹ * ‖x - x'‖)) =
            (34.5 * (4.9 * theta_det L μ * L0)) * ‖x - x'‖ := by
          dsimp only [lam, γ, R] at *
          rw [← hγR_lam]; field_simp [hlam_ne]
        dsimp only [lam, γ, R, cp] at *
        nlinarith [mul_nonneg hL0_pos.le (norm_nonneg (x - x')),
          mul_le_mul_of_nonneg_left hth_le (by positivity : 0 ≤ 34.5 * 4.9 * L0 * ‖x - x'‖)]
      rw [hsplit]
      exact ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans (by linarith)
    have hgy_bound : ‖gradY_det L μ Δ ε hκ x y - gradY_det L μ Δ ε hκ x' y'‖ ≤
        12.2 * L0 * ‖x - x'‖ + 186 * L0 * ‖y - y'‖ := by
      let cd := couplingDualGrad_det T K hK γ
      have hsplit : gradY_det L μ Δ ε hκ x y - gradY_det L μ Δ ε hκ x' y' =
          (cd (lam⁻¹ • x) - cd (lam⁻¹ • x')) - blockTridiagOp T K (alpha_det L) μ (y - y') := by
        rw [gradY_det_def, gradY_det_def]; dsimp [cd]; rw [map_sub]; abel
      have ht1 : ‖cd (lam⁻¹ • x) - cd (lam⁻¹ • x')‖ ≤ 12.2 * L0 * ‖x - x'‖ := by
        have h1 := (norm_couplingDualGrad_det_sub_le T K hK hγ_pos.le
          (lam⁻¹ • x) (lam⁻¹ • x')).trans_eq (by rw [hsc_norm])
        nlinarith [norm_nonneg (x - x'),
          show 10 * γ * (lam⁻¹ * ‖x - x'‖) = (10 * (γ / lam)) * ‖x - x'‖ by ring]
      have ht2 : ‖blockTridiagOp T K (alpha_det L) μ (y - y')‖ ≤ 186 * L0 * ‖y - y'‖ := by
        have h1 := norm_blockTridiagOp_le T K
          (by rw [alpha_det_def]; positivity : 0 ≤ alpha_det L) hμ.le (y - y')
        have hμL0 := mu_le_L0_det hμ hκ
        have hαL0 : alpha_det L = 46.25 * L0 := by dsimp [L0]; rw [alpha_det_def, L0_det_def]; ring
        have hsum : μ + 4 * alpha_det L ≤ 186 * L0 := by linarith
        nlinarith [norm_nonneg (y - y')]
      rw [hsplit]; exact (norm_sub_le _ _).trans (add_le_add ht1 ht2)
    refine le_of_sq_le_sq ?_ (mul_nonneg hL.le (norm_nonneg _))
    rw [norm_toLp_prod_sq, mul_pow, norm_toLp_prod_sq,
      show L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) = (370 * L0) ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) by
        congr 1; dsimp [L0]; rw [L0_det_def]; ring]
    have hx_sq := pow_le_pow_left₀ (norm_nonneg _) hgx_bound 2
    have hy_sq := pow_le_pow_left₀ (norm_nonneg _) hgy_bound 2
    nlinarith [sq_nonneg (‖x - x'‖ - ‖y - y'‖), sq_nonneg L0]

private lemma isStronglyConcaveInY_detHardProblem {L μ Δ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hε : 0 < ε) (hκ : 370 ≤ L / μ) (hreg : ε ^ 2 ≤ L * Δ / (96 * 370)) :
    IsStronglyConcaveInY (detHardProblem L μ Δ ε).f (detHardProblem L μ Δ ε).Y μ := by
  have hdom : IsAdmissibleDomain (detHardProblem L μ Δ ε).Y :=
    (isBoundedBox_symmetricCube (R_det_pos hL hμ hε hκ).le).isAdmissibleDomain
  rw [isStronglyConcaveInY_iff_grad_ineq hdom.convex
    (isJointlySmoothOn_detHardProblem hL hμ hε hκ hreg)]
  refine ⟨hμ, fun x y _ y' _ ↦ ?_⟩
  rw [gradY_detHardProblem_eq hκ, detHardProblem_f_eq L μ Δ ε hκ,
    detHardProblem_f_eq L μ Δ ε hκ, couplingTerm_det_eq_inner, couplingTerm_det_eq_inner]
  rw [gradY_det_def]
  set g := couplingDualGrad_det (T_det L Δ ε) (K_det L μ) (one_le_K_det hκ) (gamma_det L μ ε)
    ((lam_det L ε)⁻¹ • x)
  set A := blockTridiagOp (T_det L Δ ε) (K_det L μ) (alpha_det L) μ
  have hpos := norm_sq_le_inner_blockTridiagOp (T_det L Δ ε) (K_det L μ)
    (by rw [alpha_det_def]; positivity : 0 ≤ alpha_det L) μ (y - y')
  have hsymm := inner_blockTridiagOp_symm (T_det L Δ ε) (K_det L μ) (alpha_det L) μ y' y
  have h1 : inner ℝ (A y') y = inner ℝ y' (A y) := hsymm
  have h2 : inner ℝ (A y') y' = inner ℝ y' (A y') := real_inner_comm y' (A y')
  have h3 : inner ℝ y (A y') = inner ℝ y' (A y) := (real_inner_comm (A y') y).trans hsymm
  have hid : (L0_det L * lam_det L ε ^ 2 * H_det L μ (T_det L Δ ε) ((lam_det L ε)⁻¹ • x) +
        inner ℝ g y' - (1 / 2) * inner ℝ y' (A y')) + inner ℝ (g - A y') (y - y') -
      (L0_det L * lam_det L ε ^ 2 * H_det L μ (T_det L Δ ε) ((lam_det L ε)⁻¹ • x) +
        inner ℝ g y - (1 / 2) * inner ℝ y (A y)) = (1 / 2) * inner ℝ (y - y') (A (y - y')) := by
    simp only [inner_sub_left, inner_sub_right, map_sub]
    rw [h1, h2, h3]
    ring
  linarith

private lemma hasPrimalGapBound_detHardProblem {L μ Δ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hκ : 370 ≤ L / μ) (hreg : ε ^ 2 ≤ L * Δ / (96 * 370)) :
    HasPrimalGapBound (detHardProblem L μ Δ ε).f (detHardProblem L μ Δ ε).Y Δ := by
  set s := L0_det L * lam_det L ε ^ 2
  have hs_pos : 0 < s := mul_pos (L0_det_pos hL) (sq_pos_of_pos (lam_det_pos hL hε))
  have hlam_ne : lam_det L ε ≠ 0 := (lam_det_pos hL hε).ne'
  simp only [hasPrimalGapBound_def, funext (primalFun_detHardProblem hL hμ hε hκ hreg)]
  have hrange :
      Set.range (fun x : PVec (T_det L Δ ε) ↦ s * chainF (T_det L Δ ε) ((lam_det L ε)⁻¹ • x)) =
      (fun r ↦ s * r) '' Set.range (chainF (T_det L Δ ε)) := by
    ext z; simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, ⟨_, rfl⟩, hx⟩, fun ⟨_, ⟨u, rfl⟩, hz⟩ ↦
      ⟨lam_det L ε • u, by rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]; exact hz⟩⟩
  have hbdd := bddBelow_range_chainF (T_det L Δ ε)
  refine ⟨?_, ?_⟩
  · rw [hrange]; rcases hbdd with ⟨m, hm⟩
    exact ⟨s * m, fun z ⟨r, hr, hzr⟩ ↦ hzr ▸ mul_le_mul_of_nonneg_left (hm hr) hs_pos.le⟩
  · rw [hrange, ← Monotone.map_csInf_of_continuousAt (f := fun r ↦ s * r)
        (continuous_const.mul continuous_id).continuousAt
        (fun a b hab ↦ mul_le_mul_of_nonneg_left hab hs_pos.le)
        (Set.range_nonempty _) hbdd, smul_zero]
    have hgap := chainF_zero_sub_inf_le (T_det L Δ ε)
    have hs_eq : s = 4 * ε ^ 2 / L0_det L := by
      dsimp [s]; rw [lam_det_def]; field_simp [(L0_det_pos hL).ne']; ring
    have hlin : s * chainF (T_det L Δ ε) 0 - s * sInf (Set.range (chainF (T_det L Δ ε))) ≤
        (48 * ε ^ 2 / L0_det L) * (T_det L Δ ε : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hgap hs_pos.le
      rw [hs_eq] at hmul ⊢
      nlinarith [show 4 * ε ^ 2 / L0_det L * (12 * (T_det L Δ ε : ℝ)) =
        48 * ε ^ 2 / L0_det L * (T_det L Δ ε : ℝ) by ring]
    exact hlin.trans (T_det_mul_le hL hΔ hε)

/-- The deterministic tridiagonal hard instance belongs to `InClassF L μ Δ` whenever
`370 ≤ L / μ` and `ε ^ 2 ≤ L * Δ / (96 * 370)`. -/
theorem detHardProblem_inClassF {L μ Δ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hε : 0 < ε) (hκ : 370 ≤ L / μ) (hreg : ε ^ 2 ≤ L * Δ / (96 * 370)) :
    InClassF L μ Δ (detHardProblem L μ Δ ε) := by
  have hμL : μ ≤ L := by have h := (le_div_iff₀ hμ).mp hκ; linarith
  exact ⟨hμ, hμL,
    (isBoundedBox_symmetricCube (R_det_pos hL hμ hε hκ).le).isAdmissibleDomain,
    isJointlySmoothOn_detHardProblem hL hμ hε hκ hreg,
    isStronglyConcaveInY_detHardProblem hL hμ hε hκ hreg,
    hasPrimalGapBound_detHardProblem hL hμ hΔ hε hκ hreg⟩

end ClassMembership

/-! ### 2. Deterministic Zero-Chain Lower Bound on Primal Stationarity and Complexity -/

section LowerBound

private lemma hCoord_det_zero_of_one_le (L μ : ℝ) (T : ℕ) (p : Fin T) (hp : 1 ≤ p.1) :
    hCoord_det L μ T p 0 = 0 := by
  have hbphi0 : chainBarPhi 0 = 0 := by linarith [chainPhi_eq_chainBarPhi_add 0, chainPhi_zero]
  rw [hCoord_det_def]
  simp [show p.1 ≠ 0 by omega, chainPsi_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    deriv_chainPsi_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), hbphi0]

/-- Zero-chain invariance for `detHardProblem`: any zero-respecting algorithm making at most
`(T - 1)(K + 1)` queries to `exactStochOracle` outputs a vector whose last coordinate vanishes. -/
theorem detHardProblem_trajOutput_last_eq_zero {L μ Δ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hκ : 370 ≤ L / μ) (hreg : ε ^ 2 ≤ L * Δ / (96 * 370))
    (σ : ℝ) {N : ℕ} (hN : N ≤ (T_det L Δ ε - 1) * (K_det L μ + 1))
    (A : ZeroRespectingAlg (T_det L Δ ε) (2 * (T_det L Δ ε - 1) * K_det L μ) N
      (detHardProblem L μ Δ ε).Y)
    (ω : A.Ω₀ ×
      (Fin N →
        (exactStochOracle (detHardProblem L μ Δ ε)
          (detHardProblem_inClassF hL hμ hΔ hε hκ hreg).2.2.1
          (detHardProblem_inClassF hL hμ hΔ hε hκ hreg).2.2.2.1 σ).Ξ)) :
    trajOutput
      (exactStochOracle (detHardProblem L μ Δ ε)
        (detHardProblem_inClassF hL hμ hΔ hε hκ hreg).2.2.1
        (detHardProblem_inClassF hL hμ hΔ hε hκ hreg).2.2.2.1 σ)
      A ω ⟨T_det L Δ ε - 1, by have := two_le_T_det hε hreg; omega⟩ = 0 := by
  classical
  let P := detHardProblem L μ Δ ε
  let hP := detHardProblem_inClassF hL hμ hΔ hε hκ hreg
  let O := exactStochOracle P hP.2.2.1 hP.2.2.2.1 σ
  let T := T_det L Δ ε; let K := K_det L μ
  have hT2 : 2 ≤ T := two_le_T_det hε hreg
  have hT1 : 1 ≤ T := by omega
  have hK1 : 1 ≤ K := one_le_K_det hκ
  let x : ℕ → Fin T → ℝ := fun t p ↦ if ht : t < N then trajQueryX O A ω ⟨t, ht⟩ p else 0
  let gx : ℕ → Fin T → ℝ := fun t p ↦ if ht : t < N then (runTraj O A ω ⟨t, ht⟩).1 p else 0
  let y : ℕ → Fin (T - 1) → Bool → EuclideanSpace ℝ (Fin K) := fun t i c ↦
    if ht : t < N then blk T K (if c then bPlus i else bMinus i) (trajQueryY O A ω ⟨t, ht⟩) else 0
  let gy : ℕ → Fin (T - 1) → Bool → EuclideanSpace ℝ (Fin K) := fun t i c ↦
    if ht : t < N then blk T K (if c then bPlus i else bMinus i) (runTraj O A ω ⟨t, ht⟩).2 else 0
  have hO_eval : ∀ x' y' ξ, O.eval x' y' ξ =
      if y' ∈ P.Y then (gradX P.f x' y', gradY P.f x' y') else (0, 0) := fun _ _ _ ↦ rfl
  have heval : ∀ t (ht : t < N),
      (runTraj O A ω ⟨t, ht⟩).1 =
        gradX_det L μ Δ ε hκ (trajQueryX O A ω ⟨t, ht⟩) (trajQueryY O A ω ⟨t, ht⟩) ∧
      (runTraj O A ω ⟨t, ht⟩).2 =
        gradY_det L μ Δ ε hκ (trajQueryX O A ω ⟨t, ht⟩) (trajQueryY O A ω ⟨t, ht⟩) := fun t ht ↦ by
    rw [runTraj_apply, hO_eval,
      ite_eq_left_iff.mpr fun h ↦ absurd (trajQueryY_mem O A ω ⟨t, ht⟩) h]
    exact ⟨gradX_detHardProblem_eq hL hε hκ hreg _ _, gradY_detHardProblem_eq hκ _ _⟩
  refine blockTridiag_output_last_eq_zero hT1 hK1 (alpha_det L) μ x gx y gy
    (fun t p hprev ↦ by
      by_cases ht : t < N <;> simp only [x, ht, ↓reduceDIte]; by_contra hne
      rcases mem_iUnion.mp (supp_trajQueryX_subset O A ω ⟨t, ht⟩ hne) with ⟨s, hs⟩
      rcases mem_iUnion.mp hs with ⟨hst, hsp⟩
      exact hsp ((by simp [gx, s.2] : gx s.1 p = (runTraj O A ω s).1 p) ▸ hprev s.1 hst))
    (fun t i c k hprev ↦ by
      by_cases ht : t < N <;> simp only [y, ht, ↓reduceDIte, blockSlice_apply, PiLp.zero_apply]
      by_contra hne
      let idx : Fin (2 * (T - 1) * K) := finProdFinEquiv (if c then bPlus i else bMinus i, k)
      rcases mem_iUnion.mp (supp_trajQueryY_subset O A ω ⟨t, ht⟩ hne) with ⟨s, hs⟩
      rcases mem_iUnion.mp hs with ⟨hst, hsp⟩
      exact hsp ((by simp only [gy, s.2, ↓reduceDIte, blockSlice_apply, idx] :
        gy s.1 i c k = (runTraj O A ω s).2 idx) ▸ hprev s.1 hst))
    (fun t p hp hxp hyp_prev hyp_curr ↦ by
      by_cases ht : t < N <;> simp only [gx, ht, ↓reduceDIte]
      have hx_coord : trajQueryX O A ω ⟨t, ht⟩ p = 0 := by
        simpa only [x, ht, ↓reduceDIte] using hxp
      rw [(heval t ht).1]
      simp only [gradX_det_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradH_det_apply,
        couplingPrimalGrad_det_apply, couplingPrimalGradCoord_det_def]
      rw [hx_coord, mul_zero, hCoord_det_zero_of_one_le L μ T p hp, mul_zero, zero_add]
      by_cases h1 : p.1 + 1 < T_det L Δ ε <;> by_cases h2 : 0 < p.1 <;>
        simp only [h1, h2, ↓reduceDIte]
      · have hb1 := hyp_curr (by omega) true; have hb2 := hyp_curr (by omega) false
        have hb3 := hyp_prev true; have hb4 := hyp_prev false
        simp only [y, ht, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] at hb1 hb2 hb3 hb4
        rw [hb1, hb2, hb3, hb4]; ring
      · have hb1 := hyp_curr (by omega) true; have hb2 := hyp_curr (by omega) false
        simp only [y, ht, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] at hb1 hb2
        rw [hb1, hb2]; ring
      · have hb3 := hyp_prev true; have hb4 := hyp_prev false
        simp only [y, ht, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] at hb3 hb4
        rw [hb3, hb4]; ring
      · ring)
    (fun t i c ↦ by
      by_cases ht : t < N
      · let u := (lam_det L ε)⁻¹ • trajQueryX O A ω ⟨t, ht⟩
        let s : ℝ := if c then 1 else -1
        have hpsi0 : chainPsi 0 = 0 := chainPsi_of_le (by norm_num)
        have hbphi0 : chainBarPhi 0 = 0 := by
          linarith [chainPhi_eq_chainBarPhi_add 0, chainPhi_zero]
        have hu0 : ∀ q : Fin T, x t q = 0 → u q = 0 := fun q hq ↦ by
          have hxq : trajQueryX O A ω ⟨t, ht⟩ q = 0 := by simpa only [x, ht, ↓reduceDIte] using hq
          simp [u, hxq]
        refine ⟨gamma_det L μ ε * chainPsi (s * u ⟨i.1, by omega⟩),
          (-s) * gamma_det L μ ε * chainBarPhi (s * u ⟨i.1 + 1, by omega⟩),
          fun hx0 ↦ by simp [hu0 _ hx0, hpsi0], fun hx1 ↦ by simp [hu0 _ hx1, hbphi0], ?_⟩
        simp only [gy, y, ht, ↓reduceDIte, (heval t ht).2, gradY_det_def, map_sub]
        rw [blockSlice_blockTridiagOp]; congr 1
        rw [couplingDualGrad_det_def, blockSlice_blockAssemble]
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, bMinus_val,
            show (2 * i.1 + 1) / 2 = i.1 by omega, show ¬ (2 * i.1 + 1) % 2 = 0 by omega,
            s, u, neg_one_mul, neg_neg, one_mul]
        · simp only [↓reduceIte, bPlus_val,
            show (2 * i.1) / 2 = i.1 by omega, show (2 * i.1) % 2 = 0 by omega,
            s, u, one_mul, neg_mul]
      · refine ⟨0, 0, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
        simp only [gy, y, ht, ↓reduceDIte, map_zero, sub_zero]; ext k; simp [twoEndVec_def])
    hN
    (fun hprev ↦ by
      by_contra hne
      rcases mem_iUnion.mp (supp_trajOutput_subset O A ω hne) with ⟨s, hs⟩
      exact hs ((by simp [gx, s.2] :
        gx s.1 ⟨T - 1, by omega⟩ = (runTraj O A ω s).1 ⟨T - 1, by omega⟩) ▸ hprev s.1 s.2))

/-- Deterministic primal-gradient lower bound of Li, Tian, Zhang, and Jadbabaie (2021, Theorem 1):
for any zero-respecting algorithm making `N ≤ (T - 1)(K + 1)` oracle calls against the exact
gradient oracle `exactStochOracle` (for any noise parameter `σ`), the expected primal gradient norm
strictly exceeds `ε`. -/
theorem det_primal_grad_lower_bound {L μ Δ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hε : 0 < ε) (hκ : 370 ≤ L / μ) (hreg : ε ^ 2 ≤ L * Δ / (96 * 370)) (σ : ℝ)
    {N : ℕ} (hN : N ≤ (T_det L Δ ε - 1) * (K_det L μ + 1))
    (A : ZeroRespectingAlg (T_det L Δ ε) (2 * (T_det L Δ ε - 1) * K_det L μ) N
      (detHardProblem L μ Δ ε).Y) :
    ENNReal.ofReal ε <
      expectedGradNorm
        (exactStochOracle (detHardProblem L μ Δ ε)
          (detHardProblem_inClassF hL hμ hΔ hε hκ hreg).2.2.1
          (detHardProblem_inClassF hL hμ hΔ hε hκ hreg).2.2.2.1 σ) A := by
  let P := detHardProblem L μ Δ ε
  let hP := detHardProblem_inClassF hL hμ hΔ hε hκ hreg
  let O := exactStochOracle P hP.2.2.1 hP.2.2.2.1 σ
  let T := T_det L Δ ε
  have hT1 : 1 ≤ T := by have := two_le_T_det hε hreg; omega
  have hL0_pos := L0_det_pos hL; have hlam_pos := lam_det_pos hL hε
  have hL0_lam : L0_det L * lam_det L ε = 2 * ε := by rw [lam_det_def]; field_simp [hL0_pos.ne']
  have hfun : primalFun P.f P.Y =
      fun x : PVec T ↦ L0_det L * lam_det L ε ^ 2 * chainF T ((lam_det L ε)⁻¹ • x) :=
    funext (primalFun_detHardProblem hL hμ hε hκ hreg)
  have hgrad_point : ∀ ω : A.Ω₀ × (Fin N → O.Ξ),
      2 * ε ≤ ‖∇ (primalFun P.f P.Y) (trajOutput O A ω)‖ := fun ω ↦ by
    let xHat := trajOutput O A ω; let uHat := (lam_det L ε)⁻¹ • xHat
    have hx_last : xHat ⟨T - 1, by omega⟩ = 0 :=
      detHardProblem_trajOutput_last_eq_zero hL hμ hΔ hε hκ hreg σ hN A ω
    have hchain_gt : 1 < ‖gradient (chainF T) uHat‖ :=
      one_lt_norm_gradient_chainF hT1 (by simp [uHat, hx_last] : |uHat ⟨T - 1, by omega⟩| < 1)
    have hgrad_eq : gradient (primalFun P.f P.Y) xHat =
        (L0_det L * lam_det L ε) • gradient (chainF T) uHat := by
      rw [hfun]
      have hf_chain : HasFDerivAt (chainF T) (innerSL ℝ (gradient (chainF T) uHat)) uHat := by
        rw [(hasGradientAt_chainF T uHat).gradient]
        exact Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_chainF T uHat)
      have hg : HasFDerivAt
          (fun w : PVec T ↦ L0_det L * lam_det L ε ^ 2 * chainF T ((lam_det L ε)⁻¹ • w))
          (innerSL ℝ ((L0_det L * lam_det L ε) • gradient (chainF T) uHat)) xHat := by
        refine ((hf_chain.comp xHat
          ((ContinuousLinearMap.id ℝ (PVec T)).hasFDerivAt.const_smul (lam_det L ε)⁻¹)).const_mul
          (L0_det L * lam_det L ε ^ 2)).congr_fderiv ?_
        ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply,
          smul_eq_mul, innerSL_apply_apply]
        change L0_det L * lam_det L ε ^ 2 *
            inner ℝ (gradient (chainF T) uHat) ((lam_det L ε)⁻¹ • v) =
          inner ℝ ((L0_det L * lam_det L ε) • gradient (chainF T) uHat) v
        rw [real_inner_smul_right, real_inner_smul_left]; field_simp [hlam_pos.ne']
      exact (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr hg).gradient
    rw [hgrad_eq, norm_smul, Real.norm_of_nonneg (mul_nonneg hL0_pos.le hlam_pos.le), hL0_lam]
    nlinarith
  have hlint_le : ENNReal.ofReal (2 * ε) ≤ expectedGradNorm O A := by
    calc ENNReal.ofReal (2 * ε) = ∫⁻ _, ENNReal.ofReal (2 * ε) ∂(trajMeasure O A) := by simp
      _ ≤ ∫⁻ ω, ENNReal.ofReal ‖∇ (primalFun P.f P.Y) (trajOutput O A ω)‖ ∂(trajMeasure O A) :=
          lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hgrad_point ω)
      _ = expectedGradNorm O A := rfl
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hlint_le

/-- Deterministic minimax stationarity complexity lower bound of Li, Tian, Zhang, and Jadbabaie
(2021, Theorem 1) cited in `\label{cor:combined}`: for any
`L, μ, Δ, ε > 0` with `370 ≤ L / μ` and `ε ^ 2 ≤ L * Δ / (96 * 370)`, and any noise parameter
`σ`, `⌊c_det · √(L / μ) · L · Δ / ε²⌋ < worstCaseGradComplexity (InClassF L μ Δ) σ ε`. -/
theorem det_worstCaseGradComplexity_lower_bound {L μ Δ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hΔ : 0 < Δ) (hε : 0 < ε) (hκ : 370 ≤ L / μ) (hreg : ε ^ 2 ≤ L * Δ / (96 * 370)) (σ : ℝ) :
    (Nat.floor (c_det * Real.sqrt (L / μ) * L * Δ / ε ^ 2) : ℕ∞) <
      worstCaseGradComplexity (InClassF L μ Δ) σ ε := by
  let hP := detHardProblem_inClassF hL hμ hΔ hε hκ hreg
  refine lt_worstCaseGradComplexity_of_hard_instance hP
    (exactStochOracle (detHardProblem L μ Δ ε) hP.2.2.1 hP.2.2.2.1 σ) fun N hN A ↦ ?_
  have hM : Nat.floor (c_det * Real.sqrt (L / μ) * L * Δ / ε ^ 2) ≤
      (T_det L Δ ε - 1) * (K_det L μ + 1) := by
    refine (Nat.floor_mono ?_).trans_eq (Nat.floor_natCast _)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hT2 : 2 ≤ T_det L Δ ε := two_le_T_det hε hreg
    have hT_cast : ((T_det L Δ ε - 1 : ℕ) : ℝ) = (T_det L Δ ε : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ T_det L Δ ε), Nat.cast_one]
    have hT_bound : L0_det L * Δ / (48 * ε ^ 2) ≤ 4 * ((T_det L Δ ε - 1 : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one (L0_det L * Δ / (48 * ε ^ 2))
      have h2r : (2 : ℝ) ≤ (T_det L Δ ε : ℝ) := by exact_mod_cast hT2
      linarith [show (T_det L Δ ε : ℝ) = ↑⌊L0_det L * Δ / (48 * ε ^ 2)⌋₊ from rfl]
    have hK_bound : Real.sqrt (L / μ) ≤ 19 * ((K_det L μ : ℝ) + 1) := by
      have hfl := Nat.lt_floor_add_one (Real.sqrt (L / μ) / 19)
      linarith [show (K_det L μ : ℝ) = ↑⌊Real.sqrt (L / μ) / 19⌋₊ from rfl]
    have hprod := mul_le_mul hT_bound hK_bound (Real.sqrt_nonneg _) (by positivity)
    rw [show c_det * Real.sqrt (L / μ) * L * Δ / ε ^ 2 =
        (1 / 76) * ((L0_det L * Δ / (48 * ε ^ 2)) * Real.sqrt (L / μ)) by
      rw [c_det_def, L0_det_def]; ring]
    linarith
  exact det_primal_grad_lower_bound hL hμ hΔ hε hκ hreg σ (hN.trans hM) A

end LowerBound

end Papers.arxiv_2609_30877

end
