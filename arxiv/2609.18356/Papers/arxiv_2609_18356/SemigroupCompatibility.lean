module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Arz, "Pathology-Free Real-Space
   Renormalization Group Theory on an Inverse Limit Space", arXiv:2609.18356 (v1),
   https://arxiv.org/abs/2609.18356. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18356.InverseLimitRGT

/-!
# Semigroup Compatibility of the Inverse-Limit Renormalization Group Transformation

This module formalizes the semigroup compatibility theorem (`Theorem 2.11` / `Eq4`) at the end of
Section 2.1 in Fabio Arz, *Pathology-Free Real-Space Renormalization Group Theory on an Inverse
Limit Space* (`arXiv:2609.18356v1`, lines 867–931).

## Main declarations

* `Papers.arxiv_2609_18356.CoveringRGTTower.iteratedLevelRGT`: the `k`-fold finite-volume
  renormalization group composition `R_{m+1} ∘ R_{m+2} ∘ ⋯ ∘ R_{m+k}`.
* `Papers.arxiv_2609_18356.CoveringRGTTower.configSupNorm_iteratedLevelRGT_sub_le`: `k`-fold
  non-expansiveness `‖R_{m+1} ⋯ R_{m+k} H₁ - R_{m+1} ⋯ R_{m+k} H₂‖_∞ ≤ ‖H₁ - H₂‖_∞`.
* `Papers.arxiv_2609_18356.CoveringRGTTower.theorem_2_11`: semigroup compatibility
  `(R^k H)_m = lim_{n → ∞} ω_{(n-k)m} R_{n-k+1} R_{n-k+2} ⋯ R_n H_n` (`Theorem 2.11` / `Eq4`).

## Source correspondence

* Section 2.1 (`Theorem 2.11` / `Eq4`, lines 867–931) in `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18356

open Filter Topology

namespace CoveringRGTTower

attribute [local instance] CoveringRGTTower.fintypeVertex
attribute [local instance] CoveringRGTTower.decEqVertex
attribute [local instance] CoveringRGTTower.fintypeEdge
attribute [local instance] CoveringRGTTower.symGroup
attribute [local instance] CoveringRGTTower.symAction

/-- Index-cast transport for finite-volume Hamiltonians along `n₁ = n₂`. -/
def castLevel (T : CoveringRGTTower) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (H : SpinConfig (T.VAt n₁) → ℝ) : SpinConfig (T.VAt n₂) → ℝ :=
  h ▸ H

@[simp]
theorem castLevel_rfl (T : CoveringRGTTower) (n : ℕ) (H : SpinConfig (T.VAt n) → ℝ) :
    T.castLevel rfl H = H := rfl

theorem castLevel_trans (T : CoveringRGTTower) {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃)
    (H : SpinConfig (T.VAt n₁) → ℝ) :
    T.castLevel h₂ (T.castLevel h₁ H) = T.castLevel (h₁.trans h₂) H := by
  subst h₁; subst h₂; rfl

theorem levelRGT_castLevel (T : CoveringRGTTower) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (H : SpinConfig (T.VAt (n₁ + 1)) → ℝ) :
    T.levelRGT n₂ (T.castLevel (congrArg (· + 1) h) H) = T.castLevel h (T.levelRGT n₁ H) := by
  subst h; rfl

theorem configSupNorm_castLevel (T : CoveringRGTTower) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (H₁ H₂ : SpinConfig (T.VAt n₁) → ℝ) :
    configSupNorm (T.castLevel h H₁ - T.castLevel h H₂) = configSupNorm (H₁ - H₂) := by
  subst h; rfl

/-- Iterated `k`-step finite-volume RGT `R_{m+1} ∘ R_{m+2} ∘ ⋯ ∘ R_{m+k}` mapping
`SpinConfig (VAt (m + k)) → ℝ` to `SpinConfig (VAt m) → ℝ` (`Section 2.1`, eq. 872). -/
noncomputable def iteratedLevelRGT (T : CoveringRGTTower) :
    ∀ (k m : ℕ), (SpinConfig (T.VAt (m + k)) → ℝ) → (SpinConfig (T.VAt m) → ℝ)
  | 0, _, H => H
  | k + 1, m, H =>
    T.levelRGT m (T.iteratedLevelRGT k (m + 1) (T.castLevel (by omega) H))

@[simp]
theorem iteratedLevelRGT_zero (T : CoveringRGTTower) (m : ℕ)
    (H : SpinConfig (T.VAt (m + 0)) → ℝ) :
    T.iteratedLevelRGT 0 m H = H := rfl

theorem iteratedLevelRGT_one (T : CoveringRGTTower) (m : ℕ)
    (H : SpinConfig (T.VAt (m + 1)) → ℝ) :
    T.iteratedLevelRGT 1 m H = T.levelRGT m H := rfl

theorem iteratedLevelRGT_succ_right (T : CoveringRGTTower) (k m : ℕ)
    (H : SpinConfig (T.VAt (m + (k + 1))) → ℝ) :
    T.iteratedLevelRGT (k + 1) m H =
      T.iteratedLevelRGT k m (T.levelRGT (m + k) (T.castLevel (by omega) H)) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    dsimp only [iteratedLevelRGT]
    congr 1
    exact (ih (m + 1) (T.castLevel (by omega) H)).trans (by
      rw [T.castLevel_trans]
      congr 1
      rw [← T.levelRGT_castLevel (by omega), T.castLevel_trans])

/-- `k`-fold non-expansiveness `‖R_{m+1} ⋯ R_{m+k} H₁ - R_{m+1} ⋯ R_{m+k} H₂‖_∞ ≤ ‖H₁ - H₂‖_∞`
(`Section 2.1`, eq. 914), proved by iterating `Lemma 2.3`. -/
theorem configSupNorm_iteratedLevelRGT_sub_le (T : CoveringRGTTower) (k m : ℕ)
    (H₁ H₂ : SpinConfig (T.VAt (m + k)) → ℝ) :
    configSupNorm (T.iteratedLevelRGT k m H₁ - T.iteratedLevelRGT k m H₂) ≤
      configSupNorm (H₁ - H₂) := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih =>
    dsimp only [iteratedLevelRGT]
    refine (lemma_2_3 T.rule (T.block m) _ _).trans ?_
    refine (ih (m + 1) _ _).trans ?_
    exact (T.configSupNorm_castLevel _ H₁ H₂).le

/-- **Theorem 2.11 (`Eq4`)**: for every `H ∈ 𝒱_phys`, `k : ℕ`, and `m : ℕ`,
`(R^k H)_m = lim_{d → ∞} ω_{m+d,m} R_{m+d+1} ⋯ R_{m+k+d} H_{m+k+d}` (writing `n = m + k + d`,
so `n - k = m + d`), establishing compatibility of the inverse-limit RGT `R : 𝒱_phys → 𝒱_phys`
with the semigroup composition of finite-volume RGT kernels (`main.tex`, lines 869–921). -/
theorem theorem_2_11 (T : CoveringRGTTower) (H : T.PhysicalSubspace) (k m : ℕ) :
    Tendsto
      (fun d : ℕ ↦
        T.normProj (Nat.le_add_right m d)
          (T.iteratedLevelRGT k (m + d) (H.1.level (m + d + k))))
      atTop (𝓝 (((T.limitRGT^[k]) H).1.level m)) := by
  induction k generalizing H with
  | zero =>
    have hconst : ∀ d : ℕ,
        T.normProj (Nat.le_add_right m d)
          (T.iteratedLevelRGT 0 (m + d) (H.1.level (m + d + 0))) = H.1.level m := by
      intro d
      rw [iteratedLevelRGT_zero]
      exact H.1.proj_compat (Nat.le_add_right m d)
    simp_rw [hconst, Function.iterate_zero_apply]
    exact tendsto_const_nhds
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hih := ih (T.limitRGT H)
    obtain ⟨C, hC, α, hα0, hα1, hH⟩ := H.2
    let r : ℝ := T.defectRatio α
    have hr0 : 0 ≤ r := T.defectRatio_nonneg α
    have hr1 : r < 1 := T.defectRatio_lt_one hα1
    have hdiff_bound : ∀ d : ℕ,
        ‖T.normProj (Nat.le_add_right m d)
            (T.iteratedLevelRGT (k + 1) (m + d) (H.1.level (m + d + (k + 1)))) -
          T.normProj (Nat.le_add_right m d)
            (T.iteratedLevelRGT k (m + d) ((T.limitRGT H).1.level (m + d + k)))‖ ≤
        (C * ((T.b : ℝ) ^ α) ^ (m + k + 1) * r / (1 - r)) * r ^ d := by
      intro d
      rw [← configSupNorm_eq_norm, ← T.normProj_sub, T.iteratedLevelRGT_succ_right]
      have hsub_idx : m + d - m = d := by omega
      have hproj := T.configSupNorm_normProj_le (Nat.le_add_right m d)
        (T.iteratedLevelRGT k (m + d)
            (T.levelRGT (m + d + k) (T.castLevel (by omega) (H.1.level (m + d + (k + 1))))) -
          T.iteratedLevelRGT k (m + d) ((T.limitRGT H).1.level (m + d + k)))
      rw [hsub_idx] at hproj
      have hcontr := T.configSupNorm_iteratedLevelRGT_sub_le k (m + d)
        (T.levelRGT (m + d + k) (T.castLevel (by omega) (H.1.level (m + d + (k + 1)))))
        ((T.limitRGT H).1.level (m + d + k))
      have hlevel_eq :
          T.levelRGT (m + d + k) (T.castLevel (by omega) (H.1.level (m + d + (k + 1)))) =
          T.rgtApproxSeq H.1 (m + d + k) 0 := by
        rw [T.rgtApproxSeq_zero]
        rfl
      rw [hlevel_eq] at hproj hcontr ⊢
      have htail := T.configSupNorm_limitRGT_sub_rgtApprox_le hC hα0 hα1 hH (m + d + k) 0
      rw [← neg_sub, configSupNorm_neg] at htail
      have hrgt_eq :
          (T.limitRGTOnDomain H.1 (T.theorem_2_5 ⟨C, hC, α, hα0, hα1, hH⟩)).level (m + d + k) =
            (T.limitRGT H).1.level (m + d + k) := rfl
      rw [hrgt_eq] at htail
      calc configSupNorm (T.normProj (Nat.le_add_right m d) _)
          ≤ ((T.b : ℝ) ^ d)⁻¹ * configSupNorm (T.rgtApproxSeq H.1 (m + d + k) 0 -
              (T.limitRGT H).1.level (m + d + k)) :=
            hproj.trans (mul_le_mul_of_nonneg_left hcontr
              (inv_nonneg.mpr (pow_nonneg T.b_cast_pos.le d)))
        _ ≤ ((T.b : ℝ) ^ d)⁻¹ *
              (C * ((T.b : ℝ) ^ α) ^ (m + d + k + 1) * r ^ (0 + 1) / (1 - r)) :=
            mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr (pow_nonneg T.b_cast_pos.le d))
        _ = (C * ((T.b : ℝ) ^ α) ^ (m + k + 1) * r / (1 - r)) * r ^ d := by
            dsimp only [r]
            rw [T.defectRatio_def]
            have hexp : m + d + k + 1 = (m + k + 1) + d := by omega
            rw [hexp, pow_add, pow_one, div_pow, inv_mul_eq_div]
            simp only [div_eq_mul_inv]
            ring
    have hdiff_zero :
        Tendsto
          (fun d : ℕ ↦
            T.normProj (Nat.le_add_right m d)
              (T.iteratedLevelRGT (k + 1) (m + d) (H.1.level (m + d + (k + 1)))) -
            T.normProj (Nat.le_add_right m d)
              (T.iteratedLevelRGT k (m + d) ((T.limitRGT H).1.level (m + d + k))))
          atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun d ↦ norm_nonneg _) hdiff_bound ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
        (C * ((T.b : ℝ) ^ α) ^ (m + k + 1) * r / (1 - r))
    have hsum := hdiff_zero.add hih
    simpa [sub_add_cancel] using hsum

end CoveringRGTTower

end Papers.arxiv_2609_18356
