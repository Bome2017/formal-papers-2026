module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Juan-Pablo Ortega,
   Florian Rossmannek, Bálint Daróczy, "Stability of input-output maps and their minimal
   realizations in state-linear, state-affine, LPV, and linear switched systems",
   arXiv:2607.03849, https://arxiv.org/abs/2607.03849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03849.LPVStability

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.TFAE

/-!
# $\ell_\infty$-Forgetting and Equivalence with LPV-SSA Stability

Formalizes the $\ell_\infty$-forgetting and exponential $\ell_\infty$-forgetting properties of an
LPV input-output response map `H` over a scheduling set `P`, proves their exact equivalence with
`IsIRR_UD` / `IsIRR_UEDWith`, and establishes the four-way `List.TFAE` characterization together
with rate preservation for all minimal `LPVSSA` realizations under finite Hankel rank.

## Main declarations

- `Papers.arxiv_2607_03849.IsLInfForgetting`,
  `Papers.arxiv_2607_03849.IsExpLInfForgettingWith`,
  `Papers.arxiv_2607_03849.IsExpLInfForgetting`: uniform $\ell_\infty$-gain and input forgetting
  definitions.
- `Papers.arxiv_2607_03849.isIRR_UD_of_isLInfForgetting`,
  `Papers.arxiv_2607_03849.isIRR_UEDWith_of_isExpLInfForgettingWith`,
  `Papers.arxiv_2607_03849.isExpLInfForgettingWith_of_isIRR_UEDWith`,
  `Papers.arxiv_2607_03849.isIRR_UEDWith_iff_isExpLInfForgettingWith`: bridges between
  $\ell_\infty$-forgetting and uniform (exponential) decay of impulse response windows.
- `Papers.arxiv_2607_03849.isExpLInfForgettingWith_iff_minimal_isGUESWith`,
  `Papers.arxiv_2607_03849.lpv_forgetting_tfae`,
  `Papers.arxiv_2607_03849.lpv_forgetting_rate_of_isLInfForgetting`: main four-way equivalence
  and minimal-realization rate-preservation theorem.

## Source correspondence

Corresponds to Section 4.2 (`\eqref{eq:l_infty_gain1}`, `\eqref{eq:l_infty_gain2}`, and the main
LPV $\ell_\infty$-forgetting equivalence theorem at `1866-2049`) of `arXiv:2607.03849`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03849

noncomputable section

open scoped Matrix

/-! ### 1. $\ell_\infty$-Forgetting Definitions -/

section LInfDefs

/-- The $\ell_\infty$-forgetting property for a response map `H` over scheduling set `P`: there
exists a decreasing sequence `G : ℕ → ℝ` converging to `0` yielding uniform $\ell_\infty$-gain
(`k = 0`) and `k`-step forgetting (`0 ≤ k ≤ t`) bounds. -/
def IsLInfForgetting {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ) : Prop :=
  ∃ G : ℕ → ℝ, Antitone G ∧ Filter.Tendsto G Filter.atTop (nhds 0) ∧
    (∀ (t : ℕ) (ht : 0 < t) (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ),
      euclidNorm (H (seqPrefix t p v) (seqLast t p v ht)) ≤ G 0 * ‖v‖) ∧
    ∀ (t k : ℕ) (ht : 0 < t), k ≤ t → ∀ (p : Fin t → ↥P) (v₁ v₂ : Fin t → Fin m → ℝ),
      (∀ τ : Fin t, t - k ≤ τ.1 → v₁ τ = v₂ τ) →
      euclidNorm (H (seqPrefix t p v₁) (seqLast t p v₁ ht) -
        H (seqPrefix t p v₂) (seqLast t p v₂ ht)) ≤ G k * ‖v₁ - v₂‖

/-- Unfolded definition of `IsLInfForgetting`. -/
theorem isLInfForgetting_def {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ) :
    IsLInfForgetting P H ↔
      ∃ G : ℕ → ℝ, Antitone G ∧ Filter.Tendsto G Filter.atTop (nhds 0) ∧
        (∀ (t : ℕ) (ht : 0 < t) (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ),
          euclidNorm (H (seqPrefix t p v) (seqLast t p v ht)) ≤ G 0 * ‖v‖) ∧
        ∀ (t k : ℕ) (ht : 0 < t), k ≤ t → ∀ (p : Fin t → ↥P) (v₁ v₂ : Fin t → Fin m → ℝ),
          (∀ τ : Fin t, t - k ≤ τ.1 → v₁ τ = v₂ τ) →
          euclidNorm (H (seqPrefix t p v₁) (seqLast t p v₁ ht) -
            H (seqPrefix t p v₂) (seqLast t p v₂ ht)) ≤ G k * ‖v₁ - v₂‖ := Iff.rfl

/-- Exponential $\ell_\infty$-forgetting with decay rate `β ∈ (0, 1)` for a response map `H`
over scheduling set `P`. -/
def IsExpLInfForgettingWith {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ) (β : ℝ) : Prop :=
  0 < β ∧ β < 1 ∧ ∃ G : ℕ → ℝ, Antitone G ∧ Filter.Tendsto G Filter.atTop (nhds 0) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, G k < K * β ^ k) ∧
    (∀ (t : ℕ) (ht : 0 < t) (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ),
      euclidNorm (H (seqPrefix t p v) (seqLast t p v ht)) ≤ G 0 * ‖v‖) ∧
    ∀ (t k : ℕ) (ht : 0 < t), k ≤ t → ∀ (p : Fin t → ↥P) (v₁ v₂ : Fin t → Fin m → ℝ),
      (∀ τ : Fin t, t - k ≤ τ.1 → v₁ τ = v₂ τ) →
      euclidNorm (H (seqPrefix t p v₁) (seqLast t p v₁ ht) -
        H (seqPrefix t p v₂) (seqLast t p v₂ ht)) ≤ G k * ‖v₁ - v₂‖

/-- Unfolded definition of `IsExpLInfForgettingWith`. -/
theorem isExpLInfForgettingWith_def {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ) (β : ℝ) :
    IsExpLInfForgettingWith P H β ↔
      0 < β ∧ β < 1 ∧ ∃ G : ℕ → ℝ, Antitone G ∧ Filter.Tendsto G Filter.atTop (nhds 0) ∧
        (∃ K : ℝ, 0 < K ∧ ∀ k : ℕ, G k < K * β ^ k) ∧
        (∀ (t : ℕ) (ht : 0 < t) (p : Fin t → ↥P) (v : Fin t → Fin m → ℝ),
          euclidNorm (H (seqPrefix t p v) (seqLast t p v ht)) ≤ G 0 * ‖v‖) ∧
        ∀ (t k : ℕ) (ht : 0 < t), k ≤ t → ∀ (p : Fin t → ↥P) (v₁ v₂ : Fin t → Fin m → ℝ),
          (∀ τ : Fin t, t - k ≤ τ.1 → v₁ τ = v₂ τ) →
          euclidNorm (H (seqPrefix t p v₁) (seqLast t p v₁ ht) -
            H (seqPrefix t p v₂) (seqLast t p v₂ ht)) ≤ G k * ‖v₁ - v₂‖ := Iff.rfl

/-- Exponential $\ell_\infty$-forgetting for some decay rate `β ∈ (0, 1)`. -/
def IsExpLInfForgetting {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ) : Prop :=
  ∃ β : ℝ, IsExpLInfForgettingWith P H β

/-- Unfolded definition of `IsExpLInfForgetting`. -/
theorem isExpLInfForgetting_def {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ) :
    IsExpLInfForgetting P H ↔ ∃ β : ℝ, IsExpLInfForgettingWith P H β := Iff.rfl

/-- `IsExpLInfForgettingWith` implies `IsLInfForgetting`. -/
theorem IsExpLInfForgettingWith.isLInfForgetting {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    {H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ} {β : ℝ}
    (h : IsExpLInfForgettingWith P H β) : IsLInfForgetting P H := by
  rw [isExpLInfForgettingWith_def] at h
  rw [isLInfForgetting_def]
  obtain ⟨_, _, G, hG_anti, hG_tend, _, h0, hk⟩ := h
  exact ⟨G, hG_anti, hG_tend, h0, hk⟩

/-- `IsExpLInfForgetting` implies `IsLInfForgetting`. -/
theorem IsExpLInfForgetting.isLInfForgetting {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    {H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ}
    (h : IsExpLInfForgetting P H) : IsLInfForgetting P H :=
  let ⟨_, hβ⟩ := h
  hβ.isLInfForgetting

end LInfDefs

/-! ### 2. Bridges Between $\ell_\infty$-Forgetting and `IRR-UD` / `IRR-UED` -/

section Bridges

private lemma nonneg_of_antitone_tendsto_zero {G : ℕ → ℝ} (hanti : Antitone G)
    (htend : Filter.Tendsto G Filter.atTop (nhds 0)) (k : ℕ) : 0 ≤ G k :=
  le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨k, fun _ hn ↦ hanti hn⟩)

private lemma l2Norm_le_of_mulVec_bound {ny m : ℕ} (A : Matrix (Fin ny) (Fin m) ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hbd : ∀ u : Fin m → ℝ, euclidNorm (A *ᵥ u) ≤ B * euclidNorm u) :
    l2Norm A ≤ B := by
  let T := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin ny) (n := Fin m)).trans
    LinearMap.toContinuousLinearMap A
  change ‖T‖ ≤ B
  refine ContinuousLinearMap.opNorm_le_bound T hB fun x ↦ ?_
  have hvec : (T x).ofLp = A *ᵥ x.ofLp := by
    simp [T, Matrix.toLpLin_apply]
  calc ‖T x‖ = euclidNorm (T x).ofLp := rfl
    _ = euclidNorm (A *ᵥ x.ofLp) := by rw [hvec]
    _ ≤ B * euclidNorm x.ofLp := hbd x.ofLp
    _ = B * ‖x‖ := by rw [euclidNorm_def]

private lemma irr_impulseWindow_mulVec_le_of_forgetting {np m ny : ℕ} {P : Set (Fin np → ℝ)}
    {H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ}
    {S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ} (hIRR : IsIRRWith P H S_sub)
    {G : ℕ → ℝ} (hG_nonneg : ∀ k, 0 ≤ G k)
    (hfor : ∀ (t k : ℕ) (ht : 0 < t), k ≤ t → ∀ (p : Fin t → ↥P) (v₁ v₂ : Fin t → Fin m → ℝ),
      (∀ τ : Fin t, t - k ≤ τ.1 → v₁ τ = v₂ τ) →
      euclidNorm (H (seqPrefix t p v₁) (seqLast t p v₁ ht) -
        H (seqPrefix t p v₂) (seqLast t p v₂ ht)) ≤ G k * ‖v₁ - v₂‖)
    (k : ℕ) (p : Fin (k + 2) → ↥P) :
    l2Norm (impulseWindow S_sub (k + 1) (fun i ↦ (p i).1)) ≤ G (k + 1) := by
  rw [isIRRWith_def] at hIRR
  refine l2Norm_le_of_mulVec_bound _ (hG_nonneg (k + 1)) fun u ↦ ?_
  let v₁ : Fin (k + 2) → Fin m → ℝ := fun i ↦ if i.1 = 0 then u else 0
  let v₂ : Fin (k + 2) → Fin m → ℝ := 0
  have hagree : ∀ τ : Fin (k + 2), (k + 2) - (k + 1) ≤ τ.1 → v₁ τ = v₂ τ := fun τ hτ ↦ by
    have hne : τ.1 ≠ 0 := by omega
    dsimp only [v₁, v₂]
    split_ifs with h0
    · exact absurd h0 hne
    · rfl
  have hdiff : H (seqPrefix (k + 2) p v₁) (seqLast (k + 2) p v₁ (by omega)) -
      H (seqPrefix (k + 2) p v₂) (seqLast (k + 2) p v₂ (by omega)) =
      impulseWindow S_sub (k + 1) (fun i ↦ (p i).1) *ᵥ u := by
    rw [hIRR (k + 2) (by omega) p v₁, hIRR (k + 2) (by omega) p v₂]
    have hv2 : (∑ τ : Fin (k + 2 - 1), impulseWindow S_sub (k + 2 - 1 - τ.1)
        (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1) *ᵥ v₂ ⟨τ.1, by omega⟩) = 0 := by
      simp [v₂]
    rw [hv2, sub_zero]
    rw [Finset.sum_eq_single ⟨0, by omega⟩
      (fun τ _ hne ↦ by
        have hpos : τ.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        dsimp only [v₁]
        split_ifs with h0
        · exact absurd h0 hpos
        · simp)
      (by simp)]
    have hwin : impulseWindow S_sub (k + 2 - 1 - (⟨0, by omega⟩ : Fin (k + 2 - 1)).1)
        (fun i ↦ (p ⟨(⟨0, by omega⟩ : Fin (k + 2 - 1)).1 + i.1, by omega⟩).1) =
        impulseWindow S_sub (k + 1) (fun i ↦ (p i).1) :=
      impulseWindow_congr S_sub (by change k + 2 - 1 - 0 = k + 1; omega)
        (fun i ↦ by congr 1; simp)
    rw [hwin]
    simp [v₁]
  have hnorm : ‖v₁ - v₂‖ ≤ euclidNorm u := by
    rw [show v₁ - v₂ = v₁ from sub_zero v₁]
    refine (pi_norm_le_iff_of_nonneg (euclidNorm_nonneg u)).mpr fun i ↦ ?_
    dsimp only [v₁]
    split_ifs
    · exact norm_le_euclidNorm u
    · simp [euclidNorm_nonneg u]
  rw [← hdiff]
  exact (hfor (k + 2) (k + 1) (by omega) (by omega) p v₁ v₂ hagree).trans
    (mul_le_mul_of_nonneg_left hnorm (hG_nonneg (k + 1)))

/-- The $\ell_\infty$-forgetting property implies `IsIRR_UD`. -/
theorem isIRR_UD_of_isLInfForgetting {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (hIRR : IsIRRWith P H S_sub) (hfor : IsLInfForgetting P H) :
    IsIRR_UD P S_sub := by
  rw [isLInfForgetting_def] at hfor
  obtain ⟨G, hG_anti, hG_tend, _, hfor_k⟩ := hfor
  have hG_nn : ∀ k, 0 ≤ G k := nonneg_of_antitone_tendsto_zero hG_anti hG_tend
  have hle : ∀ (k : ℕ) (p : Fin (k + 2) → ↥P),
      l2Norm (impulseWindow S_sub (k + 1) (fun i ↦ (p i).1)) ≤ G (k + 1) :=
    irr_impulseWindow_mulVec_le_of_forgetting hIRR hG_nn hfor_k
  rw [isIRR_UD_def]
  refine ⟨⟨G 0, hG_nn 0, fun k p ↦ (hle k p).trans (hG_anti (Nat.zero_le (k + 1)))⟩,
    fun ε hε ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hG_tend
  obtain ⟨T, hT⟩ := hG_tend ε hε
  refine ⟨T, fun k hk p ↦ ?_⟩
  have h1 := hT (k + 1) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG_nn (k + 1))] at h1
  exact (hle k p).trans h1.le

/-- Exponential $\ell_\infty$-forgetting with rate `β` implies `IsIRR_UEDWith P S_sub β`. -/
theorem isIRR_UEDWith_of_isExpLInfForgettingWith {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (hIRR : IsIRRWith P H S_sub) {β : ℝ} (hfor : IsExpLInfForgettingWith P H β) :
    IsIRR_UEDWith P S_sub β := by
  rw [isExpLInfForgettingWith_def] at hfor
  obtain ⟨hβ0, hβ1, G, hG_anti, hG_tend, ⟨K, hK, hGK⟩, _, hfor_k⟩ := hfor
  have hG_nn : ∀ k, 0 ≤ G k := nonneg_of_antitone_tendsto_zero hG_anti hG_tend
  rw [isIRR_UEDWith_def]
  refine ⟨hβ0, hβ1, K, hK, fun k p ↦ ?_⟩
  exact (irr_impulseWindow_mulVec_le_of_forgetting hIRR hG_nn hfor_k k p).trans (hGK (k + 1)).le

private lemma sum_range_pow_le_inv_one_sub {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, β ^ i ≤ 1 / (1 - β) := by
  rw [geom_sum_eq hβ1.ne n]
  have hden : 0 < 1 - β := sub_pos.mpr hβ1
  have heq : (β ^ n - 1) / (β - 1) = (1 - β ^ n) / (1 - β) := by
    rw [← neg_div_neg_eq]
    ring_nf
  rw [heq]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hβ0 n)) hden.le

private lemma sum_window_pow_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    ∑ τ : Fin (min t (t + k - 1)), β ^ (t + k - 1 - τ.1) ≤ (1 / (1 - β)) * β ^ k := by
  have hden : 0 < 1 - β := sub_pos.mpr hβ1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, mul_one]
    have hmin : min t (t + 0 - 1) = t - 1 := by omega
    have heq : ∑ τ : Fin (min t (t + 0 - 1)), β ^ (t + 0 - 1 - τ.1) =
        ∑ τ : Fin (t - 1), β ^ (t - 1 - τ.1) :=
      Fintype.sum_equiv (finCongr hmin) _ _ fun τ ↦ by simp
    rw [heq]
    have hrev : ∑ τ : Fin (t - 1), β ^ (t - 1 - τ.1) = ∑ τ : Fin (t - 1), β ^ (τ.1 + 1) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun τ ↦ ?_
      have hlt : τ.1 < t - 1 := τ.isLt
      simp only [Fin.revPerm_apply, Fin.val_rev]
      congr 1
      omega
    rw [hrev]
    calc ∑ τ : Fin (t - 1), β ^ (τ.1 + 1)
        ≤ ∑ τ : Fin (t - 1), β ^ τ.1 :=
          Finset.sum_le_sum fun τ _ ↦ by
            rw [pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg hβ0.le _) hβ1.le
      _ = ∑ i ∈ Finset.range (t - 1), β ^ i := Fin.sum_univ_eq_sum_range (fun i ↦ β ^ i) _
      _ ≤ 1 / (1 - β) := sum_range_pow_le_inv_one_sub hβ0.le hβ1 _
  · have hmin : min t (t + k - 1) = t := by omega
    have heq : ∑ τ : Fin (min t (t + k - 1)), β ^ (t + k - 1 - τ.1) =
        ∑ τ : Fin t, β ^ (t + k - 1 - τ.1) :=
      Fintype.sum_equiv (finCongr hmin) _ _ fun τ ↦ by simp
    rw [heq]
    have hrev : ∑ τ : Fin t, β ^ (t + k - 1 - τ.1) = ∑ τ : Fin t, β ^ (k + τ.1) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun τ ↦ ?_
      have hlt : τ.1 < t := τ.isLt
      simp only [Fin.revPerm_apply, Fin.val_rev]
      congr 1
      omega
    rw [hrev]
    calc ∑ τ : Fin t, β ^ (k + τ.1)
        = ∑ τ : Fin t, β ^ k * β ^ τ.1 :=
          Finset.sum_congr rfl fun τ _ ↦ pow_add β k τ.1
      _ = β ^ k * ∑ τ : Fin t, β ^ τ.1 := (Finset.mul_sum _ _ _).symm
      _ = β ^ k * ∑ i ∈ Finset.range t, β ^ i := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ β ^ i) t]
      _ ≤ β ^ k * (1 / (1 - β)) :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub hβ0.le hβ1 t)
            (pow_nonneg hβ0.le k)
      _ = (1 / (1 - β)) * β ^ k := mul_comm _ _

/-- `IsIRR_UEDWith P S_sub β` implies `IsExpLInfForgettingWith P H β`. -/
theorem isExpLInfForgettingWith_of_isIRR_UEDWith {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (hIRR : IsIRRWith P H S_sub) {β : ℝ} (hued : IsIRR_UEDWith P S_sub β) :
    IsExpLInfForgettingWith P H β := by
  rw [isIRR_UEDWith_def] at hued
  obtain ⟨hβ0, hβ1, Ced, hCed, hbd⟩ := hued
  rw [isIRRWith_def] at hIRR
  let S_set (k : ℕ) : Set ℝ :=
    { r : ℝ | ∃ (t : ℕ) (_ : 1 ≤ t) (p : Fin (t + k) → ↥P),
      r = ∑ τ : Fin (min t (t + k - 1)),
        l2Norm (impulseWindow S_sub (t + k - 1 - τ.1)
          (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1)) }
  let G (k : ℕ) : ℝ := Real.sqrt (m : ℝ) * sSup (S_set k)
  have hden : 0 < 1 - β := sub_pos.mpr hβ1
  have hS_bd : ∀ (k : ℕ) {r : ℝ}, r ∈ S_set k → r ≤ (Ced / (1 - β)) * β ^ k := by
    intro k r ⟨t, ht, p, hr⟩
    rw [hr]
    have hterm : ∀ τ : Fin (min t (t + k - 1)),
        l2Norm (impulseWindow S_sub (t + k - 1 - τ.1)
          (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1)) ≤ Ced * β ^ (t + k - 1 - τ.1) := by
      intro τ
      have hτ : τ.1 < min t (t + k - 1) := τ.isLt
      have hpos : 1 ≤ t + k - 1 - τ.1 := by omega
      let j : ℕ := t + k - 2 - τ.1
      let q : Fin (j + 2) → ↥P := fun i ↦ p ⟨τ.1 + i.1, by omega⟩
      have hcongr : impulseWindow S_sub (t + k - 1 - τ.1)
          (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1) =
          impulseWindow S_sub (j + 1) (fun i ↦ (q i).1) :=
        impulseWindow_congr S_sub (by dsimp only [j]; omega) (fun _ ↦ rfl)
      have hj : j + 1 = t + k - 1 - τ.1 := by dsimp only [j]; omega
      rw [hcongr]
      exact (hbd j q).trans_eq (by rw [hj])
    calc ∑ τ : Fin (min t (t + k - 1)),
          l2Norm (impulseWindow S_sub (t + k - 1 - τ.1)
            (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1))
        ≤ ∑ τ : Fin (min t (t + k - 1)), Ced * β ^ (t + k - 1 - τ.1) :=
          Finset.sum_le_sum fun τ _ ↦ hterm τ
      _ = Ced * ∑ τ : Fin (min t (t + k - 1)), β ^ (t + k - 1 - τ.1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Ced * ((1 / (1 - β)) * β ^ k) :=
          mul_le_mul_of_nonneg_left (sum_window_pow_le hβ0 hβ1 ht k) hCed.le
      _ = (Ced / (1 - β)) * β ^ k := by ring
  have hS_bdd : ∀ k : ℕ, BddAbove (S_set k) := fun k ↦
    ⟨(Ced / (1 - β)) * β ^ k, fun _ hr ↦ hS_bd k hr⟩
  have hsSup_nonneg : ∀ k : ℕ, 0 ≤ sSup (S_set k) := fun k ↦ by
    by_cases hne : (S_set k).Nonempty
    · obtain ⟨r, hr⟩ := hne
      obtain ⟨t, ht, p, rfl⟩ := hr
      have hr0 : 0 ≤ ∑ τ : Fin (min t (t + k - 1)),
          l2Norm (impulseWindow S_sub (t + k - 1 - τ.1)
            (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1)) :=
        Finset.sum_nonneg fun _ _ ↦ l2Norm_nonneg _
      exact hr0.trans (le_csSup (hS_bdd k) ⟨t, ht, p, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  have hG_nonneg : ∀ k : ℕ, 0 ≤ G k := fun k ↦
    mul_nonneg (Real.sqrt_nonneg _) (hsSup_nonneg k)
  have hG_anti : Antitone G := antitone_nat_of_succ_le fun k ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    by_cases hne : (S_set (k + 1)).Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨t, ht, p, rfl⟩
      let p' : Fin ((t + 1) + k) → ↥P := fun i ↦ p ⟨i.1, by omega⟩
      let r' : ℝ := ∑ τ : Fin (min (t + 1) ((t + 1) + k - 1)),
        l2Norm (impulseWindow S_sub ((t + 1) + k - 1 - τ.1)
          (fun i ↦ (p' ⟨τ.1 + i.1, by omega⟩).1))
      have hr'_mem : r' ∈ S_set k := ⟨t + 1, by omega, p', rfl⟩
      have hlen : min t (t + (k + 1) - 1) ≤ min (t + 1) ((t + 1) + k - 1) := by omega
      have hsum_le : ∑ τ : Fin (min t (t + (k + 1) - 1)),
            l2Norm (impulseWindow S_sub (t + (k + 1) - 1 - τ.1)
              (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1)) ≤ r' := by
        let g : Fin (min (t + 1) ((t + 1) + k - 1)) → ℝ := fun τ ↦
          l2Norm (impulseWindow S_sub ((t + 1) + k - 1 - τ.1)
            (fun i ↦ (p' ⟨τ.1 + i.1, by omega⟩).1))
        have hterm_eq : ∀ τ : Fin (min t (t + (k + 1) - 1)),
            l2Norm (impulseWindow S_sub (t + (k + 1) - 1 - τ.1)
              (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1)) = g (Fin.castLE hlen τ) := by
          intro τ
          dsimp only [g]
          congr 1
          exact impulseWindow_congr S_sub (by simp)
            (fun i ↦ by simp [p'])
        calc ∑ τ : Fin (min t (t + (k + 1) - 1)),
              l2Norm (impulseWindow S_sub (t + (k + 1) - 1 - τ.1)
                (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1))
            = ∑ τ : Fin (min t (t + (k + 1) - 1)), g (Fin.castLE hlen τ) :=
              Finset.sum_congr rfl fun τ _ ↦ hterm_eq τ
          _ = ∑ τ ∈ Finset.univ.map (Fin.castLEEmb hlen), g τ := by
              rw [Finset.sum_map]; rfl
          _ ≤ ∑ τ : Fin (min (t + 1) ((t + 1) + k - 1)), g τ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ ↦ l2Norm_nonneg _
      exact hsum_le.trans (le_csSup (hS_bdd k) hr'_mem)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact hsSup_nonneg k
  have hG_le : ∀ k : ℕ, G k ≤ Real.sqrt (m : ℝ) * (Ced / (1 - β)) * β ^ k := fun k ↦ by
    have hs : sSup (S_set k) ≤ (Ced / (1 - β)) * β ^ k := by
      by_cases hne : (S_set k).Nonempty
      · exact csSup_le hne fun _ hr ↦ hS_bd k hr
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
        exact mul_nonneg (div_nonneg hCed.le hden.le) (pow_nonneg hβ0.le k)
    calc G k = Real.sqrt (m : ℝ) * sSup (S_set k) := rfl
      _ ≤ Real.sqrt (m : ℝ) * ((Ced / (1 - β)) * β ^ k) :=
          mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
      _ = Real.sqrt (m : ℝ) * (Ced / (1 - β)) * β ^ k := by ring
  have hG_tend : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have htend0 : Filter.Tendsto
        (fun k : ℕ ↦ (Real.sqrt (m : ℝ) * (Ced / (1 - β))) * β ^ k)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul
        (Real.sqrt (m : ℝ) * (Ced / (1 - β)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0 hG_nonneg hG_le
  let K : ℝ := Real.sqrt (m : ℝ) * (Ced / (β * (1 - β))) + 1
  have hK_pos : 0 < K := by positivity
  have hG_strict : ∀ k : ℕ, G k < K * β ^ k := fun k ↦ by
    have hcoeff : Ced / (1 - β) ≤ Ced / (β * (1 - β)) :=
      div_le_div_of_nonneg_left hCed.le (mul_pos hβ0 hden) (mul_le_of_le_one_left hden.le hβ1.le)
    have hle_K : Real.sqrt (m : ℝ) * (Ced / (1 - β)) ≤
        Real.sqrt (m : ℝ) * (Ced / (β * (1 - β))) :=
      mul_le_mul_of_nonneg_left hcoeff (Real.sqrt_nonneg _)
    calc G k ≤ Real.sqrt (m : ℝ) * (Ced / (1 - β)) * β ^ k := hG_le k
      _ ≤ Real.sqrt (m : ℝ) * (Ced / (β * (1 - β))) * β ^ k :=
          mul_le_mul_of_nonneg_right hle_K (pow_nonneg hβ0.le k)
      _ < K * β ^ k :=
          mul_lt_mul_of_pos_right (by dsimp [K]; linarith) (pow_pos hβ0 k)
  rw [isExpLInfForgettingWith_def]
  refine ⟨hβ0, hβ1, G, hG_anti, hG_tend, ⟨K, hK_pos, hG_strict⟩, ?_, ?_⟩
  · intro t ht p v
    rw [hIRR t ht p v]
    let e := finCongr (by omega : min t (t + 0 - 1) = t - 1)
    let p0 : Fin (t + 0) → ↥P := fun i ↦ p ⟨i.1, by omega⟩
    let r0 : ℝ := ∑ τ : Fin (min t (t + 0 - 1)),
      l2Norm (impulseWindow S_sub (t + 0 - 1 - τ.1)
        (fun i ↦ (p0 ⟨τ.1 + i.1, by omega⟩).1))
    have hr0_mem : r0 ∈ S_set 0 := ⟨t, ht, p0, rfl⟩
    have hr0_eq : (∑ τ : Fin (t - 1), l2Norm (impulseWindow S_sub (t - 1 - τ.1)
        (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1))) = r0 := by
      dsimp only [r0]
      exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    calc euclidNorm (∑ τ : Fin (t - 1), impulseWindow S_sub (t - 1 - τ.1)
            (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1) *ᵥ v ⟨τ.1, by omega⟩)
        ≤ ∑ τ : Fin (t - 1), euclidNorm (impulseWindow S_sub (t - 1 - τ.1)
            (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1) *ᵥ v ⟨τ.1, by omega⟩) :=
          euclidNorm_sum_le _ _
      _ ≤ ∑ τ : Fin (t - 1), l2Norm (impulseWindow S_sub (t - 1 - τ.1)
            (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1)) * (Real.sqrt (m : ℝ) * ‖v‖) := by
          refine Finset.sum_le_sum fun τ _ ↦ (l2Norm_mulVec _ _).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (l2Norm_nonneg _)
          exact (euclidNorm_le_sqrt_card_mul_norm _).trans
            (mul_le_mul_of_nonneg_left (norm_le_pi_norm v ⟨τ.1, by omega⟩) (Real.sqrt_nonneg _))
      _ = Real.sqrt (m : ℝ) * r0 * ‖v‖ := by
          rw [← Finset.sum_mul, hr0_eq]; ring
      _ ≤ Real.sqrt (m : ℝ) * sSup (S_set 0) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_csSup (hS_bdd 0) hr0_mem) (Real.sqrt_nonneg _))
            (norm_nonneg v)
      _ = G 0 * ‖v‖ := rfl
  · intro t k ht hk p v₁ v₂ hagree
    rw [hIRR t ht p v₁, hIRR t ht p v₂, ← Finset.sum_sub_distrib]
    simp_rw [← Matrix.mulVec_sub]
    by_cases hkt : k = t
    · have hzero : (∑ τ : Fin (t - 1), impulseWindow S_sub (t - 1 - τ.1)
          (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1) *ᵥ
            (v₁ ⟨τ.1, by omega⟩ - v₂ ⟨τ.1, by omega⟩)) = 0 := by
        refine Finset.sum_eq_zero fun τ _ ↦ ?_
        have hτ : v₁ ⟨τ.1, by omega⟩ = v₂ ⟨τ.1, by omega⟩ :=
          hagree ⟨τ.1, by omega⟩ (by dsimp; omega)
        simp [hτ]
      rw [hzero, euclidNorm_zero]
      exact mul_nonneg (hG_nonneg k) (norm_nonneg _)
    · have hlt : k < t := Nat.lt_of_le_of_ne hk hkt
      let t' : ℕ := t - k
      have ht' : 1 ≤ t' := by omega
      have hlen : min t' (t' + k - 1) ≤ t - 1 := by dsimp [t']; omega
      let p' : Fin (t' + k) → ↥P := fun i ↦ p ⟨i.1, by omega⟩
      let r' : ℝ := ∑ τ : Fin (min t' (t' + k - 1)),
        l2Norm (impulseWindow S_sub (t' + k - 1 - τ.1)
          (fun i ↦ (p' ⟨τ.1 + i.1, by omega⟩).1))
      have hr'_mem : r' ∈ S_set k := ⟨t', ht', p', rfl⟩
      let term : Fin (t - 1) → Fin ny → ℝ := fun τ ↦
        impulseWindow S_sub (t - 1 - τ.1) (fun i ↦ (p ⟨τ.1 + i.1, by omega⟩).1) *ᵥ
          (v₁ ⟨τ.1, by omega⟩ - v₂ ⟨τ.1, by omega⟩)
      have hsum_eq : (∑ τ : Fin (t - 1), term τ) =
          ∑ τ : Fin (min t' (t' + k - 1)), term (Fin.castLE hlen τ) := by
        symm
        calc ∑ τ : Fin (min t' (t' + k - 1)), term (Fin.castLE hlen τ)
            = ∑ τ ∈ Finset.univ.map (Fin.castLEEmb hlen), term τ := by
              rw [Finset.sum_map]; rfl
          _ = ∑ τ : Fin (t - 1), term τ := by
              refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hnotin ↦ ?_
              have hge : min t' (t' + k - 1) ≤ τ.1 := by
                by_contra hlt_min
                push Not at hlt_min
                exact hnotin (Finset.mem_map.mpr ⟨⟨τ.1, hlt_min⟩, Finset.mem_univ _, rfl⟩)
              have hagree_τ : v₁ ⟨τ.1, by omega⟩ = v₂ ⟨τ.1, by omega⟩ :=
                hagree ⟨τ.1, by omega⟩ (by dsimp [t'] at hge; have := τ.isLt; dsimp; omega)
              simp [term, hagree_τ]
      have hsum_r' : (∑ τ : Fin (min t' (t' + k - 1)),
          l2Norm (impulseWindow S_sub (t - 1 - (Fin.castLE hlen τ).1)
            (fun i ↦ (p ⟨(Fin.castLE hlen τ).1 + i.1, by omega⟩).1))) = r' := by
        dsimp only [r']
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        congr 1
        exact impulseWindow_congr S_sub (by simp only [Fin.val_castLE]; dsimp only [t']; omega)
          (fun i ↦ by simp [p'])
      calc euclidNorm (∑ τ : Fin (t - 1), term τ)
          = euclidNorm (∑ τ : Fin (min t' (t' + k - 1)), term (Fin.castLE hlen τ)) := by
            rw [hsum_eq]
        _ ≤ ∑ τ : Fin (min t' (t' + k - 1)), euclidNorm (term (Fin.castLE hlen τ)) :=
            euclidNorm_sum_le _ _
        _ ≤ ∑ τ : Fin (min t' (t' + k - 1)),
              l2Norm (impulseWindow S_sub (t - 1 - (Fin.castLE hlen τ).1)
                (fun i ↦ (p ⟨(Fin.castLE hlen τ).1 + i.1, by omega⟩).1)) *
                (Real.sqrt (m : ℝ) * ‖v₁ - v₂‖) := by
            refine Finset.sum_le_sum fun τ _ ↦ (l2Norm_mulVec _ _).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (l2Norm_nonneg _)
            exact (euclidNorm_le_sqrt_card_mul_norm _).trans (mul_le_mul_of_nonneg_left
              (norm_le_pi_norm (v₁ - v₂) ⟨(Fin.castLE hlen τ).1, by omega⟩)
              (Real.sqrt_nonneg _))
        _ = Real.sqrt (m : ℝ) * r' * ‖v₁ - v₂‖ := by
            rw [← Finset.sum_mul, hsum_r']; ring
        _ ≤ Real.sqrt (m : ℝ) * sSup (S_set k) * ‖v₁ - v₂‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_csSup (hS_bdd k) hr'_mem) (Real.sqrt_nonneg _))
              (norm_nonneg (v₁ - v₂))
        _ = G k * ‖v₁ - v₂‖ := rfl

/-- `IsIRR_UEDWith P S_sub β` is equivalent to `IsExpLInfForgettingWith P H β`. -/
theorem isIRR_UEDWith_iff_isExpLInfForgettingWith {np m ny : ℕ} (P : Set (Fin np → ℝ))
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ)
    (hIRR : IsIRRWith P H S_sub) (β : ℝ) :
    IsIRR_UEDWith P S_sub β ↔ IsExpLInfForgettingWith P H β :=
  ⟨isExpLInfForgettingWith_of_isIRR_UEDWith P H S_sub hIRR,
   isIRR_UEDWith_of_isExpLInfForgettingWith P H S_sub hIRR⟩

end Bridges

/-! ### 3. Main Four-Way Equivalence (`List.TFAE`) and Rate Preservation -/

section MainTFAE

/-- Under finite Hankel rank and admissibility of `P`, exponential $\ell_\infty$-forgetting with
rate `β` is equivalent to every minimal `LPVSSA` realization being GUES with rate `β`. -/
theorem isExpLInfForgettingWith_iff_minimal_isGUESWith {np m ny : ℕ} [NeZero np]
    {P : Set (Fin np → ℝ)} (hP : IsAdmissibleScheduling P)
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) (hIRR : IsIRRWith P H S_sub)
    (hfin : Module.Finite ℝ (hankelSpace (lpvAssocΨ S_sub))) (β : ℝ) :
    IsExpLInfForgettingWith P H β ↔
      ∀ {n : ℕ} (S : LPVSSA np m n ny), S.IsMinimal P H → S.IsGUESWith P β :=
  (isIRR_UEDWith_iff_isExpLInfForgettingWith P H S_sub hIRR β).symm.trans
    (isIRR_UEDWith_iff_minimal_isGUESWith hP H S_sub hIRR hfin β)

/-- Main LPV forgetting equivalence theorem: when `H` admits an IRR `S_sub` with finite Hankel
rank over an admissible scheduling set `P`, the four conditions `IsLInfForgetting P H`,
`IsExpLInfForgetting P H`, `IsIRR_UED P S_sub`, and existence of a GUES `LPVSSA` realization of
`H` over `P` are equivalent. -/
theorem lpv_forgetting_tfae {np m ny : ℕ} [NeZero np]
    {P : Set (Fin np → ℝ)} (hP : IsAdmissibleScheduling P)
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) (hIRR : IsIRRWith P H S_sub)
    (hfin : Module.Finite ℝ (hankelSpace (lpvAssocΨ S_sub))) :
    List.TFAE
      [IsLInfForgetting P H,
       IsExpLInfForgetting P H,
       IsIRR_UED P S_sub,
       ∃ (n : ℕ) (S : LPVSSA np m n ny), S.Realizes P H ∧ S.IsGUES P] := by
  tfae_have 1 → 3 := fun h ↦
    isIRR_UED_of_finite_hankel_isIRR_UD hP S_sub hfin
      (isIRR_UD_of_isLInfForgetting P H S_sub hIRR h)
  tfae_have 3 → 2 := by
    rw [isIRR_UED_def, isExpLInfForgetting_def]
    rintro ⟨β, hβ⟩
    exact ⟨β, isExpLInfForgettingWith_of_isIRR_UEDWith P H S_sub hIRR hβ⟩
  tfae_have 2 → 1 := IsExpLInfForgetting.isLInfForgetting
  tfae_have 3 → 4 := fun h ↦
    (exists_gues_lpv_iff hP H S_sub hIRR).mpr ⟨h.isIRR_UD, hfin⟩
  tfae_have 4 → 3 := fun h ↦
    isIRR_UED_of_finite_hankel_isIRR_UD hP S_sub hfin
      ((exists_gues_lpv_iff hP H S_sub hIRR).mp h).1
  tfae_finish

/-- Rate preservation for $\ell_\infty$-forgetting: under finite Hankel rank, if `H` is
$\ell_\infty$-forgetting then `H` is exponentially $\ell_\infty$-forgetting with some rate `β`
and every minimal `LPVSSA` realization of `H` is GUES with the same rate `β`. -/
theorem lpv_forgetting_rate_of_isLInfForgetting {np m ny : ℕ} [NeZero np]
    {P : Set (Fin np → ℝ)} (hP : IsAdmissibleScheduling P)
    (H : List (↥P × (Fin m → ℝ)) → (↥P × (Fin m → ℝ)) → Fin ny → ℝ)
    (S_sub : List (Fin np) → Matrix (Fin ny) (Fin m) ℝ) (hIRR : IsIRRWith P H S_sub)
    (hfin : Module.Finite ℝ (hankelSpace (lpvAssocΨ S_sub)))
    (hfor : IsLInfForgetting P H) :
    ∃ β : ℝ, IsExpLInfForgettingWith P H β ∧
      ∀ {n : ℕ} (S : LPVSSA np m n ny), S.IsMinimal P H → S.IsGUESWith P β := by
  obtain ⟨β, hued⟩ := (isIRR_UED_def P S_sub).mp
    (((lpv_forgetting_tfae hP H S_sub hIRR hfin).out 1 3).mp hfor)
  exact ⟨β, isExpLInfForgettingWith_of_isIRR_UEDWith P H S_sub hIRR hued,
    fun S hmin ↦ minimal_lpv_isGUESWith_of_isIRR_UEDWith hP H S_sub hIRR hued S hmin⟩

end MainTFAE

end

end Papers.arxiv_2607_03849
