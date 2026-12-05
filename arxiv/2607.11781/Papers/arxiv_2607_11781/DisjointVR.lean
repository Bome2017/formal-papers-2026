module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao He, Xiaojuan Zhang,
   "Visibility-Region Coupling in XL-MIMO AGV Fleets: Triple-Role Modeling and Masked
   Beamforming", arXiv:2607.11781 (v1), https://arxiv.org/abs/2607.11781. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11781.MaskedWMMSE
import PaperLib.Optimization.Waterfilling

/-!
# Disjoint-VR Structure (Proposition 1) and Masked WMMSE Reduction

This module formalizes **Section III-C** ("Disjoint-VR Structure", **Proposition 1**
`\label{prop:disjoint}`) of Changhao He and Xiaojuan Zhang, *"Visibility-Region Coupling in XL-MIMO
AGV Fleets: Triple-Role Modeling and Masked Beamforming"* (`arXiv:2607.11781v1`).

Section III-D (Complexity, Equation (14)) and the intended-domain non-vacuity verification on a
concrete multi-user near-field XL-MIMO AGV fleet with triple-role container/AGV NLoS scattering
and inter-AGV blocking are formalized in `Papers.«arxiv-2607.11781».Complexity`.

## Main declarations

- `PairwiseDisjointActiveSets`, `MutuallyInvisibleActiveSets`: hypotheses of **Proposition 1**
  (Section III-C).
- `prop_disjoint_interference_vanishes`, `prop_disjoint_decouples`,
  `prop_disjoint_attains_per_user_bound`, `prop_disjoint_attains_interference_free_bound`,
  `prop_disjoint`: **Proposition 1** (`\label{prop:disjoint}`), proving that under pairwise
  disjoint and mutually invisible effective active sets, (i) the fast-stage beamforming problem
  decouples across users, (ii) multi-user interference vanishes (`h_k^H w_j = 0` for all `j ≠ k`),
  and (iii) the PF-weighted sum-rate `∑_k α_k R_k` attains its global interference-free upper
  bound under the total transmit-power budget `∑_k ‖w_k‖^2 ≤ P_{tot}` via masked maximum-ratio
  transmission (`w_k ∝ D_k h_k`) paired with weighted water-filling power allocation.
- `maskedWMMSEUpdate_proportional_to_maskVec_of_mutuallyInvisible`,
  `activeMaskedWMMSEUpdate_eq_mrt_of_mutuallyInvisible`: exact reduction of both the Equation (12)
  masked WMMSE update and the active-sub-block KKT update to masked MRT under mutual invisibility.
-/

public section

namespace Papers.arxiv_2607_11781

open scoped Real InnerProductSpace ComplexConjugate Matrix
open Finset

/-! ## Section III-C: Disjoint-VR Structure (Proposition 1) -/

/-- Hypothesis 1 of **Proposition 1** (`\label{prop:disjoint}`): the effective active sub-array
sets `𝒜_k` are pairwise disjoint across users (`∀ k ≠ j, 𝒜_k ∩ 𝒜_j = ∅`). -/
def PairwiseDisjointActiveSets {K S : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) : Prop :=
  ∀ k j : Fin K, k ≠ j → Disjoint (effectiveActiveSet A δ k) (effectiveActiveSet A δ j)

@[simp]
theorem pairwiseDisjointActiveSets_iff {K S : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) :
    PairwiseDisjointActiveSets A δ ↔
      ∀ k j : Fin K, k ≠ j → Disjoint (effectiveActiveSet A δ k) (effectiveActiveSet A δ j) :=
  Iff.rfl

/-- Hypothesis 2 of **Proposition 1** (`\label{prop:disjoint}`): the effective active sets are
mutually invisible across users (`∀ k ≠ j, ∀ s ∈ 𝒜_j, δ_{k,s} = 0`). -/
def MutuallyInvisibleActiveSets {K S : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) : Prop :=
  ∀ k j : Fin K, k ≠ j → ∀ s ∈ effectiveActiveSet A δ j, δ k s = 0

@[simp]
theorem mutuallyInvisibleActiveSets_iff {K S : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ) :
    MutuallyInvisibleActiveSets A δ ↔
      ∀ k j : Fin K, k ≠ j → ∀ s ∈ effectiveActiveSet A δ j, δ k s = 0 :=
  Iff.rfl

/-- Under binary VR indicators `δ_{k,s} ∈ {0, 1}` and binary associations `A_{s,k} ∈ {0, 1}`,
mutual invisibility (`∀ k ≠ j, ∀ s ∈ 𝒜_j, δ_{k,s} = 0`) immediately implies that the effective
active sets `𝒜_k` are pairwise disjoint (`∀ k ≠ j, 𝒜_k ∩ 𝒜_j = ∅`). -/
theorem pairwiseDisjointActiveSets_of_mutuallyInvisible {K S : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (hA : IsBinaryIndicator A) (hδ : IsBinaryIndicator δ)
    (hinv : MutuallyInvisibleActiveSets A δ) :
    PairwiseDisjointActiveSets A δ := by
  intro k j hkj
  rw [Finset.disjoint_left]
  intro s hsk hsj
  have hδ0 : δ k s = 0 := hinv k j hkj s hsj
  have hδ1 : δ k s = 1 := ((mem_effectiveActiveSet_iff_of_binary hA hδ k s).mp hsk).2
  linarith

/-- Key lemma in the proof of **Proposition 1** (Section III-C, line 333): under the
mutual-invisibility condition (`δ_{k,s} = 0` for all `s ∈ 𝒜_j`), applying user `j`'s projection
mask `D_j` to user `k`'s aggregate channel `h_k` yields `D_j h_k = 0` for all `k ≠ j`. -/
theorem maskVec_aggregateChannel_eq_zero_of_mutuallyInvisible {K S M_s : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (hinv : MutuallyInvisibleActiveSets A δ)
    (h_sub : Fin K → Fin S → EuclideanSpace ℂ (Fin M_s))
    {k j : Fin K} (hkj : k ≠ j) :
    maskVec A δ j (aggregateChannel δ h_sub k) = 0 := by
  apply WithLp.ofLp_injective
  ext ⟨s, m⟩
  simp only [maskVec_apply, aggregateChannel_apply, PiLp.zero_apply]
  split_ifs with hs
  · rw [hinv k j hkj s hs, Complex.ofReal_zero, zero_mul]
  · rfl

/-- When user `k`'s beamformer is masked (`D_k w_k = w_k`), the desired inner product `h_k^H w_k`
equals `(D_k h_k)^H w_k`. -/
theorem inner_aggregateChannel_eq_inner_maskVec {K S M_s : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    {w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)}
    (hw : IsMaskedBeamformer A δ w)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)) (k : Fin K) :
    ⟪h k, w k⟫_ℂ = ⟪maskVec A δ k (h k), w k⟫_ℂ := by
  rw [inner_maskVec_left, (isMaskedBeamformer_iff _ _ _).mp hw k]

/-- **Proposition 1(ii)** (`\label{prop:disjoint}`, lines 328–339):
Under mutual invisibility of the effective active sets (`δ_{k,s} = 0` for every `s ∈ 𝒜_j` with
`k ≠ j`) and masked beamformers (`w_j = D_j w_j`), the multi-user interference vanishes
deterministically:
`h_k^H w_j = h_k^H D_j w_j = (D_j h_k)^H w_j = 0` for all `j ≠ k`, and hence the total
multi-user interference power `∑_{j ≠ k} |h_k^H w_j|^2` is zero. -/
theorem prop_disjoint_interference_vanishes {K S M_s : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (hinv : MutuallyInvisibleActiveSets A δ)
    (h_sub : Fin K → Fin S → EuclideanSpace ℂ (Fin M_s))
    {w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)}
    (hw : IsMaskedBeamformer A δ w) :
    (∀ k j : Fin K, j ≠ k → ⟪aggregateChannel δ h_sub k, w j⟫_ℂ = 0) ∧
    (∀ k : Fin K, multiUserInterferencePower (aggregateChannel δ h_sub) w k = 0) := by
  have hcross : ∀ k j : Fin K, j ≠ k → ⟪aggregateChannel δ h_sub k, w j⟫_ℂ = 0 := by
    intro k j hjk
    calc
      ⟪aggregateChannel δ h_sub k, w j⟫_ℂ
        = ⟪aggregateChannel δ h_sub k, maskVec A δ j (w j)⟫_ℂ := by
            rw [(isMaskedBeamformer_iff _ _ _).mp hw j]
      _ = ⟪maskVec A δ j (aggregateChannel δ h_sub k), w j⟫_ℂ :=
          (inner_maskVec_left A δ j _ _).symm
      _ = ⟪(0 : EuclideanSpace ℂ (Fin S × Fin M_s)), w j⟫_ℂ := by
          rw [maskVec_aggregateChannel_eq_zero_of_mutuallyInvisible hinv h_sub hjk.symm]
      _ = 0 := inner_zero_left _
  refine ⟨hcross, fun k => ?_⟩
  exact (multiUserInterferencePower_eq_zero_iff (aggregateChannel δ h_sub) w k).mpr (hcross k)

/-- **Proposition 1(i)** (`\label{prop:disjoint}`, lines 328–341):
When the effective active sets are pairwise disjoint and mutually invisible, the fast-stage
beamforming problem decouples across users:
1. the users' active antenna supports `ℐ_k` and `ℐ_j` are pairwise disjoint for `k ≠ j`,
2. each user's SINR reduces to its single-user interference-free SNR
   `γ_k(W) = |h_k^H w_k|^2 / σ^2 = |(D_k h_k)^H w_k|^2 / σ^2`, which depends on `W` solely
   through `w_k`,
3. each user's achievable rate reduces to `R_k(W) = R_k^{IF}(D_k h_k, w_k, σ^2)`, and
4. the PF-weighted sum-rate objective separates into a sum of independent single-user objectives
   `∑_k α_k R_k(W) = ∑_k α_k log_2(1 + |(D_k h_k)^H w_k|^2 / σ^2)`. -/
theorem prop_disjoint_decouples {K S M_s : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (hdisj : PairwiseDisjointActiveSets A δ)
    (hinv : MutuallyInvisibleActiveSets A δ)
    (h_sub : Fin K → Fin S → EuclideanSpace ℂ (Fin M_s))
    {w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)}
    (hw : IsMaskedBeamformer A δ w)
    (α : Fin K → ℝ) (σ_sq : ℝ) :
    (∀ k j : Fin K, k ≠ j →
      Disjoint (activeAntennaSupport (M_s := M_s) A δ k)
        (activeAntennaSupport (M_s := M_s) A δ j)) ∧
    (∀ k : Fin K,
      sinr (aggregateChannel δ h_sub) w σ_sq k =
        interferenceFreeSNR (maskVec A δ k (aggregateChannel δ h_sub k)) (w k) σ_sq) ∧
    (∀ k : Fin K,
      achievableRate (aggregateChannel δ h_sub) w σ_sq k =
        interferenceFreeRate (maskVec A δ k (aggregateChannel δ h_sub k)) (w k) σ_sq) ∧
    pfWeightedSumRate α (aggregateChannel δ h_sub) w σ_sq =
      ∑ k : Fin K,
        α k * interferenceFreeRate (maskVec A δ k (aggregateChannel δ h_sub k)) (w k) σ_sq := by
  have hvan := (prop_disjoint_interference_vanishes hinv h_sub hw).1
  have hsinr : ∀ k : Fin K,
      sinr (aggregateChannel δ h_sub) w σ_sq k =
        interferenceFreeSNR (maskVec A δ k (aggregateChannel δ h_sub k)) (w k) σ_sq := by
    intro k
    rw [sinr_eq_interferenceFreeSNR_of_no_interference _ _ _ k (hvan k),
      interferenceFreeSNR_def, interferenceFreeSNR_def,
      inner_aggregateChannel_eq_inner_maskVec hw]
  have hrate : ∀ k : Fin K,
      achievableRate (aggregateChannel δ h_sub) w σ_sq k =
        interferenceFreeRate (maskVec A δ k (aggregateChannel δ h_sub k)) (w k) σ_sq := by
    intro k
    rw [achievableRate_def, interferenceFreeRate_def, hsinr k]
  refine ⟨fun k j hkj =>
    disjoint_activeAntennaSupport_of_disjoint_effectiveActiveSet A δ (hdisj k j hkj),
    hsinr, hrate, ?_⟩
  rw [pfWeightedSumRate_def]
  apply Finset.sum_congr rfl
  intro k _
  rw [hrate k]

/-- Single-user interference-free rate upper bound `log_2(1 + ‖D_k h_k‖^2 p_k / σ^2)` for AGV `k`
allocated transmit power `p_k` on its active antenna support `ℐ_k`. -/
noncomputable def userInterferenceFreeRateBound {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (p : Fin K → ℝ) (σ_sq : ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + ‖maskVec A δ k (h k)‖ ^ 2 * p k / σ_sq)

theorem userInterferenceFreeRateBound_def {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (p : Fin K → ℝ) (σ_sq : ℝ) (k : Fin K) :
    userInterferenceFreeRateBound A δ h p σ_sq k =
      Real.logb 2 (1 + ‖maskVec A δ k (h k)‖ ^ 2 * p k / σ_sq) :=
  by rfl

/-- Total PF-weighted interference-free sum-rate upper bound
`∑_{k=1}^K α_k log_2(1 + ‖D_k h_k‖^2 p_k / σ^2)` across all `K` AGVs. -/
noncomputable def pfInterferenceFreeUpperBound {K S M_s : ℕ}
    (α : Fin K → ℝ)
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (p : Fin K → ℝ) (σ_sq : ℝ) : ℝ :=
  ∑ k : Fin K, α k * userInterferenceFreeRateBound A δ h p σ_sq k

theorem pfInterferenceFreeUpperBound_def {K S M_s : ℕ}
    (α : Fin K → ℝ)
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (p : Fin K → ℝ) (σ_sq : ℝ) :
    pfInterferenceFreeUpperBound α A δ h p σ_sq =
      ∑ k : Fin K, α k * userInterferenceFreeRateBound A δ h p σ_sq k :=
  by rfl

/-- Cauchy–Schwarz upper bound: for any masked beamformer `w` (`D_k w_k = w_k`) with per-user
power `‖w_k‖^2 ≤ p_k` (and `σ^2 > 0`), user `k`'s achievable rate is bounded above by its
interference-free rate `R_k^{IF}(h_k, w_k, σ^2)`, which is in turn bounded above by the
maximum-ratio interference-free bound `log_2(1 + ‖D_k h_k‖^2 p_k / σ^2)`. -/
theorem achievableRate_le_userInterferenceFreeRateBound {K S M_s : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)}
    (hw : IsMaskedBeamformer A δ w)
    {p : Fin K → ℝ} (hp : ∀ k, ‖w k‖ ^ 2 ≤ p k)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) :
    achievableRate h w σ_sq k ≤ userInterferenceFreeRateBound A δ h p σ_sq k := by
  refine (achievableRate_le_interferenceFreeRate h w hσ k).trans ?_
  rw [userInterferenceFreeRateBound_def, interferenceFreeRate_def, interferenceFreeSNR_def,
    inner_aggregateChannel_eq_inner_maskVec hw]
  have hcs : ‖⟪maskVec A δ k (h k), w k⟫_ℂ‖ ≤ ‖maskVec A δ k (h k)‖ * ‖w k‖ :=
    norm_inner_le_norm _ _
  have hcs_sq : ‖⟪maskVec A δ k (h k), w k⟫_ℂ‖ ^ 2 ≤
      ‖maskVec A δ k (h k)‖ ^ 2 * ‖w k‖ ^ 2 := by
    calc
      ‖⟪maskVec A δ k (h k), w k⟫_ℂ‖ ^ 2
        ≤ (‖maskVec A δ k (h k)‖ * ‖w k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = ‖maskVec A δ k (h k)‖ ^ 2 * ‖w k‖ ^ 2 := mul_pow _ _ 2
  have hpow : ‖maskVec A δ k (h k)‖ ^ 2 * ‖w k‖ ^ 2 ≤
      ‖maskVec A δ k (h k)‖ ^ 2 * p k :=
    mul_le_mul_of_nonneg_left (hp k) (sq_nonneg _)
  have hdiv : ‖⟪maskVec A δ k (h k), w k⟫_ℂ‖ ^ 2 / σ_sq ≤
      ‖maskVec A δ k (h k)‖ ^ 2 * p k / σ_sq :=
    div_le_div_of_nonneg_right (hcs_sq.trans hpow) hσ.le
  apply Real.logb_le_logb_of_le (by norm_num)
  · have hnn : 0 ≤ ‖⟪maskVec A δ k (h k), w k⟫_ℂ‖ ^ 2 / σ_sq :=
      div_nonneg (sq_nonneg _) hσ.le
    linarith
  · linarith

/-- Consequently, for any masked beamformer profile `w` with `‖w_k‖^2 ≤ p_k` and `α_k ≥ 0`,
the PF-weighted sum-rate is bounded above by `pfInterferenceFreeUpperBound`. -/
theorem pfWeightedSumRate_le_pfInterferenceFreeUpperBound {K S M_s : ℕ}
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s)}
    (hw : IsMaskedBeamformer A δ w)
    {p : Fin K → ℝ} (hp : ∀ k, ‖w k‖ ^ 2 ≤ p k)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    pfWeightedSumRate α h w σ_sq ≤ pfInterferenceFreeUpperBound α A δ h p σ_sq := by
  rw [pfInterferenceFreeUpperBound_def, pfWeightedSumRate_def]
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left
    (achievableRate_le_userInterferenceFreeRateBound h hw hp hσ k) (hα k)

/-- Masked maximum-ratio transmission (MRT) beamformer
`w_k^{MRT} = (√p_k / ‖D_k h_k‖) D_k h_k` (`∝ D_k h_k`, Section III-C, line 341) for AGV `k`
with power allocation `p_k ≥ 0`. When `D_k h_k = 0`, `w_k^{MRT} = 0` automatically since
`((√p_k / 0 : ℝ) : ℂ) • 0 = 0`. -/
noncomputable def maskedMRTBeamformer {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (p : Fin K → ℝ) (k : Fin K) :
    EuclideanSpace ℂ (Fin S × Fin M_s) :=
  ((√(p k) / ‖maskVec A δ k (h k)‖ : ℝ) : ℂ) • maskVec A δ k (h k)

theorem maskedMRTBeamformer_def {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (p : Fin K → ℝ) (k : Fin K) :
    maskedMRTBeamformer A δ h p k =
      ((√(p k) / ‖maskVec A δ k (h k)‖ : ℝ) : ℂ) • maskVec A δ k (h k) :=
  by rfl

theorem isMaskedBeamformer_maskedMRTBeamformer {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    (p : Fin K → ℝ) :
    IsMaskedBeamformer A δ (maskedMRTBeamformer A δ h p) := by
  rw [isMaskedBeamformer_iff]
  intro k
  rw [maskedMRTBeamformer_def, maskVec_smul, maskVec_idem]

theorem norm_sq_maskedMRTBeamformer_le {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) (k : Fin K) :
    ‖maskedMRTBeamformer A δ h p k‖ ^ 2 ≤ p k := by
  rw [maskedMRTBeamformer_def]
  by_cases hzero : maskVec A δ k (h k) = 0
  · simp [hzero, hp k]
  · have hnorm : 0 < ‖maskVec A δ k (h k)‖ := norm_pos_iff.mpr hzero
    have hdiv_nn : 0 ≤ √(p k) / ‖maskVec A δ k (h k)‖ :=
      div_nonneg (Real.sqrt_nonneg _) hnorm.le
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hdiv_nn,
      div_mul_cancel₀ _ hnorm.ne', Real.sq_sqrt (hp k)]

theorem inner_sq_maskedMRTBeamformer {K S M_s : ℕ}
    (A : Fin S → Fin K → ℝ) (δ : Fin K → Fin S → ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s))
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k) (k : Fin K) :
    ‖⟪h k, maskedMRTBeamformer A δ h p k⟫_ℂ‖ ^ 2 =
      ‖maskVec A δ k (h k)‖ ^ 2 * p k := by
  have hmask := isMaskedBeamformer_maskedMRTBeamformer A δ h p
  rw [inner_aggregateChannel_eq_inner_maskVec hmask, maskedMRTBeamformer_def]
  by_cases hzero : maskVec A δ k (h k) = 0
  · simp [hzero]
  · have hnorm : 0 < ‖maskVec A δ k (h k)‖ := norm_pos_iff.mpr hzero
    have hdiv_nn : 0 ≤ √(p k) / ‖maskVec A δ k (h k)‖ :=
      div_nonneg (Real.sqrt_nonneg _) hnorm.le
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [norm_mul, norm_pow, Complex.norm_real, RCLike.norm_ofReal,
      Real.norm_of_nonneg hdiv_nn, abs_of_nonneg (norm_nonneg _)]
    rw [mul_pow, div_pow, Real.sq_sqrt (hp k)]
    have hne : ‖maskVec A δ k (h k)‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm.ne'
    field_simp

/-- Per-user power-allocation attainment for **Proposition 1(iii)**: for any fixed nonnegative
power allocation `p_k ≥ 0` with `∑_k p_k ≤ P_{tot}`, the masked MRT beamformer
`w_k^{MRT} ∝ D_k h_k` satisfies `IsMaskedBeamformer` and `SatisfiesPowerBudget · P_tot` and
attains `pfInterferenceFreeUpperBound α A δ h p σ_sq`, maximizing `∑_k α_k R_k(W)` over all
masked beamformers with `‖w_k‖^2 ≤ p_k`. -/
theorem prop_disjoint_attains_per_user_bound {K S M_s : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (hinv : MutuallyInvisibleActiveSets A δ)
    (h_sub : Fin K → Fin S → EuclideanSpace ℂ (Fin M_s))
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k)
    {p : Fin K → ℝ} (hp : ∀ k, 0 ≤ p k)
    {P_tot : ℝ} (hP : (∑ k : Fin K, p k) ≤ P_tot)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    let h := aggregateChannel δ h_sub
    let w_mrt := maskedMRTBeamformer A δ h p
    IsMaskedBeamformer A δ w_mrt ∧
    SatisfiesPowerBudget w_mrt P_tot ∧
    (∀ k : Fin K,
      achievableRate h w_mrt σ_sq k =
        userInterferenceFreeRateBound A δ h p σ_sq k) ∧
    pfWeightedSumRate α h w_mrt σ_sq =
      pfInterferenceFreeSumRate α h w_mrt σ_sq ∧
    pfWeightedSumRate α h w_mrt σ_sq =
      pfInterferenceFreeUpperBound α A δ h p σ_sq ∧
    (∀ w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s),
      IsMaskedBeamformer A δ w → (∀ k, ‖w k‖ ^ 2 ≤ p k) →
      pfWeightedSumRate α h w σ_sq ≤ pfWeightedSumRate α h w_mrt σ_sq) := by
  intro h w_mrt
  have hmrt_mask : IsMaskedBeamformer A δ w_mrt :=
    isMaskedBeamformer_maskedMRTBeamformer A δ h p
  have hmrt_pow : SatisfiesPowerBudget w_mrt P_tot := by
    rw [satisfiesPowerBudget_iff, totalTransmitPower_def]
    exact (Finset.sum_le_sum fun k _ => norm_sq_maskedMRTBeamformer_le A δ h hp k).trans hP
  have hvan := (prop_disjoint_interference_vanishes hinv h_sub hmrt_mask).1
  have hrate_if : ∀ k : Fin K,
      achievableRate h w_mrt σ_sq k = interferenceFreeRate (h k) (w_mrt k) σ_sq :=
    fun k => achievableRate_eq_interferenceFreeRate_of_no_interference h w_mrt σ_sq k (hvan k)
  have hrate_bound : ∀ k : Fin K,
      achievableRate h w_mrt σ_sq k = userInterferenceFreeRateBound A δ h p σ_sq k := by
    intro k
    rw [userInterferenceFreeRateBound_def, hrate_if k, interferenceFreeRate_def,
      interferenceFreeSNR_def, inner_sq_maskedMRTBeamformer A δ h hp k]
  have hpf_if : pfWeightedSumRate α h w_mrt σ_sq = pfInterferenceFreeSumRate α h w_mrt σ_sq := by
    rw [pfWeightedSumRate_def, pfInterferenceFreeSumRate_def]
    apply Finset.sum_congr rfl
    intro k _
    rw [hrate_if k]
  have hpf_ub : pfWeightedSumRate α h w_mrt σ_sq =
      pfInterferenceFreeUpperBound α A δ h p σ_sq := by
    rw [pfInterferenceFreeUpperBound_def, pfWeightedSumRate_def]
    apply Finset.sum_congr rfl
    intro k _
    rw [hrate_bound k]
  refine ⟨hmrt_mask, hmrt_pow, hrate_bound, hpf_if, hpf_ub, ?_⟩
  intro w hw hwp
  rw [hpf_ub]
  exact pfWeightedSumRate_le_pfInterferenceFreeUpperBound hα h hw hwp hσ

/-- **Global Total-Power-Budget Optimality of Proposition 1(iii)** (`\label{prop:disjoint}`,
lines 328–342): under mutually invisible effective active sets, positive PF weights `α_k > 0`,
noise variance `σ^2 > 0`, and total transmit-power budget `P_{tot} ≥ 0`, there exists a
nonnegative weighted water-filling power allocation `p^*` (`∑_k p_k^* ≤ P_{tot}`) such that the
masked MRT beamformer `w_k^* = maskedMRTBeamformer A δ h p^* k` (`∝ D_k h_k`) is feasible
(`IsMaskedBeamformer A δ w^*` and `SatisfiesPowerBudget w^* P_{tot}`), attains the global
interference-free PF sum-rate upper bound over all valid power allocations `∑_k p_k ≤ P_{tot}`,
and globally maximizes `∑_k α_k R_k(W)` over all feasible masked beamformers `W` satisfying
`∑_k ‖w_k‖^2 ≤ P_{tot}`. -/
theorem prop_disjoint_attains_interference_free_bound {K S M_s : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (hinv : MutuallyInvisibleActiveSets A δ)
    (h_sub : Fin K → Fin S → EuclideanSpace ℂ (Fin M_s))
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    {P_tot : ℝ} (hP : 0 ≤ P_tot)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    let h := aggregateChannel δ h_sub
    ∃ p_opt : Fin K → ℝ,
      (∀ k, 0 ≤ p_opt k) ∧
      (∑ k : Fin K, p_opt k) ≤ P_tot ∧
      let w_opt := maskedMRTBeamformer A δ h p_opt
      IsMaskedBeamformer A δ w_opt ∧
      SatisfiesPowerBudget w_opt P_tot ∧
      pfWeightedSumRate α h w_opt σ_sq =
        pfInterferenceFreeUpperBound α A δ h p_opt σ_sq ∧
      (∀ p : Fin K → ℝ, (∀ k, 0 ≤ p k) → (∑ k : Fin K, p k) ≤ P_tot →
        pfInterferenceFreeUpperBound α A δ h p σ_sq ≤ pfWeightedSumRate α h w_opt σ_sq) ∧
      (∀ w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s),
        IsMaskedBeamformer A δ w → SatisfiesPowerBudget w P_tot →
        pfWeightedSumRate α h w σ_sq ≤ pfWeightedSumRate α h w_opt σ_sq) := by
  classical
  intro h
  set g : Fin K → ℝ := fun k => ‖maskVec A δ k (h k)‖ ^ 2 / σ_sq
  set S_act : Finset (Fin K) := univ.filter fun k => maskVec A δ k (h k) ≠ 0
  have hub_eq : ∀ p : Fin K → ℝ,
      pfInterferenceFreeUpperBound α A δ h p σ_sq =
        ∑ k ∈ S_act, α k * Real.logb 2 (1 + g k * p k) := by
    intro p
    rw [pfInterferenceFreeUpperBound_def]
    have hcongr : (∑ k : Fin K, α k * userInterferenceFreeRateBound A δ h p σ_sq k) =
        ∑ k : Fin K, α k * Real.logb 2 (1 + g k * p k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [userInterferenceFreeRateBound_def]
      simp only [g, mul_div_right_comm]
    rw [hcongr]
    symm
    apply Finset.sum_subset (Finset.subset_univ S_act)
    intro k _ hk
    have hzero : maskVec A δ k (h k) = 0 := by
      simpa [S_act] using hk
    simp [g, hzero]
  have hmain_from_p : ∀ p_opt : Fin K → ℝ,
      (∀ k, 0 ≤ p_opt k) →
      (∑ k : Fin K, p_opt k) ≤ P_tot →
      (∀ p : Fin K → ℝ, (∀ k, 0 ≤ p k) → (∑ k : Fin K, p k) ≤ P_tot →
        pfInterferenceFreeUpperBound α A δ h p σ_sq ≤
          pfInterferenceFreeUpperBound α A δ h p_opt σ_sq) →
      ∃ p_opt : Fin K → ℝ,
        (∀ k, 0 ≤ p_opt k) ∧
        (∑ k : Fin K, p_opt k) ≤ P_tot ∧
        let w_opt := maskedMRTBeamformer A δ h p_opt
        IsMaskedBeamformer A δ w_opt ∧
        SatisfiesPowerBudget w_opt P_tot ∧
        pfWeightedSumRate α h w_opt σ_sq =
          pfInterferenceFreeUpperBound α A δ h p_opt σ_sq ∧
        (∀ p : Fin K → ℝ, (∀ k, 0 ≤ p k) → (∑ k : Fin K, p k) ≤ P_tot →
          pfInterferenceFreeUpperBound α A δ h p σ_sq ≤ pfWeightedSumRate α h w_opt σ_sq) ∧
        (∀ w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s),
          IsMaskedBeamformer A δ w → SatisfiesPowerBudget w P_tot →
          pfWeightedSumRate α h w σ_sq ≤ pfWeightedSumRate α h w_opt σ_sq) := by
    intro p_opt hp_nn hp_sum hp_max
    have hper := prop_disjoint_attains_per_user_bound hinv h_sub
      (fun k => (hα k).le) hp_nn hp_sum hσ
    refine ⟨p_opt, hp_nn, hp_sum, hper.1, hper.2.1, hper.2.2.2.2.1, ?_, ?_⟩
    · intro p hp hpP
      rw [hper.2.2.2.2.1]
      exact hp_max p hp hpP
    · intro w hw hwP
      have hw_le : pfWeightedSumRate α h w σ_sq ≤
          pfInterferenceFreeUpperBound α A δ h (fun k => ‖w k‖ ^ 2) σ_sq :=
        pfWeightedSumRate_le_pfInterferenceFreeUpperBound (fun k => (hα k).le) h hw
          (fun _ => le_rfl) hσ
      have hw_sum : (∑ k : Fin K, ‖w k‖ ^ 2) ≤ P_tot := by
        simpa [satisfiesPowerBudget_iff, totalTransmitPower_def] using hwP
      rw [hper.2.2.2.2.1]
      exact hw_le.trans (hp_max (fun k => ‖w k‖ ^ 2) (fun _ => sq_nonneg _) hw_sum)
  by_cases hcase : S_act.Nonempty ∧ 0 < P_tot
  · rcases hcase with ⟨hS_ne, hP_pos⟩
    have hg_pos : ∀ k ∈ S_act, 0 < g k := by
      intro k hk
      have hne : maskVec A δ k (h k) ≠ 0 := (Finset.mem_filter.mp hk).2
      exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) hσ
    obtain ⟨lam, ⟨hlam_pos, hlam_tot⟩, _⟩ :=
      Optimization.existsUnique_waterLevel hS_ne (fun k _ => hα k) hg_pos hP_pos
    let p_opt : Fin K → ℝ := fun k =>
      if k ∈ S_act then Optimization.waterfillingAlloc α g lam k else 0
    have hp_nn : ∀ k, 0 ≤ p_opt k := by
      intro k
      dsimp only [p_opt]
      split_ifs
      · exact Optimization.waterfillingAlloc_nonneg α g lam k
      · exact le_rfl
    have hp_sum : (∑ k : Fin K, p_opt k) ≤ P_tot := by
      have heq : (∑ k : Fin K, p_opt k) =
          ∑ k ∈ S_act, Optimization.waterfillingAlloc α g lam k := by
        rw [← Finset.sum_subset (Finset.subset_univ S_act)]
        · apply Finset.sum_congr rfl
          intro k hk
          simp [p_opt, hk]
        · intro k _ hk
          simp [p_opt, hk]
      rw [heq, Optimization.sum_waterfillingAlloc, hlam_tot]
    apply hmain_from_p p_opt hp_nn hp_sum
    intro p hp hpP
    rw [hub_eq p, hub_eq p_opt]
    have hopt_sum : (∑ k ∈ S_act, α k * Real.logb 2 (1 + g k * p_opt k)) =
        ∑ k ∈ S_act, α k * Real.logb 2 (1 + g k * Optimization.waterfillingAlloc α g lam k) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [p_opt, hk]
    rw [hopt_sum]
    have hp_mem : p ∈ {q : Fin K → ℝ | (∀ k ∈ S_act, 0 ≤ q k) ∧ ∑ k ∈ S_act, q k ≤ P_tot} := by
      refine ⟨fun k _ => hp k, ?_⟩
      exact (Finset.sum_le_univ_sum_of_nonneg hp).trans hpP
    exact Optimization.isMaxOn_waterfillingAlloc_logb (fun k _ => hα k) hg_pos hlam_pos hlam_tot
      hp_mem
  · apply hmain_from_p (fun _ => 0) (fun _ => le_rfl) (by simpa using hP)
    intro p hp hpP
    rw [hub_eq p, hub_eq (fun _ => 0)]
    rcases not_and_or.mp hcase with hS_empty | hP_nonpos
    · rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
      simp [hS_empty]
    · have hP0 : P_tot = 0 := le_antisymm (not_lt.mp hP_nonpos) hP
      have hp0 : ∀ k : Fin K, p k = 0 := by
        have hsum0 : (∑ k : Fin K, p k) = 0 :=
          le_antisymm (hpP.trans hP0.le) (Finset.sum_nonneg fun k _ => hp k)
        intro k
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp hsum0 k (mem_univ k)
      apply Finset.sum_le_sum
      intro k _
      simp [hp0 k]

/-- **Proposition 1** (`\label{prop:disjoint}`, Section III-C, lines 328–342):
Suppose the effective active sets `𝒜_k` are pairwise disjoint (`∀ k ≠ j, 𝒜_k ∩ 𝒜_j = ∅`) and
mutually invisible (`∀ k ≠ j, ∀ s ∈ 𝒜_j, δ_{k,s} = 0`), with positive PF weights `α_k > 0`,
noise variance `σ^2 > 0`, and transmit-power budget `P_{tot} ≥ 0`. Then:
- *(i)* the fast-stage beamforming problem decouples across users (the active antenna supports
  `ℐ_k` are pairwise disjoint, and for every masked beamformer `W`, `γ_k(W)` and `R_k(W)` depend
  solely on `w_k`, making `∑_k α_k R_k(W)` separable across users),
- *(ii)* multi-user interference vanishes deterministically (`h_k^H w_j = 0` for all `j ≠ k` and
  all masked beamformers `W`), and
- *(iii)* the PF-weighted sum-rate `∑_k α_k R_k` attains its global interference-free upper bound
  under the total transmit-power constraint `∑_k ‖w_k‖^2 ≤ P_{tot}` via masked maximum-ratio
  transmission (`w_k ∝ D_k h_k`). -/
theorem prop_disjoint {K S M_s : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (hdisj : PairwiseDisjointActiveSets A δ)
    (hinv : MutuallyInvisibleActiveSets A δ)
    (h_sub : Fin K → Fin S → EuclideanSpace ℂ (Fin M_s))
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k)
    {P_tot : ℝ} (hP : 0 ≤ P_tot)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    let h := aggregateChannel δ h_sub
    (∀ k j : Fin K, k ≠ j →
      Disjoint (activeAntennaSupport (M_s := M_s) A δ k)
        (activeAntennaSupport (M_s := M_s) A δ j)) ∧
    (∀ w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s), IsMaskedBeamformer A δ w →
      (∀ k j : Fin K, j ≠ k → ⟪h k, w j⟫_ℂ = 0) ∧
      (∀ k : Fin K,
        sinr h w σ_sq k = interferenceFreeSNR (maskVec A δ k (h k)) (w k) σ_sq) ∧
      pfWeightedSumRate α h w σ_sq =
        ∑ k : Fin K, α k * interferenceFreeRate (maskVec A δ k (h k)) (w k) σ_sq) ∧
    (∃ p_opt : Fin K → ℝ,
      (∀ k, 0 ≤ p_opt k) ∧
      (∑ k : Fin K, p_opt k) ≤ P_tot ∧
      let w_opt := maskedMRTBeamformer A δ h p_opt
      IsMaskedBeamformer A δ w_opt ∧
      SatisfiesPowerBudget w_opt P_tot ∧
      pfWeightedSumRate α h w_opt σ_sq =
        pfInterferenceFreeUpperBound α A δ h p_opt σ_sq ∧
      (∀ p : Fin K → ℝ, (∀ k, 0 ≤ p k) → (∑ k : Fin K, p k) ≤ P_tot →
        pfInterferenceFreeUpperBound α A δ h p σ_sq ≤ pfWeightedSumRate α h w_opt σ_sq) ∧
      (∀ w : Fin K → EuclideanSpace ℂ (Fin S × Fin M_s),
        IsMaskedBeamformer A δ w → SatisfiesPowerBudget w P_tot →
        pfWeightedSumRate α h w σ_sq ≤ pfWeightedSumRate α h w_opt σ_sq)) := by
  intro h
  refine ⟨fun k j hkj =>
    disjoint_activeAntennaSupport_of_disjoint_effectiveActiveSet A δ (hdisj k j hkj),
    fun w hw => ?_,
    prop_disjoint_attains_interference_free_bound hinv h_sub hα hP hσ⟩
  have hdec := prop_disjoint_decouples hdisj hinv h_sub hw α σ_sq
  have hvan := (prop_disjoint_interference_vanishes hinv h_sub hw).1
  exact ⟨hvan, hdec.2.1, hdec.2.2.2⟩

/-! ## Masked WMMSE Reduction to Masked MRT Under Mutual Invisibility -/

/-- Under mutual invisibility (`δ_{k,s} = 0` for `s ∈ 𝒜_j`, `k ≠ j`), the literal Equation (12)
masked WMMSE update `w_k = D_k (∑_j ω_j |u_j|^2 h_j h_j^H + μ I)^{-1} ω_k u_k h_k` collapses to
a scalar multiple of the masked channel `D_k h_k` (masked MRT). -/
theorem maskedWMMSEUpdate_proportional_to_maskVec_of_mutuallyInvisible {K S M_s : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (hinv : MutuallyInvisibleActiveSets A δ)
    {ω : Fin K → ℝ} (hω : ∀ j, 0 ≤ ω j) (u : Fin K → ℂ)
    (h_sub : Fin K → Fin S → EuclideanSpace ℂ (Fin M_s))
    {μ : ℝ} (hμ : 0 < μ) (k : Fin K) :
    let h := aggregateChannel δ h_sub
    ∃ c : ℂ, maskedWMMSEUpdate A δ ω u h μ k = c • maskVec A δ k (h k) := by
  intro h
  set v := unmaskedWMMSEUpdate ω u h μ k
  have hlin := wmmseCovarianceOp_unmaskedWMMSEUpdate hω u h hμ k
  rw [wmmseCovarianceOp_def] at hlin
  have hmask := congrArg (maskVec A δ k) hlin
  rw [maskVec_add, maskVec_sum, maskVec_smul, maskVec_smul] at hmask
  have hsum_single :
      (∑ j : Fin K, maskVec A δ k
          ((((ω j * ‖u j‖ ^ 2 : ℝ) : ℂ) * ⟪h j, v⟫_ℂ) • h j)) =
        (((ω k * ‖u k‖ ^ 2 : ℝ) : ℂ) * ⟪h k, v⟫_ℂ) • maskVec A δ k (h k) := by
    rw [Finset.sum_eq_single k]
    · rw [maskVec_smul]
    · intro j _ hjk
      rw [maskVec_smul, maskVec_aggregateChannel_eq_zero_of_mutuallyInvisible hinv h_sub hjk,
        smul_zero]
    · intro hk
      exact False.elim (hk (mem_univ k))
  rw [hsum_single] at hmask
  have hμne : ((μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  refine ⟨((μ : ℝ) : ℂ)⁻¹ * ((((ω k : ℝ) : ℂ) * u k) -
      (((ω k * ‖u k‖ ^ 2 : ℝ) : ℂ) * ⟪h k, v⟫_ℂ)), ?_⟩
  rw [maskedWMMSEUpdate_def]
  have hstep : ((μ : ℝ) : ℂ) • maskVec A δ k v =
      ((((ω k : ℝ) : ℂ) * u k) - (((ω k * ‖u k‖ ^ 2 : ℝ) : ℂ) * ⟪h k, v⟫_ℂ)) •
        maskVec A δ k (h k) := by
    rw [sub_smul]
    exact eq_sub_of_add_eq' hmask
  have hinv_mul := congrArg (fun x => ((μ : ℝ) : ℂ)⁻¹ • x) hstep
  simp only [smul_smul, inv_mul_cancel₀ hμne, one_smul] at hinv_mul
  exact hinv_mul

/-- Under mutual invisibility (`δ_{k,s} = 0` for `s ∈ 𝒜_j`, `k ≠ j`), the active-sub-block WMMSE
KKT solution `activeMaskedWMMSEUpdate` reduces identically to the closed-form masked MRT vector
`(ω_k u_k / (ω_k |u_k|^2 ‖D_k h_k‖^2 + μ)) D_k h_k`. -/
theorem activeMaskedWMMSEUpdate_eq_mrt_of_mutuallyInvisible {K S M_s : ℕ}
    {A : Fin S → Fin K → ℝ} {δ : Fin K → Fin S → ℝ}
    (hinv : MutuallyInvisibleActiveSets A δ)
    {ω : Fin K → ℝ} (hω : ∀ j, 0 ≤ ω j) (u : Fin K → ℂ)
    (h_sub : Fin K → Fin S → EuclideanSpace ℂ (Fin M_s))
    {μ : ℝ} (hμ : 0 < μ) (k : Fin K) :
    let h := aggregateChannel δ h_sub
    activeMaskedWMMSEUpdate A δ ω u h μ k =
      ((((ω k : ℝ) : ℂ) * u k) /
        (((ω k * ‖u k‖ ^ 2 * ‖maskVec A δ k (h k)‖ ^ 2 + μ : ℝ) : ℂ))) •
        maskVec A δ k (h k) := by
  intro h
  set d : ℝ := ω k * ‖u k‖ ^ 2 * ‖maskVec A δ k (h k)‖ ^ 2 + μ
  have hd_pos : 0 < d := by
    have hnn : 0 ≤ ω k * ‖u k‖ ^ 2 * ‖maskVec A δ k (h k)‖ ^ 2 :=
      mul_nonneg (mul_nonneg (hω k) (sq_nonneg _)) (sq_nonneg _)
    linarith
  have hd_ne : ((d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  set c : ℂ := (((ω k : ℝ) : ℂ) * u k) / ((d : ℝ) : ℂ)
  set w_mrt : EuclideanSpace ℂ (Fin S × Fin M_s) := c • maskVec A δ k (h k)
  set w_act : EuclideanSpace ℂ (Fin S × Fin M_s) := activeMaskedWMMSEUpdate A δ ω u h μ k
  have hmrt_kkt : maskVec A δ k (wmmseCovarianceOp ω u h μ w_mrt) =
      (((ω k : ℝ) : ℂ) * u k) • maskVec A δ k (h k) := by
    rw [wmmseCovarianceOp_def, maskVec_add, maskVec_sum, maskVec_smul]
    have hsum_single :
        (∑ j : Fin K, maskVec A δ k
            ((((ω j * ‖u j‖ ^ 2 : ℝ) : ℂ) * ⟪h j, w_mrt⟫_ℂ) • h j)) =
          (((ω k * ‖u k‖ ^ 2 : ℝ) : ℂ) * ⟪h k, w_mrt⟫_ℂ) • maskVec A δ k (h k) := by
      rw [Finset.sum_eq_single k]
      · rw [maskVec_smul]
      · intro j _ hjk
        rw [maskVec_smul, maskVec_aggregateChannel_eq_zero_of_mutuallyInvisible hinv h_sub hjk,
          smul_zero]
      · intro hk
        exact False.elim (hk (mem_univ k))
    rw [hsum_single]
    have hmask_wmrt : maskVec A δ k w_mrt = w_mrt := by
      dsimp only [w_mrt]
      rw [maskVec_smul, maskVec_idem]
    have hinner : ⟪h k, w_mrt⟫_ℂ = c * ((‖maskVec A δ k (h k)‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [w_mrt]
      rw [inner_smul_right, ← maskVec_idem A δ k (h k), ← inner_maskVec_left,
        maskVec_idem, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [hmask_wmrt, hinner]
    dsimp only [w_mrt]
    rw [smul_smul, ← add_smul]
    congr 1
    have hcomb : (((ω k * ‖u k‖ ^ 2 : ℝ) : ℂ) * (c * ((‖maskVec A δ k (h k)‖ ^ 2 : ℝ) : ℂ))) +
        ((μ : ℝ) : ℂ) * c = c * ((d : ℝ) : ℂ) := by
      dsimp only [d]
      push_cast
      ring
    rw [hcomb]
    dsimp only [c]
    exact div_mul_cancel₀ _ hd_ne
  set Δ := w_act - w_mrt
  have hmask_Δ : maskVec A δ k Δ = Δ := by
    dsimp only [Δ, w_act, w_mrt]
    rw [maskVec_sub, maskVec_activeMaskedWMMSEUpdate, maskVec_smul, maskVec_idem]
  have hop_sub : wmmseCovarianceOp ω u h μ Δ =
      wmmseCovarianceOp ω u h μ w_act - wmmseCovarianceOp ω u h μ w_mrt := by
    rw [wmmseCovarianceOp_def, wmmseCovarianceOp_def, wmmseCovarianceOp_def]
    have hsum_sub :
        (∑ j : Fin K, (((ω j * ‖u j‖ ^ 2 : ℝ) : ℂ) * ⟪h j, w_act - w_mrt⟫_ℂ) • h j) =
        (∑ j : Fin K, (((ω j * ‖u j‖ ^ 2 : ℝ) : ℂ) * ⟪h j, w_act⟫_ℂ) • h j) -
        (∑ j : Fin K, (((ω j * ‖u j‖ ^ 2 : ℝ) : ℂ) * ⟪h j, w_mrt⟫_ℂ) • h j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [inner_sub_right, mul_sub, sub_smul]
    change (∑ j : Fin K, (((ω j * ‖u j‖ ^ 2 : ℝ) : ℂ) * ⟪h j, w_act - w_mrt⟫_ℂ) • h j) +
        ((μ : ℝ) : ℂ) • (w_act - w_mrt) = _
    rw [hsum_sub, smul_sub]
    abel
  have hmask_op_Δ : maskVec A δ k (wmmseCovarianceOp ω u h μ Δ) = 0 := by
    rw [hop_sub, maskVec_sub, maskVec_wmmseCovarianceOp_activeMaskedWMMSEUpdate A δ hω u h hμ k,
      hmrt_kkt, sub_self]
  have hinner_zero : ⟪Δ, wmmseCovarianceOp ω u h μ Δ⟫_ℂ = 0 := by
    calc
      ⟪Δ, wmmseCovarianceOp ω u h μ Δ⟫_ℂ
        = ⟪maskVec A δ k Δ, wmmseCovarianceOp ω u h μ Δ⟫_ℂ := by rw [hmask_Δ]
      _ = ⟪Δ, maskVec A δ k (wmmseCovarianceOp ω u h μ Δ)⟫_ℂ :=
            inner_maskVec_left A δ k _ _
      _ = ⟪Δ, 0⟫_ℂ := by rw [hmask_op_Δ]
      _ = 0 := inner_zero_right _
  have hquad : star Δ.ofLp ⬝ᵥ (wmmseCovarianceMatrix ω u h μ *ᵥ Δ.ofLp) = 0 := by
    have hmv : wmmseCovarianceMatrix ω u h μ *ᵥ Δ.ofLp = (wmmseCovarianceOp ω u h μ Δ).ofLp :=
      congrArg WithLp.ofLp (wmmseCovarianceMatrix_mulVec ω u h μ Δ)
    rw [hmv]
    have hdot : star Δ.ofLp ⬝ᵥ (wmmseCovarianceOp ω u h μ Δ).ofLp =
        ⟪Δ, wmmseCovarianceOp ω u h μ Δ⟫_ℂ := by
      simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
      apply Finset.sum_congr rfl
      intro sm _
      exact mul_comm _ _
    rw [hdot, hinner_zero]
  rw [star_dotProduct_wmmseCovarianceMatrix_mulVec] at hquad
  have hreal0 : (∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, Δ⟫_ℂ‖ ^ 2) + μ * ‖Δ‖ ^ 2 = 0 :=
    Complex.ofReal_eq_zero.mp hquad
  have hsum_nn : 0 ≤ ∑ j : Fin K, ω j * ‖u j‖ ^ 2 * ‖⟪h j, Δ⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hω j) (sq_nonneg _)) (sq_nonneg _)
  have hΔ_norm0 : ‖Δ‖ = 0 := by
    have hsq0 : ‖Δ‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖Δ‖]
    exact sq_eq_zero_iff.mp hsq0
  exact sub_eq_zero.mp (norm_eq_zero.mp hΔ_norm0)

end Papers.arxiv_2607_11781
