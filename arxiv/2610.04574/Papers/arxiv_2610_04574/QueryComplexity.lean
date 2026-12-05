module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Yesypenko, "Quasi-Optimal Randomized
   Recovery of $\mathcal{H}^2$ Matrices", arXiv:2610.04574, https://arxiv.org/abs/2610.04574.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04574.CarriedRecovery
public import Papers.arxiv_2610_04574.GaussianRangeEst
public import Papers.arxiv_2610_04574.MultilevelEquiv
public import Papers.arxiv_2610_04574.OneLevel

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Query Complexity, Multilevel Recovery Factor, and Competitor Projection

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
levelwise dimensions (`levelBoxInDim`, `levelNearDim`), sample widths (`levelMinSampleWidth`),
terminal dimension (`terminalSurvDim`), resketched/carried query counts
(`resketchedForwardQueries`, `resketchedAdjointQueries`, `carriedQueryCount`), geometric bounds
(`cGeom_adaptive_tree`, `cGeom_quadtree`, `cGeom_octree`, `levelMinSampleWidth_le_adaptive_tree`,
`levelMinSampleWidth_le_weak_binary`), multilevel factor (`levelBeta`, `multilevelBeta`,
`multilevelBeta_le_of_sub_one_eq`), comparison class (`AdaptiveTree.H2Class`,
`AdaptiveTree.h2Opt`), and competitor projection (`incomingCore_mem_oneLevelClass`,
`oneLevelOpt_incomingCore_le_h2Opt`), corresponding to
`main_flat.tex` (`\label{subsec:recovery-complexity}`, Remark 4.5, Appendix A.3). Source
discrepancies: None.
-/

public section
noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_04574

open NestedBases

variable {Box : Type*} [Fintype Box] [DecidableEq Box]

/-! ### 1. Levelwise Dimensions, Query Counts, and Geometric Bounds -/

section QueryCountsExplicit
variable (T : AdaptiveTree Box) (N : LevelNear T) (PhysIdx : T.Leaf → Type*)
  [∀ lf, Fintype (PhysIdx lf)] (k : Box → ℕ)

/-- Number of incoming coordinates `m_σ = |InIdx σ|` entering box `σ`. -/
def levelBoxInDim (σ : Box) : ℕ := Fintype.card (InIdx T PhysIdx k σ)
theorem levelBoxInDim_def (σ : Box) :
    levelBoxInDim T PhysIdx k σ = Fintype.card (InIdx T PhysIdx k σ) := by rfl
theorem levelBoxInDim_of_isLeaf {σ : Box} (h : T.IsLeaf σ) :
    levelBoxInDim T PhysIdx k σ = Fintype.card (PhysIdx ⟨σ, h⟩) :=
  Fintype.card_congr (inIdxLeafEquiv T PhysIdx k h)
theorem levelBoxInDim_of_not_isLeaf {σ : Box} (h : ¬ T.IsLeaf σ) :
    levelBoxInDim T PhysIdx k σ = ∑ ν : T.children σ, k ν.1 := by
  simpa [levelBoxInDim, Fintype.card_sigma] using
    Fintype.card_congr (inIdxNonleafEquiv T PhysIdx k h)
/-- Total near-field incoming dimension `n_τ = ∑_{σ ∈ near_ℓ(τ)} m_σ` for box `τ` at level `ℓ`. -/
def levelNearDim (ℓ : ℕ) (τ : Box) : ℕ := ∑ σ ∈ N.near ℓ τ, levelBoxInDim T PhysIdx k σ
theorem levelNearDim_def (ℓ : ℕ) (τ : Box) :
    levelNearDim T N PhysIdx k ℓ τ = ∑ σ ∈ N.near ℓ τ, levelBoxInDim T PhysIdx k σ := by rfl
/-- Minimum sketch width `s_ℓ = max_{τ ∈ T_ℓ} (n_τ + k_τ + p)` at level `ℓ`. -/
def levelMinSampleWidth (p ℓ : ℕ) : ℕ :=
  (T.levelBoxes ℓ).fold max 0 fun τ ↦ levelNearDim T N PhysIdx k ℓ τ + k τ + p
theorem levelMinSampleWidth_def (p ℓ : ℕ) :
    levelMinSampleWidth T N PhysIdx k p ℓ =
      (T.levelBoxes ℓ).fold max 0 fun τ ↦ levelNearDim T N PhysIdx k ℓ τ + k τ + p := by rfl
/-- Coarsest-level surviving coordinate dimension `d_{ℓ₀} = |S_{ℓ₀}|`. -/
def terminalSurvDim : ℕ := Fintype.card (LevelSurvIdx T PhysIdx k N.ℓ₀)
theorem terminalSurvDim_def :
    terminalSurvDim T N PhysIdx k = Fintype.card (LevelSurvIdx T PhysIdx k N.ℓ₀) := by rfl
theorem terminalSurvDim_eq_sum :
    terminalSurvDim T N PhysIdx k = ∑ τ ∈ T.partitionBoxes N.ℓ₀,
      if τ ∈ T.levelBoxes N.ℓ₀ then k τ else levelBoxInDim T PhysIdx k τ := by
  rw [terminalSurvDim, Fintype.card_sigma, ← Finset.sum_coe_sort (T.partitionBoxes N.ℓ₀)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  split_ifs with hm
  · exact (Fintype.card_congr (BoxSurvIdx.compressedEquiv hm)).trans (Fintype.card_fin _)
  · exact Fintype.card_congr (BoxSurvIdx.uncompressedEquiv hm)
/-- Total forward matrix-vector query count `s_{resketch}` for resketched multilevel recovery. -/
def resketchedForwardQueries (s : ℕ → ℕ) : ℕ :=
  (∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), s ℓ) + terminalSurvDim T N PhysIdx k
theorem resketchedForwardQueries_def (s : ℕ → ℕ) :
    resketchedForwardQueries T N PhysIdx k s =
      (∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), s ℓ) + terminalSurvDim T N PhysIdx k := by rfl
/-- Total adjoint matrix-vector query count `s_{resketch} - d_{ℓ₀}` for resketched recovery. -/
def resketchedAdjointQueries (s : ℕ → ℕ) : ℕ := ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), s ℓ
theorem resketchedAdjointQueries_def (s : ℕ → ℕ) :
    resketchedAdjointQueries T N s = ∑ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), s ℓ := by rfl
/-- Total query count `s_{carried}` (equal for `A` and `Aᴴ`) for carried multilevel recovery. -/
def carriedQueryCount (p : ℕ) (s : ℕ → ℕ) : ℕ :=
  max (terminalSurvDim T N PhysIdx k + p) ((Finset.Ico N.ℓ₀ (T.L + 1)).fold max 0 s)
theorem carriedQueryCount_def (p : ℕ) (s : ℕ → ℕ) :
    carriedQueryCount T N PhysIdx k p s =
      max (terminalSurvDim T N PhysIdx k + p) ((Finset.Ico N.ℓ₀ (T.L + 1)).fold max 0 s) := by rfl
end QueryCountsExplicit

section QueryCountsImplicit
variable {T : AdaptiveTree Box} {N : LevelNear T} {PhysIdx : T.Leaf → Type*}
  [∀ lf, Fintype (PhysIdx lf)] {k : Box → ℕ}

theorem levelNearDim_eq_nearDim (hRank : T.IsRankBounded N PhysIdx k) {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ)
    (hℓ : ℓ ≤ T.L) (b : T.partitionBoxes ℓ) :
    levelNearDim T N PhysIdx k ℓ b.1 =
      (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).nearDim b := by
  rw [levelNearDim, levelBoxPartition_nearDim]; rfl
theorem levelNearDim_add_k_add_le_of_le {p ℓ s : ℕ}
    (hs : levelMinSampleWidth T N PhysIdx k p ℓ ≤ s) {τ : Box} (hτ : τ ∈ T.levelBoxes ℓ) :
    levelNearDim T N PhysIdx k ℓ τ + k τ + p ≤ s :=
  ((Finset.fold_max_le s).mp hs).2 τ hτ
theorem levelMinSampleWidth_eq_minSampleWidth (hRank : T.IsRankBounded N PhysIdx k) (p : ℕ)
    {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    levelMinSampleWidth T N PhysIdx k p ℓ =
      (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).minSampleWidth p := by
  let P := levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ
  refine le_antisymm ((Finset.fold_max_le _).mpr ⟨Nat.zero_le _, fun τ hτ ↦ ?_⟩)
    (P.minSampleWidth_le_iff.mpr fun b hb ↦ ?_)
  · have hle := P.nearDim_add_k_add_le_of_minSampleWidth_le (p := p) le_rfl
      ((mem_levelBoxPartition_proc_iff hRank hℓ₀ hℓ
        ⟨τ, T.levelBoxes_subset_partitionBoxes ℓ hτ⟩).mpr hτ)
    rwa [← levelNearDim_eq_nearDim hRank hℓ₀ hℓ _, levelBoxPartition_k] at hle
  · rw [← levelNearDim_eq_nearDim hRank hℓ₀ hℓ b, levelBoxPartition_k]
    exact levelNearDim_add_k_add_le_of_le le_rfl
      ((mem_levelBoxPartition_proc_iff hRank hℓ₀ hℓ b).mp hb)
theorem resketchedAdjointQueries_le {s : ℕ → ℕ} {k_max c_leaf b ν p : ℕ}
    (hs : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → s ℓ ≤ (ν * max c_leaf b + 1) * k_max + p) :
    resketchedAdjointQueries T N s ≤ (T.L - N.ℓ₀ + 1) * ((ν * max c_leaf b + 1) * k_max + p) := by
  have hℓ₀ := N.ℓ₀_le
  exact (Finset.sum_le_card_nsmul _ _ _ fun ℓ hℓ ↦
    hs ℓ (Finset.mem_Ico.mp hℓ).1 (by have := (Finset.mem_Ico.mp hℓ).2; omega)).trans_eq
    (by simp only [Nat.card_Ico, smul_eq_mul]; congr 1; omega)

section Geom3
variable {k_max c_leaf b : ℕ}
  (hk_max : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, k τ ≤ k_max)
  (hLeaf : ∀ lf : T.Leaf, Fintype.card (PhysIdx lf) ≤ c_leaf * k_max)
  (hBranch : ∀ τ, ¬ T.IsLeaf τ → (T.children τ).card ≤ b)
include hk_max hLeaf hBranch

theorem levelBoxInDim_le {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L)
    {σ : Box} (hσ : σ ∈ T.partitionBoxes ℓ) :
    levelBoxInDim T PhysIdx k σ ≤ max c_leaf b * k_max := by
  have _ := hℓ; by_cases hL : T.IsLeaf σ
  · exact (levelBoxInDim_of_isLeaf T PhysIdx k hL).trans_le
      ((hLeaf ⟨σ, hL⟩).trans (Nat.mul_le_mul_right k_max (le_max_left c_leaf b)))
  · rw [levelBoxInDim_of_not_isLeaf T PhysIdx k hL]
    have hlevσ : T.lev σ = ℓ := (T.mem_partitionBoxes_iff.mp hσ).resolve_right (fun h ↦ hL h.1)
    refine (Finset.sum_le_card_nsmul _ _ k_max fun ν _ ↦ ?_).trans ?_
    · have := T.children_lev ν.2; have := T.lev_le ν.1
      exact hk_max (ℓ + 1) (by omega) (by omega) ν.1 (T.mem_levelBoxes_iff.mpr (by omega))
    · simpa [smul_eq_mul] using Nat.mul_le_mul_right k_max
        ((hBranch σ hL).trans (le_max_right c_leaf b))
theorem terminalSurvDim_le (hRank : T.IsRankBounded N PhysIdx k) :
    terminalSurvDim T N PhysIdx k ≤ (T.partitionBoxes N.ℓ₀).card * max c_leaf b * k_max := by
  rw [terminalSurvDim_eq_sum]
  refine (Finset.sum_le_card_nsmul _ _ (max c_leaf b * k_max) fun τ hτ ↦ ?_).trans_eq
    (by simp [smul_eq_mul, Nat.mul_assoc])
  have hin := levelBoxInDim_le hk_max hLeaf hBranch le_rfl N.ℓ₀_le hτ
  split_ifs with hm
  · exact (((T.isRankBounded_iff.mp hRank) N.ℓ₀ le_rfl N.ℓ₀_le τ hm).2).trans hin
  · exact hin
theorem resketchedForwardQueries_le (hRank : T.IsRankBounded N PhysIdx k) {s : ℕ → ℕ} {ν p : ℕ}
    (hs : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → s ℓ ≤ (ν * max c_leaf b + 1) * k_max + p) :
    resketchedForwardQueries T N PhysIdx k s ≤
      (T.L - N.ℓ₀ + 1) * ((ν * max c_leaf b + 1) * k_max + p) +
        (T.partitionBoxes N.ℓ₀).card * max c_leaf b * k_max :=
  Nat.add_le_add (resketchedAdjointQueries_le hs) (terminalSurvDim_le hk_max hLeaf hBranch hRank)
theorem carriedQueryCount_le (hRank : T.IsRankBounded N PhysIdx k) {s : ℕ → ℕ} {ν p : ℕ}
    (hs : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → s ℓ ≤ (ν * max c_leaf b + 1) * k_max + p) :
    carriedQueryCount T N PhysIdx k p s ≤
      max ((T.partitionBoxes N.ℓ₀).card * max c_leaf b * k_max + p)
        ((ν * max c_leaf b + 1) * k_max + p) :=
  max_le (le_max_of_le_left (Nat.add_le_add_right
    (terminalSurvDim_le hk_max hLeaf hBranch hRank) p))
    (le_max_of_le_right ((Finset.fold_max_le _).mpr ⟨Nat.zero_le _, fun ℓ hℓ ↦
      hs ℓ (Finset.mem_Ico.mp hℓ).1 (by have := (Finset.mem_Ico.mp hℓ).2; omega)⟩))

section Geom4
variable {ν : ℕ} (hNear : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, (N.near ℓ τ).card ≤ ν)
include hNear

theorem levelNearDim_le {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L)
    {τ : Box} (hτ : τ ∈ T.levelBoxes ℓ) :
    levelNearDim T N PhysIdx k ℓ τ ≤ ν * max c_leaf b * k_max := by
  have hsub := N.near_subset_partition hℓ₀ hℓ (T.levelBoxes_subset_partitionBoxes ℓ hτ)
  rw [levelNearDim]
  simpa [smul_eq_mul, Nat.mul_assoc] using (Finset.sum_le_card_nsmul _ _ _ fun σ hσ ↦
    levelBoxInDim_le hk_max hLeaf hBranch hℓ₀ hℓ (hsub hσ)).trans
      (Nat.mul_le_mul_right (max c_leaf b * k_max) (hNear ℓ hℓ₀ hℓ τ hτ))
theorem levelMinSampleWidth_le (p : ℕ) {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    levelMinSampleWidth T N PhysIdx k p ℓ ≤ (ν * max c_leaf b + 1) * k_max + p :=
  (Finset.fold_max_le _).mpr ⟨Nat.zero_le _, fun τ hτ ↦
    (Nat.add_le_add_right (Nat.add_le_add (levelNearDim_le hk_max hLeaf hBranch hNear hℓ₀ hℓ hτ)
      (hk_max ℓ hℓ₀ hℓ τ hτ)) p).trans_eq (by ring)⟩
end Geom4
end Geom3

theorem cGeom_adaptive_tree (d : ℕ) : 3 ^ d * max (2 ^ d) (2 ^ d) + 1 = 6 ^ d + 1 := by
  rw [max_self, ← mul_pow]; norm_num
theorem cGeom_quadtree : 3 ^ 2 * max (2 ^ 2) (2 ^ 2) + 1 = 37 := by norm_num
theorem cGeom_octree : 3 ^ 3 * max (2 ^ 3) (2 ^ 3) + 1 = 217 := by norm_num

section KMaxSpec
variable {k_max : ℕ} (hk_max : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, k τ ≤ k_max)
include hk_max

theorem terminalSurvDim_le_of_coarsest_eq (hcoarse : T.partitionBoxes N.ℓ₀ = T.levelBoxes N.ℓ₀) :
    terminalSurvDim T N PhysIdx k ≤ (T.partitionBoxes N.ℓ₀).card * k_max := by
  rw [terminalSurvDim_eq_sum]
  refine (Finset.sum_le_card_nsmul _ _ k_max fun τ hτ ↦ ?_).trans_eq (by simp [smul_eq_mul])
  have hm : τ ∈ T.levelBoxes N.ℓ₀ := hcoarse ▸ hτ
  rw [ite_eq_left_iff.mpr fun hn ↦ (hn hm).elim]; exact hk_max N.ℓ₀ le_rfl N.ℓ₀_le τ hm
theorem levelMinSampleWidth_le_adaptive_tree {d : ℕ}
    (hLeaf : ∀ lf : T.Leaf, Fintype.card (PhysIdx lf) ≤ 2 ^ d * k_max)
    (hBranch : ∀ τ, ¬ T.IsLeaf τ → (T.children τ).card ≤ 2 ^ d)
    (hNear : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, (N.near ℓ τ).card ≤ 3 ^ d)
    (p : ℕ) {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    levelMinSampleWidth T N PhysIdx k p ℓ ≤ (6 ^ d + 1) * k_max + p :=
  (levelMinSampleWidth_le hk_max hLeaf hBranch hNear p hℓ₀ hℓ).trans_eq
    (by rw [cGeom_adaptive_tree])
theorem levelMinSampleWidth_le_weak_binary
    (hLeaf : ∀ lf : T.Leaf, Fintype.card (PhysIdx lf) ≤ 2 * k_max)
    (hBranch : ∀ τ, ¬ T.IsLeaf τ → (T.children τ).card ≤ 2)
    (hNear : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, (N.near ℓ τ).card ≤ 1)
    (p : ℕ) {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    levelMinSampleWidth T N PhysIdx k p ℓ ≤ 3 * k_max + p :=
  (levelMinSampleWidth_le hk_max hLeaf hBranch hNear p hℓ₀ hℓ).trans_eq (by norm_num)
end KMaxSpec
end QueryCountsImplicit

/-! ### 2. Multilevel Factor $\beta$ and Uniform Oversampling Bound -/

section MultilevelBetaExplicit
variable (T : AdaptiveTree Box) (N : LevelNear T) (PhysIdx : T.Leaf → Type*)
  [∀ lf, Fintype (PhysIdx lf)] (k : Box → ℕ)

/-- Maximum one-level recovery factor across compressed boxes at level `ℓ`. -/
def levelBeta (p ℓ : ℕ) : ℝ :=
  (T.levelBoxes ℓ).fold max 0 fun τ ↦ oneLevelBetaFactor (k τ) p (levelNearDim T N PhysIdx k ℓ τ)
theorem levelBeta_def (p ℓ : ℕ) :
    levelBeta T N PhysIdx k p ℓ =
      (T.levelBoxes ℓ).fold max 0 fun τ ↦
        oneLevelBetaFactor (k τ) p (levelNearDim T N PhysIdx k ℓ τ) := by rfl
/-- Multilevel recovery factor `β = max_{ℓ₀ ≤ ℓ ≤ L} max_{τ ∈ T_ℓ} β_{τ, ℓ}`. -/
def multilevelBeta (p : ℕ) : ℝ :=
  (Finset.Ico N.ℓ₀ (T.L + 1)).fold max 0 (levelBeta T N PhysIdx k p)
theorem multilevelBeta_def (p : ℕ) :
    multilevelBeta T N PhysIdx k p =
      (Finset.Ico N.ℓ₀ (T.L + 1)).fold max 0 (levelBeta T N PhysIdx k p) := by rfl
theorem multilevelBeta_nonneg (p : ℕ) : 0 ≤ multilevelBeta T N PhysIdx k p :=
  (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
theorem levelBeta_le_multilevelBeta (p : ℕ) {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    levelBeta T N PhysIdx k p ℓ ≤ multilevelBeta T N PhysIdx k p :=
  ((Finset.fold_max_le (multilevelBeta T N PhysIdx k p)).mp le_rfl).2 ℓ
    (Finset.mem_Ico.mpr ⟨hℓ₀, Nat.lt_succ_of_le hℓ⟩)
end MultilevelBetaExplicit

section MultilevelBetaImplicit
variable {T : AdaptiveTree Box} {N : LevelNear T} {PhysIdx : T.Leaf → Type*}
  [∀ lf, Fintype (PhysIdx lf)] {k : Box → ℕ}

theorem levelBeta_eq_maxBeta (hRank : T.IsRankBounded N PhysIdx k) {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ)
    (hℓ : ℓ ≤ T.L) (p : ℕ) :
    levelBeta T N PhysIdx k p ℓ = (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).maxBeta p := by
  let P := levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ
  refine le_antisymm ((Finset.fold_max_le _).mpr ⟨P.maxBeta_nonneg p, fun τ hτ ↦ ?_⟩)
    ((P.maxBeta_le_iff ((Finset.le_fold_max 0).mpr (Or.inl le_rfl))).mpr fun b hb ↦ ?_)
  · have hle := P.betaBox_le_maxBeta p ((mem_levelBoxPartition_proc_iff hRank hℓ₀ hℓ
      ⟨τ, T.levelBoxes_subset_partitionBoxes ℓ hτ⟩).mpr hτ)
    rwa [BoxPartition.betaBox_def, levelBoxPartition_k,
      ← levelNearDim_eq_nearDim hRank hℓ₀ hℓ _] at hle
  · rw [BoxPartition.betaBox_def, levelBoxPartition_k, ← levelNearDim_eq_nearDim hRank hℓ₀ hℓ b]
    exact ((Finset.fold_max_le (levelBeta T N PhysIdx k p ℓ)).mp le_rfl).2 b.1
      ((mem_levelBoxPartition_proc_iff hRank hℓ₀ hℓ b).mp hb)
theorem maxBeta_le_multilevelBeta (hRank : T.IsRankBounded N PhysIdx k) (p : ℕ) {ℓ : ℕ}
    (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) :
    (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).maxBeta p ≤ multilevelBeta T N PhysIdx k p :=
  (levelBeta_eq_maxBeta hRank hℓ₀ hℓ p).symm.trans_le
    (levelBeta_le_multilevelBeta T N PhysIdx k p hℓ₀ hℓ)

section SubOneEq
variable (hRank : T.IsRankBounded N PhysIdx k) {p k_max : ℕ} {c_geom γ : ℝ}
  (hp : 2 ≤ p) (hk_max1 : 1 ≤ k_max)
  (hk_max : ∀ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), ∀ τ ∈ T.levelBoxes ℓ, k τ ≤ k_max)
  (hc_geom : 1 ≤ c_geom)
  (hn : ∀ ℓ ∈ Finset.Ico N.ℓ₀ (T.L + 1), ∀ τ ∈ T.levelBoxes ℓ,
    (levelNearDim T N PhysIdx k ℓ τ : ℝ) ≤ (c_geom - 1) * (k_max : ℝ))
  (hγ : 0 < γ) (hpγ : (p : ℝ) - 1 = γ * (k_max : ℝ))
include hRank hp hk_max1 hk_max hc_geom hn hγ hpγ

theorem multilevelBeta_le_of_sub_one_eq :
    multilevelBeta T N PhysIdx k p ≤
      gaussianRangeAlpha k_max p * Real.sqrt (1 + (c_geom - 1) / (1 + γ)) := by
  have _ := hk_max1
  have hRHS := mul_nonneg (gaussianRangeAlpha_nonneg k_max p)
    (Real.sqrt_nonneg (1 + (c_geom - 1) / (1 + γ)))
  refine (Finset.fold_max_le _).mpr ⟨hRHS, fun ℓ hℓ ↦
    (Finset.fold_max_le _).mpr ⟨hRHS, fun τ hτ ↦ ?_⟩⟩
  exact oneLevelBetaFactor_le_of_sub_one_eq
    ((T.isRankBounded_iff.mp hRank) ℓ (Finset.mem_Ico.mp hℓ).1
      (by have := (Finset.mem_Ico.mp hℓ).2; omega) τ hτ).1
    (hk_max ℓ hℓ τ hτ) hp hγ hpγ hc_geom (hn ℓ hℓ τ hτ)
theorem multilevelBeta_le_uniform_of_sub_one_eq :
    multilevelBeta T N PhysIdx k p ≤
      Real.sqrt (1 + (Real.exp 1 * Real.sqrt (1 / γ + 4 / 3) + Real.sqrt (1 / γ)) ^ 2) *
        Real.sqrt (1 + (c_geom - 1) / (1 + γ)) :=
  (multilevelBeta_le_of_sub_one_eq hRank hp hk_max1 hk_max hc_geom hn hγ hpγ).trans
    (mul_le_mul_of_nonneg_right (gaussianRangeAlpha_le_of_sub_one_eq hk_max1 hp hγ hpγ)
      (Real.sqrt_nonneg _))
end SubOneEq

theorem multilevelBeta_le_of_geom (hRank : T.IsRankBounded N PhysIdx k) {p k_max c_leaf b ν : ℕ}
    {γ : ℝ} (hp : 2 ≤ p) (hk_max1 : 1 ≤ k_max)
    (hk_max : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, k τ ≤ k_max)
    (hLeaf : ∀ lf : T.Leaf, Fintype.card (PhysIdx lf) ≤ c_leaf * k_max)
    (hBranch : ∀ τ, ¬ T.IsLeaf τ → (T.children τ).card ≤ b)
    (hNear : ∀ ℓ, N.ℓ₀ ≤ ℓ → ℓ ≤ T.L → ∀ τ ∈ T.levelBoxes ℓ, (N.near ℓ τ).card ≤ ν)
    (hγ : 0 < γ) (hpγ : (p : ℝ) - 1 = γ * (k_max : ℝ)) :
    let c_geom : ℝ := ((ν * max c_leaf b + 1 : ℕ) : ℝ)
    multilevelBeta T N PhysIdx k p ≤
      gaussianRangeAlpha k_max p * Real.sqrt (1 + (c_geom - 1) / (1 + γ)) :=
  multilevelBeta_le_of_sub_one_eq hRank hp hk_max1
    (fun ℓ hℓ τ hτ ↦ hk_max ℓ (Finset.mem_Ico.mp hℓ).1
      (by have := (Finset.mem_Ico.mp hℓ).2; omega) τ hτ)
    (by exact_mod_cast Nat.le_add_left 1 (ν * max c_leaf b))
    (fun ℓ hℓ τ hτ ↦ (Nat.cast_le.mpr (levelNearDim_le hk_max hLeaf hBranch hNear
      (Finset.mem_Ico.mp hℓ).1 (by have := (Finset.mem_Ico.mp hℓ).2; omega) hτ)).trans_eq
      (by push_cast; ring)) hγ hpγ
end MultilevelBetaImplicit

/-! ### 3. $\mathcal{H}^2$ Comparison Class, $\mathrm{OPT}$, and Competitor Projection -/

private lemma mul_submatrix_equiv_left {I S S' J 𝕜 : Type*} [Fintype S] [Fintype S']
    [AddCommMonoid 𝕜] [Mul 𝕜] (X : Matrix I S 𝕜) (Y : Matrix S' J 𝕜) (e : S' ≃ S) :
    X.submatrix id e * Y = X * Y.submatrix e.symm id := by
  ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  simpa only [Equiv.symm_apply_apply] using e.sum_comp fun s ↦ X i s * Y (e.symm s) j
private lemma mul_submatrix_equiv_right {I S S' J 𝕜 : Type*} [Fintype S] [Fintype S']
    [AddCommMonoid 𝕜] [Mul 𝕜] (X : Matrix I S' 𝕜) (Y : Matrix S J 𝕜) (e : S' ≃ S) :
    X * Y.submatrix e id = X.submatrix id e.symm * Y := by
  ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  simpa only [Equiv.symm_apply_apply] using e.sum_comp fun s ↦ X i (e.symm s) * Y s j
private lemma submatrix_mul_submatrix_id {I S S' J 𝕜 : Type*} [Fintype S] [Fintype S']
    [AddCommMonoid 𝕜] [Mul 𝕜] (X : Matrix I S 𝕜) (M : Matrix S J 𝕜) (e : S' ≃ S) :
    X.submatrix id e * M.submatrix e id = X * M := by rw [mul_submatrix_equiv_left]; ext; simp
private lemma submatrix_mul_submatrix_conjTranspose {I S R R' J 𝕜 : Type*} [Fintype S] [Fintype R]
    [Fintype R'] [AddCommMonoid 𝕜] [Mul 𝕜] [Star 𝕜] (X : Matrix I S 𝕜) (M : Matrix S R 𝕜)
    (Y : Matrix J R 𝕜) (e : R' ≃ R) :
    X * M.submatrix id e * (Y.submatrix id e)ᴴ = X * M * Yᴴ := by
  ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id_eq]
  exact e.sum_comp fun r ↦ (∑ s, X i s * M s r) * star (Y j r)
private lemma frobenius_norm_conjTranspose_mul_le {m n k₁ 𝕜 : Type*}
    [Fintype m] [Fintype n] [Fintype k₁] [DecidableEq k₁] [RCLike 𝕜]
    {U : Matrix m k₁ 𝕜} (hU : IsOrthonormalCols U) (Y : Matrix m n 𝕜) : ‖Uᴴ * Y‖ ≤ ‖Y‖ := by
  classical
  let P : Matrix m m 𝕜 := U * Uᴴ
  have horth : ⟪P * Y, (1 - P) * Y⟫_𝕜 = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      show (P * Y)ᴴ * ((1 - P) * Y) = Yᴴ * U * (Uᴴ * (1 - U * Uᴴ)) * Y by
        simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc],
      show Uᴴ * (1 - U * Uᴴ) = 0 by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        isOrthonormalCols_iff.mp hU, Matrix.one_mul, sub_self],
      Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  have hsum : P * Y + (1 - P) * Y = Y := by rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← hU.frobenius_norm_mul, ← Matrix.mul_assoc]
  calc ‖P * Y‖ ^ 2 ≤ ‖P * Y‖ ^ 2 + ‖(1 - P) * Y‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = ‖P * Y + (1 - P) * Y‖ ^ 2 := by
        rw [sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    _ = ‖Y‖ ^ 2 := by rw [hsum]
theorem frobenius_norm_conj_isOrthonormalCols_le {m n k₁ k₂ 𝕜 : Type*}
    [Fintype m] [Fintype n] [Fintype k₁] [DecidableEq k₁] [Fintype k₂] [DecidableEq k₂]
    [RCLike 𝕜] {U : Matrix m k₁ 𝕜} {V : Matrix n k₂ 𝕜}
    (hU : IsOrthonormalCols U) (hV : IsOrthonormalCols V) (X : Matrix m n 𝕜) :
    ‖Uᴴ * X * V‖ ≤ ‖X‖ := by
  calc ‖Uᴴ * X * V‖ = ‖Vᴴ * (Uᴴ * X)ᴴ‖ := by
        rw [← Matrix.frobenius_norm_conjTranspose, Matrix.conjTranspose_mul]
    _ ≤ ‖Uᴴ * X‖ := (frobenius_norm_conjTranspose_mul_le hV _).trans_eq
        (Matrix.frobenius_norm_conjTranspose _)
    _ ≤ ‖X‖ := frobenius_norm_conjTranspose_mul_le hU X

section BasisEquivHelpers
variable {T : AdaptiveTree Box} {PhysIdx : T.Leaf → Type*} [∀ lf, Fintype (PhysIdx lf)]
  [∀ lf, DecidableEq (PhysIdx lf)] {k : Box → ℕ} {R₁ R₂ : Box → Type*}
  [∀ τ, Fintype (R₁ τ)] [∀ τ, DecidableEq (R₁ τ)] [∀ τ, Fintype (R₂ τ)]
  [∀ τ, DecidableEq (R₂ τ)] {𝕜 : Type*} [RCLike 𝕜]

private def levelResEquiv (e : ∀ τ, R₁ τ ≃ R₂ τ) (ℓ : ℕ) :
    LevelResIdx T R₁ ℓ ≃ LevelResIdx T R₂ ℓ :=
  Equiv.sigmaCongrRight fun τ ↦
    ⟨fun ⟨h, r⟩ ↦ ⟨h, e τ.1 r⟩, fun ⟨h, r⟩ ↦ ⟨h, (e τ.1).symm r⟩,
     fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
private lemma calU_eq_of_U_S_eq (B₁ : NestedBases T PhysIdx k R₁ 𝕜)
    (B₂ : NestedBases T PhysIdx k R₂ 𝕜) (hUS : B₁.U_S = B₂.U_S) (τ : Box) :
    B₁.calU τ = B₂.calU τ := by
  induction hd : T.L - T.lev τ using Nat.strong_induction_on generalizing τ with
  | _ d ih =>
    by_cases hL : T.IsLeaf τ
    · rw [B₁.calU_of_isLeaf hL, B₂.calU_of_isLeaf hL]
    · rw [B₁.calU_of_not_isLeaf hL, B₂.calU_of_not_isLeaf hL]; congr 2; funext ⟨ν, hν⟩
      have := T.children_lev hν; have := T.lev_le ν
      rw [B₁.calUS_def, B₂.calUS_def, ih (T.L - T.lev ν) (by omega) ν rfl, hUS]
private lemma calUS_level_eq_of_U_S_eq (B₁ : NestedBases T PhysIdx k R₁ 𝕜)
    (B₂ : NestedBases T PhysIdx k R₂ 𝕜) (hUS : B₁.U_S = B₂.U_S) (ℓ : ℕ) :
    B₁.calUS_level ℓ = B₂.calUS_level ℓ := by
  rw [B₁.calUS_level_eq_blockDiagonal', B₂.calUS_level_eq_blockDiagonal']
  congr 2; funext ⟨τ, _⟩; by_cases hm : τ ∈ T.levelBoxes ℓ
  · rw [B₁.calUS_submatrix_compressed hm, B₂.calUS_submatrix_compressed hm,
      B₁.calUS_def, B₂.calUS_def, calU_eq_of_U_S_eq B₁ B₂ hUS, hUS]
  · rw [B₁.boxSurvFactorU_of_not_mem hm, B₂.boxSurvFactorU_of_not_mem hm,
      calU_eq_of_U_S_eq B₁ B₂ hUS]
private lemma calUR_level_submatrix_of_U_R_eq (B₁ : NestedBases T PhysIdx k R₁ 𝕜)
    (B₂ : NestedBases T PhysIdx k R₂ 𝕜) (hUS : B₁.U_S = B₂.U_S) (e : ∀ τ, R₁ τ ≃ R₂ τ)
    (hUR : ∀ τ, B₁.U_R τ = (B₂.U_R τ).submatrix id (e τ)) (ℓ : ℕ) :
    B₁.calUR_level ℓ = (B₂.calUR_level ℓ).submatrix id (levelResEquiv e ℓ) := by
  rw [B₁.calUR_level_eq_blockDiagonal', B₂.calUR_level_eq_blockDiagonal']
  ext p ⟨τ, ⟨hτm, r⟩⟩
  simp only [Matrix.submatrix_apply, levelResEquiv, Equiv.sigmaCongrRight_apply, id_eq]
  obtain ⟨σ, i⟩ := (T.levelPhysEquiv PhysIdx ℓ).symm p
  rcases eq_or_ne σ τ with rfl | hne
  · rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq,
      B₁.calUR_submatrix_compressed hτm, B₂.calUR_submatrix_compressed hτm]
    simp only [Matrix.submatrix_apply, Equiv.refl_apply, BoxResIdx.compressedEquiv_apply,
      B₁.calUR_def, B₂.calUR_def, calU_eq_of_U_S_eq B₁ B₂ hUS, hUR, Matrix.mul_apply, id_eq]; rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply_ne _ _ _ hne]
end BasisEquivHelpers

namespace AdaptiveTree

section Explicit
variable (T : AdaptiveTree Box) (N : LevelNear T) (PhysIdx : T.Leaf → Type*)
  [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)] (k : Box → ℕ)

/-- Comparison class $\mathcal{H}^2$ of matrices represented by nested orthonormal box bases of
ranks at most `k` and arbitrary stored coefficient blocks. -/
def H2Class (𝕜 : Type*) [RCLike 𝕜] :
    Set (Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :=
  {Ā | ∃ (k' r : Box → ℕ) (B_bar : NestedBases T PhysIdx k' (fun τ ↦ Fin (r τ)) 𝕜)
      (C_bar : StoredH2Coeffs T N PhysIdx k' (fun τ ↦ Fin (r τ)) 𝕜),
    (∀ τ, k' τ ≤ k τ) ∧ B_bar.IsOrthonormal N.ℓ₀ ∧ Ā = B_bar.assembledH2 N C_bar}
theorem zero_mem_h2Class (𝕜 : Type*) [RCLike 𝕜] :
    (0 : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) ∈
      T.H2Class N PhysIdx k 𝕜 := by
  let B₀ : NestedBases T PhysIdx (fun _ ↦ 0) (fun _ ↦ Fin 0) 𝕜 :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
  let C₀ : StoredH2Coeffs T N PhysIdx (fun _ ↦ 0) (fun _ ↦ Fin 0) 𝕜 :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, 0⟩
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, B₀, C₀, fun _ ↦ Nat.zero_le _, fun τ _ ↦ ?_, ?_⟩
  · refine ⟨?_, ?_⟩ <;> { rw [isOrthonormalCols_iff]; ext (i | i) <;> exact Fin.elim0 i }
  · rw [B₀.assembledH2_def, show C₀.C_term = 0 from rfl]
    have hZ : ∀ ℓ, B₀.levelZeroSSMatrix ℓ (C₀.levelSR ℓ) (C₀.levelRS ℓ) (C₀.levelRR ℓ) = 0 :=
      fun ℓ ↦ by rw [B₀.levelZeroSSMatrix_expand,
        show C₀.levelSR ℓ = 0 by ext _ ⟨_, ⟨_, r⟩⟩; exact Fin.elim0 r,
        show C₀.levelRS ℓ = 0 by ext ⟨_, ⟨_, r⟩⟩ _; exact Fin.elim0 r,
        show C₀.levelRR ℓ = 0 by ext ⟨_, ⟨_, r⟩⟩ _; exact Fin.elim0 r]; simp
    simp [hZ]

section Opt
variable {𝕜 : Type*} [RCLike 𝕜]
/-- Best Frobenius approximation error `OPT(A) = inf_{Ā ∈ H^2} ‖A - Ā‖_F`. -/
def h2Opt (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) : ℝ :=
  sInf ((fun Ā ↦ ‖A - Ā‖) '' T.H2Class N PhysIdx k 𝕜)
theorem h2Opt_def (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    T.h2Opt N PhysIdx k A = sInf ((fun Ā ↦ ‖A - Ā‖) '' T.H2Class N PhysIdx k 𝕜) := by rfl
theorem h2Opt_nonneg (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    0 ≤ T.h2Opt N PhysIdx k A := Real.sInf_nonneg fun _ ⟨_, _, hrfl⟩ ↦ hrfl ▸ norm_nonneg _
theorem h2Opt_le_of_mem (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜)
    {Ā : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜}
    (hĀ : Ā ∈ T.H2Class N PhysIdx k 𝕜) : T.h2Opt N PhysIdx k A ≤ ‖A - Ā‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, hrfl⟩ ↦ hrfl ▸ norm_nonneg _⟩ ⟨Ā, hĀ, rfl⟩
theorem le_h2Opt_iff (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) {c : ℝ} :
    c ≤ T.h2Opt N PhysIdx k A ↔ ∀ Ā ∈ T.H2Class N PhysIdx k 𝕜, c ≤ ‖A - Ā‖ :=
  ⟨fun h _ hĀ ↦ h.trans (T.h2Opt_le_of_mem N PhysIdx k A hĀ), fun h ↦
    le_csInf ⟨‖A - 0‖, ⟨0, T.zero_mem_h2Class N PhysIdx k 𝕜, rfl⟩⟩ fun _ ⟨Ā, hĀ, hEq⟩ ↦
      hEq ▸ h Ā hĀ⟩
end Opt
end Explicit

section Implicit
variable {T : AdaptiveTree Box} {N : LevelNear T} {PhysIdx : T.Leaf → Type*}
  [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)] {k : Box → ℕ}

theorem assembledH2_mem_h2Class {k' : Box → ℕ} {ResIdx' : Box → Type*}
    [∀ τ, Fintype (ResIdx' τ)] [∀ τ, DecidableEq (ResIdx' τ)] {𝕜 : Type*} [RCLike 𝕜]
    (B_bar : NestedBases T PhysIdx k' ResIdx' 𝕜)
    (C_bar : StoredH2Coeffs T N PhysIdx k' ResIdx' 𝕜)
    (hk' : ∀ τ, k' τ ≤ k τ) (hOrth : B_bar.IsOrthonormal N.ℓ₀) :
    B_bar.assembledH2 N C_bar ∈ T.H2Class N PhysIdx k 𝕜 := by
  let r : Box → ℕ := fun τ ↦ Fintype.card (ResIdx' τ)
  let e : ∀ τ, Fin (r τ) ≃ ResIdx' τ := fun τ ↦ (Fintype.equivFin (ResIdx' τ)).symm
  let B_fin : NestedBases T PhysIdx k' (fun τ ↦ Fin (r τ)) 𝕜 :=
    ⟨B_bar.U_S, fun τ ↦ (B_bar.U_R τ).submatrix id (e τ),
     B_bar.V_S, fun τ ↦ (B_bar.V_R τ).submatrix id (e τ)⟩
  let C_fin : StoredH2Coeffs T N PhysIdx k' (fun τ ↦ Fin (r τ)) 𝕜 :=
    ⟨fun ρ σ ↦ (C_bar.C_SR ρ σ).submatrix id (e σ),
     fun ρ σ ↦ (C_bar.C_RS ρ σ).submatrix (e ρ) id,
     fun ρ σ ↦ (C_bar.C_RR ρ σ).submatrix (e ρ) (e σ),
     fun ρ lf ↦ (C_bar.C_coarse ρ lf).submatrix (e ρ) id,
     fun lf σ ↦ (C_bar.C_fine lf σ).submatrix id (e σ), C_bar.C_term⟩
  have hcalUS := calUS_level_eq_of_U_S_eq B_fin B_bar rfl
  have hcalVS (ℓ : ℕ) : B_fin.calVS_level ℓ = B_bar.calVS_level ℓ :=
    calUS_level_eq_of_U_S_eq B_fin.swap B_bar.swap rfl ℓ
  have hcalUR := calUR_level_submatrix_of_U_R_eq B_fin B_bar rfl e (fun _ ↦ rfl)
  have hcalVR (ℓ : ℕ) :
      B_fin.calVR_level ℓ = (B_bar.calVR_level ℓ).submatrix id (levelResEquiv e ℓ) :=
    calUR_level_submatrix_of_U_R_eq B_fin.swap B_bar.swap rfl e (fun _ ↦ rfl) ℓ
  refine ⟨k', r, B_fin, C_fin, hk', fun τ hτ ↦ ⟨?_, ?_⟩, ?_⟩
  · exact (show B_fin.U_loc τ = (B_bar.U_loc τ).submatrix (Equiv.refl _)
      (Equiv.sumCongr (Equiv.refl _) (e τ)) by ext i (s | r') <;> rfl) ▸
      (hOrth τ hτ).1.submatrix_equiv _ _
  · exact (show B_fin.V_loc τ = (B_bar.V_loc τ).submatrix (Equiv.refl _)
      (Equiv.sumCongr (Equiv.refl _) (e τ)) by ext i (s | r') <;> rfl) ▸
      (hOrth τ hτ).2.submatrix_equiv _ _
  · rw [B_bar.assembledH2_def, B_fin.assembledH2_def, hcalUS, hcalVS]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    rw [B_fin.levelZeroSSMatrix_expand, B_bar.levelZeroSSMatrix_expand, hcalUS, hcalVS,
      hcalUR, hcalVR,
      show C_fin.levelSR ℓ = (C_bar.levelSR ℓ).submatrix id (levelResEquiv e ℓ) by
        ext ⟨_, s⟩ ⟨_, _, _⟩; cases s <;> simp [C_fin, levelResEquiv, StoredH2Coeffs.levelSR],
      show C_fin.levelRS ℓ = (C_bar.levelRS ℓ).submatrix (levelResEquiv e ℓ) id by
        ext ⟨_, _, _⟩ ⟨_, s⟩; cases s <;> simp [C_fin, levelResEquiv, StoredH2Coeffs.levelRS],
      show C_fin.levelRR ℓ = ((C_bar.levelRR ℓ).submatrix id
        (levelResEquiv e ℓ)).submatrix (levelResEquiv e ℓ) id by
        ext ⟨_, _, _⟩ ⟨_, _, _⟩; simp [C_fin, levelResEquiv, StoredH2Coeffs.levelRR],
      submatrix_mul_submatrix_conjTranspose, submatrix_mul_submatrix_id,
      submatrix_mul_submatrix_id, submatrix_mul_submatrix_conjTranspose]
end Implicit
end AdaptiveTree

section Projection
variable {T : AdaptiveTree Box} {N : LevelNear T} {PhysIdx : T.Leaf → Type*}
  [∀ lf, Fintype (PhysIdx lf)] [∀ lf, DecidableEq (PhysIdx lf)] {k : Box → ℕ}
  {ResIdx : Box → Type*} [∀ τ, Fintype (ResIdx τ)] [∀ τ, DecidableEq (ResIdx τ)]
  {𝕜 : Type*} [RCLike 𝕜]

theorem incomingCore_sub_le (B : NestedBases T PhysIdx k ResIdx 𝕜) {ℓ : ℕ}
    (hOrth : B.IsOrthonormal (ℓ + 1))
    (A Ā : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    ‖B.incomingCore ℓ A - B.incomingCore ℓ Ā‖ ≤ ‖A - Ā‖ := by
  rw [B.incomingCore_def, B.incomingCore_def, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact frobenius_norm_conj_isOrthonormalCols_le
    (B.isOrthonormalCols_calU_level hOrth le_rfl)
    (B.swap.isOrthonormalCols_calU_level hOrth.swap le_rfl) (A - Ā)
private lemma boxSubblock_levelZeroSSMatrix_eq_zero_of_not_near {k' : Box → ℕ}
    {ResIdx' : Box → Type*} [∀ τ, Fintype (ResIdx' τ)] [∀ τ, DecidableEq (ResIdx' τ)]
    (B_bar : NestedBases T PhysIdx k' ResIdx' 𝕜)
    (C_bar : StoredH2Coeffs T N PhysIdx k' ResIdx' 𝕜) (hNest : N.IsNestedNear)
    {ℓ j : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓj : ℓ ≤ j) (hjL : j ≤ T.L)
    {b c : T.partitionBoxes ℓ} (hfar : c.1 ∉ N.near ℓ b.1) :
    boxSubblock (B_bar.levelZeroSSMatrix j (C_bar.levelSR j) (C_bar.levelRS j) (C_bar.levelRR j))
      b.1 c.1 = 0 := by
  ext p q; rw [boxSubblock_apply, Matrix.zero_apply]
  let x := T.boxPhysIncl b.1 p; let y := T.boxPhysIncl c.1 q
  let τ_j := T.ancestorAt j x.1.1; let σ_j := T.ancestorAt j y.1.1
  have hnear_j : T.ancestorAt j y.1.1 ∉ N.near j (T.ancestorAt j x.1.1) := by
    have hnot : (x, y) ∉ N.physNearMask PhysIdx j := fun hm ↦
      (N.mem_physNearMask_boxPhysIncl_iff b.2 c.2 p q).not.mpr hfar
        (N.physNearMask_antitone PhysIdx hNest hℓ₀ hℓj hjL hm)
    simpa [N.mem_physNearMask_iff] using hnot
  have hτ_j := T.ancestorAt_leaf_mem_partitionBoxes j x.1
  have hσ_j := T.ancestorAt_leaf_mem_partitionBoxes j y.1
  change boxSubblock (B_bar.levelZeroSSMatrix j (C_bar.levelSR j) (C_bar.levelRS j)
    (C_bar.levelRR j)) τ_j σ_j ⟨⟨x.1, T.mem_descLeaves_ancestorAt_leaf j x.1⟩, x.2⟩
    ⟨⟨y.1, T.mem_descLeaves_ancestorAt_leaf j y.1⟩, y.2⟩ = 0
  rw [B_bar.boxSubblock_levelZeroSSMatrix hτ_j hσ_j,
    show (C_bar.levelSR j).submatrix _ _ = 0 by
      ext (⟨_, _⟩ | ⟨_, _⟩) ⟨_, _⟩ <;> simp [StoredH2Coeffs.levelSR, hnear_j],
    show (C_bar.levelRS j).submatrix _ _ = 0 by
      ext ⟨_, _⟩ (⟨_, _⟩ | ⟨_, _⟩) <;> simp [StoredH2Coeffs.levelRS, hnear_j],
    show (C_bar.levelRR j).submatrix _ _ = 0 by
      ext ⟨_, _⟩ ⟨_, _⟩; simp [StoredH2Coeffs.levelRR, hnear_j]]
  simp
theorem incomingCore_mem_oneLevelClass (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (hRank : T.IsRankBounded N PhysIdx k) (hNest : N.IsNestedNear)
    {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L)
    {Ā : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜}
    (hĀ : Ā ∈ T.H2Class N PhysIdx k 𝕜) :
    B.incomingCore ℓ Ā ∈ (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).OneLevelClass 𝕜 := by
  rcases hĀ with ⟨k', r, B_bar, C_bar, hk', _, rfl⟩
  let P_ℓ := levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ
  let Z : ℕ → Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜 :=
    fun j ↦ B_bar.levelZeroSSMatrix j (C_bar.levelSR j) (C_bar.levelRS j) (C_bar.levelRR j)
  obtain ⟨TU, hTU⟩ := B_bar.exists_calUS_factor_of_le hℓ₀
  obtain ⟨TV, hTV⟩ := B_bar.exists_calVS_factor_of_le hℓ₀
  choose C_j hC_j using (fun j : ℕ ↦ if hj : j < ℓ then
    ⟨_, fun _ ↦ (B_bar.exists_surv_core_of_calU_completed_lt hj _).choose_spec⟩
    else ⟨0, fun h ↦ absurd h hj⟩ :
    ∀ j, ∃ C_j, j < ℓ → Z j = B_bar.calUS_level ℓ * C_j * (B_bar.calVS_level ℓ)ᴴ)
  let C_sum := TU * C_bar.C_term * TVᴴ + ∑ j ∈ Finset.Ico N.ℓ₀ ℓ, C_j j
  have hcoarse_eq : B_bar.calUS_level N.ℓ₀ * C_bar.C_term * (B_bar.calVS_level N.ℓ₀)ᴴ +
      ∑ j ∈ Finset.Ico N.ℓ₀ ℓ, Z j = B_bar.calUS_level ℓ * C_sum * (B_bar.calVS_level ℓ)ᴴ := by
    rw [hTU, hTV, Finset.sum_congr rfl fun j hj ↦ hC_j j (Finset.mem_Ico.mp hj).2,
      ← Matrix.sum_mul, ← Matrix.mul_sum]
    simp only [C_sum, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hfar_block : ∀ (b c : T.partitionBoxes ℓ), c ∉ P_ℓ.near b →
      P_ℓ.boxBlock (B.incomingCore ℓ (B_bar.assembledH2 N C_bar)) b c =
        ((B.calU b.1)ᴴ * (B_bar.calU b.1 * B_bar.boxSurvFactorU ℓ b.1)) *
          C_sum.submatrix (fun i ↦ ⟨b, i⟩) (fun j ↦ ⟨c, j⟩) *
          ((B.calV c.1)ᴴ * (B_bar.calV c.1 * B_bar.boxSurvFactorV ℓ c.1))ᴴ := by
    intro b c hfar
    have hfar' : c.1 ∉ N.near ℓ b.1 :=
      mt (mem_levelBoxPartition_near_iff hRank hℓ₀ hℓ b c).mpr hfar
    have hbox_in : P_ℓ.boxBlock (B.incomingCore ℓ (B_bar.assembledH2 N C_bar)) b c =
        (B.calU b.1)ᴴ * boxSubblock (B_bar.assembledH2 N C_bar) b.1 c.1 * B.calV c.1 := by
      rw [P_ℓ.boxBlock_def, B.incomingCore_def, B.calU_level_def, B.calV_level_def]
      exact levelInner_blockDiagonal'_submatrix _ _ _ b c
    have hfine_zero : boxSubblock (∑ j ∈ Finset.Ico ℓ (T.L + 1), Z j) b.1 c.1 = 0 := by
      ext p q; rw [boxSubblock_apply, Matrix.sum_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun j hj ↦ congrFun (congrFun
        (boxSubblock_levelZeroSSMatrix_eq_zero_of_not_near B_bar C_bar hNest hℓ₀
          (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega) hfar') p) q
    have hsurv_sub :
        boxSubblock (B_bar.calUS_level ℓ * C_sum * (B_bar.calVS_level ℓ)ᴴ) b.1 c.1 =
          (B_bar.calU b.1 * B_bar.boxSurvFactorU ℓ b.1) *
            C_sum.submatrix (fun i ↦ ⟨b, i⟩) (fun j ↦ ⟨c, j⟩) *
            (B_bar.calV c.1 * B_bar.boxSurvFactorV ℓ c.1)ᴴ := by
      rw [B_bar.calUS_level_eq_blockDiagonal', B_bar.calVS_level_def,
        B_bar.swap.calUS_level_eq_blockDiagonal']
      exact boxSubblock_level_blockDiagonal' _ _ C_sum b.2 c.2
    rw [hbox_in, B_bar.assembledH2_def,
      ← Finset.sum_Ico_consecutive Z hℓ₀ (by omega : ℓ ≤ T.L + 1), ← add_assoc,
      hcoarse_eq, boxSubblock_add, hfine_zero, add_zero, hsurv_sub]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine P_ℓ.mem_oneLevelClass_of_far_row_col_factor (fun b ↦ k' b.1)
    (fun b _ ↦ by dsimp only [P_ℓ]; rw [levelBoxPartition_k]; exact hk' b.1)
    (fun b ↦ (B.calU b.1.1)ᴴ * B_bar.calUS b.1.1) (fun c ↦ (B.calV c.1.1)ᴴ * B_bar.calVS c.1.1)
    (fun b c hfar ↦ ?_) (fun b c hfar ↦ ?_)
  · have hm := (mem_levelBoxPartition_proc_iff hRank hℓ₀ hℓ b.1).mp b.2
    refine ⟨(C_sum.submatrix (fun i ↦ ⟨b.1, i⟩) (fun j ↦ ⟨c, j⟩) *
      ((B.calV c.1)ᴴ * (B_bar.calV c.1 * B_bar.boxSurvFactorV ℓ c.1))ᴴ).submatrix
      (BoxSurvIdx.compressedEquiv hm).symm id, ?_⟩
    rw [hfar_block b.1 c hfar, B_bar.calUS_submatrix_compressed hm, Equiv.coe_refl,
      Matrix.mul_assoc, Matrix.mul_assoc, mul_submatrix_equiv_left (B_bar.calUS b.1.1),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  · have hm := (mem_levelBoxPartition_proc_iff hRank hℓ₀ hℓ c.1).mp c.2
    have hV : B_bar.calV c.1.1 * B_bar.boxSurvFactorV ℓ c.1.1 =
        (B_bar.calVS c.1.1).submatrix (Equiv.refl _) (BoxSurvIdx.compressedEquiv hm) :=
      B_bar.swap.calUS_submatrix_compressed hm
    refine ⟨(((B.calU b.1)ᴴ * (B_bar.calU b.1 * B_bar.boxSurvFactorU ℓ b.1)) *
      C_sum.submatrix (fun i ↦ ⟨b, i⟩) (fun j ↦ ⟨c.1, j⟩)).submatrix id
      (BoxSurvIdx.compressedEquiv hm).symm, ?_⟩
    rw [hfar_block b c.1 hfar, hV, Equiv.coe_refl, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_submatrix, ← Matrix.mul_assoc,
      mul_submatrix_equiv_right _ (B_bar.calVS c.1.1)ᴴ, Matrix.mul_assoc]
    simp [Matrix.conjTranspose_mul]
theorem oneLevelOpt_incomingCore_le_h2Opt (B : NestedBases T PhysIdx k ResIdx 𝕜)
    (hRank : T.IsRankBounded N PhysIdx k) (hNest : N.IsNestedNear)
    {ℓ : ℕ} (hℓ₀ : N.ℓ₀ ≤ ℓ) (hℓ : ℓ ≤ T.L) (hOrth : B.IsOrthonormal (ℓ + 1))
    (A : Matrix (T.TotalPhysIdx PhysIdx) (T.TotalPhysIdx PhysIdx) 𝕜) :
    (levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).oneLevelOpt (B.incomingCore ℓ A) ≤
      T.h2Opt N PhysIdx k A := by
  rw [T.le_h2Opt_iff N PhysIdx k A]; intro _ hĀ
  exact ((levelBoxPartition T N PhysIdx k hRank hℓ₀ hℓ).oneLevelOpt_le_of_mem
    (B.incomingCore ℓ A) (incomingCore_mem_oneLevelClass B hRank hNest hℓ₀ hℓ hĀ)).trans
    (incomingCore_sub_le B hOrth A _)
end Projection

end Papers.arxiv_2610_04574
