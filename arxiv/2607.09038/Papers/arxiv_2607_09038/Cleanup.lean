module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Marena Richter, "Optimal
   Metric Distortion for Learning-Augmented Matching on the Line", arXiv:2607.09038,
   https://arxiv.org/abs/2607.09038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09038.OrderRecovery

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# OrderMatch with Reserved Outliers, Cleanup Reduction, and Distortion Bound

Formalization of Algorithm 1 (`alg:reserved-outliers`), the cleanup reduction (`prop:cleanup`,
`claim:block-counts`), exterior dominance (`claim:exterior-dominance`), and the optimal
prediction-free distortion theorem (`thm:reserved-outliers`) from Section 3 (`sec:line`) and
Appendix C (`app:order-match`, lines 921–1141) of Hastings and Richter, *Optimal Metric Distortion
for Learning-Augmented Matching on the Line* (`arXiv:2607.09038`).

## Main definitions

* `IsOrderMatchWithReservedOutliers`: characterization of matchings output by Algorithm 1
  (`alg:reserved-outliers`).
* `optInlierAgents`: the set `A^*_in = {a ∈ A : M^*(a) ∈ B_in}`.
* `IsInternal`: internal assignments (`Definition`, line 383).
* `agentBlock`, `itemBlock`, `leftSide`, `rightSide`, `rightDefects`, `leftDefects`,
  `rightPartners`, `leftPartners`: block and defect structures for `prop:cleanup`.

## Main results

* `block_counts_initial`, `block_counts_right_defect_swap`, `block_counts_left_defect_swap`:
  availability of swap partners and invariant preservation (`claim:block-counts`).
* `cleanup_matching_exists`: existence of canonical matching `M̃` agreeing on `A_res` with
  `cost_k(M, d) ≤ cost_k(M̃, d)` and all `A^*_in → B_in` assignments internal (`prop:cleanup`).
* `exterior_dominance_right`, `exterior_dominance_left`: exterior item dominance
  (`claim:exterior-dominance`).
* `reserved_outliers_distortion_le_three`: every matching returned by Algorithm 1 has worst-case
  top-`k` distortion at most `3` (`thm:reserved-outliers`).
-/

public section

namespace Papers.arxiv_2607_09038

open scoped ENNReal
open Cslib.GameTheory.RandomAssignment (Profile)
open Cslib.Algorithms.Lean.StableMatching (Matching)

variable {n : ℕ}

/-! ### Algorithm 1 (`alg:reserved-outliers`) and internal assignments -/

/-- Specification of Algorithm 1 (`alg:reserved-outliers`, *OrderMatch with Reserved Outliers*):
`M` maps `A_res` bijectively onto `B_out = outlierSet σ`, and matches `A \ A_res` assortatively
to `B_in = inlierSet σ` according to `π_A` and `π_B` (breaking ties among agents with the same
top-choice item arbitrarily). -/
@[expose] def IsOrderMatchWithReservedOutliers (σ : Profile n) (hn : 0 < n)
    (A_res : Finset (Fin n)) (M : Matching n) : Prop :=
  let πB := recoverItemOrder σ hn
  let πA := recoverWeakAgentOrder σ πB
  (∀ a : Fin n, a ∈ A_res ↔ M a ∈ outlierSet σ) ∧
  ∀ a₁ a₂ : Fin n, a₁ ∉ A_res → a₂ ∉ A_res → πA.Prefers a₁ a₂ →
    πB.idxOf (M a₁) < πB.idxOf (M a₂)

/-- The set `A^*_in = {a ∈ A : M^*(a) ∈ B_in}` of agents matched to inliers by `M^*`. -/
noncomputable def optInlierAgents (d : LineMetric n) (σ : Profile n) : Finset (Fin n) :=
  Finset.univ.filter fun a ↦ assortativeMatching d a ∈ inlierSet σ

theorem mem_optInlierAgents_iff {d : LineMetric n} {σ : Profile n} {a : Fin n} :
    a ∈ optInlierAgents d σ ↔ assortativeMatching d a ∈ inlierSet σ := by
  simp [optInlierAgents]

@[simp] theorem optInlierAgents_reflect (d : LineMetric n) (σ : Profile n) :
    optInlierAgents d.reflect σ = optInlierAgents d σ := by
  ext a
  simp [optInlierAgents]

/-- **Definition (line 383)**: Given a matching `M`, the assignment of `M(a)` to `a` is *internal*
if, writing `a' = (M^*)⁻¹(M(a))`, both `a` and `a'` lie in `A^*_in` and share the same top-choice
item. -/
@[expose] def IsInternal (d : LineMetric n) (σ : Profile n) (M : Matching n) (a : Fin n) : Prop :=
  let a' := (assortativeMatching d).symm (M a)
  a ∈ optInlierAgents d σ ∧ a' ∈ optInlierAgents d σ ∧ topChoice σ a = topChoice σ a'

@[simp] theorem isInternal_reflect_iff (d : LineMetric n) (σ : Profile n) (M : Matching n)
    (a : Fin n) : IsInternal d.reflect σ M a ↔ IsInternal d σ M a := by
  simp [IsInternal]

/-! ### Top-choice blocks, defects, and swap partners (`claim:block-counts`) -/

section CleanupBlocks

/-- Top-choice block `A_g = {a ∈ A^*_in : top_a(B) = g}` indexed by top-choice item `g`. -/
noncomputable def agentBlock (d : LineMetric n) (σ : Profile n) (g : Fin n) : Finset (Fin n) :=
  (optInlierAgents d σ).filter fun a ↦ topChoice σ a = g

/-- Item block `B_g = M^*(A_g)` paired with block `A_g` by `M^*`. -/
noncomputable def itemBlock (d : LineMetric n) (σ : Profile n) (g : Fin n) : Finset (Fin n) :=
  (agentBlock d σ g).image (assortativeMatching d)

/-- The top-choice item block index of item `b` under `M^*`, i.e., `top_{(M^*)⁻¹(b)}(B)`. -/
noncomputable def blockOfItem (d : LineMetric n) (σ : Profile n) (b : Fin n) : Fin n :=
  topChoice σ ((assortativeMatching d).symm b)

theorem mem_agentBlock_iff {d : LineMetric n} {σ : Profile n} {g a : Fin n} :
    a ∈ agentBlock d σ g ↔ a ∈ optInlierAgents d σ ∧ topChoice σ a = g := by
  simp [agentBlock]

theorem mem_itemBlock_iff {d : LineMetric n} {σ : Profile n} {g b : Fin n} :
    b ∈ itemBlock d σ g ↔ b ∈ inlierSet σ ∧ blockOfItem d σ b = g := by
  simp only [itemBlock, Finset.mem_image, mem_agentBlock_iff, mem_optInlierAgents_iff, blockOfItem]
  constructor
  · rintro ⟨a, ⟨ha, htop⟩, rfl⟩
    simpa using ⟨ha, htop⟩
  · rintro ⟨hb, htop⟩
    exact ⟨(assortativeMatching d).symm b, ⟨by simpa using hb, htop⟩, by simp⟩

theorem card_itemBlock_eq_card_agentBlock (d : LineMetric n) (σ : Profile n) (g : Fin n) :
    (itemBlock d σ g).card = (agentBlock d σ g).card :=
  Finset.card_image_of_injective _ (assortativeMatching d).injective

/-- Left exterior agent: outside `A^*_in`, with `M^*(a) < b_ℓ`. -/
@[expose] def IsLeftExterior (d : LineMetric n) (σ : Profile n) (hn : 0 < n) (a : Fin n) : Prop :=
  a ∉ optInlierAgents d σ ∧
    d.itemPos (assortativeMatching d a) < d.itemPos (leftExtreme d σ hn)

/-- Right exterior agent: outside `A^*_in`, with `b_r < M^*(a)`. -/
@[expose] def IsRightExterior (d : LineMetric n) (σ : Profile n) (hn : 0 < n) (a : Fin n) : Prop :=
  a ∉ optInlierAgents d σ ∧
    d.itemPos (rightExtreme d σ hn) < d.itemPos (assortativeMatching d a)

/-- Mutable agents strictly to the left of block `A_g` (`L_g`). -/
noncomputable def leftSide (d : LineMetric n) (σ : Profile n) (hn : 0 < n)
    (A_res : Finset (Fin n)) (g : Fin n) : Finset (Fin n) := by
  classical
  exact (Finset.univ \ A_res).filter fun a ↦
    IsLeftExterior d σ hn a ∨
      (a ∈ optInlierAgents d σ ∧ d.itemPos (topChoice σ a) < d.itemPos g)

/-- Mutable agents strictly to the right of block `A_g` (`R_g`). -/
noncomputable def rightSide (d : LineMetric n) (σ : Profile n) (hn : 0 < n)
    (A_res : Finset (Fin n)) (g : Fin n) : Finset (Fin n) := by
  classical
  exact (Finset.univ \ A_res).filter fun a ↦
    IsRightExterior d σ hn a ∨
      (a ∈ optInlierAgents d σ ∧ d.itemPos g < d.itemPos (topChoice σ a))

/-- Right-defects `D_g^+(N)` in block `A_g`. -/
noncomputable def rightDefects (d : LineMetric n) (σ : Profile n) (A_res : Finset (Fin n))
    (N : Matching n) (g : Fin n) : Finset (Fin n) := by
  classical
  exact (agentBlock d σ g \ A_res).filter fun a ↦
    N a ∈ inlierSet σ ∧ d.itemPos g < d.itemPos (blockOfItem d σ (N a))

/-- Left-defects `D_g^-(N)` in block `A_g`. -/
noncomputable def leftDefects (d : LineMetric n) (σ : Profile n) (A_res : Finset (Fin n))
    (N : Matching n) (g : Fin n) : Finset (Fin n) := by
  classical
  exact (agentBlock d σ g \ A_res).filter fun a ↦
    N a ∈ inlierSet σ ∧ d.itemPos (blockOfItem d σ (N a)) < d.itemPos g

/-- Available swap partners `P_g(N)` for type-(i) right-defect swaps in block `A_g`. -/
noncomputable def rightPartners (d : LineMetric n) (σ : Profile n) (hn : 0 < n)
    (A_res : Finset (Fin n)) (N : Matching n) (g : Fin n) : Finset (Fin n) := by
  classical
  exact (leftSide d σ hn A_res g).filter fun a ↦ N a ∈ itemBlock d σ g

/-- Available swap partners `Q_g(N)` for type-(ii) left-defect swaps in block `A_g`. -/
noncomputable def leftPartners (d : LineMetric n) (σ : Profile n) (hn : 0 < n)
    (A_res : Finset (Fin n)) (N : Matching n) (g : Fin n) : Finset (Fin n) := by
  classical
  exact (rightSide d σ hn A_res g).filter fun a ↦ N a ∈ itemBlock d σ g

theorem mem_leftSide_iff {d : LineMetric n} {σ : Profile n} {hn : 0 < n}
    {A_res : Finset (Fin n)} {g a : Fin n} :
    a ∈ leftSide d σ hn A_res g ↔
      a ∉ A_res ∧ (IsLeftExterior d σ hn a ∨
        (a ∈ optInlierAgents d σ ∧ d.itemPos (topChoice σ a) < d.itemPos g)) := by
  classical
  simp [leftSide]

theorem mem_rightSide_iff {d : LineMetric n} {σ : Profile n} {hn : 0 < n}
    {A_res : Finset (Fin n)} {g a : Fin n} :
    a ∈ rightSide d σ hn A_res g ↔
      a ∉ A_res ∧ (IsRightExterior d σ hn a ∨
        (a ∈ optInlierAgents d σ ∧ d.itemPos g < d.itemPos (topChoice σ a))) := by
  classical
  simp [rightSide]

theorem mem_rightDefects_iff {d : LineMetric n} {σ : Profile n}
    {A_res : Finset (Fin n)} {N : Matching n} {g a : Fin n} :
    a ∈ rightDefects d σ A_res N g ↔
      a ∈ optInlierAgents d σ ∧ topChoice σ a = g ∧ a ∉ A_res ∧
        N a ∈ inlierSet σ ∧ d.itemPos g < d.itemPos (blockOfItem d σ (N a)) := by
  classical
  simp [rightDefects, mem_agentBlock_iff, and_assoc]

theorem mem_leftDefects_iff {d : LineMetric n} {σ : Profile n}
    {A_res : Finset (Fin n)} {N : Matching n} {g a : Fin n} :
    a ∈ leftDefects d σ A_res N g ↔
      a ∈ optInlierAgents d σ ∧ topChoice σ a = g ∧ a ∉ A_res ∧
        N a ∈ inlierSet σ ∧ d.itemPos (blockOfItem d σ (N a)) < d.itemPos g := by
  classical
  simp [leftDefects, mem_agentBlock_iff, and_assoc]

theorem mem_rightPartners_iff {d : LineMetric n} {σ : Profile n} {hn : 0 < n}
    {A_res : Finset (Fin n)} {N : Matching n} {g a : Fin n} :
    a ∈ rightPartners d σ hn A_res N g ↔
      a ∈ leftSide d σ hn A_res g ∧ N a ∈ itemBlock d σ g := by
  classical
  simp [rightPartners]

theorem mem_leftPartners_iff {d : LineMetric n} {σ : Profile n} {hn : 0 < n}
    {A_res : Finset (Fin n)} {N : Matching n} {g a : Fin n} :
    a ∈ leftPartners d σ hn A_res N g ↔
      a ∈ rightSide d σ hn A_res g ∧ N a ∈ itemBlock d σ g := by
  classical
  simp [leftPartners]

private theorem agentPos_lt_of_topChoice_lt {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) {a₁ a₂ : Fin n}
    (h : d.itemPos (topChoice σ a₁) < d.itemPos (topChoice σ a₂)) :
    d.agentPos a₁ < d.agentPos a₂ := by
  have hne : a₁ ≠ a₂ := fun heq ↦ by subst heq; exact lt_irrefl _ h
  have hd1 := hd.topChoice_dist_le a₁ (topChoice σ a₂)
  have hd2 := hd.topChoice_dist_le a₂ (topChoice σ a₁)
  have hmid1 : 2 * d.agentPos a₁ ≤
      d.itemPos (topChoice σ a₁) + d.itemPos (topChoice σ a₂) := by
    simp only [LineMetric.dist_eq_abs_sub] at hd1
    rcases le_total (d.agentPos a₁) (d.itemPos (topChoice σ a₁)) with h1 | h1
    · linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hd1
      rcases le_total (d.agentPos a₁) (d.itemPos (topChoice σ a₂)) with h2 | h2
      · rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hd1; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hd1; linarith
  have hmid2 : d.itemPos (topChoice σ a₁) + d.itemPos (topChoice σ a₂) ≤
      2 * d.agentPos a₂ := by
    simp only [LineMetric.dist_eq_abs_sub] at hd2
    rcases le_total (d.itemPos (topChoice σ a₂)) (d.agentPos a₂) with h1 | h1
    · linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h1)] at hd2
      rcases le_total (d.itemPos (topChoice σ a₁)) (d.agentPos a₂) with h2 | h2
      · rw [abs_of_nonneg (sub_nonneg.mpr h2)] at hd2; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h2)] at hd2; linarith
  exact lt_of_le_of_ne (by linarith) (fun heq ↦ hne (d.agentPos_injective heq))

private theorem leftExterior_lt_optInlier {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) (hn : 0 < n) {a a' : Fin n}
    (ha : IsLeftExterior d σ hn a) (ha' : a' ∈ optInlierAgents d σ) :
    d.agentPos a < d.agentPos a' := by
  have hout : assortativeMatching d a ∈ outlierSet σ :=
    mem_outlierSet_iff.mpr (by simpa [mem_optInlierAgents_iff] using ha.1)
  have hle := (outlier_geometry hd hn hout).2.1 ha.2 _ (mem_optInlierAgents_iff.mp ha')
  have hne : assortativeMatching d a ≠ assortativeMatching d a' := fun heq ↦
    ha.1 (mem_optInlierAgents_iff.mpr (heq ▸ mem_optInlierAgents_iff.mp ha'))
  have hlt : d.itemPos (assortativeMatching d a) < d.itemPos (assortativeMatching d a') :=
    lt_of_le_of_ne hle (fun h ↦ hne (d.itemPos_injective h))
  exact (assortativeMatching_mono_iff d).mp hlt

private theorem optInlier_lt_rightExterior {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) (hn : 0 < n) {a a' : Fin n}
    (ha : IsRightExterior d σ hn a) (ha' : a' ∈ optInlierAgents d σ) :
    d.agentPos a' < d.agentPos a := by
  have hout : assortativeMatching d a ∈ outlierSet σ :=
    mem_outlierSet_iff.mpr (by simpa [mem_optInlierAgents_iff] using ha.1)
  have hle := (outlier_geometry hd hn hout).2.2 ha.2 _ (mem_optInlierAgents_iff.mp ha')
  have hne : assortativeMatching d a' ≠ assortativeMatching d a := fun heq ↦
    ha.1 (mem_optInlierAgents_iff.mpr (heq ▸ mem_optInlierAgents_iff.mp ha'))
  have hlt : d.itemPos (assortativeMatching d a') < d.itemPos (assortativeMatching d a) :=
    lt_of_le_of_ne hle (fun h ↦ hne (d.itemPos_injective h))
  exact (assortativeMatching_mono_iff d).mp hlt

private theorem leftSide_lt_agentBlock {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) (hn : 0 < n) {A_res : Finset (Fin n)} {g a₁ a₂ : Fin n}
    (h1 : a₁ ∈ leftSide d σ hn A_res g) (h2 : a₂ ∈ agentBlock d σ g) :
    d.agentPos a₁ < d.agentPos a₂ := by
  rcases (mem_leftSide_iff.mp h1).2 with hExt | ⟨_, htop⟩
  · exact leftExterior_lt_optInlier hd hn hExt (mem_agentBlock_iff.mp h2).1
  · exact agentPos_lt_of_topChoice_lt hd ((mem_agentBlock_iff.mp h2).2.symm ▸ htop)

private theorem agentBlock_lt_rightSide {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) (hn : 0 < n) {A_res : Finset (Fin n)} {g a₁ a₂ : Fin n}
    (h1 : a₁ ∈ agentBlock d σ g) (h2 : a₂ ∈ rightSide d σ hn A_res g) :
    d.agentPos a₁ < d.agentPos a₂ := by
  rcases (mem_rightSide_iff.mp h2).2 with hExt | ⟨_, htop⟩
  · exact optInlier_lt_rightExterior hd hn hExt (mem_agentBlock_iff.mp h1).1
  · exact agentPos_lt_of_topChoice_lt hd ((mem_agentBlock_iff.mp h1).2.symm ▸ htop)

private theorem itemBlock_lt_itemBlock {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) {g₁ g₂ b₁ b₂ : Fin n}
    (hg : d.itemPos g₁ < d.itemPos g₂)
    (h1 : b₁ ∈ itemBlock d σ g₁) (h2 : b₂ ∈ itemBlock d σ g₂) :
    d.itemPos b₁ < d.itemPos b₂ := by
  have hb1 := mem_itemBlock_iff.mp h1
  have hb2 := mem_itemBlock_iff.mp h2
  have htop1 : topChoice σ ((assortativeMatching d).symm b₁) = g₁ := hb1.2
  have htop2 : topChoice σ ((assortativeMatching d).symm b₂) = g₂ := hb2.2
  have ha_lt : d.agentPos ((assortativeMatching d).symm b₁) <
      d.agentPos ((assortativeMatching d).symm b₂) :=
    agentPos_lt_of_topChoice_lt hd (by rw [htop1, htop2]; exact hg)
  have h := (assortativeMatching_mono_iff d).mpr ha_lt
  simpa using h

private theorem exterior_dichotomy {d : LineMetric n} {σ : Profile n}
    (hd : d.Consistent σ) (hn : 0 < n) {a : Fin n} (ha : a ∉ optInlierAgents d σ) :
    IsLeftExterior d σ hn a ∨ IsRightExterior d σ hn a := by
  have hout : assortativeMatching d a ∈ outlierSet σ :=
    mem_outlierSet_iff.mpr (by simpa [mem_optInlierAgents_iff] using ha)
  rcases (outlier_geometry hd hn hout).1 with hL | hR
  · exact Or.inl ⟨ha, hL⟩
  · exact Or.inr ⟨ha, hR⟩

private theorem idxOf_lt_iff_itemPos_lt {d : LineMetric n} {σ : Profile n} {πB : List (Fin n)}
    (hmem : ∀ b, b ∈ πB ↔ b ∈ inlierSet σ)
    (hsorted : πB.Pairwise (fun x y ↦ d.itemPos x < d.itemPos y))
    {b₁ b₂ : Fin n} (hb₁ : b₁ ∈ inlierSet σ) (hb₂ : b₂ ∈ inlierSet σ) :
    πB.idxOf b₁ < πB.idxOf b₂ ↔ d.itemPos b₁ < d.itemPos b₂ := by
  have h1 : b₁ ∈ πB := (hmem b₁).mpr hb₁
  have h2 : b₂ ∈ πB := (hmem b₂).mpr hb₂
  have hl1 : πB.idxOf b₁ < πB.length := List.idxOf_lt_length_of_mem h1
  have hl2 : πB.idxOf b₂ < πB.length := List.idxOf_lt_length_of_mem h2
  constructor
  · intro hlt
    have hrel := List.pairwise_iff_getElem.mp hsorted _ _ hl1 hl2 hlt
    simpa [List.getElem_idxOf] using hrel
  · intro hlt
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with hEq | hgt
    · have hget : πB[πB.idxOf b₂]'hl2 = πB[πB.idxOf b₁]'hl1 := by simp [hEq]
      have : b₂ = b₁ := by simpa [List.getElem_idxOf] using hget
      subst this; exact lt_irrefl _ hlt
    · have hrel := List.pairwise_iff_getElem.mp hsorted _ _ hl2 hl1 hgt
      have hgt' : d.itemPos b₂ < d.itemPos b₁ := by simpa [List.getElem_idxOf] using hrel
      linarith

/-- **Claim (`claim:block-counts`, Part 1 — initial partner availability)**:
For the initial matching `M` returned by Algorithm 1 (with `π_B` oriented left-to-right), every
block `g` satisfies `|D_g^+(M)| ≤ |P_g(M)|` and `|D_g^-(M)| ≤ |Q_g(M)|`. -/
theorem block_counts_initial {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ) (hn : 0 < n)
    {A_res : Finset (Fin n)} {M : Matching n}
    (hM : IsOrderMatchWithReservedOutliers σ hn A_res M)
    (hsorted : (recoverItemOrder σ hn).Pairwise (fun x y ↦ d.itemPos x < d.itemPos y))
    (g : Fin n) :
    (rightDefects d σ A_res M g).card ≤ (rightPartners d σ hn A_res M g).card ∧
      (leftDefects d σ A_res M g).card ≤ (leftPartners d σ hn A_res M g).card := by
  classical
  let πB := recoverItemOrder σ hn
  have hspec := recoverItemOrder_spec hd hn
  have hmem : ∀ b, b ∈ πB ↔ b ∈ inlierSet σ := hspec.2.1
  have hM_in : ∀ a : Fin n, a ∉ A_res ↔ M a ∈ inlierSet σ := fun a ↦ by
    have := hM.1 a
    rw [mem_outlierSet_iff] at this
    tauto
  have hmono : ∀ a₁ a₂ : Fin n, a₁ ∉ A_res → a₂ ∉ A_res →
      d.itemPos (topChoice σ a₁) < d.itemPos (topChoice σ a₂) →
      d.itemPos (M a₁) < d.itemPos (M a₂) := by
    intro a₁ a₂ ha₁ ha₂ htop
    have hpref : (recoverWeakAgentOrder σ πB).Prefers a₁ a₂ := by
      rw [recoverWeakAgentOrder_prefers_iff]
      exact (idxOf_lt_iff_itemPos_lt hmem hsorted
        (topChoiceSet_subset_inlierSet σ (topChoice_mem_topChoiceSet σ a₁))
        (topChoiceSet_subset_inlierSet σ (topChoice_mem_topChoiceSet σ a₂))).mpr htop
    have hidx := hM.2 a₁ a₂ ha₁ ha₂ hpref
    exact (idxOf_lt_iff_itemPos_lt hmem hsorted
      ((hM_in a₁).mp ha₁) ((hM_in a₂).mp ha₂)).mp hidx
  constructor
  · -- Part (a): `|D_g^+(M)| ≤ |P_g(M)|`
    by_cases hD : (rightDefects d σ A_res M g).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hD
      have ha₀' := mem_rightDefects_iff.mp ha₀
      let t := blockOfItem d σ (M a₀)
      have hgt : d.itemPos g < d.itemPos t := ha₀'.2.2.2.2
      have ha_t : (assortativeMatching d).symm (M a₀) ∈ optInlierAgents d σ := by
        rw [mem_optInlierAgents_iff]; simpa using ha₀'.2.2.2.1
      have htop_t : topChoice σ ((assortativeMatching d).symm (M a₀)) = t := rfl
      -- Every `b ∈ itemBlock d σ g` has `M.symm b ∉ rightSide d σ hn A_res g`.
      let hit := (agentBlock d σ g \ A_res).filter fun a ↦ M a ∈ itemBlock d σ g
      have hsub : (itemBlock d σ g).image M.symm ⊆ rightPartners d σ hn A_res M g ∪ hit := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
        have hb_in : b ∈ inlierSet σ := (mem_itemBlock_iff.mp hb).1
        have ha_not_res : M.symm b ∉ A_res := (hM_in (M.symm b)).mpr (by simpa using hb_in)
        have hnotR : M.symm b ∉ rightSide d σ hn A_res g := by
          intro hR
          have htop_lt : d.itemPos (topChoice σ a₀) < d.itemPos (topChoice σ (M.symm b)) := by
            rw [ha₀'.2.1]
            rcases (mem_rightSide_iff.mp hR).2 with hExt | ⟨_, htop⟩
            · have hat_lt := optInlier_lt_rightExterior hd hn hExt ha_t
              have hle : d.itemPos t ≤ d.itemPos (topChoice σ (M.symm b)) := by
                by_contra hnot
                have := agentPos_lt_of_topChoice_lt hd (htop_t.symm ▸ not_le.mp hnot)
                linarith
              linarith
            · exact htop
          have hitem_lt : d.itemPos (M a₀) < d.itemPos b := by
            simpa using hmono a₀ (M.symm b) ha₀'.2.2.1 ha_not_res htop_lt
          have hblock_lt : d.itemPos b < d.itemPos (M a₀) :=
            itemBlock_lt_itemBlock hd hgt hb
              (mem_itemBlock_iff.mpr ⟨ha₀'.2.2.2.1, rfl⟩)
          linarith
        by_cases ha_in : M.symm b ∈ optInlierAgents d σ
        · rcases lt_trichotomy (d.itemPos (topChoice σ (M.symm b))) (d.itemPos g) with
            hlt | hEq | hgt'
          · exact Finset.mem_union_left _ (mem_rightPartners_iff.mpr
              ⟨mem_leftSide_iff.mpr ⟨ha_not_res, Or.inr ⟨ha_in, hlt⟩⟩, by simpa using hb⟩)
          · have htop_eq : topChoice σ (M.symm b) = g := d.itemPos_injective hEq
            refine Finset.mem_union_right _ ?_
            simp only [hit, Finset.mem_filter, Finset.mem_sdiff, mem_agentBlock_iff]
            exact ⟨⟨⟨ha_in, htop_eq⟩, ha_not_res⟩, by simpa using hb⟩
          · exact absurd (mem_rightSide_iff.mpr ⟨ha_not_res, Or.inr ⟨ha_in, hgt'⟩⟩) hnotR
        · rcases exterior_dichotomy hd hn ha_in with hL | hR
          · exact Finset.mem_union_left _ (mem_rightPartners_iff.mpr
              ⟨mem_leftSide_iff.mpr ⟨ha_not_res, Or.inl hL⟩, by simpa using hb⟩)
          · exact absurd (mem_rightSide_iff.mpr ⟨ha_not_res, Or.inl hR⟩) hnotR
      have hcard1 : (agentBlock d σ g).card ≤
          (rightPartners d σ hn A_res M g).card + hit.card := by
        calc
          (agentBlock d σ g).card = (itemBlock d σ g).card :=
            (card_itemBlock_eq_card_agentBlock d σ g).symm
          _ = ((itemBlock d σ g).image M.symm).card :=
            (Finset.card_image_of_injective _ M.symm.injective).symm
          _ ≤ (rightPartners d σ hn A_res M g ∪ hit).card := Finset.card_le_card hsub
          _ ≤ (rightPartners d σ hn A_res M g).card + hit.card := Finset.card_union_le _ _
      have hdisj : Disjoint (rightDefects d σ A_res M g) hit := by
        rw [Finset.disjoint_left]
        intro a haD haH
        have h1 := (mem_rightDefects_iff.mp haD).2.2.2.2
        have h2 : M a ∈ itemBlock d σ g := (Finset.mem_filter.mp haH).2
        have h3 := (mem_itemBlock_iff.mp h2).2
        rw [h3] at h1
        exact lt_irrefl _ h1
      have hsub2 : rightDefects d σ A_res M g ∪ hit ⊆ agentBlock d σ g := by
        intro a ha
        rcases Finset.mem_union.mp ha with haD | haH
        · exact mem_agentBlock_iff.mpr
            ⟨(mem_rightDefects_iff.mp haD).1, (mem_rightDefects_iff.mp haD).2.1⟩
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp haH).1).1
      have hcard2 : (rightDefects d σ A_res M g).card + hit.card ≤ (agentBlock d σ g).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub2
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hD]
      simp
  · -- Part (b): `|D_g^-(M)| ≤ |Q_g(M)|` (mirror argument)
    by_cases hD : (leftDefects d σ A_res M g).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hD
      have ha₀' := mem_leftDefects_iff.mp ha₀
      let t := blockOfItem d σ (M a₀)
      have hlt : d.itemPos t < d.itemPos g := ha₀'.2.2.2.2
      have ha_t : (assortativeMatching d).symm (M a₀) ∈ optInlierAgents d σ := by
        rw [mem_optInlierAgents_iff]; simpa using ha₀'.2.2.2.1
      have htop_t : topChoice σ ((assortativeMatching d).symm (M a₀)) = t := rfl
      let hit := (agentBlock d σ g \ A_res).filter fun a ↦ M a ∈ itemBlock d σ g
      have hsub : (itemBlock d σ g).image M.symm ⊆ leftPartners d σ hn A_res M g ∪ hit := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
        have hb_in : b ∈ inlierSet σ := (mem_itemBlock_iff.mp hb).1
        have ha_not_res : M.symm b ∉ A_res := (hM_in (M.symm b)).mpr (by simpa using hb_in)
        have hnotL : M.symm b ∉ leftSide d σ hn A_res g := by
          intro hL
          have htop_lt : d.itemPos (topChoice σ (M.symm b)) < d.itemPos (topChoice σ a₀) := by
            rw [ha₀'.2.1]
            rcases (mem_leftSide_iff.mp hL).2 with hExt | ⟨_, htop⟩
            · have hlt_at := leftExterior_lt_optInlier hd hn hExt ha_t
              have hle : d.itemPos (topChoice σ (M.symm b)) ≤ d.itemPos t := by
                by_contra hnot
                have := agentPos_lt_of_topChoice_lt hd (htop_t.symm ▸ not_le.mp hnot)
                linarith
              linarith
            · exact htop
          have hitem_lt : d.itemPos b < d.itemPos (M a₀) := by
            simpa using hmono (M.symm b) a₀ ha_not_res ha₀'.2.2.1 htop_lt
          have hblock_lt : d.itemPos (M a₀) < d.itemPos b :=
            itemBlock_lt_itemBlock hd hlt
              (mem_itemBlock_iff.mpr ⟨ha₀'.2.2.2.1, rfl⟩) hb
          linarith
        by_cases ha_in : M.symm b ∈ optInlierAgents d σ
        · rcases lt_trichotomy (d.itemPos (topChoice σ (M.symm b))) (d.itemPos g) with
            hlt' | hEq | hgt'
          · exact absurd (mem_leftSide_iff.mpr ⟨ha_not_res, Or.inr ⟨ha_in, hlt'⟩⟩) hnotL
          · have htop_eq : topChoice σ (M.symm b) = g := d.itemPos_injective hEq
            refine Finset.mem_union_right _ ?_
            simp only [hit, Finset.mem_filter, Finset.mem_sdiff, mem_agentBlock_iff]
            exact ⟨⟨⟨ha_in, htop_eq⟩, ha_not_res⟩, by simpa using hb⟩
          · exact Finset.mem_union_left _ (mem_leftPartners_iff.mpr
              ⟨mem_rightSide_iff.mpr ⟨ha_not_res, Or.inr ⟨ha_in, hgt'⟩⟩, by simpa using hb⟩)
        · rcases exterior_dichotomy hd hn ha_in with hL | hR
          · exact absurd (mem_leftSide_iff.mpr ⟨ha_not_res, Or.inl hL⟩) hnotL
          · exact Finset.mem_union_left _ (mem_leftPartners_iff.mpr
              ⟨mem_rightSide_iff.mpr ⟨ha_not_res, Or.inl hR⟩, by simpa using hb⟩)
      have hcard1 : (agentBlock d σ g).card ≤
          (leftPartners d σ hn A_res M g).card + hit.card := by
        calc
          (agentBlock d σ g).card = (itemBlock d σ g).card :=
            (card_itemBlock_eq_card_agentBlock d σ g).symm
          _ = ((itemBlock d σ g).image M.symm).card :=
            (Finset.card_image_of_injective _ M.symm.injective).symm
          _ ≤ (leftPartners d σ hn A_res M g ∪ hit).card := Finset.card_le_card hsub
          _ ≤ (leftPartners d σ hn A_res M g).card + hit.card := Finset.card_union_le _ _
      have hdisj : Disjoint (leftDefects d σ A_res M g) hit := by
        rw [Finset.disjoint_left]
        intro a haD haH
        have h1 := (mem_leftDefects_iff.mp haD).2.2.2.2
        have h2 : M a ∈ itemBlock d σ g := (Finset.mem_filter.mp haH).2
        have h3 := (mem_itemBlock_iff.mp h2).2
        rw [h3] at h1
        exact lt_irrefl _ h1
      have hsub2 : leftDefects d σ A_res M g ∪ hit ⊆ agentBlock d σ g := by
        intro a ha
        rcases Finset.mem_union.mp ha with haD | haH
        · exact mem_agentBlock_iff.mpr
            ⟨(mem_leftDefects_iff.mp haD).1, (mem_leftDefects_iff.mp haD).2.1⟩
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp haH).1).1
      have hcard2 : (leftDefects d σ A_res M g).card + hit.card ≤ (agentBlock d σ g).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub2
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hD]
      simp

/-- **Claim (`claim:block-counts`, Part 2 — type-(i) right-defect swap)**:
Swapping `a_i ∈ D_s^+(N)` with `a_j ∈ P_s(N)` fixes `A_res`, is the reverse of an uncrossing,
preserves both partner-availability inequalities for every block, decreases the total number of
right-defects by `1`, and leaves every block's left-defect set unchanged. -/
theorem block_counts_right_defect_swap {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    (hn : 0 < n) {A_res : Finset (Fin n)} {N : Matching n} {s aᵢ aⱼ : Fin n}
    (hinv : ∀ g : Fin n,
      (rightDefects d σ A_res N g).card ≤ (rightPartners d σ hn A_res N g).card ∧
        (leftDefects d σ A_res N g).card ≤ (leftPartners d σ hn A_res N g).card)
    (haᵢ : aᵢ ∈ rightDefects d σ A_res N s) (haⱼ : aⱼ ∈ rightPartners d σ hn A_res N s) :
    let N' := swapMatching N aᵢ aⱼ
    (∀ a ∈ A_res, N' a = N a) ∧
    (d.agentPos aⱼ < d.agentPos aᵢ ∧ d.itemPos (N aⱼ) < d.itemPos (N aᵢ)) ∧
    (∀ g : Fin n,
      (rightDefects d σ A_res N' g).card ≤ (rightPartners d σ hn A_res N' g).card ∧
        (leftDefects d σ A_res N' g).card ≤ (leftPartners d σ hn A_res N' g).card) ∧
    ((∑ g : Fin n, (rightDefects d σ A_res N' g).card) + 1 =
      ∑ g : Fin n, (rightDefects d σ A_res N g).card) ∧
    (∀ g : Fin n, leftDefects d σ A_res N' g = leftDefects d σ A_res N g) := by
  classical
  intro N'
  have hi := mem_rightDefects_iff.mp haᵢ
  have hj := mem_rightPartners_iff.mp haⱼ
  have hjL := mem_leftSide_iff.mp hj.1
  have hjB := mem_itemBlock_iff.mp hj.2
  let t := blockOfItem d σ (N aᵢ)
  have hst : d.itemPos s < d.itemPos t := hi.2.2.2.2
  have hne_st : s ≠ t := fun h ↦ by subst h; exact lt_irrefl _ hst
  have hpos_ji : d.agentPos aⱼ < d.agentPos aᵢ :=
    leftSide_lt_agentBlock hd hn hj.1 (mem_agentBlock_iff.mpr ⟨hi.1, hi.2.1⟩)
  have hne_ij : aᵢ ≠ aⱼ := fun h ↦ by subst h; exact lt_irrefl _ hpos_ji
  have hitem_ji : d.itemPos (N aⱼ) < d.itemPos (N aᵢ) :=
    itemBlock_lt_itemBlock hd hst hj.2 (mem_itemBlock_iff.mpr ⟨hi.2.2.2.1, rfl⟩)
  have hres : ∀ a ∈ A_res, N' a = N a := fun a ha ↦
    swapMatching_apply_of_ne N (fun h ↦ hi.2.2.1 (h ▸ ha)) (fun h ↦ hjL.1 (h ▸ ha))
  -- Characterize how `rightDefects`, `leftDefects`, `rightPartners`, `leftPartners` change.
  have hDs : rightDefects d σ A_res N' s = (rightDefects d σ A_res N s).erase aᵢ := by
    ext a
    simp only [mem_rightDefects_iff, Finset.mem_erase]
    by_cases h1 : a = aᵢ
    · subst a
      simp only [N', swapMatching_apply_left, hjB.2, lt_irrefl, and_false, ne_eq, not_true_eq_false,
        false_and]
    · by_cases h2 : a = aⱼ
      · subst a
        have hnot_s : ¬ (aⱼ ∈ optInlierAgents d σ ∧ topChoice σ aⱼ = s) := by
          rintro ⟨h_in, htop⟩
          rcases hjL.2 with hExt | ⟨_, hlt⟩
          · exact hExt.1 h_in
          · rw [htop] at hlt; exact lt_irrefl _ hlt
        constructor
        · rintro ⟨h_in, htop, -⟩; exact absurd ⟨h_in, htop⟩ hnot_s
        · rintro ⟨-, h_in, htop, -⟩; exact absurd ⟨h_in, htop⟩ hnot_s
      · simp [N', swapMatching_apply_of_ne N h1 h2, h1]
  have hDu (g : Fin n) (hgs : g ≠ s) :
      rightDefects d σ A_res N' g = rightDefects d σ A_res N g := by
    ext a
    simp only [mem_rightDefects_iff]
    by_cases h1 : a = aᵢ
    · subst a; simp [hi.2.1, hgs.symm]
    · by_cases h2 : a = aⱼ
      · subst a
        simp only [N', swapMatching_apply_right, hi.2.2.2.1, hjB.1, true_and]
        constructor
        · rintro ⟨h_in, htop, hnr, hlt⟩
          refine ⟨h_in, htop, hnr, ?_⟩
          rcases hjL.2 with hExt | ⟨_, hlt_s⟩
          · exact absurd h_in hExt.1
          · rw [hjB.2, ← htop]; exact hlt_s
        · rintro ⟨h_in, htop, hnr, hlt⟩
          refine ⟨h_in, htop, hnr, ?_⟩
          rw [hjB.2] at hlt
          exact lt_trans hlt hst
      · simp [N', swapMatching_apply_of_ne N h1 h2]
  have hL_eq (g : Fin n) : leftDefects d σ A_res N' g = leftDefects d σ A_res N g := by
    ext a
    simp only [mem_leftDefects_iff]
    by_cases h1 : a = aᵢ
    · subst a
      simp only [N', swapMatching_apply_left, hi.2.1, hjB.1, hjB.2, hi.2.2.2.1]
      constructor
      · rintro ⟨-, rfl, -, -, hlt⟩; exact absurd hlt (lt_irrefl _)
      · rintro ⟨-, rfl, -, -, hlt⟩; exact absurd hlt (not_lt.mpr hst.le)
    · by_cases h2 : a = aⱼ
      · subst a
        simp only [N', swapMatching_apply_right, hi.2.2.2.1, hjB.1, hjB.2]
        constructor
        · rintro ⟨h_in, htop, -, hlt⟩
          rcases hjL.2 with hExt | ⟨_, hlt_s⟩
          · exact absurd h_in hExt.1
          · rw [htop] at hlt_s; linarith
        · rintro ⟨h_in, htop, -, hlt⟩
          rcases hjL.2 with hExt | ⟨_, hlt_s⟩
          · exact absurd h_in hExt.1
          · rw [htop] at hlt_s; linarith
      · simp [N', swapMatching_apply_of_ne N h1 h2]
  have hPs : rightPartners d σ hn A_res N' s = (rightPartners d σ hn A_res N s).erase aⱼ := by
    ext a
    simp only [mem_rightPartners_iff, Finset.mem_erase, mem_itemBlock_iff]
    by_cases h1 : a = aⱼ
    · subst a
      simp only [N', swapMatching_apply_right, hi.2.2.2.1, true_and, ne_eq, not_true_eq_false,
        false_and, iff_false, not_and]
      intro _
      exact hne_st.symm
    · by_cases h2 : a = aᵢ
      · subst a
        have hnotL : aᵢ ∉ leftSide d σ hn A_res s := by
          intro hL
          have := leftSide_lt_agentBlock hd hn hL (mem_agentBlock_iff.mpr ⟨hi.1, hi.2.1⟩)
          exact lt_irrefl _ this
        simp [hnotL]
      · simp [N', swapMatching_apply_of_ne N h2 h1, h1]
  have hPt_card : (rightPartners d σ hn A_res N' t).card =
      (rightPartners d σ hn A_res N t).card := by
    have hi_Lt : aᵢ ∈ leftSide d σ hn A_res t :=
      mem_leftSide_iff.mpr ⟨hi.2.2.1, Or.inr ⟨hi.1, hi.2.1.symm ▸ hst⟩⟩
    have hj_Lt : aⱼ ∈ leftSide d σ hn A_res t := by
      refine mem_leftSide_iff.mpr ⟨hjL.1, ?_⟩
      rcases hjL.2 with hExt | ⟨h_in, hlt⟩
      · exact Or.inl hExt
      · exact Or.inr ⟨h_in, lt_trans hlt hst⟩
    have hi_in_Pt : aᵢ ∈ rightPartners d σ hn A_res N t :=
      mem_rightPartners_iff.mpr ⟨hi_Lt, mem_itemBlock_iff.mpr ⟨hi.2.2.2.1, rfl⟩⟩
    have hj_notin_Pt : aⱼ ∉ rightPartners d σ hn A_res N t := by
      intro h
      have := (mem_itemBlock_iff.mp (mem_rightPartners_iff.mp h).2).2
      rw [hjB.2] at this
      exact hne_st this
    have hEq_Pt : rightPartners d σ hn A_res N' t =
        insert aⱼ ((rightPartners d σ hn A_res N t).erase aᵢ) := by
      ext a
      simp only [mem_rightPartners_iff, Finset.mem_insert, Finset.mem_erase, mem_itemBlock_iff]
      by_cases h1 : a = aⱼ
      · subst a
        simp [N', swapMatching_apply_right, hj_Lt, hi.2.2.2.1, t]
      · by_cases h2 : a = aᵢ
        · subst a
          simp [N', hjB.2, hne_st, h1]
        · simp [N', swapMatching_apply_of_ne N h2 h1, h1, h2]
    rw [hEq_Pt, Finset.card_insert_of_notMem
      (fun h ↦ hj_notin_Pt (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hi_in_Pt]
    have hpos : 0 < (rightPartners d σ hn A_res N t).card := Finset.card_pos.mpr ⟨aᵢ, hi_in_Pt⟩
    omega
  have hPu (g : Fin n) (hgs : g ≠ s) (hgt : g ≠ t) :
      rightPartners d σ hn A_res N' g = rightPartners d σ hn A_res N g := by
    ext a
    simp only [mem_rightPartners_iff, mem_itemBlock_iff]
    by_cases h1 : a = aᵢ
    · subst a
      simp [N', hjB.2, hgs.symm, hgt.symm, t]
    · by_cases h2 : a = aⱼ
      · subst a
        simp [N', swapMatching_apply_right, hjB.2, hgs.symm, hgt.symm, t]
      · simp [N', swapMatching_apply_of_ne N h1 h2]
  have hQ_eq (g : Fin n) :
      leftPartners d σ hn A_res N' g = leftPartners d σ hn A_res N g := by
    ext a
    simp only [mem_leftPartners_iff, mem_itemBlock_iff]
    by_cases h1 : a = aᵢ
    · subst a
      have hnotR_s : aᵢ ∉ rightSide d σ hn A_res s := by
        intro hR
        exact lt_irrefl _
          (agentBlock_lt_rightSide hd hn (mem_agentBlock_iff.mpr ⟨hi.1, hi.2.1⟩) hR)
      have hnotR_t : aᵢ ∉ rightSide d σ hn A_res t := by
        intro hR
        rcases (mem_rightSide_iff.mp hR).2 with hExt | ⟨_, hlt⟩
        · exact hExt.1 hi.1
        · rw [hi.2.1] at hlt; linarith
      constructor
      · rintro ⟨hR, -, htop⟩
        rw [swapMatching_apply_left, hjB.2] at htop
        subst htop; exact absurd hR hnotR_s
      · rintro ⟨hR, -, htop⟩
        have : t = g := htop
        subst this; exact absurd hR hnotR_t
    · by_cases h2 : a = aⱼ
      · subst a
        have hnotR_s : aⱼ ∉ rightSide d σ hn A_res s := by
          intro hR
          have h1' := leftSide_lt_agentBlock hd hn hj.1 (mem_agentBlock_iff.mpr ⟨hi.1, hi.2.1⟩)
          have h2' := agentBlock_lt_rightSide hd hn (mem_agentBlock_iff.mpr ⟨hi.1, hi.2.1⟩) hR
          linarith
        have hnotR_t : aⱼ ∉ rightSide d σ hn A_res t := by
          intro hR
          rcases (mem_rightSide_iff.mp hR).2 with hExt | ⟨h_in, hlt⟩
          · rcases hjL.2 with hExt' | ⟨h_in', _⟩
            · have hlr := leftExtreme_le_rightExtreme d σ hn
              linarith [hExt.2, hExt'.2]
            · exact hExt.1 h_in'
          · rcases hjL.2 with hExt' | ⟨_, hlt'⟩
            · exact hExt'.1 h_in
            · linarith
        constructor
        · rintro ⟨hR, -, htop⟩
          rw [swapMatching_apply_right] at htop
          have : t = g := htop
          subst this; exact absurd hR hnotR_t
        · rintro ⟨hR, -, htop⟩
          rw [hjB.2] at htop
          subst htop; exact absurd hR hnotR_s
      · simp [N', swapMatching_apply_of_ne N h1 h2]
  refine ⟨hres, ⟨hpos_ji, hitem_ji⟩, ?_, ?_, hL_eq⟩
  · intro g
    refine ⟨?_, ?_⟩
    · by_cases hgs : g = s
      · subst g
        rw [hDs, hPs, Finset.card_erase_of_mem haᵢ, Finset.card_erase_of_mem haⱼ]
        have h1 := (hinv s).1
        have hpos : 0 < (rightDefects d σ A_res N s).card := Finset.card_pos.mpr ⟨aᵢ, haᵢ⟩
        omega
      · rw [hDu g hgs]
        by_cases hgt : g = t
        · subst g; rw [hPt_card]; exact (hinv t).1
        · rw [hPu g hgs hgt]; exact (hinv g).1
    · rw [hL_eq g, hQ_eq g]
      exact (hinv g).2
  · have hsum_N' := Finset.add_sum_erase Finset.univ
      (fun g ↦ (rightDefects d σ A_res N' g).card) (Finset.mem_univ s)
    have hsum_N := Finset.add_sum_erase Finset.univ
      (fun g ↦ (rightDefects d σ A_res N g).card) (Finset.mem_univ s)
    rw [← hsum_N', ← hsum_N, hDs, Finset.card_erase_of_mem haᵢ]
    have hrest : ∑ g ∈ Finset.univ.erase s, (rightDefects d σ A_res N' g).card =
        ∑ g ∈ Finset.univ.erase s, (rightDefects d σ A_res N g).card := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [hDu g (Finset.mem_erase.mp hg).1]
    rw [hrest]
    have hpos : 0 < (rightDefects d σ A_res N s).card := Finset.card_pos.mpr ⟨aᵢ, haᵢ⟩
    omega

/-- **Claim (`claim:block-counts`, Part 3 — type-(ii) left-defect swap)**:
Swapping `a_i ∈ D_s^-(N)` with `a_j ∈ Q_s(N)` fixes `A_res`, is the reverse of an uncrossing,
preserves the left-partner availability inequality `|D_g^-| ≤ |Q_g|` for every block, decreases
the total number of left-defects by `1`, and leaves every block's right-defect set unchanged. -/
theorem block_counts_left_defect_swap {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    (hn : 0 < n) {A_res : Finset (Fin n)} {N : Matching n} {s aᵢ aⱼ : Fin n}
    (hinv : ∀ g : Fin n,
      (leftDefects d σ A_res N g).card ≤ (leftPartners d σ hn A_res N g).card)
    (haᵢ : aᵢ ∈ leftDefects d σ A_res N s) (haⱼ : aⱼ ∈ leftPartners d σ hn A_res N s) :
    let N' := swapMatching N aᵢ aⱼ
    (∀ a ∈ A_res, N' a = N a) ∧
    (d.agentPos aᵢ < d.agentPos aⱼ ∧ d.itemPos (N aᵢ) < d.itemPos (N aⱼ)) ∧
    (∀ g : Fin n,
      (leftDefects d σ A_res N' g).card ≤ (leftPartners d σ hn A_res N' g).card) ∧
    ((∑ g : Fin n, (leftDefects d σ A_res N' g).card) + 1 =
      ∑ g : Fin n, (leftDefects d σ A_res N g).card) ∧
    (∀ g : Fin n, rightDefects d σ A_res N' g = rightDefects d σ A_res N g) := by
  classical
  intro N'
  have hi := mem_leftDefects_iff.mp haᵢ
  have hj := mem_leftPartners_iff.mp haⱼ
  have hjR := mem_rightSide_iff.mp hj.1
  have hjB := mem_itemBlock_iff.mp hj.2
  let t := blockOfItem d σ (N aᵢ)
  have hts : d.itemPos t < d.itemPos s := hi.2.2.2.2
  have hne_st : s ≠ t := fun h ↦ by subst h; exact lt_irrefl _ hts
  have hpos_ij : d.agentPos aᵢ < d.agentPos aⱼ :=
    agentBlock_lt_rightSide hd hn (mem_agentBlock_iff.mpr ⟨hi.1, hi.2.1⟩) hj.1
  have hitem_ij : d.itemPos (N aᵢ) < d.itemPos (N aⱼ) :=
    itemBlock_lt_itemBlock hd hts (mem_itemBlock_iff.mpr ⟨hi.2.2.2.1, rfl⟩) hj.2
  have hres : ∀ a ∈ A_res, N' a = N a := fun a ha ↦
    swapMatching_apply_of_ne N (fun h ↦ hi.2.2.1 (h ▸ ha)) (fun h ↦ hjR.1 (h ▸ ha))
  have hLs : leftDefects d σ A_res N' s = (leftDefects d σ A_res N s).erase aᵢ := by
    ext a
    simp only [mem_leftDefects_iff, Finset.mem_erase]
    by_cases h1 : a = aᵢ
    · subst a
      simp only [N', swapMatching_apply_left, hjB.2, lt_irrefl, and_false, ne_eq, not_true_eq_false,
        false_and]
    · by_cases h2 : a = aⱼ
      · subst a
        have hnot_s : ¬ (aⱼ ∈ optInlierAgents d σ ∧ topChoice σ aⱼ = s) := by
          rintro ⟨h_in, htop⟩
          rcases hjR.2 with hExt | ⟨_, hlt⟩
          · exact hExt.1 h_in
          · rw [htop] at hlt; exact lt_irrefl _ hlt
        constructor
        · rintro ⟨h_in, htop, -⟩; exact absurd ⟨h_in, htop⟩ hnot_s
        · rintro ⟨-, h_in, htop, -⟩; exact absurd ⟨h_in, htop⟩ hnot_s
      · simp [N', swapMatching_apply_of_ne N h1 h2, h1]
  have hLu (g : Fin n) (hgs : g ≠ s) :
      leftDefects d σ A_res N' g = leftDefects d σ A_res N g := by
    ext a
    simp only [mem_leftDefects_iff]
    by_cases h1 : a = aᵢ
    · subst a; simp [hi.2.1, hgs.symm]
    · by_cases h2 : a = aⱼ
      · subst a
        simp only [N', swapMatching_apply_right, hi.2.2.2.1, hjB.1, true_and]
        constructor
        · rintro ⟨h_in, htop, hnr, hlt⟩
          refine ⟨h_in, htop, hnr, ?_⟩
          rcases hjR.2 with hExt | ⟨_, hgt_s⟩
          · exact absurd h_in hExt.1
          · rw [hjB.2, ← htop]; exact hgt_s
        · rintro ⟨h_in, htop, hnr, hlt⟩
          refine ⟨h_in, htop, hnr, ?_⟩
          rw [hjB.2] at hlt
          exact lt_trans hts hlt
      · simp [N', swapMatching_apply_of_ne N h1 h2]
  have hR_eq (g : Fin n) : rightDefects d σ A_res N' g = rightDefects d σ A_res N g := by
    ext a
    simp only [mem_rightDefects_iff]
    by_cases h1 : a = aᵢ
    · subst a
      simp only [N', swapMatching_apply_left, hi.2.1, hjB.1, hjB.2, hi.2.2.2.1]
      constructor
      · rintro ⟨-, rfl, -, -, hlt⟩; exact absurd hlt (lt_irrefl _)
      · rintro ⟨-, rfl, -, -, hlt⟩; exact absurd hlt (not_lt.mpr hts.le)
    · by_cases h2 : a = aⱼ
      · subst a
        simp only [N', swapMatching_apply_right, hi.2.2.2.1, hjB.1, hjB.2]
        constructor
        · rintro ⟨h_in, htop, -, hlt⟩
          rcases hjR.2 with hExt | ⟨_, hgt_s⟩
          · exact absurd h_in hExt.1
          · rw [htop] at hgt_s; linarith
        · rintro ⟨h_in, htop, -, hlt⟩
          rcases hjR.2 with hExt | ⟨_, hgt_s⟩
          · exact absurd h_in hExt.1
          · rw [htop] at hgt_s; linarith
      · simp [N', swapMatching_apply_of_ne N h1 h2]
  have hQs : leftPartners d σ hn A_res N' s = (leftPartners d σ hn A_res N s).erase aⱼ := by
    ext a
    simp only [mem_leftPartners_iff, Finset.mem_erase, mem_itemBlock_iff]
    by_cases h1 : a = aⱼ
    · subst a
      simp only [N', swapMatching_apply_right, hi.2.2.2.1, true_and, ne_eq, not_true_eq_false,
        false_and, iff_false, not_and]
      intro _
      exact hne_st.symm
    · by_cases h2 : a = aᵢ
      · subst a
        have hnotR : aᵢ ∉ rightSide d σ hn A_res s := by
          intro hR
          exact lt_irrefl _
            (agentBlock_lt_rightSide hd hn (mem_agentBlock_iff.mpr ⟨hi.1, hi.2.1⟩) hR)
        simp [hnotR]
      · simp [N', swapMatching_apply_of_ne N h2 h1, h1]
  have hQt_card : (leftPartners d σ hn A_res N' t).card =
      (leftPartners d σ hn A_res N t).card := by
    have hi_Rt : aᵢ ∈ rightSide d σ hn A_res t :=
      mem_rightSide_iff.mpr ⟨hi.2.2.1, Or.inr ⟨hi.1, hi.2.1.symm ▸ hts⟩⟩
    have hj_Rt : aⱼ ∈ rightSide d σ hn A_res t := by
      refine mem_rightSide_iff.mpr ⟨hjR.1, ?_⟩
      rcases hjR.2 with hExt | ⟨h_in, hgt⟩
      · exact Or.inl hExt
      · exact Or.inr ⟨h_in, lt_trans hts hgt⟩
    have hi_in_Qt : aᵢ ∈ leftPartners d σ hn A_res N t :=
      mem_leftPartners_iff.mpr ⟨hi_Rt, mem_itemBlock_iff.mpr ⟨hi.2.2.2.1, rfl⟩⟩
    have hj_notin_Qt : aⱼ ∉ leftPartners d σ hn A_res N t := by
      intro h
      have := (mem_itemBlock_iff.mp (mem_leftPartners_iff.mp h).2).2
      rw [hjB.2] at this
      exact hne_st this
    have hEq_Qt : leftPartners d σ hn A_res N' t =
        insert aⱼ ((leftPartners d σ hn A_res N t).erase aᵢ) := by
      ext a
      simp only [mem_leftPartners_iff, Finset.mem_insert, Finset.mem_erase, mem_itemBlock_iff]
      by_cases h1 : a = aⱼ
      · subst a
        simp [N', swapMatching_apply_right, hj_Rt, hi.2.2.2.1, t]
      · by_cases h2 : a = aᵢ
        · subst a
          simp [N', hjB.2, hne_st, h1]
        · simp [N', swapMatching_apply_of_ne N h2 h1, h1, h2]
    rw [hEq_Qt, Finset.card_insert_of_notMem
      (fun h ↦ hj_notin_Qt (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hi_in_Qt]
    have hpos : 0 < (leftPartners d σ hn A_res N t).card := Finset.card_pos.mpr ⟨aᵢ, hi_in_Qt⟩
    omega
  have hQu (g : Fin n) (hgs : g ≠ s) (hgt : g ≠ t) :
      leftPartners d σ hn A_res N' g = leftPartners d σ hn A_res N g := by
    ext a
    simp only [mem_leftPartners_iff, mem_itemBlock_iff]
    by_cases h1 : a = aᵢ
    · subst a
      simp [N', hjB.2, hgs.symm, hgt.symm, t]
    · by_cases h2 : a = aⱼ
      · subst a
        simp [N', swapMatching_apply_right, hjB.2, hgs.symm, hgt.symm, t]
      · simp [N', swapMatching_apply_of_ne N h1 h2]
  refine ⟨hres, ⟨hpos_ij, hitem_ij⟩, ?_, ?_, hR_eq⟩
  · intro g
    by_cases hgs : g = s
    · subst g
      rw [hLs, hQs, Finset.card_erase_of_mem haᵢ, Finset.card_erase_of_mem haⱼ]
      have h1 := hinv s
      have hpos : 0 < (leftDefects d σ A_res N s).card := Finset.card_pos.mpr ⟨aᵢ, haᵢ⟩
      omega
    · rw [hLu g hgs]
      by_cases hgt : g = t
      · subst g; rw [hQt_card]; exact hinv t
      · rw [hQu g hgs hgt]; exact hinv g
  · have hsum_N' := Finset.add_sum_erase Finset.univ
      (fun g ↦ (leftDefects d σ A_res N' g).card) (Finset.mem_univ s)
    have hsum_N := Finset.add_sum_erase Finset.univ
      (fun g ↦ (leftDefects d σ A_res N g).card) (Finset.mem_univ s)
    rw [← hsum_N', ← hsum_N, hLs, Finset.card_erase_of_mem haᵢ]
    have hrest : ∑ g ∈ Finset.univ.erase s, (leftDefects d σ A_res N' g).card =
        ∑ g ∈ Finset.univ.erase s, (leftDefects d σ A_res N g).card := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [hLu g (Finset.mem_erase.mp hg).1]
    rw [hrest]
    have hpos : 0 < (leftDefects d σ A_res N s).card := Finset.card_pos.mpr ⟨aᵢ, haᵢ⟩
    omega

/-- **Proposition (`prop:cleanup`)**:
For any consistent line metric `d ∈ ρ(σ)` and any matching `M` returned by Algorithm 1 with
reserved agents `A_res`, there exists a matching `M̃` that agrees with `M` on `A_res`, satisfies
`cost_k(M, d) ≤ cost_k(M̃, d)` for every `k ≤ n`, and whose assignments of items in `B_in` to
agents in `A^*_in` are all internal. -/
theorem cleanup_matching_exists {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    (hn : 0 < n) {A_res : Finset (Fin n)} {M : Matching n}
    (hM : IsOrderMatchWithReservedOutliers σ hn A_res M) :
    ∃ Mtilde : Matching n,
      (∀ a ∈ A_res, Mtilde a = M a) ∧
      (∀ k : ℕ, k ≤ n → topKCost M d k ≤ topKCost Mtilde d k) ∧
      (∀ a ∈ optInlierAgents d σ, Mtilde a ∈ inlierSet σ → IsInternal d σ Mtilde a) := by
  -- Orient the line via `d.reflect` if necessary so `recoverItemOrder σ hn` is left-to-right.
  wlog hsorted : (recoverItemOrder σ hn).Pairwise
      (fun x y ↦ d.itemPos x < d.itemPos y) generalizing d
  · have hrev : (recoverItemOrder σ hn).Pairwise (fun x y ↦ d.itemPos y < d.itemPos x) :=
      (recoverItemOrder_spec hd hn).2.2.resolve_left hsorted
    have hsorted' : (recoverItemOrder σ hn).Pairwise
        (fun x y ↦ d.reflect.itemPos x < d.reflect.itemPos y) :=
      hrev.imp fun h ↦ by simpa [LineMetric.reflect_itemPos] using h
    obtain ⟨Mtilde, hres, hcost, hint⟩ :=
      this (LineMetric.consistent_reflect_iff.mpr hd) hsorted'
    exact ⟨Mtilde, hres, fun k hk ↦ by simpa using hcost k hk,
      fun a ha hb ↦ by simpa using hint a (by simpa using ha) hb⟩
  -- Phase 1: remove all right-defects by induction on `∑ g, (rightDefects ... g).card`.
  have hphase1 : ∀ m (N : Matching n),
      (∀ a ∈ A_res, N a = M a) →
      (∀ g : Fin n,
        (rightDefects d σ A_res N g).card ≤ (rightPartners d σ hn A_res N g).card ∧
          (leftDefects d σ A_res N g).card ≤ (leftPartners d σ hn A_res N g).card) →
      (∑ g : Fin n, (rightDefects d σ A_res N g).card) = m →
      ∃ N₁ : Matching n,
        (∀ a ∈ A_res, N₁ a = M a) ∧
        (∀ k : ℕ, k ≤ n → topKCost N d k ≤ topKCost N₁ d k) ∧
        (∀ g : Fin n, rightDefects d σ A_res N₁ g = ∅) ∧
        (∀ g : Fin n,
          (leftDefects d σ A_res N₁ g).card ≤ (leftPartners d σ hn A_res N₁ g).card) := by
    intro m
    induction m with
    | zero =>
      intro N hres hinv hsum
      refine ⟨N, hres, fun _ _ ↦ le_rfl, ?_, fun g ↦ (hinv g).2⟩
      intro g
      have hle : (rightDefects d σ A_res N g).card ≤ 0 := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun g ↦ (rightDefects d σ A_res N g).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ g)
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    | succ m ih =>
      intro N hres hinv hsum
      have hex_s : ∃ s : Fin n, (rightDefects d σ A_res N s).Nonempty := by
        by_contra hnone
        push Not at hnone
        have hzero : ∑ g : Fin n, (rightDefects d σ A_res N g).card = 0 :=
          Finset.sum_eq_zero fun g _ ↦ by simp [hnone g]
        omega
      obtain ⟨s, aᵢ, haᵢ⟩ := hex_s
      have hPpos : 0 < (rightPartners d σ hn A_res N s).card :=
        lt_of_lt_of_le (Finset.card_pos.mpr ⟨aᵢ, haᵢ⟩) (hinv s).1
      obtain ⟨aⱼ, haⱼ⟩ := Finset.card_pos.mp hPpos
      obtain ⟨hres', ⟨hpos, hitem⟩, hinv', hdec, _⟩ :=
        block_counts_right_defect_swap hd hn hinv haᵢ haⱼ
      let N' := swapMatching N aᵢ aⱼ
      have hdec' : (∑ g : Fin n, (rightDefects d σ A_res N' g).card) + 1 =
          ∑ g : Fin n, (rightDefects d σ A_res N g).card := hdec
      have hsum' : ∑ g : Fin n, (rightDefects d σ A_res N' g).card = m := by omega
      obtain ⟨N₁, hres1, hcost1, hzero1, hinv1⟩ :=
        ih N' (fun a ha ↦ (hres' a ha).trans (hres a ha)) hinv' hsum'
      refine ⟨N₁, hres1, fun k hk ↦ ?_, hzero1, hinv1⟩
      have hstep : topKCost N d k ≤ topKCost N' d k := by
        have hunc := uncrossing_topKCost_le N' d hpos
          (by simpa [N', swapMatching_apply_left, swapMatching_apply_right] using hitem) hk
        simpa [N', swapMatching_symm] using hunc
      exact hstep.trans (hcost1 k hk)
  -- Phase 2: remove all left-defects while keeping right-defects empty.
  have hphase2 : ∀ m (N : Matching n),
      (∀ a ∈ A_res, N a = M a) →
      (∀ g : Fin n, rightDefects d σ A_res N g = ∅) →
      (∀ g : Fin n,
        (leftDefects d σ A_res N g).card ≤ (leftPartners d σ hn A_res N g).card) →
      (∑ g : Fin n, (leftDefects d σ A_res N g).card) = m →
      ∃ N₂ : Matching n,
        (∀ a ∈ A_res, N₂ a = M a) ∧
        (∀ k : ℕ, k ≤ n → topKCost N d k ≤ topKCost N₂ d k) ∧
        (∀ g : Fin n, rightDefects d σ A_res N₂ g = ∅) ∧
        (∀ g : Fin n, leftDefects d σ A_res N₂ g = ∅) := by
    intro m
    induction m with
    | zero =>
      intro N hres hR0 _ hsum
      refine ⟨N, hres, fun _ _ ↦ le_rfl, hR0, ?_⟩
      intro g
      have hle : (leftDefects d σ A_res N g).card ≤ 0 := by
        rw [← hsum]
        exact Finset.single_le_sum (f := fun g ↦ (leftDefects d σ A_res N g).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ g)
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    | succ m ih =>
      intro N hres hR0 hinv hsum
      have hex_s : ∃ s : Fin n, (leftDefects d σ A_res N s).Nonempty := by
        by_contra hnone
        push Not at hnone
        have hzero : ∑ g : Fin n, (leftDefects d σ A_res N g).card = 0 :=
          Finset.sum_eq_zero fun g _ ↦ by simp [hnone g]
        omega
      obtain ⟨s, aᵢ, haᵢ⟩ := hex_s
      have hQpos : 0 < (leftPartners d σ hn A_res N s).card :=
        lt_of_lt_of_le (Finset.card_pos.mpr ⟨aᵢ, haᵢ⟩) (hinv s)
      obtain ⟨aⱼ, haⱼ⟩ := Finset.card_pos.mp hQpos
      obtain ⟨hres', ⟨hpos, hitem⟩, hinv', hdec, hReq⟩ :=
        block_counts_left_defect_swap hd hn hinv haᵢ haⱼ
      let N' := swapMatching N aᵢ aⱼ
      have hdec' : (∑ g : Fin n, (leftDefects d σ A_res N' g).card) + 1 =
          ∑ g : Fin n, (leftDefects d σ A_res N g).card := hdec
      have hsum' : ∑ g : Fin n, (leftDefects d σ A_res N' g).card = m := by omega
      obtain ⟨N₂, hres2, hcost2, hR2, hL2⟩ :=
        ih N' (fun a ha ↦ (hres' a ha).trans (hres a ha))
          (fun g ↦ (hReq g).trans (hR0 g)) hinv' hsum'
      refine ⟨N₂, hres2, fun k hk ↦ ?_, hR2, hL2⟩
      have hstep : topKCost N d k ≤ topKCost N' d k := by
        have hunc := uncrossing_topKCost_le N' d hpos
          (by simpa [N', swapMatching_apply_left, swapMatching_apply_right] using hitem) hk
        simpa [N'] using hunc
      exact hstep.trans (hcost2 k hk)
  obtain ⟨N₁, hres1, hcost1, hR1, hinv1⟩ :=
    hphase1 _ M (fun _ _ ↦ rfl) (block_counts_initial hd hn hM hsorted) rfl
  obtain ⟨Mtilde, hres2, hcost2, hR2, hL2⟩ := hphase2 _ N₁ hres1 hR1 hinv1 rfl
  refine ⟨Mtilde, hres2, fun k hk ↦ (hcost1 k hk).trans (hcost2 k hk), ?_⟩
  intro a ha_in hMa_in
  have ha_not_res : a ∉ A_res := by
    intro ha_res
    have hMa_out : Mtilde a ∈ outlierSet σ := (hres2 a ha_res) ▸ (hM.1 a).mp ha_res
    exact (mem_outlierSet_iff.mp hMa_out) hMa_in
  refine ⟨ha_in, ?_, ?_⟩
  · rw [mem_optInlierAgents_iff]; simpa using hMa_in
  · let g := topChoice σ a
    let t := blockOfItem d σ (Mtilde a)
    rcases lt_trichotomy (d.itemPos g) (d.itemPos t) with hlt | hEq | hgt
    · exfalso
      have hmem : a ∈ rightDefects d σ A_res Mtilde g :=
        mem_rightDefects_iff.mpr ⟨ha_in, rfl, ha_not_res, hMa_in, hlt⟩
      rw [hR2 g] at hmem; cases hmem
    · exact d.itemPos_injective hEq
    · exfalso
      have hmem : a ∈ leftDefects d σ A_res Mtilde g :=
        mem_leftDefects_iff.mpr ⟨ha_in, rfl, ha_not_res, hMa_in, hgt⟩
      rw [hL2 g] at hmem; cases hmem

end CleanupBlocks

/-! ### Exterior dominance (`claim:exterior-dominance`) and distortion bound
(`thm:reserved-outliers`) -/

section DistortionBound

/-- **Claim (`claim:exterior-dominance`, right side)**:
If `b > b_r`, then `d(a, b_r) ≤ d(a, b)` for every agent `a ∈ A`. -/
theorem exterior_dominance_right {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    (hn : 0 < n) {b : Fin n} (hb : d.itemPos (rightExtreme d σ hn) < d.itemPos b) (a : Fin n) :
    d.dist a (rightExtreme d σ hn) ≤ d.dist a b := by
  let bR := rightExtreme d σ hn
  rcases le_or_gt (d.agentPos a) (d.itemPos bR) with hab | hba
  · simp only [LineMetric.dist_eq_abs_sub]
    rw [abs_of_nonpos (sub_nonpos.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr (hab.trans hb.le))]
    linarith
  · have htop_le : d.itemPos (topChoice σ a) ≤ d.itemPos bR :=
      le_rightExtreme d σ hn (topChoice_mem_topChoiceSet σ a)
    have h1 : d.dist a bR ≤ d.dist a (topChoice σ a) := by
      simp only [LineMetric.dist_eq_abs_sub]
      rw [abs_of_nonneg (sub_nonneg.mpr hba.le),
        abs_of_nonneg (sub_nonneg.mpr (htop_le.trans hba.le))]
      linarith
    exact h1.trans (hd.topChoice_dist_le a b)

/-- **Claim (`claim:exterior-dominance`, left side)**:
If `b < b_ℓ`, then `d(a, b_ℓ) ≤ d(a, b)` for every agent `a ∈ A`. -/
theorem exterior_dominance_left {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    (hn : 0 < n) {b : Fin n} (hb : d.itemPos b < d.itemPos (leftExtreme d σ hn)) (a : Fin n) :
    d.dist a (leftExtreme d σ hn) ≤ d.dist a b := by
  have h := exterior_dominance_right (LineMetric.consistent_reflect_iff.mpr hd) hn (b := b)
    (by simpa [rightExtreme_reflect, LineMetric.reflect_itemPos] using hb) a
  simpa [rightExtreme_reflect] using h

/-- Pointwise charging inequality (`eq:pointwise-charge`) for any matching `Mtilde` whose
`A^*_in → B_in` assignments are all internal. -/
theorem pointwise_charge_of_internal {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    (hn : 0 < n) {Mtilde : Matching n}
    (hint : ∀ a ∈ optInlierAgents d σ, Mtilde a ∈ inlierSet σ → IsInternal d σ Mtilde a)
    (aᵢ : Fin n) :
    let aⱼ := (assortativeMatching d).symm (Mtilde aᵢ)
    d.dist aᵢ (Mtilde aᵢ) ≤
      d.dist aᵢ (assortativeMatching d aᵢ) + 2 * d.dist aⱼ (assortativeMatching d aⱼ) := by
  intro aⱼ
  let bL := leftExtreme d σ hn
  let bR := rightExtreme d σ hn
  have hMj : assortativeMatching d aⱼ = Mtilde aᵢ := by simp [aⱼ]
  have hdj : d.dist aⱼ (Mtilde aᵢ) = d.dist aⱼ (assortativeMatching d aⱼ) := by rw [hMj]
  by_cases hi : aᵢ ∈ optInlierAgents d σ <;> by_cases hj : aⱼ ∈ optInlierAgents d σ
  · -- Case 1: `aᵢ, aⱼ ∈ A^*_in`
    have hMa_in : Mtilde aᵢ ∈ inlierSet σ := hMj ▸ mem_optInlierAgents_iff.mp hj
    have htop_eq : topChoice σ aᵢ = topChoice σ aⱼ := (hint aᵢ hi hMa_in).2.2
    have htri := d.dist_le_three_step aᵢ aⱼ (topChoice σ aᵢ) (Mtilde aᵢ)
    have h1 := hd.topChoice_dist_le aᵢ (assortativeMatching d aᵢ)
    have h2 : d.dist aⱼ (topChoice σ aᵢ) ≤ d.dist aⱼ (assortativeMatching d aⱼ) := by
      rw [htop_eq]; exact hd.topChoice_dist_le aⱼ (assortativeMatching d aⱼ)
    linarith
  · -- Case 4: `aᵢ ∈ A^*_in`, `aⱼ ∉ A^*_in`
    have hMi_in : assortativeMatching d aᵢ ∈ inlierSet σ := mem_optInlierAgents_iff.mp hi
    have hMj_out : assortativeMatching d aⱼ ∈ outlierSet σ :=
      mem_outlierSet_iff.mpr (by simpa [mem_optInlierAgents_iff] using hj)
    have hMj_pref := (mem_outlierSet_iff_extremes hd hn).mp hMj_out
    have hgeom := outlier_geometry hd hn hMj_out
    rcases hgeom.1 with hltL | hgtR
    · rcases le_or_gt (d.dist aᵢ bR) (d.dist aᵢ (assortativeMatching d aᵢ)) with hle | hlt
      · have htri := d.dist_le_three_step aᵢ aⱼ bR (Mtilde aᵢ)
        have h2 : d.dist aⱼ bR ≤ d.dist aⱼ (assortativeMatching d aⱼ) :=
          hd aⱼ bR _ (hMj_pref aⱼ).2
        linarith
      · have hMi_le_bR : d.itemPos (assortativeMatching d aᵢ) ≤ d.itemPos bR := by
          by_contra hnot
          have := exterior_dominance_right hd hn (not_le.mp hnot) aᵢ
          linarith
        have hMj_le_Mi : d.itemPos (assortativeMatching d aⱼ) ≤
            d.itemPos (assortativeMatching d aᵢ) := hgeom.2.1 hltL _ hMi_in
        have h2 : d.dist aⱼ bR ≤ d.dist aⱼ (assortativeMatching d aⱼ) :=
          hd aⱼ bR _ (hMj_pref aⱼ).2
        have hbet := d.dist_le_max_of_between aⱼ (assortativeMatching d aⱼ)
          (assortativeMatching d aᵢ) bR hMj_le_Mi hMi_le_bR
        have hmid : d.dist aⱼ (assortativeMatching d aᵢ) ≤ d.dist aⱼ (assortativeMatching d aⱼ) :=
          hbet.trans (max_le le_rfl h2)
        have htri := d.dist_le_three_step aᵢ aⱼ (assortativeMatching d aᵢ) (Mtilde aᵢ)
        linarith
    · rcases le_or_gt (d.dist aᵢ bL) (d.dist aᵢ (assortativeMatching d aᵢ)) with hle | hlt
      · have htri := d.dist_le_three_step aᵢ aⱼ bL (Mtilde aᵢ)
        have h2 : d.dist aⱼ bL ≤ d.dist aⱼ (assortativeMatching d aⱼ) :=
          hd aⱼ bL _ (hMj_pref aⱼ).1
        linarith
      · have hbL_le_Mi : d.itemPos bL ≤ d.itemPos (assortativeMatching d aᵢ) := by
          by_contra hnot
          have := exterior_dominance_left hd hn (not_le.mp hnot) aᵢ
          linarith
        have hMi_le_Mj : d.itemPos (assortativeMatching d aᵢ) ≤
            d.itemPos (assortativeMatching d aⱼ) := hgeom.2.2 hgtR _ hMi_in
        have h2 : d.dist aⱼ bL ≤ d.dist aⱼ (assortativeMatching d aⱼ) :=
          hd aⱼ bL _ (hMj_pref aⱼ).1
        have hbet := d.dist_le_max_of_between aⱼ bL (assortativeMatching d aᵢ)
          (assortativeMatching d aⱼ) hbL_le_Mi hMi_le_Mj
        have hmid : d.dist aⱼ (assortativeMatching d aᵢ) ≤ d.dist aⱼ (assortativeMatching d aⱼ) :=
          hbet.trans (max_le h2 le_rfl)
        have htri := d.dist_le_three_step aᵢ aⱼ (assortativeMatching d aᵢ) (Mtilde aᵢ)
        linarith
  · -- Case 3: `aᵢ ∉ A^*_in`, `aⱼ ∈ A^*_in`
    have hMi_out : assortativeMatching d aᵢ ∈ outlierSet σ :=
      mem_outlierSet_iff.mpr (by simpa [mem_optInlierAgents_iff] using hi)
    have hMa_in : Mtilde aᵢ ∈ inlierSet σ := hMj ▸ mem_optInlierAgents_iff.mp hj
    have hMi_pref := (mem_outlierSet_iff_extremes hd hn).mp hMi_out
    have hgeom := outlier_geometry hd hn hMi_out
    rcases hgeom.1 with hltL | hgtR
    · have hMi_le_Ma : d.itemPos (assortativeMatching d aᵢ) ≤ d.itemPos (Mtilde aᵢ) :=
        hgeom.2.1 hltL _ hMa_in
      rcases le_or_gt (d.itemPos (Mtilde aᵢ)) (d.itemPos bR) with hle | hgt
      · have h1 : d.dist aᵢ bR ≤ d.dist aᵢ (assortativeMatching d aᵢ) :=
          hd aᵢ bR _ (hMi_pref aᵢ).2
        have hbet := d.dist_le_max_of_between aᵢ (assortativeMatching d aᵢ) (Mtilde aᵢ) bR
          hMi_le_Ma hle
        have hle' : d.dist aᵢ (Mtilde aᵢ) ≤ d.dist aᵢ (assortativeMatching d aᵢ) :=
          hbet.trans (max_le le_rfl h1)
        linarith [d.dist_nonneg aⱼ (assortativeMatching d aⱼ)]
      · have h1 : d.dist aᵢ bR ≤ d.dist aᵢ (assortativeMatching d aᵢ) :=
          hd aᵢ bR _ (hMi_pref aᵢ).2
        have h2 : d.dist aⱼ bR ≤ d.dist aⱼ (assortativeMatching d aⱼ) :=
          hMj ▸ exterior_dominance_right hd hn hgt aⱼ
        have htri := d.dist_le_three_step aᵢ aⱼ bR (Mtilde aᵢ)
        linarith
    · have hMa_le_Mi : d.itemPos (Mtilde aᵢ) ≤ d.itemPos (assortativeMatching d aᵢ) :=
        hgeom.2.2 hgtR _ hMa_in
      rcases le_or_gt (d.itemPos bL) (d.itemPos (Mtilde aᵢ)) with hle | hlt
      · have h1 : d.dist aᵢ bL ≤ d.dist aᵢ (assortativeMatching d aᵢ) :=
          hd aᵢ bL _ (hMi_pref aᵢ).1
        have hbet := d.dist_le_max_of_between aᵢ bL (Mtilde aᵢ) (assortativeMatching d aᵢ)
          hle hMa_le_Mi
        have hle' : d.dist aᵢ (Mtilde aᵢ) ≤ d.dist aᵢ (assortativeMatching d aᵢ) :=
          hbet.trans (max_le h1 le_rfl)
        linarith [d.dist_nonneg aⱼ (assortativeMatching d aⱼ)]
      · have h1 : d.dist aᵢ bL ≤ d.dist aᵢ (assortativeMatching d aᵢ) :=
          hd aᵢ bL _ (hMi_pref aᵢ).1
        have h2 : d.dist aⱼ bL ≤ d.dist aⱼ (assortativeMatching d aⱼ) :=
          hMj ▸ exterior_dominance_left hd hn hlt aⱼ
        have htri := d.dist_le_three_step aᵢ aⱼ bL (Mtilde aᵢ)
        linarith
  · -- Case 2: `aᵢ, aⱼ ∉ A^*_in`
    have hMi_out : assortativeMatching d aᵢ ∈ outlierSet σ :=
      mem_outlierSet_iff.mpr (by simpa [mem_optInlierAgents_iff] using hi)
    have hMj_out : assortativeMatching d aⱼ ∈ outlierSet σ :=
      mem_outlierSet_iff.mpr (by simpa [mem_optInlierAgents_iff] using hj)
    have h1 : d.dist aᵢ bL ≤ d.dist aᵢ (assortativeMatching d aᵢ) :=
      hd aᵢ bL _ ((mem_outlierSet_iff_extremes hd hn).mp hMi_out aᵢ).1
    have h2 : d.dist aⱼ bL ≤ d.dist aⱼ (assortativeMatching d aⱼ) :=
      hd aⱼ bL _ ((mem_outlierSet_iff_extremes hd hn).mp hMj_out aⱼ).1
    have htri := d.dist_le_three_step aᵢ aⱼ bL (Mtilde aᵢ)
    linarith

/-- Per-metric top-`k` cost bound `cost_k(M, d) ≤ 3 · opt_k(d)` for any matching `M` returned by
Algorithm 1. -/
theorem reserved_outliers_topKCost_le {d : LineMetric n} {σ : Profile n} (hd : d.Consistent σ)
    (hn : 0 < n) {A_res : Finset (Fin n)} {M : Matching n}
    (hM : IsOrderMatchWithReservedOutliers σ hn A_res M) {k : ℕ} (hk : k ≤ n) :
    topKCost M d k ≤ 3 * optTopKCost d k := by
  obtain ⟨Mtilde, _, hcost, hint⟩ := cleanup_matching_exists hd hn hM
  rw [optTopKCost_eq_assortativeMatching d hk]
  refine (hcost k hk).trans ?_
  rw [topKCost_le_iff _ _ hk]
  intro T hT
  let φ : Equiv.Perm (Fin n) := Mtilde.trans (assortativeMatching d).symm
  let T' : Finset (Fin n) := T.image φ
  have hT'_card : T'.card = k := by
    rw [Finset.card_image_of_injective _ φ.injective, hT]
  calc
    ∑ a ∈ T, d.dist a (Mtilde a)
      ≤ ∑ a ∈ T, (d.dist a (assortativeMatching d a) +
          2 * d.dist (φ a) (assortativeMatching d (φ a))) :=
        Finset.sum_le_sum fun a _ ↦ pointwise_charge_of_internal hd hn hint a
    _ = (∑ a ∈ T, d.dist a (assortativeMatching d a)) +
          2 * ∑ a ∈ T, d.dist (φ a) (assortativeMatching d (φ a)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (∑ a ∈ T, d.dist a (assortativeMatching d a)) +
          2 * ∑ a' ∈ T', d.dist a' (assortativeMatching d a') := by
        congr 2
        exact (Finset.sum_image (f := fun a' ↦ d.dist a' (assortativeMatching d a'))
          (fun x _ y _ h ↦ φ.injective h)).symm
    _ ≤ topKCost (assortativeMatching d) d k + 2 * topKCost (assortativeMatching d) d k := by
        linarith [sum_le_topKCost (assortativeMatching d) d hT,
          sum_le_topKCost (assortativeMatching d) d hT'_card]
    _ = 3 * topKCost (assortativeMatching d) d k := by ring

/-- **Theorem (`thm:reserved-outliers`)**:
For every instance `σ` and every `k ∈ {1, ..., n}`, any matching `M` returned by Algorithm 1
(`alg:reserved-outliers`) satisfies `distortion_k(M, σ) ≤ 3`. -/
theorem reserved_outliers_distortion_le_three (σ : Profile n) (hn : 0 < n)
    {A_res : Finset (Fin n)} {M : Matching n}
    (hM : IsOrderMatchWithReservedOutliers σ hn A_res M) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    instanceDistortion M σ k ≤ 3 := by
  rw [instanceDistortion_le_iff]
  intro d hd
  have hle := distortion_le_of_mul hk1 hkn (reserved_outliers_topKCost_le hd hn hM hkn)
  simpa using hle

end DistortionBound

end Papers.arxiv_2607_09038
