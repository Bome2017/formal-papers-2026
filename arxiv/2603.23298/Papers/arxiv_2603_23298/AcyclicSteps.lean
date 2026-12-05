/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Valentin Clarisse,
   "Kruskal-style algorithm for cubic Schrödinger equation molecule reduction",
   arXiv:2603.23298, https://arxiv.org/abs/2603.23298. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Kruskal
public import Papers.arxiv_2603_23298.Defs

import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic

/-!
# Acyclic Step Transitions and Table 1 Invariants for Molecule Reduction

Formalizes Section 3.1, Table 1, and Proposition 1.3 of
*Kruskal-style algorithm for cubic Schrödinger equation molecule reduction* (`arXiv:2603.23298v2`),
inside `namespace Papers.arxiv_2603_23298`:
* **Table 1 & normal/good step invariants**: `StepKind.IsTableDeltaChi`,
  `StepKind.isNormalStepDelta_of_normal`, `StepKind.isNormalStepDelta_of_tb_br`,
  `StepKind.isGoodStepDelta_of_G`, `StepKind.isNormal_or_isGood`, and `StepKind.deltaKappa_nonpos`.
* **Removed and added bonds across reduction transitions**: `Molecule.removedBonds_subset`,
  `Molecule.removedBonds_finite`, `ReductionStep.removedBonds_subset`,
  `ReductionStep.removedBonds_finite`, `ReductionStep.vertexSet_eq`,
  `ReductionStep.graph_le_of_ne`, `ReductionStep.addedBonds_eq_empty_of_ne`,
  `ReductionStep.addedBonds_threeSThreeThreeG`, `ReductionStep.addedBonds_threeDThreeThreeG`, and
  `ReductionStep.removedBonds_br`.
* **Proposition 1.3 & step-specific refinements**: `acyclic_steps`,
  `acyclic_steps_componentCount`, `acyclic_steps_of_finite`, `acyclic_step_br_forces_bridge`,
  `acyclic_step_threeSThreeThreeG_synthetic_redundant`,
  `acyclic_step_threeDThreeThreeG_synthetic_redundant`, `acyclic_step_scanSafeEdges`, and
  `acyclic_step_scanSafeEdges_exists`.

## Source correspondence

Corresponds to `Algorithme_kruskal_NLS.tex` (lines 917–919 &
1596–2092):
* Section 3.1 (lines 1598–1605) & Table 1 (lines 1996–2092):
  `StepKind.IsTableDeltaChi`, `StepKind.isNormalStepDelta_of_normal`,
  `StepKind.isGoodStepDelta_of_G`, `StepKind.isNormal_or_isGood`, `StepKind.deltaKappa_nonpos`.
* Proposition 1.3 (lines 917–919 & 1609–1992): `acyclic_steps`,
  `acyclic_steps_componentCount`, `acyclic_steps_of_finite`, `acyclic_step_br_forces_bridge`,
  `acyclic_step_threeSThreeThreeG_synthetic_redundant`,
  `acyclic_step_threeDThreeThreeG_synthetic_redundant`, `acyclic_step_scanSafeEdges`,
  `acyclic_step_scanSafeEdges_exists`.
-/

@[expose] public section

namespace Papers.arxiv_2603_23298

open Set Graph
open scoped BigOperators Graph

/-! ### Table 1 Invariants and Normal vs. Good Reduction Steps -/

namespace StepKind

/-- Admissible Euler-characteristic variation `Δχ` prescribed by Table `\ref{long_table}`
(lines 1999–2091) for each reduction step kind `k`. -/
def IsTableDeltaChi (k : StepKind) (χ : ℤ) : Prop := match k with
  | .daZero => χ ≤ 0
  | .daDegFour => χ ≤ -2
  | .tbOne | .tbTwo | .br => True
  | .threeSThreeOne | .threeSThreeTwoG | .threeDThreeOne | .threeDThreeTwoG
  | .threeDThreeFourG | .threeDThreeFiveG | .threeSTwoG | .threeROne => χ = -2
  | .threeSThreeThreeG | .threeDThreeThreeG | .twoROne | .twoRTwoG
  | .twoRThree | .twoRFour | .twoRFive => χ = -1
  | .threeDFourG => χ = -3
  | .threeSThreeFourG | .threeSThreeFiveG => χ = -3 ∨ χ = -2
  | .threeDThreeSixG | .threeRTwoG => χ = -5 ∨ χ = -4

theorem isTableDeltaChi_def (k : StepKind) (χ : ℤ) :
    k.IsTableDeltaChi χ ↔ match k with
      | .daZero => χ ≤ 0
      | .daDegFour => χ ≤ -2
      | .tbOne | .tbTwo | .br => True
      | .threeSThreeOne | .threeSThreeTwoG | .threeDThreeOne | .threeDThreeTwoG
      | .threeDThreeFourG | .threeDThreeFiveG | .threeSTwoG | .threeROne => χ = -2
      | .threeSThreeThreeG | .threeDThreeThreeG | .twoROne | .twoRTwoG
      | .twoRThree | .twoRFour | .twoRFive => χ = -1
      | .threeDFourG => χ = -3
      | .threeSThreeFourG | .threeSThreeFiveG => χ = -3 ∨ χ = -2
      | .threeDThreeSixG | .threeRTwoG => χ = -5 ∨ χ = -4 := Iff.rfl

/-- Every normal reduction step (`3S3-1`, `3D3-1`, `3R-1`, `2R-1`, `2R-3`, `2R-4`, `2R-5`)
satisfies the normal identity `Δγ = Δχ` (`StepKind.IsNormalStepDelta`). -/
theorem isNormalStepDelta_of_normal {k : StepKind}
    (hk : k = .threeSThreeOne ∨ k = .threeDThreeOne ∨ k = .threeROne ∨
      k = .twoROne ∨ k = .twoRThree ∨ k = .twoRFour ∨ k = .twoRFive)
    (d : ℕ) {χ : ℤ} (hχ : k.IsTableDeltaChi χ) :
    IsNormalStepDelta (k.deltaGamma d χ) χ := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [isTableDeltaChi_def] at hχ <;>
    subst hχ <;>
    simp [isNormalStepDelta_def, deltaGamma_def]

/-- Steps `TB1`, `TB2`, and `BR` satisfy `Δγ = Δχ` identically for all `χ : ℤ`. -/
theorem isNormalStepDelta_of_tb_br {k : StepKind}
    (hk : k = .tbOne ∨ k = .tbTwo ∨ k = .br) (d : ℕ) (χ : ℤ) :
    IsNormalStepDelta (k.deltaGamma d χ) χ := by
  rcases hk with rfl | rfl | rfl <;> simp [isNormalStepDelta_def, deltaGamma_def]

private lemma inv_six_mul_le_inv_four_mul {d : ℕ} (hd : 2 ≤ d) :
    1 / (6 * ((d : ℝ) - 1)) ≤ 1 / (4 * ((d : ℝ) - 1)) := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private lemma inv_six_mul_le_inv_three_mul {d : ℕ} (hd : 2 ≤ d) :
    1 / (6 * ((d : ℝ) - 1)) ≤ 1 / (3 * ((d : ℝ) - 1)) := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- Every `G`-labelled step in Table `\ref{long_table}` satisfies the good-step inequality
`Δγ ≥ Δχ + 1 / (6 * (d - 1))` (`StepKind.IsGoodStepDelta`) for all `d ≥ 2`. -/
theorem isGoodStepDelta_of_G {k : StepKind}
    (hk : k = .threeSThreeTwoG ∨ k = .threeSThreeThreeG ∨ k = .threeSThreeFourG ∨
      k = .threeSThreeFiveG ∨ k = .threeDThreeTwoG ∨ k = .threeDThreeThreeG ∨
      k = .threeDThreeFourG ∨ k = .threeDThreeFiveG ∨ k = .threeDThreeSixG ∨
      k = .threeDFourG ∨ k = .threeSTwoG ∨ k = .threeRTwoG ∨ k = .twoRTwoG)
    {d : ℕ} (hd : 2 ≤ d) {χ : ℤ} (hχ : k.IsTableDeltaChi χ) :
    IsGoodStepDelta d (k.deltaGamma d χ) χ := by
  have h4 := inv_six_mul_le_inv_four_mul hd
  have h3 := inv_six_mul_le_inv_three_mul hd
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [isTableDeltaChi_def] at hχ; subst hχ
    simp [isGoodStepDelta_def, deltaGamma_def]
  · simp only [isTableDeltaChi_def] at hχ; subst hχ
    simp [isGoodStepDelta_def, deltaGamma_def]
  · simp [isGoodStepDelta_def, deltaGamma_def]
  · simp [isGoodStepDelta_def, deltaGamma_def]
  · simp only [isTableDeltaChi_def] at hχ; subst hχ
    simp only [isGoodStepDelta_def, deltaGamma_def, Int.cast_neg, Int.cast_ofNat]
    linarith
  · simp only [isTableDeltaChi_def] at hχ; subst hχ
    simp only [isGoodStepDelta_def, deltaGamma_def, Int.cast_neg, Int.cast_one]
    linarith
  · simp only [isTableDeltaChi_def] at hχ; subst hχ
    simp only [isGoodStepDelta_def, deltaGamma_def, Int.cast_neg, Int.cast_ofNat]
    linarith
  · simp only [isTableDeltaChi_def] at hχ; subst hχ
    simp only [isGoodStepDelta_def, deltaGamma_def, Int.cast_neg, Int.cast_ofNat]
    linarith
  · simp [isGoodStepDelta_def, deltaGamma_def]
  · simp only [isTableDeltaChi_def] at hχ; subst hχ
    simp only [isGoodStepDelta_def, deltaGamma_def, Int.cast_neg, Int.cast_ofNat]
    linarith
  · simp only [isTableDeltaChi_def] at hχ; subst hχ
    simp only [isGoodStepDelta_def, deltaGamma_def, Int.cast_neg, Int.cast_ofNat]
    linarith
  · simp only [isTableDeltaChi_def] at hχ
    simp only [isGoodStepDelta_def, deltaGamma_def]
    linarith
  · simp only [isTableDeltaChi_def] at hχ; subst hχ
    simp only [isGoodStepDelta_def, deltaGamma_def, Int.cast_neg, Int.cast_one]
    linarith

/-- **Normal/Good Step Dichotomy** (`Algorithme_kruskal_NLS.tex`, lines 1598–1604): every reduction
step `k` other than `.daZero`, `.daDegFour`, `.tbOne`, `.tbTwo`, `.br` is either normal
(`Δγ = Δχ`) or good (`Δγ ≥ Δχ + 1 / (6 * (d - 1))`) for `d ≥ 2`. -/
theorem isNormal_or_isGood (k : StepKind) (hda0 : k ≠ .daZero) (hda4 : k ≠ .daDegFour)
    (htb1 : k ≠ .tbOne) (htb2 : k ≠ .tbTwo) (hbr : k ≠ .br)
    {d : ℕ} (hd : 2 ≤ d) {χ : ℤ} (hχ : k.IsTableDeltaChi χ) :
    IsNormalStepDelta (k.deltaGamma d χ) χ ∨ IsGoodStepDelta d (k.deltaGamma d χ) χ := by
  cases k with
  | daZero => exact absurd rfl hda0
  | daDegFour => exact absurd rfl hda4
  | tbOne => exact absurd rfl htb1
  | tbTwo => exact absurd rfl htb2
  | br => exact absurd rfl hbr
  | threeSThreeOne | threeDThreeOne | threeROne | twoROne | twoRThree | twoRFour | twoRFive =>
    exact Or.inl (isNormalStepDelta_of_normal (by simp) d hχ)
  | threeSThreeTwoG | threeSThreeThreeG | threeSThreeFourG | threeSThreeFiveG
  | threeDThreeTwoG | threeDThreeThreeG | threeDThreeFourG | threeDThreeFiveG
  | threeDThreeSixG | threeDFourG | threeSTwoG | threeRTwoG | twoRTwoG =>
    exact Or.inr (isGoodStepDelta_of_G (by simp) hd hχ)

/-- Across every reduction step in Table `\ref{long_table}`, `Δκ ≤ 0`. -/
theorem deltaKappa_nonpos (k : StepKind) : k.deltaKappa ≤ 0 := by
  cases k <;> simp [deltaKappa_def]

end StepKind

/-! ### Removed and Added Bonds Across Reduction Steps -/

namespace Molecule

/-- Removed bonds of any transition `M ↦ M'` form a subset of `E(M.graph)`. -/
theorem removedBonds_subset {α β : Type*} (M M' : Molecule α β) :
    M.removedBonds M' ⊆ E(M.graph) :=
  Set.sdiff_subset

/-- Removed bonds of any transition `M ↦ M'` form a finite set since `E(M.graph).Finite`. -/
theorem removedBonds_finite {α β : Type*} (M M' : Molecule α β) :
    (M.removedBonds M').Finite :=
  M.edgeSet_finite.sdiff

end Molecule

namespace ReductionStep

/-- Removed bonds in any reduction step `ReductionStep S k M M'` lie inside `E(M.graph)`. -/
theorem removedBonds_subset {α β : Type*} {S : Set α} {k : StepKind} {M M' : Molecule α β}
    (_h : ReductionStep S k M M') : M.removedBonds M' ⊆ E(M.graph) :=
  M.removedBonds_subset M'

/-- Removed bonds in any reduction step `ReductionStep S k M M'` form a finite set. -/
theorem removedBonds_finite {α β : Type*} {S : Set α} {k : StepKind} {M M' : Molecule α β}
    (_h : ReductionStep S k M M') : (M.removedBonds M').Finite :=
  M.removedBonds_finite M'

/-- Every reduction step preserves the vertex set (`V(M'.graph) = V(M.graph)`). -/
theorem vertexSet_eq {α β : Type*} {S : Set α} {k : StepKind} {M M' : Molecule α β}
    (h : ReductionStep S k M M') : V(M'.graph) = V(M.graph) := by
  induction h with
  | br _ _ _ _ _ _ hEq _ =>
    rw [hEq, vertexSet_deleteEdges]
  | threeSThreeThreeG _ _ _ _ _ _ _ _ _ _ _ _ _ hv₃ hv₅ _ _ _ _ _ _ _ hEq _ _ =>
    rw [hEq, vertexSet_addDirectedBond _ (by simpa using hv₃) (by simpa using hv₅),
      vertexSet_isolateVerts]
  | threeDThreeThreeG _ _ _ _ _ _ _ _ _ _ _ _ _ hv₃ hv₄ _ _ _ _ _ _ _ hEq _ _ =>
    rw [hEq, vertexSet_addDirectedBond _ (by simpa using hv₄) (by simpa using hv₃),
      vertexSet_isolateVerts]
  | _ =>
    rename_i hT
    obtain ⟨hEq, _⟩ := hT
    rw [hEq, vertexSet_isolateVerts]

/-- Every reduction step other than `3S3-3G` and `3D3-3G` yields a subgraph `M'.graph ≤ M.graph`. -/
theorem graph_le_of_ne {α β : Type*} {S : Set α} {k : StepKind} {M M' : Molecule α β}
    (h : ReductionStep S k M M') (hk1 : k ≠ .threeSThreeThreeG) (hk2 : k ≠ .threeDThreeThreeG) :
    M'.graph ≤ M.graph := by
  induction h with
  | br _ _ _ _ _ _ hEq _ =>
    exact hEq ▸ Graph.deleteEdges_le
  | threeSThreeThreeG => exact absurd rfl hk1
  | threeDThreeThreeG => exact absurd rfl hk2
  | _ =>
    rename_i hT
    obtain ⟨hEq, _⟩ := hT
    exact hEq ▸ isolateVerts_le _ _

/-- Every reduction step other than `3S3-3G` and `3D3-3G` adds zero synthetic bonds
(`M.addedBonds M' = ∅`). -/
theorem addedBonds_eq_empty_of_ne {α β : Type*} {S : Set α} {k : StepKind} {M M' : Molecule α β}
    (h : ReductionStep S k M M') (hk1 : k ≠ .threeSThreeThreeG) (hk2 : k ≠ .threeDThreeThreeG) :
    M.addedBonds M' = ∅ :=
  Set.sdiff_eq_empty.mpr (h.graph_le_of_ne hk1 hk2).edgeSet_mono

private lemma exists_isLink_of_edgeMultiplicity_pos {α β : Type*} (G : Graph α β) (u w : α)
    (hpos : 0 < G.edgeMultiplicity u w) : ∃ e, G.IsLink e u w := by
  rw [Graph.edgeMultiplicity_def] at hpos
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  exact ⟨e, by simpa using he⟩

private lemma mem_removedBonds_of_addDirectedBond_isolateVerts {α β : Type*}
    {M M' : Molecule α β} {U : Set α} {u w : α} {eNew e : β}
    (heNew : eNew ∉ E(M.graph))
    (hEq : M'.graph = addDirectedBond (isolateVerts M.graph U) u w eNew)
    {v : α} (hvU : v ∈ U) (hinc : M.graph.Inc e v) :
    e ∈ M.removedBonds M' := by
  refine ⟨hinc.edge_mem, fun heM' ↦ ?_⟩
  rw [hEq, edgeSet_addDirectedBond, edgeSet_isolateVerts, mem_insert_iff, mem_sdiff] at heM'
  rcases heM' with rfl | ⟨_, hnotU⟩
  · exact heNew hinc.edge_mem
  · exact hnotU (mem_iUnion₂.mpr ⟨v, hvU, hinc⟩)

/-- In Step `3S3-3G`, `M.addedBonds M' = {eNew}` where `eNew ∉ E(M.graph)` links `v₃` and `v₅`,
while `e₂` (linking `v₃, v₁`), `e₄` (linking `v₂, v₅`), and the bond `e₁` linking `v₁, v₂` all
belong to `M.removedBonds M'`. -/
theorem addedBonds_threeSThreeThreeG {α β : Type*} {S : Set α} {M M' : Molecule α β}
    (h : ReductionStep S .threeSThreeThreeG M M') :
    ∃ (v₁ v₂ v₃ v₅ : α) (e₁ e₂ e₄ eNew : β),
      v₁ ≠ v₂ ∧ v₃ ≠ v₅ ∧ v₃ ≠ v₁ ∧ v₃ ≠ v₂ ∧ v₅ ≠ v₁ ∧ v₅ ≠ v₂ ∧
      M.graph.IsLink e₁ v₁ v₂ ∧ M.graph.IsLink e₂ v₃ v₁ ∧ M.graph.IsLink e₄ v₂ v₅ ∧
      e₁ ∈ M.removedBonds M' ∧ e₂ ∈ M.removedBonds M' ∧ e₄ ∈ M.removedBonds M' ∧
      eNew ∉ E(M.graph) ∧ M.addedBonds M' = {eNew} ∧ M'.graph.IsLink eNew v₃ v₅ := by
  generalize hk : StepKind.threeSThreeThreeG = k at h
  cases h with
  | threeSThreeThreeG v₁ v₂ v₃ v₅ e₂ e₄ eNew hv₁₂ hv₃₅ hv₃₁ hv₃₂ hv₅₁ hv₅₂
      _ _ _ _ hmult _ he₂ he₄ heNew hEq _ _ =>
    obtain ⟨e₁, he₁⟩ := exists_isLink_of_edgeMultiplicity_pos M.graph v₁ v₂ (by omega)
    have he₁_rem : e₁ ∈ M.removedBonds M' :=
      mem_removedBonds_of_addDirectedBond_isolateVerts heNew hEq (by simp) he₁.inc_left
    have he₂_rem : e₂ ∈ M.removedBonds M' :=
      mem_removedBonds_of_addDirectedBond_isolateVerts heNew hEq (by simp) he₂.inc_right
    have he₄_rem : e₄ ∈ M.removedBonds M' :=
      mem_removedBonds_of_addDirectedBond_isolateVerts heNew hEq (by simp) he₄.inc_left
    have hadd : M.addedBonds M' = {eNew} := by
      ext e
      simp only [Molecule.mem_addedBonds_iff, hEq, edgeSet_addDirectedBond, edgeSet_isolateVerts,
        mem_insert_iff, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | ⟨heM, _⟩, hnotM⟩
        · rfl
        · exact absurd heM hnotM
      · rintro rfl
        exact ⟨Or.inl rfl, heNew⟩
    have heNew_not_iso : eNew ∉ E(isolateVerts M.graph {v₁, v₂}) := by
      rw [edgeSet_isolateVerts]; exact fun hmem ↦ heNew hmem.1
    have hlinkNew : M'.graph.IsLink eNew v₃ v₅ := by
      rw [hEq, addDirectedBond_isLink]
      exact Or.inr ⟨rfl, heNew_not_iso, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨v₁, v₂, v₃, v₅, e₁, e₂, e₄, eNew, hv₁₂, hv₃₅, hv₃₁, hv₃₂, hv₅₁, hv₅₂,
      he₁, he₂, he₄, he₁_rem, he₂_rem, he₄_rem, heNew, hadd, hlinkNew⟩
  | _ => cases hk

/-- In Step `3D3-3G`, `M.addedBonds M' = {eNew}` where `eNew ∉ E(M.graph)` links `v₄` and `v₃`,
while `e₃` (linking `v₁, v₃`), `e₄` (linking `v₄, v₂`), and a bond `e₁` linking `v₁, v₂` all
belong to `M.removedBonds M'`. -/
theorem addedBonds_threeDThreeThreeG {α β : Type*} {S : Set α} {M M' : Molecule α β}
    (h : ReductionStep S .threeDThreeThreeG M M') :
    ∃ (v₁ v₂ v₃ v₄ : α) (e₁ e₃ e₄ eNew : β),
      v₁ ≠ v₂ ∧ v₃ ≠ v₄ ∧ v₃ ≠ v₁ ∧ v₃ ≠ v₂ ∧ v₄ ≠ v₁ ∧ v₄ ≠ v₂ ∧
      M.graph.IsLink e₁ v₁ v₂ ∧ M.graph.IsLink e₃ v₁ v₃ ∧ M.graph.IsLink e₄ v₄ v₂ ∧
      e₁ ∈ M.removedBonds M' ∧ e₃ ∈ M.removedBonds M' ∧ e₄ ∈ M.removedBonds M' ∧
      eNew ∉ E(M.graph) ∧ M.addedBonds M' = {eNew} ∧ M'.graph.IsLink eNew v₄ v₃ := by
  generalize hk : StepKind.threeDThreeThreeG = k at h
  cases h with
  | threeDThreeThreeG v₁ v₂ v₃ v₄ e₃ e₄ eNew hv₁₂ hv₃₄ hv₃₁ hv₃₂ hv₄₁ hv₄₂
      _ _ _ _ hmult _ he₃ he₄ heNew hEq _ _ =>
    obtain ⟨e₁, he₁⟩ := exists_isLink_of_edgeMultiplicity_pos M.graph v₁ v₂ (by omega)
    have he₁_rem : e₁ ∈ M.removedBonds M' :=
      mem_removedBonds_of_addDirectedBond_isolateVerts heNew hEq (by simp) he₁.inc_left
    have he₃_rem : e₃ ∈ M.removedBonds M' :=
      mem_removedBonds_of_addDirectedBond_isolateVerts heNew hEq (by simp) he₃.inc_left
    have he₄_rem : e₄ ∈ M.removedBonds M' :=
      mem_removedBonds_of_addDirectedBond_isolateVerts heNew hEq (by simp) he₄.inc_right
    have hadd : M.addedBonds M' = {eNew} := by
      ext e
      simp only [Molecule.mem_addedBonds_iff, hEq, edgeSet_addDirectedBond, edgeSet_isolateVerts,
        mem_insert_iff, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | ⟨heM, _⟩, hnotM⟩
        · rfl
        · exact absurd heM hnotM
      · rintro rfl
        exact ⟨Or.inl rfl, heNew⟩
    have heNew_not_iso : eNew ∉ E(isolateVerts M.graph {v₁, v₂}) := by
      rw [edgeSet_isolateVerts]; exact fun hmem ↦ heNew hmem.1
    have hlinkNew : M'.graph.IsLink eNew v₄ v₃ := by
      rw [hEq, addDirectedBond_isLink]
      exact Or.inr ⟨rfl, heNew_not_iso, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨v₁, v₂, v₃, v₄, e₁, e₃, e₄, eNew, hv₁₂, hv₃₄, hv₃₁, hv₃₂, hv₄₁, hv₄₂,
      he₁, he₃, he₄, he₁_rem, he₃_rem, he₄_rem, heNew, hadd, hlinkNew⟩
  | _ => cases hk

/-- In Step `BR`, `M.removedBonds M' = {e}` where `e` is a bridge of `M.graph` linking `v₁` and
`v₂`. -/
theorem removedBonds_br {α β : Type*} {S : Set α} {M M' : Molecule α β}
    (h : ReductionStep S .br M M') :
    ∃ (v₁ v₂ : α) (e : β),
      M.HasNoTripleBond ∧ M.graph.IsLink e v₁ v₂ ∧ M.graph.IsBridge e ∧
      M'.graph = M.graph.deleteEdges {e} ∧ M.removedBonds M' = {e} := by
  generalize hk : StepKind.br = k at h
  cases h with
  | br v₁ v₂ e hntb hlink hbr hEq _ =>
    refine ⟨v₁, v₂, e, hntb, hlink, hbr, hEq, ?_⟩
    ext f
    simp only [Molecule.mem_removedBonds_iff, hEq, edgeSet_deleteEdges, mem_sdiff,
      mem_singleton_iff]
    constructor
    · rintro ⟨hfE, hnot⟩
      by_contra hne
      exact hnot ⟨hfE, hne⟩
    · rintro rfl
      exact ⟨hlink.edge_mem, fun hmem ↦ hmem.2 rfl⟩
  | _ => cases hk

end ReductionStep

/-! ### Proposition `\ref{acyclic_steps}` and Step-Specific Acyclic Refinements -/

/-- Any graph `G` whose edge set is disjoint from `M.removedBonds M'` is compatible with
`M.graph.restrict (M.removedBonds M')`. -/
theorem Molecule.compatible_restrict_removedBonds_of_disjoint {α β : Type*} {G : Graph α β}
    (M M' : Molecule α β) (hdisj : Disjoint E(G) (M.removedBonds M')) :
    G.Compatible (M.graph.restrict (M.removedBonds M')) := by
  intro e heG heH _ _
  rw [Graph.edgeSet_restrict, mem_inter_iff] at heH
  exact absurd heH.2 (Set.disjoint_left.mp hdisj heG)

/-- Any graph `G` with `Disjoint E(G) E(M.graph)` is compatible with
`M.graph.restrict (M.removedBonds M')`. -/
theorem Molecule.compatible_restrict_removedBonds {α β : Type*} {G : Graph α β}
    (M M' : Molecule α β) (hdisj : Disjoint E(G) E(M.graph)) :
    G.Compatible (M.graph.restrict (M.removedBonds M')) :=
  M.compatible_restrict_removedBonds_of_disjoint M' (hdisj.mono_right (M.removedBonds_subset M'))

/-- Reduction-step alias for `Molecule.compatible_restrict_removedBonds`. -/
theorem ReductionStep.compatible_removedBonds {α β : Type*} {S : Set α} {k : StepKind}
    {M M' : Molecule α β} (_h : ReductionStep S k M M') {G : Graph α β}
    (hdisj : Disjoint E(G) E(M.graph)) :
    G.Compatible (M.graph.restrict (M.removedBonds M')) :=
  M.compatible_restrict_removedBonds M' hdisj

private lemma unionRestrict_removedBonds_empty_eq_left {α β : Type*} {G : Graph α β}
    {M M' : Molecule α β} (hComp : G.Compatible (M.graph.restrict (M.removedBonds M')))
    (hV : V(M.graph) ⊆ V(G)) :
    hComp.unionRestrict ∅ = G := by
  refine Graph.ext ?_ ?_
  · simp [Set.union_eq_left.mpr hV]
  · intro e x y
    simp only [hComp.unionRestrict_isLink, mem_empty_iff_false, false_and, or_false]

/-- Updating `G` by `ΔE` preserves the vertex set `V(G)` whenever `V(M.graph) ⊆ V(G)`. -/
theorem vertexSet_unionRestrict_removedBonds {α β : Type*} {G : Graph α β}
    {M M' : Molecule α β} (hComp : G.Compatible (M.graph.restrict (M.removedBonds M')))
    (hV : V(M.graph) ⊆ V(G)) (ΔE : Set β) :
    V(hComp.unionRestrict ΔE) = V(G) := by
  simp [Set.union_eq_left.mpr hV]

/-- **Proposition `\ref{acyclic_steps}`** (`Algorithme_kruskal_NLS.tex`, lines 917–919 &
1609–1992): for any reduction step `ReductionStep S k M M'` and any forest `G` (`G.IsForest`)
with `V(M.graph) ⊆ V(G)` and `Disjoint E(G) E(M.graph)`, there exists a maximum-cardinality
subset `ΔE ⊆ M.removedBonds M'` such that `G' = hComp.unionRestrict ΔE` is a forest, has the
exact same vertex reachability relation as `hComp.union = G ∪ (M.graph ↾ M.removedBonds M')`,
and maximizes `ncard` among all cycle-free subsets of `M.removedBonds M'`. -/
theorem acyclic_steps {α β : Type*} {S : Set α} {k : StepKind} {M M' : Molecule α β}
    (hStep : ReductionStep S k M M') {G : Graph α β} (hGF : G.IsForest)
    (_hV : V(M.graph) ⊆ V(G)) (hdisj : Disjoint E(G) E(M.graph)) :
    let hComp := hStep.compatible_removedBonds hdisj
    ∃ ΔE ⊆ M.removedBonds M',
      (hComp.unionRestrict ΔE).IsForest ∧
      (hComp.unionRestrict ΔE).Reachable = hComp.union.Reachable ∧
      ∀ S' ⊆ M.removedBonds M', (hComp.unionRestrict S').IsForest → S'.ncard ≤ ΔE.ncard := by
  intro hComp
  have hE_eq : E(M.graph.restrict (M.removedBonds M')) = M.removedBonds M' := by
    simp [Set.inter_eq_right.mpr hStep.removedBonds_subset]
  have hdisj' : Disjoint E(G) E(M.graph.restrict (M.removedBonds M')) := by
    rw [hE_eq]; exact hdisj.mono_right hStep.removedBonds_subset
  have hHfin : E(M.graph.restrict (M.removedBonds M')).Finite := by
    rw [hE_eq]; exact hStep.removedBonds_finite
  obtain ⟨ΔE, hΔEH, hF, hreach, hmax⟩ :=
    hComp.exists_maxCard_isForest_unionRestrict hGF hdisj' hHfin
  rw [hE_eq] at hΔEH hmax
  exact ⟨ΔE, hΔEH, hF, hreach, hmax⟩

/-- Component-merging identity for Proposition `\ref{acyclic_steps}` when `V(G)` is finite:
any maximal cycle-free batch `ΔE ⊆ M.removedBonds M'` satisfies
`ΔE.ncard + hComp.union.componentCount = (hComp.unionRestrict ∅).componentCount`. -/
theorem acyclic_steps_componentCount {α β : Type*} {S : Set α} {k : StepKind}
    {M M' : Molecule α β} (hStep : ReductionStep S k M M') {G : Graph α β} [Finite V(G)]
    (hGF : G.IsForest) (hdisj : Disjoint E(G) E(M.graph)) {ΔE : Set β}
    (hmax : Maximal (fun S' ↦ S' ⊆ M.removedBonds M' ∧
      ((hStep.compatible_removedBonds hdisj).unionRestrict S').IsForest) ΔE) :
    ΔE.ncard + (hStep.compatible_removedBonds hdisj).union.componentCount =
      ((hStep.compatible_removedBonds hdisj).unionRestrict ∅).componentCount := by
  let hComp := hStep.compatible_removedBonds hdisj
  have hE_eq : E(M.graph.restrict (M.removedBonds M')) = M.removedBonds M' := by
    simp [Set.inter_eq_right.mpr hStep.removedBonds_subset]
  have hdisj' : Disjoint E(G) E(M.graph.restrict (M.removedBonds M')) := by
    rw [hE_eq]; exact hdisj.mono_right hStep.removedBonds_subset
  have : Finite V(M.graph.restrict (M.removedBonds M')) := by
    simpa using M.vertexSet_finite.to_subtype
  have hmax' : Maximal (fun S' ↦ S' ⊆ E(M.graph.restrict (M.removedBonds M')) ∧
      (hComp.unionRestrict S').IsForest) ΔE := by
    simpa only [hE_eq] using hmax
  exact hComp.ncard_add_componentCount_union hGF hdisj' hmax'

/-- Existential form of Proposition `\ref{acyclic_steps}` including the component-merging
identity when `[Finite V(G)]`. -/
theorem acyclic_steps_of_finite {α β : Type*} {S : Set α} {k : StepKind} {M M' : Molecule α β}
    (hStep : ReductionStep S k M M') {G : Graph α β} [Finite V(G)] (hGF : G.IsForest)
    (_hV : V(M.graph) ⊆ V(G)) (hdisj : Disjoint E(G) E(M.graph)) :
    let hComp := hStep.compatible_removedBonds hdisj
    ∃ ΔE ⊆ M.removedBonds M',
      (hComp.unionRestrict ΔE).IsForest ∧
      (hComp.unionRestrict ΔE).Reachable = hComp.union.Reachable ∧
      (∀ S' ⊆ M.removedBonds M', (hComp.unionRestrict S').IsForest → S'.ncard ≤ ΔE.ncard) ∧
      ΔE.ncard + hComp.union.componentCount = (hComp.unionRestrict ∅).componentCount := by
  intro hComp
  have hE_eq : E(M.graph.restrict (M.removedBonds M')) = M.removedBonds M' := by
    simp [Set.inter_eq_right.mpr hStep.removedBonds_subset]
  have hdisj' : Disjoint E(G) E(M.graph.restrict (M.removedBonds M')) := by
    rw [hE_eq]; exact hdisj.mono_right hStep.removedBonds_subset
  have hHfin : E(M.graph.restrict (M.removedBonds M')).Finite := by
    rw [hE_eq]; exact hStep.removedBonds_finite
  obtain ⟨ΔE, hΔEH, hF, hreach, hmaxCard⟩ :=
    hComp.exists_maxCard_isForest_unionRestrict hGF hdisj' hHfin
  rw [hE_eq] at hΔEH hmaxCard
  have hmax : Maximal (fun S' ↦ S' ⊆ M.removedBonds M' ∧ (hComp.unionRestrict S').IsForest) ΔE := by
    have hiff := hComp.maximal_isForest_unionRestrict_iff_maxCard hGF hdisj' hHfin (ΔE := ΔE)
    rw [hE_eq] at hiff
    exact hiff.mpr ⟨hΔEH, hF, hmaxCard⟩
  exact ⟨ΔE, hΔEH, hF, hreach, hmaxCard,
    acyclic_steps_componentCount hStep hGF hdisj hmax⟩

/-- **Step `BR` Bridge Uniqueness** (`Algorithme_kruskal_NLS.tex`, lines 1667–1688): in a
bridge reduction step `ReductionStep S .br M M'` removing bridge `e` of `M.graph`, whenever
`G ≤ M.graph`, `V(M.graph) ⊆ V(G)`, and `Disjoint E(G) (M.removedBonds M')` (`e ∉ E(G)`), `e`
cannot connect vertices already reachable in `G` (since `G ≤ M.graph.deleteEdges {e}`), so `{e}`
preserves acyclicity and any reachability-matching cycle-free extension `ΔE ⊆ M.removedBonds M'`
is uniquely forced to be `ΔE = {e}` with `ΔE.ncard = 1`. -/
theorem acyclic_step_br_forces_bridge {α β : Type*} {S : Set α} {M M' : Molecule α β}
    (hStep : ReductionStep S .br M M') {G : Graph α β} (hGF : G.IsForest)
    (hV : V(M.graph) ⊆ V(G)) (hGle : G ≤ M.graph) (hdisj : Disjoint E(G) (M.removedBonds M')) :
    let hComp := M.compatible_restrict_removedBonds_of_disjoint M' hdisj
    ∃ (v₁ v₂ : α) (e : β),
      M.graph.IsLink e v₁ v₂ ∧ M.graph.IsBridge e ∧ M.removedBonds M' = {e} ∧
      (hComp.unionRestrict {e}).IsForest ∧
      ∀ ΔE ⊆ M.removedBonds M',
        (hComp.unionRestrict ΔE).IsForest →
        (hComp.unionRestrict ΔE).Reachable = hComp.union.Reachable →
        ΔE = {e} ∧ ΔE.ncard = 1 := by
  intro hComp
  obtain ⟨v₁, v₂, e, _, hlink, hbr, _, hrem⟩ := hStep.removedBonds_br
  have he_not_G : e ∉ E(G) := by
    have he_rem : e ∈ M.removedBonds M' := by rw [hrem]; exact mem_singleton e
    exact Set.disjoint_right.mp hdisj he_rem
  have hG_del : G ≤ M.graph.deleteEdges {e} := by
    refine ⟨?_, ?_⟩
    · rw [vertexSet_deleteEdges]; exact hGle.vertexSet_mono
    · intro f x y hf
      rw [deleteEdges_isLink, mem_singleton_iff]
      refine ⟨hGle.isLink_mono hf, ?_⟩
      rintro rfl
      exact he_not_G hf.edge_mem
  have hnot_reach_G : ¬ G.Reachable v₁ v₂ := fun hr ↦
    hbr.not_reachable_deleteEdges hlink (hr.mono hG_del)
  have hF_singleton : (hComp.unionRestrict {e}).IsForest := by
    have h0 : (hComp.union.restrict E(G)).IsForest := by
      rw [← hComp.unionRestrict_empty, unionRestrict_removedBonds_empty_eq_left hComp hV]
      exact hGF
    have hlink_u : hComp.union.IsLink e v₁ v₂ := by
      rw [hComp.union_isLink, restrict_isLink, hrem]
      exact Or.inr ⟨mem_singleton e, hlink⟩
    have hnr_u : ¬ (hComp.union.restrict E(G)).Reachable v₁ v₂ := by
      rw [← hComp.unionRestrict_empty, unionRestrict_removedBonds_empty_eq_left hComp hV]
      exact hnot_reach_G
    rw [hComp.unionRestrict_eq_union_restrict, Set.union_comm E(G) {e}, ← Set.insert_eq]
    exact (h0.isForest_restrict_insert_iff_not_reachable hlink_u he_not_G).mpr hnr_u
  refine ⟨v₁, v₂, e, hlink, hbr, hrem, hF_singleton, fun ΔE hΔE _ hreach ↦ ?_⟩
  rw [hrem] at hΔE
  rcases Set.subset_singleton_iff_eq.mp hΔE with rfl | rfl
  · exfalso
    have hlink_u : hComp.union.IsLink e v₁ v₂ := by
      rw [hComp.union_isLink, restrict_isLink, hrem]
      exact Or.inr ⟨mem_singleton e, hlink⟩
    have hreach_0 : (hComp.unionRestrict ∅).Reachable v₁ v₂ := by
      rw [hreach]; exact hlink_u.reachable
    rw [unionRestrict_removedBonds_empty_eq_left hComp hV] at hreach_0
    exact hnot_reach_G hreach_0
  · exact ⟨rfl, Set.ncard_singleton e⟩

private lemma union_reachable_of_removed_link {α β : Type*} {G : Graph α β} {M M' : Molecule α β}
    (hComp : G.Compatible (M.graph.restrict (M.removedBonds M'))) {e : β} {u w : α}
    (he : M.graph.IsLink e u w) (herem : e ∈ M.removedBonds M') :
    hComp.union.Reachable u w := by
  have hlink : hComp.union.IsLink e u w := by
    rw [hComp.union_isLink, restrict_isLink]
    exact Or.inr ⟨herem, he⟩
  exact hlink.reachable

/-- **Synthetic-Edge Redundancy in Step `3S3-3G`** (`Algorithme_kruskal_NLS.tex`, lines 1696 &
1737): in Step `3S3-3G`, `e₂` (linking `v₃, v₁`), `e₄` (linking `v₂, v₅`), and the bond `e₁`
linking `v₁, v₂` all belong to `M.removedBonds M'`. Hence `v₃` and `v₅` are already mutually
reachable in `G' = hComp.unionRestrict ΔE`, so the synthetic bond `eNew` between `v₃` and `v₅`
can never be added to any acyclic supergraph of `G'` in subsequent steps without creating a
cycle. -/
theorem acyclic_step_threeSThreeThreeG_synthetic_redundant {α β : Type*} {S : Set α}
    {M M' : Molecule α β} (hStep : ReductionStep S .threeSThreeThreeG M M')
    {G : Graph α β} (_hGF : G.IsForest) (_hV : V(M.graph) ⊆ V(G))
    (hdisj : Disjoint E(G) E(M.graph)) {ΔE : Set β}
    (hreach : ((hStep.compatible_removedBonds hdisj).unionRestrict ΔE).Reachable =
      (hStep.compatible_removedBonds hdisj).union.Reachable) :
    let hComp := hStep.compatible_removedBonds hdisj
    ∃ (v₁ v₂ v₃ v₅ : α) (e₂ e₄ eNew : β),
      M.graph.IsLink e₂ v₃ v₁ ∧ M.graph.IsLink e₄ v₂ v₅ ∧
      e₂ ∈ M.removedBonds M' ∧ e₄ ∈ M.removedBonds M' ∧
      eNew ∉ E(M.graph) ∧ M.addedBonds M' = {eNew} ∧ M'.graph.IsLink eNew v₃ v₅ ∧
      (hComp.unionRestrict ΔE).Reachable v₃ v₅ ∧
      ∀ (G'' : Graph α β), hComp.unionRestrict ΔE ≤ G'' → eNew ∉ E(G'') →
        ∀ (hComp' : G''.Compatible M'.graph),
          ¬ (hComp'.union.restrict (insert eNew E(G''))).IsForest := by
  intro hComp
  obtain ⟨v₁, v₂, v₃, v₅, e₁, e₂, e₄, eNew, _, _, _, _, _, _,
    he₁, he₂, he₄, he₁_rem, he₂_rem, he₄_rem, heNew, hadd, hlinkNew⟩ :=
    hStep.addedBonds_threeSThreeThreeG
  have hr₃₁ : hComp.union.Reachable v₃ v₁ := union_reachable_of_removed_link hComp he₂ he₂_rem
  have hr₁₂ : hComp.union.Reachable v₁ v₂ := union_reachable_of_removed_link hComp he₁ he₁_rem
  have hr₂₅ : hComp.union.Reachable v₂ v₅ := union_reachable_of_removed_link hComp he₄ he₄_rem
  have hr₃₅ : (hComp.unionRestrict ΔE).Reachable v₃ v₅ := by
    rw [hreach]; exact (hr₃₁.trans hr₁₂).trans hr₂₅
  refine ⟨v₁, v₂, v₃, v₅, e₂, e₄, eNew, he₂, he₄, he₂_rem, he₄_rem, heNew, hadd, hlinkNew,
    hr₃₅, fun G'' hGle heNewG'' hComp' ↦ ?_⟩
  have hlink_u : hComp'.union.IsLink eNew v₃ v₅ :=
    hComp'.union_isLink.mpr (Or.inr hlinkNew)
  have hG''_le : G'' ≤ hComp'.union.restrict E(G'') := by
    refine ⟨?_, ?_⟩
    · simp
    · intro f x y hf
      rw [restrict_isLink]
      exact ⟨hf.edge_mem, hComp'.union_isLink.mpr (Or.inl hf)⟩
  have hr_u : (hComp'.union.restrict E(G'')).Reachable v₃ v₅ :=
    (hr₃₅.mono hGle).mono hG''_le
  exact Graph.not_isForest_restrict_insert_of_reachable hlink_u heNewG'' hr_u

/-- **Synthetic-Edge Redundancy in Step `3D3-3G`** (`Algorithme_kruskal_NLS.tex`, lines 1746–1748):
in Step `3D3-3G`, `e₃` (linking `v₁, v₃`), `e₄` (linking `v₄, v₂`), and a bond `e₁` linking
`v₁, v₂` all belong to `M.removedBonds M'`. Hence `v₄` and `v₃` are already mutually reachable
in `G' = hComp.unionRestrict ΔE`, so the synthetic bond `eNew` between `v₄` and `v₃` can never
be added to any acyclic supergraph of `G'` in subsequent steps without creating a cycle. -/
theorem acyclic_step_threeDThreeThreeG_synthetic_redundant {α β : Type*} {S : Set α}
    {M M' : Molecule α β} (hStep : ReductionStep S .threeDThreeThreeG M M')
    {G : Graph α β} (_hGF : G.IsForest) (_hV : V(M.graph) ⊆ V(G))
    (hdisj : Disjoint E(G) E(M.graph)) {ΔE : Set β}
    (hreach : ((hStep.compatible_removedBonds hdisj).unionRestrict ΔE).Reachable =
      (hStep.compatible_removedBonds hdisj).union.Reachable) :
    let hComp := hStep.compatible_removedBonds hdisj
    ∃ (v₁ v₂ v₃ v₄ : α) (e₃ e₄ eNew : β),
      M.graph.IsLink e₃ v₁ v₃ ∧ M.graph.IsLink e₄ v₄ v₂ ∧
      e₃ ∈ M.removedBonds M' ∧ e₄ ∈ M.removedBonds M' ∧
      eNew ∉ E(M.graph) ∧ M.addedBonds M' = {eNew} ∧ M'.graph.IsLink eNew v₄ v₃ ∧
      (hComp.unionRestrict ΔE).Reachable v₄ v₃ ∧
      ∀ (G'' : Graph α β), hComp.unionRestrict ΔE ≤ G'' → eNew ∉ E(G'') →
        ∀ (hComp' : G''.Compatible M'.graph),
          ¬ (hComp'.union.restrict (insert eNew E(G''))).IsForest := by
  intro hComp
  obtain ⟨v₁, v₂, v₃, v₄, e₁, e₃, e₄, eNew, _, _, _, _, _, _,
    he₁, he₃, he₄, he₁_rem, he₃_rem, he₄_rem, heNew, hadd, hlinkNew⟩ :=
    hStep.addedBonds_threeDThreeThreeG
  have hr₄₂ : hComp.union.Reachable v₄ v₂ := union_reachable_of_removed_link hComp he₄ he₄_rem
  have hr₂₁ : hComp.union.Reachable v₂ v₁ :=
    (union_reachable_of_removed_link hComp he₁ he₁_rem).symm
  have hr₁₃ : hComp.union.Reachable v₁ v₃ := union_reachable_of_removed_link hComp he₃ he₃_rem
  have hr₄₃ : (hComp.unionRestrict ΔE).Reachable v₄ v₃ := by
    rw [hreach]; exact (hr₄₂.trans hr₂₁).trans hr₁₃
  refine ⟨v₁, v₂, v₃, v₄, e₃, e₄, eNew, he₃, he₄, he₃_rem, he₄_rem, heNew, hadd, hlinkNew,
    hr₄₃, fun G'' hGle heNewG'' hComp' ↦ ?_⟩
  have hlink_u : hComp'.union.IsLink eNew v₄ v₃ :=
    hComp'.union_isLink.mpr (Or.inr hlinkNew)
  have hG''_le : G'' ≤ hComp'.union.restrict E(G'') := by
    refine ⟨?_, ?_⟩
    · simp
    · intro f x y hf
      rw [restrict_isLink]
      exact ⟨hf.edge_mem, hComp'.union_isLink.mpr (Or.inl hf)⟩
  have hr_u : (hComp'.union.restrict E(G'')).Reachable v₄ v₃ :=
    (hr₄₃.mono hGle).mono hG''_le
  exact Graph.not_isForest_restrict_insert_of_reachable hlink_u heNewG'' hr_u

/-- **Constructive Realization via Sequential Safe-Edge Scanning** (`Graph.scanSafeEdges`):
for any list enumeration `L : List β` of `M.removedBonds M'` and any forest `G` with
`V(M.graph) ⊆ V(G)` and `Disjoint E(G) (M.removedBonds M')`, scanning `L` on
`G_cand := hComp.union` starting from `E(G)` produces the explicit maximum-cardinality safe
batch `ΔE = G_cand.scanSafeEdges E(G) L \ E(G)` realizing Proposition `\ref{acyclic_steps}`. -/
theorem acyclic_step_scanSafeEdges {α β : Type*} {S : Set α} {k : StepKind}
    {M M' : Molecule α β} (hStep : ReductionStep S k M M') {G : Graph α β} (hGF : G.IsForest)
    (hV : V(M.graph) ⊆ V(G)) (hdisj : Disjoint E(G) (M.removedBonds M'))
    {L : List β} (hL : ∀ e, e ∈ L ↔ e ∈ M.removedBonds M') :
    let hComp := M.compatible_restrict_removedBonds_of_disjoint M' hdisj
    let ΔE := hComp.union.scanSafeEdges E(G) L \ E(G)
    ΔE ⊆ M.removedBonds M' ∧
    (hComp.unionRestrict ΔE).IsForest ∧
    (hComp.unionRestrict ΔE).Reachable = hComp.union.Reachable ∧
    ∀ S' ⊆ M.removedBonds M', (hComp.unionRestrict S').IsForest → S'.ncard ≤ ΔE.ncard := by
  intro hComp ΔE
  have hE_eq : E(M.graph.restrict (M.removedBonds M')) = M.removedBonds M' := by
    simp [Set.inter_eq_right.mpr hStep.removedBonds_subset]
  have hdisj' : Disjoint E(G) E(M.graph.restrict (M.removedBonds M')) := by
    rw [hE_eq]; exact hdisj
  have hHfin : E(M.graph.restrict (M.removedBonds M')).Finite := by
    rw [hE_eq]; exact hStep.removedBonds_finite
  have hI_forest : (hComp.union.restrict E(G)).IsForest := by
    rw [← hComp.unionRestrict_empty, unionRestrict_removedBonds_empty_eq_left hComp hV]
    exact hGF
  have hcand_set : {e ∈ E(hComp.union) | e ∈ L} = M.removedBonds M' := by
    ext e
    simp only [mem_ofPred_eq, hComp.edgeSet_union, hE_eq, mem_union, hL]
    exact ⟨fun h ↦ h.2, fun he ↦ ⟨Or.inr he, he⟩⟩
  have hscan_max := hComp.union.maximal_scanSafeEdges hI_forest L
  rw [hcand_set] at hscan_max
  have hsub_scan : E(G) ⊆ hComp.union.scanSafeEdges E(G) L :=
    hComp.union.subset_scanSafeEdges E(G) L
  have hunion_scan : E(G) ∪ ΔE = hComp.union.scanSafeEdges E(G) L :=
    Set.union_sdiff_cancel hsub_scan
  have hΔE_sub : ΔE ⊆ M.removedBonds M' := by
    intro e he
    have heB : e ∈ hComp.union.scanSafeEdges E(G) L := he.1
    rcases hscan_max.prop.1 heB with heG | heR
    · exact absurd heG he.2
    · exact heR
  have hΔE_forest : (hComp.unionRestrict ΔE).IsForest := by
    rw [hComp.unionRestrict_eq_union_restrict, hunion_scan]
    exact hscan_max.prop.2
  have hΔE_max : Maximal (fun S' ↦ S' ⊆ E(M.graph.restrict (M.removedBonds M')) ∧
      (hComp.unionRestrict S').IsForest) ΔE := by
    rw [hE_eq]
    refine ⟨⟨hΔE_sub, hΔE_forest⟩, fun S' ⟨hS'_sub, hS'_F⟩ hΔE_S' ↦ ?_⟩
    have hC_sub : E(G) ∪ S' ⊆ E(G) ∪ M.removedBonds M' :=
      Set.union_subset_union_right E(G) hS'_sub
    have hC_F : (hComp.union.restrict (E(G) ∪ S')).IsForest := by
      rw [← hComp.unionRestrict_eq_union_restrict]; exact hS'_F
    have hB_le_C : hComp.union.scanSafeEdges E(G) L ⊆ E(G) ∪ S' := by
      rw [← hunion_scan]; exact Set.union_subset_union_right E(G) hΔE_S'
    have hC_le_B : E(G) ∪ S' ⊆ hComp.union.scanSafeEdges E(G) L :=
      hscan_max.le_of_ge ⟨hC_sub, hC_F⟩ hB_le_C
    intro e heS'
    refine ⟨hC_le_B (Or.inr heS'), fun heG ↦ ?_⟩
    exact Set.disjoint_left.mp hdisj heG (hS'_sub heS')
  obtain ⟨_, _, hreach⟩ :=
    (hComp.maximal_isForest_unionRestrict_iff_reachable_eq hGF hdisj').mp hΔE_max
  have hcard :=
    ((hComp.maximal_isForest_unionRestrict_iff_maxCard hGF hdisj' hHfin).mp hΔE_max).2.2
  rw [hE_eq] at hcard
  exact ⟨hΔE_sub, hΔE_forest, hreach, hcard⟩

/-- Existence of a canonical finite candidate list `L` of `M.removedBonds M'` realizing
Proposition `\ref{acyclic_steps}` constructively via `Graph.scanSafeEdges`. -/
theorem acyclic_step_scanSafeEdges_exists {α β : Type*} {S : Set α} {k : StepKind}
    {M M' : Molecule α β} (hStep : ReductionStep S k M M') {G : Graph α β} (hGF : G.IsForest)
    (hV : V(M.graph) ⊆ V(G)) (hdisj : Disjoint E(G) (M.removedBonds M')) :
    let hComp := M.compatible_restrict_removedBonds_of_disjoint M' hdisj
    ∃ L : List β, (∀ e, e ∈ L ↔ e ∈ M.removedBonds M') ∧
      let ΔE := hComp.union.scanSafeEdges E(G) L \ E(G)
      ΔE ⊆ M.removedBonds M' ∧
      (hComp.unionRestrict ΔE).IsForest ∧
      (hComp.unionRestrict ΔE).Reachable = hComp.union.Reachable ∧
      ∀ S' ⊆ M.removedBonds M', (hComp.unionRestrict S').IsForest → S'.ncard ≤ ΔE.ncard := by
  intro hComp
  classical
  let L := hStep.removedBonds_finite.toFinset.toList
  have hL : ∀ e, e ∈ L ↔ e ∈ M.removedBonds M' := fun e ↦ by
    simp [L]
  exact ⟨L, hL, acyclic_step_scanSafeEdges hStep hGF hV hdisj hL⟩

end arxiv_2603_23298
end Papers
