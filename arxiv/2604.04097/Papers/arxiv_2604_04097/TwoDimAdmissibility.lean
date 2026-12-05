module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro M. Roch, "Signotopes Induce Unique
   Sink Orientations on Grids", arXiv:2604.04097 (v1), https://arxiv.org/abs/2604.04097v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04097.BlockSignotopeUSO
public import Papers.arxiv_2604_04097.GridIsoInvariance
import Mathlib.Tactic.FinCases

/-!
# 2D Admissibility via Avoiding the Double Twist and Rank-3 Signotope Obstruction

This module formalizes 2D coordinate transposition (`GridIso.swap`), the characterization of 2D
admissible USOs as avoiding the double twist $\mathrm{DT}$
(`isAdmissibleUSO_iff_not_containsOrientation_doubleTwist`), and the proof that no rank-3 block
signotope contains $\mathrm{DT}$ from Section 2 and Section 3.1 of Sandro M. Roch, *Signotopes
Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`).

## Main declarations

* `Papers.arxiv_2604_04097.swapVec`, `Papers.arxiv_2604_04097.Subgrid.swap`,
  `Papers.arxiv_2604_04097.GridOrientation.swap`, `Papers.arxiv_2604_04097.GridIso.swap`:
  2D coordinate transposition.
* `Papers.arxiv_2604_04097.isAdmissibleUSO_iff_not_containsOrientation_doubleTwist`: a 2D USO is
  admissible if and only if it avoids $\mathrm{DT}$.
* `Papers.arxiv_2604_04097.BlockSignotope.not_isGridIso_doubleTwist`,
  `Papers.arxiv_2604_04097.BlockSignotope.not_containsOrientation_doubleTwist`,
  `Papers.arxiv_2604_04097.BlockSignotope.isAdmissibleUSO_dim_two`: every rank-3 block
  signotope avoids $\mathrm{DT}$ and induces an admissible 2D USO.

## Source correspondence

* Section 1, lines 85–92; Section 2, line 159; Section 3.1, lines 339, 366.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

/-- File-local decidability instance for `AdjInDim`. -/
local instance instDecidableAdjInDimTwoDimAdmissibility {r : ℕ} (i : Fin r) (u v : Fin r → ℕ) :
    Decidable (AdjInDim i u v) :=
  inferInstanceAs (Decidable (u i ≠ v i ∧ ∀ j : Fin r, j ≠ i → u j = v j))
/-- File-local decidability instance for `GridAdj`. -/
local instance instDecidableGridAdjTwoDimAdmissibility {r : ℕ} (u v : Fin r → ℕ) :
    Decidable (GridAdj u v) :=
  inferInstanceAs (Decidable (∃ i : Fin r, AdjInDim i u v))
/-- File-local decidability instance for `doubleTwist.arc`. -/
local instance instDecidableDoubleTwistArcTwoDimAdmissibility (u v : Fin 2 → ℕ) :
    Decidable (doubleTwist.arc u v) :=
  inferInstanceAs (Decidable ((AdjInDim 1 u v ∧ u 1 < v 1) ∨
    (AdjInDim 0 u v ∧ if u 1 = 1 then v 0 < u 0 else u 0 < v 0)))

/-! ### 2. 2D coordinate transposition and 2D admissibility characterization -/
/-- Swap the two coordinates of a 2D grid vertex $u \mapsto (u_1, u_0)$. -/
def swapVec (u : Fin 2 → ℕ) : Fin 2 → ℕ := ![u 1, u 0]
@[simp] theorem swapVec_zero (u : Fin 2 → ℕ) : swapVec u 0 = u 1 := rfl
@[simp] theorem swapVec_one (u : Fin 2 → ℕ) : swapVec u 1 = u 0 := rfl
@[simp] theorem swapVec_swapVec (u : Fin 2 → ℕ) : swapVec (swapVec u) = u := by
  ext i; fin_cases i <;> rfl
@[simp] theorem swapVec_pair (a b : ℕ) : swapVec ![a, b] = ![b, a] := by
  ext i; fin_cases i <;> rfl
theorem adjInDim_zero_swapVec_iff {u v : Fin 2 → ℕ} :
    AdjInDim 0 (swapVec u) (swapVec v) ↔ AdjInDim 1 u v := by
  refine ⟨fun ⟨hne, hother⟩ ↦ ⟨hne, fun j hj ↦ ?_⟩, fun ⟨hne, hother⟩ ↦ ⟨hne, fun j hj ↦ ?_⟩⟩
  · fin_cases j
    · exact hother 1 (by decide)
    · exact False.elim (hj rfl)
  · fin_cases j
    · exact False.elim (hj rfl)
    · exact hother 0 (by decide)
theorem adjInDim_one_swapVec_iff {u v : Fin 2 → ℕ} :
    AdjInDim 1 (swapVec u) (swapVec v) ↔ AdjInDim 0 u v := by
  refine ⟨fun ⟨hne, hother⟩ ↦ ⟨hne, fun j hj ↦ ?_⟩, fun ⟨hne, hother⟩ ↦ ⟨hne, fun j hj ↦ ?_⟩⟩
  · fin_cases j
    · exact False.elim (hj rfl)
    · exact hother 0 (by decide)
  · fin_cases j
    · exact hother 1 (by decide)
    · exact False.elim (hj rfl)
theorem gridAdj_swapVec_iff {u v : Fin 2 → ℕ} : GridAdj (swapVec u) (swapVec v) ↔ GridAdj u v := by
  rw [gridAdj_def, gridAdj_def, Fin.exists_fin_two, Fin.exists_fin_two,
    adjInDim_zero_swapVec_iff, adjInDim_one_swapVec_iff, or_comm]
theorem sameDim_swapVec_iff {u v u' v' : Fin 2 → ℕ} :
    SameDim (swapVec u) (swapVec v) (swapVec u') (swapVec v') ↔ SameDim u v u' v' := by
  rw [sameDim_def, sameDim_def, Fin.exists_fin_two, Fin.exists_fin_two,
    adjInDim_zero_swapVec_iff, adjInDim_zero_swapVec_iff,
    adjInDim_one_swapVec_iff, adjInDim_one_swapVec_iff, or_comm]
/-- Transpose of a 2D subgrid $S_1 \times S_2 \mapsto S_2 \times S_1$. -/
def Subgrid.swap (S : Subgrid 2) : Subgrid 2 where
  blocks := ![S.blocks 1, S.blocks 0]
  nonempty i := by fin_cases i <;> exact S.nonempty _
@[simp] theorem Subgrid.swap_blocks_zero (S : Subgrid 2) : S.swap.blocks 0 = S.blocks 1 := rfl
@[simp] theorem Subgrid.swap_blocks_one (S : Subgrid 2) : S.swap.blocks 1 = S.blocks 0 := rfl
theorem Subgrid.mem_swap_verts_iff {S : Subgrid 2} {u : Fin 2 → ℕ} :
    u ∈ S.swap.verts ↔ swapVec u ∈ S.verts := by
  rw [Subgrid.mem_verts, Subgrid.mem_verts, Fin.forall_fin_two, Fin.forall_fin_two]; simp [and_comm]
theorem Subgrid.swap_le_swap_iff {S' S : Subgrid 2} : S'.swap ≤ S.swap ↔ S' ≤ S := by
  rw [Subgrid.le_def, Subgrid.le_def, Fin.forall_fin_two, Fin.forall_fin_two]; simp [and_comm]
/-- Transpose of a 2D grid orientation under coordinate swap. -/
def GridOrientation.swap (O : GridOrientation 2) : GridOrientation 2 where
  arc u v := O.arc (swapVec u) (swapVec v)
  arc_gridAdj h := gridAdj_swapVec_iff.mp (O.arc_gridAdj h)
  arc_asymm h := O.arc_asymm h
  arc_total h := O.arc_total (gridAdj_swapVec_iff.mpr h)
@[simp] theorem GridOrientation.swap_arc (O : GridOrientation 2) (u v : Fin 2 → ℕ) :
    O.swap.arc u v ↔ O.arc (swapVec u) (swapVec v) := Iff.rfl
/-- Dimension-preserving grid isomorphism between $(O, S)$ and its coordinate transpose
$(O.\mathrm{swap}, S.\mathrm{swap})$. -/
def GridIso.swap (O : GridOrientation 2) (S : Subgrid 2) : GridIso O S O.swap S.swap where
  toEquiv :=
    { toFun := fun u ↦ ⟨swapVec u.1, Subgrid.mem_swap_verts_iff.mpr (by simp [u.2])⟩
      invFun := fun w ↦ ⟨swapVec w.1, Subgrid.mem_swap_verts_iff.mp w.2⟩
      left_inv := fun u ↦ Subtype.ext (swapVec_swapVec u.1)
      right_inv := fun w ↦ Subtype.ext (swapVec_swapVec w.1) }
  arc_iff _ _ := by simp
  sameDim_iff _ _ _ _ := sameDim_swapVec_iff.symm
lemma vec2_eq_pair (u : Fin 2 → ℕ) : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
lemma adjInDim_zero_pair {x₁ x₂ : ℕ} (h : x₁ ≠ x₂) (y : ℕ) :
    AdjInDim 0 ![x₁, y] ![x₂, y] :=
  ⟨h, fun j hj ↦ by
    fin_cases j
    · exact False.elim (hj rfl)
    · rfl⟩
lemma adjInDim_one_pair (x : ℕ) {y₁ y₂ : ℕ} (h : y₁ ≠ y₂) :
    AdjInDim 1 ![x, y₁] ![x, y₂] :=
  ⟨h, fun j hj ↦ by
    fin_cases j
    · rfl
    · exact False.elim (hj rfl)⟩
lemma mem_verts_pair {S : Subgrid 2} {x y : ℕ}
    (hx : x ∈ S.blocks 0) (hy : y ∈ S.blocks 1) : (![x, y] : Fin 2 → ℕ) ∈ S.verts := by
  rw [Subgrid.mem_verts, Fin.forall_fin_two]; exact ⟨hx, hy⟩
private def subgrid2x2 (x₀ x₁ y₀ y₁ : ℕ) : Subgrid 2 where
  blocks := ![{x₀, x₁}, {y₀, y₁}]
  nonempty i := by fin_cases i <;> simp
private lemma subgrid2x2_le {S : Subgrid 2} {x₀ x₁ y₀ y₁ : ℕ}
    (hx₀ : x₀ ∈ S.blocks 0) (hx₁ : x₁ ∈ S.blocks 0)
    (hy₀ : y₀ ∈ S.blocks 1) (hy₁ : y₁ ∈ S.blocks 1) : subgrid2x2 x₀ x₁ y₀ y₁ ≤ S := by
  intro i c hc; fin_cases i
  · dsimp [subgrid2x2] at hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  · dsimp [subgrid2x2] at hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
private lemma isSinkIn_subgrid2x2_top_right {O : GridOrientation 2} {x₀ x₁ y₀ y₁ : ℕ}
    (h0 : O.arc ![x₁, y₁] ![x₀, y₁]) (h1 : O.arc ![x₀, y₀] ![x₀, y₁]) :
    IsSinkIn O (subgrid2x2 x₀ x₁ y₀ y₁) ![x₀, y₁] := by
  refine ⟨by rw [Subgrid.mem_verts, Fin.forall_fin_two]; simp [subgrid2x2], fun z hz hadj ↦ ?_⟩
  rw [Subgrid.mem_verts, Fin.forall_fin_two] at hz
  simp only [subgrid2x2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hadj with ⟨i, hi⟩; fin_cases i
  · rw [vec2_eq_pair z, hz.1.resolve_left (Ne.symm hi.1), (hi.2 1 (by decide)).symm]; exact h0
  · rw [vec2_eq_pair z, (hi.2 0 (by decide)).symm, hz.2.resolve_right (Ne.symm hi.1)]; exact h1
private lemma isSourceIn_subgrid2x2_bot_right {O : GridOrientation 2} {x₀ x₁ y₀ y₁ : ℕ}
    (h0 : O.arc ![x₁, y₁] ![x₀, y₁]) (h1 : O.arc ![x₁, y₁] ![x₁, y₀]) :
    IsSourceIn O (subgrid2x2 x₀ x₁ y₀ y₁) ![x₁, y₁] := by
  refine ⟨by rw [Subgrid.mem_verts, Fin.forall_fin_two]; simp [subgrid2x2], fun z hz hadj ↦ ?_⟩
  rw [Subgrid.mem_verts, Fin.forall_fin_two] at hz
  simp only [subgrid2x2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hadj with ⟨i, hi⟩; fin_cases i
  · rw [vec2_eq_pair z, hz.1.resolve_right (Ne.symm hi.1), (hi.2 1 (by decide)).symm]; exact h0
  · rw [vec2_eq_pair z, (hi.2 0 (by decide)).symm, hz.2.resolve_right (Ne.symm hi.1)]; exact h1
private def subgrid2x3 (x₀ x₁ y₀ y₁ y₂ : ℕ) : Subgrid 2 where
  blocks := ![{x₀, x₁}, {y₀, y₁, y₂}]
  nonempty i := by fin_cases i <;> simp
private lemma subgrid2x3_le {S : Subgrid 2} {x₀ x₁ y₀ y₁ y₂ : ℕ}
    (hx₀ : x₀ ∈ S.blocks 0) (hx₁ : x₁ ∈ S.blocks 0)
    (hy₀ : y₀ ∈ S.blocks 1) (hy₁ : y₁ ∈ S.blocks 1) (hy₂ : y₂ ∈ S.blocks 1) :
    subgrid2x3 x₀ x₁ y₀ y₁ y₂ ≤ S := by
  intro i c hc; fin_cases i
  · dsimp [subgrid2x3] at hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  · dsimp [subgrid2x3] at hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> assumption
private def dtEmbed (x₀ x₁ y₀ y₁ y₂ : ℕ) (u : Fin 2 → ℕ) : Fin 2 → ℕ :=
  ![if u 0 = 0 then x₀ else x₁, if u 1 = 0 then y₀ else if u 1 = 1 then y₁ else y₂]
private def dtInv (x₀ y₀ y₁ : ℕ) (w : Fin 2 → ℕ) : Fin 2 → ℕ :=
  ![if w 0 = x₀ then 0 else 1, if w 1 = y₀ then 0 else if w 1 = y₁ then 1 else 2]
private lemma dtEmbed_mem {x₀ x₁ y₀ y₁ y₂ : ℕ} {u : Fin 2 → ℕ} (hu : u ∈ dtSubgrid.verts) :
    dtEmbed x₀ x₁ y₀ y₁ y₂ u ∈ (subgrid2x3 x₀ x₁ y₀ y₁ y₂).verts := by
  rw [Subgrid.mem_verts, Fin.forall_fin_two] at hu ⊢
  simp only [dtSubgrid_blocks_zero, dtSubgrid_blocks_one,
    Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with ⟨h0 | h0, h1 | h1 | h1⟩ <;> simp [dtEmbed, subgrid2x3, h0, h1]
private lemma dtInv_mem {x₀ y₀ y₁ : ℕ} (w : Fin 2 → ℕ) : dtInv x₀ y₀ y₁ w ∈ dtSubgrid.verts := by
  rw [Subgrid.mem_verts, Fin.forall_fin_two, dtSubgrid_blocks_zero, dtSubgrid_blocks_one]
  dsimp [dtInv]; refine ⟨?_, ?_⟩ <;> split_ifs <;> decide
private lemma dtInv_dtEmbed {x₀ x₁ y₀ y₁ y₂ : ℕ}
    (hx : x₀ ≠ x₁) (hy01 : y₀ ≠ y₁) (hy02 : y₀ ≠ y₂) (hy12 : y₁ ≠ y₂)
    {u : Fin 2 → ℕ} (hu : u ∈ dtSubgrid.verts) : dtInv x₀ y₀ y₁ (dtEmbed x₀ x₁ y₀ y₁ y₂ u) = u := by
  rw [Subgrid.mem_verts, Fin.forall_fin_two] at hu
  simp only [dtSubgrid_blocks_zero, dtSubgrid_blocks_one,
    Finset.mem_insert, Finset.mem_singleton] at hu
  rw [vec2_eq_pair u]
  rcases hu with ⟨h0 | h0, h1 | h1 | h1⟩ <;>
    simp [dtEmbed, dtInv, h0, h1, hx.symm, hy01.symm, hy02.symm, hy12.symm]
private lemma dtEmbed_dtInv {x₀ x₁ y₀ y₁ y₂ : ℕ}
    (hx : x₀ ≠ x₁) (hy01 : y₀ ≠ y₁) (hy02 : y₀ ≠ y₂) (hy12 : y₁ ≠ y₂)
    {w : Fin 2 → ℕ} (hw : w ∈ (subgrid2x3 x₀ x₁ y₀ y₁ y₂).verts) :
    dtEmbed x₀ x₁ y₀ y₁ y₂ (dtInv x₀ y₀ y₁ w) = w := by
  rw [Subgrid.mem_verts, Fin.forall_fin_two] at hw
  simp only [subgrid2x3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.mem_insert, Finset.mem_singleton] at hw
  rw [vec2_eq_pair w]
  rcases hw with ⟨h0 | h0, h1 | h1 | h1⟩ <;>
    simp [dtEmbed, dtInv, h0, h1, hx.symm, hy01.symm, hy02.symm, hy12.symm]
private lemma adjInDim_dtEmbed_iff {x₀ x₁ y₀ y₁ y₂ : ℕ}
    (hx : x₀ ≠ x₁) (hy01 : y₀ ≠ y₁) (hy02 : y₀ ≠ y₂) (hy12 : y₁ ≠ y₂)
    {u v : Fin 2 → ℕ} (hu : u ∈ dtSubgrid.verts) (hv : v ∈ dtSubgrid.verts) (i : Fin 2) :
    AdjInDim i (dtEmbed x₀ x₁ y₀ y₁ y₂ u) (dtEmbed x₀ x₁ y₀ y₁ y₂ v) ↔ AdjInDim i u v := by
  have hinj0 : u 0 = v 0 ↔ dtEmbed x₀ x₁ y₀ y₁ y₂ u 0 = dtEmbed x₀ x₁ y₀ y₁ y₂ v 0 := by
    refine ⟨fun h ↦ by dsimp [dtEmbed]; rw [h], fun h ↦ ?_⟩
    have hu' := congrFun (dtInv_dtEmbed hx hy01 hy02 hy12 hu) 0
    have hv' := congrFun (dtInv_dtEmbed hx hy01 hy02 hy12 hv) 0
    rw [← hu', ← hv']; dsimp [dtInv]; rw [h]
  have hinj1 : u 1 = v 1 ↔ dtEmbed x₀ x₁ y₀ y₁ y₂ u 1 = dtEmbed x₀ x₁ y₀ y₁ y₂ v 1 := by
    refine ⟨fun h ↦ by dsimp [dtEmbed]; rw [h], fun h ↦ ?_⟩
    have hu' := congrFun (dtInv_dtEmbed hx hy01 hy02 hy12 hu) 1
    have hv' := congrFun (dtInv_dtEmbed hx hy01 hy02 hy12 hv) 1
    rw [← hu', ← hv']; dsimp [dtInv]; rw [h]
  fin_cases i
  · refine ⟨fun ⟨hne, hother⟩ ↦ ⟨mt hinj0.mp hne, fun j hj ↦ ?_⟩,
      fun ⟨hne, hother⟩ ↦ ⟨mt hinj0.mpr hne, fun j hj ↦ ?_⟩⟩
    · fin_cases j
      · exact False.elim (hj rfl)
      · exact hinj1.mpr (hother 1 (by decide))
    · fin_cases j
      · exact False.elim (hj rfl)
      · exact hinj1.mp (hother 1 (by decide))
  · refine ⟨fun ⟨hne, hother⟩ ↦ ⟨mt hinj1.mp hne, fun j hj ↦ ?_⟩,
      fun ⟨hne, hother⟩ ↦ ⟨mt hinj1.mpr hne, fun j hj ↦ ?_⟩⟩
    · fin_cases j
      · exact hinj0.mpr (hother 0 (by decide))
      · exact False.elim (hj rfl)
    · fin_cases j
      · exact hinj0.mp (hother 0 (by decide))
      · exact False.elim (hj rfl)
private def gridIsoSubgrid2x3 {O : GridOrientation 2} {x₀ x₁ y₀ y₁ y₂ : ℕ}
    (hx : x₀ ≠ x₁) (hy01 : y₀ ≠ y₁) (hy02 : y₀ ≠ y₂) (hy12 : y₁ ≠ y₂)
    (hc0 : O.arc ![x₀, y₀] ![x₁, y₀]) (hc1 : O.arc ![x₁, y₁] ![x₀, y₁])
    (hc2 : O.arc ![x₀, y₂] ![x₁, y₂])
    (hr0_01 : O.arc ![x₀, y₀] ![x₀, y₁]) (hr0_02 : O.arc ![x₀, y₀] ![x₀, y₂])
    (hr0_12 : O.arc ![x₀, y₁] ![x₀, y₂])
    (hr1_01 : O.arc ![x₁, y₀] ![x₁, y₁]) (hr1_02 : O.arc ![x₁, y₀] ![x₁, y₂])
    (hr1_12 : O.arc ![x₁, y₁] ![x₁, y₂]) :
    GridIso doubleTwist dtSubgrid O (subgrid2x3 x₀ x₁ y₀ y₁ y₂) where
  toEquiv :=
    { toFun := fun u ↦ ⟨dtEmbed x₀ x₁ y₀ y₁ y₂ u.1, dtEmbed_mem u.2⟩
      invFun := fun w ↦ ⟨dtInv x₀ y₀ y₁ w.1, dtInv_mem w.1⟩
      left_inv := fun u ↦ Subtype.ext (dtInv_dtEmbed hx hy01 hy02 hy12 u.2)
      right_inv := fun w ↦ Subtype.ext (dtEmbed_dtInv hx hy01 hy02 hy12 w.2) }
  arc_iff u v := by
    change doubleTwist.arc u.1 v.1 ↔
      O.arc (dtEmbed x₀ x₁ y₀ y₁ y₂ u.1) (dtEmbed x₀ x₁ y₀ y₁ y₂ v.1)
    have hfwd : ∀ {a b : Fin 2 → ℕ}, a ∈ dtSubgrid.verts → b ∈ dtSubgrid.verts →
        doubleTwist.arc a b →
        O.arc (dtEmbed x₀ x₁ y₀ y₁ y₂ a) (dtEmbed x₀ x₁ y₀ y₁ y₂ b) := by
      intro a b ha hb harc
      rw [Subgrid.mem_verts, Fin.forall_fin_two] at ha hb
      simp only [dtSubgrid_blocks_zero, dtSubgrid_blocks_one,
        Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases harc with ⟨hadj1, hlt1⟩ | ⟨hadj0, hlt0⟩
      · have hab0 : b 0 = a 0 := (hadj1.2 0 (by decide)).symm
        dsimp [dtEmbed]; rw [hab0]
        rcases ha.1 with ha0 | ha0 <;> rcases ha.2 with ha1 | ha1 | ha1 <;>
          rcases hb.2 with hb1 | hb1 | hb1
        all_goals
          rw [ha0]; rw [ha1, hb1] at hlt1 ⊢
          first | omega | exact hr0_01 | exact hr0_02 | exact hr0_12 |
            exact hr1_01 | exact hr1_02 | exact hr1_12
      · have hab1 : b 1 = a 1 := (hadj0.2 1 (by decide)).symm
        dsimp [dtEmbed]; rw [hab1]
        rcases ha.2 with ha1 | ha1 | ha1 <;> rcases ha.1 with ha0 | ha0 <;>
          rcases hb.1 with hb0 | hb0
        all_goals
          rw [ha1, ha0, hb0] at hlt0 ⊢
          first | (dsimp at hlt0; omega) | exact hc0 | exact hc1 | exact hc2
    refine ⟨hfwd u.2 v.2, fun hO ↦ ?_⟩
    rcases O.arc_gridAdj hO with ⟨i, hi⟩
    rcases doubleTwist.arc_total ⟨i, (adjInDim_dtEmbed_iff hx hy01 hy02 hy12 u.2 v.2 i).mp hi⟩
      with huv | hvu
    · exact huv
    · exact False.elim (O.arc_asymm hO (hfwd v.2 u.2 hvu))
  sameDim_iff u v u' v' := by
    change SameDim u.1 v.1 u'.1 v'.1 ↔
      SameDim (dtEmbed x₀ x₁ y₀ y₁ y₂ u.1) (dtEmbed x₀ x₁ y₀ y₁ y₂ v.1)
        (dtEmbed x₀ x₁ y₀ y₁ y₂ u'.1) (dtEmbed x₀ x₁ y₀ y₁ y₂ v'.1)
    refine ⟨fun ⟨i, h₁, h₂⟩ ↦ ⟨i, (adjInDim_dtEmbed_iff hx hy01 hy02 hy12 u.2 v.2 i).mpr h₁,
        (adjInDim_dtEmbed_iff hx hy01 hy02 hy12 u'.2 v'.2 i).mpr h₂⟩,
      fun ⟨i, h₁, h₂⟩ ↦ ⟨i, (adjInDim_dtEmbed_iff hx hy01 hy02 hy12 u.2 v.2 i).mp h₁,
        (adjInDim_dtEmbed_iff hx hy01 hy02 hy12 u'.2 v'.2 i).mp h₂⟩⟩
/-- In a 2D unique sink orientation $(O, S_0)$ that does not contain the double twist $\mathrm{DT}$,
for any subgrid $S \le S_0$ with source $s$ and sink $t$ satisfying $s_0 \ne t_0$, every column
$y \in S_1 \setminus \{s_1\}$ has its horizontal fiber edge oriented $![s_0, y] \to ![t_0, y]$. -/
theorem arc_col_of_not_containsOrientation_doubleTwist {O : GridOrientation 2} {S₀ S : Subgrid 2}
    (hUSO : IsUSO O S₀) (hDT : ¬ContainsOrientation O S₀ doubleTwist dtSubgrid)
    (hS : S ≤ S₀) {s t : Fin 2 → ℕ} (hs : IsSourceIn O S s) (ht : IsSinkIn O S t)
    (hs0t0 : s 0 ≠ t 0) {y : ℕ} (hy : y ∈ S.blocks 1) (hys1 : y ≠ s 1) :
    O.arc ![s 0, y] ![t 0, y] := by
  have hs0 : s 0 ∈ S.blocks 0 := Subgrid.mem_verts.mp hs.1 0
  have hs1 : s 1 ∈ S.blocks 1 := Subgrid.mem_verts.mp hs.1 1
  have ht0 : t 0 ∈ S.blocks 0 := Subgrid.mem_verts.mp ht.1 0
  have ht1 : t 1 ∈ S.blocks 1 := Subgrid.mem_verts.mp ht.1 1
  have hs_pair := vec2_eq_pair s; have ht_pair := vec2_eq_pair t
  by_cases hyt1 : y = t 1
  · subst hyt1; rw [← ht_pair]
    exact ht.2 ![s 0, t 1] (mem_verts_pair hs0 ht1)
      (ht_pair ▸ (adjInDim_zero_pair hs0t0 (t 1)).symm.gridAdj)
  · by_contra hnot
    have hc1 : O.arc ![t 0, y] ![s 0, y] :=
      (O.not_arc_iff_arc (adjInDim_zero_pair hs0t0 y).gridAdj).mp hnot
    have hr0_01 : O.arc ![s 0, s 1] ![s 0, y] :=
      hs_pair ▸ hs.2 ![s 0, y] (mem_verts_pair hs0 hy)
        (hs_pair ▸ (adjInDim_one_pair (s 0) hys1.symm).gridAdj)
    have hc2_t : O.arc ![s 0, t 1] ![t 0, t 1] :=
      ht_pair ▸ ht.2 ![s 0, t 1] (mem_verts_pair hs0 ht1)
        (ht_pair ▸ (adjInDim_zero_pair hs0t0 (t 1)).symm.gridAdj)
    have hr1_12 : O.arc ![t 0, y] ![t 0, t 1] :=
      ht_pair ▸ ht.2 ![t 0, y] (mem_verts_pair ht0 hy)
        (ht_pair ▸ (adjInDim_one_pair (t 0) hyt1).symm.gridAdj)
    by_cases hs1t1 : s 1 = t 1
    · let Q := subgrid2x2 (s 0) (t 0) (s 1) y
      have hQS : Q ≤ S := subgrid2x2_le hs0 ht0 hs1 hy
      have htQ : t ∈ Q.verts := by
        rw [ht_pair, ← hs1t1, Subgrid.mem_verts, Fin.forall_fin_two]; simp [Q, subgrid2x2]
      rcases hUSO Q (hQS.trans hS) with ⟨_, _, huniq⟩
      exact hs0t0 (congrFun ((huniq _ (isSinkIn_subgrid2x2_top_right hc1 hr0_01)).trans
        (huniq _ (ht.of_le hQS htQ)).symm) 0)
    · have hc0 : O.arc ![s 0, s 1] ![t 0, s 1] :=
        hs_pair ▸ hs.2 ![t 0, s 1] (mem_verts_pair ht0 hs1)
          (hs_pair ▸ (adjInDim_zero_pair hs0t0 (s 1)).gridAdj)
      have hr0_02 : O.arc ![s 0, s 1] ![s 0, t 1] :=
        hs_pair ▸ hs.2 ![s 0, t 1] (mem_verts_pair hs0 ht1)
          (hs_pair ▸ (adjInDim_one_pair (s 0) hs1t1).gridAdj)
      have hr1_02 : O.arc ![t 0, s 1] ![t 0, t 1] :=
        ht_pair ▸ ht.2 ![t 0, s 1] (mem_verts_pair ht0 hs1)
          (ht_pair ▸ (adjInDim_one_pair (t 0) hs1t1).symm.gridAdj)
      have hr0_12 : O.arc ![s 0, y] ![s 0, t 1] := by
        by_contra hnot_r0
        have hrev_r0 : O.arc ![s 0, t 1] ![s 0, y] :=
          (O.not_arc_iff_arc (adjInDim_one_pair (s 0) hyt1).gridAdj).mp hnot_r0
        let Q₁ := subgrid2x2 (s 0) (t 0) (t 1) y
        have hQ₁S : Q₁ ≤ S := subgrid2x2_le hs0 ht0 ht1 hy
        have htQ₁ : t ∈ Q₁.verts := by
          rw [ht_pair, Subgrid.mem_verts, Fin.forall_fin_two]; simp [Q₁, subgrid2x2]
        rcases hUSO Q₁ (hQ₁S.trans hS) with ⟨_, _, huniq⟩
        exact hs0t0 (congrFun ((huniq _ (isSinkIn_subgrid2x2_top_right hc1 hrev_r0)).trans
          (huniq _ (ht.of_le hQ₁S htQ₁)).symm) 0)
      have hr1_01 : O.arc ![t 0, s 1] ![t 0, y] := by
        by_contra hnot_r1
        have hrev_r1 : O.arc ![t 0, y] ![t 0, s 1] :=
          (O.not_arc_iff_arc (adjInDim_one_pair (t 0) hys1.symm).gridAdj).mp hnot_r1
        let Q₂ := subgrid2x2 (s 0) (t 0) (s 1) y
        have hQ₂S : Q₂ ≤ S := subgrid2x2_le hs0 ht0 hs1 hy
        have hsQ₂ : s ∈ Q₂.verts := by
          rw [hs_pair, Subgrid.mem_verts, Fin.forall_fin_two]; simp [Q₂, subgrid2x2]
        rcases hUSO.existsUnique_isSourceIn (hQ₂S.trans hS) with ⟨_, _, huniq⟩
        exact hs0t0 (congrFun ((huniq _ (isSourceIn_subgrid2x2_bot_right hc1 hrev_r1)).trans
          (huniq _ (hs.of_le hQ₂S hsQ₂)).symm) 0).symm
      exact hDT ⟨subgrid2x3 (s 0) (t 0) (s 1) y (t 1),
        (subgrid2x3_le hs0 ht0 hs1 hy ht1).trans hS,
        ⟨(gridIsoSubgrid2x3 hs0t0 hys1.symm hs1t1 hyt1
          hc0 hc1 hc2_t hr0_01 hr0_02 hr0_12 hr1_01 hr1_02 hr1_12).symm⟩⟩
/-- In a 2D unique sink orientation $(O, S_0)$ that does not contain the double twist $\mathrm{DT}$,
for any subgrid $S \le S_0$ with source $s$ and sink $t$ satisfying $s_1 \ne t_1$, every row
$x \in S_0 \setminus \{s_0\}$ has its vertical fiber edge oriented $![x, s_1] \to ![x, t_1]$. -/
theorem arc_row_of_not_containsOrientation_doubleTwist {O : GridOrientation 2} {S₀ S : Subgrid 2}
    (hUSO : IsUSO O S₀) (hDT : ¬ContainsOrientation O S₀ doubleTwist dtSubgrid)
    (hS : S ≤ S₀) {s t : Fin 2 → ℕ} (hs : IsSourceIn O S s) (ht : IsSinkIn O S t)
    (hs1t1 : s 1 ≠ t 1) {x : ℕ} (hx : x ∈ S.blocks 0) (hxs0 : x ≠ s 0) :
    O.arc ![x, s 1] ![x, t 1] := by
  let e₀ := GridIso.swap O S₀; let eS := GridIso.swap O S
  exact arc_col_of_not_containsOrientation_doubleTwist
    (e₀.isUSO_iff.mp hUSO) (mt e₀.containsOrientation_iff.mpr hDT)
    (Subgrid.swap_le_swap_iff.mpr hS) ((eS.isSourceIn_iff ⟨s, hs.1⟩).mp hs)
    ((eS.isSinkIn_iff ⟨t, ht.1⟩).mp ht) hs1t1 hx hxs0
private def rowSupport (s t : Fin 2 → ℕ) (x : ℕ) : List (Fin 2 → ℕ) :=
  if x = t 0 ∧ s 1 = t 1 then [s, t] else if x = t 0 ∨ s 1 = t 1 then [s, ![x, s 1], t]
  else [s, ![x, s 1], ![x, t 1], t]
private lemma rowSupport_second {s t : Fin 2 → ℕ} {x : ℕ} :
    (rowSupport s t x)[1]? = some ![x, s 1] := by
  dsimp [rowSupport]; split_ifs with h1 h2
  · change some t = some ![x, s 1]; rw [vec2_eq_pair t, h1.1, h1.2]
  · rfl
  · rfl
private lemma mem_rowSupport_internal {s t : Fin 2 → ℕ} {x : ℕ} {v : Fin 2 → ℕ}
    (hmem : v ∈ rowSupport s t x) :
    v = s ∨ v = t ∨ (v 0 = x ∧ (v 1 = s 1 ∨ (x ≠ t 0 ∧ v 1 = t 1))) := by
  dsimp [rowSupport] at hmem; split_ifs at hmem with h1 h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inl h)
  · push Not at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | rfl | rfl | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨h2.1, rfl⟩⟩)
    · exact Or.inr (Or.inl h)
private def mkRowDirPath {O : GridOrientation 2} {S₀ S : Subgrid 2}
    (hUSO : IsUSO O S₀) (hDT : ¬ContainsOrientation O S₀ doubleTwist dtSubgrid)
    (hS : S ≤ S₀) {s t : Fin 2 → ℕ} (hs : IsSourceIn O S s) (ht : IsSinkIn O S t)
    {x : ℕ} (hx : x ∈ (S.blocks 0).erase (s 0)) : DirPath O S s t where
  support := rowSupport s t x
  nodup := by
    obtain ⟨hxs0, hxB⟩ := Finset.mem_erase.mp hx
    have hs1 : s 1 ∈ S.blocks 1 := Subgrid.mem_verts.mp hs.1 1
    have hst_ne : ¬s = t := fun hEq ↦ by
      have hs_not : ¬O.arc s ![x, s 1] :=
        hEq ▸ (isSinkIn_iff_forall_not_arc.mp ht).2 ![x, s 1] (mem_verts_pair hxB hs1)
      exact hs_not (vec2_eq_pair s ▸ hs.2 ![x, s 1] (mem_verts_pair hxB hs1)
        (vec2_eq_pair s ▸ (adjInDim_zero_pair hxs0.symm (s 1)).gridAdj))
    dsimp [rowSupport]
    split_ifs with h1 h2 <;> simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    · exact hst_ne
    · refine ⟨⟨fun hEq ↦ hxs0 (congrFun hEq 0).symm, hst_ne⟩,
        fun hEq ↦ h1 ⟨congrFun hEq 0, congrFun hEq 1⟩⟩
    · push Not at h2
      refine ⟨⟨fun hEq ↦ hxs0 (congrFun hEq 0).symm,
          fun hEq ↦ hxs0 (congrFun hEq 0).symm, hst_ne⟩,
        ⟨fun hEq ↦ h2.2 (congrFun hEq 1), fun hEq ↦ h2.1 (congrFun hEq 0)⟩,
        fun hEq ↦ h2.1 (congrFun hEq 0)⟩
  head? := by dsimp [rowSupport]; split_ifs <;> rfl
  getLast? := by dsimp [rowSupport]; split_ifs <;> rfl
  subset_verts := by
    obtain ⟨_, hxB⟩ := Finset.mem_erase.mp hx
    have hs1 : s 1 ∈ S.blocks 1 := Subgrid.mem_verts.mp hs.1 1
    have ht1 : t 1 ∈ S.blocks 1 := Subgrid.mem_verts.mp ht.1 1
    intro v hv; dsimp [rowSupport] at hv
    split_ifs at hv <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv <;>
      rcases hv with rfl | rfl | rfl | rfl
    all_goals
      first | exact hs.1 | exact ht.1 | exact mem_verts_pair hxB hs1 | exact mem_verts_pair hxB ht1
  isChain := by
    obtain ⟨hxs0, hxB⟩ := Finset.mem_erase.mp hx
    have hs1 : s 1 ∈ S.blocks 1 := Subgrid.mem_verts.mp hs.1 1
    have ht1 : t 1 ∈ S.blocks 1 := Subgrid.mem_verts.mp ht.1 1
    have hs_pair := vec2_eq_pair s; have ht_pair := vec2_eq_pair t
    have harc_s : O.arc s ![x, s 1] :=
      hs_pair ▸ hs.2 ![x, s 1] (mem_verts_pair hxB hs1)
        (hs_pair ▸ (adjInDim_zero_pair hxs0.symm (s 1)).gridAdj)
    dsimp [rowSupport]; split_ifs with h1 h2
    · have ht_eq : (![x, s 1] : Fin 2 → ℕ) = t := by rw [ht_pair, h1.1, h1.2]
      simp [ht_eq ▸ harc_s]
    · have hadj_t : GridAdj ![x, s 1] t := by
        rw [ht_pair]; rcases h2 with hxt | hst
        · rw [hxt]; exact (adjInDim_one_pair (t 0) (fun h ↦ h1 ⟨hxt, h⟩)).gridAdj
        · rw [← hst]; exact (adjInDim_zero_pair (fun h ↦ h1 ⟨h, hst⟩) (s 1)).gridAdj
      simp [harc_s, ht.2 ![x, s 1] (mem_verts_pair hxB hs1) hadj_t.symm]
    · push Not at h2
      have harc_mid : O.arc ![x, s 1] ![x, t 1] :=
        arc_row_of_not_containsOrientation_doubleTwist hUSO hDT hS hs ht h2.2 hxB hxs0
      have harc_t : O.arc ![x, t 1] t :=
        ht_pair ▸ ht.2 ![x, t 1] (mem_verts_pair hxB ht1)
          (ht_pair ▸ (adjInDim_zero_pair h2.1 (t 1)).symm.gridAdj)
      simp [harc_s, harc_mid, harc_t]
/-- Rewrite the source and sink endpoints of a directed path along equalities. -/
def DirPath.congrEndpoints {r : ℕ} {O : GridOrientation r} {S : Subgrid r}
    {s₁ s₂ t₁ t₂ : Fin r → ℕ} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (p : DirPath O S s₁ t₁) : DirPath O S s₂ t₂ where
  support := p.support
  nodup := p.nodup
  head? := hs ▸ p.head?
  getLast? := ht ▸ p.getLast?
  subset_verts := p.subset_verts
  isChain := p.isChain
@[simp] theorem DirPath.congrEndpoints_support {r : ℕ} {O : GridOrientation r} {S : Subgrid r}
    {s₁ s₂ t₁ t₂ : Fin r → ℕ} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (p : DirPath O S s₁ t₁) : (p.congrEndpoints hs ht).support = p.support := rfl
private lemma polytopeDim_two_eq (S : Subgrid 2) :
    S.polytopeDim = (#(S.blocks 0) - 1) + (#(S.blocks 1) - 1) := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [Subgrid.polytopeDim_def, huniv, Finset.sum_pair (by decide)]
/-- Any 2D unique sink orientation $(O, S_0)$ that does not contain the double twist $\mathrm{DT}$
satisfies the Holt–Klee path condition on every subgrid $S \le S_0$ and is therefore admissible
(Section 1, lines 85–92; Section 2, line 159; Section 3.1, line 339). -/
theorem isAdmissibleUSO_of_not_containsOrientation_doubleTwist
    {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hUSO : IsUSO O S₀) (hDT : ¬ContainsOrientation O S₀ doubleTwist dtSubgrid) :
    IsAdmissibleUSO O S₀ := by
  refine ⟨hUSO, fun S hS ↦ ?_⟩
  rcases hUSO.existsUnique_isSourceIn hS with ⟨s, hs, _⟩
  rcases hUSO S hS with ⟨t, ht, _⟩
  let e₀ := GridIso.swap O S₀; let eS := GridIso.swap O S
  have hUSO_swap : IsUSO O.swap S₀.swap := e₀.isUSO_iff.mp hUSO
  have hDT_swap : ¬ContainsOrientation O.swap S₀.swap doubleTwist dtSubgrid :=
    mt e₀.containsOrientation_iff.mpr hDT
  have hS_swap : S.swap ≤ S₀.swap := Subgrid.swap_le_swap_iff.mpr hS
  let s' : S.swap.verts := eS.toEquiv ⟨s, hs.1⟩; let t' : S.swap.verts := eS.toEquiv ⟨t, ht.1⟩
  have hs_swap : IsSourceIn O.swap S.swap s'.1 := (eS.isSourceIn_iff ⟨s, hs.1⟩).mp hs
  have ht_swap : IsSinkIn O.swap S.swap t'.1 := (eS.isSinkIn_iff ⟨t, ht.1⟩).mp ht
  have hs_symm : (eS.symm.toEquiv s').1 = s :=
    congrArg Subtype.val (eS.toEquiv.symm_apply_apply ⟨s, hs.1⟩)
  have ht_symm : (eS.symm.toEquiv t').1 = t :=
    congrArg Subtype.val (eS.toEquiv.symm_apply_apply ⟨t, ht.1⟩)
  let mkCol (y : ℕ) (hy : y ∈ (S.blocks 1).erase (s 1)) : DirPath O S s t :=
    (eS.symm.mapDirPath (mkRowDirPath hUSO_swap hDT_swap hS_swap hs_swap ht_swap hy)).congrEndpoints
      hs_symm ht_symm
  have hcol_sup : ∀ (y : ℕ) (hy : y ∈ (S.blocks 1).erase (s 1)),
      (mkCol y hy).support = (rowSupport (swapVec s) (swapVec t) y).map eS.symm.mapVert :=
    fun _ _ ↦ rfl
  have heS_mapVert : ∀ w ∈ S.swap.verts, eS.symm.mapVert w = swapVec w := fun w hw ↦
    eS.symm.mapVert_of_mem hw
  let L₀ := ((S.blocks 0).erase (s 0)).toList; let L₁ := ((S.blocks 1).erase (s 1)).toList
  let P₀ : List (DirPath O S s t) :=
    L₀.attach.map (fun x ↦ mkRowDirPath hUSO hDT hS hs ht (Finset.mem_toList.mp x.2))
  let P₁ : List (DirPath O S s t) :=
    L₁.attach.map (fun y ↦ mkCol y.1 (Finset.mem_toList.mp y.2))
  let Pall : List (DirPath O S s t) := P₀ ++ P₁
  have hlen : Pall.length = S.polytopeDim := by
    dsimp [Pall, P₀, P₁, L₀, L₁]
    rw [List.length_append, List.length_map, List.length_attach, Finset.length_toList,
      List.length_map, List.length_attach, Finset.length_toList,
      Finset.card_erase_of_mem (Subgrid.mem_verts.mp hs.1 0),
      Finset.card_erase_of_mem (Subgrid.mem_verts.mp hs.1 1), polytopeDim_two_eq]
  have hcol_sec : ∀ (y : ℕ) (hy : y ∈ (S.blocks 1).erase (s 1)),
      (mkCol y hy).support[1]? = some ![s 0, y] := by
    intro y hy
    have hmem : (![y, s 0] : Fin 2 → ℕ) ∈ S.swap.verts :=
      Subgrid.mem_swap_verts_iff.mpr (mem_verts_pair (Subgrid.mem_verts.mp hs.1 0)
        (Finset.mem_erase.mp hy).2)
    rw [hcol_sup y hy, List.getElem?_map, rowSupport_second, Option.map_some]
    change some (eS.symm.mapVert ![y, s 0]) = some ![s 0, y]
    rw [heS_mapVert ![y, s 0] hmem, swapVec_pair]
  have hcol_int : ∀ (y : ℕ) (hy : y ∈ (S.blocks 1).erase (s 1)) {v : Fin 2 → ℕ},
      v ∈ (mkCol y hy).support →
        v = s ∨ v = t ∨ (v 1 = y ∧ (v 0 = s 0 ∨ (y ≠ t 1 ∧ v 0 = t 0))) := by
    intro y hy v hv
    have hsub := (mkRowDirPath hUSO_swap hDT_swap hS_swap hs_swap ht_swap hy).subset_verts
    rw [hcol_sup y hy, List.mem_map] at hv; rcases hv with ⟨w, hw, rfl⟩
    rw [heS_mapVert w (hsub w hw)]
    rcases mem_rowSupport_internal hw with rfl | rfl | ⟨hw0, hw1⟩
    · exact Or.inl (swapVec_swapVec s)
    · exact Or.inr (Or.inl (swapVec_swapVec t))
    · exact Or.inr (Or.inr ⟨hw0, hw1⟩)
  let R (p q : DirPath O S s t) : Prop := p ≠ q ∧ p.InternallyDisjoint q
  have hP₀ : P₀.Pairwise R := by
    rw [List.pairwise_map]
    refine (List.nodup_attach.mpr (Finset.nodup_toList _)).pairwise_of_forall_ne
      fun x₁ _ x₂ _ hne ↦ ⟨fun hEq ↦ ?_, fun v hv₁ hv₂ ↦ ?_⟩
    · have hsec : (mkRowDirPath hUSO hDT hS hs ht (Finset.mem_toList.mp x₁.2)).support[1]? =
          (mkRowDirPath hUSO hDT hS hs ht (Finset.mem_toList.mp x₂.2)).support[1]? := by rw [hEq]
      change (rowSupport s t x₁.1)[1]? = (rowSupport s t x₂.1)[1]? at hsec
      rw [rowSupport_second, rowSupport_second, Option.some.injEq] at hsec
      exact hne (Subtype.ext (congrFun hsec 0))
    · rcases mem_rowSupport_internal hv₁ with rfl | rfl | ⟨hv0_1, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases mem_rowSupport_internal hv₂ with rfl | rfl | ⟨hv0_2, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hne (Subtype.ext (hv0_1.symm.trans hv0_2)))
  have hP₁ : P₁.Pairwise R := by
    rw [List.pairwise_map]
    refine (List.nodup_attach.mpr (Finset.nodup_toList _)).pairwise_of_forall_ne
      fun y₁ _ y₂ _ hne ↦ ⟨fun hEq ↦ ?_, fun v hv₁ hv₂ ↦ ?_⟩
    · have hsec : (mkCol y₁.1 (Finset.mem_toList.mp y₁.2)).support[1]? =
          (mkCol y₂.1 (Finset.mem_toList.mp y₂.2)).support[1]? := by rw [hEq]
      rw [hcol_sec, hcol_sec, Option.some.injEq] at hsec
      exact hne (Subtype.ext (congrFun hsec 1))
    · rcases hcol_int y₁.1 (Finset.mem_toList.mp y₁.2) hv₁ with rfl | rfl | ⟨hv1_1, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases hcol_int y₂.1 (Finset.mem_toList.mp y₂.2) hv₂ with rfl | rfl | ⟨hv1_2, _⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hne (Subtype.ext (hv1_1.symm.trans hv1_2)))
  have hPall : Pall.Pairwise R := by
    rw [List.pairwise_append]
    refine ⟨hP₀, hP₁, fun p hp q hq ↦ ?_⟩
    rcases List.mem_map.mp hp with ⟨x, _, rfl⟩; rcases List.mem_map.mp hq with ⟨y, _, rfl⟩
    have hx_mem : x.1 ∈ (S.blocks 0).erase (s 0) := Finset.mem_toList.mp x.2
    have hy_mem : y.1 ∈ (S.blocks 1).erase (s 1) := Finset.mem_toList.mp y.2
    refine ⟨fun hEq ↦ ?_, fun v hv₁ hv₂ ↦ ?_⟩
    · have hsec : (mkRowDirPath hUSO hDT hS hs ht hx_mem).support[1]? =
          (mkCol y.1 hy_mem).support[1]? := by rw [hEq]
      change (rowSupport s t x.1)[1]? = (mkCol y.1 hy_mem).support[1]? at hsec
      rw [rowSupport_second, hcol_sec, Option.some.injEq] at hsec
      exact (Finset.mem_erase.mp hx_mem).1 (congrFun hsec 0)
    · rcases mem_rowSupport_internal hv₁ with rfl | rfl | ⟨hv0_x, hv1_cases⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases hcol_int y.1 hy_mem hv₂ with rfl | rfl | ⟨hv1_y, hv0_cases⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rcases hv1_cases with hv1_s | ⟨hxt, _⟩
          · exact False.elim ((Finset.mem_erase.mp hy_mem).1 (hv1_y.symm.trans hv1_s))
          · rcases hv0_cases with hv0_s | ⟨_, hv0_t⟩
            · exact False.elim ((Finset.mem_erase.mp hx_mem).1 (hv0_x.symm.trans hv0_s))
            · exact False.elim (hxt (hv0_x.symm.trans hv0_t))
  have hR_symm : ∀ {p q}, R p q → R q p := fun ⟨hne, hdisj⟩ ↦ ⟨hne.symm, hdisj.symm⟩
  let P (i : Fin S.polytopeDim) : DirPath O S s t := Pall[i.1]'(by omega)
  have hrel : ∀ {i j : Fin S.polytopeDim}, i ≠ j → R (P i) (P j) := by
    intro i j hij
    have hi : i.1 < Pall.length := by omega
    have hj : j.1 < Pall.length := by omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hPall i.1 j.1 hi hj hlt
    · exact hR_symm (List.pairwise_iff_getElem.mp hPall j.1 i.1 hj hi hgt)
  exact ⟨s, t, hs, ht, P, fun i j hEq ↦ by_contra fun hij ↦ (hrel hij).1 hEq,
    fun i j hij ↦ (hrel hij).2⟩
/-- **2D Admissibility Characterization** (Section 1, lines 85–92; Section 3.1, line 339):
A unique sink orientation $(O, S_0)$ on a two-dimensional grid is admissible if and only if it does
not contain the double twist $\mathrm{DT}$ (`doubleTwist` on `dtSubgrid`). -/
theorem isAdmissibleUSO_iff_not_containsOrientation_doubleTwist
    {O : GridOrientation 2} {S₀ : Subgrid 2} (hUSO : IsUSO O S₀) :
    IsAdmissibleUSO O S₀ ↔ ¬ContainsOrientation O S₀ doubleTwist dtSubgrid :=
  ⟨IsAdmissibleUSO.not_containsOrientation_doubleTwist,
    isAdmissibleUSO_of_not_containsOrientation_doubleTwist hUSO⟩
/-! ### 3. Rank-3 block signotopes never contain the double twist $\mathrm{DT}$ -/
lemma vertexSet_eq_pair_of_ne {i₀ i₁ : Fin 2} (h : i₀ ≠ i₁) (w : Fin 2 → ℕ) :
    vertexSet w = {w i₀, w i₁} := by
  fin_cases i₀ <;> fin_cases i₁
  · exact False.elim (h rfl)
  · ext x; simp [mem_vertexSet, Fin.exists_fin_two, eq_comm]
  · ext x; simp [mem_vertexSet, Fin.exists_fin_two, eq_comm, or_comm]
  · exact False.elim (h rfl)
private lemma inducedOrientation_chi_eq_decide_of_arc {B : BlockSignotope 2}
    {i : Fin 2} {u v : Fin 2 → ℕ} (hadj : AdjInDim i u v) (harc : B.inducedOrientation.arc u v) :
    B.chi (vertexSet u ∪ vertexSet v) = decide (u i < v i) := by
  rcases (hadj.inducedOrientation_arc_iff_union B.chi).mp harc with ⟨hlt, htrue⟩ | ⟨hgt, hfalse⟩
  · rw [htrue, decide_eq_true hlt]
  · rw [hfalse, decide_eq_false (not_lt_of_gt hgt)]
private lemma inducedOrientation_chi_eq_not_decide_of_arc_symm {B : BlockSignotope 2}
    {i : Fin 2} {u v : Fin 2 → ℕ} (hadj : AdjInDim i u v) (harc : B.inducedOrientation.arc v u) :
    B.chi (vertexSet u ∪ vertexSet v) = !decide (u i < v i) := by
  have hor := (hadj.symm.inducedOrientation_arc_iff_union B.chi).mp harc
  rw [Finset.union_comm] at hor
  rcases hor with ⟨hgt, htrue⟩ | ⟨hlt, hfalse⟩
  · rw [htrue, decide_eq_false (not_lt_of_gt hgt)]; rfl
  · rw [hfalse, decide_eq_true hlt]; rfl
/-- No rank-3 block signotope $B : \mathrm{BlockSignotope}\ 2$ induces a grid orientation isomorphic
to the double twist $\mathrm{DT}$ (`doubleTwist` on `dtSubgrid`, Section 2, line 159 & Section 3.1,
line 366). -/
theorem BlockSignotope.not_isGridIso_doubleTwist (B : BlockSignotope 2) :
    ¬IsGridIso B.inducedOrientation B.toSubgrid doubleTwist dtSubgrid := by
  rintro ⟨e₀⟩
  let e : GridIso doubleTwist dtSubgrid B.inducedOrientation B.toSubgrid := e₀.symm
  let d00 : dtSubgrid.verts := ⟨![0, 0], by decide⟩
  let d10 : dtSubgrid.verts := ⟨![1, 0], by decide⟩
  let d01 : dtSubgrid.verts := ⟨![0, 1], by decide⟩
  let d11 : dtSubgrid.verts := ⟨![1, 1], by decide⟩
  let d02 : dtSubgrid.verts := ⟨![0, 2], by decide⟩
  let d12 : dtSubgrid.verts := ⟨![1, 2], by decide⟩
  have hadj0 : AdjInDim 0 d00.1 d10.1 := by decide
  have hadj1 : AdjInDim 1 d00.1 d01.1 := by decide
  rcases (e.gridAdj_iff d00 d10).mp hadj0.gridAdj with ⟨i₀, hi₀_0⟩
  rcases (e.gridAdj_iff d00 d01).mp hadj1.gridAdj with ⟨i₁, hi₁_0⟩
  have hiff0 := e.adjInDim_iff_of_adjInDim hadj0 hi₀_0
  have heq0 := e.apply_eq_iff_of_adjInDim_iff hiff0
  have hiff1 := e.adjInDim_iff_of_adjInDim hadj1 hi₁_0
  have heq1 := e.apply_eq_iff_of_adjInDim_iff hiff1
  have hi₀_ne_i₁ : i₀ ≠ i₁ := fun hEq ↦
    hadj1.1 (((hiff0 d00 d01).mpr (hEq ▸ hi₁_0)).2 1 (by decide))
  let v00 := (e.toEquiv d00).1; let v10 := (e.toEquiv d10).1
  let v01 := (e.toEquiv d01).1; let v11 := (e.toEquiv d11).1
  let v02 := (e.toEquiv d02).1; let v12 := (e.toEquiv d12).1
  let x₀ := v00 i₀; let x₁ := v10 i₀; let y₀ := v00 i₁; let y₁ := v01 i₁; let y₂ := v02 i₁
  have hx₀ : x₀ ∈ B.blocks i₀ := Subgrid.mem_verts.mp (e.toEquiv d00).2 i₀
  have hx₁ : x₁ ∈ B.blocks i₀ := Subgrid.mem_verts.mp (e.toEquiv d10).2 i₀
  have hy₀ : y₀ ∈ B.blocks i₁ := Subgrid.mem_verts.mp (e.toEquiv d00).2 i₁
  have hy₁ : y₁ ∈ B.blocks i₁ := Subgrid.mem_verts.mp (e.toEquiv d01).2 i₁
  have hy₂ : y₂ ∈ B.blocks i₁ := Subgrid.mem_verts.mp (e.toEquiv d02).2 i₁
  have hi₁_01_02 : AdjInDim i₁ v01 v02 := (hiff1 d01 d02).mp (by decide)
  have hv01_i₀ : v01 i₀ = x₀ := ((heq0 d00 d01).mp rfl).symm
  have hv02_i₀ : v02 i₀ = x₀ := ((heq0 d00 d02).mp rfl).symm
  have hv11_i₀ : v11 i₀ = x₁ := ((heq0 d10 d11).mp rfl).symm
  have hv12_i₀ : v12 i₀ = x₁ := ((heq0 d10 d12).mp rfl).symm
  have hv10_i₁ : v10 i₁ = y₀ := ((heq1 d00 d10).mp rfl).symm
  have hv11_i₁ : v11 i₁ = y₁ := ((heq1 d01 d11).mp rfl).symm
  have hv12_i₁ : v12 i₁ = y₂ := ((heq1 d02 d12).mp rfl).symm
  have hset00 : vertexSet v00 = {x₀, y₀} := vertexSet_eq_pair_of_ne hi₀_ne_i₁ v00
  have hset10 : vertexSet v10 = {x₁, y₀} := by rw [vertexSet_eq_pair_of_ne hi₀_ne_i₁ v10, hv10_i₁]
  have hset01 : vertexSet v01 = {x₀, y₁} := by rw [vertexSet_eq_pair_of_ne hi₀_ne_i₁ v01, hv01_i₀]
  have hset11 : vertexSet v11 = {x₁, y₁} := by
    rw [vertexSet_eq_pair_of_ne hi₀_ne_i₁ v11, hv11_i₀, hv11_i₁]
  have hset02 : vertexSet v02 = {x₀, y₂} := by rw [vertexSet_eq_pair_of_ne hi₀_ne_i₁ v02, hv02_i₀]
  have hset12 : vertexSet v12 = {x₁, y₂} := by
    rw [vertexSet_eq_pair_of_ne hi₀_ne_i₁ v12, hv12_i₀, hv12_i₁]
  have hu_col {u w : Fin 2 → ℕ} {y : ℕ} (hu : vertexSet u = {x₀, y}) (hw : vertexSet w = {x₁, y}) :
      vertexSet u ∪ vertexSet w = {x₀, x₁, y} := by rw [hu, hw]; ext z; simp; tauto
  have hu_row {u w : Fin 2 → ℕ} {x a b : ℕ}
      (hu : vertexSet u = {x, a}) (hw : vertexSet w = {x, b}) :
      vertexSet u ∪ vertexSet w = {x, a, b} := by rw [hu, hw]; ext z; simp
  have hchi_col0 : B.chi {x₀, x₁, y₀} = decide (x₀ < x₁) := by
    rw [← hu_col hset00 hset10]
    exact inducedOrientation_chi_eq_decide_of_arc hi₀_0 ((e.arc_iff d00 d10).mp (by decide))
  dsimp only [v01, v11, v02, v12, v10] at hv01_i₀ hv02_i₀ hv11_i₀ hv12_i₀ hv10_i₁ hv11_i₁ hv12_i₁
  have hchi_col1 : B.chi {x₀, x₁, y₁} = !decide (x₀ < x₁) := by
    have h := inducedOrientation_chi_eq_not_decide_of_arc_symm ((hiff0 d01 d11).mp (by decide))
      ((e.arc_iff d11 d01).mp (by decide))
    rwa [hu_col hset01 hset11, hv01_i₀, hv11_i₀] at h
  have hchi_col2 : B.chi {x₀, x₁, y₂} = decide (x₀ < x₁) := by
    have h := inducedOrientation_chi_eq_decide_of_arc ((hiff0 d02 d12).mp (by decide))
      ((e.arc_iff d02 d12).mp (by decide))
    rwa [hu_col hset02 hset12, hv02_i₀, hv12_i₀] at h
  have hchi_r0_01 : B.chi {x₀, y₀, y₁} = decide (y₀ < y₁) := by
    rw [← hu_row hset00 hset01]
    exact inducedOrientation_chi_eq_decide_of_arc hi₁_0 ((e.arc_iff d00 d01).mp (by decide))
  have hchi_r1_01 : B.chi {x₁, y₀, y₁} = decide (y₀ < y₁) := by
    have h := inducedOrientation_chi_eq_decide_of_arc ((hiff1 d10 d11).mp (by decide))
      ((e.arc_iff d10 d11).mp (by decide))
    rwa [hu_row hset10 hset11, hv10_i₁, hv11_i₁] at h
  have hchi_r0_12 : B.chi {x₀, y₁, y₂} = decide (y₁ < y₂) := by
    rw [← hu_row hset01 hset02]
    exact inducedOrientation_chi_eq_decide_of_arc hi₁_01_02 ((e.arc_iff d01 d02).mp (by decide))
  have hchi_r1_12 : B.chi {x₁, y₁, y₂} = decide (y₁ < y₂) := by
    have h := inducedOrientation_chi_eq_decide_of_arc ((hiff1 d11 d12).mp (by decide))
      ((e.arc_iff d11 d12).mp (by decide))
    rwa [hu_row hset11 hset12, hv11_i₁, hv12_i₁] at h
  have hne01 : B.chi {x₀, x₁, y₀} ≠ B.chi {x₀, x₁, y₁} := by
    rw [hchi_col0, hchi_col1]; cases decide (x₀ < x₁) <;> decide
  have hne12 : B.chi {x₀, x₁, y₁} ≠ B.chi {x₀, x₁, y₂} := by
    rw [hchi_col1, hchi_col2]; cases decide (x₀ < x₁) <;> decide
  have hp01 := chi_pair_of_col_row B hx₀ hx₁ hy₀ hy₁ hi₀_0.1 hi₁_0.1 hchi_r0_01 hchi_r1_01 hne01
  have hp12 := chi_pair_of_col_row B hx₀ hx₁ hy₁ hy₂ hi₀_0.1 hi₁_01_02.1 hchi_r0_12 hchi_r1_12 hne12
  rcases lt_or_gt_of_ne hi₀_ne_i₁ with hij | hji
  · simp only [hij, ↓reduceIte] at hp01 hp12
    exact Bool.false_ne_true (hp12.1.symm.trans hp01.2)
  · have hnot : ¬i₀ < i₁ := not_lt_of_gt hji
    simp only [hnot, ↓reduceIte] at hp01 hp12
    exact Bool.false_ne_true ((hp01 hji).2.symm.trans (hp12 hji).1)
private lemma not_isGridIso_doubleTwist_of_dim_eq_two {d : ℕ} (hd : d = 2) (B : BlockSignotope d) :
    ¬IsGridIso B.inducedOrientation B.toSubgrid doubleTwist dtSubgrid := by
  subst hd; exact B.not_isGridIso_doubleTwist
/-- For any rank-$(r + 1)$ block signotope $B$, the induced orientation
$B.\mathrm{inducedOrientation}$ on $B.\mathrm{toSubgrid}$ never contains the double twist
$\mathrm{DT}$ (`doubleTwist` on `dtSubgrid`, Section 2, line 159 & Section 3.1, lines 364–366). -/
theorem BlockSignotope.not_containsOrientation_doubleTwist {r : ℕ} (B : BlockSignotope r) :
    ¬ContainsOrientation B.inducedOrientation B.toSubgrid doubleTwist dtSubgrid := by
  rintro ⟨S, hS, hiso⟩
  rcases B.exists_blockSignotope_isGridIso S hS with ⟨B', hiso'⟩
  rcases hiso with ⟨e⟩
  exact not_isGridIso_doubleTwist_of_dim_eq_two (e.gridDim_eq.trans dtSubgrid_gridDim)
    B' (hiso'.symm.trans ⟨e⟩)
/-- Every 2D grid orientation induced by a rank-3 block signotope $B : \mathrm{BlockSignotope}\ 2$
is an admissible unique sink orientation (Section 2, lines 143–160 & Section 3.1, line 357). -/
theorem BlockSignotope.isAdmissibleUSO_dim_two (B : BlockSignotope 2) :
    IsAdmissibleUSO B.inducedOrientation B.toSubgrid :=
  isAdmissibleUSO_of_not_containsOrientation_doubleTwist
    B.isUSO_inducedOrientation B.not_containsOrientation_doubleTwist

end Papers.arxiv_2604_04097
