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

public import Papers.arxiv_2604_04097.PseudolineArrangement
public import PaperLib.Order.Extension.LinearExtension
import Mathlib.Tactic.FinCases

/-!
# Grid Curve Single-Crossing Property and Crossing Posets

This module formalizes coordinate transpose duality, the single-crossing property of the blue and
red grid curves (`blueCurve_single_crossing`, `redCurve_single_crossing`), and the partial orders
`BluePoset` and `RedPoset` with linear extensions (`exists_isLinearExtensionOf_bluePrec`,
`exists_isLinearExtensionOf_redPrec`) from Section 2.2 (lines 169–185) of Sandro M. Roch,
*Signotopes Induce Unique Sink Orientations on Grids* (`arXiv:2604.04097v1`).

## Source correspondence

* Section 2.2, lines 169–185: `blueCurve_single_crossing`, `redCurve_single_crossing`,
  `BluePoset`, `RedPoset`, `exists_isLinearExtensionOf_bluePrec`,
  `exists_isLinearExtensionOf_redPrec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_04097

open Finset

/-- File-local decidability instance for `AdjInDim`. -/
local instance instDecidableAdjInDimGridCurves {r : ℕ} (i : Fin r) (u v : Fin r → ℕ) :
    Decidable (AdjInDim i u v) :=
  inferInstanceAs (Decidable (u i ≠ v i ∧ ∀ j : Fin r, j ≠ i → u j = v j))
/-- File-local decidability instance for `GridAdj`. -/
local instance instDecidableGridAdjGridCurves {r : ℕ} (u v : Fin r → ℕ) :
    Decidable (GridAdj u v) := inferInstanceAs (Decidable (∃ i : Fin r, AdjInDim i u v))

/-! ### 1. Coordinate transpose duality and grid curve bijections -/
private lemma rf_swap_coord (O : GridOrientation 2) (S₀ : Subgrid 2) (p q : ℕ) (i : Fin 2) :
    rf O.swap S₀.swap ![q, p] i = rf O S₀ ![p, q] (1 - i) := by
  classical
  have hup (k : Fin 2) (c : ℕ) :
      swapVec (Function.update ![q, p] k c) = Function.update ![p, q] (1 - k) c := by
    ext j; fin_cases k <;> fin_cases j <;> rfl
  change rfCoord O.swap S₀.swap ![q, p] i = rfCoord O S₀ ![p, q] (1 - i)
  rw [rfCoord_def, rfCoord_def]; congr 1; ext c
  simp only [mem_filter, GridOrientation.swap_arc, swapVec_pair, hup]; fin_cases i <;> rfl
theorem rf_swap_zero (O : GridOrientation 2) (S₀ : Subgrid 2) (p q : ℕ) :
    rf O.swap S₀.swap ![q, p] 0 = rf O S₀ ![p, q] 1 := rf_swap_coord O S₀ p q 0
theorem rf_swap_one (O : GridOrientation 2) (S₀ : Subgrid 2) (p q : ℕ) :
    rf O.swap S₀.swap ![q, p] 1 = rf O S₀ ![p, q] 0 := rf_swap_coord O S₀ p q 1
theorem redColOf_eq_blueRowOf_swap (O : GridOrientation 2) (S₀ : Subgrid 2) (j : ℕ) :
    redColOf O S₀ j = blueRowOf O.swap S₀.swap (#(S₀.blocks 1) - 1 - j) := by
  classical
  have hr {p q a b : ℕ} : rf O.swap S₀.swap ![q, p] = ![b, a] ↔ rf O S₀ ![p, q] = ![a, b] := by
    simp only [funext_iff, Fin.forall_fin_two, rf_swap_zero, rf_swap_one]; exact and_comm
  change ({v ∈ S₀.verts | rf O S₀ v = ![0, #(S₀.blocks 1) - 1 - j]}.image (· 1)).sum id =
    ({w ∈ S₀.swap.verts | rf O.swap S₀.swap w = ![#(S₀.blocks 1) - 1 - j, 0]}.image (· 0)).sum id
  congr 1; ext c; simp only [mem_image, mem_filter]
  refine ⟨fun ⟨v, ⟨hv, h⟩, e⟩ ↦ ⟨swapVec v, ⟨Subgrid.mem_swap_verts_iff.mpr (by simpa using hv),
    by rw [vec2_eq_pair v] at h ⊢; rw [swapVec_pair]; exact hr.mpr h⟩, by simpa using e⟩,
    fun ⟨w, ⟨hw, h⟩, e⟩ ↦ ⟨swapVec w, ⟨Subgrid.mem_swap_verts_iff.mp hw,
      by rw [vec2_eq_pair w] at h ⊢; rw [swapVec_pair]; exact hr.mp h⟩, by simpa using e⟩⟩
theorem redCurve_eq_blueCurve_swap (O : GridOrientation 2) (S₀ : Subgrid 2) (j x : ℕ) :
    redCurve O S₀ j x = blueCurve O.swap S₀.swap (#(S₀.blocks 1) - 1 - j) x := by
  classical
  change ({p ∈ S₀.blocks 0 | rf O S₀ ![p, redColOf O S₀ j] 0 = x}.image
    (fun p ↦ rf O S₀ ![p, redColOf O S₀ j] 1)).sum id = ({c ∈ S₀.swap.blocks 1 |
      rf O.swap S₀.swap ![blueRowOf O.swap S₀.swap (#(S₀.blocks 1) - 1 - j), c] 1 = x}.image
    (fun c ↦ rf O.swap S₀.swap ![blueRowOf O.swap S₀.swap (#(S₀.blocks 1) - 1 - j), c] 0)).sum id
  rw [redColOf_eq_blueRowOf_swap]; congr 1; ext a
  simp only [mem_image, mem_filter, Subgrid.swap_blocks_one, rf_swap_one, rf_swap_zero]
theorem redPrec_iff_bluePrec_swap {O : GridOrientation 2} {S₀ : Subgrid 2} {j₁ j₂ : ℕ}
    (hj₂ : j₂ < #(S₀.blocks 1)) : redPrec O S₀ j₁ j₂ ↔
      bluePrec O.swap S₀.swap (#(S₀.blocks 1) - 1 - j₂) (#(S₀.blocks 1) - 1 - j₁) := by
  simp only [redPrec_def, bluePrec_def, Subgrid.swap_blocks_zero, Subgrid.swap_blocks_one,
    redCurve_eq_blueCurve_swap]
  exact ⟨fun ⟨_, _, x, hx, h⟩ ↦ ⟨by omega, by omega, x, hx, h⟩,
    fun ⟨_, _, x, hx, h⟩ ↦ ⟨by omega, hj₂, x, hx, h⟩⟩
theorem IsUSO.existsUnique_rf_blueRowOf_zero {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hO : IsUSO O S₀) {i : ℕ} (hi : i < #(S₀.blocks 0)) : blueRowOf O S₀ i ∈ S₀.blocks 0 ∧
      ∃! c, c ∈ S₀.blocks 1 ∧ rf O S₀ ![blueRowOf O S₀ i, c] = ![i, 0] := by
  rcases (hO.bijOn_rf le_rfl).2.2 ((mem_rfTarget (a := ![i, 0])).mpr
    (Fin.forall_fin_two.mpr ⟨hi, S₀.card_blocks_pos 1⟩)) with ⟨v, hv, hrf⟩
  have hr := hO.blueRowOf_eq_of_rf_eq hv hrf; have hv0 := Subgrid.mem_verts.mp hv 0
  refine ⟨hr ▸ hv0, v 1, ⟨Subgrid.mem_verts.mp hv 1, by rwa [hr, ← vec2_eq_pair v]⟩,
    fun c ⟨hc, h⟩ ↦ congrFun ((hO.bijOn_rf le_rfl).2.1
      (mem_verts_pair (hr ▸ hv0) hc) hv (h.trans hrf.symm)) 1⟩
theorem IsUSO.blueRowOf_mem {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀) {i : ℕ}
    (hi : i < #(S₀.blocks 0)) : blueRowOf O S₀ i ∈ S₀.blocks 0 :=
  (hO.existsUnique_rf_blueRowOf_zero hi).1
theorem IsUSO.blueRowOf_inj {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < #(S₀.blocks 0)) (hi₂ : i₂ < #(S₀.blocks 0))
    (hEq : blueRowOf O S₀ i₁ = blueRowOf O S₀ i₂) : i₁ = i₂ := by
  rcases (hO.existsUnique_rf_blueRowOf_zero hi₁).2 with ⟨c₁, ⟨hc₁, hrf₁⟩, _⟩
  rcases (hO.existsUnique_rf_blueRowOf_zero hi₂).2 with ⟨c₂, ⟨hc₂, hrf₂⟩, _⟩
  have hc := (hO.bijOn_rf_row (hO.blueRowOf_mem hi₁)).2.1 hc₁ hc₂
    ((congrFun hrf₁ 1).trans (by rw [hEq]; exact (congrFun hrf₂ 1).symm))
  exact congrFun (show (![i₁, 0] : Fin 2 → ℕ) = ![i₂, 0] by rw [← hrf₁, hc, hEq, hrf₂]) 0
/-- `i ↦ blueRowOf O S₀ i` is a bijection from `Fin #(S₀.blocks 0)` onto `S₀.blocks 0`. -/
theorem blueRowOf_bijOn {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀) :
    Set.BijOn (fun i : Fin #(S₀.blocks 0) ↦ blueRowOf O S₀ i.1) Set.univ (S₀.blocks 0 : Set ℕ) := by
  refine ⟨fun i _ ↦ hO.blueRowOf_mem i.2, fun i₁ _ i₂ _ h ↦ Fin.ext (hO.blueRowOf_inj i₁.2 i₂.2 h),
    fun p hp ↦ ?_⟩
  rcases (hO.bijOn_rf_row hp).2.2 (mem_range.mpr (S₀.card_blocks_pos 1)) with ⟨c, hc, h0⟩
  exact ⟨⟨rf O S₀ ![p, c] 0, rfCoord_lt_card O (mem_verts_pair hp hc) 0⟩, Set.mem_univ _,
    hO.blueRowOf_eq_of_rf_eq (mem_verts_pair hp hc) (by ext k; fin_cases k <;> [rfl; exact h0])⟩
theorem IsUSO.redColOf_mem {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀) {j : ℕ}
    (hj : j < #(S₀.blocks 1)) : redColOf O S₀ j ∈ S₀.blocks 1 :=
  redColOf_eq_blueRowOf_swap O S₀ j ▸
    ((GridIso.swap O S₀).isUSO_iff.mp hO).blueRowOf_mem (by simp; omega)
theorem IsUSO.redColOf_inj {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < #(S₀.blocks 1)) (hj₂ : j₂ < #(S₀.blocks 1))
    (hEq : redColOf O S₀ j₁ = redColOf O S₀ j₂) : j₁ = j₂ := by
  rw [redColOf_eq_blueRowOf_swap, redColOf_eq_blueRowOf_swap] at hEq
  have := ((GridIso.swap O S₀).isUSO_iff.mp hO).blueRowOf_inj (by simp; omega) (by simp; omega) hEq
  omega
/-- `j ↦ redColOf O S₀ j` is a bijection from `Fin #(S₀.blocks 1)` onto `S₀.blocks 1`. -/
theorem redColOf_bijOn {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀) :
    Set.BijOn (fun j : Fin #(S₀.blocks 1) ↦ redColOf O S₀ j.1) Set.univ (S₀.blocks 1 : Set ℕ) := by
  refine ⟨fun j _ ↦ hO.redColOf_mem j.2, fun j₁ _ j₂ _ h ↦ Fin.ext (hO.redColOf_inj j₁.2 j₂.2 h),
    fun q hq ↦ ?_⟩
  rcases (hO.bijOn_rf_col hq).2.2 (mem_range.mpr (S₀.card_blocks_pos 0)) with ⟨p, hp, h0⟩
  have hv := mem_verts_pair hp hq; have hy := rfCoord_lt_card O hv 1
  refine ⟨⟨#(S₀.blocks 1) - 1 - rf O S₀ ![p, q] 1, by omega⟩, Set.mem_univ _,
    hO.redColOf_eq_of_rf_eq hv (by ext k; fin_cases k <;> [exact h0; (dsimp; omega)])⟩
/-- Unique column characterization and value bound for `blueCurve O S₀ i y` (Sec. 2.2, line 171). -/
theorem blueCurve_eq_rf_zero {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀)
    {i y : ℕ} (hi : i < #(S₀.blocks 0)) (hy : y < #(S₀.blocks 1)) :
    ∃! c, c ∈ S₀.blocks 1 ∧ rf O S₀ ![blueRowOf O S₀ i, c] 1 = y ∧
      blueCurve O S₀ i y = rf O S₀ ![blueRowOf O S₀ i, c] 0 ∧
      blueCurve O S₀ i y < #(S₀.blocks 0) := by
  classical
  have hp := hO.blueRowOf_mem hi; have hbij := hO.bijOn_rf_row hp
  rcases hbij.2.2 (mem_range.mpr hy) with ⟨c, hc, hcy⟩
  have hset : {c' ∈ S₀.blocks 1 | rf O S₀ ![blueRowOf O S₀ i, c'] 1 = y} = {c} := by
    ext c'; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hc', e⟩ ↦ hbij.2.1 hc' hc (e.trans hcy.symm), fun e ↦ e ▸ ⟨hc, hcy⟩⟩
  have hcurve : blueCurve O S₀ i y = rf O S₀ ![blueRowOf O S₀ i, c] 0 := by
    change ({c' ∈ S₀.blocks 1 | rf O S₀ ![blueRowOf O S₀ i, c'] 1 = y}.image
      (fun c' ↦ rf O S₀ ![blueRowOf O S₀ i, c'] 0)).sum id = _; rw [hset]; simp
  exact ⟨c, ⟨hc, hcy, hcurve, hcurve ▸ rfCoord_lt_card O (mem_verts_pair hp hc) 0⟩,
    fun c' ⟨hc', hc'y, _, _⟩ ↦ hbij.2.1 hc' hc (hc'y.trans hcy.symm)⟩
theorem IsUSO.blueCurve_eq_of_rf_one {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀)
    {i : ℕ} (hi : i < #(S₀.blocks 0)) {c : ℕ} (hc : c ∈ S₀.blocks 1) :
    blueCurve O S₀ i (rf O S₀ ![blueRowOf O S₀ i, c] 1) = rf O S₀ ![blueRowOf O S₀ i, c] 0 := by
  have hp := hO.blueRowOf_mem hi
  rcases blueCurve_eq_rf_zero hO hi (rfCoord_lt_card O (mem_verts_pair hp hc) 1) with
    ⟨c₀, ⟨hc₀, hc₀y, hcurve, _⟩, _⟩
  rwa [← (hO.bijOn_rf_row hp).2.1 hc hc₀ hc₀y.symm] at hcurve
@[simp] theorem IsUSO.blueCurve_zero {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀)
    {i : ℕ} (hi : i < #(S₀.blocks 0)) : blueCurve O S₀ i 0 = i := by
  rcases (hO.existsUnique_rf_blueRowOf_zero hi).2 with ⟨c₀, ⟨hc₀, hrf₀⟩, _⟩
  rw [← show rf O S₀ ![blueRowOf O S₀ i, c₀] 1 = 0 from congrFun hrf₀ 1,
    hO.blueCurve_eq_of_rf_one hi hc₀]; exact congrFun hrf₀ 0
/-- For each fixed $y$, `i ↦ blueCurve O S₀ i y` is a bijection on `Fin #(S₀.blocks 0)`. -/
theorem blueCurve_injOn_y {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀)
    {y : ℕ} (hy : y < #(S₀.blocks 1)) : Function.Bijective (fun i : Fin #(S₀.blocks 0) ↦
      (⟨blueCurve O S₀ i.1 y, (blueCurve_eq_rf_zero hO i.2 hy).choose_spec.1.2.2.2⟩ :
        Fin #(S₀.blocks 0))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ hEq ↦ ?_, rfl⟩
  rcases blueCurve_eq_rf_zero hO i₁.2 hy with ⟨c₁, ⟨hc₁, hy₁, hx₁, _⟩, _⟩
  rcases blueCurve_eq_rf_zero hO i₂.2 hy with ⟨c₂, ⟨hc₂, hy₂, hx₂, _⟩, _⟩
  exact Fin.ext <| hO.blueRowOf_inj i₁.2 i₂.2 <| congrFun ((hO.bijOn_rf le_rfl).2.1
    (mem_verts_pair (hO.blueRowOf_mem i₁.2) hc₁) (mem_verts_pair (hO.blueRowOf_mem i₂.2) hc₂)
    (by ext k; fin_cases k <;> [exact hx₁.symm.trans ((congrArg Fin.val hEq).trans hx₂);
      exact hy₁.trans hy₂.symm])) 0

/-! ### 2. Curve-order characterization and single-crossing property -/
lemma IsUSO.arc_trans_dim {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀)
    {k : Fin 2} {u₁ u₂ u₃ : Fin 2 → ℕ} (h₁ : u₁ ∈ S₀.verts) (h₂ : u₂ ∈ S₀.verts)
    (h₃ : u₃ ∈ S₀.verts) (ha₁₂ : AdjInDim k u₁ u₂) (ha₂₃ : AdjInDim k u₂ u₃) (hne : u₁ k ≠ u₃ k)
    (h₁₂ : O.arc u₁ u₂) (h₂₃ : O.arc u₂ u₃) : O.arc u₁ u₃ :=
  (hO.arc_iff_rf_lt h₁ h₃ ⟨hne, fun j hj ↦ (ha₁₂.2 j hj).trans (ha₂₃.2 j hj)⟩).mpr <|
    ((hO.arc_iff_rf_lt h₂ h₃ ha₂₃).mp h₂₃).trans ((hO.arc_iff_rf_lt h₁ h₂ ha₁₂).mp h₁₂)
private def sub2x2 (a b c d : ℕ) : Subgrid 2 := ⟨![{a, b}, {c, d}], fun k ↦ by fin_cases k <;> simp⟩
private lemma sub2x2_le {S : Subgrid 2} {a b c d : ℕ} (ha : a ∈ S.blocks 0) (hb : b ∈ S.blocks 0)
    (hc : c ∈ S.blocks 1) (hd : d ∈ S.blocks 1) : sub2x2 a b c d ≤ S := fun k z hz ↦ by
  fin_cases k <;> dsimp [sub2x2] at hz <;> rcases mem_insert.mp hz with rfl | h <;>
    [exact ha; exact mem_singleton.mp h ▸ hb; exact hc; exact mem_singleton.mp h ▸ hd]
private lemma arc_col_iff_of_rf_one_eq {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀)
    {p₁ p₂ c₁ c₂ : ℕ} (hp₁ : p₁ ∈ S₀.blocks 0) (hp₂ : p₂ ∈ S₀.blocks 0) (hp : p₁ ≠ p₂)
    (hc₁ : c₁ ∈ S₀.blocks 1) (hc₂ : c₂ ∈ S₀.blocks 1)
    (hy : rf O S₀ ![p₁, c₁] 1 = rf O S₀ ![p₂, c₂] 1) :
    O.arc ![p₁, c₁] ![p₂, c₁] ↔ O.arc ![p₁, c₂] ![p₂, c₂] := by
  classical
  let S : Subgrid 2 :=
    ⟨![{p₁, p₂}, S₀.blocks 1], fun k ↦ by fin_cases k <;> [simp; exact S₀.nonempty 1]⟩
  have hS : S ≤ S₀ := fun k c hc ↦ by
    fin_cases k; exacts [(mem_insert.mp hc).elim (· ▸ hp₁) (mem_singleton.mp · ▸ hp₂), hc]
  have hne : rf O S ![p₁, c₁] 0 ≠ rf O S ![p₂, c₂] 0 := fun h0 ↦ hp <| congrFun
    ((hO.bijOn_rf hS).2.1 (mem_verts_pair (by simp [S]) hc₁) (mem_verts_pair (by simp [S]) hc₂)
      (by ext k; fin_cases k <;> [exact h0; exact hy])) 0
  have hc (p p' col : ℕ) (hs : ({p₁, p₂} : Finset ℕ) = {p, p'}) :
      rf O S ![p, col] 0 = if O.arc ![p, col] ![p', col] then 1 else 0 := by
    change rfCoord O S ![p, col] 0 = _; rw [rfCoord_def]; dsimp [S]
    rw [hs, filter_insert, filter_singleton,
      show Function.update ![p, col] 0 p = ![p, col] by ext k; fin_cases k <;> rfl,
      show Function.update ![p, col] 0 p' = ![p', col] by ext k; fin_cases k <;> rfl]
    by_cases h : O.arc ![p, col] ![p', col] <;> simp [h]
  rw [← O.not_arc_iff_arc (adjInDim_zero_pair hp c₂).symm.gridAdj, hc p₁ p₂ c₁ rfl,
    hc p₂ p₁ c₂ (insert_comm p₁ p₂ ∅)] at *
  by_cases h1 : O.arc ![p₁, c₁] ![p₂, c₁] <;> by_cases h2 : O.arc ![p₂, c₂] ![p₁, c₂] <;> simp_all
private lemma rf_zero_lt_of_arc_col {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀)
    {p₁ p₂ c₁ c₂ : ℕ} (hp₁ : p₁ ∈ S₀.blocks 0) (hp₂ : p₂ ∈ S₀.blocks 0) (hp : p₁ ≠ p₂)
    (hc₁ : c₁ ∈ S₀.blocks 1) (hc₂ : c₂ ∈ S₀.blocks 1)
    (hy : rf O S₀ ![p₁, c₁] 1 = rf O S₀ ![p₂, c₂] 1) (harc : O.arc ![p₁, c₁] ![p₂, c₁]) :
    rf O S₀ ![p₂, c₂] 0 < rf O S₀ ![p₁, c₁] 0 := by
  classical
  have harc₂ := (arc_col_iff_of_rf_one_eq hO hp₁ hp₂ hp hc₁ hc₂ hy).mp harc
  have hsub : {q ∈ S₀.blocks 0 | O.arc ![p₂, c₂] ![q, c₂]} ⊆
      ({q ∈ S₀.blocks 0 | O.arc ![p₁, c₁] ![q, c₁]}).erase p₂ := fun q hq ↦ by
    rcases mem_filter.mp hq with ⟨hqB, hp₂q⟩
    refine mem_erase.mpr ⟨fun e ↦ O.arc_irrefl _ (e ▸ hp₂q), mem_filter.mpr ⟨hqB, ?_⟩⟩
    by_contra hn
    let T : Subgrid 2 :=
      ⟨![{p₁, p₂, q}, S₀.blocks 1], fun k ↦ by fin_cases k <;> [simp; exact S₀.nonempty 1]⟩
    have hT : T ≤ S₀ := fun k z hz ↦ by
      fin_cases k <;> [exact (mem_insert.mp hz).elim (· ▸ hp₁) fun h ↦
        (mem_insert.mp h).elim (· ▸ hp₂) (mem_singleton.mp · ▸ hqB); exact hz]
    have hcalc (p a b col : ℕ) (hs : ({p₁, p₂, q} : Finset ℕ) = {p, a, b})
        (ha : O.arc ![p, col] ![a, col]) (hb : ¬O.arc ![p, col] ![b, col]) :
        rf O T ![p, col] 0 = 1 := by
      change rfCoord O T ![p, col] 0 = 1; rw [rfCoord_def]; dsimp [T]
      have up (z : ℕ) : Function.update ![p, col] 0 z = ![z, col] := by ext k; fin_cases k <;> rfl
      rw [hs, filter_insert, filter_insert, filter_singleton, up, up, up]; simp [ha, hb]
    have e0 := (hcalc p₁ p₂ q c₁ rfl harc hn).trans
      (hcalc p₂ q p₁ c₂ (by ext z; simp; tauto) hp₂q (O.arc_asymm harc₂)).symm
    exact hp <| congrFun ((hO.bijOn_rf hT).2.1 (mem_verts_pair (by simp [T]) hc₁)
      (mem_verts_pair (by simp [T]) hc₂) (by ext k; fin_cases k <;> [exact e0; exact hy])) 0
  have hp₂m : p₂ ∈ {q ∈ S₀.blocks 0 | O.arc ![p₁, c₁] ![q, c₁]} := mem_filter.mpr ⟨hp₂, harc⟩
  have hle := card_le_card hsub; rw [card_erase_of_mem hp₂m] at hle
  have hpos : 0 < #{q ∈ S₀.blocks 0 | O.arc ![p₁, c₁] ![q, c₁]} := card_pos.mpr ⟨p₂, hp₂m⟩
  have hrf (p col : ℕ) : rf O S₀ ![p, col] 0 = #{q ∈ S₀.blocks 0 | O.arc ![p, col] ![q, col]} := by
    change rfCoord O S₀ ![p, col] 0 = _; rw [rfCoord_def]; congr 1; ext q; simp only [mem_filter]
    rw [show Function.update ![p, col] 0 q = ![q, col] by ext k; fin_cases k <;> rfl]
  rw [hrf, hrf]; omega
theorem IsUSO.blueCurve_lt_iff_arc_left {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < #(S₀.blocks 0)) (hi₂ : i₂ < #(S₀.blocks 0)) (hne : i₁ ≠ i₂) {c : ℕ}
    (hc : c ∈ S₀.blocks 1) : blueCurve O S₀ i₂ (rf O S₀ ![blueRowOf O S₀ i₁, c] 1) <
      blueCurve O S₀ i₁ (rf O S₀ ![blueRowOf O S₀ i₁, c] 1) ↔
        O.arc ![blueRowOf O S₀ i₁, c] ![blueRowOf O S₀ i₂, c] := by
  have hp₁ := hO.blueRowOf_mem hi₁; have hp₂ := hO.blueRowOf_mem hi₂
  have hp_ne : blueRowOf O S₀ i₁ ≠ blueRowOf O S₀ i₂ := fun e ↦ hne (hO.blueRowOf_inj hi₁ hi₂ e)
  rcases (hO.bijOn_rf_row hp₂).2.2 (mem_range.mpr (rfCoord_lt_card O (mem_verts_pair hp₁ hc) 1))
    with ⟨c₂, hc₂, hc₂y⟩
  change rf O S₀ ![blueRowOf O S₀ i₂, c₂] 1 = rf O S₀ ![blueRowOf O S₀ i₁, c] 1 at hc₂y
  rw [← hc₂y, hO.blueCurve_eq_of_rf_one hi₂ hc₂, hc₂y, hO.blueCurve_eq_of_rf_one hi₁ hc]
  refine ⟨fun hlt ↦ by_contra fun hn ↦ lt_asymm hlt <| rf_zero_lt_of_arc_col hO hp₂ hp₁ hp_ne.symm
    hc₂ hc hc₂y ((arc_col_iff_of_rf_one_eq hO hp₂ hp₁ hp_ne.symm hc₂ hc hc₂y).mpr
      ((O.not_arc_iff_arc (adjInDim_zero_pair hp_ne c).gridAdj).mp hn)),
    rf_zero_lt_of_arc_col hO hp₁ hp₂ hp_ne hc hc₂ hc₂y.symm⟩
theorem IsUSO.blueCurve_lt_iff_arc_right {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < #(S₀.blocks 0)) (hi₂ : i₂ < #(S₀.blocks 0)) (hne : i₁ ≠ i₂) {c : ℕ}
    (hc : c ∈ S₀.blocks 1) : blueCurve O S₀ i₂ (rf O S₀ ![blueRowOf O S₀ i₂, c] 1) <
      blueCurve O S₀ i₁ (rf O S₀ ![blueRowOf O S₀ i₂, c] 1) ↔
        O.arc ![blueRowOf O S₀ i₁, c] ![blueRowOf O S₀ i₂, c] := by
  have hp₁ := hO.blueRowOf_mem hi₁; have hp₂ := hO.blueRowOf_mem hi₂
  have hp_ne : blueRowOf O S₀ i₁ ≠ blueRowOf O S₀ i₂ := fun e ↦ hne (hO.blueRowOf_inj hi₁ hi₂ e)
  rcases (hO.bijOn_rf_row hp₁).2.2 (mem_range.mpr (rfCoord_lt_card O (mem_verts_pair hp₂ hc) 1))
    with ⟨c₁, hc₁, hc₁y⟩
  change rf O S₀ ![blueRowOf O S₀ i₁, c₁] 1 = rf O S₀ ![blueRowOf O S₀ i₂, c] 1 at hc₁y
  rw [← hc₁y, hO.blueCurve_lt_iff_arc_left hi₁ hi₂ hne hc₁]
  exact arc_col_iff_of_rf_one_eq hO hp₁ hp₂ hp_ne hc₁ hc hc₁y
lemma arc_row_of_arc_col_opp {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀)
    {p₁ p₂ c c' : ℕ} (hp₁ : p₁ ∈ S₀.blocks 0) (hp₂ : p₂ ∈ S₀.blocks 0) (hc : c ∈ S₀.blocks 1)
    (hc' : c' ∈ S₀.blocks 1) (hcc' : c ≠ c') (hcol₁ : O.arc ![p₁, c] ![p₂, c])
    (hcol₂ : O.arc ![p₂, c'] ![p₁, c']) (hrow₁ : O.arc ![p₁, c] ![p₁, c']) :
    O.arc ![p₂, c] ![p₂, c'] := by
  by_contra hn; have hrow₂ := (O.not_arc_iff_arc (adjInDim_one_pair p₂ hcc').gridAdj).mp hn
  have hs (a b : ℕ) (ha : a ∈ ({p₁, p₂} : Finset ℕ)) (hb : b ∈ ({c, c'} : Finset ℕ))
      (h0 : ∀ a' ∈ ({p₁, p₂} : Finset ℕ), ¬O.arc ![a, b] ![a', b])
      (h1 : ∀ b' ∈ ({c, c'} : Finset ℕ), ¬O.arc ![a, b] ![a, b']) :
      IsSinkIn O (sub2x2 p₁ p₂ c c') ![a, b] :=
    isSinkIn_iff_forall_not_arc.mpr ⟨mem_verts_pair ha hb, fun w hw harc ↦ by
      rcases O.arc_gridAdj harc with ⟨k, hk⟩; rw [Subgrid.mem_verts, Fin.forall_fin_two] at hw
      fin_cases k
      · rw [vec2_eq_pair w, (hk.2 1 (by decide)).symm] at harc; exact h0 _ hw.1 harc
      · rw [vec2_eq_pair w, (hk.2 0 (by decide)).symm] at harc; exact h1 _ hw.2 harc⟩
  rcases hO (sub2x2 p₁ p₂ c c') (sub2x2_le hp₁ hp₂ hc hc') with ⟨_, _, hu⟩
  have s1 := hu _ (hs p₁ c' (by simp) (by simp)
    (fun _ h ↦ (mem_insert.mp h).elim (· ▸ O.arc_irrefl _) (mem_singleton.mp · ▸ O.arc_asymm hcol₂))
    (fun _ h ↦ (mem_insert.mp h).elim
      (· ▸ O.arc_asymm hrow₁) (mem_singleton.mp · ▸ O.arc_irrefl _)))
  have s2 := hu _ (hs p₂ c (by simp) (by simp)
    (fun _ h ↦ (mem_insert.mp h).elim (· ▸ O.arc_asymm hcol₁) (mem_singleton.mp · ▸ O.arc_irrefl _))
    (fun _ h ↦ (mem_insert.mp h).elim
      (· ▸ O.arc_irrefl _) (mem_singleton.mp · ▸ O.arc_asymm hrow₂)))
  exact O.arc_ne hcol₁ (by rw [show p₁ = p₂ from congrFun (s1.trans s2.symm) 0])
lemma arc_row_of_arc_col_opp_rev {O : GridOrientation 2} {S₀ : Subgrid 2} (hO : IsUSO O S₀)
    {p₁ p₂ c c' : ℕ} (hp₁ : p₁ ∈ S₀.blocks 0) (hp₂ : p₂ ∈ S₀.blocks 0) (hc : c ∈ S₀.blocks 1)
    (hc' : c' ∈ S₀.blocks 1) (hcc' : c ≠ c') (hcol₁ : O.arc ![p₂, c] ![p₁, c])
    (hcol₂ : O.arc ![p₁, c'] ![p₂, c']) (hrow₁ : O.arc ![p₁, c] ![p₁, c']) :
    O.arc ![p₂, c] ![p₂, c'] := by
  by_contra hn; have hrow₂ := (O.not_arc_iff_arc (adjInDim_one_pair p₂ hcc').gridAdj).mp hn
  rcases hO (sub2x2 p₁ p₂ c c') (sub2x2_le hp₁ hp₂ hc hc') with ⟨s, hs, _⟩
  rcases isSinkIn_iff_forall_not_arc.mp hs with ⟨hsQ, hno⟩
  rw [vec2_eq_pair s] at hno; rw [Subgrid.mem_verts, Fin.forall_fin_two] at hsQ
  dsimp [sub2x2] at hsQ; simp only [mem_insert, mem_singleton] at hsQ
  rcases hsQ with ⟨rfl | rfl, rfl | rfl⟩
  exacts [hno ![s 0, c'] (mem_verts_pair (by simp [sub2x2]) (by simp [sub2x2])) hrow₁,
    hno ![p₂, s 1] (mem_verts_pair (by simp [sub2x2]) (by simp [sub2x2])) hcol₂,
    hno ![p₁, s 1] (mem_verts_pair (by simp [sub2x2]) (by simp [sub2x2])) hcol₁,
    hno ![s 0, c] (mem_verts_pair (by simp [sub2x2]) (by simp [sub2x2])) hrow₂]
/-- **Single-Crossing Property for Blue Grid Curves** (Section 2.2, line 171). -/
theorem blueCurve_single_crossing {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) {i₁ i₂ y₁ y₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂ : i₂ < #(S₀.blocks 0))
    (hy₁₂ : y₁ < y₂) (hy₂ : y₂ < #(S₀.blocks 1))
    (hcross : blueCurve O S₀ i₂ y₁ < blueCurve O S₀ i₁ y₁) :
    blueCurve O S₀ i₂ y₂ < blueCurve O S₀ i₁ y₂ := by
  have hUSO := hAdm.isUSO; have hDT := hAdm.not_containsOrientation_doubleTwist
  have hi₁ := hi₁₂.trans hi₂; have hy₁ := hy₁₂.trans hy₂
  have hy₀ : 0 < y₁ := by
    by_contra h0; rw [show y₁ = 0 by omega, hUSO.blueCurve_zero hi₁, hUSO.blueCurve_zero hi₂]
      at hcross; omega
  let p₁ := blueRowOf O S₀ i₁; let p₂ := blueRowOf O S₀ i₂
  have hp₁ := hUSO.blueRowOf_mem hi₁; have hp₂ := hUSO.blueRowOf_mem hi₂
  have hp_ne : p₁ ≠ p₂ := fun e ↦ (ne_of_lt hi₁₂) (hUSO.blueRowOf_inj hi₁ hi₂ e)
  rcases blueCurve_eq_rf_zero hUSO hi₁ (S₀.card_blocks_pos 1) with ⟨c₀, ⟨hc₀, hc₀y, _, _⟩, _⟩
  rcases blueCurve_eq_rf_zero hUSO hi₁ hy₁ with ⟨c₁, ⟨hc₁, hc₁y, _, _⟩, _⟩
  rcases blueCurve_eq_rf_zero hUSO hi₁ hy₂ with ⟨c₂, ⟨hc₂, hc₂y, _, _⟩, _⟩
  rw [← hc₂y, hUSO.blueCurve_lt_iff_arc_left hi₁ hi₂ (ne_of_lt hi₁₂) hc₂]; by_contra hnot
  have hc₂_arc := (O.not_arc_iff_arc (adjInDim_zero_pair hp_ne c₂).gridAdj).mp hnot
  have hc₁_arc := (hUSO.blueCurve_lt_iff_arc_left hi₁ hi₂ (ne_of_lt hi₁₂) hc₁).mp
    (hc₁y.symm ▸ hcross)
  have hc₀_arc : O.arc ![p₂, c₀] ![p₁, c₀] := by
    have h0 : ¬blueCurve O S₀ i₂ 0 < blueCurve O S₀ i₁ 0 := by
      rw [hUSO.blueCurve_zero hi₁, hUSO.blueCurve_zero hi₂]; omega
    rw [← hc₀y, hUSO.blueCurve_lt_iff_arc_left hi₁ hi₂ (ne_of_lt hi₁₂) hc₀] at h0
    exact (O.not_arc_iff_arc (adjInDim_zero_pair hp_ne c₀).gridAdj).mp h0
  have hc₀₁ : c₀ ≠ c₁ := fun h ↦ by rw [h, hc₁y] at hc₀y; omega
  have hc₀₂ : c₀ ≠ c₂ := fun h ↦ by rw [h, hc₂y] at hc₀y; omega
  have hc₁₂ : c₁ ≠ c₂ := fun h ↦ by rw [h, hc₂y] at hc₁y; omega
  have hr₁_21 := (hUSO.arc_iff_rf_lt (mem_verts_pair hp₁ hc₂) (mem_verts_pair hp₁ hc₁)
    (adjInDim_one_pair p₁ hc₁₂.symm)).mpr (by rw [hc₁y, hc₂y]; exact hy₁₂)
  have hr₁_10 := (hUSO.arc_iff_rf_lt (mem_verts_pair hp₁ hc₁) (mem_verts_pair hp₁ hc₀)
    (adjInDim_one_pair p₁ hc₀₁.symm)).mpr (by rw [hc₀y, hc₁y]; exact hy₀)
  have hr₁_20 := hUSO.arc_trans_dim (k := 1) (mem_verts_pair hp₁ hc₂) (mem_verts_pair hp₁ hc₁)
    (mem_verts_pair hp₁ hc₀) (adjInDim_one_pair p₁ hc₁₂.symm) (adjInDim_one_pair p₁ hc₀₁.symm)
    hc₀₂.symm hr₁_21 hr₁_10
  have hr₂_21 := arc_row_of_arc_col_opp_rev hUSO hp₁ hp₂ hc₂ hc₁ hc₁₂.symm hc₂_arc hc₁_arc hr₁_21
  have hr₂_10 := arc_row_of_arc_col_opp hUSO hp₁ hp₂ hc₁ hc₀ hc₀₁.symm hc₁_arc hc₀_arc hr₁_10
  have hr₂_20 := hUSO.arc_trans_dim (k := 1) (mem_verts_pair hp₂ hc₂) (mem_verts_pair hp₂ hc₁)
    (mem_verts_pair hp₂ hc₀) (adjInDim_one_pair p₂ hc₁₂.symm) (adjInDim_one_pair p₂ hc₀₁.symm)
    hc₀₂.symm hr₂_21 hr₂_10
  let S₃ : Subgrid 2 := ⟨![{p₂, p₁}, {c₂, c₁, c₀}], fun k ↦ by fin_cases k <;> simp⟩
  have hS₃ : S₃ ≤ S₀ := fun k z hz ↦ by
    fin_cases k <;> dsimp [S₃] at hz <;> simp only [mem_insert, mem_singleton] at hz
    · rcases hz with rfl | rfl <;> assumption
    · rcases hz with rfl | rfl | rfl <;> assumption
  have hs : IsSourceIn O S₃ ![p₂, c₂] := ⟨mem_verts_pair (by simp [S₃]) (by simp [S₃]),
    fun w hw ⟨k, hk⟩ ↦ by
      rw [Subgrid.mem_verts, Fin.forall_fin_two] at hw
      dsimp [S₃] at hw; simp only [mem_insert, mem_singleton] at hw; fin_cases k
      · rw [vec2_eq_pair w, hw.1.resolve_left (Ne.symm hk.1), (hk.2 1 (by decide)).symm]
        exact hc₂_arc
      · rw [vec2_eq_pair w, (hk.2 0 (by decide)).symm]
        rcases hw.2.resolve_left (Ne.symm hk.1) with rfl | rfl; exacts [hr₂_21, hr₂_20]⟩
  have ht : IsSinkIn O S₃ ![p₁, c₀] := ⟨mem_verts_pair (by simp [S₃]) (by simp [S₃]),
    fun w hw ⟨k, hk⟩ ↦ by
      rw [Subgrid.mem_verts, Fin.forall_fin_two] at hw
      dsimp [S₃] at hw; simp only [mem_insert, mem_singleton] at hw; fin_cases k
      · rw [vec2_eq_pair w, hw.1.resolve_right (Ne.symm hk.1), (hk.2 1 (by decide)).symm]
        exact hc₀_arc
      · rw [vec2_eq_pair w, (hk.2 0 (by decide)).symm]
        rcases hw.2 with rfl | rfl | h0; exacts [hr₁_20, hr₁_10, False.elim (hk.1 h0.symm)]⟩
  exact O.arc_asymm hc₁_arc (arc_col_of_not_containsOrientation_doubleTwist hUSO hDT hS₃ hs ht
    hp_ne.symm (by simp [S₃]) hc₁₂)
/-- **Single-Crossing Property for Red Grid Curves** (Section 2.2, line 171). -/
theorem redCurve_single_crossing {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) {j₁ j₂ x₁ x₂ : ℕ}
    (hj₁₂ : j₁ < j₂) (hj₂ : j₂ < #(S₀.blocks 1)) (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < #(S₀.blocks 0))
    (hcross : redCurve O S₀ j₁ x₁ < redCurve O S₀ j₂ x₁) :
    redCurve O S₀ j₁ x₂ < redCurve O S₀ j₂ x₂ := by
  rw [redCurve_eq_blueCurve_swap, redCurve_eq_blueCurve_swap] at hcross ⊢
  exact blueCurve_single_crossing ((GridIso.swap O S₀).isAdmissibleUSO_iff.mp hAdm)
    (by omega) (by simp; omega) hx₁₂ hx₂ hcross

/-! ### 3. Strict partial orders `bluePrec` / `redPrec` and `LinearExtension` bridge -/
theorem IsAdmissibleUSO.bluePrec_iff_last {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) (i₁ i₂ : ℕ) : bluePrec O S₀ i₁ i₂ ↔
      i₁ < i₂ ∧ i₂ < #(S₀.blocks 0) ∧
        blueCurve O S₀ i₂ (#(S₀.blocks 1) - 1) < blueCurve O S₀ i₁ (#(S₀.blocks 1) - 1) := by
  have hpos := S₀.card_blocks_pos 1
  refine ⟨fun ⟨h12, h2, y, hy, hlt⟩ ↦ ⟨h12, h2, ?_⟩,
    fun ⟨h12, h2, hlt⟩ ↦ ⟨h12, h2, #(S₀.blocks 1) - 1, by omega, hlt⟩⟩
  rcases eq_or_lt_of_le (by omega : y ≤ #(S₀.blocks 1) - 1) with rfl | hylt
  exacts [hlt, blueCurve_single_crossing hAdm h12 h2 hylt (by omega) hlt]
theorem bluePrec_irrefl (O : GridOrientation 2) (S₀ : Subgrid 2) (i : ℕ) :
    ¬bluePrec O S₀ i i := fun h ↦ lt_irrefl i h.1
theorem bluePrec_trans {O : GridOrientation 2} {S₀ : Subgrid 2} (hAdm : IsAdmissibleUSO O S₀)
    {i₁ i₂ i₃ : ℕ} (h₁₂ : bluePrec O S₀ i₁ i₂) (h₂₃ : bluePrec O S₀ i₂ i₃) :
    bluePrec O S₀ i₁ i₃ := (hAdm.bluePrec_iff_last _ _).mpr <| by
  rw [hAdm.bluePrec_iff_last] at h₁₂ h₂₃; exact ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.1, h₂₃.2.2.trans h₁₂.2.2⟩
theorem redPrec_irrefl (O : GridOrientation 2) (S₀ : Subgrid 2) (j : ℕ) :
    ¬redPrec O S₀ j j := fun h ↦ lt_irrefl j h.1
theorem redPrec_trans {O : GridOrientation 2} {S₀ : Subgrid 2} (hAdm : IsAdmissibleUSO O S₀)
    {j₁ j₂ j₃ : ℕ} (h₁₂ : redPrec O S₀ j₁ j₂) (h₂₃ : redPrec O S₀ j₂ j₃) : redPrec O S₀ j₁ j₃ :=
  (redPrec_iff_bluePrec_swap h₂₃.2.1).mpr <| bluePrec_trans
    ((GridIso.swap O S₀).isAdmissibleUSO_iff.mp hAdm)
    ((redPrec_iff_bluePrec_swap h₂₃.2.1).mp h₂₃) ((redPrec_iff_bluePrec_swap h₁₂.2.1).mp h₁₂)
/-- Construct a `PartialOrder` from an irreflexive transitive strict relation. -/
@[instance_reducible] def partialOrderOfStrict {α : Type*} (lt : α → α → Prop)
    (hirr : ∀ a, ¬lt a a) (htr : ∀ {a b c}, lt a b → lt b c → lt a c) : PartialOrder α where
  le a b := a = b ∨ lt a b; lt := lt; le_refl _ := Or.inl rfl
  le_trans _ _ _ h₁ h₂ := h₁.elim (· ▸ h₂) fun h₁' ↦ h₂.elim (· ▸ Or.inr h₁')
    fun h₂' ↦ Or.inr (htr h₁' h₂')
  lt_iff_le_not_ge a _ := ⟨fun h ↦ ⟨Or.inr h, fun h' ↦ h'.elim (fun e ↦ hirr a (e ▸ h))
    fun hba ↦ hirr a (htr h hba)⟩, fun ⟨hle, hnge⟩ ↦ hle.resolve_left fun e ↦ hnge (Or.inl e.symm)⟩
  le_antisymm a _ h₁ h₂ := h₁.elim id fun h₁' ↦ h₂.elim (·.symm) fun h₂' ↦
    False.elim (hirr a (htr h₁' h₂'))
/-- The partial order $(\mathcal{B}, \preceq_{\mathcal{B}})$ on `Fin #(S₀.blocks 0)` (line 182). -/
@[instance_reducible] def BluePoset {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) : PartialOrder (Fin #(S₀.blocks 0)) :=
  partialOrderOfStrict (fun i₁ i₂ ↦ bluePrec O S₀ i₁.1 i₂.1)
    (fun i ↦ bluePrec_irrefl O S₀ i.1) (bluePrec_trans hAdm)
/-- The partial order $(\mathcal{R}, \preceq_{\mathcal{R}})$ on `Fin #(S₀.blocks 1)` (line 182). -/
@[instance_reducible] def RedPoset {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) : PartialOrder (Fin #(S₀.blocks 1)) :=
  partialOrderOfStrict (fun j₁ j₂ ↦ redPrec O S₀ j₁.1 j₂.1)
    (fun j ↦ redPrec_irrefl O S₀ j.1) (redPrec_trans hAdm)
private lemma isLinearExtensionOf_strict_iff {n : ℕ} {prec : ℕ → ℕ → Prop}
    (hirr : ∀ i, ¬prec i i) (htr : ∀ {a b c}, prec a b → prec b c → prec a c)
    (k : ℕ) (e : Fin n ≃ Fin n) : IsLinearExtensionOf prec (fun i ↦ (e.symm i).1 + k) ↔
      @Equiv.IsLinearExtension _ _ instLEFin (partialOrderOfStrict
        (fun i₁ i₂ : Fin n ↦ prec i₁.1 i₂.1) (fun i ↦ hirr i.1) htr).toLE e := by
  refine ⟨fun ⟨_, hlt⟩ a b hab ↦ hab.elim (fun e' ↦ (e.injective e').le) fun hp ↦ ?_,
    fun he ↦ ⟨fun i₁ i₂ h ↦ e.symm.injective (Fin.ext (by dsimp at h; omega)), fun i₁ i₂ hp ↦ ?_⟩⟩
  · have h := hlt (e a) (e b) hp; simp only [Equiv.symm_apply_apply] at h
    exact Fin.le_iff_val_le_val.mpr (by omega)
  · have hle : e.symm i₁ ≤ e.symm i₂ := he (Or.inr (by simpa using hp))
    have hne : e.symm i₁ ≠ e.symm i₂ := fun hEq ↦ hirr i₁.1 ((e.symm.injective hEq) ▸ hp)
    have hv : (e.symm i₁).1 < (e.symm i₂).1 := lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
    dsimp; omega
theorem isLinearExtensionOf_bluePrec_iff {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) (k : ℕ) (e : Fin #(S₀.blocks 0) ≃ Fin #(S₀.blocks 0)) :
    IsLinearExtensionOf (bluePrec O S₀) (fun i ↦ (e.symm i).1 + k) ↔
      @Equiv.IsLinearExtension _ _ instLEFin (BluePoset hAdm).toLE e :=
  isLinearExtensionOf_strict_iff (bluePrec_irrefl O S₀) (bluePrec_trans hAdm) k e
theorem isLinearExtensionOf_redPrec_iff {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) (k : ℕ) (e : Fin #(S₀.blocks 1) ≃ Fin #(S₀.blocks 1)) :
    IsLinearExtensionOf (redPrec O S₀) (fun j ↦ (e.symm j).1 + k) ↔
      @Equiv.IsLinearExtension _ _ instLEFin (RedPoset hAdm).toLE e :=
  isLinearExtensionOf_strict_iff (redPrec_irrefl O S₀) (redPrec_trans hAdm) k e
private lemma exists_linExt_Icc {n : ℕ} (hn : 1 ≤ n) {prec : ℕ → ℕ → Prop}
    (hirr : ∀ i, ¬prec i i) (htr : ∀ {a b c}, prec a b → prec b c → prec a c) (k : ℕ) :
    ∃ L : Fin n → ℕ,
      Set.BijOn L Set.univ (Icc k (k + n - 1) : Set ℕ) ∧ IsLinearExtensionOf prec L := by
  let _ : PartialOrder (Fin n) :=
    partialOrderOfStrict (fun a b : Fin n ↦ prec a.1 b.1) (fun i ↦ hirr i.1) htr
  rcases Equiv.exists_isLinearExtension (Fin n) with ⟨e₀, he₀⟩
  let e := (finCongr (Fintype.card_fin n)).symm.trans e₀
  refine ⟨fun i ↦ (e.symm i).1 + k, ⟨fun i _ ↦ mem_Icc.mpr ⟨by dsimp; omega, by
      have := (e.symm i).2; dsimp; omega⟩,
    fun i₁ _ i₂ _ h ↦ e.symm.injective (Fin.ext (by dsimp at h; omega)),
    fun y hy ↦ by
      rcases mem_Icc.mp hy with ⟨_, _⟩
      exact ⟨e ⟨y - k, by omega⟩, Set.mem_univ _, by simp; omega⟩⟩,
    (isLinearExtensionOf_strict_iff hirr htr k e).mpr fun _ _ h ↦ he₀ h⟩
theorem exists_isLinearExtensionOf_bluePrec {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) {r b : ℕ} (hb : #(S₀.blocks 0) = b) :
    ∃ L_B : Fin b → ℕ,
      Set.BijOn L_B Set.univ (blueBlock r b : Set ℕ) ∧ IsLinearExtensionOf (bluePrec O S₀) L_B := by
  rcases exists_linExt_Icc (hb ▸ S₀.card_blocks_pos 0) (bluePrec_irrefl O S₀)
    (bluePrec_trans hAdm) (r + 1) with ⟨L, hBij, hLin⟩
  exact ⟨L, by rwa [show Icc (r + 1) (r + 1 + b - 1) = blueBlock r b by
    change Icc _ _ = Icc _ _; congr 1; omega] at hBij, hLin⟩
theorem exists_isLinearExtensionOf_redPrec {O : GridOrientation 2} {S₀ : Subgrid 2}
    (hAdm : IsAdmissibleUSO O S₀) {r : ℕ} (hr : #(S₀.blocks 1) = r) :
    ∃ L_R : Fin r → ℕ,
      Set.BijOn L_R Set.univ (redBlock r : Set ℕ) ∧ IsLinearExtensionOf (redPrec O S₀) L_R := by
  rcases exists_linExt_Icc (hr ▸ S₀.card_blocks_pos 1) (redPrec_irrefl O S₀)
    (redPrec_trans hAdm) 1 with ⟨L, hBij, hLin⟩
  exact ⟨L, by rwa [show Icc 1 (1 + r - 1) = redBlock r by
    change Icc _ _ = Icc _ _; congr 1; omega] at hBij, hLin⟩


end Papers.arxiv_2604_04097
