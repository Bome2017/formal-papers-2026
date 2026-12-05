module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Bean,
   "A counting proof for the smallest critical set in a Latin square", arXiv:2610.18199 (v1),
   https://arxiv.org/abs/2610.18199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2610_18199.CornerSets

/-!
# Small-Order Partial Latin Square Examples

Concrete sub-threshold partial Latin square examples of orders `3` through `7` extracted from the
cyclic Latin square `Papers.arxiv_2610_18199.cyclicSquare n`:
- `Papers.arxiv_2610_18199.exampleP3` ($P_3$ of order `3` with `1 < 2` filled cell at
  `(0, 0) ↦ 0`), together with its exact `4`-element completion classification
  (`completionCount exampleP3 = 4`);
- `Papers.arxiv_2610_18199.exampleP4` ($P_4$ of order `4` with `3 < 4` filled cells on the first
  three main diagonal positions);
- `Papers.arxiv_2610_18199.exampleP5` ($P_5$ of order `5` with `5 < 6` balanced filled cells along
  the main diagonal);
- `Papers.arxiv_2610_18199.exampleP6` ($P_6$ of order `6` with `8 < 9` filled cells);
- `Papers.arxiv_2610_18199.exampleP7` ($P_7$ of order `7` with `11 < 12` balanced filled cells);
- `Papers.arxiv_2610_18199.exampleQ5` ($Q_5$ of order `5` with `5 < 6` filled cells concentrated in
  row `0`).

## Main declarations

- `Papers.arxiv_2610_18199.exampleP3`, `Papers.arxiv_2610_18199.exampleP3_def`,
  `Papers.arxiv_2610_18199.exampleP3_apply`,
  `Papers.arxiv_2610_18199.partialExtends_exampleP3_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_exampleP3`,
  `Papers.arxiv_2610_18199.filledCellCount_exampleP3`,
  `Papers.arxiv_2610_18199.completionCount_exampleP3`.
- `Papers.arxiv_2610_18199.exampleP4`, `Papers.arxiv_2610_18199.exampleP4_def`,
  `Papers.arxiv_2610_18199.exampleP4_apply`,
  `Papers.arxiv_2610_18199.partialExtends_exampleP4_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_exampleP4`,
  `Papers.arxiv_2610_18199.filledCellCount_exampleP4`.
- `Papers.arxiv_2610_18199.exampleP5`, `Papers.arxiv_2610_18199.exampleP5_def`,
  `Papers.arxiv_2610_18199.exampleP5_apply`,
  `Papers.arxiv_2610_18199.partialExtends_exampleP5_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_exampleP5`,
  `Papers.arxiv_2610_18199.filledCellCount_exampleP5`.
- `Papers.arxiv_2610_18199.exampleP6`, `Papers.arxiv_2610_18199.exampleP6_def`,
  `Papers.arxiv_2610_18199.exampleP6_apply`,
  `Papers.arxiv_2610_18199.partialExtends_exampleP6_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_exampleP6`,
  `Papers.arxiv_2610_18199.filledCellCount_exampleP6`.
- `Papers.arxiv_2610_18199.exampleP7`, `Papers.arxiv_2610_18199.exampleP7_def`,
  `Papers.arxiv_2610_18199.exampleP7_apply`,
  `Papers.arxiv_2610_18199.partialExtends_exampleP7_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_exampleP7`,
  `Papers.arxiv_2610_18199.filledCellCount_exampleP7`.
- `Papers.arxiv_2610_18199.exampleQ5`, `Papers.arxiv_2610_18199.exampleQ5_def`,
  `Papers.arxiv_2610_18199.exampleQ5_apply`,
  `Papers.arxiv_2610_18199.partialExtends_exampleQ5_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_exampleQ5`,
  `Papers.arxiv_2610_18199.filledCellCount_exampleQ5`.

## Source correspondence

`qu2.tex`:
- Section 2 (order-`3` single-cell example $P_3$ and its four completions):
  `Papers.arxiv_2610_18199.exampleP3`, `Papers.arxiv_2610_18199.exampleP3_def`,
  `Papers.arxiv_2610_18199.exampleP3_apply`,
  `Papers.arxiv_2610_18199.partialExtends_exampleP3_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_exampleP3`,
  `Papers.arxiv_2610_18199.filledCellCount_exampleP3`,
  `Papers.arxiv_2610_18199.completionCount_exampleP3`.
- Section 7 (balanced order-`5` diagonal example $P_5$):
  `Papers.arxiv_2610_18199.exampleP5`, `Papers.arxiv_2610_18199.exampleP5_def`,
  `Papers.arxiv_2610_18199.exampleP5_apply`,
  `Papers.arxiv_2610_18199.partialExtends_exampleP5_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_exampleP5`,
  `Papers.arxiv_2610_18199.filledCellCount_exampleP5`.
- Section 8 (sub-threshold examples $P_4$, $P_6$, $P_7$ of orders `4`, `6`, `7`):
  `Papers.arxiv_2610_18199.exampleP4`, `Papers.arxiv_2610_18199.exampleP4_def`,
  `Papers.arxiv_2610_18199.exampleP4_apply`,
  `Papers.arxiv_2610_18199.partialExtends_exampleP4_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_exampleP4`,
  `Papers.arxiv_2610_18199.filledCellCount_exampleP4`, `Papers.arxiv_2610_18199.exampleP6`,
  `Papers.arxiv_2610_18199.exampleP6_def`, `Papers.arxiv_2610_18199.exampleP6_apply`,
  `Papers.arxiv_2610_18199.partialExtends_exampleP6_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_exampleP6`,
  `Papers.arxiv_2610_18199.filledCellCount_exampleP6`, `Papers.arxiv_2610_18199.exampleP7`,
  `Papers.arxiv_2610_18199.exampleP7_def`, `Papers.arxiv_2610_18199.exampleP7_apply`,
  `Papers.arxiv_2610_18199.partialExtends_exampleP7_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_exampleP7`,
  `Papers.arxiv_2610_18199.filledCellCount_exampleP7`.
- Section 9 (row-concentrated order-`5` example $Q_5$):
  `Papers.arxiv_2610_18199.exampleQ5`, `Papers.arxiv_2610_18199.exampleQ5_def`,
  `Papers.arxiv_2610_18199.exampleQ5_apply`,
  `Papers.arxiv_2610_18199.partialExtends_exampleQ5_cyclicSquare`,
  `Papers.arxiv_2610_18199.isPartialLatinSquare_exampleQ5`,
  `Papers.arxiv_2610_18199.filledCellCount_exampleQ5`.
-/

@[expose] public section

namespace Papers.arxiv_2610_18199

open LatinSquare

private lemma partialExtends_cyclicSquare_of_ite {n : ℕ} (p : Fin n → Fin n → Prop)
    [DecidableRel p] :
    PartialExtends (fun r c ↦ if p r c then some (cyclicSquare n r c) else none)
      (cyclicSquare n) := by
  rw [partialExtends_iff]
  intro r c s h
  split_ifs at h
  exact Option.some.inj h

/-! ### Order-`3` example $P_3$ and its `4` completions -/

/-- The single-cell partial Latin square $P_3$ of order `3` with `(0, 0)` filled with `0`
(`cyclicSquare 3 0 0`) and all remaining cells empty. -/
def exampleP3 : Fin 3 → Fin 3 → Option (Fin 3) :=
  fun r c ↦ if r = 0 ∧ c = 0 then some (cyclicSquare 3 r c) else none

/-- Definitional unfolding of `exampleP3`. -/
lemma exampleP3_def :
    exampleP3 = fun r c ↦ if r = 0 ∧ c = 0 then some (cyclicSquare 3 r c) else none := rfl

/-- Evaluating `exampleP3` at `(r, c)`. -/
@[simp, grind =]
lemma exampleP3_apply (r c : Fin 3) :
    exampleP3 r c = if r = 0 ∧ c = 0 then some (cyclicSquare 3 r c) else none := rfl

/-- The cyclic Latin square `cyclicSquare 3` extends `exampleP3`. -/
theorem partialExtends_exampleP3_cyclicSquare : PartialExtends exampleP3 (cyclicSquare 3) :=
  partialExtends_cyclicSquare_of_ite _

/-- `exampleP3` is a partial Latin square of order `3`. -/
theorem isPartialLatinSquare_exampleP3 : IsPartialLatinSquare exampleP3 :=
  (cyclicSquare 3).isPartialLatinSquare_of_partialExtends partialExtends_exampleP3_cyclicSquare

/-- `exampleP3` has exactly `1` filled cell. -/
theorem filledCellCount_exampleP3 : filledCellCount exampleP3 = 1 := by decide

private def fin3SwapOneTwo (b : Bool) : Equiv.Perm (Fin 3) :=
  if b then Equiv.swap 1 2 else Equiv.refl (Fin 3)

private lemma fin3SwapOneTwo_symm_zero (b : Bool) : (fin3SwapOneTwo b).symm 0 = 0 := by
  cases b <;> decide

private lemma fin3SwapOneTwo_symm_symm (b : Bool) (x : Fin 3) :
    (fin3SwapOneTwo b).symm ((fin3SwapOneTwo b).symm x) = x := by
  revert b x
  decide

private def mkExampleP3Completion (q : Bool × Bool) : LatinSquare (Fin 3) :=
  (cyclicSquare 3).isotopicMap (fin3SwapOneTwo q.1) (fin3SwapOneTwo q.2) (Equiv.refl (Fin 3))

private lemma partialExtends_mkExampleP3Completion (q : Bool × Bool) :
    PartialExtends exampleP3 (mkExampleP3Completion q) := by
  rw [partialExtends_iff]
  intro r c s h
  rw [exampleP3_apply] at h
  split_ifs at h with hrc
  rcases hrc with ⟨rfl, rfl⟩
  rw [← Option.some.inj h]
  simp [mkExampleP3Completion, fin3SwapOneTwo_symm_zero]

private lemma fin3_eq_of_ne_pair {x s a b : Fin 3} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hsa : s ≠ a) (hsb : s ≠ b) : x = s := by
  revert x s a b hab hxa hxb hsa hsb
  decide

private lemma fin3_force_row (M : LatinSquare (Fin 3)) {r c c₁ c₂ a b s : Fin 3}
    (h1 : M r c₁ = a) (h2 : M r c₂ = b) (hc₁ : c ≠ c₁) (hc₂ : c ≠ c₂)
    (hab : a ≠ b) (hsa : s ≠ a) (hsb : s ≠ b) : M r c = s :=
  fin3_eq_of_ne_pair hab (fun h ↦ hc₁ (M.row_injective r (h.trans h1.symm)))
    (fun h ↦ hc₂ (M.row_injective r (h.trans h2.symm))) hsa hsb

private lemma fin3_force_col (M : LatinSquare (Fin 3)) {r r₁ r₂ c a b s : Fin 3}
    (h1 : M r₁ c = a) (h2 : M r₂ c = b) (hr₁ : r ≠ r₁) (hr₂ : r ≠ r₂)
    (hab : a ≠ b) (hsa : s ≠ a) (hsb : s ≠ b) : M r c = s :=
  fin3_eq_of_ne_pair hab (fun h ↦ hr₁ (M.col_injective c (h.trans h1.symm)))
    (fun h ↦ hr₂ (M.col_injective c (h.trans h2.symm))) hsa hsb

private lemma fin3_force_row_col (M : LatinSquare (Fin 3)) {r c c' r' a b s : Fin 3}
    (h1 : M r c' = a) (h2 : M r' c = b) (hc : c ≠ c') (hr : r ≠ r')
    (hab : a ≠ b) (hsa : s ≠ a) (hsb : s ≠ b) : M r c = s :=
  fin3_eq_of_ne_pair hab (fun h ↦ hc (M.row_injective r (h.trans h1.symm)))
    (fun h ↦ hr (M.col_injective c (h.trans h2.symm))) hsa hsb

private lemma eq_cyclicSquare_three_of_reduced {M : LatinSquare (Fin 3)}
    (h00 : M 0 0 = 0) (h01 : M 0 1 = 1) (h10 : M 1 0 = 1) : M = cyclicSquare 3 := by
  have h02 : M 0 2 = 2 :=
    fin3_force_row M h00 h01 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h20 : M 2 0 = 2 :=
    fin3_force_col M h00 h10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 : M 1 2 = 0 :=
    fin3_force_row_col M h10 h02 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 : M 1 1 = 2 :=
    fin3_force_row M h10 h12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h21 : M 2 1 = 0 :=
    fin3_force_col M h01 h11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h22 : M 2 2 = 1 :=
    fin3_force_row M h20 h21 (by decide) (by decide) (by decide) (by decide) (by decide)
  ext ⟨i, hi⟩ ⟨j, hj⟩
  match i, j with
  | 0, 0 => exact congrArg Fin.val h00
  | 0, 1 => exact congrArg Fin.val h01
  | 0, 2 => exact congrArg Fin.val h02
  | 1, 0 => exact congrArg Fin.val h10
  | 1, 1 => exact congrArg Fin.val h11
  | 1, 2 => simp [h12]
  | 2, 0 => exact congrArg Fin.val h20
  | 2, 1 => simp [h21]
  | 2, 2 => simp [h22]
  | _ + 3, _ | _, _ + 3 => omega

private lemma fin3_one_or_two_of_ne_zero {x : Fin 3} (hx : x ≠ 0) : x = 1 ∨ x = 2 := by
  revert x hx
  decide

private def exampleP3CompletionEquiv :
    (Bool × Bool) ≃ {L : LatinSquare (Fin 3) // PartialExtends exampleP3 L} where
  toFun q := ⟨mkExampleP3Completion q, partialExtends_mkExampleP3Completion q⟩
  invFun x := (decide (x.1 1 0 = 2), decide (x.1 0 1 = 2))
  left_inv q := by
    revert q
    decide
  right_inv x := by
    rcases x with ⟨L, hExt⟩
    apply Subtype.ext
    have h00 : L 0 0 = 0 := partialExtends_iff.mp hExt 0 0 0 rfl
    set bR := decide (L 1 0 = 2)
    set bC := decide (L 0 1 = 2)
    let L₀ := L.isotopicMap (fin3SwapOneTwo bR) (fin3SwapOneTwo bC) (Equiv.refl (Fin 3))
    have hL₀_00 : L₀ 0 0 = 0 := by
      simp [L₀, fin3SwapOneTwo_symm_zero, h00]
    have hL₀_01 : L₀ 0 1 = 1 := by
      have hne0 : L 0 1 ≠ 0 := fun h ↦
        (by decide : (1 : Fin 3) ≠ 0) (L.row_injective 0 (h.trans h00.symm))
      rcases fin3_one_or_two_of_ne_zero hne0 with h1 | h2
      · have hbC : bC = false := by simp [bC, h1]
        have hsw : (fin3SwapOneTwo false).symm 1 = 1 := rfl
        simp [L₀, hbC, fin3SwapOneTwo_symm_zero, hsw, h1]
      · have hbC : bC = true := by simp [bC, h2]
        have h02 : L 0 2 = 1 :=
          fin3_force_row L h00 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
        have hsw : (fin3SwapOneTwo true).symm 1 = 2 := by decide
        simp [L₀, hbC, fin3SwapOneTwo_symm_zero, hsw, h02]
    have hL₀_10 : L₀ 1 0 = 1 := by
      have hne0 : L 1 0 ≠ 0 := fun h ↦
        (by decide : (1 : Fin 3) ≠ 0) (L.col_injective 0 (h.trans h00.symm))
      rcases fin3_one_or_two_of_ne_zero hne0 with h1 | h2
      · have hbR : bR = false := by simp [bR, h1]
        have hsw : (fin3SwapOneTwo false).symm 1 = 1 := rfl
        simp [L₀, hbR, fin3SwapOneTwo_symm_zero, hsw, h1]
      · have hbR : bR = true := by simp [bR, h2]
        have h20 : L 2 0 = 1 :=
          fin3_force_col L h00 h2 (by decide) (by decide) (by decide) (by decide) (by decide)
        have hsw : (fin3SwapOneTwo true).symm 1 = 2 := by decide
        simp [L₀, hbR, fin3SwapOneTwo_symm_zero, hsw, h20]
    have hL₀_eq : L₀ = cyclicSquare 3 := eq_cyclicSquare_three_of_reduced hL₀_00 hL₀_01 hL₀_10
    ext r c
    have hval : mkExampleP3Completion (bR, bC) r c =
        L₀ ((fin3SwapOneTwo bR).symm r) ((fin3SwapOneTwo bC).symm c) := by
      simp [mkExampleP3Completion, hL₀_eq]
    rw [hval]
    simp [L₀, fin3SwapOneTwo_symm_symm]

/-- `exampleP3` has exactly `4` completions as a Latin square of order `3`. -/
theorem completionCount_exampleP3 : completionCount exampleP3 = 4 := by
  rw [completionCount_def, ← Nat.card_congr exampleP3CompletionEquiv, Nat.card_eq_fintype_card]
  decide

/-! ### Order-`4` example $P_4$ -/

/-- The sub-threshold partial Latin square $P_4$ of order `4` keeping the three diagonal entries
`(0, 0) ↦ 0`, `(1, 1) ↦ 2`, and `(2, 2) ↦ 0` of `cyclicSquare 4`. -/
def exampleP4 : Fin 4 → Fin 4 → Option (Fin 4) :=
  fun r c ↦ if r = c ∧ r.val < 3 then some (cyclicSquare 4 r c) else none

/-- Definitional unfolding of `exampleP4`. -/
lemma exampleP4_def :
    exampleP4 = fun r c ↦ if r = c ∧ r.val < 3 then some (cyclicSquare 4 r c) else none := rfl

/-- Evaluating `exampleP4` at `(r, c)`. -/
@[simp, grind =]
lemma exampleP4_apply (r c : Fin 4) :
    exampleP4 r c = if r = c ∧ r.val < 3 then some (cyclicSquare 4 r c) else none := rfl

/-- The cyclic Latin square `cyclicSquare 4` extends `exampleP4`. -/
theorem partialExtends_exampleP4_cyclicSquare : PartialExtends exampleP4 (cyclicSquare 4) :=
  partialExtends_cyclicSquare_of_ite _

/-- `exampleP4` is a partial Latin square of order `4`. -/
theorem isPartialLatinSquare_exampleP4 : IsPartialLatinSquare exampleP4 :=
  (cyclicSquare 4).isPartialLatinSquare_of_partialExtends partialExtends_exampleP4_cyclicSquare

/-- `exampleP4` has `3` filled cells (`< 4^2 / 4 = 4`). -/
theorem filledCellCount_exampleP4 : filledCellCount exampleP4 = 3 := by decide

/-! ### Balanced order-`5` example $P_5$ -/

/-- The balanced sub-threshold partial Latin square $P_5$ of order `5` keeping the five main
diagonal entries `(0, 0) ↦ 0`, `(1, 1) ↦ 2`, `(2, 2) ↦ 4`, `(3, 3) ↦ 1`, and `(4, 4) ↦ 3` of
`cyclicSquare 5`. -/
def exampleP5 : Fin 5 → Fin 5 → Option (Fin 5) :=
  fun r c ↦ if r = c then some (cyclicSquare 5 r c) else none

/-- Definitional unfolding of `exampleP5`. -/
lemma exampleP5_def :
    exampleP5 = fun r c ↦ if r = c then some (cyclicSquare 5 r c) else none := rfl

/-- Evaluating `exampleP5` at `(r, c)`. -/
@[simp, grind =]
lemma exampleP5_apply (r c : Fin 5) :
    exampleP5 r c = if r = c then some (cyclicSquare 5 r c) else none := rfl

/-- The cyclic Latin square `cyclicSquare 5` extends `exampleP5`. -/
theorem partialExtends_exampleP5_cyclicSquare : PartialExtends exampleP5 (cyclicSquare 5) :=
  partialExtends_cyclicSquare_of_ite _

/-- `exampleP5` is a partial Latin square of order `5`. -/
theorem isPartialLatinSquare_exampleP5 : IsPartialLatinSquare exampleP5 :=
  (cyclicSquare 5).isPartialLatinSquare_of_partialExtends partialExtends_exampleP5_cyclicSquare

/-- `exampleP5` has `5` filled cells (`< 5^2 / 4 = 6`). -/
theorem filledCellCount_exampleP5 : filledCellCount exampleP5 = 5 := by decide

/-! ### Order-`6` example $P_6$ -/

/-- The sub-threshold partial Latin square $P_6$ of order `6` keeping the six main diagonal entries
together with `(0, 3) ↦ 3` and `(1, 4) ↦ 5` of `cyclicSquare 6`. -/
def exampleP6 : Fin 6 → Fin 6 → Option (Fin 6) :=
  fun r c ↦ if r = c ∨ (r.val < 2 ∧ c.val = r.val + 3) then some (cyclicSquare 6 r c) else none

/-- Definitional unfolding of `exampleP6`. -/
lemma exampleP6_def :
    exampleP6 = fun r c ↦
      if r = c ∨ (r.val < 2 ∧ c.val = r.val + 3) then some (cyclicSquare 6 r c) else none := rfl

/-- Evaluating `exampleP6` at `(r, c)`. -/
@[simp, grind =]
lemma exampleP6_apply (r c : Fin 6) :
    exampleP6 r c =
      if r = c ∨ (r.val < 2 ∧ c.val = r.val + 3) then some (cyclicSquare 6 r c) else none := rfl

/-- The cyclic Latin square `cyclicSquare 6` extends `exampleP6`. -/
theorem partialExtends_exampleP6_cyclicSquare : PartialExtends exampleP6 (cyclicSquare 6) :=
  partialExtends_cyclicSquare_of_ite _

/-- `exampleP6` is a partial Latin square of order `6`. -/
theorem isPartialLatinSquare_exampleP6 : IsPartialLatinSquare exampleP6 :=
  (cyclicSquare 6).isPartialLatinSquare_of_partialExtends partialExtends_exampleP6_cyclicSquare

/-- `exampleP6` has `8` filled cells (`< 6^2 / 4 = 9`). -/
theorem filledCellCount_exampleP6 : filledCellCount exampleP6 = 8 := by decide

/-! ### Order-`7` example $P_7$ -/

/-- The sub-threshold partial Latin square $P_7$ of order `7` keeping the seven main diagonal
entries together with `(0, 3) ↦ 3`, `(1, 4) ↦ 5`, `(2, 5) ↦ 0`, and `(3, 6) ↦ 2` of
`cyclicSquare 7`. -/
def exampleP7 : Fin 7 → Fin 7 → Option (Fin 7) :=
  fun r c ↦ if r = c ∨ c.val = r.val + 3 then some (cyclicSquare 7 r c) else none

/-- Definitional unfolding of `exampleP7`. -/
lemma exampleP7_def :
    exampleP7 =
      fun r c ↦ if r = c ∨ c.val = r.val + 3 then some (cyclicSquare 7 r c) else none := rfl

/-- Evaluating `exampleP7` at `(r, c)`. -/
@[simp, grind =]
lemma exampleP7_apply (r c : Fin 7) :
    exampleP7 r c =
      if r = c ∨ c.val = r.val + 3 then some (cyclicSquare 7 r c) else none := rfl

/-- The cyclic Latin square `cyclicSquare 7` extends `exampleP7`. -/
theorem partialExtends_exampleP7_cyclicSquare : PartialExtends exampleP7 (cyclicSquare 7) :=
  partialExtends_cyclicSquare_of_ite _

/-- `exampleP7` is a partial Latin square of order `7`. -/
theorem isPartialLatinSquare_exampleP7 : IsPartialLatinSquare exampleP7 :=
  (cyclicSquare 7).isPartialLatinSquare_of_partialExtends partialExtends_exampleP7_cyclicSquare

/-- `exampleP7` has `11` filled cells (`< 7^2 / 4 = 12`). -/
theorem filledCellCount_exampleP7 : filledCellCount exampleP7 = 11 := by decide

/-! ### Row-concentrated order-`5` example $Q_5$ -/

/-- The row-concentrated sub-threshold partial Latin square $Q_5$ of order `5` keeping the entire
top row `(0, c) ↦ c` of `cyclicSquare 5` and leaving rows `1` through `4` empty. -/
def exampleQ5 : Fin 5 → Fin 5 → Option (Fin 5) :=
  fun r c ↦ if r = 0 then some (cyclicSquare 5 r c) else none

/-- Definitional unfolding of `exampleQ5`. -/
lemma exampleQ5_def :
    exampleQ5 = fun r c ↦ if r = 0 then some (cyclicSquare 5 r c) else none := rfl

/-- Evaluating `exampleQ5` at `(r, c)`. -/
@[simp, grind =]
lemma exampleQ5_apply (r c : Fin 5) :
    exampleQ5 r c = if r = 0 then some (cyclicSquare 5 r c) else none := rfl

/-- The cyclic Latin square `cyclicSquare 5` extends `exampleQ5`. -/
theorem partialExtends_exampleQ5_cyclicSquare : PartialExtends exampleQ5 (cyclicSquare 5) :=
  partialExtends_cyclicSquare_of_ite _

/-- `exampleQ5` is a partial Latin square of order `5`. -/
theorem isPartialLatinSquare_exampleQ5 : IsPartialLatinSquare exampleQ5 :=
  (cyclicSquare 5).isPartialLatinSquare_of_partialExtends partialExtends_exampleQ5_cyclicSquare

/-- `exampleQ5` has `5` filled cells (`< 5^2 / 4 = 6`). -/
theorem filledCellCount_exampleQ5 : filledCellCount exampleQ5 = 5 := by decide

end Papers.arxiv_2610_18199
