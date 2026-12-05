module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 3-torus: a return-map and odometer view", arXiv:2603.24708,
   https://arxiv.org/abs/2603.24708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24708.ReturnTools
public import Papers.arxiv_2603_24708.RouteEMaps

/-!
# Route E Color-2 Return Map, First-Return Data, Splice Blocks, and Single-Cycle Theorem

Formalizes the uniform Color-2 return-map analysis for even `m ≥ 6`, the two-block splice normal
form of its induced lane map, and the `m = 6` worked example from SangHyun Park's paper
*"Hamilton decompositions of the directed 3-torus: a return-map and odometer view"*
(`arXiv:2603.24708`), under standard Lean axioms:

- **Lemma `\label{lem:R2-main-xy}`**: `routeER2XYCoord`, `routeER2XY`, `routeER2XY_conj`,
  `routeER2XY_eq_conj`, and branch lemmas `routeER2XY_apply_{A,B,C,D,E,G}`.
- **Proposition `\label{prop:R2-main-data}`**: `routeET2`, `routeERho2`, `routeER2XY_firstReturn`.
- **Proposition `\label{prop:routeE-splice}` (Color 2) & Corollary `\label{cor:R2-main}`**:
  `cycle2`, `spliceBlocks2`, `routeET2_directedCycle`, `routeET2_isSingleCycle`, `sum_routeERho2`,
  `routeER2XY_isSingleCycle`, `routeER2Formula_isSingleCycle`.
- **Example `\label{ex:m6-color2}`**: `routeE_m6_color2_orbit_zero`, `routeE_m6_color2_orbit_one`,
  `routeE_m6_color2_lane_cycle`, `routeE_m6_color2_example`.

## Main declarations

- `Papers.arxiv_2603_24708.routeER2XYCoord`, `routeER2XY`, `routeER2XY_conj`
- `Papers.arxiv_2603_24708.routeET2`, `routeERho2`, `routeER2XY_firstReturn`, `sum_routeERho2`
- `Papers.arxiv_2603_24708.cycle2`, `spliceBlocks2`, `routeET2_isSingleCycle`,
  `routeER2Formula_isSingleCycle`, `routeE_m6_color2_example`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Lemma `\label{lem:R2-main-xy}`: `routeER2XYCoord`, `routeER2XY`, `routeER2XY_conj`.
  - Proposition `\label{prop:R2-main-data}`: `routeET2`, `routeERho2`, `routeER2XY_firstReturn`.
  - Proposition `\label{prop:routeE-splice}` (Color 2) & Corollary `\label{cor:R2-main}`:
    `spliceBlocks2`, `routeET2_isSingleCycle`, `routeER2Formula_isSingleCycle`.
  - Example `\label{ex:m6-color2}`: `routeE_m6_color2_example`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2603_24708

/-! ### 1. Working Coordinates `(x, y) = (i, i + k)` and `routeER2XY` -/

section XYMap

private lemma ite_true_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun hc ↦ absurd h hc
private lemma ite_false_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun hc ↦ absurd hc h
private lemma map_ite_congr {α β : Type*} (f : α → β) {p q : Prop} [Decidable p] [Decidable q]
    {a₁ b₁ : α} {a₂ b₂ : β} (hpq : p ↔ q) (ha : f a₁ = a₂) (hb : f b₁ = b₂) :
    f (if p then a₁ else b₁) = if q then a₂ else b₂ := by
  by_cases hq : q
  · rw [ite_true_eq (hpq.mpr hq), ite_true_eq hq, ha]
  · rw [ite_false_eq (fun hp ↦ hq (hpq.mp hp)), ite_false_eq hq, hb]

/-- Linear coordinate equivalence `(i, k) ↦ (i, i + k)` on `ZMod m × ZMod m` used to analyze
the Color-2 Route E return map, with inverse `(x, y) ↦ (x, y - x)`. -/
def routeER2XYCoord (m : ℕ) : (ZMod m × ZMod m) ≃ (ZMod m × ZMod m) where
  toFun z := (z.1, z.1 + z.2)
  invFun w := (w.1, w.2 - w.1)
  left_inv z := by ext <;> ring
  right_inv w := by ext <;> ring
/-- Forward evaluation of `routeER2XYCoord`. -/
@[simp, grind =] theorem routeER2XYCoord_apply (m : ℕ) (z : ZMod m × ZMod m) :
    routeER2XYCoord m z = (z.1, z.1 + z.2) := by rfl
/-- Inverse evaluation of `routeER2XYCoord`. -/
@[simp, grind =] theorem routeER2XYCoord_symm_apply (m : ℕ) (w : ZMod m × ZMod m) :
    (routeER2XYCoord m).symm w = (w.1, w.2 - w.1) := by rfl

/-- Closed-form Route E Color-2 return map in working coordinates `(x, y) = (i, i + k)`. -/
def routeER2XY (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  if z = (2, 2) then (z.1 + 1, z.2 - 2)
  else if z.2 = 1 ∧ z ≠ (1, 1) ∧ z ≠ (-1, 1) then (z.1 + 2, z.2 - 1)
  else if (z.2 = -1 ∧ z.1 ≠ -1) ∨ z = (-1, -2) then (z.1, z.2 - 1)
  else if (z.2 = z.1 ∧ z.1 ≠ 0 ∧ z.1 ≠ 2 ∧ z.1 ≠ -1) ∨ z = (-1, 0) then (z.1, z.2 - 2)
  else if (z.1 = -1 ∧ z.2 ≠ 0 ∧ z.2 ≠ -2) ∨ z = (0, 0) then (z.1 + 1, z.2)
  else (z.1 + 1, z.2 - 1)
/-- Definitional unfolding of `routeER2XY`. -/
lemma routeER2XY_def (m : ℕ) (z : ZMod m × ZMod m) :
    routeER2XY m z = if z = (2, 2) then (z.1 + 1, z.2 - 2)
      else if z.2 = 1 ∧ z ≠ (1, 1) ∧ z ≠ (-1, 1) then (z.1 + 2, z.2 - 1)
      else if (z.2 = -1 ∧ z.1 ≠ -1) ∨ z = (-1, -2) then (z.1, z.2 - 1)
      else if (z.2 = z.1 ∧ z.1 ≠ 0 ∧ z.1 ≠ 2 ∧ z.1 ≠ -1) ∨ z = (-1, 0) then (z.1, z.2 - 2)
      else if (z.1 = -1 ∧ z.2 ≠ 0 ∧ z.2 ≠ -2) ∨ z = (0, 0) then (z.1 + 1, z.2)
      else (z.1 + 1, z.2 - 1) := by rfl

private lemma symm_xy_eq_iff {m : ℕ} (z : ZMod m × ZMod m) (a b c : ZMod m) (hab : a + b = c) :
    (z.1, z.2 - z.1) = (a, b) ↔ z = (a, c) := by
  subst hab; exact (routeER2XYCoord m).symm_apply_eq

/-- Conjugating `routeER2Formula m` by `routeER2XYCoord m` yields `routeER2XY m`. -/
theorem routeER2XY_conj (m : ℕ) (z : ZMod m × ZMod m) :
    routeER2XYCoord m (routeER2Formula m ((routeER2XYCoord m).symm z)) = routeER2XY m z := by
  have hc1 := symm_xy_eq_iff z 2 0 2 (by ring)
  have hc2 : (z.1 + (z.2 - z.1) = 1 ∧ (z.1, z.2 - z.1) ≠ (1, 0) ∧
      (z.1, z.2 - z.1) ≠ (-1, 2)) ↔ (z.2 = 1 ∧ z ≠ (1, 1) ∧ z ≠ (-1, 1)) := by
    rw [add_sub_cancel, ne_eq, symm_xy_eq_iff z 1 0 1 (by ring),
      ne_eq, symm_xy_eq_iff z (-1) 2 1 (by ring)]
  have hc3 : ((z.1 + (z.2 - z.1) = -1 ∧ z.1 ≠ -1) ∨ (z.1, z.2 - z.1) = (-1, -1)) ↔
      ((z.2 = -1 ∧ z.1 ≠ -1) ∨ z = (-1, -2)) := by
    rw [add_sub_cancel, symm_xy_eq_iff z (-1) (-1) (-2) (by ring)]
  have hc4 : ((z.2 - z.1 = 0 ∧ z.1 ≠ 0 ∧ z.1 ≠ 2 ∧ z.1 ≠ -1) ∨ (z.1, z.2 - z.1) = (-1, 1)) ↔
      ((z.2 = z.1 ∧ z.1 ≠ 0 ∧ z.1 ≠ 2 ∧ z.1 ≠ -1) ∨ z = (-1, 0)) := by
    rw [sub_eq_zero, symm_xy_eq_iff z (-1) 1 0 (by ring)]
  have hc5 : ((z.1 = -1 ∧ z.2 - z.1 ≠ 1 ∧ z.2 - z.1 ≠ -1) ∨ (z.1, z.2 - z.1) = (0, 0)) ↔
      ((z.1 = -1 ∧ z.2 ≠ 0 ∧ z.2 ≠ -2) ∨ z = (0, 0)) := by
    have pleft : (z.1 = -1 ∧ z.2 - z.1 ≠ 1 ∧ z.2 - z.1 ≠ -1) ↔
        (z.1 = -1 ∧ z.2 ≠ 0 ∧ z.2 ≠ -2) := by
      refine and_congr_right fun hx ↦ ?_
      rw [hx, ne_eq, sub_eq_iff_eq_add, ne_eq, sub_eq_iff_eq_add]
      rw [show (1 : ZMod m) + -1 = 0 by ring, show (-1 : ZMod m) + -1 = -2 by ring]
    rw [pleft, symm_xy_eq_iff z 0 0 0 (by ring)]
  rw [routeER2XYCoord_symm_apply, routeER2Formula_def, routeER2XY_def]; dsimp only
  refine map_ite_congr (routeER2XYCoord m) hc1 (by rw [routeER2XYCoord_apply]; ext <;> ring) ?_
  refine map_ite_congr (routeER2XYCoord m) hc2 (by rw [routeER2XYCoord_apply]; ext <;> ring) ?_
  refine map_ite_congr (routeER2XYCoord m) hc3 (by rw [routeER2XYCoord_apply]; ext <;> ring) ?_
  refine map_ite_congr (routeER2XYCoord m) hc4 (by rw [routeER2XYCoord_apply]; ext <;> ring) ?_
  refine map_ite_congr (routeER2XYCoord m) hc5 (by rw [routeER2XYCoord_apply]; ext <;> ring) ?_
  rw [routeER2XYCoord_apply]; ext <;> ring

/-- Functional equality form of `routeER2XY_conj`. -/
theorem routeER2XY_eq_conj (m : ℕ) :
    routeER2XY m = routeER2XYCoord m ∘ routeER2Formula m ∘ (routeER2XYCoord m).symm :=
  funext fun z ↦ (routeER2XY_conj m z).symm
/-- Defect move `A` of `routeER2XY` at `(2, 2)`. -/
@[simp] theorem routeER2XY_apply_A (m : ℕ) : routeER2XY m (2, 2) = (3, 0) := by
  rw [routeER2XY_def, ite_true_eq rfl]; ext <;> ring
/-- Defect move `B` of `routeER2XY` on `y = 1` away from `{(1, 1), (-1, 1)}` for `6 ≤ m`. -/
theorem routeER2XY_apply_B {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (hy : z.2 = 1) (h1 : z ≠ (1, 1)) (h2 : z ≠ (-1, 1)) :
    routeER2XY m z = (z.1 + 2, z.2 - 1) := by
  rw [← routeER2XY_conj, routeER2Formula_apply_sum_one hm]
  · rw [routeER2XYCoord_symm_apply, routeER2XYCoord_apply]; ext <;> ring
  · rw [routeER2XYCoord_symm_apply]; dsimp only; rw [← hy]; ring
  · intro h; rw [routeER2XYCoord_symm_apply, symm_xy_eq_iff z 1 0 1 (by ring)] at h; exact h1 h
  · intro h; rw [routeER2XYCoord_symm_apply, symm_xy_eq_iff z (-1) 2 1 (by ring)] at h; exact h2 h
/-- Defect move `C` of `routeER2XY` on `(y = -1 ∧ x ≠ -1) ∨ z = (-1, -2)` for `6 ≤ m`. -/
theorem routeER2XY_apply_C {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.2 = -1 ∧ z.1 ≠ -1) ∨ z = (-1, -2)) : routeER2XY m z = (z.1, z.2 - 1) := by
  rw [← routeER2XY_conj, routeER2Formula_apply_branch3 hm]
  · rw [routeER2XYCoord_symm_apply, routeER2XYCoord_apply]; ext <;> ring
  · rw [routeER2XYCoord_symm_apply]; dsimp only; rcases h with ⟨hy, hx⟩ | rfl
    exacts [.inl ⟨by rw [← hy]; ring, hx⟩, .inr (by ext <;> ring)]
/-- Defect move `D` of `routeER2XY` on `(y = x ∧ x ∉ {0, 2, -1}) ∨ z = (-1, 0)` for `6 ≤ m`. -/
theorem routeER2XY_apply_D {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.2 = z.1 ∧ z.1 ≠ 0 ∧ z.1 ≠ 2 ∧ z.1 ≠ -1) ∨ z = (-1, 0)) :
    routeER2XY m z = (z.1, z.2 - 2) := by
  rw [← routeER2XY_conj, routeER2Formula_apply_branch4 hm]
  · rw [routeER2XYCoord_symm_apply, routeER2XYCoord_apply]; ext <;> ring
  · rw [routeER2XYCoord_symm_apply]; dsimp only; rcases h with ⟨hyx, h0, h2, hn1⟩ | rfl
    exacts [.inl ⟨sub_eq_zero.mpr hyx, h0, h2, hn1⟩, .inr (by ext <;> ring)]
/-- Defect move `E` of `routeER2XY` on `(x = -1 ∧ y ∉ {0, -2}) ∨ z = (0, 0)` for `6 ≤ m`. -/
theorem routeER2XY_apply_E {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.1 = -1 ∧ z.2 ≠ 0 ∧ z.2 ≠ -2) ∨ z = (0, 0)) : routeER2XY m z = (z.1 + 1, z.2) := by
  rw [← routeER2XY_conj, routeER2Formula_apply_branch5 hm]
  · rw [routeER2XYCoord_symm_apply, routeER2XYCoord_apply]; ext <;> ring
  · rw [routeER2XYCoord_symm_apply]; dsimp only; rcases h with ⟨hx, hy0, hyn2⟩ | rfl
    · refine .inl ⟨hx, fun h1 ↦ hy0 ?_, fun hn1 ↦ hyn2 ?_⟩
      · rw [hx, sub_eq_iff_eq_add] at h1; rw [h1]; ring
      · rw [hx, sub_eq_iff_eq_add] at hn1; rw [hn1]; ring
    · exact .inr (by ext <;> ring)
/-- Point `(0, 0)` in defect move `E` of `routeER2XY` for `6 ≤ m`. -/
@[simp] theorem routeER2XY_apply_zero_zero {m : ℕ} (hm : 6 ≤ m) :
    routeER2XY m (0, 0) = (1, 0) := by
  rw [routeER2XY_apply_E hm (.inr rfl)]; ext <;> ring
/-- Generic bulk move `G` of `routeER2XY`. -/
theorem routeER2XY_apply_G {m : ℕ} {z : ZMod m × ZMod m}
    (hA : z ≠ (2, 2)) (hB : ¬(z.2 = 1 ∧ z ≠ (1, 1) ∧ z ≠ (-1, 1)))
    (hC : ¬((z.2 = -1 ∧ z.1 ≠ -1) ∨ z = (-1, -2)))
    (hD : ¬((z.2 = z.1 ∧ z.1 ≠ 0 ∧ z.1 ≠ 2 ∧ z.1 ≠ -1) ∨ z = (-1, 0)))
    (hE : ¬((z.1 = -1 ∧ z.2 ≠ 0 ∧ z.2 ≠ -2) ∨ z = (0, 0))) :
    routeER2XY m z = (z.1 + 1, z.2 - 1) := by
  rw [routeER2XY_def, ite_false_eq hA, ite_false_eq hB, ite_false_eq hC, ite_false_eq hD,
    ite_false_eq hE]

end XYMap

/-! ### 2. First-Return Lane Map `routeET2` and Return-Time Profile `routeERho2` -/

section FirstReturnDefs

private lemma ne_of_val_ne {m : ℕ} {a b : ZMod m} (h : a.val ≠ b.val) : a ≠ b :=
  fun e ↦ h (congrArg ZMod.val e)

/-- Closed-form first-return lane map `T₂` on `ZMod m` for Color 2 of Route E:
`0 ↦ 1`, `1 ↦ -1`, `2 ↦ 0`, and `x ↦ x - 1` for `3 ≤ x ≤ m - 1`. -/
def routeET2 (m : ℕ) (x : ZMod m) : ZMod m :=
  if x = 0 then 1 else if x = 1 then -1 else if x = 2 then 0 else x - 1
/-- Definitional unfolding of `routeET2`. -/
lemma routeET2_def (m : ℕ) (x : ZMod m) : routeET2 m x =
    if x = 0 then 1 else if x = 1 then -1 else if x = 2 then 0 else x - 1 := by rfl
/-- Evaluation of `routeET2` at `0`. -/
@[simp] theorem routeET2_zero (m : ℕ) : routeET2 m 0 = 1 := by rw [routeET2_def, ite_true_eq rfl]
/-- Evaluation of `routeET2` at `1` for `2 ≤ m`. -/
@[simp] theorem routeET2_one {m : ℕ} (hm : 2 ≤ m) : routeET2 m 1 = -1 := by
  rw [routeET2_def, ite_false_eq (ne_of_val_ne (by rw [zmod_val_one hm, ZMod.val_zero]; omega)),
    ite_true_eq rfl]
/-- Evaluation of `routeET2` at `2` for `3 ≤ m`. -/
@[simp] theorem routeET2_two {m : ℕ} (hm : 3 ≤ m) : routeET2 m 2 = 0 := by
  rw [routeET2_def, ite_false_eq (ne_of_val_ne (by rw [zmod_val_two hm, ZMod.val_zero]; omega)),
    ite_false_eq (ne_of_val_ne (by rw [zmod_val_two hm, zmod_val_one (by omega)]; omega)),
    ite_true_eq rfl]
/-- Evaluation of `routeET2` away from `{0, 1, 2}`. -/
theorem routeET2_of_ne {m : ℕ} {x : ZMod m} (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) :
    routeET2 m x = x - 1 := by
  rw [routeET2_def, ite_false_eq h0, ite_false_eq h1, ite_false_eq h2]
/-- Evaluation of `routeET2` on `3 ≤ x.val` for `3 ≤ m`. -/
theorem routeET2_of_three_le {m : ℕ} (hm : 3 ≤ m) {x : ZMod m} (hx : 3 ≤ x.val) :
    routeET2 m x = x - 1 :=
  routeET2_of_ne (ne_of_val_ne (by rw [ZMod.val_zero]; omega))
    (ne_of_val_ne (by rw [zmod_val_one (by omega)]; omega))
    (ne_of_val_ne (by rw [zmod_val_two hm]; omega))

/-- Closed-form first-return time profile `ρ₂` on `ZMod m` for Color 2 of Route E:
`ρ₂(0) = 1`, `ρ₂(1) = m - 1`, `ρ₂(2) = 2 * m`, and `ρ₂(x) = m` for `3 ≤ x ≤ m - 1`. -/
def routeERho2 (m : ℕ) (x : ZMod m) : ℕ :=
  if x = 0 then 1 else if x = 1 then m - 1 else if x = 2 then 2 * m else m
/-- Definitional unfolding of `routeERho2`. -/
lemma routeERho2_def (m : ℕ) (x : ZMod m) : routeERho2 m x =
    if x = 0 then 1 else if x = 1 then m - 1 else if x = 2 then 2 * m else m := by rfl
/-- Evaluation of `routeERho2` at `0`. -/
@[simp] theorem routeERho2_zero (m : ℕ) : routeERho2 m 0 = 1 := by
  rw [routeERho2_def, ite_true_eq rfl]
/-- Evaluation of `routeERho2` at `1` for `2 ≤ m`. -/
@[simp] theorem routeERho2_one {m : ℕ} (hm : 2 ≤ m) : routeERho2 m 1 = m - 1 := by
  rw [routeERho2_def, ite_false_eq (ne_of_val_ne (by rw [zmod_val_one hm, ZMod.val_zero]; omega)),
    ite_true_eq rfl]
/-- Evaluation of `routeERho2` at `2` for `3 ≤ m`. -/
@[simp] theorem routeERho2_two {m : ℕ} (hm : 3 ≤ m) : routeERho2 m 2 = 2 * m := by
  rw [routeERho2_def, ite_false_eq (ne_of_val_ne (by rw [zmod_val_two hm, ZMod.val_zero]; omega)),
    ite_false_eq (ne_of_val_ne (by rw [zmod_val_two hm, zmod_val_one (by omega)]; omega)),
    ite_true_eq rfl]
/-- Evaluation of `routeERho2` away from `{0, 1, 2}`. -/
theorem routeERho2_of_ne {m : ℕ} {x : ZMod m} (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) :
    routeERho2 m x = m := by
  rw [routeERho2_def, ite_false_eq h0, ite_false_eq h1, ite_false_eq h2]
/-- Evaluation of `routeERho2` on `3 ≤ x.val` for `3 ≤ m`. -/
theorem routeERho2_of_three_le {m : ℕ} (hm : 3 ≤ m) {x : ZMod m} (hx : 3 ≤ x.val) :
    routeERho2 m x = m :=
  routeERho2_of_ne (ne_of_val_ne (by rw [ZMod.val_zero]; omega))
    (ne_of_val_ne (by rw [zmod_val_one (by omega)]; omega))
    (ne_of_val_ne (by rw [zmod_val_two hm]; omega))

end FirstReturnDefs

/-! ### 3. Excursion Segments, First-Return Proof, and Return-Time Sum -/

section FirstReturnProof

private lemma not_mem_L_lane_nat {m a b : ℕ} (hb0 : 0 < b) (hbm : b < m) :
    (((a : ℕ) : ZMod m), ((b : ℕ) : ZMod m)) ∉ L_lane m := by
  have : NeZero m := ⟨by omega⟩
  rw [mem_L_lane_iff]
  exact fun h ↦ by
    have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt hbm, ZMod.val_zero] at hv; omega
private lemma isFirstReturnTime_succ_iff {X : Type*} {F : X → X} {L : Set X} {z : X} {n : ℕ} :
    IsFirstReturnTime F L z (n + 1) ↔ (F^[n]) (F z) ∈ L ∧ ∀ j < n, (F^[j]) (F z) ∉ L := by
  simp only [isFirstReturnTime_iff, Nat.succ_pos, true_and, ← Function.iterate_succ_apply]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun j _ hj ↦ ?_⟩⟩
  cases j with | zero => omega | succ j => exact h2 j (Nat.lt_of_succ_lt_succ hj)
private lemma seg_comp {X : Type*} {F : X → X} {L : Set X} {z w u : X} {n₁ n₂ : ℕ}
    (h1 : (F^[n₁]) z = w ∧ ∀ j < n₁, (F^[j]) z ∉ L)
    (h2 : (F^[n₂]) w = u ∧ ∀ j < n₂, (F^[j]) w ∉ L) :
    (F^[n₁ + n₂]) z = u ∧ ∀ j < n₁ + n₂, (F^[j]) z ∉ L := by
  refine ⟨by rw [add_comm n₁ n₂, Function.iterate_add_apply, h1.1, h2.1], fun j hj ↦ ?_⟩
  by_cases hlt : j < n₁
  · exact h1.2 j hlt
  · rw [show j = (j - n₁) + n₁ by omega, Function.iterate_add_apply, h1.1]
    exact h2.2 (j - n₁) (by omega)
private lemma seg_step_nat {m : ℕ} {F : ZMod m × ZMod m → ZMod m × ZMod m}
    (a b : ℕ) {w : ZMod m × ZMod m} (hb0 : 0 < b) (hbm : b < m)
    (h : F (((a : ℕ) : ZMod m), ((b : ℕ) : ZMod m)) = w) :
    (F^[1]) (((a : ℕ) : ZMod m), ((b : ℕ) : ZMod m)) = w ∧
      ∀ j < 1, (F^[j]) (((a : ℕ) : ZMod m), ((b : ℕ) : ZMod m)) ∉ L_lane m :=
  ⟨by simpa using h, fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [Function.iterate_zero_apply]; exact not_mem_L_lane_nat hb0 hbm⟩
private lemma firstReturn_of_step_seg {m : ℕ} {F : ZMod m × ZMod m → ZMod m × ZMod m}
    {z₀ z₁ : ZMod m × ZMod m} {y : ZMod m} {n r : ℕ}
    (h0 : F z₀ = z₁) (hseg : (F^[n]) z₁ = (y, 0) ∧ ∀ j < n, (F^[j]) z₁ ∉ L_lane m)
    (hr : r = n + 1) :
    IsFirstReturnTime F (L_lane m) z₀ r ∧ (F^[r]) z₀ = (y, 0) := by
  subst hr
  have hret : (F^[n + 1]) z₀ = (y, 0) := by rw [Function.iterate_succ_apply, h0, hseg.1]
  refine ⟨isFirstReturnTime_succ_iff.mpr ⟨?_, fun j hj ↦ h0 ▸ hseg.2 j hj⟩, hret⟩
  rw [← Function.iterate_succ_apply, hret, mem_L_lane_iff]
private lemma firstReturn_one {m : ℕ} {F : ZMod m × ZMod m → ZMod m × ZMod m}
    {z₀ : ZMod m × ZMod m} {y : ZMod m} (h0 : F z₀ = (y, 0)) :
    IsFirstReturnTime F (L_lane m) z₀ 1 ∧ (F^[1]) z₀ = (y, 0) := by
  have hret : (F^[1]) z₀ = (y, 0) := by simpa using h0
  exact ⟨isFirstReturnTime_iff.mpr
    ⟨Nat.zero_lt_one, by rw [hret, mem_L_lane_iff], fun _ _ hk ↦ by omega⟩, hret⟩
private lemma natCast_pred_eq_sub_one {m b : ℕ} (hb : 1 ≤ b) :
    (((b - 1 : ℕ) : ZMod m)) = (b : ZMod m) - 1 := by
  refine eq_sub_of_add_eq ?_
  rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, Nat.sub_add_cancel hb]
private lemma natCast_sub_two_eq {m b : ℕ} (hb : 2 ≤ b) :
    (((b - 2 : ℕ) : ZMod m)) = (b : ZMod m) - 2 := by
  refine eq_sub_of_add_eq ?_
  rw [← Nat.cast_two (R := ZMod m), ← Nat.cast_add, Nat.sub_add_cancel hb]

private lemma natCast_ne_of_val {m a : ℕ} {w : ZMod m} (ha : a < m) (hne : a ≠ w.val) :
    ((a : ℕ) : ZMod m) ≠ w :=
  ne_of_val_ne (by rw [ZMod.val_natCast_of_lt ha]; exact hne)

private lemma step_G_nat {m a b : ℕ} (hm : 6 ≤ m)
    (ha : a ≤ m - 2) (hb : b = 0 ∨ (2 ≤ b ∧ b ≤ m - 2)) (hne : a ≠ b) :
    routeER2XY m (((a : ℕ) : ZMod m), ((b : ℕ) : ZMod m)) =
      (((a : ℕ) : ZMod m) + 1, ((b : ℕ) : ZMod m) - 1) := by
  have : NeZero m := ⟨by omega⟩
  have ha1 : ((a : ℕ) : ZMod m) ≠ -1 :=
    natCast_ne_of_val (by omega) (by rw [zmod_val_neg_one (by omega)]; omega)
  have hb1 : ((b : ℕ) : ZMod m) ≠ 1 :=
    natCast_ne_of_val (by omega) (by rw [zmod_val_one (by omega)]; omega)
  have hbn1 : ((b : ℕ) : ZMod m) ≠ -1 :=
    natCast_ne_of_val (by omega) (by rw [zmod_val_neg_one (by omega)]; omega)
  have hba : ((b : ℕ) : ZMod m) ≠ ((a : ℕ) : ZMod m) :=
    natCast_ne_of_val (by omega) (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
  refine routeER2XY_apply_G ?_ (fun h ↦ hb1 h.1) ?_ ?_ ?_
  · intro h; exact hba ((Prod.mk.inj h).2.trans (Prod.mk.inj h).1.symm)
  · rintro (⟨hy, _⟩ | h); exacts [hbn1 hy, ha1 (Prod.mk.inj h).1]
  · rintro (⟨hyx, _⟩ | h); exacts [hba hyx, ha1 (Prod.mk.inj h).1]
  · rintro (⟨hx1, _⟩ | h); exacts [ha1 hx1, hba ((Prod.mk.inj h).2.trans (Prod.mk.inj h).1.symm)]

private lemma step0_G {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} {a : ℕ}
    (hxa : ((a : ℕ) : ZMod m) = x) (ha : 1 ≤ a ∧ a ≤ m - 2) :
    routeER2XY m (x, 0) = (((a + 1 : ℕ) : ZMod m), ((m - 1 : ℕ) : ZMod m)) := by
  rw [← hxa, ← Nat.cast_zero, step_G_nat hm ha.2 (.inl rfl) (by omega),
    zmod_natCast_sub_one (by omega)]
  ext <;> simp

private lemma seg_bulk_G {m : ℕ} (hm : 6 ≤ m) (x₀ y₀ n x₁ y₁ : ℕ)
    (hdom : x₀ + n = x₁ ∧ y₀ - n = y₁ ∧ (0 < n → x₀ + n ≤ m - 1 ∧ n + 1 ≤ y₀ ∧ y₀ ≤ m - 2))
    (hdiag : ∀ s < n, x₀ + s ≠ y₀ - s := by intro _ _; omega) :
    ((routeER2XY m)^[n]) (((x₀ : ℕ) : ZMod m), ((y₀ : ℕ) : ZMod m)) =
      (((x₁ : ℕ) : ZMod m), ((y₁ : ℕ) : ZMod m)) ∧
      ∀ j < n, ((routeER2XY m)^[j]) (((x₀ : ℕ) : ZMod m), ((y₀ : ℕ) : ZMod m)) ∉ L_lane m := by
  rcases hdom with ⟨hx_eq, hy_eq, hbounds⟩
  have hrun : ∀ j ≤ n, ((routeER2XY m)^[j]) (((x₀ : ℕ) : ZMod m), ((y₀ : ℕ) : ZMod m)) =
      (((x₀ + j : ℕ) : ZMod m), ((y₀ - j : ℕ) : ZMod m)) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; obtain ⟨_, _, _⟩ := hbounds (by omega)
      rw [Function.iterate_succ_apply', ih (by omega),
        step_G_nat hm (by omega) (.inr ⟨by omega, by omega⟩) (hdiag j (by omega)),
        ← natCast_pred_eq_sub_one (by omega), show y₀ - j - 1 = y₀ - (j + 1) by omega]
      ext <;> simp [add_assoc]
  refine ⟨hx_eq ▸ hy_eq ▸ hrun n le_rfl, fun j hj ↦ ?_⟩
  obtain ⟨_, _, _⟩ := hbounds (by omega); rw [hrun j hj.le]
  exact not_mem_L_lane_nat (by omega) (by omega)

private lemma seg_A {m : ℕ} (hm : 6 ≤ m) :
    ((routeER2XY m)^[1]) (((2 : ℕ) : ZMod m), ((2 : ℕ) : ZMod m)) = (((3 : ℕ) : ZMod m), 0) ∧
      ∀ j < 1, ((routeER2XY m)^[j]) (((2 : ℕ) : ZMod m), ((2 : ℕ) : ZMod m)) ∉ L_lane m :=
  seg_step_nat 2 2 (by omega) (by omega) (by simp)
private lemma seg_B {m : ℕ} (hm : 6 ≤ m) (a a₁ : ℕ) (ha : a ≤ m - 2 ∧ a ≠ 1 ∧ a + 2 = a₁) :
    ((routeER2XY m)^[1]) (((a : ℕ) : ZMod m), ((1 : ℕ) : ZMod m)) = (((a₁ : ℕ) : ZMod m), 0) ∧
      ∀ j < 1, ((routeER2XY m)^[j]) (((a : ℕ) : ZMod m), ((1 : ℕ) : ZMod m)) ∉ L_lane m := by
  have : NeZero m := ⟨by omega⟩
  rcases ha with ⟨ha1, ha2, rfl⟩
  refine seg_step_nat a 1 (by omega) (by omega) ?_
  rw [routeER2XY_apply_B hm (by simp)
    (fun h ↦ natCast_ne_of_val (by omega)
      (by rw [zmod_val_one (by omega)]; omega) (Prod.mk.inj h).1)
    (fun h ↦ natCast_ne_of_val (by omega)
      (by rw [zmod_val_neg_one (by omega)]; omega) (Prod.mk.inj h).1)]
  ext <;> simp
private lemma seg_C {m : ℕ} (hm : 6 ≤ m) (a b b₁ : ℕ)
    (hcond : ((b = m - 1 ∧ a ≤ m - 2) ∨ (a = m - 1 ∧ b = m - 2)) ∧ b - 1 = b₁) :
    ((routeER2XY m)^[1]) (((a : ℕ) : ZMod m), ((b : ℕ) : ZMod m)) =
      (((a : ℕ) : ZMod m), ((b₁ : ℕ) : ZMod m)) ∧
      ∀ j < 1, ((routeER2XY m)^[j]) (((a : ℕ) : ZMod m), ((b : ℕ) : ZMod m)) ∉ L_lane m := by
  have : NeZero m := ⟨by omega⟩
  rcases hcond with ⟨hc, rfl⟩
  refine seg_step_nat a b (by omega) (by omega) ?_
  have hbranch : ((((b : ℕ) : ZMod m) = -1 ∧ ((a : ℕ) : ZMod m) ≠ -1) ∨
      (((a : ℕ) : ZMod m), ((b : ℕ) : ZMod m)) = (-1, -2)) := by
    rcases hc with ⟨rfl, ha⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨zmod_natCast_sub_one (by omega),
        natCast_ne_of_val (by omega) (by rw [zmod_val_neg_one (by omega)]; omega)⟩
    · exact .inr (Prod.ext (zmod_natCast_sub_one (by omega)) (zmod_natCast_sub_two (by omega)))
  rw [routeER2XY_apply_C hm hbranch, natCast_pred_eq_sub_one (by omega)]
private lemma seg_D_diag {m : ℕ} (hm : 6 ≤ m) (d b₁ : ℕ)
    (hcond : 1 ≤ d ∧ d ≤ m - 2 ∧ d ≠ 2 ∧ ((d = 1 ∧ b₁ = m - 1) ∨ (3 ≤ d ∧ d - 2 = b₁))) :
    ((routeER2XY m)^[1]) (((d : ℕ) : ZMod m), ((d : ℕ) : ZMod m)) =
      (((d : ℕ) : ZMod m), ((b₁ : ℕ) : ZMod m)) ∧
      ∀ j < 1, ((routeER2XY m)^[j]) (((d : ℕ) : ZMod m), ((d : ℕ) : ZMod m)) ∉ L_lane m := by
  have : NeZero m := ⟨by omega⟩
  rcases hcond with ⟨hd1, hd2, hd_ne2, hb₁⟩
  refine seg_step_nat d d (by omega) (by omega) ?_
  rw [routeER2XY_apply_D hm (.inl ⟨rfl,
    natCast_ne_of_val (by omega) (by rw [ZMod.val_zero]; omega),
    natCast_ne_of_val (by omega) (by rw [zmod_val_two (by omega)]; omega),
    natCast_ne_of_val (by omega) (by rw [zmod_val_neg_one (by omega)]; omega)⟩)]
  rcases hb₁ with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
  · rw [zmod_natCast_sub_one (by omega)]; ext <;> norm_num
  · rw [natCast_sub_two_eq (by omega)]
private lemma seg_E {m : ℕ} (hm : 6 ≤ m) (b : ℕ) (hb : 1 ≤ b ∧ b ≤ m - 1 ∧ b ≠ m - 2) :
    ((routeER2XY m)^[1]) (((m - 1 : ℕ) : ZMod m), ((b : ℕ) : ZMod m)) =
      (((0 : ℕ) : ZMod m), ((b : ℕ) : ZMod m)) ∧
      ∀ j < 1, ((routeER2XY m)^[j]) (((m - 1 : ℕ) : ZMod m), ((b : ℕ) : ZMod m)) ∉ L_lane m := by
  have : NeZero m := ⟨by omega⟩
  refine seg_step_nat (m - 1) b hb.1 (by omega) ?_
  rw [routeER2XY_apply_E hm (.inl ⟨zmod_natCast_sub_one (by omega),
    natCast_ne_of_val (by omega) (by rw [ZMod.val_zero]; omega),
    natCast_ne_of_val (by omega) (by rw [zmod_val_neg_two (by omega)]; omega)⟩),
    zmod_natCast_sub_one (by omega)]
  ext <;> simp

private lemma routeER2XY_case_one {m q : ℕ} (hq : 3 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER2XY m) (L_lane m) (1, 0) (routeERho2 m 1) ∧
      ((routeER2XY m)^[routeERho2 m 1]) (1, 0) = (routeET2 m 1, 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  rw [routeERho2_one (by omega), routeET2_one (by omega), ← zmod_natCast_sub_one (by omega)]
  exact firstReturn_of_step_seg (step0_G hm6 (Nat.cast_one (R := ZMod (2 * q))) (by omega))
    (seg_comp (seg_C hm6 2 (2 * q - 1) (2 * q - 2) (by omega))
      (seg_comp (seg_bulk_G hm6 2 (2 * q - 2) (q - 2) q q (by omega))
        (seg_comp (seg_D_diag hm6 q (q - 2) (by omega))
          (seg_comp (seg_bulk_G hm6 q (q - 2) (q - 3) (2 * q - 3) 1 (by omega))
            (seg_B hm6 (2 * q - 3) (2 * q - 1) (by omega)))))) (by omega)
private lemma routeER2XY_case_two {m q : ℕ} (hq : 3 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER2XY m) (L_lane m) (2, 0) (routeERho2 m 2) ∧
      ((routeER2XY m)^[routeERho2 m 2]) (2, 0) = (routeET2 m 2, 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  rw [routeERho2_two (by omega), routeET2_two (by omega)]
  have hs5 := seg_B hm6 (2 * q - 2) (2 * q) (by omega); rw [ZMod.natCast_self] at hs5
  exact firstReturn_of_step_seg (step0_G hm6 (Nat.cast_two (R := ZMod (2 * q))) (by omega))
    (seg_comp (seg_C hm6 3 (2 * q - 1) (2 * q - 2) (by omega))
      (seg_comp (seg_bulk_G hm6 3 (2 * q - 2) (2 * q - 4) (2 * q - 1) 2 (by omega))
        (seg_comp (seg_E hm6 2 (by omega))
          (seg_comp (seg_bulk_G hm6 0 2 1 1 1 (by omega))
            (seg_comp (seg_D_diag hm6 1 (2 * q - 1) (by omega))
              (seg_comp (seg_C hm6 1 (2 * q - 1) (2 * q - 2) (by omega))
                (seg_comp (seg_bulk_G hm6 1 (2 * q - 2) (2 * q - 3) (2 * q - 2) 1 (by omega))
                  hs5))))))) (by omega)
private lemma routeER2XY_case_odd {m q c : ℕ} (hq : 3 ≤ q) (hm : m = 2 * q)
    {x : ZMod m} (hx : x.val = 2 * c + 1) (hc1 : 1 ≤ c) (hc2 : c ≤ q - 2) :
    IsFirstReturnTime (routeER2XY m) (L_lane m) (x, 0) (routeERho2 m x) ∧
      ((routeER2XY m)^[routeERho2 m x]) (x, 0) = (routeET2 m x, 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have : NeZero (2 * q) := ⟨by omega⟩
  have hxa : ((2 * c + 1 : ℕ) : ZMod (2 * q)) = x := by rw [← hx, ZMod.natCast_zmod_val]
  rw [routeERho2_of_three_le (by omega) (by omega), routeET2_of_three_le (by omega) (by omega),
    ← hxa, ← natCast_pred_eq_sub_one (by omega), show 2 * c + 1 - 1 = 2 * c by omega]
  exact firstReturn_of_step_seg (step0_G hm6 rfl (by omega))
    (seg_comp (seg_C hm6 (2 * c + 2) (2 * q - 1) (2 * q - 2) (by omega))
      (seg_comp (seg_bulk_G hm6 (2 * c + 2) (2 * q - 2) (q - c - 2) (q + c) (q + c) (by omega))
        (seg_comp (seg_D_diag hm6 (q + c) (q + c - 2) (by omega))
          (seg_comp (seg_bulk_G hm6 (q + c) (q + c - 2) (q - c - 1) (2 * q - 1) (2 * c - 1)
              (by omega))
            (seg_comp (seg_E hm6 (2 * c - 1) (by omega))
              (seg_comp (seg_bulk_G hm6 0 (2 * c - 1) (2 * c - 2) (2 * c - 2) 1 (by omega))
                (seg_B hm6 (2 * c - 2) (2 * c) (by omega)))))))) (by omega)
private lemma routeER2XY_case_four {m q : ℕ} (hq : 3 ≤ q) (hm : m = 2 * q)
    {x : ZMod m} (hx : x.val = 4) :
    IsFirstReturnTime (routeER2XY m) (L_lane m) (x, 0) (routeERho2 m x) ∧
      ((routeER2XY m)^[routeERho2 m x]) (x, 0) = (routeET2 m x, 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have : NeZero (2 * q) := ⟨by omega⟩
  have hxa : ((4 : ℕ) : ZMod (2 * q)) = x := by rw [← hx, ZMod.natCast_zmod_val]
  rw [routeERho2_of_three_le (by omega) (by omega), routeET2_of_three_le (by omega) (by omega),
    ← hxa, ← natCast_pred_eq_sub_one (by omega)]
  by_cases hq3 : q = 3
  · subst hq3
    exact firstReturn_of_step_seg
      (step0_G (m := 6) (by decide) (x := ((4 : ℕ) : ZMod 6)) rfl (by decide))
      (seg_comp (seg_E (m := 6) (by decide) 5 (by decide))
        (seg_comp (seg_C (m := 6) (by decide) 0 5 4 (by decide))
          (seg_comp (seg_bulk_G (m := 6) (by decide) 0 4 2 2 2 (by decide))
            (seg_A (m := 6) (by decide))))) (by decide)
  · exact firstReturn_of_step_seg (step0_G hm6 rfl (by omega))
      (seg_comp (seg_C hm6 5 (2 * q - 1) (2 * q - 2) (by omega))
        (seg_comp (seg_bulk_G hm6 5 (2 * q - 2) (2 * q - 6) (2 * q - 1) 4 (by omega))
          (seg_comp (seg_E hm6 4 (by omega))
            (seg_comp (seg_bulk_G hm6 0 4 2 2 2 (by omega)) (seg_A hm6))))) (by omega)
private lemma routeER2XY_case_even {m q e : ℕ} (hm : m = 2 * q)
    {x : ZMod m} (hx : x.val = 2 * e) (he1 : 3 ≤ e) (he2 : e ≤ q - 2) :
    IsFirstReturnTime (routeER2XY m) (L_lane m) (x, 0) (routeERho2 m x) ∧
      ((routeER2XY m)^[routeERho2 m x]) (x, 0) = (routeET2 m x, 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have : NeZero (2 * q) := ⟨by omega⟩
  have hxa : ((2 * e : ℕ) : ZMod (2 * q)) = x := by rw [← hx, ZMod.natCast_zmod_val]
  rw [routeERho2_of_three_le (by omega) (by omega), routeET2_of_three_le (by omega) (by omega),
    ← hxa, ← natCast_pred_eq_sub_one (by omega)]
  exact firstReturn_of_step_seg (step0_G hm6 rfl (by omega))
    (seg_comp (seg_C hm6 (2 * e + 1) (2 * q - 1) (2 * q - 2) (by omega))
      (seg_comp (seg_bulk_G hm6 (2 * e + 1) (2 * q - 2) (2 * q - 2 * e - 2) (2 * q - 1) (2 * e)
          (by omega))
        (seg_comp (seg_E hm6 (2 * e) (by omega))
          (seg_comp (seg_bulk_G hm6 0 (2 * e) e e e (by omega))
            (seg_comp (seg_D_diag hm6 e (e - 2) (by omega))
              (seg_comp (seg_bulk_G hm6 e (e - 2) (e - 3) (2 * e - 3) 1 (by omega))
                (seg_B hm6 (2 * e - 3) (2 * e - 1) (by omega)))))))) (by omega)
private lemma routeER2XY_case_sub_two {m q : ℕ} (hq : 4 ≤ q) (hm : m = 2 * q)
    {x : ZMod m} (hx : x.val = m - 2) :
    IsFirstReturnTime (routeER2XY m) (L_lane m) (x, 0) (routeERho2 m x) ∧
      ((routeER2XY m)^[routeERho2 m x]) (x, 0) = (routeET2 m x, 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have : NeZero (2 * q) := ⟨by omega⟩
  have hxa : ((2 * q - 2 : ℕ) : ZMod (2 * q)) = x := by rw [← hx, ZMod.natCast_zmod_val]
  rw [routeERho2_of_three_le (by omega) (by omega), routeET2_of_three_le (by omega) (by omega),
    ← hxa, ← natCast_pred_eq_sub_one (by omega), show 2 * q - 2 - 1 = 2 * q - 3 by omega]
  have h0 := step0_G hm6 (x := ((2 * q - 2 : ℕ) : ZMod (2 * q))) rfl (by omega)
  rw [show 2 * q - 2 + 1 = 2 * q - 1 by omega] at h0
  exact firstReturn_of_step_seg h0
    (seg_comp (seg_E hm6 (2 * q - 1) (by omega))
      (seg_comp (seg_C hm6 0 (2 * q - 1) (2 * q - 2) (by omega))
        (seg_comp (seg_bulk_G hm6 0 (2 * q - 2) (q - 1) (q - 1) (q - 1) (by omega))
          (seg_comp (seg_D_diag hm6 (q - 1) (q - 3) (by omega))
            (seg_comp (seg_bulk_G hm6 (q - 1) (q - 3) (q - 4) (2 * q - 5) 1 (by omega))
              (seg_B hm6 (2 * q - 5) (2 * q - 3) (by omega))))))) (by omega)
private lemma routeER2XY_case_sub_one {m q : ℕ} (hq : 3 ≤ q) (hm : m = 2 * q)
    {x : ZMod m} (hx : x.val = m - 1) :
    IsFirstReturnTime (routeER2XY m) (L_lane m) (x, 0) (routeERho2 m x) ∧
      ((routeER2XY m)^[routeERho2 m x]) (x, 0) = (routeET2 m x, 0) := by
  subst hm; have hm6 : 6 ≤ 2 * q := by omega
  have : NeZero (2 * q) := ⟨by omega⟩
  have hxa : ((2 * q - 1 : ℕ) : ZMod (2 * q)) = x := by rw [← hx, ZMod.natCast_zmod_val]
  rw [routeERho2_of_three_le (by omega) (by omega), routeET2_of_three_le (by omega) (by omega),
    ← hxa, ← natCast_pred_eq_sub_one (by omega), show 2 * q - 1 - 1 = 2 * q - 2 by omega]
  have h0 : routeER2XY (2 * q) (((2 * q - 1 : ℕ) : ZMod (2 * q)), 0) =
      (((2 * q - 1 : ℕ) : ZMod (2 * q)), ((2 * q - 2 : ℕ) : ZMod (2 * q))) := by
    rw [zmod_natCast_sub_one (by omega), routeER2XY_apply_D hm6 (.inr rfl),
      zmod_natCast_sub_two (by omega)]; ext <;> ring
  exact firstReturn_of_step_seg h0
    (seg_comp (seg_C hm6 (2 * q - 1) (2 * q - 2) (2 * q - 3) (by omega))
      (seg_comp (seg_E hm6 (2 * q - 3) (by omega))
        (seg_comp (seg_bulk_G hm6 0 (2 * q - 3) (2 * q - 4) (2 * q - 4) 1 (by omega))
          (seg_B hm6 (2 * q - 4) (2 * q - 2) (by omega))))) (by omega)

/-- First-return map `routeET2 m` and return-time profile `routeERho2 m` on the lane transversal
`L_lane m` for `routeER2XY m`, valid for every even `m ≥ 6`. -/
theorem routeER2XY_firstReturn {m : ℕ} (hm : 6 ≤ m) (heven : Even m) (x : ZMod m) :
    IsFirstReturnTime (routeER2XY m) (L_lane m) (x, 0) (routeERho2 m x) ∧
      ((routeER2XY m)^[routeERho2 m x]) (x, 0) = (routeET2 m x, 0) := by
  have : NeZero m := ⟨by omega⟩
  have hxlt : x.val < m := ZMod.val_lt x
  obtain ⟨q, hq_eq⟩ := heven
  have hqm : m = 2 * q := by omega
  have hq3 : 3 ≤ q := by omega
  by_cases hx0 : x.val = 0
  · obtain rfl : x = 0 := (ZMod.val_eq_zero x).mp hx0
    rw [routeERho2_zero, routeET2_zero]; exact firstReturn_one (routeER2XY_apply_zero_zero hm)
  · by_cases hx1 : x.val = 1
    · obtain rfl : x = 1 := (ZMod.val_injective m) (hx1.trans (zmod_val_one (by omega)).symm)
      exact routeER2XY_case_one hq3 hqm
    · by_cases hx2 : x.val = 2
      · obtain rfl : x = 2 := (ZMod.val_injective m) (hx2.trans (zmod_val_two (by omega)).symm)
        exact routeER2XY_case_two hq3 hqm
      · by_cases hxn1 : x.val = m - 1
        · exact routeER2XY_case_sub_one hq3 hqm hxn1
        · rcases Nat.even_or_odd x.val with ⟨e, he⟩ | ⟨c, hc⟩
          · by_cases hx4 : x.val = 4
            · exact routeER2XY_case_four hq3 hqm hx4
            · by_cases hxn2 : x.val = m - 2
              · exact routeER2XY_case_sub_two (by omega) hqm hxn2
              · exact routeER2XY_case_even hqm (e := e) (by omega) (by omega) (by omega)
          · exact routeER2XY_case_odd hq3 hqm hc (by omega) (by omega)

private lemma sum_zmod_eq_range {m : ℕ} [NeZero m] (f : ZMod m → ℕ) :
    ∑ x : ZMod m, f x = ∑ i ∈ Finset.range m, f (i : ZMod m) := by
  let e : Fin m ≃ ZMod m :=
    ⟨fun i ↦ (i.val : ZMod m), fun x ↦ ⟨x.val, ZMod.val_lt x⟩,
      fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt), fun x ↦ ZMod.natCast_zmod_val x⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ f (i : ZMod m)) m]
  exact (Fintype.sum_equiv e (fun i : Fin m ↦ f (i.val : ZMod m)) f fun _ ↦ rfl).symm

/-- Return-time sum identity for Color 2: `∑ x : ZMod m, routeERho2 m x = m ^ 2` for `3 ≤ m`. -/
theorem sum_routeERho2 {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    ∑ x : ZMod m, routeERho2 m x = m ^ 2 := by
  rw [sum_zmod_eq_range, show Finset.range m = Finset.range (3 + (m - 3)) by congr 1; omega,
    Finset.sum_range_add]
  have hhead : ∑ i ∈ Finset.range 3, routeERho2 m (i : ZMod m) = 1 + (m - 1) + 2 * m := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, routeERho2_zero,
      routeERho2_one (m := m) (by omega), routeERho2_two hm]
  have htail : ∑ s ∈ Finset.range (m - 3), routeERho2 m ((3 + s : ℕ) : ZMod m) = (m - 3) * m := by
    have hconst : ∀ s ∈ Finset.range (m - 3), routeERho2 m ((3 + s : ℕ) : ZMod m) = m := fun s hs ↦
      routeERho2_of_three_le hm (by
        rw [Finset.mem_range] at hs; rw [ZMod.val_natCast_of_lt (by omega)]; omega)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hhead, htail]; zify [show 1 ≤ m by omega, hm]; ring

end FirstReturnProof

/-! ### 4. Two-Block Splice Decomposition and Single-Cycle Theorems -/

section SpliceAndSingleCycle

private lemma fin2_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨_ | ⟨_ | k⟩, hk⟩; exacts [.inl rfl, .inr rfl, by omega]

/-- The two-cycle permutation `(0 1)` on `Fin 2` splicing the two Color-2 lane blocks. -/
def cycle2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
/-- Definitional unfolding of `cycle2`. -/
lemma cycle2_def : cycle2 = Equiv.swap (0 : Fin 2) 1 := by rfl
/-- Evaluation of `cycle2` at `0`. -/
@[simp] theorem cycle2_zero : cycle2 0 = 1 := by rfl
/-- Evaluation of `cycle2` at `1`. -/
@[simp] theorem cycle2_one : cycle2 1 = 0 := by rfl
/-- `cycle2` is a single cycle on `Fin 2`. -/
theorem cycle2_isSingleCycle : IsSingleCycle (cycle2 : Fin 2 → Fin 2) := by
  rw [isSingleCycle_perm_iff]; intro i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
  exacts [.rfl, ⟨1, by decide⟩, ⟨1, by decide⟩, .rfl]

/-- Two-block splice partition of `ZMod m` for `routeET2 m`:
`spliceBlocks2 m 0 = [0, 1]` and `spliceBlocks2 m 1 = [m - 1, m - 2, ..., 2]`. -/
def spliceBlocks2 (m : ℕ) (j : Fin 2) : List (ZMod m) :=
  match j with
  | 0 => [0, 1]
  | 1 => (List.range (m - 2)).map (fun s ↦ ((m - 1 - s : ℕ) : ZMod m))
/-- Definitional unfolding of `spliceBlocks2`. -/
lemma spliceBlocks2_def (m : ℕ) (j : Fin 2) : spliceBlocks2 m j =
    match j with | 0 => [0, 1] | 1 => (List.range (m - 2)).map (fun s ↦ ((m - 1 - s : ℕ) : ZMod m))
  := by rfl
/-- Block `0` of `spliceBlocks2 m` is `[0, 1]`. -/
@[simp] theorem spliceBlocks2_zero (m : ℕ) : spliceBlocks2 m 0 = [0, 1] := by rfl
/-- Block `1` of `spliceBlocks2 m` is `[m - 1, m - 2, ..., 2]`. -/
@[simp] theorem spliceBlocks2_one (m : ℕ) :
    spliceBlocks2 m 1 = (List.range (m - 2)).map (fun s ↦ ((m - 1 - s : ℕ) : ZMod m)) := by rfl
/-- Both blocks of `spliceBlocks2 m` are non-empty when `3 ≤ m`. -/
theorem spliceBlocks2_ne_nil {m : ℕ} (hm : 3 ≤ m) (j : Fin 2) : spliceBlocks2 m j ≠ [] := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [spliceBlocks2_zero]; exact List.cons_ne_nil _ _
  · rw [spliceBlocks2_one, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega
/-- Both blocks of `spliceBlocks2 m` are duplicate-free when `3 ≤ m`. -/
theorem spliceBlocks2_nodup {m : ℕ} (hm : 3 ≤ m) (j : Fin 2) : (spliceBlocks2 m j).Nodup := by
  have : NeZero m := ⟨by omega⟩
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · rw [spliceBlocks2_zero]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton 1⟩
    rw [List.mem_singleton]
    exact ne_of_val_ne (by rw [ZMod.val_zero, zmod_val_one (by omega)]; omega)
  · rw [spliceBlocks2_one, List.nodup_map_iff_inj_on List.nodup_range]
    intro s₁ hs₁ s₂ hs₂ hEq; rw [List.mem_range] at hs₁ hs₂
    have hv := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
/-- The two blocks of `spliceBlocks2 m` are disjoint when `3 ≤ m`. -/
theorem spliceBlocks2_disjoint {m : ℕ} (hm : 3 ≤ m) :
    Pairwise (fun j₁ j₂ ↦ List.Disjoint (spliceBlocks2 m j₁) (spliceBlocks2 m j₂)) := by
  have : NeZero m := ⟨by omega⟩
  have h01 : List.Disjoint (spliceBlocks2 m 0) (spliceBlocks2 m 1) := by
    intro x hx0 hx1; rw [spliceBlocks2_zero] at hx0; rw [spliceBlocks2_one, List.mem_map] at hx1
    obtain ⟨s, hs, rfl⟩ := hx1; rw [List.mem_range] at hs
    rcases List.mem_cons.mp hx0 with h | h
    · exact ne_of_val_ne (by rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero]; omega) h
    · rw [List.mem_singleton] at h
      exact ne_of_val_ne
        (by rw [ZMod.val_natCast_of_lt (by omega), zmod_val_one (by omega)]; omega) h
  intro j₁ j₂ hne
  rcases fin2_eq_zero_or_one j₁ with rfl | rfl <;> rcases fin2_eq_zero_or_one j₂ with rfl | rfl
  exacts [absurd rfl hne, h01, h01.symm, absurd rfl hne]
/-- The two blocks of `spliceBlocks2 m` cover `ZMod m` when `3 ≤ m`. -/
theorem spliceBlocks2_cover {m : ℕ} (hm : 3 ≤ m) (x : ZMod m) :
    ∃ j : Fin 2, x ∈ spliceBlocks2 m j := by
  have : NeZero m := ⟨by omega⟩
  have hxlt : x.val < m := ZMod.val_lt x
  by_cases hx0 : x.val = 0
  · exact ⟨0, by simp [(ZMod.val_eq_zero x).mp hx0]⟩
  · by_cases hx1 : x.val = 1
    · exact ⟨0, by simp [(ZMod.val_injective m) (hx1.trans (zmod_val_one (by omega)).symm)]⟩
    · refine ⟨1, ?_⟩; rw [spliceBlocks2_one, List.mem_map]
      exact ⟨m - 1 - x.val, List.mem_range.mpr (by omega),
        by rw [show m - 1 - (m - 1 - x.val) = x.val by omega, ZMod.natCast_zmod_val]⟩
/-- `routeET2 m` advances step-by-step inside each block of `spliceBlocks2 m` for `3 ≤ m`. -/
theorem spliceBlocks2_step {m : ℕ} (hm : 3 ≤ m) (j : Fin 2) (s : ℕ)
    (hs : s + 1 < (spliceBlocks2 m j).length) :
    routeET2 m ((spliceBlocks2 m j)[s]'(by omega)) = (spliceBlocks2 m j)[s + 1]'hs := by
  have : NeZero m := ⟨by omega⟩
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · have hlen : (spliceBlocks2 m 0).length = 2 := by simp
    obtain rfl : s = 0 := by omega
    simp
  · have hlen : (spliceBlocks2 m 1).length = m - 2 := by simp
    have hs' : s + 1 < m - 2 := hlen ▸ hs
    have hget0 : (spliceBlocks2 m 1)[s]'(by omega) = ((m - 1 - s : ℕ) : ZMod m) := by simp
    have hget1 : (spliceBlocks2 m 1)[s + 1]'hs = ((m - 1 - (s + 1) : ℕ) : ZMod m) := by simp
    rw [hget0, hget1, routeET2_of_three_le hm (by rw [ZMod.val_natCast_of_lt (by omega)]; omega),
      ← natCast_pred_eq_sub_one (by omega)]
    congr 1

/-- `routeET2 m` jumps from block ends to next block heads according to `cycle2` for `3 ≤ m`. -/
theorem spliceBlocks2_jump {m : ℕ} (hm : 3 ≤ m) (j : Fin 2) :
    routeET2 m ((spliceBlocks2 m j).getLast (spliceBlocks2_ne_nil hm j)) =
      (spliceBlocks2 m (cycle2 j)).head (spliceBlocks2_ne_nil hm (cycle2 j)) := by
  rcases fin2_eq_zero_or_one j with rfl | rfl
  · have hlast : (spliceBlocks2 m 0).getLast (spliceBlocks2_ne_nil hm 0) = 1 := by
      rw [List.getLast_eq_getElem]; simp
    have hhead : (spliceBlocks2 m (cycle2 0)).head (spliceBlocks2_ne_nil hm (cycle2 0)) = -1 := by
      rw [List.head_eq_getElem_zero]; simp [zmod_natCast_sub_one (m := m) (by omega)]
    rw [hlast, hhead, routeET2_one (by omega)]
  · have hlast : (spliceBlocks2 m 1).getLast (spliceBlocks2_ne_nil hm 1) = 2 := by
      rw [List.getLast_eq_getElem]
      simp only [spliceBlocks2_one, List.getElem_map, List.getElem_range, List.length_map,
        List.length_range]
      rw [show m - 1 - (m - 2 - 1) = 2 by omega]; norm_num
    have hhead : (spliceBlocks2 m (cycle2 1)).head (spliceBlocks2_ne_nil hm (cycle2 1)) = 0 := by
      rw [List.head_eq_getElem_zero]; simp
    rw [hlast, hhead, routeET2_two hm]

/-- For `3 ≤ m`, the concatenated list `spliceBlocks2 m 0 ++ spliceBlocks2 m 1`
(`[0, 1, m - 1, m - 2, ..., 2]`) is a directed cycle of `routeET2 m`. -/
theorem routeET2_directedCycle {m : ℕ} (hm : 3 ≤ m) :
    (⟨fun x y ↦ y = routeET2 m x⟩ : Digraph (ZMod m)).IsDirectedCycle
      (spliceBlocks2 m 0 ++ spliceBlocks2 m 1) := by
  have hc2 : (⟨fun j₁ j₂ ↦ j₂ = cycle2 j₁⟩ : Digraph (Fin 2)).IsDirectedCycle [0, 1] :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hcyc := spliceGraph_cycle_blocks (spliceBlocks2_ne_nil hm) (spliceBlocks2_nodup hm)
    (spliceBlocks2_disjoint hm) (spliceBlocks2_step hm) (spliceBlocks2_jump hm) hc2
  simpa using hcyc

/-- For `3 ≤ m`, the Color-2 first-return lane map `routeET2 m` is a single `m`-cycle on
`ZMod m`. -/
theorem routeET2_isSingleCycle {m : ℕ} (hm : 3 ≤ m) : IsSingleCycle (routeET2 m) :=
  (spliceGraph_isSingleCycle_iff (spliceBlocks2_ne_nil hm) (spliceBlocks2_nodup hm)
    (spliceBlocks2_disjoint hm) (spliceBlocks2_cover hm) (spliceBlocks2_step hm)
    (spliceBlocks2_jump hm)).mpr cycle2_isSingleCycle

/-- For every even `m ≥ 6`, the conjugated Color-2 return map `routeER2XY m` is a single
`m²`-cycle on `ZMod m × ZMod m`. -/
theorem routeER2XY_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    IsSingleCycle (routeER2XY m) := by
  have : NeZero m := ⟨by omega⟩
  exact isSingleCycle_of_firstReturn_lane (routeERho2 m)
    (fun x ↦ (routeER2XY_firstReturn hm heven x).1) (routeET2 m)
    (fun x ↦ (routeER2XY_firstReturn hm heven x).2)
    (routeET2_isSingleCycle (by omega)) (sum_routeERho2 (by omega))

/-- For every even `m ≥ 6`, the Route E Color-2 return map `routeER2Formula m` is a single
`m²`-cycle on `ZMod m × ZMod m`. -/
theorem routeER2Formula_isSingleCycle {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    IsSingleCycle (routeER2Formula m) := by
  have hxy : IsSingleCycle (routeER2XYCoord m ∘ routeER2Formula m ∘ (routeER2XYCoord m).symm) := by
    rw [← routeER2XY_eq_conj]; exact routeER2XY_isSingleCycle hm heven
  exact (isSingleCycle_conj_iff (routeER2XYCoord m) (routeER2Formula m)).mp hxy

end SpliceAndSingleCycle

/-! ### 5. Worked Example: Color 2 for `m = 6` -/

section ExampleM6

/-- Explicit `1`-step excursion from lane `0` in `(x, y)` coordinates for `m = 6`:
`(0, 0) ↦ (1, 0)`. -/
theorem routeE_m6_color2_orbit_zero :
    routeER2XY 6 (0, 0) = (1, 0) ∧ routeET2 6 0 = 1 ∧ routeERho2 6 0 = 1 ∧
      IsFirstReturnTime (routeER2XY 6) (L_lane 6) (0, 0) 1 :=
  ⟨by decide, by decide, by decide, (routeER2XY_firstReturn (by decide) (by decide) 0).1⟩

/-- Explicit `5`-step excursion from lane `1` in `(x, y)` coordinates for `m = 6`:
`(1, 0) ↦ (2, 5) ↦ (2, 4) ↦ (3, 3) ↦ (3, 1) ↦ (5, 0)`. -/
theorem routeE_m6_color2_orbit_one :
    routeER2XY 6 (1, 0) = (2, 5) ∧ routeER2XY 6 (2, 5) = (2, 4) ∧
      routeER2XY 6 (2, 4) = (3, 3) ∧ routeER2XY 6 (3, 3) = (3, 1) ∧
      routeER2XY 6 (3, 1) = (5, 0) ∧ routeET2 6 1 = 5 ∧ routeERho2 6 1 = 5 ∧
      IsFirstReturnTime (routeER2XY 6) (L_lane 6) (1, 0) 5 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    (routeER2XY_firstReturn (by decide) (by decide) 1).1⟩

/-- For `m = 6`, the induced lane map `routeET2 6` traverses the directed `6`-cycle
`[0, 1, 5, 4, 3, 2]` (concatenating `spliceBlocks2 6 0 = [0, 1]` and
`spliceBlocks2 6 1 = [5, 4, 3, 2]`). -/
theorem routeE_m6_color2_lane_cycle :
    spliceBlocks2 6 0 ++ spliceBlocks2 6 1 = [0, 1, 5, 4, 3, 2] ∧
      (⟨fun x y ↦ y = routeET2 6 x⟩ : Digraph (ZMod 6)).IsDirectedCycle [0, 1, 5, 4, 3, 2] := by
  have hblocks : spliceBlocks2 6 0 ++ spliceBlocks2 6 1 = [0, 1, 5, 4, 3, 2] := by decide
  exact ⟨hblocks, hblocks ▸ routeET2_directedCycle (m := 6) (by decide)⟩

/-- Summary of the Color-2 worked example at `m = 6`: explicit values of `routeET2 6` and
`routeERho2 6` on all six lanes, return-time sum `36`, and single-cycle property of
`routeER2Formula 6`. -/
theorem routeE_m6_color2_example :
    (List.finRange 6).map (fun i ↦ routeET2 6 (i.val : ZMod 6)) = [1, 5, 0, 2, 3, 4] ∧
      (List.finRange 6).map (fun i ↦ routeERho2 6 (i.val : ZMod 6)) = [1, 5, 12, 6, 6, 6] ∧
      ∑ x : ZMod 6, routeERho2 6 x = 36 ∧
      IsSingleCycle (routeET2 6) ∧
      IsSingleCycle (routeER2Formula 6) :=
  ⟨by decide, by decide, sum_routeERho2 (m := 6) (by decide),
    routeET2_isSingleCycle (m := 6) (by decide),
    routeER2Formula_isSingleCycle (m := 6) (by decide) (by decide)⟩

end ExampleM6

end Papers.arxiv_2603_24708
