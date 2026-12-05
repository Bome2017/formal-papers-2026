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

public import Papers.arxiv_2603_24708.Defs

/-!
# Appendix A Route E Return Maps and Bulk Coordinates

Formalizes the closed-form Route E return maps from Appendix A and the
linear bulk coordinate equivalences from Lemma `\label{lem:routeE-bulkcoords}` of SangHyun Park
(*"Hamilton decompositions of the directed 3-torus: a return-map and odometer view"*,
`arXiv:2603.24708`) under standard Lean axioms: `ZMod` helpers (`zmod_natCast_sub_one`,
`zmod_natCast_sub_two`, `zmod_val_neg_one`, `zmod_val_neg_two`, `zmod_val_one`, `zmod_val_two`,
`zmod_val_lt`, `zmod_one_le_val_iff`, `zmod_val_le_sub_two_iff`, `zmod_val_le_sub_three_iff`,
`zmod_two_le_val_iff`), return maps (`routeER0CaseI`, `routeER1CaseI`, `routeER0CaseII`,
`routeER1CaseII`, `routeER2Formula`) with `_def` and branch lemmas for `6 ≤ m`, and bulk
coordinates (`routeEPhi0`, `routeEPhi1`, `routeEPhi2`, `routeEPhi`, `routeEBulkVec`,
`routeEPhi_add`, `routeEPhi_add_bulkVec`, `routeEPhi_conj_add_bulkVec`).

## Main declarations

- `Papers.arxiv_2603_24708.routeER0CaseI`, `routeER1CaseI`, `routeER0CaseII`, `routeER1CaseII`,
  `routeER2Formula`
- `Papers.arxiv_2603_24708.routeEPhi0`, `routeEPhi1`, `routeEPhi2`, `routeEPhi`, `routeEBulkVec`,
  `routeEPhi_add_bulkVec`, `routeEPhi_conj_add_bulkVec`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Appendix A: `routeER0CaseI`, `routeER1CaseI`, `routeER0CaseII`,
    `routeER1CaseII`, `routeER2Formula`.
  - Lemma `\label{lem:routeE-bulkcoords}`: `routeEPhi0`, `routeEPhi1`, `routeEPhi2`, `routeEPhi`,
    `routeEBulkVec`, `routeEPhi_add_bulkVec`, `routeEPhi_conj_add_bulkVec`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2603_24708

/-! ### 1. `ZMod m` Helpers -/

section ZModHelpers

/-- For `1 ≤ m`, `((m - 1 : ℕ) : ZMod m) = -1`. -/
theorem zmod_natCast_sub_one {m : ℕ} (hm : 1 ≤ m) : ((m - 1 : ℕ) : ZMod m) = -1 := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← Nat.cast_one (R := ZMod m), ← Nat.cast_add, Nat.sub_add_cancel hm, ZMod.natCast_self]

/-- For `2 ≤ m`, `((m - 2 : ℕ) : ZMod m) = -2`. -/
theorem zmod_natCast_sub_two {m : ℕ} (hm : 2 ≤ m) : ((m - 2 : ℕ) : ZMod m) = -2 := by
  refine eq_neg_of_add_eq_zero_left ?_; have h : m - 2 + 2 = m := by omega
  rw [← Nat.cast_two (R := ZMod m), ← Nat.cast_add, h, ZMod.natCast_self]

/-- For `1 ≤ m`, `(-1 : ZMod m).val = m - 1`. -/
theorem zmod_val_neg_one {m : ℕ} (hm : 1 ≤ m) : (-1 : ZMod m).val = m - 1 := by
  rw [← zmod_natCast_sub_one hm, ZMod.val_natCast_of_lt (by omega)]

/-- For `2 ≤ m`, `(-2 : ZMod m).val = m - 2`. -/
theorem zmod_val_neg_two {m : ℕ} (hm : 2 ≤ m) : (-2 : ZMod m).val = m - 2 := by
  rw [← zmod_natCast_sub_two hm, ZMod.val_natCast_of_lt (by omega)]

/-- For `2 ≤ m`, `(1 : ZMod m).val = 1`. -/
theorem zmod_val_one {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m).val = 1 := by
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]

/-- For `3 ≤ m`, `(2 : ZMod m).val = 2`. -/
theorem zmod_val_two {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m).val = 2 := by
  change ((2 : ℕ) : ZMod m).val = 2; rw [ZMod.val_natCast_of_lt (by omega)]

/-- For `1 ≤ m`, `x.val < m` for `x : ZMod m`. -/
theorem zmod_val_lt {m : ℕ} (hm : 1 ≤ m) (x : ZMod m) : x.val < m := by
  have : NeZero m := ⟨by omega⟩; exact ZMod.val_lt x

/-- For `1 ≤ m`, `1 ≤ x.val ↔ x ≠ 0` in `ZMod m`. -/
theorem zmod_one_le_val_iff {m : ℕ} (hm : 1 ≤ m) (x : ZMod m) : 1 ≤ x.val ↔ x ≠ 0 := by
  have : NeZero m := ⟨by omega⟩; rw [ne_eq, ← ZMod.val_eq_zero]; omega

/-- For `2 ≤ m`, `x.val ≤ m - 2 ↔ x ≠ -1` in `ZMod m`. -/
theorem zmod_val_le_sub_two_iff {m : ℕ} (hm : 2 ≤ m) (x : ZMod m) : x.val ≤ m - 2 ↔ x ≠ -1 := by
  have : NeZero m := ⟨by omega⟩; have := zmod_val_lt (by omega) x
  rw [ne_eq, ← (ZMod.val_injective m).eq_iff, zmod_val_neg_one (by omega)]; omega

/-- For `3 ≤ m`, `x.val ≤ m - 3 ↔ x ≠ -2 ∧ x ≠ -1` in `ZMod m`. -/
theorem zmod_val_le_sub_three_iff {m : ℕ} (hm : 3 ≤ m) (x : ZMod m) :
    x.val ≤ m - 3 ↔ x ≠ -2 ∧ x ≠ -1 := by
  have : NeZero m := ⟨by omega⟩; have := zmod_val_lt (by omega) x
  rw [ne_eq, ne_eq, ← (ZMod.val_injective m).eq_iff, ← (ZMod.val_injective m).eq_iff,
    zmod_val_neg_two (by omega), zmod_val_neg_one (by omega)]; omega

/-- For `3 ≤ m`, `2 ≤ x.val ↔ x ≠ 0 ∧ x ≠ 1` in `ZMod m`. -/
theorem zmod_two_le_val_iff {m : ℕ} (hm : 3 ≤ m) (x : ZMod m) : 2 ≤ x.val ↔ x ≠ 0 ∧ x ≠ 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [ne_eq, ne_eq, ← ZMod.val_eq_zero, ← (ZMod.val_injective m).eq_iff, zmod_val_one (by omega)]
  omega

private lemma ite_true_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun hc ↦ absurd h hc
private lemma ite_false_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun hc ↦ absurd hc h
private lemma nz6 {m : ℕ} (hm : 6 ≤ m) : NeZero m := ⟨by omega⟩
private lemma v0 {m : ℕ} : (0 : ZMod m).val = 0 := ZMod.val_zero
private lemma v1 {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m).val = 1 := zmod_val_one (by omega)
private lemma v2 {m : ℕ} (hm : 6 ≤ m) : (2 : ZMod m).val = 2 := zmod_val_two (by omega)
private lemma vN1 {m : ℕ} (hm : 6 ≤ m) : (-1 : ZMod m).val = m - 1 := zmod_val_neg_one (by omega)
private lemma vN2 {m : ℕ} (hm : 6 ≤ m) : (-2 : ZMod m).val = m - 2 := zmod_val_neg_two (by omega)
private lemma zne {m : ℕ} {a b : ZMod m} (h : a.val ≠ b.val) : a ≠ b :=
  fun e ↦ h (congrArg ZMod.val e)
private lemma z01 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ 1 := zne (by rw [v0, v1 hm]; omega)
private lemma z02 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ 2 := zne (by rw [v0, v2 hm]; omega)
private lemma z0n1 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ -1 := zne (by rw [v0, vN1 hm]; omega)
private lemma z0n2 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ -2 := zne (by rw [v0, vN2 hm]; omega)
private lemma z12 {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m) ≠ 2 := zne (by rw [v1 hm, v2 hm]; omega)
private lemma z1n1 {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m) ≠ -1 := zne (by rw [v1 hm, vN1 hm]; omega)
private lemma z1n2 {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m) ≠ -2 := zne (by rw [v1 hm, vN2 hm]; omega)
private lemma z2n1 {m : ℕ} (hm : 6 ≤ m) : (2 : ZMod m) ≠ -1 := zne (by rw [v2 hm, vN1 hm]; omega)
private lemma zn1n2 {m : ℕ} (hm : 6 ≤ m) : (-1 : ZMod m) ≠ -2 :=
  zne (by rw [vN1 hm, vN2 hm]; omega)

end ZModHelpers

/-! ### 2. Case I Color-0 Return Map (`routeER0CaseI`) -/

section RouteER0CaseI

/-- Closed-form Route E return map $R_0$ on $P_0$ in Case I ($m \equiv 0, 2 \pmod 6$). -/
def routeER0CaseI (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  if z = (0, 0) then (z.1 - 2, z.2)
  else if z = (1, -1) then (z.1 - 3, z.2 + 3)
  else if z = (-2, 0) then (z.1 - 2, z.2 + 2)
  else if z = (-1, 1) then (z.1 - 1, z.2)
  else if z.1 + z.2 = 1 ∧ z ≠ (1, 0) then (z.1 - 3, z.2 + 2)
  else if (z.2 = 0 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨ z = (0, -1) ∨ z = (-2, 1) then
    (z.1 - 1, z.2 + 1)
  else (z.1 - 2, z.2 + 1)

/-- Definitional unfolding of `routeER0CaseI`. -/
lemma routeER0CaseI_def (m : ℕ) (z : ZMod m × ZMod m) :
    routeER0CaseI m z = if z = (0, 0) then (z.1 - 2, z.2)
      else if z = (1, -1) then (z.1 - 3, z.2 + 3) else if z = (-2, 0) then (z.1 - 2, z.2 + 2)
      else if z = (-1, 1) then (z.1 - 1, z.2)
      else if z.1 + z.2 = 1 ∧ z ≠ (1, 0) then (z.1 - 3, z.2 + 2)
      else if (z.2 = 0 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨ z = (0, -1) ∨ z = (-2, 1) then
        (z.1 - 1, z.2 + 1)
      else (z.1 - 2, z.2 + 1) := by rfl

/-- Branch 1 of `routeER0CaseI` at `(0, 0)`. -/
@[simp] theorem routeER0CaseI_apply_zero_zero (m : ℕ) : routeER0CaseI m (0, 0) = (-2, 0) := by
  rw [routeER0CaseI_def, ite_true_eq rfl]; ext <;> simp
/-- Branch 2 of `routeER0CaseI` at `(1, -1)` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseI_apply_one_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseI m (1, -1) = (-2, 2) := by
  rw [routeER0CaseI_def, ite_false_eq (fun h ↦ z01 hm (congrArg Prod.fst h).symm),
    ite_true_eq rfl]; ext <;> ring
/-- Branch 3 of `routeER0CaseI` at `(-2, 0)` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseI_apply_neg_two_zero {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseI m (-2, 0) = (-4, 2) := by
  rw [routeER0CaseI_def, ite_false_eq (fun h ↦ z0n2 hm (congrArg Prod.fst h).symm),
    ite_false_eq (fun h ↦ z1n2 hm (congrArg Prod.fst h).symm), ite_true_eq rfl]; ext <;> ring
/-- Branch 4 of `routeER0CaseI` at `(-1, 1)` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseI_apply_neg_one_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseI m (-1, 1) = (-2, 1) := by
  rw [routeER0CaseI_def, ite_false_eq (fun h ↦ z0n1 hm (congrArg Prod.fst h).symm),
    ite_false_eq (fun h ↦ z1n1 hm (congrArg Prod.fst h).symm),
    ite_false_eq (fun h ↦ zn1n2 hm (congrArg Prod.fst h)), ite_true_eq rfl]; ext <;> ring

/-- Branch 5 of `routeER0CaseI` on `i + k = 1` away from `(1, 0)` for `6 ≤ m`. -/
theorem routeER0CaseI_apply_sum_one {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (hsum : z.1 + z.2 = 1) (hne : z ≠ (1, 0)) : routeER0CaseI m z = (z.1 - 3, z.2 + 2) := by
  rw [routeER0CaseI_def, ite_false_eq ?_, ite_false_eq ?_, ite_false_eq ?_, ite_false_eq ?_,
    ite_true_eq ⟨hsum, hne⟩]
  all_goals (rintro rfl; ring_nf at hsum; first | exact z01 hm hsum | exact z1n2 hm hsum.symm)

/-- Branch 6 of `routeER0CaseI` for `6 ≤ m`. -/
theorem routeER0CaseI_apply_branch6 {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.2 = 0 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨ z = (0, -1) ∨ z = (-2, 1)) :
    routeER0CaseI m z = (z.1 - 1, z.2 + 1) := by
  have := nz6 hm; rw [routeER0CaseI_def]; split_ifs with h1 h2 h3 h4 h5
  all_goals try exact rfl
  all_goals try (exfalso; rcases h with ⟨_, _, _⟩ | rfl | rfl <;>
    (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff,
      v0, v1 hm, vN1 hm, vN2 hm] at *; omega))
  · exfalso; rcases h5 with ⟨hsum, hne⟩; rcases h with ⟨hk, _, _⟩ | rfl | rfl
    · exact hne (Prod.ext (by rw [hk, add_zero] at hsum; exact hsum) hk)
    all_goals (ring_nf at hsum; exact z1n1 hm hsum.symm)

/-- Point `(0, -1)` in Branch 6 of `routeER0CaseI` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseI_apply_zero_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseI m (0, -1) = (-1, 0) := by
  rw [routeER0CaseI_apply_branch6 hm (.inr (.inl rfl))]; ext <;> ring
/-- Point `(-2, 1)` in Branch 6 of `routeER0CaseI` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseI_apply_neg_two_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseI m (-2, 1) = (-3, 2) := by
  rw [routeER0CaseI_apply_branch6 hm (.inr (.inr rfl))]; ext <;> ring

/-- Generic ("otherwise") branch of `routeER0CaseI`. -/
theorem routeER0CaseI_apply_generic {m : ℕ} {z : ZMod m × ZMod m}
    (h1 : z ≠ (0, 0)) (h2 : z ≠ (1, -1)) (h3 : z ≠ (-2, 0)) (h4 : z ≠ (-1, 1))
    (h5 : ¬(z.1 + z.2 = 1 ∧ z ≠ (1, 0)))
    (h6 : ¬((z.2 = 0 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨ z = (0, -1) ∨ z = (-2, 1))) :
    routeER0CaseI m z = (z.1 - 2, z.2 + 1) := by
  rw [routeER0CaseI_def, ite_false_eq h1, ite_false_eq h2, ite_false_eq h3, ite_false_eq h4,
    ite_false_eq h5, ite_false_eq h6]

end RouteER0CaseI

/-! ### 3. Case I Color-1 Return Map (`routeER1CaseI`) -/

section RouteER1CaseI

/-- Closed-form Route E return map $R_1$ on $P_0$ in Case I ($m \equiv 0, 2 \pmod 6$). -/
def routeER1CaseI (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  if (z.1 + z.2 = -1 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, 0) ∨ z = (-2, 0) ∨ z = (-1, -1) then (z.1 + 2, z.2)
  else if (z.1 = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 2) ∨ z = (1, -1) ∨ z = (-2, 1) then
    (z.1 + 1, z.2)
  else (z.1 + 1, z.2 + 1)

/-- Definitional unfolding of `routeER1CaseI`. -/
lemma routeER1CaseI_def (m : ℕ) (z : ZMod m × ZMod m) :
    routeER1CaseI m z =
      if (z.1 + z.2 = -1 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
          z = (0, 0) ∨ z = (-2, 0) ∨ z = (-1, -1) then (z.1 + 2, z.2)
      else if (z.1 = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 2) ∨ z = (1, -1) ∨ z = (-2, 1) then
        (z.1 + 1, z.2)
      else (z.1 + 1, z.2 + 1) := by rfl

/-- Branch 1 of `routeER1CaseI`. -/
theorem routeER1CaseI_apply_branch1 {m : ℕ} {z : ZMod m × ZMod m}
    (h : (z.1 + z.2 = -1 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, 0) ∨ z = (-2, 0) ∨ z = (-1, -1)) : routeER1CaseI m z = (z.1 + 2, z.2) := by
  rw [routeER1CaseI_def, ite_true_eq h]

/-- Point `(0, 0)` in Branch 1 of `routeER1CaseI`. -/
@[simp] theorem routeER1CaseI_apply_zero_zero (m : ℕ) : routeER1CaseI m (0, 0) = (2, 0) := by
  rw [routeER1CaseI_apply_branch1 (.inr (.inl rfl))]; ext <;> ring
/-- Point `(-2, 0)` in Branch 1 of `routeER1CaseI`. -/
@[simp] theorem routeER1CaseI_apply_neg_two_zero (m : ℕ) : routeER1CaseI m (-2, 0) = (0, 0) := by
  rw [routeER1CaseI_apply_branch1 (.inr (.inr (.inl rfl)))]; ext <;> ring
/-- Point `(-1, -1)` in Branch 1 of `routeER1CaseI`. -/
@[simp] theorem routeER1CaseI_apply_neg_one_neg_one (m : ℕ) :
    routeER1CaseI m (-1, -1) = (1, -1) := by
  rw [routeER1CaseI_apply_branch1 (.inr (.inr (.inr rfl)))]; ext <;> ring

/-- Branch 2 of `routeER1CaseI` for `6 ≤ m`. -/
theorem routeER1CaseI_apply_branch2 {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.1 = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 2) ∨ z = (1, -1) ∨ z = (-2, 1)) :
    routeER1CaseI m z = (z.1 + 1, z.2) := by
  have := nz6 hm; rw [routeER1CaseI_def, ite_false_eq ?_, ite_true_eq h]
  rintro (⟨hsum, hi1, hi2⟩ | rfl | rfl | rfl)
  · rcases h with ⟨hi, _, _⟩ | rfl | rfl
    · rw [hi, v0] at hi1; omega
    · ring_nf at hsum; exact z0n1 hm hsum
    · rw [vN2 hm] at hi2; omega
  all_goals (rcases h with ⟨_, hk1, _⟩ | hz | hz <;>
    simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff,
      v0, v1 hm, vN1 hm, vN2 hm] at * <;> omega)

/-- Point `(1, -1)` in Branch 2 of `routeER1CaseI` for `6 ≤ m`. -/
@[simp] theorem routeER1CaseI_apply_one_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeER1CaseI m (1, -1) = (2, -1) := by
  rw [routeER1CaseI_apply_branch2 hm (.inr (.inl rfl))]; ext <;> ring
/-- Point `(-2, 1)` in Branch 2 of `routeER1CaseI` for `6 ≤ m`. -/
@[simp] theorem routeER1CaseI_apply_neg_two_one {m : ℕ} (hm : 6 ≤ m) :
    routeER1CaseI m (-2, 1) = (-1, 1) := by
  rw [routeER1CaseI_apply_branch2 hm (.inr (.inr rfl))]; ext <;> ring

/-- Generic ("otherwise") branch of `routeER1CaseI`. -/
theorem routeER1CaseI_apply_generic {m : ℕ} {z : ZMod m × ZMod m}
    (h1 : ¬((z.1 + z.2 = -1 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, 0) ∨ z = (-2, 0) ∨ z = (-1, -1)))
    (h2 : ¬((z.1 = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 2) ∨ z = (1, -1) ∨ z = (-2, 1))) :
    routeER1CaseI m z = (z.1 + 1, z.2 + 1) := by
  rw [routeER1CaseI_def, ite_false_eq h1, ite_false_eq h2]

end RouteER1CaseI

/-! ### 4. Case II Color-0 Return Map (`routeER0CaseII`) -/

section RouteER0CaseII

/-- Closed-form Route E return map $R_0$ on $P_0$ in Case II ($m \equiv 4 \pmod 6$). -/
def routeER0CaseII (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  if z = (0, 0) then (z.1 - 2, z.2)
  else if z = (-1, 1) then (z.1 - 1, z.2)
  else if z = (1, -1) ∨ z = (2, -2) then (z.1 - 3, z.2 + 3)
  else if (z.1 = 1 ∧ z.2.val ≤ m - 3) ∨ z = (2, -1) ∨ z = (-2, 0) then (z.1 - 2, z.2 + 2)
  else if z.1 + z.2 = 1 ∧ z ≠ (1, 0) ∧ z ≠ (2, -1) then (z.1 - 3, z.2 + 2)
  else if (z.2 = 0 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, -1) ∨ z = (1, -2) ∨ z = (-2, 1) then (z.1 - 1, z.2 + 1)
  else (z.1 - 2, z.2 + 1)

/-- Definitional unfolding of `routeER0CaseII`. -/
lemma routeER0CaseII_def (m : ℕ) (z : ZMod m × ZMod m) :
    routeER0CaseII m z = if z = (0, 0) then (z.1 - 2, z.2)
      else if z = (-1, 1) then (z.1 - 1, z.2)
      else if z = (1, -1) ∨ z = (2, -2) then (z.1 - 3, z.2 + 3)
      else if (z.1 = 1 ∧ z.2.val ≤ m - 3) ∨ z = (2, -1) ∨ z = (-2, 0) then (z.1 - 2, z.2 + 2)
      else if z.1 + z.2 = 1 ∧ z ≠ (1, 0) ∧ z ≠ (2, -1) then (z.1 - 3, z.2 + 2)
      else if (z.2 = 0 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
          z = (0, -1) ∨ z = (1, -2) ∨ z = (-2, 1) then (z.1 - 1, z.2 + 1)
      else (z.1 - 2, z.2 + 1) := by rfl

/-- Branch 1 of `routeER0CaseII` at `(0, 0)`. -/
@[simp] theorem routeER0CaseII_apply_zero_zero (m : ℕ) : routeER0CaseII m (0, 0) = (-2, 0) := by
  rw [routeER0CaseII_def, ite_true_eq rfl]; ext <;> simp
/-- Branch 2 of `routeER0CaseII` at `(-1, 1)` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseII_apply_neg_one_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseII m (-1, 1) = (-2, 1) := by
  rw [routeER0CaseII_def, ite_false_eq (fun h ↦ z0n1 hm (congrArg Prod.fst h).symm),
    ite_true_eq rfl]; ext <;> ring

/-- Branch 3 of `routeER0CaseII` on `{(1, -1), (2, -2)}` for `6 ≤ m`. -/
theorem routeER0CaseII_apply_branch3 {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : z = (1, -1) ∨ z = (2, -2)) : routeER0CaseII m z = (z.1 - 3, z.2 + 3) := by
  have := nz6 hm; rw [routeER0CaseII_def, ite_false_eq ?_, ite_false_eq ?_, ite_true_eq h]
  all_goals (intro hz; rcases h with rfl | rfl <;>
    simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff,
      v0, v1 hm, v2 hm, vN1 hm, vN2 hm] at hz <;> omega)

/-- Point `(1, -1)` in Branch 3 of `routeER0CaseII` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseII_apply_one_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseII m (1, -1) = (-2, 2) := by
  rw [routeER0CaseII_apply_branch3 hm (.inl rfl)]; ext <;> ring
/-- Point `(2, -2)` in Branch 3 of `routeER0CaseII` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseII_apply_two_neg_two {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseII m (2, -2) = (-1, 1) := by
  rw [routeER0CaseII_apply_branch3 hm (.inr rfl)]; ext <;> ring

/-- Branch 4 of `routeER0CaseII` for `6 ≤ m`. -/
theorem routeER0CaseII_apply_branch4 {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.1 = 1 ∧ z.2.val ≤ m - 3) ∨ z = (2, -1) ∨ z = (-2, 0)) :
    routeER0CaseII m z = (z.1 - 2, z.2 + 2) := by
  have := nz6 hm
  rw [routeER0CaseII_def, ite_false_eq ?_, ite_false_eq ?_, ite_false_eq ?_, ite_true_eq h]
  all_goals rintro h'
  all_goals (rcases h with ⟨_, _⟩ | rfl | rfl <;> (try rcases h' with rfl | rfl) <;>
    simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff,
      v0, v1 hm, v2 hm, vN1 hm, vN2 hm] at * <;> omega)

/-- Point `(2, -1)` in Branch 4 of `routeER0CaseII` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseII_apply_two_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseII m (2, -1) = (0, 1) := by
  rw [routeER0CaseII_apply_branch4 hm (.inr (.inl rfl))]; ext <;> ring
/-- Point `(-2, 0)` in Branch 4 of `routeER0CaseII` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseII_apply_neg_two_zero {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseII m (-2, 0) = (-4, 2) := by
  rw [routeER0CaseII_apply_branch4 hm (.inr (.inr rfl))]; ext <;> ring

/-- Branch 5 of `routeER0CaseII` on `i + k = 1` away from `{(1, 0), (2, -1)}` for `6 ≤ m`. -/
theorem routeER0CaseII_apply_sum_one {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (hsum : z.1 + z.2 = 1) (hne1 : z ≠ (1, 0)) (hne2 : z ≠ (2, -1)) :
    routeER0CaseII m z = (z.1 - 3, z.2 + 2) := by
  rw [routeER0CaseII_def,
    ite_false_eq (by rintro rfl; simp only [add_zero] at hsum; exact z01 hm hsum),
    ite_false_eq (by rintro rfl; ring_nf at hsum; exact z01 hm hsum),
    ite_false_eq (by rintro (rfl | rfl) <;> (ring_nf at hsum; exact z01 hm hsum)),
    ite_false_eq (by
      rintro (⟨hi, _⟩ | rfl | rfl)
      exacts [hne1 (Prod.ext hi (by rw [hi] at hsum; simpa using hsum)),
        hne2 rfl, z1n2 hm (by ring_nf at hsum; exact hsum.symm)]),
    ite_true_eq ⟨hsum, hne1, hne2⟩]

/-- Branch 6 of `routeER0CaseII` for `6 ≤ m`. -/
theorem routeER0CaseII_apply_branch6 {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.2 = 0 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, -1) ∨ z = (1, -2) ∨ z = (-2, 1)) :
    routeER0CaseII m z = (z.1 - 1, z.2 + 1) := by
  have := nz6 hm; rw [routeER0CaseII_def]; split_ifs with h1 h2 h3 h4 h5
  all_goals try exact rfl
  all_goals try (exfalso; rcases h with ⟨_, _, _⟩ | rfl | rfl | rfl <;>
    (try rcases h3 with rfl | rfl) <;> (try rcases h4 with ⟨_, _⟩ | rfl | rfl) <;>
    (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff,
      v0, v1 hm, v2 hm, vN1 hm, vN2 hm] at *; omega))
  · exfalso; rcases h5 with ⟨hsum, _, _⟩
    rcases h with ⟨hk, hi1, _⟩ | rfl | rfl | rfl
    · rw [hk, add_zero] at hsum; rw [hsum, v1 hm] at hi1; omega
    all_goals (ring_nf at hsum; exact z1n1 hm hsum.symm)

/-- Point `(0, -1)` in Branch 6 of `routeER0CaseII` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseII_apply_zero_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseII m (0, -1) = (-1, 0) := by
  rw [routeER0CaseII_apply_branch6 hm (.inr (.inl rfl))]; ext <;> ring
/-- Point `(1, -2)` in Branch 6 of `routeER0CaseII` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseII_apply_one_neg_two {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseII m (1, -2) = (0, -1) := by
  rw [routeER0CaseII_apply_branch6 hm (.inr (.inr (.inl rfl)))]; ext <;> ring
/-- Point `(-2, 1)` in Branch 6 of `routeER0CaseII` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseII_apply_neg_two_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseII m (-2, 1) = (-3, 2) := by
  rw [routeER0CaseII_apply_branch6 hm (.inr (.inr (.inr rfl)))]; ext <;> ring

/-- Generic ("otherwise") branch of `routeER0CaseII`. -/
theorem routeER0CaseII_apply_generic {m : ℕ} {z : ZMod m × ZMod m}
    (h1 : z ≠ (0, 0)) (h2 : z ≠ (-1, 1)) (h3 : ¬(z = (1, -1) ∨ z = (2, -2)))
    (h4 : ¬((z.1 = 1 ∧ z.2.val ≤ m - 3) ∨ z = (2, -1) ∨ z = (-2, 0)))
    (h5 : ¬(z.1 + z.2 = 1 ∧ z ≠ (1, 0) ∧ z ≠ (2, -1)))
    (h6 : ¬((z.2 = 0 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, -1) ∨ z = (1, -2) ∨ z = (-2, 1))) :
    routeER0CaseII m z = (z.1 - 2, z.2 + 1) := by
  rw [routeER0CaseII_def, ite_false_eq h1, ite_false_eq h2, ite_false_eq h3, ite_false_eq h4,
    ite_false_eq h5, ite_false_eq h6]

end RouteER0CaseII

/-! ### 5. Case II Color-1 Return Map (`routeER1CaseII`) -/

section RouteER1CaseII

/-- Closed-form Route E return map $R_1$ on $P_0$ in Case II ($m \equiv 4 \pmod 6$). -/
def routeER1CaseII (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  if (z.1 + z.2 = -1 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, 0) ∨ z = (1, 0) ∨ z = (-2, 0) ∨ z = (-1, -1) then (z.1 + 2, z.2)
  else if (z.1 = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 2) ∨
      (z.1 = 1 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 1) ∨
      z = (2, -2) ∨ z = (2, -1) ∨ z = (-2, 1) then (z.1 + 1, z.2)
  else (z.1 + 1, z.2 + 1)

/-- Definitional unfolding of `routeER1CaseII`. -/
lemma routeER1CaseII_def (m : ℕ) (z : ZMod m × ZMod m) :
    routeER1CaseII m z =
      if (z.1 + z.2 = -1 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
          z = (0, 0) ∨ z = (1, 0) ∨ z = (-2, 0) ∨ z = (-1, -1) then (z.1 + 2, z.2)
      else if (z.1 = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 2) ∨
          (z.1 = 1 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 1) ∨
          z = (2, -2) ∨ z = (2, -1) ∨ z = (-2, 1) then (z.1 + 1, z.2)
      else (z.1 + 1, z.2 + 1) := by rfl

/-- Branch 1 of `routeER1CaseII`. -/
theorem routeER1CaseII_apply_branch1 {m : ℕ} {z : ZMod m × ZMod m}
    (h : (z.1 + z.2 = -1 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, 0) ∨ z = (1, 0) ∨ z = (-2, 0) ∨ z = (-1, -1)) :
    routeER1CaseII m z = (z.1 + 2, z.2) := by rw [routeER1CaseII_def, ite_true_eq h]

/-- Point `(0, 0)` in Branch 1 of `routeER1CaseII`. -/
@[simp] theorem routeER1CaseII_apply_zero_zero (m : ℕ) : routeER1CaseII m (0, 0) = (2, 0) := by
  rw [routeER1CaseII_apply_branch1 (.inr (.inl rfl))]; ext <;> ring
/-- Point `(1, 0)` in Branch 1 of `routeER1CaseII`. -/
@[simp] theorem routeER1CaseII_apply_one_zero (m : ℕ) : routeER1CaseII m (1, 0) = (3, 0) := by
  rw [routeER1CaseII_apply_branch1 (.inr (.inr (.inl rfl)))]; ext <;> ring
/-- Point `(-2, 0)` in Branch 1 of `routeER1CaseII`. -/
@[simp] theorem routeER1CaseII_apply_neg_two_zero (m : ℕ) : routeER1CaseII m (-2, 0) = (0, 0) := by
  rw [routeER1CaseII_apply_branch1 (.inr (.inr (.inr (.inl rfl))))]; ext <;> ring
/-- Point `(-1, -1)` in Branch 1 of `routeER1CaseII`. -/
@[simp] theorem routeER1CaseII_apply_neg_one_neg_one (m : ℕ) :
    routeER1CaseII m (-1, -1) = (1, -1) := by
  rw [routeER1CaseII_apply_branch1 (.inr (.inr (.inr (.inr rfl))))]; ext <;> ring

/-- Branch 2 of `routeER1CaseII` for `6 ≤ m`. -/
theorem routeER1CaseII_apply_branch2 {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.1 = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 2) ∨
      (z.1 = 1 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 1) ∨
      z = (2, -2) ∨ z = (2, -1) ∨ z = (-2, 1)) :
    routeER1CaseII m z = (z.1 + 1, z.2) := by
  have := nz6 hm; rw [routeER1CaseII_def, ite_false_eq ?_, ite_true_eq h]
  rintro (⟨hsum, hi1, hi2⟩ | rfl | rfl | rfl | rfl)
  · rcases h with ⟨hi, _, _⟩ | ⟨hi, _, _⟩ | rfl | rfl | rfl
    · rw [hi, v0] at hi1; omega
    · rw [hi, v1 hm] at hi1; omega
    · ring_nf at hsum; exact z0n1 hm hsum
    · ring_nf at hsum; exact z1n1 hm hsum
    · rw [vN2 hm] at hi2; omega
  all_goals (rcases h with ⟨_, hk1, _⟩ | ⟨_, hk1, _⟩ | hz | hz | hz <;>
    simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff,
      v0, v1 hm, v2 hm, vN1 hm, vN2 hm] at * <;> omega)

/-- Segment `i = 1`, `k ≠ 0` of Branch 2 of `routeER1CaseII` for `6 ≤ m`. -/
theorem routeER1CaseII_apply_i_one {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (hi : z.1 = 1) (hk : z.2 ≠ 0) : routeER1CaseII m z = (z.1 + 1, z.2) :=
  routeER1CaseII_apply_branch2 hm (.inr (.inl ⟨hi,
    (zmod_one_le_val_iff (by omega) z.2).mpr hk, Nat.le_pred_of_lt (zmod_val_lt (by omega) z.2)⟩))

/-- Point `(2, -2)` in Branch 2 of `routeER1CaseII` for `6 ≤ m`. -/
@[simp] theorem routeER1CaseII_apply_two_neg_two {m : ℕ} (hm : 6 ≤ m) :
    routeER1CaseII m (2, -2) = (3, -2) := by
  rw [routeER1CaseII_apply_branch2 hm (.inr (.inr (.inl rfl)))]; ext <;> ring
/-- Point `(2, -1)` in Branch 2 of `routeER1CaseII` for `6 ≤ m`. -/
@[simp] theorem routeER1CaseII_apply_two_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeER1CaseII m (2, -1) = (3, -1) := by
  rw [routeER1CaseII_apply_branch2 hm (.inr (.inr (.inr (.inl rfl))))]; ext <;> ring
/-- Point `(-2, 1)` in Branch 2 of `routeER1CaseII` for `6 ≤ m`. -/
@[simp] theorem routeER1CaseII_apply_neg_two_one {m : ℕ} (hm : 6 ≤ m) :
    routeER1CaseII m (-2, 1) = (-1, 1) := by
  rw [routeER1CaseII_apply_branch2 hm (.inr (.inr (.inr (.inr rfl))))]; ext <;> ring

/-- Generic ("otherwise") branch of `routeER1CaseII`. -/
theorem routeER1CaseII_apply_generic {m : ℕ} {z : ZMod m × ZMod m}
    (h1 : ¬((z.1 + z.2 = -1 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, 0) ∨ z = (1, 0) ∨ z = (-2, 0) ∨ z = (-1, -1)))
    (h2 : ¬((z.1 = 0 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 2) ∨
      (z.1 = 1 ∧ 1 ≤ z.2.val ∧ z.2.val ≤ m - 1) ∨
      z = (2, -2) ∨ z = (2, -1) ∨ z = (-2, 1))) :
    routeER1CaseII m z = (z.1 + 1, z.2 + 1) := by
  rw [routeER1CaseII_def, ite_false_eq h1, ite_false_eq h2]

end RouteER1CaseII

/-! ### 6. Uniform Color-2 Return Map (`routeER2Formula`) -/

section RouteER2Formula

/-- Closed-form Route E return map $R_2$ on $P_0$ (uniform for all even $m \ge 6$). -/
def routeER2Formula (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  if z = (2, 0) then (z.1 + 1, z.2 - 3)
  else if z.1 + z.2 = 1 ∧ z ≠ (1, 0) ∧ z ≠ (-1, 2) then (z.1 + 2, z.2 - 3)
  else if (z.1 + z.2 = -1 ∧ z.1 ≠ -1) ∨ z = (-1, -1) then (z.1, z.2 - 1)
  else if (z.2 = 0 ∧ z.1 ≠ 0 ∧ z.1 ≠ 2 ∧ z.1 ≠ -1) ∨ z = (-1, 1) then (z.1, z.2 - 2)
  else if (z.1 = -1 ∧ z.2 ≠ 1 ∧ z.2 ≠ -1) ∨ z = (0, 0) then (z.1 + 1, z.2 - 1)
  else (z.1 + 1, z.2 - 2)

/-- Definitional unfolding of `routeER2Formula`. -/
lemma routeER2Formula_def (m : ℕ) (z : ZMod m × ZMod m) :
    routeER2Formula m z = if z = (2, 0) then (z.1 + 1, z.2 - 3)
      else if z.1 + z.2 = 1 ∧ z ≠ (1, 0) ∧ z ≠ (-1, 2) then (z.1 + 2, z.2 - 3)
      else if (z.1 + z.2 = -1 ∧ z.1 ≠ -1) ∨ z = (-1, -1) then (z.1, z.2 - 1)
      else if (z.2 = 0 ∧ z.1 ≠ 0 ∧ z.1 ≠ 2 ∧ z.1 ≠ -1) ∨ z = (-1, 1) then (z.1, z.2 - 2)
      else if (z.1 = -1 ∧ z.2 ≠ 1 ∧ z.2 ≠ -1) ∨ z = (0, 0) then (z.1 + 1, z.2 - 1)
      else (z.1 + 1, z.2 - 2) := by rfl

/-- Branch 1 of `routeER2Formula` at `(2, 0)`. -/
@[simp] theorem routeER2Formula_apply_two_zero (m : ℕ) : routeER2Formula m (2, 0) = (3, -3) := by
  rw [routeER2Formula_def, ite_true_eq rfl]; ext <;> ring

/-- Branch 2 of `routeER2Formula` on `i + k = 1` away from `{(1, 0), (-1, 2)}` for `6 ≤ m`. -/
theorem routeER2Formula_apply_sum_one {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (hsum : z.1 + z.2 = 1) (hne1 : z ≠ (1, 0)) (hne2 : z ≠ (-1, 2)) :
    routeER2Formula m z = (z.1 + 2, z.2 - 3) := by
  rw [routeER2Formula_def, ite_false_eq (by rintro rfl; ring_nf at hsum; exact z12 hm hsum.symm),
    ite_true_eq ⟨hsum, hne1, hne2⟩]

/-- Branch 3 of `routeER2Formula` for `6 ≤ m`. -/
theorem routeER2Formula_apply_branch3 {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.1 + z.2 = -1 ∧ z.1 ≠ -1) ∨ z = (-1, -1)) :
    routeER2Formula m z = (z.1, z.2 - 1) := by
  rw [routeER2Formula_def,
    ite_false_eq (by
      rintro rfl; rcases h with ⟨hs, _⟩ | hz
      exacts [z2n1 hm (by ring_nf at hs; exact hs), z2n1 hm (congrArg Prod.fst hz)]),
    ite_false_eq (by
      rintro ⟨hs, _, _⟩; rcases h with ⟨hn, _⟩ | rfl
      exacts [z1n1 hm (hs.symm.trans hn), z1n2 hm (by ring_nf at hs; exact hs.symm)]),
    ite_true_eq h]

/-- Point `(-1, -1)` in Branch 3 of `routeER2Formula` for `6 ≤ m`. -/
@[simp] theorem routeER2Formula_apply_neg_one_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeER2Formula m (-1, -1) = (-1, -2) := by
  rw [routeER2Formula_apply_branch3 hm (.inr rfl)]; ext <;> ring

/-- Branch 4 of `routeER2Formula` for `6 ≤ m`. -/
theorem routeER2Formula_apply_branch4 {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.2 = 0 ∧ z.1 ≠ 0 ∧ z.1 ≠ 2 ∧ z.1 ≠ -1) ∨ z = (-1, 1)) :
    routeER2Formula m z = (z.1, z.2 - 2) := by
  rw [routeER2Formula_def,
    ite_false_eq (by
      rintro rfl; rcases h with ⟨_, _, hi2, _⟩ | hz
      exacts [hi2 rfl, z2n1 hm (congrArg Prod.fst hz)]),
    ite_false_eq (by
      rintro ⟨hs, hn1, _⟩; rcases h with ⟨hk, _, _, _⟩ | rfl
      exacts [hn1 (Prod.ext (by rw [hk, add_zero] at hs; exact hs) hk),
        z01 hm (by ring_nf at hs; exact hs)]),
    ite_false_eq (by
      rintro (⟨hs, hi⟩ | rfl) <;> rcases h with ⟨hk, _, _, hn⟩ | hz
      exacts [hn (by rw [hk, add_zero] at hs; exact hs),
        (by rw [hz] at hi; exact hi rfl), z0n1 hm hk.symm, z1n1 hm (congrArg Prod.snd hz).symm]),
    ite_true_eq h]

/-- Point `(-1, 1)` in Branch 4 of `routeER2Formula` for `6 ≤ m`. -/
@[simp] theorem routeER2Formula_apply_neg_one_one {m : ℕ} (hm : 6 ≤ m) :
    routeER2Formula m (-1, 1) = (-1, -1) := by
  rw [routeER2Formula_apply_branch4 hm (.inr rfl)]; ext <;> ring

/-- Branch 5 of `routeER2Formula` for `6 ≤ m`. -/
theorem routeER2Formula_apply_branch5 {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.1 = -1 ∧ z.2 ≠ 1 ∧ z.2 ≠ -1) ∨ z = (0, 0)) :
    routeER2Formula m z = (z.1 + 1, z.2 - 1) := by
  rw [routeER2Formula_def]; split_ifs with h1 h2 h3 h4
  · exfalso; rcases h with ⟨hi, _, _⟩ | hz
    exacts [z2n1 hm (by rw [← hi, h1]), z02 hm (congrArg Prod.fst (hz.symm.trans h1))]
  · exfalso; rcases h2 with ⟨hs, _, hn2⟩; rcases h with ⟨hi, _, _⟩ | rfl
    exacts [hn2 (Prod.ext hi (by rw [hi] at hs; rw [eq_sub_of_add_eq' hs]; ring)),
      z01 hm (by ring_nf at hs; exact hs)]
  · exfalso; rcases h3 with ⟨hs, hi⟩ | rfl <;> rcases h with ⟨h1, _, h3⟩ | hz
    exacts [hi h1, z0n1 hm (by rw [hz] at hs; ring_nf at hs; exact hs),
      h3 rfl, z0n1 hm (congrArg Prod.fst hz).symm]
  · exfalso; rcases h4 with ⟨_, hi0, _, hn1⟩ | rfl <;> rcases h with ⟨h1, h2, _⟩ | hz
    exacts [hn1 h1, (by rw [hz] at hi0; exact hi0 rfl),
      h2 rfl, z0n1 hm (congrArg Prod.fst hz).symm]
  · rfl

/-- Point `(0, 0)` in Branch 5 of `routeER2Formula` for `6 ≤ m`. -/
@[simp] theorem routeER2Formula_apply_zero_zero {m : ℕ} (hm : 6 ≤ m) :
    routeER2Formula m (0, 0) = (1, -1) := by
  rw [routeER2Formula_apply_branch5 hm (.inr rfl)]; ext <;> ring

/-- Generic ("otherwise") branch of `routeER2Formula`. -/
theorem routeER2Formula_apply_generic {m : ℕ} {z : ZMod m × ZMod m}
    (h1 : z ≠ (2, 0)) (h2 : ¬(z.1 + z.2 = 1 ∧ z ≠ (1, 0) ∧ z ≠ (-1, 2)))
    (h3 : ¬((z.1 + z.2 = -1 ∧ z.1 ≠ -1) ∨ z = (-1, -1)))
    (h4 : ¬((z.2 = 0 ∧ z.1 ≠ 0 ∧ z.1 ≠ 2 ∧ z.1 ≠ -1) ∨ z = (-1, 1)))
    (h5 : ¬((z.1 = -1 ∧ z.2 ≠ 1 ∧ z.2 ≠ -1) ∨ z = (0, 0))) :
    routeER2Formula m z = (z.1 + 1, z.2 - 2) := by
  rw [routeER2Formula_def, ite_false_eq h1, ite_false_eq h2, ite_false_eq h3, ite_false_eq h4,
    ite_false_eq h5]

end RouteER2Formula

/-! ### 7. Bulk Coordinate Transformations -/

section BulkCoords

/-- Linear bulk coordinate equivalence $\Phi_1(i, k) = (i - k, k)$ for color 1. -/
def routeEPhi1 (m : ℕ) : (ZMod m × ZMod m) ≃ (ZMod m × ZMod m) where
  toFun z := (z.1 - z.2, z.2)
  invFun w := (w.1 + w.2, w.2)
  left_inv z := by ext <;> ring
  right_inv w := by ext <;> ring
/-- Forward evaluation of `routeEPhi1`. -/
@[simp] theorem routeEPhi1_apply (m : ℕ) (z : ZMod m × ZMod m) :
    routeEPhi1 m z = (z.1 - z.2, z.2) := by rfl
/-- Inverse evaluation of `routeEPhi1`. -/
@[simp] theorem routeEPhi1_symm_apply (m : ℕ) (w : ZMod m × ZMod m) :
    (routeEPhi1 m).symm w = (w.1 + w.2, w.2) := by rfl

/-- Linear bulk coordinate equivalence $\Phi_2(i, k) = (2i + k, -i - k)$ for color 2. -/
def routeEPhi2 (m : ℕ) : (ZMod m × ZMod m) ≃ (ZMod m × ZMod m) where
  toFun z := (2 * z.1 + z.2, -z.1 - z.2)
  invFun w := (w.1 + w.2, -w.1 - 2 * w.2)
  left_inv z := by ext <;> ring
  right_inv w := by ext <;> ring
/-- Forward evaluation of `routeEPhi2`. -/
@[simp] theorem routeEPhi2_apply (m : ℕ) (z : ZMod m × ZMod m) :
    routeEPhi2 m z = (2 * z.1 + z.2, -z.1 - z.2) := by rfl
/-- Inverse evaluation of `routeEPhi2`. -/
@[simp] theorem routeEPhi2_symm_apply (m : ℕ) (w : ZMod m × ZMod m) :
    (routeEPhi2 m).symm w = (w.1 + w.2, -w.1 - 2 * w.2) := by rfl

/-- Linear bulk coordinate equivalence $\Phi_0(i, k) = (i + 2k, k)$ for color 0. -/
def routeEPhi0 (m : ℕ) : (ZMod m × ZMod m) ≃ (ZMod m × ZMod m) where
  toFun z := (z.1 + 2 * z.2, z.2)
  invFun w := (w.1 - 2 * w.2, w.2)
  left_inv z := by ext <;> ring
  right_inv w := by ext <;> ring
/-- Forward evaluation of `routeEPhi0`. -/
@[simp] theorem routeEPhi0_apply (m : ℕ) (z : ZMod m × ZMod m) :
    routeEPhi0 m z = (z.1 + 2 * z.2, z.2) := by rfl
/-- Inverse evaluation of `routeEPhi0`. -/
@[simp] theorem routeEPhi0_symm_apply (m : ℕ) (w : ZMod m × ZMod m) :
    (routeEPhi0 m).symm w = (w.1 - 2 * w.2, w.2) := by rfl

/-- Color-indexed linear bulk coordinate equivalence $\Phi_c$ on $(\mathbb{Z}_m)^2$. -/
def routeEPhi (c : Fin 3) (m : ℕ) : (ZMod m × ZMod m) ≃ (ZMod m × ZMod m) :=
  match c.val with | 0 => routeEPhi0 m | 1 => routeEPhi1 m | _ => routeEPhi2 m
/-- Color 0 of `routeEPhi` is `routeEPhi0`. -/
@[simp] theorem routeEPhi_zero (m : ℕ) : routeEPhi 0 m = routeEPhi0 m := by rfl
/-- Color 1 of `routeEPhi` is `routeEPhi1`. -/
@[simp] theorem routeEPhi_one (m : ℕ) : routeEPhi 1 m = routeEPhi1 m := by rfl
/-- Color 2 of `routeEPhi` is `routeEPhi2`. -/
@[simp] theorem routeEPhi_two (m : ℕ) : routeEPhi 2 m = routeEPhi2 m := by rfl

/-- Bulk move vector $b_c$: $b_0 = (-2, 1)$, $b_1 = (1, 1)$, $b_2 = (1, -2)$. -/
def routeEBulkVec (c : Fin 3) (m : ℕ) : ZMod m × ZMod m :=
  match c.val with | 0 => (-2, 1) | 1 => (1, 1) | _ => (1, -2)
/-- Color 0 bulk vector is `(-2, 1)`. -/
@[simp] theorem routeEBulkVec_zero (m : ℕ) : routeEBulkVec 0 m = (-2, 1) := by rfl
/-- Color 1 bulk vector is `(1, 1)`. -/
@[simp] theorem routeEBulkVec_one (m : ℕ) : routeEBulkVec 1 m = (1, 1) := by rfl
/-- Color 2 bulk vector is `(1, -2)`. -/
@[simp] theorem routeEBulkVec_two (m : ℕ) : routeEBulkVec 2 m = (1, -2) := by rfl

/-- `routeEPhi c m` is additive for every color `c : Fin 3`. -/
theorem routeEPhi_add (c : Fin 3) (m : ℕ) (z w : ZMod m × ZMod m) :
    routeEPhi c m (z + w) = routeEPhi c m z + routeEPhi c m w := by
  fin_cases c
  · ext <;> simp; ring
  · ext <;> simp; ring
  · ext <;> simp <;> ring

/-- Bulk-coordinate clock shift for color 1: `Φ₁(z + (1, 1)) = Φ₁(z) + (0, 1)`. -/
theorem routeEPhi1_add_bulkVec (m : ℕ) (z : ZMod m × ZMod m) :
    routeEPhi1 m (z + (1, 1)) = routeEPhi1 m z + (0, 1) := by ext <;> simp
/-- Tuple form of `routeEPhi1_add_bulkVec`. -/
theorem routeEPhi1_apply_bulk (m : ℕ) (z : ZMod m × ZMod m) :
    routeEPhi1 m (z.1 + 1, z.2 + 1) = ((routeEPhi1 m z).1, (routeEPhi1 m z).2 + 1) := by
  ext <;> simp

/-- Bulk-coordinate clock shift for color 2: `Φ₂(z + (1, -2)) = Φ₂(z) + (0, 1)`. -/
theorem routeEPhi2_add_bulkVec (m : ℕ) (z : ZMod m × ZMod m) :
    routeEPhi2 m (z + (1, -2)) = routeEPhi2 m z + (0, 1) := by ext <;> simp <;> ring
/-- Tuple form of `routeEPhi2_add_bulkVec`. -/
theorem routeEPhi2_apply_bulk (m : ℕ) (z : ZMod m × ZMod m) :
    routeEPhi2 m (z.1 + 1, z.2 - 2) = ((routeEPhi2 m z).1, (routeEPhi2 m z).2 + 1) := by
  ext <;> simp <;> ring

/-- Bulk-coordinate clock shift for color 0: `Φ₀(z + (-2, 1)) = Φ₀(z) + (0, 1)`. -/
theorem routeEPhi0_add_bulkVec (m : ℕ) (z : ZMod m × ZMod m) :
    routeEPhi0 m (z + (-2, 1)) = routeEPhi0 m z + (0, 1) := by ext <;> simp; ring
/-- Tuple form of `routeEPhi0_add_bulkVec`. -/
theorem routeEPhi0_apply_bulk (m : ℕ) (z : ZMod m × ZMod m) :
    routeEPhi0 m (z.1 - 2, z.2 + 1) = ((routeEPhi0 m z).1, (routeEPhi0 m z).2 + 1) := by
  ext <;> simp; ring

/-- Unified bulk-coordinate clock shift across colors `c : Fin 3`. -/
theorem routeEPhi_add_bulkVec (c : Fin 3) (m : ℕ) (z : ZMod m × ZMod m) :
    routeEPhi c m (z + routeEBulkVec c m) = routeEPhi c m z + (0, 1) := by
  fin_cases c
  · exact routeEPhi0_add_bulkVec m z
  · exact routeEPhi1_add_bulkVec m z
  · exact routeEPhi2_add_bulkVec m z

/-- Conjugated form of `routeEPhi_add_bulkVec`. -/
theorem routeEPhi_conj_add_bulkVec (c : Fin 3) (m : ℕ) (w : ZMod m × ZMod m) :
    routeEPhi c m ((routeEPhi c m).symm w + routeEBulkVec c m) = (w.1, w.2 + 1) := by
  rw [routeEPhi_add_bulkVec, Equiv.apply_symm_apply]; ext <;> simp

end BulkCoords

end Papers.arxiv_2603_24708
