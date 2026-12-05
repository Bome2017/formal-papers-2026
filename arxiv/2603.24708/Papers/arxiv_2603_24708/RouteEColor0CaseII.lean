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
# Route E Color 0 Case II Return Map and First-Return Data

Formalizes Appendix C.4.2 (`\label{app:routeE-cycle}`, Color 0 Case II) of SangHyun Park,
*"Hamilton decompositions of the directed 3-torus: a return-map and odometer view"*
(`arXiv:2603.24708`), under standard Lean axioms:

1. **Bulk-coordinate form of $R_0$**:
   `routeER0CaseIIXY`, its branch evaluation lemmas, and the exact conjugation identity
   `routeER0CaseIIXY_conj` relating `routeER0CaseII` to `routeER0CaseIIXY` via `routeEPhi0` for
   all `6 ≤ m` (in particular whenever `6 ≤ m`, `Even m`, and `m % 6 = 4`).
2. **First-return map and return times on $L_0$**:
   `routeET0CaseII`, `routeERho0CaseII`, branch evaluation lemmas, `routeER0CaseIIXY_firstReturn`,
   return-time sum `sum_routeERho0CaseII` (`= m ^ 2`), and the lane single-cycle reduction
   `routeER0CaseII_isSingleCycle_of_lane` for even `10 ≤ m`.

## Main declarations

- `Papers.arxiv_2603_24708.routeER0CaseIIXY`, `routeER0CaseIIXY_conj`
- `Papers.arxiv_2603_24708.routeET0CaseII`, `routeERho0CaseII`, `routeER0CaseIIXY_firstReturn`,
  `sum_routeERho0CaseII`, `routeER0CaseII_isSingleCycle_of_lane`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Lemma `\label{lem:R0-caseII-xy}`: `routeER0CaseIIXY`, `routeER0CaseIIXY_conj`.
  - Proposition `\label{prop:R0-caseII-data}`: `routeET0CaseII`, `routeERho0CaseII`,
    `routeER0CaseIIXY_firstReturn`, `sum_routeERho0CaseII`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_24708

/-! ### 1. `ZMod` and Branch Helpers -/

section Helpers

private lemma ite_true_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun hc ↦ absurd h hc
private lemma ite_false_eq {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun hc ↦ absurd hc h
private lemma nz6 {m : ℕ} (hm : 6 ≤ m) : NeZero m := ⟨by omega⟩
private lemma v0 {m : ℕ} : (0 : ZMod m).val = 0 := ZMod.val_zero
private lemma v1 {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m).val = 1 := zmod_val_one (by omega)
private lemma v2 {m : ℕ} (hm : 6 ≤ m) : (2 : ZMod m).val = 2 := zmod_val_two (by omega)
private lemma v3 {m : ℕ} (hm : 6 ≤ m) : (3 : ZMod m).val = 3 := by
  change ((3 : ℕ) : ZMod m).val = 3; rw [ZMod.val_natCast_of_lt (by omega)]
private lemma vN1 {m : ℕ} (hm : 6 ≤ m) : (-1 : ZMod m).val = m - 1 := zmod_val_neg_one (by omega)
private lemma vN2 {m : ℕ} (hm : 6 ≤ m) : (-2 : ZMod m).val = m - 2 := zmod_val_neg_two (by omega)

private lemma zmod_natCast_sub_k {m k : ℕ} (hk : k ≤ m) :
    ((m - k : ℕ) : ZMod m) = -(k : ZMod m) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← Nat.cast_add, Nat.sub_add_cancel hk, ZMod.natCast_self]

private lemma zmod_val_neg_k {m k : ℕ} (hk0 : 0 < k) (hkm : k ≤ m) :
    (-(k : ZMod m)).val = m - k := by
  rw [← zmod_natCast_sub_k hkm, ZMod.val_natCast_of_lt (by omega)]

private lemma zmod_eq_neg_k {m k : ℕ} [NeZero m] {x : ZMod m} (hk : k ≤ m) (h : x.val = m - k) :
    x = -(k : ZMod m) := by
  rw [← ZMod.natCast_zmod_val x, h, zmod_natCast_sub_k hk]

private lemma vN3 {m : ℕ} (hm : 6 ≤ m) : (-3 : ZMod m).val = m - 3 := by
  simpa using zmod_val_neg_k (m := m) (k := 3) (by omega) (by omega)
private lemma vN4 {m : ℕ} (hm : 6 ≤ m) : (-4 : ZMod m).val = m - 4 := by
  simpa using zmod_val_neg_k (m := m) (k := 4) (by omega) (by omega)
private lemma vN5 {m : ℕ} (hm : 6 ≤ m) : (-5 : ZMod m).val = m - 5 := by
  simpa using zmod_val_neg_k (m := m) (k := 5) (by omega) (by omega)
private lemma vN6 {m : ℕ} (hm : 7 ≤ m) : (-6 : ZMod m).val = m - 6 := by
  simpa using zmod_val_neg_k (m := m) (k := 6) (by omega) (by omega)

private lemma zne {m : ℕ} {a b : ZMod m} (h : a.val ≠ b.val) : a ≠ b :=
  fun e ↦ h (congrArg ZMod.val e)
private lemma z01 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ 1 := zne (by rw [v0, v1 hm]; omega)
private lemma z02 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ 2 := zne (by rw [v0, v2 hm]; omega)
private lemma z0n1 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ -1 := zne (by rw [v0, vN1 hm]; omega)
private lemma z1n1 {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m) ≠ -1 := zne (by rw [v1 hm, vN1 hm]; omega)
private lemma z1n2 {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m) ≠ -2 := zne (by rw [v1 hm, vN2 hm]; omega)
private lemma zn20 {m : ℕ} (hm : 6 ≤ m) : (-2 : ZMod m) ≠ 0 := zne (by rw [vN2 hm, v0]; omega)
private lemma zn21 {m : ℕ} (hm : 6 ≤ m) : (-2 : ZMod m) ≠ 1 := zne (by rw [vN2 hm, v1 hm]; omega)

end Helpers

/-! ### 2. Bulk-Coordinate Return Map -/

section RouteER0CaseIIXY

/-- Color 0 Case II return map in bulk coordinates $(x, y) = \Phi_0(i, k) = (i + 2k, k)$. -/
def routeER0CaseIIXY (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  if z = (0, 0) then (-2, 0)
  else if z = (-1, -1) ∨ z = (-2, -2) then (z.1 + 3, z.2 + 3)
  else if (z.1 = 1 + 2 * z.2 ∧ z.2.val ≤ m - 3) ∨ z = (-2, 0) ∨ z = (0, -1) then
    (z.1 + 2, z.2 + 2)
  else if z = (1, 1) then (0, 1)
  else if z.1 = z.2 + 1 ∧ z ≠ (1, 0) ∧ z ≠ (0, -1) then (z.1 + 1, z.2 + 2)
  else if (z.2 = 0 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, 1) ∨ z = (-3, -2) ∨ z = (-2, -1) then (z.1 + 1, z.2 + 1)
  else (z.1, z.2 + 1)

/-- Definitional unfolding of `routeER0CaseIIXY`. -/
lemma routeER0CaseIIXY_def (m : ℕ) (z : ZMod m × ZMod m) :
    routeER0CaseIIXY m z =
      if z = (0, 0) then (-2, 0)
      else if z = (-1, -1) ∨ z = (-2, -2) then (z.1 + 3, z.2 + 3)
      else if (z.1 = 1 + 2 * z.2 ∧ z.2.val ≤ m - 3) ∨ z = (-2, 0) ∨ z = (0, -1) then
        (z.1 + 2, z.2 + 2)
      else if z = (1, 1) then (0, 1)
      else if z.1 = z.2 + 1 ∧ z ≠ (1, 0) ∧ z ≠ (0, -1) then (z.1 + 1, z.2 + 2)
      else if (z.2 = 0 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
          z = (0, 1) ∨ z = (-3, -2) ∨ z = (-2, -1) then (z.1 + 1, z.2 + 1)
      else (z.1, z.2 + 1) := by rfl

/-- Branch 1 ($P$) of `routeER0CaseIIXY` at `(0, 0)`. -/
@[simp] theorem routeER0CaseIIXY_apply_zero_zero (m : ℕ) :
    routeER0CaseIIXY m (0, 0) = (-2, 0) := by rw [routeER0CaseIIXY_def, ite_true_eq rfl]

/-- Branch 2 ($Q$) of `routeER0CaseIIXY` on `{(-1, -1), (-2, -2)}` for `6 ≤ m`. -/
theorem routeER0CaseIIXY_apply_branchQ {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : z = (-1, -1) ∨ z = (-2, -2)) :
    routeER0CaseIIXY m z = (z.1 + 3, z.2 + 3) := by
  have := nz6 hm
  rw [routeER0CaseIIXY_def, ite_false_eq (by
    rintro rfl; rcases h with h' | h' <;>
      simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, v0, vN1 hm, vN2 hm] at h' <;>
      omega),
    ite_true_eq h]

/-- Point `(-1, -1)` in Branch 2 ($Q$) of `routeER0CaseIIXY` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseIIXY_apply_neg_one_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseIIXY m (-1, -1) = (2, 2) := by
  rw [routeER0CaseIIXY_apply_branchQ hm (.inl rfl)]; ext <;> ring

/-- Point `(-2, -2)` in Branch 2 ($Q$) of `routeER0CaseIIXY` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseIIXY_apply_neg_two_neg_two {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseIIXY m (-2, -2) = (1, 1) := by
  rw [routeER0CaseIIXY_apply_branchQ hm (.inr rfl)]; ext <;> ring

/-- Branch 3 ($R$) of `routeER0CaseIIXY` for `6 ≤ m`. -/
theorem routeER0CaseIIXY_apply_branchR {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.1 = 1 + 2 * z.2 ∧ z.2.val ≤ m - 3) ∨ z = (-2, 0) ∨ z = (0, -1)) :
    routeER0CaseIIXY m z = (z.1 + 2, z.2 + 2) := by
  have := nz6 hm
  rw [routeER0CaseIIXY_def,
    ite_false_eq (by
      rintro rfl; rcases h with ⟨hxy, _⟩ | h' | h'
      · exact z01 hm (by simpa using hxy)
      · simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, v0, vN2 hm] at h'; omega
      · simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, v0, vN1 hm] at h'; omega),
    ite_false_eq (by
      rintro (rfl | rfl) <;> rcases h with ⟨_, hle⟩ | h' | h' <;>
        (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, v0, vN1 hm, vN2 hm] at *;
          omega)),
    ite_true_eq h]

/-- Point `(-2, 0)` in Branch 3 ($R$) of `routeER0CaseIIXY` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseIIXY_apply_neg_two_zero {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseIIXY m (-2, 0) = (0, 2) := by
  rw [routeER0CaseIIXY_apply_branchR hm (.inr (.inl rfl))]; ext <;> ring

/-- Point `(0, -1)` in Branch 3 ($R$) of `routeER0CaseIIXY` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseIIXY_apply_zero_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseIIXY m (0, -1) = (2, 1) := by
  rw [routeER0CaseIIXY_apply_branchR hm (.inr (.inr rfl))]; ext <;> ring

/-- Branch 4 ($S$) of `routeER0CaseIIXY` at `(1, 1)` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseIIXY_apply_one_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseIIXY m (1, 1) = (0, 1) := by
  have := nz6 hm
  rw [routeER0CaseIIXY_def,
    ite_false_eq (fun h ↦ z01 hm (congrArg Prod.fst h).symm),
    ite_false_eq (by
      rintro (h | h)
      · exact z1n1 hm (congrArg Prod.fst h)
      · exact z1n2 hm (congrArg Prod.fst h)),
    ite_false_eq (by
      rintro (⟨hxy, _⟩ | h | h)
      · have hv := congrArg ZMod.val hxy
        rw [v1 hm, show (1 : ZMod m) + 2 * 1 = 3 from by ring, v3 hm] at hv; omega
      · exact z1n2 hm (congrArg Prod.fst h)
      · exact z01 hm (congrArg Prod.fst h).symm),
    ite_true_eq rfl]

/-- Branch 5 ($A$) of `routeER0CaseIIXY` on `x = y + 1` away from `{(1, 0), (0, -1)}` for
`6 ≤ m`. -/
theorem routeER0CaseIIXY_apply_branchA {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h1 : z.1 = z.2 + 1) (h2 : z ≠ (1, 0)) (h3 : z ≠ (0, -1)) :
    routeER0CaseIIXY m z = (z.1 + 1, z.2 + 2) := by
  have := nz6 hm
  rw [routeER0CaseIIXY_def,
    ite_false_eq (by rintro rfl; simp only [zero_add] at h1; exact z01 hm h1),
    ite_false_eq (by
      rintro (rfl | rfl)
      · exact z0n1 hm (by ring_nf at h1; exact h1.symm)
      · have hv := congrArg ZMod.val h1
        rw [vN2 hm, show (-2 : ZMod m) + 1 = -1 from by ring, vN1 hm] at hv; omega),
    ite_false_eq (by
      rintro (⟨hxy, _⟩ | rfl | rfl)
      · have hy0 : z.2 = 0 := (add_left_cancel (by
          calc (z.2 + 1) + 0 = z.1 := by rw [add_zero]; exact h1.symm
            _ = 1 + 2 * z.2 := hxy
            _ = (z.2 + 1) + z.2 := by ring)).symm
        exact h2 (Prod.ext (by rw [hy0, mul_zero, add_zero] at hxy; exact hxy) hy0)
      · simp only [zero_add] at h1; exact zn21 hm h1
      · exact h3 rfl),
    ite_false_eq (by
      rintro rfl; have hv := congrArg ZMod.val h1
      rw [show (1 : ZMod m) + 1 = 2 from by ring, v1 hm, v2 hm] at hv; omega),
    ite_true_eq ⟨h1, h2, h3⟩]

/-- Branch 6 ($B$) of `routeER0CaseIIXY` for `6 ≤ m`. -/
theorem routeER0CaseIIXY_apply_branchB {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.2 = 0 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, 1) ∨ z = (-3, -2) ∨ z = (-2, -1)) :
    routeER0CaseIIXY m z = (z.1 + 1, z.2 + 1) := by
  have := nz6 hm
  rw [routeER0CaseIIXY_def,
    ite_false_eq (by
      rintro rfl; rcases h with ⟨_, hlo, _⟩ | h' | h' | h' <;>
        (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, v0, v1 hm, vN1 hm, vN2 hm,
          vN3 hm] at *; omega)),
    ite_false_eq (by
      rintro (rfl | rfl) <;> rcases h with _ | h' | h' | h' <;>
        (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, v0, v1 hm, vN1 hm, vN2 hm,
          vN3 hm] at *; omega)),
    ite_false_eq (by
      rintro (⟨hxy, hle⟩ | rfl | rfl)
      · rcases h with ⟨hy, hlo, _⟩ | rfl | rfl | rfl
        · rw [hy, mul_zero, add_zero] at hxy; rw [hxy, v1 hm] at hlo; omega
        · have hv := congrArg ZMod.val hxy
          rw [v0, show (1 : ZMod m) + 2 * 1 = (3 : ZMod m) from by ring, v3 hm] at hv; omega
        · rw [vN2 hm] at hle; omega
        · rw [vN1 hm] at hle; omega
      · rcases h with ⟨_, _, hhi⟩ | h' | h' | h' <;>
          (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, v0, v1 hm, vN1 hm, vN2 hm,
            vN3 hm] at *; omega)
      · rcases h with ⟨hy, _, _⟩ | h' | h' | h' <;>
          (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, v0, v1 hm, vN1 hm, vN2 hm,
            vN3 hm] at *; omega)),
    ite_false_eq (by
      rintro rfl; rcases h with _ | h' | h' | h' <;>
        (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, v0, v1 hm, vN1 hm, vN2 hm,
          vN3 hm] at *; omega)),
    ite_false_eq (by
      rintro ⟨hxy, _, _⟩; rcases h with ⟨hy, hlo, _⟩ | rfl | rfl | rfl
      · rw [hy, zero_add] at hxy; rw [hxy, v1 hm] at hlo; omega
      · exact z02 hm (by ring_nf at hxy; exact hxy)
      · have hv := congrArg ZMod.val hxy
        rw [vN3 hm, show (-2 : ZMod m) + 1 = -1 from by ring, vN1 hm] at hv; omega
      · exact zn20 hm (by ring_nf at hxy; exact hxy)),
    ite_true_eq h]

/-- Point `(0, 1)` in Branch 6 ($B$) of `routeER0CaseIIXY` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseIIXY_apply_zero_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseIIXY m (0, 1) = (1, 2) := by
  rw [routeER0CaseIIXY_apply_branchB hm (.inr (.inl rfl))]; ext <;> ring

/-- Point `(-3, -2)` in Branch 6 ($B$) of `routeER0CaseIIXY` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseIIXY_apply_neg_three_neg_two {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseIIXY m (-3, -2) = (-2, -1) := by
  rw [routeER0CaseIIXY_apply_branchB hm (.inr (.inr (.inl rfl)))]; ext <;> ring

/-- Point `(-2, -1)` in Branch 6 ($B$) of `routeER0CaseIIXY` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseIIXY_apply_neg_two_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseIIXY m (-2, -1) = (-1, 0) := by
  rw [routeER0CaseIIXY_apply_branchB hm (.inr (.inr (.inr rfl)))]; ext <;> ring

/-- Generic branch ($G$) of `routeER0CaseIIXY`. -/
theorem routeER0CaseIIXY_apply_generic {m : ℕ} {z : ZMod m × ZMod m}
    (h1 : z ≠ (0, 0)) (h2 : ¬(z = (-1, -1) ∨ z = (-2, -2)))
    (h3 : ¬((z.1 = 1 + 2 * z.2 ∧ z.2.val ≤ m - 3) ∨ z = (-2, 0) ∨ z = (0, -1)))
    (h4 : z ≠ (1, 1)) (h5 : ¬(z.1 = z.2 + 1 ∧ z ≠ (1, 0) ∧ z ≠ (0, -1)))
    (h6 : ¬((z.2 = 0 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, 1) ∨ z = (-3, -2) ∨ z = (-2, -1))) :
    routeER0CaseIIXY m z = (z.1, z.2 + 1) := by
  rw [routeER0CaseIIXY_def, ite_false_eq h1, ite_false_eq h2, ite_false_eq h3, ite_false_eq h4,
    ite_false_eq h5, ite_false_eq h6]

private lemma symm_ne_of_ne {m : ℕ} {z : ZMod m × ZMod m} {a b : ZMod m}
    (hne : z ≠ (a + 2 * b, b)) : (routeEPhi0 m).symm z ≠ (a, b) := fun h ↦ hne (by
  have h' := congrArg (routeEPhi0 m) h
  rw [Equiv.apply_symm_apply, routeEPhi0_apply] at h'; exact h')

/-- Conjugating `routeER0CaseII` by `routeEPhi0` produces `routeER0CaseIIXY` for all `6 ≤ m`
(in particular whenever `6 ≤ m`, `Even m`, and `m % 6 = 4`). -/
theorem routeER0CaseIIXY_conj {m : ℕ} (hm : 6 ≤ m) (z : ZMod m × ZMod m) :
    routeEPhi0 m (routeER0CaseII m ((routeEPhi0 m).symm z)) = routeER0CaseIIXY m z := by
  by_cases h1 : z = (0, 0)
  · subst h1; simp [show (routeEPhi0 m).symm (0, 0) = (0, 0) by ext <;> simp]
  by_cases h2 : z = (-1, -1) ∨ z = (-2, -2)
  · have hw : (routeEPhi0 m).symm z = (1, -1) ∨ (routeEPhi0 m).symm z = (2, -2) := by
      rcases h2 with rfl | rfl
      · exact .inl (by ext <;> simp; ring)
      · exact .inr (by ext <;> simp; ring)
    rw [routeER0CaseII_apply_branch3 hm hw, routeER0CaseIIXY_apply_branchQ hm h2]
    ext <;> simp; ring
  by_cases h3 : (z.1 = 1 + 2 * z.2 ∧ z.2.val ≤ m - 3) ∨ z = (-2, 0) ∨ z = (0, -1)
  · have hw : (((routeEPhi0 m).symm z).1 = 1 ∧ ((routeEPhi0 m).symm z).2.val ≤ m - 3) ∨
        (routeEPhi0 m).symm z = (2, -1) ∨ (routeEPhi0 m).symm z = (-2, 0) := by
      rcases h3 with ⟨hxy, hle⟩ | rfl | rfl
      · exact .inl ⟨by simp [hxy], by simpa using hle⟩
      · exact .inr (.inr (by ext <;> simp))
      · exact .inr (.inl (by ext <;> simp))
    rw [routeER0CaseII_apply_branch4 hm hw, routeER0CaseIIXY_apply_branchR hm h3]
    ext <;> simp; ring
  by_cases h4 : z = (1, 1)
  · subst h4
    have hw : (routeEPhi0 m).symm (1, 1) = (-1, 1) := by ext <;> simp; ring
    rw [hw, routeER0CaseII_apply_neg_one_one hm, routeER0CaseIIXY_apply_one_one hm]; ext <;> simp
  by_cases h5 : z.1 = z.2 + 1 ∧ z ≠ (1, 0) ∧ z ≠ (0, -1)
  · have hsum : ((routeEPhi0 m).symm z).1 + ((routeEPhi0 m).symm z).2 = 1 := by
      simp [h5.1]; ring
    rw [routeER0CaseII_apply_sum_one hm hsum
      (symm_ne_of_ne (by simpa using h5.2.1)) (symm_ne_of_ne (by simpa using h5.2.2)),
      routeER0CaseIIXY_apply_branchA hm h5.1 h5.2.1 h5.2.2]; ext <;> simp; ring
  by_cases h6 : (z.2 = 0 ∧ 2 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨
      z = (0, 1) ∨ z = (-3, -2) ∨ z = (-2, -1)
  · have hw : (((routeEPhi0 m).symm z).2 = 0 ∧ 2 ≤ ((routeEPhi0 m).symm z).1.val ∧
        ((routeEPhi0 m).symm z).1.val ≤ m - 3) ∨ (routeEPhi0 m).symm z = (0, -1) ∨
        (routeEPhi0 m).symm z = (1, -2) ∨ (routeEPhi0 m).symm z = (-2, 1) := by
      rcases h6 with ⟨hy, hlo, hhi⟩ | rfl | rfl | rfl
      · exact .inl ⟨by simpa using hy, by simpa [hy] using hlo, by simpa [hy] using hhi⟩
      · exact .inr (.inr (.inr (by ext <;> simp)))
      · exact .inr (.inr (.inl (by ext <;> simp; ring)))
      · exact .inr (.inl (by ext <;> simp))
    rw [routeER0CaseII_apply_branch6 hm hw, routeER0CaseIIXY_apply_branchB hm h6]
    ext <;> simp; ring
  · have hw1 : (routeEPhi0 m).symm z ≠ (0, 0) := symm_ne_of_ne (by simpa using h1)
    have hw2 : (routeEPhi0 m).symm z ≠ (-1, 1) :=
      symm_ne_of_ne (by convert h4 using 2; ring)
    have hw3 : ¬((routeEPhi0 m).symm z = (1, -1) ∨ (routeEPhi0 m).symm z = (2, -2)) := by
      rintro (h | h) <;> apply h2
      · exact .inl (by_contra fun hn ↦ symm_ne_of_ne (by convert hn using 2; ring) h)
      · exact .inr (by_contra fun hn ↦ symm_ne_of_ne (by convert hn using 2; ring) h)
    have hw4 : ¬((((routeEPhi0 m).symm z).1 = 1 ∧ ((routeEPhi0 m).symm z).2.val ≤ m - 3) ∨
        (routeEPhi0 m).symm z = (2, -1) ∨ (routeEPhi0 m).symm z = (-2, 0)) := by
      rintro (⟨hi, hle⟩ | h | h) <;> apply h3
      · refine .inl ⟨?_, by simpa using hle⟩
        simp only [routeEPhi0_symm_apply] at hi; exact eq_add_of_sub_eq hi
      · exact .inr (.inr (by_contra fun hn ↦ symm_ne_of_ne (by simpa using hn) h))
      · exact .inr (.inl (by_contra fun hn ↦ symm_ne_of_ne (by simpa using hn) h))
    have hw5 : ¬(((routeEPhi0 m).symm z).1 + ((routeEPhi0 m).symm z).2 = 1 ∧
        (routeEPhi0 m).symm z ≠ (1, 0) ∧ (routeEPhi0 m).symm z ≠ (2, -1)) := by
      rintro ⟨hsum, hne1, hne2⟩; apply h5
      refine ⟨?_, fun h ↦ hne1 (by rw [h]; ext <;> simp), fun h ↦ hne2 (by rw [h]; ext <;> simp)⟩
      simp only [routeEPhi0_symm_apply] at hsum; exact eq_add_of_sub_eq' (by rw [← hsum]; ring)
    have hw6 : ¬((((routeEPhi0 m).symm z).2 = 0 ∧ 2 ≤ ((routeEPhi0 m).symm z).1.val ∧
        ((routeEPhi0 m).symm z).1.val ≤ m - 3) ∨ (routeEPhi0 m).symm z = (0, -1) ∨
        (routeEPhi0 m).symm z = (1, -2) ∨ (routeEPhi0 m).symm z = (-2, 1)) := by
      rintro (⟨hy, hlo, hhi⟩ | h | h | h) <;> apply h6
      · have hy' : z.2 = 0 := by simpa using hy
        exact .inl ⟨hy', by simpa [hy'] using hlo, by simpa [hy'] using hhi⟩
      · exact .inr (.inr (.inr (by_contra fun hn ↦ symm_ne_of_ne (by simpa using hn) h)))
      · exact .inr (.inr (.inl (by_contra fun hn ↦
          symm_ne_of_ne (by convert hn using 2; ring) h)))
      · exact .inr (.inl (by_contra fun hn ↦ symm_ne_of_ne (by simpa using hn) h))
    rw [routeER0CaseII_apply_generic hw1 hw2 hw3 hw4 hw5 hw6,
      routeER0CaseIIXY_apply_generic h1 h2 h3 h4 h5 h6]; ext <;> simp; ring

/-- Function-equality form of `routeER0CaseIIXY_conj`. -/
theorem routeER0CaseIIXY_eq_conj {m : ℕ} (hm : 6 ≤ m) :
    routeEPhi0 m ∘ routeER0CaseII m ∘ (routeEPhi0 m).symm = routeER0CaseIIXY m :=
  funext (routeER0CaseIIXY_conj hm)

/-- Single-cycle equivalence between `routeER0CaseII` and `routeER0CaseIIXY` for `6 ≤ m`. -/
theorem routeER0CaseII_isSingleCycle_iff {m : ℕ} (hm : 6 ≤ m) :
    IsSingleCycle (routeER0CaseII m) ↔ IsSingleCycle (routeER0CaseIIXY m) := by
  rw [← routeER0CaseIIXY_eq_conj hm, isSingleCycle_conj_iff]

end RouteER0CaseIIXY

/-! ### 3. First-Return Map and Return Times -/

section RouteEColor0CaseIIData

/-- Induced first-return map $T_0$ on $L_0 = \{(x, 0)\}$ for Color 0 Case II. -/
def routeET0CaseII (m : ℕ) (x : ZMod m) : ZMod m :=
  if x.val = 0 then -2
  else if x.val = 1 then 4
  else if x.val = 2 then 6
  else if 3 ≤ x.val ∧ x.val ≤ m - 7 then x + 4
  else if x.val = m - 6 then 3
  else if x.val = m - 5 then -1
  else if x.val = m - 4 then 0
  else if x.val = m - 3 then 2
  else if x.val = m - 2 then 5
  else 1

/-- Definitional unfolding of `routeET0CaseII`. -/
lemma routeET0CaseII_def (m : ℕ) (x : ZMod m) :
    routeET0CaseII m x =
      if x.val = 0 then -2
      else if x.val = 1 then 4
      else if x.val = 2 then 6
      else if 3 ≤ x.val ∧ x.val ≤ m - 7 then x + 4
      else if x.val = m - 6 then 3
      else if x.val = m - 5 then -1
      else if x.val = m - 4 then 0
      else if x.val = m - 3 then 2
      else if x.val = m - 2 then 5
      else 1 := by rfl

/-- Branch `x = 0` of `routeET0CaseII`. -/
@[simp] theorem routeET0CaseII_zero (m : ℕ) : routeET0CaseII m 0 = -2 := by
  rw [routeET0CaseII_def, ite_true_eq ZMod.val_zero]
/-- Branch `x = 1` of `routeET0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeET0CaseII_one {m : ℕ} (hm : 10 ≤ m) : routeET0CaseII m 1 = 4 := by
  rw [routeET0CaseII_def, v1 (by omega), ite_false_eq (by omega), ite_true_eq rfl]
/-- Branch `x = 2` of `routeET0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeET0CaseII_two {m : ℕ} (hm : 10 ≤ m) : routeET0CaseII m 2 = 6 := by
  rw [routeET0CaseII_def, v2 (by omega)]; repeat rw [ite_false_eq (by omega)]
  exact ite_true_eq rfl
/-- Generic bulk branch `3 ≤ x.val ≤ m - 7` of `routeET0CaseII`. -/
theorem routeET0CaseII_of_three_le_le_sub_seven {m : ℕ} {x : ZMod m}
    (h1 : 3 ≤ x.val) (h2 : x.val ≤ m - 7) : routeET0CaseII m x = x + 4 := by
  rw [routeET0CaseII_def]; repeat rw [ite_false_eq (by omega)]
  exact ite_true_eq ⟨h1, h2⟩
/-- Branch `x = -6` of `routeET0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeET0CaseII_neg_six {m : ℕ} (hm : 10 ≤ m) : routeET0CaseII m (-6) = 3 := by
  rw [routeET0CaseII_def, vN6 (by omega)]; repeat rw [ite_false_eq (by omega)]
  exact ite_true_eq rfl
/-- Branch `x = -5` of `routeET0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeET0CaseII_neg_five {m : ℕ} (hm : 10 ≤ m) : routeET0CaseII m (-5) = -1 := by
  rw [routeET0CaseII_def, vN5 (by omega)]; repeat rw [ite_false_eq (by omega)]
  exact ite_true_eq rfl
/-- Branch `x = -4` of `routeET0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeET0CaseII_neg_four {m : ℕ} (hm : 10 ≤ m) : routeET0CaseII m (-4) = 0 := by
  rw [routeET0CaseII_def, vN4 (by omega)]; repeat rw [ite_false_eq (by omega)]
  exact ite_true_eq rfl
/-- Branch `x = -3` of `routeET0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeET0CaseII_neg_three {m : ℕ} (hm : 10 ≤ m) : routeET0CaseII m (-3) = 2 := by
  rw [routeET0CaseII_def, vN3 (by omega)]; repeat rw [ite_false_eq (by omega)]
  exact ite_true_eq rfl
/-- Branch `x = -2` of `routeET0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeET0CaseII_neg_two {m : ℕ} (hm : 10 ≤ m) : routeET0CaseII m (-2) = 5 := by
  rw [routeET0CaseII_def, vN2 (by omega)]; repeat rw [ite_false_eq (by omega)]
  exact ite_true_eq rfl
/-- Branch `x = -1` of `routeET0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeET0CaseII_neg_one {m : ℕ} (hm : 10 ≤ m) : routeET0CaseII m (-1) = 1 := by
  rw [routeET0CaseII_def, vN1 (by omega)]; repeat rw [ite_false_eq (by omega)]

/-- First-return times $\rho_0$ to $L_0 = \{(x, 0)\}$ for Color 0 Case II. -/
def routeERho0CaseII (m : ℕ) (x : ZMod m) : ℕ :=
  if x.val = 0 then 1
  else if x.val = m - 6 ∨ x.val = m - 2 then 2 * m - 4
  else if x.val = m - 5 ∨ x.val = m - 1 then m - 1
  else if x.val = m - 3 then 2 * m - 3
  else m - 2

/-- Definitional unfolding of `routeERho0CaseII`. -/
lemma routeERho0CaseII_def (m : ℕ) (x : ZMod m) :
    routeERho0CaseII m x =
      if x.val = 0 then 1
      else if x.val = m - 6 ∨ x.val = m - 2 then 2 * m - 4
      else if x.val = m - 5 ∨ x.val = m - 1 then m - 1
      else if x.val = m - 3 then 2 * m - 3
      else m - 2 := by rfl

/-- Branch `x = 0` of `routeERho0CaseII`. -/
@[simp] theorem routeERho0CaseII_zero (m : ℕ) : routeERho0CaseII m 0 = 1 := by
  rw [routeERho0CaseII_def, ite_true_eq ZMod.val_zero]
/-- Branch `x = 1` of `routeERho0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeERho0CaseII_one {m : ℕ} (hm : 10 ≤ m) : routeERho0CaseII m 1 = m - 2 := by
  rw [routeERho0CaseII_def, v1 (by omega)]; repeat rw [ite_false_eq (by omega)]
/-- Branch `x = 2` of `routeERho0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeERho0CaseII_two {m : ℕ} (hm : 10 ≤ m) : routeERho0CaseII m 2 = m - 2 := by
  rw [routeERho0CaseII_def, v2 (by omega)]; repeat rw [ite_false_eq (by omega)]
/-- Generic bulk branch `1 ≤ x.val ≤ m - 7` of `routeERho0CaseII` for `10 ≤ m`. -/
theorem routeERho0CaseII_of_one_le_le_sub_seven {m : ℕ} (hm : 10 ≤ m) {x : ZMod m}
    (h1 : 1 ≤ x.val) (h2 : x.val ≤ m - 7) : routeERho0CaseII m x = m - 2 := by
  rw [routeERho0CaseII_def]; repeat rw [ite_false_eq (by omega)]
/-- Branch `x = -6` of `routeERho0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeERho0CaseII_neg_six {m : ℕ} (hm : 10 ≤ m) :
    routeERho0CaseII m (-6) = 2 * m - 4 := by
  rw [routeERho0CaseII_def, vN6 (by omega), ite_false_eq (by omega), ite_true_eq (.inl rfl)]
/-- Branch `x = -5` of `routeERho0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeERho0CaseII_neg_five {m : ℕ} (hm : 10 ≤ m) :
    routeERho0CaseII m (-5) = m - 1 := by
  rw [routeERho0CaseII_def, vN5 (by omega), ite_false_eq (by omega), ite_false_eq (by omega),
    ite_true_eq (.inl rfl)]
/-- Branch `x = -4` of `routeERho0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeERho0CaseII_neg_four {m : ℕ} (hm : 10 ≤ m) :
    routeERho0CaseII m (-4) = m - 2 := by
  rw [routeERho0CaseII_def, vN4 (by omega)]; repeat rw [ite_false_eq (by omega)]
/-- Branch `x = -3` of `routeERho0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeERho0CaseII_neg_three {m : ℕ} (hm : 10 ≤ m) :
    routeERho0CaseII m (-3) = 2 * m - 3 := by
  rw [routeERho0CaseII_def, vN3 (by omega), ite_false_eq (by omega), ite_false_eq (by omega),
    ite_false_eq (by omega), ite_true_eq rfl]
/-- Branch `x = -2` of `routeERho0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeERho0CaseII_neg_two {m : ℕ} (hm : 10 ≤ m) :
    routeERho0CaseII m (-2) = 2 * m - 4 := by
  rw [routeERho0CaseII_def, vN2 (by omega), ite_false_eq (by omega), ite_true_eq (.inr rfl)]
/-- Branch `x = -1` of `routeERho0CaseII` for `10 ≤ m`. -/
@[simp] theorem routeERho0CaseII_neg_one {m : ℕ} (hm : 10 ≤ m) :
    routeERho0CaseII m (-1) = m - 1 := by
  rw [routeERho0CaseII_def, vN1 (by omega), ite_false_eq (by omega), ite_false_eq (by omega),
    ite_true_eq (.inr rfl)]

private lemma not_mem_L_lane_nat {m x y : ℕ} (hy0 : 0 < y) (hym : y < m) :
    (((x : ℕ) : ZMod m), ((y : ℕ) : ZMod m)) ∉ L_lane m := by
  have : NeZero m := ⟨by omega⟩
  rw [mem_L_lane_iff]; intro h; have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hym, v0] at hv; omega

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
    (x y x' y' : ℕ) (hy0 : 0 < y) (hym : y < m)
    (h : F (((x : ℕ) : ZMod m), ((y : ℕ) : ZMod m)) =
      (((x' : ℕ) : ZMod m), ((y' : ℕ) : ZMod m))) :
    (F^[1]) (((x : ℕ) : ZMod m), ((y : ℕ) : ZMod m)) =
      (((x' : ℕ) : ZMod m), ((y' : ℕ) : ZMod m)) ∧
      ∀ j < 1, (F^[j]) (((x : ℕ) : ZMod m), ((y : ℕ) : ZMod m)) ∉ L_lane m :=
  ⟨by simpa using h, fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [Function.iterate_zero_apply]; exact not_mem_L_lane_nat hy0 hym⟩

private lemma seg_step_eq {m : ℕ} {x y x' y' : ℕ} {a b a' b' : ZMod m} (hy0 : 0 < y) (hym : y < m)
    (ha : ((x : ℕ) : ZMod m) = a) (hb : ((y : ℕ) : ZMod m) = b)
    (ha' : ((x' : ℕ) : ZMod m) = a') (hb' : ((y' : ℕ) : ZMod m) = b')
    (h : routeER0CaseIIXY m (a, b) = (a', b')) :
    ((routeER0CaseIIXY m)^[1]) (((x : ℕ) : ZMod m), ((y : ℕ) : ZMod m)) =
      (((x' : ℕ) : ZMod m), ((y' : ℕ) : ZMod m)) ∧
      ∀ j < 1,
        ((routeER0CaseIIXY m)^[j]) (((x : ℕ) : ZMod m), ((y : ℕ) : ZMod m)) ∉ L_lane m :=
  seg_step_nat x y x' y' hy0 hym (by rw [ha, hb, ha', hb', h])

private lemma firstReturn_of_step_seg {m : ℕ} {F : ZMod m × ZMod m → ZMod m × ZMod m}
    {z₀ z₁ : ZMod m × ZMod m} {y : ZMod m} {n : ℕ}
    (h0 : F z₀ = z₁) (hseg : (F^[n]) z₁ = (y, 0) ∧ ∀ j < n, (F^[j]) z₁ ∉ L_lane m) :
    IsFirstReturnTime F (L_lane m) z₀ (n + 1) ∧ (F^[n + 1]) z₀ = (y, 0) := by
  have hret : (F^[n + 1]) z₀ = (y, 0) := by rw [Function.iterate_succ_apply, h0, hseg.1]
  refine ⟨⟨Nat.succ_pos n, by rw [hret, mem_L_lane_iff], fun k hk0 hk ↦ ?_⟩, hret⟩
  cases k with
  | zero => omega
  | succ j => rw [Function.iterate_succ_apply, h0]; exact hseg.2 j (by omega)

private lemma step0_B_nat {m x x₁ : ℕ} (hm : 6 ≤ m) (hx : 2 ≤ x ∧ x ≤ m - 3) (hx₁ : x + 1 = x₁) :
    routeER0CaseIIXY m (((x : ℕ) : ZMod m), 0) =
      (((x₁ : ℕ) : ZMod m), ((1 : ℕ) : ZMod m)) := by
  have := nz6 hm
  rw [routeER0CaseIIXY_apply_branchB hm (.inl ⟨rfl,
    by rw [ZMod.val_natCast_of_lt (by omega)]; exact hx.1,
    by rw [ZMod.val_natCast_of_lt (by omega)]; exact hx.2⟩), ← hx₁]; ext <;> simp

private lemma step0_B_sub {m k x₁ : ℕ} (hm : 6 ≤ m) (hk : 3 ≤ k ∧ k ≤ m - 2)
    (hx₁ : m - k + 1 = x₁) :
    routeER0CaseIIXY m (-(k : ZMod m), 0) =
      (((x₁ : ℕ) : ZMod m), ((1 : ℕ) : ZMod m)) := by
  have h := step0_B_nat hm (x := m - k) (x₁ := x₁) (by omega) hx₁
  rwa [zmod_natCast_sub_k (by omega)] at h

private lemma step_R_nat {m x y x₁ y₁ : ℕ} (hm : 6 ≤ m) (hx : x < m) (hy : 0 < y ∧ y ≤ m - 3)
    (hR : x = 1 + 2 * y ∨ x + m = 1 + 2 * y) (hxy₁ : x + 2 = x₁ ∧ y + 2 = y₁) :
    ((routeER0CaseIIXY m)^[1]) (((x : ℕ) : ZMod m), ((y : ℕ) : ZMod m)) =
      (((x₁ : ℕ) : ZMod m), ((y₁ : ℕ) : ZMod m)) ∧
      ∀ j < 1,
        ((routeER0CaseIIXY m)^[j]) (((x : ℕ) : ZMod m), ((y : ℕ) : ZMod m)) ∉ L_lane m := by
  have := nz6 hm
  refine seg_step_nat x y x₁ y₁ hy.1 (by omega) ?_
  have hxy : ((x : ℕ) : ZMod m) = 1 + 2 * ((y : ℕ) : ZMod m) := by
    rcases hR with h | h
    · rw [h]; push_cast; rfl
    · have hc : ((x : ℕ) : ZMod m) = ((x + m : ℕ) : ZMod m) := by simp
      rw [hc, h]; push_cast; rfl
  rw [routeER0CaseIIXY_apply_branchR hm (.inl ⟨hxy,
    by rw [ZMod.val_natCast_of_lt (by omega)]; exact hy.2⟩), ← hxy₁.1, ← hxy₁.2]; ext <;> simp

private lemma step_A_nat {m x y x₁ y₁ : ℕ} (hm : 6 ≤ m) (hy : 0 < y ∧ y < m - 1) (hx : x = y + 1)
    (hxy₁ : x + 1 = x₁ ∧ y + 2 = y₁) :
    ((routeER0CaseIIXY m)^[1]) (((x : ℕ) : ZMod m), ((y : ℕ) : ZMod m)) =
      (((x₁ : ℕ) : ZMod m), ((y₁ : ℕ) : ZMod m)) ∧
      ∀ j < 1,
        ((routeER0CaseIIXY m)^[j]) (((x : ℕ) : ZMod m), ((y : ℕ) : ZMod m)) ∉ L_lane m := by
  have := nz6 hm
  refine seg_step_nat x y x₁ y₁ hy.1 (by omega) ?_
  rw [routeER0CaseIIXY_apply_branchA hm (by subst hx; push_cast; rfl)
    (fun h ↦ by
      have hv := congrArg (fun p : ZMod m × ZMod m ↦ p.2.val) h
      rw [ZMod.val_natCast_of_lt (by omega), v0] at hv; omega)
    (fun h ↦ by
      have hv := congrArg (fun p : ZMod m × ZMod m ↦ p.2.val) h
      rw [ZMod.val_natCast_of_lt (by omega), vN1 hm] at hv; omega), ← hxy₁.1, ← hxy₁.2]
  ext <;> simp

private lemma routeER0CaseIIXY_step_lt {m x y : ℕ} (hm : 6 ≤ m) (hx : x < m)
    (hy : 0 < y ∧ y < m)
    (hcond : ¬(x = m - 1 ∧ y = m - 1) ∧ ¬(x = m - 2 ∧ y = m - 2) ∧
      ¬(y ≤ m - 3 ∧ (x = 1 + 2 * y ∨ x + m = 1 + 2 * y)) ∧
      ¬(x = 0 ∧ y = m - 1) ∧ ¬(x = 1 ∧ y = 1) ∧ x ≠ y + 1 ∧
      ¬(x = 0 ∧ y = 1) ∧ ¬(x = m - 3 ∧ y = m - 2) ∧ ¬(x = m - 2 ∧ y = m - 1)) :
    routeER0CaseIIXY m (((x : ℕ) : ZMod m), ((y : ℕ) : ZMod m)) =
      (((x : ℕ) : ZMod m), ((y + 1 : ℕ) : ZMod m)) := by
  have := nz6 hm
  set z : ZMod m × ZMod m := (((x : ℕ) : ZMod m), ((y : ℕ) : ZMod m))
  have hxv : z.1.val = x := ZMod.val_natCast_of_lt hx
  have hyv : z.2.val = y := ZMod.val_natCast_of_lt hy.2
  obtain ⟨hn1, hn2, hR, h0m1, h11, hA, h01, hm3m2, hm2m1⟩ := hcond
  rw [routeER0CaseIIXY_apply_generic
    (fun h ↦ by
      have hv := congrArg (fun p : ZMod m × ZMod m ↦ p.2.val) h; rw [hyv, v0] at hv; omega)
    (by
      rintro (h | h) <;>
        (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, hxv, hyv, vN1 hm, vN2 hm] at h;
          omega))
    (by
      rintro (⟨hxy, hle⟩ | h | h)
      · dsimp only [z] at hxy; have hv := congrArg ZMod.val hxy
        rw [ZMod.val_natCast_of_lt hx, ← Nat.cast_two, ← Nat.cast_one, ← Nat.cast_mul,
          ← Nat.cast_add, ZMod.val_natCast] at hv
        rw [hyv] at hle
        by_cases hlt : 1 + 2 * y < m
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hlt2 : 1 + 2 * y - m < m := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2] at hv; omega
      · have hv := congrArg (fun p : ZMod m × ZMod m ↦ p.2.val) h; rw [hyv, v0] at hv; omega
      · simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, hxv, hyv, v0, vN1 hm] at h
        omega)
    (fun h ↦ by
      simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, hxv, hyv, v1 hm] at h; omega)
    (by
      rintro ⟨hxy, _, _⟩; dsimp only [z] at hxy; have hv := congrArg ZMod.val hxy
      rw [ZMod.val_natCast_of_lt hx, ← Nat.cast_one, ← Nat.cast_add] at hv
      by_cases hlt : y + 1 < m
      · rw [ZMod.val_natCast_of_lt hlt] at hv; omega
      · have hmeq : y + 1 = m := by omega
        rw [hmeq, ZMod.val_natCast, Nat.mod_self] at hv; omega)
    (by
      rintro (⟨hy0, _, _⟩ | h | h | h)
      · have hv := congrArg ZMod.val hy0; rw [hyv, v0] at hv; omega
      · simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, hxv, hyv, v0, v1 hm] at h; omega
      · simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, hxv, hyv, vN3 hm, vN2 hm] at h
        omega
      · simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff, hxv, hyv, vN2 hm, vN1 hm] at h
        omega)]
  ext <;> simp [z]

private lemma seg_bulk_II {m : ℕ} (hm : 6 ≤ m) (x₀ y₀ n y₁ : ℕ)
    (hdom : x₀ < m ∧ 1 ≤ y₀ ∧ y₀ + n ≤ m ∧ y₀ + n = y₁)
    (hstep : ∀ s < n,
      ¬(x₀ = m - 1 ∧ y₀ + s = m - 1) ∧ ¬(x₀ = m - 2 ∧ y₀ + s = m - 2) ∧
      ¬(y₀ + s ≤ m - 3 ∧ (x₀ = 1 + 2 * (y₀ + s) ∨ x₀ + m = 1 + 2 * (y₀ + s))) ∧
      ¬(x₀ = 0 ∧ y₀ + s = m - 1) ∧ ¬(x₀ = 1 ∧ y₀ + s = 1) ∧ x₀ ≠ y₀ + s + 1 ∧
      ¬(x₀ = 0 ∧ y₀ + s = 1) ∧ ¬(x₀ = m - 3 ∧ y₀ + s = m - 2) ∧
      ¬(x₀ = m - 2 ∧ y₀ + s = m - 1)) :
    ((routeER0CaseIIXY m)^[n]) (((x₀ : ℕ) : ZMod m), ((y₀ : ℕ) : ZMod m)) =
      (((x₀ : ℕ) : ZMod m), ((y₁ : ℕ) : ZMod m)) ∧
      ∀ j < n,
        ((routeER0CaseIIXY m)^[j]) (((x₀ : ℕ) : ZMod m), ((y₀ : ℕ) : ZMod m)) ∉ L_lane m := by
  rcases hdom with ⟨hx, hy0, hym, hy_eq⟩
  have hrun : ∀ j ≤ n, ((routeER0CaseIIXY m)^[j]) (((x₀ : ℕ) : ZMod m), ((y₀ : ℕ) : ZMod m)) =
      (((x₀ : ℕ) : ZMod m), ((y₀ + j : ℕ) : ZMod m)) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; rw [Function.iterate_succ_apply', ih (by omega),
        routeER0CaseIIXY_step_lt hm hx ⟨by omega, by omega⟩ (hstep j (by omega))]
      simp only [add_assoc]
  refine ⟨hy_eq ▸ hrun n le_rfl, fun j hj ↦ ?_⟩
  rw [hrun j hj.le]; exact not_mem_L_lane_nat (by omega) (by omega)

private lemma ret_one {m q : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER0CaseIIXY m) (L_lane m) (1, 0) (routeERho0CaseII m 1) ∧
      ((routeER0CaseIIXY m)^[routeERho0CaseII m 1]) (1, 0) = (routeET0CaseII m 1, 0) := by
  subst hm; have hm10 : 10 ≤ 2 * q := by omega
  have hm6 : 6 ≤ 2 * q := by omega
  rw [routeERho0CaseII_one hm10, routeET0CaseII_one hm10]
  have h0 : routeER0CaseIIXY (2 * q) (1, 0) =
      (((3 : ℕ) : ZMod (2 * q)), ((2 : ℕ) : ZMod (2 * q))) := by
    rw [routeER0CaseIIXY_apply_branchR hm6 (.inl ⟨by ring, by rw [v0]; omega⟩)]; ext <;> simp; ring
  have hs1 := step_A_nat hm6 (x := 3) (y := 2) (x₁ := 4) (y₁ := 4) (by omega) rfl (by omega)
  have hb1 := seg_bulk_II hm6 4 4 (2 * q - 4) (2 * q) (by omega) (by intro s hs; omega)
  rw [ZMod.natCast_self] at hb1
  have htot := firstReturn_of_step_seg h0 (seg_comp hs1 hb1)
  rwa [show 1 + (2 * q - 4) + 1 = 2 * q - 2 by omega,
    show ((4 : ℕ) : ZMod (2 * q)) = 4 from by norm_num] at htot

private lemma ret_two {m q : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER0CaseIIXY m) (L_lane m) (2, 0) (routeERho0CaseII m 2) ∧
      ((routeER0CaseIIXY m)^[routeERho0CaseII m 2]) (2, 0) = (routeET0CaseII m 2, 0) := by
  subst hm; have hm10 : 10 ≤ 2 * q := by omega
  have hm6 : 6 ≤ 2 * q := by omega
  rw [routeERho0CaseII_two hm10, routeET0CaseII_two hm10]
  have h0 := step0_B_nat hm6 (x := 2) (x₁ := 3) (by omega) rfl
  rw [show ((2 : ℕ) : ZMod (2 * q)) = 2 from by norm_num] at h0
  have hs1 := step_R_nat hm6 (x := 3) (y := 1) (x₁ := 5) (y₁ := 3) (by omega) (by omega)
    (.inl (by omega)) (by omega)
  have hs2 := seg_bulk_II hm6 5 3 1 4 (by omega) (by intro s hs; omega)
  have hs3 := step_A_nat hm6 (x := 5) (y := 4) (x₁ := 6) (y₁ := 6) (by omega) rfl (by omega)
  have hb1 := seg_bulk_II hm6 6 6 (2 * q - 6) (2 * q) (by omega) (by intro s hs; omega)
  rw [ZMod.natCast_self] at hb1
  have htot := firstReturn_of_step_seg h0 (seg_comp hs1 (seg_comp hs2 (seg_comp hs3 hb1)))
  rwa [show 1 + (1 + (1 + (2 * q - 6))) + 1 = 2 * q - 2 by omega,
    show ((6 : ℕ) : ZMod (2 * q)) = 6 from by norm_num] at htot

private lemma ret_mid_even {m q c : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q)
    {x : ZMod m} (hx : x.val = 2 * c) (hx3 : 3 ≤ x.val) (hx_le : x.val ≤ m - 7) :
    IsFirstReturnTime (routeER0CaseIIXY m) (L_lane m) (x, 0) (routeERho0CaseII m x) ∧
      ((routeER0CaseIIXY m)^[routeERho0CaseII m x]) (x, 0) = (routeET0CaseII m x, 0) := by
  subst hm; have hm10 : 10 ≤ 2 * q := by omega
  have hm6 : 6 ≤ 2 * q := by omega
  have := nz6 hm6; set a := 2 * c
  have hxa : ((a : ℕ) : ZMod (2 * q)) = x := by rw [← hx, ZMod.natCast_zmod_val]
  rw [routeERho0CaseII_of_one_le_le_sub_seven hm10 (by omega) hx_le,
    routeET0CaseII_of_three_le_le_sub_seven hx3 hx_le]
  have h0 := step0_B_nat hm6 (x := a) (x₁ := a + 1) (by omega) rfl; rw [hxa] at h0
  have hb1 := seg_bulk_II hm6 (a + 1) 1 (c - 1) c (by omega) (by intro s hs; omega)
  have hsR := step_R_nat hm6 (x := a + 1) (y := c) (x₁ := a + 3) (y₁ := c + 2)
    (by omega) (by omega) (.inl (by omega)) (by omega)
  have hb2 := seg_bulk_II hm6 (a + 3) (c + 2) c (a + 2) (by omega) (by intro s hs; omega)
  have hsA := step_A_nat hm6 (x := a + 3) (y := a + 2) (x₁ := a + 4) (y₁ := a + 4)
    (by omega) rfl (by omega)
  have hb3 := seg_bulk_II hm6 (a + 4) (a + 4) (2 * q - a - 4) (2 * q) (by omega)
    (by intro s hs; omega)
  rw [ZMod.natCast_self] at hb3
  have htot := firstReturn_of_step_seg h0
    (seg_comp hb1 (seg_comp hsR (seg_comp hb2 (seg_comp hsA hb3))))
  rwa [show c - 1 + (1 + (c + (1 + (2 * q - a - 4)))) + 1 = 2 * q - 2 by omega,
    show ((a + 4 : ℕ) : ZMod (2 * q)) = x + 4 by rw [← hxa]; push_cast; rfl] at htot

private lemma ret_mid_odd {m q c : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q)
    {x : ZMod m} (hx : x.val = 2 * c + 1) (hx3 : 3 ≤ x.val) (hx_le : x.val ≤ m - 7) :
    IsFirstReturnTime (routeER0CaseIIXY m) (L_lane m) (x, 0) (routeERho0CaseII m x) ∧
      ((routeER0CaseIIXY m)^[routeERho0CaseII m x]) (x, 0) = (routeET0CaseII m x, 0) := by
  subst hm; have hm10 : 10 ≤ 2 * q := by omega
  have hm6 : 6 ≤ 2 * q := by omega
  have := nz6 hm6; set a := 2 * c + 1
  have hxa : ((a : ℕ) : ZMod (2 * q)) = x := by rw [← hx, ZMod.natCast_zmod_val]
  rw [routeERho0CaseII_of_one_le_le_sub_seven hm10 (by omega) hx_le,
    routeET0CaseII_of_three_le_le_sub_seven hx3 hx_le]
  have h0 := step0_B_nat hm6 (x := a) (x₁ := a + 1) (by omega) rfl; rw [hxa] at h0
  have hb1 := seg_bulk_II hm6 (a + 1) 1 (a - 1) a (by omega) (by intro s hs; omega)
  have hsA := step_A_nat hm6 (x := a + 1) (y := a) (x₁ := a + 2) (y₁ := a + 2)
    (by omega) rfl (by omega)
  have hb2 := seg_bulk_II hm6 (a + 2) (a + 2) (q - c - 2) (q + c + 1) (by omega)
    (by intro s hs; omega)
  have hsR := step_R_nat hm6 (x := a + 2) (y := q + c + 1) (x₁ := a + 4) (y₁ := q + c + 3)
    (by omega) (by omega) (.inr (by omega)) (by omega)
  have hb3 := seg_bulk_II hm6 (a + 4) (q + c + 3) (q - c - 3) (2 * q) (by omega)
    (by intro s hs; omega)
  rw [ZMod.natCast_self] at hb3
  have htot := firstReturn_of_step_seg h0
    (seg_comp hb1 (seg_comp hsA (seg_comp hb2 (seg_comp hsR hb3))))
  rwa [show a - 1 + (1 + (q - c - 2 + (1 + (q - c - 3)))) + 1 = 2 * q - 2 by omega,
    show ((a + 4 : ℕ) : ZMod (2 * q)) = x + 4 by rw [← hxa]; push_cast; rfl] at htot

private lemma ret_neg_six {m q : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER0CaseIIXY m) (L_lane m) (-6, 0) (routeERho0CaseII m (-6)) ∧
      ((routeER0CaseIIXY m)^[routeERho0CaseII m (-6)]) (-6, 0) = (routeET0CaseII m (-6), 0) := by
  subst hm; have hm10 : 10 ≤ 2 * q := by omega
  have hm6 : 6 ≤ 2 * q := by omega
  rw [routeERho0CaseII_neg_six hm10, routeET0CaseII_neg_six hm10]
  have h0 : routeER0CaseIIXY (2 * q) (-6, 0) =
      (((2 * q - 5 : ℕ) : ZMod (2 * q)), ((1 : ℕ) : ZMod (2 * q))) := by
    simpa using step0_B_sub hm6 (k := 6) (x₁ := 2 * q - 5) (by omega) (by omega)
  have hb1 := seg_bulk_II hm6 (2 * q - 5) 1 (q - 4) (q - 3) (by omega) (by intro s hs; omega)
  have hsR1 := step_R_nat hm6 (x := 2 * q - 5) (y := q - 3) (x₁ := 2 * q - 3) (y₁ := q - 1)
    (by omega) (by omega) (.inl (by omega)) (by omega)
  have hb2 := seg_bulk_II hm6 (2 * q - 3) (q - 1) (q - 3) (2 * q - 4) (by omega)
    (by intro s hs; omega)
  have hsA := step_A_nat hm6 (x := 2 * q - 3) (y := 2 * q - 4) (x₁ := 2 * q - 2) (y₁ := 2 * q - 2)
    (by omega) (by omega) (by omega)
  have hsQ := seg_step_eq (x := 2 * q - 2) (y := 2 * q - 2) (x' := 1) (y' := 1)
    (by omega) (by omega) (by rw [zmod_natCast_sub_k (by omega)]; norm_num)
    (by rw [zmod_natCast_sub_k (by omega)]; norm_num) (by norm_num) (by norm_num)
    (routeER0CaseIIXY_apply_neg_two_neg_two hm6)
  have hsS := seg_step_eq (x := 1) (y := 1) (x' := 0) (y' := 1) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (routeER0CaseIIXY_apply_one_one hm6)
  have hsB := seg_step_eq (x := 0) (y := 1) (x' := 1) (y' := 2) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (routeER0CaseIIXY_apply_zero_one hm6)
  have hb3 := seg_bulk_II hm6 1 2 (q - 2) q (by omega) (by intro s hs; omega)
  have hsR2 := step_R_nat hm6 (x := 1) (y := q) (x₁ := 3) (y₁ := q + 2)
    (by omega) (by omega) (.inr (by omega)) (by omega)
  have hb4 := seg_bulk_II hm6 3 (q + 2) (q - 2) (2 * q) (by omega) (by intro s hs; omega)
  rw [ZMod.natCast_self] at hb4
  have htot := firstReturn_of_step_seg h0 (seg_comp hb1 (seg_comp hsR1 (seg_comp hb2 (seg_comp hsA
    (seg_comp hsQ (seg_comp hsS (seg_comp hsB (seg_comp hb3 (seg_comp hsR2 hb4)))))))))
  rwa [show q - 4 + (1 + (q - 3 + (1 + (1 + (1 + (1 + (q - 2 + (1 + (q - 2))))))))) + 1 =
    2 * (2 * q) - 4 by omega, show ((3 : ℕ) : ZMod (2 * q)) = 3 from by norm_num] at htot

private lemma ret_neg_five {m q : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER0CaseIIXY m) (L_lane m) (-5, 0) (routeERho0CaseII m (-5)) ∧
      ((routeER0CaseIIXY m)^[routeERho0CaseII m (-5)]) (-5, 0) = (routeET0CaseII m (-5), 0) := by
  subst hm; have hm10 : 10 ≤ 2 * q := by omega
  have hm6 : 6 ≤ 2 * q := by omega
  rw [routeERho0CaseII_neg_five hm10, routeET0CaseII_neg_five hm10]
  have h0 : routeER0CaseIIXY (2 * q) (-5, 0) =
      (((2 * q - 4 : ℕ) : ZMod (2 * q)), ((1 : ℕ) : ZMod (2 * q))) := by
    simpa using step0_B_sub hm6 (k := 5) (x₁ := 2 * q - 4) (by omega) (by omega)
  have hb1 := seg_bulk_II hm6 (2 * q - 4) 1 (2 * q - 6) (2 * q - 5) (by omega)
    (by intro s hs; omega)
  have hsA := step_A_nat hm6 (x := 2 * q - 4) (y := 2 * q - 5) (x₁ := 2 * q - 3) (y₁ := 2 * q - 3)
    (by omega) (by omega) (by omega)
  have hb2 := seg_bulk_II hm6 (2 * q - 3) (2 * q - 3) 1 (2 * q - 2) (by omega)
    (by intro s hs; omega)
  have hsB1 := seg_step_eq (x := 2 * q - 3) (y := 2 * q - 2) (x' := 2 * q - 2) (y' := 2 * q - 1)
    (by omega) (by omega) (by rw [zmod_natCast_sub_k (by omega)]; norm_num)
    (by rw [zmod_natCast_sub_k (by omega)]; norm_num)
    (by rw [zmod_natCast_sub_k (by omega)]; norm_num)
    (by rw [zmod_natCast_sub_k (by omega)]; norm_num)
    (routeER0CaseIIXY_apply_neg_three_neg_two hm6)
  have hsB2 := seg_step_eq (x := 2 * q - 2) (y := 2 * q - 1) (x' := 2 * q - 1) (y' := 2 * q)
    (by omega) (by omega) (by rw [zmod_natCast_sub_k (by omega)]; norm_num)
    (by rw [zmod_natCast_sub_k (by omega)]; norm_num)
    (by rw [zmod_natCast_sub_k (by omega)]; norm_num) (ZMod.natCast_self (2 * q))
    (routeER0CaseIIXY_apply_neg_two_neg_one hm6)
  rw [ZMod.natCast_self] at hsB2
  have htot := firstReturn_of_step_seg h0
    (seg_comp hb1 (seg_comp hsA (seg_comp hb2 (seg_comp hsB1 hsB2))))
  rwa [show 2 * q - 6 + (1 + (1 + (1 + 1))) + 1 = 2 * q - 1 by omega,
    zmod_natCast_sub_k (k := 1) (by omega), Nat.cast_one] at htot

private lemma ret_neg_four {m q : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER0CaseIIXY m) (L_lane m) (-4, 0) (routeERho0CaseII m (-4)) ∧
      ((routeER0CaseIIXY m)^[routeERho0CaseII m (-4)]) (-4, 0) = (routeET0CaseII m (-4), 0) := by
  subst hm; have hm10 : 10 ≤ 2 * q := by omega
  have hm6 : 6 ≤ 2 * q := by omega
  rw [routeERho0CaseII_neg_four hm10, routeET0CaseII_neg_four hm10]
  have h0 : routeER0CaseIIXY (2 * q) (-4, 0) =
      (((2 * q - 3 : ℕ) : ZMod (2 * q)), ((1 : ℕ) : ZMod (2 * q))) := by
    simpa using step0_B_sub hm6 (k := 4) (x₁ := 2 * q - 3) (by omega) (by omega)
  have hb1 := seg_bulk_II hm6 (2 * q - 3) 1 (q - 3) (q - 2) (by omega) (by intro s hs; omega)
  have hsR := step_R_nat hm6 (x := 2 * q - 3) (y := q - 2) (x₁ := 2 * q - 1) (y₁ := q)
    (by omega) (by omega) (.inl (by omega)) (by omega)
  have hb2 := seg_bulk_II hm6 (2 * q - 1) q (q - 2) (2 * q - 2) (by omega) (by intro s hs; omega)
  have hsA := step_A_nat hm6 (x := 2 * q - 1) (y := 2 * q - 2) (x₁ := 2 * q) (y₁ := 2 * q)
    (by omega) (by omega) (by omega)
  rw [ZMod.natCast_self] at hsA
  have htot := firstReturn_of_step_seg h0 (seg_comp hb1 (seg_comp hsR (seg_comp hb2 hsA)))
  rwa [show q - 3 + (1 + (q - 2 + 1)) + 1 = 2 * q - 2 by omega] at htot

private lemma ret_neg_three {m q : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER0CaseIIXY m) (L_lane m) (-3, 0) (routeERho0CaseII m (-3)) ∧
      ((routeER0CaseIIXY m)^[routeERho0CaseII m (-3)]) (-3, 0) = (routeET0CaseII m (-3), 0) := by
  subst hm; have hm10 : 10 ≤ 2 * q := by omega
  have hm6 : 6 ≤ 2 * q := by omega
  rw [routeERho0CaseII_neg_three hm10, routeET0CaseII_neg_three hm10]
  have h0 : routeER0CaseIIXY (2 * q) (-3, 0) =
      (((2 * q - 2 : ℕ) : ZMod (2 * q)), ((1 : ℕ) : ZMod (2 * q))) := by
    simpa using step0_B_sub hm6 (k := 3) (x₁ := 2 * q - 2) (by omega) (by omega)
  have hb1 := seg_bulk_II hm6 (2 * q - 2) 1 (2 * q - 4) (2 * q - 3) (by omega)
    (by intro s hs; omega)
  have hsA := step_A_nat hm6 (x := 2 * q - 2) (y := 2 * q - 3) (x₁ := 2 * q - 1) (y₁ := 2 * q - 1)
    (by omega) (by omega) (by omega)
  have hsQ := seg_step_eq (x := 2 * q - 1) (y := 2 * q - 1) (x' := 2) (y' := 2)
    (by omega) (by omega) (by rw [zmod_natCast_sub_k (by omega)]; norm_num)
    (by rw [zmod_natCast_sub_k (by omega)]; norm_num) (by norm_num) (by norm_num)
    (routeER0CaseIIXY_apply_neg_one_neg_one hm6)
  have hb2 := seg_bulk_II hm6 2 2 (2 * q - 2) (2 * q) (by omega) (by intro s hs; omega)
  rw [ZMod.natCast_self] at hb2
  have htot := firstReturn_of_step_seg h0 (seg_comp hb1 (seg_comp hsA (seg_comp hsQ hb2)))
  rwa [show 2 * q - 4 + (1 + (1 + (2 * q - 2))) + 1 = 2 * (2 * q) - 3 by omega,
    show ((2 : ℕ) : ZMod (2 * q)) = 2 from by norm_num] at htot

private lemma ret_neg_two {m q : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER0CaseIIXY m) (L_lane m) (-2, 0) (routeERho0CaseII m (-2)) ∧
      ((routeER0CaseIIXY m)^[routeERho0CaseII m (-2)]) (-2, 0) = (routeET0CaseII m (-2), 0) := by
  subst hm; have hm10 : 10 ≤ 2 * q := by omega
  have hm6 : 6 ≤ 2 * q := by omega
  rw [routeERho0CaseII_neg_two hm10, routeET0CaseII_neg_two hm10]
  have h0 : routeER0CaseIIXY (2 * q) (-2, 0) =
      (((0 : ℕ) : ZMod (2 * q)), ((2 : ℕ) : ZMod (2 * q))) := by
    rw [routeER0CaseIIXY_apply_neg_two_zero hm6]; norm_num
  have hb1 := seg_bulk_II hm6 0 2 (2 * q - 3) (2 * q - 1) (by omega) (by intro s hs; omega)
  have hsR1 := seg_step_eq (x := 0) (y := 2 * q - 1) (x' := 2) (y' := 1) (by omega) (by omega)
    (by norm_num) (by rw [zmod_natCast_sub_k (by omega)]; norm_num) (by norm_num) (by norm_num)
    (routeER0CaseIIXY_apply_zero_neg_one hm6)
  have hsA := step_A_nat hm6 (x := 2) (y := 1) (x₁ := 3) (y₁ := 3) (by omega) rfl (by omega)
  have hb2 := seg_bulk_II hm6 3 3 (q - 2) (q + 1) (by omega) (by intro s hs; omega)
  have hsR2 := step_R_nat hm6 (x := 3) (y := q + 1) (x₁ := 5) (y₁ := q + 3)
    (by omega) (by omega) (.inr (by omega)) (by omega)
  have hb3 := seg_bulk_II hm6 5 (q + 3) (q - 3) (2 * q) (by omega) (by intro s hs; omega)
  rw [ZMod.natCast_self] at hb3
  have htot := firstReturn_of_step_seg h0
    (seg_comp hb1 (seg_comp hsR1 (seg_comp hsA (seg_comp hb2 (seg_comp hsR2 hb3)))))
  rwa [show 2 * q - 3 + (1 + (1 + (q - 2 + (1 + (q - 3))))) + 1 = 2 * (2 * q) - 4 by omega,
    show ((5 : ℕ) : ZMod (2 * q)) = 5 from by norm_num] at htot

private lemma ret_neg_one {m q : ℕ} (hq : 5 ≤ q) (hm : m = 2 * q) :
    IsFirstReturnTime (routeER0CaseIIXY m) (L_lane m) (-1, 0) (routeERho0CaseII m (-1)) ∧
      ((routeER0CaseIIXY m)^[routeERho0CaseII m (-1)]) (-1, 0) = (routeET0CaseII m (-1), 0) := by
  subst hm; have hm10 : 10 ≤ 2 * q := by omega
  have hm6 : 6 ≤ 2 * q := by omega
  rw [routeERho0CaseII_neg_one hm10, routeET0CaseII_neg_one hm10]
  have h0 : routeER0CaseIIXY (2 * q) (-1, 0) =
      (((2 * q - 1 : ℕ) : ZMod (2 * q)), ((1 : ℕ) : ZMod (2 * q))) := by
    have := nz6 hm6
    rw [routeER0CaseIIXY_apply_generic (fun h ↦ z0n1 hm6 (congrArg Prod.fst h).symm)
      (by rintro (h | h) <;>
        (simp only [Prod.ext_iff, ← (ZMod.val_injective (2 * q)).eq_iff, v0, vN1 hm6, vN2 hm6] at h;
          omega))
      (by rintro (⟨hxy, _⟩ | h | h)
          · exact z1n1 hm6 (by simpa using hxy.symm)
          · simp only [Prod.ext_iff, ← (ZMod.val_injective (2 * q)).eq_iff, vN1 hm6, vN2 hm6] at h;
            omega
          · exact z0n1 hm6 (congrArg Prod.snd h))
      (fun h ↦ z1n1 hm6 (congrArg Prod.fst h).symm)
      (by rintro ⟨hxy, _, _⟩; exact z1n1 hm6 (by simpa using hxy.symm))
      (by rintro (⟨_, _, hle⟩ | h | h | h)
          · rw [vN1 hm6] at hle; omega
          · simp only [Prod.ext_iff, ← (ZMod.val_injective (2 * q)).eq_iff, v0, v1 hm6, vN1 hm6]
              at h; omega
          · simp only [Prod.ext_iff, ← (ZMod.val_injective (2 * q)).eq_iff, v0, vN1 hm6, vN2 hm6,
              vN3 hm6] at h; omega
          · simp only [Prod.ext_iff, ← (ZMod.val_injective (2 * q)).eq_iff, v0, vN1 hm6, vN2 hm6]
              at h; omega)]
    rw [zmod_natCast_sub_k (k := 1) (by omega), Nat.cast_one]; ext <;> simp
  have hb1 := seg_bulk_II hm6 (2 * q - 1) 1 (q - 2) (q - 1) (by omega) (by intro s hs; omega)
  have hsR := step_R_nat hm6 (x := 2 * q - 1) (y := q - 1) (x₁ := 2 * q + 1) (y₁ := q + 1)
    (by omega) (by omega) (.inl (by omega)) (by omega)
  rw [show ((2 * q + 1 : ℕ) : ZMod (2 * q)) = ((1 : ℕ) : ZMod (2 * q)) by simp] at hsR
  have hb2 := seg_bulk_II hm6 1 (q + 1) (q - 1) (2 * q) (by omega) (by intro s hs; omega)
  rw [ZMod.natCast_self] at hb2
  have htot := firstReturn_of_step_seg h0 (seg_comp hb1 (seg_comp hsR hb2))
  rwa [show q - 2 + (1 + (q - 1)) + 1 = 2 * q - 1 by omega, Nat.cast_one] at htot

/-- First-return map `routeET0CaseII` and return times `routeERho0CaseII` of `routeER0CaseIIXY`
on `L_lane m` for even `10 ≤ m` (in particular whenever `6 ≤ m`, `Even m`, and `m % 6 = 4`). -/
theorem routeER0CaseIIXY_firstReturn {m : ℕ} (hm : 10 ≤ m) (heven : Even m) (x : ZMod m) :
    IsFirstReturnTime (routeER0CaseIIXY m) (L_lane m) (x, 0) (routeERho0CaseII m x) ∧
      ((routeER0CaseIIXY m)^[routeERho0CaseII m x]) (x, 0) = (routeET0CaseII m x, 0) := by
  have hm6 : 6 ≤ m := by omega
  have : NeZero m := nz6 hm6
  have hxlt : x.val < m := ZMod.val_lt x
  obtain ⟨q, hq_eq⟩ := heven; have hqm : m = 2 * q := by omega
  by_cases h0 : x.val = 0
  · obtain rfl : x = 0 := (ZMod.val_eq_zero x).mp h0
    rw [routeERho0CaseII_zero, routeET0CaseII_zero]
    refine ⟨⟨Nat.zero_lt_one, by simp [routeER0CaseIIXY_apply_zero_zero], fun _ _ hk ↦ by omega⟩,
      by simp [routeER0CaseIIXY_apply_zero_zero]⟩
  · by_cases h1 : x.val = 1
    · obtain rfl : x = 1 := (ZMod.val_injective m) (by rw [h1, v1 hm6])
      exact ret_one (by omega) hqm
    · by_cases h2 : x.val = 2
      · obtain rfl : x = 2 := (ZMod.val_injective m) (by rw [h2, v2 hm6])
        exact ret_two (by omega) hqm
      · by_cases hmid : x.val ≤ m - 7
        · rcases Nat.even_or_odd x.val with ⟨c, _⟩ | ⟨c, _⟩
          · exact ret_mid_even (by omega) hqm (c := c) (by omega) (by omega) hmid
          · exact ret_mid_odd (by omega) hqm (c := c) (by omega) (by omega) hmid
        · rcases (by omega : x.val = m - 6 ∨ x.val = m - 5 ∨ x.val = m - 4 ∨
              x.val = m - 3 ∨ x.val = m - 2 ∨ x.val = m - 1) with h | h | h | h | h | h
          · obtain rfl : x = -6 := by simpa using zmod_eq_neg_k (k := 6) (by omega) h
            exact ret_neg_six (by omega) hqm
          · obtain rfl : x = -5 := by simpa using zmod_eq_neg_k (k := 5) (by omega) h
            exact ret_neg_five (by omega) hqm
          · obtain rfl : x = -4 := by simpa using zmod_eq_neg_k (k := 4) (by omega) h
            exact ret_neg_four (by omega) hqm
          · obtain rfl : x = -3 := by simpa using zmod_eq_neg_k (k := 3) (by omega) h
            exact ret_neg_three (by omega) hqm
          · obtain rfl : x = -2 := by simpa using zmod_eq_neg_k (k := 2) (by omega) h
            exact ret_neg_two (by omega) hqm
          · obtain rfl : x = -1 := by simpa using zmod_eq_neg_k (k := 1) (by omega) h
            exact ret_neg_one (by omega) hqm

/-- First-return time component of `routeER0CaseIIXY_firstReturn`. -/
theorem routeER0CaseIIXY_isFirstReturnTime {m : ℕ} (hm : 10 ≤ m) (heven : Even m) (x : ZMod m) :
    IsFirstReturnTime (routeER0CaseIIXY m) (L_lane m) (x, 0) (routeERho0CaseII m x) :=
  (routeER0CaseIIXY_firstReturn hm heven x).1

/-- Return-map iterate component of `routeER0CaseIIXY_firstReturn`. -/
theorem routeER0CaseIIXY_firstReturn_eq {m : ℕ} (hm : 10 ≤ m) (heven : Even m) (x : ZMod m) :
    ((routeER0CaseIIXY m)^[routeERho0CaseII m x]) (x, 0) = (routeET0CaseII m x, 0) :=
  (routeER0CaseIIXY_firstReturn hm heven x).2

private lemma sum_rho0_caseII_nat {m : ℕ} (hm : 10 ≤ m) :
    (m - 7) * (m - 2) + 1 + (2 * m - 4) + (m - 1) + (m - 2) +
      (2 * m - 3) + (2 * m - 4) + (m - 1) = m ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
  rw [show k + 7 - 7 = k by omega, show k + 7 - 2 = k + 5 by omega,
    show 2 * (k + 7) - 4 = 2 * k + 10 by omega, show k + 7 - 1 = k + 6 by omega,
    show 2 * (k + 7) - 3 = 2 * k + 11 by omega]; ring

/-- Sum of Color 0 Case II first-return times equals `m ^ 2` for all `10 ≤ m`. -/
theorem sum_routeERho0CaseII {m : ℕ} [NeZero m] (hm : 10 ≤ m) :
    ∑ x : ZMod m, routeERho0CaseII m x = m ^ 2 := by
  have heq : ∑ x : ZMod m, routeERho0CaseII m x =
      ∑ i ∈ Finset.range m, routeERho0CaseII m (i : ZMod m) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ routeERho0CaseII m (i : ZMod m))]
    refine (Fintype.sum_bijective (fun i : Fin m ↦ (i.val : ZMod m)) ?_ _ _ fun _ ↦ rfl).symm
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, by simp⟩
    have hv := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hv
    exact Fin.ext hv
  have hmid : ∑ i ∈ Finset.range (m - 7), routeERho0CaseII m ((i + 1 : ℕ) : ZMod m) =
      (m - 7) * (m - 2) := by
    calc ∑ i ∈ Finset.range (m - 7), routeERho0CaseII m ((i + 1 : ℕ) : ZMod m)
        = ∑ _ ∈ Finset.range (m - 7), (m - 2) := Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_range] at hi
          refine routeERho0CaseII_of_one_le_le_sub_seven hm ?_ ?_ <;>
            rw [ZMod.val_natCast_of_lt (by omega)] <;> omega
      _ = (m - 7) * (m - 2) := by simp
  rw [heq,
    show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ,
    show Finset.range (m - 1) = Finset.range ((m - 2) + 1) by congr 1; omega, Finset.sum_range_succ,
    show Finset.range (m - 2) = Finset.range ((m - 3) + 1) by congr 1; omega, Finset.sum_range_succ,
    show Finset.range (m - 3) = Finset.range ((m - 4) + 1) by congr 1; omega, Finset.sum_range_succ,
    show Finset.range (m - 4) = Finset.range ((m - 5) + 1) by congr 1; omega, Finset.sum_range_succ,
    show Finset.range (m - 5) = Finset.range ((m - 6) + 1) by congr 1; omega, Finset.sum_range_succ,
    show Finset.range (m - 6) = Finset.range ((m - 7) + 1) by congr 1; omega,
    Finset.sum_range_succ',
    show routeERho0CaseII m ((0 : ℕ) : ZMod m) = 1 by simp [routeERho0CaseII_zero], hmid,
    show routeERho0CaseII m ((m - 6 : ℕ) : ZMod m) = 2 * m - 4 by
      rw [zmod_natCast_sub_k (k := 6) (by omega)]; norm_num [routeERho0CaseII_neg_six hm],
    show routeERho0CaseII m ((m - 5 : ℕ) : ZMod m) = m - 1 by
      rw [zmod_natCast_sub_k (k := 5) (by omega)]; norm_num [routeERho0CaseII_neg_five hm],
    show routeERho0CaseII m ((m - 4 : ℕ) : ZMod m) = m - 2 by
      rw [zmod_natCast_sub_k (k := 4) (by omega)]; norm_num [routeERho0CaseII_neg_four hm],
    show routeERho0CaseII m ((m - 3 : ℕ) : ZMod m) = 2 * m - 3 by
      rw [zmod_natCast_sub_k (k := 3) (by omega)]; norm_num [routeERho0CaseII_neg_three hm],
    show routeERho0CaseII m ((m - 2 : ℕ) : ZMod m) = 2 * m - 4 by
      rw [zmod_natCast_sub_k (k := 2) (by omega)]; norm_num [routeERho0CaseII_neg_two hm],
    show routeERho0CaseII m ((m - 1 : ℕ) : ZMod m) = m - 1 by
      rw [zmod_natCast_sub_k (k := 1) (by omega), Nat.cast_one, routeERho0CaseII_neg_one hm]]
  exact sum_rho0_caseII_nat hm

/-- Single-cycle reduction for `routeER0CaseII` from `routeET0CaseII` via first-return counting on
`L_lane m` for even `10 ≤ m`. -/
theorem routeER0CaseII_isSingleCycle_of_lane {m : ℕ} (hm : 10 ≤ m) (heven : Even m)
    (hT : IsSingleCycle (routeET0CaseII m)) :
    IsSingleCycle (routeER0CaseII m) := by
  have : NeZero m := nz6 (by omega)
  exact (routeER0CaseII_isSingleCycle_iff (by omega)).mpr
    (isSingleCycle_of_firstReturn_lane (routeERho0CaseII m)
      (routeER0CaseIIXY_isFirstReturnTime hm heven)
      (routeET0CaseII m) (routeER0CaseIIXY_firstReturn_eq hm heven) hT (sum_routeERho0CaseII hm))

end RouteEColor0CaseIIData

end Papers.arxiv_2603_24708
