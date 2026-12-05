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
# Route E Color 0 Case I Return Map and First-Return Data

Formalizes Appendix C.4.1 (`\label{app:routeE-cycle}`, Color 0 Case I) of SangHyun Park,
*"Hamilton decompositions of the directed 3-torus: a return-map and odometer view"*
(`arXiv:2603.24708`), under standard Lean axioms:

1. **Bulk-coordinate form of $R_0$**:
   `routeER0CaseIXY`, its branch evaluation lemmas, and the exact conjugation identity
   `routeER0CaseIXY_conj` relating `routeER0CaseI` to `routeER0CaseIXY` via `routeEPhi0` for all
   `6 ≤ m` (supporting both Case I `m ≡ 0, 2 [MOD 6]` and the primary Route E geometry).
2. **First-return map and return times on $L_0$**:
   `routeET0CaseI`, `routeERho0CaseI`, branch evaluation lemmas, `routeER0CaseIXY_firstReturn`,
   return-time sum `sum_routeERho0CaseI` (`= m ^ 2`), and the lane single-cycle reduction
   `routeER0CaseI_isSingleCycle_of_lane`.

## Main declarations

- `Papers.arxiv_2603_24708.routeER0CaseIXY`, `routeER0CaseIXY_conj`
- `Papers.arxiv_2603_24708.routeET0CaseI`, `routeERho0CaseI`, `routeER0CaseIXY_firstReturn`,
  `sum_routeERho0CaseI`, `routeER0CaseI_isSingleCycle_of_lane`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Lemma `\label{lem:R0-caseI-xy}`: `routeER0CaseIXY`, `routeER0CaseIXY_conj`.
  - Proposition `\label{prop:R0-caseI-data}`: `routeET0CaseI`, `routeERho0CaseI`,
    `routeER0CaseIXY_firstReturn`, `sum_routeERho0CaseI`.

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
private lemma vN1 {m : ℕ} (hm : 6 ≤ m) : (-1 : ZMod m).val = m - 1 := zmod_val_neg_one (by omega)
private lemma vN2 {m : ℕ} (hm : 6 ≤ m) : (-2 : ZMod m).val = m - 2 := zmod_val_neg_two (by omega)

private lemma zmod_natCast_sub_k {m k : ℕ} (hk : k ≤ m) :
    ((m - k : ℕ) : ZMod m) = -(k : ZMod m) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← Nat.cast_add, Nat.sub_add_cancel hk, ZMod.natCast_self]

private lemma zmod_val_neg_k {m k : ℕ} (hk0 : 0 < k) (hkm : k ≤ m) :
    (-(k : ZMod m)).val = m - k := by
  rw [← zmod_natCast_sub_k hkm, ZMod.val_natCast_of_lt (by omega)]

private lemma vN3 {m : ℕ} (hm : 6 ≤ m) : (-3 : ZMod m).val = m - 3 := by
  simpa using zmod_val_neg_k (m := m) (k := 3) (by omega) (by omega)
private lemma vN4 {m : ℕ} (hm : 6 ≤ m) : (-4 : ZMod m).val = m - 4 := by
  simpa using zmod_val_neg_k (m := m) (k := 4) (by omega) (by omega)

private lemma zne {m : ℕ} {a b : ZMod m} (h : a.val ≠ b.val) : a ≠ b :=
  fun e ↦ h (congrArg ZMod.val e)
private lemma z01 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ 1 := zne (by rw [v0, v1 hm]; omega)
private lemma z02 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ 2 := zne (by rw [v0, v2 hm]; omega)
private lemma z0n1 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ -1 := zne (by rw [v0, vN1 hm]; omega)
private lemma z0n2 {m : ℕ} (hm : 6 ≤ m) : (0 : ZMod m) ≠ -2 := zne (by rw [v0, vN2 hm]; omega)
private lemma z1n1 {m : ℕ} (hm : 6 ≤ m) : (1 : ZMod m) ≠ -1 := zne (by rw [v1 hm, vN1 hm]; omega)
private lemma zn1n2 {m : ℕ} (hm : 6 ≤ m) : (-1 : ZMod m) ≠ -2 :=
  zne (by rw [vN1 hm, vN2 hm]; omega)
private lemma zn20 {m : ℕ} (hm : 6 ≤ m) : (-2 : ZMod m) ≠ 0 := zne (by rw [vN2 hm, v0]; omega)
private lemma zn21 {m : ℕ} (hm : 6 ≤ m) : (-2 : ZMod m) ≠ 1 := zne (by rw [vN2 hm, v1 hm]; omega)

private lemma zmod_add_val_of_lt {m : ℕ} {x : ZMod m} {b : ℕ} (h : x.val + b < m) :
    (x + (b : ZMod m)).val = x.val + b := by
  have : NeZero m := ⟨by omega⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt h]

end Helpers

/-! ### 2. Bulk-Coordinate Return Map -/

section RouteER0CaseIXY

/-- Color 0 Case I return map in bulk coordinates $(x, y) = \Phi_0(i, k) = (i + 2k, k)$. -/
def routeER0CaseIXY (m : ℕ) (z : ZMod m × ZMod m) : ZMod m × ZMod m :=
  if z = (0, 0) then (-2, 0)
  else if z = (-1, -1) then (2, 2)
  else if z = (-2, 0) then (0, 2)
  else if z = (1, 1) then (0, 1)
  else if z.1 = z.2 + 1 ∧ z ≠ (1, 0) then (z.1 + 1, z.2 + 2)
  else if (z.2 = 0 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨ z = (0, 1) ∨ z = (-2, -1) then
    (z.1 + 1, z.2 + 1)
  else (z.1, z.2 + 1)

/-- Definitional unfolding of `routeER0CaseIXY`. -/
lemma routeER0CaseIXY_def (m : ℕ) (z : ZMod m × ZMod m) :
    routeER0CaseIXY m z =
      if z = (0, 0) then (-2, 0)
      else if z = (-1, -1) then (2, 2)
      else if z = (-2, 0) then (0, 2)
      else if z = (1, 1) then (0, 1)
      else if z.1 = z.2 + 1 ∧ z ≠ (1, 0) then (z.1 + 1, z.2 + 2)
      else if (z.2 = 0 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨ z = (0, 1) ∨ z = (-2, -1) then
        (z.1 + 1, z.2 + 1)
      else (z.1, z.2 + 1) := by rfl

/-- Branch 1 ($P$) of `routeER0CaseIXY` at `(0, 0)`. -/
@[simp] theorem routeER0CaseIXY_apply_zero_zero (m : ℕ) :
    routeER0CaseIXY m (0, 0) = (-2, 0) := by rw [routeER0CaseIXY_def, ite_true_eq rfl]

/-- Branch 2 ($Q$) of `routeER0CaseIXY` at `(-1, -1)` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseIXY_apply_neg_one_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseIXY m (-1, -1) = (2, 2) := by
  rw [routeER0CaseIXY_def, ite_false_eq (fun h ↦ z0n1 hm (congrArg Prod.fst h).symm),
    ite_true_eq rfl]

/-- Branch 3 ($R$) of `routeER0CaseIXY` at `(-2, 0)` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseIXY_apply_neg_two_zero {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseIXY m (-2, 0) = (0, 2) := by
  rw [routeER0CaseIXY_def, ite_false_eq (fun h ↦ z0n2 hm (congrArg Prod.fst h).symm),
    ite_false_eq (fun h ↦ zn1n2 hm (congrArg Prod.fst h).symm), ite_true_eq rfl]

/-- Branch 4 ($S$) of `routeER0CaseIXY` at `(1, 1)` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseIXY_apply_one_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseIXY m (1, 1) = (0, 1) := by
  rw [routeER0CaseIXY_def, ite_false_eq (fun h ↦ z01 hm (congrArg Prod.fst h).symm),
    ite_false_eq (fun h ↦ z1n1 hm (congrArg Prod.fst h)),
    ite_false_eq (fun h ↦ z01 hm (congrArg Prod.snd h).symm), ite_true_eq rfl]

/-- Branch 5 ($A$) of `routeER0CaseIXY` on `x = y + 1` away from `(1, 0)` for `6 ≤ m`. -/
theorem routeER0CaseIXY_apply_branchA {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h1 : z.1 = z.2 + 1) (h2 : z ≠ (1, 0)) :
    routeER0CaseIXY m z = (z.1 + 1, z.2 + 2) := by
  rw [routeER0CaseIXY_def,
    ite_false_eq (by rintro rfl; simp only [zero_add] at h1; exact z01 hm h1),
    ite_false_eq (by rintro rfl; exact z0n1 hm (by ring_nf at h1; exact h1.symm)),
    ite_false_eq (by rintro rfl; simp only [zero_add] at h1; exact zn21 hm h1),
    ite_false_eq (by rintro rfl; exact z01 hm (add_left_cancel ((add_zero 1).trans h1))),
    ite_true_eq ⟨h1, h2⟩]

/-- Branch 6 ($B$) of `routeER0CaseIXY` for `6 ≤ m`. -/
theorem routeER0CaseIXY_apply_branchB {m : ℕ} (hm : 6 ≤ m) {z : ZMod m × ZMod m}
    (h : (z.2 = 0 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨ z = (0, 1) ∨ z = (-2, -1)) :
    routeER0CaseIXY m z = (z.1 + 1, z.2 + 1) := by
  have : NeZero m := nz6 hm
  rw [routeER0CaseIXY_def]
  split_ifs with h1 h2 h3 h4 h5
  all_goals try exact rfl
  all_goals try (exfalso; rcases h with ⟨_, _, _⟩ | rfl | rfl <;>
    (simp only [Prod.ext_iff, ← (ZMod.val_injective m).eq_iff,
      v0, v1 hm, vN1 hm, vN2 hm] at *; omega))
  · exfalso; rcases h5 with ⟨hxy, hne⟩
    rcases h with ⟨hy, _, _⟩ | rfl | rfl
    · exact hne (Prod.ext (by rw [hy, zero_add] at hxy; exact hxy) hy)
    · exact z02 hm (by ring_nf at hxy; exact hxy)
    · exact zn20 hm (by ring_nf at hxy; exact hxy)

/-- Point `(0, 1)` in Branch 6 ($B$) of `routeER0CaseIXY` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseIXY_apply_zero_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseIXY m (0, 1) = (1, 2) := by
  rw [routeER0CaseIXY_apply_branchB hm (.inr (.inl rfl))]; ext <;> ring

/-- Point `(-2, -1)` in Branch 6 ($B$) of `routeER0CaseIXY` for `6 ≤ m`. -/
@[simp] theorem routeER0CaseIXY_apply_neg_two_neg_one {m : ℕ} (hm : 6 ≤ m) :
    routeER0CaseIXY m (-2, -1) = (-1, 0) := by
  rw [routeER0CaseIXY_apply_branchB hm (.inr (.inr rfl))]; ext <;> ring

/-- Generic branch ($G$) of `routeER0CaseIXY`. -/
theorem routeER0CaseIXY_apply_generic {m : ℕ} {z : ZMod m × ZMod m}
    (h1 : z ≠ (0, 0)) (h2 : z ≠ (-1, -1)) (h3 : z ≠ (-2, 0)) (h4 : z ≠ (1, 1))
    (h5 : ¬(z.1 = z.2 + 1 ∧ z ≠ (1, 0)))
    (h6 : ¬((z.2 = 0 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨ z = (0, 1) ∨ z = (-2, -1))) :
    routeER0CaseIXY m z = (z.1, z.2 + 1) := by
  rw [routeER0CaseIXY_def, ite_false_eq h1, ite_false_eq h2, ite_false_eq h3, ite_false_eq h4,
    ite_false_eq h5, ite_false_eq h6]

/-- Conjugating `routeER0CaseI` by `routeEPhi0` produces `routeER0CaseIXY` for all `6 ≤ m`. -/
theorem routeER0CaseIXY_conj {m : ℕ} (hm : 6 ≤ m) (z : ZMod m × ZMod m) :
    routeEPhi0 m (routeER0CaseI m ((routeEPhi0 m).symm z)) = routeER0CaseIXY m z := by
  by_cases h1 : z = (0, 0)
  · subst h1; simp [show (routeEPhi0 m).symm (0, 0) = (0, 0) by ext <;> simp]
  by_cases h2 : z = (-1, -1)
  · subst h2
    have hw : (routeEPhi0 m).symm (-1, -1) = (1, -1) := by ext <;> simp; ring
    rw [hw, routeER0CaseI_apply_one_neg_one hm, routeER0CaseIXY_apply_neg_one_neg_one hm]
    ext <;> simp; ring
  by_cases h3 : z = (-2, 0)
  · subst h3
    have hw : (routeEPhi0 m).symm (-2, 0) = (-2, 0) := by ext <;> simp
    rw [hw, routeER0CaseI_apply_neg_two_zero hm, routeER0CaseIXY_apply_neg_two_zero hm]
    ext <;> simp; ring
  by_cases h4 : z = (1, 1)
  · subst h4
    have hw : (routeEPhi0 m).symm (1, 1) = (-1, 1) := by ext <;> simp; ring
    rw [hw, routeER0CaseI_apply_neg_one_one hm, routeER0CaseIXY_apply_one_one hm]
    ext <;> simp
  by_cases h5 : z.1 = z.2 + 1 ∧ z ≠ (1, 0)
  · have hsum : ((routeEPhi0 m).symm z).1 + ((routeEPhi0 m).symm z).2 = 1 := by
      simp [h5.1]; ring
    have hne : (routeEPhi0 m).symm z ≠ (1, 0) := fun h ↦
      h5.2 (by simpa using congrArg (routeEPhi0 m) h)
    rw [routeER0CaseI_apply_sum_one hm hsum hne, routeER0CaseIXY_apply_branchA hm h5.1 h5.2]
    ext <;> simp; ring
  by_cases h6 : (z.2 = 0 ∧ 1 ≤ z.1.val ∧ z.1.val ≤ m - 3) ∨ z = (0, 1) ∨ z = (-2, -1)
  · have hw6 : (((routeEPhi0 m).symm z).2 = 0 ∧ 1 ≤ ((routeEPhi0 m).symm z).1.val ∧
        ((routeEPhi0 m).symm z).1.val ≤ m - 3) ∨
        (routeEPhi0 m).symm z = (0, -1) ∨ (routeEPhi0 m).symm z = (-2, 1) := by
      rcases h6 with ⟨hy, hlo, hhi⟩ | rfl | rfl
      · exact .inl ⟨by simpa using hy, by simpa [hy] using hlo, by simpa [hy] using hhi⟩
      · exact .inr (.inr (by ext <;> simp))
      · exact .inr (.inl (by ext <;> simp))
    rw [routeER0CaseI_apply_branch6 hm hw6, routeER0CaseIXY_apply_branchB hm h6]
    ext <;> simp; ring
  · have hw1 : (routeEPhi0 m).symm z ≠ (0, 0) := fun h ↦
      h1 (by simpa using congrArg (routeEPhi0 m) h)
    have hw2 : (routeEPhi0 m).symm z ≠ (1, -1) := fun h ↦ h2 (by
      have h' := congrArg (routeEPhi0 m) h
      rw [Equiv.apply_symm_apply, routeEPhi0_apply] at h'
      rw [h']; ext <;> simp; ring)
    have hw3 : (routeEPhi0 m).symm z ≠ (-2, 0) := fun h ↦
      h3 (by simpa using congrArg (routeEPhi0 m) h)
    have hw4 : (routeEPhi0 m).symm z ≠ (-1, 1) := fun h ↦ h4 (by
      have h' := congrArg (routeEPhi0 m) h
      rw [Equiv.apply_symm_apply, routeEPhi0_apply] at h'
      rw [h']; ext <;> simp; ring)
    have hw5 : ¬(((routeEPhi0 m).symm z).1 + ((routeEPhi0 m).symm z).2 = 1 ∧
        (routeEPhi0 m).symm z ≠ (1, 0)) := by
      rintro ⟨hsum, hne⟩; apply h5
      refine ⟨?_, fun h ↦ hne (by rw [h]; ext <;> simp)⟩
      simp only [routeEPhi0_symm_apply] at hsum
      exact eq_add_of_sub_eq' (by rw [← hsum]; ring)
    have hw6 : ¬((((routeEPhi0 m).symm z).2 = 0 ∧ 1 ≤ ((routeEPhi0 m).symm z).1.val ∧
        ((routeEPhi0 m).symm z).1.val ≤ m - 3) ∨
        (routeEPhi0 m).symm z = (0, -1) ∨ (routeEPhi0 m).symm z = (-2, 1)) := by
      rintro (⟨hy, hlo, hhi⟩ | h01 | hn21)
      · have hy' : z.2 = 0 := by simpa using hy
        exact h6 (.inl ⟨hy', by simpa [hy'] using hlo, by simpa [hy'] using hhi⟩)
      · exact h6 (.inr (.inr (by
          have h' := congrArg (routeEPhi0 m) h01
          rw [Equiv.apply_symm_apply, routeEPhi0_apply] at h'
          rw [h']; ext <;> simp)))
      · exact h6 (.inr (.inl (by
          have h' := congrArg (routeEPhi0 m) hn21
          rw [Equiv.apply_symm_apply, routeEPhi0_apply] at h'
          rw [h']; ext <;> simp)))
    rw [routeER0CaseI_apply_generic hw1 hw2 hw3 hw4 hw5 hw6,
      routeER0CaseIXY_apply_generic h1 h2 h3 h4 h5 h6]
    ext <;> simp; ring

/-- Function-equality form of `routeER0CaseIXY_conj`. -/
theorem routeER0CaseIXY_eq_conj {m : ℕ} (hm : 6 ≤ m) :
    routeEPhi0 m ∘ routeER0CaseI m ∘ (routeEPhi0 m).symm = routeER0CaseIXY m :=
  funext (routeER0CaseIXY_conj hm)

/-- Single-cycle equivalence between `routeER0CaseI` and `routeER0CaseIXY` for `6 ≤ m`. -/
theorem routeER0CaseI_isSingleCycle_iff {m : ℕ} (hm : 6 ≤ m) :
    IsSingleCycle (routeER0CaseI m) ↔ IsSingleCycle (routeER0CaseIXY m) := by
  rw [← routeER0CaseIXY_eq_conj hm, isSingleCycle_conj_iff]

end RouteER0CaseIXY

/-! ### 3. First-Return Map and Return Times -/

section RouteEColor0CaseIData

/-- Induced first-return map $T_0$ on $L_0 = \{(x, 0)\}$ for Color 0 Case I. -/
def routeET0CaseI (m : ℕ) (x : ZMod m) : ZMod m :=
  if x.val = 0 then -2
  else if 1 ≤ x.val ∧ x.val ≤ m - 5 then x + 2
  else if x.val = m - 4 then -1
  else if x.val = m - 3 then 2
  else if x.val = m - 2 then 1
  else 0

/-- Definitional unfolding of `routeET0CaseI`. -/
lemma routeET0CaseI_def (m : ℕ) (x : ZMod m) :
    routeET0CaseI m x =
      if x.val = 0 then -2
      else if 1 ≤ x.val ∧ x.val ≤ m - 5 then x + 2
      else if x.val = m - 4 then -1
      else if x.val = m - 3 then 2
      else if x.val = m - 2 then 1
      else 0 := by rfl

/-- Branch `x = 0` of `routeET0CaseI`. -/
@[simp] theorem routeET0CaseI_zero (m : ℕ) : routeET0CaseI m 0 = -2 := by
  rw [routeET0CaseI_def, ite_true_eq ZMod.val_zero]

/-- Branch `1 ≤ x.val ≤ m - 5` of `routeET0CaseI`. -/
theorem routeET0CaseI_of_one_le_le_sub_five {m : ℕ} {x : ZMod m}
    (h1 : 1 ≤ x.val) (h2 : x.val ≤ m - 5) : routeET0CaseI m x = x + 2 := by
  rw [routeET0CaseI_def, ite_false_eq (by omega), ite_true_eq ⟨h1, h2⟩]

/-- Branch `x.val = m - 4` of `routeET0CaseI` for `6 ≤ m`. -/
theorem routeET0CaseI_of_val_sub_four {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} (hx : x.val = m - 4) :
    routeET0CaseI m x = -1 := by
  rw [routeET0CaseI_def]; split_ifs <;> (first | rfl | omega)

/-- Branch `x = -4` of `routeET0CaseI` for `6 ≤ m`. -/
@[simp] theorem routeET0CaseI_neg_four {m : ℕ} (hm : 6 ≤ m) : routeET0CaseI m (-4) = -1 :=
  routeET0CaseI_of_val_sub_four hm (vN4 hm)

/-- Branch `x.val = m - 3` of `routeET0CaseI` for `6 ≤ m`. -/
theorem routeET0CaseI_of_val_sub_three {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} (hx : x.val = m - 3) :
    routeET0CaseI m x = 2 := by
  rw [routeET0CaseI_def]; split_ifs <;> (first | rfl | omega)

/-- Branch `x = -3` of `routeET0CaseI` for `6 ≤ m`. -/
@[simp] theorem routeET0CaseI_neg_three {m : ℕ} (hm : 6 ≤ m) : routeET0CaseI m (-3) = 2 :=
  routeET0CaseI_of_val_sub_three hm (vN3 hm)

/-- Branch `x.val = m - 2` of `routeET0CaseI` for `6 ≤ m`. -/
theorem routeET0CaseI_of_val_sub_two {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} (hx : x.val = m - 2) :
    routeET0CaseI m x = 1 := by
  rw [routeET0CaseI_def]; split_ifs <;> (first | rfl | omega)

/-- Branch `x = -2` of `routeET0CaseI` for `6 ≤ m`. -/
@[simp] theorem routeET0CaseI_neg_two {m : ℕ} (hm : 6 ≤ m) : routeET0CaseI m (-2) = 1 :=
  routeET0CaseI_of_val_sub_two hm (vN2 hm)

/-- Branch `x.val = m - 1` of `routeET0CaseI` for `6 ≤ m`. -/
theorem routeET0CaseI_of_val_sub_one {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} (hx : x.val = m - 1) :
    routeET0CaseI m x = 0 := by
  rw [routeET0CaseI_def]; split_ifs <;> (first | rfl | omega)

/-- Branch `x = -1` of `routeET0CaseI` for `6 ≤ m`. -/
@[simp] theorem routeET0CaseI_neg_one {m : ℕ} (hm : 6 ≤ m) : routeET0CaseI m (-1) = 0 :=
  routeET0CaseI_of_val_sub_one hm (vN1 hm)

/-- First-return times $\rho_0$ to $L_0 = \{(x, 0)\}$ for Color 0 Case I. -/
def routeERho0CaseI (m : ℕ) (x : ZMod m) : ℕ :=
  if x.val = 0 then 1
  else if x.val = m - 3 then 2 * m - 3
  else if x.val = m - 2 then 2 * m - 1
  else m - 1

/-- Definitional unfolding of `routeERho0CaseI`. -/
lemma routeERho0CaseI_def (m : ℕ) (x : ZMod m) :
    routeERho0CaseI m x =
      if x.val = 0 then 1
      else if x.val = m - 3 then 2 * m - 3
      else if x.val = m - 2 then 2 * m - 1
      else m - 1 := by rfl

/-- Branch `x = 0` of `routeERho0CaseI`. -/
@[simp] theorem routeERho0CaseI_zero (m : ℕ) : routeERho0CaseI m 0 = 1 := by
  rw [routeERho0CaseI_def, ite_true_eq ZMod.val_zero]

/-- Branch `1 ≤ x.val ≤ m - 4` of `routeERho0CaseI` for `6 ≤ m`. -/
theorem routeERho0CaseI_of_one_le_le_sub_four {m : ℕ} (hm : 6 ≤ m) {x : ZMod m}
    (h1 : 1 ≤ x.val) (h2 : x.val ≤ m - 4) : routeERho0CaseI m x = m - 1 := by
  rw [routeERho0CaseI_def]; split_ifs <;> (first | rfl | omega)

/-- Branch `x = -4` of `routeERho0CaseI` for `6 ≤ m`. -/
@[simp] theorem routeERho0CaseI_neg_four {m : ℕ} (hm : 6 ≤ m) : routeERho0CaseI m (-4) = m - 1 :=
  routeERho0CaseI_of_one_le_le_sub_four hm (by rw [vN4 hm]; omega) (by rw [vN4 hm])

/-- Branch `x.val = m - 3` of `routeERho0CaseI` for `6 ≤ m`. -/
theorem routeERho0CaseI_of_val_sub_three {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} (hx : x.val = m - 3) :
    routeERho0CaseI m x = 2 * m - 3 := by
  rw [routeERho0CaseI_def]; split_ifs <;> (first | rfl | omega)

/-- Branch `x = -3` of `routeERho0CaseI` for `6 ≤ m`. -/
@[simp] theorem routeERho0CaseI_neg_three {m : ℕ} (hm : 6 ≤ m) :
    routeERho0CaseI m (-3) = 2 * m - 3 :=
  routeERho0CaseI_of_val_sub_three hm (vN3 hm)

/-- Branch `x.val = m - 2` of `routeERho0CaseI` for `6 ≤ m`. -/
theorem routeERho0CaseI_of_val_sub_two {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} (hx : x.val = m - 2) :
    routeERho0CaseI m x = 2 * m - 1 := by
  rw [routeERho0CaseI_def]; split_ifs <;> (first | rfl | omega)

/-- Branch `x = -2` of `routeERho0CaseI` for `6 ≤ m`. -/
@[simp] theorem routeERho0CaseI_neg_two {m : ℕ} (hm : 6 ≤ m) :
    routeERho0CaseI m (-2) = 2 * m - 1 :=
  routeERho0CaseI_of_val_sub_two hm (vN2 hm)

/-- Branch `x.val = m - 1` of `routeERho0CaseI` for `6 ≤ m`. -/
theorem routeERho0CaseI_of_val_sub_one {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} (hx : x.val = m - 1) :
    routeERho0CaseI m x = m - 1 := by
  rw [routeERho0CaseI_def]; split_ifs <;> (first | rfl | omega)

/-- Branch `x = -1` of `routeERho0CaseI` for `6 ≤ m`. -/
@[simp] theorem routeERho0CaseI_neg_one {m : ℕ} (hm : 6 ≤ m) : routeERho0CaseI m (-1) = m - 1 :=
  routeERho0CaseI_of_val_sub_one hm (vN1 hm)

private lemma routeER0CaseIXY_bulk_iterate {m : ℕ} (hm : 6 ≤ m)
    (x : ZMod m) (y₀ k : ℕ) (hy₀ : 1 ≤ y₀) (hyk : y₀ + k ≤ m)
    (hx1 : x.val = 1 → 1 < y₀) (hx0 : x.val = 0 → 1 < y₀)
    (hxm1 : x.val = m - 1 → y₀ + k ≤ m - 1) (hxm2 : x.val = m - 2 → y₀ + k ≤ m - 1)
    (hxA : ∀ j < k, x.val ≠ y₀ + j + 1 ∧ (y₀ + j + 1 = m → x.val ≠ 0)) :
    ((routeER0CaseIXY m)^[k]) (x, (y₀ : ZMod m)) = (x, ((y₀ + k : ℕ) : ZMod m)) ∧
      ∀ j ≤ k, y₀ + j < m → ((routeER0CaseIXY m)^[j]) (x, (y₀ : ZMod m)) ∉ L_lane m := by
  have : NeZero m := nz6 hm
  have hstep : ∀ j ≤ k,
      ((routeER0CaseIXY m)^[j]) (x, (y₀ : ZMod m)) = (x, ((y₀ + j : ℕ) : ZMod m)) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hjlt : j < k := by omega
      have hy_val : ((y₀ + j : ℕ) : ZMod m).val = y₀ + j :=
        ZMod.val_natCast_of_lt (by omega)
      have hy_ne0 : ((y₀ + j : ℕ) : ZMod m) ≠ 0 := by
        intro h; have := congrArg ZMod.val h; rw [hy_val, v0] at this; omega
      have hgen : routeER0CaseIXY m (x, ((y₀ + j : ℕ) : ZMod m)) =
          (x, ((y₀ + j : ℕ) : ZMod m) + 1) := by
        apply routeER0CaseIXY_apply_generic
        · exact fun h ↦ hy_ne0 (congrArg Prod.snd h)
        · intro h
          have hx := congrArg (fun p : ZMod m × ZMod m ↦ p.1.val) h
          have hy := congrArg (fun p : ZMod m × ZMod m ↦ p.2.val) h
          rw [vN1 hm] at hx; rw [hy_val, vN1 hm] at hy; have := hxm1 hx; omega
        · exact fun h ↦ hy_ne0 (congrArg Prod.snd h)
        · intro h
          have hx := congrArg (fun p : ZMod m × ZMod m ↦ p.1.val) h
          have hy := congrArg (fun p : ZMod m × ZMod m ↦ p.2.val) h
          rw [v1 hm] at hx; rw [hy_val, v1 hm] at hy; have := hx1 hx; omega
        · rintro ⟨hxy, _⟩
          have hv := congrArg ZMod.val hxy
          rw [← Nat.cast_one, ← Nat.cast_add] at hv
          by_cases hlt : y₀ + j + 1 < m
          · rw [ZMod.val_natCast_of_lt hlt] at hv; exact (hxA j hjlt).1 hv
          · have hmeq : y₀ + j + 1 = m := by omega
            rw [hmeq, ZMod.val_natCast, Nat.mod_self] at hv; exact (hxA j hjlt).2 hmeq hv
        · rintro (⟨hy, _, _⟩ | h01 | hm21)
          · exact hy_ne0 hy
          · have hx := congrArg (fun p : ZMod m × ZMod m ↦ p.1.val) h01
            have hy := congrArg (fun p : ZMod m × ZMod m ↦ p.2.val) h01
            rw [v0] at hx; rw [hy_val, v1 hm] at hy; have := hx0 hx; omega
          · have hx := congrArg (fun p : ZMod m × ZMod m ↦ p.1.val) hm21
            have hy := congrArg (fun p : ZMod m × ZMod m ↦ p.2.val) hm21
            rw [vN2 hm] at hx; rw [hy_val, vN1 hm] at hy; have := hxm2 hx; omega
      rw [Function.iterate_succ_apply', ih (by omega), hgen]
      exact Prod.ext rfl (by push_cast; ring)
  refine ⟨hstep k le_rfl, fun j hj hjm ↦ ?_⟩
  rw [hstep j hj, mem_L_lane_iff]
  intro hy0
  have hv := congrArg ZMod.val hy0
  rw [ZMod.val_natCast_of_lt (by omega), v0] at hv
  omega

private lemma firstReturn_case_mid {m : ℕ} (hm : 6 ≤ m) {x : ZMod m}
    (h1 : 1 ≤ x.val) (h2 : x.val ≤ m - 5) :
    IsFirstReturnTime (routeER0CaseIXY m) (L_lane m) (x, 0) (routeERho0CaseI m x) ∧
      ((routeER0CaseIXY m)^[routeERho0CaseI m x]) (x, 0) = (routeET0CaseI m x, 0) := by
  have : NeZero m := nz6 hm
  set a := x.val
  have hxa : (a : ZMod m) = x := ZMod.natCast_zmod_val x
  rw [routeERho0CaseI_of_one_le_le_sub_four hm h1 (by omega),
    routeET0CaseI_of_one_le_le_sub_five h1 h2]
  have hx1_val : (x + 1).val = a + 1 := by
    simpa only [Nat.cast_one] using zmod_add_val_of_lt (b := 1) (by omega)
  have hx2_val : (x + 2).val = a + 2 := by
    simpa only [Nat.cast_two] using zmod_add_val_of_lt (b := 2) (by omega)
  have hs0 : routeER0CaseIXY m (x, 0) = (x + 1, ((1 : ℕ) : ZMod m)) := by
    rw [routeER0CaseIXY_apply_branchB hm (z := (x, 0)) (.inl ⟨rfl, h1, by dsimp; omega⟩)]
    exact Prod.ext rfl (by push_cast; ring)
  have hbulk1 := routeER0CaseIXY_bulk_iterate hm (x + 1) 1 (a - 1) (by omega) (by omega)
    (by rw [hx1_val]; omega) (by rw [hx1_val]; omega)
    (by rw [hx1_val]; omega) (by rw [hx1_val]; omega)
    (fun j _ ↦ by rw [hx1_val]; omega)
  have hsA : routeER0CaseIXY m (x + 1, (a : ZMod m)) = (x + 2, ((a + 2 : ℕ) : ZMod m)) := by
    have hne : (x + 1, (a : ZMod m)) ≠ (1, 0) := fun h ↦ by
      have hv := congrArg (fun p : ZMod m × ZMod m ↦ p.2.val) h
      rw [ZMod.val_natCast_of_lt (by omega), v0] at hv; omega
    rw [routeER0CaseIXY_apply_branchA hm (by rw [hxa]) hne]
    exact Prod.ext (by ring) (by rw [← hxa]; push_cast; ring)
  have hbulk2 := routeER0CaseIXY_bulk_iterate hm (x + 2) (a + 2) (m - a - 2)
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hx2_val]; omega) (by rw [hx2_val]; omega)
    (fun j _ ↦ by rw [hx2_val]; omega)
  have hm1 : m - 1 = (m - a - 2) + (1 + ((a - 1) + 1)) := by omega
  have hmid : ((routeER0CaseIXY m)^[1 + ((a - 1) + 1)]) (x, 0) =
      (x + 2, ((a + 2 : ℕ) : ZMod m)) := by
    simp only [Function.iterate_add_apply, Function.iterate_one]
    rw [hs0, hbulk1.1, show 1 + (a - 1) = a by omega, hsA]
  have hret : ((routeER0CaseIXY m)^[m - 1]) (x, 0) = (x + 2, 0) := by
    rw [hm1, Function.iterate_add_apply, hmid, hbulk2.1, show a + 2 + (m - a - 2) = m by omega,
      ZMod.natCast_self]
  refine ⟨⟨by omega, by rw [hret, mem_L_lane_iff], fun k hk0 hk ↦ ?_⟩, hret⟩
  by_cases hka : k ≤ a
  · rw [show k = (k - 1) + 1 by omega, Function.iterate_add_apply, Function.iterate_one, hs0]
    exact hbulk1.2 (k - 1) (by omega) (by omega)
  · by_cases hka1 : k = a + 1
    · rw [hka1, show a + 1 = 1 + ((a - 1) + 1) by omega, hmid, mem_L_lane_iff]
      intro hy0; have hv := congrArg ZMod.val hy0
      rw [ZMod.val_natCast_of_lt (by omega), v0] at hv; omega
    · rw [show k = (k - (a + 1)) + (1 + ((a - 1) + 1)) by omega,
        Function.iterate_add_apply, hmid]
      exact hbulk2.2 (k - (a + 1)) (by omega) (by omega)

private lemma branchA_step {m : ℕ} (hm : 6 ≤ m) {x y : ZMod m}
    (h1 : x = y + 1) (hy : y ≠ 0) : routeER0CaseIXY m (x, y) = (x + 1, y + 2) :=
  routeER0CaseIXY_apply_branchA hm h1 (fun h ↦ hy (congrArg Prod.snd h))

private lemma zne_neg_k_zero {m k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    (-(k : ZMod m)) ≠ 0 :=
  zne (by rw [zmod_val_neg_k hk0 hkm.le, v0]; omega)

private lemma firstReturn_case_sub_four {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} (hx : x.val = m - 4) :
    IsFirstReturnTime (routeER0CaseIXY m) (L_lane m) (x, 0) (routeERho0CaseI m x) ∧
      ((routeER0CaseIXY m)^[routeERho0CaseI m x]) (x, 0) = (routeET0CaseI m x, 0) := by
  have : NeZero m := nz6 hm
  have hx_eq : x = -4 := (ZMod.val_injective m) (hx.trans (vN4 hm).symm)
  subst hx_eq; rw [routeERho0CaseI_neg_four hm, routeET0CaseI_neg_four hm]
  have hs0 : routeER0CaseIXY m (-4, 0) = (-3, ((1 : ℕ) : ZMod m)) := by
    rw [routeER0CaseIXY_apply_branchB hm (z := (-4, 0)) (.inl ⟨rfl, by dsimp; rw [vN4 hm]; omega,
      by dsimp; rw [vN4 hm]; omega⟩)]
    exact Prod.ext (by ring) (by push_cast; ring)
  have hbulk1 := routeER0CaseIXY_bulk_iterate hm (-3) 1 (m - 5) (by omega) (by omega)
    (by rw [vN3 hm]; omega) (by rw [vN3 hm]; omega)
    (by rw [vN3 hm]; omega) (by rw [vN3 hm]; omega) (fun j _ ↦ by rw [vN3 hm]; omega)
  have hsA : routeER0CaseIXY m (-3, ((m - 4 : ℕ) : ZMod m)) = (-2, ((m - 2 : ℕ) : ZMod m)) := by
    rw [zmod_natCast_sub_k (by omega), zmod_natCast_sub_two (by omega),
      branchA_step hm (by ring) (zne_neg_k_zero (k := 4) (by omega) (by omega))]
    exact Prod.ext (by ring) (by ring)
  have hsG : routeER0CaseIXY m (-2, ((m - 2 : ℕ) : ZMod m)) = (-2, -1) := by
    rw [zmod_natCast_sub_two (by omega), routeER0CaseIXY_apply_generic]
    · exact Prod.ext rfl (by ring)
    · exact fun h ↦ zn20 hm (congrArg Prod.fst h)
    · exact fun h ↦ zn1n2 hm (congrArg Prod.fst h).symm
    · exact fun h ↦ zn20 hm (congrArg Prod.snd h)
    · exact fun h ↦ zn21 hm (congrArg Prod.fst h)
    · rintro ⟨hxy, _⟩; exact zn1n2 hm (by ring_nf at hxy; exact hxy.symm)
    · rintro (⟨hy, _, _⟩ | h01 | hm21)
      · exact zn20 hm hy
      · exact zn20 hm (congrArg Prod.fst h01)
      · exact zn1n2 hm (congrArg Prod.snd hm21).symm
  have hsB : routeER0CaseIXY m (-2, -1) = (-1, 0) := routeER0CaseIXY_apply_neg_two_neg_one hm
  have hmid : ((routeER0CaseIXY m)^[m - 3]) (-4, 0) = (-2, ((m - 2 : ℕ) : ZMod m)) := by
    rw [show m - 3 = 1 + ((m - 5) + 1) by omega]
    simp only [Function.iterate_add_apply, Function.iterate_one]
    rw [hs0, hbulk1.1, show 1 + (m - 5) = m - 4 by omega, hsA]
  have hmid2 : ((routeER0CaseIXY m)^[m - 2]) (-4, 0) = (-2, -1) := by
    rw [show m - 2 = 1 + (m - 3) by omega, Function.iterate_add_apply, Function.iterate_one,
      hmid, hsG]
  have hret : ((routeER0CaseIXY m)^[m - 1]) (-4, 0) = (-1, 0) := by
    rw [show m - 1 = 1 + (m - 2) by omega, Function.iterate_add_apply, Function.iterate_one,
      hmid2, hsB]
  refine ⟨⟨by omega, by rw [hret, mem_L_lane_iff], fun k hk0 hk ↦ ?_⟩, hret⟩
  by_cases hk1 : k ≤ m - 4
  · rw [show k = (k - 1) + 1 by omega, Function.iterate_add_apply, Function.iterate_one, hs0]
    exact hbulk1.2 (k - 1) (by omega) (by omega)
  · by_cases hk2 : k = m - 3
    · rw [hk2, hmid, mem_L_lane_iff]
      intro hy0; have hv := congrArg ZMod.val hy0
      rw [ZMod.val_natCast_of_lt (by omega), v0] at hv; omega
    · rw [show k = m - 2 by omega, hmid2, mem_L_lane_iff]
      exact fun hy0 ↦ z0n1 hm hy0.symm

private lemma firstReturn_case_sub_three {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} (hx : x.val = m - 3) :
    IsFirstReturnTime (routeER0CaseIXY m) (L_lane m) (x, 0) (routeERho0CaseI m x) ∧
      ((routeER0CaseIXY m)^[routeERho0CaseI m x]) (x, 0) = (routeET0CaseI m x, 0) := by
  have : NeZero m := nz6 hm
  have hx_eq : x = -3 := (ZMod.val_injective m) (hx.trans (vN3 hm).symm)
  subst hx_eq; rw [routeERho0CaseI_neg_three hm, routeET0CaseI_neg_three hm]
  have hs0 : routeER0CaseIXY m (-3, 0) = (-2, ((1 : ℕ) : ZMod m)) := by
    rw [routeER0CaseIXY_apply_branchB hm (z := (-3, 0)) (.inl ⟨rfl, by dsimp; rw [vN3 hm]; omega,
      by dsimp; rw [vN3 hm]⟩)]
    exact Prod.ext (by ring) (by push_cast; ring)
  have hbulk1 := routeER0CaseIXY_bulk_iterate hm (-2) 1 (m - 4) (by omega) (by omega)
    (by rw [vN2 hm]; omega) (by rw [vN2 hm]; omega)
    (by rw [vN2 hm]; omega) (by rw [vN2 hm]; omega) (fun j _ ↦ by rw [vN2 hm]; omega)
  have hsA : routeER0CaseIXY m (-2, ((m - 3 : ℕ) : ZMod m)) = (-1, -1) := by
    rw [zmod_natCast_sub_k (by omega),
      branchA_step hm (by ring) (zne_neg_k_zero (k := 3) (by omega) (by omega))]
    exact Prod.ext (by ring) (by ring)
  have hsQ : routeER0CaseIXY m (-1, -1) = (2, ((2 : ℕ) : ZMod m)) := by
    simpa using routeER0CaseIXY_apply_neg_one_neg_one hm
  have hbulk2 := routeER0CaseIXY_bulk_iterate hm 2 2 (m - 2) (by omega) (by omega)
    (by omega) (by omega) (by rw [v2 hm]; omega) (by rw [v2 hm]; omega)
    (fun j _ ↦ by rw [v2 hm]; omega)
  have hmid : ((routeER0CaseIXY m)^[m - 2]) (-3, 0) = (-1, -1) := by
    rw [show m - 2 = 1 + ((m - 4) + 1) by omega]
    simp only [Function.iterate_add_apply, Function.iterate_one]
    rw [hs0, hbulk1.1, show 1 + (m - 4) = m - 3 by omega, hsA]
  have hmid2 : ((routeER0CaseIXY m)^[m - 1]) (-3, 0) = (2, ((2 : ℕ) : ZMod m)) := by
    rw [show m - 1 = 1 + (m - 2) by omega, Function.iterate_add_apply, Function.iterate_one,
      hmid, hsQ]
  have hret : ((routeER0CaseIXY m)^[2 * m - 3]) (-3, 0) = (2, 0) := by
    rw [show 2 * m - 3 = (m - 2) + (m - 1) by omega, Function.iterate_add_apply, hmid2, hbulk2.1,
      show 2 + (m - 2) = m by omega, ZMod.natCast_self]
  refine ⟨⟨by omega, by rw [hret, mem_L_lane_iff], fun k hk0 hk ↦ ?_⟩, hret⟩
  by_cases hk1 : k ≤ m - 3
  · rw [show k = (k - 1) + 1 by omega, Function.iterate_add_apply, Function.iterate_one, hs0]
    exact hbulk1.2 (k - 1) (by omega) (by omega)
  · by_cases hk2 : k = m - 2
    · rw [hk2, hmid, mem_L_lane_iff]; exact fun h ↦ z0n1 hm h.symm
    · rw [show k = (k - (m - 1)) + (m - 1) by omega, Function.iterate_add_apply, hmid2]
      exact hbulk2.2 (k - (m - 1)) (by omega) (by omega)

private lemma firstReturn_case_sub_two {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} (hx : x.val = m - 2) :
    IsFirstReturnTime (routeER0CaseIXY m) (L_lane m) (x, 0) (routeERho0CaseI m x) ∧
      ((routeER0CaseIXY m)^[routeERho0CaseI m x]) (x, 0) = (routeET0CaseI m x, 0) := by
  have : NeZero m := nz6 hm
  have hx_eq : x = -2 := (ZMod.val_injective m) (hx.trans (vN2 hm).symm)
  subst hx_eq; rw [routeERho0CaseI_neg_two hm, routeET0CaseI_neg_two hm]
  have hs0 : routeER0CaseIXY m (-2, 0) = (0, ((2 : ℕ) : ZMod m)) := by
    simpa using routeER0CaseIXY_apply_neg_two_zero hm
  have hbulk1 := routeER0CaseIXY_bulk_iterate hm 0 2 (m - 3) (by omega) (by omega)
    (by omega) (by omega) (by rw [v0]; omega) (by rw [v0]; omega) (fun j _ ↦ by rw [v0]; omega)
  have hsA : routeER0CaseIXY m (0, ((m - 1 : ℕ) : ZMod m)) = (1, 1) := by
    rw [zmod_natCast_sub_one (by omega), branchA_step hm (by ring) (z0n1 hm).symm]
    exact Prod.ext (by ring) (by ring)
  have hsS : routeER0CaseIXY m (1, 1) = (0, 1) := routeER0CaseIXY_apply_one_one hm
  have hsB : routeER0CaseIXY m (0, 1) = (1, ((2 : ℕ) : ZMod m)) := by
    simpa using routeER0CaseIXY_apply_zero_one hm
  have hbulk2 := routeER0CaseIXY_bulk_iterate hm 1 2 (m - 2) (by omega) (by omega)
    (by omega) (by omega) (by rw [v1 hm]; omega) (by rw [v1 hm]; omega)
    (fun j _ ↦ by rw [v1 hm]; omega)
  have hmid1 : ((routeER0CaseIXY m)^[m - 1]) (-2, 0) = (1, 1) := by
    rw [show m - 1 = 1 + ((m - 3) + 1) by omega]
    simp only [Function.iterate_add_apply, Function.iterate_one]
    rw [hs0, hbulk1.1, show 2 + (m - 3) = m - 1 by omega, hsA]
  have hmid2 : ((routeER0CaseIXY m)^[m]) (-2, 0) = (0, 1) := by
    have hstep := Function.iterate_succ_apply' (routeER0CaseIXY m) (m - 1) (-2, 0)
    rw [show (m - 1).succ = m by omega] at hstep
    rw [hstep, hmid1, hsS]
  have hmid3 : ((routeER0CaseIXY m)^[m + 1]) (-2, 0) = (1, ((2 : ℕ) : ZMod m)) := by
    rw [show m + 1 = 1 + m by omega, Function.iterate_add_apply, Function.iterate_one, hmid2, hsB]
  have hret : ((routeER0CaseIXY m)^[2 * m - 1]) (-2, 0) = (1, 0) := by
    rw [show 2 * m - 1 = (m - 2) + (m + 1) by omega, Function.iterate_add_apply, hmid3, hbulk2.1,
      show 2 + (m - 2) = m by omega, ZMod.natCast_self]
  refine ⟨⟨by omega, by rw [hret, mem_L_lane_iff], fun k hk0 hk ↦ ?_⟩, hret⟩
  by_cases hk1 : k ≤ m - 2
  · rw [show k = (k - 1) + 1 by omega, Function.iterate_add_apply, Function.iterate_one, hs0]
    exact hbulk1.2 (k - 1) (by omega) (by omega)
  · by_cases hk2 : k = m - 1
    · rw [hk2, hmid1, mem_L_lane_iff]; exact fun h ↦ z01 hm h.symm
    · by_cases hk3 : k = m
      · rw [hk3, hmid2, mem_L_lane_iff]; exact fun h ↦ z01 hm h.symm
      · rw [show k = (k - (m + 1)) + (m + 1) by omega, Function.iterate_add_apply, hmid3]
        exact hbulk2.2 (k - (m + 1)) (by omega) (by omega)

private lemma firstReturn_case_sub_one {m : ℕ} (hm : 6 ≤ m) {x : ZMod m} (hx : x.val = m - 1) :
    IsFirstReturnTime (routeER0CaseIXY m) (L_lane m) (x, 0) (routeERho0CaseI m x) ∧
      ((routeER0CaseIXY m)^[routeERho0CaseI m x]) (x, 0) = (routeET0CaseI m x, 0) := by
  have : NeZero m := nz6 hm
  have hx_eq : x = -1 := (ZMod.val_injective m) (hx.trans (vN1 hm).symm)
  subst hx_eq; rw [routeERho0CaseI_neg_one hm, routeET0CaseI_neg_one hm]
  have hs0 : routeER0CaseIXY m (-1, 0) = (-1, ((1 : ℕ) : ZMod m)) := by
    rw [routeER0CaseIXY_apply_generic]
    · exact Prod.ext rfl (by push_cast; ring)
    · exact fun h ↦ z0n1 hm (congrArg Prod.fst h).symm
    · exact fun h ↦ z0n1 hm (congrArg Prod.snd h)
    · exact fun h ↦ zn1n2 hm (congrArg Prod.fst h)
    · exact fun h ↦ z01 hm (congrArg Prod.snd h)
    · rintro ⟨hxy, _⟩; exact z1n1 hm (by rw [zero_add] at hxy; exact hxy.symm)
    · rintro (⟨_, _, hle⟩ | h01 | hm21)
      · rw [vN1 hm] at hle; omega
      · exact z0n1 hm (congrArg Prod.fst h01).symm
      · exact zn1n2 hm (congrArg Prod.fst hm21)
  have hbulk := routeER0CaseIXY_bulk_iterate hm (-1) 1 (m - 3) (by omega) (by omega)
    (by rw [vN1 hm]; omega) (by rw [vN1 hm]; omega) (by omega)
    (by rw [vN1 hm]; omega) (fun j _ ↦ by rw [vN1 hm]; omega)
  have hsA : routeER0CaseIXY m (-1, ((m - 2 : ℕ) : ZMod m)) = (0, 0) := by
    rw [zmod_natCast_sub_two (by omega),
      branchA_step hm (by ring) (zne (by rw [vN2 hm, v0]; omega))]
    exact Prod.ext (by ring) (by ring)
  have hret : ((routeER0CaseIXY m)^[m - 1]) (-1, 0) = (0, 0) := by
    rw [show m - 1 = 1 + ((m - 3) + 1) by omega]
    simp only [Function.iterate_add_apply, Function.iterate_one]
    rw [hs0, hbulk.1, show 1 + (m - 3) = m - 2 by omega, hsA]
  refine ⟨⟨by omega, by rw [hret, mem_L_lane_iff], fun k hk0 hk ↦ ?_⟩, hret⟩
  rw [show k = (k - 1) + 1 by omega, Function.iterate_add_apply, Function.iterate_one, hs0]
  exact hbulk.2 (k - 1) (by omega) (by omega)

/-- First-return time `routeERho0CaseI` and first-return map `routeET0CaseI` of
`routeER0CaseIXY` on the lane transversal `L_lane m` for all `6 ≤ m`. -/
theorem routeER0CaseIXY_firstReturn {m : ℕ} (hm : 6 ≤ m) (x : ZMod m) :
    IsFirstReturnTime (routeER0CaseIXY m) (L_lane m) (x, 0) (routeERho0CaseI m x) ∧
      ((routeER0CaseIXY m)^[routeERho0CaseI m x]) (x, 0) = (routeET0CaseI m x, 0) := by
  have hlt := zmod_val_lt (by omega) x
  by_cases h0 : x.val = 0
  · have hx0 : x = 0 := (ZMod.val_eq_zero x).mp h0
    subst hx0; rw [routeERho0CaseI_zero, routeET0CaseI_zero]
    refine ⟨⟨by omega, ?_, fun k _ hk ↦ absurd hk (by omega)⟩, ?_⟩ <;>
      simp [routeER0CaseIXY_apply_zero_zero]
  · by_cases hmid : x.val ≤ m - 5
    · exact firstReturn_case_mid hm (by omega) hmid
    · by_cases hm4 : x.val = m - 4
      · exact firstReturn_case_sub_four hm hm4
      · by_cases hm3 : x.val = m - 3
        · exact firstReturn_case_sub_three hm hm3
        · by_cases hm2 : x.val = m - 2
          · exact firstReturn_case_sub_two hm hm2
          · exact firstReturn_case_sub_one hm (by omega)

/-- First-return time component of `routeER0CaseIXY_firstReturn`. -/
theorem routeER0CaseIXY_isFirstReturnTime {m : ℕ} (hm : 6 ≤ m) (x : ZMod m) :
    IsFirstReturnTime (routeER0CaseIXY m) (L_lane m) (x, 0) (routeERho0CaseI m x) :=
  (routeER0CaseIXY_firstReturn hm x).1

/-- Return-map iterate component of `routeER0CaseIXY_firstReturn`. -/
theorem routeER0CaseIXY_firstReturn_eq {m : ℕ} (hm : 6 ≤ m) (x : ZMod m) :
    ((routeER0CaseIXY m)^[routeERho0CaseI m x]) (x, 0) = (routeET0CaseI m x, 0) :=
  (routeER0CaseIXY_firstReturn hm x).2

private lemma sum_rho_nat_identity {m : ℕ} (hm : 6 ≤ m) :
    (m - 4) * (m - 1) + 1 + (2 * m - 3) + (2 * m - 1) + (m - 1) = m ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  rw [show k + 4 - 4 = k by omega, show k + 4 - 1 = k + 3 by omega,
    show 2 * (k + 4) - 3 = 2 * k + 5 by omega, show 2 * (k + 4) - 1 = 2 * k + 7 by omega]
  ring

/-- Sum of Color 0 Case I first-return times equals `m ^ 2` for all `6 ≤ m`. -/
theorem sum_routeERho0CaseI {m : ℕ} [NeZero m] (hm : 6 ≤ m) :
    ∑ x : ZMod m, routeERho0CaseI m x = m ^ 2 := by
  have heq : ∑ x : ZMod m, routeERho0CaseI m x =
      ∑ i ∈ Finset.range m, routeERho0CaseI m (i : ZMod m) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ routeERho0CaseI m (i : ZMod m))]
    refine (Fintype.sum_bijective (fun i : Fin m ↦ (i.val : ZMod m)) ?_ _ _ fun _ ↦ rfl).symm
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ ?_, by simp⟩
    have hv := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hv
    exact Fin.ext hv
  rw [heq,
    show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ,
    show Finset.range (m - 1) = Finset.range ((m - 2) + 1) by congr 1; omega,
    Finset.sum_range_succ,
    show Finset.range (m - 2) = Finset.range ((m - 3) + 1) by congr 1; omega,
    Finset.sum_range_succ,
    show Finset.range (m - 3) = Finset.range ((m - 4) + 1) by congr 1; omega,
    Finset.sum_range_succ']
  have hr0 : routeERho0CaseI m ((0 : ℕ) : ZMod m) = 1 := by simp [routeERho0CaseI_zero]
  have hr_mid : ∑ i ∈ Finset.range (m - 4), routeERho0CaseI m ((i + 1 : ℕ) : ZMod m) =
      (m - 4) * (m - 1) := by
    calc
      ∑ i ∈ Finset.range (m - 4), routeERho0CaseI m ((i + 1 : ℕ) : ZMod m)
          = ∑ _ ∈ Finset.range (m - 4), (m - 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        refine routeERho0CaseI_of_one_le_le_sub_four hm ?_ ?_ <;>
          rw [ZMod.val_natCast_of_lt (by omega)] <;> omega
      _ = (m - 4) * (m - 1) := by simp
  have hr_m3 : routeERho0CaseI m ((m - 3 : ℕ) : ZMod m) = 2 * m - 3 :=
    routeERho0CaseI_of_val_sub_three hm (ZMod.val_natCast_of_lt (by omega))
  have hr_m2 : routeERho0CaseI m ((m - 2 : ℕ) : ZMod m) = 2 * m - 1 :=
    routeERho0CaseI_of_val_sub_two hm (ZMod.val_natCast_of_lt (by omega))
  have hr_m1 : routeERho0CaseI m ((m - 1 : ℕ) : ZMod m) = m - 1 :=
    routeERho0CaseI_of_val_sub_one hm (ZMod.val_natCast_of_lt (by omega))
  rw [hr_mid, hr0, hr_m3, hr_m2, hr_m1]
  exact sum_rho_nat_identity hm

/-- Single-cycle reduction for `routeER0CaseI` from `routeET0CaseI` via first-return counting on
`L_lane m`. -/
theorem routeER0CaseI_isSingleCycle_of_lane {m : ℕ} (hm : 6 ≤ m)
    (hT : IsSingleCycle (routeET0CaseI m)) :
    IsSingleCycle (routeER0CaseI m) := by
  have : NeZero m := nz6 hm
  exact (routeER0CaseI_isSingleCycle_iff hm).mpr
    (isSingleCycle_of_firstReturn_lane (routeERho0CaseI m) (routeER0CaseIXY_isFirstReturnTime hm)
      (routeET0CaseI m) (routeER0CaseIXY_firstReturn_eq hm) hT (sum_routeERho0CaseI hm))

end RouteEColor0CaseIData

end Papers.arxiv_2603_24708
