module

public import PaperLib.Algebra.Semiring.Flat
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2610_23478.MirrorWord

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruijing Wang, Mengya Yue, "Subvariety
   intervals and limit varieties of zero extensions of mirror-word semirings", arXiv:2610.23478,
   https://arxiv.org/abs/2610.23478. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Six-Identity Basis of `W_1` (§5.1)

This module formalizes Section 5.1 of `arXiv:2610.23478`:

1. Explicit 3-element model `A1Flat` isomorphic to `A_1 = MirrorWordFlatSemiring 1` and
   `ZeroAdjunction A1Flat ≃ Â_1 = HatMirrorWordSemiring 1`.
2. `lem:norm-four` and `lem:six-valid`: normal forms modulo `{xy ≈ yx, xyz ≈ x^3yz, x^3 ≈ x^4,
   x^2y ≈ xy^2}` and an unconditional completeness proof of the 6-identity equational basis
   `w1RelAxioms` of `W_1 = varietyW 1`, yielding `isFinitelyBasedClass_varietyW_one`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23478

open FirstOrder FirstOrder.Language AddIdempSemiring CategoryTheory

/-! ### Private Bridges -/

section Helpers

private lemma varietyW_eq (n : ℕ) :
    varietyW n = AddIdempSemiring.variety (HatMirrorWordSemiring n) := rfl

end Helpers

/-! ### Explicit Model `A1Flat` for `A_1 = S(a^2)` and `Â_1 = A_1^0` -/

section A1Model

/-- Explicit three-element flat semiring `A_1 = {a, b, ∞}` with `b = a^2`. -/
inductive A1Flat : Type
  | a
  | b
  | infty
  deriving DecidableEq

namespace A1Flat

instance instFintype : Fintype A1Flat :=
  ⟨{.a, .b, .infty}, fun x ↦ by cases x <;> simp⟩

instance instNonempty : Nonempty A1Flat := ⟨.a⟩

instance instAddIdempSemiring : AddIdempSemiring A1Flat where
  add
    | .a, .a => .a
    | .b, .b => .b
    | _, _ => .infty
  mul
    | .a, .a => .b
    | _, _ => .infty
  add_assoc := by decide
  add_comm := by decide
  add_self := by decide
  mul_assoc := by decide
  left_distrib := by decide
  right_distrib := by decide

@[simp] theorem a_add_a : A1Flat.a + A1Flat.a = A1Flat.a := rfl
@[simp] theorem b_add_b : A1Flat.b + A1Flat.b = A1Flat.b := rfl
@[simp] theorem a_add_b : A1Flat.a + A1Flat.b = A1Flat.infty := rfl
@[simp] theorem b_add_a : A1Flat.b + A1Flat.a = A1Flat.infty := rfl
@[simp] theorem infty_add (x : A1Flat) : A1Flat.infty + x = A1Flat.infty := by cases x <;> rfl
@[simp] theorem add_infty (x : A1Flat) : x + A1Flat.infty = A1Flat.infty := by cases x <;> rfl
@[simp] theorem a_mul_a : A1Flat.a * A1Flat.a = A1Flat.b := rfl
@[simp] theorem mul_b (x : A1Flat) : x * A1Flat.b = A1Flat.infty := by cases x <;> rfl
@[simp] theorem b_mul (x : A1Flat) : A1Flat.b * x = A1Flat.infty := by cases x <;> rfl
@[simp] theorem mul_infty (x : A1Flat) : x * A1Flat.infty = A1Flat.infty := by cases x <;> rfl
@[simp] theorem infty_mul (x : A1Flat) : A1Flat.infty * x = A1Flat.infty := by cases x <;> rfl

theorem natLE_iff_eq_or_infty {x y : A1Flat} : natLE x y ↔ x = y ∨ y = A1Flat.infty := by
  rw [natLE_iff]; cases x <;> cases y <;> decide

theorem triple_mul (x y z : A1Flat) : x * y * z = A1Flat.infty := by
  cases x <;> cases y <;> cases z <;> rfl

end A1Flat

private lemma a1Flat_lift_of_three_le {α : Type*} (g : α → A1Flat) {w : FreeSemigroup α}
    (hw : 3 ≤ w.length) : FreeSemigroup.lift g w = A1Flat.infty := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.length_of] at hw
  | ih2 a u _ =>
    induction u using FreeSemigroup.recOnMul with
    | ih1 b => simp [FreeSemigroup.length] at hw
    | ih2 b v _ =>
      rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, ← mul_assoc]
      exact A1Flat.triple_mul _ _ _

theorem w1One_mem :
    FreeSemigroup.of 0 ∈ wordSubwords ({mirrorWord 1} : Set (FreeSemigroup ℕ)) :=
  mirrorWord_letter_mem_wordSubwords le_rfl Nat.zero_lt_one

theorem w1Two_mem :
    FreeSemigroup.of 0 * FreeSemigroup.of 0 ∈
      wordSubwords ({mirrorWord 1} : Set (FreeSemigroup ℕ)) :=
  ⟨mirrorWord 1, Set.mem_singleton _, by
    rw [FreeSemigroup.isSubword_iff, toList_mirrorWord, mirrorWordList_eq_of_pos le_rfl]
    exact ⟨[], [], rfl⟩⟩

theorem wordSubwords_mirrorWord_one_cases {u : FreeSemigroup ℕ}
    (hu : u ∈ wordSubwords ({mirrorWord 1} : Set (FreeSemigroup ℕ))) :
    u = FreeSemigroup.of 0 ∨ u = FreeSemigroup.of 0 * FreeSemigroup.of 0 := by
  rcases hu with ⟨w, hw, hsub⟩
  rw [Set.mem_singleton_iff] at hw; subst hw
  rw [FreeSemigroup.isSubword_iff, toList_mirrorWord, mirrorWordList_eq_of_pos le_rfl] at hsub
  rcases hsub with ⟨l, r, hlr⟩
  have h00 : l ++ u.toList ++ r = [0, 0] := hlr.trans (by decide)
  have hlen := congrArg List.length h00
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  match ul : u.toList with
  | [] => exact (u.toList_ne_nil ul).elim
  | [a] =>
    have ha : a ∈ ([0, 0] : List ℕ) := h00 ▸ by simp [ul]
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha
    exact Or.inl (FreeSemigroup.toList_injective (by simp [ul, ha]))
  | [a, b] =>
    rw [ul] at hlen h00
    have hl : l = [] := List.length_eq_zero_iff.mp (by simp at hlen; omega)
    have hr : r = [] := List.length_eq_zero_iff.mp (by simp at hlen; omega)
    subst hl hr; simp only [List.nil_append, List.append_nil, List.cons.injEq, and_true] at h00
    exact Or.inr (FreeSemigroup.toList_injective (by simp [ul, h00.1, h00.2]))
  | a :: b :: c :: t => rw [ul] at hlen; simp only [List.length_cons] at hlen; omega

/-- Explicit `addIdempSemiring`-isomorphism `A1Flat ≃ A_1`. -/
noncomputable def a1FlatEquiv : A1Flat ≃[addIdempSemiring] MirrorWordFlatSemiring 1 := by
  classical
  let w1 := FreeSemigroup.of 0
  let w2 := FreeSemigroup.of 0 * FreeSemigroup.of 0
  let toF : A1Flat → MirrorWordFlatSemiring 1
    | .a => FlatWordSemiring.word w1 w1One_mem
    | .b => FlatWordSemiring.word w2 w1Two_mem
    | .infty => FlatWordSemiring.zero
  let invF : MirrorWordFlatSemiring 1 → A1Flat
    | .zero => .infty
    | .word u _ => if u.toList.length = 1 then .a else .b
  let e : A1Flat ≃ MirrorWordFlatSemiring 1 :=
    { toFun := toF
      invFun := invF
      left_inv := fun x ↦ by cases x <;> simp [toF, invF, w1, w2]
      right_inv := fun y ↦ by
        cases y with
        | zero => rfl
        | word u hu =>
          rcases wordSubwords_mirrorWord_one_cases hu with rfl | rfl <;>
            simp [toF, invF, w1, w2] }
  refine AddIdempSemiring.mkEquiv e ?_ ?_
  · intro x y
    by_cases hxy : x = y
    · subst hxy; rw [add_self, add_self]
    · have hadd1 : x + y = .infty := by cases x <;> cases y <;> first | exact (hxy rfl).elim | rfl
      have hadd2 : e x + e y = FlatWordSemiring.zero :=
        FlatWordSemiring.add_eq_of_ne (fun h ↦ hxy (e.injective h))
      rw [hadd1, hadd2]; rfl
  · intro x y
    have hmul_aa : FlatWordSemiring.word w1 w1One_mem *
        FlatWordSemiring.word w1 w1One_mem = FlatWordSemiring.word w2 w1Two_mem :=
      FlatWordSemiring.mul_word_word_of_mem w1One_mem w1One_mem w1Two_mem
    have hmul_zero : ∀ {u v : FreeSemigroup ℕ}
        (hu : u ∈ wordSubwords ({mirrorWord 1} : Set (FreeSemigroup ℕ)))
        (hv : v ∈ wordSubwords ({mirrorWord 1} : Set (FreeSemigroup ℕ))),
        3 ≤ (u * v).toList.length →
        FlatWordSemiring.word u hu * FlatWordSemiring.word v hv = FlatWordSemiring.zero := by
      intro u v hu hv h3
      refine FlatWordSemiring.mul_word_word_of_notMem hu hv fun h ↦ ?_
      rcases wordSubwords_mirrorWord_one_cases h with h' | h' <;>
        (rw [h'] at h3; exact absurd h3 (by decide))
    cases x <;> cases y <;>
      simp only [e, Equiv.coe_fn_mk, toF, A1Flat.a_mul_a, A1Flat.mul_b, A1Flat.b_mul,
        A1Flat.mul_infty, A1Flat.infty_mul, hmul_aa] <;>
      first | exact (hmul_zero _ _ (by decide)).symm | rfl

/-- Explicit `addIdempSemiring`-isomorphism `ZeroAdjunction A1Flat ≃ Â_1`. -/
noncomputable def hatA1Equiv :
    ZeroAdjunction A1Flat ≃[addIdempSemiring] HatMirrorWordSemiring 1 :=
  AddIdempSemiring.mkEquiv
    { toFun := ZeroAdjunction.mapHom a1FlatEquiv.toHom
      invFun := ZeroAdjunction.mapHom a1FlatEquiv.symm.toHom
      left_inv := fun x ↦ by
        cases x with
        | zero => simp [ZeroAdjunction.mapHom_zero]
        | of s => simp [ZeroAdjunction.mapHom_of]
      right_inv := fun y ↦ by
        cases y with
        | zero => simp [ZeroAdjunction.mapHom_zero]
        | of s => simp [ZeroAdjunction.mapHom_of] }
    (fun x y ↦ by
      dsimp only [Equiv.coe_fn_mk]
      simpa only [CompatibleAddIdempSemiring.funMap_add, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] using
        (ZeroAdjunction.mapHom a1FlatEquiv.toHom).map_fun addIdempAddFunc ![x, y])
    (fun x y ↦ by
      dsimp only [Equiv.coe_fn_mk]
      simpa only [CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] using
        (ZeroAdjunction.mapHom a1FlatEquiv.toHom).map_fun addIdempMulFunc ![x, y])

end A1Model

/-! ### Section 5.1: Word Normal Forms (`lem:norm-four`) and Six-Identity Basis (`lem:six-valid`) -/

section W1SixBasis

/-- Commutativity identity `xy ≈ yx`. -/
def w1CommEq : addIdempSemiring.FinEquation :=
  ⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 1) (.var 0)⟩
theorem w1CommEq_def : w1CommEq = ⟨2, mulTerm (.var 0) (.var 1), mulTerm (.var 1) (.var 0)⟩ := rfl

/-- Cubic reduction identity `xyz ≈ x^3yz`. -/
def w1CubicEq : addIdempSemiring.FinEquation :=
  ⟨3, mulTerm (mulTerm (.var 0) (.var 1)) (.var 2),
    mulTerm (mulTerm (powSuccTerm (.var 0) 2) (.var 1)) (.var 2)⟩
theorem w1CubicEq_def : w1CubicEq = ⟨3, mulTerm (mulTerm (.var 0) (.var 1)) (.var 2),
    mulTerm (mulTerm (powSuccTerm (.var 0) 2) (.var 1)) (.var 2)⟩ := rfl

/-- Square-cube absorption identity `x + x^2 ≈ x^3`. -/
def w1SquareEq : addIdempSemiring.FinEquation :=
  ⟨1, addTerm (.var 0) (powSuccTerm (.var 0) 1), powSuccTerm (.var 0) 2⟩
theorem w1SquareEq_def :
    w1SquareEq = ⟨1, addTerm (.var 0) (powSuccTerm (.var 0) 1), powSuccTerm (.var 0) 2⟩ := rfl

/-- Mixed linear-quadratic absorption identity `x + xy ≈ x + xy + x^3y`. -/
def w1MixedEq : addIdempSemiring.FinEquation :=
  ⟨2, addTerm (.var 0) (mulTerm (.var 0) (.var 1)),
    addTerm (addTerm (.var 0) (mulTerm (.var 0) (.var 1)))
      (mulTerm (powSuccTerm (.var 0) 2) (.var 1))⟩
theorem w1MixedEq_def : w1MixedEq = ⟨2, addTerm (.var 0) (mulTerm (.var 0) (.var 1)),
    addTerm (addTerm (.var 0) (mulTerm (.var 0) (.var 1)))
      (mulTerm (powSuccTerm (.var 0) 2) (.var 1))⟩ := rfl

/-- Cubic-product absorption identity `x^3 + xy ≈ x^3`. -/
def w1AbsorbEq : addIdempSemiring.FinEquation :=
  ⟨2, addTerm (powSuccTerm (.var 0) 2) (mulTerm (.var 0) (.var 1)), powSuccTerm (.var 0) 2⟩
theorem w1AbsorbEq_def : w1AbsorbEq =
    ⟨2, addTerm (powSuccTerm (.var 0) 2) (mulTerm (.var 0) (.var 1)), powSuccTerm (.var 0) 2⟩ := rfl

/-- Quadratic sum absorption identity `x^2 + y^2 ≈ x^2 + y^2 + xy`. -/
def w1QuadraticEq : addIdempSemiring.FinEquation :=
  ⟨2, addTerm (powSuccTerm (.var 0) 1) (powSuccTerm (.var 1) 1),
    addTerm (addTerm (powSuccTerm (.var 0) 1) (powSuccTerm (.var 1) 1))
      (mulTerm (.var 0) (.var 1))⟩
theorem w1QuadraticEq_def : w1QuadraticEq =
    ⟨2, addTerm (powSuccTerm (.var 0) 1) (powSuccTerm (.var 1) 1),
      addTerm (addTerm (powSuccTerm (.var 0) 1) (powSuccTerm (.var 1) 1))
        (mulTerm (.var 0) (.var 1))⟩ := rfl

/-- The six relative equational axioms of `W_1 = V(Â_1)` (`lem:six-valid`). -/
def w1RelAxioms : Finset addIdempSemiring.FinEquation :=
  {w1CommEq, w1CubicEq, w1SquareEq, w1MixedEq, w1AbsorbEq, w1QuadraticEq}
theorem w1RelAxioms_def :
    w1RelAxioms = {w1CommEq, w1CubicEq, w1SquareEq, w1MixedEq, w1AbsorbEq, w1QuadraticEq} := rfl

/-- Full finite equational basis `aiAxioms ∪ w1RelAxioms` of `W_1`. -/
def w1Basis : Set addIdempSemiring.FinEquation :=
  (aiAxioms : Set addIdempSemiring.FinEquation) ∪ (w1RelAxioms : Set addIdempSemiring.FinEquation)
theorem w1Basis_def : w1Basis = (aiAxioms : Set addIdempSemiring.FinEquation) ∪
    (w1RelAxioms : Set addIdempSemiring.FinEquation) := rfl

theorem finite_w1Basis : w1Basis.Finite :=
  w1Basis_def ▸ aiAxioms.finite_toSet.union w1RelAxioms.finite_toSet

private lemma zeroExt_a1Flat_comm : ∀ x y : ZeroAdjunction A1Flat, x * y = y * x := by
  intro x y; cases x <;> cases y <;>
    simp only [ZeroAdjunction.zero_mul, ZeroAdjunction.mul_zero, ZeroAdjunction.of_mul_of,
      ZeroAdjunction.of_inj]; decide +revert
private lemma zeroExt_a1Flat_cubic :
    ∀ x y z : ZeroAdjunction A1Flat, x * y * z = x * x * x * y * z := by
  intro x y z; cases x <;> cases y <;> cases z <;>
    simp only [ZeroAdjunction.zero_mul, ZeroAdjunction.mul_zero, ZeroAdjunction.of_mul_of,
      ZeroAdjunction.of_inj]; decide +revert
private lemma zeroExt_a1Flat_square :
    ∀ x : ZeroAdjunction A1Flat, x + x * x = x * x * x := by
  intro x; cases x <;>
    simp only [ZeroAdjunction.add_zero, ZeroAdjunction.of_add_of, ZeroAdjunction.mul_zero,
      ZeroAdjunction.of_mul_of, ZeroAdjunction.of_inj]; decide +revert
private lemma zeroExt_a1Flat_mixed :
    ∀ x y : ZeroAdjunction A1Flat, x + x * y = x + x * y + x * x * x * y := by
  intro x y; cases x <;> cases y <;>
    simp only [ZeroAdjunction.add_zero, ZeroAdjunction.of_add_of, ZeroAdjunction.zero_mul,
      ZeroAdjunction.mul_zero, ZeroAdjunction.of_mul_of, ZeroAdjunction.of_inj]; decide +revert
private lemma zeroExt_a1Flat_absorb :
    ∀ x y : ZeroAdjunction A1Flat, x * x * x + x * y = x * x * x := by
  intro x y; cases x <;> cases y <;>
    simp only [ZeroAdjunction.add_zero, ZeroAdjunction.of_add_of, ZeroAdjunction.zero_mul,
      ZeroAdjunction.mul_zero, ZeroAdjunction.of_mul_of, ZeroAdjunction.of_inj]; decide +revert
private lemma zeroExt_a1Flat_quad :
    ∀ x y : ZeroAdjunction A1Flat, x * x + y * y = x * x + y * y + x * y := by
  intro x y; cases x <;> cases y <;>
    simp only [ZeroAdjunction.zero_add, ZeroAdjunction.add_zero, ZeroAdjunction.of_add_of,
      ZeroAdjunction.zero_mul, ZeroAdjunction.mul_zero, ZeroAdjunction.of_mul_of,
      ZeroAdjunction.of_inj]; decide +revert

/-- All six identities in `w1RelAxioms` hold in `Â_1 = HatMirrorWordSemiring 1`. -/
theorem satisfies_w1RelAxioms_hatMirrorWord_one :
    ∀ e ∈ w1RelAxioms, SatisfiesEquation (HatMirrorWordSemiring 1) e.2.1 e.2.2 := by
  intro e he
  rw [← hatA1Equiv.satisfiesEquation_iff]
  simp only [w1RelAxioms_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [w1CommEq_def]; exact fun v ↦ by simpa using zeroExt_a1Flat_comm (v 0) (v 1)
  · rw [w1CubicEq_def]
    exact fun v ↦ by simpa [mul_assoc] using zeroExt_a1Flat_cubic (v 0) (v 1) (v 2)
  · rw [w1SquareEq_def]; exact fun v ↦ by simpa using zeroExt_a1Flat_square (v 0)
  · rw [w1MixedEq_def]; exact fun v ↦ by simpa using zeroExt_a1Flat_mixed (v 0) (v 1)
  · rw [w1AbsorbEq_def]; exact fun v ↦ by simpa using zeroExt_a1Flat_absorb (v 0) (v 1)
  · rw [w1QuadraticEq_def]; exact fun v ↦ by simpa using zeroExt_a1Flat_quad (v 0) (v 1)

section AlgebraicConsequences

variable {T : Type*} [AddIdempSemiring T]

theorem w1_laws_of_sat (hT : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2) :
    (∀ a b : T, a * b = b * a) ∧
    (∀ a b c : T, a * b * c = a * a * a * b * c) ∧
    (∀ a : T, a + a * a = a * a * a) ∧
    (∀ a b : T, a + a * b = a + a * b + a * a * a * b) ∧
    (∀ a b : T, a * a * a + a * b = a * a * a) ∧
    (∀ a b : T, a * a + b * b = a * a + b * b + a * b) := by
  refine ⟨fun a b ↦ ?_, fun a b c ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simpa [w1CommEq_def] using hT w1CommEq (by simp [w1RelAxioms_def]) ![a, b]
  · simpa [w1CubicEq_def] using hT w1CubicEq (by simp [w1RelAxioms_def]) ![a, b, c]
  · simpa [w1SquareEq_def] using hT w1SquareEq (by simp [w1RelAxioms_def]) ![a]
  · simpa [w1MixedEq_def] using hT w1MixedEq (by simp [w1RelAxioms_def]) ![a, b]
  · simpa [w1AbsorbEq_def] using hT w1AbsorbEq (by simp [w1RelAxioms_def]) ![a, b]
  · simpa [w1QuadraticEq_def] using hT w1QuadraticEq (by simp [w1RelAxioms_def]) ![a, b]

theorem w1_derived_power (hsq : ∀ a : T, a + a * a = a * a * a) (x : T) :
    x * x * x = x * x * x * x := by
  have h1 : x * x + x * x * x = x * x * x := by
    rw [← hsq x, ← add_assoc, add_comm (x * x) x, add_assoc, add_self, hsq x]
  have h2 : x * x + x * x * x = x * x * x * x := by rw [← right_distrib, hsq x]
  exact h1.symm.trans h2

theorem w1_le_cube (hsq : ∀ a : T, a + a * a = a * a * a) (x : T) : natLE x (x * x * x) :=
  hsq x ▸ natLE_add_left x (x * x)

theorem w1_sq_le_cube (hsq : ∀ a : T, a + a * a = a * a * a) (x : T) :
    natLE (x * x) (x * x * x) :=
  hsq x ▸ natLE_add_right x (x * x)

end AlgebraicConsequences

section MultiplicativeConsequences

variable {T : Type*} [Semigroup T]

theorem w1_sq_cube (hcub : ∀ a b c : T, a * b * c = a * a * a * b * c)
    (hpow : ∀ a : T, a * a * a = a * a * a * a) (x t : T) :
    x * x * t = x * x * x * t :=
  (hcub x x t).trans (by rw [← hpow x])

private lemma w1_sq_mul_eq_sq_sq (hcomm : ∀ a b : T, a * b = b * a)
    (hcub : ∀ a b c : T, a * b * c = a * a * a * b * c)
    (hpow : ∀ a : T, a * a * a = a * a * a * a) (x y : T) :
    x * x * y = (x * x) * (y * y) := by
  have hsqc := w1_sq_cube hcub hpow
  calc x * x * y = y * (x * x) := hcomm _ _
    _ = y * y * y * (x * x) := by rw [← mul_assoc y x x, hcub y x x, mul_assoc]
    _ = (x * x * x) * (y * y * y) := by rw [hcomm _ (x * x), hsqc x (y * y * y)]
    _ = (y * y) * (x * x * x) := by rw [hcomm (x * x * x), ← hsqc y (x * x * x)]
    _ = (x * x) * (y * y) := by rw [hcomm (y * y), ← hsqc x (y * y)]

theorem w1_sq_swap (hcomm : ∀ a b : T, a * b = b * a)
    (hcub : ∀ a b c : T, a * b * c = a * a * a * b * c)
    (hpow : ∀ a : T, a * a * a = a * a * a * a) (x y : T) :
    x * x * y = x * (y * y) := by
  calc x * x * y = (x * x) * (y * y) := w1_sq_mul_eq_sq_sq hcomm hcub hpow x y
    _ = y * y * x := by rw [hcomm, ← w1_sq_mul_eq_sq_sq hcomm hcub hpow y x]
    _ = x * (y * y) := hcomm _ _

theorem w1_cube_mul_swap (hcomm : ∀ a b : T, a * b = b * a)
    (hsw : ∀ a b : T, a * a * b = a * (b * b)) (x y : T) :
    x * x * x * y = y * y * y * x := by
  calc x * x * x * y = x * (x * (y * y)) := by rw [mul_assoc, mul_assoc, ← mul_assoc x x y, hsw]
    _ = x * (y * y) * y := by rw [← mul_assoc x x (y * y), ← mul_assoc (x * x) y y, hsw]
    _ = y * y * y * x := by rw [mul_assoc, hcomm]

end MultiplicativeConsequences

section NormalForm

private lemma foldl_mul_perm {T α : Type*} [Semigroup T] (hcomm : ∀ a b : T, a * b = b * a)
    (v : α → T) {l₁ l₂ : List α} (hp : l₁.Perm l₂) (acc : T) :
    l₁.foldl (fun a z ↦ a * v z) acc = l₂.foldl (fun a z ↦ a * v z) acc := by
  induction hp generalizing acc with
  | nil => rfl
  | cons x _ ih => exact ih (acc * v x)
  | swap x y l =>
    simp only [List.foldl_cons]
    congr 1
    rw [mul_assoc, hcomm (v y) (v x), ← mul_assoc]
  | trans _ _ ih₁ ih₂ => exact (ih₁ acc).trans (ih₂ acc)

private lemma foldl_mul_shift {T α : Type*} [Semigroup T]
    (hcomm : ∀ a b : T, a * b = b * a) (v : α → T) (l : List α) (a b : T) :
    l.foldl (fun acc z ↦ acc * v z) a * b = l.foldl (fun acc z ↦ acc * v z) (a * b) := by
  induction l generalizing a with
  | nil => rfl
  | cons x t ih =>
    simp only [List.foldl_cons]
    rw [ih (a * v x), mul_assoc, hcomm (v x) b, ← mul_assoc]

/-- High-degree normal word `t_C = c^3 ∏_{z ∈ C \ {c}} z` for a nonempty finite set `C`. -/
def normalHigh {α : Type*} [LinearOrder α] (C : Finset α) (hC : C.Nonempty) :
    FreeSemigroup α :=
  let m := C.min' hC
  let rest := (C.erase m).sort (· ≤ ·)
  FreeSemigroup.ofList (m :: m :: m :: rest) (List.cons_ne_nil _ _)

theorem normalHigh_def {α : Type*} [LinearOrder α] (C : Finset α) (hC : C.Nonempty) :
    normalHigh C hC = FreeSemigroup.ofList
      (C.min' hC :: C.min' hC :: C.min' hC :: (C.erase (C.min' hC)).sort (· ≤ ·))
      (List.cons_ne_nil _ _) := rfl

@[simp] theorem vars_normalHigh {α : Type*} [LinearOrder α] (C : Finset α) (hC : C.Nonempty) :
    (normalHigh C hC).vars = C := by
  ext z
  simp only [normalHigh, FreeSemigroup.mem_vars, FreeSemigroup.toList_ofList, List.mem_cons,
    Finset.mem_sort]
  constructor
  · rintro (rfl | rfl | rfl | hz)
    · exact C.min'_mem hC
    · exact C.min'_mem hC
    · exact C.min'_mem hC
    · exact Finset.erase_subset _ _ hz
  · intro hz
    by_cases hzm : z = C.min' hC
    · exact Or.inl hzm
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hzm, hz⟩)))

theorem length_normalHigh {α : Type*} [LinearOrder α] (C : Finset α) (hC : C.Nonempty) :
    3 ≤ (normalHigh C hC).length := by
  rw [← FreeSemigroup.length_toList, normalHigh, FreeSemigroup.toList_ofList]
  simp only [List.length_cons]
  omega

/-- Normal form of a word `w` modulo `{xy ≈ yx, xyz ≈ x^3yz, x^3 ≈ x^4, x^2y ≈ xy^2}`
(`lem:norm-four`). -/
def normalWord {α : Type*} [LinearOrder α] (w : FreeSemigroup α) : FreeSemigroup α :=
  if w.length = 1 then FreeSemigroup.of w.head
  else if w.length = 2 then
    if w.vars.card = 1 then FreeSemigroup.of w.head * FreeSemigroup.of w.head
    else FreeSemigroup.of (w.vars.min' w.vars_nonempty) *
      FreeSemigroup.of (w.vars.max' w.vars_nonempty)
  else normalHigh w.vars w.vars_nonempty

theorem normalWord_def {α : Type*} [LinearOrder α] (w : FreeSemigroup α) :
    normalWord w =
      if w.length = 1 then FreeSemigroup.of w.head
      else if w.length = 2 then
        if w.vars.card = 1 then FreeSemigroup.of w.head * FreeSemigroup.of w.head
        else FreeSemigroup.of (w.vars.min' w.vars_nonempty) *
          FreeSemigroup.of (w.vars.max' w.vars_nonempty)
      else normalHigh w.vars w.vars_nonempty := rfl

/-- Predicate asserting that `w` is a normal word from `lem:norm-four`. -/
def IsNormalWord {α : Type*} [LinearOrder α] (w : FreeSemigroup α) : Prop :=
  normalWord w = w

theorem isNormalWord_def {α : Type*} [LinearOrder α] (w : FreeSemigroup α) :
    IsNormalWord w = (normalWord w = w) := rfl

private lemma nodup_perm_of_mem_iff {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hm : ∀ z, z ∈ l₁ ↔ z ∈ l₂) : l₁.Perm l₂ := by
  classical
  rw [List.perm_iff_count]; intro z; rw [h₁.count, h₂.count]; simp [hm z]

private lemma finset_min_lt_max_of_card_ne_one {α : Type*} [LinearOrder α] {s : Finset α}
    (hs : s.Nonempty) (hc : s.card ≠ 1) : s.min' hs < s.max' hs := by
  rw [lt_iff_le_and_ne]
  refine ⟨Finset.min'_le _ _ (Finset.max'_mem _ _), fun heq ↦ hc ?_⟩
  rw [Finset.card_eq_one]
  refine ⟨s.min' hs, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.min'_mem _ _, fun x hx ↦ le_antisymm
      ((Finset.le_max' _ _ hx).trans heq.symm.le) (Finset.min'_le _ _ hx)⟩⟩

private lemma fs_length_eq_one_iff {α : Type*} {w : FreeSemigroup α} :
    w.length = 1 ↔ w = FreeSemigroup.of w.head := by
  refine ⟨fun h ↦ FreeSemigroup.toList_injective ?_, fun h ↦ by rw [h, FreeSemigroup.length_of]⟩
  have hlen : (w.head :: w.tail).length = 1 := by
    rw [← FreeSemigroup.toList_def, FreeSemigroup.length_toList]; exact h
  have ht : w.tail = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
  rw [FreeSemigroup.toList_def, ht, FreeSemigroup.toList_of]

private lemma fs_length_eq_two_iff {α : Type*} {w : FreeSemigroup α} :
    w.length = 2 ↔ ∃ b, w = FreeSemigroup.of w.head * FreeSemigroup.of b := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hlen : w.tail.length = 1 := by
      have h1 : (w.head :: w.tail).length = 2 := by
        rw [← FreeSemigroup.toList_def, FreeSemigroup.length_toList]; exact h
      simpa using h1
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨b, FreeSemigroup.toList_injective (by
      rw [FreeSemigroup.toList_def, hb, FreeSemigroup.toList_mul, FreeSemigroup.toList_of,
        FreeSemigroup.toList_of, List.singleton_append])⟩
  · rintro ⟨b, h⟩
    rw [h]; simp [FreeSemigroup.length]

private lemma vars_of_mul_of {α : Type*} [DecidableEq α] (a b : α) :
    (FreeSemigroup.of a * FreeSemigroup.of b).vars = {a, b} := by
  ext z; simp [Finset.mem_insert, Finset.mem_singleton]

private lemma min'_eq_of_vars_pair {α : Type*} [LinearOrder α] {s : Finset α} (hs : s.Nonempty)
    {x y : α} (hvars : s = {x, y}) (hxy : x ≤ y) : s.min' hs = x := by
  refine le_antisymm (Finset.min'_le s x (hvars ▸ by simp))
    (Finset.le_min' s hs x fun z hz ↦ ?_)
  rw [hvars, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> [exact le_rfl; exact hxy]

private lemma max'_eq_of_vars_pair {α : Type*} [LinearOrder α] {s : Finset α} (hs : s.Nonempty)
    {x y : α} (hvars : s = {x, y}) (hxy : x ≤ y) : s.max' hs = y := by
  refine le_antisymm (Finset.max'_le s hs y fun z hz ↦ ?_)
    (Finset.le_max' s y (hvars ▸ by simp))
  rw [hvars, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> [exact hxy; exact le_rfl]

private lemma normalHigh_congr {α : Type*} [LinearOrder α] {C₁ C₂ : Finset α}
    (h₁ : C₁.Nonempty) (h₂ : C₂.Nonempty) (h : C₁ = C₂) :
    normalHigh C₁ h₁ = normalHigh C₂ h₂ := by
  subst h; rfl

theorem isNormalWord_normalWord {α : Type*} [LinearOrder α] (w : FreeSemigroup α) :
    IsNormalWord (normalWord w) := by
  rw [isNormalWord_def]
  by_cases h1 : w.length = 1
  · have hw : normalWord w = FreeSemigroup.of w.head := by simp [normalWord_def, h1]
    rw [hw, normalWord_def]; simp [FreeSemigroup.length_of]
  · by_cases h2 : w.length = 2
    · by_cases hc : w.vars.card = 1
      · have hw : normalWord w = FreeSemigroup.of w.head * FreeSemigroup.of w.head := by
          simp [normalWord_def, h2, hc]
        have hlen : (FreeSemigroup.of w.head * FreeSemigroup.of w.head).length = 2 := by
          simp [FreeSemigroup.length]
        rw [hw, normalWord_def]; simp [hlen]
      · set a := w.vars.min' w.vars_nonempty
        set b := w.vars.max' w.vars_nonempty
        have hw : normalWord w = FreeSemigroup.of a * FreeSemigroup.of b := by
          simp [normalWord_def, h2, hc, a, b]
        have hab : a < b := finset_min_lt_max_of_card_ne_one w.vars_nonempty hc
        have hlen : (FreeSemigroup.of a * FreeSemigroup.of b).length = 2 := by
          simp [FreeSemigroup.length]
        have hvars := vars_of_mul_of a b
        have hcard : (FreeSemigroup.of a * FreeSemigroup.of b).vars.card = 2 := by
          rw [hvars, Finset.card_pair hab.ne]
        have hmin := min'_eq_of_vars_pair (FreeSemigroup.of a * FreeSemigroup.of b).vars_nonempty
          hvars hab.le
        have hmax := max'_eq_of_vars_pair (FreeSemigroup.of a * FreeSemigroup.of b).vars_nonempty
          hvars hab.le
        rw [hw, normalWord_def]
        simp only [hlen, hcard, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hmin, hmax]
    · have hw : normalWord w = normalHigh w.vars w.vars_nonempty := by
        simp [normalWord_def, h1, h2]
      have hlen := length_normalHigh w.vars w.vars_nonempty
      have h1' : (normalHigh w.vars w.vars_nonempty).length ≠ 1 := by omega
      have h2' : (normalHigh w.vars w.vars_nonempty).length ≠ 2 := by omega
      rw [hw, normalWord_def]; simp [h1', h2', vars_normalHigh]

theorem lift_normalHigh_pivot {T α : Type*} [Semigroup T] [LinearOrder α]
    (hcomm : ∀ a b : T, a * b = b * a) (hsw : ∀ a b : T, a * a * b = a * (b * b))
    (v : α → T) (C : Finset α) (hC : C.Nonempty) {x : α} (hx : x ∈ C) :
    FreeSemigroup.lift v (normalHigh C hC) =
      ((C.erase x).sort (· ≤ ·)).foldl (fun acc z ↦ acc * v z) (v x * v x * v x) := by
  have lift_fold : ∀ (a : α) (rest : List α),
      FreeSemigroup.lift v (FreeSemigroup.ofList (a :: a :: a :: rest) (List.cons_ne_nil _ _)) =
        rest.foldl (fun acc z ↦ acc * v z) (v a * v a * v a) := fun a rest ↦ by
    rw [FreeSemigroup.ofList_def]; simp [FreeSemigroup.lift_mk_eq_foldl, mul_assoc]
  rw [normalHigh, lift_fold]
  set m := C.min' hC
  by_cases hxm : x = m
  · subst hxm; rfl
  · have hx_er : x ≠ m ∧ x ∈ C := ⟨hxm, hx⟩
    have hm_er : m ≠ x ∧ m ∈ C := ⟨Ne.symm hxm, C.min'_mem hC⟩
    have hnd1 : (x :: ((C.erase m).erase x).sort (· ≤ ·)).Nodup :=
      List.nodup_cons.mpr ⟨by simp, ((C.erase m).erase x).sort_nodup (· ≤ ·)⟩
    have hperm1 : ((C.erase m).sort (· ≤ ·)).Perm (x :: ((C.erase m).erase x).sort (· ≤ ·)) :=
      nodup_perm_of_mem_iff ((C.erase m).sort_nodup (· ≤ ·)) hnd1 fun z ↦ by
        simp only [Finset.mem_sort, List.mem_cons, Finset.mem_erase]
        rcases eq_or_ne z x with rfl | hzx
        · simp [hx_er]
        · simp [hzx]
    have hnd2 : (m :: ((C.erase m).erase x).sort (· ≤ ·)).Nodup :=
      List.nodup_cons.mpr ⟨by simp, ((C.erase m).erase x).sort_nodup (· ≤ ·)⟩
    have hperm2 : ((C.erase x).sort (· ≤ ·)).Perm (m :: ((C.erase m).erase x).sort (· ≤ ·)) :=
      nodup_perm_of_mem_iff ((C.erase x).sort_nodup (· ≤ ·)) hnd2 fun z ↦ by
        simp only [Finset.mem_sort, List.mem_cons, Finset.mem_erase]
        rcases eq_or_ne z m with rfl | hzm
        · simp [hm_er]
        · simp [hzm]
    rw [foldl_mul_perm hcomm v hperm1, foldl_mul_perm hcomm v hperm2]
    simp only [List.foldl_cons]
    rw [w1_cube_mul_swap hcomm hsw (v m) (v x)]

private lemma lift_normalHigh_mul_var {T α : Type*} [Semigroup T] [LinearOrder α]
    (hcomm : ∀ a b : T, a * b = b * a) (hpow : ∀ a : T, a * a * a = a * a * a * a)
    (hsw : ∀ a b : T, a * a * b = a * (b * b))
    (v : α → T) (C : Finset α) (hC : C.Nonempty) (y : α) :
    FreeSemigroup.lift v (normalHigh C hC) * v y =
      FreeSemigroup.lift v (normalHigh (insert y C) (Finset.insert_nonempty y C)) := by
  by_cases hy : y ∈ C
  · rw [lift_normalHigh_pivot hcomm hsw v C hC hy, foldl_mul_shift hcomm, ← hpow (v y),
      ← lift_normalHigh_pivot hcomm hsw v C hC hy]
    congr 1
    exact normalHigh_congr hC (Finset.insert_nonempty y C) (Finset.insert_eq_of_mem hy).symm
  · have hyn : y ≠ C.min' hC := fun h ↦ hy (h ▸ C.min'_mem hC)
    have hnd : (y :: (C.erase (C.min' hC)).sort (· ≤ ·)).Nodup :=
      List.nodup_cons.mpr ⟨by simp [hy], (C.erase (C.min' hC)).sort_nodup (· ≤ ·)⟩
    have hperm : (((insert y C).erase (C.min' hC)).sort (· ≤ ·)).Perm
        (y :: (C.erase (C.min' hC)).sort (· ≤ ·)) :=
      nodup_perm_of_mem_iff (((insert y C).erase (C.min' hC)).sort_nodup (· ≤ ·)) hnd fun z ↦ by
        simp only [Finset.mem_sort, Finset.mem_erase, Finset.mem_insert, List.mem_cons]
        rcases eq_or_ne z y with rfl | hzy
        · simp [hyn]
        · simp [hzy]
    rw [lift_normalHigh_pivot hcomm hsw v C hC (C.min'_mem hC),
      lift_normalHigh_pivot hcomm hsw v (insert y C) (Finset.insert_nonempty y C)
        (Finset.mem_insert_of_mem (C.min'_mem hC)),
      foldl_mul_perm hcomm v hperm]
    simp only [List.foldl_cons]
    rw [foldl_mul_shift hcomm]

/-- **Lemma `lem:norm-four`**: Modulo `xy = yx`, `xyz = x^3yz`, `x^3 = x^4`, and `x^2y = xy^2`,
every word evaluates identically to `normalWord w`. -/
theorem lift_normalWord_eq {T α : Type*} [Semigroup T] [LinearOrder α]
    (hcomm : ∀ a b : T, a * b = b * a)
    (hcub : ∀ a b c : T, a * b * c = a * a * a * b * c)
    (hpow : ∀ a : T, a * a * a = a * a * a * a)
    (hsw : ∀ a b : T, a * a * b = a * (b * b))
    (v : α → T) (w : FreeSemigroup α) :
    FreeSemigroup.lift v w = FreeSemigroup.lift v (normalWord w) := by
  dsimp only [normalWord]
  split_ifs with h1 h2 hc
  · rw [← fs_length_eq_one_iff.mp h1]
  · obtain ⟨b, hb⟩ := fs_length_eq_two_iff.mp h2
    have hvars : w.vars = {w.head, b} := by rw [hb]; simp
    have hbw : b = w.head := by
      rw [hvars] at hc; by_contra hne
      have : ({w.head, b} : Finset α).card = 2 := Finset.card_pair (Ne.symm hne)
      rw [hc] at this; omega
    nth_rw 1 [hb]; rw [hbw]
  · obtain ⟨b, hb⟩ := fs_length_eq_two_iff.mp h2
    have hvars : w.vars = {w.head, b} := by rw [hb]; simp
    have hne : w.head ≠ b := by
      rintro heq; rw [hvars, heq, Finset.pair_eq_singleton, Finset.card_singleton] at hc
      exact hc rfl
    nth_rw 1 [hb]
    rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
      map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
    rcases lt_trichotomy w.head b with hab | heq | hba
    · rw [min'_eq_of_vars_pair w.vars_nonempty hvars hab.le,
        max'_eq_of_vars_pair w.vars_nonempty hvars hab.le]
    · exact (hne heq).elim
    · have hvars' : w.vars = {b, w.head} := hvars.trans (Finset.pair_comm _ _)
      rw [min'_eq_of_vars_pair w.vars_nonempty hvars' hba.le,
        max'_eq_of_vars_pair w.vars_nonempty hvars' hba.le, hcomm]
  · have hpos := List.length_pos_iff_ne_nil.mpr w.toList_ne_nil
    rw [← FreeSemigroup.length_toList] at h1 h2
    have h3 : 3 ≤ w.toList.length := by omega
    clear h1 h2 hpos
    induction w using FreeSemigroup.recOnMul with
    | ih1 a => simp [FreeSemigroup.toList_of] at h3
    | @ih2 a u _ ih =>
      rw [FreeSemigroup.toList_mul, FreeSemigroup.toList_of, List.singleton_append,
        List.length_cons] at h3
      rcases Nat.lt_or_eq_of_le (by omega : 2 ≤ u.toList.length) with hgt2 | hu2
      · rw [map_mul, FreeSemigroup.lift_of, hcomm (v a), ih hgt2,
          lift_normalHigh_mul_var hcomm hpow hsw]
        congr 1
        exact normalHigh_congr _ _ (by simp [FreeSemigroup.vars_mul, FreeSemigroup.vars_of])
      · obtain ⟨c, hc2⟩ := fs_length_eq_two_iff.mp
          (by rw [← FreeSemigroup.length_toList]; exact hu2.symm)
        rw [hc2, map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of,
          FreeSemigroup.lift_of, ← mul_assoc, hcub (v a) (v u.head) (v c)]
        have ha_nh : v a * v a * v a =
            FreeSemigroup.lift v (normalHigh {a} (Finset.singleton_nonempty a)) := by
          rw [lift_normalHigh_pivot hcomm hsw v {a} _ (Finset.mem_singleton_self a)]; simp
        rw [ha_nh, lift_normalHigh_mul_var hcomm hpow hsw, lift_normalHigh_mul_var hcomm hpow hsw]
        congr 1; refine normalHigh_congr _ _ ?_
        ext z; simp [FreeSemigroup.vars_mul, FreeSemigroup.vars_of]; tauto

/-- Syntactic form of `lem:norm-four`: every word is derivable from `w1Basis` to `normalWord w`. -/
theorem derives_normalWord {n : ℕ} (w : FreeSemigroup (Fin n)) :
    Derives w1Basis w.toTerm (normalWord w).toTerm := by
  rw [w1Basis_def, derives_aiAxioms_union_iff.{0}]
  intro T _ hT v
  obtain ⟨hcomm, hcub, hsq, _, _, _⟩ := w1_laws_of_sat fun e he ↦ hT e he
  have hpow := w1_derived_power hsq
  have hsw := w1_sq_swap hcomm hcub hpow
  simp only [FreeSemigroup.realize_toTerm]
  exact lift_normalWord_eq hcomm hcub hpow hsw v w

end NormalForm

section Completeness

theorem listProd_perm_of_comm {T : Type*} [Semigroup T] (hcomm : ∀ a b : T, a * b = b * a)
    {l₁ l₂ : List T} (hp : l₁.Perm l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    listProd l₁ h₁ = listProd l₂ h₂ := by
  induction hp with
  | nil => exact (h₁ rfl).elim
  | @cons x xs ys hp' ih =>
    by_cases hxs : xs = []
    · have hys : ys = [] := List.length_eq_zero_iff.mp (hp'.length_eq.symm.trans (by simp [hxs]))
      subst hxs hys; rfl
    · have hys : ys ≠ [] := fun h ↦
        hxs (List.length_eq_zero_iff.mp (hp'.length_eq.trans (by simp [h])))
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hxs
      obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil hys
      rw [listProd_cons_cons, listProd_cons_cons, ih (List.cons_ne_nil a t) (List.cons_ne_nil b t')]
  | swap x y l =>
    cases l with
    | nil => simp [hcomm]
    | cons z t => simp only [listProd_cons_cons, ← mul_assoc, hcomm y x]
  | @trans l₁ l₂ l₃ hp₁₂ hp₂₃ ih₁ ih₂ =>
    have hm : l₂ ≠ [] := fun h ↦
      h₁ (List.length_eq_zero_iff.mp (hp₁₂.length_eq.trans (by simp [h])))
    exact (ih₁ h₁ hm).trans (ih₂ hm h₂)

theorem lift_eq_listProd {T α : Type*} [Semigroup T] (v : α → T) (w : FreeSemigroup α) :
    FreeSemigroup.lift v w = listProd (w.toList.map v) (by simp) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [FreeSemigroup.toList_of]
  | ih2 a u _ ih =>
    rw [map_mul, FreeSemigroup.lift_of, ih]
    have hu : u.toList.map v ≠ [] := by simp
    have h1 : (FreeSemigroup.of a * u).toList.map v = [v a] ++ u.toList.map v := by
      simp [FreeSemigroup.toList_mul, FreeSemigroup.toList_of]
    rw [listProd_eq_of_eq h1 _ (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _),
      listProd_append [v a] (u.toList.map v) (List.cons_ne_nil _ _) hu, listProd_singleton]

theorem lift_perm_of_comm {T α : Type*} [Semigroup T] (hcomm : ∀ a b : T, a * b = b * a)
    (v : α → T) {w₁ w₂ : FreeSemigroup α} (hp : w₁.toList.Perm w₂.toList) :
    FreeSemigroup.lift v w₁ = FreeSemigroup.lift v w₂ := by
  rw [lift_eq_listProd, lift_eq_listProd]
  exact listProd_perm_of_comm hcomm (hp.map v) _ _

private lemma perm_append_of_nodup_subset {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : ∃ r, l₂.Perm (l₁ ++ r) := by
  classical
  induction l₁ generalizing l₂ with
  | nil => exact ⟨l₂, List.Perm.refl _⟩
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hat, htnd⟩
    obtain ⟨s, r, rfl⟩ := List.append_of_mem (hsub a List.mem_cons_self)
    obtain ⟨r', hr'⟩ := ih htnd (l₂ := s ++ r) fun x hx ↦ by
      have hne : x ≠ a := fun h ↦ hat (h ▸ hx)
      simpa [hne] using hsub x (List.mem_cons_of_mem a hx)
    exact ⟨r', List.perm_middle.trans (hr'.cons a)⟩

theorem w1_high_absorb {T α : Type*} [AddIdempSemiring T] [LinearOrder α]
    (hcomm : ∀ a b : T, a * b = b * a) (hsq : ∀ a : T, a + a * a = a * a * a)
    (habs : ∀ a b : T, a * a * a + a * b = a * a * a)
    (v : α → T) {D : Finset α} (hD : D.Nonempty) {m : FreeSemigroup α} (hDm : D ⊆ m.vars) :
    natLE (FreeSemigroup.lift v m) (FreeSemigroup.lift v (normalHigh D hD)) := by
  let d := D.min' hD
  let rest := (D.erase d).sort (· ≤ ·)
  have hnd : (d :: rest).Nodup :=
    List.nodup_cons.mpr ⟨by simp [rest], (D.erase d).sort_nodup (· ≤ ·)⟩
  obtain ⟨r, hperm⟩ := perm_append_of_nodup_subset hnd fun z hz ↦ by
    simp only [List.mem_cons, Finset.mem_sort, Finset.mem_erase, rest] at hz
    refine FreeSemigroup.mem_vars.mp (hDm ?_)
    rcases hz with rfl | ⟨_, hzD⟩
    · exact D.min'_mem hD
    · exact hzD
  have hnh : FreeSemigroup.lift v (normalHigh D hD) =
      listProd (([d, d, d] ++ rest).map v) (by simp) := by
    rw [lift_eq_listProd]
    exact listProd_eq_of_eq (by simp [normalHigh, rest, d]) _ _
  rw [lift_eq_listProd, hnh]
  have hperm' : (m.toList.map v).Perm ((d :: r ++ rest).map v) :=
    List.Perm.map v (hperm.trans (List.Perm.cons d List.perm_append_comm))
  rw [listProd_perm_of_comm hcomm hperm' _ (by simp)]
  have hd_r : natLE (listProd ((d :: r).map v) (by simp)) (v d * (v d * v d)) := by
    rw [← mul_assoc]
    cases r with
    | nil => simpa using w1_le_cube hsq (v d)
    | cons a ar =>
      change natLE (v d * listProd ((a :: ar).map v) (by simp)) (v d * v d * v d)
      rw [natLE_iff, add_comm]
      exact habs (v d) _
  cases rest with
  | nil => simpa [mul_assoc] using hd_r
  | cons b bs =>
    have h1 : ((d :: r ++ b :: bs).map v) = (d :: r).map v ++ (b :: bs).map v := by simp
    have h2 : (([d, d, d] ++ b :: bs).map v) = [v d, v d, v d] ++ (b :: bs).map v := rfl
    rw [listProd_eq_of_eq h1 _ (List.append_ne_nil_of_left_ne_nil (by simp) _),
      listProd_eq_of_eq h2 _ (List.append_ne_nil_of_left_ne_nil (by simp) _),
      listProd_append ((d :: r).map v) ((b :: bs).map v) (by simp) (by simp),
      listProd_append [v d, v d, v d] ((b :: bs).map v) (by simp) (by simp)]
    exact mul_natLE_mul_right hd_r _

@[simp] theorem vars_normalWord {α : Type*} [LinearOrder α] (w : FreeSemigroup α) :
    (normalWord w).vars = w.vars := by
  by_cases h1 : w.length = 1
  · rw [normalWord_def]; simp only [h1, ↓reduceIte]; rw [← fs_length_eq_one_iff.mp h1]
  · by_cases h2 : w.length = 2
    · by_cases hc : w.vars.card = 1
      · rw [normalWord_def]; simp only [h2, hc, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, Finset.union_idempotent]
        symm
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨FreeSemigroup.mem_vars.mpr
          (by simp [FreeSemigroup.toList_def]), fun z hz ↦ ?_⟩
        rcases Finset.card_eq_one.mp hc with ⟨x, hx⟩
        have hm : w.head ∈ ({x} : Finset α) := hx ▸ FreeSemigroup.mem_vars.mpr
          (by simp [FreeSemigroup.toList_def])
        rw [hx, Finset.mem_singleton] at hz; rw [Finset.mem_singleton] at hm
        exact hz.trans hm.symm
      · obtain ⟨b, hb⟩ := fs_length_eq_two_iff.mp h2
        have hvars : w.vars = {w.head, b} := by rw [hb]; simp
        rw [normalWord_def]; simp only [h2, hc, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        rcases le_total w.head b with hab | hba
        · rw [min'_eq_of_vars_pair w.vars_nonempty hvars hab,
            max'_eq_of_vars_pair w.vars_nonempty hvars hab, vars_of_mul_of, hvars]
        · have hvars' : w.vars = {b, w.head} := hvars.trans (Finset.pair_comm _ _)
          rw [min'_eq_of_vars_pair w.vars_nonempty hvars' hba,
            max'_eq_of_vars_pair w.vars_nonempty hvars' hba, vars_of_mul_of, hvars']
    · rw [normalWord_def]; simp only [h1, h2, ↓reduceIte, vars_normalHigh]

theorem normalWord_cases {α : Type*} [LinearOrder α] {w : FreeSemigroup α} (hw : IsNormalWord w) :
    (∃ x, w = FreeSemigroup.of x) ∨
    (∃ x, w = FreeSemigroup.of x * FreeSemigroup.of x) ∨
    (∃ x y, x < y ∧ w = FreeSemigroup.of x * FreeSemigroup.of y) ∨
    (3 ≤ w.length ∧ w = normalHigh w.vars w.vars_nonempty) := by
  have heq : normalWord w = w := hw
  dsimp only [normalWord] at heq
  split_ifs at heq with h1 h2 hc
  · exact Or.inl ⟨w.head, heq.symm⟩
  · exact Or.inr (Or.inl ⟨w.head, heq.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, finset_min_lt_max_of_card_ne_one w.vars_nonempty hc,
      heq.symm⟩))
  · have hlen : 1 ≤ w.toList.length :=
      Nat.succ_le_of_lt (List.length_pos_iff_ne_nil.mpr w.toList_ne_nil)
    rw [FreeSemigroup.length_toList] at hlen
    exact Or.inr (Or.inr (Or.inr ⟨by omega, heq.symm⟩))

private lemma w1_lin_quad_overlap {T α : Type*} [AddIdempSemiring T] [LinearOrder α]
    (hcomm : ∀ a b : T, a * b = b * a) (hsq : ∀ a : T, a + a * a = a * a * a)
    (hmix : ∀ a b : T, a + a * b = a + a * b + a * a * a * b)
    (hsw : ∀ a b : T, a * a * b = a * (b * b))
    (v : α → T) {z : α} {p : FreeSemigroup α} (hp : IsNormalWord p)
    (hlen : p.length = 2) (hz : z ∈ p.vars) :
    natLE (FreeSemigroup.lift v (normalHigh p.vars p.vars_nonempty))
      (v z + FreeSemigroup.lift v p) := by
  rcases normalWord_cases hp with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩ | ⟨h3, _⟩
  · simp [FreeSemigroup.length_of] at hlen
  · rw [FreeSemigroup.vars_mul, FreeSemigroup.vars_of, Finset.union_idempotent,
      Finset.mem_singleton] at hz
    subst hz
    rw [lift_normalHigh_pivot hcomm hsw v _ _ (x := z) (by simp)]
    have hvars : (FreeSemigroup.of z * FreeSemigroup.of z).vars = {z} := by simp
    rw [hvars, Finset.erase_singleton, Finset.sort_empty]
    simp only [List.foldl_nil, map_mul, FreeSemigroup.lift_of, natLE_iff]
    rw [add_comm, hsq (v z), add_self]
  · rw [lift_normalHigh_pivot hcomm hsw v _ _ hz, map_mul,
      FreeSemigroup.lift_of, FreeSemigroup.lift_of]
    have hvars := vars_of_mul_of x y
    have hzx : z = x ∨ z = y := by simpa [hvars] using hz
    rcases hzx with rfl | rfl
    · have her : ((FreeSemigroup.of z * FreeSemigroup.of y).vars.erase z).sort (· ≤ ·) = [y] := by
        rw [hvars, Finset.erase_insert (by simp [hxy.ne]), Finset.sort_singleton]
      rw [her, List.foldl_cons, List.foldl_nil, natLE_iff, add_comm]
      exact (hmix (v z) (v y)).symm
    · have her : ((FreeSemigroup.of x * FreeSemigroup.of z).vars.erase z).sort (· ≤ ·) = [x] := by
        rw [hvars, Finset.pair_comm, Finset.erase_insert (by simp [hxy.ne.symm]),
          Finset.sort_singleton]
      rw [her, List.foldl_cons, List.foldl_nil, natLE_iff, hcomm (v x) (v z), add_comm]
      exact (hmix (v z) (v x)).symm
  · omega

private lemma normalWord_vars_subset_singleton {n : ℕ} {x : Fin n} {p : FreeSemigroup (Fin n)}
    (hp : IsNormalWord p) (hsub : p.vars ⊆ {x}) :
    p = FreeSemigroup.of x ∨ p = FreeSemigroup.of x * FreeSemigroup.of x ∨
      p = normalHigh {x} (Finset.singleton_nonempty x) := by
  have hvars : p.vars = {x} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨by obtain ⟨z, hz⟩ := p.vars_nonempty; exact Finset.mem_singleton.mp (hsub hz) ▸ hz,
     fun z hz ↦ Finset.mem_singleton.mp (hsub hz)⟩
  rcases normalWord_cases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨_, hph⟩
  · have : a = x := by simpa using hvars
    exact Or.inl (by subst this; rfl)
  · have : a = x := by simpa using hvars
    exact Or.inr (Or.inl (by subst this; rfl))
  · exfalso
    have h2 : ({a, b} : Finset (Fin n)).card ≤ 1 := by
      rw [← vars_of_mul_of a b, hvars]; simp
    rw [Finset.card_pair hab.ne] at h2; omega
  · exact Or.inr (Or.inr (by rw [hph]; congr 1))

private lemma w1_absorb_of_high_or_overlap {T : Type*} [AddIdempSemiring T] {n : ℕ}
    (hT : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2) (v : Fin n → T)
    {q' : FreeSemigroup (Fin n)} {D : Finset (FreeSemigroup (Fin n))} (hD : D.Nonempty)
    (hD_norm : ∀ p ∈ D, IsNormalWord p) (hD_sub : ∀ p ∈ D, p.vars ⊆ q'.vars)
    (hcond : (∃ p ∈ D, 3 ≤ p.length) ∨
      ∃ z, FreeSemigroup.of z ∈ D ∧ ∃ p ∈ D, p.length = 2 ∧ z ∈ p.vars) :
    natLE (FreeSemigroup.lift v q') (finsetSum D hD (FreeSemigroup.lift v)) := by
  obtain ⟨hcomm, hcub, hsq, hmix, habs, _⟩ := w1_laws_of_sat hT
  have hsw := w1_sq_swap hcomm hcub (w1_derived_power hsq)
  rcases hcond with ⟨p, hpD, hp3⟩ | ⟨z, hzD, p, hpD, hp2, hzp⟩
  · rcases normalWord_cases (hD_norm p hpD) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, hph⟩
    · simp [h, FreeSemigroup.length_of] at hp3
    · simp [h, FreeSemigroup.length] at hp3
    · simp [h, FreeSemigroup.length] at hp3
    · have hle := w1_high_absorb hcomm hsq habs v p.vars_nonempty (hD_sub p hpD)
      rw [← hph] at hle
      exact natLE_trans hle (natLE_finsetSum hD (FreeSemigroup.lift v) hpD)
  · have h1 := w1_high_absorb hcomm hsq habs v p.vars_nonempty (hD_sub p hpD)
    have h2 := w1_lin_quad_overlap hcomm hsq hmix hsw v (hD_norm p hpD) hp2 hzp
    have h3 : natLE (v z + FreeSemigroup.lift v p) (finsetSum D hD (FreeSemigroup.lift v)) :=
      add_natLE_iff.mpr ⟨by simpa using natLE_finsetSum hD (FreeSemigroup.lift v) hzD,
        natLE_finsetSum hD (FreeSemigroup.lift v) hpD⟩
    exact natLE_trans (natLE_trans h1 h2) h3

private lemma a1Flat_refute_single_sq {n : ℕ} {D : Finset (FreeSemigroup (Fin n))}
    (hD : D.Nonempty) (hD_norm : ∀ p ∈ D, IsNormalWord p)
    {u w : Fin n} (huw : u ≠ w) (hD_sub : ∀ p ∈ D, p.vars ⊆ {u, w})
    (hA1 : ∀ g : Fin n → A1Flat,
      natLE (FreeSemigroup.lift g (FreeSemigroup.of u * FreeSemigroup.of w))
        (finsetSum D hD (FreeSemigroup.lift g)))
    (huw_not : ∀ p ∈ D, ¬ (p.length = 2 ∧ p.vars = {u, w}))
    (huu : FreeSemigroup.of u * FreeSemigroup.of u ∈ D)
    (hww : FreeSemigroup.of w * FreeSemigroup.of w ∉ D)
    (hhigh : ∀ p ∈ D, ¬ 3 ≤ p.length)
    (hov : ∀ z, FreeSemigroup.of z ∈ D → ∀ p ∈ D, p.length = 2 → z ∉ p.vars) : False := by
  have hu_not : FreeSemigroup.of u ∉ D := fun huD ↦
    hov u huD (FreeSemigroup.of u * FreeSemigroup.of u) huu
      (by simp [FreeSemigroup.length]) (by simp)
  let g : Fin n → A1Flat := fun z ↦ if z = u then A1Flat.a else A1Flat.b
  have hsum : natLE (finsetSum D hD (FreeSemigroup.lift g)) A1Flat.b := by
    rw [finsetSum_natLE_iff]
    intro p hp
    rcases normalWord_cases (hD_norm p hp) with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨h3, _⟩
    · have ha : a ∈ ({u, w} : Finset (Fin n)) := hD_sub _ hp (by simp)
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact (hu_not hp).elim
      · rw [Finset.mem_singleton] at ha'; subst ha'; simp [g, huw.symm]
    · have ha : a ∈ ({u, w} : Finset (Fin n)) := hD_sub _ hp (by simp)
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · simp [g, A1Flat.a_mul_a]
      · rw [Finset.mem_singleton] at ha'; subst ha'; exact (hww hp).elim
    · exfalso
      refine huw_not _ hp ⟨by simp [FreeSemigroup.length], Finset.eq_of_subset_of_card_le ?_ ?_⟩
      · exact hD_sub _ hp
      · rw [vars_of_mul_of a b, Finset.card_pair hab.ne]
        exact (Finset.card_pair huw).le
    · exact (hhigh p hp h3).elim
  have hgq : FreeSemigroup.lift g (FreeSemigroup.of u * FreeSemigroup.of w) = A1Flat.infty := by
    rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]; simp [g, huw.symm]
  have hcontra := natLE_trans (hgq ▸ hA1 g) hsum
  rw [natLE_iff] at hcontra; exact absurd hcontra (by decide)

private lemma w1_norm_u {S : Type*} [AddIdempSemiring S]
    (hS : ∀ e ∈ w1RelAxioms, SatisfiesEquation S e.2.1 e.2.2) {n : ℕ}
    (u : addIdempSemiring.Term (Fin n)) (v : Fin n → S) :
    u.realize v = (finsetToTerm (u.wordSupport.image normalWord)
      (u.wordSupport_nonempty.image normalWord)).realize v := by
  classical
  obtain ⟨hcommS, hcubS, hsqS, _, _, _⟩ := w1_laws_of_sat hS
  have hpowS := w1_derived_power hsqS
  have hswS := w1_sq_swap hcommS hcubS hpowS
  rw [realize_eq_finsetSum_wordSupport, realize_finsetToTerm]
  refine natLE_antisymm ?_ ?_
  · rw [finsetSum_natLE_iff]; intro w hw
    rw [lift_normalWord_eq hcommS hcubS hpowS hswS v w]
    exact natLE_finsetSum _ _ (Finset.mem_image_of_mem _ hw)
  · rw [finsetSum_natLE_iff]; intro p hp
    rw [Finset.mem_image] at hp; rcases hp with ⟨w, hw, rfl⟩
    rw [← lift_normalWord_eq hcommS hcubS hpowS hswS v w]
    exact natLE_finsetSum _ _ hw

private lemma lift_normalHigh_singleton {T α : Type*} [Semigroup T] [LinearOrder α]
    (hcomm : ∀ a b : T, a * b = b * a) (hsw : ∀ a b : T, a * a * b = a * (b * b))
    (v : α → T) (x : α) :
    FreeSemigroup.lift v (normalHigh {x} (Finset.singleton_nonempty x)) = v x * v x * v x := by
  rw [lift_normalHigh_pivot hcomm hsw v {x} _ (Finset.mem_singleton_self x)]; simp

private lemma finsetSum_const {S ι : Type*} [AddIdempSemiring S] {s : Finset ι} (hs : s.Nonempty)
    {f : ι → S} {c : S} (hfc : ∀ x ∈ s, f x = c) : finsetSum s hs f = c :=
  natLE_antisymm ((finsetSum_natLE_iff _ _).mpr fun x hx ↦ hfc x hx ▸ natLE_refl c)
    (let ⟨x, hx⟩ := hs; hfc x hx ▸ natLE_finsetSum hs f hx)

private lemma w1_basis_complete_absorb {T : Type*} [AddIdempSemiring T]
    (hT : ∀ e ∈ w1RelAxioms, SatisfiesEquation T e.2.1 e.2.2) {n : ℕ}
    (q : FreeSemigroup (Fin n)) (u : addIdempSemiring.Term (Fin n))
    (hhat : SatisfiesEquation (HatMirrorWordSemiring 1) (addTerm q.toTerm u) u) :
    SatisfiesEquation T (addTerm q.toTerm u) u := by
  classical
  obtain ⟨hcomm, hcub, hsq, _, _, hquad⟩ := w1_laws_of_sat hT
  have hpow := w1_derived_power hsq
  have hsw := w1_sq_swap hcomm hcub hpow
  let uNorm : addIdempSemiring.Term (Fin n) :=
    finsetToTerm (u.wordSupport.image normalWord) (u.wordSupport_nonempty.image normalWord)
  let q' : FreeSemigroup (Fin n) := normalWord q
  have hhat' : SatisfiesEquation (ZeroAdjunction A1Flat) (addTerm q'.toTerm uNorm) uNorm := by
    rw [hatA1Equiv.satisfiesEquation_iff]; intro v
    have hv := hhat v
    obtain ⟨hcommH, hcubH, hsqH, _⟩ := w1_laws_of_sat satisfies_w1RelAxioms_hatMirrorWord_one
    have hpowH := w1_derived_power hsqH
    simp only [realize_addTerm, FreeSemigroup.realize_toTerm] at hv ⊢
    rw [← lift_normalWord_eq hcommH hcubH hpowH (w1_sq_swap hcommH hcubH hpowH) v q,
      ← w1_norm_u satisfies_w1RelAxioms_hatMirrorWord_one u v]
    exact hv
  obtain ⟨hD, hA1⟩ := (zeroAdjunction_satisfies_word_absorb_iff_natLE q' uNorm).mp hhat'
  set D := restrictWord q' uNorm
  have hA1' : ∀ g : Fin n → A1Flat,
      natLE (FreeSemigroup.lift g q') (finsetSum D hD (FreeSemigroup.lift g)) := hA1
  have hD_norm : ∀ p ∈ D, IsNormalWord p := fun p hp ↦ by
    have hmem := (mem_restrictWord.mp hp).1
    dsimp only [uNorm] at hmem
    rw [wordSupport_finsetToTerm, Finset.mem_image] at hmem
    rcases hmem with ⟨w, _, rfl⟩
    exact isNormalWord_normalWord w
  have hD_sub : ∀ p ∈ D, p.vars ⊆ q'.vars := fun p hp ↦ (mem_restrictWord.mp hp).2
  intro v
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, w1_norm_u hT u v,
    lift_normalWord_eq hcomm hcub hpow hsw v q, ← natLE_iff]
  change natLE (FreeSemigroup.lift v q') (uNorm.realize v)
  suffices h : natLE (FreeSemigroup.lift v q') (finsetSum D hD (FreeSemigroup.lift v)) by
    refine natLE_trans h ?_
    rw [realize_eq_finsetSum_wordSupport, finsetSum_natLE_iff]
    intro p hp
    exact natLE_finsetSum uNorm.wordSupport_nonempty (FreeSemigroup.lift v)
      (mem_restrictWord.mp hp).1
  rcases normalWord_cases (isNormalWord_normalWord q) with
    ⟨x, hqx⟩ | ⟨x, hqx⟩ | ⟨x, y, hxy, hqx⟩ | ⟨hq3, _⟩
  · change q' = FreeSemigroup.of x at hqx
    have hcases : ∀ p ∈ D, p = FreeSemigroup.of x ∨
        p = FreeSemigroup.of x * FreeSemigroup.of x ∨
        p = normalHigh {x} (Finset.singleton_nonempty x) := fun p hp ↦
      normalWord_vars_subset_singleton (hD_norm p hp) (by simpa [hqx] using hD_sub p hp)
    by_cases h1 : FreeSemigroup.of x ∈ D
    · rw [hqx]; exact natLE_finsetSum hD (FreeSemigroup.lift v) h1
    · by_cases h3 : normalHigh {x} (Finset.singleton_nonempty x) ∈ D
      · rw [hqx, FreeSemigroup.lift_of]
        refine natLE_trans (w1_le_cube hsq (v x)) ?_
        rw [← lift_normalHigh_singleton hcomm hsw v x]
        exact natLE_finsetSum hD (FreeSemigroup.lift v) h3
      · exfalso
        have hg := hA1' (fun _ ↦ A1Flat.a)
        have hsum : finsetSum D hD (FreeSemigroup.lift fun _ : Fin n ↦ A1Flat.a) = A1Flat.b :=
          finsetSum_const hD fun p hp ↦ by
            rcases hcases p hp with rfl | rfl | rfl
            · exact (h1 hp).elim
            · simp [A1Flat.a_mul_a]
            · exact (h3 hp).elim
        rw [hqx, FreeSemigroup.lift_of, hsum, natLE_iff] at hg; exact absurd hg (by decide)
  · change q' = FreeSemigroup.of x * FreeSemigroup.of x at hqx
    have hcases : ∀ p ∈ D, p = FreeSemigroup.of x ∨
        p = FreeSemigroup.of x * FreeSemigroup.of x ∨
        p = normalHigh {x} (Finset.singleton_nonempty x) := fun p hp ↦
      normalWord_vars_subset_singleton (hD_norm p hp) (by simpa [hqx] using hD_sub p hp)
    by_cases h2 : FreeSemigroup.of x * FreeSemigroup.of x ∈ D
    · rw [hqx]; exact natLE_finsetSum hD (FreeSemigroup.lift v) h2
    · by_cases h3 : normalHigh {x} (Finset.singleton_nonempty x) ∈ D
      · rw [hqx, map_mul, FreeSemigroup.lift_of]
        refine natLE_trans (w1_sq_le_cube hsq (v x)) ?_
        rw [← lift_normalHigh_singleton hcomm hsw v x]
        exact natLE_finsetSum hD (FreeSemigroup.lift v) h3
      · exfalso
        have hg := hA1' (fun _ ↦ A1Flat.a)
        have hsum : finsetSum D hD (FreeSemigroup.lift fun _ : Fin n ↦ A1Flat.a) = A1Flat.a :=
          finsetSum_const hD fun p hp ↦ by
            rcases hcases p hp with rfl | rfl | rfl
            · simp
            · exact (h2 hp).elim
            · exact (h3 hp).elim
        rw [hqx, map_mul, FreeSemigroup.lift_of, A1Flat.a_mul_a, hsum, natLE_iff] at hg
        exact absurd hg (by decide)
  · change q' = FreeSemigroup.of x * FreeSemigroup.of y at hqx
    by_cases hxyD : FreeSemigroup.of x * FreeSemigroup.of y ∈ D
    · rw [hqx]; exact natLE_finsetSum hD (FreeSemigroup.lift v) hxyD
    · by_cases hsq_both : FreeSemigroup.of x * FreeSemigroup.of x ∈ D ∧
          FreeSemigroup.of y * FreeSemigroup.of y ∈ D
      · rw [hqx, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
        have hle12 : natLE (v x * v x + v y * v y) (finsetSum D hD (FreeSemigroup.lift v)) :=
          add_natLE_iff.mpr ⟨by simpa using natLE_finsetSum hD (FreeSemigroup.lift v) hsq_both.1,
            by simpa using natLE_finsetSum hD (FreeSemigroup.lift v) hsq_both.2⟩
        exact natLE_trans (by rw [natLE_iff, add_comm]; exact (hquad (v x) (v y)).symm) hle12
      · by_cases hcond : (∃ p ∈ D, 3 ≤ p.length) ∨
            ∃ z, FreeSemigroup.of z ∈ D ∧ ∃ p ∈ D, p.length = 2 ∧ z ∈ p.vars
        · exact w1_absorb_of_high_or_overlap hT v hD hD_norm hD_sub hcond
        · exfalso; push Not at hsq_both hcond
          have hsub_xy : ∀ p ∈ D, p.vars ⊆ {x, y} := fun p hp ↦
            (hqx ▸ vars_of_mul_of x y) ▸ hD_sub p hp
          have hxy_not : ∀ p ∈ D, ¬ (p.length = 2 ∧ p.vars = {x, y}) := by
            intro p hp ⟨hp2, hvp⟩
            rcases normalWord_cases (hD_norm p hp) with
              ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨h3, _⟩
            · simp [FreeSemigroup.length_of] at hp2
            · have hv : (FreeSemigroup.of a * FreeSemigroup.of a).vars.card = 1 := by simp
              rw [hvp, Finset.card_pair hxy.ne] at hv; omega
            · have hax : a ∈ ({x, y} : Finset (Fin n)) := hvp ▸ by simp
              have hbx : b ∈ ({x, y} : Finset (Fin n)) := hvp ▸ by simp
              rcases Finset.mem_insert.mp hax with rfl | ha' <;>
                rcases Finset.mem_insert.mp hbx with rfl | hb'
              · exact hab.ne rfl
              · rw [Finset.mem_singleton] at hb'; subst hb'; exact hxyD hp
              · rw [Finset.mem_singleton] at ha'; subst ha'; exact absurd hab hxy.asymm
              · rw [Finset.mem_singleton] at ha' hb'; subst ha' hb'; exact hab.ne rfl
            · exact absurd h3 (Nat.not_le_of_lt (hcond.1 p hp))
          by_cases hxx : FreeSemigroup.of x * FreeSemigroup.of x ∈ D
          · exact a1Flat_refute_single_sq hD hD_norm hxy.ne hsub_xy
              (fun g ↦ by have hg := hA1' g; rwa [hqx] at hg) hxy_not
              hxx (hsq_both hxx) (fun p hp ↦ Nat.not_le_of_lt (hcond.1 p hp)) hcond.2
          · by_cases hyy : FreeSemigroup.of y * FreeSemigroup.of y ∈ D
            · exact a1Flat_refute_single_sq hD hD_norm hxy.ne.symm
                (fun p hp ↦ (Finset.pair_comm x y) ▸ hsub_xy p hp)
                (fun g ↦ by
                  have hg := hA1' g
                  rw [hqx, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of] at hg
                  have hcm : g y * g x = g x * g y :=
                    (by decide : ∀ s t : A1Flat, s * t = t * s) (g y) (g x)
                  rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, hcm]
                  exact hg)
                (fun p hp ↦ (Finset.pair_comm x y) ▸ hxy_not p hp) hyy hxx
                (fun p hp ↦ Nat.not_le_of_lt (hcond.1 p hp)) hcond.2
            · let g : Fin n → A1Flat := fun _ ↦ A1Flat.a
              have hg := hA1' g
              have hsum : finsetSum D hD (FreeSemigroup.lift g) = A1Flat.a :=
                finsetSum_const hD fun p hp ↦ by
                  rcases normalWord_cases (hD_norm p hp) with
                    ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨h3, _⟩
                  · rfl
                  · have ha : a ∈ ({x, y} : Finset (Fin n)) := hsub_xy _ hp (by simp)
                    rcases Finset.mem_insert.mp ha with rfl | ha'
                    · exact (hxx hp).elim
                    · rw [Finset.mem_singleton] at ha'; subst ha'; exact (hyy hp).elim
                  · exfalso
                    refine hxy_not _ hp ⟨by simp [FreeSemigroup.length],
                      Finset.eq_of_subset_of_card_le (hsub_xy _ hp) ?_⟩
                    rw [vars_of_mul_of a b, Finset.card_pair hab.ne]
                    exact (Finset.card_pair hxy.ne).le
                  · exact absurd h3 (Nat.not_le_of_lt (hcond.1 p hp))
              have hgq : FreeSemigroup.lift g q' = A1Flat.b := by
                rw [hqx, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, A1Flat.a_mul_a]
              have hcontra : natLE A1Flat.b A1Flat.a := hgq ▸ hsum ▸ hg
              rw [natLE_iff] at hcontra; exact absurd hcontra (by decide)
  · change 3 ≤ q'.length at hq3
    by_cases hcond : (∃ p ∈ D, 3 ≤ p.length) ∨
        ∃ z, FreeSemigroup.of z ∈ D ∧ ∃ p ∈ D, p.length = 2 ∧ z ∈ p.vars
    · exact w1_absorb_of_high_or_overlap hT v hD hD_norm hD_sub hcond
    · exfalso; push Not at hcond
      let g : Fin n → A1Flat := fun z ↦ if FreeSemigroup.of z ∈ D then A1Flat.b else A1Flat.a
      have hg := hA1' g
      have hsum : finsetSum D hD (FreeSemigroup.lift g) = A1Flat.b :=
        finsetSum_const hD fun p hp ↦ by
          rcases normalWord_cases (hD_norm p hp) with
            ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, _, rfl⟩ | ⟨h3, _⟩
          · simp [g, hp]
          · have ha : FreeSemigroup.of a ∉ D := fun haD ↦
              hcond.2 a haD (FreeSemigroup.of a * FreeSemigroup.of a) hp
                (by simp [FreeSemigroup.length]) (by simp)
            simp [g, ha, A1Flat.a_mul_a]
          · have h2 : (FreeSemigroup.of a * FreeSemigroup.of b).length = 2 := by
              simp [FreeSemigroup.length]
            have ha : FreeSemigroup.of a ∉ D := fun haD ↦ hcond.2 a haD _ hp h2 (by simp)
            have hb : FreeSemigroup.of b ∉ D := fun hbD ↦ hcond.2 b hbD _ hp h2 (by simp)
            simp [g, ha, hb, A1Flat.a_mul_a]
          · exact absurd h3 (Nat.not_le_of_lt (hcond.1 p hp))
      rw [a1Flat_lift_of_three_le g hq3, hsum, natLE_iff] at hg
      exact absurd hg (by decide)

/-- **Proposition `lem:six-valid`**: `aiAxioms ∪ w1RelAxioms` is a finite equational basis
for `Â_1 = HatMirrorWordSemiring 1` (and hence for `W_1 = varietyW 1`). -/
theorem isBasisFor_w1Basis :
    IsBasisFor w1Basis (finEqTheory addIdempSemiring (HatMirrorWordSemiring 1)) := by
  classical
  rw [w1Basis_def]
  refine isBasisFor_aiAxioms_union_of_aiModels satisfies_w1RelAxioms_hatMirrorWord_one
    fun e he T _ hT ↦ ?_
  rw [AddIdempSemiring.satisfiesEquation_iff_forall_wordSupport_absorb]
  have he' := (AddIdempSemiring.satisfiesEquation_iff_forall_wordSupport_absorb e.2.1 e.2.2).mp
    (mem_finEqTheory_iff.mp he)
  exact ⟨fun q hq ↦ w1_basis_complete_absorb hT q e.2.2 (he'.1 q hq),
    fun q hq ↦ w1_basis_complete_absorb hT q e.2.1 (he'.2 q hq)⟩

theorem varietyW_one_eq_modelsFinEquations :
    varietyW 1 = modelsFinEquations.{0, 0, 0} w1Basis := by
  have hb := isBasisFor_w1Basis
  rw [finEqTheory_eq_finEquationalTheory_singleton (HatMirrorWordSemiring 1),
    isBasisFor_finEquationalTheory_iff_eq_classHSP.{0, 0, 0}] at hb
  rw [varietyW_eq 1, AddIdempSemiring.variety_def]
  exact hb.symm

theorem isFinitelyBased_hatMirrorWord_one :
    IsFinitelyBased addIdempSemiring (HatMirrorWordSemiring 1) :=
  isBasisFor_w1Basis.isFinitelyBasedTheory finite_w1Basis

theorem isFinitelyBasedClass_varietyW_one : IsFinitelyBasedClass (varietyW 1) := by
  rw [varietyW_one_eq_modelsFinEquations]
  exact isFinitelyBasedClass_modelsFinEquations_of_finite finite_w1Basis

end Completeness

end W1SixBasis

end Papers.arxiv_2610_23478
