module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youlong Ding, "Linear-Time Verification of
   Rings and Fields", arXiv:2608.07272, https://arxiv.org/abs/2608.07272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Algebraic Table Definitions, Mixed-Radix Tuple Groups, and Encodings

This module formalizes Section 3 (`sec:prelim`, `main.tex:319-384`) of Youlong Ding,
*"Linear-Time Verification of Rings and Fields"* (`arXiv:2608.07272`): finite abelian group,
ring, and field Cayley-table predicates, exact equivalences with Mathlib's `AddCommGroup`,
`NonUnitalRing`, and `Field`, mixed-radix tuple groups `𝒟(d₁, …, dₖ)`, Word-RAM input
encodings, and non-degenerate concrete witnesses.

## Main definitions

* `Papers.arxiv_2608_07272.IsAbelianGroupTable` (Definition 3.1, `main.tex:330-335`):
  Cayley-table predicate for a finite abelian group on `Fin n`.
* `Papers.arxiv_2608_07272.IsBiadditive`: left and right distributivity of `M` over `A`.
* `Papers.arxiv_2608_07272.IsRingTable` (Definition 3.2, `main.tex:338-341`):
  Cayley-table predicate for a (non-unital) finite ring on `Fin n`.
* `Papers.arxiv_2608_07272.IsFieldTable` (Definition 3.3, `main.tex:343-348`):
  Cayley-table predicate for a finite field on `Fin n`.
* `Papers.arxiv_2608_07272.TupleGroup`, `Papers.arxiv_2608_07272.stride`,
  `Papers.arxiv_2608_07272.prefixProd`, `Papers.arxiv_2608_07272.mixedRadixRank`,
  `Papers.arxiv_2608_07272.mixedRadixTuple`, `Papers.arxiv_2608_07272.mixedRadixEquiv`:
  mixed-radix tuple groups `𝒟(d₁, …, dₖ) = ℤ_{d₁} × ⋯ × ℤ_{dₖ}` and rank/tuple bijections.
* `Papers.arxiv_2608_07272.AbelianTableInstance`, `Papers.arxiv_2608_07272.RingTableInstance`:
  packaged Word-RAM decision instances and encodings.

## Main results

* `Papers.arxiv_2608_07272.isAbelianGroupTable_iff_nonempty_addCommGroup`,
  `Papers.arxiv_2608_07272.isRingTable_iff_nonempty_nonUnitalRing`,
  `Papers.arxiv_2608_07272.isFieldTable_iff_nonempty_field`: exact correspondence between table
  predicates and Mathlib's `AddCommGroup`, `NonUnitalRing`, and `Field` structures on `Fin n`.
* `Papers.arxiv_2608_07272.length_le_log_of_two_le`: `k ≤ Nat.log 2 n` whenever `2 ≤ d i` and
  `∏ i, d i = n`.
* `Papers.arxiv_2608_07272.witness_zmod6_ring_not_field`,
  `Papers.arxiv_2608_07272.witness_zmod5_field`: non-degenerate concrete witnesses.
-/

public section

namespace Papers.arxiv_2608_07272

/-! ### Section 3: Algebraic table definitions (Definitions 3.1–3.3) -/

/-- **Definition 3.1 (`main.tex:330-335`)**: `([n], A)` is an *abelian group* if `+ := A` is
associative and commutative, there exists an additive identity `z ∈ Fin n` satisfying
`A x z = x` and `A z x = x` for all `x`, and every `x` has an inverse `y` with
`A x y = z` and `A y x = z`. -/
def IsAbelianGroupTable {n : ℕ} (A : Fin n → Fin n → Fin n) : Prop :=
  (∀ x y z, A (A x y) z = A x (A y z)) ∧
  (∀ x y, A x y = A y x) ∧
  ∃ z : Fin n, (∀ x, A x z = x ∧ A z x = x) ∧
    ∀ x, ∃ y, A x y = z ∧ A y x = z

/-- Left and right distributivity (biadditivity) of binary operation `M` over `A`. -/
def IsBiadditive {α : Type*} (A M : α → α → α) : Prop :=
  (∀ x y z, M x (A y z) = A (M x y) (M x z)) ∧
  (∀ x y z, M (A y z) x = A (M y x) (M z x))

/-- Left distributivity projection of `IsBiadditive`. -/
theorem IsBiadditive.left_distrib {α : Type*} {A M : α → α → α} (h : IsBiadditive A M)
    (x y z : α) : M x (A y z) = A (M x y) (M x z) :=
  h.1 x y z

/-- Right distributivity projection of `IsBiadditive`. -/
theorem IsBiadditive.right_distrib {α : Type*} {A M : α → α → α} (h : IsBiadditive A M)
    (x y z : α) : M (A y z) x = A (M y x) (M z x) :=
  h.2 x y z

/-- Characterization of `IsBiadditive`. -/
theorem isBiadditive_iff {α : Type*} (A M : α → α → α) :
    IsBiadditive A M ↔
      (∀ x y z, M x (A y z) = A (M x y) (M x z)) ∧
      (∀ x y z, M (A y z) x = A (M y x) (M z x)) :=
  Iff.rfl

/-- **Definition 3.2 (`main.tex:338-341`)**: `([n], A, M)` is a *(non-unital) ring* if `([n], A)`
is an abelian group, `M` is associative, and `M` satisfies both distributive laws over `A`. -/
def IsRingTable {n : ℕ} (A M : Fin n → Fin n → Fin n) : Prop :=
  IsAbelianGroupTable A ∧
  (∀ x y z, M (M x y) z = M x (M y z)) ∧
  IsBiadditive A M

/-- **Definition 3.3 (`main.tex:343-348`)**: `([n], A, M)` is a *field* if it is a ring, `M` is
commutative, there exists a multiplicative identity `u ≠ z` (where `z` is the additive identity)
with `M u x = M x u = x` for all `x`, and every `x ≠ z` has a multiplicative inverse `y` with
`M x y = M y x = u`. -/
def IsFieldTable {n : ℕ} (A M : Fin n → Fin n → Fin n) : Prop :=
  IsRingTable A M ∧
  (∀ x y, M x y = M y x) ∧
  ∃ z u : Fin n,
    (∀ x, A x z = x ∧ A z x = x) ∧
    u ≠ z ∧
    (∀ x, M u x = x ∧ M x u = x) ∧
    ∀ x, x ≠ z → ∃ y, M x y = u ∧ M y x = u

/-- Every abelian group table has a nonempty carrier (`0 < n`). -/
theorem IsAbelianGroupTable.pos {n : ℕ} {A : Fin n → Fin n → Fin n}
    (hA : IsAbelianGroupTable A) : 0 < n := by
  obtain ⟨_, _, z, _⟩ := hA
  exact Nat.zero_lt_of_lt z.isLt

/-- In an abelian group table, the additive identity is the unique idempotent `A z z = z`. -/
theorem IsAbelianGroupTable.idempotent_iff_zero {n : ℕ} {A : Fin n → Fin n → Fin n}
    (hA : IsAbelianGroupTable A) {z : Fin n} (hz : ∀ x, A x z = x ∧ A z x = x) (x : Fin n) :
    A x x = x ↔ x = z := by
  obtain ⟨hassoc, _, z', hz', hinv⟩ := hA
  have hzz' : z' = z := by
    calc z' = A z z' := (hz z').2.symm
      _ = z := (hz' z).1
  subst z'
  constructor
  · intro hx
    obtain ⟨y, hxy, _⟩ := hinv x
    calc x = A x z := (hz x).1.symm
      _ = A x (A x y) := by rw [hxy]
      _ = A (A x x) y := (hassoc x x y).symm
      _ = A x y := by rw [hx]
      _ = z := hxy
  · intro hx
    rw [hx]
    exact (hz z).1

/-- Private diamond-free wrapper around `Fin n` used to build Mathlib algebraic instances without
colliding with `Fin.instAdd` / `Fin.instMul`. -/
private structure TableCarrier (n : ℕ) where
  val : Fin n

/-- Exact equivalence between `IsAbelianGroupTable A` and the existence of a Mathlib
`AddCommGroup (Fin n)` structure whose addition equals `A`. -/
theorem isAbelianGroupTable_iff_nonempty_addCommGroup {n : ℕ} (A : Fin n → Fin n → Fin n) :
    IsAbelianGroupTable A ↔ ∃ G : AddCommGroup (Fin n), ∀ x y, G.add x y = A x y := by
  classical
  constructor
  · rintro ⟨hassoc, hcomm, z, hz, hinv⟩
    let negFn : Fin n → Fin n := fun x => Classical.choose (hinv x)
    have hneg : ∀ x, A x (negFn x) = z ∧ A (negFn x) x = z :=
      fun x => Classical.choose_spec (hinv x)
    let _ : Zero (TableCarrier n) := ⟨⟨z⟩⟩
    let _ : Add (TableCarrier n) := ⟨fun x y => ⟨A x.val y.val⟩⟩
    let _ : Neg (TableCarrier n) := ⟨fun x => ⟨negFn x.val⟩⟩
    let G0 : AddCommGroup (TableCarrier n) :=
      { add := fun x y => ⟨A x.val y.val⟩
        zero := ⟨z⟩
        neg := fun x => ⟨negFn x.val⟩
        sub := fun x y => ⟨A x.val (negFn y.val)⟩
        sub_eq_add_neg := fun _ _ => rfl
        add_assoc := fun x y w => congrArg TableCarrier.mk (hassoc x.val y.val w.val)
        zero_add := fun x => congrArg TableCarrier.mk (hz x.val).2
        add_zero := fun x => congrArg TableCarrier.mk (hz x.val).1
        add_comm := fun x y => congrArg TableCarrier.mk (hcomm x.val y.val)
        neg_add_cancel := fun x => congrArg TableCarrier.mk (hneg x.val).2
        nsmul := nsmulRec
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun _ _ => rfl
        zsmul := zsmulRec
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun _ _ => rfl
        zsmul_neg' := fun _ _ => rfl }
    let e : Fin n ≃ TableCarrier n :=
      ⟨TableCarrier.mk, TableCarrier.val, fun _ => rfl, fun _ => rfl⟩
    let G : AddCommGroup (Fin n) :=
      { add := A
        zero := z
        neg := negFn
        sub := fun x y => A x (negFn y)
        sub_eq_add_neg := fun _ _ => rfl
        add_assoc := hassoc
        zero_add := fun x => (hz x).2
        add_zero := fun x => (hz x).1
        add_comm := hcomm
        neg_add_cancel := fun x => (hneg x).2
        nsmul := fun k x => (G0.nsmul k (e x)).val
        nsmul_zero := fun x => congrArg TableCarrier.val (G0.nsmul_zero (e x))
        nsmul_succ := fun k x => congrArg TableCarrier.val (G0.nsmul_succ k (e x))
        zsmul := fun k x => (G0.zsmul k (e x)).val
        zsmul_zero' := fun x => congrArg TableCarrier.val (G0.zsmul_zero' (e x))
        zsmul_succ' := fun k x => congrArg TableCarrier.val (G0.zsmul_succ' k (e x))
        zsmul_neg' := fun k x => congrArg TableCarrier.val (G0.zsmul_neg' k (e x)) }
    exact ⟨G, fun _ _ => rfl⟩
  · rintro ⟨G, hG⟩
    refine ⟨?_, ?_, G.zero, ?_, ?_⟩
    · intro x y z; simp only [← hG]; exact G.add_assoc x y z
    · intro x y; simp only [← hG]; exact G.add_comm x y
    · intro x; simp only [← hG]; exact ⟨G.add_zero x, G.zero_add x⟩
    · intro x
      refine ⟨G.neg x, ?_⟩
      simp only [← hG]
      exact ⟨(G.add_comm x (G.neg x)).trans (G.neg_add_cancel x), G.neg_add_cancel x⟩

/-- Exact equivalence between `IsRingTable A M` and the existence of a Mathlib
`NonUnitalRing (Fin n)` structure whose addition and multiplication equal `A` and `M`. -/
theorem isRingTable_iff_nonempty_nonUnitalRing {n : ℕ} (A M : Fin n → Fin n → Fin n) :
    IsRingTable A M ↔
      ∃ R : NonUnitalRing (Fin n),
        (∀ x y, R.add x y = A x y) ∧ (∀ x y, R.mul x y = M x y) := by
  classical
  constructor
  · rintro ⟨hA, hmulAssoc, hld, hrd⟩
    obtain ⟨G, hG⟩ := (isAbelianGroupTable_iff_nonempty_addCommGroup A).mp hA
    have hz : ∀ y, A y G.zero = y ∧ A G.zero y = y := fun y => by
      simp only [← hG]; exact ⟨G.add_zero y, G.zero_add y⟩
    have hzeroMul : ∀ x, M G.zero x = G.zero := fun x => by
      have h1 : A (M G.zero x) (M G.zero x) = M G.zero x := by
        calc A (M G.zero x) (M G.zero x) = M (A G.zero G.zero) x := (hrd x G.zero G.zero).symm
          _ = M G.zero x := by rw [(hz G.zero).1]
      exact (hA.idempotent_iff_zero hz _).mp h1
    have hmulZero : ∀ x, M x G.zero = G.zero := fun x => by
      have h1 : A (M x G.zero) (M x G.zero) = M x G.zero := by
        calc A (M x G.zero) (M x G.zero) = M x (A G.zero G.zero) := (hld x G.zero G.zero).symm
          _ = M x G.zero := by rw [(hz G.zero).1]
      exact (hA.idempotent_iff_zero hz _).mp h1
    let R : NonUnitalRing (Fin n) :=
      { G with
        mul := M
        mul_assoc := hmulAssoc
        left_distrib := fun x y z => by
          change M x (G.add y z) = G.add (M x y) (M x z)
          simp only [hG]
          exact hld x y z
        right_distrib := fun x y z => by
          change M (G.add x y) z = G.add (M x z) (M y z)
          simp only [hG]
          exact hrd z x y
        zero_mul := hzeroMul
        mul_zero := hmulZero }
    exact ⟨R, hG, fun _ _ => rfl⟩
  · rintro ⟨R, hA, hM⟩
    refine ⟨(isAbelianGroupTable_iff_nonempty_addCommGroup A).mpr ⟨R.toAddCommGroup, hA⟩, ?_, ?_⟩
    · intro x y z; simp only [← hM]; exact R.mul_assoc x y z
    · constructor
      · intro x y z; simp only [← hA, ← hM]; exact R.left_distrib x y z
      · intro x y z; simp only [← hA, ← hM]; exact R.right_distrib y z x

/-- Exact equivalence between `IsFieldTable A M` and the existence of a Mathlib
`Field (Fin n)` structure whose addition and multiplication equal `A` and `M`. -/
theorem isFieldTable_iff_nonempty_field {n : ℕ} (A M : Fin n → Fin n → Fin n) :
    IsFieldTable A M ↔
      ∃ F : Field (Fin n),
        (∀ x y, F.add x y = A x y) ∧ (∀ x y, F.mul x y = M x y) := by
  classical
  constructor
  · rintro ⟨hRing, hmulComm, z, u, hz, huz, hu, hinv⟩
    obtain ⟨R, hA, hM⟩ := (isRingTable_iff_nonempty_nonUnitalRing A M).mp hRing
    have hzR : z = R.zero := by
      calc z = A z R.zero := by rw [← hA]; exact (R.add_zero z).symm
        _ = R.zero := (hz R.zero).2
    subst hzR
    let invFn : Fin n → Fin n := fun x =>
      if hx : x = R.zero then R.zero else Classical.choose (hinv x hx)
    have hinv_spec : ∀ x, x ≠ R.zero → M x (invFn x) = u ∧ M (invFn x) x = u := by
      intro x hx
      have heq : invFn x = Classical.choose (hinv x hx) := by
        dsimp only [invFn]
        split_ifs with h
        · exact absurd h hx
        · rfl
      rw [heq]
      exact Classical.choose_spec (hinv x hx)
    let e : Fin n ≃ TableCarrier n :=
      ⟨TableCarrier.mk, TableCarrier.val, fun _ => rfl, fun _ => rfl⟩
    let G0 : AddCommGroup (TableCarrier n) :=
      { add := fun x y => ⟨A x.val y.val⟩
        zero := ⟨R.zero⟩
        neg := fun x => ⟨R.neg x.val⟩
        sub := fun x y => ⟨R.sub x.val y.val⟩
        sub_eq_add_neg := fun x y => congrArg TableCarrier.mk
          (by change R.sub x.val y.val = A x.val (R.neg y.val)
              rw [← hA]; exact R.sub_eq_add_neg x.val y.val)
        add_assoc := fun x y w => congrArg TableCarrier.mk
          (by change A (A x.val y.val) w.val = A x.val (A y.val w.val)
              simp only [← hA]; exact R.add_assoc x.val y.val w.val)
        zero_add := fun x => congrArg TableCarrier.mk
          (by change A R.zero x.val = x.val; rw [← hA]; exact R.zero_add x.val)
        add_zero := fun x => congrArg TableCarrier.mk
          (by change A x.val R.zero = x.val; rw [← hA]; exact R.add_zero x.val)
        add_comm := fun x y => congrArg TableCarrier.mk
          (by simp only [← hA]; exact R.add_comm x.val y.val)
        neg_add_cancel := fun x => congrArg TableCarrier.mk
          (by change A (R.neg x.val) x.val = R.zero; rw [← hA]; exact R.neg_add_cancel x.val)
        nsmul := fun k x => ⟨R.nsmul k x.val⟩
        nsmul_zero := fun x => congrArg TableCarrier.mk (R.nsmul_zero x.val)
        nsmul_succ := fun k x => congrArg TableCarrier.mk
          (by change R.nsmul (k + 1) x.val = A (R.nsmul k x.val) x.val
              rw [← hA]; exact R.nsmul_succ k x.val)
        zsmul := fun k x => ⟨R.zsmul k x.val⟩
        zsmul_zero' := fun x => congrArg TableCarrier.mk (R.zsmul_zero' x.val)
        zsmul_succ' := fun k x => congrArg TableCarrier.mk
          (by change R.zsmul (Int.ofNat (k + 1)) x.val = A (R.zsmul (Int.ofNat k) x.val) x.val
              rw [← hA]; exact R.zsmul_succ' k x.val)
        zsmul_neg' := fun k x => congrArg TableCarrier.mk (R.zsmul_neg' k x.val) }
    let _ : AddCommGroup (TableCarrier n) := G0
    let _ : One (TableCarrier n) := ⟨⟨u⟩⟩
    let _ : Mul (TableCarrier n) := ⟨fun x y => ⟨M x.val y.val⟩⟩
    let _ : Inv (TableCarrier n) := ⟨fun x => ⟨invFn x.val⟩⟩
    let CR0 : CommRing (TableCarrier n) :=
      { G0 with
        mul := fun x y => ⟨M x.val y.val⟩
        one := ⟨u⟩
        mul_assoc := fun x y w => congrArg TableCarrier.mk
          (by change M (M x.val y.val) w.val = M x.val (M y.val w.val)
              simp only [← hM]; exact R.mul_assoc x.val y.val w.val)
        one_mul := fun x => congrArg TableCarrier.mk (hu x.val).1
        mul_one := fun x => congrArg TableCarrier.mk (hu x.val).2
        mul_comm := fun x y => congrArg TableCarrier.mk (hmulComm x.val y.val)
        left_distrib := fun x y w => congrArg TableCarrier.mk
          (by change M x.val (A y.val w.val) = A (M x.val y.val) (M x.val w.val)
              simp only [← hA, ← hM]; exact R.left_distrib x.val y.val w.val)
        right_distrib := fun x y w => congrArg TableCarrier.mk
          (by change M (A x.val y.val) w.val = A (M x.val w.val) (M y.val w.val)
              simp only [← hA, ← hM]; exact R.right_distrib x.val y.val w.val)
        zero_mul := fun x => congrArg TableCarrier.mk
          (by change M R.zero x.val = R.zero; rw [← hM]; exact R.zero_mul x.val)
        mul_zero := fun x => congrArg TableCarrier.mk
          (by change M x.val R.zero = R.zero; rw [← hM]; exact R.mul_zero x.val)
        npow := npowRec
        npow_zero := fun _ => rfl
        npow_succ := fun _ _ => rfl }
    let F0 : Field (TableCarrier n) :=
      { CR0 with
        inv := fun x => ⟨invFn x.val⟩
        div := fun x y => ⟨M x.val (invFn y.val)⟩
        div_eq_mul_inv := fun _ _ => rfl
        exists_pair_ne := ⟨⟨u⟩, ⟨R.zero⟩, fun h => huz (congrArg TableCarrier.val h)⟩
        mul_inv_cancel := fun x hx =>
          congrArg TableCarrier.mk (hinv_spec x.val (fun h => hx (congrArg TableCarrier.mk h))).1
        inv_zero := congrArg TableCarrier.mk (by change invFn R.zero = R.zero; simp [invFn])
        zpow := zpowRec
        zpow_zero' := fun _ => rfl
        zpow_succ' := fun _ _ => rfl
        zpow_neg' := fun _ _ => rfl
        nnqsmul := _
        nnqsmul_def := fun _ _ => rfl
        qsmul := _
        qsmul_def := fun _ _ => rfl }
    let F : Field (Fin n) :=
      { add := A
        zero := R.zero
        neg := R.neg
        sub := R.sub
        sub_eq_add_neg := fun x y => congrArg TableCarrier.val (F0.sub_eq_add_neg (e x) (e y))
        add_assoc := fun x y w => congrArg TableCarrier.val (F0.add_assoc (e x) (e y) (e w))
        zero_add := fun x => congrArg TableCarrier.val (F0.zero_add (e x))
        add_zero := fun x => congrArg TableCarrier.val (F0.add_zero (e x))
        add_comm := fun x y => congrArg TableCarrier.val (F0.add_comm (e x) (e y))
        neg_add_cancel := fun x => congrArg TableCarrier.val (F0.neg_add_cancel (e x))
        nsmul := R.nsmul
        nsmul_zero := R.nsmul_zero
        nsmul_succ := fun k x => congrArg TableCarrier.val (F0.nsmul_succ k (e x))
        zsmul := R.zsmul
        zsmul_zero' := R.zsmul_zero'
        zsmul_succ' := fun k x => congrArg TableCarrier.val (F0.zsmul_succ' k (e x))
        zsmul_neg' := R.zsmul_neg'
        mul := M
        one := u
        mul_assoc := fun x y w => congrArg TableCarrier.val (F0.mul_assoc (e x) (e y) (e w))
        one_mul := fun x => (hu x).1
        mul_one := fun x => (hu x).2
        mul_comm := hmulComm
        left_distrib := fun x y w => congrArg TableCarrier.val (F0.left_distrib (e x) (e y) (e w))
        right_distrib := fun x y w => congrArg TableCarrier.val (F0.right_distrib (e x) (e y) (e w))
        zero_mul := fun x => congrArg TableCarrier.val (F0.zero_mul (e x))
        mul_zero := fun x => congrArg TableCarrier.val (F0.mul_zero (e x))
        inv := invFn
        div := fun x y => M x (invFn y)
        div_eq_mul_inv := fun _ _ => rfl
        exists_pair_ne := ⟨u, R.zero, huz⟩
        mul_inv_cancel := fun x hx => (hinv_spec x hx).1
        inv_zero := by change invFn R.zero = R.zero; simp [invFn]
        natCast := fun k => (F0.natCast k).val
        natCast_zero := congrArg TableCarrier.val F0.natCast_zero
        natCast_succ := fun k => congrArg TableCarrier.val (F0.natCast_succ k)
        intCast := fun k => (F0.intCast k).val
        intCast_ofNat := fun k => congrArg TableCarrier.val (F0.intCast_ofNat k)
        intCast_negSucc := fun k => congrArg TableCarrier.val (F0.intCast_negSucc k)
        npow := fun k x => (F0.npow k (e x)).val
        npow_zero := fun x => congrArg TableCarrier.val (F0.npow_zero (e x))
        npow_succ := fun k x => congrArg TableCarrier.val (F0.npow_succ k (e x))
        zpow := fun k x => (F0.zpow k (e x)).val
        zpow_zero' := fun x => congrArg TableCarrier.val (F0.zpow_zero' (e x))
        zpow_succ' := fun k x => congrArg TableCarrier.val (F0.zpow_succ' k (e x))
        zpow_neg' := fun k x => congrArg TableCarrier.val (F0.zpow_neg' k (e x))
        nnqsmul := fun q x => (F0.nnqsmul q (e x)).val
        nnqsmul_def := fun q x => congrArg TableCarrier.val (F0.nnqsmul_def q (e x))
        qsmul := fun q x => (F0.qsmul q (e x)).val
        qsmul_def := fun q x => congrArg TableCarrier.val (F0.qsmul_def q (e x)) }
    exact ⟨F, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro ⟨F, hA, hM⟩
    have h10 : F.one ≠ F.zero := by
      intro h
      obtain ⟨a, b, hab⟩ := F.exists_pair_ne
      apply hab
      calc a = F.mul F.one a := (F.one_mul a).symm
        _ = F.mul F.zero a := by rw [h]
        _ = F.zero := F.zero_mul a
        _ = F.mul F.zero b := (F.zero_mul b).symm
        _ = F.mul F.one b := by rw [h]
        _ = b := F.one_mul b
    refine ⟨(isRingTable_iff_nonempty_nonUnitalRing A M).mpr ⟨F.toNonUnitalRing, hA, hM⟩, ?_,
      F.zero, F.one, ?_, h10, ?_, ?_⟩
    · intro x y; simp only [← hM]; exact F.mul_comm x y
    · intro x; simp only [← hA]; exact ⟨F.add_zero x, F.zero_add x⟩
    · intro x; simp only [← hM]; exact ⟨F.one_mul x, F.mul_one x⟩
    · intro x hx
      refine ⟨F.inv x, ?_⟩
      simp only [← hM]
      exact ⟨F.mul_inv_cancel x hx, (F.mul_comm (F.inv x) x).trans (F.mul_inv_cancel x hx)⟩

/-- Every finite field has at least two elements. -/
theorem IsFieldTable.two_le {n : ℕ} {A M : Fin n → Fin n → Fin n}
    (hF : IsFieldTable A M) : 2 ≤ n := by
  obtain ⟨_, _, z, u, _, huz, _, _⟩ := hF
  have hcard : 2 ≤ Fintype.card (Fin n) :=
    Fintype.one_lt_card_iff.mpr ⟨u, z, huz⟩
  simpa using hcard

/-- Characterization of `IsFieldTable` matching Algorithm 4 (`VerifyField`, `main.tex:753-786`):
once `IsRingTable A M` holds with additive identity `z`, checking a two-sided multiplicative
identity `u ≠ z`, commutativity, and right inverses for all `x ≠ z` is necessary and sufficient. -/
theorem isFieldTable_iff_ring_and_checks {n : ℕ} {A M : Fin n → Fin n → Fin n} :
    IsFieldTable A M ↔
      IsRingTable A M ∧
      (∃ z u : Fin n, (∀ x, A x z = x ∧ A z x = x) ∧
        u ≠ z ∧
        (∀ x, M u x = x ∧ M x u = x) ∧
        (∀ x y, M x y = M y x) ∧
        (∀ x, x ≠ z → ∃ y, M x y = u)) := by
  constructor
  · rintro ⟨hR, hcomm, z, u, hz, huz, hu, hinv⟩
    exact ⟨hR, z, u, hz, huz, hu, hcomm, fun x hx => let ⟨y, hy, _⟩ := hinv x hx; ⟨y, hy⟩⟩
  · rintro ⟨hR, z, u, hz, huz, hu, hcomm, hrinv⟩
    refine ⟨hR, hcomm, z, u, hz, huz, hu, fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := hrinv x hx
    exact ⟨y, hy, (hcomm y x).trans hy⟩

/-! ### Section 3: Tuple groups `𝒟(d₁, …, dₖ)` and mixed-radix ranks -/

/-- The finite abelian tuple group `𝒟(d₁, …, dₖ) = ℤ_{d₁} × ⋯ × ℤ_{dₖ}` (`main.tex:374-380`). -/
abbrev TupleGroup {k : ℕ} (d : Fin k → ℕ) : Type :=
  (i : Fin k) → ZMod (d i)

/-- Mixed-radix place value (stride) `∏_{j < i} d_j` for coordinate `i`. -/
def stride {k : ℕ} (d : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∏ j ∈ Finset.univ.filter (· < i), d j

/-- Mixed-radix prefix product `∏_{j < m} d_j` for `m ≤ k`. -/
def prefixProd {k : ℕ} (d : Fin k → ℕ) (m : ℕ) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < m), d j

/-- `prefixProd d 0 = 1`. -/
@[simp] theorem prefixProd_zero {k : ℕ} (d : Fin k → ℕ) : prefixProd d 0 = 1 := by
  simp [prefixProd]

/-- `prefixProd d k = ∏ i, d i`. -/
theorem prefixProd_full {k : ℕ} (d : Fin k → ℕ) : prefixProd d k = ∏ i : Fin k, d i := by
  simp [prefixProd]

/-- Recurrence `prefixProd d (m + 1) = prefixProd d m * d ⟨m, hm⟩`. -/
theorem prefixProd_succ {k : ℕ} (d : Fin k → ℕ) {m : ℕ} (hm : m < k) :
    prefixProd d (m + 1) = prefixProd d m * d ⟨m, hm⟩ := by
  unfold prefixProd
  have hset : Finset.univ.filter (fun j : Fin k => j.1 < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin k => j.1 < m)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.prod_insert (by simp), mul_comm]

/-- `stride d i = prefixProd d i.1`. -/
theorem stride_eq_prefixProd {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    stride d i = prefixProd d i.1 := by
  unfold stride prefixProd
  congr 1

/-- Positivity of `prefixProd` when all `d i > 0`. -/
theorem prefixProd_pos {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i) (m : ℕ) :
    0 < prefixProd d m := by
  unfold prefixProd
  induction (Finset.univ.filter (fun j : Fin k => j.1 < m)) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (hd a) ih

/-- Positivity of `stride` when all `d i > 0`. -/
theorem stride_pos {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i) (i : Fin k) :
    0 < stride d i := by
  rw [stride_eq_prefixProd]
  exact prefixProd_pos hd i.1

/-- Lower bound `2 ^ m ≤ prefixProd d m` when `∀ i, 2 ≤ d i` and `m ≤ k`. -/
theorem two_pow_le_prefixProd {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i)
    {m : ℕ} (hm : m ≤ k) : 2 ^ m ≤ prefixProd d m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prefixProd_succ d hm, pow_succ]
    exact Nat.mul_le_mul (ih (Nat.le_of_succ_le hm)) (hd ⟨m, hm⟩)

/-- `2 ^ k ≤ ∏ i, d i` when every `d i ≥ 2`, giving `k ≤ Nat.log 2 n` (`main.tex:365,379`). -/
theorem length_le_log_of_two_le {k n : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 2 ≤ d i)
    (hprod : ∏ i : Fin k, d i = n) : k ≤ Nat.log 2 n := by
  have hpow : 2 ^ k ≤ n := by
    rw [← hprod, ← prefixProd_full]
    exact two_pow_le_prefixProd hd le_rfl
  have hn : n ≠ 0 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  exact (Nat.le_log_iff_pow_le (by decide) hn).mpr hpow

/-- Mixed-radix rank `∑ i, (t i).val * stride d i` of a tuple `t ∈ TupleGroup d`
(`main.tex:377-379`). -/
def mixedRadixRank {k : ℕ} (d : Fin k → ℕ) (t : TupleGroup d) : ℕ :=
  ∑ i : Fin k, (t i).val * stride d i

/-- Mixed-radix tuple corresponding to natural rank `m`. -/
def mixedRadixTuple {k : ℕ} (d : Fin k → ℕ) (m : ℕ) : TupleGroup d :=
  fun i => ((m / stride d i) % d i : ℕ)

/-- Coordinate evaluation of `mixedRadixTuple`. -/
theorem mixedRadixTuple_apply {k : ℕ} (d : Fin k → ℕ) (m : ℕ) (i : Fin k) :
    mixedRadixTuple d m i = ((m / stride d i) % d i : ℕ) := by
  rfl

/-- Partial mixed-radix sum of digits below index `r`. -/
private def partialRank {k : ℕ} (d : Fin k → ℕ) (t : TupleGroup d) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < r), (t i).val * stride d i

private theorem partialRank_zero {k : ℕ} (d : Fin k → ℕ) (t : TupleGroup d) :
    partialRank d t 0 = 0 := by
  simp [partialRank]

private theorem partialRank_full {k : ℕ} (d : Fin k → ℕ) (t : TupleGroup d) :
    partialRank d t k = mixedRadixRank d t := by
  simp [partialRank, mixedRadixRank]

private theorem partialRank_succ {k : ℕ} (d : Fin k → ℕ) (t : TupleGroup d)
    {r : ℕ} (hr : r < k) :
    partialRank d t (r + 1) = partialRank d t r + (t ⟨r, hr⟩).val * prefixProd d r := by
  unfold partialRank
  have hset : Finset.univ.filter (fun i : Fin k => i.1 < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin k => i.1 < r)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm, stride_eq_prefixProd]

private theorem partialRank_lt {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    (t : TupleGroup d) {r : ℕ} (hr : r ≤ k) : partialRank d t r < prefixProd d r := by
  have : ∀ i, NeZero (d i) := fun i => ⟨(hd i).ne'⟩
  induction r with
  | zero => simp [partialRank_zero]
  | succ r ih =>
    rw [partialRank_succ d t hr, prefixProd_succ d hr]
    have h1 := ih (Nat.le_of_succ_le hr)
    have h2 : (t ⟨r, hr⟩).val < d ⟨r, hr⟩ := ZMod.val_lt _
    have h3 : (t ⟨r, hr⟩).val + 1 ≤ d ⟨r, hr⟩ := h2
    calc partialRank d t r + (t ⟨r, hr⟩).val * prefixProd d r
        < prefixProd d r + (t ⟨r, hr⟩).val * prefixProd d r := Nat.add_lt_add_right h1 _
      _ = ((t ⟨r, hr⟩).val + 1) * prefixProd d r := by ring
      _ ≤ d ⟨r, hr⟩ * prefixProd d r := Nat.mul_le_mul_right _ h3
      _ = prefixProd d r * d ⟨r, hr⟩ := Nat.mul_comm _ _

/-- Every mixed-radix rank is strictly less than `∏ i, d i`. -/
theorem mixedRadixRank_lt {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    (t : TupleGroup d) : mixedRadixRank d t < ∏ i : Fin k, d i := by
  rw [← partialRank_full, ← prefixProd_full]
  exact partialRank_lt hd t le_rfl

private theorem partialRank_tail_dvd {k : ℕ} {d : Fin k → ℕ} (t : TupleGroup d)
    {r m : ℕ} (hrm : r ≤ m) (hm : m ≤ k) :
    prefixProd d r ∣ (partialRank d t m - partialRank d t r) := by
  induction m with
  | zero =>
    obtain rfl : r = 0 := by omega
    simp
  | succ m ih =>
    by_cases h : r = m + 1
    · subst h; simp
    · have hrm' : r ≤ m := by omega
      have hle : partialRank d t r ≤ partialRank d t m := by
        unfold partialRank
        exact Finset.sum_le_sum_of_subset
          (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
      rw [partialRank_succ d t hm, add_comm (partialRank d t m), Nat.add_sub_assoc hle, add_comm]
      refine dvd_add (ih hrm' (Nat.le_of_succ_le hm)) ?_
      have hdvd : prefixProd d r ∣ prefixProd d m := by
        unfold prefixProd
        exact Finset.prod_dvd_prod_of_subset _ _ d
          (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
      exact dvd_mul_of_dvd_right hdvd _

/-- Left inverse: `mixedRadixTuple d (mixedRadixRank d t) = t`. -/
theorem mixedRadixTuple_mixedRadixRank {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    (t : TupleGroup d) : mixedRadixTuple d (mixedRadixRank d t) = t := by
  have : ∀ i, NeZero (d i) := fun i => ⟨(hd i).ne'⟩
  funext i
  have hle1 : partialRank d t (i.1 + 1) ≤ mixedRadixRank d t := by
    rw [← partialRank_full]
    unfold partialRank
    exact Finset.sum_le_sum_of_subset
      (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
  obtain ⟨q, hq⟩ := partialRank_tail_dvd t (r := i.1 + 1) (m := k) i.isLt le_rfl
  rw [partialRank_full] at hq
  have hdecomp : mixedRadixRank d t =
      partialRank d t i.1 +
      ((t i).val + d i * q) * prefixProd d i.1 := by
    have hsub : mixedRadixRank d t = partialRank d t (i.1 + 1) + prefixProd d (i.1 + 1) * q := by
      omega
    rw [hsub, partialRank_succ d t i.isLt, prefixProd_succ d i.isLt]
    have hi_eq : (⟨i.1, i.isLt⟩ : Fin k) = i := Fin.eta i i.isLt
    rw [hi_eq]
    ring
  have hlt := partialRank_lt hd t (Nat.le_of_lt i.isLt)
  have hppos := prefixProd_pos hd i.1
  have hdiv : mixedRadixRank d t / stride d i = (t i).val + d i * q := by
    rw [stride_eq_prefixProd, hdecomp, Nat.add_mul_div_right _ _ hppos, Nat.div_eq_of_lt hlt,
      zero_add]
  have hmod : (mixedRadixRank d t / stride d i) % d i = (t i).val := by
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  simp only [mixedRadixTuple, hmod, ZMod.natCast_zmod_val]

/-- Right inverse: `mixedRadixRank d (mixedRadixTuple d m) = m` for `m < ∏ i, d i`. -/
theorem mixedRadixRank_mixedRadixTuple {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i)
    {m : ℕ} (hm : m < ∏ i : Fin k, d i) :
    mixedRadixRank d (mixedRadixTuple d m) = m := by
  have : ∀ i, NeZero (d i) := fun i => ⟨(hd i).ne'⟩
  have hpart : ∀ r ≤ k, partialRank d (mixedRadixTuple d m) r = m % prefixProd d r := by
    intro r hr
    induction r with
    | zero => simp [partialRank_zero, Nat.mod_one]
    | succ r ih =>
      rw [partialRank_succ d _ hr, ih (Nat.le_of_succ_le hr), prefixProd_succ d hr]
      have hval : (mixedRadixTuple d m ⟨r, hr⟩).val = (m / prefixProd d r) % d ⟨r, hr⟩ := by
        simp only [mixedRadixTuple, stride_eq_prefixProd]
        rw [ZMod.val_natCast, Nat.mod_mod]
      rw [hval, Nat.mod_mul, mul_comm, add_comm]
  rw [← partialRank_full, hpart k le_rfl, prefixProd_full, Nat.mod_eq_of_lt hm]

/-- Mixed-radix bijection `TupleGroup d ≃ Fin (∏ i, d i)` (`main.tex:377-379`). -/
def mixedRadixEquiv {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, 0 < d i) :
    TupleGroup d ≃ Fin (∏ i : Fin k, d i) where
  toFun t := ⟨mixedRadixRank d t, mixedRadixRank_lt hd t⟩
  invFun m := mixedRadixTuple d m.1
  left_inv t := mixedRadixTuple_mixedRadixRank hd t
  right_inv m := Fin.ext (mixedRadixRank_mixedRadixTuple hd m.2)

/-- Inverse evaluation of `mixedRadixEquiv`. -/
theorem mixedRadixEquiv_symm_apply {k : ℕ} (d : Fin k → ℕ) (hd : ∀ i, 0 < d i)
    (m : Fin (∏ i : Fin k, d i)) : (mixedRadixEquiv d hd).symm m = mixedRadixTuple d m.1 := by
  rfl

/-- Standard unit vector `e_i ∈ TupleGroup d` (`main.tex:376-377`). -/
def unitVec {k : ℕ} (d : Fin k → ℕ) (i : Fin k) : TupleGroup d :=
  Pi.single i (1 : ZMod (d i))

/-- Coordinate evaluation of `unitVec`. -/
theorem unitVec_apply {k : ℕ} (d : Fin k → ℕ) (i j : Fin k) :
    unitVec d i j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h; simp [unitVec]
  · simp [unitVec, h]

private theorem tupleGroup_sum_apply {k : ℕ} {d : Fin k → ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → TupleGroup d) (j : Fin k) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ih]

/-- Every tuple is the linear combination `∑ i, (t i).val • e_i` (`main.tex:361,488`). -/
theorem tupleGroup_eq_sum_unitVec {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (t : TupleGroup d) :
    t = ∑ i : Fin k, (t i).val • unitVec d i := by
  funext j
  rw [tupleGroup_sum_apply]
  have hsingle : ∀ i : Fin k, ((t i).val • unitVec d i) j = if i = j then t j else 0 := by
    intro i
    simp only [Pi.smul_apply, unitVec_apply]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  simp [hsingle]

/-- Adding `e_i` changes the `i`-th coordinate by `+1 (mod d i)` and leaves other coordinates
unchanged. -/
theorem add_unitVec_apply {k : ℕ} (d : Fin k → ℕ)
    (t : TupleGroup d) (i j : Fin k) :
    (t + unitVec d i) j = if j = i then t j + 1 else t j := by
  simp only [Pi.add_apply, unitVec_apply]
  split_ifs <;> simp

/-! ### Packaged Word-RAM Decision Instances & Encodings -/

/-- Row-major `n * n`-word serialization of a table `T : Fin n → Fin n → Fin n`. -/
@[expose] def encodeTable {n : ℕ} (T : Fin n → Fin n → Fin n) : List ℕ :=
  List.ofFn fun idx : Fin (n * n) =>
    (T ⟨idx.1 / n, Nat.div_lt_of_lt_mul idx.2⟩
      ⟨idx.1 % n, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.2))⟩).1

/-- Row-major `n * n`-word serialization of a raw table `T : Fin n → Fin n → ℕ`. -/
@[expose] def encodeRawTable {n : ℕ} (T : Fin n → Fin n → ℕ) : List ℕ :=
  List.ofFn fun idx : Fin (n * n) =>
    T ⟨idx.1 / n, Nat.div_lt_of_lt_mul idx.2⟩
      ⟨idx.1 % n, Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.2))⟩

@[simp] theorem length_encodeTable {n : ℕ} (T : Fin n → Fin n → Fin n) :
    (encodeTable T).length = n * n := by
  simp [encodeTable]

@[simp] theorem length_encodeRawTable {n : ℕ} (T : Fin n → Fin n → ℕ) :
    (encodeRawTable T).length = n * n := by
  simp [encodeRawTable]

theorem getElem_encodeTable {n : ℕ} (T : Fin n → Fin n → Fin n) (x y : Fin n) :
    (encodeTable T)[x.1 * n + y.1]'(by rw [length_encodeTable]; nlinarith [x.2, y.2]) =
      (T x y).1 := by
  simp only [encodeTable, List.getElem_ofFn]
  have hxy : x.1 * n + y.1 = y.1 + n * x.1 := by ring
  have hn : 0 < n := Nat.zero_lt_of_lt x.2
  have hdiv : (x.1 * n + y.1) / n = x.1 := by
    rw [hxy, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt y.2, zero_add]
  have hmod : (x.1 * n + y.1) % n = y.1 := by
    rw [hxy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
  exact congrArg Fin.val (congrArg₂ T (Fin.ext hdiv) (Fin.ext hmod))

theorem getElem_encodeRawTable {n : ℕ} (T : Fin n → Fin n → ℕ) (x y : Fin n) :
    (encodeRawTable T)[x.1 * n + y.1]'(by rw [length_encodeRawTable]; nlinarith [x.2, y.2]) =
      T x y := by
  simp only [encodeRawTable, List.getElem_ofFn]
  have hxy : x.1 * n + y.1 = y.1 + n * x.1 := by ring
  have hn : 0 < n := Nat.zero_lt_of_lt x.2
  have hdiv : (x.1 * n + y.1) / n = x.1 := by
    rw [hxy, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt y.2, zero_add]
  have hmod : (x.1 * n + y.1) % n = y.1 := by
    rw [hxy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
  exact congrArg₂ T (Fin.ext hdiv) (Fin.ext hmod)

/-- Word-RAM input word list `n :: encodeTable A` for single-table abelian group verification
(length `1 + n * n`). -/
@[expose] def encodeAbelianInput {n : ℕ} (A : Fin n → Fin n → Fin n) : List ℕ :=
  n :: encodeTable A

/-- Word-RAM input word list `n :: (encodeTable A ++ encodeTable M)` for two-table ring and field
verification (length `1 + 2 * (n * n)`). -/
@[expose] def encodeRingInput {n : ℕ} (A M : Fin n → Fin n → Fin n) : List ℕ :=
  n :: (encodeTable A ++ encodeTable M)

@[simp] theorem length_encodeAbelianInput {n : ℕ} (A : Fin n → Fin n → Fin n) :
    (encodeAbelianInput A).length = 1 + n * n := by
  simp only [encodeAbelianInput, List.length_cons, length_encodeTable]; omega

@[simp] theorem length_encodeRingInput {n : ℕ} (A M : Fin n → Fin n → Fin n) :
    (encodeRingInput A M).length = 1 + 2 * (n * n) := by
  simp only [encodeRingInput, List.length_cons, List.length_append, length_encodeTable]; omega

/-- Reading entry `(x, y)` from `encodeAbelianInput A` at index `x * n + y + 1`. -/
theorem getD_encodeAbelianInput_add {n : ℕ} (A : Fin n → Fin n → Fin n) (x y : Fin n) :
    (encodeAbelianInput A).getD (x.1 * n + y.1 + 1) 0 = (A x y).1 := by
  simp only [encodeAbelianInput, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  have hlt : x.1 * n + y.1 < (encodeTable A).length := by
    rw [length_encodeTable]; nlinarith [x.2, y.2]
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  exact getElem_encodeTable A x y

/-- Reading addition entry `(x, y)` from `encodeRingInput A M` at index `x * n + y + 1`. -/
theorem getD_encodeRingInput_add {n : ℕ} (A M : Fin n → Fin n → Fin n) (x y : Fin n) :
    (encodeRingInput A M).getD (x.1 * n + y.1 + 1) 0 = (A x y).1 := by
  simp only [encodeRingInput, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  have hlt : x.1 * n + y.1 < (encodeTable A).length := by
    rw [length_encodeTable]; nlinarith [x.2, y.2]
  rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact getElem_encodeTable A x y

/-- Reading multiplication entry `(x, y)` from `encodeRingInput A M`. -/
theorem getD_encodeRingInput_mul {n : ℕ} (A M : Fin n → Fin n → Fin n) (x y : Fin n) :
    (encodeRingInput A M).getD (n * n + (x.1 * n + y.1) + 1) 0 = (M x y).1 := by
  simp only [encodeRingInput, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  have hge : (encodeTable A).length ≤ n * n + (x.1 * n + y.1) := by
    rw [length_encodeTable]; omega
  rw [List.getElem?_append_right hge, length_encodeTable, Nat.add_sub_cancel_left]
  have hlt : x.1 * n + y.1 < (encodeTable M).length := by
    rw [length_encodeTable]; nlinarith [x.2, y.2]
  rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  exact getElem_encodeTable M x y

/-- Packaged instance of the finite abelian-group table verification problem (`[n], A`). -/
@[ext] structure AbelianTableInstance where
  /-- Cardinality `n` of the ground set `Fin n`. -/
  n : ℕ
  /-- Binary operation table `A : Fin n → Fin n → Fin n`. -/
  A : Fin n → Fin n → Fin n

/-- Word-RAM encoding of an `AbelianTableInstance`. -/
@[expose] def AbelianTableInstance.encode (x : AbelianTableInstance) : List ℕ :=
  encodeAbelianInput x.A

/-- Yes-instances of `AbelianTableInstance`: Cayley tables of finite abelian groups. -/
@[expose] def AbelianTableInstance.Yes : Set AbelianTableInstance :=
  {x | IsAbelianGroupTable x.A}

/-- Packaged instance of the finite ring / field table verification problem (`[n], A, M`). -/
@[ext] structure RingTableInstance where
  /-- Cardinality `n` of the ground set `Fin n`. -/
  n : ℕ
  /-- Addition table `A : Fin n → Fin n → Fin n`. -/
  A : Fin n → Fin n → Fin n
  /-- Multiplication table `M : Fin n → Fin n → Fin n`. -/
  M : Fin n → Fin n → Fin n

/-- Word-RAM encoding of a `RingTableInstance`. -/
@[expose] def RingTableInstance.encode (x : RingTableInstance) : List ℕ :=
  encodeRingInput x.A x.M

/-- Yes-instances of ring verification: pairs `(A, M)` defining a finite (non-unital) ring. -/
@[expose] def RingTableInstance.Yes : Set RingTableInstance :=
  {x | IsRingTable x.A x.M}

/-- Yes-instances of field verification: pairs `(A, M)` defining a finite field. -/
@[expose] def RingTableInstance.FieldYes : Set RingTableInstance :=
  {x | IsFieldTable x.A x.M}

/-! ### Non-degenerate concrete witnesses -/

/-- Addition table of `ℤ / 6ℤ` (`Fin 6`). -/
def zmod6Add (x y : Fin 6) : Fin 6 := ⟨(x.1 + y.1) % 6, Nat.mod_lt _ (by decide)⟩

/-- Multiplication table of `ℤ / 6ℤ` (`Fin 6`). -/
def zmod6Mul (x y : Fin 6) : Fin 6 := ⟨(x.1 * y.1) % 6, Nat.mod_lt _ (by decide)⟩

/-- Addition table of `𝔽₅ = ℤ / 5ℤ` (`Fin 5`). -/
def zmod5Add (x y : Fin 5) : Fin 5 := ⟨(x.1 + y.1) % 5, Nat.mod_lt _ (by decide)⟩

/-- Multiplication table of `𝔽₅ = ℤ / 5ℤ` (`Fin 5`). -/
def zmod5Mul (x y : Fin 5) : Fin 5 := ⟨(x.1 * y.1) % 5, Nat.mod_lt _ (by decide)⟩

/-- Non-degenerate witness: `(ℤ / 6ℤ, +, ·)` is a finite ring (and abelian group) that is not a
field (zero divisors `2 · 3 = 0`). -/
theorem witness_zmod6_ring_not_field :
    IsAbelianGroupTable zmod6Add ∧ IsRingTable zmod6Add zmod6Mul ∧
      ¬IsFieldTable zmod6Add zmod6Mul := by
  have hA : IsAbelianGroupTable zmod6Add := by
    refine ⟨by decide, by decide, ⟨0, by decide⟩, by decide, ?_⟩
    intro x
    exact ⟨⟨(6 - x.1) % 6, Nat.mod_lt _ (by decide)⟩, by fin_cases x <;> decide⟩
  have hR : IsRingTable zmod6Add zmod6Mul :=
    ⟨hA, by decide, by decide, by decide⟩
  have hnotF : ¬IsFieldTable zmod6Add zmod6Mul := by
    rintro ⟨_, _, z, u, hz, huz, hu, hinv⟩
    have hz0 : z = ⟨0, by decide⟩ := by
      have h1 := (hz ⟨0, by decide⟩).2
      exact Eq.symm (by fin_cases z <;> simp [zmod6Add] at h1 ⊢)
    subst hz0
    have hu1 : u = ⟨1, by decide⟩ := by
      have h1 := (hu ⟨1, by decide⟩).2
      fin_cases u <;> simp [zmod6Mul] at h1 ⊢
    subst hu1
    obtain ⟨y, hy, _⟩ := hinv ⟨2, by decide⟩ (by decide)
    fin_cases y <;> simp [zmod6Mul] at hy
  exact ⟨hA, hR, hnotF⟩

/-- Non-degenerate witness: `(𝔽₅, +, ·)` is a finite field (hence also a ring and abelian group). -/
theorem witness_zmod5_field : IsFieldTable zmod5Add zmod5Mul := by
  have hA : IsAbelianGroupTable zmod5Add := by
    refine ⟨by decide, by decide, ⟨0, by decide⟩, by decide, ?_⟩
    intro x
    exact ⟨⟨(5 - x.1) % 5, Nat.mod_lt _ (by decide)⟩, by fin_cases x <;> decide⟩
  have hR : IsRingTable zmod5Add zmod5Mul :=
    ⟨hA, by decide, by decide, by decide⟩
  refine ⟨hR, by decide, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide, ?_⟩
  intro x hx
  fin_cases x
  · exact absurd rfl hx
  · exact ⟨⟨1, by decide⟩, by decide⟩
  · exact ⟨⟨3, by decide⟩, by decide⟩
  · exact ⟨⟨2, by decide⟩, by decide⟩
  · exact ⟨⟨4, by decide⟩, by decide⟩

end Papers.arxiv_2608_07272
