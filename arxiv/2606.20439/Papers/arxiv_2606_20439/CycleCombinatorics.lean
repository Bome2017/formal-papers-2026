module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Chen, Ken Ono, Richard E. Schwartz,
   Dinesh S. Thakur, "Four-digit Kaprekar dynamics in odd bases", arXiv:2606.20439,
   https://arxiv.org/abs/2606.20439. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_20439/README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Sym2.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Cycle Combinatorics for Permutations and Unordered Pairs

This module develops the general finite-map and permutation cycle-counting machinery used to
analyze terminal Kaprekar cycles in `arXiv:2606.20439`, proving all results under standard Lean
axioms.

## Main declarations

- `periodicPerm`, `minimalPeriod_periodicPerm_eq`: the permutation induced by a map `f : α → α`
  on `Function.periodicPts f`.
- `PermCycle`, `cycleLength`, `permCycleCount`: cycle quotients, cycle lengths, and cycle counts
  by length for a permutation `σ : Equiv.Perm α`.
- `terminalCycleCount`, `totalTerminalCycles`, `maxTerminalCycleLen`: terminal cycle invariants
  of an endomorphism `f : α → α`, with semiconjugacy transfer and finite-type bounds.
- `OffDiagPair`, `sym2Perm`: induced permutation of unordered distinct pairs `{x, y}`.
- `sym2Perm_pow_eq_one`, `minimalPeriod_sym2Perm_dvd`, `minimalPeriod_sym2Perm_le`: orbit-order
  bounds for `sym2Perm`.

## Source correspondence

- `arXiv:2606.20439`, Section 4 (`lem:orderbound` helper and Theorem `Explicit cycle counts`
  lines 878–902) and Section 5.2 (lines 973–1002).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_20439

public section

/-! ### Terminal cycles of a finite map and permutation cycle invariants -/

private theorem mem_periodicPts_apply {α : Type*} {f : α → α} {x : α}
    (hx : x ∈ Function.periodicPts f) : f x ∈ Function.periodicPts f :=
  (Function.bijOn_periodicPts f).mapsTo hx

private theorem mem_periodicPts_iterate {α : Type*} {f : α → α} {x : α}
    (hx : x ∈ Function.periodicPts f) (n : ℕ) : f^[n] x ∈ Function.periodicPts f := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact mem_periodicPts_apply ih

/-- The permutation obtained by restricting `f : α → α` to its periodic points
`Function.periodicPts f`. -/
noncomputable def periodicPerm {α : Type*} (f : α → α) :
    Equiv.Perm (Function.periodicPts f) where
  toFun x := ⟨f x.1, mem_periodicPts_apply x.2⟩
  invFun x :=
    ⟨f^[Function.minimalPeriod f x.1 - 1] x.1,
      mem_periodicPts_iterate x.2 _⟩
  left_inv x := by
    ext1
    dsimp only
    have hx : x.1 ∈ Function.periodicPts f := x.2
    have hpos : 0 < Function.minimalPeriod f x.1 :=
      Function.minimalPeriod_pos_of_mem_periodicPts hx
    rw [Function.minimalPeriod_apply hx, ← Function.iterate_succ_apply f,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hpos, Function.iterate_minimalPeriod]
  right_inv x := by
    ext1
    dsimp only
    have hx : x.1 ∈ Function.periodicPts f := x.2
    have hpos : 0 < Function.minimalPeriod f x.1 :=
      Function.minimalPeriod_pos_of_mem_periodicPts hx
    rw [← Function.iterate_succ_apply' f, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hpos, Function.iterate_minimalPeriod]

/-- Applying `periodicPerm f` agrees with applying `f` on the underlying point. -/
@[simp]
theorem periodicPerm_apply {α : Type*} (f : α → α) (x : Function.periodicPts f) :
    (periodicPerm f x).1 = f x.1 := by
  unfold periodicPerm
  rfl

/-- Applying `(periodicPerm f).symm` steps backward along the minimal period of `x.1`. -/
@[simp]
theorem periodicPerm_symm_apply {α : Type*} (f : α → α) (x : Function.periodicPts f) :
    ((periodicPerm f).symm x).1 = f^[Function.minimalPeriod f x.1 - 1] x.1 := by
  unfold periodicPerm
  rfl

/-- Iterating `periodicPerm f` agrees with iterating `f` on the underlying point. -/
@[simp]
theorem periodicPerm_iterate_coe {α : Type*} (f : α → α) (n : ℕ)
    (x : Function.periodicPts f) :
    ((periodicPerm f)^[n] x).1 = f^[n] x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, periodicPerm_apply]

/-- The minimal period of a periodic point under `periodicPerm f` equals its minimal period
under `f`. -/
theorem minimalPeriod_periodicPerm_eq {α : Type*} (f : α → α)
    (x : Function.periodicPts f) :
    Function.minimalPeriod (periodicPerm f) x = Function.minimalPeriod f x.1 := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, Subtype.ext_iff,
    periodicPerm_iterate_coe]

/-- The type of cycles (orbits) of a permutation `σ : Equiv.Perm α`. -/
abbrev PermCycle {α : Type*} (σ : Equiv.Perm α) : Type _ :=
  Quotient (Equiv.Perm.SameCycle.setoid σ)

/-- Points in the same cycle of `σ` have the same minimal period. -/
theorem sameCycle_minimalPeriod_eq {α : Type*} {σ : Equiv.Perm α} {x y : α}
    (h : σ.SameCycle x y) :
    Function.minimalPeriod σ x = Function.minimalPeriod σ y := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  rcases h with ⟨i, rfl⟩
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]
  have hcomm : (σ ^ n) ((σ ^ i) x) = (σ ^ i) ((σ ^ n) x) := by
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_natCast σ n,
      ← zpow_add, add_comm, zpow_add]
  rw [hcomm, (σ ^ i).injective.eq_iff]

/-- The length of a cycle `c : PermCycle σ`, defined as the minimal period of any
representative. -/
noncomputable def cycleLength {α : Type*} (σ : Equiv.Perm α) (c : PermCycle σ) : ℕ :=
  Quotient.liftOn c (fun x ↦ Function.minimalPeriod σ x)
    (fun _ _ h ↦ sameCycle_minimalPeriod_eq h)

/-- Definitional equation for `cycleLength`. -/
theorem cycleLength_def {α : Type*} (σ : Equiv.Perm α) (c : PermCycle σ) :
    cycleLength σ c =
      Quotient.liftOn c (fun x ↦ Function.minimalPeriod σ x)
        (fun _ _ h ↦ sameCycle_minimalPeriod_eq h) := by
  unfold cycleLength
  rfl

/-- The cycle length of the orbit of `x` under `σ` is `Function.minimalPeriod σ x`. -/
@[simp]
theorem cycleLength_mk {α : Type*} (σ : Equiv.Perm α) (x : α) :
    cycleLength σ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x) =
      Function.minimalPeriod σ x := by
  unfold cycleLength
  rfl

/-- Every cycle of a permutation on a finite type has positive length. -/
theorem cycleLength_pos {α : Type*} [Finite α] (σ : Equiv.Perm α) (c : PermCycle σ) :
    0 < cycleLength σ c := by
  refine Quotient.inductionOn c fun x ↦ ?_
  rw [cycleLength_mk]
  exact Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)

private noncomputable def sameCycleEquivZMod {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (x : α) :
    { y : α // σ.SameCycle x y } ≃ ZMod (Function.minimalPeriod σ x) :=
  have ha : 0 < Function.minimalPeriod σ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)
  have : NeZero (Function.minimalPeriod σ x) := ⟨ha.ne'⟩
  let φ : ZMod (Function.minimalPeriod σ x) → { y : α // σ.SameCycle x y } :=
    fun i ↦ ⟨(σ ^ i.val) x, ⟨(i.val : ℤ), by rw [zpow_natCast]⟩⟩
  (Equiv.ofBijective φ
    (by
      constructor
      · intro i j hij
        have hij' : σ^[i.val] x = σ^[j.val] x := by
          simpa only [φ, Equiv.Perm.iterate_eq_pow] using congrArg Subtype.val hij
        have hval := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
          (ZMod.val_lt i) (ZMod.val_lt j)).mp hij'
        exact ZMod.val_injective (Function.minimalPeriod σ x) hval
      · rintro ⟨y, hy⟩
        obtain ⟨k, hk⟩ := hy.exists_nat_pow_eq
        refine ⟨(k : ZMod (Function.minimalPeriod σ x)), ?_⟩
        ext1
        change (σ ^ (k : ZMod (Function.minimalPeriod σ x)).val) x = y
        rw [ZMod.val_natCast, ← Equiv.Perm.iterate_eq_pow,
          Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hk])).symm

/-- On a finite type, the length of the cycle of `x` equals the cardinality of the set of
points in the same cycle as `x`. -/
theorem cycleLength_eq_card_sameCycle {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (x : α) :
    cycleLength σ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x) =
      Nat.card { y : α // σ.SameCycle x y } := by
  rw [cycleLength_mk, Nat.card_congr (sameCycleEquivZMod σ x), Nat.card_zmod]

private theorem cycleLength_eq_card_fiber {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (c : PermCycle σ) :
    cycleLength σ c =
      Nat.card { y : α // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) y = c } := by
  refine Quotient.inductionOn c fun x ↦ ?_
  rw [cycleLength_eq_card_sameCycle]
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquivRight fun y ↦ ?_
  rw [eq_comm]
  exact (@Quotient.eq _ (Equiv.Perm.SameCycle.setoid σ) x y).symm

/-- Number of cycles of length `L` in a permutation `σ`. -/
noncomputable def permCycleCount {α : Type*} (σ : Equiv.Perm α) (L : ℕ) : ℕ :=
  Nat.card { c : PermCycle σ // cycleLength σ c = L }

/-- Definitional equation for `permCycleCount`. -/
theorem permCycleCount_def {α : Type*} (σ : Equiv.Perm α) (L : ℕ) :
    permCycleCount σ L = Nat.card { c : PermCycle σ // cycleLength σ c = L } := by
  unfold permCycleCount
  rfl

/-- Number of terminal cycles of length `L` of an endomorphism `f : α → α`. -/
noncomputable def terminalCycleCount {α : Type*} (f : α → α) (L : ℕ) : ℕ :=
  permCycleCount (periodicPerm f) L

/-- Definitional equation for `terminalCycleCount`. -/
theorem terminalCycleCount_def {α : Type*} (f : α → α) (L : ℕ) :
    terminalCycleCount f L = permCycleCount (periodicPerm f) L := by
  unfold terminalCycleCount
  rfl

/-- Total number of terminal cycles of an endomorphism `f : α → α`. -/
noncomputable def totalTerminalCycles {α : Type*} (f : α → α) : ℕ :=
  Nat.card (PermCycle (periodicPerm f))

/-- Definitional equation for `totalTerminalCycles`. -/
theorem totalTerminalCycles_def {α : Type*} (f : α → α) :
    totalTerminalCycles f = Nat.card (PermCycle (periodicPerm f)) := by
  unfold totalTerminalCycles
  rfl

/-- Maximum terminal cycle length of an endomorphism `f : α → α` (with `sSup ∅ = 0`). -/
noncomputable def maxTerminalCycleLen {α : Type*} (f : α → α) : ℕ :=
  sSup { L : ℕ | 0 < terminalCycleCount f L }

/-- Definitional equation for `maxTerminalCycleLen`. -/
theorem maxTerminalCycleLen_def {α : Type*} (f : α → α) :
    maxTerminalCycleLen f = sSup { L : ℕ | 0 < terminalCycleCount f L } := by
  unfold maxTerminalCycleLen
  rfl

private theorem sameCycle_iff_of_conj {α β : Type*} {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (e : α ≃ β) (he : ∀ x, e (σ x) = τ (e x)) (x y : α) :
    σ.SameCycle x y ↔ τ.SameCycle (e x) (e y) := by
  have hsem : Function.Semiconj e σ τ := he
  have hsem_symm : Function.Semiconj e σ.symm τ.symm := fun z ↦ by
    apply τ.injective
    rw [τ.apply_symm_apply, ← he (σ.symm z), σ.apply_symm_apply]
  have he_zpow : ∀ (i : ℤ) (z : α), e ((σ ^ i) z) = (τ ^ i) (e z) := by
    intro i z
    cases i with
    | ofNat n =>
      simpa only [Int.ofNat_eq_natCast, zpow_natCast, ← Equiv.Perm.iterate_eq_pow] using
        hsem.iterate_right n z
    | negSucc n =>
      simpa only [zpow_negSucc, ← Equiv.Perm.inv_def, ← inv_pow,
        ← Equiv.Perm.iterate_eq_pow] using hsem_symm.iterate_right (n + 1) z
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (he_zpow i x).symm⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, e.injective ?_⟩
    rw [he_zpow, hi]

private theorem minimalPeriod_eq_of_conj {α β : Type*} {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (e : α ≃ β) (he : ∀ x, e (σ x) = τ (e x)) (x : α) :
    Function.minimalPeriod σ x = Function.minimalPeriod τ (e x) := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have hsem : Function.Semiconj e σ τ := he
  simp only [Function.IsPeriodicPt, Function.IsFixedPt]
  rw [← e.injective.eq_iff, hsem.iterate_right n x]

private noncomputable def permCycleEquivOfConj {α β : Type*}
    {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (e : α ≃ β) (he : ∀ x, e (σ x) = τ (e x)) :
    PermCycle σ ≃ PermCycle τ where
  toFun c := Quotient.liftOn c
    (fun x ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (e x))
    (fun x y h ↦ Quotient.sound ((sameCycle_iff_of_conj e he x y).mp h))
  invFun d := Quotient.liftOn d
    (fun y ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (e.symm y))
    (fun y₁ y₂ h ↦ Quotient.sound <| by
      change σ.SameCycle (e.symm y₁) (e.symm y₂)
      rw [sameCycle_iff_of_conj e he, e.apply_symm_apply, e.apply_symm_apply]
      exact h)
  left_inv c := by
    refine Quotient.inductionOn c fun x ↦ ?_
    simp
  right_inv d := by
    refine Quotient.inductionOn d fun y ↦ ?_
    simp

private theorem cycleLength_permCycleEquivOfConj {α β : Type*}
    {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (e : α ≃ β) (he : ∀ x, e (σ x) = τ (e x)) (c : PermCycle σ) :
    cycleLength τ (permCycleEquivOfConj e he c) = cycleLength σ c := by
  refine Quotient.inductionOn c fun x ↦ ?_
  change Function.minimalPeriod τ (e x) = Function.minimalPeriod σ x
  exact (minimalPeriod_eq_of_conj e he x).symm

/-- Conjugate permutations have the same number of cycles of each length `L`. -/
theorem permCycleCount_eq_of_conj {α β : Type*} {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (e : α ≃ β) (he : ∀ x, e (σ x) = τ (e x)) (L : ℕ) :
    permCycleCount σ L = permCycleCount τ L := by
  rw [permCycleCount_def, permCycleCount_def]
  refine Nat.card_congr ?_
  refine Equiv.subtypeEquiv (permCycleEquivOfConj e he) fun c ↦ ?_
  rw [cycleLength_permCycleEquivOfConj]

/-- Conjugate permutations have the same total number of cycles. -/
theorem card_permCycle_eq_of_conj {α β : Type*} {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (e : α ≃ β) (he : ∀ x, e (σ x) = τ (e x)) :
    Nat.card (PermCycle σ) = Nat.card (PermCycle τ) :=
  Nat.card_congr (permCycleEquivOfConj e he)

/-- A bijection on periodic points intertwining `f` and `g` preserves `terminalCycleCount`. -/
theorem terminalCycleCount_eq_of_semiconj {α β : Type*} {f : α → α} {g : β → β}
    (e : Function.periodicPts f ≃ Function.periodicPts g)
    (he : Function.Semiconj e
      (fun x ↦ ⟨f x.1, (Function.bijOn_periodicPts f).mapsTo x.2⟩)
      (fun y ↦ ⟨g y.1, (Function.bijOn_periodicPts g).mapsTo y.2⟩))
    (L : ℕ) :
    terminalCycleCount f L = terminalCycleCount g L := by
  rw [terminalCycleCount_def, terminalCycleCount_def]
  refine permCycleCount_eq_of_conj e (fun x ↦ ?_) L
  ext1
  have hfx : periodicPerm f x = ⟨f x.1, (Function.bijOn_periodicPts f).mapsTo x.2⟩ :=
    Subtype.ext (periodicPerm_apply f x)
  rw [hfx, periodicPerm_apply]
  exact congrArg Subtype.val (he x)

/-- A bijection on periodic points intertwining `f` and `g` preserves `totalTerminalCycles`. -/
theorem totalTerminalCycles_eq_of_semiconj {α β : Type*} {f : α → α} {g : β → β}
    (e : Function.periodicPts f ≃ Function.periodicPts g)
    (he : Function.Semiconj e
      (fun x ↦ ⟨f x.1, (Function.bijOn_periodicPts f).mapsTo x.2⟩)
      (fun y ↦ ⟨g y.1, (Function.bijOn_periodicPts g).mapsTo y.2⟩)) :
    totalTerminalCycles f = totalTerminalCycles g := by
  rw [totalTerminalCycles_def, totalTerminalCycles_def]
  refine card_permCycle_eq_of_conj e (fun x ↦ ?_)
  ext1
  have hfx : periodicPerm f x = ⟨f x.1, (Function.bijOn_periodicPts f).mapsTo x.2⟩ :=
    Subtype.ext (periodicPerm_apply f x)
  rw [hfx, periodicPerm_apply]
  exact congrArg Subtype.val (he x)

/-- A bijection on periodic points intertwining `f` and `g` preserves `maxTerminalCycleLen`. -/
theorem maxTerminalCycleLen_eq_of_semiconj {α β : Type*} {f : α → α} {g : β → β}
    (e : Function.periodicPts f ≃ Function.periodicPts g)
    (he : Function.Semiconj e
      (fun x ↦ ⟨f x.1, (Function.bijOn_periodicPts f).mapsTo x.2⟩)
      (fun y ↦ ⟨g y.1, (Function.bijOn_periodicPts g).mapsTo y.2⟩)) :
    maxTerminalCycleLen f = maxTerminalCycleLen g := by
  simp only [maxTerminalCycleLen_def, terminalCycleCount_eq_of_semiconj e he]

private def periodicPtsEquivUnivOfFinite {α : Type*} [Finite α] (σ : Equiv.Perm α) :
    Function.periodicPts (σ : α → α) ≃ α where
  toFun x := x.1
  invFun x := ⟨x, σ.injective.mem_periodicPts x⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

/-- For a permutation `σ` on a finite type, `terminalCycleCount σ L = permCycleCount σ L`. -/
theorem terminalCycleCount_perm {α : Type*} [Finite α] (σ : Equiv.Perm α) (L : ℕ) :
    terminalCycleCount (σ : α → α) L = permCycleCount σ L := by
  rw [terminalCycleCount_def]
  exact permCycleCount_eq_of_conj (periodicPtsEquivUnivOfFinite σ) (fun _ ↦ rfl) L

/-- For a permutation `σ` on a finite type, `totalTerminalCycles σ = Nat.card (PermCycle σ)`. -/
theorem totalTerminalCycles_perm {α : Type*} [Finite α] (σ : Equiv.Perm α) :
    totalTerminalCycles (σ : α → α) = Nat.card (PermCycle σ) := by
  rw [totalTerminalCycles_def]
  exact card_permCycle_eq_of_conj (periodicPtsEquivUnivOfFinite σ) (fun _ ↦ rfl)

/-- For a permutation `σ` on a finite type, `maxTerminalCycleLen σ` is the supremum of
cycle lengths `L` with `0 < permCycleCount σ L`. -/
theorem maxTerminalCycleLen_perm {α : Type*} [Finite α] (σ : Equiv.Perm α) :
    maxTerminalCycleLen (σ : α → α) = sSup { L : ℕ | 0 < permCycleCount σ L } := by
  simp only [maxTerminalCycleLen_def, terminalCycleCount_perm]

private theorem cycleLength_le_card {α : Type*} [Finite α] (σ : Equiv.Perm α)
    (c : PermCycle σ) :
    cycleLength σ c ≤ Nat.card α := by
  rw [cycleLength_eq_card_fiber]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private theorem bddAbove_terminalCycleLen {α : Type*} [Finite α] (f : α → α) :
    BddAbove { L : ℕ | 0 < terminalCycleCount f L } := by
  refine ⟨Nat.card α, fun L hL ↦ ?_⟩
  rw [Set.mem_ofPred_eq, terminalCycleCount_def, permCycleCount_def, Nat.card_pos_iff] at hL
  obtain ⟨⟨c, rfl⟩⟩ := hL.1
  calc
    cycleLength (periodicPerm f) c ≤ Nat.card (Function.periodicPts f) :=
      cycleLength_le_card (periodicPerm f) c
    _ ≤ Nat.card α := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- If every periodic point of `f` has minimal period at most `M`, then
`maxTerminalCycleLen f ≤ M`. -/
theorem maxTerminalCycleLen_le {α : Type*} (f : α → α) {M : ℕ}
    (hM : ∀ x ∈ Function.periodicPts f, Function.minimalPeriod f x ≤ M) :
    maxTerminalCycleLen f ≤ M := by
  rw [maxTerminalCycleLen_def]
  by_cases hne : { L : ℕ | 0 < terminalCycleCount f L }.Nonempty
  · refine csSup_le hne fun L hL ↦ ?_
    rw [Set.mem_ofPred_eq, terminalCycleCount_def, permCycleCount_def, Nat.card_pos_iff] at hL
    obtain ⟨⟨c, rfl⟩⟩ := hL.1
    refine Quotient.inductionOn c fun x ↦ ?_
    rw [cycleLength_mk, minimalPeriod_periodicPerm_eq]
    exact hM x.1 x.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Whenever `0 < terminalCycleCount f L`, we have `L ≤ maxTerminalCycleLen f`. -/
theorem le_maxTerminalCycleLen {α : Type*} [Finite α] (f : α → α) {L : ℕ}
    (hL : 0 < terminalCycleCount f L) :
    L ≤ maxTerminalCycleLen f :=
  le_csSup (bddAbove_terminalCycleLen f) hL

/-- If `f` has at least one periodic point on a finite type, then `maxTerminalCycleLen f`
occurs as an actual terminal cycle length (`0 < terminalCycleCount f (maxTerminalCycleLen f)`). -/
theorem terminalCycleCount_maxTerminalCycleLen_pos {α : Type*} [Finite α] (f : α → α)
    (hne : (Function.periodicPts f).Nonempty) :
    0 < terminalCycleCount f (maxTerminalCycleLen f) := by
  obtain ⟨x, hx⟩ := hne
  let c : PermCycle (periodicPerm f) :=
    Quotient.mk (Equiv.Perm.SameCycle.setoid (periodicPerm f)) ⟨x, hx⟩
  have hmem : cycleLength (periodicPerm f) c ∈ { L : ℕ | 0 < terminalCycleCount f L } := by
    rw [Set.mem_ofPred_eq, terminalCycleCount_def, permCycleCount_def, Nat.card_pos_iff]
    exact ⟨⟨⟨c, rfl⟩⟩, inferInstance⟩
  exact Nat.sSup_mem ⟨_, hmem⟩ (bddAbove_terminalCycleLen f)

/-- If `f` has a periodic point on a finite type, then `0 < maxTerminalCycleLen f`. -/
theorem maxTerminalCycleLen_pos {α : Type*} [Finite α] (f : α → α)
    (hne : (Function.periodicPts f).Nonempty) :
    0 < maxTerminalCycleLen f := by
  have hpos := terminalCycleCount_maxTerminalCycleLen_pos f hne
  rw [terminalCycleCount_def, permCycleCount_def, Nat.card_pos_iff] at hpos
  obtain ⟨⟨c, hc⟩⟩ := hpos.1
  rw [← hc]
  exact cycleLength_pos (periodicPerm f) c

private theorem card_permCycle_eq_sum {β : Type*} [Finite β] (σ : Equiv.Perm β)
    {M : ℕ} (hM : Nat.card β ≤ M) :
    Nat.card (PermCycle σ) = ∑ L ∈ Finset.Icc 1 M, permCycleCount σ L := by
  classical
  have : Fintype (PermCycle σ) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := cycleLength σ)
    (s := Finset.univ) (t := Finset.Icc 1 M) fun c _ ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨cycleLength_pos σ c, (cycleLength_le_card σ c).trans hM⟩
  rw [Finset.card_univ] at hsum
  rw [hsum]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [permCycleCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- On a finite type, the total number of terminal cycles equals the sum of
`terminalCycleCount f L` over `L ∈ Finset.Icc 1 (Nat.card α)`. -/
theorem totalTerminalCycles_eq_sum {α : Type*} [Finite α] (f : α → α) :
    totalTerminalCycles f =
      ∑ L ∈ Finset.Icc 1 (Nat.card α), terminalCycleCount f L := by
  simp only [totalTerminalCycles_def, terminalCycleCount_def]
  exact card_permCycle_eq_sum (periodicPerm f)
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-! ### Induced permutation on unordered distinct pairs -/

/-- The type of unordered pairs of distinct elements of `α`. -/
abbrev OffDiagPair (α : Type*) : Type _ :=
  { p : Sym2 α // ¬ p.IsDiag }

/-- Induced permutation on `OffDiagPair α` sending `{x, y}` to `{σ x, σ y}`. -/
def sym2Perm {α : Type*} (σ : Equiv.Perm α) : Equiv.Perm (OffDiagPair α) where
  toFun p := ⟨p.1.map σ, by rw [Sym2.isDiag_map σ.injective]; exact p.2⟩
  invFun p := ⟨p.1.map σ.symm, by rw [Sym2.isDiag_map σ.symm.injective]; exact p.2⟩
  left_inv p := by
    ext1
    simp [Sym2.map_map]
  right_inv p := by
    ext1
    simp [Sym2.map_map]

/-- Applying `sym2Perm σ` maps the underlying unordered pair by `Sym2.map σ`. -/
@[simp]
theorem sym2Perm_apply_coe {α : Type*} (σ : Equiv.Perm α) (p : OffDiagPair α) :
    (sym2Perm σ p).1 = p.1.map σ := by
  unfold sym2Perm
  rfl

/-- Applying `sym2Perm σ` to `⟨s(x, y), h⟩` yields `⟨s(σ x, σ y), _⟩`. -/
@[simp]
theorem sym2Perm_apply_mk {α : Type*} (σ : Equiv.Perm α) {x y : α}
    (h : ¬ (s(x, y) : Sym2 α).IsDiag) :
    sym2Perm σ ⟨s(x, y), h⟩ =
      ⟨s(σ x, σ y), by simpa [Sym2.mk_isDiag_iff] using h⟩ := by
  unfold sym2Perm
  rfl

/-- `sym2Perm 1` is the identity permutation on `OffDiagPair α`. -/
theorem sym2Perm_one {α : Type*} :
    sym2Perm (1 : Equiv.Perm α) = 1 := by
  ext1 p
  ext1
  simp

/-- `sym2Perm` respects composition of permutations. -/
theorem sym2Perm_mul {α : Type*} (σ τ : Equiv.Perm α) :
    sym2Perm (σ * τ) = sym2Perm σ * sym2Perm τ := by
  ext1 p
  ext1
  simp [Sym2.map_map, Equiv.Perm.mul_apply]

/-- `sym2Perm` commutes with natural-number powers. -/
theorem sym2Perm_pow {α : Type*} (σ : Equiv.Perm α) (n : ℕ) :
    sym2Perm (σ ^ n) = sym2Perm σ ^ n := by
  induction n with
  | zero => simp [sym2Perm_one]
  | succ n ih => rw [pow_succ, sym2Perm_mul, ih, ← pow_succ]

/-- If `σ ^ m = 1`, then `(sym2Perm σ) ^ m = 1`. -/
theorem sym2Perm_pow_eq_one {α : Type*} {σ : Equiv.Perm α} {m : ℕ} (hm : σ ^ m = 1) :
    sym2Perm σ ^ m = 1 := by
  rw [← sym2Perm_pow, hm, sym2Perm_one]

/-- If `σ ^ m = 1`, then the minimal period of every pair under `sym2Perm σ` divides `m`. -/
theorem minimalPeriod_sym2Perm_dvd {α : Type*} {σ : Equiv.Perm α} {m : ℕ} (hm : σ ^ m = 1)
    (p : OffDiagPair α) :
    Function.minimalPeriod (sym2Perm σ) p ∣ m := by
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  simp [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow,
    sym2Perm_pow_eq_one hm]

/-- If `σ ^ m = 1` with `0 < m`, then every pair has minimal period at most `m` under
`sym2Perm σ`. -/
theorem minimalPeriod_sym2Perm_le {α : Type*} {σ : Equiv.Perm α} {m : ℕ}
    (hmpos : 0 < m) (hm : σ ^ m = 1) (p : OffDiagPair α) :
    Function.minimalPeriod (sym2Perm σ) p ≤ m :=
  Nat.le_of_dvd hmpos (minimalPeriod_sym2Perm_dvd hm p)

/-! ### Cycle-count formula for `sym2Perm` -/

private abbrev CycleFiber {α : Type*} (σ : Equiv.Perm α) (c : PermCycle σ) : Type _ :=
  { x : α // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x = c }

private def fiberPerm {α : Type*} (σ : Equiv.Perm α) (c : PermCycle σ) :
    Equiv.Perm (CycleFiber σ c) :=
  σ.subtypePerm fun x ↦ by
    have hq : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ x) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x :=
      Quotient.sound ⟨(-1 : ℤ), by simp⟩
    rw [hq]

private theorem fiberPerm_apply_coe {α : Type*} (σ : Equiv.Perm α) (c : PermCycle σ)
    (x : CycleFiber σ c) : (fiberPerm σ c x).1 = σ x.1 :=
  rfl

private noncomputable def cycleZModEquiv {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (c : PermCycle σ) :
    ZMod (cycleLength σ c) ≃ CycleFiber σ c :=
  let x₀ := Quotient.out c
  have hx₀ : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x₀ = c := Quotient.out_eq c
  have hlen : cycleLength σ c = Function.minimalPeriod σ x₀ := by
    conv_lhs => rw [← hx₀]
    exact cycleLength_mk σ x₀
  let e₁ : ZMod (cycleLength σ c) ≃ ZMod (Function.minimalPeriod σ x₀) :=
    Equiv.cast (congrArg ZMod hlen)
  let e₂ : ZMod (Function.minimalPeriod σ x₀) ≃ { y : α // σ.SameCycle x₀ y } :=
    (sameCycleEquivZMod σ x₀).symm
  let e₃ : { y : α // σ.SameCycle x₀ y } ≃ CycleFiber σ c :=
    Equiv.subtypeEquivRight fun y ↦ by
      rw [← hx₀, Equiv.Perm.sameCycle_comm]
      exact (@Quotient.eq _ (Equiv.Perm.SameCycle.setoid σ) y x₀).symm
  e₁.trans (e₂.trans e₃)

private theorem zmodCast_add_one {m n : ℕ} (h : m = n) (i : ZMod m) :
    Equiv.cast (congrArg ZMod h) (i + 1) = Equiv.cast (congrArg ZMod h) i + 1 := by
  subst h
  rfl

private theorem cycleZModEquiv_add_one {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (c : PermCycle σ) (i : ZMod (cycleLength σ c)) :
    cycleZModEquiv σ c (i + 1) = fiberPerm σ c (cycleZModEquiv σ c i) := by
  let x₀ := Quotient.out c
  have hx₀ : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x₀ = c := Quotient.out_eq c
  have hlen : cycleLength σ c = Function.minimalPeriod σ x₀ := by
    conv_lhs => rw [← hx₀]
    exact cycleLength_mk σ x₀
  have hpos : 0 < cycleLength σ c := cycleLength_pos σ c
  have : NeZero (cycleLength σ c) := ⟨hpos.ne'⟩
  have : NeZero (Function.minimalPeriod σ x₀) := ⟨(hlen ▸ hpos).ne'⟩
  ext1
  change (σ ^ (Equiv.cast (congrArg ZMod hlen) (i + 1)).val) x₀ =
    σ ((σ ^ (Equiv.cast (congrArg ZMod hlen) i).val) x₀)
  rw [zmodCast_add_one hlen i]
  set k := Equiv.cast (congrArg ZMod hlen) i
  have hval : (k + 1).val = (k.val + 1) % Function.minimalPeriod σ x₀ := by
    have h1 : (1 : ZMod (Function.minimalPeriod σ x₀)) = ((1 : ℕ) : ZMod _) := Nat.cast_one.symm
    rw [h1, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rw [hval, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow,
    Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']

private theorem invariant_of_step {β γ : Type*} {τ : Equiv.Perm β}
    {Q : β → γ} (hQ : ∀ x, Q (τ x) = Q x) {x y : β} (h : τ.SameCycle x y) :
    Q x = Q y := by
  have hinv : ∀ z, Q (τ⁻¹ z) = Q z := fun z ↦ by simpa using (hQ (τ⁻¹ z)).symm
  have hpow : ∀ (n : ℕ) (z : β), Q ((τ ^ n) z) = Q z := fun n ↦ by
    induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ', Equiv.Perm.mul_apply, hQ, ih]
  rcases h with ⟨i, rfl⟩
  cases i with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using (hpow n x).symm
  | negSucc n =>
    simp only [zpow_negSucc, ← inv_pow]
    induction n generalizing x with
    | zero => simpa using (hinv x).symm
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hinv, ih]

private theorem minimalPeriod_subtypePerm {β : Type*} (τ : Equiv.Perm β)
    (P : β → Prop) (hP : ∀ x, P (τ x) ↔ P x) (u : { x // P x }) :
    Function.minimalPeriod (τ.subtypePerm hP) u = Function.minimalPeriod τ u.1 := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have hit : ∀ k : ℕ, ((τ.subtypePerm hP)^[k] u).1 = τ^[k] u.1 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change τ ((τ.subtypePerm hP)^[k] u).1 = τ (τ^[k] u.1)
      rw [ih]
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, Subtype.ext_iff, hit]

private theorem card_fiber_permCycleCount_eq {β γ : Type*}
    (τ : Equiv.Perm β) (Q : β → γ) (hQ : ∀ x, Q (τ x) = Q x) (s : γ) (L : ℕ)
    (hP : ∀ x, Q (τ x) = s ↔ Q x = s) :
    Nat.card { c : PermCycle τ //
        Quotient.liftOn c Q (fun _ _ h ↦ invariant_of_step hQ h) = s ∧
        cycleLength τ c = L } =
      permCycleCount (τ.subtypePerm (p := fun x ↦ Q x = s) hP) L := by
  rw [permCycleCount_def]
  let τ' := τ.subtypePerm (p := fun x ↦ Q x = s) hP
  let φ : { d : PermCycle τ' // cycleLength τ' d = L } →
      { c : PermCycle τ //
        Quotient.liftOn c Q (fun _ _ h ↦ invariant_of_step hQ h) = s ∧
        cycleLength τ c = L } :=
    fun ⟨d, hd⟩ ↦
      ⟨Quotient.liftOn d (fun u ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid τ) u.1)
        (fun _ _ h ↦ Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mp h)),
      Quotient.inductionOn d fun u ↦ u.2,
      by
        refine Quotient.inductionOn d (fun u hu ↦ ?_) hd
        change cycleLength τ (Quotient.mk _ u.1) = L
        rw [cycleLength_mk, ← minimalPeriod_subtypePerm τ _ hP u, ← cycleLength_mk _ u]
        exact hu⟩
  refine (Nat.card_congr (Equiv.ofBijective φ ?_)).symm
  constructor
  · rintro ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ h
    ext1
    rcases Quotient.exists_rep d₁ with ⟨u₁, rfl⟩
    rcases Quotient.exists_rep d₂ with ⟨u₂, rfl⟩
    have hq : Quotient.mk (Equiv.Perm.SameCycle.setoid τ) u₁.1 =
        Quotient.mk (Equiv.Perm.SameCycle.setoid τ) u₂.1 := congrArg Subtype.val h
    apply Quotient.sound
    change τ'.SameCycle u₁ u₂
    rw [Equiv.Perm.sameCycle_subtypePerm]
    exact (@Quotient.eq _ (Equiv.Perm.SameCycle.setoid τ) _ _).mp hq
  · rintro ⟨c, hc, hlen⟩
    rcases Quotient.exists_rep c with ⟨x, rfl⟩
    have hx' : Q x = s := hc
    refine ⟨⟨Quotient.mk (Equiv.Perm.SameCycle.setoid τ') ⟨x, hx'⟩, ?_⟩, rfl⟩
    rw [cycleLength_mk, minimalPeriod_subtypePerm, ← cycleLength_mk τ x]
    exact hlen

private theorem card_permCycle_mul_of_constant_length {β : Type*} [Finite β]
    (τ : Equiv.Perm β) {M : ℕ} (hM : ∀ c : PermCycle τ, cycleLength τ c = M) :
    Nat.card β = Nat.card (PermCycle τ) * M := by
  classical
  have : Fintype β := Fintype.ofFinite β
  have : Fintype (PermCycle τ) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (Equiv.Perm.SameCycle.setoid τ))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [hsum]
  calc
    ∑ c : PermCycle τ,
        (Finset.univ.filter fun y : β ↦
          Quotient.mk (Equiv.Perm.SameCycle.setoid τ) y = c).card =
      ∑ c : PermCycle τ, M := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← hM c, cycleLength_eq_card_fiber, Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = Fintype.card (PermCycle τ) * M := by simp

private def zmodProdShift (a b : ℕ) : Equiv.Perm (ZMod a × ZMod b) where
  toFun p := (p.1 + 1, p.2 + 1)
  invFun p := (p.1 - 1, p.2 - 1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private theorem zmodProdShift_pow_apply (a b k : ℕ) (p : ZMod a × ZMod b) :
    (zmodProdShift a b ^ k) p = (p.1 + k, p.2 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change (p.1 + k + 1, p.2 + k + 1) = (p.1 + ↑(k + 1), p.2 + ↑(k + 1))
    simp [Nat.cast_add, add_assoc]

private theorem minimalPeriod_zmodProdShift {a b : ℕ} (p : ZMod a × ZMod b) :
    Function.minimalPeriod (zmodProdShift a b) p = Nat.lcm a b := by
  have hper : ∀ k : ℕ, Function.IsPeriodicPt (zmodProdShift a b) k p ↔ Nat.lcm a b ∣ k := by
    intro k
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow,
      zmodProdShift_pow_apply, Prod.ext_iff, add_eq_left, add_eq_left,
      ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff, Nat.lcm_dvd_iff]
  apply Nat.dvd_antisymm
  · exact ((hper (Nat.lcm a b)).mpr dvd_rfl).minimalPeriod_dvd
  · exact (hper _).mp (Function.isPeriodicPt_minimalPeriod _ _)

private theorem permCycleCount_zmodProdShift {a b L : ℕ} (ha : 0 < a) (hb : 0 < b) :
    permCycleCount (zmodProdShift a b) L =
      if Nat.lcm a b = L then Nat.gcd a b else 0 := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have hconst : ∀ C : PermCycle (zmodProdShift a b),
      cycleLength (zmodProdShift a b) C = Nat.lcm a b := fun C ↦
    Quotient.inductionOn C fun p ↦ by
      rw [cycleLength_mk]
      exact minimalPeriod_zmodProdShift p
  by_cases hlcm : Nat.lcm a b = L
  · simp only [hlcm, ↓reduceIte, permCycleCount_def]
    have hcard : Nat.card { C : PermCycle (zmodProdShift a b) //
        cycleLength (zmodProdShift a b) C = L } =
        Nat.card (PermCycle (zmodProdShift a b)) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun C ↦ (hconst C).trans hlcm)
    rw [hcard]
    have hmul := card_permCycle_mul_of_constant_length (zmodProdShift a b) hconst
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, ← Nat.gcd_mul_lcm] at hmul
    exact Nat.mul_right_cancel (Nat.lcm_pos ha hb) hmul.symm
  · simp only [hlcm, ↓reduceIte, permCycleCount_def]
    have : IsEmpty { C : PermCycle (zmodProdShift a b) //
        cycleLength (zmodProdShift a b) C = L } :=
      ⟨fun ⟨C, hC⟩ ↦ hlcm ((hconst C).symm.trans hC)⟩
    exact Nat.card_of_isEmpty

private def zmodDiagShift (a : ℕ) : Equiv.Perm (OffDiagPair (ZMod a)) :=
  sym2Perm (Equiv.addRight (1 : ZMod a))

private theorem zmodDiagShift_pow_apply_mk (a k : ℕ) {u v : ZMod a}
    (h : ¬ (s(u, v) : Sym2 (ZMod a)).IsDiag) :
    ((zmodDiagShift a ^ k) ⟨s(u, v), h⟩).1 = s(u + k, v + k) := by
  have hpow : ∀ x : ZMod a, (Equiv.addRight (1 : ZMod a) ^ k) x = x + k := fun x ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change x + k + 1 = x + ↑(k + 1)
      simp [Nat.cast_add, add_assoc]
  change ((sym2Perm (Equiv.addRight (1 : ZMod a)) ^ k) ⟨s(u, v), h⟩).1 = s(u + k, v + k)
  rw [← sym2Perm_pow, sym2Perm_apply_coe, Sym2.map_mk, hpow, hpow]

private theorem zmod_natCast_ne_zero_of_pos_of_lt {a j : ℕ} (hj : 0 < j) (hja : j < a) :
    (j : ZMod a) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hj hja

private def diagRep (a : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ a / 2) :
    OffDiagPair (ZMod a) :=
  ⟨s(0, (j : ZMod a)), by
    rw [Sym2.mk_isDiag_iff, eq_comm]
    exact zmod_natCast_ne_zero_of_pos_of_lt hj1
      (lt_of_le_of_lt hj2 (Nat.div_lt_self (by omega) (by omega)))⟩

private noncomputable def permCycleZModDiagShiftEquiv {a : ℕ} (ha : 0 < a) :
    { j : ℕ // j ∈ Finset.Icc 1 (a / 2) } ≃ PermCycle (zmodDiagShift a) :=
  have : NeZero a := ⟨ha.ne'⟩
  let φ : { j : ℕ // j ∈ Finset.Icc 1 (a / 2) } → PermCycle (zmodDiagShift a) :=
    fun j ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid (zmodDiagShift a))
      (diagRep a (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2)
  Equiv.ofBijective φ
    (by
      constructor
      · intro j₁ j₂ hj
        rcases Finset.mem_Icc.mp j₁.2 with ⟨hj₁1, hj₁2⟩
        rcases Finset.mem_Icc.mp j₂.2 with ⟨hj₂1, hj₂2⟩
        have hsc : (zmodDiagShift a).SameCycle
            (diagRep a hj₁1 hj₁2) (diagRep a hj₂1 hj₂2) :=
          (@Quotient.eq _ (Equiv.Perm.SameCycle.setoid (zmodDiagShift a)) _ _).mp hj
        obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
        have hk' := congrArg Subtype.val hk
        rw [diagRep, zmodDiagShift_pow_apply_mk, zero_add] at hk'
        change s((k : ZMod a), (j₁.1 : ZMod a) + k) = s(0, (j₂.1 : ZMod a)) at hk'
        rw [Sym2.eq_iff] at hk'
        ext1
        rcases hk' with ⟨hk0, hjk⟩ | ⟨hkj, hj0⟩
        · rw [hk0, add_zero] at hjk
          have hj1lt : j₁.1 < a := lt_of_le_of_lt hj₁2 (Nat.div_lt_self ha (by omega))
          have hj2lt : j₂.1 < a := lt_of_le_of_lt hj₂2 (Nat.div_lt_self ha (by omega))
          have hv := congrArg ZMod.val hjk
          rwa [ZMod.val_natCast_of_lt hj1lt, ZMod.val_natCast_of_lt hj2lt] at hv
        · rw [hkj, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at hj0
          obtain ⟨m, hm⟩ := hj0
          have hm1 : 1 ≤ m := by rcases m with _ | m <;> omega
          have hle : j₁.1 + j₂.1 ≤ a := by omega
          have hmle : m ≤ 1 := by nlinarith
          have : m = 1 := by omega
          subst this
          omega
      · intro c
        refine Quotient.inductionOn c fun p ↦ ?_
        rcases p with ⟨⟨u, v⟩, hz⟩
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hz
        set d := (v - u).val
        have hd0 : 0 < d := Nat.pos_of_ne_zero fun hd ↦ huv <| by
          have h0 : v - u = 0 := by
            rw [← ZMod.natCast_zmod_val (v - u)]
            change ((d : ℕ) : ZMod a) = 0
            rw [hd, Nat.cast_zero]
          exact (sub_eq_zero.mp h0).symm
        have hda : d < a := ZMod.val_lt (v - u)
        by_cases hle : d ≤ a / 2
        · refine ⟨⟨d, Finset.mem_Icc.mpr ⟨hd0, hle⟩⟩, ?_⟩
          apply Quotient.sound
          refine ⟨(u.val : ℤ), ?_⟩
          rw [zpow_natCast]
          ext1
          rw [diagRep, zmodDiagShift_pow_apply_mk, zero_add]
          change s((u.val : ZMod a), (d : ZMod a) + (u.val : ZMod a)) = s(u, v)
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_add_cancel]
        · refine ⟨⟨a - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
          apply Quotient.sound
          refine ⟨(v.val : ℤ), ?_⟩
          rw [zpow_natCast]
          ext1
          rw [diagRep, zmodDiagShift_pow_apply_mk, zero_add]
          change s((v.val : ZMod a), ((a - d : ℕ) : ZMod a) + (v.val : ZMod a)) = s(u, v)
          rw [Nat.cast_sub hda.le, ZMod.natCast_self, zero_sub,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_sub, sub_add_cancel,
            Sym2.eq_swap])

private theorem cycleLength_diagRep {a j : ℕ} (ha : 0 < a) (hj1 : 1 ≤ j) (hj2 : j ≤ a / 2) :
    Function.minimalPeriod (zmodDiagShift a) (diagRep a hj1 hj2) =
      if 2 * j = a then j else a := by
  have : NeZero a := ⟨ha.ne'⟩
  have hja : j < a := lt_of_le_of_lt hj2 (Nat.div_lt_self ha (by omega))
  have hper : ∀ k : ℕ, Function.IsPeriodicPt (zmodDiagShift a) k (diagRep a hj1 hj2) ↔
      (k : ZMod a) = 0 ∨ ((k : ZMod a) = (j : ZMod a) ∧ 2 * j = a) := by
    intro k
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, Subtype.ext_iff,
      diagRep, zmodDiagShift_pow_apply_mk, zero_add]
    change s((k : ZMod a), (j : ZMod a) + k) = s(0, (j : ZMod a)) ↔ _
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨hk0, _⟩ | ⟨hkj, hjk⟩)
      · exact Or.inl hk0
      · refine Or.inr ⟨hkj, ?_⟩
        rw [hkj, ← two_mul, ← Nat.cast_ofNat, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hjk
        obtain ⟨m, hm⟩ := hjk
        have hm1 : 1 ≤ m := by rcases m with _ | m <;> omega
        have h2jle : 2 * j ≤ a := by omega
        nlinarith
    · rintro (hk0 | ⟨hkj, h2j⟩)
      · exact Or.inl ⟨hk0, by rw [hk0, add_zero]⟩
      · refine Or.inr ⟨hkj, ?_⟩
        rw [hkj, ← two_mul, ← Nat.cast_ofNat, ← Nat.cast_mul, h2j, ZMod.natCast_self]
  by_cases h2j : 2 * j = a
  · simp only [h2j, ↓reduceIte]
    have hjper : Function.IsPeriodicPt (zmodDiagShift a) j (diagRep a hj1 hj2) :=
      (hper j).mpr (Or.inr ⟨rfl, h2j⟩)
    apply le_antisymm (hjper.minimalPeriod_le hj1)
    by_contra! hlt
    have hmpos : 0 < Function.minimalPeriod (zmodDiagShift a) (diagRep a hj1 hj2) :=
      Function.minimalPeriod_pos_of_mem_periodicPts
        ((zmodDiagShift a).injective.mem_periodicPts _)
    have hmper := (hper _).mp (Function.isPeriodicPt_minimalPeriod (zmodDiagShift a)
      (diagRep a hj1 hj2))
    rcases hmper with hm0 | ⟨hmj, _⟩
    · rw [ZMod.natCast_eq_zero_iff] at hm0
      exact Nat.not_dvd_of_pos_of_lt hmpos (lt_trans hlt hja) hm0
    · have hv := congrArg ZMod.val hmj
      rw [ZMod.val_natCast_of_lt (lt_trans hlt hja), ZMod.val_natCast_of_lt hja] at hv
      exact hlt.ne hv
  · simp only [h2j, ↓reduceIte]
    have hper' : ∀ k : ℕ, Function.IsPeriodicPt (zmodDiagShift a) k (diagRep a hj1 hj2) ↔
        a ∣ k := fun k ↦ by
      rw [hper, or_iff_left (fun ⟨_, h⟩ ↦ h2j h), ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_antisymm ((hper' a).mpr dvd_rfl).minimalPeriod_dvd
      ((hper' _).mp (Function.isPeriodicPt_minimalPeriod _ _))

private theorem permCycleCount_zmodDiagShift {a L : ℕ} (ha : 0 < a) (hL : 0 < L) :
    permCycleCount (zmodDiagShift a) L =
      (if a = L then (L - 1) / 2 else 0) + (if a = 2 * L then 1 else 0) := by
  classical
  rw [permCycleCount_def]
  let e := permCycleZModDiagShiftEquiv ha
  have hlen : ∀ j : { j : ℕ // j ∈ Finset.Icc 1 (a / 2) },
      cycleLength (zmodDiagShift a) (e j) = if 2 * j.1 = a then j.1 else a := fun j ↦ by
    change cycleLength (zmodDiagShift a) (Quotient.mk _ (diagRep a _ _)) = _
    rw [cycleLength_mk]
    exact cycleLength_diagRep ha (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2
  let s := (Finset.Icc 1 (a / 2)).filter fun j : ℕ ↦ (if 2 * j = a then j else a) = L
  let eSub : { c : PermCycle (zmodDiagShift a) // cycleLength (zmodDiagShift a) c = L } ≃ s :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨(e.symm c).1, Finset.mem_filter.mpr ⟨(e.symm c).2, by
        have h := hlen (e.symm c)
        rw [e.apply_symm_apply, hc] at h
        exact h.symm⟩⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨e ⟨j, (Finset.mem_filter.mp hj).1⟩,
        (hlen _).trans (Finset.mem_filter.mp hj).2⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (e.apply_symm_apply c)
      right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext <| by
        dsimp only
        exact congrArg Subtype.val
          (e.symm_apply_apply ⟨j, (Finset.mem_filter.mp hj).1⟩) }
  have hcard : Nat.card { c : PermCycle (zmodDiagShift a) //
      cycleLength (zmodDiagShift a) c = L } = s.card := by
    rw [Nat.card_congr eSub, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard]
  by_cases haL : a = L
  · subst haL
    have ha2L : a ≠ 2 * a := by omega
    simp only [↓reduceIte, ha2L, add_zero]
    have hfilt : s = Finset.Icc 1 ((a - 1) / 2) := by
      ext j
      simp only [s, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hj1, hj2⟩, hcond⟩
        refine ⟨hj1, ?_⟩
        by_cases h2j : 2 * j = a <;> simp [h2j] at hcond <;> omega
      · rintro ⟨hj1, hj2⟩
        have h2j : 2 * j ≠ a := by omega
        exact ⟨⟨hj1, by omega⟩, by simp [h2j]⟩
    rw [hfilt, Nat.card_Icc]
    omega
  · by_cases ha2L : a = 2 * L
    · subst ha2L
      have hne : 2 * L ≠ L := by omega
      simp only [hne, ↓reduceIte, zero_add]
      have hfilt : s = {L} := by
        ext j
        simp only [s, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, _⟩, hcond⟩
          by_cases h2j : 2 * j = 2 * L
          · omega
          · simp [h2j, hne] at hcond
        · rintro rfl
          exact ⟨⟨hL, by omega⟩, by simp⟩
      rw [hfilt, Finset.card_singleton]
    · simp only [haL, ↓reduceIte, ha2L, add_zero]
      have hfilt : s = ∅ := by
        ext j
        simp only [s, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        intro _ hcond
        by_cases h2j : 2 * j = a
        · simp [h2j] at hcond; omega
        · simp [h2j, haL] at hcond
      rw [hfilt, Finset.card_empty]

private def pairCycleProjMap {α : Type*} (σ : Equiv.Perm α) (p : OffDiagPair α) :
    Sym2 (PermCycle σ) :=
  p.1.map (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))

private theorem pairCycleProjMap_sym2Perm {α : Type*} (σ : Equiv.Perm α) (p : OffDiagPair α) :
    pairCycleProjMap σ (sym2Perm σ p) = pairCycleProjMap σ p := by
  simp only [pairCycleProjMap, sym2Perm_apply_coe, Sym2.map_map]
  refine Sym2.map_congr fun x _ ↦ ?_
  exact Quotient.sound ⟨(-1 : ℤ), by simp⟩

private def offDiagPairCongr {α β : Type*} (e : α ≃ β) :
    OffDiagPair α ≃ OffDiagPair β where
  toFun p := ⟨p.1.map e, by rw [Sym2.isDiag_map e.injective]; exact p.2⟩
  invFun q := ⟨q.1.map e.symm, by rw [Sym2.isDiag_map e.symm.injective]; exact q.2⟩
  left_inv p := by ext1; simp [Sym2.map_map]
  right_inv q := by ext1; simp [Sym2.map_map]

private theorem offDiagPairCongr_conj {α β : Type*} {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    (e : α ≃ β) (he : ∀ x, e (σ x) = τ (e x)) (p : OffDiagPair α) :
    offDiagPairCongr e (sym2Perm σ p) = sym2Perm τ (offDiagPairCongr e p) := by
  ext1
  change (p.1.map σ).map e = (p.1.map e).map τ
  simp only [Sym2.map_map]
  exact Sym2.map_congr fun x _ ↦ he x

private noncomputable def diagFiberEquivOffDiag {α : Type*} (σ : Equiv.Perm α)
    (c : PermCycle σ) :
    OffDiagPair (CycleFiber σ c) ≃ { p : OffDiagPair α // pairCycleProjMap σ p = Sym2.diag c } :=
  let φ : OffDiagPair (CycleFiber σ c) →
      { p : OffDiagPair α // pairCycleProjMap σ p = Sym2.diag c } :=
    fun q ↦ ⟨⟨q.1.map Subtype.val, by
      rw [Sym2.isDiag_map Subtype.val_injective]
      exact q.2⟩, by
      rcases q with ⟨z, hz⟩
      rcases z with ⟨x, y⟩
      change s(Quotient.mk _ x.1, Quotient.mk _ y.1) = s(c, c)
      rw [x.2, y.2]⟩
  Equiv.ofBijective φ
    (by
      constructor
      · intro q₁ q₂ hq
        ext1
        exact Sym2.map.injective Subtype.val_injective (congrArg (fun p ↦ p.1.1) hq)
      · rintro ⟨⟨z, hz⟩, hdiag⟩
        rcases z with ⟨x, y⟩
        have hmk : s(Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x,
            Quotient.mk (Equiv.Perm.SameCycle.setoid σ) y) = s(c, c) := hdiag
        rw [Sym2.eq_iff] at hmk
        have hxy : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x = c ∧
            Quotient.mk (Equiv.Perm.SameCycle.setoid σ) y = c := by
          rcases hmk with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> exact ⟨hx, hy⟩
        refine ⟨⟨s(⟨x, hxy.1⟩, ⟨y, hxy.2⟩), ?_⟩, rfl⟩
        simpa [Sym2.mk_isDiag_iff, Subtype.ext_iff] using hz)

private theorem diagFiberEquivOffDiag_conj {α : Type*} (σ : Equiv.Perm α) (c : PermCycle σ)
    (q : OffDiagPair (CycleFiber σ c)) :
    (diagFiberEquivOffDiag σ c (sym2Perm (fiberPerm σ c) q)).1.1 =
      (sym2Perm σ (diagFiberEquivOffDiag σ c q).1).1 := by
  change (sym2Perm (fiberPerm σ c) q).1.map Subtype.val =
    (q.1.map Subtype.val).map σ
  simp only [sym2Perm_apply_coe, Sym2.map_map]
  exact Sym2.map_congr fun x _ ↦ fiberPerm_apply_coe σ c x

private noncomputable def offDiagFiberEquivProd {α : Type*} (σ : Equiv.Perm α)
    {c₁ c₂ : PermCycle σ} (hne : c₁ ≠ c₂) :
    CycleFiber σ c₁ × CycleFiber σ c₂ ≃
      { p : OffDiagPair α // pairCycleProjMap σ p = s(c₁, c₂) } :=
  let φ : CycleFiber σ c₁ × CycleFiber σ c₂ →
      { p : OffDiagPair α // pairCycleProjMap σ p = s(c₁, c₂) } :=
    fun ⟨x, y⟩ ↦ ⟨⟨s(x.1, y.1), by
      rw [Sym2.mk_isDiag_iff]
      intro hxy
      exact hne (x.2.symm.trans ((congrArg (Quotient.mk _) hxy).trans y.2))⟩, by
      change s(Quotient.mk _ x.1, Quotient.mk _ y.1) = s(c₁, c₂)
      rw [x.2, y.2]⟩
  Equiv.ofBijective φ
    (by
      constructor
      · intro p₁ p₂ hp
        have hp' := congrArg (fun p ↦ p.1.1) hp
        change s(p₁.1.1, p₁.2.1) = s(p₂.1.1, p₂.2.1) at hp'
        rw [Sym2.eq_iff] at hp'
        rcases hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
        · exfalso
          exact hne (p₁.1.2.symm.trans ((congrArg (Quotient.mk _) h1).trans p₂.2.2))
      · rintro ⟨⟨z, hz⟩, hs⟩
        rcases z with ⟨x, y⟩
        have hmk : s(Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x,
            Quotient.mk (Equiv.Perm.SameCycle.setoid σ) y) = s(c₁, c₂) := hs
        rw [Sym2.eq_iff] at hmk
        rcases hmk with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
        · refine ⟨(⟨y, hy⟩, ⟨x, hx⟩), ?_⟩
          ext1
          ext1
          exact Sym2.eq_swap)

private noncomputable def offDiagPairBoolEquiv {A : Type*} [DecidableEq A] :
    OffDiagPair A × Bool ≃ { p : A × A // p.1 ≠ p.2 } where
  toFun ub :=
    let u := ub.1
    have hne : u.1.out.1 ≠ u.1.out.2 := by
      have hdiag := u.2
      rw [← u.1.out_eq, Sym2.mk_isDiag_iff] at hdiag
      exact hdiag
    if ub.2 then ⟨(u.1.out.2, u.1.out.1), hne.symm⟩ else ⟨u.1.out, hne⟩
  invFun p :=
    let u : OffDiagPair A := ⟨s(p.1.1, p.1.2), by
      rw [Sym2.mk_isDiag_iff]
      exact p.2⟩
    ⟨u, decide (u.1.out ≠ p.1)⟩
  left_inv ub := by
    rcases ub with ⟨u, b⟩
    have hne : u.1.out.1 ≠ u.1.out.2 := by
      have hdiag := u.2
      rw [← u.1.out_eq, Sym2.mk_isDiag_iff] at hdiag
      exact hdiag
    cases b <;> dsimp only
    · simp [u.1.out_eq]
    · have hne2 : (u.1.out.2, u.1.out.1) ≠ u.1.out :=
        fun h ↦ hne (congrArg Prod.fst h).symm
      have hs : s(u.1.out.2, u.1.out.1) = u.1 := Sym2.eq_swap.trans u.1.out_eq
      exact Prod.ext (Subtype.ext hs) (by simp [hs, hne2.symm])
  right_inv p := by
    rcases p with ⟨⟨x, y⟩, hne⟩
    dsimp only
    have hout : s((s(x, y) : Sym2 A).out.1, (s(x, y) : Sym2 A).out.2) = s(x, y) := Quot.out_eq _
    rw [Sym2.eq_iff] at hout
    rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have heq : (s(x, y) : Sym2 A).out = (x, y) := Prod.ext h1 h2
      simp [heq]
    · have heq : (s(x, y) : Sym2 A).out = (y, x) := Prod.ext h1 h2
      have hne' : (y, x) ≠ (x, y) := fun h ↦ hne (congrArg Prod.fst h).symm
      simp [heq, hne']

/-- Exact cycle-count formula for the permutation `sym2Perm σ` induced on `OffDiagPair α`
for any permutation `σ` on a finite type `α` and any `0 < L`. -/
theorem permCycleCount_sym2Perm {α : Type*} [Finite α] (σ : Equiv.Perm α) {L : ℕ}
    (hL : 0 < L) :
    permCycleCount (sym2Perm σ) L =
      permCycleCount σ L * ((L - 1) / 2) +
        permCycleCount σ (2 * L) +
        (permCycleCount σ L).choose 2 * L +
        ∑ a ∈ Finset.Ico 1 (L + 1),
          ∑ b ∈ Finset.Ico (a + 1) (L + 1),
            if Nat.lcm a b = L then
              permCycleCount σ a * permCycleCount σ b * Nat.gcd a b
            else 0 := by
  classical
  let A := PermCycle σ
  let len : A → ℕ := cycleLength σ
  have : Fintype A := Fintype.ofFinite A
  have : Finite (Sym2 A) := Sym2.finite_sym2_iff.mpr inferInstance
  have : Fintype (OffDiagPair A) := Fintype.ofFinite (OffDiagPair A)
  have hcount : ∀ m : ℕ, permCycleCount σ m = (Finset.univ.filter fun c : A ↦ len c = m).card :=
    fun m ↦ by rw [permCycleCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let Q := pairCycleProjMap σ
  have hQ : ∀ p, Q (sym2Perm σ p) = Q p := pairCycleProjMap_sym2Perm σ
  let Qbar : PermCycle (sym2Perm σ) → Sym2 A :=
    fun c ↦ Quotient.liftOn c Q (fun _ _ h ↦ invariant_of_step hQ h)
  let C_L := { c : PermCycle (sym2Perm σ) // cycleLength (sym2Perm σ) c = L }
  let C_diag := { c : PermCycle (sym2Perm σ) // (Qbar c).IsDiag ∧ cycleLength (sym2Perm σ) c = L }
  let C_off := { c : PermCycle (sym2Perm σ) //
    ¬ (Qbar c).IsDiag ∧ cycleLength (sym2Perm σ) c = L }
  have eSplit : C_L ≃ C_diag ⊕ C_off :=
    { toFun := fun ⟨c, hc⟩ ↦
        if h : (Qbar c).IsDiag then Sum.inl ⟨c, h, hc⟩ else Sum.inr ⟨c, h, hc⟩
      invFun := Sum.elim (fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩) (fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩)
      left_inv := fun ⟨c, hc⟩ ↦ by by_cases h : (Qbar c).IsDiag <;> simp [h]
      right_inv := fun x ↦ by rcases x with ⟨c, h, hc⟩ | ⟨c, h, hc⟩ <;> simp [h] }
  have eDiagSigma : C_diag ≃
      Σ c₀ : A, { c : PermCycle (sym2Perm σ) // Qbar c = Sym2.diag c₀ ∧
        cycleLength (sym2Perm σ) c = L } :=
    { toFun := fun ⟨c, hd, hc⟩ ↦ ⟨(Qbar c).diagElem hd, ⟨c, (Sym2.diag_diagElem hd).symm, hc⟩⟩
      invFun := fun ⟨c₀, ⟨c, hc0, hc⟩⟩ ↦ ⟨c, hc0 ▸ Sym2.diag_isDiag c₀, hc⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨c₀, ⟨c, hc0, hc⟩⟩ ↦ by
        have h1 : (Qbar c).diagElem (hc0 ▸ Sym2.diag_isDiag c₀) = c₀ :=
          Sym2.diag_injective ((Sym2.diag_diagElem _).trans hc0)
        refine Sigma.ext h1 ((Subtype.heq_iff_coe_eq fun x ↦ ?_).mpr rfl)
        dsimp only
        rw [h1] }
  have eOffSigma : C_off ≃
      Σ u : OffDiagPair A, { c : PermCycle (sym2Perm σ) // Qbar c = u.1 ∧
        cycleLength (sym2Perm σ) c = L } :=
    { toFun := fun ⟨c, hnd, hc⟩ ↦ ⟨⟨Qbar c, hnd⟩, ⟨c, rfl, hc⟩⟩
      invFun := fun ⟨u, ⟨c, hu, hc⟩⟩ ↦ ⟨c, hu ▸ u.2, hc⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨u, ⟨c, hu, _⟩⟩ ↦ by
        have h1 : (⟨Qbar c, hu ▸ u.2⟩ : OffDiagPair A) = u := Subtype.ext hu
        exact Sigma.ext h1 (by rw [Subtype.ext_iff] at h1; cases u; cases h1; rfl) }
  have hdiagTerm : Nat.card C_diag =
      permCycleCount σ L * ((L - 1) / 2) + permCycleCount σ (2 * L) := by
    rw [Nat.card_congr eDiagSigma, Nat.card_sigma]
    have hfib : ∀ c₀ : A,
        Nat.card { c : PermCycle (sym2Perm σ) // Qbar c = Sym2.diag c₀ ∧
          cycleLength (sym2Perm σ) c = L } =
          (if len c₀ = L then (L - 1) / 2 else 0) + (if len c₀ = 2 * L then 1 else 0) := by
      intro c₀
      have hP : ∀ p, Q (sym2Perm σ p) = Sym2.diag c₀ ↔ Q p = Sym2.diag c₀ :=
        fun p ↦ by rw [hQ]
      rw [card_fiber_permCycleCount_eq (sym2Perm σ) Q hQ (Sym2.diag c₀) L hP]
      let eZ : OffDiagPair (ZMod (len c₀)) ≃
          { p : OffDiagPair α // Q p = Sym2.diag c₀ } :=
        (offDiagPairCongr (cycleZModEquiv σ c₀)).trans (diagFiberEquivOffDiag σ c₀)
      have heZ : ∀ q, eZ (zmodDiagShift (len c₀) q) =
          (sym2Perm σ).subtypePerm hP (eZ q) := fun q ↦ by
        ext1
        ext1
        have hconj := offDiagPairCongr_conj (σ := Equiv.addRight (1 : ZMod (len c₀)))
          (cycleZModEquiv σ c₀) (cycleZModEquiv_add_one σ c₀) q
        change (diagFiberEquivOffDiag σ c₀
          (offDiagPairCongr (cycleZModEquiv σ c₀)
            (sym2Perm (Equiv.addRight (1 : ZMod (len c₀))) q))).1.1 =
          (sym2Perm σ (diagFiberEquivOffDiag σ c₀
            (offDiagPairCongr (cycleZModEquiv σ c₀) q)).1).1
        rw [hconj, diagFiberEquivOffDiag_conj]
      rw [← permCycleCount_eq_of_conj eZ heZ L]
      exact permCycleCount_zmodDiagShift (cycleLength_pos σ c₀) hL
    simp only [hfib, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcount L, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul, mul_one, hcount (2 * L)]
  have hoffTerm : Nat.card C_off =
      (permCycleCount σ L).choose 2 * L +
        ∑ a ∈ Finset.Ico 1 (L + 1),
          ∑ b ∈ Finset.Ico (a + 1) (L + 1),
            if Nat.lcm a b = L then
              permCycleCount σ a * permCycleCount σ b * Nat.gcd a b
            else 0 := by
    let g : A → A → ℕ :=
      fun c₁ c₂ ↦ if Nat.lcm (len c₁) (len c₂) = L then Nat.gcd (len c₁) (len c₂) else 0
    have hg_symm : ∀ c₁ c₂, g c₁ c₂ = g c₂ c₁ := fun c₁ c₂ ↦ by
      simp only [g, Nat.lcm_comm, Nat.gcd_comm]
    have hfib : ∀ u : OffDiagPair A,
        Nat.card { c : PermCycle (sym2Perm σ) // Qbar c = u.1 ∧
          cycleLength (sym2Perm σ) c = L } = g u.1.out.1 u.1.out.2 := by
      intro u
      have hP : ∀ p, Q (sym2Perm σ p) = u.1 ↔ Q p = u.1 := fun p ↦ by rw [hQ]
      rw [card_fiber_permCycleCount_eq (sym2Perm σ) Q hQ u.1 L hP]
      have hne : u.1.out.1 ≠ u.1.out.2 := by
        have hdiag := u.2
        rw [← u.1.out_eq, Sym2.mk_isDiag_iff] at hdiag
        exact hdiag
      let c₁ := u.1.out.1
      let c₂ := u.1.out.2
      let eProd : ZMod (len c₁) × ZMod (len c₂) ≃
          { p : OffDiagPair α // Q p = u.1 } :=
        (Equiv.prodCongr (cycleZModEquiv σ c₁) (cycleZModEquiv σ c₂)).trans
          ((offDiagFiberEquivProd σ hne).trans
            (Equiv.subtypeEquivRight fun p ↦ by
              change Q p = s(u.1.out.1, u.1.out.2) ↔ Q p = u.1
              rw [show s(u.1.out.1, u.1.out.2) = u.1 from u.1.out_eq]))
      have heProd : ∀ z, eProd (zmodProdShift (len c₁) (len c₂) z) =
          (sym2Perm σ).subtypePerm hP (eProd z) := fun ⟨i, j⟩ ↦ by
        ext1
        ext1
        change s((cycleZModEquiv σ c₁ (i + 1)).1, (cycleZModEquiv σ c₂ (j + 1)).1) =
          Sym2.map σ s((cycleZModEquiv σ c₁ i).1, (cycleZModEquiv σ c₂ j).1)
        rw [cycleZModEquiv_add_one, cycleZModEquiv_add_one]
        rfl
      rw [← permCycleCount_eq_of_conj eProd heProd L]
      exact permCycleCount_zmodProdShift (cycleLength_pos σ c₁) (cycleLength_pos σ c₂)
    have hsum_off : 2 * Nat.card C_off =
        ∑ p ∈ (Finset.univ : Finset A).offDiag, g p.1 p.2 := by
      rw [Nat.card_congr eOffSigma, Nat.card_sigma]
      simp_rw [hfib]
      have h2 : 2 * ∑ u : OffDiagPair A, g u.1.out.1 u.1.out.2 =
          ∑ ub : OffDiagPair A × Bool,
            g (offDiagPairBoolEquiv ub).1.1 (offDiagPairBoolEquiv ub).1.2 := by
        rw [Fintype.sum_prod_type, two_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Fintype.sum_bool]
        dsimp only [offDiagPairBoolEquiv]
        simp [hg_symm u.1.out.2 u.1.out.1]
      rw [h2, Fintype.sum_equiv offDiagPairBoolEquiv _
        (fun p : { p : A × A // p.1 ≠ p.2 } ↦ g p.1.1 p.1.2) (fun _ ↦ rfl)]
      let eOff : { p : A × A // p.1 ≠ p.2 } ≃ (Finset.univ : Finset A).offDiag :=
        Equiv.subtypeEquivRight fun p ↦ by simp [Finset.mem_offDiag]
      exact (Fintype.sum_equiv eOff (fun p : { p : A × A // p.1 ≠ p.2 } ↦ g p.1.1 p.1.2)
        (fun p : (Finset.univ : Finset A).offDiag ↦ g p.1.1 p.1.2) (fun _ ↦ rfl)).trans
        (Finset.sum_coe_sort (Finset.univ : Finset A).offDiag (fun p ↦ g p.1 p.2))
    have hsplit_off : ∑ p ∈ (Finset.univ : Finset A).offDiag, g p.1 p.2 =
        (∑ p ∈ (Finset.univ : Finset A).offDiag,
          if len p.1 = len p.2 then g p.1 p.2 else 0) +
        (∑ p ∈ (Finset.univ : Finset A).offDiag,
          if len p.1 < len p.2 then g p.1 p.2 else 0) +
        (∑ p ∈ (Finset.univ : Finset A).offDiag,
          if len p.2 < len p.1 then g p.1 p.2 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases lt_trichotomy (len p.1) (len p.2) with hlt | heq | hgt
      · simp [hlt, hlt.ne, hlt.not_gt]
      · simp [heq]
      · simp [hgt, hgt.ne', hgt.not_gt]
    have hdiag_same : (∑ p ∈ (Finset.univ : Finset A).offDiag,
        if len p.1 = len p.2 then g p.1 p.2 else 0) =
        2 * ((permCycleCount σ L).choose 2 * L) := by
      have hterm : ∀ p ∈ (Finset.univ : Finset A).offDiag,
          (if len p.1 = len p.2 then g p.1 p.2 else 0) =
            if len p.1 = L ∧ len p.2 = L then L else 0 := fun p _ ↦ by
        by_cases heq : len p.1 = len p.2
        · simp only [heq, ↓reduceIte, g, Nat.lcm_self, Nat.gcd_self]
          by_cases h1 : len p.2 = L <;> simp [h1]
        · simp only [heq, ↓reduceIte]
          split_ifs with h
          · exact (heq (h.1.trans h.2.symm)).elim
          · rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset A).offDiag.filter (fun p ↦ len p.1 = L ∧ len p.2 = L) =
          (Finset.univ.filter fun c : A ↦ len c = L).offDiag := by
        ext p
        simp [Finset.mem_offDiag, and_comm, and_assoc]
      rw [hfilt, Finset.sum_const, smul_eq_mul, Finset.offDiag_card, ← hcount L]
      set n := permCycleCount σ L
      have hmul_sub : n * n - n = n * (n - 1) := by rw [Nat.mul_sub_one]
      have hdvd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
      rw [hmul_sub, Nat.choose_two_right, mul_assoc, ← mul_assoc 2,
        Nat.mul_div_cancel' hdvd, mul_assoc]
    have hlt_symm : (∑ p ∈ (Finset.univ : Finset A).offDiag,
        if len p.2 < len p.1 then g p.1 p.2 else 0) =
        ∑ p ∈ (Finset.univ : Finset A).offDiag,
          if len p.1 < len p.2 then g p.1 p.2 else 0 := by
      refine Finset.sum_equiv (Equiv.prodComm A A) (fun p ↦ by simp [Finset.mem_offDiag, ne_comm])
        (fun p _ ↦ ?_)
      simp [hg_symm p.2 p.1]
    have hlt_sum : (∑ p ∈ (Finset.univ : Finset A).offDiag,
        if len p.1 < len p.2 then g p.1 p.2 else 0) =
        ∑ a ∈ Finset.Ico 1 (L + 1),
          ∑ b ∈ Finset.Ico (a + 1) (L + 1),
            if Nat.lcm a b = L then
              permCycleCount σ a * permCycleCount σ b * Nat.gcd a b
            else 0 := by
      let S : Finset (A × A) := (Finset.univ : Finset (A × A)).filter
        fun p ↦ len p.1 < len p.2 ∧ Nat.lcm (len p.1) (len p.2) = L
      let T : Finset (ℕ × ℕ) := ((Finset.Ico 1 (L + 1)) ×ˢ (Finset.Ico 1 (L + 1))).filter
        fun ab ↦ ab.1 < ab.2 ∧ Nat.lcm ab.1 ab.2 = L
      have hS : (∑ p ∈ (Finset.univ : Finset A).offDiag,
          if len p.1 < len p.2 then g p.1 p.2 else 0) =
          ∑ p ∈ S, Nat.gcd (len p.1) (len p.2) := by
        calc
          (∑ p ∈ (Finset.univ : Finset A).offDiag,
              if len p.1 < len p.2 then g p.1 p.2 else 0) =
            ∑ p ∈ (Finset.univ : Finset (A × A)),
              if len p.1 < len p.2 then g p.1 p.2 else 0 := by
              refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
              simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, not_not] at hp
              simp [hp]
          _ = ∑ p ∈ (Finset.univ : Finset (A × A)),
              if len p.1 < len p.2 ∧ Nat.lcm (len p.1) (len p.2) = L then
                Nat.gcd (len p.1) (len p.2) else 0 := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              dsimp only [g]
              split_ifs <;> simp_all
          _ = ∑ p ∈ S, Nat.gcd (len p.1) (len p.2) := by
              rw [← Finset.sum_filter]
      have hmaps : ∀ p ∈ S, (len p.1, len p.2) ∈ T := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨_, hlt, hlcm⟩
        have ha1 : 1 ≤ len p.1 := cycleLength_pos σ p.1
        have hbL : len p.2 ≤ L := Nat.le_of_dvd hL (hlcm ▸ Nat.dvd_lcm_right _ _)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hlt, hlcm⟩ <;>
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [hS, ← Finset.sum_fiberwise_of_maps_to hmaps (fun p : A × A ↦ Nat.gcd (len p.1) (len p.2))]
      have hfibT : ∀ ab ∈ T,
          (∑ p ∈ S with (len p.1, len p.2) = ab, Nat.gcd (len p.1) (len p.2)) =
            permCycleCount σ ab.1 * permCycleCount σ ab.2 * Nat.gcd ab.1 ab.2 := by
        intro ab hab
        rcases Finset.mem_filter.mp hab with ⟨_, hlt, hlcm⟩
        have hsf : S.filter (fun p ↦ (len p.1, len p.2) = ab) =
            (Finset.univ.filter fun c : A ↦ len c = ab.1) ×ˢ
              (Finset.univ.filter fun c : A ↦ len c = ab.2) := by
          ext p
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            Prod.ext_iff]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ h2 ▸ hlt, h1 ▸ h2 ▸ hlcm⟩, h1, h2⟩
        rw [hsf]
        have hcon : ∑ p ∈ (Finset.univ.filter fun c : A ↦ len c = ab.1) ×ˢ
            (Finset.univ.filter fun c : A ↦ len c = ab.2), Nat.gcd (len p.1) (len p.2) =
            ∑ _p ∈ (Finset.univ.filter fun c : A ↦ len c = ab.1) ×ˢ
              (Finset.univ.filter fun c : A ↦ len c = ab.2), Nat.gcd ab.1 ab.2 :=
          Finset.sum_congr rfl fun p hp ↦ by
            rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
            rw [(Finset.mem_filter.mp hp1).2, (Finset.mem_filter.mp hp2).2]
        rw [hcon, Finset.sum_const, Finset.card_product, smul_eq_mul, hcount ab.1, hcount ab.2]
      rw [Finset.sum_congr rfl hfibT]
      dsimp only [T]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left (Nat.succ_pos a))]
      · refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hab : a < b := (Finset.mem_Ico.mp hb).1
        simp [hab]
      · intro b hb1 hb2
        rw [Finset.mem_Ico] at hb1 hb2
        have hnot : ¬ a < b := by omega
        simp [hnot]
    rw [hsplit_off, hdiag_same, hlt_symm, hlt_sum] at hsum_off
    omega
  rw [permCycleCount_def, Nat.card_congr eSplit, Nat.card_sum, hdiagTerm, hoffTerm]
  rw [← add_assoc]

/-- Cycle count of `sym2Perm σ` at any positive length `L` when `σ` consists of a single
`q`-cycle. -/
theorem permCycleCount_sym2Perm_of_singleCycle_eq {α : Type*} [Finite α]
    (σ : Equiv.Perm α) {q L : ℕ} (hq : permCycleCount σ q = 1)
    (hother : ∀ a ≠ q, permCycleCount σ a = 0) (hL : 0 < L) :
    permCycleCount (sym2Perm σ) L =
      (if L = q then (q - 1) / 2 else 0) + (if 2 * L = q then 1 else 0) := by
  have hcount : ∀ m : ℕ, permCycleCount σ m = if m = q then 1 else 0 := fun m ↦ by
    by_cases hm : m = q
    · simp [hm, hq]
    · simp [hm, hother m hm]
  rw [permCycleCount_sym2Perm σ hL]
  have hterm3 : (permCycleCount σ L).choose 2 * L = 0 := by
    rw [hcount L]
    split_ifs <;> simp
  have hterm4 : (∑ a ∈ Finset.Ico 1 (L + 1), ∑ b ∈ Finset.Ico (a + 1) (L + 1),
      if Nat.lcm a b = L then permCycleCount σ a * permCycleCount σ b * Nat.gcd a b
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_Ico] at hb
    rw [hcount a, hcount b]
    split_ifs <;> try rfl
    · exfalso; omega
    · simp
    · simp
    · simp
  rw [hterm3, hterm4, add_zero, add_zero, hcount L, hcount (2 * L)]
  split_ifs <;> simp <;> omega

/-- Single-cycle corollary when `3 ≤ q`: `sym2Perm σ` has `(q - 1) / 2` cycles of length `q`,
and its maximum terminal cycle length is `q`. -/
theorem permCycleCount_sym2Perm_of_singleCycle {α : Type*} [Finite α]
    (σ : Equiv.Perm α) {q : ℕ} (hq3 : 3 ≤ q) (hq : permCycleCount σ q = 1)
    (hother : ∀ a ≠ q, permCycleCount σ a = 0) :
    permCycleCount (sym2Perm σ) q = (q - 1) / 2 ∧
      maxTerminalCycleLen (sym2Perm σ : OffDiagPair α → OffDiagPair α) = q := by
  have hqpos : 0 < q := by omega
  have hcnt : permCycleCount (sym2Perm σ) q = (q - 1) / 2 := by
    rw [permCycleCount_sym2Perm_of_singleCycle_eq σ hq hother hqpos]
    have h2q : 2 * q ≠ q := by omega
    simp [h2q]
  refine ⟨hcnt, le_antisymm ?_ ?_⟩
  · rw [maxTerminalCycleLen_def]
    by_cases hne : { L : ℕ | 0 < terminalCycleCount (sym2Perm σ : _) L }.Nonempty
    · refine csSup_le hne fun L hL ↦ ?_
      rw [Set.mem_ofPred_eq, terminalCycleCount_perm] at hL
      have hLpos : 0 < L := by
        rw [permCycleCount_def, Nat.card_pos_iff] at hL
        obtain ⟨⟨c, rfl⟩⟩ := hL.1
        exact cycleLength_pos (sym2Perm σ) c
      rw [permCycleCount_sym2Perm_of_singleCycle_eq σ hq hother hLpos] at hL
      by_cases hLq : L = q
      · exact hLq.le
      · by_cases h2L : 2 * L = q
        · omega
        · simp [hLq, h2L] at hL
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  · refine le_maxTerminalCycleLen (sym2Perm σ : _) ?_
    rw [terminalCycleCount_perm, hcnt]
    omega

/-- Single-cycle corollary when `q = 2`: `sym2Perm σ` has `1` fixed point (cycle of length `1`),
and its maximum terminal cycle length is `1`. -/
theorem permCycleCount_sym2Perm_of_twoCycle {α : Type*} [Finite α]
    (σ : Equiv.Perm α) (hq : permCycleCount σ 2 = 1)
    (hother : ∀ a ≠ 2, permCycleCount σ a = 0) :
    permCycleCount (sym2Perm σ) 1 = 1 ∧
      maxTerminalCycleLen (sym2Perm σ : OffDiagPair α → OffDiagPair α) = 1 := by
  have hcnt : permCycleCount (sym2Perm σ) 1 = 1 := by
    rw [permCycleCount_sym2Perm_of_singleCycle_eq σ hq hother Nat.one_pos]
    simp
  refine ⟨hcnt, le_antisymm ?_ ?_⟩
  · rw [maxTerminalCycleLen_def]
    by_cases hne : { L : ℕ | 0 < terminalCycleCount (sym2Perm σ : _) L }.Nonempty
    · refine csSup_le hne fun L hL ↦ ?_
      rw [Set.mem_ofPred_eq, terminalCycleCount_perm] at hL
      have hLpos : 0 < L := by
        rw [permCycleCount_def, Nat.card_pos_iff] at hL
        obtain ⟨⟨c, rfl⟩⟩ := hL.1
        exact cycleLength_pos (sym2Perm σ) c
      rw [permCycleCount_sym2Perm_of_singleCycle_eq σ hq hother hLpos] at hL
      by_cases h2L : 2 * L = 2
      · omega
      · by_cases hL2 : L = 2 <;> simp [hL2, h2L] at hL
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp
  · refine le_maxTerminalCycleLen (sym2Perm σ : _) ?_
    rw [terminalCycleCount_perm, hcnt]
    exact Nat.one_pos

end

end Papers.arxiv_2606_20439
