module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven E. Landsburg, "Some Integer Sequences Arising From Game Theory", arXiv:2607.17102v1 (2026),
https://arxiv.org/abs/2607.17102. Original paper copyright (c) 2026 Steven E. Landsburg, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_17102/README.md. -/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma

/-!
# Simple Protocols and Core Definitions (`arXiv:2607.17102v1`, Section 1)

Core definitions for simple two-player protocols and $t$-numbers from Section 1 of Steven E.
Landsburg, *Some Integer Sequences Arising From Game Theory* (`arXiv:2607.17102v1`).

## Main declarations

- `Papers.«arxiv-2607.17102».ProtocolSymbol`: stage turn symbols `.A`, `.B`, and `.AB`, with `hasA`,
  `hasB`, and `swap` operations.
- `Papers.«arxiv-2607.17102».IsNoAdjacentSolo`: predicate forbidding consecutive `.A`s or `.B`s.
- `Papers.«arxiv-2607.17102».countA`, `Papers.«arxiv-2607.17102».countB`: move counts for Alice and
  Bob.
- `Papers.«arxiv-2607.17102».IsSimpleProtocol`, `Papers.«arxiv-2607.17102».SimpleProtocol`: simple
  `(i, j)`-protocols and their canonical `Fintype` instance.
- `Papers.«arxiv-2607.17102».tNum`, `Papers.«arxiv-2607.17102».tNumInt`: combinatorial $t$-numbers
  and their
  integer-indexed extension.

## Source correspondence

All references point to `vercounts-arxiv.tex`:
- Section 1, Definition 1.1 (`lines 91–96`): `ProtocolSymbol`, `IsNoAdjacentSolo`, `countA`,
  `countB`, `IsSimpleProtocol`, `SimpleProtocol`.
- Section 1, Definition 1.2 (`lines 99–100`): `tNum`, `tNumInt`.
-/

@[expose] public section

namespace Papers.arxiv_2607_17102

/-! ### Protocol symbols, simple protocols, and finiteness -/

/-- Symbol representing the action at a single stage of a simple two-player protocol:
`.A` for a solo move by Alice, `.B` for a solo move by Bob, and `.AB` for a simultaneous move. -/
inductive ProtocolSymbol : Type | A | B | AB deriving DecidableEq, Repr

/-- Canonical finite enumeration of `ProtocolSymbol`. -/
instance instFintypeProtocolSymbol : Fintype ProtocolSymbol where
  elems := {.A, .B, .AB}
  complete x := by cases x <;> simp

@[simp] theorem card_protocolSymbol : Fintype.card ProtocolSymbol = 3 := rfl

/-- Whether Alice moves during the given protocol stage symbol. -/
def ProtocolSymbol.hasA : ProtocolSymbol → Bool | .A => true | .B => false | .AB => true

/-- Unfolding equation for `ProtocolSymbol.hasA`. -/
theorem ProtocolSymbol.hasA_def (s : ProtocolSymbol) :
    s.hasA = match s with | .A => true | .B => false | .AB => true := rfl

@[simp] theorem ProtocolSymbol.hasA_A : ProtocolSymbol.A.hasA = true := rfl
@[simp] theorem ProtocolSymbol.hasA_B : ProtocolSymbol.B.hasA = false := rfl
@[simp] theorem ProtocolSymbol.hasA_AB : ProtocolSymbol.AB.hasA = true := rfl

/-- Whether Bob moves during the given protocol stage symbol. -/
def ProtocolSymbol.hasB : ProtocolSymbol → Bool | .A => false | .B => true | .AB => true

/-- Unfolding equation for `ProtocolSymbol.hasB`. -/
theorem ProtocolSymbol.hasB_def (s : ProtocolSymbol) :
    s.hasB = match s with | .A => false | .B => true | .AB => true := rfl

@[simp] theorem ProtocolSymbol.hasB_A : ProtocolSymbol.A.hasB = false := rfl
@[simp] theorem ProtocolSymbol.hasB_B : ProtocolSymbol.B.hasB = true := rfl
@[simp] theorem ProtocolSymbol.hasB_AB : ProtocolSymbol.AB.hasB = true := rfl

/-- Player-swapping involution exchanging `.A` and `.B` while fixing `.AB`. -/
def ProtocolSymbol.swap : ProtocolSymbol → ProtocolSymbol | .A => .B | .B => .A | .AB => .AB

/-- Unfolding equation for `ProtocolSymbol.swap`. -/
theorem ProtocolSymbol.swap_def (s : ProtocolSymbol) :
    s.swap = match s with | .A => .B | .B => .A | .AB => .AB := rfl

@[simp] theorem ProtocolSymbol.swap_A : ProtocolSymbol.A.swap = .B := rfl
@[simp] theorem ProtocolSymbol.swap_B : ProtocolSymbol.B.swap = .A := rfl
@[simp] theorem ProtocolSymbol.swap_AB : ProtocolSymbol.AB.swap = .AB := rfl

@[simp] theorem ProtocolSymbol.swap_swap (s : ProtocolSymbol) : s.swap.swap = s := by
  cases s <;> rfl

@[simp] theorem ProtocolSymbol.hasA_swap (s : ProtocolSymbol) : s.swap.hasA = s.hasB := by
  cases s <;> rfl

@[simp] theorem ProtocolSymbol.hasB_swap (s : ProtocolSymbol) : s.swap.hasB = s.hasA := by
  cases s <;> rfl

/-- Every protocol stage symbol involves a move by at least one player. -/
theorem ProtocolSymbol.one_le_hasA_add_hasB (s : ProtocolSymbol) :
    1 ≤ (if s.hasA then 1 else 0) + (if s.hasB then 1 else 0) := by
  cases s <;> decide

/-- Predicate on stage sequences requiring that no `.A` is immediately followed by `.A` and
no `.B` is immediately followed by `.B`. -/
def IsNoAdjacentSolo : List ProtocolSymbol → Prop
  | [] | [_] => True
  | x :: y :: rest => ¬(x = .A ∧ y = .A) ∧ ¬(x = .B ∧ y = .B) ∧ IsNoAdjacentSolo (y :: rest)

/-- Unfolding characterization of `IsNoAdjacentSolo`. -/
theorem IsNoAdjacentSolo_def (w : List ProtocolSymbol) :
    IsNoAdjacentSolo w ↔
      match w with
      | [] | [_] => True
      | x :: y :: rest =>
        ¬(x = .A ∧ y = .A) ∧ ¬(x = .B ∧ y = .B) ∧ IsNoAdjacentSolo (y :: rest) := by
  cases w with | nil => rfl | cons _ rest => cases rest <;> rfl

@[simp] theorem isNoAdjacentSolo_nil : IsNoAdjacentSolo [] := trivial
@[simp] theorem isNoAdjacentSolo_singleton (s : ProtocolSymbol) : IsNoAdjacentSolo [s] := trivial

@[simp] theorem isNoAdjacentSolo_cons_cons (x y : ProtocolSymbol) (rest : List ProtocolSymbol) :
    IsNoAdjacentSolo (x :: y :: rest) ↔
      ¬(x = .A ∧ y = .A) ∧ ¬(x = .B ∧ y = .B) ∧ IsNoAdjacentSolo (y :: rest) := Iff.rfl

/-- Decidability of `IsNoAdjacentSolo`. -/
instance instDecidablePredIsNoAdjacentSolo : DecidablePred IsNoAdjacentSolo
  | [] | [_] => isTrue trivial
  | x :: y :: rest =>
    have := instDecidablePredIsNoAdjacentSolo (y :: rest)
    inferInstanceAs (Decidable (¬(x = .A ∧ y = .A) ∧ ¬(x = .B ∧ y = .B) ∧
      IsNoAdjacentSolo (y :: rest)))

/-- Total number of Alice moves (`.A` and `.AB` occurrences) in a protocol word. -/
def countA (w : List ProtocolSymbol) : ℕ := w.countP ProtocolSymbol.hasA

/-- Unfolding equation for `countA`. -/
theorem countA_def (w : List ProtocolSymbol) : countA w = w.countP ProtocolSymbol.hasA := rfl

@[simp] theorem countA_nil : countA [] = 0 := rfl

@[simp] theorem countA_cons (s : ProtocolSymbol) (w : List ProtocolSymbol) :
    countA (s :: w) = countA w + (if s.hasA then 1 else 0) := by
  simp [countA, List.countP_cons]

@[simp] theorem countA_append (u v : List ProtocolSymbol) :
    countA (u ++ v) = countA u + countA v := by
  simp [countA, List.countP_append]

/-- Alice move count on a single-stage word. -/
theorem countA_singleton (s : ProtocolSymbol) :
    countA [s] = if s.hasA then 1 else 0 := by
  simp

/-- Total number of Bob moves (`.B` and `.AB` occurrences) in a protocol word. -/
def countB (w : List ProtocolSymbol) : ℕ := w.countP ProtocolSymbol.hasB

/-- Unfolding equation for `countB`. -/
theorem countB_def (w : List ProtocolSymbol) : countB w = w.countP ProtocolSymbol.hasB := rfl

@[simp] theorem countB_nil : countB [] = 0 := rfl

@[simp] theorem countB_cons (s : ProtocolSymbol) (w : List ProtocolSymbol) :
    countB (s :: w) = countB w + (if s.hasB then 1 else 0) := by
  simp [countB, List.countP_cons]

@[simp] theorem countB_append (u v : List ProtocolSymbol) :
    countB (u ++ v) = countB u + countB v := by
  simp [countB, List.countP_append]

/-- Bob move count on a single-stage word. -/
theorem countB_singleton (s : ProtocolSymbol) :
    countB [s] = if s.hasB then 1 else 0 := by
  simp

/-- Predicate stating that `w` is a simple `(i, j)`-protocol: no solo move is immediately
repeated, Alice makes `i` total moves, and Bob makes `j` total moves. -/
def IsSimpleProtocol (i j : ℕ) (w : List ProtocolSymbol) : Prop :=
  IsNoAdjacentSolo w ∧ countA w = i ∧ countB w = j

/-- Unfolding equation for `IsSimpleProtocol`. -/
theorem IsSimpleProtocol_def (i j : ℕ) (w : List ProtocolSymbol) :
    IsSimpleProtocol i j w = (IsNoAdjacentSolo w ∧ countA w = i ∧ countB w = j) := rfl

@[simp] theorem isSimpleProtocol_iff (i j : ℕ) (w : List ProtocolSymbol) :
    IsSimpleProtocol i j w ↔ IsNoAdjacentSolo w ∧ countA w = i ∧ countB w = j := Iff.rfl

/-- Decidability of `IsSimpleProtocol i j`. -/
instance instDecidablePredIsSimpleProtocol (i j : ℕ) : DecidablePred (IsSimpleProtocol i j) :=
  fun w ↦ by rw [IsSimpleProtocol_def]; infer_instance

/-- Type of simple `(i, j)`-protocols, represented as stage words satisfying
`IsSimpleProtocol i j`. -/
def SimpleProtocol (i j : ℕ) : Type := { w : List ProtocolSymbol // IsSimpleProtocol i j w }

/-- Unfolding equation for `SimpleProtocol`. -/
theorem SimpleProtocol_def (i j : ℕ) :
    SimpleProtocol i j = { w : List ProtocolSymbol // IsSimpleProtocol i j w } := rfl

/-- Decidable equality on `SimpleProtocol i j`. -/
instance instDecidableEqSimpleProtocol (i j : ℕ) : DecidableEq (SimpleProtocol i j) :=
  fun x y ↦ decidable_of_iff (x.1 = y.1) Subtype.ext_iff.symm

/-- Every word `w` of `ProtocolSymbol`s has length bounded by `countA w + countB w`. -/
theorem length_le_countA_add_countB :
    ∀ w : List ProtocolSymbol, w.length ≤ countA w + countB w
  | [] => by simp
  | s :: w => by
    have ih := length_le_countA_add_countB w
    have hs := ProtocolSymbol.one_le_hasA_add_hasB s
    simp only [List.length_cons, countA_cons, countB_cons]; omega

/-- Every simple `(i, j)`-protocol has length at most `i + j`. -/
theorem SimpleProtocol.length_le {i j : ℕ} (p : SimpleProtocol i j) : p.1.length ≤ i + j := by
  have hlen := length_le_countA_add_countB p.1
  have hA := p.2.2.1
  have hB := p.2.2.2
  omega

/-- Canonical `Fintype` instance on `SimpleProtocol i j`. -/
instance instFintypeSimpleProtocol (i j : ℕ) : Fintype (SimpleProtocol i j) :=
  Fintype.ofEquiv
    { f : (n : Fin (i + j + 1)) × (Fin n.1 → ProtocolSymbol) //
        IsSimpleProtocol i j (List.ofFn f.2) }
    { toFun := fun x ↦ ⟨List.ofFn x.1.2, x.2⟩
      invFun := fun p ↦ ⟨⟨⟨p.1.length, Nat.lt_succ_of_le p.length_le⟩, fun k ↦ p.1.get k⟩,
        by simpa only [List.ofFn_get] using p.2⟩
      left_inv := fun ⟨⟨⟨n, _⟩, g⟩, _⟩ ↦ by
        apply Subtype.ext; dsimp only
        have hlen : (List.ofFn g).length = n := List.length_ofFn
        refine Sigma.ext (Fin.ext hlen) ?_; rw [Fin.heq_fun_iff hlen]; intro k; simp
      right_inv := fun p ↦ Subtype.ext (List.ofFn_get p.1) }

/-- The $t$-number $t(i, j)$, defined combinatorially as the number of simple `(i, j)`-protocols. -/
def tNum (i j : ℕ) : ℕ := Fintype.card (SimpleProtocol i j)

/-- Unfolding equation for `tNum`. -/
theorem tNum_def (i j : ℕ) : tNum i j = Fintype.card (SimpleProtocol i j) := rfl

/-- Integer-indexed extension of `tNum`, equal to `tNum i.toNat j.toNat` for `0 ≤ i` and `0 ≤ j`,
and `0` when either index is negative. -/
def tNumInt (i j : ℤ) : ℕ := if 0 ≤ i ∧ 0 ≤ j then tNum i.toNat j.toNat else 0

/-- Unfolding equation for `tNumInt`. -/
theorem tNumInt_def (i j : ℤ) :
    tNumInt i j = if 0 ≤ i ∧ 0 ≤ j then tNum i.toNat j.toNat else 0 := rfl

@[simp] theorem tNumInt_natCast (i j : ℕ) : tNumInt i j = tNum i j := by
  simp [tNumInt_def]

/-- Vanishing of `tNumInt i j` when `i < 0`. -/
theorem tNumInt_of_lt_zero_left {i j : ℤ} (hi : i < 0) : tNumInt i j = 0 := by
  rw [tNumInt_def, ite_eq_right]; omega

/-- Vanishing of `tNumInt i j` when `j < 0`. -/
theorem tNumInt_of_lt_zero_right {i j : ℤ} (hj : j < 0) : tNumInt i j = 0 := by
  rw [tNumInt_def, ite_eq_right]; omega

end Papers.arxiv_2607_17102
