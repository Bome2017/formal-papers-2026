module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "n-ary elliptic groups,
   rings, and primes in arithmetic progressions", arXiv:2605.16974,
   https://arxiv.org/abs/2605.16974. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# n-ary Elliptic Groups

This module formalizes the theory of n-ary elliptic groups from Section 2 of
Ilia Pirashvili, *"n-ary elliptic groups, rings, and primes in arithmetic progressions"*
(`arXiv:2605.16974`).

## Main declarations

- `consN`, `snocN`: Tuple constructors appending/prepending an element to a `Fin (n - 1) → S`
  tuple to obtain `Fin n → S`.
- `NaryEllipticGroup`: Typeclass equipping a type `S` with a symmetric `n`-ary operation
  (`n ≥ 2`) satisfying total symmetry, involution, and the shuffle identity.
- `NaryEllipticGroupHom`, `NaryEllipticGroupEquiv`: Morphisms and equivalences of `n`-ary
  elliptic groups.
- `NEllGroup`: The standard `n`-ary elliptic group on an abelian group `G` shifted by `g : G`,
  given by `a₁ * ⋯ * aₙ = g - ∑ i, aᵢ`.
- `descendOp`, `descendNaryEllipticGroup`, `DescendGroup`, `descendHom`: One-step descent from
  an `n`-ary elliptic group (`n ≥ 3`) to an `(n - 1)`-ary elliptic group at a chosen basepoint
  `o : S`.
- `iterDescendOp`, `iterDescendNaryEllipticGroup`, `iterDescendHom`: Iterated descent along
  `bo : Fin (n - 2) → S` down to a binary elliptic group.
- `descendedAddCommGroup`, `DescendedAddGroup`, `descendedAddMonoidHom`: The abelian group
  structure on `S` induced by `bo : Fin (n - 2) → S` and `o : S` via
  `a +_{bo} b := o *^{bo} (a *^{bo} b)`, together with the canonical equivalence to `NEllGroup`.

## Source correspondence

- Subsection 2.1 ("The axioms"): `NaryEllipticGroup`, `NaryEllipticGroupHom`, `NEllGroup`.
- Subsection 2.2 ("Descending maps to abelian groups"): `descendOp`, `descendNaryEllipticGroup`,
  `iterDescendOp`, `iterDescendNaryEllipticGroup`, `descendedAddCommGroup`.

## Formalization Notes

No source discrepancies in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2605_16974

/-! ### Tuple Helpers -/

section TupleHelpers

/-- Prepend an element `x` to an `(n - 1)`-tuple `xs` to form an `n`-tuple, given `1 ≤ n`. -/
def consN {S : Type*} {n : ℕ} (hn : 1 ≤ n) (x : S) (xs : Fin (n - 1) → S) : Fin n → S :=
  Fin.cons x xs ∘ Fin.cast (by omega)

/-- Append an element `x` to an `(n - 1)`-tuple `xs` to form an `n`-tuple, given `1 ≤ n`. -/
def snocN {S : Type*} {n : ℕ} (hn : 1 ≤ n) (xs : Fin (n - 1) → S) (x : S) : Fin n → S :=
  Fin.snoc xs x ∘ Fin.cast (by omega)

theorem consN_apply {S : Type*} {n : ℕ} (hn : 1 ≤ n) (x : S) (xs : Fin (n - 1) → S)
    (i : Fin n) :
    consN hn x xs i = if h : i.1 = 0 then x else xs ⟨i.1 - 1, by omega⟩ := by
  rcases i with ⟨_ | k, hk⟩
  · simp [consN]
  · simp only [consN, Function.comp_apply, Fin.cast_mk, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceDIte, Nat.add_sub_cancel]
    have hlt : k < n - 1 := by omega
    exact Fin.cons_succ (n := n - 1) (α := fun _ ↦ S) x xs ⟨k, hlt⟩

theorem snocN_apply {S : Type*} {n : ℕ} (hn : 1 ≤ n) (xs : Fin (n - 1) → S) (x : S)
    (i : Fin n) :
    snocN hn xs x i = if h : i.1 < n - 1 then xs ⟨i.1, h⟩ else x := by
  rcases i with ⟨k, hk⟩
  by_cases hlt : k < n - 1
  · simp only [snocN, Function.comp_apply, Fin.cast_mk, hlt, ↓reduceDIte]
    exact Fin.snoc_castSucc (n := n - 1) (α := fun _ ↦ S) x xs ⟨k, hlt⟩
  · have hlast : k = n - 1 := by omega
    subst hlast
    simp only [snocN, Function.comp_apply, Fin.cast_mk, lt_self_iff_false, ↓reduceDIte]
    exact Fin.snoc_last (n := n - 1) (α := fun _ ↦ S) x xs

@[simp, grind =]
theorem consN_zero {S : Type*} {n : ℕ} (hn : 1 ≤ n) (x : S) (xs : Fin (n - 1) → S) :
    consN hn x xs ⟨0, hn⟩ = x := by
  simp [consN_apply]

@[simp, grind =]
theorem consN_zero_of_neZero {S : Type*} {n : ℕ} [NeZero n] (hn : 1 ≤ n) (x : S)
    (xs : Fin (n - 1) → S) : consN hn x xs 0 = x := by
  simp [consN_apply]

@[simp, grind =]
theorem consN_succ {S : Type*} {n : ℕ} (hn : 1 ≤ n) (x : S) (xs : Fin (n - 1) → S)
    (i : Fin (n - 1)) : consN hn x xs ⟨i.1 + 1, by omega⟩ = xs i := by
  simp [consN_apply]

@[simp]
theorem consN_eq_cons {S : Type*} {m : ℕ} (x : S) (xs : Fin m → S) :
    consN (Nat.succ_pos m) x xs = Fin.cons x xs :=
  rfl

@[simp, grind =]
theorem snocN_last {S : Type*} {n : ℕ} (hn : 1 ≤ n) (xs : Fin (n - 1) → S) (x : S) :
    snocN hn xs x ⟨n - 1, by omega⟩ = x := by
  simp [snocN_apply]

@[simp, grind =]
theorem snocN_castSucc {S : Type*} {n : ℕ} (hn : 1 ≤ n) (xs : Fin (n - 1) → S) (x : S)
    (i : Fin (n - 1)) : snocN hn xs x ⟨i.1, by omega⟩ = xs i := by
  simp [snocN_apply]

@[simp]
theorem snocN_eq_snoc {S : Type*} {m : ℕ} (xs : Fin m → S) (x : S) :
    snocN (Nat.succ_pos m) xs x = Fin.snoc xs x :=
  rfl

@[simp, grind =]
theorem comp_consN {S T : Type*} {n : ℕ} (f : S → T) (hn : 1 ≤ n) (x : S)
    (xs : Fin (n - 1) → S) : f ∘ consN hn x xs = consN hn (f x) (f ∘ xs) := by
  ext i
  simp only [Function.comp_apply, consN_apply]
  split_ifs <;> rfl

@[simp, grind =]
theorem comp_snocN {S T : Type*} {n : ℕ} (f : S → T) (hn : 1 ≤ n) (xs : Fin (n - 1) → S)
    (x : S) : f ∘ snocN hn xs x = snocN hn (f ∘ xs) (f x) := by
  ext i
  simp only [Function.comp_apply, snocN_apply]
  split_ifs <;> rfl

@[to_additive (attr := simp)]
theorem prod_consN {M : Type*} [CommMonoid M] {n : ℕ} (hn : 1 ≤ n) (x : M)
    (xs : Fin (n - 1) → M) : ∏ i : Fin n, consN hn x xs i = x * ∏ i : Fin (n - 1), xs i := by
  rw [← Fin.prod_cons x xs]
  refine Fintype.prod_equiv (Fin.castOrderIso (by omega : n = (n - 1) + 1)).toEquiv _ _
    fun _ ↦ rfl

@[to_additive (attr := simp)]
theorem prod_snocN {M : Type*} [CommMonoid M] {n : ℕ} (hn : 1 ≤ n) (xs : Fin (n - 1) → M)
    (x : M) : ∏ i : Fin n, snocN hn xs x i = (∏ i : Fin (n - 1), xs i) * x := by
  rw [← Fin.prod_snoc x xs]
  refine Fintype.prod_equiv (Fin.castOrderIso (by omega : n = (n - 1) + 1)).toEquiv _ _
    fun _ ↦ rfl

attribute [grind =] sum_consN sum_snocN prod_consN prod_snocN

theorem consN_snocN_comm {S : Type*} {n : ℕ} (hn : 2 ≤ n) (x : S) (xs : Fin (n - 2) → S)
    (y : S) :
    snocN (by omega) (consN (by omega) x xs) y = consN (by omega) x (snocN (by omega) xs y) := by
  ext ⟨k, hk⟩
  simp only [snocN_apply, consN_apply]
  repeat' split_ifs
  all_goals first | rfl | omega

private def rotateLeftPerm {n : ℕ} (hn : 1 ≤ n) : Equiv.Perm (Fin n) where
  toFun := fun ⟨k, hk⟩ ↦ if h : k = 0 then ⟨n - 1, by omega⟩ else ⟨k - 1, by omega⟩
  invFun := fun ⟨k, hk⟩ ↦ if h : k = n - 1 then ⟨0, hn⟩ else ⟨k + 1, by omega⟩
  left_inv := fun ⟨k, hk⟩ ↦ by
    dsimp only
    rcases k with _ | k
    · simp
    · simp [show k ≠ n - 1 by omega]
  right_inv := fun ⟨k, hk⟩ ↦ by
    dsimp only
    by_cases hlast : k = n - 1
    · subst hlast; simp
    · simp [hlast]

private theorem snocN_comp_rotateLeftPerm {S : Type*} {n : ℕ} (hn : 1 ≤ n)
    (xs : Fin (n - 1) → S) (x : S) :
    snocN hn xs x ∘ rotateLeftPerm hn = consN hn x xs := by
  ext ⟨k, hk⟩
  simp only [Function.comp_apply, rotateLeftPerm, Equiv.coe_fn_mk, snocN_apply, consN_apply]
  rcases k with _ | k
  · simp
  · simp [show k < n - 1 by omega]

private def consPerm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n - 1))) :
    Equiv.Perm (Fin n) where
  toFun := fun ⟨k, hk⟩ ↦
    if h : k = 0 then ⟨0, hn⟩ else ⟨(σ ⟨k - 1, by omega⟩).1 + 1, by omega⟩
  invFun := fun ⟨k, hk⟩ ↦
    if h : k = 0 then ⟨0, hn⟩ else ⟨(σ.symm ⟨k - 1, by omega⟩).1 + 1, by omega⟩
  left_inv := fun ⟨k, hk⟩ ↦ by
    rcases k with _ | k <;> simp
  right_inv := fun ⟨k, hk⟩ ↦ by
    rcases k with _ | k <;> simp

private theorem consN_comp_consPerm {S : Type*} {n : ℕ} (hn : 1 ≤ n) (x : S)
    (xs : Fin (n - 1) → S) (σ : Equiv.Perm (Fin (n - 1))) :
    consN hn x xs ∘ consPerm hn σ = consN hn x (xs ∘ σ) := by
  ext ⟨k, hk⟩
  rcases k with _ | k
  · simp [consPerm, consN_apply]
  · simp [consPerm, consN_apply]

private def snocPerm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n - 1))) :
    Equiv.Perm (Fin n) where
  toFun := fun ⟨k, hk⟩ ↦
    if h : k < n - 1 then ⟨(σ ⟨k, h⟩).1, by omega⟩ else ⟨n - 1, by omega⟩
  invFun := fun ⟨k, hk⟩ ↦
    if h : k < n - 1 then ⟨(σ.symm ⟨k, h⟩).1, by omega⟩ else ⟨n - 1, by omega⟩
  left_inv := fun ⟨k, hk⟩ ↦ by
    dsimp only
    by_cases h : k < n - 1
    · simp [h, (σ ⟨k, h⟩).isLt]
    · simp [h]
      omega
  right_inv := fun ⟨k, hk⟩ ↦ by
    dsimp only
    by_cases h : k < n - 1
    · simp [h, (σ.symm ⟨k, h⟩).isLt]
    · simp [h]
      omega

private theorem snocN_comp_snocPerm {S : Type*} {n : ℕ} (hn : 1 ≤ n)
    (xs : Fin (n - 1) → S) (x : S) (σ : Equiv.Perm (Fin (n - 1))) :
    snocN hn xs x ∘ snocPerm hn σ = snocN hn (xs ∘ σ) x := by
  ext ⟨k, hk⟩
  by_cases hlt : k < n - 1
  · simp [snocPerm, snocN_apply, hlt, (σ ⟨k, hlt⟩).isLt]
  · have hkeq : k = n - 1 := by omega
    subst hkeq
    simp [snocPerm, snocN_apply]

private theorem snocN_snocN_swap {S : Type*} {n : ℕ} (hn : 2 ≤ n) (xs : Fin (n - 2) → S)
    (x y : S) :
    snocN (by omega) (snocN (by omega) xs x) y ∘
        Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩ =
      snocN (by omega) (snocN (by omega) xs y) x := by
  ext ⟨k, hk⟩
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · have hk2 : k = n - 2 := congrArg Fin.val h1
    subst hk2
    simp only [snocN_apply]
    repeat' split_ifs
    all_goals first | rfl | omega
  · have hk1 : k = n - 1 := congrArg Fin.val h2
    subst hk1
    simp only [snocN_apply]
    repeat' split_ifs
    all_goals first | rfl | omega
  · have hne1 : k ≠ n - 2 := fun h ↦ h1 (Fin.ext h)
    have hne2 : k ≠ n - 1 := fun h ↦ h2 (Fin.ext h)
    simp only [snocN_apply]
    repeat' split_ifs
    all_goals first | rfl | omega

private def appendPerm {m k : ℕ} (σ₁ : Equiv.Perm (Fin m)) (σ₂ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (m + k)) where
  toFun := Fin.addCases (fun i ↦ Fin.castAdd k (σ₁ i)) (fun j ↦ Fin.natAdd m (σ₂ j))
  invFun := Fin.addCases (fun i ↦ Fin.castAdd k (σ₁.symm i)) (fun j ↦ Fin.natAdd m (σ₂.symm j))
  left_inv i := by cases i using Fin.addCases <;> simp
  right_inv i := by cases i using Fin.addCases <;> simp

private theorem append_comp_appendPerm {S : Type*} {m k : ℕ} (a : Fin m → S) (b : Fin k → S)
    (σ₁ : Equiv.Perm (Fin m)) (σ₂ : Equiv.Perm (Fin k)) :
    Fin.append a b ∘ appendPerm σ₁ σ₂ = Fin.append (a ∘ σ₁) (b ∘ σ₂) := by
  ext i
  cases i using Fin.addCases <;> simp [appendPerm]

private def revPerm (k : ℕ) : Equiv.Perm (Fin k) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private theorem append_apply {α : Type*} {m k : ℕ} (x : Fin m → α) (y : Fin k → α)
    (i : Fin (m + k)) :
    Fin.append x y i = if h : i.1 < m then x ⟨i.1, h⟩ else y ⟨i.1 - m, by omega⟩ := by
  cases i using Fin.addCases with
  | left j => simp
  | right j => simp

end TupleHelpers

/-! ### Definition and Basic Properties of n-ary Elliptic Groups -/

/-- An `n`-ary elliptic group (`n ≥ 2`) is a type `S` equipped with an `n`-ary operation
`op : (Fin n → S) → S` satisfying:
- `(EG1)` total symmetry under permutations of the `n` inputs;
- `(EG2)` involution: `(s * â) * â = s`;
- `(EG3)` the shuffle identity: `x̂ * (ŷ * (z * ŵ)) = ŵ * (ŷ * (z * x̂))`. -/
class NaryEllipticGroup (n : ℕ) (S : Type*) where
  /-- The `n`-ary elliptic group operation. -/
  op : (Fin n → S) → S
  /-- The arity is at least `2`. -/
  two_le : 2 ≤ n
  /-- `(EG1)`: Total symmetry of `op`. -/
  eg1 : ∀ (σ : Equiv.Perm (Fin n)) (a : Fin n → S), op (a ∘ σ) = op a
  /-- `(EG2)`: Involution property of `op`. -/
  eg2 : ∀ (a : Fin (n - 1) → S) (s : S),
    op (consN (Nat.le_of_succ_le two_le) (op (consN (Nat.le_of_succ_le two_le) s a)) a) = s
  /-- `(EG3)`: Shuffle associativity of `op`. -/
  eg3 : ∀ (x y w : Fin (n - 1) → S) (z : S),
    op (snocN (Nat.le_of_succ_le two_le) x
      (op (snocN (Nat.le_of_succ_le two_le) y
        (op (consN (Nat.le_of_succ_le two_le) z w))))) =
    op (snocN (Nat.le_of_succ_le two_le) w
      (op (snocN (Nat.le_of_succ_le two_le) y
        (op (consN (Nat.le_of_succ_le two_le) z x)))))

namespace NaryEllipticGroup

/-- The arity `n` of an `n`-ary elliptic group satisfies `1 ≤ n`. -/
theorem one_le {n : ℕ} (S : Type*) [NaryEllipticGroup n S] : 1 ≤ n :=
  Nat.le_of_succ_le (two_le (n := n) S)

section Basic

variable {n : ℕ} {S : Type*} [NaryEllipticGroup n S]

/-- Total symmetry `(EG1)` as a rewrite lemma. -/
theorem op_perm (σ : Equiv.Perm (Fin n)) (a : Fin n → S) : op (a ∘ σ) = op a :=
  eg1 σ a

/-- Swapping two coordinates preserves `op`. -/
theorem op_swap (i j : Fin n) (a : Fin n → S) : op (a ∘ Equiv.swap i j) = op a :=
  eg1 (Equiv.swap i j) a

/-- If two tuples agree up to a permutation, their `op` values agree. -/
theorem op_eq_of_perm {a b : Fin n → S} (σ : Equiv.Perm (Fin n)) (h : a ∘ σ = b) :
    op a = op b := by
  rw [← h, eg1]

/-- Moving the first element to the end does not change `op`. -/
theorem op_consN_eq_op_snocN (hn : 1 ≤ n) (x : S) (xs : Fin (n - 1) → S) :
    op (consN hn x xs) = op (snocN hn xs x) := by
  rw [← snocN_comp_rotateLeftPerm hn xs x, eg1]

/-- Moving the last element to the front does not change `op`. -/
theorem op_snocN_eq_op_consN (hn : 1 ≤ n) (xs : Fin (n - 1) → S) (x : S) :
    op (snocN hn xs x) = op (consN hn x xs) :=
  (op_consN_eq_op_snocN hn x xs).symm

/-- Permuting the tail of `consN` preserves `op`. -/
theorem op_consN_perm (hn : 1 ≤ n) (x : S) (xs : Fin (n - 1) → S)
    (σ : Equiv.Perm (Fin (n - 1))) : op (consN hn x (xs ∘ σ)) = op (consN hn x xs) := by
  rw [← consN_comp_consPerm hn x xs σ, eg1]

/-- Permuting the init of `snocN` preserves `op`. -/
theorem op_snocN_perm (hn : 1 ≤ n) (xs : Fin (n - 1) → S) (x : S)
    (σ : Equiv.Perm (Fin (n - 1))) : op (snocN hn (xs ∘ σ) x) = op (snocN hn xs x) := by
  rw [← snocN_comp_snocPerm hn xs x σ, eg1]

/-- Involution `(EG2)` for `consN`. -/
@[simp]
theorem op_consN_op_consN (hn : 1 ≤ n) (a : Fin (n - 1) → S) (s : S) :
    op (consN hn (op (consN hn s a)) a) = s :=
  eg2 a s

/-- Involution `(EG2)` for `snocN`. -/
@[simp]
theorem op_snocN_op_snocN (hn : 1 ≤ n) (a : Fin (n - 1) → S) (s : S) :
    op (snocN hn a (op (snocN hn a s))) = s := by
  rw [op_snocN_eq_op_consN hn, op_snocN_eq_op_consN hn, op_consN_op_consN]

/-- Mixed involution for `consN` outside and `snocN` inside. -/
@[simp]
theorem op_consN_op_snocN (hn : 1 ≤ n) (a : Fin (n - 1) → S) (s : S) :
    op (consN hn (op (snocN hn a s)) a) = s := by
  rw [op_snocN_eq_op_consN hn, op_consN_op_consN]

/-- Mixed involution for `snocN` outside and `consN` inside. -/
@[simp]
theorem op_snocN_op_consN (hn : 1 ≤ n) (a : Fin (n - 1) → S) (s : S) :
    op (snocN hn a (op (consN hn s a))) = s := by
  rw [op_snocN_eq_op_consN hn, op_consN_op_consN]

/-- Solving for the leading argument of `op (consN _ s a) = t`. -/
theorem eq_op_consN_of_op_consN_eq (hn : 1 ≤ n) {s t : S} {a : Fin (n - 1) → S}
    (h : op (consN hn s a) = t) : s = op (consN hn t a) := by
  rw [← h, op_consN_op_consN]

/-- Equivalence `op (consN hn s a) = t ↔ s = op (consN hn t a)`. -/
theorem op_consN_eq_iff (hn : 1 ≤ n) {s t : S} {a : Fin (n - 1) → S} :
    op (consN hn s a) = t ↔ s = op (consN hn t a) :=
  ⟨eq_op_consN_of_op_consN_eq hn, fun h ↦ (eq_op_consN_of_op_consN_eq hn h.symm).symm⟩

/-- Solving for the trailing argument of `op (snocN _ a s) = t`. -/
theorem eq_op_snocN_of_op_snocN_eq (hn : 1 ≤ n) {s t : S} {a : Fin (n - 1) → S}
    (h : op (snocN hn a s) = t) : s = op (snocN hn a t) := by
  rw [← h, op_snocN_op_snocN]

/-- Equivalence `op (snocN hn a s) = t ↔ s = op (snocN hn a t)`. -/
theorem op_snocN_eq_iff (hn : 1 ≤ n) {s t : S} {a : Fin (n - 1) → S} :
    op (snocN hn a s) = t ↔ s = op (snocN hn a t) :=
  ⟨eq_op_snocN_of_op_snocN_eq hn, fun h ↦ (eq_op_snocN_of_op_snocN_eq hn h.symm).symm⟩

/-- Left injectivity of `op (consN hn · a)`. -/
theorem op_consN_left_injective (hn : 1 ≤ n) (a : Fin (n - 1) → S) :
    Function.Injective (fun s ↦ op (consN hn s a)) := fun s t h ↦ by
  dsimp only at h
  rw [← op_consN_op_consN hn a s, h, op_consN_op_consN]

/-- Cancellation for `op (consN hn s a) = op (consN hn t a)`. -/
@[simp]
theorem op_consN_left_inj (hn : 1 ≤ n) {s t : S} {a : Fin (n - 1) → S} :
    op (consN hn s a) = op (consN hn t a) ↔ s = t :=
  (op_consN_left_injective hn a).eq_iff

/-- Right injectivity of `op (snocN hn a ·)`. -/
theorem op_snocN_right_injective (hn : 1 ≤ n) (a : Fin (n - 1) → S) :
    Function.Injective (fun s ↦ op (snocN hn a s)) := fun s t h ↦ by
  dsimp only at h
  rw [← op_snocN_op_snocN hn a s, h, op_snocN_op_snocN]

/-- Cancellation for `op (snocN hn a s) = op (snocN hn a t)`. -/
@[simp]
theorem op_snocN_right_inj (hn : 1 ≤ n) {s t : S} {a : Fin (n - 1) → S} :
    op (snocN hn a s) = op (snocN hn a t) ↔ s = t :=
  (op_snocN_right_injective hn a).eq_iff

/-- Shuffle identity `(EG3)` with an arbitrary proof of `1 ≤ n`. -/
theorem op_snocN_snocN_consN (hn : 1 ≤ n) (x y w : Fin (n - 1) → S) (z : S) :
    op (snocN hn x (op (snocN hn y (op (consN hn z w))))) =
      op (snocN hn w (op (snocN hn y (op (consN hn z x))))) :=
  eg3 x y w z

/-- All-`consN` form of the shuffle identity `(EG3)`. -/
theorem op_consN_consN_consN (hn : 1 ≤ n) (x y w : Fin (n - 1) → S) (z : S) :
    op (consN hn (op (consN hn (op (consN hn z w)) y)) x) =
      op (consN hn (op (consN hn (op (consN hn z x)) y)) w) := by
  rw [op_consN_eq_op_snocN hn (op (consN hn (op (consN hn z w)) y)) x]
  rw [op_consN_eq_op_snocN hn (op (consN hn z w)) y]
  rw [op_consN_eq_op_snocN hn (op (consN hn (op (consN hn z x)) y)) w]
  rw [op_consN_eq_op_snocN hn (op (consN hn z x)) y]
  exact op_snocN_snocN_consN hn x y w z

/-- All-`snocN` form of the shuffle identity `(EG3)`. -/
theorem op_snocN_snocN_snocN (hn : 1 ≤ n) (x y w : Fin (n - 1) → S) (z : S) :
    op (snocN hn x (op (snocN hn y (op (snocN hn w z))))) =
      op (snocN hn w (op (snocN hn y (op (snocN hn x z))))) := by
  have h1 : op (snocN hn w z) = op (consN hn z w) := op_snocN_eq_op_consN hn w z
  have h2 : op (snocN hn x z) = op (consN hn z x) := op_snocN_eq_op_consN hn x z
  rw [h1, h2]
  exact @op_snocN_snocN_consN n S _ hn x y w z

/-- Inserting an element at any position `i` yields the same `op` as prepending via `consN`. -/
theorem op_insertNth_eq_op_consN (hn : 1 ≤ n) (i : Fin ((n - 1) + 1)) (x : S)
    (xs : Fin (n - 1) → S) :
    op (Fin.insertNth i x xs ∘ Fin.cast (by omega : n = (n - 1) + 1)) = op (consN hn x xs) := by
  let τ : Equiv.Perm (Fin ((n - 1) + 1)) :=
    { toFun := fun j ↦ j.cases i i.succAbove
      invFun := i.insertNth 0 Fin.succ
      left_inv := fun j ↦ by cases j using Fin.cases <;> simp
      right_inv := fun j ↦ by cases j using i.succAboveCases <;> simp }
  let σ : Equiv.Perm (Fin n) :=
    ((Fin.castOrderIso (by omega : n = (n - 1) + 1)).toEquiv.trans τ).trans
      (Fin.castOrderIso (by omega : (n - 1) + 1 = n)).toEquiv
  rw [← eg1 σ (Fin.insertNth i x xs ∘ Fin.cast (by omega : n = (n - 1) + 1))]
  congr 1
  ext ⟨k, hk⟩
  rcases k with _ | k
  · simp [σ, τ, consN_apply]
  · have hlt : k < n - 1 := by omega
    have hτ : τ ⟨k + 1, by omega⟩ = i.succAbove ⟨k, hlt⟩ := rfl
    have hcast : Fin.cast (by omega : n = (n - 1) + 1) (σ ⟨k + 1, hk⟩) =
        i.succAbove ⟨k, hlt⟩ := by
      ext
      simp only [σ, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
        Fin.cast_mk, Fin.val_cast]
      exact congrArg Fin.val hτ
    rw [Function.comp_apply, Function.comp_apply, hcast, Fin.insertNth_apply_succAbove]
    exact (consN_succ hn x xs ⟨k, hlt⟩).symm

/-- Involution `(EG2)` at an arbitrary index `i`. -/
@[simp]
theorem op_insertNth_op_insertNth (hn : 1 ≤ n) (i : Fin ((n - 1) + 1))
    (a : Fin (n - 1) → S) (s : S) :
    op (Fin.insertNth i
      (op (Fin.insertNth i s a ∘ Fin.cast (by omega : n = (n - 1) + 1))) a ∘
      Fin.cast (by omega : n = (n - 1) + 1)) = s := by
  rw [op_insertNth_eq_op_consN hn, op_insertNth_eq_op_consN hn, op_consN_op_consN]

/-- Solving for an arbitrary coordinate `i` of `op`. -/
theorem op_insertNth_eq_iff (hn : 1 ≤ n) (i : Fin ((n - 1) + 1)) {s t : S}
    {a : Fin (n - 1) → S} :
    op (Fin.insertNth i s a ∘ Fin.cast (by omega : n = (n - 1) + 1)) = t ↔
      s = op (Fin.insertNth i t a ∘ Fin.cast (by omega : n = (n - 1) + 1)) := by
  simp only [op_insertNth_eq_op_consN hn]
  exact op_consN_eq_iff hn

/-- Cancellation at an arbitrary coordinate `i` of `op`. -/
theorem op_insertNth_inj (hn : 1 ≤ n) (i : Fin ((n - 1) + 1)) {s t : S}
    {a : Fin (n - 1) → S} :
    op (Fin.insertNth i s a ∘ Fin.cast (by omega : n = (n - 1) + 1)) =
      op (Fin.insertNth i t a ∘ Fin.cast (by omega : n = (n - 1) + 1)) ↔ s = t := by
  simp only [op_insertNth_eq_op_consN hn, op_consN_left_inj]

end Basic

section Binary

variable {S : Type*} [NaryEllipticGroup 2 S]

/-- Commutativity of a binary elliptic group: `x * y = y * x`. -/
theorem op_two_comm (x y : S) : op ![x, y] = op ![y, x] := by
  have h : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
    ext i
    fin_cases i <;> rfl
  rw [← h, eg1]

/-- Left involution in a binary elliptic group: `x * (x * y) = y`. -/
@[simp]
theorem op_two_invol_left (x y : S) : op ![x, op ![x, y]] = y := by
  have h1 : ![x, y] = consN (by decide : 1 ≤ 2) y (fun _ ↦ x) ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  have h2 : ![x, op ![x, y]] =
      consN (by decide : 1 ≤ 2) (op (consN (by decide : 1 ≤ 2) y (fun _ ↦ x))) (fun _ ↦ x) ∘
        Equiv.swap (0 : Fin 2) 1 := by
    ext i
    fin_cases i
    · simp
    · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, Function.comp_apply]
      have hsw : Equiv.swap (0 : Fin 2) 1 ⟨1, by decide⟩ = 0 := by decide
      rw [hsw, consN_zero_of_neZero, h1, eg1]
      rfl
  rw [h2, eg1, op_consN_op_consN]

/-- Right involution in a binary elliptic group: `(y * x) * x = y`. -/
@[simp]
theorem op_two_invol_right (x y : S) : op ![op ![y, x], x] = y := by
  rw [op_two_comm (op ![y, x]) x, op_two_comm y x, op_two_invol_left]

/-- Shuffle identity in a binary elliptic group: `x * (y * (z * w)) = w * (y * (z * x))`. -/
theorem op_two_shuffle (x y z w : S) :
    op ![x, op ![y, op ![z, w]]] = op ![w, op ![y, op ![z, x]]] := by
  have hcons (u v : S) : ![u, v] = consN (by decide : 1 ≤ 2) u (fun _ ↦ v) := by
    ext i; fin_cases i <;> simp [consN_apply]
  have hsnoc (u v : S) : ![u, v] = snocN (by decide : 1 ≤ 2) (fun _ ↦ u) v := by
    ext i; fin_cases i <;> simp [snocN_apply]
  rw [hsnoc x, hsnoc y, hcons z w]
  rw [op_snocN_snocN_consN (by decide : 1 ≤ 2) (fun _ ↦ x) (fun _ ↦ y) (fun _ ↦ w) z]
  rw [← hsnoc w, ← hsnoc y, ← hcons z x]

end Binary

end NaryEllipticGroup

/-! ### Morphisms and Equivalences -/

/-- A morphism of `n`-ary elliptic groups is a map preserving the `n`-ary operation. -/
structure NaryEllipticGroupHom (n : ℕ) (S T : Type*)
    [NaryEllipticGroup n S] [NaryEllipticGroup n T] where
  /-- The underlying function. -/
  toFun : S → T
  /-- Preservation of the `n`-ary operation. -/
  map_op' : ∀ a : Fin n → S, toFun (NaryEllipticGroup.op a) = NaryEllipticGroup.op (toFun ∘ a)

namespace NaryEllipticGroupHom

section

variable {n : ℕ} {S T U : Type*}
  [NaryEllipticGroup n S] [NaryEllipticGroup n T] [NaryEllipticGroup n U]

instance instFunLike : FunLike (NaryEllipticGroupHom n S T) S T where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : NaryEllipticGroupHom n S T} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem map_op (f : NaryEllipticGroupHom n S T) (a : Fin n → S) :
    f (NaryEllipticGroup.op a) = NaryEllipticGroup.op (f ∘ a) :=
  f.map_op' a

theorem map_consN (f : NaryEllipticGroupHom n S T) (hn : 1 ≤ n) (x : S) (xs : Fin (n - 1) → S) :
    f (NaryEllipticGroup.op (consN hn x xs)) =
      NaryEllipticGroup.op (consN hn (f x) (f ∘ xs)) := by
  rw [map_op, comp_consN]

theorem map_snocN (f : NaryEllipticGroupHom n S T) (hn : 1 ≤ n) (xs : Fin (n - 1) → S) (x : S) :
    f (NaryEllipticGroup.op (snocN hn xs x)) =
      NaryEllipticGroup.op (snocN hn (f ∘ xs) (f x)) := by
  rw [map_op, comp_snocN]

end

/-- The identity morphism on an `n`-ary elliptic group. -/
def id (S : Type*) {n : ℕ} [NaryEllipticGroup n S] : NaryEllipticGroupHom n S S where
  toFun := _root_.id
  map_op' _ := rfl

section
variable {n : ℕ} {S T U : Type*}
  [NaryEllipticGroup n S] [NaryEllipticGroup n T] [NaryEllipticGroup n U]

@[simp]
theorem coe_id : ((id S : NaryEllipticGroupHom n S S) : S → S) = _root_.id := rfl

@[simp]
theorem id_apply (x : S) : (id S : NaryEllipticGroupHom n S S) x = x := rfl

/-- Composition of morphisms of `n`-ary elliptic groups. -/
def comp (g : NaryEllipticGroupHom n T U) (f : NaryEllipticGroupHom n S T) :
    NaryEllipticGroupHom n S U where
  toFun := g ∘ f
  map_op' a := by
    simp only [Function.comp_apply, map_op]
    rfl

@[simp]
theorem coe_comp (g : NaryEllipticGroupHom n T U) (f : NaryEllipticGroupHom n S T) :
    (g.comp f : S → U) = g ∘ f := rfl

@[simp]
theorem comp_apply (g : NaryEllipticGroupHom n T U) (f : NaryEllipticGroupHom n S T) (x : S) :
    g.comp f x = g (f x) := rfl

@[simp]
theorem id_comp (f : NaryEllipticGroupHom n S T) : (id T).comp f = f := rfl

@[simp]
theorem comp_id (f : NaryEllipticGroupHom n S T) : f.comp (id S) = f := rfl

theorem comp_assoc {V : Type*} [NaryEllipticGroup n V] (h : NaryEllipticGroupHom n U V)
    (g : NaryEllipticGroupHom n T U) (f : NaryEllipticGroupHom n S T) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end

end NaryEllipticGroupHom

/-- An equivalence (isomorphism) of `n`-ary elliptic groups. -/
structure NaryEllipticGroupEquiv (n : ℕ) (S T : Type*)
    [NaryEllipticGroup n S] [NaryEllipticGroup n T] extends S ≃ T where
  /-- Preservation of the `n`-ary operation. -/
  map_op' : ∀ a : Fin n → S, toFun (NaryEllipticGroup.op a) = NaryEllipticGroup.op (toFun ∘ a)

namespace NaryEllipticGroupEquiv

/-- The identity equivalence of an `n`-ary elliptic group. -/
def refl (S : Type*) {n : ℕ} [NaryEllipticGroup n S] : NaryEllipticGroupEquiv n S S where
  toEquiv := Equiv.refl S
  map_op' _ := rfl

variable {n : ℕ} {S T U : Type*}
  [NaryEllipticGroup n S] [NaryEllipticGroup n T] [NaryEllipticGroup n U]

instance instEquivLike : EquivLike (NaryEllipticGroupEquiv n S T) S T where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' f g h₁ _ := by
    cases f; cases g; congr; exact Equiv.coe_fn_injective h₁

@[ext]
theorem ext {f g : NaryEllipticGroupEquiv n S T} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem map_op (f : NaryEllipticGroupEquiv n S T) (a : Fin n → S) :
    f (NaryEllipticGroup.op a) = NaryEllipticGroup.op (f ∘ a) :=
  f.map_op' a

/-- Forgetfulness to a morphism of `n`-ary elliptic groups. -/
def toNaryEllipticGroupHom (f : NaryEllipticGroupEquiv n S T) : NaryEllipticGroupHom n S T where
  toFun := f
  map_op' := f.map_op'

/-- The inverse equivalence of an `n`-ary elliptic group isomorphism. -/
def symm (f : NaryEllipticGroupEquiv n S T) : NaryEllipticGroupEquiv n T S where
  toEquiv := f.toEquiv.symm
  map_op' a := by
    apply f.toEquiv.injective
    have hcomp : (f ∘ (f.toEquiv.symm ∘ a)) = a := by
      ext i
      exact f.toEquiv.apply_symm_apply (a i)
    calc
      f (f.toEquiv.symm (NaryEllipticGroup.op a)) = NaryEllipticGroup.op a :=
        f.toEquiv.apply_symm_apply _
      _ = NaryEllipticGroup.op (f ∘ (f.toEquiv.symm ∘ a)) := by rw [hcomp]
      _ = f (NaryEllipticGroup.op (f.toEquiv.symm ∘ a)) := (f.map_op _).symm

/-- Composition of equivalences of `n`-ary elliptic groups. -/
def trans (f : NaryEllipticGroupEquiv n S T) (g : NaryEllipticGroupEquiv n T U) :
    NaryEllipticGroupEquiv n S U where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_op' a := by
    change g (f (NaryEllipticGroup.op a)) = NaryEllipticGroup.op ((g ∘ f) ∘ a)
    rw [f.map_op, g.map_op]
    rfl

end NaryEllipticGroupEquiv

/-! ### Standard n-ary Elliptic Group `nEll_g(G)` -/

/-- The standard `n`-ary elliptic group `nEll_g(G)` associated to an abelian group `G` and
a distinguished element `g : G`, with operation `a₁ * ⋯ * aₙ = g - ∑ i, aᵢ`. -/
@[ext]
structure NEllGroup (n : ℕ) {G : Type*} (g : G) where
  /-- Underlying element of the abelian group `G`. -/
  val : G

namespace NEllGroup

/-- Equivalence between `G` and `NEllGroup n g`. -/
def equiv (n : ℕ) {G : Type*} (g : G) : G ≃ NEllGroup n g where
  toFun := mk
  invFun := val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (n : ℕ) {G : Type*} (g x : G) : equiv n g x = ⟨x⟩ :=
  rfl

@[simp]
theorem equiv_symm_apply (n : ℕ) {G : Type*} (g : G) (x : NEllGroup n g) :
    (equiv n g).symm x = x.val :=
  rfl

/-- Construct the `NaryEllipticGroup n` structure on `NEllGroup n g` from `2 ≤ n`. -/
@[instance_reducible]
def instNaryEllipticGroupOf {G : Type*} [AddCommGroup G] {n : ℕ} (hn : 2 ≤ n) (g : G) :
    NaryEllipticGroup n (NEllGroup n g) where
  op a := ⟨g - ∑ i : Fin n, (a i).val⟩
  two_le := hn
  eg1 σ a := by
    ext
    simp only [Function.comp_apply]
    congr 1
    exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
  eg2 a s := by
    ext
    have hcomp (t : NEllGroup n g) :
        (fun i : Fin n ↦ (consN (by omega) t a i).val) =
          consN (by omega) t.val (fun i ↦ (a i).val) :=
      comp_consN val (by omega) t a
    simp only [hcomp, sum_consN]
    abel
  eg3 x y w z := by
    ext
    have hcons (t : NEllGroup n g) (u : Fin (n - 1) → NEllGroup n g) :
        (fun i : Fin n ↦ (consN (by omega) t u i).val) =
          consN (by omega) t.val (fun i ↦ (u i).val) :=
      comp_consN val (by omega) t u
    have hsnoc (u : Fin (n - 1) → NEllGroup n g) (t : NEllGroup n g) :
        (fun i : Fin n ↦ (snocN (by omega) u t i).val) =
          snocN (by omega) (fun i ↦ (u i).val) t.val :=
      comp_snocN val (by omega) u t
    simp only [hcons, hsnoc, sum_consN, sum_snocN]
    abel

instance instNaryEllipticGroup {G : Type*} [AddCommGroup G] {n : ℕ} [Fact (2 ≤ n)] (g : G) :
    NaryEllipticGroup n (NEllGroup n g) :=
  instNaryEllipticGroupOf Fact.out g

@[simp]
theorem op_val {G : Type*} [AddCommGroup G] {n : ℕ} [Fact (2 ≤ n)] (g : G)
    (a : Fin n → NEllGroup n g) :
    (NaryEllipticGroup.op a).val = g - ∑ i : Fin n, (a i).val :=
  rfl

/-- An additive group homomorphism `f : G →+ H` induces a morphism
`NEllGroup n g →ₑ NEllGroup n (f g)`. -/
def map {G H : Type*} [AddCommGroup G] [AddCommGroup H] {n : ℕ} [Fact (2 ≤ n)]
    {g : G} (f : G →+ H) : NaryEllipticGroupHom n (NEllGroup n g) (NEllGroup n (f g)) where
  toFun x := ⟨f x.val⟩
  map_op' a := by
    ext
    simp only [op_val, Function.comp_apply, map_sub, map_sum]

@[simp]
theorem map_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H] {n : ℕ} [Fact (2 ≤ n)]
    {g : G} (f : G →+ H) (x : NEllGroup n g) : (map f x).val = f x.val :=
  rfl

/-- Concrete sanity check on `NEllGroup 3 (1 : ℤ)`: `2 * 3 * 5 = 1 - (2 + 3 + 5) = -9`. -/
example :
    ((instNaryEllipticGroupOf (by decide : 2 ≤ 3) (1 : ℤ)).op ![⟨2⟩, ⟨3⟩, ⟨5⟩]).val = -9 := by
  decide

end NEllGroup

/-! ### Descending Maps to Abelian Groups -/

section Descent

/-- One-step descended `(n - 1)`-ary operation at basepoint `o : S`:
`a₁ *_{n-1} ⋯ *_{n-1} a_{n-1} := a₁ *_n ⋯ *_n a_{n-1} *_n o`. -/
def descendOp {n : ℕ} {S : Type*} [NaryEllipticGroup n S] (o : S) : (Fin (n - 1) → S) → S :=
  fun a ↦ NaryEllipticGroup.op (snocN (NaryEllipticGroup.one_le S) a o)

theorem descendOp_def {n : ℕ} {S : Type*} [NaryEllipticGroup n S] (o : S)
    (a : Fin (n - 1) → S) :
    descendOp o a = NaryEllipticGroup.op (snocN (NaryEllipticGroup.one_le S) a o) :=
  rfl

/-- One-step descent from an `n`-ary elliptic group (`n ≥ 3`) to an `(n - 1)`-ary elliptic
group at basepoint `o : S`. Defined as a `def` rather than a global `instance` to avoid
typeclass diamonds on `S`. -/
@[instance_reducible]
def descendNaryEllipticGroup {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (o : S) (hn : 3 ≤ n) : NaryEllipticGroup (n - 1) S where
  op := descendOp o
  two_le := by omega
  eg1 σ a := by
    simp only [descendOp]
    rw [← snocN_comp_snocPerm (NaryEllipticGroup.one_le S) a o σ, NaryEllipticGroup.eg1]
  eg2 a s := by
    simp only [descendOp]
    have hcomm (t : S) : snocN (NaryEllipticGroup.one_le S) (consN (by omega) t a) o =
        consN (NaryEllipticGroup.one_le S) t (snocN (by omega) a o) :=
      consN_snocN_comm (by omega) t a o
    rw [hcomm, hcomm, NaryEllipticGroup.op_consN_op_consN]
  eg3 x y w z := by
    simp only [descendOp]
    have hzw : snocN (NaryEllipticGroup.one_le S) (consN (by omega) z w) o =
        consN (NaryEllipticGroup.one_le S) z (snocN (by omega) w o) :=
      consN_snocN_comm (by omega) z w o
    have hzx : snocN (NaryEllipticGroup.one_le S) (consN (by omega) z x) o =
        consN (NaryEllipticGroup.one_le S) z (snocN (by omega) x o) :=
      consN_snocN_comm (by omega) z x o
    have hswap (u : Fin (n - 2) → S) (t : S) :
        NaryEllipticGroup.op (snocN (NaryEllipticGroup.one_le S) (snocN (by omega) u t) o) =
          NaryEllipticGroup.op (snocN (NaryEllipticGroup.one_le S) (snocN (by omega) u o) t) := by
      rw [← snocN_snocN_swap (by omega) u t o, NaryEllipticGroup.eg1]
    rw [hzw, hzx, hswap y, hswap x, hswap y, hswap w]
    exact NaryEllipticGroup.eg3 (snocN (by omega) x o) (snocN (by omega) y o)
      (snocN (by omega) w o) z

@[simp]
theorem descendNaryEllipticGroup_op {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (o : S) (hn : 3 ≤ n) (a : Fin (n - 1) → S) :
    (descendNaryEllipticGroup o hn).op a = descendOp o a :=
  rfl

/-- Functoriality of one-step descent on morphisms: `f : S →ₑ T` induces a morphism
`(S, descendOp o) →ₑ (T, descendOp (f o))`. -/
def descendHom {n : ℕ} {S T : Type*} [NaryEllipticGroup n S] [NaryEllipticGroup n T]
    (o : S) (hn : 3 ≤ n) (f : NaryEllipticGroupHom n S T) :
    @NaryEllipticGroupHom (n - 1) S T
      (descendNaryEllipticGroup o hn) (descendNaryEllipticGroup (f o) hn) :=
  let _ := descendNaryEllipticGroup o hn
  let _ := descendNaryEllipticGroup (f o) hn
  { toFun := f
    map_op' := fun a ↦ by
      change f (descendOp o a) = descendOp (f o) (f ∘ a)
      simp only [descendOp, NaryEllipticGroupHom.map_snocN] }

@[simp]
theorem descendHom_apply {n : ℕ} {S T : Type*} [NaryEllipticGroup n S] [NaryEllipticGroup n T]
    (o : S) (hn : 3 ≤ n) (f : NaryEllipticGroupHom n S T) (x : S) :
    (let _ := descendNaryEllipticGroup o hn
     let _ := descendNaryEllipticGroup (f o) hn
     (descendHom o hn f : S → T) x) = f x :=
  rfl

theorem descendHom_id {n : ℕ} {S : Type*} [NaryEllipticGroup n S] (o : S) (hn : 3 ≤ n) :
    descendHom o hn (NaryEllipticGroupHom.id S) =
      @NaryEllipticGroupHom.id S (n - 1) (descendNaryEllipticGroup o hn) :=
  rfl

theorem descendHom_comp {n : ℕ} {S T U : Type*}
    [NaryEllipticGroup n S] [NaryEllipticGroup n T] [NaryEllipticGroup n U]
    (o : S) (hn : 3 ≤ n) (g : NaryEllipticGroupHom n T U) (f : NaryEllipticGroupHom n S T) :
    descendHom o hn (g.comp f) =
      @NaryEllipticGroupHom.comp (n - 1) S T U
        (descendNaryEllipticGroup o hn)
        (descendNaryEllipticGroup (f o) hn)
        (descendNaryEllipticGroup (g (f o)) hn)
        (descendHom (f o) hn g) (descendHom o hn f) :=
  rfl

/-- Lightweight wrapper equipping `S` with the descended `(n - 1)`-ary elliptic group
structure at basepoint `o : S`. -/
@[ext]
structure DescendGroup (n : ℕ) (S : Type*) [NaryEllipticGroup n S] (o : S) where
  /-- Underlying element of `S`. -/
  val : S

namespace DescendGroup

/-- Equivalence between `S` and `DescendGroup n S o`. -/
def equiv (n : ℕ) (S : Type*) [NaryEllipticGroup n S] (o : S) : S ≃ DescendGroup n S o where
  toFun := mk; invFun := val; left_inv _ := rfl; right_inv _ := rfl

/-- Construct the `(n - 1)`-ary elliptic group structure on `DescendGroup n S o` from `3 ≤ n`. -/
@[instance_reducible]
def instNaryEllipticGroupOf {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (o : S) (hn : 3 ≤ n) : NaryEllipticGroup (n - 1) (DescendGroup n S o) where
  op a := ⟨(descendNaryEllipticGroup (n := n) o hn).op (fun i ↦ (a i).val)⟩
  two_le := (descendNaryEllipticGroup (n := n) o hn).two_le
  eg1 σ a := by
    ext; exact (descendNaryEllipticGroup (n := n) o hn).eg1 σ (fun i ↦ (a i).val)
  eg2 a s := by
    ext
    have hcomp (t : DescendGroup n S o) :
        (fun i : Fin (n - 1) ↦ (consN (by omega) t a i).val) =
          consN (by omega) t.val (fun i ↦ (a i).val) :=
      comp_consN DescendGroup.val (by omega) t a
    dsimp only; rw [hcomp, hcomp]
    exact (descendNaryEllipticGroup (n := n) o hn).eg2 (fun i ↦ (a i).val) s.val
  eg3 x y w z := by
    ext
    have h1n : 1 ≤ n - 1 := by omega
    have hcons (t : DescendGroup n S o) (u : Fin ((n - 1) - 1) → DescendGroup n S o) :
        (fun i : Fin (n - 1) ↦ (consN h1n t u i).val) =
          consN h1n t.val (fun i ↦ (u i).val) :=
      comp_consN DescendGroup.val h1n t u
    have hsnoc (u : Fin ((n - 1) - 1) → DescendGroup n S o) (t : DescendGroup n S o) :
        (fun i : Fin (n - 1) ↦ (snocN h1n u t i).val) =
          snocN h1n (fun i ↦ (u i).val) t.val :=
      comp_snocN DescendGroup.val h1n u t
    dsimp only
    rw [hcons z w, hcons z x, hsnoc y, hsnoc x, hsnoc y, hsnoc w]
    exact (descendNaryEllipticGroup (n := n) o hn).eg3 (fun i ↦ (x i).val)
      (fun i ↦ (y i).val) (fun i ↦ (w i).val) z.val

instance instNaryEllipticGroup {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    [Fact (3 ≤ n)] (o : S) : NaryEllipticGroup (n - 1) (DescendGroup n S o) :=
  instNaryEllipticGroupOf o Fact.out

/-- Functorial map on `DescendGroup` induced by an `n`-ary elliptic group morphism. -/
def map {n : ℕ} {S T : Type*} [NaryEllipticGroup n S] [NaryEllipticGroup n T]
    [Fact (3 ≤ n)] (o : S) (f : NaryEllipticGroupHom n S T) :
    NaryEllipticGroupHom (n - 1) (DescendGroup n S o) (DescendGroup n T (f o)) where
  toFun x := ⟨f x.val⟩
  map_op' a := by
    ext
    exact f.map_snocN (NaryEllipticGroup.one_le (n := n) S) (fun i ↦ (a i).val) o

end DescendGroup

/-! ### Iterated Descent to Binary Elliptic Groups -/

/-- Apply one-step descent `k` times to an `(m + k)`-ary operation along `bo : Fin k → S`. -/
def iterStepOp {S : Type*} :
    ∀ (k : ℕ) {m : ℕ}, ((Fin (m + k) → S) → S) → (Fin k → S) → (Fin m → S) → S
  | 0, _, op, _ => op
  | k + 1, _, op, bo => iterStepOp k (fun a ↦ op (Fin.snoc a (bo 0))) (Fin.tail bo)

theorem iterStepOp_eq_op_append_rev {S : Type*} :
    ∀ (k : ℕ) {m : ℕ} (op : (Fin (m + k) → S) → S) (bo : Fin k → S) (a : Fin m → S),
      iterStepOp k op bo a = op (Fin.append a (bo ∘ Fin.rev))
  | 0, _, op, _, a => by simp only [iterStepOp, Fin.append_right_nil _ _ rfl]; rfl
  | k + 1, _, op, bo, a => by
    rw [iterStepOp, iterStepOp_eq_op_append_rev k _ (Fin.tail bo) a]
    congr 1; rw [← Fin.append_snoc, ← Fin.cons_comp_rev, Fin.cons_self_tail]

/-- Iterated descent operation `*^{bo} := *_3^{o_{n-2}} ∘ ⋯ ∘ *_n^{o_1}` along
`bo : Fin (n - 2) → S`, yielding a binary operation on `S`. For `n = 2`, this is `op`. -/
def iterDescendOp {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (bo : Fin (n - 2) → S) (a : Fin 2 → S) : S :=
  iterStepOp (n - 2)
    (fun x ↦ NaryEllipticGroup.op
      (x ∘ Fin.cast (by have := NaryEllipticGroup.two_le S (n := n); omega : n = 2 + (n - 2))))
    bo a

/-- For `n = 2`, `iterDescendOp` coincides with the original operation `op`. -/
theorem iterDescendOp_two {S : Type*} [NaryEllipticGroup 2 S]
    (bo : Fin 0 → S) (a : Fin 2 → S) :
    iterDescendOp (n := 2) bo a = NaryEllipticGroup.op a := rfl

/-- Key representation of iterated descent: `a *^{bo} b = op (a, b, bo₀, ..., bo_{n-3})`. -/
theorem iterDescend_eq_op_append {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (bo : Fin (n - 2) → S) (a : Fin 2 → S) :
    iterDescendOp bo a =
      NaryEllipticGroup.op
        (Fin.append a bo ∘
          Fin.cast (by have := NaryEllipticGroup.two_le S (n := n); omega : n = 2 + (n - 2))) := by
  have h2 : 2 ≤ n := NaryEllipticGroup.two_le S
  rw [iterDescendOp, iterStepOp_eq_op_append_rev]
  have hperm : Fin.append a (bo ∘ Fin.rev) ∘ Fin.cast (by omega : n = 2 + (n - 2)) =
      (Fin.append a bo ∘ Fin.cast (by omega : n = 2 + (n - 2))) ∘
        (((Fin.castOrderIso (by omega : n = 2 + (n - 2))).toEquiv.trans
          (appendPerm (Equiv.refl (Fin 2)) (revPerm (n - 2)))).trans
            (Fin.castOrderIso (by omega : 2 + (n - 2) = n)).toEquiv) := by
    ext ⟨k, hk⟩
    have h := congrFun (append_comp_appendPerm a bo (Equiv.refl (Fin 2)) (revPerm (n - 2)))
      ⟨k, by omega⟩
    simpa [revPerm] using h.symm
  rw [hperm, NaryEllipticGroup.eg1]

/-- One-step recursion for `iterDescendOp` when `3 ≤ n`. -/
theorem iterDescendOp_succ {n : ℕ} {S : Type*} [NaryEllipticGroup n S] (hn : 3 ≤ n)
    (bo : Fin (n - 2) → S) (a : Fin 2 → S) :
    iterDescendOp bo a =
      @iterDescendOp (n - 1) S (descendNaryEllipticGroup (bo ⟨0, by omega⟩) hn)
        (fun i ↦ bo ⟨i.1 + 1, by omega⟩) a := by
  have h2 : 2 ≤ n := NaryEllipticGroup.two_le S
  have hL := iterDescend_eq_op_append bo a
  have hR := @iterDescend_eq_op_append (n - 1) S
    (descendNaryEllipticGroup (bo ⟨0, by omega⟩) hn) (fun i ↦ bo ⟨i.1 + 1, by omega⟩) a
  rw [hL, hR]
  simp only [descendNaryEllipticGroup_op, descendOp]
  let f : Fin n → Fin n := fun i ↦
    if h1 : i.1 < 2 then i else if h2' : i.1 = n - 1 then ⟨2, by omega⟩ else ⟨i.1 + 1, by omega⟩
  let g : Fin n → Fin n := fun i ↦
    if h1 : i.1 < 2 then i else if h2' : i.1 = 2 then ⟨n - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  let σ : Equiv.Perm (Fin n) :=
    { toFun := f, invFun := g
      left_inv := fun ⟨k, hk⟩ ↦ by
        dsimp only [f, g]
        by_cases h1 : k < 2
        · simp [h1]
        · by_cases h2' : k = n - 1
          · subst h2'; simp [show ¬ n - 1 < 2 by omega]
          · simp [h1, h2', show ¬ k + 1 < 2 by omega, show k + 1 ≠ 2 by omega]
      right_inv := fun ⟨k, hk⟩ ↦ by
        dsimp only [f, g]
        by_cases h1 : k < 2
        · simp [h1]
        · by_cases h2' : k = 2
          · subst h2'; simp [show ¬ n - 1 < 2 by omega]
          · have hge2 : ¬ k - 1 < 2 := by omega
            have hne : k - 1 ≠ n - 1 := by omega
            rw [dite_eq_right h1, dite_eq_right h2']; dsimp only
            rw [dite_eq_right hge2, dite_eq_right hne]
            apply Fin.ext; dsimp only; omega }
  have hperm :
      snocN (NaryEllipticGroup.one_le S)
          (Fin.append a (fun i : Fin ((n - 1) - 2) ↦ bo ⟨i.1 + 1, by omega⟩) ∘
            Fin.cast (by omega : n - 1 = 2 + ((n - 1) - 2)))
          (bo ⟨0, by omega⟩) =
        (Fin.append a bo ∘ Fin.cast (by omega : n = 2 + (n - 2))) ∘ σ := by
    ext ⟨k, hk⟩
    simp only [snocN_apply, Function.comp_apply, Fin.cast_mk, append_apply]
    by_cases hk2 : k < 2
    · have hσ : σ ⟨k, hk⟩ = ⟨k, hk⟩ := by ext; simp [σ, f, hk2]
      have hkn : k < n - 1 := by omega
      simp [hk2, hkn, hσ]
    · by_cases hlast : k = n - 1
      · subst hlast
        have hσ : σ ⟨n - 1, hk⟩ = ⟨2, by omega⟩ := by ext; simp [σ, f, hk2]
        simp [hσ]
      · have hkn : k < n - 1 := by omega
        have hσ : σ ⟨k, hk⟩ = ⟨k + 1, by omega⟩ := by ext; simp [σ, f, hk2, hlast]
        have hge2 : ¬ k + 1 < 2 := by omega
        simp only [dite_eq_left hkn, dite_eq_right hk2, hσ, dite_eq_right hge2, Fin.val_cast]
        congr 1; ext; dsimp only; omega
  rw [hperm, NaryEllipticGroup.eg1]

/-- Iterated descent along `bo : Fin (n - 2) → S` gives a binary elliptic group structure
on `S`. Defined as a `def` rather than a global `instance` to avoid diamonds on `S`. -/
@[instance_reducible]
def iterDescendNaryEllipticGroup {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (bo : Fin (n - 2) → S) : NaryEllipticGroup 2 S where
  op := iterDescendOp bo
  two_le := le_refl 2
  eg1 σ a := by
    have h2 : 2 ≤ n := NaryEllipticGroup.two_le S
    simp only [iterDescend_eq_op_append]
    let τ : Equiv.Perm (Fin n) :=
      ((Fin.castOrderIso (by omega : n = 2 + (n - 2))).toEquiv.trans
        (appendPerm σ (Equiv.refl (Fin (n - 2))))).trans
          (Fin.castOrderIso (by omega : 2 + (n - 2) = n)).toEquiv
    have hperm : Fin.append (a ∘ σ) bo ∘ Fin.cast (by omega : n = 2 + (n - 2)) =
        (Fin.append a bo ∘ Fin.cast (by omega : n = 2 + (n - 2))) ∘ τ := by
      ext ⟨k, hk⟩
      have h := congrFun (append_comp_appendPerm a bo σ (Equiv.refl (Fin (n - 2)))) ⟨k, by omega⟩
      simpa [τ] using h.symm
    rw [hperm, NaryEllipticGroup.eg1]
  eg2 a s := by
    have h2 : 2 ≤ n := NaryEllipticGroup.two_le S
    simp only [iterDescend_eq_op_append]
    let bo' : Fin (n - 1) → S :=
      Fin.append a bo ∘ Fin.cast (by omega : n - 1 = 1 + (n - 2))
    have hcons (t : S) :
        Fin.append (consN (by decide) t a) bo ∘ Fin.cast (by omega : n = 2 + (n - 2)) =
          consN (NaryEllipticGroup.one_le S) t bo' := by
      ext ⟨k, hk⟩
      simp only [Function.comp_apply, Fin.cast_mk, append_apply, consN_apply, bo']
      rcases k with _ | _ | k
      · simp
      · simp
      · simp [show ¬ k + 2 < 2 by omega, show ¬ k + 1 < 1 by omega]
    rw [hcons s, hcons (NaryEllipticGroup.op (consN (NaryEllipticGroup.one_le S) s bo')),
      NaryEllipticGroup.op_consN_op_consN]
  eg3 x y w z := by
    have h2 : 2 ≤ n := NaryEllipticGroup.two_le S
    simp only [iterDescend_eq_op_append]
    let x' : Fin (n - 1) → S := Fin.append x bo ∘ Fin.cast (by omega : n - 1 = 1 + (n - 2))
    let y' : Fin (n - 1) → S := Fin.append y bo ∘ Fin.cast (by omega : n - 1 = 1 + (n - 2))
    let w' : Fin (n - 1) → S := Fin.append w bo ∘ Fin.cast (by omega : n - 1 = 1 + (n - 2))
    have hcons (t : S) (u : Fin 1 → S) :
        Fin.append (consN (by decide) t u) bo ∘ Fin.cast (by omega : n = 2 + (n - 2)) =
          consN (NaryEllipticGroup.one_le S) t
            (Fin.append u bo ∘ Fin.cast (by omega : n - 1 = 1 + (n - 2))) := by
      ext ⟨k, hk⟩
      simp only [Function.comp_apply, Fin.cast_mk, append_apply, consN_apply]
      rcases k with _ | _ | k
      · simp
      · simp
      · simp [show ¬ k + 2 < 2 by omega, show ¬ k + 1 < 1 by omega]
    have hsnoc (u : Fin 1 → S) (t : S) :
        NaryEllipticGroup.op
            (Fin.append (snocN (by decide) u t) bo ∘ Fin.cast (by omega : n = 2 + (n - 2))) =
          NaryEllipticGroup.op
            (snocN (NaryEllipticGroup.one_le S)
              (Fin.append u bo ∘ Fin.cast (by omega : n - 1 = 1 + (n - 2))) t) := by
      rw [NaryEllipticGroup.op_snocN_eq_op_consN]
      let τ : Equiv.Perm (Fin n) :=
        ((Fin.castOrderIso (by omega : n = 2 + (n - 2))).toEquiv.trans
          (appendPerm (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin (n - 2))))).trans
            (Fin.castOrderIso (by omega : 2 + (n - 2) = n)).toEquiv
      have hperm :
          Fin.append (snocN (by decide) u t) bo ∘ Fin.cast (by omega : n = 2 + (n - 2)) =
            (Fin.append (consN (by decide) t u) bo ∘ Fin.cast (by omega : n = 2 + (n - 2))) ∘
              τ := by
        ext ⟨k, hk⟩
        have happ := congrFun
          (append_comp_appendPerm (consN (by decide) t u) bo
            (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin (n - 2)))) ⟨k, by omega⟩
        have hswap : consN (by decide : 1 ≤ 2) t u ∘ Equiv.swap (0 : Fin 2) 1 =
            snocN (by decide : 1 ≤ 2) u t := by
          ext i; fin_cases i <;> simp [snocN_apply]
        rw [hswap] at happ
        simpa [τ] using happ.symm
      rw [hperm, NaryEllipticGroup.eg1, hcons]
    rw [hcons z w, hcons z x, hsnoc y, hsnoc x, hsnoc y, hsnoc w]
    exact NaryEllipticGroup.eg3 x' y' w' z

@[simp]
theorem iterDescendNaryEllipticGroup_op {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (bo : Fin (n - 2) → S) (a : Fin 2 → S) :
    (iterDescendNaryEllipticGroup bo).op a = iterDescendOp bo a := rfl

/-- A morphism `f : S →ₑ T` induces a binary elliptic group morphism along iterated descent. -/
def iterDescendHom {n : ℕ} {S T : Type*} [NaryEllipticGroup n S] [NaryEllipticGroup n T]
    (bo : Fin (n - 2) → S) (f : NaryEllipticGroupHom n S T) :
    @NaryEllipticGroupHom 2 S T
      (iterDescendNaryEllipticGroup bo) (iterDescendNaryEllipticGroup (f ∘ bo)) :=
  let _ := iterDescendNaryEllipticGroup bo
  let _ := iterDescendNaryEllipticGroup (f ∘ bo)
  { toFun := f
    map_op' := fun a ↦ by
      change f (iterDescendOp bo a) = iterDescendOp (f ∘ bo) (f ∘ a)
      have h2S : 2 ≤ n := NaryEllipticGroup.two_le S
      have h2T : 2 ≤ n := NaryEllipticGroup.two_le T
      rw [iterDescend_eq_op_append, iterDescend_eq_op_append, f.map_op]
      congr 1; ext ⟨k, hk⟩; simp only [Function.comp_apply, Fin.cast_mk, append_apply]
      split_ifs <;> rfl }

/-! ### Descended Abelian Group Structure -/

/-- For any `bo : Fin (n - 2) → S` and `o : S`, the operation
`a +_{bo} b := o *^{bo} (a *^{bo} b)` defines an abelian group structure on `S` with
zero `o` and negation `-a := (o *^{bo} o) *^{bo} a`. Defined as a `def` rather than a global
`instance` to avoid typeclass diamonds on `S`. -/
@[instance_reducible]
def descendedAddCommGroup {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (bo : Fin (n - 2) → S) (o : S) : AddCommGroup S :=
  let g2 : NaryEllipticGroup 2 S := iterDescendNaryEllipticGroup bo
  let addFn : S → S → S := fun a b ↦ g2.op ![o, g2.op ![a, b]]
  let negFn : S → S := fun a ↦ g2.op ![g2.op ![o, o], a]
  let nsmulFn : ℕ → S → S := @nsmulRec S ⟨o⟩ ⟨addFn⟩
  { add := addFn, zero := o, neg := negFn, nsmul := nsmulFn
    zsmul := @zsmulRec S ⟨o⟩ ⟨addFn⟩ ⟨negFn⟩ nsmulFn
    nsmul_zero := fun _ ↦ rfl, nsmul_succ := fun _ _ ↦ rfl
    zsmul_zero' := fun _ ↦ rfl, zsmul_succ' := fun _ _ ↦ rfl, zsmul_neg' := fun _ _ ↦ rfl
    add_assoc := fun a b c ↦ by
      change g2.op ![o, g2.op ![g2.op ![o, g2.op ![a, b]], c]] =
        g2.op ![o, g2.op ![a, g2.op ![o, g2.op ![b, c]]]]
      congr 1; ext i; fin_cases i
      · rfl
      · dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [@NaryEllipticGroup.op_two_comm S g2 _ c,
          @NaryEllipticGroup.op_two_shuffle S g2 c o a b,
          @NaryEllipticGroup.op_two_comm S g2 a c,
          @NaryEllipticGroup.op_two_shuffle S g2 b o c a,
          @NaryEllipticGroup.op_two_comm S g2 c b]
    zero_add := fun a ↦ by
      change g2.op ![o, g2.op ![o, a]] = a; exact @NaryEllipticGroup.op_two_invol_left S g2 o a
    add_zero := fun a ↦ by
      change g2.op ![o, g2.op ![a, o]] = a
      rw [@NaryEllipticGroup.op_two_comm S g2 a o, @NaryEllipticGroup.op_two_invol_left S g2]
    add_comm := fun a b ↦ by
      change g2.op ![o, g2.op ![a, b]] = g2.op ![o, g2.op ![b, a]]
      rw [@NaryEllipticGroup.op_two_comm S g2 a b]
    neg_add_cancel := fun a ↦ by
      change g2.op ![o, g2.op ![g2.op ![g2.op ![o, o], a], a]] = o
      rw [@NaryEllipticGroup.op_two_invol_right S g2 a _,
        @NaryEllipticGroup.op_two_invol_left S g2 o o] }

/-- Lightweight wrapper equipping `S` with the descended abelian group structure
`descendedAddCommGroup bo o`. -/
@[ext]
structure DescendedAddGroup {n : ℕ} (S : Type*) [NaryEllipticGroup n S]
    (bo : Fin (n - 2) → S) (o : S) where
  /-- Underlying element of `S`. -/
  val : S

namespace DescendedAddGroup

/-- Equivalence between `S` and `DescendedAddGroup S bo o`. -/
def equiv {n : ℕ} (S : Type*) [NaryEllipticGroup n S] (bo : Fin (n - 2) → S) (o : S) :
    S ≃ DescendedAddGroup S bo o where
  toFun := mk; invFun := val; left_inv _ := rfl; right_inv _ := rfl

instance instAddCommGroup {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (bo : Fin (n - 2) → S) (o : S) : AddCommGroup (DescendedAddGroup S bo o) :=
  let g := descendedAddCommGroup bo o
  { add := fun a b ↦ ⟨g.add a.val b.val⟩, zero := ⟨g.zero⟩, neg := fun a ↦ ⟨g.neg a.val⟩
    sub := fun a b ↦ ⟨g.sub a.val b.val⟩, nsmul := fun k a ↦ ⟨g.nsmul k a.val⟩
    zsmul := fun k a ↦ ⟨g.zsmul k a.val⟩
    add_assoc := fun a b c ↦ by ext; exact g.add_assoc a.val b.val c.val
    zero_add := fun a ↦ by ext; exact g.zero_add a.val
    add_zero := fun a ↦ by ext; exact g.add_zero a.val
    add_comm := fun a b ↦ by ext; exact g.add_comm a.val b.val
    neg_add_cancel := fun a ↦ by ext; exact g.neg_add_cancel a.val
    sub_eq_add_neg := fun a b ↦ by ext; exact g.sub_eq_add_neg a.val b.val
    nsmul_zero := fun a ↦ by ext; exact g.nsmul_zero a.val
    nsmul_succ := fun k a ↦ by ext; exact g.nsmul_succ k a.val
    zsmul_zero' := fun a ↦ by ext; exact g.zsmul_zero' a.val
    zsmul_succ' := fun k a ↦ by ext; exact g.zsmul_succ' k a.val
    zsmul_neg' := fun k a ↦ by ext; exact g.zsmul_neg' k a.val }

@[simp]
theorem zero_val {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (bo : Fin (n - 2) → S) (o : S) : (0 : DescendedAddGroup S bo o).val = o := rfl

@[simp]
theorem add_val {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (bo : Fin (n - 2) → S) (o : S) (a b : DescendedAddGroup S bo o) :
    (a + b).val = iterDescendOp bo ![o, iterDescendOp bo ![a.val, b.val]] := rfl

@[simp]
theorem neg_val {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (bo : Fin (n - 2) → S) (o : S) (a : DescendedAddGroup S bo o) :
    (-a).val = iterDescendOp bo ![iterDescendOp bo ![o, o], a.val] := rfl

/-- A morphism `f : S →ₑ T` induces an additive group homomorphism between the
descended abelian groups `(S, +_{bo})` and `(T, +_{f ∘ bo})`. -/
def map {n : ℕ} {S T : Type*} [NaryEllipticGroup n S] [NaryEllipticGroup n T]
    (bo : Fin (n - 2) → S) (o : S) (f : NaryEllipticGroupHom n S T) :
    DescendedAddGroup S bo o →+ DescendedAddGroup T (f ∘ bo) (f o) where
  toFun x := ⟨f x.val⟩
  map_zero' := rfl
  map_add' x y := by
    ext; simp only [add_val]
    let _ := iterDescendNaryEllipticGroup bo
    let _ := iterDescendNaryEllipticGroup (f ∘ bo)
    have h1 : f (iterDescendOp bo ![x.val, y.val]) =
        iterDescendOp (f ∘ bo) ![f x.val, f y.val] := by
      have h := (iterDescendHom bo f).map_op' ![x.val, y.val]
      change f (iterDescendOp bo ![x.val, y.val]) =
        iterDescendOp (f ∘ bo) (f ∘ ![x.val, y.val]) at h
      rwa [show f ∘ ![x.val, y.val] = ![f x.val, f y.val] from by ext i; fin_cases i <;> rfl]
        at h
    have h2 := (iterDescendHom bo f).map_op' ![o, iterDescendOp bo ![x.val, y.val]]
    change f (iterDescendOp bo ![o, iterDescendOp bo ![x.val, y.val]]) =
      iterDescendOp (f ∘ bo) (f ∘ ![o, iterDescendOp bo ![x.val, y.val]]) at h2
    rw [h2]; congr 1; ext i; fin_cases i <;> [rfl; exact h1]

/-- Shifting one argument of `op` to `o` adds that argument in `DescendedAddGroup S bo o`. -/
theorem op_snocN_add {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (bo : Fin (n - 2) → S) (o : S) (x : Fin (n - 1) → S) (c : S) :
    (⟨NaryEllipticGroup.op (snocN (NaryEllipticGroup.one_le S) x c)⟩ :
        DescendedAddGroup S bo o) + ⟨c⟩ =
      ⟨NaryEllipticGroup.op (snocN (NaryEllipticGroup.one_le S) x o)⟩ := by
  ext; simp only [add_val]
  have h2 : 2 ≤ n := NaryEllipticGroup.two_le S
  by_cases hn2 : n = 2
  · subst hn2
    have hsnoc (t : S) : snocN (NaryEllipticGroup.one_le S) x t = ![x 0, t] := by
      ext i; fin_cases i <;> simp [snocN_apply]
    rw [hsnoc c, hsnoc o, iterDescendOp_two, iterDescendOp_two]
    rw [NaryEllipticGroup.op_two_invol_right, NaryEllipticGroup.op_two_comm]
  · have hn3 : 3 ≤ n := by omega
    have happend (u v : S) :
        iterDescendOp bo ![u, v] =
          NaryEllipticGroup.op
            (snocN (NaryEllipticGroup.one_le S) (snocN (by omega) bo u) v) := by
      rw [iterDescend_eq_op_append]
      let f : Fin n → Fin n := fun i ↦
        if h0 : i.1 = 0 then ⟨n - 2, by omega⟩
        else if h1 : i.1 = 1 then ⟨n - 1, by omega⟩
        else ⟨i.1 - 2, by omega⟩
      let g : Fin n → Fin n := fun i ↦
        if hpen : i.1 = n - 2 then ⟨0, by omega⟩
        else if hlast : i.1 = n - 1 then ⟨1, by omega⟩
        else ⟨i.1 + 2, by omega⟩
      let σ : Equiv.Perm (Fin n) :=
        { toFun := f, invFun := g
          left_inv := fun ⟨k, hk⟩ ↦ by
            dsimp only [f, g]
            rcases k with _ | _ | k
            · simp
            · simp [show n - 1 ≠ n - 2 by omega]
            · simp [show k ≠ n - 2 by omega, show k ≠ n - 1 by omega]
          right_inv := fun ⟨k, hk⟩ ↦ by
            dsimp only [f, g]
            by_cases hpen : k = n - 2
            · subst hpen; simp
            · by_cases hlast : k = n - 1
              · subst hlast; simp [show n - 1 ≠ n - 2 by omega]
              · simp [hpen, hlast, show k + 2 ≠ 1 by omega] }
      have hperm :
          Fin.append ![u, v] bo ∘ Fin.cast (by omega : n = 2 + (n - 2)) =
            snocN (NaryEllipticGroup.one_le S) (snocN (by omega) bo u) v ∘ σ := by
        ext ⟨k, hk⟩
        simp only [Function.comp_apply, Fin.cast_mk, append_apply, snocN_apply]
        rcases k with _ | _ | k
        · have hσ : σ ⟨0, hk⟩ = ⟨n - 2, by omega⟩ := by ext; simp [σ, f]
          rw [hσ]; simp [show n - 2 < n - 1 by omega, show ¬ n - 2 < n - 1 - 1 by omega]
        · have hσ : σ ⟨1, hk⟩ = ⟨n - 1, by omega⟩ := by ext; simp [σ, f]
          rw [hσ]; simp
        · have hkn : k < n - 2 := by omega
          have hσ : σ ⟨k + 2, hk⟩ = ⟨k, by omega⟩ := by ext; simp [σ, f]
          rw [hσ]
          simp [show ¬ k + 2 < 2 by omega, show k < n - 1 by omega, show k < n - 1 - 1 by omega]
      rw [hperm, NaryEllipticGroup.eg1]
    have hcomm (u v : S) :
        NaryEllipticGroup.op (snocN (NaryEllipticGroup.one_le S) (snocN (by omega) bo u) v) =
          NaryEllipticGroup.op (snocN (NaryEllipticGroup.one_le S) (snocN (by omega) bo v) u) := by
      rw [← snocN_snocN_swap (by omega) bo u v, NaryEllipticGroup.eg1]
    rw [happend o _, happend _ c, hcomm _ c, NaryEllipticGroup.op_snocN_eq_op_consN _ x c]
    rw [NaryEllipticGroup.eg3 (snocN (by omega) bo o) (snocN (by omega) bo c) x c]
    have hinner :
        NaryEllipticGroup.op (consN (NaryEllipticGroup.one_le S) c (snocN (by omega) bo o)) =
          NaryEllipticGroup.op
            (consN (NaryEllipticGroup.one_le S) o (snocN (by omega) bo c)) := by
      have hswap : consN (NaryEllipticGroup.one_le S) c (snocN (by omega) bo o) ∘
          Equiv.swap ⟨0, NaryEllipticGroup.one_le S⟩ ⟨n - 1, by omega⟩ =
          consN (NaryEllipticGroup.one_le S) o (snocN (by omega) bo c) := by
        ext ⟨k, hk⟩
        simp only [Function.comp_apply, Equiv.swap_apply_def, consN_apply, snocN_apply]
        by_cases hk0 : k = 0
        · subst hk0
          rw [ite_eq_left rfl]; dsimp only
          rw [dite_eq_right (show ¬ n - 1 = 0 by omega),
            dite_eq_right (show ¬ (n - 1) - 1 < n - 1 - 1 by omega), dite_eq_left rfl]
        · by_cases hkn : k = n - 1
          · subst hkn
            have hne : (⟨n - 1, hk⟩ : Fin n) ≠ ⟨0, NaryEllipticGroup.one_le S⟩ :=
              fun h ↦ hk0 (congrArg Fin.val h)
            rw [ite_eq_right hne, ite_eq_left rfl]; dsimp only
            rw [dite_eq_left rfl, dite_eq_right hk0,
              dite_eq_right (show ¬ (n - 1) - 1 < n - 1 - 1 by omega)]
          · have hne1 : (⟨k, hk⟩ : Fin n) ≠ ⟨0, NaryEllipticGroup.one_le S⟩ :=
              fun h ↦ hk0 (congrArg Fin.val h)
            have hne2 : (⟨k, hk⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
              fun h ↦ hkn (congrArg Fin.val h)
            rw [ite_eq_right hne1, ite_eq_right hne2]; dsimp only
            have hk' : k - 1 < n - 1 - 1 := by omega
            rw [dite_eq_right hk0, dite_eq_right hk0, dite_eq_left hk', dite_eq_left hk']
      rw [← hswap, NaryEllipticGroup.eg1]
    rw [hinner, NaryEllipticGroup.op_snocN_op_consN]

/-- Every `n`-ary elliptic group operation equals `op (fun _ ↦ o) - ∑ i, a i` inside
`DescendedAddGroup S bo o`. -/
theorem op_eq_const_sub_sum {n : ℕ} {S : Type*} [NaryEllipticGroup n S]
    (bo : Fin (n - 2) → S) (o : S) (a : Fin n → S) :
    (⟨NaryEllipticGroup.op a⟩ : DescendedAddGroup S bo o) =
      ⟨NaryEllipticGroup.op (fun _ : Fin n ↦ o)⟩ -
        ∑ i : Fin n, (⟨a i⟩ : DescendedAddGroup S bo o) := by
  have h2 : 2 ≤ n := NaryEllipticGroup.two_le (n := n) S
  suffices h :
      (⟨NaryEllipticGroup.op a⟩ : DescendedAddGroup S bo o) +
          ∑ i : Fin n, (⟨a i⟩ : DescendedAddGroup S bo o) =
        ⟨NaryEllipticGroup.op (fun _ : Fin n ↦ o)⟩ from
    eq_sub_of_add_eq h
  have step (k : ℕ) (hk : k ≤ n) :
      (⟨NaryEllipticGroup.op a⟩ : DescendedAddGroup S bo o) +
          ∑ i : Fin n, (if i.1 < k then (⟨a i⟩ : DescendedAddGroup S bo o) else 0) =
        ⟨NaryEllipticGroup.op (fun i : Fin n ↦ if i.1 < k then o else a i)⟩ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < n := hk
      have hsum :
          (∑ i : Fin n, if i.1 < k + 1 then (⟨a i⟩ : DescendedAddGroup S bo o) else 0) =
            (∑ i : Fin n, if i.1 < k then (⟨a i⟩ : DescendedAddGroup S bo o) else 0) +
              ⟨a ⟨k, hk'⟩⟩ := by
        have hsplit : ∀ i : Fin n,
            (if i.1 < k + 1 then (⟨a i⟩ : DescendedAddGroup S bo o) else 0) =
              (if i.1 < k then (⟨a i⟩ : DescendedAddGroup S bo o) else 0) +
                (if i = ⟨k, hk'⟩ then (⟨a ⟨k, hk'⟩⟩ : DescendedAddGroup S bo o) else 0) := by
          intro i
          by_cases h1 : i.1 < k
          · have hne : i ≠ ⟨k, hk'⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl _ h1
            simp [h1, Nat.lt_succ_of_lt h1, hne]
          · by_cases h2' : i = ⟨k, hk'⟩
            · subst h2'; simp
            · have hne' : i.1 ≠ k := fun h ↦ h2' (Fin.ext h)
              have h3 : ¬ i.1 < k + 1 := fun hlt ↦ hne' (by omega)
              simp [h1, h2', h3]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum, ← add_assoc, ih (Nat.le_of_lt hk')]
      let f : Fin n → S := fun i ↦ if i.1 < k then o else a i
      let x : Fin (n - 1) → S :=
        fun j ↦ f ((Equiv.swap ⟨k, hk'⟩ ⟨n - 1, by omega⟩) ⟨j.1, by omega⟩)
      have hbefore : NaryEllipticGroup.op f =
          NaryEllipticGroup.op (snocN (NaryEllipticGroup.one_le S) x (a ⟨k, hk'⟩)) := by
        rw [← NaryEllipticGroup.op_swap ⟨k, hk'⟩ ⟨n - 1, by omega⟩ f]
        congr 1; ext ⟨j, hj⟩; simp only [Function.comp_apply, snocN_apply]
        split_ifs with hlt
        · rfl
        · have hjn : j = n - 1 := by omega
          subst hjn; simp [f, Equiv.swap_apply_right]
      have hafter :
          NaryEllipticGroup.op (fun i : Fin n ↦ if i.1 < k + 1 then o else a i) =
            NaryEllipticGroup.op (snocN (NaryEllipticGroup.one_le S) x o) := by
        rw [← NaryEllipticGroup.op_swap ⟨k, hk'⟩ ⟨n - 1, by omega⟩
          (fun i : Fin n ↦ if i.1 < k + 1 then o else a i)]
        congr 1; ext ⟨j, hj⟩; simp only [Function.comp_apply, snocN_apply]
        by_cases hjlt : j < n - 1
        · rw [dite_eq_left hjlt]; dsimp only [x, f]
          have hne : (Equiv.swap (⟨k, hk'⟩ : Fin n) ⟨n - 1, by omega⟩ ⟨j, hj⟩).1 ≠ k := by
            intro hv
            have hne1 : (⟨j, hj⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
              fun h ↦ absurd (congrArg Fin.val h) (by dsimp only; omega)
            exact absurd ((Equiv.swap (⟨k, hk'⟩ : Fin n) ⟨n - 1, by omega⟩).injective
              (by rw [Equiv.swap_apply_right]; exact Fin.ext hv)) hne1
          have hiff :
              (Equiv.swap (⟨k, hk'⟩ : Fin n) ⟨n - 1, by omega⟩ ⟨j, hj⟩).1 < k + 1 ↔
                (Equiv.swap (⟨k, hk'⟩ : Fin n) ⟨n - 1, by omega⟩ ⟨j, hj⟩).1 < k :=
            ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne, Nat.lt_succ_of_lt⟩
          simp only [hiff]
        · have hjn : j = n - 1 := by omega
          subst hjn
          rw [dite_eq_right (lt_irrefl _),
            show (⟨n - 1, hj⟩ : Fin n) = ⟨n - 1, by omega⟩ from rfl, Equiv.swap_apply_right]
          simp
      rw [hbefore, hafter]; exact op_snocN_add bo o x (a ⟨k, hk'⟩)
  simpa using step n (le_refl n)

/-- Canonical isomorphism from any `n`-ary elliptic group `(S, *_n)` to the standard
`n`-ary elliptic group `NEllGroup n (op (fun _ ↦ o))` on `DescendedAddGroup S bo o`. -/
def toNEllGroupEquiv {n : ℕ} (S : Type*) [NaryEllipticGroup n S]
    (bo : Fin (n - 2) → S) (o : S) :
    @NaryEllipticGroupEquiv n S
      (NEllGroup n (⟨NaryEllipticGroup.op (fun _ : Fin n ↦ o)⟩ : DescendedAddGroup S bo o))
      _ (NEllGroup.instNaryEllipticGroupOf (NaryEllipticGroup.two_le (n := n) S) _) :=
  let _ := NEllGroup.instNaryEllipticGroupOf (NaryEllipticGroup.two_le (n := n) S)
    (⟨NaryEllipticGroup.op (fun _ : Fin n ↦ o)⟩ : DescendedAddGroup S bo o)
  { toFun := fun s ↦ ⟨⟨s⟩⟩
    invFun := fun x ↦ x.val.val
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_op' := fun a ↦ by
      change (⟨⟨NaryEllipticGroup.op a⟩⟩ :
          NEllGroup n (⟨NaryEllipticGroup.op (fun _ : Fin n ↦ o)⟩ : DescendedAddGroup S bo o)) =
        (NEllGroup.instNaryEllipticGroupOf (NaryEllipticGroup.two_le (n := n) S) _).op
          (fun i ↦ ⟨⟨a i⟩⟩)
      have h := op_eq_const_sub_sum bo o a
      ext : 1; exact h }

end DescendedAddGroup

/-- An `n`-ary elliptic group morphism `f : S →ₑ T` is an additive group homomorphism
from `(S, descendedAddCommGroup bo o)` to `(T, descendedAddCommGroup (f ∘ bo) (f o))`. -/
def descendedAddMonoidHom {n : ℕ} {S T : Type*} [NaryEllipticGroup n S] [NaryEllipticGroup n T]
    (bo : Fin (n - 2) → S) (o : S) (f : NaryEllipticGroupHom n S T) :
    @AddMonoidHom S T
      (@AddMonoid.toAddZeroClass S (descendedAddCommGroup bo o).toAddMonoid).toAddZero
      (@AddMonoid.toAddZeroClass T
        (descendedAddCommGroup (f ∘ bo) (f o)).toAddMonoid).toAddZero :=
  let _ := descendedAddCommGroup bo o
  let _ := descendedAddCommGroup (f ∘ bo) (f o)
  { toFun := f
    map_zero' := rfl
    map_add' := fun x y ↦ by
      have h := (DescendedAddGroup.map bo o f).map_add ⟨x⟩ ⟨y⟩
      exact congrArg DescendedAddGroup.val h }

end Descent

end Papers.arxiv_2605_16974
