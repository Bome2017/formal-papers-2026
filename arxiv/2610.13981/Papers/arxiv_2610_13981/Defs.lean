module

/- Source paper attribution (adapted work):
   Adapted from: Lili Wang, Jiewei Zhang, Aifa Wang,
   "A separating identity for matrix semirings over S_7", arXiv:2610.13981 (v1),
   https://arxiv.org/abs/2610.13981. Copyright (c) 2026 Lili Wang, Jiewei Zhang, Aifa Wang;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 disclaimer of warranties). Modifications: AI-generated Lean 4 formalization
   adapted from the preprint; no endorsement by the original authors is implied. -/

public import PaperLib.Algebra.Semiring.Flat

/-!
# The Three-Element AI-Semiring `S₇` and Five-Variable Separating Identity

This module formalizes the three-element constant-free additively idempotent semiring `S7`
(`S₇ = {1, a, ∞}`), its flat semiring and commutative semigroup structures, the complement
involution on `{1, a}`, scalar sum and product characterizations, and the five-variable separating
identity `p ≈ p + b x e` in `FirstOrder.Language.addIdempSemiring`.

## Main declarations

- `AddIdempSemiring.S7`, `AddIdempSemiring.card_S7`, `AddIdempSemiring.S7.flatZero_eq`,
  `AddIdempSemiring.S7.isAbsorbingTop_infty`, `AddIdempSemiring.S7.eq_one_or_eq_a_iff_ne_infty`:
  the three-element carrier `S₇ = {1, a, ∞}`, its Cayley operations, and its algebraic instances
  (`AddIdempSemiring`, `CommMagma`, `CommSemigroup`, `IsFlatSemiring`).
- `AddIdempSemiring.S7.comp`, `AddIdempSemiring.S7.mul_comp_of_ne_infty`,
  `AddIdempSemiring.S7.comp_mul_of_ne_infty`, `AddIdempSemiring.S7.comp_eq_a_iff`,
  `AddIdempSemiring.S7.comp_eq_one_iff`: complement operation swapping `1` and `a`.
- `AddIdempSemiring.S7.natLE_iff_of_ne_infty`, `AddIdempSemiring.S7.finsetSum_eq_iff`,
  `AddIdempSemiring.S7.listSum_eq_iff`, `AddIdempSemiring.S7.finsetSum_eq_infty_of_mem`,
  `AddIdempSemiring.S7.mul_eq_one_iff`, `AddIdempSemiring.S7.listProd_eq_one_iff`,
  `AddIdempSemiring.S7.mul_eq_a_iff`, `AddIdempSemiring.S7.listProd_eq_a_iff`,
  `AddIdempSemiring.S7.mul_self_ne_a`, `AddIdempSemiring.S7.cube_eq`: scalar sum, product, square,
  and cube characterizations in `S₇`.
- `AddIdempSemiring.s7PTerm`, `AddIdempSemiring.s7BxeTerm`, `AddIdempSemiring.s7SepRHS`,
  `AddIdempSemiring.s7SepFinEq`, `AddIdempSemiring.s7EvalP`,
  `AddIdempSemiring.satisfiesEquation_s7Sep_iff`, `AddIdempSemiring.S7.satisfies_s7Sep`,
  `AddIdempSemiring.S7.satisfies_mul_comm`: syntactic five-variable separating identity
  `p ≈ p + b x e`, semantic evaluation, and scalar satisfaction on `S₇`.

## Source correspondence

- Source file: `s7-matrix-varieties.tex` (`arXiv:2610.13981v1`).
- : `AddIdempSemiring.S7`, addition and multiplication Cayley tables,
  `AddIdempSemiring`, `CommSemigroup`, `IsFlatSemiring`, `AddIdempSemiring.S7.flatZero_eq`,
  `AddIdempSemiring.S7.isAbsorbingTop_infty`.
- : `AddIdempSemiring.s7PTerm`, `AddIdempSemiring.s7EvalP`,
  `AddIdempSemiring.realize_s7PTerm`.
- : `AddIdempSemiring.s7BxeTerm`, `AddIdempSemiring.s7SepRHS`,
  `AddIdempSemiring.s7SepFinEq`, `AddIdempSemiring.satisfiesEquation_s7Sep_iff`,
  `AddIdempSemiring.S7.satisfies_s7Sep`.
-  and Section 2 scalar preliminaries:
  `AddIdempSemiring.S7.finsetSum_eq_iff`, `AddIdempSemiring.S7.listSum_eq_iff`,
  `AddIdempSemiring.S7.listProd_eq_one_iff`, `AddIdempSemiring.S7.listProd_eq_a_iff`,
  `AddIdempSemiring.S7.comp`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace AddIdempSemiring

/-! ### The Three-Element AI-Semiring `S₇` -/

/-- The three-element constant-free additively idempotent semiring `S₇` with elements `one` (`1`),
`a`, and `infty` (`∞`). -/
inductive S7 : Type
  /-- Multiplicative identity element `1` of `S₇`. -/
  | one
  /-- Nilpotent-square element `a` of `S₇` satisfying `a * a = ∞`. -/
  | a
  /-- Double-absorbing element `∞` of `S₇` (additive top and multiplicative zero). -/
  | infty
  deriving DecidableEq

/-- Enumeration of the three elements of `S7`. -/
instance : Fintype S7 :=
  ⟨{.one, .a, .infty}, fun x ↦ by cases x <;> simp⟩

/-- `S7` is nonempty, witnessed by `S7.one`. -/
instance : Nonempty S7 := ⟨.one⟩

/-- `S7` is nontrivial since `S7.one ≠ S7.infty`. -/
instance : Nontrivial S7 := ⟨.one, .infty, by decide⟩

/-- The carrier `S7` has cardinality `3`. -/
@[simp] theorem card_S7 : Fintype.card S7 = 3 := rfl

/-- Addition on `S7`: `1 + 1 = 1`, `a + a = a`, and every other pair sums to `∞`. -/
instance : Add S7 where
  add
    | .one, .one => .one
    | .a, .a => .a
    | _, _ => .infty

/-- Multiplication on `S7`: `1` is a two-sided identity, `a * a = ∞`, and `∞` absorbs on both
sides. -/
instance : Mul S7 where
  mul
    | .one, y => y
    | x, .one => x
    | _, _ => .infty

/-- Definitional unfolding of addition on `S7`. -/
theorem S7.add_def (x y : S7) :
    x + y = match x, y with
      | .one, .one => .one
      | .a, .a => .a
      | _, _ => .infty := rfl

/-- Definitional unfolding of multiplication on `S7`. -/
theorem S7.mul_def (x y : S7) :
    x * y = match x, y with
      | .one, y => y
      | x, .one => x
      | _, _ => .infty := rfl

/-- Constant-free additively idempotent semiring instance on `S7`. -/
instance : AddIdempSemiring S7 where
  add_assoc := by decide
  add_comm := by decide
  add_self := by decide
  mul_assoc := by decide
  left_distrib := by decide
  right_distrib := by decide

/-- Commutative multiplicative magma instance on `S7`. -/
instance : CommMagma S7 where
  mul_comm := by decide

/-- Commutative multiplicative semigroup instance on `S7`. -/
instance : CommSemigroup S7 where
  mul_assoc := mul_assoc
  mul_comm := mul_comm

/-- `1 + 1 = 1` in `S7`. -/
@[grind =] theorem S7.one_add_one : S7.one + S7.one = .one := rfl

/-- `a + a = a` in `S7`. -/
@[grind =] theorem S7.a_add_a : S7.a + S7.a = .a := rfl

@[simp, grind =] theorem S7.one_add_a : S7.one + S7.a = .infty := rfl

@[simp, grind =] theorem S7.a_add_one : S7.a + S7.one = .infty := rfl

@[simp, grind =] theorem S7.infty_add (x : S7) : S7.infty + x = .infty := by
  cases x <;> rfl

@[simp, grind =] theorem S7.add_infty (x : S7) : x + S7.infty = .infty := by
  cases x <;> rfl

/-- Distinct elements of `S7` sum to `∞`. -/
@[grind =] theorem S7.add_eq_infty_of_ne {x y : S7} (h : x ≠ y) : x + y = .infty := by
  cases x <;> cases y <;> first | exact (h rfl).elim | rfl

@[simp, grind =] theorem S7.one_mul (x : S7) : S7.one * x = x := rfl

@[simp, grind =] theorem S7.mul_one (x : S7) : x * S7.one = x := by
  cases x <;> rfl

@[simp, grind =] theorem S7.a_mul_a : S7.a * S7.a = .infty := rfl

@[simp, grind =] theorem S7.infty_mul (x : S7) : S7.infty * x = .infty := by
  cases x <;> rfl

@[simp, grind =] theorem S7.mul_infty (x : S7) : x * S7.infty = .infty := by
  cases x <;> rfl

/-- The element `S7.infty` absorbs both addition and multiplication on both sides. -/
theorem S7.isAbsorbingTop_infty : IsAbsorbingTop S7.infty :=
  ⟨S7.add_infty, S7.infty_add, S7.mul_infty, S7.infty_mul⟩

/-- Flat additively idempotent semiring instance on `S7` with absorbing zero `S7.infty`. -/
instance : IsFlatSemiring S7 where
  nontrivial := inferInstance
  exists_zero := ⟨.infty, fun x ↦ ⟨S7.infty_mul x, S7.mul_infty x⟩,
    fun _ _ h ↦ S7.add_eq_infty_of_ne h⟩

/-- The canonical flat zero `flatZero S7` equals `S7.infty`. -/
@[simp, grind =] theorem S7.flatZero_eq : flatZero S7 = .infty :=
  (eq_flatZero_of_mul_absorbing S7.infty_mul).symm

/-- An element of `S7` equals `1` or `a` if and only if it is distinct from `∞`. -/
theorem S7.eq_one_or_eq_a_iff_ne_infty {x : S7} : x = .one ∨ x = .a ↔ x ≠ .infty := by
  cases x <;> decide

/-! ### Complement Operation on `{1, a}` -/

/-- Complement operation on `S7` exchanging `1` and `a` and fixing `∞`. -/
def S7.comp : S7 → S7
  | .one => .a
  | .a => .one
  | .infty => .infty

/-- Definitional unfolding of `S7.comp`. -/
theorem S7.comp_def (x : S7) :
    x.comp = match x with
      | .one => .a
      | .a => .one
      | .infty => .infty := rfl

@[simp, grind =] theorem S7.comp_one : S7.one.comp = .a := rfl

@[simp, grind =] theorem S7.comp_a : S7.a.comp = .one := rfl

@[simp, grind =] theorem S7.comp_infty : S7.infty.comp = .infty := rfl

@[simp, grind =] theorem S7.comp_ne_infty_iff {u : S7} : u.comp ≠ .infty ↔ u ≠ .infty := by
  cases u <;> decide

/-- `S7.comp` is an involution on `{1, a}` (`u ≠ ∞`). -/
@[simp, grind =] theorem S7.comp_comp_of_ne_infty {u : S7} (hu : u ≠ .infty) :
    u.comp.comp = u := by
  rcases S7.eq_one_or_eq_a_iff_ne_infty.mpr hu with rfl | rfl <;> rfl

/-- Multiplying any element `u ≠ ∞` on the right by its complement yields `a`. -/
@[simp, grind =] theorem S7.mul_comp_of_ne_infty {u : S7} (hu : u ≠ .infty) :
    u * u.comp = .a := by
  rcases S7.eq_one_or_eq_a_iff_ne_infty.mpr hu with rfl | rfl <;> rfl

/-- Multiplying any element `u ≠ ∞` on the left by its complement yields `a`. -/
@[simp, grind =] theorem S7.comp_mul_of_ne_infty {u : S7} (hu : u ≠ .infty) :
    u.comp * u = .a := by
  rcases S7.eq_one_or_eq_a_iff_ne_infty.mpr hu with rfl | rfl <;> rfl

/-- For `u ≠ ∞`, `u.comp = a` holds if and only if `u = 1`. -/
@[simp, grind =] theorem S7.comp_eq_a_iff {u : S7} (hu : u ≠ .infty) :
    u.comp = .a ↔ u = .one := by
  rcases S7.eq_one_or_eq_a_iff_ne_infty.mpr hu with rfl | rfl <;> decide

/-- For `u ≠ ∞`, `u.comp = 1` holds if and only if `u = a`. -/
@[simp, grind =] theorem S7.comp_eq_one_iff {u : S7} (hu : u ≠ .infty) :
    u.comp = .one ↔ u = .a := by
  rcases S7.eq_one_or_eq_a_iff_ne_infty.mpr hu with rfl | rfl <;> decide

/-! ### Scalar Sum and Product Characterizations -/

/-- Below any `c ≠ ∞` in the natural order `natLE` on `S7` lies only `c` itself. -/
theorem S7.natLE_iff_of_ne_infty {x c : S7} (hc : c ≠ .infty) : natLE x c ↔ x = c := by
  rw [natLE_iff]
  rcases S7.eq_one_or_eq_a_iff_ne_infty.mpr hc with rfl | rfl <;> cases x <;> decide

/-- Every element of `S7` lies below `∞` in the natural order `natLE`. -/
theorem S7.natLE_infty (x : S7) : natLE x .infty := by
  rw [natLE_iff, S7.add_infty]

/-- A binary sum in `S7` equals `c ≠ ∞` if and only if both summands equal `c`. -/
theorem S7.add_eq_iff_of_ne_infty {x y c : S7} (hc : c ≠ .infty) :
    x + y = c ↔ x = c ∧ y = c := by
  rcases S7.eq_one_or_eq_a_iff_ne_infty.mpr hc with rfl | rfl <;>
    cases x <;> cases y <;> decide

/-- A nonempty `finsetSum` in `S7` equals `c ≠ ∞` if and only if every summand equals `c`. -/
theorem S7.finsetSum_eq_iff_of_ne_infty {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → S7}
    {c : S7} (hc : c ≠ .infty) :
    finsetSum s hs f = c ↔ ∀ i ∈ s, f i = c :=
  calc finsetSum s hs f = c
      ↔ natLE (finsetSum s hs f) c := (S7.natLE_iff_of_ne_infty hc).symm
    _ ↔ ∀ i ∈ s, natLE (f i) c := finsetSum_natLE_iff hs f
    _ ↔ ∀ i ∈ s, f i = c := forall₂_congr fun _ _ ↦ S7.natLE_iff_of_ne_infty hc

/-- For `c ∈ {1, a}`, a nonempty `finsetSum` in `S7` equals `c` if and only if every summand
equals `c`. -/
theorem S7.finsetSum_eq_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → S7} {c : S7}
    (hc : c = .one ∨ c = .a) :
    finsetSum s hs f = c ↔ ∀ i ∈ s, f i = c :=
  S7.finsetSum_eq_iff_of_ne_infty hs (S7.eq_one_or_eq_a_iff_ne_infty.mp hc)

/-- For `c ∈ {1, a}`, a nonempty `listSum` in `S7` equals `c` if and only if every member of the
list equals `c`. -/
theorem S7.listSum_eq_iff {l : List S7} (hl : l ≠ []) {c : S7} (hc : c = .one ∨ c = .a) :
    listSum l hl = c ↔ ∀ x ∈ l, x = c := by
  have hc' : c ≠ .infty := S7.eq_one_or_eq_a_iff_ne_infty.mp hc
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · exact (S7.natLE_iff_of_ne_infty hc').mp (h ▸ natLE_listSum_of_mem hl hx)
  · exact (S7.natLE_iff_of_ne_infty hc').mp
      (listSum_natLE_of_forall hl fun x hx ↦ (S7.natLE_iff_of_ne_infty hc').mpr (h x hx))

/-- Any nonempty `finsetSum` in `S7` containing a summand equal to `∞` evaluates to `∞`. -/
theorem S7.finsetSum_eq_infty_of_mem {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ι → S7}
    {i : ι} (hi : i ∈ s) (hfi : f i = .infty) :
    finsetSum s hs f = .infty := by
  have hle := natLE_iff.mp (natLE_finsetSum hs f hi)
  rw [hfi, S7.infty_add] at hle
  exact hle.symm

/-- A binary product in `S7` equals `1` if and only if both factors equal `1`. -/
theorem S7.mul_eq_one_iff {x y : S7} : x * y = .one ↔ x = .one ∧ y = .one := by
  cases x <;> cases y <;> decide

/-- A ternary product in `S7` equals `1` if and only if all three factors equal `1`. -/
theorem S7.mul3_eq_one_iff {x y z : S7} :
    x * y * z = .one ↔ x = .one ∧ y = .one ∧ z = .one := by
  cases x <;> cases y <;> cases z <;> decide

/-- A nonempty `listProd` in `S7` equals `1` if and only if every factor equals `1`. -/
theorem S7.listProd_eq_one_iff {l : List S7} (hl : l ≠ []) :
    listProd l hl = .one ↔ ∀ x ∈ l, x = .one := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y t' =>
      simp only [listProd_cons_cons, S7.mul_eq_one_iff, ih (List.cons_ne_nil y t'),
        List.forall_mem_cons]

/-- A binary product in `S7` equals `a` if and only if one factor is `1` and the other is `a`. -/
theorem S7.mul_eq_a_iff {x y : S7} :
    x * y = .a ↔ (x = .one ∧ y = .a) ∨ (x = .a ∧ y = .one) := by
  cases x <;> cases y <;> decide

/-- A ternary product in `S7` equals `a` if and only if exactly one factor is `a` and the other
two are `1`. -/
theorem S7.mul3_eq_a_iff {x y z : S7} :
    x * y * z = .a ↔
      (x = .a ∧ y = .one ∧ z = .one) ∨
      (x = .one ∧ y = .a ∧ z = .one) ∨
      (x = .one ∧ y = .one ∧ z = .a) := by
  cases x <;> cases y <;> cases z <;> decide

/-- A nonempty `listProd` in `S7` equals `a` if and only if `a` occurs with multiplicity `1` and
every factor belongs to `{1, a}`. -/
theorem S7.listProd_eq_a_iff {l : List S7} (hl : l ≠ []) :
    listProd l hl = .a ↔ l.count .a = 1 ∧ ∀ x ∈ l, x = .one ∨ x = .a := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons x t ih =>
    cases t with
    | nil =>
      rw [listProd_singleton]
      cases x <;> decide
    | cons y t' =>
      rw [listProd_cons_cons]
      have hu : y :: t' ≠ [] := List.cons_ne_nil y t'
      have hrec := ih hu
      have hone := S7.listProd_eq_one_iff hu
      rw [S7.mul_eq_a_iff, hrec, hone]
      generalize (y :: t' : List S7) = u
      cases x with
      | one =>
        simp [List.count_cons_of_ne (by decide : S7.one ≠ .a)]
      | a =>
        simp only [reduceCtorEq, false_and, true_and, false_or, List.count_cons_self,
          Nat.add_eq_right, List.count_eq_zero, List.forall_mem_cons, or_true]
        refine ⟨fun h ↦ ⟨fun ha ↦ absurd (h .a ha) (by decide), fun z hz ↦ Or.inl (h z hz)⟩,
          fun ⟨hna, hmem⟩ z hz ↦ (hmem z hz).resolve_right fun hza ↦ hna (hza ▸ hz)⟩
      | infty =>
        simp

/-- No square in `S7` equals `a`. -/
theorem S7.mul_self_ne_a (x : S7) : x * x ≠ .a := by
  cases x <;> decide

/-- Every cube in `S7` equals `1` if `x = 1` and `∞` otherwise. -/
theorem S7.cube_eq (x : S7) : x * x * x = if x = .one then .one else .infty := by
  cases x <;> decide

/-! ### Syntactic Five-Variable Separating Identity `p ≈ p + b x e` -/

/-- Five-variable `addIdempSemiring`-term `p = e³ b e³ + e x y e + b x + y e + z²` over `Fin 5`
with variable assignment `0 ↦ e`, `1 ↦ b`, `2 ↦ x`, `3 ↦ y`, `4 ↦ z`. -/
def s7PTerm : FirstOrder.Language.addIdempSemiring.Term (Fin 5) :=
  addTerm
    (addTerm
      (addTerm
        (addTerm
          (mulTerm (mulTerm (powSuccTerm (.var 0) 2) (.var 1)) (powSuccTerm (.var 0) 2))
          (mulTerm (mulTerm (mulTerm (.var 0) (.var 2)) (.var 3)) (.var 0)))
        (mulTerm (.var 1) (.var 2)))
      (mulTerm (.var 3) (.var 0)))
    (powSuccTerm (.var 4) 1)

/-- Definitional equality for `s7PTerm`. -/
theorem s7PTerm_def :
    s7PTerm =
      addTerm
        (addTerm
          (addTerm
            (addTerm
              (mulTerm (mulTerm (powSuccTerm (.var 0) 2) (.var 1)) (powSuccTerm (.var 0) 2))
              (mulTerm (mulTerm (mulTerm (.var 0) (.var 2)) (.var 3)) (.var 0)))
            (mulTerm (.var 1) (.var 2)))
          (mulTerm (.var 3) (.var 0)))
        (powSuccTerm (.var 4) 1) := rfl

/-- Monomial term `b x e` over `Fin 5` (`0 ↦ e`, `1 ↦ b`, `2 ↦ x`). -/
def s7BxeTerm : FirstOrder.Language.addIdempSemiring.Term (Fin 5) :=
  mulTerm (mulTerm (.var 1) (.var 2)) (.var 0)

/-- Definitional equality for `s7BxeTerm`. -/
theorem s7BxeTerm_def : s7BxeTerm = mulTerm (mulTerm (.var 1) (.var 2)) (.var 0) := rfl

/-- Right-hand side `p + b x e` of the separating identity over `Fin 5`. -/
def s7SepRHS : FirstOrder.Language.addIdempSemiring.Term (Fin 5) :=
  addTerm s7PTerm s7BxeTerm

/-- Definitional equality for `s7SepRHS`. -/
theorem s7SepRHS_def : s7SepRHS = addTerm s7PTerm s7BxeTerm := rfl

/-- Bundled finitary equation `⟨5, s7PTerm, s7SepRHS⟩` representing `p ≈ p + b x e`. -/
def s7SepFinEq : FirstOrder.Language.addIdempSemiring.FinEquation :=
  ⟨5, s7PTerm, s7SepRHS⟩

/-- Definitional equality for `s7SepFinEq`. -/
theorem s7SepFinEq_def : s7SepFinEq = ⟨5, s7PTerm, s7SepRHS⟩ := rfl

@[simp, grind =] theorem s7SepFinEq_lhs : s7SepFinEq.2.1 = s7PTerm := rfl

@[simp, grind =] theorem s7SepFinEq_rhs : s7SepFinEq.2.2 = s7SepRHS := rfl

/-- Semantic polynomial `p(e, b, x, y, z) = e³ b e³ + e x y e + b x + y e + z²` in any
additively idempotent semiring `S`. -/
def s7EvalP {S : Type*} [AddIdempSemiring S] (e b x y z : S) : S :=
  (e * e * e) * b * (e * e * e) + e * x * y * e + b * x + y * e + z * z

/-- Definitional unfolding of `s7EvalP`. -/
theorem s7EvalP_def {S : Type*} [AddIdempSemiring S] (e b x y z : S) :
    s7EvalP e b x y z =
      (e * e * e) * b * (e * e * e) + e * x * y * e + b * x + y * e + z * z := rfl

/-- Realizing `s7PTerm` in any compatible `AddIdempSemiring` yields `s7EvalP` on the five
coordinates of the valuation. -/
@[simp, grind =] theorem realize_s7PTerm {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] (v : Fin 5 → S) :
    s7PTerm.realize v = s7EvalP (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp [s7PTerm_def, s7EvalP_def]

/-- Realizing `s7BxeTerm` in any compatible `(+, *)`-structure yields `v 1 * v 2 * v 0`. -/
@[simp, grind =] theorem realize_s7BxeTerm {S : Type*} [Add S] [Mul S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] (v : Fin 5 → S) :
    s7BxeTerm.realize v = v 1 * v 2 * v 0 := by
  simp [s7BxeTerm_def]

/-- Realizing `s7SepRHS` in any compatible `AddIdempSemiring` yields `s7EvalP + b * x * e`. -/
@[simp, grind =] theorem realize_s7SepRHS {S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [CompatibleAddIdempSemiring S] (v : Fin 5 → S) :
    s7SepRHS.realize v = s7EvalP (v 0) (v 1) (v 2) (v 3) (v 4) + v 1 * v 2 * v 0 := by
  simp [s7SepRHS_def]

/-- An additively idempotent semiring `S` satisfies `s7PTerm ≈ s7SepRHS` if and only if
`s7EvalP e b x y z = s7EvalP e b x y z + b * x * e` holds for all `e, b, x, y, z : S`. -/
theorem satisfiesEquation_s7Sep_iff (S : Type*) [AddIdempSemiring S] :
    FirstOrder.Language.SatisfiesEquation S s7PTerm s7SepRHS ↔
      ∀ e b x y z : S, s7EvalP e b x y z = s7EvalP e b x y z + b * x * e := by
  rw [satisfiesEquation_iff]
  refine ⟨fun h e b x y z ↦ ?_, fun h v ↦ ?_⟩
  · simpa only [realize_s7PTerm, realize_s7SepRHS, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using h ![e, b, x, y, z]
  · rw [realize_s7PTerm, realize_s7SepRHS]
    exact h (v 0) (v 1) (v 2) (v 3) (v 4)

/-- The scalar semiring `S7` satisfies the separating identity `p ≈ p + b x e`. -/
theorem S7.satisfies_s7Sep : FirstOrder.Language.SatisfiesEquation S7 s7PTerm s7SepRHS := by
  rw [satisfiesEquation_s7Sep_iff]
  intro e b x y z
  cases hp : s7EvalP e b x y z with
  | infty => exact (S7.infty_add _).symm
  | a =>
    rw [s7EvalP_def, S7.add_eq_iff_of_ne_infty (by decide : S7.a ≠ .infty)] at hp
    exact (S7.mul_self_ne_a z hp.2).elim
  | one =>
    rw [s7EvalP_def] at hp
    have h1 := (S7.add_eq_iff_of_ne_infty (by decide : S7.one ≠ .infty)).mp hp
    have h2 := (S7.add_eq_iff_of_ne_infty (by decide : S7.one ≠ .infty)).mp h1.1
    have h3 := (S7.add_eq_iff_of_ne_infty (by decide : S7.one ≠ .infty)).mp h2.1
    have h4 := (S7.add_eq_iff_of_ne_infty (by decide : S7.one ≠ .infty)).mp h3.1
    have hbx : b = .one ∧ x = .one := S7.mul_eq_one_iff.mp h3.2
    have he3 : e * e * e = .one := (S7.mul_eq_one_iff.mp h4.1).2
    have he : e = .one := (S7.mul3_eq_one_iff.mp he3).1
    rw [hbx.1, hbx.2, he, S7.one_mul, S7.one_mul, S7.one_add_one]

/-- The scalar semiring `S7` satisfies the multiplicative commutativity identity `x₀ x₁ ≈ x₁ x₀`. -/
theorem S7.satisfies_mul_comm :
    FirstOrder.Language.SatisfiesEquation S7
      (mulTerm (.var (0 : Fin 2)) (.var 1)) (mulTerm (.var 1) (.var 0)) := by
  rw [satisfiesEquation_iff]
  intro v
  simp only [realize_mulTerm, Term.realize_var, mul_comm]

end AddIdempSemiring
