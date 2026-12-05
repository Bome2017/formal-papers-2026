module

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2608_08992.SemigroupLeftZero

/-!
# Coproducts and Unital $\mathbb{Z}$-Extensions of Semigroups with Left Zero

Explicit reduced-word constructions and universal properties for the coproduct
`SemigroupLeftZeroCoprod A B` of two semigroups with left zero and the unital
$\mathbb{Z}$-extension `UnitalSemigroupLeftZeroIntExt A` amalgamating $(A, \cdot, 0_A)$ with
$(\mathbb{Z}, \cdot, 1, 0)$, formalizing the multiplicative base stages of Section 3 (`lines
565–612`) and the Section 3 Example (`lines 744–844`) of Stefan Veldsman, *Free nearrings*
(`arXiv:2608.08992v1`, `Free_nearrings.tex`).

## Main declarations

- **Left-zero criterion & transformation monoid**: `SemigroupWithLeftZero.forall_mul_eq_self_iff`,
  `LeftZeroEnd`, `LeftZeroEnd.instMonoidWithLeftZero`.
- **Unamended word-reduction discrepancy witnesses**: `IsUnamendedCoprodReducedWord`,
  `IsUnamendedUnitalReducedWord`, `leftConst_zmod_two_hom_mul_eq`,
  `unamendedCoprod_constant_absorption_discrepancy`, `int_coprod_hom_zero_cascade`,
  `unamendedCoprod_zero_cascade_discrepancy`, `int_unital_hom_zero_cascade`,
  `unamendedUnital_zero_cascade_discrepancy`.
- **Repaired coproduct** (`SemigroupLeftZeroCoprod A B`): `CoprodFactor`, `CoprodReducedWord`,
  `SemigroupLeftZeroCoprod`, `SemigroupLeftZeroCoprod.instSemigroupWithLeftZero`,
  `SemigroupLeftZeroCoprod.inl`, `SemigroupLeftZeroCoprod.inr`,
  `SemigroupLeftZeroCoprod.inl_injective`, `SemigroupLeftZeroCoprod.inr_injective`,
  `SemigroupLeftZeroCoprod.range_inl_inter_range_inr`,
  `SemigroupLeftZeroCoprod.mul_zero_eq_self_iff`, `SemigroupLeftZeroCoprod.lift`,
  `SemigroupLeftZeroCoprod.lift_inl`, `SemigroupLeftZeroCoprod.lift_inr`,
  `SemigroupLeftZeroCoprod.lift_unique`, `SemigroupLeftZeroCoprod.hom_ext`,
  `SemigroupLeftZeroCoprod.liftEquiv`.
- **Repaired unital $\mathbb{Z}$-extension** (`UnitalSemigroupLeftZeroIntExt A`):
  `UnitalIntExtWord`, `UnitalSemigroupLeftZeroIntExt`,
  `UnitalSemigroupLeftZeroIntExt.instMonoidWithLeftZero`,
  `UnitalSemigroupLeftZeroIntExt.instNontrivial`, `UnitalSemigroupLeftZeroIntExt.inl`,
  `UnitalSemigroupLeftZeroIntExt.inr`, `UnitalSemigroupLeftZeroIntExt.inl_injective`,
  `UnitalSemigroupLeftZeroIntExt.inr_injective`,
  `UnitalSemigroupLeftZeroIntExt.range_inl_inter_range_inr`, `UnitalSemigroupLeftZeroIntExt.lift`,
  `UnitalSemigroupLeftZeroIntExt.lift_inl`, `UnitalSemigroupLeftZeroIntExt.lift_inr`,
  `UnitalSemigroupLeftZeroIntExt.lift_unique`, `UnitalSemigroupLeftZeroIntExt.hom_ext`,
  `UnitalSemigroupLeftZeroIntExt.liftEquiv`.

## Source correspondence

- `Free_nearrings.tex` (`arXiv:2608.08992v1`):
  - Section 3 (`lines 578–594`): `IsUnamendedCoprodReducedWord`, `CoprodReducedWord`,
    `SemigroupLeftZeroCoprod`, `SemigroupLeftZeroCoprod.instSemigroupWithLeftZero`,
    `SemigroupLeftZeroCoprod.inl`, `SemigroupLeftZeroCoprod.inr`,
    `SemigroupLeftZeroCoprod.inl_injective`, `SemigroupLeftZeroCoprod.inr_injective`,
    `SemigroupLeftZeroCoprod.range_inl_inter_range_inr`, `SemigroupLeftZeroCoprod.lift`,
    `SemigroupLeftZeroCoprod.liftEquiv`.
  - Section 3 Example (`lines 765–843`): `IsUnamendedUnitalReducedWord`, `UnitalIntExtWord`,
    `UnitalSemigroupLeftZeroIntExt`, `UnitalSemigroupLeftZeroIntExt.instMonoidWithLeftZero`,
    `UnitalSemigroupLeftZeroIntExt.instNontrivial`, `UnitalSemigroupLeftZeroIntExt.inl`,
    `UnitalSemigroupLeftZeroIntExt.inr`, `UnitalSemigroupLeftZeroIntExt.inl_injective`,
    `UnitalSemigroupLeftZeroIntExt.inr_injective`,
    `UnitalSemigroupLeftZeroIntExt.range_inl_inter_range_inr`,
    `UnitalSemigroupLeftZeroIntExt.lift`, `UnitalSemigroupLeftZeroIntExt.liftEquiv`.
-/

@[expose] public section

universe u v w

open scoped Papers.arxiv_2608_08992

namespace Papers.arxiv_2608_08992

/-! ### General Left-Zero Criterion and Pointed Transformation Monoid -/

namespace SemigroupWithLeftZero

/-- An element `u` of a semigroup with left zero `S` absorbs every element on the right
(`∀ v, u * v = u`) if and only if `u * 0 = u`. -/
theorem forall_mul_eq_self_iff {S : Type*} [SemigroupWithLeftZero S] {u : S} :
    (∀ v : S, u * v = u) ↔ u * 0 = u :=
  ⟨fun h ↦ h 0, fun h v ↦ by rw [← h, mul_zero_mul]⟩

end SemigroupWithLeftZero

/-- Monoid with left zero of self-maps `α → α` of a pointed type `(α, z)` under composition
`(f * g) x = f (g x)`, identity `1 = id`, and constant left zero `0 = fun _ ↦ z`. -/
structure LeftZeroEnd {α : Type u} (z : α) where
  /-- Underlying self-map of `α`. -/
  toFun : α → α

namespace LeftZeroEnd

variable {α : Type u} {z : α}

/-- Function-like coercion for `LeftZeroEnd z`. -/
instance instFunLike : FunLike (LeftZeroEnd z) α α where
  coe := LeftZeroEnd.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two elements of `LeftZeroEnd z` are equal if they agree on every element of `α`. -/
@[ext] theorem ext {f g : LeftZeroEnd z} (h : ∀ x : α, f x = g x) : f = g := DFunLike.ext f g h

/-- Identity transformation as `1` in `LeftZeroEnd z`. -/
instance instOne : One (LeftZeroEnd z) where one := ⟨id⟩

/-- Constant map sending every input to `z` as `0` in `LeftZeroEnd z`. -/
instance instZero : Zero (LeftZeroEnd z) where zero := ⟨fun _ ↦ z⟩

/-- Composition `(f * g) x = f (g x)` as multiplication in `LeftZeroEnd z`. -/
instance instMul : Mul (LeftZeroEnd z) where mul f g := ⟨fun x ↦ f (g x)⟩

@[simp, grind =] theorem mk_apply (f : α → α) (x : α) : (⟨f⟩ : LeftZeroEnd z) x = f x := rfl
@[simp, grind =] theorem one_apply (x : α) : (1 : LeftZeroEnd z) x = x := rfl
@[simp, grind =] theorem zero_apply (x : α) : (0 : LeftZeroEnd z) x = z := rfl
@[simp, grind =] theorem mul_apply (f g : LeftZeroEnd z) (x : α) : (f * g) x = f (g x) := rfl

/-- `LeftZeroEnd z` forms a `MonoidWithLeftZero` under composition, `id`, and `fun _ ↦ z`. -/
instance instMonoidWithLeftZero : MonoidWithLeftZero (LeftZeroEnd z) where
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  zero_mul _ := rfl

end LeftZeroEnd

/-! ### Discrepancy Witnesses for Unamended Word-Reduction Rules -/

section UnamendedWordDiscrepancies

/-- Predicate on words `w : List (A ⊕ B)` expressing irreducibility under the literal rules (i)
and (ii): `w` is nonempty, adjacent letters alternate summands, no non-final letter lies in
`{Sum.inl 0, Sum.inr 0}`, and the final letter is not `Sum.inr 0`. -/
def IsUnamendedCoprodReducedWord (A B : Type*) [Zero A] [Zero B] (w : List (A ⊕ B)) : Prop :=
  ∃ hw : w ≠ [], w.IsChain (fun x y ↦ x.isLeft ≠ y.isLeft) ∧
    (∀ x ∈ w.dropLast, x ≠ Sum.inl 0 ∧ x ≠ Sum.inr 0) ∧ w.getLast hw ≠ Sum.inr 0

/-- Explicit definition of `IsUnamendedCoprodReducedWord`. -/
theorem isUnamendedCoprodReducedWord_def (A B : Type*) [Zero A] [Zero B] (w : List (A ⊕ B)) :
    IsUnamendedCoprodReducedWord A B w =
      (∃ hw : w ≠ [], w.IsChain (fun x y ↦ x.isLeft ≠ y.isLeft) ∧
        (∀ x ∈ w.dropLast, x ≠ Sum.inl 0 ∧ x ≠ Sum.inr 0) ∧ w.getLast hw ≠ Sum.inr 0) := rfl

/-- Unfolding equivalence for `IsUnamendedCoprodReducedWord`. -/
@[grind =]
theorem isUnamendedCoprodReducedWord_iff {A B : Type*} [Zero A] [Zero B] {w : List (A ⊕ B)} :
    IsUnamendedCoprodReducedWord A B w ↔
      ∃ hw : w ≠ [], w.IsChain (fun x y ↦ x.isLeft ≠ y.isLeft) ∧
        (∀ x ∈ w.dropLast, x ≠ Sum.inl 0 ∧ x ≠ Sum.inr 0) ∧ w.getLast hw ≠ Sum.inr 0 := Iff.rfl

/-- Predicate on words `w : List (A ⊕ ℤ)` expressing irreducibility under the literal unital
amalgamation rules (i), (ii), and (iii): `IsUnamendedCoprodReducedWord A ℤ w` holds and
`Sum.inr 1` does not occur whenever `1 < w.length`. -/
def IsUnamendedUnitalReducedWord (A : Type*) [Zero A] (w : List (A ⊕ ℤ)) : Prop :=
  IsUnamendedCoprodReducedWord A ℤ w ∧ (1 < w.length → Sum.inr (1 : ℤ) ∉ w)

/-- Explicit definition of `IsUnamendedUnitalReducedWord`. -/
theorem isUnamendedUnitalReducedWord_def (A : Type*) [Zero A] (w : List (A ⊕ ℤ)) :
    IsUnamendedUnitalReducedWord A w =
      (IsUnamendedCoprodReducedWord A ℤ w ∧ (1 < w.length → Sum.inr (1 : ℤ) ∉ w)) := rfl

/-- Unfolding equivalence for `IsUnamendedUnitalReducedWord`. -/
@[grind =]
theorem isUnamendedUnitalReducedWord_iff {A : Type*} [Zero A] {w : List (A ⊕ ℤ)} :
    IsUnamendedUnitalReducedWord A w ↔
      IsUnamendedCoprodReducedWord A ℤ w ∧ (1 < w.length → Sum.inr (1 : ℤ) ∉ w) := Iff.rfl

/-- Over `Nearring.LeftConst (ZMod 2)` and `ZMod 2`, `[Sum.inl ⟨1⟩, Sum.inr 1]` is reduced under
the unamended rules (i)–(ii). -/
theorem isUnamendedCoprodReducedWord_leftConst_pair :
    IsUnamendedCoprodReducedWord (Nearring.LeftConst (ZMod 2)) (ZMod 2)
      [Sum.inl ⟨1⟩, Sum.inr 1] := by
  refine ⟨List.cons_ne_nil _ _, by simp, ?_, ?_⟩
  · simp only [List.dropLast, List.mem_singleton, forall_eq, ne_eq, Sum.inl.injEq,
      Nearring.LeftConst.ext_iff, Nearring.LeftConst.zero_val, reduceCtorEq, not_false_eq_true,
      and_true]; decide
  · simp only [List.getLast_cons_cons, List.getLast_singleton, ne_eq, Sum.inr.injEq]; decide

/-- Over `Nearring.LeftConst (ZMod 2)` and `ZMod 2`, `[Sum.inl ⟨1⟩]` is reduced under the
unamended rules (i)–(ii). -/
theorem isUnamendedCoprodReducedWord_leftConst_single :
    IsUnamendedCoprodReducedWord (Nearring.LeftConst (ZMod 2)) (ZMod 2) [Sum.inl ⟨1⟩] :=
  ⟨List.cons_ne_nil _ _, by simp, by simp, by simp⟩

/-- For any semigroup with left zero `S` and morphisms `fA : Nearring.LeftConst (ZMod 2) →ₙ*₀ S`
and `fB : ZMod 2 →ₙ*₀ S`, left-constancy `⟨1⟩ * 0 = ⟨1⟩` forces `fA ⟨1⟩ * fB 1 = fA ⟨1⟩`. -/
theorem leftConst_zmod_two_hom_mul_eq {S : Type*} [SemigroupWithLeftZero S]
    (fA : Nearring.LeftConst (ZMod 2) →ₙ*₀ S) (fB : ZMod 2 →ₙ*₀ S) :
    fA ⟨1⟩ * fB 1 = fA ⟨1⟩ := by
  have h10 : (⟨1⟩ : Nearring.LeftConst (ZMod 2)) * 0 = ⟨1⟩ := rfl
  calc fA ⟨1⟩ * fB 1 = fA (⟨1⟩ * 0) * fB 1 := by rw [h10]
    _ = (fA ⟨1⟩ * 0) * fB 1 := by rw [map_mul, map_zero]
    _ = fA ⟨1⟩ * 0 := SemigroupWithLeftZero.mul_zero_mul _ _
    _ = fA (⟨1⟩ * 0) := by rw [map_mul, map_zero]
    _ = fA ⟨1⟩ := by rw [h10]

/-- Constant-absorption discrepancy witness on genuine right nearrings
`A = Nearring.LeftConst (ZMod 2)` and `B = ZMod 2`. -/
theorem unamendedCoprod_constant_absorption_discrepancy :
    IsUnamendedCoprodReducedWord (Nearring.LeftConst (ZMod 2)) (ZMod 2)
        [Sum.inl ⟨1⟩, Sum.inr 1] ∧
      IsUnamendedCoprodReducedWord (Nearring.LeftConst (ZMod 2)) (ZMod 2) [Sum.inl ⟨1⟩] ∧
      ([Sum.inl (⟨1⟩ : Nearring.LeftConst (ZMod 2)), Sum.inr (1 : ZMod 2)] :
        List (Nearring.LeftConst (ZMod 2) ⊕ ZMod 2)) ≠ [Sum.inl ⟨1⟩] ∧
      ∀ {S : Type} [SemigroupWithLeftZero S]
        (fA : Nearring.LeftConst (ZMod 2) →ₙ*₀ S) (fB : ZMod 2 →ₙ*₀ S),
        fA ⟨1⟩ * fB 1 = fA ⟨1⟩ :=
  ⟨isUnamendedCoprodReducedWord_leftConst_pair, isUnamendedCoprodReducedWord_leftConst_single,
    (fun h ↦ by cases h), fun fA fB ↦ leftConst_zmod_two_hom_mul_eq fA fB⟩

/-- Over `A = ℤ` and `B = ℤ`, `[Sum.inl 2, Sum.inr 3, Sum.inl 0]` is reduced under rules
(i)–(ii). -/
theorem isUnamendedCoprodReducedWord_int_triple :
    IsUnamendedCoprodReducedWord ℤ ℤ [Sum.inl 2, Sum.inr 3, Sum.inl 0] :=
  ⟨List.cons_ne_nil _ _, by simp, by simp [List.dropLast], by simp⟩

/-- Over `A = ℤ` and `B = ℤ`, `[Sum.inl 0]` is reduced under rules (i)–(ii). -/
theorem isUnamendedCoprodReducedWord_int_zero :
    IsUnamendedCoprodReducedWord ℤ ℤ [Sum.inl 0] :=
  ⟨List.cons_ne_nil _ _, by simp, by simp, by simp⟩

/-- For any semigroup with left zero `S` and morphisms `fA, fB : ℤ →ₙ*₀ S`,
`(fA 2 * fB 3) * fA 0 = fA 0 = 0`. -/
theorem int_coprod_hom_zero_cascade {S : Type*} [SemigroupWithLeftZero S] (fA fB : ℤ →ₙ*₀ S) :
    (fA 2 * fB 3) * fA 0 = fA 0 ∧ fA 0 = 0 := by
  refine ⟨?_, map_zero fA⟩
  calc (fA 2 * fB 3) * fA 0 = fA 2 * (fB 3 * fB 0) := by rw [mul_assoc, map_zero, map_zero]
    _ = fA 2 * fB (3 * 0) := by rw [← map_mul]
    _ = fA 2 * fA 0 := by simp
    _ = fA (2 * 0) := by rw [← map_mul]
    _ = fA 0 := by simp

/-- Trailing-zero cascade discrepancy witness on `A = ℤ` and `B = ℤ`. -/
theorem unamendedCoprod_zero_cascade_discrepancy :
    IsUnamendedCoprodReducedWord ℤ ℤ [Sum.inl 2, Sum.inr 3, Sum.inl 0] ∧
      IsUnamendedCoprodReducedWord ℤ ℤ [Sum.inl 0] ∧
      ([Sum.inl (2 : ℤ), Sum.inr (3 : ℤ), Sum.inl (0 : ℤ)] : List (ℤ ⊕ ℤ)) ≠ [Sum.inl 0] ∧
      ∀ {S : Type} [SemigroupWithLeftZero S] (fA fB : ℤ →ₙ*₀ S),
        (fA 2 * fB 3) * fA 0 = fA 0 ∧ (fA 2 * fB 3) * fA 0 = 0 :=
  ⟨isUnamendedCoprodReducedWord_int_triple, isUnamendedCoprodReducedWord_int_zero,
    (fun h ↦ by cases h),
    fun fA fB ↦ by obtain ⟨h1, h2⟩ := int_coprod_hom_zero_cascade fA fB; exact ⟨h1, h1.trans h2⟩⟩

/-- Over `A = ℤ` and `ℤ`, `[Sum.inl 2, Sum.inr 3, Sum.inl 0]` satisfies
`IsUnamendedUnitalReducedWord`. -/
theorem isUnamendedUnitalReducedWord_int_triple :
    IsUnamendedUnitalReducedWord ℤ [Sum.inl 2, Sum.inr 3, Sum.inl 0] :=
  ⟨isUnamendedCoprodReducedWord_int_triple, by simp⟩

/-- Over `A = ℤ` and `ℤ`, `[Sum.inl 0]` satisfies `IsUnamendedUnitalReducedWord`. -/
theorem isUnamendedUnitalReducedWord_int_zero :
    IsUnamendedUnitalReducedWord ℤ [Sum.inl 0] :=
  ⟨isUnamendedCoprodReducedWord_int_zero, by simp⟩

/-- For any monoid with left zero `S` and morphisms `fA : ℤ →ₙ*₀ S` and `fZ : ℤ →*ₗ₀ S`,
`(fA 2 * fZ 3) * fA 0 = 0`. -/
theorem int_unital_hom_zero_cascade {S : Type*} [MonoidWithLeftZero S]
    (fA : ℤ →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S) : (fA 2 * fZ 3) * fA 0 = 0 :=
  let h := int_coprod_hom_zero_cascade fA fZ.toSemigroupWithLeftZeroHom; h.1.trans h.2

/-- Unital amalgamation discrepancy witness on `A = ℤ` and `ℤ`. -/
theorem unamendedUnital_zero_cascade_discrepancy :
    IsUnamendedUnitalReducedWord ℤ [Sum.inl 2, Sum.inr 3, Sum.inl 0] ∧
      IsUnamendedUnitalReducedWord ℤ [Sum.inl 0] ∧
      ([Sum.inl (2 : ℤ), Sum.inr (3 : ℤ), Sum.inl (0 : ℤ)] : List (ℤ ⊕ ℤ)) ≠ [Sum.inl 0] ∧
      ∀ {S : Type} [MonoidWithLeftZero S] (fA : ℤ →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S),
        (fA 2 * fZ 3) * fA 0 = 0 :=
  ⟨isUnamendedUnitalReducedWord_int_triple, isUnamendedUnitalReducedWord_int_zero,
    (fun h ↦ by cases h), fun fA fZ ↦ int_unital_hom_zero_cascade fA fZ⟩

end UnamendedWordDiscrepancies

/-! ### Explicit Repaired Coproduct of Semigroups with Left Zero -/

/-- Universe-aligned factor family `false ↦ ULift.{v} A`, `true ↦ ULift.{u} B` for the coproduct
of `A : Type u` and `B : Type v`. -/
def CoprodFactor (A : Type u) (B : Type v) : Bool → Type (max u v)
  | false => ULift.{v} A
  | true => ULift.{u} B

/-- Induced `SemigroupWithLeftZero` structure on `ULift α`. -/
instance ULift.instSemigroupWithLeftZero {α : Type u} [SemigroupWithLeftZero α] :
    SemigroupWithLeftZero (ULift.{v} α) where
  mul x y := ⟨x.down * y.down⟩
  mul_assoc x y z := congrArg ULift.up (mul_assoc x.down y.down z.down)
  zero := ⟨0⟩
  zero_mul x := congrArg ULift.up (SemigroupWithLeftZero.zero_mul_apply x.down)

/-- Induced `SemigroupWithLeftZero` structure on each summand `CoprodFactor A B s`. -/
instance CoprodFactor.instSemigroupWithLeftZero (A : Type u) (B : Type v)
    [SemigroupWithLeftZero A] [SemigroupWithLeftZero B] :
    ∀ s : Bool, SemigroupWithLeftZero (CoprodFactor A B s)
  | false => inferInstanceAs (SemigroupWithLeftZero (ULift.{v} A))
  | true => inferInstanceAs (SemigroupWithLeftZero (ULift.{u} B))

/-- Nonempty alternating reduced words over a `Bool`-indexed pair of semigroups with left zero
`F`, whose letters are nonzero and whose non-final letters satisfy `x * 0 ≠ x`. -/
inductive CoprodReducedWord (F : Bool → Type w) [∀ s, SemigroupWithLeftZero (F s)] :
    Bool → Type w
  /-- Single nonzero letter in summand `s`. -/
  | single {s : Bool} (x : F s) (hx : x ≠ 0) : CoprodReducedWord F s
  /-- Non-final nonzero letter `x : F s` with `x * 0 ≠ x` followed by an alternating word in
  summand `!s`. -/
  | cons {s : Bool} (x : F s) (hx : x ≠ 0) (hx0 : x * 0 ≠ x)
      (rest : CoprodReducedWord F (!s)) : CoprodReducedWord F s

/-- Explicit reduced-word carrier for the coproduct of two semigroups with left zero `A` and `B`,
representing `0` together with nonempty alternating words over `{a : A // a ≠ 0}` and
`{b : B // b ≠ 0}` whose non-final letters satisfy `x * 0 ≠ x`. -/
inductive SemigroupLeftZeroCoprod (A : Type u) (B : Type v)
    [SemigroupWithLeftZero A] [SemigroupWithLeftZero B] : Type (max u v)
  /-- The amalgamated left zero element `0`. -/
  | zero : SemigroupLeftZeroCoprod A B
  /-- A nonempty alternating reduced word starting in summand `s` (`false` for `A`, `true` for
  `B`). -/
  | word (s : Bool) (w : CoprodReducedWord (CoprodFactor A B) s) : SemigroupLeftZeroCoprod A B

attribute [nolint simpNF] SemigroupLeftZeroCoprod.zero.sizeOf_spec

namespace SemigroupLeftZeroCoprod

section ConstructionAndUniversalProperty

variable {A : Type u} {B : Type v} {S : Type w}
  [SemigroupWithLeftZero A] [SemigroupWithLeftZero B]

/-- Distinguished left zero `0` of `SemigroupLeftZeroCoprod A B`. -/
instance instZero : Zero (SemigroupLeftZeroCoprod A B) where zero := .zero

/-- Default inhabitant of `SemigroupLeftZeroCoprod A B`, given by `0`. -/
instance instInhabited : Inhabited (SemigroupLeftZeroCoprod A B) where default := 0

/-- Normalization of `SemigroupLeftZeroCoprod.zero` to `0`. -/
@[simp, grind =]
theorem zero_eq : (SemigroupLeftZeroCoprod.zero : SemigroupLeftZeroCoprod A B) = 0 := rfl

/-- Explicit definition of `0` in `SemigroupLeftZeroCoprod A B`. -/
theorem zero_def : (0 : SemigroupLeftZeroCoprod A B) = SemigroupLeftZeroCoprod.zero := rfl

/-- Normalize `x : CoprodFactor A B s` followed by an optional word in summand `!s`. -/
noncomputable def prepend {s : Bool} (x : CoprodFactor A B s)
    (rest : Option (CoprodReducedWord (CoprodFactor A B) (!s))) : SemigroupLeftZeroCoprod A B := by
  classical
  exact if hx : x = 0 then .zero else
    match rest with
    | none => .word s (.single x hx)
    | some w => if hx0 : x * 0 = x then .word s (.single x hx) else .word s (.cons x hx hx0 w)

private theorem prepend_zero {s : Bool}
    (rest : Option (CoprodReducedWord (CoprodFactor A B) (!s))) :
    prepend (0 : CoprodFactor A B s) rest = .zero := by unfold prepend; simp
private theorem prepend_none_of_ne_zero {s : Bool} {x : CoprodFactor A B s} (hx : x ≠ 0) :
    prepend (A := A) (B := B) x none = .word s (.single x hx) := by unfold prepend; simp [hx]
private theorem prepend_some_of_mul_zero_eq {s : Bool} {x : CoprodFactor A B s} (hx : x ≠ 0)
    (hx0 : x * 0 = x) (w : CoprodReducedWord (CoprodFactor A B) (!s)) :
    prepend x (some w) = .word s (.single x hx) := by unfold prepend; simp [hx, hx0]
private theorem prepend_some_of_mul_zero_ne {s : Bool} {x : CoprodFactor A B s} (hx : x ≠ 0)
    (hx0 : x * 0 ≠ x) (w : CoprodReducedWord (CoprodFactor A B) (!s)) :
    prepend x (some w) = .word s (.cons x hx hx0 w) := by unfold prepend; simp [hx, hx0]
private theorem prepend_of_mul_zero_eq {s : Bool} {x : CoprodFactor A B s} (hx0 : x * 0 = x)
    (rest : Option (CoprodReducedWord (CoprodFactor A B) (!s))) :
    prepend x rest = prepend x none := by
  by_cases hx : x = 0
  · subst hx; rw [prepend_zero, prepend_zero]
  · cases rest with
    | none => rfl
    | some w => rw [prepend_some_of_mul_zero_eq hx hx0, prepend_none_of_ne_zero hx]

/-- Left action of `x : CoprodFactor A B s` on `SemigroupLeftZeroCoprod A B`. -/
noncomputable def mulLeft :
    ∀ {s : Bool}, CoprodFactor A B s → SemigroupLeftZeroCoprod A B → SemigroupLeftZeroCoprod A B
  | _, x, .zero => prepend (x * 0) none
  | false, x, .word true w => prepend x (some w)
  | true, x, .word false w => prepend x (some w)
  | false, x, .word false (.single y _) => prepend (x * y) none
  | false, x, .word false (.cons y _ _ rest) => prepend (x * y) (some rest)
  | true, x, .word true (.single y _) => prepend (x * y) none
  | true, x, .word true (.cons y _ _ rest) => prepend (x * y) (some rest)

/-- Structural multiplication of a `CoprodReducedWord` on the left of a coproduct element. -/
noncomputable def mulWord :
    ∀ {s : Bool}, CoprodReducedWord (CoprodFactor A B) s → SemigroupLeftZeroCoprod A B →
      SemigroupLeftZeroCoprod A B
  | _, .single x _, v => mulLeft x v
  | _, .cons x _ _ rest, v => mulLeft x (mulWord rest v)

/-- Multiplication on `SemigroupLeftZeroCoprod A B` given by reduced word concatenation. -/
noncomputable instance instMul : Mul (SemigroupLeftZeroCoprod A B) where
  mul u v := match u with | .zero => .zero | .word _ w => mulWord w v

/-- Bundle a pair of morphisms `(fA, fB)` as a `Bool`-indexed family on `CoprodFactor A B`. -/
def factorHom [SemigroupWithLeftZero S] (fA : A →ₙ*₀ S) (fB : B →ₙ*₀ S) :
    ∀ s : Bool, CoprodFactor A B s →ₙ*₀ S
  | false => { toFun x := fA x.down, map_zero' := map_zero fA, map_mul' _ _ := map_mul fA _ _ }
  | true => { toFun x := fB x.down, map_zero' := map_zero fB, map_mul' _ _ := map_mul fB _ _ }

/-- Evaluate a `CoprodReducedWord` in `S` along an indexed morphism family `f`. -/
def liftWord [SemigroupWithLeftZero S] (f : ∀ s, CoprodFactor A B s →ₙ*₀ S) :
    ∀ {s : Bool}, CoprodReducedWord (CoprodFactor A B) s → S
  | s, .single x _ => f s x
  | s, .cons x _ _ rest => f s x * liftWord f rest

/-- Underlying function of `SemigroupLeftZeroCoprod.lift` for an indexed morphism family `f`. -/
def liftFun [SemigroupWithLeftZero S] (f : ∀ s, CoprodFactor A B s →ₙ*₀ S) :
    SemigroupLeftZeroCoprod A B → S
  | .zero => 0 | .word _ w => liftWord f w

private theorem liftFun_prepend_none [SemigroupWithLeftZero S]
    (f : ∀ s, CoprodFactor A B s →ₙ*₀ S) {s : Bool} (x : CoprodFactor A B s) :
    liftFun f (prepend x none) = f s x := by
  by_cases hx : x = 0
  · subst hx; rw [prepend_zero, map_zero]; rfl
  · rw [prepend_none_of_ne_zero hx]; rfl
private theorem liftFun_prepend_some [SemigroupWithLeftZero S]
    (f : ∀ s, CoprodFactor A B s →ₙ*₀ S) {s : Bool} (x : CoprodFactor A B s)
    (w : CoprodReducedWord (CoprodFactor A B) (!s)) :
    liftFun f (prepend x (some w)) = f s x * liftWord f w := by
  by_cases hx : x = 0
  · subst hx; rw [prepend_zero, map_zero, SemigroupWithLeftZero.zero_mul_apply]; rfl
  · by_cases hx0 : x * 0 = x
    · rw [prepend_some_of_mul_zero_eq hx hx0]; change f s x = f s x * liftWord f w
      conv => lhs; rw [← hx0, map_mul, map_zero]
      conv => rhs; arg 1; rw [← hx0, map_mul, map_zero]
      exact (SemigroupWithLeftZero.mul_zero_mul _ _).symm
    · rw [prepend_some_of_mul_zero_ne hx hx0]; rfl
private theorem liftFun_mulLeft [SemigroupWithLeftZero S] (f : ∀ s, CoprodFactor A B s →ₙ*₀ S)
    {s : Bool} (x : CoprodFactor A B s) (v : SemigroupLeftZeroCoprod A B) :
    liftFun f (mulLeft x v) = f s x * liftFun f v := by
  cases v with
  | zero => rw [mulLeft, liftFun_prepend_none, map_mul, map_zero]; rfl
  | word t w =>
    cases s <;> cases t
    · cases w with
      | single y _ => rw [mulLeft, liftFun_prepend_none, map_mul]; rfl
      | cons y _ _ r => rw [mulLeft, liftFun_prepend_some, map_mul, mul_assoc]; rfl
    · exact liftFun_prepend_some f x w
    · exact liftFun_prepend_some f x w
    · cases w with
      | single y _ => rw [mulLeft, liftFun_prepend_none, map_mul]; rfl
      | cons y _ _ r => rw [mulLeft, liftFun_prepend_some, map_mul, mul_assoc]; rfl
private theorem liftFun_mulWord [SemigroupWithLeftZero S] (f : ∀ s, CoprodFactor A B s →ₙ*₀ S) :
    ∀ {s : Bool} (w : CoprodReducedWord (CoprodFactor A B) s) (v : SemigroupLeftZeroCoprod A B),
      liftFun f (mulWord w v) = liftWord f w * liftFun f v
  | _, .single x _, v => liftFun_mulLeft f x v
  | _, .cons x _ _ rest, v => by rw [mulWord, liftFun_mulLeft, liftFun_mulWord, liftWord, mul_assoc]

/-- Multiplicativity of `SemigroupLeftZeroCoprod.liftFun`. -/
protected theorem liftFun_mul [SemigroupWithLeftZero S] (f : ∀ s, CoprodFactor A B s →ₙ*₀ S)
    (u v : SemigroupLeftZeroCoprod A B) : liftFun f (u * v) = liftFun f u * liftFun f v := by
  cases u with
  | zero => exact (SemigroupWithLeftZero.zero_mul_apply _).symm
  | word _ w => exact liftFun_mulWord f w v

private theorem mulLeft_prepend {s : Bool} (x₁ x₂ : CoprodFactor A B s)
    (rest : Option (CoprodReducedWord (CoprodFactor A B) (!s))) :
    mulLeft x₁ (prepend x₂ rest) = prepend (x₁ * x₂) rest := by
  by_cases hx₂ : x₂ = 0
  · subst hx₂; rw [prepend_zero, mulLeft,
      prepend_of_mul_zero_eq (SemigroupWithLeftZero.mul_zero_mul x₁ 0) rest]
  · cases rest with
    | none => rw [prepend_none_of_ne_zero hx₂]; cases s <;> rfl
    | some w =>
      by_cases hx₂0 : x₂ * 0 = x₂
      · rw [prepend_some_of_mul_zero_eq hx₂ hx₂0]
        have hstep : mulLeft x₁ (.word s (.single x₂ hx₂)) = prepend (x₁ * x₂) none := by
          cases s <;> rfl
        exact hstep.trans (prepend_of_mul_zero_eq (by rw [mul_assoc, hx₂0]) (some w)).symm
      · rw [prepend_some_of_mul_zero_ne hx₂ hx₂0]; cases s <;> rfl
private noncomputable def act (s : Bool) :
    CoprodFactor A B s →ₙ*₀ LeftZeroEnd (some (.zero : SemigroupLeftZeroCoprod A B)) where
  toFun x := ⟨fun | none => some (prepend x none) | some u => some (mulLeft x u)⟩
  map_zero' := by
    apply LeftZeroEnd.ext; rintro (_ | (_ | ⟨t, w⟩))
    · simp [prepend_zero]
    · simp [mulLeft, prepend_zero]
    · cases s <;> cases t <;> cases w <;> simp [mulLeft, prepend_zero]
  map_mul' x₁ x₂ := by
    apply LeftZeroEnd.ext; rintro (_ | (_ | ⟨t, w⟩))
    · exact congrArg some (mulLeft_prepend x₁ x₂ none).symm
    · exact congrArg some ((congrArg (prepend · none) (mul_assoc x₁ x₂ 0)).trans
        (mulLeft_prepend x₁ (x₂ * 0) none).symm)
    · cases s <;> cases t
      · cases w with
        | single y _ =>
          exact congrArg some ((congrArg (prepend · none) (mul_assoc x₁ x₂ y)).trans
            (mulLeft_prepend x₁ (x₂ * y) none).symm)
        | cons y _ _ r =>
          exact congrArg some ((congrArg (prepend · (some r)) (mul_assoc x₁ x₂ y)).trans
            (mulLeft_prepend x₁ (x₂ * y) (some r)).symm)
      · exact congrArg some (mulLeft_prepend x₁ x₂ (some w)).symm
      · exact congrArg some (mulLeft_prepend x₁ x₂ (some w)).symm
      · cases w with
        | single y _ =>
          exact congrArg some ((congrArg (prepend · none) (mul_assoc x₁ x₂ y)).trans
            (mulLeft_prepend x₁ (x₂ * y) none).symm)
        | cons y _ _ r =>
          exact congrArg some ((congrArg (prepend · (some r)) (mul_assoc x₁ x₂ y)).trans
            (mulLeft_prepend x₁ (x₂ * y) (some r)).symm)
private theorem liftWord_act_apply_none :
    ∀ {s : Bool} (w : CoprodReducedWord (CoprodFactor A B) s),
      liftWord (act (A := A) (B := B)) w none = some (.word s w)
  | s, .single x hx => by simp [liftWord, act, prepend_none_of_ne_zero hx]
  | s, .cons x hx hx0 rest => by
    rw [liftWord, LeftZeroEnd.mul_apply, liftWord_act_apply_none]
    cases s <;> exact congrArg some (prepend_some_of_mul_zero_ne hx hx0 rest)
private theorem toEnd_injective :
    Function.Injective (liftFun (act (A := A) (B := B))) := by
  intro u v h
  have hnone : liftFun (act (A := A) (B := B)) u none =
      liftFun (act (A := A) (B := B)) v none := congrArg (fun f ↦ f none) h
  have eval_none : ∀ z, liftFun (act (A := A) (B := B)) z none = some z
    | .zero => rfl | .word _ w => liftWord_act_apply_none w
  rw [eval_none, eval_none] at hnone; exact Option.some.inj hnone

/-- Associativity of multiplication on `SemigroupLeftZeroCoprod A B`. -/
protected theorem mul_assoc (a b c : SemigroupLeftZeroCoprod A B) : a * b * c = a * (b * c) :=
  toEnd_injective (by simp only [SemigroupLeftZeroCoprod.liftFun_mul, mul_assoc])

/-- Semigroup structure on `SemigroupLeftZeroCoprod A B`. -/
noncomputable instance instSemigroup : Semigroup (SemigroupLeftZeroCoprod A B) where
  mul_assoc := SemigroupLeftZeroCoprod.mul_assoc

/-- Semigroup-with-left-zero structure on `SemigroupLeftZeroCoprod A B`. -/
noncomputable instance instSemigroupWithLeftZero :
    SemigroupWithLeftZero (SemigroupLeftZeroCoprod A B) where zero_mul _ := rfl

/-- Zero preservation of `prepend · none` on summand `s`. -/
protected theorem inFactor_map_zero (s : Bool) :
    prepend (0 : CoprodFactor A B s) none = 0 := prepend_zero none

/-- Multiplicativity of `prepend · none` on summand `s`. -/
protected theorem inFactor_map_mul (s : Bool) (x₁ x₂ : CoprodFactor A B s) :
    prepend (A := A) (B := B) (x₁ * x₂) none = prepend x₁ none * prepend x₂ none :=
  toEnd_injective <| by
    rw [SemigroupLeftZeroCoprod.liftFun_mul, liftFun_prepend_none, liftFun_prepend_none,
      liftFun_prepend_none, map_mul]

/-- Canonical left inclusion morphism `A →ₙ*₀ SemigroupLeftZeroCoprod A B`. -/
noncomputable def inl : A →ₙ*₀ SemigroupLeftZeroCoprod A B where
  toFun a := prepend (s := false) ⟨a⟩ none
  map_zero' := SemigroupLeftZeroCoprod.inFactor_map_zero false
  map_mul' a₁ a₂ := SemigroupLeftZeroCoprod.inFactor_map_mul false ⟨a₁⟩ ⟨a₂⟩

/-- Canonical right inclusion morphism `B →ₙ*₀ SemigroupLeftZeroCoprod A B`. -/
noncomputable def inr : B →ₙ*₀ SemigroupLeftZeroCoprod A B where
  toFun b := prepend (s := true) ⟨b⟩ none
  map_zero' := SemigroupLeftZeroCoprod.inFactor_map_zero true
  map_mul' b₁ b₂ := SemigroupLeftZeroCoprod.inFactor_map_mul true ⟨b₁⟩ ⟨b₂⟩

/-- Explicit characterization of `SemigroupLeftZeroCoprod.inl` on nonzero elements. -/
theorem inl_of_ne_zero {a : A} (ha : a ≠ 0) :
    inl (B := B) a = .word false (.single ⟨a⟩ fun h ↦ ha (congrArg ULift.down h)) :=
  prepend_none_of_ne_zero (s := false) _

/-- Explicit characterization of `SemigroupLeftZeroCoprod.inr` on nonzero elements. -/
theorem inr_of_ne_zero {b : B} (hb : b ≠ 0) :
    inr (A := A) b = .word true (.single ⟨b⟩ fun h ↦ hb (congrArg ULift.down h)) :=
  prepend_none_of_ne_zero (s := true) _

/-- The canonical left inclusion `inl : A →ₙ*₀ SemigroupLeftZeroCoprod A B` is injective. -/
theorem inl_injective : Function.Injective (inl (A := A) (B := B)) := by
  refine Function.LeftInverse.injective (g := fun
    | .word false (.single a _) => a.down | _ => 0) fun a ↦ ?_
  by_cases ha : a = 0
  · subst ha; rw [map_zero]
  · rw [inl_of_ne_zero ha]

/-- The canonical right inclusion `inr : B →ₙ*₀ SemigroupLeftZeroCoprod A B` is injective. -/
theorem inr_injective : Function.Injective (inr (A := A) (B := B)) := by
  refine Function.LeftInverse.injective (g := fun
    | .word true (.single b _) => b.down | _ => 0) fun b ↦ ?_
  by_cases hb : b = 0
  · subst hb; rw [map_zero]
  · rw [inr_of_ne_zero hb]

@[simp, grind =] theorem inl_inj {a₁ a₂ : A} :
    inl (B := B) a₁ = inl a₂ ↔ a₁ = a₂ := inl_injective.eq_iff
@[simp, grind =] theorem inr_inj {b₁ b₂ : B} :
    inr (A := A) b₁ = inr b₂ ↔ b₁ = b₂ := inr_injective.eq_iff
@[simp, grind =] theorem inl_eq_zero_iff {a : A} :
    inl (B := B) a = 0 ↔ a = 0 := by rw [← map_zero inl, inl_inj]
@[simp, grind =] theorem inr_eq_zero_iff {b : B} :
    inr (A := A) b = 0 ↔ b = 0 := by rw [← map_zero inr, inr_inj]
@[simp, grind =] theorem inl_eq_inr_iff {a : A} {b : B} :
    inl a = inr b ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, map_zero, map_zero]⟩
  by_cases ha : a = 0
  · subst ha; rw [map_zero] at h; exact ⟨rfl, inr_eq_zero_iff.mp h.symm⟩
  · by_cases hb : b = 0
    · subst hb; rw [map_zero] at h; exact ⟨inl_eq_zero_iff.mp h, rfl⟩
    · rw [inl_of_ne_zero ha, inr_of_ne_zero hb] at h; cases h

/-- The images of `inl` and `inr` in `SemigroupLeftZeroCoprod A B` intersect exclusively in
`{0}`. -/
theorem range_inl_inter_range_inr :
    Set.range (inl (A := A) (B := B)) ∩ Set.range (inr (A := A) (B := B)) = {0} := by
  ext u; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨0, map_zero inl⟩, ⟨0, map_zero inr⟩⟩⟩
  subst ha; exact (inl_eq_inr_iff.mp hb.symm).1 ▸ map_zero inl

/-- Predicate testing whether the final letter of a `CoprodReducedWord` satisfies `x * 0 = x` in
its summand. -/
def WordFinalIsLeftZero : ∀ {s : Bool}, CoprodReducedWord (CoprodFactor A B) s → Prop
  | _, .single x _ => x * 0 = x
  | _, .cons _ _ _ rest => WordFinalIsLeftZero rest

private theorem prepend_ne_word_opp {s t : Bool} (hst : s ≠ t) (x : CoprodFactor A B s)
    (rest : Option (CoprodReducedWord (CoprodFactor A B) (!s)))
    (w : CoprodReducedWord (CoprodFactor A B) t) : prepend x rest ≠ .word t w := by
  by_cases hx : x = 0
  · subst hx; rw [prepend_zero]; intro h; cases h
  · cases rest with
    | none => rw [prepend_none_of_ne_zero hx]; intro h; cases h; exact hst rfl
    | some r =>
      by_cases hx0 : x * 0 = x <;>
        [rw [prepend_some_of_mul_zero_eq hx hx0]; rw [prepend_some_of_mul_zero_ne hx hx0]] <;>
        (intro h; cases h; exact hst rfl)
private theorem mulLeft_ne_word_opp {s t : Bool} (hst : s ≠ t) (x : CoprodFactor A B s)
    (v : SemigroupLeftZeroCoprod A B) (wt : CoprodReducedWord (CoprodFactor A B) t) :
    mulLeft x v ≠ .word t wt := by
  cases v with
  | zero => rw [mulLeft]; exact prepend_ne_word_opp hst _ _ wt
  | word r wr =>
    cases s <;> cases r <;> cases wr <;> rw [mulLeft] <;> exact prepend_ne_word_opp hst _ _ wt
private theorem mulWord_ne_word_opp :
    ∀ {s t : Bool} (w : CoprodReducedWord (CoprodFactor A B) s)
      (v : SemigroupLeftZeroCoprod A B) (wt : CoprodReducedWord (CoprodFactor A B) t),
      s ≠ t → mulWord w v ≠ .word t wt
  | _, _, .single x _, v, wt, hst => mulLeft_ne_word_opp hst x v wt
  | _, _, .cons x _ _ rest, v, wt, hst => mulLeft_ne_word_opp hst x (mulWord rest v) wt
private theorem mulWord_zero_eq_word_iff :
    ∀ {s : Bool} (w : CoprodReducedWord (CoprodFactor A B) s),
      mulWord w 0 = .word s w ↔ WordFinalIsLeftZero w
  | s, .single x hx => by
    change prepend (x * 0) none = .word s (.single x hx) ↔ x * 0 = x
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, prepend_none_of_ne_zero hx]⟩
    by_cases h0 : x * 0 = 0
    · rw [h0, prepend_zero] at h; cases h
    · rw [prepend_none_of_ne_zero h0] at h; injection h with _ hw; injection hw
  | s, .cons x hx hx0 rest => by
    rw [mulWord, WordFinalIsLeftZero, ← mulWord_zero_eq_word_iff rest]
    cases hsub : mulWord rest 0 with
    | zero =>
      refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
      change prepend (x * 0) none = .word s (.cons x hx hx0 rest) at h
      by_cases h0 : x * 0 = 0 <;> [rw [h0, prepend_zero] at h; rw [prepend_none_of_ne_zero h0] at h]
        <;> cases h
    | word t wt =>
      cases s <;> cases t
      · exact (mulWord_ne_word_opp rest 0 wt (by decide) hsub).elim
      · simp [mulLeft, prepend_some_of_mul_zero_ne hx hx0]
      · simp [mulLeft, prepend_some_of_mul_zero_ne hx hx0]
      · exact (mulWord_ne_word_opp rest 0 wt (by decide) hsub).elim

/-- Characterization of left-zero elements in `SemigroupLeftZeroCoprod A B`: `u * 0 = u` holds if
and only if `u = 0` or the final letter of `u` satisfies `x * 0 = x` in its summand. -/
theorem mul_zero_eq_self_iff {u : SemigroupLeftZeroCoprod A B} :
    u * 0 = u ↔ match u with | .zero => True | .word _ w => WordFinalIsLeftZero w := by
  cases u with | zero => simp | word _ w => exact mulWord_zero_eq_word_iff w

/-- Coproduct universal morphism `SemigroupLeftZeroCoprod A B →ₙ*₀ S` induced by morphisms
`fA : A →ₙ*₀ S` and `fB : B →ₙ*₀ S`. -/
def lift [SemigroupWithLeftZero S] (fA : A →ₙ*₀ S) (fB : B →ₙ*₀ S) :
    SemigroupLeftZeroCoprod A B →ₙ*₀ S where
  toFun := liftFun (factorHom fA fB)
  map_zero' := rfl
  map_mul' := SemigroupLeftZeroCoprod.liftFun_mul (factorHom fA fB)

/-- Explicit formula for `SemigroupLeftZeroCoprod.lift`. -/
theorem lift_def [SemigroupWithLeftZero S] (fA : A →ₙ*₀ S) (fB : B →ₙ*₀ S)
    (u : SemigroupLeftZeroCoprod A B) : lift fA fB u = liftFun (factorHom fA fB) u := rfl

@[simp, grind =] theorem lift_inl [SemigroupWithLeftZero S] (fA : A →ₙ*₀ S) (fB : B →ₙ*₀ S)
    (a : A) : lift fA fB (inl a) = fA a :=
  liftFun_prepend_none (factorHom fA fB) (s := false) ⟨a⟩
@[simp, grind =] theorem lift_inr [SemigroupWithLeftZero S] (fA : A →ₙ*₀ S) (fB : B →ₙ*₀ S)
    (b : B) : lift fA fB (inr b) = fB b :=
  liftFun_prepend_none (factorHom fA fB) (s := true) ⟨b⟩
@[simp, grind =] theorem lift_comp_inl [SemigroupWithLeftZero S] (fA : A →ₙ*₀ S) (fB : B →ₙ*₀ S) :
    (lift fA fB).comp inl = fA := SemigroupWithLeftZeroHom.ext (lift_inl fA fB)
@[simp, grind =] theorem lift_comp_inr [SemigroupWithLeftZero S] (fA : A →ₙ*₀ S) (fB : B →ₙ*₀ S) :
    (lift fA fB).comp inr = fB := SemigroupWithLeftZeroHom.ext (lift_inr fA fB)

private theorem map_word_eq_liftWord [SemigroupWithLeftZero S]
    (g : SemigroupLeftZeroCoprod A B →ₙ*₀ S) (fA : A →ₙ*₀ S) (fB : B →ₙ*₀ S)
    (hA : ∀ a, g (inl a) = fA a) (hB : ∀ b, g (inr b) = fB b) :
    ∀ {s : Bool} (w : CoprodReducedWord (CoprodFactor A B) s),
      g (.word s w) = liftWord (factorHom fA fB) w
  | false, .single ⟨a⟩ hx => by
    rw [← inl_of_ne_zero (a := a) fun h ↦ hx (congrArg ULift.up h), hA]; rfl
  | true, .single ⟨b⟩ hx => by
    rw [← inr_of_ne_zero (b := b) fun h ↦ hx (congrArg ULift.up h), hB]; rfl
  | false, .cons ⟨a⟩ hx hx0 rest => by
    have hdec : (.word false (.cons ⟨a⟩ hx hx0 rest) : SemigroupLeftZeroCoprod A B) =
        inl a * .word true rest := by
      rw [inl_of_ne_zero (a := a) fun h ↦ hx (congrArg ULift.up h)]
      exact (prepend_some_of_mul_zero_ne (s := false) hx hx0 rest).symm
    have ih : g (.word true rest) = liftWord (factorHom fA fB) rest :=
      map_word_eq_liftWord g fA fB hA hB rest
    rw [hdec, map_mul, hA, ih]; rfl
  | true, .cons ⟨b⟩ hx hx0 rest => by
    have hdec : (.word true (.cons ⟨b⟩ hx hx0 rest) : SemigroupLeftZeroCoprod A B) =
        inr b * .word false rest := by
      rw [inr_of_ne_zero (b := b) fun h ↦ hx (congrArg ULift.up h)]
      exact (prepend_some_of_mul_zero_ne (s := true) hx hx0 rest).symm
    have ih : g (.word false rest) = liftWord (factorHom fA fB) rest :=
      map_word_eq_liftWord g fA fB hA hB rest
    rw [hdec, map_mul, hB, ih]; rfl

/-- Uniqueness of the coproduct morphism out of `SemigroupLeftZeroCoprod A B`. -/
theorem lift_unique [SemigroupWithLeftZero S] {fA : A →ₙ*₀ S} {fB : B →ₙ*₀ S}
    {g : SemigroupLeftZeroCoprod A B →ₙ*₀ S}
    (hA : ∀ a : A, g (inl a) = fA a) (hB : ∀ b : B, g (inr b) = fB b) : g = lift fA fB := by
  ext u; cases u with
  | zero => change g 0 = lift fA fB 0; rw [map_zero, map_zero]
  | word _ w => exact map_word_eq_liftWord g fA fB hA hB w

/-- Two morphisms out of `SemigroupLeftZeroCoprod A B` are equal if they agree on `inl` and
`inr`. -/
@[ext 1100]
theorem hom_ext [SemigroupWithLeftZero S] {g₁ g₂ : SemigroupLeftZeroCoprod A B →ₙ*₀ S}
    (hA : ∀ a : A, g₁ (inl a) = g₂ (inl a)) (hB : ∀ b : B, g₁ (inr b) = g₂ (inr b)) : g₁ = g₂ :=
  (lift_unique (fA := g₂.comp inl) (fB := g₂.comp inr) hA hB).trans
    (lift_unique (fA := g₂.comp inl) (fB := g₂.comp inr) (fun _ ↦ rfl) (fun _ ↦ rfl)).symm

/-- Universal property equivalence for `SemigroupLeftZeroCoprod A B` as categorical coproduct in
semigroups with left zero. -/
noncomputable def liftEquiv [SemigroupWithLeftZero S] :
    (SemigroupLeftZeroCoprod A B →ₙ*₀ S) ≃ (A →ₙ*₀ S) × (B →ₙ*₀ S) where
  toFun g := (g.comp inl, g.comp inr)
  invFun p := lift p.1 p.2
  left_inv g :=
    (lift_unique (fA := g.comp inl) (fB := g.comp inr) (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
  right_inv p := Prod.ext (lift_comp_inl p.1 p.2) (lift_comp_inr p.1 p.2)

/-- Explicit formula for `SemigroupLeftZeroCoprod.liftEquiv`. -/
theorem liftEquiv_def [SemigroupWithLeftZero S] :
    (liftEquiv : (SemigroupLeftZeroCoprod A B →ₙ*₀ S) ≃ (A →ₙ*₀ S) × (B →ₙ*₀ S)) =
      { toFun := fun g ↦ (g.comp inl, g.comp inr)
        invFun := fun p ↦ lift p.1 p.2
        left_inv := fun g ↦
          (lift_unique (fA := g.comp inl) (fB := g.comp inr) (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
        right_inv := fun p ↦ Prod.ext (lift_comp_inl p.1 p.2) (lift_comp_inr p.1 p.2) } := rfl

@[simp, grind =] theorem liftEquiv_apply [SemigroupWithLeftZero S]
    (g : SemigroupLeftZeroCoprod A B →ₙ*₀ S) : liftEquiv g = (g.comp inl, g.comp inr) := rfl
@[simp, grind =] theorem liftEquiv_symm_apply [SemigroupWithLeftZero S]
    (p : (A →ₙ*₀ S) × (B →ₙ*₀ S)) : liftEquiv.symm p = lift p.1 p.2 := rfl

end ConstructionAndUniversalProperty

end SemigroupLeftZeroCoprod

/-! ### Explicit Repaired Unital $\mathbb{Z}$-Extension of a Semigroup with Left Zero -/

/-- Nonempty alternating reduced words over `{a : A // a ≠ 0}` and `{k : ℤ // k ≠ 0 ∧ k ≠ 1}`
whose non-final `A`-letters satisfy `a * 0 ≠ a`, indexed by the starting summand (`false` for `A`,
`true` for `ℤ`). -/
inductive UnitalIntExtWord (A : Type u) [SemigroupWithLeftZero A] : Bool → Type u
  /-- Single nonzero letter from `A`. -/
  | singleA (a : A) (ha : a ≠ 0) : UnitalIntExtWord A false
  /-- Single integer letter `k` with `k ≠ 0` and `k ≠ 1`. -/
  | singleZ (k : ℤ) (hk0 : k ≠ 0) (hk1 : k ≠ 1) : UnitalIntExtWord A true
  /-- Non-final nonzero letter `a : A` with `a * 0 ≠ a` followed by a `ℤ`-word. -/
  | consA (a : A) (ha : a ≠ 0) (ha0 : a * 0 ≠ a)
      (rest : UnitalIntExtWord A true) : UnitalIntExtWord A false
  /-- Non-final integer letter `k` (`k ≠ 0`, `k ≠ 1`) followed by an `A`-word. -/
  | consZ (k : ℤ) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
      (rest : UnitalIntExtWord A false) : UnitalIntExtWord A true

/-- Explicit reduced-word carrier for the unital amalgamation of a semigroup with left zero `A`
with `(ℤ, *, 1, 0)` along `0_A = 0_ℤ` and `1_ℤ * a = a = a * 1_ℤ`. -/
inductive UnitalSemigroupLeftZeroIntExt (A : Type u) [SemigroupWithLeftZero A] : Type u
  /-- The amalgamated left zero `0`. -/
  | zero : UnitalSemigroupLeftZeroIntExt A
  /-- The adjoined multiplicative identity `1` (amalgamated with `1 : ℤ`). -/
  | one : UnitalSemigroupLeftZeroIntExt A
  /-- A nonempty alternating reduced word starting with a letter from `A`. -/
  | ofWordA (w : UnitalIntExtWord A false) : UnitalSemigroupLeftZeroIntExt A
  /-- A nonempty alternating reduced word starting with a letter from `ℤ \ {0, 1}`. -/
  | ofWordZ (w : UnitalIntExtWord A true) : UnitalSemigroupLeftZeroIntExt A

attribute [nolint simpNF] UnitalSemigroupLeftZeroIntExt.zero.sizeOf_spec
attribute [nolint simpNF] UnitalSemigroupLeftZeroIntExt.one.sizeOf_spec

namespace UnitalSemigroupLeftZeroIntExt

section ConstructionAndUniversalProperty

variable {A : Type u} {S : Type v} [SemigroupWithLeftZero A]

/-- Distinguished left zero `0` of `UnitalSemigroupLeftZeroIntExt A`. -/
instance instZero : Zero (UnitalSemigroupLeftZeroIntExt A) where zero := .zero

/-- Distinguished multiplicative identity `1` of `UnitalSemigroupLeftZeroIntExt A`. -/
instance instOne : One (UnitalSemigroupLeftZeroIntExt A) where one := .one

/-- Default inhabitant of `UnitalSemigroupLeftZeroIntExt A`, given by `0`. -/
instance instInhabited : Inhabited (UnitalSemigroupLeftZeroIntExt A) where default := 0

/-- Normalization of `UnitalSemigroupLeftZeroIntExt.zero` to `0`. -/
@[simp, grind =]
theorem zero_eq : (UnitalSemigroupLeftZeroIntExt.zero : UnitalSemigroupLeftZeroIntExt A) = 0 := rfl

/-- Explicit definition of `0` in `UnitalSemigroupLeftZeroIntExt A`. -/
theorem zero_def : (0 : UnitalSemigroupLeftZeroIntExt A) = .zero := rfl

/-- Normalization of `UnitalSemigroupLeftZeroIntExt.one` to `1`. -/
@[simp, grind =]
theorem one_eq : (UnitalSemigroupLeftZeroIntExt.one : UnitalSemigroupLeftZeroIntExt A) = 1 := rfl

/-- Explicit definition of `1` in `UnitalSemigroupLeftZeroIntExt A`. -/
theorem one_def : (1 : UnitalSemigroupLeftZeroIntExt A) = .one := rfl

@[simp] theorem zero_ne_one : (0 : UnitalSemigroupLeftZeroIntExt A) ≠ 1 := fun h ↦ by cases h
@[simp] theorem one_ne_zero : (1 : UnitalSemigroupLeftZeroIntExt A) ≠ 0 := fun h ↦ by cases h

/-- `UnitalSemigroupLeftZeroIntExt A` is nontrivial for every `SemigroupWithLeftZero A`. -/
instance instNontrivial : Nontrivial (UnitalSemigroupLeftZeroIntExt A) := ⟨⟨0, 1, zero_ne_one⟩⟩

/-- Embed a `UnitalIntExtWord A s` into `UnitalSemigroupLeftZeroIntExt A`. -/
def ofWord : {s : Bool} → UnitalIntExtWord A s → UnitalSemigroupLeftZeroIntExt A
  | false, wA => .ofWordA wA | true, wZ => .ofWordZ wZ

/-- Normalize `a : A` followed by an optional `ℤ`-word into `UnitalSemigroupLeftZeroIntExt A`. -/
noncomputable def prependA (a : A)
    (rest : Option (UnitalIntExtWord A true)) : UnitalSemigroupLeftZeroIntExt A := by
  classical
  exact if ha : a = 0 then .zero else
    match rest with
    | none => .ofWordA (.singleA a ha)
    | some wZ =>
      if ha0 : a * 0 = a then .ofWordA (.singleA a ha) else .ofWordA (.consA a ha ha0 wZ)

/-- Normalize `k : ℤ` followed by an optional `A`-word into `UnitalSemigroupLeftZeroIntExt A`. -/
def prependZ (k : ℤ)
    (rest : Option (UnitalIntExtWord A false)) : UnitalSemigroupLeftZeroIntExt A :=
  if hk0 : k = 0 then .zero
  else if hk1 : k = 1 then match rest with | none => .one | some wA => .ofWordA wA
  else match rest with
    | none => .ofWordZ (.singleZ k hk0 hk1) | some wA => .ofWordZ (.consZ k hk0 hk1 wA)

private theorem prependA_zero (rest : Option (UnitalIntExtWord A true)) :
    prependA (0 : A) rest = .zero := by unfold prependA; simp
private theorem prependA_none_of_ne_zero {a : A} (ha : a ≠ 0) :
    prependA a none = .ofWordA (.singleA a ha) := by unfold prependA; simp [ha]
private theorem prependA_some_of_mul_zero_eq {a : A} (ha : a ≠ 0) (ha0 : a * 0 = a)
    (wZ : UnitalIntExtWord A true) :
    prependA a (some wZ) = .ofWordA (.singleA a ha) := by unfold prependA; simp [ha, ha0]
private theorem prependA_some_of_mul_zero_ne {a : A} (ha : a ≠ 0) (ha0 : a * 0 ≠ a)
    (wZ : UnitalIntExtWord A true) :
    prependA a (some wZ) = .ofWordA (.consA a ha ha0 wZ) := by unfold prependA; simp [ha, ha0]
private theorem prependA_of_mul_zero_eq {a : A} (ha0 : a * 0 = a)
    (rest : Option (UnitalIntExtWord A true)) : prependA a rest = prependA a none := by
  by_cases ha : a = 0
  · subst ha; rw [prependA_zero, prependA_zero]
  · cases rest with
    | none => rfl
    | some wZ => rw [prependA_some_of_mul_zero_eq ha ha0, prependA_none_of_ne_zero ha]
private theorem prependZ_zero (rest : Option (UnitalIntExtWord A false)) :
    prependZ (A := A) 0 rest = .zero := rfl
private theorem prependZ_none_of_ne {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    prependZ (A := A) k none = .ofWordZ (.singleZ k hk0 hk1) := by unfold prependZ; simp [hk0, hk1]
private theorem prependZ_some_of_ne {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (wA : UnitalIntExtWord A false) :
    prependZ k (some wA) = .ofWordZ (.consZ k hk0 hk1 wA) := by unfold prependZ; simp [hk0, hk1]

/-- Left action of `a : A` on `UnitalSemigroupLeftZeroIntExt A`. -/
noncomputable def mulLeftA (a : A) :
    UnitalSemigroupLeftZeroIntExt A → UnitalSemigroupLeftZeroIntExt A
  | .zero => prependA (a * 0) none | .one => prependA a none | .ofWordZ wZ => prependA a (some wZ)
  | .ofWordA (.singleA a' _) => prependA (a * a') none
  | .ofWordA (.consA a' _ _ wZ) => prependA (a * a') (some wZ)

/-- Left action of `k : ℤ` on `UnitalSemigroupLeftZeroIntExt A`. -/
def mulLeftZ (k : ℤ) : UnitalSemigroupLeftZeroIntExt A → UnitalSemigroupLeftZeroIntExt A
  | .zero => .zero | .one => prependZ k none | .ofWordA wA => prependZ k (some wA)
  | .ofWordZ (.singleZ k' _ _) => prependZ (k * k') none
  | .ofWordZ (.consZ k' _ _ wA) => prependZ (k * k') (some wA)

/-- Structural multiplication of a `UnitalIntExtWord` on the left of an element of
`UnitalSemigroupLeftZeroIntExt A`. -/
noncomputable def mulWord :
    {s : Bool} → UnitalIntExtWord A s → UnitalSemigroupLeftZeroIntExt A →
      UnitalSemigroupLeftZeroIntExt A
  | _, .singleA a _, v => mulLeftA a v | _, .singleZ k _ _, v => mulLeftZ k v
  | _, .consA a _ _ rest, v => mulLeftA a (mulWord rest v)
  | _, .consZ k _ _ rest, v => mulLeftZ k (mulWord rest v)

/-- Multiplication on `UnitalSemigroupLeftZeroIntExt A`. -/
noncomputable instance instMul : Mul (UnitalSemigroupLeftZeroIntExt A) where
  mul u v :=
    match u with
    | .zero => .zero | .one => v | .ofWordA wA => mulWord wA v | .ofWordZ wZ => mulWord wZ v

/-- Evaluate a `UnitalIntExtWord` in `S` along morphisms `fA : A →ₙ*₀ S` and `fZ : ℤ →*ₗ₀ S`. -/
def liftWord [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S) :
    {s : Bool} → UnitalIntExtWord A s → S
  | _, .singleA a _ => fA a | _, .singleZ k _ _ => fZ k
  | _, .consA a _ _ rest => fA a * liftWord fA fZ rest
  | _, .consZ k _ _ rest => fZ k * liftWord fA fZ rest

/-- Underlying function of `UnitalSemigroupLeftZeroIntExt.lift`. -/
def liftFun [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S) :
    UnitalSemigroupLeftZeroIntExt A → S
  | .zero => 0 | .one => 1 | .ofWordA wA => liftWord fA fZ wA | .ofWordZ wZ => liftWord fA fZ wZ

private theorem liftFun_prependA_none [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S)
    (a : A) : liftFun fA fZ (prependA a none) = fA a := by
  by_cases ha : a = 0
  · subst ha; rw [prependA_zero, map_zero]; rfl
  · rw [prependA_none_of_ne_zero ha]; rfl
private theorem liftFun_prependA_some [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S)
    (a : A) (wZ : UnitalIntExtWord A true) :
    liftFun fA fZ (prependA a (some wZ)) = fA a * liftWord fA fZ wZ := by
  by_cases ha : a = 0
  · subst ha; rw [prependA_zero, map_zero, SemigroupWithLeftZero.zero_mul_apply]; rfl
  · by_cases ha0 : a * 0 = a
    · rw [prependA_some_of_mul_zero_eq ha ha0]; change fA a = fA a * liftWord fA fZ wZ
      conv => lhs; rw [← ha0, map_mul, map_zero]
      conv => rhs; arg 1; rw [← ha0, map_mul, map_zero]
      exact (SemigroupWithLeftZero.mul_zero_mul _ _).symm
    · rw [prependA_some_of_mul_zero_ne ha ha0]; rfl
private theorem liftFun_mulLeftA [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S) (a : A)
    (v : UnitalSemigroupLeftZeroIntExt A) :
    liftFun fA fZ (mulLeftA a v) = fA a * liftFun fA fZ v := by
  cases v with
  | zero => rw [mulLeftA, liftFun_prependA_none, map_mul, map_zero]; rfl
  | one => rw [mulLeftA, liftFun_prependA_none]; exact (_root_.mul_one _).symm
  | ofWordZ wZ => exact liftFun_prependA_some fA fZ a wZ
  | ofWordA wA =>
    cases wA with
    | singleA a' _ => rw [mulLeftA, liftFun_prependA_none, map_mul]; rfl
    | consA a' _ _ wZ => rw [mulLeftA, liftFun_prependA_some, map_mul, mul_assoc]; rfl
private theorem liftFun_prependZ_none [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S)
    (k : ℤ) : liftFun fA fZ (prependZ k none) = fZ k := by
  by_cases hk0 : k = 0
  · subst hk0; rw [prependZ_zero, map_zero]; rfl
  · by_cases hk1 : k = 1
    · subst hk1; rw [show prependZ (A := A) 1 none = .one from rfl, map_one]; rfl
    · rw [prependZ_none_of_ne hk0 hk1]; rfl
private theorem liftFun_prependZ_some [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S)
    (k : ℤ) (wA : UnitalIntExtWord A false) :
    liftFun fA fZ (prependZ k (some wA)) = fZ k * liftWord fA fZ wA := by
  by_cases hk0 : k = 0
  · subst hk0; rw [prependZ_zero, map_zero, SemigroupWithLeftZero.zero_mul_apply]; rfl
  · by_cases hk1 : k = 1
    · subst hk1; rw [show prependZ 1 (some wA) = .ofWordA wA from rfl, map_one, one_mul]; rfl
    · rw [prependZ_some_of_ne hk0 hk1]; rfl
private theorem liftFun_mulLeftZ [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S) (k : ℤ)
    (v : UnitalSemigroupLeftZeroIntExt A) :
    liftFun fA fZ (mulLeftZ k v) = fZ k * liftFun fA fZ v := by
  cases v with
  | zero => change 0 = fZ k * 0; rw [← map_zero fZ, ← map_mul, mul_zero, map_zero]
  | one => rw [mulLeftZ, liftFun_prependZ_none]; exact (_root_.mul_one _).symm
  | ofWordA wA => exact liftFun_prependZ_some fA fZ k wA
  | ofWordZ wZ =>
    cases wZ with
    | singleZ k' _ _ => rw [mulLeftZ, liftFun_prependZ_none, map_mul]; rfl
    | consZ k' _ _ wA => rw [mulLeftZ, liftFun_prependZ_some, map_mul, mul_assoc]; rfl
private theorem liftFun_mulWord [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S) :
    ∀ {s : Bool} (w : UnitalIntExtWord A s) (v : UnitalSemigroupLeftZeroIntExt A),
      liftFun fA fZ (mulWord w v) = liftWord fA fZ w * liftFun fA fZ v
  | _, .singleA a _, v => liftFun_mulLeftA fA fZ a v
  | _, .singleZ k _ _, v => liftFun_mulLeftZ fA fZ k v
  | _, .consA a _ _ rest, v => by
    rw [mulWord, liftFun_mulLeftA, liftFun_mulWord, liftWord, mul_assoc]
  | _, .consZ k _ _ rest, v => by
    rw [mulWord, liftFun_mulLeftZ, liftFun_mulWord, liftWord, mul_assoc]

/-- Multiplicativity of `UnitalSemigroupLeftZeroIntExt.liftFun`. -/
protected theorem liftFun_mul [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S)
    (u v : UnitalSemigroupLeftZeroIntExt A) :
    liftFun fA fZ (u * v) = liftFun fA fZ u * liftFun fA fZ v := by
  cases u with
  | zero => exact (SemigroupWithLeftZero.zero_mul_apply _).symm
  | one => exact (one_mul _).symm
  | ofWordA wA => exact liftFun_mulWord fA fZ wA v
  | ofWordZ wZ => exact liftFun_mulWord fA fZ wZ v

private theorem mulLeftA_prependA (a₁ a₂ : A) (rest : Option (UnitalIntExtWord A true)) :
    mulLeftA a₁ (prependA a₂ rest) = prependA (a₁ * a₂) rest := by
  by_cases ha₂ : a₂ = 0
  · subst ha₂; rw [prependA_zero, mulLeftA,
      prependA_of_mul_zero_eq (SemigroupWithLeftZero.mul_zero_mul a₁ 0) rest]
  · cases rest with
    | none => rw [prependA_none_of_ne_zero ha₂, mulLeftA]
    | some wZ =>
      by_cases ha₂0 : a₂ * 0 = a₂
      · rw [prependA_some_of_mul_zero_eq ha₂ ha₂0, mulLeftA]
        exact (prependA_of_mul_zero_eq (by rw [mul_assoc, ha₂0]) (some wZ)).symm
      · rw [prependA_some_of_mul_zero_ne ha₂ ha₂0, mulLeftA]
private theorem mulLeftZ_prependZ (k₁ k₂ : ℤ) (rest : Option (UnitalIntExtWord A false)) :
    mulLeftZ k₁ (prependZ k₂ rest) = prependZ (k₁ * k₂) rest := by
  by_cases hk₂0 : k₂ = 0
  · subst hk₂0; rw [prependZ_zero, mul_zero, prependZ_zero]; rfl
  · by_cases hk₂1 : k₂ = 1
    · subst hk₂1; rw [mul_one]; cases rest <;> rfl
    · cases rest with
      | none => rw [prependZ_none_of_ne hk₂0 hk₂1, mulLeftZ]
      | some wA => rw [prependZ_some_of_ne hk₂0 hk₂1, mulLeftZ]
private noncomputable def actA :
    A →ₙ*₀ LeftZeroEnd (.zero : UnitalSemigroupLeftZeroIntExt A) where
  toFun a := ⟨mulLeftA a⟩
  map_zero' := by
    apply LeftZeroEnd.ext; rintro (_ | _ | wA | wZ)
    · simp [mulLeftA, prependA_zero]
    · simp [mulLeftA, prependA_zero]
    · cases wA <;> simp [mulLeftA, prependA_zero]
    · simp [mulLeftA, prependA_zero]
  map_mul' a₁ a₂ := by
    apply LeftZeroEnd.ext; rintro (_ | _ | wA | wZ)
    · exact (congrArg (prependA · none) (mul_assoc a₁ a₂ 0)).trans
        (mulLeftA_prependA a₁ (a₂ * 0) none).symm
    · exact (mulLeftA_prependA a₁ a₂ none).symm
    · cases wA with
      | singleA a' _ =>
        exact (congrArg (prependA · none) (mul_assoc a₁ a₂ a')).trans
          (mulLeftA_prependA a₁ (a₂ * a') none).symm
      | consA a' _ _ wZ =>
        exact (congrArg (prependA · (some wZ)) (mul_assoc a₁ a₂ a')).trans
          (mulLeftA_prependA a₁ (a₂ * a') (some wZ)).symm
    · exact (mulLeftA_prependA a₁ a₂ (some wZ)).symm
private def actZ : ℤ →*ₗ₀ LeftZeroEnd (.zero : UnitalSemigroupLeftZeroIntExt A) where
  toFun k := ⟨mulLeftZ k⟩
  map_zero' := by
    apply LeftZeroEnd.ext; rintro (_ | _ | wA | wZ) <;> try rfl
    cases wZ <;> simp [mulLeftZ, prependZ_zero]
  map_one' := by
    apply LeftZeroEnd.ext; rintro (_ | _ | wA | wZ) <;> try rfl
    cases wZ with
    | singleZ k' hk0 hk1 => simp [mulLeftZ, prependZ_none_of_ne hk0 hk1]
    | consZ k' hk0 hk1 wA => simp [mulLeftZ, prependZ_some_of_ne hk0 hk1]
  map_mul' k₁ k₂ := by
    apply LeftZeroEnd.ext; rintro (_ | _ | wA | wZ)
    · rfl
    · exact (mulLeftZ_prependZ k₁ k₂ none).symm
    · exact (mulLeftZ_prependZ k₁ k₂ (some wA)).symm
    · cases wZ with
      | singleZ k' _ _ =>
        exact (congrArg (prependZ · none) (mul_assoc k₁ k₂ k')).trans
          (mulLeftZ_prependZ k₁ (k₂ * k') none).symm
      | consZ k' _ _ wA =>
        exact (congrArg (prependZ · (some wA)) (mul_assoc k₁ k₂ k')).trans
          (mulLeftZ_prependZ k₁ (k₂ * k') (some wA)).symm
private theorem liftWord_act_apply_one :
    ∀ {s : Bool} (w : UnitalIntExtWord A s),
      liftWord (actA (A := A)) actZ w .one = ofWord w
  | false, .singleA a ha => by simp [liftWord, actA, ofWord, mulLeftA, prependA_none_of_ne_zero ha]
  | true, .singleZ k hk0 hk1 => by
    simp [liftWord, actZ, ofWord, mulLeftZ, prependZ_none_of_ne hk0 hk1]
  | false, .consA a ha ha0 rest => by
    rw [liftWord, LeftZeroEnd.mul_apply, liftWord_act_apply_one]
    simp [actA, ofWord, mulLeftA, prependA_some_of_mul_zero_ne ha ha0]
  | true, .consZ k hk0 hk1 rest => by
    rw [liftWord, LeftZeroEnd.mul_apply, liftWord_act_apply_one]
    simp [actZ, ofWord, mulLeftZ, prependZ_some_of_ne hk0 hk1]
private theorem toEnd_injective : Function.Injective (liftFun (actA (A := A)) actZ) := by
  intro u v h
  have hone : liftFun (actA (A := A)) actZ u .one = liftFun (actA (A := A)) actZ v .one :=
    congrArg (fun f ↦ f .one) h
  have eval_one : ∀ z, liftFun (actA (A := A)) actZ z .one = z
    | .zero => rfl | .one => rfl | .ofWordA wA => liftWord_act_apply_one wA
    | .ofWordZ wZ => liftWord_act_apply_one wZ
  rwa [eval_one, eval_one] at hone

/-- Associativity of multiplication on `UnitalSemigroupLeftZeroIntExt A`. -/
protected theorem mul_assoc (a b c : UnitalSemigroupLeftZeroIntExt A) : a * b * c = a * (b * c) :=
  toEnd_injective (by simp only [UnitalSemigroupLeftZeroIntExt.liftFun_mul, mul_assoc])

/-- Right identity law on `UnitalSemigroupLeftZeroIntExt A`. -/
protected theorem mul_one (u : UnitalSemigroupLeftZeroIntExt A) : u * 1 = u :=
  toEnd_injective (by rw [UnitalSemigroupLeftZeroIntExt.liftFun_mul]; exact _root_.mul_one _)

/-- Multiplicative monoid structure on `UnitalSemigroupLeftZeroIntExt A`. -/
noncomputable instance instMonoid : Monoid (UnitalSemigroupLeftZeroIntExt A) where
  mul_assoc := UnitalSemigroupLeftZeroIntExt.mul_assoc
  one_mul _ := rfl
  mul_one := UnitalSemigroupLeftZeroIntExt.mul_one

/-- Monoid-with-left-zero structure on `UnitalSemigroupLeftZeroIntExt A`. -/
noncomputable instance instMonoidWithLeftZero :
    MonoidWithLeftZero (UnitalSemigroupLeftZeroIntExt A) where zero_mul _ := rfl

/-- Zero preservation of `prependA · none`. -/
protected theorem inl_map_zero :
    prependA (0 : A) (none : Option (UnitalIntExtWord A true)) = 0 := prependA_zero none

/-- Multiplicativity of `prependA · none`. -/
protected theorem inl_map_mul (a₁ a₂ : A) :
    prependA (a₁ * a₂) none = prependA a₁ none * prependA a₂ none :=
  toEnd_injective <| by
    rw [UnitalSemigroupLeftZeroIntExt.liftFun_mul, liftFun_prependA_none, liftFun_prependA_none,
      liftFun_prependA_none, map_mul]

/-- Multiplicativity of `prependZ · none`. -/
protected theorem inr_map_mul (k₁ k₂ : ℤ) :
    prependZ (A := A) (k₁ * k₂) none = prependZ k₁ none * prependZ k₂ none :=
  toEnd_injective <| by
    rw [UnitalSemigroupLeftZeroIntExt.liftFun_mul, liftFun_prependZ_none, liftFun_prependZ_none,
      liftFun_prependZ_none, map_mul]

/-- Canonical inclusion `A →ₙ*₀ UnitalSemigroupLeftZeroIntExt A` as a morphism of semigroups with
left zero. -/
noncomputable def inl : A →ₙ*₀ UnitalSemigroupLeftZeroIntExt A where
  toFun a := prependA a none
  map_zero' := UnitalSemigroupLeftZeroIntExt.inl_map_zero
  map_mul' := UnitalSemigroupLeftZeroIntExt.inl_map_mul

/-- Canonical unital inclusion `ℤ →*ₗ₀ UnitalSemigroupLeftZeroIntExt A` as a morphism of monoids
with left zero, sending `1 : ℤ` to `1` and `0 : ℤ` to `0`. -/
def inr : ℤ →*ₗ₀ UnitalSemigroupLeftZeroIntExt A where
  toFun k := prependZ k none
  map_zero' := rfl
  map_one' := rfl
  map_mul' := UnitalSemigroupLeftZeroIntExt.inr_map_mul

/-- Explicit characterization of `UnitalSemigroupLeftZeroIntExt.inl` on nonzero elements. -/
theorem inl_of_ne_zero {a : A} (ha : a ≠ 0) :
    inl a = .ofWordA (.singleA a ha) := prependA_none_of_ne_zero ha

/-- Explicit characterization of `UnitalSemigroupLeftZeroIntExt.inr` off `0` and `1`. -/
theorem inr_of_ne {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    inr (A := A) k = .ofWordZ (.singleZ k hk0 hk1) := prependZ_none_of_ne hk0 hk1

/-- The canonical inclusion `inl : A →ₙ*₀ UnitalSemigroupLeftZeroIntExt A` is injective. -/
theorem inl_injective : Function.Injective (inl (A := A)) := by
  refine Function.LeftInverse.injective (g := fun
    | .ofWordA (.singleA a _) => a | _ => 0) fun a ↦ ?_
  by_cases ha : a = 0
  · subst ha; rw [map_zero]
  · rw [inl_of_ne_zero ha]

/-- The canonical inclusion `inr : ℤ →*ₗ₀ UnitalSemigroupLeftZeroIntExt A` is injective. -/
theorem inr_injective : Function.Injective (inr (A := A)) := by
  refine Function.LeftInverse.injective (g := fun
    | .zero => 0 | .one => 1 | .ofWordZ (.singleZ k _ _) => k | _ => 0) fun k ↦ ?_
  by_cases hk0 : k = 0
  · subst hk0; rfl
  · by_cases hk1 : k = 1
    · subst hk1; rfl
    · rw [inr_of_ne hk0 hk1]

@[simp, grind =] theorem inl_inj {a₁ a₂ : A} : inl a₁ = inl a₂ ↔ a₁ = a₂ := inl_injective.eq_iff
@[simp, grind =] theorem inr_inj {k₁ k₂ : ℤ} :
    inr (A := A) k₁ = inr k₂ ↔ k₁ = k₂ := inr_injective.eq_iff
@[simp, grind =] theorem inl_eq_zero_iff {a : A} : inl a = 0 ↔ a = 0 := by
  rw [← map_zero inl, inl_inj]
@[simp, grind =] theorem inr_eq_zero_iff {k : ℤ} : inr (A := A) k = 0 ↔ k = 0 := by
  rw [← map_zero inr, inr_inj]
@[simp, grind =] theorem inr_eq_one_iff {k : ℤ} : inr (A := A) k = 1 ↔ k = 1 := by
  rw [← map_one inr, inr_inj]
@[simp] theorem inl_ne_one (a : A) : inl a ≠ 1 := by
  by_cases ha : a = 0
  · subst ha; rw [map_zero]; exact zero_ne_one
  · rw [inl_of_ne_zero ha]; intro h; cases h
@[simp, grind =] theorem inl_eq_inr_iff {a : A} {k : ℤ} :
    inl a = inr k ↔ a = 0 ∧ k = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, map_zero, map_zero]⟩
  by_cases ha : a = 0
  · subst ha; rw [map_zero] at h; exact ⟨rfl, inr_eq_zero_iff.mp h.symm⟩
  · by_cases hk0 : k = 0
    · subst hk0; rw [map_zero] at h; exact ⟨inl_eq_zero_iff.mp h, rfl⟩
    · by_cases hk1 : k = 1
      · subst hk1; rw [map_one] at h; exact (inl_ne_one a h).elim
      · rw [inl_of_ne_zero ha, inr_of_ne hk0 hk1] at h; cases h

/-- The images of `inl : A →ₙ*₀ UnitalSemigroupLeftZeroIntExt A` and
`inr : ℤ →*ₗ₀ UnitalSemigroupLeftZeroIntExt A` intersect exclusively in `{0}`. -/
theorem range_inl_inter_range_inr :
    Set.range (inl (A := A)) ∩ Set.range (inr (A := A)) = {0} := by
  ext u; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨a, ha⟩, ⟨k, hk⟩⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨0, map_zero inl⟩, ⟨0, map_zero inr⟩⟩⟩
  subst ha; exact (inl_eq_inr_iff.mp hk.symm).1 ▸ map_zero inl

/-- Universal morphism `UnitalSemigroupLeftZeroIntExt A →*ₗ₀ S` induced by morphisms
`fA : A →ₙ*₀ S` and `fZ : ℤ →*ₗ₀ S` into any monoid with left zero `S`. -/
def lift [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S) :
    UnitalSemigroupLeftZeroIntExt A →*ₗ₀ S where
  toFun := liftFun fA fZ
  map_zero' := rfl
  map_one' := rfl
  map_mul' := UnitalSemigroupLeftZeroIntExt.liftFun_mul fA fZ

/-- Explicit formula for `UnitalSemigroupLeftZeroIntExt.lift`. -/
theorem lift_def [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S)
    (u : UnitalSemigroupLeftZeroIntExt A) : lift fA fZ u = liftFun fA fZ u := rfl

@[simp, grind =] theorem lift_inl [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S)
    (a : A) : lift fA fZ (inl a) = fA a := liftFun_prependA_none fA fZ a
@[simp, grind =] theorem lift_inr [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S)
    (k : ℤ) : lift fA fZ (inr k) = fZ k := liftFun_prependZ_none fA fZ k
@[simp, grind =] theorem lift_comp_inl [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S) :
    (lift fA fZ).toSemigroupWithLeftZeroHom.comp inl = fA :=
  SemigroupWithLeftZeroHom.ext (lift_inl fA fZ)
@[simp, grind =] theorem lift_comp_inr [MonoidWithLeftZero S] (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S) :
    (lift fA fZ).comp inr = fZ := MonoidWithLeftZeroHom.ext (lift_inr fA fZ)

private theorem map_unitalWord_eq_liftWord [MonoidWithLeftZero S] :
    ∀ {s : Bool} (w : UnitalIntExtWord A s) (g : UnitalSemigroupLeftZeroIntExt A →*ₗ₀ S)
      (fA : A →ₙ*₀ S) (fZ : ℤ →*ₗ₀ S),
      (∀ a, g (inl a) = fA a) → (∀ k, g (inr k) = fZ k) → g (ofWord w) = liftWord fA fZ w
  | false, .singleA a ha, g, fA, _, hA, _ => by rw [ofWord, ← inl_of_ne_zero ha, hA]; rfl
  | true, .singleZ k hk0 hk1, g, _, fZ, _, hZ => by rw [ofWord, ← inr_of_ne hk0 hk1, hZ]; rfl
  | false, .consA a ha ha0 rest, g, fA, fZ, hA, hZ => by
    have hdec : ofWord (.consA a ha ha0 rest) = inl a * ofWord rest := by
      rw [ofWord, ofWord, inl_of_ne_zero ha]
      exact (prependA_some_of_mul_zero_ne ha ha0 rest).symm
    rw [hdec, map_mul, hA, map_unitalWord_eq_liftWord rest g fA fZ hA hZ, liftWord]
  | true, .consZ k hk0 hk1 rest, g, fA, fZ, hA, hZ => by
    have hdec : ofWord (.consZ k hk0 hk1 rest) = inr k * ofWord rest := by
      rw [ofWord, ofWord, inr_of_ne hk0 hk1]
      exact (prependZ_some_of_ne hk0 hk1 rest).symm
    rw [hdec, map_mul, hZ, map_unitalWord_eq_liftWord rest g fA fZ hA hZ, liftWord]

/-- Uniqueness of the universal morphism out of `UnitalSemigroupLeftZeroIntExt A`. -/
theorem lift_unique [MonoidWithLeftZero S] {fA : A →ₙ*₀ S} {fZ : ℤ →*ₗ₀ S}
    {g : UnitalSemigroupLeftZeroIntExt A →*ₗ₀ S}
    (hA : ∀ a : A, g (inl a) = fA a) (hZ : ∀ k : ℤ, g (inr k) = fZ k) : g = lift fA fZ := by
  ext u; cases u with
  | zero => change g 0 = lift fA fZ 0; rw [map_zero, map_zero]
  | one => change g 1 = lift fA fZ 1; rw [map_one, map_one]
  | ofWordA wA => exact map_unitalWord_eq_liftWord wA g fA fZ hA hZ
  | ofWordZ wZ => exact map_unitalWord_eq_liftWord wZ g fA fZ hA hZ

/-- Two morphisms out of `UnitalSemigroupLeftZeroIntExt A` are equal if they agree on `inl` and
`inr`. -/
@[ext 1100]
theorem hom_ext [MonoidWithLeftZero S] {g₁ g₂ : UnitalSemigroupLeftZeroIntExt A →*ₗ₀ S}
    (hA : ∀ a : A, g₁ (inl a) = g₂ (inl a)) (hZ : ∀ k : ℤ, g₁ (inr k) = g₂ (inr k)) : g₁ = g₂ :=
  (lift_unique (fA := g₂.toSemigroupWithLeftZeroHom.comp inl) (fZ := g₂.comp inr) hA hZ).trans
    (lift_unique (fA := g₂.toSemigroupWithLeftZeroHom.comp inl) (fZ := g₂.comp inr)
      (fun _ ↦ rfl) (fun _ ↦ rfl)).symm

/-- Universal property equivalence `(UnitalSemigroupLeftZeroIntExt A →*ₗ₀ S) ≃ (A →ₙ*₀ S) ×
(ℤ →*ₗ₀ S)` for the unital $\mathbb{Z}$-extension of `A`. -/
noncomputable def liftEquiv [MonoidWithLeftZero S] :
    (UnitalSemigroupLeftZeroIntExt A →*ₗ₀ S) ≃ (A →ₙ*₀ S) × (ℤ →*ₗ₀ S) where
  toFun g := (g.toSemigroupWithLeftZeroHom.comp inl, g.comp inr)
  invFun p := lift p.1 p.2
  left_inv g := (lift_unique (fA := g.toSemigroupWithLeftZeroHom.comp inl) (fZ := g.comp inr)
    (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
  right_inv p := Prod.ext (lift_comp_inl p.1 p.2) (lift_comp_inr p.1 p.2)

/-- Explicit formula for `UnitalSemigroupLeftZeroIntExt.liftEquiv`. -/
theorem liftEquiv_def [MonoidWithLeftZero S] :
    (liftEquiv : (UnitalSemigroupLeftZeroIntExt A →*ₗ₀ S) ≃ (A →ₙ*₀ S) × (ℤ →*ₗ₀ S)) =
      { toFun := fun g ↦ (g.toSemigroupWithLeftZeroHom.comp inl, g.comp inr)
        invFun := fun p ↦ lift p.1 p.2
        left_inv := fun g ↦
          (lift_unique (fA := g.toSemigroupWithLeftZeroHom.comp inl) (fZ := g.comp inr)
            (fun _ ↦ rfl) (fun _ ↦ rfl)).symm
        right_inv := fun p ↦ Prod.ext (lift_comp_inl p.1 p.2) (lift_comp_inr p.1 p.2) } := rfl

@[simp, grind =] theorem liftEquiv_apply [MonoidWithLeftZero S]
    (g : UnitalSemigroupLeftZeroIntExt A →*ₗ₀ S) :
    liftEquiv g = (g.toSemigroupWithLeftZeroHom.comp inl, g.comp inr) := rfl
@[simp, grind =] theorem liftEquiv_symm_apply [MonoidWithLeftZero S]
    (p : (A →ₙ*₀ S) × (ℤ →*ₗ₀ S)) : liftEquiv.symm p = lift p.1 p.2 := rfl

end ConstructionAndUniversalProperty

end UnitalSemigroupLeftZeroIntExt

end Papers.arxiv_2608_08992
