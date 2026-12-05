module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Cégielski and Irène Guessarian,
"Preorder Preservation versus Congruence Preservation", arXiv:2608.22424 (v1),
https://arxiv.org/abs/2608.22424. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.ModelTheory.UniversalAlgebra.Congruence
public import PaperLib.Order.Lattice.PrimeCongruence
public import Mathlib.Basic.Finite.Defs
public import Mathlib.ModelTheory.Basic
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.CompleteSublattice

/-!
# Universal-Algebraic Definitions, Freezifications, Syntactic Relations, and Preimage Hulls

This module formalizes the general universal-algebraic framework of Section 2 of
Patrick Cégielski and Irène Guessarian, *Preorder Preservation versus Congruence Preservation*,
`arXiv:2608.22424v1`, on Mathlib's `FirstOrder.Language` / `FirstOrder.Language.Structure` and
`PaperLib`'s `FirstOrder.Language.Congruence` and `BoundedSublattice`.

## Main declarations

- `Papers.arxiv_2608_22424.RelCompat`, `Papers.arxiv_2608_22424.IsAlgStable`,
  `Papers.arxiv_2608_22424.IsStablePreorder`, `Papers.arxiv_2608_22424.IsStableOrder`:
  compatibility of binary relations with $p$-ary maps and operations of an `L`-structure.
- `Papers.arxiv_2608_22424.IsCongPreserving`,
  `Papers.arxiv_2608_22424.IsStablePreorderPreserving`,
  `Papers.arxiv_2608_22424.IsStableOrderPreserving`, and unary forms
  `Papers.arxiv_2608_22424.IsUnaryCongPreserving`,
  `Papers.arxiv_2608_22424.IsUnaryStablePreorderPreserving`,
  `Papers.arxiv_2608_22424.IsUnaryStableOrderPreserving`.
- `Papers.arxiv_2608_22424.freeze1`, `Papers.arxiv_2608_22424.freezeSet`,
  `Papers.arxiv_2608_22424.algFreezeSet`, `Papers.arxiv_2608_22424.algFreezeClosure`,
  `Papers.arxiv_2608_22424.relCompat_iff_forall_freeze1`:
  1-freezifications, composition closure $\mathrm{Frz}^*(\mathcal{A})$, and Słomiński's arity
  reduction.
- `Papers.arxiv_2608_22424.syntacticPreorder`, `Papers.arxiv_2608_22424.syntacticCong`,
  `Papers.arxiv_2608_22424.IsRelSaturated`, `Papers.arxiv_2608_22424.IsPreorderInitialSeg`,
  `Papers.arxiv_2608_22424.HasFiniteIndex`, `Papers.arxiv_2608_22424.assocCong`,
  `Papers.arxiv_2608_22424.HasFiniteIndexPreorder`, `Papers.arxiv_2608_22424.IsRecognizable`,
  `Papers.arxiv_2608_22424.isRecognizable_tfae`.
- `Papers.arxiv_2608_22424.CompleteBooleanSubalgebra`,
  `Papers.arxiv_2608_22424.preimageLattice`, `Papers.arxiv_2608_22424.preimageBoolAlg`,
  `Papers.arxiv_2608_22424.preimageCompleteLattice`,
  `Papers.arxiv_2608_22424.preimageCompleteBoolAlg`.

## Source correspondence

- Definitions `\label{def:fpreserveR}`, and Remark 2.4
  (`FuturTCSrevArxiv.tex`, lines 336–391): `RelCompat`, `IsAlgStable`, `IsStablePreorder`,
  `IsStableOrder`, `IsCongPreserving`, `IsStablePreorderPreserving`, `IsStableOrderPreserving`,
  `IsUnaryCongPreserving`, `IsUnaryStablePreorderPreserving`, `IsUnaryStableOrderPreserving`.
- Definitions `\label{not:freeze}` / `\label{def:gen}` and Lemma `\label{lem:de n a 1}`
  (`FuturTCSrevArxiv.tex`, lines 408–522): `freeze1`, `freezeSet`, `algFreezeSet`,
  `algFreezeClosure`, `relCompat_iff_forall_freeze1`.
- Definition `\label{syntacticL_congruence}`, Lemma 2.10, Definition `\label{df:satureCong}`,
  Definition `\label{def:rec}`, and Lemma `\label{l:rec and congru}` (`FuturTCSrevArxiv.tex`,
  lines 546–632): `syntacticPreorder`, `syntacticCong`, `isStablePreorder_syntacticPreorder`,
  `IsRelSaturated`, `IsPreorderInitialSeg`, `IsRecognizable`, `isRecognizable_tfae`.
- Definition 2.15 (`\label{eq Latt Bool}`, lines 641–675): `IsClosedPreimage`,
  `CompleteBooleanSubalgebra`, `preimageLattice`, `preimageBoolAlg`, `preimageCompleteLattice`,
  `preimageCompleteBoolAlg`.

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2608_22424

open FirstOrder FirstOrder.Language

/-! ### Section 2.1: Relation compatibility, congruences, and stable preorders -/

section Compatibility

/-- A binary relation `r` on `A` is compatible with a `p`-ary function `f : (Fin p → A) → A` if
coordinatewise `r`-related inputs map to `r`-related outputs. -/
def RelCompat {A : Type w} {p : ℕ} (f : (Fin p → A) → A) (r : A → A → Prop) : Prop :=
  ∀ ⦃x y : Fin p → A⦄, (∀ i, r (x i) (y i)) → r (f x) (f y)

theorem relCompat_def {A : Type w} {p : ℕ} (f : (Fin p → A) → A) (r : A → A → Prop) :
    RelCompat f r = ∀ ⦃x y : Fin p → A⦄, (∀ i, r (x i) (y i)) → r (f x) (f y) := by rfl

@[simp, grind =] theorem relCompat_iff {A : Type w} {p : ℕ} {f : (Fin p → A) → A}
    {r : A → A → Prop} :
    RelCompat f r ↔ ∀ ⦃x y : Fin p → A⦄, (∀ i, r (x i) (y i)) → r (f x) (f y) := by rfl

/-- A binary relation `r` on an `L`-structure `A` is `L`-stable if it is compatible with every
function symbol of `L`. -/
def IsAlgStable (L : Language.{u, v}) {A : Type w} [L.Structure A] (r : A → A → Prop) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n), RelCompat (Structure.funMap f (M := A)) r

theorem isAlgStable_def (L : Language.{u, v}) {A : Type w} [L.Structure A] (r : A → A → Prop) :
    IsAlgStable L r =
      ∀ {n : ℕ} (f : L.Functions n), RelCompat (Structure.funMap f (M := A)) r := by rfl

@[simp, grind =] theorem isAlgStable_iff {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {r : A → A → Prop} :
    IsAlgStable L r ↔
      ∀ {n : ℕ} (f : L.Functions n) ⦃x y : Fin n → A⦄,
        (∀ i, r (x i) (y i)) → r (Structure.funMap f x) (Structure.funMap f y) := by
  simp [IsAlgStable, RelCompat]

/-- Build a bundled `L.Congruence A` from an equivalence relation that is `L`-stable. -/
def congruenceOfEquivStable {L : Language.{u, v}} {A : Type w} [L.Structure A] {r : A → A → Prop}
    (heq : Equivalence r) (hst : IsAlgStable L r) : L.Congruence A where
  r := r
  iseqv := heq
  fun_equiv' f _ _ h := relCompat_iff.mp (hst f) h

@[simp] theorem congruenceOfEquivStable_rel {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {r : A → A → Prop} (heq : Equivalence r) (hst : IsAlgStable L r) {x y : A} :
    congruenceOfEquivStable heq hst x y ↔ r x y := by rfl

/-- Every bundled `L.Congruence A` has an `L`-stable underlying relation. -/
theorem isAlgStable_congruence {L : Language.{u, v}} {A : Type w} [L.Structure A]
    (c : L.Congruence A) : IsAlgStable L (fun x y ↦ c x y) :=
  isAlgStable_iff.mpr fun f _ _ h ↦ c.fun_equiv f h

/-- A binary relation `r` on an `L`-structure `A` is an `L`-stable preorder if it is reflexive,
transitive, and `L`-stable. -/
def IsStablePreorder (L : Language.{u, v}) {A : Type w} [L.Structure A] (r : A → A → Prop) : Prop :=
  (∀ x, r x x) ∧ (∀ ⦃x y z⦄, r x y → r y z → r x z) ∧ IsAlgStable L r

theorem isStablePreorder_def (L : Language.{u, v}) {A : Type w} [L.Structure A] (r : A → A → Prop) :
    IsStablePreorder L r =
      ((∀ x, r x x) ∧ (∀ ⦃x y z⦄, r x y → r y z → r x z) ∧ IsAlgStable L r) := by rfl

@[simp, grind =] theorem isStablePreorder_iff {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {r : A → A → Prop} :
    IsStablePreorder L r ↔
      (∀ x, r x x) ∧ (∀ ⦃x y z⦄, r x y → r y z → r x z) ∧ IsAlgStable L r := by rfl

/-- Every bundled `L`-congruence is an `L`-stable preorder. -/
theorem isStablePreorder_congruence {L : Language.{u, v}} {A : Type w} [L.Structure A]
    (c : L.Congruence A) : IsStablePreorder L (fun x y ↦ c x y) :=
  ⟨c.refl, fun {_ _ _} h₁ h₂ ↦ c.trans h₁ h₂, isAlgStable_congruence c⟩

/-- A binary relation `r` on an `L`-structure `A` is an `L`-stable partial order if it is an
`L`-stable preorder and antisymmetric. -/
def IsStableOrder (L : Language.{u, v}) {A : Type w} [L.Structure A] (r : A → A → Prop) : Prop :=
  IsStablePreorder L r ∧ ∀ ⦃x y⦄, r x y → r y x → x = y

theorem isStableOrder_def (L : Language.{u, v}) {A : Type w} [L.Structure A] (r : A → A → Prop) :
    IsStableOrder L r = (IsStablePreorder L r ∧ ∀ ⦃x y⦄, r x y → r y x → x = y) := by rfl

@[simp, grind =] theorem isStableOrder_iff {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {r : A → A → Prop} :
    IsStableOrder L r ↔ IsStablePreorder L r ∧ ∀ ⦃x y⦄, r x y → r y x → x = y := by rfl

/-- A `p`-ary map `f : (Fin p → A) → A` is `L`-congruence preserving if every `c : L.Congruence A`
is compatible with `f`. -/
def IsCongPreserving (L : Language.{u, v}) {A : Type w} [L.Structure A] {p : ℕ}
    (f : (Fin p → A) → A) : Prop :=
  ∀ c : L.Congruence A, RelCompat f (fun x y ↦ c x y)

@[simp, grind =] theorem isCongPreserving_iff {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {p : ℕ} {f : (Fin p → A) → A} :
    IsCongPreserving L f ↔ ∀ c : L.Congruence A, RelCompat f (fun x y ↦ c x y) := by rfl

/-- A `p`-ary map `f : (Fin p → A) → A` is `L`-stable preorder preserving if every `L`-stable
preorder on `A` is compatible with `f`. -/
def IsStablePreorderPreserving (L : Language.{u, v}) {A : Type w} [L.Structure A] {p : ℕ}
    (f : (Fin p → A) → A) : Prop :=
  ∀ ⦃r : A → A → Prop⦄, IsStablePreorder L r → RelCompat f r

@[simp, grind =] theorem isStablePreorderPreserving_iff {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {p : ℕ} {f : (Fin p → A) → A} :
    IsStablePreorderPreserving L f ↔
      ∀ ⦃r : A → A → Prop⦄, IsStablePreorder L r → RelCompat f r := by rfl

/-- A `p`-ary map `f : (Fin p → A) → A` is `L`-stable order preserving if every `L`-stable partial
order on `A` is compatible with `f`. -/
def IsStableOrderPreserving (L : Language.{u, v}) {A : Type w} [L.Structure A] {p : ℕ}
    (f : (Fin p → A) → A) : Prop :=
  ∀ ⦃r : A → A → Prop⦄, IsStableOrder L r → RelCompat f r

@[simp, grind =] theorem isStableOrderPreserving_iff {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {p : ℕ} {f : (Fin p → A) → A} :
    IsStableOrderPreserving L f ↔ ∀ ⦃r : A → A → Prop⦄, IsStableOrder L r → RelCompat f r := by rfl

/-- Unary `L`-congruence preservation for `f : A → A`. -/
def IsUnaryCongPreserving (L : Language.{u, v}) {A : Type w} [L.Structure A] (f : A → A) : Prop :=
  ∀ (c : L.Congruence A) ⦃x y : A⦄, c x y → c (f x) (f y)

theorem isUnaryCongPreserving_def (L : Language.{u, v}) {A : Type w} [L.Structure A] (f : A → A) :
    IsUnaryCongPreserving L f = ∀ (c : L.Congruence A) ⦃x y : A⦄, c x y → c (f x) (f y) := by rfl

@[simp, grind =] theorem isUnaryCongPreserving_iff {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {f : A → A} :
    IsUnaryCongPreserving L f ↔ ∀ (c : L.Congruence A) ⦃x y : A⦄, c x y → c (f x) (f y) := by rfl

/-- Unary `L`-stable preorder preservation for `f : A → A`. -/
def IsUnaryStablePreorderPreserving (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (f : A → A) : Prop :=
  ∀ ⦃r : A → A → Prop⦄, IsStablePreorder L r → ∀ ⦃x y : A⦄, r x y → r (f x) (f y)

theorem isUnaryStablePreorderPreserving_def (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (f : A → A) :
    IsUnaryStablePreorderPreserving L f =
      ∀ ⦃r : A → A → Prop⦄, IsStablePreorder L r → ∀ ⦃x y : A⦄, r x y → r (f x) (f y) := by rfl

@[simp, grind =] theorem isUnaryStablePreorderPreserving_iff {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {f : A → A} :
    IsUnaryStablePreorderPreserving L f ↔
      ∀ ⦃r : A → A → Prop⦄, IsStablePreorder L r → ∀ ⦃x y : A⦄, r x y → r (f x) (f y) := by rfl

/-- Unary `L`-stable partial order preservation for `f : A → A`. -/
def IsUnaryStableOrderPreserving (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (f : A → A) : Prop :=
  ∀ ⦃r : A → A → Prop⦄, IsStableOrder L r → ∀ ⦃x y : A⦄, r x y → r (f x) (f y)

theorem isUnaryStableOrderPreserving_def (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (f : A → A) :
    IsUnaryStableOrderPreserving L f =
      ∀ ⦃r : A → A → Prop⦄, IsStableOrder L r → ∀ ⦃x y : A⦄, r x y → r (f x) (f y) := by rfl

@[simp, grind =] theorem isUnaryStableOrderPreserving_iff {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {f : A → A} :
    IsUnaryStableOrderPreserving L f ↔
      ∀ ⦃r : A → A → Prop⦄, IsStableOrder L r → ∀ ⦃x y : A⦄, r x y → r (f x) (f y) := by rfl

/-- Every unary map preserving `L`-stable preorders also preserves `L`-congruences. -/
theorem IsUnaryStablePreorderPreserving.isUnaryCongPreserving {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {f : A → A} (hf : IsUnaryStablePreorderPreserving L f) :
    IsUnaryCongPreserving L f :=
  fun c _ _ hxy ↦ hf (isStablePreorder_congruence c) hxy

/-- Every unary map preserving `L`-stable preorders also preserves `L`-stable partial orders. -/
theorem IsUnaryStablePreorderPreserving.isUnaryStableOrderPreserving {L : Language.{u, v}}
    {A : Type w} [L.Structure A] {f : A → A} (hf : IsUnaryStablePreorderPreserving L f) :
    IsUnaryStableOrderPreserving L f :=
  fun _ hr _ _ hxy ↦ hf hr.1 hxy

end Compatibility

/-! ### Section 2.2: 1-freezifications and Słomiński's arity reduction -/

section Freezification

/-- The `i`-th 1-freezification of `f : (Fin n → A) → A` with frozen parameter tuple
`c : Fin n → A`, substituting `x` at coordinate `i`. -/
def freeze1 {A : Type w} {n : ℕ} (f : (Fin n → A) → A) (i : Fin n) (c : Fin n → A) (x : A) : A :=
  f (Function.update c i x)

theorem freeze1_def {A : Type w} {n : ℕ} (f : (Fin n → A) → A) (i : Fin n) (c : Fin n → A) :
    freeze1 f i c = fun x ↦ f (Function.update c i x) := by rfl

@[simp, grind =] theorem freeze1_apply {A : Type w} {n : ℕ} (f : (Fin n → A) → A) (i : Fin n)
    (c : Fin n → A) (x : A) : freeze1 f i c x = f (Function.update c i x) := by rfl

/-- Set $\mathrm{Frz}(f)$ of all 1-freezifications of an `n`-ary operation `f : (Fin n → A) → A`. -/
def freezeSet {A : Type w} {n : ℕ} (f : (Fin n → A) → A) : Set (A → A) :=
  { g | ∃ (i : Fin n) (c : Fin n → A), g = freeze1 f i c }

@[simp, grind =] theorem mem_freezeSet_iff {A : Type w} {n : ℕ} {f : (Fin n → A) → A}
    {g : A → A} : g ∈ freezeSet f ↔ ∃ (i : Fin n) (c : Fin n → A), g = freeze1 f i c := by rfl

/-- Set $\mathrm{Frz}(\mathcal{A})$ of 1-freezifications of all function symbols of an
`L`-structure `A`. -/
def algFreezeSet (L : Language.{u, v}) (A : Type w) [L.Structure A] : Set (A → A) :=
  { g | ∃ (n : ℕ) (f : L.Functions n), g ∈ freezeSet (Structure.funMap f (M := A)) }

@[simp, grind =] theorem mem_algFreezeSet_iff {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {g : A → A} :
    g ∈ algFreezeSet L A ↔
      ∃ (n : ℕ) (f : L.Functions n) (i : Fin n) (c : Fin n → A),
        g = freeze1 (Structure.funMap f (M := A)) i c := by simp [algFreezeSet]

/-- Composition closure `FreezeClosure G` ($\mathrm{Frz}^*$) of a set `G` of unary maps `A → A`,
containing `id` and closed under function composition. -/
inductive FreezeClosure {A : Type w} (G : Set (A → A)) : (A → A) → Prop
  /-- The identity function belongs to `FreezeClosure G`. -/
  | id : FreezeClosure G id
  /-- Every generator `g ∈ G` belongs to `FreezeClosure G`. -/
  | of_mem {g : A → A} : g ∈ G → FreezeClosure G g
  /-- `FreezeClosure G` is closed under function composition. -/
  | comp {g₁ g₂ : A → A} : FreezeClosure G g₁ → FreezeClosure G g₂ → FreezeClosure G (g₁ ∘ g₂)

/-- Set $\mathrm{Frz}^*(\mathcal{A})$ of compositions of 1-freezifications of operations of `A`
(including `id`). -/
def algFreezeClosure (L : Language.{u, v}) (A : Type w) [L.Structure A] : Set (A → A) :=
  { γ | FreezeClosure (algFreezeSet L A) γ }

theorem algFreezeClosure_def (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    algFreezeClosure L A = { γ | FreezeClosure (algFreezeSet L A) γ } := by rfl

@[grind =] theorem mem_algFreezeClosure_iff {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {γ : A → A} : γ ∈ algFreezeClosure L A ↔ FreezeClosure (algFreezeSet L A) γ := by rfl

@[simp] theorem id_mem_algFreezeClosure {L : Language.{u, v}} {A : Type w} [L.Structure A] :
    (id : A → A) ∈ algFreezeClosure L A := FreezeClosure.id

theorem subset_algFreezeClosure {L : Language.{u, v}} {A : Type w} [L.Structure A] :
    algFreezeSet L A ⊆ algFreezeClosure L A := fun _ hg ↦ FreezeClosure.of_mem hg

theorem freeze1_funMap_mem_algFreezeClosure {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n : ℕ} (f : L.Functions n) (i : Fin n) (c : Fin n → A) :
    freeze1 (Structure.funMap f (M := A)) i c ∈ algFreezeClosure L A :=
  FreezeClosure.of_mem ⟨n, f, i, c, rfl⟩

theorem comp_mem_algFreezeClosure {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {γ₁ γ₂ : A → A} (h₁ : γ₁ ∈ algFreezeClosure L A) (h₂ : γ₂ ∈ algFreezeClosure L A) :
    (γ₁ ∘ γ₂) ∈ algFreezeClosure L A := FreezeClosure.comp h₁ h₂

/-- Słomiński's arity-reduction criterion: a reflexive, transitive relation `r` on `A` is
compatible with `f : (Fin n → A) → A` if and only if every 1-freezification `freeze1 f i c`
preserves `r`. -/
theorem relCompat_iff_forall_freeze1 {A : Type w} {n : ℕ} {f : (Fin n → A) → A}
    {r : A → A → Prop} (hrefl : ∀ x, r x x) (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z) :
    RelCompat f r ↔ ∀ (i : Fin n) (c : Fin n → A) ⦃u v : A⦄,
      r u v → r (freeze1 f i c u) (freeze1 f i c v) := by
  classical
  constructor
  · intro hf i c u v huv
    refine hf fun j ↦ ?_
    by_cases hji : j = i
    · subst hji; simpa using huv
    · simp [hji, hrefl]
  · intro hfr a b hab
    let tup : ℕ → Fin n → A := fun k j ↦ if j.1 < k then b j else a j
    have htup0 : tup 0 = a := by ext j; simp [tup]
    have htupn : tup n = b := by ext j; simp [tup, j.2]
    suffices hstep : ∀ k : ℕ, k ≤ n → r (f (tup 0)) (f (tup k)) by
      simpa [htup0, htupn] using hstep n le_rfl
    intro k hk
    induction k with
    | zero => exact hrefl _
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      let idx : Fin n := ⟨k, hk_lt⟩
      have hprev : r (f (tup 0)) (f (tup k)) := ih (Nat.le_of_lt hk_lt)
      have hupd_a : Function.update (tup k) idx (a idx) = tup k := by
        ext j; by_cases hj : j = idx
        · subst hj; simp [tup, idx]
        · simp [hj]
      have hupd_b : Function.update (tup k) idx (b idx) = tup (k + 1) := by
        ext j; by_cases hj : j = idx
        · subst hj; simp [tup, idx]
        · have hj_ne : j.1 ≠ k := fun hval ↦ hj (Fin.ext hval)
          simp only [Function.update_of_ne hj, tup]
          by_cases hjk : j.1 < k
          · have hjk1 : j.1 < k + 1 := by omega
            simp [hjk, hjk1]
          · have hjk1 : ¬ j.1 < k + 1 := by omega
            simp [hjk, hjk1]
      have hone : r (f (tup k)) (f (tup (k + 1))) := by
        simpa only [freeze1_apply, hupd_a, hupd_b] using hfr idx (tup k) (hab idx)
      exact htrans hprev hone

/-- An `L`-stable preorder is preserved by every map in `algFreezeClosure L A`. -/
theorem IsStablePreorder.map_mem_algFreezeClosure {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {r : A → A → Prop} (hr : IsStablePreorder L r) {γ : A → A}
    (hγ : γ ∈ algFreezeClosure L A) {x y : A} (hxy : r x y) : r (γ x) (γ y) := by
  induction hγ generalizing x y with
  | id => exact hxy
  | of_mem hg =>
    rcases mem_algFreezeSet_iff.mp hg with ⟨n, f, i, c, rfl⟩
    exact (relCompat_iff_forall_freeze1 hr.1 hr.2.1).mp (hr.2.2 f) i c hxy
  | comp _ _ ih₁ ih₂ => exact ih₁ (ih₂ hxy)

/-- An `L`-congruence is preserved by every map in `algFreezeClosure L A`. -/
theorem congruence_map_mem_algFreezeClosure {L : Language.{u, v}} {A : Type w} [L.Structure A]
    (c : L.Congruence A) {γ : A → A} (hγ : γ ∈ algFreezeClosure L A) {x y : A} (hxy : c x y) :
    c (γ x) (γ y) :=
  (isStablePreorder_congruence c).map_mem_algFreezeClosure hγ hxy

end Freezification

/-! ### Section 2.3–2.4: Syntactic preorder, syntactic congruence, and recognizability -/

section SyntacticAndRec

/-- Syntactic preorder $x \le_S y$ associated with `S : Set A`:
`∀ γ ∈ algFreezeClosure L A, γ x ∈ S → γ y ∈ S`. -/
def syntacticPreorder (L : Language.{u, v}) {A : Type w} [L.Structure A] (S : Set A)
    (x y : A) : Prop :=
  ∀ γ ∈ algFreezeClosure L A, γ x ∈ S → γ y ∈ S

theorem syntacticPreorder_def (L : Language.{u, v}) {A : Type w} [L.Structure A] (S : Set A)
    (x y : A) :
    syntacticPreorder L S x y = (∀ γ ∈ algFreezeClosure L A, γ x ∈ S → γ y ∈ S) := by rfl

@[simp, grind =] theorem syntacticPreorder_iff {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {S : Set A} {x y : A} :
    syntacticPreorder L S x y ↔ ∀ γ ∈ algFreezeClosure L A, γ x ∈ S → γ y ∈ S := by rfl

/-- The syntactic preorder `syntacticPreorder L S` is an `L`-stable preorder. -/
theorem isStablePreorder_syntacticPreorder (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : IsStablePreorder L (syntacticPreorder L S) := by
  have hrefl : ∀ x : A, syntacticPreorder L S x x := fun _ _ _ h ↦ h
  have htrans : ∀ ⦃x y z : A⦄,
      syntacticPreorder L S x y → syntacticPreorder L S y z → syntacticPreorder L S x z :=
    fun {_ _ _} h₁ h₂ γ hγ hx ↦ h₂ γ hγ (h₁ γ hγ hx)
  refine ⟨hrefl, htrans, fun f ↦ (relCompat_iff_forall_freeze1 hrefl htrans).mpr ?_⟩
  intro i c u v huv γ hγ hgu
  exact huv (γ ∘ freeze1 (Structure.funMap f (M := A)) i c)
    (comp_mem_algFreezeClosure hγ (freeze1_funMap_mem_algFreezeClosure f i c)) hgu

/-- Bundled syntactic congruence `syntacticCong L S`
(`x ~_S y ↔ ∀ γ ∈ algFreezeClosure L A, (γ x ∈ S ↔ γ y ∈ S)`). -/
def syntacticCong (L : Language.{u, v}) {A : Type w} [L.Structure A] (S : Set A) :
    L.Congruence A :=
  congruenceOfEquivStable
    (r := fun x y ↦ ∀ γ ∈ algFreezeClosure L A, γ x ∈ S ↔ γ y ∈ S)
    ⟨fun _ _ _ ↦ Iff.rfl, fun h γ hγ ↦ (h γ hγ).symm,
      fun h₁ h₂ γ hγ ↦ (h₁ γ hγ).trans (h₂ γ hγ)⟩
    (fun f ↦ (relCompat_iff_forall_freeze1 (fun _ _ _ ↦ Iff.rfl)
      (fun {_ _ _} h₁ h₂ γ hγ ↦ (h₁ γ hγ).trans (h₂ γ hγ))).mpr fun i c _ _ huv γ hγ ↦
        huv (γ ∘ freeze1 (Structure.funMap f (M := A)) i c)
          (comp_mem_algFreezeClosure hγ (freeze1_funMap_mem_algFreezeClosure f i c)))

@[simp, grind =] theorem syntacticCong_rel {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {S : Set A} {x y : A} :
    syntacticCong L S x y ↔ ∀ γ ∈ algFreezeClosure L A, γ x ∈ S ↔ γ y ∈ S := by rfl

theorem syntacticCong_iff_syntacticPreorder {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {S : Set A} {x y : A} :
    syntacticCong L S x y ↔ syntacticPreorder L S x y ∧ syntacticPreorder L S y x :=
  ⟨fun h ↦ ⟨fun γ hγ hx ↦ (h γ hγ).mp hx, fun γ hγ hy ↦ (h γ hγ).mpr hy⟩,
    fun ⟨h₁, h₂⟩ γ hγ ↦ ⟨h₁ γ hγ, h₂ γ hγ⟩⟩

/-- Saturation of `S : Set A` with respect to a binary relation `r`:
`∀ x y, x ∈ S → r x y → y ∈ S`. -/
def IsRelSaturated {A : Type w} (r : A → A → Prop) (S : Set A) : Prop :=
  ∀ ⦃x y : A⦄, x ∈ S → r x y → y ∈ S

@[simp, grind =] theorem isRelSaturated_iff {A : Type w} {r : A → A → Prop} {S : Set A} :
    IsRelSaturated r S ↔ ∀ ⦃x y : A⦄, x ∈ S → r x y → y ∈ S := by rfl

/-- Initial segment property of `S : Set A` for a preorder `r`:
whenever `b ∈ S` and `x ≼ b`, we have `x ∈ S`. -/
def IsPreorderInitialSeg {A : Type w} (r : A → A → Prop) (S : Set A) : Prop :=
  ∀ ⦃x b : A⦄, b ∈ S → r x b → x ∈ S

@[simp, grind =] theorem isPreorderInitialSeg_iff {A : Type w} {r : A → A → Prop} {S : Set A} :
    IsPreorderInitialSeg r S ↔ ∀ ⦃x b : A⦄, b ∈ S → r x b → x ∈ S := by rfl

/-- Every set `S` is saturated with respect to its syntactic congruence `syntacticCong L S`. -/
theorem isRelSaturated_syntacticCong (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : IsRelSaturated (fun x y ↦ syntacticCong L S x y) S :=
  fun _ _ hx hxy ↦ (hxy id id_mem_algFreezeClosure).mp hx

/-- If `S` is saturated for a congruence `c`, then `c ≤ syntacticCong L S`. -/
theorem le_syntacticCong_of_isRelSaturated {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {c : L.Congruence A} {S : Set A} (hsat : IsRelSaturated (fun x y ↦ c x y) S) :
    c ≤ syntacticCong L S := by
  intro x y hxy; rw [syntacticCong_rel]; intro γ hγ
  have hγxy : c (γ x) (γ y) := congruence_map_mem_algFreezeClosure c hγ hxy
  exact ⟨fun hx ↦ hsat hx hγxy, fun hy ↦ hsat hy (c.symm hγxy)⟩

/-- A congruence `c : L.Congruence A` has finite index if `c.Quotient` is finite. -/
def HasFiniteIndex (L : Language.{u, v}) {A : Type w} [L.Structure A] (c : L.Congruence A) : Prop :=
  Finite c.Quotient

@[simp, grind =] theorem hasFiniteIndex_iff {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {c : L.Congruence A} : HasFiniteIndex L c ↔ Finite c.Quotient := by rfl

/-- Greatest congruence `assocCong L hr` (`x ~ y ↔ r x y ∧ r y x`) included in an `L`-stable
preorder `r`. -/
def assocCong (L : Language.{u, v}) {A : Type w} [L.Structure A] {r : A → A → Prop}
    (hr : IsStablePreorder L r) : L.Congruence A :=
  congruenceOfEquivStable (r := fun x y ↦ r x y ∧ r y x)
    ⟨fun x ↦ ⟨hr.1 x, hr.1 x⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩,
      fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ ↦ ⟨hr.2.1 h₁ h₃, hr.2.1 h₄ h₂⟩⟩
    (isAlgStable_iff.mpr fun f _ _ h ↦
      ⟨relCompat_iff.mp (hr.2.2 f) fun i ↦ (h i).1, relCompat_iff.mp (hr.2.2 f) fun i ↦ (h i).2⟩)

@[simp, grind =] theorem assocCong_rel {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {r : A → A → Prop} (hr : IsStablePreorder L r) {x y : A} :
    assocCong L hr x y ↔ r x y ∧ r y x := by rfl

@[simp] theorem assocCong_syntacticPreorder (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : assocCong L (isStablePreorder_syntacticPreorder L S) = syntacticCong L S := by
  ext x y; exact (syntacticCong_iff_syntacticPreorder (L := L)).symm

/-- An `L`-stable preorder `r` has finite index if its associated congruence `assocCong L hr` has
finite index. -/
def HasFiniteIndexPreorder (L : Language.{u, v}) {A : Type w} [L.Structure A] {r : A → A → Prop}
    (hr : IsStablePreorder L r) : Prop :=
  HasFiniteIndex L (assocCong L hr)

@[simp, grind =] theorem hasFiniteIndexPreorder_iff {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {r : A → A → Prop} {hr : IsStablePreorder L r} :
    HasFiniteIndexPreorder L hr ↔ Finite (assocCong L hr).Quotient := by rfl

/-- A subset `S : Set A` is `L`-recognizable if there exist a finite `L`-structure `M`, a
surjective `L`-homomorphism `φ : A →[L] M`, and `T : Set M` such that `S = φ ⁻¹' T`. -/
def IsRecognizable (L : Language.{u, v}) {A : Type w} [L.Structure A] (S : Set A) : Prop :=
  ∃ (M : Type w) (_ : L.Structure M) (_ : Finite M) (φ : A →[L] M),
    Function.Surjective φ ∧ ∃ T : Set M, S = φ ⁻¹' T

theorem isRecognizable_def (L : Language.{u, v}) {A : Type w} [L.Structure A] (S : Set A) :
    IsRecognizable L S =
      ∃ (M : Type w) (_ : L.Structure M) (_ : Finite M) (φ : A →[L] M),
        Function.Surjective φ ∧ ∃ T : Set M, S = φ ⁻¹' T := by rfl

@[simp, grind =]
theorem isRecognizable_iff {L : Language.{u, v}} {A : Type w} [L.Structure A] {S : Set A} :
    IsRecognizable L S ↔
      ∃ (M : Type w) (_ : L.Structure M) (_ : Finite M) (φ : A →[L] M),
        Function.Surjective φ ∧ ∃ T : Set M, S = φ ⁻¹' T := by rfl

/-- Any `L`-homomorphism `φ : A →[L] M` into a finite `L`-structure `M : Type*` (in any universe
and not necessarily surjective) with `S = φ ⁻¹' T` witnesses `IsRecognizable L S`. -/
theorem isRecognizable_of_hom {L : Language.{u, v}} {A : Type w} [L.Structure A] {M : Type*}
    [L.Structure M] [Finite M] (φ : A →[L] M) {S : Set A} {T : Set M} (hS : S = φ ⁻¹' T) :
    IsRecognizable L S := by
  let c : L.Congruence A := Congruence.ker φ
  have hfinQ : Finite c.Quotient :=
    Finite.of_injective (Congruence.kerLift φ) (Congruence.kerLift_injective φ)
  refine ⟨c.Quotient, inferInstance, hfinQ, c.quotMk, Congruence.quotMk_surjective c,
    (Congruence.kerLift φ) ⁻¹' T, ?_⟩
  ext x
  simp [hS, c]

/-- Monotonicity of finite index: if `c ≤ d` and `c` has finite index, then `d` has finite index. -/
theorem HasFiniteIndex.mono {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {c d : L.Congruence A} (hcd : c ≤ d) (hc : HasFiniteIndex L c) : HasFiniteIndex L d := by
  rw [hasFiniteIndex_iff] at hc ⊢
  let π : c.Quotient →[L] d.Quotient := c.lift d.quotMk fun _ _ hxy ↦ by
    simpa [Congruence.ker_rel] using hcd hxy
  have hsurj : Function.Surjective π := fun q ↦ by
    obtain ⟨x, rfl⟩ := Congruence.quotMk_surjective d q
    exact ⟨c.quotMk x, Congruence.lift_quotMk c d.quotMk _ x⟩
  exact Finite.of_surjective π hsurj

/-- Equivalence between `L`-recognizability and saturation under some finite-index congruence. -/
theorem isRecognizable_iff_exists_finiteIndex_saturated {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {S : Set A} :
    IsRecognizable L S ↔
      ∃ c : L.Congruence A, HasFiniteIndex L c ∧ IsRelSaturated (fun x y ↦ c x y) S := by
  constructor
  · rintro ⟨M, _, _, φ, _, T, hS⟩
    let c : L.Congruence A := Congruence.ker φ
    have hfinQ : Finite c.Quotient :=
      Finite.of_injective (Congruence.kerLift φ) (Congruence.kerLift_injective φ)
    refine ⟨c, hfinQ, fun x y hx hxy ↦ ?_⟩
    have hφ : φ x = φ y := by simpa [c, Congruence.ker_rel] using hxy
    simpa [hS, Set.mem_preimage, ← hφ] using hx
  · rintro ⟨c, hfin, hsat⟩
    have hfinS : HasFiniteIndex L (syntacticCong L S) :=
      hfin.mono (le_syntacticCong_of_isRelSaturated hsat)
    let cs := syntacticCong L S
    refine ⟨cs.Quotient, inferInstance, hfinS, cs.quotMk, Congruence.quotMk_surjective cs,
      cs.quotMk '' S, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    have hrel : cs y x := by simpa [Congruence.quotMk_eq_iff] using hyx
    exact isRelSaturated_syntacticCong L S hy hrel

/-- Equivalence between `L`-recognizability and finite index of the syntactic congruence. -/
theorem isRecognizable_iff_hasFiniteIndex_syntacticCong {L : Language.{u, v}} {A : Type w}
    [L.Structure A] {S : Set A} :
    IsRecognizable L S ↔ HasFiniteIndex L (syntacticCong L S) := by
  rw [isRecognizable_iff_exists_finiteIndex_saturated]
  exact ⟨fun ⟨c, hfin, hsat⟩ ↦ hfin.mono (le_syntacticCong_of_isRelSaturated hsat),
    fun hfin ↦ ⟨syntacticCong L S, hfin, isRelSaturated_syntacticCong L S⟩⟩

/-- Three-way characterization of `L`-recognizability: for any `S : Set A`, TFAE:
1) `S` is `L`-recognizable;
2) `S` is saturated with respect to some finite-index congruence of `A`;
3) the syntactic congruence `syntacticCong L S` has finite index. -/
theorem isRecognizable_tfae (L : Language.{u, v}) {A : Type w} [L.Structure A] (S : Set A) :
    List.TFAE
      [IsRecognizable L S,
       ∃ c : L.Congruence A, HasFiniteIndex L c ∧ IsRelSaturated (fun x y ↦ c x y) S,
       HasFiniteIndex L (syntacticCong L S)] := by
  tfae_have 1 ↔ 2 := isRecognizable_iff_exists_finiteIndex_saturated
  tfae_have 1 ↔ 3 := isRecognizable_iff_hasFiniteIndex_syntacticCong
  tfae_finish

end SyntacticAndRec

/-! ### Section 2.5: Lattices and Boolean algebras of subsets closed under preimages -/

section SubsetHulls

/-- A complete Boolean subalgebra of a complete Boolean algebra `α`: a `CompleteSublattice` closed
under complementation. -/
structure CompleteBooleanSubalgebra (α : Type*) [CompleteBooleanAlgebra α]
    extends CompleteSublattice α where
  /-- Closure of the carrier under complementation. -/
  compl_mem' : ∀ ⦃a : α⦄, a ∈ carrier → aᶜ ∈ carrier

namespace CompleteBooleanSubalgebra

variable {α : Type*} [CompleteBooleanAlgebra α]

/-- `SetLike` coercion of a `CompleteBooleanSubalgebra` to its carrier set. -/
instance instSetLike : SetLike (CompleteBooleanSubalgebra α) α where
  coe B := B.carrier
  coe_injective B₁ B₂ h := by cases B₁; cases B₂; congr; exact SetLike.coe_injective h

@[ext] theorem ext {B₁ B₂ : CompleteBooleanSubalgebra α} (h : ∀ a, a ∈ B₁ ↔ a ∈ B₂) : B₁ = B₂ :=
  SetLike.ext h

@[simp] theorem mem_toCompleteSublattice (B : CompleteBooleanSubalgebra α) (a : α) :
    a ∈ B.toCompleteSublattice ↔ a ∈ B := by rfl

@[simp] theorem bot_mem (B : CompleteBooleanSubalgebra α) : (⊥ : α) ∈ B :=
  B.toCompleteSublattice.bot_mem

@[simp] theorem top_mem (B : CompleteBooleanSubalgebra α) : (⊤ : α) ∈ B :=
  B.toCompleteSublattice.top_mem

theorem compl_mem {B : CompleteBooleanSubalgebra α} {a : α} (ha : a ∈ B) : aᶜ ∈ B := B.compl_mem' ha

theorem sup_mem {B : CompleteBooleanSubalgebra α} {a b : α} (ha : a ∈ B) (hb : b ∈ B) :
    a ⊔ b ∈ B := B.toCompleteSublattice.toSublattice.sup_mem ha hb

theorem inf_mem {B : CompleteBooleanSubalgebra α} {a b : α} (ha : a ∈ B) (hb : b ∈ B) :
    a ⊓ b ∈ B := B.toCompleteSublattice.toSublattice.inf_mem ha hb

theorem sSup_mem {B : CompleteBooleanSubalgebra α} {s : Set α} (hs : s ⊆ B) : sSup s ∈ B :=
  B.toCompleteSublattice.sSupClosed hs

theorem sInf_mem {B : CompleteBooleanSubalgebra α} {s : Set α} (hs : s ⊆ B) : sInf s ∈ B :=
  B.toCompleteSublattice.sInfClosed hs

end CompleteBooleanSubalgebra

/-- Preimage-closure predicate: a collection `F` of subsets of `E` is closed under preimage by
`f : E → E` if `X ∈ F → f ⁻¹' X ∈ F`. -/
def IsClosedPreimage {E : Type*} (f : E → E) (F : Set (Set E)) : Prop :=
  ∀ ⦃X : Set E⦄, X ∈ F → f ⁻¹' X ∈ F

@[simp, grind =]
theorem isClosedPreimage_iff {E : Type*} {f : E → E} {F : Set (Set E)} :
    IsClosedPreimage f F ↔ ∀ ⦃X : Set E⦄, X ∈ F → f ⁻¹' X ∈ F := by rfl

/-- Smallest bounded sublattice $\mathfrak{L}_{\mathcal{A}}(S)$ of `Set A` containing `S` and
closed under preimages by all `γ ∈ algFreezeClosure L A`. -/
def preimageLattice (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : BoundedSublattice (Set A) where
  carrier := { X : Set A | ∀ M : BoundedSublattice (Set A),
    S ∈ M → (∀ γ ∈ algFreezeClosure L A, IsClosedPreimage γ (M : Set (Set A))) → X ∈ M }
  supClosed' _ hX _ hY M hS hcl := M.sup_mem (hX M hS hcl) (hY M hS hcl)
  infClosed' _ hX _ hY M hS hcl := M.inf_mem (hX M hS hcl) (hY M hS hcl)
  bot_mem' M _ _ := M.bot_mem
  top_mem' M _ _ := M.top_mem

/-- Smallest Boolean subalgebra $\mathfrak{B}_{\mathcal{A}}(S)$ of `Set A` containing `S` and
closed under preimages by all `γ ∈ algFreezeClosure L A`. -/
def preimageBoolAlg (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : BooleanSubalgebra (Set A) :=
  sInf { B : BooleanSubalgebra (Set A) |
    S ∈ B ∧ ∀ γ ∈ algFreezeClosure L A, IsClosedPreimage γ (B : Set (Set A)) }

/-- Smallest complete sublattice $\mathfrak{L}_{\mathcal{A}}^\infty(S)$ of `Set A` containing `S`
and closed under preimages by all `γ ∈ algFreezeClosure L A`. -/
def preimageCompleteLattice (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : CompleteSublattice (Set A) :=
  CompleteSublattice.mk'
    { X : Set A | ∀ C : CompleteSublattice (Set A),
      S ∈ C → (∀ γ ∈ algFreezeClosure L A, IsClosedPreimage γ (C : Set (Set A))) → X ∈ C }
    (fun _ hs C hS hcl ↦ C.sSupClosed fun _ hX ↦ hs hX C hS hcl)
    (fun _ hs C hS hcl ↦ C.sInfClosed fun _ hX ↦ hs hX C hS hcl)

/-- Smallest complete Boolean subalgebra $\mathfrak{B}_{\mathcal{A}}^\infty(S)$ of `Set A`
containing `S` and closed under preimages by all `γ ∈ algFreezeClosure L A`. -/
def preimageCompleteBoolAlg (L : Language.{u, v}) {A : Type w} [L.Structure A]
    (S : Set A) : CompleteBooleanSubalgebra (Set A) where
  toCompleteSublattice := CompleteSublattice.mk'
    { X : Set A | ∀ B : CompleteBooleanSubalgebra (Set A),
      S ∈ B → (∀ γ ∈ algFreezeClosure L A, IsClosedPreimage γ (B : Set (Set A))) → X ∈ B }
    (fun _ hs B hS hcl ↦ B.sSup_mem fun _ hX ↦ hs hX B hS hcl)
    (fun _ hs B hS hcl ↦ B.sInf_mem fun _ hX ↦ hs hX B hS hcl)
  compl_mem' _ hX B hS hcl := B.compl_mem (hX B hS hcl)

section PreimageHullExplicit

variable {A : Type w}

@[simp] theorem self_mem_preimageLattice (L : Language.{u, v}) [L.Structure A] (S : Set A) :
    S ∈ preimageLattice L S := fun _ hS _ ↦ hS

@[simp] theorem self_mem_preimageBoolAlg (L : Language.{u, v}) [L.Structure A] (S : Set A) :
    S ∈ preimageBoolAlg L S := BooleanSubalgebra.mem_sInf.mpr fun _ hB ↦ hB.1

@[simp] theorem self_mem_preimageCompleteLattice (L : Language.{u, v}) [L.Structure A]
    (S : Set A) : S ∈ preimageCompleteLattice L S := fun _ hS _ ↦ hS

@[simp] theorem self_mem_preimageCompleteBoolAlg (L : Language.{u, v}) [L.Structure A]
    (S : Set A) : S ∈ preimageCompleteBoolAlg L S := fun _ hS _ ↦ hS

end PreimageHullExplicit

section PreimageHullImplicit

variable {L : Language.{u, v}} {A : Type w} [L.Structure A]

theorem preimage_mem_preimageLattice {S X : Set A} {γ : A → A} (hγ : γ ∈ algFreezeClosure L A)
    (hX : X ∈ preimageLattice L S) : γ ⁻¹' X ∈ preimageLattice L S :=
  fun M hS hcl ↦ hcl γ hγ (hX M hS hcl)

theorem preimageLattice_le {S : Set A} {M : BoundedSublattice (Set A)} (hS : S ∈ M)
    (hcl : ∀ γ ∈ algFreezeClosure L A, IsClosedPreimage γ (M : Set (Set A))) :
    (preimageLattice L S : Set (Set A)) ⊆ M := fun _ hX ↦ hX M hS hcl

theorem preimage_mem_preimageBoolAlg {S X : Set A} {γ : A → A} (hγ : γ ∈ algFreezeClosure L A)
    (hX : X ∈ preimageBoolAlg L S) : γ ⁻¹' X ∈ preimageBoolAlg L S :=
  BooleanSubalgebra.mem_sInf.mpr fun B hB ↦ hB.2 γ hγ (BooleanSubalgebra.mem_sInf.mp hX B hB)

theorem preimageBoolAlg_le {S : Set A} {B : BooleanSubalgebra (Set A)} (hS : S ∈ B)
    (hcl : ∀ γ ∈ algFreezeClosure L A, IsClosedPreimage γ (B : Set (Set A))) :
    preimageBoolAlg L S ≤ B := sInf_le ⟨hS, hcl⟩

theorem preimage_mem_preimageCompleteLattice {S X : Set A} {γ : A → A}
    (hγ : γ ∈ algFreezeClosure L A) (hX : X ∈ preimageCompleteLattice L S) :
    γ ⁻¹' X ∈ preimageCompleteLattice L S := fun C hS hcl ↦ hcl γ hγ (hX C hS hcl)

theorem preimageCompleteLattice_le {S : Set A} {C : CompleteSublattice (Set A)} (hS : S ∈ C)
    (hcl : ∀ γ ∈ algFreezeClosure L A, IsClosedPreimage γ (C : Set (Set A))) :
    (preimageCompleteLattice L S : Set (Set A)) ⊆ C := fun _ hX ↦ hX C hS hcl

theorem preimage_mem_preimageCompleteBoolAlg {S X : Set A} {γ : A → A}
    (hγ : γ ∈ algFreezeClosure L A) (hX : X ∈ preimageCompleteBoolAlg L S) :
    γ ⁻¹' X ∈ preimageCompleteBoolAlg L S := fun B hS hcl ↦ hcl γ hγ (hX B hS hcl)

theorem preimageCompleteBoolAlg_le {S : Set A} {B : CompleteBooleanSubalgebra (Set A)} (hS : S ∈ B)
    (hcl : ∀ γ ∈ algFreezeClosure L A, IsClosedPreimage γ (B : Set (Set A))) :
    (preimageCompleteBoolAlg L S : Set (Set A)) ⊆ B := fun _ hX ↦ hX B hS hcl

end PreimageHullImplicit

section PreimageHullInclusions

variable {A : Type w}

theorem isClosedPreimage_preimageLattice (L : Language.{u, v}) [L.Structure A] (S : Set A)
    {γ : A → A} (hγ : γ ∈ algFreezeClosure L A) :
    IsClosedPreimage γ (preimageLattice L S : Set (Set A)) :=
  fun _ hX ↦ preimage_mem_preimageLattice hγ hX

theorem isClosedPreimage_preimageBoolAlg (L : Language.{u, v}) [L.Structure A] (S : Set A)
    {γ : A → A} (hγ : γ ∈ algFreezeClosure L A) :
    IsClosedPreimage γ (preimageBoolAlg L S : Set (Set A)) :=
  fun _ hX ↦ preimage_mem_preimageBoolAlg hγ hX

theorem isClosedPreimage_preimageCompleteLattice (L : Language.{u, v}) [L.Structure A] (S : Set A)
    {γ : A → A} (hγ : γ ∈ algFreezeClosure L A) :
    IsClosedPreimage γ (preimageCompleteLattice L S : Set (Set A)) :=
  fun _ hX ↦ preimage_mem_preimageCompleteLattice hγ hX

theorem isClosedPreimage_preimageCompleteBoolAlg (L : Language.{u, v}) [L.Structure A] (S : Set A)
    {γ : A → A} (hγ : γ ∈ algFreezeClosure L A) :
    IsClosedPreimage γ (preimageCompleteBoolAlg L S : Set (Set A)) :=
  fun _ hX ↦ preimage_mem_preimageCompleteBoolAlg hγ hX

theorem preimageLattice_subset_preimageCompleteLattice (L : Language.{u, v}) [L.Structure A]
    (S : Set A) : (preimageLattice L S : Set (Set A)) ⊆ preimageCompleteLattice L S := by
  let M : BoundedSublattice (Set A) :=
    { toSublattice := (preimageCompleteLattice L S).toSublattice
      bot_mem' := (preimageCompleteLattice L S).bot_mem
      top_mem' := (preimageCompleteLattice L S).top_mem }
  exact preimageLattice_le (M := M) (self_mem_preimageCompleteLattice L S)
    fun _ hγ ↦ isClosedPreimage_preimageCompleteLattice L S hγ

theorem preimageBoolAlg_subset_preimageCompleteBoolAlg (L : Language.{u, v}) [L.Structure A]
    (S : Set A) : (preimageBoolAlg L S : Set (Set A)) ⊆ preimageCompleteBoolAlg L S := by
  let B : BooleanSubalgebra (Set A) :=
    { toSublattice := (preimageCompleteBoolAlg L S).toCompleteSublattice.toSublattice
      compl_mem' := fun h ↦ (preimageCompleteBoolAlg L S).compl_mem h
      bot_mem' := (preimageCompleteBoolAlg L S).bot_mem }
  exact preimageBoolAlg_le (B := B) (self_mem_preimageCompleteBoolAlg L S)
    fun _ hγ ↦ isClosedPreimage_preimageCompleteBoolAlg L S hγ

theorem preimageCompleteLattice_subset_preimageCompleteBoolAlg (L : Language.{u, v})
    [L.Structure A] (S : Set A) :
    (preimageCompleteLattice L S : Set (Set A)) ⊆ preimageCompleteBoolAlg L S :=
  preimageCompleteLattice_le (C := (preimageCompleteBoolAlg L S).toCompleteSublattice)
    (self_mem_preimageCompleteBoolAlg L S)
    fun _ hγ ↦ isClosedPreimage_preimageCompleteBoolAlg L S hγ

end PreimageHullInclusions

end SubsetHulls

end Papers.arxiv_2608_22424
