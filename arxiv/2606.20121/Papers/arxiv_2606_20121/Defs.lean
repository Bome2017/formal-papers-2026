module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghilain Bergeron, Vincent Trélat, "BARReL:
   a modern backend for Atelier B in Lean", arXiv:2606.20121, https://arxiv.org/abs/2606.20121.
   Original paper copyright (c) 2026 Ghilain Bergeron and Vincent Trélat, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# BARReL: Set-Theoretic Encoding of B Constructs and Partial Operators

This module formalizes the core set-theoretic and relational embedding of the B mathematical
language into Lean 4 introduced in Bergeron and Trélat, *"BARReL: a modern backend for Atelier B
in Lean"* (`arXiv:2606.20121`, Section 3 and Table 2).

Sets and binary relations are represented directly by Mathlib's `Set` and `SetRel`
(`Mathlib.Basic.Rel`), reusing `SetRel.dom`, `SetRel.cod`, `SetRel.image`, `SetRel.inv`,
`SetRel.comp`, and `SetRel.id` as the canonical B relational primitives. Partial B operators
(`min`, `max`, function application `app`, cardinality `card`, and sequence length `size`) take
explicit propositional well-definedness (`*WD`) proofs as dependent arguments, following Listing 2
(`main.tex:725-740`) and Remark (`main.tex:704-714`).

## Main definitions

- Basic B sets (`main.tex:709-713, 840-847, 1148-1149`): `bInteger`, `bNatural`, `bNatural1`,
  `bBool`, `bInterval`, `bFin`, `bFin1`.
- Relational and functional-relation spaces (`main.tex:636-639, 667-683, 1151-1159`): `rels`,
  `domRestr`, `domSubtr`, `ranRestr`, `ranSubtr`, `override`, `idRel`, `pfun`, `tfun`, `pinj`,
  `injTFun`, `psurj`, `tsurj`, `bij`, `lambdaRel`, `bSeq`.
- Partial B operators with explicit dependent well-definedness predicates (`main.tex:725-740`):
  `MinWD`, `bMin`, `MaxWD`, `bMax`, `AppWD`, `bApp`, `CardWD`, `bCard`, `SizeWD`, `bSize`.
-/

public section

namespace Papers.arxiv_2606_20121

universe u v w

/-! ### Basic B sets -/

/-- The B set `INTEGER` of all integers (`Set.univ : Set ℤ`). -/
def bInteger : Set ℤ := Set.univ

/-- The B set `NATURAL` of non-negative integers `{ z : ℤ | 0 ≤ z }`. -/
def bNatural : Set ℤ := { z : ℤ | 0 ≤ z }

/-- The B set `NATURAL1` of strictly positive integers `{ z : ℤ | 1 ≤ z }`. -/
def bNatural1 : Set ℤ := { z : ℤ | 1 ≤ z }

/-- The B set `BOOL` of all Booleans (`Set.univ : Set Bool`). -/
def bBool : Set Bool := Set.univ

/-- The B closed integer interval `lo .. hi`, represented as `Set.Icc lo hi`. -/
def bInterval (lo hi : ℤ) : Set ℤ := Set.Icc lo hi

/-- The B finite powerset `FIN(A)` of all finite subsets of `A`. -/
def bFin {α : Type u} (A : Set α) : Set (Set α) :=
  { S | S ⊆ A ∧ S.Finite }

/-- The B non-empty finite powerset `FIN₁(A)` of all non-empty finite subsets of `A`. -/
def bFin1 {α : Type u} (A : Set α) : Set (Set α) :=
  { S | S ⊆ A ∧ S.Finite ∧ S.Nonempty }

/-- Every integer belongs to `bInteger`. -/
@[simp]
theorem mem_bInteger (z : ℤ) : z ∈ bInteger :=
  trivial

/-- Membership in `bNatural` characterizes non-negative integers. -/
@[simp]
theorem mem_bNatural {z : ℤ} : z ∈ bNatural ↔ 0 ≤ z :=
  Iff.rfl

/-- Membership in `bNatural1` characterizes strictly positive integers. -/
@[simp]
theorem mem_bNatural1 {z : ℤ} : z ∈ bNatural1 ↔ 1 ≤ z :=
  Iff.rfl

/-- Every Boolean belongs to `bBool`. -/
@[simp]
theorem mem_bBool (b : Bool) : b ∈ bBool :=
  trivial

/-- Membership characterization for the B integer interval `bInterval lo hi`. -/
theorem mem_bInterval {lo hi z : ℤ} : z ∈ bInterval lo hi ↔ lo ≤ z ∧ z ≤ hi :=
  Iff.rfl

/-- Membership characterization for the B finite powerset `bFin A`. -/
theorem mem_bFin {α : Type u} {A S : Set α} : S ∈ bFin A ↔ S ⊆ A ∧ S.Finite :=
  Iff.rfl

/-- Membership characterization for the B non-empty finite powerset `bFin1 A`. -/
theorem mem_bFin1 {α : Type u} {A S : Set α} :
    S ∈ bFin1 A ↔ S ⊆ A ∧ S.Finite ∧ S.Nonempty :=
  Iff.rfl

/-- `bInterval lo hi` coincides with `Set.Icc lo hi`. -/
theorem bInterval_eq_Icc (lo hi : ℤ) : bInterval lo hi = Set.Icc lo hi := by
  rfl

/-- Every element of `bFin A` is a subset of `A`. -/
theorem subset_of_mem_bFin {α : Type u} {A S : Set α} (h : S ∈ bFin A) : S ⊆ A :=
  h.1

/-- Every element of `bFin A` is finite. -/
theorem finite_of_mem_bFin {α : Type u} {A S : Set α} (h : S ∈ bFin A) : S.Finite :=
  h.2

/-- Every element of `bFin1 A` is a subset of `A`. -/
theorem subset_of_mem_bFin1 {α : Type u} {A S : Set α} (h : S ∈ bFin1 A) : S ⊆ A :=
  h.1

/-- Every element of `bFin1 A` is finite. -/
theorem finite_of_mem_bFin1 {α : Type u} {A S : Set α} (h : S ∈ bFin1 A) : S.Finite :=
  h.2.1

/-- Every element of `bFin1 A` is non-empty. -/
theorem nonempty_of_mem_bFin1 {α : Type u} {A S : Set α} (h : S ∈ bFin1 A) : S.Nonempty :=
  h.2.2

/-- Every element of `bFin1 A` belongs to `bFin A`. -/
theorem mem_bFin_of_mem_bFin1 {α : Type u} {A S : Set α} (h : S ∈ bFin1 A) : S ∈ bFin A :=
  ⟨h.1, h.2.1⟩

/-! ### B relational operators and functional-relation spaces -/

/-- The B set `A ⟷ B` of binary relations from `A` to `B` (Listing 1, `main.tex:668-670`). -/
def rels {α : Type u} {β : Type v} (A : Set α) (B : Set β) : Set (SetRel α β) :=
  Set.powerset (A ×ˢ B)

/-- B domain restriction `E ◁ R`: pairs `(x, y) ∈ R` with `x ∈ E` (Table 2, `main.tex:1152`). -/
def domRestr {α : Type u} {β : Type v} (E : Set α) (R : SetRel α β) : SetRel α β :=
  { z ∈ R | z.1 ∈ E }

/-- B domain subtraction `E ⩤ R`: pairs `(x, y) ∈ R` with `x ∉ E`
(Listing 1, `main.tex:680-682`). -/
def domSubtr {α : Type u} {β : Type v} (E : Set α) (R : SetRel α β) : SetRel α β :=
  { z ∈ R | z.1 ∉ E }

/-- B range restriction `R ▷ F`: pairs `(x, y) ∈ R` with `y ∈ F` (Table 2, `main.tex:1152`). -/
def ranRestr {α : Type u} {β : Type v} (R : SetRel α β) (F : Set β) : SetRel α β :=
  { z ∈ R | z.2 ∈ F }

/-- B range subtraction `R ⩥ F`: pairs `(x, y) ∈ R` with `y ∉ F` (Table 2, `main.tex:1152`). -/
def ranSubtr {α : Type u} {β : Type v} (R : SetRel α β) (F : Set β) : SetRel α β :=
  { z ∈ R | z.2 ∉ F }

/-- B relational overriding (overloading) `R₁ <+ R₂ := dom(R₂) ⩤ R₁ ∪ R₂`
(Table 2, `main.tex:1152`). -/
def override {α : Type u} {β : Type v} (R₁ R₂ : SetRel α β) : SetRel α β :=
  domSubtr R₂.dom R₁ ∪ R₂

/-- B identity relation `id(A)` restricted to `A` (Table 2, `main.tex:1152`). -/
def idRel {α : Type u} (A : Set α) : SetRel α α :=
  domRestr A SetRel.id

/-- The B set `A ⇸ B` of partial functions from `A` to `B` (Listing 1, `main.tex:672-674`). -/
def pfun {α : Type u} {β : Type v} (A : Set α) (B : Set β) : Set (SetRel α β) :=
  { f ∈ rels A B | ∀ ⦃x y z⦄, (x, y) ∈ f → (x, z) ∈ f → y = z }

/-- The B set `A ⟶ B` of total functions from `A` to `B` (`main.tex:639, 677, 685`). -/
def tfun {α : Type u} {β : Type v} (A : Set α) (B : Set β) : Set (SetRel α β) :=
  { f ∈ pfun A B | f.dom = A }

/-- The B set `A ⤔ B` of partial injections from `A` to `B` (`main.tex:639, 677`). -/
def pinj {α : Type u} {β : Type v} (A : Set α) (B : Set β) : Set (SetRel α β) :=
  { f ∈ pfun A B | ∀ ⦃x y z⦄, (x, z) ∈ f → (y, z) ∈ f → x = y }

/-- The B set `A ↣ B` of total injections from `A` to `B` (Listing 1, `main.tex:676-678`). -/
def injTFun {α : Type u} {β : Type v} (A : Set α) (B : Set β) : Set (SetRel α β) :=
  pinj A B ∩ tfun A B

/-- The B set `A ⤀ B` of partial surjections from `A` to `B` (`main.tex:639`). -/
def psurj {α : Type u} {β : Type v} (A : Set α) (B : Set β) : Set (SetRel α β) :=
  { f ∈ pfun A B | f.cod = B }

/-- The B set `A ↠ B` of total surjections from `A` to `B` (`main.tex:639`). -/
def tsurj {α : Type u} {β : Type v} (A : Set α) (B : Set β) : Set (SetRel α β) :=
  psurj A B ∩ tfun A B

/-- The B set `A ⤖ B` of total bijections from `A` to `B` (Table 2, `main.tex:1155`). -/
def bij {α : Type u} {β : Type v} (A : Set α) (B : Set β) : Set (SetRel α β) :=
  injTFun A B ∩ tsurj A B

/-- B lambda abstraction `%x.(x ∈ A | f x)` as a functional relation (Table 2, `main.tex:1156`). -/
def lambdaRel {α : Type u} {β : Type v} (A : Set α) (f : α → β) : SetRel α β :=
  { p | p.1 ∈ A ∧ p.2 = f p.1 }

/-- The B set `seq(A)` of finite sequences over `A`, encoded as total functions from `1 .. n`
to `A` for some `n ≥ 0` (Table 2, `main.tex:1159`). -/
def bSeq {α : Type u} (A : Set α) : Set (SetRel ℤ α) :=
  { s | ∃ n : ℤ, 0 ≤ n ∧ s ∈ tfun (bInterval 1 n) A }

/-- Scoped notation for B relation space `A ⟷ B`. -/
scoped infixl:125 " ⟷ " => rels
/-- Scoped notation for B partial function space `A ⇸ B`. -/
scoped infixl:125 " ⇸ " => pfun
/-- Scoped notation for B total function space `A ⟶ B`. -/
scoped infixl:125 " ⟶ " => tfun
/-- Scoped notation for B partial injection space `A ⤔ B`. -/
scoped infixl:125 " ⤔ " => pinj
/-- Scoped notation for B total injection space `A ↣ B`. -/
scoped infixl:125 " ↣ " => injTFun
/-- Scoped notation for B partial surjection space `A ⤀ B`. -/
scoped infixl:125 " ⤀ " => psurj
/-- Scoped notation for B total surjection space `A ↠ B`. -/
scoped infixl:125 " ↠ " => tsurj
/-- Scoped notation for B bijection space `A ⤖ B`. -/
scoped infixl:125 " ⤖ " => bij
/-- Scoped notation for B domain restriction `E ◁ R`. -/
scoped infixl:160 " ◁ " => domRestr
/-- Scoped notation for B domain subtraction `E ⩤ R`. -/
scoped infixl:160 " ⩤ " => domSubtr
/-- Scoped notation for B range restriction `R ▷ F`. -/
scoped infixl:160 " ▷ " => ranRestr
/-- Scoped notation for B range subtraction `R ⩥ F`. -/
scoped infixl:160 " ⩥ " => ranSubtr

/-- Membership characterization for `A ⟷ B`. -/
theorem mem_rels {α : Type u} {β : Type v} {A : Set α} {B : Set β} {R : SetRel α β} :
    R ∈ rels A B ↔ R ⊆ A ×ˢ B :=
  Iff.rfl

/-- Membership characterization for domain restriction `E ◁ R`. -/
theorem mem_domRestr {α : Type u} {β : Type v} {E : Set α} {R : SetRel α β} {p : α × β} :
    p ∈ domRestr E R ↔ p ∈ R ∧ p.1 ∈ E :=
  Iff.rfl

/-- Membership characterization for domain subtraction `E ⩤ R`. -/
theorem mem_domSubtr {α : Type u} {β : Type v} {E : Set α} {R : SetRel α β} {p : α × β} :
    p ∈ domSubtr E R ↔ p ∈ R ∧ p.1 ∉ E :=
  Iff.rfl

/-- Membership characterization for range restriction `R ▷ F`. -/
theorem mem_ranRestr {α : Type u} {β : Type v} {R : SetRel α β} {F : Set β} {p : α × β} :
    p ∈ ranRestr R F ↔ p ∈ R ∧ p.2 ∈ F :=
  Iff.rfl

/-- Membership characterization for range subtraction `R ⩥ F`. -/
theorem mem_ranSubtr {α : Type u} {β : Type v} {R : SetRel α β} {F : Set β} {p : α × β} :
    p ∈ ranSubtr R F ↔ p ∈ R ∧ p.2 ∉ F :=
  Iff.rfl

/-- Membership characterization for relational overriding `override R₁ R₂`. -/
theorem mem_override {α : Type u} {β : Type v} {R₁ R₂ : SetRel α β} {p : α × β} :
    p ∈ override R₁ R₂ ↔ (p ∈ R₁ ∧ p.1 ∉ R₂.dom) ∨ p ∈ R₂ :=
  Iff.rfl

/-- Membership characterization for the identity relation `idRel A`. -/
theorem mem_idRel {α : Type u} {A : Set α} {p : α × α} :
    p ∈ idRel A ↔ p.1 = p.2 ∧ p.1 ∈ A :=
  Iff.rfl

/-- Membership characterization for partial functions `A ⇸ B`. -/
theorem mem_pfun {α : Type u} {β : Type v} {A : Set α} {B : Set β} {f : SetRel α β} :
    f ∈ pfun A B ↔ f ⊆ A ×ˢ B ∧ ∀ ⦃x y z⦄, (x, y) ∈ f → (x, z) ∈ f → y = z :=
  Iff.rfl

/-- Membership characterization for total functions `A ⟶ B`. -/
theorem mem_tfun {α : Type u} {β : Type v} {A : Set α} {B : Set β} {f : SetRel α β} :
    f ∈ tfun A B ↔ f ∈ pfun A B ∧ f.dom = A :=
  Iff.rfl

/-- Membership characterization for partial injections `A ⤔ B`. -/
theorem mem_pinj {α : Type u} {β : Type v} {A : Set α} {B : Set β} {f : SetRel α β} :
    f ∈ pinj A B ↔ f ∈ pfun A B ∧ ∀ ⦃x y z⦄, (x, z) ∈ f → (y, z) ∈ f → x = y :=
  Iff.rfl

/-- Membership characterization for total injections `A ↣ B`. -/
theorem mem_injTFun {α : Type u} {β : Type v} {A : Set α} {B : Set β} {f : SetRel α β} :
    f ∈ injTFun A B ↔ f ∈ pinj A B ∧ f ∈ tfun A B :=
  Iff.rfl

/-- Membership characterization for partial surjections `A ⤀ B`. -/
theorem mem_psurj {α : Type u} {β : Type v} {A : Set α} {B : Set β} {f : SetRel α β} :
    f ∈ psurj A B ↔ f ∈ pfun A B ∧ f.cod = B :=
  Iff.rfl

/-- Membership characterization for total surjections `A ↠ B`. -/
theorem mem_tsurj {α : Type u} {β : Type v} {A : Set α} {B : Set β} {f : SetRel α β} :
    f ∈ tsurj A B ↔ f ∈ psurj A B ∧ f ∈ tfun A B :=
  Iff.rfl

/-- Membership characterization for total bijections `A ⤖ B`. -/
theorem mem_bij {α : Type u} {β : Type v} {A : Set α} {B : Set β} {f : SetRel α β} :
    f ∈ bij A B ↔ f ∈ injTFun A B ∧ f ∈ tsurj A B :=
  Iff.rfl

/-- Membership characterization for lambda-abstraction relations `lambdaRel A f`. -/
theorem mem_lambdaRel {α : Type u} {β : Type v} {A : Set α} {f : α → β} {p : α × β} :
    p ∈ lambdaRel A f ↔ p.1 ∈ A ∧ p.2 = f p.1 :=
  Iff.rfl

/-- Membership characterization for finite B sequences `bSeq A`. -/
theorem mem_bSeq {α : Type u} {A : Set α} {s : SetRel ℤ α} :
    s ∈ bSeq A ↔ ∃ n : ℤ, 0 ≤ n ∧ s ∈ bInterval 1 n ⟶ A :=
  Iff.rfl

/-! ### Dependent-type partial B operators and well-definedness conditions -/

/-- Well-definedness condition for the partial B operator `min(S)` (Listing 2, `main.tex:726-727`,
generalized to `[PartialOrder α]` per Remark `main.tex:707` and Listing 3 `main.tex:827`). -/
structure MinWD {α : Type u} [PartialOrder α] (S : Set α) : Prop where
  /-- Existence of a least element in `S`. -/
  isBoundedBelow : ∃ x ∈ S, ∀ y ∈ S, x ≤ y

/-- The partial B minimum operator `min(S)`, taking an explicit `MinWD S` proof
(Listing 2, `main.tex:729-731`). -/
noncomputable def bMin {α : Type u} [PartialOrder α] (S : Set α) (wd : MinWD S) : α :=
  Classical.choose wd.isBoundedBelow

/-- Well-definedness condition for the partial B operator `max(S)` (Remark `main.tex:707-713`). -/
structure MaxWD {α : Type u} [PartialOrder α] (S : Set α) : Prop where
  /-- Existence of a greatest element in `S`. -/
  isBoundedAbove : ∃ x ∈ S, ∀ y ∈ S, y ≤ x

/-- The partial B maximum operator `max(S)`, taking an explicit `MaxWD S` proof. -/
noncomputable def bMax {α : Type u} [PartialOrder α] (S : Set α) (wd : MaxWD S) : α :=
  Classical.choose wd.isBoundedAbove

/-- Well-definedness condition for the partial B function application operator `f(x)`
(Listing 2, `main.tex:733-735`). -/
structure AppWD {α : Type u} {β : Type v} (f : SetRel α β) (x : α) : Prop where
  /-- `f` is functional on its own domain and range: `f ∈ dom(f) ⟶ ran(f)`. -/
  isPartialFunction : f ∈ f.dom ⟶ f.cod
  /-- `x` lies in the domain of `f`. -/
  isInDomain : x ∈ f.dom

/-- The partial B function application operator `f(x)`, taking an explicit `AppWD f x` proof
(Listing 2, `main.tex:737-739`). -/
noncomputable def bApp {α : Type u} {β : Type v} (f : SetRel α β) (x : α) (wd : AppWD f x) : β :=
  Classical.choose wd.isInDomain

/-- Well-definedness condition for the partial B cardinality operator `card(S)`
(`main.tex:550, 813, 985, 1149`). -/
structure CardWD {α : Type u} (S : Set α) : Prop where
  /-- `S` is finite. -/
  isFinite : S.Finite

/-- The partial B cardinality operator `card(S) : ℤ`, taking an explicit `CardWD S` proof. -/
noncomputable def bCard {α : Type u} (S : Set α) (wd : CardWD S) : ℤ :=
  (wd.isFinite.toFinset.card : ℤ)

/-- Well-definedness condition for the partial B sequence length operator `size(s)`
(Table 2, `main.tex:1159`). -/
structure SizeWD {α : Type u} (s : SetRel ℤ α) : Prop where
  /-- `s` is a finite sequence over `Set.univ`. -/
  isSeq : s ∈ bSeq (Set.univ : Set α)

/-- The partial B sequence length operator `size(s) : ℤ`, taking an explicit `SizeWD s` proof. -/
noncomputable def bSize {α : Type u} (s : SetRel ℤ α) (wd : SizeWD s) : ℤ :=
  Classical.choose wd.isSeq

/-! ### Core specification lemmas for partial B operators -/

/-- `bMin S wd` belongs to `S`. -/
theorem bMin_mem {α : Type u} [PartialOrder α] {S : Set α} (wd : MinWD S) :
    bMin S wd ∈ S :=
  (Classical.choose_spec wd.isBoundedBelow).1

/-- `bMin S wd` is a lower bound for all elements of `S`. -/
theorem bMin_le {α : Type u} [PartialOrder α] {S : Set α} (wd : MinWD S) {y : α} (hy : y ∈ S) :
    bMin S wd ≤ y :=
  (Classical.choose_spec wd.isBoundedBelow).2 y hy

/-- Uniqueness characterization of `bMin S wd` from being a least element of `S`. -/
theorem bMin_eq_of_isLeast {α : Type u} [PartialOrder α] {S : Set α} (wd : MinWD S) {x : α}
    (hx : x ∈ S) (hle : ∀ y ∈ S, x ≤ y) : bMin S wd = x :=
  le_antisymm (bMin_le wd hx) (hle _ (bMin_mem wd))

/-- `bMax S wd` belongs to `S`. -/
theorem bMax_mem {α : Type u} [PartialOrder α] {S : Set α} (wd : MaxWD S) :
    bMax S wd ∈ S :=
  (Classical.choose_spec wd.isBoundedAbove).1

/-- `bMax S wd` is an upper bound for all elements of `S`. -/
theorem le_bMax {α : Type u} [PartialOrder α] {S : Set α} (wd : MaxWD S) {y : α} (hy : y ∈ S) :
    y ≤ bMax S wd :=
  (Classical.choose_spec wd.isBoundedAbove).2 y hy

/-- Uniqueness characterization of `bMax S wd` from being a greatest element of `S`. -/
theorem bMax_eq_of_isGreatest {α : Type u} [PartialOrder α] {S : Set α} (wd : MaxWD S) {x : α}
    (hx : x ∈ S) (hge : ∀ y ∈ S, y ≤ x) : bMax S wd = x :=
  le_antisymm (hge _ (bMax_mem wd)) (le_bMax wd hx)

/-- The pair `(x, bApp f x wd)` belongs to the functional relation `f`. -/
theorem pair_bApp_mem {α : Type u} {β : Type v} {f : SetRel α β} {x : α} (wd : AppWD f x) :
    (x, bApp f x wd) ∈ f :=
  Classical.choose_spec wd.isInDomain

/-- Uniqueness of `bApp f x wd` from membership `(x, y) ∈ f`. -/
theorem bApp_eq_of_mem {α : Type u} {β : Type v} {f : SetRel α β} {x : α} {y : β}
    (wd : AppWD f x) (hxy : (x, y) ∈ f) : bApp f x wd = y :=
  wd.isPartialFunction.1.2 (pair_bApp_mem wd) hxy

/-- `bCard S wd` agrees with Mathlib's `Set.ncard S` cast to `ℤ`. -/
theorem bCard_eq_ncard {α : Type u} {S : Set α} (wd : CardWD S) :
    bCard S wd = (S.ncard : ℤ) := by
  unfold bCard
  rw [Set.ncard_eq_toFinset_card S wd.isFinite]

/-- Defining specification of `bSize s wd`: `0 ≤ bSize s wd` and `s` is a total function on
`1 .. bSize s wd`. -/
theorem bSize_spec {α : Type u} {s : SetRel ℤ α} (wd : SizeWD s) :
    0 ≤ bSize s wd ∧ s ∈ bInterval 1 (bSize s wd) ⟶ (Set.univ : Set α) :=
  Classical.choose_spec wd.isSeq

end Papers.arxiv_2606_20121
