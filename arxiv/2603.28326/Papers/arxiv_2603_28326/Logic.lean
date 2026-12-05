module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wannes Tas, Bart Jacobs, "Towards verifying
   unsafe Rust programs against Rust's pointer-aliasing restrictions", arXiv:2603.28326,
   https://arxiv.org/abs/2603.28326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.NNRat.Defs
public import Papers.arxiv_2603_28326.Syntax

import Mathlib.Data.Set.Lattice.Indexed

/-!
# Separation Logic, View Shifts, and Hoare Proof Rules for `λ_PA`

Formalizes Section 3 (including Sections 3.1 and 3.2) of Tas and Jacobs, *Towards verifying
unsafe Rust programs against Rust's pointer-aliasing restrictions* (`arXiv:2603.28326`):
assertions as predicates over fractional heaps (fractional multisets `Chunk →₀ ℚ≥0` of
points-to and reference-end resource chunks), separating conjunction, view-shift rules
(`VS-subset`, `VS-transitive`, `VS-frame`, `reference-end`), and Hoare-logic rules
(`val`, `new`, `free`, `read`, `write`, `mutable-borrow`, `shared-borrow`, `let`,
`H-frame`, `H-view-shift-consequence`, `H-exists`).

## Main definitions

- `Chunk`, `FractionalHeap`, `Assertion`: fractional multiset heap semantics.
- `emp`, `pure`, `sepConj` (`∗`), `pointsTo`, `refEnd`, `ex`: assertion connectives.
- `ViewShift` (`⇛`): inductive view-shift relation with `VS-subset`, `VS-transitive`,
  `VS-frame`, and `reference-end`.
- `Hoare`: inductive Hoare-triple derivation system for `λ_PA`.

## Main results

- `sepConj_comm`, `sepConj_assoc`, `emp_sepConj`, `sepConj_emp`: commutative monoid laws.
- `pointsTo_add`, `refEnd_add`: exact fractional splitting and merging from multiset addition.
- `viewShift_pointsTo_split`, `viewShift_pointsTo_merge`, `viewShift_refEnd_chain`: derived
  view-shift rules for fractional permissions and nested borrow chains.
- `hoare_seq`, `hoare_frame_right`, `hoare_pre_vs`, `hoare_post_vs`: derived Hoare rules.
-/

public section

namespace Papers.arxiv_2603_28326

/-- Resource chunks inhabiting fractional heaps in `λ_PA`: points-to chunks `p ↦ v` and
reference-end chunks `p' ⇑ p` (Section 3 of `arXiv:2603.28326`). -/
inductive Chunk : Type
  | pointsTo (p : Pointer) (v : Value)
  | refEnd (borrower : Pointer) (lender : Pointer)
  deriving DecidableEq, Repr

/-- A fractional heap is a finitely supported fractional multiset `Chunk →₀ ℚ≥0` of resources
(Section 3 of `arXiv:2603.28326`). -/
abbrev FractionalHeap : Type := Chunk →₀ ℚ≥0

/-- Assertions are semantic predicates (sets) over fractional heaps (Section 3). -/
abbrev Assertion : Type := Set FractionalHeap

/-- The empty fractional heap assertion `emp`. -/
def emp : Assertion := {0}

/-- Pure propositional assertion holding on the empty fractional heap. -/
def pure (φ : Prop) : Assertion := {h | h = 0 ∧ φ}

/-- Separating conjunction `P ∗ Q` defined via fractional multiset addition. -/
def sepConj (P Q : Assertion) : Assertion :=
  {h | ∃ h₁ h₂, h = h₁ + h₂ ∧ h₁ ∈ P ∧ h₂ ∈ Q}

/-- Scoped infix notation for separating conjunction inside `Papers.arxiv_2603_28326`. -/
scoped infixr:70 " ∗ " => sepConj

/-- Fractional points-to assertion `p ↦^q v`, guarded by `0 < q`. -/
def pointsTo (p : Pointer) (q : ℚ≥0) (v : Value) : Assertion :=
  {h | 0 < q ∧ h = Finsupp.single (.pointsTo p v) q}

/-- Fractional reference-end assertion `p' ⇑^q p`, guarded by `0 < q`. -/
def refEnd (borrower : Pointer) (q : ℚ≥0) (lender : Pointer) : Assertion :=
  {h | 0 < q ∧ h = Finsupp.single (.refEnd borrower lender) q}

/-- Existential quantification over assertions. -/
def ex {α : Type} (P : α → Assertion) : Assertion :=
  ⋃ x, P x

/-- Shorthand `p ↦ v` for full points-to permission `p ↦^1 v` (Section 3). -/
abbrev pointsToFull (p : Pointer) (v : Value) : Assertion := pointsTo p 1 v

/-- Shorthand `p' ⇑ p` for full reference-end permission `p' ⇑^1 p` (Section 3.1). -/
abbrev refEndFull (borrower lender : Pointer) : Assertion := refEnd borrower 1 lender

/-! ### Semantic Assertion API -/

/-- Membership characterization for `emp`. -/
@[simp]
theorem mem_emp_iff (h : FractionalHeap) : h ∈ emp ↔ h = 0 := by rfl

/-- The zero fractional heap satisfies `emp`. -/
theorem zero_mem_emp : (0 : FractionalHeap) ∈ emp := by rfl

/-- Membership characterization for `pure`. -/
theorem mem_pure_iff (φ : Prop) (h : FractionalHeap) : h ∈ pure φ ↔ h = 0 ∧ φ := by rfl

/-- `pure True` equals `emp`. -/
@[simp]
theorem pure_true : pure True = emp := by
  ext h
  simp [pure, emp]

/-- `pure False` is empty. -/
@[simp]
theorem pure_false : pure False = ∅ := by
  ext h
  simp [pure]

/-- Membership characterization for separating conjunction `P ∗ Q`. -/
theorem mem_sepConj_iff (P Q : Assertion) (h : FractionalHeap) :
    h ∈ P ∗ Q ↔ ∃ h₁ h₂, h = h₁ + h₂ ∧ h₁ ∈ P ∧ h₂ ∈ Q := by rfl

/-- Membership characterization for `pointsTo`. -/
theorem mem_pointsTo_iff (p : Pointer) (q : ℚ≥0) (v : Value) (h : FractionalHeap) :
    h ∈ pointsTo p q v ↔ 0 < q ∧ h = Finsupp.single (.pointsTo p v) q := by rfl

/-- A singleton points-to heap with positive fraction `q` satisfies `pointsTo p q v`. -/
theorem single_mem_pointsTo {p : Pointer} {q : ℚ≥0} {v : Value} (hq : 0 < q) :
    Finsupp.single (.pointsTo p v) q ∈ pointsTo p q v := by exact ⟨hq, rfl⟩

/-- Zero-fraction `pointsTo` is unsatisfiable (guards against `Finsupp.single _ 0 = 0`). -/
@[simp]
theorem pointsTo_zero (p : Pointer) (v : Value) : pointsTo p 0 v = ∅ := by
  ext h
  simp [pointsTo]

/-- Membership characterization for `refEnd`. -/
theorem mem_refEnd_iff (p' : Pointer) (q : ℚ≥0) (p : Pointer) (h : FractionalHeap) :
    h ∈ refEnd p' q p ↔ 0 < q ∧ h = Finsupp.single (.refEnd p' p) q := by rfl

/-- A singleton reference-end heap with positive fraction `q` satisfies `refEnd p' q p`. -/
theorem single_mem_refEnd {p' p : Pointer} {q : ℚ≥0} (hq : 0 < q) :
    Finsupp.single (.refEnd p' p) q ∈ refEnd p' q p := by exact ⟨hq, rfl⟩

/-- Zero-fraction `refEnd` is unsatisfiable. -/
@[simp]
theorem refEnd_zero (p' p : Pointer) : refEnd p' 0 p = ∅ := by
  ext h
  simp [refEnd]

/-- Membership characterization for existential assertions `ex P`. -/
theorem mem_ex_iff {α : Type} (P : α → Assertion) (h : FractionalHeap) :
    h ∈ ex P ↔ ∃ x, h ∈ P x := by
  simp [ex]

/-- Commutativity of separating conjunction. -/
theorem sepConj_comm (P Q : Assertion) : P ∗ Q = Q ∗ P := by
  ext h
  constructor <;>
    · rintro ⟨h₁, h₂, rfl, hp, hq⟩
      exact ⟨h₂, h₁, add_comm h₁ h₂, hq, hp⟩

/-- Associativity of separating conjunction. -/
theorem sepConj_assoc (P Q R : Assertion) : (P ∗ Q) ∗ R = P ∗ (Q ∗ R) := by
  ext h
  constructor
  · rintro ⟨h₁₂, h₃, rfl, ⟨h₁, h₂, rfl, hp, hq⟩, hr⟩
    exact ⟨h₁, h₂ + h₃, add_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, rfl, hp, ⟨h₂, h₃, rfl, hq, hr⟩⟩
    exact ⟨h₁ + h₂, h₃, (add_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, rfl, hp, hq⟩, hr⟩

/-- Left identity of `emp` for separating conjunction. -/
@[simp]
theorem emp_sepConj (P : Assertion) : emp ∗ P = P := by
  ext h
  constructor
  · rintro ⟨h₁, h₂, rfl, h1, hp⟩
    rw [mem_emp_iff] at h1
    simpa [h1] using hp
  · intro hp
    exact ⟨0, h, (zero_add h).symm, rfl, hp⟩

/-- Right identity of `emp` for separating conjunction. -/
@[simp]
theorem sepConj_emp (P : Assertion) : P ∗ emp = P := by
  rw [sepConj_comm, emp_sepConj]

/-- Monotonicity of separating conjunction in both arguments. -/
@[gcongr]
theorem sepConj_mono {P P' Q Q' : Assertion} (hP : P ⊆ P') (hQ : Q ⊆ Q') :
    P ∗ Q ⊆ P' ∗ Q' := by
  rintro h ⟨h₁, h₂, rfl, hp, hq⟩
  exact ⟨h₁, h₂, rfl, hP hp, hQ hq⟩

/-- Membership characterization for `pure φ ∗ P`. -/
theorem mem_pure_sepConj_iff (φ : Prop) (P : Assertion) (h : FractionalHeap) :
    h ∈ pure φ ∗ P ↔ φ ∧ h ∈ P := by
  constructor
  · rintro ⟨h₁, h₂, rfl, ⟨rfl, hφ⟩, hp⟩
    simpa using ⟨hφ, hp⟩
  · rintro ⟨hφ, hp⟩
    exact ⟨0, h, (zero_add h).symm, ⟨rfl, hφ⟩, hp⟩

/-- Membership characterization for `P ∗ pure φ`. -/
theorem mem_sepConj_pure_iff (P : Assertion) (φ : Prop) (h : FractionalHeap) :
    h ∈ P ∗ pure φ ↔ h ∈ P ∧ φ := by
  rw [sepConj_comm, mem_pure_sepConj_iff, and_comm]

/-- Left distributivity of `∗` over existential quantification. -/
theorem ex_sepConj {α : Type} (P : α → Assertion) (Q : Assertion) :
    ex P ∗ Q = ex fun x ↦ P x ∗ Q := by
  ext h
  simp only [mem_sepConj_iff, mem_ex_iff]
  constructor
  · rintro ⟨h₁, h₂, rfl, ⟨x, hpx⟩, hq⟩
    exact ⟨x, h₁, h₂, rfl, hpx, hq⟩
  · rintro ⟨x, h₁, h₂, rfl, hpx, hq⟩
    exact ⟨h₁, h₂, rfl, ⟨x, hpx⟩, hq⟩

/-- Right distributivity of `∗` over existential quantification. -/
theorem sepConj_ex {α : Type} (P : Assertion) (Q : α → Assertion) :
    P ∗ ex Q = ex fun x ↦ P ∗ Q x := by
  rw [sepConj_comm, ex_sepConj]
  ext h
  simp only [mem_ex_iff]
  constructor <;> (rintro ⟨x, hx⟩; exact ⟨x, by rwa [sepConj_comm]⟩)

/-- Exact fractional splitting and merging of `pointsTo` chunks under fractional multiset addition
(Section 3.2 of `arXiv:2603.28326`). -/
theorem pointsTo_add {p : Pointer} {q₁ q₂ : ℚ≥0} {v : Value} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    pointsTo p (q₁ + q₂) v = pointsTo p q₁ v ∗ pointsTo p q₂ v := by
  ext h
  simp only [mem_pointsTo_iff, mem_sepConj_iff]
  constructor
  · rintro ⟨_, rfl⟩
    refine ⟨Finsupp.single (.pointsTo p v) q₁, Finsupp.single (.pointsTo p v) q₂, ?_,
      ⟨hq₁, rfl⟩, ⟨hq₂, rfl⟩⟩
    exact Finsupp.single_add _ q₁ q₂
  · rintro ⟨h₁, h₂, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
    exact ⟨add_pos hq₁ hq₂, (Finsupp.single_add _ q₁ q₂).symm⟩

/-- Exact fractional splitting and merging of `refEnd` chunks under fractional multiset addition. -/
theorem refEnd_add {p' p : Pointer} {q₁ q₂ : ℚ≥0} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    refEnd p' (q₁ + q₂) p = refEnd p' q₁ p ∗ refEnd p' q₂ p := by
  ext h
  simp only [mem_refEnd_iff, mem_sepConj_iff]
  constructor
  · rintro ⟨_, rfl⟩
    refine ⟨Finsupp.single (.refEnd p' p) q₁, Finsupp.single (.refEnd p' p) q₂, ?_,
      ⟨hq₁, rfl⟩, ⟨hq₂, rfl⟩⟩
    exact Finsupp.single_add _ q₁ q₂
  · rintro ⟨h₁, h₂, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
    exact ⟨add_pos hq₁ hq₂, (Finsupp.single_add _ q₁ q₂).symm⟩

/-! ### View Shifts (`P ⇛ Q`) -/

/-- Inductive view-shift relation `P ⇛ Q` of `λ_PA` (Section 3, 3.1, 3.2 of `arXiv:2603.28326`):
`VS-subset`, `VS-transitive`, `VS-frame`, and `reference-end`. -/
inductive ViewShift : Assertion → Assertion → Prop
  | subset {P Q : Assertion} : P ⊆ Q → ViewShift P Q
  | trans {P R Q : Assertion} : ViewShift P R → ViewShift R Q → ViewShift P Q
  | frame {P Q R : Assertion} : ViewShift P Q → ViewShift (R ∗ P) (Q ∗ R)
  | refEnd {p' p : Pointer} {q : ℚ≥0} {v : Value} (hq : 0 < q) :
      ViewShift (pointsTo p' q v ∗ refEnd p' q p) (pointsTo p q v)

/-- Scoped infix notation for view shifts inside `Papers.arxiv_2603_28326`. -/
scoped infix:25 " ⇛ " => ViewShift

/-- Reflexivity of view shifts, derived from `VS-subset`. -/
theorem viewShift_refl (P : Assertion) : P ⇛ P :=
  ViewShift.subset (Set.Subset.refl P)

/-- Left-aligned framing rule for view shifts. -/
theorem viewShift_frame_left {P Q R : Assertion} (h : P ⇛ Q) : R ∗ P ⇛ R ∗ Q :=
  ViewShift.trans (ViewShift.frame h) (ViewShift.subset (by rw [sepConj_comm]))

/-- Right-aligned framing rule for view shifts. -/
theorem viewShift_frame_right {P Q R : Assertion} (h : P ⇛ Q) : P ∗ R ⇛ Q ∗ R :=
  ViewShift.trans (ViewShift.subset (by rw [sepConj_comm])) (ViewShift.frame h)

/-- Parallel composition of view shifts across separating conjunction. -/
theorem viewShift_sepConj {P P' Q Q' : Assertion} (h₁ : P ⇛ P') (h₂ : Q ⇛ Q') :
    P ∗ Q ⇛ P' ∗ Q' :=
  ViewShift.trans (viewShift_frame_right h₁) (viewShift_frame_left h₂)

/-- Fractional splitting of points-to chunks as a view shift. -/
theorem viewShift_pointsTo_split {p : Pointer} {q₁ q₂ : ℚ≥0} {v : Value}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    pointsTo p (q₁ + q₂) v ⇛ pointsTo p q₁ v ∗ pointsTo p q₂ v :=
  ViewShift.subset (by rw [pointsTo_add hq₁ hq₂])

/-- Fractional merging of points-to chunks as a view shift. -/
theorem viewShift_pointsTo_merge {p : Pointer} {q₁ q₂ : ℚ≥0} {v : Value}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    pointsTo p q₁ v ∗ pointsTo p q₂ v ⇛ pointsTo p (q₁ + q₂) v :=
  ViewShift.subset (by rw [pointsTo_add hq₁ hq₂])

/-- Chained ending of a two-level reborrow `p₂ ⇑^q p₁` followed by `p₁ ⇑^q p₀`. -/
theorem viewShift_refEnd_chain {p₂ p₁ p₀ : Pointer} {q : ℚ≥0} {v : Value} (hq : 0 < q) :
    (pointsTo p₂ q v ∗ refEnd p₂ q p₁) ∗ refEnd p₁ q p₀ ⇛ pointsTo p₀ q v :=
  ViewShift.trans (viewShift_frame_right (ViewShift.refEnd hq)) (ViewShift.refEnd hq)

/-! ### Hoare Triples (`{ P } e { Q }`) -/

/-- Inductive Hoare-triple derivation system of `λ_PA` (Section 3, 3.1, 3.2 of
`arXiv:2603.28326`). Postconditions are value-indexed assertions `Value → Assertion`. -/
inductive Hoare : Assertion → Expr → (Value → Assertion) → Prop
  | val (v : Value) :
      Hoare emp (.pure (.val v)) (fun r ↦ pure (r = v))
  | new (v : Value) :
      Hoare emp (.new (.val v))
        (fun r ↦ ex fun p : Pointer ↦ pure (r = .ptr p ∧ p.isOwning) ∗ pointsTo p 1 v)
  | free {p : Pointer} {v : Value} (hown : p.isOwning) :
      Hoare (pointsTo p 1 v) (.free (.val (.ptr p))) (fun _ ↦ emp)
  | read {p : Pointer} {q : ℚ≥0} {v : Value} (hq : 0 < q) :
      Hoare (pointsTo p q v) (.deref (.val (.ptr p)))
        (fun r ↦ pointsTo p q v ∗ pure (r = v))
  | write {p : Pointer} {v₀ v : Value} :
      Hoare (pointsTo p 1 v₀) (.write (.val (.ptr p)) (.val v))
        (fun _ ↦ pointsTo p 1 v)
  | mutBorrow {p : Pointer} {v : Value} :
      Hoare (pointsTo p 1 v) (.mutBorrow (.val (.ptr p)))
        (fun r ↦ ex fun p' : Pointer ↦
          pure (r = .ptr p' ∧ p'.isMutRef ∧ p'.address = p.address) ∗
            pointsTo p' 1 v ∗ refEnd p' 1 p)
  | shrBorrow {p : Pointer} {q : ℚ≥0} {v : Value} (hq : 0 < q) :
      Hoare (pointsTo p q v) (.shrBorrow (.val (.ptr p)))
        (fun r ↦ ex fun p' : Pointer ↦
          pure (r = .ptr p' ∧ p'.isSharedRef ∧ p'.address = p.address) ∗
            pointsTo p (q / (2 : ℚ≥0)) v ∗ pointsTo p' (q / (2 : ℚ≥0)) v ∗
            refEnd p' (q / (2 : ℚ≥0)) p)
  | letIn {P : Assertion} {x : Var} {e₁ e₂ : Expr} {R Q : Value → Assertion} :
      Hoare P e₁ R →
      (∀ v : Value, Hoare (R v) (e₂.subst x v) Q) →
      Hoare P (.letIn x e₁ e₂) Q
  | frame {P R : Assertion} {e : Expr} {Q : Value → Assertion} :
      Hoare P e Q →
      Hoare (R ∗ P) e (fun r ↦ Q r ∗ R)
  | conseq {P P' : Assertion} {e : Expr} {Q Q' : Value → Assertion} :
      (P ⇛ P') →
      Hoare P' e Q →
      (∀ r : Value, Q r ⇛ Q' r) →
      Hoare P e Q'
  | ex {α : Type} {P : α → Assertion} {e : Expr} {Q : Value → Assertion} :
      (∀ x : α, Hoare (P x) e Q) →
      Hoare (ex P) e Q

/-- Precondition strengthening via a view shift. -/
theorem hoare_pre_vs {P P' : Assertion} {e : Expr} {Q : Value → Assertion}
    (hvs : P ⇛ P') (h : Hoare P' e Q) : Hoare P e Q :=
  Hoare.conseq hvs h (fun r ↦ viewShift_refl (Q r))

/-- Postcondition weakening via a pointwise view shift. -/
theorem hoare_post_vs {P : Assertion} {e : Expr} {Q Q' : Value → Assertion}
    (h : Hoare P e Q) (hvs : ∀ r, Q r ⇛ Q' r) : Hoare P e Q' :=
  Hoare.conseq (viewShift_refl P) h hvs

/-- Precondition strengthening via set inclusion. -/
theorem hoare_pre_subset {P P' : Assertion} {e : Expr} {Q : Value → Assertion}
    (hsub : P ⊆ P') (h : Hoare P' e Q) : Hoare P e Q :=
  hoare_pre_vs (ViewShift.subset hsub) h

/-- Postcondition weakening via pointwise set inclusion. -/
theorem hoare_post_subset {P : Assertion} {e : Expr} {Q Q' : Value → Assertion}
    (h : Hoare P e Q) (hsub : ∀ r, Q r ⊆ Q' r) : Hoare P e Q' :=
  hoare_post_vs h (fun r ↦ ViewShift.subset (hsub r))

/-- Left-aligned Hoare frame rule `{ R ∗ P } e { r. R ∗ Q r }`. -/
theorem hoare_frame_left {P R : Assertion} {e : Expr} {Q : Value → Assertion}
    (h : Hoare P e Q) : Hoare (R ∗ P) e (fun r ↦ R ∗ Q r) :=
  hoare_post_subset (Hoare.frame h) (fun r ↦ by rw [sepConj_comm])

/-- Right-aligned Hoare frame rule `{ P ∗ R } e { r. Q r ∗ R }`. -/
theorem hoare_frame_right {P R : Assertion} {e : Expr} {Q : Value → Assertion}
    (h : Hoare P e Q) : Hoare (P ∗ R) e (fun r ↦ Q r ∗ R) :=
  hoare_pre_subset (by rw [sepConj_comm]) (Hoare.frame h)

/-- Derived sequencing rule `{ P } e₁; e₂ { Q }`. -/
theorem hoare_seq {P R : Assertion} {e₁ e₂ : Expr} {Q : Value → Assertion}
    (h₁ : Hoare P e₁ (fun _ ↦ R))
    (h₂ : ∀ v : Value, Hoare R (e₂.subst "_" v) Q) :
    Hoare P (Expr.seq e₁ e₂) Q :=
  Hoare.letIn h₁ h₂

/-- Eliminating a pure hypothesis on the left of a Hoare precondition. -/
theorem hoare_pure_left {φ : Prop} {P : Assertion} {e : Expr} {Q : Value → Assertion}
    (h : φ → Hoare P e Q) : Hoare (pure φ ∗ P) e Q := by
  have hsub : pure φ ∗ P ⊆ ex fun (_ : PLift φ) ↦ P := by
    intro hp hmem
    rw [mem_pure_sepConj_iff] at hmem
    rw [mem_ex_iff]
    exact ⟨⟨hmem.1⟩, hmem.2⟩
  exact hoare_pre_subset hsub (Hoare.ex fun hp ↦ h hp.down)

/-- Simplified mutable-borrow rule dropping the provenance/address pure facts via `VS-subset`
(matching Section 3.1's concise display `{ p ↦ v } &mut *p { r. ∃ p', r = p' ∗ p' ↦ v ∗ p' ⇑ p }`).
-/
theorem hoare_mutBorrow_basic {p : Pointer} {v : Value} :
    Hoare (pointsTo p 1 v) (.mutBorrow (.val (.ptr p)))
      (fun r ↦ ex fun p' : Pointer ↦
        pure (r = .ptr p') ∗ pointsTo p' 1 v ∗ refEnd p' 1 p) := by
  refine hoare_post_subset Hoare.mutBorrow (fun r h hm ↦ ?_)
  rw [mem_ex_iff] at hm ⊢
  rcases hm with ⟨p', hp'⟩
  refine ⟨p', ?_⟩
  rw [mem_pure_sepConj_iff] at hp' ⊢
  exact ⟨hp'.1.1, hp'.2⟩

/-- Simplified shared-borrow rule dropping the provenance/address pure facts via `VS-subset`
(matching Section 3.2's concise display). -/
theorem hoare_shrBorrow_basic {p : Pointer} {q : ℚ≥0} {v : Value} (hq : 0 < q) :
    Hoare (pointsTo p q v) (.shrBorrow (.val (.ptr p)))
      (fun r ↦ ex fun p' : Pointer ↦
        pure (r = .ptr p') ∗
          pointsTo p (q / (2 : ℚ≥0)) v ∗ pointsTo p' (q / (2 : ℚ≥0)) v ∗
          refEnd p' (q / (2 : ℚ≥0)) p) := by
  refine hoare_post_subset (Hoare.shrBorrow hq) (fun r h hm ↦ ?_)
  rw [mem_ex_iff] at hm ⊢
  rcases hm with ⟨p', hp'⟩
  refine ⟨p', ?_⟩
  rw [mem_pure_sepConj_iff] at hp' ⊢
  exact ⟨hp'.1.1, hp'.2⟩

end Papers.arxiv_2603_28326

end
