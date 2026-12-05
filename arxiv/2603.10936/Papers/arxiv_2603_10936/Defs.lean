module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Arkle, Andrew Polonsky, "A
   Formalization of Abstract Rewriting in Agda", arXiv:2603.10936 (v1),
   https://arxiv.org/abs/2603.10936. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.AbstractRewriting
public import PaperLib.Logic.ProofTheory.Rewriting
public import Mathlib.Logic.Relation

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Core Definitions and Basic Equivalences for Abstract Rewriting Systems

This module formalizes the foundational ARS structure, closure-operator bridges, and local and
global normalization/confluence predicates from Section 2 of Sam Arkle and Andrew Polonsky,
*A Formalization of Abstract Rewriting in Agda* (`arXiv:2603.10936v1`). Sequence, recurrence,
finite branching, and minimal-form definitions continue in
`Papers.arxiv_2603_10936.SequenceDefs`.

All predicates are defined on arbitrary binary relations `r : α → α → Prop` over a universe-
polymorphic carrier `α : Type u`, directly reusing `Mathlib.Logic.Relation` (`ReflGen`, `SymmGen`,
`TransGen`, `ReflTransGen`, `EqvGen`, `Join`), `PaperLib.Logic.ProofTheory.Rewriting`
(`IsReducible`, `IsNormalForm`, `Joinable`, `HasNormalForm`, `IsLocallyConfluent`, `IsConfluent`,
`IsChurchRosser`, `IsTerminating`), and `PaperLib.Logic.ProofTheory.AbstractRewriting`
(`IsWeaklyNormalizing`, `IsNormalizingAt`). Constructive propositions and proofs are verified free
of `Classical.choice` via `@[constructive_zf]`.

## Main declarations

* `Papers.arxiv_2603_10936.AbstractRewriteSystem`,
  `Papers.arxiv_2603_10936.AbstractRewriteSystem.ofSet`,
  `Papers.arxiv_2603_10936.AbstractRewriteSystem.ofSet_rel`: indexed abstract rewrite system
  `(A, R_α)` and canonical constructor from a set of binary relations `R : Set (α → α → Prop)`.
* `Papers.arxiv_2603_10936.reflTransGen_eq_transGen_reflGen`,
  `eqvGen_eq_reflTransGen_symmGen`: closure-operator identities.
* `Papers.arxiv_2603_10936.IsWeaklyNormalizingAt`, `IsWeaklyNormalizing`,
  `IsStronglyNormalizingAt`, `isWeaklyNormalizingAt_eq_relation`,
  `isStronglyNormalizingAt_eq_relation`, `isNormalForm_iff_not_isReducible_mh`: local/global
  weak and strong normalization (`WN`, `SN`) bridged to
  `PaperLib.Logic.ProofTheory.AbstractRewriting`.
* `Papers.arxiv_2603_10936.IsLocallyConfluentAt`, `IsConfluentAt`, `IsSubcommutativeAt`,
  `IsSubcommutative`, `IsLiteralSubcommutativeAt`, `IsLiteralSubcommutative`,
  `HasConvNormalFormPropAt`, `HasConvNormalFormProp`, `HasRedNormalFormPropAt`,
  `HasRedNormalFormProp`, `HasUniqueNormalFormConvAt`, `HasUniqueNormalFormConv`,
  `HasUniqueNormalFormRedAt`, `HasUniqueNormalFormRed`: local and global confluence and
  normal-form uniqueness properties (`WCR`, `CR`, `CR^{≤1}`, `NP^=`, `NP^→`, `UN^=`, `UN^→`).
* `Papers.arxiv_2603_10936.hasConvNormalFormProp_iff_hasRedNormalFormProp`,
  `hasUniqueNormalFormConv_imp_red`: basic equivalences from Section 2.
* `Papers.arxiv_2603_10936.exists_nontrivial_abstractRewriteSystem`,
  `exists_nontrivial_abstractRewriteSystem_ofSet`,
  `exists_isSubcommutative_not_isLiteralSubcommutative`: non-vacuity and sharpness witnesses.

## Source correspondence

* `Definitions.tex:7-10`: `AbstractRewriteSystem`, `AbstractRewriteSystem.ofSet`,
  `AbstractRewriteSystem.ofSet_rel`.
* `Definitions.tex:22-31`: `reflTransGen_eq_transGen_reflGen`, `eqvGen_eq_reflTransGen_symmGen`.
* `Definitions.tex:46-94`: `IsWeaklyNormalizingAt`, `IsStronglyNormalizingAt`,
  `isWeaklyNormalizingAt_eq_relation`, `isStronglyNormalizingAt_eq_relation`,
  `isNormalForm_iff_not_isReducible_mh`, `IsLocallyConfluentAt`, `IsConfluentAt`,
  `IsSubcommutativeAt`, `IsLiteralSubcommutativeAt`, `HasConvNormalFormPropAt`,
  `HasRedNormalFormPropAt`, `HasUniqueNormalFormConvAt`, `HasUniqueNormalFormRedAt` and their
  global quantifications.
* `Definitions.tex:99-104`: `hasConvNormalFormProp_iff_hasRedNormalFormProp`,
  `hasUniqueNormalFormConv_imp_red`.

## Formalization Notes

Note: `Definitions.tex:67-68` writes `c ←*_R a →*_R b ⟹ ∃ d, c →^r_R d ←^r_R b` for
subcommutativity (`CR^{≤1}`) instead of the standard one-step premise `c ←_R a →_R b`.
Both `IsSubcommutative` (one-step premise) and `IsLiteralSubcommutative` (multi-step premise)
are formalized here; the implication to confluence (`Theorem 1.2.2(iii)`) holds for both.
-/

public section

namespace Papers.arxiv_2603_10936

universe u v

section ARSAndClosures

/-- An abstract rewrite system `(A, R_α)` consisting of a carrier type `A`, an index type `ι`,
and an `ι`-indexed family of binary rewrite relations on `A`. -/
structure AbstractRewriteSystem where
  /-- Underlying carrier type of objects/terms. -/
  carrier : Type u
  /-- Index type parameterizing the family of reduction relations. -/
  index : Type v
  /-- Indexed family of binary reduction relations on `carrier`. -/
  rel : index → carrier → carrier → Prop

/-- Canonical indexed abstract rewrite system `(α, R)` constructed from a set of binary
relations `R : Set (α → α → Prop)` on `α` (`Definitions.tex:8-9`). -/
@[expose] def AbstractRewriteSystem.ofSet {α : Type u} (R : Set (α → α → Prop)) :
    AbstractRewriteSystem.{u, u} where
  carrier := α
  index := R
  rel r x y := r.1 x y

/-- Reduction relation evaluation for `AbstractRewriteSystem.ofSet`. -/
@[constructive_zf]
theorem AbstractRewriteSystem.ofSet_rel {α : Type u} (R : Set (α → α → Prop)) (r : R)
    (x y : α) : (AbstractRewriteSystem.ofSet R).rel r x y = r.1 x y :=
  rfl

/-- The reflexive–transitive closure `R^*` agrees with the transitive closure `(R^r)^+` of the
reflexive closure. -/
@[constructive_zf]
theorem reflTransGen_eq_transGen_reflGen {α : Type u} (r : α → α → Prop) :
    Relation.ReflTransGen r = Relation.TransGen (Relation.ReflGen r) :=
  Relation.transGen_reflGen.symm

/-- The equivalence closure `R^=` agrees with the reflexive–transitive closure `(R^s)^*` of the
symmetric closure. -/
@[constructive_zf]
theorem eqvGen_eq_reflTransGen_symmGen {α : Type u} (r : α → α → Prop) :
    Relation.EqvGen r = Relation.ReflTransGen (Relation.SymmGen r) :=
  (Relation.EqvGen.reflTransGen_symmGen r).symm

end ARSAndClosures

section NormalizationAndConfluence

variable {α : Type u}

/-- Local weak normalization (`a ∈ WN_R`): `a` reduces in finitely many steps to some normal
form `b` (`Relation.HasNormalForm r a b`), reusing `Relation.IsWeaklyNormalizing`. -/
@[expose] def IsWeaklyNormalizingAt (r : α → α → Prop) (a : α) : Prop :=
  Relation.IsWeaklyNormalizing r a

/-- Definitional unfolding of `IsWeaklyNormalizingAt`. -/
@[constructive_zf]
theorem isWeaklyNormalizingAt_def (r : α → α → Prop) (a : α) :
    IsWeaklyNormalizingAt r a = ∃ b, Relation.HasNormalForm r a b :=
  Relation.isWeaklyNormalizing_def r a

/-- Characterization of `IsWeaklyNormalizingAt`. -/
@[simp, grind =, constructive_zf]
theorem isWeaklyNormalizingAt_iff {r : α → α → Prop} {a : α} :
    IsWeaklyNormalizingAt r a ↔ ∃ b, Relation.HasNormalForm r a b :=
  Relation.isWeaklyNormalizing_iff

/-- Definitional identification of `IsWeaklyNormalizingAt` with
`Relation.IsWeaklyNormalizing`. -/
@[constructive_zf]
theorem isWeaklyNormalizingAt_eq_relation (r : α → α → Prop) (a : α) :
    IsWeaklyNormalizingAt r a = Relation.IsWeaklyNormalizing r a :=
  rfl

/-- Global weak normalization (`WN(R)`): every element `a` is weakly normalizing. -/
def IsWeaklyNormalizing (r : α → α → Prop) : Prop :=
  ∀ a, IsWeaklyNormalizingAt r a

/-- Definitional unfolding of `IsWeaklyNormalizing`. -/
@[constructive_zf]
theorem isWeaklyNormalizing_def (r : α → α → Prop) :
    IsWeaklyNormalizing r = ∀ a, IsWeaklyNormalizingAt r a := by
  rw [IsWeaklyNormalizing]

/-- Characterization of `IsWeaklyNormalizing`. -/
@[simp, grind =, constructive_zf]
theorem isWeaklyNormalizing_iff {r : α → α → Prop} :
    IsWeaklyNormalizing r ↔ ∀ a, IsWeaklyNormalizingAt r a := by
  rw [isWeaklyNormalizing_def]

/-- Local strong normalization (`a ∈ SN_R`): `a` is accessible with respect to the converse
reduction relation `flip r`, reusing `Relation.IsNormalizingAt`. -/
@[expose] def IsStronglyNormalizingAt (r : α → α → Prop) (a : α) : Prop :=
  Relation.IsNormalizingAt r a

/-- Definitional unfolding of `IsStronglyNormalizingAt`. -/
@[constructive_zf]
theorem isStronglyNormalizingAt_def (r : α → α → Prop) (a : α) :
    IsStronglyNormalizingAt r a = Acc (flip r) a :=
  Relation.isNormalizingAt_def r a

/-- Characterization of `IsStronglyNormalizingAt` in terms of `Acc`. -/
@[simp, grind =, constructive_zf]
theorem isStronglyNormalizingAt_iff {r : α → α → Prop} {a : α} :
    IsStronglyNormalizingAt r a ↔ Acc (flip r) a :=
  Relation.isNormalizingAt_iff

/-- Definitional identification of `IsStronglyNormalizingAt` with `Relation.IsNormalizingAt`. -/
@[constructive_zf]
theorem isStronglyNormalizingAt_eq_relation (r : α → α → Prop) (a : α) :
    IsStronglyNormalizingAt r a = Relation.IsNormalizingAt r a :=
  rfl

/-- Bridge to `Relation.isNormalForm_iff_not_isReducible`: an element is in normal form if and
only if it is not reducible. -/
@[constructive_zf]
theorem isNormalForm_iff_not_isReducible_mh {α : Type u} (r : α → α → Prop) (a : α) :
    Relation.IsNormalForm r a ↔ ¬ Relation.IsReducible r a :=
  Relation.isNormalForm_iff_not_isReducible r a

/-- Inversion principle for `IsStronglyNormalizingAt`: `a ∈ SN_R` iff every one-step reduct `b`
of `a` satisfies `b ∈ SN_R`. -/
@[constructive_zf]
theorem isStronglyNormalizingAt_iff_forall {r : α → α → Prop} {a : α} :
    IsStronglyNormalizingAt r a ↔ ∀ b, r a b → IsStronglyNormalizingAt r b :=
  Relation.isNormalizingAt_iff_forall

/-- Global strong normalization (`SN(R)`): every element is strongly normalizing, equivalently
`Relation.IsTerminating r`. -/
@[constructive_zf]
theorem forall_isStronglyNormalizingAt_iff_isTerminating {r : α → α → Prop} :
    (∀ a, IsStronglyNormalizingAt r a) ↔ Relation.IsTerminating r :=
  Relation.isTerminating_iff_forall_isNormalizingAt.symm

/-- Normal forms are strongly normalizing. -/
@[constructive_zf]
theorem isStronglyNormalizingAt_of_isNormalForm {r : α → α → Prop} {a : α}
    (ha : Relation.IsNormalForm r a) : IsStronglyNormalizingAt r a :=
  Relation.IsNormalizingAt.of_isNormalForm ha

/-- Normal forms are weakly normalizing. -/
@[constructive_zf]
theorem isWeaklyNormalizingAt_of_isNormalForm {r : α → α → Prop} {a : α}
    (ha : Relation.IsNormalForm r a) : IsWeaklyNormalizingAt r a := by
  rw [isWeaklyNormalizingAt_iff]
  exact ⟨a, .refl, ha⟩

/-- Constructive version of `Relation.eq_of_isNormalForm_of_reflTransGen`: a normal form has no
nontrivial multi-step reducts. -/
@[constructive_zf]
theorem isNormalForm_reflTransGen_eq {r : α → α → Prop} {x y : α}
    (hx : Relation.IsNormalForm r x) (hxy : Relation.ReflTransGen r x y) : x = y := by
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head h _ _ => exact False.elim (hx _ h)

/-- Strong normalization is preserved along one-step and multi-step reductions. -/
@[constructive_zf]
theorem isStronglyNormalizingAt_of_reflTransGen {r : α → α → Prop} {a b : α}
    (ha : IsStronglyNormalizingAt r a) (hab : Relation.ReflTransGen r a b) :
    IsStronglyNormalizingAt r b :=
  Relation.IsNormalizingAt.of_reflTransGen ha hab

/-- Local weak confluence (`a ∈ WCR_R`): any two one-step reducts of `a` are joinable. -/
def IsLocallyConfluentAt (r : α → α → Prop) (a : α) : Prop :=
  ∀ b c, r a c → r a b → Relation.Joinable r c b

/-- Definitional unfolding of `IsLocallyConfluentAt`. -/
@[constructive_zf]
theorem isLocallyConfluentAt_def (r : α → α → Prop) (a : α) :
    IsLocallyConfluentAt r a = ∀ b c, r a c → r a b → Relation.Joinable r c b := by
  rw [IsLocallyConfluentAt]

/-- Characterization of `IsLocallyConfluentAt`. -/
@[simp, grind =, constructive_zf]
theorem isLocallyConfluentAt_iff {r : α → α → Prop} {a : α} :
    IsLocallyConfluentAt r a ↔ ∀ b c, r a c → r a b → Relation.Joinable r c b := by
  rw [isLocallyConfluentAt_def]

/-- Global local confluence coincides with universal local `WCR`. -/
@[constructive_zf]
theorem isLocallyConfluent_iff_forall_at {r : α → α → Prop} :
    Relation.IsLocallyConfluent r ↔ ∀ a, IsLocallyConfluentAt r a :=
  ⟨fun h a b c hac hab ↦ h a c b hac hab, fun h a b c hab hac ↦ h a c b hab hac⟩

/-- Local confluence (`a ∈ CR_R`): any two multi-step reducts of `a` are joinable. -/
def IsConfluentAt (r : α → α → Prop) (a : α) : Prop :=
  ∀ b c, Relation.ReflTransGen r a c → Relation.ReflTransGen r a b → Relation.Joinable r c b

/-- Definitional unfolding of `IsConfluentAt`. -/
@[constructive_zf]
theorem isConfluentAt_def (r : α → α → Prop) (a : α) :
    IsConfluentAt r a =
      ∀ b c, Relation.ReflTransGen r a c → Relation.ReflTransGen r a b →
        Relation.Joinable r c b := by
  rw [IsConfluentAt]

/-- Characterization of `IsConfluentAt`. -/
@[simp, grind =, constructive_zf]
theorem isConfluentAt_iff {r : α → α → Prop} {a : α} :
    IsConfluentAt r a ↔
      ∀ b c, Relation.ReflTransGen r a c → Relation.ReflTransGen r a b →
        Relation.Joinable r c b := by
  rw [isConfluentAt_def]

/-- Global confluence coincides with universal local `CR`. -/
@[constructive_zf]
theorem isConfluent_iff_forall_at {r : α → α → Prop} :
    Relation.IsConfluent r ↔ ∀ a, IsConfluentAt r a :=
  ⟨fun h a b c hac hab ↦ h a c b hac hab, fun h a b c hab hac ↦ h a c b hab hac⟩

/-- Local subcommutativity (one-step premise): any two one-step reducts of `a` join in at most
one step on each side (`ReflGen r`). -/
def IsSubcommutativeAt (r : α → α → Prop) (a : α) : Prop :=
  ∀ b c, r a c → r a b → ∃ d, Relation.ReflGen r c d ∧ Relation.ReflGen r b d

/-- Definitional unfolding of `IsSubcommutativeAt`. -/
@[constructive_zf]
theorem isSubcommutativeAt_def (r : α → α → Prop) (a : α) :
    IsSubcommutativeAt r a =
      ∀ b c, r a c → r a b → ∃ d, Relation.ReflGen r c d ∧ Relation.ReflGen r b d := by
  rw [IsSubcommutativeAt]

/-- Characterization of `IsSubcommutativeAt`. -/
@[simp, grind =, constructive_zf]
theorem isSubcommutativeAt_iff {r : α → α → Prop} {a : α} :
    IsSubcommutativeAt r a ↔
      ∀ b c, r a c → r a b → ∃ d, Relation.ReflGen r c d ∧ Relation.ReflGen r b d := by
  rw [isSubcommutativeAt_def]

/-- Global subcommutativity (one-step premise). -/
def IsSubcommutative (r : α → α → Prop) : Prop :=
  ∀ a, IsSubcommutativeAt r a

/-- Definitional unfolding of `IsSubcommutative`. -/
@[constructive_zf]
theorem isSubcommutative_def (r : α → α → Prop) :
    IsSubcommutative r = ∀ a, IsSubcommutativeAt r a := by
  rw [IsSubcommutative]

/-- Characterization of `IsSubcommutative`. -/
@[simp, grind =, constructive_zf]
theorem isSubcommutative_iff {r : α → α → Prop} :
    IsSubcommutative r ↔ ∀ a, IsSubcommutativeAt r a := by
  rw [isSubcommutative_def]

/-- Literal `CR^{≤1}` formulation with multi-step divergence closing in at most one step on each
side. -/
def IsLiteralSubcommutativeAt (r : α → α → Prop) (a : α) : Prop :=
  ∀ b c, Relation.ReflTransGen r a c → Relation.ReflTransGen r a b →
    ∃ d, Relation.ReflGen r c d ∧ Relation.ReflGen r b d

/-- Definitional unfolding of `IsLiteralSubcommutativeAt`. -/
@[constructive_zf]
theorem isLiteralSubcommutativeAt_def (r : α → α → Prop) (a : α) :
    IsLiteralSubcommutativeAt r a =
      ∀ b c, Relation.ReflTransGen r a c → Relation.ReflTransGen r a b →
        ∃ d, Relation.ReflGen r c d ∧ Relation.ReflGen r b d := by
  rw [IsLiteralSubcommutativeAt]

/-- Characterization of `IsLiteralSubcommutativeAt`. -/
@[simp, grind =, constructive_zf]
theorem isLiteralSubcommutativeAt_iff {r : α → α → Prop} {a : α} :
    IsLiteralSubcommutativeAt r a ↔
      ∀ b c, Relation.ReflTransGen r a c → Relation.ReflTransGen r a b →
        ∃ d, Relation.ReflGen r c d ∧ Relation.ReflGen r b d := by
  rw [isLiteralSubcommutativeAt_def]

/-- Global literal multi-step subcommutativity (`∀ a, IsLiteralSubcommutativeAt r a`). -/
def IsLiteralSubcommutative (r : α → α → Prop) : Prop :=
  ∀ a, IsLiteralSubcommutativeAt r a

/-- Definitional unfolding of `IsLiteralSubcommutative`. -/
@[constructive_zf]
theorem isLiteralSubcommutative_def (r : α → α → Prop) :
    IsLiteralSubcommutative r = ∀ a, IsLiteralSubcommutativeAt r a := by
  rw [IsLiteralSubcommutative]

/-- Characterization of `IsLiteralSubcommutative`. -/
@[simp, grind =, constructive_zf]
theorem isLiteralSubcommutative_iff {r : α → α → Prop} :
    IsLiteralSubcommutative r ↔ ∀ a, IsLiteralSubcommutativeAt r a := by
  rw [isLiteralSubcommutative_def]

/-- Literal multi-step subcommutativity implies one-step subcommutativity. -/
@[constructive_zf]
theorem isSubcommutativeAt_of_literal {r : α → α → Prop} {a : α}
    (h : IsLiteralSubcommutativeAt r a) : IsSubcommutativeAt r a :=
  fun b c hac hab ↦ h b c (.single hac) (.single hab)

/-- Global literal subcommutativity implies global one-step subcommutativity. -/
@[constructive_zf]
theorem isSubcommutative_of_literal {r : α → α → Prop} (h : IsLiteralSubcommutative r) :
    IsSubcommutative r :=
  fun a ↦ isSubcommutativeAt_of_literal (h a)

/-- Local conversion normal form property (`a ∈ NP^=_R`): any normal form convertible with `a` is
a multi-step reduct of `a`. -/
def HasConvNormalFormPropAt (r : α → α → Prop) (a : α) : Prop :=
  ∀ b, Relation.IsNormalForm r b → Relation.EqvGen r a b → Relation.ReflTransGen r a b

/-- Definitional unfolding of `HasConvNormalFormPropAt`. -/
@[constructive_zf]
theorem hasConvNormalFormPropAt_def (r : α → α → Prop) (a : α) :
    HasConvNormalFormPropAt r a =
      ∀ b, Relation.IsNormalForm r b → Relation.EqvGen r a b → Relation.ReflTransGen r a b := by
  rw [HasConvNormalFormPropAt]

/-- Characterization of `HasConvNormalFormPropAt`. -/
@[simp, grind =, constructive_zf]
theorem hasConvNormalFormPropAt_iff {r : α → α → Prop} {a : α} :
    HasConvNormalFormPropAt r a ↔
      ∀ b, Relation.IsNormalForm r b → Relation.EqvGen r a b → Relation.ReflTransGen r a b := by
  rw [hasConvNormalFormPropAt_def]

/-- Global conversion normal form property (`NP^=(R)`). -/
def HasConvNormalFormProp (r : α → α → Prop) : Prop :=
  ∀ a, HasConvNormalFormPropAt r a

/-- Definitional unfolding of `HasConvNormalFormProp`. -/
@[constructive_zf]
theorem hasConvNormalFormProp_def (r : α → α → Prop) :
    HasConvNormalFormProp r = ∀ a, HasConvNormalFormPropAt r a := by
  rw [HasConvNormalFormProp]

/-- Characterization of `HasConvNormalFormProp`. -/
@[simp, grind =, constructive_zf]
theorem hasConvNormalFormProp_iff {r : α → α → Prop} :
    HasConvNormalFormProp r ↔ ∀ a, HasConvNormalFormPropAt r a := by
  rw [hasConvNormalFormProp_def]

/-- Local reduction normal form property (`a ∈ NP^→_R`): if `c ←^*_R a →^*_R b` with `b ∈ NF_R`,
then `c →^*_R b`. -/
def HasRedNormalFormPropAt (r : α → α → Prop) (a : α) : Prop :=
  ∀ b c, Relation.IsNormalForm r b → Relation.ReflTransGen r a c →
    Relation.ReflTransGen r a b → Relation.ReflTransGen r c b

/-- Definitional unfolding of `HasRedNormalFormPropAt`. -/
@[constructive_zf]
theorem hasRedNormalFormPropAt_def (r : α → α → Prop) (a : α) :
    HasRedNormalFormPropAt r a =
      ∀ b c, Relation.IsNormalForm r b → Relation.ReflTransGen r a c →
        Relation.ReflTransGen r a b → Relation.ReflTransGen r c b := by
  rw [HasRedNormalFormPropAt]

/-- Characterization of `HasRedNormalFormPropAt`. -/
@[simp, grind =, constructive_zf]
theorem hasRedNormalFormPropAt_iff {r : α → α → Prop} {a : α} :
    HasRedNormalFormPropAt r a ↔
      ∀ b c, Relation.IsNormalForm r b → Relation.ReflTransGen r a c →
        Relation.ReflTransGen r a b → Relation.ReflTransGen r c b := by
  rw [hasRedNormalFormPropAt_def]

/-- Global reduction normal form property (`NP^→(R)`). -/
def HasRedNormalFormProp (r : α → α → Prop) : Prop :=
  ∀ a, HasRedNormalFormPropAt r a

/-- Definitional unfolding of `HasRedNormalFormProp`. -/
@[constructive_zf]
theorem hasRedNormalFormProp_def (r : α → α → Prop) :
    HasRedNormalFormProp r = ∀ a, HasRedNormalFormPropAt r a := by
  rw [HasRedNormalFormProp]

/-- Characterization of `HasRedNormalFormProp`. -/
@[simp, grind =, constructive_zf]
theorem hasRedNormalFormProp_iff {r : α → α → Prop} :
    HasRedNormalFormProp r ↔ ∀ a, HasRedNormalFormPropAt r a := by
  rw [hasRedNormalFormProp_def]

/-- Local conversion unique normal form property (`a ∈ UN^=_R`). -/
def HasUniqueNormalFormConvAt (r : α → α → Prop) (a : α) : Prop :=
  Relation.IsNormalForm r a → ∀ b, Relation.IsNormalForm r b → Relation.EqvGen r a b → a = b

/-- Definitional unfolding of `HasUniqueNormalFormConvAt`. -/
@[constructive_zf]
theorem hasUniqueNormalFormConvAt_def (r : α → α → Prop) (a : α) :
    HasUniqueNormalFormConvAt r a =
      (Relation.IsNormalForm r a → ∀ b, Relation.IsNormalForm r b →
        Relation.EqvGen r a b → a = b) := by
  rw [HasUniqueNormalFormConvAt]

/-- Characterization of `HasUniqueNormalFormConvAt`. -/
@[simp, grind =, constructive_zf]
theorem hasUniqueNormalFormConvAt_iff {r : α → α → Prop} {a : α} :
    HasUniqueNormalFormConvAt r a ↔
      (Relation.IsNormalForm r a → ∀ b, Relation.IsNormalForm r b →
        Relation.EqvGen r a b → a = b) := by
  rw [hasUniqueNormalFormConvAt_def]

/-- Global conversion unique normal form property (`UN^=(R)`). -/
def HasUniqueNormalFormConv (r : α → α → Prop) : Prop :=
  ∀ a, HasUniqueNormalFormConvAt r a

/-- Definitional unfolding of `HasUniqueNormalFormConv`. -/
@[constructive_zf]
theorem hasUniqueNormalFormConv_def (r : α → α → Prop) :
    HasUniqueNormalFormConv r = ∀ a, HasUniqueNormalFormConvAt r a := by
  rw [HasUniqueNormalFormConv]

/-- Characterization of `HasUniqueNormalFormConv`. -/
@[simp, grind =, constructive_zf]
theorem hasUniqueNormalFormConv_iff {r : α → α → Prop} :
    HasUniqueNormalFormConv r ↔ ∀ a, HasUniqueNormalFormConvAt r a := by
  rw [hasUniqueNormalFormConv_def]

/-- Local reduction unique normal form property (`a ∈ UN^→_R`). -/
def HasUniqueNormalFormRedAt (r : α → α → Prop) (a : α) : Prop :=
  ∀ b c, Relation.IsNormalForm r b → Relation.IsNormalForm r c →
    Relation.ReflTransGen r a c → Relation.ReflTransGen r a b → b = c

/-- Definitional unfolding of `HasUniqueNormalFormRedAt`. -/
@[constructive_zf]
theorem hasUniqueNormalFormRedAt_def (r : α → α → Prop) (a : α) :
    HasUniqueNormalFormRedAt r a =
      ∀ b c, Relation.IsNormalForm r b → Relation.IsNormalForm r c →
        Relation.ReflTransGen r a c → Relation.ReflTransGen r a b → b = c := by
  rw [HasUniqueNormalFormRedAt]

/-- Characterization of `HasUniqueNormalFormRedAt`. -/
@[simp, grind =, constructive_zf]
theorem hasUniqueNormalFormRedAt_iff {r : α → α → Prop} {a : α} :
    HasUniqueNormalFormRedAt r a ↔
      ∀ b c, Relation.IsNormalForm r b → Relation.IsNormalForm r c →
        Relation.ReflTransGen r a c → Relation.ReflTransGen r a b → b = c := by
  rw [hasUniqueNormalFormRedAt_def]

/-- Global reduction unique normal form property (`UN^→(R)`). -/
def HasUniqueNormalFormRed (r : α → α → Prop) : Prop :=
  ∀ a, HasUniqueNormalFormRedAt r a

/-- Definitional unfolding of `HasUniqueNormalFormRed`. -/
@[constructive_zf]
theorem hasUniqueNormalFormRed_def (r : α → α → Prop) :
    HasUniqueNormalFormRed r = ∀ a, HasUniqueNormalFormRedAt r a := by
  rw [HasUniqueNormalFormRed]

/-- Characterization of `HasUniqueNormalFormRed`. -/
@[simp, grind =, constructive_zf]
theorem hasUniqueNormalFormRed_iff {r : α → α → Prop} :
    HasUniqueNormalFormRed r ↔ ∀ a, HasUniqueNormalFormRedAt r a := by
  rw [hasUniqueNormalFormRed_def]

/-- Globally, the conversion normal form property `NP^=(R)` is equivalent to the reduction
normal form property `NP^→(R)`. -/
@[constructive_zf]
theorem hasConvNormalFormProp_iff_hasRedNormalFormProp {r : α → α → Prop} :
    HasConvNormalFormProp r ↔ HasRedNormalFormProp r := by
  constructor
  · intro hnp a b c hnb hac hab
    exact hnp c b hnb (.trans c a b (.symm a c (Relation.EqvGen.reflTransGen_le_eqvGen r a c hac))
      (Relation.EqvGen.reflTransGen_le_eqvGen r a b hab))
  · intro hnp a b hnb hab
    have hinv : ∀ x y, Relation.EqvGen r x y →
        ∀ z, Relation.IsNormalForm r z →
          (Relation.ReflTransGen r x z ↔ Relation.ReflTransGen r y z) := by
      intro x y hxy
      induction hxy with
      | rel u v huv =>
        intro z hnz
        exact ⟨fun huz ↦ hnp u z v hnz (.single huv) huz, fun hvz ↦ .head huv hvz⟩
      | refl u => intro z _; exact Iff.rfl
      | symm u v _ ih => intro z hnz; exact (ih z hnz).symm
      | trans u v w _ _ ih₁ ih₂ => intro z hnz; exact (ih₁ z hnz).trans (ih₂ z hnz)
    exact (hinv a b hab b hnb).mpr .refl

/-- The global conversion unique normal form property `UN^=(R)` implies `UN^→(R)`. -/
@[constructive_zf]
theorem hasUniqueNormalFormConv_imp_red {r : α → α → Prop} (hun : HasUniqueNormalFormConv r) :
    HasUniqueNormalFormRed r := by
  intro a b c hnb hnc hac hab
  exact hun b hnb c hnc (.trans b a c (.symm a b (Relation.EqvGen.reflTransGen_le_eqvGen r a b hab))
    (Relation.EqvGen.reflTransGen_le_eqvGen r a c hac))

end NormalizationAndConfluence

section Witnesses

private def twoStepRel (x y : Fin 3) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

/-- Positive non-vacuity witness for `AbstractRewriteSystem` on a nontrivial carrier (`Bool`)
with two distinct rewrite relations. -/
@[constructive_zf]
theorem exists_nontrivial_abstractRewriteSystem :
    ∃ ars : AbstractRewriteSystem.{0, 0}, Nonempty (Nontrivial ars.carrier) ∧
      ∃ i j : ars.index, i ≠ j ∧ (∃ x y, ars.rel i x y) ∧ (∃ x y, ars.rel j x y) := by
  refine ⟨⟨Bool, Bool, fun i x y ↦ if i then (x = true ∧ y = false) else (x = false ∧ y = true)⟩,
    ⟨inferInstance⟩, true, false, Bool.noConfusion,
    ⟨true, false, rfl, rfl⟩, ⟨false, true, rfl, rfl⟩⟩

/-- Positive non-vacuity witness for `AbstractRewriteSystem.ofSet` on `Bool` with two distinct
rewrite relations in `R`. -/
@[constructive_zf]
theorem exists_nontrivial_abstractRewriteSystem_ofSet :
    ∃ R : Set (Bool → Bool → Prop),
      Nonempty (Nontrivial (AbstractRewriteSystem.ofSet R).carrier) ∧
        ∃ i j : (AbstractRewriteSystem.ofSet R).index,
          i ≠ j ∧
          (∃ x y, (AbstractRewriteSystem.ofSet R).rel i x y) ∧
          (∃ x y, (AbstractRewriteSystem.ofSet R).rel j x y) := by
  let r₁ : Bool → Bool → Prop := fun x y ↦ x = true ∧ y = false
  let r₂ : Bool → Bool → Prop := fun x y ↦ x = false ∧ y = true
  let R : Set (Bool → Bool → Prop) := {r | r = r₁ ∨ r = r₂}
  refine ⟨R, ⟨inferInstanceAs (Nontrivial Bool)⟩, ⟨r₁, Or.inl rfl⟩, ⟨r₂, Or.inr rfl⟩, ?_,
    ⟨true, false, rfl, rfl⟩, ⟨false, true, rfl, rfl⟩⟩
  intro hij
  have hval : r₁ = r₂ := congrArg Subtype.val hij
  have htf : r₂ true false := hval ▸ ⟨rfl, rfl⟩
  exact Bool.noConfusion htf.1

/-- Separation witness showing one-step subcommutativity (`IsSubcommutative`) is strictly weaker
than multi-step subcommutativity (`IsLiteralSubcommutative`). -/
@[constructive_zf]
theorem exists_isSubcommutative_not_isLiteralSubcommutative :
    ∃ r : Fin 3 → Fin 3 → Prop, IsSubcommutative r ∧ ¬ IsLiteralSubcommutative r := by
  refine ⟨twoStepRel, ?_, ?_⟩
  · intro a b c hac hab
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hab with ⟨_, rfl⟩ | ⟨h, _⟩
      · exact ⟨1, .refl, .refl⟩
      · cases h
    · rcases hab with ⟨h, _⟩ | ⟨_, rfl⟩
      · cases h
      · exact ⟨2, .refl, .refl⟩
  · intro hlit
    have h02 : Relation.ReflTransGen twoStepRel 0 2 :=
      Relation.ReflTransGen.head (Or.inl ⟨rfl, rfl⟩) (.single (Or.inr ⟨rfl, rfl⟩))
    obtain ⟨d, hd2, hd0⟩ := hlit 0 0 2 h02 .refl
    cases hd0 with
    | refl =>
      cases hd2 with
      | single h => rcases h with ⟨h2, _⟩ | ⟨h2, _⟩ <;> revert h2 <;> decide
    | single h =>
      rcases h with ⟨_, rfl⟩ | ⟨h0, _⟩
      · cases hd2 with
        | single h' => rcases h' with ⟨h2, _⟩ | ⟨h2, _⟩ <;> revert h2 <;> decide
      · revert h0; decide

end Witnesses

end Papers.arxiv_2603_10936
