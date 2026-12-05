module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, "On the Concept of
   Arithmetic Conseqeunce", arXiv:2603.09900, https://arxiv.org/abs/2603.09900. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Arithmetic.FirstOrderProof

/-!
# Bases, Atomic Derivability, Compositional Support, and Maxiconsistent Extensions

This module formalizes the proof-theoretic semantic framework of `arXiv:2603.09900v1` over an
arbitrary first-order language `FirstOrder.Language`: atomic rules and bases, inductive tree
derivations in a base, the Socrates derivation example, Sandqvist's compositional support relation
`Supports` and `SetSupports`, semantic validity `Valid`, classical double-negation elimination in
every base, and Makinson's theory of maxiconsistent bases and maxiconsistent base extensions under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.09900».ClosedAtom`, `Papers.«arxiv-2603.09900».AtomicRule`,
  `Papers.«arxiv-2603.09900».Base`: closed atomic sentences, atomic inference figures, and bases.
- `Papers.«arxiv-2603.09900».BaseDerivation`, `Papers.«arxiv-2603.09900».BaseDerives`: derivation
  trees in a base and atomic derivability.
- `Papers.«arxiv-2603.09900».socratesLang`, `Papers.«arxiv-2603.09900».socratesBase`,
  `Papers.«arxiv-2603.09900».socratesDerivation`,
  `Papers.«arxiv-2603.09900».baseDerives_mortalSocrates`: formalization of the Socrates base and
  derivation example.
- `Papers.«arxiv-2603.09900».Supports`, `Papers.«arxiv-2603.09900».SetSupports`,
  `Papers.«arxiv-2603.09900».Valid`: compositional support in a base, hypothetical support, and
  validity, together with all six defining equivalences (`supports_atomic_iff`, `supports_inf_iff`,
  `supports_imp_iff`, `supports_all_iff`, `supports_bot_iff`, `setSupports_iff`),
  `valid_iff_forall_base`, and `valid_allAtoms_bot`.
- `Papers.«arxiv-2603.09900».IsBaseConsistent`, `Papers.«arxiv-2603.09900».IsMaxiconsistent`,
  `Papers.«arxiv-2603.09900».valuationBase`, `Papers.«arxiv-2603.09900».maxiconsistentClosure`,
  `Papers.«arxiv-2603.09900».IsMaxiconsistent.supports_not_iff`,
  `Papers.«arxiv-2603.09900».IsMaxiconsistent.supports_sup_iff`,
  `Papers.«arxiv-2603.09900».IsMaxiconsistent.supports_ex_iff`,
  `Papers.«arxiv-2603.09900».exists_isMaxiconsistent_superset_not_supports`: maxiconsistent bases,
  classical behavior of defined connectives, and maxiconsistent base extension.

## Source correspondence

- `main.tex` (`arXiv:2603.09900v1`):
  - Section 2.1, Definition 1 (`L164–170`): `AtomicRule`.
  - Section 2.1, Definition 2 (`L172–174`): `Base`.
  - Section 2.1, `\label{ex:socrates}` (`L176–181`, `L195–201`): `socratesLang`, `socratesBase`,
    `socratesDerivation`, `baseDerives_mortalSocrates`.
  - Section 2.1, `\label{def:der-base}` (`L186–193`): `BaseDerivation`, `BaseDerives`.
  - Section 2.2, `\label{def:supp}` & `\label{fig:support}` (`L215–236`): `Supports`,
    `SetSupports`, `supports_atomic_iff`, `supports_inf_iff`, `supports_imp_iff`,
    `supports_all_iff`, `supports_bot_iff`, `setSupports_iff` (where clause `(At)` is atomic
    derivability `BaseDerives B A` from `\label{def:der-base}`).
  - Section 2.2, Definition 6 & surrounding equivalences (`L243–264`): `Valid`,
    `valid_iff_forall_base`, `valid_allAtoms_bot`.
  - Section 4, Definition (Maxiconsistent Base, `L580–585`): `IsBaseConsistent`,
    `IsMaxiconsistent`.
  - Section 4, `\label{prop:maxiconsistent-disjunction}` & `\label{eq:ast}` (`L590–640`):
    `IsMaxiconsistent.supports_iff_not_supports_not`, `IsMaxiconsistent.supports_not_iff`,
    `IsMaxiconsistent.supports_sup_iff`, `IsMaxiconsistent.supports_orAbbrev_iff`,
    `IsMaxiconsistent.supports_ex_iff`.
  - Section 4, `\label{prop:maxiconsistent-extension}` (`L645–649`):
    `exists_isMaxiconsistent_superset_not_supports`.

## Formalization notes

In Figure 1 clause `(At)`, `\supp_{\base{B}} A` on the right-hand side is a
typographical slip for atomic derivability `\proves_{\base{B}} A` introduced immediately preceding
in Section 2.1).
-/

public section

namespace Papers.arxiv_2603_09900

open FirstOrder FirstOrder.Language

universe u v

/-! ### 1. Closed Atoms, Atomic Rules, Bases, and Derivations -/

/-- The type of closed atomic sentences of a first-order language `L`. -/
abbrev ClosedAtom (L : Language.{u, v}) : Type (max u v) :=
  { φ : L.Sentence // φ.IsAtomic }

/-- Canonical equivalence between `L.Term Empty` and `L.Term (Empty ⊕ Fin 0)`. -/
def closedTermEquiv (L : Language.{u, v}) : L.Term Empty ≃ L.Term (Empty ⊕ Fin 0) where
  toFun t := t.relabel Sum.inl
  invFun t := t.relabel (Sum.elim id Fin.elim0)
  left_inv t := by
    induction t with
    | var e => exact e.elim
    | func _ _ ih => simp only [Term.relabel, ih]
  right_inv t := by
    induction t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact Fin.elim0 i
    | func _ _ ih => simp only [Term.relabel, ih]

@[simp, grind =]
theorem closedTermEquiv_apply {L : Language.{u, v}} (t : L.Term Empty) :
    closedTermEquiv L t = t.relabel Sum.inl := by rfl

@[simp, grind =]
theorem closedTermEquiv_symm_apply {L : Language.{u, v}} (t : L.Term (Empty ⊕ Fin 0)) :
    (closedTermEquiv L).symm t = t.relabel (Sum.elim id Fin.elim0) := by rfl

/-- Substitutes a closed term `t : L.Term Empty` for the bound variable of a unary formula `φ`. -/
def substClosed {L : Language.{u, v}} (φ : L.BoundedFormula Empty 1) (t : L.Term Empty) :
    L.Sentence :=
  φ.substLast (t.relabel Sum.inl)

theorem substClosed_def {L : Language.{u, v}} (φ : L.BoundedFormula Empty 1) (t : L.Term Empty) :
    substClosed φ t = φ.substLast (t.relabel Sum.inl) := by rfl

@[simp, grind =]
theorem substClosed_not {L : Language.{u, v}} (φ : L.BoundedFormula Empty 1) (t : L.Term Empty) :
    substClosed (∼φ) t = ∼(substClosed φ t) := by
  rw [substClosed_def, substClosed_def, BoundedFormula.substLast_not]

@[simp, grind =]
theorem substClosed_imp {L : Language.{u, v}} (φ ψ : L.BoundedFormula Empty 1)
    (t : L.Term Empty) :
    substClosed (φ ⟹ ψ) t = (substClosed φ t ⟹ substClosed ψ t) := by
  rw [substClosed_def, substClosed_def, substClosed_def, BoundedFormula.substLast_imp]

/-- An atomic inference rule over `L`, given by finitely many closed atomic premises and a closed
atomic conclusion. -/
@[ext]
structure AtomicRule (L : Language.{u, v}) : Type (max u v) where
  /-- The finite list of closed atomic premise sentences. -/
  premises : List (ClosedAtom L)
  /-- The closed atomic conclusion sentence. -/
  conclusion : ClosedAtom L

/-- A base over a first-order language `L` is a set of atomic inference rules. -/
abbrev Base (L : Language.{u, v}) : Type (max u v) :=
  Set (AtomicRule L)

/-- Inductive type of derivation trees of closed atomic sentences from a base `B`. -/
inductive BaseDerivation {L : Language.{u, v}} (B : Base L) :
    ClosedAtom L → Type (max u v)
  /-- One-node derivation tree from a premise-free atomic rule in `B`. -/
  | ref {C : ClosedAtom L} (h : AtomicRule.mk [] C ∈ B) : BaseDerivation B C
  /-- Compound derivation tree applying an atomic rule in `B` to subderivations of its premises. -/
  | app {Ps : List (ClosedAtom L)} {C : ClosedAtom L} (h : AtomicRule.mk Ps C ∈ B)
      (subtrees : (i : Fin Ps.length) → BaseDerivation B Ps[i]) : BaseDerivation B C

/-- Atomic derivability from a base `B`: `BaseDerives B C` holds when there exists a
`B`-derivation tree with root `C`. -/
def BaseDerives {L : Language.{u, v}} (B : Base L) (C : ClosedAtom L) : Prop :=
  Nonempty (BaseDerivation B C)

theorem baseDerives_def {L : Language.{u, v}} (B : Base L) (C : ClosedAtom L) :
    BaseDerives B C = Nonempty (BaseDerivation B C) := by rfl

theorem baseDerives_iff {L : Language.{u, v}} {B : Base L} {C : ClosedAtom L} :
    BaseDerives B C ↔ Nonempty (BaseDerivation B C) := by rfl

/-- Applying a premise-free rule in `B` derives its conclusion. -/
theorem BaseDerives.ref {L : Language.{u, v}} {B : Base L} {C : ClosedAtom L}
    (h : AtomicRule.mk [] C ∈ B) : BaseDerives B C :=
  ⟨.ref h⟩

/-- Applying an atomic rule in `B` whose premises are all derivable from `B` derives its
conclusion. -/
theorem BaseDerives.of_rule {L : Language.{u, v}} {B : Base L} {Ps : List (ClosedAtom L)}
    {C : ClosedAtom L} (hr : AtomicRule.mk Ps C ∈ B) (hPs : ∀ A ∈ Ps, BaseDerives B A) :
    BaseDerives B C :=
  ⟨.app hr fun i ↦ Classical.choice (hPs Ps[i] (List.getElem_mem i.isLt))⟩

/-- Induction principle on `BaseDerives B C` along rule applications in `B`. -/
theorem BaseDerives.induct {L : Language.{u, v}} {B : Base L} {P : ClosedAtom L → Prop}
    (step : ∀ {Ps : List (ClosedAtom L)} {C : ClosedAtom L},
      AtomicRule.mk Ps C ∈ B → (∀ A ∈ Ps, P A) → P C)
    {C : ClosedAtom L} (h : BaseDerives B C) : P C := by
  obtain ⟨d⟩ := h
  induction d with
  | ref hr => exact step hr (by intro _ hmem; cases hmem)
  | @app Ps C hr _ ih =>
    refine step hr fun A hA ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
    exact ih ⟨i, hi⟩

/-- Atomic derivability is monotone in the base `B`. -/
theorem BaseDerives.mono {L : Language.{u, v}} {B C : Base L} (hBC : B ⊆ C) {A : ClosedAtom L}
    (h : BaseDerives B A) : BaseDerives C A :=
  h.induct fun hr hPs ↦ .of_rule (hBC hr) hPs

/-- No closed atom is derivable from the empty base. -/
@[simp]
theorem not_baseDerives_empty {L : Language.{u, v}} (A : ClosedAtom L) :
    ¬ BaseDerives (∅ : Base L) A :=
  fun h ↦ h.induct (P := fun _ ↦ False) fun hr _ ↦ hr

/-! ### 2. The Socrates Base and Derivation Example -/

/-- Nullary function symbols for the Socrates example signature (`s` for Socrates). -/
inductive SocratesFunc : ℕ → Type
  /-- The constant symbol `s` denoting Socrates. -/
  | socrates : SocratesFunc 0
  deriving DecidableEq

/-- Predicate symbols for the Socrates example signature (`H` for human, `M` for mortal). -/
inductive SocratesRel : ℕ → Type
  /-- Unary predicate `H(t)` ("`t` is human"). -/
  | human : SocratesRel 1
  /-- Unary predicate `M(t)` ("`t` is mortal"). -/
  | mortal : SocratesRel 1
  deriving DecidableEq

/-- First-order signature for the Socrates example with constant `s` and unary predicates `H, M`. -/
def socratesLang : Language.{0, 0} where
  Functions := SocratesFunc
  Relations := SocratesRel

/-- The closed term `s` denoting Socrates in `socratesLang`. -/
def socratesTerm : socratesLang.Term Empty :=
  Term.func (L := socratesLang) SocratesFunc.socrates Fin.elim0

/-- The closed atomic formula `H(t)` ("`t` is human") for a closed term `t`. -/
def humanAtom (t : socratesLang.Term Empty) : ClosedAtom socratesLang :=
  ⟨Relations.boundedFormula (L := socratesLang) SocratesRel.human ![t.relabel Sum.inl],
    BoundedFormula.IsAtomic.rel (L := socratesLang) SocratesRel.human ![t.relabel Sum.inl]⟩

/-- The closed atomic formula `M(t)` ("`t` is mortal") for a closed term `t`. -/
def mortalAtom (t : socratesLang.Term Empty) : ClosedAtom socratesLang :=
  ⟨Relations.boundedFormula (L := socratesLang) SocratesRel.mortal ![t.relabel Sum.inl],
    BoundedFormula.IsAtomic.rel (L := socratesLang) SocratesRel.mortal ![t.relabel Sum.inl]⟩

/-- The Socrates base encoding the commitments `H(s)` and `H(t) ⊢ M(t)` for closed terms `t`. -/
def socratesBase : Base socratesLang :=
  { r | r = ⟨[], humanAtom socratesTerm⟩ ∨
        ∃ t : socratesLang.Term Empty, r = ⟨[humanAtom t], mortalAtom t⟩ }

/-- Explicit derivation tree of `M(s)` from `socratesBase`. -/
def socratesDerivation : BaseDerivation socratesBase (mortalAtom socratesTerm) :=
  .app (Ps := [humanAtom socratesTerm]) (Or.inr ⟨socratesTerm, rfl⟩) fun ⟨i, hi⟩ ↦ by
    cases i with
    | zero => exact .ref (Or.inl rfl)
    | succ j => simp at hi

/-- `socratesBase` atomically derives `M(s)`, whereas the empty base does not. -/
theorem baseDerives_mortalSocrates :
    BaseDerives socratesBase (mortalAtom socratesTerm) ∧
      ¬ BaseDerives (∅ : Base socratesLang) (mortalAtom socratesTerm) :=
  ⟨⟨socratesDerivation⟩, not_baseDerives_empty _⟩

/-! ### 3. Compositional Support, Monotonicity, and Classical Double Negation -/

private def fmlaComplexity {L : Language.{u, v}} : ∀ {k : ℕ}, L.BoundedFormula Empty k → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => fmlaComplexity φ + fmlaComplexity ψ + 1
  | _, .all φ => fmlaComplexity φ + 1

private lemma fmlaComplexity_substBound {L : Language.{u, v}} {n m : ℕ}
    (φ : L.BoundedFormula Empty n) (σ : Fin n → L.Term (Empty ⊕ Fin m)) :
    fmlaComplexity (φ.substBound σ) = fmlaComplexity φ := by
  induction φ generalizing m with
  | falsum | equal _ _ | rel _ _ => rfl
  | imp φ ψ ih₁ ih₂ =>
    change fmlaComplexity (φ.substBound σ) + fmlaComplexity (ψ.substBound σ) + 1 =
      fmlaComplexity φ + fmlaComplexity ψ + 1
    rw [ih₁, ih₂]
  | all φ ih =>
    change fmlaComplexity (φ.substBound _) + 1 = fmlaComplexity φ + 1
    rw [ih]

private lemma fmlaComplexity_substClosed {L : Language.{u, v}} (φ : L.BoundedFormula Empty 1)
    (t : L.Term Empty) :
    fmlaComplexity (substClosed φ t) = fmlaComplexity φ := by
  rw [substClosed_def, BoundedFormula.substLast_def, fmlaComplexity_substBound]

/-- Compositional support relation `Supports B φ` (`⊩_B φ`) of a closed sentence `φ : L.Sentence`
in a base `B : Base L`. -/
def Supports {L : Language.{u, v}} (B : Base L) : L.Sentence → Prop
  | .falsum => ∀ A : ClosedAtom L, BaseDerives B A
  | .equal t₁ t₂ => BaseDerives B ⟨t₁ =' t₂, .equal t₁ t₂⟩
  | .rel R ts => BaseDerives B ⟨BoundedFormula.rel R ts, .rel R ts⟩
  | .imp φ ψ => ∀ ⦃C : Base L⦄, B ⊆ C → Supports C φ → Supports C ψ
  | .all φ => ∀ t : L.Term Empty, Supports B (substClosed φ t)
termination_by φ => fmlaComplexity φ
decreasing_by
  · simp only [fmlaComplexity]; omega
  · simp only [fmlaComplexity]; omega
  · simp only [fmlaComplexity, fmlaComplexity_substClosed]; omega

/-- Hypothetical support `SetSupports B Δ φ` (`Δ ⊩_B φ`): every base extension `C ⊇ B` supporting
all sentences in `Δ` also supports `φ`. -/
def SetSupports {L : Language.{u, v}} (B : Base L) (Δ : L.Theory) (φ : L.Sentence) : Prop :=
  ∀ ⦃C : Base L⦄, B ⊆ C → (∀ ψ ∈ Δ, Supports C ψ) → Supports C φ

theorem setSupports_def {L : Language.{u, v}} (B : Base L) (Δ : L.Theory) (φ : L.Sentence) :
    SetSupports B Δ φ = (∀ ⦃C : Base L⦄, B ⊆ C → (∀ ψ ∈ Δ, Supports C ψ) → Supports C φ) := by
  rfl

/-- Clause `(Inf)`: hypothetical support in a base `B` quantifies over all extensions `C ⊇ B`. -/
@[simp, grind =]
theorem setSupports_iff {L : Language.{u, v}} {B : Base L} {Δ : L.Theory} {φ : L.Sentence} :
    SetSupports B Δ φ ↔ ∀ ⦃C : Base L⦄, B ⊆ C → (∀ ψ ∈ Δ, Supports C ψ) → Supports C φ := by
  rfl

/-- Clause `(⊥)` in terms of `BaseDerives`: `B` supports `⊥` iff `B` derives every closed atom. -/
@[simp, grind =]
theorem supports_bot_iff {L : Language.{u, v}} {B : Base L} :
    Supports B (⊥ : L.Sentence) ↔ ∀ A : ClosedAtom L, BaseDerives B A := by
  change Supports B BoundedFormula.falsum ↔ _
  rw [Supports]

@[simp, grind =]
theorem supports_equal_iff {L : Language.{u, v}} {B : Base L}
    {t₁ t₂ : L.Term (Empty ⊕ Fin 0)} :
    Supports B (t₁ =' t₂) ↔ BaseDerives B ⟨t₁ =' t₂, .equal t₁ t₂⟩ := by
  change Supports B (BoundedFormula.equal t₁ t₂) ↔ _
  rw [Supports]

@[simp, grind =]
theorem supports_rel_iff {L : Language.{u, v}} {B : Base L} {n : ℕ}
    {R : L.Relations n} {ts : Fin n → L.Term (Empty ⊕ Fin 0)} :
    Supports B (BoundedFormula.rel R ts) ↔
      BaseDerives B ⟨BoundedFormula.rel R ts, .rel R ts⟩ := by
  rw [Supports]

/-- Clause `(At)`: a closed atomic sentence `A` is supported in `B` iff `BaseDerives B A`. -/
@[simp, grind =]
theorem supports_atomic_iff {L : Language.{u, v}} {B : Base L} {A : ClosedAtom L} :
    Supports B A.1 ↔ BaseDerives B A := by
  rcases A with ⟨φ, hφ⟩
  cases hφ with
  | equal t₁ t₂ => exact supports_equal_iff
  | rel R ts => exact supports_rel_iff

/-- Clause `(⊥)` in terms of `Supports`: `B` supports `⊥` iff `B` supports every closed atom. -/
theorem supports_bot_iff_forall_atom {L : Language.{u, v}} {B : Base L} :
    Supports B (⊥ : L.Sentence) ↔ ∀ A : ClosedAtom L, Supports B A.1 := by
  simp only [supports_bot_iff, supports_atomic_iff]

/-- Direct unfolding of implication support `Supports B (φ ⟹ ψ)`. -/
theorem supports_imp_iff_forall {L : Language.{u, v}} {B : Base L} {φ ψ : L.Sentence} :
    Supports B (φ ⟹ ψ) ↔ ∀ ⦃C : Base L⦄, B ⊆ C → Supports C φ → Supports C ψ := by
  rw [Supports]

/-- Clause `(→)`: `B` supports `φ ⟹ ψ` iff `{φ}` supports `ψ` in `B`. -/
@[simp, grind =]
theorem supports_imp_iff {L : Language.{u, v}} {B : Base L} {φ ψ : L.Sentence} :
    Supports B (φ ⟹ ψ) ↔ SetSupports B {φ} ψ := by
  rw [supports_imp_iff_forall, setSupports_iff]
  simp only [Set.mem_singleton_iff, forall_eq]

/-- Unfolding of negation support `Supports B (∼φ)`. -/
theorem supports_not_iff_forall {L : Language.{u, v}} {B : Base L} {φ : L.Sentence} :
    Supports B (∼φ) ↔ ∀ ⦃C : Base L⦄, B ⊆ C → Supports C φ → Supports C (⊥ : L.Sentence) :=
  supports_imp_iff_forall

/-- Clause `(∀)`: `B` supports `∀' φ` iff `B` supports `substClosed φ t` for every closed term
`t : L.Term Empty`. -/
@[simp, grind =]
theorem supports_all_iff {L : Language.{u, v}} {B : Base L}
    {φ : L.BoundedFormula Empty 1} :
    Supports B (∀' φ) ↔ ∀ t : L.Term Empty, Supports B (substClosed φ t) := by
  rw [Supports]

/-- Equivalent `(∀)` characterization over `L.Term (Empty ⊕ Fin 0)` via `substLast`. -/
theorem supports_all_iff_substLast {L : Language.{u, v}} {B : Base L}
    {φ : L.BoundedFormula Empty 1} :
    Supports B (∀' φ) ↔ ∀ t : L.Term (Empty ⊕ Fin 0), Supports B (φ.substLast t) := by
  rw [supports_all_iff]
  refine ⟨fun h t ↦ ?_, fun h t ↦ h (t.relabel Sum.inl)⟩
  have ht := h ((closedTermEquiv L).symm t)
  rw [substClosed_def, ← closedTermEquiv_apply, Equiv.apply_symm_apply] at ht
  exact ht

/-- Modus ponens for `Supports` in the same base `B`. -/
theorem Supports.mp {L : Language.{u, v}} {B : Base L} {φ ψ : L.Sentence}
    (himp : Supports B (φ ⟹ ψ)) (hφ : Supports B φ) : Supports B ψ :=
  (supports_imp_iff_forall.mp himp) Set.Subset.rfl hφ

/-- Monotonicity (persistence) of `Supports` under base inclusion `B ⊆ C`. -/
theorem Supports.mono {L : Language.{u, v}} {B C : Base L} (hBC : B ⊆ C) {φ : L.Sentence}
    (h : Supports B φ) : Supports C φ := by
  have hgen : ∀ n : ℕ, ∀ ψ : L.Sentence, fmlaComplexity ψ = n →
      ∀ {B C : Base L}, B ⊆ C → Supports B ψ → Supports C ψ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ψ hn B C hBC hψ
      cases ψ with
      | falsum =>
        change Supports B ⊥ at hψ; change Supports C ⊥
        rw [supports_bot_iff] at hψ ⊢
        exact fun A ↦ (hψ A).mono hBC
      | equal t₁ t₂ =>
        change Supports B (t₁ =' t₂) at hψ; change Supports C (t₁ =' t₂)
        exact supports_equal_iff.mpr ((supports_equal_iff.mp hψ).mono hBC)
      | rel R ts => exact supports_rel_iff.mpr ((supports_rel_iff.mp hψ).mono hBC)
      | imp φ₁ φ₂ =>
        change Supports B (φ₁ ⟹ φ₂) at hψ
        rw [supports_imp_iff_forall] at hψ ⊢
        exact fun D hCD h₁ ↦ hψ (hBC.trans hCD) h₁
      | all φ₀ =>
        change Supports B (∀' φ₀) at hψ
        rw [supports_all_iff] at hψ ⊢
        intro t
        refine ih (fmlaComplexity (substClosed φ₀ t)) ?_ (substClosed φ₀ t) rfl hBC (hψ t)
        rw [← hn, fmlaComplexity_substClosed]; simp only [fmlaComplexity]; omega
  exact hgen (fmlaComplexity φ) φ rfl hBC h

/-- Ex falso quodlibet for `Supports`: an inconsistent base supports every sentence. -/
theorem Supports.of_bot {L : Language.{u, v}} {B : Base L} (hbot : Supports B (⊥ : L.Sentence))
    (φ : L.Sentence) : Supports B φ := by
  have hgen : ∀ n : ℕ, ∀ ψ : L.Sentence, fmlaComplexity ψ = n →
      ∀ {B : Base L}, Supports B (⊥ : L.Sentence) → Supports B ψ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ψ hn B hB
      cases ψ with
      | falsum => exact hB
      | equal t₁ t₂ =>
        change Supports B (t₁ =' t₂)
        exact supports_equal_iff.mpr (supports_bot_iff.mp hB ⟨t₁ =' t₂, .equal t₁ t₂⟩)
      | rel R ts =>
        exact supports_rel_iff.mpr (supports_bot_iff.mp hB ⟨BoundedFormula.rel R ts, .rel R ts⟩)
      | imp φ₁ φ₂ =>
        rw [supports_imp_iff_forall]
        exact fun C hBC _ ↦ ih (fmlaComplexity φ₂)
          (by rw [← hn]; simp only [fmlaComplexity]; omega) φ₂ rfl (hB.mono hBC)
      | all φ₀ =>
        rw [supports_all_iff]
        intro t
        refine ih (fmlaComplexity (substClosed φ₀ t)) ?_ (substClosed φ₀ t) rfl hB
        rw [← hn, fmlaComplexity_substClosed]; simp only [fmlaComplexity]; omega
  exact hgen (fmlaComplexity φ) φ rfl hbot

private lemma supports_atom_of_not_not {L : Language.{u, v}} {B : Base L} {A : ClosedAtom L}
    (h : Supports B (∼∼A.1)) : Supports B A.1 := by
  let D : Base L := B ∪ { r | ∃ X : ClosedAtom L, r = ⟨[A], X⟩ }
  have hnotA : Supports D (∼A.1) := by
    rw [supports_not_iff_forall]
    intro E hDE hEA
    rw [supports_bot_iff]
    intro X
    exact BaseDerives.of_rule (hDE (Or.inr ⟨X, rfl⟩)) fun Y hY ↦ by
      rw [List.mem_singleton] at hY; subst hY; exact supports_atomic_iff.mp hEA
  have hDA : BaseDerives D A :=
    supports_bot_iff.mp ((supports_not_iff_forall.mp h) Set.subset_union_left hnotA) A
  have key : ∀ {X : ClosedAtom L}, BaseDerives D X → BaseDerives B X ∨ BaseDerives B A := by
    intro X hDX
    refine BaseDerives.induct (P := fun Y ↦ BaseDerives B Y ∨ BaseDerives B A)
      (fun {Ps C} hr ih ↦ ?_) hDX
    rcases hr with hrB | ⟨Y, hEq⟩
    · by_cases hall : ∀ P ∈ Ps, BaseDerives B P
      · exact Or.inl (.of_rule hrB hall)
      · push Not at hall
        obtain ⟨P, hP, hnBP⟩ := hall
        exact Or.inr ((ih P hP).resolve_left hnBP)
    · injection hEq with hPs _; subst hPs
      rcases ih A (by simp) with hBA | hBA <;> exact Or.inr hBA
  rcases key hDA with hBA | hBA <;> exact supports_atomic_iff.mpr hBA

/-- Classical double-negation elimination holds in every base `B` via Sandqvist's atomic rule
extension argument and structural induction on formula complexity. -/
theorem Supports.of_not_not {L : Language.{u, v}} {B : Base L} {φ : L.Sentence}
    (h : Supports B (∼∼φ)) : Supports B φ := by
  have hgen : ∀ n : ℕ, ∀ ψ : L.Sentence, fmlaComplexity ψ = n →
      ∀ {B : Base L}, Supports B (∼∼ψ) → Supports B ψ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ψ hn B hψ
      cases ψ with
      | falsum =>
        change Supports B (∼∼⊥) at hψ; change Supports B ⊥
        refine (supports_not_iff_forall.mp hψ) Set.Subset.rfl ?_
        rw [supports_not_iff_forall]; exact fun _ _ hbot ↦ hbot
      | equal t₁ t₂ => exact supports_atom_of_not_not (A := ⟨t₁ =' t₂, .equal t₁ t₂⟩) hψ
      | rel R ts => exact supports_atom_of_not_not (A := ⟨BoundedFormula.rel R ts, .rel R ts⟩) hψ
      | imp φ₁ φ₂ =>
        change Supports B (∼∼(φ₁ ⟹ φ₂)) at hψ
        rw [supports_imp_iff_forall]
        intro C hBC hφ₁
        refine ih (fmlaComplexity φ₂)
          (by rw [← hn]; simp only [fmlaComplexity]; omega) φ₂ rfl ?_
        rw [supports_not_iff_forall]
        intro D hCD hnot₂
        refine (supports_not_iff_forall.mp hψ) (hBC.trans hCD) ?_
        rw [supports_not_iff_forall]
        exact fun E hDE himp ↦ (supports_not_iff_forall.mp hnot₂) hDE
          (himp.mp (hφ₁.mono (hCD.trans hDE)))
      | all φ₀ =>
        change Supports B (∼∼(∀' φ₀)) at hψ
        rw [supports_all_iff]
        intro t
        refine ih (fmlaComplexity (substClosed φ₀ t)) ?_ (substClosed φ₀ t) rfl ?_
        · rw [← hn, fmlaComplexity_substClosed]; simp only [fmlaComplexity]; omega
        · rw [supports_not_iff_forall]
          intro C hBC hnotInst
          refine (supports_not_iff_forall.mp hψ) hBC ?_
          rw [supports_not_iff_forall]
          exact fun D hCD hall ↦
            (supports_not_iff_forall.mp hnotInst) hCD ((supports_all_iff.mp hall) t)
  exact hgen (fmlaComplexity φ) φ rfl h

/-- Double-negation equivalence in every base `B`. -/
@[simp, grind =]
theorem supports_not_not_iff {L : Language.{u, v}} {B : Base L} {φ : L.Sentence} :
    Supports B (∼∼φ) ↔ Supports B φ :=
  ⟨Supports.of_not_not, fun h ↦ supports_not_iff_forall.mpr fun _ hBC hnot ↦
    (supports_not_iff_forall.mp hnot) Set.Subset.rfl (h.mono hBC)⟩

/-- Clause `(∧)`: `B` supports `φ ⊓ ψ` iff `B` supports `φ` and `B` supports `ψ`. -/
@[simp, grind =]
theorem supports_inf_iff {L : Language.{u, v}} {B : Base L} {φ ψ : L.Sentence} :
    Supports B (φ ⊓ ψ) ↔ Supports B φ ∧ Supports B ψ := by
  change Supports B (∼(φ ⟹ ∼ψ)) ↔ _
  refine ⟨fun h ↦ ⟨Supports.of_not_not ?_, Supports.of_not_not ?_⟩, fun ⟨hφ, hψ⟩ ↦ ?_⟩
  · rw [supports_not_iff_forall]
    intro C hBC hnφ
    refine (supports_not_iff_forall.mp h) hBC (supports_imp_iff_forall.mpr fun D hCD hφD ↦
      Supports.of_bot ((supports_not_iff_forall.mp hnφ) hCD hφD) (∼ψ))
  · rw [supports_not_iff_forall]
    intro C hBC hnψ
    exact (supports_not_iff_forall.mp h) hBC (supports_imp_iff_forall.mpr fun _ hCD _ ↦
      hnψ.mono hCD)
  · rw [supports_not_iff_forall]
    exact fun C hBC himp ↦
      (supports_not_iff_forall.mp (himp.mp (hφ.mono hBC))) Set.Subset.rfl (hψ.mono hBC)

/-- Support of `⊤` holds unconditionally in every base `B`. -/
@[simp]
theorem supports_top {L : Language.{u, v}} (B : Base L) : Supports B (⊤ : L.Sentence) := by
  change Supports B (∼⊥)
  exact supports_not_iff_forall.mpr fun _ _ hbot ↦ hbot

/-- Equivalence between the disjunction abbreviation `∼(∼φ ⊓ ∼ψ)` and `φ ⊔ ψ` (`∼φ ⟹ ψ`) in
every base `B`. -/
theorem supports_orAbbrev_iff_sup {L : Language.{u, v}} (B : Base L) (φ ψ : L.Sentence) :
    Supports B (∼(∼φ ⊓ ∼ψ)) ↔ Supports B (φ ⊔ ψ) := by
  change Supports B (∼(∼φ ⊓ ∼ψ)) ↔ Supports B (∼φ ⟹ ψ)
  rw [supports_not_iff_forall, supports_imp_iff_forall]
  refine ⟨fun h C hBC hnφ ↦ Supports.of_not_not ?_, fun h C hBC hconj ↦ ?_⟩
  · exact supports_not_iff_forall.mpr fun D hCD hnψ ↦
      h (hBC.trans hCD) (supports_inf_iff.mpr ⟨hnφ.mono hCD, hnψ⟩)
  · obtain ⟨hnφ, hnψ⟩ := supports_inf_iff.mp hconj
    exact (supports_not_iff_forall.mp hnψ) Set.Subset.rfl (h hBC hnφ)

/-! ### 4. Semantic Consequence (Validity) -/

/-- Proof-theoretic semantic validity `Valid Γ φ` (`Γ ⊩ φ`): `φ` is hypothetically supported by
`Γ` in the empty base `∅`. -/
def Valid {L : Language.{u, v}} (Γ : L.Theory) (φ : L.Sentence) : Prop :=
  SetSupports (∅ : Base L) Γ φ

theorem valid_def {L : Language.{u, v}} (Γ : L.Theory) (φ : L.Sentence) :
    Valid Γ φ = SetSupports (∅ : Base L) Γ φ := by rfl

@[simp, grind =]
theorem valid_iff {L : Language.{u, v}} {Γ : L.Theory} {φ : L.Sentence} :
    Valid Γ φ ↔ ∀ B : Base L, (∀ ψ ∈ Γ, Supports B ψ) → Supports B φ := by
  rw [valid_def, setSupports_iff]
  exact ⟨fun h B hΓ ↦ h (Set.empty_subset B) hΓ, fun h C _ hΓ ↦ h C hΓ⟩

/-- Equivalence of empty-base validity with Tarski-style quantification over all bases. -/
theorem valid_iff_forall_base {L : Language.{u, v}} (Γ : L.Theory) (φ : L.Sentence) :
    Valid Γ φ ↔ ∀ B : Base L, SetSupports B Γ φ :=
  ⟨fun h _ ↦ setSupports_iff.mpr fun C _ hΓ ↦ valid_iff.mp h C hΓ, fun h ↦ h ∅⟩

/-- Non-compactness witness: the set `Ω` of all closed atomic sentences validates `⊥`. -/
theorem valid_allAtoms_bot (L : Language.{u, v}) :
    Valid { φ : L.Sentence | φ.IsAtomic } (⊥ : L.Sentence) :=
  valid_iff.mpr fun _ hΩ ↦ supports_bot_iff_forall_atom.mpr fun A ↦ hΩ A.1 A.2

/-! ### 5. Maxiconsistent Bases and Maxiconsistent Extensions -/

/-- A base `B` is consistent when it does not support `⊥`. -/
def IsBaseConsistent {L : Language.{u, v}} (B : Base L) : Prop :=
  ¬ Supports B (⊥ : L.Sentence)

theorem isBaseConsistent_def {L : Language.{u, v}} (B : Base L) :
    IsBaseConsistent B = ¬ Supports B (⊥ : L.Sentence) := by rfl

@[simp, grind =]
theorem isBaseConsistent_iff {L : Language.{u, v}} {B : Base L} :
    IsBaseConsistent B ↔ ¬ Supports B (⊥ : L.Sentence) := by rfl

/-- A base `B` is maxiconsistent when it is consistent and every proper extension of `B` is
inconsistent. -/
def IsMaxiconsistent {L : Language.{u, v}} (B : Base L) : Prop :=
  IsBaseConsistent B ∧ ∀ ⦃C : Base L⦄, B ⊆ C → C = B ∨ ¬ IsBaseConsistent C

theorem isMaxiconsistent_def {L : Language.{u, v}} (B : Base L) :
    IsMaxiconsistent B =
      (IsBaseConsistent B ∧ ∀ ⦃C : Base L⦄, B ⊆ C → C = B ∨ ¬ IsBaseConsistent C) := by rfl

@[simp, grind =]
theorem isMaxiconsistent_iff {L : Language.{u, v}} {B : Base L} :
    IsMaxiconsistent B ↔
      IsBaseConsistent B ∧ ∀ ⦃C : Base L⦄, B ⊆ C → C = B ∨ ¬ IsBaseConsistent C := by rfl

/-- Auxiliary equivalence `(*)`: in a maxiconsistent base `B`, `Supports B φ` iff
`¬ Supports B (∼φ)`. -/
theorem IsMaxiconsistent.supports_iff_not_supports_not {L : Language.{u, v}} {B : Base L}
    (hB : IsMaxiconsistent B) (φ : L.Sentence) :
    Supports B φ ↔ ¬ Supports B (∼φ) := by
  refine ⟨fun hφ hnφ ↦ hB.1 (hnφ.mp hφ), fun hnφ ↦ ?_⟩
  rw [supports_not_iff_forall] at hnφ; push Not at hnφ
  obtain ⟨C, hBC, hCφ, hCcons⟩ := hnφ
  rcases hB.2 hBC with rfl | hCinc
  · exact hCφ
  · exact absurd hCcons hCinc

/-- Negation clause for a maxiconsistent base `B`: `Supports B (∼φ) ↔ ¬ Supports B φ`. -/
theorem IsMaxiconsistent.supports_not_iff {L : Language.{u, v}} {B : Base L}
    (hB : IsMaxiconsistent B) (φ : L.Sentence) :
    Supports B (∼φ) ↔ ¬ Supports B φ :=
  ⟨fun hnφ hφ ↦ hB.1 (hnφ.mp hφ),
    fun hnφ ↦ by_contra fun hnn ↦ hnφ ((hB.supports_iff_not_supports_not φ).mpr hnn)⟩

/-- Implication clause for a maxiconsistent base `B`:
`Supports B (φ ⟹ ψ) ↔ (Supports B φ → Supports B ψ)`. -/
theorem IsMaxiconsistent.supports_imp_iff_imp {L : Language.{u, v}} {B : Base L}
    (hB : IsMaxiconsistent B) (φ ψ : L.Sentence) :
    Supports B (φ ⟹ ψ) ↔ (Supports B φ → Supports B ψ) := by
  refine ⟨fun himp hφ ↦ himp.mp hφ, fun h ↦ supports_imp_iff_forall.mpr fun C hBC hCφ ↦ ?_⟩
  rcases hB.2 hBC with rfl | hCinc
  · exact h hCφ
  · rw [isBaseConsistent_iff, not_not] at hCinc
    exact Supports.of_bot hCinc ψ

/-- Disjunction clause for `φ ⊔ ψ` in a maxiconsistent base `B`. -/
theorem IsMaxiconsistent.supports_sup_iff {L : Language.{u, v}} {B : Base L}
    (hB : IsMaxiconsistent B) (φ ψ : L.Sentence) :
    Supports B (φ ⊔ ψ) ↔ Supports B φ ∨ Supports B ψ := by
  change Supports B (∼φ ⟹ ψ) ↔ _
  rw [hB.supports_imp_iff_imp, hB.supports_not_iff]; tauto

/-- Disjunction clause for the paper's abbreviation `∼(∼φ ⊓ ∼ψ)` in a maxiconsistent base `B`. -/
theorem IsMaxiconsistent.supports_orAbbrev_iff {L : Language.{u, v}} {B : Base L}
    (hB : IsMaxiconsistent B) (φ ψ : L.Sentence) :
    Supports B (∼(∼φ ⊓ ∼ψ)) ↔ Supports B φ ∨ Supports B ψ := by
  rw [supports_orAbbrev_iff_sup, hB.supports_sup_iff]

/-- Existential quantification clause in a maxiconsistent base `B`:
`Supports B (∃' φ) ↔ ∃ t : L.Term Empty, Supports B (substClosed φ t)`. -/
theorem IsMaxiconsistent.supports_ex_iff {L : Language.{u, v}} {B : Base L}
    (hB : IsMaxiconsistent B) (φ : L.BoundedFormula Empty 1) :
    Supports B (∃' φ) ↔ ∃ t : L.Term Empty, Supports B (substClosed φ t) := by
  change Supports B (∼(∀' ∼φ)) ↔ _
  rw [hB.supports_not_iff, supports_all_iff]; push Not
  refine exists_congr fun t ↦ ?_
  rw [substClosed_not, ← (hB.supports_iff_not_supports_not (substClosed φ t))]

/-- Equivalent existential clause over `L.Term (Empty ⊕ Fin 0)` via `substLast`. -/
theorem IsMaxiconsistent.supports_ex_iff_substLast {L : Language.{u, v}} {B : Base L}
    (hB : IsMaxiconsistent B) (φ : L.BoundedFormula Empty 1) :
    Supports B (∃' φ) ↔ ∃ t : L.Term (Empty ⊕ Fin 0), Supports B (φ.substLast t) := by
  rw [hB.supports_ex_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t.relabel Sum.inl, ht⟩, fun ⟨t, ht⟩ ↦ ⟨(closedTermEquiv L).symm t, ?_⟩⟩
  rw [substClosed_def, ← closedTermEquiv_apply, Equiv.apply_symm_apply]; exact ht

/-- The base of all atomic rules preserving an atomic truth valuation `v : ClosedAtom L → Prop`. -/
def valuationBase {L : Language.{u, v}} (v : ClosedAtom L → Prop) : Base L :=
  { r | (∀ A ∈ r.premises, v A) → v r.conclusion }

theorem mem_valuationBase_iff {L : Language.{u, v}} {v : ClosedAtom L → Prop}
    {r : AtomicRule L} :
    r ∈ valuationBase v ↔ ((∀ A ∈ r.premises, v A) → v r.conclusion) := by rfl

/-- `valuationBase v` atomically derives `A` iff `v A` holds. -/
@[simp, grind =]
theorem baseDerives_valuationBase_iff {L : Language.{u, v}} {v : ClosedAtom L → Prop}
    {A : ClosedAtom L} :
    BaseDerives (valuationBase v) A ↔ v A :=
  ⟨fun h ↦ BaseDerives.induct (P := v)
      (fun {Ps C} hr ih ↦ (mem_valuationBase_iff (r := ⟨Ps, C⟩)).mp hr ih) h,
    fun hv ↦ .ref (mem_valuationBase_iff.mpr fun _ ↦ hv)⟩

/-- `valuationBase v` is maxiconsistent whenever `v` refutes at least one closed atom. -/
theorem isMaxiconsistent_valuationBase {L : Language.{u, v}} {v : ClosedAtom L → Prop}
    (hrefute : ∃ A₀ : ClosedAtom L, ¬ v A₀) :
    IsMaxiconsistent (valuationBase v) := by
  obtain ⟨A₀, hA₀⟩ := hrefute
  refine ⟨?_, fun C hsub ↦ ?_⟩
  · rw [isBaseConsistent_iff, supports_bot_iff]
    exact fun hall ↦ hA₀ (baseDerives_valuationBase_iff.mp (hall A₀))
  · by_cases hEq : C = valuationBase v
    · exact Or.inl hEq
    · right
      rw [isBaseConsistent_iff, not_not, supports_bot_iff]
      have hex : ∃ r ∈ C, r ∉ valuationBase v := by
        by_contra hno; push Not at hno; exact hEq (Set.Subset.antisymm hno hsub)
      obtain ⟨⟨Ps, B₀⟩, hrC, hrnot⟩ := hex
      rw [mem_valuationBase_iff] at hrnot; push Not at hrnot
      obtain ⟨hPs, hnB₀⟩ := hrnot
      have hCB₀ : BaseDerives C B₀ := .of_rule hrC fun P hP ↦
        (BaseDerives.ref (B := valuationBase v) (C := P)
          (mem_valuationBase_iff.mpr fun _ ↦ hPs P hP)).mono hsub
      intro D
      have hruleD : AtomicRule.mk [B₀] D ∈ C := hsub (mem_valuationBase_iff.mpr fun hall ↦
        absurd (hall B₀ (by simp)) hnB₀)
      exact .of_rule hruleD fun P hP ↦ by
        rw [List.mem_singleton] at hP; subst hP; exact hCB₀

/-- Canonical maxiconsistent closure of a consistent base `B`, preserving its atomic theorems. -/
def maxiconsistentClosure {L : Language.{u, v}} (B : Base L) : Base L :=
  valuationBase (BaseDerives B)

theorem subset_maxiconsistentClosure {L : Language.{u, v}} (B : Base L) :
    B ⊆ maxiconsistentClosure B :=
  fun _ hr ↦ mem_valuationBase_iff.mpr fun hPs ↦ .of_rule hr hPs

@[simp, grind =]
theorem baseDerives_maxiconsistentClosure_iff {L : Language.{u, v}} {B : Base L}
    {A : ClosedAtom L} :
    BaseDerives (maxiconsistentClosure B) A ↔ BaseDerives B A :=
  baseDerives_valuationBase_iff

theorem IsBaseConsistent.isMaxiconsistent_maxiconsistentClosure {L : Language.{u, v}} {B : Base L}
    (hB : IsBaseConsistent B) : IsMaxiconsistent (maxiconsistentClosure B) := by
  rw [isBaseConsistent_iff, supports_bot_iff] at hB; push Not at hB
  exact isMaxiconsistent_valuationBase hB

/-- Maxiconsistent base extension: if `¬ Supports B φ`, then `B` extends to a maxiconsistent base
`BStar ⊇ B` such that `¬ Supports BStar φ`. -/
theorem exists_isMaxiconsistent_superset_not_supports {L : Language.{u, v}} {B : Base L}
    {φ : L.Sentence} (h : ¬ Supports B φ) :
    ∃ BStar : Base L, B ⊆ BStar ∧ IsMaxiconsistent BStar ∧ ¬ Supports BStar φ := by
  have hgen : ∀ n : ℕ, ∀ ψ : L.Sentence, fmlaComplexity ψ = n →
      ∀ {B : Base L}, ¬ Supports B ψ →
        ∃ BStar : Base L, B ⊆ BStar ∧ IsMaxiconsistent BStar ∧ ¬ Supports BStar ψ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ψ hn B hBψ
      cases ψ with
      | falsum =>
        have hcons : IsBaseConsistent B := hBψ
        exact ⟨maxiconsistentClosure B, subset_maxiconsistentClosure B,
          hcons.isMaxiconsistent_maxiconsistentClosure,
          hcons.isMaxiconsistent_maxiconsistentClosure.1⟩
      | equal t₁ t₂ =>
        change ¬ Supports B (t₁ =' t₂) at hBψ
        have hcons : IsBaseConsistent B := fun hbot ↦ hBψ (Supports.of_bot hbot _)
        refine ⟨maxiconsistentClosure B, subset_maxiconsistentClosure B,
          hcons.isMaxiconsistent_maxiconsistentClosure, ?_⟩
        change ¬ Supports (maxiconsistentClosure B) (t₁ =' t₂)
        rw [supports_equal_iff, baseDerives_maxiconsistentClosure_iff, ← supports_equal_iff]
        exact hBψ
      | rel R ts =>
        have hcons : IsBaseConsistent B := fun hbot ↦ hBψ (Supports.of_bot hbot _)
        refine ⟨maxiconsistentClosure B, subset_maxiconsistentClosure B,
          hcons.isMaxiconsistent_maxiconsistentClosure, ?_⟩
        rw [supports_rel_iff, baseDerives_maxiconsistentClosure_iff, ← supports_rel_iff]
        exact hBψ
      | imp φ₁ φ₂ =>
        change ¬ Supports B (φ₁ ⟹ φ₂) at hBψ
        rw [supports_imp_iff_forall] at hBψ; push Not at hBψ
        obtain ⟨C, hBC, hC₁, hnC₂⟩ := hBψ
        obtain ⟨BStar, hCBStar, hmax, hn₂⟩ := ih (fmlaComplexity φ₂)
          (by rw [← hn]; simp only [fmlaComplexity]; omega) φ₂ rfl hnC₂
        exact ⟨BStar, hBC.trans hCBStar, hmax, fun himp ↦ hn₂ (himp.mp (hC₁.mono hCBStar))⟩
      | all φ₀ =>
        change ¬ Supports B (∀' φ₀) at hBψ
        rw [supports_all_iff] at hBψ; push Not at hBψ
        obtain ⟨t, hnt⟩ := hBψ
        obtain ⟨BStar, hBBStar, hmax, hnInst⟩ := ih (fmlaComplexity (substClosed φ₀ t))
          (by rw [← hn, fmlaComplexity_substClosed]; simp only [fmlaComplexity]; omega)
          (substClosed φ₀ t) rfl hnt
        exact ⟨BStar, hBBStar, hmax, fun hall ↦ hnInst ((supports_all_iff.mp hall) t)⟩
  exact hgen (fmlaComplexity φ) φ rfl h

/-- Support in a base `B` is equivalent to support in every maxiconsistent extension of `B`. -/
theorem supports_iff_forall_isMaxiconsistent {L : Language.{u, v}} (B : Base L) (φ : L.Sentence) :
    Supports B φ ↔ ∀ ⦃BStar : Base L⦄, B ⊆ BStar → IsMaxiconsistent BStar → Supports BStar φ := by
  refine ⟨fun h BStar hsub _ ↦ h.mono hsub, fun h ↦ ?_⟩
  by_contra hn
  obtain ⟨BStar, hsub, hmax, hnStar⟩ := exists_isMaxiconsistent_superset_not_supports hn
  exact hnStar (h hsub hmax)

end Papers.arxiv_2603_09900
