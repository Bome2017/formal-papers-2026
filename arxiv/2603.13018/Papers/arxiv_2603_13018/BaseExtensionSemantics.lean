module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, "Support is
   Search", arXiv:2603.13018 (v2), https://arxiv.org/abs/2603.13018. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13018.OperationalStructural
public import PaperLib.Logic.Intuitionistic.Lindenbaum

/-!
# Base-Extension Semantics

Atomic bases `Base At`, support semantics `Supports B φ` and `SupportsCtx B Γ φ`, base
derivability `BaseDerives B S p`, the foundational remark on falsum (`rem:foundational`),
monotonicity (`prop:mono`), atomic adequacy over finite atom sets (`prop:cons`) together with
an infinite-set sharpness witness, elimination-form characterizations (`lem:elim`, `cor:elim`),
and soundness for intuitionistic provability. Sandqvist's completeness theorem (`thm:Sandqvist`)
is formalized in `Papers.«arxiv-2603.13018».SandqvistCompleteness` (`SandqvistCompleteness.lean`).

## Main declarations

- `Papers.«arxiv-2603.13018».Base`: finite sets of closed definite clauses with extension order
  `PartialOrder (Base At)` and empty base `OrderBot (Base At)`.
- `Papers.«arxiv-2603.13018».Supports`, `Papers.«arxiv-2603.13018».SupportsCtx`,
  `Papers.«arxiv-2603.13018».BaseDerives`: support relation (`def:support`, `fig:support`) and
  base derivability.
- `Papers.«arxiv-2603.13018».supportsCtx_apply`: contextual support application at a base.
- `Papers.«arxiv-2603.13018».supports_bot_iff_exists_fresh`,
  `Papers.«arxiv-2603.13018».supports_bot_iff_exists_fresh_search`: arbitrary-atom characterization
  of falsum support (`rem:foundational`).
- `Papers.«arxiv-2603.13018».supports_mono`, `Papers.«arxiv-2603.13018».supportsCtx_mono`:
  base-extension monotonicity (`prop:mono`).
- `Papers.«arxiv-2603.13018».supportsCtx_atom_iff_baseDerives_of_finite`,
  `Papers.«arxiv-2603.13018».supportsCtx_atom_iff_searchDerives_of_finite`,
  `Papers.«arxiv-2603.13018».not_supportsCtx_atom_iff_baseDerives_infinite`:
  atomic adequacy for finite atom sets (`prop:cons`) and infinite-set sharpness witness.
- `Papers.«arxiv-2603.13018».supports_iff_elim`, `Papers.«arxiv-2603.13018».supports_and_iff_elim`,
  `Papers.«arxiv-2603.13018».supports_imp_iff_elim`: elimination-form characterizations (`lem:elim`,
  `cor:elim`).
- `Papers.«arxiv-2603.13018».supportsCtx_of_intProvable`: Sandqvist soundness for intuitionistic
  provability.

## Source correspondence

- `support-is-search.tex` (`arXiv:2603.13018v2`, Section 3:
  `def:base`, `def:support`, `fig:support`, `rem:foundational`, `prop:mono`, `prop:cons`,
  `lem:elim`, `cor:elim`, and Sandqvist soundness). See `SandqvistCompleteness.lean` for
  Sandqvist completeness (`thm:Sandqvist`).
-/

public section

universe u

namespace Papers.arxiv_2603_13018

section Bases

variable {At : Type u}

/-- An atomic base is a finite program of closed definite clauses. -/
@[ext]
structure Base (At : Type u) where
  /-- The underlying set of program clauses of the base. -/
  clauses : Set (LPFormula At)
  /-- Every base contains only finitely many clauses. -/
  finite : clauses.Finite
  /-- Every clause in a base is locally closed. -/
  closed : ∀ D ∈ clauses, D.IsClosed
  /-- Every clause in a base is definite. -/
  definite : ∀ D ∈ clauses, D.IsDefinite

instance : PartialOrder (Base At) where
  le B C := B.clauses ⊆ C.clauses
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := Base.ext (Set.Subset.antisymm h₁ h₂)

/-- Extension order `B ≤ C` on bases is inclusion of clause sets. -/
theorem Base.le_def {B C : Base At} : B ≤ C ↔ B.clauses ⊆ C.clauses := Iff.rfl

instance : OrderBot (Base At) where
  bot := ⟨∅, Set.finite_empty, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩
  bot_le _ := Set.empty_subset _

/-- The empty base `⊥` has an empty set of clauses. -/
@[simp]
theorem Base.bot_clauses : (⊥ : Base At).clauses = ∅ := by rfl

instance : Inhabited (Base At) := ⟨⊥⟩

/-- Adjoin a single closed definite clause `D` to a base `B`. -/
def Base.extend (B : Base At) (D : LPFormula At) (hclosed : D.IsClosed)
    (hdef : D.IsDefinite) : Base At where
  clauses := insert D B.clauses
  finite := B.finite.insert D
  closed E hE := (Set.mem_insert_iff.mp hE).elim (fun h ↦ h ▸ hclosed) (B.closed E)
  definite E hE := (Set.mem_insert_iff.mp hE).elim (fun h ↦ h ▸ hdef) (B.definite E)

/-- Clauses of `B.extend D hclosed hdef` equal `insert D B.clauses`. -/
@[simp]
theorem Base.extend_clauses (B : Base At) (D : LPFormula At) (hclosed : D.IsClosed)
    (hdef : D.IsDefinite) : (B.extend D hclosed hdef).clauses = insert D B.clauses := by rfl

/-- Extending a base `B` by a clause yields a base extending `B`. -/
theorem Base.le_extend (B : Base At) (D : LPFormula At) (hclosed : D.IsClosed)
    (hdef : D.IsDefinite) : B ≤ B.extend D hclosed hdef := Set.subset_insert D B.clauses

/-- Union of two atomic bases `B` and `C`. -/
def Base.union (B C : Base At) : Base At where
  clauses := B.clauses ∪ C.clauses
  finite := B.finite.union C.finite
  closed D hD := hD.elim (B.closed D) (C.closed D)
  definite D hD := hD.elim (B.definite D) (C.definite D)

/-- Clauses of `B.union C` equal `B.clauses ∪ C.clauses`. -/
@[simp]
theorem Base.union_clauses (B C : Base At) :
    (B.union C).clauses = B.clauses ∪ C.clauses := by rfl

/-- Left inclusion into `B.union C`. -/
theorem Base.le_union_left (B C : Base At) : B ≤ B.union C := Set.subset_union_left

/-- Right inclusion into `B.union C`. -/
theorem Base.le_union_right (B C : Base At) : C ≤ B.union C := Set.subset_union_right

/-- Adjoin a finite set of atoms `S` as atomic clauses to a base `B`. -/
def Base.adjoinAtoms (B : Base At) (S : Set At) (hS : S.Finite) : Base At where
  clauses := B.clauses ∪ LPFormula.atom '' S
  finite := B.finite.union (hS.image LPFormula.atom)
  closed D hD := by
    rcases hD with hDB | ⟨a, _, rfl⟩
    · exact B.closed D hDB
    · exact LPFormula.isClosed_atom a
  definite D hD := by
    rcases hD with hDB | ⟨a, _, rfl⟩
    · exact B.definite D hDB
    · exact (LPFormula.isDefinite_atom a).mpr trivial

/-- Clauses of `B.adjoinAtoms S hS` equal `B.clauses ∪ LPFormula.atom '' S`. -/
@[simp]
theorem Base.adjoinAtoms_clauses (B : Base At) (S : Set At) (hS : S.Finite) :
    (B.adjoinAtoms S hS).clauses = B.clauses ∪ LPFormula.atom '' S := by rfl

/-- Adjoining atoms yields a base extending `B`. -/
theorem Base.le_adjoinAtoms (B : Base At) (S : Set At) (hS : S.Finite) :
    B ≤ B.adjoinAtoms S hS := Set.subset_union_left

/-- Construct a base from a `Finset` of closed definite clauses. -/
def Base.ofFinset (s : Finset (LPFormula At)) (hclosed : ∀ D ∈ s, D.IsClosed)
    (hdef : ∀ D ∈ s, D.IsDefinite) : Base At where
  clauses := (s : Set (LPFormula At))
  finite := s.finite_toSet
  closed D hD := hclosed D (Finset.mem_coe.mp hD)
  definite D hD := hdef D (Finset.mem_coe.mp hD)

/-- Clauses of `Base.ofFinset s` equal `(s : Set (LPFormula At))`. -/
@[simp]
theorem Base.ofFinset_clauses (s : Finset (LPFormula At)) (hclosed : ∀ D ∈ s, D.IsClosed)
    (hdef : ∀ D ∈ s, D.IsDefinite) :
    (Base.ofFinset s hclosed hdef).clauses = (s : Set (LPFormula At)) := by rfl

/-- Every base leaves infinitely many fresh atoms when `At` is infinite. -/
theorem Base.atomsSet_compl_infinite [Infinite At] (B : Base At) :
    (LPFormula.atomsSet B.clauses)ᶜ.Infinite :=
  (LPFormula.atomsSet_finite B.finite).infinite_compl

end Bases

section SupportAndBaseDerivability

variable {At : Type u}

/-- Sandqvist's support relation `Supports B φ` of an intuitionistic formula `φ` in a base `B`. -/
def Supports (B : Base At) : IntFormula At → Prop
  | .var p => OpDerives B.clauses (.atom p)
  | .bot => ∀ p : At, OpDerives B.clauses (.atom p)
  | .and φ ψ => Supports B φ ∧ Supports B ψ
  | .imp φ ψ => ∀ C : Base At, B ≤ C → Supports C φ → Supports C ψ
  | .or φ ψ =>
      ∀ C : Base At, B ≤ C → ∀ p : At,
        (∀ C' : Base At, C ≤ C' → Supports C' φ → OpDerives C'.clauses (.atom p)) →
        (∀ C' : Base At, C ≤ C' → Supports C' ψ → OpDerives C'.clauses (.atom p)) →
        OpDerives C.clauses (.atom p)

/-- Support of an atomic formula `var p` reduces to operational derivability in `B`. -/
@[simp]
theorem supports_var (B : Base At) (p : At) :
    Supports B (.var p) ↔ OpDerives B.clauses (.atom p) := Iff.rfl

/-- Support of `⊥` holds iff every atom is operationally derivable in `B`. -/
@[simp]
theorem supports_bot (B : Base At) :
    Supports B .bot ↔ ∀ p : At, OpDerives B.clauses (.atom p) := Iff.rfl

/-- Support of a conjunction `φ ∧ ψ` splits into support of both conjuncts. -/
@[simp]
theorem supports_and (B : Base At) (φ ψ : IntFormula At) :
    Supports B (.and φ ψ) ↔ Supports B φ ∧ Supports B ψ := Iff.rfl

/-- Support of an implication `φ → ψ` holds iff every extension supporting `φ` supports `ψ`. -/
@[simp]
theorem supports_imp (B : Base At) (φ ψ : IntFormula At) :
    Supports B (.imp φ ψ) ↔ ∀ C : Base At, B ≤ C → Supports C φ → Supports C ψ := Iff.rfl

/-- Support of a disjunction `φ ∨ ψ` holds via continuation-passing atomic elimination. -/
@[simp]
theorem supports_or (B : Base At) (φ ψ : IntFormula At) :
    Supports B (.or φ ψ) ↔
      ∀ C : Base At, B ≤ C → ∀ p : At,
        (∀ C' : Base At, C ≤ C' → Supports C' φ → OpDerives C'.clauses (.atom p)) →
        (∀ C' : Base At, C ≤ C' → Supports C' ψ → OpDerives C'.clauses (.atom p)) →
        OpDerives C.clauses (.atom p) := Iff.rfl

/-- Contextual support `SupportsCtx B Γ φ`: every extension `C ≥ B` supporting all `ψ ∈ Γ`
supports `φ`. -/
def SupportsCtx (B : Base At) (Γ : Set (IntFormula At)) (φ : IntFormula At) : Prop :=
  ∀ C : Base At, B ≤ C → (∀ ψ ∈ Γ, Supports C ψ) → Supports C φ

/-- Definitional unfolding of `SupportsCtx`. -/
theorem supportsCtx_def (B : Base At) (Γ : Set (IntFormula At)) (φ : IntFormula At) :
    SupportsCtx B Γ φ =
      ∀ C : Base At, B ≤ C → (∀ ψ ∈ Γ, Supports C ψ) → Supports C φ := by rfl

/-- Characterization of `SupportsCtx`. -/
theorem supportsCtx_iff {B : Base At} {Γ : Set (IntFormula At)} {φ : IntFormula At} :
    SupportsCtx B Γ φ ↔
      ∀ C : Base At, B ≤ C → (∀ ψ ∈ Γ, Supports C ψ) → Supports C φ := Iff.rfl

/-- Implication support `Supports B (φ.imp ψ)` coincides with singleton contextual support
`SupportsCtx B {φ} ψ`. -/
theorem supports_imp_iff_supportsCtx (B : Base At) (φ ψ : IntFormula At) :
    Supports B (.imp φ ψ) ↔ SupportsCtx B {φ} ψ := by
  simp only [supports_imp, supportsCtx_iff, Set.mem_singleton_iff, forall_eq]

/-- Disjunction support `Supports B (φ.or ψ)` expressed via `SupportsCtx`. -/
theorem supports_or_iff_supportsCtx (B : Base At) (φ ψ : IntFormula At) :
    Supports B (.or φ ψ) ↔
      ∀ C : Base At, B ≤ C → ∀ p : At,
        SupportsCtx C {φ} (.var p) → SupportsCtx C {ψ} (.var p) → Supports C (.var p) := by
  simp only [supports_or, supportsCtx_iff, Set.mem_singleton_iff, forall_eq, supports_var]

/-- Monotonicity of support under base extension. -/
theorem supports_mono [Infinite At] {B C : Base At} {φ : IntFormula At}
    (hBC : B ≤ C) (h : Supports B φ) : Supports C φ := by
  induction φ generalizing B C with
  | var p => exact opDerives_mono_finite hBC C.finite h
  | bot => exact fun p ↦ opDerives_mono_finite hBC C.finite (h p)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hBC h.1, ih₂ hBC h.2⟩
  | imp _ _ _ _ => exact fun D hCD hD ↦ h D (hBC.trans hCD) hD
  | or _ _ _ _ => exact fun D hCD p hp₁ hp₂ ↦ h D (hBC.trans hCD) p hp₁ hp₂

/-- Monotonicity of contextual support under base extension. -/
theorem supportsCtx_mono {B C : Base At} {Γ : Set (IntFormula At)} {φ : IntFormula At}
    (hBC : B ≤ C) (h : SupportsCtx B Γ φ) : SupportsCtx C Γ φ :=
  fun D hCD hΓ ↦ h D (hBC.trans hCD) hΓ

/-- Applying contextual support at the base itself (`support-is-search.tex:943–945`). -/
theorem supportsCtx_apply {B : Base At} {Γ : Set (IntFormula At)} {φ : IntFormula At}
    (h : SupportsCtx B Γ φ) (hΓ : ∀ ψ ∈ Γ, Supports B ψ) : Supports B φ :=
  h B le_rfl hΓ

/-- Contextual support from the empty context coincides with support. -/
theorem supportsCtx_empty_iff [Infinite At] (B : Base At) (φ : IntFormula At) :
    SupportsCtx B ∅ φ ↔ Supports B φ :=
  ⟨fun h ↦ h B le_rfl (fun _ hm ↦ False.elim hm), fun h _ hBC _ ↦ supports_mono hBC h⟩

/-- Foundational characterization of falsum support (`rem:foundational`): `B ⊩ ⊥` iff
`B ⊢_O p` for some atom `p` fresh for `B`. -/
theorem supports_bot_iff_exists_fresh [Infinite At] (B : Base At) :
    Supports B .bot ↔
      ∃ p : At, p ∉ LPFormula.atomsSet B.clauses ∧ OpDerives B.clauses (.atom p) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := B.atomsSet_compl_infinite.nonempty
    exact ⟨p, hp, h p⟩
  · rintro ⟨p, hp, hder⟩ q
    exact opDerives_replace_fresh_atom B.atomsSet_compl_infinite hp q hder

/-- Foundational characterization of falsum support in terms of `SearchDerives`
(`rem:foundational`). -/
theorem supports_bot_iff_exists_fresh_search [Infinite At] (B : Base At) :
    Supports B .bot ↔
      ∃ p : At, p ∉ LPFormula.atomsSet B.clauses ∧ SearchDerives B.clauses (.atom p) := by
  simp only [supports_bot_iff_exists_fresh, searchDerives_iff_opDerives]

/-- Base derivability `BaseDerives B S p`: atom `p` is operationally derivable from `B`
augmented by the atoms in `S`. -/
def BaseDerives (B : Base At) (S : Set At) (p : At) : Prop :=
  OpDerives (B.clauses ∪ LPFormula.atom '' S) (.atom p)

/-- Definitional unfolding of `BaseDerives`. -/
theorem baseDerives_def (B : Base At) (S : Set At) (p : At) :
    BaseDerives B S p = OpDerives (B.clauses ∪ LPFormula.atom '' S) (.atom p) := by rfl

/-- Characterization of `BaseDerives`. -/
theorem baseDerives_iff {B : Base At} {S : Set At} {p : At} :
    BaseDerives B S p ↔ OpDerives (B.clauses ∪ LPFormula.atom '' S) (.atom p) := Iff.rfl

/-- Base derivability from `∅` reduces to operational derivability in `B`. -/
@[simp]
theorem baseDerives_empty (B : Base At) (p : At) :
    BaseDerives B ∅ p ↔ OpDerives B.clauses (.atom p) := by simp [baseDerives_iff]

end SupportAndBaseDerivability

section Conservativity

variable {At : Type u}

/-- Conservativity of atomic contextual support over base derivability for finite atom sets. -/
theorem supportsCtx_atom_iff_baseDerives_of_finite [Infinite At] {B : Base At} {S : Set At}
    (hS : S.Finite) (p : At) :
    SupportsCtx B (IntFormula.var '' S) (.var p) ↔ BaseDerives B S p := by
  constructor
  · intro h
    have hC := h (B.adjoinAtoms S hS) (B.le_adjoinAtoms S hS)
    rw [supports_var, Base.adjoinAtoms_clauses] at hC
    apply hC
    rintro _ ⟨q, hq, rfl⟩
    rw [supports_var, Base.adjoinAtoms_clauses]
    exact .focus (Or.inr ⟨q, hq, rfl⟩) .atom
  · intro h C hBC hSC
    rw [supports_var]
    have hCder : OpDerives (C.clauses ∪ LPFormula.atom '' S) (.atom p) :=
      opDerives_mono_finite (Set.union_subset_union_left _ hBC)
        (C.finite.union (hS.image LPFormula.atom)) h
    have hCat : ∀ q ∈ S, OpDerives C.clauses (.atom q) :=
      fun q hq ↦ (supports_var C q).mp (hSC (.var q) ⟨q, hq, rfl⟩)
    clear h hSC hBC B
    induction S, hS using Set.Finite.induction_on with
    | empty => simpa using hCder
    | @insert a T _ hT ih =>
      have hIns : OpDerives (insert (.atom a) (C.clauses ∪ LPFormula.atom '' T)) (.atom p) := by
        simpa [Set.image_insert_eq, Set.union_insert] using hCder
      have hCut := opDerives_cut_finite C.finite (C.finite.union (hT.image LPFormula.atom))
        (hCat a (Set.mem_insert a T)) hIns
      have hUnion : C.clauses ∪ (C.clauses ∪ LPFormula.atom '' T) =
          C.clauses ∪ LPFormula.atom '' T := by rw [← Set.union_assoc, Set.union_self]
      rw [hUnion] at hCut
      exact ih hCut (fun q hq ↦ hCat q (Set.mem_insert_of_mem a hq))

/-- Atomic adequacy (`prop:cons`) phrased via `SearchDerives`: for any finite atom set `S`,
`S ⊩_B p` iff `B ∪ S ⊢_O p`. -/
theorem supportsCtx_atom_iff_searchDerives_of_finite [Infinite At] {B : Base At} {S : Set At}
    (hS : S.Finite) (p : At) :
    SupportsCtx B (IntFormula.var '' S) (.var p) ↔
      SearchDerives (B.clauses ∪ LPFormula.atom '' S) (.atom p) := by
  rw [supportsCtx_atom_iff_baseDerives_of_finite hS p, baseDerives_iff,
    searchDerives_iff_opDerives]

/-- Sharpness witness for the finiteness hypothesis `S.Finite` in `prop:cons`
(`support-is-search.tex:930`): for the infinite set `S = ℕ \ {0}`, `S ⊩_⊥ var 0` holds, yet
`⊥ ∪ S ⊬_O 0`, confirming that `S.Finite` is necessary when bases are finite programs. -/
theorem not_supportsCtx_atom_iff_baseDerives_infinite :
    let S : Set ℕ := Set.univ \ {0}
    SupportsCtx (⊥ : Base ℕ) (IntFormula.var '' S) (.var 0) ∧
      ¬ BaseDerives (⊥ : Base ℕ) S 0 := by
  intro S
  constructor
  · intro C _ hS
    rw [supports_var]
    have hfin : (LPFormula.atomsSet C.clauses ∪ {0}).Finite :=
      (LPFormula.atomsSet_finite C.finite).union (Set.finite_singleton 0)
    obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
    have hcC : c ∉ LPFormula.atomsSet C.clauses := fun h ↦ hc (Or.inl h)
    have hcS : c ∈ S := ⟨Set.mem_univ c, fun h ↦ hc (Or.inr h)⟩
    exact opDerives_replace_fresh_atom C.atomsSet_compl_infinite hcC 0
      ((supports_var C c).mp (hS (.var c) ⟨c, hcS, rfl⟩))
  · intro h
    rw [baseDerives_iff, Base.bot_clauses, Set.empty_union] at h
    rcases OpDerives.atom_iff.mp h with ⟨D, ⟨n, hn, rfl⟩, hf⟩
    exact hn.2 hf.atom_eq

end Conservativity

section EliminationForm

variable {At : Type u}

/-- Elimination-form characterization of support (`lem:elim`, `support-is-search.tex:947–1012`):
`B ⊩ ϑ` iff for every `C ≥ B` and atom `p`, `ϑ ⊩_C p` implies `C ⊩ p`. -/
theorem supports_iff_elim [Infinite At] (B : Base At) (ϑ : IntFormula At) :
    Supports B ϑ ↔
      ∀ C : Base At, B ≤ C → ∀ p : At, SupportsCtx C {ϑ} (.var p) → Supports C (.var p) := by
  constructor
  · intro h C hBC p hCtx
    exact supportsCtx_apply hCtx fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ supports_mono hBC h
  · intro h
    induction ϑ generalizing B with
    | var q =>
      exact h B le_rfl q fun _ _ hΓ ↦ hΓ (.var q) (Set.mem_singleton _)
    | bot =>
      intro p
      refine (supports_var B p).mp (h B le_rfl p fun C _ hΓ ↦ ?_)
      exact (supports_var C p).mpr ((supports_bot C).mp (hΓ .bot (Set.mem_singleton _)) p)
    | and φ ψ ih₁ ih₂ =>
      refine (supports_and B φ ψ).mpr ⟨ih₁ B fun C hBC p hCtx ↦ ?_, ih₂ B fun C hBC p hCtx ↦ ?_⟩
      · refine h C hBC p fun D hCD hD ↦ ?_
        have hDφ : Supports D φ := ((supports_and D φ ψ).mp (hD _ (Set.mem_singleton _))).1
        exact supportsCtx_apply (supportsCtx_mono hCD hCtx)
          fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ hDφ
      · refine h C hBC p fun D hCD hD ↦ ?_
        have hDψ : Supports D ψ := ((supports_and D φ ψ).mp (hD _ (Set.mem_singleton _))).2
        exact supportsCtx_apply (supportsCtx_mono hCD hCtx)
          fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ hDψ
    | or φ ψ _ _ =>
      refine (supports_or_iff_supportsCtx B φ ψ).mpr fun C hBC p hφ hψ ↦ ?_
      refine h C hBC p fun D hCD hD ↦ ?_
      have hDor := (supports_or_iff_supportsCtx D φ ψ).mp (hD _ (Set.mem_singleton _))
      exact hDor D le_rfl p (supportsCtx_mono hCD hφ) (supportsCtx_mono hCD hψ)
    | imp φ ψ _ ih₂ =>
      refine (supports_imp B φ ψ).mpr fun C hBC hCφ ↦ ih₂ C fun D hCD p hDψ ↦ ?_
      refine h D (hBC.trans hCD) p fun E hDE hE ↦ ?_
      have hEimp : Supports E (.imp φ ψ) := hE _ (Set.mem_singleton _)
      have hEφ : Supports E φ := supports_mono (hCD.trans hDE) hCφ
      have hEψ : Supports E ψ := (supports_imp E φ ψ).mp hEimp E le_rfl hEφ
      exact supportsCtx_apply (supportsCtx_mono hDE hDψ)
        fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ hEψ

/-- Elimination-form characterization for conjunction (`cor:elim` (i),
`support-is-search.tex:1018–1020`): `B ⊩ φ ∧ ψ` iff for every `C ≥ B` and atom `p`,
`φ, ψ ⊩_C p` implies `C ⊩ p`. -/
theorem supports_and_iff_elim [Infinite At] (B : Base At) (φ ψ : IntFormula At) :
    Supports B (.and φ ψ) ↔
      ∀ C : Base At, B ≤ C → ∀ p : At, SupportsCtx C {φ, ψ} (.var p) → Supports C (.var p) := by
  constructor
  · intro h C hBC p hCtx
    have hC := (supports_and C φ ψ).mp (supports_mono hBC h)
    refine supportsCtx_apply hCtx fun χ hχ ↦ ?_
    rcases Set.mem_insert_iff.mp hχ with rfl | hχψ
    · exact hC.1
    · rw [Set.mem_singleton_iff] at hχψ
      subst hχψ
      exact hC.2
  · intro h
    refine (supports_iff_elim B (.and φ ψ)).mpr fun C hBC p hCtx ↦ h C hBC p fun D hCD hD ↦ ?_
    have hDφ : Supports D φ := hD φ (Set.mem_insert _ _)
    have hDψ : Supports D ψ := hD ψ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact supportsCtx_apply (supportsCtx_mono hCD hCtx)
      fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ ((supports_and D φ ψ).mpr ⟨hDφ, hDψ⟩)

/-- Elimination-form characterization for implication (`cor:elim` (ii),
`support-is-search.tex:1021–1023`): `B ⊩ φ → ψ` iff for every `C ≥ B` and atom `p`,
`C ⊩ φ` and `ψ ⊩_C p` imply `C ⊩ p`. -/
theorem supports_imp_iff_elim [Infinite At] (B : Base At) (φ ψ : IntFormula At) :
    Supports B (.imp φ ψ) ↔
      ∀ C : Base At, B ≤ C → ∀ p : At,
        Supports C φ → SupportsCtx C {ψ} (.var p) → Supports C (.var p) := by
  constructor
  · intro h C hBC p hCφ hCtx
    have hCψ : Supports C ψ := (supports_imp C φ ψ).mp (supports_mono hBC h) C le_rfl hCφ
    exact supportsCtx_apply hCtx fun _ hm ↦ (Set.mem_singleton_iff.mp hm) ▸ hCψ
  · intro h
    refine (supports_imp B φ ψ).mpr fun C hBC hCφ ↦ ?_
    refine (supports_iff_elim C ψ).mpr fun D hCD p hDψ ↦ ?_
    exact h D (hBC.trans hCD) p (supports_mono hCD hCφ) hDψ

end EliminationForm

section SandqvistSoundness

variable {At : Type u}

/-- Ex falso quodlibet for Sandqvist support: supporting `⊥` implies supporting any formula
`χ`. -/
theorem supports_bot_elim [Infinite At] {B : Base At} (hbot : Supports B .bot)
    (χ : IntFormula At) : Supports B χ := by
  induction χ generalizing B with
  | var p => exact hbot p
  | bot => exact hbot
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hbot, ih₂ hbot⟩
  | imp _ _ _ ih₂ => exact fun C hBC _ ↦ ih₂ (supports_mono hBC hbot)
  | or _ _ _ _ => exact fun C hBC _ _ _ ↦ supports_mono hBC hbot _

/-- Disjunction elimination for Sandqvist support. -/
theorem supports_or_elim [Infinite At] {B : Base At} {φ ψ χ : IntFormula At}
    (hφ : ∀ C : Base At, B ≤ C → Supports C φ → Supports C χ)
    (hψ : ∀ C : Base At, B ≤ C → Supports C ψ → Supports C χ)
    (hor : Supports B (.or φ ψ)) : Supports B χ := by
  induction χ generalizing B with
  | var p => exact hor B le_rfl p hφ hψ
  | bot => exact fun p ↦ hor B le_rfl p (fun C hC h ↦ hφ C hC h p) (fun C hC h ↦ hψ C hC h p)
  | and _ _ ih₁ ih₂ =>
    exact ⟨ih₁ (fun C hC h ↦ (hφ C hC h).1) (fun C hC h ↦ (hψ C hC h).1) hor,
      ih₂ (fun C hC h ↦ (hφ C hC h).2) (fun C hC h ↦ (hψ C hC h).2) hor⟩
  | imp _ _ _ ih₂ =>
    intro C hBC hC₁
    refine ih₂ (fun D hCD hDφ ↦ hφ D (hBC.trans hCD) hDφ D le_rfl (supports_mono hCD hC₁))
      (fun D hCD hDψ ↦ hψ D (hBC.trans hCD) hDψ D le_rfl (supports_mono hCD hC₁))
      (supports_mono hBC hor)
  | or _ _ _ _ =>
    intro C hBC p hp₁ hp₂
    refine hor C hBC p ?_ ?_
    · intro D hCD hDφ
      exact hφ D (hBC.trans hCD) hDφ D le_rfl p
        (fun E hDE ↦ hp₁ E (hCD.trans hDE)) (fun E hDE ↦ hp₂ E (hCD.trans hDE))
    · intro D hCD hDψ
      exact hψ D (hBC.trans hCD) hDψ D le_rfl p
        (fun E hDE ↦ hp₁ E (hCD.trans hDE)) (fun E hDE ↦ hp₂ E (hCD.trans hDE))

/-- Soundness of intuitionistic Hilbert provability with respect to base-extension support. -/
theorem supportsCtx_of_intProvable [Infinite At] {Γ : Set (IntFormula At)} {φ : IntFormula At}
    (h : IntProvable Γ φ) (B : Base At) : SupportsCtx B Γ φ := by
  induction h generalizing B with
  | hyp hmem => exact fun _ _ hΓ ↦ hΓ _ hmem
  | mp _ _ ih₁ ih₂ => exact fun C hBC hΓ ↦ ih₁ B C hBC hΓ C le_rfl (ih₂ B C hBC hΓ)
  | axI1 _ _ => exact fun _ _ _ _ _ hφ _ hDE _ ↦ supports_mono hDE hφ
  | axI2 _ _ _ =>
    exact fun _ _ _ _ _ h₁ _ hDE h₂ F hEF hφ ↦
      h₁ F (hDE.trans hEF) hφ F le_rfl (h₂ F hEF hφ)
  | axC1 _ _ => exact fun _ _ _ _ _ h ↦ h.1
  | axC2 _ _ => exact fun _ _ _ _ _ h ↦ h.2
  | axC3 _ _ => exact fun _ _ _ _ _ hφ _ hDE hψ ↦ ⟨supports_mono hDE hφ, hψ⟩
  | axD1 _ _ => exact fun _ _ _ _ _ hφ E hDE _ hp₁ _ ↦ hp₁ E le_rfl (supports_mono hDE hφ)
  | axD2 _ _ => exact fun _ _ _ _ _ hψ E hDE _ _ hp₂ ↦ hp₂ E le_rfl (supports_mono hDE hψ)
  | axD3 _ _ _ =>
    intro _ _ _ _ _ hφχ _ hDE hψχ _ hEF hor
    exact supports_or_elim
      (fun G hFG hφ ↦ hφχ G (hDE.trans (hEF.trans hFG)) hφ)
      (fun G hFG hψ ↦ hψχ G (hEF.trans hFG) hψ) hor
  | axEFQ φ => exact fun _ _ _ _ _ hbot ↦ supports_bot_elim hbot φ

end SandqvistSoundness

end Papers.arxiv_2603_13018
