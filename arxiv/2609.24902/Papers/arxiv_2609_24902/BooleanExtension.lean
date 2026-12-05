module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiting Jiang, "Finite Spectra of
   Syllogistic Logic with Cardinality Comparisons", arXiv:2609.24902,
   https://arxiv.org/abs/2609.24902v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24902.Classification
public import Papers.arxiv_2609_24902.SpectraProperties
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Separation.Basic

import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Boolean Extension and Spectral Topology for $S^\dagger(\mathrm{card})$

This module formalizes the Boolean extension of $S^\dagger(\mathrm{card})$ obtained by closing
atomic sentences under conjunction, disjunction, and negation, and characterizes its finite
spectra as the open sets of an explicit Alexandrov $T_0$ topology on $\mathbb{N}^+$.

## Main declarations

- `Papers.arxiv_2609_24902.BoolSentence`, `Papers.arxiv_2609_24902.BoolTheory`,
  `Papers.arxiv_2609_24902.BoolSentence.Satisfies`,
  `Papers.arxiv_2609_24902.BoolTheory.Satisfies`,
  `Papers.arxiv_2609_24902.BoolTheory.SatisfiableOn`,
  `Papers.arxiv_2609_24902.boolSpectrum`, `Papers.arxiv_2609_24902.IsBoolSpectrum`:
  syntax, semantics, and spectra of the Boolean extension.
- `Papers.arxiv_2609_24902.boolSpectrum_insert_and`,
  `Papers.arxiv_2609_24902.boolSpectrum_union_and`, `Papers.arxiv_2609_24902.DisjClause`,
  `Papers.arxiv_2609_24902.BoolSentence.toCNF`,
  `Papers.arxiv_2609_24902.exists_disjFamily_equiv_boolTheory`: conjunction absorption and CNF
  reduction via semantic negation.
- `Papers.arxiv_2609_24902.IsAtomicComponent`, `Papers.arxiv_2609_24902.atomicComponents`,
  `Papers.arxiv_2609_24902.satisfies_disjFamily_iff_exists_atomicComponent`,
  `Papers.arxiv_2609_24902.boolSpectrum_eq_iUnion_atomicComponents`: atomic components and
  spectrum decomposition.
- `Papers.arxiv_2609_24902.spectralSubbasis`, `Papers.arxiv_2609_24902.spectralTopology`,
  `Papers.arxiv_2609_24902.isTopologicalBasis_isSpectrum`,
  `Papers.arxiv_2609_24902.isBoolSpectrum_iff_isOpen`,
  `Papers.arxiv_2609_24902.isBoolSpectrum_iff_explicit`: topological characterization and
  explicit classification of Boolean spectra.
- `Papers.arxiv_2609_24902.alexandrovDiscrete_spectralTopology`,
  `Papers.arxiv_2609_24902.nhdsKer_singleton_eq_of_odd`,
  `Papers.arxiv_2609_24902.nhdsKer_singleton_eq_of_even`,
  `Papers.arxiv_2609_24902.t0Space_spectralTopology`,
  `Papers.arxiv_2609_24902.not_t1Space_spectralTopology`: Alexandrov, neighborhood, and
  separation properties.

## Source correspondence

Formalizes `Jiang_Finite_Spectra.tex` (`arXiv:2609.24902v1`), Section 4 ("Adding Boolean
Connectives"): CNF/semantic-negation reduction, Lemma 4.1, Definition 4.2, Lemma 4.3,
Definition 4.4, Theorem 4.5, and Remark 4.6.
-/

public section

namespace Papers.arxiv_2609_24902

/-! ### Boolean-Extended Syntax, Semantics, and Spectra -/

/-- Sentences of the Boolean extension of $S^\dagger(\mathrm{card})$ over raw variables `V`. -/
inductive BoolSentence (V : Type*) where
  | atom (φ : Sentence V) : BoolSentence V
  | and (φ ψ : BoolSentence V) : BoolSentence V
  | or (φ ψ : BoolSentence V) : BoolSentence V
  | neg (φ : BoolSentence V) : BoolSentence V
  deriving DecidableEq

/-- A theory in the Boolean extension of $S^\dagger(\mathrm{card})$ is an arbitrary set of
Boolean sentences. -/
abbrev BoolTheory (V : Type*) := Set (BoolSentence V)

/-- Satisfaction of a Boolean sentence in a finite model `(M, I)`. -/
def BoolSentence.Satisfies {V M : Type*} (I : Interpretation V M) : BoolSentence V → Prop
  | .atom φ => φ.Satisfies I
  | .and φ ψ => φ.Satisfies I ∧ ψ.Satisfies I
  | .or φ ψ => φ.Satisfies I ∨ ψ.Satisfies I
  | .neg φ => ¬ φ.Satisfies I

@[simp]
theorem BoolSentence.satisfies_atom {V M : Type*} (I : Interpretation V M) (φ : Sentence V) :
    (BoolSentence.atom φ).Satisfies I ↔ φ.Satisfies I := Iff.rfl

@[simp]
theorem BoolSentence.satisfies_and {V M : Type*} (I : Interpretation V M)
    (φ ψ : BoolSentence V) : (BoolSentence.and φ ψ).Satisfies I ↔ φ.Satisfies I ∧ ψ.Satisfies I :=
  Iff.rfl

@[simp]
theorem BoolSentence.satisfies_or {V M : Type*} (I : Interpretation V M)
    (φ ψ : BoolSentence V) : (BoolSentence.or φ ψ).Satisfies I ↔ φ.Satisfies I ∨ ψ.Satisfies I :=
  Iff.rfl

@[simp]
theorem BoolSentence.satisfies_neg {V M : Type*} (I : Interpretation V M) (φ : BoolSentence V) :
    (BoolSentence.neg φ).Satisfies I ↔ ¬ φ.Satisfies I := Iff.rfl

/-- A model `(M, I)` satisfies a Boolean theory `Γ` if it satisfies every sentence in `Γ`. -/
def BoolTheory.Satisfies {V M : Type*} (I : Interpretation V M) (Γ : BoolTheory V) : Prop :=
  ∀ φ ∈ Γ, φ.Satisfies I

@[simp]
theorem BoolTheory.satisfies_iff {V M : Type*} (I : Interpretation V M) (Γ : BoolTheory V) :
    Γ.Satisfies I ↔ ∀ φ ∈ Γ, φ.Satisfies I := Iff.rfl

/-- A Boolean theory `Γ` is satisfiable on `M` if some interpretation on `M` satisfies `Γ`. -/
def BoolTheory.SatisfiableOn (M : Type*) {V : Type*} (Γ : BoolTheory V) : Prop :=
  ∃ I : Interpretation V M, Γ.Satisfies I

/-- Characterization of `BoolTheory.SatisfiableOn`. -/
theorem BoolTheory.satisfiableOn_iff {M V : Type*} {Γ : BoolTheory V} :
    Γ.SatisfiableOn M ↔ ∃ I : Interpretation V M, Γ.Satisfies I := Iff.rfl

/-- The finite spectrum of a Boolean theory `Γ`. -/
def boolSpectrum {V : Type*} (Γ : BoolTheory V) : Set ℕ+ :=
  {n : ℕ+ | ∃ M : Type, Nat.card M = n ∧ Γ.SatisfiableOn M}

/-- Definitional equation for `boolSpectrum`. -/
theorem boolSpectrum_def {V : Type*} (Γ : BoolTheory V) :
    boolSpectrum Γ = {n : ℕ+ | ∃ M : Type, Nat.card M = n ∧ Γ.SatisfiableOn M} := by rfl

/-- Membership characterization for `boolSpectrum`. -/
theorem mem_boolSpectrum_iff {V : Type*} {Γ : BoolTheory V} {n : ℕ+} :
    n ∈ boolSpectrum Γ ↔ ∃ M : Type, Nat.card M = n ∧ Γ.SatisfiableOn M := Iff.rfl

/-- A subset `U ⊆ ℕ+` is a Boolean-extension spectrum if it equals `boolSpectrum Γ` for some
Boolean theory `Γ` over `ℕ`. -/
def IsBoolSpectrum (U : Set ℕ+) : Prop :=
  ∃ Γ : BoolTheory ℕ, boolSpectrum Γ = U

/-- Characterization of `IsBoolSpectrum`. -/
theorem isBoolSpectrum_iff_exists {U : Set ℕ+} :
    IsBoolSpectrum U ↔ ∃ Γ : BoolTheory ℕ, boolSpectrum Γ = U := Iff.rfl

/-- Pulling back along a bijection preserves satisfaction of every Boolean sentence. -/
theorem BoolSentence.satisfies_comap_equiv {V M M₁ : Type*} [Finite M]
    (e : M ≃ M₁) (I₁ : Interpretation V M₁) (φ : BoolSentence V) :
    φ.Satisfies (I₁.comap e) ↔ φ.Satisfies I₁ := by
  induction φ with
  | atom φ => exact Sentence.satisfies_comap_equiv e I₁ φ
  | and φ ψ ih₁ ih₂ => simp only [satisfies_and, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp only [satisfies_or, ih₁, ih₂]
  | neg φ ih => simp only [satisfies_neg, ih]

/-- Satisfaction of a Boolean theory depends only on cardinality. -/
theorem BoolTheory.card_essence {V M₁ M : Type*} [Finite M] {Γ : BoolTheory V}
    (hsat : Γ.SatisfiableOn M₁) (hcard : Nat.card M = Nat.card M₁) :
    Γ.SatisfiableOn M := by
  obtain ⟨I₁, hI₁⟩ := hsat
  have _ := I₁.finite
  obtain ⟨e⟩ := Finite.card_eq.mp hcard
  exact ⟨I₁.comap e, fun φ hφ => (BoolSentence.satisfies_comap_equiv e I₁ φ).mpr (hI₁ φ hφ)⟩

/-- A positive integer `n` belongs to `boolSpectrum Γ` iff `Γ` is satisfiable on `Fin n`. -/
theorem mem_boolSpectrum_iff_satisfiableOn_fin {V : Type*} (Γ : BoolTheory V) (n : ℕ+) :
    n ∈ boolSpectrum Γ ↔ Γ.SatisfiableOn (Fin n) :=
  ⟨fun ⟨_, hcard, hsat⟩ => BoolTheory.card_essence hsat (by simp [hcard]),
    fun hsat => ⟨Fin n, by simp, hsat⟩⟩

/-- Membership in `boolSpectrum Γ` is invariant across universes of finite carrier types. -/
theorem mem_boolSpectrum_iff_exists_type.{u, w} {V : Type u} (Γ : BoolTheory V) (n : ℕ+) :
    n ∈ boolSpectrum Γ ↔ ∃ M : Type w, Nat.card M = n ∧ Γ.SatisfiableOn M := by
  rw [mem_boolSpectrum_iff_satisfiableOn_fin]
  exact ⟨fun hsat => ⟨ULift.{w} (Fin n), by simp, BoolTheory.card_essence hsat (by simp)⟩,
    fun ⟨_, hcard, hsat⟩ => BoolTheory.card_essence hsat (by simp [hcard])⟩

private def mapBoolSentence {V W : Type*} (f : V → W) : BoolSentence V → BoolSentence W
  | .atom φ => .atom (φ.map f)
  | .and φ ψ => .and (mapBoolSentence f φ) (mapBoolSentence f ψ)
  | .or φ ψ => .or (mapBoolSentence f φ) (mapBoolSentence f ψ)
  | .neg φ => .neg (mapBoolSentence f φ)

private theorem satisfies_mapBoolSentence_iff {V W M : Type*} (f : V → W)
    (I : Interpretation W M) (φ : BoolSentence V) :
    (mapBoolSentence f φ).Satisfies I ↔ φ.Satisfies (I.precomp f) := by
  induction φ <;> simp [mapBoolSentence, Sentence.satisfies_map_iff, *]

private theorem boolSpectrum_map_equiv {V W : Type*} (e : V ≃ W) (Γ : BoolTheory V) :
    boolSpectrum (mapBoolSentence e '' Γ) = boolSpectrum Γ := by
  ext n
  simp only [mem_boolSpectrum_iff_satisfiableOn_fin, BoolTheory.satisfiableOn_iff]
  refine ⟨fun ⟨I, hI⟩ => ⟨I.precomp e, fun φ hφ => ?_⟩, fun ⟨I, hI⟩ => ?_⟩
  · exact (satisfies_mapBoolSentence_iff e I φ).mp (hI _ ⟨φ, hφ, rfl⟩)
  · let _ := I.finite
    let J : Interpretation W (Fin n) := Interpretation.ofRaw (fun w => I (.raw (e.symm w)))
    have hpre : J.precomp e = I := by ext x; cases x <;> simp [J]
    refine ⟨J, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    rw [satisfies_mapBoolSentence_iff, hpre]
    exact hI φ hφ

/-! ### Conjunction Absorption and CNF Reduction -/

private theorem satisfies_insert_and_iff {V M : Type*} (I : Interpretation V M)
    (Γ : BoolTheory V) (φ ψ : BoolSentence V) :
    (insert (.and φ ψ) Γ).Satisfies I ↔ (insert φ (insert ψ Γ)).Satisfies I := by
  simp only [BoolTheory.satisfies_iff, Set.mem_insert_iff]
  exact ⟨fun h χ hχ => hχ.elim (fun h1 => h1 ▸ (h _ (Or.inl rfl)).1)
      (fun h2 => h2.elim (fun h3 => h3 ▸ (h _ (Or.inl rfl)).2) (fun h3 => h _ (Or.inr h3))),
    fun h χ hχ => hχ.elim (fun h1 => h1 ▸ ⟨h _ (Or.inl rfl), h _ (Or.inr (Or.inl rfl))⟩)
      (fun h2 => h _ (Or.inr (Or.inr h2)))⟩

/-- Replacing a conjunctive sentence `φ ∧ ψ` in a theory by `{φ, ψ}` preserves the spectrum. -/
theorem boolSpectrum_insert_and {V : Type*} (Γ : BoolTheory V) (φ ψ : BoolSentence V) :
    boolSpectrum (insert (.and φ ψ) Γ) = boolSpectrum (insert φ (insert ψ Γ)) := by
  ext n
  simp only [mem_boolSpectrum_iff_satisfiableOn_fin, BoolTheory.satisfiableOn_iff,
    satisfies_insert_and_iff]

/-- Adding `φ ∧ ψ` to `Γ` has the same spectrum as adding both `φ` and `ψ` to `Γ`. -/
theorem boolSpectrum_union_and {V : Type*} (Γ : BoolTheory V) (φ ψ : BoolSentence V) :
    boolSpectrum (Γ ∪ {.and φ ψ}) = boolSpectrum (Γ ∪ {φ, ψ}) := by
  rw [Set.union_singleton, Set.union_insert, Set.union_singleton]
  exact boolSpectrum_insert_and Γ φ ψ

/-- A nonempty finite disjunction of $S^\dagger(\mathrm{card})$-sentences. -/
structure DisjClause (V : Type*) where
  /-- Positive number of disjuncts in the clause. -/
  len : ℕ+
  /-- The atomic sentences occurring as disjuncts. -/
  lit : Fin len → Sentence V

/-- Satisfaction of a disjunctive clause in `(M, I)`. -/
def DisjClause.Satisfies {V M : Type*} (I : Interpretation V M) (c : DisjClause V) : Prop :=
  ∃ j : Fin c.len, (c.lit j).Satisfies I

theorem DisjClause.satisfies_iff {V M : Type*} (I : Interpretation V M) (c : DisjClause V) :
    c.Satisfies I ↔ ∃ j : Fin c.len, (c.lit j).Satisfies I := Iff.rfl

/-- A single atomic $S^\dagger(\mathrm{card})$-sentence viewed as a length-1 disjunctive clause. -/
def DisjClause.singleton {V : Type*} (φ : Sentence V) : DisjClause V where
  len := 1
  lit _ := φ

@[simp]
theorem DisjClause.satisfies_singleton {V M : Type*} (I : Interpretation V M) (φ : Sentence V) :
    (DisjClause.singleton φ).Satisfies I ↔ φ.Satisfies I :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- Disjunction of two disjunctive clauses. -/
def DisjClause.or {V : Type*} (c d : DisjClause V) : DisjClause V where
  len := c.len + d.len
  lit k :=
    if h : (k : ℕ) < (c.len : ℕ) then c.lit ⟨k.1, h⟩
    else d.lit ⟨k.1 - (c.len : ℕ), by
      have hk : (k : ℕ) < (c.len : ℕ) + (d.len : ℕ) := (PNat.add_coe c.len d.len) ▸ k.2
      omega⟩

@[simp]
theorem DisjClause.satisfies_or {V M : Type*} (I : Interpretation V M) (c d : DisjClause V) :
    (c.or d).Satisfies I ↔ c.Satisfies I ∨ d.Satisfies I := by
  rw [satisfies_iff, satisfies_iff, satisfies_iff]
  constructor
  · rintro ⟨k, hk⟩
    dsimp [DisjClause.or] at hk
    split_ifs at hk with h
    · exact Or.inl ⟨⟨k.1, h⟩, hk⟩
    · have hk2 : (k : ℕ) < (c.len : ℕ) + (d.len : ℕ) := (PNat.add_coe c.len d.len) ▸ k.2
      exact Or.inr ⟨⟨k.1 - (c.len : ℕ), by omega⟩, hk⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · have hk : (i : ℕ) < ((c.or d).len : ℕ) := (PNat.add_coe c.len d.len).symm ▸ by omega
      exact ⟨⟨i.1, hk⟩, by simpa [DisjClause.or, i.2] using hi⟩
    · have hk : (c.len : ℕ) + j.1 < ((c.or d).len : ℕ) :=
        (PNat.add_coe c.len d.len).symm ▸ by omega
      have hnot : ¬ (c.len : ℕ) + j.1 < (c.len : ℕ) := by omega
      refine ⟨⟨(c.len : ℕ) + j.1, hk⟩, ?_⟩
      dsimp [DisjClause.or]
      split_ifs
      convert hj using 2
      ext
      simp

private def disjSentenceAux {V : Type*} : ∀ n : ℕ, (Fin (n + 1) → Sentence V) → BoolSentence V
  | 0, f => .atom (f 0)
  | n + 1, f => .or (disjSentenceAux n (fun i => f i.castSucc)) (.atom (f (Fin.last (n + 1))))

private theorem satisfies_disjSentenceAux_iff {V M : Type*} (I : Interpretation V M) :
    ∀ (n : ℕ) (f : Fin (n + 1) → Sentence V),
      (disjSentenceAux n f).Satisfies I ↔ ∃ i : Fin (n + 1), (f i).Satisfies I
  | 0, _ => by
    simp only [disjSentenceAux, BoolSentence.satisfies_atom]
    exact ⟨fun h => ⟨0, h⟩, fun ⟨i, hi⟩ => by rwa [show i = 0 from Fin.ext (by omega)] at hi⟩
  | n + 1, f => by
    simp only [disjSentenceAux, BoolSentence.satisfies_or, BoolSentence.satisfies_atom,
      satisfies_disjSentenceAux_iff, Fin.exists_fin_succ']

/-- Embed a disjunctive clause back into `BoolSentence V`. -/
def DisjClause.toBoolSentence {V : Type*} (c : DisjClause V) : BoolSentence V :=
  disjSentenceAux ((c.len : ℕ) - 1)
    (fun i => c.lit ⟨i.1, by have hi := i.2; have hp := c.len.pos; omega⟩)

/-- Satisfaction of `c.toBoolSentence` agrees with `c.Satisfies`. -/
@[simp]
theorem satisfies_toBoolSentence_iff {V M : Type*} (I : Interpretation V M) (c : DisjClause V) :
    c.toBoolSentence.Satisfies I ↔ c.Satisfies I := by
  rw [DisjClause.toBoolSentence, satisfies_disjSentenceAux_iff, DisjClause.satisfies_iff]
  have hpos := c.len.pos
  exact ⟨fun ⟨i, hi⟩ => ⟨⟨i.1, by have hi2 := i.2; omega⟩, hi⟩,
    fun ⟨j, hj⟩ => ⟨⟨j.1, by have hj2 := j.2; omega⟩, hj⟩⟩

/-- Convert a Boolean sentence under polarity `pol` to an equivalent list of disjunctive clauses
using semantic negation to eliminate `¬` at the atomic level. -/
def BoolSentence.toCNF {V : Type*} (pol : Bool) : BoolSentence V → List (DisjClause V)
  | .atom φ => [DisjClause.singleton (if pol then φ else φ.semNeg)]
  | .neg φ => φ.toCNF (!pol)
  | .and φ ψ =>
    if pol then φ.toCNF true ++ ψ.toCNF true
    else (φ.toCNF false).flatMap fun c => (ψ.toCNF false).map c.or
  | .or φ ψ =>
    if pol then (φ.toCNF true).flatMap fun c => (ψ.toCNF true).map c.or
    else φ.toCNF false ++ ψ.toCNF false

private theorem forall_mem_flatMap_or_iff {V M : Type*} (I : Interpretation V M)
    (L₁ L₂ : List (DisjClause V)) :
    (∀ e ∈ L₁.flatMap (fun c => L₂.map c.or), e.Satisfies I) ↔
      (∀ c ∈ L₁, c.Satisfies I) ∨ (∀ d ∈ L₂, d.Satisfies I) := by
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · intro h
    by_cases h₁ : ∀ c ∈ L₁, c.Satisfies I
    · exact Or.inl h₁
    · push Not at h₁
      obtain ⟨c, hc, hnc⟩ := h₁
      exact Or.inr fun d hd =>
        ((DisjClause.satisfies_or I c d).mp (h _ ⟨c, hc, d, hd, rfl⟩)).resolve_left hnc
  · rintro (h₁ | h₂) _ ⟨c, hc, d, hd, rfl⟩
    · exact (DisjClause.satisfies_or I c d).mpr (Or.inl (h₁ c hc))
    · exact (DisjClause.satisfies_or I c d).mpr (Or.inr (h₂ d hd))

/-- Correctness of CNF conversion with semantic negation. -/
theorem satisfies_toCNF_iff {V M : Type*} (I : Interpretation V M) (pol : Bool)
    (φ : BoolSentence V) :
    (∀ c ∈ φ.toCNF pol, c.Satisfies I) ↔
      (if pol then φ.Satisfies I else ¬ φ.Satisfies I) := by
  induction φ generalizing pol with
  | atom ψ => cases pol <;> simp [BoolSentence.toCNF, Sentence.satisfies_semNeg_iff]
  | neg ψ ih => cases pol <;> simp [BoolSentence.toCNF, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    cases pol
    · simp only [BoolSentence.toCNF, Bool.false_eq_true, ↓reduceIte, forall_mem_flatMap_or_iff,
        BoolSentence.satisfies_and, not_and_or]
      simp [ih₁ false, ih₂ false]
    · simp only [BoolSentence.toCNF, ↓reduceIte, List.mem_append, or_imp, forall_and,
        BoolSentence.satisfies_and]
      simp [ih₁ true, ih₂ true]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    cases pol
    · simp only [BoolSentence.toCNF, Bool.false_eq_true, ↓reduceIte, List.mem_append, or_imp,
        forall_and, BoolSentence.satisfies_or, not_or]
      simp [ih₁ false, ih₂ false]
    · simp only [BoolSentence.toCNF, ↓reduceIte, forall_mem_flatMap_or_iff,
        BoolSentence.satisfies_or]
      simp [ih₁ true, ih₂ true]

/-- Positive-polarity CNF equivalence for Boolean sentences. -/
@[simp]
theorem satisfies_toCNF_true_iff {V M : Type*} (I : Interpretation V M) (φ : BoolSentence V) :
    (∀ c ∈ φ.toCNF true, c.Satisfies I) ↔ φ.Satisfies I := by
  simpa using satisfies_toCNF_iff I true φ

/-- Every Boolean theory is model-equivalent to a family of disjunctive clauses. -/
theorem exists_disjFamily_equiv_boolTheory.{u, w} {V : Type u} (Γ : BoolTheory V) :
    ∃ (ι : Type u) (Φ : ι → DisjClause V),
      ∀ (M : Type w) (I : Interpretation V M), Γ.Satisfies I ↔ ∀ i : ι, (Φ i).Satisfies I := by
  refine ⟨Σ φ : Γ, {c : DisjClause V // c ∈ φ.1.toCNF true}, fun p => p.2.1, fun M I => ?_⟩
  simp only [BoolTheory.satisfies_iff, Sigma.forall, Subtype.forall]
  exact ⟨fun h φ hφ c hc => (satisfies_toCNF_true_iff I φ).mpr (h φ hφ) c hc,
    fun h φ hφ => (satisfies_toCNF_true_iff I φ).mp (h φ hφ)⟩

/-! ### Atomic Components -/

/-- A theory `Δ` is an atomic component of a clause family `Φ` if `Δ` is obtained by selecting
one atomic disjunct from each clause `Φ i`. -/
def IsAtomicComponent {ι V : Type*} (Φ : ι → DisjClause V) (Δ : Theory V) : Prop :=
  ∃ f : ∀ i : ι, Fin (Φ i).len, Δ = Set.range (fun i => (Φ i).lit (f i))

/-- Characterization of `IsAtomicComponent`. -/
theorem isAtomicComponent_iff {ι V : Type*} (Φ : ι → DisjClause V) (Δ : Theory V) :
    IsAtomicComponent Φ Δ ↔
      ∃ f : ∀ i : ι, Fin (Φ i).len, Δ = Set.range (fun i => (Φ i).lit (f i)) := Iff.rfl

/-- The set `At(Φ)` of all atomic components of a disjunctive clause family `Φ`. -/
def atomicComponents {ι V : Type*} (Φ : ι → DisjClause V) : Set (Theory V) :=
  {Δ | IsAtomicComponent Φ Δ}

/-- Definitional equation for `atomicComponents`. -/
theorem atomicComponents_def {ι V : Type*} (Φ : ι → DisjClause V) :
    atomicComponents Φ = {Δ | IsAtomicComponent Φ Δ} := by rfl

/-- Membership characterization for `atomicComponents`. -/
@[simp]
theorem mem_atomicComponents_iff {ι V : Type*} {Φ : ι → DisjClause V} {Δ : Theory V} :
    Δ ∈ atomicComponents Φ ↔ IsAtomicComponent Φ Δ := Iff.rfl

/-- A model satisfies a family of disjunctive clauses iff it satisfies some atomic component. -/
theorem satisfies_disjFamily_iff_exists_atomicComponent {ι V M : Type*}
    (Φ : ι → DisjClause V) (I : Interpretation V M) :
    (∀ i : ι, (Φ i).Satisfies I) ↔ ∃ Δ ∈ atomicComponents Φ, Δ.Satisfies I := by
  constructor
  · intro h
    choose f hf using h
    exact ⟨Set.range (fun i => (Φ i).lit (f i)), ⟨f, rfl⟩,
      (Theory.satisfies_iff _ _).mpr fun _ ⟨i, hi⟩ => hi ▸ hf i⟩
  · rintro ⟨Δ, ⟨f, rfl⟩, hΔ⟩ i
    exact ⟨f i, (Theory.satisfies_iff I _).mp hΔ _ ⟨i, rfl⟩⟩

/-- The spectrum of a Boolean theory equivalent to a clause family `Φ` is the union of the
$S^\dagger(\mathrm{card})$-spectra of the atomic components of `Φ`. -/
theorem boolSpectrum_eq_iUnion_atomicComponents {ι V : Type*} {Γ : BoolTheory V}
    {Φ : ι → DisjClause V}
    (hequiv : ∀ (M : Type) (I : Interpretation V M),
      Γ.Satisfies I ↔ ∀ i : ι, (Φ i).Satisfies I) :
    boolSpectrum Γ = ⋃ Δ ∈ atomicComponents Φ, spectrum Δ := by
  ext n
  simp only [mem_boolSpectrum_iff_satisfiableOn_fin, BoolTheory.satisfiableOn_iff,
    Set.mem_iUnion, mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff, exists_prop]
  exact ⟨fun ⟨I, hI⟩ => let ⟨Δ, hΔ, hs⟩ :=
      (satisfies_disjFamily_iff_exists_atomicComponent Φ I).mp ((hequiv (Fin n) I).mp hI);
      ⟨Δ, hΔ, I, hs⟩,
    fun ⟨Δ, hΔ, I, hs⟩ => ⟨I, (hequiv (Fin n) I).mpr
      ((satisfies_disjFamily_iff_exists_atomicComponent Φ I).mpr ⟨Δ, hΔ, hs⟩)⟩⟩

/-- Every Boolean theory has spectrum equal to the union of the spectra of the atomic components
of an equivalent disjunctive clause family. -/
theorem exists_atomicComponents_boolSpectrum_eq.{u} {V : Type u} (Γ : BoolTheory V) :
    ∃ (ι : Type u) (Φ : ι → DisjClause V),
      boolSpectrum Γ = ⋃ Δ ∈ atomicComponents Φ, spectrum Δ := by
  obtain ⟨ι, Φ, hequiv⟩ := exists_disjFamily_equiv_boolTheory.{u, 0} Γ
  exact ⟨ι, Φ, boolSpectrum_eq_iUnion_atomicComponents hequiv⟩

/-! ### Spectral Subbasis, Topological Basis, and Topology Theorem -/

/-- The spectral subbasis $\mathcal{B} = \{E_2\} \cup \{T_n : n \in \mathbb{N}^+\}$. -/
def spectralSubbasis : Set (Set ℕ+) :=
  {evenTailSpectrum 2} ∪ Set.range tailSpectrum

/-- Definitional equation for `spectralSubbasis`. -/
theorem spectralSubbasis_def :
    spectralSubbasis = {evenTailSpectrum 2} ∪ Set.range tailSpectrum := by rfl

/-- Membership characterization for `spectralSubbasis`. -/
@[simp]
theorem mem_spectralSubbasis_iff {U : Set ℕ+} :
    U ∈ spectralSubbasis ↔ U = evenTailSpectrum 2 ∨ ∃ k : ℕ+, tailSpectrum k = U := Iff.rfl

/-- The spectral topology $\mathcal{T}$ on $\mathbb{N}^+$ generated by `spectralSubbasis`. -/
@[instance_reducible]
def spectralTopology : TopologicalSpace ℕ+ :=
  TopologicalSpace.generateFrom spectralSubbasis

/-- Definitional equation for `spectralTopology`. -/
theorem spectralTopology_def :
    spectralTopology = TopologicalSpace.generateFrom spectralSubbasis := by rfl

/-- Every tail spectrum $T_k$ is open in `spectralTopology`. -/
theorem isOpen_tailSpectrum (k : ℕ+) : @IsOpen ℕ+ spectralTopology (tailSpectrum k) :=
  TopologicalSpace.GenerateOpen.basic _ (Or.inr ⟨k, rfl⟩)

/-- Every even-tail spectrum $E_k$ is open in `spectralTopology`. -/
theorem isOpen_evenTailSpectrum (k : ℕ+) : @IsOpen ℕ+ spectralTopology (evenTailSpectrum k) := by
  rw [← evenTailSpectrum_two_inter_tailSpectrum k]
  exact @IsOpen.inter ℕ+ spectralTopology _ _
    (TopologicalSpace.GenerateOpen.basic _ (Or.inl rfl)) (isOpen_tailSpectrum k)

/-- Every $S^\dagger(\mathrm{card})$-spectrum is open in `spectralTopology`. -/
theorem isOpen_of_isSpectrum {U : Set ℕ+} (hU : IsSpectrum U) :
    @IsOpen ℕ+ spectralTopology U := by
  let _ := spectralTopology
  rcases (isSpectrum_iff U).mp hU with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact isOpen_empty
  · exact isOpen_tailSpectrum k
  · exact isOpen_evenTailSpectrum k

/-- The $S^\dagger(\mathrm{card})$-spectra form a topological basis for `spectralTopology`. -/
theorem isTopologicalBasis_isSpectrum :
    @TopologicalSpace.IsTopologicalBasis ℕ+ spectralTopology {U : Set ℕ+ | IsSpectrum U} := by
  refine @TopologicalSpace.IsTopologicalBasis.mk ℕ+ spectralTopology _
    (fun t₁ ht₁ t₂ ht₂ _ hx => ⟨t₁ ∩ t₂, IsSpectrum.inter ht₁ ht₂, hx, Set.Subset.rfl⟩)
    (Set.eq_univ_iff_forall.mpr fun _ => Set.mem_sUnion.mpr
      ⟨tailSpectrum 1, (isSpectrum_iff _).mpr (Or.inr (Or.inl ⟨1, rfl⟩)), by simp⟩)
    (TopologicalSpace.ext_iff.mpr fun U => ⟨fun hU => ?_, fun hU => ?_⟩)
  · let _ := TopologicalSpace.generateFrom {U : Set ℕ+ | IsSpectrum U}
    induction hU with
    | basic s hs =>
      rcases hs with rfl | ⟨k, rfl⟩
      · exact TopologicalSpace.GenerateOpen.basic _
          ((isSpectrum_iff _).mpr (Or.inr (Or.inr ⟨2, rfl⟩)))
      · exact TopologicalSpace.GenerateOpen.basic _
          ((isSpectrum_iff _).mpr (Or.inr (Or.inl ⟨k, rfl⟩)))
    | univ => exact isOpen_univ
    | inter _ _ _ _ ih₁ ih₂ => exact ih₁.inter ih₂
    | sUnion _ _ ih => exact isOpen_sUnion ih
  · let _ := spectralTopology
    induction hU with
    | basic s hs => exact isOpen_of_isSpectrum hs
    | univ => exact isOpen_univ
    | inter _ _ _ _ ih₁ ih₂ => exact ih₁.inter ih₂
    | sUnion _ _ ih => exact isOpen_sUnion ih

private theorem biUnion_tail_of_nonempty {A : Set ℕ+} (hA : A.Nonempty) :
    ∃ a : ℕ+, (⋃ k ∈ A, tailSpectrum k) = tailSpectrum a := by
  obtain ⟨a, haA, ha_min⟩ := wellFounded_lt.has_min A hA
  refine ⟨a, Set.ext fun n => ?_⟩
  simp only [Set.mem_iUnion, exists_prop, mem_tailSpectrum]
  exact ⟨fun ⟨k, hk, hkn⟩ => le_trans (not_lt.mp (ha_min k hk)) hkn, fun han => ⟨a, haA, han⟩⟩

private theorem biUnion_evenTail_of_nonempty {B : Set ℕ+} (hB : B.Nonempty) :
    ∃ b : ℕ+, (⋃ k ∈ B, evenTailSpectrum k) = evenTailSpectrum b := by
  obtain ⟨b, hbB, hb_min⟩ := wellFounded_lt.has_min B hB
  refine ⟨b, Set.ext fun n => ?_⟩
  simp only [Set.mem_iUnion, exists_prop, mem_evenTailSpectrum]
  exact ⟨fun ⟨k, hk, hkn, hev⟩ => ⟨le_trans (not_lt.mp (hb_min k hk)) hkn, hev⟩,
    fun hbn => ⟨b, hbB, hbn⟩⟩

/-- Every arbitrary union of $S^\dagger(\mathrm{card})$-spectra collapses to one of `∅`,
`tailSpectrum a`, `evenTailSpectrum b`, or `tailSpectrum a ∪ evenTailSpectrum b` with `b < a`. -/
theorem sUnion_isSpectrum_eq_explicit {S : Set (Set ℕ+)} (hS : ∀ U ∈ S, IsSpectrum U) :
    ⋃₀ S = ∅ ∨
      (∃ a : ℕ+, ⋃₀ S = tailSpectrum a) ∨
      (∃ b : ℕ+, ⋃₀ S = evenTailSpectrum b) ∨
      (∃ a b : ℕ+, b < a ∧ ⋃₀ S = tailSpectrum a ∪ evenTailSpectrum b) := by
  let A : Set ℕ+ := {k : ℕ+ | tailSpectrum k ∈ S}
  let B : Set ℕ+ := {k : ℕ+ | evenTailSpectrum k ∈ S}
  have hsplit : ⋃₀ S = (⋃ k ∈ A, tailSpectrum k) ∪ (⋃ k ∈ B, evenTailSpectrum k) := by
    ext n
    simp only [Set.mem_sUnion, Set.mem_union, Set.mem_iUnion, exists_prop, A, B, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨U, hUS, hnU⟩
      rcases (isSpectrum_iff U).mp (hS U hUS) with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact False.elim hnU
      · exact Or.inl ⟨k, hUS, hnU⟩
      · exact Or.inr ⟨k, hUS, hnU⟩
    · rintro (⟨k, hk, hn⟩ | ⟨k, hk, hn⟩)
      · exact ⟨tailSpectrum k, hk, hn⟩
      · exact ⟨evenTailSpectrum k, hk, hn⟩
  rw [hsplit]
  by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
  · obtain ⟨a, hUA⟩ := biUnion_tail_of_nonempty hA
    obtain ⟨b, hUB⟩ := biUnion_evenTail_of_nonempty hB
    rw [hUA, hUB]
    rcases le_or_gt a b with hab | hba
    · refine Or.inr (Or.inl ⟨a, Set.ext fun n => ?_⟩)
      simp only [Set.mem_union, mem_tailSpectrum, mem_evenTailSpectrum]
      exact ⟨fun h => h.elim id (fun hbn => le_trans hab hbn.1), Or.inl⟩
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, hba, rfl⟩))
  · obtain ⟨a, hUA⟩ := biUnion_tail_of_nonempty hA
    rw [hUA, Set.not_nonempty_iff_eq_empty.mp hB, Set.biUnion_empty, Set.union_empty]
    exact Or.inr (Or.inl ⟨a, rfl⟩)
  · obtain ⟨b, hUB⟩ := biUnion_evenTail_of_nonempty hB
    rw [Set.not_nonempty_iff_eq_empty.mp hA, Set.biUnion_empty, Set.empty_union, hUB]
    exact Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))
  · rw [Set.not_nonempty_iff_eq_empty.mp hA, Set.not_nonempty_iff_eq_empty.mp hB,
      Set.biUnion_empty, Set.biUnion_empty, Set.empty_union]
    exact Or.inl rfl

private def conjList : List (Sentence ℕ) → BoolSentence ℕ
  | [] => .atom (.all (.raw 0) (.raw 0))
  | φ :: L => .and (.atom φ) (conjList L)

private theorem satisfies_conjList_iff {M : Type} (I : Interpretation ℕ M) :
    ∀ L : List (Sentence ℕ), (conjList L).Satisfies I ↔ ∀ φ ∈ L, φ.Satisfies I
  | [] => by simp [conjList]
  | φ :: L => by
    simp only [conjList, BoolSentence.satisfies_and, BoolSentence.satisfies_atom,
      satisfies_conjList_iff, List.mem_cons, forall_eq_or_imp]

private def disjBoolList : List (BoolSentence ℕ) → BoolSentence ℕ
  | [] => .atom (.cardGt (.raw 0) (.raw 0))
  | φ :: L => .or φ (disjBoolList L)

private theorem satisfies_disjBoolList_iff {M : Type} (I : Interpretation ℕ M) :
    ∀ L : List (BoolSentence ℕ), (disjBoolList L).Satisfies I ↔ ∃ φ ∈ L, φ.Satisfies I
  | [] => by simp [disjBoolList]
  | φ :: L => by
    simp only [disjBoolList, BoolSentence.satisfies_or, satisfies_disjBoolList_iff, List.mem_cons,
      exists_eq_or_imp]

/-- Every finite union of $S^\dagger(\mathrm{card})$-spectra is realized by a Boolean theory. -/
theorem isBoolSpectrum_of_finite_iUnion {ι : Type*} [Finite ι] {U : ι → Set ℕ+}
    (hU : ∀ i, IsSpectrum (U i)) : IsBoolSpectrum (⋃ i, U i) := by
  classical
  let _ := Fintype.ofFinite ι
  choose Γ hΓ_fin hΓ_spec using fun i => (hU i).exists_finite_theory
  let ψ : ι → BoolSentence ℕ := fun i => conjList (hΓ_fin i).toFinset.toList
  have hψ : ∀ {M : Type} (I : Interpretation ℕ M) (i : ι),
      (ψ i).Satisfies I ↔ (Γ i).Satisfies I := fun I i => by
    simp [ψ, satisfies_conjList_iff, Set.Finite.mem_toFinset, Theory.satisfies_iff]
  let χ : BoolSentence ℕ := disjBoolList ((Finset.univ : Finset ι).toList.map ψ)
  refine ⟨{χ}, Set.ext fun n => ?_⟩
  simp only [mem_boolSpectrum_iff_satisfiableOn_fin, BoolTheory.satisfiableOn_iff,
    BoolTheory.satisfies_iff, Set.mem_singleton_iff, forall_eq, Set.mem_iUnion,
    satisfies_disjBoolList_iff, χ, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  refine ⟨fun ⟨I, _, ⟨i, rfl⟩, hi⟩ => ⟨i, ?_⟩, fun ⟨i, hi⟩ => ?_⟩
  · rw [← hΓ_spec i, mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff]
    exact ⟨I, (hψ I i).mp hi⟩
  · rw [← hΓ_spec i, mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff] at hi
    obtain ⟨I, hI⟩ := hi
    exact ⟨I, ψ i, ⟨i, rfl⟩, (hψ I i).mpr hI⟩

/-- Every Boolean-extension spectrum is open in `spectralTopology`. -/
theorem isOpen_boolSpectrum {V : Type*} (Γ : BoolTheory V) :
    @IsOpen ℕ+ spectralTopology (boolSpectrum Γ) := by
  obtain ⟨ι, Φ, hΓ⟩ := exists_atomicComponents_boolSpectrum_eq Γ
  rw [hΓ]
  let _ := spectralTopology
  exact isOpen_biUnion fun Δ _ => isOpen_of_isSpectrum (isSpectrum_spectrum Δ)

/-- Explicit characterization of open sets in `spectralTopology`. -/
theorem isOpen_iff_explicit (U : Set ℕ+) :
    @IsOpen ℕ+ spectralTopology U ↔
      U = ∅ ∨
        (∃ a : ℕ+, U = tailSpectrum a) ∨
        (∃ b : ℕ+, U = evenTailSpectrum b) ∨
        (∃ a b : ℕ+, b < a ∧ U = tailSpectrum a ∪ evenTailSpectrum b) := by
  let _ := spectralTopology
  constructor
  · intro hU
    obtain ⟨S, hS_sub, rfl⟩ := isTopologicalBasis_isSpectrum.open_iff_eq_sUnion.mp hU
    exact sUnion_isSpectrum_eq_explicit (fun W hW => hS_sub hW)
  · rintro (rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨a, b, _, rfl⟩)
    · exact isOpen_empty
    · exact isOpen_tailSpectrum a
    · exact isOpen_evenTailSpectrum b
    · exact (isOpen_tailSpectrum a).union (isOpen_evenTailSpectrum b)

/-- Every open set in `spectralTopology` is a Boolean-extension spectrum. -/
theorem isBoolSpectrum_of_isOpen {U : Set ℕ+} (hU : @IsOpen ℕ+ spectralTopology U) :
    IsBoolSpectrum U := by
  rcases (isOpen_iff_explicit U).mp hU with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨a, b, _, rfl⟩
  · simpa using isBoolSpectrum_of_finite_iUnion (ι := Empty) (U := Empty.elim) (fun e => e.elim)
  · simpa [Set.iUnion_const] using isBoolSpectrum_of_finite_iUnion (ι := Unit)
      (U := fun _ => tailSpectrum a) (fun _ => (isSpectrum_iff _).mpr (Or.inr (Or.inl ⟨a, rfl⟩)))
  · simpa [Set.iUnion_const] using isBoolSpectrum_of_finite_iUnion (ι := Unit)
      (U := fun _ => evenTailSpectrum b)
      (fun _ => (isSpectrum_iff _).mpr (Or.inr (Or.inr ⟨b, rfl⟩)))
  · have hfin := isBoolSpectrum_of_finite_iUnion (ι := Bool)
      (U := fun c => cond c (tailSpectrum a) (evenTailSpectrum b)) (fun c => by
        cases c <;> exact (isSpectrum_iff _).mpr (by simp))
    rwa [show (⋃ c : Bool, cond c (tailSpectrum a) (evenTailSpectrum b)) =
      tailSpectrum a ∪ evenTailSpectrum b by ext n; simp [or_comm]] at hfin

/-- A subset of `ℕ+` is a Boolean-extension spectrum iff it is open in `spectralTopology`. -/
theorem isBoolSpectrum_iff_isOpen (U : Set ℕ+) :
    IsBoolSpectrum U ↔ @IsOpen ℕ+ spectralTopology U :=
  ⟨fun ⟨Γ, hΓ⟩ => hΓ ▸ isOpen_boolSpectrum Γ, isBoolSpectrum_of_isOpen⟩

/-- The collection of Boolean-extension spectra equals the topology `spectralTopology`. -/
theorem setOf_isBoolSpectrum_eq_setOf_isOpen :
    {U : Set ℕ+ | IsBoolSpectrum U} = {U : Set ℕ+ | @IsOpen ℕ+ spectralTopology U} :=
  Set.ext isBoolSpectrum_iff_isOpen

/-- Explicit classification of Boolean-extension spectra. -/
theorem isBoolSpectrum_iff_explicit (U : Set ℕ+) :
    IsBoolSpectrum U ↔
      U = ∅ ∨
        (∃ a : ℕ+, U = tailSpectrum a) ∨
        (∃ b : ℕ+, U = evenTailSpectrum b) ∨
        (∃ a b : ℕ+, b < a ∧ U = tailSpectrum a ∪ evenTailSpectrum b) :=
  (isBoolSpectrum_iff_isOpen U).trans (isOpen_iff_explicit U)

/-- Set-level explicit classification of all Boolean-extension spectra. -/
theorem setOf_isBoolSpectrum_eq_explicit :
    {U : Set ℕ+ | IsBoolSpectrum U} =
      {∅} ∪ Set.range tailSpectrum ∪ Set.range evenTailSpectrum ∪
        {U : Set ℕ+ | ∃ a b : ℕ+, b < a ∧ U = tailSpectrum a ∪ evenTailSpectrum b} := by
  ext U
  simp only [Set.mem_ofPred_eq, isBoolSpectrum_iff_explicit, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_range, eq_comm]
  tauto

/-- The spectrum of any Boolean theory over an arbitrary raw-variable type `V` satisfies
`IsBoolSpectrum` (is realizable over `ℕ`). -/
theorem isBoolSpectrum_boolSpectrum {V : Type*} (Γ : BoolTheory V) :
    IsBoolSpectrum (boolSpectrum Γ) :=
  (isBoolSpectrum_iff_isOpen _).mpr (isOpen_boolSpectrum Γ)

/-- `IsBoolSpectrum U` holds iff `U` is the spectrum of a Boolean theory over variables in any
fixed universe `Type u`. -/
theorem isBoolSpectrum_iff_exists_type.{u} (U : Set ℕ+) :
    IsBoolSpectrum U ↔ ∃ (V : Type u) (Γ : BoolTheory V), boolSpectrum Γ = U := by
  refine ⟨fun ⟨Γ, hΓ⟩ => ?_, fun ⟨_, Γ, hΓ⟩ => hΓ ▸ isBoolSpectrum_boolSpectrum Γ⟩
  let e : ℕ ≃ ULift.{u} ℕ := Equiv.ulift.symm
  exact ⟨ULift.{u} ℕ, mapBoolSentence e '' Γ, hΓ ▸ boolSpectrum_map_equiv e Γ⟩

/-! ### Alexandrov Discreteness and Separation Properties -/

/-- For an odd positive integer `n`, `tailSpectrum n` is contained in every open set containing
`n`. -/
theorem tailSpectrum_subset_of_isOpen_of_mem {n : ℕ+} (hn : Odd (n : ℕ))
    {U : Set ℕ+} (hU : @IsOpen ℕ+ spectralTopology U) (hnU : n ∈ U) : tailSpectrum n ⊆ U := by
  let _ := spectralTopology
  obtain ⟨V, hV_spec, hnV, hVU⟩ := isTopologicalBasis_isSpectrum.exists_subset_of_mem_open hnU hU
  rcases (isSpectrum_iff V).mp hV_spec with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact False.elim hnV
  · rw [mem_tailSpectrum] at hnV
    exact fun _ hm => hVU (mem_tailSpectrum.mpr (le_trans hnV (mem_tailSpectrum.mp hm)))
  · exact absurd (mem_evenTailSpectrum.mp hnV).2 (Nat.not_even_iff_odd.mpr hn)

/-- For any `n`, `evenTailSpectrum n` is contained in every open set containing `n`. -/
theorem evenTailSpectrum_subset_of_isOpen_of_mem {n : ℕ+}
    {U : Set ℕ+} (hU : @IsOpen ℕ+ spectralTopology U) (hnU : n ∈ U) :
    evenTailSpectrum n ⊆ U := by
  let _ := spectralTopology
  obtain ⟨V, hV_spec, hnV, hVU⟩ := isTopologicalBasis_isSpectrum.exists_subset_of_mem_open hnU hU
  rcases (isSpectrum_iff V).mp hV_spec with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact False.elim hnV
  · rw [mem_tailSpectrum] at hnV
    exact fun _ hm => hVU (mem_tailSpectrum.mpr (le_trans hnV (mem_evenTailSpectrum.mp hm).1))
  · rw [mem_evenTailSpectrum] at hnV
    exact fun _ hm => hVU (mem_evenTailSpectrum.mpr
      ⟨le_trans hnV.1 (mem_evenTailSpectrum.mp hm).1, (mem_evenTailSpectrum.mp hm).2⟩)

/-- For odd `n`, the least open neighborhood of `n` in `spectralTopology` is `tailSpectrum n`. -/
theorem nhdsKer_singleton_eq_of_odd {n : ℕ+} (hn : Odd (n : ℕ)) :
    @nhdsKer ℕ+ spectralTopology {n} = tailSpectrum n := by
  let _ := spectralTopology
  refine le_antisymm (nhdsKer_minimal (Set.singleton_subset_iff.mpr
    (mem_tailSpectrum.mpr le_rfl)) (isOpen_tailSpectrum n)) (fun m hm => ?_)
  rw [nhdsKer_def]
  simp only [Set.mem_sInter, Set.mem_ofPred_eq, Set.singleton_subset_iff, and_imp]
  exact fun U hU hnU => tailSpectrum_subset_of_isOpen_of_mem hn hU hnU hm

/-- For even `n`, the least open neighborhood of `n` in `spectralTopology` is
`evenTailSpectrum n`. -/
theorem nhdsKer_singleton_eq_of_even {n : ℕ+} (hn : Even (n : ℕ)) :
    @nhdsKer ℕ+ spectralTopology {n} = evenTailSpectrum n := by
  let _ := spectralTopology
  refine le_antisymm (nhdsKer_minimal (Set.singleton_subset_iff.mpr
    (mem_evenTailSpectrum.mpr ⟨le_rfl, hn⟩)) (isOpen_evenTailSpectrum n)) (fun m hm => ?_)
  rw [nhdsKer_def]
  simp only [Set.mem_sInter, Set.mem_ofPred_eq, Set.singleton_subset_iff, and_imp]
  exact fun U hU hnU => evenTailSpectrum_subset_of_isOpen_of_mem hU hnU hm

/-- `spectralTopology` is Alexandrov-discrete (closed under arbitrary intersections of open
sets). -/
theorem alexandrovDiscrete_spectralTopology : @AlexandrovDiscrete ℕ+ spectralTopology := by
  let _ := spectralTopology
  refine ⟨fun S hS => isTopologicalBasis_isSpectrum.isOpen_iff.mpr fun n hn => ?_⟩
  rcases Nat.even_or_odd (n : ℕ) with hn_even | hn_odd
  · exact ⟨evenTailSpectrum n, (isSpectrum_iff _).mpr (Or.inr (Or.inr ⟨n, rfl⟩)),
      mem_evenTailSpectrum.mpr ⟨le_rfl, hn_even⟩, fun _ hm => Set.mem_sInter.mpr fun U hUS =>
        evenTailSpectrum_subset_of_isOpen_of_mem (hS U hUS) (Set.mem_sInter.mp hn U hUS) hm⟩
  · exact ⟨tailSpectrum n, (isSpectrum_iff _).mpr (Or.inr (Or.inl ⟨n, rfl⟩)),
      mem_tailSpectrum.mpr le_rfl, fun _ hm => Set.mem_sInter.mpr fun U hUS =>
        tailSpectrum_subset_of_isOpen_of_mem hn_odd (hS U hUS) (Set.mem_sInter.mp hn U hUS) hm⟩

/-- `spectralTopology` is a $T_0$ topological space. -/
theorem t0Space_spectralTopology : @T0Space ℕ+ spectralTopology := by
  let _ := spectralTopology
  rw [t0Space_iff_exists_isOpen_xor_mem]
  intro x y hxy
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨tailSpectrum y, isOpen_tailSpectrum y, Or.inr ⟨mem_tailSpectrum.mpr le_rfl,
      fun h => not_le_of_gt hlt (mem_tailSpectrum.mp h)⟩⟩
  · exact ⟨tailSpectrum x, isOpen_tailSpectrum x, Or.inl ⟨mem_tailSpectrum.mpr le_rfl,
      fun h => not_le_of_gt hgt (mem_tailSpectrum.mp h)⟩⟩

/-- `spectralTopology` is not a $T_1$ topological space. -/
theorem not_t1Space_spectralTopology : ¬ @T1Space ℕ+ spectralTopology := by
  let _ := spectralTopology
  rw [t1Space_iff_exists_open]
  intro h
  obtain ⟨U, hUo, h1, h2⟩ := h (show (1 : ℕ+) ≠ 2 by decide)
  exact h2 (tailSpectrum_subset_of_isOpen_of_mem (by decide) hUo h1 (by simp))

end Papers.arxiv_2609_24902
