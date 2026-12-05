module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Ding, "Preservation and definability
   for the fluted fragment", arXiv:2607.12970, https://arxiv.org/abs/2607.12970. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12970.Defs

/-!
# Rank-Bounded Type Codes, Characteristic Formulas, and Canonical Forests

This module formalizes Section 3.1 and Section 3.2 of the paper: atomic types, rank-bounded
type codes, finiteness of type codes, existential-positive characteristic formulas, basic
properties of characteristic formulas and type-code equality, the canonical forest `T_A^n` and
structure `C_A^n`, the canonical-query property, local exactness on consecutive parent-child
segments, and relation breaking in disjoint copies of the canonical forest.

## Main declarations

- `At`, `atomicType`, `mem_atomicType_iff`: fluted atoms at level `m` and atomic types.
- `TypeCode`, `typeCode`, `typeCodeAt`, `succTypeCodes`: rank-bounded type codes.
- `typeCode_finite`, `instFiniteTypeCode`: finiteness of rank-`k` type codes at level `m`.
- `charFormula`, `charFormulaOf`, `posCharSentence`: positive characteristic formulas and
  sentences, proved primitive-positive and of quantifier rank at most `k`.
- `chi_basic_realize`, `chi_basic_eq_typeCode`, `posCharSentence_realize`: basic properties of
  characteristic formulas and atomic harmony / forth / back for equal type codes.
- `ForestNodeAt`, `ForestNode`, `CanonicalForest`, `CanonicalForestIn`, `canonicalForestEquiv`,
  `ForestParent`, `ForestIsRoot`, `forestLabel`, `forestLabelHom`: canonical forest `T_A^n` and
  structure `C_A^n`.
- `canonical_query`, `canonical_self_realize`: canonical-query characterization of `Θ_A^n`.
- `local_exact`, `break_copy_union`: local exactness and relation breaking in disjoint copies.

## Source correspondence

- `main.tex` (`arXiv:2607.12970`):
  - Section 3.1 (`sec:types`): `def:atomic-type`, `def:type-code`, `lem:type-finite`,
    `def:characteristic-formula`, `lem:chi-basic`.
  - Section 3.2 (`sec:canonical`): `def:canonical-structure`, `lem:canonical-query`,
    `prop:local-exact`, `prop:break`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_12970

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Atomic Types and Rank-Bounded Type Codes -/

section TypeCodes

/-- Fluted atoms available at level `m`: relation symbols `R` of arity `r ≤ m`. -/
abbrev At (L : Language.{u, v}) (m : ℕ) : Type v :=
  Σ r : Fin (m + 1), L.Relations r.1

/-- The atomic type `at_A(a)` of a tuple `a : Fin m → A` in an `L`-structure `A`
(`def:atomic-type`). -/
def atomicType (L : Language.{u, v}) (A : Type w) [L.Structure A] {m : ℕ}
    (a : Fin m → A) : Set (At L m) :=
  {α | Structure.RelMap α.2 (suffixTuple (Nat.lt_succ_iff.mp α.1.2) a)}

theorem atomicType_def (L : Language.{u, v}) (A : Type w) [L.Structure A] {m : ℕ}
    (a : Fin m → A) :
    atomicType L A a =
      {α | Structure.RelMap α.2 (suffixTuple (Nat.lt_succ_iff.mp α.1.2) a)} := by
  rfl

@[simp]
theorem mem_atomicType_iff (L : Language.{u, v}) (A : Type w) [L.Structure A] {m : ℕ}
    (a : Fin m → A) (α : At L m) :
    α ∈ atomicType L A a ↔
      Structure.RelMap α.2 (suffixTuple (Nat.lt_succ_iff.mp α.1.2) a) := by
  rfl

/-- Potential rank-`k` type codes at level `m` (`def:type-code`). -/
abbrev TypeCode (L : Language.{u, v}) : ℕ → ℕ → Type v
  | m, 0 => Set (At L m)
  | m, k + 1 => Set (At L m) × Set (TypeCode L (m + 1) k)

/-- The rank-`k` type code `tp_A^k(a)` of a tuple `a : Fin m → A` (`eq:type-code`). -/
def typeCode (L : Language.{u, v}) (A : Type w) [L.Structure A] :
    ∀ (k : ℕ) {m : ℕ}, (Fin m → A) → TypeCode L m k
  | 0, _, a => atomicType L A a
  | k + 1, _, a =>
      (atomicType L A a, Set.range fun b : A ↦ typeCode L A k (Fin.snoc a b))

@[simp]
theorem typeCode_zero (L : Language.{u, v}) (A : Type w) [L.Structure A] {m : ℕ}
    (a : Fin m → A) :
    typeCode L A 0 a = atomicType L A a := by
  rfl

@[simp]
theorem typeCode_succ (L : Language.{u, v}) (A : Type w) [L.Structure A] (k : ℕ) {m : ℕ}
    (a : Fin m → A) :
    typeCode L A (k + 1) a =
      (atomicType L A a, Set.range fun b : A ↦ typeCode L A k (Fin.snoc a b)) := by
  rfl

/-- The atomic-type component of a rank-`k` type code at level `m`. -/
def typeCodeAt {L : Language.{u, v}} {m : ℕ} : ∀ {k : ℕ}, TypeCode L m k → Set (At L m)
  | 0, t => t
  | _ + 1, t => t.1

@[simp]
theorem typeCodeAt_zero {L : Language.{u, v}} {m : ℕ} (t : TypeCode L m 0) :
    typeCodeAt t = t := by
  rfl

@[simp]
theorem typeCodeAt_succ {L : Language.{u, v}} {m k : ℕ} (t : TypeCode L m (k + 1)) :
    typeCodeAt t = t.1 := by
  rfl

@[simp]
theorem typeCodeAt_typeCode (L : Language.{u, v}) (A : Type w) [L.Structure A] (k : ℕ)
    {m : ℕ} (a : Fin m → A) :
    typeCodeAt (typeCode L A k a) = atomicType L A a := by
  cases k <;> rfl

/-- The successor type-code set `Succ(t)` of a rank-`(k + 1)` type code (`def:type-code`). -/
def succTypeCodes {L : Language.{u, v}} {m k : ℕ} (t : TypeCode L m (k + 1)) :
    Set (TypeCode L (m + 1) k) :=
  t.2

theorem succTypeCodes_def {L : Language.{u, v}} {m k : ℕ} (t : TypeCode L m (k + 1)) :
    succTypeCodes t = t.2 := by
  rfl

theorem mem_succTypeCodes_typeCode_iff (L : Language.{u, v}) (A : Type w) [L.Structure A]
    {k m : ℕ} (a : Fin m → A) (s : TypeCode L (m + 1) k) :
    s ∈ succTypeCodes (typeCode L A (k + 1) a) ↔
      ∃ b : A, typeCode L A k (Fin.snoc a b) = s := by
  rfl

/-- Level-`m` atoms form a finite type when the relational signature is finite. -/
scoped instance instFiniteAt (L : Language.{u, v}) [Finite (Σ r, L.Relations r)] (m : ℕ) :
    Finite (At L m) := by
  refine Finite.of_injective (fun α : At L m ↦ (⟨α.1.1, α.2⟩ : Σ r, L.Relations r)) ?_
  rintro ⟨⟨r₁, hr₁⟩, R₁⟩ ⟨⟨r₂, hr₂⟩, R₂⟩ h
  simp only [Sigma.mk.inj_iff] at h
  obtain ⟨hr, hR⟩ := h
  subst hr
  cases hR
  rfl

/-- Finiteness of rank-`k` type codes at level `m` (`lem:type-finite`). -/
theorem typeCode_finite (L : Language.{u, v}) [Finite (Σ r, L.Relations r)] :
    ∀ (m k : ℕ), Finite (TypeCode L m k)
  | m, 0 => by
      change Finite (Set (At L m))
      infer_instance
  | m, k + 1 => by
      change Finite (Set (At L m) × Set (TypeCode L (m + 1) k))
      have : Finite (TypeCode L (m + 1) k) := typeCode_finite L (m + 1) k
      infer_instance

scoped instance instFiniteTypeCode (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (m k : ℕ) : Finite (TypeCode L m k) :=
  typeCode_finite L m k

end TypeCodes

/-! ### Positive Characteristic Formulas -/

section CharacteristicFormulas

private noncomputable def finiteSetList {α : Type*} [Finite α] (s : Set α) : List α :=
  s.toFinite.toFinset.toList

private theorem mem_finiteSetList_iff {α : Type*} [Finite α] (s : Set α) (x : α) :
    x ∈ finiteSetList s ↔ x ∈ s := by
  dsimp only [finiteSetList]
  rw [Finset.mem_toList, Set.Finite.mem_toFinset]

/-- Positive characteristic formula `χ_t^{m, k}` (`def:characteristic-formula`,
`eq:characteristic-formula`). -/
noncomputable def charFormula (L : Language.{u, v}) [Finite (Σ r, L.Relations r)] :
    ∀ (m k : ℕ), TypeCode L m k → FlutedFormula L m
  | m, 0, t =>
      FlutedFormula.bigAnd
        ((finiteSetList t).map fun α ↦ FlutedFormula.rel (Nat.lt_succ_iff.mp α.1.2) α.2)
  | m, k + 1, t =>
      .and (charFormula L m 0 t.1)
        (FlutedFormula.bigAnd
          ((finiteSetList t.2).map fun s ↦ .ex (charFormula L (m + 1) k s)))

private theorem charFormula_zero_def (L : Language.{u, v}) [Finite (Σ r, L.Relations r)] (m : ℕ)
    (t : TypeCode L m 0) :
    charFormula L m 0 t =
      FlutedFormula.bigAnd
        ((finiteSetList t).map fun α ↦ FlutedFormula.rel (Nat.lt_succ_iff.mp α.1.2) α.2) :=
  charFormula.eq_1 L m t

private theorem charFormula_succ_def (L : Language.{u, v}) [Finite (Σ r, L.Relations r)] (m k : ℕ)
    (t : TypeCode L m (k + 1)) :
    charFormula L m (k + 1) t =
      .and (charFormula L m 0 t.1)
        (FlutedFormula.bigAnd
          ((finiteSetList t.2).map fun s ↦ .ex (charFormula L (m + 1) k s))) :=
  charFormula.eq_2 L m k t

/-- Positive characteristic formula `χ_{A, a}^k` associated with tuple `a` in `A`. -/
noncomputable def charFormulaOf (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] (k : ℕ) {m : ℕ} (a : Fin m → A) : FlutedFormula L m :=
  charFormula L m k (typeCode L A k a)

theorem charFormulaOf_def (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] (k : ℕ) {m : ℕ} (a : Fin m → A) :
    charFormulaOf L A k a = charFormula L m k (typeCode L A k a) := by
  rfl

/-- Rank-`n` positive characteristic sentence `Θ_A^n` (`def:characteristic-formula`). -/
noncomputable def posCharSentence (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] (n : ℕ) : FlutedSentence L :=
  charFormulaOf L A n Fin.elim0

theorem posCharSentence_def (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] (n : ℕ) :
    posCharSentence L A n = charFormulaOf L A n Fin.elim0 := by
  rfl

theorem charFormula_isPrimitivePositive (L : Language.{u, v}) [Finite (Σ r, L.Relations r)] :
    ∀ (m k : ℕ) (t : TypeCode L m k), (charFormula L m k t).IsPrimitivePositive
  | m, 0, t => by
      rw [charFormula_zero_def]
      refine FlutedFormula.isPrimitivePositive_bigAnd ?_
      intro φ hφ
      rw [List.mem_map] at hφ
      obtain ⟨α, _, rfl⟩ := hφ
      exact .rel _ _
  | m, k + 1, t => by
      rw [charFormula_succ_def]
      refine .and (charFormula_isPrimitivePositive L m 0 t.1) ?_
      refine FlutedFormula.isPrimitivePositive_bigAnd ?_
      intro φ hφ
      rw [List.mem_map] at hφ
      obtain ⟨s, _, rfl⟩ := hφ
      exact .ex (charFormula_isPrimitivePositive L (m + 1) k s)

theorem charFormula_isExistentialPositive (L : Language.{u, v})
    [Finite (Σ r, L.Relations r)] (m k : ℕ) (t : TypeCode L m k) :
    (charFormula L m k t).IsExistentialPositive :=
  (charFormula_isPrimitivePositive L m k t).isExistentialPositive

theorem charFormula_quantifierRank_le (L : Language.{u, v}) [Finite (Σ r, L.Relations r)] :
    ∀ (m k : ℕ) (t : TypeCode L m k), (charFormula L m k t).quantifierRank ≤ k
  | m, 0, t => by
      rw [charFormula_zero_def]
      refine FlutedFormula.quantifierRank_bigAnd_le ?_
      intro φ hφ
      rw [List.mem_map] at hφ
      obtain ⟨α, _, rfl⟩ := hφ
      simp
  | m, k + 1, t => by
      rw [charFormula_succ_def, FlutedFormula.quantifierRank_and, max_le_iff]
      refine ⟨le_trans (charFormula_quantifierRank_le L m 0 t.1) (Nat.zero_le _), ?_⟩
      refine FlutedFormula.quantifierRank_bigAnd_le ?_
      intro φ hφ
      rw [List.mem_map] at hφ
      obtain ⟨s, _, rfl⟩ := hφ
      rw [FlutedFormula.quantifierRank_ex]
      exact Nat.succ_le_succ (charFormula_quantifierRank_le L (m + 1) k s)

@[simp]
theorem realize_charFormula_zero_iff (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] (m : ℕ) (t : TypeCode L m 0) (a : Fin m → A) :
    (charFormula L m 0 t).Realize a ↔ t ⊆ atomicType L A a := by
  rw [charFormula_zero_def, FlutedFormula.realize_bigAnd]
  constructor
  · intro h α hα
    have hmem : FlutedFormula.rel (Nat.lt_succ_iff.mp α.1.2) α.2 ∈
        ((finiteSetList t).map
          fun α : At L m ↦ FlutedFormula.rel (Nat.lt_succ_iff.mp α.1.2) α.2) := by
      rw [List.mem_map]
      exact ⟨α, (mem_finiteSetList_iff t α).2 hα, rfl⟩
    exact (FlutedFormula.realize_rel _ _ _).1 (h _ hmem)
  · intro h φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨α, hα, rfl⟩ := hφ
    rw [mem_finiteSetList_iff] at hα
    exact (FlutedFormula.realize_rel _ _ _).2 (h hα)

@[simp]
theorem realize_charFormula_succ_iff (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] (m k : ℕ) (t : TypeCode L m (k + 1)) (a : Fin m → A) :
    (charFormula L m (k + 1) t).Realize a ↔
      t.1 ⊆ atomicType L A a ∧
        ∀ s ∈ t.2, ∃ b : A, (charFormula L (m + 1) k s).Realize (Fin.snoc a b) := by
  rw [charFormula_succ_def, FlutedFormula.realize_and, realize_charFormula_zero_iff,
    FlutedFormula.realize_bigAnd]
  refine and_congr Iff.rfl ⟨fun h s hs ↦ ?_, fun h φ hφ ↦ ?_⟩
  · have hmem : FlutedFormula.ex (charFormula L (m + 1) k s) ∈
        ((finiteSetList t.2).map
          fun s : TypeCode L (m + 1) k ↦ .ex (charFormula L (m + 1) k s)) := by
      rw [List.mem_map]
      exact ⟨s, (mem_finiteSetList_iff t.2 s).2 hs, rfl⟩
    exact (FlutedFormula.realize_ex _ _).1 (h _ hmem)
  · rw [List.mem_map] at hφ
    obtain ⟨s, hs, rfl⟩ := hφ
    rw [mem_finiteSetList_iff] at hs
    exact (FlutedFormula.realize_ex _ _).2 (h s hs)

theorem realize_charFormula_typeCodeAt_subset (L : Language.{u, v})
    [Finite (Σ r, L.Relations r)] (A : Type w) [L.Structure A] {m k : ℕ}
    {t : TypeCode L m k} {a : Fin m → A} (h : (charFormula L m k t).Realize a) :
    typeCodeAt t ⊆ atomicType L A a := by
  cases k with
  | zero => exact (realize_charFormula_zero_iff L A m t a).1 h
  | succ k' => exact ((realize_charFormula_succ_iff L A m k' t a).1 h).1

theorem posCharSentence_isPrimitivePositive (L : Language.{u, v})
    [Finite (Σ r, L.Relations r)] (A : Type w) [L.Structure A] (n : ℕ) :
    (posCharSentence L A n).IsPrimitivePositive :=
  charFormula_isPrimitivePositive L 0 n _

theorem posCharSentence_isExistentialPositive (L : Language.{u, v})
    [Finite (Σ r, L.Relations r)] (A : Type w) [L.Structure A] (n : ℕ) :
    (posCharSentence L A n).IsExistentialPositive :=
  charFormula_isExistentialPositive L 0 n _

theorem posCharSentence_quantifierRank_le (L : Language.{u, v})
    [Finite (Σ r, L.Relations r)] (A : Type w) [L.Structure A] (n : ℕ) :
    (posCharSentence L A n).quantifierRank ≤ n :=
  charFormula_quantifierRank_le L 0 n _

/-- Realization of characteristic formulas by their defining tuples (`lem:chi-basic`(i)). -/
theorem chi_basic_realize (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] :
    ∀ (k : ℕ) {m : ℕ} (a : Fin m → A), (charFormulaOf L A k a).Realize a
  | 0, m, a => by
      rw [charFormulaOf_def, typeCode_zero, realize_charFormula_zero_iff]
  | k + 1, m, a => by
      rw [charFormulaOf_def, typeCode_succ, realize_charFormula_succ_iff]
      refine ⟨Set.Subset.rfl, ?_⟩
      rintro s ⟨b, rfl⟩
      exact ⟨b, chi_basic_realize L A k (Fin.snoc a b)⟩

/-- Atomic harmony, forth, and back for equal rank-`(k + 1)` type codes
(`lem:chi-basic`(ii)). -/
theorem chi_basic_eq_typeCode (L : Language.{u, v}) (A : Type w) (B : Type w')
    [L.Structure A] [L.Structure B] {k m : ℕ} {a : Fin m → A} {b : Fin m → B}
    (h : typeCode L A (k + 1) a = typeCode L B (k + 1) b) :
    atomicType L A a = atomicType L B b ∧
      (∀ a' : A, ∃ b' : B, typeCode L A k (Fin.snoc a a') = typeCode L B k (Fin.snoc b b')) ∧
      (∀ b' : B, ∃ a' : A, typeCode L A k (Fin.snoc a a') = typeCode L B k (Fin.snoc b b')) := by
  rw [typeCode_succ, typeCode_succ] at h
  rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
  dsimp only at h1 h2
  refine ⟨h1, ?_, ?_⟩
  · intro a'
    have hmem : typeCode L A k (Fin.snoc a a') ∈
        Set.range fun x : B ↦ typeCode L B k (Fin.snoc b x) := by
      rw [← h2]
      exact ⟨a', rfl⟩
    obtain ⟨b', hb'⟩ := hmem
    exact ⟨b', hb'.symm⟩
  · intro b'
    have hmem : typeCode L B k (Fin.snoc b b') ∈
        Set.range fun x : A ↦ typeCode L A k (Fin.snoc a x) := by
      rw [h2]
      exact ⟨b', rfl⟩
    obtain ⟨a', ha'⟩ := hmem
    exact ⟨a', ha'⟩

/-- Every structure satisfies its own positive characteristic sentence (`lem:chi-basic`). -/
theorem posCharSentence_realize (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] (n : ℕ) :
    (posCharSentence L A n).RealizeStruct A := by
  rw [FlutedFormula.realizeStruct_def, posCharSentence_def]
  exact chi_basic_realize L A n Fin.elim0

end CharacteristicFormulas

/-! ### Canonical Forest `T_A^n` and Canonical Structure `C_A^n` -/

section CanonicalForest

/-- Recursive level family `(T_k, branchTuple_k)` defining `T_A^n`. -/
@[expose]
noncomputable def forestLevel (L : Language.{u, v}) (A : Type w) [L.Structure A]
    (n : ℕ) : (k : ℕ) → Σ' (T : Type v), (T → Fin (k + 1) → A)
  | 0 =>
      ⟨{ s : TypeCode L 1 (n - 1) // ∃ a : A, typeCode L A (n - 1) ![a] = s },
       fun v ↦ ![Classical.choose v.2]⟩
  | k + 1 =>
      let prev := forestLevel L A n k
      ⟨Σ v : prev.1,
         { s : TypeCode L (k + 2) (n - (k + 2)) //
           ∃ a : A, typeCode L A (n - (k + 2)) (Fin.snoc (prev.2 v) a) = s },
       fun p ↦ Fin.snoc (prev.2 p.1) (Classical.choose p.2.2)⟩

/-- Nodes at 0-based depth `k` (representing 1-based depth `k + 1`) in `T_A^n`. -/
@[expose]
def ForestNodeAt (L : Language.{u, v}) (A : Type w) [L.Structure A] (n k : ℕ) : Type v :=
  (forestLevel L A n k).1

/-- The chosen representative tuple `(λ(v_1), ..., λ(v_{k+1}))` along the root-to-`v` branch. -/
noncomputable def forestTuple {L : Language.{u, v}} {A : Type w} [L.Structure A] {n k : ℕ}
    (v : ForestNodeAt L A n k) : Fin (k + 1) → A :=
  (forestLevel L A n k).2 v

private def forestNodeParent {L : Language.{u, v}} {A : Type w} [L.Structure A] {n k : ℕ}
    (v : ForestNodeAt L A n (k + 1)) : ForestNodeAt L A n k :=
  v.1

private def forestNodeChildType {L : Language.{u, v}} {A : Type w} [L.Structure A] {n k : ℕ}
    (v : ForestNodeAt L A n (k + 1)) : TypeCode L (k + 2) (n - (k + 2)) :=
  v.2.1

private lemma forestNodeChildSpec {L : Language.{u, v}} {A : Type w} [L.Structure A] {n k : ℕ}
    (v : ForestNodeAt L A n (k + 1)) :
    ∃ a : A, typeCode L A (n - (k + 2)) (Fin.snoc (forestTuple (forestNodeParent v)) a) =
      forestNodeChildType v :=
  v.2.2

private def forestNodeAtType {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ} :
    ∀ {k : ℕ}, ForestNodeAt L A n k → TypeCode L (k + 1) (n - (k + 1))
  | 0, v => v.1
  | _ + 1, v => v.2.1

private theorem typeCode_forestTuple {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ} :
    ∀ {k : ℕ} (v : ForestNodeAt L A n k),
      typeCode L A (n - (k + 1)) (forestTuple v) = forestNodeAtType v
  | 0, v => Classical.choose_spec v.2
  | _ + 1, v => Classical.choose_spec v.2.2

private theorem forestTuple_succ {L : Language.{u, v}} {A : Type w} [L.Structure A] {n k : ℕ}
    (v : ForestNodeAt L A n (k + 1)) :
    forestTuple v =
      Fin.snoc (forestTuple (forestNodeParent v)) (forestTuple v (Fin.last (k + 1))) := by
  let x : A := Classical.choose v.2.2
  have hx : forestTuple v =
      Fin.snoc (α := fun _ ↦ A) (forestTuple (forestNodeParent v)) x := rfl
  rw [hx, Fin.snoc_last]

private theorem forestNodeAt_finite (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] (n : ℕ) :
    ∀ k : ℕ, Finite (ForestNodeAt L A n k)
  | 0 => by
      change Finite { s : TypeCode L 1 (n - 1) // ∃ a : A, typeCode L A (n - 1) ![a] = s }
      infer_instance
  | k + 1 => by
      change Finite (Σ v : ForestNodeAt L A n k,
        { s : TypeCode L (k + 2) (n - (k + 2)) //
          ∃ a : A, typeCode L A (n - (k + 2)) (Fin.snoc (forestTuple v) a) = s })
      have : Finite (ForestNodeAt L A n k) := forestNodeAt_finite L A n k
      infer_instance

/-- Node type of the canonical forest `T_A^n` (`sec:canonical`). -/
@[expose]
def ForestNode (L : Language.{u, v}) (A : Type w) [L.Structure A] (n : ℕ) : Type v :=
  Σ k : Fin n, ForestNodeAt L A n k.1

private def mkForestNode {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    (k : Fin n) (v : ForestNodeAt L A n k.1) : ForestNode L A n :=
  ⟨k, v⟩

/-- Canonical forest structure `C_A^n` on `T_A^n` (`def:canonical-structure`). -/
abbrev CanonicalForest (L : Language.{u, v}) (A : Type w) [L.Structure A] (n : ℕ) : Type v :=
  ForestNode L A n

/-- The 0-based depth of a node in `T_A^n`. -/
@[expose]
def forestDepth {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    (v : ForestNode L A n) : ℕ :=
  v.1.1

theorem forestDepth_lt {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    (v : ForestNode L A n) : forestDepth v < n :=
  v.1.2

/-- The representative label `λ(v) ∈ A` assigned to a canonical forest node `v`. -/
noncomputable def forestLabel {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    (v : ForestNode L A n) : A :=
  forestTuple v.2 (Fin.last v.1.1)

/-- Root predicate in `T_A^n` (1-based depth `1`, i.e. 0-based depth `0`). -/
def ForestIsRoot {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    (v : ForestNode L A n) : Prop :=
  v.1.1 = 0

theorem forestIsRoot_iff_forestDepth {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n : ℕ} (v : ForestNode L A n) :
    ForestIsRoot v ↔ forestDepth v = 0 := by
  rfl

/-- Immediate parent-child relation `u ≺ v` in `T_A^n`. -/
def ForestParent {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    (u v : ForestNode L A n) : Prop :=
  ∃ h : v.1.1 = u.1.1 + 1, (cast (congrArg (ForestNodeAt L A n) h) v.2).1 = u.2

theorem forestDepth_succ_of_forestParent {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n : ℕ} {u v : ForestNode L A n} (h : ForestParent u v) :
    forestDepth v = forestDepth u + 1 :=
  h.1

/-- Type code attached to a node of `T_A^n`. -/
def forestNodeType {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    (v : ForestNode L A n) : TypeCode L (forestDepth v + 1) (n - (forestDepth v + 1)) :=
  forestNodeAtType v.2

/-- `L`-structure on `T_A^n` defining `C_A^n` (`def:canonical-structure`). -/
noncomputable instance instStructureForestNode (L : Language.{u, v}) [L.IsRelational]
    (A : Type w) [L.Structure A] (n : ℕ) : L.Structure (ForestNode L A n) where
  funMap f := isEmptyElim f
  RelMap R xs :=
    (∀ (i : Fin _) (hi : i.1 + 1 < _), ForestParent (xs i) (xs ⟨i.1 + 1, hi⟩)) ∧
      Structure.RelMap R (fun i ↦ forestLabel (xs i))

@[simp]
theorem forestNode_relMap_iff {L : Language.{u, v}} [L.IsRelational] {A : Type w}
    [L.Structure A] {n r : ℕ} (R : L.Relations r) (xs : Fin r → ForestNode L A n) :
    Structure.RelMap R xs ↔
      (∀ (i : Fin r) (hi : i.1 + 1 < r), ForestParent (xs i) (xs ⟨i.1 + 1, hi⟩)) ∧
        Structure.RelMap R (fun i ↦ forestLabel (xs i)) := by
  rfl

/-- Canonical homomorphism `λ : C_A^n → A`. -/
noncomputable def forestLabelHom (L : Language.{u, v}) [L.IsRelational] (A : Type w)
    [L.Structure A] (n : ℕ) : ForestNode L A n →[L] A where
  toFun := forestLabel
  map_fun' f := isEmptyElim f
  map_rel' _ _ hx := hx.2

@[simp]
theorem forestLabelHom_apply {L : Language.{u, v}} [L.IsRelational] {A : Type w}
    [L.Structure A] {n : ℕ} (v : ForestNode L A n) :
    forestLabelHom L A n v = forestLabel v := by
  rfl

instance instFiniteForestNode (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] (n : ℕ) : Finite (ForestNode L A n) := by
  have : ∀ k : Fin n, Finite (ForestNodeAt L A n k.1) := fun k ↦ forestNodeAt_finite L A n k.1
  change Finite (Σ k : Fin n, ForestNodeAt L A n k.1)
  infer_instance

theorem forestNode_finite (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] (n : ℕ) : Finite (ForestNode L A n) :=
  instFiniteForestNode L A n

private def mkForestRoot {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    (hn : 1 ≤ n) (a : A) : ForestNode L A n :=
  ⟨⟨0, hn⟩, ⟨typeCode L A (n - 1) ![a], ⟨a, rfl⟩⟩⟩

instance instNonemptyForestNode (L : Language.{u, v}) (A : Type w) [L.Structure A]
    (n : ℕ) [NeZero n] [Nonempty A] : Nonempty (ForestNode L A n) :=
  ⟨⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩,
    ⟨typeCode L A (n - 1) ![Classical.arbitrary A], ⟨Classical.arbitrary A, rfl⟩⟩⟩⟩

theorem forestNode_nonempty (L : Language.{u, v}) (A : Type w) [L.Structure A] {n : ℕ}
    (hn : 1 ≤ n) [Nonempty A] : Nonempty (ForestNode L A n) :=
  ⟨mkForestRoot hn (Classical.arbitrary A)⟩

theorem forestNode_exists_root {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    (hn : 1 ≤ n) (a : A) :
    ∃ v : ForestNode L A n,
      ForestIsRoot v ∧ typeCode L A (n - 1) ![a] = typeCode L A (n - 1) ![forestLabel v] := by
  refine ⟨mkForestRoot (L := L) hn a, rfl, ?_⟩
  let v0 : ForestNodeAt L A n 0 := ⟨typeCode L A (n - 1) ![a], ⟨a, rfl⟩⟩
  have htp : typeCode L A (n - 1) (forestTuple v0) = typeCode L A (n - 1) ![a] :=
    typeCode_forestTuple v0
  have hft : forestTuple v0 = ![forestLabel (mkForestRoot (L := L) hn a)] := by
    ext ⟨i, hi⟩
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  rw [hft] at htp
  exact htp.symm

private theorem forestTuple_eq_of_branch {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n : ℕ} :
    ∀ (k : ℕ) (vs : Fin (k + 1) → ForestNode L A n),
      ForestIsRoot (vs 0) →
      (∀ (i : Fin (k + 1)) (hi : i.1 + 1 < k + 1), ForestParent (vs i) (vs ⟨i.1 + 1, hi⟩)) →
      ∀ (i : Fin (k + 1)),
        ∃ hi : (vs i).1.1 = i.1,
          forestTuple (cast (congrArg (ForestNodeAt L A n) hi) (vs i).2) =
            fun j : Fin (i.1 + 1) ↦ forestLabel (vs ⟨j.1, by omega⟩)
  | 0, vs, hroot, _, i => by
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      have hlv : (vs 0).1.1 = 0 := hroot
      refine ⟨hlv, ?_⟩
      ext ⟨j, hj⟩
      have hj0 : j = 0 := by omega
      subst hj0
      have hcast : ∀ (m : ℕ) (hm : m = 0) (x : ForestNodeAt L A n m),
          forestTuple (cast (congrArg (ForestNodeAt L A n) hm) x) 0 =
            forestTuple x (Fin.last m) := by
        intro m hm x
        subst hm
        rfl
      exact hcast (vs 0).1.1 hlv (vs 0).2
  | k + 1, vs, hroot, hchain, i => by
      by_cases hilast : i.1 < k + 1
      · let vs' : Fin (k + 1) → ForestNode L A n := fun j ↦ vs ⟨j.1, by omega⟩
        have hroot' : ForestIsRoot (vs' 0) := hroot
        have hchain' : ∀ (j : Fin (k + 1)) (hj : j.1 + 1 < k + 1),
            ForestParent (vs' j) (vs' ⟨j.1 + 1, hj⟩) :=
          fun j hj ↦ hchain ⟨j.1, by omega⟩ (by dsimp; omega)
        obtain ⟨hi, hft⟩ := forestTuple_eq_of_branch k vs' hroot' hchain' ⟨i.1, hilast⟩
        exact ⟨hi, hft⟩
      · have hik : i = Fin.last (k + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hik
        let vs' : Fin (k + 1) → ForestNode L A n := fun j ↦ vs ⟨j.1, by omega⟩
        have hroot' : ForestIsRoot (vs' 0) := hroot
        have hchain' : ∀ (j : Fin (k + 1)) (hj : j.1 + 1 < k + 1),
            ForestParent (vs' j) (vs' ⟨j.1 + 1, hj⟩) :=
          fun j hj ↦ hchain ⟨j.1, by omega⟩ (by dsimp; omega)
        obtain ⟨hk_lv, hft_k⟩ :=
          forestTuple_eq_of_branch k vs' hroot' hchain' ⟨k, Nat.lt_succ_self k⟩
        have hk_eq : vs' ⟨k, Nat.lt_succ_self k⟩ = vs ⟨k, by omega⟩ := rfl
        rw [hk_eq] at hk_lv
        dsimp only at hk_lv
        have hpar : ForestParent (vs ⟨k, by omega⟩) (vs (Fin.last (k + 1))) :=
          hchain ⟨k, by omega⟩ (by dsimp; omega)
        obtain ⟨hp1, hp2⟩ := hpar
        have hi_lv : (vs (Fin.last (k + 1))).1.1 = k + 1 := by omega
        refine ⟨hi_lv, ?_⟩
        let x : ForestNodeAt L A n (k + 1) :=
          cast (congrArg (ForestNodeAt L A n) hi_lv) (vs (Fin.last (k + 1))).2
        have hx1 : forestNodeParent x =
            cast (congrArg (ForestNodeAt L A n) hk_lv) (vs ⟨k, by omega⟩).2 := by
          have hcast_eq : ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ = k) (hm₂ : m₂ = m₁ + 1)
              (u : ForestNodeAt L A n m₁) (v : ForestNodeAt L A n m₂),
              (cast (congrArg (ForestNodeAt L A n) hm₂) v).1 = u →
              forestNodeParent (cast (congrArg (ForestNodeAt L A n) (by omega : m₂ = k + 1)) v) =
                cast (congrArg (ForestNodeAt L A n) hm₁) u := by
            intro m₁ m₂ hm₁ hm₂ u v h
            subst hm₁ hm₂
            exact h
          exact hcast_eq _ _ hk_lv hp1 (vs ⟨k, by omega⟩).2 (vs (Fin.last (k + 1))).2 hp2
        have hlast_lbl : forestTuple x (Fin.last (k + 1)) =
            forestLabel (vs (Fin.last (k + 1))) := by
          have hcast_last : ∀ (m : ℕ) (hm : m = k + 1) (v : ForestNodeAt L A n m),
              forestTuple (cast (congrArg (ForestNodeAt L A n) hm) v) (Fin.last (k + 1)) =
                forestTuple v (Fin.last m) := by
            intro m hm v
            subst hm
            rfl
          exact hcast_last _ hi_lv (vs (Fin.last (k + 1))).2
        change forestTuple x =
          fun j : Fin ((Fin.last (k + 1)).1 + 1) ↦ forestLabel (vs ⟨j.1, by omega⟩)
        rw [forestTuple_succ x, hx1, hft_k, hlast_lbl]
        ext ⟨j, hj⟩
        refine Fin.lastCases ?_ ?_ (⟨j, hj⟩ : Fin (k + 2))
        · rw [Fin.snoc_last]
        · intro j'
          rw [Fin.snoc_castSucc]
          rfl

theorem forestNode_exists_child {L : Language.{u, v}} {A : Type w} [L.Structure A] {n ℓ : ℕ}
    (hℓ_pos : 1 ≤ ℓ) (hℓ_lt : ℓ < n)
    (vs : Fin ℓ → ForestNode L A n)
    (hroot : ForestIsRoot (vs ⟨0, hℓ_pos⟩))
    (hchain : ∀ (i : Fin ℓ) (hi : i.1 + 1 < ℓ), ForestParent (vs i) (vs ⟨i.1 + 1, hi⟩))
    (a : Fin ℓ → A)
    (htp : typeCode L A (n - ℓ) a = typeCode L A (n - ℓ) (fun i ↦ forestLabel (vs i)))
    (a' : A) :
    ∃ w : ForestNode L A n,
      ForestParent (vs ⟨ℓ - 1, by omega⟩) w ∧
      typeCode L A (n - (ℓ + 1)) (Fin.snoc a a') =
        typeCode L A (n - (ℓ + 1))
          (Fin.snoc (fun i ↦ forestLabel (vs i)) (forestLabel w)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
  obtain ⟨hlv, hft⟩ :=
    forestTuple_eq_of_branch k vs hroot hchain ⟨k, Nat.lt_succ_self k⟩
  dsimp only at hlv
  have hsub : n - (k + 1) = (n - (k + 2)) + 1 := by omega
  rw [hsub] at htp
  obtain ⟨_, hforth, _⟩ := chi_basic_eq_typeCode L A A htp
  obtain ⟨b', hb'⟩ := hforth a'
  let u : ForestNodeAt L A n k :=
    cast (congrArg (ForestNodeAt L A n) hlv) (vs ⟨k, by omega⟩).2
  have hft' : forestTuple u = fun i ↦ forestLabel (vs i) := hft
  let s : TypeCode L (k + 2) (n - (k + 2)) :=
    typeCode L A (n - (k + 2)) (Fin.snoc a a')
  have hs : ∃ x : A, typeCode L A (n - (k + 2)) (Fin.snoc (forestTuple u) x) = s := by
    refine ⟨b', ?_⟩
    rw [hft', ← hb']
  let w_at : ForestNodeAt L A n (k + 1) := ⟨u, ⟨s, hs⟩⟩
  let w : ForestNode L A n := ⟨⟨k + 1, hℓ_lt⟩, w_at⟩
  refine ⟨w, ?_, ?_⟩
  · refine ⟨by change k + 1 = (vs ⟨k, by omega⟩).1.1 + 1; omega, ?_⟩
    have hcast_par : ∀ (m : ℕ) (hm : m = k) (v : ForestNodeAt L A n m)
        (w₀ : ForestNodeAt L A n (k + 1)),
        forestNodeParent w₀ = cast (congrArg (ForestNodeAt L A n) hm) v →
        (cast (congrArg (ForestNodeAt L A n) (by omega : k + 1 = m + 1)) w₀).1 = v := by
      intro m hm v w₀ h
      subst hm
      exact h
    exact hcast_par _ hlv (vs ⟨k, by omega⟩).2 w_at rfl
  · have htp_w : typeCode L A (n - (k + 2)) (forestTuple w_at) = s :=
      typeCode_forestTuple w_at
    have hlast : forestTuple w_at (Fin.last (k + 1)) = forestLabel w := rfl
    have hpar_u : forestNodeParent w_at = u := rfl
    have hft_w : forestTuple w_at =
        Fin.snoc (fun i ↦ forestLabel (vs i)) (forestLabel w) := by
      rw [forestTuple_succ w_at, hlast, hpar_u, hft']
    rw [hft_w] at htp_w
    exact htp_w.symm

theorem forestNode_child_back {L : Language.{u, v}} {A : Type w} [L.Structure A] {n ℓ : ℕ}
    (hℓ_lt : ℓ < n) (a : Fin ℓ → A) (vs : Fin ℓ → ForestNode L A n)
    (htp : typeCode L A (n - ℓ) a = typeCode L A (n - ℓ) (fun i ↦ forestLabel (vs i)))
    (w : ForestNode L A n) :
    ∃ a' : A,
      typeCode L A (n - (ℓ + 1)) (Fin.snoc a a') =
        typeCode L A (n - (ℓ + 1))
          (Fin.snoc (fun i ↦ forestLabel (vs i)) (forestLabel w)) := by
  have hsub : n - ℓ = (n - (ℓ + 1)) + 1 := by omega
  rw [hsub] at htp
  obtain ⟨_, _, hback⟩ := chi_basic_eq_typeCode L A A htp
  exact hback (forestLabel w)

/-! ### Universe-Aligned Finite Copy `CanonicalForestIn` -/

/-- Universe-aligned finite copy of `C_A^n` living in `Type w`. -/
def CanonicalForestIn (L : Language.{u, v}) [Finite (Σ r, L.Relations r)] (A : Type w)
    [L.Structure A] (n : ℕ) : Type w :=
  ULift.{w} (Fin (Finite.exists_equiv_fin (ForestNode L A n)).choose)

/-- Underlying bijection between `CanonicalForestIn L A n` and `ForestNode L A n`. -/
noncomputable def canonicalForestBaseEquiv (L : Language.{u, v})
    [Finite (Σ r, L.Relations r)] (A : Type w) [L.Structure A] (n : ℕ) :
    CanonicalForestIn L A n ≃ ForestNode L A n :=
  Equiv.ulift.trans
    (Classical.choice (Finite.exists_equiv_fin (ForestNode L A n)).choose_spec).symm

noncomputable instance instStructureCanonicalForestIn (L : Language.{u, v}) [L.IsRelational]
    [Finite (Σ r, L.Relations r)] (A : Type w) [L.Structure A] (n : ℕ) :
    L.Structure (CanonicalForestIn L A n) where
  funMap f := isEmptyElim f
  RelMap R xs := Structure.RelMap R (fun i ↦ canonicalForestBaseEquiv L A n (xs i))

instance instFiniteCanonicalForestIn (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] (n : ℕ) : Finite (CanonicalForestIn L A n) :=
  Finite.of_equiv _ (canonicalForestBaseEquiv L A n).symm

instance instNonemptyCanonicalForestIn (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] (n : ℕ) [NeZero n] [Nonempty A] :
    Nonempty (CanonicalForestIn L A n) :=
  ⟨(canonicalForestBaseEquiv L A n).symm
    (mkForestRoot (Nat.pos_of_ne_zero (NeZero.ne n)) (Classical.arbitrary A))⟩

theorem canonicalForestIn_nonempty (L : Language.{u, v}) [Finite (Σ r, L.Relations r)]
    (A : Type w) [L.Structure A] {n : ℕ} (hn : 1 ≤ n) [Nonempty A] :
    Nonempty (CanonicalForestIn L A n) :=
  ⟨(canonicalForestBaseEquiv L A n).symm (mkForestRoot hn (Classical.arbitrary A))⟩

/-- Canonical `L`-isomorphism between `CanonicalForestIn L A n` and `ForestNode L A n`. -/
noncomputable def canonicalForestEquiv (L : Language.{u, v}) [L.IsRelational]
    [Finite (Σ r, L.Relations r)] (A : Type w) [L.Structure A] (n : ℕ) :
    CanonicalForestIn L A n ≃[L] ForestNode L A n where
  toEquiv := canonicalForestBaseEquiv L A n
  map_fun' f := isEmptyElim f
  map_rel' _ _ := Iff.rfl

@[simp]
theorem canonicalForestEquiv_relMap_iff {L : Language.{u, v}} [L.IsRelational]
    [Finite (Σ r, L.Relations r)] {A : Type w} [L.Structure A] {n r : ℕ}
    (R : L.Relations r) (xs : Fin r → CanonicalForestIn L A n) :
    Structure.RelMap R xs ↔
      Structure.RelMap R (fun i ↦ canonicalForestEquiv L A n (xs i)) :=
  ((canonicalForestEquiv L A n).map_rel R xs).symm

end CanonicalForest

/-! ### Canonical-Query Property, Local Exactness, and Relation Breaking -/

section CanonicalProperties

private lemma exists_witness_of_realize_typeCode {L : Language.{u, v}}
    [Finite (Σ r, L.Relations r)] {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {m q : ℕ} (hq : 1 ≤ q)
    {a : Fin m → A} {b : Fin m → B}
    (h : (charFormula L m q (typeCode L A q a)).Realize b)
    (s : TypeCode L (m + 1) (q - 1))
    (hs : ∃ a' : A, typeCode L A (q - 1) (Fin.snoc a a') = s) :
    ∃ b' : B, (charFormula L (m + 1) (q - 1) s).Realize (Fin.snoc b b') := by
  revert s hs
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  simp only [Nat.succ_sub_one]
  intro s hs
  have hsucc := ((realize_charFormula_succ_iff L B m q' _ b).1 h).2
  obtain ⟨a', rfl⟩ := hs
  exact hsucc _ ⟨a', rfl⟩

private noncomputable def witnessTuple {L : Language.{u, v}} [Finite (Σ r, L.Relations r)]
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] {n : ℕ}
    (hn : 1 ≤ n) (hB : (posCharSentence L A n).RealizeStruct B) :
    ∀ (k : ℕ) (_ : k < n) (v : ForestNodeAt L A n k),
      { gs : Fin (k + 1) → B //
        (charFormula L (k + 1) (n - (k + 1)) (forestNodeAtType v)).Realize gs }
  | 0, _, v => by
      rw [FlutedFormula.realizeStruct_def, posCharSentence_def, charFormulaOf_def] at hB
      have hs : ∃ a' : A, typeCode L A (n - 1) (Fin.snoc Fin.elim0 a') = v.1 := by
        obtain ⟨a', ha'⟩ := v.2
        refine ⟨a', ?_⟩
        have hsnoc : Fin.snoc (Fin.elim0 : Fin 0 → A) a' = ![a'] := by
          ext ⟨i, hi⟩
          have hi0 : i = 0 := by omega
          subst hi0
          simp [Fin.snoc]
        rw [hsnoc]
        exact ha'
      have hw := exists_witness_of_realize_typeCode hn (b := Fin.elim0) hB v.1 hs
      refine ⟨![Classical.choose hw], ?_⟩
      have hsnoc : Fin.snoc (Fin.elim0 : Fin 0 → B) (Classical.choose hw) =
          ![Classical.choose hw] := by
        ext ⟨i, hi⟩
        have hi0 : i = 0 := by omega
        subst hi0
        simp [Fin.snoc]
      rw [← hsnoc]
      exact Classical.choose_spec hw
  | k + 1, hk, v => by
      obtain ⟨gs_u, hgs_u⟩ :=
        witnessTuple hn hB k (Nat.lt_of_succ_lt hk) (forestNodeParent v)
      have hgs_u' : (charFormula L (k + 1) (n - (k + 1))
          (typeCode L A (n - (k + 1)) (forestTuple (forestNodeParent v)))).Realize gs_u := by
        rw [typeCode_forestTuple (forestNodeParent v)]
        exact hgs_u
      have hw := exists_witness_of_realize_typeCode (by omega : 1 ≤ n - (k + 1))
        hgs_u' (forestNodeChildType v) (forestNodeChildSpec v)
      exact ⟨Fin.snoc gs_u (Classical.choose hw), Classical.choose_spec hw⟩

private lemma witnessTuple_succ_castSucc {L : Language.{u, v}} [Finite (Σ r, L.Relations r)]
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] {n : ℕ}
    (hn : 1 ≤ n) (hB : (posCharSentence L A n).RealizeStruct B)
    (k : ℕ) (hk : k + 1 < n) (v : ForestNodeAt L A n (k + 1)) (j : Fin (k + 1)) :
    (witnessTuple hn hB (k + 1) hk v).1 j.castSucc =
      (witnessTuple hn hB k (Nat.lt_of_succ_lt hk) (forestNodeParent v)).1 j := by
  dsimp only [witnessTuple]
  exact Fin.snoc_castSucc _ _ j

private lemma forestDepth_chain_add {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    {r : ℕ} (xs : Fin r → ForestNode L A n)
    (hchain : ∀ (i : Fin r) (hi : i.1 + 1 < r), ForestParent (xs i) (xs ⟨i.1 + 1, hi⟩)) :
    ∀ (d : ℕ) (i : Fin r) (hid : i.1 + d < r),
      (xs ⟨i.1 + d, hid⟩).1.1 = (xs i).1.1 + d
  | 0, i, _ => rfl
  | d + 1, i, hid => by
      have hid0 : i.1 + d < r := by omega
      have hlt : (⟨i.1 + d, hid0⟩ : Fin r).1 + 1 < r := by dsimp; omega
      obtain ⟨hp1, _⟩ := hchain ⟨i.1 + d, hid0⟩ hlt
      have ih := forestDepth_chain_add xs hchain d i hid0
      have hfin : (⟨i.1 + (d + 1), hid⟩ : Fin r) =
          ⟨(⟨i.1 + d, hid0⟩ : Fin r).1 + 1, hlt⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hfin, hp1, ih]
      omega

private lemma witnessTuple_chain_match {L : Language.{u, v}} [Finite (Σ r, L.Relations r)]
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] {n : ℕ}
    (hn : 1 ≤ n) (hB : (posCharSentence L A n).RealizeStruct B) :
    ∀ (r : ℕ) (hr : 1 ≤ r) (xs : Fin r → ForestNode L A n)
      (_ : ∀ (i : Fin r) (hi : i.1 + 1 < r), ForestParent (xs i) (xs ⟨i.1 + 1, hi⟩))
      (i : Fin r),
      ∃ hle : r ≤ (xs ⟨r - 1, by omega⟩).1.1 + 1,
        (witnessTuple hn hB (xs ⟨r - 1, by omega⟩).1.1
          (xs ⟨r - 1, by omega⟩).1.2 (xs ⟨r - 1, by omega⟩).2).1
            ⟨(xs ⟨r - 1, by omega⟩).1.1 + 1 - r + i.1, by omega⟩ =
          (witnessTuple hn hB (xs i).1.1 (xs i).1.2 (xs i).2).1 (Fin.last (xs i).1.1) := by
  intro r hr xs hchain i
  have hi_lt : i.1 < r := i.isLt
  have h_lv := forestDepth_chain_add xs hchain (r - 1 - i.1) i (by omega)
  have h_last_idx : (⟨i.1 + (r - 1 - i.1), by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := by
    apply Fin.ext; dsimp; omega
  rw [h_last_idx] at h_lv
  have h_lv0 := forestDepth_chain_add xs hchain (r - 1) ⟨0, hr⟩ (by dsimp; omega)
  have h_last0 : (⟨(⟨0, hr⟩ : Fin r).1 + (r - 1), by dsimp; omega⟩ : Fin r) =
      ⟨r - 1, by omega⟩ := by
    apply Fin.ext; dsimp; omega
  rw [h_last0] at h_lv0
  have hfwd : ∀ (d : ℕ) (hid : i.1 + d < r),
      (witnessTuple hn hB (xs ⟨i.1 + d, hid⟩).1.1
        (xs ⟨i.1 + d, hid⟩).1.2 (xs ⟨i.1 + d, hid⟩).2).1
          ⟨(xs i).1.1, by
            have := forestDepth_chain_add xs hchain d i hid
            omega⟩ =
        (witnessTuple hn hB (xs i).1.1 (xs i).1.2 (xs i).2).1 (Fin.last (xs i).1.1) := by
    intro d
    induction d with
    | zero =>
        intro hid
        have hfin : (⟨i.1 + 0, hid⟩ : Fin r) = i := Fin.ext (Nat.add_zero i.1)
        have hcast : ∀ (u : ForestNode L A n) (hu : u = xs i),
            (witnessTuple hn hB u.1.1 u.1.2 u.2).1
              ⟨(xs i).1.1, by rw [hu]; exact Nat.lt_succ_self _⟩ =
              (witnessTuple hn hB (xs i).1.1 (xs i).1.2 (xs i).2).1 (Fin.last (xs i).1.1) := by
          intro u hu
          subst hu
          rfl
        exact hcast _ (congrArg xs hfin)
    | succ d ih =>
        intro hid
        have hid0 : i.1 + d < r := by omega
        let j0 : Fin r := ⟨i.1 + d, hid0⟩
        let j1 : Fin r := ⟨i.1 + (d + 1), hid⟩
        have hlt : j0.1 + 1 < r := by dsimp [j0]; omega
        have hj1_eq : j1 = ⟨j0.1 + 1, hlt⟩ := by apply Fin.ext; dsimp [j0, j1]; omega
        have hparent := hchain j0 hlt
        rw [← hj1_eq] at hparent
        obtain ⟨hp1, hp2⟩ := hparent
        have hlv0 : (xs j0).1.1 = (xs i).1.1 + d :=
          forestDepth_chain_add xs hchain d i hid0
        have hfinal : ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ < n) (hm₂ : m₂ < n) (hm : m₂ = m₁ + 1)
            (u : ForestNodeAt L A n m₁) (v : ForestNodeAt L A n m₂),
            forestNodeParent (cast (congrArg (ForestNodeAt L A n) hm) v) = u →
            ∀ (a_idx : ℕ) (ha1 : a_idx < m₁ + 1) (ha2 : a_idx < m₂ + 1),
              (witnessTuple hn hB m₂ hm₂ v).1 ⟨a_idx, ha2⟩ =
                (witnessTuple hn hB m₁ hm₁ u).1 ⟨a_idx, ha1⟩ := by
          intro m₁ m₂ hm₁ hm₂ hm u v h a_idx ha1 ha2
          subst hm
          simp only [cast_eq] at h
          have hfin : (⟨a_idx, ha2⟩ : Fin (m₁ + 2)) =
              (⟨a_idx, ha1⟩ : Fin (m₁ + 1)).castSucc := by
            apply Fin.ext; rfl
          rw [hfin, witnessTuple_succ_castSucc, h]
        rw [hfinal _ _ (xs j0).1.2 (xs j1).1.2 hp1 (xs j0).2 (xs j1).2 hp2
          (xs i).1.1 (by omega) (by omega)]
        exact ih hid0
  refine ⟨by omega, ?_⟩
  have hwt := hfwd (r - 1 - i.1) (by omega)
  have hcast_last : ∀ (u v : ForestNode L A n) (huv : u = v)
      (a1 : ℕ) (ha1 : a1 < u.1.1 + 1) (a2 : ℕ) (ha2 : a2 < v.1.1 + 1) (ha : a1 = a2),
      (witnessTuple hn hB u.1.1 u.1.2 u.2).1 ⟨a1, ha1⟩ =
        (witnessTuple hn hB v.1.1 v.1.2 v.2).1 ⟨a2, ha2⟩ := by
    intro u v huv a1 ha1 a2 ha2 ha
    subst huv ha
    rfl
  rw [← hwt]
  exact hcast_last _ _ (congrArg xs h_last_idx).symm _ _ _ _ (by omega)

private lemma forestTuple_chain_match {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n : ℕ} :
    ∀ (r : ℕ) (hr : 1 ≤ r) (xs : Fin r → ForestNode L A n)
      (_ : ∀ (i : Fin r) (hi : i.1 + 1 < r), ForestParent (xs i) (xs ⟨i.1 + 1, hi⟩))
      (i : Fin r),
      ∃ hle : r ≤ (xs ⟨r - 1, by omega⟩).1.1 + 1,
        forestTuple (xs ⟨r - 1, by omega⟩).2 ⟨(xs ⟨r - 1, by omega⟩).1.1 + 1 - r + i.1,
          by omega⟩ =
          forestLabel (xs i) := by
  intro r hr xs hchain i
  have hi_lt : i.1 < r := i.isLt
  have h_lv := forestDepth_chain_add xs hchain (r - 1 - i.1) i (by omega)
  have h_last_idx : (⟨i.1 + (r - 1 - i.1), by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := by
    apply Fin.ext; dsimp; omega
  rw [h_last_idx] at h_lv
  have h_lv0 := forestDepth_chain_add xs hchain (r - 1) ⟨0, hr⟩ (by dsimp; omega)
  have h_last0 : (⟨(⟨0, hr⟩ : Fin r).1 + (r - 1), by dsimp; omega⟩ : Fin r) =
      ⟨r - 1, by omega⟩ := by
    apply Fin.ext; dsimp; omega
  rw [h_last0] at h_lv0
  have hfwd : ∀ (d : ℕ) (hid : i.1 + d < r),
      forestTuple (xs ⟨i.1 + d, hid⟩).2
        ⟨(xs i).1.1, by
          have := forestDepth_chain_add xs hchain d i hid
          omega⟩ =
        forestLabel (xs i) := by
    intro d
    induction d with
    | zero =>
        intro hid
        have hfin : (⟨i.1 + 0, hid⟩ : Fin r) = i := Fin.ext (Nat.add_zero i.1)
        have hcast : ∀ (u : ForestNode L A n) (hu : u = xs i),
            forestTuple u.2 ⟨(xs i).1.1, by rw [hu]; exact Nat.lt_succ_self _⟩ =
              forestLabel (xs i) := by
          intro u hu
          subst hu
          rfl
        exact hcast _ (congrArg xs hfin)
    | succ d ih =>
        intro hid
        have hid0 : i.1 + d < r := by omega
        let j0 : Fin r := ⟨i.1 + d, hid0⟩
        let j1 : Fin r := ⟨i.1 + (d + 1), hid⟩
        have hlt : j0.1 + 1 < r := by dsimp [j0]; omega
        have hj1_eq : j1 = ⟨j0.1 + 1, hlt⟩ := by apply Fin.ext; dsimp [j0, j1]; omega
        have hparent := hchain j0 hlt
        rw [← hj1_eq] at hparent
        obtain ⟨hp1, hp2⟩ := hparent
        have hlv0 : (xs j0).1.1 = (xs i).1.1 + d :=
          forestDepth_chain_add xs hchain d i hid0
        have hfinal : ∀ (m₁ m₂ : ℕ) (hm : m₂ = m₁ + 1)
            (u : ForestNodeAt L A n m₁) (v : ForestNodeAt L A n m₂),
            forestNodeParent (cast (congrArg (ForestNodeAt L A n) hm) v) = u →
            ∀ (a_idx : ℕ) (ha1 : a_idx < m₁ + 1) (ha2 : a_idx < m₂ + 1),
              forestTuple v ⟨a_idx, ha2⟩ = forestTuple u ⟨a_idx, ha1⟩ := by
          intro m₁ m₂ hm u v h a_idx ha1 ha2
          subst hm
          simp only [cast_eq] at h
          have hfin : (⟨a_idx, ha2⟩ : Fin (m₁ + 2)) =
              (⟨a_idx, ha1⟩ : Fin (m₁ + 1)).castSucc := by
            apply Fin.ext; rfl
          rw [forestTuple_succ v, hfin, Fin.snoc_castSucc, h]
        rw [hfinal _ _ hp1 (xs j0).2 (xs j1).2 hp2 (xs i).1.1 (by omega) (by omega)]
        exact ih hid0
  refine ⟨by omega, ?_⟩
  have hft := hfwd (r - 1 - i.1) (by omega)
  have hcast_last : ∀ (u v : ForestNode L A n) (huv : u = v)
      (a1 : ℕ) (ha1 : a1 < u.1.1 + 1) (a2 : ℕ) (ha2 : a2 < v.1.1 + 1) (ha : a1 = a2),
      forestTuple u.2 ⟨a1, ha1⟩ = forestTuple v.2 ⟨a2, ha2⟩ := by
    intro u v huv a1 ha1 a2 ha2 ha
    subst huv ha
    rfl
  rw [← hft]
  exact hcast_last _ _ (congrArg xs h_last_idx).symm _ _ _ _ (by omega)

private noncomputable def ancestorTuple {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n : ℕ} : ∀ (k : ℕ), k < n → ForestNodeAt L A n k → Fin (k + 1) → ForestNode L A n
  | 0, hk, v => ![mkForestNode ⟨0, hk⟩ v]
  | k + 1, hk, v =>
      Fin.snoc (ancestorTuple k (Nat.lt_of_succ_lt hk) (forestNodeParent v))
        (mkForestNode ⟨k + 1, hk⟩ v)

private lemma ancestorTuple_chain {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ} :
    ∀ (k : ℕ) (hk : k < n) (v : ForestNodeAt L A n k) (i : Fin (k + 1)) (hi : i.1 + 1 < k + 1),
      ForestParent (ancestorTuple k hk v i) (ancestorTuple k hk v ⟨i.1 + 1, hi⟩)
  | 0, _, _, _, hi => by omega
  | k + 1, hk, v, i, hi => by
      by_cases hlt : i.1 + 1 < k + 1
      · have hi_lt : i.1 < k + 1 := by omega
        have hi_eq : i = (⟨i.1, hi_lt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
        have hi_eq2 : (⟨i.1 + 1, hi⟩ : Fin (k + 2)) =
            (⟨i.1 + 1, hlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
        have h1 : ancestorTuple (k + 1) hk v i =
            ancestorTuple k (Nat.lt_of_succ_lt hk) (forestNodeParent v) ⟨i.1, hi_lt⟩ :=
          (congrArg (ancestorTuple (k + 1) hk v) hi_eq).trans (Fin.snoc_castSucc _ _ _)
        have h2 : ancestorTuple (k + 1) hk v ⟨i.1 + 1, hi⟩ =
            ancestorTuple k (Nat.lt_of_succ_lt hk) (forestNodeParent v) ⟨i.1 + 1, hlt⟩ :=
          (congrArg (ancestorTuple (k + 1) hk v) hi_eq2).trans (Fin.snoc_castSucc _ _ _)
        rw [h1, h2]
        exact ancestorTuple_chain k (Nat.lt_of_succ_lt hk) (forestNodeParent v) ⟨i.1, hi_lt⟩ hlt
      · have hik : i.1 = k := by omega
        have hi_eq1 : i = (Fin.last k).castSucc := Fin.ext hik
        have hi_eq2 : (⟨i.1 + 1, hi⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
          apply Fin.ext; dsimp; omega
        have h1 : ancestorTuple (k + 1) hk v i =
            mkForestNode ⟨k, Nat.lt_of_succ_lt hk⟩ (forestNodeParent v) := by
          refine (congrArg (ancestorTuple (k + 1) hk v) hi_eq1).trans ?_
          refine (Fin.snoc_castSucc _ _ _).trans ?_
          cases k with
          | zero => rfl
          | succ k' => exact Fin.snoc_last _ _
        have h2 : ancestorTuple (k + 1) hk v ⟨i.1 + 1, hi⟩ = mkForestNode ⟨k + 1, hk⟩ v :=
          (congrArg (ancestorTuple (k + 1) hk v) hi_eq2).trans (Fin.snoc_last _ _)
        rw [h1, h2]
        exact ⟨rfl, rfl⟩

private lemma forestLabel_ancestorTuple {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {n : ℕ} :
    ∀ (k : ℕ) (hk : k < n) (v : ForestNodeAt L A n k),
      (fun i ↦ forestLabel (ancestorTuple k hk v i)) = forestTuple v
  | 0, hk, v => by
      ext ⟨i, hi⟩
      have hi0 : i = 0 := by omega
      subst hi0
      rfl
  | k + 1, hk, v => by
      ext ⟨i, hi⟩
      refine Fin.lastCases ?_ ?_ (⟨i, hi⟩ : Fin (k + 2))
      · dsimp only [ancestorTuple]
        rw [Fin.snoc_last]
        rfl
      · intro j
        dsimp only [ancestorTuple]
        rw [Fin.snoc_castSucc, forestTuple_succ v, Fin.snoc_castSucc]
        exact congrFun (forestLabel_ancestorTuple k (Nat.lt_of_succ_lt hk) (forestNodeParent v)) j

private lemma relMap_ancestorTuple_iff {L : Language.{u, v}} [L.IsRelational] {A : Type w}
    {B : Type w'} [L.Structure A] [L.Structure B] {n k r : ℕ} (hk : k < n) (hr : r ≤ k + 1)
    (v : ForestNodeAt L A n k) (h : ForestNode L A n →[L] B) (R : L.Relations r)
    (hα : Structure.RelMap R (suffixTuple hr (forestTuple v))) :
    Structure.RelMap R (suffixTuple hr (fun i ↦ h (ancestorTuple k hk v i))) := by
  have hrelA : Structure.RelMap R
      (suffixTuple hr (fun i ↦ forestLabel (ancestorTuple k hk v i))) := by
    rw [forestLabel_ancestorTuple k hk v]
    exact hα
  have hrelC : Structure.RelMap R (suffixTuple hr (ancestorTuple k hk v)) := by
    rw [forestNode_relMap_iff]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [suffixTuple_apply]
      have hfin : (⟨(k + 1) - r + (i.1 + 1), by omega⟩ : Fin (k + 1)) =
          ⟨((k + 1) - r + i.1) + 1, by omega⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hfin]
      exact ancestorTuple_chain k hk v ⟨(k + 1) - r + i.1, by omega⟩ (by dsimp; omega)
    · change Structure.RelMap R (forestLabel ∘ suffixTuple hr (ancestorTuple k hk v))
      rw [← suffixTuple_comp]
      exact hrelA
  have hres := h.map_rel' R (suffixTuple hr (ancestorTuple k hk v)) hrelC
  change Structure.RelMap R (h ∘ suffixTuple hr (ancestorTuple k hk v)) at hres
  rw [← suffixTuple_comp] at hres
  exact hres

private lemma realize_charFormula_of_hom_aux {L : Language.{u, v}} [L.IsRelational]
    [Finite (Σ r, L.Relations r)] {A : Type w} {B : Type w'}
    [L.Structure A] [L.Structure B] {n : ℕ} (h : ForestNode L A n →[L] B) :
    ∀ (q k : ℕ) (hk : k < n), n - (k + 1) = q →
      ∀ (v : ForestNodeAt L A n k),
        (charFormula L (k + 1) q (typeCode L A q (forestTuple v))).Realize
          (fun i ↦ h (ancestorTuple k hk v i))
  | 0, k, hk, hq, v => by
      rw [realize_charFormula_zero_iff, typeCode_zero]
      intro α hα
      rw [mem_atomicType_iff] at hα ⊢
      exact relMap_ancestorTuple_iff hk (Nat.lt_succ_iff.mp α.1.2) v h α.2 hα
  | q + 1, k, hk, hq, v => by
      have hk' : k + 1 < n := by omega
      have hq' : n - (k + 2) = q := by omega
      rw [realize_charFormula_succ_iff, typeCode_succ]
      refine ⟨?_, ?_⟩
      · intro α hα
        rw [mem_atomicType_iff] at hα ⊢
        exact relMap_ancestorTuple_iff hk (Nat.lt_succ_iff.mp α.1.2) v h α.2 hα
      · rintro s ⟨a', rfl⟩
        have hs : ∃ x : A, typeCode L A (n - (k + 2)) (Fin.snoc (forestTuple v) x) =
            typeCode L A (n - (k + 2)) (Fin.snoc (forestTuple v) a') := ⟨a', rfl⟩
        let w : ForestNodeAt L A n (k + 1) := ⟨v, ⟨_, hs⟩⟩
        have ih := realize_charFormula_of_hom_aux h q (k + 1) hk' hq' w
        have htp_w : typeCode L A q (forestTuple w) =
            typeCode L A q (Fin.snoc (forestTuple v) a') := by
          rw [← hq']
          exact typeCode_forestTuple w
        rw [htp_w] at ih
        refine ⟨h (mkForestNode ⟨k + 1, hk'⟩ w), ?_⟩
        have hanc : (fun i ↦ h (ancestorTuple (k + 1) hk' w i)) =
            Fin.snoc (fun i ↦ h (ancestorTuple k hk v i))
              (h (mkForestNode ⟨k + 1, hk'⟩ w)) := by
          ext ⟨i, hi⟩
          refine Fin.lastCases ?_ ?_ (⟨i, hi⟩ : Fin (k + 2))
          · dsimp only [ancestorTuple]
            rw [Fin.snoc_last, Fin.snoc_last]
          · intro j
            dsimp only [ancestorTuple]
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            rfl
        rwa [← hanc]

/-- Canonical-query property of `Θ_A^n` (`lem:canonical-query`). -/
theorem canonical_query (L : Language.{u, v}) [L.IsRelational]
    [Finite (Σ r, L.Relations r)] (A : Type w) [L.Structure A] {B : Type w'}
    [L.Structure B] {n : ℕ} (hn : 1 ≤ n) :
    (posCharSentence L A n).RealizeStruct B ↔ Nonempty (ForestNode L A n →[L] B) := by
  constructor
  · intro hB
    refine ⟨{
      toFun := fun v ↦ (witnessTuple hn hB v.1.1 v.1.2 v.2).1 (Fin.last v.1.1)
      map_fun' := fun f ↦ isEmptyElim f
      map_rel' := ?_ }⟩
    intro r R xs hxs
    rw [forestNode_relMap_iff] at hxs
    obtain ⟨hchain, hrelA⟩ := hxs
    cases r with
    | zero =>
        obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hB' := hB
        rw [FlutedFormula.realizeStruct_def, posCharSentence_def, charFormulaOf_def, hn'] at hB'
        rw [realize_charFormula_succ_iff, typeCode_succ] at hB'
        let α : At L 0 := ⟨⟨0, Nat.zero_lt_one⟩, R⟩
        have hα : α ∈ atomicType L A Fin.elim0 := by
          rw [mem_atomicType_iff]
          have h0 : suffixTuple (Nat.lt_succ_iff.mp α.1.2) (Fin.elim0 : Fin 0 → A) =
              fun i ↦ forestLabel (xs i) := Subsingleton.elim _ _
          rw [h0]
          exact hrelA
        have hαB := hB'.1 hα
        rw [mem_atomicType_iff] at hαB
        have h0B : suffixTuple (Nat.lt_succ_iff.mp α.1.2) (Fin.elim0 : Fin 0 → B) =
            (fun v ↦ (witnessTuple hn hB v.1.1 v.1.2 v.2).1 (Fin.last v.1.1)) ∘ xs :=
          Subsingleton.elim _ _
        rw [← h0B]
        exact hαB
    | succ r' =>
        let last := xs ⟨r', Nat.lt_succ_self r'⟩
        have hwt_sub :=
          witnessTuple_chain_match hn hB (r' + 1) (Nat.succ_pos r') xs hchain
        have hft_sub :=
          forestTuple_chain_match (r' + 1) (Nat.succ_pos r') xs hchain
        have hr_le : r' + 1 ≤ last.1.1 + 1 := by
          obtain ⟨hle, _⟩ := hwt_sub ⟨0, Nat.succ_pos r'⟩
          exact hle
        have hrel_ft : Structure.RelMap R (suffixTuple hr_le (forestTuple last.2)) := by
          have heq : suffixTuple hr_le (forestTuple last.2) =
              fun i ↦ forestLabel (xs i) := by
            ext i
            rw [suffixTuple_apply]
            exact (hft_sub i).2
          rw [heq]
          exact hrelA
        have hwt_real := (witnessTuple hn hB last.1.1 last.1.2 last.2).2
        have hsub_at := realize_charFormula_typeCodeAt_subset L B hwt_real
        have h_at_eq : typeCodeAt (forestNodeAtType last.2) =
            atomicType L A (forestTuple last.2) := by
          rw [← typeCode_forestTuple last.2, typeCodeAt_typeCode]
        rw [h_at_eq] at hsub_at
        let α : At L (last.1.1 + 1) := ⟨⟨r' + 1, by omega⟩, R⟩
        have hα : α ∈ atomicType L A (forestTuple last.2) := by
          rw [mem_atomicType_iff]
          exact hrel_ft
        have hαB := hsub_at hα
        rw [mem_atomicType_iff] at hαB
        have heq_wt : suffixTuple hr_le
            (witnessTuple hn hB last.1.1 last.1.2 last.2).1 =
            fun i ↦ (witnessTuple hn hB (xs i).1.1 (xs i).1.2 (xs i).2).1
              (Fin.last (xs i).1.1) := by
          ext i
          rw [suffixTuple_apply]
          exact (hwt_sub i).2
        rw [heq_wt] at hαB
        exact hαB
  · rintro ⟨h⟩
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [FlutedFormula.realizeStruct_def, posCharSentence_def, charFormulaOf_def,
      realize_charFormula_succ_iff, typeCode_succ]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨r, hr⟩, R⟩ hα
      have hr0 : r = 0 := by omega
      subst hr0
      rw [mem_atomicType_iff] at hα ⊢
      have hrelC : Structure.RelMap R (Fin.elim0 : Fin 0 → ForestNode L A (n' + 1)) := by
        rw [forestNode_relMap_iff]
        refine ⟨fun i hi ↦ by omega, ?_⟩
        have h0A :
            (fun i ↦ forestLabel ((Fin.elim0 : Fin 0 → ForestNode L A (n' + 1)) i)) =
            suffixTuple (Nat.lt_succ_iff.mp hr) (Fin.elim0 : Fin 0 → A) :=
          Subsingleton.elim _ _
        rw [h0A]
        exact hα
      have hres := h.map_rel' R Fin.elim0 hrelC
      have h0B : (h ∘ Fin.elim0) =
          suffixTuple (Nat.lt_succ_iff.mp hr) (Fin.elim0 : Fin 0 → B) :=
        Subsingleton.elim _ _
      rwa [← h0B]
    · rintro s ⟨a', rfl⟩
      have hsnoc : Fin.snoc (Fin.elim0 : Fin 0 → A) a' = ![a'] := by
        ext ⟨i, hi⟩
        have hi0 : i = 0 := by omega
        subst hi0
        simp [Fin.snoc]
      have ha' : ∃ x : A, typeCode L A n' ![x] = typeCode L A n' (Fin.snoc Fin.elim0 a') :=
        ⟨a', by rw [hsnoc]⟩
      let v : ForestNodeAt L A (n' + 1) 0 := ⟨typeCode L A n' (Fin.snoc Fin.elim0 a'), ha'⟩
      have ih := realize_charFormula_of_hom_aux h n' 0 (Nat.succ_pos n') rfl v
      have htp_v : typeCode L A n' (forestTuple v) =
          typeCode L A n' (Fin.snoc Fin.elim0 a') :=
        typeCode_forestTuple v
      rw [htp_v] at ih
      refine ⟨h (mkForestNode ⟨0, Nat.succ_pos n'⟩ v), ?_⟩
      have hanc : (fun i ↦ h (ancestorTuple 0 (Nat.succ_pos n') v i)) =
          Fin.snoc (Fin.elim0 : Fin 0 → B) (h (mkForestNode ⟨0, Nat.succ_pos n'⟩ v)) := by
        ext ⟨i, hi⟩
        have hi0 : i = 0 := by omega
        subst hi0
        simp [ancestorTuple, Fin.snoc]
      rwa [← hanc]

theorem canonical_self_realize (L : Language.{u, v}) [L.IsRelational]
    [Finite (Σ r, L.Relations r)] (A : Type w) [L.Structure A] {n : ℕ} (hn : 1 ≤ n) :
    (posCharSentence L A n).RealizeStruct (ForestNode L A n) :=
  (canonical_query L A hn).2 ⟨Hom.id L (ForestNode L A n)⟩

theorem canonical_query_in (L : Language.{u, v}) [L.IsRelational]
    [Finite (Σ r, L.Relations r)] (A : Type w) [L.Structure A] {B : Type w'}
    [L.Structure B] {n : ℕ} (hn : 1 ≤ n) :
    (posCharSentence L A n).RealizeStruct B ↔
      Nonempty (CanonicalForestIn.{u, v, w} L A n →[L] B) := by
  rw [canonical_query L A hn]
  constructor
  · rintro ⟨h⟩
    exact ⟨h.comp (canonicalForestEquiv L A n).toHom⟩
  · rintro ⟨h⟩
    exact ⟨h.comp (canonicalForestEquiv L A n).symm.toHom⟩

/-- Local exactness on consecutive downward segments in `C_A^n` (`prop:local-exact`). -/
theorem local_exact {L : Language.{u, v}} [L.IsRelational] {A : Type w} [L.Structure A]
    {n d r : ℕ} (hr : r ≤ d) (vs : Fin d → ForestNode L A n)
    (hchain : ∀ (i : Fin d) (hi : i.1 + 1 < d), ForestParent (vs i) (vs ⟨i.1 + 1, hi⟩))
    (R : L.Relations r) :
    Structure.RelMap R (suffixTuple hr vs) ↔
      Structure.RelMap R (suffixTuple hr (fun i ↦ forestLabel (vs i))) := by
  rw [forestNode_relMap_iff]
  have hseg : ∀ (i : Fin r) (hi : i.1 + 1 < r),
      ForestParent (suffixTuple hr vs i) (suffixTuple hr vs ⟨i.1 + 1, hi⟩) := by
    intro i hi
    simp only [suffixTuple_apply]
    have hfin : (⟨d - r + (i.1 + 1), by omega⟩ : Fin d) =
        ⟨(d - r + i.1) + 1, by omega⟩ := by
      apply Fin.ext; dsimp; omega
    rw [hfin]
    exact hchain ⟨d - r + i.1, by omega⟩ (by dsimp; omega)
  have hfun : (fun i ↦ forestLabel (suffixTuple hr vs i)) =
      suffixTuple hr (fun i ↦ forestLabel (vs i)) := by
    ext i
    simp only [suffixTuple_apply]
  rw [hfun]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hseg, h⟩⟩

/-- Relation breaking in an arbitrary disjoint union of copies of `C_A^n` (`prop:break`). -/
theorem break_disjoint_union {L : Language.{u, v}} [L.IsRelational] {A : Type w}
    [L.Structure A] {I : Type w'} {n r : ℕ} (R : L.Relations r)
    (xs : Fin r → DisjointUnion (fun _ : I ↦ ForestNode L A n))
    (hR : Structure.RelMap R xs) :
    ∃ i : I, (∀ j, (xs j).idx = i) ∧
      ∀ (j : Fin r) (hj : j.1 + 1 < r),
        ForestParent (xs j).val (xs ⟨j.1 + 1, hj⟩).val := by
  rw [disjointUnion_relMap_iff] at hR
  obtain ⟨i, ys, hxs, hrel⟩ := hR
  rw [forestNode_relMap_iff] at hrel
  refine ⟨i, fun j ↦ by rw [hxs j], fun j hj ↦ ?_⟩
  have h1 : (xs j).val = ys j := by rw [hxs j]
  have h2 : (xs ⟨j.1 + 1, hj⟩).val = ys ⟨j.1 + 1, hj⟩ := by rw [hxs ⟨j.1 + 1, hj⟩]
  rw [h1, h2]
  exact hrel.1 j hj

/-- Finite-index specialization of `prop:break` for `CopyUnion k (C_A^n)`. -/
theorem break_copy_union {L : Language.{u, v}} [L.IsRelational] {A : Type w} [L.Structure A]
    {n k r : ℕ} (R : L.Relations r) (xs : Fin r → CopyUnion k (ForestNode L A n))
    (hR : Structure.RelMap R xs) :
    ∃ i : Fin k, (∀ j, (xs j).idx = i) ∧
      ∀ (j : Fin r) (hj : j.1 + 1 < r), ForestParent (xs j).val (xs ⟨j.1 + 1, hj⟩).val := by
  rw [copyUnion_relMap_iff] at hR
  obtain ⟨i, hidx, hrel⟩ := hR
  rw [forestNode_relMap_iff] at hrel
  exact ⟨i, hidx, hrel.1⟩

end CanonicalProperties

end Papers.arxiv_2607_12970
