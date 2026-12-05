module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

import Mathlib.Data.Fintype.Pi

/-!
# Construction Systems, Assembly Trees, Composition Matrices, and Toric Geometry

Formalization of the foundational definitions and structural properties of assembly algebras
(construction systems) from Vicent Ribas Ripoll, "Zombie Compositions in Assembly Algebras and an
Upper Bound on the Size of Chemical Space" (`arXiv:2606.21363v3`), proved under standard Lean
axioms.

## Main declarations

* `DesignSignature`, `AssemblyAlgebra`, `AssemblyAlgebra.blockSet`,
  `AssemblyAlgebra.designSignature`: assembly algebras `(X, BB, ⊕, ν, n₀)` with `m` distinct
  building blocks, set-valued assembly operation `join`, joining multiplicity `nu`, and atomic
  part-count `n0`.
* `AssemblyTree`, `IsAssemblyTreeFor`, `Constructible`, `assemblyIndex`: rooted binary assembly
  trees, realizability, constructibility, minimal-depth construction complexity `AI(O)`, and
  tree depth-vs-leaf bounds (`leafCount ≤ 2 ^ depth`, `depth ≤ leafCount - 1`).
* `totalSize`, `IsCompositionMorphism`, `boundedCompositions`: composition morphisms `π : X → ℕ^m`,
  total size `∑ i, α i`, and complexity bounds `⌈log₂ S(O)⌉ ≤ AI(O) ≤ S(O) - 1`.
* `compositionMatrix`, `compositionMatrixRat`, `assemblyMonomialHom`, `assemblyToricIdeal`,
  `assemblyToricQuotient`, `assemblyToricVariety`: the `m × N` composition matrix `A`, the toric
  ideal `I_A = ker(t_j ↦ x^{α(j)}) = ⟨t^u - t^v : A u = A v⟩`, the quotient semigroup-algebra
  presentation via `TauCeti.quotientToricIdealAlgEquivClosure`, and the toric variety `V(I_A)`.
* `fiber`, `depthFiber`, `subDepthFiber`, `reachableSet`, `growthFunction`: fibers `π⁻¹(α)`
  stratified by assembly index, finiteness of `reachableSet S a` under finite joins, and the
  growth function `N(a)` expressed over bounded compositions.
* `wordAssemblyAlgebra`, `wordComp`, `wordEnsemble`: non-vacuity benchmark on `List (Fin 2)`.

## Source correspondence

Corresponds to Section 2 ("Construction Systems and Their Toric Geometry") of
`zombie_compositions_arxiv.tex` (`arXiv:2606.21363v3`): construction systems and design signatures,
assembly trees and construction complexity, composition morphism and total size, composition
matrix, assembly toric ideal and variety, fibers and depth stratification, and growth function.
-/

@[expose] public section

namespace Papers.arxiv_2606_21363

/-! ### 1. Design Signatures and Assembly Algebras -/

section AssemblyAlgebra

/-- The design signature `(m, ν, n₀)` of an assembly algebra, recording the number of building
blocks `m`, the joining multiplicity `ν : ℕ → ℕ → ℕ`, and the atomic part-count `n₀`. -/
@[ext]
structure DesignSignature where
  /-- The number of distinct building blocks. -/
  numBlocks : ℕ
  /-- The joining multiplicity `ν n₁ n₂` for objects of `n₁` and `n₂` constituent parts. -/
  nu : ℕ → ℕ → ℕ
  /-- The part-count `n₀` of a single building block. -/
  n0 : ℕ

/-- An assembly algebra (construction system) on a carrier `X` with `m` indexed building blocks,
a set-valued binary assembly operation `join`, a joining multiplicity `nu`, and an atomic
part-count `n0`. -/
structure AssemblyAlgebra (m : ℕ) (X : Type*) where
  /-- The injective family of `m` distinct building blocks in `X`. -/
  blocks : Fin m ↪ X
  /-- The set-valued assembly operation `⊕ : X × X → P(X)`. -/
  join : X → X → Set X
  /-- The joining multiplicity `ν : ℕ → ℕ → ℕ`. -/
  nu : ℕ → ℕ → ℕ
  /-- The part-count `n₀` of a single building block. -/
  n0 : ℕ

/-- The design signature `(m, ν, n₀)` extracted from an assembly algebra `S`. -/
def AssemblyAlgebra.designSignature {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) :
    DesignSignature := ⟨m, S.nu, S.n0⟩

/-- Definitional unfolding of `AssemblyAlgebra.designSignature`. -/
theorem AssemblyAlgebra.designSignature_def {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) :
    S.designSignature = ⟨m, S.nu, S.n0⟩ := rfl
@[simp, grind =] theorem AssemblyAlgebra.designSignature_numBlocks {m : ℕ} {X : Type*}
    (S : AssemblyAlgebra m X) : S.designSignature.numBlocks = m := rfl
@[simp, grind =] theorem AssemblyAlgebra.designSignature_nu {m : ℕ} {X : Type*}
    (S : AssemblyAlgebra m X) : S.designSignature.nu = S.nu := rfl
@[simp, grind =] theorem AssemblyAlgebra.designSignature_n0 {m : ℕ} {X : Type*}
    (S : AssemblyAlgebra m X) : S.designSignature.n0 = S.n0 := rfl

/-- The finite set `BB ⊆ X` of building blocks of an assembly algebra `S`. -/
def AssemblyAlgebra.blockSet {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) : Finset X :=
  Finset.univ.map S.blocks
/-- Definitional unfolding of `AssemblyAlgebra.blockSet`. -/
theorem AssemblyAlgebra.blockSet_def {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) :
    S.blockSet = Finset.univ.map S.blocks := rfl
theorem AssemblyAlgebra.mem_blockSet_iff {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) {x : X} :
    x ∈ S.blockSet ↔ ∃ i : Fin m, S.blocks i = x := by simp [AssemblyAlgebra.blockSet_def]
@[simp] theorem AssemblyAlgebra.blocks_mem_blockSet {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (i : Fin m) : S.blocks i ∈ S.blockSet := (S.mem_blockSet_iff).2 ⟨i, rfl⟩
@[simp, grind =] theorem AssemblyAlgebra.card_blockSet {m : ℕ} {X : Type*}
    (S : AssemblyAlgebra m X) : S.blockSet.card = m := by simp [AssemblyAlgebra.blockSet_def]
theorem AssemblyAlgebra.blocks_injective {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) :
    Function.Injective S.blocks := S.blocks.injective

end AssemblyAlgebra

/-! ### 2. Assembly Trees and Construction Complexity -/

section AssemblyTree

/-- A rooted binary assembly tree over `S : AssemblyAlgebra m X`, whose leaves are indexed by
building blocks `Fin m` and whose internal nodes carry an object label `val : X` together with
left and right subtrees. -/
inductive AssemblyTree {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) : Type _
  | leaf (i : Fin m) : AssemblyTree S
  | node (val : X) (left right : AssemblyTree S) : AssemblyTree S

namespace AssemblyTree

variable {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}

private def encodePrefix : AssemblyTree S → List (Fin m ⊕ X)
  | .leaf i => [Sum.inl i]
  | .node val l r => Sum.inr val :: (encodePrefix l ++ encodePrefix r)

private lemma encodePrefix_append_inj :
    ∀ {t₁ t₂ : AssemblyTree S} {s₁ s₂ : List (Fin m ⊕ X)},
      encodePrefix t₁ ++ s₁ = encodePrefix t₂ ++ s₂ → t₁ = t₂ ∧ s₁ = s₂
  | .leaf i, .leaf j, _, _, h => by
    simp only [encodePrefix, List.singleton_append, List.cons.injEq, Sum.inl.injEq] at h
    exact ⟨congrArg leaf h.1, h.2⟩
  | .leaf _, .node _ _ _, _, _, h => by simp [encodePrefix] at h
  | .node _ _ _, .leaf _, _, _, h => by simp [encodePrefix] at h
  | .node v₁ l₁ r₁, .node v₂ l₂ r₂, _, _, h => by
    simp only [encodePrefix, List.cons_append, List.append_assoc, List.cons.injEq,
      Sum.inr.injEq] at h
    obtain ⟨hv, hrest⟩ := h
    obtain ⟨hl, hr⟩ := encodePrefix_append_inj hrest
    obtain ⟨hr', hs⟩ := encodePrefix_append_inj hr
    exact ⟨by subst hv; subst hl; subst hr'; rfl, hs⟩

private lemma encodePrefix_injective : Function.Injective (encodePrefix (S := S)) := fun _ _ h ↦
  (encodePrefix_append_inj (s₁ := []) (s₂ := []) (by simpa using h)).1

instance [Countable X] : Countable (AssemblyTree S) := encodePrefix_injective.countable

/-- The root label of an assembly tree `T`. -/
def root : AssemblyTree S → X
  | .leaf i => S.blocks i
  | .node val _ _ => val
@[simp, grind =] theorem root_leaf (i : Fin m) :
    (AssemblyTree.leaf i : AssemblyTree S).root = S.blocks i := rfl
@[simp, grind =] theorem root_node (val : X) (l r : AssemblyTree S) :
    (AssemblyTree.node val l r).root = val := rfl

/-- The depth of an assembly tree `T`: `0` on leaves and `max l.depth r.depth + 1` on nodes. -/
def depth : AssemblyTree S → ℕ
  | .leaf _ => 0
  | .node _ l r => max l.depth r.depth + 1
@[simp, grind =] theorem depth_leaf (i : Fin m) :
    (AssemblyTree.leaf i : AssemblyTree S).depth = 0 := rfl
@[simp, grind =] theorem depth_node (val : X) (l r : AssemblyTree S) :
    (AssemblyTree.node val l r).depth = max l.depth r.depth + 1 := rfl

/-- The number of leaves (building-block instances) of an assembly tree `T`. -/
def leafCount : AssemblyTree S → ℕ
  | .leaf _ => 1
  | .node _ l r => l.leafCount + r.leafCount
@[simp, grind =] theorem leafCount_leaf (i : Fin m) :
    (AssemblyTree.leaf i : AssemblyTree S).leafCount = 1 := rfl
@[simp, grind =] theorem leafCount_node (val : X) (l r : AssemblyTree S) :
    (AssemblyTree.node val l r).leafCount = l.leafCount + r.leafCount := rfl
theorem one_le_leafCount (T : AssemblyTree S) : 1 ≤ T.leafCount := by
  induction T with | leaf _ => simp | node _ l r ihl ihr => simp [leafCount]; omega

/-- The multiset of building-block leaf multiplicities in an assembly tree `T`. -/
def composition : AssemblyTree S → (Fin m → ℕ)
  | .leaf i => Pi.single i 1
  | .node _ l r => l.composition + r.composition
@[simp, grind =] theorem composition_leaf (i : Fin m) :
    (AssemblyTree.leaf i : AssemblyTree S).composition = Pi.single i 1 := rfl
@[simp, grind =] theorem composition_node (val : X) (l r : AssemblyTree S) :
    (AssemblyTree.node val l r).composition = l.composition + r.composition := rfl

/-- An assembly tree `T` is realizable in `S` when every internal node label belongs to the
set-valued assembly product `S.join l.root r.root` of its children's roots. -/
def IsRealizable : AssemblyTree S → Prop
  | .leaf _ => True
  | .node val l r => val ∈ S.join l.root r.root ∧ l.IsRealizable ∧ r.IsRealizable
@[simp] theorem isRealizable_leaf (i : Fin m) :
    (AssemblyTree.leaf i : AssemblyTree S).IsRealizable := trivial
@[simp] theorem isRealizable_node (val : X) (l r : AssemblyTree S) :
    (AssemblyTree.node val l r).IsRealizable ↔
      val ∈ S.join l.root r.root ∧ l.IsRealizable ∧ r.IsRealizable := Iff.rfl

/-- A binary tree of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth (T : AssemblyTree S) : T.leafCount ≤ 2 ^ T.depth := by
  induction T with
  | leaf _ => simp
  | node _ l r ihl ihr =>
    rw [leafCount_node, depth_node, Nat.pow_succ]
    have hl := ihl.trans (Nat.pow_le_pow_right (by omega) (le_max_left l.depth r.depth))
    have hr := ihr.trans (Nat.pow_le_pow_right (by omega) (le_max_right l.depth r.depth))
    omega

/-- The depth of a binary assembly tree is at most `leafCount - 1`. -/
theorem depth_le_leafCount_sub_one (T : AssemblyTree S) : T.depth ≤ T.leafCount - 1 := by
  induction T with
  | leaf _ => simp
  | node _ l r ihl ihr =>
    have := l.one_le_leafCount; have := r.one_le_leafCount; rw [depth_node, leafCount_node]; omega

end AssemblyTree

/-- `IsAssemblyTreeFor S O T` holds when `T` is a realizable assembly tree in `S` whose root
equals `O`. -/
def IsAssemblyTreeFor {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (O : X)
    (T : AssemblyTree S) : Prop := T.IsRealizable ∧ T.root = O

/-- Definitional unfolding of `IsAssemblyTreeFor`. -/
theorem isAssemblyTreeFor_def {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (O : X)
    (T : AssemblyTree S) : IsAssemblyTreeFor S O T ↔ T.IsRealizable ∧ T.root = O := Iff.rfl
@[simp] theorem isAssemblyTreeFor_leaf {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (i : Fin m) :
    IsAssemblyTreeFor S (S.blocks i) (.leaf i) := ⟨trivial, rfl⟩
theorem isAssemblyTreeFor_join {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X} {O₁ O₂ O : X}
    {T₁ T₂ : AssemblyTree S} (h₁ : IsAssemblyTreeFor S O₁ T₁)
    (h₂ : IsAssemblyTreeFor S O₂ T₂) (hjoin : O ∈ S.join O₁ O₂) :
    IsAssemblyTreeFor S O (.node O T₁ T₂) :=
  ⟨⟨by simpa [h₁.2, h₂.2] using hjoin, h₁.1, h₂.1⟩, rfl⟩

/-- An object `O : X` is constructible in `S` if it admits at least one assembly tree. -/
def Constructible {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (O : X) : Prop :=
  ∃ T : AssemblyTree S, IsAssemblyTreeFor S O T
/-- Definitional unfolding of `Constructible`. -/
theorem constructible_def {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (O : X) :
    Constructible S O ↔ ∃ T : AssemblyTree S, IsAssemblyTreeFor S O T := Iff.rfl
theorem constructible_block {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (i : Fin m) :
    Constructible S (S.blocks i) := ⟨.leaf i, isAssemblyTreeFor_leaf S i⟩
theorem constructible_of_mem_blockSet {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) {O : X}
    (h : O ∈ S.blockSet) : Constructible S O := by
  obtain ⟨i, rfl⟩ := (S.mem_blockSet_iff).1 h; exact constructible_block S i
theorem constructible_join {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X} {O₁ O₂ O : X}
    (h₁ : Constructible S O₁) (h₂ : Constructible S O₂) (hjoin : O ∈ S.join O₁ O₂) :
    Constructible S O := by
  obtain ⟨T₁, hT₁⟩ := h₁; obtain ⟨T₂, hT₂⟩ := h₂
  exact ⟨.node O T₁ T₂, isAssemblyTreeFor_join hT₁ hT₂ hjoin⟩
theorem countable_constructible {m : ℕ} {X : Type*} [Countable X] (S : AssemblyAlgebra m X) :
    {O : X | Constructible S O}.Countable := Set.to_countable _

/-- The construction complexity (assembly index) `AI(O)` of an object `O` in `S`, defined as the
minimum depth of an assembly tree for `O` when `O` is constructible, and `0` otherwise. -/
noncomputable def assemblyIndex {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (O : X) : ℕ :=
  let _ := Classical.propDecidable (Constructible S O)
  if h : Constructible S O then
    @Nat.find (fun d ↦ ∃ T : AssemblyTree S, IsAssemblyTreeFor S O T ∧ T.depth = d)
      (Classical.decPred _) ⟨h.choose.depth, h.choose, h.choose_spec, rfl⟩
  else 0

theorem assemblyIndex_of_not_constructible {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X} {O : X}
    (h : ¬ Constructible S O) : assemblyIndex S O = 0 := by rw [assemblyIndex]; split_ifs; rfl

/-- For a constructible object `O`, there exists an assembly tree for `O` realizing
`assemblyIndex S O`. -/
theorem exists_assemblyTree_depth_eq_assemblyIndex {m : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {O : X} (h : Constructible S O) :
    ∃ T : AssemblyTree S, IsAssemblyTreeFor S O T ∧ T.depth = assemblyIndex S O := by
  rw [assemblyIndex]; split_ifs
  exact @Nat.find_spec (fun d ↦ ∃ T : AssemblyTree S, IsAssemblyTreeFor S O T ∧ T.depth = d)
    (Classical.decPred _) ⟨h.choose.depth, h.choose, h.choose_spec, rfl⟩

/-- The assembly index of `O` is bounded above by the depth of any assembly tree for `O`. -/
theorem assemblyIndex_le_depth {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X} {O : X}
    {T : AssemblyTree S} (hT : IsAssemblyTreeFor S O T) : assemblyIndex S O ≤ T.depth := by
  have h : Constructible S O := ⟨T, hT⟩
  rw [assemblyIndex]; split_ifs
  exact @Nat.find_min' (fun d ↦ ∃ T : AssemblyTree S, IsAssemblyTreeFor S O T ∧ T.depth = d)
    (Classical.decPred _) ⟨h.choose.depth, h.choose, h.choose_spec, rfl⟩ T.depth ⟨T, hT, rfl⟩

/-- Lower bound on `assemblyIndex S O` from a uniform depth lower bound over assembly trees. -/
theorem le_assemblyIndex {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X} {O : X}
    (h : Constructible S O) {a : ℕ}
    (ha : ∀ T : AssemblyTree S, IsAssemblyTreeFor S O T → a ≤ T.depth) :
    a ≤ assemblyIndex S O := by
  obtain ⟨T, hT, hdepth⟩ := exists_assemblyTree_depth_eq_assemblyIndex h; exact hdepth ▸ ha T hT

@[simp] theorem assemblyIndex_block {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (i : Fin m) :
    assemblyIndex S (S.blocks i) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using assemblyIndex_le_depth (isAssemblyTreeFor_leaf S i))

/-- A constructible object has assembly index `0` if and only if it is a building block. -/
theorem assemblyIndex_eq_zero_iff {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X} {O : X}
    (h : Constructible S O) : assemblyIndex S O = 0 ↔ O ∈ S.blockSet := by
  constructor
  · intro h0
    obtain ⟨T, hT, hdepth⟩ := exists_assemblyTree_depth_eq_assemblyIndex h
    rw [h0] at hdepth
    cases T with
    | leaf i => rw [← hT.2, AssemblyTree.root_leaf]; exact S.blocks_mem_blockSet i
    | node _ _ _ => simp at hdepth
  · intro hmem; obtain ⟨i, rfl⟩ := (S.mem_blockSet_iff).1 hmem; exact assemblyIndex_block S i

/-- Assembly index is subadditive under `S.join` up to `+ 1`. -/
theorem assemblyIndex_join_le {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X} {O₁ O₂ O : X}
    (h₁ : Constructible S O₁) (h₂ : Constructible S O₂) (hjoin : O ∈ S.join O₁ O₂) :
    assemblyIndex S O ≤ max (assemblyIndex S O₁) (assemblyIndex S O₂) + 1 := by
  obtain ⟨T₁, hT₁, hd₁⟩ := exists_assemblyTree_depth_eq_assemblyIndex h₁
  obtain ⟨T₂, hT₂, hd₂⟩ := exists_assemblyTree_depth_eq_assemblyIndex h₂
  simpa [AssemblyTree.depth_node, hd₁, hd₂] using
    assemblyIndex_le_depth (isAssemblyTreeFor_join hT₁ hT₂ hjoin)

end AssemblyTree

/-! ### 3. Composition Morphism and Total Size -/

section Composition

/-- The total size `S(α) = ∑ i, α i` of a composition vector `α : Fin m → ℕ`. -/
def totalSize {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ i : Fin m, α i
/-- Definitional unfolding of `totalSize`. -/
theorem totalSize_def {m : ℕ} (α : Fin m → ℕ) : totalSize α = ∑ i : Fin m, α i := rfl
@[simp, grind =] theorem totalSize_zero (m : ℕ) : totalSize (0 : Fin m → ℕ) = 0 := by
  simp [totalSize_def]
@[simp, grind =] theorem totalSize_add {m : ℕ} (α β : Fin m → ℕ) :
    totalSize (α + β) = totalSize α + totalSize β := by simp [totalSize_def, Finset.sum_add_distrib]
@[simp, grind =] theorem totalSize_single {m : ℕ} (i : Fin m) (k : ℕ) :
    totalSize (Pi.single i k) = k := by simp [totalSize_def]
theorem totalSize_nsmul {m : ℕ} (k : ℕ) (α : Fin m → ℕ) :
    totalSize (k • α) = k * totalSize α := by simp [totalSize_def, Finset.mul_sum]
@[simp, grind =] theorem totalSize_composition_eq_leafCount {m : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} (T : AssemblyTree S) : totalSize T.composition = T.leafCount := by
  induction T with
  | leaf _ => simp
  | node _ l r ihl ihr => simp [ihl, ihr]

/-- A map `π : X → (Fin m → ℕ)` is a composition morphism for `S` when it sends each building
block `S.blocks i` to the `i`-th standard basis vector and distributes additively across every
realizable join `z ∈ S.join x y`. -/
def IsCompositionMorphism {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (π : X → (Fin m → ℕ)) : Prop :=
  (∀ i : Fin m, π (S.blocks i) = Pi.single i 1) ∧
    ∀ ⦃x y z : X⦄, z ∈ S.join x y → π z = π x + π y
/-- Definitional unfolding of `IsCompositionMorphism`. -/
theorem isCompositionMorphism_def {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (π : X → (Fin m → ℕ)) :
    IsCompositionMorphism S π ↔
      (∀ i : Fin m, π (S.blocks i) = Pi.single i 1) ∧
        ∀ ⦃x y z : X⦄, z ∈ S.join x y → π z = π x + π y := Iff.rfl

/-- Along any composition morphism `π`, `π O` agrees with the leaf composition of any assembly
tree for `O`. -/
theorem IsCompositionMorphism.composition_eq_of_isAssemblyTreeFor {m : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) :
    ∀ {T : AssemblyTree S} {O : X}, IsAssemblyTreeFor S O T → π O = T.composition
  | .leaf i, _, hT => by
    rw [← hT.2, AssemblyTree.root_leaf, AssemblyTree.composition_leaf]; exact hπ.1 i
  | .node _ l r, _, hT => by
    obtain ⟨⟨hjoin, hl, hr⟩, rfl⟩ := hT
    rw [AssemblyTree.root_node, AssemblyTree.composition_node, hπ.2 hjoin,
      hπ.composition_eq_of_isAssemblyTreeFor ⟨hl, rfl⟩,
      hπ.composition_eq_of_isAssemblyTreeFor ⟨hr, rfl⟩]

theorem IsCompositionMorphism.one_le_totalSize {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) {O : X} (h : Constructible S O) :
    1 ≤ totalSize (π O) := by
  obtain ⟨T, hT⟩ := h
  rw [hπ.composition_eq_of_isAssemblyTreeFor hT, totalSize_composition_eq_leafCount]
  exact T.one_le_leafCount

/-- Upper bound `S(O) ≤ 2 ^ AI(O)` on total size in terms of construction complexity. -/
theorem IsCompositionMorphism.totalSize_le_two_pow_assemblyIndex {m : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) {O : X}
    (h : Constructible S O) : totalSize (π O) ≤ 2 ^ assemblyIndex S O := by
  obtain ⟨T, hT, hd⟩ := exists_assemblyTree_depth_eq_assemblyIndex h
  rw [hπ.composition_eq_of_isAssemblyTreeFor hT, totalSize_composition_eq_leafCount, ← hd]
  exact T.leafCount_le_two_pow_depth

/-- Binary-logarithm lower bound `⌈log₂ S(O)⌉ ≤ AI(O)`. -/
theorem IsCompositionMorphism.clog_totalSize_le_assemblyIndex {m : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) {O : X}
    (h : Constructible S O) : Nat.clog 2 (totalSize (π O)) ≤ assemblyIndex S O :=
  (Nat.clog_le_iff_le_pow (by decide)).2 (hπ.totalSize_le_two_pow_assemblyIndex h)

/-- Linear upper bound `AI(O) ≤ S(O) - 1` on construction complexity. -/
theorem IsCompositionMorphism.assemblyIndex_le_totalSize_sub_one {m : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) {O : X}
    (h : Constructible S O) : assemblyIndex S O ≤ totalSize (π O) - 1 := by
  obtain ⟨T, hT⟩ := h
  calc assemblyIndex S O ≤ T.depth := assemblyIndex_le_depth hT
    _ ≤ T.leafCount - 1 := T.depth_le_leafCount_sub_one
    _ = totalSize (π O) - 1 := by
      rw [hπ.composition_eq_of_isAssemblyTreeFor hT, totalSize_composition_eq_leafCount]

/-- The finite set of all composition vectors `α : Fin m → ℕ` with total size at most `B`. -/
def boundedCompositions (m B : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (B + 1)).filter fun α ↦ totalSize α ≤ B
@[simp, grind =] theorem mem_boundedCompositions_iff {m B : ℕ} {α : Fin m → ℕ} :
    α ∈ boundedCompositions m B ↔ totalSize α ≤ B := by
  refine ⟨fun h ↦ (Finset.mem_filter.1 h).2, fun h ↦ Finset.mem_filter.2
    ⟨Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 (Nat.lt_succ_of_le ?_), h⟩⟩
  exact (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h
theorem finite_totalSize_le (m B : ℕ) : Set.Finite {α : Fin m → ℕ | totalSize α ≤ B} :=
  (boundedCompositions m B).finite_toSet.subset fun _ h ↦ mem_boundedCompositions_iff.2 h

end Composition

/-! ### 4. Composition Matrix, Assembly Toric Ideal, and Toric Variety -/

section ToricGeometry

/-- The `m × N` composition matrix `A` whose `j`-th column is `α j : Fin m → ℕ`. -/
def compositionMatrix {m N : ℕ} (α : Fin N → (Fin m → ℕ)) : Matrix (Fin m) (Fin N) ℕ :=
  Matrix.of fun i j ↦ α j i

/-- Definitional unfolding of `compositionMatrix`. -/
theorem compositionMatrix_def {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    compositionMatrix α = Matrix.of fun i j ↦ α j i := rfl
@[simp, grind =] theorem compositionMatrix_apply {m N : ℕ} (α : Fin N → (Fin m → ℕ))
    (i : Fin m) (j : Fin N) : compositionMatrix α i j = α j i := rfl

/-- The rational composition matrix `A ∈ ℚ^{m × N}` obtained by casting entries to `ℚ`. -/
def compositionMatrixRat {m N : ℕ} (α : Fin N → (Fin m → ℕ)) : Matrix (Fin m) (Fin N) ℚ :=
  (compositionMatrix α).map Nat.cast
/-- Definitional unfolding of `compositionMatrixRat`. -/
theorem compositionMatrixRat_def {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    compositionMatrixRat α = (compositionMatrix α).map Nat.cast := rfl
@[simp, grind =] theorem compositionMatrixRat_apply {m N : ℕ} (α : Fin N → (Fin m → ℕ))
    (i : Fin m) (j : Fin N) : compositionMatrixRat α i j = (α j i : ℚ) := rfl

/-- The finitely supported exponent vector in `Fin m →₀ ℕ` corresponding to column `α j`. -/
noncomputable def colExp {m N : ℕ} (α : Fin N → (Fin m → ℕ)) (j : Fin N) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (α j)
@[simp, grind =] theorem colExp_apply {m N : ℕ} (α : Fin N → (Fin m → ℕ)) (j : Fin N)
    (i : Fin m) : colExp α j i = α j i := rfl

theorem linearCombination_colExp_apply {m N : ℕ} (α : Fin N → (Fin m → ℕ)) (u : Fin N →₀ ℕ)
    (i : Fin m) :
    Finsupp.linearCombination ℕ (colExp α) u i = (compositionMatrix α).mulVec u i := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp [Matrix.mulVec, dotProduct, mul_comm]

theorem linearCombination_colExp_eq_iff_mulVec_eq {m N : ℕ} (α : Fin N → (Fin m → ℕ))
    (u v : Fin N →₀ ℕ) :
    Finsupp.linearCombination ℕ (colExp α) u = Finsupp.linearCombination ℕ (colExp α) v ↔
      (compositionMatrix α).mulVec u = (compositionMatrix α).mulVec v := by
  constructor <;> intro h <;> ext i
  · simpa [linearCombination_colExp_apply] using DFunLike.congr_fun h i
  · rw [linearCombination_colExp_apply, linearCombination_colExp_apply]; exact congrFun h i

theorem mulVec_nat_eq_iff_mulVec_rat_eq {m N : ℕ} (α : Fin N → (Fin m → ℕ)) (u v : Fin N → ℕ) :
    (compositionMatrix α).mulVec u = (compositionMatrix α).mulVec v ↔
      (compositionMatrixRat α).mulVec (fun j ↦ (u j : ℚ)) =
        (compositionMatrixRat α).mulVec (fun j ↦ (v j : ℚ)) := by
  constructor <;> intro h <;> ext i <;>
    have hi := congrFun h i <;>
    simp only [Matrix.mulVec, dotProduct, compositionMatrixRat_apply,
      compositionMatrix_apply] at hi ⊢ <;> exact_mod_cast hi

/-- The monomial `k`-algebra homomorphism `φ : k[t₁, ..., t_N] →ₐ[k] k[x₁, ..., x_m]` sending
`t_j` to `x^{α(j)}`. -/
noncomputable def assemblyMonomialHom (k : Type*) [CommSemiring k] {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin m) k :=
  MvPolynomial.aeval fun j ↦ MvPolynomial.monomial (colExp α j) (1 : k)
/-- Definitional unfolding of `assemblyMonomialHom`. -/
theorem assemblyMonomialHom_def (k : Type*) [CommSemiring k] {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    assemblyMonomialHom k α =
      MvPolynomial.aeval fun j ↦ MvPolynomial.monomial (colExp α j) (1 : k) := rfl
@[simp, grind =] theorem assemblyMonomialHom_X (k : Type*) [CommSemiring k] {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) (j : Fin N) :
    assemblyMonomialHom k α (MvPolynomial.X j) = MvPolynomial.monomial (colExp α j) (1 : k) := by
  simp [assemblyMonomialHom_def]

theorem assemblyMonomialHom_X_eq_prod (k : Type*) [CommSemiring k] {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) (j : Fin N) :
    assemblyMonomialHom k α (MvPolynomial.X j) =
      ∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) k) ^ α j i := by
  rw [assemblyMonomialHom_X, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  simp

/-- The assembly toric ideal `I_A ⊆ k[t₁, ..., t_N]` associated to a composition family
`α : Fin N → (Fin m → ℕ)`. -/
noncomputable def assemblyToricIdeal (k : Type*) [CommRing k] {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) : Ideal (MvPolynomial (Fin N) k) :=
  TauCeti.toricIdeal k (colExp α)
/-- Definitional unfolding of `assemblyToricIdeal`. -/
theorem assemblyToricIdeal_def (k : Type*) [CommRing k] {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    assemblyToricIdeal k α = TauCeti.toricIdeal k (colExp α) := rfl

/-- `I_A` equals the kernel of `assemblyMonomialHom k α`. -/
theorem assemblyToricIdeal_eq_ker (k : Type*) [CommRing k] {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    assemblyToricIdeal k α = RingHom.ker (assemblyMonomialHom k α) := by
  rw [assemblyToricIdeal_def, TauCeti.toricIdeal_eq_ker_aeval_monomial, assemblyMonomialHom_def]

/-- `I_A` is generated by all binomials `t^u - t^v` with `A u = A v`. -/
theorem assemblyToricIdeal_eq_span (k : Type*) [CommRing k] {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    assemblyToricIdeal k α = Ideal.span {p | ∃ u v : Fin N →₀ ℕ,
      (compositionMatrix α).mulVec u = (compositionMatrix α).mulVec v ∧
        p = MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial v 1} := by
  rw [assemblyToricIdeal_def, TauCeti.toricIdeal_eq_span]; congr 1; ext p
  simp only [Set.mem_ofPred_eq, linearCombination_colExp_eq_iff_mulVec_eq]

theorem binomial_mem_assemblyToricIdeal_iff {k : Type*} [CommRing k] [Nontrivial k] {m N : ℕ}
    {α : Fin N → (Fin m → ℕ)} {u v : Fin N →₀ ℕ} :
    MvPolynomial.monomial u (1 : k) - MvPolynomial.monomial v 1 ∈ assemblyToricIdeal k α ↔
      (compositionMatrix α).mulVec u = (compositionMatrix α).mulVec v := by
  rw [assemblyToricIdeal_def, TauCeti.monomial_sub_monomial_mem_toricIdeal_iff,
    linearCombination_colExp_eq_iff_mulVec_eq]

private lemma prod_X_pow_eq_monomial (k : Type*) [CommSemiring k] {N : ℕ} (u : Fin N → ℕ) :
    (∏ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) k) ^ u j) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm u) (1 : k) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]; rfl

theorem prod_X_pow_sub_mem_assemblyToricIdeal_iff {k : Type*} [CommRing k] [Nontrivial k] {m N : ℕ}
    {α : Fin N → (Fin m → ℕ)} {u v : Fin N → ℕ} :
    (∏ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) k) ^ u j) -
        (∏ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) k) ^ v j) ∈
          assemblyToricIdeal k α ↔
      (compositionMatrix α).mulVec u = (compositionMatrix α).mulVec v := by
  rw [prod_X_pow_eq_monomial, prod_X_pow_eq_monomial, binomial_mem_assemblyToricIdeal_iff]; rfl

/-- Over an integral domain `k`, the assembly toric ideal `I_A` is prime. -/
theorem assemblyToricIdeal_isPrime (k : Type*) [CommRing k] [IsDomain k] {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) : (assemblyToricIdeal k α).IsPrime := by
  rw [assemblyToricIdeal_eq_ker]; exact RingHom.ker_isPrime _

/-- The coordinate ring `k[t₁, ..., t_N] ⧸ I_A` of the assembly toric variety. -/
abbrev assemblyToricQuotient (k : Type*) [CommRing k] {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) : Type _ := MvPolynomial (Fin N) k ⧸ assemblyToricIdeal k α

/-- The binomial presentation identifying `k[t₁, ..., t_N] ⧸ I_A` with the semigroup algebra of
the submonoid generated by the columns `colExp α j`. -/
noncomputable def assemblyToricQuotientAlgEquivClosure (k : Type*) [CommRing k] {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) :
    assemblyToricQuotient k α ≃ₐ[k]
      AddMonoidAlgebra k (AddSubmonoid.closure (Set.range (colExp α))) :=
  TauCeti.quotientToricIdealAlgEquivClosure k (colExp α)

/-- Homeomorphism between `Spec(k[t₁, ..., t_N] ⧸ I_A)` and the prime spectrum of the generated
semigroup algebra. -/
noncomputable def assemblyToricSpecHomeomorph (k : Type*) [CommRing k] {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) :
    PrimeSpectrum (assemblyToricQuotient k α) ≃ₜ
      PrimeSpectrum (AddMonoidAlgebra k (AddSubmonoid.closure (Set.range (colExp α)))) :=
  PrimeSpectrum.homeomorphOfRingEquiv (assemblyToricQuotientAlgEquivClosure k α).toRingEquiv

/-- Order isomorphism identifying `Spec(k[t₁, ..., t_N] ⧸ I_A)` with `zeroLocus I_A`. -/
noncomputable def assemblyToricSpecOrderIsoZeroLocus (k : Type*) [CommRing k] {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) :
    PrimeSpectrum (assemblyToricQuotient k α) ≃o
      PrimeSpectrum.zeroLocus (R := MvPolynomial (Fin N) k) (assemblyToricIdeal k α : Set _) :=
  Ideal.primeSpectrumQuotientOrderIsoZeroLocus (assemblyToricIdeal k α)

theorem isClosedEmbedding_assemblyToricSpec (k : Type*) [CommRing k] {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) :
    Topology.IsClosedEmbedding
      (PrimeSpectrum.comap (Ideal.Quotient.mk (assemblyToricIdeal k α))) :=
  PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective

theorem isIrreducible_zeroLocus_assemblyToricIdeal (k : Type*) [CommRing k] [IsDomain k] {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) :
    IsIrreducible
      (PrimeSpectrum.zeroLocus (R := MvPolynomial (Fin N) k) (assemblyToricIdeal k α : Set _)) :=
  (PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical (assemblyToricIdeal k α)
    (assemblyToricIdeal_isPrime k α).isRadical).2 (assemblyToricIdeal_isPrime k α)

/-- The classical affine assembly toric variety `X_A = V(I_A) ⊆ 𝔸^N(k)`. -/
def assemblyToricVariety (k : Type*) [CommRing k] {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    Set (Fin N → k) := {x | ∀ p ∈ assemblyToricIdeal k α, MvPolynomial.eval x p = 0}
/-- Definitional unfolding of `assemblyToricVariety`. -/
theorem assemblyToricVariety_def (k : Type*) [CommRing k] {m N : ℕ} (α : Fin N → (Fin m → ℕ)) :
    assemblyToricVariety k α = {x | ∀ p ∈ assemblyToricIdeal k α, MvPolynomial.eval x p = 0} := rfl
theorem mem_assemblyToricVariety_iff {k : Type*} [CommRing k] {m N : ℕ} {α : Fin N → (Fin m → ℕ)}
    {x : Fin N → k} :
    x ∈ assemblyToricVariety k α ↔
      ∀ p ∈ assemblyToricIdeal k α, MvPolynomial.eval x p = 0 := Iff.rfl

/-- A point `x : Fin N → k` lies in `X_A = V(I_A)` if and only if it satisfies every binomial
relation `∏ j, x j ^ u j = ∏ j, x j ^ v j` for `A u = A v`. -/
theorem mem_assemblyToricVariety_iff_binomials {k : Type*} [CommRing k] {m N : ℕ}
    {α : Fin N → (Fin m → ℕ)} {x : Fin N → k} :
    x ∈ assemblyToricVariety k α ↔
      ∀ u v : Fin N →₀ ℕ, (compositionMatrix α).mulVec u = (compositionMatrix α).mulVec v →
        (∏ j : Fin N, x j ^ u j) = ∏ j : Fin N, x j ^ v j := by
  rw [mem_assemblyToricVariety_iff, assemblyToricIdeal_eq_span]
  constructor
  · intro hx u v huv
    have hev := hx _ (Ideal.subset_span ⟨u, v, huv, rfl⟩)
    simp only [map_sub, MvPolynomial.eval_monomial, one_mul, sub_eq_zero] at hev
    simpa [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
      using hev
  · intro h p hp
    induction hp using Submodule.span_induction with
    | mem q hq =>
      rcases hq with ⟨u, v, huv, rfl⟩
      simp only [map_sub, MvPolynomial.eval_monomial, one_mul, sub_eq_zero]
      simpa [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
        using h u v huv
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul _ _ _ hb => simp [hb]

/-- Every parameter `y : Fin m → k` maps into `X_A` via `j ↦ ∏ i, y i ^ (α j i)`. -/
theorem torusParam_mem_assemblyToricVariety {k : Type*} [CommRing k] {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) (y : Fin m → k) :
    (fun j : Fin N ↦ ∏ i : Fin m, y i ^ α j i) ∈ assemblyToricVariety k α := by
  intro p hp
  have hker : assemblyMonomialHom k α p = 0 :=
    (assemblyToricIdeal_eq_ker k α ▸ hp : p ∈ RingHom.ker (assemblyMonomialHom k α))
  have hcomp : MvPolynomial.eval (fun j : Fin N ↦ ∏ i : Fin m, y i ^ α j i) =
      (MvPolynomial.eval y).comp (assemblyMonomialHom k α).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp) fun j ↦ ?_
    rw [MvPolynomial.eval_X, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      assemblyMonomialHom_X_eq_prod]; simp
  rw [congrArg (fun f : MvPolynomial (Fin N) k →+* k ↦ f p) hcomp, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hker, map_zero]

theorem ones_mem_assemblyToricVariety (k : Type*) [CommRing k] {m N : ℕ}
    (α : Fin N → (Fin m → ℕ)) : (fun _ : Fin N ↦ (1 : k)) ∈ assemblyToricVariety k α := by
  simpa using torusParam_mem_assemblyToricVariety α (fun _ : Fin m ↦ (1 : k))

/-- Over an integral domain `k`, each classical point `x ∈ X_A` yields a prime ideal of
`k[t₁, ..., t_N] ⧸ I_A`. -/
noncomputable def pointToPrimeSpectrum {k : Type*} [CommRing k] [IsDomain k] {m N : ℕ}
    {α : Fin N → (Fin m → ℕ)} (x : Fin N → k) (hx : x ∈ assemblyToricVariety k α) :
    PrimeSpectrum (assemblyToricQuotient k α) :=
  ⟨RingHom.ker (Ideal.Quotient.lift (assemblyToricIdeal k α) (MvPolynomial.eval x) hx),
    RingHom.ker_isPrime _⟩

end ToricGeometry

/-! ### 5. Fibers, Complexity Stratification, and Growth Function -/

section FibersAndGrowth

/-- The fiber `Fib(α) = π⁻¹(α)` over a composition `α : Fin m → ℕ`. -/
def fiber {m : ℕ} {X : Type*} (π : X → (Fin m → ℕ)) (α : Fin m → ℕ) : Set X := {O | π O = α}
/-- Definitional unfolding of `fiber`. -/
theorem fiber_def {m : ℕ} {X : Type*} (π : X → (Fin m → ℕ)) (α : Fin m → ℕ) :
    fiber π α = {O | π O = α} := rfl
@[simp, grind =] theorem mem_fiber_iff {m : ℕ} {X : Type*} (π : X → (Fin m → ℕ))
    (α : Fin m → ℕ) (O : X) : O ∈ fiber π α ↔ π O = α := Iff.rfl

/-- The depth-stratified fiber `Fib_a(α) = {O ∈ Fib(α) | Constructible S O ∧ AI(O) = a}`. -/
def depthFiber {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (π : X → (Fin m → ℕ))
    (a : ℕ) (α : Fin m → ℕ) : Set X :=
  {O ∈ fiber π α | Constructible S O ∧ assemblyIndex S O = a}
/-- Definitional unfolding of `depthFiber`. -/
theorem depthFiber_def {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (π : X → (Fin m → ℕ))
    (a : ℕ) (α : Fin m → ℕ) :
    depthFiber S π a α = {O ∈ fiber π α | Constructible S O ∧ assemblyIndex S O = a} := rfl
@[simp, grind =] theorem mem_depthFiber_iff {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (π : X → (Fin m → ℕ)) (a : ℕ) (α : Fin m → ℕ) (O : X) :
    O ∈ depthFiber S π a α ↔ π O = α ∧ Constructible S O ∧ assemblyIndex S O = a := Iff.rfl

/-- The cumulative depth fiber `Fib_{≤ a}(α) = {O ∈ Fib(α) | Constructible S O ∧ AI(O) ≤ a}`. -/
def subDepthFiber {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (π : X → (Fin m → ℕ))
    (a : ℕ) (α : Fin m → ℕ) : Set X :=
  {O ∈ fiber π α | Constructible S O ∧ assemblyIndex S O ≤ a}
/-- Definitional unfolding of `subDepthFiber`. -/
theorem subDepthFiber_def {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (π : X → (Fin m → ℕ))
    (a : ℕ) (α : Fin m → ℕ) :
    subDepthFiber S π a α = {O ∈ fiber π α | Constructible S O ∧ assemblyIndex S O ≤ a} := rfl
@[simp, grind =] theorem mem_subDepthFiber_iff {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (π : X → (Fin m → ℕ)) (a : ℕ) (α : Fin m → ℕ) (O : X) :
    O ∈ subDepthFiber S π a α ↔ π O = α ∧ Constructible S O ∧ assemblyIndex S O ≤ a := Iff.rfl

theorem fiber_disjoint_depth {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (π : X → (Fin m → ℕ)) (α : Fin m → ℕ) :
    Pairwise fun a₁ a₂ ↦ Disjoint (depthFiber S π a₁ α) (depthFiber S π a₂ α) := fun _ _ hne ↦
  Set.disjoint_left.2 fun _ h₁ h₂ ↦ hne (h₁.2.2.symm.trans h₂.2.2)

theorem iUnion_depthFiber_eq {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (π : X → (Fin m → ℕ)) (α : Fin m → ℕ) :
    (⋃ a : ℕ, depthFiber S π a α) = {O ∈ fiber π α | Constructible S O} := by
  ext O; simp only [Set.mem_iUnion, mem_depthFiber_iff, mem_fiber_iff]
  exact ⟨fun ⟨_, hπ, hc, _⟩ ↦ ⟨hπ, hc⟩, fun ⟨hπ, hc⟩ ↦ ⟨assemblyIndex S O, hπ, hc, rfl⟩⟩

theorem fiber_eq_iUnion_depthFiber {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (π : X → (Fin m → ℕ)) (α : Fin m → ℕ) (hcons : ∀ O ∈ fiber π α, Constructible S O) :
    fiber π α = ⋃ a : ℕ, depthFiber S π a α := by
  rw [iUnion_depthFiber_eq]; ext O; exact ⟨fun hO ↦ ⟨hO, hcons O hO⟩, fun hO ↦ hO.1⟩

theorem subDepthFiber_eq_biUnion_depthFiber {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (π : X → (Fin m → ℕ)) (a : ℕ) (α : Fin m → ℕ) :
    subDepthFiber S π a α = ⋃ k ≤ a, depthFiber S π k α := by
  ext O; simp only [mem_subDepthFiber_iff, Set.mem_iUnion, mem_depthFiber_iff, exists_prop]
  exact ⟨fun ⟨hπ, hc, hle⟩ ↦ ⟨assemblyIndex S O, hle, hπ, hc, rfl⟩,
    fun ⟨_, hle, hπ, hc, heq⟩ ↦ ⟨hπ, hc, heq ▸ hle⟩⟩

theorem subDepthFiber_pairwise_disjoint {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (π : X → (Fin m → ℕ)) (a : ℕ) :
    Pairwise fun α₁ α₂ ↦ Disjoint (subDepthFiber S π a α₁) (subDepthFiber S π a α₂) := fun _ _ hne ↦
  Set.disjoint_left.2 fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)

/-- The set of constructible objects in `S` of assembly index at most `a`. -/
def reachableSet {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (a : ℕ) : Set X :=
  {O | Constructible S O ∧ assemblyIndex S O ≤ a}
/-- Definitional unfolding of `reachableSet`. -/
theorem reachableSet_def {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (a : ℕ) :
    reachableSet S a = {O | Constructible S O ∧ assemblyIndex S O ≤ a} := rfl
@[simp, grind =] theorem mem_reachableSet_iff {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (a : ℕ) (O : X) : O ∈ reachableSet S a ↔ Constructible S O ∧ assemblyIndex S O ≤ a := Iff.rfl

theorem reachableSet_zero {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) :
    reachableSet S 0 = (S.blockSet : Set X) := by
  ext O; simp only [mem_reachableSet_iff, Nat.le_zero, Finset.mem_coe]
  exact ⟨fun ⟨hc, h0⟩ ↦ (assemblyIndex_eq_zero_iff hc).1 h0, fun hmem ↦
    ⟨constructible_of_mem_blockSet S hmem,
      (assemblyIndex_eq_zero_iff (constructible_of_mem_blockSet S hmem)).2 hmem⟩⟩

theorem reachableSet_mono {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) {a b : ℕ} (h : a ≤ b) :
    reachableSet S a ⊆ reachableSet S b := fun _ ⟨hc, ha⟩ ↦ ⟨hc, ha.trans h⟩

/-- Inductive depth-bounded layers of objects reachable from `S.blocks` in at most `a` steps. -/
def reachableLayer {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) : ℕ → Set X
  | 0 => Set.range S.blocks
  | a + 1 => reachableLayer S a ∪
      ⋃ x ∈ reachableLayer S a, ⋃ y ∈ reachableLayer S a, S.join x y

private lemma root_mem_reachableLayer {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X} :
    ∀ {T : AssemblyTree S} {a : ℕ}, T.IsRealizable → T.depth ≤ a → T.root ∈ reachableLayer S a
  | .leaf i, 0, _, _ => ⟨i, rfl⟩
  | .leaf i, a + 1, _, _ =>
    Or.inl (root_mem_reachableLayer (T := .leaf i) (a := a) trivial (Nat.zero_le _))
  | .node _ _ _, 0, _, hd => by simp at hd
  | .node val l r, a + 1, ⟨hjoin, hl, hr⟩, hd => by
    simp only [AssemblyTree.depth_node] at hd
    have hdl := le_trans (le_max_left l.depth r.depth) (Nat.succ_le_succ_iff.1 hd)
    have hdr := le_trans (le_max_right l.depth r.depth) (Nat.succ_le_succ_iff.1 hd)
    simp only [reachableLayer, AssemblyTree.root_node, Set.mem_union, Set.mem_iUnion, exists_prop]
    exact Or.inr ⟨l.root, root_mem_reachableLayer hl hdl,
      r.root, root_mem_reachableLayer hr hdr, hjoin⟩

private lemma mem_reachableSet_of_mem_reachableLayer {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X} :
    ∀ {a : ℕ} {O : X}, O ∈ reachableLayer S a → O ∈ reachableSet S a
  | 0, _, ⟨i, rfl⟩ => ⟨constructible_block S i, by simp⟩
  | a + 1, _, Or.inl hO =>
    reachableSet_mono S (Nat.le_succ a) (mem_reachableSet_of_mem_reachableLayer hO)
  | a + 1, _, Or.inr hO => by
    simp only [Set.mem_iUnion, exists_prop] at hO
    rcases hO with ⟨x, hx, y, hy, hjoin⟩
    obtain ⟨hcx, _⟩ := mem_reachableSet_of_mem_reachableLayer hx
    obtain ⟨hcy, _⟩ := mem_reachableSet_of_mem_reachableLayer hy
    exact ⟨constructible_join hcx hcy hjoin, (assemblyIndex_join_le hcx hcy hjoin).trans (by omega)⟩

theorem reachableLayer_eq_reachableSet {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (a : ℕ) :
    reachableLayer S a = reachableSet S a := by
  refine Set.Subset.antisymm (fun _ ↦ mem_reachableSet_of_mem_reachableLayer) fun O ⟨hc, hle⟩ ↦ ?_
  obtain ⟨T, hT, hdepth⟩ := exists_assemblyTree_depth_eq_assemblyIndex hc
  rw [← hT.2]; exact root_mem_reachableLayer hT.1 (hdepth.symm ▸ hle)

private lemma finite_reachableLayer_of_finite_join {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (hjoin : ∀ x y : X, (S.join x y).Finite) : ∀ a : ℕ, (reachableLayer S a).Finite
  | 0 => Set.finite_range S.blocks
  | a + 1 =>
    have ih := finite_reachableLayer_of_finite_join S hjoin a
    ih.union (ih.biUnion fun x _ ↦ ih.biUnion fun y _ ↦ hjoin x y)

/-- If every binary assembly step `S.join x y` is finite, then `reachableSet S a` is finite for
every complexity bound `a`. -/
theorem finite_reachableSet_of_finite_join {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X)
    (hjoin : ∀ x y : X, (S.join x y).Finite) (a : ℕ) : (reachableSet S a).Finite := by
  rw [← reachableLayer_eq_reachableSet]; exact finite_reachableLayer_of_finite_join S hjoin a

/-- The growth function `N(a) = |{O ∈ X : AI(O) ≤ a}|` of an assembly algebra `S`. -/
noncomputable def growthFunction {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (a : ℕ) : ℕ :=
  (reachableSet S a).ncard
/-- Definitional unfolding of `growthFunction`. -/
theorem growthFunction_def {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) (a : ℕ) :
    growthFunction S a = (reachableSet S a).ncard := rfl
@[simp] theorem growthFunction_zero {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) :
    growthFunction S 0 = m := by
  rw [growthFunction_def, reachableSet_zero, Set.ncard_coe_finset, S.card_blockSet]
theorem growthFunction_mono {m : ℕ} {X : Type*} (S : AssemblyAlgebra m X) {a b : ℕ}
    (hab : a ≤ b) (hb : (reachableSet S b).Finite) :
    growthFunction S a ≤ growthFunction S b := Set.ncard_le_ncard (reachableSet_mono S hab) hb

theorem subDepthFiber_eq_empty_of_two_pow_lt_totalSize {m : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) (a : ℕ)
    {α : Fin m → ℕ} (hlt : 2 ^ a < totalSize α) : subDepthFiber S π a α = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro O hO
  have hbound : totalSize (π O) ≤ 2 ^ a :=
    (hπ.totalSize_le_two_pow_assemblyIndex hO.2.1).trans (Nat.pow_le_pow_right (by decide) hO.2.2)
  rw [hO.1] at hbound; omega

theorem reachableSet_eq_biUnion_subDepthFiber {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) (a : ℕ) :
    reachableSet S a = ⋃ α ∈ boundedCompositions m (2 ^ a), subDepthFiber S π a α := by
  ext O; simp only [mem_reachableSet_iff, Set.mem_iUnion, mem_boundedCompositions_iff,
    mem_subDepthFiber_iff, exists_prop]
  exact ⟨fun ⟨hc, hle⟩ ↦ ⟨π O, (hπ.totalSize_le_two_pow_assemblyIndex hc).trans
    (Nat.pow_le_pow_right (by decide) hle), rfl, hc, hle⟩, fun ⟨_, _, _, hc, hle⟩ ↦ ⟨hc, hle⟩⟩

private lemma ncard_biUnion_finset {ι α : Type*} (s : Finset ι) (f : ι → Set α)
    (hfin : ∀ i ∈ s, (f i).Finite)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj' : Disjoint (f a) (⋃ i ∈ s, f i) := Set.disjoint_iUnion₂_right.2 fun i hi ↦
      hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi ha).symm
    have hfa := hfin a (Finset.mem_insert_self a s)
    have hfb := s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hdisj' hfa hfb,
      ih (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj ↦ hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

/-- Stratified decomposition of `N(a)` over compositions `α` with `|α| ≤ 2 ^ a`, assuming
`reachableSet S a` is finite. -/
theorem growthFunction_eq_sum_subDepthFiber {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) {a : ℕ}
    (hfin : (reachableSet S a).Finite) :
    growthFunction S a =
      ∑ α ∈ boundedCompositions m (2 ^ a), (subDepthFiber S π a α).ncard := by
  have hsub : ∀ α ∈ boundedCompositions m (2 ^ a), (subDepthFiber S π a α).Finite :=
    fun α _ ↦ hfin.subset fun _ hO ↦ ⟨hO.2.1, hO.2.2⟩
  rw [growthFunction_def, reachableSet_eq_biUnion_subDepthFiber hπ a]
  exact ncard_biUnion_finset _ _ hsub fun _ _ _ _ hne ↦ subDepthFiber_pairwise_disjoint S π a hne

theorem growthFunction_eq_finsum_subDepthFiber {m : ℕ} {X : Type*} {S : AssemblyAlgebra m X}
    {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) {a : ℕ}
    (hfin : (reachableSet S a).Finite) :
    growthFunction S a = ∑ᶠ α : Fin m → ℕ, (subDepthFiber S π a α).ncard := by
  rw [growthFunction_eq_sum_subDepthFiber hπ hfin, ← finsum_mem_coe_finset]
  conv_rhs => rw [← finsum_mem_univ (f := fun α ↦ (subDepthFiber S π a α).ncard)]
  refine (finsum_mem_inter_support_eq' (fun α ↦ (subDepthFiber S π a α).ncard) _ _
    fun α hsupp ↦ ?_).symm
  simp only [Set.mem_univ, Finset.mem_coe, mem_boundedCompositions_iff, true_iff]
  by_contra hlt
  rw [Function.mem_support, subDepthFiber_eq_empty_of_two_pow_lt_totalSize hπ a
    (Nat.lt_of_not_ge hlt), Set.ncard_empty] at hsupp
  exact hsupp rfl

theorem growthFunction_eq_finsum_nonempty_subDepthFiber {m : ℕ} {X : Type*}
    {S : AssemblyAlgebra m X} {π : X → (Fin m → ℕ)} (hπ : IsCompositionMorphism S π) {a : ℕ}
    (hfin : (reachableSet S a).Finite) :
    growthFunction S a =
      ∑ᶠ α ∈ {α : Fin m → ℕ | (subDepthFiber S π a α).Nonempty}, (subDepthFiber S π a α).ncard := by
  rw [growthFunction_eq_finsum_subDepthFiber hπ hfin, ← finsum_mem_univ]
  refine finsum_mem_inter_support_eq' (fun α ↦ (subDepthFiber S π a α).ncard) _ _ fun α hsupp ↦ ?_
  simp only [Set.mem_univ, Set.mem_ofPred_eq, true_iff]
  exact Set.nonempty_of_ncard_ne_zero (Function.mem_support.1 hsupp)

end FibersAndGrowth

/-! ### 6. Concrete Non-Vacuity Benchmark on Words over `Fin 2` -/

section Benchmark

/-- Concatenation assembly algebra on finite binary words `List (Fin 2)` with building blocks
`[0]` and `[1]`, deterministic joining (`ν ≡ 1`), and atomic part-count `n₀ = 1`. -/
def wordAssemblyAlgebra : AssemblyAlgebra 2 (List (Fin 2)) where
  blocks := ⟨fun i ↦ [i], fun i j h ↦ by simpa using h⟩
  join u v := {u ++ v}
  nu _ _ := 1
  n0 := 1

@[simp] theorem wordAssemblyAlgebra_blocks (i : Fin 2) : wordAssemblyAlgebra.blocks i = [i] := rfl
@[simp] theorem wordAssemblyAlgebra_join (u v : List (Fin 2)) :
    wordAssemblyAlgebra.join u v = {u ++ v} := rfl

/-- The composition map counting occurrences of `0` and `1` in a binary word. -/
def wordComp (w : List (Fin 2)) : Fin 2 → ℕ := fun i ↦ w.count i

theorem isCompositionMorphism_wordComp :
    IsCompositionMorphism wordAssemblyAlgebra wordComp := by
  refine ⟨fun i ↦ ?_, fun x y z hz ↦ ?_⟩
  · ext j; fin_cases i <;> fin_cases j <;> simp [wordComp]
  · simp only [wordAssemblyAlgebra_join, Set.mem_singleton_iff] at hz; subst hz
    ext i; simp [wordComp, List.count_append]

private lemma totalSize_wordComp (w : List (Fin 2)) : totalSize (wordComp w) = w.length := by
  simp only [totalSize_def, wordComp, Fin.sum_univ_two]
  induction w with
  | nil => simp
  | cons a t ih => fin_cases a <;> simp <;> omega

theorem not_constructible_nil : ¬ Constructible wordAssemblyAlgebra ([] : List (Fin 2)) := by
  intro h; have h1 := isCompositionMorphism_wordComp.one_le_totalSize h
  simp [totalSize_wordComp] at h1

private lemma assemblyIndex_two_word (a b : Fin 2) :
    assemblyIndex wordAssemblyAlgebra [a, b] = 1 := by
  have hT : IsAssemblyTreeFor wordAssemblyAlgebra [a, b] (.node [a, b] (.leaf a) (.leaf b)) :=
    isAssemblyTreeFor_join (isAssemblyTreeFor_leaf _ a) (isAssemblyTreeFor_leaf _ b) (by simp)
  have hle : assemblyIndex wordAssemblyAlgebra [a, b] ≤ 1 := by
    simpa using assemblyIndex_le_depth hT
  have hne : assemblyIndex wordAssemblyAlgebra [a, b] ≠ 0 := by
    intro h0; obtain ⟨i, hi⟩ := (AssemblyAlgebra.mem_blockSet_iff _).1
      ((assemblyIndex_eq_zero_iff ⟨_, hT⟩).1 h0); simp at hi
  omega

theorem assemblyIndex_quad_zero_one : assemblyIndex wordAssemblyAlgebra [0, 1, 0, 1] = 2 := by
  have hT01 : IsAssemblyTreeFor wordAssemblyAlgebra [0, 1] (.node [0, 1] (.leaf 0) (.leaf 1)) :=
    isAssemblyTreeFor_join (isAssemblyTreeFor_leaf _ 0) (isAssemblyTreeFor_leaf _ 1) (by simp)
  have hT := isAssemblyTreeFor_join hT01 hT01 (by simp : ([0, 1, 0, 1] : List (Fin 2)) ∈ _)
  have hle : assemblyIndex wordAssemblyAlgebra [0, 1, 0, 1] ≤ 2 := by
    simpa using assemblyIndex_le_depth hT
  have hclog := isCompositionMorphism_wordComp.clog_totalSize_le_assemblyIndex ⟨_, hT⟩
  rw [totalSize_wordComp] at hclog
  have h2 : Nat.clog 2 ([0, 1, 0, 1] : List (Fin 2)).length = 2 := by decide
  rw [h2] at hclog; omega

theorem depthFiber_word_one_one :
    depthFiber wordAssemblyAlgebra wordComp 1 ![1, 1] = {[0, 1], [1, 0]} := by
  ext w; simp only [mem_depthFiber_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hcomp, hcons, hdepth⟩
    have hle : w.length ≤ 2 := by
      have hsz := isCompositionMorphism_wordComp.totalSize_le_two_pow_assemblyIndex hcons
      rw [hdepth, totalSize_wordComp] at hsz; omega
    have hc0 : w.count (0 : Fin 2) = 1 := by simpa [wordComp] using congrFun hcomp 0
    have hc1 : w.count (1 : Fin 2) = 1 := by simpa [wordComp] using congrFun hcomp 1
    match w with
    | [] => simp at hc0
    | [a] => fin_cases a <;> simp at hc0 hc1
    | [a, b] => fin_cases a <;> fin_cases b <;> simp at hc0 hc1 ⊢
    | _ :: _ :: _ :: _ => simp at hle
  · rintro (rfl | rfl) <;> refine ⟨by ext i; fin_cases i <;> simp [wordComp], ?_, ?_⟩
    · exact constructible_join (constructible_block _ 0) (constructible_block _ 1) (by simp)
    · exact assemblyIndex_two_word 0 1
    · exact constructible_join (constructible_block _ 1) (constructible_block _ 0) (by simp)
    · exact assemblyIndex_two_word 1 0

theorem growthFunction_word_one : growthFunction wordAssemblyAlgebra 1 = 6 := by
  let S₁ : Finset (List (Fin 2)) := {[0], [1], [0, 0], [0, 1], [1, 0], [1, 1]}
  have hset : reachableSet wordAssemblyAlgebra 1 = (S₁ : Set (List (Fin 2))) := by
    rw [← reachableLayer_eq_reachableSet]; ext w
    simp only [reachableLayer, Set.mem_union, Set.mem_range, Set.mem_iUnion, exists_prop,
      Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, wordAssemblyAlgebra_blocks,
      wordAssemblyAlgebra_join, S₁]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨x, ⟨i, rfl⟩, y, ⟨j, rfl⟩, rfl⟩)
      · fin_cases i <;> simp
      · fin_cases i <;> fin_cases j <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact Or.inl ⟨0, rfl⟩ | exact Or.inl ⟨1, rfl⟩ |
          exact Or.inr ⟨[0], ⟨0, rfl⟩, [0], ⟨0, rfl⟩, rfl⟩ |
          exact Or.inr ⟨[0], ⟨0, rfl⟩, [1], ⟨1, rfl⟩, rfl⟩ |
          exact Or.inr ⟨[1], ⟨1, rfl⟩, [0], ⟨0, rfl⟩, rfl⟩ |
          exact Or.inr ⟨[1], ⟨1, rfl⟩, [1], ⟨1, rfl⟩, rfl⟩
  rw [growthFunction_def, hset, Set.ncard_coe_finset]; decide

/-- Four-object ensemble `{[0, 0], [1, 1], [0, 1], [1, 0]}` over `List (Fin 2)`. -/
def wordEnsemble : Fin 4 → List (Fin 2) := ![[0, 0], [1, 1], [0, 1], [1, 0]]

theorem binomial_mem_wordToricIdeal :
    (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3 :
        MvPolynomial (Fin 4) ℚ) ∈ assemblyToricIdeal ℚ (wordComp ∘ wordEnsemble) := by
  rw [show (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3 :
      MvPolynomial (Fin 4) ℚ) =
      (∏ j : Fin 4, (MvPolynomial.X j : MvPolynomial (Fin 4) ℚ) ^ (![1, 1, 0, 0] j)) -
        (∏ j : Fin 4, (MvPolynomial.X j : MvPolynomial (Fin 4) ℚ) ^ (![0, 0, 1, 1] j)) from by
      simp [Fin.prod_univ_four], prod_X_pow_sub_mem_assemblyToricIdeal_iff]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, wordComp, wordEnsemble]

theorem diff_fiber_binomial_notMem_wordToricIdeal :
    (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 4) ℚ) ∉
      assemblyToricIdeal ℚ (wordComp ∘ wordEnsemble) := by
  rw [show (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 4) ℚ) =
      (∏ j : Fin 4, (MvPolynomial.X j : MvPolynomial (Fin 4) ℚ) ^ (![1, 0, 0, 0] j)) -
        (∏ j : Fin 4, (MvPolynomial.X j : MvPolynomial (Fin 4) ℚ) ^ (![0, 1, 0, 0] j)) from by
      simp [Fin.prod_univ_four], prod_X_pow_sub_mem_assemblyToricIdeal_iff]
  intro h; have h0 := congrFun h 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, wordComp, wordEnsemble] at h0

theorem torusPoint_mem_wordToricVariety :
    (![4, 9, 6, 6] : Fin 4 → ℚ) ∈ assemblyToricVariety ℚ (wordComp ∘ wordEnsemble) := by
  rw [show (![4, 9, 6, 6] : Fin 4 → ℚ) =
      fun j ↦ ∏ i : Fin 2, (![2, 3] : Fin 2 → ℚ) i ^ (wordComp ∘ wordEnsemble) j i from by
      ext j; fin_cases j <;> norm_num [Fin.prod_univ_two, wordComp, wordEnsemble]]
  exact torusParam_mem_assemblyToricVariety (wordComp ∘ wordEnsemble) ![2, 3]

end Benchmark

end Papers.arxiv_2606_21363
