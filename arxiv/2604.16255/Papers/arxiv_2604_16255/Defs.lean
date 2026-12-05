/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radford Green, Cornell Holmes, Mee Seong
   Im, "Multisymmetric functions on eventually constant cyclic graphs", arXiv:2604.16255v2,
   https://arxiv.org/abs/2604.16255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.SubsetRooted
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.GroupTheory.Perm.Partition

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Core Definitions for Multisymmetric Functions on Cyclic Digraphs

Defines the cyclic $k$-tuple space `CyclicTuple X`, induced total endomorphism `toEndo`, partial
and full first-component compositions `partialComp` and `compFirst`, the complete cyclic
digraph `cyclicDigraph X`, component slices and $N$-choice sets `compSlice`, `IsNChoiceSet`,
and `nChoiceSets`, edge-weight and polynomial enumerators (`digraphWeight`, `tupleWeight`,
`subsetEsymm`, `compSubsetEsymm`, `compEsymm`), cyclic/functional/forest graph families
(`tupleEdges`, `cyclicVertices`, `cyclicPart`, `removeOutEdges`, `IsSubgraphFunctionalOn`,
`cyclicSubgraphsOn`, `functionalWithCyclicOn`, `rootedForestsOn`), and the eventually constant,
eventually $N$-cyclic, and eventually $\lambda$-cyclic classes (`eventuallyConstantSet`,
`eventuallyNCyclicSet`, `eventuallyLamCyclicSet`) together with their generating functions
(`ecPoly`, `ecNPoly`, `ecLamPoly`).

## Main declarations

- `Papers.arxiv_2604_16255.CyclicTuple`, `Papers.arxiv_2604_16255.CyclicEdge`
- `Papers.arxiv_2604_16255.toEndo`, `Papers.arxiv_2604_16255.partialComp`,
  `Papers.arxiv_2604_16255.compFirst`
- `Papers.arxiv_2604_16255.cyclicDigraph`, `Papers.arxiv_2604_16255.compSlice`,
  `Papers.arxiv_2604_16255.IsNChoiceSet`, `Papers.arxiv_2604_16255.nChoiceSets`
- `Papers.arxiv_2604_16255.digraphWeight`, `Papers.arxiv_2604_16255.tupleWeight`,
  `Papers.arxiv_2604_16255.subsetEsymm`, `Papers.arxiv_2604_16255.compSubsetEsymm`,
  `Papers.arxiv_2604_16255.compEsymm`
- `Papers.arxiv_2604_16255.tupleEdges`, `Papers.arxiv_2604_16255.cyclicVertices`,
  `Papers.arxiv_2604_16255.cyclicPart`, `Papers.arxiv_2604_16255.removeOutEdges`,
  `Papers.arxiv_2604_16255.IsSubgraphFunctionalOn`,
  `Papers.arxiv_2604_16255.cyclicSubgraphsOn`,
  `Papers.arxiv_2604_16255.functionalWithCyclicOn`,
  `Papers.arxiv_2604_16255.rootedForestsOn`
- `Papers.arxiv_2604_16255.IsEventuallyConstant`,
  `Papers.arxiv_2604_16255.eventuallyConstantSet`,
  `Papers.arxiv_2604_16255.IsEventuallyNCyclic`,
  `Papers.arxiv_2604_16255.eventuallyNCyclicSet`,
  `Papers.arxiv_2604_16255.IsEventuallyLamCyclic`,
  `Papers.arxiv_2604_16255.eventuallyLamCyclicSet`,
  `Papers.arxiv_2604_16255.ecPoly`, `Papers.arxiv_2604_16255.ecNPoly`,
  `Papers.arxiv_2604_16255.ecLamPoly`

## Source correspondence

`main.tex` (`arXiv:2604.16255v2`):
- §1 (`L333-346`, `L406`, `L461-463`): `CyclicTuple`, `tupleWeight`, `subsetEsymm`, `compEsymm`,
  `IsEventuallyConstant`, `IsEventuallyNCyclic`, `IsEventuallyLamCyclic`, `ecPoly`, `ecNPoly`,
  `ecLamPoly`.
- §2.1–§2.2 (`L496-567`): `cyclicDigraph`, `toEndo`, `compFirst`, `digraphWeight`, `compSlice`,
  `IsNChoiceSet`, `cyclicVertices`, `cyclicPart`, `removeOutEdges`, `IsSubgraphFunctionalOn`,
  `cyclicSubgraphsOn`, `functionalWithCyclicOn`, `rootedForestsOn`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2604_16255

section TupleAndEndo

/-- A cyclic $k$-tuple of maps `(f_0, ..., f_{k-1})` with `f_i : X i → X (i + 1)` (indices
modulo `k`). -/
abbrev CyclicTuple {k : ℕ} [NeZero k] (X : Fin k → Type*) : Type _ :=
  ∀ i : Fin k, X i → X (i + 1)

/-- Directed edges of the complete cyclic digraph `cyclicDigraph X`: triples `(i, u, v)` with
`u : X i` and `v : X (i + 1)`. -/
abbrev CyclicEdge {k : ℕ} [NeZero k] (X : Fin k → Type*) : Type _ :=
  Σ i : Fin k, X i × X (i + 1)

/-- Total endomorphism on `Σ i : Fin k, X i` induced by a cyclic $k$-tuple `f`. -/
def toEndo {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X) (p : Σ i : Fin k, X i) :
    Σ i : Fin k, X i :=
  ⟨p.1 + 1, f p.1 p.2⟩

/-- Definitional expansion of `toEndo`. -/
theorem toEndo_def {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X) :
    toEndo f = fun p ↦ ⟨p.1 + 1, f p.1 p.2⟩ := by
  rfl

@[simp]
theorem toEndo_apply {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X) (i : Fin k)
    (x : X i) :
    toEndo f ⟨i, x⟩ = ⟨i + 1, f i x⟩ := by
  rfl

/-- Iterating `toEndo f` `m` times advances the component index by `m` modulo `k`. -/
@[simp]
theorem toEndo_iterate_fst {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X) (m : ℕ)
    (p : Σ i : Fin k, X i) :
    ((toEndo f)^[m] p).1 = p.1 + Fin.ofNat k m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change ((toEndo f)^[m] p).1 + 1 = p.1 + Fin.ofNat k (m + 1)
    rw [ih, add_assoc]
    congr 1
    ext
    simp [Fin.add_def, Nat.add_mod]

/-- Partial composition along `m` cyclic steps starting from component `i`. -/
def partialComp {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X) (m : ℕ) (i : Fin k)
    (x : X i) : X (i + Fin.ofNat k m) :=
  cast (congrArg X (toEndo_iterate_fst f m ⟨i, x⟩)) ((toEndo f)^[m] ⟨i, x⟩).2

/-- Definitional expansion of `partialComp`. -/
theorem partialComp_def {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X) (m : ℕ)
    (i : Fin k) (x : X i) :
    partialComp f m i x =
      cast (congrArg X (toEndo_iterate_fst f m ⟨i, x⟩)) ((toEndo f)^[m] ⟨i, x⟩).2 := by
  rfl

theorem sigma_partialComp {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X) (m : ℕ)
    (i : Fin k) (x : X i) :
    (⟨i + Fin.ofNat k m, partialComp f m i x⟩ : Σ j, X j) = (toEndo f)^[m] ⟨i, x⟩ := by
  rw [partialComp_def]
  exact Sigma.ext (toEndo_iterate_fst f m ⟨i, x⟩).symm (by simp)

/-- Iterating `toEndo f` `k` times from component `0` returns to component `0`. -/
theorem toEndo_iterate_k_fst {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X)
    (x : X 0) : ((toEndo f)^[k] ⟨0, x⟩).1 = 0 := by
  rw [toEndo_iterate_fst, zero_add]
  exact Fin.ext (by simp)

/-- Full cyclic composition `f_{k-1} ∘ ... ∘ f_0 : X 0 → X 0` on the first component. -/
def compFirst {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X) (x : X 0) : X 0 :=
  cast (congrArg X (toEndo_iterate_k_fst f x)) ((toEndo f)^[k] ⟨0, x⟩).2

/-- Definitional expansion of `compFirst`. -/
theorem compFirst_def {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X) (x : X 0) :
    compFirst f x =
      cast (congrArg X (toEndo_iterate_k_fst f x)) ((toEndo f)^[k] ⟨0, x⟩).2 := by
  rfl

@[simp]
theorem sigma_compFirst {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X) (x : X 0) :
    (⟨0, compFirst f x⟩ : Σ j, X j) = (toEndo f)^[k] ⟨0, x⟩ := by
  rw [compFirst_def]
  exact Sigma.ext (toEndo_iterate_k_fst f x).symm (by simp)

/-- Iterating `compFirst f` `m` times corresponds in `Σ i, X i` to iterating `toEndo f`
`k * m` times. -/
theorem sigma_iterate_compFirst {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X)
    (m : ℕ) (x : X 0) :
    (⟨0, (compFirst f)^[m] x⟩ : Σ j, X j) = (toEndo f)^[k * m] ⟨0, x⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', sigma_compFirst, ih,
      ← Function.iterate_add_apply (toEndo f) k (k * m), Nat.mul_succ, add_comm k (k * m)]

/-- Advancing `partialComp f m` one further step via `f` agrees with `partialComp f (m + 1)`
inside `Σ i, X i`. -/
theorem sigma_partialComp_succ {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X)
    (m : ℕ) (i : Fin k) (x : X i) :
    toEndo f ⟨i + Fin.ofNat k m, partialComp f m i x⟩ =
      ⟨i + Fin.ofNat k (m + 1), partialComp f (m + 1) i x⟩ := by
  rw [sigma_partialComp, sigma_partialComp,
    (Function.iterate_succ_apply' (toEndo f) m ⟨i, x⟩).symm]

/-- Relation between `compFirst` and `partialComp f (k - 1)`: `toEndo f` applied to
`⟨0 + Fin.ofNat k (k - 1), partialComp f (k - 1) 0 x⟩` equals `⟨0, compFirst f x⟩`. -/
theorem toEndo_partialComp_sub_one {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X)
    (x : X 0) :
    toEndo f ⟨0 + Fin.ofNat k (k - 1), partialComp f (k - 1) 0 x⟩ = ⟨0, compFirst f x⟩ := by
  rw [sigma_partialComp, ← Function.iterate_succ_apply' (toEndo f) (k - 1) ⟨0, x⟩,
    Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne k)),
    sigma_compFirst]

end TupleAndEndo

section DigraphAndChoiceSets

/-- Complete cyclic directed graph `Γ` on `Σ i : Fin k, X i`, having a directed edge from every
vertex in `X i` to every vertex in `X (i + 1)`. -/
def cyclicDigraph {k : ℕ} [NeZero k] (X : Fin k → Type*) :
    DirectedMultigraph (Σ i : Fin k, X i) (CyclicEdge X) where
  src e := ⟨e.1, e.2.1⟩
  tgt e := ⟨e.1 + 1, e.2.2⟩

/-- Definitional expansion of `cyclicDigraph`. -/
theorem cyclicDigraph_def {k : ℕ} [NeZero k] (X : Fin k → Type*) :
    cyclicDigraph X = ⟨fun e ↦ ⟨e.1, e.2.1⟩, fun e ↦ ⟨e.1 + 1, e.2.2⟩⟩ := by
  rfl

@[simp]
theorem cyclicDigraph_src {k : ℕ} [NeZero k] (X : Fin k → Type*) (e : CyclicEdge X) :
    (cyclicDigraph X).src e = ⟨e.1, e.2.1⟩ := by
  rfl

@[simp]
theorem cyclicDigraph_tgt {k : ℕ} [NeZero k] (X : Fin k → Type*) (e : CyclicEdge X) :
    (cyclicDigraph X).tgt e = ⟨e.1 + 1, e.2.2⟩ := by
  rfl

/-- Endpoints `(src e, tgt e)` uniquely determine an edge `e` of `cyclicDigraph X`. -/
theorem cyclicDigraph_endpoints_injective {k : ℕ} [NeZero k] (X : Fin k → Type*) :
    Function.Injective (fun e : CyclicEdge X ↦
      ((cyclicDigraph X).src e, (cyclicDigraph X).tgt e)) := by
  rintro ⟨i, u, v⟩ ⟨j, u', v'⟩ h
  have hs := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  simp only [cyclicDigraph_src, cyclicDigraph_tgt] at hs ht
  obtain rfl : i = j := congrArg Sigma.fst hs
  have hu : u = u' := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  have hv : v = v' := eq_of_heq (Sigma.mk.inj_iff.mp ht).2
  subst hu hv
  rfl

/-- Component slice `U ∩ X_i` of a vertex subset `U : Finset (Σ i, X i)`. -/
def compSlice {k : ℕ} {X : Fin k → Type*} (U : Finset (Σ i : Fin k, X i)) (i : Fin k) :
    Finset (X i) :=
  U.filterMap
    (fun p ↦ if h : p.1 = i then some (cast (congrArg X h) p.2) else none)
    (fun a b c ha hb ↦ by
      rcases a with ⟨ia, xa⟩
      rcases b with ⟨ib, xb⟩
      dsimp only at ha hb
      split_ifs at ha hb with ha' hb'
      · subst ha' hb'
        simp only [Option.mem_def, Option.some.injEq, cast_eq] at ha hb
        subst ha hb
        rfl
      all_goals contradiction)

/-- Definitional expansion of `compSlice`. -/
theorem compSlice_def {k : ℕ} {X : Fin k → Type*} (U : Finset (Σ i : Fin k, X i)) (i : Fin k) :
    compSlice U i = U.filterMap
      (fun p ↦ if h : p.1 = i then some (cast (congrArg X h) p.2) else none)
      (fun a b c ha hb ↦ by
        rcases a with ⟨ia, xa⟩
        rcases b with ⟨ib, xb⟩
        dsimp only at ha hb
        split_ifs at ha hb with ha' hb'
        · subst ha' hb'
          simp only [Option.mem_def, Option.some.injEq, cast_eq] at ha hb
          subst ha hb
          rfl
        all_goals contradiction) := by
  rfl

@[simp]
theorem mem_compSlice {k : ℕ} {X : Fin k → Type*} (U : Finset (Σ i : Fin k, X i)) (i : Fin k)
    (x : X i) :
    x ∈ compSlice U i ↔ ⟨i, x⟩ ∈ U := by
  rw [compSlice_def, Finset.mem_filterMap]
  constructor
  · rintro ⟨⟨j, y⟩, hp, h⟩
    dsimp only at h
    split_ifs at h with hj
    · subst hj
      cases h
      exact hp
  · intro hx
    exact ⟨⟨i, x⟩, hx, by simp⟩

/-- A vertex subset `U : Finset (Σ i, X i)` is an $N$-choice set if `|U ∩ X_i| = N` for
every component `i : Fin k`. -/
def IsNChoiceSet {k : ℕ} {X : Fin k → Type*} (N : ℕ) (U : Finset (Σ i : Fin k, X i)) : Prop :=
  ∀ i : Fin k, (compSlice U i).card = N

/-- Definitional expansion of `IsNChoiceSet`. -/
theorem isNChoiceSet_def {k : ℕ} {X : Fin k → Type*} (N : ℕ) (U : Finset (Σ i : Fin k, X i)) :
    IsNChoiceSet N U ↔ ∀ i : Fin k, (compSlice U i).card = N := by
  rfl

/-- Finset of all $N$-choice subsets of `Σ i : Fin k, X i`. -/
noncomputable def nChoiceSets {k : ℕ} (X : Fin k → Type*) [∀ i, Fintype (X i)] (N : ℕ) :
    Finset (Finset (Σ i : Fin k, X i)) :=
  @Finset.filter _ (IsNChoiceSet N) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `nChoiceSets`. -/
theorem nChoiceSets_def {k : ℕ} (X : Fin k → Type*) [∀ i, Fintype (X i)] (N : ℕ) :
    nChoiceSets X N = @Finset.filter _ (IsNChoiceSet N) (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_nChoiceSets {k : ℕ} {X : Fin k → Type*} [∀ i, Fintype (X i)] (N : ℕ)
    (U : Finset (Σ i : Fin k, X i)) :
    U ∈ nChoiceSets X N ↔ IsNChoiceSet N U := by
  rw [nChoiceSets_def, @Finset.mem_filter _ _ (Classical.decPred _),
    eq_true (Finset.mem_univ _), true_and]

private def piToSigmaFinset {k : ℕ} (X : Fin k → Type*) [∀ i, DecidableEq (X i)]
    (S : ∀ i : Fin k, Finset (X i)) : Finset (Σ i : Fin k, X i) :=
  Finset.univ.biUnion fun i ↦ (S i).map (Function.Embedding.sigmaMk i)

private theorem mem_piToSigmaFinset {k : ℕ} (X : Fin k → Type*) [∀ i, DecidableEq (X i)]
    (S : ∀ i : Fin k, Finset (X i)) (i : Fin k) (x : X i) :
    (⟨i, x⟩ : Σ j, X j) ∈ piToSigmaFinset X S ↔ x ∈ S i := by
  rw [piToSigmaFinset, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, -, hj⟩
    rw [Finset.mem_map] at hj
    rcases hj with ⟨y, hy, h⟩
    obtain rfl : j = i := congrArg Sigma.fst h
    have hy' : y = x := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    subst hy'
    exact hy
  · intro hx
    exact ⟨i, Finset.mem_univ i, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩

/-- Canonical equivalence identifying vertex subsets `U : Finset (Σ i, X i)` with componentwise
families of subsets `∀ i : Fin k, Finset (X i)`. -/
def finsetSigmaEquivPi {k : ℕ} (X : Fin k → Type*) [∀ i, DecidableEq (X i)] :
    Finset (Σ i : Fin k, X i) ≃ ∀ i : Fin k, Finset (X i) where
  toFun := compSlice
  invFun := piToSigmaFinset X
  left_inv U := by
    ext ⟨i, x⟩
    rw [mem_piToSigmaFinset, mem_compSlice]
  right_inv S := by
    ext i x
    rw [mem_compSlice, mem_piToSigmaFinset]

@[simp]
theorem finsetSigmaEquivPi_apply {k : ℕ} (X : Fin k → Type*) [∀ i, DecidableEq (X i)]
    (U : Finset (Σ i : Fin k, X i)) (i : Fin k) :
    finsetSigmaEquivPi X U i = compSlice U i := by
  rfl

@[simp]
theorem mem_finsetSigmaEquivPi_symm {k : ℕ} (X : Fin k → Type*) [∀ i, DecidableEq (X i)]
    (S : ∀ i : Fin k, Finset (X i)) (i : Fin k) (x : X i) :
    (⟨i, x⟩ : Σ j, X j) ∈ (finsetSigmaEquivPi X).symm S ↔ x ∈ S i :=
  mem_piToSigmaFinset X S i x

/-- Weight of a subgraph `E' : Finset (CyclicEdge X)` under target vertex weights
`w : (Σ i, X i) → R`. -/
def digraphWeight {k : ℕ} [NeZero k] (X : Fin k → Type*) {R : Type*} [CommSemiring R]
    (w : (Σ i : Fin k, X i) → R) (E' : Finset (CyclicEdge X)) : R :=
  ∏ e ∈ E', w ((cyclicDigraph X).tgt e)

/-- Definitional expansion of `digraphWeight`. -/
theorem digraphWeight_def {k : ℕ} [NeZero k] (X : Fin k → Type*) {R : Type*} [CommSemiring R]
    (w : (Σ i : Fin k, X i) → R) (E' : Finset (CyclicEdge X)) :
    digraphWeight X w E' = ∏ e ∈ E', w ((cyclicDigraph X).tgt e) := by
  rfl

/-- `digraphWeight` is multiplicative over disjoint edge-set unions. -/
theorem digraphWeight_union {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, DecidableEq (X i)]
    {R : Type*} [CommSemiring R] (w : (Σ i : Fin k, X i) → R)
    {E₁ E₂ : Finset (CyclicEdge X)} (h : Disjoint E₁ E₂) :
    digraphWeight X w (E₁ ∪ E₂) = digraphWeight X w E₁ * digraphWeight X w E₂ := by
  rw [digraphWeight_def, Finset.prod_union h, digraphWeight_def, digraphWeight_def]

/-- `digraphWeight` commutes with monoid-with-zero / ring homomorphisms. -/
theorem digraphWeight_map {k : ℕ} [NeZero k] (X : Fin k → Type*) {R S : Type*} [CommSemiring R]
    [CommSemiring S] (φ : R →+* S) (w : (Σ i : Fin k, X i) → R)
    (E' : Finset (CyclicEdge X)) :
    φ (digraphWeight X w E') = digraphWeight X (φ ∘ w) E' := by
  simp only [digraphWeight_def, map_prod, Function.comp_apply]

/-- Target-vertex weight product `∏ i, ∏ v ∈ X i, w ⟨i + 1, f i v⟩` of a cyclic $k$-tuple. -/
def tupleWeight {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)] {R : Type*}
    [CommSemiring R] (w : (Σ i : Fin k, X i) → R) (f : CyclicTuple X) : R :=
  ∏ i : Fin k, ∏ v : X i, w ⟨i + 1, f i v⟩

/-- Definitional expansion of `tupleWeight`. -/
theorem tupleWeight_def {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)] {R : Type*}
    [CommSemiring R] (w : (Σ i : Fin k, X i) → R) (f : CyclicTuple X) :
    tupleWeight X w f = ∏ i : Fin k, ∏ v : X i, w ⟨i + 1, f i v⟩ := by
  rfl

/-- `tupleWeight` commutes with ring homomorphisms. -/
theorem tupleWeight_map {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (w : (Σ i : Fin k, X i) → R)
    (f : CyclicTuple X) :
    φ (tupleWeight X w f) = tupleWeight X (φ ∘ w) f := by
  simp only [tupleWeight_def, map_prod, Function.comp_apply]

/-- Edge set `tupleEdges f` of the spanning functional subgraph of `cyclicDigraph X` induced by
`f : CyclicTuple X`. -/
def tupleEdges {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (f : CyclicTuple X) : Finset (CyclicEdge X) :=
  (Finset.univ : Finset (Σ i, X i)).image fun p ↦ ⟨p.1, p.2, f p.1 p.2⟩

/-- Definitional expansion of `tupleEdges`. -/
theorem tupleEdges_def {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (f : CyclicTuple X) :
    tupleEdges f = (Finset.univ : Finset (Σ i, X i)).image fun p ↦ ⟨p.1, p.2, f p.1 p.2⟩ := by
  rfl

@[simp]
theorem mem_tupleEdges {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (f : CyclicTuple X) (e : CyclicEdge X) :
    e ∈ tupleEdges f ↔ e.2.2 = f e.1 e.2.1 := by
  rw [tupleEdges_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, x⟩, -, h⟩
    rcases e with ⟨j, u, v⟩
    obtain rfl : i = j := congrArg Sigma.fst h
    have hpair : (x, f i x) = (u, v) := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    cases hpair
    rfl
  · intro h
    refine ⟨⟨e.1, e.2.1⟩, Finset.mem_univ _, ?_⟩
    rcases e with ⟨i, u, v⟩
    dsimp only at h
    subst h
    rfl

/-- `digraphWeight` on `tupleEdges f` coincides with `tupleWeight`. -/
@[simp]
theorem digraphWeight_tupleEdges {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {R : Type*} [CommSemiring R] (w : (Σ i : Fin k, X i) → R)
    (f : CyclicTuple X) :
    digraphWeight X w (tupleEdges f) = tupleWeight X w f := by
  rw [digraphWeight_def, tupleEdges_def, Finset.prod_image (fun a _ b _ h ↦ by
    rcases a with ⟨ia, xa⟩
    rcases b with ⟨ib, xb⟩
    obtain rfl : ia = ib := congrArg Sigma.fst h
    have hpair : (xa, f ia xa) = (xb, f ia xb) := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact congrArg (Sigma.mk ia) (Prod.ext_iff.mp hpair).1)]
  simp only [cyclicDigraph_tgt]
  rw [tupleWeight_def, Fintype.prod_sigma]

end DigraphAndChoiceSets

section EsymmPolys

/-- The `j`-th elementary symmetric polynomial in the vertex variables indexed by a subset
`S : Finset (Σ i, X i)` inside `MvPolynomial (Σ i, X i) R`. -/
noncomputable def subsetEsymm {k : ℕ} {X : Fin k → Type*} (S : Finset (Σ i : Fin k, X i))
    (R : Type*) [CommSemiring R] (j : ℕ) : MvPolynomial (Σ i : Fin k, X i) R :=
  ∑ T ∈ S.powersetCard j, ∏ v ∈ T, MvPolynomial.X v

/-- Definitional expansion of `subsetEsymm`. -/
theorem subsetEsymm_def {k : ℕ} {X : Fin k → Type*} (S : Finset (Σ i : Fin k, X i))
    (R : Type*) [CommSemiring R] (j : ℕ) :
    subsetEsymm S R j = ∑ T ∈ S.powersetCard j, ∏ v ∈ T, MvPolynomial.X v := by
  rfl

@[simp]
theorem subsetEsymm_zero {k : ℕ} {X : Fin k → Type*} (S : Finset (Σ i : Fin k, X i))
    (R : Type*) [CommSemiring R] :
    subsetEsymm S R 0 = 1 := by
  simp [subsetEsymm_def]

theorem subsetEsymm_one {k : ℕ} {X : Fin k → Type*} (S : Finset (Σ i : Fin k, X i))
    (R : Type*) [CommSemiring R] :
    subsetEsymm S R 1 = ∑ v ∈ S, MvPolynomial.X v := by
  rw [subsetEsymm_def, Finset.powersetCard_one, Finset.sum_map]
  simp

theorem subsetEsymm_eq_zero_of_lt {k : ℕ} {X : Fin k → Type*} (S : Finset (Σ i : Fin k, X i))
    (R : Type*) [CommSemiring R] {j : ℕ} (hj : S.card < j) :
    subsetEsymm S R j = 0 := by
  rw [subsetEsymm_def, Finset.powersetCard_eq_empty.mpr hj, Finset.sum_empty]

theorem eval_subsetEsymm_one {k : ℕ} {X : Fin k → Type*} (S : Finset (Σ i : Fin k, X i))
    (R : Type*) [CommSemiring R] (j : ℕ) :
    MvPolynomial.eval (fun _ ↦ (1 : R)) (subsetEsymm S R j) = (S.card.choose j : R) := by
  rw [subsetEsymm_def, map_sum]
  simp [Finset.card_powersetCard]

/-- The `j`-th elementary symmetric polynomial in the variables of a subset `S : Finset (X i)`
within component `i`, inside `MvPolynomial (Σ i, X i) R`. -/
noncomputable def compSubsetEsymm {k : ℕ} {X : Fin k → Type*} {i : Fin k} (S : Finset (X i))
    (R : Type*) [CommSemiring R] (j : ℕ) : MvPolynomial (Σ l : Fin k, X l) R :=
  subsetEsymm (S.map (Function.Embedding.sigmaMk i)) R j

/-- Definitional expansion of `compSubsetEsymm`. -/
theorem compSubsetEsymm_def {k : ℕ} {X : Fin k → Type*} {i : Fin k} (S : Finset (X i))
    (R : Type*) [CommSemiring R] (j : ℕ) :
    compSubsetEsymm S R j = subsetEsymm (S.map (Function.Embedding.sigmaMk i)) R j := by
  rfl

/-- Componentwise powerset-card expansion of `compSubsetEsymm`. -/
theorem compSubsetEsymm_eq_sum {k : ℕ} {X : Fin k → Type*} {i : Fin k} (S : Finset (X i))
    (R : Type*) [CommSemiring R] (j : ℕ) :
    compSubsetEsymm S R j = ∑ T ∈ S.powersetCard j, ∏ v ∈ T, MvPolynomial.X ⟨i, v⟩ := by
  rw [compSubsetEsymm_def, subsetEsymm_def, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [Finset.mapEmbedding_apply, RelEmbedding.coe_toEmbedding, Finset.prod_map]
  rfl

@[simp]
theorem compSubsetEsymm_zero {k : ℕ} {X : Fin k → Type*} {i : Fin k} (S : Finset (X i))
    (R : Type*) [CommSemiring R] :
    compSubsetEsymm S R 0 = 1 := by
  rw [compSubsetEsymm_def, subsetEsymm_zero]

theorem compSubsetEsymm_one {k : ℕ} {X : Fin k → Type*} {i : Fin k} (S : Finset (X i))
    (R : Type*) [CommSemiring R] :
    compSubsetEsymm S R 1 = ∑ v ∈ S, MvPolynomial.X ⟨i, v⟩ := by
  rw [compSubsetEsymm_eq_sum, Finset.powersetCard_one, Finset.sum_map]
  simp

theorem compSubsetEsymm_eq_zero_of_lt {k : ℕ} {X : Fin k → Type*} {i : Fin k} (S : Finset (X i))
    (R : Type*) [CommSemiring R] {j : ℕ} (hj : S.card < j) :
    compSubsetEsymm S R j = 0 := by
  rw [compSubsetEsymm_def, subsetEsymm_eq_zero_of_lt _ _ (by simpa using hj)]

theorem eval_compSubsetEsymm_one {k : ℕ} {X : Fin k → Type*} {i : Fin k} (S : Finset (X i))
    (R : Type*) [CommSemiring R] (j : ℕ) :
    MvPolynomial.eval (fun _ ↦ (1 : R)) (compSubsetEsymm S R j) = (S.card.choose j : R) := by
  rw [compSubsetEsymm_def, eval_subsetEsymm_one, Finset.card_map]

/-- The `j`-th elementary symmetric polynomial `e_j(X_i)` of component `i` inside
`MvPolynomial (Σ l, X l) R`. -/
noncomputable def compEsymm {k : ℕ} (X : Fin k → Type*) (i : Fin k) [Fintype (X i)]
    (R : Type*) [CommSemiring R] (j : ℕ) : MvPolynomial (Σ l : Fin k, X l) R :=
  compSubsetEsymm (Finset.univ : Finset (X i)) R j

/-- Definitional expansion of `compEsymm`. -/
theorem compEsymm_def {k : ℕ} (X : Fin k → Type*) (i : Fin k) [Fintype (X i)]
    (R : Type*) [CommSemiring R] (j : ℕ) :
    compEsymm X i R j = compSubsetEsymm (Finset.univ : Finset (X i)) R j := by
  rfl

/-- `compEsymm X i R j` coincides with the renamed Mathlib elementary symmetric polynomial
`MvPolynomial.rename (Sigma.mk i) (MvPolynomial.esymm (X i) R j)`. -/
theorem compEsymm_eq_rename {k : ℕ} (X : Fin k → Type*) (i : Fin k) [Fintype (X i)]
    (R : Type*) [CommSemiring R] (j : ℕ) :
    compEsymm X i R j = MvPolynomial.rename (Sigma.mk i) (MvPolynomial.esymm (X i) R j) := by
  rw [compEsymm_def, compSubsetEsymm_eq_sum, MvPolynomial.esymm, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp [map_prod, MvPolynomial.rename_X]

@[simp]
theorem compEsymm_zero {k : ℕ} (X : Fin k → Type*) (i : Fin k) [Fintype (X i)]
    (R : Type*) [CommSemiring R] :
    compEsymm X i R 0 = 1 := by
  rw [compEsymm_def, compSubsetEsymm_zero]

theorem compEsymm_one {k : ℕ} (X : Fin k → Type*) (i : Fin k) [Fintype (X i)]
    (R : Type*) [CommSemiring R] :
    compEsymm X i R 1 = ∑ v : X i, MvPolynomial.X ⟨i, v⟩ := by
  rw [compEsymm_def, compSubsetEsymm_one]

theorem compEsymm_eq_zero_of_lt {k : ℕ} (X : Fin k → Type*) (i : Fin k) [Fintype (X i)]
    (R : Type*) [CommSemiring R] {j : ℕ} (hj : Fintype.card (X i) < j) :
    compEsymm X i R j = 0 := by
  rw [compEsymm_def, compSubsetEsymm_eq_zero_of_lt _ _ (by simpa using hj)]

theorem eval_compEsymm_one {k : ℕ} (X : Fin k → Type*) (i : Fin k) [Fintype (X i)]
    (R : Type*) [CommSemiring R] (j : ℕ) :
    MvPolynomial.eval (fun _ ↦ (1 : R)) (compEsymm X i R j) =
      ((Fintype.card (X i)).choose j : R) := by
  rw [compEsymm_def, eval_compSubsetEsymm_one, Finset.card_univ]

theorem compEsymm_one_ne_zero {k : ℕ} (X : Fin k → Type*) (i : Fin k) [Fintype (X i)]
    [Nonempty (X i)] (R : Type*) [CommRing R] [Nontrivial R] :
    (compEsymm X i R 1) ≠ 0 := by
  classical
  obtain ⟨v⟩ := ‹Nonempty (X i)›
  intro h
  have hc := congrArg (fun p : MvPolynomial (Σ l, X l) R ↦ p.coeff (Finsupp.single ⟨i, v⟩ 1)) h
  rw [compEsymm_one, MvPolynomial.coeff_sum] at hc
  change (∑ x : X i, (MvPolynomial.X ⟨i, x⟩ : MvPolynomial (Σ l, X l) R).coeff
    (Finsupp.single ⟨i, v⟩ 1)) = 0 at hc
  have hterm : ∀ w : X i,
      (MvPolynomial.X ⟨i, w⟩ : MvPolynomial (Σ l, X l) R).coeff (Finsupp.single ⟨i, v⟩ 1) =
        if w = v then 1 else 0 := fun w ↦ by
    simp only [MvPolynomial.coeff_X, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0),
      Sigma.mk.inj_iff, true_and, heq_iff_eq]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc
  exact one_ne_zero hc

end EsymmPolys

section SubgraphFamilies

/-- Cyclic vertices of an edge subset `E'` of `cyclicDigraph X`: those vertices belonging to a
nonempty directed cycle in `E'`. -/
noncomputable def cyclicVertices {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (E' : Finset (CyclicEdge X)) : Finset (Σ i : Fin k, X i) :=
  @Finset.filter _ (fun u ↦
    Relation.TransGen
      (fun a b ↦ ∃ e ∈ E', (cyclicDigraph X).src e = a ∧ (cyclicDigraph X).tgt e = b) u u)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `cyclicVertices`. -/
theorem cyclicVertices_def {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (E' : Finset (CyclicEdge X)) :
    cyclicVertices X E' =
      @Finset.filter _ (fun u ↦
        Relation.TransGen
          (fun a b ↦ ∃ e ∈ E', (cyclicDigraph X).src e = a ∧ (cyclicDigraph X).tgt e = b) u u)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_cyclicVertices {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    (E' : Finset (CyclicEdge X)) (u : Σ i : Fin k, X i) :
    u ∈ cyclicVertices X E' ↔
      Relation.TransGen
        (fun a b ↦ ∃ e ∈ E', (cyclicDigraph X).src e = a ∧ (cyclicDigraph X).tgt e = b) u u := by
  rw [cyclicVertices_def, @Finset.mem_filter _ _ (Classical.decPred _),
    eq_true (Finset.mem_univ _), true_and]

/-- Cyclic part `C(E')` of an edge subset `E'`: edges leaving cyclic vertices of `E'`. -/
noncomputable def cyclicPart {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (E' : Finset (CyclicEdge X)) : Finset (CyclicEdge X) :=
  @Finset.filter _ (fun e ↦ (cyclicDigraph X).src e ∈ cyclicVertices X E')
    (Classical.decPred _) E'

/-- Definitional expansion of `cyclicPart`. -/
theorem cyclicPart_def {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (E' : Finset (CyclicEdge X)) :
    cyclicPart X E' =
      @Finset.filter _ (fun e ↦ (cyclicDigraph X).src e ∈ cyclicVertices X E')
        (Classical.decPred _) E' := by
  rfl

@[simp]
theorem mem_cyclicPart {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    (E' : Finset (CyclicEdge X)) (e : CyclicEdge X) :
    e ∈ cyclicPart X E' ↔ e ∈ E' ∧ (cyclicDigraph X).src e ∈ cyclicVertices X E' := by
  rw [cyclicPart_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Removing all outgoing edges from vertex subset `U` (`D_U`). -/
noncomputable def removeOutEdges {k : ℕ} [NeZero k] (X : Fin k → Type*)
    (U : Finset (Σ i : Fin k, X i)) (E' : Finset (CyclicEdge X)) : Finset (CyclicEdge X) :=
  @Finset.filter _ (fun e ↦ (cyclicDigraph X).src e ∉ U) (Classical.decPred _) E'

/-- Definitional expansion of `removeOutEdges`. -/
theorem removeOutEdges_def {k : ℕ} [NeZero k] (X : Fin k → Type*) (U : Finset (Σ i : Fin k, X i))
    (E' : Finset (CyclicEdge X)) :
    removeOutEdges X U E' =
      @Finset.filter _ (fun e ↦ (cyclicDigraph X).src e ∉ U) (Classical.decPred _) E' := by
  rfl

@[simp]
theorem mem_removeOutEdges {k : ℕ} [NeZero k] {X : Fin k → Type*} (U : Finset (Σ i : Fin k, X i))
    (E' : Finset (CyclicEdge X)) (e : CyclicEdge X) :
    e ∈ removeOutEdges X U E' ↔ e ∈ E' ∧ (cyclicDigraph X).src e ∉ U := by
  rw [removeOutEdges_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- `E'` is a functional subgraph on vertex subset `U` if every edge in `E'` has both endpoints
in `U` and every vertex in `U` has unique outgoing edge in `E'`. -/
def IsSubgraphFunctionalOn {k : ℕ} [NeZero k] (X : Fin k → Type*)
    (U : Finset (Σ i : Fin k, X i)) (E' : Finset (CyclicEdge X)) : Prop :=
  (∀ e ∈ E', (cyclicDigraph X).src e ∈ U ∧ (cyclicDigraph X).tgt e ∈ U) ∧
    ∀ u ∈ U, ∃! e ∈ E', (cyclicDigraph X).src e = u

/-- Definitional expansion of `IsSubgraphFunctionalOn`. -/
theorem isSubgraphFunctionalOn_def {k : ℕ} [NeZero k] (X : Fin k → Type*)
    (U : Finset (Σ i : Fin k, X i)) (E' : Finset (CyclicEdge X)) :
    IsSubgraphFunctionalOn X U E' ↔
      (∀ e ∈ E', (cyclicDigraph X).src e ∈ U ∧ (cyclicDigraph X).tgt e ∈ U) ∧
        ∀ u ∈ U, ∃! e ∈ E', (cyclicDigraph X).src e = u := by
  rfl

/-- Family `𝒞_U` of cyclic subgraphs of `cyclicDigraph X` on vertex subset `U`. -/
noncomputable def cyclicSubgraphsOn {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (U : Finset (Σ i : Fin k, X i)) :
    Finset (Finset (CyclicEdge X)) :=
  @Finset.filter _ (fun C ↦ IsSubgraphFunctionalOn X U C ∧ cyclicVertices X C = U)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `cyclicSubgraphsOn`. -/
theorem cyclicSubgraphsOn_def {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (U : Finset (Σ i : Fin k, X i)) :
    cyclicSubgraphsOn X U =
      @Finset.filter _ (fun C ↦ IsSubgraphFunctionalOn X U C ∧ cyclicVertices X C = U)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_cyclicSubgraphsOn {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    (U : Finset (Σ i : Fin k, X i)) (C : Finset (CyclicEdge X)) :
    C ∈ cyclicSubgraphsOn X U ↔ IsSubgraphFunctionalOn X U C ∧ cyclicVertices X C = U := by
  rw [cyclicSubgraphsOn_def, @Finset.mem_filter _ _ (Classical.decPred _),
    eq_true (Finset.mem_univ _), true_and]

/-- Family `𝒟_U` of spanning cyclic $k$-tuples whose cyclic vertex set is `U`. -/
noncomputable def functionalWithCyclicOn {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (U : Finset (Σ i : Fin k, X i)) :
    Finset (CyclicTuple X) :=
  @Finset.filter _ (fun f ↦ cyclicVertices X (tupleEdges f) = U) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `functionalWithCyclicOn`. -/
theorem functionalWithCyclicOn_def {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (U : Finset (Σ i : Fin k, X i)) :
    functionalWithCyclicOn X U =
      @Finset.filter _ (fun f ↦ cyclicVertices X (tupleEdges f) = U)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_functionalWithCyclicOn {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (U : Finset (Σ i : Fin k, X i)) (f : CyclicTuple X) :
    f ∈ functionalWithCyclicOn X U ↔ cyclicVertices X (tupleEdges f) = U := by
  rw [functionalWithCyclicOn_def, @Finset.mem_filter _ _ (Classical.decPred _),
    eq_true (Finset.mem_univ _), true_and]

/-- Family `ℱ_U` of spanning in-forests of `cyclicDigraph X` rooted at `U`. -/
noncomputable def rootedForestsOn {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (U : Finset (Σ i : Fin k, X i)) :
    Finset (Finset (CyclicEdge X)) :=
  @Finset.filter _ (fun F ↦ (cyclicDigraph X).IsInForest F ∧ (cyclicDigraph X).inForestRoots F = U)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `rootedForestsOn`. -/
theorem rootedForestsOn_def {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    (U : Finset (Σ i : Fin k, X i)) :
    rootedForestsOn X U =
      @Finset.filter _
        (fun F ↦ (cyclicDigraph X).IsInForest F ∧ (cyclicDigraph X).inForestRoots F = U)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_rootedForestsOn {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    (U : Finset (Σ i : Fin k, X i)) (F : Finset (CyclicEdge X)) :
    F ∈ rootedForestsOn X U ↔
      (cyclicDigraph X).IsInForest F ∧ (cyclicDigraph X).inForestRoots F = U := by
  rw [rootedForestsOn_def, @Finset.mem_filter _ _ (Classical.decPred _),
    eq_true (Finset.mem_univ _), true_and]

/-- The weight sum of `rootedForestsOn X U` equals `subsetInForestWeightSum` on
`cyclicDigraph X`. -/
theorem sum_digraphWeight_rootedForestsOn {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] {R : Type*} [CommRing R]
    (w : (Σ i : Fin k, X i) → R) (U : Finset (Σ i : Fin k, X i)) :
    ∑ F ∈ rootedForestsOn X U, digraphWeight X w F =
      (cyclicDigraph X).subsetInForestWeightSum (fun e ↦ w ((cyclicDigraph X).tgt e)) U := by
  simp_rw [digraphWeight_def]
  rw [rootedForestsOn_def, DirectedMultigraph.subsetInForestWeightSum_def]

end SubgraphFamilies

section EventuallyClasses

/-- A cyclic $k$-tuple `f` is *eventually constant* if some iterate of `compFirst f : X 0 → X 0`
is a constant map (implying `X 0` is nonempty). -/
def IsEventuallyConstant {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X) : Prop :=
  ∃ m : ℕ, ∃ c : X 0, ∀ x : X 0, (compFirst f)^[m] x = c

/-- Definitional expansion of `IsEventuallyConstant`. -/
theorem isEventuallyConstant_def {k : ℕ} [NeZero k] {X : Fin k → Type*} (f : CyclicTuple X) :
    IsEventuallyConstant f ↔ ∃ m : ℕ, ∃ c : X 0, ∀ x : X 0, (compFirst f)^[m] x = c := by
  rfl

/-- Finset `EC` of eventually constant cyclic $k$-tuples on `X`. -/
noncomputable def eventuallyConstantSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] : Finset (CyclicTuple X) :=
  @Finset.filter _ IsEventuallyConstant (Classical.decPred _) Finset.univ

/-- Definitional expansion of `eventuallyConstantSet`. -/
theorem eventuallyConstantSet_def {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :
    eventuallyConstantSet X =
      @Finset.filter _ IsEventuallyConstant (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_eventuallyConstantSet {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (f : CyclicTuple X) :
    f ∈ eventuallyConstantSet X ↔ IsEventuallyConstant f := by
  rw [eventuallyConstantSet_def, @Finset.mem_filter _ _ (Classical.decPred _),
    eq_true (Finset.mem_univ _), true_and]

/-- A cyclic $k$-tuple `f` is *eventually $\lambda$-cyclic* for a partition `lam : Nat.Partition N`
if the iterated images of `compFirst f : X 0 → X 0` eventually stabilize to a subset
`U₀ : Finset (X 0)` of cardinality `N` on which `compFirst f` acts as a permutation with full
cycle type `lam.parts`. -/
def IsEventuallyLamCyclic {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N) (f : CyclicTuple X) : Prop :=
  ∃ (U₀ : Finset (X 0)), U₀.card = N ∧ ∃ m : ℕ,
    (∀ r ≥ m, Finset.univ.image ((compFirst f)^[r]) = U₀) ∧
      ∃ σ : Equiv.Perm U₀,
        (∀ u : U₀, (σ u).1 = compFirst f u.1) ∧ σ.fullCycleType = lam.parts

/-- Definitional expansion of `IsEventuallyLamCyclic`. -/
theorem isEventuallyLamCyclic_def {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N) (f : CyclicTuple X) :
    IsEventuallyLamCyclic lam f ↔
      ∃ (U₀ : Finset (X 0)), U₀.card = N ∧ ∃ m : ℕ,
        (∀ r ≥ m, Finset.univ.image ((compFirst f)^[r]) = U₀) ∧
          ∃ σ : Equiv.Perm U₀,
            (∀ u : U₀, (σ u).1 = compFirst f u.1) ∧ σ.fullCycleType = lam.parts := by
  rfl

/-- Finset `EC(λ)` of eventually $\lambda$-cyclic $k$-tuples on `X`. -/
noncomputable def eventuallyLamCyclicSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N) :
    Finset (CyclicTuple X) :=
  @Finset.filter _ (IsEventuallyLamCyclic lam) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `eventuallyLamCyclicSet`. -/
theorem eventuallyLamCyclicSet_def {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N) :
    eventuallyLamCyclicSet X lam =
      @Finset.filter _ (IsEventuallyLamCyclic lam) (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_eventuallyLamCyclicSet {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N) (f : CyclicTuple X) :
    f ∈ eventuallyLamCyclicSet X lam ↔ IsEventuallyLamCyclic lam f := by
  rw [eventuallyLamCyclicSet_def, @Finset.mem_filter _ _ (Classical.decPred _),
    eq_true (Finset.mem_univ _), true_and]

/-- A cyclic $k$-tuple `f` is *eventually $N$-cyclic* (`1 ≤ N`) if the iterated images of
`compFirst f` stabilize to a subset `U₀` of size `N` on which `compFirst f` acts as a single
$N$-cycle (equivalently, full cycle type `{N}`). -/
def IsEventuallyNCyclic {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (N : ℕ) (f : CyclicTuple X) : Prop :=
  0 < N ∧ ∃ (U₀ : Finset (X 0)), U₀.card = N ∧ ∃ m : ℕ,
    (∀ r ≥ m, Finset.univ.image ((compFirst f)^[r]) = U₀) ∧
      ∃ σ : Equiv.Perm U₀,
        (∀ u : U₀, (σ u).1 = compFirst f u.1) ∧ σ.fullCycleType = {N}

/-- Definitional expansion of `IsEventuallyNCyclic`. -/
theorem isEventuallyNCyclic_def {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (N : ℕ) (f : CyclicTuple X) :
    IsEventuallyNCyclic N f ↔
      0 < N ∧ ∃ (U₀ : Finset (X 0)), U₀.card = N ∧ ∃ m : ℕ,
        (∀ r ≥ m, Finset.univ.image ((compFirst f)^[r]) = U₀) ∧
          ∃ σ : Equiv.Perm U₀,
            (∀ u : U₀, (σ u).1 = compFirst f u.1) ∧ σ.fullCycleType = {N} := by
  rfl

/-- For `N > 0`, `IsEventuallyNCyclic N f` coincides with `IsEventuallyLamCyclic (.indiscrete N)
f`. -/
theorem isEventuallyNCyclic_iff_lam {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N) (f : CyclicTuple X) :
    IsEventuallyNCyclic N f ↔ IsEventuallyLamCyclic (Nat.Partition.indiscrete N) f := by
  rw [isEventuallyNCyclic_def, isEventuallyLamCyclic_def, and_iff_right hN,
    Nat.Partition.indiscrete_parts hN.ne']

/-- Finset `EC(N)` of eventually $N$-cyclic $k$-tuples on `X`. -/
noncomputable def eventuallyNCyclicSet {k : ℕ} [NeZero k] (X : Fin k → Type*)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (N : ℕ) : Finset (CyclicTuple X) :=
  @Finset.filter _ (IsEventuallyNCyclic N) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `eventuallyNCyclicSet`. -/
theorem eventuallyNCyclicSet_def {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (N : ℕ) :
    eventuallyNCyclicSet X N =
      @Finset.filter _ (IsEventuallyNCyclic N) (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_eventuallyNCyclicSet {k : ℕ} [NeZero k] {X : Fin k → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (N : ℕ) (f : CyclicTuple X) :
    f ∈ eventuallyNCyclicSet X N ↔ IsEventuallyNCyclic N f := by
  rw [eventuallyNCyclicSet_def, @Finset.mem_filter _ _ (Classical.decPred _),
    eq_true (Finset.mem_univ _), true_and]

/-- For `N > 0`, `eventuallyNCyclicSet X N` coincides with
`eventuallyLamCyclicSet X (.indiscrete N)`. -/
theorem eventuallyNCyclicSet_eq_lam {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {N : ℕ} (hN : 0 < N) :
    eventuallyNCyclicSet X N = eventuallyLamCyclicSet X (Nat.Partition.indiscrete N) := by
  ext f
  simp [isEventuallyNCyclic_iff_lam hN]

/-- Equivalence between `IsEventuallyConstant` and `IsEventuallyNCyclic 1`. -/
theorem isEventuallyConstant_iff_isEventuallyNCyclic_one {k : ℕ} [NeZero k] {X : Fin k → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (f : CyclicTuple X) :
    IsEventuallyConstant f ↔ IsEventuallyNCyclic 1 f := by
  classical
  rw [isEventuallyConstant_def, isEventuallyNCyclic_def, and_iff_right Nat.one_pos]
  constructor
  · rintro ⟨m, c, hm⟩
    have hfix : Function.IsFixedPt (compFirst f) c := by
      calc compFirst f c
        _ = compFirst f ((compFirst f)^[m] c) := by rw [hm c]
        _ = (compFirst f)^[m + 1] c := (Function.iterate_succ_apply' (compFirst f) m c).symm
        _ = (compFirst f)^[m] (compFirst f c) := Function.iterate_succ_apply (compFirst f) m c
        _ = c := hm (compFirst f c)
    have hst : ∀ r ≥ m, Finset.univ.image ((compFirst f)^[r]) = {c} := fun r hr ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        rw [Function.iterate_add_apply, hm x]
        exact hfix.iterate d
      · intro hy
        rw [hy]
        refine ⟨c, ?_⟩
        rw [Function.iterate_add_apply, hm c]
        exact hfix.iterate d
    refine ⟨{c}, Finset.card_singleton c, m, hst, (1 : Equiv.Perm ({c} : Finset (X 0))), ?_, ?_⟩
    · intro u
      have hu : u.1 = c := Finset.mem_singleton.mp u.2
      simp [hu, hfix.eq]
    · simp [Equiv.Perm.fullCycleType_one]
  · rintro ⟨U₀, hU₀, m, hm, -⟩
    obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hU₀
    refine ⟨m, c, fun x ↦ ?_⟩
    have hx : (compFirst f)^[m] x ∈ ({c} : Finset (X 0)) := by
      rw [← hm m le_rfl]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    exact Finset.mem_singleton.mp hx

/-- `eventuallyConstantSet X` coincides with `eventuallyNCyclicSet X 1`. -/
theorem eventuallyConstantSet_eq_one {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] :
    eventuallyConstantSet X = eventuallyNCyclicSet X 1 := by
  ext f
  simp [isEventuallyConstant_iff_isEventuallyNCyclic_one]

/-- Generating polynomial `P(x)` of eventually constant $k$-tuples in `MvPolynomial (Σ i, X i)
ℤ`. -/
noncomputable def ecPoly {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] : MvPolynomial (Σ i : Fin k, X i) ℤ :=
  ∑ f ∈ eventuallyConstantSet X, tupleWeight X MvPolynomial.X f

/-- Definitional expansion of `ecPoly`. -/
theorem ecPoly_def {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] :
    ecPoly X = ∑ f ∈ eventuallyConstantSet X, tupleWeight X MvPolynomial.X f := by
  rfl

/-- Evaluating `ecPoly X` at all `1`s recovers `#EC`. -/
theorem eval_ecPoly_one {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (ecPoly X) = ((eventuallyConstantSet X).card : ℤ) := by
  rw [ecPoly_def, map_sum]
  simp [tupleWeight_def]

/-- Generating polynomial `P_N(x)` of eventually $N$-cyclic $k$-tuples in
`MvPolynomial (Σ i, X i) ℤ`. -/
noncomputable def ecNPoly {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (N : ℕ) : MvPolynomial (Σ i : Fin k, X i) ℤ :=
  ∑ f ∈ eventuallyNCyclicSet X N, tupleWeight X MvPolynomial.X f

/-- Definitional expansion of `ecNPoly`. -/
theorem ecNPoly_def {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (N : ℕ) :
    ecNPoly X N = ∑ f ∈ eventuallyNCyclicSet X N, tupleWeight X MvPolynomial.X f := by
  rfl

/-- `ecPoly X` coincides with `ecNPoly X 1`. -/
theorem ecPoly_eq_ecNPoly_one {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] :
    ecPoly X = ecNPoly X 1 := by
  rw [ecPoly_def, ecNPoly_def, eventuallyConstantSet_eq_one]

/-- Evaluating `ecNPoly X N` at all `1`s recovers `#EC(N)`. -/
theorem eval_ecNPoly_one {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (N : ℕ) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (ecNPoly X N) =
      ((eventuallyNCyclicSet X N).card : ℤ) := by
  rw [ecNPoly_def, map_sum]
  simp [tupleWeight_def]

/-- Generating polynomial `P_λ(x)` of eventually $\lambda$-cyclic $k$-tuples in
`MvPolynomial (Σ i, X i) ℤ`. -/
noncomputable def ecLamPoly {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N) :
    MvPolynomial (Σ i : Fin k, X i) ℤ :=
  ∑ f ∈ eventuallyLamCyclicSet X lam, tupleWeight X MvPolynomial.X f

/-- Definitional expansion of `ecLamPoly`. -/
theorem ecLamPoly_def {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N) :
    ecLamPoly X lam = ∑ f ∈ eventuallyLamCyclicSet X lam, tupleWeight X MvPolynomial.X f := by
  rfl

/-- Evaluating `ecLamPoly X lam` at all `1`s recovers `#EC(λ)`. -/
theorem eval_ecLamPoly_one {k : ℕ} [NeZero k] (X : Fin k → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] {N : ℕ} (lam : Nat.Partition N) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (ecLamPoly X lam) =
      ((eventuallyLamCyclicSet X lam).card : ℤ) := by
  rw [ecLamPoly_def, map_sum]
  simp [tupleWeight_def]

end EventuallyClasses

end Papers.arxiv_2604_16255
