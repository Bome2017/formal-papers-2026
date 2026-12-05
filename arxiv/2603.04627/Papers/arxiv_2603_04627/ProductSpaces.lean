module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Completeness of topological spaces: An induction-free review",
arXiv:2603.04627v1 (2026-03-04), https://arxiv.org/abs/2603.04627. Original paper copyright (c)
2026 Earnest Akofor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_04627.Completion

import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.NhdsWithin

/-!
# Product Base Spaces and Product $u$-Spaces

Formalization of the product base space and product $u$-space theory in Section 5 (lines 708–797)
of Earnest Akofor, *Completeness of topological spaces: An induction-free review*
(`arXiv:2603.04627v1`, `Completeness.tex`), verified under standard
Lean axioms.

## Main declarations

- **Product cylinders & canonical product graded bases**: `BaseSpace.piCoordCylinder`,
  `BaseSpace.piFinCylinder`, `BaseSpace.piSetCylinder`, `BaseSpace.prodGradedBaseCover`,
  `BaseSpace.prodGradedBase`, `BaseSpace.funGradedBase`, `BaseSpace.isBasis_prodGradedBase`,
  `BaseSpace.isLocallySymmetric_prodGradedBase`, `BaseSpace.isPartitionBase_prodGradedBase`,
  `BaseSpace.IsPointwiseCauchy`, `BaseSpace.IsPointwiseCauchyFun`.
- **Box-graded product bases, $\mathcal{Z}$-box bases & counterexamples**:
  `BaseSpace.boxGradeSubbaseCover`, `BaseSpace.boxGradeProdCover`,
  `BaseSpace.boxGradeProdGradedBase`,
  `BaseSpace.isLocallySymmetric_boxGradeProdGradedBase_of_finite`,
  `BaseSpace.boxGradeProdGradedBase_approaches_iff_of_finite`, `BaseSpace.piSetBoxTopology`,
  `BaseSpace.piSetBoxGradedBase`, `BaseSpace.discreteBoolGradedBase`,
  `BaseSpace.not_isLocallySymmetric_boxGradeProdGradedBase_cantor`,
  `BaseSpace.exists_pointwise_approaches_not_boxGradeProdGradedBase_approaches`.
- **Product $u$-structures & product $u$-spaces**: `BaseSpace.prodUStructure`,
  `BaseSpace.prodDesiredOpenFamily`, `BaseSpace.uBall_prodUStructure_piCoordCylinder`,
  `BaseSpace.uBall_prodUStructure_piFinCylinder_eq_biInter_piCoordCylinder`,
  `BaseSpace.isUSpace_prodUStructure_of_uBall_mem_nhds`, `BaseSpace.isUSpace_prodUStructure`,
  `BaseSpace.isUSpace_prodUStructure_uniform`, `BaseSpace.isUSpace_prodUStructure_uniform_open`,
  `BaseSpace.isUCauchy_prodUStructure_iff`, `BaseSpace.isUComplete_prodUStructure_iff`.
- **Pointwise approach, Cauchyness, completeness, completions & precompactness**:
  `BaseSpace.prodGradedBase_approaches_iff`, `BaseSpace.prodGradedBase_isCauchy_iff`,
  `BaseSpace.prodGradedBase_isComplete_of_forall`, `BaseSpace.prodGradedBase_isComplete_iff`,
  `BaseSpace.prodGradedBase_isBiUniformEmbedding_piMap`,
  `BaseSpace.prodGradedBase_isCompletion_piMap`, `BaseSpace.existsUnique_prod_completion_iso`,
  `BaseSpace.existsUnique_partitionCompletion_prod_iso`,
  `BaseSpace.partitionCompletionProdHomeomorph`,
  `BaseSpace.GradedBase.isCauchy_of_ultrafilter_netFilter_eq`,
  `BaseSpace.GradedBase.isPrecompact_iff_ultrafilter`,
  `BaseSpace.prodGradedBase_isPrecompact_of_forall`, `BaseSpace.prodGradedBase_isPrecompact_iff`.
- **Infinite-product instantiations**: `BaseSpace.cantorProdGradedBase`,
  `BaseSpace.ratProdGradedBase`, `BaseSpace.natCofiniteProdGradedBase`.

## Source correspondence

- `Completeness.tex` (`arXiv:2603.04627v1`, lines 708–797):
  - `\label{AssocBsp}`: `piCoordCylinder`, `piFinCylinder`, `piSetCylinder`, `prodGradedBase`,
    `boxGradeProdGradedBase`, `piSetBoxGradedBase`, `IsPointwiseCauchy`.
  - `\label{PrdUspDfn}`: `prodUStructure`, `prodDesiredOpenFamily`, $u$-ball identities,
    `isUSpace_prodUStructure`, `isUSpace_prodUStructure_uniform`, `isUCauchy_prodUStructure_iff`,
    `isUComplete_prodUStructure_iff`.
  - `\label{PtWsCompLmm}`: `prodGradedBase_approaches_iff`.
  - `\label{PtWsCompThm}`: `prodGradedBase_isCauchy_iff` (i),
    `prodGradedBase_isComplete_iff` (ii), `prodGradedBase_isCompletion_piMap`,
    `existsUnique_prod_completion_iso`, and `existsUnique_partitionCompletion_prod_iso` (iii),
    `prodGradedBase_isPrecompact_iff` (iv).

## Formalization notes

- In `\label{AssocBsp}` (lines 718–720), grading $\mathcal{B}_p$ by full box tuples
  $\varepsilon \in \prod_{y \in Y} \mathcal{E}_y$ (`boxGradeProdGradedBase`) puts cylinders
  $[y, O_y]_p$ for all $y \in Y$ into the same homogeneous cover $\mathcal{B}_{p,\varepsilon}$.
  For finite $Y$ this preserves local symmetry and satisfies `\label{PtWsCompLmm}`, whereas on
  infinite products such as $\mathbb{N} \to \mathrm{Bool}$ it fails local symmetry and refutes
  the backward direction of `\label{PtWsCompLmm}`. Grading by finite lists of coordinate grades
  (`prodGradedBase`) repairs both unconditionally.
- In `\label{PtWsCompThm}` (iv), the source deduces product precompactness via existence of a
  compact completion, whereas general Hausdorff `lsb`-spaces need not admit uniform completions
  (`natParityGradedBase_no_uniform_completion`). The ultrafilter characterization
  `GradedBase.isPrecompact_iff_ultrafilter` yields `prodGradedBase_isPrecompact_iff`
  unconditionally.
-/

public section

namespace Papers.arxiv_2603_04627

open Filter Set Topology
open scoped Uniformity

universe u v v₂

namespace BaseSpace

/-! ### Product cylinders and canonical product graded bases -/

section ProductCylindersAndGradedBase

/-- The coordinate cylinder $[y, O]_p = \{f \in \prod_y X_y \mid f(y) \in O\}$ in a dependent
product. -/
@[expose] def piCoordCylinder {Y : Type*} {X : Y → Type*} (y : Y) (O : Set (X y)) :
    Set (∀ y, X y) :=
  {f | f y ∈ O}

theorem piCoordCylinder_def {Y : Type*} {X : Y → Type*} (y : Y) (O : Set (X y)) :
    piCoordCylinder y O = {f | f y ∈ O} := rfl

@[simp, grind =]
theorem mem_piCoordCylinder_iff {Y : Type*} {X : Y → Type*} {y : Y} {O : Set (X y)}
    {f : ∀ y, X y} : f ∈ piCoordCylinder y O ↔ f y ∈ O := Iff.rfl

/-- Every coordinate cylinder over an open set is open in the product topology. -/
theorem isOpen_piCoordCylinder {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    (y : Y) {O : Set (X y)} (hO : IsOpen O) : IsOpen (piCoordCylinder y O) :=
  hO.preimage (continuous_apply y)

/-- The finite cylinder $[F, O]_p = \{f \in \prod_y X_y \mid \forall y \in F,\, f(y) \in O_y\}$
over `F : Finset Y`. -/
@[expose] def piFinCylinder {Y : Type*} {X : Y → Type*} (F : Finset Y) (O : ∀ y, Set (X y)) :
    Set (∀ y, X y) :=
  {f | ∀ y ∈ F, f y ∈ O y}

theorem piFinCylinder_def {Y : Type*} {X : Y → Type*} (F : Finset Y) (O : ∀ y, Set (X y)) :
    piFinCylinder F O = {f | ∀ y ∈ F, f y ∈ O y} := rfl

@[simp, grind =]
theorem mem_piFinCylinder_iff {Y : Type*} {X : Y → Type*} {F : Finset Y} {O : ∀ y, Set (X y)}
    {f : ∀ y, X y} : f ∈ piFinCylinder F O ↔ ∀ y ∈ F, f y ∈ O y := Iff.rfl

/-- `piFinCylinder F O` equals the finite intersection $\bigcap_{y \in F} [y, O_y]_p$. -/
theorem piFinCylinder_eq_biInter {Y : Type*} {X : Y → Type*} (F : Finset Y)
    (O : ∀ y, Set (X y)) :
    piFinCylinder F O = ⋂ y ∈ F, piCoordCylinder y (O y) := by
  ext f; simp [piFinCylinder_def]

/-- A finite cylinder over open coordinate sets is open in the product topology. -/
theorem isOpen_piFinCylinder {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    (F : Finset Y) {O : ∀ y, Set (X y)} (hO : ∀ y ∈ F, IsOpen (O y)) :
    IsOpen (piFinCylinder F O) := by
  rw [piFinCylinder_eq_biInter]
  exact isOpen_biInter_finset fun y hy ↦ isOpen_piCoordCylinder y (hO y hy)

/-- General tube cylinder $[Z, O] = \{f \in \prod_y X_y \mid \forall y \in Z,\, f(y) \in O_y\}$
over an arbitrary subset `Z : Set Y`. -/
@[expose] def piSetCylinder {Y : Type*} {X : Y → Type*} (Z : Set Y) (O : ∀ y, Set (X y)) :
    Set (∀ y, X y) :=
  {f | ∀ y ∈ Z, f y ∈ O y}

theorem piSetCylinder_def {Y : Type*} {X : Y → Type*} (Z : Set Y) (O : ∀ y, Set (X y)) :
    piSetCylinder Z O = {f | ∀ y ∈ Z, f y ∈ O y} := rfl

@[simp, grind =]
theorem mem_piSetCylinder_iff {Y : Type*} {X : Y → Type*} {Z : Set Y} {O : ∀ y, Set (X y)}
    {f : ∀ y, X y} : f ∈ piSetCylinder Z O ↔ ∀ y ∈ Z, f y ∈ O y := Iff.rfl

/-- A singleton-set tube cylinder reduces to `piCoordCylinder`. -/
@[simp]
theorem piSetCylinder_singleton {Y : Type*} {X : Y → Type*} (y : Y) (O : ∀ y, Set (X y)) :
    piSetCylinder {y} O = piCoordCylinder y (O y) := by
  ext f; simp [piSetCylinder_def, piCoordCylinder_def]

/-- A `Finset` tube cylinder reduces to `piFinCylinder`. -/
@[simp]
theorem piSetCylinder_coe_finset {Y : Type*} {X : Y → Type*} (F : Finset Y)
    (O : ∀ y, Set (X y)) :
    piSetCylinder (F : Set Y) O = piFinCylinder F O := by
  ext f; simp [piSetCylinder_def, piFinCylinder_def]

/-- The homogeneous cover of `∀ y, X y` associated to `L : List (Σ y : Y, E y)`, consisting of
finite intersections $\bigcap_k [y_k, O_k]_p$ with $O_k \in \mathcal{B}_{y_k, \varepsilon_k}$. -/
@[expose] def prodGradedBaseCover {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type*} (B : ∀ y : Y, GradedBase (X y) (E y))
    (L : List (Σ y : Y, E y)) : Set (Set (∀ y, X y)) :=
  {s | ∃ O : ∀ k : Fin L.length, Set (X (L.get k).1),
    (∀ k : Fin L.length, O k ∈ (B (L.get k).1).cover (L.get k).2) ∧
      s = ⋂ k : Fin L.length, piCoordCylinder (L.get k).1 (O k)}

theorem prodGradedBaseCover_def {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type*} (B : ∀ y : Y, GradedBase (X y) (E y)) (L : List (Σ y : Y, E y)) :
    prodGradedBaseCover B L =
      {s | ∃ O : ∀ k : Fin L.length, Set (X (L.get k).1),
        (∀ k : Fin L.length, O k ∈ (B (L.get k).1).cover (L.get k).2) ∧
          s = ⋂ k : Fin L.length, piCoordCylinder (L.get k).1 (O k)} := rfl

@[simp, grind =]
theorem mem_prodGradedBaseCover_iff {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type*} {B : ∀ y : Y, GradedBase (X y) (E y)} {L : List (Σ y : Y, E y)}
    {s : Set (∀ y, X y)} :
    s ∈ prodGradedBaseCover B L ↔
      ∃ O : ∀ k : Fin L.length, Set (X (L.get k).1),
        (∀ k : Fin L.length, O k ∈ (B (L.get k).1).cover (L.get k).2) ∧
          s = ⋂ k : Fin L.length, piCoordCylinder (L.get k).1 (O k) := Iff.rfl

/-- `Set.univ` belongs to `prodGradedBaseCover B []`. -/
theorem univ_mem_prodGradedBaseCover_nil {Y : Type*} {X : Y → Type*}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type*} (B : ∀ y : Y, GradedBase (X y) (E y)) :
    Set.univ ∈ prodGradedBaseCover B [] :=
  ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, by simp⟩

/-- Every coordinate cylinder `piCoordCylinder y u` with `u ∈ (B y).cover ε` belongs to
`prodGradedBaseCover B [⟨y, ε⟩]`. -/
theorem piCoordCylinder_mem_prodGradedBaseCover_singleton {Y : Type*} {X : Y → Type*}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type*} (B : ∀ y : Y, GradedBase (X y) (E y))
    (y : Y) (ε : E y) {u : Set (X y)} (hu : u ∈ (B y).cover ε) :
    piCoordCylinder y u ∈ prodGradedBaseCover B [⟨y, ε⟩] := by
  let O : ∀ k : Fin ([⟨y, ε⟩] : List (Σ y : Y, E y)).length, Set (X ([⟨y, ε⟩].get k).1) :=
    fun ⟨k, hk⟩ ↦ match k, hk with | 0, _ => u
  refine ⟨O, fun ⟨k, hk⟩ ↦ match k, hk with | 0, _ => hu, ?_⟩
  ext f; simp only [Set.mem_iInter, mem_piCoordCylinder_iff]
  exact ⟨fun hf ⟨k, hk⟩ ↦ match k, hk with | 0, _ => hf,
    fun hf ↦ hf ⟨0, Nat.zero_lt_succ _⟩⟩

/-- Binary intersections of sets in `prodGradedBaseCover` belong to the appended-list cover. -/
theorem inter_mem_prodGradedBaseCover_append {Y : Type*} {X : Y → Type*}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type*} (B : ∀ y : Y, GradedBase (X y) (E y))
    {L₁ L₂ : List (Σ y : Y, E y)} {s₁ s₂ : Set (∀ y, X y)}
    (hs₁ : s₁ ∈ prodGradedBaseCover B L₁) (hs₂ : s₂ ∈ prodGradedBaseCover B L₂) :
    s₁ ∩ s₂ ∈ prodGradedBaseCover B (L₁ ++ L₂) := by
  obtain ⟨O₁, hO₁, rfl⟩ := hs₁; obtain ⟨O₂, hO₂, rfl⟩ := hs₂
  let castS : ∀ {a b : Σ y : Y, E y}, a = b → Set (X a.1) → Set (X b.1)
    | _, _, rfl, s => s
  have hleft : ∀ (k : Fin (L₁ ++ L₂).length) (hk : (k : ℕ) < L₁.length),
      (L₁ ++ L₂).get k = L₁.get ⟨k, hk⟩ := fun k hk ↦ by
    simp [List.get_eq_getElem, List.getElem_append_left hk]
  have hright : ∀ (k : Fin (L₁ ++ L₂).length) (hk : L₁.length ≤ (k : ℕ))
      (hk₂ : (k : ℕ) - L₁.length < L₂.length),
      (L₁ ++ L₂).get k = L₂.get ⟨(k : ℕ) - L₁.length, hk₂⟩ := fun k hk hk₂ ↦ by
    simp [List.get_eq_getElem, List.getElem_append_right hk]
  let O : ∀ k : Fin (L₁ ++ L₂).length, Set (X ((L₁ ++ L₂).get k).1) := fun k ↦
    if hk : (k : ℕ) < L₁.length then castS (hleft k hk).symm (O₁ ⟨k, hk⟩)
    else
      have hk' : L₁.length ≤ (k : ℕ) := Nat.not_lt.mp hk
      have hk₂ : (k : ℕ) - L₁.length < L₂.length := by have := k.isLt; simp at this; omega
      castS (hright k hk' hk₂).symm (O₂ ⟨(k : ℕ) - L₁.length, hk₂⟩)
  have hcm : ∀ {a b : Σ y : Y, E y} (h : a = b) (s : Set (X a.1)) (f : ∀ y, X y),
      (f b.1 ∈ castS h s ↔ f a.1 ∈ s) := fun h s f ↦ by subst h; rfl
  have hcc : ∀ {a b : Σ y : Y, E y} (h : a = b) (s : Set (X a.1)),
      s ∈ (B a.1).cover a.2 → castS h s ∈ (B b.1).cover b.2 := fun h s hs ↦ by subst h; exact hs
  refine ⟨O, fun k ↦ ?_, ?_⟩
  · dsimp only [O]; split_ifs with hk
    · exact hcc _ _ (hO₁ ⟨k, hk⟩)
    · exact hcc _ _ (hO₂ _)
  · ext f; simp only [Set.mem_inter_iff, Set.mem_iInter, mem_piCoordCylinder_iff]
    refine ⟨fun ⟨hf₁, hf₂⟩ k ↦ ?_, fun hf ↦ ⟨fun k₁ ↦ ?_, fun k₂ ↦ ?_⟩⟩
    · dsimp only [O]; split_ifs with hk
      · exact (hcm _ _ f).mpr (hf₁ ⟨k, hk⟩)
      · exact (hcm _ _ f).mpr (hf₂ _)
    · have hk := hf ⟨k₁, by simp [Nat.lt_add_right _ k₁.isLt]⟩
      dsimp only [O] at hk; rw [dite_eq_left k₁.isLt] at hk
      exact (hcm _ _ f).mp hk
    · have hk := hf ⟨L₁.length + k₂, by simp⟩
      have hnot : ¬ L₁.length + (k₂ : ℕ) < L₁.length := by omega
      dsimp only [O] at hk; rw [dite_eq_right hnot] at hk
      have hm := (hcm _ _ f).mp hk
      have hfin : (⟨L₁.length + (k₂ : ℕ) - L₁.length,
          by have := k₂.isLt; omega⟩ : Fin L₂.length) = k₂ :=
        Fin.ext (Nat.add_sub_cancel_left _ _)
      rwa [hfin] at hm

/-- The canonical product graded base on `∀ y : Y, X y` with respect to `Pi.topologicalSpace`,
graded by finite lists `L : List (Σ y : Y, E y)` of coordinate grades. -/
@[expose] def prodGradedBase {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type*} (B : ∀ y : Y, GradedBase (X y) (E y)) :
    GradedBase (∀ y, X y) (List (Σ y : Y, E y)) where
  cover := prodGradedBaseCover B
  isOpen_mem L _ := by
    rintro ⟨O, hO, rfl⟩
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_piCoordCylinder _ ((B (L.get k).1).isOpen_mem (L.get k).2 (O k) (hO k))
  isCover L f := by
    classical
    choose O hO_cov hO_mem using fun k : Fin L.length ↦
      (B (L.get k).1).isCover (L.get k).2 (f (L.get k).1)
    exact ⟨⋂ k, piCoordCylinder (L.get k).1 (O k), ⟨O, hO_cov, rfl⟩,
      Set.mem_iInter.mpr fun k ↦ hO_mem k⟩
  isSubbasis := by
    refine le_antisymm ?_ (le_generateFrom fun s hs ↦ ?_)
    · rw [Pi.topologicalSpace, le_iInf_iff]
      intro y
      rw [← (B y).isSubbasis, induced_generateFrom_eq]
      refine le_generateFrom ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨ε, hε⟩ := Set.mem_iUnion.mp hu
      exact TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_iUnion.mpr
        ⟨[⟨y, ε⟩], piCoordCylinder_mem_prodGradedBaseCover_singleton B y ε hε⟩)
    · obtain ⟨L, O, hO, rfl⟩ := Set.mem_iUnion.mp hs
      exact isOpen_iInter_of_finite fun k ↦
        isOpen_piCoordCylinder _ ((B (L.get k).1).isOpen_mem (L.get k).2 (O k) (hO k))

@[simp]
theorem prodGradedBase_cover {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type*} (B : ∀ y : Y, GradedBase (X y) (E y)) (L : List (Σ y : Y, E y)) :
    (prodGradedBase B).cover L = prodGradedBaseCover B L := rfl

/-- Constant-fiber product graded base on `Y → X` equipped with the product topology. -/
abbrev funGradedBase (Y : Type*) {X : Type*} [TopologicalSpace X] {E : Type*}
    (B : GradedBase X E) : GradedBase (Y → X) (List (Σ _ : Y, E)) :=
  prodGradedBase (fun _ : Y ↦ B)

/-- `prodGradedBase B` is unconditionally a topological basis for `Pi.topologicalSpace`. -/
theorem isBasis_prodGradedBase {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type*} (B : ∀ y : Y, GradedBase (X y) (E y)) :
    (prodGradedBase B).IsBasis := by
  have hsub := TopologicalSpace.isTopologicalBasis_of_subbasis
    (t := (Pi.topologicalSpace : TopologicalSpace (∀ y, X y))) (prodGradedBase B).isSubbasis.symm
  refine GradedBase.isBasis_of_exists_subset_nhds _ fun f W hfW hW ↦ ?_
  obtain ⟨V, ⟨G, ⟨hG_fin, hG_sub⟩, rfl⟩, hfG, hGW⟩ := hsub.isOpen_iff.mp hW f hfW
  have hclosed : ∀ K : Set (Set (∀ y, X y)), K.Finite → K ⊆ (prodGradedBase B).total →
      ⋂₀ K ∈ (prodGradedBase B).total := fun K hK_fin ↦ by
    induction K, hK_fin using Set.Finite.induction_on with
    | empty =>
      intro _; rw [Set.sInter_empty]
      exact GradedBase.mem_total_iff.mpr ⟨[], univ_mem_prodGradedBaseCover_nil B⟩
    | @insert s S _ _ ih =>
      intro hKS; rw [Set.insert_subset_iff] at hKS; rw [Set.sInter_insert]
      obtain ⟨L₁, hL₁⟩ := GradedBase.mem_total_iff.mp hKS.1
      obtain ⟨L₂, hL₂⟩ := GradedBase.mem_total_iff.mp (ih hKS.2)
      exact GradedBase.mem_total_iff.mpr
        ⟨L₁ ++ L₂, inter_mem_prodGradedBaseCover_append B hL₁ hL₂⟩
  exact ⟨⋂₀ G, hclosed G hG_fin hG_sub, hfG, hGW⟩

/-- `prodGradedBase B` preserves local symmetry (`lsb`-spaces). -/
theorem isLocallySymmetric_prodGradedBase {Y : Type*} {X : Y → Type*}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type*} {B : ∀ y : Y, GradedBase (X y) (E y)}
    (hB : ∀ y : Y, (B y).IsLocallySymmetric) :
    (prodGradedBase B).IsLocallySymmetric := by
  classical
  rw [GradedBase.isLocallySymmetric_iff_forall_exists_nhds]
  intro f L
  choose U hU_nhds hU_mem using fun k : Fin L.length ↦
    (GradedBase.isLocallySymmetric_iff_forall_exists_nhds (B (L.get k).1)).mp
      (hB (L.get k).1) (f (L.get k).1) (L.get k).2
  refine ⟨⋂ k : Fin L.length, piCoordCylinder (L.get k).1 (U k),
    Filter.iInter_mem.mpr fun k ↦ (continuous_apply (L.get k).1).continuousAt (hU_nhds k), ?_⟩
  rintro s ⟨O, hO, rfl⟩ ⟨g, hgU, hgs⟩
  exact Set.mem_iInter.mpr fun k ↦
    hU_mem k (O k) (hO k) ⟨g (L.get k).1, Set.mem_iInter.mp hgU k, Set.mem_iInter.mp hgs k⟩

/-- `prodGradedBase B` preserves `IsPartitionBase`. -/
theorem isPartitionBase_prodGradedBase {Y : Type*} {X : Y → Type*}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type*} {B : ∀ y : Y, GradedBase (X y) (E y)}
    (hB : ∀ y : Y, (B y).IsPartitionBase) :
    (prodGradedBase B).IsPartitionBase := by
  rintro L _ _ f ⟨O₁, hO₁, rfl⟩ ⟨O₂, hO₂, rfl⟩ hf₁ hf₂
  have hEq : O₁ = O₂ := funext fun k ↦
    hB (L.get k).1 (L.get k).2 (O₁ k) (O₂ k) (f (L.get k).1)
      (hO₁ k) (hO₂ k) (Set.mem_iInter.mp hf₁ k) (Set.mem_iInter.mp hf₂ k)
  rw [hEq]

/-- A product of partition base spaces is symmetric (`sb`-space). -/
theorem isSymmetric_prodGradedBase_of_isPartitionBase {Y : Type*} {X : Y → Type*}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type*} {B : ∀ y : Y, GradedBase (X y) (E y)}
    (hB : ∀ y : Y, (B y).IsPartitionBase) :
    (prodGradedBase B).IsSymmetric :=
  (isPartitionBase_prodGradedBase hB).isSymmetric

/-- A product of partition base spaces is Cauchy symmetric (`csb`-space). -/
theorem isCauchySymmetric_prodGradedBase_of_isPartitionBase {Y : Type*} {X : Y → Type*}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type*} {B : ∀ y : Y, GradedBase (X y) (E y)}
    (hB : ∀ y : Y, (B y).IsPartitionBase) :
    (prodGradedBase B).IsCauchySymmetric :=
  (isPartitionBase_prodGradedBase hB).isCauchySymmetric

/-- Pointwise Cauchyness of a net `u` in `∀ y : Y, X y`: every coordinate net is Cauchy in
`B y`. -/
@[expose] def IsPointwiseCauchy {Y : Type u} {X : Y → Type u} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type v} (B : ∀ y : Y, GradedBase (X y) (E y))
    (u : DirectedNet (∀ y, X y)) : Prop :=
  ∀ y : Y, (B y).IsCauchy (u.comp (Function.eval y))

theorem isPointwiseCauchy_def {Y : Type u} {X : Y → Type u} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type v} (B : ∀ y : Y, GradedBase (X y) (E y))
    (u : DirectedNet (∀ y, X y)) :
    IsPointwiseCauchy B u ↔ ∀ y : Y, (B y).IsCauchy (u.comp (Function.eval y)) := Iff.rfl

@[simp, grind =]
theorem isPointwiseCauchy_iff {Y : Type u} {X : Y → Type u} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type v} {B : ∀ y : Y, GradedBase (X y) (E y)}
    {u : DirectedNet (∀ y, X y)} :
    IsPointwiseCauchy B u ↔ ∀ y : Y, (B y).IsCauchy (u.comp (Function.eval y)) := Iff.rfl

/-- Constant-fiber pointwise Cauchyness of a net `u : DirectedNet (Y → X)`. -/
abbrev IsPointwiseCauchyFun {Y : Type u} {X : Type u} [TopologicalSpace X] {E : Type v}
    (B : GradedBase X E) (u : DirectedNet (Y → X)) : Prop :=
  IsPointwiseCauchy (fun _ : Y ↦ B) u

end ProductCylindersAndGradedBase

/-! ### Finite-index helpers for Moore--Smith nets -/

section FiniteNetHelpers

private lemma exists_forall_rel_of_fin {D : Type*} {r : D → D → Prop} (hr : IsDirectedRel r) :
    ∀ {n : ℕ} (f : Fin n → D), ∃ d₀ : D, ∀ k : Fin n, r d₀ (f k)
  | 0, _ => ⟨hr.nonempty.some, fun k ↦ Fin.elim0 k⟩
  | n + 1, f => by
      obtain ⟨d₁, hd₁⟩ := exists_forall_rel_of_fin hr (fun k : Fin n ↦ f k.castSucc)
      obtain ⟨d₀, hd₀₁, hd₀l⟩ := hr.directed d₁ (f (Fin.last n))
      refine ⟨d₀, Fin.lastCases hd₀l fun k ↦ hr.trans hd₀₁ (hd₁ k)⟩

private lemma eventuallyIn_iInter_fin {α : Type u} (u : DirectedNet α) {n : ℕ}
    (S : Fin n → Set α) (hS : ∀ k : Fin n, u.EventuallyIn (S k)) :
    u.EventuallyIn (⋂ k : Fin n, S k) :=
  DirectedNet.eventuallyIn_iff_mem_netFilter.mpr <|
    Filter.iInter_mem.mpr fun k ↦ DirectedNet.eventuallyIn_iff_mem_netFilter.mp (hS k)

end FiniteNetHelpers

/-! ### Box-graded product base spaces, $\mathcal{Z}$-box bases, and counterexamples -/

section BoxGradedProductSpaces

/-- The literal subbase cover $\mathcal{S}\mathcal{B}_{p,\varepsilon}$ at a box grade
`ε : ∀ y, E y`. -/
@[expose] def boxGradeSubbaseCover {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type*} (B : ∀ y : Y, GradedBase (X y) (E y)) (ε : ∀ y, E y) :
    Set (Set (∀ y, X y)) :=
  {s | ∃ (y : Y) (u : Set (X y)), u ∈ (B y).cover (ε y) ∧ s = piCoordCylinder y u}

@[simp, grind =]
theorem mem_boxGradeSubbaseCover_iff {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type*} {B : ∀ y : Y, GradedBase (X y) (E y)} {ε : ∀ y, E y}
    {s : Set (∀ y, X y)} :
    s ∈ boxGradeSubbaseCover B ε ↔
      ∃ (y : Y) (u : Set (X y)), u ∈ (B y).cover (ε y) ∧ s = piCoordCylinder y u := Iff.rfl

/-- The literal base cover $\mathcal{B}_{p,\varepsilon}$ at a box grade `ε : ∀ y, E y`, formed by
all finite intersections of `boxGradeSubbaseCover B ε`. -/
@[expose] def boxGradeProdCover {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type*} (B : ∀ y : Y, GradedBase (X y) (E y)) (ε : ∀ y, E y) :
    Set (Set (∀ y, X y)) :=
  {s | ∃ (L : List Y) (O : ∀ k : Fin L.length, Set (X (L.get k))),
    (∀ k : Fin L.length, O k ∈ (B (L.get k)).cover (ε (L.get k))) ∧
      s = ⋂ k : Fin L.length, piCoordCylinder (L.get k) (O k)}

@[simp, grind =]
theorem mem_boxGradeProdCover_iff {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type*} {B : ∀ y : Y, GradedBase (X y) (E y)} {ε : ∀ y, E y}
    {s : Set (∀ y, X y)} :
    s ∈ boxGradeProdCover B ε ↔
      ∃ (L : List Y) (O : ∀ k : Fin L.length, Set (X (L.get k))),
        (∀ k : Fin L.length, O k ∈ (B (L.get k)).cover (ε (L.get k))) ∧
          s = ⋂ k : Fin L.length, piCoordCylinder (L.get k) (O k) := Iff.rfl

/-- `boxGradeProdCover B ε` coincides with intersections `⋂₀ F` of finite subsets
`F ⊆ boxGradeSubbaseCover B ε`. -/
theorem mem_boxGradeProdCover_iff_sInter_finite {Y : Type*} {X : Y → Type*}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type*} (B : ∀ y : Y, GradedBase (X y) (E y))
    (ε : ∀ y, E y) (s : Set (∀ y, X y)) :
    s ∈ boxGradeProdCover B ε ↔
      ∃ F : Set (Set (∀ y, X y)), F.Finite ∧ F ⊆ boxGradeSubbaseCover B ε ∧ s = ⋂₀ F := by
  classical
  constructor
  · rintro ⟨L, O, hO, rfl⟩
    refine ⟨Set.range (fun k : Fin L.length ↦ piCoordCylinder (L.get k) (O k)),
      Set.finite_range _, ?_, (Set.sInter_range _).symm⟩
    rintro _ ⟨k, rfl⟩; exact ⟨L.get k, O k, hO k, rfl⟩
  · rintro ⟨F, hF_fin, hF_sub, rfl⟩
    induction F, hF_fin using Set.Finite.induction_on with
    | empty =>
      rw [Set.sInter_empty]
      exact ⟨[], fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, by simp⟩
    | @insert t S _ _ ih =>
      rw [Set.insert_subset_iff] at hF_sub; rw [Set.sInter_insert]
      obtain ⟨y, u, hu, rfl⟩ := hF_sub.1
      obtain ⟨L, O, hO, hS_eq⟩ := ih hF_sub.2; rw [hS_eq]
      let castY : ∀ {a b : Y}, a = b → Set (X a) → Set (X b)
        | _, _, rfl, s => s
      have hzero : ∀ (k : Fin (y :: L).length), (k : ℕ) = 0 → (y :: L).get k = y := fun k hk ↦ by
        simp [List.get_eq_getElem, hk]
      have hsucc : ∀ (k : Fin (y :: L).length) (hk : 0 < (k : ℕ))
          (hk' : (k : ℕ) - 1 < L.length), (y :: L).get k = L.get ⟨(k : ℕ) - 1, hk'⟩ :=
        fun k hk hk' ↦ by
          rw [List.get_eq_getElem, List.get_eq_getElem]
          have hk_eq : (k : ℕ) = ((k : ℕ) - 1) + 1 := (Nat.sub_add_cancel hk).symm
          have hlt : ((k : ℕ) - 1) + 1 < (y :: L).length := hk_eq ▸ k.isLt
          calc (y :: L)[(k : ℕ)] = (y :: L)[((k : ℕ) - 1) + 1] := by simp_rw [← hk_eq]
            _ = L[(k : ℕ) - 1] := List.getElem_cons_succ y L ((k : ℕ) - 1) hlt
      let O' : ∀ k : Fin (y :: L).length, Set (X ((y :: L).get k)) := fun k ↦
        if hk : (k : ℕ) = 0 then castY (hzero k hk).symm u
        else
          have hpos : 0 < (k : ℕ) := Nat.pos_of_ne_zero hk
          have hk' : (k : ℕ) - 1 < L.length := by have := k.isLt; simp at this; omega
          castY (hsucc k hpos hk').symm (O ⟨(k : ℕ) - 1, hk'⟩)
      have hcm : ∀ {a b : Y} (h : a = b) (s : Set (X a)) (f : ∀ y', X y'),
          (f b ∈ castY h s ↔ f a ∈ s) := fun h s f ↦ by subst h; rfl
      have hcc : ∀ {a b : Y} (h : a = b) (s : Set (X a)),
          s ∈ (B a).cover (ε a) → castY h s ∈ (B b).cover (ε b) := fun h s hs ↦ by
        subst h; exact hs
      refine ⟨y :: L, O', fun k ↦ ?_, ?_⟩
      · dsimp only [O']; split_ifs with hk
        · exact hcc _ _ hu
        · exact hcc _ _ (hO _)
      · ext f; simp only [Set.mem_inter_iff, mem_piCoordCylinder_iff, Set.mem_iInter]
        refine ⟨fun ⟨hfu, hfL⟩ k ↦ ?_, fun hf ↦ ⟨?_, fun k ↦ ?_⟩⟩
        · dsimp only [O']; split_ifs with hk
          · exact (hcm _ _ f).mpr hfu
          · exact (hcm _ _ f).mpr (hfL _)
        · have h0 := hf 0; dsimp only [O'] at h0; split_ifs at h0 with hk
          · exact (hcm (hzero 0 hk).symm u f).mp h0
          · exact absurd rfl hk
        · have hs := hf k.succ; dsimp only [O'] at hs; split_ifs at hs with hk
          · exact absurd hk (Nat.succ_ne_zero _)
          · have hk' : ((k.succ : Fin (y :: L).length) : ℕ) - 1 < L.length := by simp
            have hsub : (⟨((k.succ : Fin (y :: L).length) : ℕ) - 1, hk'⟩ : Fin L.length) = k :=
              Fin.ext (by simp)
            have hmem := (hcm (hsucc k.succ (Nat.pos_of_ne_zero hk) hk').symm
              (O ⟨((k.succ : Fin (y :: L).length) : ℕ) - 1, hk'⟩) f).mp hs
            simpa [hsub] using hmem

/-- The literal box-graded product base space on `∀ y : Y, X y`, graded by full tuples
`ε : ∀ y : Y, E y`. -/
@[expose] def boxGradeProdGradedBase {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type*} [∀ y, Nonempty (E y)] (B : ∀ y : Y, GradedBase (X y) (E y)) :
    GradedBase (∀ y, X y) (∀ y, E y) where
  cover := boxGradeProdCover B
  isOpen_mem ε _ := by
    rintro ⟨L, O, hO, rfl⟩
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_piCoordCylinder _ ((B (L.get k)).isOpen_mem (ε (L.get k)) (O k) (hO k))
  isCover _ _ := ⟨Set.univ, ⟨[], fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, by simp⟩, trivial⟩
  isSubbasis := by
    classical
    refine le_antisymm ?_ (le_generateFrom fun s hs ↦ ?_)
    · rw [Pi.topologicalSpace, le_iInf_iff]
      intro y
      rw [← (B y).isSubbasis, induced_generateFrom_eq]
      refine le_generateFrom ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨εy, hεy⟩ := Set.mem_iUnion.mp hu
      let ε : ∀ y', E y' := Function.update (fun y' ↦ Classical.arbitrary (E y')) y εy
      let O : ∀ k : Fin ([y] : List Y).length, Set (X ([y].get k)) :=
        fun ⟨k, hk⟩ ↦ match k, hk with | 0, _ => u
      have hmem : piCoordCylinder y u ∈ boxGradeProdCover B ε := by
        refine ⟨[y], O, fun ⟨k, hk⟩ ↦ match k, hk with
          | 0, _ => by simpa [ε] using hεy, ?_⟩
        ext f; simp only [Set.mem_iInter, mem_piCoordCylinder_iff]
        exact ⟨fun hf ⟨k, hk⟩ ↦ match k, hk with | 0, _ => hf,
          fun hf ↦ hf ⟨0, Nat.zero_lt_succ _⟩⟩
      exact TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_iUnion.mpr ⟨ε, hmem⟩)
    · obtain ⟨ε, L, O, hO, rfl⟩ := Set.mem_iUnion.mp hs
      exact isOpen_iInter_of_finite fun k ↦
        isOpen_piCoordCylinder _ ((B (L.get k)).isOpen_mem (ε (L.get k)) (O k) (hO k))

@[simp]
theorem boxGradeProdGradedBase_cover {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type*} [∀ y, Nonempty (E y)] (B : ∀ y : Y, GradedBase (X y) (E y))
    (ε : ∀ y, E y) :
    (boxGradeProdGradedBase B).cover ε = boxGradeProdCover B ε := rfl

/-- When `Y` is finite, `boxGradeProdGradedBase B` preserves local symmetry. -/
theorem isLocallySymmetric_boxGradeProdGradedBase_of_finite {Y : Type*} [Finite Y]
    {X : Y → Type*} [∀ y, TopologicalSpace (X y)] {E : Y → Type*} [∀ y, Nonempty (E y)]
    {B : ∀ y : Y, GradedBase (X y) (E y)} (hB : ∀ y : Y, (B y).IsLocallySymmetric) :
    (boxGradeProdGradedBase B).IsLocallySymmetric := by
  classical
  rw [GradedBase.isLocallySymmetric_iff_forall_exists_nhds]
  intro f ε
  choose U hU_nhds hU_mem using fun y : Y ↦
    (GradedBase.isLocallySymmetric_iff_forall_exists_nhds (B y)).mp (hB y) (f y) (ε y)
  refine ⟨⋂ y : Y, piCoordCylinder y (U y),
    Filter.iInter_mem.mpr fun y ↦ (continuous_apply y).continuousAt (hU_nhds y), ?_⟩
  rintro s ⟨L, O, hO, rfl⟩ ⟨g, hgU, hgs⟩
  exact Set.mem_iInter.mpr fun k ↦
    hU_mem (L.get k) (O k) (hO k)
      ⟨g (L.get k), Set.mem_iInter.mp hgU (L.get k), Set.mem_iInter.mp hgs k⟩

/-- When `Y` is finite, net-approach in `boxGradeProdGradedBase B` coincides with coordinatewise
net-approach. -/
theorem boxGradeProdGradedBase_approaches_iff_of_finite {Y : Type u} [Finite Y]
    {X : Y → Type u} [∀ y, TopologicalSpace (X y)] {E : Y → Type v} [∀ y, Nonempty (E y)]
    (B : ∀ y : Y, GradedBase (X y) (E y)) (u v : DirectedNet (∀ y, X y)) :
    (boxGradeProdGradedBase B).Approaches u v ↔
      ∀ y : Y, (B y).Approaches (u.comp (Function.eval y)) (v.comp (Function.eval y)) := by
  classical
  constructor
  · intro h y εy O
    let ε : ∀ y', E y' := Function.update (fun y' ↦ Classical.arbitrary (E y')) y εy
    let P : GradedBase.HomogeneousSelection (boxGradeProdGradedBase B) ε v :=
      ⟨fun j ↦ piCoordCylinder y (O j), fun j ↦ by
        let O' : ∀ k : Fin ([y] : List Y).length, Set (X ([y].get k)) :=
          fun ⟨k, hk⟩ ↦ match k, hk with | 0, _ => O j
        refine ⟨[y], O', fun ⟨k, hk⟩ ↦ match k, hk with
          | 0, _ => by simpa [ε] using O.mem_cover j, ?_⟩
        ext f; simp only [Set.mem_iInter, mem_piCoordCylinder_iff]
        exact ⟨fun hf ⟨k, hk⟩ ↦ match k, hk with | 0, _ => hf,
          fun hf ↦ hf ⟨0, Nat.zero_lt_succ _⟩⟩,
        fun j ↦ O.mem_toFun j⟩
    obtain ⟨j₀, hj₀⟩ := h ε P
    refine ⟨j₀, fun j hj ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j hj)
    exact DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun i hi ↦ hi₀ i hi⟩
  · intro h
    by_contra hnot
    rw [GradedBase.approaches_iff] at hnot; push Not at hnot
    obtain ⟨ε, P, hP⟩ := hnot
    have hbad : ∀ j₀ : v.index, ∃ (y : Y) (j : v.index), v.rel j j₀ ∧
        ∃ W ∈ (B y).cover (ε y), v.toFun j y ∈ W ∧ ¬ u.EventuallyIn (piCoordCylinder y W) := by
      intro j₀; obtain ⟨j, hjj₀, hnot_ev⟩ := hP j₀; obtain ⟨L, O, hO, hPj⟩ := P.mem_cover j
      have hex_k : ∃ k : Fin L.length, ¬ u.EventuallyIn (piCoordCylinder (L.get k) (O k)) := by
        by_contra hall; push Not at hall
        exact hnot_ev (hPj ▸ eventuallyIn_iInter_fin u _ hall)
      obtain ⟨k, hk⟩ := hex_k
      have hmem : v.toFun j (L.get k) ∈ O k := by
        have hm := P.mem_toFun j; rw [hPj] at hm; exact Set.mem_iInter.mp hm k
      exact ⟨L.get k, j, hjj₀, O k, hO k, hmem, hk⟩
    have hex_y : ∃ y : Y, ∀ j₀ : v.index, ∃ j : v.index, v.rel j j₀ ∧
        ∃ W ∈ (B y).cover (ε y), v.toFun j y ∈ W ∧ ¬ u.EventuallyIn (piCoordCylinder y W) := by
      by_contra hno; push Not at hno; choose jy hjy using hno
      let _ := Fintype.ofFinite Y; let e := Fintype.equivFin Y
      obtain ⟨j₀, hj₀⟩ := exists_forall_rel_of_fin v.directed (fun k ↦ jy (e.symm k))
      obtain ⟨y, j, hjj₀, W, hW, hvW, hnotW⟩ := hbad j₀
      exact hnotW (hjy y j (v.directed.trans hjj₀ (by simpa using hj₀ (e y))) W hW hvW)
    obtain ⟨y, hy⟩ := hex_y
    let pred : v.index → Prop := fun j ↦
      ∃ W ∈ (B y).cover (ε y), v.toFun j y ∈ W ∧ ¬ u.EventuallyIn (piCoordCylinder y W)
    let Q : GradedBase.HomogeneousSelection (B y) (ε y) (v.comp (Function.eval y)) :=
      { toFun := fun j ↦
          if hW : pred j then hW.choose else ((B y).isCover (ε y) (v.toFun j y)).choose
        mem_cover := fun j ↦ by
          by_cases hW : pred j <;> simp only [hW, ↓reduceDIte]
          exacts [hW.choose_spec.1, ((B y).isCover (ε y) (v.toFun j y)).choose_spec.1]
        mem_toFun := fun j ↦ by
          by_cases hW : pred j <;> simp only [hW, ↓reduceDIte]
          exacts [hW.choose_spec.2.1, ((B y).isCover (ε y) (v.toFun j y)).choose_spec.2] }
    obtain ⟨j₀, hj₀⟩ := h y (ε y) Q; obtain ⟨j, hjj₀, hW⟩ := hy j₀
    have hWp : pred j := hW
    have hQj : Q j = hWp.choose := by
      change (if h : pred j then h.choose else _) = _; rw [dite_eq_left hWp]
    have hev := hj₀ j hjj₀; rw [hQj] at hev
    obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp hev
    exact hWp.choose_spec.2.2 (DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun i hi ↦ hi₀ i hi⟩)

/-- Dependent $\mathcal{Z}$-box topology on `∀ y : Y, X y`, generated by tubes `piSetCylinder Z O`
for `Z ∈ 𝔖` and open coordinate sets `O y`. -/
@[expose, instance_reducible]
def piSetBoxTopology {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    (𝔖 : Set (Set Y)) : TopologicalSpace (∀ y, X y) :=
  TopologicalSpace.generateFrom
    {s | ∃ (Z : Set Y) (_ : Z ∈ 𝔖) (O : ∀ y, Set (X y)),
      (∀ y ∈ Z, IsOpen (O y)) ∧ s = piSetCylinder Z O}

/-- For singletons `Set.range Set.singleton`, `piSetBoxTopology` coincides with
`Pi.topologicalSpace`. -/
theorem piSetBoxTopology_singletons_eq_pi {Y : Type*} {X : Y → Type*}
    [∀ y, TopologicalSpace (X y)] :
    piSetBoxTopology (X := X) (Set.range Set.singleton) = Pi.topologicalSpace := by
  let τ := piSetBoxTopology (X := X) (Set.range Set.singleton)
  refine le_antisymm ?_ (le_generateFrom fun s hs ↦ ?_)
  · have hcont : @Continuous (∀ y, X y) (∀ y, X y) τ Pi.topologicalSpace id := by
      refine @continuous_pi _ _ _ τ _ id fun y ↦ continuous_def.mpr fun u hu ↦ ?_
      classical
      let O : ∀ y', Set (X y') := fun y' ↦ if h : y' = y then h ▸ u else Set.univ
      have hmem : piCoordCylinder y u ∈
          {s | ∃ (Z : Set Y) (_ : Z ∈ Set.range Set.singleton) (O : ∀ y', Set (X y')),
            (∀ y' ∈ Z, IsOpen (O y')) ∧ s = piSetCylinder Z O} := by
        refine ⟨{y}, ⟨y, rfl⟩, O, fun y' hy' ↦ ?_, by ext f; simp [O]⟩
        obtain rfl := Set.mem_singleton_iff.mp hy'; simpa [O] using hu
      exact TopologicalSpace.isOpen_generateFrom_of_mem hmem
    exact continuous_id_iff_le.mp hcont
  · obtain ⟨_, ⟨y, rfl⟩, O, hO, rfl⟩ := hs
    rw [show piSetCylinder (Set.singleton y) O = piCoordCylinder y (O y) from
      piSetCylinder_singleton y O]
    exact isOpen_piCoordCylinder y (hO y (Set.mem_singleton y))

/-- Dependent $\mathcal{Z}$-box product graded base on
`WithTopology (∀ y, X y) (piSetBoxTopology 𝔖)` when each `B y` is a basis. -/
@[expose] def piSetBoxGradedBase {Y : Type*} {X : Y → Type*} [∀ y, TopologicalSpace (X y)]
    {E : Y → Type*} [∀ y, Nonempty (E y)] (𝔖 : Set (Set Y))
    {B : ∀ y : Y, GradedBase (X y) (E y)} (hB : ∀ y, (B y).IsBasis) :
    GradedBase (WithTopology (∀ y, X y) (piSetBoxTopology (X := X) 𝔖)) (∀ y, E y) where
  cover ε :=
    {s | ∃ F : Set (Set (WithTopology (∀ y, X y) (piSetBoxTopology (X := X) 𝔖))),
      F.Finite ∧
      (∀ t ∈ F, ∃ (Z : Set Y) (_ : Z ∈ 𝔖) (O : ∀ y, Set (X y)),
        (∀ y ∈ Z, O y ∈ (B y).cover (ε y)) ∧
        t = WithTopology.ofTopology ⁻¹' piSetCylinder Z O) ∧
      s = ⋂₀ F}
  isOpen_mem ε _ := by
    rintro ⟨F, hF_fin, hF_sub, rfl⟩
    refine hF_fin.isOpen_sInter fun t ht ↦ ?_
    obtain ⟨Z, hZ, O, hO, rfl⟩ := hF_sub t ht
    rw [WithTopology.isOpen_iff]
    exact TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨Z, hZ, O, fun y hy ↦ (B y).isOpen_mem (ε y) (O y) (hO y hy), rfl⟩
  isCover _ _ := ⟨Set.univ, ⟨∅, Set.finite_empty, fun _ h ↦ False.elim h, Set.sInter_empty.symm⟩,
    trivial⟩
  isSubbasis := by
    classical
    let W := WithTopology (∀ y, X y) (piSetBoxTopology (X := X) 𝔖)
    let C : (∀ y, E y) → Set (Set W) := fun ε ↦
      {s | ∃ F : Set (Set W), F.Finite ∧
        (∀ t ∈ F, ∃ (Z : Set Y) (_ : Z ∈ 𝔖) (O : ∀ y, Set (X y)),
          (∀ y ∈ Z, O y ∈ (B y).cover (ε y)) ∧
          t = WithTopology.ofTopology ⁻¹' piSetCylinder Z O) ∧ s = ⋂₀ F}
    refine le_antisymm ?_ (le_generateFrom fun s hs ↦ ?_)
    · intro U hU; rw [WithTopology.isOpen_iff] at hU
      let τgen : TopologicalSpace W := TopologicalSpace.generateFrom (⋃ ε, C ε)
      have hgen : ∀ V : Set (∀ y, X y),
          @IsOpen (∀ y, X y) (piSetBoxTopology (X := X) 𝔖) V →
          @IsOpen W τgen (WithTopology.ofTopology ⁻¹' V) := fun V hV ↦ by
        induction hV with
        | basic v hv =>
          obtain ⟨Z, hZ, O, hO, rfl⟩ := hv
          rw [@isOpen_iff_forall_mem_open W τgen]; intro x hx
          choose εZ UZ hUZ_cov hUZ_mem hUZ_sub using fun y : Z ↦
            (hB y.1).exists_subset_mem_cover (hO y.1 y.2) (hx y.1 y.2)
          let ε : ∀ y, E y := fun y ↦ if hy : y ∈ Z then εZ ⟨y, hy⟩ else Classical.arbitrary (E y)
          let O' : ∀ y, Set (X y) := fun y ↦
            if hy : y ∈ Z then UZ ⟨y, hy⟩
            else ((B y).isCover (ε y) (WithTopology.ofTopology x y)).choose
          let t : Set W := WithTopology.ofTopology ⁻¹' piSetCylinder Z O'
          have ht_mem : t ∈ C ε := ⟨{t}, Set.finite_singleton t, fun t' ht' ↦ by
            rw [Set.mem_singleton_iff.mp ht']
            exact ⟨Z, hZ, O', fun y hy ↦ by simpa [O', ε, hy] using hUZ_cov ⟨y, hy⟩, rfl⟩,
            (Set.sInter_singleton t).symm⟩
          refine ⟨t, fun z hz y hy ↦ hUZ_sub ⟨y, hy⟩ (by simpa [t, O', hy] using hz y hy),
            TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_iUnion.mpr ⟨ε, ht_mem⟩),
            fun y hy ↦ by simpa [t, O', hy] using hUZ_mem ⟨y, hy⟩⟩
        | univ => exact @isOpen_univ W τgen
        | inter _ _ _ _ ih₁ ih₂ => exact @IsOpen.inter W τgen _ _ ih₁ ih₂
        | sUnion _ _ ih =>
          rw [Set.preimage_sUnion]
          exact @isOpen_iUnion W (Set (∀ y, X y)) τgen _ fun v ↦
            @isOpen_iUnion W _ τgen _ fun hv ↦ ih v hv
      exact hgen _ hU
    · obtain ⟨ε, F, hF_fin, hF_sub, rfl⟩ := Set.mem_iUnion.mp hs
      refine hF_fin.isOpen_sInter fun t ht ↦ ?_
      obtain ⟨Z, hZ, O, hO, rfl⟩ := hF_sub t ht; rw [WithTopology.isOpen_iff]
      exact TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨Z, hZ, O, fun y hy ↦ (B y).isOpen_mem (ε y) (O y) (hO y hy), rfl⟩

/-- Discrete singleton partition graded base `{{false}, {true}}` on `Bool`. -/
@[expose] def discreteBoolGradedBase : GradedBase Bool Unit :=
  GradedBase.ofBasis (fun _ ↦ {({false} : Set Bool), ({true} : Set Bool)})
    (fun _ _ _ ↦ isOpen_discrete _)
    (fun _ b ↦ by cases b <;> [exact ⟨{false}, Or.inl rfl, rfl⟩; exact ⟨{true}, Or.inr rfl, rfl⟩])
    (fun b _ hb _ ↦ by
      cases b
      · exact ⟨(), {false}, Or.inl rfl, rfl, Set.singleton_subset_iff.mpr hb⟩
      · exact ⟨(), {true}, Or.inr rfl, rfl, Set.singleton_subset_iff.mpr hb⟩)

/-- `discreteBoolGradedBase` is a partition base. -/
theorem isPartitionBase_discreteBoolGradedBase : discreteBoolGradedBase.IsPartitionBase := by
  rintro _ s₁ s₂ b (rfl | rfl) (rfl | rfl) hb₁ hb₂ <;> simp_all

/-- Infinite-product counterexample for `boxGradeProdGradedBase`: on `ℕ → Bool` with discrete
partition base factors `discreteBoolGradedBase`, `g_k(n) = decide (n = k)` converges to
`f₀ = fun _ ↦ false` and `const f₀` approaches `ofSeq g` coordinatewise, yet `const f₀` fails to
approach `ofSeq g` in `boxGradeProdGradedBase`. -/
theorem exists_pointwise_approaches_not_boxGradeProdGradedBase_approaches :
    let f₀ : ℕ → Bool := fun _ ↦ false
    let g : ℕ → (ℕ → Bool) := fun k n ↦ decide (n = k)
    (DirectedNet.ofSeq g).Tendsto f₀ ∧
      (∀ n : ℕ, discreteBoolGradedBase.Approaches
        ((DirectedNet.const (ℕ → Bool) f₀).comp (Function.eval n))
        ((DirectedNet.ofSeq g).comp (Function.eval n))) ∧
      ¬ (boxGradeProdGradedBase (fun _ : ℕ ↦ discreteBoolGradedBase)).Approaches
        (DirectedNet.const (ℕ → Bool) f₀) (DirectedNet.ofSeq g) := by
  intro f₀ g; refine ⟨?_, fun n _ O ↦ ?_, fun happ ↦ ?_⟩
  · rw [DirectedNet.tendsto_ofSeq_iff, tendsto_pi_nhds]; intro n
    refine tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨n + 1, fun k hk ↦ ?_⟩)
    change decide (n = k) = false; rw [decide_eq_false_iff_not]; omega
  · refine ⟨ULift.up (n + 1), fun j hj ↦ ?_⟩
    have hgj : g j.down n = false := by
      change decide (n = j.down) = false; rw [decide_eq_false_iff_not]
      have hj' : j.down ≥ n + 1 := hj; omega
    have hmem : false ∈ O j := hgj ▸ O.mem_toFun j
    exact DirectedNet.eventuallyIn_iff_forall.mpr ⟨PUnit.unit, fun _ _ ↦ hmem⟩
  · let ε : ℕ → Unit := fun _ ↦ ()
    let P : GradedBase.HomogeneousSelection
        (boxGradeProdGradedBase (fun _ : ℕ ↦ discreteBoolGradedBase)) ε (DirectedNet.ofSeq g) :=
      { toFun := fun j ↦ piCoordCylinder j.down {true}
        mem_cover := fun j ↦ ⟨[j.down], fun _ ↦ {true},
          fun k ↦ by fin_cases k; exact Or.inr rfl, by ext h; simp [piCoordCylinder_def]⟩
        mem_toFun := fun j ↦ by change decide (j.down = j.down) ∈ ({true} : Set Bool); simp }
    obtain ⟨j₀, hj₀⟩ := happ ε P
    obtain ⟨_, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j₀ (Nat.le_refl j₀.down))
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp (hi₀ PUnit.unit trivial :
      f₀ j₀.down ∈ ({true} : Set Bool)))

/-- On `ℕ → Bool` with `discreteBoolGradedBase`, `boxGradeProdGradedBase` is not locally
symmetric. -/
theorem not_isLocallySymmetric_boxGradeProdGradedBase_cantor :
    ¬ (boxGradeProdGradedBase (fun _ : ℕ ↦ discreteBoolGradedBase)).IsLocallySymmetric := by
  intro hsym
  obtain ⟨htend, _, hnot_app⟩ := exists_pointwise_approaches_not_boxGradeProdGradedBase_approaches
  exact hnot_app (hsym (fun _ ↦ false)
    ((GradedBase.approaches_const_iff_tendsto _ _ _).mpr htend))

end BoxGradedProductSpaces

/-! ### Product $u$-structures and product $u$-spaces -/

section ProductUStructures

/-- The product $u$-structure on `∀ y : Y, X y` with target `∀ y : Y, Z y`. -/
@[expose] def prodUStructure {Y : Type*} {X : Y → Type*} {Z : Y → Type*}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (Z y)]
    (U : ∀ y : Y, UStructure (X y) (Z y)) :
    UStructure (∀ y, X y) (∀ y, Z y) where
  u p y := (U y).u (p.1 y, p.2 y)
  continuous_u := continuous_pi fun y ↦
    (U y).continuous_u.comp
      (((continuous_apply y).comp continuous_fst).prodMk
        ((continuous_apply y).comp continuous_snd))

theorem prodUStructure_def {Y : Type*} {X : Y → Type*} {Z : Y → Type*}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (Z y)]
    (U : ∀ y : Y, UStructure (X y) (Z y)) :
    (prodUStructure U).u = fun p y ↦ (U y).u (p.1 y, p.2 y) := rfl

@[simp, grind =]
theorem prodUStructure_u_apply {Y : Type*} {X : Y → Type*} {Z : Y → Type*}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (Z y)]
    (U : ∀ y : Y, UStructure (X y) (Z y)) (p : (∀ y, X y) × (∀ y, X y)) (y : Y) :
    (prodUStructure U).u p y = (U y).u (p.1 y, p.2 y) := rfl

/-- The desired collection $\mathcal{E}_{\prod_y Z_y}$ of finite cylinders
`{z : ∀ y, Z y | ∀ y : F, z y.1 ∈ ε y}` with `F : Finset Y` and `ε y ∈ ℰ y.1`. -/
@[expose] def prodDesiredOpenFamily {Y : Type*} {Z : Y → Type*}
    (ℰ : ∀ y : Y, Set (Set (Z y))) : Set (Set (∀ y, Z y)) :=
  {s | ∃ (F : Finset Y) (ε : ∀ y : F, Set (Z y)),
    (∀ y : F, ε y ∈ ℰ y.1) ∧ s = {z | ∀ y : F, z y.1 ∈ ε y}}

theorem prodDesiredOpenFamily_def {Y : Type*} {Z : Y → Type*}
    (ℰ : ∀ y : Y, Set (Set (Z y))) :
    prodDesiredOpenFamily ℰ =
      {s | ∃ (F : Finset Y) (ε : ∀ y : F, Set (Z y)),
        (∀ y : F, ε y ∈ ℰ y.1) ∧ s = {z | ∀ y : F, z y.1 ∈ ε y}} := rfl

@[simp, grind =]
theorem mem_prodDesiredOpenFamily_iff {Y : Type*} {Z : Y → Type*}
    {ℰ : ∀ y : Y, Set (Set (Z y))} {s : Set (∀ y, Z y)} :
    s ∈ prodDesiredOpenFamily ℰ ↔
      ∃ (F : Finset Y) (ε : ∀ y : F, Set (Z y)),
        (∀ y : F, ε y ∈ ℰ y.1) ∧ s = {z | ∀ y : F, z y.1 ∈ ε y} := Iff.rfl

/-- `Set.univ` belongs to `prodDesiredOpenFamily ℰ`. -/
theorem univ_mem_prodDesiredOpenFamily {Y : Type*} {Z : Y → Type*}
    (ℰ : ∀ y : Y, Set (Set (Z y))) : Set.univ ∈ prodDesiredOpenFamily ℰ :=
  ⟨∅, fun y ↦ False.elim (Finset.notMem_empty y.1 y.2),
    fun y ↦ False.elim (Finset.notMem_empty y.1 y.2), by ext z; simp⟩

/-- `prodDesiredOpenFamily ℰ` is always nonempty. -/
theorem prodDesiredOpenFamily_nonempty {Y : Type*} {Z : Y → Type*}
    (ℰ : ∀ y : Y, Set (Set (Z y))) : (prodDesiredOpenFamily ℰ).Nonempty :=
  ⟨Set.univ, univ_mem_prodDesiredOpenFamily ℰ⟩

/-- When every `ℰ y` is closed under binary intersections, `prodDesiredOpenFamily ℰ` is closed
under binary intersections. -/
theorem prodDesiredOpenFamily_inter {Y : Type*} {Z : Y → Type*}
    {ℰ : ∀ y : Y, Set (Set (Z y))}
    (hinter : ∀ y : Y, ∀ ε₁ ∈ ℰ y, ∀ ε₂ ∈ ℰ y, ε₁ ∩ ε₂ ∈ ℰ y) :
    ∀ s₁ ∈ prodDesiredOpenFamily ℰ, ∀ s₂ ∈ prodDesiredOpenFamily ℰ,
      s₁ ∩ s₂ ∈ prodDesiredOpenFamily ℰ := by
  classical
  rintro _ ⟨F₁, ε₁, hε₁, rfl⟩ _ ⟨F₂, ε₂, hε₂, rfl⟩
  let ε : ∀ y : ↥(F₁ ∪ F₂), Set (Z y.1) := fun y ↦
    if hy₁ : y.1 ∈ F₁ then
      if hy₂ : y.1 ∈ F₂ then ε₁ ⟨y.1, hy₁⟩ ∩ ε₂ ⟨y.1, hy₂⟩ else ε₁ ⟨y.1, hy₁⟩
    else
      ε₂ ⟨y.1, (Finset.mem_union.mp y.2).resolve_left hy₁⟩
  refine ⟨F₁ ∪ F₂, ε, fun y ↦ ?_, ?_⟩
  · dsimp only [ε]; split_ifs with hy₁ hy₂
    · exact hinter y.1 _ (hε₁ ⟨y.1, hy₁⟩) _ (hε₂ ⟨y.1, hy₂⟩)
    · exact hε₁ ⟨y.1, hy₁⟩
    · exact hε₂ ⟨y.1, (Finset.mem_union.mp y.2).resolve_left hy₁⟩
  · ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hz₁, hz₂⟩ y ↦ ?_, fun hz ↦ ⟨fun y ↦ ?_, fun y ↦ ?_⟩⟩
    · dsimp only [ε]; split_ifs with hy₁ hy₂
      · exact ⟨hz₁ ⟨y.1, hy₁⟩, hz₂ ⟨y.1, hy₂⟩⟩
      · exact hz₁ ⟨y.1, hy₁⟩
      · exact hz₂ ⟨y.1, (Finset.mem_union.mp y.2).resolve_left hy₁⟩
    · have hy := hz ⟨y.1, Finset.mem_union_left F₂ y.2⟩
      dsimp only [ε] at hy; rw [dite_eq_left y.2] at hy
      split_ifs at hy; exacts [hy.1, hy]
    · have hy := hz ⟨y.1, Finset.mem_union_right F₁ y.2⟩
      dsimp only [ε] at hy
      by_cases hy₁ : y.1 ∈ F₁
      · rw [dite_eq_left hy₁, dite_eq_left y.2] at hy; exact hy.2
      · rw [dite_eq_right hy₁] at hy
        have hsub : (⟨y.1, (Finset.mem_union.mp (Finset.mem_union_right F₁ y.2)).resolve_left
            hy₁⟩ : ↥F₂) = y := Subtype.ext rfl
        simpa [hsub] using hy

/-- When every `ℰ y` consists of open sets, every member of `prodDesiredOpenFamily ℰ` is open. -/
theorem isOpen_of_mem_prodDesiredOpenFamily {Y : Type*} {Z : Y → Type*}
    [∀ y, TopologicalSpace (Z y)] {ℰ : ∀ y : Y, Set (Set (Z y))}
    (hopen : ∀ y : Y, ∀ ε ∈ ℰ y, IsOpen ε) :
    ∀ s ∈ prodDesiredOpenFamily ℰ, IsOpen s := by
  rintro _ ⟨F, ε, hε, rfl⟩
  have heq : {z : ∀ y, Z y | ∀ y : F, z y.1 ∈ ε y} =
      ⋂ y : F, piCoordCylinder y.1 (ε y) := by ext z; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun y ↦ isOpen_piCoordCylinder y.1 (hopen y.1 (ε y) (hε y))

/-- When every `ℰ y` is nonempty, `prodDesiredOpenFamily ℰ` coincides with `{piFinCylinder F ε}`
for full families `ε : ∀ y, Set (Z y)` with `∀ y, ε y ∈ ℰ y`. -/
theorem mem_prodDesiredOpenFamily_iff_piFinCylinder {Y : Type*} {Z : Y → Type*}
    {ℰ : ∀ y : Y, Set (Set (Z y))} (hne : ∀ y : Y, (ℰ y).Nonempty) (s : Set (∀ y, Z y)) :
    s ∈ prodDesiredOpenFamily ℰ ↔
      ∃ (F : Finset Y) (ε : ∀ y, Set (Z y)), (∀ y : Y, ε y ∈ ℰ y) ∧ s = piFinCylinder F ε := by
  classical
  constructor
  · rintro ⟨F, ε, hε, rfl⟩
    let ε' : ∀ y : Y, Set (Z y) := fun y ↦ if hy : y ∈ F then ε ⟨y, hy⟩ else (hne y).some
    refine ⟨F, ε', fun y ↦ ?_, ?_⟩
    · dsimp only [ε']; split_ifs with hy
      · exact hε ⟨y, hy⟩
      · exact (hne y).some_mem
    · ext z; simp only [Set.mem_ofPred_eq, mem_piFinCylinder_iff]
      exact ⟨fun hz y hy ↦ by simpa [ε', hy] using hz ⟨y, hy⟩,
        fun hz ⟨y, hy⟩ ↦ by simpa [ε', hy] using hz y hy⟩
  · rintro ⟨F, ε, hε, rfl⟩
    exact ⟨F, fun y ↦ ε y.1, fun y ↦ hε y.1, by ext z; simp [piFinCylinder_def]⟩

@[simp]
theorem uBall_prodUStructure_piCoordCylinder {Y : Type*} {X : Y → Type*} {Z : Y → Type*}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (Z y)]
    (U : ∀ y : Y, UStructure (X y) (Z y)) (y : Y) (εy : Set (Z y)) (x : ∀ y, X y) :
    (prodUStructure U).uBall (piCoordCylinder y εy) x =
      piCoordCylinder y ((U y).uBall εy (x y)) := rfl

@[simp]
theorem uBall_prodUStructure_piFinCylinder {Y : Type*} {X : Y → Type*} {Z : Y → Type*}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (Z y)]
    (U : ∀ y : Y, UStructure (X y) (Z y)) (F : Finset Y) (ε : ∀ y, Set (Z y)) (x : ∀ y, X y) :
    (prodUStructure U).uBall (piFinCylinder F ε) x =
      piFinCylinder F (fun y ↦ (U y).uBall (ε y) (x y)) := rfl

/-- Finite-cylinder product $u$-ball identity as an intersection of coordinate product
$u$-balls. -/
theorem uBall_prodUStructure_piFinCylinder_eq_biInter_uBall {Y : Type*} {X : Y → Type*}
    {Z : Y → Type*} [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (Z y)]
    (U : ∀ y : Y, UStructure (X y) (Z y)) (F : Finset Y) (ε : ∀ y, Set (Z y)) (x : ∀ y, X y) :
    (prodUStructure U).uBall (piFinCylinder F ε) x =
      ⋂ y ∈ F, (prodUStructure U).uBall (piCoordCylinder y (ε y)) x := by
  ext x'; simp [piFinCylinder_def]

/-- Finite-cylinder product $u$-ball identity as an intersection of coordinate cylinders. -/
theorem uBall_prodUStructure_piFinCylinder_eq_biInter_piCoordCylinder {Y : Type*} {X : Y → Type*}
    {Z : Y → Type*} [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (Z y)]
    (U : ∀ y : Y, UStructure (X y) (Z y)) (F : Finset Y) (ε : ∀ y, Set (Z y)) (x : ∀ y, X y) :
    (prodUStructure U).uBall (piFinCylinder F ε) x =
      ⋂ y ∈ F, piCoordCylinder y ((U y).uBall (ε y) (x y)) := by
  rw [uBall_prodUStructure_piFinCylinder, piFinCylinder_eq_biInter]

/-- Subtype-indexed finite-cylinder product $u$-ball identity matching `prodDesiredOpenFamily`. -/
theorem uBall_prodUStructure_subCylinder_eq_iInter {Y : Type*} {X : Y → Type*} {Z : Y → Type*}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (Z y)]
    (U : ∀ y : Y, UStructure (X y) (Z y)) (F : Finset Y) (ε : ∀ y : F, Set (Z y.1))
    (x : ∀ y, X y) :
    (prodUStructure U).uBall {z : ∀ y, Z y | ∀ y : F, z y.1 ∈ ε y} x =
      ⋂ y : F, piCoordCylinder y.1 ((U y.1).uBall (ε y) (x y.1)) := by
  ext x'; simp

/-- Sharp product $u$-space theorem: if each `(X y, U y)` is a $u$-space whose `ℰ y`-balls are
neighborhoods of their centers, then `(∀ y, X y, prodUStructure U)` is a $u$-space for
`prodDesiredOpenFamily ℰ`. -/
theorem isUSpace_prodUStructure_of_uBall_mem_nhds {Y : Type*} {X : Y → Type*} {Z : Y → Type*}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (Z y)]
    {U : ∀ y : Y, UStructure (X y) (Z y)} {ℰ : ∀ y : Y, Set (Set (Z y))}
    (hne : ∀ y, (ℰ y).Nonempty) (hinter : ∀ y, ∀ ε₁ ∈ ℰ y, ∀ ε₂ ∈ ℰ y, ε₁ ∩ ε₂ ∈ ℰ y)
    (hU : ∀ y : Y, (U y).IsUSpace (ℰ y) (hne y) (hinter y))
    (hnhds : ∀ (y : Y), ∀ ε ∈ ℰ y, ∀ a : X y, (U y).uBall ε a ∈ 𝓝 a) :
    (prodUStructure U).IsUSpace (prodDesiredOpenFamily ℰ)
      (prodDesiredOpenFamily_nonempty ℰ) (prodDesiredOpenFamily_inter hinter) := by
  classical
  rw [UStructure.isUSpace_iff_isOpen]; intro O; constructor
  · intro hO x hx
    obtain ⟨F, V, hV_open_mem, hFV_sub⟩ := isOpen_pi_iff.mp hO x hx
    have hex_ε : ∀ y : F, ∃ εy ∈ ℰ y.1, (U y.1).uBall εy (x y.1) ⊆ V y.1 := fun y ↦
      ((UStructure.isUSpace_iff_isOpen.mp (hU y.1) (V y.1)).mp (hV_open_mem y.1 y.2).1)
        (x y.1) (hV_open_mem y.1 y.2).2
    choose ε hε_mem hε_sub using hex_ε
    refine ⟨{z | ∀ y : F, z y.1 ∈ ε y}, ⟨F, ε, hε_mem, rfl⟩, fun x' hx' ↦ hFV_sub fun y hy ↦ ?_⟩
    exact hε_sub ⟨y, hy⟩ (hx' ⟨y, hy⟩)
  · intro hO; rw [isOpen_iff_mem_nhds]; intro x hx
    obtain ⟨_, ⟨F, ε, hε, rfl⟩, hsub⟩ := hO x hx
    rw [uBall_prodUStructure_subCylinder_eq_iInter] at hsub
    refine Filter.mem_of_superset ?_ hsub
    exact Filter.iInter_mem.mpr fun y ↦
      (continuous_apply y.1).continuousAt (hnhds y.1 (ε y) (hε y) (x y.1))

/-- Product $u$-space theorem for open desired collections containing diagonal values
`(U y).u (a, a)`. -/
theorem isUSpace_prodUStructure {Y : Type*} {X : Y → Type*} {Z : Y → Type*}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (Z y)]
    {U : ∀ y : Y, UStructure (X y) (Z y)} {ℰ : ∀ y : Y, Set (Set (Z y))}
    (hne : ∀ y, (ℰ y).Nonempty) (hinter : ∀ y, ∀ ε₁ ∈ ℰ y, ∀ ε₂ ∈ ℰ y, ε₁ ∩ ε₂ ∈ ℰ y)
    (hU : ∀ y : Y, (U y).IsUSpace (ℰ y) (hne y) (hinter y))
    (hopen : ∀ y, ∀ ε ∈ ℰ y, IsOpen ε)
    (hdiag : ∀ y, ∀ ε ∈ ℰ y, ∀ a : X y, (U y).u (a, a) ∈ ε) :
    (prodUStructure U).IsUSpace (prodDesiredOpenFamily ℰ)
      (prodDesiredOpenFamily_nonempty ℰ) (prodDesiredOpenFamily_inter hinter) :=
  isUSpace_prodUStructure_of_uBall_mem_nhds hne hinter hU fun y ε hε a ↦
    ((hopen y ε hε).preimage
      ((U y).continuous_u.comp (continuous_const.prodMk continuous_id))).mem_nhds (hdiag y ε hε a)

/-- Uniform-space specialization of `isUSpace_prodUStructure_of_uBall_mem_nhds` for full
entourage families `uniformEntourageSets`. -/
theorem isUSpace_prodUStructure_uniform {Y : Type*} (X : Y → Type*) [∀ y, UniformSpace (X y)] :
    (prodUStructure (fun y ↦ uniformUStructure (X y))).IsUSpace
      (prodDesiredOpenFamily (fun y ↦ uniformEntourageSets (X y)))
      (prodDesiredOpenFamily_nonempty _)
      (prodDesiredOpenFamily_inter fun y ↦ uniformEntourageSets_inter (X y)) :=
  isUSpace_prodUStructure_of_uBall_mem_nhds
    (fun y ↦ uniformEntourageSets_nonempty (X y)) (fun y ↦ uniformEntourageSets_inter (X y))
    (fun y ↦ isUSpace_uniformUStructure (X y)) fun y _ hV a ↦ by
      rw [UniformSpace.nhds_eq_comap_uniformity]; exact Filter.preimage_mem_comap hV

/-- Uniform-space specialization of `isUSpace_prodUStructure` for open entourage families
`uniformOpenEntourageSets`. -/
theorem isUSpace_prodUStructure_uniform_open {Y : Type*} (X : Y → Type*)
    [∀ y, UniformSpace (X y)] :
    (prodUStructure (fun y ↦ uniformUStructure (X y))).IsUSpace
      (prodDesiredOpenFamily (fun y ↦ uniformOpenEntourageSets (X y)))
      (prodDesiredOpenFamily_nonempty _)
      (prodDesiredOpenFamily_inter fun y ↦ uniformOpenEntourageSets_inter (X y)) :=
  isUSpace_prodUStructure
    (fun y ↦ uniformOpenEntourageSets_nonempty (X y))
    (fun y ↦ uniformOpenEntourageSets_inter (X y))
    (fun y ↦ isUSpace_uniformUStructure_open (X y))
    (fun _ _ hV ↦ hV.2) fun _ _ hV _ ↦ refl_mem_uniformity hV.1

/-- A net in `∀ y : Y, X y` is $u$-Cauchy for `prodUStructure U` iff each coordinate net is
$u$-Cauchy for `U y`. -/
theorem isUCauchy_prodUStructure_iff {Y : Type u} {X : Y → Type u} {Z : Y → Type v}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (Z y)]
    (U : ∀ y : Y, UStructure (X y) (Z y)) (s : DirectedNet (∀ y, X y)) :
    (prodUStructure U).IsUCauchy s ↔ ∀ y : Y, (U y).IsUCauchy (s.comp (Function.eval y)) := by
  classical
  constructor
  · rintro ⟨x, hx⟩ y; refine ⟨x y, ?_⟩; rw [isNetTendsto_iff] at hx ⊢; intro W hW
    obtain ⟨p₀, hp₀⟩ := hx ((Function.eval y) ⁻¹' W) ((continuous_apply y).continuousAt hW)
    exact ⟨p₀, fun p hp ↦ hp₀ p hp⟩
  · intro h; choose x hx using h; refine ⟨x, ?_⟩
    have hdir : IsDirectedRel (s.biNet s).rel := (s.biNet s).directed
    rw [isNetTendsto_iff_netFilter_le hdir, nhds_pi, Filter.le_pi]
    intro y
    have hdiry : IsDirectedRel ((s.comp (Function.eval y)).biNet
      (s.comp (Function.eval y))).rel := ((s.comp (Function.eval y)).biNet
      (s.comp (Function.eval y))).directed
    have hy := (isNetTendsto_iff_netFilter_le hdiry).mp (hx y)
    intro W hW
    obtain ⟨p₀, hp₀⟩ := (_root_.mem_netFilter_iff hdiry).mp (hy hW)
    rw [Filter.mem_map, _root_.mem_netFilter_iff hdir]
    exact ⟨p₀, fun p hp ↦ hp₀ p hp⟩

/-- Unconditional product $u$-completeness: a product of $u$-complete spaces is $u$-complete. -/
theorem isUComplete_prodUStructure_of_forall {Y : Type u} {X : Y → Type u} {Z : Y → Type v}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (Z y)]
    {U : ∀ y : Y, UStructure (X y) (Z y)} (h : ∀ y : Y, (U y).IsUComplete) :
    (prodUStructure U).IsUComplete := by
  classical
  intro s hs
  have hcoord := (isUCauchy_prodUStructure_iff U s).mp hs
  choose x hx using fun y ↦ h y (s.comp (Function.eval y)) (hcoord y)
  refine ⟨x, DirectedNet.tendsto_iff_netFilter_le.mpr ?_⟩
  rw [nhds_pi, Filter.le_pi]
  intro y
  have hy := DirectedNet.tendsto_iff_netFilter_le.mp (hx y)
  rwa [DirectedNet.netFilter_comp, Filter.map_le_iff_le_comap, ← Filter.tendsto_iff_comap] at hy

private lemma comp_update_eval_self {Y : Type u} [DecidableEq Y] {X : Y → Type u}
    (x₀ : ∀ y, X y) (y₀ : Y) (w : DirectedNet (X y₀)) :
    (w.comp (Function.update x₀ y₀)).comp (Function.eval y₀) = w := by
  rw [DirectedNet.comp_comp]
  have hId : Function.eval y₀ ∘ Function.update x₀ y₀ = id := funext fun a ↦
    Function.update_self y₀ a x₀
  rw [hId]; cases w; rfl

/-- For nonempty factors, `prodUStructure U` is $u$-complete iff each `U y` is $u$-complete. -/
theorem isUComplete_prodUStructure_iff {Y : Type u} {X : Y → Type u} {Z : Y → Type v}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (Z y)] [hX : ∀ y, Nonempty (X y)]
    (U : ∀ y : Y, UStructure (X y) (Z y)) :
    (prodUStructure U).IsUComplete ↔ ∀ y : Y, (U y).IsUComplete := by
  classical
  refine ⟨fun hComp y₀ w hw ↦ ?_, isUComplete_prodUStructure_of_forall⟩
  let x₀ : ∀ y, X y := fun y ↦ (hX y).some
  let s : DirectedNet (∀ y, X y) := w.comp (Function.update x₀ y₀)
  have hs_cauchy : (prodUStructure U).IsUCauchy s := by
    rw [isUCauchy_prodUStructure_iff]; intro y; by_cases hy : y = y₀
    · subst hy; rwa [comp_update_eval_self]
    · refine UStructure.IsUCauchy.of_tendsto (U y) (x := x₀ y) ?_
      refine DirectedNet.tendsto_iff.mpr fun V hV ↦ ⟨w.directed.nonempty.some, fun i _ ↦ ?_⟩
      change Function.update x₀ y₀ (w.toFun i) y ∈ V; rw [Function.update_of_ne hy]
      exact mem_of_mem_nhds hV
  obtain ⟨f, hf⟩ := hComp s hs_cauchy
  have hfy₀ : (s.comp (Function.eval y₀)).Tendsto (f y₀) := hf.comp (continuous_apply y₀)
  exact ⟨f y₀, (comp_update_eval_self x₀ y₀ w) ▸ hfy₀⟩

end ProductUStructures

/-! ### Pointwise net-approach, Cauchyness, completeness, completions, and precompactness -/

section PointwiseCompletenessAndPrecompactness

/-- Pointwise net-approach equivalence: for any family `B` of graded base spaces, `u` approaches
`v` in `prodGradedBase B` iff `u(y)` approaches `v(y)` in `B y` for every `y : Y`. -/
theorem prodGradedBase_approaches_iff {Y : Type u} {X : Y → Type u}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type v} (B : ∀ y : Y, GradedBase (X y) (E y))
    (u v : DirectedNet (∀ y, X y)) :
    (prodGradedBase B).Approaches u v ↔
      ∀ y : Y, (B y).Approaches (u.comp (Function.eval y)) (v.comp (Function.eval y)) := by
  classical
  constructor
  · intro h y ε O
    let P : GradedBase.HomogeneousSelection (prodGradedBase B) [⟨y, ε⟩] v :=
      ⟨fun j ↦ piCoordCylinder y (O j),
        fun j ↦ piCoordCylinder_mem_prodGradedBaseCover_singleton B y ε (O.mem_cover j),
        fun j ↦ O.mem_toFun j⟩
    obtain ⟨j₀, hj₀⟩ := h [⟨y, ε⟩] P
    refine ⟨j₀, fun j hj ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j hj)
    exact DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun i hi ↦ hi₀ i hi⟩
  · intro h L P
    choose O hO_cov hP_eq using fun j : v.index ↦ P.mem_cover j
    have hmem : ∀ (j : v.index) (k : Fin L.length), v.toFun j (L.get k).1 ∈ O j k := fun j k ↦ by
      have hm := P.mem_toFun j; rw [hP_eq j] at hm; exact Set.mem_iInter.mp hm k
    choose jk hjk using fun k : Fin L.length ↦
      h (L.get k).1 (L.get k).2 ⟨fun j ↦ O j k, fun j ↦ hO_cov j k, fun j ↦ hmem j k⟩
    obtain ⟨j₀, hj₀⟩ := exists_forall_rel_of_fin v.directed jk
    refine ⟨j₀, fun j hj ↦ ?_⟩; rw [hP_eq j]
    refine eventuallyIn_iInter_fin u _ fun k ↦ ?_
    obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp
      (hjk k j (v.directed.trans hj (hj₀ k)))
    exact DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun i hi ↦ hi₀ i hi⟩

/-- Constant-fiber specialization of `prodGradedBase_approaches_iff` to `funGradedBase Y B`. -/
theorem funGradedBase_approaches_iff {Y : Type u} {X : Type u} [TopologicalSpace X]
    {E : Type v} (B : GradedBase X E) (u v : DirectedNet (Y → X)) :
    (funGradedBase Y B).Approaches u v ↔
      ∀ y : Y, B.Approaches (u.comp (Function.eval y)) (v.comp (Function.eval y)) :=
  prodGradedBase_approaches_iff (fun _ : Y ↦ B) u v

/-- Every coordinate evaluation `Function.eval y` is uniform from `prodGradedBase B` to `B y`. -/
theorem isUniformMap_eval_prodGradedBase {Y : Type u} {X : Y → Type u}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type v} (B : ∀ y : Y, GradedBase (X y) (E y))
    (y : Y) :
    (prodGradedBase B).IsUniformMap (B y) (Function.eval y) :=
  fun _ _ huv ↦ (prodGradedBase_approaches_iff B _ _).mp huv y

/-- Mutual net-approach (`ApproachEquiv`) in `prodGradedBase B` holds coordinatewise. -/
theorem prodGradedBase_approachEquiv_iff {Y : Type u} {X : Y → Type u}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type v} (B : ∀ y : Y, GradedBase (X y) (E y))
    (u v : DirectedNet (∀ y, X y)) :
    (prodGradedBase B).ApproachEquiv u v ↔
      ∀ y : Y, (B y).ApproachEquiv (u.comp (Function.eval y)) (v.comp (Function.eval y)) := by
  simp only [GradedBase.approachEquiv_iff, prodGradedBase_approaches_iff, forall_and]

/-- A net in `∀ y : Y, X y` is Cauchy in `prodGradedBase B` iff it is pointwise Cauchy. -/
theorem prodGradedBase_isCauchy_iff {Y : Type u} {X : Y → Type u}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type v} (B : ∀ y : Y, GradedBase (X y) (E y))
    (u : DirectedNet (∀ y, X y)) :
    (prodGradedBase B).IsCauchy u ↔ IsPointwiseCauchy B u := by
  simp only [GradedBase.isCauchy_iff_approaches_self, prodGradedBase_approaches_iff,
    isPointwiseCauchy_iff]

/-- Constant-fiber specialization: a net in `Y → X` is Cauchy in `funGradedBase Y B` iff it is
pointwise Cauchy. -/
theorem funGradedBase_isCauchy_iff {Y : Type u} {X : Type u} [TopologicalSpace X]
    {E : Type v} (B : GradedBase X E) (u : DirectedNet (Y → X)) :
    (funGradedBase Y B).IsCauchy u ↔ IsPointwiseCauchyFun B u :=
  prodGradedBase_isCauchy_iff (fun _ : Y ↦ B) u

/-- Unconditional product completeness: if every factor `(X y, B y)` is complete, then
`prodGradedBase B` is complete. -/
theorem prodGradedBase_isComplete_of_forall {Y : Type u} {X : Y → Type u}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type v} (B : ∀ y : Y, GradedBase (X y) (E y))
    (h : ∀ y : Y, (B y).IsComplete) : (prodGradedBase B).IsComplete := by
  classical
  intro u hu
  have hpc := (prodGradedBase_isCauchy_iff B u).mp hu
  choose f hf using fun y ↦ h y (u.comp (Function.eval y)) (hpc y)
  refine ⟨f, DirectedNet.tendsto_iff_netFilter_le.mpr ?_⟩
  rw [nhds_pi, Filter.le_pi]
  intro y
  have hy := DirectedNet.tendsto_iff_netFilter_le.mp (hf y)
  rwa [DirectedNet.netFilter_comp, Filter.map_le_iff_le_comap, ← Filter.tendsto_iff_comap] at hy

private lemma isCauchy_of_forall_toFun_eq {α : Type u} [TopologicalSpace α] {E₀ : Type v}
    (B₀ : GradedBase α E₀) {z : DirectedNet α} (c : α) (hc : ∀ i : z.index, z.toFun i = c) :
    B₀.IsCauchy z := by
  rw [GradedBase.isCauchy_iff_approaches_self]; intro ε O; obtain ⟨j₀⟩ := z.directed.nonempty
  refine ⟨j₀, fun j _ ↦ DirectedNet.eventuallyIn_iff_forall.mpr ⟨j₀, fun i _ ↦ ?_⟩⟩
  have hcj : c ∈ O j := hc j ▸ O.mem_toFun j; rwa [hc i]

/-- For nonempty factors, `prodGradedBase B` is complete iff every factor `B y` is complete. -/
theorem prodGradedBase_isComplete_iff {Y : Type u} {X : Y → Type u}
    [∀ y, TopologicalSpace (X y)] [hX : ∀ y, Nonempty (X y)] {E : Y → Type v}
    (B : ∀ y : Y, GradedBase (X y) (E y)) :
    (prodGradedBase B).IsComplete ↔ ∀ y : Y, (B y).IsComplete := by
  classical
  refine ⟨fun hComp y₀ w hw ↦ ?_, prodGradedBase_isComplete_of_forall B⟩
  let x₀ : ∀ y, X y := fun y ↦ (hX y).some
  let u : DirectedNet (∀ y, X y) := w.comp (Function.update x₀ y₀)
  have hu_cauchy : (prodGradedBase B).IsCauchy u := by
    rw [prodGradedBase_isCauchy_iff, isPointwiseCauchy_iff]
    intro y; by_cases hy : y = y₀
    · subst hy; rwa [comp_update_eval_self]
    · exact isCauchy_of_forall_toFun_eq (B y) (x₀ y) fun i ↦ Function.update_of_ne hy _ x₀
  obtain ⟨f, hf⟩ := hComp u hu_cauchy
  have hfy₀ : (u.comp (Function.eval y₀)).Tendsto (f y₀) := hf.comp (continuous_apply y₀)
  exact ⟨f y₀, (comp_update_eval_self x₀ y₀ w) ▸ hfy₀⟩

/-- Constant-fiber specialization: for nonempty `Y` and `X`, `funGradedBase Y B` is complete iff
`B` is complete. -/
theorem funGradedBase_isComplete_iff {Y : Type u} [Nonempty Y] {X : Type u}
    [TopologicalSpace X] [Nonempty X] {E : Type v} (B : GradedBase X E) :
    (funGradedBase Y B).IsComplete ↔ B.IsComplete := by
  rw [prodGradedBase_isComplete_iff]; exact ⟨fun h ↦ h ‹Nonempty Y›.some, fun h _ ↦ h⟩

/-- A coordinatewise family of bi-uniform embeddings `f y : X y → X' y` induces a bi-uniform
embedding `Pi.map f` between product graded base spaces. -/
theorem prodGradedBase_isBiUniformEmbedding_piMap {Y : Type u} {X X' : Y → Type u}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (X' y)]
    {E : Y → Type v} {E' : Y → Type v₂}
    {B : ∀ y : Y, GradedBase (X y) (E y)} {B' : ∀ y : Y, GradedBase (X' y) (E' y)}
    {f : ∀ y : Y, X y → X' y} (hf : ∀ y : Y, (B y).IsBiUniformEmbedding (B' y) (f y)) :
    (prodGradedBase B).IsBiUniformEmbedding (prodGradedBase B') (Pi.map f) := by
  refine ⟨Topology.IsEmbedding.piMap (fun y ↦ (hf y).1), fun u v ↦ ?_⟩
  rw [prodGradedBase_approaches_iff, prodGradedBase_approaches_iff]
  exact forall_congr' fun y ↦ (hf y).2 (u.comp (Function.eval y)) (v.comp (Function.eval y))

/-- Relational product completion theorem: if `(X' y, B' y, f y)` is a completion of `(X y, B y)`
for every `y : Y`, then `(∀ y, X' y, prodGradedBase B', Pi.map f)` is a completion of
`(∀ y, X y, prodGradedBase B)`. -/
theorem prodGradedBase_isCompletion_piMap {Y : Type u} {X X' : Y → Type u}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (X' y)]
    {E : Y → Type v} {E' : Y → Type v₂}
    {B : ∀ y : Y, GradedBase (X y) (E y)} {B' : ∀ y : Y, GradedBase (X' y) (E' y)}
    {f : ∀ y : Y, X y → X' y} (hf : ∀ y : Y, (B y).IsCompletion (B' y) (f y)) :
    (prodGradedBase B).IsCompletion (prodGradedBase B') (Pi.map f) :=
  ⟨prodGradedBase_isComplete_of_forall B' (fun y ↦ (hf y).1),
    prodGradedBase_isBiUniformEmbedding_piMap (fun y ↦ (hf y).2.1),
    DenseRange.piMap (fun y ↦ (hf y).2.2)⟩

/-- Uniqueness of product completions: any complete Hausdorff `lsb` completion `(W, BW, g)` of
`prodGradedBase B` is uniquely base-isomorphic to `(∀ y, X' y, prodGradedBase B')` compatibly
with `g` and `Pi.map f`. -/
theorem existsUnique_prod_completion_iso {Y : Type u} {X X' : Y → Type u}
    [∀ y, TopologicalSpace (X y)] [∀ y, TopologicalSpace (X' y)] [∀ y, T2Space (X' y)]
    {E : Y → Type v} {E' : Y → Type v₂}
    {B : ∀ y : Y, GradedBase (X y) (E y)} {B' : ∀ y : Y, GradedBase (X' y) (E' y)}
    (hB' : ∀ y : Y, (B' y).IsLocallySymmetric)
    {f : ∀ y : Y, X y → X' y} (hf : ∀ y : Y, (B y).IsCompletion (B' y) (f y))
    {W : Type u} [TopologicalSpace W] [T2Space W] {EW : Type*} {BW : GradedBase W EW}
    (hBW : BW.IsLocallySymmetric) {g : (∀ y, X y) → W}
    (hg : (prodGradedBase B).IsCompletion BW g) :
    ∃! e : W ≃ₜ (∀ y, X' y), BW.IsBaseIso (prodGradedBase B') e ∧ e ∘ g = Pi.map f :=
  GradedBase.unique_completion_of_isLocallySymmetric hBW
    (isLocallySymmetric_prodGradedBase hB') hg (prodGradedBase_isCompletion_piMap hf)

/-- Concrete `PartitionCompletion` isomorphism for Hausdorff partition base spaces: there is a
unique base-space isomorphism between `PartitionCompletion (prodGradedBase B)` and
`∀ y : Y, PartitionCompletion (B y)` commuting with the canonical completion embeddings. -/
theorem existsUnique_partitionCompletion_prod_iso {Y : Type u} {X : Y → Type u}
    [∀ y, TopologicalSpace (X y)] [∀ y, T2Space (X y)] {E : Y → Type v}
    {B : ∀ y : Y, GradedBase (X y) (E y)} (hB : ∀ y : Y, (B y).IsPartitionBase) :
    ∃! e : PartitionCompletion (prodGradedBase B) ≃ₜ (∀ y : Y, PartitionCompletion (B y)),
      (partitionCompletionGradedBase (prodGradedBase B)).IsBaseIso
        (prodGradedBase (fun y ↦ partitionCompletionGradedBase (B y))) e ∧
      e ∘ toPartitionCompletion (prodGradedBase B) =
        Pi.map (fun y ↦ toPartitionCompletion (B y)) := by
  let _ : ∀ y, T2Space (PartitionCompletion (B y)) := fun y ↦ t2Space_partitionCompletion (hB y)
  have hpart_prod : (prodGradedBase B).IsPartitionBase := isPartitionBase_prodGradedBase hB
  let _ : T2Space (PartitionCompletion (prodGradedBase B)) :=
    t2Space_partitionCompletion hpart_prod
  exact existsUnique_prod_completion_iso
    (fun y ↦ isLocallySymmetric_partitionCompletionGradedBase (hB y))
    (fun y ↦ isCompletion_toPartitionCompletion (hB y))
    (isLocallySymmetric_partitionCompletionGradedBase hpart_prod)
    (isCompletion_toPartitionCompletion hpart_prod)

/-- Canonical homeomorphism `PartitionCompletion (prodGradedBase B) ≃ₜ`
`∀ y, PartitionCompletion (B y)` for Hausdorff partition base spaces. -/
noncomputable def partitionCompletionProdHomeomorph {Y : Type u} {X : Y → Type u}
    [∀ y, TopologicalSpace (X y)] [∀ y, T2Space (X y)] {E : Y → Type v}
    {B : ∀ y : Y, GradedBase (X y) (E y)} (hB : ∀ y : Y, (B y).IsPartitionBase) :
    PartitionCompletion (prodGradedBase B) ≃ₜ (∀ y : Y, PartitionCompletion (B y)) :=
  (existsUnique_partitionCompletion_prod_iso hB).choose

/-- `partitionCompletionProdHomeomorph hB` is an isomorphism of graded base spaces. -/
theorem isBaseIso_partitionCompletionProdHomeomorph {Y : Type u} {X : Y → Type u}
    [∀ y, TopologicalSpace (X y)] [∀ y, T2Space (X y)] {E : Y → Type v}
    {B : ∀ y : Y, GradedBase (X y) (E y)} (hB : ∀ y : Y, (B y).IsPartitionBase) :
    (partitionCompletionGradedBase (prodGradedBase B)).IsBaseIso
      (prodGradedBase (fun y ↦ partitionCompletionGradedBase (B y)))
      (partitionCompletionProdHomeomorph hB) :=
  (existsUnique_partitionCompletion_prod_iso hB).choose_spec.1.1

/-- `partitionCompletionProdHomeomorph hB` intertwines `toPartitionCompletion (prodGradedBase B)`
with `Pi.map (fun y ↦ toPartitionCompletion (B y))`. -/
theorem partitionCompletionProdHomeomorph_comp_toPartitionCompletion {Y : Type u}
    {X : Y → Type u} [∀ y, TopologicalSpace (X y)] [∀ y, T2Space (X y)] {E : Y → Type v}
    {B : ∀ y : Y, GradedBase (X y) (E y)} (hB : ∀ y : Y, (B y).IsPartitionBase) :
    (partitionCompletionProdHomeomorph hB : _ → _) ∘ toPartitionCompletion (prodGradedBase B) =
      Pi.map (fun y ↦ toPartitionCompletion (B y)) :=
  (existsUnique_partitionCompletion_prod_iso hB).choose_spec.1.2

namespace GradedBase

/-- Ultrafilter invariance of Cauchyness: in any graded base space `B₀`, if some Cauchy net `w`
has elementary net filter equal to an ultrafilter `𝒲`, then every net `z` with
`z.netFilter = (𝒲 : Filter α)` is Cauchy in `B₀`. -/
theorem isCauchy_of_ultrafilter_netFilter_eq {α : Type u} [TopologicalSpace α] {E₀ : Type v}
    (B₀ : GradedBase α E₀) (𝒲 : Ultrafilter α) {w z : DirectedNet α}
    (hw_filt : w.netFilter = (𝒲 : Filter α)) (hz_filt : z.netFilter = (𝒲 : Filter α))
    (hw : B₀.IsCauchy w) : B₀.IsCauchy z := by
  classical
  rw [isCauchy_iff_approaches_self]; by_contra hnot
  rw [approaches_iff] at hnot; push Not at hnot; obtain ⟨ε, O, hO⟩ := hnot
  let S : Set α := {x : α | ∃ s ∈ B₀.cover ε, x ∈ s ∧ s ∉ (𝒲 : Filter α)}
  have hz_freq : z.FrequentlyIn S := fun j₀ ↦ by
    obtain ⟨j, hjj₀, hnot_ev⟩ := hO j₀
    have hnot_W : O j ∉ (𝒲 : Filter α) := by
      rwa [DirectedNet.eventuallyIn_iff_mem_netFilter, hz_filt] at hnot_ev
    exact ⟨j, hjj₀, O j, O.mem_cover j, O.mem_toFun j, hnot_W⟩
  have hS_mem : S ∈ (𝒲 : Filter α) := by
    rcases Ultrafilter.mem_or_compl_mem 𝒲 S with hS | hSc
    · exact hS
    · have hevSc : z.EventuallyIn Sᶜ := by
        rw [DirectedNet.eventuallyIn_iff_mem_netFilter, hz_filt]; exact hSc
      obtain ⟨j₀, hj₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp hevSc
      obtain ⟨j, hjj₀, hjS⟩ := hz_freq j₀; exact (hj₀ j hjj₀ hjS).elim
  have hw_ev : w.EventuallyIn S := by
    rw [DirectedNet.eventuallyIn_iff_mem_netFilter, hw_filt]; exact hS_mem
  obtain ⟨k₀, hk₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp hw_ev
  let P : HomogeneousSelection B₀ ε w :=
    { toFun := fun k ↦
        if hk : w.toFun k ∈ S then hk.choose else (B₀.isCover ε (w.toFun k)).choose
      mem_cover := fun k ↦ by
        by_cases hk : w.toFun k ∈ S <;> simp only [hk, ↓reduceDIte]
        exacts [hk.choose_spec.1, (B₀.isCover ε (w.toFun k)).choose_spec.1]
      mem_toFun := fun k ↦ by
        by_cases hk : w.toFun k ∈ S <;> simp only [hk, ↓reduceDIte]
        exacts [hk.choose_spec.2.1, (B₀.isCover ε (w.toFun k)).choose_spec.2] }
  obtain ⟨k₁, hk₁⟩ := (isCauchy_iff_approaches_self.mp hw) ε P
  obtain ⟨k₂, hk₂₀, hk₂₁⟩ := w.directed.directed k₀ k₁
  have hk₂S : w.toFun k₂ ∈ S := hk₀ k₂ hk₂₀
  have hPk₂ : P k₂ = hk₂S.choose := by
    change (if h : _ then _ else _) = _; simp only [hk₂S, ↓reduceDIte]
  have hPk₂_mem : P k₂ ∈ (𝒲 : Filter α) := by
    rw [← hw_filt, ← DirectedNet.eventuallyIn_iff_mem_netFilter]; exact hk₁ k₂ hk₂₁
  exact hk₂S.choose_spec.2.2 (hPk₂ ▸ hPk₂_mem)

/-- Ultrafilter characterization of precompactness: `B₀` is precompact iff every net whose
elementary net filter is an ultrafilter is Cauchy in `B₀`. -/
theorem isPrecompact_iff_ultrafilter {α : Type u} [TopologicalSpace α] {E₀ : Type v}
    (B₀ : GradedBase α E₀) :
    B₀.IsPrecompact ↔
      ∀ (𝒲 : Ultrafilter α) (z : DirectedNet α),
        z.netFilter = (𝒲 : Filter α) → B₀.IsCauchy z := by
  constructor
  · intro hPre 𝒲 z hz
    obtain ⟨v, hv_sub, hv_cauchy⟩ := hPre z
    exact B₀.isCauchy_of_ultrafilter_netFilter_eq 𝒲
      (Ultrafilter.unique 𝒲 (hz ▸ hv_sub.netFilter_le)) hz hv_cauchy
  · intro hUltra u
    obtain ⟨𝒲, h𝒲_le⟩ := Ultrafilter.exists_le u.netFilter
    obtain ⟨v, hv_sub, hv_eq⟩ :=
      exists_isSubnetOf_netFilter_eq (v := u) (F := (𝒲 : Filter α)) h𝒲_le
    exact ⟨v, hv_sub, hUltra 𝒲 v hv_eq⟩

/-- Pure-filter ultrafilter characterization of precompactness. -/
theorem isPrecompact_iff_forall_ultrafilter_isFilterNetCauchy {α : Type u} [TopologicalSpace α]
    {E₀ : Type v} (B₀ : GradedBase α E₀) :
    B₀.IsPrecompact ↔ ∀ 𝒲 : Ultrafilter α, B₀.IsFilterNetCauchy (𝒲 : Filter α) := by
  rw [isPrecompact_iff_ultrafilter]
  exact ⟨fun h 𝒲 ↦ h 𝒲 (DirectedNet.ofFilter (𝒲 : Filter α)) (DirectedNet.netFilter_ofFilter _),
    fun h 𝒲 z hz ↦ B₀.isCauchy_of_ultrafilter_netFilter_eq 𝒲
      (DirectedNet.netFilter_ofFilter (𝒲 : Filter α)) hz (h 𝒲)⟩

end GradedBase

/-- Unconditional product precompactness: if every factor `(X y, B y)` is precompact, then
`prodGradedBase B` is precompact. -/
theorem prodGradedBase_isPrecompact_of_forall {Y : Type u} {X : Y → Type u}
    [∀ y, TopologicalSpace (X y)] {E : Y → Type v} (B : ∀ y : Y, GradedBase (X y) (E y))
    (h : ∀ y : Y, (B y).IsPrecompact) : (prodGradedBase B).IsPrecompact := by
  rw [GradedBase.isPrecompact_iff_ultrafilter]; intro 𝒲 z hz
  rw [prodGradedBase_isCauchy_iff, isPointwiseCauchy_iff]; intro y
  refine (GradedBase.isPrecompact_iff_ultrafilter (B y)).mp (h y)
    (Ultrafilter.map (Function.eval y) 𝒲) (z.comp (Function.eval y)) ?_
  rw [DirectedNet.netFilter_comp, hz, Ultrafilter.coe_map]

/-- For nonempty factors, `prodGradedBase B` is precompact iff every factor `B y` is
precompact. -/
theorem prodGradedBase_isPrecompact_iff {Y : Type u} {X : Y → Type u}
    [∀ y, TopologicalSpace (X y)] [hX : ∀ y, Nonempty (X y)] {E : Y → Type v}
    (B : ∀ y : Y, GradedBase (X y) (E y)) :
    (prodGradedBase B).IsPrecompact ↔ ∀ y : Y, (B y).IsPrecompact := by
  classical
  refine ⟨fun hPre y₀ w ↦ ?_, prodGradedBase_isPrecompact_of_forall B⟩
  let x₀ : ∀ y, X y := fun y ↦ (hX y).some
  obtain ⟨v, hv_sub, hv_cauchy⟩ := hPre (w.comp (Function.update x₀ y₀))
  exact ⟨v.comp (Function.eval y₀),
    (comp_update_eval_self x₀ y₀ w) ▸ hv_sub.comp (Function.eval y₀),
    (prodGradedBase_isCauchy_iff B v).mp hv_cauchy y₀⟩

/-- Constant-fiber specialization: for nonempty `Y` and `X`, `funGradedBase Y B` is precompact
iff `B` is precompact. -/
theorem funGradedBase_isPrecompact_iff {Y : Type u} [Nonempty Y] {X : Type u}
    [TopologicalSpace X] [Nonempty X] {E : Type v} (B : GradedBase X E) :
    (funGradedBase Y B).IsPrecompact ↔ B.IsPrecompact := by
  rw [prodGradedBase_isPrecompact_iff]; exact ⟨fun h ↦ h ‹Nonempty Y›.some, fun h _ ↦ h⟩

end PointwiseCompletenessAndPrecompactness

/-! ### Non-degenerate infinite-product instantiations -/

section InfiniteProductInstantiations

/-- Product graded base on the infinite product of Cantor spaces `ℕ → (ℕ → Bool)`. -/
@[expose] def cantorProdGradedBase : GradedBase (ℕ → (ℕ → Bool)) (List (Σ _ : ℕ, ℕ)) :=
  funGradedBase ℕ cantorGradedBase

/-- `cantorProdGradedBase` on `ℕ → (ℕ → Bool)` is a symmetric, complete, precompact partition
basis. -/
theorem cantorProdGradedBase_properties :
    cantorProdGradedBase.IsBasis ∧ cantorProdGradedBase.IsPartitionBase ∧
      cantorProdGradedBase.IsSymmetric ∧ cantorProdGradedBase.IsComplete ∧
      cantorProdGradedBase.IsPrecompact :=
  ⟨isBasis_prodGradedBase _,
    isPartitionBase_prodGradedBase (fun _ ↦ isPartitionBase_cantorGradedBase),
    isSymmetric_prodGradedBase_of_isPartitionBase (fun _ ↦ isPartitionBase_cantorGradedBase),
    prodGradedBase_isComplete_of_forall _ (fun _ ↦ isComplete_cantorGradedBase),
    prodGradedBase_isPrecompact_of_forall _ (fun _ ↦ isPrecompact_cantorGradedBase)⟩

/-- Product graded base on `ℕ → ℚ` equipped with `ratPartitionGradedBase` on each coordinate. -/
@[expose] def ratProdGradedBase : GradedBase (ℕ → ℚ) (List (Σ _ : ℕ, RatClopenPartition)) :=
  funGradedBase ℕ ratPartitionGradedBase

/-- `ratProdGradedBase` on `ℕ → ℚ` is a symmetric, complete partition basis that is not
precompact. -/
theorem ratProdGradedBase_properties :
    ratProdGradedBase.IsBasis ∧ ratProdGradedBase.IsPartitionBase ∧
      ratProdGradedBase.IsSymmetric ∧ ratProdGradedBase.IsComplete ∧
      ¬ ratProdGradedBase.IsPrecompact := by
  have hrat := ratPartitionGradedBase_complete_not_baireSpace
  refine ⟨isBasis_prodGradedBase _, isPartitionBase_prodGradedBase (fun _ ↦ hrat.2.1),
    isSymmetric_prodGradedBase_of_isPartitionBase (fun _ ↦ hrat.2.1),
    prodGradedBase_isComplete_of_forall _ (fun _ ↦ hrat.2.2.2.1), fun hPre ↦ ?_⟩
  have hPreQ : ratPartitionGradedBase.IsPrecompact :=
    (funGradedBase_isPrecompact_iff ratPartitionGradedBase).mp hPre
  exact isCompletion_toPartitionCompletion_rat.2.2
    ((isPrecompact_iff_compactSpace_partitionCompletion hrat.2.1).mp hPreQ)

/-- Product graded base on Baire space `ℕ → ℕ` equipped with `natCofiniteGradedBase` on each
coordinate. -/
@[expose] def natCofiniteProdGradedBase : GradedBase (ℕ → ℕ) (List (Σ _ : ℕ, Finset ℕ)) :=
  funGradedBase ℕ natCofiniteGradedBase

/-- `natCofiniteProdGradedBase` on `ℕ → ℕ` is a symmetric, precompact, incomplete Hausdorff
partition basis whose `PartitionCompletion` is uniquely base-isomorphic to
`ℕ → PartitionCompletion natCofiniteGradedBase`. -/
theorem natCofiniteProdGradedBase_properties :
    natCofiniteProdGradedBase.IsBasis ∧ natCofiniteProdGradedBase.IsPartitionBase ∧
      natCofiniteProdGradedBase.IsSymmetric ∧ natCofiniteProdGradedBase.IsPrecompact ∧
      ¬ natCofiniteProdGradedBase.IsComplete ∧
      (∃! e : PartitionCompletion natCofiniteProdGradedBase ≃ₜ
          (ℕ → PartitionCompletion natCofiniteGradedBase),
        (partitionCompletionGradedBase natCofiniteProdGradedBase).IsBaseIso
          (prodGradedBase (fun _ : ℕ ↦ partitionCompletionGradedBase natCofiniteGradedBase)) e ∧
        e ∘ toPartitionCompletion natCofiniteProdGradedBase =
          Pi.map (fun _ : ℕ ↦ toPartitionCompletion natCofiniteGradedBase)) :=
  ⟨isBasis_prodGradedBase _,
    isPartitionBase_prodGradedBase (fun _ ↦ isPartitionBase_natCofiniteGradedBase),
    isSymmetric_prodGradedBase_of_isPartitionBase (fun _ ↦ isPartitionBase_natCofiniteGradedBase),
    prodGradedBase_isPrecompact_of_forall _ (fun _ ↦ isPrecompact_natCofiniteGradedBase),
    fun hComp ↦ not_isComplete_natCofiniteGradedBase
      ((funGradedBase_isComplete_iff natCofiniteGradedBase).mp hComp),
    existsUnique_partitionCompletion_prod_iso (fun _ : ℕ ↦ isPartitionBase_natCofiniteGradedBase)⟩

end InfiniteProductInstantiations

end BaseSpace

end Papers.arxiv_2603_04627
