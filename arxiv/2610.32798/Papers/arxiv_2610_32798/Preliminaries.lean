module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyue Liu, Taihei Oki, Chao Xu, "Proximity
   Theorem and FPT Algorithm for Minimum Group-labeled Matroid Bases", arXiv:2610.32798,
   https://arxiv.org/abs/2610.32798v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Connectivity
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import PaperLib.Combinatorics.Additive.KempermanWehn
import PaperLib.Combinatorics.Matroid.BasisExchange
import PaperLib.Combinatorics.Matroid.Intersection

/-!
# Group-Labeled Matroid Preliminaries

This module formalizes Section 2 (`Preliminaries`) of Siyue Liu, Taihei Oki, and Chao Xu,
*Proximity Theorem and FPT Algorithm for Minimum Group-labeled Matroid Bases* (`arXiv:2610.32798v1`)
under standard Lean axioms.

Given a matroid `M : Matroid α`, an additive abelian group `G` (without finiteness or decidable
equality restrictions), a labeling `ℓ : α → G`, and a real cost function `c : α → ℝ`, we develop:

## Main declarations

- `Papers.arxiv_2610_32798.setSum`, `Papers.arxiv_2610_32798.labelImage`,
  `Papers.arxiv_2610_32798.colorClass`: subset sums `ℓ(X)` and `c(X)` via `finsum`, setwise label
  images `ℓ[X]`, and matroid color classes `E_h = {e ∈ M.E | ℓ e = h}`.
- `Papers.arxiv_2610_32798.baseDist`, `Papers.arxiv_2610_32798.IsBlockMatroid`: basis exchange
  distance `d(A, B) = |A \ B|` with symmetry on bases and `|A ∆ B| = 2 d(A, B)`, together with
  block matroids partitioned into two disjoint bases and the minor reduction
  `(M ↾ (A ∪ B)) ／ (A ∩ B)`.
- `Papers.arxiv_2610_32798.IsAvoidingBase`, `Papers.arxiv_2610_32798.IsLabelBase`,
  `Papers.arxiv_2610_32798.IsMinCostBase`, `Papers.arxiv_2610_32798.IsMinCostAvoidingBase`,
  `Papers.arxiv_2610_32798.IsMinCostLabelBase`, `Papers.arxiv_2610_32798.IsUniqueLabelBase`,
  `Papers.arxiv_2610_32798.IsUniqueMinCostLabelBase`,
  `Papers.arxiv_2610_32798.IsUniqueMinCostAvoidingBase`,
  `Papers.arxiv_2610_32798.baseLabels`, `Papers.arxiv_2610_32798.boundedCostBaseLabels`:
  `F`-avoiding bases, `g`-bases, min-cost bases, uniqueness predicates, existence on finite
  matroids, and attainable base-label sets `ℓ(M)` and `ℓ_{≤θ}(M)`.
- `Papers.arxiv_2610_32798.exists_perfect_matching_exchange`: Brualdi's perfect matching basis
  exchange bijection `↑(A \ B) ≃ ↑(B \ A)`.
- `Papers.arxiv_2610_32798.exists_multiple_exchange`: Greene's symmetric subset basis exchange
  theorem proved via Edmonds' matroid intersection theorem on the contracted block minor.
- `Papers.arxiv_2610_32798.exists_isBase_exchange_of_isCircuit`: base-circuit single-element
  exchange property.
- `Papers.arxiv_2610_32798.exchangeGraph`,
  `Papers.arxiv_2610_32798.exchangeGraph_reachable_iff_circuitRel`,
  `Papers.arxiv_2610_32798.ncard_inter_eq_rk_of_isSeparator`,
  `Papers.arxiv_2610_32798.matroidComponent`: the bipartite exchangeability graph `G(A)` on
  `M.E`, Krogdahl's equivalence between connected components of `G(A)` and circuit-equivalence
  components of `M`, and component/separator base decomposition and size invariance.
- `Papers.arxiv_2610_32798.kemperman_scherk`,
  `Papers.arxiv_2610_32798.kemperman_scherk_of_unique_add`: the Kemperman–Scherk sumset
  cardinality bound `|P| + |Q| - 1 ≤ |P + Q|` under a uniquely represented sum `g ∈ P + Q`.

## Source correspondence

In `main.tex` (`\label{sec:preliminaries}`, lines 192–248 and
370–449):

- Subset sums, label images, color classes, base distance, and block matroids (lines 197–202,
  254–258, 305–318, 378–393, 435–442): `setSum`, `labelImage`, `colorClass`, `baseDist`,
  `IsBlockMatroid`, `IsAvoidingBase`, `IsLabelBase`, `IsMinCostBase`, `IsMinCostAvoidingBase`,
  `IsMinCostLabelBase`, `IsUniqueLabelBase`, `IsUniqueMinCostLabelBase`,
  `IsUniqueMinCostAvoidingBase`, `baseLabels`, `boundedCostBaseLabels`.
- Lemma 5: `exists_perfect_matching_exchange`.
- Lemma 6: `exists_multiple_exchange`.
- Lemma 7: `exists_isBase_exchange_of_isCircuit`.
- Matroid components and Krogdahl's exchangeability graph equivalence (lines 427–432):
  `exchangeGraph`, `isBase_insert_sdiff_singleton_iff_mem_fundCircuit`,
  `exchangeGraph_reachable_iff_circuitRel`, `isBase_restrict_inter_of_isSeparator`,
  `ncard_inter_eq_rk_of_isSeparator`, `matroidComponent`, `isBase_iff_forall_matroidComponent`.
- Theorem 8: `kemperman_scherk`,
  `kemperman_scherk_of_unique_add`.

## Formalization Notes

None in Section 2. Note that Theorem 8 states that `P` and `Q`
are finite nonempty subsets of `G` and `g` has a unique representation `p + q = g` with `p ∈ P` and
`q ∈ Q`; existence of such a representation already entails nonemptiness of `P` and `Q`, so
`kemperman_scherk` requires only finiteness of `P` and `Q` together with `∃! pq, ...`.
-/

@[expose] public section

open Set Function Matroid
open scoped Pointwise

namespace Papers.arxiv_2610_32798

/-! ### 1. Subset Sums, Label Images, and Color Classes -/

/-- Sum of a function `f : α → M₀` over a subset `X : Set α`, defined via `finsum`. -/
noncomputable def setSum {α M₀ : Type*} [AddCommMonoid M₀] (f : α → M₀) (X : Set α) : M₀ :=
  ∑ᶠ e ∈ X, f e

/-- Unfolded definition of `setSum`. -/
theorem setSum_def {α M₀ : Type*} [AddCommMonoid M₀] (f : α → M₀) (X : Set α) :
    setSum f X = ∑ᶠ e ∈ X, f e := rfl

/-- The subset sum over the empty set is `0`. -/
@[simp] theorem setSum_empty {α M₀ : Type*} [AddCommMonoid M₀] (f : α → M₀) :
    setSum f (∅ : Set α) = 0 := finsum_mem_empty

/-- The subset sum over a singleton `{e}` equals `f e`. -/
@[simp] theorem setSum_singleton {α M₀ : Type*} [AddCommMonoid M₀] (f : α → M₀) (e : α) :
    setSum f ({e} : Set α) = f e := finsum_mem_singleton

/-- The subset sum over a coerced `Finset` agrees with `Finset.sum`. -/
@[simp] theorem setSum_coe_finset {α M₀ : Type*} [AddCommMonoid M₀] (f : α → M₀) (s : Finset α) :
    setSum f (s : Set α) = ∑ e ∈ s, f e := finsum_mem_coe_finset f s

/-- On a finite set `X`, `setSum f X` equals the `Finset` sum over `hX.toFinset`. -/
theorem setSum_eq_sum_toFinset {α M₀ : Type*} [AddCommMonoid M₀] (f : α → M₀) {X : Set α}
    (hX : X.Finite) : setSum f X = ∑ e ∈ hX.toFinset, f e :=
  finsum_mem_eq_finite_toFinset_sum f hX

/-- Congruence of `setSum` under set equality and pointwise equality on the domain. -/
theorem setSum_congr {α M₀ : Type*} [AddCommMonoid M₀] {f g : α → M₀} {X Y : Set α}
    (hXY : X = Y) (hfg : ∀ e ∈ Y, f e = g e) : setSum f X = setSum g Y :=
  finsum_mem_congr hXY hfg

/-- The subset sum of the identically zero function is `0`. -/
@[simp] theorem setSum_zero {α M₀ : Type*} [AddCommMonoid M₀] (X : Set α) :
    setSum (fun _ ↦ (0 : M₀)) X = 0 := finsum_mem_zero X

/-- If `f` vanishes on `X`, then `setSum f X = 0`. -/
theorem setSum_eq_zero_of_forall_eq_zero {α M₀ : Type*} [AddCommMonoid M₀] {f : α → M₀}
    {X : Set α} (h : ∀ e ∈ X, f e = 0) : setSum f X = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero h

/-- Pointwise additivity of `setSum` on a finite set `X`. -/
theorem setSum_add_distrib {α M₀ : Type*} [AddCommMonoid M₀] (f g : α → M₀) {X : Set α}
    (hX : X.Finite) : setSum (fun e ↦ f e + g e) X = setSum f X + setSum g X :=
  finsum_mem_add_distrib hX

/-- Additivity of `setSum` across a disjoint union of two finite sets. -/
theorem setSum_union_disjoint {α M₀ : Type*} [AddCommMonoid M₀] (f : α → M₀) {X Y : Set α}
    (hX : X.Finite) (hY : Y.Finite) (hdj : Disjoint X Y) :
    setSum f (X ∪ Y) = setSum f X + setSum f Y :=
  finsum_mem_union hdj hX hY

/-- Inserting a fresh element `e ∉ X` into a finite set `X` adds `f e` to `setSum f X`. -/
theorem setSum_insert {α M₀ : Type*} [AddCommMonoid M₀] (f : α → M₀) {X : Set α} {e : α}
    (hX : X.Finite) (he : e ∉ X) : setSum f (insert e X) = f e + setSum f X :=
  finsum_mem_insert f he hX

/-- Partitioning a finite set `X` along a subset `Y ⊆ X` splits `setSum f X` as
`setSum f Y + setSum f (X \ Y)`. -/
theorem setSum_add_sdiff {α M₀ : Type*} [AddCommMonoid M₀] (f : α → M₀) {X Y : Set α}
    (hX : X.Finite) (hYX : Y ⊆ X) : setSum f Y + setSum f (X \ Y) = setSum f X :=
  finsum_mem_add_sdiff hYX hX

/-- Partitioning a finite set `X` into `X ∩ Y` and `X \ Y` splits `setSum f X`. -/
theorem setSum_inter_add_sdiff {α M₀ : Type*} [AddCommMonoid M₀] (f : α → M₀) {X : Set α}
    (Y : Set α) (hX : X.Finite) : setSum f (X ∩ Y) + setSum f (X \ Y) = setSum f X :=
  finsum_mem_inter_add_sdiff Y hX

/-- Over an additive commutative group, removing a subset `Y ⊆ X` from a finite set `X` subtracts
`setSum f Y` from `setSum f X`. -/
theorem setSum_sdiff {α G : Type*} [AddCommGroup G] (f : α → G) {X Y : Set α}
    (hX : X.Finite) (hYX : Y ⊆ X) : setSum f (X \ Y) = setSum f X - setSum f Y := by
  rw [← setSum_add_sdiff f hX hYX, add_sub_cancel_left]

/-- Over an additive commutative group, removing an element `x ∈ X` from a finite set `X` subtracts
`f x` from `setSum f X`. -/
theorem setSum_sdiff_singleton {α G : Type*} [AddCommGroup G] (f : α → G) {X : Set α} {x : α}
    (hX : X.Finite) (hx : x ∈ X) : setSum f (X \ {x}) = setSum f X - f x := by
  rw [setSum_sdiff f hX (singleton_subset_iff.mpr hx), setSum_singleton]

/-- Over an additive commutative group, exchanging `x ∈ X` for `y ∉ X` in a finite set `X` changes
`setSum f X` to `setSum f X - f x + f y`. -/
theorem setSum_insert_sdiff_singleton {α G : Type*} [AddCommGroup G] (f : α → G) {X : Set α}
    {x y : α} (hX : X.Finite) (hx : x ∈ X) (hy : y ∉ X) :
    setSum f (insert y (X \ {x})) = setSum f X - f x + f y := by
  rw [setSum_insert f hX.sdiff (fun h ↦ hy h.1), setSum_sdiff_singleton f hX hx, add_comm]

/-- Pointwise monotonicity of `setSum` on a finite set `X` in an ordered additive commutative
monoid. -/
theorem setSum_le_setSum {α M₀ : Type*} [AddCommMonoid M₀] [PartialOrder M₀] [IsOrderedAddMonoid M₀]
    {f g : α → M₀} {X : Set α} (hX : X.Finite) (hfg : ∀ e ∈ X, f e ≤ g e) :
    setSum f X ≤ setSum g X := by
  rw [setSum_eq_sum_toFinset f hX, setSum_eq_sum_toFinset g hX]
  exact Finset.sum_le_sum fun e he ↦ hfg e (hX.mem_toFinset.mp he)

/-- Change of variables for `setSum` along a map injective on `X`. -/
theorem setSum_image {α β M₀ : Type*} [AddCommMonoid M₀] (f : β → M₀) {g : α → β} {X : Set α}
    (hg : InjOn g X) : setSum f (g '' X) = setSum (fun x ↦ f (g x)) X :=
  finsum_mem_image hg

/-- Set of group labels `ℓ[X] = {ℓ e | e ∈ X}` occurring on a subset `X : Set α` (in contrast to the
subset sum `setSum ℓ X`). -/
def labelImage {α G : Type*} (ℓ : α → G) (X : Set α) : Set G := ℓ '' X

/-- Unfolded definition of `labelImage`. -/
theorem labelImage_def {α G : Type*} (ℓ : α → G) (X : Set α) : labelImage ℓ X = ℓ '' X := rfl

/-- Membership characterization for `labelImage ℓ X`. -/
@[simp, grind =] theorem mem_labelImage_iff {α G : Type*} {ℓ : α → G} {X : Set α} {g : G} :
    g ∈ labelImage ℓ X ↔ ∃ e ∈ X, ℓ e = g := Iff.rfl

/-- `labelImage` of the empty set is empty. -/
@[simp] theorem labelImage_empty {α G : Type*} (ℓ : α → G) :
    labelImage ℓ (∅ : Set α) = ∅ := image_empty ℓ

/-- `labelImage` of a singleton `{e}` is `{ℓ e}`. -/
@[simp] theorem labelImage_singleton {α G : Type*} (ℓ : α → G) (e : α) :
    labelImage ℓ ({e} : Set α) = {ℓ e} := image_singleton

/-- `labelImage` distributes over binary unions. -/
theorem labelImage_union {α G : Type*} (ℓ : α → G) (X Y : Set α) :
    labelImage ℓ (X ∪ Y) = labelImage ℓ X ∪ labelImage ℓ Y := image_union ℓ X Y

/-- Monotonicity of `labelImage` with respect to set inclusion. -/
theorem labelImage_mono {α G : Type*} (ℓ : α → G) {X Y : Set α} (h : X ⊆ Y) :
    labelImage ℓ X ⊆ labelImage ℓ Y := image_mono h

/-- `labelImage ℓ X` is finite whenever `X` is finite. -/
theorem labelImage_finite {α G : Type*} (ℓ : α → G) {X : Set α} (hX : X.Finite) :
    (labelImage ℓ X).Finite := hX.image ℓ

/-- Color class `E_h = {e ∈ M.E | ℓ e = h}` of ground-set elements of `M` carrying label `h`. -/
def colorClass {α G : Type*} (M : Matroid α) (ℓ : α → G) (h : G) : Set α := {e ∈ M.E | ℓ e = h}

/-- Unfolded definition of `colorClass`. -/
theorem colorClass_def {α G : Type*} (M : Matroid α) (ℓ : α → G) (h : G) :
    colorClass M ℓ h = {e ∈ M.E | ℓ e = h} := rfl

/-- Membership characterization for `colorClass M ℓ h`. -/
@[simp, grind =]
theorem mem_colorClass_iff {α G : Type*} {M : Matroid α} {ℓ : α → G} {h : G} {e : α} :
    e ∈ colorClass M ℓ h ↔ e ∈ M.E ∧ ℓ e = h := Iff.rfl

/-- Every color class of `M` is contained in the ground set `M.E`. -/
theorem colorClass_subset_ground {α G : Type*} (M : Matroid α) (ℓ : α → G) (h : G) :
    colorClass M ℓ h ⊆ M.E := fun _ he ↦ he.1

/-- On a finite matroid `M`, every color class `colorClass M ℓ h` is finite. -/
theorem colorClass_finite {α G : Type*} (M : Matroid α) [M.Finite] (ℓ : α → G) (h : G) :
    (colorClass M ℓ h).Finite := M.set_finite _ (colorClass_subset_ground M ℓ h)

/-- Distinct group elements index disjoint color classes of `M`. -/
theorem pairwiseDisjoint_colorClass {α G : Type*} (M : Matroid α) (ℓ : α → G) :
    Pairwise (Disjoint on colorClass M ℓ) :=
  fun _ _ hne ↦ disjoint_left.mpr fun _ he₁ he₂ ↦ hne (he₁.2.symm.trans he₂.2)

/-- Color classes of distinct labels `h₁ ≠ h₂` are disjoint. -/
theorem disjoint_colorClass {α G : Type*} (M : Matroid α) (ℓ : α → G) {h₁ h₂ : G} (hne : h₁ ≠ h₂) :
    Disjoint (colorClass M ℓ h₁) (colorClass M ℓ h₂) :=
  pairwiseDisjoint_colorClass M ℓ hne

/-- The color classes `colorClass M ℓ h` over all `h : G` partition the ground set `M.E`. -/
@[simp] theorem iUnion_colorClass_eq_ground {α G : Type*} (M : Matroid α) (ℓ : α → G) :
    (⋃ h : G, colorClass M ℓ h) = M.E :=
  Set.ext fun e ↦
    ⟨fun he ↦ let ⟨_, he'⟩ := mem_iUnion.mp he; he'.1, fun he ↦ mem_iUnion.mpr ⟨ℓ e, he, rfl⟩⟩

/-! ### 2. Base Distance and Block Matroids -/

/-- Basis exchange distance `d(A, B) = (A \ B).ncard` between subsets `A, B : Set α`. -/
noncomputable def baseDist {α : Type*} (A B : Set α) : ℕ := (A \ B).ncard

/-- Unfolded definition of `baseDist`. -/
theorem baseDist_def {α : Type*} (A B : Set α) : baseDist A B = (A \ B).ncard := rfl

/-- The exchange distance from any set to itself is `0`. -/
@[simp] theorem baseDist_self {α : Type*} (A : Set α) : baseDist A A = 0 := by simp [baseDist_def]

/-- Symmetry of `baseDist` on bases of any matroid `M`: `(A \ B).ncard = (B \ A).ncard`. -/
theorem baseDist_comm_of_isBase {α : Type*} {M : Matroid α} {A B : Set α}
    (hA : M.IsBase A) (hB : M.IsBase B) : baseDist A B = baseDist B A :=
  hA.ncard_sdiff_eq hB

/-- In a finite-rank matroid, two bases have exchange distance `0` if and only if they are equal. -/
theorem baseDist_eq_zero_iff_of_isBase {α : Type*} {M : Matroid α} [RankFinite M] {A B : Set α}
    (hA : M.IsBase A) (hB : M.IsBase B) : baseDist A B = 0 ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ baseDist_self A⟩
  exact hA.eq_of_subset_isBase hB (sdiff_eq_empty.mp ((ncard_eq_zero hA.finite.sdiff).mp h))

/-- Triangle inequality for `baseDist` on finite subsets. -/
theorem baseDist_triangle {α : Type*} {A B C : Set α} (hA : A.Finite) (hB : B.Finite) :
    baseDist A C ≤ baseDist A B + baseDist B C := by
  have hsub : A \ C ⊆ (A \ B) ∪ (B \ C) := fun x hx ↦
    (em (x ∈ B)).elim (fun hxB ↦ Or.inr ⟨hxB, hx.2⟩) (fun hxB ↦ Or.inl ⟨hx.1, hxB⟩)
  exact (ncard_le_ncard hsub (hA.sdiff.union hB.sdiff)).trans (ncard_union_le _ _)

/-- For bases `A` and `B` of a matroid `M` with `A \ B` finite, the symmetric difference
`symmDiff A B` has cardinality `2 * baseDist A B`. -/
theorem ncard_symmDiff_eq_two_mul_baseDist_of_finite {α : Type*} {M : Matroid α} {A B : Set α}
    (hA : M.IsBase A) (hB : M.IsBase B) (hfin : (A \ B).Finite) :
    (symmDiff A B).ncard = 2 * baseDist A B := by
  have hfin' : (B \ A).Finite := (hA.finite_sdiff_iff hB).mp hfin
  rw [symmDiff_def, ncard_union_eq disjoint_sdiff_sdiff hfin hfin',
    ← baseDist_def, ← baseDist_def, baseDist_comm_of_isBase hB hA, two_mul]

/-- In a finite-rank matroid `M`, any two bases `A` and `B` satisfy
`(symmDiff A B).ncard = 2 * baseDist A B`. -/
theorem ncard_symmDiff_eq_two_mul_baseDist {α : Type*} {M : Matroid α} [RankFinite M]
    {A B : Set α} (hA : M.IsBase A) (hB : M.IsBase B) :
    (symmDiff A B).ncard = 2 * baseDist A B :=
  ncard_symmDiff_eq_two_mul_baseDist_of_finite hA hB hA.finite.sdiff

/-- A matroid `M` is a *block matroid* if its ground set `M.E` can be partitioned into two disjoint
bases `A` and `B` of `M`. -/
def IsBlockMatroid {α : Type*} (M : Matroid α) : Prop :=
  ∃ A B, M.IsBase A ∧ M.IsBase B ∧ Disjoint A B ∧ A ∪ B = M.E

/-- Unfolded definition of `IsBlockMatroid`. -/
theorem isBlockMatroid_def {α : Type*} (M : Matroid α) :
    IsBlockMatroid M ↔ ∃ A B, M.IsBase A ∧ M.IsBase B ∧ Disjoint A B ∧ A ∪ B = M.E := Iff.rfl

/-- Simp/grind characterization of `IsBlockMatroid`. -/
@[simp, grind =] theorem isBlockMatroid_iff {α : Type*} {M : Matroid α} :
    IsBlockMatroid M ↔ ∃ A B, M.IsBase A ∧ M.IsBase B ∧ Disjoint A B ∧ A ∪ B = M.E := Iff.rfl

/-- Characterization of bases in the block minor `(M ↾ (A ∪ B)) ／ (A ∩ B)` associated with two
bases `A` and `B` of `M`: a subset `D` is a base of `(M ↾ (A ∪ B)) ／ (A ∩ B)` if and only if
`D ⊆ (A \ B) ∪ (B \ A)` and `D ∪ (A ∩ B)` is a base of `M`. -/
theorem restrict_union_contract_inter_isBase_iff {α : Type*} {M : Matroid α} {A B D : Set α}
    (hA : M.IsBase A) (hB : M.IsBase B) :
    ((M ↾ (A ∪ B)) ／ (A ∩ B)).IsBase D ↔
      D ⊆ (A \ B) ∪ (B \ A) ∧ M.IsBase (D ∪ (A ∩ B)) := by
  have hAB_sub : A ∪ B ⊆ M.E := union_subset hA.subset_ground hB.subset_ground
  have hI_ind : (M ↾ (A ∪ B)).Indep (A ∩ B) :=
    restrict_indep_iff.mpr ⟨hA.indep.inter_right B, inter_subset_left.trans subset_union_left⟩
  have hcl_AB : M.closure (A ∪ B) = M.E := hA.closure_of_superset subset_union_left
  rw [hI_ind.contract_isBase_iff, isBase_restrict_iff hAB_sub]
  constructor
  · rintro ⟨hbas, hdj⟩
    have hD_sub : D ⊆ (A \ B) ∪ (B \ A) := fun x hxD ↦ by
      have hx_not_inter : x ∉ A ∩ B := hdj.notMem_of_mem_left hxD
      exact (hbas.subset (Or.inl hxD)).elim
        (fun hxA ↦ Or.inl ⟨hxA, fun hxB ↦ hx_not_inter ⟨hxA, hxB⟩⟩)
        (fun hxB ↦ Or.inr ⟨hxB, fun hxA ↦ hx_not_inter ⟨hxA, hxB⟩⟩)
    refine ⟨hD_sub, isBase_iff_indep_closure_eq.mpr ⟨hbas.indep, ?_⟩⟩
    rw [hbas.closure_eq_closure, hcl_AB]
  · rintro ⟨hD_sub, hbase⟩
    have hdj : Disjoint D (A ∩ B) := disjoint_left.mpr fun x hxD hxI ↦
      (hD_sub hxD).elim (fun h ↦ h.2 hxI.2) (fun h ↦ h.2 hxI.1)
    have hsub : D ∪ (A ∩ B) ⊆ A ∪ B :=
      union_subset (hD_sub.trans (union_subset_union sdiff_subset sdiff_subset))
        (inter_subset_left.trans subset_union_left)
    exact ⟨hbase.indep.isBasis_of_subset_of_subset_closure hsub (hbase.closure_eq.symm ▸ hAB_sub),
      hdj⟩

/-- For any two bases `A` and `B` of `M`, the minor `(M ↾ (A ∪ B)) ／ (A ∩ B)` is a block matroid
partitioned into the disjoint bases `A \ B` and `B \ A`. -/
theorem isBlockMatroid_restrict_union_contract_inter {α : Type*} {M : Matroid α} {A B : Set α}
    (hA : M.IsBase A) (hB : M.IsBase B) :
    IsBlockMatroid ((M ↾ (A ∪ B)) ／ (A ∩ B)) := by
  refine ⟨A \ B, B \ A, ?_, ?_, disjoint_sdiff_sdiff, ?_⟩
  · rw [restrict_union_contract_inter_isBase_iff hA hB]
    exact ⟨subset_union_left, by rwa [sdiff_union_inter]⟩
  · rw [restrict_union_contract_inter_isBase_iff hA hB]
    exact ⟨subset_union_right, by rwa [inter_comm, sdiff_union_inter]⟩
  · ext x; simp only [contract_ground, restrict_ground_eq, mem_union, mem_sdiff, mem_inter_iff]
    tauto

/-! ### 3. Avoiding Bases, Target-Label Bases, Minimum-Cost Bases, and Label Sets -/

/-- A subset `B` is an `F`-avoiding base of `M` under `ℓ : α → G` if `B` is a base of `M` and its
label sum `setSum ℓ B` does not belong to `F`. -/
def IsAvoidingBase {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) (F : Set G)
    (B : Set α) : Prop :=
  M.IsBase B ∧ setSum ℓ B ∉ F

/-- Unfolded definition of `IsAvoidingBase`. -/
theorem isAvoidingBase_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) (F : Set G)
    (B : Set α) : IsAvoidingBase M ℓ F B ↔ M.IsBase B ∧ setSum ℓ B ∉ F := Iff.rfl

/-- Simp/grind characterization of `IsAvoidingBase`. -/
@[simp, grind =] theorem isAvoidingBase_iff {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    {ℓ : α → G} {F : Set G} {B : Set α} :
    IsAvoidingBase M ℓ F B ↔ M.IsBase B ∧ setSum ℓ B ∉ F := Iff.rfl

/-- A subset `B` is a `g`-base of `M` under `ℓ : α → G` if `B` is a base of `M` with
`setSum ℓ B = g`. -/
def IsLabelBase {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) (g : G)
    (B : Set α) : Prop :=
  M.IsBase B ∧ setSum ℓ B = g

/-- Unfolded definition of `IsLabelBase`. -/
theorem isLabelBase_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) (g : G)
    (B : Set α) : IsLabelBase M ℓ g B ↔ M.IsBase B ∧ setSum ℓ B = g := Iff.rfl

/-- Simp/grind characterization of `IsLabelBase`. -/
@[simp, grind =] theorem isLabelBase_iff {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    {ℓ : α → G} {g : G} {B : Set α} :
    IsLabelBase M ℓ g B ↔ M.IsBase B ∧ setSum ℓ B = g := Iff.rfl

/-- A subset `A` is a minimum-cost base of `M` under `c : α → ℝ` if `A` is a base of `M` whose cost
`setSum c A` is minimum among all bases of `M`. -/
def IsMinCostBase {α : Type*} (M : Matroid α) (c : α → ℝ) (A : Set α) : Prop :=
  M.IsBase A ∧ ∀ A', M.IsBase A' → setSum c A ≤ setSum c A'

/-- Unfolded definition of `IsMinCostBase`. -/
theorem isMinCostBase_def {α : Type*} (M : Matroid α) (c : α → ℝ) (A : Set α) :
    IsMinCostBase M c A ↔ M.IsBase A ∧ ∀ A', M.IsBase A' → setSum c A ≤ setSum c A' := Iff.rfl

/-- Simp/grind characterization of `IsMinCostBase`. -/
@[simp, grind =] theorem isMinCostBase_iff {α : Type*} {M : Matroid α} {c : α → ℝ} {A : Set α} :
    IsMinCostBase M c A ↔ M.IsBase A ∧ ∀ A', M.IsBase A' → setSum c A ≤ setSum c A' := Iff.rfl

/-- A subset `B` is a minimum-cost `F`-avoiding base of `M` if `B` is an `F`-avoiding base of `M`
whose cost `setSum c B` is minimum among all `F`-avoiding bases of `M`. -/
def IsMinCostAvoidingBase {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (F : Set G) (B : Set α) : Prop :=
  IsAvoidingBase M ℓ F B ∧ ∀ B', IsAvoidingBase M ℓ F B' → setSum c B ≤ setSum c B'

/-- Unfolded definition of `IsMinCostAvoidingBase`. -/
theorem isMinCostAvoidingBase_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (F : Set G) (B : Set α) :
    IsMinCostAvoidingBase M ℓ c F B ↔
      IsAvoidingBase M ℓ F B ∧ ∀ B', IsAvoidingBase M ℓ F B' → setSum c B ≤ setSum c B' := Iff.rfl

/-- Simp/grind characterization of `IsMinCostAvoidingBase`. -/
@[simp, grind =] theorem isMinCostAvoidingBase_iff {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    {ℓ : α → G} {c : α → ℝ} {F : Set G} {B : Set α} :
    IsMinCostAvoidingBase M ℓ c F B ↔
      IsAvoidingBase M ℓ F B ∧ ∀ B', IsAvoidingBase M ℓ F B' → setSum c B ≤ setSum c B' := Iff.rfl

/-- A subset `B` is a minimum-cost `g`-base of `M` if `B` is a `g`-base of `M` whose cost
`setSum c B` is minimum among all `g`-bases of `M`. -/
def IsMinCostLabelBase {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) (c : α → ℝ)
    (g : G) (B : Set α) : Prop :=
  IsLabelBase M ℓ g B ∧ ∀ B', IsLabelBase M ℓ g B' → setSum c B ≤ setSum c B'

/-- Unfolded definition of `IsMinCostLabelBase`. -/
theorem isMinCostLabelBase_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (g : G) (B : Set α) :
    IsMinCostLabelBase M ℓ c g B ↔
      IsLabelBase M ℓ g B ∧ ∀ B', IsLabelBase M ℓ g B' → setSum c B ≤ setSum c B' := Iff.rfl

/-- Simp/grind characterization of `IsMinCostLabelBase`. -/
@[simp, grind =] theorem isMinCostLabelBase_iff {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    {ℓ : α → G} {c : α → ℝ} {g : G} {B : Set α} :
    IsMinCostLabelBase M ℓ c g B ↔
      IsLabelBase M ℓ g B ∧ ∀ B', IsLabelBase M ℓ g B' → setSum c B ≤ setSum c B' := Iff.rfl

/-- A subset `B` is the unique `ℓ(B)`-base of `M` if `B` is a base of `M` and no other base of `M`
has the same label sum `setSum ℓ B`. -/
def IsUniqueLabelBase {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (B : Set α) : Prop :=
  M.IsBase B ∧ ∀ B', M.IsBase B' → setSum ℓ B' = setSum ℓ B → B' = B

/-- Unfolded definition of `IsUniqueLabelBase`. -/
theorem isUniqueLabelBase_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (B : Set α) :
    IsUniqueLabelBase M ℓ B ↔
      M.IsBase B ∧ ∀ B', M.IsBase B' → setSum ℓ B' = setSum ℓ B → B' = B := Iff.rfl

/-- Simp/grind characterization of `IsUniqueLabelBase`. -/
@[simp, grind =] theorem isUniqueLabelBase_iff {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    {ℓ : α → G} {B : Set α} :
    IsUniqueLabelBase M ℓ B ↔
      M.IsBase B ∧ ∀ B', M.IsBase B' → setSum ℓ B' = setSum ℓ B → B' = B := Iff.rfl

/-- A subset `B` is the unique minimum-cost `ℓ(B)`-base of `M` if `B` is a minimum-cost
`ℓ(B)`-base and no other base attains the minimum cost among `ℓ(B)`-bases. -/
def IsUniqueMinCostLabelBase {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (B : Set α) : Prop :=
  IsMinCostLabelBase M ℓ c (setSum ℓ B) B ∧
    ∀ B', IsMinCostLabelBase M ℓ c (setSum ℓ B) B' → B' = B

/-- Unfolded definition of `IsUniqueMinCostLabelBase`. -/
theorem isUniqueMinCostLabelBase_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (B : Set α) :
    IsUniqueMinCostLabelBase M ℓ c B ↔
      IsMinCostLabelBase M ℓ c (setSum ℓ B) B ∧
        ∀ B', IsMinCostLabelBase M ℓ c (setSum ℓ B) B' → B' = B := Iff.rfl

/-- Simp/grind characterization of `IsUniqueMinCostLabelBase`. -/
@[simp, grind =] theorem isUniqueMinCostLabelBase_iff {α G : Type*} [AddCommMonoid G]
    {M : Matroid α} {ℓ : α → G} {c : α → ℝ} {B : Set α} :
    IsUniqueMinCostLabelBase M ℓ c B ↔
      IsMinCostLabelBase M ℓ c (setSum ℓ B) B ∧
        ∀ B', IsMinCostLabelBase M ℓ c (setSum ℓ B) B' → B' = B := Iff.rfl

/-- A subset `B` is the unique minimum-cost `F`-avoiding base of `M` if `B` is a minimum-cost
`F`-avoiding base and no other `F`-avoiding base attains the minimum cost. -/
def IsUniqueMinCostAvoidingBase {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (F : Set G) (B : Set α) : Prop :=
  IsMinCostAvoidingBase M ℓ c F B ∧ ∀ B', IsMinCostAvoidingBase M ℓ c F B' → B' = B

/-- Unfolded definition of `IsUniqueMinCostAvoidingBase`. -/
theorem isUniqueMinCostAvoidingBase_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (F : Set G) (B : Set α) :
    IsUniqueMinCostAvoidingBase M ℓ c F B ↔
      IsMinCostAvoidingBase M ℓ c F B ∧ ∀ B', IsMinCostAvoidingBase M ℓ c F B' → B' = B := Iff.rfl

/-- Simp/grind characterization of `IsUniqueMinCostAvoidingBase`. -/
@[simp, grind =] theorem isUniqueMinCostAvoidingBase_iff {α G : Type*} [AddCommMonoid G]
    {M : Matroid α} {ℓ : α → G} {c : α → ℝ} {F : Set G} {B : Set α} :
    IsUniqueMinCostAvoidingBase M ℓ c F B ↔
      IsMinCostAvoidingBase M ℓ c F B ∧ ∀ B', IsMinCostAvoidingBase M ℓ c F B' → B' = B := Iff.rfl

private theorem exists_min_setSum_of_subset_ground {α : Type*} {E : Set α} (hE : E.Finite)
    (c : α → ℝ) {P : Set α → Prop} (hsub : ∀ B, P B → B ⊆ E) (hne : ∃ B₀, P B₀) :
    ∃ B, P B ∧ ∀ B', P B' → setSum c B ≤ setSum c B' := by
  classical
  have hfin : {B : Set α | P B}.Finite := hE.finite_subsets.subset fun B hB ↦ hsub B hB
  obtain ⟨B₀, hB₀⟩ := hne
  obtain ⟨B, hBs, hmin⟩ :=
    Finset.exists_min_image hfin.toFinset (setSum c) ⟨B₀, hfin.mem_toFinset.mpr hB₀⟩
  exact ⟨B, hfin.mem_toFinset.mp hBs, fun B' hB' ↦ hmin B' (hfin.mem_toFinset.mpr hB')⟩

/-- Every finite matroid admits a minimum-cost base with respect to any cost function
`c : α → ℝ`. -/
theorem exists_isMinCostBase {α : Type*} (M : Matroid α) [M.Finite] (c : α → ℝ) :
    ∃ A, IsMinCostBase M c A :=
  exists_min_setSum_of_subset_ground M.ground_finite c (fun _ hB ↦ hB.subset_ground)
    M.exists_isBase

/-- On a finite matroid, if at least one `F`-avoiding base exists, then a minimum-cost `F`-avoiding
base exists. -/
theorem exists_isMinCostAvoidingBase {α G : Type*} [AddCommMonoid G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F : Set G) (hex : ∃ B₀, IsAvoidingBase M ℓ F B₀) :
    ∃ B, IsMinCostAvoidingBase M ℓ c F B :=
  exists_min_setSum_of_subset_ground M.ground_finite c (fun _ hB ↦ hB.1.subset_ground) hex

/-- On a finite matroid, if at least one `g`-base exists, then a minimum-cost `g`-base exists. -/
theorem exists_isMinCostLabelBase {α G : Type*} [AddCommMonoid G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (g : G) (hex : ∃ B₀, IsLabelBase M ℓ g B₀) :
    ∃ B, IsMinCostLabelBase M ℓ c g B :=
  exists_min_setSum_of_subset_ground M.ground_finite c (fun _ hB ↦ hB.1.subset_ground) hex

/-- Sublevel characterization of `IsUniqueMinCostLabelBase`: `B` is the unique minimum-cost
`ℓ(B)`-base if and only if `B` is a base and every `ℓ(B)`-base `B'` of cost `setSum c B' ≤
setSum c B` equals `B`. -/
theorem isUniqueMinCostLabelBase_iff_forall_le {α G : Type*} [AddCommMonoid G]
    {M : Matroid α} {ℓ : α → G} {c : α → ℝ} {B : Set α} :
    IsUniqueMinCostLabelBase M ℓ c B ↔
      M.IsBase B ∧ ∀ B', M.IsBase B' → setSum ℓ B' = setSum ℓ B →
        setSum c B' ≤ setSum c B → B' = B := by
  constructor
  · rintro ⟨⟨⟨hB, _⟩, hmin⟩, huniq⟩
    refine ⟨hB, fun B' hB' hℓ' hle ↦
      huniq B' ⟨⟨hB', hℓ'⟩, fun B'' hB'' ↦ hle.trans (hmin B'' hB'')⟩⟩
  · rintro ⟨hB, huniq⟩
    have hminB : IsMinCostLabelBase M ℓ c (setSum ℓ B) B := by
      refine ⟨⟨hB, rfl⟩, fun B' ⟨hB', hℓ'⟩ ↦ ?_⟩
      rcases le_total (setSum c B) (setSum c B') with hle | hle
      · exact hle
      · rw [huniq B' hB' hℓ' hle]
    exact ⟨hminB, fun B' ⟨⟨hB', hℓ'⟩, hminB'⟩ ↦ huniq B' hB' hℓ' (hminB' B ⟨hB, rfl⟩)⟩

/-- Sublevel characterization of `IsUniqueMinCostAvoidingBase`: `B` is the unique minimum-cost
`F`-avoiding base if and only if `B` is `F`-avoiding and every `F`-avoiding base `B'` of cost
`setSum c B' ≤ setSum c B` equals `B`. -/
theorem isUniqueMinCostAvoidingBase_iff_forall_le {α G : Type*} [AddCommMonoid G]
    {M : Matroid α} {ℓ : α → G} {c : α → ℝ} {F : Set G} {B : Set α} :
    IsUniqueMinCostAvoidingBase M ℓ c F B ↔
      IsAvoidingBase M ℓ F B ∧ ∀ B', IsAvoidingBase M ℓ F B' →
        setSum c B' ≤ setSum c B → B' = B := by
  constructor
  · rintro ⟨⟨hB, hmin⟩, huniq⟩
    refine ⟨hB, fun B' hB' hle ↦ huniq B' ⟨hB', fun B'' hB'' ↦ hle.trans (hmin B'' hB'')⟩⟩
  · rintro ⟨hB, huniq⟩
    have hminB : IsMinCostAvoidingBase M ℓ c F B := by
      refine ⟨hB, fun B' hB' ↦ ?_⟩
      rcases le_total (setSum c B) (setSum c B') with hle | hle
      · exact hle
      · rw [huniq B' hB' hle]
    exact ⟨hminB, fun B' ⟨hB', hminB'⟩ ↦ huniq B' hB' (hminB' B hB)⟩

/-- Every unique minimum-cost `F`-avoiding base `B` is also the unique minimum-cost `ℓ(B)`-base. -/
theorem IsUniqueMinCostAvoidingBase.isUniqueMinCostLabelBase {α G : Type*} [AddCommMonoid G]
    {M : Matroid α} {ℓ : α → G} {c : α → ℝ} {F : Set G} {B : Set α}
    (h : IsUniqueMinCostAvoidingBase M ℓ c F B) :
    IsUniqueMinCostLabelBase M ℓ c B := by
  obtain ⟨⟨hB, hnotF⟩, huniq⟩ := isUniqueMinCostAvoidingBase_iff_forall_le.mp h
  exact isUniqueMinCostLabelBase_iff_forall_le.mpr
    ⟨hB, fun B' hB' hℓ' hle ↦ huniq B' ⟨hB', hℓ' ▸ hnotF⟩ hle⟩

/-- Under zero costs, `IsUniqueMinCostLabelBase` coincides with `IsUniqueLabelBase`. -/
theorem isUniqueMinCostLabelBase_zero_iff {α G : Type*} [AddCommMonoid G]
    {M : Matroid α} {ℓ : α → G} {B : Set α} :
    IsUniqueMinCostLabelBase M ℓ 0 B ↔ IsUniqueLabelBase M ℓ B := by
  rw [isUniqueMinCostLabelBase_iff_forall_le, isUniqueLabelBase_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun B' _ ↦ forall_congr' fun _ ↦ ?_
  have h0 : setSum (0 : α → ℝ) B' ≤ setSum (0 : α → ℝ) B := by
    change setSum (fun _ ↦ (0 : ℝ)) B' ≤ setSum (fun _ ↦ (0 : ℝ)) B
    rw [setSum_zero, setSum_zero]
  exact ⟨fun h ↦ h h0, fun h _ ↦ h⟩

/-- Set `ℓ(M) = {setSum ℓ B | M.IsBase B}` of all group labels attained by bases of `M`. -/
def baseLabels {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) : Set G :=
  {g | ∃ B, M.IsBase B ∧ setSum ℓ B = g}

/-- Unfolded definition of `baseLabels`. -/
theorem baseLabels_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) :
    baseLabels M ℓ = {g | ∃ B, M.IsBase B ∧ setSum ℓ B = g} := rfl

/-- Membership characterization for `baseLabels M ℓ`. -/
@[simp, grind =] theorem mem_baseLabels_iff {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    {ℓ : α → G} {g : G} : g ∈ baseLabels M ℓ ↔ ∃ B, M.IsBase B ∧ setSum ℓ B = g := Iff.rfl

/-- Every matroid has at least one base, so `baseLabels M ℓ` is always nonempty. -/
theorem baseLabels_nonempty {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) :
    (baseLabels M ℓ).Nonempty :=
  let ⟨B, hB⟩ := M.exists_isBase; ⟨setSum ℓ B, B, hB, rfl⟩

/-- On a finite matroid `M`, the set `baseLabels M ℓ` of base labels is finite (even when `G` is
infinite). -/
theorem baseLabels_finite {α G : Type*} [AddCommMonoid G] (M : Matroid α) [M.Finite] (ℓ : α → G) :
    (baseLabels M ℓ).Finite := by
  have hBfin : {B : Set α | M.IsBase B}.Finite :=
    M.ground_finite.finite_subsets.subset fun _ hB ↦ hB.subset_ground
  exact (hBfin.image (setSum ℓ)).subset fun _ ⟨B, hB, hg⟩ ↦ ⟨B, hB, hg⟩

/-- Cost-bounded base-label set `ℓ_{≤θ}(M) = {setSum ℓ B | M.IsBase B ∧ setSum c B ≤ θ}`. -/
def boundedCostBaseLabels {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (θ : ℝ) : Set G :=
  {g | ∃ B, M.IsBase B ∧ setSum c B ≤ θ ∧ setSum ℓ B = g}

/-- Unfolded definition of `boundedCostBaseLabels`. -/
theorem boundedCostBaseLabels_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) (θ : ℝ) :
    boundedCostBaseLabels M ℓ c θ = {g | ∃ B, M.IsBase B ∧ setSum c B ≤ θ ∧ setSum ℓ B = g} := rfl

/-- Membership characterization for `boundedCostBaseLabels M ℓ c θ`. -/
@[simp, grind =] theorem mem_boundedCostBaseLabels_iff {α G : Type*} [AddCommMonoid G]
    {M : Matroid α} {ℓ : α → G} {c : α → ℝ} {θ : ℝ} {g : G} :
    g ∈ boundedCostBaseLabels M ℓ c θ ↔ ∃ B, M.IsBase B ∧ setSum c B ≤ θ ∧ setSum ℓ B = g :=
  Iff.rfl

/-- Every cost-bounded base label belongs to `baseLabels M ℓ`. -/
theorem boundedCostBaseLabels_subset_baseLabels {α G : Type*} [AddCommMonoid G] (M : Matroid α)
    (ℓ : α → G) (c : α → ℝ) (θ : ℝ) :
    boundedCostBaseLabels M ℓ c θ ⊆ baseLabels M ℓ :=
  fun _ ⟨B, hB, _, hg⟩ ↦ ⟨B, hB, hg⟩

/-- Monotonicity of `boundedCostBaseLabels M ℓ c θ` in the cost threshold `θ`. -/
theorem boundedCostBaseLabels_mono {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (c : α → ℝ) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    boundedCostBaseLabels M ℓ c θ₁ ⊆ boundedCostBaseLabels M ℓ c θ₂ :=
  fun _ ⟨B, hB, hc, hg⟩ ↦ ⟨B, hB, hc.trans hθ, hg⟩

/-- On a finite matroid `M`, `boundedCostBaseLabels M ℓ c θ` is finite for every `θ : ℝ`. -/
theorem boundedCostBaseLabels_finite {α G : Type*} [AddCommMonoid G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (θ : ℝ) :
    (boundedCostBaseLabels M ℓ c θ).Finite :=
  (baseLabels_finite M ℓ).subset (boundedCostBaseLabels_subset_baseLabels M ℓ c θ)

/-! ### 4. Basis Exchange Lemmas (Brualdi, Greene, and Base-Circuit Exchange) -/

/-- Brualdi's bijective basis exchange property (perfect matching exchange): for any two bases `A`
and `B` of a finite-rank matroid `M`, there exists an equivalence `π : ↑(A \ B) ≃ ↑(B \ A)` such
that replacing `x` by `π x` in `A` yields a base of `M` for every `x : ↑(A \ B)`. -/
theorem exists_perfect_matching_exchange {α : Type*} {M : Matroid α} [RankFinite M]
    {A B : Set α} (hA : M.IsBase A) (hB : M.IsBase B) :
    ∃ π : ↑(A \ B) ≃ ↑(B \ A), ∀ x : ↑(A \ B), M.IsBase (insert (π x).1 (A \ {x.1})) :=
  ⟨hA.exchangeEquivOfRankFinite hB, hA.isBase_insert_exchangeEquivOfRankFinite hB⟩

private theorem indep_isBase_of_ncard_eq_rank {α : Type*} {K : Matroid α} [RankFinite K]
    {I : Set α} (hI : K.Indep I) (hcard : I.ncard = K.rank) :
    K.IsBase I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  have hEq : I = B :=
    eq_of_subset_of_ncard_le hIB (by rw [hcard, hB.ncard_eq_rank]) hB.finite
  exact hEq ▸ hB

/-- Greene's symmetric multiple basis exchange property: for any bases `A` and `B` of a finite
matroid `M` and any subset `X ⊆ A \ B`, there exists a subset `Y ⊆ B \ A` such that both
`(A \ X) ∪ Y` and `(B \ Y) ∪ X` are bases of `M`. -/
theorem exists_multiple_exchange {α : Type*} {M : Matroid α} [M.Finite]
    {A B X : Set α} (hA : M.IsBase A) (hB : M.IsBase B) (hX : X ⊆ A \ B) :
    ∃ Y ⊆ B \ A, M.IsBase ((A \ X) ∪ Y) ∧ M.IsBase ((B \ Y) ∪ X) := by
  let A' : Set α := A \ B
  let B' : Set α := B \ A
  have hAB_sub : A ∪ B ⊆ M.E := union_subset hA.subset_ground hB.subset_ground
  let _ : (M ↾ (A ∪ B)).Finite := ⟨M.set_finite (A ∪ B) hAB_sub⟩
  let M' : Matroid α := (M ↾ (A ∪ B)) ／ (A ∩ B)
  have hM'_E : M'.E = A' ∪ B' := by
    change ((M ↾ (A ∪ B)) ／ (A ∩ B)).E = (A \ B) ∪ (B \ A)
    rw [contract_ground, restrict_ground_eq]
    ext z
    simp only [mem_sdiff, mem_union, mem_inter_iff]
    tauto
  have hA' : M'.IsBase A' := by
    rw [restrict_union_contract_inter_isBase_iff hA hB]
    exact ⟨subset_union_left, by rwa [sdiff_union_inter]⟩
  have hB' : M'.IsBase B' := by
    rw [restrict_union_contract_inter_isBase_iff hA hB]
    exact ⟨subset_union_right, by rwa [inter_comm, sdiff_union_inter]⟩
  have hA'_fin : A'.Finite := M'.set_finite A' hA'.subset_ground
  have hB'_fin : B'.Finite := M'.set_finite B' hB'.subset_ground
  let r' : ℕ := M'.rank
  let k : ℕ := X.ncard
  have hA'_card : A'.ncard = r' := hA'.ncard_eq_rank
  have hB'_card : B'.ncard = r' := hB'.ncard_eq_rank
  have hAX_add : (A' \ X).ncard + k = r' := by
    rw [← hA'_card]
    exact ncard_sdiff_add_ncard_of_subset hX hA'_fin
  have hX_rk : M'.rk X = k := (hA'.indep.subset hX).rk_eq_ncard
  have hAX_rk : M'.rk (A' \ X) = (A' \ X).ncard := (hA'.indep.sdiff X).rk_eq_ncard
  let M₁ : Matroid α := (M' ／ (A' \ X)) ↾ B'
  let N : Matroid α := (M' ／ X) ↾ B'
  let _ : M₁.Finite := ⟨hB'_fin⟩
  let _ : N.Finite := ⟨hB'_fin⟩
  let M₂ : Matroid α := N✶
  have hM'_rk_sup_B' : ∀ U : Set α, M'.rk (B' ∪ U) = r' := fun U ↦ by
    apply le_antisymm (M'.rk_le_rank _)
    rw [← hB'.ncard_eq_rank, ← hB'.indep.rk_eq_ncard]
    exact M'.rk_mono subset_union_left
  have hM'_rk_sup_A' : ∀ U : Set α, M'.rk (U ∪ A') = r' := fun U ↦ by
    apply le_antisymm (M'.rk_le_rank _)
    rw [← hA'.ncard_eq_rank, ← hA'.indep.rk_eq_ncard]
    exact M'.rk_mono subset_union_right
  have hN_rk : ∀ T ⊆ B', N.rk T + k = M'.rk (T ∪ X) := fun T hT ↦ by
    rw [restrict_rk_eq _ hT, ← hX_rk]
    exact M'.contract_rk_add_rk_eq X T
  have hN_rank : N.rank + k = r' := by
    rw [← N.rk_ground, show N.E = B' from rfl, hN_rk B' Subset.rfl, hM'_rk_sup_B']
  have hcut : ∀ S ⊆ M₁.E, k ≤ M₁.rk S + M₂.rk (M₁.E \ S) := by
    intro S hS
    change S ⊆ B' at hS
    have hM₁_S : M₁.rk S + (A' \ X).ncard = M'.rk (S ∪ (A' \ X)) := by
      rw [restrict_rk_eq _ hS, ← hAX_rk]
      exact M'.contract_rk_add_rk_eq (A' \ X) S
    have hdual := N.dual_rk_add_rank (sdiff_subset : B' \ S ⊆ B')
    have hsdiff_B' : N.E \ (B' \ S) = S := sdiff_sdiff_cancel_left hS
    rw [hsdiff_B'] at hdual
    have hBS_card : (B' \ S).ncard + S.ncard = r' := by
      rw [← hB'_card]
      exact ncard_sdiff_add_ncard_of_subset hS hB'_fin
    have hN_S : N.rk S + k = M'.rk (S ∪ X) := hN_rk S hS
    have hM₂_S : M₂.rk (B' \ S) + S.ncard = M'.rk (S ∪ X) := by
      change N✶.rk (B' \ S) + S.ncard = M'.rk (S ∪ X)
      omega
    have hinter_eq : (S ∪ (A' \ X)) ∩ (S ∪ X) = S := by
      ext z
      simp only [mem_inter_iff, mem_union, mem_sdiff]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ h₁.elim id fun hAX ↦ h₂.elim id fun hzX ↦ (hAX.2 hzX).elim,
        fun hzS ↦ ⟨Or.inl hzS, Or.inl hzS⟩⟩
    have hunion_eq : (S ∪ (A' \ X)) ∪ (S ∪ X) = S ∪ A' := by
      rw [← union_union_distrib_left, sdiff_union_of_subset hX]
    have hsubmod := M'.rk_submod (S ∪ (A' \ X)) (S ∪ X)
    rw [hinter_eq, hunion_eq, (hB'.indep.subset hS).rk_eq_ncard, hM'_rk_sup_A'] at hsubmod
    change k ≤ M₁.rk S + M₂.rk (B' \ S)
    omega
  obtain ⟨Y, hY₁, hY₂, hY_card⟩ := (exists_common_indep_ncard_eq_iff M₁ M₂ k).mpr hcut
  obtain ⟨hY_ind_c1, hYB'⟩ := restrict_indep_iff.mp hY₁
  refine ⟨Y, hYB', ?_, ?_⟩
  · have hc1_rank : (M' ／ (A' \ X)).rank = k := by
      have hrk := M'.contract_rk_add_rk_eq (A' \ X) (M' ／ (A' \ X)).E
      have hunion : M'.E \ (A' \ X) ∪ (A' \ X) = M'.E :=
        sdiff_union_of_subset (sdiff_subset.trans hA'.subset_ground)
      rw [rk_ground, contract_ground, hunion, rk_ground, hAX_rk] at hrk
      change (M' ／ (A' \ X)).rank + (A' \ X).ncard = r' at hrk
      omega
    have hY_base_c1 : (M' ／ (A' \ X)).IsBase Y :=
      indep_isBase_of_ncard_eq_rank hY_ind_c1 (hY_card.trans hc1_rank.symm)
    have hM'_base1 : M'.IsBase ((A' \ X) ∪ Y) := by
      rw [union_comm]
      exact ((hA'.indep.sdiff X).contract_isBase_iff.mp hY_base_c1).1
    obtain ⟨-, hM_base1⟩ := (restrict_union_contract_inter_isBase_iff hA hB).mp hM'_base1
    have hset1 : ((A' \ X) ∪ Y) ∪ (A ∩ B) = (A \ X) ∪ Y := by
      ext z
      simp only [A', mem_union, mem_sdiff, mem_inter_iff]
      constructor
      · rintro ((⟨⟨hzA, _⟩, hzX⟩ | hzY) | ⟨hzA, hzB⟩)
        · exact Or.inl ⟨hzA, hzX⟩
        · exact Or.inr hzY
        · exact Or.inl ⟨hzA, fun hzX ↦ (hX hzX).2 hzB⟩
      · rintro (⟨hzA, hzX⟩ | hzY)
        · exact (em (z ∈ B)).elim (fun hzB ↦ Or.inr ⟨hzA, hzB⟩)
            (fun hzB ↦ Or.inl (Or.inl ⟨⟨hzA, hzB⟩, hzX⟩))
        · exact Or.inl (Or.inr hzY)
    rwa [hset1] at hM_base1
  · have hM₂_rank : M₂.rank = k := by
      have hrk := N.rank_add_dual_rank
      change N.rank + M₂.rank = B'.ncard at hrk
      omega
    have hY_base_M₂ : N✶.IsBase Y :=
      indep_isBase_of_ncard_eq_rank hY₂ (hY_card.trans hM₂_rank.symm)
    have hBY_base_N : N.IsBase (B' \ Y) := (dual_isBase_iff hYB').mp hY_base_M₂
    obtain ⟨hBY_ind_c2, -⟩ := restrict_indep_iff.mp hBY_base_N.indep
    have hBY_card : (B' \ Y).ncard + k = r' := by
      rw [← hY_card, ← hB'_card]
      exact ncard_sdiff_add_ncard_of_subset hYB' hB'_fin
    have hc2_rank : (M' ／ X).rank + k = r' := by
      have hrk := M'.contract_rk_add_rk_eq X (M' ／ X).E
      have hunion : M'.E \ X ∪ X = M'.E :=
        sdiff_union_of_subset (hX.trans hA'.subset_ground)
      rwa [rk_ground, contract_ground, hunion, rk_ground, hX_rk] at hrk
    have hBY_base_c2 : (M' ／ X).IsBase (B' \ Y) :=
      indep_isBase_of_ncard_eq_rank hBY_ind_c2 (by omega)
    have hM'_base2 : M'.IsBase ((B' \ Y) ∪ X) :=
      ((hA'.indep.subset hX).contract_isBase_iff.mp hBY_base_c2).1
    obtain ⟨-, hM_base2⟩ := (restrict_union_contract_inter_isBase_iff hA hB).mp hM'_base2
    have hset2 : ((B' \ Y) ∪ X) ∪ (A ∩ B) = (B \ Y) ∪ X := by
      ext z
      simp only [B', mem_union, mem_sdiff, mem_inter_iff]
      constructor
      · rintro ((⟨⟨hzB, _⟩, hzY⟩ | hzX) | ⟨hzA, hzB⟩)
        · exact Or.inl ⟨hzB, hzY⟩
        · exact Or.inr hzX
        · exact Or.inl ⟨hzB, fun hzY ↦ (hYB' hzY).2 hzA⟩
      · rintro (⟨hzB, hzY⟩ | hzX)
        · exact (em (z ∈ A)).elim (fun hzA ↦ Or.inr ⟨hzA, hzB⟩)
            (fun hzA ↦ Or.inl (Or.inl ⟨⟨hzB, hzA⟩, hzY⟩))
        · exact Or.inl (Or.inr hzX)
    rwa [hset2] at hM_base2

/-- Base-circuit single-element exchange property: for any base `B` and circuit `C` of a matroid
`M` and any element `b ∈ B ∩ C`, there exists `a ∈ C \ B` such that `insert a (B \ {b})` is a base
of `M`. -/
theorem exists_isBase_exchange_of_isCircuit {α : Type*} {M : Matroid α}
    {B C : Set α} {b : α} (hB : M.IsBase B) (hC : M.IsCircuit C) (hb : b ∈ B ∩ C) :
    ∃ a ∈ C \ B, M.IsBase (insert a (B \ {b})) := by
  by_contra! hno
  have hCB_cl : C \ B ⊆ M.closure (B \ {b}) := fun a ha ↦
    by_contra fun ha_cl ↦
      hno a ha (hB.exchange_base_of_notMem_closure hb.1 ha_cl (hC.subset_ground ha.1))
  have hBb_cl : B \ {b} ⊆ M.closure (B \ {b}) :=
    M.subset_closure (B \ {b}) (sdiff_subset.trans hB.subset_ground)
  have hCb_sub : C \ {b} ⊆ M.closure (B \ {b}) := fun x hx ↦
    (em (x ∈ B)).elim (fun hxB ↦ hBb_cl ⟨hxB, hx.2⟩) (fun hxB ↦ hCB_cl ⟨hx.1, hxB⟩)
  have hb_cl : b ∈ M.closure (B \ {b}) :=
    (M.closure_subset_closure_of_subset_closure hCb_sub)
      (hC.mem_closure_sdiff_singleton_of_mem hb.2)
  have hnot_cl : b ∉ M.closure (B \ {b}) :=
    ((hB.indep.sdiff {b}).notMem_closure_iff_of_notMem (fun h ↦ h.2 rfl)
      (hB.subset_ground hb.1)).mpr (by simpa [hb.1] using hB.indep)
  exact hnot_cl hb_cl

/-! ### 5. Exchangeability Graph, Krogdahl's Component Theorem, and Separator Decomposition -/

/-- The bipartite *exchangeability graph* `G(A)` of a matroid `M` with respect to a subset `A`
(typically a base of `M`), with vertex type `M.E`, where `u` and `v` are adjacent if and only if
one lies in `A`, the other lies outside `A`, and exchanging them in `A` produces a base of `M`. -/
def exchangeGraph {α : Type*} (M : Matroid α) (A : Set α) : SimpleGraph M.E where
  Adj u v :=
    (u.1 ∈ A ∧ v.1 ∉ A ∧ M.IsBase (insert v.1 (A \ {u.1}))) ∨
      (v.1 ∈ A ∧ u.1 ∉ A ∧ M.IsBase (insert u.1 (A \ {v.1})))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h₁ ↦ h₁.2.1 h₁.1) (fun h₂ ↦ h₂.2.1 h₂.1)⟩

/-- Unfolded adjacency relation of `exchangeGraph M A`. -/
theorem exchangeGraph_adj_def {α : Type*} (M : Matroid α) (A : Set α) (u v : M.E) :
    (exchangeGraph M A).Adj u v ↔
      (u.1 ∈ A ∧ v.1 ∉ A ∧ M.IsBase (insert v.1 (A \ {u.1}))) ∨
        (v.1 ∈ A ∧ u.1 ∉ A ∧ M.IsBase (insert u.1 (A \ {v.1}))) :=
  Iff.rfl

/-- Simp/grind characterization of adjacency in `exchangeGraph M A`. -/
@[simp, grind =]
theorem exchangeGraph_adj_iff {α : Type*} {M : Matroid α} {A : Set α} {u v : M.E} :
    (exchangeGraph M A).Adj u v ↔
      (u.1 ∈ A ∧ v.1 ∉ A ∧ M.IsBase (insert v.1 (A \ {u.1}))) ∨
        (v.1 ∈ A ∧ u.1 ∉ A ∧ M.IsBase (insert u.1 (A \ {v.1}))) :=
  Iff.rfl

/-- Oriented adjacency in `exchangeGraph M A` for `u.1 ∈ A` and `v.1 ∉ A`. -/
theorem exchangeGraph_adj_of_mem_of_notMem {α : Type*} {M : Matroid α} {A : Set α} {u v : M.E}
    (hu : u.1 ∈ A) (hv : v.1 ∉ A) :
    (exchangeGraph M A).Adj u v ↔ M.IsBase (insert v.1 (A \ {u.1})) := by
  rw [exchangeGraph_adj_iff]
  exact ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.2.2) (fun h₂ ↦ (hv h₂.1).elim),
    fun hbase ↦ Or.inl ⟨hu, hv, hbase⟩⟩

/-- Fundamental-circuit characterization of single-element basis exchange: for a base `A` of `M`,
`a ∈ A`, and `f ∈ M.E \ A`, `insert f (A \ {a})` is a base of `M` if and only if `a` belongs to the
fundamental circuit `M.fundCircuit f A`. -/
theorem isBase_insert_sdiff_singleton_iff_mem_fundCircuit {α : Type*} {M : Matroid α}
    {A : Set α} {a f : α} (hA : M.IsBase A) (ha : a ∈ A) (hf : f ∈ M.E \ A) :
    M.IsBase (insert f (A \ {a})) ↔ a ∈ M.fundCircuit f A := by
  have hfa : f ≠ a := fun h ↦ hf.2 (h ▸ ha)
  rw [hA.indep.mem_fundCircuit_iff (hA.closure_eq ▸ hf.1) hf.2, ← insert_sdiff_singleton_comm hfa]
  exact ⟨IsBase.indep, hA.exchange_isBase_of_indep hf.2⟩

private theorem circuitRel_of_exchangeGraph_adj {α : Type*} {M : Matroid α} {A : Set α}
    (hA : M.IsBase A) {u v : M.E} (hadj : (exchangeGraph M A).Adj u v) :
    M.CircuitRel u.1 v.1 := by
  rcases hadj with ⟨huA, hvA, hbase⟩ | ⟨hvA, huA, hbase⟩
  · have hu_fc : u.1 ∈ M.fundCircuit v.1 A :=
      (isBase_insert_sdiff_singleton_iff_mem_fundCircuit hA huA ⟨v.2, hvA⟩).mp hbase
    exact (hA.fundCircuit_isCircuit v.2 hvA).circuitRel hu_fc (M.mem_fundCircuit v.1 A)
  · have hv_fc : v.1 ∈ M.fundCircuit u.1 A :=
      (isBase_insert_sdiff_singleton_iff_mem_fundCircuit hA hvA ⟨u.2, huA⟩).mp hbase
    exact ((hA.fundCircuit_isCircuit u.2 huA).circuitRel hv_fc (M.mem_fundCircuit u.1 A)).symm

/-- **Krogdahl's component theorem**: for any base `A` of a finite-rank matroid `M` (including
every finite matroid `[M.Finite]`) and any ground-set elements `u, v : M.E`, `u` and `v` lie in the
same connected component of the exchangeability graph `exchangeGraph M A` if and only if they lie
in the same matroid component (`M.CircuitRel u.1 v.1`). -/
theorem exchangeGraph_reachable_iff_circuitRel {α : Type*} {M : Matroid α} [RankFinite M]
    {A : Set α} (hA : M.IsBase A) (u v : M.E) :
    (exchangeGraph M A).Reachable u v ↔ M.CircuitRel u.1 v.1 := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | @nil w => exact circuitRel_refl w.2
    | cons hadj _ ih => exact (circuitRel_of_exchangeGraph_adj hA hadj).trans ih
  · intro hrel
    let K : Set α := {w : α | ∃ hw : w ∈ M.E, (exchangeGraph M A).Reachable u ⟨w, hw⟩}
    have hKE : K ⊆ M.E := fun _ ⟨hw, _⟩ ↦ hw
    have huK : u.1 ∈ K := ⟨u.2, SimpleGraph.Reachable.refl u⟩
    have hK_cl : K ⊆ M.closure (A ∩ K) := by
      rintro w ⟨hw, hreach⟩
      by_cases hwA : w ∈ A
      · exact M.mem_closure_of_mem' ⟨hwA, hw, hreach⟩ hw
      · have hC : M.IsCircuit (M.fundCircuit w A) := hA.fundCircuit_isCircuit hw hwA
        refine M.closure_subset_closure ?_
          (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit w A))
        intro a ha
        have haA : a ∈ A :=
          (M.fundCircuit_subset_insert w A ha.1).elim (fun h ↦ (ha.2 h).elim) id
        have haE : a ∈ M.E := hA.subset_ground haA
        have hbase : M.IsBase (insert w (A \ {a})) :=
          (isBase_insert_sdiff_singleton_iff_mem_fundCircuit hA haA ⟨hw, hwA⟩).mpr ha.1
        have hadj : (exchangeGraph M A).Adj ⟨w, hw⟩ ⟨a, haE⟩ := Or.inr ⟨haA, hwA, hbase⟩
        exact ⟨haA, haE, hreach.trans hadj.reachable⟩
    have hcompl_cl : M.E \ K ⊆ M.closure (A \ K) := by
      rintro w ⟨hw, hwK⟩
      by_cases hwA : w ∈ A
      · exact M.mem_closure_of_mem' ⟨hwA, hwK⟩ hw
      · have hC : M.IsCircuit (M.fundCircuit w A) := hA.fundCircuit_isCircuit hw hwA
        refine M.closure_subset_closure ?_
          (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit w A))
        intro a ha
        have haA : a ∈ A :=
          (M.fundCircuit_subset_insert w A ha.1).elim (fun h ↦ (ha.2 h).elim) id
        have haE : a ∈ M.E := hA.subset_ground haA
        have hbase : M.IsBase (insert w (A \ {a})) :=
          (isBase_insert_sdiff_singleton_iff_mem_fundCircuit hA haA ⟨hw, hwA⟩).mpr ha.1
        have hadj : (exchangeGraph M A).Adj ⟨a, haE⟩ ⟨w, hw⟩ := Or.inl ⟨haA, hwA, hbase⟩
        exact ⟨haA, fun ⟨_, hreach_a⟩ ↦ hwK ⟨hw, hreach_a.trans hadj.reachable⟩⟩
    have hrk_K : M.rk K = (A ∩ K).ncard := by
      have hle₁ : M.rk (A ∩ K) ≤ M.rk K := M.rk_mono inter_subset_right
      have hle₂ : M.rk K ≤ M.rk (A ∩ K) := by
        simpa only [M.rk_closure_eq] using M.rk_mono hK_cl
      rw [le_antisymm hle₂ hle₁, (hA.indep.inter_right K).rk_eq_ncard]
    have hrk_compl : M.rk (M.E \ K) = (A \ K).ncard := by
      have hle₁ : M.rk (A \ K) ≤ M.rk (M.E \ K) :=
        M.rk_mono (sdiff_subset_sdiff_left hA.subset_ground)
      have hle₂ : M.rk (M.E \ K) ≤ M.rk (A \ K) := by
        simpa only [M.rk_closure_eq] using M.rk_mono hcompl_cl
      rw [le_antisymm hle₂ hle₁, (hA.indep.sdiff K).rk_eq_ncard]
    have hK_sep : M.IsSeparator K := by
      refine isSeparator_iff_rk_add_rk_compl_eq_rank.mpr ⟨hKE, ?_⟩
      rw [hrk_K, hrk_compl, ncard_inter_add_ncard_sdiff_eq_ncard A K hA.finite, hA.ncard_eq_rank]
    obtain ⟨hv', hreach_v⟩ := hK_sep.mem_of_circuitRel huK hrel
    have hv_eq : (⟨v.1, hv'⟩ : M.E) = v := Subtype.ext rfl
    rwa [hv_eq] at hreach_v

/-- Restricting any base `B` of `M` to a separator `K` yields a basis of `K` in `M`. -/
theorem isBasis_inter_of_isSeparator {α : Type*} {M : Matroid α} {K B : Set α}
    (hK : M.IsSeparator K) (hB : M.IsBase B) :
    M.IsBasis (B ∩ K) K := by
  rw [← isBase_restrict_iff hK.subset_ground, isBase_iff_maximal_indep, maximal_subset_iff]
  refine ⟨restrict_indep_iff.mpr ⟨hB.indep.inter_right K, inter_subset_right⟩,
    fun I hI hBK_sub ↦ ?_⟩
  obtain ⟨hI_ind, hIK⟩ := restrict_indep_iff.mp hI
  let J : Set α := I ∪ (B \ K)
  have hJK : J ∩ K = I := by
    ext x
    simp only [J, mem_inter_iff, mem_union, mem_sdiff]
    exact ⟨fun ⟨h, hxK⟩ ↦ h.elim id fun hBK ↦ (hBK.2 hxK).elim, fun hxI ↦ ⟨Or.inl hxI, hIK hxI⟩⟩
  have hJsdiff : J \ K = B \ K := by
    ext x
    simp only [J, mem_sdiff, mem_union]
    exact ⟨fun ⟨h, hxK⟩ ↦ h.elim (fun hxI ↦ (hxK (hIK hxI)).elim) id,
      fun hBK ↦ ⟨Or.inr hBK, hBK.2⟩⟩
  have hJ_ind : M.Indep J := hK.indep_iff.mpr ⟨hJK.symm ▸ hI_ind, hJsdiff.symm ▸ hB.indep.sdiff K⟩
  have hBJ : B ⊆ J := fun x hxB ↦
    (em (x ∈ K)).elim (fun hxK ↦ Or.inl (hBK_sub ⟨hxB, hxK⟩)) (fun hxK ↦ Or.inr ⟨hxB, hxK⟩)
  have hEq : B = J := hB.eq_of_subset_indep hJ_ind hBJ
  rw [hEq, hJK]

/-- Restricting any base `B` of `M` to a separator `K` yields a base of the restriction `M ↾ K`. -/
theorem isBase_restrict_inter_of_isSeparator {α : Type*} {M : Matroid α} {K B : Set α}
    (hK : M.IsSeparator K) (hB : M.IsBase B) :
    (M ↾ K).IsBase (B ∩ K) :=
  (isBase_restrict_iff hK.subset_ground).mpr (isBasis_inter_of_isSeparator hK hB)

/-- Component/separator base size invariance: for every separator `K` of `M` and every base `B` of
`M`, the intersection `B ∩ K` has cardinality equal to `M.rk K`. -/
theorem ncard_inter_eq_rk_of_isSeparator {α : Type*} {M : Matroid α} {K B : Set α}
    (hK : M.IsSeparator K) (hB : M.IsBase B) :
    (B ∩ K).ncard = M.rk K :=
  (isBasis_inter_of_isSeparator hK hB).rk_eq_ncard.symm

/-- Any two bases `A` and `B` of `M` meet every separator `K` of `M` in sets of equal
cardinality. -/
theorem ncard_inter_eq_ncard_inter_of_isSeparator {α : Type*} {M : Matroid α} {K A B : Set α}
    (hK : M.IsSeparator K) (hA : M.IsBase A) (hB : M.IsBase B) :
    (A ∩ K).ncard = (B ∩ K).ncard := by
  rw [ncard_inter_eq_rk_of_isSeparator hK hA, ncard_inter_eq_rk_of_isSeparator hK hB]

/-- Connected component `{y ∈ M.E | M.CircuitRel x y}` of an element `x` in a matroid `M`. -/
def matroidComponent {α : Type*} (M : Matroid α) (x : α) : Set α :=
  {y ∈ M.E | M.CircuitRel x y}

/-- Unfolded definition of `matroidComponent`. -/
theorem matroidComponent_def {α : Type*} (M : Matroid α) (x : α) :
    matroidComponent M x = {y ∈ M.E | M.CircuitRel x y} :=
  rfl

/-- Membership characterization for `matroidComponent M x`. -/
@[simp, grind =]
theorem mem_matroidComponent_iff {α : Type*} {M : Matroid α} {x y : α} :
    y ∈ matroidComponent M x ↔ y ∈ M.E ∧ M.CircuitRel x y :=
  Iff.rfl

/-- Every matroid component is contained in `M.E`. -/
theorem matroidComponent_subset_ground {α : Type*} (M : Matroid α) (x : α) :
    matroidComponent M x ⊆ M.E :=
  fun _ hy ↦ hy.1

/-- Every ground-set element `x ∈ M.E` belongs to its own matroid component. -/
theorem mem_matroidComponent_self {α : Type*} {M : Matroid α} {x : α} (hx : x ∈ M.E) :
    x ∈ matroidComponent M x :=
  ⟨hx, circuitRel_refl hx⟩

/-- In any finitary matroid `M`, `matroidComponent M x` is a separator of `M`. -/
theorem matroidComponent_isSeparator {α : Type*} (M : Matroid α) [Finitary M] (x : α) :
    M.IsSeparator (matroidComponent M x) :=
  M.isSeparator_setOf_circuitRel x

/-- Two matroid components in a finitary matroid are either equal or disjoint. -/
theorem matroidComponent_eq_or_disjoint {α : Type*} (M : Matroid α) [Finitary M] (x y : α) :
    matroidComponent M x = matroidComponent M y ∨
      Disjoint (matroidComponent M x) (matroidComponent M y) := by
  by_cases hdj : Disjoint (matroidComponent M x) (matroidComponent M y)
  · exact Or.inr hdj
  · obtain ⟨z, ⟨_, hxz⟩, ⟨_, hyz⟩⟩ := not_disjoint_iff.mp hdj
    have hxy : M.CircuitRel x y := hxz.trans hyz.symm
    refine Or.inl (Set.ext fun w ↦ ?_)
    simp only [mem_matroidComponent_iff]
    exact ⟨fun ⟨hw, hxw⟩ ↦ ⟨hw, hxy.symm.trans hxw⟩, fun ⟨hw, hyw⟩ ↦ ⟨hw, hxy.trans hyw⟩⟩

/-- Componentwise base decomposition: in any finitary matroid `M`, a subset `B ⊆ M.E` is a base of
`M` if and only if `B ∩ matroidComponent M x` is a base of `M ↾ matroidComponent M x` for every
`x ∈ M.E`. -/
theorem isBase_iff_forall_matroidComponent {α : Type*} {M : Matroid α} [Finitary M] {B : Set α}
    (hBE : B ⊆ M.E) :
    M.IsBase B ↔ ∀ x ∈ M.E, (M ↾ matroidComponent M x).IsBase (B ∩ matroidComponent M x) := by
  refine ⟨fun hB x _ ↦ isBase_restrict_inter_of_isSeparator (matroidComponent_isSeparator M x) hB,
    fun hcomp ↦ ?_⟩
  have hbas : ∀ x ∈ M.E, M.IsBasis (B ∩ matroidComponent M x) (matroidComponent M x) :=
    fun x hx ↦ (isBase_restrict_iff (matroidComponent_subset_ground M x)).mp (hcomp x hx)
  have hB_ind : M.Indep B := by
    by_contra hnot_ind
    obtain ⟨C, hCB, hC⟩ := ((not_indep_iff hBE).mp hnot_ind).exists_isCircuit_subset
    obtain ⟨x, hxC⟩ := hC.nonempty
    have hxE : x ∈ M.E := hC.subset_ground hxC
    have hC_sub : C ⊆ B ∩ matroidComponent M x := fun y hyC ↦
      ⟨hCB hyC, hC.subset_ground hyC, hC.circuitRel hxC hyC⟩
    exact hC.not_indep ((hbas x hxE).indep.subset hC_sub)
  refine hB_ind.isBase_of_ground_subset_closure fun x hxE ↦ ?_
  exact M.closure_mono inter_subset_left
    ((hbas x hxE).subset_closure (mem_matroidComponent_self hxE))

/-- Every base `B` of a finitary matroid `M` intersects each component `matroidComponent M x` in a
set of cardinality `M.rk (matroidComponent M x)`. -/
theorem ncard_inter_matroidComponent_eq_rk {α : Type*} {M : Matroid α} [Finitary M] {B : Set α}
    (hB : M.IsBase B) (x : α) :
    (B ∩ matroidComponent M x).ncard = M.rk (matroidComponent M x) :=
  ncard_inter_eq_rk_of_isSeparator (matroidComponent_isSeparator M x) hB

/-! ### 6. The Kemperman–Scherk Sumset Theorem -/

/-- **Kemperman–Scherk theorem**: if `P` and `Q` are finite subsets of an additive commutative
group `G` and `g : G` admits a unique representation `pq.1 + pq.2 = g` with `pq.1 ∈ P` and
`pq.2 ∈ Q`, then `P.ncard + Q.ncard - 1 ≤ (P + Q).ncard`. -/
theorem kemperman_scherk {G : Type*} [AddCommGroup G] {P Q : Set G} {g : G}
    (hP : P.Finite) (hQ : Q.Finite)
    (huniq : ∃! pq : G × G, pq.1 ∈ P ∧ pq.2 ∈ Q ∧ pq.1 + pq.2 = g) :
    P.ncard + Q.ncard - 1 ≤ (P + Q).ncard := by
  obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀, hpq₀⟩, huniq_eq⟩ := huniq
  have hg : g ∈ P + Q := mem_add.mpr ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩
  have hfiber : {pq ∈ P ×ˢ Q | pq.1 + pq.2 = g} = {(p₀, q₀)} := by
    ext pq
    simp only [mem_ofPred_eq, mem_prod, mem_singleton_iff]
    exact ⟨fun ⟨⟨hp, hq⟩, hpq⟩ ↦ huniq_eq pq ⟨hp, hq, hpq⟩,
      fun h ↦ h ▸ ⟨⟨hp₀, hq₀⟩, hpq₀⟩⟩
  have hconv : P.addConvolution Q g = 1 := by
    rw [Set.addConvolution_apply, hfiber, ncard_singleton]
  have hkw := Set.ncard_add_ncard_sub_addConvolution_le_ncard_add hP hQ hg
  rwa [hconv] at hkw

/-- Explicit two-variable form of the **Kemperman–Scherk theorem**: if `p₀ ∈ P` and `q₀ ∈ Q`
satisfy `p₀ + q₀ = g` and every `p ∈ P`, `q ∈ Q` with `p + q = g` satisfies `p = p₀ ∧ q = q₀`, then
`P.ncard + Q.ncard - 1 ≤ (P + Q).ncard`. -/
theorem kemperman_scherk_of_unique_add {G : Type*} [AddCommGroup G] {P Q : Set G}
    {p₀ q₀ g : G} (hP : P.Finite) (hQ : Q.Finite) (hp₀ : p₀ ∈ P) (hq₀ : q₀ ∈ Q)
    (hsum : p₀ + q₀ = g)
    (huniq : ∀ p ∈ P, ∀ q ∈ Q, p + q = g → p = p₀ ∧ q = q₀) :
    P.ncard + Q.ncard - 1 ≤ (P + Q).ncard :=
  kemperman_scherk hP hQ
    ⟨(p₀, q₀), ⟨hp₀, hq₀, hsum⟩,
      fun ⟨p, q⟩ ⟨hp, hq, hpq⟩ ↦ Prod.ext (huniq p hp q hq hpq).1 (huniq p hp q hq hpq).2⟩

end Papers.arxiv_2610_32798
