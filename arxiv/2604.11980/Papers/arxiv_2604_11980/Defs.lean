module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington Cordeiro, Maria José Pacifico,
   Xuan Zhang, "Mean dimension of general iterated function systems", arXiv:2604.11980,
   https://arxiv.org/abs/2604.11980. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.11980/README.md.
-/

public import PaperLib.Dynamics.TopologicalEntropy.MetricMeanDimension
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import Mathlib.Topology.PartialHomeomorph.Basic

import Mathlib.Order.Zorn

/-!
# Generalized Iterated Function Systems, Optimal Realizations, Entropy, and Metric Mean Dimension

This module formalizes the foundational objects and metric complexity invariants for generalized
iterated function systems in the sense of Denker and Yuri, under standard Lean axioms.

Given a topological or metric space `X`, a `FunctionSystem X` consists of a family of partial
homeomorphisms `v : PartialHomeomorph X X` with closed domains `v.source`, satisfying
`IsIteratedFunctionSystem` when some `O ⊆ X` witnesses a nonempty forward-trapped image union
`∅ ≠ ⋃ v ∈ 𝔙, v '' (v.source ∩ O) ⊆ ⋃ v ∈ 𝔙, v.source ∩ O`. Any finite tuple of homeomorphisms on
nonempty compact metric spaces embeds isometrically into an iterated optimal Gromov–Hausdorff
coupling to form an iterated function system on a single ambient compact metric space.

On the admissible state-path space `orbitSpace 𝔙` (`Ψ(X)`), we define `(n, ε)`-spanning and
`(n, ε)`-separated sets, prove the Bowen–Dinaburg cardinality sandwich via Zorn's lemma and
pigeonhole injection (allowing infinite cardinalities in `ℕ∞`), define topological entropy and
upper/lower metric mean dimensions in `ℝ≥0∞` via `enatLog : ℕ∞ → ℝ≥0∞` (`⊤ ↦ ⊤`), prove existence
and coincidence of the spanning and separated scale limits, prove vanishing of metric mean dimension
under finite topological entropy, and bridge singleton global homeomorphism systems to `Dynamics`.

## Main declarations

- `Papers.«arxiv-2604.11980».partialHomeomorphTrans`,
  `Papers.«arxiv-2604.11980».partialHomeomorphIter`, `Papers.«arxiv-2604.11980».FunctionSystem`,
  `Papers.«arxiv-2604.11980».FunctionSystem.ofHomeomorphs`,
  `Papers.«arxiv-2604.11980».FunctionSystem.singleton`,
  `Papers.«arxiv-2604.11980».IsIteratedFunctionSystem`.
- `Papers.«arxiv-2604.11980».Realization`, `Papers.«arxiv-2604.11980».IsOptimalRealization`,
  `Papers.«arxiv-2604.11980».optimalRealization`, `Papers.«arxiv-2604.11980».tupleOptimalSpace`,
  `Papers.«arxiv-2604.11980».tupleOptimalEmb`,
  `Papers.«arxiv-2604.11980».partialHomeomorphOfIsometry`,
  `Papers.«arxiv-2604.11980».optimalRealizationFunctionSystem`.
- `Papers.«arxiv-2604.11980».IFSPath`, `Papers.«arxiv-2604.11980».pathComp`,
  `Papers.«arxiv-2604.11980».pathCompRange`, `Papers.«arxiv-2604.11980».admissiblePaths`,
  `Papers.«arxiv-2604.11980».admissibleDomain`, `Papers.«arxiv-2604.11980».orbitSet`,
  `Papers.«arxiv-2604.11980».orbitSpace`,
  `Papers.«arxiv-2604.11980».orbitSpace_nonempty_of_isIteratedFunctionSystem`.
- `Papers.«arxiv-2604.11980».orbitDynDist`, `Papers.«arxiv-2604.11980».IsSpanningSet`,
  `Papers.«arxiv-2604.11980».minSpanCard`, `Papers.«arxiv-2604.11980».IsSeparatedSet`,
  `Papers.«arxiv-2604.11980».maxSepCard`, `Papers.«arxiv-2604.11980».enatLog`,
  `Papers.«arxiv-2604.11980».scaleEntropySpan`, `Papers.«arxiv-2604.11980».scaleEntropySep`,
  `Papers.«arxiv-2604.11980».topEntropy`, `Papers.«arxiv-2604.11980».upperMetricMeanDim`,
  `Papers.«arxiv-2604.11980».lowerMetricMeanDim`.

## Source correspondence

Corresponds to the first half of Section 2 (`MeanIFS_Submeter.tex`, lines 127–193) of
`arXiv:2604.11980`: lines 128–133 (`FunctionSystem`, `IsIteratedFunctionSystem`), Example 2.1 on
lines 134–144 (`Realization`, `IsOptimalRealization`, `optimalRealization`,
`optimalRealizationFunctionSystem`), lines 146–163 (`IFSPath`, `pathComp`, `pathCompRange`,
`admissiblePaths`, `admissibleDomain`, `orbitSet`, `orbitSpace`,
`orbitSpace_nonempty_of_isIteratedFunctionSystem`), lines 163–189 (`IsSpanningSet`, `minSpanCard`,
`IsSeparatedSet`, `maxSepCard`, `topEntropy`, `upperMetricMeanDim`, `lowerMetricMeanDim`), and
Remark 2.2 on lines 190–192 (`upperMetricMeanDim_eq_zero_of_topEntropy_lt_top`,
`lowerMetricMeanDim_eq_zero_of_topEntropy_lt_top`).
-/

@[expose] public section

namespace Papers.arxiv_2604_11980

open Set Filter Topology
open scoped NNReal ENNReal

universe u v

/-! ## Section 1: Composition of Partial Homeomorphisms and Function Systems -/

section PartialHomeomorphComp
variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- Composition of partial homeomorphisms `e₁` (first) and `e₂` (second) on
`e₁.source ∩ e₁ ⁻¹' e₂.source`. -/
def partialHomeomorphTrans (e₁ : PartialHomeomorph X Y) (e₂ : PartialHomeomorph Y Z) :
    PartialHomeomorph X Z where
  toPartialEquiv := e₁.toPartialEquiv.trans e₂.toPartialEquiv
  continuousOn_toFun := by
    exact e₂.continuousOn.comp (e₁.continuousOn.mono inter_subset_left) fun _ hx ↦ hx.2
  continuousOn_invFun := by
    exact e₁.continuousOn_symm.comp (e₂.continuousOn_symm.mono inter_subset_left) fun _ hx ↦ hx.2

/-- Underlying `PartialEquiv` of `partialHomeomorphTrans`. -/
@[simp, grind =] theorem partialHomeomorphTrans_toPartialEquiv (e₁ : PartialHomeomorph X Y)
    (e₂ : PartialHomeomorph Y Z) :
    (partialHomeomorphTrans e₁ e₂).toPartialEquiv = e₁.toPartialEquiv.trans e₂.toPartialEquiv :=
  rfl
/-- Pointwise evaluation `(e₁ ≫ e₂) x = e₂ (e₁ x)`. -/
@[simp, grind =] theorem partialHomeomorphTrans_apply (e₁ : PartialHomeomorph X Y)
    (e₂ : PartialHomeomorph Y Z) (x : X) : partialHomeomorphTrans e₁ e₂ x = e₂ (e₁ x) := rfl
/-- Inverse of `partialHomeomorphTrans` as reverse composition of inverses. -/
@[simp, grind =] theorem partialHomeomorphTrans_symm (e₁ : PartialHomeomorph X Y)
    (e₂ : PartialHomeomorph Y Z) :
    (partialHomeomorphTrans e₁ e₂).symm = partialHomeomorphTrans e₂.symm e₁.symm := rfl
/-- Domain of `partialHomeomorphTrans e₁ e₂`. -/
@[simp, grind =] theorem partialHomeomorphTrans_source (e₁ : PartialHomeomorph X Y)
    (e₂ : PartialHomeomorph Y Z) :
    (partialHomeomorphTrans e₁ e₂).source = e₁.source ∩ e₁ ⁻¹' e₂.source := rfl
/-- Target of `partialHomeomorphTrans e₁ e₂`. -/
@[simp, grind =] theorem partialHomeomorphTrans_target (e₁ : PartialHomeomorph X Y)
    (e₂ : PartialHomeomorph Y Z) :
    (partialHomeomorphTrans e₁ e₂).target = e₂.target ∩ e₂.symm ⁻¹' e₁.target := rfl
/-- Associativity of `partialHomeomorphTrans`. -/
theorem partialHomeomorphTrans_assoc (e₁ : PartialHomeomorph W X) (e₂ : PartialHomeomorph X Y)
    (e₃ : PartialHomeomorph Y Z) :
    partialHomeomorphTrans (partialHomeomorphTrans e₁ e₂) e₃ =
      partialHomeomorphTrans e₁ (partialHomeomorphTrans e₂ e₃) :=
  PartialHomeomorph.toPartialEquiv_injective (PartialEquiv.trans_assoc _ _ _)
/-- Right identity law for `partialHomeomorphTrans` with `PartialHomeomorph.refl`. -/
@[simp, grind =] theorem partialHomeomorphTrans_refl (e : PartialHomeomorph X Y) :
    partialHomeomorphTrans e (PartialHomeomorph.refl Y) = e :=
  PartialHomeomorph.toPartialEquiv_injective (PartialEquiv.trans_refl _)
/-- Left identity law for `partialHomeomorphTrans` with `PartialHomeomorph.refl`. -/
@[simp, grind =] theorem refl_partialHomeomorphTrans (e : PartialHomeomorph X Y) :
    partialHomeomorphTrans (PartialHomeomorph.refl X) e = e :=
  PartialHomeomorph.toPartialEquiv_injective (PartialEquiv.refl_trans _)
/-- Closedness of domains is preserved under `partialHomeomorphTrans`. -/
theorem isClosed_partialHomeomorphTrans_source {e₁ : PartialHomeomorph X Y}
    {e₂ : PartialHomeomorph Y Z} (h₁ : IsClosed e₁.source) (h₂ : IsClosed e₂.source) :
    IsClosed (partialHomeomorphTrans e₁ e₂).source :=
  e₁.continuousOn.preimage_isClosed_of_isClosed h₁ h₂

/-- `n`-fold iterate of a partial homeomorphism `v : PartialHomeomorph X X`. -/
def partialHomeomorphIter (v : PartialHomeomorph X X) : ℕ → PartialHomeomorph X X
  | 0 => PartialHomeomorph.refl X
  | n + 1 => partialHomeomorphTrans (partialHomeomorphIter v n) v
/-- Zero iterate of `v` is `PartialHomeomorph.refl X`. -/
@[simp, grind =] theorem partialHomeomorphIter_zero (v : PartialHomeomorph X X) :
    partialHomeomorphIter v 0 = PartialHomeomorph.refl X := rfl
/-- Successor iterate of `v` composes `partialHomeomorphIter v n` followed by `v`. -/
@[simp, grind =] theorem partialHomeomorphIter_succ (v : PartialHomeomorph X X) (n : ℕ) :
    partialHomeomorphIter v (n + 1) = partialHomeomorphTrans (partialHomeomorphIter v n) v := rfl
/-- If `v.source` is closed, every iterate `partialHomeomorphIter v n` has closed domain. -/
theorem isClosed_partialHomeomorphIter_source {v : PartialHomeomorph X X} (hv : IsClosed v.source)
    (n : ℕ) : IsClosed (partialHomeomorphIter v n).source := by
  induction n with
  | zero => exact isClosed_univ
  | succ _ ih => exact isClosed_partialHomeomorphTrans_source ih hv

end PartialHomeomorphComp

section FunctionSystems

/-- Generalized function system on a topological space `X`: a family of partial homeomorphisms of
`X` whose domains `v.source` are closed subsets of `X`. -/
structure FunctionSystem (X : Type*) [TopologicalSpace X] where
  /-- Family of partial homeomorphisms belonging to the function system. -/
  maps : Set (PartialHomeomorph X X)
  /-- Closedness of the domain `v.source` for every `v ∈ maps`. -/
  isClosed_source : ∀ v ∈ maps, IsClosed v.source

instance instSetLikeFunctionSystem (X : Type*) [TopologicalSpace X] :
    SetLike (FunctionSystem X) (PartialHomeomorph X X) where
  coe 𝔙 := 𝔙.maps
  coe_injective 𝔙₁ 𝔙₂ h := by cases 𝔙₁; cases 𝔙₂; congr

namespace FunctionSystem
variable {X : Type*} [TopologicalSpace X]

/-- Extensionality for `FunctionSystem X` via membership of partial homeomorphisms. -/
@[ext] theorem ext {𝔙₁ 𝔙₂ : FunctionSystem X} (h : ∀ v, v ∈ 𝔙₁ ↔ v ∈ 𝔙₂) : 𝔙₁ = 𝔙₂ :=
  SetLike.ext h
/-- Membership in `𝔙.maps` coincides with `SetLike` membership `v ∈ 𝔙`. -/
@[simp, grind =] theorem mem_maps_iff {𝔙 : FunctionSystem X} {v : PartialHomeomorph X X} :
    v ∈ 𝔙.maps ↔ v ∈ 𝔙 := Iff.rfl
/-- Coercion to `Set (PartialHomeomorph X X)` unfolds to `𝔙.maps`. -/
theorem coe_maps (𝔙 : FunctionSystem X) : (𝔙 : Set (PartialHomeomorph X X)) = 𝔙.maps := rfl
/-- Membership in a constructed `FunctionSystem` reduces to membership in its `maps` field. -/
@[simp, grind =] theorem mem_mk_iff {S : Set (PartialHomeomorph X X)}
    {hS : ∀ v ∈ S, IsClosed v.source} {v : PartialHomeomorph X X} :
    v ∈ (⟨S, hS⟩ : FunctionSystem X) ↔ v ∈ S := Iff.rfl
/-- Every partial homeomorphism `v ∈ 𝔙` has closed domain `v.source`. -/
theorem isClosed_source_of_mem {𝔙 : FunctionSystem X} {v : PartialHomeomorph X X} (hv : v ∈ 𝔙) :
    IsClosed v.source := 𝔙.isClosed_source v hv
/-- On a compact space `X`, every `v ∈ 𝔙` has compact domain `v.source`. -/
theorem isCompact_source [CompactSpace X] {𝔙 : FunctionSystem X} {v : PartialHomeomorph X X}
    (hv : v ∈ 𝔙) : IsCompact v.source := (𝔙.isClosed_source_of_mem hv).isCompact
/-- On a compact space `X`, every `v ∈ 𝔙` has compact image `v.target = v '' v.source`. -/
theorem isCompact_target [CompactSpace X] {𝔙 : FunctionSystem X} {v : PartialHomeomorph X X}
    (hv : v ∈ 𝔙) : IsCompact v.target :=
  v.image_source_eq_target ▸ (𝔙.isCompact_source hv).image_of_continuousOn v.continuousOn
/-- On a compact Hausdorff space `X`, every `v ∈ 𝔙` has closed target `v.target`. -/
theorem isClosed_target [CompactSpace X] [T2Space X] {𝔙 : FunctionSystem X}
    {v : PartialHomeomorph X X} (hv : v ∈ 𝔙) : IsClosed v.target := (𝔙.isCompact_target hv).isClosed

/-- Function system generated by any set `S` of global homeomorphisms `X ≃ₜ X`. -/
def ofHomeomorphs (S : Set (X ≃ₜ X)) : FunctionSystem X where
  maps := Homeomorph.toPartialHomeomorph '' S
  isClosed_source := by rintro _ ⟨_, _, rfl⟩; simp [Homeomorph.toPartialHomeomorph_source]
/-- Definitional unfolding of `FunctionSystem.ofHomeomorphs`. -/
theorem ofHomeomorphs_def (S : Set (X ≃ₜ X)) :
    (ofHomeomorphs S).maps = Homeomorph.toPartialHomeomorph '' S := rfl
/-- Membership in `FunctionSystem.ofHomeomorphs S`. -/
@[simp, grind =] theorem mem_ofHomeomorphs_iff {S : Set (X ≃ₜ X)} {v : PartialHomeomorph X X} :
    v ∈ ofHomeomorphs S ↔ ∃ f ∈ S, f.toPartialHomeomorph = v := Iff.rfl

/-- Function system generated by a single global homeomorphism `f : X ≃ₜ X`. -/
def singleton (f : X ≃ₜ X) : FunctionSystem X := ofHomeomorphs {f}
/-- Definitional unfolding of `FunctionSystem.singleton`. -/
theorem singleton_def (f : X ≃ₜ X) : singleton f = ofHomeomorphs {f} := rfl
/-- Membership in `FunctionSystem.singleton f` holds iff `v = f.toPartialHomeomorph`. -/
@[simp, grind =] theorem mem_singleton_iff {f : X ≃ₜ X} {v : PartialHomeomorph X X} :
    v ∈ singleton f ↔ v = f.toPartialHomeomorph := by simp [singleton, eq_comm]

/-- A generalized function system `𝔙` is an iterated function system if some `O ⊆ X` satisfies
`∅ ≠ ⋃ v ∈ 𝔙, v '' (v.source ∩ O) ⊆ ⋃ v ∈ 𝔙, v.source ∩ O`. -/
def IsIteratedFunctionSystem (𝔙 : FunctionSystem X) : Prop :=
  ∃ O : Set X,
    (⋃ v ∈ 𝔙, v '' (v.source ∩ O)).Nonempty ∧
      (⋃ v ∈ 𝔙, v '' (v.source ∩ O)) ⊆ ⋃ v ∈ 𝔙, v.source ∩ O

end FunctionSystem

export FunctionSystem (IsIteratedFunctionSystem)

variable {X : Type*} [TopologicalSpace X]

/-- Definitional unfolding of `IsIteratedFunctionSystem`. -/
theorem isIteratedFunctionSystem_def (𝔙 : FunctionSystem X) :
    𝔙.IsIteratedFunctionSystem =
      ∃ O : Set X,
        (⋃ v ∈ 𝔙, v '' (v.source ∩ O)).Nonempty ∧
          (⋃ v ∈ 𝔙, v '' (v.source ∩ O)) ⊆ ⋃ v ∈ 𝔙, v.source ∩ O := rfl
/-- Unfolding equivalence for `IsIteratedFunctionSystem`. -/
@[simp, grind =] theorem isIteratedFunctionSystem_iff (𝔙 : FunctionSystem X) :
    𝔙.IsIteratedFunctionSystem ↔
      ∃ O : Set X,
        (⋃ v ∈ 𝔙, v '' (v.source ∩ O)).Nonempty ∧
          (⋃ v ∈ 𝔙, v '' (v.source ∩ O)) ⊆ ⋃ v ∈ 𝔙, v.source ∩ O := Iff.rfl

/-- Criterion for `IsIteratedFunctionSystem` with witness `O = Set.univ`. -/
theorem isIteratedFunctionSystem_of_target_subset_iUnion {𝔙 : FunctionSystem X}
    (hne : ∃ v ∈ 𝔙, v.source.Nonempty) (htarget : ∀ v ∈ 𝔙, v.target ⊆ ⋃ w ∈ 𝔙, w.source) :
    𝔙.IsIteratedFunctionSystem := by
  obtain ⟨v₀, hv₀, x₀, hx₀s⟩ := hne
  refine ⟨Set.univ, ⟨v₀ x₀, mem_biUnion hv₀ ⟨x₀, ⟨hx₀s, mem_univ x₀⟩, rfl⟩⟩, fun y hy ↦ ?_⟩
  obtain ⟨v, hv, x, ⟨hxs, -⟩, rfl⟩ := mem_iUnion₂.mp hy
  obtain ⟨w, hw, hvw⟩ := mem_iUnion₂.mp (htarget v hv (v.map_source hxs))
  exact mem_biUnion hw ⟨hvw, mem_univ _⟩

/-- Any nonempty family of global homeomorphisms on a nonempty space forms an IFS. -/
theorem isIteratedFunctionSystem_ofHomeomorphs [Nonempty X] {S : Set (X ≃ₜ X)} (hS : S.Nonempty) :
    (FunctionSystem.ofHomeomorphs S).IsIteratedFunctionSystem := by
  obtain ⟨f, hf⟩ := hS
  refine isIteratedFunctionSystem_of_target_subset_iUnion
    ⟨f.toPartialHomeomorph, ⟨f, hf, rfl⟩, by simp [Homeomorph.toPartialHomeomorph_source]⟩ ?_
  rintro _ ⟨g, hg, rfl⟩ _ -
  exact mem_biUnion (x := g.toPartialHomeomorph) ⟨g, hg, rfl⟩
    (by simp [Homeomorph.toPartialHomeomorph_source])

/-- A single global homeomorphism on a nonempty space forms an iterated function system. -/
theorem isIteratedFunctionSystem_singleton [Nonempty X] (f : X ≃ₜ X) :
    (FunctionSystem.singleton f).IsIteratedFunctionSystem :=
  isIteratedFunctionSystem_ofHomeomorphs (singleton_nonempty f)

end FunctionSystems

/-! ## Section 2: Gromov–Hausdorff Optimal Realizations and Induced Function Systems -/

section GromovHausdorffRealizations

/-- Gromov–Hausdorff realization of a pair of compact metric spaces `(X, Y)`. -/
structure Realization (X : Type u) (Y : Type v) [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] where
  /-- Ambient compact metric space hosting isometric copies of `X` and `Y`. -/
  carrier : Type (max u v)
  [metricSpace : MetricSpace carrier]
  [compactSpace : CompactSpace carrier]
  /-- Isometric embedding of `X` into `carrier`. -/
  inl : X → carrier
  /-- Isometric embedding of `Y` into `carrier`. -/
  inr : Y → carrier
  /-- Proof that `inl` is an isometry. -/
  isometry_inl : Isometry inl
  /-- Proof that `inr` is an isometry. -/
  isometry_inr : Isometry inr

attribute [local instance] Realization.metricSpace Realization.compactSpace

namespace Realization
variable {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]

/-- Embedded isometric copy `Set.range R.inl` of `X` inside `R.carrier`. -/
def tildeX (R : Realization X Y) : Set R.carrier := Set.range R.inl
/-- Embedded isometric copy `Set.range R.inr` of `Y` inside `R.carrier`. -/
def tildeY (R : Realization X Y) : Set R.carrier := Set.range R.inr
/-- Definitional unfolding of `Realization.tildeX`. -/
@[simp, grind =] theorem tildeX_def (R : Realization X Y) : R.tildeX = Set.range R.inl := rfl
/-- Definitional unfolding of `Realization.tildeY`. -/
@[simp, grind =] theorem tildeY_def (R : Realization X Y) : R.tildeY = Set.range R.inr := rfl
/-- Closedness of `R.tildeX`. -/
theorem isClosed_tildeX (R : Realization X Y) : IsClosed R.tildeX :=
  (isCompact_range R.isometry_inl.continuous).isClosed
/-- Closedness of `R.tildeY`. -/
theorem isClosed_tildeY (R : Realization X Y) : IsClosed R.tildeY :=
  (isCompact_range R.isometry_inr.continuous).isClosed
/-- Isometric equivalence between `X` and `R.tildeX`. -/
noncomputable def equivTildeX (R : Realization X Y) : X ≃ᵢ R.tildeX :=
  R.isometry_inl.isometryEquivOnRange
/-- Isometric equivalence between `Y` and `R.tildeY`. -/
noncomputable def equivTildeY (R : Realization X Y) : Y ≃ᵢ R.tildeY :=
  R.isometry_inr.isometryEquivOnRange

end Realization

section BinaryOptimal
variable {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

/-- A realization `R` of nonempty compact metric spaces `(X, Y)` is optimal when
`Metric.hausdorffDist R.tildeX R.tildeY = GromovHausdorff.ghDist X Y`. -/
def IsOptimalRealization (R : Realization X Y) : Prop :=
  Metric.hausdorffDist R.tildeX R.tildeY = GromovHausdorff.ghDist X Y
/-- Definitional unfolding of `IsOptimalRealization`. -/
theorem isOptimalRealization_def (R : Realization X Y) :
    IsOptimalRealization R =
      (Metric.hausdorffDist R.tildeX R.tildeY = GromovHausdorff.ghDist X Y) := rfl
/-- Unfolding equivalence for `IsOptimalRealization`. -/
@[simp, grind =] theorem isOptimalRealization_iff (R : Realization X Y) :
    IsOptimalRealization R ↔
      Metric.hausdorffDist R.tildeX R.tildeY = GromovHausdorff.ghDist X Y := Iff.rfl
/-- Every realization bounds `GromovHausdorff.ghDist X Y` from above by its Hausdorff distance. -/
theorem ghDist_le_hausdorffDist_realization (R : Realization X Y) :
    GromovHausdorff.ghDist X Y ≤ Metric.hausdorffDist R.tildeX R.tildeY :=
  GromovHausdorff.ghDist_le_hausdorffDist R.isometry_inl R.isometry_inr

end BinaryOptimal

/-- Canonical optimal realization of `(X, Y)` built from `GromovHausdorff.OptimalGHCoupling X Y`. -/
noncomputable def optimalRealization (X : Type u) (Y : Type v) [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] : Realization X Y where
  carrier := GromovHausdorff.OptimalGHCoupling X Y
  inl := GromovHausdorff.optimalGHInjl X Y
  inr := GromovHausdorff.optimalGHInjr X Y
  isometry_inl := by exact GromovHausdorff.isometry_optimalGHInjl X Y
  isometry_inr := by exact GromovHausdorff.isometry_optimalGHInjr X Y
/-- `optimalRealization X Y` achieves `Metric.hausdorffDist = GromovHausdorff.ghDist X Y`. -/
theorem isOptimalRealization_optimalRealization (X : Type u) (Y : Type v) [MetricSpace X]
    [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    IsOptimalRealization (optimalRealization X Y) := GromovHausdorff.hausdorffDist_optimal
/-- Existence of an optimal Gromov–Hausdorff realization for nonempty compact metric spaces. -/
theorem exists_isOptimalRealization (X : Type u) (Y : Type v) [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ∃ R : Realization X Y, IsOptimalRealization R :=
  ⟨optimalRealization X Y, isOptimalRealization_optimalRealization X Y⟩
/-- Infimum characterization of `GromovHausdorff.ghDist X Y` over `Realization X Y`. -/
theorem ghDist_eq_sInf_realization (X : Type u) (Y : Type v) [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    GromovHausdorff.ghDist X Y =
      sInf {r : ℝ | ∃ R : Realization X Y, Metric.hausdorffDist R.tildeX R.tildeY ≤ r} := by
  refine le_antisymm (le_csInf ⟨_, optimalRealization X Y, le_rfl⟩
    fun r ⟨R, hr⟩ ↦ (ghDist_le_hausdorffDist_realization R).trans hr) ?_
  exact csInf_le ⟨_, fun r ⟨R, hr⟩ ↦ (ghDist_le_hausdorffDist_realization R).trans hr⟩
    ⟨optimalRealization X Y, (isOptimalRealization_optimalRealization X Y).le⟩

/-- Compact nonempty metric realization hosting an `(n + 1)`-tuple of nonempty compact metric
spaces `X : Fin (n + 1) → Type u` via isometric embeddings. -/
structure TupleOptimalRealization {n : ℕ} (X : Fin (n + 1) → Type u)
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)] where
  /-- Ambient compact nonempty metric space hosting all `X i`. -/
  carrier : Type u
  [metricSpace : MetricSpace carrier]
  [compactSpace : CompactSpace carrier]
  [nonempty : Nonempty carrier]
  /-- Isometric embedding of the `i`-th factor `X i` into `carrier`. -/
  emb : ∀ i : Fin (n + 1), X i → carrier
  /-- Each `emb i` is an isometry. -/
  isometry_emb : ∀ i : Fin (n + 1), Isometry (emb i)

attribute [local instance] TupleOptimalRealization.metricSpace TupleOptimalRealization.compactSpace
  TupleOptimalRealization.nonempty

/-- Inductive optimal Gromov–Hausdorff realization for an ordered `(n + 1)`-tuple of nonempty
compact metric spaces `X : Fin (n + 1) → Type u`, iterating `OptimalGHCoupling`. -/
noncomputable def tupleOptimalRealization :
    {n : ℕ} → (X : Fin (n + 1) → Type u) → [∀ i, MetricSpace (X i)] →
      [∀ i, CompactSpace (X i)] → [∀ i, Nonempty (X i)] → TupleOptimalRealization X
  | 0, X, _, _, _ =>
    { carrier := X 0
      emb := fun i ↦ Fin.cases id (fun j : Fin 0 ↦ j.elim0) i
      isometry_emb := by intro i; exact Fin.cases isometry_id (fun j : Fin 0 ↦ j.elim0) i }
  | m + 1, X, _, _, _ =>
    let prev := tupleOptimalRealization (fun j : Fin (m + 1) ↦ X j.castSucc)
    let Y := X (Fin.last (m + 1))
    { carrier := GromovHausdorff.OptimalGHCoupling prev.carrier Y
      nonempty := ⟨GromovHausdorff.optimalGHInjr prev.carrier Y (Classical.arbitrary Y)⟩
      emb := fun i ↦ Fin.lastCases (GromovHausdorff.optimalGHInjr prev.carrier Y)
        (fun j ↦ GromovHausdorff.optimalGHInjl prev.carrier Y ∘ prev.emb j) i
      isometry_emb := by
        intro i; refine Fin.lastCases ?_ ?_ i
        · simpa only [Fin.lastCases_last] using
            GromovHausdorff.isometry_optimalGHInjr prev.carrier Y
        · intro j
          simpa only [Fin.lastCases_castSucc] using
            (GromovHausdorff.isometry_optimalGHInjl prev.carrier Y).comp (prev.isometry_emb j) }

/-- Ambient compact metric space of `tupleOptimalRealization X`. -/
abbrev tupleOptimalSpace {n : ℕ} (X : Fin (n + 1) → Type u)
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)] : Type u :=
  (tupleOptimalRealization X).carrier

/-- Canonical `i`-th isometric embedding into `tupleOptimalSpace X`. -/
noncomputable abbrev tupleOptimalEmb {n : ℕ} (X : Fin (n + 1) → Type u)
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    (i : Fin (n + 1)) : X i → tupleOptimalSpace X := (tupleOptimalRealization X).emb i

/-- Each `tupleOptimalEmb X i` is an isometry. -/
theorem isometry_tupleOptimalEmb {n : ℕ} (X : Fin (n + 1) → Type u)
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    (i : Fin (n + 1)) : Isometry (tupleOptimalEmb X i) := (tupleOptimalRealization X).isometry_emb i

/-- Partial homeomorphism on `Z` induced by an isometric embedding `ι : Y → Z` and `f : Y ≃ₜ Y`,
with `source = target = Set.range ι` and `partialHomeomorphOfIsometry hι f (ι y) = ι (f y)`. -/
noncomputable def partialHomeomorphOfIsometry {Y : Type u} {Z : Type v} [MetricSpace Y]
    [MetricSpace Z] {ι : Y → Z} (hι : Isometry ι) (f : Y ≃ₜ Y) : PartialHomeomorph Z Z :=
  let e : Y ≃ₜ Set.range ι := hι.isometryEquivOnRange.toHomeomorph
  let g : Set.range ι ≃ₜ Set.range ι := e.symm.trans (f.trans e)
  let extFun (h : Set.range ι ≃ₜ Set.range ι) (z : Z) : Z :=
    @dite Z (z ∈ Set.range ι) (Classical.propDecidable _) (fun hz ↦ (h ⟨z, hz⟩ : Z)) (fun _ ↦ z)
  { toFun := extFun g
    invFun := extFun g.symm
    source := Set.range ι
    target := Set.range ι
    map_source' := by intro z hz; dsimp only [extFun]; rw [dite_eq_left hz]; exact (g ⟨z, hz⟩).2
    map_target' := by
      intro z hz; dsimp only [extFun]; rw [dite_eq_left hz]; exact (g.symm ⟨z, hz⟩).2
    left_inv' := by
      intro z hz; dsimp only [extFun]; rw [dite_eq_left hz, dite_eq_left (g ⟨z, hz⟩).2]; simp
    right_inv' := by
      intro z hz; dsimp only [extFun]; rw [dite_eq_left hz, dite_eq_left (g.symm ⟨z, hz⟩).2]; simp
    continuousOn_toFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Set.range ι).domRestrict (extFun g) = Subtype.val ∘ g := by
        ext ⟨z, hz⟩; exact dite_eq_left hz
      rw [heq]; exact continuous_subtype_val.comp g.continuous
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Set.range ι).domRestrict (extFun g.symm) = Subtype.val ∘ g.symm := by
        ext ⟨z, hz⟩; exact dite_eq_left hz
      rw [heq]; exact continuous_subtype_val.comp g.symm.continuous }

/-- Domain of `partialHomeomorphOfIsometry hι f` is `Set.range ι`. -/
@[simp, grind =] theorem partialHomeomorphOfIsometry_source {Y : Type u} {Z : Type v}
    [MetricSpace Y] [MetricSpace Z] {ι : Y → Z} (hι : Isometry ι) (f : Y ≃ₜ Y) :
    (partialHomeomorphOfIsometry hι f).source = Set.range ι := rfl
/-- Target of `partialHomeomorphOfIsometry hι f` is `Set.range ι`. -/
@[simp, grind =] theorem partialHomeomorphOfIsometry_target {Y : Type u} {Z : Type v}
    [MetricSpace Y] [MetricSpace Z] {ι : Y → Z} (hι : Isometry ι) (f : Y ≃ₜ Y) :
    (partialHomeomorphOfIsometry hι f).target = Set.range ι := rfl

/-- `partialHomeomorphOfIsometry hι f` conjugates `f` along `ι`: `(hι, f) (ι y) = ι (f y)`. -/
@[simp] theorem partialHomeomorphOfIsometry_apply_image {Y : Type u} {Z : Type v} [MetricSpace Y]
    [MetricSpace Z] {ι : Y → Z} (hι : Isometry ι) (f : Y ≃ₜ Y) (y : Y) :
    partialHomeomorphOfIsometry hι f (ι y) = ι (f y) := by
  let e : Y ≃ₜ Set.range ι := hι.isometryEquivOnRange.toHomeomorph
  have hz : ι y ∈ Set.range ι := mem_range_self y
  have he_symm : e.symm ⟨ι y, hz⟩ = y := by apply e.injective; apply Subtype.ext; simp [e]
  change @dite Z (ι y ∈ Set.range ι) (Classical.propDecidable _)
    (fun h ↦ ((e.symm.trans (f.trans e)) ⟨ι y, h⟩ : Z)) (fun _ ↦ ι y) = ι (f y)
  rw [dite_eq_left hz]
  simp only [Homeomorph.trans_apply, he_symm]; rfl

/-- When `Y` is compact, `partialHomeomorphOfIsometry hι f` has closed domain in `Z`. -/
theorem isClosed_partialHomeomorphOfIsometry_source {Y : Type u} {Z : Type v} [MetricSpace Y]
    [CompactSpace Y] [MetricSpace Z] {ι : Y → Z} (hι : Isometry ι) (f : Y ≃ₜ Y) :
    IsClosed (partialHomeomorphOfIsometry hι f).source :=
  (isCompact_range hι.continuous).isClosed

/-- Generalized function system on `Z` induced by isometric embeddings `emb : ∀ i, X i → Z` of
compact metric spaces and homeomorphisms `f : ∀ i, X i ≃ₜ X i`. -/
noncomputable def functionSystemOfIsometries {ι : Type*} {X : ι → Type u} {Z : Type v}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [MetricSpace Z]
    {emb : ∀ i, X i → Z} (hemb : ∀ i, Isometry (emb i)) (f : ∀ i, X i ≃ₜ X i) :
    FunctionSystem Z where
  maps := Set.range fun i ↦ partialHomeomorphOfIsometry (hemb i) (f i)
  isClosed_source := by
    rintro _ ⟨i, rfl⟩; exact isClosed_partialHomeomorphOfIsometry_source (hemb i) (f i)

/-- Membership in `functionSystemOfIsometries hemb f`. -/
@[simp, grind =] theorem mem_functionSystemOfIsometries_iff {ι : Type*} {X : ι → Type u}
    {Z : Type v} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [MetricSpace Z]
    {emb : ∀ i, X i → Z} (hemb : ∀ i, Isometry (emb i)) (f : ∀ i, X i ≃ₜ X i)
    {v : PartialHomeomorph Z Z} :
    v ∈ functionSystemOfIsometries hemb f ↔
      ∃ i, partialHomeomorphOfIsometry (hemb i) (f i) = v := Iff.rfl

/-- When `ι` and each `X i` are nonempty, `functionSystemOfIsometries hemb f` is an IFS on `Z`. -/
theorem isIteratedFunctionSystem_functionSystemOfIsometries {ι : Type*} [Nonempty ι]
    {X : ι → Type u} {Z : Type v} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, Nonempty (X i)] [MetricSpace Z] {emb : ∀ i, X i → Z} (hemb : ∀ i, Isometry (emb i))
    (f : ∀ i, X i ≃ₜ X i) :
    (functionSystemOfIsometries hemb f).IsIteratedFunctionSystem := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine isIteratedFunctionSystem_of_target_subset_iUnion
    ⟨partialHomeomorphOfIsometry (hemb i₀) (f i₀), ⟨i₀, rfl⟩, Set.range_nonempty (emb i₀)⟩ ?_
  rintro _ ⟨i, rfl⟩ _ hz
  exact mem_biUnion (x := partialHomeomorphOfIsometry (hemb i) (f i)) ⟨i, rfl⟩ hz

/-- Induced IFS on `tupleOptimalSpace X` for a finite family `f : ∀ i : Fin (n + 1), X i ≃ₜ X i`. -/
noncomputable def optimalRealizationFunctionSystem {n : ℕ} {X : Fin (n + 1) → Type u}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i : Fin (n + 1), X i ≃ₜ X i) : FunctionSystem (tupleOptimalSpace X) :=
  functionSystemOfIsometries (isometry_tupleOptimalEmb X) f

/-- Every `(n + 1)`-tuple of homeomorphisms on nonempty compact metric spaces induces an IFS on
`tupleOptimalSpace X`. -/
theorem isIteratedFunctionSystem_optimalRealizationFunctionSystem {n : ℕ}
    {X : Fin (n + 1) → Type u} [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, Nonempty (X i)] (f : ∀ i : Fin (n + 1), X i ≃ₜ X i) :
    (optimalRealizationFunctionSystem f).IsIteratedFunctionSystem :=
  isIteratedFunctionSystem_functionSystemOfIsometries (isometry_tupleOptimalEmb X) f

end GromovHausdorffRealizations

/-! ## Section 3: Paths, Partial Compositions, Admissible Sets, and Orbit Space -/

section PathsAndOrbits
variable {X : Type*} [TopologicalSpace X]

/-- Infinite forward sequence of maps in `𝔙`, indexed 0-based so `σ 0` is $v_1$ and `σ (n - 1)`
is $v_n$. -/
abbrev IFSPath (𝔙 : FunctionSystem X) := ℕ → ↥𝔙

/-- Constant path `(v, v, v, …)` repeating `v ∈ 𝔙` at every step. -/
def constPath {𝔙 : FunctionSystem X} {v : PartialHomeomorph X X} (hv : v ∈ 𝔙) : IFSPath 𝔙 :=
  fun _ ↦ ⟨v, hv⟩
/-- Definitional unfolding of `constPath`. -/
theorem constPath_def {𝔙 : FunctionSystem X} {v : PartialHomeomorph X X} (hv : v ∈ 𝔙) :
    constPath hv = fun _ ↦ ⟨v, hv⟩ := rfl
/-- Evaluation of `constPath hv` at index `i`. -/
@[simp, grind =] theorem constPath_apply {𝔙 : FunctionSystem X} {v : PartialHomeomorph X X}
    (hv : v ∈ 𝔙) (i : ℕ) : (constPath hv i).1 = v := rfl

/-- Shifted path `i ↦ σ (k + i)` discarding the first `k` maps of `σ`. -/
def shiftPath {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (k : ℕ) : IFSPath 𝔙 := fun i ↦ σ (k + i)
/-- Definitional unfolding of `shiftPath`. -/
theorem shiftPath_def {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (k : ℕ) :
    shiftPath σ k = fun i ↦ σ (k + i) := rfl
/-- Evaluation of `shiftPath σ k` at step `i`. -/
@[simp, grind =] theorem shiftPath_apply {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (k i : ℕ) :
    shiftPath σ k i = σ (k + i) := rfl
/-- Shifting a path by `0` steps leaves it unchanged. -/
@[simp, grind =] theorem shiftPath_zero {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) :
    shiftPath σ 0 = σ := by funext i; simp [shiftPath]
/-- Semigroup law `shiftPath (shiftPath σ k) m = shiftPath σ (k + m)`. -/
theorem shiftPath_add {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (k m : ℕ) :
    shiftPath (shiftPath σ k) m = shiftPath σ (k + m) := by funext i; simp [shiftPath, add_assoc]
/-- Shifting a constant path leaves it unchanged. -/
@[simp, grind =] theorem shiftPath_constPath {𝔙 : FunctionSystem X} {v : PartialHomeomorph X X}
    (hv : v ∈ 𝔙) (k : ℕ) : shiftPath (constPath hv) k = constPath hv := rfl

/-- Partial homeomorphism `pathComp σ n` representing $v^{\sigma(n)} = v_n \circ \dots \circ v_1$
along `(σ 0).1, …, (σ (n - 1)).1`, with `pathComp σ 0 = refl X`. -/
def pathComp {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) : ℕ → PartialHomeomorph X X
  | 0 => PartialHomeomorph.refl X
  | n + 1 => partialHomeomorphTrans (pathComp σ n) (σ n).1
/-- Zero-step partial composition is `PartialHomeomorph.refl X`. -/
@[simp, grind =] theorem pathComp_zero {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) :
    pathComp σ 0 = PartialHomeomorph.refl X := rfl
/-- Successor-step partial composition composes `pathComp σ n` followed by `(σ n).1`. -/
@[simp, grind =] theorem pathComp_succ {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (n : ℕ) :
    pathComp σ (n + 1) = partialHomeomorphTrans (pathComp σ n) (σ n).1 := rfl
/-- One-step partial composition equals `(σ 0).1`. -/
theorem pathComp_one {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) :
    pathComp σ 1 = (σ 0).1 := refl_partialHomeomorphTrans (σ 0).1
/-- Pointwise evaluation at `n = 0`: `pathComp σ 0 x = x`. -/
theorem pathComp_zero_apply {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (x : X) :
    pathComp σ 0 x = x := rfl
/-- Pointwise evaluation at `n + 1`: `pathComp σ (n + 1) x = (σ n).1 (pathComp σ n x)`. -/
@[simp, grind =] theorem pathComp_succ_apply {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (n : ℕ)
    (x : X) : pathComp σ (n + 1) x = (σ n).1 (pathComp σ n x) := rfl
/-- Domain characterization for `pathComp σ (n + 1)`. -/
theorem mem_pathComp_succ_source_iff {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙}
    {n : ℕ} {x : X} :
    x ∈ (pathComp σ (n + 1)).source ↔
      x ∈ (pathComp σ n).source ∧ pathComp σ n x ∈ (σ n).1.source := Iff.rfl
/-- Domain of `pathComp σ 0` is `Set.univ`. -/
@[simp, grind =] theorem pathComp_zero_source {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) :
    (pathComp σ 0).source = Set.univ := rfl
/-- Antitonicity of `(pathComp σ n).source` in `n`. -/
theorem pathComp_source_anti {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) :
    Antitone fun n : ℕ ↦ (pathComp σ n).source := antitone_nat_of_succ_le fun _ ↦ inter_subset_left
/-- Along `constPath hv`, `pathComp` coincides with `partialHomeomorphIter v`. -/
@[simp, grind =] theorem pathComp_constPath {𝔙 : FunctionSystem X} {v : PartialHomeomorph X X}
    (hv : v ∈ 𝔙) (n : ℕ) : pathComp (constPath hv) n = partialHomeomorphIter v n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [ih]

/-- Cocycle addition law `pathComp σ (k + m) = pathComp σ k ≫ pathComp (shiftPath σ k) m`. -/
theorem pathComp_add {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (k m : ℕ) :
    pathComp σ (k + m) = partialHomeomorphTrans (pathComp σ k) (pathComp (shiftPath σ k) m) := by
  induction m with
  | zero => simp
  | succ _ ih => rw [← add_assoc, pathComp_succ, ih, partialHomeomorphTrans_assoc]; rfl
/-- Pointwise cocycle identity `pathComp σ (k + m) x = pathComp (shiftPath σ k) m (pathComp σ k x)`.
-/
theorem pathComp_add_apply {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (k m : ℕ) (x : X) :
    pathComp σ (k + m) x = pathComp (shiftPath σ k) m (pathComp σ k x) := by
  rw [pathComp_add]; rfl

/-- Range partial composition `pathCompRange σ m n` representing $v^{\sigma(n, m)} = v_n \circ
\dots \circ v_{m+1}$ for `m ≤ n` (and `refl X` when `n ≤ m`). -/
def pathCompRange {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (m n : ℕ) : PartialHomeomorph X X :=
  pathComp (shiftPath σ m) (n - m)
/-- Definitional unfolding of `pathCompRange`. -/
theorem pathCompRange_def {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (m n : ℕ) :
    pathCompRange σ m n = pathComp (shiftPath σ m) (n - m) := rfl
/-- At `m = 0`, `pathCompRange σ 0 n = pathComp σ n`. -/
@[simp, grind =] theorem pathCompRange_zero_left {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (n : ℕ) :
    pathCompRange σ 0 n = pathComp σ n := by simp [pathCompRange]
/-- Diagonal evaluation `pathCompRange σ m m = PartialHomeomorph.refl X`. -/
@[simp, grind =] theorem pathCompRange_self {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (m : ℕ) :
    pathCompRange σ m m = PartialHomeomorph.refl X := by simp [pathCompRange]
/-- Whenever `n ≤ m`, `pathCompRange σ m n = PartialHomeomorph.refl X`. -/
theorem pathCompRange_of_le {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) {m n : ℕ} (h : n ≤ m) :
    pathCompRange σ m n = PartialHomeomorph.refl X := by
  simp [pathCompRange, Nat.sub_eq_zero_of_le h]
/-- Right-step recursion for `pathCompRange` when `m ≤ n`. -/
theorem pathCompRange_succ_right {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) {m n : ℕ} (h : m ≤ n) :
    pathCompRange σ m (n + 1) = partialHomeomorphTrans (pathCompRange σ m n) (σ n).1 := by
  rw [pathCompRange, Nat.succ_sub h, pathComp_succ, shiftPath_apply, Nat.add_sub_of_le h]; rfl
/-- Factorization `pathComp σ n = pathComp σ m ≫ pathCompRange σ m n` for `m ≤ n`. -/
theorem pathComp_eq_trans_pathCompRange {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) {m n : ℕ}
    (h : m ≤ n) :
    pathComp σ n = partialHomeomorphTrans (pathComp σ m) (pathCompRange σ m n) := by
  conv_lhs => rw [← Nat.add_sub_of_le h]
  exact pathComp_add σ m (n - m)
/-- Cocycle law `pathCompRange σ m k ≫ pathCompRange σ k n = pathCompRange σ m n` for `m ≤ k ≤ n`.
-/
theorem pathCompRange_trans {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) {m k n : ℕ} (hmk : m ≤ k)
    (hkn : k ≤ n) :
    partialHomeomorphTrans (pathCompRange σ m k) (pathCompRange σ k n) = pathCompRange σ m n := by
  have hsub : n - m = (k - m) + (n - k) := by omega
  rw [pathCompRange, pathCompRange, pathCompRange, hsub, pathComp_add, shiftPath_add,
    Nat.add_sub_of_le hmk]
/-- Pointwise evaluation `pathCompRange σ m n (pathComp σ m x) = pathComp σ n x` for `m ≤ n`. -/
theorem pathCompRange_apply_pathComp {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) {m n : ℕ}
    (h : m ≤ n) (x : X) : pathCompRange σ m n (pathComp σ m x) = pathComp σ n x := by
  rw [pathComp_eq_trans_pathCompRange σ h]; rfl

/-- Closedness of `(pathComp σ n).source` for every path `σ` in `𝔙`. -/
theorem isClosed_pathComp_source (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) :
    IsClosed (pathComp σ n).source := by
  induction n with
  | zero => exact isClosed_univ
  | succ n ih => exact isClosed_partialHomeomorphTrans_source ih (𝔙.isClosed_source_of_mem (σ n).2)
/-- Closedness of `(pathCompRange σ m n).source` for every path `σ` in `𝔙`. -/
theorem isClosed_pathCompRange_source (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (m n : ℕ) :
    IsClosed (pathCompRange σ m n).source :=
  isClosed_pathComp_source 𝔙 (shiftPath σ m) (n - m)

/-- Set of paths `σ` admissible at `x : X` ($\Sigma_x$). -/
def admissiblePaths (𝔙 : FunctionSystem X) (x : X) : Set (IFSPath 𝔙) :=
  {σ | ∀ n : ℕ, x ∈ (pathComp σ n).source}
/-- Definitional unfolding of `admissiblePaths`. -/
theorem admissiblePaths_def (𝔙 : FunctionSystem X) (x : X) :
    admissiblePaths 𝔙 x = {σ | ∀ n : ℕ, x ∈ (pathComp σ n).source} := rfl
/-- Membership characterization for `admissiblePaths 𝔙 x`. -/
@[simp, grind =] theorem mem_admissiblePaths_iff {𝔙 : FunctionSystem X} {x : X} {σ : IFSPath 𝔙} :
    σ ∈ admissiblePaths 𝔙 x ↔ ∀ n : ℕ, x ∈ (pathComp σ n).source := Iff.rfl
/-- Equivalent characterization of `admissiblePaths 𝔙 x` quantifying over `n ≥ 1`. -/
theorem mem_admissiblePaths_iff_one_le {𝔙 : FunctionSystem X} {x : X} {σ : IFSPath 𝔙} :
    σ ∈ admissiblePaths 𝔙 x ↔ ∀ n ≥ 1, x ∈ (pathComp σ n).source :=
  ⟨fun h n _ ↦ h n, fun h n ↦ by
    cases n with
    | zero => trivial
    | succ m => exact h (m + 1) (by omega)⟩

/-- Admissible domain of a path `σ` ($\Sigma_\sigma$). -/
def admissibleDomain (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) : Set X :=
  {x | ∀ n : ℕ, x ∈ (pathComp σ n).source}
/-- Definitional unfolding of `admissibleDomain`. -/
theorem admissibleDomain_def (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) :
    admissibleDomain 𝔙 σ = {x | ∀ n : ℕ, x ∈ (pathComp σ n).source} := rfl
/-- Membership characterization for `admissibleDomain 𝔙 σ`. -/
@[simp, grind =] theorem mem_admissibleDomain_iff {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} {x : X} :
    x ∈ admissibleDomain 𝔙 σ ↔ ∀ n : ℕ, x ∈ (pathComp σ n).source := Iff.rfl
/-- Duality `σ ∈ admissiblePaths 𝔙 x ↔ x ∈ admissibleDomain 𝔙 σ`. -/
theorem mem_admissiblePaths_iff_mem_admissibleDomain {𝔙 : FunctionSystem X} {x : X}
    {σ : IFSPath 𝔙} : σ ∈ admissiblePaths 𝔙 x ↔ x ∈ admissibleDomain 𝔙 σ := Iff.rfl
/-- Intersection representation `admissibleDomain 𝔙 σ = ⋂ n : ℕ, (pathComp σ n).source`. -/
theorem admissibleDomain_eq_iInter (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) :
    admissibleDomain 𝔙 σ = ⋂ n : ℕ, (pathComp σ n).source := by ext x; simp
/-- Closedness of `admissibleDomain 𝔙 σ` ($\Sigma_\sigma$). -/
theorem isClosed_admissibleDomain (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) :
    IsClosed (admissibleDomain 𝔙 σ) :=
  admissibleDomain_eq_iInter 𝔙 σ ▸ isClosed_iInter (isClosed_pathComp_source 𝔙 σ)
/-- On a compact space `X`, `admissibleDomain 𝔙 σ` is compact for every path `σ`. -/
theorem isCompact_admissibleDomain [CompactSpace X] (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) :
    IsCompact (admissibleDomain 𝔙 σ) := (isClosed_admissibleDomain 𝔙 σ).isCompact
/-- Continuity of `pathComp σ n` restricted to `admissibleDomain 𝔙 σ`. -/
theorem continuousOn_pathComp_admissibleDomain (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) :
    ContinuousOn (pathComp σ n) (admissibleDomain 𝔙 σ) :=
  (pathComp σ n).continuousOn.mono fun _ hx ↦ hx n
/-- Forward invariance of admissible domains along shifted paths. -/
theorem mapsTo_admissibleDomain (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (k : ℕ) :
    MapsTo (pathComp σ k) (admissibleDomain 𝔙 σ) (admissibleDomain 𝔙 (shiftPath σ k)) := by
  intro x hx m; have hkm : x ∈ (pathComp σ (k + m)).source := hx (k + m)
  rw [pathComp_add] at hkm; exact hkm.2
/-- Exact characterization of `pathComp σ k x ∈ admissibleDomain 𝔙 (shiftPath σ k)` when
`x ∈ (pathComp σ k).source`. -/
theorem mem_admissibleDomain_shiftPath_iff {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} {k : ℕ} {x : X}
    (hx : x ∈ (pathComp σ k).source) :
    pathComp σ k x ∈ admissibleDomain 𝔙 (shiftPath σ k) ↔ x ∈ admissibleDomain 𝔙 σ := by
  refine ⟨fun h n ↦ ?_, fun h ↦ mapsTo_admissibleDomain 𝔙 σ k h⟩
  rcases le_or_gt n k with hnk | hkn
  · exact pathComp_source_anti σ hnk hx
  · rw [show n = k + (n - k) by omega, pathComp_add]; exact ⟨hx, h (n - k)⟩

/-- Every `n`-step composition in `FunctionSystem.ofHomeomorphs S` has full domain `Set.univ`. -/
@[simp, grind =] theorem pathComp_source_ofHomeomorphs (S : Set (X ≃ₜ X))
    (σ : IFSPath (FunctionSystem.ofHomeomorphs S)) (n : ℕ) : (pathComp σ n).source = Set.univ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨f, _, hf⟩ := (σ n).2
    simp [pathComp_succ, ih, ← hf, Homeomorph.toPartialHomeomorph_source]
/-- Every path in `FunctionSystem.ofHomeomorphs S` has admissible domain `Set.univ`. -/
@[simp, grind =] theorem admissibleDomain_ofHomeomorphs (S : Set (X ≃ₜ X))
    (σ : IFSPath (FunctionSystem.ofHomeomorphs S)) :
    admissibleDomain (FunctionSystem.ofHomeomorphs S) σ = Set.univ := by ext x; simp
/-- At every point `x : X`, all paths in `FunctionSystem.ofHomeomorphs S` are admissible. -/
@[simp, grind =] theorem admissiblePaths_ofHomeomorphs (S : Set (X ≃ₜ X)) (x : X) :
    admissiblePaths (FunctionSystem.ofHomeomorphs S) x = Set.univ := by ext σ; simp

/-- Forward orbit `O(x, σ) = {pathComp σ n x | n : ℕ}` of `x` along `σ`. -/
def orbitSet (𝔙 : FunctionSystem X) (x : X) (σ : IFSPath 𝔙) : Set X :=
  Set.range fun n : ℕ ↦ pathComp σ n x
/-- Definitional unfolding of `orbitSet`. -/
theorem orbitSet_def (𝔙 : FunctionSystem X) (x : X) (σ : IFSPath 𝔙) :
    orbitSet 𝔙 x σ = Set.range fun n : ℕ ↦ pathComp σ n x := rfl
/-- Membership characterization for `orbitSet 𝔙 x σ`. -/
@[simp, grind =] theorem mem_orbitSet_iff {𝔙 : FunctionSystem X} {x y : X} {σ : IFSPath 𝔙} :
    y ∈ orbitSet 𝔙 x σ ↔ ∃ n : ℕ, pathComp σ n x = y := Iff.rfl
/-- Initial point `x` belongs to `orbitSet 𝔙 x σ` (`n = 0`). -/
theorem self_mem_orbitSet (𝔙 : FunctionSystem X) (x : X) (σ : IFSPath 𝔙) :
    x ∈ orbitSet 𝔙 x σ := ⟨0, rfl⟩

/-- Admissible state-path space `Ψ(X) = {(x, σ) | σ ∈ admissiblePaths 𝔙 x}`. -/
def orbitSpace (𝔙 : FunctionSystem X) : Set (X × IFSPath 𝔙) :=
  {p | p.2 ∈ admissiblePaths 𝔙 p.1}
/-- Definitional unfolding of `orbitSpace`. -/
theorem orbitSpace_def (𝔙 : FunctionSystem X) :
    orbitSpace 𝔙 = {p | p.2 ∈ admissiblePaths 𝔙 p.1} := rfl
/-- Membership characterization for `orbitSpace 𝔙`. -/
@[simp, grind =] theorem mem_orbitSpace_iff {𝔙 : FunctionSystem X} {p : X × IFSPath 𝔙} :
    p ∈ orbitSpace 𝔙 ↔ p.2 ∈ admissiblePaths 𝔙 p.1 := Iff.rfl
/-- For any system of global homeomorphisms, `orbitSpace` is all of `X × IFSPath`. -/
@[simp, grind =] theorem orbitSpace_ofHomeomorphs (S : Set (X ≃ₜ X)) :
    orbitSpace (FunctionSystem.ofHomeomorphs S) = Set.univ := by ext p; simp

/-- Every iterated function system has a nonempty admissible state-path space `orbitSpace 𝔙`
(`Ψ(X)`). -/
theorem orbitSpace_nonempty_of_isIteratedFunctionSystem {𝔙 : FunctionSystem X}
    (h : 𝔙.IsIteratedFunctionSystem) : (orbitSpace 𝔙).Nonempty := by
  classical
  obtain ⟨O, hne, hsub⟩ := h
  let A : Set X := ⋃ v ∈ 𝔙, v.source ∩ O
  have hA : A.Nonempty := hne.mono hsub
  have hex : ∀ y : A, ∃ v : ↥𝔙, y.1 ∈ v.1.source ∩ O := fun y ↦ by
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp y.2; exact ⟨⟨v, hv⟩, hyv⟩
  let stepMap : A → ↥𝔙 := fun y ↦ (hex y).choose
  have hstepMap : ∀ y : A, y.1 ∈ (stepMap y).1.source ∩ O := fun y ↦ (hex y).choose_spec
  let stepPt : A → A := fun y ↦
    ⟨(stepMap y).1 y.1, hsub (mem_biUnion (stepMap y).2 (mem_image_of_mem _ (hstepMap y)))⟩
  let y₀ : A := ⟨hA.some, hA.some_mem⟩
  let σ : IFSPath 𝔙 := fun n ↦ stepMap (stepPt^[n] y₀)
  have htrack : ∀ n : ℕ, y₀.1 ∈ (pathComp σ n).source ∧ pathComp σ n y₀.1 = (stepPt^[n] y₀).1 := by
    intro n; induction n with
    | zero => exact ⟨trivial, rfl⟩
    | succ n ih =>
      refine ⟨⟨ih.1, ?_⟩, ?_⟩
      · change pathComp σ n y₀.1 ∈ (σ n).1.source
        rw [ih.2]; exact (hstepMap (stepPt^[n] y₀)).1
      · rw [pathComp_succ_apply, ih.2, Function.iterate_succ_apply']
  exact ⟨(y₀.1, σ), fun n ↦ (htrack n).1⟩

end PathsAndOrbits

/-! ## Section 4: Spanning/Separated Sets, Topological Entropy, and Metric Mean Dimension -/

section EntropyAndMetricMeanDimension
variable {X : Type*} [PseudoMetricSpace X]

/-- Dynamical pseudometric at horizon `n` on `X × IFSPath 𝔙`: `0` when `n = 0`, and
`max_{0 ≤ i < n} dist (pathComp p.2 i p.1) (pathComp q.2 i q.1)` when `0 < n`. -/
noncomputable def orbitDynDist {𝔙 : FunctionSystem X} (n : ℕ) (p q : X × IFSPath 𝔙) : ℝ :=
  match n with
  | 0 => 0
  | m + 1 => (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
      fun i ↦ dist (pathComp p.2 i p.1) (pathComp q.2 i q.1)
/-- At horizon `0`, `orbitDynDist 0 p q = 0`. -/
@[simp, grind =] theorem orbitDynDist_zero {𝔙 : FunctionSystem X} (p q : X × IFSPath 𝔙) :
    orbitDynDist 0 p q = 0 := rfl
/-- At horizon `m + 1`, `orbitDynDist` is the maximum distance along steps `0, …, m`. -/
@[simp, grind =] theorem orbitDynDist_succ {𝔙 : FunctionSystem X} (m : ℕ) (p q : X × IFSPath 𝔙) :
    orbitDynDist (m + 1) p q = (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
      fun i ↦ dist (pathComp p.2 i p.1) (pathComp q.2 i q.1) := rfl
/-- At horizon `1`, `orbitDynDist 1 p q = dist p.1 q.1`. -/
theorem orbitDynDist_one {𝔙 : FunctionSystem X} (p q : X × IFSPath 𝔙) :
    orbitDynDist 1 p q = dist p.1 q.1 := by simp
/-- Each coordinate distance at `i < n` is bounded above by `orbitDynDist n p q`. -/
theorem dist_pathComp_le_orbitDynDist {𝔙 : FunctionSystem X} {i n : ℕ} (hi : i < n)
    (p q : X × IFSPath 𝔙) :
    dist (pathComp p.2 i p.1) (pathComp q.2 i q.1) ≤ orbitDynDist n p q := by
  cases n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ _ =>
    exact Finset.le_sup' (fun j ↦ dist (pathComp p.2 j p.1) (pathComp q.2 j q.1))
      (Finset.mem_range.mpr hi)
/-- Upper-bound characterization of `orbitDynDist n p q ≤ r` for `0 < n`. -/
theorem orbitDynDist_le_iff {𝔙 : FunctionSystem X} {n : ℕ} (hn : 0 < n) {p q : X × IFSPath 𝔙}
    {r : ℝ} :
    orbitDynDist n p q ≤ r ↔ ∀ i < n, dist (pathComp p.2 i p.1) (pathComp q.2 i q.1) ≤ r := by
  cases n with
  | zero => omega
  | succ _ => simp [orbitDynDist_succ, Finset.sup'_le_iff]
/-- Strict upper-bound characterization of `orbitDynDist n p q < r` for `0 < n`. -/
theorem orbitDynDist_lt_iff {𝔙 : FunctionSystem X} {n : ℕ} (hn : 0 < n) {p q : X × IFSPath 𝔙}
    {r : ℝ} :
    orbitDynDist n p q < r ↔ ∀ i < n, dist (pathComp p.2 i p.1) (pathComp q.2 i q.1) < r := by
  cases n with
  | zero => omega
  | succ _ => simp [orbitDynDist_succ, Finset.sup'_lt_iff]
/-- Self-distance vanishes: `orbitDynDist n p p = 0`. -/
@[simp, grind =] theorem orbitDynDist_self {𝔙 : FunctionSystem X} (n : ℕ) (p : X × IFSPath 𝔙) :
    orbitDynDist n p p = 0 := by cases n <;> simp
/-- Symmetry of `orbitDynDist`. -/
theorem orbitDynDist_comm {𝔙 : FunctionSystem X} (n : ℕ) (p q : X × IFSPath 𝔙) :
    orbitDynDist n p q = orbitDynDist n q p := by
  cases n with
  | zero => rfl
  | succ _ => simp only [orbitDynDist_succ]; congr 1 with i; exact dist_comm _ _
/-- Nonnegativity of `orbitDynDist`. -/
theorem orbitDynDist_nonneg {𝔙 : FunctionSystem X} (n : ℕ) (p q : X × IFSPath 𝔙) :
    0 ≤ orbitDynDist n p q := by
  cases n with
  | zero => exact le_rfl
  | succ m => exact dist_nonneg.trans (dist_pathComp_le_orbitDynDist (Nat.zero_lt_succ m) p q)
/-- Triangle inequality for `orbitDynDist`. -/
theorem orbitDynDist_triangle {𝔙 : FunctionSystem X} (n : ℕ) (p q r : X × IFSPath 𝔙) :
    orbitDynDist n p r ≤ orbitDynDist n p q + orbitDynDist n q r := by
  cases n with
  | zero => simp
  | succ m =>
    exact (orbitDynDist_le_iff (Nat.succ_pos m)).mpr fun i hi ↦
      (dist_triangle _ (pathComp q.2 i q.1) _).trans
        (add_le_add (dist_pathComp_le_orbitDynDist hi p q) (dist_pathComp_le_orbitDynDist hi q r))
/-- Monotonicity of `orbitDynDist n p q` in the horizon `n`. -/
theorem orbitDynDist_mono_time {𝔙 : FunctionSystem X} (p q : X × IFSPath 𝔙) :
    Monotone fun n : ℕ ↦ orbitDynDist n p q := fun m n hmn ↦ by
  cases m with
  | zero => simpa using orbitDynDist_nonneg n p q
  | succ m' =>
    exact (orbitDynDist_le_iff (Nat.succ_pos m')).mpr fun i hi ↦
      dist_pathComp_le_orbitDynDist (lt_of_lt_of_le hi hmn) p q

/-- Predicate that `R ⊆ orbitSpace 𝔙` is an `(n, ε)`-spanning set for `orbitSpace 𝔙` (`Ψ(X)`). -/
def IsSpanningSet (𝔙 : FunctionSystem X) (n : ℕ) (ε : ℝ) (R : Set (X × IFSPath 𝔙)) : Prop :=
  R ⊆ orbitSpace 𝔙 ∧
    ∀ p ∈ orbitSpace 𝔙, ∃ q ∈ R, ∀ i < n, dist (pathComp p.2 i p.1) (pathComp q.2 i q.1) < ε
/-- Definitional unfolding of `IsSpanningSet`. -/
theorem isSpanningSet_def (𝔙 : FunctionSystem X) (n : ℕ) (ε : ℝ) (R : Set (X × IFSPath 𝔙)) :
    IsSpanningSet 𝔙 n ε R =
      (R ⊆ orbitSpace 𝔙 ∧
        ∀ p ∈ orbitSpace 𝔙, ∃ q ∈ R,
          ∀ i < n, dist (pathComp p.2 i p.1) (pathComp q.2 i q.1) < ε) := rfl
/-- Unfolding equivalence for `IsSpanningSet`. -/
@[simp, grind =] theorem isSpanningSet_iff {𝔙 : FunctionSystem X} {n : ℕ} {ε : ℝ}
    {R : Set (X × IFSPath 𝔙)} :
    IsSpanningSet 𝔙 n ε R ↔
      R ⊆ orbitSpace 𝔙 ∧
        ∀ p ∈ orbitSpace 𝔙, ∃ q ∈ R,
          ∀ i < n, dist (pathComp p.2 i p.1) (pathComp q.2 i q.1) < ε := Iff.rfl

/-- Minimum cardinality `r(n, ε)` in `ℕ∞` of an `(n, ε)`-spanning subset of `orbitSpace 𝔙`. -/
noncomputable def minSpanCard (𝔙 : FunctionSystem X) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨅ (R : Set (X × IFSPath 𝔙)) (_ : IsSpanningSet 𝔙 n ε R), R.encard
/-- Definitional unfolding of `minSpanCard`. -/
theorem minSpanCard_def (𝔙 : FunctionSystem X) (n : ℕ) (ε : ℝ) :
    minSpanCard 𝔙 n ε = ⨅ (R : Set (X × IFSPath 𝔙)) (_ : IsSpanningSet 𝔙 n ε R), R.encard := rfl
/-- Every `(n, ε)`-spanning set `R` bounds `minSpanCard 𝔙 n ε` from above by `R.encard`. -/
theorem IsSpanningSet.minSpanCard_le {𝔙 : FunctionSystem X} {n : ℕ} {ε : ℝ}
    {R : Set (X × IFSPath 𝔙)} (hR : IsSpanningSet 𝔙 n ε R) : minSpanCard 𝔙 n ε ≤ R.encard :=
  iInf₂_le R hR

/-- Predicate that `S ⊆ orbitSpace 𝔙` is an `(n, ε)`-separated set. -/
def IsSeparatedSet (𝔙 : FunctionSystem X) (n : ℕ) (ε : ℝ) (S : Set (X × IFSPath 𝔙)) : Prop :=
  S ⊆ orbitSpace 𝔙 ∧
    S.Pairwise fun p q ↦ ∃ i < n, ε ≤ dist (pathComp p.2 i p.1) (pathComp q.2 i q.1)
/-- Definitional unfolding of `IsSeparatedSet`. -/
theorem isSeparatedSet_def (𝔙 : FunctionSystem X) (n : ℕ) (ε : ℝ) (S : Set (X × IFSPath 𝔙)) :
    IsSeparatedSet 𝔙 n ε S =
      (S ⊆ orbitSpace 𝔙 ∧
        S.Pairwise fun p q ↦ ∃ i < n, ε ≤ dist (pathComp p.2 i p.1) (pathComp q.2 i q.1)) := rfl
/-- Unfolding equivalence for `IsSeparatedSet`. -/
@[simp, grind =] theorem isSeparatedSet_iff {𝔙 : FunctionSystem X} {n : ℕ} {ε : ℝ}
    {S : Set (X × IFSPath 𝔙)} :
    IsSeparatedSet 𝔙 n ε S ↔
      S ⊆ orbitSpace 𝔙 ∧
        S.Pairwise fun p q ↦ ∃ i < n, ε ≤ dist (pathComp p.2 i p.1) (pathComp q.2 i q.1) := Iff.rfl
/-- Empty set is `(n, ε)`-separated for all `n` and `ε`. -/
theorem isSeparatedSet_empty (𝔙 : FunctionSystem X) (n : ℕ) (ε : ℝ) :
    IsSeparatedSet 𝔙 n ε ∅ := ⟨empty_subset _, pairwise_empty _⟩
/-- Any subset of an `(n, ε)`-separated set is `(n, ε)`-separated. -/
theorem IsSeparatedSet.subset {𝔙 : FunctionSystem X} {n : ℕ} {ε : ℝ}
    {S₁ S₂ : Set (X × IFSPath 𝔙)} (hS : IsSeparatedSet 𝔙 n ε S₂) (hsub : S₁ ⊆ S₂) :
    IsSeparatedSet 𝔙 n ε S₁ := ⟨hsub.trans hS.1, hS.2.mono hsub⟩

/-- Maximum cardinality `s(n, ε)` in `ℕ∞` of an `(n, ε)`-separated subset of `orbitSpace 𝔙`. -/
noncomputable def maxSepCard (𝔙 : FunctionSystem X) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨆ (S : Set (X × IFSPath 𝔙)) (_ : IsSeparatedSet 𝔙 n ε S), S.encard
/-- Definitional unfolding of `maxSepCard`. -/
theorem maxSepCard_def (𝔙 : FunctionSystem X) (n : ℕ) (ε : ℝ) :
    maxSepCard 𝔙 n ε = ⨆ (S : Set (X × IFSPath 𝔙)) (_ : IsSeparatedSet 𝔙 n ε S), S.encard := rfl
/-- Every `(n, ε)`-separated set `S` bounds `maxSepCard 𝔙 n ε` from below by `S.encard`. -/
theorem IsSeparatedSet.le_maxSepCard {𝔙 : FunctionSystem X} {n : ℕ} {ε : ℝ}
    {S : Set (X × IFSPath 𝔙)} (hS : IsSeparatedSet 𝔙 n ε S) : S.encard ≤ maxSepCard 𝔙 n ε :=
  le_iSup₂ (f := fun (S : Set (X × IFSPath 𝔙)) (_ : IsSeparatedSet 𝔙 n ε S) ↦ S.encard) S hS

/-- Monotonicity of `minSpanCard 𝔙 n ε` in `n`. -/
theorem minSpanCard_mono_time (𝔙 : FunctionSystem X) (ε : ℝ) :
    Monotone fun n : ℕ ↦ minSpanCard 𝔙 n ε := fun _ _ hmn ↦
  iInf_mono fun _ ↦ iInf_mono' fun hR ↦
    ⟨⟨hR.1, fun p hp ↦ let ⟨q, hq, hd⟩ := hR.2 p hp
      ⟨q, hq, fun i hi ↦ hd i (lt_of_lt_of_le hi hmn)⟩⟩, le_rfl⟩
/-- Monotonicity of `maxSepCard 𝔙 n ε` in `n`. -/
theorem maxSepCard_mono_time (𝔙 : FunctionSystem X) (ε : ℝ) :
    Monotone fun n : ℕ ↦ maxSepCard 𝔙 n ε := fun _ _ hmn ↦
  biSup_mono fun _ hS ↦
    ⟨hS.1, fun _ hp _ hq hne ↦
      let ⟨i, hi, hd⟩ := hS.2 hp hq hne; ⟨i, lt_of_lt_of_le hi hmn, hd⟩⟩
/-- Antitonicity of `minSpanCard 𝔙 n ε` in `ε`. -/
theorem minSpanCard_anti_scale (𝔙 : FunctionSystem X) (n : ℕ) :
    Antitone fun ε : ℝ ↦ minSpanCard 𝔙 n ε := fun _ _ hε ↦
  iInf_mono fun _ ↦ iInf_mono' fun hR ↦
    ⟨⟨hR.1, fun p hp ↦ let ⟨q, hq, hd⟩ := hR.2 p hp
      ⟨q, hq, fun i hi ↦ lt_of_lt_of_le (hd i hi) hε⟩⟩, le_rfl⟩
/-- Antitonicity of `maxSepCard 𝔙 n ε` in `ε`. -/
theorem maxSepCard_anti_scale (𝔙 : FunctionSystem X) (n : ℕ) :
    Antitone fun ε : ℝ ↦ maxSepCard 𝔙 n ε := fun _ _ hε ↦
  biSup_mono fun _ hS ↦
    ⟨hS.1, fun _ hp _ hq hne ↦ let ⟨i, hi, hd⟩ := hS.2 hp hq hne; ⟨i, hi, hε.trans hd⟩⟩

/-- Existence of an inclusion-maximal `(n, ε)`-separated set in `orbitSpace 𝔙` via Zorn's lemma. -/
theorem exists_maximal_isSeparatedSet (𝔙 : FunctionSystem X) (n : ℕ) (ε : ℝ) :
    ∃ S : Set (X × IFSPath 𝔙), Maximal (IsSeparatedSet 𝔙 n ε) S := by
  refine zorn_subset {S | IsSeparatedSet 𝔙 n ε S} fun c hc hchain ↦ ⟨⋃₀ c, ⟨?_, ?_⟩, ?_⟩
  · rintro p ⟨S, hSc, hpS⟩; exact (hc hSc).1 hpS
  · rintro p ⟨S₁, hS₁c, hp₁⟩ q ⟨S₂, hS₂c, hq₂⟩ hne
    rcases hchain.total hS₁c hS₂c with h12 | h21
    · exact (hc hS₂c).2 (h12 hp₁) hq₂ hne
    · exact (hc hS₁c).2 hp₁ (h21 hq₂) hne
  · exact fun S hSc ↦ subset_sUnion_of_mem hSc

/-- Every inclusion-maximal `(n, ε)`-separated set is `(n, ε)`-spanning when `0 < ε`. -/
theorem isSpanningSet_of_maximal_isSeparatedSet {𝔙 : FunctionSystem X} {n : ℕ} {ε : ℝ}
    (hε : 0 < ε) {S : Set (X × IFSPath 𝔙)} (hS : Maximal (IsSeparatedSet 𝔙 n ε) S) :
    IsSpanningSet 𝔙 n ε S := by
  refine ⟨hS.prop.1, fun p hp ↦ ?_⟩
  by_contra! hfar
  have hp_notMem : p ∉ S := fun hpS ↦ by
    obtain ⟨i, _, hge⟩ := hfar p hpS; rw [dist_self] at hge; exact hge.not_gt hε
  have hins : IsSeparatedSet 𝔙 n ε (insert p S) := by
    refine ⟨insert_subset hp hS.prop.1, fun a ha b hb hab ↦ ?_⟩
    rcases mem_insert_iff.mp ha with rfl | haS <;> rcases mem_insert_iff.mp hb with rfl | hbS
    · exact absurd rfl hab
    · exact hfar b hbS
    · obtain ⟨i, hi, hge⟩ := hfar a haS; exact ⟨i, hi, by rwa [dist_comm]⟩
    · exact hS.prop.2 haS hbS hab
  exact hp_notMem (hS.le_of_ge hins (subset_insert p S) (mem_insert p S))

/-- Lower Bowen–Dinaburg inequality `r(n, ε) ≤ s(n, ε)` for `0 < ε`. -/
theorem minSpanCard_le_maxSepCard (𝔙 : FunctionSystem X) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    minSpanCard 𝔙 n ε ≤ maxSepCard 𝔙 n ε := by
  obtain ⟨S, hS⟩ := exists_maximal_isSeparatedSet 𝔙 n ε
  exact (isSpanningSet_of_maximal_isSeparatedSet hε hS).minSpanCard_le.trans hS.prop.le_maxSepCard

/-- Pigeonhole comparison: if `S` is `(n, 2 * ε)`-separated and `R` is `(n, ε)`-spanning, then
`S.encard ≤ R.encard`. -/
theorem encard_le_of_isSeparatedSet_two_mul_of_isSpanningSet {𝔙 : FunctionSystem X} {n : ℕ}
    {ε : ℝ} {S R : Set (X × IFSPath 𝔙)} (hS : IsSeparatedSet 𝔙 n (2 * ε) S)
    (hR : IsSpanningSet 𝔙 n ε R) : S.encard ≤ R.encard := by
  classical
  have hex : ∀ p : X × IFSPath 𝔙, p ∈ S →
      ∃ q ∈ R, ∀ i < n, dist (pathComp p.2 i p.1) (pathComp q.2 i q.1) < ε :=
    fun p hp ↦ hR.2 p (hS.1 hp)
  let φ : X × IFSPath 𝔙 → X × IFSPath 𝔙 := fun p ↦ if hp : p ∈ S then (hex p hp).choose else p
  have hmaps : MapsTo φ S R := fun p hp ↦ by
    simp only [φ, hp, ↓reduceDIte]; exact (hex p hp).choose_spec.1
  have hinj : InjOn φ S := fun p₁ hp₁ p₂ hp₂ hφeq ↦ by
    by_contra hne
    obtain ⟨i, hi, hge⟩ := hS.2 hp₁ hp₂ hne
    have hd₁ : dist (pathComp p₁.2 i p₁.1) (pathComp (φ p₁).2 i (φ p₁).1) < ε := by
      simp only [φ, hp₁, ↓reduceDIte]; exact (hex p₁ hp₁).choose_spec.2 i hi
    have hd₂ : dist (pathComp p₂.2 i p₂.1) (pathComp (φ p₁).2 i (φ p₁).1) < ε := by
      rw [hφeq]; simp only [φ, hp₂, ↓reduceDIte]; exact (hex p₂ hp₂).choose_spec.2 i hi
    linarith [dist_triangle_right (pathComp p₁.2 i p₁.1) (pathComp p₂.2 i p₂.1)
      (pathComp (φ p₁).2 i (φ p₁).1)]
  exact hinj.encard_image.symm.trans_le (Set.encard_le_encard hmaps.image_subset)

/-- Upper Bowen–Dinaburg inequality `s(n, 2 * ε) ≤ r(n, ε)`. -/
theorem maxSepCard_two_mul_le_minSpanCard (𝔙 : FunctionSystem X) (n : ℕ) (ε : ℝ) :
    maxSepCard 𝔙 n (2 * ε) ≤ minSpanCard 𝔙 n ε :=
  iSup₂_le fun _ hS ↦ le_iInf₂ fun _ hR ↦
    encard_le_of_isSeparatedSet_two_mul_of_isSpanningSet hS hR
/-- Rescaled upper Bowen–Dinaburg inequality `s(n, ε) ≤ r(n, ε / 2)`. -/
theorem maxSepCard_le_minSpanCard_half (𝔙 : FunctionSystem X) (n : ℕ) (ε : ℝ) :
    maxSepCard 𝔙 n ε ≤ minSpanCard 𝔙 n (ε / 2) := by
  simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using maxSepCard_two_mul_le_minSpanCard 𝔙 n (ε / 2)

/-- Extended natural logarithm `enatLog : ℕ∞ → ℝ≥0∞` sending `⊤ ↦ ⊤` and
`(k : ℕ) ↦ ENNReal.ofReal (Real.log k)`. -/
noncomputable def enatLog : ℕ∞ → ℝ≥0∞
  | ⊤ => ⊤
  | (k : ℕ) => ENNReal.ofReal (Real.log k)
/-- At `⊤ : ℕ∞`, `enatLog ⊤ = ⊤`. -/
@[simp, grind =] theorem enatLog_top : enatLog ⊤ = ⊤ := rfl
/-- On finite natural numbers, `enatLog (k : ℕ) = ENNReal.ofReal (Real.log k)`. -/
@[simp, grind =] theorem enatLog_natCast (k : ℕ) : enatLog (k : ℕ) = ENNReal.ofReal (Real.log k) :=
  rfl
/-- `enatLog 0 = 0`. -/
@[simp, grind =] theorem enatLog_zero : enatLog 0 = 0 := by
  change ENNReal.ofReal (Real.log (0 : ℕ)) = 0; simp
/-- `enatLog 1 = 0`. -/
@[simp, grind =] theorem enatLog_one : enatLog 1 = 0 := by
  change ENNReal.ofReal (Real.log (1 : ℕ)) = 0; simp
/-- `enatLog (2 ^ N) = N * ENNReal.ofReal (Real.log 2)` for every `N : ℕ`. -/
theorem enatLog_two_pow (N : ℕ) :
    enatLog ((2 : ℕ∞) ^ N) = (N : ℝ≥0∞) * ENNReal.ofReal (Real.log 2) := by
  rw [show ((2 : ℕ∞) ^ N) = ((2 ^ N : ℕ) : ℕ∞) by norm_cast, enatLog_natCast, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow, ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
/-- Monotonicity of `enatLog : ℕ∞ → ℝ≥0∞`. -/
theorem enatLog_mono : Monotone enatLog := by
  intro a b hab; cases b with
  | top => exact le_top
  | coe m => cases a with
    | top => exact absurd hab (not_le_of_gt (ENat.natCast_lt_top m))
    | coe k =>
      have hkm : k ≤ m := Nat.cast_le.mp hab
      rcases k.eq_zero_or_pos with rfl | hk
      · simp
      · exact ENNReal.ofReal_le_ofReal (Real.log_le_log (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hkm))

/-- Bridge identifying `limsup_{n → ∞} enatLog (c n) / n` with `(expGrowthSup c).toENNReal`. -/
theorem limsup_enatLog_div_eq_expGrowthSup (c : ℕ → ℕ∞) :
    limsup (fun n : ℕ ↦ enatLog (c n) / (n : ℝ≥0∞)) atTop =
      (ExpGrowth.expGrowthSup fun n ↦ (c n : ℝ≥0∞)).toENNReal := by
  rw [ExpGrowth.expGrowthSup_def]
  let u : ℕ → ℝ≥0∞ := fun n ↦ enatLog (c n) / (n : ℝ≥0∞)
  let v : ℕ → EReal := fun n ↦ ENNReal.log (c n : ℝ≥0∞) / (n : EReal)
  change limsup u atTop = (limsup v atTop).toENNReal
  have hpoint : ∀ n ≥ 1, v n ≤ (u n : EReal) ∧ (c n ≠ 0 → v n = (u n : EReal)) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_epos : (0 : EReal) < (n : EReal) := by exact_mod_cast hn_pos
    cases hc : c n with
    | top =>
      have hu : u n = ⊤ := by simp [u, hc, ENNReal.top_div_of_lt_top (ENNReal.natCast_lt_top n)]
      have hv : v n = ⊤ := by
        simp only [v, hc, ENat.toENNReal_top, ENNReal.log_top]
        exact EReal.top_div_of_pos_ne_top hn_epos (EReal.coe_ne_top _)
      rw [hu, hv]; exact ⟨le_rfl, fun _ ↦ rfl⟩
    | coe k =>
      rcases k.eq_zero_or_pos with rfl | hk
      · refine ⟨?_, fun h ↦ absurd rfl h⟩
        have hv : v n = ⊥ := by
          simp only [v, hc, Nat.cast_zero, ENat.toENNReal_zero, ENNReal.log_zero]
          exact EReal.bot_div_of_pos_ne_top hn_epos (EReal.coe_ne_top _)
        rw [hv]; exact bot_le
      · have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
        have hu : u n = ENNReal.ofReal (Real.log (k : ℝ) / (n : ℝ)) := by
          simp only [u, hc, enatLog_natCast]
          rw [ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_natCast]
        have hcast : (((k : ℕ) : ℕ∞) : ℝ≥0∞) = (k : ℝ≥0∞) := by norm_cast
        have hv : v n = ((Real.log (k : ℝ) / (n : ℝ) : ℝ) : EReal) := by
          simp only [v, hc, hcast]
          have hlog : ENNReal.log (k : ℝ≥0∞) = (Real.log (k : ℝ) : EReal) := by
            rw [show (k : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) by rw [ENNReal.ofReal_natCast],
              ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr hk)]
          rw [hlog]; rfl
        have hcoe : (u n : EReal) = ((Real.log (k : ℝ) / (n : ℝ) : ℝ) : EReal) := by
          rw [hu, EReal.coe_ennreal_ofReal, max_eq_left (div_nonneg hlog_nn hn_pos.le)]
        rw [hv, hcoe]; exact ⟨le_rfl, fun _ ↦ rfl⟩
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨r, hvr, hru⟩ := exists_between hlt
    have hr_pos : 0 < r := zero_le.trans_lt hvr
    have hr_fin : r ≠ ⊤ := hru.ne_top
    have hfreq : ∃ᶠ n in atTop, (r : EReal) ≤ v n := by
      refine ((frequently_lt_of_lt_limsup (by isBoundedDefault) hru).and_eventually
        (eventually_ge_atTop 1)).mono fun n ⟨hnr, hn1⟩ ↦ ?_
      have hc0 : c n ≠ 0 := fun h0 ↦ (hr_pos.trans hnr).ne' (by simp [u, h0])
      rw [(hpoint n hn1).2 hc0]; exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hnr.le
    have hle :=
      EReal.toENNReal_le_toENNReal (le_limsup_of_frequently_le hfreq (by isBoundedDefault))
    rw [EReal.toENNReal_coe] at hle; exact hvr.not_ge hle
  · by_contra! hlt
    obtain ⟨r, hur, hrv⟩ := exists_between hlt
    obtain ⟨r', hur', hr'r⟩ := exists_between hur
    have hev : ∀ᶠ n in atTop, v n ≤ (r' : EReal) := by
      filter_upwards [eventually_lt_of_limsup_lt hur' (by isBoundedDefault),
        eventually_ge_atTop 1] with n hnu hn1
      exact (hpoint n hn1).1.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hnu.le)
    have hle := EReal.toENNReal_le_toENNReal (limsup_le_of_le (by isBoundedDefault) hev)
    rw [EReal.toENNReal_coe] at hle; exact (hr'r.trans hrv).not_ge hle

/-- Scale spanning entropy `limsup_{n → ∞} (1 / n) log r(n, ε)` in `ℝ≥0∞`. -/
noncomputable def scaleEntropySpan (𝔙 : FunctionSystem X) (ε : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ enatLog (minSpanCard 𝔙 n ε) / (n : ℝ≥0∞)) atTop
/-- Definitional unfolding of `scaleEntropySpan`. -/
theorem scaleEntropySpan_def (𝔙 : FunctionSystem X) (ε : ℝ) :
    scaleEntropySpan 𝔙 ε =
      limsup (fun n : ℕ ↦ enatLog (minSpanCard 𝔙 n ε) / (n : ℝ≥0∞)) atTop := rfl
/-- Scale separated entropy `limsup_{n → ∞} (1 / n) log s(n, ε)` in `ℝ≥0∞`. -/
noncomputable def scaleEntropySep (𝔙 : FunctionSystem X) (ε : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ enatLog (maxSepCard 𝔙 n ε) / (n : ℝ≥0∞)) atTop
/-- Definitional unfolding of `scaleEntropySep`. -/
theorem scaleEntropySep_def (𝔙 : FunctionSystem X) (ε : ℝ) :
    scaleEntropySep 𝔙 ε =
      limsup (fun n : ℕ ↦ enatLog (maxSepCard 𝔙 n ε) / (n : ℝ≥0∞)) atTop := rfl
/-- Antitonicity of `scaleEntropySpan 𝔙` in `ε`. -/
theorem scaleEntropySpan_anti (𝔙 : FunctionSystem X) : Antitone (scaleEntropySpan 𝔙) :=
  fun _ _ hε ↦ limsup_le_limsup (Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (enatLog_mono (minSpanCard_anti_scale 𝔙 n hε)) _)
/-- Antitonicity of `scaleEntropySep 𝔙` in `ε`. -/
theorem scaleEntropySep_anti (𝔙 : FunctionSystem X) : Antitone (scaleEntropySep 𝔙) :=
  fun _ _ hε ↦ limsup_le_limsup (Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (enatLog_mono (maxSepCard_anti_scale 𝔙 n hε)) _)
/-- For `0 < ε`, `scaleEntropySpan 𝔙 ε ≤ scaleEntropySep 𝔙 ε`. -/
theorem scaleEntropySpan_le_scaleEntropySep (𝔙 : FunctionSystem X) {ε : ℝ} (hε : 0 < ε) :
    scaleEntropySpan 𝔙 ε ≤ scaleEntropySep 𝔙 ε :=
  limsup_le_limsup (Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (enatLog_mono (minSpanCard_le_maxSepCard 𝔙 n hε)) _)
/-- For every `ε : ℝ`, `scaleEntropySep 𝔙 (2 * ε) ≤ scaleEntropySpan 𝔙 ε`. -/
theorem scaleEntropySep_two_mul_le_scaleEntropySpan (𝔙 : FunctionSystem X) (ε : ℝ) :
    scaleEntropySep 𝔙 (2 * ε) ≤ scaleEntropySpan 𝔙 ε :=
  limsup_le_limsup (Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (enatLog_mono (maxSepCard_two_mul_le_minSpanCard 𝔙 n ε)) _)
/-- For every `ε : ℝ`, `scaleEntropySep 𝔙 ε ≤ scaleEntropySpan 𝔙 (ε / 2)`. -/
theorem scaleEntropySep_le_scaleEntropySpan_half (𝔙 : FunctionSystem X) (ε : ℝ) :
    scaleEntropySep 𝔙 ε ≤ scaleEntropySpan 𝔙 (ε / 2) :=
  limsup_le_limsup (Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (enatLog_mono (maxSepCard_le_minSpanCard_half 𝔙 n ε)) _)
/-- Topological entropy `h(X, 𝔙)` in `ℝ≥0∞`, defined as `⨆ ε > 0, scaleEntropySpan 𝔙 ε`. -/
noncomputable def topEntropy (𝔙 : FunctionSystem X) : ℝ≥0∞ :=
  ⨆ ε : ℝ, ⨆ (_ : 0 < ε), scaleEntropySpan 𝔙 ε
/-- Definitional unfolding of `topEntropy`. -/
theorem topEntropy_def (𝔙 : FunctionSystem X) :
    topEntropy 𝔙 = ⨆ ε : ℝ, ⨆ (_ : 0 < ε), scaleEntropySpan 𝔙 ε := rfl
/-- Every positive scale `0 < ε` bounds `topEntropy 𝔙` below via `scaleEntropySpan`. -/
theorem scaleEntropySpan_le_topEntropy (𝔙 : FunctionSystem X) {ε : ℝ} (hε : 0 < ε) :
    scaleEntropySpan 𝔙 ε ≤ topEntropy 𝔙 :=
  le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦ scaleEntropySpan 𝔙 ε) ε hε
/-- Coincidence `topEntropy 𝔙 = ⨆ ε > 0, scaleEntropySep 𝔙 ε`. -/
theorem topEntropy_eq_iSup_scaleEntropySep (𝔙 : FunctionSystem X) :
    topEntropy 𝔙 = ⨆ ε : ℝ, ⨆ (_ : 0 < ε), scaleEntropySep 𝔙 ε := by
  refine le_antisymm
    (iSup₂_le fun ε hε ↦ le_iSup₂_of_le ε hε (scaleEntropySpan_le_scaleEntropySep 𝔙 hε))
    (iSup₂_le fun ε hε ↦ le_iSup₂_of_le (ε / 2) (half_pos hε)
      (scaleEntropySep_le_scaleEntropySpan_half 𝔙 ε))
/-- Every positive scale `0 < ε` bounds `topEntropy 𝔙` below via `scaleEntropySep`. -/
theorem scaleEntropySep_le_topEntropy (𝔙 : FunctionSystem X) {ε : ℝ} (hε : 0 < ε) :
    scaleEntropySep 𝔙 ε ≤ topEntropy 𝔙 := by
  rw [topEntropy_eq_iSup_scaleEntropySep]
  exact le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦ scaleEntropySep 𝔙 ε) ε hε
/-- Right-hand limit `scaleEntropySpan 𝔙 ε → topEntropy 𝔙` as `ε → 0⁺`. -/
theorem tendsto_scaleEntropySpan_nhdsGT_zero (𝔙 : FunctionSystem X) :
    Tendsto (scaleEntropySpan 𝔙) (𝓝[>] 0) (𝓝 (topEntropy 𝔙)) := by
  have heq : topEntropy 𝔙 = sSup (scaleEntropySpan 𝔙 '' Set.Ioi 0) := by
    simp only [sSup_image, mem_Ioi, topEntropy_def]
  exact heq ▸ AntitoneOn.tendsto_nhdsGT ((scaleEntropySpan_anti 𝔙).antitoneOn (Set.Ioi 0))
    (OrderTop.bddAbove _)
/-- Right-hand limit `scaleEntropySep 𝔙 ε → topEntropy 𝔙` as `ε → 0⁺`. -/
theorem tendsto_scaleEntropySep_nhdsGT_zero (𝔙 : FunctionSystem X) :
    Tendsto (scaleEntropySep 𝔙) (𝓝[>] 0) (𝓝 (topEntropy 𝔙)) := by
  have heq : topEntropy 𝔙 = sSup (scaleEntropySep 𝔙 '' Set.Ioi 0) := by
    simp only [sSup_image, mem_Ioi, topEntropy_eq_iSup_scaleEntropySep]
  exact heq ▸ AntitoneOn.tendsto_nhdsGT ((scaleEntropySep_anti 𝔙).antitoneOn (Set.Ioi 0))
    (OrderTop.bddAbove _)
/-- Upper metric mean dimension `limsup_{ε → 0⁺} scaleEntropySpan 𝔙 ε / |log ε|` in `ℝ≥0∞`. -/
noncomputable def upperMetricMeanDim (𝔙 : FunctionSystem X) : ℝ≥0∞ :=
  limsup (fun ε : ℝ ↦ scaleEntropySpan 𝔙 ε / ENNReal.ofReal |Real.log ε|) (𝓝[>] 0)
/-- Definitional unfolding of `upperMetricMeanDim`. -/
theorem upperMetricMeanDim_def (𝔙 : FunctionSystem X) :
    upperMetricMeanDim 𝔙 =
      limsup (fun ε : ℝ ↦ scaleEntropySpan 𝔙 ε / ENNReal.ofReal |Real.log ε|) (𝓝[>] 0) := rfl
/-- Lower metric mean dimension `liminf_{ε → 0⁺} scaleEntropySpan 𝔙 ε / |log ε|` in `ℝ≥0∞`. -/
noncomputable def lowerMetricMeanDim (𝔙 : FunctionSystem X) : ℝ≥0∞ :=
  liminf (fun ε : ℝ ↦ scaleEntropySpan 𝔙 ε / ENNReal.ofReal |Real.log ε|) (𝓝[>] 0)
/-- Definitional unfolding of `lowerMetricMeanDim`. -/
theorem lowerMetricMeanDim_def (𝔙 : FunctionSystem X) :
    lowerMetricMeanDim 𝔙 =
      liminf (fun ε : ℝ ↦ scaleEntropySpan 𝔙 ε / ENNReal.ofReal |Real.log ε|) (𝓝[>] 0) := rfl
/-- Predicate that the lower and upper metric mean dimensions of `𝔙` coincide. -/
def HasMetricMeanDim (𝔙 : FunctionSystem X) : Prop :=
  lowerMetricMeanDim 𝔙 = upperMetricMeanDim 𝔙
/-- Unfolding equivalence for `HasMetricMeanDim`. -/
@[simp, grind =] theorem hasMetricMeanDim_iff (𝔙 : FunctionSystem X) :
    HasMetricMeanDim 𝔙 ↔ lowerMetricMeanDim 𝔙 = upperMetricMeanDim 𝔙 := Iff.rfl

private lemma absLogENN_eventuallyEq_negLogENN :
    (fun ε : ℝ ↦ ENNReal.ofReal |Real.log ε|) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ENNReal.ofReal (-Real.log ε) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; rw [abs_of_neg (Real.log_neg hε.1 hε.2)]

private lemma tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [mul_zero] using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds,
     Eventually.mono self_mem_nhdsWithin fun _ hε ↦ mul_pos hc hε⟩

private lemma tendsto_absLog_div_absLog_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ENNReal.ofReal |Real.log (c * ε)| / ENNReal.ofReal |Real.log ε|)
      (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (fun ε : ℝ ↦ (-Real.log c) / (-Real.log ε)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have hreal : Tendsto (fun ε : ℝ ↦ (-Real.log (c * ε)) / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) := by
    refine (show Tendsto (fun ε : ℝ ↦ 1 + (-Real.log c) / (-Real.log ε)) (𝓝[>] 0) (𝓝 1) by
      simpa only [add_zero] using tendsto_const_nhds (x := (1 : ℝ)).add h0).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [Real.log_mul hc.ne' hε.1.ne', neg_add, add_div,
      div_self (neg_ne_zero.mpr (Real.log_neg hε.1 hε.2).ne), add_comm]
  refine (show Tendsto (ENNReal.ofReal ∘ fun ε : ℝ ↦ (-Real.log (c * ε)) / (-Real.log ε))
      (𝓝[>] 0) (𝓝 1) by
    simpa only [ENNReal.ofReal_one] using (ENNReal.continuous_ofReal.tendsto 1).comp hreal).congr'
    ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (tendsto_const_mul_nhdsGT_zero hc).eventually (Ioo_mem_nhdsGT zero_lt_one)] with ε hε hcε
  rw [Function.comp_apply, abs_of_neg (Real.log_neg hε.1 hε.2),
    abs_of_neg (Real.log_neg hcε.1 hcε.2),
    ENNReal.ofReal_div_of_pos (neg_pos.mpr (Real.log_neg hε.1 hε.2))]

private lemma absLog_mul_fac (G : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    (fun ε : ℝ ↦ G (a * ε) / ENNReal.ofReal |Real.log ε|) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ G (a * ε) / ENNReal.ofReal |Real.log (a * ε)|) *
      (fun ε : ℝ ↦ ENNReal.ofReal |Real.log (a * ε)| / ENNReal.ofReal |Real.log ε|) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (tendsto_const_mul_nhdsGT_zero ha).eventually (Ioo_mem_nhdsGT zero_lt_one)] with ε _ haε
  dsimp only [Pi.mul_apply]
  have hne0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr (Real.log_neg haε.1 haε.2).ne)).ne'
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    ← mul_assoc (ENNReal.ofReal |Real.log (a * ε)|)⁻¹,
    ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top, one_mul]

private lemma limsup_div_absLog_comp_mul_le (G : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    limsup (fun ε : ℝ ↦ G (a * ε) / ENNReal.ofReal |Real.log ε|) (𝓝[>] 0) ≤
      limsup (fun ε : ℝ ↦ G ε / ENNReal.ofReal |Real.log ε|) (𝓝[>] 0) := by
  have hv := (tendsto_absLog_div_absLog_mul ha).limsup_eq
  refine (limsup_congr (absLog_mul_fac G ha)).trans_le <|
    (ENNReal.limsup_mul_le' (Or.inr (hv ▸ ENNReal.one_ne_top)) (Or.inr (hv ▸ one_ne_zero))).trans <|
      by rw [hv, mul_one]; exact (tendsto_const_mul_nhdsGT_zero ha).limsup_comp_le_limsup
          (u := fun ε : ℝ ↦ G ε / ENNReal.ofReal |Real.log ε|)

private lemma liminf_div_absLog_comp_mul_ge (G : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    liminf (fun ε : ℝ ↦ G ε / ENNReal.ofReal |Real.log ε|) (𝓝[>] 0) ≤
      liminf (fun ε : ℝ ↦ G (a * ε) / ENNReal.ofReal |Real.log ε|) (𝓝[>] 0) := by
  have hv := (tendsto_absLog_div_absLog_mul ha).liminf_eq
  refine ((tendsto_const_mul_nhdsGT_zero ha).liminf_le_liminf_comp
    (u := fun ε : ℝ ↦ G ε / ENNReal.ofReal |Real.log ε|)).trans ?_
  exact (mul_one _).symm.trans_le <| hv ▸ ENNReal.le_liminf_mul.trans_eq
    (liminf_congr (absLog_mul_fac G ha)).symm

/-- Separated-set formulation of `upperMetricMeanDim`. -/
theorem upperMetricMeanDim_eq_limsup_sep (𝔙 : FunctionSystem X) :
    upperMetricMeanDim 𝔙 =
      limsup (fun ε : ℝ ↦ scaleEntropySep 𝔙 ε / ENNReal.ofReal |Real.log ε|) (𝓝[>] 0) := by
  apply le_antisymm
  · refine limsup_le_limsup ?_; filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ENNReal.div_le_div_right (scaleEntropySpan_le_scaleEntropySep 𝔙 hε) _
  · rw [upperMetricMeanDim_def]
    refine (limsup_le_limsup (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right
      (scaleEntropySep_le_scaleEntropySpan_half 𝔙 ε) _)).trans ?_
    simpa [div_eq_inv_mul] using
      limsup_div_absLog_comp_mul_le (scaleEntropySpan 𝔙) (by norm_num : (0 : ℝ) < 2⁻¹)

/-- Separated-set formulation of `lowerMetricMeanDim`. -/
theorem lowerMetricMeanDim_eq_liminf_sep (𝔙 : FunctionSystem X) :
    lowerMetricMeanDim 𝔙 =
      liminf (fun ε : ℝ ↦ scaleEntropySep 𝔙 ε / ENNReal.ofReal |Real.log ε|) (𝓝[>] 0) := by
  apply le_antisymm
  · refine liminf_le_liminf ?_; filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ENNReal.div_le_div_right (scaleEntropySpan_le_scaleEntropySep 𝔙 hε) _
  · rw [lowerMetricMeanDim_def]
    have hinv : (fun ε : ℝ ↦ scaleEntropySep 𝔙 ε / ENNReal.ofReal |Real.log ε|) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ scaleEntropySep 𝔙 (2 * (2⁻¹ * ε)) / ENNReal.ofReal |Real.log ε| :=
      Eventually.of_forall fun _ ↦ by ring_nf
    refine (liminf_congr hinv).trans_le <|
      (liminf_le_liminf (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right
        (scaleEntropySep_two_mul_le_scaleEntropySpan 𝔙 (2⁻¹ * ε)) _)).trans ?_
    exact (liminf_div_absLog_comp_mul_ge
      (fun δ ↦ scaleEntropySpan 𝔙 (2⁻¹ * δ)) zero_lt_two).trans_eq
      (liminf_congr (Eventually.of_forall fun _ ↦ by ring_nf))
/-- Lower metric mean dimension never exceeds upper metric mean dimension. -/
theorem lowerMetricMeanDim_le_upperMetricMeanDim (𝔙 : FunctionSystem X) :
    lowerMetricMeanDim 𝔙 ≤ upperMetricMeanDim 𝔙 := liminf_le_limsup

/-- Finite topological entropy implies vanishing upper metric mean dimension. -/
theorem upperMetricMeanDim_eq_zero_of_topEntropy_lt_top {𝔙 : FunctionSystem X}
    (h : topEntropy 𝔙 < ⊤) : upperMetricMeanDim 𝔙 = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have hinv : Tendsto (fun ε : ℝ ↦ (ENNReal.ofReal |Real.log ε|)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hreal : Tendsto (fun ε : ℝ ↦ (-Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have henn : Tendsto (ENNReal.ofReal ∘ fun ε : ℝ ↦ (-Real.log ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    refine henn.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    rw [Function.comp_apply, abs_of_neg (Real.log_neg hε.1 hε.2),
      ENNReal.ofReal_inv_of_pos (neg_pos.mpr (Real.log_neg hε.1 hε.2))]
  have hlim : Tendsto (fun ε : ℝ ↦ topEntropy 𝔙 * (ENNReal.ofReal |Real.log ε|)⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hinv (Or.inr h.ne)
  rw [upperMetricMeanDim_def, ← hlim.limsup_eq]; refine limsup_le_limsup ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [div_eq_mul_inv]; exact mul_le_mul_left (scaleEntropySpan_le_topEntropy 𝔙 hε) _

/-- Finite topological entropy implies vanishing lower metric mean dimension. -/
theorem lowerMetricMeanDim_eq_zero_of_topEntropy_lt_top {𝔙 : FunctionSystem X}
    (h : topEntropy 𝔙 < ⊤) : lowerMetricMeanDim 𝔙 = 0 :=
  nonpos_iff_eq_zero.mp <|
    (lowerMetricMeanDim_le_upperMetricMeanDim 𝔙).trans_eq
      (upperMetricMeanDim_eq_zero_of_topEntropy_lt_top h)

/-! ### Singleton Global Homeomorphism Bridges to Classical Dynamical Invariants -/

/-- Unique forward path in `FunctionSystem.singleton f`. -/
def singletonPath (f : X ≃ₜ X) : IFSPath (FunctionSystem.singleton f) :=
  constPath (FunctionSystem.mem_singleton_iff.mpr rfl)

instance instSubsingletonIFSPathSingleton (f : X ≃ₜ X) :
    Subsingleton (IFSPath (FunctionSystem.singleton f)) where
  allEq σ₁ σ₂ := funext fun n ↦ Subtype.ext <|
    (FunctionSystem.mem_singleton_iff.mp (σ₁ n).2).trans
      (FunctionSystem.mem_singleton_iff.mp (σ₂ n).2).symm

/-- Along any path in `FunctionSystem.singleton f`, `pathComp σ n x = (⇑f)^[n] x`. -/
@[simp, grind =] theorem pathComp_singleton_apply (f : X ≃ₜ X)
    (σ : IFSPath (FunctionSystem.singleton f)) (n : ℕ) (x : X) : pathComp σ n x = (⇑f)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pathComp_succ_apply, FunctionSystem.mem_singleton_iff.mp (σ n).2, ih,
      Function.iterate_succ_apply']; rfl

private def singletonOrbitEquiv (f : X ≃ₜ X) : X ≃ X × IFSPath (FunctionSystem.singleton f) where
  toFun x := (x, singletonPath f)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)

private lemma orbitSpace_singleton (f : X ≃ₜ X) :
    orbitSpace (FunctionSystem.singleton f) = Set.univ := by
  rw [FunctionSystem.singleton_def, orbitSpace_ofHomeomorphs]

/-- Spanning cardinality of `FunctionSystem.singleton f` equals `Dynamics.metricSpanMincard`. -/
theorem minSpanCard_singleton (f : X ≃ₜ X) (n : ℕ) (ε : ℝ) :
    minSpanCard (FunctionSystem.singleton f) n ε =
      Dynamics.metricSpanMincard (⇑f) Set.univ n ε := by
  classical
  let e := singletonOrbitEquiv f
  apply le_antisymm
  · rw [Dynamics.metricSpanMincard_def]; refine le_iInf₂ fun (s : Finset X) hs ↦ ?_
    have hspan : IsSpanningSet (FunctionSystem.singleton f) n ε (e '' (s : Set X)) := by
      refine ⟨(orbitSpace_singleton f).symm ▸ subset_univ _, fun p _ ↦ ?_⟩
      obtain ⟨x, hxs, hxp⟩ := hs p.1 (mem_univ _)
      exact ⟨e x, mem_image_of_mem e hxs,
        fun i hi ↦ by simpa [e, singletonOrbitEquiv] using hxp i hi⟩
    exact hspan.minSpanCard_le.trans_eq
      (e.injective.injOn.encard_image.trans (Set.encard_coe_eq_coe_finsetCard s))
  · rw [minSpanCard_def]; refine le_iInf₂ fun R hR ↦ ?_
    rcases Set.finite_or_infinite R with hRfin | hRinf
    · let s : Finset X := (hRfin.image Prod.fst).toFinset
      have hs : Dynamics.IsMetricSpanning (⇑f) Set.univ n ε (s : Set X) := fun y _ ↦ by
        obtain ⟨q, hqR, hyq⟩ := hR.2 (e y) ((orbitSpace_singleton f).symm ▸ mem_univ _)
        exact ⟨q.1, (Set.Finite.mem_toFinset _).mpr ⟨q, hqR, rfl⟩,
          fun i hi ↦ by simpa [e, singletonOrbitEquiv] using hyq i hi⟩
      calc Dynamics.metricSpanMincard (⇑f) Set.univ n ε ≤ (s.card : ℕ∞) := iInf₂_le s hs
        _ = (Prod.fst '' R).encard := by
            rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
        _ ≤ R.encard := Set.encard_image_le Prod.fst R
    · rw [hRinf.encard_eq]; exact le_top

/-- Separated cardinality of `FunctionSystem.singleton f` equals `Dynamics.metricSepMaxcard`. -/
theorem maxSepCard_singleton (f : X ≃ₜ X) (n : ℕ) (ε : ℝ) :
    maxSepCard (FunctionSystem.singleton f) n ε =
      Dynamics.metricSepMaxcard (⇑f) Set.univ n ε := by
  classical
  let e := singletonOrbitEquiv f
  apply le_antisymm
  · rw [maxSepCard_def]; refine iSup₂_le fun S hS ↦ ?_
    have hsepX : Dynamics.IsMetricSeparated (⇑f) Set.univ n ε (e.symm '' S) := by
      refine ⟨subset_univ _, ?_⟩; rintro _ ⟨p, hpS, rfl⟩ _ ⟨q, hqS, rfl⟩ hne
      obtain ⟨i, hi, hge⟩ := hS.2 hpS hqS (fun h ↦ hne (congrArg e.symm h))
      exact ⟨i, hi, by simpa [e, singletonOrbitEquiv] using hge⟩
    rcases Set.finite_or_infinite (e.symm '' S) with hfin | hinf
    · let s : Finset X := hfin.toFinset
      have hs : Dynamics.IsMetricSeparated (⇑f) Set.univ n ε (s : Set X) := by simpa [s] using hsepX
      calc S.encard = (s.card : ℕ∞) := e.symm.injective.injOn.encard_image.symm.trans
            (by rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset])
        _ ≤ _ := le_iSup₂ (f := fun (s : Finset X)
            (_ : Dynamics.IsMetricSeparated (⇑f) Set.univ n ε s) ↦ (s.card : ℕ∞)) s hs
    · rw [e.symm.injective.injOn.encard_image.symm, hinf.encard_eq, top_le_iff,
        ENat.eq_top_iff_forall_ge]; intro m
      obtain ⟨s, hsub, hcard⟩ := hinf.exists_subset_card_eq m
      exact hcard ▸ le_iSup₂ (f := fun (s : Finset X)
        (_ : Dynamics.IsMetricSeparated (⇑f) Set.univ n ε s) ↦ (s.card : ℕ∞)) s
        ⟨subset_univ _, hsepX.2.mono hsub⟩
  · rw [Dynamics.metricSepMaxcard_def]; refine iSup₂_le fun (s : Finset X) hs ↦ ?_
    have hsep : IsSeparatedSet (FunctionSystem.singleton f) n ε (e '' (s : Set X)) := by
      refine ⟨(orbitSpace_singleton f).symm ▸ subset_univ _, ?_⟩
      rintro _ ⟨x, hxs, rfl⟩ _ ⟨y, hys, rfl⟩ hne
      obtain ⟨i, hi, hge⟩ := hs.2 hxs hys (fun h ↦ hne (congrArg e h))
      exact ⟨i, hi, by simpa [e, singletonOrbitEquiv] using hge⟩
    exact ((Set.encard_coe_eq_coe_finsetCard s).symm.trans
      e.injective.injOn.encard_image.symm).trans_le hsep.le_maxSepCard

/-- Spanning scale entropy of `FunctionSystem.singleton f` equals `Dynamics.scaleEntropySpan`. -/
theorem scaleEntropySpan_singleton (f : X ≃ₜ X) (ε : ℝ) :
    scaleEntropySpan (FunctionSystem.singleton f) ε =
      Dynamics.scaleEntropySpan (⇑f) Set.univ ε := by
  rw [scaleEntropySpan_def, limsup_enatLog_div_eq_expGrowthSup, Dynamics.scaleEntropySpan_def]
  simp_rw [minSpanCard_singleton]

/-- Separated scale entropy of `FunctionSystem.singleton f` equals `Dynamics.scaleEntropySep`. -/
theorem scaleEntropySep_singleton (f : X ≃ₜ X) (ε : ℝ) :
    scaleEntropySep (FunctionSystem.singleton f) ε =
      Dynamics.scaleEntropySep (⇑f) Set.univ ε := by
  rw [scaleEntropySep_def, limsup_enatLog_div_eq_expGrowthSup, Dynamics.scaleEntropySep_def]
  simp_rw [maxSepCard_singleton]

/-- Topological entropy of `FunctionSystem.singleton f` equals
`(Dynamics.coverEntropy (⇑f) Set.univ).toENNReal`. -/
theorem topEntropy_singleton (f : X ≃ₜ X) :
    topEntropy (FunctionSystem.singleton f) =
      (Dynamics.coverEntropy (⇑f) Set.univ).toENNReal := by
  have hfun : scaleEntropySpan (FunctionSystem.singleton f) =
      Dynamics.scaleEntropySpan (⇑f) Set.univ := funext (scaleEntropySpan_singleton f)
  have ht1 : Tendsto (Dynamics.scaleEntropySpan (⇑f) Set.univ) (𝓝[>] 0)
      (𝓝 (topEntropy (FunctionSystem.singleton f))) :=
    hfun ▸ tendsto_scaleEntropySpan_nhdsGT_zero (FunctionSystem.singleton f)
  have ht2 : Tendsto (Dynamics.scaleEntropySpan (⇑f) Set.univ) (𝓝[>] 0)
      (𝓝 (Dynamics.coverEntropy (⇑f) Set.univ).toENNReal) :=
    (EReal.continuous_toENNReal.tendsto _).comp
      (Dynamics.tendsto_metricSpan_coverEntropy (⇑f) Set.univ)
  exact tendsto_nhds_unique ht1 ht2

/-- Upper metric mean dimension of `FunctionSystem.singleton f` equals
`Dynamics.upperMetricMeanDim (⇑f) Set.univ`. -/
theorem upperMetricMeanDim_singleton (f : X ≃ₜ X) :
    upperMetricMeanDim (FunctionSystem.singleton f) =
      Dynamics.upperMetricMeanDim (⇑f) Set.univ := by
  rw [upperMetricMeanDim_def, Dynamics.upperMetricMeanDim_def]; refine limsup_congr ?_
  filter_upwards [absLogENN_eventuallyEq_negLogENN] with ε hε
  rw [scaleEntropySpan_singleton, hε]

/-- Lower metric mean dimension of `FunctionSystem.singleton f` equals
`Dynamics.lowerMetricMeanDim (⇑f) Set.univ`. -/
theorem lowerMetricMeanDim_singleton (f : X ≃ₜ X) :
    lowerMetricMeanDim (FunctionSystem.singleton f) =
      Dynamics.lowerMetricMeanDim (⇑f) Set.univ := by
  rw [lowerMetricMeanDim_def, Dynamics.lowerMetricMeanDim_def]; refine liminf_congr ?_
  filter_upwards [absLogENN_eventuallyEq_negLogENN] with ε hε
  rw [scaleEntropySpan_singleton, hε]

end EntropyAndMetricMeanDimension

end Papers.arxiv_2604_11980
