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

public import PaperLib.Dynamics.Amenable.GromovMeanDimension
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Papers.arxiv_2604_11980.MeanDimension

import Mathlib.Analysis.Subadditive

/-!
# Pathwise and System Topological Mean Dimension of Generalized Iterated Function Systems

This module formalizes pathwise and system mean topological dimension for generalized iterated
function systems (`MeanIFS_Submeter.tex`, lines 212–292 of `arXiv:2604.11980`) in Lean with
standard axioms.

## Main declarations

- `Papers.«arxiv-2604.11980».pullbackCover`, `Papers.«arxiv-2604.11980».iteratedCover`:
  pullback covers $v^{-\sigma(n)}\alpha$ and iterated joins $\alpha_a^b(\sigma)$.
- `Papers.«arxiv-2604.11980».coverDeg_iteratedCover_add_le`,
  `Papers.«arxiv-2604.11980».tendsto_coverDeg_iteratedCover_div`:
  subadditivity and Fekete convergence of $\mathcal{D}(\alpha_0^{n-1}(\sigma_v)) / n$ along
  constant paths $\sigma_v$.
- `Papers.«arxiv-2604.11980».pathMeanDim`, `Papers.«arxiv-2604.11980».meanDim`,
  `Papers.«arxiv-2604.11980».pathMeanDim_constPath_eq_iSup_lim`,
  `Papers.«arxiv-2604.11980».meanDim_eq_zero_of_hasFiniteCoveringDim`:
  pathwise mean dimension $\mathrm{mdim}(X, \mathfrak{V}, \sigma)$, system mean dimension
  $\mathrm{mdim}(X, \mathfrak{V})$, and vanishing on finite-dimensional spaces.
- `Papers.«arxiv-2604.11980».pathMeanDim_eq_iSup_seq`:
  mesh-to-zero sequence characterization (Lemma 2.5).
- `Papers.«arxiv-2604.11980».pathMeanDim_constPath_iter`,
  `Papers.«arxiv-2604.11980».meanDim_eq_top_of_iter_mem`:
  iterate scaling $\mathrm{mdim}(X, \mathfrak{V}, \sigma_{v^n}) = n \cdot
  \mathrm{mdim}(X, \mathfrak{V}, \sigma_v)$ (Proposition 2.6) and infinite mean dimension criterion
  (Corollary 2.7).
- `Papers.«arxiv-2604.11980».pathMeanDim_singleton_eq_meanDim`,
  `Papers.«arxiv-2604.11980».meanDim_shiftPowers_eq_top`,
  `Papers.«arxiv-2604.11980».pathMeanDim_torusUnionShift_examples`:
  bridge to `Dynamics.meanDim` for singleton global homeomorphisms and Example 2.8(1)–(2).

## Source correspondence

Corresponds to `MeanIFS_Submeter.tex`, lines 212–292: pullback and iterated covers
$v^{-\sigma(n)}\alpha$ and $\alpha_a^b(\sigma)$ (lines 212–215); Definition 2.4 (`pathMeanDim` and
`meanDim`, lines 217–222); finite-dimensional vanishing (`meanDim_eq_zero_of_hasFiniteCoveringDim`,
lines 224–225); Lemma 2.5 (`pathMeanDim_eq_iSup_seq`, lines 229–245); Proposition 2.6
(`\label{p1}`, `pathMeanDim_constPath_iter`, lines 251–274); Corollary 2.7 (`\label{c1}`,
`meanDim_eq_top_of_iter_mem`, lines 276–283); and Example 2.8(1)–(2)
(`meanDim_shiftPowers_eq_top` and `pathMeanDim_torusUnionShift_examples`, lines 285–292).
-/

@[expose] public section

namespace Papers.arxiv_2604_11980

open Set Filter Topology
open scoped ENNReal Pointwise

/-! ## Section 1: Pullback Covers, Iterated Joins, and Fekete Subadditivity -/

section PullbackAndIteratedCovers

private lemma coverJoin_assoc {X : Type*} (α β γ : Finset (Set X)) :
    coverJoin (coverJoin α β) γ = coverJoin α (coverJoin β γ) := by
  ext Z; simp only [mem_coverJoin_iff]
  constructor
  · rintro ⟨_, ⟨U, hU, V, hV, rfl⟩, W, hW, rfl⟩
    exact ⟨U, hU, V ∩ W, ⟨V, hV, W, hW, rfl⟩, (inter_assoc U V W).symm⟩
  · rintro ⟨U, hU, _, ⟨V, hV, W, hW, rfl⟩, rfl⟩
    exact ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, W, hW, inter_assoc U V W⟩

private lemma refinesOn_to_coverJoin {X : Type*} {A : Set X} {γ β₁ β₂ : Finset (Set X)}
    (h₁ : RefinesOn A γ β₁) (h₂ : RefinesOn A γ β₂) : RefinesOn A γ (coverJoin β₁ β₂) :=
  fun W hW ↦ by
    obtain ⟨U, hU, hWU⟩ := h₁ W hW; obtain ⟨V, hV, hWV⟩ := h₂ W hW
    exact ⟨U ∩ V, mem_coverJoin_iff.mpr ⟨U, hU, V, hV, rfl⟩,
      fun x hx ↦ ⟨⟨(hWU hx).1, (hWV hx).1⟩, hx.2⟩⟩

/-- Pullback `e⁻¹(α) = {e.source ∩ e ⁻¹' U | U ∈ α}` of a finite collection `α` along a partial
homeomorphism `e`. -/
noncomputable def pullbackCover {X : Type*} [TopologicalSpace X] (e : PartialHomeomorph X X)
    (α : Finset (Set X)) : Finset (Set X) :=
  let := Classical.decEq (Set X); α.image fun U ↦ e.source ∩ e ⁻¹' U

/-- Definitional formula for `pullbackCover`. -/
theorem pullbackCover_def {X : Type*} [TopologicalSpace X] (e : PartialHomeomorph X X)
    (α : Finset (Set X)) :
    pullbackCover e α = let := Classical.decEq (Set X); α.image fun U ↦ e.source ∩ e ⁻¹' U := rfl

/-- Membership characterization for `pullbackCover e α`. -/
@[simp, grind =] theorem mem_pullbackCover_iff {X : Type*} [TopologicalSpace X]
    {e : PartialHomeomorph X X} {α : Finset (Set X)} {V : Set X} :
    V ∈ pullbackCover e α ↔ ∃ U ∈ α, e.source ∩ e ⁻¹' U = V := by classical simp [pullbackCover_def]

/-- Pulling back along `PartialHomeomorph.refl X` leaves `α` unchanged. -/
@[simp, grind =] theorem pullbackCover_refl {X : Type*} [TopologicalSpace X]
    (α : Finset (Set X)) : pullbackCover (PartialHomeomorph.refl X) α = α := by
  ext V
  simp only [mem_pullbackCover_iff, PartialHomeomorph.refl_source, univ_inter,
    PartialHomeomorph.refl_apply]
  exact ⟨fun ⟨U, hU, hUV⟩ ↦ hUV ▸ hU, fun hV ↦ ⟨V, hV, rfl⟩⟩

/-- Composition law `pullbackCover (e₁ ≫ e₂) α = pullbackCover e₁ (pullbackCover e₂ α)`. -/
theorem pullbackCover_trans {X : Type*} [TopologicalSpace X] (e₁ e₂ : PartialHomeomorph X X)
    (α : Finset (Set X)) :
    pullbackCover (partialHomeomorphTrans e₁ e₂) α = pullbackCover e₁ (pullbackCover e₂ α) := by
  ext V
  simp only [mem_pullbackCover_iff]
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨e₂.source ∩ e₂ ⁻¹' U, ⟨U, hU, rfl⟩, ?_⟩
    ext x; simp only [partialHomeomorphTrans_source, partialHomeomorphTrans_apply, mem_inter_iff,
      mem_preimage, and_assoc]
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    refine ⟨U, hU, ?_⟩
    ext x; simp only [partialHomeomorphTrans_source, partialHomeomorphTrans_apply, mem_inter_iff,
      mem_preimage, and_assoc]

/-- Pullback distributes over `coverJoin`. -/
theorem pullbackCover_coverJoin {X : Type*} [TopologicalSpace X] (e : PartialHomeomorph X X)
    (α β : Finset (Set X)) :
    pullbackCover e (coverJoin α β) = coverJoin (pullbackCover e α) (pullbackCover e β) := by
  ext W
  simp only [mem_pullbackCover_iff, mem_coverJoin_iff]
  constructor
  · rintro ⟨_, ⟨U, hU, V, hV, rfl⟩, rfl⟩
    refine ⟨e.source ∩ e ⁻¹' U, ⟨U, hU, rfl⟩, e.source ∩ e ⁻¹' V, ⟨V, hV, rfl⟩, ?_⟩
    ext x; simp only [mem_inter_iff, mem_preimage]; tauto
  · rintro ⟨_, ⟨U, hU, rfl⟩, _, ⟨V, hV, rfl⟩, rfl⟩
    refine ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, ?_⟩
    ext x; simp only [mem_inter_iff, mem_preimage]; tauto

/-- Pullback preserves `RefinesOn` along maps `e` with `A ⊆ e.source` and `MapsTo e A B`. -/
theorem RefinesOn.pullbackCover {X : Type*} [TopologicalSpace X] {e : PartialHomeomorph X X}
    {A B : Set X} (hA : A ⊆ e.source) (hmaps : MapsTo e A B) {β α : Finset (Set X)}
    (href : RefinesOn B β α) :
    RefinesOn A (pullbackCover e β) (pullbackCover e α) := fun W hW ↦ by
  obtain ⟨V, hV, rfl⟩ := mem_pullbackCover_iff.mp hW
  obtain ⟨U, hU, hVU⟩ := href V hV
  exact ⟨e.source ∩ e ⁻¹' U, mem_pullbackCover_iff.mpr ⟨U, hU, rfl⟩,
    fun x hx ↦ ⟨⟨hA hx.2, (hVU ⟨hx.1.2, hmaps hx.2⟩).1⟩, hx.2⟩⟩

/-- Every member of `pullbackCover e α` has open trace on any subset `A ⊆ e.source`. -/
theorem isOpen_subspace_mem_pullbackCover {X : Type*} [TopologicalSpace X]
    {e : PartialHomeomorph X X} {A : Set X} (hA : A ⊆ e.source) {α : Finset (Set X)}
    (hα : ∀ U ∈ α, IsOpen U) {V : Set X} (hV : V ∈ pullbackCover e α) :
    IsOpen ((Subtype.val : A → X) ⁻¹' V) := by
  obtain ⟨U, hU, rfl⟩ := mem_pullbackCover_iff.mp hV
  have hcont : Continuous (fun x : A ↦ e x.1) :=
    (e.continuousOn.mono hA).comp_continuous continuous_subtype_val fun x ↦ x.2
  have heq : (Subtype.val : A → X) ⁻¹' (e.source ∩ e ⁻¹' U) = (fun x : A ↦ e x.1) ⁻¹' U := by
    ext x; simp [hA x.2]
  rw [heq]; exact (hα U hU).preimage hcont

private lemma isOpen_subspace_pullbackCover_of_subspaceOpen {X : Type*} [TopologicalSpace X]
    {e : PartialHomeomorph X X} {A B : Set X} (hA : A ⊆ e.source) (hmaps : MapsTo e A B)
    {β : Finset (Set X)} (hβ : ∀ U ∈ β, IsOpen ((Subtype.val : B → X) ⁻¹' U))
    {V : Set X} (hV : V ∈ pullbackCover e β) :
    IsOpen ((Subtype.val : A → X) ⁻¹' V) := by
  obtain ⟨U, hU, rfl⟩ := mem_pullbackCover_iff.mp hV
  let fAB : A → B := fun x ↦ ⟨e x.1, hmaps x.2⟩
  have hfAB : Continuous fAB :=
    ((e.continuousOn.mono hA).comp_continuous continuous_subtype_val fun x ↦ x.2).subtype_mk _
  have heq : (Subtype.val : A → X) ⁻¹' (e.source ∩ e ⁻¹' U) =
      fAB ⁻¹' ((Subtype.val : B → X) ⁻¹' U) := by
    ext x
    simp [fAB, hA x.2]
  rw [heq]
  exact (hβ U hU).preimage hfAB

/-- If `A ⊆ e.source` and `e '' A` is covered by `α`, then `A` is covered by `pullbackCover e α`.
-/
theorem subset_iUnion_pullbackCover {X : Type*} [TopologicalSpace X] {e : PartialHomeomorph X X}
    {A : Set X} (hA : A ⊆ e.source) {α : Finset (Set X)} (hcov : e '' A ⊆ ⋃ U ∈ α, U) :
    A ⊆ ⋃ V ∈ pullbackCover e α, V := fun x hxA ↦ by
  obtain ⟨U, hU, hexU⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem e hxA))
  exact mem_iUnion₂.mpr ⟨e.source ∩ e ⁻¹' U, mem_pullbackCover_iff.mpr ⟨U, hU, rfl⟩, hA hxA, hexU⟩

/-- Pulling back a finite open cover along a partial homeomorphism does not increase covering
degree. -/
theorem coverDeg_pullbackCover_le {X : Type*} [TopologicalSpace X] {e : PartialHomeomorph X X}
    {A B : Set X} (hA : A ⊆ e.source) (hmaps : MapsTo e A B) {α : Finset (Set X)}
    (hα : IsOpenCoverOn B α) :
    coverDeg (pullbackCover e α) A ≤ coverDeg α B := by
  classical
  obtain ⟨β, hβc, hβr, hβo⟩ := (coverDeg_le_iff ⟨α, hα, RefinesOn.refl B α⟩).mp le_rfl
  let β' := pullbackCover e β
  have hβ'_open : ∀ W ∈ β', IsOpen ((Subtype.val : A → X) ⁻¹' W) := fun _ hW ↦
    isOpen_subspace_mem_pullbackCover hA hβc.1 hW
  have hβ'_cov : A ⊆ ⋃ W ∈ β', W :=
    subset_iUnion_pullbackCover hA (hmaps.image_subset.trans hβc.2)
  have hβ'_ref : RefinesOn A β' (pullbackCover e α) := hβr.pullbackCover hA hmaps
  have hβ'_ord : coverOrd β' A ≤ coverDeg α B := by
    refine coverOrd_le_of_forall β' A fun x hxA ↦ ?_
    let f : Set X → Set X := fun V ↦ e.source ∩ e ⁻¹' V
    have himg : {W : Set X | W ∈ β' ∧ x ∈ W} ⊆ f '' {V : Set X | V ∈ β ∧ e x ∈ V} := by
      rintro W ⟨hW, hxW⟩
      obtain ⟨V, hV, rfl⟩ := mem_pullbackCover_iff.mp hW
      exact ⟨V, ⟨hV, hxW.2⟩, rfl⟩
    have hfin : {V : Set X | V ∈ β ∧ e x ∈ V}.Finite := β.finite_toSet.subset fun _ h ↦ h.1
    exact (Set.ncard_le_ncard himg (hfin.image f)).trans <|
      (Set.ncard_image_le hfin).trans (coverOrd_le_iff.mp hβo (e x) (hmaps hxA))
  exact (coverDeg_mono_refinement_of_subspaceOpen hβ'_open hβ'_cov hβ'_ref).trans
    ((coverDeg_le_coverOrd_of_subspaceOpen hβ'_open hβ'_cov).trans hβ'_ord)

/-- Iterated pullback cover $\alpha_a^b(\sigma) = \bigvee_{k=a}^b v^{-\sigma(k)}\alpha$ for
`a ≤ b` (and `{Set.univ}` when `b < a`). -/
noncomputable def iteratedCover {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    (α : Finset (Set X)) (a b : ℕ) (σ : IFSPath 𝔙) : Finset (Set X) :=
  if a ≤ b then
    Nat.rec (pullbackCover (pathComp σ a) α)
      (fun k acc ↦ coverJoin acc (pullbackCover (pathComp σ (a + k + 1)) α)) (b - a)
  else {Set.univ}

/-- Definitional formula for `iteratedCover`. -/
theorem iteratedCover_def {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    (α : Finset (Set X)) (a b : ℕ) (σ : IFSPath 𝔙) :
    iteratedCover 𝔙 α a b σ =
      if a ≤ b then
        Nat.rec (pullbackCover (pathComp σ a) α)
          (fun k acc ↦ coverJoin acc (pullbackCover (pathComp σ (a + k + 1)) α)) (b - a)
      else {Set.univ} := rfl

/-- When `b < a`, `iteratedCover 𝔙 α a b σ = {Set.univ}`. -/
theorem iteratedCover_of_lt {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    (α : Finset (Set X)) {a b : ℕ} (h : b < a) (σ : IFSPath 𝔙) :
    iteratedCover 𝔙 α a b σ = {Set.univ} :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h (Nat.not_lt.mpr h')

/-- Single-step iterated cover `iteratedCover 𝔙 α a a σ = pullbackCover (pathComp σ a) α`. -/
@[simp, grind =] theorem iteratedCover_self {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) (α : Finset (Set X)) (a : ℕ) (σ : IFSPath 𝔙) :
    iteratedCover 𝔙 α a a σ = pullbackCover (pathComp σ a) α := by
  simp [iteratedCover_def]

/-- Right-step recursion for `iteratedCover` when `a ≤ b`. -/
theorem iteratedCover_succ_right {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    (α : Finset (Set X)) {a b : ℕ} (hab : a ≤ b) (σ : IFSPath 𝔙) :
    iteratedCover 𝔙 α a (b + 1) σ =
      coverJoin (iteratedCover 𝔙 α a b σ) (pullbackCover (pathComp σ (b + 1)) α) := by
  have hab1 : a ≤ b + 1 := Nat.le_succ_of_le hab
  have hsub : b + 1 - a = (b - a) + 1 := Nat.succ_sub hab
  have hidx : a + (b - a) + 1 = b + 1 := by omega
  simp only [iteratedCover_def, hab, hab1, ↓reduceIte, hsub, hidx]

/-- Splitting identity $\alpha_a^b(\sigma) = \alpha_a^c(\sigma) \vee \alpha_{c+1}^b(\sigma)$
for `a ≤ c < b`. -/
theorem iteratedCover_append {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    (α : Finset (Set X)) {a c b : ℕ} (hac : a ≤ c) (hcb : c < b) (σ : IFSPath 𝔙) :
    iteratedCover 𝔙 α a b σ =
      coverJoin (iteratedCover 𝔙 α a c σ) (iteratedCover 𝔙 α (c + 1) b σ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hcb)
  induction d with
  | zero =>
    rw [add_zero, iteratedCover_succ_right 𝔙 α hac, iteratedCover_self]
  | succ d ih =>
    have hle1 : a ≤ c + 1 + d := by omega
    have hle2 : c + 1 ≤ c + 1 + d := Nat.le_add_right _ _
    rw [← add_assoc, iteratedCover_succ_right 𝔙 α hle1, ih (by omega),
      iteratedCover_succ_right 𝔙 α hle2, coverJoin_assoc]

/-- Pulling back `iteratedCover 𝔙 α a b (shiftPath σ k)` along `pathComp σ k` shifts indices by
`k`. -/
theorem iteratedCover_shiftPath {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    (α : Finset (Set X)) (k : ℕ) {a b : ℕ} (hab : a ≤ b) (σ : IFSPath 𝔙) :
    pullbackCover (pathComp σ k) (iteratedCover 𝔙 α a b (shiftPath σ k)) =
      iteratedCover 𝔙 α (k + a) (k + b) σ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    rw [add_zero, iteratedCover_self, iteratedCover_self, ← pullbackCover_trans, ← pathComp_add]
  | succ d ih =>
    have hle1 : a ≤ a + d := Nat.le_add_right _ _
    have hle2 : k + a ≤ k + (a + d) := Nat.add_le_add_left hle1 k
    have hidx : k + (a + d + 1) = k + (a + d) + 1 := by omega
    rw [← add_assoc, iteratedCover_succ_right 𝔙 α hle1, pullbackCover_coverJoin, ih hle1,
      hidx, iteratedCover_succ_right 𝔙 α hle2, ← pullbackCover_trans, ← pathComp_add, hidx]

/-- Every member of `iteratedCover 𝔙 α a b σ` has open trace on `admissibleDomain 𝔙 σ`. -/
theorem isOpen_subspace_mem_iteratedCover {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) {α : Finset (Set X)} (hα : ∀ U ∈ α, IsOpen U) (a b : ℕ)
    (σ : IFSPath 𝔙) {V : Set X} (hV : V ∈ iteratedCover 𝔙 α a b σ) :
    IsOpen ((Subtype.val : admissibleDomain 𝔙 σ → X) ⁻¹' V) := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing V with
    | zero =>
      rw [add_zero, iteratedCover_self] at hV
      exact isOpen_subspace_mem_pullbackCover (fun _ hx ↦ mem_admissibleDomain_iff.mp hx a) hα hV
    | succ d ih =>
      have hle : a ≤ a + d := Nat.le_add_right a d
      rw [← add_assoc, iteratedCover_succ_right 𝔙 α hle] at hV
      obtain ⟨U₁, hU₁, U₂, hU₂, rfl⟩ := mem_coverJoin_iff.mp hV
      exact (ih hU₁ (Nat.le_add_right a d)).inter
        (isOpen_subspace_mem_pullbackCover (fun _ hx ↦ mem_admissibleDomain_iff.mp hx _) hα hU₂)
  · rw [iteratedCover_of_lt 𝔙 α (Nat.not_le.mp hab), Finset.mem_singleton] at hV
    subst hV
    exact isOpen_univ

/-- `admissibleDomain 𝔙 σ` is covered by `iteratedCover 𝔙 α a b σ` whenever `α` covers `Set.univ`.
-/
theorem admissibleDomain_subset_iUnion_iteratedCover {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) {α : Finset (Set X)} (hcov : Set.univ ⊆ ⋃ U ∈ α, U) (a b : ℕ)
    (σ : IFSPath 𝔙) :
    admissibleDomain 𝔙 σ ⊆ ⋃ V ∈ iteratedCover 𝔙 α a b σ, V := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero =>
      rw [add_zero, iteratedCover_self]
      exact subset_iUnion_pullbackCover (fun _ hx ↦ mem_admissibleDomain_iff.mp hx a)
        ((subset_univ _).trans hcov)
    | succ d ih =>
      have hle : a ≤ a + d := Nat.le_add_right a d
      rw [← add_assoc, iteratedCover_succ_right 𝔙 α hle]
      intro x hx
      obtain ⟨U₁, hU₁, hx₁⟩ := mem_iUnion₂.mp (ih hle hx)
      obtain ⟨U₂, hU₂, hx₂⟩ := mem_iUnion₂.mp
        (subset_iUnion_pullbackCover (fun _ h ↦ mem_admissibleDomain_iff.mp h _)
          ((subset_univ _).trans hcov) hx)
      exact mem_iUnion₂.mpr ⟨U₁ ∩ U₂, mem_coverJoin_iff.mpr ⟨U₁, hU₁, U₂, hU₂, rfl⟩, ⟨hx₁, hx₂⟩⟩
  · rw [iteratedCover_of_lt 𝔙 α (Nat.not_le.mp hab)]
    intro x _
    exact mem_iUnion₂.mpr ⟨Set.univ, Finset.mem_singleton_self _, mem_univ x⟩

/-- Refinement of base covers lifts to `iteratedCover`. -/
theorem RefinesOn.iteratedCover {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    {β α : Finset (Set X)} (href : RefinesOn Set.univ β α) (a b : ℕ) (σ : IFSPath 𝔙) :
    RefinesOn (admissibleDomain 𝔙 σ) (iteratedCover 𝔙 β a b σ) (iteratedCover 𝔙 α a b σ) := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero =>
      rw [add_zero, iteratedCover_self, iteratedCover_self]
      exact href.pullbackCover (fun _ hx ↦ mem_admissibleDomain_iff.mp hx a) (mapsTo_univ _ _)
    | succ d ih =>
      have hle : a ≤ a + d := Nat.le_add_right a d
      rw [← add_assoc, iteratedCover_succ_right 𝔙 β hle,
        iteratedCover_succ_right 𝔙 α hle]
      exact (ih hle).coverJoin
        (href.pullbackCover (fun _ hx ↦ mem_admissibleDomain_iff.mp hx _) (mapsTo_univ _ _))
  · rw [iteratedCover_of_lt 𝔙 β (Nat.not_le.mp hab),
      iteratedCover_of_lt 𝔙 α (Nat.not_le.mp hab)]
    exact RefinesOn.refl _ _

/-- Monotonicity of `coverDeg (iteratedCover ...)` under base-cover refinement. -/
theorem coverDeg_iteratedCover_mono_refinement {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) {β α : Finset (Set X)} (hβ : IsOpenCoverOn Set.univ β)
    (href : RefinesOn Set.univ β α) (a b : ℕ) (σ : IFSPath 𝔙) :
    coverDeg (iteratedCover 𝔙 α a b σ) (admissibleDomain 𝔙 σ) ≤
      coverDeg (iteratedCover 𝔙 β a b σ) (admissibleDomain 𝔙 σ) :=
  coverDeg_mono_refinement_of_subspaceOpen
    (fun _ hV ↦ isOpen_subspace_mem_iteratedCover 𝔙 hβ.1 a b σ hV)
    (admissibleDomain_subset_iUnion_iteratedCover 𝔙 hβ.2 a b σ)
    (href.iteratedCover 𝔙 a b σ)

/-- Enlarging the time window `[a, b] ⊆ [a', b']` (with `a ≤ b`) refines `iteratedCover`. -/
theorem refinesOn_iteratedCover_mono_range {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) (α : Finset (Set X)) {a' a b b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b')
    (hab : a ≤ b) (σ : IFSPath 𝔙) :
    RefinesOn (admissibleDomain 𝔙 σ) (iteratedCover 𝔙 α a' b' σ) (iteratedCover 𝔙 α a b σ) := by
  have h1 : RefinesOn (admissibleDomain 𝔙 σ)
      (iteratedCover 𝔙 α a' b σ) (iteratedCover 𝔙 α a b σ) := by
    rcases eq_or_lt_of_le ha with rfl | hlt
    · exact RefinesOn.refl _ _
    · have hsplit := iteratedCover_append 𝔙 α (a := a') (c := a - 1) (b := b)
        (by omega) (by omega) σ
      rw [show a - 1 + 1 = a by omega] at hsplit
      rw [hsplit]
      exact RefinesOn.coverJoin_right _ _ _
  have h2 : RefinesOn (admissibleDomain 𝔙 σ)
      (iteratedCover 𝔙 α a' b' σ) (iteratedCover 𝔙 α a' b σ) := by
    rcases eq_or_lt_of_le hb with rfl | hlt
    · exact RefinesOn.refl _ _
    · rw [iteratedCover_append 𝔙 α (a := a') (c := b) (b := b') (ha.trans hab) hlt σ]
      exact RefinesOn.coverJoin_left _ _ _
  exact h2.trans h1

/-- Monotonicity of `coverDeg (iteratedCover ...)` with respect to the time interval `[a, b]`. -/
theorem coverDeg_iteratedCover_mono_range {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) {α : Finset (Set X)} (hα : IsOpenCoverOn Set.univ α) {a' a b b' : ℕ}
    (ha : a' ≤ a) (hb : b ≤ b') (hab : a ≤ b) (σ : IFSPath 𝔙) :
    coverDeg (iteratedCover 𝔙 α a b σ) (admissibleDomain 𝔙 σ) ≤
      coverDeg (iteratedCover 𝔙 α a' b' σ) (admissibleDomain 𝔙 σ) :=
  coverDeg_mono_refinement_of_subspaceOpen
    (fun _ hV ↦ isOpen_subspace_mem_iteratedCover 𝔙 hα.1 a' b' σ hV)
    (admissibleDomain_subset_iUnion_iteratedCover 𝔙 hα.2 a' b' σ)
    (refinesOn_iteratedCover_mono_range 𝔙 α ha hb hab σ)

/-- **Subadditivity along constant paths**: for `v ∈ 𝔙` and `m, n ≥ 1`,
$\mathcal{D}(\alpha_0^{m+n-1}(\sigma_v), \Sigma_{\sigma_v}) \le
\mathcal{D}(\alpha_0^{m-1}(\sigma_v), \Sigma_{\sigma_v}) +
\mathcal{D}(\alpha_0^{n-1}(\sigma_v), \Sigma_{\sigma_v})$. -/
theorem coverDeg_iteratedCover_add_le {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X)
    {v : PartialHomeomorph X X} (hv : v ∈ 𝔙) {α : Finset (Set X)} (hα : IsOpenCoverOn Set.univ α)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    coverDeg (iteratedCover 𝔙 α 0 (m + n - 1) (constPath hv))
        (admissibleDomain 𝔙 (constPath hv)) ≤
      coverDeg (iteratedCover 𝔙 α 0 (m - 1) (constPath hv))
          (admissibleDomain 𝔙 (constPath hv)) +
        coverDeg (iteratedCover 𝔙 α 0 (n - 1) (constPath hv))
          (admissibleDomain 𝔙 (constPath hv)) := by
  let σ := constPath hv
  let A := admissibleDomain 𝔙 σ
  have hmapsA : MapsTo (pathComp σ m) A A := by
    simpa only [A, σ, shiftPath_constPath] using mapsTo_admissibleDomain 𝔙 σ m
  have hsplit : iteratedCover 𝔙 α 0 (m + n - 1) σ =
      coverJoin (iteratedCover 𝔙 α 0 (m - 1) σ)
        (pullbackCover (pathComp σ m) (iteratedCover 𝔙 α 0 (n - 1) σ)) := by
    have h1 := iteratedCover_append 𝔙 α (a := 0) (c := m - 1) (b := m + n - 1)
      (Nat.zero_le _) (by omega) σ
    rw [show m - 1 + 1 = m by omega] at h1
    rw [h1, show m = m + 0 by omega, show m + 0 + n - 1 = m + (n - 1) by omega,
      ← iteratedCover_shiftPath 𝔙 α m (Nat.zero_le (n - 1)) σ, shiftPath_constPath, add_zero]
  obtain ⟨β₁, hβ₁c, hβ₁r, _⟩ := exists_isOpenCoverOn_of_subspaceOpen
    (fun _ hV ↦ isOpen_subspace_mem_iteratedCover 𝔙 hα.1 0 (m - 1) σ hV)
    (admissibleDomain_subset_iUnion_iteratedCover 𝔙 hα.2 0 (m - 1) σ)
  let β₂ := pullbackCover (pathComp σ m) (iteratedCover 𝔙 α 0 (n - 1) σ)
  have hβ₂_open : ∀ W ∈ β₂, IsOpen ((Subtype.val : A → X) ⁻¹' W) := fun _ hW ↦
    isOpen_subspace_pullbackCover_of_subspaceOpen
      (fun _ hx ↦ mem_admissibleDomain_iff.mp hx m) hmapsA
      (fun _ hV ↦ isOpen_subspace_mem_iteratedCover 𝔙 hα.1 0 (n - 1) σ hV) hW
  have hβ₂_cov : A ⊆ ⋃ W ∈ β₂, W :=
    subset_iUnion_pullbackCover (fun _ hx ↦ mem_admissibleDomain_iff.mp hx m) <|
      (mapsTo_admissibleDomain 𝔙 σ m).image_subset.trans <| by
        rw [shiftPath_constPath]
        exact admissibleDomain_subset_iUnion_iteratedCover 𝔙 hα.2 0 (n - 1) σ
  obtain ⟨β₂₀, hβ₂₀c, hβ₂₀r, _⟩ := exists_isOpenCoverOn_of_subspaceOpen hβ₂_open hβ₂_cov
  rw [hsplit]
  refine (coverDeg_coverJoin_le ⟨β₁, hβ₁c, hβ₁r⟩ ⟨β₂₀, hβ₂₀c, hβ₂₀r⟩).trans
    (Nat.add_le_add_left ?_ _)
  obtain ⟨γ₀, hγ₀c, hγ₀r, _⟩ := exists_isOpenCoverOn_of_subspaceOpen
    (fun _ hV ↦ isOpen_subspace_mem_iteratedCover 𝔙 hα.1 0 (n - 1) σ hV)
    (admissibleDomain_subset_iUnion_iteratedCover 𝔙 hα.2 0 (n - 1) σ)
  obtain ⟨γ, hγc, hγr, hγo⟩ := (coverDeg_le_iff ⟨_, hγ₀c, hγ₀r⟩).mp le_rfl
  have hγpb_open : ∀ W ∈ pullbackCover (pathComp σ m) γ,
      IsOpen ((Subtype.val : A → X) ⁻¹' W) := fun _ hW ↦
    isOpen_subspace_pullbackCover_of_subspaceOpen
      (fun _ hx ↦ mem_admissibleDomain_iff.mp hx m) hmapsA
      (fun _ hV ↦ (hγc.1 _ hV).preimage continuous_subtype_val) hW
  have hγpb_cov : A ⊆ ⋃ W ∈ pullbackCover (pathComp σ m) γ, W :=
    subset_iUnion_pullbackCover (fun _ hx ↦ mem_admissibleDomain_iff.mp hx m) <|
      (mapsTo_admissibleDomain 𝔙 σ m).image_subset.trans <| by
        rw [shiftPath_constPath]
        exact hγc.2
  exact (coverDeg_mono_refinement_of_subspaceOpen hγpb_open hγpb_cov
    (hγr.pullbackCover (fun _ hx ↦ mem_admissibleDomain_iff.mp hx m) hmapsA)).trans
      ((coverDeg_pullbackCover_le (fun _ hx ↦ mem_admissibleDomain_iff.mp hx m) hmapsA hγc).trans
        ((coverDeg_le_coverOrd hγc).trans hγo))

/-- **Fekete convergence along constant paths**: for `v ∈ 𝔙` and any finite open cover `α` of
`X`, the sequence $\mathcal{D}(\alpha_0^{n-1}(\sigma_v), \Sigma_{\sigma_v}) / n$ converges in
`ℝ≥0∞` as $n \to \infty$. -/
theorem tendsto_coverDeg_iteratedCover_div {X : Type*} [PseudoMetricSpace X]
    (𝔙 : FunctionSystem X) {v : PartialHomeomorph X X} (hv : v ∈ 𝔙) {α : Finset (Set X)}
    (hα : IsOpenCoverOn Set.univ α) :
    ∃ L : ℝ≥0∞, Tendsto (fun n : ℕ ↦
      ((coverDeg (iteratedCover 𝔙 α 0 (n - 1) (constPath hv))
        (admissibleDomain 𝔙 (constPath hv)) : ℝ≥0∞) / (n : ℝ≥0∞))) atTop (𝓝 L) := by
  let u : ℕ → ℝ := fun n ↦
    if n = 0 then 0
    else (coverDeg (iteratedCover 𝔙 α 0 (n - 1) (constPath hv))
      (admissibleDomain 𝔙 (constPath hv)) : ℝ)
  have hu_sub : Subadditive u := by
    intro m n
    rcases m.eq_zero_or_pos with rfl | hm
    · simp [u]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [u]
    have hmn : m + n ≠ 0 := by omega
    simp only [u, hm.ne', hn.ne', hmn, ↓reduceIte]
    exact_mod_cast coverDeg_iteratedCover_add_le 𝔙 hv hα hm hn
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ u n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [u]
    · simp only [u, hn.ne', ↓reduceIte]
      positivity
  refine ⟨ENNReal.ofReal hu_sub.lim, ?_⟩
  refine ((ENNReal.continuous_ofReal.tendsto hu_sub.lim).comp (hu_sub.tendsto_lim hbdd)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  simp only [Function.comp_apply, u, hn0, ↓reduceIte]
  rw [ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

end PullbackAndIteratedCovers

/-! ## Section 2: Pathwise and System Mean Dimension (Definition 2.4 & Lemma 2.5) -/

section MeanDimensionDefinitions

/-- Pathwise topological mean dimension $\mathrm{mdim}(X, \mathfrak{V}, \sigma)$ of a path
`σ : IFSPath 𝔙`, defined as the supremum over finite open covers `α` of `X` of
$\limsup_{n \to \infty} \mathcal{D}(\alpha_0^{n-1}(\sigma), \Sigma_\sigma) / n$. -/
noncomputable def pathMeanDim {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    (σ : IFSPath 𝔙) : ℝ≥0∞ :=
  ⨆ (α : Finset (Set X)) (_ : IsOpenCoverOn Set.univ α),
    limsup (fun n : ℕ ↦
      ((coverDeg (iteratedCover 𝔙 α 0 (n - 1) σ) (admissibleDomain 𝔙 σ) : ℝ≥0∞) / (n : ℝ≥0∞)))
      atTop

/-- Definitional formula for `pathMeanDim`. -/
theorem pathMeanDim_def {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    (σ : IFSPath 𝔙) :
    pathMeanDim 𝔙 σ =
      ⨆ (α : Finset (Set X)) (_ : IsOpenCoverOn Set.univ α),
        limsup (fun n : ℕ ↦
          ((coverDeg (iteratedCover 𝔙 α 0 (n - 1) σ) (admissibleDomain 𝔙 σ) : ℝ≥0∞) /
            (n : ℝ≥0∞))) atTop := rfl

/-- Along a constant path `constPath hv`, the `limsup` in `pathMeanDim` equals the Fekete limit.
-/
theorem pathMeanDim_constPath_eq_iSup_lim {X : Type*} [PseudoMetricSpace X]
    (𝔙 : FunctionSystem X) {v : PartialHomeomorph X X} (hv : v ∈ 𝔙) :
    pathMeanDim 𝔙 (constPath hv) =
      ⨆ (α : Finset (Set X)) (hα : IsOpenCoverOn Set.univ α),
        (tendsto_coverDeg_iteratedCover_div 𝔙 hv hα).choose := by
  rw [pathMeanDim_def]
  refine iSup_congr fun α ↦ iSup_congr fun hα ↦ ?_
  exact (tendsto_coverDeg_iteratedCover_div 𝔙 hv hα).choose_spec.limsup_eq

/-- Topological mean dimension $\mathrm{mdim}(X, \mathfrak{V}) = \sup_{\sigma \in \Sigma}
\mathrm{mdim}(X, \mathfrak{V}, \sigma)$ of a function system `𝔙` on `X`. -/
noncomputable def meanDim {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X) : ℝ≥0∞ :=
  ⨆ σ : IFSPath 𝔙, pathMeanDim 𝔙 σ

/-- Definitional formula for `meanDim`. -/
theorem meanDim_def {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X) :
    meanDim 𝔙 = ⨆ σ : IFSPath 𝔙, pathMeanDim 𝔙 σ := rfl

/-- Every path's mean dimension bounds `meanDim 𝔙` from below. -/
theorem pathMeanDim_le_meanDim {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    (σ : IFSPath 𝔙) : pathMeanDim 𝔙 σ ≤ meanDim 𝔙 :=
  le_iSup (pathMeanDim 𝔙) σ

/-- If `admissibleDomain 𝔙 σ` has finite covering dimension, then `pathMeanDim 𝔙 σ = 0`. -/
theorem pathMeanDim_eq_zero_of_hasCoveringDimLE_admissibleDomain {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) {d : ℕ}
    (hdim : HasCoveringDimLE (admissibleDomain 𝔙 σ) d) :
    pathMeanDim 𝔙 σ = 0 := by
  rw [pathMeanDim_def]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun α hα ↦ ?_)
  have hlim0 : Tendsto (fun n : ℕ ↦ (d : ℝ≥0∞) / (n : ℝ≥0∞)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ (d : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [← ENNReal.ofReal_zero]
    refine ((ENNReal.continuous_ofReal.tendsto 0).comp hreal).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    simp only [Function.comp_apply]
    rw [ENNReal.ofReal_div_of_pos hn_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [← hlim0.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.div_le_div_right ?_ _)
  exact Nat.cast_le.mpr <| coverDeg_le_of_hasCoveringDimLE_subtype hdim
    (fun _ hV ↦ isOpen_subspace_mem_iteratedCover 𝔙 hα.1 0 (n - 1) σ hV)
    (admissibleDomain_subset_iUnion_iteratedCover 𝔙 hα.2 0 (n - 1) σ)

/-- **Finite-dimensional vanishing**: if `X` has finite covering dimension (`∃ d, HasCoveringDimLE
X d`), then `meanDim 𝔙 = 0`. -/
theorem meanDim_eq_zero_of_hasFiniteCoveringDim {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) (hfin : ∃ d : ℕ, HasCoveringDimLE X d) :
    meanDim 𝔙 = 0 := by
  obtain ⟨d, hdim⟩ := hfin
  rw [meanDim_def]
  exact nonpos_iff_eq_zero.mp (iSup_le fun σ ↦
    (pathMeanDim_eq_zero_of_hasCoveringDimLE_admissibleDomain 𝔙 σ
      ((isClosed_admissibleDomain 𝔙 σ).hasCoveringDimLE hdim)).le)

/-- **Lemma 2.5**: on a compact metric space `X`, `pathMeanDim 𝔙 σ` can be computed along any
sequence `α : ℕ → Finset (Set X)` of finite open covers of `X` whose mesh tends to `0`. -/
theorem pathMeanDim_eq_iSup_seq {X : Type*} [MetricSpace X] [CompactSpace X]
    (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (α : ℕ → Finset (Set X))
    (hα : ∀ k : ℕ, IsOpenCoverOn Set.univ (α k))
    (hmesh : ∀ δ > 0, ∃ k : ℕ, ∀ U ∈ α k, ∀ x ∈ U, ∀ y ∈ U, dist x y < δ) :
    pathMeanDim 𝔙 σ =
      ⨆ k : ℕ, limsup (fun n : ℕ ↦
        ((coverDeg (iteratedCover 𝔙 (α k) 0 (n - 1) σ) (admissibleDomain 𝔙 σ) : ℝ≥0∞) /
          (n : ℝ≥0∞))) atTop := by
  rcases isEmpty_or_nonempty X with _ | hne
  · have hemp : admissibleDomain 𝔙 σ = ∅ := Set.eq_empty_of_isEmpty _
    have h0 : pathMeanDim 𝔙 σ = 0 := by
      rw [pathMeanDim_def]; refine nonpos_iff_eq_zero.mp (iSup₂_le fun β _ ↦ ?_); simp [hemp]
    rw [h0]; symm; refine nonpos_iff_eq_zero.mp (iSup_le fun k ↦ ?_); simp [hemp]
  · obtain ⟨x₀⟩ := hne
    refine le_antisymm ?_ ?_
    · rw [pathMeanDim_def]
      refine iSup₂_le fun β hβ ↦ ?_
      obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set X))
        (c := fun V : ↥β ↦ V.1) isCompact_univ (fun V ↦ hβ.1 V.1 V.2)
        (fun x hx ↦ by
          obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.mp (hβ.2 hx)
          exact mem_iUnion.mpr ⟨⟨V, hV⟩, hxV⟩)
      obtain ⟨k, hk⟩ := hmesh δ hδ
      have hβ_ne : β.Nonempty := by
        obtain ⟨V, hV, _⟩ := mem_iUnion₂.mp (hβ.2 (mem_univ x₀)); exact ⟨V, hV⟩
      have href : RefinesOn Set.univ (α k) β := fun U hU ↦ by
        rcases U.eq_empty_or_nonempty with rfl | ⟨x, hxU⟩
        · obtain ⟨V, hV⟩ := hβ_ne; exact ⟨V, hV, by simp⟩
        · obtain ⟨V, hV⟩ := hleb x (mem_univ x)
          refine ⟨V.1, V.2, fun y ⟨hyU, hyuniv⟩ ↦ ⟨hV ?_, hyuniv⟩⟩
          rw [Metric.mem_ball, dist_comm]; exact hk U hU x hxU y hyU
      refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.div_le_div_right ?_ _)).trans
        (le_iSup (fun m : ℕ ↦ limsup (fun n : ℕ ↦
          ((coverDeg (iteratedCover 𝔙 (α m) 0 (n - 1) σ) (admissibleDomain 𝔙 σ) : ℝ≥0∞) /
            (n : ℝ≥0∞))) atTop) k)
      exact Nat.cast_le.mpr (coverDeg_iteratedCover_mono_refinement 𝔙 (hα k) href 0 (n - 1) σ)
    · rw [pathMeanDim_def]
      exact iSup_le fun k ↦ le_iSup₂ (f := fun β (_ : IsOpenCoverOn Set.univ β) ↦
        limsup (fun n : ℕ ↦
          ((coverDeg (iteratedCover 𝔙 β 0 (n - 1) σ) (admissibleDomain 𝔙 σ) : ℝ≥0∞) /
            (n : ℝ≥0∞))) atTop) (α k) (hα k)

end MeanDimensionDefinitions

/-! ## Section 3: Iterate Scaling (Proposition 2.6) and Infinite Mean Dimension (Corollary 2.7) -/

section IterateScaling

private lemma partialHomeomorphIter_add {X : Type*} [TopologicalSpace X]
    (v : PartialHomeomorph X X) (m n : ℕ) :
    partialHomeomorphIter v (m + n) =
      partialHomeomorphTrans (partialHomeomorphIter v m) (partialHomeomorphIter v n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, partialHomeomorphIter_succ, ih, partialHomeomorphTrans_assoc,
      ← partialHomeomorphIter_succ]

private lemma partialHomeomorphIter_mul {X : Type*} [TopologicalSpace X]
    (v : PartialHomeomorph X X) (m n : ℕ) :
    partialHomeomorphIter (partialHomeomorphIter v m) n = partialHomeomorphIter v (m * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialHomeomorphIter_succ, ih, ← partialHomeomorphIter_add, Nat.mul_succ]

private lemma admissibleDomain_constPath_iter_eq {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) {v : PartialHomeomorph X X} (hv : v ∈ 𝔙) {n : ℕ} (hn : 1 ≤ n)
    (hvn : partialHomeomorphIter v n ∈ 𝔙) :
    admissibleDomain 𝔙 (constPath hvn) = admissibleDomain 𝔙 (constPath hv) := by
  ext x
  simp only [mem_admissibleDomain_iff, pathComp_constPath, partialHomeomorphIter_mul]
  refine ⟨fun h m ↦ ?_, fun h k ↦ h (n * k)⟩
  have hle : m ≤ n * m := Nat.le_mul_of_pos_left m hn
  have hanti : (partialHomeomorphIter v (n * m)).source ⊆ (partialHomeomorphIter v m).source := by
    simpa only [pathComp_constPath] using pathComp_source_anti (constPath hv) hle
  exact hanti (h m)

/-- **Proposition 2.6 (`\label{p1}`)**: for `v ∈ 𝔙` and `n ≥ 1` with `v^n ∈ 𝔙`,
$\mathrm{mdim}(X, \mathfrak{V}, \sigma_{v^n}) = n \cdot \mathrm{mdim}(X, \mathfrak{V}, \sigma_v)$.
-/
theorem pathMeanDim_constPath_iter {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X)
    {v : PartialHomeomorph X X} (hv : v ∈ 𝔙) {n : ℕ} (hn : 1 ≤ n)
    (hvn : partialHomeomorphIter v n ∈ 𝔙) :
    pathMeanDim 𝔙 (constPath hvn) = (n : ℝ≥0∞) * pathMeanDim 𝔙 (constPath hv) := by
  let A := admissibleDomain 𝔙 (constPath hv)
  have hA_eq : admissibleDomain 𝔙 (constPath hvn) = A :=
    admissibleDomain_constPath_iter_eq 𝔙 hv hn hvn
  have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hmul_top : Tendsto (fun k : ℕ ↦ k * n) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N, fun _ hk ↦ by nlinarith⟩
  refine le_antisymm ?_ ?_
  · rw [pathMeanDim_def]
    refine iSup₂_le fun α hα ↦ ?_
    obtain ⟨L, hL⟩ := tendsto_coverDeg_iteratedCover_div 𝔙 hv hα
    have hL_le : L ≤ pathMeanDim 𝔙 (constPath hv) := by
      rw [pathMeanDim_def, ← hL.limsup_eq]
      exact le_iSup₂ (f := fun β (_ : IsOpenCoverOn Set.univ β) ↦ limsup (fun m : ℕ ↦
        ((coverDeg (iteratedCover 𝔙 β 0 (m - 1) (constPath hv)) A : ℝ≥0∞) / (m : ℝ≥0∞))) atTop)
        α hα
    have hlim_mul : Tendsto (fun k : ℕ ↦ (n : ℝ≥0∞) *
        ((coverDeg (iteratedCover 𝔙 α 0 (k * n - 1) (constPath hv)) A : ℝ≥0∞) /
          ((k * n : ℕ) : ℝ≥0∞))) atTop (𝓝 ((n : ℝ≥0∞) * L)) :=
      ENNReal.Tendsto.const_mul (hL.comp hmul_top) (Or.inr hn_top)
    have hlimsup_le : limsup (fun k : ℕ ↦
        ((coverDeg (iteratedCover 𝔙 α 0 (k - 1) (constPath hvn))
          (admissibleDomain 𝔙 (constPath hvn)) : ℝ≥0∞) / (k : ℝ≥0∞))) atTop ≤
        limsup (fun k : ℕ ↦ (n : ℝ≥0∞) *
          ((coverDeg (iteratedCover 𝔙 α 0 (k * n - 1) (constPath hv)) A : ℝ≥0∞) /
            ((k * n : ℕ) : ℝ≥0∞))) atTop := by
      refine limsup_le_limsup ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have href : RefinesOn A (iteratedCover 𝔙 α 0 (k * n - 1) (constPath hv))
          (iteratedCover 𝔙 α 0 (k - 1) (constPath hvn)) := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero =>
          rw [add_zero, Nat.sub_self, iteratedCover_self, pathComp_constPath,
            partialHomeomorphIter_zero, ← partialHomeomorphIter_zero v, ← pathComp_constPath hv 0,
            ← iteratedCover_self 𝔙 α 0 (constPath hv)]
          exact refinesOn_iteratedCover_mono_range 𝔙 α le_rfl (Nat.zero_le _) le_rfl (constPath hv)
        | succ d ih =>
          have hd1 : 1 ≤ 1 + d := by omega
          have hsucc : 1 + (d + 1) - 1 = (1 + d - 1) + 1 := by omega
          rw [hsucc, iteratedCover_succ_right 𝔙 α (Nat.zero_le _) (constPath hvn)]
          have hstep_le : (1 + d) * n + 1 ≤ (1 + (d + 1)) * n := by nlinarith
          have hlt_prod : (1 + d) * n - 1 < (1 + (d + 1)) * n - 1 :=
            Nat.sub_lt_sub_right (by nlinarith : 1 ≤ (1 + d) * n) (Nat.lt_of_succ_le hstep_le)
          have hupper_le : (1 + d) * n ≤ (1 + (d + 1)) * n - 1 :=
            Nat.le_sub_one_of_lt (Nat.lt_of_succ_le hstep_le)
          refine refinesOn_to_coverJoin ?_ ?_
          · exact (refinesOn_iteratedCover_mono_range 𝔙 α le_rfl hlt_prod.le (Nat.zero_le _)
              (constPath hv)).trans (ih hd1)
          · have hmul_eq : n * (1 + d - 1 + 1) = (1 + d) * n := by
              have : 1 + d - 1 + 1 = 1 + d := by omega
              rw [this, mul_comm]
            rw [pathComp_constPath, partialHomeomorphIter_mul, ← pathComp_constPath hv, hmul_eq,
              ← iteratedCover_self 𝔙 α ((1 + d) * n) (constPath hv)]
            exact refinesOn_iteratedCover_mono_range 𝔙 α (Nat.zero_le _) hupper_le le_rfl
              (constPath hv)
      have hdeg_le : coverDeg (iteratedCover 𝔙 α 0 (k - 1) (constPath hvn)) A ≤
          coverDeg (iteratedCover 𝔙 α 0 (k * n - 1) (constPath hv)) A :=
        coverDeg_mono_refinement_of_subspaceOpen
          (fun _ hV ↦ isOpen_subspace_mem_iteratedCover 𝔙 hα.1 0 (k * n - 1) (constPath hv) hV)
          (admissibleDomain_subset_iUnion_iteratedCover 𝔙 hα.2 0 (k * n - 1) (constPath hv))
          href
      rw [hA_eq]
      calc ((coverDeg (iteratedCover 𝔙 α 0 (k - 1) (constPath hvn)) A : ℝ≥0∞) / (k : ℝ≥0∞))
          ≤ ((coverDeg (iteratedCover 𝔙 α 0 (k * n - 1) (constPath hv)) A : ℝ≥0∞) / (k : ℝ≥0∞)) :=
            ENNReal.div_le_div_right (Nat.cast_le.mpr hdeg_le) _
        _ = (n : ℝ≥0∞) * ((coverDeg (iteratedCover 𝔙 α 0 (k * n - 1) (constPath hv)) A : ℝ≥0∞) /
              ((k * n : ℕ) : ℝ≥0∞)) := by
            rw [Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
                (Or.inl (ENNReal.natCast_ne_top k)), ← mul_assoc, mul_comm (n : ℝ≥0∞), mul_assoc]
            congr 1
            rw [← mul_assoc, mul_right_comm, ENNReal.mul_inv_cancel hn_ne0 hn_top, one_mul]
    exact hlimsup_le.trans ((hlim_mul.limsup_eq).trans_le (mul_le_mul_right hL_le _))
  · rw [pathMeanDim_constPath_eq_iSup_lim 𝔙 hv, ENNReal.mul_iSup]
    refine iSup_le fun α ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_le fun hα ↦ ?_
    let β := iteratedCover 𝔙 α 0 (n - 1) (constPath hv)
    have hβ_open : ∀ W ∈ β, IsOpen ((Subtype.val : A → X) ⁻¹' W) := fun _ hW ↦
      isOpen_subspace_mem_iteratedCover 𝔙 hα.1 0 (n - 1) (constPath hv) hW
    have hβ_cov : A ⊆ ⋃ W ∈ β, W :=
      admissibleDomain_subset_iUnion_iteratedCover 𝔙 hα.2 0 (n - 1) (constPath hv)
    rcases β.eq_empty_or_nonempty with hβ_emp | hβ_ne
    · have hA_emp : A = ∅ := eq_empty_of_subset (by simpa [hβ_emp] using hβ_cov) rfl
      have hL0 : (tendsto_coverDeg_iteratedCover_div 𝔙 hv hα).choose = 0 := by
        rw [← (tendsto_coverDeg_iteratedCover_div 𝔙 hv hα).choose_spec.limsup_eq]; simp [A, hA_emp]
      simp [hL0]
    · choose U_of hUo hUtr using fun W : ↥β ↦ isOpen_induced_iff.mp (hβ_open W.1 W.2)
      let β' : Finset (Set X) := insert Aᶜ (β.attach.image U_of)
      have hβ'_open : ∀ Z ∈ β', IsOpen Z := fun Z hZ ↦ by
        rcases Finset.mem_insert.mp hZ with rfl | hZ
        · exact (isClosed_admissibleDomain 𝔙 (constPath hv)).isOpen_compl
        · obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hZ; exact hUo W
      have hβ'_cov : Set.univ ⊆ ⋃ Z ∈ β', Z := fun x _ ↦ by
        by_cases hxA : x ∈ A
        · obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp (hβ_cov hxA)
          have hxU : x ∈ U_of ⟨W, hW⟩ :=
            (Set.ext_iff.mp (hUtr ⟨W, hW⟩) ⟨x, hxA⟩).mpr hxW
          exact mem_iUnion₂.mpr ⟨U_of ⟨W, hW⟩,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)), hxU⟩
        · exact mem_iUnion₂.mpr ⟨Aᶜ, Finset.mem_insert_self _ _, hxA⟩
      have hβ'_ref : RefinesOn A β' β := fun Z hZ ↦ by
        rcases Finset.mem_insert.mp hZ with rfl | hZ
        · obtain ⟨W₀, hW₀⟩ := hβ_ne; exact ⟨W₀, hW₀, by simp⟩
        · obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hZ
          exact ⟨W.1, W.2, fun x ⟨hxU, hxA⟩ ↦
            ⟨(Set.ext_iff.mp (hUtr W) ⟨x, hxA⟩).mp hxU, hxA⟩⟩
      let L := (tendsto_coverDeg_iteratedCover_div 𝔙 hv hα).choose
      have hL := (tendsto_coverDeg_iteratedCover_div 𝔙 hv hα).choose_spec
      have hlim_mul : Tendsto (fun k : ℕ ↦ (n : ℝ≥0∞) *
          ((coverDeg (iteratedCover 𝔙 α 0 (k * n - 1) (constPath hv)) A : ℝ≥0∞) /
            ((k * n : ℕ) : ℝ≥0∞))) atTop (𝓝 ((n : ℝ≥0∞) * L)) :=
        ENNReal.Tendsto.const_mul (hL.comp hmul_top) (Or.inr hn_top)
      rw [← hlim_mul.limsup_eq]
      refine (limsup_le_limsup
        (v := fun k : ℕ ↦ ((coverDeg (iteratedCover 𝔙 β' 0 (k - 1) (constPath hvn))
          (admissibleDomain 𝔙 (constPath hvn)) : ℝ≥0∞) / (k : ℝ≥0∞))) ?_).trans ?_
      · filter_upwards [eventually_ge_atTop 1] with k hk
        have href : RefinesOn A (iteratedCover 𝔙 β' 0 (k - 1) (constPath hvn))
            (iteratedCover 𝔙 α 0 (k * n - 1) (constPath hv)) := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
          induction d with
          | zero =>
            rw [add_zero, Nat.sub_self, iteratedCover_self, pathComp_constPath,
              partialHomeomorphIter_zero, pullbackCover_refl, one_mul]
            exact hβ'_ref
          | succ d ih =>
            have hd1 : 1 ≤ 1 + d := by omega
            have hsucc : 1 + (d + 1) - 1 = (1 + d - 1) + 1 := by omega
            have hlt_c : (1 + d) * n - 1 < (1 + (d + 1)) * n - 1 :=
              Nat.sub_lt_sub_right (by nlinarith : 1 ≤ (1 + d) * n) (by nlinarith)
            have hsplit := iteratedCover_append 𝔙 α (a := 0) (c := (1 + d) * n - 1)
              (b := (1 + (d + 1)) * n - 1) (Nat.zero_le _) hlt_c (constPath hv)
            have hidx1 : (1 + d) * n - 1 + 1 = (1 + d) * n + 0 := by
              have : 1 ≤ (1 + d) * n := by nlinarith
              omega
            have hidx2 : (1 + (d + 1)) * n - 1 = (1 + d) * n + (n - 1) := by
              have : (1 + (d + 1)) * n = (1 + d) * n + n := by ring
              omega
            have hcomp_eq : pathComp (constPath hvn) (1 + d - 1 + 1) =
                pathComp (constPath hv) ((1 + d) * n) := by
              rw [pathComp_constPath, partialHomeomorphIter_mul,
                show n * (1 + d - 1 + 1) = (1 + d) * n by
                  rw [show 1 + d - 1 + 1 = 1 + d by omega, mul_comm]]
              exact (pathComp_constPath hv ((1 + d) * n)).symm
            rw [hidx1, hidx2, ← iteratedCover_shiftPath 𝔙 α ((1 + d) * n)
              (Nat.zero_le (n - 1)) (constPath hv), shiftPath_constPath] at hsplit
            rw [hsucc, iteratedCover_succ_right 𝔙 β' (Nat.zero_le _) (constPath hvn),
              hidx2, hsplit, hcomp_eq]
            exact (ih hd1).coverJoin (hβ'_ref.pullbackCover
              (fun _ hx ↦ mem_admissibleDomain_iff.mp hx _)
              (by simpa only [A, shiftPath_constPath] using
                mapsTo_admissibleDomain 𝔙 (constPath hv) ((1 + d) * n)))
        have hdeg_le : coverDeg (iteratedCover 𝔙 α 0 (k * n - 1) (constPath hv)) A ≤
            coverDeg (iteratedCover 𝔙 β' 0 (k - 1) (constPath hvn)) A := by
          rw [← hA_eq] at href ⊢
          exact coverDeg_mono_refinement_of_subspaceOpen
            (fun _ hV ↦ isOpen_subspace_mem_iteratedCover 𝔙 hβ'_open 0 (k - 1) (constPath hvn) hV)
            (admissibleDomain_subset_iUnion_iteratedCover 𝔙 hβ'_cov 0 (k - 1) (constPath hvn))
            href
        rw [hA_eq]
        calc (n : ℝ≥0∞) * ((coverDeg (iteratedCover 𝔙 α 0 (k * n - 1) (constPath hv)) A : ℝ≥0∞) /
              ((k * n : ℕ) : ℝ≥0∞))
            = ((coverDeg (iteratedCover 𝔙 α 0 (k * n - 1) (constPath hv)) A : ℝ≥0∞) /
                (k : ℝ≥0∞)) := by
              rw [Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
                ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
                  (Or.inl (ENNReal.natCast_ne_top k)), ← mul_assoc, mul_comm (n : ℝ≥0∞), mul_assoc]
              congr 1
              rw [← mul_assoc, mul_right_comm, ENNReal.mul_inv_cancel hn_ne0 hn_top, one_mul]
          _ ≤ ((coverDeg (iteratedCover 𝔙 β' 0 (k - 1) (constPath hvn)) A : ℝ≥0∞) /
                (k : ℝ≥0∞)) := ENNReal.div_le_div_right (Nat.cast_le.mpr hdeg_le) _
      · rw [pathMeanDim_def]
        exact le_iSup₂ (f := fun γ (_ : IsOpenCoverOn Set.univ γ) ↦ limsup (fun k : ℕ ↦
          ((coverDeg (iteratedCover 𝔙 γ 0 (k - 1) (constPath hvn))
            (admissibleDomain 𝔙 (constPath hvn)) : ℝ≥0∞) / (k : ℝ≥0∞))) atTop)
          β' ⟨hβ'_open, hβ'_cov⟩

/-- **Corollary 2.7 (`\label{c1}`)**: if `v ∈ 𝔙`, `v^n ∈ 𝔙` for all `n ≥ 1`, and
$\mathrm{mdim}(X, \mathfrak{V}, \sigma_v) > 0$, then $\mathrm{mdim}(X, \mathfrak{V}) = \infty$. -/
theorem meanDim_eq_top_of_iter_mem {X : Type*} [PseudoMetricSpace X] (𝔙 : FunctionSystem X)
    {v : PartialHomeomorph X X} (hv : v ∈ 𝔙) (hiter : ∀ n ≥ 1, partialHomeomorphIter v n ∈ 𝔙)
    (hpos : 0 < pathMeanDim 𝔙 (constPath hv)) : meanDim 𝔙 = ⊤ := by
  let c := pathMeanDim 𝔙 (constPath hv)
  by_cases hc : c = ⊤
  · exact eq_top_iff.mpr (hc ▸ pathMeanDim_le_meanDim 𝔙 (constPath hv))
  · refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hpos.ne' hc
    obtain ⟨n, hn⟩ := exists_nat_gt ((r : ℝ) / c.toReal)
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, Nat.cast_zero] at hn; exact hn.not_ge (div_nonneg r.coe_nonneg hc_pos.le)
    calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal ((n : ℝ) * c.toReal) :=
          ENNReal.ofReal_le_ofReal (((div_lt_iff₀ hc_pos).mp hn).le)
      _ = (n : ℝ≥0∞) * c := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
            ENNReal.ofReal_toReal hc]
      _ = pathMeanDim 𝔙 (constPath (hiter n hn1)) :=
          (pathMeanDim_constPath_iter 𝔙 hv hn1 (hiter n hn1)).symm
      _ ≤ meanDim 𝔙 := pathMeanDim_le_meanDim 𝔙 (constPath (hiter n hn1))

end IterateScaling

/-! ## Section 4: Singleton Homeomorphism Bridge and Example 2.8(1)–(2) -/

section SingletonBridgeAndExamples

private def topSingletonPath {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :
    IFSPath (FunctionSystem.singleton f) :=
  constPath (FunctionSystem.mem_singleton_iff.mpr rfl)

private lemma admissibleDomain_singleton_eq_univ {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) :
    admissibleDomain (FunctionSystem.singleton f) (topSingletonPath f) = Set.univ := by
  ext x
  simp only [mem_admissibleDomain_iff, mem_univ, iff_true]
  intro k
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [pathComp_succ, partialHomeomorphTrans_source,
      FunctionSystem.mem_singleton_iff.mp ((topSingletonPath f) k).2]
    exact ⟨ih, mem_univ _⟩

private lemma mem_iteratedCover_singleton_iff {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (α : Finset (Set X)) {n : ℕ} (hn : 1 ≤ n) (W : Set X) :
    W ∈ iteratedCover (FunctionSystem.singleton f) α 0 (n - 1) (topSingletonPath f) ↔
      ∃ φ : Fin n → Set X, (∀ j : Fin n, φ j ∈ α) ∧
        (⋂ j : Fin n, (⇑f)^[(j : ℕ)] ⁻¹' φ j) = W := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  induction m generalizing W with
  | zero =>
    rw [zero_add, Nat.sub_self, iteratedCover_self]
    simp only [mem_pullbackCover_iff, pathComp_zero, PartialHomeomorph.refl_source, univ_inter,
      PartialHomeomorph.refl_apply, preimage_id_eq, id_eq]
    constructor
    · rintro ⟨U, hU, rfl⟩; exact ⟨fun _ ↦ U, fun _ ↦ hU, by ext x; simp⟩
    · rintro ⟨φ, hφ, rfl⟩; exact ⟨φ 0, hφ 0, by ext x; simp⟩
  | succ m ih =>
    have hsucc : m + 1 + 1 - 1 = (m + 1 - 1) + 1 := by omega
    have hm1 : m + 1 - 1 + 1 = m + 1 := by omega
    rw [hsucc, iteratedCover_succ_right (FunctionSystem.singleton f) α (Nat.zero_le _)
      (topSingletonPath f), mem_coverJoin_iff]
    have hsrc_mem : ∀ x : X, x ∈ (pathComp (topSingletonPath f) (m + 1)).source := fun x ↦
      mem_admissibleDomain_iff.mp (admissibleDomain_singleton_eq_univ f ▸ mem_univ x) (m + 1)
    have hcomp_app : ∀ (k : ℕ) (x : X), pathComp (topSingletonPath f) k x = (⇑f)^[k] x := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ihk =>
        intro x
        rw [pathComp_succ_apply, FunctionSystem.mem_singleton_iff.mp ((topSingletonPath f) k).2,
          ihk, Function.iterate_succ_apply']; rfl
    constructor
    · rintro ⟨W₁, hW₁, W₂, hW₂, rfl⟩
      rw [hm1] at hW₂
      obtain ⟨φ₁, hφ₁, rfl⟩ := (ih W₁ (Nat.le_add_right 1 m)).mp hW₁
      obtain ⟨U, hU, rfl⟩ := mem_pullbackCover_iff.mp hW₂
      refine ⟨Fin.snoc φ₁ U, Fin.lastCases (by simpa using hU) (fun i ↦ by simpa using hφ₁ i), ?_⟩
      ext x
      simp only [mem_inter_iff, mem_iInter, mem_preimage, Fin.forall_fin_succ', Fin.snoc_last,
        Fin.val_last, Fin.val_castSucc, Fin.snoc_castSucc, hcomp_app, hsrc_mem, true_and]
    · rintro ⟨φ, hφ, rfl⟩
      refine ⟨⋂ i : Fin (m + 1), (⇑f)^[(i : ℕ)] ⁻¹' φ i.castSucc,
        (ih _ (Nat.le_add_right 1 m)).mpr ⟨fun i ↦ φ i.castSucc, fun i ↦ hφ i.castSucc, rfl⟩,
        (pathComp (topSingletonPath f) (m + 1)).source ∩
          (pathComp (topSingletonPath f) (m + 1)) ⁻¹' φ (Fin.last (m + 1)),
        mem_pullbackCover_iff.mpr ⟨φ (Fin.last (m + 1)), hφ _, rfl⟩, ?_⟩
      ext x
      simp only [mem_inter_iff, mem_iInter, mem_preimage, Fin.forall_fin_succ', Fin.val_last,
        Fin.val_castSucc, hcomp_app, hsrc_mem, true_and]

private lemma pathMeanDim_singleton_eq_meanDim_of_metrizable {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] (f : X ≃ₜ X) :
    pathMeanDim (FunctionSystem.singleton f) (topSingletonPath f) = Dynamics.meanDim ⇑f := by
  rcases isEmpty_or_nonempty X with _ | hne
  · rw [Dynamics.meanDim_of_isEmpty, pathMeanDim_def]
    refine nonpos_iff_eq_zero.mp (iSup₂_le fun α _ ↦ ?_)
    have hemp : admissibleDomain (FunctionSystem.singleton f) (topSingletonPath f) = ∅ :=
      Set.eq_empty_of_isEmpty _
    simp [hemp]
  · obtain ⟨x₀⟩ := hne
    have : Nonempty X := ⟨x₀⟩
    obtain ⟨ρ, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric X
    have hadm := admissibleDomain_singleton_eq_univ f
    refine le_antisymm ?_ ?_
    · rw [pathMeanDim_def]
      refine iSup₂_le fun α hα ↦ ?_
      obtain ⟨ε₀, hε₀, hleb⟩ := by
        let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
        exact lebesgue_number_lemma_of_metric (s := (Set.univ : Set X))
          (c := fun U : ↥α ↦ U.1) isCompact_univ (fun U ↦ hα.1 U.1 U.2)
          (fun x hx ↦ by
            obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.mp (hα.2 hx)
            exact mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩)
      obtain ⟨ε, hε, himp⟩ := by
        let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
        exact (TopologicalSpace.isCompatibleMetric_dist (X := X)).exists_pos_forall_lt_of_compact
          hρ hε₀
      have hleb' : ∀ z : X, ∃ U ∈ α, ∀ y : X, ρ y z < ε → y ∈ U := fun z ↦ by
        let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
        obtain ⟨U, hU⟩ := hleb z (mem_univ z)
        exact ⟨U.1, U.2, fun y hyz ↦ hU (Metric.mem_ball.mpr (himp y z hyz))⟩
      have hlim_le : limsup (fun n : ℕ ↦
          ((coverDeg (iteratedCover (FunctionSystem.singleton f) α 0 (n - 1) (topSingletonPath f))
            (admissibleDomain (FunctionSystem.singleton f) (topSingletonPath f)) : ℝ≥0∞) /
              (n : ℝ≥0∞))) atTop ≤
          limsup (fun n : ℕ ↦
            (Dynamics.widimWith (Dynamics.dynDist (⇑f) ρ n) ε).toENNReal / (n : ℝ≥0∞)) atTop := by
        refine limsup_le_limsup ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        classical
        let d : ℕ := (Dynamics.widimWith (Dynamics.dynDist (⇑f) ρ n) ε).toNat
        have hd_eq : (d : ℕ∞) = Dynamics.widimWith (Dynamics.dynDist (⇑f) ρ n) ε :=
          ENat.natCast_toNat (Dynamics.widimWith_lt_top (hρ.dynDist f.continuous hn) hε).ne
        obtain ⟨r, V, hVo, hVc, hVmult, hVmesh⟩ :=
          (Dynamics.widimWith_le_nat_iff_exists_isOpen_cover (hρ.dynDist f.continuous hn)).mp
            hd_eq.ge
        let 𝒱 : Finset (Set X) := Finset.univ.image V
        have h𝒱c : IsOpenCoverOn Set.univ 𝒱 :=
          ⟨fun _ hW ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW; exact hVo i,
            fun x _ ↦ by
              obtain ⟨i, hxi⟩ := mem_iUnion.mp (hVc ▸ mem_univ x)
              exact mem_iUnion₂.mpr ⟨V i, Finset.mem_image_of_mem V (Finset.mem_univ i), hxi⟩⟩
        have h𝒱r : RefinesOn Set.univ 𝒱
            (iteratedCover (FunctionSystem.singleton f) α 0 (n - 1) (topSingletonPath f)) := by
          intro W hW
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
          rcases (V i).eq_empty_or_nonempty with hVi | ⟨z₀, hz₀⟩
          · obtain ⟨U₀, hU₀, _⟩ := mem_iUnion₂.mp (hα.2 (mem_univ x₀))
            refine ⟨⋂ j : Fin n, (⇑f)^[(j : ℕ)] ⁻¹' U₀,
              (mem_iteratedCover_singleton_iff f α hn _).mpr ⟨fun _ ↦ U₀, fun _ ↦ hU₀, rfl⟩,
              fun x hx ↦ ?_⟩
            rw [hVi] at hx; exact False.elim hx.1
          · choose φ hφU hφb using fun j : Fin n ↦ hleb' ((⇑f)^[(j : ℕ)] z₀)
            refine ⟨⋂ j : Fin n, (⇑f)^[(j : ℕ)] ⁻¹' φ j,
              (mem_iteratedCover_singleton_iff f α hn _).mpr ⟨φ, hφU, rfl⟩,
              fun x hx ↦ ⟨mem_iInter.mpr fun j ↦ ?_, hx.2⟩⟩
            exact hφb j _ ((Dynamics.le_dynDist_of_lt (⇑f) ρ j.2 x z₀).trans_lt
              (hVmesh i x hx.1 z₀ hz₀))
        have h𝒱ord : coverOrd 𝒱 Set.univ ≤ d := by
          refine coverOrd_le_of_forall 𝒱 Set.univ fun x _ ↦ ?_
          have himg : {W : Set X | W ∈ 𝒱 ∧ x ∈ W} ⊆ V '' {i : Fin r | x ∈ V i} :=
            fun W ⟨hW, hxW⟩ ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW; exact ⟨i, hxW, rfl⟩
          exact (Set.ncard_le_ncard himg ((Set.toFinite _).image V)).trans
            ((Set.ncard_image_le (Set.toFinite _)).trans (hVmult x))
        have hdeg_le : coverDeg (iteratedCover (FunctionSystem.singleton f) α 0 (n - 1)
            (topSingletonPath f)) Set.univ ≤ d :=
          (coverDeg_mono_refinement h𝒱c h𝒱r).trans ((coverDeg_le_coverOrd h𝒱c).trans h𝒱ord)
        rw [hadm]
        calc ((coverDeg (iteratedCover (FunctionSystem.singleton f) α 0 (n - 1)
              (topSingletonPath f)) Set.univ : ℝ≥0∞) / (n : ℝ≥0∞))
            ≤ ((d : ℝ≥0∞) / (n : ℝ≥0∞)) := ENNReal.div_le_div_right (Nat.cast_le.mpr hdeg_le) _
          _ = (Dynamics.widimWith (Dynamics.dynDist (⇑f) ρ n) ε).toENNReal / (n : ℝ≥0∞) := by
              rw [← ENat.toENNReal_coe, hd_eq]
      exact hlim_le.trans
        (((Dynamics.tendsto_widimWith_dynDist_div_atTop hρ f.continuous hε).limsup_eq).trans_le
          (Dynamics.le_meanDim_of_isCompatibleMetric hρ hε))
    · rw [Dynamics.meanDim_eq_sSup_meanWidimWith (⇑f) hρ]
      refine sSup_le ?_
      rintro _ ⟨ε, hε, rfl⟩
      rw [mem_Ioi] at hε
      let B : X → Set X := fun c ↦ {y : X | ρ y c < ε / 3}
      have hB_open : ∀ c : X, IsOpen (B c) := fun c ↦
        isOpen_lt (hρ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      have hB_cov : (Set.univ : Set X) ⊆ ⋃ c : X, B c := fun c _ ↦
        mem_iUnion.mpr ⟨c, by simpa [B, hρ.dist_self] using div_pos hε three_pos⟩
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover B hB_open hB_cov
      classical
      let α : Finset (Set X) := s.image B
      have hα : IsOpenCoverOn Set.univ α :=
        ⟨fun _ hU ↦ by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hU; exact hB_open c,
          fun x hx ↦ by
            obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hs hx)
            exact mem_iUnion₂.mpr ⟨B c, Finset.mem_image_of_mem B hc, hxc⟩⟩
      have hα_diam : ∀ U ∈ α, ∀ y ∈ U, ∀ z ∈ U, ρ y z < ε := by
        rintro _ hU y hy z hz
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hU
        dsimp only [B, mem_ofPred_eq] at hy hz
        rw [hρ.dist_comm] at hz
        calc ρ y z ≤ ρ y c + ρ c z := hρ.dist_triangle y c z
          _ < ε / 3 + ε / 3 := add_lt_add hy hz
          _ < ε := by linarith
      refine (le_limsup_of_frequently_le (Eventually.frequently ?_) (by isBoundedDefault)).trans
        (le_iSup₂ (f := fun β (_ : IsOpenCoverOn Set.univ β) ↦ limsup (fun n : ℕ ↦
          ((coverDeg (iteratedCover (FunctionSystem.singleton f) β 0 (n - 1) (topSingletonPath f))
            (admissibleDomain (FunctionSystem.singleton f) (topSingletonPath f)) : ℝ≥0∞) /
              (n : ℝ≥0∞))) atTop) α hα)
      filter_upwards [eventually_gt_atTop 0] with n hn
      let d : ℕ := coverDeg (iteratedCover (FunctionSystem.singleton f) α 0 (n - 1)
        (topSingletonPath f)) Set.univ
      have hcov_it : IsOpenCoverOn Set.univ
          (iteratedCover (FunctionSystem.singleton f) α 0 (n - 1) (topSingletonPath f)) := by
        refine ⟨fun V hV ↦ ?_, ?_⟩
        · obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.mp (isOpen_subspace_mem_iteratedCover
            (FunctionSystem.singleton f) hα.1 0 (n - 1) (topSingletonPath f) hV)
          have heq : V = W := by
            ext x
            have hx : x ∈ admissibleDomain (FunctionSystem.singleton f) (topSingletonPath f) :=
              hadm.symm ▸ mem_univ x
            simpa using (Set.ext_iff.mp hWV ⟨x, hx⟩).symm
          exact heq ▸ hW
        · rw [← hadm]
          exact admissibleDomain_subset_iUnion_iteratedCover
            (FunctionSystem.singleton f) hα.2 0 (n - 1) (topSingletonPath f)
      obtain ⟨𝒱, h𝒱c, h𝒱r, h𝒱o⟩ := (coverDeg_le_iff ⟨_, hcov_it, RefinesOn.refl _ _⟩).mp le_rfl
      let eqv := 𝒱.equivFin
      let V : Fin 𝒱.card → Set X := fun i ↦ (eqv.symm i).1
      have hwidim_le : Dynamics.widimWith (Dynamics.dynDist (⇑f) ρ n) ε ≤ (d : ℕ∞) := by
        refine (Dynamics.widimWith_le_nat_iff_exists_isOpen_cover (hρ.dynDist f.continuous hn)).mpr
          ⟨𝒱.card, V, fun i ↦ h𝒱c.1 _ (eqv.symm i).2, Set.eq_univ_of_forall fun x ↦ ?_,
            fun x ↦ ?_, fun i x hx y hy ↦ ?_⟩
        · obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp (h𝒱c.2 (mem_univ x))
          exact mem_iUnion.mpr ⟨eqv ⟨W, hW⟩, by simpa [V] using hxW⟩
        · have heq_set : {i : Fin 𝒱.card | x ∈ V i}.ncard =
              {W : Set X | W ∈ 𝒱 ∧ x ∈ W}.ncard := by
            rw [← Set.ncard_image_of_injective _
              fun i j hij ↦ eqv.symm.injective (Subtype.ext hij)]
            congr 1; ext W; simp only [Set.mem_image, Set.mem_ofPred_eq, V]
            exact ⟨fun ⟨i, hxi, hiW⟩ ↦ ⟨hiW ▸ (eqv.symm i).2, hiW ▸ hxi⟩,
              fun ⟨hW, hxW⟩ ↦ ⟨eqv ⟨W, hW⟩, by simpa using hxW, by simp⟩⟩
          exact heq_set ▸ coverOrd_le_iff.mp h𝒱o x (mem_univ x)
        · obtain ⟨Z, hZ, hVZ⟩ := h𝒱r (V i) (eqv.symm i).2
          obtain ⟨φ, hφ, rfl⟩ := (mem_iteratedCover_singleton_iff f α hn Z).mp hZ
          refine (Dynamics.dynDist_lt_iff hn).mpr fun j hj ↦ ?_
          have hxZ := mem_iInter.mp (hVZ ⟨hx, mem_univ x⟩).1 ⟨j, hj⟩
          have hyZ := mem_iInter.mp (hVZ ⟨hy, mem_univ y⟩).1 ⟨j, hj⟩
          exact hα_diam (φ ⟨j, hj⟩) (hφ ⟨j, hj⟩) _ hxZ _ hyZ
      rw [hadm]
      calc Dynamics.meanWidimWith (⇑f) ρ ε
          ≤ (Dynamics.widimWith (Dynamics.dynDist (⇑f) ρ n) ε).toENNReal / (n : ℝ≥0∞) :=
            Dynamics.meanWidimWith_le_div (⇑f) ρ ε hn
        _ ≤ (d : ℝ≥0∞) / (n : ℝ≥0∞) :=
            ENNReal.div_le_div_right (by simpa using ENat.toENNReal_mono hwidim_le) _

/-- **Bridge to `Dynamics.meanDim`**: on a compact metric space `X`, for any homeomorphism
`f : X ≃ₜ X`, `pathMeanDim (FunctionSystem.singleton f) (singletonPath f) = Dynamics.meanDim ⇑f`.
-/
theorem pathMeanDim_singleton_eq_meanDim {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X ≃ₜ X) :
    pathMeanDim (FunctionSystem.singleton f) (singletonPath f) = Dynamics.meanDim ⇑f :=
  pathMeanDim_singleton_eq_meanDim_of_metrizable f

private lemma partialHomeomorphIter_toPartialHomeomorph {X : Type*} [TopologicalSpace X]
    (f : X ≃ₜ X) (n : ℕ) :
    partialHomeomorphIter f.toPartialHomeomorph n = (f ^ n).toPartialHomeomorph := by
  induction n with
  | zero =>
    exact PartialHomeomorph.toPartialEquiv_injective
      (PartialEquiv.ext (fun _ ↦ rfl) (fun _ ↦ rfl) rfl)
  | succ n ih =>
    rw [partialHomeomorphIter_succ, ih, pow_succ']
    exact PartialHomeomorph.toPartialEquiv_injective
      (PartialEquiv.ext (fun _ ↦ rfl) (fun _ ↦ rfl)
        (by ext x; simp [Homeomorph.toPartialHomeomorph_source]))

private lemma pathComp_topSingletonPath {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) :
    pathComp (topSingletonPath f) n = partialHomeomorphIter f.toPartialHomeomorph n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pathComp_succ, partialHomeomorphIter_succ, ih,
      FunctionSystem.mem_singleton_iff.mp ((topSingletonPath f) n).2]

private lemma pathMeanDim_constPath_homeomorph_eq {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) (f : X ≃ₜ X) (hv : f.toPartialHomeomorph ∈ 𝔙) :
    pathMeanDim 𝔙 (constPath hv) =
      pathMeanDim (FunctionSystem.singleton f) (topSingletonPath f) := by
  rw [pathMeanDim_def, pathMeanDim_def]
  refine iSup_congr fun α ↦ iSup_congr fun _ ↦ ?_
  congr 1; ext n
  have hadm1 : admissibleDomain 𝔙 (constPath hv) = Set.univ := by
    ext x; simp only [mem_admissibleDomain_iff, pathComp_constPath, mem_univ, iff_true]
    intro k; induction k with
    | zero => trivial
    | succ k ih =>
      rw [partialHomeomorphIter_succ, partialHomeomorphTrans_source]; exact ⟨ih, mem_univ _⟩
  have hadm2 := admissibleDomain_singleton_eq_univ f
  have hcov_eq : iteratedCover 𝔙 α 0 (n - 1) (constPath hv) =
      iteratedCover (FunctionSystem.singleton f) α 0 (n - 1) (topSingletonPath f) := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hn0)
      clear hn0
      rw [Nat.add_comm]
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : m + 1 + 1 - 1 = (m + 1 - 1) + 1 := by omega
        rw [h1, iteratedCover_succ_right 𝔙 α (Nat.zero_le _),
          iteratedCover_succ_right (FunctionSystem.singleton f) α (Nat.zero_le _), ih]
        congr 2
        rw [pathComp_constPath, pathComp_topSingletonPath]
  rw [hadm1, hadm2, hcov_eq]

/-- **Example 2.8(1)**: for `d ≥ 1`, on `X = (([0, 1]^d)^ℤ)` with the two-sided shift `s`, the
function system `𝔙 = {s ^ n | n ≥ 1}` has infinite mean dimension `meanDim 𝔙 = ⊤`. -/
theorem meanDim_shiftPowers_eq_top {d : ℕ} (hd : 1 ≤ d) :
    let X := ℤ → (Fin d → unitInterval)
    let s : X ≃ₜ X := Dynamics.twoSidedShift (Fin d → unitInterval)
    let 𝔙 : FunctionSystem X :=
      FunctionSystem.ofHomeomorphs {f : X ≃ₜ X | ∃ n ≥ 1, s ^ n = f}
    meanDim 𝔙 = ⊤ := by
  dsimp only
  let s : (ℤ → (Fin d → unitInterval)) ≃ₜ (ℤ → (Fin d → unitInterval)) :=
    Dynamics.twoSidedShift (Fin d → unitInterval)
  let 𝔙 : FunctionSystem (ℤ → (Fin d → unitInterval)) :=
    FunctionSystem.ofHomeomorphs {f | ∃ n ≥ 1, s ^ n = f}
  let v := s.toPartialHomeomorph
  have hv : v ∈ 𝔙 := FunctionSystem.mem_ofHomeomorphs_iff.mpr ⟨s, ⟨1, le_rfl, pow_one s⟩, rfl⟩
  have hiter : ∀ n ≥ 1, partialHomeomorphIter v n ∈ 𝔙 := fun n hn ↦ by
    rw [partialHomeomorphIter_toPartialHomeomorph]
    exact FunctionSystem.mem_ofHomeomorphs_iff.mpr ⟨s ^ n, ⟨n, hn, rfl⟩, rfl⟩
  have hpos : 0 < pathMeanDim 𝔙 (constPath hv) := by
    rw [pathMeanDim_constPath_homeomorph_eq 𝔙 s hv,
      pathMeanDim_singleton_eq_meanDim_of_metrizable s,
      Dynamics.meanDim_twoSidedShift_pi_unitInterval d]
    exact Nat.cast_pos.mpr hd
  let _ : MetricSpace (ℤ → (Fin d → unitInterval)) :=
    TopologicalSpace.metrizableSpaceMetric (ℤ → (Fin d → unitInterval))
  exact meanDim_eq_top_of_iter_mem 𝔙 hv hiter hpos

private lemma hasCoveringDimLE_unitAddCircle_prod :
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    HasCoveringDimLE (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) 2 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let I : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Icc (0 : ℝ) (1 / 2) else Icc (1 / 2 : ℝ) 1
  let B : Fin 2 × Fin 2 → Set (ℝ × ℝ) := fun p ↦ I p.1 ×ˢ I p.2
  let ψ : ℝ × ℝ → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    fun q ↦ ((q.1 : AddCircle (1 : ℝ)), (q.2 : AddCircle (1 : ℝ)))
  let F : Fin 2 × Fin 2 → Set (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) := fun p ↦ ψ '' B p
  have hI_closed : ∀ i : Fin 2, IsClosed (I i) := fun i ↦ by
    dsimp only [I]; split_ifs <;> exact isClosed_Icc
  have hI_comp : ∀ i : Fin 2, IsCompact (I i) := fun i ↦ by
    dsimp only [I]; split_ifs <;> exact isCompact_Icc
  have hI_inj : ∀ i : Fin 2, Set.InjOn (fun t : ℝ ↦ (t : AddCircle (1 : ℝ))) (I i) :=
    fun i x hx y hy hxy ↦ by
      fin_cases i <;> exact (AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hx.1, by linarith [hx.2]⟩
        ⟨hy.1, by linarith [hy.2]⟩).mp hxy
  have hψ_cont : Continuous ψ :=
    (AddCircle.continuous_mk' (1 : ℝ)).prodMap (AddCircle.continuous_mk' (1 : ℝ))
  have hB_emb : ∀ p : Fin 2 × Fin 2,
      Topology.IsClosedEmbedding (fun q : B p ↦ ψ q.1) := fun p ↦ by
    have : CompactSpace (B p) := isCompact_iff_compactSpace.mp ((hI_comp p.1).prod (hI_comp p.2))
    refine (hψ_cont.comp continuous_subtype_val).isClosedEmbedding fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hqeq ↦
      Subtype.ext (Prod.ext (hI_inj p.1 hq₁.1 hq₂.1 (Prod.mk.inj hqeq).1)
        (hI_inj p.2 hq₁.2 hq₂.2 (Prod.mk.inj hqeq).2))
  have hB_dim : ∀ p : Fin 2 × Fin 2, HasCoveringDimLE (B p) 2 := fun p ↦ by
    let e2 : (ℝ × ℝ) ≃ₜ (Fin 2 → ℝ) := (Homeomorph.piFinTwo fun _ ↦ ℝ).symm
    have hB_closed : IsClosed (B p) := (hI_closed p.1).prod (hI_closed p.2)
    exact (e2.isClosedEmbedding.comp hB_closed.isClosedEmbedding_subtypeVal).hasCoveringDimLE
      (hasCoveringDimLE_pi_real 2)
  refine hasCoveringDimLE_of_finite_closed_cover (F := F)
    (fun p ↦ by
      have hr : Set.range (fun q : B p ↦ ψ q.1) = F p := by ext z; simp [F]
      rw [← hr]; exact (hB_emb p).isClosed_range) ?_
    (fun p ↦ by
      have hr : Set.range (fun q : B p ↦ ψ q.1) = F p := by ext z; simp [F]
      rw [← hr]; exact ((hB_emb p).isEmbedding.toHomeomorph.hasCoveringDimLE 2).mp (hB_dim p))
  ext ⟨x, y⟩
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨t₁, ht₁, rfl⟩ :=
    (AddCircle.coe_image_Icc_eq (1 : ℝ) 0 ▸ mem_univ x : x ∈ _ '' Icc (0 : ℝ) (0 + 1))
  obtain ⟨t₂, ht₂, rfl⟩ :=
    (AddCircle.coe_image_Icc_eq (1 : ℝ) 0 ▸ mem_univ y : y ∈ _ '' Icc (0 : ℝ) (0 + 1))
  refine ⟨(if t₁ ≤ 1 / 2 then 0 else 1, if t₂ ≤ 1 / 2 then 0 else 1), (t₁, t₂), ⟨?_, ?_⟩, rfl⟩
  · by_cases ht : t₁ ≤ 1 / 2
    · simp only [ht, ↓reduceIte, I]; exact ⟨ht₁.1, ht⟩
    · simp only [ht, ↓reduceIte, I, one_ne_zero]; exact ⟨by linarith, by linarith [ht₁.2]⟩
  · by_cases ht : t₂ ≤ 1 / 2
    · simp only [ht, ↓reduceIte, I]; exact ⟨ht₂.1, ht⟩
    · simp only [ht, ↓reduceIte, I, one_ne_zero]; exact ⟨by linarith, by linarith [ht₂.2]⟩

private lemma homeomorph_sumCongr_zpow {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (A : Y ≃ₜ Y) (B : Z ≃ₜ Z) (k : ℤ) :
    (A.sumCongr B) ^ k = (A ^ k).sumCongr (B ^ k) := by
  induction k using Int.induction_on with
  | zero => ext (y | z) <;> rfl
  | succ i ih => rw [zpow_add_one, ih, zpow_add_one, zpow_add_one]; ext (y | z) <;> rfl
  | pred i ih => rw [zpow_sub_one, ih, zpow_sub_one, zpow_sub_one]; ext (y | z) <;> rfl

private lemma meanDim_sumCongr_eq_right {Y Z : Type*} [MetricSpace Y] [CompactSpace Y]
    [MetricSpace Z] [CompactSpace Z] {dY : ℕ} (hdimY : HasCoveringDimLE Y dY)
    (A : Y ≃ₜ Y) (B : Z ≃ₜ Z) :
    Dynamics.meanDim ⇑(A.sumCongr B) = Dynamics.meanDim ⇑B := by
  refine le_antisymm ?_ ?_
  · by_cases htop : Dynamics.meanDim ⇑B = ⊤
    · rw [htop]; exact le_top
    rw [Dynamics.meanDim_homeomorph_eq_mulAction_meanDim (A.sumCongr B),
      Dynamics.meanDim_homeomorph_eq_mulAction_meanDim B]
    let _ : MulAction (Multiplicative ℤ) Y := Homeomorph.mulActionMultiplicativeInt A
    let _ : MulAction (Multiplicative ℤ) Z := Homeomorph.mulActionMultiplicativeInt B
    let _ : MulAction (Multiplicative ℤ) (Y ⊕ Z) :=
      Homeomorph.mulActionMultiplicativeInt (A.sumCongr B)
    have _ : ContinuousConstSMul (Multiplicative ℤ) Y :=
      A.continuousConstSMul_mulActionMultiplicativeInt
    have _ : ContinuousConstSMul (Multiplicative ℤ) Z :=
      B.continuousConstSMul_mulActionMultiplicativeInt
    refine ENNReal.le_of_forall_pos_le_add fun η_nn hη_nn _ ↦ ?_
    let η : ℝ := η_nn
    have hη : 0 < η := NNReal.coe_pos.mpr hη_nn
    have hB_fin : @MulAction.meanDim (Multiplicative ℤ) Z _ _
        (Homeomorph.mulActionMultiplicativeInt B) ≠ ⊤ := by
      simpa [Dynamics.meanDim_homeomorph_eq_mulAction_meanDim B] using htop
    let M : ℝ := (@MulAction.meanDim (Multiplicative ℤ) Z _ _
      (Homeomorph.mulActionMultiplicativeInt B)).toReal + η
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hη
    have hB_lt : @MulAction.meanDim (Multiplicative ℤ) Z _ _
        (Homeomorph.mulActionMultiplicativeInt B) < ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal hB_fin]
      exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (lt_add_of_pos_right _ hη)
    have hY_lt : @MulAction.meanDim (Multiplicative ℤ) Y _ _
        (Homeomorph.mulActionMultiplicativeInt A) < ENNReal.ofReal M := by
      rw [MulAction.meanDim_eq_zero_of_hasCoveringDimLE (Multiplicative ℤ) Y hdimY]
      exact ENNReal.ofReal_pos.mpr hM_pos
    obtain ⟨_, γ₁, hγ₁, hspecY⟩ := (MulAction.meanDim_lt_ofReal_iff_of_pos hM_pos).mp hY_lt
    obtain ⟨_, γ₂, hγ₂, hspecZ⟩ := (MulAction.meanDim_lt_ofReal_iff_of_pos hM_pos).mp hB_lt
    rw [show (@MulAction.meanDim (Multiplicative ℤ) Z _ _
        (Homeomorph.mulActionMultiplicativeInt B)) + (η_nn : ℝ≥0∞) = ENNReal.ofReal M by
      rw [← ENNReal.ofReal_toReal hB_fin, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg hη.le]]
    refine ((MulAction.meanDim_lt_ofReal_iff_of_pos hM_pos).mpr ?_).le
    classical
    refine ⟨hM_pos.le, min γ₁ γ₂, lt_min hγ₁ hγ₂, fun 𝒰 h𝒰o h𝒰c ↦ ?_⟩
    let 𝒰Y : Finset (Set Y) := 𝒰.image (Sum.inl ⁻¹' ·)
    let 𝒰Z : Finset (Set Z) := 𝒰.image (Sum.inr ⁻¹' ·)
    have h𝒰Yo : ∀ V ∈ 𝒰Y, IsOpen V := fun V hV ↦ by
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hV; exact (h𝒰o U hU).preimage continuous_inl
    have h𝒰Yc : (⋃ V ∈ 𝒰Y, V) = Set.univ := Set.eq_univ_of_forall fun y ↦ by
      obtain ⟨U, hU, hyU⟩ := mem_iUnion₂.mp (h𝒰c ▸ mem_univ (Sum.inl y))
      exact mem_iUnion₂.mpr ⟨Sum.inl ⁻¹' U, Finset.mem_image_of_mem _ hU, hyU⟩
    have h𝒰Zo : ∀ V ∈ 𝒰Z, IsOpen V := fun V hV ↦ by
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hV; exact (h𝒰o U hU).preimage continuous_inr
    have h𝒰Zc : (⋃ V ∈ 𝒰Z, V) = Set.univ := Set.eq_univ_of_forall fun z ↦ by
      obtain ⟨U, hU, hzU⟩ := mem_iUnion₂.mp (h𝒰c ▸ mem_univ (Sum.inr z))
      exact mem_iUnion₂.mpr ⟨Sum.inr ⁻¹' U, Finset.mem_image_of_mem _ hU, hzU⟩
    obtain ⟨F₁, ε₁, hε₁, hFY⟩ := hspecY 𝒰Y h𝒰Yo h𝒰Yc
    obtain ⟨F₂, ε₂, hε₂, hFZ⟩ := hspecZ 𝒰Z h𝒰Zo h𝒰Zc
    refine ⟨F₁ ∪ F₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun S hS hinv ↦ ?_⟩
    have hinv_sub : ∀ {F' : Finset (Multiplicative ℤ)} {ε' : ℝ},
        F' ⊆ F₁ ∪ F₂ → min ε₁ ε₂ ≤ ε' → F'.Nonempty →
          (1 - ε') * (S.card : ℝ) <
            (((⋂ g ∈ F', g • (S : Set (Multiplicative ℤ))).ncard : ℕ) : ℝ) :=
      fun {F' ε'} hF' hε' hF'ne ↦ by
        have h1 : (1 - ε') * (S.card : ℝ) ≤ (1 - min ε₁ ε₂) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        have hfin : (⋂ g ∈ F', g • (S : Set (Multiplicative ℤ))).Finite := by
          obtain ⟨g₀, hg₀⟩ := hF'ne
          exact (g₀ • S).finite_toSet.subset fun x hx ↦ by
            simpa [Finset.coe_smul_finset] using mem_iInter₂.mp hx g₀ hg₀
        have h3 : (((⋂ g ∈ F₁ ∪ F₂, g • (S : Set (Multiplicative ℤ))).ncard : ℕ) : ℝ) ≤
            (((⋂ g ∈ F', g • (S : Set (Multiplicative ℤ))).ncard : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Set.ncard_le_ncard (biInter_subset_biInter_left hF') hfin)
        linarith [hinv (hF'ne.mono hF')]
    have hdY := hFY S hS fun hF₁ ↦ hinv_sub Finset.subset_union_left (min_le_left _ _) hF₁
    have hdZ := hFZ S hS fun hF₂ ↦ hinv_sub Finset.subset_union_right (min_le_right _ _) hF₂
    obtain ⟨𝒱Y, h𝒱Yo, h𝒱Yc, h𝒱Yr, h𝒱Yord⟩ := Dynamics.exists_refinement_coverOrder_eq_coverDim
      (fun _ hW ↦ Dynamics.isOpen_mem_finsetCoverJoin (G := Multiplicative ℤ) h𝒰Yo hW)
      (Dynamics.iUnion_finsetCoverJoin_eq_univ (G := Multiplicative ℤ) (S := S) h𝒰Yc)
    obtain ⟨𝒱Z, h𝒱Zo, h𝒱Zc, h𝒱Zr, h𝒱Zord⟩ := Dynamics.exists_refinement_coverOrder_eq_coverDim
      (fun _ hW ↦ Dynamics.isOpen_mem_finsetCoverJoin (G := Multiplicative ℤ) h𝒰Zo hW)
      (Dynamics.iUnion_finsetCoverJoin_eq_univ (G := Multiplicative ℤ) (S := S) h𝒰Zc)
    let 𝒱 := 𝒱Y.image (Sum.inl '' ·) ∪ 𝒱Z.image (Sum.inr '' ·)
    have hdim_le : Dynamics.coverDim (Dynamics.finsetCoverJoin (Multiplicative ℤ) S 𝒰) ≤
        max (Dynamics.coverOrder 𝒱Y) (Dynamics.coverOrder 𝒱Z) := by
      refine Nat.sInf_le ⟨𝒱, fun W hW ↦ ?_, Set.eq_univ_of_forall fun x ↦ ?_, fun W hW ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp hW with hW | hW
        · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW; exact isOpenMap_inl _ (h𝒱Yo V hV)
        · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW; exact isOpenMap_inr _ (h𝒱Zo V hV)
      · cases x with
        | inl y =>
          obtain ⟨V, hV, hyV⟩ := mem_iUnion₂.mp (h𝒱Yc ▸ mem_univ y)
          exact mem_iUnion₂.mpr
            ⟨Sum.inl '' V, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hV), ⟨y, hyV, rfl⟩⟩
        | inr z =>
          obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.mp (h𝒱Zc ▸ mem_univ z)
          exact mem_iUnion₂.mpr
            ⟨Sum.inr '' V, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hV), ⟨z, hzV, rfl⟩⟩
      · rcases Finset.mem_union.mp hW with hW | hW
        · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
          obtain ⟨W₀, hW₀, hVW₀⟩ := h𝒱Yr V hV
          obtain ⟨φ, hφ, rfl⟩ := Dynamics.mem_finsetCoverJoin_iff.mp hW₀
          choose ψ hψU hψeq using fun g : S ↦ Finset.mem_image.mp (hφ g)
          refine ⟨⋂ g : S, g.1⁻¹ • ψ g, Dynamics.mem_finsetCoverJoin_iff.mpr ⟨ψ, hψU, rfl⟩, ?_⟩
          rintro _ ⟨y, hyV, rfl⟩
          refine mem_iInter.mpr fun g ↦ ?_
          have hmem := mem_iInter.mp (hVW₀ hyV) g
          rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, ← hψeq g] at hmem
          rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
          have hsmul_inl : (g.1 : Multiplicative ℤ) • (Sum.inl y : Y ⊕ Z) = Sum.inl (g.1 • y) := by
            change ((A.sumCongr B) ^ Multiplicative.toAdd g.1) (Sum.inl y) =
              Sum.inl ((A ^ Multiplicative.toAdd g.1) y)
            rw [homeomorph_sumCongr_zpow]; rfl
          simpa [hsmul_inl] using hmem
        · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
          obtain ⟨W₀, hW₀, hVW₀⟩ := h𝒱Zr V hV
          obtain ⟨φ, hφ, rfl⟩ := Dynamics.mem_finsetCoverJoin_iff.mp hW₀
          choose ψ hψU hψeq using fun g : S ↦ Finset.mem_image.mp (hφ g)
          refine ⟨⋂ g : S, g.1⁻¹ • ψ g, Dynamics.mem_finsetCoverJoin_iff.mpr ⟨ψ, hψU, rfl⟩, ?_⟩
          rintro _ ⟨z, hzV, rfl⟩
          refine mem_iInter.mpr fun g ↦ ?_
          have hmem := mem_iInter.mp (hVW₀ hzV) g
          rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, ← hψeq g] at hmem
          rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
          have hsmul_inr : (g.1 : Multiplicative ℤ) • (Sum.inr z : Y ⊕ Z) = Sum.inr (g.1 • z) := by
            change ((A.sumCongr B) ^ Multiplicative.toAdd g.1) (Sum.inr z) =
              Sum.inr ((B ^ Multiplicative.toAdd g.1) z)
            rw [homeomorph_sumCongr_zpow]; rfl
          simpa [hsmul_inr] using hmem
      · refine Dynamics.coverOrder_le_of_forall 𝒱 fun x ↦ ?_
        cases x with
        | inl y =>
          have himg : {W : Set (Y ⊕ Z) | W ∈ 𝒱 ∧ Sum.inl y ∈ W} ⊆
              (fun V ↦ Sum.inl '' V) '' {V : Set Y | V ∈ 𝒱Y ∧ y ∈ V} := by
            rintro W ⟨hW, hyW⟩
            rcases Finset.mem_union.mp hW with hW | hW
            · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
              obtain ⟨y', hy'V, hy'eq⟩ := hyW; exact ⟨V, ⟨hV, Sum.inl.inj hy'eq ▸ hy'V⟩, rfl⟩
            · obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hW
              rcases hyW with ⟨_, _, hne⟩; exact absurd hne Sum.inr_ne_inl
          have hfin : {V : Set Y | V ∈ 𝒱Y ∧ y ∈ V}.Finite := 𝒱Y.finite_toSet.subset fun _ h ↦ h.1
          exact (Set.ncard_le_ncard himg (hfin.image _)).trans <|
            (Set.ncard_image_le hfin).trans <|
              ((Dynamics.coverOrder_le_iff (𝒰 := 𝒱Y)
                (n := Dynamics.coverOrder 𝒱Y)).mp le_rfl y).trans (le_max_left _ _)
        | inr z =>
          have himg : {W : Set (Y ⊕ Z) | W ∈ 𝒱 ∧ Sum.inr z ∈ W} ⊆
              (fun V ↦ Sum.inr '' V) '' {V : Set Z | V ∈ 𝒱Z ∧ z ∈ V} := by
            rintro W ⟨hW, hzW⟩
            rcases Finset.mem_union.mp hW with hW | hW
            · obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hW
              rcases hzW with ⟨_, _, hne⟩; exact absurd hne Sum.inl_ne_inr
            · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
              obtain ⟨z', hz'V, hz'eq⟩ := hzW; exact ⟨V, ⟨hV, Sum.inr.inj hz'eq ▸ hz'V⟩, rfl⟩
          have hfin : {V : Set Z | V ∈ 𝒱Z ∧ z ∈ V}.Finite := 𝒱Z.finite_toSet.subset fun _ h ↦ h.1
          exact (Set.ncard_le_ncard himg (hfin.image _)).trans <|
            (Set.ncard_image_le hfin).trans <|
              ((Dynamics.coverOrder_le_iff (𝒰 := 𝒱Z)
                (n := Dynamics.coverOrder 𝒱Z)).mp le_rfl z).trans (le_max_right _ _)
    have hdim_real : (Dynamics.coverDim (Dynamics.finsetCoverJoin (Multiplicative ℤ) S 𝒰) : ℝ) ≤
        max (Dynamics.coverOrder 𝒱Y : ℝ) (Dynamics.coverOrder 𝒱Z : ℝ) := by
      simpa [Nat.cast_max] using (Nat.cast_le.mpr hdim_le :
        (Dynamics.coverDim (Dynamics.finsetCoverJoin (Multiplicative ℤ) S 𝒰) : ℝ) ≤
          ((max (Dynamics.coverOrder 𝒱Y) (Dynamics.coverOrder 𝒱Z) : ℕ) : ℝ))
    change ↑(Dynamics.coverDim (Dynamics.finsetCoverJoin (Multiplicative ℤ) S
      (Finset.image (preimage Sum.inl) 𝒰))) < (M - γ₁) * ↑S.card at hdY
    change ↑(Dynamics.coverDim (Dynamics.finsetCoverJoin (Multiplicative ℤ) S
      (Finset.image (preimage Sum.inr) 𝒰))) < (M - γ₂) * ↑S.card at hdZ
    rw [← h𝒱Yord] at hdY; rw [← h𝒱Zord] at hdZ
    have hmin1 : (M - γ₁) * (S.card : ℝ) ≤ (M - min γ₁ γ₂) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) M) (Nat.cast_nonneg _)
    have hmin2 : (M - γ₂) * (S.card : ℝ) ≤ (M - min γ₁ γ₂) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_right _ _) M) (Nat.cast_nonneg _)
    exact hdim_real.trans_lt (max_lt (hdY.trans_le hmin1) (hdZ.trans_le hmin2))
  · exact Dynamics.meanDim_le_of_semiconj_injective continuous_inr Sum.inr_injective fun _ ↦ rfl

/-- **Example 2.8(2)**: on `X = 𝕋² ⊕ ([0, 1]^d)^ℤ` (`d ≥ 1`), with `v` acting as a homeomorphism
`A` on `𝕋²` and the two-sided shift `s` on `([0, 1]^d)^ℤ`, and `w` equal to the identity on
`𝕋²` (`Set.range Sum.inl`) and undefined on `([0, 1]^d)^ℤ`, for `𝔙 = {v, w}` and
`σ = (w, v, v, v, ...)`, one has $\mathrm{mdim}(X, \mathfrak{V}, \sigma_v) = d$ and
$\mathrm{mdim}(X, \mathfrak{V}, \sigma) = 0$. -/
theorem pathMeanDim_torusUnionShift_examples {d : ℕ} (_hd : 1 ≤ d)
    (A : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₜ (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) :
    let s : (ℤ → (Fin d → unitInterval)) ≃ₜ (ℤ → (Fin d → unitInterval)) :=
      Dynamics.twoSidedShift (Fin d → unitInterval)
    let v : PartialHomeomorph
        ((AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ⊕ (ℤ → (Fin d → unitInterval)))
        ((AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ⊕ (ℤ → (Fin d → unitInterval))) :=
      (A.sumCongr s).toPartialHomeomorph
    let w : PartialHomeomorph
        ((AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ⊕ (ℤ → (Fin d → unitInterval)))
        ((AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ⊕ (ℤ → (Fin d → unitInterval))) :=
      { toFun := id, invFun := id, source := Set.range Sum.inl, target := Set.range Sum.inl,
        map_source' := fun _ hx ↦ hx, map_target' := fun _ hx ↦ hx,
        left_inv' := fun _ _ ↦ rfl, right_inv' := fun _ _ ↦ rfl,
        continuousOn_toFun := continuousOn_id, continuousOn_invFun := continuousOn_id }
    have hclosed : ∀ u ∈ ({v, w} : Set (PartialHomeomorph
        ((AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ⊕ (ℤ → (Fin d → unitInterval)))
        ((AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ⊕ (ℤ → (Fin d → unitInterval))))),
        IsClosed u.source := by
      rintro u (rfl | rfl); exacts [isClosed_univ, isClosed_range_inl]
    let 𝔙 : FunctionSystem
        ((AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ⊕ (ℤ → (Fin d → unitInterval))) :=
      ⟨{v, w}, hclosed⟩
    have hv : v ∈ 𝔙 := by simp [𝔙]
    have hw : w ∈ 𝔙 := by simp [𝔙]
    let σ : IFSPath 𝔙 := fun n ↦ if n = 0 then ⟨w, hw⟩ else ⟨v, hv⟩
    pathMeanDim 𝔙 (constPath hv) = (d : ℝ≥0∞) ∧ pathMeanDim 𝔙 σ = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro s v w hclosed 𝔙 hv hw σ
  have hdimT2 : HasCoveringDimLE (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) 2 :=
    hasCoveringDimLE_unitAddCircle_prod
  refine ⟨?_, ?_⟩
  · have hsum : Dynamics.meanDim ⇑(A.sumCongr s) = Dynamics.meanDim ⇑s := by
      let _ : MetricSpace (ℤ → (Fin d → unitInterval)) :=
        TopologicalSpace.metrizableSpaceMetric (ℤ → (Fin d → unitInterval))
      exact meanDim_sumCongr_eq_right hdimT2 A s
    rw [pathMeanDim_constPath_homeomorph_eq 𝔙 (A.sumCongr s) hv,
      pathMeanDim_singleton_eq_meanDim_of_metrizable (A.sumCongr s), hsum,
      Dynamics.meanDim_twoSidedShift_pi_unitInterval d]
  · have hadm_sub : admissibleDomain 𝔙 σ ⊆
        Set.range (Sum.inl : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) →
          (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ⊕ (ℤ → (Fin d → unitInterval))) := fun x hx ↦ by
      have hx1 := mem_admissibleDomain_iff.mp hx 1; rw [pathComp_one] at hx1; simpa [σ, w] using hx1
    have hrange_dim : HasCoveringDimLE
        (Set.range (Sum.inl : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) →
          (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ⊕ (ℤ → (Fin d → unitInterval)))) 2 :=
      ((Topology.IsOpenEmbedding.inl (X := AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
        (Y := ℤ → (Fin d → unitInterval))).isEmbedding.toHomeomorph.hasCoveringDimLE 2).mp hdimT2
    exact pathMeanDim_eq_zero_of_hasCoveringDimLE_admissibleDomain 𝔙 σ
      ((isClosed_admissibleDomain 𝔙 σ).hasCoveringDimLE_of_subset hadm_sub hrange_dim)

end SingletonBridgeAndExamples

end Papers.arxiv_2604_11980
