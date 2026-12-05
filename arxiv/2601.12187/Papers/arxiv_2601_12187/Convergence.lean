module

/- Source paper attribution (adapted work):
   Adapted from: Rafał Filipów, Adam Kwela, and Paolo Leonetti,
   "Sets of Ramsey-limit points and IP-limit points", arXiv:2601.12187 (v1),
   https://arxiv.org/abs/2601.12187 (DOI: https://doi.org/10.1090/proc/17799).
   Copyright (c) 2026 Rafał Filipów, Adam Kwela, and Paolo Leonetti. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2601_12187.Defs

/-!
# Cluster Points, Limit Points, Inclusion Chain, and `P`-Like Properties

This module develops convergence and `P`-like notions for partition regular functions and set
ideals under standard Lean axioms:

1. **Cluster and limit points** (`PartitionRegularFun.clusterPoints`,
   `PartitionRegularFun.TendstoSubseq`, `PartitionRegularFun.limitPoints`): `ρ`-cluster points
   `Γ_x(ρ)`, `ρ`-subsequence convergence, `ρ`-limit points `Λ_x(ρ)`, and the attainable families
   `PartitionRegularFun.clusterPointsFamily` (`𝒞_X(ρ)`) and
   `PartitionRegularFun.limitPointsFamily` (`ℒ_X(ρ)`).
2. **Ideal specializations and inclusion chain**: `SetIdeal.clusterPoints`, `SetIdeal.limitPoints`,
   `SetIdeal.limitPointsFamily`, and the inclusion chain `Λ_x(ℐ_ρ) ⊆ Λ_x(ρ) ⊆ Γ_x(ρ)`.
3. **`P`-like properties**: the `⊆^ρ` relation `PartitionRegularFun.SubsetsMod` and the properties
   `PartitionRegularFun.IsPPlus` (`P⁺`), `PartitionRegularFun.IsPMinus` (`P⁻`), and
   `PartitionRegularFun.IsPBar` (`P^|`).
-/

public section

namespace Papers.arxiv_2601_12187

open Topology

namespace PartitionRegularFun

section Convergence

variable {Ω Ψ X : Type*} [TopologicalSpace X]

/-- Set `Γ_x(ρ)` of `ρ`-cluster points of a `Ψ`-indexed family `x : Ψ → X`: points `η : X` every
neighborhood `U` of which satisfies `ρ(F) ⊆ {s | x s ∈ U}` for some `F ∈ ℱ`. -/
def clusterPoints (ρ : PartitionRegularFun Ω Ψ) (x : Ψ → X) : Set X :=
  {η : X | ∀ U ∈ 𝓝 η, ∃ F : ρ.domain, (ρ.toFun F : Set Ψ) ⊆ {s : Ψ | x s ∈ U}}

lemma clusterPoints_def (ρ : PartitionRegularFun Ω Ψ) (x : Ψ → X) :
    ρ.clusterPoints x =
      {η : X | ∀ U ∈ 𝓝 η, ∃ F : ρ.domain, (ρ.toFun F : Set Ψ) ⊆ {s : Ψ | x s ∈ U}} := by rfl

@[simp, grind =]
lemma mem_clusterPoints_iff {ρ : PartitionRegularFun Ω Ψ} {x : Ψ → X} {η : X} :
    η ∈ ρ.clusterPoints x ↔
      ∀ U ∈ 𝓝 η, ∃ F : ρ.domain, (ρ.toFun F : Set Ψ) ⊆ {s : Ψ | x s ∈ U} := Iff.rfl

/-- A point `η` is a `ρ`-cluster point of `x` iff `{s | x s ∈ U} ∉ ℐ_ρ` for all `U ∈ 𝓝 η`. -/
lemma mem_clusterPoints_iff_notMem_generatedIdeal {ρ : PartitionRegularFun Ω Ψ} {x : Ψ → X}
    {η : X} : η ∈ ρ.clusterPoints x ↔ ∀ U ∈ 𝓝 η, {s : Ψ | x s ∈ U} ∉ ρ.generatedIdeal := by simp

/-- For every `x : Ψ → X`, the set `Γ_x(ρ)` of `ρ`-cluster points is closed in `X`. -/
lemma isClosed_clusterPoints (ρ : PartitionRegularFun Ω Ψ) (x : Ψ → X) :
    IsClosed (ρ.clusterPoints x) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro η hη
  rw [Set.mem_compl_iff, mem_clusterPoints_iff] at hη
  push Not at hη
  obtain ⟨U, hU, hUF⟩ := hη
  refine Filter.mem_of_superset (interior_mem_nhds.mpr hU) fun ζ hζ hζcl ↦ ?_
  obtain ⟨F, hF⟩ := hζcl U (Filter.mem_of_superset (isOpen_interior.mem_nhds hζ) interior_subset)
  exact hUF F hF

/-- `ρ`-convergence (`ρ-lim (x ↾ ρ(F)) = η`) of the `ρ`-subsequence indexed by `F ∈ ℱ` to `η : X`:
every neighborhood `U ∈ 𝓝 η` contains `x s` for all `s ∈ ρ(F \ K)` for some `K : Finset Ω`. -/
def TendstoSubseq (ρ : PartitionRegularFun Ω Ψ) (x : Ψ → X) (F : ρ.domain) (η : X) : Prop :=
  ∀ U ∈ 𝓝 η, ∃ K : Finset Ω, ∀ s ∈ ρ.toFun (ρ.sdiffSub F K), x s ∈ U

lemma tendstoSubseq_def (ρ : PartitionRegularFun Ω Ψ) (x : Ψ → X) (F : ρ.domain) (η : X) :
    ρ.TendstoSubseq x F η =
      (∀ U ∈ 𝓝 η, ∃ K : Finset Ω, ∀ s ∈ ρ.toFun (ρ.sdiffSub F K), x s ∈ U) := by rfl

@[simp, grind =]
lemma tendstoSubseq_iff {ρ : PartitionRegularFun Ω Ψ} {x : Ψ → X} {F : ρ.domain}
    {η : X} : ρ.TendstoSubseq x F η ↔
      ∀ U ∈ 𝓝 η, ∃ K : Finset Ω, ∀ s ∈ ρ.toFun (ρ.sdiffSub F K), x s ∈ U := Iff.rfl

/-- Any constant sequence `s ↦ η` is `ρ`-convergent to `η` along every `F ∈ ℱ`. -/
lemma tendstoSubseq_const (ρ : PartitionRegularFun Ω Ψ) (F : ρ.domain) (η : X) :
    ρ.TendstoSubseq (fun _ ↦ η) F η := fun _ hU ↦ ⟨∅, fun _ _ ↦ mem_of_mem_nhds hU⟩

/-- Set `Λ_x(ρ)` of `ρ`-limit points of `x : Ψ → X`: points `η : X` to which `x` `ρ`-converges
along at least one `F ∈ ℱ`. -/
def limitPoints (ρ : PartitionRegularFun Ω Ψ) (x : Ψ → X) : Set X :=
  {η : X | ∃ F : ρ.domain, ρ.TendstoSubseq x F η}

lemma limitPoints_def (ρ : PartitionRegularFun Ω Ψ) (x : Ψ → X) :
    ρ.limitPoints x = {η : X | ∃ F : ρ.domain, ρ.TendstoSubseq x F η} := by rfl

@[simp, grind =]
lemma mem_limitPoints_iff {ρ : PartitionRegularFun Ω Ψ} {x : Ψ → X} {η : X} :
    η ∈ ρ.limitPoints x ↔ ∃ F : ρ.domain, ρ.TendstoSubseq x F η := Iff.rfl

end Convergence

section Families

variable {Ω Ψ : Type*}

/-- Attainable family `𝒞_X(ρ) = {Γ_x(ρ) | x : Ψ → X} ∪ {∅}` of sets of `ρ`-cluster points in `X`,
adjoining the empty set. -/
def clusterPointsFamily (ρ : PartitionRegularFun Ω Ψ) (X : Type*) [TopologicalSpace X] :
    Set (Set X) := {A : Set X | ∃ x : Ψ → X, A = ρ.clusterPoints x} ∪ {∅}

lemma clusterPointsFamily_def (ρ : PartitionRegularFun Ω Ψ) (X : Type*) [TopologicalSpace X] :
    ρ.clusterPointsFamily X = {A : Set X | ∃ x : Ψ → X, A = ρ.clusterPoints x} ∪ {∅} := by rfl

@[simp, grind =]
lemma mem_clusterPointsFamily_iff {X : Type*} [TopologicalSpace X]
    {ρ : PartitionRegularFun Ω Ψ} {A : Set X} :
    A ∈ ρ.clusterPointsFamily X ↔ (∃ x : Ψ → X, A = ρ.clusterPoints x) ∨ A = ∅ := by
  simp [clusterPointsFamily, or_comm]

@[grind .]
lemma empty_mem_clusterPointsFamily {X : Type*} [TopologicalSpace X]
    (ρ : PartitionRegularFun Ω Ψ) : (∅ : Set X) ∈ ρ.clusterPointsFamily X := Or.inr rfl

@[grind .]
lemma clusterPoints_mem_clusterPointsFamily {X : Type*} [TopologicalSpace X]
    (ρ : PartitionRegularFun Ω Ψ) (x : Ψ → X) :
    ρ.clusterPoints x ∈ ρ.clusterPointsFamily X := Or.inl ⟨x, rfl⟩

/-- Attainable family `ℒ_X(ρ) = {Λ_x(ρ) | x : Ψ → X} ∪ {∅}` of sets of `ρ`-limit points in `X`,
adjoining the empty set. -/
def limitPointsFamily (ρ : PartitionRegularFun Ω Ψ) (X : Type*) [TopologicalSpace X] :
    Set (Set X) := {A : Set X | ∃ x : Ψ → X, A = ρ.limitPoints x} ∪ {∅}

lemma limitPointsFamily_def (ρ : PartitionRegularFun Ω Ψ) (X : Type*) [TopologicalSpace X] :
    ρ.limitPointsFamily X = {A : Set X | ∃ x : Ψ → X, A = ρ.limitPoints x} ∪ {∅} := by rfl

@[simp, grind =]
lemma mem_limitPointsFamily_iff {X : Type*} [TopologicalSpace X]
    {ρ : PartitionRegularFun Ω Ψ} {A : Set X} :
    A ∈ ρ.limitPointsFamily X ↔ (∃ x : Ψ → X, A = ρ.limitPoints x) ∨ A = ∅ := by
  simp [limitPointsFamily, or_comm]

@[grind .]
lemma empty_mem_limitPointsFamily {X : Type*} [TopologicalSpace X]
    (ρ : PartitionRegularFun Ω Ψ) : (∅ : Set X) ∈ ρ.limitPointsFamily X := Or.inr rfl

@[grind .]
lemma limitPoints_mem_limitPointsFamily {X : Type*} [TopologicalSpace X]
    (ρ : PartitionRegularFun Ω Ψ) (x : Ψ → X) :
    ρ.limitPoints x ∈ ρ.limitPointsFamily X := Or.inl ⟨x, rfl⟩

end Families

end PartitionRegularFun

namespace SetIdeal

section Convergence

variable {Ψ X : Type*} [TopologicalSpace X]

/-- Set `Γ_x(ℐ) = Γ_x(ρ_ℐ)` of `ℐ`-cluster points of `x : Ψ → X`. -/
def clusterPoints (ℐ : SetIdeal Ψ) (x : Ψ → X) : Set X := ℐ.toPartitionRegularFun.clusterPoints x

lemma clusterPoints_def (ℐ : SetIdeal Ψ) (x : Ψ → X) :
    ℐ.clusterPoints x = ℐ.toPartitionRegularFun.clusterPoints x := by rfl

@[simp, grind =]
lemma mem_clusterPoints_iff {ℐ : SetIdeal Ψ} {x : Ψ → X} {η : X} :
    η ∈ ℐ.clusterPoints x ↔ ∀ U ∈ 𝓝 η, {s : Ψ | x s ∈ U} ∉ ℐ := by
  rw [clusterPoints_def, PartitionRegularFun.mem_clusterPoints_iff_notMem_generatedIdeal,
    generatedIdeal_toPartitionRegularFun]

/-- Set `Λ_x(ℐ) = Λ_x(ρ_ℐ)` of `ℐ`-limit points of `x : Ψ → X`. -/
def limitPoints (ℐ : SetIdeal Ψ) (x : Ψ → X) : Set X := ℐ.toPartitionRegularFun.limitPoints x

lemma limitPoints_def (ℐ : SetIdeal Ψ) (x : Ψ → X) :
    ℐ.limitPoints x = ℐ.toPartitionRegularFun.limitPoints x := by rfl

/-- A point `η` is an `ℐ`-limit point of `x` iff there exists an `ℐ`-positive set `E ⊆ Ψ` along
which `x` enters every neighborhood of `η` outside a finite subset of `Ψ`. -/
@[simp, grind =]
lemma mem_limitPoints_iff {ℐ : SetIdeal Ψ} {x : Ψ → X} {η : X} :
    η ∈ ℐ.limitPoints x ↔
      ∃ E : Set Ψ, E ∉ ℐ ∧ ∀ U ∈ 𝓝 η, ∃ K : Finset Ψ, ∀ s ∈ E \ (K : Set Ψ), x s ∈ U := by
  rw [limitPoints_def, PartitionRegularFun.mem_limitPoints_iff]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨(F.1 : Set Ψ), mem_domain_toPartitionRegularFun_iff.mp F.2, fun U hU ↦ ?_⟩
    obtain ⟨K, hK⟩ := hF U hU
    refine ⟨K, fun s hs ↦ hK s ?_⟩
    rw [toFun_toPartitionRegularFun, PartitionRegularFun.coe_sdiffSub,
      InfiniteSubset.mem_sdiffFinset]
    exact hs
  · rintro ⟨E, hE, hconv⟩
    refine ⟨⟨⟨E, ℐ.infinite_of_notMem hE⟩, mem_domain_toPartitionRegularFun_iff.mpr hE⟩,
      fun U hU ↦ ?_⟩
    obtain ⟨K, hK⟩ := hconv U hU
    refine ⟨K, fun s hs ↦ hK s ?_⟩
    rw [toFun_toPartitionRegularFun, PartitionRegularFun.coe_sdiffSub,
      InfiniteSubset.mem_sdiffFinset] at hs
    exact hs

/-- Equivalence of `ℐ`-limit points with ordinary convergence along the cofinite filter on an
`ℐ`-positive subset `E ⊆ Ψ`. -/
lemma mem_limitPoints_iff_tendsto_cofinite {ℐ : SetIdeal Ψ} {x : Ψ → X} {η : X} :
    η ∈ ℐ.limitPoints x ↔
      ∃ E : Set Ψ, E ∉ ℐ ∧ Filter.Tendsto (fun s : E ↦ x s.1) Filter.cofinite (𝓝 η) := by
  rw [mem_limitPoints_iff]
  refine exists_congr fun E ↦ and_congr_right fun _ ↦ ?_
  rw [Filter.tendsto_def]
  refine forall₂_congr fun U _ ↦ ?_
  rw [Filter.mem_cofinite]
  refine ⟨fun ⟨K, hK⟩ ↦ ?_, fun hfin ↦ ?_⟩
  · refine (K.finite_toSet.preimage Subtype.val_injective.injOn).subset fun s hs ↦ ?_
    by_contra hsK; exact hs (hK s.1 ⟨s.2, hsK⟩)
  · classical
    refine ⟨(hfin.image Subtype.val).toFinset, fun s ⟨hsE, hsK⟩ ↦ ?_⟩
    by_contra hxU; apply hsK
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact ⟨⟨s, hsE⟩, hxU, rfl⟩

end Convergence

section Families

variable {Ψ : Type*}

/-- Attainable family `ℒ_X(ℐ) = ℒ_X(ρ_ℐ)` of sets of `ℐ`-limit points in `X` together with `∅`. -/
def limitPointsFamily (ℐ : SetIdeal Ψ) (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  ℐ.toPartitionRegularFun.limitPointsFamily X

lemma limitPointsFamily_def (ℐ : SetIdeal Ψ) (X : Type*) [TopologicalSpace X] :
    ℐ.limitPointsFamily X = ℐ.toPartitionRegularFun.limitPointsFamily X := by rfl

@[simp, grind =]
lemma mem_limitPointsFamily_iff {X : Type*} [TopologicalSpace X]
    {ℐ : SetIdeal Ψ} {A : Set X} :
    A ∈ ℐ.limitPointsFamily X ↔ (∃ x : Ψ → X, A = ℐ.limitPoints x) ∨ A = ∅ := by
  simp [limitPointsFamily_def, limitPoints_def]

@[grind .]
lemma empty_mem_limitPointsFamily {X : Type*} [TopologicalSpace X] (ℐ : SetIdeal Ψ) :
    (∅ : Set X) ∈ ℐ.limitPointsFamily X := Or.inr rfl

@[grind .]
lemma limitPoints_mem_limitPointsFamily {X : Type*} [TopologicalSpace X]
    (ℐ : SetIdeal Ψ) (x : Ψ → X) :
    ℐ.limitPoints x ∈ ℐ.limitPointsFamily X := Or.inl ⟨x, rfl⟩

end Families

end SetIdeal

namespace PartitionRegularFun

section Inclusions

variable {Ω Ψ X : Type*} [TopologicalSpace X]

/-- The `ℐ_ρ`-cluster points of `x` coincide with the `ρ`-cluster points of `x`. -/
@[simp]
lemma clusterPoints_generatedIdeal (ρ : PartitionRegularFun Ω Ψ) (x : Ψ → X) :
    ρ.generatedIdeal.clusterPoints x = ρ.clusterPoints x := by ext η; simp

/-- Every `ℐ_ρ`-limit point of `x : Ψ → X` is a `ρ`-limit point of `x`: `Λ_x(ℐ_ρ) ⊆ Λ_x(ρ)`. -/
theorem idealLimitPoints_subset_limitPoints (ρ : PartitionRegularFun Ω Ψ) (x : Ψ → X) :
    ρ.generatedIdeal.limitPoints x ⊆ ρ.limitPoints x := by
  classical
  intro η hη
  rw [SetIdeal.mem_limitPoints_iff] at hη
  obtain ⟨S, hS, hSconv⟩ := hη
  obtain ⟨F, hFS⟩ := notMem_generatedIdeal_iff.mp hS
  obtain ⟨E, hEF, hsep⟩ := ρ.separating F
  have hES : (ρ.toFun E : Set Ψ) ⊆ S := (ρ.mono hEF).trans hFS
  refine ⟨E, fun U hU ↦ ?_⟩
  obtain ⟨L, hL⟩ := hSconv U hU
  let L' : Finset Ψ := L.filter (· ∈ ρ.toFun E)
  choose K_fn hK_fn using fun (a : L') ↦ hsep a.1 (Finset.mem_filter.mp a.2).2
  refine ⟨L'.attach.biUnion K_fn, fun s hs ↦ ?_⟩
  have hsE : s ∈ ρ.toFun E := ρ.toFun_sdiffSub_subset E _ hs
  refine hL s ⟨hES hsE, fun hsL ↦ ?_⟩
  let a : L' := ⟨s, Finset.mem_filter.mpr ⟨hsL, hsE⟩⟩
  have hsub : K_fn a ⊆ L'.attach.biUnion K_fn :=
    Finset.subset_biUnion_of_mem K_fn (Finset.mem_attach L' a)
  exact hK_fn a (ρ.toFun_sdiffSub_anti E hsub hs)

/-- Every `ρ`-limit point of `x : Ψ → X` is a `ρ`-cluster point of `x`: `Λ_x(ρ) ⊆ Γ_x(ρ)`. -/
theorem limitPoints_subset_clusterPoints (ρ : PartitionRegularFun Ω Ψ) (x : Ψ → X) :
    ρ.limitPoints x ⊆ ρ.clusterPoints x := by
  rintro η ⟨F, hF⟩ U hU
  obtain ⟨K, hK⟩ := hF U hU
  exact ⟨ρ.sdiffSub F K, hK⟩

/-- Combined inclusion chain `Λ_x(ℐ_ρ) ⊆ Λ_x(ρ) ⊆ Γ_x(ρ)` for any partition regular function `ρ`
and sequence `x : Ψ → X`. -/
theorem idealLimitPoints_subset_limitPoints_and_clusterPoints
    (ρ : PartitionRegularFun Ω Ψ) (x : Ψ → X) :
    ρ.generatedIdeal.limitPoints x ⊆ ρ.limitPoints x ∧
      ρ.limitPoints x ⊆ ρ.clusterPoints x :=
  ⟨ρ.idealLimitPoints_subset_limitPoints x, ρ.limitPoints_subset_clusterPoints x⟩

end Inclusions

/-! ### `P`-like properties of partition regular functions -/

section PLike

variable {Ω Ψ : Type*}

/-- The relation `ρ(F) ⊆^ρ B`: there exists a finite set `K : Finset Ω` with `ρ(F \ K) ⊆ B`. -/
def SubsetsMod (ρ : PartitionRegularFun Ω Ψ) (F : ρ.domain) (B : Set Ψ) : Prop :=
  ∃ K : Finset Ω, (ρ.toFun (ρ.sdiffSub F K) : Set Ψ) ⊆ B

lemma subsetsMod_def (ρ : PartitionRegularFun Ω Ψ) (F : ρ.domain) (B : Set Ψ) :
    ρ.SubsetsMod F B = (∃ K : Finset Ω, (ρ.toFun (ρ.sdiffSub F K) : Set Ψ) ⊆ B) := by rfl

@[simp, grind =]
lemma subsetsMod_iff {ρ : PartitionRegularFun Ω Ψ} {F : ρ.domain} {B : Set Ψ} :
    ρ.SubsetsMod F B ↔ ∃ K : Finset Ω, (ρ.toFun (ρ.sdiffSub F K) : Set Ψ) ⊆ B := Iff.rfl

/-- `SubsetsMod` is monotone in the target set `B ⊆ Ψ`. -/
lemma SubsetsMod.mono {ρ : PartitionRegularFun Ω Ψ} {F : ρ.domain} {B₁ B₂ : Set Ψ}
    (hF : ρ.SubsetsMod F B₁) (hB : B₁ ⊆ B₂) : ρ.SubsetsMod F B₂ :=
  let ⟨K, hK⟩ := hF; ⟨K, hK.trans hB⟩

/-- An ordinary inclusion `ρ(F) ⊆ B` implies `ρ(F) ⊆^ρ B` (with `K = ∅`). -/
lemma SubsetsMod.of_subset {ρ : PartitionRegularFun Ω Ψ} {F : ρ.domain} {B : Set Ψ}
    (h : (ρ.toFun F : Set Ψ) ⊆ B) : ρ.SubsetsMod F B := ⟨∅, by simpa using h⟩

/-- Property `P⁺`: every `⊆`-decreasing sequence `A : ℕ → Set Ψ` of `ℐ_ρ`-positive sets admits
`F ∈ ℱ` with `ρ(F) ⊆^ρ A n` for all `n : ℕ`. -/
def IsPPlus (ρ : PartitionRegularFun Ω Ψ) : Prop :=
  ∀ ⦃A : ℕ → Set Ψ⦄, Antitone A → (∀ n, A n ∉ ρ.generatedIdeal) →
    ∃ F : ρ.domain, ∀ n, ρ.SubsetsMod F (A n)

lemma isPPlus_def (ρ : PartitionRegularFun Ω Ψ) :
    ρ.IsPPlus = (∀ ⦃A : ℕ → Set Ψ⦄, Antitone A → (∀ n, A n ∉ ρ.generatedIdeal) →
      ∃ F : ρ.domain, ∀ n, ρ.SubsetsMod F (A n)) := by rfl

@[simp, grind =]
lemma isPPlus_iff {ρ : PartitionRegularFun Ω Ψ} :
    ρ.IsPPlus ↔ ∀ ⦃A : ℕ → Set Ψ⦄, Antitone A → (∀ n, A n ∉ ρ.generatedIdeal) →
      ∃ F : ρ.domain, ∀ n, ρ.SubsetsMod F (A n) := Iff.rfl

/-- Property `P⁻`: every `⊆`-decreasing sequence `A : ℕ → Set Ψ` of `ℐ_ρ`-positive sets with
`A n \ A (n + 1) ∈ ℐ_ρ` for all `n` admits `F ∈ ℱ` with `ρ(F) ⊆^ρ A n` for all `n : ℕ`. -/
def IsPMinus (ρ : PartitionRegularFun Ω Ψ) : Prop :=
  ∀ ⦃A : ℕ → Set Ψ⦄, Antitone A → (∀ n, A n ∉ ρ.generatedIdeal) →
    (∀ n, A n \ A (n + 1) ∈ ρ.generatedIdeal) →
    ∃ F : ρ.domain, ∀ n, ρ.SubsetsMod F (A n)

lemma isPMinus_def (ρ : PartitionRegularFun Ω Ψ) :
    ρ.IsPMinus = (∀ ⦃A : ℕ → Set Ψ⦄, Antitone A → (∀ n, A n ∉ ρ.generatedIdeal) →
      (∀ n, A n \ A (n + 1) ∈ ρ.generatedIdeal) →
      ∃ F : ρ.domain, ∀ n, ρ.SubsetsMod F (A n)) := by rfl

@[simp, grind =]
lemma isPMinus_iff {ρ : PartitionRegularFun Ω Ψ} :
    ρ.IsPMinus ↔ ∀ ⦃A : ℕ → Set Ψ⦄, Antitone A → (∀ n, A n ∉ ρ.generatedIdeal) →
      (∀ n, A n \ A (n + 1) ∈ ρ.generatedIdeal) →
      ∃ F : ρ.domain, ∀ n, ρ.SubsetsMod F (A n) := Iff.rfl

/-- Property `P^|`: every `⊆`-decreasing sequence `A : ℕ → Set Ψ` of `ℐ_ρ`-positive sets with
`A n \ A (n + 1) ∉ ℐ_ρ` for all `n` admits `F ∈ ℱ` with `ρ(F) ⊆^ρ A n` for all `n : ℕ`. -/
def IsPBar (ρ : PartitionRegularFun Ω Ψ) : Prop :=
  ∀ ⦃A : ℕ → Set Ψ⦄, Antitone A → (∀ n, A n ∉ ρ.generatedIdeal) →
    (∀ n, A n \ A (n + 1) ∉ ρ.generatedIdeal) →
    ∃ F : ρ.domain, ∀ n, ρ.SubsetsMod F (A n)

lemma isPBar_def (ρ : PartitionRegularFun Ω Ψ) :
    ρ.IsPBar = (∀ ⦃A : ℕ → Set Ψ⦄, Antitone A → (∀ n, A n ∉ ρ.generatedIdeal) →
      (∀ n, A n \ A (n + 1) ∉ ρ.generatedIdeal) →
      ∃ F : ρ.domain, ∀ n, ρ.SubsetsMod F (A n)) := by rfl

@[simp, grind =]
lemma isPBar_iff {ρ : PartitionRegularFun Ω Ψ} :
    ρ.IsPBar ↔ ∀ ⦃A : ℕ → Set Ψ⦄, Antitone A → (∀ n, A n ∉ ρ.generatedIdeal) →
      (∀ n, A n \ A (n + 1) ∉ ρ.generatedIdeal) →
      ∃ F : ρ.domain, ∀ n, ρ.SubsetsMod F (A n) := Iff.rfl

end PLike

end PartitionRegularFun

end Papers.arxiv_2601_12187
