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

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Space of Infinite Subsets `[Ω]^ω`

This module defines the space `InfiniteSubset Ω` (`[Ω]^ω`) of infinite subsets of a type `Ω`,
equipped with finite-set difference `InfiniteSubset.sdiffFinset`, the characteristic embedding
`InfiniteSubset.toCantor : InfiniteSubset Ω → (Ω → Bool)` into Cantor space, the induced topology
and Borel `σ`-algebra, and—when `Ω` is countably infinite—its `G_δ` range characterization and
`PolishSpace` / `StandardBorelSpace` instances under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_12187.InfiniteSubset`: the type `[Ω]^ω` of infinite subsets of `Ω`.
- `Papers.arxiv_2601_12187.InfiniteSubset.univ`: the full subset `Set.univ : InfiniteSubset Ω`
  when `[Infinite Ω]`.
- `Papers.arxiv_2601_12187.InfiniteSubset.sdiffFinset`: removal `A \ K` of a finite subset
  `K : Finset Ω` from `A : InfiniteSubset Ω`.
- `Papers.arxiv_2601_12187.InfiniteSubset.toCantor`: the characteristic-function embedding
  `InfiniteSubset Ω → (Ω → Bool)`.
- `Papers.arxiv_2601_12187.InfiniteSubset.isGδ_range_toCantor`: `G_δ` characterization of the
  range of `toCantor` when `Ω` is countably infinite.
- `Papers.arxiv_2601_12187.InfiniteSubset.instPolishSpace`,
  `Papers.arxiv_2601_12187.InfiniteSubset.instStandardBorelSpace`: Polish and standard Borel
  instances on `InfiniteSubset Ω` for countably infinite `Ω`.
-/

public section

namespace Papers.arxiv_2601_12187

open Topology

/-- The type `[Ω]^ω` of infinite subsets of `Ω`. -/
@[ext]
structure InfiniteSubset (Ω : Type*) where
  /-- The underlying infinite subset of `Ω`. -/
  carrier : Set Ω
  /-- Proof that the underlying subset of `Ω` is infinite. -/
  infinite' : carrier.Infinite

namespace InfiniteSubset

section Basic

variable {Ω : Type*}

/-- `SetLike` instance identifying `A : InfiniteSubset Ω` with `(A : Set Ω)`. -/
instance instSetLike : SetLike (InfiniteSubset Ω) Ω where
  coe := InfiniteSubset.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Partial order on `InfiniteSubset Ω` given by subset inclusion `(A : Set Ω) ⊆ B`. -/
instance instPartialOrder : PartialOrder (InfiniteSubset Ω) :=
  PartialOrder.lift (fun A : InfiniteSubset Ω ↦ (A : Set Ω)) SetLike.coe_injective

@[simp, grind =]
lemma mem_carrier {A : InfiniteSubset Ω} {a : Ω} : a ∈ A.carrier ↔ a ∈ A := Iff.rfl

@[simp, grind =]
lemma coe_mk (s : Set Ω) (hs : s.Infinite) : (mk s hs : Set Ω) = s := rfl

@[simp, grind =]
lemma mem_mk {s : Set Ω} {hs : s.Infinite} {a : Ω} : a ∈ mk s hs ↔ a ∈ s := Iff.rfl

@[simp, grind =]
lemma le_iff_subset {A B : InfiniteSubset Ω} : A ≤ B ↔ (A : Set Ω) ⊆ B := Iff.rfl

/-- The underlying set of any `A : InfiniteSubset Ω` is infinite. -/
lemma infinite (A : InfiniteSubset Ω) : (A : Set Ω).Infinite := A.infinite'

/-- The underlying set of any `A : InfiniteSubset Ω` is nonempty. -/
lemma nonempty (A : InfiniteSubset Ω) : (A : Set Ω).Nonempty := A.infinite.nonempty

/-- The full set `Set.univ` as an element of `InfiniteSubset Ω` when `Ω` is infinite. -/
@[expose]
def univ [Infinite Ω] : InfiniteSubset Ω := ⟨Set.univ, Set.infinite_univ⟩

lemma univ_def [Infinite Ω] : (univ : InfiniteSubset Ω) = ⟨Set.univ, Set.infinite_univ⟩ := rfl

@[simp, grind =]
lemma coe_univ [Infinite Ω] : ((univ : InfiniteSubset Ω) : Set Ω) = Set.univ := rfl

@[simp, grind .]
lemma mem_univ [Infinite Ω] (a : Ω) : a ∈ (univ : InfiniteSubset Ω) := Set.mem_univ a

/-- Default element of `InfiniteSubset Ω` when `Ω` is infinite, given by `InfiniteSubset.univ`. -/
instance instInhabited [Infinite Ω] : Inhabited (InfiniteSubset Ω) := ⟨univ⟩

/-- Removal `A \ K` of a finite subset `K : Finset Ω` from an infinite subset `A`. -/
@[expose]
def sdiffFinset (A : InfiniteSubset Ω) (K : Finset Ω) : InfiniteSubset Ω :=
  ⟨(A : Set Ω) \ K, A.infinite.sdiff K.finite_toSet⟩

lemma sdiffFinset_def (A : InfiniteSubset Ω) (K : Finset Ω) :
    A.sdiffFinset K = ⟨(A : Set Ω) \ K, A.infinite.sdiff K.finite_toSet⟩ := rfl

@[simp, grind =]
lemma coe_sdiffFinset (A : InfiniteSubset Ω) (K : Finset Ω) :
    (A.sdiffFinset K : Set Ω) = (A : Set Ω) \ K := rfl

@[simp, grind =]
lemma mem_sdiffFinset {A : InfiniteSubset Ω} {K : Finset Ω} {a : Ω} :
    a ∈ A.sdiffFinset K ↔ a ∈ A ∧ a ∉ K := by simp [← SetLike.mem_coe]

@[simp, grind =]
lemma sdiffFinset_empty (A : InfiniteSubset Ω) : A.sdiffFinset ∅ = A := by
  ext a; simp

@[simp, grind =]
lemma sdiffFinset_sdiffFinset [DecidableEq Ω] (A : InfiniteSubset Ω) (K₁ K₂ : Finset Ω) :
    (A.sdiffFinset K₁).sdiffFinset K₂ = A.sdiffFinset (K₁ ∪ K₂) := by
  ext a; simp [and_assoc]

/-- Removing a finite subset yields a subset of the original infinite set. -/
lemma sdiffFinset_subset (A : InfiniteSubset Ω) (K : Finset Ω) :
    (A.sdiffFinset K : Set Ω) ⊆ A := Set.sdiff_subset

/-- `InfiniteSubset.sdiffFinset` is antitone in the removed finite set `K`. -/
lemma sdiffFinset_anti_right (A : InfiniteSubset Ω) {K₁ K₂ : Finset Ω} (hK : K₁ ⊆ K₂) :
    A.sdiffFinset K₂ ≤ A.sdiffFinset K₁ :=
  Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr hK)

/-- `InfiniteSubset.sdiffFinset` is monotone in the infinite set `A`. -/
lemma sdiffFinset_mono_left {A₁ A₂ : InfiniteSubset Ω} (hA : A₁ ≤ A₂) (K : Finset Ω) :
    A₁.sdiffFinset K ≤ A₂.sdiffFinset K := Set.sdiff_subset_sdiff_left hA

end Basic

section CantorTopology

variable {Ω : Type*}

/-- Characteristic-function embedding `InfiniteSubset Ω → (Ω → Bool)` sending `A` to
`a ↦ decide (a ∈ A)`. -/
@[expose]
noncomputable def toCantor (A : InfiniteSubset Ω) : Ω → Bool := by
  classical exact fun a ↦ decide (a ∈ A)

lemma toCantor_def (A : InfiniteSubset Ω) :
    A.toCantor = (by classical exact fun a ↦ decide (a ∈ A)) := rfl

@[simp, grind =]
lemma toCantor_eq_true_iff (A : InfiniteSubset Ω) (a : Ω) :
    A.toCantor a = true ↔ a ∈ A := by classical simp [toCantor]

@[simp, grind =]
lemma toCantor_eq_false_iff (A : InfiniteSubset Ω) (a : Ω) :
    A.toCantor a = false ↔ a ∉ A := by classical simp [toCantor]

/-- The Cantor characteristic embedding `InfiniteSubset.toCantor` is injective. -/
lemma injective_toCantor : Function.Injective (toCantor (Ω := Ω)) := fun _ _ h ↦
  SetLike.ext fun a ↦ by simpa [← toCantor_eq_true_iff] using congrFun h a

/-- Subspace topology on `InfiniteSubset Ω` induced from the product space `Ω → Bool` via
`InfiniteSubset.toCantor`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (InfiniteSubset Ω) :=
  TopologicalSpace.induced toCantor inferInstance

/-- Borel measurable space on `InfiniteSubset Ω` generated by its Cantor subspace topology. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (InfiniteSubset Ω) :=
  borel (InfiniteSubset Ω)

/-- `InfiniteSubset Ω` is a `BorelSpace` with respect to its induced Cantor topology. -/
instance instBorelSpace : BorelSpace (InfiniteSubset Ω) := ⟨rfl⟩

/-- `InfiniteSubset.toCantor` induces the topology on `InfiniteSubset Ω`. -/
lemma isInducing_toCantor : IsInducing (toCantor (Ω := Ω)) := ⟨rfl⟩

/-- `InfiniteSubset.toCantor` is a topological embedding of `InfiniteSubset Ω` into `Ω → Bool`. -/
lemma isEmbedding_toCantor : IsEmbedding (toCantor (Ω := Ω)) :=
  ⟨isInducing_toCantor, injective_toCantor⟩

/-- `InfiniteSubset.toCantor` is continuous. -/
@[continuity, fun_prop]
lemma continuous_toCantor : Continuous (toCantor (Ω := Ω)) := isInducing_toCantor.continuous

/-- Coordinate evaluation `A ↦ A.toCantor a` is continuous for every `a : Ω`. -/
@[continuity, fun_prop]
lemma continuous_toCantor_apply (a : Ω) :
    Continuous (fun A : InfiniteSubset Ω ↦ A.toCantor a) :=
  (continuous_apply a).comp continuous_toCantor

/-- `InfiniteSubset.toCantor` is measurable into the product measurable space `Ω → Bool`. -/
@[fun_prop]
lemma measurable_toCantor : Measurable (toCantor (Ω := Ω)) :=
  measurable_pi_iff.mpr fun a ↦ (continuous_toCantor_apply a).measurable

/-- For each `a : Ω`, the subbasic cylinder `{A : InfiniteSubset Ω | a ∈ A}` is clopen. -/
lemma isClopen_setOf_mem (a : Ω) : IsClopen {A : InfiniteSubset Ω | a ∈ A} := by
  simpa [Set.preimage] using
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_toCantor_apply a)

lemma isOpen_setOf_mem (a : Ω) : IsOpen {A : InfiniteSubset Ω | a ∈ A} :=
  (isClopen_setOf_mem a).isOpen

lemma isClosed_setOf_mem (a : Ω) : IsClosed {A : InfiniteSubset Ω | a ∈ A} :=
  (isClopen_setOf_mem a).isClosed

lemma isClopen_setOf_notMem (a : Ω) : IsClopen {A : InfiniteSubset Ω | a ∉ A} :=
  (isClopen_setOf_mem a).compl

lemma isOpen_setOf_notMem (a : Ω) : IsOpen {A : InfiniteSubset Ω | a ∉ A} :=
  (isClopen_setOf_notMem a).isOpen

lemma isClosed_setOf_notMem (a : Ω) : IsClosed {A : InfiniteSubset Ω | a ∉ A} :=
  (isClopen_setOf_notMem a).isClosed

/-- Continuity into `InfiniteSubset Ω` reduces to coordinatewise continuity of `toCantor`. -/
lemma continuous_iff_forall_continuous_toCantor {α : Type*} [TopologicalSpace α]
    {f : α → InfiniteSubset Ω} :
    Continuous f ↔ ∀ a : Ω, Continuous (fun x ↦ (f x).toCantor a) :=
  isInducing_toCantor.continuous_iff.trans continuous_pi_iff

/-- When `Ω` is countable, the Borel measurable space on `InfiniteSubset Ω` is the comap of the
product measurable space on `Ω → Bool` along `toCantor`. -/
lemma measurableSpace_eq_comap_toCantor [Countable Ω] :
    (instMeasurableSpace : MeasurableSpace (InfiniteSubset Ω)) =
      MeasurableSpace.comap toCantor (inferInstance : MeasurableSpace (Ω → Bool)) := by
  rw [instMeasurableSpace, borel_comap, ← BorelSpace.measurable_eq (α := Ω → Bool)]

/-- When `Ω` is countable, measurability into `InfiniteSubset Ω` reduces to coordinatewise
measurability of `toCantor`. -/
lemma measurable_iff_forall_measurable_toCantor [Countable Ω] {α : Type*} [MeasurableSpace α]
    {f : α → InfiniteSubset Ω} :
    Measurable f ↔ ∀ a : Ω, Measurable (fun x ↦ (f x).toCantor a) := by
  refine ⟨fun hf a ↦ ((continuous_apply a).measurable.comp measurable_toCantor).comp hf,
    fun h ↦ Measurable.of_comap_le ?_⟩
  rw [measurableSpace_eq_comap_toCantor, MeasurableSpace.comap_comp]
  exact (measurable_pi_iff.mpr h).comap_le

/-- Removing a fixed finite set `K : Finset Ω` is a continuous map on `InfiniteSubset Ω`. -/
@[continuity, fun_prop]
lemma continuous_sdiffFinset (K : Finset Ω) :
    Continuous (fun A : InfiniteSubset Ω ↦ A.sdiffFinset K) := by
  classical
  rw [continuous_iff_forall_continuous_toCantor]
  intro a
  by_cases ha : a ∈ K
  · have hconst :
        (fun A : InfiniteSubset Ω ↦ (A.sdiffFinset K).toCantor a) = fun _ ↦ false := by
      ext A; simp [ha]
    exact hconst ▸ continuous_const
  · have heq : (fun A : InfiniteSubset Ω ↦ (A.sdiffFinset K).toCantor a) =
        fun A ↦ A.toCantor a := by ext A; cases hA : A.toCantor a <;> simp_all
    exact heq ▸ continuous_toCantor_apply a

/-- Removing a fixed finite set `K : Finset Ω` is a Borel measurable map on `InfiniteSubset Ω`. -/
@[fun_prop]
lemma measurable_sdiffFinset (K : Finset Ω) :
    Measurable (fun A : InfiniteSubset Ω ↦ A.sdiffFinset K) :=
  (continuous_sdiffFinset K).measurable

/-- `InfiniteSubset Ω` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (InfiniteSubset Ω) := isEmbedding_toCantor.t2Space

/-- When `Ω` is countable, `InfiniteSubset Ω` has a second-countable topology. -/
instance instSecondCountableTopology [Countable Ω] :
    SecondCountableTopology (InfiniteSubset Ω) :=
  isInducing_toCantor.secondCountableTopology

/-- Along any equivalence `e : ℕ ≃ Ω`, `Set.range toCantor` consists of functions taking `true`
at `e n` for arbitrarily large `n : ℕ`. -/
theorem range_toCantor_eq_iInter_iUnion_of_equiv (e : ℕ ≃ Ω) :
    Set.range (toCantor (Ω := Ω)) =
      ⋂ m : ℕ, ⋃ n : {n : ℕ // m ≤ n}, {x : Ω → Bool | x (e n.1) = true} := by
  ext x
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨A, rfl⟩ m
    have hpre : (e ⁻¹' (A : Set Ω)).Infinite :=
      A.infinite.preimage (e.surjective.range_eq.symm ▸ Set.subset_univ _)
    obtain ⟨n, hnA, hmn⟩ := hpre.exists_gt m
    exact ⟨n, hmn.le, (toCantor_eq_true_iff A (e n)).mpr hnA⟩
  · have hinfNat : {n : ℕ | x (e n) = true}.Infinite :=
      Set.infinite_iff_exists_gt.mpr fun m ↦
        let ⟨n, hmn, hxn⟩ := hx (m + 1); ⟨n, hxn, hmn⟩
    have hinf : {a : Ω | x a = true}.Infinite := by
      refine (hinfNat.image e.injective.injOn).mono ?_
      rintro _ ⟨n, hn, rfl⟩
      exact hn
    exact ⟨⟨{a : Ω | x a = true}, hinf⟩, funext fun a ↦ by cases hxa : x a <;> simp [hxa]⟩

/-- When `Ω` is countably infinite, the image of `InfiniteSubset.toCantor` is a `G_δ` subset of
Cantor space `Ω → Bool`. -/
theorem isGδ_range_toCantor [Countable Ω] [Infinite Ω] :
    IsGδ (Set.range (toCantor (Ω := Ω))) := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Ω)
  rw [range_toCantor_eq_iInter_iUnion_of_equiv e]
  refine IsGδ.iInter fun m ↦ (isOpen_iUnion fun n ↦ ?_).isGδ
  exact (isOpen_discrete ({true} : Set Bool)).preimage
    (continuous_apply (A := fun _ : Ω ↦ Bool) (e n.1))

/-- When `Ω` is countably infinite, `InfiniteSubset Ω` is a Polish space. -/
instance instPolishSpace [Countable Ω] [Infinite Ω] : PolishSpace (InfiniteSubset Ω) := by
  have : PolishSpace (Set.range (toCantor (Ω := Ω))) := isGδ_range_toCantor.polishSpace
  exact isEmbedding_toCantor.toHomeomorph.isClosedEmbedding.polishSpace

/-- When `Ω` is countably infinite, `InfiniteSubset Ω` is a standard Borel space. -/
instance instStandardBorelSpace [Countable Ω] [Infinite Ω] :
    StandardBorelSpace (InfiniteSubset Ω) := inferInstance

end CantorTopology

end InfiniteSubset

end Papers.arxiv_2601_12187
