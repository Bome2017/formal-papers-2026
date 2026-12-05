module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Bardyla, L. Elliott, Y. Péresse,
   "Maximal subgroups of homeomorphism groups", arXiv:2608.28211,
   https://arxiv.org/abs/2608.28211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted from S. Bardyla, L. Elliott, and Y. Péresse, "Maximal subgroups of homeomorphism groups",
arXiv:2608.28211 (v1), https://arxiv.org/abs/2608.28211. Copyright © 2026 S. Bardyla, L. Elliott,
and Y. Péresse, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode (subject to the Section 5 disclaimer of
warranties: provided without warranties of any kind). This file is an AI-generated Lean 4
adaptation of the source preprint and does not imply endorsement by the authors or licensor.
-/

public import Papers.arxiv_2608_28211.FullEmulation
public import Papers.arxiv_2608_28211.HighlyTransitive

import PaperLib.Topology.Homeomorph.Gluing
import PaperLib.Topology.Instances.SequenceMetric
import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2608_28211.EmulationExamples

/-!
# Finite Partition Stabilizers, High Transitivity, and Topological Maximal Subgroups

This module formalizes finite partition stabilizers, high transitivity of the homeomorphism groups
of $\mathbb{Q}$ and the Baire space $\mathbb{N}^{\mathbb{N}}$, and the open and closed maximal
subgroup counts for $\mathrm{Homeo}(\mathbb{Q})$ and $\mathrm{Homeo}(\mathbb{N}^{\mathbb{N}})$ under
pointwise convergence and under group topologies with continuous evaluation from Sections 1, 2, and
5 of S. Bardyla, L. Elliott, and Y. Péresse, *Maximal subgroups of homeomorphism groups*
(`arXiv:2608.28211v1`), proved under standard Lean axioms.

## Main declarations

- **Finite partition stabilizers and closed maximality on $\mathbb{Q}$**:
  - `Homeomorph.partitionStabilizer`, `Homeomorph.partitionStabilizer_def`,
    `Homeomorph.mem_partitionStabilizer_iff`.
  - `Homeomorph.isClosed_partitionStabilizer_pointwiseTopology`,
    `Homeomorph.isCoatom_partitionStabilizer_rat`,
    `Homeomorph.isCoatom_and_isClosed_partitionStabilizer_rat`,
    `Homeomorph.isCoatom_partitionStabilizer_rat_of_eq_range`,
    `Homeomorph.isCoatom_and_isClosed_partitionStabilizer_rat_of_eq_range`,
    `Homeomorph.isCoatom_and_isClosed_partitionStabilizer_rat_range`.
  - `Homeomorph.eq_of_partitionStabilizer_rat_eq`, `Homeomorph.partitionStabilizer_rat_eq_iff`.
- **High transitivity and open maximal subgroups of $\mathrm{Homeo}(\mathbb{N}^{\mathbb{N}})$**:
  - `Homeomorph.isHighlyTransitive_rat`, `Homeomorph.isHighlyTransitive_baire`,
    `Homeomorph.card_open_maximalSubgroups_baire_pointwiseTopology`.
- **Pointwise-topology maximal subgroup breakdown for $\mathrm{Homeo}(\mathbb{Q})$**:
  - `Homeomorph.card_open_maximalSubgroups_rat_pointwiseTopology`,
    `Homeomorph.card_closed_maximalSubgroups_rat_pointwiseTopology`,
    `Homeomorph.rat_maximalSubgroups_pointwiseTopology_breakdown`.
- **Group topologies on $\mathrm{Homeo}(\mathbb{Q})$ with continuous evaluation**:
  - `Homeomorph.isOpen_image_eq_of_continuous_eval`,
    `Homeomorph.not_separableSpace_of_continuous_eval`,
    `Homeomorph.isOpen_partitionStabilizer_rat_of_continuous_eval`,
    `Homeomorph.isClosed_tmUltrafilterStabilizer_rat_of_continuous_eval`.
  - `Homeomorph.continuum_le_card_open_maximalSubgroups_rat_of_continuous_eval`,
    `Homeomorph.card_closed_maximalSubgroups_rat_of_continuous_eval`,
    `Homeomorph.rat_maximalSubgroups_of_continuous_eval`.

## Source correspondence

- Abstract & Section 1 (`Moieties.tex`, lines 153 & 177):
  `Homeomorph.isHighlyTransitive_baire`,
  `Homeomorph.card_open_maximalSubgroups_baire_pointwiseTopology`.
- Section 2, Theorem 2.12 (, lines 315–324) and Section 5 proof
  (lines 708–716):
  `Homeomorph.isHighlyTransitive_rat`,
  `Homeomorph.eq_of_partitionStabilizer_rat_eq`,
  `Homeomorph.card_open_maximalSubgroups_rat_pointwiseTopology`,
  `Homeomorph.card_closed_maximalSubgroups_rat_pointwiseTopology`,
  `Homeomorph.rat_maximalSubgroups_pointwiseTopology_breakdown`.
- Section 2, non-separability remark (lines 329–332):
  `Homeomorph.not_separableSpace_of_continuous_eval`.
- Section 2, Theorem 2.13 (, lines 333–341) and Section 5 proof
  (lines 718–729):
  `Homeomorph.isOpen_image_eq_of_continuous_eval`,
  `Homeomorph.isOpen_partitionStabilizer_rat_of_continuous_eval`,
  `Homeomorph.isClosed_tmUltrafilterStabilizer_rat_of_continuous_eval`,
  `Homeomorph.continuum_le_card_open_maximalSubgroups_rat_of_continuous_eval`,
  `Homeomorph.card_closed_maximalSubgroups_rat_of_continuous_eval`,
  `Homeomorph.rat_maximalSubgroups_of_continuous_eval`.
- Section 5, Theorem 5.1 (, lines 652–666):
  `Homeomorph.partitionStabilizer`,
  `Homeomorph.isClosed_partitionStabilizer_pointwiseTopology`,
  `Homeomorph.isCoatom_partitionStabilizer_rat`,
  `Homeomorph.isCoatom_and_isClosed_partitionStabilizer_rat`,
  `Homeomorph.isCoatom_partitionStabilizer_rat_of_eq_range`,
  `Homeomorph.isCoatom_and_isClosed_partitionStabilizer_rat_of_eq_range`,
  `Homeomorph.isCoatom_and_isClosed_partitionStabilizer_rat_range`.

## Formalization Notes

None.
-/

public section

open scoped Cardinal Filter Topology
open Function Set TopologicalSpace

universe u

namespace Homeomorph

section PrivateCombinatorics

private lemma injective_pair_fin2 {α : Type*} {a b : α} (hab : a ≠ b) :
    Injective ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [rfl, (hab hij).elim, (hab hij.symm).elim, rfl]

private lemma pairwise_disjoint_fin3 {α : Type*} {A B C : Set α}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Pairwise (Disjoint on ![A, B, C]) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [(hij rfl).elim, hAB, hAC, hAB.symm, (hij rfl).elim, hBC, hAC.symm, hBC.symm,
    (hij rfl).elim]

private lemma eq_of_mem_partition_of_inter {X : Type*} {P : Set (Set X)}
    (hP : Setoid.IsPartition P) {A B : Set X} (hA : A ∈ P) (hB : B ∈ P) {x : X}
    (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra hne
  exact (hP.pairwiseDisjoint hA hB hne).le_bot ⟨hxA, hxB⟩

end PrivateCombinatorics

/-! ### 1. Finite Partition Stabilizers and Closedness in the Pointwise Topology -/

section PartitionStabilizer

/-- The subgroup of self-homeomorphisms of `X` stabilizing a finite family `P : Set (Set X)` of
subsets setwise, with carrier `{f : X ≃ₜ X | ∀ S ∈ P, f '' S ∈ P}`. -/
def partitionStabilizer {X : Type u} [TopologicalSpace X]
    (P : Set (Set X)) (hPfin : P.Finite) : Subgroup (X ≃ₜ X) where
  carrier := {f : X ≃ₜ X | ∀ S ∈ P, f '' S ∈ P}
  one_mem' S hS := by
    have h1 : ((1 : X ≃ₜ X) : X → X) = id := rfl
    rwa [h1, image_id]
  mul_mem' {f g} hf hg S hS := by
    have hmul : ((f * g : X ≃ₜ X) : X → X) = (f : X → X) ∘ (g : X → X) := rfl
    rw [hmul, image_comp]
    exact hf (g '' S) (hg S hS)
  inv_mem' {f} hf T hT := by
    have _ : Finite ↥P := hPfin.to_subtype
    let F : ↥P → ↥P := fun S ↦ ⟨f '' S.1, hf S.1 S.2⟩
    have hFinj : Injective F := fun S₁ S₂ hEq ↦
      Subtype.ext (f.injective.image_injective (congrArg Subtype.val hEq))
    obtain ⟨⟨S, hSP⟩, hST⟩ := Finite.surjective_of_injective hFinj ⟨T, hT⟩
    have hEq : f '' S = T := congrArg Subtype.val hST
    have hinv : (f⁻¹ : X ≃ₜ X) '' T = S := by
      rw [← hEq]
      ext x
      simp [Homeomorph.inv_def]
    rwa [hinv]

/-- Carrier unfolding of `Homeomorph.partitionStabilizer`. -/
theorem partitionStabilizer_def {X : Type u} [TopologicalSpace X]
    (P : Set (Set X)) (hPfin : P.Finite) :
    (partitionStabilizer P hPfin : Set (X ≃ₜ X)) = {f : X ≃ₜ X | ∀ S ∈ P, f '' S ∈ P} := by
  ext f
  rfl

/-- Membership characterization for `Homeomorph.partitionStabilizer`. -/
@[simp, grind =]
theorem mem_partitionStabilizer_iff {X : Type u} [TopologicalSpace X]
    {P : Set (Set X)} {hPfin : P.Finite} {f : X ≃ₜ X} :
    f ∈ partitionStabilizer P hPfin ↔ ∀ S ∈ P, f '' S ∈ P :=
  Iff.rfl

private lemma supportedSubgroup_le_partitionStabilizer {X : Type u} [TopologicalSpace X]
    {P : Set (Set X)} (hP : Setoid.IsPartition P) (hPfin : P.Finite)
    {S : Set X} (hSP : S ∈ P) :
    MulAction.supportedSubgroup (X ≃ₜ X) S ≤ partitionStabilizer P hPfin := by
  intro f hf
  rw [mem_partitionStabilizer_iff]
  intro T hTP
  by_cases hTS : T = S
  · subst hTS
    have himg : f '' T = T := MulAction.image_smul_eq_self_of_mem_supportedSubgroup hf
    rwa [himg]
  · have hdj : Disjoint T S := hP.pairwiseDisjoint hTP hSP hTS
    have hfix : ∀ x ∈ T, f x = x := fun x hxT ↦
      MulAction.mem_supportedSubgroup_iff.mp hf x (hdj.notMem_of_mem_left hxT)
    have himg : f '' T = T := by
      ext y
      exact ⟨by rintro ⟨x, hxT, rfl⟩; rwa [hfix x hxT], fun hyT ↦ ⟨y, hyT, hfix y hyT⟩⟩
    rwa [himg]

private lemma exists_split_of_notMem_partitionStabilizer {X : Type u} [TopologicalSpace X]
    {P : Set (Set X)} (hP : Setoid.IsPartition P) (hPfin : P.Finite)
    {h : X ≃ₜ X} (hh : h ∉ partitionStabilizer P hPfin) :
    ∃ S ∈ P, ∃ T₀ ∈ P, ∃ T₁ ∈ P, T₀ ≠ T₁ ∧ (h '' S ∩ T₀).Nonempty ∧ (h '' S ∩ T₁).Nonempty := by
  by_contra hnsplit
  push Not at hnsplit
  have hex_sub : ∀ S : ↥P, ∃ T : ↥P, h '' S.1 ⊆ T.1 := fun S ↦ by
    obtain ⟨x₀, hx₀⟩ : S.1.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ hP.1 (h0 ▸ S.2)
    obtain ⟨T₀, ⟨hT₀P, hhx₀⟩, _⟩ := hP.2 (h x₀)
    refine ⟨⟨T₀, hT₀P⟩, fun y hy ↦ ?_⟩
    obtain ⟨T₁, ⟨hT₁P, hyT₁⟩, _⟩ := hP.2 y
    by_cases hEq : T₀ = T₁
    · exact hEq ▸ hyT₁
    · have hemp := hnsplit S.1 S.2 T₀ hT₀P T₁ hT₁P hEq ⟨h x₀, mem_image_of_mem h hx₀, hhx₀⟩
      exact False.elim ((hemp ▸ ⟨hy, hyT₁⟩ : y ∈ (∅ : Set X)))
  choose ψ hψ using hex_sub
  have _ : Finite ↥P := hPfin.to_subtype
  have hsurj : Surjective ψ := fun B ↦ by
    obtain ⟨y, hyB⟩ : B.1.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ hP.1 (h0 ▸ B.2)
    obtain ⟨A, ⟨hAP, hxA⟩, _⟩ := hP.2 (h.symm y)
    have hyψ : y ∈ (ψ ⟨A, hAP⟩).1 := hψ ⟨A, hAP⟩ ⟨h.symm y, hxA, h.apply_symm_apply y⟩
    exact ⟨⟨A, hAP⟩, Subtype.ext (eq_of_mem_partition_of_inter hP (ψ ⟨A, hAP⟩).2 B.2 hyψ hyB)⟩
  have hinj : Injective ψ := Finite.injective_iff_surjective.mpr hsurj
  apply hh
  rw [mem_partitionStabilizer_iff]
  intro S hSP
  have hEq : h '' S = (ψ ⟨S, hSP⟩).1 := by
    refine Subset.antisymm (hψ ⟨S, hSP⟩) fun y hy ↦ ?_
    obtain ⟨S', ⟨hS'P, hxS'⟩, _⟩ := hP.2 (h.symm y)
    have hyψ' : y ∈ (ψ ⟨S', hS'P⟩).1 := hψ ⟨S', hS'P⟩ ⟨h.symm y, hxS', h.apply_symm_apply y⟩
    have hψEq : ψ ⟨S', hS'P⟩ = ψ ⟨S, hSP⟩ := Subtype.ext
      (eq_of_mem_partition_of_inter hP (ψ ⟨S', hS'P⟩).2 (ψ ⟨S, hSP⟩).2 hyψ' hy)
    have hSS' : S' = S := congrArg Subtype.val (hinj hψEq)
    exact ⟨h.symm y, hSS' ▸ hxS', h.apply_symm_apply y⟩
  rw [hEq]
  exact (ψ ⟨S, hSP⟩).2

/-- For every finite partition `P` of a topological space `X`, the subgroup
`Homeomorph.partitionStabilizer P hPfin` is closed in `Homeomorph.pointwiseTopology X`. -/
theorem isClosed_partitionStabilizer_pointwiseTopology {X : Type u} [TopologicalSpace X]
    {P : Set (Set X)} (hP : Setoid.IsPartition P) (hPfin : P.Finite) :
    @IsClosed (X ≃ₜ X) (Homeomorph.pointwiseTopology X)
      (Homeomorph.partitionStabilizer P hPfin : Set (X ≃ₜ X)) := by
  let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.pointwiseTopology X
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro h hh
  obtain ⟨S, hSP, T₀, hT₀P, T₁, hT₁P, hTne, ⟨_, ⟨x₀, hx₀S, rfl⟩, hx₀T₀⟩,
    ⟨_, ⟨x₁, hx₁S, rfl⟩, hx₁T₁⟩⟩ := exists_split_of_notMem_partitionStabilizer hP hPfin hh
  refine ⟨{g : X ≃ₜ X | g x₀ = h x₀} ∩ {g : X ≃ₜ X | g x₁ = h x₁}, ?_,
    (isOpen_pointwiseEq x₀ (h x₀)).inter (isOpen_pointwiseEq x₁ (h x₁)), rfl, rfl⟩
  rintro g ⟨hg₀, hg₁⟩ hgP
  have hgSP : g '' S ∈ P := mem_partitionStabilizer_iff.mp hgP S hSP
  have hEq₀ :=
    eq_of_mem_partition_of_inter hP hgSP hT₀P (mem_image_of_mem g hx₀S) (hg₀.symm ▸ hx₀T₀)
  have hEq₁ :=
    eq_of_mem_partition_of_inter hP hgSP hT₁P (mem_image_of_mem g hx₁S) (hg₁.symm ▸ hx₁T₁)
  exact hTne (hEq₀.symm.trans hEq₁)

end PartitionStabilizer

/-! ### 2. Maximality of Finite Clopen Partition Stabilizers on $\mathbb{Q}$ -/

section RatPartitionMaximality

private lemma isTopologicalMoiety_rat_of_mem_partition {P : Set (Set ℚ)}
    (hP : Setoid.IsPartition P) (hPfin : P.Finite) (hcard : 2 ≤ P.ncard)
    (hcl : ∀ S ∈ P, IsClopen S) {S : Set ℚ} (hSP : S ∈ P) :
    IsTopologicalMoiety S := by
  rw [Rat.isTopologicalMoiety_iff]
  have hne : S.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ hP.1 (h0 ▸ hSP)
  refine ⟨hcl S hSP, hne, fun huniv ↦ ?_⟩
  have hdiff : (P \ {S}).Nonempty := by
    rw [← Set.ncard_pos hPfin.sdiff]
    have hadd := Set.ncard_sdiff_singleton_add_one hSP hPfin
    omega
  obtain ⟨T, hTP, hTS⟩ := hdiff
  obtain ⟨q, hqT⟩ : T.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ hP.1 (h0 ▸ hTP)
  exact (hP.pairwiseDisjoint hTP hSP hTS).le_bot ⟨hqT, huniv ▸ mem_univ q⟩

private lemma exists_clopen_split_two_rat {U : Set ℚ} (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ U₀ U₁ : Set ℚ, Disjoint U₀ U₁ ∧ U₀ ∪ U₁ = U ∧
      IsClopen U₀ ∧ IsClopen U₁ ∧ U₀.Nonempty ∧ U₁.Nonempty := by
  obtain ⟨e⟩ := Rat.nonempty_homeomorph_of_isClopen hU hne
  have _ : IsHomeoclastic ↥U := e.symm.isHomeoclastic
  obtain ⟨M, hM⟩ := IsHomeoclastic.exists_isTopologicalMoiety (X := ↥U)
  let U₀ : Set ℚ := (↑) '' M
  let U₁ : Set ℚ := (↑) '' Mᶜ
  have hdj : Disjoint U₀ U₁ := by
    rw [disjoint_iff_inter_eq_empty]
    ext x
    simp only [U₀, U₁, mem_inter_iff, mem_image, mem_compl_iff, mem_empty_iff_false, iff_false,
      not_and]
    rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hb (Subtype.ext hab ▸ ha)
  have hunion : U₀ ∪ U₁ = U := by
    classical
    ext x
    refine ⟨by rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact a.2, fun hx ↦
      if hxM : (⟨x, hx⟩ : ↥U) ∈ M then Or.inl ⟨⟨x, hx⟩, hxM, rfl⟩
      else Or.inr ⟨⟨x, hx⟩, hxM, rfl⟩⟩
  have _ : Nonempty ↥U := hne.to_subtype
  exact ⟨U₀, U₁, hdj, hunion,
    ⟨hM.isClopen.1.trans hU.1, hM.isClopen.2.trans hU.2⟩,
    ⟨hM.compl.isClopen.1.trans hU.1, hM.compl.isClopen.2.trans hU.2⟩,
    hM.nonempty_of_nonempty.image _, hM.compl_nonempty_of_nonempty.image _⟩

private lemma isTopologicalMoiety_subspace_rat {W T : Set ℚ} (hWcl : IsClopen W)
    (eW : ↥W ≃ₜ ℚ) (hTW : T ⊆ W) (hTcl : IsClopen T) (hTne : T.Nonempty)
    (hWTne : (W \ T).Nonempty) :
    IsTopologicalMoiety ((↑) ⁻¹' T : Set ↥W) := by
  have himg₁ : ((↑) '' ((↑) ⁻¹' T : Set ↥W) : Set ℚ) = T := by
    rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hTW]
  have himg₂ : ((↑) '' (((↑) ⁻¹' T : Set ↥W)ᶜ) : Set ℚ) = W \ T := by
    ext x
    simp only [mem_image, mem_compl_iff, mem_preimage, Subtype.exists, mem_sdiff]
    exact ⟨fun ⟨_, hxW, hxT, hEq⟩ ↦ hEq ▸ ⟨hxW, hxT⟩, fun ⟨hxW, hxT⟩ ↦ ⟨x, hxW, hxT, rfl⟩⟩
  obtain ⟨e₁⟩ := Rat.nonempty_homeomorph_of_isClopen hTcl hTne
  obtain ⟨e₂⟩ := Rat.nonempty_homeomorph_of_isClopen (hWcl.diff hTcl) hWTne
  exact isTopologicalMoiety_iff.mpr ⟨hTcl.preimage continuous_subtype_val,
    ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      ((Homeomorph.setCongr himg₁).trans (e₁.trans eW.symm))⟩,
    ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      ((Homeomorph.setCongr himg₂).trans (e₂.trans eW.symm))⟩⟩

private lemma supportedSubgroup_rat_union_three {W A B C : Set ℚ}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hW : A ∪ B ∪ C = W)
    (hA : IsClopen A) (hB : IsClopen B) (hC : IsClopen C)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hCne : C.Nonempty) :
    MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) (A ∪ B) ⊔
      MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) (B ∪ C) =
    MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) W := by
  let L := MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) (A ∪ B) ⊔
    MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) (B ∪ C)
  have hAB_W : A ∪ B ⊆ W := hW ▸ subset_union_left
  have hBC_W : B ∪ C ⊆ W := by rw [← hW, union_assoc]; exact subset_union_right
  refine le_antisymm
    (sup_le (MulAction.supportedSubgroup_mono hAB_W) (MulAction.supportedSubgroup_mono hBC_W)) ?_
  have hAne_u : A ≠ _root_.Set.univ := fun hu ↦
    let ⟨x, hxB⟩ := hBne; hAB.le_bot ⟨hu ▸ mem_univ x, hxB⟩
  have hBne_u : B ≠ _root_.Set.univ := fun hu ↦
    let ⟨x, hxA⟩ := hAne; hAB.le_bot ⟨hxA, hu ▸ mem_univ x⟩
  have hCne_u : C ≠ _root_.Set.univ := fun hu ↦
    let ⟨x, hxA⟩ := hAne; hAC.le_bot ⟨hxA, hu ▸ mem_univ x⟩
  by_cases hWuniv : W = _root_.Set.univ
  · subst hWuniv
    have hAm : IsTopologicalMoiety A := Rat.isTopologicalMoiety_iff.mpr ⟨hA, hAne, hAne_u⟩
    have hBm : IsTopologicalMoiety B := Rat.isTopologicalMoiety_iff.mpr ⟨hB, hBne, hBne_u⟩
    have hCm : IsTopologicalMoiety C := Rat.isTopologicalMoiety_iff.mpr ⟨hC, hCne, hCne_u⟩
    change MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) _root_.Set.univ ≤ L
    rw [show L = ⊤ from
      (fullyEmulatesHomeo_self ℚ).supportedSubgroup_sup_eq_top hAB hAC hBC hW hAm hBm hCm]
    exact le_top
  · have hWcl : IsClopen W := hW ▸ (hA.union hB).union hC
    have hWm : IsTopologicalMoiety W :=
      Rat.isTopologicalMoiety_iff.mpr ⟨hWcl, hAne.mono (subset_union_left.trans hAB_W), hWuniv⟩
    let GW := MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) W
    have _ : IsHomeoclastic ↥W := hWm.isHomeoclastic
    have hGW : MulAction.FullyEmulatesHomeo GW ↥W :=
      (fullyEmulatesHomeo_self ℚ).supportedSubgroup hWm
    obtain ⟨eW⟩ := hWm.nonempty_homeomorph
    let A' : Set ↥W := (↑) ⁻¹' A
    let B' : Set ↥W := (↑) ⁻¹' B
    let C' : Set ↥W := (↑) ⁻¹' C
    have hA'm : IsTopologicalMoiety A' :=
      isTopologicalMoiety_subspace_rat hWcl eW (subset_union_left.trans hAB_W) hA hAne
        (let ⟨x, hxB⟩ := hBne; ⟨x, hAB_W (Or.inr hxB), hAB.notMem_of_mem_right hxB⟩)
    have hB'm : IsTopologicalMoiety B' :=
      isTopologicalMoiety_subspace_rat hWcl eW (subset_union_right.trans hAB_W) hB hBne
        (let ⟨x, hxA⟩ := hAne; ⟨x, hAB_W (Or.inl hxA), hAB.notMem_of_mem_left hxA⟩)
    have hC'm : IsTopologicalMoiety C' :=
      isTopologicalMoiety_subspace_rat hWcl eW (subset_union_right.trans hBC_W) hC hCne
        (let ⟨x, hxA⟩ := hAne; ⟨x, hAB_W (Or.inl hxA), hAC.notMem_of_mem_left hxA⟩)
    have hcov' : A' ∪ B' ∪ C' = _root_.Set.univ := by
      ext ⟨x, hxW⟩
      simpa [A', B', C', ← hW] using hxW
    have htop := hGW.supportedSubgroup_sup_eq_top (hAB.preimage Subtype.val)
      (hAC.preimage Subtype.val) (hBC.preimage Subtype.val) hcov' hA'm hB'm hC'm
    have hsub_le : ∀ {S : Set ℚ},
        MulAction.supportedSubgroup GW ((↑) ⁻¹' S : Set ↥W) ≤
          (MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) S).comap GW.subtype := by
      intro S k hk
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, MulAction.mem_supportedSubgroup_iff]
      intro x hxS
      by_cases hxW : x ∈ W
      · exact congrArg Subtype.val (MulAction.mem_supportedSubgroup_iff.mp hk ⟨x, hxW⟩ hxS)
      · exact MulAction.mem_supportedSubgroup_iff.mp k.2 x hxW
    have hL_comap : ⊤ ≤ L.comap GW.subtype := by
      rw [← htop]
      exact sup_le ((hsub_le (S := A ∪ B)).trans (Subgroup.comap_mono le_sup_left))
        ((hsub_le (S := B ∪ C)).trans (Subgroup.comap_mono le_sup_right))
    intro g hgW
    exact hL_comap (Subgroup.mem_top (⟨g, hgW⟩ : GW))

private lemma supportedSubgroup_rat_pair_le_of_bridge {S₀ S₁ Y : Set ℚ}
    (hdj : Disjoint S₀ S₁) (hS₀ : IsClopen S₀) (hS₁ : IsClopen S₁) (hY : IsClopen Y)
    (hYS : Y ⊆ S₀ ∪ S₁) (hY₀ne : (Y ∩ S₀).Nonempty) (hY₁ne : (Y ∩ S₁).Nonempty)
    {K : Subgroup (ℚ ≃ₜ ℚ)}
    (hK₀ : MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) S₀ ≤ K)
    (hK₁ : MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) S₁ ≤ K)
    (hKY : MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) Y ≤ K) :
    MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) (S₀ ∪ S₁) ≤ K := by
  let Y₀ := Y ∩ S₀
  let Y₁ := Y ∩ S₁
  let D₀ := S₀ \ Y₀
  let D₁ := S₁ \ Y₁
  have hY_eq : Y₀ ∪ Y₁ = Y := by
    rw [← inter_union_distrib_left, inter_eq_self_of_subset_left hYS]
  have hS₀_eq : D₀ ∪ Y₀ = S₀ := sdiff_union_of_subset inter_subset_right
  have hS₁_eq : Y₁ ∪ D₁ = S₁ := union_comm D₁ Y₁ ▸ sdiff_union_of_subset inter_subset_right
  have hY₀cl : IsClopen Y₀ := hY.inter hS₀
  have hY₁cl : IsClopen Y₁ := hY.inter hS₁
  have hS₀ne : S₀.Nonempty := hY₀ne.mono inter_subset_right
  have hS₁ne : S₁.Nonempty := hY₁ne.mono inter_subset_right
  rcases D₁.eq_empty_or_nonempty with hD₁emp | hD₁ne
  · have hY₁_eq_S₁ : Y₁ = S₁ := by rw [← hS₁_eq, hD₁emp, union_empty]
    rcases D₀.eq_empty_or_nonempty with hD₀emp | hD₀ne
    · have hY₀_eq_S₀ : Y₀ = S₀ := by rw [← hS₀_eq, hD₀emp, empty_union]
      have hY_all : Y = S₀ ∪ S₁ := by rw [← hY_eq, hY₀_eq_S₀, hY₁_eq_S₁]
      exact hY_all ▸ hKY
    · have hcov : D₀ ∪ Y₀ ∪ S₁ = S₀ ∪ S₁ := by rw [hS₀_eq]
      have hY_eq' : Y₀ ∪ S₁ = Y := by rw [← hY₁_eq_S₁, hY_eq]
      rw [← supportedSubgroup_rat_union_three disjoint_sdiff_self_left
        (hdj.mono_left sdiff_subset) (hdj.mono_left inter_subset_right) hcov
        (hS₀.diff hY₀cl) hY₀cl hS₁ hD₀ne hY₀ne hS₁ne, hS₀_eq, hY_eq']
      exact sup_le hK₀ hKY
  · have hS₀Y₁_le : MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) (S₀ ∪ Y₁) ≤ K := by
      rcases D₀.eq_empty_or_nonempty with hD₀emp | hD₀ne
      · have hY₀_eq_S₀ : Y₀ = S₀ := by rw [← hS₀_eq, hD₀emp, empty_union]
        have hEq : S₀ ∪ Y₁ = Y := by rw [← hY₀_eq_S₀, hY_eq]
        exact hEq ▸ hKY
      · have hcov : D₀ ∪ Y₀ ∪ Y₁ = S₀ ∪ Y₁ := by rw [hS₀_eq]
        rw [← supportedSubgroup_rat_union_three disjoint_sdiff_self_left
          (hdj.mono sdiff_subset inter_subset_right)
          (hdj.mono inter_subset_right inter_subset_right)
          hcov (hS₀.diff hY₀cl) hY₀cl hY₁cl hD₀ne hY₀ne hY₁ne, hS₀_eq, hY_eq]
        exact sup_le hK₀ hKY
    have hcov : S₀ ∪ Y₁ ∪ D₁ = S₀ ∪ S₁ := by rw [union_assoc, hS₁_eq]
    rw [← supportedSubgroup_rat_union_three (hdj.mono_right inter_subset_right)
      (hdj.mono_right sdiff_subset) disjoint_sdiff_self_right hcov
      hS₀ hY₁cl (hS₁.diff hY₁cl) hS₀ne hY₁ne hD₁ne, hS₁_eq]
    exact sup_le hS₀Y₁_le hK₁

private lemma eq_top_of_fin_cover_pairs {n : ℕ} (hn : 2 ≤ n) {B : Fin n → Set ℚ}
    (hBdj : Pairwise (Disjoint on B)) (hcl : ∀ i, IsClopen (B i)) (hne : ∀ i, (B i).Nonempty)
    (hcov : (⋃ i, B i) = _root_.Set.univ) {K : Subgroup (ℚ ≃ₜ ℚ)}
    (hpair : ∀ i j : Fin n, i ≠ j → MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) (B i ∪ B j) ≤ K) :
    K = ⊤ := by
  let U : ℕ → Set ℚ := fun m ↦ ⋃ (i : Fin n) (_ : i.1 ≤ m), B i
  have hU_le : ∀ m : ℕ, 1 ≤ m → m < n → MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) (U m) ≤ K := by
    intro m hm₁
    induction m, hm₁ using Nat.le_induction with
    | base =>
      intro h1n
      have h0n : 0 < n := by omega
      have hU1 : U 1 = B ⟨0, h0n⟩ ∪ B ⟨1, h1n⟩ := by
        ext q
        simp only [U, mem_iUnion, mem_union, exists_prop]
        refine ⟨fun ⟨i, hi, hq⟩ ↦ ?_, fun hq ↦ ?_⟩
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with hi0 | hi1
          · have hEq : i = ⟨0, h0n⟩ := Fin.ext hi0; exact Or.inl (hEq ▸ hq)
          · have hEq : i = ⟨1, h1n⟩ := Fin.ext hi1; exact Or.inr (hEq ▸ hq)
        · exact hq.elim (fun h₀ ↦ ⟨⟨0, h0n⟩, Nat.zero_le 1, h₀⟩)
            (fun h₁ ↦ ⟨⟨1, h1n⟩, le_rfl, h₁⟩)
      rw [hU1]
      exact hpair ⟨0, h0n⟩ ⟨1, h1n⟩ fun hEq ↦ (by omega : (0 : ℕ) ≠ 1) (congrArg Fin.val hEq)
    | succ m hm ih =>
      intro hmn
      have hmn₀ : m < n := by omega
      have h0n : 0 < n := by omega
      let A' : Set ℚ := ⋃ j : {j : Fin n // j.1 < m}, B j.1
      let B' : Set ℚ := B ⟨m, hmn₀⟩
      let C' : Set ℚ := B ⟨m + 1, hmn⟩
      have hA'B' : Disjoint A' B' := by
        rw [Set.disjoint_left]
        intro q hqA hqB
        obtain ⟨⟨i, hi⟩, hqi⟩ := mem_iUnion.mp hqA
        exact (hBdj (fun hEq : i = ⟨m, hmn₀⟩ ↦ by
          have hv : i.1 = m := congrArg Fin.val hEq; omega)).le_bot ⟨hqi, hqB⟩
      have hA'C' : Disjoint A' C' := by
        rw [Set.disjoint_left]
        intro q hqA hqC
        obtain ⟨⟨i, hi⟩, hqi⟩ := mem_iUnion.mp hqA
        exact (hBdj (fun hEq : i = ⟨m + 1, hmn⟩ ↦ by
          have hv : i.1 = m + 1 := congrArg Fin.val hEq; omega)).le_bot ⟨hqi, hqC⟩
      have hB'C' : Disjoint B' C' :=
        hBdj fun hEq ↦ (by omega : m ≠ m + 1) (congrArg Fin.val hEq)
      have hAB_Um : A' ∪ B' = U m := by
        ext q
        simp only [A', B', U, mem_union, mem_iUnion, Subtype.exists, exists_prop]
        refine ⟨fun hq ↦ ?_, fun ⟨i, hi, hqi⟩ ↦ ?_⟩
        · exact hq.elim (fun ⟨i, hi, hqi⟩ ↦ ⟨i, hi.le, hqi⟩) fun hqm ↦ ⟨⟨m, hmn₀⟩, le_rfl, hqm⟩
        · rcases lt_or_eq_of_le hi with hlt | heq
          · exact Or.inl ⟨i, hlt, hqi⟩
          · have hEq : i = ⟨m, hmn₀⟩ := Fin.ext heq; exact Or.inr (hEq ▸ hqi)
      have hcov_Um1 : A' ∪ B' ∪ C' = U (m + 1) := by
        rw [hAB_Um]
        ext q
        simp only [U, C', mem_union, mem_iUnion, exists_prop]
        refine ⟨fun hq ↦ ?_, fun ⟨i, hi, hqi⟩ ↦ ?_⟩
        · exact hq.elim (fun ⟨i, hi, hqi⟩ ↦ ⟨i, by omega, hqi⟩)
            fun hqm1 ↦ ⟨⟨m + 1, hmn⟩, le_rfl, hqm1⟩
        · rcases Nat.of_le_succ hi with hle | heq
          · exact Or.inl ⟨i, hle, hqi⟩
          · have hEq : i = ⟨m + 1, hmn⟩ := Fin.ext heq; exact Or.inr (hEq ▸ hqi)
      have hA'cl : IsClopen A' := isClopen_iUnion_of_finite fun j ↦ hcl j.1
      have hA'ne : A'.Nonempty :=
        (hne ⟨0, h0n⟩).mono (subset_iUnion (fun j : {j : Fin n // j.1 < m} ↦ B j.1)
          ⟨⟨0, h0n⟩, by change 0 < m; omega⟩)
      have hBC_le : MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) (B' ∪ C') ≤ K :=
        hpair ⟨m, hmn₀⟩ ⟨m + 1, hmn⟩ fun hEq ↦ (by omega : m ≠ m + 1) (congrArg Fin.val hEq)
      rw [← supportedSubgroup_rat_union_three hA'B' hA'C' hB'C' hcov_Um1
        hA'cl (hcl _) (hcl _) hA'ne (hne _) (hne _), hAB_Um]
      exact sup_le (ih hmn₀) hBC_le
  have hUn1 : U (n - 1) = _root_.Set.univ := by
    rw [← hcov]
    ext q
    simp only [U, mem_iUnion, exists_prop]
    exact ⟨fun ⟨i, _, hqi⟩ ↦ ⟨i, hqi⟩, fun ⟨i, hqi⟩ ↦ ⟨i, by have := i.2; omega, hqi⟩⟩
  have htop_supp : MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) (_root_.Set.univ : Set ℚ) = ⊤ := by
    ext f; simp [MulAction.mem_supportedSubgroup_iff]
  have hle := hU_le (n - 1) (by omega) (by omega)
  rw [hUn1, htop_supp] at hle
  exact top_unique hle

/-- For every finite clopen partition `P` of `ℚ` into at least `2` blocks, the setwise stabilizer
`Homeomorph.partitionStabilizer P hPfin` is a maximal subgroup of `ℚ ≃ₜ ℚ`. -/
theorem isCoatom_partitionStabilizer_rat {P : Set (Set ℚ)} (hP : Setoid.IsPartition P)
    (hPfin : P.Finite) (hcard : 2 ≤ P.ncard) (hcl : ∀ S ∈ P, IsClopen S) :
    IsCoatom (Homeomorph.partitionStabilizer P hPfin) := by
  have hPM : ∀ S ∈ P, IsTopologicalMoiety S :=
    fun S hSP ↦ isTopologicalMoiety_rat_of_mem_partition hP hPfin hcard hcl hSP
  have _ : Finite ↥P := hPfin.to_subtype
  let _ : Fintype ↥P := Fintype.ofFinite ↥P
  have hn : 2 ≤ Fintype.card ↥P := by rwa [Set.fintypeCard_eq_ncard]
  let eP : Fin (Fintype.card ↥P) ≃ ↥P := (Fintype.equivFin ↥P).symm
  refine ⟨?_, fun K hK ↦ ?_⟩
  · intro htop
    let B₀ : Set ℚ := (eP ⟨0, by omega⟩).1
    let B₁ : Set ℚ := (eP ⟨1, by omega⟩).1
    have hB₀P : B₀ ∈ P := (eP ⟨0, by omega⟩).2
    have hB₁P : B₁ ∈ P := (eP ⟨1, by omega⟩).2
    have hBne : B₀ ≠ B₁ := fun hEq ↦
      (by omega : (0 : ℕ) ≠ 1) (congrArg Fin.val (eP.injective (Subtype.ext hEq)))
    obtain ⟨A₀, A₁, hdjA, hAunion, hA₀cl, _, hA₀ne, hA₁ne⟩ :=
      exists_clopen_split_two_rat (hcl B₀ hB₀P) (hPM B₀ hB₀P).nonempty_of_nonempty
    let U : Set ℚ := A₀ ∪ B₁
    have hUm : IsTopologicalMoiety U := by
      rw [Rat.isTopologicalMoiety_iff]
      refine ⟨hA₀cl.union (hcl B₁ hB₁P),
        (hPM B₁ hB₁P).nonempty_of_nonempty.mono subset_union_right, fun huniv ↦ ?_⟩
      obtain ⟨q, hqA₁⟩ := hA₁ne
      have hqU : q ∈ A₀ ∪ B₁ := by change q ∈ U; rw [huniv]; exact mem_univ q
      exact hqU.elim (fun hqA₀ ↦ hdjA.le_bot ⟨hqA₀, hqA₁⟩) fun hqB₁ ↦
        (hP.pairwiseDisjoint hB₀P hB₁P hBne).le_bot ⟨hAunion ▸ Or.inr hqA₁, hqB₁⟩
    obtain ⟨g, hg⟩ := (emulatesHomeo_self ℚ).exists_image_smul_eq (hPM B₀ hB₀P) hUm
    have hg_img : g '' B₀ = U := hg
    have hg_mem : g ∈ partitionStabilizer P hPfin := htop ▸ Subgroup.mem_top g
    have hUP : U ∈ P := hg_img ▸ mem_partitionStabilizer_iff.mp hg_mem B₀ hB₀P
    obtain ⟨q₀, hq₀⟩ := hA₀ne
    obtain ⟨q₁, hq₁⟩ := (hPM B₁ hB₁P).nonempty_of_nonempty
    have hUB₀ := eq_of_mem_partition_of_inter hP hUP hB₀P (Or.inl hq₀) (hAunion ▸ Or.inl hq₀)
    have hUB₁ := eq_of_mem_partition_of_inter hP hUP hB₁P (Or.inr hq₁) hq₁
    exact hBne (hUB₀.symm.trans hUB₁)
  · obtain ⟨h, hhK, hhnot⟩ := IsConcreteLE.exists_of_lt hK
    obtain ⟨S, hSP, S₀, hS₀P, S₁, hS₁P, hS₀₁ne, hY₀ne, hY₁ne⟩ :=
      exists_split_of_notMem_partitionStabilizer hP hPfin hhnot
    have hsupp_le_K : ∀ T ∈ P, MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) T ≤ K :=
      fun T hTP ↦ (supportedSubgroup_le_partitionStabilizer hP hPfin hTP).trans hK.le
    let Y : Set ℚ := h '' S ∩ (S₀ ∪ S₁)
    have hhScl : IsClopen (h '' S) :=
      ⟨h.isClosed_image.mpr (hcl S hSP).1, h.isOpen_image.mpr (hcl S hSP).2⟩
    have hYcl : IsClopen Y := hhScl.inter ((hcl S₀ hS₀P).union (hcl S₁ hS₁P))
    have hhS_le_K : MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) (h '' S) ≤ K := by
      change MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) ((h • ·) '' S) ≤ K
      rw [← MulAction.supportedSubgroup_map_conj h S, Subgroup.map_le_iff_le_comap]
      intro f hf
      exact K.mul_mem (K.mul_mem hhK (hsupp_le_K S hSP hf)) (K.inv_mem hhK)
    have hY_le_K : MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) Y ≤ K :=
      (MulAction.supportedSubgroup_mono inter_subset_left).trans hhS_le_K
    have hS₀₁_le_K : MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) (S₀ ∪ S₁) ≤ K :=
      supportedSubgroup_rat_pair_le_of_bridge (hP.pairwiseDisjoint hS₀P hS₁P hS₀₁ne)
        (hcl S₀ hS₀P) (hcl S₁ hS₁P) hYcl inter_subset_right
        (hY₀ne.mono fun _ (hx : _ ∈ h '' S ∩ S₀) ↦ ⟨⟨hx.1, Or.inl hx.2⟩, hx.2⟩)
        (hY₁ne.mono fun _ (hx : _ ∈ h '' S ∩ S₁) ↦ ⟨⟨hx.1, Or.inr hx.2⟩, hx.2⟩)
        (hsupp_le_K S₀ hS₀P) (hsupp_le_K S₁ hS₁P) hY_le_K
    have hpair_le_K : ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
        MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) (A ∪ B) ≤ K := by
      intro A hAP B hBP hAB
      have h2 := (Equiv.Perm.isHighlyTransitive_def (⊤ : Subgroup (Equiv.Perm ↥P))).mp
        Equiv.Perm.isHighlyTransitive_top 2
      obtain ⟨φ, _, hφ⟩ := (Equiv.Perm.isNTransitive_def _ 2).mp h2
        ![⟨S₀, hS₀P⟩, ⟨S₁, hS₁P⟩] ![⟨A, hAP⟩, ⟨B, hBP⟩]
        (injective_pair_fin2 fun hEq ↦ hS₀₁ne (congrArg Subtype.val hEq))
        (injective_pair_fin2 fun hEq ↦ hAB (congrArg Subtype.val hEq))
      obtain ⟨g, hg⟩ := emulatesHomeo_self ℚ P P hP hP hPfin hPfin rfl hPM hPM φ
      have hgK : g ∈ K := hK.le <| mem_partitionStabilizer_iff.mpr fun T hTP ↦ by
        have hT : g '' T = (φ ⟨T, hTP⟩).1 := hg ⟨T, hTP⟩
        exact hT ▸ (φ ⟨T, hTP⟩).2
      have hgS₀ : (g • ·) '' S₀ = A :=
        (hg ⟨S₀, hS₀P⟩).trans (congrArg Subtype.val (hφ 0))
      have hgS₁ : (g • ·) '' S₁ = B :=
        (hg ⟨S₁, hS₁P⟩).trans (congrArg Subtype.val (hφ 1))
      have hgUnion : (g • ·) '' (S₀ ∪ S₁) = A ∪ B := by rw [image_union, hgS₀, hgS₁]
      rw [← MulAction.supportedSubgroup_conj hgUnion, Subgroup.map_le_iff_le_comap]
      intro f hf
      exact K.mul_mem (K.mul_mem hgK (hS₀₁_le_K hf)) (K.inv_mem hgK)
    refine eq_top_of_fin_cover_pairs hn
      (fun i j hij ↦ hP.pairwiseDisjoint (eP i).2 (eP j).2
        fun hEq ↦ hij (eP.injective (Subtype.ext hEq)))
      (fun i ↦ hcl (eP i).1 (eP i).2)
      (fun i ↦ (hPM (eP i).1 (eP i).2).nonempty_of_nonempty)
      ?_ (fun i j hij ↦ hpair_le_K (eP i).1 (eP i).2 (eP j).1 (eP j).2
        fun hEq ↦ hij (eP.injective (Subtype.ext hEq)))
    ext q
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨T, ⟨hTP, hqT⟩, _⟩ := hP.2 q
    obtain ⟨i, hi⟩ := eP.surjective ⟨T, hTP⟩
    exact ⟨i, congrArg Subtype.val hi ▸ hqT⟩

/-- For every finite clopen partition `P` of `ℚ` into at least `2` blocks, the subgroup
`Homeomorph.partitionStabilizer P hPfin` is both maximal and closed in
`Homeomorph.pointwiseTopology ℚ`. -/
theorem isCoatom_and_isClosed_partitionStabilizer_rat {P : Set (Set ℚ)}
    (hP : Setoid.IsPartition P) (hPfin : P.Finite) (hcard : 2 ≤ P.ncard)
    (hcl : ∀ S ∈ P, IsClopen S) :
    IsCoatom (Homeomorph.partitionStabilizer P hPfin) ∧
      @IsClosed (ℚ ≃ₜ ℚ) (Homeomorph.pointwiseTopology ℚ)
        (Homeomorph.partitionStabilizer P hPfin : Set (ℚ ≃ₜ ℚ)) :=
  ⟨isCoatom_partitionStabilizer_rat hP hPfin hcard hcl,
    isClosed_partitionStabilizer_pointwiseTopology hP hPfin⟩

private lemma isPartition_and_ncard_of_fin_cover {n : ℕ} {S : Fin n → Set ℚ}
    (hdj : Pairwise (Disjoint on S)) (hne : ∀ i, (S i).Nonempty)
    (hcov : (⋃ i, S i) = _root_.Set.univ) :
    Setoid.IsPartition (Set.range S) ∧ (Set.range S).ncard = n := by
  have hinj : Injective S := fun i j hij ↦ by
    by_contra hne_ij
    exact (hne i).ne_empty ((hdj hne_ij).eq_bot_of_le hij.le)
  refine ⟨Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne'
    exact hdj fun hij ↦ hne' (congrArg S hij)
  · intro q
    obtain ⟨i, hqi⟩ := mem_iUnion.mp (hcov ▸ mem_univ q)
    exact ⟨S i, ⟨i, rfl⟩, hqi⟩
  · rintro ⟨i, hi⟩
    exact (hne i).ne_empty hi
  · rw [Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Indexed `Fin n` form of maximality: if `2 ≤ n` and `S : Fin n → Set ℚ` is a pairwise disjoint
family of nonempty clopen sets covering `ℚ` with `P = Set.range S`, then
`Homeomorph.partitionStabilizer P hPfin` is a maximal subgroup of `ℚ ≃ₜ ℚ`. -/
theorem isCoatom_partitionStabilizer_rat_of_eq_range {n : ℕ} (hn : 2 ≤ n) {S : Fin n → Set ℚ}
    (hdj : Pairwise (Disjoint on S)) (hne : ∀ i, (S i).Nonempty) (hcl : ∀ i, IsClopen (S i))
    (hcov : (⋃ i, S i) = _root_.Set.univ) {P : Set (Set ℚ)} (hP : P = Set.range S)
    (hPfin : P.Finite) :
    IsCoatom (Homeomorph.partitionStabilizer P hPfin) := by
  subst hP
  obtain ⟨hPart, hncard⟩ := isPartition_and_ncard_of_fin_cover hdj hne hcov
  exact isCoatom_partitionStabilizer_rat hPart hPfin (by omega)
    (by rintro _ ⟨i, rfl⟩; exact hcl i)

/-- Indexed `Fin n` form of closed maximality: if `2 ≤ n` and `S : Fin n → Set ℚ` is a pairwise
disjoint family of nonempty clopen sets covering `ℚ` with `P = Set.range S`, then
`Homeomorph.partitionStabilizer P hPfin` is both maximal and closed in
`Homeomorph.pointwiseTopology ℚ`. -/
theorem isCoatom_and_isClosed_partitionStabilizer_rat_of_eq_range {n : ℕ} (hn : 2 ≤ n)
    {S : Fin n → Set ℚ} (hdj : Pairwise (Disjoint on S)) (hne : ∀ i, (S i).Nonempty)
    (hcl : ∀ i, IsClopen (S i)) (hcov : (⋃ i, S i) = _root_.Set.univ)
    {P : Set (Set ℚ)} (hP : P = Set.range S) (hPfin : P.Finite) :
    IsCoatom (Homeomorph.partitionStabilizer P hPfin) ∧
      @IsClosed (ℚ ≃ₜ ℚ) (Homeomorph.pointwiseTopology ℚ)
        (Homeomorph.partitionStabilizer P hPfin : Set (ℚ ≃ₜ ℚ)) := by
  subst hP
  obtain ⟨hPart, hncard⟩ := isPartition_and_ncard_of_fin_cover hdj hne hcov
  exact isCoatom_and_isClosed_partitionStabilizer_rat hPart hPfin (by omega)
    (by rintro _ ⟨i, rfl⟩; exact hcl i)

/-- Direct `Set.range` specialization of closed maximality for a `Fin n`-indexed clopen partition
of `ℚ` with `2 ≤ n`. -/
theorem isCoatom_and_isClosed_partitionStabilizer_rat_range {n : ℕ} (hn : 2 ≤ n)
    {S : Fin n → Set ℚ} (hdj : Pairwise (Disjoint on S)) (hne : ∀ i, (S i).Nonempty)
    (hcl : ∀ i, IsClopen (S i)) (hcov : (⋃ i, S i) = _root_.Set.univ) :
    IsCoatom (Homeomorph.partitionStabilizer (Set.range S) (Set.finite_range S)) ∧
      @IsClosed (ℚ ≃ₜ ℚ) (Homeomorph.pointwiseTopology ℚ)
        (Homeomorph.partitionStabilizer (Set.range S) (Set.finite_range S) : Set (ℚ ≃ₜ ℚ)) :=
  isCoatom_and_isClosed_partitionStabilizer_rat_of_eq_range hn hdj hne hcl hcov rfl
    (Set.finite_range S)

private lemma partitionStabilizer_rat_not_le_of_split {P₁ P₂ : Set (Set ℚ)}
    (hP₁ : Setoid.IsPartition P₁) (hP₂ : Setoid.IsPartition P₂)
    (hP₁fin : P₁.Finite) (hP₂fin : P₂.Finite)
    (hcl₁ : ∀ S ∈ P₁, IsClopen S) (hcl₂ : ∀ S ∈ P₂, IsClopen S)
    {A B₀ B₁ : Set ℚ} (hAP₁ : A ∈ P₁) (hB₀P₂ : B₀ ∈ P₂) (hB₁P₂ : B₁ ∈ P₂)
    (hBne : B₀ ≠ B₁) (hne₀ : (A ∩ B₀).Nonempty) (hne₁ : (A ∩ B₁).Nonempty) :
    ¬ partitionStabilizer P₁ hP₁fin ≤ partitionStabilizer P₂ hP₂fin := by
  intro hle
  obtain ⟨C₀, C₁, hdjC, hCunion, hC₀cl, _, hC₀ne, hC₁ne⟩ :=
    exists_clopen_split_two_rat ((hcl₁ A hAP₁).inter (hcl₂ B₀ hB₀P₂)) hne₀
  have hC₀_AB₀ : C₀ ⊆ A ∩ B₀ := hCunion ▸ subset_union_left
  have hC₁_AB₀ : C₁ ⊆ A ∩ B₀ := hCunion ▸ subset_union_right
  have hAB₁cl : IsClopen (A ∩ B₁) := (hcl₁ A hAP₁).inter (hcl₂ B₁ hB₁P₂)
  have hdj_swap : Disjoint C₀ (A ∩ B₁) :=
    (hP₂.pairwiseDisjoint hB₀P₂ hB₁P₂ hBne).mono
      (hC₀_AB₀.trans inter_subset_right) inter_subset_right
  let W : Set ℚ := C₀ ∪ (A ∩ B₁)
  have hWA : W ⊆ A := union_subset (hC₀_AB₀.trans inter_subset_left) inter_subset_left
  have hWcl : IsClopen W := hC₀cl.union hAB₁cl
  obtain ⟨z₁, hz₁⟩ := hC₁ne
  have hz₁W : z₁ ∉ W := fun hz ↦
    hz.elim (fun h₀ ↦ hdjC.le_bot ⟨h₀, hz₁⟩)
      fun h₁ ↦ (hP₂.pairwiseDisjoint hB₀P₂ hB₁P₂ hBne).le_bot ⟨(hC₁_AB₀ hz₁).2, h₁.2⟩
  have hWm : IsTopologicalMoiety W :=
    Rat.isTopologicalMoiety_iff.mpr ⟨hWcl, hC₀ne.mono subset_union_left,
      fun hu ↦ hz₁W (hu ▸ mem_univ z₁)⟩
  obtain ⟨eW⟩ := hWm.nonempty_homeomorph
  have hW_diff_C₀ : W \ C₀ = A ∩ B₁ := union_sdiff_cancel_left hdj_swap.inter_eq.le
  have hC₀'m : IsTopologicalMoiety ((↑) ⁻¹' C₀ : Set ↥W) :=
    isTopologicalMoiety_subspace_rat hWcl eW subset_union_left hC₀cl hC₀ne (hW_diff_C₀ ▸ hne₁)
  let GW := MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) W
  obtain ⟨f, hf⟩ :=
    ((fullyEmulatesHomeo_self ℚ).supportedSubgroup hWm).emulatesHomeo.exists_image_smul_eq
      hC₀'m hC₀'m.compl
  have hf_img : (f.1 : ℚ ≃ₜ ℚ) '' C₀ = A ∩ B₁ := by
    have himg := congrArg (Set.image (Subtype.val : ↥W → ℚ)) hf
    rw [MulAction.image_coe_smul_supportedSubgroup, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right subset_union_left] at himg
    have hcompl_img : ((↑) '' (((↑) ⁻¹' C₀ : Set ↥W)ᶜ) : Set ℚ) = A ∩ B₁ := by
      rw [← hW_diff_C₀]
      ext x
      simp only [mem_image, mem_compl_iff, mem_preimage, Subtype.exists, mem_sdiff]
      exact ⟨fun ⟨_, hxW, hxC, hEq⟩ ↦ hEq ▸ ⟨hxW, hxC⟩, fun ⟨hxW, hxC⟩ ↦ ⟨x, hxW, hxC, rfl⟩⟩
    exact himg.trans hcompl_img
  have hfA : f.1 ∈ MulAction.supportedSubgroup (ℚ ≃ₜ ℚ) A :=
    MulAction.supportedSubgroup_mono hWA f.2
  have hfB₀P₂ : (f.1 : ℚ ≃ₜ ℚ) '' B₀ ∈ P₂ :=
    mem_partitionStabilizer_iff.mp
      (hle (supportedSubgroup_le_partitionStabilizer hP₁ hP₁fin hAP₁ hfA)) B₀ hB₀P₂
  have hz₁_in : z₁ ∈ (f.1 : ℚ ≃ₜ ℚ) '' B₀ ∩ B₀ :=
    ⟨⟨z₁, (hC₁_AB₀ hz₁).2, MulAction.mem_supportedSubgroup_iff.mp f.2 z₁ hz₁W⟩, (hC₁_AB₀ hz₁).2⟩
  obtain ⟨z₂, hz₂⟩ := hne₁
  have hz₂_in : z₂ ∈ (f.1 : ℚ ≃ₜ ℚ) '' B₀ ∩ B₁ :=
    ⟨image_mono (hC₀_AB₀.trans inter_subset_right) (hf_img.symm ▸ hz₂), hz₂.2⟩
  have hEq₀ := eq_of_mem_partition_of_inter hP₂ hfB₀P₂ hB₀P₂ hz₁_in.1 hz₁_in.2
  have hEq₁ := eq_of_mem_partition_of_inter hP₂ hfB₀P₂ hB₁P₂ hz₂_in.1 hz₂_in.2
  exact hBne (hEq₀.symm.trans hEq₁)

/-- Distinct finite clopen partitions of `ℚ` have distinct setwise stabilizer subgroups in
`ℚ ≃ₜ ℚ`. -/
theorem eq_of_partitionStabilizer_rat_eq {P₁ P₂ : Set (Set ℚ)}
    (hP₁ : Setoid.IsPartition P₁) (hP₂ : Setoid.IsPartition P₂)
    (hP₁fin : P₁.Finite) (hP₂fin : P₂.Finite)
    (hcl₁ : ∀ S ∈ P₁, IsClopen S) (hcl₂ : ∀ S ∈ P₂, IsClopen S)
    (hEq : Homeomorph.partitionStabilizer P₁ hP₁fin = Homeomorph.partitionStabilizer P₂ hP₂fin) :
    P₁ = P₂ := by
  have href : ∀ {Q₁ Q₂ : Set (Set ℚ)} (hQ₁ : Setoid.IsPartition Q₁) (hQ₂ : Setoid.IsPartition Q₂)
      (hQ₁fin : Q₁.Finite) (hQ₂fin : Q₂.Finite)
      (_ : ∀ S ∈ Q₁, IsClopen S) (_ : ∀ S ∈ Q₂, IsClopen S),
      partitionStabilizer Q₁ hQ₁fin ≤ partitionStabilizer Q₂ hQ₂fin →
      ∀ A ∈ Q₁, ∃ B ∈ Q₂, A ⊆ B := by
    intro Q₁ Q₂ hQ₁ hQ₂ hQ₁fin hQ₂fin hclQ₁ hclQ₂ hle A hAQ₁
    obtain ⟨x₀, hx₀A⟩ : A.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ hQ₁.1 (h0 ▸ hAQ₁)
    obtain ⟨B₀, ⟨hB₀Q₂, hx₀B₀⟩, _⟩ := hQ₂.2 x₀
    refine ⟨B₀, hB₀Q₂, fun y hyA ↦ ?_⟩
    obtain ⟨B₁, ⟨hB₁Q₂, hyB₁⟩, _⟩ := hQ₂.2 y
    by_cases hBB : B₀ = B₁
    · exact hBB ▸ hyB₁
    · exact False.elim (partitionStabilizer_rat_not_le_of_split hQ₁ hQ₂ hQ₁fin hQ₂fin
        hclQ₁ hclQ₂ hAQ₁ hB₀Q₂ hB₁Q₂ hBB ⟨x₀, hx₀A, hx₀B₀⟩ ⟨y, hyA, hyB₁⟩ hle)
  have hsub : ∀ {Q₁ Q₂ : Set (Set ℚ)} (hQ₁ : Setoid.IsPartition Q₁) (hQ₂ : Setoid.IsPartition Q₂)
      (hQ₁fin : Q₁.Finite) (hQ₂fin : Q₂.Finite),
      (∀ S ∈ Q₁, IsClopen S) → (∀ S ∈ Q₂, IsClopen S) →
      partitionStabilizer Q₁ hQ₁fin = partitionStabilizer Q₂ hQ₂fin → Q₁ ⊆ Q₂ := by
    intro Q₁ Q₂ hQ₁ hQ₂ hQ₁fin hQ₂fin hclQ₁ hclQ₂ hStab A hA₁
    obtain ⟨B, hB₂, hAB⟩ := href hQ₁ hQ₂ hQ₁fin hQ₂fin hclQ₁ hclQ₂ hStab.le A hA₁
    obtain ⟨A', hA'₁, hBA'⟩ := href hQ₂ hQ₁ hQ₂fin hQ₁fin hclQ₂ hclQ₁ hStab.ge B hB₂
    obtain ⟨x, hxA⟩ : A.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ hQ₁.1 (h0 ▸ hA₁)
    have hAA' := eq_of_mem_partition_of_inter hQ₁ hA₁ hA'₁ hxA (hBA' (hAB hxA))
    exact Subset.antisymm hAB (hAA' ▸ hBA') ▸ hB₂
  exact Subset.antisymm (hsub hP₁ hP₂ hP₁fin hP₂fin hcl₁ hcl₂ hEq)
    (hsub hP₂ hP₁ hP₂fin hP₁fin hcl₂ hcl₁ hEq.symm)

/-- Two finite clopen partitions of `ℚ` have equal setwise stabilizer subgroups in `ℚ ≃ₜ ℚ` if
and only if the partitions are equal. -/
theorem partitionStabilizer_rat_eq_iff {P₁ P₂ : Set (Set ℚ)}
    (hP₁ : Setoid.IsPartition P₁) (hP₂ : Setoid.IsPartition P₂)
    (hP₁fin : P₁.Finite) (hP₂fin : P₂.Finite)
    (hcl₁ : ∀ S ∈ P₁, IsClopen S) (hcl₂ : ∀ S ∈ P₂, IsClopen S) :
    Homeomorph.partitionStabilizer P₁ hP₁fin = Homeomorph.partitionStabilizer P₂ hP₂fin ↔
      P₁ = P₂ :=
  ⟨eq_of_partitionStabilizer_rat_eq hP₁ hP₂ hP₁fin hP₂fin hcl₁ hcl₂,
    fun h ↦ by subst h; rfl⟩

end RatPartitionMaximality

/-! ### 3. High Transitivity of Homeomorphism Groups on Rationals and Baire Space -/

section HighTransitivity

private lemma exists_clopen_partition_separating {X : Type u} [TopologicalSpace X] [T2Space X]
    (hbasis : IsTopologicalBasis {U : Set X | IsClopen U}) {m : ℕ} {z : Fin (m + 1) → X}
    (hz : Injective z) :
    ∃ P : Fin (m + 1) → Set X,
      (∀ i, IsClopen (P i)) ∧ Pairwise (Disjoint on P) ∧
        (⋃ i, P i) = _root_.Set.univ ∧ ∀ i, z i ∈ P i := by
  have hexV : ∀ i : Fin (m + 1), ∃ V : Set X, IsClopen V ∧ z i ∈ V ∧ ∀ j ≠ i, z j ∉ V := by
    intro i
    let F : Set X := ⋃ j : {j : Fin (m + 1) // j ≠ i}, {z j.1}
    have hFcl : IsClosed F := isClosed_iUnion_of_finite fun _ ↦ isClosed_singleton
    have hzi : z i ∈ Fᶜ := by
      simp only [F, mem_compl_iff, mem_iUnion, mem_singleton_iff, Subtype.exists, not_exists]
      exact fun j hji hzj ↦ hji (hz hzj.symm)
    obtain ⟨V, hVcl, hziV, hVF⟩ := hbasis.exists_subset_of_mem_open hzi hFcl.isOpen_compl
    exact ⟨V, hVcl, hziV, fun j hji hzjV ↦ hVF hzjV (mem_iUnion.mpr ⟨⟨j, hji⟩, rfl⟩)⟩
  choose V hVcl hzV hznotV using hexV
  let W : Fin (m + 1) → Set X := fun i ↦ V i \ ⋃ j : {j : Fin (m + 1) // j < i}, V j.1
  have hWcl : ∀ i, IsClopen (W i) := fun i ↦
    (hVcl i).diff (isClopen_iUnion_of_finite fun j ↦ hVcl j.1)
  have hWdj : Pairwise (Disjoint on W) := fun i j hij ↦ by
    change Disjoint (W i) (W j)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [Set.disjoint_left]
      exact fun _ hxWi hxWj ↦ hxWj.2 (mem_iUnion.mpr ⟨⟨i, hlt⟩, hxWi.1⟩)
    · rw [Set.disjoint_left]
      exact fun _ hxWi hxWj ↦ hxWi.2 (mem_iUnion.mpr ⟨⟨j, hgt⟩, hxWj.1⟩)
  have hzW : ∀ i, z i ∈ W i := fun i ↦
    ⟨hzV i, fun hmem ↦ by
      obtain ⟨⟨j, hji⟩, hzij⟩ := mem_iUnion.mp hmem
      exact hznotV j i (ne_of_gt hji) hzij⟩
  let R : Set X := (⋃ k, W k)ᶜ
  have hRcl : IsClopen R := (isClopen_iUnion_of_finite hWcl).compl
  let P : Fin (m + 1) → Set X := fun i ↦ if i = 0 then W 0 ∪ R else W i
  refine ⟨P, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
  · dsimp only [P]
    split_ifs <;> [exact (hWcl 0).union hRcl; exact hWcl i]
  · change Disjoint (P i) (P j)
    dsimp only [P]
    have hRdj : ∀ k, Disjoint R (W k) :=
      fun k ↦ disjoint_compl_left.mono_right (subset_iUnion W k)
    split_ifs with hi hj hj
    · exact (hij (hi.trans hj.symm)).elim
    · exact Disjoint.union_left (hWdj (hi ▸ hij)) (hRdj j)
    · exact Disjoint.union_right (hWdj (hj ▸ hij)) (hRdj i).symm
    · exact hWdj hij
  · ext x
    simp only [P, mem_iUnion, mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ k, W k
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      by_cases hi : i = 0
      · subst hi; exact ⟨0, Or.inl hxi⟩
      · exact ⟨i, by simp [hi, hxi]⟩
    · exact ⟨0, Or.inr hx⟩
  · dsimp only [P]
    split_ifs with hi
    · subst hi; exact Or.inl (hzW 0)
    · exact hzW i

private lemma isHighlyTransitive_of_clopen_homogeneous {X : Type u} [TopologicalSpace X] [T2Space X]
    (hbasis : IsTopologicalBasis {U : Set X | IsClopen U})
    (hclopen : ∀ U : Set X, IsClopen U → U.Nonempty → Nonempty (U ≃ₜ X))
    (hhom : ∀ x y : X, ∃ f : X ≃ₜ X, f x = y) :
    Equiv.Perm.IsHighlyTransitive (Homeomorph.toPermHom X).range := by
  rw [Equiv.Perm.isHighlyTransitive_def]
  intro n
  rw [Equiv.Perm.isNTransitive_def]
  intro x y hx hy
  rcases n with _ | m
  · exact ⟨1, (Homeomorph.toPermHom X).range.one_mem, fun i ↦ Fin.elim0 i⟩
  · obtain ⟨P, hPcl, hPdj, hPcov, hxP⟩ := exists_clopen_partition_separating hbasis hx
    obtain ⟨Q, hQcl, hQdj, hQcov, hyQ⟩ := exists_clopen_partition_separating hbasis hy
    have hex_piece : ∀ i : Fin (m + 1),
        ∃ e : ↥(P i) ≃ₜ ↥(Q i), (e ⟨x i, hxP i⟩ : X) = y i := fun i ↦ by
      obtain ⟨eP⟩ := hclopen (P i) (hPcl i) ⟨x i, hxP i⟩
      obtain ⟨eQ⟩ := hclopen (Q i) (hQcl i) ⟨y i, hyQ i⟩
      obtain ⟨f, hf⟩ := hhom (eP ⟨x i, hxP i⟩) (eQ ⟨y i, hyQ i⟩)
      refine ⟨(eP.trans f).trans eQ.symm, ?_⟩
      change (eQ.symm (f (eP ⟨x i, hxP i⟩)) : X) = y i
      rw [hf, eQ.symm_apply_apply]
    choose e he using hex_piece
    have hcomp := isCompatibleCoverFamily_of_pairwise_disjoint e
      (fun _ _ h ↦ hPdj h) (fun _ _ h ↦ hQdj h)
    let G : X ≃ₜ X := hcomp.glueOpen (fun i ↦ (hPcl i).isOpen) hPcov
      (fun i ↦ (hQcl i).isOpen) hQcov
    refine ⟨toPermHom X G, ⟨G, rfl⟩, fun i ↦ ?_⟩
    rw [toPermHom_apply]
    change G (x i) = y i
    rw [hcomp.glueOpen_apply_of_mem _ hPcov _ hQcov (hxP i), he i]

/-- The permutation image `(Homeomorph.toPermHom ℚ).range` of `ℚ ≃ₜ ℚ` is highly transitive on
`ℚ`. -/
theorem isHighlyTransitive_rat :
    Equiv.Perm.IsHighlyTransitive (Homeomorph.toPermHom ℚ).range :=
  isHighlyTransitive_of_clopen_homogeneous isTopologicalBasis_isClopen
    (fun _ hU hne ↦ Rat.nonempty_homeomorph_of_isClopen hU hne)
    fun p q ↦ ⟨Homeomorph.addRight (q - p), add_sub_cancel p q⟩

/-- The permutation image `(Homeomorph.toPermHom (ℕ → ℕ)).range` of `(ℕ → ℕ) ≃ₜ (ℕ → ℕ)` is highly
transitive on Baire space `ℕ → ℕ`. -/
theorem isHighlyTransitive_baire :
    Equiv.Perm.IsHighlyTransitive (Homeomorph.toPermHom (ℕ → ℕ)).range := by
  have hbasis : IsTopologicalBasis {U : Set (ℕ → ℕ) | IsClopen U} :=
    (PiNat.isTopologicalBasis_wordCylinder ℕ).of_isOpen_of_subset (fun _ ↦ IsClopen.isOpen)
      (by rintro _ ⟨w, rfl⟩; exact PiNat.isClopen_wordCylinder w)
  refine isHighlyTransitive_of_clopen_homogeneous hbasis
    (fun _ hU hne ↦ PiNat.nonempty_baire_homeomorph_of_isClopen hU hne) fun x y ↦ ?_
  let eNZ : ℕ ≃ₜ ℤ := Equiv.intEquivNat.symm.toHomeomorphOfDiscrete
  let E : (ℕ → ℕ) ≃ₜ (ℕ → ℤ) := Homeomorph.piCongrRight fun _ ↦ eNZ
  let shiftZ : (ℕ → ℤ) ≃ₜ (ℕ → ℤ) :=
    { toFun := fun z n ↦ z n + (E y n - E x n)
      invFun := fun z n ↦ z n - (E y n - E x n)
      left_inv := fun z ↦ funext fun n ↦ add_sub_cancel_right (z n) _
      right_inv := fun z ↦ funext fun n ↦ sub_add_cancel (z n) _
      continuous_toFun := continuous_pi fun n ↦ (continuous_apply n).add continuous_const
      continuous_invFun := continuous_pi fun n ↦ (continuous_apply n).sub continuous_const }
  refine ⟨(E.trans shiftZ).trans E.symm, ?_⟩
  change E.symm (shiftZ (E x)) = y
  have hshift : shiftZ (E x) = E y := funext fun n ↦ add_sub_cancel (E x n) (E y n)
  rw [hshift, E.symm_apply_apply]

/-- Equipped with `Homeomorph.pointwiseTopology (ℕ → ℕ)`, the homeomorphism group of Baire space
`(ℕ → ℕ) ≃ₜ (ℕ → ℕ)` has precisely continuum many open maximal subgroups. -/
theorem card_open_maximalSubgroups_baire_pointwiseTopology :
    #{M : Subgroup ((ℕ → ℕ) ≃ₜ (ℕ → ℕ)) |
      IsCoatom M ∧
        @IsOpen ((ℕ → ℕ) ≃ₜ (ℕ → ℕ)) (Homeomorph.pointwiseTopology (ℕ → ℕ))
          (M : Set ((ℕ → ℕ) ≃ₜ (ℕ → ℕ)))} = Cardinal.continuum := by
  rw [card_open_maximalSubgroups_pointwiseTopology isHighlyTransitive_baire]
  simp

end HighTransitivity

/-! ### 4. Pointwise-Topology Maximal Subgroup Breakdown for $\mathrm{Homeo}(\mathbb{Q})$ -/

section IrrationalCutsAndRatBreakdown

private abbrev ratCutLt (r : ℝ) : Set ℚ := {q : ℚ | (q : ℝ) < r}

private abbrev ratCutGt (r : ℝ) : Set ℚ := {q : ℚ | r < (q : ℝ)}

private abbrev ratIrrationalPartition (r : ℝ) : Set (Set ℚ) := {ratCutLt r, ratCutGt r}

private lemma isClopen_ratCutLt {r : ℝ} (hr : Irrational r) : IsClopen (ratCutLt r) := by
  have hopen_lt : IsOpen (ratCutLt r) := (isOpen_Iio (a := r)).preimage Rat.continuous_coe_real
  have hopen_gt : IsOpen (ratCutGt r) := (isOpen_Ioi (a := r)).preimage Rat.continuous_coe_real
  have hcompl : (ratCutLt r)ᶜ = ratCutGt r := by
    ext q
    simp only [ratCutLt, ratCutGt, mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle (hr.ne_rat q), le_of_lt⟩
  exact ⟨isOpen_compl_iff.mp (hcompl ▸ hopen_gt), hopen_lt⟩

private lemma isClopen_ratCutGt {r : ℝ} (hr : Irrational r) : IsClopen (ratCutGt r) := by
  have hcompl : (ratCutLt r)ᶜ = ratCutGt r := by
    ext q
    simp only [ratCutLt, ratCutGt, mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle (hr.ne_rat q), le_of_lt⟩
  exact hcompl ▸ (isClopen_ratCutLt hr).compl

private lemma isTopologicalMoiety_ratCutLt {r : ℝ} (hr : Irrational r) :
    IsTopologicalMoiety (ratCutLt r) := by
  rw [Rat.isTopologicalMoiety_iff]
  obtain ⟨q₁, hq₁⟩ := exists_rat_lt r
  obtain ⟨q₂, hq₂⟩ := exists_rat_gt r
  refine ⟨isClopen_ratCutLt hr, ⟨q₁, hq₁⟩, fun huniv ↦ ?_⟩
  have hmem : q₂ ∈ ratCutLt r := huniv ▸ mem_univ q₂
  exact lt_asymm hq₂ hmem

private lemma ratCutLt_injective :
    Injective (fun r : {r : ℝ // Irrational r} ↦ ratCutLt r.1) := by
  intro r₁ r₂ hEq
  have hEq' : ratCutLt r₁.1 = ratCutLt r₂.1 := hEq
  apply Subtype.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
    have hmem : q ∈ ratCutLt r₂.1 := hq₂
    rw [← hEq'] at hmem
    exact lt_asymm hq₁ hmem
  · obtain ⟨q, hq₂, hq₁⟩ := exists_rat_btwn hgt
    have hmem : q ∈ ratCutLt r₁.1 := hq₁
    rw [hEq'] at hmem
    exact lt_asymm hq₂ hmem

private lemma ratIrrationalPartition_props {r : ℝ} (hr : Irrational r) :
    Setoid.IsPartition (ratIrrationalPartition r) ∧
      (ratIrrationalPartition r).Finite ∧
      2 ≤ (ratIrrationalPartition r).ncard ∧
      (∀ S ∈ ratIrrationalPartition r, IsClopen S) := by
  obtain ⟨q₁, hq₁⟩ := exists_rat_lt r
  obtain ⟨q₂, hq₂⟩ := exists_rat_gt r
  have hdj : Disjoint (ratCutLt r) (ratCutGt r) := by
    rw [Set.disjoint_left]
    exact fun q (h₁ : (q : ℝ) < r) (h₂ : r < (q : ℝ)) ↦ lt_asymm h₁ h₂
  have hne_blocks : ratCutLt r ≠ ratCutGt r := fun hEq ↦ hdj.le_bot ⟨hq₁, hEq ▸ hq₁⟩
  have hne₁ : (ratCutLt r).Nonempty := ⟨q₁, hq₁⟩
  have hne₂ : (ratCutGt r).Nonempty := ⟨q₂, hq₂⟩
  have hpart : Setoid.IsPartition (ratIrrationalPartition r) := by
    refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
    · rintro S (rfl | rfl) T (rfl | rfl) hST
      exacts [(hST rfl).elim, hdj, hdj.symm, (hST rfl).elim]
    · intro q
      rcases lt_or_gt_of_ne (hr.ne_rat q).symm with hlt | hgt
      · exact ⟨ratCutLt r, Or.inl rfl, hlt⟩
      · exact ⟨ratCutGt r, Or.inr rfl, hgt⟩
    · rintro (h0 | h0)
      · exact hne₁.ne_empty h0.symm
      · exact hne₂.ne_empty h0.symm
  refine ⟨hpart, (finite_singleton _).insert _, ?_, ?_⟩
  · rw [ratIrrationalPartition, Set.ncard_pair hne_blocks]
  · rintro S (rfl | rfl)
    exacts [isClopen_ratCutLt hr, isClopen_ratCutGt hr]

private def ratIrrationalStab (r : {r : ℝ // Irrational r}) : Subgroup (ℚ ≃ₜ ℚ) :=
  partitionStabilizer (ratIrrationalPartition r.1) (ratIrrationalPartition_props r.2).2.1

private lemma ratIrrationalStab_injective : Injective ratIrrationalStab := by
  intro r₁ r₂ hEq
  have hp₁ := ratIrrationalPartition_props r₁.2
  have hp₂ := ratIrrationalPartition_props r₂.2
  have hPeq : ratIrrationalPartition r₁.1 = ratIrrationalPartition r₂.1 :=
    eq_of_partitionStabilizer_rat_eq hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1 hp₁.2.2.2 hp₂.2.2.2 hEq
  apply ratCutLt_injective
  have hmem : ratCutLt r₁.1 ∈ ratIrrationalPartition r₂.1 := hPeq ▸ Or.inl rfl
  rcases hmem with hlt_eq | hgt_eq
  · exact hlt_eq
  · exfalso
    obtain ⟨q, hq⟩ := exists_rat_lt (min r₁.1 r₂.1)
    have hq₁ : q ∈ ratCutLt r₁.1 := lt_of_lt_of_le hq (min_le_left _ _)
    have hq₂ : q ∈ ratCutGt r₂.1 := hgt_eq ▸ hq₁
    exact lt_asymm hq₂ (lt_of_lt_of_le hq (min_le_right _ _))

private lemma mk_irrational_eq_continuum :
    #{r : ℝ // Irrational r} = Cardinal.continuum := by
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hQcard : #Q = ℵ₀ := by
    rw [Cardinal.mk_congr (Equiv.ofInjective ((↑) : ℚ → ℝ) Rat.cast_injective).symm, Cardinal.mkRat]
  have hsum : #Q + #↥Qᶜ = Cardinal.continuum :=
    (Cardinal.mk_sum_compl Q).trans Cardinal.mk_real
  have hle : #↥Qᶜ ≤ Cardinal.continuum := by
    rw [← Cardinal.mk_real]
    exact Cardinal.mk_subtype_le _
  have hge : Cardinal.continuum ≤ #↥Qᶜ := by
    by_contra hlt
    rw [not_le] at hlt
    exact (ne_of_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
      (hQcard ▸ Cardinal.aleph0_lt_continuum) hlt)) hsum
  have hQc : #↥Qᶜ = Cardinal.continuum := le_antisymm hle hge
  exact (Cardinal.mk_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)).trans hQc

/-- Equipped with `Homeomorph.pointwiseTopology ℚ`, the homeomorphism group `ℚ ≃ₜ ℚ` has
precisely `ℵ₀` open maximal subgroups. -/
theorem card_open_maximalSubgroups_rat_pointwiseTopology :
    #{M : Subgroup (ℚ ≃ₜ ℚ) |
      IsCoatom M ∧ @IsOpen (ℚ ≃ₜ ℚ) (Homeomorph.pointwiseTopology ℚ) (M : Set (ℚ ≃ₜ ℚ))} = ℵ₀ := by
  rw [card_open_maximalSubgroups_pointwiseTopology isHighlyTransitive_rat, Cardinal.mkRat]

/-- Equipped with `Homeomorph.pointwiseTopology ℚ`, the homeomorphism group `ℚ ≃ₜ ℚ` has
precisely continuum many closed maximal subgroups. -/
theorem card_closed_maximalSubgroups_rat_pointwiseTopology :
    #{M : Subgroup (ℚ ≃ₜ ℚ) |
      IsCoatom M ∧ @IsClosed (ℚ ≃ₜ ℚ) (Homeomorph.pointwiseTopology ℚ) (M : Set (ℚ ≃ₜ ℚ))} =
      Cardinal.continuum := by
  apply le_antisymm
  · let ι : {M : Subgroup (ℚ ≃ₜ ℚ) |
        IsCoatom M ∧ @IsClosed (ℚ ≃ₜ ℚ) (Homeomorph.pointwiseTopology ℚ) (M : Set (ℚ ≃ₜ ℚ))} →
        {C : Set (ℚ ≃ₜ ℚ) | @IsClosed (ℚ ≃ₜ ℚ) (Homeomorph.pointwiseTopology ℚ) C} :=
      fun M ↦ ⟨(M.1 : Set (ℚ ≃ₜ ℚ)), M.2.2⟩
    have hι : Injective ι := fun M₁ M₂ h ↦
      Subtype.ext (SetLike.coe_injective (congrArg Subtype.val h))
    exact (Cardinal.mk_le_of_injective hι).trans (card_isClosed_pointwiseTopology_le_continuum ℚ)
  · let φ : {r : ℝ // Irrational r} →
        {M : Subgroup (ℚ ≃ₜ ℚ) |
          IsCoatom M ∧ @IsClosed (ℚ ≃ₜ ℚ) (Homeomorph.pointwiseTopology ℚ) (M : Set (ℚ ≃ₜ ℚ))} :=
      fun r ↦
        let hp := ratIrrationalPartition_props r.2
        ⟨ratIrrationalStab r,
          isCoatom_and_isClosed_partitionStabilizer_rat hp.1 hp.2.1 hp.2.2.1 hp.2.2.2⟩
    have hφ : Injective φ := fun r₁ r₂ hEq ↦ ratIrrationalStab_injective (congrArg Subtype.val hEq)
    rw [← mk_irrational_eq_continuum]
    exact Cardinal.mk_le_of_injective hφ

/-- Complete cardinal breakdown for maximal subgroups of `ℚ ≃ₜ ℚ` under
`Homeomorph.pointwiseTopology ℚ`: `ℵ₀` open maximal subgroups, `Cardinal.continuum` closed maximal
subgroups, and `2 ^ Cardinal.continuum` maximal subgroups in total. -/
theorem rat_maximalSubgroups_pointwiseTopology_breakdown :
    #{M : Subgroup (ℚ ≃ₜ ℚ) |
        IsCoatom M ∧ @IsOpen (ℚ ≃ₜ ℚ) (Homeomorph.pointwiseTopology ℚ) (M : Set (ℚ ≃ₜ ℚ))} = ℵ₀ ∧
      #{M : Subgroup (ℚ ≃ₜ ℚ) |
        IsCoatom M ∧ @IsClosed (ℚ ≃ₜ ℚ) (Homeomorph.pointwiseTopology ℚ) (M : Set (ℚ ≃ₜ ℚ))} =
        Cardinal.continuum ∧
      #{M : Subgroup (ℚ ≃ₜ ℚ) | IsCoatom M} = 2 ^ Cardinal.continuum :=
  ⟨card_open_maximalSubgroups_rat_pointwiseTopology,
    card_closed_maximalSubgroups_rat_pointwiseTopology,
    card_maximalSubgroups_rat⟩

end IrrationalCutsAndRatBreakdown

/-! ### 5. Group Topologies on $\mathrm{Homeo}(\mathbb{Q})$ with Continuous Evaluation -/

section ContinuousEvalTopologies

private lemma isTopologicalMoiety_rat_abs_lt_sqrt_two :
    IsTopologicalMoiety {q : ℚ | |(q : ℝ)| < Real.sqrt 2} := by
  let I : Set ℚ := {q : ℚ | |(q : ℝ)| < Real.sqrt 2}
  have hopen : IsOpen I :=
    (isOpen_lt continuous_abs continuous_const).preimage Rat.continuous_coe_real
  have hclosed_eq : I = {q : ℚ | |(q : ℝ)| ≤ Real.sqrt 2} := by
    ext q
    simp only [I, Set.mem_ofPred_eq]
    refine ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun hEq ↦ ?_⟩
    rcases abs_cases (q : ℝ) with ⟨hval, _⟩ | ⟨hval, _⟩
    · exact irrational_sqrt_two ⟨q, hval.symm.trans hEq⟩
    · exact irrational_sqrt_two ⟨-q, by push_cast; linarith⟩
  have hclosed : IsClosed I := by
    rw [hclosed_eq]
    exact (isClosed_le continuous_abs continuous_const).preimage Rat.continuous_coe_real
  have h0I : (0 : ℚ) ∈ I := by
    change |((0 : ℚ) : ℝ)| < Real.sqrt 2
    simp [Real.sqrt_pos.mpr zero_lt_two]
  have hne_univ : I ≠ _root_.Set.univ := fun huniv ↦ by
    have h2 : (2 : ℚ) ∈ I := huniv ▸ mem_univ 2
    change |((2 : ℚ) : ℝ)| < Real.sqrt 2 at h2
    norm_num at h2
  exact Rat.isTopologicalMoiety_iff.mpr ⟨⟨hclosed, hopen⟩, ⟨0, h0I⟩, hne_univ⟩

private lemma exists_open_nhds_one_moiety_subset (τ : TopologicalSpace (ℚ ≃ₜ ℚ))
    (hgrp : @IsTopologicalGroup (ℚ ≃ₜ ℚ) τ _)
    (hev : @Continuous (ℚ × (ℚ ≃ₜ ℚ)) ℚ (@instTopologicalSpaceProd ℚ (ℚ ≃ₜ ℚ) _ τ) _
      (fun p ↦ p.2 p.1))
    {U : Set ℚ} (hU : IsTopologicalMoiety U) :
    ∃ N : Set (ℚ ≃ₜ ℚ), @IsOpen (ℚ ≃ₜ ℚ) τ N ∧ (1 : ℚ ≃ₜ ℚ) ∈ N ∧
      ∀ k ∈ N, k '' U ⊆ U := by
  let _ : TopologicalSpace (ℚ ≃ₜ ℚ) := τ
  have _ : IsTopologicalGroup (ℚ ≃ₜ ℚ) := hgrp
  let I : Set ℚ := {q : ℚ | |(q : ℝ)| < Real.sqrt 2}
  have hIm : IsTopologicalMoiety I := isTopologicalMoiety_rat_abs_lt_sqrt_two
  have h0Imem : (0 : ℚ) ∈ I := by
    change |((0 : ℚ) : ℝ)| < Real.sqrt 2
    simp [Real.sqrt_pos.mpr zero_lt_two]
  have h0I : ((0 : ℚ), (1 : ℚ ≃ₜ ℚ)) ∈ (fun p : ℚ × (ℚ ≃ₜ ℚ) ↦ p.2 p.1) ⁻¹' I := h0Imem
  obtain ⟨W₀, O, hW₀open, hOopen, h0W₀, h1O, hprod⟩ :=
    isOpen_prod_iff.mp (hIm.isClopen.isOpen.preimage hev) 0 1 h0I
  obtain ⟨W, hWcl, h0W, hWsub⟩ :=
    isTopologicalBasis_isClopen.exists_subset_of_mem_open
      (show (0 : ℚ) ∈ W₀ ∩ I from ⟨h0W₀, h0Imem⟩) (hW₀open.inter hIm.isClopen.isOpen)
  have hWI : W ⊆ I := fun q hq ↦ (hWsub hq).2
  have hWm : IsTopologicalMoiety W :=
    Rat.isTopologicalMoiety_iff.mpr ⟨hWcl, ⟨0, h0W⟩,
      fun huniv ↦ hIm.ne_univ_of_nonempty (univ_subset_iff.mp (huniv ▸ hWI))⟩
  have hOW : ∀ h ∈ O, h '' W ⊆ I := by
    rintro h hhO _ ⟨q, hqW, rfl⟩
    exact hprod (mk_mem_prod (hWsub hqW).1 hhO)
  have hconj_sub : ∀ (g k : ℚ ≃ₜ ℚ), g⁻¹ * k * g ∈ O → k '' (g '' W) ⊆ g '' I := by
    rintro g k hk _ ⟨_, ⟨w, hwW, rfl⟩, rfl⟩
    refine ⟨(g⁻¹ * k * g) w, hOW _ hk ⟨w, hwW, rfl⟩, ?_⟩
    change g (g.symm (k (g w))) = k (g w)
    exact g.apply_symm_apply _
  by_cases hWeqI : W = I
  · obtain ⟨g, hgW⟩ := (emulatesHomeo_self ℚ).exists_image_smul_eq hWm hU
    have hgW' : g '' W = U := hgW
    have hgI' : g '' I = U := hWeqI ▸ hgW'
    refine ⟨{k : ℚ ≃ₜ ℚ | g⁻¹ * k * g ∈ O},
      hOopen.preimage ((continuous_const.mul continuous_id).mul continuous_const),
      by simp [h1O], fun k hk ↦ ?_⟩
    have hsub := hconj_sub g k hk
    rwa [hgW', hgI'] at hsub
  · have hIW_ne : (I \ W).Nonempty := nonempty_iff_ne_empty.mpr fun hemp ↦
      hWeqI <| Subset.antisymm hWI fun x hxI ↦
        by_contra fun hxW ↦ (hemp ▸ ⟨hxI, hxW⟩ : x ∈ (∅ : Set ℚ))
    have hIWm : IsTopologicalMoiety (I \ W) :=
      Rat.isTopologicalMoiety_iff.mpr ⟨hIm.isClopen.diff hWcl, hIW_ne, fun huniv ↦
        (huniv ▸ mem_univ (0 : ℚ) : (0 : ℚ) ∈ I \ W).2 h0W⟩
    obtain ⟨U₀, U₁, hdjU, hUunion, hU₀cl, hU₁cl, hU₀ne, hU₁ne⟩ :=
      exists_clopen_split_two_rat hU.isClopen hU.nonempty_of_nonempty
    obtain ⟨V₀, V₁, hdjV, hVunion, hV₀cl, hV₁cl, hV₀ne, hV₁ne⟩ :=
      exists_clopen_split_two_rat hU.compl.isClopen hU.compl_nonempty_of_nonempty
    let Upart : Bool → Set ℚ := fun a ↦ cond a U₀ U₁
    let Vpart : Bool → Set ℚ := fun b ↦ cond b V₀ V₁
    have hUpart_sub : ∀ a, Upart a ⊆ U := by
      rintro (_ | _) <;> [exact hUunion ▸ subset_union_right; exact hUunion ▸ subset_union_left]
    have hVpart_sub : ∀ b, Vpart b ⊆ Uᶜ := by
      rintro (_ | _) <;> [exact hVunion ▸ subset_union_right; exact hVunion ▸ subset_union_left]
    have hdj_UV : ∀ a b, Disjoint (Upart a) (Vpart b) :=
      fun a b ↦ disjoint_compl_right.mono (hUpart_sub a) (hVpart_sub b)
    have hP3_dj : Pairwise (Disjoint on ![W, I \ W, Iᶜ]) :=
      pairwise_disjoint_fin3 disjoint_sdiff_self_right (disjoint_compl_right.mono_left hWI)
        (disjoint_compl_right.mono_left sdiff_subset)
    have hP3_cov : (⋃ i : Fin 3, (![W, I \ W, Iᶜ] : Fin 3 → Set ℚ) i) = _root_.Set.univ := by
      ext q
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hqI : q ∈ I
      · by_cases hqW : q ∈ W
        · exact ⟨0, hqW⟩
        · exact ⟨1, hqI, hqW⟩
      · exact ⟨2, hqI⟩
    have hP3_M : ∀ i : Fin 3, IsTopologicalMoiety ((![W, I \ W, Iᶜ] : Fin 3 → Set ℚ) i) := by
      intro i; fin_cases i; exacts [hWm, hIWm, hIm.compl]
    have hex_g : ∀ p : Bool × Bool,
        ∃ g : ℚ ≃ₜ ℚ, g '' W = Upart p.1 ∧ g '' I = U ∪ Vpart p.2 := by
      rintro ⟨a, b⟩
      let Q3 : Fin 3 → Set ℚ := ![Upart a, Upart (!a) ∪ Vpart b, Vpart (!b)]
      have hU_not : Disjoint (Upart a) (Upart (!a)) := by
        cases a <;> [exact hdjU.symm; exact hdjU]
      have hV_not : Disjoint (Vpart b) (Vpart (!b)) := by
        cases b <;> [exact hdjV.symm; exact hdjV]
      have hQ3_dj : Pairwise (Disjoint on Q3) :=
        pairwise_disjoint_fin3 (Disjoint.union_right hU_not (hdj_UV a b)) (hdj_UV a (!b))
          (Disjoint.union_left (hdj_UV (!a) (!b)) hV_not)
      have hU_pair : Upart a ∪ Upart (!a) = U := by
        cases a <;> [exact union_comm U₀ U₁ ▸ hUunion; exact hUunion]
      have hV_pair : Vpart b ∪ Vpart (!b) = Uᶜ := by
        cases b <;> [exact union_comm V₀ V₁ ▸ hVunion; exact hVunion]
      have hQ3_cov : (⋃ i : Fin 3, Q3 i) = _root_.Set.univ := by
        ext q
        simp only [Q3, mem_iUnion, mem_univ, iff_true]
        by_cases hqU : q ∈ U
        · exact (hU_pair ▸ hqU).elim (fun h₀ ↦ ⟨0, h₀⟩) fun h₁ ↦ ⟨1, Or.inl h₁⟩
        · have hqV : q ∈ Vpart b ∪ Vpart (!b) := hV_pair.symm ▸ (hqU : q ∈ Uᶜ)
          exact hqV.elim (fun h₀ ↦ ⟨1, Or.inr h₀⟩) fun h₁ ↦ ⟨2, h₁⟩
      have hUpart_cl : ∀ c, IsClopen (Upart c) ∧ (Upart c).Nonempty := by
        rintro (_ | _) <;> [exact ⟨hU₁cl, hU₁ne⟩; exact ⟨hU₀cl, hU₀ne⟩]
      have hVpart_cl : ∀ c, IsClopen (Vpart c) ∧ (Vpart c).Nonempty := by
        rintro (_ | _) <;> [exact ⟨hV₁cl, hV₁ne⟩; exact ⟨hV₀cl, hV₀ne⟩]
      have hQ3_M : ∀ i : Fin 3, IsTopologicalMoiety (Q3 i) := by
        intro i; fin_cases i
        · change IsTopologicalMoiety (Upart a)
          refine Rat.isTopologicalMoiety_iff.mpr ⟨(hUpart_cl a).1, (hUpart_cl a).2, fun hu ↦ ?_⟩
          obtain ⟨q, hq⟩ := (hVpart_cl b).2
          exact (hdj_UV a b).le_bot ⟨hu ▸ mem_univ q, hq⟩
        · change IsTopologicalMoiety (Upart (!a) ∪ Vpart b)
          refine Rat.isTopologicalMoiety_iff.mpr
            ⟨(hUpart_cl (!a)).1.union (hVpart_cl b).1,
              (hUpart_cl (!a)).2.mono subset_union_left, fun hu ↦ ?_⟩
          obtain ⟨q, hq⟩ := (hUpart_cl a).2
          exact (Disjoint.union_right hU_not (hdj_UV a b)).le_bot ⟨hq, hu ▸ mem_univ q⟩
        · change IsTopologicalMoiety (Vpart (!b))
          refine Rat.isTopologicalMoiety_iff.mpr
            ⟨(hVpart_cl (!b)).1, (hVpart_cl (!b)).2, fun hu ↦ ?_⟩
          obtain ⟨q, hq⟩ := (hUpart_cl a).2
          exact (hdj_UV a (!b)).le_bot ⟨hq, hu ▸ mem_univ q⟩
      obtain ⟨g, hg⟩ := MulAction.emulatesHomeo_iff_fin.mp (emulatesHomeo_self ℚ) 3
        ![W, I \ W, Iᶜ] Q3 hP3_dj hQ3_dj hP3_cov hQ3_cov hP3_M hQ3_M
      have hg0 : g '' W = Upart a := hg 0
      have hg1 : g '' (I \ W) = Upart (!a) ∪ Vpart b := hg 1
      refine ⟨g, hg0, ?_⟩
      have hI_eq : W ∪ (I \ W) = I := union_sdiff_cancel hWI
      rw [← hI_eq, image_union, hg0, hg1, ← union_assoc, hU_pair]
    choose g hgW hgI using hex_g
    let N : Set (ℚ ≃ₜ ℚ) := ⋂ p : Bool × Bool, {k : ℚ ≃ₜ ℚ | (g p)⁻¹ * k * g p ∈ O}
    have hNopen : IsOpen N := isOpen_iInter_of_finite fun p ↦
      hOopen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    have h1N : (1 : ℚ ≃ₜ ℚ) ∈ N := mem_iInter.mpr fun _ ↦ by simp [h1O]
    refine ⟨N, hNopen, h1N, fun k hkN ↦ ?_⟩
    have hk_part : ∀ a : Bool, k '' Upart a ⊆ U := fun a x hx ↦ by
      have hx_true : x ∈ U ∪ V₀ := by
        have hsub := hconj_sub (g (a, true)) k (mem_iInter.mp hkN (a, true))
        rw [hgW (a, true), hgI (a, true)] at hsub
        exact hsub hx
      have hx_false : x ∈ U ∪ V₁ := by
        have hsub := hconj_sub (g (a, false)) k (mem_iInter.mp hkN (a, false))
        rw [hgW (a, false), hgI (a, false)] at hsub
        exact hsub hx
      exact hx_true.elim id fun hxV₀ ↦ hx_false.elim id fun hxV₁ ↦
        False.elim (hdjV.le_bot ⟨hxV₀, hxV₁⟩)
    have hk₀ : k '' U₀ ⊆ U := hk_part true
    have hk₁ : k '' U₁ ⊆ U := hk_part false
    conv_lhs => rw [← hUunion, image_union]
    exact union_subset hk₀ hk₁

/-- In any group topology `τ` on `ℚ ≃ₜ ℚ` under which the evaluation map `(q, h) ↦ h q` from
`ℚ × (ℚ ≃ₜ ℚ)` to `ℚ` is continuous, the set `{h : ℚ ≃ₜ ℚ | h '' U = V}` is open in `τ` for all
clopen subsets `U` and `V` of `ℚ`. -/
theorem isOpen_image_eq_of_continuous_eval (τ : TopologicalSpace (ℚ ≃ₜ ℚ))
    (hgrp : @IsTopologicalGroup (ℚ ≃ₜ ℚ) τ _)
    (hev : @Continuous (ℚ × (ℚ ≃ₜ ℚ)) ℚ (@instTopologicalSpaceProd ℚ (ℚ ≃ₜ ℚ) _ τ) _
      (fun p ↦ p.2 p.1))
    {U V : Set ℚ} (hU : IsClopen U) (hV : IsClopen V) :
    @IsOpen (ℚ ≃ₜ ℚ) τ {h : ℚ ≃ₜ ℚ | h '' U = V} := by
  let _ : TopologicalSpace (ℚ ≃ₜ ℚ) := τ
  have _ : IsTopologicalGroup (ℚ ≃ₜ ℚ) := hgrp
  rw [isOpen_iff_forall_mem_open]
  intro h₀ hh₀
  change h₀ '' U = V at hh₀
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · rw [image_empty] at hh₀
    subst hh₀
    exact ⟨_root_.Set.univ, fun _ _ ↦ image_empty _, isOpen_univ, mem_univ h₀⟩
  · by_cases hUuniv : U = _root_.Set.univ
    · subst hUuniv
      rw [image_univ, h₀.surjective.range_eq] at hh₀
      subst hh₀
      refine ⟨_root_.Set.univ, fun h _ ↦ ?_, isOpen_univ, mem_univ h₀⟩
      change (h : ℚ → ℚ) '' _root_.Set.univ = _root_.Set.univ
      rw [image_univ, h.surjective.range_eq]
    · have hUm : IsTopologicalMoiety U := Rat.isTopologicalMoiety_iff.mpr ⟨hU, hUne, hUuniv⟩
      have hVm : IsTopologicalMoiety V := hh₀ ▸ h₀.isTopologicalMoiety_image.mpr hUm
      obtain ⟨N, hNopen, h1N, hNV⟩ := exists_open_nhds_one_moiety_subset τ hgrp hev hVm
      let M : Set (ℚ ≃ₜ ℚ) := N ∩ Inv.inv ⁻¹' N
      have hMopen : IsOpen M := hNopen.inter (hNopen.preimage continuous_inv)
      have h1M : (1 : ℚ ≃ₜ ℚ) ∈ M := ⟨h1N, by simpa using h1N⟩
      have hMV : ∀ k ∈ M, k '' V = V := fun k ⟨hkN, hkinvN⟩ ↦
        Subset.antisymm (hNV k hkN) fun y hyV ↦
          ⟨k⁻¹ y, hNV k⁻¹ hkinvN ⟨y, hyV, rfl⟩, k.apply_symm_apply y⟩
      refine ⟨{h : ℚ ≃ₜ ℚ | h * h₀⁻¹ ∈ M}, fun h hhM ↦ ?_,
        hMopen.preimage (continuous_id.mul continuous_const), by simp [h1M]⟩
      have heq_h : h = (h * h₀⁻¹) * h₀ := by group
      have hmul : (((h * h₀⁻¹) * h₀ : ℚ ≃ₜ ℚ) : ℚ → ℚ) =
          ((h * h₀⁻¹ : ℚ ≃ₜ ℚ) : ℚ → ℚ) ∘ (h₀ : ℚ → ℚ) := rfl
      calc
        h '' U = ((h * h₀⁻¹) * h₀) '' U := congrArg (fun f : ℚ ≃ₜ ℚ ↦ (f : ℚ → ℚ) '' U) heq_h
        _ = (h * h₀⁻¹) '' (h₀ '' U) := by rw [hmul, image_comp]
        _ = (h * h₀⁻¹) '' V := by rw [hh₀]
        _ = V := hMV (h * h₀⁻¹) hhM

/-- No group topology `τ` on `ℚ ≃ₜ ℚ` for which the evaluation map `(q, h) ↦ h q` from
`ℚ × (ℚ ≃ₜ ℚ)` to `ℚ` is continuous is separable. -/
theorem not_separableSpace_of_continuous_eval (τ : TopologicalSpace (ℚ ≃ₜ ℚ))
    (hgrp : @IsTopologicalGroup (ℚ ≃ₜ ℚ) τ _)
    (hev : @Continuous (ℚ × (ℚ ≃ₜ ℚ)) ℚ (@instTopologicalSpaceProd ℚ (ℚ ≃ₜ ℚ) _ τ) _
      (fun p ↦ p.2 p.1)) :
    ¬ @TopologicalSpace.SeparableSpace (ℚ ≃ₜ ℚ) τ := by
  let _ : TopologicalSpace (ℚ ≃ₜ ℚ) := τ
  intro hsep
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense (ℚ ≃ₜ ℚ)
  let A₀ : Set ℚ := ratCutLt (Real.sqrt 2)
  have hA₀m : IsTopologicalMoiety A₀ := isTopologicalMoiety_ratCutLt irrational_sqrt_two
  let W : {r : ℝ // Irrational r} → Set (ℚ ≃ₜ ℚ) :=
    fun r ↦ {f : ℚ ≃ₜ ℚ | f '' A₀ = ratCutLt r.1}
  have hWopen : ∀ r, IsOpen (W r) := fun r ↦
    isOpen_image_eq_of_continuous_eval τ hgrp hev hA₀m.isClopen (isClopen_ratCutLt r.2)
  have hWne : ∀ r, (W r ∩ D).Nonempty := fun r ↦ by
    obtain ⟨f, hf⟩ :=
      (emulatesHomeo_self ℚ).exists_image_smul_eq hA₀m (isTopologicalMoiety_ratCutLt r.2)
    exact hDdense.inter_open_nonempty (W r) (hWopen r) ⟨f, hf⟩
  choose d hdW hdD using fun r ↦ hWne r
  let φ : {r : ℝ // Irrational r} → ↥D := fun r ↦ ⟨d r, hdD r⟩
  have hφ : Injective φ := fun r₁ r₂ hEq ↦ by
    have hdr : d r₁ = d r₂ := congrArg Subtype.val hEq
    exact ratCutLt_injective ((hdW r₁).symm.trans (hdr ▸ hdW r₂))
  have hle : Cardinal.continuum ≤ ℵ₀ := by
    calc
      Cardinal.continuum = #{r : ℝ // Irrational r} := mk_irrational_eq_continuum.symm
      _ ≤ #↥D := Cardinal.mk_le_of_injective hφ
      _ ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hDcount
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- In any group topology `τ` on `ℚ ≃ₜ ℚ` with continuous evaluation `(q, h) ↦ h q`, the setwise
stabilizer `Homeomorph.partitionStabilizer P hPfin` of any finite family `P` of clopen subsets of
`ℚ` is open in `τ`. -/
theorem isOpen_partitionStabilizer_rat_of_continuous_eval (τ : TopologicalSpace (ℚ ≃ₜ ℚ))
    (hgrp : @IsTopologicalGroup (ℚ ≃ₜ ℚ) τ _)
    (hev : @Continuous (ℚ × (ℚ ≃ₜ ℚ)) ℚ (@instTopologicalSpaceProd ℚ (ℚ ≃ₜ ℚ) _ τ) _
      (fun p ↦ p.2 p.1))
    {P : Set (Set ℚ)} (hPfin : P.Finite) (hcl : ∀ S ∈ P, IsClopen S) :
    @IsOpen (ℚ ≃ₜ ℚ) τ (Homeomorph.partitionStabilizer P hPfin : Set (ℚ ≃ₜ ℚ)) := by
  let _ : TopologicalSpace (ℚ ≃ₜ ℚ) := τ
  have _ : Finite ↥P := hPfin.to_subtype
  have heq : (Homeomorph.partitionStabilizer P hPfin : Set (ℚ ≃ₜ ℚ)) =
      ⋂ S : ↥P, ⋃ T : ↥P, {h : ℚ ≃ₜ ℚ | h '' S.1 = T.1} := by
    ext h
    simp only [SetLike.mem_coe, mem_partitionStabilizer_iff, mem_iInter, mem_iUnion,
      Set.mem_ofPred_eq, Subtype.forall, Subtype.exists]
    exact ⟨fun hh S hSP ↦ ⟨h '' S, hh S hSP, rfl⟩,
      fun hh S hSP ↦ let ⟨T, hTP, hEq⟩ := hh S hSP; hEq ▸ hTP⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun S ↦ isOpen_iUnion fun T ↦
    isOpen_image_eq_of_continuous_eval τ hgrp hev (hcl S.1 S.2) (hcl T.1 T.2)

/-- In any group topology `τ` on `ℚ ≃ₜ ℚ` with continuous evaluation `(q, h) ↦ h q`, the
stabilizer `MulAction.tmUltrafilterStabilizer (ℚ ≃ₜ ℚ) F` of every topological moiety ultrafilter
`F : TMUltrafilter ℚ` is closed in `τ`. -/
theorem isClosed_tmUltrafilterStabilizer_rat_of_continuous_eval (τ : TopologicalSpace (ℚ ≃ₜ ℚ))
    (hgrp : @IsTopologicalGroup (ℚ ≃ₜ ℚ) τ _)
    (hev : @Continuous (ℚ × (ℚ ≃ₜ ℚ)) ℚ (@instTopologicalSpaceProd ℚ (ℚ ≃ₜ ℚ) _ τ) _
      (fun p ↦ p.2 p.1))
    (F : TMUltrafilter ℚ) :
    @IsClosed (ℚ ≃ₜ ℚ) τ (MulAction.tmUltrafilterStabilizer (ℚ ≃ₜ ℚ) F : Set (ℚ ≃ₜ ℚ)) := by
  let _ : TopologicalSpace (ℚ ≃ₜ ℚ) := τ
  have heq : (MulAction.tmUltrafilterStabilizer (ℚ ≃ₜ ℚ) F : Set (ℚ ≃ₜ ℚ)) =
      ⋂ (U : Set ℚ) (_ : IsTopologicalMoiety U) (_ : U ∈ F), {h : ℚ ≃ₜ ℚ | h '' U ∈ F} := by
    ext h
    simp only [SetLike.mem_coe, MulAction.mem_tmUltrafilterStabilizer_iff_moieties,
      Homeomorph.smul_def, mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine isClosed_iInter fun U ↦ isClosed_iInter fun hUm ↦ isClosed_iInter fun _ ↦ ?_
  rw [← isOpen_compl_iff]
  have hcompl_eq : {h : ℚ ≃ₜ ℚ | h '' U ∈ F}ᶜ =
      ⋃ V : {V : Set ℚ // IsClopen V ∧ V ∉ F}, {h : ℚ ≃ₜ ℚ | h '' U = V.1} := by
    ext h
    simp only [mem_compl_iff, Set.mem_ofPred_eq, mem_iUnion, Subtype.exists]
    exact ⟨fun hnot ↦ ⟨h '' U, ⟨⟨h.isClosed_image.mpr hUm.isClopen.1,
        h.isOpen_image.mpr hUm.isClopen.2⟩, hnot⟩, rfl⟩,
      fun ⟨V, ⟨_, hVF⟩, hEq⟩ ↦ hEq ▸ hVF⟩
  rw [hcompl_eq]
  exact isOpen_iUnion fun V ↦ isOpen_image_eq_of_continuous_eval τ hgrp hev hUm.isClopen V.2.1

/-- In any group topology `τ` on `ℚ ≃ₜ ℚ` with continuous evaluation `(q, h) ↦ h q`, the group
`ℚ ≃ₜ ℚ` possesses at least continuum many `τ`-open maximal subgroups. -/
theorem continuum_le_card_open_maximalSubgroups_rat_of_continuous_eval
    (τ : TopologicalSpace (ℚ ≃ₜ ℚ))
    (hgrp : @IsTopologicalGroup (ℚ ≃ₜ ℚ) τ _)
    (hev : @Continuous (ℚ × (ℚ ≃ₜ ℚ)) ℚ (@instTopologicalSpaceProd ℚ (ℚ ≃ₜ ℚ) _ τ) _
      (fun p ↦ p.2 p.1)) :
    Cardinal.continuum ≤
      #{M : Subgroup (ℚ ≃ₜ ℚ) | IsCoatom M ∧ @IsOpen (ℚ ≃ₜ ℚ) τ (M : Set (ℚ ≃ₜ ℚ))} := by
  let φ : {r : ℝ // Irrational r} →
      {M : Subgroup (ℚ ≃ₜ ℚ) | IsCoatom M ∧ @IsOpen (ℚ ≃ₜ ℚ) τ (M : Set (ℚ ≃ₜ ℚ))} :=
    fun r ↦
      let hp := ratIrrationalPartition_props r.2
      ⟨ratIrrationalStab r,
        isCoatom_partitionStabilizer_rat hp.1 hp.2.1 hp.2.2.1 hp.2.2.2,
        isOpen_partitionStabilizer_rat_of_continuous_eval τ hgrp hev hp.2.1 hp.2.2.2⟩
  have hφ : Injective φ := fun r₁ r₂ hEq ↦ ratIrrationalStab_injective (congrArg Subtype.val hEq)
  rw [← mk_irrational_eq_continuum]
  exact Cardinal.mk_le_of_injective hφ

/-- In any group topology `τ` on `ℚ ≃ₜ ℚ` with continuous evaluation `(q, h) ↦ h q`, the group
`ℚ ≃ₜ ℚ` possesses precisely `2 ^ Cardinal.continuum` `τ`-closed maximal subgroups. -/
theorem card_closed_maximalSubgroups_rat_of_continuous_eval
    (τ : TopologicalSpace (ℚ ≃ₜ ℚ))
    (hgrp : @IsTopologicalGroup (ℚ ≃ₜ ℚ) τ _)
    (hev : @Continuous (ℚ × (ℚ ≃ₜ ℚ)) ℚ (@instTopologicalSpaceProd ℚ (ℚ ≃ₜ ℚ) _ τ) _
      (fun p ↦ p.2 p.1)) :
    #{M : Subgroup (ℚ ≃ₜ ℚ) | IsCoatom M ∧ @IsClosed (ℚ ≃ₜ ℚ) τ (M : Set (ℚ ≃ₜ ℚ))} =
      2 ^ Cardinal.continuum := by
  apply le_antisymm
  · exact (Cardinal.mk_subtype_mono fun _ (hM : IsCoatom _ ∧ _) ↦ hM.1).trans_eq
      card_maximalSubgroups_rat
  · let ψ : TMUltrafilter ℚ →
        {M : Subgroup (ℚ ≃ₜ ℚ) | IsCoatom M ∧ @IsClosed (ℚ ≃ₜ ℚ) τ (M : Set (ℚ ≃ₜ ℚ))} :=
      fun F ↦ ⟨MulAction.tmUltrafilterStabilizer (ℚ ≃ₜ ℚ) F,
        (fullyEmulatesHomeo_self ℚ).isCoatom_tmUltrafilterStabilizer F,
        isClosed_tmUltrafilterStabilizer_rat_of_continuous_eval τ hgrp hev F⟩
    have hψ : Injective ψ := fun F₁ F₂ h ↦
      (fullyEmulatesHomeo_self ℚ).tmUltrafilterStabilizer_injective (congrArg Subtype.val h)
    calc
      2 ^ Cardinal.continuum
        = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ ℵ₀) := by rw [Cardinal.two_power_aleph0]
      _ ≤ #(TMUltrafilter ℚ) :=
          two_pow_two_pow_le_card_tmUltrafilter Rat.isKappaHomeoclastic_aleph0
      _ ≤ #{M : Subgroup (ℚ ≃ₜ ℚ) | IsCoatom M ∧ @IsClosed (ℚ ≃ₜ ℚ) τ (M : Set (ℚ ≃ₜ ℚ))} :=
          Cardinal.mk_le_of_injective hψ

/-- In any group topology `τ` on `ℚ ≃ₜ ℚ` such that the evaluation map `(q, h) ↦ h q` from
`ℚ × (ℚ ≃ₜ ℚ)` to `ℚ` is continuous, `ℚ ≃ₜ ℚ` has at least continuum many `τ`-open maximal
subgroups and precisely `2 ^ Cardinal.continuum` `τ`-closed maximal subgroups. -/
theorem rat_maximalSubgroups_of_continuous_eval (τ : TopologicalSpace (ℚ ≃ₜ ℚ))
    (hgrp : @IsTopologicalGroup (ℚ ≃ₜ ℚ) τ _)
    (hev : @Continuous (ℚ × (ℚ ≃ₜ ℚ)) ℚ (@instTopologicalSpaceProd ℚ (ℚ ≃ₜ ℚ) _ τ) _
      (fun p ↦ p.2 p.1)) :
    Cardinal.continuum ≤
        #{M : Subgroup (ℚ ≃ₜ ℚ) | IsCoatom M ∧ @IsOpen (ℚ ≃ₜ ℚ) τ (M : Set (ℚ ≃ₜ ℚ))} ∧
      #{M : Subgroup (ℚ ≃ₜ ℚ) | IsCoatom M ∧ @IsClosed (ℚ ≃ₜ ℚ) τ (M : Set (ℚ ≃ₜ ℚ))} =
        2 ^ Cardinal.continuum :=
  ⟨continuum_le_card_open_maximalSubgroups_rat_of_continuous_eval τ hgrp hev,
    card_closed_maximalSubgroups_rat_of_continuous_eval τ hgrp hev⟩

end ContinuousEvalTopologies

end Homeomorph
