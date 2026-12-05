module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "On Constructive
   Connectedness Properties", arXiv:2606.08455 (v1, June 2026),
   https://arxiv.org/abs/2606.08455. Original paper copyright (c) 2026 Douglas S. Bridges,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Topology.MetricSpace.Located

/-!
# Constructive Connectedness Properties in Metric Spaces

This module formalizes the four Bishop-style connectedness properties studied by Douglas S. Bridges
in *On Constructive Connectedness Properties* (`arXiv:2606.08455v1`), together with their
constructive implications, continuous-image preservation, classical equivalences with
`PreconnectedSpace` and `ConnectedSpace`, metric subspace bridges for subtypes `↥S`, and concrete
positive and negative witnesses on `ℝ`.

## Main declarations

- `Papers.arxiv_2606_08455.IsCConnected`, `Papers.arxiv_2606_08455.isCConnected_def`,
  `Papers.arxiv_2606_08455.isCConnected_iff`,
  `Papers.arxiv_2606_08455.isCConnected_iff_infDist_pos`:
  C-connectedness (every located closed subset with nonempty metric complement meets the closure
  of its metric complement).
- `Papers.arxiv_2606_08455.IsDConnected`, `Papers.arxiv_2606_08455.isDConnected_def`,
  `Papers.arxiv_2606_08455.isDConnected_iff`:
  D-connectedness (every nonempty, open, closed, and located subset equals `Set.univ`).
- `Papers.arxiv_2606_08455.IsConstructiveConnected`,
  `Papers.arxiv_2606_08455.isConstructiveConnected_def`,
  `Papers.arxiv_2606_08455.isConstructiveConnected_iff`:
  constructive connectedness (no cover by two nonempty open sets with empty intersection).
- `Papers.arxiv_2606_08455.IsOConnected`, `Papers.arxiv_2606_08455.isOConnected_def`,
  `Papers.arxiv_2606_08455.isOConnected_iff`, `Papers.arxiv_2606_08455.isOConnected_iff_ne`,
  `Papers.arxiv_2606_08455.isOConnected_iff_infDist_pos`:
  O-connectedness (every located open subset with nonempty metric complement has a closure point at
  strictly positive distance from, equivalently distinct from, every point of the subset).
- `Papers.arxiv_2606_08455.IsCConnected.isDConnected`,
  `Papers.arxiv_2606_08455.IsOConnected.isDConnected`,
  `Papers.arxiv_2606_08455.isConstructiveConnected_iff_preconnectedSpace`,
  `Papers.arxiv_2606_08455.isConstructiveConnected_iff_connectedSpace`,
  `Papers.arxiv_2606_08455.IsConstructiveConnected.of_continuous_surjective`,
  `Papers.arxiv_2606_08455.IsConstructiveConnected.image`,
  `Papers.arxiv_2606_08455.IsConstructiveConnected.range`,
  `Papers.arxiv_2606_08455.isDConnected_iff_preconnectedSpace`,
  `Papers.arxiv_2606_08455.isCConnected_iff_preconnectedSpace`,
  `Papers.arxiv_2606_08455.isOConnected_iff_preconnectedSpace`,
  `Papers.arxiv_2606_08455.isCConnected_tfae`:
  constructive implications, preservation under continuous surjections and images, and classical
  equivalences.
- `Papers.arxiv_2606_08455.isLocated_subtype_iff_image`,
  `Papers.arxiv_2606_08455.mem_closure_subtype_iff_image`,
  `Papers.arxiv_2606_08455.mem_metricCompl_subtype_iff`,
  `Papers.arxiv_2606_08455.mem_metricCompl_subtype_of_le_dist`,
  `Papers.arxiv_2606_08455.isClosed_preimage_val`,
  `Papers.arxiv_2606_08455.isOpen_preimage_val`:
  subspace bridges on `↥S` for locatedness, closure, metric complements, and preimage
  closedness/openness.
- `Papers.arxiv_2606_08455.isCConnected_Icc`, `Papers.arxiv_2606_08455.isDConnected_Icc`,
  `Papers.arxiv_2606_08455.isOConnected_Icc`,
  `Papers.arxiv_2606_08455.isConstructiveConnected_Icc`,
  `Papers.arxiv_2606_08455.isCConnected_univ_real`,
  `Papers.arxiv_2606_08455.isDConnected_univ_real`,
  `Papers.arxiv_2606_08455.isOConnected_univ_real`,
  `Papers.arxiv_2606_08455.isConstructiveConnected_univ_real`,
  `Papers.arxiv_2606_08455.isCConnected_real`, `Papers.arxiv_2606_08455.isDConnected_real`,
  `Papers.arxiv_2606_08455.isOConnected_real`,
  `Papers.arxiv_2606_08455.isConstructiveConnected_real`,
  `Papers.arxiv_2606_08455.isLocated_two_points`,
  `Papers.arxiv_2606_08455.not_isCConnected_two_points`,
  `Papers.arxiv_2606_08455.not_isDConnected_two_points`,
  `Papers.arxiv_2606_08455.not_isOConnected_two_points`,
  `Papers.arxiv_2606_08455.not_isConstructiveConnected_two_points`:
  positive witnesses on `Set.Icc a b` (`a ≤ b`), `Set.univ : Set ℝ`, and `ℝ`, and negative
  witnesses on the located two-point subspace `({0, 1} : Set ℝ)`.

## Source correspondence

- `On_constructive_connectedness_properties.tex`
  (`arXiv:2606.08455v1`), `\subsection{Types of connectedness}`:
  - C-connected, D-connected, and connected definitions (ll. 96–120);
  - Classical equivalence of the connectedness notions (l. 128);
  - Constructive implication from C-connectedness to D-connectedness (l. 129);
  - Metric inequality vs. logical negation footnote (ll. 237–238);
  - O-connected definition and constructive implication to D-connectedness (ll. 287–289, 307);
  - Preservation of connectedness under continuous mappings (l. 356).

## Formalization Notes

- In `On_constructive_connectedness_properties.tex` (`arXiv:2606.08455v1`), line 102 writes
  `$\rho(x, S) > 0$` in the definition of the metric complement $X - A$ of a subset $A$; this is a
  minor notation slip for `$\rho(x, A) > 0$`.
-/

public section

namespace Papers.arxiv_2606_08455

open Metric Set

/-! ### Four Connectedness Definitions -/

section Definitions

/-- A metric space `X` is *C-connected* if for every located closed subset `A ⊆ X` whose metric
complement `metricCompl A` is nonempty, `A` meets `closure (metricCompl A)`. -/
def IsCConnected (X : Type*) [MetricSpace X] : Prop :=
  ∀ A : Set X, IsLocated A → IsClosed A → (metricCompl A).Nonempty →
    (A ∩ closure (metricCompl A)).Nonempty

/-- Equational unfolding of `IsCConnected`. -/
theorem isCConnected_def (X : Type*) [MetricSpace X] :
    IsCConnected X ↔
      ∀ A : Set X, IsLocated A → IsClosed A → (metricCompl A).Nonempty →
        (A ∩ closure (metricCompl A)).Nonempty :=
  Iff.rfl

/-- Characterization of `IsCConnected` by located closed subsets meeting the closure of their
metric complement. -/
@[simp, grind =]
theorem isCConnected_iff {X : Type*} [MetricSpace X] :
    IsCConnected X ↔
      ∀ A : Set X, IsLocated A → IsClosed A → (metricCompl A).Nonempty →
        (A ∩ closure (metricCompl A)).Nonempty :=
  Iff.rfl

/-- Reformulation of `IsCConnected` directly in terms of `{x : X | 0 < infDist x A}` on located
subsets `A`. -/
theorem isCConnected_iff_infDist_pos {X : Type*} [MetricSpace X] :
    IsCConnected X ↔
      ∀ A : Set X, IsLocated A → IsClosed A → {x : X | 0 < infDist x A}.Nonempty →
        (A ∩ closure {x : X | 0 < infDist x A}).Nonempty := by
  refine forall_congr' fun A ↦ imp_congr_right fun hAloc ↦ ?_
  have heq : metricCompl A = {x : X | 0 < infDist x A} :=
    Set.ext fun _ ↦ hAloc.mem_metricCompl_iff_infDist_pos
  rw [heq]

/-- A metric space `X` is *D-connected* if every nonempty, open, closed, and located subset
`A ⊆ X` equals `Set.univ`. -/
def IsDConnected (X : Type*) [MetricSpace X] : Prop :=
  ∀ A : Set X, A.Nonempty → IsOpen A → IsClosed A → IsLocated A → A = Set.univ

/-- Equational unfolding of `IsDConnected`. -/
theorem isDConnected_def (X : Type*) [MetricSpace X] :
    IsDConnected X ↔
      ∀ A : Set X, A.Nonempty → IsOpen A → IsClosed A → IsLocated A → A = Set.univ :=
  Iff.rfl

/-- Characterization of `IsDConnected` by nonempty open, closed, and located subsets. -/
@[simp, grind =]
theorem isDConnected_iff {X : Type*} [MetricSpace X] :
    IsDConnected X ↔
      ∀ A : Set X, A.Nonempty → IsOpen A → IsClosed A → IsLocated A → A = Set.univ :=
  Iff.rfl

/-- A topological space `X` is *constructively connected* if whenever `A, B ⊆ X` are nonempty open
sets with `A ∪ B = Set.univ`, their intersection `A ∩ B` is nonempty. -/
def IsConstructiveConnected (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, A.Nonempty → B.Nonempty → IsOpen A → IsOpen B → A ∪ B = Set.univ →
    (A ∩ B).Nonempty

/-- Equational unfolding of `IsConstructiveConnected`. -/
theorem isConstructiveConnected_def (X : Type*) [TopologicalSpace X] :
    IsConstructiveConnected X ↔
      ∀ A B : Set X, A.Nonempty → B.Nonempty → IsOpen A → IsOpen B → A ∪ B = Set.univ →
        (A ∩ B).Nonempty :=
  Iff.rfl

/-- Characterization of `IsConstructiveConnected` by intersecting nonempty open covers. -/
@[simp, grind =]
theorem isConstructiveConnected_iff {X : Type*} [TopologicalSpace X] :
    IsConstructiveConnected X ↔
      ∀ A B : Set X, A.Nonempty → B.Nonempty → IsOpen A → IsOpen B → A ∪ B = Set.univ →
        (A ∩ B).Nonempty :=
  Iff.rfl

/-- A metric space `X` is *O-connected* if for every located open subset `A ⊆ X` whose metric
complement `metricCompl A` is nonempty, there exists `ξ ∈ closure A` with `0 < dist ξ x` for all
`x ∈ A`. -/
def IsOConnected (X : Type*) [MetricSpace X] : Prop :=
  ∀ A : Set X, IsLocated A → IsOpen A → (metricCompl A).Nonempty →
    ∃ ξ ∈ closure A, ∀ x ∈ A, 0 < dist ξ x

/-- Equational unfolding of `IsOConnected`. -/
theorem isOConnected_def (X : Type*) [MetricSpace X] :
    IsOConnected X ↔
      ∀ A : Set X, IsLocated A → IsOpen A → (metricCompl A).Nonempty →
        ∃ ξ ∈ closure A, ∀ x ∈ A, 0 < dist ξ x :=
  Iff.rfl

/-- Characterization of `IsOConnected` by closure points at positive distance from `A`. -/
@[simp, grind =]
theorem isOConnected_iff {X : Type*} [MetricSpace X] :
    IsOConnected X ↔
      ∀ A : Set X, IsLocated A → IsOpen A → (metricCompl A).Nonempty →
        ∃ ξ ∈ closure A, ∀ x ∈ A, 0 < dist ξ x :=
  Iff.rfl

/-- Reformulation of `IsOConnected` using metric inequality `ξ ≠ x` (`0 < dist ξ x`). -/
theorem isOConnected_iff_ne {X : Type*} [MetricSpace X] :
    IsOConnected X ↔
      ∀ A : Set X, IsLocated A → IsOpen A → (metricCompl A).Nonempty →
        ∃ ξ ∈ closure A, ∀ x ∈ A, ξ ≠ x := by
  simp only [isOConnected_iff, dist_pos]

/-- Reformulation of `IsOConnected` directly in terms of `{x : X | 0 < infDist x A}` on located
open subsets `A`. -/
theorem isOConnected_iff_infDist_pos {X : Type*} [MetricSpace X] :
    IsOConnected X ↔
      ∀ A : Set X, IsLocated A → IsOpen A → {x : X | 0 < infDist x A}.Nonempty →
        ∃ ξ ∈ closure A, ∀ x ∈ A, 0 < dist ξ x := by
  refine forall_congr' fun A ↦ imp_congr_right fun hAloc ↦ ?_
  have heq : metricCompl A = {x : X | 0 < infDist x A} :=
    Set.ext fun _ ↦ hAloc.mem_metricCompl_iff_infDist_pos
  rw [heq]

end Definitions

/-! ### Constructive Implications, Continuous Images, and Classical Equivalences -/

section ImplicationsAndEquivalences

/-- Every C-connected metric space is D-connected: for an inhabited, open, closed, and located
subset `A`, no point `x` can satisfy `0 < infDist x A`, whence `infDist x A = 0` and `x ∈ A`. -/
theorem IsCConnected.isDConnected {X : Type*} [MetricSpace X] (hX : IsCConnected X) :
    IsDConnected X := by
  intro A hAne hAo hAc hAloc
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  have hnot_pos : ¬ 0 < infDist x A := by
    intro hpos
    have hx_mc : x ∈ metricCompl A := hAloc.mem_metricCompl_iff_infDist_pos.mpr hpos
    obtain ⟨ξ, hξA, hξcl⟩ := hX A hAloc hAc ⟨x, hx_mc⟩
    have hcl_sub : closure (metricCompl A) ⊆ Aᶜ :=
      hAo.isClosed_compl.closure_subset_iff.mpr (metricCompl_subset_compl A)
    exact hcl_sub hξcl hξA
  have hzero : infDist x A = 0 :=
    le_antisymm (le_of_not_gt hnot_pos) (infDist_nonneg)
  have hxcl : x ∈ closure A := (Metric.mem_closure_iff_infDist_zero hAne).mpr hzero
  exact hAc.closure_eq ▸ hxcl

/-- Every O-connected metric space is D-connected: for an inhabited, open, closed, and located
subset `A`, no point `x` can satisfy `0 < infDist x A`, whence `infDist x A = 0` and `x ∈ A`. -/
theorem IsOConnected.isDConnected {X : Type*} [MetricSpace X] (hX : IsOConnected X) :
    IsDConnected X := by
  intro A hAne hAo hAc hAloc
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  have hnot_pos : ¬ 0 < infDist x A := by
    intro hpos
    have hx_mc : x ∈ metricCompl A := hAloc.mem_metricCompl_iff_infDist_pos.mpr hpos
    obtain ⟨ξ, hξcl, hξdist⟩ := hX A hAloc hAo ⟨x, hx_mc⟩
    have hξA : ξ ∈ A := hAc.closure_eq ▸ hξcl
    exact (hξdist ξ hξA).ne' (dist_self ξ)
  have hzero : infDist x A = 0 :=
    le_antisymm (le_of_not_gt hnot_pos) infDist_nonneg
  have hxcl : x ∈ closure A := (Metric.mem_closure_iff_infDist_zero hAne).mpr hzero
  exact hAc.closure_eq ▸ hxcl

/-- A topological space is constructively connected if and only if it is a `PreconnectedSpace`. -/
theorem isConstructiveConnected_iff_preconnectedSpace {X : Type*} [TopologicalSpace X] :
    IsConstructiveConnected X ↔ PreconnectedSpace X := by
  rw [isConstructiveConnected_iff, preconnectedSpace_iff_univ]
  constructor
  · intro h A B hAo hBo hAB ⟨a, _, haA⟩ ⟨b, _, hbB⟩
    obtain ⟨x, hxA, hxB⟩ := h A B ⟨a, haA⟩ ⟨b, hbB⟩ hAo hBo (univ_subset_iff.mp hAB)
    exact ⟨x, mem_univ x, hxA, hxB⟩
  · intro h A B ⟨a, haA⟩ ⟨b, hbB⟩ hAo hBo hAB
    obtain ⟨x, _, hxA, hxB⟩ :=
      h A B hAo hBo (univ_subset_iff.mpr hAB) ⟨a, mem_univ a, haA⟩ ⟨b, mem_univ b, hbB⟩
    exact ⟨x, hxA, hxB⟩

/-- A nonempty topological space is constructively connected if and only if it is a
`ConnectedSpace`. -/
theorem isConstructiveConnected_iff_connectedSpace {X : Type*} [TopologicalSpace X]
    [Nonempty X] : IsConstructiveConnected X ↔ ConnectedSpace X :=
  isConstructiveConnected_iff_preconnectedSpace.trans
    ⟨fun _ ↦ ⟨inferInstance⟩, fun h ↦ h.toPreconnectedSpace⟩

/-- Surjective continuous maps preserve constructive connectedness. -/
theorem IsConstructiveConnected.of_continuous_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsConstructiveConnected X)
    {f : X → Y} (hf : Continuous f) (hsurj : Function.Surjective f) :
    IsConstructiveConnected Y := by
  intro A B ⟨a, ha⟩ ⟨b, hb⟩ hAo hBo hAB
  obtain ⟨x₀, rfl⟩ := hsurj a
  obtain ⟨y₀, rfl⟩ := hsurj b
  have hpre_univ : f ⁻¹' A ∪ f ⁻¹' B = Set.univ := by
    rw [← preimage_union, hAB, preimage_univ]
  obtain ⟨z, hzA, hzB⟩ := hX (f ⁻¹' A) (f ⁻¹' B) ⟨x₀, ha⟩ ⟨y₀, hb⟩
    (hAo.preimage hf) (hBo.preimage hf) hpre_univ
  exact ⟨f z, hzA, hzB⟩

/-- Continuous images of constructively connected subspaces are constructively connected. -/
theorem IsConstructiveConnected.image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} (hS : IsConstructiveConnected S) {f : X → Y} (hf : ContinuousOn f S) :
    IsConstructiveConnected (f '' S) := by
  let g : S → f '' S := fun x ↦ ⟨f x.1, mem_image_of_mem f x.2⟩
  have hg_cont : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk fun x ↦ mem_image_of_mem f x.2
  have hg_surj : Function.Surjective g := by
    rintro ⟨y, x, hxS, rfl⟩
    exact ⟨⟨x, hxS⟩, rfl⟩
  exact hS.of_continuous_surjective hg_cont hg_surj

/-- The range of a continuous map from a constructively connected space is constructively
connected. -/
theorem IsConstructiveConnected.range {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsConstructiveConnected X) {f : X → Y} (hf : Continuous f) :
    IsConstructiveConnected (Set.range f) :=
  hX.of_continuous_surjective (hf.codRestrict mem_range_self) rangeFactorization_surjective

/-- Classically, a metric space is D-connected if and only if it is a `PreconnectedSpace`. -/
theorem isDConnected_iff_preconnectedSpace {X : Type*} [MetricSpace X] :
    IsDConnected X ↔ PreconnectedSpace X := by
  constructor
  · intro hX
    rw [preconnectedSpace_iff_univ]
    intro U V hUo hVo hUV ⟨a, _, haU⟩ ⟨b, _, hbV⟩
    by_contra h_empty
    have hUV_disj : Disjoint U V := Set.disjoint_iff_inter_eq_empty.mpr <| by
      ext z
      simpa [Set.Nonempty] using fun hzU hzV ↦ h_empty ⟨z, mem_univ z, hzU, hzV⟩
    have hU_compl : Uᶜ = V := by
      ext z
      refine ⟨fun hzU ↦ ?_, fun hzV hzU ↦ hUV_disj.le_bot ⟨hzU, hzV⟩⟩
      exact (hUV (mem_univ z)).resolve_left hzU
    have hUc : IsClosed U := isOpen_compl_iff.mp (hU_compl.symm ▸ hVo)
    have hUuniv : U = Set.univ :=
      hX U ⟨a, haU⟩ hUo hUc (isLocated_iff_nonempty.mpr ⟨a, haU⟩)
    rw [hUuniv, compl_univ] at hU_compl
    exact (hU_compl ▸ hbV).elim
  · intro hPre A hAne hAo hAc _
    exact @IsClopen.eq_univ X _ hPre A ⟨hAc, hAo⟩ hAne

/-- Classically, a metric space is C-connected if and only if it is a `PreconnectedSpace`. -/
theorem isCConnected_iff_preconnectedSpace {X : Type*} [MetricSpace X] :
    IsCConnected X ↔ PreconnectedSpace X := by
  refine ⟨fun hX ↦ isDConnected_iff_preconnectedSpace.mp hX.isDConnected, fun hPre ↦ ?_⟩
  intro A hAloc hAc hmc
  by_contra h_empty
  have hmc_eq : metricCompl A = Aᶜ := by
    rw [metricCompl_eq_compl_closure, hAc.closure_eq]
  have hA_sub : A ⊆ interior A := by
    intro x hxA
    have hxcl : x ∉ closure (metricCompl A) := fun hxcl ↦ h_empty ⟨x, hxA, hxcl⟩
    rw [hmc_eq, closure_compl, mem_compl_iff, not_not] at hxcl
    exact hxcl
  have hAo : IsOpen A := subset_interior_iff_isOpen.mp hA_sub
  have hAuniv : A = Set.univ := @IsClopen.eq_univ X _ hPre A ⟨hAc, hAo⟩ hAloc.nonempty
  rw [hAuniv, metricCompl_univ] at hmc
  exact not_nonempty_empty hmc

/-- Classically, a metric space is O-connected if and only if it is a `PreconnectedSpace`. -/
theorem isOConnected_iff_preconnectedSpace {X : Type*} [MetricSpace X] :
    IsOConnected X ↔ PreconnectedSpace X := by
  refine ⟨fun hX ↦ isDConnected_iff_preconnectedSpace.mp hX.isDConnected, fun hPre ↦ ?_⟩
  intro A hAloc hAo hmc
  have hA_ne_univ : A ≠ Set.univ := by
    intro hAuniv
    rw [hAuniv, metricCompl_univ] at hmc
    exact not_nonempty_empty hmc
  obtain ⟨ξ, hξcl, hξnint⟩ :=
    (@nonempty_frontier_iff X _ hPre A).mpr ⟨hAloc.nonempty, hA_ne_univ⟩
  have hξnA : ξ ∉ A := by
    rwa [hAo.interior_eq] at hξnint
  exact ⟨ξ, hξcl, fun x hx ↦ dist_pos.mpr (ne_of_mem_of_not_mem hx hξnA).symm⟩

/-- Five-way classical equivalence among C-connectedness, D-connectedness, O-connectedness,
constructive connectedness, and Mathlib's `PreconnectedSpace`. -/
theorem isCConnected_tfae {X : Type*} [MetricSpace X] :
    List.TFAE [IsCConnected X, IsDConnected X, IsOConnected X, IsConstructiveConnected X,
      PreconnectedSpace X] := by
  apply List.tfae_of_forall (b := PreconnectedSpace X)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact isCConnected_iff_preconnectedSpace
  · exact isDConnected_iff_preconnectedSpace
  · exact isOConnected_iff_preconnectedSpace
  · exact isConstructiveConnected_iff_preconnectedSpace
  · exact Iff.rfl

end ImplicationsAndEquivalences

/-! ### Subspace API Bridges for `S : Set X` -/

section SubspaceBridges

/-- A subset `A` of a metric subspace `↥S` is located if and only if its image in `X` is
located. -/
theorem isLocated_subtype_iff_image {X : Type*} [PseudoMetricSpace X] {S : Set X} {A : Set S} :
    IsLocated A ↔ IsLocated ((Subtype.val : ↥S → X) '' A) := by
  simp only [isLocated_iff_nonempty, image_nonempty]

/-- A point `x : ↥S` lies in `closure A` in the subspace `↥S` if and only if `(x : X)` lies in
`closure ((Subtype.val : ↥S → X) '' A)` in `X`. -/
theorem mem_closure_subtype_iff_image {X : Type*} [TopologicalSpace X] {S : Set X} {A : Set S}
    {x : S} : x ∈ closure A ↔ (x : X) ∈ closure ((Subtype.val : ↥S → X) '' A) :=
  closure_subtype

/-- Membership in `metricCompl A` inside a subspace `↥S` in terms of ambient distances in `X`. -/
theorem mem_metricCompl_subtype_iff {X : Type*} [PseudoMetricSpace X] {S : Set X} {A : Set S}
    {x : S} : x ∈ metricCompl A ↔ ∃ α > 0, ∀ y ∈ A, α ≤ dist (x : X) (y : X) := by
  simp only [mem_metricCompl_iff, Subtype.dist_eq]

/-- Sufficient lower-bound criterion for membership in `metricCompl A` inside a subspace `↥S`. -/
theorem mem_metricCompl_subtype_of_le_dist {X : Type*} [PseudoMetricSpace X] {S : Set X}
    {A : Set S} {x : S} {α : ℝ} (hα : 0 < α) (h : ∀ y ∈ A, α ≤ dist (x : X) (y : X)) :
    x ∈ metricCompl A :=
  mem_metricCompl_subtype_iff.mpr ⟨α, hα, h⟩

/-- Preimage of a closed ambient set `T ⊆ X` under `Subtype.val : ↥S → X` is closed in `↥S`. -/
theorem isClosed_preimage_val {X : Type*} [TopologicalSpace X] {S T : Set X} (hT : IsClosed T) :
    IsClosed ((Subtype.val : ↥S → X) ⁻¹' T) :=
  hT.preimage continuous_subtype_val

/-- Preimage of an open ambient set `T ⊆ X` under `Subtype.val : ↥S → X` is open in `↥S`. -/
theorem isOpen_preimage_val {X : Type*} [TopologicalSpace X] {S T : Set X} (hT : IsOpen T) :
    IsOpen ((Subtype.val : ↥S → X) ⁻¹' T) :=
  hT.preimage continuous_subtype_val

end SubspaceBridges

/-! ### Concrete Witnesses on `ℝ` -/

section RealWitnesses

/-- Every nonempty closed bounded interval `Set.Icc a b` (`a ≤ b`) in `ℝ` is C-connected. -/
theorem isCConnected_Icc {a b : ℝ} (hab : a ≤ b) : IsCConnected (Icc a b) :=
  isCConnected_iff_preconnectedSpace.mpr
    (Subtype.connectedSpace (isConnected_Icc hab)).toPreconnectedSpace

/-- Every nonempty closed bounded interval `Set.Icc a b` (`a ≤ b`) in `ℝ` is D-connected. -/
theorem isDConnected_Icc {a b : ℝ} (hab : a ≤ b) : IsDConnected (Icc a b) :=
  (isCConnected_Icc hab).isDConnected

/-- Every nonempty closed bounded interval `Set.Icc a b` (`a ≤ b`) in `ℝ` is O-connected. -/
theorem isOConnected_Icc {a b : ℝ} (hab : a ≤ b) : IsOConnected (Icc a b) :=
  isOConnected_iff_preconnectedSpace.mpr
    (Subtype.connectedSpace (isConnected_Icc hab)).toPreconnectedSpace

/-- Every nonempty closed bounded interval `Set.Icc a b` (`a ≤ b`) in `ℝ` is constructively
connected. -/
theorem isConstructiveConnected_Icc {a b : ℝ} (hab : a ≤ b) :
    IsConstructiveConnected (Icc a b) := by
  have : ConnectedSpace (Icc a b) := Subtype.connectedSpace (isConnected_Icc hab)
  exact isConstructiveConnected_iff_connectedSpace.mpr ‹ConnectedSpace (Icc a b)›

/-- The universal subspace `Set.univ : Set ℝ` is C-connected. -/
theorem isCConnected_univ_real : IsCConnected (Set.univ : Set ℝ) :=
  isCConnected_iff_preconnectedSpace.mpr (Subtype.preconnectedSpace isPreconnected_univ)

/-- The universal subspace `Set.univ : Set ℝ` is D-connected. -/
theorem isDConnected_univ_real : IsDConnected (Set.univ : Set ℝ) :=
  isCConnected_univ_real.isDConnected

/-- The universal subspace `Set.univ : Set ℝ` is O-connected. -/
theorem isOConnected_univ_real : IsOConnected (Set.univ : Set ℝ) :=
  isOConnected_iff_preconnectedSpace.mpr (Subtype.preconnectedSpace isPreconnected_univ)

/-- The universal subspace `Set.univ : Set ℝ` is constructively connected. -/
theorem isConstructiveConnected_univ_real : IsConstructiveConnected (Set.univ : Set ℝ) :=
  isConstructiveConnected_iff_preconnectedSpace.mpr (Subtype.preconnectedSpace isPreconnected_univ)

/-- The real line `ℝ` is C-connected. -/
theorem isCConnected_real : IsCConnected ℝ :=
  isCConnected_iff_preconnectedSpace.mpr inferInstance

/-- The real line `ℝ` is D-connected. -/
theorem isDConnected_real : IsDConnected ℝ :=
  isCConnected_real.isDConnected

/-- The real line `ℝ` is O-connected. -/
theorem isOConnected_real : IsOConnected ℝ :=
  isOConnected_iff_preconnectedSpace.mpr inferInstance

/-- The real line `ℝ` is constructively connected. -/
theorem isConstructiveConnected_real : IsConstructiveConnected ℝ :=
  isConstructiveConnected_iff_preconnectedSpace.mpr inferInstance

/-- The two-point subset `{0, 1} ⊆ ℝ` is located. -/
theorem isLocated_two_points : IsLocated ({0, 1} : Set ℝ) :=
  (isLocated_singleton (1 : ℝ)).mono (subset_insert (0 : ℝ) {1})

/-- Negative witness: the located two-point subspace `({0, 1} : Set ℝ)` is not D-connected. -/
theorem not_isDConnected_two_points : ¬ IsDConnected ({0, 1} : Set ℝ) := by
  intro hD
  let p0 : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
  let p1 : ({0, 1} : Set ℝ) := ⟨1, by simp⟩
  let A : Set ({0, 1} : Set ℝ) := {p0}
  have hAo : IsOpen A := by
    have hEq : A = (Subtype.val : ↥({0, 1} : Set ℝ) → ℝ) ⁻¹' Iio (1 / 2) := by
      ext ⟨x, hx⟩
      simp only [A, p0, mem_singleton_iff, Subtype.mk.injEq, mem_preimage, mem_Iio]
      rcases hx with rfl | rfl <;> norm_num
    rw [hEq]
    exact isOpen_preimage_val isOpen_Iio
  have hAuniv : A = Set.univ :=
    hD A (singleton_nonempty p0) hAo isClosed_singleton (isLocated_singleton p0)
  have hp1_mem : p1 ∈ A := hAuniv ▸ mem_univ p1
  have h10 : (1 : ℝ) = 0 := congrArg Subtype.val (mem_singleton_iff.mp hp1_mem)
  norm_num at h10

/-- Negative witness: the located two-point subspace `({0, 1} : Set ℝ)` is not C-connected. -/
theorem not_isCConnected_two_points : ¬ IsCConnected ({0, 1} : Set ℝ) :=
  fun h ↦ not_isDConnected_two_points h.isDConnected

/-- Negative witness: the located two-point subspace `({0, 1} : Set ℝ)` is not O-connected. -/
theorem not_isOConnected_two_points : ¬ IsOConnected ({0, 1} : Set ℝ) :=
  fun h ↦ not_isDConnected_two_points h.isDConnected

/-- Negative witness: the located two-point subspace `({0, 1} : Set ℝ)` is not constructively
connected. -/
theorem not_isConstructiveConnected_two_points :
    ¬ IsConstructiveConnected ({0, 1} : Set ℝ) := by
  intro hC
  let A : Set ({0, 1} : Set ℝ) := (Subtype.val : ↥({0, 1} : Set ℝ) → ℝ) ⁻¹' Iio (1 / 2)
  let B : Set ({0, 1} : Set ℝ) := (Subtype.val : ↥({0, 1} : Set ℝ) → ℝ) ⁻¹' Ioi (1 / 2)
  have hAne : A.Nonempty := ⟨⟨0, by simp⟩, by norm_num [A]⟩
  have hBne : B.Nonempty := ⟨⟨1, by simp⟩, by norm_num [B]⟩
  have hAB : A ∪ B = Set.univ := by
    ext ⟨x, hx⟩
    simp only [A, B, mem_union, mem_preimage, mem_Iio, mem_Ioi, mem_univ, iff_true]
    rcases hx with rfl | rfl <;> norm_num
  obtain ⟨⟨x, _⟩, hxA, hxB⟩ :=
    hC A B hAne hBne (isOpen_preimage_val isOpen_Iio) (isOpen_preimage_val isOpen_Ioi) hAB
  simp only [A, B, mem_preimage, mem_Iio, mem_Ioi] at hxA hxB
  linarith

end RealWitnesses

end Papers.arxiv_2606_08455
