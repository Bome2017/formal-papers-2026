module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Melodia, "Groupoid Homology and
   Classifying-Space Homology Are Not Isomorphic", arXiv:2602.13375 (v3),
   https://arxiv.org/abs/2602.13375v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.AmpleGroupoid.Basic
public import PaperLib.Topology.CategoryTheory.Basic
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2602_13375.Pushforward
public import TauCeti.Topology.CategoryTheory.Nerve

import Mathlib.Data.Set.Prod
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Instances.CantorSpace
import TauCeti.Topology.IsLocalHomeomorph

/-!
# Groupoid Homology via Pushforward and the Moore Complex

This module formalizes Section 2 of
`melodia-groupoid-homology-arxiv.tex` (`arXiv:2602.13375` v3),
building on `Papers.arxiv_2602_13375.Pushforward`, in Lean with standard Lean axioms:

1. **Étale and ample groupoids**:
   `HasCompactOpenBasis`, `IsPaperEtaleGroupoid`, `IsPaperAmpleGroupoid`, bridges to
   `CategoryTheory.IsEtaleCategory` and `AmpleGroupoid`, bisection neighborhoods, and the unit and
   discrete-group examples (`ex_unit_discrete_group`, `ex_unit_space`, `ex_unit_cantor`,
   `ex_unit_real`).
2. **Coface identities, simplicial spaces, and topological nerves**:
   `lem_coface`, `simplicialSpace_iso_of_levelwise_homeo`, `lem_nerve`, `t2Space_composableArrows`,
   `isLocalHomeomorph_topologicalNerve_map`, `isLocalHomeomorph_topologicalNerve_δ`,
   `lem_nervefacts_lch`, `lem_nervefacts_face`, and `lem_nervefacts`.
3. **Pushforward and the Moore complex**:
   re-exported pushforward lemmas (`compactlySupported_int_locallyConstant_fiberSum`,
   `lem_pushforward`, `lem_pushforward_homeomorph`), `matuiSimplicialObj`, `matuiMooreComplex`,
   `matuiHomology`, `mooreComplex_specification`, and `lem_boundary`.

## Main declarations

- `Papers.arxiv_2602_13375.HasCompactOpenBasis`,
  `Papers.arxiv_2602_13375.IsPaperEtaleGroupoid`,
  `Papers.arxiv_2602_13375.IsPaperAmpleGroupoid`,
  `Papers.arxiv_2602_13375.isPaperAmpleGroupoid_iff_ampleGroupoid`.
- `Papers.arxiv_2602_13375.ex_unit_discrete_group`, `Papers.arxiv_2602_13375.ex_unit_space`,
  `Papers.arxiv_2602_13375.ex_unit_cantor`, `Papers.arxiv_2602_13375.ex_unit_real`.
- `Papers.arxiv_2602_13375.lem_coface`,
  `Papers.arxiv_2602_13375.simplicialSpace_iso_of_levelwise_homeo`,
  `Papers.arxiv_2602_13375.lem_nerve`, `Papers.arxiv_2602_13375.lem_nervefacts_lch`,
  `Papers.arxiv_2602_13375.lem_nervefacts_face`, `Papers.arxiv_2602_13375.lem_nervefacts`.
- `Papers.arxiv_2602_13375.matuiSimplicialObj`, `Papers.arxiv_2602_13375.matuiMooreComplex`,
  `Papers.arxiv_2602_13375.matuiHomology`,
  `Papers.arxiv_2602_13375.mooreComplex_specification`, `Papers.arxiv_2602_13375.lem_boundary`.

## Source correspondence

- Source file: `melodia-groupoid-homology-arxiv.tex`
  (`arXiv:2602.13375v3`)
  - `\label{def:groupoid}`, `\label{def:etale}` (lines 183--203): `HasCompactOpenBasis`,
    `IsPaperEtaleGroupoid`, `IsPaperAmpleGroupoid`, `isPaperAmpleGroupoid_iff_ampleGroupoid`.
  - `\label{ex:unit}` (lines 204--212): `ex_unit_discrete_group`, `ex_unit_space`,
    `ex_unit_cantor`, `ex_unit_real`.
  - `\label{lem:coface}`, `\label{lem:nerve}`
    (lines 219--344): `lem_coface`, `simplicialSpace_iso_of_levelwise_homeo`, `lem_nerve`.
  - `\label{lem:nervefacts}` (lines 346--403): `lem_nervefacts_lch`, `lem_nervefacts_face`,
    `lem_nervefacts`.
  - `\label{def:moore}`, `\label{def:homology}` (lines 495--553):
    `matuiSimplicialObj`, `matuiMooreComplex`, `matuiHomology`, `mooreComplex_specification`,
    `lem_boundary`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_13375

open CategoryTheory CategoryTheory.Limits Opposite Set Topology
open scoped CompactlySupported Simplicial

universe u v

section EtaleAndAmple

/-- A topological space has a basis of compact open sets. -/
@[expose] def HasCompactOpenBasis (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ ℬ : Set (Set X), TopologicalSpace.IsTopologicalBasis ℬ ∧ ∀ B ∈ ℬ, IsCompact B ∧ IsOpen B

/-- Definitional unfolding of `HasCompactOpenBasis`. -/
theorem hasCompactOpenBasis_def (X : Type*) [TopologicalSpace X] :
    HasCompactOpenBasis X =
      (∃ ℬ : Set (Set X), TopologicalSpace.IsTopologicalBasis ℬ ∧ ∀ B ∈ ℬ, IsCompact B ∧
        IsOpen B) :=
  rfl

/-- Characterization of `HasCompactOpenBasis`. -/
@[simp, grind =]
theorem hasCompactOpenBasis_iff {X : Type*} [TopologicalSpace X] :
    HasCompactOpenBasis X ↔
      ∃ ℬ : Set (Set X), TopologicalSpace.IsTopologicalBasis ℬ ∧ ∀ B ∈ ℬ, IsCompact B ∧ IsOpen B :=
  Iff.rfl

private theorem hasCompactOpenBasis_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : HasCompactOpenBasis X) :
    HasCompactOpenBasis Y := by
  obtain ⟨ℬ, hBasis, hCO⟩ := hX
  refine ⟨(fun B : Set X ↦ e '' B) '' ℬ,
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨B, hB, rfl⟩; exact e.isOpenMap B (hCO B hB).2) fun y U hyU hUo ↦ ?_,
    by rintro _ ⟨B, hB, rfl⟩; exact ⟨(hCO B hB).1.image e.continuous, e.isOpenMap B (hCO B hB).2⟩⟩
  obtain ⟨B, hB, hxyB, hBU⟩ := hBasis.mem_nhds_iff.mp
    ((hUo.preimage e.continuous).mem_nhds (show e.symm y ∈ e ⁻¹' U by simpa using hyU))
  refine ⟨e '' B, ⟨B, hB, rfl⟩, ⟨e.symm y, hxyB, e.apply_symm_apply y⟩, ?_⟩
  rintro _ ⟨x, hxB, rfl⟩
  exact hBU hxB

private theorem hasCompactOpenBasis_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : HasCompactOpenBasis X ↔ HasCompactOpenBasis Y :=
  ⟨hasCompactOpenBasis_of_homeomorph e, hasCompactOpenBasis_of_homeomorph e.symm⟩

/-- Paper definition of an étale groupoid: a locally compact Hausdorff
topological groupoid whose range map `Quiver.Total.right` is a local homeomorphism. -/
@[expose] def IsPaperEtaleGroupoid (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] : Prop :=
  TauCeti.IsTopologicalGroupoid G ∧ LocallyCompactSpace (Quiver.Total G) ∧
    T2Space (Quiver.Total G) ∧ IsLocalHomeomorph (Quiver.Total.right : Quiver.Total G → G)

/-- Definitional unfolding of `IsPaperEtaleGroupoid`. -/
theorem isPaperEtaleGroupoid_def (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] :
    IsPaperEtaleGroupoid G = (TauCeti.IsTopologicalGroupoid G ∧
      LocallyCompactSpace (Quiver.Total G) ∧ T2Space (Quiver.Total G) ∧
      IsLocalHomeomorph (Quiver.Total.right : Quiver.Total G → G)) := rfl

/-- Characterization of `IsPaperEtaleGroupoid`. -/
@[simp, grind =]
theorem isPaperEtaleGroupoid_iff {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] :
    IsPaperEtaleGroupoid G ↔ TauCeti.IsTopologicalGroupoid G ∧
      LocallyCompactSpace (Quiver.Total G) ∧ T2Space (Quiver.Total G) ∧
      IsLocalHomeomorph (Quiver.Total.right : Quiver.Total G → G) := Iff.rfl

/-- Underlying topological groupoid instance from `IsPaperEtaleGroupoid`. -/
theorem IsPaperEtaleGroupoid.isTopologicalGroupoid {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] (hG : IsPaperEtaleGroupoid G) :
    TauCeti.IsTopologicalGroupoid G := hG.1

/-- Underlying topological category instance from `IsPaperEtaleGroupoid`. -/
theorem IsPaperEtaleGroupoid.isTopologicalCategory {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] (hG : IsPaperEtaleGroupoid G) :
    IsTopologicalCategory G := let _ := hG.1; inferInstance

/-- Total-arrow local compactness from `IsPaperEtaleGroupoid`. -/
theorem IsPaperEtaleGroupoid.locallyCompactSpace_total {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] (hG : IsPaperEtaleGroupoid G) :
    LocallyCompactSpace (Quiver.Total G) := hG.2.1

/-- Total-arrow Hausdorffness from `IsPaperEtaleGroupoid`. -/
theorem IsPaperEtaleGroupoid.t2Space_total {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] (hG : IsPaperEtaleGroupoid G) :
    T2Space (Quiver.Total G) := hG.2.2.1

/-- Bridge from `IsPaperEtaleGroupoid` to `IsLocalHomeomorph` of the source map. -/
theorem IsPaperEtaleGroupoid.isLocalHomeomorph_source {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] (hG : IsPaperEtaleGroupoid G) :
    IsLocalHomeomorph (Quiver.Total.left : Quiver.Total G → G) :=
  let _ := hG.1; (TauCeti.IsTopologicalGroupoid.isLocalHomeomorph_source_iff_target G).mpr hG.2.2.2

/-- Bridge from `IsPaperEtaleGroupoid` to `CategoryTheory.IsEtaleCategory`. -/
theorem IsPaperEtaleGroupoid.isEtaleCategory {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] (hG : IsPaperEtaleGroupoid G) :
    IsEtaleCategory G :=
  let _ := hG.1; (CategoryTheory.isEtaleCategory_iff_isLocalHomeomorph_target G).mpr hG.2.2.2

/-- Bridge from `IsPaperEtaleGroupoid` to `AmpleGroupoid.IsEtaleGroupoid`. -/
theorem IsPaperEtaleGroupoid.isEtaleGroupoid {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] (hG : IsPaperEtaleGroupoid G) :
    AmpleGroupoid.IsEtaleGroupoid G :=
  { __ := hG.1, isLocalHomeomorph_source := hG.isLocalHomeomorph_source }

/-- Every arrow of an étale groupoid lies in an open bisection (`\label{def:etale}`, L199--200). -/
theorem IsPaperEtaleGroupoid.exists_bisection_mem {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] (hG : IsPaperEtaleGroupoid G)
    (γ : Quiver.Total G) : ∃ U : AmpleGroupoid.Bisection G, γ ∈ U := by
  obtain ⟨U₁, hU₁n, hU₁inj⟩ :=
    isLocallyInjective_iff_nhds.mp hG.isLocalHomeomorph_source.isLocallyInjective γ
  obtain ⟨V₁, hV₁U₁, hV₁o, hγV₁⟩ := mem_nhds_iff.mp hU₁n
  obtain ⟨U₂, hU₂n, hU₂inj⟩ := isLocallyInjective_iff_nhds.mp hG.2.2.2.isLocallyInjective γ
  obtain ⟨V₂, hV₂U₂, hV₂o, hγV₂⟩ := mem_nhds_iff.mp hU₂n
  exact ⟨⟨V₁ ∩ V₂, hV₁o.inter hV₂o, hU₁inj.mono (inter_subset_left.trans hV₁U₁),
    hU₂inj.mono (inter_subset_right.trans hV₂U₂)⟩, hγV₁, hγV₂⟩

/-- Paper definition of an ample groupoid: an étale groupoid whose unit
space has a basis of compact open sets. -/
@[expose] def IsPaperAmpleGroupoid (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] : Prop := IsPaperEtaleGroupoid G ∧ HasCompactOpenBasis G

/-- Definitional unfolding of `IsPaperAmpleGroupoid`. -/
theorem isPaperAmpleGroupoid_def (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] :
    IsPaperAmpleGroupoid G = (IsPaperEtaleGroupoid G ∧ HasCompactOpenBasis G) := rfl

/-- Characterization of `IsPaperAmpleGroupoid`. -/
@[simp, grind =]
theorem isPaperAmpleGroupoid_iff {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] :
    IsPaperAmpleGroupoid G ↔ IsPaperEtaleGroupoid G ∧ HasCompactOpenBasis G := Iff.rfl

/-- Equivalence between the unit-space compact-open-basis definition of ample groupoids and
`AmpleGroupoid.IsAmpleGroupoid` (plus Hausdorff total arrows). -/
theorem isPaperAmpleGroupoid_iff_ampleGroupoid (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] :
    IsPaperAmpleGroupoid G ↔ AmpleGroupoid.IsAmpleGroupoid G ∧ T2Space (Quiver.Total G) := by
  constructor
  · rintro ⟨hEt, ℬ, hBasis, hCO⟩
    let _ := hEt.1
    let _ := hEt.t2Space_total
    let _ := hEt.isEtaleGroupoid
    refine ⟨{ __ := hEt.isEtaleGroupoid, isTopologicalBasis_compactOpenBisections := ?_ },
      hEt.t2Space_total⟩
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ hU ↦ hU.2.1) fun γ Ω hγΩ hΩo ↦ ?_
    obtain ⟨B, hγB⟩ := hEt.exists_bisection_mem γ
    obtain ⟨e, hγe, heq⟩ := hEt.2.2.2 γ
    have heq' : ∀ δ, Quiver.Total.right δ = e δ := fun δ ↦ congrFun heq δ
    let U : Set (Quiver.Total G) := Ω ∩ (B : Set (Quiver.Total G)) ∩ e.source
    have hUo : IsOpen U := (hΩo.inter B.isOpen).inter e.open_source
    have hγU : γ ∈ U := ⟨⟨hγΩ, hγB⟩, hγe⟩
    have hUe : U ⊆ e.source := inter_subset_right
    have heU_open : IsOpen (e '' U) := (e.isOpen_image_iff_of_subset_source hUe).mpr hUo
    have hγeU : Quiver.Total.right γ ∈ e '' U := by rw [heq' γ]; exact ⟨γ, hγU, rfl⟩
    obtain ⟨V, hVℬ, hrγV, hVeU⟩ := hBasis.mem_nhds_iff.mp (heU_open.mem_nhds hγeU)
    obtain ⟨hVc, hVo⟩ := hCO V hVℬ
    let W : Set (Quiver.Total G) := U ∩ Quiver.Total.right ⁻¹' V
    have hW_eq : W = e.symm '' V := by
      ext δ
      refine ⟨fun ⟨hδU, hδV⟩ ↦ ⟨e δ, by rwa [← heq' δ], e.left_inv (hUe hδU)⟩, ?_⟩
      rintro ⟨x, hxV, rfl⟩
      obtain ⟨u, huU, hux⟩ := hVeU hxV
      rw [show e.symm x = u by rw [← hux, e.left_inv (hUe huU)]]
      exact ⟨huU, by rw [Set.mem_preimage, heq' u, hux]; exact hxV⟩
    have hW_comp : IsCompact W := hW_eq ▸ hVc.image_of_continuousOn
      (e.continuousOn_symm.mono
        (hVeU.trans (Set.image_subset_iff.mpr fun _ hx ↦ e.map_source (hUe hx))))
    refine ⟨W, ⟨hW_comp, hUo.inter (hVo.preimage TauCeti.IsTopologicalGroupoid.continuous_target),
      B.injOn_source.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_right)),
      B.injOn_target.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_right))⟩,
      ⟨hγU, hrγV⟩, inter_subset_left.trans (inter_subset_left.trans inter_subset_left)⟩
  · rintro ⟨hAmp, hT2⟩
    let _ := hAmp
    let _ := hT2
    refine ⟨⟨hAmp.toIsEtaleGroupoid.toIsTopologicalGroupoid,
      AmpleGroupoid.locallyCompactSpace_total,
      hT2, AmpleGroupoid.isLocalHomeomorph_target⟩,
      Set.ofPred fun K : Set G ↦ IsCompact K ∧ IsOpen K, ?_, fun _ hK ↦ hK⟩
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ hK ↦ hK.2) fun x V hxV hVo ↦ ?_
    have hpre : IsOpen (Quiver.Total.left ⁻¹' V ∩ AmpleGroupoid.unitSpace G) :=
      (hVo.preimage TauCeti.IsTopologicalGroupoid.continuous_source).inter
        AmpleGroupoid.isOpen_unitSpace
    obtain ⟨U, hU, hxU, hUV⟩ :=
      (AmpleGroupoid.IsAmpleGroupoid.isTopologicalBasis_compactOpenBisections (C :=
        G)).mem_nhds_iff.mp (hpre.mem_nhds ⟨hxV, AmpleGroupoid.unitArrow_mem_unitSpace x⟩)
    refine ⟨Quiver.Total.left '' U,
      ⟨hU.1.image TauCeti.IsTopologicalGroupoid.continuous_source,
        AmpleGroupoid.isOpenMap_source U hU.2.1⟩,
      ⟨AmpleGroupoid.unitArrow x, hxU, rfl⟩, ?_⟩
    rintro _ ⟨γ, hγU, rfl⟩
    exact (hUV hγU).1

end EtaleAndAmple

section Examples

/-- Example `\label{it:ex-group}`: every discrete group is an ample groupoid. -/
theorem ex_unit_discrete_group (Γ : Type*) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] :
    IsPaperAmpleGroupoid (SingleObj Γ) := by
  have _ : T2Space (Quiver.Total (SingleObj Γ)) := inferInstance
  exact (isPaperAmpleGroupoid_iff_ampleGroupoid (SingleObj Γ)).mpr ⟨inferInstance, inferInstance⟩

/-- Example `\label{it:ex-unit}`: every locally compact Hausdorff space forms an étale unit
groupoid, which is ample if and only if the space has a basis of compact open sets. -/
theorem ex_unit_space (X : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] :
    IsPaperEtaleGroupoid (Discrete X) ∧
      (IsPaperAmpleGroupoid (Discrete X) ↔ HasCompactOpenBasis X) := by
  have hLC : LocallyCompactSpace (Quiver.Total (Discrete X)) :=
    (TauCeti.UnitGroupoid.arrowHomeomorph X).symm.locallyCompactSpace_iff.mp inferInstance
  have hEt : IsPaperEtaleGroupoid (Discrete X) :=
    ⟨TauCeti.UnitGroupoid.isTopologicalGroupoid X, hLC,
      TauCeti.UnitGroupoid.instT2SpaceArrows X, TauCeti.UnitGroupoid.isLocalHomeomorph_target X⟩
  refine ⟨hEt, ?_⟩
  rw [isPaperAmpleGroupoid_iff]
  exact ⟨fun h ↦ (hasCompactOpenBasis_congr (TauCeti.UnitGroupoid.objectHomeomorph X)).mp h.2,
    fun h ↦ ⟨hEt, (hasCompactOpenBasis_congr (TauCeti.UnitGroupoid.objectHomeomorph X)).mpr h⟩⟩

/-- Example `\label{it:ex-unit}` (Cantor space): the Cantor unit groupoid `Discrete (ℕ → Bool)`
is ample. -/
theorem ex_unit_cantor : IsPaperAmpleGroupoid (Discrete (ℕ → Bool)) := by
  refine (ex_unit_space (ℕ → Bool)).2.mpr
    ⟨Set.range (PiNat.wordCylinder : List Bool → Set (ℕ → Bool)), ?_,
      by rintro _ ⟨w, rfl⟩; exact ⟨(PiNat.isClopen_wordCylinder w).isClosed.isCompact,
        PiNat.isOpen_wordCylinder w⟩⟩
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨w, rfl⟩; exact PiNat.isOpen_wordCylinder w) fun x U hxU hUo ↦ ?_
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.mp hUo x hxU
  let N : ℕ := I.sup Nat.succ
  let w : List Bool := List.ofFn fun i : Fin N ↦ x i
  refine ⟨PiNat.wordCylinder w, ⟨w, rfl⟩,
    PiNat.mem_wordCylinder_iff.mpr fun i _ ↦ by simp [w], fun y hy ↦ hIU fun i hiI ↦ ?_⟩
  have hlen : i < w.length := by
    rw [List.length_ofFn]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup hiI)
  rw [PiNat.mem_wordCylinder_iff.mp hy i hlen, show w[i] = x i by simp [w]]
  exact (hu i hiI).2

/-- Example `\label{it:ex-real}`: the unit groupoid `Discrete ℝ` is étale but not ample, because
`ℝ` admits no nonempty compact open subset. -/
theorem ex_unit_real :
    IsPaperEtaleGroupoid (Discrete ℝ) ∧ ¬ IsPaperAmpleGroupoid (Discrete ℝ) := by
  refine ⟨(ex_unit_space ℝ).1, fun hAmp ↦ ?_⟩
  obtain ⟨ℬ, hBasis, hCO⟩ := (ex_unit_space ℝ).2.mp hAmp
  obtain ⟨B, hBℬ, h0B, _⟩ := hBasis.mem_nhds_iff.mp (isOpen_univ.mem_nhds (Set.mem_univ (0 : ℝ)))
  obtain ⟨hBc, hBo⟩ := hCO B hBℬ
  have huniv : B = Set.univ := by
    ext y
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hIcc : Set.Icc (min 0 y) (max 0 y) ⊆ B :=
      isPreconnected_Icc.subset_left_of_subset_union hBo hBc.isClosed.isOpen_compl
        disjoint_compl_right (fun _ _ ↦ em _) ⟨0, ⟨min_le_left 0 y, le_max_left 0 y⟩, h0B⟩
    exact hIcc ⟨min_le_right 0 y, le_max_right 0 y⟩
  have hcov : Set.univ ⊆ ⋃ n : ℕ, Set.Ioo (-(n : ℝ)) (n : ℝ) := fun x _ ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact Set.mem_iUnion.mpr ⟨n, by linarith [(abs_lt.mp hn).1], (abs_lt.mp hn).2⟩
  obtain ⟨s, hs⟩ := (huniv ▸ hBc).elim_finite_subcover (fun n : ℕ ↦ Set.Ioo (-(n : ℝ)) (n : ℝ))
    (fun _ ↦ isOpen_Ioo) hcov
  obtain ⟨n, hns, hlt⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ ((s.sup id + 1 : ℕ) : ℝ)))
  have hle : (n : ℝ) ≤ ((s.sup id + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.le_sup (f := id) hns).trans (Nat.le_succ _)
  exact absurd hlt.2 (not_lt.mpr hle)

end Examples

section SimplicialAndNerve

/-- Coface identity: for `n ≥ 2` (written `n + 2`) and `0 ≤ i < j ≤ n + 2`,
`δ_j ∘ δ_i = δ_i ∘ δ_{j - 1}` in `SimplexCategory`. -/
theorem lem_coface {n : ℕ} (i j : Fin (n + 3)) (hij : i < j) :
    SimplexCategory.δ (i.castPred (Fin.ne_last_of_lt hij)) ≫ SimplexCategory.δ j =
      SimplexCategory.δ (j.pred (Fin.ne_zero_of_lt hij)) ≫ SimplexCategory.δ i := by
  have hlt : (i.castPred (Fin.ne_last_of_lt hij)).castSucc < j := by
    simpa [Fin.castSucc_castPred] using hij
  simpa [Fin.castSucc_castPred] using SimplexCategory.δ_comp_δ' hlt

/-- A morphism of simplicial spaces whose level maps are homeomorphisms is an isomorphism. -/
theorem simplicialSpace_iso_of_levelwise_homeo {L L' : SimplicialObject TopCat.{u}}
    (f : L ⟶ L')
    (hf : ∀ n : ℕ, ∃ e : (L _⦋n⦌) ≃ₜ (L' _⦋n⦌),
      ∀ x, e x = f.app (Opposite.op ⦋n⦌) x) :
    IsIso f := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro Δ
  obtain ⟨e, he⟩ := hf Δ.unop.len
  have hhom : f.app Δ = (TopCat.isoOfHomeo e).hom := by
    ext x
    exact (he x).symm
  rw [hhom]
  infer_instance

/-- Nerve simplicial-space properties and face identity: `topologicalNerve G`
is a simplicial space satisfying the simplicial face identity for any category `G` with a topology
on `Quiver.Total G` (in particular, for every topological groupoid). -/
theorem lem_nerve (G : Type*) [Category G] [TopologicalSpace (Quiver.Total G)] :
    (∀ {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ'),
      Continuous ((TauCeti.topologicalNerve G).map θ)) ∧
    (∀ Δ : SimplexCategoryᵒᵖ,
      (TauCeti.topologicalNerve G).map (𝟙 Δ) = 𝟙 _) ∧
    (∀ {Δ Δ' Δ'' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') (θ' : Δ' ⟶ Δ''),
      (TauCeti.topologicalNerve G).map (θ ≫ θ') =
        (TauCeti.topologicalNerve G).map θ ≫ (TauCeti.topologicalNerve G).map θ') ∧
    (∀ {n : ℕ} (i j : Fin (n + 3)) (hij : i < j),
      SimplicialObject.δ (TauCeti.topologicalNerve G) j ≫
          SimplicialObject.δ (TauCeti.topologicalNerve G)
            (i.castPred (Fin.ne_last_of_lt hij)) =
        SimplicialObject.δ (TauCeti.topologicalNerve G) i ≫
          SimplicialObject.δ (TauCeti.topologicalNerve G)
            (j.pred (Fin.ne_zero_of_lt hij))) := by
  refine ⟨fun θ ↦ ((TauCeti.topologicalNerve G).map θ).hom.continuous,
    fun Δ ↦ (TauCeti.topologicalNerve G).map_id Δ,
    fun θ θ' ↦ (TauCeti.topologicalNerve G).map_comp θ θ', ?_⟩
  intro n i j hij
  have hcf := congrArg (fun φ : ⦋n⦌ ⟶ ⦋n + 2⦌ ↦ (TauCeti.topologicalNerve G).map φ.op)
    (lem_coface i j hij)
  simpa [SimplicialObject.δ, CategoryTheory.op_comp, Functor.map_comp] using hcf

/-- Part (1) of `\label{lem:nervefacts}`: for an ample groupoid `G`, every nerve level `G_n` is
locally compact, Hausdorff, and totally disconnected. -/
theorem lem_nervefacts_lch (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] (hG : IsPaperAmpleGroupoid G) (n : ℕ) :
    LocallyCompactSpace ((TauCeti.topologicalNerve G) _⦋n⦌) ∧
      T2Space ((TauCeti.topologicalNerve G) _⦋n⦌) ∧
      TotallyDisconnectedSpace ((TauCeti.topologicalNerve G) _⦋n⦌) := by
  obtain ⟨hAmp, hT2_total⟩ := (isPaperAmpleGroupoid_iff_ampleGroupoid G).mp hG
  let _ : AmpleGroupoid.IsAmpleGroupoid G := hAmp
  let _ : T2Space (Quiver.Total G) := hT2_total
  have _ := hG.1.1
  have _ := hG.1.isTopologicalCategory
  have _ := hG.1.locallyCompactSpace_total
  have _ := AmpleGroupoid.t2Space_objects (C := G)
  have _ := AmpleGroupoid.locallyCompactSpace_objects (C := G)
  have _ := AmpleGroupoid.zeroDimensionalSpace_total (C := G)
  have _ := AmpleGroupoid.zeroDimensionalSpace_objects (C := G)
  change LocallyCompactSpace (ComposableArrows G n) ∧
    T2Space (ComposableArrows G n) ∧ TotallyDisconnectedSpace (ComposableArrows G n)
  induction n with
  | zero =>
    let e := ComposableArrows.zeroHomeomorphOfIsTopologicalCategory G
    exact ⟨e.symm.locallyCompactSpace_iff.mp inferInstance, e.symm.t2Space,
      e.symm.totallyDisconnectedSpace⟩
  | succ n ih =>
    rcases ih with ⟨_, _, _⟩
    let S := {p : Quiver.Total G × ComposableArrows G n // p.1.right = p.2.left}
    have hS_closed :
        IsClosed (Set.ofPred fun p : Quiver.Total G × ComposableArrows G n ↦
          p.1.right = p.2.left) :=
      isClosed_eq (IsTopologicalCategory.continuous_target.comp continuous_fst)
        ((ComposableArrows.continuous_obj IsTopologicalCategory.continuous_source 0).comp
          continuous_snd)
    have _ : LocallyCompactSpace S := hS_closed.locallyCompactSpace
    let e := ComposableArrows.precompHomeomorphOfIsTopologicalCategory G n
    exact ⟨e.symm.locallyCompactSpace_iff.mp inferInstance, e.symm.t2Space,
      e.symm.totallyDisconnectedSpace⟩

/-- If `Quiver.Total C` is Hausdorff, then every simplex space `ComposableArrows C n` of the
topological nerve is Hausdorff. -/
theorem t2Space_composableArrows (C : Type u) [Category.{v} C]
    [TopologicalSpace (Quiver.Total C)] [T2Space (Quiver.Total C)] (n : ℕ) :
    T2Space (ComposableArrows C n) where
  t2 F G hFG := by
    have hex : ∃ i j : Fin (n + 1), ∃ hij : i ≤ j,
        F.totalArrow i j hij ≠ G.totalArrow i j hij := by
      by_contra h; push Not at h; exact hFG (ComposableArrows.ext_of_totalArrow h)
    obtain ⟨i, j, hij, hne⟩ := hex
    obtain ⟨U, V, hUo, hVo, hFU, hGV, hUV⟩ := t2_separation hne
    have hc := ComposableArrows.continuous_totalArrow (C := C) (n := n) i j hij
    exact ⟨_, _, hUo.preimage hc, hVo.preimage hc, hFU, hGV, hUV.preimage _⟩

/-- Scoped Hausdorff instance on `ComposableArrows C n` when `Quiver.Total C` is Hausdorff. -/
scoped instance instT2SpaceComposableArrows (C : Type u) [Category.{v} C]
    [TopologicalSpace (Quiver.Total C)] [T2Space (Quiver.Total C)] (n : ℕ) :
    T2Space (ComposableArrows C n) :=
  t2Space_composableArrows C n

/-- Scoped Hausdorff instance on `(TauCeti.topologicalNerve C).obj Δ`. -/
scoped instance instT2SpaceTopologicalNerve (C : Type u) [Category.{v} C]
    [TopologicalSpace (Quiver.Total C)] [T2Space (Quiver.Total C)] (Δ : SimplexCategoryᵒᵖ) :
    T2Space ((TauCeti.topologicalNerve C).obj Δ) :=
  t2Space_composableArrows C Δ.unop.len

private theorem isLocalHomeomorph_pullback_fst {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : Z → Y}
    (hf : Continuous f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Function.Pullback.fst : f.Pullback g → X) := by
  let hc1 : Continuous (fun p : f.Pullback g ↦ (p.1.2, p.1.1)) :=
    (continuous_snd.comp continuous_subtype_val).prodMk (continuous_fst.comp continuous_subtype_val)
  let hc2 : Continuous (fun p : g.Pullback f ↦ (p.1.2, p.1.1)) :=
    (continuous_snd.comp continuous_subtype_val).prodMk (continuous_fst.comp continuous_subtype_val)
  let swap : f.Pullback g ≃ₜ g.Pullback f :=
    { toFun p := ⟨(p.1.2, p.1.1), p.2.symm⟩
      invFun p := ⟨(p.1.2, p.1.1), p.2.symm⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := hc1.subtype_mk _
      continuous_invFun := hc2.subtype_mk _ }
  exact (show Function.Pullback.fst = Function.Pullback.snd ∘ ⇑swap from rfl) ▸
    (IsLocalHomeomorph.pullback_snd hg hf).comp swap.isLocalHomeomorph

private theorem isLocalHomeomorph_composableArrows_obj (C : Type u) [Category.{v} C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C]
    [IsEtaleCategory C] :
    ∀ (n : ℕ) (k : Fin (n + 1)),
      IsLocalHomeomorph (fun F : ComposableArrows C n ↦ F.obj k)
  | 0, k => by
    have heq : (fun F : ComposableArrows C 0 ↦ F.obj k) =
        ⇑(ComposableArrows.zeroHomeomorphOfIsTopologicalCategory C) := funext fun F ↦ by
      fin_cases k; exact (ComposableArrows.zeroHomeomorphOfIsTopologicalCategory_apply F).symm
    exact heq ▸ (ComposableArrows.zeroHomeomorphOfIsTopologicalCategory C).isLocalHomeomorph
  | n + 1, k => by
    induction k using Fin.cases with
    | zero =>
      have hl : IsLocalHomeomorph (Function.Pullback.fst :
          (Quiver.Total.right : Quiver.Total C → C).Pullback
            (ComposableArrows.left : ComposableArrows C n → C) → Quiver.Total C) :=
        isLocalHomeomorph_pullback_fst IsTopologicalCategory.continuous_target
          (isLocalHomeomorph_composableArrows_obj C n 0)
      have heq : (fun F : ComposableArrows C (n + 1) ↦ F.obj 0) =
          (Quiver.Total.left : Quiver.Total C → C) ∘ Function.Pullback.fst ∘
            ⇑(ComposableArrows.precompHomeomorphOfIsTopologicalCategory C n) := funext fun F ↦ by
        simp only [Function.comp_apply, Function.Pullback.fst,
          ComposableArrows.precompHomeomorphOfIsTopologicalCategory_apply,
          ComposableArrows.totalArrow_left]
      exact heq ▸ IsEtaleCategory.isLocalHomeomorph_source.comp
        (hl.comp (ComposableArrows.precompHomeomorphOfIsTopologicalCategory C n).isLocalHomeomorph)
    | succ k =>
      have hr : IsLocalHomeomorph (Function.Pullback.snd :
          (Quiver.Total.right : Quiver.Total C → C).Pullback
            (ComposableArrows.left : ComposableArrows C n → C) → ComposableArrows C n) :=
        IsLocalHomeomorph.pullback_snd IsEtaleCategory.isLocalHomeomorph_target
          (ComposableArrows.continuous_obj IsTopologicalCategory.continuous_source 0)
      have heq : (fun F : ComposableArrows C (n + 1) ↦ F.obj k.succ) =
          (fun G : ComposableArrows C n ↦ G.obj k) ∘ Function.Pullback.snd ∘
            ⇑(ComposableArrows.precompHomeomorphOfIsTopologicalCategory C n) := funext fun F ↦ by
        simp only [Function.comp_apply, Function.Pullback.snd,
          ComposableArrows.precompHomeomorphOfIsTopologicalCategory_apply]
        rfl
      exact heq ▸ (isLocalHomeomorph_composableArrows_obj C n k).comp
        (hr.comp (ComposableArrows.precompHomeomorphOfIsTopologicalCategory C n).isLocalHomeomorph)

/-- In an étale topological category `C`, every simplicial operator
`(TauCeti.topologicalNerve C).map f.op` is a local homeomorphism. -/
theorem isLocalHomeomorph_topologicalNerve_map (C : Type u) [Category.{v} C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C]
    {m n : SimplexCategory} (f : m ⟶ n) :
    IsLocalHomeomorph ((TauCeti.topologicalNerve C).map f.op) := by
  have hg : IsLocalHomeomorph (fun G : ComposableArrows C m.len ↦ G.obj 0) :=
    isLocalHomeomorph_composableArrows_obj C m.len 0
  have hgf : IsLocalHomeomorph
      ((fun G : ComposableArrows C m.len ↦ G.obj 0) ∘
        ⇑((TauCeti.topologicalNerve C).map f.op)) :=
    isLocalHomeomorph_composableArrows_obj C n.len (f.toOrderHom 0)
  exact IsLocalHomeomorph.of_comp hgf hg ((TauCeti.topologicalNerve C).map f.op).hom.continuous

/-- In an étale topological category `C`, every face map
`SimplicialObject.δ (TauCeti.topologicalNerve C) i` is a local homeomorphism. -/
theorem isLocalHomeomorph_topologicalNerve_δ (C : Type u) [Category.{v} C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C]
    {n : ℕ} (i : Fin (n + 2)) :
    IsLocalHomeomorph (SimplicialObject.δ (TauCeti.topologicalNerve C) i) :=
  isLocalHomeomorph_topologicalNerve_map C (SimplexCategory.δ i)

/-- Part (2) of `\label{lem:nervefacts}`: for an ample groupoid `G`, every face map `d_i` on its
topological nerve is a local homeomorphism. -/
theorem lem_nervefacts_face (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] (hG : IsPaperAmpleGroupoid G) {n : ℕ}
    (i : Fin (n + 2)) :
    IsLocalHomeomorph (SimplicialObject.δ (TauCeti.topologicalNerve G) i) := by
  let _ := hG.1.1
  let _ := hG.1.isTopologicalCategory
  let _ := hG.1.isEtaleCategory
  exact isLocalHomeomorph_topologicalNerve_δ G i

/-- Combined statement of `\label{lem:nervefacts}`. -/
theorem lem_nervefacts (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] (hG : IsPaperAmpleGroupoid G) :
    (∀ n : ℕ,
      LocallyCompactSpace ((TauCeti.topologicalNerve G) _⦋n⦌) ∧
        T2Space ((TauCeti.topologicalNerve G) _⦋n⦌) ∧
        TotallyDisconnectedSpace ((TauCeti.topologicalNerve G) _⦋n⦌)) ∧
    (∀ (n : ℕ) (i : Fin (n + 2)),
      IsLocalHomeomorph (SimplicialObject.δ (TauCeti.topologicalNerve G) i)) :=
  ⟨lem_nervefacts_lch G hG, fun _ i ↦ lem_nervefacts_face G hG i⟩

end SimplicialAndNerve

section PushforwardAndMoore

section MatuiMoore

universe w

variable (C : Type u) [Category.{v} C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
  [IsTopologicalCategory C] [IsEtaleCategory C] [T2Space (Quiver.Total C)]
  (M : Type w) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]

/-- Covariant Matui simplicial abelian group `C_c(N_•(C), M)`. -/
@[expose] noncomputable def matuiSimplicialObj : SimplicialObject AddCommGrpCat.{max u v w} where
  obj Δ := AddCommGrpCat.of C_c((TauCeti.topologicalNerve C).obj Δ, M)
  map f := AddCommGrpCat.ofHom (fiberPushforwardHom
    (isLocalHomeomorph_topologicalNerve_map C f.unop))
  map_id Δ := by
    rw [← AddCommGrpCat.ofHom_id]
    exact congrArg AddCommGrpCat.ofHom
      ((fiberPushforwardHom_congr
        (isLocalHomeomorph_topologicalNerve_map C (𝟙 Δ).unop)
        IsOpenEmbedding.id.isLocalHomeomorph fun x ↦
          ConcreteCategory.congr_hom ((TauCeti.topologicalNerve C).map_id Δ) x).trans
        (fiberPushforwardHom_id IsOpenEmbedding.id.isLocalHomeomorph))
  map_comp {Δ Δ' Δ''} f g := by
    rw [← AddCommGrpCat.ofHom_comp]
    refine congrArg AddCommGrpCat.ofHom ((fiberPushforwardHom_congr
      (isLocalHomeomorph_topologicalNerve_map C (f ≫ g).unop)
      ((isLocalHomeomorph_topologicalNerve_map C g.unop).comp
        (isLocalHomeomorph_topologicalNerve_map C f.unop))
      fun x ↦ ConcreteCategory.congr_hom ((TauCeti.topologicalNerve C).map_comp f g) x).trans
      (fiberPushforwardHom_comp
        (isLocalHomeomorph_topologicalNerve_map C f.unop)
        (isLocalHomeomorph_topologicalNerve_map C g.unop)))

variable {C M}

/-- Object level of `matuiSimplicialObj`. -/
@[simp, grind =]
theorem matuiSimplicialObj_obj (Δ : SimplexCategoryᵒᵖ) :
    (matuiSimplicialObj C M).obj Δ =
      AddCommGrpCat.of C_c(TopCat.of (ComposableArrows C Δ.unop.len), M) := rfl

/-- Morphism action of `matuiSimplicialObj` via fiber-sum pushforward. -/
@[simp, grind =]
theorem matuiSimplicialObj_map {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') :
    (matuiSimplicialObj C M).map f =
      AddCommGrpCat.ofHom (fiberPushforwardHom
        (isLocalHomeomorph_topologicalNerve_map C f.unop)) := rfl

/-- Pointwise action of a simplicial operator in `matuiSimplicialObj`. -/
theorem matuiSimplicialObj_map_apply {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ')
    (φ : C_c((TauCeti.topologicalNerve C).obj Δ, M)) :
    (matuiSimplicialObj C M).map f φ =
      fiberPushforward (isLocalHomeomorph_topologicalNerve_map C f.unop) φ := by
  change fiberPushforwardHom (isLocalHomeomorph_topologicalNerve_map C f.unop) φ = _
  exact fiberPushforwardHom_apply _ φ

/-- Face maps of `matuiSimplicialObj` as fiber-sum pushforwards. -/
theorem matuiSimplicialObj_δ {n : ℕ} (i : Fin (n + 2)) :
    (matuiSimplicialObj C M).δ i =
      AddCommGrpCat.ofHom (fiberPushforwardHom
        (isLocalHomeomorph_topologicalNerve_δ C i)) := rfl

variable (C M) in
/-- The Moore chain complex of `matuiSimplicialObj C M`. -/
@[expose] noncomputable def matuiMooreComplex : ChainComplex AddCommGrpCat.{max u v w} ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat).obj (matuiSimplicialObj C M)

/-- Definitional unfolding of `matuiMooreComplex`. -/
theorem matuiMooreComplex_def :
    matuiMooreComplex C M =
      (AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat).obj
        (matuiSimplicialObj C M) := rfl

variable (C M) in
/-- The `n`-th Matui groupoid homology. -/
@[expose] noncomputable def matuiHomology (n : ℕ) : AddCommGrpCat.{max u v w} :=
  (matuiMooreComplex C M).homology n

/-- Definitional unfolding of `matuiHomology`. -/
theorem matuiHomology_def (n : ℕ) : matuiHomology C M n = (matuiMooreComplex C M).homology n := rfl

end MatuiMoore

/-- Specification of the Moore chain complex and groupoid homology for any Hausdorff étale
topological category `G`. -/
theorem mooreComplex_specification (G : Type*) [Category G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [IsTopologicalCategory G] [IsEtaleCategory G]
    [T2Space (Quiver.Total G)] (n : ℕ) :
    (matuiMooreComplex G ℤ).X n =
        AddCommGrpCat.of C_c((TauCeti.topologicalNerve G) _⦋n⦌, ℤ) ∧
    (matuiMooreComplex G ℤ).d (n + 1) n =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
          AddCommGrpCat.ofHom
            (fiberPushforwardHom (isLocalHomeomorph_topologicalNerve_δ G i)) ∧
    (matuiMooreComplex G ℤ).d (n + 2) (n + 1) ≫ (matuiMooreComplex G ℤ).d (n + 1) n = 0 ∧
    matuiHomology G ℤ n = (matuiMooreComplex G ℤ).homology n := by
  refine ⟨rfl, ?_, HomologicalComplex.d_comp_d _ (n + 2) (n + 1) n, matuiHomology_def n⟩
  change ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat).obj
    (matuiSimplicialObj G ℤ)).d (n + 1) n = _
  rw [AlgebraicTopology.alternatingFaceMapComplex_obj_d,
    AlgebraicTopology.AlternatingFaceMapComplex.objD]
  rfl

/-- Boundary-squared-zero lemma: for every ample groupoid `G` and every
`n ≥ 1`, `∂_n ∘ ∂_{n+1} = 0`, together with `∂_0 ∘ ∂_1 = 0`. -/
theorem lem_boundary (G : Type*) [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] (hG : IsPaperAmpleGroupoid G) :
    let _ : IsTopologicalCategory G := hG.1.isTopologicalCategory
    let _ : IsEtaleCategory G := hG.1.isEtaleCategory
    let _ : T2Space (Quiver.Total G) := hG.1.t2Space_total
    (∀ n : ℕ, 1 ≤ n →
      (matuiMooreComplex G ℤ).d (n + 1) n ≫ (matuiMooreComplex G ℤ).d n (n - 1) = 0) ∧
    (matuiMooreComplex G ℤ).d 1 0 ≫ (matuiMooreComplex G ℤ).d 0 0 = 0 := by
  let _ := hG.1.isTopologicalCategory
  let _ := hG.1.isEtaleCategory
  let _ := hG.1.t2Space_total
  exact ⟨fun n _ ↦ HomologicalComplex.d_comp_d _ (n + 1) n (n - 1),
    HomologicalComplex.d_comp_d _ 1 0 0⟩

end PushforwardAndMoore

end Papers.arxiv_2602_13375
