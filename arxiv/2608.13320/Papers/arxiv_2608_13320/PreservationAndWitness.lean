module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David V. Feldman, Alexander Wilce, "A Note
   on Compactness and Clique Size", arXiv:2608.13320, https://arxiv.org/abs/2608.13320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Topology.Compactness.Metacompact
public import Papers.arxiv_2608_13320.PowersAndOrdinals
public import Papers.arxiv_2608_13320.UniformAndQuestions

import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Preservation Properties, Separable Reflection, Metacompact Equivalence, and Witness Profile

This module formalizes Section 4 (*The structure of the problem*, lines 294--330) of David V.
Feldman and Alexander Wilce, *A Note on Compactness and Clique Size* (`arXiv:2608.13320`),
under standard Lean axioms.

We prove closed-hereditary preservation of bounded cliques, finite cliques, and finite open
chromatic number via pushforward along `Prod.map e e`, continuous-surjection preservation via
pullback along `Prod.map f f`, separable reflection of countably compact spaces with unbounded
cliques via $Y = \overline{\bigcup_n C_n}$, the five-way compactness/clique equivalence on
metacompact (hence paracompact, hence metrizable) $T_1$ spaces via the Arens--Dugundji theorem,
and the full structural exclusion profile for any countably compact witness failing
`BoundedCliqueSpace`.

## Main declarations (in `namespace Papers.arxiv_2608_13320`)

- `IsClosedOrthogonality.image_prodMap_of_isClosedEmbedding`,
  `boundedCliqueSpace_of_isClosedEmbedding`, `boundedCliqueSpace_subtype_of_isClosed`,
  `BoundedCliqueSpace.of_surjective`, `FiniteCliqueSpace.of_surjective`: closed-hereditary and
  continuous-surjection preservation of bounded and finite cliques.
- `exists_closed_separable_subspace_unbounded_cliques`,
  `countablyCompactUnboundedCliquesQuestion_iff_separable`,
  `hausdorffCountablyCompactUnboundedCliquesQuestion_iff_separable`: separable reflection for
  countably compact spaces with unbounded cliques.
- `compactSpace_of_metacompactSpace_finiteCliqueSpace`, `metacompactSpace_t1_clique_tfae`,
  `paracompactSpace_t1_clique_tfae`, `metrizableSpace_clique_tfae`: equivalence of finite cliques,
  bounded cliques, finite open chromatic number, compactness, and countable compactness on
  metacompact, paracompact, and metrizable $T_1$ spaces.
- `witness_profile_of_countablyCompact_not_boundedCliqueSpace`,
  `exists_separable_witness_with_profile_iff`,
  `hausdorff_exists_separable_witness_with_profile_iff`: structural exclusion profile of any
  witness to Question 1.

## Source correspondence (all declarations in `namespace Papers.arxiv_2608_13320`)

- Section 4, Proposition 2(i) (`\label{preserve}`, lines 301--306):
  `IsOrthogonalityRel.image_prodMap_of_injective`,
  `IsClosedOrthogonality.image_prodMap_of_isClosedEmbedding`,
  `isRelClique_image_prodMap_iff_of_injective`, `cliqueSupremum_le_image_prodMap_of_injective`,
  `cliqueSupremum_image_prodMap_eq_of_injective`,
  `openChromaticNumber_le_image_prodMap_of_continuous`, `boundedCliqueSpace_of_isClosedEmbedding`,
  `boundedCliqueSpace_subtype_of_isClosed`, `finiteCliqueSpace_of_isClosedEmbedding`,
  `finiteCliqueSpace_subtype_of_isClosed`, `finiteOpenChromaticSpace_of_isClosedEmbedding`,
  `finiteOpenChromaticSpace_subtype_of_isClosed`.
- Section 4, Proposition 2(ii) (`\label{preserve}`, lines 301--309):
  `exists_isRelClique_preimage_prodMap_encard_eq_of_surjective`,
  `cliqueSupremum_le_preimage_prodMap_of_surjective`,
  `cliqueSupremum_preimage_prodMap_eq_of_surjective_of_irrefl`,
  `BoundedCliqueSpace.of_surjective`, `FiniteCliqueSpace.of_surjective`,
  `FiniteOpenChromaticSpace.of_isOpenMap_surjective`.
- Section 4, Proposition 3 (`\label{separable}`, lines 312--318):
  `exists_closed_separable_subspace_unbounded_cliques`,
  `countablyCompactUnboundedCliquesQuestion_iff_separable`,
  `hausdorffCountablyCompactUnboundedCliquesQuestion_iff_separable`.
- Section 4, Corollary 5 (`\label{metacompact}`, lines 320--326):
  `compactSpace_of_metacompactSpace_finiteCliqueSpace`,
  `finiteCliqueSpace_iff_compactSpace_of_metacompactSpace`,
  `boundedCliqueSpace_iff_compactSpace_of_metacompactSpace`,
  `finiteCliqueSpace_iff_boundedCliqueSpace_of_metacompactSpace`,
  `metacompactSpace_t1_clique_tfae`, `compactSpace_of_paracompactSpace_finiteCliqueSpace`,
  `finiteCliqueSpace_iff_compactSpace_of_paracompactSpace`, `paracompactSpace_t1_clique_tfae`,
  `finiteCliqueSpace_iff_compactSpace_of_metrizableSpace`, `metrizableSpace_clique_tfae`.
- Section 4, Witness constraints (lines 328--330):
  `witness_profile_of_countablyCompact_not_boundedCliqueSpace`,
  `exists_separable_witness_with_profile_iff`,
  `hausdorff_exists_separable_witness_with_profile_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13320

open Filter Function Set Topology TopologicalSpace

universe u

/-! ### 1. Closed-hereditary preservation and continuous surjections -/

section ClosedHereditary

/-- Pushing an orthogonality relation forward along `Prod.map e e` for an injective map
$e : Z \to X$ yields an orthogonality relation on $X$. -/
theorem IsOrthogonalityRel.image_prodMap_of_injective {Z X : Type*} {R : Set (Z × Z)}
    (hR : IsOrthogonalityRel R) {e : Z → X} (he : Injective e) :
    IsOrthogonalityRel (Prod.map e e '' R) := by
  refine isOrthogonalityRel_iff.mpr ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · rcases hx with ⟨⟨z₁, z₂⟩, hzR, heq⟩
    exact hR.irrefl z₁ (he ((Prod.mk.inj heq).1.trans (Prod.mk.inj heq).2.symm) ▸ hzR)
  · rcases hxy with ⟨⟨z₁, z₂⟩, hzR, heq⟩
    exact ⟨(z₂, z₁), hR.symm hzR, Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1⟩

/-- Pushing a closed orthogonality relation forward along `Prod.map e e` for a closed embedding
$e : Z \to X$ yields a closed orthogonality relation on $X$. -/
theorem IsClosedOrthogonality.image_prodMap_of_isClosedEmbedding {Z X : Type*}
    [TopologicalSpace Z] [TopologicalSpace X] {R : Set (Z × Z)} (hR : IsClosedOrthogonality R)
    {e : Z → X} (he : IsClosedEmbedding e) : IsClosedOrthogonality (Prod.map e e '' R) :=
  isClosedOrthogonality_iff.mpr ⟨(he.prodMap he).isClosedMap R hR.isClosed,
    hR.isOrthogonalityRel.image_prodMap_of_injective he.injective⟩

/-- For an injective map $e : Z \to X$, a subset $A \subseteq Z$ is an $R$-clique if and only if
its image $e '' A \subseteq X$ is a `(Prod.map e e '' R)`-clique. -/
theorem isRelClique_image_prodMap_iff_of_injective {Z X : Type*} {R : Set (Z × Z)}
    {e : Z → X} (he : Injective e) {A : Set Z} :
    IsRelClique (Prod.map e e '' R) (e '' A) ↔ IsRelClique R A := by
  rw [isRelClique_iff, isRelClique_iff]
  constructor
  · intro himg z₁ hz₁ z₂ hz₂ hne
    rcases himg (mem_image_of_mem e hz₁) (mem_image_of_mem e hz₂) (he.ne hne) with
      ⟨⟨w₁, w₂⟩, hwR, heq⟩
    exact (he (Prod.mk.inj heq).1) ▸ (he (Prod.mk.inj heq).2) ▸ hwR
  · rintro hA _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hne
    exact ⟨(z₁, z₂), hA hz₁ hz₂ (fun h ↦ hne (congrArg e h)), rfl⟩

/-- Pushing $R$ forward along `Prod.map e e` for injective $e : Z \to X$ does not decrease
`cliqueSupremum`. -/
theorem cliqueSupremum_le_image_prodMap_of_injective {Z X : Type*} {R : Set (Z × Z)}
    {e : Z → X} (he : Injective e) : cliqueSupremum R ≤ cliqueSupremum (Prod.map e e '' R) :=
  cliqueSupremum_le_iff.mpr fun A hA ↦ by
    rw [← he.encard_image A]
    exact encard_le_cliqueSupremum_of_isRelClique
      ((isRelClique_image_prodMap_iff_of_injective he).mpr hA)

/-- When $Z$ is nonempty and $e : Z \to X$ is injective, pushing $R$ forward along `Prod.map e e`
preserves `cliqueSupremum` exactly. -/
theorem cliqueSupremum_image_prodMap_eq_of_injective {Z X : Type*} [Nonempty Z]
    {R : Set (Z × Z)} {e : Z → X} (he : Injective e) :
    cliqueSupremum (Prod.map e e '' R) = cliqueSupremum R := by
  refine le_antisymm (cliqueSupremum_le_iff.mpr fun B hB ↦ ?_)
    (cliqueSupremum_le_image_prodMap_of_injective he)
  by_cases hBnt : B.Nontrivial
  · have hBsub : B ⊆ range e := fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := hBnt.exists_ne x
      rcases isRelClique_iff.mp hB hx hy hxy.symm with ⟨⟨z₁, _⟩, _, heq⟩
      exact ⟨z₁, (Prod.mk.inj heq).1⟩
    have himg : e '' (e ⁻¹' B) = B := image_preimage_eq_of_subset hBsub
    have hB' : IsRelClique (Prod.map e e '' R) (e '' (e ⁻¹' B)) := by rwa [himg]
    have hpre : IsRelClique R (e ⁻¹' B) := (isRelClique_image_prodMap_iff_of_injective he).mp hB'
    rw [← himg, he.encard_image]
    exact encard_le_cliqueSupremum_of_isRelClique hpre
  · rw [Set.not_nontrivial_iff] at hBnt
    rcases B.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hBeq : B = {x} := Subset.antisymm (fun y hy ↦ hBnt hy hx) (singleton_subset_iff.mpr hx)
      obtain ⟨z₀⟩ := ‹Nonempty Z›
      simpa [hBeq] using encard_le_cliqueSupremum_of_isRelClique (isRelClique_singleton R z₀)

/-- For any continuous map $e : Z \to X$, the open chromatic number of $R$ on $Z$ is bounded above
by the open chromatic number of `Prod.map e e '' R` on $X$. -/
theorem openChromaticNumber_le_image_prodMap_of_continuous {Z X : Type*}
    [TopologicalSpace Z] [TopologicalSpace X] (R : Set (Z × Z)) {e : Z → X} (he : Continuous e) :
    openChromaticNumber R ≤ openChromaticNumber (Prod.map e e '' R) := by
  rw [openChromaticNumber_def (Prod.map e e '' R)]
  refine le_sInf ?_
  rintro _ ⟨𝒞, ⟨h𝒞sub, h𝒞cov⟩, rfl⟩
  let 𝒞' : Set (Set Z) := (fun U ↦ e ⁻¹' U) '' 𝒞
  have h𝒞'sub : 𝒞' ⊆ orthogonalityCov R := by
    rintro _ ⟨U, hU, rfl⟩
    obtain ⟨hUo, hUdisj⟩ := mem_orthogonalityCov_iff.mp (h𝒞sub hU)
    refine mem_orthogonalityCov_iff.mpr ⟨hUo.preimage he, disjoint_left.mpr ?_⟩
    rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩ hzR
    have hzU : (e z₁, e z₂) ∈ U ×ˢ U := ⟨hz₁, hz₂⟩
    exact disjoint_left.mp hUdisj hzU ⟨(z₁, z₂), hzR, rfl⟩
  have h𝒞'cov : ⋃₀ 𝒞' = univ := eq_univ_iff_forall.mpr fun z ↦ by
    obtain ⟨U, hU, hez⟩ := mem_sUnion.mp (h𝒞cov ▸ mem_univ (e z))
    exact mem_sUnion.mpr ⟨e ⁻¹' U, ⟨U, hU, rfl⟩, hez⟩
  calc openChromaticNumber R ≤ 𝒞'.encard := by
        rw [openChromaticNumber_def]; exact sInf_le ⟨𝒞', ⟨h𝒞'sub, h𝒞'cov⟩, rfl⟩
    _ ≤ 𝒞.encard := encard_image_le _ _

/-- Closed embeddings inherit `BoundedCliqueSpace` (with no separation axiom required). -/
theorem boundedCliqueSpace_of_isClosedEmbedding {Z X : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] {e : Z → X} (he : IsClosedEmbedding e) [BoundedCliqueSpace X] :
    BoundedCliqueSpace Z :=
  boundedCliqueSpace_iff.mpr fun _ hR ↦ by
    obtain ⟨n, hn⟩ := hasBoundedCliques_iff.mp
      (BoundedCliqueSpace.forall_isClosedOrthogonality_hasBoundedCliques
        (hR.image_prodMap_of_isClosedEmbedding he))
    refine hasBoundedCliques_iff.mpr ⟨n, fun A hA ↦ ?_⟩
    rw [← he.injective.encard_image A]
    exact hn (e '' A) ((isRelClique_image_prodMap_iff_of_injective he.injective).mpr hA)

/-- Closed subspaces of a `BoundedCliqueSpace` inherit `BoundedCliqueSpace`. -/
theorem boundedCliqueSpace_subtype_of_isClosed {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsClosed C) [BoundedCliqueSpace X] : BoundedCliqueSpace ↥C :=
  boundedCliqueSpace_of_isClosedEmbedding hC.isClosedEmbedding_subtypeVal

/-- Closed embeddings inherit `FiniteCliqueSpace` (with no separation axiom required). -/
theorem finiteCliqueSpace_of_isClosedEmbedding {Z X : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] {e : Z → X} (he : IsClosedEmbedding e) [FiniteCliqueSpace X] :
    FiniteCliqueSpace Z :=
  finiteCliqueSpace_iff.mpr fun _ hR ↦ hasFiniteCliques_iff.mpr fun A hA ↦
    (hasFiniteCliques_iff.mp
      (FiniteCliqueSpace.forall_isClosedOrthogonality_hasFiniteCliques
        (hR.image_prodMap_of_isClosedEmbedding he)) (e '' A)
      ((isRelClique_image_prodMap_iff_of_injective he.injective).mpr hA)).of_finite_image
      he.injective.injOn

/-- Closed subspaces of a `FiniteCliqueSpace` inherit `FiniteCliqueSpace`. -/
theorem finiteCliqueSpace_subtype_of_isClosed {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsClosed C) [FiniteCliqueSpace X] : FiniteCliqueSpace ↥C :=
  finiteCliqueSpace_of_isClosedEmbedding hC.isClosedEmbedding_subtypeVal

/-- Closed embeddings inherit `FiniteOpenChromaticSpace` (with no separation axiom required). -/
theorem finiteOpenChromaticSpace_of_isClosedEmbedding {Z X : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] {e : Z → X} (he : IsClosedEmbedding e) [FiniteOpenChromaticSpace X] :
    FiniteOpenChromaticSpace Z :=
  finiteOpenChromaticSpace_iff.mpr fun R hR ↦
    (openChromaticNumber_le_image_prodMap_of_continuous R he.continuous).trans_lt
      (FiniteOpenChromaticSpace.forall_isClosedOrthogonality_openChromaticNumber_lt_top
        (hR.image_prodMap_of_isClosedEmbedding he))

/-- Closed subspaces of a `FiniteOpenChromaticSpace` inherit `FiniteOpenChromaticSpace`. -/
theorem finiteOpenChromaticSpace_subtype_of_isClosed {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsClosed C) [FiniteOpenChromaticSpace X] : FiniteOpenChromaticSpace ↥C :=
  finiteOpenChromaticSpace_of_isClosedEmbedding hC.isClosedEmbedding_subtypeVal

end ClosedHereditary

section ContinuousSurjection

/-- Along any surjection $f : X \to Y$, every $R$-clique $A \subseteq Y$ lifts via a chosen
section to a `(Prod.map f f ⁻¹' R)`-clique $B \subseteq X$ with $f '' B = A$ and
$B.\mathrm{encard} = A.\mathrm{encard}$. -/
theorem exists_isRelClique_preimage_prodMap_encard_eq_of_surjective {X Y : Type*}
    {R : Set (Y × Y)} {f : X → Y} (hsurj : Surjective f) {A : Set Y} (hA : IsRelClique R A) :
    ∃ B : Set X, IsRelClique (Prod.map f f ⁻¹' R) B ∧ f '' B = A ∧ B.encard = A.encard := by
  choose g hg using fun a : A ↦ hsurj a.1
  have hg_inj : Injective g := fun a b hab ↦
    Subtype.ext ((hg a).symm.trans ((congrArg f hab).trans (hg b)))
  refine ⟨range g, ?_, ?_, ?_⟩
  · rw [isRelClique_iff]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    change (f (g a), f (g b)) ∈ R
    rw [hg a, hg b]
    exact isRelClique_iff.mp hA a.2 b.2 (fun h ↦ hne (congrArg g (Subtype.ext h)))
  · ext y
    simp only [mem_image, mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨a, ha⟩ ↦ by rw [← ha, hg]; exact a.2, fun hy ↦ ⟨⟨y, hy⟩, hg ⟨y, hy⟩⟩⟩
  · calc (range g).encard = (g '' (univ : Set A)).encard := by rw [image_univ]
      _ = (univ : Set A).encard := hg_inj.encard_image univ
      _ = ((Subtype.val : A → Y) '' (univ : Set A)).encard :=
        (Subtype.coe_injective.encard_image univ).symm
      _ = A.encard := by rw [image_univ, Subtype.range_coe]

/-- Pulling $R$ back along `Prod.map f f` for a surjection $f : X \to Y$ does not decrease
`cliqueSupremum`. -/
theorem cliqueSupremum_le_preimage_prodMap_of_surjective {X Y : Type*} {R : Set (Y × Y)}
    {f : X → Y} (hsurj : Surjective f) :
    cliqueSupremum R ≤ cliqueSupremum (Prod.map f f ⁻¹' R) :=
  cliqueSupremum_le_iff.mpr fun _ hA ↦ by
    obtain ⟨B, hB, -, hcard⟩ :=
      exists_isRelClique_preimage_prodMap_encard_eq_of_surjective hsurj hA
    exact hcard ▸ encard_le_cliqueSupremum_of_isRelClique hB

/-- Pulling an irreflexive relation $R$ back along `Prod.map f f` for a surjection $f : X \to Y$
preserves `cliqueSupremum` exactly. -/
theorem cliqueSupremum_preimage_prodMap_eq_of_surjective_of_irrefl {X Y : Type*}
    {R : Set (Y × Y)} (hirr : ∀ y : Y, (y, y) ∉ R) {f : X → Y} (hsurj : Surjective f) :
    cliqueSupremum (Prod.map f f ⁻¹' R) = cliqueSupremum R := by
  refine le_antisymm (cliqueSupremum_le_iff.mpr fun B hB ↦ ?_)
    (cliqueSupremum_le_preimage_prodMap_of_surjective hsurj)
  have hinj : InjOn f B := fun x₁ hx₁ x₂ hx₂ hfeq ↦ by
    by_contra hne
    have hmem : (f x₁, f x₂) ∈ R := isRelClique_iff.mp hB hx₁ hx₂ hne
    rw [hfeq] at hmem
    exact hirr (f x₂) hmem
  have himg : IsRelClique R (f '' B) := by
    rw [isRelClique_iff]
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hne
    exact isRelClique_iff.mp hB hx₁ hx₂ (fun h ↦ hne (congrArg f h))
  rw [← hinj.encard_image]
  exact encard_le_cliqueSupremum_of_isRelClique himg

/-- Continuous surjections preserve `BoundedCliqueSpace` (with no separation axiom required). -/
theorem BoundedCliqueSpace.of_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [BoundedCliqueSpace X] {f : X → Y} (hf : Continuous f) (hsurj : Surjective f) :
    BoundedCliqueSpace Y :=
  boundedCliqueSpace_iff.mpr fun _ hR ↦ by
    obtain ⟨n, hn⟩ := hasBoundedCliques_iff.mp
      (BoundedCliqueSpace.forall_isClosedOrthogonality_hasBoundedCliques (hR.preimage_prodMap hf))
    refine hasBoundedCliques_iff.mpr ⟨n, fun _ hA ↦ ?_⟩
    obtain ⟨B, hB, -, hcard⟩ :=
      exists_isRelClique_preimage_prodMap_encard_eq_of_surjective hsurj hA
    exact hcard ▸ hn B hB

/-- Continuous surjections preserve `FiniteCliqueSpace` (with no separation axiom required). -/
theorem FiniteCliqueSpace.of_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [FiniteCliqueSpace X] {f : X → Y} (hf : Continuous f) (hsurj : Surjective f) :
    FiniteCliqueSpace Y :=
  finiteCliqueSpace_iff.mpr fun _ hR ↦ hasFiniteCliques_iff.mpr fun _ hA ↦ by
    obtain ⟨B, hB, himg, -⟩ :=
      exists_isRelClique_preimage_prodMap_encard_eq_of_surjective hsurj hA
    exact himg ▸ (hasFiniteCliques_iff.mp
      (FiniteCliqueSpace.forall_isClosedOrthogonality_hasFiniteCliques (hR.preimage_prodMap hf))
      B hB).image f

/-- Continuous open surjections preserve `FiniteOpenChromaticSpace`. -/
theorem FiniteOpenChromaticSpace.of_isOpenMap_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [FiniteOpenChromaticSpace X] {f : X → Y} (hf : Continuous f)
    (hsurj : Surjective f) (hopen : IsOpenMap f) : FiniteOpenChromaticSpace Y :=
  finiteOpenChromaticSpace_iff.mpr fun R hR ↦ by
    have hlt : openChromaticNumber (Prod.map f f ⁻¹' R) < ⊤ :=
      FiniteOpenChromaticSpace.forall_isClosedOrthogonality_openChromaticNumber_lt_top
        (hR.preimage_prodMap hf)
    rw [openChromaticNumber_def] at hlt
    have hex : ∃ 𝒞 : Set (Set X),
        (𝒞 ⊆ orthogonalityCov (Prod.map f f ⁻¹' R) ∧ ⋃₀ 𝒞 = univ) ∧ 𝒞.encard < ⊤ := by
      by_contra! hge
      exact hlt.not_ge (le_sInf fun b hb ↦ by rcases hb with ⟨𝒞, h𝒞, rfl⟩; exact hge 𝒞 h𝒞)
    obtain ⟨𝒞, ⟨h𝒞sub, h𝒞cov⟩, h𝒞lt⟩ := hex
    let 𝒞' : Set (Set Y) := (fun U ↦ f '' U) '' 𝒞
    have h𝒞'sub : 𝒞' ⊆ orthogonalityCov R := by
      rintro _ ⟨U, hU, rfl⟩
      obtain ⟨hUo, hUdisj⟩ := mem_orthogonalityCov_iff.mp (h𝒞sub hU)
      refine mem_orthogonalityCov_iff.mpr ⟨hopen U hUo, disjoint_left.mpr ?_⟩
      rintro ⟨_, _⟩ ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩ hxyR
      have hxyR' : (x₁, x₂) ∈ Prod.map f f ⁻¹' R := hxyR
      exact disjoint_left.mp hUdisj ⟨hx₁, hx₂⟩ hxyR'
    have h𝒞'cov : ⋃₀ 𝒞' = univ := eq_univ_iff_forall.mpr fun y ↦ by
      obtain ⟨x, rfl⟩ := hsurj y
      obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (h𝒞cov ▸ mem_univ x)
      exact mem_sUnion.mpr ⟨f '' U, ⟨U, hU, rfl⟩, mem_image_of_mem f hxU⟩
    calc openChromaticNumber R ≤ 𝒞'.encard := by
          rw [openChromaticNumber_def]; exact sInf_le ⟨𝒞', ⟨h𝒞'sub, h𝒞'cov⟩, rfl⟩
      _ ≤ 𝒞.encard := encard_image_le _ _
      _ < ⊤ := h𝒞lt

end ContinuousSurjection

/-! ### 2. Separable reflection of unbounded cliques -/

section SeparableReflection

private lemma exists_finite_isRelClique_ncard_eq_of_not_hasBoundedCliques {X : Type*}
    {R : Set (X × X)} (hunb : ¬ HasBoundedCliques R) (n : ℕ) :
    ∃ C : Set X, IsRelClique R C ∧ C.Finite ∧ C.ncard = n := by
  classical
  rw [hasBoundedCliques_iff_finite_ncard] at hunb; push Not at hunb
  obtain ⟨A, hA_clique, hA_fin, hA_gt⟩ := hunb n
  let F : Finset X := hA_fin.toFinset
  have hcard : n ≤ F.card := by
    have hncard : A.ncard = F.card := by rw [← hA_fin.coe_toFinset, Set.ncard_coe_finset]
    omega
  let emb : Fin n ↪ X :=
    (Fin.castLEEmb hcard).trans (F.equivFin.symm.toEmbedding.trans (Embedding.subtype _))
  refine ⟨range emb, hA_clique.subset ?_, finite_range emb, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hA_fin.mem_toFinset.mp ((F.equivFin.symm (Fin.castLE hcard i)).2)
  · rw [Set.ncard_range_of_injective emb.injective, Nat.card_fin]

private lemma exists_closed_separable_subspace_unbounded_cliques_aux {X : Type*}
    [TopologicalSpace X] [CountablyCompactSpace X] {R : Set (X × X)}
    (hR : IsClosedOrthogonality R) (hunb : ¬ HasBoundedCliques R) :
    ∃ Y : Set X, IsClosed Y ∧ SeparableSpace ↥Y ∧ CountablyCompactSpace ↥Y ∧
      IsClosedOrthogonality (Prod.map (Subtype.val : ↥Y → X) Subtype.val ⁻¹' R) ∧
      HasFiniteCliques (Prod.map (Subtype.val : ↥Y → X) Subtype.val ⁻¹' R) ∧
      ¬ HasBoundedCliques (Prod.map (Subtype.val : ↥Y → X) Subtype.val ⁻¹' R) := by
  choose C hC_clique hC_fin hC_ncard using
    exists_finite_isRelClique_ncard_eq_of_not_hasBoundedCliques hunb
  let D : Set X := ⋃ n : ℕ, C n
  let Y : Set X := closure D
  have hY_closed : IsClosed Y := isClosed_closure
  have hD_count : D.Countable := countable_iUnion fun n ↦ (hC_fin n).countable
  have hY_sep : SeparableSpace ↥Y := by
    refine ⟨⟨(Subtype.val : ↥Y → X) ⁻¹' D, hD_count.preimage Subtype.coe_injective, ?_⟩⟩
    rw [dense_iff_inter_open]
    rintro W hWo ⟨⟨y, hyY⟩, hyW⟩
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hWo
    obtain ⟨d, hdV, hdD⟩ := mem_closure_iff.mp hyY V hVo hyW
    exact ⟨⟨d, subset_closure hdD⟩, hdV, hdD⟩
  have hY_cc : CountablyCompactSpace ↥Y :=
    isCountablyCompact_iff_countablyCompactSpace.mp hY_closed.isCountablyCompact
  let RY : Set (↥Y × ↥Y) := Prod.map (Subtype.val : ↥Y → X) Subtype.val ⁻¹' R
  have hRY_orth : IsClosedOrthogonality RY := hR.preimage_prodMap continuous_subtype_val
  have hRY_fin : HasFiniteCliques RY :=
    FiniteCliqueSpace.forall_isClosedOrthogonality_hasFiniteCliques hRY_orth
  have hRY_unb : ¬ HasBoundedCliques RY := fun hRYb ↦ by
    obtain ⟨N, hN⟩ := hasBoundedCliques_iff.mp hRYb
    have hsub_Y : C (N + 1) ⊆ Y := (subset_iUnion C (N + 1)).trans subset_closure
    let CN : Set ↥Y := (Subtype.val : ↥Y → X) ⁻¹' C (N + 1)
    have himg : (Subtype.val : ↥Y → X) '' CN = C (N + 1) :=
      Subtype.image_preimage_coe Y (C (N + 1)) ▸ inter_eq_self_of_subset_right hsub_Y
    have hCN_clique : IsRelClique RY CN :=
      isRelClique_iff.mpr fun a ha b hb hne ↦
        isRelClique_iff.mp (hC_clique (N + 1)) ha hb (Subtype.coe_ne_coe.mpr hne)
    have hCN_encard : CN.encard = ((N + 1 : ℕ) : ℕ∞) := by
      rw [← Subtype.coe_injective.encard_image CN, himg, ← (hC_fin (N + 1)).cast_ncard_eq,
        hC_ncard (N + 1)]
    have hle : ((N + 1 : ℕ) : ℕ∞) ≤ (N : ℕ∞) := hCN_encard ▸ hN CN hCN_clique
    exact Nat.not_succ_le_self N (ENat.natCast_le_natCast.mp hle)
  exact ⟨Y, hY_closed, hY_sep, hY_cc, hRY_orth, hRY_fin, hRY_unb⟩

/-- Separable reflection on subspaces: if a countably compact $T_1$ space $X$ carries a closed
orthogonality $R$ with unbounded cliques, then $X$ contains a closed separable countably compact
$T_1$ subspace $Y$ on which the restricted relation $R \cap Y^2$ is a closed orthogonality with
finite, unbounded cliques. -/
theorem exists_closed_separable_subspace_unbounded_cliques {X : Type*} [TopologicalSpace X]
    [T1Space X] [CountablyCompactSpace X] {R : Set (X × X)} (hR : IsClosedOrthogonality R)
    (hunb : ¬ HasBoundedCliques R) :
    ∃ Y : Set X, IsClosed Y ∧ SeparableSpace ↥Y ∧ T1Space ↥Y ∧ CountablyCompactSpace ↥Y ∧
      IsClosedOrthogonality (Prod.map (Subtype.val : ↥Y → X) Subtype.val ⁻¹' R) ∧
      HasFiniteCliques (Prod.map (Subtype.val : ↥Y → X) Subtype.val ⁻¹' R) ∧
      ¬ HasBoundedCliques (Prod.map (Subtype.val : ↥Y → X) Subtype.val ⁻¹' R) := by
  obtain ⟨Y, hYcl, hYsep, hYcc, hRY, hRYfin, hRYunb⟩ :=
    exists_closed_separable_subspace_unbounded_cliques_aux hR hunb
  exact ⟨Y, hYcl, hYsep, inferInstance, hYcc, hRY, hRYfin, hRYunb⟩

/-- Separable reflection for the main $T_1$ open question: some countably compact $T_1$ space in
`Type u` carries a closed orthogonality with finite, unbounded cliques if and only if some
*separable* countably compact $T_1$ space in `Type u` does. -/
theorem countablyCompactUnboundedCliquesQuestion_iff_separable :
    CountablyCompactUnboundedCliquesQuestion.{u} ↔
      ∃ (X : Type u) (tX : TopologicalSpace X),
        @SeparableSpace X tX ∧ @T1Space X tX ∧ @CountablyCompactSpace X tX ∧
          ∃ R : Set (X × X),
            @IsClosedOrthogonality X tX R ∧ HasFiniteCliques R ∧ ¬ HasBoundedCliques R := by
  rw [countablyCompactUnboundedCliquesQuestion_iff]
  refine ⟨?_, fun ⟨X, tX, _, hT1, hcc, R, hR, hfin, hunb⟩ ↦ ⟨X, tX, hT1, hcc, R, hR, hfin, hunb⟩⟩
  rintro ⟨X, tX, hT1, hcc, R, hR, -, hunb⟩
  let _ : TopologicalSpace X := tX
  have : T1Space X := hT1
  have : CountablyCompactSpace X := hcc
  obtain ⟨Y, -, hYsep, hYT1, hYcc, hRY, hRYfin, hRYunb⟩ :=
    exists_closed_separable_subspace_unbounded_cliques hR hunb
  exact ⟨↥Y, inferInstance, hYsep, hYT1, hYcc,
    Prod.map (Subtype.val : ↥Y → X) Subtype.val ⁻¹' R, hRY, hRYfin, hRYunb⟩

/-- Separable reflection for the Hausdorff formulation of the main open question. -/
theorem hausdorffCountablyCompactUnboundedCliquesQuestion_iff_separable :
    HausdorffCountablyCompactUnboundedCliquesQuestion.{u} ↔
      ∃ (X : Type u) (tX : TopologicalSpace X),
        @SeparableSpace X tX ∧ @T2Space X tX ∧ @CountablyCompactSpace X tX ∧
          ∃ R : Set (X × X),
            @IsClosedOrthogonality X tX R ∧ HasFiniteCliques R ∧ ¬ HasBoundedCliques R := by
  rw [hausdorffCountablyCompactUnboundedCliquesQuestion_iff]
  refine ⟨?_, fun ⟨X, tX, _, hT2, hcc, R, hR, hfin, hunb⟩ ↦ ⟨X, tX, hT2, hcc, R, hR, hfin, hunb⟩⟩
  rintro ⟨X, tX, hT2, hcc, R, hR, -, hunb⟩
  let _ : TopologicalSpace X := tX
  have : T2Space X := hT2
  have : CountablyCompactSpace X := hcc
  obtain ⟨Y, -, hYsep, hYcc, hRY, hRYfin, hRYunb⟩ :=
    exists_closed_separable_subspace_unbounded_cliques_aux hR hunb
  exact ⟨↥Y, inferInstance, hYsep, inferInstance, hYcc,
    Prod.map (Subtype.val : ↥Y → X) Subtype.val ⁻¹' R, hRY, hRYfin, hRYunb⟩

end SeparableReflection

/-! ### 3. Metacompact, paracompact, and metrizable equivalences -/

section MetacompactEquivalence

variable {X : Type*} [TopologicalSpace X]

/-- Every metacompact $T_1$ space with finite cliques is compact, combining the $T_1$ countable
compactness equivalence with the Arens--Dugundji theorem. -/
theorem compactSpace_of_metacompactSpace_finiteCliqueSpace [T1Space X] [MetacompactSpace X]
    [FiniteCliqueSpace X] : CompactSpace X := by
  have : CountablyCompactSpace X :=
    finiteCliqueSpace_iff_countablyCompactSpace.mp ‹FiniteCliqueSpace X›
  exact compactSpace_of_countablyCompactSpace_metacompactSpace

/-- On a metacompact $T_1$ space, `FiniteCliqueSpace` is equivalent to `CompactSpace`. -/
theorem finiteCliqueSpace_iff_compactSpace_of_metacompactSpace [T1Space X] [MetacompactSpace X] :
    FiniteCliqueSpace X ↔ CompactSpace X :=
  ⟨fun _ ↦ compactSpace_of_metacompactSpace_finiteCliqueSpace, fun _ ↦ inferInstance⟩

/-- On a metacompact $T_1$ space, `BoundedCliqueSpace` is equivalent to `CompactSpace`. -/
theorem boundedCliqueSpace_iff_compactSpace_of_metacompactSpace [T1Space X]
    [MetacompactSpace X] : BoundedCliqueSpace X ↔ CompactSpace X :=
  ⟨fun _ ↦ compactSpace_of_metacompactSpace_finiteCliqueSpace, fun _ ↦ inferInstance⟩

/-- On a metacompact $T_1$ space, `FiniteCliqueSpace` is equivalent to `BoundedCliqueSpace`. -/
theorem finiteCliqueSpace_iff_boundedCliqueSpace_of_metacompactSpace [T1Space X]
    [MetacompactSpace X] : FiniteCliqueSpace X ↔ BoundedCliqueSpace X :=
  (finiteCliqueSpace_iff_compactSpace_of_metacompactSpace (X := X)).trans
    (boundedCliqueSpace_iff_compactSpace_of_metacompactSpace (X := X)).symm

/-- Five-way equivalence on a metacompact $T_1$ space: finite cliques, bounded cliques, finite
open chromatic number, compactness, and countable compactness all coincide. -/
theorem metacompactSpace_t1_clique_tfae [T1Space X] [MetacompactSpace X] :
    List.TFAE [FiniteCliqueSpace X, BoundedCliqueSpace X, FiniteOpenChromaticSpace X,
      CompactSpace X, CountablyCompactSpace X] := by
  tfae_have 4 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 1 := fun _ ↦ inferInstance
  tfae_have 1 → 5 := finiteCliqueSpace_iff_countablyCompactSpace.mp
  tfae_have 5 → 4 := fun _ ↦ compactSpace_of_countablyCompactSpace_metacompactSpace
  tfae_finish

/-- Every paracompact $T_1$ space with finite cliques is compact. -/
theorem compactSpace_of_paracompactSpace_finiteCliqueSpace [T1Space X] [ParacompactSpace X]
    [FiniteCliqueSpace X] : CompactSpace X :=
  compactSpace_of_metacompactSpace_finiteCliqueSpace

/-- On a paracompact $T_1$ space, `FiniteCliqueSpace` is equivalent to `CompactSpace`. -/
theorem finiteCliqueSpace_iff_compactSpace_of_paracompactSpace [T1Space X] [ParacompactSpace X] :
    FiniteCliqueSpace X ↔ CompactSpace X :=
  finiteCliqueSpace_iff_compactSpace_of_metacompactSpace

/-- Five-way equivalence of clique and compactness properties on a paracompact $T_1$ space. -/
theorem paracompactSpace_t1_clique_tfae [T1Space X] [ParacompactSpace X] :
    List.TFAE [FiniteCliqueSpace X, BoundedCliqueSpace X, FiniteOpenChromaticSpace X,
      CompactSpace X, CountablyCompactSpace X] :=
  metacompactSpace_t1_clique_tfae

/-- On a metrizable space, `FiniteCliqueSpace` is equivalent to `CompactSpace` as a special case
of the paracompact/metacompact equivalence. -/
theorem finiteCliqueSpace_iff_compactSpace_of_metrizableSpace [MetrizableSpace X] :
    FiniteCliqueSpace X ↔ CompactSpace X := by
  let : MetricSpace X := metrizableSpaceMetric X
  exact finiteCliqueSpace_iff_compactSpace_of_paracompactSpace

/-- Five-way equivalence of clique and compactness properties on a metrizable space. -/
theorem metrizableSpace_clique_tfae [MetrizableSpace X] :
    List.TFAE [FiniteCliqueSpace X, BoundedCliqueSpace X, FiniteOpenChromaticSpace X,
      CompactSpace X, CountablyCompactSpace X] := by
  let : MetricSpace X := metrizableSpaceMetric X
  exact paracompactSpace_t1_clique_tfae

end MetacompactEquivalence

/-! ### 4. Structural profile of any countably compact witness without bounded cliques -/

section WitnessProfile

/-- Structural profile of any countably compact space $X$ failing `BoundedCliqueSpace`: $X$ has
finite cliques, yet is non-compact, non-sequentially-compact, non-$\omega$-bounded,
non-metacompact (hence non-paracompact and non-metrizable), not $u$-compact for any free
ultrafilter $u \in \mathrm{Ultrafilter.remainderSet}\ \mathbb{N}$, and its countable power
$X^\omega$ (`ℕ → X`) is not countably compact. -/
theorem witness_profile_of_countablyCompact_not_boundedCliqueSpace {X : Type*}
    [TopologicalSpace X] [CountablyCompactSpace X] (hnb : ¬ BoundedCliqueSpace X) :
    FiniteCliqueSpace X ∧ ¬ CompactSpace X ∧ ¬ SeqCompactSpace X ∧ ¬ OmegaBoundedSpace X ∧
      ¬ MetacompactSpace X ∧ ¬ ParacompactSpace X ∧ ¬ MetrizableSpace X ∧
      (∀ u ∈ Ultrafilter.remainderSet ℕ, ¬ UltrafilterCompactSpace u X) ∧
      ¬ CountablyCompactSpace (ℕ → X) := by
  have hnot_meta : ¬ MetacompactSpace X := fun _ ↦
    hnb (by have : CompactSpace X := compactSpace_of_countablyCompactSpace_metacompactSpace
            exact inferInstance)
  have hnot_para : ¬ ParacompactSpace X := fun _ ↦ hnot_meta inferInstance
  have hnot_metr : ¬ MetrizableSpace X := fun _ ↦ by
    let : MetricSpace X := metrizableSpaceMetric X
    exact hnot_para inferInstance
  exact ⟨inferInstance, fun _ ↦ hnb inferInstance, fun _ ↦ hnb inferInstance,
    fun hω ↦ hnb (boundedCliqueSpace_of_omegaBoundedSpace hω), hnot_meta, hnot_para, hnot_metr,
    fun u hu _ ↦ hnb (boundedCliqueSpace_of_ultrafilterCompactSpace_mem_remainderSet hu),
    fun _ ↦ hnb boundedCliqueSpace_of_countablyCompactSpace_nat_fun⟩

/-- Equivalence characterizing `CountablyCompactUnboundedCliquesQuestion.{u}` by the existence of
a separable countably compact $T_1$ witness in `Type u` failing `BoundedCliqueSpace` and
satisfying the full structural exclusion profile simultaneously. -/
theorem exists_separable_witness_with_profile_iff :
    CountablyCompactUnboundedCliquesQuestion.{u} ↔
      ∃ (X : Type u) (tX : TopologicalSpace X),
        @SeparableSpace X tX ∧ @T1Space X tX ∧ @CountablyCompactSpace X tX ∧
          ¬ @BoundedCliqueSpace X tX ∧ @FiniteCliqueSpace X tX ∧ ¬ @CompactSpace X tX ∧
          ¬ @SeqCompactSpace X tX ∧ ¬ @OmegaBoundedSpace X tX ∧ ¬ @MetacompactSpace X tX ∧
          ¬ @ParacompactSpace X tX ∧ ¬ @MetrizableSpace X tX ∧
          (∀ u ∈ Ultrafilter.remainderSet ℕ, ¬ @UltrafilterCompactSpace u X tX) ∧
          ¬ @CountablyCompactSpace (ℕ → X) (@Pi.topologicalSpace ℕ (fun _ ↦ X) fun _ ↦ tX) := by
  rw [countablyCompactUnboundedCliquesQuestion_iff_separable]
  constructor
  · rintro ⟨X, tX, hsep, hT1, hcc, R, hR, -, hunb⟩
    let _ : TopologicalSpace X := tX
    have : CountablyCompactSpace X := hcc
    have hnb : ¬ BoundedCliqueSpace X := fun hb ↦ hunb (boundedCliqueSpace_iff.mp hb hR)
    obtain ⟨hfc, hnc, hnseq, hnω, hnmeta, hnpara, hnmetr, hnu, hnpow⟩ :=
      witness_profile_of_countablyCompact_not_boundedCliqueSpace hnb
    exact ⟨X, tX, hsep, hT1, hcc, hnb, hfc, hnc, hnseq, hnω, hnmeta, hnpara, hnmetr, hnu, hnpow⟩
  · rintro ⟨X, tX, hsep, hT1, hcc, hnb, hfc, -⟩
    let _ : TopologicalSpace X := tX
    rw [boundedCliqueSpace_iff] at hnb; push Not at hnb
    obtain ⟨R, hR, hunb⟩ := hnb
    exact ⟨X, tX, hsep, hT1, hcc, R, hR, finiteCliqueSpace_iff.mp hfc hR, hunb⟩

/-- Hausdorff counterpart of `exists_separable_witness_with_profile_iff` for
`HausdorffCountablyCompactUnboundedCliquesQuestion.{u}`. -/
theorem hausdorff_exists_separable_witness_with_profile_iff :
    HausdorffCountablyCompactUnboundedCliquesQuestion.{u} ↔
      ∃ (X : Type u) (tX : TopologicalSpace X),
        @SeparableSpace X tX ∧ @T2Space X tX ∧ @CountablyCompactSpace X tX ∧
          ¬ @BoundedCliqueSpace X tX ∧ @FiniteCliqueSpace X tX ∧ ¬ @CompactSpace X tX ∧
          ¬ @SeqCompactSpace X tX ∧ ¬ @OmegaBoundedSpace X tX ∧ ¬ @MetacompactSpace X tX ∧
          ¬ @ParacompactSpace X tX ∧ ¬ @MetrizableSpace X tX ∧
          (∀ u ∈ Ultrafilter.remainderSet ℕ, ¬ @UltrafilterCompactSpace u X tX) ∧
          ¬ @CountablyCompactSpace (ℕ → X) (@Pi.topologicalSpace ℕ (fun _ ↦ X) fun _ ↦ tX) := by
  rw [hausdorffCountablyCompactUnboundedCliquesQuestion_iff_separable]
  constructor
  · rintro ⟨X, tX, hsep, hT2, hcc, R, hR, -, hunb⟩
    let _ : TopologicalSpace X := tX
    have : CountablyCompactSpace X := hcc
    have hnb : ¬ BoundedCliqueSpace X := fun hb ↦ hunb (boundedCliqueSpace_iff.mp hb hR)
    obtain ⟨hfc, hnc, hnseq, hnω, hnmeta, hnpara, hnmetr, hnu, hnpow⟩ :=
      witness_profile_of_countablyCompact_not_boundedCliqueSpace hnb
    exact ⟨X, tX, hsep, hT2, hcc, hnb, hfc, hnc, hnseq, hnω, hnmeta, hnpara, hnmetr, hnu, hnpow⟩
  · rintro ⟨X, tX, hsep, hT2, hcc, hnb, hfc, -⟩
    let _ : TopologicalSpace X := tX
    rw [boundedCliqueSpace_iff] at hnb; push Not at hnb
    obtain ⟨R, hR, hunb⟩ := hnb
    exact ⟨X, tX, hsep, hT2, hcc, R, hR, finiteCliqueSpace_iff.mp hfc hR, hunb⟩

end WitnessProfile

/-! ### 5. Concrete intended-domain benchmarks and sharpness -/

section Benchmarks

/-- Non-vacuity benchmark for `BoundedCliqueSpace.of_surjective` on the non-injective projection
`Prod.fst : unitInterval × unitInterval → unitInterval`. -/
theorem boundedCliqueSpace_unitInterval_of_fst_surjective : BoundedCliqueSpace unitInterval :=
  BoundedCliqueSpace.of_surjective (X := unitInterval × unitInterval) continuous_fst
    Prod.fst_surjective

/-- Non-vacuity benchmark for `boundedCliqueSpace_subtype_of_isClosed` on closed initial segments
`Set.Iic α` of the non-compact ambient space `FirstUncountableOrdinal` ($\omega_1$). -/
theorem boundedCliqueSpace_Iic_firstUncountableOrdinal (α : FirstUncountableOrdinal) :
    BoundedCliqueSpace ↥(Set.Iic α) := by
  have : BoundedCliqueSpace FirstUncountableOrdinal := boundedCliqueSpace_firstUncountableOrdinal
  exact boundedCliqueSpace_subtype_of_isClosed isClosed_Iic

/-- Non-vacuity benchmark for `boundedCliqueSpace_subtype_of_isClosed` on the closed half-interval
`{x : unitInterval | (x : ℝ) ≤ 1 / 2}` inside `[0, 1]`. -/
theorem boundedCliqueSpace_lowerHalf_unitInterval :
    BoundedCliqueSpace ↥({x : unitInterval | (x : ℝ) ≤ 1 / 2}) :=
  boundedCliqueSpace_subtype_of_isClosed (isClosed_le continuous_subtype_val continuous_const)

private lemma not_compactSpace_real : ¬ CompactSpace ℝ := fun _ ↦ by
  have hcov : (univ : Set ℝ) ⊆ ⋃ n : ℕ, Set.Iio (n : ℝ) := fun x _ ↦
    let ⟨n, hn⟩ := exists_nat_gt x; mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun n : ℕ ↦ Set.Iio (n : ℝ))
    (fun _ ↦ isOpen_Iio) hcov
  obtain ⟨n, hns, hlt⟩ := mem_iUnion₂.mp (hs (mem_univ ((s.sup id : ℕ) : ℝ)))
  exact (Nat.cast_le.mpr (Finset.le_sup (f := id) hns)).not_gt hlt

/-- Non-vacuity benchmark for `metacompactSpace_t1_clique_tfae` on $\mathbb{R}$: since $\mathbb{R}$
is paracompact (hence metacompact), $T_1$, and non-compact, it fails `FiniteCliqueSpace`,
`BoundedCliqueSpace`, `FiniteOpenChromaticSpace`, and `CountablyCompactSpace`. -/
theorem not_finiteCliqueSpace_and_not_boundedCliqueSpace_real :
    ¬ FiniteCliqueSpace ℝ ∧ ¬ BoundedCliqueSpace ℝ ∧
      ¬ FiniteOpenChromaticSpace ℝ ∧ ¬ CountablyCompactSpace ℝ := by
  have htfae := metacompactSpace_t1_clique_tfae (X := ℝ)
  exact ⟨fun h ↦ not_compactSpace_real ((htfae.out 1 4).mp h),
    fun h ↦ not_compactSpace_real ((htfae.out 2 4).mp h),
    fun h ↦ not_compactSpace_real ((htfae.out 3 4).mp h),
    fun h ↦ not_compactSpace_real ((htfae.out 5 4).mp h)⟩

/-- Sharpness of the `[MetacompactSpace X]` hypothesis in `metacompactSpace_t1_clique_tfae`:
`FirstUncountableOrdinal` ($\omega_1$) is $T_2$ (hence $T_1$) and satisfies
`FiniteOpenChromaticSpace`, `BoundedCliqueSpace`, `FiniteCliqueSpace`, and `CountablyCompactSpace`,
yet fails both `CompactSpace` and `MetacompactSpace`. -/
theorem firstUncountableOrdinal_sharpness_metacompact :
    T2Space FirstUncountableOrdinal ∧ FiniteOpenChromaticSpace FirstUncountableOrdinal ∧
      BoundedCliqueSpace FirstUncountableOrdinal ∧ FiniteCliqueSpace FirstUncountableOrdinal ∧
      CountablyCompactSpace FirstUncountableOrdinal ∧
      ¬ CompactSpace FirstUncountableOrdinal ∧ ¬ MetacompactSpace FirstUncountableOrdinal := by
  have hfoc : FiniteOpenChromaticSpace FirstUncountableOrdinal :=
    finiteOpenChromaticSpace_firstUncountableOrdinal
  exact ⟨t2Space_firstUncountableOrdinal, hfoc, inferInstance, inferInstance,
    countablyCompactSpace_firstUncountableOrdinal, not_compactSpace_firstUncountableOrdinal,
    not_metacompactSpace_firstUncountableOrdinal⟩

end Benchmarks

end Papers.arxiv_2608_13320

end
