module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suyoung Choi, Tao Gong, "On Sections of
   Quotient maps by Isometries", arXiv:2609.26452, https://arxiv.org/abs/2609.26452. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.IsometryFixedPoints
public import Papers.arxiv_2609_26452.Defs
public import TauCeti.Topology.Algebra.GroupAction.FreeLocus
public import TauCeti.Topology.ConnectedComponents

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.ProperAction.CompactlyGenerated
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Path
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Algebra.ProperAction.Slice
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Free Locus, Section Freeness on Components, and Reflection Transitivity

This module formalizes the geometric core of Section 2 of Suyoung Choi and Tao Gong,
*On Sections of Quotient maps by Isometries* (`arXiv:2609.26452`):

1. **Codimension-one fixed-point consequences**:
   `isReflectionOver_iff_exists_codim_one_fixedTangentSubspace` characterizes reflections over a
   smooth boundaryless Riemannian manifold `(M, I)` in terms of codimension-one fixed tangent
   subspaces `Riemannian.fixedTangentSubspace`, showing that every reflection is a non-identity
   involution (`IsReflectionOver.ne_one_and_mul_self`) and that any family or stabilizer fixing a
   codimension-one tangent subspace generates a `ℤ / 2` subgroup spanned by a unique reflection
   (`exists_isReflectionOver_of_codim_one_fixedTangentSubspace`,
   `stabilizer_codim_one_fixedTangentSubspace`).
2. **Openness, density, and principal-bundle structure of the free locus**:
   `isOpen_freeLocus_and_dense` proves via normal-ball slice stabilizer minimality that the free
   locus `TauCeti.freeLocus G M` of a proper faithful discrete Riemannian isometry action on a
   connected manifold is open and dense (hence nonempty). Moreover,
   `isQuotientCoveringMap_freeLocus` and `freeLocus_homeomorph_of_section` establish the
   `G`-covering map `F → F / G` and its `G`-equivariant trivialization `G × (F / G) ≃ₜ F` induced
   by any continuous section of `M → M / G`.
3. **Freeness of the induced `G`-action on `π₀(F)`**:
   `eq_one_of_smul_connectedComponents_freeLocus_eq`, `isCancelSMul_connectedComponents_freeLocus`,
   and `eq_one_of_image_smul_connectedComponentIn_freeLocus_eq` show that when `M → M / G` admits
   a continuous section, no non-identity element of `G` preserves a connected component of the free
   locus.
4. **Transitivity of the reflection subgroup `W` on `π₀(F)`**:
   `isPretransitive_reflectionSubgroup_connectedComponents` and
   `exists_reflectionSubgroup_smul_connectedComponentIn_eq` prove that `reflectionSubgroup I G M`
   acts transitively on the connected components of `TauCeti.freeLocus G M`, chaining normal-ball
   slices along ambient paths and crossing reflection hyperplanes via orthogonal half-ball
   reflections while avoiding codimension-`≥ 2` strata.

## Main declarations

* `Papers.arxiv_2609_26452.isReflectionOver_iff_exists_codim_one_fixedTangentSubspace`
* `Papers.arxiv_2609_26452.IsReflectionOver.ne_one_and_mul_self`
* `Papers.arxiv_2609_26452.exists_isReflectionOver_of_codim_one_fixedTangentSubspace`
* `Papers.arxiv_2609_26452.stabilizer_codim_one_fixedTangentSubspace`
* `Papers.arxiv_2609_26452.isOpen_freeLocus_and_dense`
* `Papers.arxiv_2609_26452.freeLocus_nonempty`
* `Papers.arxiv_2609_26452.isQuotientCoveringMap_freeLocus`
* `Papers.arxiv_2609_26452.restrictSectionToFreeLocus`
* `Papers.arxiv_2609_26452.freeLocus_homeomorph_of_section`
* `Papers.arxiv_2609_26452.eq_one_of_smul_connectedComponents_freeLocus_eq`
* `Papers.arxiv_2609_26452.isCancelSMul_connectedComponents_freeLocus`
* `Papers.arxiv_2609_26452.eq_one_of_image_smul_connectedComponentIn_freeLocus_eq`
* `Papers.arxiv_2609_26452.isPretransitive_reflectionSubgroup_connectedComponents`
* `Papers.arxiv_2609_26452.exists_reflectionSubgroup_smul_connectedComponentIn_eq`

## Source correspondence

* `main.tex`,  (lines 101–123):
  `isReflectionOver_iff_exists_codim_one_fixedTangentSubspace`,
  `IsReflectionOver.ne_one_and_mul_self`,
  `exists_isReflectionOver_of_codim_one_fixedTangentSubspace`,
  `stabilizer_codim_one_fixedTangentSubspace`.
* `main.tex`,  (Lemma 2, lines 138–151):
  `isOpen_freeLocus_and_dense`, `freeLocus_nonempty`, `isQuotientCoveringMap_freeLocus`,
  `restrictSectionToFreeLocus`, `freeLocus_homeomorph_of_section`.
* `main.tex`,  (Lemma 3,
  lines 155–162): `eq_one_of_smul_connectedComponents_freeLocus_eq`,
  `isCancelSMul_connectedComponents_freeLocus`,
  `eq_one_of_image_smul_connectedComponentIn_freeLocus_eq`.
* `main.tex`,  (Proposition 4,
  lines 175–189): `isPretransitive_reflectionSubgroup_connectedComponents`,
  `exists_reflectionSubgroup_smul_connectedComponentIn_eq`.

## Formalization Notes

None.
-/

public section

open Bundle Function Manifold Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Pointwise Topology

noncomputable section

namespace Papers.arxiv_2609_26452

/-! ### 1. Codimension-One Fixed-Point Consequences -/

section ReflectionConsequences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {G : Type*} [Group G] [MulAction G M]

/-- An element `r : G` acting by smooth Riemannian isometries on `(M, I)` is a reflection over `M`
if and only if `r` fixes some point `x : M` at which `Riemannian.fixedTangentSubspace I {r} x` has
codimension `1`. -/
theorem isReflectionOver_iff_exists_codim_one_fixedTangentSubspace
    (hact : IsIsometricRiemannianAction I G M) (r : G) :
    IsReflectionOver I G M r ↔
      ∃ x ∈ MulAction.fixedBy M r,
        Module.finrank ℝ (Riemannian.fixedTangentSubspace I ({r} : Set G) x) + 1 =
          Module.finrank ℝ E := by
  have hS : ∀ g ∈ ({r} : Set G),
      ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = g • y :=
    fun g _ ↦ hact.exists_riemannianIsometry g
  constructor
  · rintro ⟨hdim, x, hx, hemb⟩
    have hxS : x ∈ ⋂ g ∈ ({r} : Set G), MulAction.fixedBy M g := by simpa using hx
    have h1 :=
      Riemannian.finrank_submanifoldTangentSubspace_fixedBy hS (mem_connectedComponentIn hxS)
    rw [Set.biInter_singleton] at h1
    have h2 := hemb.finrank_submanifoldTangentSubspace (by simp : (1 : ℕ∞ω) ≤ ∞)
      (mem_connectedComponentIn hx)
    exact ⟨x, hx, by omega⟩
  · rintro ⟨x, hx, hcodim⟩
    have hxS : x ∈ ⋂ g ∈ ({r} : Set G), MulAction.fixedBy M g := by simpa using hx
    have hemb := Riemannian.isEmbeddedSubmanifold_connectedComponentIn_fixedBy hS hxS
    rw [Set.biInter_singleton] at hemb
    have hdim_eq :
        Module.finrank ℝ (Riemannian.fixedTangentSubspace I ({r} : Set G) x) =
          Module.finrank ℝ E - 1 := by omega
    rw [hdim_eq] at hemb
    exact ⟨by omega, x, hx, hemb⟩

/-- Every reflection `r : G` over a connected Riemannian manifold under a faithful isometric action
is a non-identity involution. -/
theorem IsReflectionOver.ne_one_and_mul_self [PreconnectedSpace M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) {r : G} (hr : IsReflectionOver I G M r) :
    r ≠ 1 ∧ r * r = 1 := by
  obtain ⟨x, hx, hcodim⟩ :=
    (isReflectionOver_iff_exists_codim_one_fixedTangentSubspace hact r).1 hr
  obtain ⟨hr1, hrr, _, _⟩ :=
    Riemannian.codim_one_fixedBy_singleton_zmod2 I M hact.exists_riemannianIsometry hx hcodim
  exact ⟨hr1, hrr⟩

/-- Every reflection `r : G` over a connected Riemannian manifold under a faithful isometric action
is distinct from `1`. -/
theorem IsReflectionOver.ne_one [PreconnectedSpace M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) {r : G} (hr : IsReflectionOver I G M r) :
    r ≠ 1 :=
  (hr.ne_one_and_mul_self hact).1

/-- Every reflection `r : G` over a connected Riemannian manifold under a faithful isometric action
has order dividing `2` (`r * r = 1`). -/
theorem IsReflectionOver.mul_self [PreconnectedSpace M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) {r : G} (hr : IsReflectionOver I G M r) :
    r * r = 1 :=
  (hr.ne_one_and_mul_self hact).2

/-- Every reflection `r : G` over a connected Riemannian manifold under a faithful isometric action
equals its own inverse. -/
theorem IsReflectionOver.inv_eq [PreconnectedSpace M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) {r : G} (hr : IsReflectionOver I G M r) :
    r⁻¹ = r :=
  inv_eq_of_mul_eq_one_right (hr.mul_self hact)

/-- If a subset `S ⊆ G` fixes a point `x : M` of a connected Riemannian manifold under a faithful
isometric action and `Riemannian.fixedTangentSubspace I S x` has codimension `1`, then `S` contains
a reflection `r` over `M` with `r ≠ 1`, `r * r = 1`, and `Subgroup.closure S ⊆ {1, r}`. -/
theorem exists_isReflectionOver_of_codim_one_fixedTangentSubspace
    [PreconnectedSpace M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) {S : Set G} {x : M}
    (hx : x ∈ ⋂ g ∈ S, MulAction.fixedBy M g)
    (hcodim : Module.finrank ℝ (Riemannian.fixedTangentSubspace I S x) + 1 = Module.finrank ℝ E) :
    ∃ r ∈ S, IsReflectionOver I G M r ∧ r ≠ 1 ∧ r * r = 1 ∧
      ∀ g ∈ Subgroup.closure S, g = 1 ∨ g = r := by
  obtain ⟨r, hrS, hr1, hrr, hdich, _, hmf⟩ :=
    Riemannian.codim_one_fixedBy_zmod2 I M hact.exists_riemannianIsometry hx hcodim
  have hxr : x ∈ MulAction.fixedBy M r := mem_iInter₂.1 hx r hrS
  have hW_eq : Riemannian.fixedTangentSubspace I ({r} : Set G) x =
      Riemannian.fixedTangentSubspace I S x := by
    apply le_antisymm
    · intro v hv
      have hv_mf := Riemannian.mem_fixedTangentSubspace_singleton_iff.1 hv
      have hv_refl : ((Riemannian.fixedTangentSubspace I S x).reflection v : E) = (v : E) :=
        (hmf v).symm.trans hv_mf
      exact (Submodule.reflection_eq_self_iff v).1 hv_refl
    · exact Riemannian.fixedTangentSubspace_antitone I (singleton_subset_iff.2 hrS) x
  have hrefl : IsReflectionOver I G M r :=
    (isReflectionOver_iff_exists_codim_one_fixedTangentSubspace hact r).2
      ⟨x, hxr, hW_eq ▸ hcodim⟩
  exact ⟨r, hrS, hrefl, hr1, hrr, hdich⟩

/-- If the stabilizer `MulAction.stabilizer G y` fixes a codimension-one subspace of
`TangentSpace I y` on a connected Riemannian manifold under a faithful isometric action, then
`MulAction.stabilizer G y` consists of `{1, r}` for a unique non-identity element `r`, which is a
reflection over `M` belonging to `reflectionSubgroup I G M`. -/
theorem stabilizer_codim_one_fixedTangentSubspace [PreconnectedSpace M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) {y : M}
    (hcodim : Module.finrank ℝ
      (Riemannian.fixedTangentSubspace I (MulAction.stabilizer G y : Set G) y) + 1 =
        Module.finrank ℝ E) :
    ∃ r ∈ MulAction.stabilizer G y,
      IsReflectionOver I G M r ∧ r ∈ reflectionSubgroup I G M ∧ r ≠ 1 ∧ r * r = 1 ∧
      (∀ g ∈ MulAction.stabilizer G y, g = 1 ∨ g = r) ∧
      (∀ g ∈ MulAction.stabilizer G y, g ≠ 1 → g = r) := by
  have hy : y ∈ ⋂ g ∈ (MulAction.stabilizer G y : Set G), MulAction.fixedBy M g :=
    mem_iInter₂.2 fun g hg ↦ MulAction.mem_fixedBy.2 (MulAction.mem_stabilizer_iff.1 hg)
  obtain ⟨r, hr_stab, hrefl, hr1, hrr, hdich⟩ :=
    exists_isReflectionOver_of_codim_one_fixedTangentSubspace hact hy hcodim
  rw [Subgroup.closure_eq (MulAction.stabilizer G y)] at hdich
  exact ⟨r, hr_stab, hrefl, mem_reflectionSubgroup_of_isReflectionOver I G M hrefl, hr1, hrr,
    hdich, fun g hg hne ↦ (hdich g hg).resolve_left hne⟩

end ReflectionConsequences

/-! ### 2. Free Locus: Openness, Density, and Principal `G`-Bundle Trivialization -/

section OrbitFreeLocusRestriction

variable {G M : Type*} [Group G] [MulAction G M]

/-- The canonical map `(freeLocus G M) / G → M / G` induced by the subtype inclusion
`TauCeti.freeLocus G M → M`. -/
def freeLocusQuotientMap :
    MulAction.orbitRel.Quotient G (TauCeti.freeLocus G M) → MulAction.orbitRel.Quotient G M :=
  Quotient.lift (fun x : TauCeti.freeLocus G M ↦ orbitProj G x.1) fun a b hab ↦ by
    obtain ⟨g, hg⟩ : ∃ g : G, g • b = a := hab
    exact Quotient.sound ⟨g, congrArg Subtype.val hg⟩

@[simp]
theorem freeLocusQuotientMap_mk (x : TauCeti.freeLocus G M) :
    freeLocusQuotientMap (Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M)) x) =
      orbitProj G x.1 := by
  rfl

/-- Restrict a section `s : M / G → M` of `orbitProj G` to a section of
`Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M))`. -/
def restrictSectionToFreeLocus
    (s : MulAction.orbitRel.Quotient G M → M)
    (hs_sec : ∀ y : MulAction.orbitRel.Quotient G M, orbitProj G (s y) = y)
    (y : MulAction.orbitRel.Quotient G (TauCeti.freeLocus G M)) :
    TauCeti.freeLocus G M :=
  ⟨s (freeLocusQuotientMap y), by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    have hq : orbitProj G (s (orbitProj G x.1)) = orbitProj G x.1 := hs_sec (orbitProj G x.1)
    exact (TauCeti.mem_freeLocus_iff_of_quotientMk_eq G M hq).2 x.2⟩

@[simp]
theorem coe_restrictSectionToFreeLocus
    (s : MulAction.orbitRel.Quotient G M → M)
    (hs_sec : ∀ y : MulAction.orbitRel.Quotient G M, orbitProj G (s y) = y)
    (y : MulAction.orbitRel.Quotient G (TauCeti.freeLocus G M)) :
    (restrictSectionToFreeLocus s hs_sec y : M) = s (freeLocusQuotientMap y) := by
  rfl

/-- `restrictSectionToFreeLocus` is a right inverse to the orbit projection on
`TauCeti.freeLocus G M`. -/
@[simp]
theorem quotientMk_restrictSectionToFreeLocus
    (s : MulAction.orbitRel.Quotient G M → M)
    (hs_sec : ∀ y : MulAction.orbitRel.Quotient G M, orbitProj G (s y) = y)
    (y : MulAction.orbitRel.Quotient G (TauCeti.freeLocus G M)) :
    Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M))
      (restrictSectionToFreeLocus s hs_sec y) = y := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  have hq : orbitProj G (restrictSectionToFreeLocus s hs_sec
      (Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M)) x)).1 = orbitProj G x.1 := by
    rw [coe_restrictSectionToFreeLocus, freeLocusQuotientMap_mk]
    exact hs_sec (orbitProj G x.1)
  obtain ⟨g, hg⟩ : ∃ g : G, g • x.1 = (restrictSectionToFreeLocus s hs_sec
      (Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M)) x)).1 := Quotient.exact hq
  exact Quotient.sound ⟨g, Subtype.ext hg⟩

private lemma exists_deck_smul_eq
    (sF : MulAction.orbitRel.Quotient G (TauCeti.freeLocus G M) → TauCeti.freeLocus G M)
    (hsF_sec : ∀ y, Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M)) (sF y) = y)
    (x : TauCeti.freeLocus G M) :
    ∃ g : G, g • sF (Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M)) x) = x :=
  Quotient.exact (hsF_sec (Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M)) x)).symm

private def sectionDeckElement
    (sF : MulAction.orbitRel.Quotient G (TauCeti.freeLocus G M) → TauCeti.freeLocus G M)
    (hsF_sec : ∀ y, Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M)) (sF y) = y)
    (x : TauCeti.freeLocus G M) : G :=
  (exists_deck_smul_eq sF hsF_sec x).choose

private lemma sectionDeckElement_spec
    (sF : MulAction.orbitRel.Quotient G (TauCeti.freeLocus G M) → TauCeti.freeLocus G M)
    (hsF_sec : ∀ y, Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M)) (sF y) = y)
    (x : TauCeti.freeLocus G M) :
    sectionDeckElement sF hsF_sec x •
      sF (Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M)) x) = x :=
  (exists_deck_smul_eq sF hsF_sec x).choose_spec

end OrbitFreeLocusRestriction

section TopologicalFreeLocusBundle

variable {G M : Type*} [TopologicalSpace G] [DiscreteTopology G] [Group G] [MulAction G M]
  [TopologicalSpace M]

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Continuity of `freeLocusQuotientMap`. -/
theorem continuous_freeLocusQuotientMap :
    Continuous (freeLocusQuotientMap (G := G) (M := M)) :=
  (continuous_quotient_mk'.comp continuous_subtype_val).quotient_lift _

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Continuity of `restrictSectionToFreeLocus` when `s` is continuous. -/
theorem continuous_restrictSectionToFreeLocus
    {s : MulAction.orbitRel.Quotient G M → M} (hs_cont : Continuous s)
    (hs_sec : ∀ y : MulAction.orbitRel.Quotient G M, orbitProj G (s y) = y) :
    Continuous (restrictSectionToFreeLocus s hs_sec) :=
  (hs_cont.comp continuous_freeLocusQuotientMap).subtype_mk _

private lemma continuous_sectionDeckElement [T2Space M] [LocallyCompactSpace M]
    [ContinuousConstSMul G M] [ProperlyDiscontinuousSMul G M]
    (sF : MulAction.orbitRel.Quotient G (TauCeti.freeLocus G M) → TauCeti.freeLocus G M)
    (hsF_cont : Continuous sF)
    (hsF_sec : ∀ y, Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M)) (sF y) = y) :
    Continuous (sectionDeckElement sF hsF_sec) := by
  let πF : TauCeti.freeLocus G M →
      MulAction.orbitRel.Quotient G (TauCeti.freeLocus G M) :=
    Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M))
  refine continuous_discrete_rng.2 fun g₀ ↦ isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  have hxg₀ : sectionDeckElement sF hsF_sec x = g₀ := hx
  let z₀ : TauCeti.freeLocus G M := sF (πF x)
  have hxz₀ : g₀ • z₀ = x := hxg₀ ▸ sectionDeckElement_spec sF hsF_sec x
  obtain ⟨U, hU, hdisj⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G z₀
  have h1 : (fun x' : TauCeti.freeLocus G M ↦ g₀⁻¹ • x') ⁻¹' U ∈ 𝓝 x := by
    refine (continuous_const_smul g₀⁻¹).continuousAt.preimage_mem_nhds ?_
    rwa [inv_smul_eq_iff.2 hxz₀.symm]
  have h2 : (sF ∘ πF) ⁻¹' U ∈ 𝓝 x :=
    (hsF_cont.comp continuous_quotient_mk').continuousAt.preimage_mem_nhds hU
  filter_upwards [Filter.inter_mem h1 h2] with x' ⟨hx'₁, hx'₂⟩
  change sectionDeckElement sF hsF_sec x' = g₀
  let g' : G := sectionDeckElement sF hsF_sec x'
  have hx' : g' • sF (πF x') = x' := sectionDeckElement_spec sF hsF_sec x'
  have hmem : (g₀⁻¹ * g') • sF (πF x') ∈ U := by
    rw [mul_smul, hx']
    exact hx'₁
  have hfix : (g₀⁻¹ * g') • z₀ = z₀ :=
    hdisj (g₀⁻¹ * g') ⟨(g₀⁻¹ * g') • sF (πF x'), ⟨sF (πF x'), hx'₂, rfl⟩, hmem⟩
  have hmul : g₀⁻¹ * g' = 1 :=
    (isCancelSMul_iff_eq_one_of_smul_eq.1 inferInstance) (g₀⁻¹ * g') z₀ hfix
  exact (inv_mul_eq_one.1 hmul).symm

/-- Given a continuous section `s : M / G → M` of `orbitProj G` for a properly discontinuous action
of a discrete group `G` on a locally compact Hausdorff space `M`, the free locus
`TauCeti.freeLocus G M` is `G`-equivariantly homeomorphic to
`G × ((TauCeti.freeLocus G M) / G)` via `(g, y) ↦ g • s_F y`. -/
def freeLocus_homeomorph_of_section [T2Space M] [LocallyCompactSpace M]
    [ContinuousConstSMul G M] [ProperlyDiscontinuousSMul G M]
    (s : MulAction.orbitRel.Quotient G M → M) (hs_cont : Continuous s)
    (hs_sec : ∀ y : MulAction.orbitRel.Quotient G M, orbitProj G (s y) = y) :
    G × MulAction.orbitRel.Quotient G (TauCeti.freeLocus G M) ≃ₜ TauCeti.freeLocus G M where
  toFun p := p.1 • restrictSectionToFreeLocus s hs_sec p.2
  invFun x :=
    (sectionDeckElement (restrictSectionToFreeLocus s hs_sec)
        (quotientMk_restrictSectionToFreeLocus s hs_sec) x,
      Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M)) x)
  left_inv := fun ⟨g, y⟩ ↦ by
    let sF := restrictSectionToFreeLocus s hs_sec
    let hsF := quotientMk_restrictSectionToFreeLocus s hs_sec
    have hπ : Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M)) (g • sF y) = y := by
      have hrel : MulAction.orbitRel G (TauCeti.freeLocus G M) (g • sF y) (sF y) := ⟨g, rfl⟩
      exact (Quotient.sound hrel).trans (hsF y)
    have hdeck : sectionDeckElement sF hsF (g • sF y) = g := by
      have hspec := sectionDeckElement_spec sF hsF (g • sF y)
      rw [hπ] at hspec
      have hfix : (g⁻¹ * sectionDeckElement sF hsF (g • sF y)) • sF y = sF y := by
        rw [mul_smul, hspec, inv_smul_smul]
      exact (inv_mul_eq_one.1
        ((isCancelSMul_iff_eq_one_of_smul_eq.1 inferInstance) _ (sF y) hfix)).symm
    exact Prod.ext hdeck hπ
  right_inv x :=
    sectionDeckElement_spec (restrictSectionToFreeLocus s hs_sec)
      (quotientMk_restrictSectionToFreeLocus s hs_sec) x
  continuous_toFun :=
    continuous_prod_of_discrete_left.2 fun g ↦
      (continuous_const_smul g).comp (continuous_restrictSectionToFreeLocus hs_cont hs_sec)
  continuous_invFun :=
    (continuous_sectionDeckElement (restrictSectionToFreeLocus s hs_sec)
      (continuous_restrictSectionToFreeLocus hs_cont hs_sec)
      (quotientMk_restrictSectionToFreeLocus s hs_sec)).prodMk continuous_quotient_mk'

@[simp]
theorem freeLocus_homeomorph_of_section_apply [T2Space M] [LocallyCompactSpace M]
    [ContinuousConstSMul G M] [ProperlyDiscontinuousSMul G M]
    (s : MulAction.orbitRel.Quotient G M → M) (hs_cont : Continuous s)
    (hs_sec : ∀ y : MulAction.orbitRel.Quotient G M, orbitProj G (s y) = y)
    (g : G) (y : MulAction.orbitRel.Quotient G (TauCeti.freeLocus G M)) :
    freeLocus_homeomorph_of_section s hs_cont hs_sec (g, y) =
      g • restrictSectionToFreeLocus s hs_sec y := by
  rfl

/-- `G`-equivariance of `freeLocus_homeomorph_of_section`. -/
theorem freeLocus_homeomorph_of_section_smul [T2Space M] [LocallyCompactSpace M]
    [ContinuousConstSMul G M] [ProperlyDiscontinuousSMul G M]
    (s : MulAction.orbitRel.Quotient G M → M) (hs_cont : Continuous s)
    (hs_sec : ∀ y : MulAction.orbitRel.Quotient G M, orbitProj G (s y) = y)
    (g h : G) (y : MulAction.orbitRel.Quotient G (TauCeti.freeLocus G M)) :
    freeLocus_homeomorph_of_section s hs_cont hs_sec (g * h, y) =
      g • freeLocus_homeomorph_of_section s hs_cont hs_sec (h, y) := by
  simp [mul_smul]

end TopologicalFreeLocusBundle

section FreeLocusOpenAndDense

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {G : Type*} [TopologicalSpace G] [DiscreteTopology G] [Group G] [MulAction G M]

omit [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma properSMul_of_properlyDiscontinuous
    [ProperlyDiscontinuousSMul G M] (hact : IsIsometricRiemannianAction I G M) :
    ProperSMul G M := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : ContinuousConstSMul G M := hact.continuousConstSMul
  exact (properlyDiscontinuousSMul_iff_properSMul (G := G) (X := M)).1 ‹_›

include I in
omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On a finite-dimensional Hausdorff manifold, the orbit projection on the free locus of a proper
discrete action is a quotient `G`-covering map. -/
theorem isQuotientCoveringMap_freeLocus [ProperSMul G M] :
    IsQuotientCoveringMap
      (Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M))) G := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : ProperlyDiscontinuousSMul G M := ProperSMul.properlyDiscontinuousSMul G M
  exact TauCeti.isQuotientCoveringMap_quotientMk_freeLocus G M

include I in
omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On a finite-dimensional Hausdorff manifold, the orbit projection on the free locus of a proper
discrete action is a covering map. -/
theorem isCoveringMap_freeLocus [ProperSMul G M] :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel G (TauCeti.freeLocus G M))) :=
  (isQuotientCoveringMap_freeLocus (I := I)).isCoveringMap

/-- **Openness and density of the free locus.** For a proper faithful action of a discrete group `G`
by smooth Riemannian isometries on a preconnected boundaryless Riemannian manifold `(M, I)`, the
free locus `TauCeti.freeLocus G M` is open and dense in `M`. -/
theorem isOpen_freeLocus_and_dense [PreconnectedSpace M] [ProperSMul G M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) :
    IsOpen (TauCeti.freeLocus G M : Set M) ∧ Dense (TauCeti.freeLocus G M : Set M) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : ProperlyDiscontinuousSMul G M := ProperSMul.properlyDiscontinuousSMul G M
  refine ⟨TauCeti.isOpen_freeLocus G M, dense_iff_inter_open.2 fun V hV_open hV_ne ↦ ?_⟩
  classical
  obtain ⟨x₀, hx₀V⟩ := hV_ne
  obtain ⟨r₀, _, _, hU₀_open, hx₀U₀, hU₀_sub, _, _, _, _⟩ :=
    Riemannian.exists_normalBall_slice hact.exists_riemannianIsometry x₀ (hV_open.mem_nhds hx₀V)
  let U₀ : Set M := TauCeti.Manifold.riemannianExp I M x₀ '' Metric.ball 0 r₀
  let k : M → ℕ := fun x ↦ (MulAction.stabilizer G x : Set G).ncard
  have hex : ∃ n : ℕ, ∃ x ∈ U₀, k x = n := ⟨k x₀, x₀, hx₀U₀, rfl⟩
  obtain ⟨x₁, hx₁U₀, hk₁⟩ := Nat.find_spec hex
  have hmin : ∀ y ∈ U₀, k x₁ ≤ k y := fun y hy ↦ hk₁ ▸ Nat.find_min' hex ⟨y, hy, rfl⟩
  obtain ⟨r₁, hr₁, hnorm₁, _, _, hU₁_sub, _, _, hU₁_stab_le, _⟩ :=
    Riemannian.exists_normalBall_slice hact.exists_riemannianIsometry x₁ (hU₀_open.mem_nhds hx₁U₀)
  let U₁ : Set M := TauCeti.Manifold.riemannianExp I M x₁ '' Metric.ball 0 r₁
  have hstab_eq : ∀ y ∈ U₁, MulAction.stabilizer G y = MulAction.stabilizer G x₁ := by
    intro y hy
    have hfin₁ : (MulAction.stabilizer G x₁ : Set G).Finite :=
      ProperlyDiscontinuousSMul.finite_stabilizer x₁
    exact SetLike.ext'
      (Set.eq_of_subset_of_ncard_le (hU₁_stab_le y hy) (hmin y (hU₁_sub hy)) hfin₁)
  refine ⟨x₁, hU₀_sub hx₁U₀, (TauCeti.mem_freeLocus G M).2 ?_⟩
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have hS_iso : ∀ h ∈ ({g} : Set G),
      ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = h • y :=
    fun h _ ↦ hact.exists_riemannianIsometry h
  have hx₁_fix : x₁ ∈ ⋂ h ∈ ({g} : Set G), MulAction.fixedBy M h := by
    simpa using MulAction.mem_fixedBy.2 (MulAction.mem_stabilizer_iff.1 hg)
  have hball_sub : Metric.ball (0 : TangentSpace I x₁) r₁ ⊆
      (Riemannian.fixedTangentSubspace I ({g} : Set G) x₁ : Set (TangentSpace I x₁)) := by
    intro v hv
    have hg_exp : g ∈ MulAction.stabilizer G (TauCeti.Manifold.riemannianExp I M x₁ v) := by
      rwa [hstab_eq _ ⟨v, hv, rfl⟩]
    have hexp_fix : TauCeti.Manifold.riemannianExp I M x₁ v ∈
        ⋂ h ∈ ({g} : Set G), MulAction.fixedBy M h := by
      simpa using MulAction.mem_fixedBy.2 (MulAction.mem_stabilizer_iff.1 hg_exp)
    exact (Riemannian.riemannianExp_inter_fixedBy hS_iso hx₁_fix hnorm₁ hv).1 hexp_fix
  have hV_top : Riemannian.fixedTangentSubspace I ({g} : Set G) x₁ = ⊤ := by
    refine eq_top_iff.2 fun v _ ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv
    · exact Submodule.zero_mem _
    · let t : ℝ := r₁ / (2 * ‖v‖)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have ht_ne : t ≠ 0 := div_ne_zero hr₁.ne' (mul_ne_zero two_ne_zero hv_pos.ne')
      have htv_ball : t • v ∈ Metric.ball (0 : TangentSpace I x₁) r₁ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr₁ (mul_pos zero_lt_two hv_pos))]
        calc r₁ / (2 * ‖v‖) * ‖v‖ = r₁ / 2 := by field_simp [hv_pos.ne']
          _ < r₁ := half_lt_self hr₁
      simpa [ht_ne] using
        (Riemannian.fixedTangentSubspace I ({g} : Set G) x₁).smul_mem t⁻¹ (hball_sub htv_ball)
  have hrep_one :
      Riemannian.isotropyRep I M hact.exists_riemannianIsometry x₁ ⟨g, hg⟩ = 1 := by
    ext v
    have hv_mem : v ∈ Riemannian.fixedTangentSubspace I ({g} : Set G) x₁ := hV_top ▸ trivial
    rw [Riemannian.isotropyRep_apply,
      Riemannian.mem_fixedTangentSubspace_singleton_iff.1 hv_mem]
    rfl
  have hinj := Riemannian.injective_isotropyRep I M hact.exists_riemannianIsometry x₁
  exact congrArg Subtype.val (hinj (hrep_one.trans (map_one _).symm))

/-- Variant of `isOpen_freeLocus_and_dense` assuming `[ProperlyDiscontinuousSMul G M]`. -/
theorem isOpen_freeLocus_and_dense_of_properlyDiscontinuousSMul
    [PreconnectedSpace M] [ProperlyDiscontinuousSMul G M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) :
    IsOpen (TauCeti.freeLocus G M : Set M) ∧ Dense (TauCeti.freeLocus G M : Set M) := by
  have : ProperSMul G M := properSMul_of_properlyDiscontinuous hact
  exact isOpen_freeLocus_and_dense hact

/-- On a connected Riemannian manifold, the free locus of a proper faithful discrete Riemannian
isometry action is nonempty. -/
theorem freeLocus_nonempty [ConnectedSpace M] [ProperSMul G M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) :
    (TauCeti.freeLocus G M : Set M).Nonempty :=
  (isOpen_freeLocus_and_dense hact).2.nonempty

/-- Type-level nonemptiness of `TauCeti.freeLocus G M` on a connected Riemannian manifold. -/
theorem nonempty_freeLocus [ConnectedSpace M] [ProperSMul G M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) :
    Nonempty (TauCeti.freeLocus G M) :=
  (freeLocus_nonempty hact).to_subtype

end FreeLocusOpenAndDense

/-! ### 3. Freeness of the Induced `G`-Action on `π₀(F)` under a Continuous Section -/

section SectionFreeOnComponents

section TopologicalSectionFreeness

variable {G M : Type*} [TopologicalSpace G] [DiscreteTopology G] [Group G] [MulAction G M]
  [TopologicalSpace M]

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- Each group element `g : G` permutes the connected components of `TauCeti.freeLocus G M` in `M`
via `(g • ·) '' connectedComponentIn F x = connectedComponentIn F (g • x)`. -/
theorem image_smul_connectedComponentIn_freeLocus [ContinuousConstSMul G M]
    {x : M} (hx : x ∈ TauCeti.freeLocus G M) (g : G) :
    (fun y : M ↦ g • y) '' connectedComponentIn (TauCeti.freeLocus G M : Set M) x =
      connectedComponentIn (TauCeti.freeLocus G M : Set M) (g • x) := by
  let e : M ≃ₜ M := Homeomorph.smul g
  have heF : e '' (TauCeti.freeLocus G M : Set M) = (TauCeti.freeLocus G M : Set M) := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨g⁻¹ • y, (TauCeti.freeLocus G M).smul_mem g⁻¹ hy, smul_inv_smul g y⟩⟩
    rintro ⟨z, hz, rfl⟩
    exact (TauCeti.freeLocus G M).smul_mem g hz
  have himg := e.image_connectedComponentIn (s := (TauCeti.freeLocus G M : Set M)) hx
  rwa [heF] at himg

/-- **Freeness on `π₀(F)` from a continuous section.** If `q : M → M / G` admits a continuous
section for a properly discontinuous action of a discrete group `G` on a locally compact Hausdorff
space `M`, then no non-identity element of `G` fixes a point of
`ConnectedComponents (TauCeti.freeLocus G M)`. -/
theorem eq_one_of_smul_connectedComponents_freeLocus_eq [T2Space M] [LocallyCompactSpace M]
    [ContinuousConstSMul G M] [ProperlyDiscontinuousSMul G M]
    (hsec : HasContinuousSection G M)
    {g : G} {c : ConnectedComponents (TauCeti.freeLocus G M)} (hgc : g • c = c) :
    g = 1 := by
  obtain ⟨s, hs_cont, hs_sec⟩ := hsec
  let Φ := freeLocus_homeomorph_of_section s hs_cont hs_sec
  let π₁ : TauCeti.freeLocus G M → G := fun z ↦ (Φ.symm z).1
  have hπ₁_cont : Continuous π₁ := continuous_fst.comp Φ.symm.continuous
  have hπ₁_smul : ∀ (a : G) (z : TauCeti.freeLocus G M), π₁ (a • z) = a * π₁ z := by
    intro a z
    obtain ⟨⟨b, y⟩, rfl⟩ := Φ.surjective z
    have hsmul : a • Φ (b, y) = Φ (a * b, y) :=
      (freeLocus_homeomorph_of_section_smul s hs_cont hs_sec a b y).symm
    simp [π₁, hsmul]
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have hL_eq : hπ₁_cont.connectedComponentsLift (g • (x : ConnectedComponents _)) =
      hπ₁_cont.connectedComponentsLift x :=
    congrArg hπ₁_cont.connectedComponentsLift hgc
  change hπ₁_cont.connectedComponentsLift (g • ConnectedComponents.mk x) =
    hπ₁_cont.connectedComponentsLift (ConnectedComponents.mk x) at hL_eq
  rw [ConnectedComponents.smul_mk] at hL_eq
  change hπ₁_cont.connectedComponentsLift ↑(g • x) =
    hπ₁_cont.connectedComponentsLift ↑x at hL_eq
  rw [hπ₁_cont.connectedComponentsLift_apply_coe, hπ₁_cont.connectedComponentsLift_apply_coe,
    hπ₁_smul] at hL_eq
  simpa using congrArg (· * (hπ₁_cont.connectedComponentsLift ↑x)⁻¹) hL_eq

/-- Under a continuous section of `M → M / G`, the induced `G`-action on
`ConnectedComponents (TauCeti.freeLocus G M)` is a free (`IsCancelSMul`) action. -/
theorem isCancelSMul_connectedComponents_freeLocus [T2Space M] [LocallyCompactSpace M]
    [ContinuousConstSMul G M] [ProperlyDiscontinuousSMul G M]
    (hsec : HasContinuousSection G M) :
    IsCancelSMul G (ConnectedComponents (TauCeti.freeLocus G M)) :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun _ _ ↦
    eq_one_of_smul_connectedComponents_freeLocus_eq hsec

/-- Set-level formulation of freeness on `π₀(F)`: if `q : M → M / G` admits a continuous section
and `x ∈ TauCeti.freeLocus G M`, any `g : G` mapping `connectedComponentIn F x` onto itself equals
`1`. -/
theorem eq_one_of_image_smul_connectedComponentIn_freeLocus_eq [T2Space M] [LocallyCompactSpace M]
    [ContinuousConstSMul G M] [ProperlyDiscontinuousSMul G M]
    (hsec : HasContinuousSection G M)
    {x : M} (hx : x ∈ TauCeti.freeLocus G M) {g : G}
    (hg : (fun y : M ↦ g • y) '' connectedComponentIn (TauCeti.freeLocus G M : Set M) x =
      connectedComponentIn (TauCeti.freeLocus G M : Set M) x) :
    g = 1 := by
  rw [image_smul_connectedComponentIn_freeLocus hx g] at hg
  have hgx : g • x ∈ TauCeti.freeLocus G M := (TauCeti.freeLocus G M).smul_mem g hx
  have hmk : ConnectedComponents.mk (g • (⟨x, hx⟩ : TauCeti.freeLocus G M)) =
      ConnectedComponents.mk (⟨x, hx⟩ : TauCeti.freeLocus G M) :=
    (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hgx hx).2 hg
  rw [← ConnectedComponents.smul_mk] at hmk
  exact eq_one_of_smul_connectedComponents_freeLocus_eq hsec hmk

end TopologicalSectionFreeness

section ManifoldSectionFreeness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {G : Type*} [TopologicalSpace G] [DiscreteTopology G] [Group G] [MulAction G M]
  [ProperSMul G M]

include I in
/-- Manifold specialization of `eq_one_of_smul_connectedComponents_freeLocus_eq` under
`[ProperSMul G M]`. -/
theorem eq_one_of_smul_connectedComponents_freeLocus_eq_of_properSMul
    (hsec : HasContinuousSection G M)
    {g : G} {c : ConnectedComponents (TauCeti.freeLocus G M)} (hgc : g • c = c) :
    g = 1 := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : ProperlyDiscontinuousSMul G M := ProperSMul.properlyDiscontinuousSMul G M
  exact eq_one_of_smul_connectedComponents_freeLocus_eq hsec hgc

include I in
/-- Manifold specialization of `eq_one_of_image_smul_connectedComponentIn_freeLocus_eq` under
`[ProperSMul G M]`. -/
theorem eq_one_of_image_smul_connectedComponentIn_freeLocus_eq_of_properSMul
    (hsec : HasContinuousSection G M)
    {x : M} (hx : x ∈ TauCeti.freeLocus G M) {g : G}
    (hg : (fun y : M ↦ g • y) '' connectedComponentIn (TauCeti.freeLocus G M : Set M) x =
      connectedComponentIn (TauCeti.freeLocus G M : Set M) x) :
    g = 1 := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : ProperlyDiscontinuousSMul G M := ProperSMul.properlyDiscontinuousSMul G M
  exact eq_one_of_image_smul_connectedComponentIn_freeLocus_eq hsec hx hg

end ManifoldSectionFreeness

end SectionFreeOnComponents

/-! ### 4. Transitivity of the Reflection Subgroup on `π₀(F)` -/

section ReflectionTransitivity

section OrbitRelation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] [ContinuousConstSMul G M]

private def SameWComponentOrbit (x y : TauCeti.freeLocus G M) : Prop :=
  ∃ w ∈ reflectionSubgroup I G M,
    w • ConnectedComponents.mk x = ConnectedComponents.mk y

private lemma sameWComponentOrbit_refl (x : TauCeti.freeLocus G M) :
    SameWComponentOrbit (I := I) x x :=
  ⟨1, Subgroup.one_mem _, one_smul G _⟩

private lemma sameWComponentOrbit_symm {x y : TauCeti.freeLocus G M}
    (h : SameWComponentOrbit (I := I) x y) :
    SameWComponentOrbit (I := I) y x := by
  obtain ⟨w, hw, hwy⟩ := h
  refine ⟨w⁻¹, Subgroup.inv_mem _ hw, ?_⟩
  rw [← hwy, inv_smul_smul]

private lemma sameWComponentOrbit_trans {x y z : TauCeti.freeLocus G M}
    (hxy : SameWComponentOrbit (I := I) x y) (hyz : SameWComponentOrbit (I := I) y z) :
    SameWComponentOrbit (I := I) x z := by
  obtain ⟨w₁, hw₁, heq₁⟩ := hxy
  obtain ⟨w₂, hw₂, heq₂⟩ := hyz
  refine ⟨w₂ * w₁, Subgroup.mul_mem _ hw₂ hw₁, ?_⟩
  rw [mul_smul, heq₁, heq₂]

private lemma sameWComponentOrbit_of_preconnected
    {S : Set M} (hS_pre : IsPreconnected S) (hS_sub : S ⊆ (TauCeti.freeLocus G M : Set M))
    {x y : TauCeti.freeLocus G M} (hxS : x.1 ∈ S) (hyS : y.1 ∈ S) :
    SameWComponentOrbit (I := I) x y := by
  refine ⟨1, Subgroup.one_mem _, ?_⟩
  rw [one_smul]
  have hy_cc : y.1 ∈ connectedComponentIn (TauCeti.freeLocus G M : Set M) x.1 :=
    hS_pre.subset_connectedComponentIn hxS hS_sub hyS
  exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq x.2 y.2).2
    (connectedComponentIn_eq hy_cc)

private lemma sameWComponentOrbit_Icc_sdiff_finite
    {T : Set ℝ} (hT_fin : T.Finite)
    (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 \ T) (h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 \ T)
    (yOf : (Icc (0 : ℝ) 1 \ T : Set ℝ) → TauCeti.freeLocus G M)
    (hlocal : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ s₁ s₂ : (Icc (0 : ℝ) 1 \ T : Set ℝ),
      s₁.1 ∈ Metric.ball t₀ ε → s₂.1 ∈ Metric.ball t₀ ε →
        SameWComponentOrbit (I := I) (yOf s₁) (yOf s₂)) :
    SameWComponentOrbit (I := I) (yOf ⟨0, h0⟩) (yOf ⟨1, h1⟩) := by
  classical
  let P : Set ℝ := Icc (0 : ℝ) 1 \ T
  choose ε hε_pos hε_orb using hlocal
  obtain ⟨δ, hδ, hleb⟩ := TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds isCompact_Icc
    (c := fun t : Icc (0 : ℝ) 1 ↦ Metric.ball t.1 (ε t.1 t.2))
    fun t ht ↦ ⟨⟨t, ht⟩, Metric.ball_mem_nhds t (hε_pos t ht)⟩
  have hclose : ∀ s₁ s₂ : P, |s₁.1 - s₂.1| < δ →
      SameWComponentOrbit (I := I) (yOf s₁) (yOf s₂) := by
    intro s₁ s₂ hdist
    obtain ⟨⟨t₀, ht₀⟩, hsub⟩ := hleb s₂.1 s₂.2.1
    exact hε_orb t₀ ht₀ s₁ s₂ (hsub (by simpa [Real.dist_eq] using hdist))
      (hsub (Metric.mem_ball_self hδ))
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (half_pos hδ)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_lt : 2 / (N : ℝ) < δ := by
    have h1 : 1 / (N : ℝ) < δ / 2 := by simpa [N] using hN₀
    have h2 : (2 : ℝ) / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
    linarith
  have hex_mid : ∀ (j : ℕ), 0 < j → j < N →
      ∃ s : P, ((j : ℝ) - 1 / 4) / (N : ℝ) < s.1 ∧ s.1 < ((j : ℝ) + 1 / 4) / (N : ℝ) := by
    intro j hj_pos hj_lt
    let α : ℝ := ((j : ℝ) - 1 / 4) / (N : ℝ)
    let β : ℝ := ((j : ℝ) + 1 / 4) / (N : ℝ)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.2 hj_pos
    have hjN : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj_lt
    have hαβ : α < β := div_lt_div_of_pos_right (by linarith) hN_pos
    have hIoo_sub : Ioo α β ⊆ Icc (0 : ℝ) 1 := fun t ⟨htα, htβ⟩ ↦
      ⟨(div_nonneg (by linarith) hN_pos.le).trans htα.le,
        htβ.le.trans ((div_le_one hN_pos).2 (by linarith))⟩
    obtain ⟨t, htIoo, htT⟩ := ((Set.Ioo_infinite hαβ).sdiff hT_fin).nonempty
    exact ⟨⟨t, hIoo_sub htIoo, htT⟩, htIoo.1, htIoo.2⟩
  let pPt : ℕ → P := fun j ↦
    if hj0 : j = 0 then ⟨0, h0⟩
    else if hjN : j < N then (hex_mid j (Nat.pos_of_ne_zero hj0) hjN).choose
    else ⟨1, h1⟩
  have hp0 : pPt 0 = ⟨0, h0⟩ := by simp [pPt]
  have hpN : pPt N = ⟨1, h1⟩ := by simp [pPt]
  have hp_bounds : ∀ j ≤ N,
      ((j : ℝ) - 1 / 4) / (N : ℝ) ≤ (pPt j).1 ∧ (pPt j).1 ≤ ((j : ℝ) + 1 / 4) / (N : ℝ) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      rw [hp0]
      exact ⟨div_nonpos_of_nonpos_of_nonneg (by norm_num) hN_pos.le,
        div_nonneg (by norm_num) hN_pos.le⟩
    · by_cases hj_lt : j < N
      · have hspec := (hex_mid j (Nat.pos_of_ne_zero hj0) hj_lt).choose_spec
        have hp_eq : pPt j = (hex_mid j (Nat.pos_of_ne_zero hj0) hj_lt).choose := by
          simp [pPt, hj0, hj_lt]
        rw [hp_eq]
        exact ⟨hspec.1.le, hspec.2.le⟩
      · have hj_eq : j = N := le_antisymm hj (not_lt.1 hj_lt)
        subst hj_eq
        rw [hpN]
        change ((N : ℝ) - 1 / 4) / (N : ℝ) ≤ 1 ∧ 1 ≤ ((N : ℝ) + 1 / 4) / (N : ℝ)
        exact ⟨(div_le_one hN_pos).2 (by linarith), (one_le_div hN_pos).2 (by linarith)⟩
  have hchain : ∀ k ≤ N, SameWComponentOrbit (I := I) (yOf (pPt 0)) (yOf (pPt k)) := by
    intro k hk
    induction k with
    | zero => exact sameWComponentOrbit_refl _
    | succ k ih =>
      refine sameWComponentOrbit_trans (ih (Nat.le_of_succ_le hk))
        (hclose (pPt k) (pPt (k + 1)) ?_)
      have hb_k := hp_bounds k (Nat.le_of_succ_le hk)
      have hb_s := hp_bounds (k + 1) hk
      have h32_lt : (3 / 2 : ℝ) / (N : ℝ) < 2 / (N : ℝ) :=
        div_lt_div_of_pos_right (by norm_num) hN_pos
      rw [abs_lt]
      constructor
      · have hdiff : (((k : ℝ) - 1 / 4) / (N : ℝ)) - (((k + 1 : ℕ) : ℝ) + 1 / 4) / (N : ℝ) =
            -((3 / 2 : ℝ) / (N : ℝ)) := by
          push_cast
          ring
        linarith [hb_k.1, hb_s.2, hdiff, h32_lt, hstep_lt]
      · have hdiff : (((k : ℝ) + 1 / 4) / (N : ℝ)) - ((((k + 1 : ℕ) : ℝ) - 1 / 4) / (N : ℝ)) =
            -(1 / 2) / (N : ℝ) := by
          push_cast
          ring
        have hneg : -(1 / 2) / (N : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by norm_num) hN_pos.le
        have hpos32 : 0 < (3 / 2 : ℝ) / (N : ℝ) := div_pos (by norm_num) hN_pos
        linarith [hb_k.2, hb_s.1, hdiff, hneg, hpos32, h32_lt, hstep_lt]
  have hend := hchain N le_rfl
  rwa [hp0, hpN] at hend

end OrbitRelation

section LinearHelpers

private lemma codim_one_mem_iff_inner_eq_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Submodule ℝ V} (hcodim : Module.finrank ℝ K + 1 = Module.finrank ℝ V) :
    ∃ u₀ : V, u₀ ≠ 0 ∧ u₀ ∈ Kᗮ ∧ ∀ q : V, q ∈ K ↔ inner ℝ u₀ q = 0 := by
  have horth : Module.finrank ℝ Kᗮ = 1 := Submodule.finrank_add_finrank_orthogonal' hcodim
  have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ Kᗮ)
  obtain ⟨u, hu⟩ := exists_ne (0 : Kᗮ)
  have hu0 : (u : V) ≠ 0 := Subtype.coe_ne_coe.mpr hu
  refine ⟨u.1, hu0, u.2, fun q ↦ ?_⟩
  constructor
  · intro hq
    rw [real_inner_comm]
    exact u.2 q hq
  · intro hinner
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one horth hu (Kᗮ.orthogonalProjectionOnto q)
    have ha' : Kᗮ.starProjection q = a • (u : V) := (congrArg Subtype.val ha).symm
    have hdecomp := (Submodule.starProjection_add_starProjection_orthogonal (K := K) q).symm
    have hkw : inner ℝ (u : V) (K.starProjection q) = 0 := by
      rw [real_inner_comm]
      exact u.2 _ (Submodule.starProjection_apply_mem K q)
    have hcalc : inner ℝ (u : V) q = a * inner ℝ (u : V) (u : V) := by
      conv_lhs => rw [hdecomp, ha']
      rw [inner_add_right, inner_smul_right, hkw, zero_add]
    rw [hinner, real_inner_self_eq_norm_mul_norm] at hcalc
    have hnorm_ne : ‖(u : V)‖ * ‖(u : V)‖ ≠ 0 :=
      mul_ne_zero (norm_ne_zero_iff.2 hu0) (norm_ne_zero_iff.2 hu0)
    have ha0 : a = 0 := (mul_eq_zero.1 hcalc.symm).resolve_right hnorm_ne
    rw [hdecomp, ha', ha0, zero_smul, add_zero]
    exact Submodule.starProjection_apply_mem K q

private lemma finrank_inf_codim_ge_two_of_ne
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {K₁ K₂ : Submodule ℝ V} (h₁ : Module.finrank ℝ K₁ + 1 = Module.finrank ℝ V)
    (h₂ : Module.finrank ℝ K₂ + 1 = Module.finrank ℝ V) (hne : K₁ ≠ K₂) :
    Module.finrank ℝ (K₁ ⊓ K₂ : Submodule ℝ V) + 2 ≤ Module.finrank ℝ V := by
  by_contra hlt
  have hle₁ : Module.finrank ℝ (K₁ ⊓ K₂ : Submodule ℝ V) ≤ Module.finrank ℝ K₁ :=
    Submodule.finrank_mono inf_le_left
  have hinf_eq : K₁ ⊓ K₂ = K₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  have hK₁_le : K₁ ≤ K₂ := hinf_eq ▸ inf_le_right
  exact hne (Submodule.eq_of_le_of_finrank_eq hK₁_le (by omega))

end LinearHelpers

section RiemannianSliceTransitivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {G : Type*} [TopologicalSpace G] [DiscreteTopology G] [Group G] [MulAction G M]

omit [I.Boundaryless] [T2Space M] [TopologicalSpace G] [DiscreteTopology G] in
private lemma riemannianExp_tangentSpaceCast_eq {x y : M} (h : x = y) (v : TangentSpace I x) :
    TauCeti.Manifold.riemannianExp I M y (tangentSpaceCast I x y v) =
      TauCeti.Manifold.riemannianExp I M x v := by
  subst h
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [TopologicalSpace G] [DiscreteTopology G] in
private lemma tangentSpaceCast_coe_model {x y : M} (h : x = y) (v : TangentSpace I x) :
    (tangentSpaceCast I x y v : E) = (v : E) := by
  subst h
  rfl

omit [TopologicalSpace G] [DiscreteTopology G] in
private lemma riemannianExp_reflection_eq_smul [PreconnectedSpace M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) {p : M} {r₀ : G}
    (hr₀_fix : p ∈ MulAction.fixedBy M r₀)
    (hcodim : Module.finrank ℝ (Riemannian.fixedTangentSubspace I ({r₀} : Set G) p) + 1 =
      Module.finrank ℝ E)
    (q : TangentSpace I p) :
    TauCeti.Manifold.riemannianExp I M p
        ((Riemannian.fixedTangentSubspace I ({r₀} : Set G) p).reflection q) =
      r₀ • TauCeti.Manifold.riemannianExp I M p q := by
  obtain ⟨_, _, _, hmf⟩ :=
    Riemannian.codim_one_fixedBy_singleton_zmod2 I M hact.exists_riemannianIsometry hr₀_fix hcodim
  let Φ := hact.toRiemannianIsometry r₀
  have hΦ_eq : (Φ : M → M) = fun y ↦ r₀ • y := funext (hact.toRiemannianIsometry_apply r₀)
  have hΦp : Φ p = p := (hact.toRiemannianIsometry_apply r₀ p).trans hr₀_fix
  let w : TangentSpace I p := tangentSpaceCast I (Φ p) p (mfderiv I I Φ p q)
  have hw_eq : w = (Riemannian.fixedTangentSubspace I ({r₀} : Set G) p).reflection q := by
    change ((tangentSpaceCast I (Φ p) p (mfderiv I I Φ p q) : TangentSpace I p) : E) = _
    rw [tangentSpaceCast_coe_model hΦp, hΦ_eq, hmf q]
  calc TauCeti.Manifold.riemannianExp I M p
        ((Riemannian.fixedTangentSubspace I ({r₀} : Set G) p).reflection q)
      = TauCeti.Manifold.riemannianExp I M p w := by rw [hw_eq]
    _ = Φ (TauCeti.Manifold.riemannianExp I M p q) := by
        dsimp only [w]
        rw [riemannianExp_tangentSpaceCast_eq hΦp, Φ.riemannianExp_mfderiv p q]
    _ = r₀ • TauCeti.Manifold.riemannianExp I M p q :=
        hact.toRiemannianIsometry_apply r₀ _

omit [TopologicalSpace G] [DiscreteTopology G] in
private lemma mem_freeLocus_riemannianExp_iff
    (hact : IsIsometricRiemannianAction I G M) {p : M} {r : ℝ}
    (hnorm : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 r))
    (hstab_le : ∀ y ∈ TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r,
      MulAction.stabilizer G y ≤ MulAction.stabilizer G p)
    {q : TangentSpace I p} (hq : q ∈ Metric.ball 0 r) :
    TauCeti.Manifold.riemannianExp I M p q ∈ TauCeti.freeLocus G M ↔
      ∀ g ∈ MulAction.stabilizer G p, g ≠ 1 →
        q ∉ Riemannian.fixedTangentSubspace I ({g} : Set G) p := by
  rw [TauCeti.mem_freeLocus, Subgroup.eq_bot_iff_forall]
  have hexp_mem : TauCeti.Manifold.riemannianExp I M p q ∈
      TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r := ⟨q, hq, rfl⟩
  constructor
  · intro hfree g hg_stab hg_ne hqV
    have hS : ∀ h ∈ ({g} : Set G),
        ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = h • y :=
      fun h _ ↦ hact.exists_riemannianIsometry h
    have hp_fix : p ∈ ⋂ h ∈ ({g} : Set G), MulAction.fixedBy M h := by
      simpa using MulAction.mem_fixedBy.2 (MulAction.mem_stabilizer_iff.1 hg_stab)
    have hexp_fix := (Riemannian.riemannianExp_inter_fixedBy hS hp_fix hnorm hq).2 hqV
    rw [Set.biInter_singleton] at hexp_fix
    exact hg_ne (hfree g (MulAction.mem_stabilizer_iff.2 (MulAction.mem_fixedBy.1 hexp_fix)))
  · intro hnot g hg_exp
    by_contra hg_ne
    have hg_stab : g ∈ MulAction.stabilizer G p := hstab_le _ hexp_mem hg_exp
    have hS : ∀ h ∈ ({g} : Set G),
        ∃ Φ : TauCeti.RiemannianIsometry I I M M, ∀ y : M, Φ y = h • y :=
      fun h _ ↦ hact.exists_riemannianIsometry h
    have hp_fix : p ∈ ⋂ h ∈ ({g} : Set G), MulAction.fixedBy M h := by
      simpa using MulAction.mem_fixedBy.2 (MulAction.mem_stabilizer_iff.1 hg_stab)
    have hexp_fix : TauCeti.Manifold.riemannianExp I M p q ∈
        ⋂ h ∈ ({g} : Set G), MulAction.fixedBy M h := by
      simpa using MulAction.mem_fixedBy.2 (MulAction.mem_stabilizer_iff.1 hg_exp)
    exact hnot g hg_stab hg_ne
      ((Riemannian.riemannianExp_inter_fixedBy hS hp_fix hnorm hq).1 hexp_fix)

omit [TopologicalSpace G] [DiscreteTopology G] in
private lemma sameWComponentOrbit_punctured_hyperplane_ball
    [PreconnectedSpace M] [FaithfulSMul G M] [ContinuousConstSMul G M]
    (hact : IsIsometricRiemannianAction I G M) {p : M} {r : ℝ}
    (hnorm : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 r))
    {r₀ : G} (hr₀_fix : p ∈ MulAction.fixedBy M r₀)
    (hcodim : Module.finrank ℝ (Riemannian.fixedTangentSubspace I ({r₀} : Set G) p) + 1 =
      Module.finrank ℝ E)
    {z : TangentSpace I p}
    (hzK : z ∈ Riemannian.fixedTangentSubspace I ({r₀} : Set G) p)
    {δ : ℝ} (hδ : 0 < δ) (hball_sub : Metric.ball z δ ⊆ Metric.ball 0 r)
    (hfree_off : ∀ q ∈ Metric.ball z δ,
      q ∉ Riemannian.fixedTangentSubspace I ({r₀} : Set G) p →
        TauCeti.Manifold.riemannianExp I M p q ∈ TauCeti.freeLocus G M)
    {q₁ q₂ : TangentSpace I p}
    (hq₁B : q₁ ∈ Metric.ball z δ)
    (hq₁K : q₁ ∉ Riemannian.fixedTangentSubspace I ({r₀} : Set G) p)
    (hq₂B : q₂ ∈ Metric.ball z δ)
    (hq₂K : q₂ ∉ Riemannian.fixedTangentSubspace I ({r₀} : Set G) p) :
    SameWComponentOrbit (I := I)
      ⟨TauCeti.Manifold.riemannianExp I M p q₁, hfree_off q₁ hq₁B hq₁K⟩
      ⟨TauCeti.Manifold.riemannianExp I M p q₂, hfree_off q₂ hq₂B hq₂K⟩ := by
  let K : Submodule ℝ (TangentSpace I p) := Riemannian.fixedTangentSubspace I ({r₀} : Set G) p
  have : FiniteDimensional ℝ (TangentSpace I p) := VectorBundle.finiteDimensional ℝ E _ p
  have hcodim_ts : Module.finrank ℝ K + 1 = Module.finrank ℝ (TangentSpace I p) := by
    rwa [VectorBundle.finrank_eq ℝ E _ p]
  obtain ⟨u₀, hu₀_ne, hu₀_orth, hK_iff⟩ := codim_one_mem_iff_inner_eq_zero hcodim_ts
  let Bpos : Set (TangentSpace I p) := Metric.ball z δ ∩ {q | 0 < inner ℝ u₀ q}
  have hBpos_conv : Convex ℝ Bpos := by
    refine (convex_ball z δ).inter fun x hx y hy a b ha hb hab ↦ ?_
    change 0 < inner ℝ u₀ (a • x + b • y)
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb (le_of_lt hy))
  have hBpos_free : TauCeti.Manifold.riemannianExp I M p '' Bpos ⊆
      (TauCeti.freeLocus G M : Set M) := by
    rintro _ ⟨q, ⟨hqB, hq_pos⟩, rfl⟩
    exact hfree_off q hqB fun hqK ↦ hq_pos.ne' ((hK_iff q).1 hqK)
  have hBpos_pre : IsPreconnected (TauCeti.Manifold.riemannianExp I M p '' Bpos) := by
    have hsub : Bpos ⊆ TauCeti.Manifold.expDomain I M p :=
      fun q hq ↦ hnorm.subset_expDomain (hball_sub hq.1)
    exact hBpos_conv.isPreconnected.image _
      ((TauCeti.Manifold.continuousOn_riemannianExp p).mono hsub)
  have hz_inner : inner ℝ u₀ z = 0 := (hK_iff z).1 hzK
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀_ne
  let q₀ : TangentSpace I p := z + (δ / (2 * ‖u₀‖)) • u₀
  have hq₀B : q₀ ∈ Metric.ball z δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hδ (mul_pos zero_lt_two hu₀_pos))]
    calc δ / (2 * ‖u₀‖) * ‖u₀‖ = δ / 2 := by field_simp [hu₀_pos.ne']
      _ < δ := half_lt_self hδ
  have hq₀_pos : 0 < inner ℝ u₀ q₀ := by
    simp only [q₀, inner_add_right, inner_smul_right, hz_inner, zero_add,
      real_inner_self_eq_norm_mul_norm]
    exact mul_pos (div_pos hδ (mul_pos zero_lt_two hu₀_pos)) (mul_pos hu₀_pos hu₀_pos)
  have hq₀_mem : q₀ ∈ Bpos := ⟨hq₀B, hq₀_pos⟩
  let y₀ : TauCeti.freeLocus G M :=
    ⟨TauCeti.Manifold.riemannianExp I M p q₀, hBpos_free ⟨q₀, hq₀_mem, rfl⟩⟩
  have hr₀_W : r₀ ∈ reflectionSubgroup I G M :=
    mem_reflectionSubgroup_of_isReflectionOver I G M
      ((isReflectionOver_iff_exists_codim_one_fixedTangentSubspace hact r₀).2 ⟨p, hr₀_fix, hcodim⟩)
  have hto_y₀ : ∀ (q : TangentSpace I p) (hqB : q ∈ Metric.ball z δ) (hqK : q ∉ K),
      SameWComponentOrbit (I := I)
        ⟨TauCeti.Manifold.riemannianExp I M p q, hfree_off q hqB hqK⟩ y₀ := by
    intro q hqB hqK
    have hne0 : inner ℝ u₀ q ≠ 0 := fun h0 ↦ hqK ((hK_iff q).2 h0)
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · let qr : TangentSpace I p := K.reflection q
      have hrz : K.reflection z = z := Submodule.reflection_mem_subspace_eq_self hzK
      have hqrB : qr ∈ Metric.ball z δ := by
        rw [Metric.mem_ball, dist_eq_norm, ← hrz, ← map_sub, LinearIsometryEquiv.norm_map]
        simpa only [Metric.mem_ball, dist_eq_norm] using hqB
      have hqr_pos : 0 < inner ℝ u₀ qr := by
        have h1 : inner ℝ u₀ (K.reflection q) = inner ℝ (K.reflection u₀) q := by
          conv_lhs => rw [← Submodule.reflection_reflection (K := K) u₀]
          exact LinearIsometryEquiv.inner_map_map K.reflection (K.reflection u₀) q
        rw [h1, Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hu₀_orth,
          inner_neg_left, Left.neg_pos_iff]
        exact hneg
      have hqr_mem : qr ∈ Bpos := ⟨hqrB, hqr_pos⟩
      have hexp_qr : TauCeti.Manifold.riemannianExp I M p qr =
          r₀ • TauCeti.Manifold.riemannianExp I M p q :=
        riemannianExp_reflection_eq_smul hact hr₀_fix hcodim q
      let yq : TauCeti.freeLocus G M :=
        ⟨TauCeti.Manifold.riemannianExp I M p q, hfree_off q hqB hqK⟩
      have hsame_r : SameWComponentOrbit (I := I) (r₀ • yq) y₀ :=
        sameWComponentOrbit_of_preconnected hBpos_pre hBpos_free
          (by
            change r₀ • TauCeti.Manifold.riemannianExp I M p q ∈ _
            rw [← hexp_qr]
            exact ⟨qr, hqr_mem, rfl⟩)
          ⟨q₀, hq₀_mem, rfl⟩
      exact sameWComponentOrbit_trans ⟨r₀, hr₀_W, rfl⟩ hsame_r
    · exact sameWComponentOrbit_of_preconnected hBpos_pre hBpos_free
        ⟨q, ⟨hqB, hpos⟩, rfl⟩ ⟨q₀, hq₀_mem, rfl⟩
  exact sameWComponentOrbit_trans (hto_y₀ q₁ hq₁B hq₁K)
    (sameWComponentOrbit_symm (hto_y₀ q₂ hq₂B hq₂K))

omit [DiscreteTopology G] in
private lemma sameWComponentOrbit_segment_avoiding_codim_two
    [PreconnectedSpace M] [ProperSMul G M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) {p : M} {r : ℝ}
    (hnorm : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 r))
    (hstab_le : ∀ y ∈ TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r,
      MulAction.stabilizer G y ≤ MulAction.stabilizer G p)
    (Hp : Finset G) (hHp : ∀ g, g ∈ Hp ↔ g ∈ MulAction.stabilizer G p ∧ g ≠ 1)
    (R1 R2 : Finset G)
    (hpart : ∀ g ∈ Hp, g ∈ R1 ∨ g ∈ R2)
    (hR1 : ∀ g ∈ R1, g ∈ Hp ∧
      Module.finrank ℝ (Riemannian.fixedTangentSubspace I ({g} : Set G) p) + 1 =
        Module.finrank ℝ E)
    (S : Finset (Submodule ℝ (TangentSpace I p)))
    (hR2_S : ∀ g ∈ R2, Riemannian.fixedTangentSubspace I ({g} : Set G) p ∈ S)
    (hinf_S : ∀ g₁ ∈ R1, ∀ g₂ ∈ R1,
      Riemannian.fixedTangentSubspace I ({g₁} : Set G) p ≠
        Riemannian.fixedTangentSubspace I ({g₂} : Set G) p →
      (Riemannian.fixedTangentSubspace I ({g₁} : Set G) p ⊓
        Riemannian.fixedTangentSubspace I ({g₂} : Set G) p) ∈ S)
    {a b : TangentSpace I p}
    (haB : a ∈ Metric.ball 0 r) (hbB : b ∈ Metric.ball 0 r)
    (ha_free : TauCeti.Manifold.riemannianExp I M p a ∈ TauCeti.freeLocus G M)
    (hb_free : TauCeti.Manifold.riemannianExp I M p b ∈ TauCeti.freeLocus G M)
    (hseg_S : ∀ L ∈ S, Disjoint (segment ℝ a b) (L : Set (TangentSpace I p))) :
    SameWComponentOrbit (I := I)
      ⟨TauCeti.Manifold.riemannianExp I M p a, ha_free⟩
      ⟨TauCeti.Manifold.riemannianExp I M p b, hb_free⟩ := by
  classical
  have : FiniteDimensional ℝ (TangentSpace I p) := VectorBundle.finiteDimensional ℝ E _ p
  let Vg : G → Submodule ℝ (TangentSpace I p) :=
    fun g ↦ Riemannian.fixedTangentSubspace I ({g} : Set G) p
  let γ : ℝ → TangentSpace I p := fun t ↦ (1 - t) • a + t • b
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_seg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ a b := fun t ht ↦
    ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball (0 : TangentSpace I p) r :=
    fun t ht ↦ (convex_ball (0 : TangentSpace I p) r).segment_subset haB hbB (hγ_seg t ht)
  have ha_avoid : ∀ g ∈ Hp, a ∉ Vg g := fun g hg ↦
    (mem_freeLocus_riemannianExp_iff hact hnorm hstab_le haB).1 ha_free g
      ((hHp g).1 hg).1 ((hHp g).1 hg).2
  have hb_avoid : ∀ g ∈ Hp, b ∉ Vg g := fun g hg ↦
    (mem_freeLocus_riemannianExp_iff hact hnorm hstab_le hbB).1 hb_free g
      ((hHp g).1 hg).1 ((hHp g).1 hg).2
  let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∃ g ∈ R1, γ t ∈ Vg g}
  have hT_fin : T.Finite := by
    have hsub : T ⊆ ⋃ g ∈ R1, {t ∈ Icc (0 : ℝ) 1 | γ t ∈ Vg g} := fun t ⟨ht, g, hg, hmem⟩ ↦
      mem_iUnion₂.2 ⟨g, hg, ht, hmem⟩
    refine (R1.finite_toSet.biUnion fun g hg ↦ Set.Subsingleton.finite ?_).subset hsub
    rintro t₁ ⟨_, ht₁⟩ t₂ ⟨_, ht₂⟩
    by_contra hne
    have hdiff_ne : t₂ - t₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hba : (t₂ - t₁) • (b - a) ∈ Vg g := by
      have hcalc : (t₂ - t₁) • (b - a) = γ t₂ - γ t₁ := by simp only [γ]; module
      exact hcalc ▸ (Vg g).sub_mem ht₂ ht₁
    have hba' : b - a ∈ Vg g := by simpa [hdiff_ne] using (Vg g).smul_mem (t₂ - t₁)⁻¹ hba
    have ha_in : a ∈ Vg g := by
      have hcalc : a = γ t₁ - t₁ • (b - a) := by simp only [γ]; module
      exact hcalc ▸ (Vg g).sub_mem ht₁ ((Vg g).smul_mem t₁ hba')
    exact ha_avoid g (hR1 g hg).1 ha_in
  let P : Set ℝ := Icc (0 : ℝ) 1 \ T
  have h0P : (0 : ℝ) ∈ P := ⟨⟨le_rfl, zero_le_one⟩, fun ⟨_, g, hg, h0⟩ ↦
    ha_avoid g (hR1 g hg).1 (by simpa [γ] using h0)⟩
  have h1P : (1 : ℝ) ∈ P := ⟨⟨zero_le_one, le_rfl⟩, fun ⟨_, g, hg, h1⟩ ↦
    hb_avoid g (hR1 g hg).1 (by simpa [γ] using h1)⟩
  have hP_free : ∀ s ∈ P, TauCeti.Manifold.riemannianExp I M p (γ s) ∈ TauCeti.freeLocus G M := by
    intro s ⟨hsIcc, hsT⟩
    refine (mem_freeLocus_riemannianExp_iff hact hnorm hstab_le (hγ_ball s hsIcc)).2
      fun g hg_stab hg_ne hmem ↦ ?_
    rcases hpart g ((hHp g).2 ⟨hg_stab, hg_ne⟩) with hgR1 | hgR2
    · exact hsT ⟨hsIcc, g, hgR1, hmem⟩
    · exact disjoint_left.1 (hseg_S (Vg g) (hR2_S g hgR2)) (hγ_seg s hsIcc) hmem
  let yOf : P → TauCeti.freeLocus G M :=
    fun s ↦ ⟨TauCeti.Manifold.riemannianExp I M p (γ s.1), hP_free s.1 s.2⟩
  have hend : SameWComponentOrbit (I := I) (yOf ⟨0, h0P⟩) (yOf ⟨1, h1P⟩) := by
    refine sameWComponentOrbit_Icc_sdiff_finite hT_fin h0P h1P yOf fun t₀ ht₀ ↦ ?_
    by_cases ht₀T : t₀ ∈ T
    · obtain ⟨_, r₀, hr₀R1, hzK⟩ := ht₀T
      let K := Vg r₀
      have hother : ∀ g ∈ Hp, Vg g ≠ K → γ t₀ ∉ Vg g := by
        intro g hg hne hmem
        rcases hpart g hg with hgR1 | hgR2
        · exact disjoint_left.1 (hseg_S _ (hinf_S g hgR1 r₀ hr₀R1 hne))
            (hγ_seg t₀ ht₀) ⟨hmem, hzK⟩
        · exact disjoint_left.1 (hseg_S _ (hR2_S g hgR2)) (hγ_seg t₀ ht₀) hmem
      let Z_other : Set (TangentSpace I p) :=
        ⋃ g ∈ Hp.filter (fun g ↦ Vg g ≠ K), (Vg g : Set (TangentSpace I p))
      have hZ_closed : IsClosed Z_other :=
        isClosed_biUnion_finset fun g _ ↦ (Vg g).isClosed_of_finiteDimensional
      have hz_open : Metric.ball (0 : TangentSpace I p) r \ Z_other ∈ 𝓝 (γ t₀) := by
        refine (Metric.isOpen_ball.sdiff hZ_closed).mem_nhds ⟨hγ_ball t₀ ht₀, fun hzZ ↦ ?_⟩
        obtain ⟨g, hgF, hmem⟩ := mem_iUnion₂.1 hzZ
        rw [Finset.mem_filter] at hgF
        exact hother g hgF.1 hgF.2 hmem
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 hz_open
      have hball_sub : Metric.ball (γ t₀) δ ⊆ Metric.ball 0 r := fun q hq ↦ (hδ_sub hq).1
      have hfree_off : ∀ q ∈ Metric.ball (γ t₀) δ, q ∉ K →
          TauCeti.Manifold.riemannianExp I M p q ∈ TauCeti.freeLocus G M := by
        intro q hqB hqK
        refine (mem_freeLocus_riemannianExp_iff hact hnorm hstab_le (hball_sub hqB)).2
          fun g hg_stab hg_ne hqVg ↦ ?_
        have hgHp : g ∈ Hp := (hHp g).2 ⟨hg_stab, hg_ne⟩
        by_cases hVK : Vg g = K
        · exact hqK (hVK ▸ hqVg)
        · exact (hδ_sub hqB).2 (mem_iUnion₂.2 ⟨g, Finset.mem_filter.2 ⟨hgHp, hVK⟩, hqVg⟩)
      obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.1
        (hγ_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (γ t₀) hδ))
      have hr₀_fix : p ∈ MulAction.fixedBy M r₀ :=
        MulAction.mem_fixedBy.2 (MulAction.mem_stabilizer_iff.1 ((hHp r₀).1 (hR1 r₀ hr₀R1).1).1)
      refine ⟨ε, hε, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
      exact sameWComponentOrbit_punctured_hyperplane_ball hact hnorm hr₀_fix (hR1 r₀ hr₀R1).2
        hzK hδ hball_sub hfree_off (hε_sub hs₁) (fun h ↦ s₁.2.2 ⟨s₁.2.1, r₀, hr₀R1, h⟩)
        (hε_sub hs₂) (fun h ↦ s₂.2.2 ⟨s₂.2.1, r₀, hr₀R1, h⟩)
    · obtain ⟨ε, hε, hε_sub⟩ :=
        Metric.mem_nhds_iff.1 (hT_fin.isClosed.isOpen_compl.mem_nhds ht₀T)
      let J : Set ℝ := Metric.ball t₀ ε ∩ Icc (0 : ℝ) 1
      have hJ_conv : Convex ℝ J := (convex_ball t₀ ε).inter (convex_Icc 0 1)
      have hJ_img_sub : (fun s ↦ TauCeti.Manifold.riemannianExp I M p (γ s)) '' J ⊆
          (TauCeti.freeLocus G M : Set M) := by
        rintro _ ⟨s, ⟨hsB, hsI⟩, rfl⟩
        exact hP_free s ⟨hsI, hε_sub hsB⟩
      have hJ_cont : ContinuousOn (fun s ↦ TauCeti.Manifold.riemannianExp I M p (γ s)) J :=
        (TauCeti.Manifold.continuousOn_riemannianExp p).comp hγ_cont.continuousOn
          fun s hsJ ↦ hnorm.subset_expDomain (hγ_ball s hsJ.2)
      refine ⟨ε, hε, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
      exact sameWComponentOrbit_of_preconnected (hJ_conv.isPreconnected.image _ hJ_cont) hJ_img_sub
        ⟨s₁.1, ⟨hs₁, s₁.2.1⟩, rfl⟩ ⟨s₂.1, ⟨hs₂, s₂.2.1⟩, rfl⟩
  have hy0 : yOf ⟨0, h0P⟩ = ⟨TauCeti.Manifold.riemannianExp I M p a, ha_free⟩ :=
    Subtype.ext (by simp [yOf, γ])
  have hy1 : yOf ⟨1, h1P⟩ = ⟨TauCeti.Manifold.riemannianExp I M p b, hb_free⟩ :=
    Subtype.ext (by simp [yOf, γ])
  rwa [hy0, hy1] at hend

private lemma sameWComponentOrbit_normalBall_slice
    [PreconnectedSpace M] [ProperSMul G M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) {p : M} {r : ℝ}
    (hnorm : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 r))
    (hstab_le : ∀ y ∈ TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r,
      MulAction.stabilizer G y ≤ MulAction.stabilizer G p)
    {y y' : TauCeti.freeLocus G M}
    (hy : y.1 ∈ TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r)
    (hy' : y'.1 ∈ TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r) :
    SameWComponentOrbit (I := I) y y' := by
  classical
  have : ProperlyDiscontinuousSMul G M := ProperSMul.properlyDiscontinuousSMul G M
  have : FiniteDimensional ℝ (TangentSpace I p) := VectorBundle.finiteDimensional ℝ E _ p
  have hfin_ts : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E :=
    VectorBundle.finrank_eq ℝ E _ p
  obtain ⟨u, huB, huy⟩ := hy
  obtain ⟨v, hvB, hvy'⟩ := hy'
  have hu_free : TauCeti.Manifold.riemannianExp I M p u ∈ TauCeti.freeLocus G M := huy ▸ y.2
  have hv_free : TauCeti.Manifold.riemannianExp I M p v ∈ TauCeti.freeLocus G M := hvy' ▸ y'.2
  have hfin_stab : (MulAction.stabilizer G p : Set G).Finite :=
    ProperlyDiscontinuousSMul.finite_stabilizer p
  let Hp : Finset G := hfin_stab.toFinset.erase 1
  have hHp : ∀ g, g ∈ Hp ↔ g ∈ MulAction.stabilizer G p ∧ g ≠ 1 := fun g ↦ by simp [Hp, and_comm]
  let Vg : G → Submodule ℝ (TangentSpace I p) :=
    fun g ↦ Riemannian.fixedTangentSubspace I ({g} : Set G) p
  have hVg_proper : ∀ g ∈ Hp, Module.finrank ℝ (Vg g) + 1 ≤ Module.finrank ℝ E := by
    intro g hg
    obtain ⟨hg_stab, hg_ne⟩ := (hHp g).1 hg
    have hle : Module.finrank ℝ (Vg g) ≤ Module.finrank ℝ E :=
      hfin_ts ▸ Submodule.finrank_le (Vg g)
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      have htop : Vg g = ⊤ := Submodule.eq_top_of_finrank_eq (heq.trans hfin_ts.symm)
      have hrep_one :
          Riemannian.isotropyRep I M hact.exists_riemannianIsometry p ⟨g, hg_stab⟩ = 1 := by
        ext w
        have hw : w ∈ Vg g := htop ▸ Submodule.mem_top
        rw [Riemannian.isotropyRep_apply,
          Riemannian.mem_fixedTangentSubspace_singleton_iff.1 hw]
        rfl
      have hinj := Riemannian.injective_isotropyRep I M hact.exists_riemannianIsometry p
      exact hg_ne (congrArg Subtype.val (hinj (hrep_one.trans (map_one _).symm)))
    · omega
  let R1 : Finset G := Hp.filter fun g ↦ Module.finrank ℝ (Vg g) + 1 = Module.finrank ℝ E
  let R2 : Finset G := Hp.filter fun g ↦ Module.finrank ℝ (Vg g) + 2 ≤ Module.finrank ℝ E
  have hpart : ∀ g ∈ Hp, g ∈ R1 ∨ g ∈ R2 := fun g hg ↦ by
    have hdim := hVg_proper g hg
    by_cases h1 : Module.finrank ℝ (Vg g) + 1 = Module.finrank ℝ E
    · exact Or.inl (Finset.mem_filter.2 ⟨hg, h1⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hg, by omega⟩)
  have hR1 : ∀ g ∈ R1, g ∈ Hp ∧ Module.finrank ℝ (Vg g) + 1 = Module.finrank ℝ E :=
    fun g hg ↦ Finset.mem_filter.1 hg
  let H_hyp : Finset (Submodule ℝ (TangentSpace I p)) := R1.image Vg
  let S_pair : Finset (Submodule ℝ (TangentSpace I p)) :=
    ((R1 ×ˢ R1).filter fun pq ↦ Vg pq.1 ≠ Vg pq.2).image fun pq ↦ Vg pq.1 ⊓ Vg pq.2
  let S : Finset (Submodule ℝ (TangentSpace I p)) := R2.image Vg ∪ S_pair
  have hS_codim : ∀ L ∈ S,
      Module.finrank ℝ L + 2 ≤ Module.finrank ℝ (TangentSpace I p) := by
    intro L hL
    rw [hfin_ts]
    simp only [S, S_pair, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hL
    rcases hL with ⟨g, hgR2, rfl⟩ | ⟨⟨g₁, g₂⟩, ⟨⟨hg₁, hg₂⟩, hne⟩, rfl⟩
    · exact (Finset.mem_filter.1 hgR2).2
    · exact finrank_inf_codim_ge_two_of_ne
        (hfin_ts.symm ▸ (hR1 g₁ hg₁).2) (hfin_ts.symm ▸ (hR1 g₂ hg₂).2) hne
  have hH_proper : ∀ K ∈ H_hyp, K ≠ ⊤ := by
    intro K hK htop
    obtain ⟨g, hgR1, rfl⟩ := Finset.mem_image.1 hK
    have hdim := (hR1 g hgR1).2
    rw [htop, finrank_top, hfin_ts] at hdim
    omega
  have hu_avoid : ∀ g ∈ Hp, u ∉ Vg g := fun g hg ↦
    (mem_freeLocus_riemannianExp_iff hact hnorm hstab_le huB).1 hu_free g
      ((hHp g).1 hg).1 ((hHp g).1 hg).2
  have hv_avoid : ∀ g ∈ Hp, v ∉ Vg g := fun g hg ↦
    (mem_freeLocus_riemannianExp_iff hact hnorm hstab_le hvB).1 hv_free g
      ((hHp g).1 hg).1 ((hHp g).1 hg).2
  have huv_S : ∀ L ∈ S, u ∉ L ∧ v ∉ L := by
    intro L hL
    simp only [S, S_pair, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hL
    rcases hL with ⟨g, hgR2, rfl⟩ | ⟨⟨g₁, _⟩, ⟨⟨hg₁, _⟩, _⟩, rfl⟩
    · exact ⟨hu_avoid g (Finset.mem_filter.1 hgR2).1, hv_avoid g (Finset.mem_filter.1 hgR2).1⟩
    · exact ⟨fun huL ↦ hu_avoid g₁ (hR1 g₁ hg₁).1 huL.1,
        fun hvL ↦ hv_avoid g₁ (hR1 g₁ hg₁).1 hvL.1⟩
  obtain ⟨w₀, hw₀B, hw₀H, hw₀S, _, _⟩ :=
    Riemannian.exists_brokenLine_avoiding_subspaces Metric.isOpen_ball
      (convex_ball (0 : TangentSpace I p) r) S hS_codim H_hyp hH_proper huB hvB huv_S
  have hw₀_free : TauCeti.Manifold.riemannianExp I M p w₀ ∈ TauCeti.freeLocus G M := by
    refine (mem_freeLocus_riemannianExp_iff hact hnorm hstab_le hw₀B).2
      fun g hg_stab hg_ne hw₀V ↦ ?_
    rcases hpart g ((hHp g).2 ⟨hg_stab, hg_ne⟩) with hgR1 | hgR2
    · exact hw₀H (Vg g) (Finset.mem_image_of_mem Vg hgR1) hw₀V
    · exact (hw₀S (Vg g) (Finset.mem_union_left _ (Finset.mem_image_of_mem Vg hgR2))).1 hw₀V
  have hR2_S : ∀ g ∈ R2, Vg g ∈ S :=
    fun g hg ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem Vg hg)
  have hinf_S : ∀ g₁ ∈ R1, ∀ g₂ ∈ R1, Vg g₁ ≠ Vg g₂ → Vg g₁ ⊓ Vg g₂ ∈ S :=
    fun g₁ hg₁ g₂ hg₂ hne ↦ Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(g₁, g₂), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hg₁, hg₂⟩, hne⟩,
        rfl⟩)
  have hseg1 := sameWComponentOrbit_segment_avoiding_codim_two hact hnorm hstab_le Hp hHp
    R1 R2 hpart hR1 S hR2_S hinf_S huB hw₀B hu_free hw₀_free fun L hL ↦ (hw₀S L hL).2.1
  have hseg2 := sameWComponentOrbit_segment_avoiding_codim_two hact hnorm hstab_le Hp hHp
    R1 R2 hpart hR1 S hR2_S hinf_S hw₀B hvB hw₀_free hv_free fun L hL ↦ (hw₀S L hL).2.2
  have hy_eq : (⟨TauCeti.Manifold.riemannianExp I M p u, hu_free⟩ : TauCeti.freeLocus G M) = y :=
    Subtype.ext huy
  have hy'_eq :
      (⟨TauCeti.Manifold.riemannianExp I M p v, hv_free⟩ : TauCeti.freeLocus G M) = y' :=
    Subtype.ext hvy'
  rw [← hy_eq, ← hy'_eq]
  exact sameWComponentOrbit_trans hseg1 hseg2

/-- **Transitivity of the reflection subgroup on `π₀(F)`.** For a proper faithful action of a
discrete group `G` by smooth Riemannian isometries on a preconnected boundaryless Riemannian
manifold `(M, I)`, the reflection subgroup `reflectionSubgroup I G M` acts pretransitively on
`ConnectedComponents (TauCeti.freeLocus G M)`. -/
theorem isPretransitive_reflectionSubgroup_connectedComponents
    [PreconnectedSpace M] [ProperSMul G M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M) :
    MulAction.IsPretransitive (reflectionSubgroup I G M)
      (ConnectedComponents (TauCeti.freeLocus G M)) := by
  refine ⟨fun c c' ↦ ?_⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨x', rfl⟩ := ConnectedComponents.surjective_coe c'
  have : Nonempty M := ⟨x.1⟩
  have : PathConnectedSpace M := ModelWithCorners.pathConnectedSpace I M
  obtain ⟨γ⟩ := PathConnectedSpace.joined x.1 x'.1
  have hdense : Dense (TauCeti.freeLocus G M : Set M) := (isOpen_freeLocus_and_dense hact).2
  have hslice_all : ∀ p : M, ∃ r > 0,
      TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 r) ∧
      IsOpen (TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r) ∧
      p ∈ TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r ∧
      (∀ y ∈ TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 r,
        MulAction.stabilizer G y ≤ MulAction.stabilizer G p) := fun p ↦ by
    obtain ⟨r, hr, hnorm, hopen, hp, _, _, _, hstab, _⟩ :=
      Riemannian.exists_normalBall_slice hact.exists_riemannianIsometry p Filter.univ_mem
    exact ⟨r, hr, hnorm, hopen, hp, hstab⟩
  choose rad _ hnorm hU_open hpU hstab_le using hslice_all
  let U : M → Set M := fun p ↦ TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 (rad p)
  obtain ⟨δ, hδ, hleb⟩ := TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds isCompact_Icc
    (c := fun p : M ↦ γ.extend ⁻¹' U p) fun t _ ↦
      ⟨γ.extend t, γ.continuous_extend.continuousAt.preimage_mem_nhds
        ((hU_open (γ.extend t)).mem_nhds (hpU (γ.extend t)))⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
  let N : ℕ := N₀ + 1
  have hN_cast_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let τ : ℕ → ℝ := fun j ↦ (j : ℝ) / (N : ℝ)
  have hτ_mem : ∀ j ≤ N, τ j ∈ Icc (0 : ℝ) 1 := fun j hj ↦
    ⟨div_nonneg (Nat.cast_nonneg j) hN_cast_pos.le,
      (div_le_one hN_cast_pos).2 (by exact_mod_cast hj)⟩
  have hcover_step : ∀ j < N, ∃ p : M, γ.extend (τ j) ∈ U p ∧ γ.extend (τ (j + 1)) ∈ U p := by
    intro j hj
    obtain ⟨p, hp_sub⟩ := hleb (τ j) (hτ_mem j hj.le)
    refine ⟨p, hp_sub (Metric.mem_ball_self hδ), hp_sub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have hdiff : τ (j + 1) - τ j = 1 / (N : ℝ) := by dsimp only [τ]; push_cast; ring
    rw [hdiff, abs_of_pos (div_pos zero_lt_one hN_cast_pos)]
    simpa [N] using hN₀
  choose pStep hp_left hp_right using hcover_step
  have hoverlap : ∀ (j : ℕ) (hj_pos : 0 < j) (hj_lt : j < N),
      ∃ y : TauCeti.freeLocus G M,
        y.1 ∈ U (pStep (j - 1) (by omega)) ∩ U (pStep j hj_lt) := by
    intro j hj_pos hj_lt
    have hopen_inter : IsOpen (U (pStep (j - 1) (by omega)) ∩ U (pStep j hj_lt)) :=
      (hU_open _).inter (hU_open _)
    have hne_inter : (U (pStep (j - 1) (by omega)) ∩ U (pStep j hj_lt)).Nonempty := by
      refine ⟨γ.extend (τ j), ?_, hp_left j hj_lt⟩
      have hsucc : j - 1 + 1 = j := Nat.sub_add_cancel hj_pos
      simpa only [hsucc] using hp_right (j - 1) (by omega)
    obtain ⟨z, hzU, hzF⟩ := hdense.inter_open_nonempty _ hopen_inter hne_inter
    exact ⟨⟨z, hzF⟩, hzU⟩
  let yChain : ℕ → TauCeti.freeLocus G M := fun j ↦
    if hj0 : j = 0 then x
    else if hj_lt : j < N then (hoverlap j (Nat.pos_of_ne_zero hj0) hj_lt).choose
    else x'
  have hy0 : yChain 0 = x := by simp [yChain]
  have hyN : yChain N = x' := by simp [yChain]
  have hy_in_left : ∀ j (hj : j < N), (yChain j).1 ∈ U (pStep j hj) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have h0 : γ.extend (τ 0) = x.1 := by simp [τ]
      rw [hy0, ← h0]
      exact hp_left 0 hj
    · have hpos : 0 < j := Nat.pos_of_ne_zero hj0
      have heq : yChain j = (hoverlap j hpos hj).choose := by simp [yChain, hj0, hj]
      rw [heq]
      exact (hoverlap j hpos hj).choose_spec.2
  have hy_in_right : ∀ j (hj : j < N), (yChain (j + 1)).1 ∈ U (pStep j hj) := by
    intro j hj
    by_cases hj_next : j + 1 < N
    · have hpos : 0 < j + 1 := Nat.succ_pos j
      have heq : yChain (j + 1) = (hoverlap (j + 1) hpos hj_next).choose := by
        simp [yChain, hj_next]
      rw [heq]
      exact (hoverlap (j + 1) hpos hj_next).choose_spec.1
    · have hj_eq : j + 1 = N := le_antisymm hj (not_lt.1 hj_next)
      have h1 : γ.extend (τ (j + 1)) = x'.1 := by simp [τ, hj_eq, hN_cast_pos.ne']
      have hy_eq : yChain (j + 1) = x' := by rw [hj_eq, hyN]
      rw [hy_eq, ← h1]
      exact hp_right j hj
  have hchain : ∀ k ≤ N, SameWComponentOrbit (I := I) (yChain 0) (yChain k) := by
    intro k hk
    induction k with
    | zero => exact sameWComponentOrbit_refl _
    | succ k ih =>
      have hk_lt : k < N := hk
      exact sameWComponentOrbit_trans (ih hk_lt.le)
        (sameWComponentOrbit_normalBall_slice hact (hnorm (pStep k hk_lt))
          (hstab_le (pStep k hk_lt)) (hy_in_left k hk_lt) (hy_in_right k hk_lt))
  have hfinal := hchain N le_rfl
  rw [hy0, hyN] at hfinal
  obtain ⟨w, hw, hweq⟩ := hfinal
  exact ⟨⟨w, hw⟩, hweq⟩

/-- Variant of `isPretransitive_reflectionSubgroup_connectedComponents` under
`[ContinuousConstSMul G M] [ProperlyDiscontinuousSMul G M]`. -/
theorem isPretransitive_reflectionSubgroup_of_properlyDiscontinuousSMul
    [PreconnectedSpace M] [ContinuousConstSMul G M] [ProperlyDiscontinuousSMul G M]
    [FaithfulSMul G M] (hact : IsIsometricRiemannianAction I G M) :
    MulAction.IsPretransitive (reflectionSubgroup I G M)
      (ConnectedComponents (TauCeti.freeLocus G M)) := by
  have : ProperSMul G M := properSMul_of_properlyDiscontinuous hact
  exact isPretransitive_reflectionSubgroup_connectedComponents hact

/-- Explicit element-level transitivity of `reflectionSubgroup I G M` on
`ConnectedComponents (TauCeti.freeLocus G M)`. -/
theorem exists_reflectionSubgroup_smul_connectedComponents_eq
    [PreconnectedSpace M] [ProperSMul G M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M)
    (c c' : ConnectedComponents (TauCeti.freeLocus G M)) :
    ∃ w ∈ reflectionSubgroup I G M, w • c = c' := by
  have := isPretransitive_reflectionSubgroup_connectedComponents hact
  obtain ⟨⟨w, hw⟩, heq⟩ := MulAction.exists_smul_eq (reflectionSubgroup I G M) c c'
  exact ⟨w, hw, heq⟩

/-- Set-level transitivity of `reflectionSubgroup I G M` on the connected components
`connectedComponentIn (TauCeti.freeLocus G M : Set M) x` in `M`. -/
theorem exists_reflectionSubgroup_smul_connectedComponentIn_eq
    [PreconnectedSpace M] [ProperSMul G M] [FaithfulSMul G M]
    (hact : IsIsometricRiemannianAction I G M)
    {x x' : M} (hx : x ∈ TauCeti.freeLocus G M) (hx' : x' ∈ TauCeti.freeLocus G M) :
    ∃ w ∈ reflectionSubgroup I G M,
      (fun y : M ↦ w • y) '' connectedComponentIn (TauCeti.freeLocus G M : Set M) x =
        connectedComponentIn (TauCeti.freeLocus G M : Set M) x' := by
  obtain ⟨w, hw, heq⟩ := exists_reflectionSubgroup_smul_connectedComponents_eq hact
    (ConnectedComponents.mk ⟨x, hx⟩) (ConnectedComponents.mk ⟨x', hx'⟩)
  rw [ConnectedComponents.smul_mk] at heq
  have hwx : w • x ∈ TauCeti.freeLocus G M := (TauCeti.freeLocus G M).smul_mem w hx
  have hcc_eq : connectedComponentIn (TauCeti.freeLocus G M : Set M) (w • x) =
      connectedComponentIn (TauCeti.freeLocus G M : Set M) x' :=
    (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hwx hx').1 heq
  exact ⟨w, hw, (image_smul_connectedComponentIn_freeLocus hx w).trans hcc_eq⟩

end RiemannianSliceTransitivity

end ReflectionTransitivity

end Papers.arxiv_2609_26452

end
