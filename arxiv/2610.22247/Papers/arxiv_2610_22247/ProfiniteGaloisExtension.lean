module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Lundström, "An infinite completely
   normal basis theorem", arXiv:2610.22247v2, https://arxiv.org/abs/2610.22247v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Basic
public import Papers.arxiv_2610_22247.FiniteGaloisRing

import Mathlib.Topology.Algebra.ClopenNhdofOne
import TauCeti.Topology.Algebra.Group.Profinite.Basic

/-!
# Profinite Galois Ring Extensions and Relative Level Traces

This module formalizes the foundational profinite Galois extension definitions, finite-level
exhaustion, relative level trace `Tr_{S^M / S^N}`, and trace coherence predicates from Section 4
(`\label{sec:profinitegaloisring}`, lines 1001--1068 and 1159--1190) of Patrik Lundstr\"om's paper
*"An infinite completely normal basis theorem"* (`arXiv:2610.22247v2`, 2026-11-20).

## Main declarations

* `Papers.arxiv_2610_22247.continuousSMul_discrete_iff_isOpen_stabilizer`,
  `Papers.arxiv_2610_22247.IsProfiniteGaloisExtension`,
  `Papers.arxiv_2610_22247.IsProfiniteGaloisExtension.continuousSMul_discrete`,
  `Papers.arxiv_2610_22247.exists_openNormalSubgroup_le_openSubgroup`,
  `Papers.arxiv_2610_22247.exists_openNormalSubgroup_fixing`,
  `Papers.arxiv_2610_22247.iUnion_fixedPoints_openNormalSubgroup_eq_univ`,
  `Papers.arxiv_2610_22247.exists_openNormalSubgroup_invariant_locallyConstant`:
  profinite `G`-Galois ring extensions `S/R`, finite-level exhaustion
  `S = ⋃ N : OpenNormalSubgroup G, S^N`, and normal-subgroup invariance of locally constant maps.
* `Papers.arxiv_2610_22247.fixedPointsQuotientAlgEquiv`,
  `Papers.arxiv_2610_22247.levelTrace`,
  `Papers.arxiv_2610_22247.levelTrace_mul_fixedPoints`,
  `Papers.arxiv_2610_22247.levelTrace_refl`,
  `Papers.arxiv_2610_22247.levelTrace_comp`,
  `Papers.arxiv_2610_22247.levelTraceLinearMap`,
  `Papers.arxiv_2610_22247.IsTraceCoherent`,
  `Papers.arxiv_2610_22247.IsTraceCoherentOn`,
  `Papers.arxiv_2610_22247.isTraceCoherentOn_of_isTraceCoherent`,
  `Papers.arxiv_2610_22247.isTraceCoherentOn_mono`,
  `Papers.arxiv_2610_22247.isTraceCoherentOn_empty`,
  `Papers.arxiv_2610_22247.isTraceCoherentOn_singleton`:
  canonical identification `(S^M)^{N/M} ≃ₐ[R] S^N`, relative level trace `Tr_{S^M / S^N}` along
  `M ≤ N`, `S^N`-linearity, tower transitivity, and trace-coherent families.

## Source correspondence

Specification file:
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`
(`arXiv:2610.22247v2`):

* `\label{sec:profinitegaloisring}` (lines 1004--1068): `IsProfiniteGaloisExtension`,
  `continuousSMul_discrete_iff_isOpen_stabilizer`, `exists_openNormalSubgroup_fixing`,
  `iUnion_fixedPoints_openNormalSubgroup_eq_univ`, `levelTrace`, `IsTraceCoherent`.
* `\label{thm:profinite-galois}` (lines 1162--1179): `IsTraceCoherentOn`, `levelTrace_comp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_22247

open Set
open scoped Pointwise

/-- Scoped discrete-topology witness on `(⊥ : TopologicalSpace α)` so `@ContinuousMap X α _ ⊥`
inherits algebraic and module instances cleanly inside `Papers.arxiv_2610_22247`. -/
scoped instance instDiscreteTopologyBot (α : Type*) : @DiscreteTopology α ⊥ :=
  discreteTopology_bot α

/-- Scoped topological-group instance on `↥H` for an open subgroup `H : OpenSubgroup G`. -/
scoped instance instIsTopologicalGroupOpenSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : OpenSubgroup G) : IsTopologicalGroup H :=
  Topology.IsInducing.isTopologicalGroup (SubgroupClass.subtype H) ⟨rfl⟩

/-! ### 1. Profinite `G`-Galois Ring Extensions and Finite-Level Exhaustion -/

section ProfiniteGaloisDefs

/-- Continuity of an action of a topological group `G` on `S` equipped with the discrete topology
`⊥` is equivalent to every stabilizer `MulAction.stabilizer G s` being open in `G`. -/
theorem continuousSMul_discrete_iff_isOpen_stabilizer {G S : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G S] :
    @ContinuousSMul G S _ _ ⊥ ↔ ∀ s : S, IsOpen (MulAction.stabilizer G s : Set G) := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  constructor
  · intro hcont s
    have hmap : Continuous fun g : G ↦ g • s := continuous_id.smul continuous_const
    exact (isOpen_discrete ({s} : Set S)).preimage hmap
  · intro hopen
    refine ⟨continuous_def.mpr fun W _ ↦ isOpen_prod_iff.mpr ?_⟩
    intro g₀ s₀ hgs₀
    refine ⟨(g₀ * ·) '' (MulAction.stabilizer G s₀ : Set G), {s₀},
      (Homeomorph.mulLeft g₀).isOpenMap _ (hopen s₀), isOpen_discrete _,
      ⟨1, (MulAction.stabilizer G s₀).one_mem, mul_one g₀⟩, rfl, ?_⟩
    rintro ⟨g, s⟩ ⟨⟨k, hk, rfl⟩, hs⟩
    rcases Set.mem_singleton_iff.mp hs with rfl
    have hk' : k • s = s := hk
    simpa [mul_smul, hk'] using hgs₀

/-- A commutative `R`-algebra `S` with an `R`-linear action of a profinite group `G` is a
*profinite `G`-Galois extension*
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1010--1015) if `R → S` is
injective, every stabilizer `MulAction.stabilizer G s` is open in `G` (continuity for
the discrete topology on `S`), `S^G = R`, and for every open normal subgroup `N` of `G` the
fixed-point subalgebra `FixedPoints.subalgebra R S N.toSubgroup` is a `(G ⧸ N)`-Galois
extension of `R`. -/
class IsProfiniteGaloisExtension (G R S : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] :
    Prop where
  /-- Injectivity of the structure map `R →+* S`. -/
  faithfulSMul : FaithfulSMul R S
  /-- Openness of point stabilizers (continuity of `G × S → S` when `S` is discrete). -/
  isOpen_stabilizer : ∀ s : S, IsOpen (MulAction.stabilizer G s : Set G)
  /-- `R` is the `G`-invariant subring `S^G`. -/
  isInvariant : Algebra.IsInvariant R S G
  /-- Every open normal subgroup `N` cuts out a `(G ⧸ N)`-Galois fixed-point extension `S^N / R`. -/
  torsor_fixedPoints : ∀ N : OpenNormalSubgroup G,
    TauCeti.Algebra.IsFiniteEtaleTorsor (G ⧸ N.toSubgroup) R
      (FixedPoints.subalgebra R S N.toSubgroup)

/-- For a profinite `G`-Galois extension `S / R`, the action of `G` on `S` equipped with the
discrete topology `⊥` is continuous. -/
theorem IsProfiniteGaloisExtension.continuousSMul_discrete {G R S : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] [h : IsProfiniteGaloisExtension G R S] : @ContinuousSMul G S _ _ ⊥ :=
  continuousSMul_discrete_iff_isOpen_stabilizer.mpr h.isOpen_stabilizer

/-- Every open subgroup `H` of a compact topological group `G` contains an open normal subgroup
(namely its normal core `H.toSubgroup.normalCore`). -/
theorem exists_openNormalSubgroup_le_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (H : OpenSubgroup G) :
    ∃ N : OpenNormalSubgroup G, N.toSubgroup ≤ H.toSubgroup := by
  have : Subgroup.FiniteIndex H.toSubgroup := H.finiteIndex_of_finite_quotient
  exact ⟨{ toSubgroup := H.toSubgroup.normalCore
           isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
             (H.toSubgroup.normalCore_isClosed H.isClosed) },
    H.toSubgroup.normalCore_le⟩

/-- Exhaustion of a profinite `G`-Galois extension by finite Galois levels
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1018--1020): for every
`s : S`, there exists `N : OpenNormalSubgroup G` fixing `s`. -/
theorem exists_openNormalSubgroup_fixing (G R : Type*) {S : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [h : IsProfiniteGaloisExtension G R S] (s : S) :
    ∃ N : OpenNormalSubgroup G, s ∈ FixedPoints.subalgebra R S N.toSubgroup := by
  let H : OpenSubgroup G := ⟨MulAction.stabilizer G s, h.isOpen_stabilizer s⟩
  obtain ⟨N, hNH⟩ := exists_openNormalSubgroup_le_openSubgroup H
  exact ⟨N, fun n ↦ hNH n.2⟩

/-- Union form of finite-level exhaustion
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, line 1019,
$S = \bigcup_{N \in \mathcal{U}} S^N$). -/
theorem iUnion_fixedPoints_openNormalSubgroup_eq_univ (G R S : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsProfiniteGaloisExtension G R S] :
    (⋃ N : OpenNormalSubgroup G, (FixedPoints.subalgebra R S N.toSubgroup : Set S)) = Set.univ := by
  refine Set.eq_univ_of_forall fun s ↦ Set.mem_iUnion.mpr ?_
  exact exists_openNormalSubgroup_fixing G R s

/-- Every locally constant function `f : LocallyConstant G M` on a compact topological group `G`
is invariant under both right and left multiplication by some `N : OpenNormalSubgroup G`. -/
theorem exists_openNormalSubgroup_invariant_locallyConstant {G M : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (f : LocallyConstant G M) :
    ∃ N : OpenNormalSubgroup G,
      (∀ (g : G) (n : N.toSubgroup), f (g * n) = f g) ∧
        (∀ (g : G) (n : N.toSubgroup), f ((n : G) * g) = f g) := by
  have hfib (y : M) : ∃ T ∈ nhds (1 : G), f ⁻¹' {y} * T ⊆ f ⁻¹' {y} :=
    IsTopologicalGroup.exist_mul_closure_nhds (f.isLocallyConstant.isClopen_fiber y)
  choose T hTnhds hTmul using hfib
  let K : Subgroup G :=
    { carrier := {k : G | ∀ g : G, f (g * k) = f g}
      one_mem' := fun g ↦ by simp
      mul_mem' := fun {a b} ha hb g ↦ by rw [← mul_assoc, hb (g * a), ha g]
      inv_mem' := fun {a} ha g ↦ by
        simpa [inv_mul_cancel_right] using (ha (g * a⁻¹)).symm }
  have hKnhds : (K : Set G) ∈ nhds (1 : G) := by
    have hInter : (⋂ y ∈ Set.range f, T y) ∈ nhds (1 : G) :=
      (Filter.biInter_mem f.range_finite).mpr fun y _ ↦ hTnhds y
    refine Filter.mem_of_superset hInter fun k hk g ↦ ?_
    have hkT : k ∈ T (f g) := Set.mem_iInter₂.mp hk (f g) (Set.mem_range_self g)
    exact hTmul (f g) ⟨g, rfl, k, hkT, rfl⟩
  let H : OpenSubgroup G := ⟨K, Subgroup.isOpen_of_mem_nhds K hKnhds⟩
  obtain ⟨N, hNH⟩ := exists_openNormalSubgroup_le_openSubgroup H
  refine ⟨N, fun g n ↦ hNH n.2 g, fun g n ↦ ?_⟩
  have hconj : g⁻¹ * (n : G) * g ∈ N.toSubgroup :=
    N.isNormal'.conj_mem' (n : G) n.2 g
  have hright : f (g * (g⁻¹ * (n : G) * g)) = f g := hNH hconj g
  simpa [mul_assoc] using hright

end ProfiniteGaloisDefs

/-! ### 2. Relative Trace `Tr_{S^M / S^N}` and Trace-Coherent Families -/

section RelativeTrace

/-- Canonical `R`-algebra isomorphism between `(S^M)^{N/M}` and `S^N` for open normal subgroups
`M ≤ N`. -/
def fixedPointsQuotientAlgEquiv (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    {M N : OpenNormalSubgroup G} (hMN : M ≤ N) :
    FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup)
      (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)) ≃ₐ[R]
        FixedPoints.subalgebra R S N.toSubgroup where
  toFun z := ⟨z.1.1, fun n ↦
    congrArg Subtype.val (z.2 ⟨QuotientGroup.mk n.1, Subgroup.mem_map_of_mem _ n.2⟩)⟩
  invFun z := ⟨⟨z.1, fun m ↦ z.2 ⟨m.1, hMN m.2⟩⟩, fun q ↦ Subtype.ext <| by
    obtain ⟨n, hn, hq⟩ := q.2
    change ((q : G ⧸ M.toSubgroup) • (⟨z.1, _⟩ : FixedPoints.subalgebra R S M.toSubgroup)).1 = z.1
    rw [← hq]
    exact z.2 ⟨n, hn⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem coe_fixedPointsQuotientAlgEquiv (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    {M N : OpenNormalSubgroup G} (hMN : M ≤ N)
    (z : FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup)
      (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup))) :
    (fixedPointsQuotientAlgEquiv R S hMN z : S) = (z : S) := by
  rfl

@[simp]
theorem coe_fixedPointsQuotientAlgEquiv_symm (R S : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] {M N : OpenNormalSubgroup G} (hMN : M ≤ N)
    (z : FixedPoints.subalgebra R S N.toSubgroup) :
    (((fixedPointsQuotientAlgEquiv R S hMN).symm z :
      FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup)
        (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup))) : S) = (z : S) := by
  rfl

/-- Equivariance of `fixedPointsQuotientAlgEquiv R S hMN` along the third-isomorphism equivalence
`(G ⧸ M) ⧸ (N / M) ≃* G ⧸ N`. -/
theorem fixedPointsQuotientAlgEquiv_smul (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    {M N : OpenNormalSubgroup G} (hMN : M ≤ N)
    (q : (G ⧸ M.toSubgroup) ⧸ N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup))
    (z : FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup)
      (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup))) :
    fixedPointsQuotientAlgEquiv R S hMN (q • z) =
      QuotientGroup.quotientQuotientEquivQuotient M.toSubgroup N.toSubgroup hMN q •
        fixedPointsQuotientAlgEquiv R S hMN z := by
  obtain ⟨q₀, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
  apply Subtype.ext
  rw [QuotientGroup.quotientQuotientEquivQuotient_apply_mk]
  rfl

/-- Relative trace `\mathrm{Tr}_{S^M / S^N} : S^M →ₗ[R] S^N`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1058--1061) for open normal
subgroups `M ≤ N` of a compact topological group `G`, sending `x : S^M` to
`∑ q : N / M, q • x` (also `S^N`-linear via `levelTrace_mul_fixedPoints`). -/
noncomputable def levelTrace (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] {M N : OpenNormalSubgroup G} (hMN : M ≤ N) :
    FixedPoints.subalgebra R S M.toSubgroup →ₗ[R] FixedPoints.subalgebra R S N.toSubgroup :=
  let Q : Subgroup (G ⧸ M.toSubgroup) := N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)
  let _ : Fintype Q := Fintype.ofFinite Q
  (fixedPointsQuotientAlgEquiv R S hMN).toLinearMap.comp
    ((subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup) Q).restrictScalars R)

/-- `S^N`-linearity of `levelTrace R S hMN`: elements of `S^N` pull out of `levelTrace`. -/
theorem levelTrace_mul_fixedPoints {R S G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] {M N : OpenNormalSubgroup G} (hMN : M ≤ N)
    (a : FixedPoints.subalgebra R S N.toSubgroup)
    (x : FixedPoints.subalgebra R S M.toSubgroup) :
    levelTrace R S hMN (⟨a.1, fun m ↦ a.2 ⟨m.1, hMN m.2⟩⟩ * x) = a * levelTrace R S hMN x := by
  let Q : Subgroup (G ⧸ M.toSubgroup) := N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)
  let _ : Fintype Q := Fintype.ofFinite Q
  let b : FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup) Q :=
    (fixedPointsQuotientAlgEquiv R S hMN).symm a
  have hmul : (⟨a.1, fun m ↦ a.2 ⟨m.1, hMN m.2⟩⟩ : FixedPoints.subalgebra R S M.toSubgroup) * x =
      b • x := Subtype.ext rfl
  change fixedPointsQuotientAlgEquiv R S hMN
      (subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup) Q _) =
    a * fixedPointsQuotientAlgEquiv R S hMN
      (subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup) Q x)
  rw [hmul, (subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup) Q).map_smul,
    smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply]

/-- Underlying `S`-value of `levelTrace R S hMN x` as a finite sum over `N / M`. -/
theorem coe_levelTrace (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] {M N : OpenNormalSubgroup G} (hMN : M ≤ N)
    [Fintype (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup))]
    (x : FixedPoints.subalgebra R S M.toSubgroup) :
    (levelTrace R S hMN x : S) =
      ∑ q : N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup),
        ((q : G ⧸ M.toSubgroup) • x : FixedPoints.subalgebra R S M.toSubgroup).1 := by
  change (subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup)
      (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)) x :
      FixedPoints.subalgebra R S M.toSubgroup).1 = _
  rw [coe_subgroupTrace]
  exact map_sum (FixedPoints.subalgebra R S M.toSubgroup).val _ _

/-- Compatibility of `levelTrace R S hMN` with `subgroupTrace` along
`fixedPointsQuotientAlgEquiv R S hMN`. -/
theorem levelTrace_eq_fixedPointsQuotientAlgEquiv_subgroupTrace (R S : Type*) {G : Type*}
    [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    {M N : OpenNormalSubgroup G} (hMN : M ≤ N) (x : FixedPoints.subalgebra R S M.toSubgroup) :
    levelTrace R S hMN x =
      fixedPointsQuotientAlgEquiv R S hMN
        (subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup)
          (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)) x) := by
  rfl

/-- `levelTrace R S (le_refl N)` is the identity on `S^N`. -/
@[simp]
theorem levelTrace_refl (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] (N : OpenNormalSubgroup G)
    (x : FixedPoints.subalgebra R S N.toSubgroup) :
    levelTrace R S (le_refl N) x = x := by
  let Q : Subgroup (G ⧸ N.toSubgroup) := N.toSubgroup.map (QuotientGroup.mk' N.toSubgroup)
  have hQbot : Q = ⊥ := by
    ext q
    simp only [Q, Subgroup.mem_map, QuotientGroup.mk'_apply, Subgroup.mem_bot]
    exact ⟨fun ⟨n, hn, hqn⟩ ↦ hqn ▸ (QuotientGroup.eq_one_iff n).mpr hn,
      fun hq ↦ ⟨1, N.one_mem, hq.symm⟩⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  apply Subtype.ext
  rw [coe_levelTrace]
  have huniv : (Finset.univ : Finset Q) = {1} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Subgroup.mem_bot.mp (hQbot ▸ q.2))
  rw [huniv, Finset.sum_singleton]
  simp

/-- Tower transitivity of `levelTrace`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, line 1179): for `M ≤ N ≤ P`,
`\mathrm{Tr}_{S^N/S^P} \circ \mathrm{Tr}_{S^M/S^N} = \mathrm{Tr}_{S^M/S^P}`. -/
theorem levelTrace_comp (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] {M N P : OpenNormalSubgroup G}
    (hMN : M ≤ N) (hNP : N ≤ P) (x : FixedPoints.subalgebra R S M.toSubgroup) :
    levelTrace R S hNP (levelTrace R S hMN x) = levelTrace R S (hMN.trans hNP) x := by
  let Q_NM : Subgroup (G ⧸ M.toSubgroup) := N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)
  let Q_PM : Subgroup (G ⧸ M.toSubgroup) := P.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)
  let Q_PN : Subgroup (G ⧸ N.toSubgroup) := P.toSubgroup.map (QuotientGroup.mk' N.toSubgroup)
  have hQ_le : Q_NM ≤ Q_PM := Subgroup.map_mono hNP
  have hQ_norm : Q_NM.Normal :=
    Subgroup.Normal.map N.isNormal' (QuotientGroup.mk' M.toSubgroup)
      (QuotientGroup.mk'_surjective M.toSubgroup)
  let _ : Fintype Q_NM := Fintype.ofFinite Q_NM
  let _ : Fintype Q_PM := Fintype.ofFinite Q_PM
  let _ : Fintype Q_PN := Fintype.ofFinite Q_PN
  let eG : (G ⧸ M.toSubgroup) ⧸ Q_NM ≃* G ⧸ N.toSubgroup :=
    QuotientGroup.quotientQuotientEquivQuotient M.toSubgroup N.toSubgroup hMN
  let Q_sub : Subgroup ((G ⧸ M.toSubgroup) ⧸ Q_NM) := Q_PM.map (QuotientGroup.mk' Q_NM)
  let _ : Fintype Q_sub := Fintype.ofFinite Q_sub
  have himg : Q_sub.map eG.toMonoidHom = Q_PN := by
    ext q
    simp only [Q_sub, Q_PM, Q_PN, Subgroup.mem_map, QuotientGroup.mk'_apply,
      MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨p, hp, (QuotientGroup.quotientQuotientEquivQuotient_apply_mk M.toSubgroup N.toSubgroup
        hMN p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨QuotientGroup.mk (QuotientGroup.mk p), ⟨QuotientGroup.mk p, ⟨p, hp, rfl⟩, rfl⟩,
        QuotientGroup.quotientQuotientEquivQuotient_apply_mk M.toSubgroup N.toSubgroup hMN p⟩
  let eQ : Q_sub ≃ Q_PN :=
    ((eG.subgroupMap Q_sub).trans (MulEquiv.subgroupCongr himg)).toEquiv
  apply Subtype.ext
  have htower := coe_subgroupTrace_quotient R (FixedPoints.subalgebra R S M.toSubgroup) hQ_le x
  have htowerS :
      ((subgroupTrace R (FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM)
          Q_sub (subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM x) :
          FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM) : S) =
        (levelTrace R S (hMN.trans hNP) x : S) := by
    have h1 := congrArg (Subtype.val : FixedPoints.subalgebra R S M.toSubgroup → S) htower
    exact h1
  rw [← htowerS, coe_levelTrace]
  have hRHS :
      ((subgroupTrace R (FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM)
          Q_sub (subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM x) :
          FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM) : S) =
        ∑ w : Q_sub,
          ((w : (G ⧸ M.toSubgroup) ⧸ Q_NM) •
            subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM x :
              FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM).1.1 := by
    rw [coe_subgroupTrace]
    have hmap : ((∑ w : Q_sub, (w : (G ⧸ M.toSubgroup) ⧸ Q_NM) •
        subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM x :
          FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM) : S) =
        ∑ w : Q_sub, ((w : (G ⧸ M.toSubgroup) ⧸ Q_NM) •
          subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM x :
            FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM).1.1 := by
      have hv := map_sum ((FixedPoints.subalgebra R S M.toSubgroup).val.comp
        (FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM).val)
        (fun w : Q_sub ↦ (w : (G ⧸ M.toSubgroup) ⧸ Q_NM) •
          subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM x) Finset.univ
      exact hv
    exact hmap
  rw [hRHS]
  refine (Fintype.sum_equiv eQ
    (fun w : Q_sub ↦ ((w : (G ⧸ M.toSubgroup) ⧸ Q_NM) •
      subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM x :
        FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM).1.1)
    (fun q : Q_PN ↦ ((q : G ⧸ N.toSubgroup) • levelTrace R S hMN x :
      FixedPoints.subalgebra R S N.toSubgroup).1) fun w ↦ ?_).symm
  have hsmul := congrArg Subtype.val
    (fixedPointsQuotientAlgEquiv_smul R S hMN (w : (G ⧸ M.toSubgroup) ⧸ Q_NM)
      (subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup) Q_NM x))
  exact hsmul

/-- `K`-linear packaging of `levelTrace R S hMN` in a scalar tower `K → R → S`. -/
noncomputable def levelTraceLinearMap (K R S : Type*) {G : Type*} [CommRing K] [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S] [MulSemiringAction G S]
    [SMulCommClass G R S] {M N : OpenNormalSubgroup G} (hMN : M ≤ N) :
    FixedPoints.subalgebra R S M.toSubgroup →ₗ[K] FixedPoints.subalgebra R S N.toSubgroup :=
  (levelTrace R S hMN).restrictScalars K

@[simp]
theorem levelTraceLinearMap_apply {K R S G : Type*} [CommRing K] [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra K R]
    [Algebra K S] [Algebra R S] [IsScalarTower K R S] [MulSemiringAction G S]
    [SMulCommClass G R S] {M N : OpenNormalSubgroup G} (hMN : M ≤ N)
    (x : FixedPoints.subalgebra R S M.toSubgroup) :
    levelTraceLinearMap K R S hMN x = levelTrace R S hMN x := by
  rfl

/-- A family `(x_N)_{N ∈ U}` (`x_N ∈ S^N`) is *trace coherent*
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1062--1065) if
`levelTrace R S hMN (x M) = x N` whenever `M ≤ N`. -/
def IsTraceCoherent (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S]
    (x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup) : Prop :=
  ∀ ⦃M N : OpenNormalSubgroup G⦄ (hMN : M ≤ N), levelTrace R S hMN (x M) = x N

theorem isTraceCoherent_def (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S]
    (x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup) :
    IsTraceCoherent R S x =
      (∀ ⦃M N : OpenNormalSubgroup G⦄ (hMN : M ≤ N), levelTrace R S hMN (x M) = x N) := by
  rfl

@[simp]
theorem isTraceCoherent_iff {R S G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S]
    {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup} :
    IsTraceCoherent R S x ↔
      ∀ ⦃M N : OpenNormalSubgroup G⦄ (hMN : M ≤ N), levelTrace R S hMN (x M) = x N := by
  exact Iff.rfl

/-- A partial family `(x_N)_{N ∈ J}` indexed by a subset `J : Set (OpenNormalSubgroup G)` is
*trace coherent on `J`*
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1164--1165) if
`levelTrace R S hMN (x M) = x N` whenever `M, N ∈ J` with `M ≤ N`. -/
def IsTraceCoherentOn (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] (J : Set (OpenNormalSubgroup G))
    (x : ∀ N : J, FixedPoints.subalgebra R S N.1.toSubgroup) : Prop :=
  ∀ ⦃M N : J⦄ (hMN : M.1 ≤ N.1), levelTrace R S hMN (x M) = x N

theorem isTraceCoherentOn_def (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] (J : Set (OpenNormalSubgroup G))
    (x : ∀ N : J, FixedPoints.subalgebra R S N.1.toSubgroup) :
    IsTraceCoherentOn R S J x =
      (∀ ⦃M N : J⦄ (hMN : M.1 ≤ N.1), levelTrace R S hMN (x M) = x N) := by
  rfl

@[simp]
theorem isTraceCoherentOn_iff {R S G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] {J : Set (OpenNormalSubgroup G)}
    {x : ∀ N : J, FixedPoints.subalgebra R S N.1.toSubgroup} :
    IsTraceCoherentOn R S J x ↔
      ∀ ⦃M N : J⦄ (hMN : M.1 ≤ N.1), levelTrace R S hMN (x M) = x N := by
  exact Iff.rfl

/-- Restricting a globally trace-coherent family `(x_N)` to any subset
`J : Set (OpenNormalSubgroup G)` yields a trace-coherent partial family on `J`. -/
theorem isTraceCoherentOn_of_isTraceCoherent (R S : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    (J : Set (OpenNormalSubgroup G))
    {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup}
    (hx : IsTraceCoherent R S x) :
    IsTraceCoherentOn R S J (fun N : J ↦ x N.1) :=
  fun _ _ hMN ↦ @hx _ _ hMN

/-- Restricting a trace-coherent partial family from `J₂` to a subset `J₁ ⊆ J₂` preserves trace
coherence. -/
theorem isTraceCoherentOn_mono (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] {J₁ J₂ : Set (OpenNormalSubgroup G)}
    (hJ : J₁ ⊆ J₂) {x : ∀ N : J₂, FixedPoints.subalgebra R S N.1.toSubgroup}
    (hx : IsTraceCoherentOn R S J₂ x) :
    IsTraceCoherentOn R S J₁ (fun N : J₁ ↦ x ⟨N.1, hJ N.2⟩) :=
  fun M N hMN ↦ @hx ⟨M.1, hJ M.2⟩ ⟨N.1, hJ N.2⟩ hMN

/-- Any partial family indexed by the empty set `(∅ : Set (OpenNormalSubgroup G))` is
vacuously trace coherent on `∅`. -/
theorem isTraceCoherentOn_empty (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S]
    (x : ∀ N : (∅ : Set (OpenNormalSubgroup G)), FixedPoints.subalgebra R S N.1.toSubgroup) :
    IsTraceCoherentOn R S ∅ x := by
  rintro ⟨_, hM⟩
  exact False.elim hM

/-- Any partial family indexed by a singleton `{N₀}` is trace coherent on `{N₀}` by reflexivity
of `levelTrace`. -/
theorem isTraceCoherentOn_singleton (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] (N₀ : OpenNormalSubgroup G)
    (x : ∀ N : ({N₀} : Set (OpenNormalSubgroup G)), FixedPoints.subalgebra R S N.1.toSubgroup) :
    IsTraceCoherentOn R S {N₀} x := by
  rintro ⟨_, rfl⟩ ⟨_, rfl⟩ _
  exact levelTrace_refl R S _ _

end RelativeTrace

end Papers.arxiv_2610_22247
