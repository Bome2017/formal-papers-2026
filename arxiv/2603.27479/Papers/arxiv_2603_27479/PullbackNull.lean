module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chuck Akemann,
"Thick Difference Sets of Haar Null Compact Sets in Locally Compact Groups",
arXiv:2603.27479 (v1), https://arxiv.org/abs/2603.27479.
Original paper copyright (c) 2026 Chuck Akemann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Pullback of Compact Haar-Null Sets and Quotient/Open-Subgroup Reductions

This module formalizes the compact-kernel Haar-null pullback lemma and the topological-group and
open-subgroup reduction lemmas used to assemble the main theorem of Chuck Akemann,
*Thick Difference Sets of Haar Null Compact Sets in Locally Compact Groups* (`arXiv:2603.27479v1`),
under standard Lean axioms.

Given a continuous, open, surjective group homomorphism $\rho : G \to H$ with compact kernel, the
pushforward $\rho_* m_G$ of any Haar measure $m_G$ on $G$ is a left-invariant Borel measure on $H$
that is finite on compact sets. When $H$ is locally compact and Hausdorff, Haar uniqueness on
compact sets (`MeasureTheory.Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure`) expresses
$(\rho_* m_G)(K_H)$ as a scalar multiple of $m_H(K_H)$ for every compact $K_H \subseteq H$, so
$m_H(K_H) = 0$ implies $m_G(\rho^{-1}(K_H)) = 0$ without any regularity or second-countability
assumptions on $G$, $H$, $m_G$, or $m_H$.

We also establish the difference-set preimage identity
$\rho^{-1}(S)\rho^{-1}(S)^{-1} = \rho^{-1}(SS^{-1})$ for surjective homomorphisms, the closed-map
quotient neighborhood lemma producing an open identity neighborhood $W \subseteq G / N$ with
$\pi^{-1}(W) \subseteq O$ whenever $N \subseteq O$ is compact and $O$ is open, and the restriction
and pushforward of Haar-null compact thick-difference witnesses along an open subgroup
$U \le G$. Finally, we give concrete non-vacuity and sharpness benchmarks on
$\mathrm{Multiplicative}\,\mathbb{R} \times \mathrm{Circle}$ and
$\mathrm{Multiplicative}\,\mathbb{R} \times \mathrm{Multiplicative}\,\mathbb{R}$.

## Main declarations

- `TopologicalGroup.isCompact_preimage_of_isCompact_ker`: compact subsets pull back to compact
  subsets along a continuous open surjective homomorphism with compact kernel.
- `MeasureTheory.haar_preimage_eq_zero_of_isCompact_ker`: compact Haar-null subsets pull back to
  Haar-null subsets along a continuous open surjective homomorphism with compact kernel.
- `MeasureTheory.isCompact_and_haar_preimage_eq_zero_of_isCompact_ker`: combined compact and
  Haar-null pullback theorem for homomorphisms with compact kernel.
- `TopologicalGroup.preimage_mul_inv_preimage_eq`: difference-set identity
  $(\rho^{-1}(S))(\rho^{-1}(S))^{-1} = \rho^{-1}(SS^{-1})$ for surjective group homomorphisms.
- `TopologicalGroup.exists_open_nhds_one_quotient_preimage_subset`: existence of an open identity
  neighborhood $W \subseteq G / N$ with preimage inside $O$ when $N \subseteq O$ is compact.
- `TopologicalGroup.discreteTopology_openSubgroup_iff`,
  `TopologicalGroup.not_discreteTopology_openSubgroup_iff`: an open subgroup is (non-)discrete if
  and only if the ambient topological group is (non-)discrete.
- `MeasureTheory.isHaarMeasure_comap_openSubgroup`: pulling a Haar measure back to an open subgroup
  via `Measure.comap Subtype.val` yields a Haar measure.
- `MeasureTheory.isCompact_and_haar_image_openSubgroup`,
  `MeasureTheory.isCompact_and_haar_image_openSubgroup_subset`: pushing a compact Haar-null thick
  difference witness from an open subgroup into the ambient group.
- `MeasureTheory.isCompact_and_haar_preimage_singleton_fst_circle`,
  `MeasureTheory.isCompact_and_haar_preimage_singleton_fst_circle_haar`: positive non-vacuity
  benchmarks for `MonoidHom.fst (Multiplicative ℝ) Circle`.
- `MeasureTheory.not_isCompact_ker_fst_multiplicative_real`,
  `MeasureTheory.not_isCompact_preimage_singleton_fst_multiplicative_real`: hypothesis-sharpness
  benchmarks showing `IsCompact (ρ.ker : Set G)` cannot be omitted.

## Source correspondence

- `G_G_final.tex`, Section 2, Lemma `[Pullback of null sets]`
  (lines 56–69): `TopologicalGroup.isCompact_preimage_of_isCompact_ker`,
  `MeasureTheory.haar_preimage_eq_zero_of_isCompact_ker`,
  `MeasureTheory.isCompact_and_haar_preimage_eq_zero_of_isCompact_ker`.
- `G_G_final.tex`, Section 5, quotient neighborhood and difference
  set reductions (lines 240–246): `TopologicalGroup.exists_open_nhds_one_quotient_preimage_subset`,
  `TopologicalGroup.preimage_mul_inv_preimage_eq`.
- `G_G_final.tex`, Section 5, open-subgroup reductions (lines
  237–254): `TopologicalGroup.not_discreteTopology_openSubgroup_iff`,
  `MeasureTheory.isHaarMeasure_comap_openSubgroup`,
  `MeasureTheory.isCompact_and_haar_image_openSubgroup`,
  `MeasureTheory.isCompact_and_haar_image_openSubgroup_subset`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace TopologicalGroup

section AlgebraicPreimage

variable {G H : Type*} [Group G] [Group H]

/-- For a surjective group homomorphism $\rho : G \to H$ and any subset $S \subseteq H$, the
difference set of the preimage equals the preimage of the difference set:
$(\rho^{-1}(S))(\rho^{-1}(S))^{-1} = \rho^{-1}(SS^{-1})$. -/
theorem preimage_mul_inv_preimage_eq (ρ : G →* H) (hsurj : Function.Surjective ρ) (S : Set H) :
    (ρ ⁻¹' S) * (ρ ⁻¹' S)⁻¹ = ρ ⁻¹' (S * S⁻¹) := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hy' : ρ y⁻¹ ∈ S := Set.mem_inv.mp hy
    exact ⟨ρ x, hx, ρ y, Set.mem_inv.mpr (by simpa [map_inv] using hy'), (map_mul ρ x y).symm⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨y, hy⟩ := hsurj b⁻¹
    have hyS : y ∈ ρ ⁻¹' S := by
      change ρ y ∈ S
      rw [hy]
      exact Set.mem_inv.mp hb
    have hxS : z * y ∈ ρ ⁻¹' S := by
      change ρ (z * y) ∈ S
      have hprod : ρ (z * y) = a := by
        rw [map_mul, ← hab, hy, mul_assoc, mul_inv_cancel, mul_one]
      rwa [hprod]
    exact ⟨z * y, hxS, y⁻¹, Set.inv_mem_inv.mpr hyS, mul_inv_cancel_right z y⟩

end AlgebraicPreimage

section CompactKernel

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H]

private lemma isProperMap_of_isCompact_ker (ρ : G →* H) (hcont : Continuous ρ)
    (hopen : IsOpenMap ρ) (hsurj : Function.Surjective ρ) (hker : IsCompact (ρ.ker : Set G)) :
    IsProperMap ρ := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hcont, ?_, ?_⟩
  · intro C hC
    rw [← isOpen_compl_iff]
    have hcompl : (ρ '' C)ᶜ = ρ '' (C * (ρ.ker : Set G))ᶜ := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, rfl⟩ := hsurj y
        refine ⟨x, fun hx ↦ hy ?_, rfl⟩
        rcases hx with ⟨c, hc, k, hk, rfl⟩
        have hk1 : ρ k = 1 := MonoidHom.mem_ker.mp hk
        exact ⟨c, hc, by simp [hk1]⟩
      · rintro ⟨x, hx, rfl⟩ ⟨c, hc, hcx⟩
        refine hx ⟨c, hc, c⁻¹ * x, ?_, mul_inv_cancel_left c x⟩
        exact MonoidHom.mem_ker.mpr (by simp [hcx])
    rw [hcompl]
    exact hopen _ (hC.mul_right_of_isCompact hker).isOpen_compl
  · intro y
    obtain ⟨g, rfl⟩ := hsurj y
    have hfiber : ρ ⁻¹' {ρ g} = (g * ·) '' (ρ.ker : Set G) := by
      ext x
      constructor
      · intro hx
        have hx' : ρ x = ρ g := hx
        refine ⟨g⁻¹ * x, ?_, mul_inv_cancel_left g x⟩
        exact MonoidHom.mem_ker.mpr (by simp [hx'])
      · rintro ⟨k, hk, rfl⟩
        have hk1 : ρ k = 1 := MonoidHom.mem_ker.mp hk
        simp [hk1]
    rw [hfiber]
    exact hker.image (continuous_const_mul g)

/-- If $\rho : G \to H$ is a continuous, open, surjective homomorphism from a topological group $G$
onto a topological group $H$ whose kernel $\ker\rho$ is compact, then the preimage $\rho^{-1}(K_H)$
of every compact subset $K_H \subseteq H$ is compact in $G$. -/
theorem isCompact_preimage_of_isCompact_ker (ρ : G →* H) (hcont : Continuous ρ)
    (hopen : IsOpenMap ρ) (hsurj : Function.Surjective ρ) (hker : IsCompact (ρ.ker : Set G))
    {KH : Set H} (hKH : IsCompact KH) :
    IsCompact (ρ ⁻¹' KH) :=
  (isProperMap_of_isCompact_ker ρ hcont hopen hsurj hker).isCompact_preimage hKH

end CompactKernel

section QuotientAndOpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If $N$ is a compact normal subgroup of a topological group $G$ contained in an open set
$O \subseteq G$, there exists an open neighborhood $W$ of the identity element in $G / N$ whose
preimage under the quotient map $\pi : G \to G / N$ is contained in $O$. -/
theorem exists_open_nhds_one_quotient_preimage_subset (N : Subgroup G) [N.Normal] [CompactSpace N]
    {O : Set G} (hO : IsOpen O) (hNO : (N : Set G) ⊆ O) :
    ∃ W : Set (G ⧸ N),
      IsOpen W ∧ (1 : G ⧸ N) ∈ W ∧ (QuotientGroup.mk : G → G ⧸ N) ⁻¹' W ⊆ O := by
  have hN : IsCompact (N : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  refine ⟨((QuotientGroup.mk : G → G ⧸ N) '' Oᶜ)ᶜ, ?_, ?_, ?_⟩
  · exact (QuotientGroup.isClosedMap_coe hN Oᶜ hO.isClosed_compl).isOpen_compl
  · rintro ⟨g, hgO, hg1⟩
    exact hgO (hNO ((QuotientGroup.eq_one_iff g).mp hg1))
  · intro g hg
    by_contra hgO
    exact hg ⟨g, hgO, rfl⟩

/-- An open subgroup $U$ of a topological group $G$ carries the discrete topology if and only if
$G$ carries the discrete topology. -/
theorem discreteTopology_openSubgroup_iff (U : OpenSubgroup G) :
    DiscreteTopology U ↔ DiscreteTopology G := by
  constructor
  · intro _
    rw [discreteTopology_iff_isOpen_singleton_one]
    have h1 : ((Subtype.val : U → G) '' ({(1 : U)} : Set U)) = {(1 : G)} := by simp
    rw [← h1]
    exact U.isOpen.isOpenMap_subtype_val _ (isOpen_discrete _)
  · intro _
    infer_instance

/-- An open subgroup $U$ of a topological group $G$ is non-discrete if and only if $G$ is
non-discrete. -/
theorem not_discreteTopology_openSubgroup_iff (U : OpenSubgroup G) :
    ¬ DiscreteTopology U ↔ ¬ DiscreteTopology G :=
  not_iff_not.mpr (discreteTopology_openSubgroup_iff U)

end QuotientAndOpenSubgroup

end TopologicalGroup

namespace MeasureTheory

section PullbackNull

variable {G H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H]

/-- Let $\rho : G \to H$ be a continuous, open, surjective group homomorphism from a Borel
topological group $G$ with Haar measure $m_G$ onto a locally compact Hausdorff Borel topological
group $H$ with Haar measure $m_H$, and assume $\ker\rho$ is compact. For every compact subset
$K_H \subseteq H$ with $m_H(K_H) = 0$, its preimage $\rho^{-1}(K_H)$ satisfies
$m_G(\rho^{-1}(K_H)) = 0$. -/
theorem haar_preimage_eq_zero_of_isCompact_ker (ρ : G →* H) (hcont : Continuous ρ)
    (hopen : IsOpenMap ρ) (hsurj : Function.Surjective ρ) (hker : IsCompact (ρ.ker : Set G))
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {KH : Set H} (hKH : IsCompact KH) (hnull : mH KH = 0) :
    mG (ρ ⁻¹' KH) = 0 := by
  let ν : Measure H := Measure.map ρ mG
  have hleft : ν.IsMulLeftInvariant :=
    isMulLeftInvariant_map ρ.toMulHom hcont.measurable hsurj
  have hfin : IsFiniteMeasureOnCompacts ν :=
    ⟨fun C hC ↦ by
      rw [Measure.map_apply hcont.measurable hC.isClosed.measurableSet]
      exact (TopologicalGroup.isCompact_preimage_of_isCompact_ker ρ hcont hopen hsurj hker
        hC).measure_lt_top⟩
  have hsmul : ν KH = Measure.haarScalarFactor ν mH • mH KH :=
    Measure.measure_isMulInvariant_eq_smul_of_isCompact_closure ν mH
      (by simpa [hKH.isClosed.closure_eq] using hKH)
  rw [← Measure.map_apply hcont.measurable hKH.isClosed.measurableSet]
  simpa [ν, hnull] using hsmul

/-- Let $\rho : G \to H$ be a continuous, open, surjective group homomorphism from a Borel
topological group $G$ with Haar measure $m_G$ onto a locally compact Hausdorff Borel topological
group $H$ with Haar measure $m_H$, and assume $\ker\rho$ is compact. If $K_H \subseteq H$ is
compact and $m_H(K_H) = 0$, then $\rho^{-1}(K_H)$ is compact in $G$ and
$m_G(\rho^{-1}(K_H)) = 0$. -/
theorem isCompact_and_haar_preimage_eq_zero_of_isCompact_ker (ρ : G →* H) (hcont : Continuous ρ)
    (hopen : IsOpenMap ρ) (hsurj : Function.Surjective ρ) (hker : IsCompact (ρ.ker : Set G))
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {KH : Set H} (hKH : IsCompact KH) (hnull : mH KH = 0) :
    IsCompact (ρ ⁻¹' KH) ∧ mG (ρ ⁻¹' KH) = 0 :=
  ⟨TopologicalGroup.isCompact_preimage_of_isCompact_ker ρ hcont hopen hsurj hker hKH,
    haar_preimage_eq_zero_of_isCompact_ker ρ hcont hopen hsurj hker mG mH hKH hnull⟩

end PullbackNull

section OpenSubgroupTransfer

/-- Pulling a Haar measure $m$ on a Borel topological group $G$ back along the subtype inclusion of
an open subgroup $U \le G$ yields a Haar measure on $U$. -/
theorem isHaarMeasure_comap_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsHaarMeasure] (U : OpenSubgroup G) :
    (Measure.comap (Subtype.val : U → G) m).IsHaarMeasure :=
  Measure.IsHaarMeasure.comap (mH := inferInstance) m
    (f := SubgroupClass.subtype U) U.isOpen.isOpenEmbedding_subtypeVal

/-- Pushing a compact, pullback-null subset $K \subseteq U$ of an open subgroup $U \le G$ whose
difference set $KK^{-1}$ is a neighborhood of $1 \in U$ forward along `Subtype.val` produces a
compact, $m$-null subset $K_G \subseteq G$ whose difference set $K_G K_G^{-1}$ is a neighborhood
of $1 \in G$. -/
theorem isCompact_and_haar_image_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (m : Measure G) (U : OpenSubgroup G)
    {K : Set U} (hK : IsCompact K) (hnull : Measure.comap (Subtype.val : U → G) m K = 0)
    (hdiff : K * K⁻¹ ∈ 𝓝 (1 : U)) :
    IsCompact ((Subtype.val : U → G) '' K) ∧
      m ((Subtype.val : U → G) '' K) = 0 ∧
      ((Subtype.val : U → G) '' K) * ((Subtype.val : U → G) '' K)⁻¹ ∈ 𝓝 (1 : G) := by
  refine ⟨hK.image continuous_subtype_val, ?_, ?_⟩
  · exact (U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply m K).symm.trans hnull
  · have himg : (Subtype.val : U → G) '' (K * K⁻¹) ⊆
        ((Subtype.val : U → G) '' K) * ((Subtype.val : U → G) '' K)⁻¹ := by
      rintro _ ⟨z, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      have hy' : y⁻¹ ∈ K := Set.mem_inv.mp hy
      exact ⟨(x : G), Set.mem_image_of_mem _ hx, (y : G),
        Set.mem_inv.mpr ⟨y⁻¹, hy', map_inv (SubgroupClass.subtype U) y⟩,
        (map_mul (SubgroupClass.subtype U) x y).symm⟩
    have hnhds : (Subtype.val : U → G) '' (K * K⁻¹) ∈ 𝓝 ((1 : U) : G) :=
      U.isOpen.isOpenMap_subtype_val.image_mem_nhds hdiff
    rw [OneMemClass.coe_one] at hnhds
    exact Filter.mem_of_superset hnhds himg

/-- Variant of `isCompact_and_haar_image_openSubgroup` additionally tracking inclusion inside an
ambient set $O \subseteq G$ when $K \subseteq \mathrm{val}^{-1}(O)$. -/
theorem isCompact_and_haar_image_openSubgroup_subset {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (m : Measure G) (U : OpenSubgroup G)
    {O : Set G} {K : Set U} (hKO : K ⊆ (Subtype.val : U → G) ⁻¹' O) (hK : IsCompact K)
    (hnull : Measure.comap (Subtype.val : U → G) m K = 0) (hdiff : K * K⁻¹ ∈ 𝓝 (1 : U)) :
    (Subtype.val : U → G) '' K ⊆ O ∧
      IsCompact ((Subtype.val : U → G) '' K) ∧
      m ((Subtype.val : U → G) '' K) = 0 ∧
      ((Subtype.val : U → G) '' K) * ((Subtype.val : U → G) '' K)⁻¹ ∈ 𝓝 (1 : G) :=
  ⟨Set.image_subset_iff.mpr hKO, isCompact_and_haar_image_openSubgroup m U hK hnull hdiff⟩

end OpenSubgroupTransfer

section Benchmarks

/-- Non-vacuity benchmark on $\mathrm{Multiplicative}\,\mathbb{R} \times \mathrm{Circle}$:
the first projection onto $\mathrm{Multiplicative}\,\mathbb{R}$ has compact kernel isomorphic to
$\mathrm{Circle}$, so the preimage $\{1\} \times \mathrm{Circle}$ of $\{1\}$ is compact and
Haar-null with respect to every Haar measure on
$\mathrm{Multiplicative}\,\mathbb{R} \times \mathrm{Circle}$. -/
theorem isCompact_and_haar_preimage_singleton_fst_circle
    (m : Measure (Multiplicative ℝ × Circle)) [m.IsHaarMeasure] :
    IsCompact ((MonoidHom.fst (Multiplicative ℝ) Circle) ⁻¹' {(1 : Multiplicative ℝ)}) ∧
      m ((MonoidHom.fst (Multiplicative ℝ) Circle) ⁻¹' {(1 : Multiplicative ℝ)}) = 0 := by
  have hker : IsCompact
      ((MonoidHom.fst (Multiplicative ℝ) Circle).ker : Set (Multiplicative ℝ × Circle)) := by
    have hker_eq :
        ((MonoidHom.fst (Multiplicative ℝ) Circle).ker : Set (Multiplicative ℝ × Circle)) =
          ({(1 : Multiplicative ℝ)} : Set (Multiplicative ℝ)) ×ˢ (Set.univ : Set Circle) := by
      ext x
      exact ⟨fun hx ↦ ⟨hx, trivial⟩, fun hx ↦ hx.1⟩
    rw [hker_eq]
    exact isCompact_singleton.prod isCompact_univ
  let mR : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  have : mR.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
  have hmR1 : mR {(1 : Multiplicative ℝ)} = 0 :=
    measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ)
  exact isCompact_and_haar_preimage_eq_zero_of_isCompact_ker
    (MonoidHom.fst (Multiplicative ℝ) Circle) continuous_fst isOpenMap_fst Prod.fst_surjective
    hker m mR isCompact_singleton hmR1

/-- Concrete unconditional specialization of `isCompact_and_haar_preimage_singleton_fst_circle` to
the canonical Haar measure `Measure.haar` on
$\mathrm{Multiplicative}\,\mathbb{R} \times \mathrm{Circle}$. -/
theorem isCompact_and_haar_preimage_singleton_fst_circle_haar :
    IsCompact ((MonoidHom.fst (Multiplicative ℝ) Circle) ⁻¹' {(1 : Multiplicative ℝ)}) ∧
      (Measure.haar : Measure (Multiplicative ℝ × Circle))
        ((MonoidHom.fst (Multiplicative ℝ) Circle) ⁻¹' {(1 : Multiplicative ℝ)}) = 0 :=
  isCompact_and_haar_preimage_singleton_fst_circle Measure.haar

/-- Sharpness benchmark: the kernel $\{1\} \times \mathrm{Multiplicative}\,\mathbb{R}$ of the first
projection on $\mathrm{Multiplicative}\,\mathbb{R} \times \mathrm{Multiplicative}\,\mathbb{R}$ is
not compact. -/
theorem not_isCompact_ker_fst_multiplicative_real :
    ¬ IsCompact ((MonoidHom.fst (Multiplicative ℝ) (Multiplicative ℝ)).ker :
        Set (Multiplicative ℝ × Multiplicative ℝ)) := by
  intro hcomp
  have himg : IsCompact (Prod.snd ''
      ((MonoidHom.fst (Multiplicative ℝ) (Multiplicative ℝ)).ker :
        Set (Multiplicative ℝ × Multiplicative ℝ))) :=
    hcomp.image continuous_snd
  have huniv : Prod.snd ''
      ((MonoidHom.fst (Multiplicative ℝ) (Multiplicative ℝ)).ker :
        Set (Multiplicative ℝ × Multiplicative ℝ)) =
      (Set.univ : Set (Multiplicative ℝ)) := by
    ext y
    exact ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ⟨(1, y), rfl, rfl⟩⟩
  rw [huniv] at himg
  have hR : IsCompact (Set.univ : Set ℝ) := by
    simpa [Set.image_univ] using himg.image continuous_toAdd
  exact (not_compactSpace_iff.mpr inferInstance) (isCompact_univ_iff.mp hR)

/-- Sharpness benchmark: omitting the compact-kernel hypothesis `IsCompact (ρ.ker : Set G)` allows
the preimage of the compact Haar-null singleton
$\{1\} \subseteq \mathrm{Multiplicative}\,\mathbb{R}$ under
`MonoidHom.fst (Multiplicative ℝ) (Multiplicative ℝ)` to fail to be compact, even though the
projection is continuous, open, and surjective. -/
theorem not_isCompact_preimage_singleton_fst_multiplicative_real :
    ¬ IsCompact ((MonoidHom.fst (Multiplicative ℝ) (Multiplicative ℝ)) ⁻¹'
        {(1 : Multiplicative ℝ)}) := by
  have heq :
      (MonoidHom.fst (Multiplicative ℝ) (Multiplicative ℝ)) ⁻¹' {(1 : Multiplicative ℝ)} =
        ((MonoidHom.fst (Multiplicative ℝ) (Multiplicative ℝ)).ker :
          Set (Multiplicative ℝ × Multiplicative ℝ)) := by
    ext x
    rfl
  rw [heq]
  exact not_isCompact_ker_fst_multiplicative_real

end Benchmarks

end MeasureTheory
