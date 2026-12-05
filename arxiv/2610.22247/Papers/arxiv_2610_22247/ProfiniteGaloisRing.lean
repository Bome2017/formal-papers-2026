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

public import Papers.arxiv_2610_22247.InverseLimits
public import Papers.arxiv_2610_22247.ProfiniteNormalBijection

import TauCeti.GroupTheory.QuotientGroup.Map

/-!
# Profinite Completely Normal Basis Bijections and Extension Theorem

This module formalizes the completely normal basis bijection
(`\label{prop:coherent-Lenstra-galois}`, lines 1070--1146) and the cardinal-bounded extension
theorem (`\label{thm:profinite-galois}`, lines 1159--1190) from Section 4 of Patrik
Lundstr\"om's paper *"An infinite completely normal
basis theorem"* (`arXiv:2610.22247v2`, 2026-11-20).

## Main declarations

* `Papers.arxiv_2610_22247.traceCoherentCompletelyNormalEquiv`,
  `Papers.arxiv_2610_22247.traceCoherentCompletelyNormalEquiv_apply_charFn`,
  `Papers.arxiv_2610_22247.eq_traceCoherentCompletelyNormalEquiv_of_apply_charFn`,
  `Papers.arxiv_2610_22247.traceCoherentCompletelyNormalContinuousEquiv`,
  `Papers.arxiv_2610_22247.traceCoherentCompletelyNormalContinuousEquiv_apply_charFn`,
  `Papers.arxiv_2610_22247.eq_traceCoherentCompletelyNormalContinuousEquiv_of_apply_charFn`:
  natural bijections between trace-coherent families of completely normal basis generators and
  `G`-equivariant `R`-linear isomorphisms `LocallyConstant G R ≃ₗ[R] S` (and
  `@ContinuousMap G R _ ⊥ ≃ₗ[R] S`) whose induced maps on every open subgroup `H ≤ G` are
  bijective, together with uniqueness characterization on characteristic functions.
* `Papers.arxiv_2610_22247.exists_traceCoherent_completelyNormal_extension`,
  `Papers.arxiv_2610_22247.exists_traceCoherent_completelyNormal_extension_of_mk_lt`:
  extension of directed trace-coherent families of completely normal basis generators under
  `|U| ≤ |K|` and `|J| < |K|` over an infinite field `K`.

## Source correspondence

Specification file:
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`
(`arXiv:2610.22247v2`):

* `\label{prop:coherent-Lenstra-galois}` (lines 1070--1146):
  `traceCoherentCompletelyNormalEquiv`, `traceCoherentCompletelyNormalContinuousEquiv`.
* `\label{thm:profinite-galois}` (lines 1159--1190):
  `exists_traceCoherent_completelyNormal_extension`,
  `exists_traceCoherent_completelyNormal_extension_of_mk_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_22247

open Set
open scoped Cardinal Papers.arxiv_2610_22247 TensorProduct

/-! ### 1. Bijections with Trace-Coherent Completely Normal Families -/

section CompletelyNormalBijection

/-- Inflation of a function on `(H / N : Subgroup (G ⧸ N))` to a locally constant function on `H`
when `N : OpenNormalSubgroup G` satisfies `N ≤ H`. -/
private def openSubgroupInflate {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : OpenSubgroup G) (N : OpenNormalSubgroup G) (M : Type*) :
    (H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup) → M) → LocallyConstant H M := fun f₀ ↦
  { toFun := fun h ↦ f₀ ⟨QuotientGroup.mk (h : G), Subgroup.mem_map_of_mem _ h.2⟩
    isLocallyConstant := (IsLocallyConstant.of_discrete f₀).comp_continuous
      (Continuous.subtype_mk
        ((QuotientGroup.continuous_mk (N := N.toSubgroup)).comp continuous_subtype_val) _) }

@[simp]
private theorem openSubgroupInflate_apply {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : OpenSubgroup G) (N : OpenNormalSubgroup G) {M : Type*}
    (f₀ : H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup) → M) (h : H) :
    openSubgroupInflate H N M f₀ h =
      f₀ ⟨QuotientGroup.mk (h : G), Subgroup.mem_map_of_mem _ h.2⟩ := by
  rfl

/-- Finite-level restriction characterization
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1121--1131): for an open
subgroup `H ≤ G` and `N : OpenNormalSubgroup G` with `N ≤ H`, restricting `φ^H` to `N`-fixed
functions identifies it with the `(H / N)`-normal-basis evaluation map `(H / N → S^H) → S^N` at
`x_N`. -/
private theorem inducedOpenSubgroupMap_eq_levelEval_on_subgroup {G R S : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S] (φ : LocallyConstant G R →ₗ[R] S)
    (hφ : ∀ (σ : G) (f : LocallyConstant G R), φ (leftTranslate σ f) = σ • φ f)
    (H : OpenSubgroup G) (N : OpenNormalSubgroup G) (hNH : N.toSubgroup ≤ H.toSubgroup)
    (f₀ : H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup) →
      FixedPoints.subalgebra R S H.toSubgroup) :
    let Q_HN : Subgroup (G ⧸ N.toSubgroup) := H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup)
    let _ : Fintype Q_HN := Fintype.ofFinite Q_HN
    inducedOpenSubgroupMap R S φ H
        (openSubgroupInflate H N (FixedPoints.subalgebra R S H.toSubgroup) f₀) =
      ∑ q : Q_HN, (f₀ q : S) *
        (Quotient.out (q : G ⧸ N.toSubgroup) • φ (LocallyConstant.charFn R N.isClopen)) := by
  classical
  intro Q_HN _
  let g := openSubgroupInflate H N (FixedPoints.subalgebra R S H.toSubgroup) f₀
  let cosetSet (q : Q_HN) : Set H :=
    {h : H | (QuotientGroup.mk (h : G) : G ⧸ N.toSubgroup) = (q : G ⧸ N.toSubgroup)}
  have hcoset_clopen (q : Q_HN) : IsClopen (cosetSet q) := by
    have hcont : Continuous fun h : H ↦ (QuotientGroup.mk (h : G) : G ⧸ N.toSubgroup) :=
      (QuotientGroup.continuous_mk (N := N.toSubgroup)).comp continuous_subtype_val
    exact (isClopen_discrete ({(q : G ⧸ N.toSubgroup)} : Set (G ⧸ N.toSubgroup))).preimage hcont
  have hg_decomp : g = ∑ q : Q_HN,
      tensorLocallyConstantEquiv R S H
        (f₀ q ⊗ₜ[R] LocallyConstant.charFn R (hcoset_clopen q)) := by
    refine LocallyConstant.ext fun h ↦ ?_
    change g h = LocallyConstant.evalₗ (FixedPoints.subalgebra R S H.toSubgroup) h
      (∑ q : Q_HN, tensorLocallyConstantEquiv R S H
        (f₀ q ⊗ₜ[R] LocallyConstant.charFn R (hcoset_clopen q)))
    rw [map_sum]
    let qh : Q_HN := ⟨QuotientGroup.mk (h : G), Subgroup.mem_map_of_mem _ h.2⟩
    rw [Finset.sum_eq_single qh]
    · rw [LocallyConstant.evalₗ_apply, tensorLocallyConstantEquiv_tmul_apply,
        LocallyConstant.coe_charFn, Set.indicator_of_mem (show h ∈ cosetSet qh from rfl),
        Pi.one_apply, one_smul]
      rfl
    · intro q _ hne
      have hnot : h ∉ cosetSet q := fun hm ↦ hne (Subtype.ext hm.symm)
      rw [LocallyConstant.evalₗ_apply, tensorLocallyConstantEquiv_tmul_apply,
        LocallyConstant.coe_charFn, Set.indicator_of_notMem hnot, zero_smul]
    · intro hnot; exact (hnot (Finset.mem_univ qh)).elim
  have hext (q : Q_HN) :
      extendByZero H (LocallyConstant.charFn R (hcoset_clopen q)) =
        leftTranslate (Quotient.out (q : G ⧸ N.toSubgroup))
          (LocallyConstant.charFn R N.isClopen) := by
    ext x
    rw [leftTranslate_apply, LocallyConstant.coe_charFn]
    have houtH : Quotient.out (q : G ⧸ N.toSubgroup) ∈ H := by
      obtain ⟨h₀, hh₀, hqh₀⟩ := q.2
      have hmk : QuotientGroup.mk (s := N.toSubgroup) (Quotient.out (q : G ⧸ N.toSubgroup)) =
          QuotientGroup.mk h₀ := (QuotientGroup.out_eq' (q : G ⧸ N.toSubgroup)).trans hqh₀.symm
      have hmem : h₀⁻¹ * Quotient.out (q : G ⧸ N.toSubgroup) ∈ N :=
        QuotientGroup.eq.mp hmk.symm
      simpa [mul_assoc] using H.mul_mem hh₀ (hNH hmem)
    by_cases hxH : x ∈ H
    · rw [extendByZero_apply_of_mem H _ hxH, LocallyConstant.coe_charFn]
      have hiff : ⟨x, hxH⟩ ∈ cosetSet q ↔
          (Quotient.out (q : G ⧸ N.toSubgroup))⁻¹ * x ∈ N := by
        change (QuotientGroup.mk x : G ⧸ N.toSubgroup) = (q : G ⧸ N.toSubgroup) ↔ _
        nth_rw 1 [← QuotientGroup.out_eq' (q : G ⧸ N.toSubgroup)]
        rw [eq_comm]
        exact QuotientGroup.eq
      by_cases hmem : ⟨x, hxH⟩ ∈ cosetSet q
      · rw [Set.indicator_of_mem hmem, Pi.one_apply,
          Set.indicator_of_mem (s := (N.toOpenSubgroup : Set G)) (hiff.mp hmem), Pi.one_apply]
      · rw [Set.indicator_of_notMem hmem,
          Set.indicator_of_notMem (s := (N.toOpenSubgroup : Set G)) (mt hiff.mpr hmem)]
    · rw [extendByZero_apply_of_notMem H _ hxH]
      have hnot : (Quotient.out (q : G ⧸ N.toSubgroup))⁻¹ * x ∉ N := fun hm ↦
        hxH (by simpa [mul_assoc] using H.mul_mem houtH (hNH hm))
      rw [Set.indicator_of_notMem (s := (N.toOpenSubgroup : Set G)) hnot]
  change inducedOpenSubgroupMap R S φ H g = _
  rw [hg_decomp, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [inducedOpenSubgroupMap_tensorLocallyConstantEquiv_tmul, hext q, hφ]

private theorem completelyNormal_iff_bijective_inducedOpenSubgroupMap {G R S : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsProfiniteGaloisExtension G R S]
    (x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup)
    (hcoh : IsTraceCoherent R S x)
    (hnb : ∀ N : OpenNormalSubgroup G,
      x N ∈ normalBasisSet (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup)) :
    (∀ N : OpenNormalSubgroup G,
        x N ∈ completelyNormalBasisSet (G ⧸ N.toSubgroup) R
          (FixedPoints.subalgebra R S N.toSubgroup)) ↔
      ∀ H : OpenSubgroup G,
        Function.Bijective
          (inducedOpenSubgroupMap R S
            (traceCoherentNormalEquiv G R S ⟨x, hcoh, hnb⟩).1.toLinearMap H) := by
  classical
  let φ := traceCoherentNormalEquiv G R S ⟨x, hcoh, hnb⟩
  have hchar (N : OpenNormalSubgroup G) :
      φ.1.toLinearMap (LocallyConstant.charFn R N.isClopen) = (x N : S) :=
    traceCoherentNormalEquiv_apply_charFn ⟨x, hcoh, hnb⟩ N
  have hlevel_equiv (H : OpenSubgroup G) (N : OpenNormalSubgroup G)
      (hNH : N.toSubgroup ≤ H.toSubgroup) :
      let Q_HN : Subgroup (G ⧸ N.toSubgroup) := H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup)
      let _ : Fintype Q_HN := Fintype.ofFinite Q_HN
      let eSH : FixedPoints.subalgebra R (FixedPoints.subalgebra R S N.toSubgroup) Q_HN ≃+*
          FixedPoints.subalgebra R S H.toSubgroup :=
        { toFun := fun z ↦ ⟨z.1.1, fun h ↦
            congrArg Subtype.val (z.2 ⟨QuotientGroup.mk h.1, Subgroup.mem_map_of_mem _ h.2⟩)⟩
          invFun := fun z ↦ ⟨⟨z.1, fun n ↦ z.2 ⟨n.1, hNH n.2⟩⟩, fun q ↦ Subtype.ext <| by
            obtain ⟨h, hh, hq⟩ := q.2
            change ((q : G ⧸ N.toSubgroup) •
              (⟨z.1, _⟩ : FixedPoints.subalgebra R S N.toSubgroup)).1 = z.1
            rw [← hq]; exact z.2 ⟨h, hh⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      (∀ f₀ : Q_HN → FixedPoints.subalgebra R S H.toSubgroup,
          inducedOpenSubgroupMap R S φ.1.toLinearMap H
              (openSubgroupInflate H N (FixedPoints.subalgebra R S H.toSubgroup) f₀) =
            (Algebra.groupFunEval Q_HN
              (FixedPoints.subalgebra R (FixedPoints.subalgebra R S N.toSubgroup) Q_HN)
              (FixedPoints.subalgebra R S N.toSubgroup) (x N) (fun q ↦ eSH.symm (f₀ q)) : S)) ∧
        (Algebra.IsNormalBasisGenerator Q_HN
            (FixedPoints.subalgebra R (FixedPoints.subalgebra R S N.toSubgroup) Q_HN)
            (FixedPoints.subalgebra R S N.toSubgroup) (x N) ↔
          Function.Injective (fun f₀ ↦
              inducedOpenSubgroupMap R S φ.1.toLinearMap H
                (openSubgroupInflate H N (FixedPoints.subalgebra R S H.toSubgroup) f₀)) ∧
            Set.range (fun f₀ ↦
                inducedOpenSubgroupMap R S φ.1.toLinearMap H
                  (openSubgroupInflate H N (FixedPoints.subalgebra R S H.toSubgroup) f₀)) =
              (FixedPoints.subalgebra R S N.toSubgroup : Set S)) := by
    intro Q_HN _ eSH
    have hform (f₀ : Q_HN → FixedPoints.subalgebra R S H.toSubgroup) :
        inducedOpenSubgroupMap R S φ.1.toLinearMap H
            (openSubgroupInflate H N (FixedPoints.subalgebra R S H.toSubgroup) f₀) =
          (Algebra.groupFunEval Q_HN
            (FixedPoints.subalgebra R (FixedPoints.subalgebra R S N.toSubgroup) Q_HN)
            (FixedPoints.subalgebra R S N.toSubgroup) (x N) (fun q ↦ eSH.symm (f₀ q)) : S) := by
      rw [inducedOpenSubgroupMap_eq_levelEval_on_subgroup φ.1.toLinearMap φ.2 H N hNH f₀,
        Algebra.groupFunEval_apply,
        show ∀ z : FixedPoints.subalgebra R S N.toSubgroup,
          (z : S) = (FixedPoints.subalgebra R S N.toSubgroup).val z from fun _ ↦ rfl,
        map_sum (FixedPoints.subalgebra R S N.toSubgroup).val]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hchar N]
      change (f₀ q : S) * (Quotient.out (q : G ⧸ N.toSubgroup) • (x N : S)) =
        (f₀ q : S) * ((q : G ⧸ N.toSubgroup) • x N : FixedPoints.subalgebra R S N.toSubgroup).1
      nth_rw 2 [← QuotientGroup.out_eq' (q : G ⧸ N.toSubgroup)]
      rfl
    refine ⟨hform, ?_⟩
    rw [Algebra.isNormalBasisGenerator_iff_bijective_groupFunEval]
    let eFun : (Q_HN → FixedPoints.subalgebra R S H.toSubgroup) ≃
        (Q_HN → FixedPoints.subalgebra R (FixedPoints.subalgebra R S N.toSubgroup) Q_HN) :=
      Equiv.arrowCongr (Equiv.refl Q_HN) eSH.symm.toEquiv
    have hcomp : (fun f₀ ↦
          inducedOpenSubgroupMap R S φ.1.toLinearMap H
            (openSubgroupInflate H N (FixedPoints.subalgebra R S H.toSubgroup) f₀)) =
        (Subtype.val : FixedPoints.subalgebra R S N.toSubgroup → S) ∘
          Algebra.groupFunEval Q_HN
            (FixedPoints.subalgebra R (FixedPoints.subalgebra R S N.toSubgroup) Q_HN)
            (FixedPoints.subalgebra R S N.toSubgroup) (x N) ∘ eFun :=
      funext hform
    rw [hcomp]
    constructor
    · intro hbij
      refine ⟨Subtype.val_injective.comp (hbij.1.comp eFun.injective), ?_⟩
      rw [Set.range_comp, Set.range_comp, eFun.range_eq_univ, Set.image_univ,
        hbij.2.range_eq, Set.image_univ, Subtype.range_coe]
    · rintro ⟨hinj, hrange⟩
      refine ⟨fun a b hab ↦ eFun.symm.injective (hinj <| by
          simp only [Function.comp_apply, Equiv.apply_symm_apply]
          exact congrArg Subtype.val hab), fun y ↦ ?_⟩
      have hy : (y : S) ∈ Set.range ((Subtype.val : FixedPoints.subalgebra R S N.toSubgroup → S) ∘
          Algebra.groupFunEval Q_HN
            (FixedPoints.subalgebra R (FixedPoints.subalgebra R S N.toSubgroup) Q_HN)
            (FixedPoints.subalgebra R S N.toSubgroup) (x N) ∘ eFun) := by
        rw [hrange]; exact y.2
      obtain ⟨f₀, hf₀⟩ := hy
      exact ⟨eFun f₀, Subtype.ext hf₀⟩
  constructor
  · intro hcn H
    obtain ⟨N₀, hN₀H⟩ := exists_openNormalSubgroup_le_openSubgroup H
    have hinv_H (g : LocallyConstant H (FixedPoints.subalgebra R S H.toSubgroup)) :
        ∃ (N : OpenNormalSubgroup G) (hNH : N.toSubgroup ≤ H.toSubgroup)
          (f₀ : H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup) →
            FixedPoints.subalgebra R S H.toSubgroup),
          g = openSubgroupInflate H N (FixedPoints.subalgebra R S H.toSubgroup) f₀ := by
      let _ : CompactSpace H := isCompact_iff_compactSpace.mp H.isClosed.isCompact
      obtain ⟨K, hKright, _⟩ := exists_openNormalSubgroup_invariant_locallyConstant g
      have hKopen : IsOpen (((↑) : H → G) '' (K : Set H)) :=
        H.isOpen.isOpenMap_subtype_val _ K.isOpen
      let KH : OpenSubgroup G := ⟨K.toSubgroup.map H.toSubgroup.subtype, hKopen⟩
      obtain ⟨N, hNKH⟩ := exists_openNormalSubgroup_le_openSubgroup KH
      have hNH : N.toSubgroup ≤ H.toSubgroup := fun n hn ↦ by
        obtain ⟨k, _, rfl⟩ := hNKH hn; exact k.2
      let f₀ : H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup) →
          FixedPoints.subalgebra R S H.toSubgroup := fun q ↦
        g ⟨Quotient.out (q : G ⧸ N.toSubgroup), by
          obtain ⟨h, hh, hqh⟩ := q.2
          have hmk : QuotientGroup.mk (s := N.toSubgroup) (Quotient.out (q : G ⧸ N.toSubgroup)) =
              QuotientGroup.mk h := (QuotientGroup.out_eq' _).trans hqh.symm
          simpa [mul_assoc] using H.mul_mem hh (hNH (QuotientGroup.eq.mp hmk.symm))⟩
      refine ⟨N, hNH, f₀, LocallyConstant.ext fun h ↦ ?_⟩
      rw [openSubgroupInflate_apply]
      let q : H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup) :=
        ⟨QuotientGroup.mk (h : G), Subgroup.mem_map_of_mem _ h.2⟩
      have hdiff : (Quotient.out (q : G ⧸ N.toSubgroup))⁻¹ * (h : G) ∈ N :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' (q : G ⧸ N.toSubgroup))
      obtain ⟨k, hkK, hk_eq⟩ := hNKH hdiff
      have hk_val : (k : G) = (Quotient.out (q : G ⧸ N.toSubgroup))⁻¹ * (h : G) := hk_eq
      have hheq : h = ⟨Quotient.out (q : G ⧸ N.toSubgroup), by
            obtain ⟨h₀, hh₀, hqh₀⟩ := q.2
            have hmk : QuotientGroup.mk (s := N.toSubgroup) (Quotient.out (q : G ⧸ N.toSubgroup)) =
                QuotientGroup.mk h₀ := (QuotientGroup.out_eq' _).trans hqh₀.symm
            simpa [mul_assoc] using H.mul_mem hh₀ (hNH (QuotientGroup.eq.mp hmk.symm))⟩ * k :=
        Subtype.ext (by
          change (h : G) = Quotient.out (q : G ⧸ N.toSubgroup) * (k : G)
          rw [hk_val, mul_inv_cancel_left])
      nth_rw 1 [hheq]
      exact hKright _ ⟨k, hkK⟩
    refine ⟨fun g₁ g₂ h12 ↦ ?_, fun s ↦ ?_⟩
    · obtain ⟨N₁, hN₁H, f₁, hf₁⟩ := hinv_H g₁
      obtain ⟨N₂, hN₂H, f₂, hf₂⟩ := hinv_H g₂
      let N : OpenNormalSubgroup G := N₁ ⊓ N₂
      have hNH : N.toSubgroup ≤ H.toSubgroup :=
        (show N.toSubgroup ≤ N₁.toSubgroup from (inf_le_left : N ≤ N₁)).trans hN₁H
      have hle₁ : N.toSubgroup ≤ N₁.toSubgroup := (inf_le_left : N ≤ N₁)
      have hle₂ : N.toSubgroup ≤ N₂.toSubgroup := (inf_le_right : N ≤ N₂)
      let f₁' : H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup) →
          FixedPoints.subalgebra R S H.toSubgroup := fun q ↦
        f₁ ⟨TauCeti.QuotientGroup.mapOfLE hle₁ q.1, by
          obtain ⟨h, hh, hq⟩ := q.2
          refine ⟨h, hh, ?_⟩
          rw [← hq, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
            TauCeti.QuotientGroup.mapOfLE_mk]⟩
      let f₂' : H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup) →
          FixedPoints.subalgebra R S H.toSubgroup := fun q ↦
        f₂ ⟨TauCeti.QuotientGroup.mapOfLE hle₂ q.1, by
          obtain ⟨h, hh, hq⟩ := q.2
          refine ⟨h, hh, ?_⟩
          rw [← hq, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
            TauCeti.QuotientGroup.mapOfLE_mk]⟩
      have hg₁ : g₁ = openSubgroupInflate H N (FixedPoints.subalgebra R S H.toSubgroup) f₁' := by
        refine LocallyConstant.ext fun h ↦ ?_
        rw [hf₁, openSubgroupInflate_apply, openSubgroupInflate_apply]
        dsimp only [f₁']
        congr 1
        exact Subtype.ext (TauCeti.QuotientGroup.mapOfLE_mk hle₁ (h : G)).symm
      have hg₂ : g₂ = openSubgroupInflate H N (FixedPoints.subalgebra R S H.toSubgroup) f₂' := by
        refine LocallyConstant.ext fun h ↦ ?_
        rw [hf₂, openSubgroupInflate_apply, openSubgroupInflate_apply]
        dsimp only [f₂']
        congr 1
        exact Subtype.ext (TauCeti.QuotientGroup.mapOfLE_mk hle₂ (h : G)).symm
      have hnb_N := isCompletelyNormalBasisGenerator_iff.mp
        (mem_completelyNormalBasisSet_iff.mp (hcn N))
        (H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup))
      have hinj := ((hlevel_equiv H N hNH).2.mp hnb_N).1
      have hf12 : f₁' = f₂' := hinj (by
        change inducedOpenSubgroupMap R S φ.1.toLinearMap H
            (openSubgroupInflate H N (FixedPoints.subalgebra R S H.toSubgroup) f₁') =
          inducedOpenSubgroupMap R S φ.1.toLinearMap H
            (openSubgroupInflate H N (FixedPoints.subalgebra R S H.toSubgroup) f₂')
        rwa [← hg₁, ← hg₂])
      rw [hg₁, hg₂, hf12]
    · obtain ⟨N₁, hsN₁⟩ := exists_openNormalSubgroup_fixing G R s
      let N : OpenNormalSubgroup G := N₁ ⊓ N₀
      have hNH : N.toSubgroup ≤ H.toSubgroup :=
        (show N.toSubgroup ≤ N₀.toSubgroup from (inf_le_right : N ≤ N₀)).trans hN₀H
      have hsN : s ∈ (FixedPoints.subalgebra R S N.toSubgroup : Set S) :=
        fun n ↦ hsN₁ ⟨n.1, (inf_le_left : N ≤ N₁) n.2⟩
      have hnb_N := isCompletelyNormalBasisGenerator_iff.mp
        (mem_completelyNormalBasisSet_iff.mp (hcn N))
        (H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup))
      have hrange := ((hlevel_equiv H N hNH).2.mp hnb_N).2
      have hmem := hrange.symm ▸ hsN
      obtain ⟨f₀, hf₀⟩ := hmem
      exact ⟨_, hf₀⟩
  · intro hbij N
    rw [mem_completelyNormalBasisSet_iff, isCompletelyNormalBasisGenerator_iff]
    intro Q
    let Hsub : Subgroup G := Q.comap (QuotientGroup.mk' N.toSubgroup)
    have hNH : N.toSubgroup ≤ Hsub :=
      QuotientGroup.ker_mk' N.toSubgroup ▸ Subgroup.ker_le_comap (QuotientGroup.mk' N.toSubgroup) Q
    have hHopen : IsOpen (Hsub : Set G) := Subgroup.isOpen_mono hNH N.isOpen
    let H : OpenSubgroup G := ⟨Hsub, hHopen⟩
    have hQeq : H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup) = Q := by
      ext q
      simp only [H, Hsub, Subgroup.mem_map, Subgroup.mem_comap, QuotientGroup.mk'_apply]
      exact ⟨fun ⟨_, hg, hq⟩ ↦ hq ▸ hg, fun hq ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨g, hq, rfl⟩⟩
    rw [← hQeq]
    refine (hlevel_equiv H N hNH).2.mpr ⟨fun f₁ f₂ h12 ↦ ?_, ?_⟩
    · have h12' := (hbij H).1 h12
      funext q
      obtain ⟨h, hh, hq⟩ := q.2
      have hval := DFunLike.congr_fun h12' ⟨h, hh⟩
      have hq_sub : (⟨QuotientGroup.mk (h : G), Subgroup.mem_map_of_mem _ hh⟩ :
          H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup)) = q := Subtype.ext hq
      simpa [← hq_sub] using hval
    · ext s
      constructor
      · rintro ⟨f₀, rfl⟩
        dsimp only
        rw [(hlevel_equiv H N hNH).1 f₀]
        exact Subtype.prop _
      · intro hsN
        obtain ⟨g, hg⟩ := (hbij H).2 s
        have hg_inv : ∀ n : N.toSubgroup,
            leftTranslate (⟨n.1, hNH n.2⟩ : H) g = g := fun n ↦ (hbij H).1 <| by
          rw [inducedOpenSubgroupMap_leftTranslate R S φ.1.toLinearMap φ.2 H ⟨n.1, hNH n.2⟩ g,
            hg]
          exact hsN n
        let f₀ : H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup) →
            FixedPoints.subalgebra R S H.toSubgroup := fun q ↦
          g ⟨Quotient.out (q : G ⧸ N.toSubgroup), by
            obtain ⟨h, hh, hqh⟩ := q.2
            have hmk : QuotientGroup.mk (s := N.toSubgroup) (Quotient.out (q : G ⧸ N.toSubgroup)) =
                QuotientGroup.mk h := (QuotientGroup.out_eq' _).trans hqh.symm
            simpa [mul_assoc] using H.mul_mem hh (hNH (QuotientGroup.eq.mp hmk.symm))⟩
        refine ⟨f₀, ?_⟩
        have hg_eq : g = openSubgroupInflate H N (FixedPoints.subalgebra R S H.toSubgroup) f₀ := by
          ext h
          rw [openSubgroupInflate_apply]
          let q : H.toSubgroup.map (QuotientGroup.mk' N.toSubgroup) :=
            ⟨QuotientGroup.mk (h : G), Subgroup.mem_map_of_mem _ h.2⟩
          have hdiff : (h : G) * (Quotient.out (q : G ⧸ N.toSubgroup))⁻¹ ∈ N := by
            have h1 : (Quotient.out (q : G ⧸ N.toSubgroup))⁻¹ * (h : G) ∈ N.toSubgroup :=
              QuotientGroup.eq.mp (QuotientGroup.out_eq' (q : G ⧸ N.toSubgroup))
            have h2 : (Quotient.out (q : G ⧸ N.toSubgroup)) *
                ((Quotient.out (q : G ⧸ N.toSubgroup))⁻¹ * (h : G)) *
                (Quotient.out (q : G ⧸ N.toSubgroup))⁻¹ ∈ N.toSubgroup :=
              N.isNormal'.conj_mem _ h1 (Quotient.out (q : G ⧸ N.toSubgroup))
            have h3 : (h : G) * (Quotient.out (q : G ⧸ N.toSubgroup))⁻¹ ∈ N.toSubgroup := by
              simpa [mul_assoc] using h2
            exact h3
          have hstep := DFunLike.congr_fun (hg_inv ⟨_, hdiff⟩) h
          have hmul : ((⟨(h : G) * (Quotient.out (q : G ⧸ N.toSubgroup))⁻¹,
              hNH hdiff⟩ : H)⁻¹ * h : H) =
              ⟨Quotient.out (q : G ⧸ N.toSubgroup), by
                obtain ⟨h₀, hh₀, hqh₀⟩ := q.2
                have hmk : QuotientGroup.mk (s := N.toSubgroup)
                    (Quotient.out (q : G ⧸ N.toSubgroup)) = QuotientGroup.mk h₀ :=
                  (QuotientGroup.out_eq' _).trans hqh₀.symm
                simpa [mul_assoc] using H.mul_mem hh₀ (hNH (QuotientGroup.eq.mp hmk.symm))⟩ :=
            Subtype.ext (by simp [mul_assoc])
          simpa [leftTranslate_apply, hmul, f₀, q] using hstep.symm
        dsimp only
        rw [← hg_eq, hg]

/-- Proposition (`\label{prop:coherent-Lenstra-galois}`,
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1070--1146): Natural bijection
between trace-coherent families `(x_N)_{N ∈ U}` of completely normal basis generators and
`G`-equivariant `R`-linear isomorphisms `φ : LocallyConstant G R ≃ₗ[R] S` such that
`inducedOpenSubgroupMap R S φ.toLinearMap H` is bijective for every open subgroup `H ≤ G`,
characterized by `(x_N : S) = φ (LocallyConstant.charFn R N.isClopen)`. -/
noncomputable def traceCoherentCompletelyNormalEquiv (G R S : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [hG : IsProfiniteGaloisExtension G R S] :
    {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup //
      IsTraceCoherent R S x ∧
        ∀ N : OpenNormalSubgroup G,
          x N ∈ completelyNormalBasisSet (G ⧸ N.toSubgroup) R
            (FixedPoints.subalgebra R S N.toSubgroup)} ≃
      {φ : LocallyConstant G R ≃ₗ[R] S //
        (∀ (σ : G) (f : LocallyConstant G R), φ (leftTranslate σ f) = σ • φ f) ∧
          ∀ H : OpenSubgroup G,
            Function.Bijective (inducedOpenSubgroupMap R S φ.toLinearMap H)} where
  toFun x :=
    have hnb : ∀ N : OpenNormalSubgroup G,
        x.1 N ∈ normalBasisSet (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup) :=
      fun N ↦ by
        obtain ⟨hfaith, hinv, -⟩ :=
          TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp (hG.torsor_fixedPoints N)
        exact completelyNormalBasisSet_subset_normalBasisSet _ _ _ (x.2.2 N)
    ⟨(traceCoherentNormalEquiv G R S ⟨x.1, x.2.1, hnb⟩).1,
      (traceCoherentNormalEquiv G R S ⟨x.1, x.2.1, hnb⟩).2,
      (completelyNormal_iff_bijective_inducedOpenSubgroupMap x.1 x.2.1 hnb).mp x.2.2⟩
  invFun φ :=
    let x := (traceCoherentNormalEquiv G R S).symm ⟨φ.1, φ.2.1⟩
    ⟨x.1, x.2.1,
      (completelyNormal_iff_bijective_inducedOpenSubgroupMap x.1 x.2.1 x.2.2).mpr (by
        have hEq : traceCoherentNormalEquiv G R S x = ⟨φ.1, φ.2.1⟩ :=
          (traceCoherentNormalEquiv G R S).apply_symm_apply ⟨φ.1, φ.2.1⟩
        intro H
        have hEq1 : (traceCoherentNormalEquiv G R S x).1 = φ.1 := congrArg Subtype.val hEq
        simpa only [hEq1] using φ.2.2 H)⟩
  left_inv x := Subtype.ext <| funext fun N ↦ Subtype.ext <|
    (coe_traceCoherentNormalEquiv_symm_apply _ N).trans
      (traceCoherentNormalEquiv_apply_charFn _ N)
  right_inv φ := Subtype.ext <| by
    dsimp only
    exact congrArg Subtype.val
      ((traceCoherentNormalEquiv G R S).apply_symm_apply ⟨φ.1, φ.2.1⟩)

@[simp]
theorem traceCoherentCompletelyNormalEquiv_apply_charFn {G R S : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsProfiniteGaloisExtension G R S]
    (x : {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup //
      IsTraceCoherent R S x ∧
        ∀ N : OpenNormalSubgroup G,
          x N ∈ completelyNormalBasisSet (G ⧸ N.toSubgroup) R
            (FixedPoints.subalgebra R S N.toSubgroup)})
    (N : OpenNormalSubgroup G) :
    (traceCoherentCompletelyNormalEquiv G R S x).1 (LocallyConstant.charFn R N.isClopen) =
      (x.1 N : S) :=
  traceCoherentNormalEquiv_apply_charFn _ N

/-- Discrete-`ContinuousMap` form of Proposition `\label{prop:coherent-Lenstra-galois}`: natural
bijection between trace-coherent families of completely normal basis generators and `G`-equivariant
`R`-linear isomorphisms `φ : @ContinuousMap G R _ ⊥ ≃ₗ[R] S` whose induced open-subgroup maps
`inducedOpenSubgroupContinuousMap R S φ.toLinearMap H` are bijective for every
`H : OpenSubgroup G`. -/
noncomputable def traceCoherentCompletelyNormalContinuousEquiv (G R S : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsProfiniteGaloisExtension G R S] :
    {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup //
      IsTraceCoherent R S x ∧
        ∀ N : OpenNormalSubgroup G,
          x N ∈ completelyNormalBasisSet (G ⧸ N.toSubgroup) R
            (FixedPoints.subalgebra R S N.toSubgroup)} ≃
      {φ : @ContinuousMap G R _ ⊥ ≃ₗ[R] S //
        (∀ (σ : G) (f : @ContinuousMap G R _ ⊥),
          φ (leftTranslateContinuousMapDiscrete σ f) = σ • φ f) ∧
          ∀ H : OpenSubgroup G,
            Function.Bijective (inducedOpenSubgroupContinuousMap R S φ.toLinearMap H)} :=
  (traceCoherentCompletelyNormalEquiv G R S).trans
    { toFun := fun φ ↦
        ⟨locallyConstantEquivContinuousMapDiscrete.symm.trans φ.1,
          fun σ f ↦ by
            change φ.1 (locallyConstantEquivContinuousMapDiscrete.symm
              (leftTranslateContinuousMapDiscrete σ f)) =
                σ • φ.1 (locallyConstantEquivContinuousMapDiscrete.symm f)
            have htr : locallyConstantEquivContinuousMapDiscrete.symm
                (leftTranslateContinuousMapDiscrete σ f) =
                  leftTranslate σ (locallyConstantEquivContinuousMapDiscrete.symm f) := by
              ext τ
              simp [leftTranslate_apply, leftTranslateContinuousMapDiscrete_apply]
            rw [htr, φ.2.1],
          fun H ↦ by
            rw [bijective_inducedOpenSubgroupContinuousMap_iff]
            have hcomp :
                (locallyConstantEquivContinuousMapDiscrete.symm.trans φ.1).toLinearMap.comp
                  locallyConstantEquivContinuousMapDiscrete.toLinearMap = φ.1.toLinearMap :=
              LinearMap.ext fun _ ↦ by simp
            simpa only [hcomp] using φ.2.2 H⟩
      invFun := fun ψ ↦
        ⟨locallyConstantEquivContinuousMapDiscrete.trans ψ.1,
          fun σ f ↦ by
            change ψ.1 (locallyConstantEquivContinuousMapDiscrete (leftTranslate σ f)) =
              σ • ψ.1 (locallyConstantEquivContinuousMapDiscrete f)
            rw [locallyConstantEquivContinuousMapDiscrete_leftTranslate, ψ.2.1],
          fun H ↦ (bijective_inducedOpenSubgroupContinuousMap_iff R S ψ.1.toLinearMap H).mp
            (ψ.2.2 H)⟩
      left_inv := fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ by simp) }

@[simp]
theorem traceCoherentCompletelyNormalContinuousEquiv_apply_charFn {G R S : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsProfiniteGaloisExtension G R S]
    (x : {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup //
      IsTraceCoherent R S x ∧
        ∀ N : OpenNormalSubgroup G,
          x N ∈ completelyNormalBasisSet (G ⧸ N.toSubgroup) R
            (FixedPoints.subalgebra R S N.toSubgroup)})
    (N : OpenNormalSubgroup G) :
    (traceCoherentCompletelyNormalContinuousEquiv G R S x).1
      (locallyConstantEquivContinuousMapDiscrete (LocallyConstant.charFn R N.isClopen)) =
      (x.1 N : S) := by
  change (traceCoherentCompletelyNormalEquiv G R S x).1
    (locallyConstantEquivContinuousMapDiscrete.symm
      (locallyConstantEquivContinuousMapDiscrete (LocallyConstant.charFn R N.isClopen))) =
    (x.1 N : S)
  rw [LinearEquiv.symm_apply_apply, traceCoherentCompletelyNormalEquiv_apply_charFn]

/-- Uniqueness characterization for `traceCoherentCompletelyNormalEquiv`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1078--1080): any
`G`-equivariant `R`-linear map `φ : LocallyConstant G R →ₗ[R] S` sending
`LocallyConstant.charFn R N.isClopen` to `(x.1 N : S)` for every `N : OpenNormalSubgroup G`
coincides with `(traceCoherentCompletelyNormalEquiv G R S x).1.toLinearMap`. -/
theorem eq_traceCoherentCompletelyNormalEquiv_of_apply_charFn {G R S : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] [hG : IsProfiniteGaloisExtension G R S]
    (x : {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup //
      IsTraceCoherent R S x ∧
        ∀ N : OpenNormalSubgroup G,
          x N ∈ completelyNormalBasisSet (G ⧸ N.toSubgroup) R
            (FixedPoints.subalgebra R S N.toSubgroup)})
    (φ : LocallyConstant G R →ₗ[R] S)
    (hφ : ∀ (σ : G) (f : LocallyConstant G R), φ (leftTranslate σ f) = σ • φ f)
    (hchar : ∀ N : OpenNormalSubgroup G,
      φ (LocallyConstant.charFn R N.isClopen) = (x.1 N : S)) :
    φ = (traceCoherentCompletelyNormalEquiv G R S x).1.toLinearMap :=
  eq_traceCoherentNormalEquiv_of_apply_charFn
    ⟨x.1, x.2.1, fun N ↦ by
      obtain ⟨hfaith, hinv, -⟩ :=
        TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp (hG.torsor_fixedPoints N)
      exact completelyNormalBasisSet_subset_normalBasisSet _ _ _ (x.2.2 N)⟩
    φ hφ hchar

/-- Uniqueness characterization for `traceCoherentCompletelyNormalContinuousEquiv`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1078--1080): any
`G`-equivariant `R`-linear map `φ : @ContinuousMap G R _ ⊥ →ₗ[R] S` sending
`locallyConstantEquivContinuousMapDiscrete (LocallyConstant.charFn R N.isClopen)` to
`(x.1 N : S)` for every `N : OpenNormalSubgroup G` coincides with
`(traceCoherentCompletelyNormalContinuousEquiv G R S x).1.toLinearMap`. -/
theorem eq_traceCoherentCompletelyNormalContinuousEquiv_of_apply_charFn {G R S : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsProfiniteGaloisExtension G R S]
    (x : {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup //
      IsTraceCoherent R S x ∧
        ∀ N : OpenNormalSubgroup G,
          x N ∈ completelyNormalBasisSet (G ⧸ N.toSubgroup) R
            (FixedPoints.subalgebra R S N.toSubgroup)})
    (φ : @ContinuousMap G R _ ⊥ →ₗ[R] S)
    (hφ : ∀ (σ : G) (f : @ContinuousMap G R _ ⊥),
      φ (leftTranslateContinuousMapDiscrete σ f) = σ • φ f)
    (hchar : ∀ N : OpenNormalSubgroup G,
      φ (locallyConstantEquivContinuousMapDiscrete (LocallyConstant.charFn R N.isClopen)) =
        (x.1 N : S)) :
    φ = (traceCoherentCompletelyNormalContinuousEquiv G R S x).1.toLinearMap := by
  have hlin : φ.comp locallyConstantEquivContinuousMapDiscrete.toLinearMap =
      (traceCoherentCompletelyNormalEquiv G R S x).1.toLinearMap := by
    refine eq_traceCoherentCompletelyNormalEquiv_of_apply_charFn x _ (fun σ f ↦ ?_) fun N ↦ ?_
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        locallyConstantEquivContinuousMapDiscrete_leftTranslate, hφ]
    · exact hchar N
  apply LinearMap.ext
  intro f
  obtain ⟨f₀, rfl⟩ := locallyConstantEquivContinuousMapDiscrete.surjective f
  change φ (locallyConstantEquivContinuousMapDiscrete f₀) =
    (traceCoherentCompletelyNormalEquiv G R S x).1
      (locallyConstantEquivContinuousMapDiscrete.symm
        (locallyConstantEquivContinuousMapDiscrete f₀))
  rw [LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun hlin f₀

end CompletelyNormalBijection

/-! ### 2. Extension of Trace-Coherent Families (`thm:profinite-galois`) -/

section ProfiniteExtensionTheorem

universe uG uK

private theorem image_levelTrace_completelyNormalBasisSet_eq (K : Type*) {G R S : Type*} [Field K]
    [Infinite K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Algebra R S] [IsScalarTower K R S] [FiniteDimensional K R] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsProfiniteGaloisExtension G R S]
    {M N : OpenNormalSubgroup G} (hMN : M ≤ N) :
    levelTrace R S hMN ''
        completelyNormalBasisSet (G ⧸ M.toSubgroup) R (FixedPoints.subalgebra R S M.toSubgroup) =
      completelyNormalBasisSet (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup) := by
  let Q : Subgroup (G ⧸ M.toSubgroup) := N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)
  have : Q.Normal :=
    Subgroup.Normal.map N.isNormal' (QuotientGroup.mk' M.toSubgroup)
      (QuotientGroup.mk'_surjective M.toSubgroup)
  have : TauCeti.Algebra.IsFiniteEtaleTorsor (G ⧸ M.toSubgroup) R
      (FixedPoints.subalgebra R S M.toSubgroup) :=
    ‹IsProfiniteGaloisExtension G R S›.torsor_fixedPoints M
  have hsub := image_subgroupTrace_completelyNormalBasisSet_eq K
    (G := G ⧸ M.toSubgroup) (R := R) (S := FixedPoints.subalgebra R S M.toSubgroup) Q
  let eG : (G ⧸ M.toSubgroup) ⧸ Q ≃* G ⧸ N.toSubgroup :=
    QuotientGroup.quotientQuotientEquivQuotient M.toSubgroup N.toSubgroup hMN
  let eS : FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup) Q ≃ₐ[R]
      FixedPoints.subalgebra R S N.toSubgroup :=
    fixedPointsQuotientAlgEquiv R S hMN
  have hcomp : ⇑(levelTrace R S hMN) =
      ⇑eS ∘ ⇑(subgroupTrace R (FixedPoints.subalgebra R S M.toSubgroup) Q) :=
    funext (levelTrace_eq_fixedPointsQuotientAlgEquiv_subgroupTrace R S hMN)
  rw [hcomp, Set.image_comp, hsub]
  ext z
  simp only [Set.mem_image, mem_completelyNormalBasisSet_iff, isCompletelyNormalBasisGenerator_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩ U
    let U' : Subgroup ((G ⧸ M.toSubgroup) ⧸ Q) := U.comap eG.toMonoidHom
    let eU : U' ≃* U :=
      (eG.subgroupMap U').trans (MulEquiv.subgroupCongr (by
        ext u
        simp only [U', Subgroup.mem_map, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
        exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx, fun hu ↦
          ⟨eG.symm u, by simpa using hu, eG.apply_symm_apply u⟩⟩))
    let eR : FixedPoints.subalgebra R
          (FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup) Q) U' ≃+*
        FixedPoints.subalgebra R (FixedPoints.subalgebra R S N.toSubgroup) U :=
      { toFun := fun a ↦ ⟨eS a.1, fun u ↦ by
          have ha : (eG.symm u.1) • a.1 = a.1 := a.2 ⟨eG.symm u.1, by simp [U']⟩
          have hsmul := fixedPointsQuotientAlgEquiv_smul R S hMN (eG.symm u.1) a.1
          change u.1 • eS a.1 = eS a.1
          change eS _ = eG _ • eS a.1 at hsmul
          rw [← eG.apply_symm_apply u.1, ← hsmul, ha]⟩
        invFun := fun b ↦ ⟨eS.symm b.1, fun u' ↦ eS.injective <| by
          have hsmul := fixedPointsQuotientAlgEquiv_smul R S hMN u'.1 (eS.symm b.1)
          change eS (u'.1 • eS.symm b.1) = eG u'.1 • eS (eS.symm b.1) at hsmul
          rw [AlgEquiv.apply_symm_apply] at hsmul
          rw [Subgroup.smul_def, hsmul, AlgEquiv.apply_symm_apply]
          exact b.2 ⟨eG u'.1, u'.2⟩⟩
        left_inv := fun _ ↦ Subtype.ext (eS.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (eS.apply_symm_apply _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul eS _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eS _ _) }
    exact (isNormalBasisGenerator_congr_equiv eU eR eS.toRingEquiv
      (fun a s ↦ map_mul eS a.1 s)
      (fun u' s ↦ fixedPointsQuotientAlgEquiv_smul R S hMN u'.1 s) w).mp (hw U')
  · intro hz
    refine ⟨eS.symm z, fun U' ↦ ?_, eS.apply_symm_apply z⟩
    let U : Subgroup (G ⧸ N.toSubgroup) := U'.map eG.toMonoidHom
    let eU : U ≃* U' :=
      (eG.symm.subgroupMap U).trans (MulEquiv.subgroupCongr (by
        ext u'
        simp only [U, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
        refine ⟨?_, fun hu' ↦ ⟨eG u', ⟨u', hu', rfl⟩, eG.symm_apply_apply u'⟩⟩
        rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
        have hx' : x = u' := by simpa using hy
        exact hx' ▸ hx))
    let eR : FixedPoints.subalgebra R (FixedPoints.subalgebra R S N.toSubgroup) U ≃+*
        FixedPoints.subalgebra R
          (FixedPoints.subalgebra R (FixedPoints.subalgebra R S M.toSubgroup) Q) U' :=
      { toFun := fun b ↦ ⟨eS.symm b.1, fun u' ↦ eS.injective <| by
          have hsmul := fixedPointsQuotientAlgEquiv_smul R S hMN u'.1 (eS.symm b.1)
          change eS (u'.1 • eS.symm b.1) = eG u'.1 • eS (eS.symm b.1) at hsmul
          rw [AlgEquiv.apply_symm_apply] at hsmul
          rw [Subgroup.smul_def, hsmul, AlgEquiv.apply_symm_apply]
          exact b.2 ⟨eG u'.1, Subgroup.mem_map_of_mem _ u'.2⟩⟩
        invFun := fun a ↦ ⟨eS a.1, fun u ↦ by
          obtain ⟨u', hu', hu_eq⟩ := u.2
          change u.1 • eS a.1 = eS a.1
          have hu_eq' : eG u' = u.1 := hu_eq
          rw [← hu_eq']
          have hsmul := fixedPointsQuotientAlgEquiv_smul R S hMN u' a.1
          change eS (u' • a.1) = eG u' • eS a.1 at hsmul
          rw [← hsmul, show u' • a.1 = a.1 from a.2 ⟨u', hu'⟩]⟩
        left_inv := fun _ ↦ Subtype.ext (eS.apply_symm_apply _)
        right_inv := fun _ ↦ Subtype.ext (eS.symm_apply_apply _)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul eS.symm _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eS.symm _ _) }
    exact (isNormalBasisGenerator_congr_equiv eU eR eS.symm.toRingEquiv
      (fun b s ↦ map_mul eS.symm b.1 s)
      (fun u s ↦ eS.injective <| by
        change eS (eS.symm (u.1 • s)) = eS ((eU u).1 • eS.symm s)
        have hsmul := fixedPointsQuotientAlgEquiv_smul R S hMN (eU u).1 (eS.symm s)
        change eS ((eU u).1 • eS.symm s) = eG (eU u).1 • eS (eS.symm s) at hsmul
        rw [eS.apply_symm_apply, hsmul, eS.apply_symm_apply]
        change u.1 • s = eG (eG.symm u.1) • s
        rw [eG.apply_symm_apply]) z).mp (hz U)

/-- Theorem (`\label{thm:profinite-galois}`,
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1159--1190): Let `K` be an
infinite field, `R` a finite-dimensional commutative `K`-algebra, and `S/R` a profinite `G`-Galois
extension of commutative `K`-algebras with `|OpenNormalSubgroup G| ≤ |K|` (across universes via
`Cardinal.lift`). Let `J ⊆ OpenNormalSubgroup G` be a nonempty downward-directed subset with
`|J| < |K|`. Then every trace-coherent family `(x_N)_{N ∈ J}` of completely normal basis
generators extends to a global trace-coherent family `(y_N)_{N ∈ U}` of completely normal basis
generators. -/
theorem exists_traceCoherent_completelyNormal_extension
    (K : Type uK) {G : Type uG} {R S : Type*} [Field K] [Infinite K] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Algebra R S] [IsScalarTower K R S] [FiniteDimensional K R] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsProfiniteGaloisExtension G R S]
    (hUK : Cardinal.lift.{uK, uG} (#(OpenNormalSubgroup G)) ≤ Cardinal.lift.{uG, uK} (#K))
    {J : Set (OpenNormalSubgroup G)} (hJne : J.Nonempty)
    (hJdir : ∀ M ∈ J, ∀ N ∈ J, ∃ P ∈ J, P ≤ M ∧ P ≤ N)
    (hJK : Cardinal.lift.{uK, uG} (#J) < Cardinal.lift.{uG, uK} (#K))
    (x : ∀ N : J, FixedPoints.subalgebra R S N.1.toSubgroup)
    (hx_coh : IsTraceCoherentOn R S J x)
    (hx_cn : ∀ N : J,
      x N ∈ completelyNormalBasisSet (G ⧸ N.1.toSubgroup) R
        (FixedPoints.subalgebra R S N.1.toSubgroup)) :
    ∃ y : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup,
      IsTraceCoherent R S y ∧
        (∀ N : OpenNormalSubgroup G,
          y N ∈ completelyNormalBasisSet (G ⧸ N.toSubgroup) R
            (FixedPoints.subalgebra R S N.toSubgroup)) ∧
        ∀ N : J, y N.1 = x N := by
  let I := (OpenNormalSubgroup G)ᵒᵈ
  have hIdir : IsDirectedOrder I :=
    ⟨fun a b ↦ ⟨OrderDual.toDual (OrderDual.ofDual a ⊓ OrderDual.ofDual b),
      (inf_le_left : OrderDual.ofDual a ⊓ OrderDual.ofDual b ≤ OrderDual.ofDual a),
      (inf_le_right : OrderDual.ofDual a ⊓ OrderDual.ofDual b ≤ OrderDual.ofDual b)⟩⟩
  let topON : OpenNormalSubgroup G :=
    { toSubgroup := ⊤
      isOpen' := isOpen_univ }
  have hIne : Nonempty I := ⟨OrderDual.toDual topON⟩
  have hIK : Cardinal.lift.{uK, uG} (#I) ≤ Cardinal.lift.{uG, uK} (#K) := by
    simpa [I, Cardinal.mk_congr OrderDual.ofDual] using hUK
  let V : I → Type _ := fun i ↦ FixedPoints.subalgebra R S (OrderDual.ofDual i).toSubgroup
  have hVfd : ∀ i : I, FiniteDimensional K (V i) := fun i ↦ by
    have : TauCeti.Algebra.IsFiniteEtaleTorsor (G ⧸ (OrderDual.ofDual i).toSubgroup) R (V i) :=
      ‹IsProfiniteGaloisExtension G R S›.torsor_fixedPoints (OrderDual.ofDual i)
    exact finiteDimensional_of_isFiniteEtaleTorsor K (G ⧸ (OrderDual.ofDual i).toSubgroup) R (V i)
  let p : ∀ ⦃i j : I⦄, i ≤ j → V j →ᵃ[K] V i := fun _ _ h ↦
    (levelTraceLinearMap K R S h).toAffineMap
  have hp_eq : ∀ {i j : I} (h : i ≤ j) (v : V j), p h v = levelTrace R S h v :=
    fun h v ↦ levelTraceLinearMap_apply h v
  have hsys : InverseSystem (fun ⦃i j : I⦄ (h : i ≤ j) ↦ ⇑(p h)) :=
    { map_self := fun i v ↦ (hp_eq (le_refl i) v).trans (levelTrace_refl R S (OrderDual.ofDual i) v)
      map_map := fun i j k hij hjk v ↦ by
        have hij' : OrderDual.ofDual j ≤ OrderDual.ofDual i := hij
        have hjk' : OrderDual.ofDual k ≤ OrderDual.ofDual j := hjk
        have h1 : p hjk v = levelTrace R S (M := OrderDual.ofDual k)
            (N := OrderDual.ofDual j) hjk' v := hp_eq hjk v
        have h2 : p hij (levelTrace R S (M := OrderDual.ofDual k)
            (N := OrderDual.ofDual j) hjk' v) =
          levelTrace R S (M := OrderDual.ofDual j) (N := OrderDual.ofDual i) hij'
            (levelTrace R S (M := OrderDual.ofDual k) (N := OrderDual.ofDual j) hjk' v) :=
          hp_eq hij _
        have h3 : p (hij.trans hjk) v =
          levelTrace R S (M := OrderDual.ofDual k) (N := OrderDual.ofDual i)
            (hjk'.trans hij') v := hp_eq (hij.trans hjk) v
        rw [h1, h2, h3]
        exact levelTrace_comp R S hjk' hij' v }
  let U : ∀ i : I, Set (V i) := fun i ↦
    completelyNormalBasisSet (G ⧸ (OrderDual.ofDual i).toSubgroup) R (V i)
  have hU_open_ne (i : I) :
      (U i).Nonempty ∧ @IsOpen (V i) (affineSpaceZariskiTopology K (V i) (V i)) (U i) := by
    have : TauCeti.Algebra.IsFiniteEtaleTorsor (G ⧸ (OrderDual.ofDual i).toSubgroup) R (V i) :=
      ‹IsProfiniteGaloisExtension G R S›.torsor_fixedPoints (OrderDual.ofDual i)
    exact completelyNormalBasisSet_nonempty_and_isOpen_zariski K
      (G ⧸ (OrderDual.ofDual i).toSubgroup) R (V i)
  have hp_U : ∀ ⦃i j : I⦄ (h : i ≤ j), p h '' U j = U i := fun i j h ↦ by
    have hfun : ⇑(p h) = ⇑(levelTrace R S h) := funext (hp_eq h)
    rw [hfun]
    exact image_levelTrace_completelyNormalBasisSet_eq K h
  have hp_mem : ∀ ⦃i j : I⦄ (h : i ≤ j) (z : ↥(U j)), p h z.1 ∈ U i :=
    fun _ _ h z ↦ (hp_U h) ▸ ⟨z.1, z.2, rfl⟩
  let J' : Set I := OrderDual.ofDual ⁻¹' J
  have hJ'ne : J'.Nonempty := by
    obtain ⟨N, hN⟩ := hJne; exact ⟨OrderDual.toDual N, hN⟩
  have hJ'dir : DirectedOn (· ≤ ·) J' := by
    intro a ha b hb
    obtain ⟨P, hPJ, hPa, hPb⟩ := hJdir (OrderDual.ofDual a) ha (OrderDual.ofDual b) hb
    exact ⟨OrderDual.toDual P, hPJ, hPa, hPb⟩
  have hJ'K : Cardinal.lift.{uK, uG} (#J') < Cardinal.lift.{uG, uK} (#K) := by
    let eJ : J' ≃ J :=
      { toFun := fun i ↦ ⟨OrderDual.ofDual i.1, i.2⟩
        invFun := fun N ↦ ⟨OrderDual.toDual N.1, N.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa [Cardinal.mk_congr eJ] using hJK
  have hsurj := inverseLimitRestrict_surjective_zariskiOpen (K := K) (I := I) (D := V) (V := V)
    (p := p) (U := U) hIK (fun i ↦ (hU_open_ne i).2) (fun i ↦ (hU_open_ne i).1) hp_U
    hJ'ne hJ'dir hJ'K
  let xLim : Topology.DirectedInverseLimit (fun j : J' ↦ ↥(U j.1))
      (fun ⦃j₁ j₂ : J'⦄ (h : j₁ ≤ j₂) (z : ↥(U j₂.1)) ↦
        ⟨p h z.1, hp_mem h z⟩) :=
    ⟨fun j ↦ ⟨x ⟨OrderDual.ofDual j.1, j.2⟩, hx_cn ⟨OrderDual.ofDual j.1, j.2⟩⟩,
      fun ⦃j₁ j₂⦄ h ↦ Subtype.ext <| by
        dsimp only
        rw [hp_eq h]
        exact isTraceCoherentOn_iff.mp hx_coh
          (M := ⟨OrderDual.ofDual j₂.1, j₂.2⟩) (N := ⟨OrderDual.ofDual j₁.1, j₁.2⟩) h⟩
  obtain ⟨yLim, hyLim⟩ := hsurj xLim
  let y : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup :=
    fun N ↦ (yLim (OrderDual.toDual N)).1
  refine ⟨y, ?_, fun N ↦ (yLim (OrderDual.toDual N)).2, ?_⟩
  · rw [isTraceCoherent_iff]
    intro M N hMN
    have hNM : OrderDual.toDual N ≤ OrderDual.toDual M := hMN
    have hcompat := congrArg Subtype.val (yLim.2 hNM)
    dsimp only at hcompat
    rwa [hp_eq hNM] at hcompat
  · intro N
    exact congrArg (fun z ↦ (z ⟨OrderDual.toDual N.1, N.2⟩).1) hyLim

/-- Same-universe specialization of Theorem `\label{thm:profinite-galois}` when `G` and `K` live
in the same universe `Type u`. -/
theorem exists_traceCoherent_completelyNormal_extension_of_mk_lt
    (K : Type uK) {G : Type uK} {R S : Type*} [Field K] [Infinite K] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Algebra R S] [IsScalarTower K R S] [FiniteDimensional K R] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsProfiniteGaloisExtension G R S]
    (hUK : #(OpenNormalSubgroup G) ≤ #K)
    {J : Set (OpenNormalSubgroup G)} (hJne : J.Nonempty)
    (hJdir : ∀ M ∈ J, ∀ N ∈ J, ∃ P ∈ J, P ≤ M ∧ P ≤ N)
    (hJK : #J < #K)
    (x : ∀ N : J, FixedPoints.subalgebra R S N.1.toSubgroup)
    (hx_coh : IsTraceCoherentOn R S J x)
    (hx_cn : ∀ N : J,
      x N ∈ completelyNormalBasisSet (G ⧸ N.1.toSubgroup) R
        (FixedPoints.subalgebra R S N.1.toSubgroup)) :
    ∃ y : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup,
      IsTraceCoherent R S y ∧
        (∀ N : OpenNormalSubgroup G,
          y N ∈ completelyNormalBasisSet (G ⧸ N.toSubgroup) R
            (FixedPoints.subalgebra R S N.toSubgroup)) ∧
        ∀ N : J, y N.1 = x N :=
  exists_traceCoherent_completelyNormal_extension K (Cardinal.lift_le.mpr hUK) hJne hJdir
    (Cardinal.lift_lt.mpr hJK) x hx_coh hx_cn

end ProfiniteExtensionTheorem

end Papers.arxiv_2610_22247
