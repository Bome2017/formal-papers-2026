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

public import Papers.arxiv_2610_22247.ProfiniteFunctionModules

import TauCeti.GroupTheory.QuotientGroup.Map

/-!
# Trace-Coherent Normal Basis Families and Equivariant Function Isomorphisms

This module formalizes the profinite normal-basis bijection (`\label{rem:profiniteLenstra}`,
lines 1084--1119 and 1148--1157) of Patrik Lundstr\"om's paper *"An infinite completely normal basis
theorem"* (`arXiv:2610.22247v2`, 2026-11-20). We define inflation `quotientInflate` from finite
quotients `G ⧸ N`, prove compatibility of finite-level evaluation with `levelTrace`, and construct
the canonical bijection `traceCoherentNormalEquiv` (and its discrete-`ContinuousMap` form
`traceCoherentNormalContinuousEquiv`) between trace-coherent families `(x_N)_{N ∈ U}` of normal
basis generators and `G`-equivariant `R`-linear isomorphisms `LocallyConstant G R ≃ₗ[R] S`.

## Main declarations

* `Papers.arxiv_2610_22247.quotientInflate`,
  `Papers.arxiv_2610_22247.quotientInflate_apply`:
  inflation `(G ⧸ N → R) →ₗ[R] LocallyConstant G R` along `QuotientGroup.mk`.
* `Papers.arxiv_2610_22247.traceCoherentNormalEquiv`,
  `Papers.arxiv_2610_22247.traceCoherentNormalEquiv_apply_charFn`,
  `Papers.arxiv_2610_22247.coe_traceCoherentNormalEquiv_symm_apply`,
  `Papers.arxiv_2610_22247.eq_traceCoherentNormalEquiv_of_apply_charFn`,
  `Papers.arxiv_2610_22247.traceCoherentNormalContinuousEquiv`,
  `Papers.arxiv_2610_22247.traceCoherentNormalContinuousEquiv_apply_charFn`,
  `Papers.arxiv_2610_22247.eq_traceCoherentNormalContinuousEquiv_of_apply_charFn`:
  natural bijections between trace-coherent families of normal basis generators and
  `G`-equivariant `R`-linear isomorphisms `LocallyConstant G R ≃ₗ[R] S` and
  `@ContinuousMap G R _ ⊥ ≃ₗ[R] S`, together with their uniqueness characterizations from
  evaluation on characteristic functions `1_N`.

## Source correspondence

Specification file:
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`
(`arXiv:2610.22247v2`):

* `\label{rem:profiniteLenstra}` (lines 1084--1119, 1148--1157): `traceCoherentNormalEquiv`,
  `traceCoherentNormalContinuousEquiv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_22247

open Set
open scoped Papers.arxiv_2610_22247

/-! ### 1. Inflation and Bijection with Trace-Coherent Normal Families -/

section NormalBijection

/-- Inflation `(G ⧸ N → R) →ₗ[R] LocallyConstant G R` pulling back a function on the discrete
finite quotient `G ⧸ N` along `QuotientGroup.mk`. -/
def quotientInflate (R : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [Semiring R] (N : OpenNormalSubgroup G) :
    (G ⧸ N.toSubgroup → R) →ₗ[R] LocallyConstant G R where
  toFun f :=
    { toFun := fun g ↦ f (QuotientGroup.mk g)
      isLocallyConstant :=
        (IsLocallyConstant.of_discrete f).comp_continuous
          (QuotientGroup.continuous_mk (N := N.toSubgroup)) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem quotientInflate_apply (R : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [Semiring R] (N : OpenNormalSubgroup G)
    (f : G ⧸ N.toSubgroup → R) (g : G) :
    quotientInflate R N f g = f (QuotientGroup.mk g) := by
  rfl

private theorem quotientInflate_piSingle_one (R : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [Semiring R] (N : OpenNormalSubgroup G)
    [DecidableEq (G ⧸ N.toSubgroup)] :
    quotientInflate R N (Pi.single (1 : G ⧸ N.toSubgroup) (1 : R)) =
      LocallyConstant.charFn R N.isClopen := by
  ext g
  rw [quotientInflate_apply, LocallyConstant.coe_charFn]
  by_cases hg : g ∈ N
  · have hq : (QuotientGroup.mk g : G ⧸ N.toSubgroup) = 1 :=
      (QuotientGroup.eq_one_iff g).mpr hg
    rw [hq, Pi.single_eq_same, Set.indicator_of_mem (s := (N.toOpenSubgroup : Set G)) hg,
      Pi.one_apply]
  · have hq : (QuotientGroup.mk g : G ⧸ N.toSubgroup) ≠ 1 := fun h ↦
      hg ((QuotientGroup.eq_one_iff g).mp h)
    rw [Pi.single_eq_of_ne hq, Set.indicator_of_notMem (s := (N.toOpenSubgroup : Set G)) hg]

private theorem quotientInflate_piSingle (R : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Semiring R] (N : OpenNormalSubgroup G)
    [DecidableEq (G ⧸ N.toSubgroup)] (σ : G) :
    quotientInflate R N (Pi.single (QuotientGroup.mk σ : G ⧸ N.toSubgroup) (1 : R)) =
      leftTranslate σ (LocallyConstant.charFn R N.isClopen) := by
  ext g
  rw [quotientInflate_apply, leftTranslate_apply, LocallyConstant.coe_charFn]
  by_cases hmem : σ⁻¹ * g ∈ N
  · have hq : (QuotientGroup.mk g : G ⧸ N.toSubgroup) = QuotientGroup.mk σ :=
      (QuotientGroup.eq.mpr hmem).symm
    rw [hq, Pi.single_eq_same, Set.indicator_of_mem (s := (N.toOpenSubgroup : Set G)) hmem,
      Pi.one_apply]
  · have hq : (QuotientGroup.mk g : G ⧸ N.toSubgroup) ≠ QuotientGroup.mk σ := fun h ↦
      hmem (QuotientGroup.eq.mp h.symm)
    rw [Pi.single_eq_of_ne hq, Set.indicator_of_notMem (s := (N.toOpenSubgroup : Set G)) hmem]

private theorem locallyConstant_eq_quotientInflate_of_invariant {G R : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [Semiring R] (N : OpenNormalSubgroup G)
    (f : LocallyConstant G R) (hf : ∀ (g : G) (n : N.toSubgroup), f (g * n) = f g) :
    ∃ f₀ : G ⧸ N.toSubgroup → R, quotientInflate R N f₀ = f := by
  refine ⟨Quotient.lift f fun a b hrel ↦ ?_, ?_⟩
  · have hab : a⁻¹ * b ∈ N.toSubgroup := QuotientGroup.leftRel_apply.mp hrel
    have hmul : a * (a⁻¹ * b) = b := mul_inv_cancel_left a b
    simpa [hmul] using (hf a ⟨a⁻¹ * b, hab⟩).symm
  · ext g; rfl

private theorem leftTranslate_eq_self_iff_right_invariant {G M : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (N : OpenNormalSubgroup G)
    (f : LocallyConstant G M) :
    (∀ n ∈ N, leftTranslate n f = f) ↔ ∀ (g : G) (n : N.toSubgroup), f (g * n) = f g := by
  constructor
  · intro hleft g n
    have hconj : g * (n : G) * g⁻¹ ∈ N := N.isNormal'.conj_mem (n : G) n.2 g
    have hinv : (g * (n : G) * g⁻¹)⁻¹ ∈ N := N.inv_mem hconj
    have heq := DFunLike.congr_fun (hleft _ hinv) g
    simpa [leftTranslate_apply, mul_assoc] using heq
  · intro hright n hn
    ext g
    have hconj : g⁻¹ * n⁻¹ * g ∈ N.toSubgroup := N.isNormal'.conj_mem' n⁻¹ (N.inv_mem hn) g
    have heq := hright g ⟨g⁻¹ * n⁻¹ * g, hconj⟩
    simpa [leftTranslate_apply, mul_assoc] using heq

/-- Level-`N` evaluation map `f ↦ ∑ q : G ⧸ N, f q • (q • x_N)` from `(G ⧸ N → R)` into `S^N`. -/
private noncomputable def levelEval (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] (N : OpenNormalSubgroup G)
    (xN : FixedPoints.subalgebra R S N.toSubgroup) :
    (G ⧸ N.toSubgroup → R) →ₗ[R] FixedPoints.subalgebra R S N.toSubgroup :=
  let _ : Fintype (G ⧸ N.toSubgroup) := Fintype.ofFinite _
  Algebra.groupFunEval (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup) xN

private theorem levelEval_apply (R S : Type*) {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] (N : OpenNormalSubgroup G)
    [Fintype (G ⧸ N.toSubgroup)] (xN : FixedPoints.subalgebra R S N.toSubgroup)
    (f : G ⧸ N.toSubgroup → R) :
    (levelEval R S N xN f : S) =
      ∑ q : G ⧸ N.toSubgroup, f q • ((q • xN : FixedPoints.subalgebra R S N.toSubgroup) : S) := by
  change (@Algebra.groupFunEval (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup)
    _ _ _ _ _ (Fintype.ofFinite _) xN f : S) = _
  rw [Subsingleton.elim (Fintype.ofFinite _) ‹Fintype (G ⧸ N.toSubgroup)›,
    Algebra.groupFunEval_apply,
    show ∀ z : FixedPoints.subalgebra R S N.toSubgroup,
      (z : S) = (FixedPoints.subalgebra R S N.toSubgroup).val z from fun _ ↦ rfl,
    map_sum (FixedPoints.subalgebra R S N.toSubgroup).val]
  exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _

private theorem levelEval_compat_of_traceCoherent (R S : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G] [CommRing R] [CommRing S]
    [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    {M N : OpenNormalSubgroup G} (hMN : M ≤ N)
    {xM : FixedPoints.subalgebra R S M.toSubgroup} {xN : FixedPoints.subalgebra R S N.toSubgroup}
    (htr : levelTrace R S hMN xM = xN) (fN : G ⧸ N.toSubgroup → R) :
    (levelEval R S M xM (fN ∘ TauCeti.QuotientGroup.mapOfLE hMN) : S) =
      (levelEval R S N xN fN : S) := by
  classical
  let Q : Subgroup (G ⧸ M.toSubgroup) := N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)
  let _ : Fintype (G ⧸ M.toSubgroup) := Fintype.ofFinite _
  let _ : Fintype (G ⧸ N.toSubgroup) := Fintype.ofFinite _
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype ((G ⧸ M.toSubgroup) ⧸ Q) := Fintype.ofFinite _
  rw [levelEval_apply, levelEval_apply]
  have hfib : ∀ q ∈ (Finset.univ : Finset (G ⧸ M.toSubgroup)),
      TauCeti.QuotientGroup.mapOfLE hMN q ∈ (Finset.univ : Finset (G ⧸ N.toSubgroup)) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hfib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  let gM : G ⧸ M.toSubgroup := QuotientGroup.mk g
  have hfilter :
      {q ∈ (Finset.univ : Finset (G ⧸ M.toSubgroup)) |
          TauCeti.QuotientGroup.mapOfLE hMN q = QuotientGroup.mk g} =
        Finset.univ.image (fun t : Q ↦ gM * (t : G ⧸ M.toSubgroup)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hq
      have hker : gM⁻¹ * q ∈ (TauCeti.QuotientGroup.mapOfLE hMN).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hq, TauCeti.QuotientGroup.mapOfLE_mk]
        exact inv_mul_cancel _
      rw [TauCeti.QuotientGroup.ker_mapOfLE] at hker
      exact ⟨⟨gM⁻¹ * q, hker⟩, by simp⟩
    · rintro ⟨t, rfl⟩
      rw [map_mul]
      have htker : (t : G ⧸ M.toSubgroup) ∈ (TauCeti.QuotientGroup.mapOfLE hMN).ker := by
        rw [TauCeti.QuotientGroup.ker_mapOfLE]; exact t.2
      rw [MonoidHom.mem_ker.mp htker, mul_one]
      exact TauCeti.QuotientGroup.mapOfLE_mk hMN g
  rw [hfilter, Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext (mul_left_cancel hab))]
  have hterm :
      ∑ t : Q, fN (TauCeti.QuotientGroup.mapOfLE hMN (gM * (t : G ⧸ M.toSubgroup))) •
          (((gM * (t : G ⧸ M.toSubgroup)) • xM : FixedPoints.subalgebra R S M.toSubgroup) : S) =
        fN (QuotientGroup.mk g) •
          (g • ∑ t : Q,
            ((t : G ⧸ M.toSubgroup) • xM : FixedPoints.subalgebra R S M.toSubgroup).1) := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have htker : (t : G ⧸ M.toSubgroup) ∈ (TauCeti.QuotientGroup.mapOfLE hMN).ker := by
      rw [TauCeti.QuotientGroup.ker_mapOfLE]; exact t.2
    have hmap : TauCeti.QuotientGroup.mapOfLE hMN (gM * (t : G ⧸ M.toSubgroup)) =
        QuotientGroup.mk g := by
      rw [map_mul, MonoidHom.mem_ker.mp htker, mul_one]
      exact TauCeti.QuotientGroup.mapOfLE_mk hMN g
    rw [hmap, mul_smul]
    rfl
  dsimp only [Function.comp_apply]
  rw [hterm, ← coe_levelTrace R S hMN xM, htr]
  rfl

private theorem charFn_eq_sum_leftTranslate_openNormal (R : Type*) {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Semiring R]
    {M N : OpenNormalSubgroup G} (hMN : M ≤ N)
    [Fintype (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup))] :
    LocallyConstant.charFn R N.isClopen =
      ∑ q : N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup),
        leftTranslate (Quotient.out (q : G ⧸ M.toSubgroup))
          (LocallyConstant.charFn R M.isClopen) := by
  ext g
  change LocallyConstant.charFn R N.isClopen g =
    LocallyConstant.evalₗ R g
      (∑ q : N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup),
        leftTranslate (Quotient.out (q : G ⧸ M.toSubgroup))
          (LocallyConstant.charFn R M.isClopen))
  rw [LocallyConstant.coe_charFn, map_sum]
  by_cases hg : g ∈ N
  · let q₀ : N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup) :=
      ⟨QuotientGroup.mk g, Subgroup.mem_map_of_mem _ hg⟩
    rw [Set.indicator_of_mem (s := (N.toOpenSubgroup : Set G)) hg, Pi.one_apply,
      Finset.sum_eq_single q₀]
    · rw [LocallyConstant.evalₗ_apply, leftTranslate_apply, LocallyConstant.coe_charFn]
      have hmem : (Quotient.out (q₀ : G ⧸ M.toSubgroup))⁻¹ * g ∈ M :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' (q₀ : G ⧸ M.toSubgroup))
      rw [Set.indicator_of_mem (s := (M.toOpenSubgroup : Set G)) hmem, Pi.one_apply]
    · intro q _ hne
      rw [LocallyConstant.evalₗ_apply, leftTranslate_apply, LocallyConstant.coe_charFn]
      have hnot : (Quotient.out (q : G ⧸ M.toSubgroup))⁻¹ * g ∉ M := fun hm ↦
        hne (Subtype.ext ((QuotientGroup.out_eq' (q : G ⧸ M.toSubgroup)).symm.trans
          (QuotientGroup.eq.mpr hm)))
      rw [Set.indicator_of_notMem (s := (M.toOpenSubgroup : Set G)) hnot]
    · intro hnot; exact (hnot (Finset.mem_univ q₀)).elim
  · rw [Set.indicator_of_notMem (s := (N.toOpenSubgroup : Set G)) hg, Finset.sum_eq_zero]
    intro q _
    rw [LocallyConstant.evalₗ_apply, leftTranslate_apply, LocallyConstant.coe_charFn]
    have hnot : (Quotient.out (q : G ⧸ M.toSubgroup))⁻¹ * g ∉ M := fun hm ↦ by
      obtain ⟨n, hn, hqn⟩ := q.2
      have hmk : QuotientGroup.mk (s := M.toSubgroup) (Quotient.out (q : G ⧸ M.toSubgroup)) =
          QuotientGroup.mk n := (QuotientGroup.out_eq' (q : G ⧸ M.toSubgroup)).trans hqn.symm
      have hnm : n⁻¹ * Quotient.out (q : G ⧸ M.toSubgroup) ∈ M :=
        QuotientGroup.eq.mp hmk.symm
      have hgN : g = n * (n⁻¹ * Quotient.out (q : G ⧸ M.toSubgroup)) *
          ((Quotient.out (q : G ⧸ M.toSubgroup))⁻¹ * g) := by group
      exact hg (hgN ▸ N.mul_mem (N.mul_mem hn (hMN hnm)) (hMN hm))
    rw [Set.indicator_of_notMem (s := (M.toOpenSubgroup : Set G)) hnot]

/-- Forward construction for `traceCoherentNormalEquiv`: assemble a `G`-equivariant `R`-linear
isomorphism `LocallyConstant G R ≃ₗ[R] S` from a trace-coherent family `(x_N)` of normal basis
generators (`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1087--1103). -/
private noncomputable def profiniteEquivOfTraceCoherent {G R S : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsProfiniteGaloisExtension G R S]
    (x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup)
    (hcoh : IsTraceCoherent R S x)
    (hnb : ∀ N : OpenNormalSubgroup G,
      x N ∈ normalBasisSet (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup)) :
    {φ : LocallyConstant G R ≃ₗ[R] S //
      ∀ (σ : G) (f : LocallyConstant G R), φ (leftTranslate σ f) = σ • φ f} := by
  classical
  have hrep : ∀ f : LocallyConstant G R,
      ∃ (N : OpenNormalSubgroup G) (f₀ : G ⧸ N.toSubgroup → R), quotientInflate R N f₀ = f :=
    fun f ↦ by
      obtain ⟨N, hright, _⟩ := exists_openNormalSubgroup_invariant_locallyConstant f
      obtain ⟨f₀, hf₀⟩ := locallyConstant_eq_quotientInflate_of_invariant N f hright
      exact ⟨N, f₀, hf₀⟩
  have hwell : ∀ {N₁ N₂ : OpenNormalSubgroup G} {f₁ : G ⧸ N₁.toSubgroup → R}
      {f₂ : G ⧸ N₂.toSubgroup → R},
      quotientInflate R N₁ f₁ = quotientInflate R N₂ f₂ →
        (levelEval R S N₁ (x N₁) f₁ : S) = (levelEval R S N₂ (x N₂) f₂ : S) := by
    intro N₁ N₂ f₁ f₂ heq
    let M : OpenNormalSubgroup G := N₁ ⊓ N₂
    have hM₁ : M ≤ N₁ := inf_le_left
    have hM₂ : M ≤ N₂ := inf_le_right
    have hcomp : f₁ ∘ TauCeti.QuotientGroup.mapOfLE hM₁ =
        f₂ ∘ TauCeti.QuotientGroup.mapOfLE hM₂ := by
      funext q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      simp only [Function.comp_apply, TauCeti.QuotientGroup.mapOfLE_mk]
      exact DFunLike.congr_fun heq g
    rw [← levelEval_compat_of_traceCoherent R S hM₁ (isTraceCoherent_iff.mp hcoh hM₁) f₁,
      ← levelEval_compat_of_traceCoherent R S hM₂ (isTraceCoherent_iff.mp hcoh hM₂) f₂, hcomp]
  let toFun : LocallyConstant G R → S := fun f ↦
    let N := (hrep f).choose
    let f₀ := (hrep f).choose_spec.choose
    (levelEval R S N (x N) f₀ : S)
  have htoFun_inflate (N : OpenNormalSubgroup G) (f₀ : G ⧸ N.toSubgroup → R) :
      toFun (quotientInflate R N f₀) = (levelEval R S N (x N) f₀ : S) := by
    exact hwell ((hrep (quotientInflate R N f₀)).choose_spec.choose_spec)
  have hadd (f g : LocallyConstant G R) : toFun (f + g) = toFun f + toFun g := by
    obtain ⟨N₁, f₁, rfl⟩ := hrep f
    obtain ⟨N₂, f₂, rfl⟩ := hrep g
    let M : OpenNormalSubgroup G := N₁ ⊓ N₂
    let f₁' := f₁ ∘ TauCeti.QuotientGroup.mapOfLE (inf_le_left : M ≤ N₁)
    let f₂' := f₂ ∘ TauCeti.QuotientGroup.mapOfLE (inf_le_right : M ≤ N₂)
    have hf₁ : quotientInflate R N₁ f₁ = quotientInflate R M f₁' :=
      LocallyConstant.ext fun g ↦ by
        simp [f₁', quotientInflate_apply, TauCeti.QuotientGroup.mapOfLE_mk]
    have hf₂ : quotientInflate R N₂ f₂ = quotientInflate R M f₂' :=
      LocallyConstant.ext fun g ↦ by
        simp [f₂', quotientInflate_apply, TauCeti.QuotientGroup.mapOfLE_mk]
    rw [hf₁, hf₂, ← map_add (quotientInflate R M), htoFun_inflate, htoFun_inflate, htoFun_inflate,
      map_add]
    rfl
  have hsmul (r : R) (f : LocallyConstant G R) : toFun (r • f) = r • toFun f := by
    obtain ⟨N, f₀, rfl⟩ := hrep f
    rw [← map_smul (quotientInflate R N), htoFun_inflate, htoFun_inflate, map_smul]; rfl
  let φLin : LocallyConstant G R →ₗ[R] S :=
    { toFun := toFun, map_add' := hadd, map_smul' := hsmul }
  have hφ_equiv (σ : G) (f : LocallyConstant G R) : φLin (leftTranslate σ f) = σ • φLin f := by
    obtain ⟨N, f₀, rfl⟩ := hrep f
    let _ : Fintype (G ⧸ N.toSubgroup) := Fintype.ofFinite _
    let f₀' : G ⧸ N.toSubgroup → R := fun q ↦ f₀ ((QuotientGroup.mk σ : G ⧸ N.toSubgroup)⁻¹ * q)
    have htr : leftTranslate σ (quotientInflate R N f₀) = quotientInflate R N f₀' :=
      LocallyConstant.ext fun g ↦ by
        rw [leftTranslate_apply, quotientInflate_apply, quotientInflate_apply]; rfl
    change toFun (leftTranslate σ (quotientInflate R N f₀)) = σ • toFun (quotientInflate R N f₀)
    rw [htr, htoFun_inflate, htoFun_inflate, levelEval_apply, levelEval_apply, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk σ : G ⧸ N.toSubgroup)⁻¹)
      (fun q ↦ f₀' q • ((q • x N : FixedPoints.subalgebra R S N.toSubgroup) : S))
      (fun q ↦ σ • (f₀ q • ((q • x N : FixedPoints.subalgebra R S N.toSubgroup) : S))) fun q ↦ ?_
    simp only [f₀', Equiv.coe_mulLeft, smul_comm σ (f₀ _)]
    congr 1
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change (((QuotientGroup.mk g : G ⧸ N.toSubgroup) • x N :
        FixedPoints.subalgebra R S N.toSubgroup) : S) =
      σ • (((QuotientGroup.mk (σ⁻¹ * g) : G ⧸ N.toSubgroup) • x N :
        FixedPoints.subalgebra R S N.toSubgroup) : S)
    change g • (x N : S) = σ • ((σ⁻¹ * g) • (x N : S))
    rw [← mul_smul, mul_inv_cancel_left]
  have hbij : Function.Bijective φLin := by
    refine ⟨fun f g hfg ↦ ?_, fun s ↦ ?_⟩
    · obtain ⟨N₁, f₁, rfl⟩ := hrep f
      obtain ⟨N₂, f₂, rfl⟩ := hrep g
      let M : OpenNormalSubgroup G := N₁ ⊓ N₂
      let _ : Fintype (G ⧸ M.toSubgroup) := Fintype.ofFinite _
      let f₁' := f₁ ∘ TauCeti.QuotientGroup.mapOfLE (inf_le_left : M ≤ N₁)
      let f₂' := f₂ ∘ TauCeti.QuotientGroup.mapOfLE (inf_le_right : M ≤ N₂)
      have hf₁ : quotientInflate R N₁ f₁ = quotientInflate R M f₁' :=
        LocallyConstant.ext fun g ↦ by
          simp [f₁', quotientInflate_apply, TauCeti.QuotientGroup.mapOfLE_mk]
      have hf₂ : quotientInflate R N₂ f₂ = quotientInflate R M f₂' :=
        LocallyConstant.ext fun g ↦ by
          simp [f₂', quotientInflate_apply, TauCeti.QuotientGroup.mapOfLE_mk]
      rw [hf₁, hf₂] at hfg ⊢
      have heval : levelEval R S M (x M) f₁' = levelEval R S M (x M) f₂' := Subtype.ext <| by
        simpa only [φLin, LinearMap.coe_mk, AddHom.coe_mk, htoFun_inflate] using hfg
      have hinj : Function.Injective (levelEval R S M (x M)) :=
        ((Algebra.isNormalBasisGenerator_iff_bijective_groupFunEval
          (G := G ⧸ M.toSubgroup) (R := R) (S := FixedPoints.subalgebra R S M.toSubgroup)
          (x M)).mp (mem_normalBasisSet_iff.mp (hnb M))).1
      rw [hinj heval]
    · obtain ⟨N, hsN⟩ := exists_openNormalSubgroup_fixing G R s
      let _ : Fintype (G ⧸ N.toSubgroup) := Fintype.ofFinite _
      have hsurj : Function.Surjective (levelEval R S N (x N)) :=
        ((Algebra.isNormalBasisGenerator_iff_bijective_groupFunEval
          (G := G ⧸ N.toSubgroup) (R := R) (S := FixedPoints.subalgebra R S N.toSubgroup)
          (x N)).mp (mem_normalBasisSet_iff.mp (hnb N))).2
      obtain ⟨f₀, hf₀⟩ := hsurj ⟨s, hsN⟩
      exact ⟨quotientInflate R N f₀, by
        change toFun (quotientInflate R N f₀) = s
        rw [htoFun_inflate, hf₀]⟩
  exact ⟨LinearEquiv.ofBijective φLin hbij, hφ_equiv⟩

private theorem profiniteEquivOfTraceCoherent_charFn {G R S : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsProfiniteGaloisExtension G R S]
    (x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup)
    (hcoh : IsTraceCoherent R S x)
    (hnb : ∀ N : OpenNormalSubgroup G,
      x N ∈ normalBasisSet (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup))
    (N : OpenNormalSubgroup G) :
    (profiniteEquivOfTraceCoherent x hcoh hnb).1 (LocallyConstant.charFn R N.isClopen) =
      (x N : S) := by
  classical
  let _ : Fintype (G ⧸ N.toSubgroup) := Fintype.ofFinite _
  have hchar : LocallyConstant.charFn R N.isClopen =
      quotientInflate R N (Pi.single (1 : G ⧸ N.toSubgroup) (1 : R)) :=
    (quotientInflate_piSingle_one R N).symm
  rw [hchar]
  dsimp only [profiniteEquivOfTraceCoherent, LinearEquiv.ofBijective_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  set f := quotientInflate R N (Pi.single (1 : G ⧸ N.toSubgroup) (1 : R))
  have hrep : ∀ g : LocallyConstant G R,
      ∃ (N' : OpenNormalSubgroup G) (f₀ : G ⧸ N'.toSubgroup → R), quotientInflate R N' f₀ = g :=
    fun g ↦ by
      obtain ⟨N', hright, _⟩ := exists_openNormalSubgroup_invariant_locallyConstant g
      obtain ⟨f₀, hf₀⟩ := locallyConstant_eq_quotientInflate_of_invariant N' g hright
      exact ⟨N', f₀, hf₀⟩
  let N' := (hrep f).choose
  let f₀' := (hrep f).choose_spec.choose
  have hf₀' : quotientInflate R N' f₀' = f := (hrep f).choose_spec.choose_spec
  let M : OpenNormalSubgroup G := N' ⊓ N
  have hcomp : f₀' ∘ TauCeti.QuotientGroup.mapOfLE (inf_le_left : M ≤ N') =
      Pi.single (1 : G ⧸ N.toSubgroup) (1 : R) ∘
        TauCeti.QuotientGroup.mapOfLE (inf_le_right : M ≤ N) := by
    funext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [Function.comp_apply, TauCeti.QuotientGroup.mapOfLE_mk]
    exact DFunLike.congr_fun hf₀' g
  have heq : (levelEval R S N' (x N') f₀' : S) =
      (levelEval R S N (x N) (Pi.single (1 : G ⧸ N.toSubgroup) (1 : R)) : S) := by
    rw [← levelEval_compat_of_traceCoherent R S (inf_le_left : M ≤ N')
        (isTraceCoherent_iff.mp hcoh inf_le_left) f₀',
      ← levelEval_compat_of_traceCoherent R S (inf_le_right : M ≤ N)
        (isTraceCoherent_iff.mp hcoh inf_le_right)
        (Pi.single (1 : G ⧸ N.toSubgroup) (1 : R)), hcomp]
  change (levelEval R S N' (x N') f₀' : S) = (x N : S)
  rw [heq, levelEval_apply, Finset.sum_eq_single (1 : G ⧸ N.toSubgroup)]
  · simp
  · intro q _ hq; simp [Pi.single_eq_of_ne hq]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Remark (`\label{rem:profiniteLenstra}`,
`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1084--1119, 1148--1157):
Natural bijection between trace-coherent families `(x_N)_{N ∈ U}` of normal basis generators at
the finite Galois levels and `G`-equivariant `R`-linear isomorphisms
`LocallyConstant G R ≃ₗ[R] S`, characterized by
`(x_N : S) = φ (LocallyConstant.charFn R N.isClopen)`. -/
noncomputable def traceCoherentNormalEquiv (G R S : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [IsProfiniteGaloisExtension G R S] :
    {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup //
      IsTraceCoherent R S x ∧
        ∀ N : OpenNormalSubgroup G,
          x N ∈ normalBasisSet (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup)} ≃
      {φ : LocallyConstant G R ≃ₗ[R] S //
        ∀ (σ : G) (f : LocallyConstant G R), φ (leftTranslate σ f) = σ • φ f} where
  toFun x := profiniteEquivOfTraceCoherent x.1 x.2.1 x.2.2
  invFun φ := by
    classical
    let x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup := fun N ↦
      ⟨φ.1 (LocallyConstant.charFn R N.isClopen), fun n ↦ by
        change (n : G) • φ.1 (LocallyConstant.charFn R N.isClopen) = _
        rw [← φ.2 (n : G)]
        congr 1
        ext g
        rw [leftTranslate_apply, LocallyConstant.coe_charFn]
        have hiff : (n : G)⁻¹ * g ∈ N ↔ g ∈ N :=
          ⟨fun h ↦ by
             have hmul : (n : G) * ((n : G)⁻¹ * g) ∈ N := N.mul_mem n.2 h
             simpa [mul_assoc] using hmul,
           fun h ↦ N.mul_mem (N.inv_mem n.2) h⟩
        by_cases hg : g ∈ N
        · rw [Set.indicator_of_mem (s := (N.toOpenSubgroup : Set G)) (hiff.mpr hg), Pi.one_apply,
            Set.indicator_of_mem (s := (N.toOpenSubgroup : Set G)) hg, Pi.one_apply]
        · rw [Set.indicator_of_notMem (s := (N.toOpenSubgroup : Set G)) (mt hiff.mp hg),
            Set.indicator_of_notMem (s := (N.toOpenSubgroup : Set G)) hg]⟩
    have hcoh : IsTraceCoherent R S x := by
      rw [isTraceCoherent_iff]
      intro M N hMN
      let _ : Fintype (N.toSubgroup.map (QuotientGroup.mk' M.toSubgroup)) := Fintype.ofFinite _
      apply Subtype.ext
      rw [coe_levelTrace]
      change _ = φ.1 (LocallyConstant.charFn R N.isClopen)
      rw [charFn_eq_sum_leftTranslate_openNormal R hMN, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [φ.2]
      nth_rw 1 [← QuotientGroup.out_eq' (q : G ⧸ M.toSubgroup)]
      rfl
    have hnb : ∀ N : OpenNormalSubgroup G,
        x N ∈ normalBasisSet (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup) := by
      intro N
      let _ : Fintype (G ⧸ N.toSubgroup) := Fintype.ofFinite _
      rw [mem_normalBasisSet_iff, Algebra.isNormalBasisGenerator_iff_bijective_groupFunEval]
      have hfactor (f₀ : G ⧸ N.toSubgroup → R) :
          (Algebra.groupFunEval (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup)
            (x N) f₀ : S) = φ.1 (quotientInflate R N f₀) := by
        have hf₀_sum : quotientInflate R N f₀ =
            ∑ q : G ⧸ N.toSubgroup,
              f₀ q • leftTranslate q.out (LocallyConstant.charFn R N.isClopen) := by
          have hf_eq : f₀ = ∑ q : G ⧸ N.toSubgroup, f₀ q • Pi.single q (1 : R) := by
            ext q; simp [Finset.sum_apply, Pi.single_apply]
          nth_rw 1 [hf_eq]
          rw [map_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [map_smul]
          congr 1
          nth_rw 1 [← QuotientGroup.out_eq' q]
          exact quotientInflate_piSingle R N q.out
        rw [hf₀_sum, map_sum, Algebra.groupFunEval_apply,
          show ∀ z : FixedPoints.subalgebra R S N.toSubgroup,
            (z : S) = (FixedPoints.subalgebra R S N.toSubgroup).val z from fun _ ↦ rfl,
          map_sum (FixedPoints.subalgebra R S N.toSubgroup).val]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [map_smul (FixedPoints.subalgebra R S N.toSubgroup).val, map_smul φ.1, φ.2]
        change f₀ q • ((q • x N : FixedPoints.subalgebra R S N.toSubgroup) : S) =
          f₀ q • (q.out • (x N : S))
        congr 1
        nth_rw 1 [← QuotientGroup.out_eq' q]
        rfl
      refine ⟨fun f₁ f₂ h12 ↦ ?_, fun y ↦ ?_⟩
      · have h12' : φ.1 (quotientInflate R N f₁) = φ.1 (quotientInflate R N f₂) := by
          rw [← hfactor f₁, ← hfactor f₂, h12]
        have hinf := φ.1.injective h12'
        funext q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact DFunLike.congr_fun hinf g
      · obtain ⟨f, hf⟩ := φ.1.surjective y.1
        have hleft : ∀ n ∈ N, leftTranslate n f = f := fun n hn ↦ φ.1.injective <| by
          rw [φ.2, hf]; exact y.2 ⟨n, hn⟩
        obtain ⟨f₀, hf₀⟩ := locallyConstant_eq_quotientInflate_of_invariant N f
          ((leftTranslate_eq_self_iff_right_invariant N f).mp hleft)
        exact ⟨f₀, Subtype.ext ((hfactor f₀).trans (hf₀ ▸ hf))⟩
    exact ⟨x, hcoh, hnb⟩
  left_inv x := Subtype.ext <| funext fun N ↦ Subtype.ext <|
    profiniteEquivOfTraceCoherent_charFn x.1 x.2.1 x.2.2 N
  right_inv φ := by
    classical
    apply Subtype.ext
    apply LinearEquiv.ext
    intro f
    obtain ⟨N, hright, _⟩ := exists_openNormalSubgroup_invariant_locallyConstant f
    obtain ⟨f₀, rfl⟩ := locallyConstant_eq_quotientInflate_of_invariant N f hright
    let _ : Fintype (G ⧸ N.toSubgroup) := Fintype.ofFinite _
    have hf₀_sum : quotientInflate R N f₀ =
        ∑ q : G ⧸ N.toSubgroup,
          f₀ q • leftTranslate q.out (LocallyConstant.charFn R N.isClopen) := by
      have hf_eq : f₀ = ∑ q : G ⧸ N.toSubgroup, f₀ q • Pi.single q (1 : R) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      nth_rw 1 [hf_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul]
      congr 1
      nth_rw 1 [← QuotientGroup.out_eq' q]
      exact quotientInflate_piSingle R N q.out
    rw [hf₀_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, map_smul, (profiniteEquivOfTraceCoherent _ _ _).2, φ.2,
      profiniteEquivOfTraceCoherent_charFn]

@[simp]
theorem traceCoherentNormalEquiv_apply_charFn {G R S : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [IsProfiniteGaloisExtension G R S]
    (x : {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup //
      IsTraceCoherent R S x ∧
        ∀ N : OpenNormalSubgroup G,
          x N ∈ normalBasisSet (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup)})
    (N : OpenNormalSubgroup G) :
    (traceCoherentNormalEquiv G R S x).1 (LocallyConstant.charFn R N.isClopen) = (x.1 N : S) :=
  profiniteEquivOfTraceCoherent_charFn x.1 x.2.1 x.2.2 N

@[simp]
theorem coe_traceCoherentNormalEquiv_symm_apply {G R S : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [IsProfiniteGaloisExtension G R S]
    (φ : {φ : LocallyConstant G R ≃ₗ[R] S //
      ∀ (σ : G) (f : LocallyConstant G R), φ (leftTranslate σ f) = σ • φ f})
    (N : OpenNormalSubgroup G) :
    (((traceCoherentNormalEquiv G R S).symm φ).1 N : S) =
      φ.1 (LocallyConstant.charFn R N.isClopen) := by
  rw [← traceCoherentNormalEquiv_apply_charFn ((traceCoherentNormalEquiv G R S).symm φ) N,
    Equiv.apply_symm_apply]

/-- Uniqueness characterization for `traceCoherentNormalEquiv`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1078--1080, 1148--1157): any
`G`-equivariant `R`-linear map `φ : LocallyConstant G R →ₗ[R] S` sending
`LocallyConstant.charFn R N.isClopen` to `(x.1 N : S)` for every `N : OpenNormalSubgroup G`
coincides with `(traceCoherentNormalEquiv G R S x).1.toLinearMap`. -/
theorem eq_traceCoherentNormalEquiv_of_apply_charFn {G R S : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [IsProfiniteGaloisExtension G R S]
    (x : {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup //
      IsTraceCoherent R S x ∧
        ∀ N : OpenNormalSubgroup G,
          x N ∈ normalBasisSet (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup)})
    (φ : LocallyConstant G R →ₗ[R] S)
    (hφ : ∀ (σ : G) (f : LocallyConstant G R), φ (leftTranslate σ f) = σ • φ f)
    (hchar : ∀ N : OpenNormalSubgroup G,
      φ (LocallyConstant.charFn R N.isClopen) = (x.1 N : S)) :
    φ = (traceCoherentNormalEquiv G R S x).1.toLinearMap := by
  classical
  apply LinearMap.ext
  intro f
  obtain ⟨N, hright, _⟩ := exists_openNormalSubgroup_invariant_locallyConstant f
  obtain ⟨f₀, rfl⟩ := locallyConstant_eq_quotientInflate_of_invariant N f hright
  let _ : Fintype (G ⧸ N.toSubgroup) := Fintype.ofFinite _
  have hf₀_sum : quotientInflate R N f₀ =
      ∑ q : G ⧸ N.toSubgroup,
        f₀ q • leftTranslate q.out (LocallyConstant.charFn R N.isClopen) := by
    have hf_eq : f₀ = ∑ q : G ⧸ N.toSubgroup, f₀ q • Pi.single q (1 : R) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    nth_rw 1 [hf_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul]
    congr 1
    nth_rw 1 [← QuotientGroup.out_eq' q]
    exact quotientInflate_piSingle R N q.out
  rw [hf₀_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, LinearEquiv.coe_toLinearMap, map_smul, hφ,
    (traceCoherentNormalEquiv G R S x).2, traceCoherentNormalEquiv_apply_charFn, hchar]

/-- Discrete-`ContinuousMap` form of `traceCoherentNormalEquiv`. -/
noncomputable def traceCoherentNormalContinuousEquiv (G R S : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]
    [IsProfiniteGaloisExtension G R S] :
    {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup //
      IsTraceCoherent R S x ∧
        ∀ N : OpenNormalSubgroup G,
          x N ∈ normalBasisSet (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup)} ≃
      {φ : @ContinuousMap G R _ ⊥ ≃ₗ[R] S //
        ∀ (σ : G) (f : @ContinuousMap G R _ ⊥),
          φ (leftTranslateContinuousMapDiscrete σ f) = σ • φ f} :=
  (traceCoherentNormalEquiv G R S).trans
    { toFun := fun φ ↦
        ⟨locallyConstantEquivContinuousMapDiscrete.symm.trans φ.1, fun σ f ↦ by
          change φ.1 (locallyConstantEquivContinuousMapDiscrete.symm
            (leftTranslateContinuousMapDiscrete σ f)) =
              σ • φ.1 (locallyConstantEquivContinuousMapDiscrete.symm f)
          have htr : locallyConstantEquivContinuousMapDiscrete.symm
              (leftTranslateContinuousMapDiscrete σ f) =
                leftTranslate σ (locallyConstantEquivContinuousMapDiscrete.symm f) := by
            ext τ
            simp [leftTranslate_apply, leftTranslateContinuousMapDiscrete_apply]
          rw [htr, φ.2]⟩
      invFun := fun ψ ↦
        ⟨locallyConstantEquivContinuousMapDiscrete.trans ψ.1, fun σ f ↦ by
          change ψ.1 (locallyConstantEquivContinuousMapDiscrete (leftTranslate σ f)) =
            σ • ψ.1 (locallyConstantEquivContinuousMapDiscrete f)
          rw [locallyConstantEquivContinuousMapDiscrete_leftTranslate, ψ.2]⟩
      left_inv := fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ by simp) }

@[simp]
theorem traceCoherentNormalContinuousEquiv_apply_charFn {G R S : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsProfiniteGaloisExtension G R S]
    (x : {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup //
      IsTraceCoherent R S x ∧
        ∀ N : OpenNormalSubgroup G,
          x N ∈ normalBasisSet (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup)})
    (N : OpenNormalSubgroup G) :
    (traceCoherentNormalContinuousEquiv G R S x).1
      (locallyConstantEquivContinuousMapDiscrete (LocallyConstant.charFn R N.isClopen)) =
      (x.1 N : S) := by
  change (traceCoherentNormalEquiv G R S x).1
    (locallyConstantEquivContinuousMapDiscrete.symm
      (locallyConstantEquivContinuousMapDiscrete (LocallyConstant.charFn R N.isClopen))) =
    (x.1 N : S)
  rw [LinearEquiv.symm_apply_apply, traceCoherentNormalEquiv_apply_charFn]

/-- Uniqueness characterization for `traceCoherentNormalContinuousEquiv`
(`An_infinite_completely_normal_basis_theorem_arxiv_v2.tex`, lines 1078--1080, 1148--1157): any
`G`-equivariant `R`-linear map `φ : @ContinuousMap G R _ ⊥ →ₗ[R] S` sending
`locallyConstantEquivContinuousMapDiscrete (LocallyConstant.charFn R N.isClopen)` to
`(x.1 N : S)` for every `N : OpenNormalSubgroup G` coincides with
`(traceCoherentNormalContinuousEquiv G R S x).1.toLinearMap`. -/
theorem eq_traceCoherentNormalContinuousEquiv_of_apply_charFn {G R S : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S]
    [SMulCommClass G R S] [IsProfiniteGaloisExtension G R S]
    (x : {x : ∀ N : OpenNormalSubgroup G, FixedPoints.subalgebra R S N.toSubgroup //
      IsTraceCoherent R S x ∧
        ∀ N : OpenNormalSubgroup G,
          x N ∈ normalBasisSet (G ⧸ N.toSubgroup) R (FixedPoints.subalgebra R S N.toSubgroup)})
    (φ : @ContinuousMap G R _ ⊥ →ₗ[R] S)
    (hφ : ∀ (σ : G) (f : @ContinuousMap G R _ ⊥),
      φ (leftTranslateContinuousMapDiscrete σ f) = σ • φ f)
    (hchar : ∀ N : OpenNormalSubgroup G,
      φ (locallyConstantEquivContinuousMapDiscrete (LocallyConstant.charFn R N.isClopen)) =
        (x.1 N : S)) :
    φ = (traceCoherentNormalContinuousEquiv G R S x).1.toLinearMap := by
  have hlin : φ.comp locallyConstantEquivContinuousMapDiscrete.toLinearMap =
      (traceCoherentNormalEquiv G R S x).1.toLinearMap := by
    refine eq_traceCoherentNormalEquiv_of_apply_charFn x _ (fun σ f ↦ ?_) fun N ↦ ?_
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        locallyConstantEquivContinuousMapDiscrete_leftTranslate, hφ]
    · exact hchar N
  apply LinearMap.ext
  intro f
  obtain ⟨f₀, rfl⟩ := locallyConstantEquivContinuousMapDiscrete.surjective f
  change φ (locallyConstantEquivContinuousMapDiscrete f₀) =
    (traceCoherentNormalEquiv G R S x).1
      (locallyConstantEquivContinuousMapDiscrete.symm
        (locallyConstantEquivContinuousMapDiscrete f₀))
  rw [LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun hlin f₀

end NormalBijection

end Papers.arxiv_2610_22247
