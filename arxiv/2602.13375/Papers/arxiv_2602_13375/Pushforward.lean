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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.ContinuousMap.CocompactMap
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.LocallyConstant.Basic

import TauCeti.Topology.SeparatedMap

/-!
# Compactly Supported Locally Constant Functions and Fiber-Sum Pushforward

This module formalizes Section 2 of
`melodia-groupoid-homology-arxiv.tex` (`arXiv:2602.13375` v3)
directly on Mathlib's `C_c(Y, M)` in Lean with standard Lean axioms:

1. **Discrete-valued compactly supported functions**:
   `cc_isLocallyConstant`, `cc_tsupport_eq_support`, `cc_isCompact_support`, and
   `cc_locallyConstantEquiv`.
2. **Fiber-sum pushforward along a local homeomorphism**:
   `fiberPushforward`, `fiberPushforwardHom`, and their evaluation, congruence, identity,
   composition, linearity, and homeomorphism laws, proving local constancy and compact support
   directly via Melodia's disjoint-neighborhood and complement-closure argument.
3. **Section 2 recalls**: `compactlySupported_int_locallyConstant_fiberSum`, `lem_pushforward`, and
   `lem_pushforward_homeomorph`.

## Main declarations

- `Papers.arxiv_2602_13375.cc_isLocallyConstant`,
  `Papers.arxiv_2602_13375.cc_tsupport_eq_support`,
  `Papers.arxiv_2602_13375.cc_isCompact_support`,
  `Papers.arxiv_2602_13375.cc_locallyConstantEquiv`.
- `Papers.arxiv_2602_13375.fiberPushforward`, `Papers.arxiv_2602_13375.fiberPushforwardHom`.
- `Papers.arxiv_2602_13375.compactlySupported_int_locallyConstant_fiberSum`,
  `Papers.arxiv_2602_13375.lem_pushforward`,
  `Papers.arxiv_2602_13375.lem_pushforward_homeomorph`.

## Source correspondence

- Source file: `melodia-groupoid-homology-arxiv.tex`
  (`arXiv:2602.13375v3`)
  - `\label{def:Cc}` (lines 409--422): `cc_isLocallyConstant`, `cc_isCompact_support`,
    `cc_locallyConstantEquiv`, `compactlySupported_int_locallyConstant_fiberSum`.
  - `\label{lem:pushforward}` (lines 424--491): `fiberPushforward`, `fiberPushforwardHom`,
    `lem_pushforward`, `lem_pushforward_homeomorph`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_13375

open Set Topology
open scoped CompactlySupported

section DiscreteCompactlySupported

variable {Y M : Type*} [TopologicalSpace Y] [Zero M] [TopologicalSpace M] [DiscreteTopology M]

/-- Every compactly supported continuous map into a discrete space is locally constant. -/
theorem cc_isLocallyConstant (f : C_c(Y, M)) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_continuous f).mpr f.continuous

/-- For a continuous map into a discrete space, the topological support coincides with the
set-theoretic support. -/
theorem cc_tsupport_eq_support (f : C_c(Y, M)) : tsupport f = Function.support f :=
  ((isClosed_discrete ({0}ᶜ : Set M)).preimage f.continuous).closure_eq

/-- For a discrete codomain, `Function.support f` is compact for every `f : C_c(Y, M)`. -/
theorem cc_isCompact_support (f : C_c(Y, M)) : IsCompact (Function.support f) :=
  cc_tsupport_eq_support f ▸ f.hasCompactSupport.isCompact

variable (Y M) in
/-- Equivalence between `C_c(Y, M)` and locally constant functions `Y → M` with compact support
when `M` is discrete. -/
noncomputable def cc_locallyConstantEquiv :
    C_c(Y, M) ≃ {f : Y → M // IsLocallyConstant f ∧ IsCompact (Function.support f)} where
  toFun f := ⟨f, cc_isLocallyConstant f, cc_isCompact_support f⟩
  invFun g :=
    ⟨⟨g.1, g.2.1.continuous⟩, by
      have hcl : IsClosed (Function.support g.1) :=
        (isClosed_discrete ({0}ᶜ : Set M)).preimage g.2.1.continuous
      simpa [HasCompactSupport, tsupport, hcl.closure_eq] using g.2.2⟩
  left_inv f := CompactlySupportedContinuousMap.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

/-- Definitional unfolding of `cc_locallyConstantEquiv`. -/
theorem cc_locallyConstantEquiv_def (f : C_c(Y, M)) :
    (cc_locallyConstantEquiv Y M f).1 = f := by rfl

/-- Applying `cc_locallyConstantEquiv` returns the underlying function. -/
@[simp, grind =]
theorem cc_locallyConstantEquiv_apply (f : C_c(Y, M)) :
    (cc_locallyConstantEquiv Y M f).1 = f := by rfl

/-- Applying the inverse of `cc_locallyConstantEquiv` returns the underlying function. -/
@[simp, grind =]
theorem cc_locallyConstantEquiv_symm_apply
    (g : {f : Y → M // IsLocallyConstant f ∧ IsCompact (Function.support f)}) (y : Y) :
    (cc_locallyConstantEquiv Y M).symm g y = g.1 y := by rfl

end DiscreteCompactlySupported

section FiberPushforward

private theorem finite_fiber_inter_support {Y Z M : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] [Zero M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) (z : Z) :
    (p ⁻¹' {z} ∩ Function.support f).Finite :=
  hp.isLocallyInjective.finite_preimage_singleton_inter
    ((cc_isCompact_support f).inter_left (isClosed_singleton.preimage hp.continuous))

private theorem isLocallyConstant_fiberSum {Y Z M : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M]
    [DiscreteTopology M] {p : Y → Z} (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) :
    IsLocallyConstant (fun z : Z ↦ ∑ᶠ y ∈ p ⁻¹' {z}, f y) := by
  classical
  refine (IsLocallyConstant.iff_exists_open _).mpr fun z ↦ ?_
  let K : Set Y := Function.support f
  have hK_comp : IsCompact K := cc_isCompact_support f
  have hF : (p ⁻¹' {z} ∩ K).Finite := finite_fiber_inter_support hp f z
  obtain ⟨U, hUo, hUy, hUinj, hUdisj⟩ :=
    hp.isLocallyInjective.exists_isOpen_injOn_pairwiseDisjoint hF
  let V (y : Y) : Set Y := U y ∩ (f ⁻¹' {f y})
  have hVo (y : Y) : IsOpen (V y) :=
    (hUo y).inter ((cc_isLocallyConstant f).isOpen_fiber (f y))
  have hVy (y : Y) : y ∈ V y := ⟨hUy y, rfl⟩
  have hVinj (y : Y) : Set.InjOn p (V y) := (hUinj y).mono Set.inter_subset_left
  have hVdisj : (p ⁻¹' {z} ∩ K).PairwiseDisjoint V :=
    hUdisj.mono fun _ ↦ Set.inter_subset_left
  let K' : Set Y := K \ ⋃ y ∈ hF.toFinset, V y
  have hK'_comp : IsCompact K' :=
    hK_comp.of_isClosed_subset
      (hK_comp.isClosed.sdiff (isOpen_biUnion fun y _ ↦ hVo y)) Set.sdiff_subset
  have hz_not_pK' : z ∉ p '' K' := by
    rintro ⟨y, ⟨hyK, hy_not⟩, hyz⟩
    have hyF : y ∈ hF.toFinset := hF.mem_toFinset.mpr ⟨hyz, hyK⟩
    exact hy_not (Set.mem_biUnion hyF (hVy y))
  have hpK'_closed : IsClosed (p '' K') := (hK'_comp.image hp.continuous).isClosed
  let W' : Set Z := (p '' K')ᶜ ∩ ⋂ y ∈ hF.toFinset, p '' V y
  have hW'_open : IsOpen W' :=
    hpK'_closed.isOpen_compl.inter
      (isOpen_biInter_finset fun y _ ↦ hp.isOpenMap _ (hVo y))
  have hz_W' : z ∈ W' := by
    refine ⟨hz_not_pK', Set.mem_iInter₂.mpr fun y hy ↦ ?_⟩
    exact ⟨y, hVy y, (hF.mem_toFinset.mp hy).1⟩
  refine ⟨W', hW'_open, hz_W', fun z' hz' ↦ ?_⟩
  have h_ex (y : Y) (hy : y ∈ hF.toFinset) : ∃ y' ∈ V y, p y' = z' := by
    simpa [Set.mem_image] using Set.mem_iInter₂.mp hz'.2 y hy
  let σ (y : Y) : Y :=
    if hy : y ∈ hF.toFinset then Classical.choose (h_ex y hy) else y
  have hσ_mem {y : Y} (hy : y ∈ hF.toFinset) : σ y ∈ V y := by
    dsimp only [σ]
    split_ifs
    exact (Classical.choose_spec (h_ex y hy)).1
  have hσ_p {y : Y} (hy : y ∈ hF.toFinset) : p (σ y) = z' := by
    dsimp only [σ]
    split_ifs
    exact (Classical.choose_spec (h_ex y hy)).2
  have hσ_inj : Set.InjOn σ (hF.toFinset : Set Y) := by
    intro y₁ hy₁ y₂ hy₂ heq
    by_contra hne
    have hdisj := hVdisj (hF.mem_toFinset.mp hy₁) (hF.mem_toFinset.mp hy₂) hne
    exact Set.disjoint_left.mp hdisj (hσ_mem hy₁) (heq ▸ hσ_mem hy₂)
  let t : Finset Y := hF.toFinset.image σ
  have ht_inter : p ⁻¹' {z'} ∩ Function.support f = (t : Set Y) ∩ Function.support f := by
    ext y'
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
      Finset.mem_image, t]
    constructor
    · rintro ⟨hp', hf'⟩
      have hy'K' : y' ∉ K' := fun h ↦ hz'.1 ⟨y', h, hp'⟩
      have hy'U : y' ∈ ⋃ y ∈ hF.toFinset, V y := by
        by_contra hnot
        exact hy'K' ⟨hf', hnot⟩
      obtain ⟨y, hy, hy'V⟩ := Set.mem_iUnion₂.mp hy'U
      have hy'_eq : y' = σ y := hVinj y hy'V (hσ_mem hy) (hp'.trans (hσ_p hy).symm)
      exact ⟨⟨y, hy, hy'_eq.symm⟩, hf'⟩
    · rintro ⟨⟨y, hy, rfl⟩, hf'⟩
      exact ⟨hσ_p hy, hf'⟩
  have hz_inter : p ⁻¹' {z} ∩ Function.support f = (hF.toFinset : Set Y) ∩ Function.support f := by
    ext y
    simp [K]
  rw [finsum_mem_eq_sum_of_inter_support_eq f ht_inter,
    finsum_mem_eq_sum_of_inter_support_eq f hz_inter, Finset.sum_image hσ_inj]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  exact (hσ_mem hy).2

private theorem hasCompactSupport_fiberSum {Y Z M : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M]
    [DiscreteTopology M] {p : Y → Z} (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) :
    HasCompactSupport (fun z : Z ↦ ∑ᶠ y ∈ p ⁻¹' {z}, f y) := by
  let g : Z → M := fun z ↦ ∑ᶠ y ∈ p ⁻¹' {z}, f y
  change HasCompactSupport g
  have hlc : IsLocallyConstant g := isLocallyConstant_fiberSum hp f
  have hsub : Function.support g ⊆ p '' Function.support f := by
    intro z hz
    by_contra hnot
    have hz0 : g z = 0 := finsum_mem_eq_zero_of_forall_eq_zero fun y hy ↦ by
      by_contra hfy
      exact hnot ⟨y, hfy, hy⟩
    exact hz hz0
  have hcl : IsClosed (Function.support g) :=
    (isClosed_discrete ({0}ᶜ : Set M)).preimage hlc.continuous
  have hcomp_img : IsCompact (p '' Function.support f) :=
    (cc_isCompact_support f).image hp.continuous
  have hcomp_supp : IsCompact (Function.support g) :=
    hcomp_img.of_isClosed_subset hcl hsub
  simpa [HasCompactSupport, tsupport, hcl.closure_eq] using hcomp_supp

/-- Fiber-sum pushforward `p_* f : C_c(Z, M)` along a local homeomorphism `p : Y → Z` between
Hausdorff spaces. -/
noncomputable def fiberPushforward {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) : C_c(Z, M) :=
  ⟨⟨fun z ↦ ∑ᶠ y ∈ p ⁻¹' {z}, f y, (isLocallyConstant_fiberSum hp f).continuous⟩,
    hasCompactSupport_fiberSum hp f⟩

/-- Pointwise fiber-sum formula for `fiberPushforward`. -/
theorem fiberPushforward_apply {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) (z : Z) :
    fiberPushforward hp f z = ∑ᶠ y ∈ p ⁻¹' {z}, f y := by rfl

/-- `fiberPushforward` depends only on the underlying function `p : Y → Z`. -/
theorem fiberPushforward_congr {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p₁ p₂ : Y → Z} (hp₁ : IsLocalHomeomorph p₁) (hp₂ : IsLocalHomeomorph p₂)
    (hp_eq : ∀ y, p₁ y = p₂ y) (f : C_c(Y, M)) :
    fiberPushforward hp₁ f = fiberPushforward hp₂ f := by
  ext z
  have hpre : p₁ ⁻¹' {z} = p₂ ⁻¹' {z} := Set.ext fun y ↦ by simp [hp_eq y]
  simp only [fiberPushforward_apply, hpre]

/-- Pushing forward along the identity map leaves `f` unchanged. -/
@[simp]
theorem fiberPushforward_id {Y M : Type*} [TopologicalSpace Y] [T2Space Y] [AddCommMonoid M]
    [TopologicalSpace M] [DiscreteTopology M] (hid : IsLocalHomeomorph (id : Y → Y))
    (f : C_c(Y, M)) :
    fiberPushforward hid f = f := by
  ext y
  rw [fiberPushforward_apply]
  have hpre : (id : Y → Y) ⁻¹' {y} = {y} := rfl
  rw [hpre, finsum_mem_singleton]

/-- Functoriality of `fiberPushforward` under composition of local homeomorphisms. -/
theorem fiberPushforward_comp {Y Z W M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [T2Space Y] [T2Space Z] [T2Space W] [AddCommMonoid M]
    [TopologicalSpace M] [DiscreteTopology M] {p : Y → Z} {q : Z → W}
    (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q) (f : C_c(Y, M)) :
    fiberPushforward (hq.comp hp) f = fiberPushforward hq (fiberPushforward hp f) := by
  ext w
  rw [fiberPushforward_apply, fiberPushforward_apply]
  let K : Set Y := Function.support f
  let T : Set Z := q ⁻¹' {w} ∩ p '' K
  have hT_fin : T.Finite :=
    hq.isLocallyInjective.finite_preimage_singleton_inter
      (((cc_isCompact_support f).image hp.continuous).inter_left
        (isClosed_singleton.preimage hq.continuous))
  have hT_disj : T.PairwiseDisjoint (fun z ↦ p ⁻¹' {z} ∩ K) := by
    intro z₁ _ z₂ _ hne
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
    exact hy₁.1.symm.trans hy₂.1
  have h_part : (q ∘ p) ⁻¹' {w} ∩ K = ⋃ z ∈ T, (p ⁻¹' {z} ∩ K) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
      Set.mem_iUnion, T]
    constructor
    · rintro ⟨hqpy, hyK⟩
      exact ⟨p y, ⟨hqpy, ⟨y, hyK, rfl⟩⟩, rfl, hyK⟩
    · rintro ⟨z, ⟨hqz, _⟩, hpz, hyK⟩
      exact ⟨hpz.symm ▸ hqz, hyK⟩
  have h_eq1 : ∑ᶠ y ∈ (q ∘ p) ⁻¹' {w}, f y = ∑ᶠ y ∈ (q ∘ p) ⁻¹' {w} ∩ K, f y :=
    (finsum_mem_inter_support f _).symm
  rw [h_eq1, h_part,
    finsum_mem_biUnion hT_disj hT_fin fun z _ ↦ finite_fiber_inter_support hp f z]
  have h_inner :
      ∑ᶠ z ∈ T, ∑ᶠ y ∈ p ⁻¹' {z} ∩ K, f y = ∑ᶠ z ∈ T, fiberPushforward hp f z := by
    refine finsum_mem_congr rfl fun z _ ↦ ?_
    rw [fiberPushforward_apply]
    exact finsum_mem_inter_support f (p ⁻¹' {z})
  rw [h_inner]
  refine finsum_mem_inter_support_eq (fiberPushforward hp f) T (q ⁻¹' {w}) ?_
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Function.mem_support, T]
  constructor
  · rintro ⟨⟨hqz, _⟩, hnz⟩
    exact ⟨hqz, hnz⟩
  · rintro ⟨hqz, hnz⟩
    refine ⟨⟨hqz, ?_⟩, hnz⟩
    by_contra hnot
    exact hnz (finsum_mem_eq_zero_of_forall_eq_zero fun y hy ↦ by
      by_contra hfy; exact hnot ⟨y, hfy, hy⟩)

/-- Pushing forward the zero map yields zero. -/
@[simp]
theorem fiberPushforward_zero {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) :
    fiberPushforward hp (0 : C_c(Y, M)) = 0 := by
  ext z
  simp [fiberPushforward_apply]

/-- `fiberPushforward` is additive. -/
@[simp]
theorem fiberPushforward_add {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) (f g : C_c(Y, M)) :
    fiberPushforward hp (f + g) = fiberPushforward hp f + fiberPushforward hp g := by
  ext z
  simp only [fiberPushforward_apply, CompactlySupportedContinuousMap.add_apply]
  exact finsum_mem_add_distrib'
    (finite_fiber_inter_support hp f z) (finite_fiber_inter_support hp g z)

/-- Pointwise formula for `fiberPushforward` along a homeomorphism. -/
@[simp]
theorem fiberPushforward_homeomorph_apply {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    (e : Y ≃ₜ Z) (f : C_c(Y, M)) (z : Z) :
    fiberPushforward e.isLocalHomeomorph f z = f (e.symm z) := by
  rw [fiberPushforward_apply]
  have hpre : (e : Y → Z) ⁻¹' {z} = {e.symm z} :=
    Set.ext fun y ↦ by simp [e.eq_symm_apply]
  rw [hpre, finsum_mem_singleton]

/-- Along a homeomorphism `e : Y ≃ₜ Z`, `fiberPushforward` equals pullback along `e.symm`. -/
theorem fiberPushforward_homeomorph {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    (e : Y ≃ₜ Z) (f : C_c(Y, M)) :
    fiberPushforward e.isLocalHomeomorph f = f.comp e.symm.toCocompactMap := by
  ext z
  exact fiberPushforward_homeomorph_apply e f z

/-- Bundled additive monoid homomorphism `C_c(Y, M) →+ C_c(Z, M)` induced by `fiberPushforward`. -/
noncomputable def fiberPushforwardHom {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) : C_c(Y, M) →+ C_c(Z, M) where
  toFun := fiberPushforward hp
  map_zero' := fiberPushforward_zero hp
  map_add' := fiberPushforward_add hp

/-- Evaluating `fiberPushforwardHom` yields `fiberPushforward`. -/
@[simp]
theorem fiberPushforwardHom_apply {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) :
    fiberPushforwardHom hp f = fiberPushforward hp f := by rfl

/-- Congruence of `fiberPushforwardHom` under pointwise equality of local homeomorphisms. -/
theorem fiberPushforwardHom_congr {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p₁ p₂ : Y → Z} (hp₁ : IsLocalHomeomorph p₁) (hp₂ : IsLocalHomeomorph p₂)
    (hp_eq : ∀ y, p₁ y = p₂ y) :
    fiberPushforwardHom (M := M) hp₁ = fiberPushforwardHom (M := M) hp₂ :=
  AddMonoidHom.ext (fiberPushforward_congr hp₁ hp₂ hp_eq)

/-- `fiberPushforwardHom` sends the identity map to `AddMonoidHom.id`. -/
@[simp]
theorem fiberPushforwardHom_id {Y M : Type*} [TopologicalSpace Y] [T2Space Y] [AddCommMonoid M]
    [TopologicalSpace M] [DiscreteTopology M] (hid : IsLocalHomeomorph (id : Y → Y)) :
    fiberPushforwardHom (M := M) hid = AddMonoidHom.id C_c(Y, M) :=
  AddMonoidHom.ext (fiberPushforward_id hid)

/-- Functoriality of `fiberPushforwardHom` under composition. -/
theorem fiberPushforwardHom_comp {Y Z W M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [T2Space Y] [T2Space Z] [T2Space W] [AddCommMonoid M]
    [TopologicalSpace M] [DiscreteTopology M] {p : Y → Z} {q : Z → W}
    (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q) :
    fiberPushforwardHom (M := M) (hq.comp hp) =
      (fiberPushforwardHom (M := M) hq).comp (fiberPushforwardHom (M := M) hp) :=
  AddMonoidHom.ext (fiberPushforward_comp hp hq)

end FiberPushforward

section Section2Recalls

/-- Characterization of `C_c(Y, ℤ)` as locally constant compactly supported functions together
with the finite fiber-sum formula for `fiberPushforward` along a local homeomorphism between
Hausdorff spaces. -/
theorem compactlySupported_int_locallyConstant_fiberSum {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Y] [T2Space Z] {p : Y → Z} (hp : IsLocalHomeomorph p)
    (f : C_c(Y, ℤ)) (z : Z) :
    (cc_locallyConstantEquiv Y ℤ f).1 = f ∧
      IsLocallyConstant f ∧ IsCompact (Function.support f) ∧
      (p ⁻¹' {z} ∩ Function.support f).Finite ∧
      fiberPushforward hp f z = ∑ᶠ y ∈ p ⁻¹' {z}, f y :=
  ⟨cc_locallyConstantEquiv_apply f, cc_isLocallyConstant f, cc_isCompact_support f,
    finite_fiber_inter_support hp f z, fiberPushforward_apply hp f z⟩

/-- Pushforward lemma: `p_* f` is locally constant with compact
support, and pushforward is covariant under composition: `(q ∘ p)_* = q_* ∘ p_*`. -/
theorem lem_pushforward {Y Z W : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [T2Space Y] [T2Space Z] [T2Space W]
    {p : Y → Z} {q : Z → W} (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q) :
    (∀ f : C_c(Y, ℤ),
      IsLocallyConstant (fiberPushforward hp f) ∧
        IsCompact (Function.support (fiberPushforward hp f))) ∧
    fiberPushforwardHom (M := ℤ) (hq.comp hp) =
      (fiberPushforwardHom (M := ℤ) hq).comp (fiberPushforwardHom (M := ℤ) hp) :=
  ⟨fun f ↦ ⟨cc_isLocallyConstant (fiberPushforward hp f),
      cc_isCompact_support (fiberPushforward hp f)⟩,
    fiberPushforwardHom_comp hp hq⟩

/-- Homeomorphism case of the pushforward lemma: along a homeomorphism
`e : Y ≃ₜ Z`, fiber-sum pushforward coincides with pullback along `e.symm`. -/
theorem lem_pushforward_homeomorph {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] (e : Y ≃ₜ Z) (f : C_c(Y, ℤ)) :
    fiberPushforward e.isLocalHomeomorph f = f.comp e.symm.toCocompactMap ∧
      ∀ z : Z, fiberPushforward e.isLocalHomeomorph f z = f (e.symm z) :=
  ⟨fiberPushforward_homeomorph e f, fiberPushforward_homeomorph_apply e f⟩

end Section2Recalls

end Papers.arxiv_2602_13375
