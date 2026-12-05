module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Akin, "Realizing Arbitrary Depth",
   arXiv:2606.01499v2, https://arxiv.org/abs/2606.01499v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01499.Attachment
public import Papers.arxiv_2606_01499.PointedUnion
public import Papers.arxiv_2606_01499.SimpleSystems
public import Papers.arxiv_2606_01499.StretchedSuspension

/-!
# Preservation of Simple and Totally Simple Systems Under Constructions

This module formalizes Theorem `theo3.04` from Section 4 of Ethan Akin,
*Realizing Arbitrary Depth* (`arXiv:2606.01499v2`), establishing how simple systems (`IsSimple`),
totally simple systems (`IsTotallySimple`), transfinite Birkhoff hierarchies (`transfiniteBL`),
and Birkhoff depth (`depthBL`) behave under the paper's three constructions:

1. **Takens attachment** (`AttachmentSpace`, `attachmentHomeo`): attaches a full asymptotic chain
   to a countable compact metrizable system $(X, f)$ with fixed unique recurrent point $e$. The
   resulting system $(aX, af)$ is simple with $z(aX) = X \times \{*\}$, and if $(X, f)$ is totally
   simple then $(aX, af)$ is totally simple with $\theta(aX) = 1 + \theta(X)$.
2. **Stretched suspension** (`StretchedSpace`, `stretchedHomeo`, and `TrivialStretchedSpace`,
   `trivialStretchedHomeo`): if $(X, f)$ is simple, then $(sX, sf)$ is simple with
   $z(sX) = s(z(X))$; if $(X, f)$ is totally simple, then $(sX, sf)$ is totally simple with
   $\theta(sX) = \theta(X) + 1$ (and for the trivial one-point system, the stretched suspension is
   conjugate to $\mathbb{Z}^*$, which is totally simple of depth $1$).
3. **Pointed union** (`PointedUnion`, `pointedUnionHomeo`): for a countably indexed family
   $(X_i, f_i)$ of simple systems, the pointed union $\bigvee_i (X_i, f_i)$ is simple with
   $z(\bigvee_i X_i) = \bigvee_i z(X_i)$; if each summand is totally simple, the pointed union is
   totally simple with $\theta(\bigvee_i X_i) = \sup_i \theta(X_i)$.

## Main declarations

- `isSimple_attachmentHomeo`, `blStep_attachmentHomeo`, `transfiniteBL_attachmentHomeo_one_add`,
  `isTotallySimple_attachmentHomeo`, `depthBL_attachmentHomeo_eq`: part (a).
- `isSimple_zStarShift`, `isTotallySimple_zStarShift`, `depthBL_zStarShift_eq`,
  `isSimple_trivialStretchedHomeo`, `isTotallySimple_trivialStretchedHomeo`,
  `depthBL_trivialStretchedHomeo_eq`, `isSimple_stretchedHomeo`, `blStep_stretchedHomeo`,
  `transfiniteBL_stretchedHomeo_le`, `transfiniteBL_stretchedHomeo_succ_depthBL`,
  `isTotallySimple_stretchedHomeo`, `depthBL_stretchedHomeo_eq`: part (b).
- `isSimple_pointedUnionHomeo`, `transfiniteBL_pointedUnionHomeo`,
  `isTotallySimple_pointedUnionHomeo`, `depthBL_pointedUnionHomeo_eq`: part (c).

## Source correspondence

Corresponds to `Arbitrary_Depth-2026-rev2.tex`:

- `theo3.04`(a): `isSimple_attachmentHomeo`, `blStep_attachmentHomeo`,
  `isTotallySimple_attachmentHomeo`, `depthBL_attachmentHomeo_eq`.
- `theo3.04`(b): `isSimple_stretchedHomeo`, `blStep_stretchedHomeo`,
  `isTotallySimple_stretchedHomeo`, `depthBL_stretchedHomeo_eq`, together with
  `isTotallySimple_trivialStretchedHomeo` and `depthBL_trivialStretchedHomeo_eq`.
- `theo3.04`(c): `isSimple_pointedUnionHomeo`, `transfiniteBL_pointedUnionHomeo`,
  `isTotallySimple_pointedUnionHomeo`, `depthBL_pointedUnionHomeo_eq`.

-/

@[expose] public section

namespace Papers.arxiv_2606_01499

open Set Filter TopologicalSpace Ordinal
open scoped Topology OnePoint

universe u

private lemma omegaLimitSet_fixedPt {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : X → X} {e : X} (he : f e = e) : omegaLimitSet f e = {e} := by
  ext y
  rw [mem_omegaLimitSet_iff_isOpen, mem_singleton_iff]
  constructor
  · intro hy
    by_contra hne
    rcases t2_separation hne with ⟨U, V, hUo, _, hyU, heV, hdisj⟩
    rcases hy U hUo hyU 0 with ⟨n, _, hfn⟩
    rw [Function.IsFixedPt.iterate he n] at hfn
    exact hdisj.notMem_of_mem_left hfn heV
  · rintro rfl U _ heU N
    exact ⟨N, le_rfl, by rwa [Function.IsFixedPt.iterate he N]⟩

private def univHomeoBL {Y : Type u} [TopologicalSpace Y] (g : Y ≃ₜ Y) :
    Y ≃ₜ ↥(transfiniteBL g 0) where
  toFun y := ⟨y, by rw [transfiniteBL_def, transfiniteSet_zero]; exact mem_univ y⟩
  invFun y := y.1
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id.subtype_mk
    (fun y ↦ by rw [transfiniteBL_def, transfiniteSet_zero]; exact mem_univ y)
  continuous_invFun := continuous_subtype_val

private def setCongrHomeo {Y : Type*} [TopologicalSpace Y] {A B : Set Y} (h : A = B) :
    A ≃ₜ B where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk (fun x ↦ h ▸ x.2)
  continuous_invFun := continuous_subtype_val.subtype_mk (fun y ↦ h.symm ▸ y.2)

section AttachmentPreservation

/-- Canonical homeomorphism $X \simeqₜ \mathrm{range}(\mathrm{attachmentEmbed}\ x)$. -/
def attachmentEmbedEquiv {X : Type*} [TopologicalSpace X] (x : ℤ → X) :
    X ≃ₜ Set.range (attachmentEmbed x) where
  toFun y := ⟨attachmentEmbed x y, mem_range_self y⟩
  invFun p := p.1.1.1
  left_inv _ := rfl
  right_inv p := by
    rcases p.2 with ⟨y, hy⟩
    apply Subtype.ext
    change attachmentEmbed x p.1.1.1 = p.1
    rw [← hy]
    rfl
  continuous_toFun := (continuous_attachmentEmbed x).subtype_mk _
  continuous_invFun := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- Under `attachmentEmbedEquiv`, `attachmentEmbed x y` is the underlying point. -/
@[simp]
lemma coe_attachmentEmbedEquiv {X : Type*} [TopologicalSpace X] (x : ℤ → X) (y : X) :
    (attachmentEmbedEquiv x y : AttachmentSpace x) = attachmentEmbed x y :=
  rfl

/-- `Set.range (attachmentEmbed x)` is closed and invariant under `attachmentHomeo f hx`. -/
theorem isClosedInvariant_range_attachmentEmbed {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] (f : X ≃ₜ X) {x : ℤ → X} (hx : IsAsymptoticChain f x) :
    IsClosedInvariant (attachmentHomeo f hx) (Set.range (attachmentEmbed x)) := by
  refine ⟨isClosed_range_attachmentEmbed x, ?_⟩
  ext p
  simp only [mem_image, mem_range, exists_exists_eq_and, attachmentHomeo_attachmentEmbed]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨f y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨f.symm y, by simpa using hy⟩⟩

/-- Intertwining of `attachmentEmbedEquiv x` with `f` and the restriction of `attachmentHomeo`. -/
theorem attachmentEmbedEquiv_conj {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) {x : ℤ → X} (hx : IsAsymptoticChain f x) (y : X) :
    attachmentEmbedEquiv x (f y) =
      restrictHomeo (attachmentHomeo f hx) (isClosedInvariant_range_attachmentEmbed f hx).2
        (attachmentEmbedEquiv x y) :=
  rfl

/-- If $X$ is countable and $e$ is a fixed point which is the unique recurrent point of $f$,
then for any full asymptotic chain $x$, $(aX, af)$ is simple with basepoint `(e, ∞)`. -/
theorem isSimple_attachmentHomeo {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [Countable X] {f : X ≃ₜ X} {e : X} (he : f e = e)
    (hrec : Dynamics.recurrentSet f = {e}) {x : ℤ → X} (hx : IsFullAsymptoticChain f x) :
    IsSimple (attachmentHomeo f hx.1) (attachmentEmbed x e) := by
  let af := attachmentHomeo f hx.1
  let ae := attachmentEmbed x e
  have hae : af ae = ae := by simp [af, ae, he]
  refine ⟨countable_attachmentSpace x, hae, ?_, fun p hp ↦ ?_⟩
  · ext p
    rw [Dynamics.mem_recurrentSet_iff, mem_singleton_iff]
    constructor
    · intro hp
      have hnw : p ∈ Dynamics.nonwanderingSet af :=
        Dynamics.recurrentSet_subset_nonwanderingSet af hp
      rw [nonwanderingSet_attachmentHomeo_eq f hx] at hnw
      rcases hnw with ⟨y, rfl⟩
      have hy_rec : y ∈ Dynamics.recurrentSet f := by
        rw [Dynamics.mem_recurrentSet_iff, isRecurrentPt_iff_mem_omegaLimitSet,
          mem_omegaLimitSet_iff_isOpen]
        intro U hUo hyU N
        rcases (isEmbedding_attachmentEmbed x).isInducing.isOpen_iff.mp hUo with ⟨W, hWo, hWU⟩
        have hyW : attachmentEmbed x y ∈ W := by rw [← mem_preimage, hWU]; exact hyU
        rcases mem_omegaLimitSet_iff_isOpen.mp
            (isRecurrentPt_iff_mem_omegaLimitSet.mp hp) W hWo hyW N with ⟨n, hnN, hfn⟩
        refine ⟨n, hnN, ?_⟩
        rw [attachmentHomeo_iterate_attachmentEmbed] at hfn
        exact hWU ▸ hfn
      rw [hrec, mem_singleton_iff] at hy_rec
      rw [hy_rec]
    · rintro rfl
      exact Dynamics.uniformlyRecurrentSet_subset_recurrentSet af
        (Dynamics.periodicPts_subset_uniformlyRecurrentSet af ⟨1, Nat.one_pos, hae⟩)
  · rcases attachmentEmbed_or_attachmentPoint p with ⟨y, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨attachmentPoint x 0, isOpen_singleton_attachmentPoint x 0, ?_⟩
      rw [omegaLimitSet_attachmentHomeo_attachmentPoint f hx 0]
      exact mem_range_self y
    · exact False.elim (hp (isOpen_singleton_attachmentPoint x k))

/-- Corollary of `isSimple_attachmentHomeo` when `(X, f)` is simple. -/
theorem IsSimple.attachmentHomeo {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] {f : X ≃ₜ X} {e : X} (hf : IsSimple f e) {x : ℤ → X}
    (hx : IsFullAsymptoticChain f x) :
    IsSimple (attachmentHomeo f hx.1) (attachmentEmbed x e) := by
  have _ := hf.countable
  exact isSimple_attachmentHomeo hf.fix_base hf.recurrentSet_eq hx

/-- Under the hypotheses of `isSimple_attachmentHomeo`,
`blStep (attachmentHomeo f hx.1) Set.univ = Set.range (attachmentEmbed x)`. -/
theorem blStep_attachmentHomeo {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [Countable X] {f : X ≃ₜ X} {e : X} (he : f e = e)
    (hrec : Dynamics.recurrentSet f = {e}) {x : ℤ → X} (hx : IsFullAsymptoticChain f x) :
    blStep (attachmentHomeo f hx.1) Set.univ = Set.range (attachmentEmbed x) := by
  have hsimp := isSimple_attachmentHomeo he hrec hx
  have heqs := hsimp.blStep_eq_blPMStep_eq_nwStep
  rw [heqs.1, heqs.2, nwStep_univ, nonwanderingSet_attachmentHomeo_eq f hx]

/-- For every ordinal $\alpha$, the stage `1 + α` of the Birkhoff hierarchy of `attachmentHomeo`
is the embedded image of `transfiniteBL f α`. -/
theorem transfiniteBL_attachmentHomeo_one_add {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [Countable X] {f : X ≃ₜ X} {e : X} (he : f e = e)
    (hrec : Dynamics.recurrentSet f = {e}) {x : ℤ → X} (hx : IsFullAsymptoticChain f x)
    (α : Ordinal.{u}) :
    transfiniteBL (attachmentHomeo f hx.1) (1 + α) =
      attachmentEmbed x '' transfiniteBL f α := by
  let af := attachmentHomeo f hx.1
  let hR := isClosedInvariant_range_attachmentEmbed f hx.1
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [add_zero, transfiniteBL_def, ← zero_add (1 : Ordinal.{u}), transfiniteSet_add_one,
      transfiniteSet_zero, blStep_attachmentHomeo he hrec hx, transfiniteBL_def,
      transfiniteSet_zero, Set.image_univ]
  | add_one γ ih =>
    rw [← add_assoc, transfiniteBL_def, transfiniteSet_add_one, ← transfiniteBL_def, ih]
    change blStep af (attachmentEmbed x '' transfiniteBL f γ) =
      attachmentEmbed x '' transfiniteBL f (γ + 1)
    rw [transfiniteBL_def f (γ + 1), transfiniteSet_add_one (blStep f) γ, ← transfiniteBL_def]
    have hconj := blStep_conj (attachmentEmbedEquiv x)
      (attachmentEmbedEquiv_conj f hx.1) (transfiniteBL f γ)
    have himg := congrArg (Set.image (Subtype.val : Set.range (attachmentEmbed x) →
      AttachmentSpace x)) hconj
    rw [image_val_blStep_image hR] at himg
    have hcomp : ∀ S : Set X,
        (Subtype.val : Set.range (attachmentEmbed x) → AttachmentSpace x) ''
          (attachmentEmbedEquiv x '' S) = attachmentEmbed x '' S := fun S ↦ by
      rw [← Set.image_comp]; rfl
    rw [hcomp, hcomp] at himg
    exact himg.symm
  | limit γ hγ ih =>
    have h1γ : 1 + γ = γ := Ordinal.one_add_of_omega0_le (Ordinal.omega0_le_of_isSuccLimit hγ)
    rw [h1γ, transfiniteBL_def, transfiniteBL_def, transfiniteSet_limit _ hγ,
      transfiniteSet_limit _ hγ]
    ext p
    simp only [mem_iInter, mem_image]
    constructor
    · intro hp
      have h1lt : (1 : Ordinal.{u}) < γ :=
        lt_of_lt_of_le Ordinal.one_lt_omega0 (Ordinal.omega0_le_of_isSuccLimit hγ)
      have hp1 : p ∈ transfiniteSet (blStep af) 1 := hp 1 h1lt
      rw [← zero_add (1 : Ordinal.{u}), transfiniteSet_add_one, transfiniteSet_zero,
        blStep_attachmentHomeo he hrec hx] at hp1
      rcases hp1 with ⟨y, rfl⟩
      refine ⟨y, fun β hβ ↦ ?_, rfl⟩
      have h1β : 1 + β < γ := by
        rcases Ordinal.eq_natCast_or_omega0_le β with ⟨n, rfl⟩ | hω
        · rw [← Nat.cast_add_one_comm]
          exact lt_of_lt_of_le (by exact_mod_cast Ordinal.natCast_lt_omega0 (n + 1))
            (Ordinal.omega0_le_of_isSuccLimit hγ)
        · rwa [Ordinal.one_add_of_omega0_le hω]
      have hp1β := hp (1 + β) h1β
      change attachmentEmbed x y ∈ transfiniteBL af (1 + β) at hp1β
      rw [ih β hβ] at hp1β
      rcases hp1β with ⟨z, hz, hzy⟩
      rwa [← attachmentEmbed_injective x hzy]
    · rintro ⟨y, hy, rfl⟩ δ hδ
      by_cases hδ0 : δ = 0
      · subst hδ0; rw [transfiniteSet_zero]; exact mem_univ _
      · have h1δ : (1 : Ordinal.{u}) ≤ δ :=
          Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hδ0)
        let β := δ - 1
        have hβlt : β < γ := lt_of_le_of_lt (Ordinal.sub_le_self δ 1) hδ
        have h1β : 1 + β = δ := Ordinal.add_sub_cancel_of_le h1δ
        change attachmentEmbed x y ∈ transfiniteBL af δ
        rw [← h1β, ih β hβlt]
        exact ⟨y, hy β hβlt, rfl⟩

/-- If $(X, f)$ is totally simple and $x$ is a full asymptotic chain for $f$, then
$(aX, af)$ is totally simple. -/
theorem isTotallySimple_attachmentHomeo {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] {f : X ≃ₜ X} {e : X} (hf : IsTotallySimple f e) {x : ℤ → X}
    (hx : IsFullAsymptoticChain f x) :
    IsTotallySimple (attachmentHomeo f hx.1) (attachmentEmbed x e) := by
  let af := attachmentHomeo f hx.1
  let ae := attachmentEmbed x e
  have _ := hf.isSimple.countable
  have haf_simp := hf.isSimple.attachmentHomeo hx
  refine ⟨haf_simp, fun α ↦ ?_⟩
  have hS := isClosedInvariant_transfiniteBL af α
  have heS : ae ∈ transfiniteBL af α :=
    mem_transfiniteBL_of_isFixedPt haf_simp.fix_base α
  refine ⟨hS, heS, ?_⟩
  by_cases hα0 : α = 0
  · subst hα0
    exact haf_simp.of_homeomorph_conj (univHomeoBL af) (fun _ ↦ rfl)
  · have h1α : (1 : Ordinal.{u}) ≤ α :=
      Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hα0)
    let β := α - 1
    have h1β : 1 + β = α := Ordinal.add_sub_cancel_of_le h1α
    have hSβ := isClosedInvariant_transfiniteBL f β
    have heSβ : e ∈ transfiniteBL f β :=
      mem_transfiniteBL_of_isFixedPt hf.isSimple.fix_base β
    have hAeq : transfiniteBL af α = attachmentEmbed x '' transfiniteBL f β := by
      rw [← h1β]
      exact transfiniteBL_attachmentHomeo_one_add hf.isSimple.fix_base hf.isSimple.recurrentSet_eq
        hx β
    have hinv : ∀ p : transfiniteBL af α, p.1.1.1 ∈ transfiniteBL f β := fun p ↦ by
      rcases hAeq.subset p.2 with ⟨y, hy, hpy⟩
      have hy_eq : y = p.1.1.1 := by rw [← hpy]; rfl
      exact hy_eq ▸ hy
    let φ : ↥(transfiniteBL f β) ≃ₜ ↥(transfiniteBL af α) :=
      { toFun := fun y ↦ ⟨attachmentEmbed x y.1, hAeq ▸ mem_image_of_mem _ y.2⟩
        invFun := fun p ↦ ⟨p.1.1.1, hinv p⟩
        left_inv := fun y ↦ Subtype.ext rfl
        right_inv := fun p ↦ by
          rcases hAeq.subset p.2 with ⟨y, _, hpy⟩
          apply Subtype.ext
          change attachmentEmbed x p.1.1.1 = p.1
          rw [← hpy]
          rfl
        continuous_toFun := ((continuous_attachmentEmbed x).comp continuous_subtype_val).subtype_mk
          _
        continuous_invFun := (continuous_fst.comp (continuous_subtype_val.comp
          continuous_subtype_val)).subtype_mk hinv }
    have hconj : ∀ y : transfiniteBL f β,
        φ (restrictHomeo f hSβ.2 y) = restrictHomeo af hS.2 (φ y) := fun y ↦ by
      apply Subtype.ext
      exact (attachmentHomeo_attachmentEmbed f hx.1 y.1).symm
    exact (hf.isSimple_restrict β hSβ heSβ).of_homeomorph_conj φ hconj

/-- If $(X, f)$ is totally simple (or more generally satisfies `Countable X`, `f e = e`,
`Dynamics.recurrentSet f = {e}`), then
$\theta_{\mathrm{BL}}(aX, af) = 1 + \theta_{\mathrm{BL}}(X, f)$. -/
theorem depthBL_attachmentHomeo_eq {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [Countable X] {f : X ≃ₜ X} {e : X} (he : f e = e)
    (hrec : Dynamics.recurrentSet f = {e}) {x : ℤ → X} (hx : IsFullAsymptoticChain f x) :
    depthBL (attachmentHomeo f hx.1) = 1 + depthBL f := by
  let af := attachmentHomeo f hx.1
  have h1le : 1 ≤ depthBL af := by
    by_contra hlt
    have h0 : depthBL af = 0 := Order.lt_one_iff.mp (not_le.mp hlt)
    have hstab : transfiniteBL af (0 + 1) = transfiniteBL af 0 := by
      rw [← h0]; exact transfiniteSet_add_one_ordinalDepth (blStep_subset af)
    rw [transfiniteBL_def af (0 + 1), transfiniteSet_add_one, transfiniteSet_zero,
      blStep_attachmentHomeo he hrec hx, transfiniteBL_def af 0, transfiniteSet_zero] at hstab
    have hmem : attachmentPoint x 0 ∈ Set.range (attachmentEmbed x) := by
      rw [hstab]; exact mem_univ _
    rcases hmem with ⟨y, hy⟩
    exact attachmentEmbed_ne_attachmentPoint x y 0 hy
  have hiff : ∀ β : Ordinal.{u},
      transfiniteBL af ((1 + β) + 1) = transfiniteBL af (1 + β) ↔
        transfiniteBL f (β + 1) = transfiniteBL f β := fun β ↦ by
    rw [add_assoc, transfiniteBL_attachmentHomeo_one_add he hrec hx (β + 1),
      transfiniteBL_attachmentHomeo_one_add he hrec hx β]
    exact (Set.image_injective.mpr (attachmentEmbed_injective x)).eq_iff
  have hle1 : depthBL af ≤ 1 + depthBL f := by
    rw [depthBL_def, ordinalDepth_le_iff (blStep_subset af)]
    change transfiniteBL af ((1 + depthBL f) + 1) = transfiniteBL af (1 + depthBL f)
    rw [hiff]
    exact transfiniteSet_add_one_ordinalDepth (blStep_subset f)
  have hle2 : 1 + depthBL f ≤ depthBL af := by
    let β := depthBL af - 1
    have h1β : 1 + β = depthBL af := Ordinal.add_sub_cancel_of_le h1le
    have hβ : depthBL f ≤ β := by
      rw [depthBL_def, ordinalDepth_le_iff (blStep_subset f)]
      change transfiniteBL f (β + 1) = transfiniteBL f β
      rw [← hiff β, h1β]
      exact transfiniteSet_add_one_ordinalDepth (blStep_subset af)
    rw [← h1β]
    exact add_le_add_right hβ 1
  exact le_antisymm hle1 hle2

end AttachmentPreservation

section StretchedSuspensionPreservation

private lemma omegaLimitSet_zStarShift_coe (k : ℤ) :
    omegaLimitSet zStarShift (k : OnePoint ℤ) = {∞} := by
  have heq := omegaLimitSet_trivialStretchedHomeo_coe (X := Unit) () k
  have hconj := omegaLimitSet_conj (trivialStretchedEquivZStar (X := Unit) ()).symm zStarShift
    (trivialStretchedHomeo ()) (trivialStretchedEquivZStar_symm_conj ()) (k : OnePoint ℤ)
  have hcoe : (trivialStretchedEquivZStar (X := Unit) ()).symm (k : OnePoint ℤ) =
      (⟨(), rfl⟩, (k : OnePoint ℤ)) := rfl
  rw [hcoe, heq] at hconj
  rw [hconj]
  ext a
  simp only [mem_preimage, mem_singleton_iff]
  have hbase : (trivialStretchedEquivZStar (X := Unit) ()).symm ∞ = trivialStretchedBase () := rfl
  rw [← hbase, (trivialStretchedEquivZStar (X := Unit) ()).symm.injective.eq_iff]

/-- The shift `zStarShift` on `OnePoint ℤ` is a simple system with basepoint `∞`. -/
theorem isSimple_zStarShift : IsSimple zStarShift ∞ := by
  refine ⟨inferInstanceAs (Countable (Option ℤ)), rfl, recurrentSet_zStarShift, fun a ha ↦ ?_⟩
  induction a using OnePoint.rec with
  | infty =>
    refine ⟨(0 : ℤ), ?_, ?_⟩
    · rw [← image_singleton, OnePoint.isOpen_image_coe]
      exact isOpen_discrete _
    · rw [omegaLimitSet_zStarShift_coe 0]; exact mem_singleton ∞
  | coe k =>
    exfalso
    apply ha
    rw [← image_singleton, OnePoint.isOpen_image_coe]
    exact isOpen_discrete _

/-- One-step Birkhoff $\omega$-limit locus of `zStarShift` on `OnePoint ℤ` is `{∞}`. -/
theorem blStep_zStarShift_univ : blStep zStarShift Set.univ = {∞} := by
  have hsimp := isSimple_zStarShift
  have heq := hsimp.blStep_eq_blPMStep_eq_nwStep
  rw [heq.1, heq.2, nwStep_univ]
  ext a
  rw [Dynamics.mem_nonwanderingSet_iff, mem_singleton_iff]
  cases a using OnePoint.rec with
  | infty =>
    refine ⟨fun _ ↦ rfl, fun _ ↦ Dynamics.recurrentSet_subset_nonwanderingSet _
      (Dynamics.uniformlyRecurrentSet_subset_recurrentSet _
        (Dynamics.periodicPts_subset_uniformlyRecurrentSet _ ⟨1, Nat.one_pos, rfl⟩))⟩
  | coe k =>
    constructor
    · intro hnw
      have hper : (k : OnePoint ℤ) ∈ Function.periodicPts zStarShift :=
        (mem_nonwanderingSet_iff_isPeriodicPt_of_isolated (by
          rw [← image_singleton, OnePoint.isOpen_image_coe]; exact isOpen_discrete _)).mp hnw
      rcases hper with ⟨n, hn, hfn⟩
      have hval : ∀ (m : ℕ) (j : ℤ),
          zStarShift^[m] (j : OnePoint ℤ) = ((j + m : ℤ) : OnePoint ℤ) := by
        intro m
        induction m with
        | zero => intro j; simp
        | succ m ih =>
          intro j
          rw [Function.iterate_succ_apply, zStarShift_coe, ih]
          congr 1; push_cast; ring
      change zStarShift^[n] (k : OnePoint ℤ) = (k : OnePoint ℤ) at hfn
      rw [hval n k, OnePoint.coe_eq_coe] at hfn
      omega
    · intro h; exact False.elim (OnePoint.coe_ne_infty k h)

/-- The shift `zStarShift` on `OnePoint ℤ` is totally simple with basepoint `∞`. -/
theorem isTotallySimple_zStarShift : IsTotallySimple zStarShift ∞ := by
  refine ⟨isSimple_zStarShift, fun α ↦ ?_⟩
  have hS := isClosedInvariant_transfiniteBL zStarShift α
  have heS := mem_transfiniteBL_of_isFixedPt (rfl : zStarShift ∞ = ∞) α
  refine ⟨hS, heS, ?_⟩
  by_cases hα0 : α = 0
  · subst hα0
    exact isSimple_zStarShift.of_homeomorph_conj (univHomeoBL zStarShift) (fun _ ↦ rfl)
  · have h1α : (1 : Ordinal.{0}) ≤ α :=
      Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hα0)
    have hsub : transfiniteBL zStarShift α ⊆ {∞} := by
      have h1 : transfiniteBL zStarShift 1 = {∞} := by
        rw [transfiniteBL_def, ← zero_add (1 : Ordinal.{0}), transfiniteSet_add_one,
          transfiniteSet_zero, blStep_zStarShift_univ]
      exact h1 ▸ antitone_transfiniteSet (blStep_subset zStarShift) h1α
    have _ : Subsingleton (transfiniteBL zStarShift α) := ⟨fun a b ↦ by
      have ha : a.1 = ∞ := mem_singleton_iff.mp (hsub a.2)
      have hb : b.1 = ∞ := mem_singleton_iff.mp (hsub b.2)
      exact Subtype.ext (ha.trans hb.symm)⟩
    exact isSimple_of_subsingleton _ _

/-- `depthBL zStarShift = 1`. -/
theorem depthBL_zStarShift_eq : depthBL zStarShift = 1 := by
  have h1 : transfiniteBL zStarShift 1 = {∞} := by
    rw [transfiniteBL_def, ← zero_add (1 : Ordinal.{0}), transfiniteSet_add_one,
      transfiniteSet_zero, blStep_zStarShift_univ]
  have h2 : transfiniteBL zStarShift (1 + 1) = {∞} := by
    rw [transfiniteBL_def, transfiniteSet_add_one, ← transfiniteBL_def, h1]
    refine Subset.antisymm (blStep_subset _ _) (singleton_subset_iff.mpr ⟨mem_singleton ∞, ?_⟩)
    exact subset_closure (mem_iUnion₂.mpr ⟨∞, mem_singleton ∞, by
      rw [omegaLimitSet_fixedPt rfl]; exact mem_singleton ∞⟩)
  have hle : depthBL zStarShift ≤ 1 := by
    rw [depthBL_def, ordinalDepth_le_iff (blStep_subset zStarShift)]
    change transfiniteBL zStarShift (1 + 1) = transfiniteBL zStarShift 1
    rw [h1, h2]
  have hge : 1 ≤ depthBL zStarShift := by
    by_contra hlt
    have h0 : depthBL zStarShift = 0 := Order.lt_one_iff.mp (not_le.mp hlt)
    have hstab : transfiniteBL zStarShift (0 + 1) = transfiniteBL zStarShift 0 := by
      rw [← h0]; exact transfiniteSet_add_one_ordinalDepth (blStep_subset zStarShift)
    rw [zero_add, h1, transfiniteBL_def, transfiniteSet_zero] at hstab
    have hmem : ((0 : ℤ) : OnePoint ℤ) ∈ ({∞} : Set (OnePoint ℤ)) := by
      rw [hstab]; exact mem_univ _
    exact OnePoint.coe_ne_infty 0 (mem_singleton_iff.mp hmem)
  exact le_antisymm hle hge

/-- Metrizability of `TrivialStretchedSpace e`. -/
theorem metrizableSpace_trivialStretchedSpace {X : Type*} [TopologicalSpace X] (e : X) :
    MetrizableSpace (TrivialStretchedSpace e) := by
  let _ : MetricSpace (OnePoint ℤ) := zStarMetricSpace
  let _ : MetricSpace ({e} : Set X) :=
    MetricSpace.induced (fun _ ↦ (0 : ℝ)) (fun a b _ ↦ Subsingleton.elim a b)
      inferInstance
  infer_instance

/-- The trivial stretched suspension `(TrivialStretchedSpace e, trivialStretchedHomeo e)` is simple.
-/
theorem isSimple_trivialStretchedHomeo {X : Type*} [TopologicalSpace X] (e : X) :
    IsSimple (trivialStretchedHomeo e) (trivialStretchedBase e) := by
  let φ := (trivialStretchedEquivZStar e).symm
  have hφ : ∀ a : OnePoint ℤ, φ (zStarShift a) = trivialStretchedHomeo e (φ a) :=
    trivialStretchedEquivZStar_symm_conj e
  exact IsSimple.of_homeomorph_conj φ hφ isSimple_zStarShift

/-- `blStep (trivialStretchedHomeo e) Set.univ = {trivialStretchedBase e}`. -/
theorem blStep_trivialStretchedHomeo_univ {X : Type*} [TopologicalSpace X] (e : X) :
    blStep (trivialStretchedHomeo e) Set.univ = {trivialStretchedBase e} := by
  let φ := (trivialStretchedEquivZStar e).symm
  have hconj := blStep_conj φ (trivialStretchedEquivZStar_symm_conj e) Set.univ
  rw [blStep_zStarShift_univ, Set.image_univ, φ.surjective.range_eq, Set.image_singleton] at hconj
  exact hconj.symm

/-- The trivial stretched suspension `(TrivialStretchedSpace e, trivialStretchedHomeo e)` is
totally simple (for `X : Type u`). -/
theorem isTotallySimple_trivialStretchedHomeo {X : Type u} [TopologicalSpace X] (e : X) :
    IsTotallySimple (trivialStretchedHomeo e) (trivialStretchedBase e) := by
  refine ⟨isSimple_trivialStretchedHomeo e, fun α ↦ ?_⟩
  have hS := isClosedInvariant_transfiniteBL (trivialStretchedHomeo e) α
  have heS := mem_transfiniteBL_of_isFixedPt (trivialStretchedHomeo_base e) α
  refine ⟨hS, heS, ?_⟩
  by_cases hα0 : α = 0
  · subst hα0
    exact (isSimple_trivialStretchedHomeo e).of_homeomorph_conj
      (univHomeoBL (trivialStretchedHomeo e)) (fun _ ↦ rfl)
  · have h1α : (1 : Ordinal.{u}) ≤ α :=
      Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hα0)
    have h1 : transfiniteBL (trivialStretchedHomeo e) 1 = {trivialStretchedBase e} := by
      rw [transfiniteBL_def, ← zero_add (1 : Ordinal.{u}), transfiniteSet_add_one,
        transfiniteSet_zero, blStep_trivialStretchedHomeo_univ]
    have hsub : transfiniteBL (trivialStretchedHomeo e) α ⊆ {trivialStretchedBase e} :=
      h1 ▸ antitone_transfiniteSet (blStep_subset (trivialStretchedHomeo e)) h1α
    have _ : Subsingleton (transfiniteBL (trivialStretchedHomeo e) α) := ⟨fun a b ↦ by
      have ha := mem_singleton_iff.mp (hsub a.2)
      have hb := mem_singleton_iff.mp (hsub b.2)
      exact Subtype.ext (ha.trans hb.symm)⟩
    exact isSimple_of_subsingleton _ _

/-- `depthBL (trivialStretchedHomeo e) = 1`. -/
theorem depthBL_trivialStretchedHomeo_eq {X : Type u} [TopologicalSpace X] (e : X) :
    depthBL (trivialStretchedHomeo e) = 1 := by
  have h1 : transfiniteBL (trivialStretchedHomeo e) 1 = {trivialStretchedBase e} := by
    rw [transfiniteBL_def, ← zero_add (1 : Ordinal.{u}), transfiniteSet_add_one,
      transfiniteSet_zero, blStep_trivialStretchedHomeo_univ]
  have h2 : transfiniteBL (trivialStretchedHomeo e) (1 + 1) = {trivialStretchedBase e} := by
    rw [transfiniteBL_def, transfiniteSet_add_one, ← transfiniteBL_def, h1]
    refine Subset.antisymm (blStep_subset _ _) (singleton_subset_iff.mpr ⟨mem_singleton _, ?_⟩)
    exact subset_closure (mem_iUnion₂.mpr ⟨trivialStretchedBase e, mem_singleton _, by
      rw [omegaLimitSet_fixedPt (trivialStretchedHomeo_base e)]; exact mem_singleton _⟩)
  have hle : depthBL (trivialStretchedHomeo e) ≤ 1 := by
    rw [depthBL_def, ordinalDepth_le_iff (blStep_subset _)]
    change transfiniteBL (trivialStretchedHomeo e) (1 + 1) =
      transfiniteBL (trivialStretchedHomeo e) 1
    rw [h1, h2]
  have hge : 1 ≤ depthBL (trivialStretchedHomeo e) := by
    by_contra hlt
    have h0 : depthBL (trivialStretchedHomeo e) = 0 := Order.lt_one_iff.mp (not_le.mp hlt)
    have hstab : transfiniteBL (trivialStretchedHomeo e) (0 + 1) =
        transfiniteBL (trivialStretchedHomeo e) 0 := by
      rw [← h0]; exact transfiniteSet_add_one_ordinalDepth (blStep_subset _)
    rw [zero_add, h1, transfiniteBL_def, transfiniteSet_zero] at hstab
    have hmem : ((⟨e, rfl⟩, ((0 : ℤ) : OnePoint ℤ)) : TrivialStretchedSpace e) ∈
        ({trivialStretchedBase e} : Set (TrivialStretchedSpace e)) := by
      rw [hstab]; exact mem_univ _
    have hval := congrArg Prod.snd (mem_singleton_iff.mp hmem)
    exact OnePoint.coe_ne_infty 0 hval
  exact le_antisymm hle hge

/-- Metrizability of `StretchedSpace P`. -/
instance instMetrizableSpaceStretchedSpace {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    {e : X} (P : ClopenPartition e) : MetrizableSpace (StretchedSpace P) := by
  let _ : MetricSpace (OnePoint ℤ) := zStarMetricSpace
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  infer_instance

/-- If $(X, f)$ is a nontrivial simple system and $P$ is a clopen partition around $e$, then
`(StretchedSpace P, stretchedHomeo f he P)` is simple with basepoint `stretchedBase P`. -/
theorem isSimple_stretchedHomeo {X : Type*} [TopologicalSpace X]
    [MetrizableSpace X] {f : X ≃ₜ X} {e : X} (hf : IsSimple f e) (he : f e = e)
    (P : ClopenPartition e) :
    IsSimple (stretchedHomeo f he P) (stretchedBase P) := by
  let sf := stretchedHomeo f he P
  have _ := hf.countable
  refine ⟨countable_stretchedSpace P, stretchedHomeo_base f he P,
    recurrentSet_stretchedHomeo_eq_singleton f he P hf.recurrentSet_eq, fun q hq ↦ ?_⟩
  rcases hf.exists_isolated_mem_omegaLimitSet P.not_isOpen_singleton with ⟨y₀, hy₀_iso, hey₀⟩
  have hy₀_ne : y₀ ≠ e := fun h ↦ P.not_isOpen_singleton (h ▸ hy₀_iso)
  rcases P.exists_piece_of_ne hy₀_ne with ⟨k₀, hk₀⟩
  let p₀ : StretchedSpace P :=
    ⟨(y₀, (0 : ℤ)), mem_stretchedSet_of_mem_piece P hk₀ (by omega) (by omega)⟩
  have hp₀_iso : IsOpen ({p₀} : Set (StretchedSpace P)) :=
    (isOpen_singleton_stretchedSpace_iff P hk₀ (by omega) (by omega)).mpr hy₀_iso
  rcases mem_stretchedSet_iff.mp q.2 with hqe | ⟨k, i, hqk, hi1, hi2, hqi⟩
  · refine ⟨p₀, hp₀_iso, ?_⟩
    rw [omegaLimitSet_stretchedHomeo f he P hk₀ (by omega) (by omega)]
    change stretchedProj P q ∈ omegaLimitSet f y₀
    rw [stretchedProj_def, hqe]
    exact hey₀
  · have hqeq : q = ⟨(q.1.1, (i : OnePoint ℤ)),
        mem_stretchedSet_of_mem_piece P hqk hi1 hi2⟩ := Subtype.ext (Prod.ext rfl hqi)
    have hq_not : ¬ IsOpen ({q.1.1} : Set X) := by
      intro hopen
      apply hq
      rw [hqeq]
      exact (isOpen_singleton_stretchedSpace_iff P hqk hi1 hi2).mpr hopen
    rcases hf.exists_isolated_mem_omegaLimitSet hq_not with ⟨y, hy_iso, hqy⟩
    have hy_ne : y ≠ e := by
      intro hye
      subst hye
      rw [omegaLimitSet_fixedPt he, mem_singleton_iff] at hqy
      exact P.ne_of_mem_piece hqk hqy
    rcases P.exists_piece_of_ne hy_ne with ⟨ℓ, hℓ⟩
    let p : StretchedSpace P :=
      ⟨(y, (0 : ℤ)), mem_stretchedSet_of_mem_piece P hℓ (by omega) (by omega)⟩
    have hp_iso : IsOpen ({p} : Set (StretchedSpace P)) :=
      (isOpen_singleton_stretchedSpace_iff P hℓ (by omega) (by omega)).mpr hy_iso
    refine ⟨p, hp_iso, ?_⟩
    rw [omegaLimitSet_stretchedHomeo f he P hℓ (by omega) (by omega)]
    exact hqy

/-- For a simple system $(X, f)$ and a clopen partition $P$ around $e$,
`blStep (stretchedHomeo f he P) Set.univ = stretchedProj P ⁻¹' blStep f Set.univ`. -/
theorem blStep_stretchedHomeo {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    {f : X ≃ₜ X} {e : X} (hf : IsSimple f e) (he : f e = e) (P : ClopenPartition e) :
    blStep (stretchedHomeo f he P) Set.univ = stretchedProj P ⁻¹' blStep f Set.univ := by
  let sf := stretchedHomeo f he P
  rw [blStep_univ]
  refine Subset.antisymm (closure_minimal (iUnion_subset fun p ↦ ?_) ?_) ?_
  · rcases mem_stretchedSet_iff.mp p.2 with hpe | ⟨k, i, hpk, hi1, hi2, hpi⟩
    · have he_mem : e ∈ blStep f Set.univ := by
        rw [blStep_univ]
        exact subset_closure (mem_iUnion.mpr ⟨e, by
          rw [omegaLimitSet_fixedPt he]; exact mem_singleton e⟩)
      induction hp2 : p.1.2 using OnePoint.rec with
      | infty =>
        have hp_eq : p = stretchedBase P := Subtype.ext (Prod.ext hpe hp2)
        rw [hp_eq, omegaLimitSet_fixedPt (stretchedHomeo_base f he P)]
        exact singleton_subset_iff.mpr he_mem
      | coe j =>
        have hp_eq : p = ⟨(e, (j : OnePoint ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩ :=
          Subtype.ext (Prod.ext hpe hp2)
        rw [hp_eq, omegaLimitSet_stretchedHomeo_e_coe f he P j]
        exact singleton_subset_iff.mpr he_mem
    · have hp_eq : p = ⟨(p.1.1, (i : OnePoint ℤ)),
          mem_stretchedSet_of_mem_piece P hpk hi1 hi2⟩ := Subtype.ext (Prod.ext rfl hpi)
      rw [hp_eq, omegaLimitSet_stretchedHomeo f he P hpk hi1 hi2]
      refine preimage_mono ?_
      rw [blStep_univ]
      exact (subset_iUnion (omegaLimitSet f) p.1.1).trans subset_closure
  · exact (isClosed_blStep f isClosed_univ).preimage (continuous_stretchedProj P)
  · intro q hq
    rw [mem_preimage, blStep_univ] at hq
    have homega_sub : ∀ x : X, stretchedProj P ⁻¹' omegaLimitSet f x ⊆
        ⋃ p : StretchedSpace P, omegaLimitSet sf p := fun x r hr ↦ by
      rw [mem_iUnion]
      by_cases hxe : x = e
      · rcases hf.exists_isolated_mem_omegaLimitSet P.not_isOpen_singleton with
          ⟨y₀, hy₀_iso, hey₀⟩
        have hy₀_ne : y₀ ≠ e := fun h ↦ P.not_isOpen_singleton (h ▸ hy₀_iso)
        rcases P.exists_piece_of_ne hy₀_ne with ⟨k₀, hk₀⟩
        let p₀ : StretchedSpace P :=
          ⟨(y₀, (0 : ℤ)), mem_stretchedSet_of_mem_piece P hk₀ (by omega) (by omega)⟩
        refine ⟨p₀, ?_⟩
        rw [omegaLimitSet_stretchedHomeo f he P hk₀ (by omega) (by omega)]
        rw [mem_preimage, hxe, omegaLimitSet_fixedPt he, mem_singleton_iff] at hr
        change stretchedProj P r ∈ omegaLimitSet f y₀
        rwa [hr]
      · rcases P.exists_piece_of_ne hxe with ⟨k, hk⟩
        let p : StretchedSpace P :=
          ⟨(x, (0 : ℤ)), mem_stretchedSet_of_mem_piece P hk (by omega) (by omega)⟩
        refine ⟨p, ?_⟩
        rw [omegaLimitSet_stretchedHomeo f he P hk (by omega) (by omega)]
        exact hr
    rcases mem_stretchedSet_iff.mp q.2 with hqe | ⟨k, i, hqk, hi1, hi2, hqi⟩
    · have hqe' : stretchedProj P q ∈ omegaLimitSet f e := by
        rw [stretchedProj_def, hqe, omegaLimitSet_fixedPt he]; exact mem_singleton e
      exact subset_closure (homega_sub e hqe')
    · rw [mem_closure_iff]
      intro W hWo hqW
      rw [isOpen_induced_iff] at hWo
      rcases hWo with ⟨W', hW'o, rfl⟩
      have hqW' : (q.1.1, (i : OnePoint ℤ)) ∈ W' := by
        change q.1 ∈ W' at hqW
        rwa [← hqi]
      rcases mem_nhds_prod_iff.mp (hW'o.mem_nhds hqW') with ⟨U, hU, V, hV, hUV⟩
      rcases mem_nhds_iff.mp hU with ⟨U₀, hU₀U, hU₀o, hqU₀⟩
      have hiV : (i : OnePoint ℤ) ∈ V := mem_of_mem_nhds hV
      rcases mem_closure_iff.mp hq (U₀ ∩ P.piece k) (hU₀o.inter (P.isClopen_piece k).isOpen)
          ⟨hqU₀, hqk⟩ with ⟨z, ⟨hzU₀, hzk⟩, hz_union⟩
      rcases mem_iUnion.mp hz_union with ⟨x, hzx⟩
      let r : StretchedSpace P :=
        ⟨(z, (i : OnePoint ℤ)), mem_stretchedSet_of_mem_piece P hzk hi1 hi2⟩
      exact ⟨r, hUV ⟨hU₀U hzU₀, hiV⟩, homega_sub x hzx⟩

/-- For a totally simple system $(X, f)$ and clopen partition $P$,
`transfiniteBL (stretchedHomeo f he P) α = stretchedProj P ⁻¹' transfiniteBL f α` for all
$\alpha \le \theta_{\mathrm{BL}}(X, f)$. -/
theorem transfiniteBL_stretchedHomeo_le {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] {f : X ≃ₜ X} {e : X} (hf : IsTotallySimple f e) (he : f e = e)
    (P : ClopenPartition e) {α : Ordinal.{u}} (hα : α ≤ depthBL f) :
    transfiniteBL (stretchedHomeo f he P) α = stretchedProj P ⁻¹' transfiniteBL f α := by
  let sf := stretchedHomeo f he P
  induction α using Ordinal.limitRecOn with
  | zero => simp [transfiniteBL_def]
  | add_one γ ih =>
    have hγ_lt : γ < depthBL f := lt_of_lt_of_le (Order.lt_succ γ) hα
    rw [transfiniteBL_def, transfiniteBL_def, transfiniteSet_add_one, transfiniteSet_add_one,
      ← transfiniteBL_def, ← transfiniteBL_def, ih hγ_lt.le]
    let A := transfiniteBL f γ
    have hA : IsClosedInvariant f A := isClosedInvariant_transfiniteBL f γ
    have heA : e ∈ A := mem_transfiniteBL_of_isFixedPt he γ
    let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA.1.isCompact
    let _ : MetrizableSpace A := inferInstance
    have _ : Nontrivial A := hf.nontrivial_transfiniteBL_of_lt hγ_lt
    have hsimpA := hf.isSimple_restrict γ hA heA
    have hnot : ¬ IsOpen ({(⟨e, heA⟩ : A)} : Set A) :=
      hsimpA.not_isOpen_singleton_base_of_nontrivial
    let PA := P.restrict heA hnot
    let fA := restrictHomeo f hA.2
    have heA_fix : fA ⟨e, heA⟩ = ⟨e, heA⟩ := Subtype.ext he
    have hpre_inv : IsClosedInvariant sf (stretchedProj P ⁻¹' A) :=
      isClosedInvariant_stretchedProj_preimage f he P hA
    let φ := stretchedRestrictEquiv P heA hnot
    have hbl_PA := blStep_stretchedHomeo hsimpA heA_fix PA
    have hconj := blStep_conj φ (stretchedRestrictEquiv_conj f he P hA heA hnot) Set.univ
    rw [Set.image_univ, φ.surjective.range_eq, hbl_PA] at hconj
    have himg := congrArg (Set.image (Subtype.val : stretchedProj P ⁻¹' A → StretchedSpace P))
      hconj
    rw [image_val_blStep_restrictHomeo hpre_inv] at himg
    have hA_bl : Subtype.val '' blStep fA Set.univ = blStep f A :=
      image_val_blStep_restrictHomeo hA
    rw [← hA_bl]
    ext q
    rw [← himg, mem_preimage]
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨r, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s.1.1, hs, rfl⟩
    · rintro ⟨y, hy, hyq⟩
      change y.1 = q.1.1 at hyq
      have hqA : q ∈ stretchedProj P ⁻¹' A := by
        change q.1.1 ∈ A
        rw [← hyq]; exact y.2
      let s : StretchedSpace PA := φ.symm ⟨q, hqA⟩
      have hs_proj : stretchedProj PA s = y := by
        apply Subtype.ext
        have hval := congrArg (fun u : stretchedProj P ⁻¹' A ↦ u.1.1.1)
          (φ.apply_symm_apply ⟨q, hqA⟩)
        exact hval.trans hyq.symm
      exact ⟨φ s, ⟨s, hs_proj ▸ hy, rfl⟩,
        congrArg Subtype.val (φ.apply_symm_apply ⟨q, hqA⟩)⟩
  | limit γ hγ ih =>
    rw [transfiniteBL_def, transfiniteBL_def, transfiniteSet_limit _ hγ,
      transfiniteSet_limit _ hγ, Set.preimage_iInter]
    refine iInter_congr fun β ↦ ?_
    rw [Set.preimage_iInter]
    exact iInter_congr fun hβ ↦ ih β hβ (hβ.le.trans hα)

/-- At `depthBL f + 1`, the Birkhoff hierarchy of `stretchedHomeo f he P` reaches
`{stretchedBase P}`. -/
theorem transfiniteBL_stretchedHomeo_succ_depthBL {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] {f : X ≃ₜ X} {e : X} (hf : IsTotallySimple f e) (he : f e = e)
    (P : ClopenPartition e) :
    transfiniteBL (stretchedHomeo f he P) (depthBL f + 1) = {stretchedBase P} := by
  let sf := stretchedHomeo f he P
  rw [transfiniteBL_def, transfiniteSet_add_one, ← transfiniteBL_def,
    transfiniteBL_stretchedHomeo_le hf he P le_rfl, hf.transfiniteBL_depthBL.1]
  have hsing := isClosedInvariant_stretchedProj_preimage_singleton f he P
  let ψ := trivialStretchedEquivPreimage P
  have hconj := blStep_conj ψ (trivialStretchedEquivPreimage_conj f he P) Set.univ
  rw [Set.image_univ, ψ.surjective.range_eq, blStep_trivialStretchedHomeo_univ,
    Set.image_singleton] at hconj
  have himg := congrArg (Set.image (Subtype.val : stretchedProj P ⁻¹' {e} → StretchedSpace P))
    hconj
  rw [image_val_blStep_restrictHomeo hsing, Set.image_singleton] at himg
  exact himg.symm

/-- For every ordinal $\alpha \ge \theta_{\mathrm{BL}}(X, f) + 1$,
`transfiniteBL (stretchedHomeo f he P) α = {stretchedBase P}`. -/
theorem transfiniteBL_stretchedHomeo_ge {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] {f : X ≃ₜ X} {e : X} (hf : IsTotallySimple f e) (he : f e = e)
    (P : ClopenPartition e) {α : Ordinal.{u}} (hα : depthBL f + 1 ≤ α) :
    transfiniteBL (stretchedHomeo f he P) α = {stretchedBase P} := by
  let sf := stretchedHomeo f he P
  have hθ1 := transfiniteBL_stretchedHomeo_succ_depthBL hf he P
  have hθ2 : transfiniteBL sf (depthBL f + 1 + 1) = transfiniteBL sf (depthBL f + 1) := by
    rw [transfiniteBL_def, transfiniteSet_add_one, ← transfiniteBL_def, hθ1]
    refine Subset.antisymm (blStep_subset sf _) (singleton_subset_iff.mpr ⟨mem_singleton _, ?_⟩)
    exact subset_closure (mem_iUnion₂.mpr ⟨stretchedBase P, mem_singleton _, by
      rw [omegaLimitSet_fixedPt (stretchedHomeo_base f he P)]; exact mem_singleton _⟩)
  have hle : depthBL sf ≤ depthBL f + 1 :=
    (ordinalDepth_le_iff (blStep_subset sf)).mpr hθ2
  have heq := transfiniteSet_eq_of_ordinalDepth_le (blStep_subset sf) (hle.trans hα)
  have heq1 := transfiniteSet_eq_of_ordinalDepth_le (blStep_subset sf) hle
  change transfiniteBL sf α = transfiniteBL sf (depthBL sf) at heq
  change transfiniteBL sf (depthBL f + 1) = transfiniteBL sf (depthBL sf) at heq1
  exact heq.trans (heq1.symm.trans hθ1)

/-- If $(X, f)$ is totally simple and $P$ is a clopen partition around $e$, then
`(StretchedSpace P, stretchedHomeo f he P)` is totally simple. -/
theorem isTotallySimple_stretchedHomeo {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] {f : X ≃ₜ X} {e : X} (hf : IsTotallySimple f e) (he : f e = e)
    (P : ClopenPartition e) :
    IsTotallySimple (stretchedHomeo f he P) (stretchedBase P) := by
  let sf := stretchedHomeo f he P
  have hsf_simp := isSimple_stretchedHomeo hf.isSimple he P
  refine ⟨hsf_simp, fun α ↦ ?_⟩
  have hS := isClosedInvariant_transfiniteBL sf α
  have heS := mem_transfiniteBL_of_isFixedPt (stretchedHomeo_base f he P) α
  refine ⟨hS, heS, ?_⟩
  rcases lt_trichotomy α (depthBL f) with hlt | rfl | hgt
  · have hα_eq : transfiniteBL sf α = stretchedProj P ⁻¹' transfiniteBL f α :=
      transfiniteBL_stretchedHomeo_le hf he P hlt.le
    let A := transfiniteBL f α
    have hA := isClosedInvariant_transfiniteBL f α
    have heA := mem_transfiniteBL_of_isFixedPt he α
    let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA.1.isCompact
    let _ : MetrizableSpace A := inferInstance
    have _ : Nontrivial A := hf.nontrivial_transfiniteBL_of_lt hlt
    have hsimpA := hf.isSimple_restrict α hA heA
    have hnot : ¬ IsOpen ({(⟨e, heA⟩ : A)} : Set A) :=
      hsimpA.not_isOpen_singleton_base_of_nontrivial
    let PA := P.restrict heA hnot
    let fA := restrictHomeo f hA.2
    have heA_fix : fA ⟨e, heA⟩ = ⟨e, heA⟩ := Subtype.ext he
    have hPA_simp := isSimple_stretchedHomeo hsimpA heA_fix PA
    let φ : StretchedSpace PA ≃ₜ ↥(transfiniteBL sf α) :=
      (stretchedRestrictEquiv P heA hnot).trans (setCongrHomeo hα_eq.symm)
    have hconj : ∀ q : StretchedSpace PA,
        φ (stretchedHomeo fA heA_fix PA q) = restrictHomeo sf hS.2 (φ q) := fun q ↦ by
      apply Subtype.ext
      change (stretchedRestrictEquiv P heA hnot (stretchedHomeo (restrictHomeo f hA.2)
          (Subtype.ext he : restrictHomeo f hA.2 ⟨e, heA⟩ = ⟨e, heA⟩)
          (P.restrict heA hnot) q)).1 =
        (restrictHomeo (stretchedHomeo f he P)
          (isClosedInvariant_stretchedProj_preimage f he P hA).2
          (stretchedRestrictEquiv P heA hnot q)).1
      exact congrArg Subtype.val (stretchedRestrictEquiv_conj f he P hA heA hnot q)
    exact hPA_simp.of_homeomorph_conj φ hconj
  · have hα_eq : transfiniteBL sf (depthBL f) = stretchedProj P ⁻¹' {e} := by
      rw [transfiniteBL_stretchedHomeo_le hf he P le_rfl, hf.transfiniteBL_depthBL.1]
    let ψ : TrivialStretchedSpace e ≃ₜ ↥(transfiniteBL sf (depthBL f)) :=
      (trivialStretchedEquivPreimage P).trans (setCongrHomeo hα_eq.symm)
    have hconj : ∀ q : TrivialStretchedSpace e,
        ψ (trivialStretchedHomeo e q) = restrictHomeo sf hS.2 (ψ q) := fun q ↦ by
      apply Subtype.ext
      change (trivialStretchedEquivPreimage P (trivialStretchedHomeo e q)).1 =
        (restrictHomeo (stretchedHomeo f he P)
          (isClosedInvariant_stretchedProj_preimage_singleton f he P).2
          (trivialStretchedEquivPreimage P q)).1
      exact congrArg Subtype.val (trivialStretchedEquivPreimage_conj f he P q)
    exact (isSimple_trivialStretchedHomeo e).of_homeomorph_conj ψ hconj
  · have hge : depthBL f + 1 ≤ α := Order.add_one_le_of_lt hgt
    have hsing : transfiniteBL sf α = {stretchedBase P} :=
      transfiniteBL_stretchedHomeo_ge hf he P hge
    have _ : Subsingleton (transfiniteBL sf α) := ⟨fun a b ↦ by
      have ha : a.1 = stretchedBase P := mem_singleton_iff.mp (hsing ▸ a.2)
      have hb : b.1 = stretchedBase P := mem_singleton_iff.mp (hsing ▸ b.2)
      exact Subtype.ext (ha.trans hb.symm)⟩
    exact isSimple_of_subsingleton _ _

/-- For a totally simple system $(X, f)$ and clopen partition $P$,
$\theta_{\mathrm{BL}}(sX, sf) = \theta_{\mathrm{BL}}(X, f) + 1$. -/
theorem depthBL_stretchedHomeo_eq {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] {f : X ≃ₜ X} {e : X} (hf : IsTotallySimple f e) (he : f e = e)
    (P : ClopenPartition e) :
    depthBL (stretchedHomeo f he P) = depthBL f + 1 := by
  let sf := stretchedHomeo f he P
  have hθ1 := transfiniteBL_stretchedHomeo_succ_depthBL hf he P
  have hθ2 : transfiniteBL sf (depthBL f + 1 + 1) = transfiniteBL sf (depthBL f + 1) := by
    rw [transfiniteBL_def, transfiniteSet_add_one, ← transfiniteBL_def, hθ1]
    refine Subset.antisymm (blStep_subset sf _) (singleton_subset_iff.mpr ⟨mem_singleton _, ?_⟩)
    exact subset_closure (mem_iUnion₂.mpr ⟨stretchedBase P, mem_singleton _, by
      rw [omegaLimitSet_fixedPt (stretchedHomeo_base f he P)]; exact mem_singleton _⟩)
  have hle : depthBL sf ≤ depthBL f + 1 :=
    (ordinalDepth_le_iff (blStep_subset sf)).mpr hθ2
  have hge : depthBL f + 1 ≤ depthBL sf := by
    by_contra hlt
    have hβ_le : depthBL sf ≤ depthBL f := Order.lt_succ_iff.mp (not_le.mp hlt)
    have hstab : transfiniteBL sf (depthBL sf + 1) = transfiniteBL sf (depthBL sf) :=
      transfiniteSet_add_one_ordinalDepth (blStep_subset sf)
    rcases hβ_le.eq_or_lt with heq | hβ_lt
    · rw [heq, hθ1, transfiniteBL_stretchedHomeo_le hf he P le_rfl,
        hf.transfiniteBL_depthBL.1] at hstab
      have hmem : (⟨(e, (0 : ℤ)), mem_stretchedSet_of_eq_fst P e _ rfl⟩ : StretchedSpace P) ∈
          ({stretchedBase P} : Set (StretchedSpace P)) := by
        rw [hstab]
        exact mem_preimage.mpr (mem_singleton e)
      exact OnePoint.coe_ne_infty 0 (congrArg (fun p : StretchedSpace P ↦ p.1.2)
        (mem_singleton_iff.mp hmem))
    · have hβ1_le : depthBL sf + 1 ≤ depthBL f := Order.add_one_le_of_lt hβ_lt
      rw [transfiniteBL_stretchedHomeo_le hf he P hβ_lt.le,
        transfiniteBL_stretchedHomeo_le hf he P hβ1_le] at hstab
      have hne : transfiniteBL f (depthBL sf + 1) ≠ transfiniteBL f (depthBL sf) :=
        transfiniteSet_add_one_ne_of_lt_ordinalDepth (blStep_subset f) hβ_lt
      have hsub : transfiniteBL f (depthBL sf + 1) ⊆ transfiniteBL f (depthBL sf) :=
        antitone_transfiniteSet (blStep_subset f) le_self_add
      rcases Set.exists_of_ssubset (ssubset_of_subset_of_ne hsub hne) with ⟨x, hx0, hx1⟩
      have hxe : x ≠ e := fun h ↦ hx1 (h ▸ mem_transfiniteBL_of_isFixedPt he (depthBL sf + 1))
      rcases P.exists_piece_of_ne hxe with ⟨k, hk⟩
      let q : StretchedSpace P :=
        ⟨(x, (0 : ℤ)), mem_stretchedSet_of_mem_piece P hk (by omega) (by omega)⟩
      have hq0 : q ∈ stretchedProj P ⁻¹' transfiniteBL f (depthBL sf) := hx0
      rw [← hstab] at hq0
      exact hx1 hq0
  exact le_antisymm hle hge

end StretchedSuspensionPreservation

section PointedUnionPreservation

/-- For a countably indexed family of simple systems `(X i, f i)` with basepoints `e i`,
the pointed union `(PointedUnion X e, pointedUnionHomeo f hf)` is simple with basepoint
`pointedBase`. -/
theorem isSimple_pointedUnionHomeo {I : Type*} [Countable I] {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, MetrizableSpace (X i)]
    {e : ∀ i, X i} {f : ∀ i, X i ≃ₜ X i} (hf : ∀ i, f i (e i) = e i)
    (hsimp : ∀ i, IsSimple (f i) (e i)) :
    IsSimple (pointedUnionHomeo f hf) pointedBase := by
  let F := pointedUnionHomeo f hf
  have hcount_X : ∀ i, Countable (X i) := fun i ↦ (hsimp i).countable
  refine ⟨countable_pointedUnion hcount_X, pointedUnionHomeo_base f hf, ?_, fun p hp ↦ ?_⟩
  · rw [recurrentSet_pointedUnionHomeo f hf]
    ext q
    simp only [mem_union, mem_singleton_iff, mem_iUnion, mem_image]
    constructor
    · rintro (rfl | ⟨i, x, hx, rfl⟩)
      · rfl
      · rw [(hsimp i).recurrentSet_eq, mem_singleton_iff] at hx
        subst hx; exact pointedEmbed_base i
    · rintro rfl; exact Or.inl rfl
  · rcases eq_pointedBase_or_exists_pointedEmbed p with rfl | ⟨j, x, hxe, rfl⟩
    · rw [← mem_cbStep_univ_iff_not_isolated, pointedBase_mem_cbStep_univ_iff] at hp
      have hex_i : ∃ i : I, ¬ IsOpen ({e i} : Set (X i)) := by
        rcases hp with ⟨i, hi⟩ | hinf
        · exact ⟨i, mem_cbStep_univ_iff_not_isolated.mp hi⟩
        · rcases hinf.nonempty with ⟨i, hi⟩
          have _ : Nontrivial (X i) := hi
          exact ⟨i, (hsimp i).not_isOpen_singleton_base_of_nontrivial⟩
      rcases hex_i with ⟨i, hi_not⟩
      rcases (hsimp i).exists_isolated_mem_omegaLimitSet hi_not with ⟨y, hy_iso, hey⟩
      have hye : y ≠ e i := fun h ↦ hi_not (h ▸ hy_iso)
      refine ⟨pointedEmbed i y, (isOpen_singleton_pointedEmbed_iff hye).mpr hy_iso, ?_⟩
      rw [omegaLimitSet_pointedUnionHomeo f hf, ← pointedEmbed_base i]
      exact ⟨e i, hey, rfl⟩
    · have hx_not : ¬ IsOpen ({x} : Set (X j)) := fun hopen ↦
        hp ((isOpen_singleton_pointedEmbed_iff hxe).mpr hopen)
      rcases (hsimp j).exists_isolated_mem_omegaLimitSet hx_not with ⟨y, hy_iso, hxy⟩
      have hye : y ≠ e j := by
        intro h
        subst h
        rw [omegaLimitSet_fixedPt (hf j), mem_singleton_iff] at hxy
        exact hxe hxy
      refine ⟨pointedEmbed j y, (isOpen_singleton_pointedEmbed_iff hye).mpr hy_iso, ?_⟩
      rw [omegaLimitSet_pointedUnionHomeo f hf]
      exact ⟨x, hxy, rfl⟩

/-- One-step Birkhoff $\omega$-limit locus on a closed invariant `pointedUnionSub A`. -/
theorem blStep_pointedUnionHomeo_sub {I : Type*} {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    {e : ∀ i, X i} (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) {A : ∀ i, Set (X i)}
    (hA : ∀ i, IsClosed (A i)) (he : ∀ i, e i ∈ A i) (hfA : ∀ i, f i '' A i = A i) :
    blStep (pointedUnionHomeo f hf) (pointedUnionSub A) =
      pointedUnionSub (fun i ↦ blStep (f i) (A i)) := by
  let F := pointedUnionHomeo f hf
  have hsub_inv : IsClosedInvariant F (pointedUnionSub A) :=
    ⟨isClosed_pointedUnionSub hA he, image_pointedUnionHomeo_pointedUnionSub f hf hfA⟩
  let _ (i : I) : CompactSpace (A i) := isCompact_iff_compactSpace.mp (hA i).isCompact
  let fA : ∀ i, A i ≃ₜ A i := fun i ↦ restrictHomeo (f i) (hfA i)
  have hfA_fix : ∀ i, fA i ⟨e i, he i⟩ = ⟨e i, he i⟩ := fun i ↦ Subtype.ext (hf i)
  have hbl_A := blStep_pointedUnionHomeo fA hfA_fix
  let φ := pointedUnionSubHomeo hA he
  have hconj := blStep_conj φ (pointedUnionSubHomeo_restrictHomeo_apply f hf hA he hfA) Set.univ
  rw [Set.image_univ, φ.surjective.range_eq, hbl_A] at hconj
  have himg := congrArg (Set.image (Subtype.val : pointedUnionSub (e := e) A → PointedUnion X e))
    hconj
  rw [image_val_blStep_restrictHomeo hsub_inv] at himg
  rw [← himg]
  ext p
  rw [mem_image, mem_pointedUnionSub_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_image] at hq
    rcases hq with ⟨w, hw, rfl⟩
    rw [mem_pointedUnionSub_iff] at hw
    rcases hw with hwb | ⟨i, y, hy, hwy⟩
    · rw [hwb, pointedUnionSubHomeo_base]
      exact Or.inl rfl
    · rw [hwy, pointedUnionSubHomeo_embed]
      refine Or.inr ⟨i, y.1, ?_, rfl⟩
      rw [← image_val_blStep_restrictHomeo ⟨hA i, hfA i⟩]
      exact ⟨y, hy, rfl⟩
  · rintro (rfl | ⟨i, y, hy, rfl⟩)
    · refine ⟨⟨pointedBase, pointedBase_mem_pointedUnionSub A⟩, ?_, rfl⟩
      exact ⟨pointedBase, pointedBase_mem_pointedUnionSub _, rfl⟩
    · rw [← image_val_blStep_restrictHomeo ⟨hA i, hfA i⟩] at hy
      rcases hy with ⟨z, hz, rfl⟩
      refine ⟨φ (pointedEmbed i z), ?_, pointedUnionSubHomeo_embed hA he i z⟩
      exact ⟨pointedEmbed i z, pointedEmbed_mem_pointedUnionSub _ hz, rfl⟩

/-- At every ordinal $\alpha$, `transfiniteBL (pointedUnionHomeo f hf) α =
pointedUnionSub (fun i ↦ transfiniteBL (f i) α)`. -/
theorem transfiniteBL_pointedUnionHomeo {I : Type u} {X : I → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    {e : ∀ i, X i} (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) (α : Ordinal.{u}) :
    transfiniteBL (pointedUnionHomeo f hf) α =
      pointedUnionSub (fun i ↦ transfiniteBL (f i) α) := by
  let F := pointedUnionHomeo f hf
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [transfiniteBL_def, transfiniteSet_zero]
    ext p
    rcases eq_pointedBase_or_exists_pointedEmbed p with rfl | ⟨i, x, _, rfl⟩
    · simp only [mem_univ, true_iff]
      exact pointedBase_mem_pointedUnionSub _
    · simp only [mem_univ, true_iff]
      exact pointedEmbed_mem_pointedUnionSub _
        (by rw [transfiniteBL_def, transfiniteSet_zero]; exact mem_univ x)
  | add_one γ ih =>
    rw [transfiniteBL_def, transfiniteSet_add_one, ← transfiniteBL_def, ih]
    have hcl : ∀ i, IsClosed (transfiniteBL (f i) γ) := fun i ↦ isClosed_transfiniteBL (f i) γ
    have he : ∀ i, e i ∈ transfiniteBL (f i) γ := fun i ↦
      mem_transfiniteBL_of_isFixedPt (hf i) γ
    have hinv : ∀ i, f i '' transfiniteBL (f i) γ = transfiniteBL (f i) γ := fun i ↦
      (isClosedInvariant_transfiniteBL (f i) γ).2
    simpa only [transfiniteBL_def, transfiniteSet_add_one] using
      blStep_pointedUnionHomeo_sub f hf hcl he hinv
  | limit γ hγ ih =>
    rw [transfiniteBL_def, transfiniteSet_limit _ hγ]
    ext p
    rw [mem_iInter₂, mem_pointedUnionSub_iff]
    rcases eq_pointedBase_or_exists_pointedEmbed p with rfl | ⟨j, x, hxe, rfl⟩
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ β hβ ↦ by
        rw [← transfiniteBL_def, ih β hβ]; exact pointedBase_mem_pointedUnionSub _⟩
    · have hne : (pointedEmbed j x : PointedUnion X e) ≠ pointedBase :=
        fun h ↦ hxe (pointedEmbed_eq_pointedBase_iff.mp h)
      simp only [hne, false_or]
      constructor
      · intro hp
        refine ⟨j, x, ?_, rfl⟩
        rw [transfiniteBL_def, transfiniteSet_limit _ hγ, mem_iInter₂]
        intro β hβ
        have hpβ : pointedEmbed j x ∈ transfiniteBL F β := hp β hβ
        rw [ih β hβ, mem_pointedUnionSub_iff] at hpβ
        rcases hpβ with hpb | ⟨i, y, hy, hpy⟩
        · exact False.elim (hne hpb)
        · by_cases hij : j = i
          · subst hij; rw [pointedEmbed_eq_iff] at hpy; subst hpy; exact hy
          · exact False.elim (hxe ((pointedEmbed_eq_pointedEmbed_of_ne hij).mp hpy).1)
      · rintro ⟨i, y, hy, hxy⟩ β hβ
        change (pointedEmbed j x : PointedUnion X e) ∈ transfiniteBL F β
        rw [ih β hβ, mem_pointedUnionSub_iff]
        rw [transfiniteBL_def, transfiniteSet_limit _ hγ, mem_iInter₂] at hy
        exact Or.inr ⟨i, y, hy β hβ, hxy⟩

/-- If each `(X i, f i)` is totally simple (`I` countable), then
`(PointedUnion X e, pointedUnionHomeo f hf)` is totally simple. -/
theorem isTotallySimple_pointedUnionHomeo {I : Type u} [Countable I] {X : I → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, MetrizableSpace (X i)]
    {e : ∀ i, X i} {f : ∀ i, X i ≃ₜ X i} (hf : ∀ i, f i (e i) = e i)
    (htot : ∀ i, IsTotallySimple (f i) (e i)) :
    IsTotallySimple (pointedUnionHomeo f hf) pointedBase := by
  let F := pointedUnionHomeo f hf
  have hF_simp := isSimple_pointedUnionHomeo hf (fun i ↦ (htot i).isSimple)
  refine ⟨hF_simp, fun α ↦ ?_⟩
  have hS := isClosedInvariant_transfiniteBL F α
  have heS := mem_transfiniteBL_of_isFixedPt (pointedUnionHomeo_base f hf) α
  refine ⟨hS, heS, ?_⟩
  let A := fun i ↦ transfiniteBL (f i) α
  have hA : ∀ i, IsClosed (A i) := fun i ↦ isClosed_transfiniteBL (f i) α
  have heA : ∀ i, e i ∈ A i := fun i ↦ mem_transfiniteBL_of_isFixedPt (hf i) α
  have hfA : ∀ i, f i '' A i = A i := fun i ↦ (isClosedInvariant_transfiniteBL (f i) α).2
  have hα_eq : transfiniteBL F α = pointedUnionSub A := transfiniteBL_pointedUnionHomeo f hf α
  let _ (i : I) : CompactSpace (A i) := isCompact_iff_compactSpace.mp (hA i).isCompact
  let _ (i : I) : MetrizableSpace (A i) := inferInstance
  let fA : ∀ i, A i ≃ₜ A i := fun i ↦ restrictHomeo (f i) (hfA i)
  have hfA_fix : ∀ i, fA i ⟨e i, heA i⟩ = ⟨e i, heA i⟩ := fun i ↦ Subtype.ext (hf i)
  have hsub_simp : IsSimple (pointedUnionHomeo fA hfA_fix) pointedBase :=
    isSimple_pointedUnionHomeo hfA_fix (fun i ↦ (htot i).isSimple_restrict α ⟨hA i, hfA i⟩ (heA i))
  let φ := (pointedUnionSubHomeo hA heA).trans (setCongrHomeo hα_eq.symm)
  have hconj : ∀ q : PointedUnion (fun i ↦ A i) (fun i ↦ ⟨e i, heA i⟩),
      φ (pointedUnionHomeo fA hfA_fix q) = restrictHomeo F hS.2 (φ q) := fun q ↦ by
    apply Subtype.ext
    change (pointedUnionSubHomeo hA heA (pointedUnionHomeo fA hfA_fix q)).1 =
      (restrictHomeo (pointedUnionHomeo f hf)
        (image_pointedUnionHomeo_pointedUnionSub f hf hfA)
        (pointedUnionSubHomeo hA heA q)).1
    exact congrArg Subtype.val (pointedUnionSubHomeo_restrictHomeo_apply f hf hA heA hfA q)
  exact hsub_simp.of_homeomorph_conj φ hconj

private lemma pointedUnionSub_eq_pointedUnionSub_iff {I : Type*} {X : I → Type*} {e : ∀ i, X i}
    {A B : ∀ i, Set (X i)} (heA : ∀ i, e i ∈ A i) (heB : ∀ i, e i ∈ B i) :
    pointedUnionSub (e := e) A = pointedUnionSub B ↔ ∀ i, A i = B i := by
  refine ⟨fun h i ↦ Subset.antisymm ?_ ?_, fun h ↦ by congr; exact funext h⟩
  · intro x hx
    by_cases hxe : x = e i
    · exact hxe ▸ heB i
    · have hmem : (pointedEmbed i x : PointedUnion X e) ∈ pointedUnionSub B :=
        h ▸ pointedEmbed_mem_pointedUnionSub A hx
      rw [mem_pointedUnionSub_iff] at hmem
      rcases hmem with hpb | ⟨j, y, hyB, hxy⟩
      · exact False.elim (hxe (pointedEmbed_eq_pointedBase_iff.mp hpb))
      · by_cases hij : i = j
        · subst hij; rw [pointedEmbed_eq_iff] at hxy; subst hxy; exact hyB
        · exact False.elim (hxe ((pointedEmbed_eq_pointedEmbed_of_ne hij).mp hxy).1)
  · intro x hx
    by_cases hxe : x = e i
    · exact hxe ▸ heA i
    · have hmem : (pointedEmbed i x : PointedUnion X e) ∈ pointedUnionSub A :=
        h.symm ▸ pointedEmbed_mem_pointedUnionSub B hx
      rw [mem_pointedUnionSub_iff] at hmem
      rcases hmem with hpb | ⟨j, y, hyA, hxy⟩
      · exact False.elim (hxe (pointedEmbed_eq_pointedBase_iff.mp hpb))
      · by_cases hij : i = j
        · subst hij; rw [pointedEmbed_eq_iff] at hxy; subst hxy; exact hyA
        · exact False.elim (hxe ((pointedEmbed_eq_pointedEmbed_of_ne hij).mp hxy).1)

/-- For any family of pointed compact metrizable systems `(X i, f i)` with fixed basepoints `e i`,
$\theta_{\mathrm{BL}}(\bigvee_i X_i, \bigvee_i f_i) = \sup_i \theta_{\mathrm{BL}}(X_i, f_i)$. -/
theorem depthBL_pointedUnionHomeo_eq {I : Type u} {X : I → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, MetrizableSpace (X i)]
    {e : ∀ i, X i} (f : ∀ i, X i ≃ₜ X i) (hf : ∀ i, f i (e i) = e i) :
    depthBL (pointedUnionHomeo f hf) = ⨆ i : I, depthBL (f i) := by
  let F := pointedUnionHomeo f hf
  have hbdd : BddAbove (Set.range fun i : I ↦ depthBL (f i)) :=
    ⟨(Cardinal.aleph 1).ord, by
      rintro _ ⟨i, rfl⟩
      exact (lt_omega_one_depthBL (f i)).le⟩
  let θ := ⨆ i : I, depthBL (f i)
  have hle : depthBL F ≤ θ := by
    rw [depthBL_def, ordinalDepth_le_iff (blStep_subset F)]
    change transfiniteBL F (θ + 1) = transfiniteBL F θ
    rw [transfiniteBL_pointedUnionHomeo, transfiniteBL_pointedUnionHomeo]
    exact congrArg pointedUnionSub (funext fun i ↦
      transfiniteSet_add_one_eq_of_le (blStep_subset (f i)) (le_ciSup hbdd i) rfl)
  have hge : θ ≤ depthBL F := by
    by_cases hI : IsEmpty I
    · simp only [θ, ciSup_of_empty, bot_eq_zero']; exact zero_le (a := depthBL F)
    · rw [not_isEmpty_iff] at hI
      refine ciSup_le fun i ↦ ?_
      rw [depthBL_def, ordinalDepth_le_iff (blStep_subset (f i))]
      have hstab : transfiniteBL F (depthBL F + 1) = transfiniteBL F (depthBL F) :=
        transfiniteSet_add_one_ordinalDepth (blStep_subset F)
      rw [transfiniteBL_pointedUnionHomeo, transfiniteBL_pointedUnionHomeo,
        pointedUnionSub_eq_pointedUnionSub_iff
          (fun j ↦ mem_transfiniteBL_of_isFixedPt (hf j) (depthBL F + 1))
          (fun j ↦ mem_transfiniteBL_of_isFixedPt (hf j) (depthBL F))] at hstab
      exact hstab i
  exact le_antisymm hle hge
where
  transfiniteSet_add_one_eq_of_le {Y : Type u} {z : Set Y → Set Y}
      (hz : ∀ S : Set Y, z S ⊆ S) {γ δ : Ordinal.{u}} (hγδ : γ ≤ δ)
      (hγ : ordinalDepth z = γ) :
      transfiniteSet z (δ + 1) = transfiniteSet z δ :=
    (ordinalDepth_le_iff hz).mp (hγ ▸ hγδ)

end PointedUnionPreservation

end Papers.arxiv_2606_01499
