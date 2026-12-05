module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengmao He, "The product of two Scott sober complete lattices is not always Scott sober",
arXiv:2609.39246 (2026), https://arxiv.org/abs/2609.39246. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_39246.ScottSobrietyTransfer

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Scott-Closed Support Reduction and Ideal-Join Helpers for `Γ P`

This module develops reusable Scott-topology and `Gamma P` infrastructure for sobriety proofs on
`Σ Γ P` (used in Lemma 4.8 of Zhengmao He, "The product of two Scott sober complete lattices is
not always Scott sober", `arXiv:2609.39246`):

- Principal Scott-closed elements `downG x` and carrier extraction `gCarrier F`.
- Closure of images under Scott-continuous maps `imageClosureGamma f`.
- Restriction and extension between `Gamma P` and `Gamma S` for a Scott-closed subset `S ⊆ P`
  (`restClosed`, `extClosed`), reducing irreducibles to the union of supports
  (`reduce_to_union_support`).
- The ideal-join closed set `J` (`claim1_ideal_join`) and open-complement quotient `W = Jᶜ`
  (`openRestGamma`, `openExtGamma`, `claim2_and_claim3`).

## Main declarations

- `Papers.arxiv_2609_39246.gCarrier`, `Papers.arxiv_2609_39246.downG`,
  `Papers.arxiv_2609_39246.imageClosureGamma`: basic `Gamma P` operations.
- `Papers.arxiv_2609_39246.restClosed`, `Papers.arxiv_2609_39246.extClosed`,
  `Papers.arxiv_2609_39246.reduce_to_union_support`: closed-support reduction for `Σ Γ P`.
- `Papers.arxiv_2609_39246.claim1_ideal_join`, `Papers.arxiv_2609_39246.openRestGamma`,
  `Papers.arxiv_2609_39246.openExtGamma`, `Papers.arxiv_2609_39246.claim2_and_claim3`:
  ideal-join construction and open-complement reduction.

## Source correspondence

- `arXiv:2609.39246`
  `The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`:
  Section "Main Results", Lemma 4.8 Claims 1–3 (compiled lines 491–545).

## Formalization Notes

None.
-/

public section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2609_39246

/-! ### 1. Reusable Scott-Topology and `Gamma P` Helpers -/

section ScottHelpers

/-- Underlying subset of `P` corresponding to a Scott-closed element `F : Gamma P`. -/
@[expose] def gCarrier {P : Type*} [Preorder P] (F : Gamma P) : Set P :=
  WithScott.toScott ⁻¹' (F : Set (WithScott P))

/-- Unfolding equation for `gCarrier`. -/
theorem gCarrier_def {P : Type*} [Preorder P] (F : Gamma P) :
    gCarrier F = WithScott.toScott ⁻¹' (F : Set (WithScott P)) := rfl

@[simp] theorem mem_gCarrier_iff {P : Type*} [Preorder P] {F : Gamma P} {x : P} :
    x ∈ gCarrier F ↔ WithScott.toScott x ∈ (F : Set (WithScott P)) := Iff.rfl

/-- Principal Scott-closed subset `↓x` as an element of `Gamma P`. -/
@[expose] def downG {P : Type*} [Preorder P] (x : P) : Gamma P :=
  Closeds.closure ({WithScott.toScott x} : Set (WithScott P))

/-- Unfolding equation for `downG`. -/
theorem downG_def {P : Type*} [Preorder P] (x : P) :
    downG x = Closeds.closure ({WithScott.toScott x} : Set (WithScott P)) := rfl

/-- The carrier of `downG x` in a partial order is `Iic x`. -/
theorem gCarrier_downG {P : Type*} [PartialOrder P] (x : P) :
    gCarrier (downG x) = Iic x := by
  ext y
  change WithScott.toScott y ∈ closure ({WithScott.toScott x} : Set (WithScott P)) ↔ y ≤ x
  rw [IsScott.closure_singleton]
  exact Iff.rfl

/-- `downG x ≤ F` if and only if `x ∈ gCarrier F`. -/
@[simp] theorem downG_le_iff {P : Type*} [PartialOrder P] {x : P} {F : Gamma P} :
    downG x ≤ F ↔ x ∈ gCarrier F := by
  rw [downG, Closeds.closure_le, singleton_subset_iff]
  exact Iff.rfl

/-- Monotonicity of `downG`. -/
theorem downG_mono {P : Type*} [PartialOrder P] {x y : P} (h : x ≤ y) :
    downG x ≤ downG y := by
  rw [downG_le_iff, gCarrier_downG]
  exact h

/-- `gCarrier F` is a lower set. -/
theorem gCarrier_isLowerSet {P : Type*} [Preorder P] (F : Gamma P) :
    IsLowerSet (gCarrier F) :=
  (isClosed_withScott_iff.mp F.isClosed).1

/-- `gCarrier F` is closed under directed least upper bounds. -/
theorem gCarrier_dirSupClosed {P : Type*} [Preorder P] (F : Gamma P)
    {D : Set P} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    {u : P} (hu : IsLUB D u) (hDsub : D ⊆ gCarrier F) : u ∈ gCarrier F :=
  (isClosed_withScott_iff.mp F.isClosed).2 hDne hDdir hu hDsub

/-- Membership in `gCarrier (sSup 𝒟)` in terms of Scott closure of the union. -/
theorem mem_gCarrier_sSup_iff {P : Type*} [Preorder P] {𝒟 : Set (Gamma P)} {x : P} :
    x ∈ gCarrier (sSup 𝒟) ↔
      WithScott.toScott x ∈ closure (⋃ F ∈ 𝒟, (F : Set (WithScott P))) := by
  change WithScott.toScott x ∈ ((sSup 𝒟 : Gamma P) : Set (WithScott P)) ↔ _
  rw [Closeds.coe_sSup, sUnion_image]

/-- A Scott-continuous map `f : P → Q` induces a continuous map `WithScott P → WithScott Q`. -/
theorem continuous_toScott_of_scottContinuous {P Q : Type*} [Preorder P] [Preorder Q]
    {f : P → Q} (hf : ScottContinuous f) :
    Continuous (fun x : WithScott P ↦ WithScott.toScott (f (WithScott.ofScott x))) := by
  rw [← IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial),
    scottContinuousOn_univ]
  intro D hDne hDdir u hu
  have hu' : IsLUB (WithScott.ofScott '' D) (WithScott.ofScott u) :=
    ⟨by rintro _ ⟨d, hd, rfl⟩; exact hu.1 hd, fun b hb ↦ hu.2 fun d hd ↦ hb ⟨d, hd, rfl⟩⟩
  have hflub := hf (hDne.image WithScott.ofScott) (directedOn_image.mpr hDdir) hu'
  have himg : (fun x : WithScott P ↦ WithScott.toScott (f (WithScott.ofScott x))) '' D =
      WithScott.toScott '' (f '' (WithScott.ofScott '' D)) := by
    ext y; simp [image_image]
  rw [himg]
  exact ⟨by rintro _ ⟨d, hd, rfl⟩; exact hflub.1 hd,
    fun b hb ↦ hflub.2 fun d hd ↦ hb ⟨d, hd, rfl⟩⟩

/-- Scott closure of the image of `F : Gamma P` under `f : P → Q`. -/
@[expose] def imageClosureGamma {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q)
    (F : Gamma P) : Gamma Q :=
  Closeds.closure (WithScott.toScott '' (f '' gCarrier F))

/-- Unfolding equation for `imageClosureGamma`. -/
theorem imageClosureGamma_def {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q)
    (F : Gamma P) :
    imageClosureGamma f F = Closeds.closure (WithScott.toScott '' (f '' gCarrier F)) := rfl

/-- Monotonicity of `imageClosureGamma f`. -/
theorem imageClosureGamma_mono {P Q : Type*} [Preorder P] [Preorder Q] (f : P → Q) :
    Monotone (imageClosureGamma f) := fun _ _ hFG ↦
  Closeds.closure_le.mpr (subset_closure.trans' (image_mono (image_mono hFG)))

/-- `imageClosureGamma f` is Scott-continuous whenever `f` is Scott-continuous. -/
theorem imageClosureGamma_scottContinuous {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} (hf : ScottContinuous f) :
    ScottContinuous (imageClosureGamma f) := by
  intro 𝒟 h𝒟ne h𝒟dir S hSlub
  have hS : S = sSup 𝒟 := hSlub.unique (isLUB_sSup 𝒟)
  subst hS
  refine ⟨fun _ ⟨D, hD, hDeq⟩ ↦ hDeq ▸ imageClosureGamma_mono f (le_sSup hD), fun B hB ↦ ?_⟩
  rw [imageClosureGamma, Closeds.closure_le]
  rintro _ ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
  have hpreCl : IsClosed (WithScott.ofScott ⁻¹' (f ⁻¹' gCarrier B)) := by
    have hcont := continuous_toScott_of_scottContinuous hf
    have heq : WithScott.ofScott ⁻¹' (f ⁻¹' gCarrier B) =
        (fun z : WithScott P ↦ WithScott.toScott (f (WithScott.ofScott z))) ⁻¹'
          (B : Set (WithScott Q)) := by
      ext z; rfl
    rw [heq]
    exact B.isClosed.preimage hcont
  let B' : Gamma P := ⟨WithScott.ofScott ⁻¹' (f ⁻¹' gCarrier B), hpreCl⟩
  have hsubB' : sSup 𝒟 ≤ B' := by
    refine sSup_le fun D hD𝒟 z hzD ↦ ?_
    have hle : imageClosureGamma f D ≤ B := hB (mem_image_of_mem (imageClosureGamma f) hD𝒟)
    exact hle (subset_closure ⟨f (WithScott.ofScott z), ⟨WithScott.ofScott z, hzD, rfl⟩, rfl⟩)
  exact hsubB' hxS

/-- Joining with a fixed principal `downG t` is Scott-continuous on `Gamma P`. -/
theorem addPrincipalGamma_scottContinuous {P : Type*} [PartialOrder P] (t : P) :
    ScottContinuous (fun F : Gamma P ↦ F ⊔ downG t) := by
  intro 𝒟 h𝒟ne h𝒟dir S hSlub
  have hS : S = sSup 𝒟 := hSlub.unique (isLUB_sSup 𝒟)
  subst hS
  refine ⟨fun _ ⟨D, hD, hDeq⟩ ↦ hDeq ▸ sup_le_sup_right (le_sSup hD) _, fun B hB ↦ ?_⟩
  obtain ⟨D₀, hD₀⟩ := h𝒟ne
  have hle₀ : D₀ ⊔ downG t ≤ B := hB (mem_image_of_mem _ hD₀)
  refine sup_le (sSup_le fun D hD𝒟 ↦ ?_) (le_sup_right.trans hle₀)
  exact le_sup_left.trans (hB (mem_image_of_mem _ hD𝒟))

/-- `E.sup downG ≤ B` if and only if `(E : Set P) ⊆ gCarrier B`. -/
theorem finsetSup_downG_le_iff {P : Type*} [PartialOrder P] (E : Finset P) (B : Gamma P) :
    E.sup downG ≤ B ↔ (E : Set P) ⊆ gCarrier B := by
  rw [Finset.sup_le_iff]
  exact ⟨fun h x hx ↦ downG_le_iff.mp (h x hx), fun h x hx ↦ downG_le_iff.mpr (h hx)⟩

/-- `F ⊔ J` is the directed supremum of `F ⊔ E.sup downG` over finite subsets `E ⊆ J`. -/
theorem isLUB_sup_finsetDownG {P : Type*} [PartialOrder P] (F : Gamma P) (J : Set P)
    (hJcl : IsClosed (WithScott.ofScott ⁻¹' J)) :
    IsLUB {G : Gamma P | ∃ E : Finset P, (E : Set P) ⊆ J ∧ G = F ⊔ E.sup downG}
      (F ⊔ ⟨WithScott.ofScott ⁻¹' J, hJcl⟩) := by
  classical
  refine ⟨?_, fun B hB ↦ ?_⟩
  · rintro _ ⟨E, hEJ, rfl⟩
    refine sup_le le_sup_left (le_sup_right.trans' ?_)
    rw [finsetSup_downG_le_iff]
    exact hEJ
  · have hFB : F ≤ B := hB ⟨∅, by simp, by simp⟩
    refine sup_le hFB fun z hzJ ↦ ?_
    have hzJ' : WithScott.ofScott z ∈ J := hzJ
    have hle : F ⊔ ({WithScott.ofScott z} : Finset P).sup downG ≤ B :=
      hB ⟨{WithScott.ofScott z}, by simp [hzJ'], rfl⟩
    have hmem : z ∈ (F ⊔ ({WithScott.ofScott z} : Finset P).sup downG : Gamma P) :=
      Or.inr (downG_le_iff.mp (Finset.le_sup (Finset.mem_singleton_self (WithScott.ofScott z))))
    exact hle hmem

/-- Any nonempty open subset `U` of an irreducible closed set `C` is dense in `C`. -/
theorem isIrreducible_closure_inter_open {X : Type*} [TopologicalSpace X] {C U : Set X}
    (hCirr : IsIrreducible C) (hCcl : IsClosed C) (hUopen : IsOpen U) (hne : (C ∩ U).Nonempty) :
    closure (C ∩ U) = C := by
  refine Subset.antisymm (closure_minimal inter_subset_left hCcl) fun x hxC ↦ ?_
  rw [mem_closure_iff]
  intro V hVopen hxV
  obtain ⟨y, hyC, hyV, hyU⟩ := hCirr.isPreirreducible V U hVopen hUopen ⟨x, hxC, hxV⟩ hne
  exact ⟨y, hyV, hyC, hyU⟩

end ScottHelpers

/-! ### 2. Closed-Support Reduction and Ideal-Join Lemmas (Claims 1–3) -/

section SupportReduction

/-- Restriction of `F : Gamma P` to a Scott-closed subset `S ⊆ P`. -/
@[expose] def restClosed {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    {S : Set P} (hS : IsClosed (WithScott.ofScott ⁻¹' S)) (F : Gamma P) : Gamma S :=
  ⟨WithScott.ofScott ⁻¹' ((Subtype.val : S → P) ⁻¹' gCarrier F), by
    rw [isClosed_scott_subtype_iff_of_isClosed hS]
    have heq : WithScott.ofScott ⁻¹' ((Subtype.val : S → P) ''
        ((Subtype.val : S → P) ⁻¹' gCarrier F)) =
        (WithScott.ofScott ⁻¹' S) ∩ (F : Set (WithScott P)) := by
      ext x
      constructor
      · rintro ⟨⟨y, hyS⟩, hyF, hyxeq⟩
        have hyx : WithScott.toScott y = x := congrArg WithScott.toScott hyxeq
        exact ⟨hyx ▸ hyS, hyx ▸ hyF⟩
      · rintro ⟨hxS, hxF⟩
        exact ⟨⟨WithScott.ofScott x, hxS⟩, hxF, rfl⟩
    rw [heq]
    exact hS.inter F.isClosed⟩

/-- Unfolding equation for `restClosed`. -/
theorem restClosed_def {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    {S : Set P} (hS : IsClosed (WithScott.ofScott ⁻¹' S)) (F : Gamma P) :
    (restClosed hS F : Set (WithScott S)) =
      WithScott.ofScott ⁻¹' ((Subtype.val : S → P) ⁻¹' gCarrier F) := rfl

/-- Extension of `G : Gamma S` to `Gamma P` for a Scott-closed subset `S ⊆ P`. -/
@[expose] def extClosed {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    {S : Set P} (hS : IsClosed (WithScott.ofScott ⁻¹' S)) (G : Gamma S) : Gamma P :=
  ⟨WithScott.ofScott ⁻¹' ((Subtype.val : S → P) '' gCarrier G),
    (isClosed_scott_subtype_iff_of_isClosed hS _).mp G.isClosed⟩

/-- Unfolding equation for `extClosed`. -/
theorem extClosed_def {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    {S : Set P} (hS : IsClosed (WithScott.ofScott ⁻¹' S)) (G : Gamma S) :
    (extClosed hS G : Set (WithScott P)) =
      WithScott.ofScott ⁻¹' ((Subtype.val : S → P) '' gCarrier G) := rfl

/-- `restClosed hS` is a left inverse to `extClosed hS`. -/
theorem restClosed_extClosed {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    {S : Set P} (hS : IsClosed (WithScott.ofScott ⁻¹' S)) (G : Gamma S) :
    restClosed hS (extClosed hS G) = G := by
  ext x
  change (WithScott.ofScott x).1 ∈ (Subtype.val : S → P) '' gCarrier G ↔
    x ∈ (G : Set (WithScott S))
  refine ⟨fun ⟨y, hyG, hyx⟩ ↦ ?_, fun hxG ↦ ⟨WithScott.ofScott x, hxG, rfl⟩⟩
  have hy : y = WithScott.ofScott x := Subtype.ext hyx
  rw [← WithScott.toScott_ofScott x, ← hy]
  exact hyG

/-- `extClosed hS (restClosed hS F) = F` when `gCarrier F ⊆ S`. -/
theorem extClosed_restClosed_of_le {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    {S : Set P} (hS : IsClosed (WithScott.ofScott ⁻¹' S)) {F : Gamma P} (hFS : gCarrier F ⊆ S) :
    extClosed hS (restClosed hS F) = F := by
  ext x
  change WithScott.ofScott x ∈ (Subtype.val : S → P) '' ((Subtype.val : S → P) ⁻¹' gCarrier F) ↔
    x ∈ (F : Set (WithScott P))
  refine ⟨fun ⟨w, hyF, hyx⟩ ↦ ?_, fun hxF ↦ ⟨⟨WithScott.ofScott x, hFS hxF⟩, hxF, rfl⟩⟩
  have hyx' : WithScott.toScott w.1 = x := by simpa using congrArg WithScott.toScott hyx
  rw [← hyx']
  exact hyF

/-- `extClosed hS` is Scott-continuous. -/
theorem extClosed_scottContinuous {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    {S : Set P} (hS : IsClosed (WithScott.ofScott ⁻¹' S)) :
    ScottContinuous (extClosed hS) := by
  intro 𝒟 h𝒟ne h𝒟dir G hGlub
  have hG : G = sSup 𝒟 := hGlub.unique (isLUB_sSup 𝒟)
  subst hG
  refine ⟨fun _ ⟨D, hD, hDeq⟩ ↦ hDeq ▸ fun _ ⟨u, huD, hux⟩ ↦
    ⟨u, (le_sSup hD : D ≤ sSup 𝒟) huD, hux⟩, fun B hB ↦ ?_⟩
  have hBrest : sSup 𝒟 ≤ restClosed hS B := by
    refine sSup_le fun D hD𝒟 x hxD ↦ ?_
    have hle : extClosed hS D ≤ B := hB (mem_image_of_mem (extClosed hS) hD𝒟)
    exact hle ⟨WithScott.ofScott x, hxD, rfl⟩
  rintro _ ⟨u, huS, rfl⟩
  exact hBrest huS

/-- Directed least upper bounds in a Scott-closed subtype `S` coincide with those in `P`. -/
theorem isLUB_subtype_of_isClosed_scott {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {S : Set P} (hS : IsClosed (WithScott.ofScott ⁻¹' S))
    {D : Set S} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) {u : S} :
    have _ : Order.IsDirectedComplete S := isDirectedComplete_subtype_of_isClosed_scott hS
    IsLUB D u ↔ IsLUB ((Subtype.val : S → P) '' D) u.1 := by
  have _ : Order.IsDirectedComplete S := isDirectedComplete_subtype_of_isClosed_scott hS
  have hSdsc := (isClosed_withScott_iff.mp hS).2
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := Order.IsDirectedComplete.exists_isLUB (hDne.image Subtype.val)
      (directedOn_image.mpr hDdir)
    have hvS : v ∈ S := hSdsc (hDne.image Subtype.val) (directedOn_image.mpr hDdir) hv
      (by rintro _ ⟨d, _, rfl⟩; exact d.2)
    have huv : u = ⟨v, hvS⟩ := hu.unique ⟨fun d hd ↦ hv.1 ⟨d, hd, rfl⟩,
      fun b hb ↦ hv.2 (by rintro _ ⟨d, hd, rfl⟩; exact hb hd)⟩
    simpa [huv] using hv
  · intro hu'
    refine ⟨fun d hd ↦ hu'.1 ⟨d, hd, rfl⟩, fun b hb ↦ hu'.2 ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hb hd

/-- Directed least upper bounds in a Scott-open subtype `V` coincide with those in `P`. -/
theorem isLUB_subtype_of_isOpen_scott {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {V : Set P} (hV : IsOpen[scott P univ] V)
    {D : Set V} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) {u : V} :
    have _ : Order.IsDirectedComplete V := isDirectedComplete_subtype_of_isOpen_scott hV
    IsLUB D u ↔ IsLUB ((Subtype.val : V → P) '' D) u.1 := by
  have _ : Order.IsDirectedComplete V := isDirectedComplete_subtype_of_isOpen_scott hV
  have hVup : IsUpperSet V := (isOpen_scott_iff.mp hV).1
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := Order.IsDirectedComplete.exists_isLUB (hDne.image Subtype.val)
      (directedOn_image.mpr hDdir)
    have hvV : v ∈ V := hVup (hv.1 ⟨hDne.some, hDne.some_mem, rfl⟩) hDne.some.2
    have huv : u = ⟨v, hvV⟩ := hu.unique ⟨fun d hd ↦ hv.1 ⟨d, hd, rfl⟩,
      fun b hb ↦ hv.2 (by rintro _ ⟨d, hd, rfl⟩; exact hb hd)⟩
    simpa [huv] using hv
  · intro hu'
    refine ⟨fun d hd ↦ hu'.1 ⟨d, hd, rfl⟩, fun b hb ↦ hu'.2 ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hb hd

/-- Reduction of an irreducible closed set `𝒜 ⊆ Σ Γ P` to a Scott-closed support `S` covered by
`𝒜S`. -/
theorem reduce_to_union_support {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    {𝒜 : Set (WithScott (Gamma P))} (h𝒜irr : IsIrreducible 𝒜) (h𝒜cl : IsClosed 𝒜) :
    ∃ (S : Set P) (hS : IsClosed (WithScott.ofScott ⁻¹' S)),
      have _ : Order.IsDirectedComplete S := isDirectedComplete_subtype_of_isClosed_scott hS
      ∃ 𝒜S : Set (WithScott (Gamma S)),
        IsIrreducible 𝒜S ∧ IsClosed 𝒜S ∧
        (∀ s : S, ∃ G ∈ 𝒜S, s ∈ gCarrier (WithScott.ofScott G)) ∧
        (∀ Gmax : WithScott (Gamma S), IsGreatest 𝒜S Gmax →
          ∃ Fmax : WithScott (Gamma P), IsGreatest 𝒜 Fmax) := by
  classical
  let S : Set P := ⋃ F ∈ 𝒜, gCarrier (WithScott.ofScott F)
  let xi : WithScott P → WithScott (Gamma P) :=
    fun u ↦ WithScott.toScott (downG (WithScott.ofScott u))
  have hxicont : Continuous xi := by
    refine continuous_toScott_of_scottContinuous fun D hDne hDdir u hu ↦ ⟨?_, fun B hB ↦ ?_⟩
    · rintro _ ⟨d, hd, rfl⟩; exact downG_mono (hu.1 hd)
    · rw [downG_le_iff]
      refine gCarrier_dirSupClosed B hDne hDdir hu fun d hdD ↦ ?_
      exact downG_le_iff.mp (hB (mem_image_of_mem downG hdD))
  have hSeq : WithScott.ofScott ⁻¹' S = xi ⁻¹' 𝒜 := by
    ext u
    simp only [S, xi, gCarrier, mem_preimage, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨F, hF𝒜, huF⟩
      exact (IsScott.isLowerSet_of_isClosed h𝒜cl) (downG_le_iff.mpr huF) hF𝒜
    · intro hu𝒜
      exact ⟨xi u, hu𝒜, downG_le_iff.mp le_rfl⟩
  have hS : IsClosed (WithScott.ofScott ⁻¹' S) := hSeq ▸ h𝒜cl.preimage hxicont
  have _ : Order.IsDirectedComplete S := isDirectedComplete_subtype_of_isClosed_scott hS
  let extW : WithScott (Gamma S) → WithScott (Gamma P) :=
    fun G ↦ WithScott.toScott (extClosed hS (WithScott.ofScott G))
  let restW : WithScott (Gamma P) → WithScott (Gamma S) :=
    fun F ↦ WithScott.toScott (restClosed hS (WithScott.ofScott F))
  let 𝒜S : Set (WithScott (Gamma S)) := extW ⁻¹' 𝒜
  have hrestW_extW : ∀ G, restW (extW G) = G := fun G ↦
    congrArg WithScott.toScott (restClosed_extClosed hS (WithScott.ofScott G))
  have hextW_cont : Continuous extW :=
    continuous_toScott_of_scottContinuous (extClosed_scottContinuous hS)
  have hextW_img : extW '' 𝒜S = 𝒜 := by
    ext F
    constructor
    · rintro ⟨G, hG𝒜S, rfl⟩; exact hG𝒜S
    · intro hF𝒜
      have hFS : gCarrier (WithScott.ofScott F) ⊆ S := fun x hxF ↦ mem_biUnion hF𝒜 hxF
      have heq : extW (restW F) = F :=
        WithScott.ofScott.injective (extClosed_restClosed_of_le hS hFS)
      refine ⟨restW F, ?_, heq⟩
      change extW (restW F) ∈ 𝒜
      rwa [heq]
  have hextW_closedMap :
      ∀ ℬ : Set (WithScott (Gamma S)), IsClosed ℬ → IsClosed (extW '' ℬ) := by
    intro ℬ hℬcl
    rw [isClosed_withScott_iff]
    refine ⟨?_, ?_⟩
    · rintro _ F hFle ⟨G, hGℬ, rfl⟩
      have hFS : gCarrier (WithScott.ofScott F) ⊆ S := by
        intro x hxF
        obtain ⟨u, _, hux⟩ := hFle hxF
        have hux' : u.1 = x := congrArg WithScott.ofScott hux
        exact hux' ▸ u.2
      have heq : extW (restW F) = F :=
        WithScott.ofScott.injective (extClosed_restClosed_of_le hS hFS)
      refine ⟨restW F, (IsScott.isLowerSet_of_isClosed hℬcl) ?_ hGℬ, heq⟩
      intro x hxF
      obtain ⟨u, huG, humeq⟩ := hFle hxF
      have heq' : u = WithScott.ofScott x := Subtype.ext humeq
      change x ∈ ((WithScott.ofScott G : Gamma S) : Set (WithScott S))
      rw [← WithScott.toScott_ofScott x, ← heq']
      exact huG
    · intro 𝒞 h𝒞ne h𝒞dir T hTlub h𝒞sub
      have hT : T = WithScott.toScott (sSup (WithScott.ofScott '' 𝒞)) := by
        refine hTlub.unique ⟨fun D hD ↦ le_sSup (α := Gamma P) ⟨D, hD, rfl⟩,
          fun B hB ↦ sSup_le (α := Gamma P) (by rintro _ ⟨D, hD, rfl⟩; exact hB hD)⟩
      subst hT
      have himg_ne : (restW '' 𝒞).Nonempty := h𝒞ne.image restW
      have himg_dir : DirectedOn (· ≤ ·) (restW '' 𝒞) := by
        rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
        obtain ⟨F₃, hF₃, h₁, h₂⟩ := h𝒞dir F₁ hF₁ F₂ hF₂
        exact ⟨restW F₃, ⟨F₃, hF₃, rfl⟩, fun x hx ↦ h₁ hx, fun x hx ↦ h₂ hx⟩
      have hsubℬ : restW '' 𝒞 ⊆ ℬ := by
        rintro _ ⟨F, hF𝒞, rfl⟩
        obtain ⟨G, hGℬ, rfl⟩ := h𝒞sub hF𝒞
        simpa [hrestW_extW] using hGℬ
      let M : WithScott (Gamma S) :=
        WithScott.toScott (sSup (WithScott.ofScott '' (restW '' 𝒞)))
      have hMlub : IsLUB (restW '' 𝒞) M :=
        ⟨fun D hD ↦ le_sSup (α := Gamma S) ⟨D, hD, rfl⟩,
          fun B hB ↦ sSup_le (α := Gamma S) (by rintro _ ⟨D, hD, rfl⟩; exact hB hD)⟩
      have hMℬ : M ∈ ℬ := (isClosed_withScott_iff.mp hℬcl).2 himg_ne himg_dir hMlub hsubℬ
      have heqC : extW '' (restW '' 𝒞) = 𝒞 := by
        ext F
        constructor
        · rintro ⟨_, ⟨F', hF'𝒞, rfl⟩, rfl⟩
          obtain ⟨G, _, rfl⟩ := h𝒞sub hF'𝒞
          simpa [hrestW_extW] using hF'𝒞
        · intro hF𝒞
          obtain ⟨G, hGℬ, rfl⟩ := h𝒞sub hF𝒞
          exact ⟨G, ⟨extW G, hF𝒞, hrestW_extW G⟩, rfl⟩
      have hsc := (IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial)).mpr
        hextW_cont
      have hLUB := hsc trivial himg_ne himg_dir hMlub
      rw [heqC] at hLUB
      exact ⟨M, hMℬ, hLUB.unique hTlub⟩
  have h𝒜S_irr : IsIrreducible 𝒜S := by
    refine ⟨?_, ?_⟩
    · obtain ⟨F₀, hF₀⟩ := h𝒜irr.nonempty
      rw [← hextW_img] at hF₀
      obtain ⟨G₀, hG₀, _⟩ := hF₀
      exact ⟨G₀, hG₀⟩
    · intro U V hUopen hVopen ⟨G₁, hG₁𝒜S, hG₁U⟩ ⟨G₂, hG₂𝒜S, hG₂V⟩
      let U' : Set (WithScott (Gamma P)) := (extW '' Uᶜ)ᶜ
      let V' : Set (WithScott (Gamma P)) := (extW '' Vᶜ)ᶜ
      have hU'open : IsOpen U' := (hextW_closedMap Uᶜ hUopen.isClosed_compl).isOpen_compl
      have hV'open : IsOpen V' := (hextW_closedMap Vᶜ hVopen.isClosed_compl).isOpen_compl
      have hmemU' : ∀ G, extW G ∈ U' ↔ G ∈ U := fun G ↦
        ⟨fun h ↦ by by_contra hGU; exact h ⟨G, hGU, rfl⟩,
         fun hGU ⟨G', hG'U, heq⟩ ↦ hG'U (Function.LeftInverse.injective hrestW_extW heq ▸ hGU)⟩
      have hmemV' : ∀ G, extW G ∈ V' ↔ G ∈ V := fun G ↦
        ⟨fun h ↦ by by_contra hGV; exact h ⟨G, hGV, rfl⟩,
         fun hGV ⟨G', hG'V, heq⟩ ↦ hG'V (Function.LeftInverse.injective hrestW_extW heq ▸ hGV)⟩
      obtain ⟨F, hF𝒜, hFU', hFV'⟩ := h𝒜irr.isPreirreducible U' V' hU'open hV'open
        ⟨extW G₁, hG₁𝒜S, (hmemU' G₁).mpr hG₁U⟩ ⟨extW G₂, hG₂𝒜S, (hmemV' G₂).mpr hG₂V⟩
      rw [← hextW_img] at hF𝒜
      obtain ⟨G, hG𝒜S, rfl⟩ := hF𝒜
      exact ⟨G, hG𝒜S, (hmemU' G).mp hFU', (hmemV' G).mp hFV'⟩
  refine ⟨S, hS, 𝒜S, h𝒜S_irr, h𝒜cl.preimage hextW_cont, ?_, ?_⟩
  · intro s
    obtain ⟨F, hF𝒜, hsF⟩ := mem_iUnion₂.mp s.2
    have hFS : gCarrier (WithScott.ofScott F) ⊆ S := fun x hxF ↦ mem_biUnion hF𝒜 hxF
    have heq : extW (restW F) = F :=
      WithScott.ofScott.injective (extClosed_restClosed_of_le hS hFS)
    refine ⟨restW F, ?_, hsF⟩
    change extW (restW F) ∈ 𝒜
    rwa [heq]
  · intro Gmax hGmax
    refine ⟨extW Gmax, hGmax.1, fun F hF𝒜 ↦ ?_⟩
    rw [← hextW_img] at hF𝒜
    obtain ⟨G, hG𝒜S, rfl⟩ := hF𝒜
    exact (extClosed_scottContinuous hS).monotone (hGmax.2 hG𝒜S)

/-- **Claim 1**: The set `J = {x ∈ S | ∀ F ∈ 𝒜S, F ⊔ ↓x ∈ 𝒜S}` is Scott-closed in `S` and
satisfies `F ⊔ J ∈ 𝒜S` for all `F ∈ 𝒜S` and `J ∈ 𝒜S`. -/
theorem claim1_ideal_join {S : Type*} [PartialOrder S]
    {𝒜S : Set (WithScott (Gamma S))} (h𝒜S_irr : IsIrreducible 𝒜S) (h𝒜S_cl : IsClosed 𝒜S) :
    let J : Set S :=
      {x : S | ∀ F ∈ 𝒜S, WithScott.toScott (WithScott.ofScott F ⊔ downG x) ∈ 𝒜S}
    ∃ hJcl : IsClosed (WithScott.ofScott ⁻¹' J),
      (∀ F ∈ 𝒜S,
        WithScott.toScott (WithScott.ofScott F ⊔ ⟨WithScott.ofScott ⁻¹' J, hJcl⟩) ∈ 𝒜S) ∧
        WithScott.toScott ⟨WithScott.ofScott ⁻¹' J, hJcl⟩ ∈ 𝒜S := by
  classical
  let J : Set S :=
    {x : S | ∀ F ∈ 𝒜S, WithScott.toScott (WithScott.ofScott F ⊔ downG x) ∈ 𝒜S}
  have hr_cont : ∀ F : Gamma S,
      Continuous (fun x : WithScott S ↦ WithScott.toScott (F ⊔ downG (WithScott.ofScott x))) := by
    intro F
    refine continuous_toScott_of_scottContinuous (f := fun x : S ↦ F ⊔ downG x)
      fun ⦃D⦄ hDne hDdir ⦃u⦄ hu ↦ ⟨?_, fun B hB ↦ ?_⟩
    · rintro _ ⟨d, hd, rfl⟩; exact sup_le_sup_left (downG_mono (hu.1 hd)) _
    · have ⟨d₀, hd₀⟩ := hDne
      have hle₀ : F ⊔ downG d₀ ≤ B := hB (mem_image_of_mem _ hd₀)
      refine sup_le (le_sup_left.trans hle₀) (downG_le_iff.mpr ?_)
      refine gCarrier_dirSupClosed B hDne hDdir hu fun d hdD ↦ ?_
      exact downG_le_iff.mp (le_sup_right.trans (hB (mem_image_of_mem _ hdD)))
  have hJeq : WithScott.ofScott ⁻¹' J =
      ⋂ F ∈ 𝒜S, (fun x : WithScott S ↦
        WithScott.toScott (WithScott.ofScott F ⊔ downG (WithScott.ofScott x))) ⁻¹' 𝒜S := by
    ext x
    simp only [J, mem_preimage, mem_ofPred_eq, mem_iInter]
  have hJcl : IsClosed (WithScott.ofScott ⁻¹' J) :=
    hJeq ▸ isClosed_biInter fun F _ ↦ h𝒜S_cl.preimage (hr_cont F)
  let JClosed : Gamma S := ⟨WithScott.ofScott ⁻¹' J, hJcl⟩
  have hfin_mem : ∀ (F : WithScott (Gamma S)), F ∈ 𝒜S →
      ∀ (E : Finset S), (E : Set S) ⊆ J →
        WithScott.toScott (WithScott.ofScott F ⊔ E.sup downG) ∈ 𝒜S := by
    intro F hF E
    induction E using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sup_empty, sup_bot_eq]
      exact hF
    | @insert a E ha ih =>
      intro hEJ
      have haJ : a ∈ J := hEJ (Finset.mem_insert_self a E)
      have hE'J : (E : Set S) ⊆ J := fun x hx ↦ hEJ (Finset.mem_insert_of_mem hx)
      have hstep := haJ (WithScott.toScott (WithScott.ofScott F ⊔ E.sup downG)) (ih hE'J)
      have heq : WithScott.ofScott F ⊔ (insert a E).sup downG =
          (WithScott.ofScott F ⊔ E.sup downG) ⊔ downG a := by
        rw [Finset.sup_insert]
        ac_rfl
      rw [heq]
      exact hstep
  have hjoin_mem : ∀ F ∈ 𝒜S, WithScott.toScott (WithScott.ofScott F ⊔ JClosed) ∈ 𝒜S := by
    intro F hF𝒜S
    let 𝒟 : Set (WithScott (Gamma S)) :=
      {G | ∃ E : Finset S, (E : Set S) ⊆ J ∧
        G = WithScott.toScott (WithScott.ofScott F ⊔ E.sup downG)}
    have h𝒟ne : 𝒟.Nonempty :=
      ⟨WithScott.toScott (WithScott.ofScott F ⊔ (∅ : Finset S).sup downG), ∅, by simp, rfl⟩
    have h𝒟dir : DirectedOn (· ≤ ·) 𝒟 := by
      rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩
      refine ⟨WithScott.toScott (WithScott.ofScott F ⊔ (E₁ ∪ E₂).sup downG),
        ⟨E₁ ∪ E₂, ?_, rfl⟩, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx₁ | hx₂
        · exact hE₁ hx₁
        · exact hE₂ hx₂
      · change WithScott.ofScott F ⊔ E₁.sup downG ≤ WithScott.ofScott F ⊔ (E₁ ∪ E₂).sup downG
        exact sup_le_sup_left (Finset.sup_mono Finset.subset_union_left) _
      · change WithScott.ofScott F ⊔ E₂.sup downG ≤ WithScott.ofScott F ⊔ (E₁ ∪ E₂).sup downG
        exact sup_le_sup_left (Finset.sup_mono Finset.subset_union_right) _
    have h𝒟lub : IsLUB 𝒟 (WithScott.toScott (WithScott.ofScott F ⊔ JClosed)) := by
      have hlub0 := isLUB_sup_finsetDownG (WithScott.ofScott F) J hJcl
      refine ⟨?_, fun B hB ↦ ?_⟩
      · rintro _ ⟨E, hEJ, rfl⟩
        exact hlub0.1 ⟨E, hEJ, rfl⟩
      · exact hlub0.2 fun G ⟨E, hEJ, hGeq⟩ ↦ hB ⟨E, hEJ, congrArg WithScott.toScott hGeq⟩
    exact (isClosed_withScott_iff.mp h𝒜S_cl).2 h𝒟ne h𝒟dir h𝒟lub
      (by rintro _ ⟨E, hEJ, rfl⟩; exact hfin_mem F hF𝒜S E hEJ)
  obtain ⟨F₀, hF₀⟩ := h𝒜S_irr.nonempty
  have hbot : WithScott.toScott (⊥ : Gamma S) ∈ 𝒜S :=
    (IsScott.isLowerSet_of_isClosed h𝒜S_cl) (bot_le : (⊥ : Gamma S) ≤ WithScott.ofScott F₀) hF₀
  have hJmem : WithScott.toScott JClosed ∈ 𝒜S := by
    have h := hjoin_mem _ hbot
    simpa using h
  exact ⟨hJcl, hjoin_mem, hJmem⟩

/-- Restriction of `F : Gamma S` to a Scott-open subset `W ⊆ S`. -/
@[expose] def openRestGamma {S : Type*} [PartialOrder S] [Order.IsDirectedComplete S]
    {W : Set S} (hWopen : IsOpen[scott S univ] W) (F : Gamma S) : Gamma W :=
  ⟨WithScott.ofScott ⁻¹' ((Subtype.val : W → S) ⁻¹' gCarrier F),
    (scottClosed_subtype_iff_exists_inter hWopen _).mpr ⟨F, rfl⟩⟩

/-- Unfolding equation for `openRestGamma`. -/
theorem openRestGamma_def {S : Type*} [PartialOrder S] [Order.IsDirectedComplete S]
    {W : Set S} (hWopen : IsOpen[scott S univ] W) (F : Gamma S) :
    (openRestGamma hWopen F : Set (WithScott W)) =
      WithScott.ofScott ⁻¹' ((Subtype.val : W → S) ⁻¹' gCarrier F) := rfl

/-- The complement of a Scott-closed subset of `S` is open in `scott S univ`. -/
theorem isOpen_scott_compl_of_isClosed {S : Type*} [Preorder S] {J : Set S}
    (hJcl : IsClosed (WithScott.ofScott ⁻¹' J)) :
    IsOpen[scott S univ] Jᶜ := by
  let _ : TopologicalSpace S := scott S univ
  exact isOpen_compl_iff.mpr hJcl

/-- Extension of `H : Gamma Jᶜ` to `Gamma S` via `J ∪ H` for a Scott-closed set `J ⊆ S`. -/
@[expose] def openExtGamma {S : Type*} [PartialOrder S] [Order.IsDirectedComplete S]
    {J : Set S} (hJcl : IsClosed (WithScott.ofScott ⁻¹' J)) (H : Gamma (Jᶜ : Set S)) : Gamma S :=
  ⟨WithScott.ofScott ⁻¹' (J ∪ ((Subtype.val : (Jᶜ : Set S) → S) '' gCarrier H)), by
    let _ : TopologicalSpace S := scott S univ
    let _ : TopologicalSpace (Jᶜ : Set S) := scott (Jᶜ : Set S) univ
    have hWopen : IsOpen (Jᶜ : Set S) := isOpen_compl_iff.mpr hJcl
    have hHopen : IsOpen (gCarrier H)ᶜ := isOpen_compl_iff.mpr H.isClosed
    have himgOpen : IsOpen ((Subtype.val : (Jᶜ : Set S) → S) '' (gCarrier H)ᶜ) :=
      (isOpen_scott_subtype_iff_of_isOpen hWopen _).mp hHopen
    have hcompl : (J ∪ ((Subtype.val : (Jᶜ : Set S) → S) '' gCarrier H))ᶜ =
        (Subtype.val : (Jᶜ : Set S) → S) '' (gCarrier H)ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_union, mem_image, not_or, not_exists, not_and]
      constructor
      · rintro ⟨hxJ, hall⟩
        refine ⟨⟨x, hxJ⟩, fun hxH ↦ hall ⟨x, hxJ⟩ hxH rfl, rfl⟩
      · rintro ⟨⟨y, hyJ⟩, hyH, rfl⟩
        exact ⟨hyJ, fun w hwH hwy ↦ hyH ((Subtype.ext hwy : w = ⟨y, hyJ⟩) ▸ hwH)⟩
    have hcl : IsClosed (WithScott.ofScott ⁻¹'
        ((Subtype.val : (Jᶜ : Set S) → S) '' (gCarrier H)ᶜ)ᶜ) := by
      rw [← isOpen_compl_iff, preimage_compl, compl_compl]
      exact himgOpen
    rwa [← hcompl, compl_compl] at hcl⟩

/-- Unfolding equation for `openExtGamma`. -/
theorem openExtGamma_def {S : Type*} [PartialOrder S] [Order.IsDirectedComplete S]
    {J : Set S} (hJcl : IsClosed (WithScott.ofScott ⁻¹' J)) (H : Gamma (Jᶜ : Set S)) :
    (openExtGamma hJcl H : Set (WithScott S)) =
      WithScott.ofScott ⁻¹' (J ∪ ((Subtype.val : (Jᶜ : Set S) → S) '' gCarrier H)) := rfl

/-- `openRestGamma` is a left inverse to `openExtGamma`. -/
theorem openRestGamma_openExtGamma {S : Type*} [PartialOrder S] [Order.IsDirectedComplete S]
    {J : Set S} (hJcl : IsClosed (WithScott.ofScott ⁻¹' J)) (H : Gamma (Jᶜ : Set S)) :
    openRestGamma (isOpen_scott_compl_of_isClosed hJcl) (openExtGamma hJcl H) = H := by
  ext w
  change (WithScott.ofScott w).1 ∈ J ∪ ((Subtype.val : (Jᶜ : Set S) → S) '' gCarrier H) ↔
    w ∈ (H : Set (WithScott (Jᶜ : Set S)))
  constructor
  · rintro (hwJ | ⟨w', hw'H, hweq⟩)
    · exact absurd hwJ (WithScott.ofScott w).2
    · exact (Subtype.ext hweq : w' = w) ▸ hw'H
  · intro hwH
    exact Or.inr ⟨WithScott.ofScott w, hwH, rfl⟩

/-- `openExtGamma hJcl (openRestGamma ... F) = F ⊔ J`. -/
theorem openExtGamma_openRestGamma {S : Type*} [PartialOrder S] [Order.IsDirectedComplete S]
    {J : Set S} (hJcl : IsClosed (WithScott.ofScott ⁻¹' J)) (F : Gamma S) :
    openExtGamma hJcl (openRestGamma (isOpen_scott_compl_of_isClosed hJcl) F) =
      F ⊔ ⟨WithScott.ofScott ⁻¹' J, hJcl⟩ := by
  ext x
  change WithScott.ofScott x ∈
      J ∪ ((Subtype.val : (Jᶜ : Set S) → S) ''
        ((Subtype.val : (Jᶜ : Set S) → S) ⁻¹' gCarrier F)) ↔
    x ∈ (F : Set (WithScott S)) ∨ WithScott.ofScott x ∈ J
  constructor
  · rintro (hxJ | ⟨w, hwF, hwx⟩)
    · exact Or.inr hxJ
    · have hwx' : WithScott.toScott w.1 = x := by simpa using congrArg WithScott.toScott hwx
      exact Or.inl (hwx' ▸ hwF)
  · rintro (hxF | hxJ)
    · by_cases hxJ : WithScott.ofScott x ∈ J
      · exact Or.inl hxJ
      · exact Or.inr ⟨⟨WithScott.ofScott x, hxJ⟩, hxF, rfl⟩
    · exact Or.inl hxJ

/-- `openRestGamma hWopen` is Scott-continuous. -/
theorem openRestGamma_scottContinuous {S : Type*} [PartialOrder S]
    [Order.IsDirectedComplete S] {W : Set S} (hWopen : IsOpen[scott S univ] W) :
    ScottContinuous (openRestGamma hWopen) := by
  intro 𝒟 h𝒟ne h𝒟dir F hFlub
  have hF : F = sSup 𝒟 := hFlub.unique (isLUB_sSup 𝒟)
  subst hF
  let _ : TopologicalSpace W := scott W univ
  refine ⟨fun _ ⟨D, hD, hDeq⟩ ↦ hDeq ▸ fun _ hv ↦ (le_sSup hD : D ≤ sSup 𝒟) hv, fun B hB ↦ ?_⟩
  intro v hv
  change WithScott.toScott (WithScott.ofScott v).1 ∈
    ((sSup 𝒟 : Gamma S) : Set (WithScott S)) at hv
  rw [Closeds.coe_sSup] at hv
  by_contra hvnotB
  have hVopen : IsOpen (gCarrier B)ᶜ := isOpen_compl_iff.mpr B.isClosed
  have hUopen : IsOpen (WithScott.ofScott ⁻¹' ((Subtype.val : W → S) '' (gCarrier B)ᶜ)) :=
    (isOpen_scott_subtype_iff_of_isOpen hWopen _).mp hVopen
  have hmem : WithScott.toScott (WithScott.ofScott v).1 ∈
      WithScott.ofScott ⁻¹' ((Subtype.val : W → S) '' (gCarrier B)ᶜ) :=
    ⟨WithScott.ofScott v, hvnotB, rfl⟩
  obtain ⟨_, ⟨w, hwnotB, hw⟩, _, ⟨D, hD𝒟, rfl⟩, hxD⟩ := mem_closure_iff.mp hv _ hUopen hmem
  have hle : openRestGamma hWopen D ≤ B := hB (mem_image_of_mem (openRestGamma hWopen) hD𝒟)
  have hweq : w.1 = _ := hw
  exact hwnotB (hle (show WithScott.toScott w.1 ∈ (D : Set (WithScott S)) by
    rw [hweq]; exact hxD))

/-- `openExtGamma hJcl` is Scott-continuous. -/
theorem openExtGamma_scottContinuous {S : Type*} [PartialOrder S]
    [Order.IsDirectedComplete S] {J : Set S} (hJcl : IsClosed (WithScott.ofScott ⁻¹' J)) :
    ScottContinuous (openExtGamma hJcl) := by
  intro 𝒟 h𝒟ne h𝒟dir H hHlub
  have hH : H = sSup 𝒟 := hHlub.unique (isLUB_sSup 𝒟)
  subst hH
  let _ : TopologicalSpace S := scott S univ
  have hWopen : IsOpen (Jᶜ : Set S) := isOpen_compl_iff.mpr hJcl
  refine ⟨fun _ ⟨D, hD, hDeq⟩ ↦ hDeq ▸ fun x hx ↦ ?_, fun B hB ↦ ?_⟩
  · rcases hx with hxJ | ⟨w, hwD, hwx⟩
    · exact Or.inl hxJ
    · exact Or.inr ⟨w, (le_sSup hD : D ≤ sSup 𝒟) hwD, hwx⟩
  · rintro x (hxJ | ⟨w, hwH, hwx⟩)
    · obtain ⟨D₀, hD₀⟩ := h𝒟ne
      have hle₀ : openExtGamma hJcl D₀ ≤ B := hB (mem_image_of_mem (openExtGamma hJcl) hD₀)
      exact hle₀ (Or.inl hxJ)
    · have hwx' : WithScott.toScott w.1 = x := by simpa using congrArg WithScott.toScott hwx
      rw [← hwx']
      by_contra hwnotB
      change WithScott.toScott w ∈
        ((sSup 𝒟 : Gamma (Jᶜ : Set S)) : Set (WithScott (Jᶜ : Set S))) at hwH
      rw [Closeds.coe_sSup] at hwH
      have hUopen : IsOpen (gCarrier B)ᶜ := isOpen_compl_iff.mpr B.isClosed
      have hVopen : IsOpen (WithScott.ofScott ⁻¹'
          ((Subtype.val : (Jᶜ : Set S) → S) ⁻¹' (gCarrier B)ᶜ)) := by
        change IsOpen[scott (Jᶜ : Set S) univ]
          ((Subtype.val : (Jᶜ : Set S) → S) ⁻¹' (gCarrier B)ᶜ)
        rw [isOpen_scott_subtype_iff_of_isOpen hWopen]
        have heq : (Subtype.val : (Jᶜ : Set S) → S) ''
            ((Subtype.val : (Jᶜ : Set S) → S) ⁻¹' (gCarrier B)ᶜ) =
            (Jᶜ : Set S) ∩ (gCarrier B)ᶜ := by
          ext y
          exact ⟨fun ⟨⟨z, hzJ⟩, hzB, hzy⟩ ↦ ⟨hzy ▸ hzJ, hzy ▸ hzB⟩,
            fun ⟨hyJ, hyB⟩ ↦ ⟨⟨y, hyJ⟩, hyB, rfl⟩⟩
        rw [heq]
        exact hWopen.inter hUopen
      obtain ⟨_, hw'notB, _, ⟨D, hD𝒟, rfl⟩, hw'D⟩ := mem_closure_iff.mp hwH _ hVopen hwnotB
      have hle : openExtGamma hJcl D ≤ B := hB (mem_image_of_mem (openExtGamma hJcl) hD𝒟)
      exact hw'notB (hle (Or.inr ⟨WithScott.ofScott _, hw'D, rfl⟩))

/-- **Claims 2 and 3**: Passing to the open complement `W = Jᶜ` yields an irreducible closed
subset `𝒞 ⊆ Σ Γ W` covering `W` with no universally absorbing elements, and `⊤ ∈ 𝒞` lifts to
`⊤ ∈ 𝒜S`. -/
theorem claim2_and_claim3 {S : Type*} [PartialOrder S] [Order.IsDirectedComplete S]
    {𝒜S : Set (WithScott (Gamma S))} (h𝒜S_irr : IsIrreducible 𝒜S) (h𝒜S_cl : IsClosed 𝒜S)
    (h𝒜S_cov : ∀ s : S, ∃ G ∈ 𝒜S, s ∈ gCarrier (WithScott.ofScott G))
    {J : Set S} (hJcl : IsClosed (WithScott.ofScott ⁻¹' J))
    (hJjoin : ∀ F ∈ 𝒜S,
      WithScott.toScott (WithScott.ofScott F ⊔ ⟨WithScott.ofScott ⁻¹' J, hJcl⟩) ∈ 𝒜S)
    (hJdef : J =
      {x : S | ∀ F ∈ 𝒜S, WithScott.toScott (WithScott.ofScott F ⊔ downG x) ∈ 𝒜S}) :
    let W : Set S := Jᶜ
    have _ : Order.IsDirectedComplete W :=
      isDirectedComplete_subtype_of_isOpen_scott (isOpen_scott_compl_of_isClosed hJcl)
    let 𝒞 : Set (WithScott (Gamma W)) :=
      (fun F : WithScott (Gamma S) ↦
        WithScott.toScott
          (openRestGamma (isOpen_scott_compl_of_isClosed hJcl) (WithScott.ofScott F))) '' 𝒜S
    IsIrreducible 𝒞 ∧ IsClosed 𝒞 ∧
      (∀ w : W, ∃ C ∈ 𝒞, w ∈ gCarrier (WithScott.ofScott C)) ∧
      (∀ w : W, ∃ C ∈ 𝒞, WithScott.toScott (WithScott.ofScott C ⊔ downG w) ∉ 𝒞) ∧
      (WithScott.toScott (⊤ : Gamma W) ∈ 𝒞 → WithScott.toScott (⊤ : Gamma S) ∈ 𝒜S) := by
  let _ : TopologicalSpace S := scott S univ
  let W : Set S := Jᶜ
  have hWopen : IsOpen W := isOpen_scott_compl_of_isClosed hJcl
  have _ : Order.IsDirectedComplete W := isDirectedComplete_subtype_of_isOpen_scott hWopen
  let qW : WithScott (Gamma S) → WithScott (Gamma W) :=
    fun F ↦ WithScott.toScott (openRestGamma hWopen (WithScott.ofScott F))
  let eW : WithScott (Gamma W) → WithScott (Gamma S) :=
    fun H ↦ WithScott.toScott (openExtGamma hJcl (WithScott.ofScott H))
  let 𝒞 : Set (WithScott (Gamma W)) := qW '' 𝒜S
  have hqW_cont : Continuous qW :=
    continuous_toScott_of_scottContinuous (openRestGamma_scottContinuous hWopen)
  have heW_cont : Continuous eW :=
    continuous_toScott_of_scottContinuous (openExtGamma_scottContinuous hJcl)
  have h𝒞eq : 𝒞 = eW ⁻¹' 𝒜S := by
    ext H
    constructor
    · rintro ⟨F, hF𝒜S, rfl⟩
      have heq : eW (qW F) =
          WithScott.toScott (WithScott.ofScott F ⊔ ⟨WithScott.ofScott ⁻¹' J, hJcl⟩) :=
        WithScott.ofScott.injective (openExtGamma_openRestGamma hJcl (WithScott.ofScott F))
      change eW (qW F) ∈ 𝒜S
      rw [heq]
      exact hJjoin F hF𝒜S
    · intro hH𝒜S
      have heq : qW (eW H) = H :=
        WithScott.ofScott.injective (openRestGamma_openExtGamma hJcl (WithScott.ofScott H))
      exact ⟨eW H, hH𝒜S, heq⟩
  have h𝒞cl : IsClosed 𝒞 := by
    rw [h𝒞eq]
    exact h𝒜S_cl.preimage heW_cont
  refine ⟨h𝒜S_irr.image qW hqW_cont.continuousOn, h𝒞cl, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨F, hF𝒜S, hwF⟩ := h𝒜S_cov w.1
    exact ⟨qW F, ⟨F, hF𝒜S, rfl⟩, hwF⟩
  · intro w
    by_contra! hall
    have hwJ : w.1 ∈
        {x : S | ∀ F ∈ 𝒜S, WithScott.toScott (WithScott.ofScott F ⊔ downG x) ∈ 𝒜S} := by
      intro F hF𝒜S
      have hmem𝒞 :
          WithScott.toScott (openRestGamma hWopen (WithScott.ofScott F) ⊔ downG w) ∈ 𝒞 :=
        hall (qW F) ⟨F, hF𝒜S, rfl⟩
      rw [h𝒞eq] at hmem𝒞
      have hle : WithScott.ofScott F ⊔ downG w.1 ≤
          openExtGamma hJcl (openRestGamma hWopen (WithScott.ofScott F) ⊔ downG w) := by
        rintro x (hxF | hxw)
        · by_cases hxJ : WithScott.ofScott x ∈ J
          · exact Or.inl hxJ
          · exact Or.inr ⟨⟨WithScott.ofScott x, hxJ⟩, Or.inl hxF, rfl⟩
        · by_cases hxJ : WithScott.ofScott x ∈ J
          · exact Or.inl hxJ
          · have hxlew : (⟨WithScott.ofScott x, hxJ⟩ : W) ≤ w :=
              (gCarrier_downG w.1 ▸
                (show WithScott.ofScott x ∈ gCarrier (downG w.1) from hxw) :
                  WithScott.ofScott x ∈ Iic w.1)
            exact Or.inr ⟨⟨WithScott.ofScott x, hxJ⟩, Or.inr (downG_le_iff.mp (downG_mono hxlew)),
              rfl⟩
      exact (IsScott.isLowerSet_of_isClosed h𝒜S_cl) hle hmem𝒞
    exact w.2 (hJdef ▸ hwJ)
  · intro htop𝒞
    dsimp only [𝒞] at h𝒞eq
    rw [h𝒞eq] at htop𝒞
    have heq : openExtGamma hJcl (⊤ : Gamma W) = (⊤ : Gamma S) := by
      ext x
      change WithScott.ofScott x ∈ J ∪ ((Subtype.val : W → S) '' univ) ↔ True
      simp only [image_univ, Subtype.range_val_subtype, mem_union, iff_true]
      exact em (WithScott.ofScott x ∈ J)
    have heq' : eW (WithScott.toScott (⊤ : Gamma W)) = WithScott.toScott (⊤ : Gamma S) :=
      congrArg WithScott.toScott heq
    rwa [← heq']

end SupportReduction

end Papers.arxiv_2609_39246
