module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengmao He, "The product of two Scott sober complete lattices is not always Scott sober",
arXiv:2609.39246 (2026), https://arxiv.org/abs/2609.39246. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Sets.Closeds

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Constructions

/-!
# Scott-Closed Lattices and Sobriety Transfer Criteria (Lemmas 4.1–4.3)

This module develops the canonical Scott-closed set lattice `Gamma P` and formalizes Lemmas 4.1,
4.2, and 4.3 of Zhengmao He, "The product of two Scott sober complete lattices is not always Scott
sober" (`arXiv:2609.39246`):

- **Lemma 4.1** (`scottClosed_subtype_iff_exists_inter`): for a dcpo `P` and Scott-open `V`, the
  Scott-closed subsets of `V` are precisely `{C ∩ V | C ∈ Γ P}`.
- **Lemma 4.2** (`quasiSober_gamma_iff_of_nonPrincipalSups_subset`): for a dcpo `U` and Scott-open
  `V` containing all non-principal directed suprema `N(U)`, `Σ Γ U` is sober iff `Σ Γ V` is sober.
- **Lemma 4.3** (`quasiSober_gamma_inter`): if `Σ Γ P` is sober, `U` is Scott-closed in `P`, and
  `V` is Scott-open in `P`, then `Σ Γ (U ∩ V)` is sober.

## Main declarations

- `Papers.arxiv_2609_39246.Gamma`: canonical complete lattice and coframe
  `TopologicalSpace.Closeds (Topology.WithScott P)`.
- `Papers.arxiv_2609_39246.nonPrincipalSups`: non-principal directed suprema `N(U)`.
- `Papers.arxiv_2609_39246.scottClosed_subtype_iff_exists_inter` (Lemma 4.1).
- `Papers.arxiv_2609_39246.quasiSober_gamma_iff_of_nonPrincipalSups_subset` (Lemma 4.2).
- `Papers.arxiv_2609_39246.quasiSober_gamma_inter` (Lemma 4.3).

## Source correspondence

- `arXiv:2609.39246`
  `The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`:
  Section "Main Results", Lemmas 4.1–4.3 (compiled lines 364–451).

## Formalization Notes

None.
-/

public section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2609_39246

/-! ### 1. Canonical Carriers `Gamma P`, `N(U)`, and Scott-Topology Helpers -/

/-- The complete lattice and coframe $\Gamma P$ of Scott-closed subsets of a preorder `P`. -/
abbrev Gamma (P : Type*) [Preorder P] : Type _ :=
  Closeds (WithScott P)

/-- The set $N(U) = \{\bigvee D \mid D \subseteq U \text{ is directed and } \bigvee D \notin D\}$
of non-principal directed suprema in a partial order `U`. -/
def nonPrincipalSups (U : Type*) [PartialOrder U] : Set U :=
  {u : U | ∃ D : Set U, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧ IsLUB D u ∧ u ∉ D}

/-- Unfolding characterization of `nonPrincipalSups`. -/
theorem mem_nonPrincipalSups_iff {U : Type*} [PartialOrder U] {u : U} :
    u ∈ nonPrincipalSups U ↔
      ∃ D : Set U, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧ IsLUB D u ∧ u ∉ D :=
  Iff.rfl

/-- A subset `s : Set P` is open in `Topology.scott P Set.univ` iff it is upper and
Scott-inaccessible by directed least upper bounds. -/
theorem isOpen_scott_iff {P : Type*} [Preorder P] {s : Set P} :
    IsOpen[scott P univ] s ↔
      IsUpperSet s ∧ ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
        ∀ ⦃u : P⦄, IsLUB D u → u ∈ s → (D ∩ s).Nonempty := by
  let _ : TopologicalSpace P := scott P univ
  have hIS : IsScott P univ := ⟨rfl⟩
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
  rfl

private lemma isLUB_withScott_image_iff {P : Type*} [Preorder P] {D : Set P} {u : P} :
    IsLUB (WithScott.toScott '' D) (WithScott.toScott u) ↔ IsLUB D u := by
  constructor
  · intro h
    exact ⟨fun d hd ↦ h.1 ⟨d, hd, rfl⟩, fun b hb ↦ h.2 (by rintro _ ⟨d, hd, rfl⟩; exact hb hd)⟩
  · intro h
    exact ⟨by rintro _ ⟨d, hd, rfl⟩; exact h.1 hd, fun b hb ↦ h.2 fun d hd ↦ hb ⟨d, hd, rfl⟩⟩

private lemma isLUB_ofScott_image_iff {P : Type*} [Preorder P] {D : Set (WithScott P)}
    {u : WithScott P} :
    IsLUB (WithScott.ofScott '' D) (WithScott.ofScott u) ↔ IsLUB D u := by
  constructor
  · intro h
    exact ⟨fun d hd ↦ h.1 ⟨d, hd, rfl⟩, fun b hb ↦ h.2 (by rintro _ ⟨d, hd, rfl⟩; exact hb hd)⟩
  · intro h
    exact ⟨by rintro _ ⟨d, hd, rfl⟩; exact h.1 hd, fun b hb ↦ h.2 fun d hd ↦ hb ⟨d, hd, rfl⟩⟩

private lemma isLUB_withScott_ofScott_sSup {L : Type*} [CompleteLattice L]
    (𝒟 : Set (WithScott L)) :
    IsLUB 𝒟 (WithScott.toScott (sSup (WithScott.ofScott '' 𝒟))) := by
  refine ⟨fun D hD ↦ ?_, fun B hB ↦ ?_⟩
  · exact le_sSup (α := L) ⟨D, hD, rfl⟩
  · exact sSup_le (α := L) (by rintro _ ⟨D, hD, rfl⟩; exact hB hD)

/-- A subset `s : Set (WithScott P)` is closed iff `WithScott.toScott ⁻¹' s` is lower and
closed under directed least upper bounds in `P`. -/
theorem isClosed_withScott_iff {P : Type*} [Preorder P] {s : Set (WithScott P)} :
    IsClosed s ↔
      IsLowerSet (WithScott.toScott ⁻¹' s) ∧
        ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
          ∀ ⦃u : P⦄, IsLUB D u → D ⊆ WithScott.toScott ⁻¹' s → u ∈ WithScott.toScott ⁻¹' s := by
  rw [IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  refine and_congr Iff.rfl ⟨fun h D hDne hDdir u hu hDsub ↦ ?_, fun h D hDsub hDne hDdir u hu ↦ ?_⟩
  · exact h (by rintro _ ⟨d, hd, rfl⟩; exact hDsub hd) (hDne.image WithScott.toScott)
      (directedOn_image.mpr hDdir) (isLUB_withScott_image_iff.mpr hu)
  · have hsub' : WithScott.ofScott '' D ⊆ WithScott.toScott ⁻¹' s := by
      rintro _ ⟨d, hd, rfl⟩; exact hDsub hd
    exact h (hDne.image WithScott.ofScott) (directedOn_image.mpr hDdir)
      (isLUB_ofScott_image_iff.mpr hu) hsub'

private lemma isOpen_scott_compl_iff {P : Type*} [Preorder P] {s : Set P} :
    IsOpen[scott P univ] sᶜ ↔ IsClosed (WithScott.ofScott ⁻¹' s) := by
  let _ : TopologicalSpace P := scott P univ
  change IsOpen sᶜ ↔ IsClosed (WithScott.ofScott ⁻¹' s)
  exact isOpen_compl_iff

private lemma isClosed_withScott_compl_iff {P : Type*} [Preorder P] {s : Set P} :
    IsClosed (WithScott.ofScott ⁻¹' sᶜ) ↔ IsOpen[scott P univ] s := by
  rw [← isOpen_scott_compl_iff, compl_compl]

/-- Characterization of `QuasiSober (WithScott P)` on a partial order `P`: `WithScott P` is
quasi-sober iff every irreducible closed subset admits a greatest element. -/
theorem quasiSober_withScott_iff_forall_isGreatest {P : Type*} [PartialOrder P] :
    QuasiSober (WithScott P) ↔
      ∀ F : Set (WithScott P), IsIrreducible F → IsClosed F →
        ∃ x : WithScott P, IsGreatest F x := by
  constructor
  · intro hQS F hFirr hFcl
    obtain ⟨x, hxgen⟩ := @QuasiSober.sober (WithScott P) _ hQS F hFirr hFcl
    have hcl : closure ({x} : Set (WithScott P)) = Iic x := IsScott.closure_singleton
    rw [isGenericPoint_def, hcl] at hxgen
    refine ⟨x, ?_, fun y hy ↦ ?_⟩
    · rw [← hxgen]; exact le_rfl
    · rw [← hxgen] at hy; exact hy
  · intro H
    refine ⟨fun {F} hFirr hFcl ↦ ?_⟩
    obtain ⟨x, hxF, hxtop⟩ := H F hFirr hFcl
    refine ⟨x, ?_⟩
    rw [isGenericPoint_def, IsScott.closure_singleton]
    exact Subset.antisymm ((IsScott.isLowerSet_of_isClosed hFcl).Iic_subset hxF) fun y hy ↦ hxtop hy

/-- An order isomorphism `P ≃o Q` induces a homeomorphism `WithScott P ≃ₜ WithScott Q`. -/
def withScottHomeomorphOfOrderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    WithScott P ≃ₜ WithScott Q where
  toEquiv := (WithScott.ofScott.trans e.toEquiv).trans WithScott.toScott
  continuous_toFun := by
    rw [← IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial),
      scottContinuousOn_univ]
    intro D _ _ u hu
    have hu' : IsLUB (WithScott.ofScott '' D) (WithScott.ofScott u) :=
      isLUB_ofScott_image_iff.mpr hu
    have himg : IsLUB (e '' (WithScott.ofScott '' D)) (e (WithScott.ofScott u)) :=
      ⟨by rintro _ ⟨x, hx, rfl⟩; exact e.monotone (hu'.1 hx),
       fun b hb ↦ e.le_symm_apply.mp (hu'.2 fun x hx ↦ e.le_symm_apply.mpr (hb ⟨x, hx, rfl⟩))⟩
    have hset : (((WithScott.ofScott.trans e.toEquiv).trans WithScott.toScott) :
        WithScott P → WithScott Q) '' D =
        WithScott.toScott '' (e '' (WithScott.ofScott '' D)) := by
      ext y; simp [image_image]
    change IsLUB ((((WithScott.ofScott.trans e.toEquiv).trans WithScott.toScott) :
      WithScott P → WithScott Q) '' D) (WithScott.toScott (e (WithScott.ofScott u)))
    rw [hset]
    exact isLUB_withScott_image_iff.mpr himg
  continuous_invFun := by
    rw [← IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial),
      scottContinuousOn_univ]
    intro D _ _ u hu
    have hu' : IsLUB (WithScott.ofScott '' D) (WithScott.ofScott u) :=
      isLUB_ofScott_image_iff.mpr hu
    have himg : IsLUB (e.symm '' (WithScott.ofScott '' D)) (e.symm (WithScott.ofScott u)) :=
      ⟨by rintro _ ⟨x, hx, rfl⟩; exact e.symm.monotone (hu'.1 hx),
       fun b hb ↦ e.symm.le_symm_apply.mp
         (hu'.2 fun x hx ↦ e.symm.le_symm_apply.mpr (hb ⟨x, hx, rfl⟩))⟩
    have hset : (((WithScott.ofScott.trans e.toEquiv).trans WithScott.toScott).symm :
        WithScott Q → WithScott P) '' D =
        WithScott.toScott '' (e.symm '' (WithScott.ofScott '' D)) := by
      ext y; simp [image_image]
    change IsLUB ((((WithScott.ofScott.trans e.toEquiv).trans WithScott.toScott).symm :
      WithScott Q → WithScott P) '' D) (WithScott.toScott (e.symm (WithScott.ofScott u)))
    rw [hset]
    exact isLUB_withScott_image_iff.mpr himg

/-- Sobriety of `WithScott P` is invariant under order isomorphism. -/
theorem quasiSober_withScott_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : QuasiSober (WithScott P) ↔ QuasiSober (WithScott Q) := by
  have h := withScottHomeomorphOfOrderIso e
  exact ⟨fun _ ↦ h.symm.isClosedEmbedding.quasiSober, fun _ ↦ h.isClosedEmbedding.quasiSober⟩

/-- Every Scott-open subset `V` of a directed-complete partial order `P` is a directed-complete
subposet, and joins in `V` coincide with joins in `P`. -/
theorem isDirectedComplete_subtype_of_isOpen_scott {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {V : Set P} (hV : IsOpen[scott P univ] V) :
    Order.IsDirectedComplete V where
  exists_isLUB D hDne hDdir := by
    have hVup : IsUpperSet V := (isOpen_scott_iff.mp hV).1
    have himg_ne : ((Subtype.val : V → P) '' D).Nonempty := hDne.image _
    have himg_dir : DirectedOn (· ≤ ·) ((Subtype.val : V → P) '' D) :=
      directedOn_image.mpr hDdir
    obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB himg_ne himg_dir
    obtain ⟨d₀, hd₀⟩ := hDne
    have huV : u ∈ V := hVup (hu.1 ⟨d₀, hd₀, rfl⟩) d₀.2
    refine ⟨⟨u, huV⟩, ⟨fun d hd ↦ hu.1 ⟨d, hd, rfl⟩, fun b hb ↦ hu.2 ?_⟩⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hb hd

/-- Every Scott-closed subset `U` of a directed-complete partial order `P` is a directed-complete
subposet, and joins in `U` coincide with joins in `P`. -/
theorem isDirectedComplete_subtype_of_isClosed_scott {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {U : Set P} (hU : IsClosed (WithScott.ofScott ⁻¹' U)) :
    Order.IsDirectedComplete U where
  exists_isLUB D hDne hDdir := by
    have hUdsc := (isClosed_withScott_iff.mp hU).2
    have himg_ne : ((Subtype.val : U → P) '' D).Nonempty := hDne.image _
    have himg_dir : DirectedOn (· ≤ ·) ((Subtype.val : U → P) '' D) :=
      directedOn_image.mpr hDdir
    obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB himg_ne himg_dir
    have huU : u ∈ U :=
      hUdsc himg_ne himg_dir hu (by rintro _ ⟨d, _, rfl⟩; exact d.2)
    refine ⟨⟨u, huU⟩, ⟨fun d hd ↦ hu.1 ⟨d, hd, rfl⟩, fun b hb ↦ hu.2 ?_⟩⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hb hd

/-- For a Scott-open subset `V` of a dcpo `P`, a subset `W : Set V` is Scott-open in `V` iff
`Subtype.val '' W` is Scott-open in `P`. -/
theorem isOpen_scott_subtype_iff_of_isOpen {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {V : Set P} (hV : IsOpen[scott P univ] V) (W : Set V) :
    IsOpen[scott V univ] W ↔ IsOpen[scott P univ] ((Subtype.val : V → P) '' W) := by
  have hVup : IsUpperSet V := (isOpen_scott_iff.mp hV).1
  have hVinacc := (isOpen_scott_iff.mp hV).2
  rw [isOpen_scott_iff, isOpen_scott_iff]
  constructor
  · rintro ⟨hWup, hWinacc⟩
    refine ⟨?_, ?_⟩
    · rintro _ y hxy ⟨w, hwW, rfl⟩
      have hyV : y ∈ V := hVup hxy w.2
      exact ⟨⟨y, hyV⟩, hWup hxy hwW, rfl⟩
    · intro D hDne hDdir u hu ⟨w, hwW, hwu⟩
      have huV : u ∈ V := hwu ▸ w.2
      obtain ⟨e, heD, heV⟩ := hVinacc hDne hDdir hu huV
      let D' : Set V := {v : V | v.1 ∈ D}
      have hD'ne : D'.Nonempty := ⟨⟨e, heV⟩, heD⟩
      have hD'dir : DirectedOn (· ≤ ·) D' := fun v₁ hv₁ v₂ hv₂ ↦ by
        obtain ⟨c, hcD, h₁, h₂⟩ := hDdir v₁.1 hv₁ v₂.1 hv₂
        have hcV : c ∈ V := hVup h₁ v₁.2
        exact ⟨⟨c, hcV⟩, hcD, h₁, h₂⟩
      have hD'lub : IsLUB D' ⟨u, huV⟩ := by
        refine ⟨fun v hv ↦ hu.1 hv, fun b hb ↦ hu.2 fun d hd ↦ ?_⟩
        obtain ⟨c, hcD, hdc, hec⟩ := hDdir d hd e heD
        have hcV : c ∈ V := hVup hec heV
        exact hdc.trans (hb (show (⟨c, hcV⟩ : V) ∈ D' from hcD))
      obtain ⟨d', hd'D', hd'W⟩ := hWinacc hD'ne hD'dir hD'lub (hwu ▸ hwW)
      exact ⟨d'.1, hd'D', ⟨d', hd'W, rfl⟩⟩
  · rintro ⟨himgUp, himgInacc⟩
    refine ⟨fun w₁ w₂ h₁₂ hw₁ ↦ ?_, fun D hDne hDdir u hu huW ↦ ?_⟩
    · obtain ⟨w', hw'W, hw'eq⟩ := himgUp h₁₂ ⟨w₁, hw₁, rfl⟩
      exact Subtype.ext hw'eq ▸ hw'W
    · have hu' : IsLUB ((Subtype.val : V → P) '' D) u.1 := by
        have := isDirectedComplete_subtype_of_isOpen_scott hV
        obtain ⟨v, hv⟩ := Order.IsDirectedComplete.exists_isLUB (hDne.image Subtype.val)
          (directedOn_image.mpr hDdir)
        have hvV : v ∈ V := hVup (hv.1 ⟨hDne.some, hDne.some_mem, rfl⟩) hDne.some.2
        have huv : u = ⟨v, hvV⟩ := hu.unique ⟨fun d hd ↦ hv.1 ⟨d, hd, rfl⟩,
          fun b hb ↦ hv.2 (by rintro _ ⟨d, hd, rfl⟩; exact hb hd)⟩
        simpa [huv] using hv
      obtain ⟨_, ⟨d, hdD, rfl⟩, ⟨w, hwW, hdw⟩⟩ :=
        himgInacc (hDne.image Subtype.val) (directedOn_image.mpr hDdir) hu' ⟨u, huW, rfl⟩
      exact ⟨d, hdD, Subtype.ext hdw ▸ hwW⟩

/-- For a Scott-closed subset `U` of a dcpo `P`, a subset `W : Set U` is Scott-closed in `U` iff
`Subtype.val '' W` is Scott-closed in `P`. -/
theorem isClosed_scott_subtype_iff_of_isClosed {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {U : Set P} (hU : IsClosed (WithScott.ofScott ⁻¹' U)) (W : Set U) :
    IsClosed (WithScott.ofScott ⁻¹' W) ↔
      IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : U → P) '' W)) := by
  have hUlow : IsLowerSet U := (isClosed_withScott_iff.mp hU).1
  have hUdsc := (isClosed_withScott_iff.mp hU).2
  rw [isClosed_withScott_iff, isClosed_withScott_iff]
  constructor
  · rintro ⟨hWlow, hWdsc⟩
    refine ⟨?_, ?_⟩
    · rintro _ y hyx ⟨w, hwW, rfl⟩
      exact ⟨⟨y, hUlow hyx w.2⟩, hWlow hyx hwW, rfl⟩
    · intro D hDne hDdir u hu hDsub
      have huU : u ∈ U := hUdsc hDne hDdir hu fun d hd ↦ by
        obtain ⟨w, _, rfl⟩ := hDsub hd; exact w.2
      let D' : Set U := {d : U | d.1 ∈ D}
      have hD'ne : D'.Nonempty := by
        obtain ⟨d₀, hd₀⟩ := hDne
        obtain ⟨w, _, hw⟩ := hDsub hd₀
        have hw' : w.1 = d₀ := hw
        exact ⟨⟨d₀, hw' ▸ w.2⟩, hd₀⟩
      have hD'dir : DirectedOn (· ≤ ·) D' := fun d₁ hd₁ d₂ hd₂ ↦ by
        obtain ⟨c, hcD, h₁, h₂⟩ := hDdir d₁.1 hd₁ d₂.1 hd₂
        obtain ⟨wc, _, hwc⟩ := hDsub hcD
        have hwc' : wc.1 = c := hwc
        exact ⟨⟨c, hwc' ▸ wc.2⟩, hcD, h₁, h₂⟩
      have hD'lub : IsLUB D' ⟨u, huU⟩ :=
        ⟨fun d hd ↦ hu.1 hd, fun b hb ↦ hu.2 fun d hd ↦ by
          obtain ⟨wd, _, hwd⟩ := hDsub hd
          have hwd' : wd.1 = d := hwd
          exact hb (show (⟨d, hwd' ▸ wd.2⟩ : U) ∈ D' from hd)⟩
      have hu'W : (⟨u, huU⟩ : U) ∈ W := hWdsc hD'ne hD'dir hD'lub fun d hd ↦ by
        obtain ⟨w, hwW, hwd⟩ := hDsub hd; exact Subtype.ext hwd ▸ hwW
      exact ⟨⟨u, huU⟩, hu'W, rfl⟩
  · rintro ⟨himgLow, himgDsc⟩
    refine ⟨fun w₁ w₂ h₂₁ hw₁ ↦ ?_, fun D hDne hDdir u hu hDW ↦ ?_⟩
    · obtain ⟨w', hw'W, hw'eq⟩ := himgLow h₂₁ ⟨w₁, hw₁, rfl⟩
      exact Subtype.ext hw'eq ▸ hw'W
    · have hu' : IsLUB ((Subtype.val : U → P) '' D) u.1 := by
        have := isDirectedComplete_subtype_of_isClosed_scott hU
        obtain ⟨v, hv⟩ := Order.IsDirectedComplete.exists_isLUB (hDne.image Subtype.val)
          (directedOn_image.mpr hDdir)
        have hvU : v ∈ U := hUdsc (hDne.image Subtype.val) (directedOn_image.mpr hDdir) hv
          (by rintro _ ⟨d, _, rfl⟩; exact d.2)
        have huv : u = ⟨v, hvU⟩ := hu.unique ⟨fun d hd ↦ hv.1 ⟨d, hd, rfl⟩,
          fun b hb ↦ hv.2 (by rintro _ ⟨d, hd, rfl⟩; exact hb hd)⟩
        simpa [huv] using hv
      obtain ⟨w, hwW, hwu⟩ := himgDsc (hDne.image Subtype.val) (directedOn_image.mpr hDdir) hu'
        (image_mono hDW)
      exact Subtype.ext hwu ▸ hwW

/-! ### 2. Lemma 4.1 (`scottClosed_subtype_iff_exists_inter`) -/

/-- **Lemma 4.1** (`arxiv:2609.39246`, line 364): Let `P` be a dcpo and `V ∈ σ(P)`. Then
$\Gamma V = \{C \cap V \mid C \in \Gamma P\}$. -/
theorem scottClosed_subtype_iff_exists_inter {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {V : Set P} (hV : IsOpen[scott P univ] V) (W : Set V) :
    IsClosed (WithScott.ofScott ⁻¹' W) ↔
      ∃ C : Gamma P,
        W = (Subtype.val : V → P) ⁻¹' (WithScott.toScott ⁻¹' (C : Set (WithScott P))) := by
  constructor
  · intro hWcl
    have hVWopen : IsOpen[scott V univ] Wᶜ := isOpen_scott_compl_iff.mpr hWcl
    have himgOpen : IsOpen[scott P univ] ((Subtype.val : V → P) '' Wᶜ) :=
      (isOpen_scott_subtype_iff_of_isOpen hV Wᶜ).mp hVWopen
    let C : Gamma P := ⟨WithScott.ofScott ⁻¹' ((Subtype.val : V → P) '' Wᶜ)ᶜ,
      isClosed_withScott_compl_iff.mpr himgOpen⟩
    refine ⟨C, ?_⟩
    ext ⟨x, hxV⟩
    refine ⟨fun hxW h' ↦ ?_, fun H ↦ ?_⟩
    · obtain ⟨w, hwW, hxeq⟩ := h'
      exact hwW (by convert hxW using 1; exact Subtype.ext hxeq)
    · by_contra hxW
      exact H ⟨⟨x, hxV⟩, hxW, rfl⟩
  · rintro ⟨C, rfl⟩
    rw [← isOpen_scott_compl_iff]
    change IsOpen[scott V univ]
      ((Subtype.val : V → P) ⁻¹' (WithScott.toScott ⁻¹' (C : Set (WithScott P))))ᶜ
    rw [isOpen_scott_subtype_iff_of_isOpen hV]
    have heq : (Subtype.val : V → P) ''
        ((Subtype.val : V → P) ⁻¹' (WithScott.toScott ⁻¹' (C : Set (WithScott P))))ᶜ =
        V ∩ (WithScott.toScott ⁻¹' (C : Set (WithScott P)))ᶜ := by
      ext x
      constructor
      · rintro ⟨⟨y, hyV⟩, hyC, rfl⟩
        exact ⟨hyV, hyC⟩
      · rintro ⟨hxV, hxC⟩
        exact ⟨⟨x, hxV⟩, hxC, rfl⟩
    rw [heq]
    exact @IsOpen.inter P (scott P univ) _ _ hV (isOpen_scott_compl_iff.mpr C.isClosed)

/-! ### 3. Lemma 4.2 (`quasiSober_gamma_iff_of_nonPrincipalSups_subset`) -/

section Lemma42

private def restrictGamma {U : Type*} [PartialOrder U] [Order.IsDirectedComplete U]
    {V : Set U} (hV : IsOpen[scott U univ] V) (F : Gamma U) : Gamma V :=
  ⟨WithScott.ofScott ⁻¹'
      ((Subtype.val : V → U) ⁻¹' (WithScott.toScott ⁻¹' (F : Set (WithScott U)))),
    (scottClosed_subtype_iff_exists_inter hV _).mpr ⟨F, rfl⟩⟩

private def extendGamma {U : Type*} [PartialOrder U] {V : Set U} (G : Gamma V) : Gamma U :=
  Closeds.closure (WithScott.ofScott ⁻¹'
    ((Subtype.val : V → U) '' (WithScott.toScott ⁻¹' (G : Set (WithScott V)))))

private lemma restrictGamma_monotone {U : Type*} [PartialOrder U] [Order.IsDirectedComplete U]
    {V : Set U} (hV : IsOpen[scott U univ] V) : Monotone (restrictGamma hV) :=
  fun _ _ hFG _ hv ↦ hFG hv

private lemma extendGamma_monotone {U : Type*} [PartialOrder U] {V : Set U} :
    Monotone (extendGamma (U := U) (V := V)) :=
  fun _ _ hGH ↦ Closeds.closure_le.mpr (subset_closure.trans' (preimage_mono (image_mono hGH)))

private lemma restrictGamma_extendGamma {U : Type*} [PartialOrder U] [Order.IsDirectedComplete U]
    {V : Set U} (hV : IsOpen[scott U univ] V) (G : Gamma V) :
    restrictGamma hV (extendGamma G) = G := by
  ext v
  change v ∈ restrictGamma hV (extendGamma G) ↔ v ∈ G
  simp only [restrictGamma, extendGamma, Closeds.mem_mk, Closeds.closure, mem_preimage]
  constructor
  · intro hvcl
    by_contra hvG
    have hVopen : IsOpen[scott V univ] (WithScott.toScott ⁻¹' (G : Set (WithScott V)))ᶜ :=
      isOpen_scott_compl_iff.mpr G.isClosed
    have hUopen : IsOpen (WithScott.ofScott ⁻¹'
        ((Subtype.val : V → U) '' (WithScott.toScott ⁻¹' (G : Set (WithScott V)))ᶜ)) :=
      (isOpen_scott_subtype_iff_of_isOpen hV _).mp hVopen
    have hmem : WithScott.toScott (WithScott.ofScott v).1 ∈ WithScott.ofScott ⁻¹'
        ((Subtype.val : V → U) '' (WithScott.toScott ⁻¹' (G : Set (WithScott V)))ᶜ) :=
      ⟨WithScott.ofScott v, hvG, rfl⟩
    obtain ⟨_, hU_hit, ⟨w, hwG, rfl⟩⟩ := mem_closure_iff.mp hvcl _ hUopen hmem
    rcases hU_hit with ⟨w', hw'notG, hw'eq⟩
    exact hw'notG ((Subtype.ext hw'eq : w' = w) ▸ hwG)
  · intro hvG
    exact subset_closure ⟨WithScott.ofScott v, hvG, rfl⟩

private lemma extendGamma_restrictGamma_le {U : Type*} [PartialOrder U]
    [Order.IsDirectedComplete U] {V : Set U} (hV : IsOpen[scott U univ] V) (F : Gamma U) :
    extendGamma (restrictGamma hV F) ≤ F := by
  rw [extendGamma, Closeds.closure_le]
  rintro _ ⟨v, hvF, rfl⟩
  exact hvF

private lemma restrictGamma_scottContinuous {U : Type*} [PartialOrder U]
    [Order.IsDirectedComplete U] {V : Set U} (hV : IsOpen[scott U univ] V) :
    ScottContinuous (restrictGamma hV) := by
  intro 𝒞 h𝒞ne h𝒞dir S hSlub
  have hS : S = sSup 𝒞 := hSlub.unique (isLUB_sSup 𝒞)
  subst hS
  refine ⟨fun _ ⟨C, hC, hCeq⟩ ↦ hCeq ▸ restrictGamma_monotone hV (le_sSup hC), fun B hB ↦ ?_⟩
  intro v hv
  change WithScott.toScott (WithScott.ofScott v).1 ∈ ((sSup 𝒞 : Gamma U) : Set (WithScott U)) at hv
  rw [Closeds.coe_sSup] at hv
  by_contra hvnotB
  have hVopen : IsOpen[scott V univ] (WithScott.toScott ⁻¹' (B : Set (WithScott V)))ᶜ :=
    isOpen_scott_compl_iff.mpr B.isClosed
  have hUopen : IsOpen (WithScott.ofScott ⁻¹'
      ((Subtype.val : V → U) '' (WithScott.toScott ⁻¹' (B : Set (WithScott V)))ᶜ)) :=
    (isOpen_scott_subtype_iff_of_isOpen hV _).mp hVopen
  have hmem : WithScott.toScott (WithScott.ofScott v).1 ∈ WithScott.ofScott ⁻¹'
      ((Subtype.val : V → U) '' (WithScott.toScott ⁻¹' (B : Set (WithScott V)))ᶜ) :=
    ⟨WithScott.ofScott v, hvnotB, rfl⟩
  have hcls := mem_closure_iff.mp hv _ hUopen hmem
  rcases hcls with ⟨_, ⟨w, hwnotB, hw⟩, _, ⟨C, hC𝒞, rfl⟩, hxC⟩
  have hle : restrictGamma hV C ≤ B := hB (mem_image_of_mem (restrictGamma hV) hC𝒞)
  have hweq : w.1 = _ := hw
  have hwc : WithScott.toScott w.1 ∈ (C : Set (WithScott U)) := by
    rw [hweq]
    exact hxC
  exact hwnotB (hle hwc)

private lemma extendGamma_scottContinuous {U : Type*} [PartialOrder U]
    [Order.IsDirectedComplete U] {V : Set U} (hV : IsOpen[scott U univ] V) :
    ScottContinuous (extendGamma (U := U) (V := V)) := by
  intro 𝒟 h𝒟ne h𝒟dir S hSlub
  have hS : S = sSup 𝒟 := hSlub.unique (isLUB_sSup 𝒟)
  subst hS
  refine ⟨fun _ ⟨D, hD, hDeq⟩ ↦ hDeq ▸ extendGamma_monotone (le_sSup hD), fun B hB ↦ ?_⟩
  rw [extendGamma, Closeds.closure_le]
  rintro _ ⟨v, hv, rfl⟩
  change WithScott.toScott v ∈ ((sSup 𝒟 : Gamma V) : Set (WithScott V)) at hv
  rw [Closeds.coe_sSup] at hv
  by_contra hvnotB
  have hUopen : IsOpen[scott U univ] (WithScott.toScott ⁻¹' (B : Set (WithScott U)))ᶜ :=
    isOpen_scott_compl_iff.mpr B.isClosed
  have hVopen : IsOpen (WithScott.ofScott ⁻¹' ((Subtype.val : V → U) ⁻¹'
      (WithScott.toScott ⁻¹' (B : Set (WithScott U)))ᶜ)) := by
    change IsOpen[scott V univ]
      ((Subtype.val : V → U) ⁻¹' (WithScott.toScott ⁻¹' (B : Set (WithScott U)))ᶜ)
    rw [isOpen_scott_subtype_iff_of_isOpen hV]
    have heq : (Subtype.val : V → U) ''
        ((Subtype.val : V → U) ⁻¹' (WithScott.toScott ⁻¹' (B : Set (WithScott U)))ᶜ) =
        V ∩ (WithScott.toScott ⁻¹' (B : Set (WithScott U)))ᶜ := by
      ext x
      constructor
      · rintro ⟨⟨y, hyV⟩, hyB, rfl⟩
        exact ⟨hyV, hyB⟩
      · rintro ⟨hxV, hxB⟩
        exact ⟨⟨x, hxV⟩, hxB, rfl⟩
    rw [heq]
    exact @IsOpen.inter U (scott U univ) _ _ hV hUopen
  have hcls := mem_closure_iff.mp hv _ hVopen hvnotB
  rcases hcls with ⟨w', hw'notB, _, ⟨D, hD𝒟, rfl⟩, hwD⟩
  exact hw'notB
    (hB (mem_image_of_mem extendGamma hD𝒟) (subset_closure ⟨WithScott.ofScott w', hwD, rfl⟩))

private lemma quasiSober_gamma_of_upper {U : Type*} [PartialOrder U]
    [Order.IsDirectedComplete U] {V : Set U} (hV : IsOpen[scott U univ] V)
    (hUsob : QuasiSober (WithScott (Gamma U))) : QuasiSober (WithScott (Gamma V)) := by
  rw [quasiSober_withScott_iff_forall_isGreatest] at hUsob ⊢
  intro 𝒜 h𝒜irr h𝒜cl
  have hecont : Continuous (fun G : WithScott (Gamma V) ↦
      WithScott.toScott (extendGamma (WithScott.ofScott G))) :=
    (IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial)).mp
      (scottContinuousOn_univ.mpr (extendGamma_scottContinuous hV))
  have hqcont : Continuous (fun F : WithScott (Gamma U) ↦
      WithScott.toScott (restrictGamma hV (WithScott.ofScott F))) :=
    (IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial)).mp
      (scottContinuousOn_univ.mpr (restrictGamma_scottContinuous hV))
  obtain ⟨Fstar, hFstarMem, hFstarTop⟩ :=
    hUsob (closure ((fun G ↦ WithScott.toScott (extendGamma (WithScott.ofScott G))) '' 𝒜))
      (h𝒜irr.image _ hecont.continuousOn).closure isClosed_closure
  have hsubq : closure ((fun G ↦ WithScott.toScott (extendGamma (WithScott.ofScott G))) '' 𝒜) ⊆
      (fun F ↦ WithScott.toScott (restrictGamma hV (WithScott.ofScott F))) ⁻¹' 𝒜 := by
    refine closure_minimal ?_ (h𝒜cl.preimage hqcont)
    rintro _ ⟨G, hG𝒜, rfl⟩
    simpa [restrictGamma_extendGamma] using hG𝒜
  refine ⟨WithScott.toScott (restrictGamma hV (WithScott.ofScott Fstar)), hsubq hFstarMem, ?_⟩
  intro G hG𝒜
  have hle : extendGamma (WithScott.ofScott G) ≤ WithScott.ofScott Fstar :=
    hFstarTop (subset_closure ⟨G, hG𝒜, rfl⟩)
  change WithScott.ofScott G ≤ restrictGamma hV (WithScott.ofScott Fstar)
  rw [← restrictGamma_extendGamma hV (WithScott.ofScott G)]
  exact restrictGamma_monotone hV hle

private lemma addPrincipal_scottContinuous {U : Type*} [PartialOrder U]
    (t : WithScott U) :
    Continuous (fun L : WithScott (Gamma U) ↦
      WithScott.toScott (WithScott.ofScott L ⊔ Closeds.closure {t})) := by
  rw [← IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial),
    scottContinuousOn_univ]
  intro 𝒟 h𝒟ne h𝒟dir S hSlub
  have hS : S = WithScott.toScott (sSup (WithScott.ofScott '' 𝒟)) :=
    hSlub.unique (isLUB_withScott_ofScott_sSup 𝒟)
  subst hS
  let f : WithScott (Gamma U) → WithScott (Gamma U) :=
    fun L ↦ WithScott.toScott (WithScott.ofScott L ⊔ Closeds.closure {t})
  refine ⟨?_, fun B hB ↦ ?_⟩
  · rintro _ ⟨L, hL, rfl⟩
    change WithScott.ofScott L ⊔ Closeds.closure {t} ≤
      sSup (WithScott.ofScott '' 𝒟) ⊔ Closeds.closure {t}
    exact sup_le_sup_right (le_sSup (mem_image_of_mem WithScott.ofScott hL)) _
  · change sSup (WithScott.ofScott '' 𝒟) ⊔ Closeds.closure {t} ≤ WithScott.ofScott B
    have hsup : Closeds.closure {t} ≤ WithScott.ofScott B := by
      obtain ⟨L₀, hL₀⟩ := h𝒟ne
      have hle : WithScott.ofScott L₀ ⊔ Closeds.closure {t} ≤ WithScott.ofScott B :=
        hB (mem_image_of_mem f hL₀)
      exact le_sup_right.trans hle
    refine sup_le ?_ hsup
    refine sSup_le ?_
    rintro _ ⟨L, hL𝒟, rfl⟩
    have hle : WithScott.ofScott L ⊔ Closeds.closure {t} ≤ WithScott.ofScott B :=
      hB (mem_image_of_mem f hL𝒟)
    exact le_sup_left.trans hle

end Lemma42

/-- **Lemma 4.2** (`arxiv:2609.39246`, line 370): Let `U` be a dcpo and `V ∈ σ(U)`. If
`nonPrincipalSups U ⊆ V`, then `Σ Γ U` is sober if and only if `Σ Γ V` is sober. -/
theorem quasiSober_gamma_iff_of_nonPrincipalSups_subset {U : Type*} [PartialOrder U]
    [Order.IsDirectedComplete U] {V : Set U} (hV : IsOpen[scott U univ] V)
    (hN : nonPrincipalSups U ⊆ V) :
    QuasiSober (WithScott (Gamma U)) ↔ QuasiSober (WithScott (Gamma V)) := by
  classical
  refine ⟨quasiSober_gamma_of_upper hV, fun hVsob ↦ ?_⟩
  rw [quasiSober_withScott_iff_forall_isGreatest] at hVsob ⊢
  intro ℬ hℬirr hℬcl
  have hqcont : Continuous (fun F : WithScott (Gamma U) ↦
      WithScott.toScott (restrictGamma hV (WithScott.ofScott F))) :=
    (IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial)).mp
      (scottContinuousOn_univ.mpr (restrictGamma_scottContinuous hV))
  have hecont : Continuous (fun G : WithScott (Gamma V) ↦
      WithScott.toScott (extendGamma (WithScott.ofScott G))) :=
    (IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial)).mp
      (scottContinuousOn_univ.mpr (extendGamma_scottContinuous hV))
  let Sset : Set (WithScott U) := ⋃ F ∈ ℬ, ((WithScott.ofScott F : Gamma U) : Set (WithScott U))
  have hScl : IsClosed Sset := by
    let xi : WithScott U → WithScott (Gamma U) := fun u ↦ WithScott.toScott (Closeds.closure {u})
    have hxicont : Continuous xi := by
      rw [← IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial),
        scottContinuousOn_univ]
      intro D hDne hDdir u hu
      refine ⟨?_, fun B hB ↦ ?_⟩
      · rintro _ ⟨d, hd, rfl⟩
        change Closeds.closure ({d} : Set (WithScott U)) ≤ Closeds.closure {u}
        refine Closeds.closure_le.mpr (singleton_subset_iff.mpr ?_)
        change d ∈ closure ({u} : Set (WithScott U))
        rw [IsScott.closure_singleton]
        exact hu.1 hd
      · change Closeds.closure ({u} : Set (WithScott U)) ≤ WithScott.ofScott B
        rw [Closeds.closure_le, singleton_subset_iff]
        have hBdir := (isClosed_withScott_iff.mp (WithScott.ofScott B).isClosed).2
        have hsub : WithScott.ofScott '' D ⊆
            WithScott.toScott ⁻¹' ((WithScott.ofScott B : Gamma U) : Set (WithScott U)) := by
          rintro _ ⟨d, hd, rfl⟩
          have hdB : Closeds.closure ({d} : Set (WithScott U)) ≤ WithScott.ofScott B :=
            hB (mem_image_of_mem xi hd)
          exact hdB (subset_closure (mem_singleton _))
        exact hBdir (hDne.image WithScott.ofScott) (directedOn_image.mpr hDdir)
          (isLUB_ofScott_image_iff.mpr hu) hsub
    have heq : Sset = xi ⁻¹' ℬ := by
      ext u
      simp only [Sset, mem_iUnion, exists_prop, mem_preimage, xi]
      constructor
      · rintro ⟨F, hFℬ, huF⟩
        have hle : Closeds.closure {u} ≤ WithScott.ofScott F :=
          Closeds.closure_le.mpr (singleton_subset_iff.mpr huF)
        exact (IsScott.isLowerSet_of_isClosed hℬcl) hle hFℬ
      · intro huℬ
        exact ⟨Closeds.closure {u}, huℬ, subset_closure (mem_singleton u)⟩
    rw [heq]; exact hℬcl.preimage hxicont
  let S : Gamma U := ⟨Sset, hScl⟩
  let H : Gamma V := restrictGamma hV S
  obtain ⟨Gstar, hGstarMem, hGstarTop⟩ :=
    hVsob (closure ((fun F ↦ WithScott.toScott (restrictGamma hV (WithScott.ofScott F))) '' ℬ))
      (hℬirr.image _ hqcont.continuousOn).closure isClosed_closure
  have hHG : H = WithScott.ofScott Gstar := by
    apply le_antisymm
    · intro v hxH
      obtain ⟨F, hFℬ, hxF⟩ := mem_iUnion₂.mp hxH
      have hle : restrictGamma hV (WithScott.ofScott F) ≤ WithScott.ofScott Gstar :=
        hGstarTop (subset_closure ⟨F, hFℬ, rfl⟩)
      exact hle hxF
    · have hsubH :
          closure ((fun F ↦ WithScott.toScott (restrictGamma hV (WithScott.ofScott F))) '' ℬ) ⊆
            Iic (WithScott.toScott H) := by
        refine closure_minimal ?_ isClosed_Iic
        rintro _ ⟨F, hFℬ, rfl⟩ _ hvF
        exact mem_biUnion hFℬ hvF
      exact hsubH hGstarMem
  let F₀ : Gamma U := extendGamma H
  have hF₀ℬ : WithScott.toScott F₀ ∈ ℬ := by
    have hsub :
        closure ((fun F ↦ WithScott.toScott (restrictGamma hV (WithScott.ofScott F))) '' ℬ) ⊆
          (fun G ↦ WithScott.toScott (extendGamma (WithScott.ofScott G))) ⁻¹' ℬ := by
      refine closure_minimal ?_ (hℬcl.preimage hecont)
      rintro _ ⟨F, hFℬ, rfl⟩
      exact (IsScott.isLowerSet_of_isClosed hℬcl) (extendGamma_restrictGamma_le hV _) hFℬ
    have hmem := hsub hGstarMem
    simpa [F₀, hHG] using hmem
  have hSsub_Iic : ∀ x ∈ Sset, x ∉ (F₀ : Set (WithScott U)) →
      ∀ D : Set U, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ u : U, IsLUB D u →
        D ⊆ WithScott.toScott ⁻¹' Sset → WithScott.ofScott x ≤ u → u ∈ D := by
    intro x hxS hxnotF₀ D hDne hDdir u hu hDS hxu
    by_contra hunotD
    have huN : u ∈ nonPrincipalSups U := ⟨D, hDne, hDdir, hu, hunotD⟩
    have huV : u ∈ V := hN huN
    have huS : WithScott.toScott u ∈ Sset :=
      (isClosed_withScott_iff.mp hScl).2 hDne hDdir hu hDS
    have huF₀ : WithScott.toScott u ∈ (F₀ : Set (WithScott U)) :=
      subset_closure ⟨⟨u, huV⟩, huS, rfl⟩
    exact hxnotF₀ ((IsScott.isLowerSet_of_isClosed F₀.isClosed) hxu huF₀)
  have hadd_mem : ∀ K : Gamma U, WithScott.toScott K ∈ ℬ →
      ∀ t ∈ Sset, t ∉ (F₀ : Set (WithScott U)) →
        WithScott.toScott (K ⊔ Closeds.closure {t}) ∈ ℬ := by
    intro K hKℬ t htS htnotF₀
    let Kt : Set (WithScott U) := Sset \ Ici t
    have hKtcl : IsClosed Kt := by
      rw [isClosed_withScott_iff]
      refine ⟨fun x y hyx ⟨hxS, hxnot⟩ ↦
        ⟨(IsScott.isLowerSet_of_isClosed hScl) hyx hxS, fun hty ↦ hxnot (hty.trans hyx)⟩, ?_⟩
      intro D hDne hDdir u hu hDKt
      refine ⟨(isClosed_withScott_iff.mp hScl).2 hDne hDdir hu fun d hd ↦ (hDKt hd).1, fun htu ↦ ?_⟩
      have huD : u ∈ D := hSsub_Iic t htS htnotF₀ D hDne hDdir u hu (fun d hd ↦ (hDKt hd).1) htu
      exact (hDKt huD).2 htu
    let KtClosed : Gamma U := ⟨Kt, hKtcl⟩
    let Ot : Set (WithScott (Gamma U)) := (Iic (WithScott.toScott KtClosed))ᶜ
    have hOtopen : IsOpen Ot := isClosed_Iic.isOpen_compl
    have htOt : ∀ R : WithScott (Gamma U), R ∈ ℬ →
        (R ∈ Ot ↔ t ∈ ((WithScott.ofScott R : Gamma U) : Set (WithScott U))) := by
      intro R hRℬ
      simp only [Ot, KtClosed, Kt, mem_compl_iff, mem_Iic]
      constructor
      · intro hnot
        by_contra htR
        refine hnot fun x hxR ↦ ⟨mem_biUnion hRℬ hxR, fun htx ↦ htR ?_⟩
        exact (IsScott.isLowerSet_of_isClosed (WithScott.ofScott R : Gamma U).isClosed) htx hxR
      · intro htR hsub
        exact (hsub htR).2 le_rfl
    let Rt : Set (WithScott (Gamma U)) := Ot ∩ ℬ
    have hRtne : Rt.Nonempty := by
      obtain ⟨Jt, hJtℬ, htJt⟩ := mem_iUnion₂.mp htS
      exact ⟨Jt, (htOt Jt hJtℬ).mpr htJt, hJtℬ⟩
    have hRtclosure : closure Rt = ℬ := by
      refine Subset.antisymm (closure_minimal inter_subset_right hℬcl) fun Jstar hJstarℬ ↦ ?_
      rw [mem_closure_iff]
      intro ℱ hℱopen hJstarℱ
      obtain ⟨R, hRℬ, hROt, hRℱ⟩ :=
        hℬirr.isPreirreducible Ot ℱ hOtopen hℱopen ⟨hRtne.some, hRtne.some_mem.2, hRtne.some_mem.1⟩
          ⟨Jstar, hJstarℬ, hJstarℱ⟩
      exact ⟨R, hRℱ, hROt, hRℬ⟩
    have hrcont := addPrincipal_scottContinuous t
    have hRtsub : Rt ⊆ (fun L : WithScott (Gamma U) ↦
        WithScott.toScott (WithScott.ofScott L ⊔ Closeds.closure {t})) ⁻¹' ℬ := by
      rintro R ⟨hROt, hRℬ⟩
      have htR : t ∈ ((WithScott.ofScott R : Gamma U) : Set (WithScott U)) := (htOt R hRℬ).mp hROt
      have heq : (WithScott.ofScott R : Gamma U) ⊔ Closeds.closure {t} = WithScott.ofScott R :=
        sup_eq_left.mpr (Closeds.closure_le.mpr (singleton_subset_iff.mpr htR))
      simpa [heq] using hRℬ
    have hclsub : closure Rt ⊆ (fun L : WithScott (Gamma U) ↦
        WithScott.toScott (WithScott.ofScott L ⊔ Closeds.closure {t})) ⁻¹' ℬ :=
      closure_minimal hRtsub (hℬcl.preimage hrcont)
    rw [hRtclosure] at hclsub
    exact hclsub hKℬ
  let supPts : Finset (WithScott U) → Gamma U := fun T ↦
    T.sup fun t ↦ Closeds.closure ({t} : Set (WithScott U))
  have hfin_mem : ∀ T : Finset (WithScott U),
      (T : Set (WithScott U)) ⊆ Sset \ (F₀ : Set (WithScott U)) →
      WithScott.toScott (F₀ ⊔ supPts T) ∈ ℬ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simpa [supPts] using hF₀ℬ
    | @insert a T ha ih =>
      intro hT
      have haS : a ∈ Sset := (hT (Finset.mem_insert_self a T)).1
      have hanotF₀ : a ∉ (F₀ : Set (WithScott U)) := (hT (Finset.mem_insert_self a T)).2
      have hT' : (T : Set (WithScott U)) ⊆ Sset \ (F₀ : Set (WithScott U)) :=
        fun x hx ↦ hT (Finset.mem_insert_of_mem hx)
      have hstep := hadd_mem _ (ih hT') a haS hanotF₀
      have heq : F₀ ⊔ supPts (insert a T) = (F₀ ⊔ supPts T) ⊔ Closeds.closure {a} := by
        simp only [supPts, Finset.sup_insert]
        ac_rfl
      simpa [heq] using hstep
  let 𝒬 : Set (WithScott (Gamma U)) :=
    {Q | ∃ T : Finset (WithScott U), (T : Set (WithScott U)) ⊆ Sset \ (F₀ : Set (WithScott U)) ∧
      Q = WithScott.toScott (F₀ ⊔ supPts T)}
  have h𝒬ne : 𝒬.Nonempty := ⟨WithScott.toScott F₀, ∅, by simp, by simp [supPts]⟩
  have h𝒬dir : DirectedOn (· ≤ ·) 𝒬 := by
    rintro _ ⟨T₁, hT₁, rfl⟩ _ ⟨T₂, hT₂, rfl⟩
    refine ⟨WithScott.toScott (F₀ ⊔ supPts (T₁ ∪ T₂)), ⟨T₁ ∪ T₂, ?_, rfl⟩, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · exact hT₁ hx₁
      · exact hT₂ hx₂
    · change F₀ ⊔ supPts T₁ ≤ F₀ ⊔ supPts (T₁ ∪ T₂)
      exact sup_le_sup_left (Finset.sup_mono Finset.subset_union_left) _
    · change F₀ ⊔ supPts T₂ ≤ F₀ ⊔ supPts (T₁ ∪ T₂)
      exact sup_le_sup_left (Finset.sup_mono Finset.subset_union_right) _
  have h𝒬lub : IsLUB 𝒬 (WithScott.toScott S) := by
    refine ⟨?_, fun B hB ↦ ?_⟩
    · rintro _ ⟨T, hT, rfl⟩
      refine sup_le (extendGamma_restrictGamma_le hV S) (Finset.sup_le fun t ht ↦ ?_)
      exact Closeds.closure_le.mpr (singleton_subset_iff.mpr (hT ht).1)
    · intro x hxS
      have hxS' : x ∈ Sset := hxS
      by_cases hxF₀ : x ∈ (F₀ : Set (WithScott U))
      · have hle : WithScott.toScott F₀ ≤ B := hB ⟨∅, by simp, by simp [supPts]⟩
        exact hle hxF₀
      · have hle : WithScott.toScott (F₀ ⊔ supPts {x}) ≤ B :=
          hB ⟨{x}, by simp [hxS', hxF₀], rfl⟩
        have hmem : x ∈ (F₀ ⊔ supPts {x} : Gamma U) :=
          Or.inr ((Finset.le_sup (f := fun t ↦ Closeds.closure ({t} : Set (WithScott U)))
            (Finset.mem_singleton_self x)) (subset_closure (mem_singleton x)))
        exact hle hmem
  have hSℬ : WithScott.toScott S ∈ ℬ := by
    have hℬdsc := (isClosed_withScott_iff.mp hℬcl).2
    refine hℬdsc h𝒬ne h𝒬dir h𝒬lub ?_
    rintro _ ⟨T, hT, rfl⟩
    exact hfin_mem T hT
  refine ⟨WithScott.toScott S, hSℬ, fun F hFℬ x hxF ↦ ?_⟩
  exact mem_biUnion hFℬ hxF

/-! ### 4. Lemma 4.3 (`quasiSober_gamma_inter`) -/

/-- **Lemma 4.3** (`arxiv:2609.39246`, line 442): Let `P` be a dcpo and `Q = U ∩ V` with
`U ∈ Γ P` and `V ∈ σ(P)`. If `Σ Γ P` is sober, then `Σ Γ Q` is sober. -/
theorem quasiSober_gamma_inter {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    {U V : Set P} (hU : IsClosed (WithScott.ofScott ⁻¹' U)) (hV : IsOpen[scott P univ] V)
    (hPsob : QuasiSober (WithScott (Gamma P))) :
    QuasiSober (WithScott (Gamma (U ∩ V : Set P))) := by
  have : Order.IsDirectedComplete U := isDirectedComplete_subtype_of_isClosed_scott hU
  let UClosed : Gamma P := ⟨WithScott.ofScott ⁻¹' U, hU⟩
  let inclRaw : Gamma U → Gamma P := fun G ↦
    ⟨WithScott.ofScott ⁻¹'
        ((Subtype.val : U → P) '' (WithScott.toScott ⁻¹' (G : Set (WithScott U)))),
      (isClosed_scott_subtype_iff_of_isClosed hU _).mp G.isClosed⟩
  let restRaw : Gamma P → Gamma U := fun F ↦
    ⟨WithScott.ofScott ⁻¹'
        ((Subtype.val : U → P) ⁻¹' (WithScott.toScott ⁻¹' (F : Set (WithScott P)))), by
      rw [isClosed_scott_subtype_iff_of_isClosed hU]
      have heq : WithScott.ofScott ⁻¹' ((Subtype.val : U → P) ''
          ((Subtype.val : U → P) ⁻¹' (WithScott.toScott ⁻¹' (F : Set (WithScott P))))) =
          (WithScott.ofScott ⁻¹' U) ∩ (F : Set (WithScott P)) := by
        ext x
        constructor
        · rintro ⟨⟨y, hyU⟩, hyF, hyxeq⟩
          have hyx : WithScott.toScott y = x := congrArg WithScott.toScott hyxeq
          exact ⟨hyx ▸ hyU, hyx ▸ hyF⟩
        · rintro ⟨hxU, hxF⟩
          exact ⟨⟨WithScott.ofScott x, hxU⟩, hxF, rfl⟩
      rw [heq]
      exact hU.inter F.isClosed⟩
  let inclU : WithScott (Gamma U) → WithScott (Gamma P) := fun G ↦
    WithScott.toScott (inclRaw (WithScott.ofScott G))
  let restU : WithScott (Gamma P) → WithScott (Gamma U) := fun F ↦
    WithScott.toScott (restRaw (WithScott.ofScott F))
  have hrestRaw_inclRaw : ∀ G : Gamma U, restRaw (inclRaw G) = G := by
    intro G
    ext x
    change WithScott.toScott (WithScott.ofScott x).1 ∈
      (inclRaw G : Set (WithScott P)) ↔ x ∈ (G : Set (WithScott U))
    constructor
    · rintro ⟨u, huG, humeq⟩
      have heq : u = WithScott.ofScott x := Subtype.ext humeq
      change WithScott.toScott (WithScott.ofScott x) ∈ (G : Set (WithScott U))
      rw [← heq]
      exact huG
    · intro hxG
      exact ⟨WithScott.ofScott x, hxG, rfl⟩
  have hrestU_inclU : ∀ G : WithScott (Gamma U), restU (inclU G) = G := fun G ↦
    congrArg WithScott.toScott (hrestRaw_inclRaw (WithScott.ofScott G))
  have hinclU_cont : Continuous inclU := by
    rw [← IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial),
      scottContinuousOn_univ]
    intro 𝒟 h𝒟ne h𝒟dir S hSlub
    have hS : S = WithScott.toScott (sSup (WithScott.ofScott '' 𝒟)) :=
      hSlub.unique (isLUB_withScott_ofScott_sSup 𝒟)
    subst hS
    refine ⟨?_, fun B hB ↦ ?_⟩
    · rintro _ ⟨G, hG, rfl⟩
      change inclRaw (WithScott.ofScott G) ≤ inclRaw (sSup (WithScott.ofScott '' 𝒟))
      rintro _ ⟨u, huG, rfl⟩
      have hle : WithScott.ofScott G ≤ sSup (WithScott.ofScott '' 𝒟) := le_sSup ⟨G, hG, rfl⟩
      exact ⟨u, hle huG, rfl⟩
    · change inclRaw (sSup (WithScott.ofScott '' 𝒟)) ≤ WithScott.ofScott B
      have hBrest : sSup (WithScott.ofScott '' 𝒟) ≤ restRaw (WithScott.ofScott B) := by
        refine sSup_le ?_
        rintro _ ⟨G, hG𝒟, rfl⟩
        intro x hxG
        have hle : inclRaw (WithScott.ofScott G) ≤ WithScott.ofScott B :=
          hB (mem_image_of_mem inclU hG𝒟)
        exact hle ⟨WithScott.ofScott x, hxG, rfl⟩
      rintro _ ⟨u, huS, rfl⟩
      exact hBrest huS
  have hinclU_closed : ∀ 𝒜 : Set (WithScott (Gamma U)), IsClosed 𝒜 → IsClosed (inclU '' 𝒜) := by
    intro 𝒜 h𝒜cl
    rw [isClosed_withScott_iff]
    refine ⟨?_, ?_⟩
    · rintro _ F hFle ⟨G, hG𝒜, rfl⟩
      have hFU : WithScott.ofScott F ≤ UClosed := by
        intro x hxF
        obtain ⟨u, _, hux⟩ := hFle hxF
        change x ∈ WithScott.ofScott ⁻¹' U
        have hux' : WithScott.toScott u.1 = x := hux
        exact hux' ▸ u.2
      have heq : inclU (restU F) = F := by
        apply WithScott.ofScott.injective
        ext x
        constructor
        · rintro ⟨⟨u, huU⟩, huF, hux⟩
          have hx : WithScott.toScott u = x := congrArg WithScott.toScott hux
          exact hx ▸ huF
        · intro hxF
          exact ⟨⟨WithScott.ofScott x, hFU hxF⟩, hxF, rfl⟩
      refine ⟨restU F, (IsScott.isLowerSet_of_isClosed h𝒜cl) ?_ hG𝒜, heq⟩
      change restRaw (WithScott.ofScott F) ≤ WithScott.ofScott G
      intro x hu
      obtain ⟨u, huG, humeq⟩ := hFle hu
      have heq' : u = WithScott.ofScott x := Subtype.ext humeq
      change x ∈ ((WithScott.ofScott G : Gamma U) : Set (WithScott U))
      rw [← WithScott.toScott_ofScott x, ← heq']
      exact huG
    · intro 𝒞 h𝒞ne h𝒞dir S hSlub h𝒞sub
      have hS : S = WithScott.toScott (sSup (WithScott.ofScott '' 𝒞)) :=
        hSlub.unique (isLUB_withScott_ofScott_sSup 𝒞)
      subst hS
      have himg_ne : (restU '' 𝒞).Nonempty := h𝒞ne.image restU
      have himg_dir : DirectedOn (· ≤ ·) (restU '' 𝒞) := by
        rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
        obtain ⟨F₃, hF₃, h₁, h₂⟩ := h𝒞dir F₁ hF₁ F₂ hF₂
        refine ⟨restU F₃, ⟨F₃, hF₃, rfl⟩, ?_, ?_⟩
        · change restRaw (WithScott.ofScott F₁) ≤ restRaw (WithScott.ofScott F₃)
          intro x hu; exact h₁ hu
        · change restRaw (WithScott.ofScott F₂) ≤ restRaw (WithScott.ofScott F₃)
          intro x hu; exact h₂ hu
      have hsub𝒜 : restU '' 𝒞 ⊆ 𝒜 := by
        rintro _ ⟨F, hF𝒞, rfl⟩
        obtain ⟨G, hG𝒜, rfl⟩ := h𝒞sub hF𝒞
        simpa [hrestU_inclU] using hG𝒜
      let T : WithScott (Gamma U) := WithScott.toScott (sSup (WithScott.ofScott '' (restU '' 𝒞)))
      have hTlub : IsLUB (restU '' 𝒞) T := isLUB_withScott_ofScott_sSup (restU '' 𝒞)
      have hsup𝒜 : T ∈ 𝒜 :=
        (isClosed_withScott_iff.mp h𝒜cl).2 himg_ne himg_dir hTlub hsub𝒜
      have heqC : inclU '' (restU '' 𝒞) = 𝒞 := by
        ext F
        constructor
        · rintro ⟨_, ⟨F', hF'𝒞, rfl⟩, rfl⟩
          obtain ⟨G, _, rfl⟩ := h𝒞sub hF'𝒞
          simpa [hrestU_inclU] using hF'𝒞
        · intro hF𝒞
          obtain ⟨G, hG𝒜, rfl⟩ := h𝒞sub hF𝒞
          exact ⟨G, ⟨inclU G, hF𝒞, hrestU_inclU G⟩, rfl⟩
      have hsc := (IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial)).mpr
        hinclU_cont
      have hLUB := hsc trivial himg_ne himg_dir hTlub
      rw [heqC] at hLUB
      exact ⟨T, hsup𝒜, hLUB.unique hSlub⟩
  have hUsob : QuasiSober (WithScott (Gamma U)) := by
    rw [quasiSober_withScott_iff_forall_isGreatest] at hPsob ⊢
    intro 𝒜 h𝒜irr h𝒜cl
    obtain ⟨Fstar, hFstarMem, hFstarTop⟩ :=
      hPsob (inclU '' 𝒜) (h𝒜irr.image inclU hinclU_cont.continuousOn) (hinclU_closed 𝒜 h𝒜cl)
    obtain ⟨Gstar, hGstar𝒜, rfl⟩ := hFstarMem
    refine ⟨Gstar, hGstar𝒜, fun G hG𝒜 ↦ ?_⟩
    have hle : inclRaw (WithScott.ofScott G) ≤ inclRaw (WithScott.ofScott Gstar) :=
      hFstarTop ⟨G, hG𝒜, rfl⟩
    intro x huG
    obtain ⟨u', hu'Gstar, humeq⟩ := hle ⟨WithScott.ofScott x, huG, rfl⟩
    have hu'eq : u' = WithScott.ofScott x := Subtype.ext humeq
    change x ∈ ((WithScott.ofScott Gstar : Gamma U) : Set (WithScott U))
    rw [← WithScott.toScott_ofScott x, ← hu'eq]
    exact hu'Gstar
  let W : Set U := (Subtype.val : U → P) ⁻¹' V
  have hWopen : IsOpen[scott U univ] W := by
    rw [← isClosed_withScott_compl_iff, isClosed_scott_subtype_iff_of_isClosed hU]
    have heq : WithScott.ofScott ⁻¹' ((Subtype.val : U → P) '' Wᶜ) =
        (WithScott.ofScott ⁻¹' U) ∩ (WithScott.ofScott ⁻¹' Vᶜ) := by
      ext x
      constructor
      · rintro ⟨⟨y, hyU⟩, hyV, hyx⟩
        have hyx' : WithScott.toScott y = x := congrArg WithScott.toScott hyx
        exact ⟨hyx' ▸ hyU, hyx' ▸ hyV⟩
      · rintro ⟨hxU, hxV⟩
        exact ⟨⟨WithScott.ofScott x, hxU⟩, hxV, rfl⟩
    rw [heq]
    exact hU.inter (isClosed_withScott_compl_iff.mpr hV)
  have hWsob : QuasiSober (WithScott (Gamma W)) := quasiSober_gamma_of_upper hWopen hUsob
  let e : W ≃o (U ∩ V : Set P) :=
    { toFun := fun ⟨⟨x, hxU⟩, hxV⟩ ↦ ⟨x, hxU, hxV⟩
      invFun := fun ⟨x, hxU, hxV⟩ ↦ ⟨⟨x, hxU⟩, hxV⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let hhomeo : WithScott W ≃ₜ WithScott (U ∩ V : Set P) := withScottHomeomorphOfOrderIso e
  let eGamma : Gamma W ≃o Gamma (U ∩ V : Set P) :=
    { toFun := fun G ↦
        ⟨hhomeo '' (G : Set (WithScott W)),
          hhomeo.isClosedEmbedding.isClosed_iff_image_isClosed.mp G.isClosed⟩
      invFun := fun H ↦
        ⟨hhomeo.symm '' (H : Set (WithScott (U ∩ V : Set P))),
          hhomeo.symm.isClosedEmbedding.isClosed_iff_image_isClosed.mp H.isClosed⟩
      left_inv := fun G ↦ by ext x; simp
      right_inv := fun H ↦ by ext x; simp
      map_rel_iff' := by
        intro G₁ G₂
        change (hhomeo '' (G₁ : Set (WithScott W))) ⊆ (hhomeo '' (G₂ : Set (WithScott W))) ↔
          (G₁ : Set (WithScott W)) ⊆ (G₂ : Set (WithScott W))
        exact Set.image_subset_image_iff hhomeo.injective }
  exact (quasiSober_withScott_iff_of_orderIso eGamma).mp hWsob

end Papers.arxiv_2609_39246
