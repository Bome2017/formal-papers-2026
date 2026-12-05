module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengmao He, "The product of two Scott sober complete lattices is not always Scott sober",
arXiv:2609.39246 (2026), https://arxiv.org/abs/2609.39246. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_39246.CoreTreeSetup
public import Papers.arxiv_2609_39246.CountableIdealProduct
public import Papers.arxiv_2609_39246.GammaSupportReduction

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Scott Sobriety of `Σ Γ C₀` for Core Trees in `P₁` (Lemma 4.8)

This module formalizes Lemma 4.8 of Zhengmao He, "The product of two Scott sober complete lattices
is not always Scott sober" (`arXiv:2609.39246`), proving that the Scott space `Σ Γ C₀` of the
core tree subdcpo `C₀ = coreSet k δ r₀` is sober via Claims 4–14 and the countable-ideal
sobriety criterion.

## Main declarations

- `Papers.arxiv_2609_39246.quasiSober_gamma_coreSet` (Lemma 4.8):
  `QuasiSober (WithScott (Gamma (coreSet k δ r₀)))`.

## Source correspondence

- `arXiv:2609.39246`
  `The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`:
  Section "Main Results", Lemma 4.8 (compiled lines 491–647).

## Formalization Notes

None.
-/

public section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2609_39246

section Lemma48
private lemma claim4_not_isCompactElement {W : Type*} [PartialOrder W]
    {𝒞 : Set (WithScott (Gamma W))} (h𝒞irr : IsIrreducible 𝒞) (h𝒞cl : IsClosed 𝒞)
    (h𝒞cov : ∀ w : W, ∃ C ∈ 𝒞, w ∈ gCarrier (WithScott.ofScott C))
    (h𝒞no_absorb : ∀ w : W, ∃ C ∈ 𝒞, WithScott.toScott (WithScott.ofScott C ⊔ downG w) ∉ 𝒞)
    (w₁ : W) : ¬ IsCompactElement w₁ := by
  intro hw₁
  let ℋ : Set (WithScott (Gamma W)) := {E | w₁ ∈ gCarrier (WithScott.ofScott E)}
  have hℋopen : IsOpen ℋ := by
    change IsOpen[scott (Gamma W) univ] (WithScott.toScott ⁻¹' ℋ)
    rw [isOpen_scott_iff]
    refine ⟨fun E₁ E₂ h₁₂ hE₁ ↦ h₁₂ hE₁, fun 𝒟 h𝒟ne h𝒟dir E hElub hw₁E ↦ ?_⟩
    have hE : E = WithScott.toScott (sSup (WithScott.ofScott '' 𝒟)) :=
      hElub.unique ⟨fun D hD ↦ le_sSup (α := Gamma W) ⟨D, hD, rfl⟩,
        fun B hB ↦ sSup_le (α := Gamma W) (by rintro _ ⟨D, hD, rfl⟩; exact hB hD)⟩
    subst hE
    have hIci_open : IsOpen[scott W univ] (Ici w₁) := by
      rw [isOpen_scott_iff]
      refine ⟨fun _ _ h₁₂ h₁ ↦ h₁.trans h₁₂, fun D hDne hDdir u hu hw₁u ↦ ?_⟩
      obtain ⟨d, hdD, hw₁d⟩ := hw₁ D u hDne hDdir hu hw₁u
      exact ⟨d, hdD, hw₁d⟩
    have hmem : WithScott.toScott w₁ ∈
        closure (⋃ D ∈ (WithScott.ofScott '' 𝒟), (D : Set (WithScott W))) := by
      change w₁ ∈ gCarrier (sSup (WithScott.ofScott '' 𝒟)) at hw₁E
      rwa [mem_gCarrier_sSup_iff] at hw₁E
    rcases mem_closure_iff.mp hmem (WithScott.ofScott ⁻¹' Ici w₁) hIci_open le_rfl with
      ⟨_, hwIci, hyU⟩
    rw [mem_iUnion₂] at hyU
    obtain ⟨_, ⟨D, hD𝒟, rfl⟩, hwD⟩ := hyU
    exact ⟨D, hD𝒟, gCarrier_isLowerSet (WithScott.ofScott D) hwIci hwD⟩
  obtain ⟨C₀, hC₀𝒞, hw₁C₀⟩ := h𝒞cov w₁
  have hcl : closure (𝒞 ∩ ℋ) = 𝒞 :=
    isIrreducible_closure_inter_open h𝒞irr h𝒞cl hℋopen ⟨C₀, hC₀𝒞, hw₁C₀⟩
  let fw₁ : WithScott (Gamma W) → WithScott (Gamma W) :=
    fun E ↦ WithScott.toScott (WithScott.ofScott E ⊔ downG w₁)
  have hfw₁_cont : Continuous fw₁ :=
    continuous_toScott_of_scottContinuous (addPrincipalGamma_scottContinuous w₁)
  have hsub : 𝒞 ∩ ℋ ⊆ fw₁ ⁻¹' 𝒞 := by
    rintro E ⟨hE𝒞, hw₁E⟩
    have heq : WithScott.ofScott E ⊔ downG w₁ = WithScott.ofScott E :=
      sup_eq_left.mpr (downG_le_iff.mpr hw₁E)
    change WithScott.toScott (WithScott.ofScott E ⊔ downG w₁) ∈ 𝒞
    rw [heq]
    exact hE𝒞
  have hcl_sub : closure (𝒞 ∩ ℋ) ⊆ fw₁ ⁻¹' 𝒞 := closure_minimal hsub (h𝒞cl.preimage hfw₁_cont)
  rw [hcl] at hcl_sub
  obtain ⟨C, hC𝒞, hCnot⟩ := h𝒞no_absorb w₁
  exact hCnot (hcl_sub hC𝒞)

private lemma claim5_coreTop_mem_of_coreSlice_mem {k : ℕ} {δ : Delta} {r₀ : ℕ}
    {S : Set (coreSet k δ r₀)} (hS : IsClosed (WithScott.ofScott ⁻¹' S))
    {W : Set S} (hWopen : IsOpen[scott S univ] W)
    (hno_compact : ∀ w : W, ¬ IsCompactElement w)
    {s : TreeWord} (w₂ : W) (hw₂ : w₂.1.1.1 ∈ coreSlice k δ r₀ s) :
    ∃ t : W, t.1.1.1 = coreTop k δ r₀ s := by
  have _ : Order.IsDirectedComplete S := isDirectedComplete_subtype_of_isClosed_scott hS
  have _ : Order.IsDirectedComplete W := isDirectedComplete_subtype_of_isOpen_scott hWopen
  have hnc := hno_compact w₂
  rw [IsCompactElement] at hnc
  push Not at hnc
  obtain ⟨E, u, hEne, hEdir, hu, hw₂u, hnot_le⟩ := hnc
  have hunotE : u ∉ E := fun huE ↦ hnot_le u huE hw₂u
  let E_C : Set (coreSet k δ r₀) := (fun w : W ↦ w.1.1) '' E
  have hu_S : IsLUB ((Subtype.val : W → S) '' E) u.1 :=
    (isLUB_subtype_of_isOpen_scott hWopen hEne hEdir).mp hu
  have hu_C : IsLUB E_C u.1.1 := by
    simpa [E_C, image_image] using
      (isLUB_subtype_of_isClosed_scott hS (hEne.image _) (directedOn_image.mpr hEdir)).mp hu_S
  have hunotEC : u.1.1 ∉ E_C := by
    rintro ⟨w, hwE, hweq⟩
    exact hunotE (Subtype.ext (Subtype.ext hweq) ▸ hwE)
  exact ⟨u, coreSet_isLUB_eq_coreTop_of_coreSlice_le (hEne.image _) (directedOn_image.mpr hEdir)
    hu_C hunotEC hw₂ hw₂u⟩

private lemma claim6_mem_of_sSup_coreSlice {k : ℕ} {δ : Delta} {r₀ : ℕ}
    {S : Set (coreSet k δ r₀)} (hS : IsClosed (WithScott.ofScott ⁻¹' S))
    {W : Set S} (hWopen : IsOpen[scott S univ] W)
    {𝒟 : Set (Gamma W)} (_h𝒟ne : 𝒟.Nonempty) (_h𝒟dir : DirectedOn (· ≤ ·) 𝒟)
    {s : TreeWord} (a : W) (haF : a ∈ gCarrier (sSup 𝒟)) (haslice : a.1.1.1 ∈ coreSlice k δ r₀ s)
    (hnotTop : ∀ t : W, t.1.1.1 = coreTop k δ r₀ s → t ∉ gCarrier (sSup 𝒟)) :
    ∃ G ∈ 𝒟, a ∈ gCarrier G := by
  have _ : Order.IsDirectedComplete S := isDirectedComplete_subtype_of_isClosed_scott hS
  have _ : Order.IsDirectedComplete W := isDirectedComplete_subtype_of_isOpen_scott hWopen
  let F : Gamma W := sSup 𝒟
  have hFcl : IsClosed (WithScott.ofScott ⁻¹' gCarrier F) := F.isClosed
  have _ : Order.IsDirectedComplete (gCarrier F) :=
    isDirectedComplete_subtype_of_isClosed_scott hFcl
  have ha_compact : IsCompactElement (⟨a, haF⟩ : gCarrier F) := by
    intro D v hDne hDdir hv hale
    by_cases hvD : v ∈ D
    · exact ⟨v, hvD, hale⟩
    · exfalso
      let D_C : Set (coreSet k δ r₀) := (fun x : gCarrier F ↦ x.1.1.1) '' D
      have hv_W : IsLUB ((Subtype.val : gCarrier F → W) '' D) v.1 :=
        (isLUB_subtype_of_isClosed_scott hFcl hDne hDdir).mp hv
      have hv_S : IsLUB ((fun x : gCarrier F ↦ x.1.1) '' D) v.1.1 := by
        simpa [image_image] using (isLUB_subtype_of_isOpen_scott hWopen
          (hDne.image _) (directedOn_image.mpr hDdir)).mp hv_W
      have hv_C : IsLUB D_C v.1.1.1 := by
        simpa [image_image] using (isLUB_subtype_of_isClosed_scott hS
          (hDne.image _) (directedOn_image.mpr hDdir)).mp hv_S
      have hvnotDC : v.1.1.1 ∉ D_C := by
        rintro ⟨x, hxD, hxeq⟩
        exact hvD (Subtype.ext (Subtype.ext (Subtype.ext hxeq)) ▸ hxD)
      have hvtop := coreSet_isLUB_eq_coreTop_of_coreSlice_le (hDne.image _)
        (directedOn_image.mpr hDdir) hv_C hvnotDC haslice hale
      exact hnotTop v.1 hvtop v.2
  by_contra! hall
  let K : Set W := gCarrier F \ Ici a
  have hKcl : IsClosed (WithScott.ofScott ⁻¹' K) := by
    rw [isClosed_withScott_iff]
    refine ⟨fun x y hyx ⟨hxF, hxa⟩ ↦
      ⟨gCarrier_isLowerSet F hyx hxF, fun hay ↦ hxa (hay.trans hyx)⟩, ?_⟩
    intro D hDne hDdir u hu hDK
    have huF : u ∈ gCarrier F := gCarrier_dirSupClosed F hDne hDdir hu fun d hdD ↦ (hDK hdD).1
    refine ⟨huF, fun hau ↦ ?_⟩
    let D' : Set (gCarrier F) := {x : gCarrier F | x.1 ∈ D}
    obtain ⟨d₀, hd₀⟩ := hDne
    have hD'ne : D'.Nonempty := ⟨⟨d₀, (hDK hd₀).1⟩, hd₀⟩
    have hD'dir : DirectedOn (· ≤ ·) D' := fun x₁ hx₁ x₂ hx₂ ↦ by
      obtain ⟨c, hcD, h₁, h₂⟩ := hDdir x₁.1 hx₁ x₂.1 hx₂
      exact ⟨⟨c, (hDK hcD).1⟩, hcD, h₁, h₂⟩
    have hD'lub : IsLUB D' ⟨u, huF⟩ :=
      ⟨fun x hx ↦ hu.1 hx,
        fun b hb ↦ hu.2 fun d hd ↦ hb (show (⟨d, (hDK hd).1⟩ : gCarrier F) ∈ D' from hd)⟩
    obtain ⟨x, hxD', hax⟩ := ha_compact D' ⟨u, huF⟩ hD'ne hD'dir hD'lub hau
    exact (hDK hxD').2 hax
  have hFle : F ≤ ⟨WithScott.ofScott ⁻¹' K, hKcl⟩ := by
    refine sSup_le fun G hG𝒟 x hxG ↦ ?_
    refine ⟨(le_sSup hG𝒟 : G ≤ F) hxG, fun hax ↦ hall G hG𝒟 ?_⟩
    exact gCarrier_isLowerSet G hax hxG
  exact (hFle haF).2 (le_rfl : a ≤ a)

private lemma claim7_exists_coreTop_mem {k : ℕ} {δ : Delta} {r₀ : ℕ}
    {S : Set (coreSet k δ r₀)} (hS : IsClosed (WithScott.ofScott ⁻¹' S))
    {W : Set S} (hWopen : IsOpen[scott S univ] W) [hWne : Nonempty W]
    (hno_compact : ∀ w : W, ¬ IsCompactElement w) :
    ∃ (s : TreeWord) (t : W), t.1.1.1 = coreTop k δ r₀ s := by
  have _ : Order.IsDirectedComplete S := isDirectedComplete_subtype_of_isClosed_scott hS
  have _ : Order.IsDirectedComplete W := isDirectedComplete_subtype_of_isOpen_scott hWopen
  by_contra! hnotop
  obtain ⟨w₀⟩ := hWne
  refine hno_compact w₀ fun D u hDne hDdir hu hw₀u ↦ ?_
  by_cases huD : u ∈ D
  · exact ⟨u, huD, hw₀u⟩
  · exfalso
    let D_C : Set (coreSet k δ r₀) := (fun w : W ↦ w.1.1) '' D
    have hu_S : IsLUB ((Subtype.val : W → S) '' D) u.1 :=
      (isLUB_subtype_of_isOpen_scott hWopen hDne hDdir).mp hu
    have hu_C : IsLUB D_C u.1.1 := by
      simpa [D_C, image_image] using
        (isLUB_subtype_of_isClosed_scott hS (hDne.image _) (directedOn_image.mpr hDdir)).mp hu_S
    have hunotDC : u.1.1 ∉ D_C := by
      rintro ⟨w, hwD, hweq⟩
      exact huD (Subtype.ext (Subtype.ext hweq) ▸ hwD)
    obtain ⟨s, ⟨hlub_s, _⟩, _⟩ := directedOn_no_greatest_coreSet
      (by rintro _ ⟨w, _, rfl⟩; exact w.1.1.2)
      (hDne.image (fun w : W ↦ w.1.1.1)) (directedOn_image.mpr hDdir)
      (by rintro ⟨g, ⟨w, hwD, rfl⟩, hgmax⟩
          exact huD ((hu.unique ⟨fun y hyD ↦ hgmax ⟨y, hyD, rfl⟩, fun b hb ↦ hb hwD⟩) ▸ hwD))
    have hu_C' : IsLUB ((fun w : W ↦ w.1.1.1) '' D) u.1.1.1 := by
      simpa [D_C, image_image] using
        (coreSet_isLUB_iff (hDne.image _) (directedOn_image.mpr hDdir)).mp hu_C
    exact hnotop s u (hu_C'.unique hlub_s)

private lemma claim8_disjoint_coreSlice {k : ℕ} {δ : Delta} {r₀ : ℕ}
    {S : Set (coreSet k δ r₀)} (hS : IsClosed (WithScott.ofScott ⁻¹' S))
    {W : Set S} (hWopen : IsOpen[scott S univ] W)
    {𝒞 : Set (WithScott (Gamma W))} (h𝒞irr : IsIrreducible 𝒞) (h𝒞cl : IsClosed 𝒞)
    (h𝒞no_absorb : ∀ w : W, ∃ C ∈ 𝒞, WithScott.toScott (WithScott.ofScott C ⊔ downG w) ∉ 𝒞)
    {s₀ : TreeWord} (t₀ : W) (ht₀ : t₀.1.1.1 = coreTop k δ r₀ s₀)
    {F : WithScott (Gamma W)}
    (hF𝒪 : F ∈ {G ∈ 𝒞 | WithScott.toScott (WithScott.ofScott G ⊔ downG t₀) ∉ 𝒞}) :
    ∀ w : W, w ∈ gCarrier (WithScott.ofScott F) → w.1.1.1 ∉ coreSlice k δ r₀ s₀ := by
  have _ : Order.IsDirectedComplete S := isDirectedComplete_subtype_of_isClosed_scott hS
  have _ : Order.IsDirectedComplete W := isDirectedComplete_subtype_of_isOpen_scott hWopen
  let ft₀ : WithScott (Gamma W) → WithScott (Gamma W) :=
    fun G ↦ WithScott.toScott (WithScott.ofScott G ⊔ downG t₀)
  have hft₀_cont : Continuous ft₀ :=
    continuous_toScott_of_scottContinuous (addPrincipalGamma_scottContinuous t₀)
  let 𝒪 : Set (WithScott (Gamma W)) := 𝒞 ∩ (ft₀ ⁻¹' 𝒞)ᶜ
  intro x_star hx_starF hx_starslice
  let 𝒱 : Set (WithScott (Gamma W)) := {G ∈ 𝒪 | x_star ∈ gCarrier (WithScott.ofScott G)}
  let 𝒦 : Set (WithScott (Gamma W)) := {G ∈ 𝒞 | x_star ∉ gCarrier (WithScott.ofScott G)}
  let 𝒦' : Set (WithScott (Gamma W)) := (𝒞 ∩ ft₀ ⁻¹' 𝒞) ∪ 𝒦
  have h𝒦'cl : IsClosed 𝒦' := by
    rw [isClosed_withScott_iff]
    refine ⟨?_, ?_⟩
    · rintro G₁ G₂ h₁₂ (hG₂A | ⟨hG₂𝒞, hx₂⟩)
      · exact Or.inl
          ((IsScott.isLowerSet_of_isClosed (h𝒞cl.inter (h𝒞cl.preimage hft₀_cont))) h₁₂ hG₂A)
      · exact Or.inr ⟨(IsScott.isLowerSet_of_isClosed h𝒞cl) h₁₂ hG₂𝒞, fun hx₁ ↦ hx₂ (h₁₂ hx₁)⟩
    · intro 𝒟 h𝒟ne h𝒟dir G hGlub h𝒟sub
      have hG : G = WithScott.toScott (sSup (WithScott.ofScott '' 𝒟)) :=
        hGlub.unique ⟨fun D hD ↦ le_sSup (α := Gamma W) ⟨D, hD, rfl⟩,
          fun B hB ↦ sSup_le (α := Gamma W) (by rintro _ ⟨D, hD, rfl⟩; exact hB hD)⟩
      subst hG
      have hG𝒞 : WithScott.toScott (sSup (WithScott.ofScott '' 𝒟)) ∈ 𝒞 :=
        (isClosed_withScott_iff.mp h𝒞cl).2 h𝒟ne h𝒟dir hGlub fun D hD𝒟 ↦
          (h𝒟sub hD𝒟).elim (fun h ↦ h.1) (fun h ↦ h.1)
      by_cases hallA : ∀ D ∈ 𝒟, D ∈ 𝒞 ∩ ft₀ ⁻¹' 𝒞
      · exact Or.inl ((isClosed_withScott_iff.mp (h𝒞cl.inter (h𝒞cl.preimage hft₀_cont))).2
          h𝒟ne h𝒟dir hGlub hallA)
      · push Not at hallA
        obtain ⟨D₀, hD₀𝒟, hD₀notA⟩ := hallA
        by_cases hxG : x_star ∈ gCarrier (sSup (WithScott.ofScott '' 𝒟))
        · left
          refine ⟨hG𝒞, ?_⟩
          let 𝒟' : Set (WithScott (Gamma W)) := {D ∈ 𝒟 | D₀ ≤ D}
          have h𝒟'ne : 𝒟'.Nonempty := ⟨D₀, hD₀𝒟, le_rfl⟩
          have h𝒟'dir : DirectedOn (· ≤ ·) 𝒟' := fun D₁ ⟨hD₁, h₀₁⟩ D₂ ⟨hD₂, h₀₂⟩ ↦ by
            obtain ⟨D₃, hD₃, h₁₃, h₂₃⟩ := h𝒟dir D₁ hD₁ D₂ hD₂
            exact ⟨D₃, ⟨hD₃, h₀₁.trans h₁₃⟩, h₁₃, h₂₃⟩
          have hsup_eq : sSup (WithScott.ofScott '' 𝒟') = sSup (WithScott.ofScott '' 𝒟) := by
            refine le_antisymm (sSup_le_sSup (image_mono fun _ h ↦ h.1)) (sSup_le ?_)
            rintro _ ⟨D, hD𝒟, rfl⟩
            obtain ⟨D', hD'𝒟, hDD', hD₀D'⟩ := h𝒟dir D hD𝒟 D₀ hD₀𝒟
            exact hDD'.trans (le_sSup ⟨D', ⟨hD'𝒟, hD₀D'⟩, rfl⟩)
          have hnot_in_𝒟' : ∀ H ∈ WithScott.ofScott '' 𝒟', x_star ∉ gCarrier H := by
            rintro _ ⟨D, ⟨hD𝒟, hD₀D⟩, rfl⟩ hxD
            have hDnotA : D ∉ 𝒞 ∩ ft₀ ⁻¹' 𝒞 := fun hDA ↦
              hD₀notA
                ((IsScott.isLowerSet_of_isClosed (h𝒞cl.inter (h𝒞cl.preimage hft₀_cont))) hD₀D hDA)
            rcases h𝒟sub hD𝒟 with hDA | ⟨_, hxnotD⟩
            · exact hDnotA hDA
            · exact hxnotD hxD
          have hexTop : ∃ t : W, t.1.1.1 = coreTop k δ r₀ s₀ ∧
              t ∈ gCarrier (sSup (WithScott.ofScott '' 𝒟)) := by
            by_contra! hnoTop
            have hxG' : x_star ∈ gCarrier (sSup (WithScott.ofScott '' 𝒟')) := hsup_eq ▸ hxG
            obtain ⟨H, hH𝒟', hxH⟩ := claim6_mem_of_sSup_coreSlice hS hWopen
              (h𝒟'ne.image _) (directedOn_image.mpr h𝒟'dir) x_star hxG' hx_starslice
              (fun t ht ↦ hsup_eq ▸ hnoTop t ht)
            exact hnot_in_𝒟' H hH𝒟' hxH
          obtain ⟨t, ht, htG⟩ := hexTop
          have hteq : t = t₀ := Subtype.ext (Subtype.ext (Subtype.ext (ht.trans ht₀.symm)))
          have heq : sSup (WithScott.ofScott '' 𝒟) ⊔ downG t₀ = sSup (WithScott.ofScott '' 𝒟) :=
            sup_eq_left.mpr (downG_le_iff.mpr (hteq ▸ htG))
          change WithScott.toScott (sSup (WithScott.ofScott '' 𝒟) ⊔ downG t₀) ∈ 𝒞
          rw [heq]
          exact hG𝒞
        · exact Or.inr ⟨hG𝒞, hxG⟩
  have h𝒱eq : 𝒱 = 𝒞 ∩ 𝒦'ᶜ := by
    ext G
    simp only [𝒱, 𝒪, 𝒦', 𝒦, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_union, not_or, not_and]
    constructor
    · rintro ⟨⟨hG𝒞, hGnot⟩, hxG⟩
      exact ⟨hG𝒞, fun _ ↦ hGnot, fun _ hnot ↦ hnot hxG⟩
    · rintro ⟨hG𝒞, h1, h2⟩
      refine ⟨⟨hG𝒞, h1 hG𝒞⟩, ?_⟩
      by_contra hxG
      exact h2 hG𝒞 hxG
  have hcl𝒱 : closure 𝒱 = 𝒞 := by
    rw [h𝒱eq]
    exact isIrreducible_closure_inter_open h𝒞irr h𝒞cl h𝒦'cl.isOpen_compl
      ⟨F, h𝒱eq ▸ (⟨hF𝒪, hx_starF⟩ : F ∈ 𝒱)⟩
  let fx : WithScott (Gamma W) → WithScott (Gamma W) :=
    fun G ↦ WithScott.toScott (WithScott.ofScott G ⊔ downG x_star)
  have hfx_cont : Continuous fx :=
    continuous_toScott_of_scottContinuous (addPrincipalGamma_scottContinuous x_star)
  have h𝒱sub : 𝒱 ⊆ fx ⁻¹' 𝒞 := by
    rintro G ⟨hG𝒪, hxG⟩
    have heq : WithScott.ofScott G ⊔ downG x_star = WithScott.ofScott G :=
      sup_eq_left.mpr (downG_le_iff.mpr hxG)
    change WithScott.toScott (WithScott.ofScott G ⊔ downG x_star) ∈ 𝒞
    rw [heq]
    exact hG𝒪.1
  have hcl_sub : closure 𝒱 ⊆ fx ⁻¹' 𝒞 := closure_minimal h𝒱sub (h𝒞cl.preimage hfx_cont)
  rw [hcl𝒱] at hcl_sub
  obtain ⟨C, hC𝒞, hCnot⟩ := h𝒞no_absorb x_star
  exact hCnot (hcl_sub hC𝒞)

private lemma claim9_and_claim10 {k : ℕ} {δ : Delta} {r₀ : ℕ}
    {S : Set (coreSet k δ r₀)} (hS : IsClosed (WithScott.ofScott ⁻¹' S))
    {W : Set S} (hWopen : IsOpen[scott S univ] W)
    {𝒞 : Set (WithScott (Gamma W))} (h𝒞cl : IsClosed 𝒞)
    {s₀ : TreeWord} (t₀ : W) (ht₀ : t₀.1.1.1 = coreTop k δ r₀ s₀)
    (hcl𝒪 : closure {G ∈ 𝒞 | WithScott.toScott (WithScott.ofScott G ⊔ downG t₀) ∉ 𝒞} = 𝒞)
    (hclaim8 : ∀ F ∈ {G ∈ 𝒞 | WithScott.toScott (WithScott.ofScott G ⊔ downG t₀) ∉ 𝒞},
      ∀ w : W, w ∈ gCarrier (WithScott.ofScott F) → w.1.1.1 ∉ coreSlice k δ r₀ s₀) :
    ∀ F : Gamma W, (∃ w ∈ gCarrier F, w.1.1.1 ∈ coreSlice k δ r₀ s₀) →
      WithScott.toScott F ∈ 𝒞 → WithScott.toScott (F ⊔ downG t₀) ∈ 𝒞 := by
  classical
  have _ : Order.IsDirectedComplete S := isDirectedComplete_subtype_of_isClosed_scott hS
  have _ : Order.IsDirectedComplete W := isDirectedComplete_subtype_of_isOpen_scott hWopen
  let ps : W → W := fun w ↦ if w.1.1.1 ∈ coreSlice k δ r₀ s₀ then t₀ else w
  have hps_mono : Monotone ps := by
    intro w₁ w₂ h₁₂
    dsimp only [ps]
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · rcases coreSlice_le_coreSet_cases h₁ w₂.1.1.2 h₁₂ with h₂' | hw₂top
      · exact absurd h₂' h₂
      · have heq : w₂ = t₀ := Subtype.ext (Subtype.ext (Subtype.ext (hw₂top.trans ht₀.symm)))
        rw [heq]
    · have hle' : w₁.1.1.1 ≤ t₀.1.1.1 :=
        (show w₁.1.1.1 ≤ w₂.1.1.1 from h₁₂).trans (ht₀ ▸ coreSlice_le_coreTop h₂)
      exact hle'
    · exact h₁₂
  have hps_cont : ScottContinuous ps := by
    intro D hDne hDdir u hu
    refine ⟨by rintro _ ⟨d, hdD, rfl⟩; exact hps_mono (hu.1 hdD), fun b hb ↦ ?_⟩
    by_cases huD : u ∈ D
    · exact hb ⟨u, huD, rfl⟩
    · let D_C : Set (coreSet k δ r₀) := (fun w : W ↦ w.1.1) '' D
      have hu_S : IsLUB ((Subtype.val : W → S) '' D) u.1 :=
        (isLUB_subtype_of_isOpen_scott hWopen hDne hDdir).mp hu
      have hu_C : IsLUB D_C u.1.1 := by
        simpa [D_C, image_image] using
          (isLUB_subtype_of_isClosed_scott hS (hDne.image _) (directedOn_image.mpr hDdir)).mp hu_S
      have hunotDC : u.1.1 ∉ D_C := by
        rintro ⟨w, hwD, hweq⟩
        exact huD (Subtype.ext (Subtype.ext hweq) ▸ hwD)
      obtain ⟨s', ⟨hlub_s', hcases⟩, _⟩ := directedOn_no_greatest_coreSet
        (by rintro _ ⟨w, _, rfl⟩; exact w.1.1.2)
        (hDne.image (fun w : W ↦ w.1.1.1)) (directedOn_image.mpr hDdir)
        (by rintro ⟨g, ⟨w, hwD, rfl⟩, hgmax⟩
            exact huD ((hu.unique ⟨fun y hyD ↦ hgmax ⟨y, hyD, rfl⟩, fun c hc ↦ hc hwD⟩) ▸ hwD))
      have hu_C' : IsLUB ((fun w : W ↦ w.1.1.1) '' D) u.1.1.1 := by
        simpa [D_C, image_image] using
          (coreSet_isLUB_iff (hDne.image _) (directedOn_image.mpr hDdir)).mp hu_C
      have hus' : u.1.1.1 = coreTop k δ r₀ s' := hu_C'.unique hlub_s'
      by_cases hs' : s' = s₀
      · subst hs'
        have hut₀ : u = t₀ := Subtype.ext (Subtype.ext (Subtype.ext (hus'.trans ht₀.symm)))
        have hpu : ps u = t₀ := by simp [ps, hut₀]
        rw [hpu]
        rcases hcases with hsub_slice | ⟨hsub_nat, _⟩
        · obtain ⟨d₀, hd₀D⟩ := hDne
          have hpd₀ : ps d₀ = t₀ :=
            ite_eq_left_iff.mpr fun h ↦ absurd (hsub_slice ⟨d₀, hd₀D, rfl⟩) h
          exact hpd₀ ▸ hb ⟨d₀, hd₀D, rfl⟩
        · have hub_D : ∀ d ∈ D, d ≤ b := fun d hdD ↦ by
            have hnot : d.1.1.1 ∉ coreSlice k δ r₀ s' := fun h ↦
              Set.disjoint_left.mp (coreSlice_disjoint_coreNatChain k δ r₀ s' s') h
                (hsub_nat ⟨d, hdD, rfl⟩)
            have hpd : ps d = d := ite_eq_right_iff.mpr fun h ↦ absurd h hnot
            exact hpd ▸ hb ⟨d, hdD, rfl⟩
          exact hut₀ ▸ hu.2 hub_D
      · have hunot : u.1.1.1 ∉ coreSlice k δ r₀ s₀ :=
          hus' ▸ coreTop_not_mem_coreSlice k δ r₀ s₀ s'
        have hpu : ps u = u := ite_eq_right_iff.mpr fun h ↦ absurd h hunot
        rw [hpu]
        refine hu.2 fun d hdD ↦ ?_
        have hdnot : d.1.1.1 ∉ coreSlice k δ r₀ s₀ := by
          rcases hcases with hsub_slice | ⟨hsub_nat, _⟩
          · exact Set.disjoint_left.mp (coreSlice_disjoint_of_ne hs') (hsub_slice ⟨d, hdD, rfl⟩)
          · exact fun h ↦ Set.disjoint_left.mp (coreSlice_disjoint_coreNatChain k δ r₀ s₀ s') h
              (hsub_nat ⟨d, hdD, rfl⟩)
        have hpd : ps d = d := ite_eq_right_iff.mpr fun h ↦ absurd h hdnot
        exact hpd ▸ hb ⟨d, hdD, rfl⟩
  let cs : Gamma W → Gamma W := imageClosureGamma ps
  have hcs_cont :
      Continuous (fun F : WithScott (Gamma W) ↦ WithScott.toScott (cs (WithScott.ofScott F))) :=
    continuous_toScott_of_scottContinuous (imageClosureGamma_scottContinuous hps_cont)
  have hcs_eq_of_disj :
      ∀ F : Gamma W, (∀ w ∈ gCarrier F, w.1.1.1 ∉ coreSlice k δ r₀ s₀) → cs F = F := by
    intro F hdisj
    have himg : ps '' gCarrier F = gCarrier F := by
      ext w
      constructor
      · rintro ⟨x, hxF, rfl⟩
        dsimp only [ps]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hdisj x hxF)]
        exact hxF
      · intro hwF
        refine ⟨w, hwF, ?_⟩
        dsimp only [ps]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (hdisj w hwF)
    ext x
    change x ∈ closure (WithScott.toScott '' (ps '' gCarrier F)) ↔ x ∈ (F : Set (WithScott W))
    rw [himg]
    have hset : WithScott.toScott '' gCarrier F = (F : Set (WithScott W)) := by
      ext y; exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ⟨WithScott.ofScott y, hy, rfl⟩⟩
    rw [hset, F.isClosed.closure_eq]
  have hcs_eq_of_hit : ∀ F : Gamma W, (∃ w ∈ gCarrier F, w.1.1.1 ∈ coreSlice k δ r₀ s₀) →
      cs F = F ⊔ downG t₀ := by
    intro F ⟨w_star, hw_starF, hw_starslice⟩
    apply le_antisymm
    · dsimp only [cs]
      rw [imageClosureGamma_def, Closeds.closure_le]
      rintro _ ⟨_, ⟨w, hwF, rfl⟩, rfl⟩
      dsimp only [ps]
      split_ifs
      · exact Or.inr (downG_le_iff.mp le_rfl)
      · exact Or.inl hwF
    · refine sup_le (fun x hxF ↦ ?_) (downG_le_iff.mpr ?_)
      · have hle : WithScott.ofScott x ≤ ps (WithScott.ofScott x) := by
          dsimp only [ps]
          split_ifs with h
          · change (WithScott.ofScott x).1.1.1 ≤ t₀.1.1.1
            rw [ht₀]
            exact coreSlice_le_coreTop h
          · exact le_rfl
        have hmem : WithScott.toScott (ps (WithScott.ofScott x)) ∈ gCarrier (cs F) :=
          show WithScott.toScott (ps (WithScott.ofScott x)) ∈ (cs F : Set (WithScott W)) from
            subset_closure ⟨ps (WithScott.ofScott x), ⟨WithScott.ofScott x, hxF, rfl⟩, rfl⟩
        exact gCarrier_isLowerSet (cs F) hle hmem
      · have hpt₀ : ps w_star = t₀ := ite_eq_left_iff.mpr fun h ↦ absurd hw_starslice h
        rw [← hpt₀]
        exact show WithScott.toScott (ps w_star) ∈ (cs F : Set (WithScott W)) from
          subset_closure ⟨ps w_star, ⟨w_star, hw_starF, rfl⟩, rfl⟩
  let 𝒪 : Set (WithScott (Gamma W)) :=
    {G ∈ 𝒞 | WithScott.toScott (WithScott.ofScott G ⊔ downG t₀) ∉ 𝒞}
  have h𝒪sub : 𝒪 ⊆ (fun F ↦ WithScott.toScott (cs (WithScott.ofScott F))) ⁻¹' 𝒞 := by
    intro G hG𝒪
    have heq := hcs_eq_of_disj (WithScott.ofScott G) (hclaim8 G hG𝒪)
    change WithScott.toScott (cs (WithScott.ofScott G)) ∈ 𝒞
    rw [heq]
    exact hG𝒪.1
  have h𝒞sub : 𝒞 ⊆ (fun F ↦ WithScott.toScott (cs (WithScott.ofScott F))) ⁻¹' 𝒞 := by
    calc
      𝒞 = closure 𝒪 := hcl𝒪.symm
      _ ⊆ (fun F ↦ WithScott.toScott (cs (WithScott.ofScott F))) ⁻¹' 𝒞 :=
        closure_minimal h𝒪sub (h𝒞cl.preimage hcs_cont)
  intro F hhit hF𝒞
  have hmem := h𝒞sub hF𝒞
  change WithScott.toScott (cs F) ∈ 𝒞 at hmem
  rwa [hcs_eq_of_hit F hhit] at hmem

private lemma claim11_quasiSober_gamma_dhat {k : ℕ} {δ : Delta} {r₀ : ℕ}
    {S : Set (coreSet k δ r₀)} (hS : IsClosed (WithScott.ofScott ⁻¹' S))
    {W : Set S} (hWopen : IsOpen[scott S univ] W)
    (D_hat : Set W)
    (hD_hat : D_hat =
      {w : W | (∃ s : TreeWord, w.1.1.1 = coreTop k δ r₀ s) ∨
        (∃ (s : TreeWord) (j : ℕ), w.1.1.1 = coreNode k δ r₀ s (.elem δ (.nat j)))}) :
    ∃ inst : Order.IsDirectedComplete D_hat,
      have _ : Order.IsDirectedComplete D_hat := inst
      QuasiSober (WithScott (Gamma D_hat)) ∧
      ∀ {E : Set D_hat}, E.Nonempty → DirectedOn (· ≤ ·) E → ∀ {u : D_hat},
        IsLUB E u ↔ IsLUB ((Subtype.val : D_hat → W) '' E) u.1 := by
  have _ : Order.IsDirectedComplete S := isDirectedComplete_subtype_of_isClosed_scott hS
  have _ : Order.IsDirectedComplete W := isDirectedComplete_subtype_of_isOpen_scott hWopen
  have hD_hat_lub : ∀ {E : Set D_hat}, E.Nonempty → DirectedOn (· ≤ ·) E →
      ∃ u : D_hat, IsLUB E u ∧ IsLUB ((Subtype.val : D_hat → W) '' E) u.1 := by
    intro E hEne hEdir
    by_cases hg : ∃ g, IsGreatest E g
    · obtain ⟨g, hgt⟩ := hg
      exact ⟨g, hgt.isLUB,
        ⟨by rintro _ ⟨x, hxE, rfl⟩; exact hgt.2 hxE, fun b hb ↦ hb ⟨g, hgt.1, rfl⟩⟩⟩
    · let E_W : Set W := (Subtype.val : D_hat → W) '' E
      obtain ⟨u_W, hu_W⟩ :=
        Order.IsDirectedComplete.exists_isLUB (hEne.image Subtype.val) (directedOn_image.mpr hEdir)
      have hunotEW : u_W ∉ E_W := by
        rintro ⟨g, hgE, hgeq⟩
        exact hg ⟨g, hgE, fun x hxE ↦ (hgeq ▸ hu_W.1 ⟨x, hxE, rfl⟩ : x.1 ≤ g.1)⟩
      let E_C : Set (coreSet k δ r₀) := (fun x : D_hat ↦ x.1.1.1) '' E
      have hu_S : IsLUB ((Subtype.val : W → S) '' E_W) u_W.1 :=
        (isLUB_subtype_of_isOpen_scott hWopen (hEne.image _) (directedOn_image.mpr hEdir)).mp hu_W
      have hu_C : IsLUB E_C u_W.1.1 := by
        simpa [E_C, E_W, image_image] using
          (isLUB_subtype_of_isClosed_scott hS ((hEne.image _).image _)
            (directedOn_image.mpr (directedOn_image.mpr hEdir))).mp hu_S
      have hunotEC : u_W.1.1 ∉ E_C := by
        rintro ⟨x, hxE, hxeq⟩
        exact hunotEW ⟨x, hxE, Subtype.ext (Subtype.ext hxeq)⟩
      obtain ⟨s, ⟨hlub_s, _⟩, _⟩ := directedOn_no_greatest_coreSet
        (by rintro _ ⟨x, _, rfl⟩; exact x.1.1.1.2)
        (hEne.image (fun x : D_hat ↦ x.1.1.1.1)) (directedOn_image.mpr hEdir)
        (by rintro ⟨g, ⟨x, hxE, rfl⟩, hgmax⟩
            exact hunotEW ⟨x, hxE, (hu_W.unique
              ⟨fun y hyEW ↦ by
                rcases hyEW with ⟨z, hzE, rfl⟩
                exact hgmax ⟨z, hzE, rfl⟩,
               fun b hb ↦ hb ⟨x, hxE, rfl⟩⟩).symm⟩)
      have hu_C' : IsLUB ((fun x : D_hat ↦ x.1.1.1.1) '' E) u_W.1.1.1 := by
        simpa [E_C, image_image] using
          (coreSet_isLUB_iff (hEne.image _) (directedOn_image.mpr hEdir)).mp hu_C
      have hus : u_W.1.1.1 = coreTop k δ r₀ s := hu_C'.unique hlub_s
      have hu_mem : u_W ∈ D_hat := hD_hat ▸ Or.inl ⟨s, hus⟩
      exact ⟨⟨u_W, hu_mem⟩,
        ⟨fun x hxE ↦ hu_W.1 ⟨x, hxE, rfl⟩,
          fun b hb ↦ hu_W.2 (by rintro _ ⟨x, hxE, rfl⟩; exact hb hxE)⟩,
        hu_W⟩
  let instDC : Order.IsDirectedComplete D_hat := ⟨fun _ hEne hEdir ↦
    let ⟨u, hu, _⟩ := hD_hat_lub hEne hEdir; ⟨u, hu⟩⟩
  have h_lub_iff : ∀ {E : Set D_hat}, E.Nonempty → DirectedOn (· ≤ ·) E → ∀ {u : D_hat},
      IsLUB E u ↔ IsLUB ((Subtype.val : D_hat → W) '' E) u.1 := by
    intro E hEne hEdir u
    obtain ⟨v, hv, hvW⟩ := hD_hat_lub hEne hEdir
    exact ⟨fun hu ↦ hu.unique hv ▸ hvW,
      fun huW ↦ ⟨fun x hxE ↦ huW.1 ⟨x, hxE, rfl⟩,
        fun b hb ↦ huW.2 (by rintro _ ⟨x, hxE, rfl⟩; exact hb hxE)⟩⟩
  have _ : Countable (coreSet k δ r₀) := countable_coreSet k δ r₀
  have _ : Countable D_hat :=
    Function.Injective.countable (f := fun x : D_hat ↦ x.1.1.1) fun x y h ↦
      Subtype.ext (Subtype.ext (Subtype.ext h))
  let natIdeal : TreeWord → Set D_hat :=
    fun s ↦ {x : D_hat | ∃ j : ℕ, x.1.1.1.1 = coreNode k δ r₀ s (.elem δ (.nat j))}
  have hNPI_sub : {I : Set D_hat | NonPrincipalIdeal I} ⊆ range natIdeal := by
    intro I hI
    simp only [mem_ofPred_eq, nonPrincipalIdeal_iff] at hI
    obtain ⟨hIne, hIlow, hIdir, hInog⟩ := hI
    have hInog_C : ¬ ∃ g : DcpoP1, IsGreatest ((fun x : D_hat ↦ x.1.1.1.1) '' I) g := by
      rintro ⟨g, ⟨x, hxI, rfl⟩, hgmax⟩
      exact hInog ⟨x, hxI, fun y hyI ↦ hgmax ⟨y, hyI, rfl⟩⟩
    obtain ⟨s, ⟨_, hcases⟩, _⟩ := directedOn_no_greatest_coreSet
      (by rintro _ ⟨x, _, rfl⟩; exact x.1.1.1.2)
      (hIne.image (fun x : D_hat ↦ x.1.1.1.1)) (directedOn_image.mpr hIdir) hInog_C
    rcases hcases with hsub_slice | ⟨hsub_nat, hinf⟩
    · exfalso
      obtain ⟨x₀, hx₀I⟩ := hIne
      have hx₀slice := hsub_slice ⟨x₀, hx₀I, rfl⟩
      have hx₀dhat : x₀.1 ∈
          {w : W | (∃ s : TreeWord, w.1.1.1 = coreTop k δ r₀ s) ∨
            (∃ (s : TreeWord) (j : ℕ), w.1.1.1 = coreNode k δ r₀ s (.elem δ (.nat j)))} :=
        hD_hat ▸ x₀.2
      simp only [mem_ofPred_eq] at hx₀dhat
      rcases hx₀dhat with ⟨s', htop⟩ | ⟨s', j, hnat⟩
      · exact coreTop_not_mem_coreSlice k δ r₀ s s' (htop ▸ hx₀slice)
      · exact Set.disjoint_left.mp (coreSlice_disjoint_coreNatChain k δ r₀ s s') hx₀slice ⟨j, hnat⟩
    · refine ⟨s, Subset.antisymm ?_ (fun x hxI ↦ hsub_nat ⟨x, hxI, rfl⟩)⟩
      rintro x ⟨j, hxj⟩
      let I_C : Set DcpoP1 := (fun x : D_hat ↦ x.1.1.1.1) '' I
      have hex_gt : ∃ m : ℕ, coreNode k δ r₀ s (.elem δ (.nat m)) ∈ I_C ∧ j < m := by
        by_contra! hall
        exact hinf ((finite_le_nat j).subset fun m hm ↦ hall m hm)
      obtain ⟨m, ⟨y, hyI, hym⟩, hjm⟩ := hex_gt
      have hxy : x ≤ y := by
        change x.1.1.1.1 ≤ y.1.1.1.1
        dsimp only at hym
        rw [hxj, hym, coreNode_def, coreNode_def, DcpoP1.base_le_base_iff]
        exact BaseB.le_of_val_le ((BaseL.elem_le_elem_iff δ δ (.nat j) (.nat m)).mpr ⟨rfl, hjm.le⟩)
      exact hIlow hxy hyI
  have hNPI_cnt : {I : Set D_hat | NonPrincipalIdeal I}.Countable :=
    (countable_range natIdeal).mono hNPI_sub
  exact ⟨instDC,
    @quasiSober_gamma_of_countable_nonPrincipalIdeals D_hat _ _ hNPI_cnt, h_lub_iff⟩

private lemma claim12_and_claim13 {k : ℕ} {δ : Delta} {r₀ : ℕ}
    {S : Set (coreSet k δ r₀)} (hS : IsClosed (WithScott.ofScott ⁻¹' S))
    {W : Set S} (hWopen : IsOpen[scott S univ] W)
    (hno_compact : ∀ w : W, ¬ IsCompactElement w)
    {𝒞 : Set (WithScott (Gamma W))} (h𝒞cl : IsClosed 𝒞)
    (hclaim10 : ∀ {s₀ : TreeWord} (t₀ : W), t₀.1.1.1 = coreTop k δ r₀ s₀ →
      ∀ F : Gamma W, (∃ w ∈ gCarrier F, w.1.1.1 ∈ coreSlice k δ r₀ s₀) →
        WithScott.toScott F ∈ 𝒞 → WithScott.toScott (F ⊔ downG t₀) ∈ 𝒞)
    (D_hat : Set W)
    (hD_hat : D_hat =
      {w : W | (∃ s : TreeWord, w.1.1.1 = coreTop k δ r₀ s) ∨
        (∃ (s : TreeWord) (j : ℕ), w.1.1.1 = coreNode k δ r₀ s (.elem δ (.nat j)))})
    (instDC : Order.IsDirectedComplete D_hat)
    (h_lub_iff : ∀ {E : Set D_hat}, E.Nonempty → DirectedOn (· ≤ ·) E → ∀ {u : D_hat},
      IsLUB E u ↔ IsLUB ((Subtype.val : D_hat → W) '' E) u.1) :
    have _ : Order.IsDirectedComplete D_hat := instDC
    ∃ (q : Gamma W → Gamma D_hat) (e : Gamma D_hat → Gamma W),
      ScottContinuous q ∧ ScottContinuous e ∧
      (∀ H : Gamma D_hat, q (e H) = H) ∧
      (∀ F : Gamma W, F ≤ e (q F)) ∧
      (∀ C ∈ 𝒞, WithScott.toScott (e (q (WithScott.ofScott C))) ∈ 𝒞) := by
  classical
  have _ : Order.IsDirectedComplete S := isDirectedComplete_subtype_of_isClosed_scott hS
  have _ : Order.IsDirectedComplete W := isDirectedComplete_subtype_of_isOpen_scott hWopen
  have _ : Order.IsDirectedComplete D_hat := instDC
  let ρ : W → D_hat := fun w ↦
    if h : ∃ u : TreeWord, w.1.1.1 ∈ coreSlice k δ r₀ u then
      ⟨(claim5_coreTop_mem_of_coreSlice_mem hS hWopen hno_compact w h.choose_spec).choose,
        hD_hat ▸ Or.inl ⟨h.choose,
          (claim5_coreTop_mem_of_coreSlice_mem hS hWopen hno_compact w h.choose_spec).choose_spec⟩⟩
    else
      ⟨w, hD_hat ▸ (coreSet_partition k δ r₀ w.1.1.2).resolve_left h⟩
  let i_hat : D_hat → W := Subtype.val
  have hρ_slice : ∀ {w : W} {u : TreeWord}, w.1.1.1 ∈ coreSlice k δ r₀ u →
      (ρ w).1.1.1.1 = coreTop k δ r₀ u := by
    intro w u hwu
    have hex : ∃ u', w.1.1.1 ∈ coreSlice k δ r₀ u' := ⟨u, hwu⟩
    have heq_u : hex.choose = u := by
      by_contra hne
      exact Set.disjoint_left.mp (coreSlice_disjoint_of_ne hne) hex.choose_spec hwu
    dsimp only [ρ]
    split_ifs
    have hspec :=
      (claim5_coreTop_mem_of_coreSlice_mem hS hWopen hno_compact w hex.choose_spec).choose_spec
    exact hspec.trans (by rw [heq_u])
  have hρ_dhat : ∀ d : D_hat, ρ (i_hat d) = d := by
    intro d
    have hnot : ¬ ∃ u : TreeWord, (i_hat d).1.1.1 ∈ coreSlice k δ r₀ u := by
      rintro ⟨u, hu⟩
      have hddhat : d.1 ∈
          {w : W | (∃ s : TreeWord, w.1.1.1 = coreTop k δ r₀ s) ∨
            (∃ (s : TreeWord) (j : ℕ), w.1.1.1 = coreNode k δ r₀ s (.elem δ (.nat j)))} :=
        hD_hat ▸ d.2
      simp only [mem_ofPred_eq] at hddhat
      rcases hddhat with ⟨s, htop⟩ | ⟨s, j, hnat⟩
      · exact coreTop_not_mem_coreSlice k δ r₀ u s (htop ▸ hu)
      · exact Set.disjoint_left.mp (coreSlice_disjoint_coreNatChain k δ r₀ u s) hu ⟨j, hnat⟩
    apply Subtype.ext
    dsimp only [ρ]
    split_ifs
    rfl
  have hle_ρ : ∀ w : W, w ≤ i_hat (ρ w) := by
    intro w
    by_cases h : ∃ u : TreeWord, w.1.1.1 ∈ coreSlice k δ r₀ u
    · obtain ⟨u, hwu⟩ := h
      have htop := hρ_slice hwu
      change w.1.1.1 ≤ (ρ w).1.1.1.1
      rw [htop]
      exact coreSlice_le_coreTop hwu
    · have heq : i_hat (ρ w) = w := by
        dsimp only [ρ, i_hat]
        split_ifs
        rfl
      rw [heq]
  have hρ_mono : Monotone ρ := by
    intro w₁ w₂ h₁₂
    by_cases h₁ : ∃ u₁ : TreeWord, w₁.1.1.1 ∈ coreSlice k δ r₀ u₁
    · obtain ⟨u₁, hwu₁⟩ := h₁
      have hρ₁ : (ρ w₁).1.1.1.1 = coreTop k δ r₀ u₁ := hρ_slice hwu₁
      rcases coreSlice_le_coreSet_cases hwu₁ w₂.1.1.2 h₁₂ with hwu₂ | hw₂top
      · have hρ₂ : (ρ w₂).1.1.1.1 = coreTop k δ r₀ u₁ := hρ_slice hwu₂
        have heq : ρ w₁ = ρ w₂ :=
          Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext (hρ₁.trans hρ₂.symm))))
        rw [heq]
      · have hw₂_dhat : w₂ ∈ D_hat := hD_hat ▸ Or.inl ⟨u₁, hw₂top⟩
        have hρ₂ : i_hat (ρ w₂) = w₂ := congrArg i_hat (hρ_dhat ⟨w₂, hw₂_dhat⟩)
        have heq : ρ w₁ = ρ w₂ := Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext
          (hρ₁.trans (hw₂top.symm.trans (congrArg (fun x : W ↦ x.1.1.1) hρ₂.symm))))))
        rw [heq]
    · have hρ₁ : i_hat (ρ w₁) = w₁ := by
        dsimp only [ρ, i_hat]
        split_ifs
        rfl
      change i_hat (ρ w₁) ≤ i_hat (ρ w₂)
      rw [hρ₁]
      exact h₁₂.trans (hle_ρ w₂)
  have hρ_cont : ScottContinuous ρ := by
    intro D hDne hDdir v hv
    refine ⟨by rintro _ ⟨d, hdD, rfl⟩; exact hρ_mono (hv.1 hdD), fun b hb ↦ ?_⟩
    by_cases hvD : v ∈ D
    · exact hb ⟨v, hvD, rfl⟩
    · let D_C : Set (coreSet k δ r₀) := (fun w : W ↦ w.1.1) '' D
      have hv_S : IsLUB ((Subtype.val : W → S) '' D) v.1 :=
        (isLUB_subtype_of_isOpen_scott hWopen hDne hDdir).mp hv
      have hv_C : IsLUB D_C v.1.1 := by
        simpa [D_C, image_image] using
          (isLUB_subtype_of_isClosed_scott hS (hDne.image _) (directedOn_image.mpr hDdir)).mp hv_S
      have hvnotDC : v.1.1 ∉ D_C := by
        rintro ⟨w, hwD, hweq⟩
        exact hvD (Subtype.ext (Subtype.ext hweq) ▸ hwD)
      obtain ⟨u, ⟨hlub_u, hcases⟩, _⟩ := directedOn_no_greatest_coreSet
        (by rintro _ ⟨w, _, rfl⟩; exact w.1.1.2)
        (hDne.image (fun w : W ↦ w.1.1.1)) (directedOn_image.mpr hDdir)
        (by rintro ⟨g, ⟨w, hwD, rfl⟩, hgmax⟩
            exact hvD ((hv.unique ⟨fun y hyD ↦ hgmax ⟨y, hyD, rfl⟩, fun c hc ↦ hc hwD⟩) ▸ hwD))
      have hv_C' : IsLUB ((fun w : W ↦ w.1.1.1) '' D) v.1.1.1 := by
        simpa [D_C, image_image] using
          (coreSet_isLUB_iff (hDne.image _) (directedOn_image.mpr hDdir)).mp hv_C
      have hvu : v.1.1.1 = coreTop k δ r₀ u := hv_C'.unique hlub_u
      have hv_dhat : v ∈ D_hat := hD_hat ▸ Or.inl ⟨u, hvu⟩
      have hρv : ρ v = ⟨v, hv_dhat⟩ := hρ_dhat ⟨v, hv_dhat⟩
      rcases hcases with hsub_slice | ⟨hsub_nat, _⟩
      · obtain ⟨d₀, hd₀D⟩ := hDne
        have hρd₀ : (ρ d₀).1.1.1.1 = coreTop k δ r₀ u := hρ_slice (hsub_slice ⟨d₀, hd₀D, rfl⟩)
        have heq : ρ v = ρ d₀ := Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext
          ((congrArg (fun x : D_hat ↦ x.1.1.1.1) hρv).trans (hvu.trans hρd₀.symm)))))
        rw [heq]
        exact hb ⟨d₀, hd₀D, rfl⟩
      · let E : Set D_hat := ρ '' D
        have hEne : E.Nonempty := hDne.image ρ
        have hEdir : DirectedOn (· ≤ ·) E := by
          rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
          obtain ⟨d₃, hd₃, h₁, h₂⟩ := hDdir d₁ hd₁ d₂ hd₂
          exact ⟨ρ d₃, ⟨d₃, hd₃, rfl⟩, hρ_mono h₁, hρ_mono h₂⟩
        have himgE : i_hat '' E = D := by
          ext w
          constructor
          · rintro ⟨_, ⟨d, hdD, rfl⟩, rfl⟩
            obtain ⟨j, hj⟩ := hsub_nat ⟨d, hdD, rfl⟩
            have hd_dhat : d ∈ D_hat := hD_hat ▸ Or.inr ⟨u, j, hj⟩
            have hρd : i_hat (ρ d) = d := congrArg i_hat (hρ_dhat ⟨d, hd_dhat⟩)
            rwa [hρd]
          · intro hwD
            obtain ⟨j, hj⟩ := hsub_nat ⟨w, hwD, rfl⟩
            have hw_dhat : w ∈ D_hat := hD_hat ▸ Or.inr ⟨u, j, hj⟩
            exact ⟨ρ w, ⟨w, hwD, rfl⟩, congrArg i_hat (hρ_dhat ⟨w, hw_dhat⟩)⟩
        have hElub : IsLUB E (ρ v) := by
          rw [h_lub_iff hEne hEdir, himgE]
          have hρv_val : (ρ v).1 = v := congrArg i_hat hρv
          rw [hρv_val]
          exact hv
        exact hElub.2 hb
  have hi_cont : ScottContinuous i_hat := by
    intro E hEne hEdir u hu
    exact (h_lub_iff hEne hEdir).mp hu
  let q : Gamma W → Gamma D_hat := imageClosureGamma ρ
  let e : Gamma D_hat → Gamma W := imageClosureGamma i_hat
  have hqe : ∀ H : Gamma D_hat, q (e H) = H := by
    intro H
    apply le_antisymm
    · dsimp only [q]
      rw [imageClosureGamma_def, Closeds.closure_le]
      rintro _ ⟨_, ⟨w, hwEH, rfl⟩, rfl⟩
      have hpreCl : IsClosed (WithScott.ofScott ⁻¹' (ρ ⁻¹' gCarrier H)) := by
        have hcont := continuous_toScott_of_scottContinuous hρ_cont
        have heq : WithScott.ofScott ⁻¹' (ρ ⁻¹' gCarrier H) =
            (fun z : WithScott W ↦ WithScott.toScott (ρ (WithScott.ofScott z))) ⁻¹'
              (H : Set (WithScott D_hat)) := by
          ext z; rfl
        rw [heq]
        exact H.isClosed.preimage hcont
      have hsub : gCarrier (e H) ⊆ ρ ⁻¹' gCarrier H := by
        change WithScott.toScott ⁻¹' (closure (WithScott.toScott '' (i_hat '' gCarrier H))) ⊆
          ρ ⁻¹' gCarrier H
        intro z hz
        have hmem : WithScott.toScott z ∈ WithScott.ofScott ⁻¹' (ρ ⁻¹' gCarrier H) := by
          refine closure_minimal ?_ hpreCl hz
          rintro _ ⟨_, ⟨d, hdH, rfl⟩, rfl⟩
          change ρ (i_hat d) ∈ gCarrier H
          rwa [hρ_dhat d]
        exact hmem
      exact hsub hwEH
    · intro d hdH
      have hid : WithScott.toScott (i_hat (WithScott.ofScott d)) ∈ gCarrier (e H) :=
        subset_closure ⟨i_hat (WithScott.ofScott d), ⟨WithScott.ofScott d, hdH, rfl⟩, rfl⟩
      have hρid : WithScott.toScott (ρ (i_hat (WithScott.ofScott d))) ∈ gCarrier (q (e H)) :=
        subset_closure
          ⟨ρ (i_hat (WithScott.ofScott d)), ⟨i_hat (WithScott.ofScott d), hid, rfl⟩, rfl⟩
      rwa [hρ_dhat (WithScott.ofScott d), WithScott.toScott_ofScott] at hρid
  have hid_le_eq : ∀ F : Gamma W, F ≤ e (q F) := by
    intro F w hwF
    have hρw : WithScott.toScott (ρ (WithScott.ofScott w)) ∈ gCarrier (q F) :=
      subset_closure ⟨ρ (WithScott.ofScott w), ⟨WithScott.ofScott w, hwF, rfl⟩, rfl⟩
    have hiρw : WithScott.toScott (i_hat (ρ (WithScott.ofScott w))) ∈ gCarrier (e (q F)) :=
      subset_closure ⟨i_hat (ρ (WithScott.ofScott w)), ⟨ρ (WithScott.ofScott w), hρw, rfl⟩, rfl⟩
    exact gCarrier_isLowerSet (e (q F)) (hle_ρ (WithScott.ofScott w)) hiρw
  refine ⟨q, e, imageClosureGamma_scottContinuous hρ_cont,
    imageClosureGamma_scottContinuous hi_cont, hqe, hid_le_eq, ?_⟩
  intro C hC𝒞
  let L : Gamma W := WithScott.ofScott C
  let SL : Set TreeWord := {s : TreeWord | ∃ w ∈ gCarrier L, w.1.1.1 ∈ coreSlice k δ r₀ s}
  let ts : ∀ {s : TreeWord}, s ∈ SL → W := fun hs ↦
    (claim5_coreTop_mem_of_coreSlice_mem hS hWopen hno_compact hs.choose hs.choose_spec.2).choose
  have hts_spec : ∀ {s : TreeWord} (hs : s ∈ SL), (ts hs).1.1.1 = coreTop k δ r₀ s := fun hs ↦
    (claim5_coreTop_mem_of_coreSlice_mem hS hWopen hno_compact
      hs.choose hs.choose_spec.2).choose_spec
  let LE : Finset TreeWord → Gamma W := fun E ↦
    L ⊔ E.sup fun s ↦ if hs : s ∈ SL then downG (ts hs) else ⊥
  have hLE_mem : ∀ E : Finset TreeWord, (E : Set TreeWord) ⊆ SL → WithScott.toScott (LE E) ∈ 𝒞 := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro _
      have heq : LE ∅ = L := by simp [LE]
      rw [heq]
      exact hC𝒞
    | @insert s E hs_not ih =>
      intro hESL
      have hsSL : s ∈ SL := hESL (Finset.mem_insert_self s E)
      have hE'SL : (E : Set TreeWord) ⊆ SL := fun x hx ↦ hESL (Finset.mem_insert_of_mem hx)
      have hstep := hclaim10 (ts hsSL) (hts_spec hsSL) (LE E)
        ⟨hsSL.choose, Or.inl hsSL.choose_spec.1, hsSL.choose_spec.2⟩ (ih hE'SL)
      have heq : LE (insert s E) = LE E ⊔ downG (ts hsSL) := by
        dsimp only [LE]
        rw [Finset.sup_insert]
        split_ifs
        ac_rfl
      rw [heq]
      exact hstep
  let 𝒮 : Set (WithScott (Gamma W)) :=
    {G | ∃ E : Finset TreeWord, (E : Set TreeWord) ⊆ SL ∧ G = WithScott.toScott (LE E)}
  have h𝒮ne : 𝒮.Nonempty := ⟨WithScott.toScott (LE ∅), ∅, by simp, rfl⟩
  have h𝒮dir : DirectedOn (· ≤ ·) 𝒮 := by
    rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩
    refine ⟨WithScott.toScott (LE (E₁ ∪ E₂)), ⟨E₁ ∪ E₂, ?_, rfl⟩, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · exact hE₁ hx₁
      · exact hE₂ hx₂
    · change LE E₁ ≤ LE (E₁ ∪ E₂)
      exact sup_le_sup_left (Finset.sup_mono Finset.subset_union_left) _
    · change LE E₂ ≤ LE (E₁ ∪ E₂)
      exact sup_le_sup_left (Finset.sup_mono Finset.subset_union_right) _
  let M : Gamma W := Closeds.closure (WithScott.toScott '' (i_hat '' (ρ '' gCarrier L)))
  have h𝒮lub : IsLUB 𝒮 (WithScott.toScott M) := by
    refine ⟨?_, fun B hB ↦ ?_⟩
    · rintro _ ⟨E, hESL, rfl⟩
      change LE E ≤ M
      refine sup_le ?_ (Finset.sup_le fun s hsE ↦ ?_)
      · intro w hwL
        have hmem : WithScott.toScott (i_hat (ρ (WithScott.ofScott w))) ∈ gCarrier M :=
          show WithScott.toScott (i_hat (ρ (WithScott.ofScott w))) ∈ (M : Set (WithScott W)) from
            subset_closure ⟨i_hat (ρ (WithScott.ofScott w)),
              ⟨ρ (WithScott.ofScott w), ⟨WithScott.ofScott w, hwL, rfl⟩, rfl⟩, rfl⟩
        exact gCarrier_isLowerSet M (hle_ρ (WithScott.ofScott w)) hmem
      · by_cases hsSL : s ∈ SL
        · have ⟨w, hwL, hws⟩ := hsSL
          split_ifs
          rw [downG_le_iff]
          have hρw : i_hat (ρ w) = ts hsSL :=
            Subtype.ext (Subtype.ext (Subtype.ext ((hρ_slice hws).trans (hts_spec hsSL).symm)))
          rw [← hρw]
          exact show WithScott.toScott (i_hat (ρ w)) ∈ (M : Set (WithScott W)) from
            subset_closure ⟨i_hat (ρ w), ⟨ρ w, ⟨w, hwL, rfl⟩, rfl⟩, rfl⟩
        · split_ifs
          exact bot_le
    · have hML : L ≤ WithScott.ofScott B := by
        have h0 : LE ∅ ≤ WithScott.ofScott B := hB ⟨∅, by simp, rfl⟩
        simpa [LE] using h0
      change M ≤ WithScott.ofScott B
      rw [Closeds.closure_le]
      rintro _ ⟨_, ⟨_, ⟨w, hwL, rfl⟩, rfl⟩, rfl⟩
      by_cases hslice : ∃ u : TreeWord, w.1.1.1 ∈ coreSlice k δ r₀ u
      · obtain ⟨u, hwu⟩ := hslice
        have huSL : u ∈ SL := ⟨w, hwL, hwu⟩
        have hleB : LE {u} ≤ WithScott.ofScott B := hB ⟨{u}, by simp [huSL], rfl⟩
        have hρw : i_hat (ρ w) = ts huSL :=
          Subtype.ext (Subtype.ext (Subtype.ext ((hρ_slice hwu).trans (hts_spec huSL).symm)))
        have hmem : WithScott.toScott (ts huSL) ∈ gCarrier (LE {u}) := by
          change WithScott.toScott (ts huSL) ∈
            (L ⊔ ({u} : Finset TreeWord).sup
              (fun s ↦ if hs : s ∈ SL then downG (ts hs) else ⊥) : Gamma W)
          refine Or.inr ?_
          have h1 : (if hs : u ∈ SL then downG (ts hs) else (⊥ : Gamma W)) ≤
              ({u} : Finset TreeWord).sup
                (fun s ↦ if hs : s ∈ SL then downG (ts hs) else ⊥) :=
            Finset.le_sup (f := fun s ↦ if hs : s ∈ SL then downG (ts hs) else ⊥)
              (Finset.mem_singleton_self u)
          split_ifs at h1
          exact h1 (downG_le_iff.mp le_rfl)
        rw [hρw]
        exact hleB hmem
      · have hρw : i_hat (ρ w) = w := by
          dsimp only [ρ, i_hat]
          split_ifs
          rfl
        rw [hρw]
        exact hML hwL
  have hM_eq : M = e (q L) := by
    apply le_antisymm
    · rw [Closeds.closure_le]
      rintro _ ⟨_, ⟨d, ⟨w, hwL, rfl⟩, rfl⟩, rfl⟩
      have hρw_mem : WithScott.toScott (ρ w) ∈ (q L : Set (WithScott D_hat)) :=
        subset_closure ⟨ρ w, ⟨w, hwL, rfl⟩, rfl⟩
      exact show WithScott.toScott (i_hat (ρ w)) ∈ (e (q L) : Set (WithScott W)) from
        subset_closure ⟨i_hat (ρ w), ⟨ρ w, hρw_mem, rfl⟩, rfl⟩
    · dsimp only [e]
      rw [imageClosureGamma_def, Closeds.closure_le]
      rintro _ ⟨_, ⟨d, hdqL, rfl⟩, rfl⟩
      have hpreCl : IsClosed (WithScott.ofScott ⁻¹' (i_hat ⁻¹' gCarrier M)) := by
        have hcont := continuous_toScott_of_scottContinuous hi_cont
        have heq : WithScott.ofScott ⁻¹' (i_hat ⁻¹' gCarrier M) =
            (fun z : WithScott D_hat ↦ WithScott.toScott (i_hat (WithScott.ofScott z))) ⁻¹'
              (M : Set (WithScott W)) := by
          ext z; rfl
        rw [heq]
        exact M.isClosed.preimage hcont
      have hsub : gCarrier (q L) ⊆ i_hat ⁻¹' gCarrier M := by
        intro z hz
        have hmem : WithScott.toScott z ∈ WithScott.ofScott ⁻¹' (i_hat ⁻¹' gCarrier M) := by
          refine closure_minimal ?_ hpreCl hz
          rintro _ ⟨_, ⟨w, hwL, rfl⟩, rfl⟩
          exact show WithScott.toScott (i_hat (ρ w)) ∈ (M : Set (WithScott W)) from
            subset_closure ⟨i_hat (ρ w), ⟨ρ w, ⟨w, hwL, rfl⟩, rfl⟩, rfl⟩
        exact hmem
      exact hsub hdqL
  have hM𝒞 : WithScott.toScott M ∈ 𝒞 :=
    (isClosed_withScott_iff.mp h𝒞cl).2 h𝒮ne h𝒮dir h𝒮lub
      (by rintro _ ⟨E, hESL, rfl⟩; exact hLE_mem E hESL)
  change WithScott.toScott (e (q L)) ∈ 𝒞
  rwa [← hM_eq]

/-- **Lemma 4.8** (`arxiv:2609.39246`, line 491): For every `k : ℕ`, `δ : Delta`, and `r₀ : ℕ`,
the Scott space `Σ Γ C₀` of the core tree subdcpo `C₀ = coreSet k δ r₀` is sober. -/
theorem quasiSober_gamma_coreSet (k : ℕ) (δ : Delta) (r₀ : ℕ) :
    QuasiSober (WithScott (Gamma (coreSet k δ r₀))) := by
  rw [quasiSober_withScott_iff_forall_isGreatest]
  intro 𝒜 h𝒜irr h𝒜cl
  obtain ⟨S, hS, 𝒜S, h𝒜S_irr, h𝒜S_cl, h𝒜S_cov, h𝒜S_lift⟩ :=
    reduce_to_union_support h𝒜irr h𝒜cl
  have _ : Order.IsDirectedComplete S := isDirectedComplete_subtype_of_isClosed_scott hS
  obtain ⟨hJcl, hJjoin, hJmem⟩ := claim1_ideal_join h𝒜S_irr h𝒜S_cl
  let J : Set S :=
    {x : S | ∀ F ∈ 𝒜S, WithScott.toScott (WithScott.ofScott F ⊔ downG x) ∈ 𝒜S}
  let W : Set S := Jᶜ
  have hWopen : IsOpen[scott S univ] W := isOpen_scott_compl_of_isClosed hJcl
  have _ : Order.IsDirectedComplete W := isDirectedComplete_subtype_of_isOpen_scott hWopen
  let 𝒞 : Set (WithScott (Gamma W)) :=
    (fun F : WithScott (Gamma S) ↦
      WithScott.toScott (openRestGamma hWopen (WithScott.ofScott F))) '' 𝒜S
  obtain ⟨h𝒞irr, h𝒞cl, h𝒞cov, h𝒞no_absorb, h𝒞top_lift⟩ :=
    claim2_and_claim3 h𝒜S_irr h𝒜S_cl h𝒜S_cov hJcl hJjoin rfl
  by_cases hWempty : IsEmpty W
  · have hJuniv : (WithScott.ofScott ⁻¹' J : Set (WithScott S)) = univ := by
      ext x
      simp only [mem_preimage, mem_univ, iff_true]
      by_contra hxJ
      exact hWempty.false ⟨WithScott.ofScott x, hxJ⟩
    have htop𝒜S : WithScott.toScott (⊤ : Gamma S) ∈ 𝒜S := by
      have heq : (⟨WithScott.ofScott ⁻¹' J, hJcl⟩ : Gamma S) = ⊤ :=
        Closeds.ext hJuniv
      rwa [heq] at hJmem
    exact h𝒜S_lift (WithScott.toScott (⊤ : Gamma S))
      ⟨htop𝒜S, fun F _ ↦ (le_top : WithScott.ofScott F ≤ (⊤ : Gamma S))⟩
  · have _ : Nonempty W := not_isEmpty_iff.mp hWempty
    have hno_compact : ∀ w : W, ¬ IsCompactElement w :=
      claim4_not_isCompactElement h𝒞irr h𝒞cl h𝒞cov h𝒞no_absorb
    have hclaim10 : ∀ {s₁ : TreeWord} (t₁ : W), t₁.1.1.1 = coreTop k δ r₀ s₁ →
        ∀ F : Gamma W, (∃ w ∈ gCarrier F, w.1.1.1 ∈ coreSlice k δ r₀ s₁) →
          WithScott.toScott F ∈ 𝒞 → WithScott.toScott (F ⊔ downG t₁) ∈ 𝒞 := by
      intro s₁ t₁ ht₁
      let ft₁ : WithScott (Gamma W) → WithScott (Gamma W) :=
        fun G ↦ WithScott.toScott (WithScott.ofScott G ⊔ downG t₁)
      have hft₁_cont : Continuous ft₁ :=
        continuous_toScott_of_scottContinuous (addPrincipalGamma_scottContinuous t₁)
      obtain ⟨C₁, hC₁𝒞, hC₁not⟩ := h𝒞no_absorb t₁
      have hcl𝒪₁ : closure {G ∈ 𝒞 | ft₁ G ∉ 𝒞} = 𝒞 :=
        isIrreducible_closure_inter_open h𝒞irr h𝒞cl (h𝒞cl.preimage hft₁_cont).isOpen_compl
          ⟨C₁, hC₁𝒞, hC₁not⟩
      have hclaim8₁ : ∀ F ∈ {G ∈ 𝒞 | ft₁ G ∉ 𝒞}, ∀ w : W, w ∈ gCarrier (WithScott.ofScott F) →
          w.1.1.1 ∉ coreSlice k δ r₀ s₁ :=
        fun F hF𝒪₁ ↦ claim8_disjoint_coreSlice hS hWopen h𝒞irr h𝒞cl h𝒞no_absorb t₁ ht₁ hF𝒪₁
      exact claim9_and_claim10 hS hWopen h𝒞cl t₁ ht₁ hcl𝒪₁ hclaim8₁
    let D_hat : Set W :=
      {w : W | (∃ s : TreeWord, w.1.1.1 = coreTop k δ r₀ s) ∨
        (∃ (s : TreeWord) (j : ℕ), w.1.1.1 = coreNode k δ r₀ s (.elem δ (.nat j)))}
    obtain ⟨instDC, hQS_Dhat, h_lub_iff⟩ := claim11_quasiSober_gamma_dhat hS hWopen D_hat rfl
    have _ : Order.IsDirectedComplete D_hat := instDC
    obtain ⟨q, e, hq_cont, he_cont, hqe, hid_le_eq, hclaim13⟩ :=
      claim12_and_claim13 hS hWopen hno_compact h𝒞cl hclaim10 D_hat rfl instDC h_lub_iff
    let qD : WithScott (Gamma W) → WithScott (Gamma D_hat) :=
      fun C ↦ WithScott.toScott (q (WithScott.ofScott C))
    let eD : WithScott (Gamma D_hat) → WithScott (Gamma W) :=
      fun H ↦ WithScott.toScott (e (WithScott.ofScott H))
    have hqD_cont : Continuous qD := continuous_toScott_of_scottContinuous hq_cont
    have heD_cont : Continuous eD := continuous_toScott_of_scottContinuous he_cont
    let 𝒞D : Set (WithScott (Gamma D_hat)) := closure (qD '' 𝒞)
    have h𝒞D_irr : IsIrreducible 𝒞D := (h𝒞irr.image qD hqD_cont.continuousOn).closure
    have h𝒞D_sub : 𝒞D ⊆ eD ⁻¹' 𝒞 := by
      refine closure_minimal ?_ (h𝒞cl.preimage heD_cont)
      rintro _ ⟨C, hC𝒞, rfl⟩
      exact hclaim13 C hC𝒞
    obtain ⟨X, hX𝒞D, hXmax⟩ :=
      (quasiSober_withScott_iff_forall_isGreatest.mp hQS_Dhat) 𝒞D h𝒞D_irr isClosed_closure
    have heX_mem : eD X ∈ 𝒞 := h𝒞D_sub hX𝒞D
    have heX_top : ∀ C ∈ 𝒞, C ≤ eD X := by
      intro C hC𝒞
      have hqCX : qD C ≤ X := hXmax (subset_closure ⟨C, hC𝒞, rfl⟩)
      exact (hid_le_eq (WithScott.ofScott C)).trans (he_cont.monotone hqCX)
    have heX_eq_top : WithScott.ofScott (eD X) = (⊤ : Gamma W) := by
      apply le_antisymm le_top
      intro w _
      obtain ⟨C, hC𝒞, hwC⟩ := h𝒞cov (WithScott.ofScott w)
      exact heX_top C hC𝒞 hwC
    have htop𝒞 : WithScott.toScott (⊤ : Gamma W) ∈ 𝒞 := by
      rwa [← heX_eq_top, WithScott.toScott_ofScott]
    have htop𝒜S : WithScott.toScott (⊤ : Gamma S) ∈ 𝒜S := h𝒞top_lift htop𝒞
    exact h𝒜S_lift (WithScott.toScott (⊤ : Gamma S))
      ⟨htop𝒜S, fun F _ ↦ (le_top : WithScott.ofScott F ≤ (⊤ : Gamma S))⟩
end Lemma48

end Papers.arxiv_2609_39246
