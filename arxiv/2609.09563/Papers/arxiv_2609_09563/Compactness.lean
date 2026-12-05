module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirin Alimirzaei, Dave Witte Morris,
   "Isomorphisms of abelian Cayley graphs with their natural edge-colouring", arXiv:2609.09563v1,
   https://arxiv.org/abs/2609.09563v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09563.Defs

import PaperLib.Logic.ProofTheory.HilbertCompleteness
import Mathlib.Data.Set.Finite.Lattice

/-!
# Propositional Compactness Reductions for Abelian Cayley Graph Isomorphisms

This module formalizes the propositional-compactness reductions used to pass from finitely
generated connected abelian Cayley graphs to arbitrary connected abelian Cayley graphs:

* **Compactness engine**: encodes a colour-preserving automorphism $\psi$ fixing $0$ of
  $\mathrm{Cay}(G_1; S_1)$ such that $\varphi \circ \psi$ is additive and $P(g, \psi(g))$ holds
  for a pointwise admissibility predicate $P$, via propositional variables over $G_1 \times G_1$ and
  the compactness theorem (`PropForm.isConsistent_iff_isSatisfiable` and
  `PropForm.hilbertProves_iff_exists_finset_subset`).
* **Finite-to-arbitrary chromatic isomorphism reduction**:
  `SimpleGraph.exists_isColourPreservingAut_addEquiv_of_finite_imp` reduces the decomposition of
  chromatic isomorphisms into a colour-preserving automorphism and a group isomorphism to the
  finite generating-set case.
* **Finite-to-arbitrary order-2 displacement reduction**:
  `SimpleGraph.colourPreservingAut_orderTwo_of_finite` reduces the affine-times-order-2
  decomposition of colour-preserving automorphisms to the finite generating-set case.

## Main declarations

* `SimpleGraph.exists_isColourPreservingAut_addEquiv_of_finite_imp`
* `SimpleGraph.colourPreservingAut_orderTwo_of_finite`

## Source correspondence

Corresponds to Section 2 (`\label{ChromIsoFG}`) and the compactness step for Remarks 3.2(2)
following `\label{ChromIso}` in Section 3 of Shirin Alimirzaei and Dave Witte Morris,
*Isomorphisms of abelian Cayley graphs with their natural edge-colouring* (`arXiv:2609.09563`).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_09563

open SimpleGraph

section CompactnessEngine

universe u₁ u₂

private def fixZeroFormula (G₁ : Type u₁) [Zero G₁] : PropForm (G₁ × G₁) :=
  PropForm.var (0, 0)

private def funInjFormula {G₁ : Type u₁} (g y z : G₁) : PropForm (G₁ × G₁) :=
  ((PropForm.var (g, y)).imp (PropForm.var (g, z)).neg).and
    ((PropForm.var (y, g)).imp (PropForm.var (z, g)).neg)

private def fwdStepFormula {G₁ : Type u₁} [Add G₁] [Sub G₁] (g h s : G₁) :
    PropForm (G₁ × G₁) :=
  (PropForm.var (g, h)).imp
    ((PropForm.var (g + s, h + s)).or (PropForm.var (g + s, h - s)))

private def bwdStepFormula {G₁ : Type u₁} [Add G₁] [Sub G₁] (g h s : G₁) :
    PropForm (G₁ × G₁) :=
  (PropForm.var (g, h)).imp
    ((PropForm.var (g + s, h + s)).or (PropForm.var (g - s, h + s)))

private def homFormula {G₁ : Type u₁} {G₂ : Type u₂} [Add G₁] [Add G₂]
    (φ : G₁ ≃ G₂) (g₁ h₁ : G₁) (g₂ h₂ : G₂) : PropForm (G₁ × G₁) :=
  ((PropForm.var (g₁, φ.symm g₂)).and (PropForm.var (h₁, φ.symm h₂))).imp
    (PropForm.var (g₁ + h₁, φ.symm (g₂ + h₂)))

private def predNegFormula {G₁ : Type u₁} (g h : G₁) : PropForm (G₁ × G₁) :=
  (PropForm.var (g, h)).neg

private def compactnessTheory {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    (S₁ : Set G₁) (φ : G₁ ≃ G₂) (P : G₁ → G₁ → Prop) : Set (PropForm (G₁ × G₁)) :=
  {χ | χ = fixZeroFormula G₁ ∨
    (∃ g y z : G₁, y ≠ z ∧ χ = funInjFormula g y z) ∨
    (∃ g h : G₁, ∃ s ∈ S₁, χ = fwdStepFormula g h s) ∨
    (∃ g h : G₁, ∃ s ∈ S₁, χ = bwdStepFormula g h s) ∨
    (∃ (g₁ h₁ : G₁) (g₂ h₂ : G₂), χ = homFormula φ g₁ h₁ g₂ h₂) ∨
    (∃ g h : G₁, ¬ P g h ∧ χ = predNegFormula g h)}

private lemma chromIso_neg_apply {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    {s : G₁} (hs : s ∈ S₁) : φ (-s) = -φ s := by
  rcases isChromaticIso_iff.mp hφ with ⟨π, hπ_neg, hπ⟩
  have hs' : -s ∈ S₁ := (neg_eq_self_iff_forall_neg_mem.mp hS₁) s hs
  have h1 : φ s = (π ⟨s, hs⟩).1 ∨ φ s = -(π ⟨s, hs⟩).1 := by
    simpa [hφ0, sub_eq_add_neg] using hπ 0 ⟨s, hs⟩
  have h2 : φ (-s) = -(π ⟨s, hs⟩).1 ∨ φ (-s) = (π ⟨s, hs⟩).1 := by
    have hstep := hπ (-s) ⟨s, hs⟩
    rw [neg_add_cancel, hφ0] at hstep
    rcases hstep with h | h
    · exact Or.inl (eq_neg_of_add_eq_zero_left h.symm)
    · exact Or.inr (eq_of_sub_eq_zero h.symm)
  by_cases hss : -s = s
  · have hsub : (⟨-s, hs'⟩ : S₁) = ⟨s, hs⟩ := Subtype.ext hss
    have hpi := hπ_neg ⟨s, hs⟩ hs'
    rw [hsub] at hpi
    rcases h1 with h1a | h1a
    · rw [hss, h1a]; exact hpi
    · rw [hss, h1a, neg_neg]; exact hpi.symm
  · have hne : φ (-s) ≠ φ s := fun heq ↦ hss (φ.injective heq)
    rcases h1 with h1a | h1a <;> rcases h2 with h2a | h2a
    · rw [h1a, h2a]
    · exact absurd (h2a.trans h1a.symm) hne
    · exact absurd (h2a.trans h1a.symm) hne
    · rw [h1a, h2a, neg_neg]

private lemma chromIso_step_mem_eq {G₁ : Type u₁} {G₂ : Type u₂}
    [AddCommGroup G₁] [AddCommGroup G₂] {S₁ : Set G₁} {S₂ : Set G₂}
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    (g : G₁) {s : G₁} (hs : s ∈ S₁) :
    φ (g + s) = φ g + φ s ∨ φ (g + s) = φ g - φ s := by
  rcases isChromaticIso_iff.mp hφ with ⟨π, _, hπ⟩
  have h0 : φ s = (π ⟨s, hs⟩).1 ∨ φ s = -(π ⟨s, hs⟩).1 := by
    simpa [hφ0, sub_eq_add_neg] using hπ 0 ⟨s, hs⟩
  have hg := hπ g ⟨s, hs⟩
  rcases h0 with h0a | h0a <;> rcases hg with hga | hga
  · exact Or.inl (by rw [hga, h0a])
  · exact Or.inr (by rw [hga, h0a])
  · exact Or.inr (by rw [hga, h0a, sub_neg_eq_add])
  · exact Or.inl (by rw [hga, h0a, sub_eq_add_neg])

private lemma chromIso_mem_target {G₁ : Type u₁} {G₂ : Type u₂}
    [AddCommGroup G₁] [AddCommGroup G₂] {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₂ : -S₂ = S₂) {φ : addCayley S₁ ≃g addCayley S₂}
    (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0) {s : G₁} (hs : s ∈ S₁) :
    φ s ∈ S₂ := by
  rcases isChromaticIso_iff.mp hφ with ⟨π, _, hπ⟩
  have h0 : φ s = (π ⟨s, hs⟩).1 ∨ φ s = -(π ⟨s, hs⟩).1 := by
    simpa [hφ0, sub_eq_add_neg] using hπ 0 ⟨s, hs⟩
  rcases h0 with h | h
  · exact h ▸ (π ⟨s, hs⟩).2
  · exact h ▸ (neg_eq_self_iff_forall_neg_mem.mp hS₂) _ (π ⟨s, hs⟩).2

private lemma colourPreservingAut_of_satisfiesTheory
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (hc₁ : (addCayley S₁).Connected) (hc₂ : (addCayley S₂).Connected)
    (φ : addCayley S₁ ≃g addCayley S₂) (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    {P : G₁ → G₁ → Prop} {v : G₁ × G₁ → Bool}
    (hv : PropForm.SatisfiesTheory v (compactnessTheory S₁ φ.toEquiv P)) :
    ∃ (ψ : addCayley S₁ ≃g addCayley S₁) (τ : G₁ ≃+ G₂),
      IsColourPreservingAut S₁ ψ ∧ ψ 0 = 0 ∧
      (∀ x : G₁, P x (ψ x)) ∧ (∀ x : G₁, φ (ψ x) = τ x) := by
  rw [PropForm.satisfiesTheory_iff] at hv
  have hv0 : v (0, 0) = true := by
    have hmem : fixZeroFormula G₁ ∈ compactnessTheory S₁ φ.toEquiv P := Or.inl rfl
    simpa [fixZeroFormula] using hv _ hmem
  have hv_fun : ∀ {g y z : G₁}, v (g, y) = true → v (g, z) = true → y = z := by
    intro g y z hy hz
    by_contra hne
    have hmem : funInjFormula g y z ∈ compactnessTheory S₁ φ.toEquiv P :=
      Or.inr (Or.inl ⟨g, y, z, hne, rfl⟩)
    have hev := hv _ hmem
    simp [funInjFormula, hy, hz] at hev
  have hv_inj : ∀ {g y z : G₁}, v (y, g) = true → v (z, g) = true → y = z := by
    intro g y z hy hz
    by_contra hne
    have hmem : funInjFormula g y z ∈ compactnessTheory S₁ φ.toEquiv P :=
      Or.inr (Or.inl ⟨g, y, z, hne, rfl⟩)
    have hev := hv _ hmem
    simp [funInjFormula, hy, hz] at hev
  have hv_fwd : ∀ {g h s : G₁}, s ∈ S₁ → v (g, h) = true →
      v (g + s, h + s) = true ∨ v (g + s, h - s) = true := by
    intro g h s hs hgh
    have hmem : fwdStepFormula g h s ∈ compactnessTheory S₁ φ.toEquiv P :=
      Or.inr (Or.inr (Or.inl ⟨g, h, s, hs, rfl⟩))
    have hev := hv _ hmem
    simpa [fwdStepFormula, hgh] using hev
  have hv_bwd : ∀ {g h s : G₁}, s ∈ S₁ → v (g, h) = true →
      v (g + s, h + s) = true ∨ v (g - s, h + s) = true := by
    intro g h s hs hgh
    have hmem : bwdStepFormula g h s ∈ compactnessTheory S₁ φ.toEquiv P :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨g, h, s, hs, rfl⟩)))
    have hev := hv _ hmem
    simpa [bwdStepFormula, hgh] using hev
  have hv_hom : ∀ (g₁ h₁ : G₁) (g₂ h₂ : G₂),
      v (g₁, φ.toEquiv.symm g₂) = true → v (h₁, φ.toEquiv.symm h₂) = true →
      v (g₁ + h₁, φ.toEquiv.symm (g₂ + h₂)) = true := by
    intro g₁ h₁ g₂ h₂ h1 h2
    have hmem : homFormula φ.toEquiv g₁ h₁ g₂ h₂ ∈ compactnessTheory S₁ φ.toEquiv P :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g₁, h₁, g₂, h₂, rfl⟩))))
    have hev := hv _ hmem
    simpa [homFormula, h1, h2] using hev
  have hv_pred : ∀ {g h : G₁}, v (g, h) = true → P g h := by
    intro g h hgh
    by_contra hnot
    have hmem : predNegFormula g h ∈ compactnessTheory S₁ φ.toEquiv P :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨g, h, hnot, rfl⟩))))
    have hev := hv _ hmem
    simp [predNegFormula, hgh] at hev
  have h_tot : ∀ g : G₁, ∃ h : G₁, v (g, h) = true := by
    intro g
    by_contra hno
    obtain ⟨a, s, hs, ⟨h, hah⟩, hnot⟩ := exists_and_not_add_of_connected hS₁ hc₁
      (P := fun x ↦ ∃ h : G₁, v (x, h) = true) ⟨0, hv0⟩ hno
    rcases hv_fwd hs hah with h1 | h1
    · exact hnot ⟨h + s, h1⟩
    · exact hnot ⟨h - s, h1⟩
  have h_surj : ∀ h : G₁, ∃ g : G₁, v (g, h) = true := by
    intro h
    by_contra hno
    have hφ_symm : IsChromaticIso S₂ S₁ φ.symm := hφ.symm hS₁
    have hφ_symm0 : φ.symm 0 = 0 := by
      apply φ.injective; rw [φ.apply_symm_apply, hφ0]
    have hQ0 : ∃ g : G₁, v (g, φ.symm 0) = true := ⟨0, by rw [hφ_symm0]; exact hv0⟩
    have hnh : ¬ ∃ g : G₁, v (g, φ.symm (φ h)) = true := by
      simpa [φ.symm_apply_apply] using hno
    obtain ⟨z, t, ht, ⟨g, hgz⟩, hnot⟩ := exists_and_not_add_of_connected hS₂ hc₂
      (P := fun y : G₂ ↦ ∃ g : G₁, v (g, φ.symm y) = true) hQ0 hnh
    have hs : φ.symm t ∈ S₁ := chromIso_mem_target hS₁ hφ_symm hφ_symm0 ht
    rcases chromIso_step_mem_eq hφ_symm hφ_symm0 z ht with hstep | hstep
    · rcases hv_bwd hs hgz with h1 | h1
      · exact hnot ⟨g + φ.symm t, by rw [hstep]; exact h1⟩
      · exact hnot ⟨g - φ.symm t, by rw [hstep]; exact h1⟩
    · have hns : -φ.symm t ∈ S₁ := (neg_eq_self_iff_forall_neg_mem.mp hS₁) _ hs
      rcases hv_bwd hns hgz with h1 | h1
      · exact hnot ⟨g + -φ.symm t, by rw [hstep, sub_eq_add_neg]; exact h1⟩
      · rw [sub_neg_eq_add] at h1
        exact hnot ⟨g + φ.symm t, by rw [hstep, sub_eq_add_neg]; exact h1⟩
  let f : G₁ → G₁ := fun g ↦ (h_tot g).choose
  let g_inv : G₁ → G₁ := fun h ↦ (h_surj h).choose
  have hf_val : ∀ g : G₁, v (g, f g) = true := fun g ↦ (h_tot g).choose_spec
  have hg_val : ∀ h : G₁, v (g_inv h, h) = true := fun h ↦ (h_surj h).choose_spec
  let e : G₁ ≃ G₁ :=
    { toFun := f
      invFun := g_inv
      left_inv := fun x ↦ hv_inj (hg_val (f x)) (hf_val x)
      right_inv := fun y ↦ hv_fun (hf_val (g_inv y)) (hg_val y) }
  have hf_col : ∀ g : G₁, ∀ s ∈ S₁, f (g + s) = f g + s ∨ f (g + s) = f g - s := by
    intro g s hs
    rcases hv_fwd hs (hf_val g) with h1 | h1
    · exact Or.inl (hv_fun (hf_val (g + s)) h1)
    · exact Or.inr (hv_fun (hf_val (g + s)) h1)
  let ψ : addCayley S₁ ≃g addCayley S₁ :=
    { toEquiv := e
      map_rel_iff' := by
        intro u w
        rw [addCayley_adj_of_neg_eq hS₁, addCayley_adj_of_neg_eq hS₁]
        constructor
        · rintro ⟨hne, hmem⟩
          have huw : u ≠ w := fun h ↦ hne (by simp [e, h])
          refine ⟨huw, ?_⟩
          have hmem' : -(f u) + f w ∈ S₁ := hmem
          set s : G₁ := -(f u) + f w
          have hfs : f u + s = f w := by simp [s]
          rcases hv_bwd hmem' (hf_val u) with h1 | h1
          · rw [hfs] at h1
            have hus : u + s = w := hv_inj h1 (hf_val w)
            have hdiff : -u + w = s := by rw [← hus, neg_add_cancel_left]
            exact hdiff ▸ hmem'
          · rw [hfs] at h1
            have hus : u - s = w := hv_inj h1 (hf_val w)
            have hdiff : -u + w = -s := by rw [← hus, sub_eq_add_neg, neg_add_cancel_left]
            exact hdiff ▸ (neg_eq_self_iff_forall_neg_mem.mp hS₁) s hmem'
        · rintro ⟨hne, hmem⟩
          refine ⟨fun h ↦ hne (e.injective h), ?_⟩
          set s : G₁ := -u + w
          have hus : u + s = w := add_neg_cancel_left u w
          change -(f u) + f w ∈ S₁
          rcases hf_col u s hmem with h1 | h1
          · rw [hus] at h1
            have hdiff : -(f u) + f w = s := by rw [h1, neg_add_cancel_left]
            exact hdiff ▸ hmem
          · rw [hus] at h1
            have hdiff : -(f u) + f w = -s := by rw [h1, sub_eq_add_neg, neg_add_cancel_left]
            exact hdiff ▸ (neg_eq_self_iff_forall_neg_mem.mp hS₁) s hmem }
  have hψ_col : IsColourPreservingAut S₁ ψ :=
    isColourPreservingAut_iff.mpr hf_col
  have hψ0 : ψ 0 = 0 := hv_fun (hf_val 0) hv0
  have hψ_pred : ∀ x : G₁, P x (ψ x) := fun x ↦ hv_pred (hf_val x)
  have hφψ_add : ∀ x y : G₁, φ (ψ (x + y)) = φ (ψ x) + φ (ψ y) := by
    intro x y
    have hx : v (x, φ.symm (φ (ψ x))) = true := by
      rw [φ.symm_apply_apply]; exact hf_val x
    have hy : v (y, φ.symm (φ (ψ y))) = true := by
      rw [φ.symm_apply_apply]; exact hf_val y
    have hsum := hv_hom x y (φ (ψ x)) (φ (ψ y)) hx hy
    have heq : ψ (x + y) = φ.toEquiv.symm (φ (ψ x) + φ (ψ y)) :=
      hv_fun (hf_val (x + y)) hsum
    simpa using congrArg φ.toEquiv heq
  let τ : G₁ ≃+ G₂ :=
    { toEquiv := ψ.toEquiv.trans φ.toEquiv
      map_add' := hφψ_add }
  exact ⟨ψ, τ, hψ_col, hψ0, hψ_pred, fun _ ↦ rfl⟩

private lemma neg_image_eq_of_chromIso {G₁ : Type u₁} {G₂ : Type u₂}
    [AddCommGroup G₁] [AddCommGroup G₂] {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) {φ : addCayley S₁ ≃g addCayley S₂}
    (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    {F₁ : Set G₁} (hF₁ : -F₁ = F₁) (hF₁_sub : F₁ ⊆ S₁) :
    -(φ '' F₁) = φ '' F₁ := by
  apply neg_eq_self_iff_forall_neg_mem.mpr
  rintro _ ⟨s, hs, rfl⟩
  have hns : -s ∈ F₁ := (neg_eq_self_iff_forall_neg_mem.mp hF₁) s hs
  exact ⟨-s, hns, chromIso_neg_apply hS₁ hφ hφ0 (hF₁_sub hs)⟩

private lemma chromIso_mem_closure_image {G₁ : Type u₁} {G₂ : Type u₂}
    [AddCommGroup G₁] [AddCommGroup G₂] {S₁ : Set G₁} {S₂ : Set G₂}
    {φ : addCayley S₁ ≃g addCayley S₂}
    (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    {F₁ : Set G₁} (hF₁ : -F₁ = F₁) (hF₁_sub : F₁ ⊆ S₁)
    {x : G₁} (hx : x ∈ AddSubgroup.closure F₁) :
    φ x ∈ AddSubgroup.closure (φ '' F₁) := by
  let H₂ := AddSubgroup.closure (φ '' F₁)
  have h_step : ∀ g : G₁, g ∈ AddSubgroup.closure F₁ →
      ∀ a : G₁, φ a ∈ H₂ ↔ φ (a + g) ∈ H₂ := by
    intro g hg
    induction hg using AddSubgroup.closure_induction with
    | mem s hs =>
      intro a
      have hns : -s ∈ F₁ := (neg_eq_self_iff_forall_neg_mem.mp hF₁) s hs
      have hφs : φ s ∈ H₂ := AddSubgroup.subset_closure ⟨s, hs, rfl⟩
      have hφns : φ (-s) ∈ H₂ := AddSubgroup.subset_closure ⟨-s, hns, rfl⟩
      constructor
      · intro ha
        rcases chromIso_step_mem_eq hφ hφ0 a (hF₁_sub hs) with h | h
        · rw [h]; exact H₂.add_mem ha hφs
        · rw [h]; exact H₂.sub_mem ha hφs
      · intro has
        rw [← add_neg_cancel_right a s]
        rcases chromIso_step_mem_eq hφ hφ0 (a + s) (hF₁_sub hns) with h | h
        · rw [h]; exact H₂.add_mem has hφns
        · rw [h]; exact H₂.sub_mem has hφns
    | zero => intro a; simp
    | add u v _ _ hu hv =>
      intro a
      rw [← add_assoc]
      exact (hu a).trans (hv (a + u))
    | neg u _ hu =>
      intro a
      have h := hu (a + (-u))
      rw [neg_add_cancel_right] at h
      exact h.symm
  have h0 : φ 0 ∈ H₂ := by rw [hφ0]; exact H₂.zero_mem
  simpa using (h_step x hx 0).mp h0

private lemma chromIso_symm_mem_closure {G₁ : Type u₁} {G₂ : Type u₂}
    [AddCommGroup G₁] [AddCommGroup G₂] {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂) {φ : addCayley S₁ ≃g addCayley S₂}
    (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    {F₁ : Set G₁} (hF₁ : -F₁ = F₁) (hF₁_sub : F₁ ⊆ S₁)
    {y : G₂} (hy : y ∈ AddSubgroup.closure (φ '' F₁)) :
    φ.symm y ∈ AddSubgroup.closure F₁ := by
  have hφ_symm : IsChromaticIso S₂ S₁ φ.symm := hφ.symm hS₁
  have hφ0_symm : φ.symm 0 = 0 := by
    apply φ.injective; rw [φ.apply_symm_apply, hφ0]
  have hF₂ : -(φ '' F₁) = φ '' F₁ := neg_image_eq_of_chromIso hS₁ hφ hφ0 hF₁ hF₁_sub
  have hF₂_sub : φ '' F₁ ⊆ S₂ := by
    rintro _ ⟨s, hs, rfl⟩
    exact chromIso_mem_target hS₂ hφ hφ0 (hF₁_sub hs)
  have hmem := chromIso_mem_closure_image hφ_symm hφ0_symm hF₂ hF₂_sub hy
  have him : φ.symm '' (φ '' F₁) = F₁ := by
    ext x
    simp [φ.symm_apply_apply]
  simpa [him] using hmem

private lemma addCayley_closure_connected {G : Type*} [AddCommGroup G] (F : Set G) :
    (addCayley (Subtype.val ⁻¹' F : Set (AddSubgroup.closure F))).Connected := by
  rw [addCayley_connected_iff, eq_top_iff]
  intro x _
  have hgen : ∀ g : G, g ∈ AddSubgroup.closure F →
      ∀ hg : g ∈ AddSubgroup.closure F,
        (⟨g, hg⟩ : AddSubgroup.closure F) ∈
          AddSubgroup.closure (Subtype.val ⁻¹' F : Set (AddSubgroup.closure F)) := by
    intro g hg
    induction hg using AddSubgroup.closure_induction with
    | mem s hs =>
      intro hs'
      exact AddSubgroup.subset_closure hs
    | zero =>
      intro _
      exact (AddSubgroup.closure _).zero_mem
    | add a b ha hb iha ihb =>
      intro hab
      have heq : (⟨a + b, hab⟩ : AddSubgroup.closure F) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      rw [heq]
      exact (AddSubgroup.closure _).add_mem (iha ha) (ihb hb)
    | neg a ha iha =>
      intro hna
      have heq : (⟨-a, hna⟩ : AddSubgroup.closure F) = -⟨a, ha⟩ := rfl
      rw [heq]
      exact (AddSubgroup.closure _).neg_mem (iha ha)
  exact hgen x.1 x.2 x.2

private noncomputable def chromIsoRestrict {G₁ : Type u₁} {G₂ : Type u₂}
    [AddCommGroup G₁] [AddCommGroup G₂] {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂) {φ : addCayley S₁ ≃g addCayley S₂}
    (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    {F₁ : Set G₁} (hF₁ : -F₁ = F₁) (hF₁_sub : F₁ ⊆ S₁) :
    addCayley (Subtype.val ⁻¹' F₁ : Set (AddSubgroup.closure F₁)) ≃g
      addCayley (Subtype.val ⁻¹' (φ '' F₁) : Set (AddSubgroup.closure (φ '' F₁))) where
  toFun x := ⟨φ x.1, chromIso_mem_closure_image hφ hφ0 hF₁ hF₁_sub x.2⟩
  invFun y := ⟨φ.symm y.1, chromIso_symm_mem_closure hS₁ hS₂ hφ hφ0 hF₁ hF₁_sub y.2⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.1)
  map_rel_iff' {u v} := by
    have hF₁' : -(Subtype.val ⁻¹' F₁ : Set (AddSubgroup.closure F₁)) =
        Subtype.val ⁻¹' F₁ :=
      neg_eq_self_iff_forall_neg_mem.mpr fun s hs ↦
        (neg_eq_self_iff_forall_neg_mem.mp hF₁) s.1 hs
    have hF₂ : -(φ '' F₁) = φ '' F₁ := neg_image_eq_of_chromIso hS₁ hφ hφ0 hF₁ hF₁_sub
    have hF₂' : -(Subtype.val ⁻¹' (φ '' F₁) : Set (AddSubgroup.closure (φ '' F₁))) =
        Subtype.val ⁻¹' (φ '' F₁) :=
      neg_eq_self_iff_forall_neg_mem.mpr fun t ht ↦
        (neg_eq_self_iff_forall_neg_mem.mp hF₂) t.1 ht
    rw [addCayley_adj_of_neg_eq hF₁', addCayley_adj_of_neg_eq hF₂']
    constructor
    · rintro ⟨hne, s, hs, hseq⟩
      have huv : u ≠ v := fun h ↦ hne (Subtype.ext (congrArg (fun z : AddSubgroup.closure F₁ ↦
        φ z.1) h))
      refine ⟨huv, ?_⟩
      have hv_eq : φ v.1 = φ u.1 + φ s := by
        have hval : -(φ u.1) + φ v.1 = φ s := hseq.symm
        rw [← hval, add_neg_cancel_left]
      have hφ_symm : IsChromaticIso S₂ S₁ φ.symm := hφ.symm hS₁
      have hφ0_symm : φ.symm 0 = 0 := by
        apply φ.injective; rw [φ.apply_symm_apply, hφ0]
      have hs₂ : φ s ∈ S₂ := chromIso_mem_target hS₂ hφ hφ0 (hF₁_sub hs)
      have hstep := chromIso_step_mem_eq hφ_symm hφ0_symm (φ u.1) hs₂
      rw [← hv_eq, φ.symm_apply_apply, φ.symm_apply_apply, φ.symm_apply_apply] at hstep
      rcases hstep with h1 | h1
      · have hdiff : (-u + v).1 = s := by
          change -u.1 + v.1 = s
          rw [h1, neg_add_cancel_left]
        change (-u + v).1 ∈ F₁
        rw [hdiff]
        exact hs
      · have hdiff : (-u + v).1 = -s := by
          change -u.1 + v.1 = -s
          rw [h1, sub_eq_add_neg, neg_add_cancel_left]
        change (-u + v).1 ∈ F₁
        rw [hdiff]
        exact (neg_eq_self_iff_forall_neg_mem.mp hF₁) s hs
    · rintro ⟨hne, hmem⟩
      refine ⟨fun h ↦ hne (Subtype.ext (φ.injective (congrArg Subtype.val h))), ?_⟩
      set s : G₁ := -u.1 + v.1
      have hs : s ∈ F₁ := hmem
      have huv : u.1 + s = v.1 := add_neg_cancel_left u.1 v.1
      rcases chromIso_step_mem_eq hφ hφ0 u.1 (hF₁_sub hs) with h1 | h1
      · rw [huv] at h1
        have hdiff : -(φ u.1) + φ v.1 = φ s := by rw [h1, neg_add_cancel_left]
        exact ⟨s, hs, hdiff.symm⟩
      · rw [huv] at h1
        have hdiff : -(φ u.1) + φ v.1 = -φ s := by rw [h1, sub_eq_add_neg, neg_add_cancel_left]
        have hns : -s ∈ F₁ := (neg_eq_self_iff_forall_neg_mem.mp hF₁) s hs
        have hneg : -φ s = φ (-s) := (chromIso_neg_apply hS₁ hφ hφ0 (hF₁_sub hs)).symm
        exact ⟨-s, hns, (hdiff.trans hneg).symm⟩

private lemma isChromaticIso_chromIsoRestrict {G₁ : Type u₁} {G₂ : Type u₂}
    [AddCommGroup G₁] [AddCommGroup G₂] {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂) {φ : addCayley S₁ ≃g addCayley S₂}
    (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    {F₁ : Set G₁} (hF₁ : -F₁ = F₁) (hF₁_sub : F₁ ⊆ S₁) :
    IsChromaticIso
      (Subtype.val ⁻¹' F₁ : Set (AddSubgroup.closure F₁))
      (Subtype.val ⁻¹' (φ '' F₁) : Set (AddSubgroup.closure (φ '' F₁)))
      (chromIsoRestrict hS₁ hS₂ hφ hφ0 hF₁ hF₁_sub) := by
  rcases isChromaticIso_iff.mp hφ with ⟨π, hπ_neg, hπ⟩
  have hF₂_sub : φ '' F₁ ⊆ S₂ := by
    rintro _ ⟨s, hs, rfl⟩
    exact chromIso_mem_target hS₂ hφ hφ0 (hF₁_sub hs)
  have hπ_fwd : ∀ s : (Subtype.val ⁻¹' F₁ : Set (AddSubgroup.closure F₁)),
      (π ⟨s.1.1, hF₁_sub s.2⟩).1 ∈ φ '' F₁ := by
    intro s
    have h0 : φ s.1.1 = (π ⟨s.1.1, hF₁_sub s.2⟩).1 ∨
        φ s.1.1 = -(π ⟨s.1.1, hF₁_sub s.2⟩).1 := by
      simpa [hφ0, sub_eq_add_neg] using hπ 0 ⟨s.1.1, hF₁_sub s.2⟩
    rcases h0 with h | h
    · exact ⟨s.1.1, s.2, h⟩
    · have hns : -s.1.1 ∈ F₁ := (neg_eq_self_iff_forall_neg_mem.mp hF₁) s.1.1 s.2
      have hneg := chromIso_neg_apply hS₁ hφ hφ0 (hF₁_sub s.2)
      exact ⟨-s.1.1, hns, by rw [hneg, h, neg_neg]⟩
  have hπ_bwd : ∀ t : (Subtype.val ⁻¹' (φ '' F₁) : Set (AddSubgroup.closure (φ '' F₁))),
      (π.symm ⟨t.1.1, hF₂_sub t.2⟩).1 ∈ F₁ := by
    intro t
    rcases t.2 with ⟨a, ha, hat⟩
    set s₀ : S₁ := π.symm ⟨t.1.1, hF₂_sub t.2⟩
    have h0 : φ s₀.1 = (π s₀).1 ∨ φ s₀.1 = -(π s₀).1 := by
      simpa [hφ0, sub_eq_add_neg] using hπ 0 s₀
    have hpis : (π s₀).1 = t.1.1 := congrArg Subtype.val (π.apply_symm_apply ⟨t.1.1, hF₂_sub t.2⟩)
    rw [hpis, ← hat] at h0
    rcases h0 with h | h
    · exact (φ.injective h) ▸ ha
    · have hneg := chromIso_neg_apply hS₁ hφ hφ0 (hF₁_sub ha)
      have heq : s₀.1 = -a := φ.injective (h.trans hneg.symm)
      exact heq ▸ (neg_eq_self_iff_forall_neg_mem.mp hF₁) a ha
  let π' : (Subtype.val ⁻¹' F₁ : Set (AddSubgroup.closure F₁)) ≃
      (Subtype.val ⁻¹' (φ '' F₁) : Set (AddSubgroup.closure (φ '' F₁))) :=
    { toFun := fun s ↦ ⟨⟨(π ⟨s.1.1, hF₁_sub s.2⟩).1,
        AddSubgroup.subset_closure (hπ_fwd s)⟩, hπ_fwd s⟩
      invFun := fun t ↦ ⟨⟨(π.symm ⟨t.1.1, hF₂_sub t.2⟩).1,
        AddSubgroup.subset_closure (hπ_bwd t)⟩, hπ_bwd t⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        apply Subtype.ext
        have hsub : (⟨(π ⟨s.1.1, hF₁_sub s.2⟩).1, hF₂_sub (hπ_fwd s)⟩ : S₂) =
            π ⟨s.1.1, hF₁_sub s.2⟩ := Subtype.ext rfl
        change (π.symm ⟨(π ⟨s.1.1, hF₁_sub s.2⟩).1, hF₂_sub (hπ_fwd s)⟩).1 = s.1.1
        rw [hsub, π.symm_apply_apply]
      right_inv := fun t ↦ by
        apply Subtype.ext
        apply Subtype.ext
        have hsub : (⟨(π.symm ⟨t.1.1, hF₂_sub t.2⟩).1, hF₁_sub (hπ_bwd t)⟩ : S₁) =
            π.symm ⟨t.1.1, hF₂_sub t.2⟩ := Subtype.ext rfl
        change (π ⟨(π.symm ⟨t.1.1, hF₂_sub t.2⟩).1, hF₁_sub (hπ_bwd t)⟩).1 = t.1.1
        rw [hsub, π.apply_symm_apply] }
  refine isChromaticIso_iff.mpr ⟨π', ?_, ?_⟩
  · intro s hs
    have hs1 : -s.1.1 ∈ S₁ := hF₁_sub hs
    have hpi := hπ_neg ⟨s.1.1, hF₁_sub s.2⟩ hs1
    exact Subtype.ext hpi
  · intro g s
    have hg := hπ g.1 ⟨s.1.1, hF₁_sub s.2⟩
    rcases hg with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

private def IsStepElt {G₁ : Type u₁} [Add G₁] [Sub G₁]
    (S₁ : Set G₁) (χ : PropForm (G₁ × G₁)) (s : G₁) : Prop :=
  s ∈ S₁ ∧ ∃ g h : G₁, χ = fwdStepFormula g h s ∨ χ = bwdStepFormula g h s

private lemma step_eq_of_formula_eq {G₁ : Type u₁} [AddCommGroup G₁] {g₁ h₁ s₁ g₂ h₂ s₂ : G₁}
    {r₁ r₂ : PropForm (G₁ × G₁)}
    (heq : (PropForm.var (g₁, h₁)).imp ((PropForm.var (g₁ + s₁, h₁ + s₁)).or r₁) =
      (PropForm.var (g₂, h₂)).imp ((PropForm.var (g₂ + s₂, h₂ + s₂)).or r₂)) :
    s₁ = s₂ := by
  rw [PropForm.imp.injEq, PropForm.or_inj] at heq
  rcases heq with ⟨hvar, hvar', _⟩
  rw [PropForm.var.injEq, Prod.mk.injEq] at hvar hvar'
  have hg : g₁ = g₂ := hvar.1
  have hgs : g₁ + s₁ = g₂ + s₂ := hvar'.1
  rw [hg] at hgs
  exact add_left_cancel hgs

private lemma isStepElt_unique {G₁ : Type u₁} [AddCommGroup G₁] {S₁ : Set G₁}
    {χ : PropForm (G₁ × G₁)} {s₁ s₂ : G₁}
    (h₁ : IsStepElt S₁ χ s₁) (h₂ : IsStepElt S₁ χ s₂) : s₁ = s₂ := by
  rcases h₁ with ⟨_, g₁, k₁, rfl | rfl⟩ <;> rcases h₂ with ⟨_, g₂, k₂, heq | heq⟩ <;>
    exact step_eq_of_formula_eq heq

private def stepSet {G₁ : Type u₁} [AddCommGroup G₁]
    (S₁ : Set G₁) (χ : PropForm (G₁ × G₁)) : Set G₁ :=
  {s | IsStepElt S₁ χ s ∨ IsStepElt S₁ χ (-s)}

private lemma stepSet_finite {G₁ : Type u₁} [AddCommGroup G₁]
    (S₁ : Set G₁) (χ : PropForm (G₁ × G₁)) : (stepSet S₁ χ).Finite := by
  by_cases hex : ∃ s : G₁, IsStepElt S₁ χ s
  · rcases hex with ⟨s₀, hs₀⟩
    refine Set.Finite.subset (Set.Finite.insert s₀ (Set.finite_singleton (-s₀))) ?_
    intro s hs
    rcases hs with hs | hs
    · exact Or.inl (isStepElt_unique hs hs₀)
    · have hns : -s = s₀ := isStepElt_unique hs hs₀
      exact Or.inr (neg_eq_iff_eq_neg.mp hns)
  · have hemp : stepSet S₁ χ = ∅ := by
      ext s
      simp only [stepSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro (h | h) <;> exact hex ⟨_, h⟩
    rw [hemp]
    exact Set.finite_empty

private lemma satisfiesTheory_finset_of_sub {G₁ : Type u₁} {G₂ : Type u₂}
    [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (φ : addCayley S₁ ≃g addCayley S₂) (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    (P : G₁ → G₁ → Prop)
    (hsub : ∀ (F₁ : Set G₁),
      -F₁ = F₁ → F₁.Finite → F₁ ⊆ S₁ →
      let H₁ := AddSubgroup.closure F₁;
      let H₂ := AddSubgroup.closure (φ '' F₁);
      let F₁' : Set H₁ := Subtype.val ⁻¹' F₁;
      let F₂' : Set H₂ := Subtype.val ⁻¹' (φ '' F₁);
      -F₁' = F₁' → -F₂' = F₂' →
        (addCayley F₁').Connected → (addCayley F₂').Connected →
        ∀ φ' : addCayley F₁' ≃g addCayley F₂', IsChromaticIso F₁' F₂' φ' →
        (∀ x : H₁, (φ' x : G₂) = φ x.1) →
        ∃ (ψ' : addCayley F₁' ≃g addCayley F₁') (τ' : H₁ ≃+ H₂),
          IsColourPreservingAut F₁' ψ' ∧ ψ' 0 = 0 ∧
          (∀ x : H₁, P x.1 (ψ' x).1) ∧
          (∀ x : H₁, φ' (ψ' x) = τ' x))
    (Δ : Finset (PropForm (G₁ × G₁)))
    (hΔ : (↑Δ : Set (PropForm (G₁ × G₁))) ⊆ compactnessTheory S₁ φ.toEquiv P) :
    PropForm.IsSatisfiable (↑Δ : Set (PropForm (G₁ × G₁))) := by
  classical
  let F₁ : Set G₁ := ⋃ χ ∈ (Δ : Set (PropForm (G₁ × G₁))), stepSet S₁ χ
  have hF₁_sub : F₁ ⊆ S₁ := by
    intro s hs
    simp only [F₁, Set.mem_iUnion, Finset.mem_coe] at hs
    rcases hs with ⟨χ, _, hs | hs⟩
    · exact hs.1
    · exact neg_neg s ▸ (neg_eq_self_iff_forall_neg_mem.mp hS₁) (-s) hs.1
  have hF₁_sym : -F₁ = F₁ := by
    apply neg_eq_self_iff_forall_neg_mem.mpr
    intro s hs
    simp only [F₁, Set.mem_iUnion, Finset.mem_coe] at hs ⊢
    rcases hs with ⟨χ, hχ, hs | hs⟩
    · exact ⟨χ, hχ, Or.inr (by simpa using hs)⟩
    · exact ⟨χ, hχ, Or.inl hs⟩
  have hF₁_fin : F₁.Finite := (Finset.finite_toSet Δ).biUnion fun χ _ ↦ stepSet_finite S₁ χ
  let H₁ := AddSubgroup.closure F₁
  let H₂ := AddSubgroup.closure (φ '' F₁)
  let F₁' : Set H₁ := Subtype.val ⁻¹' F₁
  let F₂' : Set H₂ := Subtype.val ⁻¹' (φ '' F₁)
  have hF₁' : -F₁' = F₁' :=
    neg_eq_self_iff_forall_neg_mem.mpr fun s hs ↦
      (neg_eq_self_iff_forall_neg_mem.mp hF₁_sym) s.1 hs
  have hF₂ : -(φ '' F₁) = φ '' F₁ := neg_image_eq_of_chromIso hS₁ hφ hφ0 hF₁_sym hF₁_sub
  have hF₂' : -F₂' = F₂' :=
    neg_eq_self_iff_forall_neg_mem.mpr fun t ht ↦
      (neg_eq_self_iff_forall_neg_mem.mp hF₂) t.1 ht
  have hcF₁' : (addCayley F₁').Connected := addCayley_closure_connected F₁
  have hcF₂' : (addCayley F₂').Connected := addCayley_closure_connected (φ '' F₁)
  let φ' : addCayley F₁' ≃g addCayley F₂' :=
    chromIsoRestrict hS₁ hS₂ hφ hφ0 hF₁_sym hF₁_sub
  have hφ' : IsChromaticIso F₁' F₂' φ' :=
    isChromaticIso_chromIsoRestrict hS₁ hS₂ hφ hφ0 hF₁_sym hF₁_sub
  have hφ'_eq : ∀ x : H₁, (φ' x : G₂) = φ x.1 := fun _ ↦ rfl
  obtain ⟨ψ', τ', hψ'_col, hψ'0, hψ'_P, hφ'ψ'⟩ :=
    hsub F₁ hF₁_sym hF₁_fin hF₁_sub hF₁' hF₂' hcF₁' hcF₂' φ' hφ' hφ'_eq
  let v : G₁ × G₁ → Bool := fun p ↦ decide (∃ hp : p.1 ∈ H₁, (ψ' ⟨p.1, hp⟩ : G₁) = p.2)
  have hv_iff : ∀ g h : G₁, v (g, h) = true ↔ ∃ hg : g ∈ H₁, (ψ' ⟨g, hg⟩ : G₁) = h :=
    fun g h ↦ decide_eq_true_iff
  have hv_false : ∀ g h : G₁, v (g, h) = false ↔ ¬ ∃ hg : g ∈ H₁, (ψ' ⟨g, hg⟩ : G₁) = h :=
    fun g h ↦ by rw [← Bool.not_eq_true, hv_iff]
  refine PropForm.isSatisfiable_iff.mpr ⟨v, PropForm.satisfiesTheory_iff.mpr fun χ hχ ↦ ?_⟩
  have hχ_mem := hΔ hχ
  rcases hχ_mem with rfl | ⟨g, y, z, hyz, rfl⟩ | ⟨g, h, s, hs, rfl⟩ | ⟨g, h, s, hs, rfl⟩ |
      ⟨g₁, h₁, g₂, h₂, rfl⟩ | ⟨g, h, hnot, rfl⟩
  · simp only [fixZeroFormula, PropForm.eval_var, hv_iff]
    exact ⟨H₁.zero_mem, congrArg Subtype.val hψ'0⟩
  · simp only [funInjFormula, PropForm.eval_and, PropForm.eval_imp, PropForm.eval_neg,
      PropForm.eval_var, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hv_false]
    constructor
    · by_cases hgy : ∃ hg : g ∈ H₁, (ψ' ⟨g, hg⟩ : G₁) = y
      · rcases hgy with ⟨hg, rfl⟩
        exact Or.inr fun ⟨hg', hgz⟩ ↦ hyz (by simpa using hgz)
      · exact Or.inl hgy
    · by_cases hyg : ∃ hy : y ∈ H₁, (ψ' ⟨y, hy⟩ : G₁) = g
      · rcases hyg with ⟨hy, rfl⟩
        refine Or.inr fun ⟨hz, hzg⟩ ↦ hyz ?_
        exact congrArg Subtype.val (ψ'.injective (Subtype.ext hzg.symm))
      · exact Or.inl hyg
  · have hsF₁ : s ∈ F₁ := by
      simp only [F₁, Set.mem_iUnion, Finset.mem_coe]
      exact ⟨fwdStepFormula g h s, hχ, Or.inl ⟨hs, g, h, Or.inl rfl⟩⟩
    have hsH₁ : s ∈ H₁ := AddSubgroup.subset_closure hsF₁
    rw [fwdStepFormula, PropForm.eval_imp_eq_true_iff, PropForm.eval_var, PropForm.eval_or,
      PropForm.eval_var, PropForm.eval_var, Bool.or_eq_true, hv_iff]
    rintro ⟨hg, rfl⟩
    have hstep := (isColourPreservingAut_iff.mp hψ'_col) ⟨g, hg⟩ ⟨s, hsH₁⟩ hsF₁
    rcases hstep with h1 | h1
    · exact Or.inl ((hv_iff _ _).mpr ⟨H₁.add_mem hg hsH₁, congrArg Subtype.val h1⟩)
    · exact Or.inr ((hv_iff _ _).mpr ⟨H₁.add_mem hg hsH₁, congrArg Subtype.val h1⟩)
  · have hsF₁ : s ∈ F₁ := by
      simp only [F₁, Set.mem_iUnion, Finset.mem_coe]
      exact ⟨bwdStepFormula g h s, hχ, Or.inl ⟨hs, g, h, Or.inr rfl⟩⟩
    have hsH₁ : s ∈ H₁ := AddSubgroup.subset_closure hsF₁
    rw [bwdStepFormula, PropForm.eval_imp_eq_true_iff, PropForm.eval_var, PropForm.eval_or,
      PropForm.eval_var, PropForm.eval_var, Bool.or_eq_true, hv_iff]
    rintro ⟨hg, rfl⟩
    have hψ'_symm : IsColourPreservingAut F₁' ψ'.symm := IsColourPreservingAut.symm hF₁' hψ'_col
    have hstep := (isColourPreservingAut_iff.mp hψ'_symm) (ψ' ⟨g, hg⟩) ⟨s, hsH₁⟩ hsF₁
    rw [ψ'.symm_apply_apply] at hstep
    rcases hstep with h1 | h1
    · have heq : ψ' (⟨g, hg⟩ + ⟨s, hsH₁⟩) = ψ' ⟨g, hg⟩ + ⟨s, hsH₁⟩ := by
        rw [← h1, ψ'.apply_symm_apply]
      exact Or.inl ((hv_iff _ _).mpr ⟨H₁.add_mem hg hsH₁, congrArg Subtype.val heq⟩)
    · have heq : ψ' (⟨g, hg⟩ - ⟨s, hsH₁⟩) = ψ' ⟨g, hg⟩ + ⟨s, hsH₁⟩ := by
        rw [← h1, ψ'.apply_symm_apply]
      exact Or.inr ((hv_iff _ _).mpr ⟨H₁.sub_mem hg hsH₁, congrArg Subtype.val heq⟩)
  · rw [homFormula, PropForm.eval_imp_eq_true_iff, PropForm.eval_and, PropForm.eval_var,
      PropForm.eval_var, PropForm.eval_var, Bool.and_eq_true, hv_iff, hv_iff, hv_iff]
    rintro ⟨⟨hg₁, h1⟩, ⟨hh₁, h2⟩⟩
    refine ⟨H₁.add_mem hg₁ hh₁, ?_⟩
    have hg₂ : (τ' ⟨g₁, hg₁⟩ : G₂) = g₂ := by
      rw [← hφ'ψ', hφ'_eq, h1]
      exact φ.toEquiv.apply_symm_apply g₂
    have hh₂ : (τ' ⟨h₁, hh₁⟩ : G₂) = h₂ := by
      rw [← hφ'ψ', hφ'_eq, h2]
      exact φ.toEquiv.apply_symm_apply h₂
    have hsum : φ (ψ' ⟨g₁ + h₁, H₁.add_mem hg₁ hh₁⟩ : G₁) = g₂ + h₂ := by
      have hadd : (⟨g₁ + h₁, H₁.add_mem hg₁ hh₁⟩ : H₁) = ⟨g₁, hg₁⟩ + ⟨h₁, hh₁⟩ := rfl
      rw [← hφ'_eq, hadd, hφ'ψ', map_add]
      change (τ' ⟨g₁, hg₁⟩ : G₂) + (τ' ⟨h₁, hh₁⟩ : G₂) = g₂ + h₂
      rw [hg₂, hh₂]
    apply φ.injective
    rw [hsum]
    exact (φ.toEquiv.apply_symm_apply (g₂ + h₂)).symm
  · rw [predNegFormula, PropForm.eval_neg, PropForm.eval_var, Bool.not_eq_true', hv_false]
    rintro ⟨hg, rfl⟩
    exact hnot (hψ'_P ⟨g, hg⟩)

private theorem exists_colourPreservingAut_of_finite_subgroups
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (hc₁ : (addCayley S₁).Connected) (hc₂ : (addCayley S₂).Connected)
    (φ : addCayley S₁ ≃g addCayley S₂) (hφ : IsChromaticIso S₁ S₂ φ) (hφ0 : φ 0 = 0)
    (P : G₁ → G₁ → Prop)
    (hsub : ∀ (F₁ : Set G₁),
      -F₁ = F₁ → F₁.Finite → F₁ ⊆ S₁ →
      let H₁ := AddSubgroup.closure F₁;
      let H₂ := AddSubgroup.closure (φ '' F₁);
      let F₁' : Set H₁ := Subtype.val ⁻¹' F₁;
      let F₂' : Set H₂ := Subtype.val ⁻¹' (φ '' F₁);
      -F₁' = F₁' → -F₂' = F₂' →
        (addCayley F₁').Connected → (addCayley F₂').Connected →
        ∀ φ' : addCayley F₁' ≃g addCayley F₂', IsChromaticIso F₁' F₂' φ' →
        (∀ x : H₁, (φ' x : G₂) = φ x.1) →
        ∃ (ψ' : addCayley F₁' ≃g addCayley F₁') (τ' : H₁ ≃+ H₂),
          IsColourPreservingAut F₁' ψ' ∧ ψ' 0 = 0 ∧
          (∀ x : H₁, P x.1 (ψ' x).1) ∧
          (∀ x : H₁, φ' (ψ' x) = τ' x)) :
    ∃ (ψ : addCayley S₁ ≃g addCayley S₁) (τ : G₁ ≃+ G₂),
      IsColourPreservingAut S₁ ψ ∧ ψ 0 = 0 ∧
      (∀ x : G₁, P x (ψ x)) ∧ (∀ x : G₁, φ (ψ x) = τ x) := by
  have hcons : PropForm.IsConsistent (compactnessTheory S₁ φ.toEquiv P) := by
    rw [PropForm.isConsistent_iff]
    intro hbot
    obtain ⟨Δ, hΔ, hΔbot⟩ :=
      (PropForm.hilbertProves_iff_exists_finset_subset _ _).mp hbot
    obtain ⟨v, hv⟩ := satisfiesTheory_finset_of_sub hS₁ hS₂ φ hφ hφ0 P hsub Δ hΔ
    exact Bool.noConfusion (hΔbot.semanticEntails v hv)
  obtain ⟨v, hv⟩ := (PropForm.isConsistent_iff_isSatisfiable _).mp hcons
  exact colourPreservingAut_of_satisfiesTheory hS₁ hS₂ hc₁ hc₂ φ hφ hφ0 hv

end CompactnessEngine

universe u₁ u₂

/-- Reduction of chromatic-isomorphism rigidity from arbitrary connected abelian Cayley graphs to
the finite-generating-set case via propositional compactness: if every chromatic isomorphism between
connected abelian Cayley graphs with finite symmetric generating sets factors as a group isomorphism
composed with a colour-preserving automorphism, then the same holds for arbitrary generating sets.
-/
theorem exists_isColourPreservingAut_addEquiv_of_finite_imp
    {G₁ : Type u₁} {G₂ : Type u₂} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    (hc₁ : (addCayley S₁).Connected) (hc₂ : (addCayley S₂).Connected)
    (hfin : ∀ {H₁ : Type u₁} {H₂ : Type u₂} [AddCommGroup H₁] [AddCommGroup H₂]
      {F₁ : Set H₁} {F₂ : Set H₂},
      -F₁ = F₁ → -F₂ = F₂ → F₁.Finite →
      (addCayley F₁).Connected → (addCayley F₂).Connected →
      ∀ φ' : addCayley F₁ ≃g addCayley F₂, IsChromaticIso F₁ F₂ φ' →
        ∃ (α' : addCayley F₁ ≃g addCayley F₁) (τ' : H₁ ≃+ H₂),
          IsColourPreservingAut F₁ α' ∧ ∀ x : H₁, φ' x = τ' (α' x))
    (φ : addCayley S₁ ≃g addCayley S₂) (hφ : IsChromaticIso S₁ S₂ φ) :
    ∃ (α : addCayley S₁ ≃g addCayley S₁) (τ : G₁ ≃+ G₂),
      IsColourPreservingAut S₁ α ∧ ∀ x : G₁, φ x = τ (α x) := by
  let φ₀ : addCayley S₁ ≃g addCayley S₂ := φ.trans (addLeftCayleyIso S₂ (-φ 0))
  have hφ₀_chrom : IsChromaticIso S₁ S₂ φ₀ :=
    (isColourPreservingAut_addLeft S₂ (-φ 0)).isChromaticIso.comp hφ
  have hφ₀0 : φ₀ 0 = 0 := by
    simp [φ₀]
  obtain ⟨ψ, τ, hψ, _, _, hφ₀ψ⟩ :=
    exists_colourPreservingAut_of_finite_subgroups hS₁ hS₂ hc₁ hc₂ φ₀ hφ₀_chrom hφ₀0
      (fun _ _ ↦ True) (fun F₁ _ hF₁_fin _ hF₁' hF₂' hcF₁' hcF₂' φ' hφ' hφ'_eq ↦ by
        obtain ⟨α', τ', hα', hφ'eq⟩ :=
          hfin hF₁' hF₂' (hF₁_fin.preimage Subtype.val_injective.injOn) hcF₁' hcF₂' φ' hφ'
        have hφ'0 : φ' 0 = 0 := Subtype.ext (by simpa [hφ'_eq 0] using hφ₀0)
        have hα'0 : α' 0 = 0 := τ'.injective (by rw [← hφ'eq 0, hφ'0, map_zero])
        refine ⟨α'.symm, τ', IsColourPreservingAut.symm hF₁' hα', ?_, fun _ ↦ trivial, ?_⟩
        · exact α'.symm_apply_eq.mpr hα'0.symm
        · intro x
          rw [hφ'eq (α'.symm x), α'.apply_symm_apply])
  refine ⟨ψ.symm.trans (addLeftCayleyIso S₁ (τ.symm (φ 0))), τ, ?_, fun x ↦ ?_⟩
  · exact (isColourPreservingAut_addLeft S₁ (τ.symm (φ 0))).comp
      (IsColourPreservingAut.symm hS₁ hψ)
  · simp only [RelIso.trans_apply, addLeftCayleyIso_apply, map_add, τ.apply_symm_apply]
    rw [← hφ₀ψ (ψ.symm x), ψ.apply_symm_apply]
    simp [φ₀]

/-- Compactness reduction for the order-$2$ displacement decomposition of colour-preserving
automorphisms: if every colour-preserving automorphism fixing $0$ of a connected abelian Cayley
graph with a finite symmetric generating set decomposes as $\tau' \circ \alpha'$ with $\tau'$
affine and $\alpha'$ colour-preserving fixing $0$ with $2 \cdot (\alpha'(g) - g) = 0$, then every
colour-preserving automorphism of an arbitrary connected abelian Cayley graph decomposes likewise
with $\tau$ a colour-preserving affine graph automorphism. -/
theorem colourPreservingAut_orderTwo_of_finite
    {G : Type u₁} [AddCommGroup G] {S : Set G}
    (hS : -S = S) (hc : (addCayley S).Connected)
    (hfin : ∀ {H : Type u₁} [AddCommGroup H] {F : Set H},
      -F = F → F.Finite → (addCayley F).Connected →
      ∀ φ' : addCayley F ≃g addCayley F, IsColourPreservingAut F φ' → φ' 0 = 0 →
        ∃ (α' : addCayley F ≃g addCayley F) (τ' : H → H),
          IsColourPreservingAut F α' ∧ α' 0 = 0 ∧ (∀ g : H, 2 • (α' g - g) = 0) ∧
          IsAffineBijection τ' ∧ ∀ x : H, φ' x = τ' (α' x))
    (φ : addCayley S ≃g addCayley S) (hφ : IsColourPreservingAut S φ) :
    ∃ (α τ : addCayley S ≃g addCayley S),
      IsColourPreservingAut S α ∧ α 0 = 0 ∧ (∀ g : G, 2 • (α g - g) = 0) ∧
      IsColourPreservingAut S τ ∧ IsAffineBijection τ ∧ ∀ x : G, φ x = τ (α x) := by
  let φ₀ : addCayley S ≃g addCayley S := φ.trans (addLeftCayleyIso S (-φ 0))
  have hφ₀ : IsColourPreservingAut S φ₀ :=
    (isColourPreservingAut_addLeft S (-φ 0)).comp hφ
  have hφ₀0 : φ₀ 0 = 0 := by simp [φ₀]
  obtain ⟨ψ, τ₀, hψ, hψ0, hψ2, hφ₀ψ⟩ :=
    exists_colourPreservingAut_of_finite_subgroups hS hS hc hc φ₀ hφ₀.isChromaticIso hφ₀0
      (fun g h : G ↦ 2 • (h - g) = 0)
      (fun F₁ hF₁_sym hF₁_fin hF₁_sub hF₁' hF₂' hcF₁' hcF₂' φ' hφ' hφ'_eq ↦ by
        have hFeq : φ₀ '' F₁ = F₁ := by
          ext y
          constructor
          · rintro ⟨s, hs, rfl⟩
            have hstep := (isColourPreservingAut_iff.mp hφ₀) 0 s (hF₁_sub hs)
            rw [hφ₀0, zero_add, zero_sub] at hstep
            rcases hstep with h1 | h1
            · rw [h1]; exact hs
            · rw [h1]; exact (neg_eq_self_iff_forall_neg_mem.mp hF₁_sym) s hs
          · intro hy
            have hφ₀_symm : IsColourPreservingAut S φ₀.symm :=
              IsColourPreservingAut.symm hS hφ₀
            have hφ₀_symm0 : φ₀.symm 0 = 0 := by
              apply φ₀.injective; rw [φ₀.apply_symm_apply, hφ₀0]
            have hstep := (isColourPreservingAut_iff.mp hφ₀_symm) 0 y (hF₁_sub hy)
            rw [hφ₀_symm0, zero_add, zero_sub] at hstep
            refine ⟨φ₀.symm y, ?_, φ₀.apply_symm_apply y⟩
            rcases hstep with h1 | h1
            · rw [h1]; exact hy
            · rw [h1]; exact (neg_eq_self_iff_forall_neg_mem.mp hF₁_sym) y hy
        have hHeq : AddSubgroup.closure (φ₀ '' F₁) = AddSubgroup.closure F₁ :=
          congrArg AddSubgroup.closure hFeq
        have hmem₁ : ∀ {z : G}, z ∈ AddSubgroup.closure (φ₀ '' F₁) → z ∈ AddSubgroup.closure F₁ :=
          fun hz ↦ by rw [← hHeq]; exact hz
        have hmem₂ : ∀ {z : G}, z ∈ AddSubgroup.closure F₁ → z ∈ AddSubgroup.closure (φ₀ '' F₁) :=
          fun hz ↦ by rw [hHeq]; exact hz
        let φ'' : addCayley (Subtype.val ⁻¹' F₁ : Set (AddSubgroup.closure F₁)) ≃g
            addCayley (Subtype.val ⁻¹' F₁ : Set (AddSubgroup.closure F₁)) :=
          { toFun := fun x ↦ ⟨(φ' x : G), hmem₁ (φ' x).2⟩
            invFun := fun y ↦ φ'.symm ⟨y.1, hmem₂ y.2⟩
            left_inv := fun x ↦ by
              dsimp only
              have heq : (⟨(φ' x : G), hmem₂ (hmem₁ (φ' x).2)⟩ :
                  AddSubgroup.closure (φ₀ '' F₁)) = φ' x := Subtype.ext rfl
              rw [heq, φ'.symm_apply_apply]
            right_inv := fun y ↦ Subtype.ext (by simp)
            map_rel_iff' := by
              intro u v
              rw [addCayley_adj_of_neg_eq hF₁', addCayley_adj_of_neg_eq hF₁']
              have hadj := φ'.map_rel_iff (a := u) (b := v)
              rw [addCayley_adj_of_neg_eq hF₁', addCayley_adj_of_neg_eq hF₂'] at hadj
              have hlhs : (⟨(φ' u : G), hmem₁ (φ' u).2⟩ : AddSubgroup.closure F₁) ≠
                    ⟨(φ' v : G), hmem₁ (φ' v).2⟩ ∧
                  -(⟨(φ' u : G), hmem₁ (φ' u).2⟩ : AddSubgroup.closure F₁) +
                    ⟨(φ' v : G), hmem₁ (φ' v).2⟩ ∈ Subtype.val ⁻¹' F₁ ↔
                  φ' u ≠ φ' v ∧ -φ' u + φ' v ∈ Subtype.val ⁻¹' (φ₀ '' F₁) := by
                refine and_congr ?_ ?_
                · simp only [ne_eq, Subtype.ext_iff]
                · simp only [Set.mem_preimage, AddSubgroup.coe_add, AddSubgroup.coe_neg, hFeq]
              exact hlhs.trans hadj }
        have hφ''_col :
            IsColourPreservingAut (Subtype.val ⁻¹' F₁ : Set (AddSubgroup.closure F₁)) φ'' := by
          rw [isColourPreservingAut_iff]
          intro g s hs
          have hstep := (isColourPreservingAut_iff.mp hφ₀) g.1 s.1 (hF₁_sub hs)
          rcases hstep with h1 | h1
          · exact Or.inl (Subtype.ext (by
              change (φ' (g + s) : G) = (φ' g : G) + s.1
              rw [hφ'_eq, hφ'_eq]; exact h1))
          · exact Or.inr (Subtype.ext (by
              change (φ' (g + s) : G) = (φ' g : G) - s.1
              rw [hφ'_eq, hφ'_eq]; exact h1))
        have hφ''0 : φ'' 0 = 0 := Subtype.ext (by
          change (φ' 0 : G) = 0
          rw [hφ'_eq, AddSubgroup.coe_zero, hφ₀0])
        obtain ⟨α', τ', hα'_col, hα'0, hα'2, hτ'_aff, hφ''_eq⟩ :=
          hfin hF₁' (hF₁_fin.preimage Subtype.val_injective.injOn) hcF₁' φ'' hφ''_col hφ''0
        obtain ⟨τ₀', b', hτ'_eq⟩ := isAffineBijection_iff.mp hτ'_aff
        have hb' : b' = 0 := by
          have h0 : 0 = τ' (α' 0) := hφ''0.symm.trans (hφ''_eq 0)
          rw [hα'0, hτ'_eq 0, map_zero, zero_add] at h0
          exact h0.symm
        let τ'' : AddSubgroup.closure F₁ ≃+ AddSubgroup.closure (φ₀ '' F₁) :=
          { toFun := fun x ↦ ⟨(τ₀' x : G), hmem₂ (τ₀' x).2⟩
            invFun := fun y ↦ τ₀'.symm ⟨y.1, hmem₁ y.2⟩
            left_inv := fun x ↦ by
              dsimp only
              have heq : (⟨(τ₀' x : G), hmem₁ (hmem₂ (τ₀' x).2)⟩ :
                  AddSubgroup.closure F₁) = τ₀' x := Subtype.ext rfl
              rw [heq, τ₀'.symm_apply_apply]
            right_inv := fun y ↦ Subtype.ext (by simp)
            map_add' := fun x y ↦ Subtype.ext (by simp [map_add]) }
        refine ⟨α'.symm, τ'', IsColourPreservingAut.symm hF₁' hα'_col,
          α'.symm_apply_eq.mpr hα'0.symm, ?_, ?_⟩
        · intro x
          have h2 := congrArg Subtype.val (hα'2 (α'.symm x))
          rw [α'.apply_symm_apply, AddSubgroup.coe_zero] at h2
          have h2' : (x.1 - (α'.symm x : G)) + (x.1 - (α'.symm x : G)) = 0 := by
            simpa [two_nsmul] using h2
          change 2 • ((α'.symm x : G) - x.1) = 0
          rw [two_nsmul, show ((α'.symm x : G) - x.1) + ((α'.symm x : G) - x.1) =
            -((x.1 - (α'.symm x : G)) + (x.1 - (α'.symm x : G))) by rw [neg_add, neg_sub],
            h2', neg_zero]
        · intro x
          apply Subtype.ext
          change (φ' (α'.symm x) : G) = (τ₀' x : G)
          have h1 : (φ' (α'.symm x) : G) = (φ'' (α'.symm x) : G) := rfl
          rw [h1, hφ''_eq (α'.symm x), α'.apply_symm_apply, hτ'_eq x, hb', add_zero])
  refine ⟨ψ.symm, ψ.trans φ, IsColourPreservingAut.symm hS hψ, ψ.symm_apply_eq.mpr hψ0.symm, ?_,
    (hφ.comp hψ), ⟨τ₀, φ 0, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · intro g
    have h2 := hψ2 (ψ.symm g)
    rw [ψ.apply_symm_apply, two_nsmul] at h2
    rw [two_nsmul, show (ψ.symm g - g) + (ψ.symm g - g) =
      -((g - ψ.symm g) + (g - ψ.symm g)) by rw [neg_add, neg_sub], h2, neg_zero]
  · change φ (ψ x) = τ₀ x + φ 0
    rw [← hφ₀ψ x]
    simp [φ₀, add_comm]
  · simp [RelIso.trans_apply]

end Papers.arxiv_2609_09563
