module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim de Groot, João Marcos, Rodrigo
   Stefanes, "Intuitionistic K is a Bisimulation-Invariant Fragment of Intuitionistic
   First-Order Logic", arXiv:2606.31879 (arXiv:2606.31879v1),
   https://arxiv.org/abs/2606.31879v1, DOI: https://doi.org/10.4204/EPTCS.447.26. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Bisimulation
public import Mathlib.Data.Fintype.Defs
public import Papers.arxiv_2606_31879.Birelational
public import Papers.arxiv_2606_31879.StandardTranslation

/-!
# IK-Bisimulations, Finite Counterexample to Classical Bisimilarity, and Hennessy–Milner Theorem

This module formalizes Section 4 (`\label{sec:biss}`, `AiML.tex:452-739`) of Jim de Groot, João
Marcos, and Rodrigo Stefanes, *"Intuitionistic K is a Bisimulation-Invariant Fragment of
Intuitionistic First-Order Logic"* (`arXiv:2606.31879v1`, EPTCS 447, 2026, pp. 464–483), under
standard Lean axioms: `IK`-bisimulations (`IsIKBisimulation`) and bisimilarity (`IKBisimilar`),
modal adequacy (`IsIKBisimulation.forces_iff`, `IKBisimilar.modalEquiv`), the finite birelational
counterexample (`ExNoHMLeft`, `ExNoHMRight`, `exNoHMRel`, `not_kripkeBisimilar_exNoHM_w1_w0'`),
`\IL`-structure `IK`-bisimulations (`IsILIKBisimulation`, `ILIKBisimilar`), and the
Hennessy–Milner theorem (`isIKBisimulation_modalEquiv`, `ikBisimilar_iff_modalEquiv`).

## Main declarations

- `Papers.arxiv_2606_31879.IsIKBisimulation`, `Papers.arxiv_2606_31879.IKBisimilar`,
  `Papers.arxiv_2606_31879.IsIKBisimulation.forces_iff`,
  `Papers.arxiv_2606_31879.IKBisimilar.modalEquiv`
- `Papers.arxiv_2606_31879.ExNoHMLeft`, `Papers.arxiv_2606_31879.ExNoHMRight`,
  `Papers.arxiv_2606_31879.exNoHMBirelLeft`, `Papers.arxiv_2606_31879.exNoHMBirelRight`,
  `Papers.arxiv_2606_31879.exNoHMRel`, `Papers.arxiv_2606_31879.isIKBisimulation_exNoHMRel`,
  `Papers.arxiv_2606_31879.not_kripkeBisimilar_exNoHM_w1_w0'`
- `Papers.arxiv_2606_31879.IsILIKBisimulation`, `Papers.arxiv_2606_31879.ILIKBisimilar`,
  `Papers.arxiv_2606_31879.ILIKBisimilar.modalForces_iff`
- `Papers.arxiv_2606_31879.isIKBisimulation_modalEquiv`,
  `Papers.arxiv_2606_31879.ikBisimilar_iff_modalEquiv`,
  `Papers.arxiv_2606_31879.ikBisimilar_iff_modalEquiv_of_finite`

## Source correspondence

- `AiML.tex` (`arXiv:2606.31879v1`):
  - Definition (`AiML.tex:465-494`): `IsIKBisimulation`, `IKBisimilar`.
  - `\label{prop:adeq}` (`AiML.tex:557-595`): `IsIKBisimulation.forces_iff`,
    `IKBisimilar.forces_iff`, `IKBisimilar.modalEquiv`.
  - `\label{exm:no-hm}` (`AiML.tex:598-653`): `ExNoHMLeft`, `ExNoHMRight`, `exNoHMBirelLeft`,
    `exNoHMBirelRight`, `exNoHMRel`, `isIKBisimulation_exNoHMRel`, `ikBisimilar_exNoHM_w1_w0'`,
    `modalEquiv_exNoHM_w1_w0'`, `not_kripkeBisimilar_exNoHM_w1_w0'`.
  - Definition (`AiML.tex:655-658`): `IsILIKBisimulation`, `ILIKBisimilar`,
    `ILIKBisimilar.modalForces_iff`.
  - `\label{def:mod-sat}` (`AiML.tex:664-678`):
    `BirelationalStructure.IsPositivelySaturatedSet`, `BirelationalStructure.IsSaturatedSet`,
    `BirelationalStructure.IsModallySaturated` (`Papers.arxiv_2606_31879.Birelational`).
  - `\label{thm:hm}` (`AiML.tex:680-738`): `isIKBisimulation_modalEquiv`,
    `ikBisimilar_iff_modalEquiv`, `ikBisimilar_iff_modalEquiv_of_finite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31879

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language

attribute [local instance] BirelationalStructure.isBirelationalFrame
universe u z w w' w₁ w₂ w₃ d d' d₁ d₂ d₃

/-! ### IK-Bisimulations and Bisimilarity Between Birelational Models -/

section IKBisimulation

variable {K : Type u} {W : Type w} [PartialOrder W] {W' : Type w'} [PartialOrder W']
  {W₁ : Type w₁} [PartialOrder W₁] {W₂ : Type w₂} [PartialOrder W₂]
  {W₃ : Type w₃} [PartialOrder W₃]

/-- An *IK-bisimulation* between birelational models `B` on `(W, ≤)` and `B'` on `(W', ≤')` over
`K` is a relation `Z : SetRel W W'` satisfying atomic valuation agreement, forth/back along `(≤)`,
forth/back for necessity via `relUp`, and forth/back for possibility. -/
def IsIKBisimulation (B : BirelationalStructure W K) (B' : BirelationalStructure W' K)
    (Z : SetRel W W') : Prop :=
  ∀ ⦃w : W⦄ ⦃w' : W'⦄, (w, w') ∈ Z →
    (∀ p : K, w ∈ B.val p ↔ w' ∈ B'.val p) ∧
    (∀ ⦃v : W⦄, w ≤ v → ∃ v' : W', (v, v') ∈ Z ∧ w' ≤ v') ∧
    (∀ ⦃v' : W'⦄, w' ≤ v' → ∃ v : W, (v, v') ∈ Z ∧ w ≤ v) ∧
    (∀ ⦃v : W⦄, (w, v) ∈ B.rel → ∃ v' : W', (v, v') ∈ Z ∧ (w', v') ∈ B'.relUp) ∧
    (∀ ⦃v' : W'⦄, (w', v') ∈ B'.rel → ∃ v : W, (v, v') ∈ Z ∧ (w, v) ∈ B.relUp) ∧
    (∀ ⦃v : W⦄, (w, v) ∈ B.rel → ∃ (s : W) (s' : W'), v ≤ s ∧ (w', s') ∈ B'.rel ∧ (s, s') ∈ Z) ∧
    (∀ ⦃v' : W'⦄, (w', v') ∈ B'.rel →
      ∃ (s' : W') (s : W), v' ≤ s' ∧ (w, s) ∈ B.rel ∧ (s, s') ∈ Z)

lemma isIKBisimulation_def (B : BirelationalStructure W K) (B' : BirelationalStructure W' K)
    (Z : SetRel W W') :
    IsIKBisimulation B B' Z =
      (∀ ⦃w : W⦄ ⦃w' : W'⦄, (w, w') ∈ Z →
        (∀ p : K, w ∈ B.val p ↔ w' ∈ B'.val p) ∧
        (∀ ⦃v : W⦄, w ≤ v → ∃ v' : W', (v, v') ∈ Z ∧ w' ≤ v') ∧
        (∀ ⦃v' : W'⦄, w' ≤ v' → ∃ v : W, (v, v') ∈ Z ∧ w ≤ v) ∧
        (∀ ⦃v : W⦄, (w, v) ∈ B.rel → ∃ v' : W', (v, v') ∈ Z ∧ (w', v') ∈ B'.relUp) ∧
        (∀ ⦃v' : W'⦄, (w', v') ∈ B'.rel → ∃ v : W, (v, v') ∈ Z ∧ (w, v) ∈ B.relUp) ∧
        (∀ ⦃v : W⦄, (w, v) ∈ B.rel →
          ∃ (s : W) (s' : W'), v ≤ s ∧ (w', s') ∈ B'.rel ∧ (s, s') ∈ Z) ∧
        (∀ ⦃v' : W'⦄, (w', v') ∈ B'.rel →
          ∃ (s' : W') (s : W), v' ≤ s' ∧ (w, s) ∈ B.rel ∧ (s, s') ∈ Z)) := by rfl

variable {B : BirelationalStructure W K} {B' : BirelationalStructure W' K} {Z : SetRel W W'}

@[simp, grind =] theorem isIKBisimulation_iff :
    IsIKBisimulation B B' Z ↔
      ∀ ⦃w : W⦄ ⦃w' : W'⦄, (w, w') ∈ Z →
        (∀ p : K, w ∈ B.val p ↔ w' ∈ B'.val p) ∧
        (∀ ⦃v : W⦄, w ≤ v → ∃ v' : W', (v, v') ∈ Z ∧ w' ≤ v') ∧
        (∀ ⦃v' : W'⦄, w' ≤ v' → ∃ v : W, (v, v') ∈ Z ∧ w ≤ v) ∧
        (∀ ⦃v : W⦄, (w, v) ∈ B.rel → ∃ v' : W', (v, v') ∈ Z ∧ (w', v') ∈ B'.relUp) ∧
        (∀ ⦃v' : W'⦄, (w', v') ∈ B'.rel → ∃ v : W, (v, v') ∈ Z ∧ (w, v) ∈ B.relUp) ∧
        (∀ ⦃v : W⦄, (w, v) ∈ B.rel →
          ∃ (s : W) (s' : W'), v ≤ s ∧ (w', s') ∈ B'.rel ∧ (s, s') ∈ Z) ∧
        (∀ ⦃v' : W'⦄, (w', v') ∈ B'.rel →
          ∃ (s' : W') (s : W), v' ≤ s' ∧ (w, s) ∈ B.rel ∧ (s, s') ∈ Z) := by rfl

/-- Atomic valuation agreement for an `IK`-bisimulation. -/
theorem IsIKBisimulation.val_iff (hZ : IsIKBisimulation B B' Z) {w : W} {w' : W'}
    (hw : (w, w') ∈ Z) (p : K) : w ∈ B.val p ↔ w' ∈ B'.val p := (hZ hw).1 p

/-- Intuitionistic forth condition for an `IK`-bisimulation. -/
theorem IsIKBisimulation.forth_le (hZ : IsIKBisimulation B B' Z) {w v : W} {w' : W'}
    (hw : (w, w') ∈ Z) (hle : w ≤ v) : ∃ v' : W', (v, v') ∈ Z ∧ w' ≤ v' := (hZ hw).2.1 hle

/-- Intuitionistic back condition for an `IK`-bisimulation. -/
theorem IsIKBisimulation.back_le (hZ : IsIKBisimulation B B' Z) {w : W} {w' v' : W'}
    (hw : (w, w') ∈ Z) (hle : w' ≤ v') : ∃ v : W, (v, v') ∈ Z ∧ w ≤ v := (hZ hw).2.2.1 hle

/-- Necessity forth condition for an `IK`-bisimulation. -/
theorem IsIKBisimulation.forth_box (hZ : IsIKBisimulation B B' Z) {w v : W} {w' : W'}
    (hw : (w, w') ∈ Z) (hrel : (w, v) ∈ B.rel) : ∃ v' : W', (v, v') ∈ Z ∧ (w', v') ∈ B'.relUp :=
  (hZ hw).2.2.2.1 hrel

/-- Necessity back condition for an `IK`-bisimulation. -/
theorem IsIKBisimulation.back_box (hZ : IsIKBisimulation B B' Z) {w : W} {w' v' : W'}
    (hw : (w, w') ∈ Z) (hrel : (w', v') ∈ B'.rel) : ∃ v : W, (v, v') ∈ Z ∧ (w, v) ∈ B.relUp :=
  (hZ hw).2.2.2.2.1 hrel

/-- Possibility forth condition for an `IK`-bisimulation. -/
theorem IsIKBisimulation.forth_dia (hZ : IsIKBisimulation B B' Z) {w v : W} {w' : W'}
    (hw : (w, w') ∈ Z) (hrel : (w, v) ∈ B.rel) :
    ∃ (s : W) (s' : W'), v ≤ s ∧ (w', s') ∈ B'.rel ∧ (s, s') ∈ Z := (hZ hw).2.2.2.2.2.1 hrel

/-- Possibility back condition for an `IK`-bisimulation. -/
theorem IsIKBisimulation.back_dia (hZ : IsIKBisimulation B B' Z) {w : W} {w' v' : W'}
    (hw : (w, w') ∈ Z) (hrel : (w', v') ∈ B'.rel) :
    ∃ (s' : W') (s : W), v' ≤ s' ∧ (w, s) ∈ B.rel ∧ (s, s') ∈ Z := (hZ hw).2.2.2.2.2.2 hrel

/-- The diagonal relation `SetRel.id` is an `IK`-bisimulation on any birelational model. -/
theorem isIKBisimulation_id (B : BirelationalStructure W K) :
    IsIKBisimulation B B SetRel.id := by
  rintro w w' (rfl : w = w')
  exact ⟨fun _ ↦ Iff.rfl, fun _ h ↦ ⟨_, rfl, h⟩, fun _ h ↦ ⟨_, rfl, h⟩,
    fun _ h ↦ ⟨_, rfl, BirelationalStructure.mem_relUp_iff.mpr ⟨w, le_rfl, h⟩⟩,
    fun _ h ↦ ⟨_, rfl, BirelationalStructure.mem_relUp_iff.mpr ⟨w, le_rfl, h⟩⟩,
    fun v h ↦ ⟨v, v, le_rfl, h, rfl⟩, fun v h ↦ ⟨v, v, le_rfl, h, rfl⟩⟩

/-- The relational inverse `Z.inv` of an `IK`-bisimulation is an `IK`-bisimulation. -/
theorem IsIKBisimulation.inv (hZ : IsIKBisimulation B B' Z) : IsIKBisimulation B' B Z.inv :=
  fun _ _ h ↦ ⟨fun p ↦ (hZ.val_iff h p).symm, fun _ ↦ hZ.back_le h, fun _ ↦ hZ.forth_le h,
    fun _ ↦ hZ.back_box h, fun _ ↦ hZ.forth_box h,
    fun _ ↦ hZ.back_dia h, fun _ ↦ hZ.forth_dia h⟩

/-- Relational composition `Z₁.comp Z₂` of `IK`-bisimulations is an `IK`-bisimulation. -/
theorem IsIKBisimulation.comp {B₁ : BirelationalStructure W₁ K}
    {B₂ : BirelationalStructure W₂ K} {B₃ : BirelationalStructure W₃ K}
    {Z₁ : SetRel W₁ W₂} {Z₂ : SetRel W₂ W₃}
    (h₁ : IsIKBisimulation B₁ B₂ Z₁) (h₂ : IsIKBisimulation B₂ B₃ Z₂) :
    IsIKBisimulation B₁ B₃ (Z₁.comp Z₂) := by
  rintro w₁ w₃ ⟨w₂, h₁₂, h₂₃⟩
  refine ⟨fun p ↦ (h₁.val_iff h₁₂ p).trans (h₂.val_iff h₂₃ p), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v₁ hle; obtain ⟨v₂, hv₁₂, hle₂⟩ := h₁.forth_le h₁₂ hle
    obtain ⟨v₃, hv₂₃, hle₃⟩ := h₂.forth_le h₂₃ hle₂; exact ⟨v₃, ⟨v₂, hv₁₂, hv₂₃⟩, hle₃⟩
  · intro v₃ hle; obtain ⟨v₂, hv₂₃, hle₂⟩ := h₂.back_le h₂₃ hle
    obtain ⟨v₁, hv₁₂, hle₁⟩ := h₁.back_le h₁₂ hle₂; exact ⟨v₁, ⟨v₂, hv₁₂, hv₂₃⟩, hle₁⟩
  · intro v₁ hrel
    obtain ⟨v₂, hv₁₂, hup₂⟩ := h₁.forth_box h₁₂ hrel
    obtain ⟨s₂, hle₂, hsrel₂⟩ := BirelationalStructure.mem_relUp_iff.mp hup₂
    obtain ⟨s₃, hs₂₃, hle₃⟩ := h₂.forth_le h₂₃ hle₂
    obtain ⟨v₃, hv₂₃, hup₃⟩ := h₂.forth_box hs₂₃ hsrel₂
    obtain ⟨t₃, hst₃, htrel₃⟩ := BirelationalStructure.mem_relUp_iff.mp hup₃
    exact ⟨v₃, ⟨v₂, hv₁₂, hv₂₃⟩,
      BirelationalStructure.mem_relUp_iff.mpr ⟨t₃, hle₃.trans hst₃, htrel₃⟩⟩
  · intro v₃ hrel
    obtain ⟨v₂, hv₂₃, hup₂⟩ := h₂.back_box h₂₃ hrel
    obtain ⟨s₂, hle₂, hsrel₂⟩ := BirelationalStructure.mem_relUp_iff.mp hup₂
    obtain ⟨s₁, hs₁₂, hle₁⟩ := h₁.back_le h₁₂ hle₂
    obtain ⟨v₁, hv₁₂, hup₁⟩ := h₁.back_box hs₁₂ hsrel₂
    obtain ⟨t₁, hst₁, htrel₁⟩ := BirelationalStructure.mem_relUp_iff.mp hup₁
    exact ⟨v₁, ⟨v₂, hv₁₂, hv₂₃⟩,
      BirelationalStructure.mem_relUp_iff.mpr ⟨t₁, hle₁.trans hst₁, htrel₁⟩⟩
  · intro v₁ hrel; obtain ⟨s₁, s₂, hvs₁, hrel₂, hs₁₂⟩ := h₁.forth_dia h₁₂ hrel
    obtain ⟨t₂, s₃, hst₂, hrel₃, hts₂₃⟩ := h₂.forth_dia h₂₃ hrel₂
    obtain ⟨t₁, ht₁₂, hst₁⟩ := h₁.back_le hs₁₂ hst₂
    exact ⟨t₁, s₃, hvs₁.trans hst₁, hrel₃, ⟨t₂, ht₁₂, hts₂₃⟩⟩
  · intro v₃ hrel; obtain ⟨s₃, s₂, hvs₃, hrel₂, hs₂₃⟩ := h₂.back_dia h₂₃ hrel
    obtain ⟨t₂, s₁, hst₂, hrel₁, hts₁₂⟩ := h₁.back_dia h₁₂ hrel₂
    obtain ⟨t₃, ht₂₃, hst₃⟩ := h₂.forth_le hs₂₃ hst₂
    exact ⟨t₃, s₁, hvs₃.trans hst₃, hrel₁, ⟨t₂, hts₁₂, ht₂₃⟩⟩

/-- Any set-theoretic union `⋃₀ S` of `IK`-bisimulations is an `IK`-bisimulation. -/
theorem isIKBisimulation_sUnion {S : Set (SetRel W W')}
    (hS : ∀ Z ∈ S, IsIKBisimulation B B' Z) : IsIKBisimulation B B' (⋃₀ S) := by
  rintro w w' ⟨Z, hZS, hw⟩; have hZ := hS Z hZS
  exact ⟨hZ.val_iff hw,
    fun _ hle ↦ let ⟨v', hv, hle'⟩ := hZ.forth_le hw hle; ⟨v', ⟨Z, hZS, hv⟩, hle'⟩,
    fun _ hle' ↦ let ⟨v, hv, hle⟩ := hZ.back_le hw hle'; ⟨v, ⟨Z, hZS, hv⟩, hle⟩,
    fun _ hrel ↦ let ⟨v', hv, hup⟩ := hZ.forth_box hw hrel; ⟨v', ⟨Z, hZS, hv⟩, hup⟩,
    fun _ hrel' ↦ let ⟨v, hv, hup⟩ := hZ.back_box hw hrel'; ⟨v, ⟨Z, hZS, hv⟩, hup⟩,
    fun _ hr ↦ let ⟨s, s', hle, hr', hs⟩ := hZ.forth_dia hw hr; ⟨s, s', hle, hr', ⟨Z, hZS, hs⟩⟩,
    fun _ hr' ↦ let ⟨s', s, hle, hr, hs⟩ := hZ.back_dia hw hr'; ⟨s', s, hle, hr, ⟨Z, hZS, hs⟩⟩⟩

/-- Pointed birelational models `(B, w)` and `(B', w')` are *IK-bisimilar* if some
`IK`-bisimulation between `B` and `B'` links `w` and `w'`. -/
def IKBisimilar (B : BirelationalStructure W K) (w : W)
    (B' : BirelationalStructure W' K) (w' : W') : Prop :=
  ∃ Z : SetRel W W', IsIKBisimulation B B' Z ∧ (w, w') ∈ Z

lemma ikBisimilar_def (B : BirelationalStructure W K) (w : W)
    (B' : BirelationalStructure W' K) (w' : W') :
    IKBisimilar B w B' w' = (∃ Z : SetRel W W', IsIKBisimulation B B' Z ∧ (w, w') ∈ Z) := by rfl

@[simp, grind =] theorem ikBisimilar_iff {w : W} {w' : W'} :
    IKBisimilar B w B' w' ↔ ∃ Z : SetRel W W', IsIKBisimulation B B' Z ∧ (w, w') ∈ Z := by rfl

/-- `IK`-bisimilarity is reflexive. -/
theorem IKBisimilar.refl (B : BirelationalStructure W K) (w : W) : IKBisimilar B w B w :=
  ⟨SetRel.id, isIKBisimulation_id B, rfl⟩

/-- `IK`-bisimilarity is symmetric. -/
theorem IKBisimilar.symm {w : W} {w' : W'} : IKBisimilar B w B' w' → IKBisimilar B' w' B w
  | ⟨Z, hZ, hw⟩ => ⟨Z.inv, hZ.inv, hw⟩

/-- `IK`-bisimilarity is transitive. -/
theorem IKBisimilar.trans {B₁ : BirelationalStructure W₁ K} {w₁ : W₁}
    {B₂ : BirelationalStructure W₂ K} {w₂ : W₂} {B₃ : BirelationalStructure W₃ K} {w₃ : W₃} :
    IKBisimilar B₁ w₁ B₂ w₂ → IKBisimilar B₂ w₂ B₃ w₃ → IKBisimilar B₁ w₁ B₃ w₃
  | ⟨Z₁, hZ₁, hw₁₂⟩, ⟨Z₂, hZ₂, hw₂₃⟩ => ⟨Z₁.comp Z₂, hZ₁.comp hZ₂, ⟨w₂, hw₁₂, hw₂₃⟩⟩

/-- Worlds linked by an `IK`-bisimulation force the same intuitionistic modal formulas. -/
theorem IsIKBisimulation.forces_iff (hZ : IsIKBisimulation B B' Z) {w : W} {w' : W'}
    (hw : (w, w') ∈ Z) (φ : IntModalFormula K) : B.Forces w φ ↔ B'.Forces w' φ := by
  induction φ generalizing w w' with
  | var p =>
    rw [BirelationalStructure.forces_var, BirelationalStructure.forces_var]
    exact hZ.val_iff hw p
  | bot => simp
  | and _ _ ih₁ ih₂ =>
    simp only [BirelationalStructure.forces_and]; exact and_congr (ih₁ hw) (ih₂ hw)
  | or _ _ ih₁ ih₂ =>
    simp only [BirelationalStructure.forces_or]; exact or_congr (ih₁ hw) (ih₂ hw)
  | imp _ _ ih₁ ih₂ =>
    simp only [BirelationalStructure.forces_imp]
    exact ⟨fun h _ hw'v' hψ' ↦
        let ⟨_, hvZ, hwv⟩ := hZ.back_le hw hw'v'; (ih₂ hvZ).mp (h hwv ((ih₁ hvZ).mpr hψ')),
      fun h _ hwv hψ ↦
        let ⟨_, hv'Z, hw'v'⟩ := hZ.forth_le hw hwv; (ih₂ hv'Z).mpr (h hw'v' ((ih₁ hv'Z).mp hψ))⟩
  | box ψ ih =>
    simp only [BirelationalStructure.forces_box]
    refine ⟨fun h t' v' hw't' ht'v' ↦ ?_, fun h t v hwt htv ↦ ?_⟩
    · obtain ⟨t, htZ, hwt⟩ := hZ.back_le hw hw't'
      obtain ⟨v, hvZ, hup⟩ := hZ.back_box htZ ht'v'
      obtain ⟨s, hts, hsv⟩ := BirelationalStructure.mem_relUp_iff.mp hup
      exact (ih hvZ).mp (BirelationalStructure.forces_box.mp
        (birelational_persistence B (hwt.trans hts) ψ.box
          (BirelationalStructure.forces_box.mpr h)) le_rfl hsv)
    · obtain ⟨t', ht'Z, hw't'⟩ := hZ.forth_le hw hwt
      obtain ⟨v', hv'Z, hup'⟩ := hZ.forth_box ht'Z htv
      obtain ⟨s', ht's', hs'v'⟩ := BirelationalStructure.mem_relUp_iff.mp hup'
      exact (ih hv'Z).mpr (BirelationalStructure.forces_box.mp
        (birelational_persistence B' (hw't'.trans ht's') ψ.box
          (BirelationalStructure.forces_box.mpr h)) le_rfl hs'v')
  | dia ψ ih =>
    simp only [BirelationalStructure.forces_dia]
    exact ⟨fun ⟨v, hwu, hv⟩ ↦
        let ⟨s, s', hvs, hw's', hsZ⟩ := hZ.forth_dia hw hwu
        ⟨s', hw's', (ih hsZ).mp (birelational_persistence B hvs ψ hv)⟩,
      fun ⟨v', hw'u', hv'⟩ ↦
        let ⟨s', s, hv's', hws, hsZ⟩ := hZ.back_dia hw hw'u'
        ⟨s, hws, (ih hsZ).mpr (birelational_persistence B' hv's' ψ hv')⟩⟩

/-- `IK`-bisimilar worlds force the same intuitionistic modal formulas. -/
theorem IKBisimilar.forces_iff {w : W} {w' : W'} (h : IKBisimilar B w B' w')
    (φ : IntModalFormula K) : B.Forces w φ ↔ B'.Forces w' φ :=
  let ⟨_, hZ, hw⟩ := h; hZ.forces_iff hw φ

/-- `IK`-bisimilarity implies intuitionistic modal equivalence. -/
theorem IKBisimilar.modalEquiv {w : W} {w' : W'} (h : IKBisimilar B w B' w') :
    B.ModalEquiv w B' w' :=
  BirelationalStructure.modalEquiv_iff.mpr fun φ ↦ h.forces_iff φ

end IKBisimulation

/-! ### Finite Counterexample Separating IK-Bisimilarity from Classical Kripke Bisimilarity -/

/-- Six-world carrier $W = \{w_1, w_2, v_1, v_2, u_1, u_2\}$ of the left counterexample model. -/
inductive ExNoHMLeft : Type where
  /-- World $w_1$. -/ | w1
  /-- World $w_2$. -/ | w2
  /-- World $v_1$. -/ | v1
  /-- World $v_2$. -/ | v2
  /-- World $u_1$. -/ | u1
  /-- World $u_2$. -/ | u2
  deriving DecidableEq, Repr

/-- Finite enumeration of `ExNoHMLeft`. -/
instance instFintypeExNoHMLeft : Fintype ExNoHMLeft where
  elems := {.w1, .w2, .v1, .v2, .u1, .u2}
  complete x := by cases x <;> decide

/-- Partial order on `ExNoHMLeft` generated by $w_1 \le w_2$, $v_1 \le v_2$, and $u_1 \le u_2$. -/
instance instPartialOrderExNoHMLeft : PartialOrder ExNoHMLeft where
  le x y := x = y ∨ (x = .w1 ∧ y = .w2) ∨ (x = .v1 ∧ y = .v2) ∨ (x = .u1 ∧ y = .u2)
  le_refl _ := Or.inl rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Decidability of `(≤)` on `ExNoHMLeft`. -/
instance instDecidableLEExNoHMLeft : DecidableRel (· ≤ · : ExNoHMLeft → ExNoHMLeft → Prop) :=
  fun x y ↦ inferInstanceAs
    (Decidable (x = y ∨ (x = .w1 ∧ y = .w2) ∨ (x = .v1 ∧ y = .v2) ∨ (x = .u1 ∧ y = .u2)))

/-- Explicit characterization of `(≤)` on `ExNoHMLeft`. -/
theorem ExNoHMLeft.le_iff {x y : ExNoHMLeft} :
    x ≤ y ↔ x = y ∨ (x = .w1 ∧ y = .w2) ∨ (x = .v1 ∧ y = .v2) ∨ (x = .u1 ∧ y = .u2) := by rfl

/-- Eight-world carrier $W' = \{w_0', w_1', w_2', v_1', v_2', u_0', u_1', u_2'\}$ of the right
counterexample model. -/
inductive ExNoHMRight : Type where
  /-- World $w_0'$. -/ | w0'
  /-- World $w_1'$. -/ | w1'
  /-- World $w_2'$. -/ | w2'
  /-- World $v_1'$. -/ | v1'
  /-- World $v_2'$. -/ | v2'
  /-- World $u_0'$. -/ | u0'
  /-- World $u_1'$. -/ | u1'
  /-- World $u_2'$. -/ | u2'
  deriving DecidableEq, Repr

/-- Finite enumeration of `ExNoHMRight`. -/
instance instFintypeExNoHMRight : Fintype ExNoHMRight where
  elems := {.w0', .w1', .w2', .v1', .v2', .u0', .u1', .u2'}
  complete x := by cases x <;> decide

/-- Partial order on `ExNoHMRight` generated by $w_0' \le w_1' \le w_2'$, $v_1' \le v_2'$, and
$u_0' \le u_1' \le u_2'$. -/
instance instPartialOrderExNoHMRight : PartialOrder ExNoHMRight where
  le x y := x = y ∨ (x = .w0' ∧ (y = .w1' ∨ y = .w2')) ∨ (x = .w1' ∧ y = .w2') ∨
    (x = .v1' ∧ y = .v2') ∨ (x = .u0' ∧ (y = .u1' ∨ y = .u2')) ∨ (x = .u1' ∧ y = .u2')
  le_refl _ := Or.inl rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Decidability of `(≤)` on `ExNoHMRight`. -/
instance instDecidableLEExNoHMRight : DecidableRel (· ≤ · : ExNoHMRight → ExNoHMRight → Prop) :=
  fun x y ↦ inferInstanceAs
    (Decidable (x = y ∨ (x = .w0' ∧ (y = .w1' ∨ y = .w2')) ∨ (x = .w1' ∧ y = .w2') ∨
      (x = .v1' ∧ y = .v2') ∨ (x = .u0' ∧ (y = .u1' ∨ y = .u2')) ∨ (x = .u1' ∧ y = .u2')))

/-- Explicit characterization of `(≤)` on `ExNoHMRight`. -/
theorem ExNoHMRight.le_iff {x y : ExNoHMRight} :
    x ≤ y ↔ x = y ∨ (x = .w0' ∧ (y = .w1' ∨ y = .w2')) ∨ (x = .w1' ∧ y = .w2') ∨
      (x = .v1' ∧ y = .v2') ∨ (x = .u0' ∧ (y = .u1' ∨ y = .u2')) ∨ (x = .u1' ∧ y = .u2') := by rfl

/-- Modal accessibility relation $\{(w_1, v_1), (w_1, u_1), (w_2, v_2), (w_2, u_2)\}$ on
`ExNoHMLeft`. -/
def exNoHMLeftRel : SetRel ExNoHMLeft ExNoHMLeft :=
  {(.w1, .v1), (.w1, .u1), (.w2, .v2), (.w2, .u2)}

lemma exNoHMLeftRel_def :
    exNoHMLeftRel = {(.w1, .v1), (.w1, .u1), (.w2, .v2), (.w2, .u2)} := by rfl

private def exNoHMLeftRelBool : ExNoHMLeft → ExNoHMLeft → Bool
  | .w1, .v1 | .w1, .u1 | .w2, .v2 | .w2, .u2 => true | _, _ => false

private lemma mem_exNoHMLeftRel_iff {x y : ExNoHMLeft} :
    (x, y) ∈ exNoHMLeftRel ↔ exNoHMLeftRelBool x y = true := by
  cases x <;> cases y <;> simp [exNoHMLeftRel_def, exNoHMLeftRelBool]

/-- `(ExNoHMLeft, exNoHMLeftRel)` satisfies forward and backward confluence. -/
instance instIsBirelationalFrameExNoHMLeft : IsBirelationalFrame ExNoHMLeft exNoHMLeftRel where
  forth_le_rel := by simp only [mem_exNoHMLeftRel_iff]; decide
  back_rel_le := by simp only [mem_exNoHMLeftRel_iff]; decide

/-- Left finite birelational model with `P : K` valued at $\{v_2, u_1, u_2\}$ and other letters
valued at `∅`. -/
noncomputable def exNoHMBirelLeft {K : Type u} (P : K) : BirelationalStructure ExNoHMLeft K where
  rel := exNoHMLeftRel
  isBirelationalFrame := inferInstance
  val q := @ite _ (q = P) (Classical.propDecidable _)
    ⟨{.v2, .u1, .u2}, fun x y hxy hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      revert hxy hx; cases x <;> cases y <;> decide⟩ ⟨∅, isUpperSet_empty⟩

@[simp, grind =] theorem exNoHMBirelLeft_rel {K : Type u} (P : K) :
    (exNoHMBirelLeft P).rel = exNoHMLeftRel := by rfl

@[simp, grind =] theorem mem_exNoHMBirelLeft_val_iff {K : Type u} {P q : K} {w : ExNoHMLeft} :
    w ∈ (exNoHMBirelLeft P).val q ↔ q = P ∧ (w = .v2 ∨ w = .u1 ∨ w = .u2) := by
  change w ∈ @ite (UpperSet ExNoHMLeft) (q = P) (Classical.propDecidable _) _ _ ↔ _
  split_ifs with hq
  · exact ⟨fun h ↦ ⟨hq, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · exact ⟨False.elim, fun ⟨h, _⟩ ↦ absurd h hq⟩

/-- Modal accessibility relation
$\{(w_0', u_0'), (w_1', v_1'), (w_1', u_1'), (w_2', v_2'), (w_2', u_2')\}$ on `ExNoHMRight`. -/
def exNoHMRightRel : SetRel ExNoHMRight ExNoHMRight :=
  {(.w0', .u0'), (.w1', .v1'), (.w1', .u1'), (.w2', .v2'), (.w2', .u2')}

lemma exNoHMRightRel_def :
    exNoHMRightRel = {(.w0', .u0'), (.w1', .v1'), (.w1', .u1'), (.w2', .v2'), (.w2', .u2')} := by
  rfl

private def exNoHMRightRelBool : ExNoHMRight → ExNoHMRight → Bool
  | .w0', .u0' | .w1', .v1' | .w1', .u1' | .w2', .v2' | .w2', .u2' => true | _, _ => false

private lemma mem_exNoHMRightRel_iff {x y : ExNoHMRight} :
    (x, y) ∈ exNoHMRightRel ↔ exNoHMRightRelBool x y = true := by
  cases x <;> cases y <;> simp [exNoHMRightRel_def, exNoHMRightRelBool]

/-- `(ExNoHMRight, exNoHMRightRel)` satisfies forward and backward confluence. -/
instance instIsBirelationalFrameExNoHMRight : IsBirelationalFrame ExNoHMRight exNoHMRightRel where
  forth_le_rel := by simp only [mem_exNoHMRightRel_iff]; decide
  back_rel_le := by simp only [mem_exNoHMRightRel_iff]; decide

/-- Right finite birelational model with `P : K` valued at $\{v_2', u_0', u_1', u_2'\}$ and other
letters valued at `∅`. -/
noncomputable def exNoHMBirelRight {K : Type u} (P : K) :
    BirelationalStructure ExNoHMRight K where
  rel := exNoHMRightRel
  isBirelationalFrame := inferInstance
  val q := @ite _ (q = P) (Classical.propDecidable _)
    ⟨{.v2', .u0', .u1', .u2'}, fun x y hxy hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      revert hxy hx; cases x <;> cases y <;> decide⟩ ⟨∅, isUpperSet_empty⟩

@[simp, grind =] theorem exNoHMBirelRight_rel {K : Type u} (P : K) :
    (exNoHMBirelRight P).rel = exNoHMRightRel := by rfl

@[simp, grind =] theorem mem_exNoHMBirelRight_val_iff {K : Type u} {P q : K} {w' : ExNoHMRight} :
    w' ∈ (exNoHMBirelRight P).val q ↔
      q = P ∧ (w' = .v2' ∨ w' = .u0' ∨ w' = .u1' ∨ w' = .u2') := by
  change w' ∈ @ite (UpperSet ExNoHMRight) (q = P) (Classical.propDecidable _) _ _ ↔ _
  split_ifs with hq
  · exact ⟨fun h ↦ ⟨hq, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · exact ⟨False.elim, fun ⟨h, _⟩ ↦ absurd h hq⟩

/-- Explicit binary relation
$Z = \{(w_1, w_0'), (w_1, w_1'), (w_2, w_2'), (v_1, v_1')\} \cup
(\{v_2, u_1, u_2\} \times \{v_2', u_0', u_1', u_2'\})$ between `ExNoHMLeft` and `ExNoHMRight`. -/
def exNoHMRel : SetRel ExNoHMLeft ExNoHMRight :=
  {(.w1, .w0'), (.w1, .w1'), (.w2, .w2'), (.v1, .v1')} ∪
    {p | p.1 ∈ ({.v2, .u1, .u2} : Set ExNoHMLeft) ∧
      p.2 ∈ ({.v2', .u0', .u1', .u2'} : Set ExNoHMRight)}

lemma exNoHMRel_def :
    exNoHMRel =
      {(.w1, .w0'), (.w1, .w1'), (.w2, .w2'), (.v1, .v1')} ∪
        {p | p.1 ∈ ({.v2, .u1, .u2} : Set ExNoHMLeft) ∧
          p.2 ∈ ({.v2', .u0', .u1', .u2'} : Set ExNoHMRight)} := by rfl

private def exNoHMRelBool : ExNoHMLeft → ExNoHMRight → Bool
  | .w1, .w0' | .w1, .w1' | .w2, .w2' | .v1, .v1'
  | .v2, .v2' | .v2, .u0' | .v2, .u1' | .v2, .u2'
  | .u1, .v2' | .u1, .u0' | .u1, .u1' | .u1, .u2'
  | .u2, .v2' | .u2, .u0' | .u2, .u1' | .u2, .u2' => true | _, _ => false

private lemma mem_exNoHMRel_iff {w : ExNoHMLeft} {w' : ExNoHMRight} :
    (w, w') ∈ exNoHMRel ↔ exNoHMRelBool w w' = true := by
  cases w <;> cases w' <;> simp [exNoHMRel_def, exNoHMRelBool]

/-- The explicit relation `exNoHMRel` is an `IK`-bisimulation between `exNoHMBirelLeft P` and
`exNoHMBirelRight P`. -/
theorem isIKBisimulation_exNoHMRel {K : Type u} (P : K) :
    IsIKBisimulation (exNoHMBirelLeft P) (exNoHMBirelRight P) exNoHMRel := by
  intro w w' hww'; rw [mem_exNoHMRel_iff] at hww'
  refine ⟨fun q ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_exNoHMBirelLeft_val_iff, mem_exNoHMBirelRight_val_iff]
    exact and_congr_right' (by revert w w' hww'; decide)
  · simp only [mem_exNoHMRel_iff]; revert w w' hww'; decide
  · simp only [mem_exNoHMRel_iff]; revert w w' hww'; decide
  · simp only [exNoHMBirelLeft_rel, mem_exNoHMLeftRel_iff, mem_exNoHMRel_iff,
      BirelationalStructure.mem_relUp_iff, exNoHMBirelRight_rel, mem_exNoHMRightRel_iff]
    revert w w' hww'; decide
  · simp only [exNoHMBirelRight_rel, mem_exNoHMRightRel_iff, mem_exNoHMRel_iff,
      BirelationalStructure.mem_relUp_iff, exNoHMBirelLeft_rel, mem_exNoHMLeftRel_iff]
    revert w w' hww'; decide
  · simp only [exNoHMBirelLeft_rel, mem_exNoHMLeftRel_iff, exNoHMBirelRight_rel,
      mem_exNoHMRightRel_iff, mem_exNoHMRel_iff]
    revert w w' hww'; decide
  · simp only [exNoHMBirelRight_rel, mem_exNoHMRightRel_iff, exNoHMBirelLeft_rel,
      mem_exNoHMLeftRel_iff, mem_exNoHMRel_iff]
    revert w w' hww'; decide

/-- Worlds `w1` in `exNoHMBirelLeft P` and `w0'` in `exNoHMBirelRight P` are `IK`-bisimilar. -/
theorem ikBisimilar_exNoHM_w1_w0' {K : Type u} (P : K) :
    IKBisimilar (exNoHMBirelLeft P) .w1 (exNoHMBirelRight P) .w0' :=
  ⟨exNoHMRel, isIKBisimulation_exNoHMRel P, by rw [mem_exNoHMRel_iff]; rfl⟩

/-- Worlds `w1` in `exNoHMBirelLeft P` and `w0'` in `exNoHMBirelRight P` are intuitionistically
modally equivalent. -/
theorem modalEquiv_exNoHM_w1_w0' {K : Type u} (P : K) :
    (exNoHMBirelLeft P).ModalEquiv .w1 (exNoHMBirelRight P) .w0' :=
  (ikBisimilar_exNoHM_w1_w0' P).modalEquiv

/-- Despite being `IK`-bisimilar and modally equivalent, `w1` and `w0'` are not linked by any
classical Kripke bisimulation, since `w1` accesses `v1 ∉ V(P)` whereas the unique direct successor
`u0'` of `w0'` satisfies `u0' ∈ V'(P)`. -/
theorem not_kripkeBisimilar_exNoHM_w1_w0' {K : Type u} (P : K) :
    ¬ SetRel.BisimilarBetween (exNoHMBirelLeft P).rel
      (fun q ↦ ((exNoHMBirelLeft P).val q : Set ExNoHMLeft)) .w1
      (exNoHMBirelRight P).rel
      (fun q ↦ ((exNoHMBirelRight P).val q : Set ExNoHMRight)) .w0' := by
  rintro ⟨Z, hZ, hw1⟩
  have hw1v1 : (.w1, .v1) ∈ (exNoHMBirelLeft P).rel := by
    rw [exNoHMBirelLeft_rel, mem_exNoHMLeftRel_iff]; rfl
  obtain ⟨v', hw0v', hv1Z⟩ := hZ.zig hw1 hw1v1
  rw [exNoHMBirelRight_rel, mem_exNoHMRightRel_iff] at hw0v'
  have hv' : v' = .u0' := by cases v' <;> simp [exNoHMRightRelBool] at hw0v' ⊢
  subst hv'; have hval := hZ.val_iff hv1Z P
  simp only [SetLike.mem_coe, mem_exNoHMBirelLeft_val_iff, mem_exNoHMBirelRight_val_iff,
    true_and, reduceCtorEq, or_self, true_or, or_true, iff_true] at hval

/-! ### IK-Bisimulations Between Intuitionistic First-Order `\IL`-Structures -/

section ILIKBisimulation

variable {K : Type u} {Var : Type z}
  {W : Type w} [PartialOrder W] {D : Type d} {W' : Type w'} [PartialOrder W'] {D' : Type d'}
  {W₁ : Type w₁} [PartialOrder W₁] {D₁ : Type d₁} {W₂ : Type w₂} [PartialOrder W₂] {D₂ : Type d₂}
  {W₃ : Type w₃} [PartialOrder W₃] {D₃ : Type d₃}

/-- An *IK-bisimulation* between `\IL`-structures `M` and `M'` over `kripkeLanguage K` is an
`IK`-bisimulation between `M.inducedBirel` and `M'.inducedBirel`. -/
def IsILIKBisimulation (M : ILStructure (kripkeLanguage K) W D)
    (M' : ILStructure (kripkeLanguage K) W' D')
    (Z : SetRel (InducedWorld M) (InducedWorld M')) : Prop :=
  IsIKBisimulation M.inducedBirel M'.inducedBirel Z

lemma isILIKBisimulation_def (M : ILStructure (kripkeLanguage K) W D)
    (M' : ILStructure (kripkeLanguage K) W' D') (Z : SetRel (InducedWorld M) (InducedWorld M')) :
    IsILIKBisimulation M M' Z = IsIKBisimulation M.inducedBirel M'.inducedBirel Z := by rfl

variable {M : ILStructure (kripkeLanguage K) W D} {M' : ILStructure (kripkeLanguage K) W' D'}

@[simp, grind =] theorem isILIKBisimulation_iff {Z : SetRel (InducedWorld M) (InducedWorld M')} :
    IsILIKBisimulation M M' Z ↔ IsIKBisimulation M.inducedBirel M'.inducedBirel Z := by rfl

/-- Induced world-element pairs `p` in `M` and `p'` in `M'` are *IK-bisimilar* if they are
`IK`-bisimilar in `M.inducedBirel` and `M'.inducedBirel`. -/
def ILIKBisimilar (M : ILStructure (kripkeLanguage K) W D) (p : InducedWorld M)
    (M' : ILStructure (kripkeLanguage K) W' D') (p' : InducedWorld M') : Prop :=
  IKBisimilar M.inducedBirel p M'.inducedBirel p'

lemma ilIKBisimilar_def (M : ILStructure (kripkeLanguage K) W D) (p : InducedWorld M)
    (M' : ILStructure (kripkeLanguage K) W' D') (p' : InducedWorld M') :
    ILIKBisimilar M p M' p' = IKBisimilar M.inducedBirel p M'.inducedBirel p' := by rfl

@[simp, grind =] theorem ilIKBisimilar_iff {p : InducedWorld M} {p' : InducedWorld M'} :
    ILIKBisimilar M p M' p' ↔ IKBisimilar M.inducedBirel p M'.inducedBirel p' := by rfl

/-- `ILIKBisimilar` is reflexive. -/
theorem ILIKBisimilar.refl (M : ILStructure (kripkeLanguage K) W D) (p : InducedWorld M) :
    ILIKBisimilar M p M p := IKBisimilar.refl M.inducedBirel p

/-- `ILIKBisimilar` is symmetric. -/
theorem ILIKBisimilar.symm {p : InducedWorld M} {p' : InducedWorld M'}
    (h : ILIKBisimilar M p M' p') : ILIKBisimilar M' p' M p := IKBisimilar.symm h

/-- `ILIKBisimilar` is transitive. -/
theorem ILIKBisimilar.trans {M₁ : ILStructure (kripkeLanguage K) W₁ D₁} {p₁ : InducedWorld M₁}
    {M₂ : ILStructure (kripkeLanguage K) W₂ D₂} {p₂ : InducedWorld M₂}
    {M₃ : ILStructure (kripkeLanguage K) W₃ D₃} {p₃ : InducedWorld M₃}
    (h₁₂ : ILIKBisimilar M₁ p₁ M₂ p₂) (h₂₃ : ILIKBisimilar M₂ p₂ M₃ p₃) :
    ILIKBisimilar M₁ p₁ M₃ p₃ := IKBisimilar.trans h₁₂ h₂₃

/-- `ILIKBisimilar` pairs are modally equivalent in the induced birelational models. -/
theorem ILIKBisimilar.modalEquiv {p : InducedWorld M} {p' : InducedWorld M'}
    (h : ILIKBisimilar M p M' p') : M.inducedBirel.ModalEquiv p M'.inducedBirel p' :=
  IKBisimilar.modalEquiv h

/-- `ILIKBisimilar` pairs force the same modal formulas under `ILStructure.ModalForces`. -/
theorem ILIKBisimilar.modalForces_iff [Nontrivial Var] {p : InducedWorld M} {p' : InducedWorld M'}
    (h : ILIKBisimilar M p M' p') (x : Var) (φ : IntModalFormula K) :
    M.ModalForces p.world p.elem x φ ↔ M'.ModalForces p'.world p'.elem x φ := by
  rw [M.modalForces_iff_inducedBirel p.elem_mem x φ,
    M'.modalForces_iff_inducedBirel p'.elem_mem x φ]
  exact IKBisimilar.forces_iff h φ

end ILIKBisimulation

/-! ### Hennessy–Milner Theorem for Modally Saturated Birelational Models -/

section HennessyMilner

variable {K : Type u} {W : Type w} [PartialOrder W] {W' : Type w'} [PartialOrder W']
  {B : BirelationalStructure W K} {B' : BirelationalStructure W' K}

private lemma exists_list_mem_iff {α : Type*} (s : Finset α) :
    ∃ l : List α, ∀ x : α, x ∈ l ↔ x ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | insert a s _ ih => obtain ⟨l, hl⟩ := ih; exact ⟨a :: l, fun x ↦ by simp [hl x]⟩

private lemma separates_theory_iff_modalEquiv (B : BirelationalStructure W K) (v : W)
    (B' : BirelationalStructure W' K) (v' : W') :
    B'.Separates v' {φ | B.Forces v φ} {ψ | ¬ B.Forces v ψ} ↔ B.ModalEquiv v B' v' := by
  rw [BirelationalStructure.separates_iff, BirelationalStructure.modalEquiv_iff]
  refine ⟨fun ⟨hΦ, hΨ⟩ φ ↦ ⟨fun hv ↦ hΦ φ hv, fun hv' ↦ ?_⟩,
    fun h ↦ ⟨fun φ hv ↦ (h φ).mp hv, fun ψ hnv hv' ↦ hnv ((h ψ).mpr hv')⟩⟩
  by_contra hnv; exact hΨ φ hnv hv'

private lemma exists_imp_of_not_finitelySeparableIn_upperSet {v : W} {X : Set W'}
    (hX : IsUpperSet X)
    (hnot : ¬ B'.FinitelySeparableIn X {φ | B.Forces v φ} {ψ | ¬ B.Forces v ψ}) :
    ∃ (φ ψ : IntModalFormula K), B.Forces v φ ∧ ¬ B.Forces v ψ ∧
      ∀ u' ∈ X, B'.Forces u' (φ.imp ψ) := by
  rw [BirelationalStructure.finitelySeparableIn_iff] at hnot; push Not at hnot
  obtain ⟨Φ', Ψ', hΦ', hΨ', hnoSep⟩ := hnot
  obtain ⟨lΦ, hlΦ⟩ := exists_list_mem_iff Φ'; obtain ⟨lΨ, hlΨ⟩ := exists_list_mem_iff Ψ'
  refine ⟨.conjList lΦ, .disjList lΨ,
    BirelationalStructure.forces_conjList.mpr fun α hα ↦ hΦ' ((hlΦ α).mp hα),
    fun h ↦ let ⟨β, hβ, hvβ⟩ := BirelationalStructure.forces_disjList.mp h
      hΨ' ((hlΨ β).mp hβ) hvβ,
    fun u' hu'X ↦ BirelationalStructure.forces_imp.mpr fun s' hu's' hs'φ ↦ ?_⟩
  by_contra hs'ψ
  exact hnoSep (BirelationalStructure.separableIn_iff.mpr
    ⟨s', hX hu's' hu'X, BirelationalStructure.separates_iff.mpr
      ⟨fun α hα ↦ BirelationalStructure.forces_conjList.mp hs'φ α ((hlΦ α).mpr hα),
       fun β hβ hs'β ↦
         hs'ψ (BirelationalStructure.forces_disjList.mpr ⟨β, (hlΨ β).mpr hβ, hs'β⟩)⟩⟩)

private lemma modalEquiv_forth_le (hB' : B'.IsModallySaturated) {w v : W} {w' : W'}
    (hww' : B.ModalEquiv w B' w') (hwv : w ≤ v) : ∃ v' : W', B.ModalEquiv v B' v' ∧ w' ≤ v' := by
  by_contra hno
  have hnotSep : ¬ B'.SeparableIn (Set.Ici w') {φ | B.Forces v φ} {ψ | ¬ B.Forces v ψ} := by
    rw [BirelationalStructure.separableIn_iff]
    exact fun ⟨v', hv'Ici, hsep⟩ ↦
      hno ⟨v', (separates_theory_iff_modalEquiv B v B' v').mp hsep, hv'Ici⟩
  obtain ⟨φ, ψ, hvφ, hnvψ, hX⟩ := exists_imp_of_not_finitelySeparableIn_upperSet
    (IsUpperSet.Ici w')
    (mt (BirelationalStructure.isSaturatedSet_iff.mp (hB'.isSaturatedSet_Ici w') _ _) hnotSep)
  exact hnvψ
    ((BirelationalStructure.forces_imp.mp
      ((BirelationalStructure.modalEquiv_iff.mp hww' (φ.imp ψ)).mpr
        (hX w' (le_rfl : w' ≤ w')))) hwv hvφ)

private lemma modalEquiv_forth_box (hB' : B'.IsModallySaturated) {w v : W} {w' : W'}
    (hww' : B.ModalEquiv w B' w') (hwv : (w, v) ∈ B.rel) :
    ∃ v' : W', B.ModalEquiv v B' v' ∧ (w', v') ∈ B'.relUp := by
  by_contra hno
  have hnotSep : ¬ B'.SeparableIn (B'.relUpSucc w') {φ | B.Forces v φ} {ψ | ¬ B.Forces v ψ} := by
    rw [BirelationalStructure.separableIn_iff]
    exact fun ⟨v', hv'Up, hsep⟩ ↦ hno ⟨v', (separates_theory_iff_modalEquiv B v B' v').mp hsep,
      BirelationalStructure.mem_relUp_iff.mpr
        (BirelationalStructure.mem_relUpSucc_iff.mp hv'Up)⟩
  obtain ⟨φ, ψ, hvφ, hnvψ, hX⟩ := exists_imp_of_not_finitelySeparableIn_upperSet
    (B'.isUpperSet_relUpSucc w')
    (mt (BirelationalStructure.isSaturatedSet_iff.mp
      (hB'.isSaturatedSet_relUpSucc w') _ _) hnotSep)
  have hw'box : B'.Forces w' (φ.imp ψ).box :=
    BirelationalStructure.forces_box_iff_relUpSucc.mpr hX
  exact hnvψ (BirelationalStructure.forces_imp.mp
    (BirelationalStructure.forces_box.mp
      ((BirelationalStructure.modalEquiv_iff.mp hww' (φ.imp ψ).box).mpr hw'box)
      le_rfl hwv) le_rfl hvφ)

private lemma modalEquiv_forth_dia (hB : B.IsModallySaturated) (hB' : B'.IsModallySaturated)
    {w v : W} {w' : W'} (hww' : B.ModalEquiv w B' w') (hwv : (w, v) ∈ B.rel) :
    ∃ (s : W) (s' : W'), v ≤ s ∧ (w', s') ∈ B'.rel ∧ B.ModalEquiv s B' s' := by
  classical
  by_contra hno
  have hex_xi : ∀ s' ∈ B'.relSucc w',
      ∃ ξ : IntModalFormula K, B.Forces v ξ ∧ ¬ B'.Forces s' ξ := fun s' hs' ↦ by
    have hnotSep :
        ¬ B.SeparableIn (Set.Ici v) {φ | B'.Forces s' φ} {ψ | ¬ B'.Forces s' ψ} := by
      rw [BirelationalStructure.separableIn_iff]
      exact fun ⟨s, hsIci, hsep⟩ ↦
        hno ⟨s, s', hsIci, BirelationalStructure.mem_relSucc_iff.mp hs',
          ((separates_theory_iff_modalEquiv B' s' B s).mp hsep).symm⟩
    obtain ⟨φ, ψ, hs'φ, hns'ψ, hX⟩ := exists_imp_of_not_finitelySeparableIn_upperSet
      (IsUpperSet.Ici v)
      (mt (BirelationalStructure.isSaturatedSet_iff.mp (hB.isSaturatedSet_Ici v) _ _) hnotSep)
    exact ⟨φ.imp ψ, hX v (le_rfl : v ≤ v),
      fun hs'imp ↦ hns'ψ ((BirelationalStructure.forces_imp.mp hs'imp) le_rfl hs'φ)⟩
  let ξOf : ∀ s' : B'.relSucc w', IntModalFormula K := fun s' ↦ (hex_xi s'.1 s'.2).choose
  let Ξ : Set (IntModalFormula K) := Set.range ξOf
  have hnotSat : ¬ B'.SatisfiableIn (B'.relSucc w') Ξ := by
    rw [BirelationalStructure.satisfiableIn_iff]
    exact fun ⟨s', hs', hsat⟩ ↦
      (hex_xi s' hs').choose_spec.2 (hsat (ξOf ⟨s', hs'⟩) ⟨⟨s', hs'⟩, rfl⟩)
  have hnotFinSat :=
    mt (BirelationalStructure.isPositivelySaturatedSet_iff.mp
      (hB'.isPositivelySaturatedSet_relSucc w') Ξ) hnotSat
  rw [BirelationalStructure.finitelySatisfiableIn_iff] at hnotFinSat; push Not at hnotFinSat
  obtain ⟨Ξ', hΞ', hrefute⟩ := hnotFinSat
  obtain ⟨lΞ, hlΞ⟩ := exists_list_mem_iff Ξ'
  have hvξ : B.Forces v (.conjList lΞ) := BirelationalStructure.forces_conjList.mpr fun α hα ↦ by
    obtain ⟨s', hs'eq⟩ := hΞ' ((hlΞ α).mp hα)
    exact hs'eq ▸ (hex_xi s'.1 s'.2).choose_spec.1
  obtain ⟨s', hw's', hs'ξ⟩ :=
    BirelationalStructure.forces_dia.mp ((BirelationalStructure.modalEquiv_iff.mp hww'
      (.dia (.conjList lΞ))).mp (BirelationalStructure.forces_dia.mpr ⟨v, hwv, hvξ⟩))
  obtain ⟨α, hαΞ', hns'α⟩ := hrefute s' (BirelationalStructure.mem_relSucc_iff.mpr hw's')
  exact hns'α (BirelationalStructure.forces_conjList.mp hs'ξ α ((hlΞ α).mpr hαΞ'))

/-- Between modally saturated birelational models `B` and `B'`, intuitionistic modal equivalence
`{p : W × W' | B.ModalEquiv p.1 B' p.2}` is an `IK`-bisimulation. -/
theorem isIKBisimulation_modalEquiv (hB : B.IsModallySaturated) (hB' : B'.IsModallySaturated) :
    IsIKBisimulation B B' {p : W × W' | B.ModalEquiv p.1 B' p.2} := by
  intro w w' hww'
  refine ⟨fun p ↦ by
      simpa only [BirelationalStructure.forces_var] using
        BirelationalStructure.modalEquiv_iff.mp hww' (.var p),
    fun _ ↦ modalEquiv_forth_le hB' hww', ?_,
    fun _ ↦ modalEquiv_forth_box hB' hww', ?_, fun _ ↦ modalEquiv_forth_dia hB hB' hww', ?_⟩
  · exact fun _ hle ↦ let ⟨v, h, hle'⟩ := modalEquiv_forth_le hB hww'.symm hle; ⟨v, h.symm, hle'⟩
  · exact fun _ hr ↦ let ⟨v, h, hr'⟩ := modalEquiv_forth_box hB hww'.symm hr; ⟨v, h.symm, hr'⟩
  · exact fun _ hr ↦
      let ⟨s', s, hle, hr', h⟩ := modalEquiv_forth_dia hB' hB hww'.symm hr
      ⟨s', s, hle, hr', h.symm⟩

/-- Hennessy–Milner theorem for modally saturated birelational models: `IK`-bisimilarity coincides
with intuitionistic modal equivalence. -/
theorem ikBisimilar_iff_modalEquiv {w : W} {w' : W'} (hB : B.IsModallySaturated)
    (hB' : B'.IsModallySaturated) : IKBisimilar B w B' w' ↔ B.ModalEquiv w B' w' :=
  ⟨IKBisimilar.modalEquiv, fun h ↦ ⟨{p | B.ModalEquiv p.1 B' p.2},
    isIKBisimulation_modalEquiv hB hB', h⟩⟩

/-- Finite-model Hennessy–Milner corollary: between finite birelational models, `IK`-bisimilarity
coincides with intuitionistic modal equivalence. -/
theorem ikBisimilar_iff_modalEquiv_of_finite [Finite W] [Finite W']
    (B : BirelationalStructure W K) (w : W) (B' : BirelationalStructure W' K) (w' : W') :
    IKBisimilar B w B' w' ↔ B.ModalEquiv w B' w' :=
  ikBisimilar_iff_modalEquiv (.of_finite B) (.of_finite B')

end HennessyMilner

end Papers.arxiv_2606_31879
