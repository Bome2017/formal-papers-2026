module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "Shock wavefronts for parabolic equations with sign-changing diffusivity", arXiv:2604.19595,
   https://arxiv.org/abs/2604.19595. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2604_19595.Generalities

import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Singular First-Order Reduction for Traveling Waves

This module formalizes in Lean with standard axioms the singular first-order reduction of
monotone regular traveling-wave profiles on the active locus $J$.

## Main declarations

- `activeWaveLocus`, `rawFluxProfile`: the open set where $D(\varphi) \ne 0$ and
  $\varphi \notin \{0, \gamma, 1\}$, and the reduced flux profile
  $z(\mu) = D(\mu)\varphi'(\varphi^{-1}(\mu))$.
- `IsRegularTravelingWave.isOpen_activeWaveLocus`,
  `IsRegularTravelingWave.injOn_activeWaveLocus`,
  `IsRegularTravelingWave.rawFluxProfile_eq_deriv_potential`,
  `IsRegularTravelingWave.hasDerivAt_rawFluxProfile`,
  `IsRegularTravelingWave.contDiffOn_rawFluxProfile`: first-order reduction $\dot{z} = -c - Dg/z$.

## Source correspondence

- First-order reduction:
  `activeWaveLocus`, `rawFluxProfile`, `IsRegularTravelingWave.hasDerivAt_rawFluxProfile`.

## Formalization Notes

None in the statements and proofs formalized in this module.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Pointwise Topology

namespace Papers.arxiv_2604_19595

noncomputable section

/-! ### 1. Singular First-Order Reduction -/

/-- The active locus
$J := (I_+ \cup I_-) \setminus \{\xi \in I : \varphi(\xi) \in \{0, \gamma, 1\}\}$
where a monotone regular profile is strictly monotone and smooth. -/
def activeWaveLocus (P : ℝ → ℝ) (γ : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Set ℝ :=
  (posDiffLocus P I φ ∪ negDiffLocus P I φ) \
    {ξ ∈ I | φ ξ = 0 ∨ φ ξ = γ ∨ φ ξ = 1}

theorem activeWaveLocus_def (P : ℝ → ℝ) (γ : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    activeWaveLocus P γ I φ =
      (posDiffLocus P I φ ∪ negDiffLocus P I φ) \
        {ξ ∈ I | φ ξ = 0 ∨ φ ξ = γ ∨ φ ξ = 1} := by rfl

@[simp, grind =]
theorem mem_activeWaveLocus_iff {P : ℝ → ℝ} {γ : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} {ξ : ℝ} :
    ξ ∈ activeWaveLocus P γ I φ ↔
      (ξ ∈ posDiffLocus P I φ ∨ ξ ∈ negDiffLocus P I φ) ∧
        ¬ (ξ ∈ I ∧ (φ ξ = 0 ∨ φ ξ = γ ∨ φ ξ = 1)) := by rfl

/-- The reduced flux profile $z(\mu) := D(\mu)\,\varphi'(\varphi^{-1}(\mu))$ computed on
`activeWaveLocus P γ I φ`. -/
noncomputable def rawFluxProfile (P : ℝ → ℝ) (γ : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (μ : ℝ) : ℝ :=
  diffusivity P μ * deriv φ (Function.invFunOn φ (activeWaveLocus P γ I φ) μ)

theorem rawFluxProfile_def (P : ℝ → ℝ) (γ : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    rawFluxProfile P γ I φ = fun μ ↦
      diffusivity P μ * deriv φ (Function.invFunOn φ (activeWaveLocus P γ I φ) μ) := by rfl

@[simp, grind =]
theorem rawFluxProfile_apply (P : ℝ → ℝ) (γ : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (μ : ℝ) :
    rawFluxProfile P γ I φ μ =
      diffusivity P μ * deriv φ (Function.invFunOn φ (activeWaveLocus P γ I φ) μ) := by rfl

section FirstOrderReduction

variable {P g : ℝ → ℝ} {α γ β : ℝ} {I : Set ℝ} {c : ℝ} {φ : ℝ → ℝ}

lemma mem_contLocus_of_isRegularTravelingWave
    (hreg : IsRegularTravelingWave P g I c φ) {ξ : ℝ} (hξ : ξ ∈ I) :
    ξ ∈ contLocus I φ := by
  have hemp : jumpPoints I φ = ∅ :=
    (hreg.1.2.1.jumpPoints_eq_empty_iff_continuousOn hreg.1.1.isOpen).mpr hreg.2
  refine mem_contLocus_iff.mpr ⟨hξ, fun hj ↦ ?_⟩
  have hmem : ξ ∈ jumpPoints I φ := mem_jumpPoints_iff.mpr ⟨hξ, hj⟩
  rw [hemp] at hmem
  exact hmem

lemma contLocus_eq_of_isRegularTravelingWave
    (hreg : IsRegularTravelingWave P g I c φ) : contLocus I φ = I := by
  ext ξ; exact ⟨fun h ↦ (mem_contLocus_iff.mp h).1,
    fun h ↦ mem_contLocus_of_isRegularTravelingWave hreg h⟩

lemma activeWaveLocus_subset_pos_union_neg :
    activeWaveLocus P γ I φ ⊆ posDiffLocus P I φ ∪ negDiffLocus P I φ :=
  Set.sdiff_subset

lemma activeWaveLocus_subset_regLocus :
    activeWaveLocus P γ I φ ⊆ regLocus P I φ := by
  intro ξ hξ
  rcases (activeWaveLocus_subset_pos_union_neg hξ) with hp | hn
  · exact mem_regLocus_iff.mpr (Or.inl (Or.inr hp))
  · exact mem_regLocus_iff.mpr (Or.inr hn)

lemma activeWaveLocus_subset_domain :
    activeWaveLocus P γ I φ ⊆ I :=
  fun _ hξ ↦
    (mem_contLocus_iff.mp (regLocus_subset_contLocus (activeWaveLocus_subset_regLocus hξ))).1

lemma mem_pos_union_neg_iff_mem_I_and_diffusivity_ne_zero
    (hreg : IsRegularTravelingWave P g I c φ) {ξ : ℝ} :
    ξ ∈ posDiffLocus P I φ ∪ negDiffLocus P I φ ↔ ξ ∈ I ∧ diffusivity P (φ ξ) ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hξI, hD⟩ ↦ ?_⟩
  · rcases h with hp | hn
    · exact ⟨(mem_contLocus_iff.mp (mem_posDiffLocus_iff.mp hp).1).1,
        (mem_posDiffLocus_iff.mp hp).2.ne'⟩
    · exact ⟨(mem_contLocus_iff.mp (mem_negDiffLocus_iff.mp hn).1).1,
        (mem_negDiffLocus_iff.mp hn).2.ne⟩
  · have hξc := mem_contLocus_of_isRegularTravelingWave hreg hξI
    rcases lt_or_gt_of_ne hD with hneg | hpos
    · exact Or.inr ⟨hξc, hneg⟩
    · exact Or.inl ⟨hξc, hpos⟩

theorem IsRegularTravelingWave.isOpen_activeWaveLocus
    (hR : IsConditionR P g) (hreg : IsRegularTravelingWave P g I c φ) :
    IsOpen (activeWaveLocus P γ I φ) := by
  have hU : IsOpen (posDiffLocus P I φ ∪ negDiffLocus P I φ) :=
    (isOpen_posDiffLocus hreg.1.1.isOpen hreg.1.2.1 hR.1).union
      (isOpen_negDiffLocus hreg.1.1.isOpen hreg.1.2.1 hR.1)
  rw [isOpen_iff_mem_nhds]
  intro ξ hξ
  have hξU : ξ ∈ posDiffLocus P I φ ∪ negDiffLocus P I φ :=
    activeWaveLocus_subset_pos_union_neg hξ
  have hξ_not : ¬ (ξ ∈ I ∧ (φ ξ = 0 ∨ φ ξ = γ ∨ φ ξ = 1)) :=
    (mem_activeWaveLocus_iff.mp hξ).2
  have hξI : ξ ∈ I := activeWaveLocus_subset_domain hξ
  have hξ_ne : φ ξ ∉ ({0, γ, 1} : Set ℝ) := by
    intro hmem
    apply hξ_not
    refine ⟨hξI, ?_⟩
    simpa [mem_insert_iff, mem_singleton_iff] using hmem
  have hfin : IsClosed ({0, γ, 1} : Set ℝ) :=
    isClosed_singleton.union (isClosed_singleton.union isClosed_singleton)
  have hpre : φ ⁻¹' ({0, γ, 1} : Set ℝ)ᶜ ∈ 𝓝 ξ :=
    (hreg.2.continuousAt (hreg.1.1.isOpen.mem_nhds hξI)).preimage_mem_nhds
      (hfin.isOpen_compl.mem_nhds hξ_ne)
  filter_upwards [hU.mem_nhds hξU, hpre] with x hxU hxnot
  exact mem_activeWaveLocus_iff.mpr ⟨hxU, fun hbad ↦
    hxnot (by simpa [mem_insert_iff, mem_singleton_iff] using hbad.2)⟩

theorem IsRegularTravelingWave.image_activeWaveLocus_subset
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondP : IsConditionP P α β) (hreg : IsRegularTravelingWave P g I c φ) :
    φ '' activeWaveLocus P γ I φ ⊆ Ioo 0 α ∪ Ioo α γ ∪ Ioo γ β ∪ Ioo β 1 := by
  rintro _ ⟨ξ, hξ, rfl⟩
  have hξI : ξ ∈ I := activeWaveLocus_subset_domain hξ
  have hmem := hreg.1.2.1.1 ξ hξI
  have hD : diffusivity P (φ ξ) ≠ 0 :=
    (mem_pos_union_neg_iff_mem_I_and_diffusivity_ne_zero hreg).mp
      (activeWaveLocus_subset_pos_union_neg hξ) |>.2
  have hne : φ ξ ≠ 0 ∧ φ ξ ≠ γ ∧ φ ξ ≠ 1 := by
    refine ⟨fun h ↦ hξ.2 ⟨hξI, Or.inl h⟩, fun h ↦ hξ.2 ⟨hξI, Or.inr (Or.inl h)⟩,
      fun h ↦ hξ.2 ⟨hξI, Or.inr (Or.inr h)⟩⟩
  have h0 : 0 < φ ξ := lt_of_le_of_ne hmem.1 hne.1.symm
  have h1 : φ ξ < 1 := lt_of_le_of_ne hmem.2 hne.2.2
  have hne_ab : φ ξ ≠ α ∧ φ ξ ≠ β := by
    have hiff := diffusivity_eq_zero_iff_of_mem_Ioo hR.1 hord.1 (hord.2.1.trans hord.2.2.1)
      hord.2.2.2 hcondP ⟨h0, h1⟩
    exact ⟨fun ha ↦ hD (hiff.mpr (Or.inl ha)), fun hb ↦ hD (hiff.mpr (Or.inr hb))⟩
  rcases lt_or_gt_of_ne hne_ab.1 with hltα | hgtα
  · exact Or.inl (Or.inl (Or.inl ⟨h0, hltα⟩))
  · rcases lt_or_gt_of_ne hne.2.1 with hltγ | hgtγ
    · exact Or.inl (Or.inl (Or.inr ⟨hgtα, hltγ⟩))
    · rcases lt_or_gt_of_ne hne_ab.2 with hltβ | hgtβ
      · exact Or.inl (Or.inr ⟨hgtγ, hltβ⟩)
      · exact Or.inr ⟨hgtβ, h1⟩

lemma reaction_ne_zero_of_mem_activeWaveLocus
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondG : IsConditionG g γ) (hreg : IsRegularTravelingWave P g I c φ)
    {ξ : ℝ} (hξ : ξ ∈ activeWaveLocus P γ I φ) : g (φ ξ) ≠ 0 := by
  have hξI := activeWaveLocus_subset_domain hξ
  have hmem := hreg.1.2.1.1 ξ hξI
  have hne : φ ξ ≠ 0 ∧ φ ξ ≠ γ ∧ φ ξ ≠ 1 :=
    ⟨fun h ↦ hξ.2 ⟨hξI, Or.inl h⟩, fun h ↦ hξ.2 ⟨hξI, Or.inr (Or.inl h)⟩,
      fun h ↦ hξ.2 ⟨hξI, Or.inr (Or.inr h)⟩⟩
  intro hg0
  rcases (hcondG.eq_zero_iff_of_mem_Icc hR.2.1 (hord.1.trans hord.2.1)
    (hord.2.2.1.trans hord.2.2.2) hmem).mp hg0 with h | h | h
  · exact hne.1 h
  · exact hne.2.1 h
  · exact hne.2.2 h

theorem IsRegularTravelingWave.strictMonoOn_activeWaveLocus_of_monotoneOn
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondG : IsConditionG g γ) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I) :
    StrictMonoOn φ (activeWaveLocus P γ I φ) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  have h1 := hmono (activeWaveLocus_subset_domain hξ₁) (activeWaveLocus_subset_domain hξ₂) hlt.le
  refine lt_of_le_of_ne h1 fun heq ↦ ?_
  have hgne := reaction_ne_zero_of_mem_activeWaveLocus hR hord hcondG hreg hξ₁
  have hsub := hreg.1.subsingleton_levelSet_of_reaction_ne_zero (Or.inl hmono) hgne
  exact hlt.ne (hsub ⟨activeWaveLocus_subset_domain hξ₁, rfl⟩
    ⟨activeWaveLocus_subset_domain hξ₂, heq.symm⟩)

theorem IsRegularTravelingWave.strictAntiOn_activeWaveLocus_of_antitoneOn
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondG : IsConditionG g γ) (hreg : IsRegularTravelingWave P g I c φ)
    (hanti : AntitoneOn φ I) :
    StrictAntiOn φ (activeWaveLocus P γ I φ) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  have h1 := hanti (activeWaveLocus_subset_domain hξ₁) (activeWaveLocus_subset_domain hξ₂) hlt.le
  refine lt_of_le_of_ne h1 fun heq ↦ ?_
  have hgne := reaction_ne_zero_of_mem_activeWaveLocus hR hord hcondG hreg hξ₂
  have hsub := hreg.1.subsingleton_levelSet_of_reaction_ne_zero (Or.inr hanti) hgne
  exact hlt.ne (hsub ⟨activeWaveLocus_subset_domain hξ₁, heq.symm⟩
    ⟨activeWaveLocus_subset_domain hξ₂, rfl⟩)

theorem IsRegularTravelingWave.injOn_activeWaveLocus
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondG : IsConditionG g γ) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I) :
    InjOn φ (activeWaveLocus P γ I φ) := by
  rcases hmono with hm | ha
  · exact (hreg.strictMonoOn_activeWaveLocus_of_monotoneOn hR hord hcondG hm).injOn
  · exact (hreg.strictAntiOn_activeWaveLocus_of_antitoneOn hR hord hcondG ha).injOn

theorem IsRegularTravelingWave.isOpen_image_activeWaveLocus
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondG : IsConditionG g γ) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I) :
    IsOpen (φ '' activeWaveLocus P γ I φ) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨ξ, hξ, rfl⟩
  have hJ := hreg.isOpen_activeWaveLocus hR (γ := γ)
  obtain ⟨r, hr, hsub_Icc⟩ := exists_Icc_subset_of_isOpen hJ hξ
  have hcont : ContinuousOn φ (Icc (ξ - r) (ξ + r)) :=
    hreg.2.mono (hsub_Icc.trans activeWaveLocus_subset_domain)
  rcases hmono with hm | ha
  · have hsm : StrictMonoOn φ (Icc (ξ - r) (ξ + r)) :=
      (hreg.strictMonoOn_activeWaveLocus_of_monotoneOn hR hord hcondG hm).mono hsub_Icc
    have him : φ '' Ioo (ξ - r) (ξ + r) = Ioo (φ (ξ - r)) (φ (ξ + r)) :=
      hcont.image_Ioo_of_strictMonoOn (by linarith) hsm
    have hmem : φ ξ ∈ Ioo (φ (ξ - r)) (φ (ξ + r)) := by
      rw [← him]
      exact ⟨ξ, ⟨by linarith, by linarith⟩, rfl⟩
    refine Filter.mem_of_superset (Ioo_mem_nhds hmem.1 hmem.2) ?_
    rw [← him]
    exact image_mono (Ioo_subset_Icc_self.trans hsub_Icc)
  · have hsa : StrictAntiOn φ (Icc (ξ - r) (ξ + r)) :=
      (hreg.strictAntiOn_activeWaveLocus_of_antitoneOn hR hord hcondG ha).mono hsub_Icc
    have him : φ '' Ioo (ξ - r) (ξ + r) = Ioo (φ (ξ + r)) (φ (ξ - r)) :=
      hcont.image_Ioo_of_strictAntiOn (by linarith) hsa
    have hmem : φ ξ ∈ Ioo (φ (ξ + r)) (φ (ξ - r)) := by
      rw [← him]
      exact ⟨ξ, ⟨by linarith, by linarith⟩, rfl⟩
    refine Filter.mem_of_superset (Ioo_mem_nhds hmem.1 hmem.2) ?_
    rw [← him]
    exact image_mono (Ioo_subset_Icc_self.trans hsub_Icc)

theorem IsRegularTravelingWave.rawFluxProfile_eq_deriv_potential
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondG : IsConditionG g γ) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I)
    {ξ : ℝ} (hξ : ξ ∈ activeWaveLocus P γ I φ) :
    rawFluxProfile P γ I φ (φ ξ) = deriv (P ∘ φ) ξ ∧ rawFluxProfile P γ I φ (φ ξ) ≠ 0 := by
  have hinj := hreg.injOn_activeWaveLocus hR hord hcondG hmono (γ := γ)
  have hinv : Function.invFunOn φ (activeWaveLocus P γ I φ) (φ ξ) = ξ :=
    hinj.leftInvOn_invFunOn hξ
  have hchain := hreg.1.deriv_potential_comp_eq_of_mem_regLocus hR
    (activeWaveLocus_subset_regLocus hξ)
  rw [rawFluxProfile_apply, hinv, ← hchain]
  refine ⟨rfl, ?_⟩
  rw [hchain]
  have hD : diffusivity P (φ ξ) ≠ 0 :=
    (mem_pos_union_neg_iff_mem_I_and_diffusivity_ne_zero hreg).mp
      (activeWaveLocus_subset_pos_union_neg hξ) |>.2
  have hdφ : deriv φ ξ ≠ 0 :=
    hreg.1.deriv_ne_zero_of_reaction_ne_zero hR hmono
      (activeWaveLocus_subset_pos_union_neg hξ)
      (reaction_ne_zero_of_mem_activeWaveLocus hR hord hcondG hreg hξ)
  exact mul_ne_zero hD hdφ

theorem IsRegularTravelingWave.sign_rawFluxProfile_of_monotoneOn
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondG : IsConditionG g γ) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I) {ξ : ℝ} (hξ : ξ ∈ activeWaveLocus P γ I φ) :
    Real.sign (rawFluxProfile P γ I φ (φ ξ)) = Real.sign (diffusivity P (φ ξ)) := by
  have hinj := hreg.injOn_activeWaveLocus hR hord hcondG (Or.inl hmono) (γ := γ)
  have hdφ_pos : 0 < deriv φ ξ :=
    hreg.1.deriv_pos_of_monotoneOn hR hmono (activeWaveLocus_subset_pos_union_neg hξ)
      (reaction_ne_zero_of_mem_activeWaveLocus hR hord hcondG hreg hξ)
  rw [rawFluxProfile_apply, hinj.leftInvOn_invFunOn hξ]
  rcases activeWaveLocus_subset_pos_union_neg hξ with hp | hn
  · have hD := (mem_posDiffLocus_iff.mp hp).2
    rw [Real.sign_of_pos (mul_pos hD hdφ_pos), Real.sign_of_pos hD]
  · have hD := (mem_negDiffLocus_iff.mp hn).2
    rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hD hdφ_pos), Real.sign_of_neg hD]

theorem IsRegularTravelingWave.sign_rawFluxProfile_of_antitoneOn
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondG : IsConditionG g γ) (hreg : IsRegularTravelingWave P g I c φ)
    (hanti : AntitoneOn φ I) {ξ : ℝ} (hξ : ξ ∈ activeWaveLocus P γ I φ) :
    Real.sign (rawFluxProfile P γ I φ (φ ξ)) = -Real.sign (diffusivity P (φ ξ)) := by
  have hinj := hreg.injOn_activeWaveLocus hR hord hcondG (Or.inr hanti) (γ := γ)
  have hdφ_neg : deriv φ ξ < 0 :=
    hreg.1.deriv_neg_of_antitoneOn hR hanti (activeWaveLocus_subset_pos_union_neg hξ)
      (reaction_ne_zero_of_mem_activeWaveLocus hR hord hcondG hreg hξ)
  rw [rawFluxProfile_apply, hinj.leftInvOn_invFunOn hξ]
  rcases activeWaveLocus_subset_pos_union_neg hξ with hp | hn
  · have hD := (mem_posDiffLocus_iff.mp hp).2
    rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hD hdφ_neg), Real.sign_of_pos hD]
  · have hD := (mem_negDiffLocus_iff.mp hn).2
    rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hD hdφ_neg), Real.sign_of_neg hD, neg_neg]

private lemma invFunOn_activeWaveLocus_continuousAt
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondG : IsConditionG g γ) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I) {ξ : ℝ} (hξ : ξ ∈ activeWaveLocus P γ I φ) :
    ContinuousAt (Function.invFunOn φ (activeWaveLocus P γ I φ)) (φ ξ) := by
  have hJ := hreg.isOpen_activeWaveLocus hR (γ := γ)
  have hinj := hreg.injOn_activeWaveLocus hR hord hcondG hmono (γ := γ)
  obtain ⟨r, hr, hsub_Icc⟩ := exists_Icc_subset_of_isOpen hJ hξ
  have hcont : ContinuousOn φ (Icc (ξ - r) (ξ + r)) :=
    hreg.2.mono (hsub_Icc.trans activeWaveLocus_subset_domain)
  have hinv_eq : EqOn (Function.invFunOn φ (activeWaveLocus P γ I φ))
      (Function.invFunOn φ (Icc (ξ - r) (ξ + r))) (φ '' Ioo (ξ - r) (ξ + r)) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxIcc : x ∈ Icc (ξ - r) (ξ + r) := Ioo_subset_Icc_self hx
    rw [hinj.leftInvOn_invFunOn (hsub_Icc hxIcc),
      (hinj.mono hsub_Icc).leftInvOn_invFunOn hxIcc]
  have him_nhds : φ '' Ioo (ξ - r) (ξ + r) ∈ 𝓝 (φ ξ) := by
    have hmem_l : ξ - r ∈ Icc (ξ - r) (ξ + r) := left_mem_Icc.mpr (by linarith)
    have hmem_m : ξ ∈ Icc (ξ - r) (ξ + r) := ⟨by linarith, by linarith⟩
    have hmem_r : ξ + r ∈ Icc (ξ - r) (ξ + r) := right_mem_Icc.mpr (by linarith)
    rcases hmono with hm | ha
    · have hsm := (hreg.strictMonoOn_activeWaveLocus_of_monotoneOn hR hord hcondG hm).mono hsub_Icc
      rw [hcont.image_Ioo_of_strictMonoOn (by linarith) hsm]
      exact Ioo_mem_nhds (hsm hmem_l hmem_m (by linarith)) (hsm hmem_m hmem_r (by linarith))
    · have hsa := (hreg.strictAntiOn_activeWaveLocus_of_antitoneOn hR hord hcondG ha).mono hsub_Icc
      rw [hcont.image_Ioo_of_strictAntiOn (by linarith) hsa]
      exact Ioo_mem_nhds (hsa hmem_m hmem_r (by linarith)) (hsa hmem_l hmem_m (by linarith))
  have hcomp_cont : ContinuousOn (Function.invFunOn φ (Icc (ξ - r) (ξ + r)))
      (φ '' Icc (ξ - r) (ξ + r)) := by
    have : CompactSpace (Icc (ξ - r) (ξ + r)) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hinj_Icc := hinj.mono hsub_Icc
    let e : Icc (ξ - r) (ξ + r) ≃ φ '' Icc (ξ - r) (ξ + r) :=
      Equiv.Set.imageOfInjOn φ (Icc (ξ - r) (ξ + r)) hinj_Icc
    have he_cont : Continuous e := Continuous.subtype_mk
      (hcont.comp_continuous continuous_subtype_val fun x ↦ x.2) _
    let h := Continuous.homeoOfEquivCompactToT2 he_cont
    rw [continuousOn_iff_continuous_domRestrict]
    convert (continuous_subtype_val.comp h.symm.continuous) using 1
    ext ⟨μ, hμ⟩
    refine hinj_Icc ((surjOn_image φ (Icc (ξ - r) (ξ + r))).mapsTo_invFunOn hμ)
      (h.symm ⟨μ, hμ⟩).2 ?_
    rw [(surjOn_image φ (Icc (ξ - r) (ξ + r))).rightInvOn_invFunOn hμ]
    have h1 : (h (h.symm ⟨μ, hμ⟩) : ℝ) = μ := by
      change ((h.toEquiv (h.toEquiv.symm ⟨μ, hμ⟩) : φ '' Icc (ξ - r) (ξ + r)) : ℝ) = μ
      rw [Equiv.apply_symm_apply]
    exact h1.symm
  have hc_sub : ContinuousAt (Function.invFunOn φ (Icc (ξ - r) (ξ + r))) (φ ξ) :=
    hcomp_cont.continuousAt (Filter.mem_of_superset him_nhds (image_mono Ioo_subset_Icc_self))
  exact hc_sub.congr (Filter.eventuallyEq_of_mem him_nhds hinv_eq).symm

private lemma hasDerivAt_invFunOn_activeWaveLocus
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondG : IsConditionG g γ) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I) {ξ : ℝ} (hξ : ξ ∈ activeWaveLocus P γ I φ) :
    HasDerivAt (Function.invFunOn φ (activeWaveLocus P γ I φ)) (deriv φ ξ)⁻¹ (φ ξ) := by
  have hinj := hreg.injOn_activeWaveLocus hR hord hcondG hmono (γ := γ)
  have hφ_c2 := hreg.1.contDiffOn_regLocus hR
  have hξ_reg := activeWaveLocus_subset_regLocus hξ
  have hφ_hd : HasDerivAt φ (deriv φ ξ) ξ :=
    (((hφ_c2.differentiableOn (by simp)) ξ hξ_reg).differentiableAt
      ((isOpen_regLocus hreg.1.1.isOpen hreg.1.2.1 hR.1).mem_nhds hξ_reg)).hasDerivAt
  have hdφ_ne : deriv φ ξ ≠ 0 :=
    hreg.1.deriv_ne_zero_of_reaction_ne_zero hR hmono
      (activeWaveLocus_subset_pos_union_neg hξ)
      (reaction_ne_zero_of_mem_activeWaveLocus hR hord hcondG hreg hξ)
  have hcont_inv := invFunOn_activeWaveLocus_continuousAt hR hord hcondG hreg hmono hξ
  have hinv_pt : Function.invFunOn φ (activeWaveLocus P γ I φ) (φ ξ) = ξ :=
    hinj.leftInvOn_invFunOn hξ
  have hfg : ∀ᶠ μ in 𝓝 (φ ξ),
      φ (Function.invFunOn φ (activeWaveLocus P γ I φ) μ) = μ := by
    have him_open := hreg.isOpen_image_activeWaveLocus hR hord hcondG hmono (γ := γ)
    filter_upwards [him_open.mem_nhds (mem_image_of_mem φ hξ)] with μ hμ
    exact (surjOn_image φ (activeWaveLocus P γ I φ)).rightInvOn_invFunOn hμ
  have hφ_hd' : HasDerivAt φ (deriv φ ξ)
      (Function.invFunOn φ (activeWaveLocus P γ I φ) (φ ξ)) := by
    rw [hinv_pt]; exact hφ_hd
  exact hφ_hd'.of_local_left_inverse hcont_inv hdφ_ne hfg

theorem IsRegularTravelingWave.hasDerivAt_rawFluxProfile
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondG : IsConditionG g γ) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I)
    {μ : ℝ} (hμ : μ ∈ φ '' activeWaveLocus P γ I φ) :
    HasDerivAt (rawFluxProfile P γ I φ)
      (-c - diffusivity P μ * g μ / rawFluxProfile P γ I φ μ) μ := by
  obtain ⟨ξ, hξ, rfl⟩ := hμ
  have hξ_reg := activeWaveLocus_subset_regLocus hξ
  have hPφ_c2 := hreg.1.contDiffOn_potential_comp_regLocus hR
  have hreg_open := isOpen_regLocus hreg.1.1.isOpen hreg.1.2.1 hR.1
  have hdPφ_c1 : ContDiffOn ℝ 1 (deriv (P ∘ φ)) (regLocus P I φ) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hreg_open] at hPφ_c2
    exact hPφ_c2.2.2
  have hdPφ_at : HasDerivAt (deriv (P ∘ φ)) (iteratedDeriv 2 (P ∘ φ) ξ) ξ := by
    have hda := ((hdPφ_c1.differentiableOn one_ne_zero) ξ hξ_reg).differentiableAt
      (hreg_open.mem_nhds hξ_reg) |>.hasDerivAt
    have heq : iteratedDeriv 2 (P ∘ φ) ξ = deriv (deriv (P ∘ φ)) ξ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [heq]
  have hode := hreg.1.ode_of_mem_regLocus hR hξ_reg
  have hinv_hd := hasDerivAt_invFunOn_activeWaveLocus hR hord hcondG hreg hmono hξ
  have hinj := hreg.injOn_activeWaveLocus hR hord hcondG hmono (γ := γ)
  have him_open := hreg.isOpen_image_activeWaveLocus hR hord hcondG hmono (γ := γ)
  have hinv_pt : Function.invFunOn φ (activeWaveLocus P γ I φ) (φ ξ) = ξ :=
    hinj.leftInvOn_invFunOn hξ
  have hcomp_hd : HasDerivAt
      (fun μ ↦ deriv (P ∘ φ) (Function.invFunOn φ (activeWaveLocus P γ I φ) μ))
      (iteratedDeriv 2 (P ∘ φ) ξ * (deriv φ ξ)⁻¹) (φ ξ) := by
    have hd1 : HasDerivAt (deriv (P ∘ φ)) (iteratedDeriv 2 (P ∘ φ) ξ)
        (Function.invFunOn φ (activeWaveLocus P γ I φ) (φ ξ)) := by
      rwa [hinv_pt]
    exact hd1.comp (φ ξ) hinv_hd
  have hev_eq : rawFluxProfile P γ I φ =ᶠ[𝓝 (φ ξ)]
      fun μ ↦ deriv (P ∘ φ) (Function.invFunOn φ (activeWaveLocus P γ I φ) μ) := by
    filter_upwards [him_open.mem_nhds (mem_image_of_mem φ hξ)] with μ hμ'
    obtain ⟨x, hx, rfl⟩ := hμ'
    rw [hinj.leftInvOn_invFunOn hx]
    exact (hreg.rawFluxProfile_eq_deriv_potential hR hord hcondG hmono hx).1
  have hdφ_ne : deriv φ ξ ≠ 0 :=
    hreg.1.deriv_ne_zero_of_reaction_ne_zero hR hmono
      (activeWaveLocus_subset_pos_union_neg hξ)
      (reaction_ne_zero_of_mem_activeWaveLocus hR hord hcondG hreg hξ)
  have hD_ne : diffusivity P (φ ξ) ≠ 0 :=
    (mem_pos_union_neg_iff_mem_I_and_diffusivity_ne_zero hreg).mp
      (activeWaveLocus_subset_pos_union_neg hξ) |>.2
  have hchain := hreg.1.deriv_potential_comp_eq_of_mem_regLocus hR hξ_reg
  have hz_eq := (hreg.rawFluxProfile_eq_deriv_potential hR hord hcondG hmono hξ).1
  have hz_ne := (hreg.rawFluxProfile_eq_deriv_potential hR hord hcondG hmono hξ).2
  refine (hcomp_hd.congr_of_eventuallyEq hev_eq).congr_deriv ?_
  have h2 : iteratedDeriv 2 (P ∘ φ) ξ = -(c * deriv φ ξ + g (φ ξ)) := by linarith
  rw [h2, hz_eq, hchain]
  field_simp [hdφ_ne, hD_ne, hz_ne]
  ring

theorem IsRegularTravelingWave.contDiffOn_rawFluxProfile
    (hR : IsConditionR P g) (hord : IsOrderedThresholds α γ β)
    (hcondG : IsConditionG g γ) (hreg : IsRegularTravelingWave P g I c φ)
    (hmono : MonotoneOn φ I ∨ AntitoneOn φ I) :
    ContDiffOn ℝ 1 (rawFluxProfile P γ I φ) (φ '' activeWaveLocus P γ I φ) := by
  have him_open := hreg.isOpen_image_activeWaveLocus hR hord hcondG hmono (γ := γ)
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen him_open]
  refine ⟨fun μ hμ ↦
      (hreg.hasDerivAt_rawFluxProfile hR hord hcondG hmono hμ).differentiableAt
        |>.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  have hcont_z : ContinuousOn (rawFluxProfile P γ I φ) (φ '' activeWaveLocus P γ I φ) :=
    fun μ hμ ↦
      (hreg.hasDerivAt_rawFluxProfile hR hord hcondG hmono hμ).continuousAt.continuousWithinAt
  have hsub_Icc : φ '' activeWaveLocus P γ I φ ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hreg.1.2.1.1 ξ (activeWaveLocus_subset_domain hξ)
  have hcont_D : ContinuousOn (diffusivity P) (φ '' activeWaveLocus P γ I φ) :=
    (continuousOn_diffusivity hR.1).mono hsub_Icc
  have hcont_g : ContinuousOn g (φ '' activeWaveLocus P γ I φ) :=
    hR.2.1.mono hsub_Icc
  have hne : ∀ μ ∈ φ '' activeWaveLocus P γ I φ, rawFluxProfile P γ I φ μ ≠ 0 := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact (hreg.rawFluxProfile_eq_deriv_potential hR hord hcondG hmono hξ).2
  have hcont_rhs : ContinuousOn
      (fun μ ↦ -c - diffusivity P μ * g μ / rawFluxProfile P γ I φ μ)
      (φ '' activeWaveLocus P γ I φ) :=
    continuousOn_const.sub ((hcont_D.mul hcont_g).div hcont_z hne)
  exact hcont_rhs.congr fun μ hμ ↦
    (hreg.hasDerivAt_rawFluxProfile hR hord hcondG hmono hμ).deriv

end FirstOrderReduction

end

end Papers.arxiv_2604_19595
