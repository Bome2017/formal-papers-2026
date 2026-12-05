/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization by Google DeepMind / The Formal Papers
   contributors) from: Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, "A note on
   the convergence of the eigenvalues in a subdomain to the continuous spectrum",
   arXiv:2607.08433v1, https://arxiv.org/abs/2607.08433. Original paper copyright (c) 2026
   Miroslav Bulíček, Bjørn Fredrik Nielsen, Zdeněk Strakoš, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08433.MainTheorem
public import Papers.arxiv_2607_08433.SwapConjugation

/-!
# Spectral Inclusion Under Interchanged Diagonal Ordering

This module formalizes the symmetric counterpart of Lemma 1 in `arXiv:2607.08433` (line 274):
when `\sup_{(x,y)\in\Omega} \kappa_2(x,y) < \inf_{(x,y)\in\Omega} \kappa_1(x,y)`, the closed
interval `[\sup_{(x,y)\in\Omega} \kappa_2(x,y), \inf_{(x,y)\in\Omega} \kappa_1(x,y)]` belongs to
`\mathrm{sp}(\mathcal{L}^{-1}\mathcal{A})`.

The proof conjugates the preconditioned operator `\mathcal{L}^{-1}\mathcal{A}` on `\Omega` by the
isometric coordinate swap `(x, y) \mapsto (y, x)` on `\mathbb{R}^2`, reducing directly to
`lemma_constant` on the reflected domain.

## Main declarations

* `Papers.arxiv_2607_08433.lemma_constant_swap`: closed interval inclusion in
  `\mathrm{sp}(\mathcal{L}^{-1}\mathcal{A})` under interchanged diagonal roles
  `\sup_\Omega \kappa_2 < \inf_\Omega \kappa_1`.

## Source correspondence

* `arxiv_version.tex` (`arXiv:2607.08433v1`):
  Section 3 (`\label{lemma:constant}`, line 274).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_08433

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Real Topology

/-- **Swapped-roles Main Lemma (`\label{lemma:constant}`, line 274)**:
when `\kappa_1, \kappa_2` are bounded Lebesgue measurable functions on `\Omega` that are constant
on a nonempty open subdomain `S \le \Omega` and satisfy
`\sup_{(x,y)\in\Omega} \kappa_2(x,y) < \inf_{(x,y)\in\Omega} \kappa_1(x,y)`, the closed interval
`[\sup_{(x,y)\in\Omega} \kappa_2(x,y), \inf_{(x,y)\in\Omega} \kappa_1(x,y)]` lies in
`\mathrm{sp}(\mathcal{L}^{-1}\mathcal{A})`. -/
theorem lemma_constant_swap
    {Ω S : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {κ₁ κ₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hκ₁_meas : AEStronglyMeasurable κ₁ (volume.restrict Ω))
    (hκ₂_meas : AEStronglyMeasurable κ₂ (volume.restrict Ω))
    (hκ₁_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |κ₁ x| ≤ M)
    (hκ₂_bound : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), |κ₂ x| ≤ M)
    {k₁ k₂ x₀ y₀ : ℝ}
    (hS : S ≤ Ω)
    (hp₀ : (!₂[x₀, y₀] : EuclideanSpace ℝ (Fin 2)) ∈ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hκ₁_const : ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₁ p = k₁)
    (hκ₂_const : ∀ p ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), κ₂ p = k₂)
    (hgap : sSup (κ₂ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) <
      sInf (κ₁ '' (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    Icc (sSup (κ₂ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
        (sInf (κ₁ '' (Ω : Set (EuclideanSpace ℝ (Fin 2))))) ⊆
      spectrum ℝ (preconditionedOp hΩ
        (memLp_energyIntegrand_diagTensor hM hκ₁_meas hκ₂_meas hκ₁_bound hκ₂_bound)) := by
  let Ω' : Opens (EuclideanSpace ℝ (Fin 2)) := swapOpens Ω
  let S' : Opens (EuclideanSpace ℝ (Fin 2)) := swapOpens S
  let κ₁' : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ κ₂ (swapCoords p)
  let κ₂' : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ κ₁ (swapCoords p)
  have hΩ' : IsBounded (Ω' : Set (EuclideanSpace ℝ (Fin 2))) :=
    isBounded_swapOpens hΩ
  have hS' : S' ≤ Ω' := fun p hp ↦
    mem_swapOpens_iff.mpr (SetLike.coe_subset_coe.mpr hS (mem_swapOpens_iff.mp hp))
  have hqmp : QuasiMeasurePreserving swapCoords
      (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin 2))))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hmp : MeasurePreserving swapCoords
        (volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin 2))))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have hpre : (Ω' : Set (EuclideanSpace ℝ (Fin 2))) =
          swapCoords ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
        coe_swapOpens_eq_preimage Ω
      exact (congrArg (volume.restrict ·) hpre) ▸
        swapCoords.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
    exact hmp.quasiMeasurePreserving
  have hκ₁'_meas : AEStronglyMeasurable κ₁' (volume.restrict Ω') :=
    hκ₂_meas.comp_quasiMeasurePreserving hqmp
  have hκ₂'_meas : AEStronglyMeasurable κ₂' (volume.restrict Ω') :=
    hκ₁_meas.comp_quasiMeasurePreserving hqmp
  have hκ₁'_bound : ∀ p ∈ (Ω' : Set (EuclideanSpace ℝ (Fin 2))), |κ₁' p| ≤ M := fun p hp ↦
    hκ₂_bound (swapCoords p) (mem_swapOpens_iff.mp hp)
  have hκ₂'_bound : ∀ p ∈ (Ω' : Set (EuclideanSpace ℝ (Fin 2))), |κ₂' p| ≤ M := fun p hp ↦
    hκ₁_bound (swapCoords p) (mem_swapOpens_iff.mp hp)
  have hp₀' : (!₂[y₀, x₀] : EuclideanSpace ℝ (Fin 2)) ∈
      (S' : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_swapOpens_iff]
    convert hp₀ using 1
    ext i; fin_cases i <;> simp
  have hκ₁'_const : ∀ p ∈ (S' : Set (EuclideanSpace ℝ (Fin 2))), κ₁' p = k₂ := fun p hp ↦
    hκ₂_const (swapCoords p) (mem_swapOpens_iff.mp hp)
  have hκ₂'_const : ∀ p ∈ (S' : Set (EuclideanSpace ℝ (Fin 2))), κ₂' p = k₁ := fun p hp ↦
    hκ₁_const (swapCoords p) (mem_swapOpens_iff.mp hp)
  have himg1 : κ₁' '' (Ω' : Set (EuclideanSpace ℝ (Fin 2))) =
      κ₂ '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext y
    simp only [mem_image, κ₁', Ω', mem_swapOpens_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨swapCoords p, hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨swapCoords q, by simpa using hq, by simp⟩
  have himg2 : κ₂' '' (Ω' : Set (EuclideanSpace ℝ (Fin 2))) =
      κ₁ '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext y
    simp only [mem_image, κ₂', Ω', mem_swapOpens_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨swapCoords p, hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨swapCoords q, by simpa using hq, by simp⟩
  have hgap' : sSup (κ₁' '' (Ω' : Set (EuclideanSpace ℝ (Fin 2)))) <
      sInf (κ₂' '' (Ω' : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rwa [himg1, himg2]
  have hmain := lemma_constant hΩ' hM hκ₁'_meas hκ₂'_meas hκ₁'_bound hκ₂'_bound
    hS' hp₀' hκ₁'_const hκ₂'_const hgap'
  have hsub_icc :
      Icc (sSup (κ₂ '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
        (sInf (κ₁ '' (Ω : Set (EuclideanSpace ℝ (Fin 2))))) ⊆
      Icc (sSup (κ₁' '' (Ω' : Set (EuclideanSpace ℝ (Fin 2)))))
        (sInf (κ₂' '' (Ω' : Set (EuclideanSpace ℝ (Fin 2))))) := by
    rw [himg1, himg2]
  have hspec_eq :
      spectrum ℝ (preconditionedOp hΩ'
        (memLp_energyIntegrand_diagTensor hM hκ₁'_meas hκ₂'_meas hκ₁'_bound hκ₂'_bound)) =
      spectrum ℝ (preconditionedOp hΩ
        (memLp_energyIntegrand_diagTensor hM hκ₁_meas hκ₂_meas hκ₁_bound hκ₂_bound)) := by
    have hconj := congrArg (spectrum ℝ)
      (preconditionedOp_swap hΩ hΩ'
        (memLp_energyIntegrand_diagTensor hM hκ₁_meas hκ₂_meas hκ₁_bound hκ₂_bound)
        (memLp_energyIntegrand_diagTensor hM hκ₁'_meas hκ₂'_meas hκ₁'_bound hκ₂'_bound))
    exact hconj.trans (spectrum_conj_eq (swapW1p0 Ω) _)
  exact (hsub_icc.trans hmain).trans hspec_eq.subset

end Papers.arxiv_2607_08433
