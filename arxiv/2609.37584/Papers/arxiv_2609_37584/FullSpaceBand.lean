module

/- Source paper attribution (adapted work):
   Adapted from: Heiner Olbermann, Hidde Schönberger, "Formation of shear bands through
   discrete localized plastic increments", arXiv:2609.37584v1 (2026-09-29),
   https://arxiv.org/abs/2609.37584v1. Copyright (c) 2026 Heiner Olbermann, Hidde Schönberger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2609_37584.FullSpaceKernel
public import Papers.arxiv_2609_37584.FullSpaceSetup

import Papers.arxiv_2609_37584.FullSpaceBandEstimates

/-!
# Formation of Shear Bands in Full Space

This module formalizes the main full-space shear-band formation theorem (`\label{th:shearband}`)
and uniform stress-gap remark (`\label{rem:unifestimate1}`) from Section 4.1
(`\label{sec:formation_thickening}`) of Olbermann and Schönberger,
*Formation of shear bands through discrete localized plastic increments* (`arXiv:2609.37584v1`).

## Main declarations

- `ShearBand.FullSpace.exists_pos_fullSpaceStress_gap`: uniform universal stress gap
  `c * μ * γ₀` for partial horizontal shear bands on both square and triangular lattices.
- `ShearBand.FullSpace.shearBand_fullSpace`: characterization of `fullSpaceAcal Λ μ σ_c γ γ₀ δ k 0`
  for every `k ≥ 1` as `{0}` together with all horizontal `k`-zone shear bands along `e₁` with
  shear direction `e₂` starting at lattice points `x₀ ∈ δ • Λ`.

## Source correspondence

In `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`, `\label{sec:formation_thickening}`):

- `\label{rem:unifestimate1}`: `exists_pos_fullSpaceStress_gap`.
- `\label{th:shearband}`: `shearBand_fullSpace`.

## Formalization notes

None.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.ShearBand.FullSpace

/-- **Remark 4.2 (`\label{rem:unifestimate1}`):** There exists a universal positive constant `c > 0`
(independent of `μ, γ, γ₀, δ, Λ, k`) such that for any partial horizontal shear band of length
`k ≥ 1` on either the square or triangular lattice, the stress norm at the endpoint `(-2δ) e₁`
exceeds the stress norm at every lattice point other than the two endpoints `(-2δ) e₁` and
`(2k δ) e₁` by at least `c μ γ₀`. -/
theorem exists_pos_fullSpaceStress_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ (μ γ γ₀ δ : ℝ), 0 < μ → 0 < γ₀ → 0 < δ → γ₀ ≤ γ →
      ∀ (Λ : Set (EuclideanSpace ℝ (Fin 2))), Λ = squareLattice ∨ Λ = triLattice →
      ∀ k : ℕ, 1 ≤ k →
      let p := ∑ j ∈ Finset.range k, ballIncR2 ((2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ
      ∀ x ∈ δ • Λ, x ≠ (-2 * δ) • e₁ → x ≠ (2 * (k : ℝ) * δ) • e₁ →
        ‖fullSpaceStress Λ μ γ δ p ((-2 * δ) • e₁)‖ -
          ‖fullSpaceStress Λ μ γ δ p x‖ ≥ c * μ * γ₀ := by
  refine ⟨universalStressGap, universalStressGap_pos, ?_⟩
  intro μ γ γ₀ δ hμ hγ₀ hδ hγ Λ hΛ k hk p x hx hne1 hne2
  rcases Set.mem_smul_set.mp hx with ⟨x', hx', rfl⟩
  have hstep1 : ∀ j : ℕ, (2 * (j : ℝ)) • e₁ ∈ Λ := by
    intro j
    rcases hΛ with rfl | rfl
    · exact two_mul_int_smul_e₁_mem_squareLattice j
    · exact two_mul_int_smul_e₁_mem_triLattice j
  have hp_eq : p = ∑ j ∈ Finset.range k, ballIncR2 (δ • 0 + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ := by
    simp [p]
  have h1 : fullSpaceStress Λ μ γ δ p ((-2 * δ) • e₁) =
      fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((-2 : ℝ) • e₁) := by
    have hpt : (-2 * δ) • e₁ = δ • ((-2 : ℝ) • e₁) := by module
    rw [hp_eq, hpt, fullSpaceStress_band_translate_scale hΛ μ γ γ₀ hδ hstep1
      (fun j ↦ by simpa using hstep1 j) k, bandPlasticity_def]
    simp only [mul_one, sub_zero]
  have h2 : fullSpaceStress Λ μ γ δ p (δ • x') =
      fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) x' := by
    rw [hp_eq, fullSpaceStress_band_translate_scale hΛ μ γ γ₀ hδ hstep1
      (fun j ↦ by simpa using hstep1 j) k, bandPlasticity_def]
    simp only [mul_one, sub_zero]
  have hne1' : x' ≠ (-2 : ℝ) • e₁ := by
    intro h
    apply hne1
    rw [h]
    module
  have hne2' : x' ≠ (2 * (k : ℝ)) • e₁ := by
    intro h
    apply hne2
    rw [h]
    module
  rw [h1, h2]
  exact fullSpaceStress_band_gap_unit hΛ hμ hγ₀ hγ hk hx' hne1' hne2'

private lemma fullSpaceArgmin_band_eq {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ σ_c γ γ₀ δ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hγ_eq : γ = σ_c / μ + γ₀ / 4) (hγ : γ₀ ≤ γ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ δ • Λ) {k : ℕ} (hk : 1 ≤ k) :
    let p := ∑ j ∈ Finset.range k, ballIncR2 (x₀ + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ
    fullSpaceArgmin Λ μ σ_c γ γ₀ δ p =
      { ballIncR2 (x₀ + (-2 * δ) • e₁) e₂ γ₀ δ,
        ballIncR2 (x₀ + (2 * (k : ℝ) * δ) • e₁) e₂ γ₀ δ } := by
  intro p
  rcases Set.mem_smul_set.mp hx₀ with ⟨x₀', hx₀', rfl⟩
  have hstep1 : ∀ j : ℕ, (2 * (j : ℝ)) • e₁ ∈ Λ := by
    intro j
    rcases hΛ with rfl | rfl
    · exact two_mul_int_smul_e₁_mem_squareLattice j
    · exact two_mul_int_smul_e₁_mem_triLattice j
  have hstep_tr : ∀ j : ℕ, x₀' + (2 * (j : ℝ)) • e₁ ∈ Λ := by
    intro j
    rcases hΛ with rfl | rfl
    · exact add_mem_squareLattice hx₀' (two_mul_int_smul_e₁_mem_squareLattice j)
    · exact add_mem_triLattice hx₀' (two_mul_int_smul_e₁_mem_triLattice j)
  have hpt1_mem : δ • x₀' + (-2 * δ) • e₁ ∈ δ • Λ := by
    rw [show δ • x₀' + (-2 * δ) • e₁ = δ • (x₀' + (2 * ((-1 : ℤ) : ℝ)) • e₁) by
      push_cast; module]
    refine Set.smul_mem_smul_set ?_
    rcases hΛ with rfl | rfl
    · exact add_mem_squareLattice hx₀' (two_mul_int_smul_e₁_mem_squareLattice (-1))
    · exact add_mem_triLattice hx₀' (two_mul_int_smul_e₁_mem_triLattice (-1))
  have hpt2_mem : δ • x₀' + (2 * (k : ℝ) * δ) • e₁ ∈ δ • Λ := by
    rw [show δ • x₀' + (2 * (k : ℝ) * δ) • e₁ = δ • (x₀' + (2 * (k : ℝ)) • e₁) by module]
    exact Set.smul_mem_smul_set (hstep_tr k)
  have htrans : ∀ x' : EuclideanSpace ℝ (Fin 2),
      fullSpaceStress Λ μ γ δ p (δ • x') =
        fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) (x' - x₀') := fun x' ↦ by
    rw [bandPlasticity_def]
    simpa [p] using fullSpaceStress_band_translate_scale hΛ μ γ γ₀ hδ
      hstep1 hstep_tr k
  have hval1 : fullSpaceStress Λ μ γ δ p (δ • x₀' + (-2 * δ) • e₁) =
      (μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2)) • e₂ := by
    rw [show δ • x₀' + (-2 * δ) • e₁ = δ • (x₀' + (-2 : ℝ) • e₁) by module, htrans]
    simp only [add_sub_cancel_left]
    exact (fullSpaceStress_band_endpoint_eq hΛ μ γ γ₀ k).1
  have hval2 : fullSpaceStress Λ μ γ δ p (δ • x₀' + (2 * (k : ℝ) * δ) • e₁) =
      (μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2)) • e₂ := by
    rw [show δ • x₀' + (2 * (k : ℝ) * δ) • e₁ = δ • (x₀' + (2 * (k : ℝ)) • e₁) by module, htrans]
    simp only [add_sub_cancel_left]
    exact (fullSpaceStress_band_endpoint_eq hΛ μ γ γ₀ k).2
  have hnorm_end :=
    norm_fullSpaceStress_band_endpoint hΛ hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ hk
  have hnorm1 : ‖fullSpaceStress Λ μ γ δ p (δ • x₀' + (-2 * δ) • e₁)‖ =
      μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
    have hpos : 0 ≤ μ * (γ + (γ₀ / 8 : ℝ) *
        ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
      have : 0 ≤ γ := hγ₀.le.trans hγ
      positivity
    rw [hval1, norm_smul, norm_e₂, mul_one, Real.norm_of_nonneg hpos]
  have hnorm2 : ‖fullSpaceStress Λ μ γ δ p (δ • x₀' + (2 * (k : ℝ) * δ) • e₁)‖ =
      ‖fullSpaceStress Λ μ γ δ p (δ • x₀' + (-2 * δ) • e₁)‖ := by
    rw [hval2, ← hval1]
  have hthr_strict : σ_c + γ₀ * μ / 4 <
      ‖fullSpaceStress Λ μ γ δ p (δ • x₀' + (-2 * δ) • e₁)‖ := by
    have hthr_eq : σ_c + γ₀ * μ / 4 = μ * γ := by
      rw [hγ_eq]
      field_simp [hμ.ne']
    have hsum_ge : 1 ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
      calc (1 : ℝ) = (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) ^ 2 := by norm_num
        _ ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
            Finset.single_le_sum (fun (j : ℕ) _ ↦ (by positivity : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) ^ 2))
              (Finset.mem_range.mpr hk)
    rw [hthr_eq, hnorm1]
    nlinarith [mul_pos hμ hγ₀]
  have hmax_all : ∀ y' ∈ δ • Λ,
      ‖fullSpaceStress Λ μ γ δ p y'‖ ≤
        ‖fullSpaceStress Λ μ γ δ p (δ • x₀' + (-2 * δ) • e₁)‖ ∧
      (y' ≠ δ • x₀' + (-2 * δ) • e₁ → y' ≠ δ • x₀' + (2 * (k : ℝ) * δ) • e₁ →
        ‖fullSpaceStress Λ μ γ δ p y'‖ <
          ‖fullSpaceStress Λ μ γ δ p (δ • x₀' + (-2 * δ) • e₁)‖) := by
    intro y' hy'
    rcases Set.mem_smul_set.mp hy' with ⟨y₀, hy₀, rfl⟩
    have hy_sub : y₀ - x₀' ∈ Λ := by
      rcases hΛ with rfl | rfl
      · exact sub_mem_squareLattice hy₀ hx₀'
      · exact sub_mem_triLattice hy₀ hx₀'
    have hstress_y' : ‖fullSpaceStress Λ μ γ δ p (δ • y₀)‖ =
        ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) (y₀ - x₀')‖ := by
      rw [htrans]
    have hstress_end : ‖fullSpaceStress Λ μ γ δ p (δ • x₀' + (-2 * δ) • e₁)‖ =
        ‖fullSpaceStress Λ μ γ 1 (bandPlasticity k γ₀ 1) ((-2 : ℝ) • e₁)‖ := by
      rw [hnorm1, hnorm_end.1]
    by_cases h1 : δ • y₀ = δ • x₀' + (-2 * δ) • e₁
    · rw [h1]; exact ⟨le_rfl, fun h _ ↦ absurd rfl h⟩
    · by_cases h2 : δ • y₀ = δ • x₀' + (2 * (k : ℝ) * δ) • e₁
      · rw [h2, hnorm2]; exact ⟨le_rfl, fun _ h ↦ absurd rfl h⟩
      · have hne1' : y₀ - x₀' ≠ (-2 : ℝ) • e₁ := by
          intro heq
          apply h1
          have : y₀ = x₀' + (-2 : ℝ) • e₁ := by rw [add_comm]; exact eq_add_of_sub_eq heq
          rw [this]
          module
        have hne2' : y₀ - x₀' ≠ (2 * (k : ℝ)) • e₁ := by
          intro heq
          apply h2
          have : y₀ = x₀' + (2 * (k : ℝ)) • e₁ := by rw [add_comm]; exact eq_add_of_sub_eq heq
          rw [this]
          module
        have hgap := fullSpaceStress_band_gap_unit hΛ hμ hγ₀ hγ hk hy_sub hne1' hne2'
        have hgap_pos : 0 < universalStressGap * μ * γ₀ :=
          mul_pos (mul_pos universalStressGap_pos hμ) hγ₀
        rw [hstress_y', hstress_end]
        exact ⟨by linarith, fun _ _ ↦ by linarith⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le hγ₀ hγ
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hmu_ne : μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ≠ 0 := by
    positivity
  ext q
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hq
    rcases mem_fullSpaceIncrements_of_mem_argmin hq with rfl | ⟨ν, y, hν, hy, rfl⟩
    · exfalso
      have h0 := (zero_mem_argmin_fullSpaceEnergyChange_iff hΛ hγ₀ hδ p).mp hq
        (δ • x₀' + (-2 * δ) • e₁) hpt1_mem
      linarith
    · rw [mem_argmin_fullSpaceEnergyChange_iff hΛ hμ hσ hγ₀ hδ p hy hν] at hq
      rcases hq with ⟨hν_eq, hmax, _⟩
      have hnot_neq : ¬ (y ≠ δ • x₀' + (-2 * δ) • e₁ ∧ y ≠ δ • x₀' + (2 * (k : ℝ) * δ) • e₁) := by
        rintro ⟨hn1, hn2⟩
        have hlt := (hmax_all y hy).2 hn1 hn2
        have hle := hmax (δ • x₀' + (-2 * δ) • e₁) hpt1_mem
        linarith
      by_cases h1 : y = δ • x₀' + (-2 * δ) • e₁
      · subst h1
        have hdir : ν = e₂ := by
          rw [hν_eq, hnorm1, hval1, smul_smul, inv_mul_cancel₀ hmu_ne, one_smul]
        subst hdir
        exact Or.inl rfl
      · have h2 : y = δ • x₀' + (2 * (k : ℝ) * δ) • e₁ := by tauto
        subst h2
        have hdir : ν = e₂ := by
          rw [hν_eq, hnorm2, hnorm1, hval2, smul_smul, inv_mul_cancel₀ hmu_ne, one_smul]
        subst hdir
        exact Or.inr rfl
  · rintro (rfl | rfl)
    · rw [mem_argmin_fullSpaceEnergyChange_iff hΛ hμ hσ hγ₀ hδ p hpt1_mem norm_e₂]
      refine ⟨?_, fun y' hy' ↦ (hmax_all y' hy').1, hthr_strict.le⟩
      rw [hnorm1, hval1, smul_smul, inv_mul_cancel₀ hmu_ne, one_smul]
    · rw [mem_argmin_fullSpaceEnergyChange_iff hΛ hμ hσ hγ₀ hδ p hpt2_mem norm_e₂]
      refine ⟨?_, fun y' hy' ↦ by rw [hnorm2]; exact (hmax_all y' hy').1,
        by rw [hnorm2]; exact hthr_strict.le⟩
      rw [hnorm2, hnorm1, hval2, smul_smul, inv_mul_cancel₀ hmu_ne, one_smul]

private lemma fullSpaceBcal_band {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ σ_c γ γ₀ δ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hγ_eq : γ = σ_c / μ + γ₀ / 4) (hγ : γ₀ ≤ γ) :
    ∀ k : ℕ, 1 ≤ k →
      fullSpaceBcal Λ μ σ_c γ γ₀ δ k 0 =
        { ∑ j ∈ Finset.range k,
            ballIncR2 (x₀ + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ | x₀ ∈ δ • Λ } := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    rw [fullSpaceBcal_succ, fullSpaceBcal_zero, Set.biUnion_singleton]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero,
      zero_mul, zero_smul, add_zero]
    ext p
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨q, hq_min, rfl⟩, hne⟩
      rw [zero_add] at hne ⊢
      rcases mem_fullSpaceIncrements_of_mem_argmin hq_min with hq0 | ⟨ν, y, hν, hy, hq⟩
      · exact absurd hq0 hne
      · rw [hq] at hq_min
        rw [mem_argmin_fullSpaceEnergyChange_iff hΛ hμ hσ hγ₀ hδ 0 hy hν,
          fullSpaceStress_zero] at hq_min
        have hpos : 0 < μ * γ := mul_pos hμ (lt_of_lt_of_le hγ₀ hγ)
        have hν_eq : ν = e₂ := by
          rw [hq_min.1, show μ • (γ • e₂) = (μ * γ) • e₂ by module, norm_smul, norm_e₂, mul_one,
            Real.norm_of_nonneg hpos.le, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        rw [hq, hν_eq]
        exact ⟨y, hy, rfl⟩
    · rintro ⟨x₀, hx₀, rfl⟩
      refine ⟨⟨ballIncR2 x₀ e₂ γ₀ δ, ?_, zero_add _⟩,
        ballIncR2_ne_zero x₀ norm_e₂ hγ₀.ne' hδ⟩
      rw [mem_argmin_fullSpaceEnergyChange_iff hΛ hμ hσ hγ₀ hδ 0 hx₀ norm_e₂,
        fullSpaceStress_zero]
      have hpos : 0 < μ * γ := mul_pos hμ (lt_of_lt_of_le hγ₀ hγ)
      have hthr : σ_c + γ₀ * μ / 4 = ‖μ • (γ • e₂)‖ := by
        rw [show μ • (γ • e₂) = (μ * γ) • e₂ by module, norm_smul, norm_e₂, mul_one,
          Real.norm_of_nonneg hpos.le, hγ_eq]
        field_simp [hμ.ne']
      refine ⟨?_, fun _ _ ↦ by rw [fullSpaceStress_zero], hthr.le⟩
      rw [show μ • (γ • e₂) = (μ * γ) • e₂ by module, norm_smul, norm_e₂, mul_one,
        Real.norm_of_nonneg hpos.le, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  | succ k hk ih =>
    rw [fullSpaceBcal_succ, ih]
    ext p
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_image]
    constructor
    · rintro ⟨ptilde, ⟨x₀, hx₀, rfl⟩, ⟨q, hq_min, rfl⟩, hne⟩
      rw [fullSpaceArgmin_band_eq hΛ hμ hσ hγ₀ hδ hγ_eq hγ hx₀ hk] at hq_min
      rcases hq_min with rfl | rfl
      · have hx₀' : x₀ + (-2 * δ) • e₁ ∈ δ • Λ := by
          rcases Set.mem_smul_set.mp hx₀ with ⟨x₀', hx₀', rfl⟩
          rw [show δ • x₀' + (-2 * δ) • e₁ = δ • (x₀' + (2 * ((-1 : ℤ) : ℝ)) • e₁) by
            push_cast; module]
          refine Set.smul_mem_smul_set ?_
          rcases hΛ with rfl | rfl
          · exact add_mem_squareLattice hx₀' (two_mul_int_smul_e₁_mem_squareLattice (-1))
          · exact add_mem_triLattice hx₀' (two_mul_int_smul_e₁_mem_triLattice (-1))
        refine ⟨x₀ + (-2 * δ) • e₁, hx₀', ?_⟩
        rw [Finset.sum_range_succ', Nat.cast_zero, mul_zero, zero_mul, zero_smul, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        push_cast
        module
      · refine ⟨x₀, hx₀, ?_⟩
        rw [Finset.sum_range_succ]
    · rintro ⟨x₀, hx₀, rfl⟩
      refine ⟨∑ j ∈ Finset.range k, ballIncR2 (x₀ + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ,
        ⟨x₀, hx₀, rfl⟩, ⟨ballIncR2 (x₀ + (2 * (k : ℝ) * δ) • e₁) e₂ γ₀ δ, ?_, ?_⟩, ?_⟩
      · rw [fullSpaceArgmin_band_eq hΛ hμ hσ hγ₀ hδ hγ_eq hγ hx₀ hk]
        exact Or.inr rfl
      · exact (Finset.sum_range_succ _ k).symm
      · intro heq
        have hq0 : ballIncR2 (x₀ + (2 * (k : ℝ) * δ) • e₁) e₂ γ₀ δ = 0 := by
          have := congrArg (· - ∑ j ∈ Finset.range k,
            ballIncR2 (x₀ + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ) heq
          simpa [Finset.sum_range_succ] using this
        exact ballIncR2_ne_zero _ norm_e₂ hγ₀.ne' hδ hq0

/-- **Theorem 4.1 (`\label{th:shearband}`):** For `μ, σ_c, γ₀, δ > 0`, `γ = σ_c / μ + γ₀ / 4 ≥ γ₀`,
and `Λ ∈ {squareLattice, triLattice}`, the permissible set `\Acal_k(0)` for every `k ≥ 1` consists
precisely of `0` together with all horizontal `k`-zone shear bands along `e₁` with shear direction
`e₂` starting at lattice centers `x₀ ∈ δ • Λ`. -/
theorem shearBand_fullSpace {Λ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ σ_c γ γ₀ δ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hγ_eq : γ = σ_c / μ + γ₀ / 4) (hγ : γ₀ ≤ γ) :
    ∀ k : ℕ, 1 ≤ k →
      fullSpaceAcal Λ μ σ_c γ γ₀ δ k 0 =
        {0} ∪ { ∑ j ∈ Finset.range k,
          ballIncR2 (x₀ + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ | x₀ ∈ δ • Λ } := by
  intro k hk
  have h0_min : (0 : FullSpacePlasticity) ∈ fullSpaceArgmin Λ μ σ_c γ γ₀ δ 0 := by
    rw [zero_mem_argmin_fullSpaceEnergyChange_iff hΛ hγ₀ hδ 0]
    intro _ _
    have hpos : 0 < μ * γ := mul_pos hμ (lt_of_lt_of_le hγ₀ hγ)
    rw [fullSpaceStress_zero, show μ • (γ • e₂) = (μ * γ) • e₂ by module, norm_smul, norm_e₂,
      mul_one, Real.norm_of_nonneg hpos.le, hγ_eq]
    field_simp [hμ.ne']
    exact le_rfl
  induction k, hk using Nat.le_induction with
  | base =>
    rw [fullSpaceAcal_succ, fullSpaceBcal_band hΛ hμ hσ hγ₀ hδ hγ_eq hγ 1 le_rfl]
    have hloop : (⋃ ptilde ∈ fullSpaceAcal Λ μ σ_c γ γ₀ δ 0 0,
        ((fun q ↦ ptilde + q) '' fullSpaceArgmin Λ μ σ_c γ γ₀ δ ptilde) ∩ {ptilde}) = {0} := by
      rw [fullSpaceAcal_zero, Set.biUnion_singleton]
      ext p
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hp⟩
        exact hp
      · rintro rfl
        exact ⟨⟨0, h0_min, zero_add 0⟩, rfl⟩
    rw [hloop, Set.union_comm]
  | succ k hk ih =>
    rw [fullSpaceAcal_succ, fullSpaceBcal_band hΛ hμ hσ hγ₀ hδ hγ_eq hγ (k + 1) (by omega), ih]
    have hloop : (⋃ ptilde ∈ ({0} ∪ { ∑ j ∈ Finset.range k,
          ballIncR2 (x₀ + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ | x₀ ∈ δ • Λ } :
          Set FullSpacePlasticity),
        ((fun q ↦ ptilde + q) '' fullSpaceArgmin Λ μ σ_c γ γ₀ δ ptilde) ∩ {ptilde}) = {0} := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff,
        Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨ptilde, rfl | ⟨x₀, hx₀, rfl⟩, ⟨q, hq_min, hadd⟩, rfl⟩
        · rfl
        · exfalso
          have hq0 : q = 0 := by
            have := congrArg (· - ∑ j ∈ Finset.range k,
              ballIncR2 (x₀ + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ) hadd
            simpa using this
          rw [hq0, fullSpaceArgmin_band_eq hΛ hμ hσ hγ₀ hδ hγ_eq hγ hx₀ hk] at hq_min
          rcases hq_min with heq | heq
          · exact ballIncR2_ne_zero _ norm_e₂ hγ₀.ne' hδ heq.symm
          · exact ballIncR2_ne_zero _ norm_e₂ hγ₀.ne' hδ heq.symm
      · rintro rfl
        exact ⟨0, Or.inl rfl, ⟨0, h0_min, zero_add 0⟩, rfl⟩
    rw [hloop, Set.union_comm]

end Papers.arxiv_2609_37584.ShearBand.FullSpace

end
