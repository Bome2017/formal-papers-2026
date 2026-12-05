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

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2609_37584.FullSpaceBand

/-!
# Other Shear Directions and Orthogonal Equivariance

This module formalizes the rotated shear-direction remark (`OlbermannSchonberger26.tex`,
lines 1233–1239) of Olbermann and Schönberger,
*Formation of shear bands through discrete localized plastic increments* (`arXiv:2609.37584v1`).

## Main declarations

- `ShearBand.FullSpace.Plane`, `ShearBand.FullSpace.fullSpaceStressDir`,
  `ShearBand.FullSpace.fullSpaceEnergyChangeDir`, `ShearBand.FullSpace.fullSpaceArgminDir`,
  `ShearBand.FullSpace.fullSpaceBcalDir`, `ShearBand.FullSpace.fullSpaceAcalDir`: full-space
  model for arbitrary unit applied shear direction `ν`.
- `ShearBand.FullSpace.rotatePlasticity`, `ShearBand.FullSpace.orthoAxis`,
  `ShearBand.FullSpace.shearBand_fullSpace_of_isom`,
  `ShearBand.FullSpace.shearBand_fullSpace_dir`: orthogonal equivariance and characterization of
  all 4 square directions `{±e₁, ±e₂}` and all 6 triangular directions
  `{±e₂, ±(√3/2, 1/2), ±(-√3/2, 1/2)}`.

## Source correspondence

In `OlbermannSchonberger26.tex` (`arXiv:2609.37584v1`):

- Lines 1233–1239: `shearBand_fullSpace_dir`.

## Formalization notes

None.

All results in this module are verified under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.ShearBand.FullSpace

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Full-space stress field for an arbitrary unit applied shear direction `ν₀`. -/
@[expose] def fullSpaceStressDir (Λ : Set Plane) (μ γ : ℝ) (ν₀ : Plane) (δ : ℝ)
    (p : FullSpacePlasticity) (x : Plane) : Plane :=
  μ • (γ • ν₀ +
    ∑ᶠ y : ↑(δ • Λ),
      (eshelbyGrad δ (latticeCellAvg δ p y) (x - y) -
        (ball (y : Plane) δ).indicator (fun _ ↦ latticeCellAvg δ p y) x))

/-- Specialization of `fullSpaceStressDir` to `ν₀ = e₂` equals `fullSpaceStress`. -/
theorem fullSpaceStressDir_e₂ (Λ : Set Plane) (μ γ δ : ℝ)
    (p : FullSpacePlasticity) (x : Plane) :
    fullSpaceStressDir Λ μ γ e₂ δ p x = fullSpaceStress Λ μ γ δ p x :=
  rfl

/-- Full-space energy-change functional for an arbitrary applied shear direction `ν₀`. -/
@[expose] def fullSpaceEnergyChangeDir (Λ : Set Plane) (μ σ_c γ : ℝ) (ν₀ : Plane)
    (γ₀ δ : ℝ) (p q : FullSpacePlasticity) : EReal :=
  @ite _ (q = 0) (Classical.propDecidable _) 0
    (@dite _ (∃ y ∈ δ • Λ, ∃ ν, ‖ν‖ = 1 ∧ q = ballIncR2 y ν γ₀ δ)
      (Classical.propDecidable _)
      (fun h ↦
        let y := h.choose
        let ν := h.choose_spec.2.choose
        (((-γ₀ * (volume (ball (0 : Plane) δ)).toReal *
          (⟪fullSpaceStressDir Λ μ γ ν₀ δ p y, ν⟫_ℝ - σ_c - γ₀ * μ / 4)) : ℝ) : EReal))
      (fun _ ↦ ⊤))

/-- Specialization of `fullSpaceEnergyChangeDir` to `ν₀ = e₂` equals `fullSpaceEnergyChange`. -/
theorem fullSpaceEnergyChangeDir_e₂ (Λ : Set Plane) (μ σ_c γ γ₀ δ : ℝ)
    (p q : FullSpacePlasticity) :
    fullSpaceEnergyChangeDir Λ μ σ_c γ e₂ γ₀ δ p q =
      fullSpaceEnergyChange Λ μ σ_c γ γ₀ δ p q :=
  rfl

/-- Global minimizers of `fullSpaceEnergyChangeDir`. -/
@[expose] def fullSpaceArgminDir (Λ : Set Plane) (μ σ_c γ : ℝ) (ν₀ : Plane) (γ₀ δ : ℝ)
    (p : FullSpacePlasticity) : Set FullSpacePlasticity :=
  { q | ∀ q' : FullSpacePlasticity,
    fullSpaceEnergyChangeDir Λ μ σ_c γ ν₀ γ₀ δ p q ≤
      fullSpaceEnergyChangeDir Λ μ σ_c γ ν₀ γ₀ δ p q' }

/-- Specialization of `fullSpaceArgminDir` to `ν₀ = e₂` equals `fullSpaceArgmin`. -/
theorem fullSpaceArgminDir_e₂ (Λ : Set Plane) (μ σ_c γ γ₀ δ : ℝ) (p : FullSpacePlasticity) :
    fullSpaceArgminDir Λ μ σ_c γ e₂ γ₀ δ p = fullSpaceArgmin Λ μ σ_c γ γ₀ δ p :=
  rfl

/-- Strictly nontrivial `k`-step cascade set `\Bcal_k(p)` for applied shear direction `ν₀`. -/
@[expose] def fullSpaceBcalDir (Λ : Set Plane) (μ σ_c γ : ℝ) (ν₀ : Plane) (γ₀ δ : ℝ) :
    ℕ → FullSpacePlasticity → Set FullSpacePlasticity
  | 0, p => {p}
  | k + 1, p =>
      ⋃ ptilde ∈ fullSpaceBcalDir Λ μ σ_c γ ν₀ γ₀ δ k p,
        ((fun q ↦ ptilde + q) '' fullSpaceArgminDir Λ μ σ_c γ ν₀ γ₀ δ ptilde) \ {ptilde}

/-- Specialization of `fullSpaceBcalDir` to `ν₀ = e₂` equals `fullSpaceBcal`. -/
theorem fullSpaceBcalDir_e₂ (Λ : Set Plane) (μ σ_c γ γ₀ δ : ℝ) :
    fullSpaceBcalDir Λ μ σ_c γ e₂ γ₀ δ = fullSpaceBcal Λ μ σ_c γ γ₀ δ := by
  funext k p
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [fullSpaceBcalDir, fullSpaceBcal_succ, ih, fullSpaceArgminDir_e₂]

/-- Permissible cascade set `\Acal_k(p)` for applied shear direction `ν₀`. -/
@[expose] def fullSpaceAcalDir (Λ : Set Plane) (μ σ_c γ : ℝ) (ν₀ : Plane) (γ₀ δ : ℝ) :
    ℕ → FullSpacePlasticity → Set FullSpacePlasticity
  | 0, p => {p}
  | k + 1, p =>
      fullSpaceBcalDir Λ μ σ_c γ ν₀ γ₀ δ (k + 1) p ∪
        ⋃ ptilde ∈ fullSpaceAcalDir Λ μ σ_c γ ν₀ γ₀ δ k p,
          ((fun q ↦ ptilde + q) '' fullSpaceArgminDir Λ μ σ_c γ ν₀ γ₀ δ ptilde) ∩ {ptilde}

/-- Specialization of `fullSpaceAcalDir` to `ν₀ = e₂` equals `fullSpaceAcal`. -/
theorem fullSpaceAcalDir_e₂ (Λ : Set Plane) (μ σ_c γ γ₀ δ : ℝ) :
    fullSpaceAcalDir Λ μ σ_c γ e₂ γ₀ δ = fullSpaceAcal Λ μ σ_c γ γ₀ δ := by
  funext k p
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [fullSpaceAcalDir, fullSpaceAcal_succ, fullSpaceBcalDir_e₂, ih,
      fullSpaceArgminDir_e₂]

/-- Pushforward action `p ↦ (x ↦ R (p (R.symm x)))` of an orthogonal isometry `R` on
`FullSpacePlasticity`. -/
@[expose] def rotatePlasticity (R : Plane ≃ₗᵢ[ℝ] Plane) (p : FullSpacePlasticity) :
    FullSpacePlasticity :=
  (R : Plane →L[ℝ] Plane).compLp
    (Lp.compMeasurePreserving (R.symm : Plane → Plane) R.symm.measurePreserving p)

private lemma rotatePlasticity_coeFn (R : Plane ≃ₗᵢ[ℝ] Plane) (p : FullSpacePlasticity) :
    (rotatePlasticity R p : Plane → Plane) =ᵐ[volume] fun x ↦ R (p (R.symm x)) := by
  have h1 := ContinuousLinearMap.coeFn_compLp' (R : Plane →L[ℝ] Plane)
    (Lp.compMeasurePreserving (R.symm : Plane → Plane) R.symm.measurePreserving p)
  have h2 := Lp.coeFn_compMeasurePreserving p R.symm.measurePreserving
  filter_upwards [h1, h2] with x hx1 hx2
  exact hx1.trans (congrArg R hx2)

@[simp]
private lemma rotatePlasticity_zero (R : Plane ≃ₗᵢ[ℝ] Plane) :
    rotatePlasticity R 0 = 0 := by
  ext1
  refine (rotatePlasticity_coeFn R 0).trans ?_
  have hz : ∀ᵐ x ∂volume, (0 : FullSpacePlasticity) (R.symm x) = 0 :=
    R.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_zero Plane 2 volume)
  filter_upwards [hz, Lp.coeFn_zero Plane 2 volume] with x hx1 hx2
  have h1 : (0 : FullSpacePlasticity) (R.symm x) = 0 := hx1
  have h2 : (0 : FullSpacePlasticity) x = 0 := hx2
  rw [h1, map_zero, h2]

private lemma rotatePlasticity_add (R : Plane ≃ₗᵢ[ℝ] Plane) (p q : FullSpacePlasticity) :
    rotatePlasticity R (p + q) = rotatePlasticity R p + rotatePlasticity R q := by
  ext1
  have hae := R.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add p q)
  filter_upwards [rotatePlasticity_coeFn R (p + q), rotatePlasticity_coeFn R p,
    rotatePlasticity_coeFn R q, hae, Lp.coeFn_add (rotatePlasticity R p) (rotatePlasticity R q)]
    with x h1 h2 h3 h4 h5
  have h4' : (p + q : FullSpacePlasticity) (R.symm x) = p (R.symm x) + q (R.symm x) := h4
  have h5' : (rotatePlasticity R p + rotatePlasticity R q : FullSpacePlasticity) x =
      rotatePlasticity R p x + rotatePlasticity R q x := h5
  rw [h1, h4', map_add, ← h2, ← h3, h5']

private lemma rotatePlasticity_sum {ι : Type*} (R : Plane ≃ₗᵢ[ℝ] Plane) (s : Finset ι)
    (f : ι → FullSpacePlasticity) :
    rotatePlasticity R (∑ i ∈ s, f i) = ∑ i ∈ s, rotatePlasticity R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, rotatePlasticity_add, ih, Finset.sum_insert ha]

private lemma rotatePlasticity_comp_symm (R : Plane ≃ₗᵢ[ℝ] Plane) (p : FullSpacePlasticity) :
    rotatePlasticity R.symm (rotatePlasticity R p) = p := by
  ext1
  have hae := R.measurePreserving.quasiMeasurePreserving.ae_eq_comp (rotatePlasticity_coeFn R p)
  filter_upwards [rotatePlasticity_coeFn R.symm (rotatePlasticity R p), hae] with x h1 h2
  have h2' : rotatePlasticity R p (R x) = R (p (R.symm (R x))) := h2
  rw [h1, show (R.symm).symm x = R x from rfl, h2', R.symm_apply_apply, R.symm_apply_apply]

private lemma rotatePlasticity_ballIncR2 (R : Plane ≃ₗᵢ[ℝ] Plane) (y ν : Plane) (γ₀ δ : ℝ) :
    rotatePlasticity R (ballIncR2 y ν γ₀ δ) = ballIncR2 (R y) (R ν) γ₀ δ := by
  ext1
  have h_ind : ∀ᵐ x ∂volume, (ballIncR2 y ν γ₀ δ) (R.symm x) =
      (ball y δ).indicator (fun _ ↦ γ₀ • ν) (R.symm x) := by
    rw [ballIncR2_def]
    exact R.symm.measurePreserving.quasiMeasurePreserving.ae_eq_comp indicatorConstLp_coeFn
  have h_rhs : (ballIncR2 (R y) (R ν) γ₀ δ : Plane → Plane) =ᵐ[volume]
      (ball (R y) δ).indicator (fun _ ↦ γ₀ • R ν) := by
    rw [ballIncR2_def]
    exact indicatorConstLp_coeFn
  filter_upwards [rotatePlasticity_coeFn R (ballIncR2 y ν γ₀ δ), h_ind, h_rhs] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  have hmem : R.symm x ∈ ball y δ ↔ x ∈ ball (R y) δ := by
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm,
      show R.symm x - y = R.symm (x - R y) by simp, R.symm.norm_map]
  by_cases h : x ∈ ball (R y) δ
  · simp [h, hmem.mpr h, map_smul]
  · simp [h, mt hmem.mp h]

private lemma latticeCellAvg_rotatePlasticity (R : Plane ≃ₗᵢ[ℝ] Plane) (δ : ℝ)
    (p : FullSpacePlasticity) (y : Plane) :
    latticeCellAvg δ (rotatePlasticity R p) (R y) = R (latticeCellAvg δ p y) := by
  change (volume (ball (0 : Plane) δ)).toReal⁻¹ • ∫ z in ball (R y) δ, (rotatePlasticity R p) z =
    R ((volume (ball (0 : Plane) δ)).toReal⁻¹ • ∫ z in ball y δ, p z)
  have hae : ∀ᵐ z ∂volume, z ∈ ball (R y) δ →
      (rotatePlasticity R p) z = R (p (R.symm z)) :=
    (rotatePlasticity_coeFn R p).mono fun _ hz _ ↦ hz
  have hint1 : ∫ z in ball (R y) δ, (rotatePlasticity R p) z =
      ∫ z in ball (R y) δ, R (p (R.symm z)) :=
    setIntegral_congr_ae measurableSet_ball hae
  have hpre : R ⁻¹' ball (R y) δ = ball y δ := by
    ext z
    rw [Set.mem_preimage, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, ← map_sub, R.norm_map]
  have hint2 : ∫ z in ball y δ, R (p z) = ∫ z in ball (R y) δ, R (p (R.symm z)) := by
    rw [← hpre]
    calc ∫ z in R ⁻¹' ball (R y) δ, R (p z)
        = ∫ z in R ⁻¹' ball (R y) δ, R (p (R.symm (R z))) := by simp
      _ = ∫ z in ball (R y) δ, R (p (R.symm z)) :=
          R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
            (fun z ↦ R (p (R.symm z))) (ball (R y) δ)
  have hint_lp : IntegrableOn (p : Plane → Plane) (ball y δ) volume :=
    ((Lp.memLp p).locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall y δ) |>.mono_set ball_subset_closedBall
  have hint3 : ∫ z in ball y δ, R (p z) = R (∫ z in ball y δ, p z) :=
    (R : Plane →L[ℝ] Plane).integral_comp_comm hint_lp
  rw [hint1, ← hint2, hint3, map_smul]

private lemma eshelbyGrad_linearIsometryEquiv (R : Plane ≃ₗᵢ[ℝ] Plane) (δ : ℝ) (ν x : Plane) :
    eshelbyGrad δ (R ν) (R x) = R (eshelbyGrad δ ν x) := by
  rw [eshelbyGrad_def, eshelbyGrad_def, R.norm_map, R.inner_map_map]
  split_ifs <;> simp [map_smul, map_sub]

private lemma image_smul_of_image_eq (R : Plane ≃ₗᵢ[ℝ] Plane) {Λ : Set Plane}
    (hR : R '' Λ = Λ) (δ : ℝ) : R '' (δ • Λ) = δ • Λ := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases Set.mem_smul_set.mp hw with ⟨u, hu, rfl⟩
    rw [map_smul]
    exact Set.smul_mem_smul_set (hR ▸ Set.mem_image_of_mem R hu)
  · intro hz
    rcases Set.mem_smul_set.mp hz with ⟨u, hu, rfl⟩
    have hpre : R.symm u ∈ Λ := by
      have hu' : u ∈ R '' Λ := hR.symm ▸ hu
      rcases hu' with ⟨w, hw, hwu⟩
      simpa [← hwu] using hw
    exact ⟨δ • R.symm u, Set.smul_mem_smul_set hpre, by simp [map_smul]⟩

/-- Equivariance of `fullSpaceStressDir` under orthogonal isometries preserving `Λ`. -/
theorem fullSpaceStressDir_rotatePlasticity (R : Plane ≃ₗᵢ[ℝ] Plane) {Λ : Set Plane}
    (hR : R '' Λ = Λ) (μ γ : ℝ) (ν₀ : Plane) (δ : ℝ)
    (p : FullSpacePlasticity) (x : Plane) :
    fullSpaceStressDir Λ μ γ (R ν₀) δ (rotatePlasticity R p) (R x) =
      R (fullSpaceStressDir Λ μ γ ν₀ δ p x) := by
  have hR_smul := image_smul_of_image_eq R hR δ
  let e : ↑(δ • Λ) ≃ ↑(δ • Λ) :=
    { toFun := fun y ↦ ⟨R y.1, by simpa only [hR_smul] using Set.mem_image_of_mem R y.2⟩
      invFun := fun y ↦ ⟨R.symm y.1, by
        have hy' : y.1 ∈ R '' (δ • Λ) := hR_smul.symm ▸ y.2
        rcases hy' with ⟨w, hw, hwy⟩
        simpa [← hwy] using hw⟩
      left_inv := fun y ↦ Subtype.ext (R.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (R.apply_symm_apply y.1) }
  have hfin : (∑ᶠ y : ↑(δ • Λ),
      (eshelbyGrad δ (latticeCellAvg δ (rotatePlasticity R p) y) (R x - y) -
        (ball (y : Plane) δ).indicator
          (fun _ ↦ latticeCellAvg δ (rotatePlasticity R p) y) (R x))) =
      R (∑ᶠ y : ↑(δ • Λ),
        (eshelbyGrad δ (latticeCellAvg δ p y) (x - y) -
          (ball (y : Plane) δ).indicator (fun _ ↦ latticeCellAvg δ p y) x)) := by
    rw [← finsum_comp_equiv e]
    have hterm : ∀ y : ↑(δ • Λ),
        eshelbyGrad δ (latticeCellAvg δ (rotatePlasticity R p) (e y)) (R x - e y) -
          (ball ((e y : ↑(δ • Λ)) : Plane) δ).indicator
            (fun _ ↦ latticeCellAvg δ (rotatePlasticity R p) (e y)) (R x) =
        R (eshelbyGrad δ (latticeCellAvg δ p y) (x - y) -
          (ball (y : Plane) δ).indicator (fun _ ↦ latticeCellAvg δ p y) x) := by
      intro y
      simp only [e, Equiv.coe_fn_mk, latticeCellAvg_rotatePlasticity,
        show R x - R y.1 = R (x - y.1) from (map_sub R x y.1).symm,
        eshelbyGrad_linearIsometryEquiv]
      have hmem : R x ∈ ball (R y.1) δ ↔ x ∈ ball y.1 δ := by
        simp [mem_ball, dist_eq_norm, ← map_sub, R.norm_map]
      by_cases h : x ∈ ball y.1 δ
      · simp [h, hmem.mpr h, map_sub]
      · simp [h, mt hmem.mp h]
    simp_rw [hterm]
    exact ((R.toLinearEquiv.toAddEquiv).map_finsum _).symm
  simp only [fullSpaceStressDir, hfin, map_smul, map_add]

private lemma fullSpaceEnergyChangeDir_rotate (R : Plane ≃ₗᵢ[ℝ] Plane) {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (hR : R '' Λ = Λ)
    (μ σ_c γ : ℝ) (ν₀ : Plane) {γ₀ δ : ℝ} (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (p q : FullSpacePlasticity) :
    fullSpaceEnergyChangeDir Λ μ σ_c γ (R ν₀) γ₀ δ (rotatePlasticity R p)
        (rotatePlasticity R q) =
      fullSpaceEnergyChangeDir Λ μ σ_c γ ν₀ γ₀ δ p q := by
  have hR_smul := image_smul_of_image_eq R hR δ
  have hR_inj : Function.Injective (rotatePlasticity R) := fun q₁ q₂ h ↦ by
    have := congrArg (rotatePlasticity R.symm) h
    simpa [rotatePlasticity_comp_symm] using this
  by_cases hq0 : q = 0
  · subst hq0; simp [fullSpaceEnergyChangeDir]
  · have hrq0 : rotatePlasticity R q ≠ 0 := fun h ↦
      hq0 (hR_inj (h.trans (rotatePlasticity_zero R).symm))
    by_cases hex : ∃ y ∈ δ • Λ, ∃ ν, ‖ν‖ = 1 ∧ q = ballIncR2 y ν γ₀ δ
    · rcases hex with ⟨y, hy, ν, hν, rfl⟩
      have hyR : R y ∈ δ • Λ := by rw [← hR_smul]; exact Set.mem_image_of_mem R hy
      have hνR : ‖R ν‖ = 1 := by simp [R.norm_map, hν]
      have hexL : ∃ y' ∈ δ • Λ, ∃ ν', ‖ν'‖ = 1 ∧
          ballIncR2 y ν γ₀ δ = ballIncR2 y' ν' γ₀ δ := ⟨y, hy, ν, hν, rfl⟩
      have hexR : ∃ y' ∈ δ • Λ, ∃ ν', ‖ν'‖ = 1 ∧
          rotatePlasticity R (ballIncR2 y ν γ₀ δ) = ballIncR2 y' ν' γ₀ δ :=
        ⟨R y, hyR, R ν, hνR, rotatePlasticity_ballIncR2 R y ν γ₀ δ⟩
      simp only [fullSpaceEnergyChangeDir, hrq0, hq0, ↓reduceIte, hexR, hexL, ↓reduceDIte]
      have hinjL := ballIncR2_inj hΛ hγ₀.ne' hδ hexL.choose_spec.1 hy
        hexL.choose_spec.2.choose_spec.1 hexL.choose_spec.2.choose_spec.2.symm
      have hinjR := ballIncR2_inj hΛ hγ₀.ne' hδ hexR.choose_spec.1 hyR
        hexR.choose_spec.2.choose_spec.1
        ((rotatePlasticity_ballIncR2 R y ν γ₀ δ).symm.trans hexR.choose_spec.2.choose_spec.2).symm
      have hinner : ⟪fullSpaceStressDir Λ μ γ (R ν₀) δ (rotatePlasticity R p) hexR.choose,
            hexR.choose_spec.2.choose⟫_ℝ =
          ⟪fullSpaceStressDir Λ μ γ ν₀ δ p hexL.choose,
            hexL.choose_spec.2.choose⟫_ℝ := by
        rw [hinjR.2, hinjL.2, hinjR.1, hinjL.1, fullSpaceStressDir_rotatePlasticity R hR,
          R.inner_map_map]
      rw [hinner]
    · have hexR : ¬ ∃ y' ∈ δ • Λ, ∃ ν', ‖ν'‖ = 1 ∧
          rotatePlasticity R q = ballIncR2 y' ν' γ₀ δ := by
        rintro ⟨y', hy', ν', hν', heq⟩
        apply hex
        have hy_pre : R.symm y' ∈ δ • Λ := by
          have hy'' : y' ∈ R '' (δ • Λ) := hR_smul.symm ▸ hy'
          rcases hy'' with ⟨w, hw, hwy⟩
          simpa [← hwy] using hw
        refine ⟨R.symm y', hy_pre, R.symm ν', by simp [R.symm.norm_map, hν'], ?_⟩
        apply hR_inj
        rw [rotatePlasticity_ballIncR2, R.apply_symm_apply, R.apply_symm_apply, heq]
      simp only [fullSpaceEnergyChangeDir, hrq0, hq0, ↓reduceIte, hexR, hex, ↓reduceDIte]

private lemma fullSpaceArgminDir_rotate (R : Plane ≃ₗᵢ[ℝ] Plane) {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (hR : R '' Λ = Λ)
    (μ σ_c γ : ℝ) (ν₀ : Plane) {γ₀ δ : ℝ} (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (p : FullSpacePlasticity) :
    fullSpaceArgminDir Λ μ σ_c γ (R ν₀) γ₀ δ (rotatePlasticity R p) =
      rotatePlasticity R '' fullSpaceArgminDir Λ μ σ_c γ ν₀ γ₀ δ p := by
  have hR_surj : Function.Surjective (rotatePlasticity R) := fun q ↦
    ⟨rotatePlasticity R.symm q, by
      have := rotatePlasticity_comp_symm R.symm q; simpa using this⟩
  ext q
  constructor
  · intro hq
    have hq_eq : rotatePlasticity R (rotatePlasticity R.symm q) = q := by
      have := rotatePlasticity_comp_symm R.symm q; simpa using this
    refine ⟨rotatePlasticity R.symm q, fun q' ↦ ?_, hq_eq⟩
    have hcomp := hq (rotatePlasticity R q')
    rw [← hq_eq, fullSpaceEnergyChangeDir_rotate R hΛ hR μ σ_c γ ν₀ hγ₀ hδ,
      fullSpaceEnergyChangeDir_rotate R hΛ hR μ σ_c γ ν₀ hγ₀ hδ] at hcomp
    exact hcomp
  · rintro ⟨q₀, hq₀, rfl⟩ q'
    rcases hR_surj q' with ⟨q₀', rfl⟩
    rw [fullSpaceEnergyChangeDir_rotate R hΛ hR μ σ_c γ ν₀ hγ₀ hδ,
      fullSpaceEnergyChangeDir_rotate R hΛ hR μ σ_c γ ν₀ hγ₀ hδ]
    exact hq₀ q₀'

private lemma fullSpaceAcalDir_rotate (R : Plane ≃ₗᵢ[ℝ] Plane) {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (hR : R '' Λ = Λ)
    (μ σ_c γ : ℝ) (ν₀ : Plane) {γ₀ δ : ℝ} (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (k : ℕ) (p : FullSpacePlasticity) :
    fullSpaceAcalDir Λ μ σ_c γ (R ν₀) γ₀ δ k (rotatePlasticity R p) =
      rotatePlasticity R '' fullSpaceAcalDir Λ μ σ_c γ ν₀ γ₀ δ k p := by
  have hR_inj : Function.Injective (rotatePlasticity R) := fun q₁ q₂ h ↦ by
    have := congrArg (rotatePlasticity R.symm) h
    simpa [rotatePlasticity_comp_symm] using this
  have hB : ∀ m p, fullSpaceBcalDir Λ μ σ_c γ (R ν₀) γ₀ δ m (rotatePlasticity R p) =
      rotatePlasticity R '' fullSpaceBcalDir Λ μ σ_c γ ν₀ γ₀ δ m p := by
    intro m
    induction m with
    | zero => intro p; simp [fullSpaceBcalDir]
    | succ m ih =>
      intro p
      ext q
      simp only [fullSpaceBcalDir, ih, Set.mem_iUnion, Set.mem_sdiff, Set.mem_image,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨ptilde, ⟨p₀, hp₀, rfl⟩, ⟨q', hq', rfl⟩, hne⟩
        rw [fullSpaceArgminDir_rotate R hΛ hR μ σ_c γ ν₀ hγ₀ hδ] at hq'
        rcases hq' with ⟨q₀, hq₀, rfl⟩
        refine ⟨p₀ + q₀, ⟨p₀, hp₀, ⟨q₀, hq₀, rfl⟩, fun heq ↦ hne ?_⟩,
          rotatePlasticity_add R p₀ q₀⟩
        rw [← rotatePlasticity_add, heq]
      · rintro ⟨_, ⟨p₀, hp₀, ⟨q₀, hq₀, rfl⟩, hne⟩, rfl⟩
        refine ⟨rotatePlasticity R p₀, ⟨p₀, hp₀, rfl⟩,
          ⟨rotatePlasticity R q₀, ?_, (rotatePlasticity_add R p₀ q₀).symm⟩, ?_⟩
        · rw [fullSpaceArgminDir_rotate R hΛ hR μ σ_c γ ν₀ hγ₀ hδ]
          exact ⟨q₀, hq₀, rfl⟩
        · intro heq
          exact hne (hR_inj heq)
  induction k with
  | zero => simp [fullSpaceAcalDir]
  | succ k ih =>
    ext q
    simp only [fullSpaceAcalDir, hB, ih, Set.mem_union, Set.mem_image, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨p₀, hp₀, rfl⟩ | ⟨ptilde, ⟨p₀, hp₀, rfl⟩, ⟨q', hq', hadd⟩, hpt⟩)
      · exact ⟨p₀, Or.inl hp₀, rfl⟩
      · rw [fullSpaceArgminDir_rotate R hΛ hR μ σ_c γ ν₀ hγ₀ hδ] at hq'
        rcases hq' with ⟨q₀, hq₀, rfl⟩
        refine ⟨p₀, Or.inr ⟨p₀, hp₀, ⟨q₀, hq₀, ?_⟩, rfl⟩, hpt.symm⟩
        apply hR_inj
        rw [rotatePlasticity_add, hadd, hpt]
    · rintro ⟨p₀, hp₀ | ⟨ptilde, hpt, ⟨q₀, hq₀, rfl⟩, hpe⟩, rfl⟩
      · exact Or.inl ⟨p₀, hp₀, rfl⟩
      · refine Or.inr ⟨rotatePlasticity R ptilde, ⟨ptilde, hpt, rfl⟩,
          ⟨rotatePlasticity R q₀, ?_, ?_⟩, congrArg (rotatePlasticity R) hpe⟩
        · rw [fullSpaceArgminDir_rotate R hΛ hR μ σ_c γ ν₀ hγ₀ hδ]
          exact ⟨q₀, hq₀, rfl⟩
        · rw [← rotatePlasticity_add, hpe]

/-- Clockwise 90-degree orthogonal axis `!₂[ν 1, -ν 0]` associated to a unit direction `ν`. -/
@[expose] def orthoAxis (ν : Plane) : Plane :=
  !₂[ν 1, -ν 0]

private def planeIsomOfOrthoAxis (ν : Plane) (hν : ‖ν‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := x 0 • orthoAxis ν + x 1 • ν
  invFun y := !₂[⟪y, orthoAxis ν⟫_ℝ, ⟪y, ν⟫_ℝ]
  map_add' x y := by ext i; fin_cases i <;> simp [orthoAxis] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [orthoAxis] <;> ring
  left_inv x := by
    have hnsq : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) hν
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    ext i
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, PiLp.add_apply,
        PiLp.smul_apply, orthoAxis, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two, Matrix.cons_val_one]
      linear_combination x 0 * hnsq
    · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero,
        PiLp.add_apply, PiLp.smul_apply, orthoAxis, smul_eq_mul, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
      linear_combination x 1 * hnsq
  right_inv y := by
    have hnsq : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) hν
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    ext i
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, orthoAxis, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two]
      linear_combination y 0 * hnsq
    · simp only [Fin.isValue, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, orthoAxis, smul_eq_mul, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
      linear_combination y 1 * hnsq
  norm_map' x := by
    have hnsq : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) hν
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hsq : ‖x 0 • orthoAxis ν + x 1 • ν‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, orthoAxis, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * hnsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma planeIsomOfOrthoAxis_e₁ (ν : Plane) (hν : ‖ν‖ = 1) :
    planeIsomOfOrthoAxis ν hν e₁ = orthoAxis ν := by
  ext i; fin_cases i <;> simp [planeIsomOfOrthoAxis, orthoAxis]

private lemma planeIsomOfOrthoAxis_e₂ (ν : Plane) (hν : ‖ν‖ = 1) :
    planeIsomOfOrthoAxis ν hν e₂ = ν := by
  ext i; fin_cases i <;> simp [planeIsomOfOrthoAxis, orthoAxis]

private lemma planeIsomOfOrthoAxis_symm_apply (ν : Plane) (hν : ‖ν‖ = 1) (y : Plane) :
    (planeIsomOfOrthoAxis ν hν).symm y = !₂[⟪y, orthoAxis ν⟫_ℝ, ⟪y, ν⟫_ℝ] :=
  rfl

/-- Characterization of rotated shear-band cascades for any lattice-preserving orthogonal
isometry `R`. -/
theorem shearBand_fullSpace_of_isom (R : Plane ≃ₗᵢ[ℝ] Plane) {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (hR : R '' Λ = Λ)
    {μ σ_c γ γ₀ δ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hγ_eq : γ = σ_c / μ + γ₀ / 4) (hγ : γ₀ ≤ γ) {k : ℕ} (hk : 1 ≤ k) :
    fullSpaceAcalDir Λ μ σ_c γ (R e₂) γ₀ δ k 0 =
      {0} ∪ { ∑ j ∈ Finset.range k,
        ballIncR2 (x₀ + (2 * (j : ℝ) * δ) • R e₁) (R e₂) γ₀ δ | x₀ ∈ δ • Λ } := by
  have h0 : rotatePlasticity R (0 : FullSpacePlasticity) = 0 := rotatePlasticity_zero R
  conv_lhs => rw [← h0]
  rw [fullSpaceAcalDir_rotate R hΛ hR μ σ_c γ e₂ hγ₀ hδ k 0,
    fullSpaceAcalDir_e₂, shearBand_fullSpace hΛ hμ hσ hγ₀ hδ hγ_eq hγ k hk]
  have hR_smul := image_smul_of_image_eq R hR δ
  ext q
  simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q₀, rfl | ⟨x₀, hx₀, rfl⟩, rfl⟩
    · exact Or.inl (rotatePlasticity_zero R)
    · refine Or.inr ⟨R x₀, by rw [← hR_smul]; exact Set.mem_image_of_mem R hx₀, ?_⟩
      rw [rotatePlasticity_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [rotatePlasticity_ballIncR2, map_add, map_smul]
  · rintro (rfl | ⟨x₀, hx₀, rfl⟩)
    · exact ⟨0, Or.inl rfl, rotatePlasticity_zero R⟩
    · have hx₀' : R.symm x₀ ∈ δ • Λ := by
        have hx₀'' : x₀ ∈ R '' (δ • Λ) := hR_smul.symm ▸ hx₀
        rcases hx₀'' with ⟨w, hw, hwx⟩
        simpa [← hwx] using hw
      refine ⟨∑ j ∈ Finset.range k, ballIncR2 (R.symm x₀ + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ,
        Or.inr ⟨R.symm x₀, hx₀', rfl⟩, ?_⟩
      rw [rotatePlasticity_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [rotatePlasticity_ballIncR2, map_add, map_smul, R.apply_symm_apply]

/-- **Remark (Other shear directions, `OlbermannSchonberger26.tex` lines 1233–1239):**
The shear-band formation theorem extends verbatim to all 4 lattice-symmetry directions
`{e₁, -e₁, e₂, -e₂}` on `squareLattice` and all 6 lattice-symmetry directions
`{e₂, -e₂, !₂[√3 / 2, 1 / 2], -!₂[√3 / 2, 1 / 2], !₂[-√3 / 2, 1 / 2], -!₂[-√3 / 2, 1 / 2]}`
on `triLattice`, with propagation axis `orthoAxis ν`. -/
theorem shearBand_fullSpace_dir {Λ : Set Plane} {ν : Plane}
    (hΛ : (Λ = squareLattice ∧ ν ∈ ({e₁, -e₁, e₂, -e₂} : Set Plane)) ∨
      (Λ = triLattice ∧ ν ∈ ({e₂, -e₂, !₂[√3 / 2, 1 / 2], -!₂[√3 / 2, 1 / 2],
        !₂[-√3 / 2, 1 / 2], -!₂[-√3 / 2, 1 / 2]} : Set Plane)))
    {μ σ_c γ γ₀ δ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ_c) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hγ_eq : γ = σ_c / μ + γ₀ / 4) (hγ : γ₀ ≤ γ) {k : ℕ} (hk : 1 ≤ k) :
    fullSpaceAcalDir Λ μ σ_c γ ν γ₀ δ k 0 =
      {0} ∪ { ∑ j ∈ Finset.range k,
        ballIncR2 (x₀ + (2 * (j : ℝ) * δ) • orthoAxis ν) ν γ₀ δ | x₀ ∈ δ • Λ } := by
  have hnorm : ‖ν‖ = 1 := by
    have hsq_one : ∀ u : Plane, u 0 ^ 2 + u 1 ^ 2 = 1 → ‖u‖ = 1 := fun u hu ↦ by
      have hsq : ‖u‖ ^ 2 = 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simpa [Real.norm_eq_abs, sq_abs] using hu
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    rcases hΛ with ⟨_, hmem⟩ | ⟨_, hmem⟩ <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    · rcases hmem with rfl | rfl | rfl | rfl <;> simp
    · rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact hsq_one _ (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num)
      · exact hsq_one _ (by simp only [PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          neg_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num)
      · exact hsq_one _ (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          div_pow, neg_div, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num)
      · exact hsq_one _ (by simp only [PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          neg_sq, div_pow, neg_div, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num)
  let R := planeIsomOfOrthoAxis ν hnorm
  have hR_img : R '' Λ = Λ := by
    have hmap : ∀ x ∈ Λ, R x ∈ Λ ∧ R.symm x ∈ Λ := by
      rcases hΛ with ⟨rfl, hmem⟩ | ⟨rfl, hmem⟩ <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      · rintro x ⟨m, n, rfl⟩
        rcases hmem with rfl | rfl | rfl | rfl
        · refine ⟨⟨n, -m, ?_⟩, ⟨-n, m, ?_⟩⟩
          · ext i; fin_cases i <;> simp [R, planeIsomOfOrthoAxis, orthoAxis]
          · ext i; fin_cases i <;> simp [R, planeIsomOfOrthoAxis_symm_apply, orthoAxis,
              PiLp.inner_apply, Fin.sum_univ_two]
        · refine ⟨⟨-n, m, ?_⟩, ⟨n, -m, ?_⟩⟩
          · ext i; fin_cases i <;> simp [R, planeIsomOfOrthoAxis, orthoAxis]
          · ext i; fin_cases i <;> simp [R, planeIsomOfOrthoAxis_symm_apply, orthoAxis,
              PiLp.inner_apply, Fin.sum_univ_two]
        · refine ⟨⟨m, n, ?_⟩, ⟨m, n, ?_⟩⟩
          · ext i; fin_cases i <;> simp [R, planeIsomOfOrthoAxis, orthoAxis]
          · ext i; fin_cases i <;> simp [R, planeIsomOfOrthoAxis_symm_apply, orthoAxis,
              PiLp.inner_apply, Fin.sum_univ_two]
        · refine ⟨⟨-m, -n, ?_⟩, ⟨-m, -n, ?_⟩⟩
          · ext i; fin_cases i <;> simp [R, planeIsomOfOrthoAxis, orthoAxis]
          · ext i; fin_cases i <;> simp [R, planeIsomOfOrthoAxis_symm_apply, orthoAxis,
              PiLp.inner_apply, Fin.sum_univ_two]
      · rintro x ⟨m, n, rfl⟩
        have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
        have hs3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hmul1 : ∀ a : ℝ, √3 * a * (√3 / 2) = 3 * a / 2 := fun a ↦ by
          linear_combination (a / 2) * hs3
        have hmul2 : ∀ a : ℝ, √3 / 2 * (√3 * a) = 3 * a / 2 := fun a ↦ by
          linear_combination (a / 2) * hs3
        have hmul3 : ∀ a : ℝ, √3 * a * (-√3 / 2) = -(3 * a / 2) := fun a ↦ by
          linear_combination -(a / 2) * hs3
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨⟨m, n, ?_⟩, ⟨m, n, ?_⟩⟩
          · ext i; fin_cases i <;> simp [R, planeIsomOfOrthoAxis, orthoAxis]
          · ext i; fin_cases i <;> simp [R, planeIsomOfOrthoAxis_symm_apply, orthoAxis,
              PiLp.inner_apply, Fin.sum_univ_two]
        · refine ⟨⟨-m, -n, ?_⟩, ⟨-m, -n, ?_⟩⟩
          · ext i; fin_cases i
            · simp [R, planeIsomOfOrthoAxis, orthoAxis]; ring
            · simp [R, planeIsomOfOrthoAxis, orthoAxis]
          · ext i; fin_cases i
            · simp [R, planeIsomOfOrthoAxis_symm_apply, orthoAxis, PiLp.inner_apply,
                Fin.sum_univ_two]; ring
            · simp [R, planeIsomOfOrthoAxis_symm_apply, orthoAxis, PiLp.inner_apply,
                Fin.sum_univ_two]
        · refine ⟨⟨n + m, -m, ?_⟩, ⟨-n, m + n, ?_⟩⟩
          · ext i; fin_cases i <;> (simp [R, planeIsomOfOrthoAxis, orthoAxis, hmul1]; ring)
          · ext i; fin_cases i <;>
              (simp [R, planeIsomOfOrthoAxis_symm_apply, orthoAxis, PiLp.inner_apply,
                Fin.sum_univ_two, hmul2]; ring)
        · refine ⟨⟨-n - m, m, ?_⟩, ⟨n, -m - n, ?_⟩⟩
          · ext i; fin_cases i <;> (simp [R, planeIsomOfOrthoAxis, orthoAxis, hmul1]; ring)
          · ext i; fin_cases i <;>
              (simp [R, planeIsomOfOrthoAxis_symm_apply, orthoAxis, PiLp.inner_apply,
                Fin.sum_univ_two, hmul2]; ring)
        · refine ⟨⟨-n, m + n, ?_⟩, ⟨n + m, -m, ?_⟩⟩
          · ext i; fin_cases i <;> (simp [R, planeIsomOfOrthoAxis, orthoAxis, hmul3]; ring)
          · ext i; fin_cases i
            · simp [R, planeIsomOfOrthoAxis_symm_apply, orthoAxis, PiLp.inner_apply,
                Fin.sum_univ_two]; ring_nf; rw [hs3_sq]; ring
            · simp [R, planeIsomOfOrthoAxis_symm_apply, orthoAxis, PiLp.inner_apply,
                Fin.sum_univ_two]; ring
        · refine ⟨⟨n, -m - n, ?_⟩, ⟨-n - m, m, ?_⟩⟩
          · ext i; fin_cases i <;> (simp [R, planeIsomOfOrthoAxis, orthoAxis, hmul3]; ring)
          · ext i; fin_cases i
            · simp [R, planeIsomOfOrthoAxis_symm_apply, orthoAxis, PiLp.inner_apply,
                Fin.sum_univ_two]; ring_nf; rw [hs3_sq]; ring
            · simp [R, planeIsomOfOrthoAxis_symm_apply, orthoAxis, PiLp.inner_apply,
                Fin.sum_univ_two]; ring
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact (hmap w hw).1
    · intro hz; exact ⟨R.symm z, (hmap z hz).2, R.apply_symm_apply z⟩
  have hΛ' : Λ = squareLattice ∨ Λ = triLattice := by
    rcases hΛ with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hres := shearBand_fullSpace_of_isom R hΛ' hR_img hμ hσ hγ₀ hδ hγ_eq hγ hk
  simpa only [R, planeIsomOfOrthoAxis_e₁, planeIsomOfOrthoAxis_e₂] using hres

end Papers.arxiv_2609_37584.ShearBand.FullSpace

end
