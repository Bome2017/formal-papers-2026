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

public import Papers.arxiv_2609_37584.BoundedCorrector
public import Papers.arxiv_2609_37584.FullSpaceBand

import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2609_37584.FullSpaceBandEstimates
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Partial Shear-Band Formation on Bounded Dirichlet Domains

Formalization of Section 6.1 (`\label{sec:dirichlet}`) of Heiner Olbermann and
Hidde Schönberger, *Formation of shear bands through discrete localized plastic increments*,
`arXiv:2609.37584v1` (2026-09-29), under standard Lean axioms:

1. **Finite-band stress representation and unified energy change**: defines `dirichletUpdateGrad`,
   `boundedDirichletBand`, `fullSpaceShiftedBand`, and `boundedBandStressAt`, proves harmonicity on
   every admissible ball `B_δ(y)` (both unactivated and activated sites), and derives
   `antiPlaneEnergyChange_boundedDirichletBand_eq`.
2. **Theorem 6.2 (`\label{th:partialshearband}`)**: proves `partialShearBand_boundedDirichlet` for
   `reflX₂`-symmetric bounded open planar domains `Ω` with `0 ∈ Ω`, yielding a universal `α > 0`
   such that `{p} ⊂ 𝒜_k(p) ⊆ {p} ∪ {(k + 1)-zone bands}` whenever `1 ≤ k ≤ α L`.
3. **Remark (Non-symmetric domains, lines 1755–1761)**: defines `antiPlaneIncrementsAngles` for
   any finite set `F` of unit directions containing `e₂` and proves
   `partialShearBand_boundedDirichlet_discreteAngles` without `reflX₂` symmetry.
4. **Non-degenerate witness**: constructs `partialShearBand_boundedDirichlet_witness_ball` on a
   large Euclidean ball `B_R(0)` (`Λ = squareLattice`, `μ = σ_c = γ₀ = δ = 1`).

## Main declarations

* `BoundedDomains.dirichletUpdateGrad`, `BoundedDomains.boundedDirichletBand`,
  `BoundedDomains.fullSpaceShiftedBand`, `BoundedDomains.boundedBandStressAt`.
* `BoundedDomains.antiPlaneStress_boundedDirichletBand_ae_eq`,
  `BoundedDomains.antiPlaneEnergyChange_boundedDirichletBand_eq`.
* `BoundedDomains.partialShearBand_boundedDirichlet`.
* `BoundedDomains.antiPlaneIncrementsAngles`,
  `BoundedDomains.partialShearBand_boundedDirichlet_discreteAngles`.
* `BoundedDomains.partialShearBand_boundedDirichlet_witness_ball`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_37584.BoundedDomains

open Papers.arxiv_2609_37584.AntiPlaneShear
open Papers.arxiv_2609_37584.ShearBand.FullSpace
open Papers.arxiv_2609_37584.ShearBand.HalfSpace
open TauCeti

/-! ### 1. Pointwise Dirichlet update gradient and finite-band stress representation -/

section FiniteBandStress

/-- Pointwise gradient of the pure-Dirichlet displacement update `w_{ν,y}`:
`∇w_{ν,y}(x) = ∇v_ν(x - y) + ∇(ν · V_y)(x)`. -/
@[expose] def dirichletUpdateGrad (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y x : Plane) : Plane :=
  eshelbyGrad δ ν (x - y) + dirichletCorrectorGrad Ω hΩ δ hδ ν y x

/-- Definitional unfolding of `dirichletUpdateGrad`. -/
theorem dirichletUpdateGrad_def (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (ν y x : Plane) :
    dirichletUpdateGrad Ω hΩ δ hδ ν y x =
      eshelbyGrad δ ν (x - y) + dirichletCorrectorGrad Ω hΩ δ hδ ν y x := rfl

/-- `dirichletUpdateGrad` agrees a.e. on `Ω` with the weak gradient of `displacementUpdate`. -/
theorem displacementUpdate_pureDirichlet_gradient_ae_eq_dirichletUpdateGrad (Ω : Opens Plane)
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) (δ : ℝ) (hδ : 0 < δ) (ν y : Plane) :
    (W1p.gradient (displacementUpdate (DirichletSubspace.pureDirichlet hΩ) y ν δ) : Plane → Plane)
      =ᵐ[volume.restrict (Ω : Set Plane)] dirichletUpdateGrad Ω hΩ δ hδ ν y :=
  displacementUpdate_pureDirichlet_gradient_ae_eq Ω hΩ δ hδ ν y

/-- On any ball `ball y' δ ⊆ Ω` disjoint from `ball y δ`, every continuous representative `H` of
`∇w_{ν,y}` equals `dirichletUpdateGrad Ω hΩ δ hδ ν y` pointwise on `ball y' δ`. -/
theorem continuous_rep_eq_dirichletUpdateGrad_of_disjoint {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) {δ : ℝ} (hδ : 0 < δ) {ν y y' : Plane}
    (hdisj : Disjoint (ball y' δ) (ball y δ)) (hsub : ball y' δ ⊆ (Ω : Set Plane))
    {H : Plane → Plane} (hH_cont : ContinuousOn H (ball y' δ))
    (hH_ae : (W1p.gradient (displacementUpdate (DirichletSubspace.pureDirichlet hΩ) y ν δ) :
        Plane → Plane) =ᵐ[volume.restrict (ball y' δ)] H)
    {x : Plane} (hx : x ∈ ball y' δ) :
    H x = dirichletUpdateGrad Ω hΩ δ hδ ν y x :=
  gradient_displacementUpdate_pureDirichlet_eq_of_disjoint hΩ hδ hdisj hsub hH_cont hH_ae hx

/-- Bounded-domain horizontal `r`-zone shear band starting at `-(2 m δ) e₁` with shear direction
`e₂` and amplitude `γ₀`. -/
@[expose] def boundedDirichletBand (Ω : Opens Plane) (γ₀ δ : ℝ) (r m : ℕ) :
    AntiPlanePlasticity Ω :=
  ∑ j ∈ Finset.range r,
    ballPlasticIncrement ((2 * ((j : ℤ) - (m : ℤ) : ℝ) * δ) • e₁) e₂ γ₀ δ

/-- Definitional unfolding of `boundedDirichletBand`. -/
theorem boundedDirichletBand_def (Ω : Opens Plane) (γ₀ δ : ℝ) (r m : ℕ) :
    boundedDirichletBand Ω γ₀ δ r m =
      ∑ j ∈ Finset.range r,
        ballPlasticIncrement ((2 * ((j : ℤ) - (m : ℤ) : ℝ) * δ) • e₁) e₂ γ₀ δ := rfl

/-- At `r = 1, m = 0`, `boundedDirichletBand` equals the initial plasticity `γ₀ e₂ 1_{B_δ(0)}`. -/
@[simp] theorem boundedDirichletBand_one_zero (Ω : Opens Plane) (γ₀ δ : ℝ) :
    boundedDirichletBand Ω γ₀ δ 1 0 = ballPlasticIncrement 0 e₂ γ₀ δ := by
  simp [boundedDirichletBand]

/-- Full-space horizontal `r`-zone shear band starting at `-(2 m δ) e₁`. -/
@[expose] def fullSpaceShiftedBand (γ₀ δ : ℝ) (r m : ℕ) : FullSpacePlasticity :=
  ∑ j ∈ Finset.range r,
    ballIncR2 ((2 * ((j : ℤ) - (m : ℤ) : ℝ) * δ) • e₁) e₂ γ₀ δ

/-- Definitional unfolding of `fullSpaceShiftedBand`. -/
theorem fullSpaceShiftedBand_def (γ₀ δ : ℝ) (r m : ℕ) :
    fullSpaceShiftedBand γ₀ δ r m =
      ∑ j ∈ Finset.range r,
        ballIncR2 ((2 * ((j : ℤ) - (m : ℤ) : ℝ) * δ) • e₁) e₂ γ₀ δ := rfl

/-- Smooth pointwise bounded-domain stress field for the `r`-zone horizontal shear band
`boundedDirichletBand Ω γ₀ δ r m`. -/
@[expose] def boundedBandStressAt (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (Λ : Set Plane) (μ γ γ₀ δ : ℝ) (hδ : 0 < δ) (r m : ℕ) (x : Plane) : Plane :=
  fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) x +
    (μ * γ₀) • ∑ j ∈ Finset.range r,
      dirichletCorrectorGrad Ω hΩ δ hδ e₂ ((2 * ((j : ℤ) - (m : ℤ) : ℝ) * δ) • e₁) x

/-- Definitional unfolding of `boundedBandStressAt`. -/
theorem boundedBandStressAt_def (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (Λ : Set Plane) (μ γ γ₀ δ : ℝ) (hδ : 0 < δ) (r m : ℕ) (x : Plane) :
    boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m x =
      fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) x +
        (μ * γ₀) • ∑ j ∈ Finset.range r,
          dirichletCorrectorGrad Ω hΩ δ hδ e₂ ((2 * ((j : ℤ) - (m : ℤ) : ℝ) * δ) • e₁) x := rfl

private abbrev bandSite (m j : ℕ) (δ : ℝ) : Plane := (2 * ((j : ℤ) - (m : ℤ) : ℝ) * δ) • e₁
private def bandLeft (m : ℕ) (δ : ℝ) : Plane := (2 * (-(m : ℤ) - 1 : ℝ) * δ) • e₁
private def bandRight (r m : ℕ) (δ : ℝ) : Plane := (2 * ((r : ℤ) - (m : ℤ) : ℝ) * δ) • e₁
private abbrev bandCorr (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (δ : ℝ) (hδ : 0 < δ) (r m : ℕ) (x : Plane) : Plane :=
  ∑ j ∈ Finset.range r, dirichletCorrectorGrad Ω hΩ δ hδ e₂ (bandSite m j δ) x
private abbrev bandEnergy {Ω : Opens Plane} (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (μ σ_c γ : ℝ) (I : Set (AntiPlanePlasticity Ω)) (p q : AntiPlanePlasticity Ω) : EReal :=
  antiPlaneEnergyChange (DirichletSubspace.pureDirichlet hΩ) μ σ_c (linearShearW1p Ω hΩ γ) I p q

private lemma volume_real_ball_pos {δ : ℝ} (hδ : 0 < δ) : 0 < volume.real (ball (0 : Plane) δ) := by
  rw [Measure.real_def]; exact volume_ball_fin_two_pos hδ 0

private lemma two_mul_int_smul_e₁_mem_lattice {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (n : ℤ) : (2 * (n : ℝ)) • e₁ ∈ Λ :=
  hΛ.elim (· ▸ two_mul_int_smul_e₁_mem_squareLattice n) (· ▸ two_mul_int_smul_e₁_mem_triLattice n)

private lemma two_mul_int_smul_e₁_mem_smul_lattice {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (δ : ℝ) (n : ℤ) :
    (2 * (n : ℝ) * δ) • e₁ ∈ δ • Λ := by
  rw [show (2 * (n : ℝ) * δ) • e₁ = δ • ((2 * (n : ℝ)) • e₁) by module]
  exact Set.smul_mem_smul_set (two_mul_int_smul_e₁_mem_lattice hΛ n)

private lemma boundedDirichletBand_add_right (Ω : Opens Plane) (γ₀ δ : ℝ) (r m : ℕ) :
    boundedDirichletBand Ω γ₀ δ r m + ballPlasticIncrement (bandRight r m δ) e₂ γ₀ δ =
      boundedDirichletBand Ω γ₀ δ (r + 1) m := by
  rw [boundedDirichletBand_def, boundedDirichletBand_def, Finset.sum_range_succ, bandRight]

private lemma boundedDirichletBand_add_left (Ω : Opens Plane) (γ₀ δ : ℝ) (r m : ℕ) :
    boundedDirichletBand Ω γ₀ δ r m + ballPlasticIncrement (bandLeft m δ) e₂ γ₀ δ =
      boundedDirichletBand Ω γ₀ δ (r + 1) (m + 1) := by
  rw [boundedDirichletBand_def, boundedDirichletBand_def, Finset.sum_range_succ', bandLeft]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by congr 1; push_cast; module)
    (by congr 1; push_cast; module)

private lemma fullSpaceStress_shiftedBand_eq {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ γ γ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (r m : ℕ) (x : Plane) :
    fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) x =
      μ • (γ • e₂ + γ₀ • ∑ j ∈ Finset.range r,
          (eshelbyGrad δ e₂ (x - bandSite m j δ) -
            (ball (bandSite m j δ) δ).indicator (fun _ ↦ e₂) x)) := by
  have hsh : ∀ j : ℕ, bandSite m j δ = (2 * (-(m : ℤ) : ℝ) * δ) • e₁ + (2 * (j : ℝ) * δ) • e₁ :=
    fun _ ↦ by push_cast; module
  have hstep : ∀ j : ℕ, (2 * (-(m : ℤ) : ℝ) * δ) • e₁ + (2 * (j : ℝ) * δ) • e₁ ∈ δ • Λ := fun j ↦
    by rw [← hsh]
       simpa only [bandSite, Int.cast_sub] using
         two_mul_int_smul_e₁_mem_smul_lattice hΛ δ ((j : ℤ) - (m : ℤ))
  have hband : fullSpaceShiftedBand γ₀ δ r m = ∑ j ∈ Finset.range r,
      ballIncR2 ((2 * (-(m : ℤ) : ℝ) * δ) • e₁ + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ :=
    Finset.sum_congr rfl fun _ _ ↦ by congr 1; push_cast; module
  rw [hband, fullSpaceStress_band_eq hΛ μ γ γ₀ hδ hstep r x]
  congr 3; exact Finset.sum_congr rfl fun j _ ↦ by rw [hsh]

private lemma fullSpaceStress_shiftedBand_scale {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ γ γ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (r m : ℕ) (x' : Plane) :
    fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) (δ • x') =
      fullSpaceStress Λ μ γ 1 (bandPlasticity r γ₀ 1) (x' + (2 * (m : ℝ)) • e₁) := by
  let x₀' : Plane := (2 * (-(m : ℤ) : ℝ)) • e₁
  have hstep₁ : ∀ j : ℕ, (2 * (j : ℝ)) • e₁ ∈ Λ := fun j ↦ by
    simpa using two_mul_int_smul_e₁_mem_lattice hΛ (j : ℤ)
  have hstep_tr : ∀ j : ℕ, x₀' + (2 * (j : ℝ)) • e₁ ∈ Λ := fun j ↦ by
    rw [show x₀' + (2 * (j : ℝ)) • e₁ = (2 * ((((j : ℤ) - (m : ℤ)) : ℤ) : ℝ)) • e₁ by
      dsimp only [x₀']; push_cast; module]
    exact two_mul_int_smul_e₁_mem_lattice hΛ ((j : ℤ) - (m : ℤ))
  have hband : fullSpaceShiftedBand γ₀ δ r m =
      ∑ j ∈ Finset.range r, ballIncR2 (δ • x₀' + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ :=
    Finset.sum_congr rfl fun _ _ ↦ by congr 1; dsimp only [x₀']; push_cast; module
  rw [hband, fullSpaceStress_band_translate_scale hΛ μ γ γ₀ hδ hstep₁ hstep_tr r,
    bandPlasticity_def, show (∑ j ∈ Finset.range r, ballIncR2 ((2 * (j : ℝ) * 1) • e₁) e₂ γ₀ 1) =
      ∑ j ∈ Finset.range r, ballIncR2 ((2 * (j : ℝ)) • e₁) e₂ γ₀ 1 from
        Finset.sum_congr rfl fun _ _ ↦ by simp only [mul_one]]
  congr 1; dsimp only [x₀']; push_cast; module

/-- The bounded-domain `L²(Ω)` stress `antiPlaneStress` of `boundedDirichletBand Ω γ₀ δ r m`
agrees a.e. on `Ω` with `boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m`. -/
theorem antiPlaneStress_boundedDirichletBand_ae_eq {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ γ γ₀ δ : ℝ) (hδ : 0 < δ) (r m : ℕ) :
    (antiPlaneStress (DirichletSubspace.pureDirichlet hΩ) μ (linearShearW1p Ω hΩ γ)
        (boundedDirichletBand Ω γ₀ δ r m) : Plane → Plane)
      =ᵐ[volume.restrict (Ω : Set Plane)] boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m := by
  induction r with
  | zero =>
    rw [show boundedDirichletBand Ω γ₀ δ 0 m = 0 by simp [boundedDirichletBand_def],
      antiPlaneStress_def, antiPlaneDisplacement_pureDirichlet_linearShearW1p_zero, sub_zero]
    filter_upwards [Lp.coeFn_smul μ (W1p.gradient (linearShearW1p Ω hΩ γ)),
      linearShearW1p_gradient_ae Ω hΩ γ] with x h1 h2
    rw [h1, Pi.smul_apply, h2, boundedBandStressAt_def,
      show fullSpaceShiftedBand γ₀ δ 0 m = 0 by simp [fullSpaceShiftedBand_def],
      fullSpaceStress_zero, Finset.range_zero, Finset.sum_empty, smul_zero, add_zero]
  | succ r ih =>
    let y : Plane := bandSite m r δ
    let s₀ := antiPlaneStress (DirichletSubspace.pureDirichlet hΩ) μ (linearShearW1p Ω hΩ γ)
      (boundedDirichletBand Ω γ₀ δ r m)
    let g₀ := W1p.gradient (displacementUpdate (DirichletSubspace.pureDirichlet hΩ) y e₂ δ)
    let q₀ := ballPlasticIncrement (Ω := Ω) y e₂ 1 δ
    rw [show boundedDirichletBand Ω γ₀ δ (r + 1) m =
        boundedDirichletBand Ω γ₀ δ r m + ballPlasticIncrement y e₂ γ₀ δ by
        rw [boundedDirichletBand_def, boundedDirichletBand_def, Finset.sum_range_succ],
      antiPlaneStress_add_ballPlasticIncrement]
    filter_upwards [Lp.coeFn_add s₀ ((γ₀ * μ) • (g₀ - q₀)), Lp.coeFn_smul (γ₀ * μ) (g₀ - q₀),
      Lp.coeFn_sub g₀ q₀, ih, displacementUpdate_pureDirichlet_gradient_ae_eq Ω hΩ δ hδ e₂ y,
      ballPlasticIncrement_coeFn (Ω := Ω) y e₂ 1 δ] with x hadd hsmul hsub hih hgrad hq
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hsub, Pi.sub_apply, hih, hgrad, hq, one_smul]
    simp only [boundedBandStressAt_def, fullSpaceStress_shiftedBand_eq hΛ μ γ γ₀ hδ,
      Finset.sum_range_succ, smul_add, y]; module

/-- On any admissible ball `ball y δ` (`y ∈ (δ • Λ) ∩ omegaDelta Ω δ`), the pointwise stress field
`boundedBandStressAt` is harmonic (covering both unactivated and already-activated band sites). -/
theorem boundedBandStressAt_harmonicOnNhd_ball {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ γ γ₀ δ : ℝ) (hδ : 0 < δ) (r m : ℕ)
    {y : Plane} (hy : y ∈ (δ • Λ) ∩ omegaDelta Ω δ) :
    HarmonicOnNhd (boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m) (ball y δ) := by
  have hball : ball y δ ⊆ (Ω : Set Plane) := ball_subset_of_mem_omegaDelta hy.2
  have hfun : boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m = fun x ↦
      μ • (γ • e₂) + (μ * γ₀) • ∑ j ∈ Finset.range r,
        ((eshelbyGrad δ e₂ (x - bandSite m j δ) -
            (ball (bandSite m j δ) δ).indicator (fun _ ↦ e₂) x) +
          dirichletCorrectorGrad Ω hΩ δ hδ e₂ (bandSite m j δ) x) := by
    funext x
    rw [boundedBandStressAt_def, fullSpaceStress_shiftedBand_eq hΛ μ γ γ₀ hδ,
      Finset.sum_add_distrib]; module
  rw [hfun]
  refine (harmonicOnNhd_const _).add ((HarmonicOnNhd.sum fun j _ ↦ ?_).const_smul)
  set yj : Plane := bandSite m j δ
  by_cases heq : y = yj
  · intro x hx
    have hconst : HarmonicOnNhd
        (fun z ↦ (-(1 / 2 : ℝ)) • e₂ + dirichletCorrectorGrad Ω hΩ δ hδ e₂ yj z) (ball y δ) :=
      (harmonicOnNhd_const _).add
        ((dirichletCorrectorGrad_harmonicOnNhd Ω hΩ δ hδ e₂ yj).mono hball)
    refine (harmonicAt_congr_nhds ?_).mpr (hconst x hx)
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    have hzj : z ∈ ball yj δ := heq ▸ hz
    rw [eshelbyGrad_ball (by simpa [mem_ball, dist_eq_norm] using hzj), indicator_of_mem hzj]
    module
  · have hyj_mem : yj ∈ δ • Λ := by
      simpa only [yj, bandSite, Int.cast_sub] using
        two_mul_int_smul_e₁_mem_smul_lattice hΛ δ ((j : ℤ) - (m : ℤ))
    have hdisj : Disjoint (ball y δ) (ball yj δ) :=
      disjoint_ball_of_mem_smul_lattice hΛ hδ hy.1 hyj_mem heq
    intro x hx
    refine (harmonicAt_congr_nhds ?_).mpr
      ((harmonicOnNhd_eshelbyGrad_add_dirichletCorrectorGrad_of_disjoint hΩ hδ e₂ hdisj hball) x hx)
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    rw [indicator_of_notMem (Set.disjoint_left.mp hdisj hz), sub_zero]

private lemma setIntegral_ball_eq_of_harmonicOnNhd_ball {u : Plane → Plane} {y : Plane} {δ : ℝ}
    (hδ : 0 < δ) (hu : HarmonicOnNhd u (ball y δ)) (hi : IntegrableOn u (ball y δ) volume) :
    ∫ x in ball y δ, u x = volume.real (ball (0 : Plane) δ) • u y := by
  let r : ℕ → ℝ := fun n ↦ δ * (1 - 1 / ((n : ℝ) + 2))
  have hr_lt : ∀ n : ℕ, r n < δ := fun n ↦ by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hsub : ∀ n : ℕ, ball y (r n) ⊆ ball y δ := fun n ↦ ball_subset_ball (hr_lt n).le
  have hr_mono : Monotone r := fun a b hab ↦ mul_le_mul_of_nonneg_left
    (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) 1) hδ.le
  have hUnion : (⋃ n : ℕ, ball y (r n)) = ball y δ := by
    refine Subset.antisymm (iUnion_subset hsub) fun x hx ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr (mem_ball.mp hx)) hδ)
    have hle : 1 / ((N : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact mem_iUnion.mpr ⟨N, mem_ball.mpr (by nlinarith [(lt_div_iff₀ hδ).mp (hle.trans_lt hN)])⟩
  have hlhs : Tendsto (fun n ↦ ∫ x in ball y (r n), u x) atTop (𝓝 (∫ x in ball y δ, u x)) := by
    simp_rw [← integral_indicator measurableSet_ball]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖(ball y δ).indicator u x‖)
      (fun n ↦ ((hi.mono_set (hsub n)).integrable_indicator
        measurableSet_ball).aestronglyMeasurable)
      (hi.integrable_indicator measurableSet_ball).norm
      (fun n ↦ ae_of_all _ fun x ↦ by
        by_cases h : x ∈ ball y (r n)
        · simp [h, hsub n h]
        · simp [h, norm_nonneg])
      (ae_of_all _ fun x ↦ by
        by_cases hxδ : x ∈ ball y δ
        · obtain ⟨N, hN⟩ := mem_iUnion.mp (hUnion.symm ▸ hxδ)
          exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ by
            simp [ball_subset_ball (hr_mono hn) hN, hxδ]⟩)
        · exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
            simp [show x ∉ ball y (r n) from fun h ↦ hxδ (hsub n h), hxδ]))
  have hmeas : Tendsto (fun n : ℕ ↦ volume (ball y (r n))) atTop (𝓝 (volume (ball y δ))) :=
    hUnion ▸ tendsto_measure_iUnion_atTop fun _ _ hab ↦ ball_subset_ball (hr_mono hab)
  have hrhs : Tendsto (fun n ↦ volume.real (ball y (r n)) • u y) atTop
      (𝓝 (volume.real (ball (0 : Plane) δ) • u y)) := by
    rw [Measure.real_def, ← Measure.addHaar_ball_center volume y δ]
    exact ((ENNReal.tendsto_toReal measure_ball_lt_top.ne).comp hmeas).smul_const (u y)
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦
    ((hu.mono (closedBall_subset_ball (hr_lt n))).setIntegral_ball_eq).symm)

/-- **Unified energy-change formula on bounded-domain horizontal bands**: valid for all admissible
sites `y ∈ (δ • Λ) ∩ omegaDelta Ω δ` (both unactivated and already-activated band sites) and any
unit direction `ν` with `ballPlasticIncrement y ν γ₀ δ ∈ I`. -/
theorem antiPlaneEnergyChange_boundedDirichletBand_eq {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (μ σ_c γ γ₀ δ : ℝ) (hγ₀ : 0 ≤ γ₀)
    (hδ : 0 < δ) (I : Set (AntiPlanePlasticity Ω)) (r m : ℕ)
    {y ν : Plane} (hy : y ∈ (δ • Λ) ∩ omegaDelta Ω δ) (hν : ‖ν‖ = 1)
    (hqI : ballPlasticIncrement (Ω := Ω) y ν γ₀ δ ∈ I) :
    antiPlaneEnergyChange (DirichletSubspace.pureDirichlet hΩ) μ σ_c
        (linearShearW1p Ω hΩ γ) I (boundedDirichletBand Ω γ₀ δ r m)
        (ballPlasticIncrement y ν γ₀ δ) =
      ((-γ₀ * volume.real (ball (0 : Plane) δ) *
          (⟪boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m y, ν⟫_ℝ - σ_c) +
        γ₀ ^ 2 * antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ
          (ballPlasticIncrement y ν 1 δ) : ℝ) : EReal) := by
  have hball : ball y δ ⊆ (Ω : Set Plane) := ball_subset_of_mem_omegaDelta hy.2
  let σLp := antiPlaneStress (DirichletSubspace.pureDirichlet hΩ) μ (linearShearW1p Ω hΩ γ)
    (boundedDirichletBand Ω γ₀ δ r m)
  let σPt := boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m
  have hae : (σLp : Plane → Plane) =ᵐ[volume.restrict (ball y δ)] σPt :=
    ae_restrict_of_ae_restrict_of_subset hball
      (antiPlaneStress_boundedDirichletBand_ae_eq hΩ hΛ μ γ γ₀ δ hδ r m)
  have hσ_int : IntegrableOn σPt (ball y δ) volume := by
    have hne : (volume.restrict (Ω : Set Plane)) (ball y δ) ≠ ⊤ :=
      ((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne
    have hLp : IntegrableOn σLp (ball y δ) volume := by
      have hi := integrableOn_Lp_of_measure_ne_top σLp one_le_two hne
      rwa [IntegrableOn, Measure.restrict_restrict_of_subset hball] at hi
    exact hLp.congr_fun_ae hae
  have hpair : ⟪σLp, ballPlasticIncrement y ν γ₀ δ⟫_ℝ =
      γ₀ * volume.real (ball (0 : Plane) δ) * ⟪σPt y, ν⟫_ℝ := by
    have hae_in : (fun x ↦ ⟪σLp x, ν⟫_ℝ) =ᵐ[volume.restrict (ball y δ)] fun x ↦ ⟪σPt x, ν⟫_ℝ :=
      hae.mono fun _ hx ↦ by dsimp only; rw [hx]
    have hcomm : ∫ x in ball y δ, ⟪σPt x, ν⟫_ℝ = ⟪∫ x in ball y δ, σPt x, ν⟫_ℝ := by
      simpa only [innerSL_apply_apply, real_inner_comm ν] using
        (innerSL ℝ ν).integral_comp_comm hσ_int
    rw [inner_ballPlasticIncrement_eq hball, integral_congr_ae hae_in, hcomm,
      setIntegral_ball_eq_of_harmonicOnNhd_ball hδ
        (boundedBandStressAt_harmonicOnNhd_ball hΩ hΛ μ γ γ₀ δ hδ r m hy) hσ_int,
      inner_smul_left, RCLike.conj_to_real]; ring
  rw [antiPlaneEnergyChange_eq_inner_add_J0 μ σ_c (linearShearW1p Ω hΩ γ) hqI, hpair,
    antiPlaneDissipation_ballPlasticIncrement σ_c hγ₀ (mem_sphere_zero_iff_norm.mpr hν) hball,
    ← Measure.real_def, ballPlasticIncrement_smul, antiPlaneJ0_smul]
  congr 1; ring

end FiniteBandStress

/-! ### 2. Perturbative stress, reduced-energy, and threshold estimates -/

section PerturbativeEstimates

private abbrev domainScale (Ω : Opens Plane) (δ : ℝ) : ℝ :=
  Metric.infDist (0 : Plane) (frontier (Ω : Set Plane)) / δ

private abbrev stabilityThreshold (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (μ σ_c γ₀ δ : ℝ) (hδ : 0 < δ) : ℝ :=
  σ_c / μ + min
    (γ₀ * (antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ
        (ballPlasticIncrement ((2 * δ) • e₁) e₂ 1 δ) /
        (μ * volume.real (ball (0 : Plane) δ)) -
      ⟪dirichletUpdateGrad Ω hΩ δ hδ e₂ 0 ((2 * δ) • e₁), e₂⟫_ℝ))
    (γ₀ * (antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ
        (ballPlasticIncrement ((-2 * δ) • e₁) e₂ 1 δ) /
        (μ * volume.real (ball (0 : Plane) δ)) -
      ⟪dirichletUpdateGrad Ω hΩ δ hδ e₂ 0 ((-2 * δ) • e₁), e₂⟫_ℝ))

private lemma diff_le_of_abs_le {a b c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c) : a - b ≤ 2 * c := by
  linarith [(abs_le.mp ha).2, (abs_le.mp hb).1]

variable {Ω : Opens Plane} {Λ : Set Plane} {μ σ_c γ₀ γ δ α : ℝ} {r m : ℕ}

private lemma L_bounds_of_le_mul (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (h0Ω : (0 : Plane) ∈ (Ω : Set Plane)) (hδ : 0 < δ) (hα : α ≤ 1 / 32)
    (hrα : (r : ℝ) ≤ α * domainScale Ω δ) :
    0 < domainScale Ω δ ∧ 32 * (r : ℝ) ≤ domainScale Ω δ ∧ 2 * (r : ℝ) ≤ domainScale Ω δ / 2 := by
  have hL : 0 < domainScale Ω δ := div_pos (infDist_frontier_pos hΩ h0Ω) hδ
  exact ⟨hL, by nlinarith, by nlinarith⟩

private lemma axis_point_mem_and_infDist (hΛ : Λ = squareLattice ∨ Λ = triLattice)
    (h0Ω : (0 : Plane) ∈ (Ω : Set Plane)) (hδ : 0 < δ) (hL2 : (2 : ℝ) ≤ domainScale Ω δ)
    (hrL : 2 * (r : ℝ) ≤ domainScale Ω δ / 2) {n : ℤ} (hn : |n| ≤ (r : ℤ)) :
    (2 * (n : ℝ) * δ) • e₁ ∈ (δ • Λ) ∩ omegaDelta Ω δ ∧
      (domainScale Ω δ / 2) * δ ≤
        Metric.infDist ((2 * (n : ℝ) * δ) • e₁) (frontier (Ω : Set Plane)) ∧
      ((2 * (n : ℝ) * δ) • e₁) 1 = 0 := by
  have hLδ : domainScale Ω δ * δ = Metric.infDist (0 : Plane) (frontier (Ω : Set Plane)) :=
    div_mul_cancel₀ _ hδ.ne'
  have hnorm : ‖(2 * (n : ℝ) * δ) • e₁ - 0‖ ≤ (domainScale Ω δ / 2) * δ := by
    have hn' : |(n : ℝ)| ≤ (r : ℝ) := by exact_mod_cast hn
    rw [sub_zero, norm_smul, norm_e₁, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos two_pos, abs_of_pos hδ]; nlinarith
  exact ⟨⟨two_mul_int_smul_e₁_mem_smul_lattice hΛ δ n,
      mem_omegaDelta_of_dist_lt hδ h0Ω (by nlinarith [hLδ, hL2])⟩,
    by linarith [infDist_frontier_sub_le Ω 0 ((2 * (n : ℝ) * δ) • e₁), hLδ, hnorm], by simp⟩

private lemma endpoint_mem_and_infDist (hΛ : Λ = squareLattice ∨ Λ = triLattice)
    (h0Ω : (0 : Plane) ∈ (Ω : Set Plane)) (hδ : 0 < δ) (hm : m < r)
    (hL2 : (2 : ℝ) ≤ domainScale Ω δ) (hrL : 2 * (r : ℝ) ≤ domainScale Ω δ / 2)
    {x : Plane} (hx : x = bandLeft m δ ∨ x = bandRight r m δ) :
    x ∈ (δ • Λ) ∩ omegaDelta Ω δ ∧
      (domainScale Ω δ / 2) * δ ≤ Metric.infDist x (frontier (Ω : Set Plane)) ∧ x 1 = 0 := by
  rcases hx with rfl | rfl
  · simpa only [bandLeft, Int.cast_sub, Int.cast_neg, Int.cast_one] using
      axis_point_mem_and_infDist hΛ h0Ω hδ hL2 hrL (n := -(m : ℤ) - 1)
        (by rw [abs_le]; constructor <;> omega)
  · simpa only [bandRight, Int.cast_sub] using
      axis_point_mem_and_infDist hΛ h0Ω hδ hL2 hrL (n := (r : ℤ) - (m : ℤ))
        (by rw [abs_le]; constructor <;> omega)

private lemma fullSpaceStress_shiftedBand_endpoints (hΛ : Λ = squareLattice ∨ Λ = triLattice)
    (hμ : 0 < μ) (hγ : 0 < γ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hr : 1 ≤ r) (m : ℕ) :
    let S := μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range r, (1 : ℝ) / ((j : ℝ) + 1) ^ 2)
    fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) (bandLeft m δ) = S • e₂ ∧
      fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) (bandRight r m δ) = S • e₂ ∧
      ‖fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) (bandLeft m δ)‖ = S ∧
      μ * (γ + γ₀ / 8) ≤ S := by
  intro S
  have heqL : fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) (bandLeft m δ) =
      fullSpaceStress Λ μ γ 1 (bandPlasticity r γ₀ 1) ((-2 : ℝ) • e₁) := by
    rw [show bandLeft m δ = δ • ((2 * (-(m : ℤ) - 1 : ℝ)) • e₁) by rw [bandLeft]; push_cast; module,
      fullSpaceStress_shiftedBand_scale hΛ μ γ γ₀ hδ]; congr 1; push_cast; module
  have heqR : fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) (bandRight r m δ) =
      fullSpaceStress Λ μ γ 1 (bandPlasticity r γ₀ 1) ((2 * (r : ℝ)) • e₁) := by
    rw [show bandRight r m δ = δ • ((2 * ((r : ℤ) - (m : ℤ) : ℝ)) • e₁) by
        rw [bandRight]; push_cast; module,
      fullSpaceStress_shiftedBand_scale hΛ μ γ γ₀ hδ]; congr 1; push_cast; module
  obtain ⟨hl, hr'⟩ := fullSpaceStress_band_endpoint_eq hΛ μ γ γ₀ r
  obtain ⟨hnl, _, hge⟩ := norm_fullSpaceStress_band_endpoint hΛ hμ hγ hγ₀ hr
  rw [heqL, heqR]; exact ⟨hl, hr', hnl, hge.trans_eq hnl⟩

private lemma fullSpaceStress_shiftedBand_gap (hΛ : Λ = squareLattice ∨ Λ = triLattice)
    (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hγ : γ₀ ≤ γ) (hr : 1 ≤ r) (m : ℕ)
    {y : Plane} (hy : y ∈ δ • Λ) (hneL : y ≠ bandLeft m δ) (hneR : y ≠ bandRight r m δ) :
    universalStressGap * μ * γ₀ ≤
      ‖fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) (bandLeft m δ)‖ -
        ‖fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) y‖ := by
  rcases Set.mem_smul_set.mp hy with ⟨y', hy', rfl⟩
  have hm_mem : (2 * (m : ℝ)) • e₁ ∈ Λ := by
    simpa using two_mul_int_smul_e₁_mem_lattice hΛ (m : ℤ)
  have hy_sh : y' + (2 * (m : ℝ)) • e₁ ∈ Λ := by
    rcases hΛ with rfl | rfl
    · exact add_mem_squareLattice hy' hm_mem
    · exact add_mem_triLattice hy' hm_mem
  have hne1 : y' + (2 * (m : ℝ)) • e₁ ≠ (-2 : ℝ) • e₁ := fun h ↦ hneL <| by
    have := congrArg (· - (2 * (m : ℝ)) • e₁) h
    simp only [add_sub_cancel_right] at this; rw [this, bandLeft]; push_cast; module
  have hne2 : y' + (2 * (m : ℝ)) • e₁ ≠ (2 * (r : ℝ)) • e₁ := fun h ↦ hneR <| by
    have := congrArg (· - (2 * (m : ℝ)) • e₁) h
    simp only [add_sub_cancel_right] at this; rw [this, bandRight]; push_cast; module
  rw [show bandLeft m δ = δ • ((2 * (-(m : ℤ) - 1 : ℝ)) • e₁) by rw [bandLeft]; push_cast; module,
    fullSpaceStress_shiftedBand_scale hΛ μ γ γ₀ hδ, fullSpaceStress_shiftedBand_scale hΛ μ γ γ₀ hδ,
    show (2 * (-(m : ℤ) - 1 : ℝ)) • e₁ + (2 * (m : ℝ)) • e₁ = (-2 : ℝ) • e₁ by push_cast; module]
  exact fullSpaceStress_band_gap_unit hΛ hμ hγ₀ hγ hr hy_sh hne1 hne2

private lemma abs_inner_corrector_diag_le (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hδ : 0 < δ) {x ξ : Plane} (hx : x ∈ (Ω : Set Plane)) (hξ : ‖ξ‖ = 1)
    (hL : 0 < domainScale Ω δ)
    (hdist : (domainScale Ω δ / 2) * δ ≤ Metric.infDist x (frontier (Ω : Set Plane))) :
    |⟪dirichletCorrectorGrad Ω hΩ δ hδ ξ x x, ξ⟫_ℝ| ≤ 4 / (domainScale Ω δ) ^ 2 := by
  have hden := mul_le_mul hdist hdist (by positivity) (lt_of_lt_of_le (by positivity) hdist).le
  exact ((abs_inner_dirichletCorrectorGrad_le hΩ hδ hx hξ hξ hx).trans
    (div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hden)).trans_eq
    (by field_simp [hδ.ne', hL.ne']; ring)

private lemma norm_corrector_sum_le (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (h0Ω : (0 : Plane) ∈ (Ω : Set Plane))
    (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hm : m < r)
    (hL2 : (2 : ℝ) ≤ domainScale Ω δ) (hrL : 2 * (r : ℝ) ≤ domainScale Ω δ / 2)
    {x : Plane} (hx : x ∈ (Ω : Set Plane)) {c : ℝ} (hc : 0 < c)
    (hdist_x : c * δ ≤ Metric.infDist x (frontier (Ω : Set Plane))) :
    ‖(μ * γ₀) • bandCorr Ω hΩ δ hδ r m x‖ ≤ 2 * μ * γ₀ * (r : ℝ) / (c * domainScale Ω δ) := by
  have hL_pos : 0 < domainScale Ω δ := lt_of_lt_of_le two_pos hL2
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖bandCorr Ω hΩ δ hδ r m x‖ ≤ (r : ℝ) * (2 / (c * domainScale Ω δ)) := by
    calc ‖bandCorr Ω hΩ δ hδ r m x‖
        ≤ ∑ j ∈ Finset.range r, ‖dirichletCorrectorGrad Ω hΩ δ hδ e₂ (bandSite m j δ) x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range r, (2 / (c * domainScale Ω δ)) := Finset.sum_le_sum fun j hj ↦ by
          rw [Finset.mem_range] at hj
          have hax := axis_point_mem_and_infDist hΛ h0Ω hδ hL2 hrL (n := (j : ℤ) - (m : ℤ))
            (by rw [abs_le]; constructor <;> omega)
          have hax_mem : bandSite m j δ ∈ (Ω : Set Plane) := by
            simpa only [Int.cast_sub] using hax.1.2.1
          have hax_inf : (domainScale Ω δ / 2) * δ ≤
              Metric.infDist (bandSite m j δ) (frontier (Ω : Set Plane)) := by
            simpa only [Int.cast_sub] using hax.2.1
          have hden := mul_le_mul hdist_x hax_inf (by positivity)
            (lt_of_lt_of_le (by positivity) hdist_x).le
          exact ((norm_dirichletCorrectorGrad_le hΩ hδ hax_mem norm_e₂ hx).trans
            (div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hden)).trans_eq
            (by field_simp [hδ.ne', hc.ne', hL_pos.ne'])
      _ = (r : ℝ) * (2 / (c * domainScale Ω δ)) := by simp
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

private lemma endpoint_corrector_sum_le (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (h0Ω : (0 : Plane) ∈ (Ω : Set Plane))
    (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hm : m < r)
    (hL2 : (2 : ℝ) ≤ domainScale Ω δ) (hrL : 2 * (r : ℝ) ≤ domainScale Ω δ / 2)
    {x : Plane} (hx : x ∈ (Ω : Set Plane))
    (hdist : (domainScale Ω δ / 2) * δ ≤ Metric.infDist x (frontier (Ω : Set Plane))) :
    ‖(μ * γ₀) • bandCorr Ω hΩ δ hδ r m x‖ ≤ 4 * μ * γ₀ * (r : ℝ) / (domainScale Ω δ) ^ 2 := by
  have hL_pos : 0 < domainScale Ω δ := lt_of_lt_of_le two_pos hL2
  exact (norm_corrector_sum_le hΩ hΛ h0Ω hμ hγ₀ hδ hm hL2 hrL hx (by positivity) hdist).trans_eq
    (by field_simp [hL_pos.ne']; ring)

private lemma stabilityinit_bounds (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (h0Ω : (0 : Plane) ∈ (Ω : Set Plane))
    (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hL4 : (4 : ℝ) ≤ domainScale Ω δ) (hγ_eq : γ = stabilityThreshold Ω hΩ μ σ_c γ₀ δ hδ) :
    |γ - σ_c / μ - γ₀ / 8| ≤ 4 * γ₀ / (domainScale Ω δ) ^ 2 := by
  have hL_pos : 0 < domainScale Ω δ := by linarith
  have hvol_pos := volume_real_ball_pos hδ
  have hterm : ∀ s : ℤ, |s| = 1 →
      let x : Plane := (2 * (s : ℝ) * δ) • e₁
      |γ₀ * (antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ
          (ballPlasticIncrement x e₂ 1 δ) / (μ * volume.real (ball (0 : Plane) δ)) -
        ⟪dirichletUpdateGrad Ω hΩ δ hδ e₂ 0 x, e₂⟫_ℝ) - γ₀ / 8| ≤
        4 * γ₀ / (domainScale Ω δ) ^ 2 := by
    intro s hs; dsimp only; set x : Plane := (2 * (s : ℝ) * δ) • e₁
    have hax := axis_point_mem_and_infDist hΛ h0Ω hδ (by linarith)
      (by push_cast; linarith) (r := 1) (n := s) (by omega)
    have hJ0 : antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ
        (ballPlasticIncrement x e₂ 1 δ) / (μ * volume.real (ball (0 : Plane) δ)) =
        1 / 4 - (1 / 2) * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ := by
      rw [antiPlaneJ0_pureDirichlet_eq hΩ μ hδ norm_e₂ hax.1.2]
      dsimp only [x]; field_simp [hμ.ne', hvol_pos.ne']
    have hesh : ⟪eshelbyGrad δ e₂ (x - 0), e₂⟫_ℝ = 1 / 8 := by
      have hs1 : |(s : ℝ)| = 1 := by exact_mod_cast hs
      have hs2 : (s : ℝ) ^ 2 = 1 := by nlinarith [sq_abs (s : ℝ)]
      have hnot : (2 * (s : ℝ)) • e₁ ∉ ball (0 : Plane) 1 := by
        rw [mem_ball_zero_iff, not_lt, norm_smul, norm_e₁, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos two_pos, hs1]; norm_num
      rw [show x - 0 = δ • ((2 * (s : ℝ)) • e₁) by dsimp only [x]; module,
        eshelbyGrad_smul_arg hδ, eshelbyGrad_e₂_compl_ball hnot]
      simp only [inner_e₂_right, PiLp.smul_apply, e₁_apply_zero, e₁_apply_one, smul_eq_mul,
        mul_one, mul_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show ((2 * (s : ℝ)) ^ 2 + 0 ^ 2) ^ 2 = 16 by nlinarith [hs2]]; nlinarith [hs2]
    have hc1 := abs_inner_corrector_diag_le hΩ hδ hax.1.2.1 norm_e₂ hL_pos hax.2.1
    have hc2 : |⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ 0 x, e₂⟫_ℝ| ≤ 2 / (domainScale Ω δ) ^ 2 := by
      have hLδ : domainScale Ω δ * δ = Metric.infDist (0 : Plane) (frontier (Ω : Set Plane)) :=
        div_mul_cancel₀ _ hδ.ne'
      have hden := mul_le_mul hax.2.1 hLδ.le (by positivity)
        (lt_of_lt_of_le (by positivity) hax.2.1).le
      exact ((abs_inner_dirichletCorrectorGrad_le hΩ hδ h0Ω norm_e₂ norm_e₂ hax.1.2.1).trans
        (div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hden)).trans_eq
        (by field_simp [hδ.ne', hL_pos.ne'])
    rw [hJ0, dirichletUpdateGrad_def, inner_add_left, hesh,
      show γ₀ * (1 / 4 - (1 / 2) * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ -
        (1 / 8 + ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ 0 x, e₂⟫_ℝ)) - γ₀ / 8 =
        -γ₀ * ((1 / 2) * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ +
          ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ 0 x, e₂⟫_ℝ) by ring,
      abs_mul, abs_neg, abs_of_pos hγ₀]
    have htri := abs_add_le ((1 / 2 : ℝ) * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ)
      ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ 0 x, e₂⟫_ℝ
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)] at htri
    exact (mul_le_mul_of_nonneg_left
      (show |(1 / 2 : ℝ) * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ +
        ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ 0 x, e₂⟫_ℝ| ≤
        (1 / 2) * (4 / (domainScale Ω δ) ^ 2) + 2 / (domainScale Ω δ) ^ 2 by linarith)
      hγ₀.le).trans_eq (by ring)
  have hp := hterm 1 (by decide)
  have hm := hterm (-1) (by decide)
  simp only [Int.cast_one, mul_one, Int.cast_neg, mul_neg] at hp hm
  rw [hγ_eq, add_sub_cancel_left, ← min_sub_sub_right]
  rw [abs_le] at hp hm ⊢
  exact ⟨le_min hp.1 hm.1, (min_le_left _ _).trans hp.2⟩

private lemma endpoint_energy_upper (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (h0Ω : (0 : Plane) ∈ (Ω : Set Plane))
    (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hγ : γ₀ ≤ γ)
    {I : Set (AntiPlanePlasticity Ω)} (hr : 1 ≤ r) (hm : m < r)
    (hL2 : (2 : ℝ) ≤ domainScale Ω δ) (hrL : 2 * (r : ℝ) ≤ domainScale Ω δ / 2)
    {x : Plane} (hx : x = bandLeft m δ ∨ x = bandRight r m δ)
    (hqI : ballPlasticIncrement (Ω := Ω) x e₂ γ₀ δ ∈ I) :
    let S := ‖fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) (bandLeft m δ)‖
    bandEnergy hΩ μ σ_c γ I (boundedDirichletBand Ω γ₀ δ r m) (ballPlasticIncrement x e₂ γ₀ δ) ≤
      ((-γ₀ * volume.real (ball (0 : Plane) δ) *
        (S - σ_c - μ * γ₀ / 4 -
          4 * μ * γ₀ * ((r : ℝ) + 1) / (domainScale Ω δ) ^ 2) : ℝ) : EReal) := by
  intro S
  have hL_pos : 0 < domainScale Ω δ := lt_of_lt_of_le two_pos hL2
  have hax := endpoint_mem_and_infDist hΛ h0Ω hδ hm hL2 hrL hx
  have hfull_eq : fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) x = S • e₂ := by
    obtain ⟨hl, hr', hnl, _⟩ :=
      fullSpaceStress_shiftedBand_endpoints hΛ hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ hδ hr m
    rcases hx with rfl | rfl <;> [rw [hl, show S = _ from hnl]; rw [hr', show S = _ from hnl]]
  have hcorr_sum := endpoint_corrector_sum_le hΩ hΛ h0Ω hμ hγ₀ hδ hm hL2 hrL hax.1.2.1 hax.2.1
  have hstress_lo : S - 4 * μ * γ₀ * (r : ℝ) / (domainScale Ω δ) ^ 2 ≤
      ⟪boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m x, e₂⟫_ℝ := by
    rw [boundedBandStressAt_def, hfull_eq, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_e₂, one_pow, mul_one]
    have hcs := abs_real_inner_le_norm ((μ * γ₀) • bandCorr Ω hΩ δ hδ r m x) e₂
    rw [norm_e₂, mul_one] at hcs; linarith [(neg_le_abs _).trans (hcs.trans hcorr_sum)]
  have hdiag := abs_inner_corrector_diag_le hΩ hδ hax.1.2.1 norm_e₂ hL_pos hax.2.1
  rw [bandEnergy, antiPlaneEnergyChange_boundedDirichletBand_eq hΩ hΛ μ σ_c γ γ₀ δ hγ₀.le hδ I r m
    hax.1 norm_e₂ hqI, antiPlaneJ0_pureDirichlet_eq hΩ μ hδ norm_e₂ hax.1.2, EReal.coe_le_coe_iff]
  have hmul : -(2 * μ * γ₀ / (domainScale Ω δ) ^ 2) ≤
      (μ * γ₀ / 2) * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ :=
    (mul_le_mul_of_nonneg_left (abs_le.mp hdiag).1 (by positivity)).trans_eq' (by ring)
  have h4 : (0 : ℝ) ≤ 2 * μ * γ₀ / (domainScale Ω δ) ^ 2 := by positivity
  have hsub : 4 * μ * γ₀ * ((r : ℝ) + 1) / (domainScale Ω δ) ^ 2 =
      4 * μ * γ₀ * (r : ℝ) / (domainScale Ω δ) ^ 2 +
        2 * μ * γ₀ / (domainScale Ω δ) ^ 2 + 2 * μ * γ₀ / (domainScale Ω δ) ^ 2 := by ring
  set V := volume.real (ball (0 : Plane) δ)
  rw [show -γ₀ * V * (⟪boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m x, e₂⟫_ℝ - σ_c) +
      γ₀ ^ 2 * ((μ / 4) * V - (μ / 2) * V * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ) =
      -γ₀ * V * (⟪boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m x, e₂⟫_ℝ - σ_c - μ * γ₀ / 4 +
        (μ * γ₀ / 2) * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ) by ring]
  exact mul_le_mul_of_nonpos_left (by linarith)
    (by linarith [mul_pos hγ₀ (volume_real_ball_pos hδ)])

private lemma off_endpoint_energy_gt (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (h0Ω : (0 : Plane) ∈ (Ω : Set Plane))
    (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hγ : γ₀ ≤ γ)
    (hα_le1 : α ≤ 1 / 32) (hα_le2 : α ≤ universalStressGap / 16)
    {I : Set (AntiPlanePlasticity Ω)} (hr : 1 ≤ r) (hm : m < r)
    (hrα : (r : ℝ) ≤ α * domainScale Ω δ)
    {x y ν : Plane} (hx : x = bandLeft m δ ∨ x = bandRight r m δ)
    (hy : y ∈ (δ • Λ) ∩ omegaDelta Ω δ) (hneL : y ≠ bandLeft m δ) (hneR : y ≠ bandRight r m δ)
    (hν : ‖ν‖ = 1) (hxI : ballPlasticIncrement (Ω := Ω) x e₂ γ₀ δ ∈ I)
    (hyI : ballPlasticIncrement (Ω := Ω) y ν γ₀ δ ∈ I) :
    bandEnergy hΩ μ σ_c γ I (boundedDirichletBand Ω γ₀ δ r m) (ballPlasticIncrement x e₂ γ₀ δ) <
      bandEnergy hΩ μ σ_c γ I (boundedDirichletBand Ω γ₀ δ r m)
        (ballPlasticIncrement y ν γ₀ δ) := by
  obtain ⟨hL_pos, h32r, hrL⟩ := L_bounds_of_le_mul hΩ h0Ω hδ hα_le1 hrα
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hL32 : (32 : ℝ) ≤ domainScale Ω δ := by linarith
  have hL2 : (2 : ℝ) ≤ domainScale Ω δ := by linarith
  refine lt_of_le_of_lt (endpoint_energy_upper hΩ hΛ h0Ω hμ hγ₀ hδ hγ hr hm hL2 hrL hx hxI) ?_
  rw [bandEnergy, antiPlaneEnergyChange_boundedDirichletBand_eq hΩ hΛ μ σ_c γ γ₀ δ hγ₀.le hδ I r m
    hy hν hyI, EReal.coe_lt_coe_iff]
  have hJ := mul_le_mul_of_nonneg_left (antiPlaneJ0_pureDirichlet_ge hΩ hμ.le hδ hν hy.2)
    (sq_nonneg γ₀)
  have hcorr := norm_corrector_sum_le hΩ hΛ h0Ω hμ hγ₀ hδ hm hL2 hrL hy.2.1 one_pos
    (by simpa only [one_mul] using hy.2.2)
  rw [one_mul] at hcorr
  have hgap := fullSpaceStress_shiftedBand_gap hΛ hμ hγ₀ hδ hγ hr m hy.1 hneL hneR
  have hinner_le : ⟪boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m y, ν⟫_ℝ ≤
      ‖fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) (bandLeft m δ)‖ -
        universalStressGap * μ * γ₀ + 2 * μ * γ₀ * (r : ℝ) / domainScale Ω δ := by
    have h1 := (real_inner_le_norm (boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m y) ν).trans_eq
      (by rw [hν, mul_one])
    have h2 : ‖boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m y‖ ≤
        ‖fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) y‖ +
          ‖(μ * γ₀) • bandCorr Ω hΩ δ hδ r m y‖ := norm_add_le _ _
    linarith
  have hfrac1 : (r : ℝ) / domainScale Ω δ ≤ α := (div_le_iff₀ hL_pos).mpr hrα
  have hfrac2 : 4 * ((r : ℝ) + 1) / (domainScale Ω δ) ^ 2 ≤ α := by
    rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]; nlinarith [hrα, hL32]
  have hstrict : 2 * μ * γ₀ * (r : ℝ) / domainScale Ω δ +
      4 * μ * γ₀ * ((r : ℝ) + 1) / (domainScale Ω δ) ^ 2 < universalStressGap * μ * γ₀ :=
    ((mul_lt_mul_of_pos_left
      (show 2 * ((r : ℝ) / domainScale Ω δ) + 4 * ((r : ℝ) + 1) / (domainScale Ω δ) ^ 2 <
        universalStressGap by linarith [universalStressGap_pos])
      (mul_pos hμ hγ₀)).trans_eq' (by ring)).trans_eq (by ring)
  have hK : 0 < γ₀ * volume.real (ball (0 : Plane) δ) := mul_pos hγ₀ (volume_real_ball_pos hδ)
  have h1 := mul_pos hK (show 0 < universalStressGap * μ * γ₀ -
    2 * μ * γ₀ * (r : ℝ) / domainScale Ω δ -
    4 * μ * γ₀ * ((r : ℝ) + 1) / (domainScale Ω δ) ^ 2 by linarith)
  have h2 := mul_nonpos_of_nonneg_of_nonpos hK.le (show
    ⟪boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m y, ν⟫_ℝ -
      (‖fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) (bandLeft m δ)‖ -
        universalStressGap * μ * γ₀ + 2 * μ * γ₀ * (r : ℝ) / domainScale Ω δ) ≤ 0 by linarith)
  linarith

private lemma ereal_min_coe (a b : ℝ) : min (a : EReal) (b : EReal) = ((min a b : ℝ) : EReal) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

private lemma endpoint_energy_one_min_zero (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (h0Ω : (0 : Plane) ∈ (Ω : Set Plane))
    (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hL4 : (4 : ℝ) ≤ domainScale Ω δ) (hγ_eq : γ = stabilityThreshold Ω hΩ μ σ_c γ₀ δ hδ)
    {I : Set (AntiPlanePlasticity Ω)}
    (hL_I : ballPlasticIncrement (Ω := Ω) (bandLeft 0 δ) e₂ γ₀ δ ∈ I)
    (hR_I : ballPlasticIncrement (Ω := Ω) (bandRight 1 0 δ) e₂ γ₀ δ ∈ I) :
    min (bandEnergy hΩ μ σ_c γ I (boundedDirichletBand Ω γ₀ δ 1 0)
          (ballPlasticIncrement (bandLeft 0 δ) e₂ γ₀ δ))
        (bandEnergy hΩ μ σ_c γ I (boundedDirichletBand Ω γ₀ δ 1 0)
          (ballPlasticIncrement (bandRight 1 0 δ) e₂ γ₀ δ)) = 0 := by
  have hvol_pos := volume_real_ball_pos hδ
  have heval : ∀ s : ℤ, |s| = 1 →
      let x : Plane := (2 * (s : ℝ) * δ) • e₁
      ballPlasticIncrement (Ω := Ω) x e₂ γ₀ δ ∈ I →
      bandEnergy hΩ μ σ_c γ I (boundedDirichletBand Ω γ₀ δ 1 0) (ballPlasticIncrement x e₂ γ₀ δ) =
        ((-γ₀ * volume.real (ball (0 : Plane) δ) * μ *
          (γ - σ_c / μ - γ₀ * (antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ
            (ballPlasticIncrement x e₂ 1 δ) / (μ * volume.real (ball (0 : Plane) δ)) -
          ⟪dirichletUpdateGrad Ω hΩ δ hδ e₂ 0 x, e₂⟫_ℝ)) : ℝ) : EReal) := by
    intro s hs; dsimp only; intro hxI; set x : Plane := (2 * (s : ℝ) * δ) • e₁
    have hax := axis_point_mem_and_infDist hΛ h0Ω hδ (by linarith)
      (by push_cast; linarith) (r := 1) (n := s) (by omega)
    rw [bandEnergy, antiPlaneEnergyChange_boundedDirichletBand_eq hΩ hΛ μ σ_c γ γ₀ δ hγ₀.le hδ I
      1 0 hax.1 norm_e₂ hxI]
    have hx_not0 : x ∉ ball (0 : Plane) δ := by
      have hs1 : |(s : ℝ)| = 1 := by exact_mod_cast hs
      rw [mem_ball_zero_iff, not_lt, norm_smul, norm_e₁, mul_one, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_of_pos two_pos, abs_of_pos hδ, hs1]; linarith
    have hσx : boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ 1 0 x =
        (μ * γ) • e₂ + (μ * γ₀) • dirichletUpdateGrad Ω hΩ δ hδ e₂ 0 x := by
      rw [boundedBandStressAt_def, fullSpaceStress_shiftedBand_eq hΛ μ γ γ₀ hδ,
        Finset.range_one, Finset.sum_singleton, Finset.sum_singleton]
      simp only [bandSite, Nat.cast_zero, sub_self, Int.cast_zero, mul_zero, zero_mul, zero_smul,
        indicator_of_notMem hx_not0, sub_zero, dirichletUpdateGrad_def]; module
    rw [hσx, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_e₂, one_pow, mul_one]
    congr 1; field_simp [hμ.ne', hvol_pos.ne']; ring
  have hL_eq : bandLeft 0 δ = (2 * ((-1 : ℤ) : ℝ) * δ) • e₁ := by rw [bandLeft]; push_cast; module
  have hR_eq : bandRight 1 0 δ = (2 * ((1 : ℤ) : ℝ) * δ) • e₁ := by
    rw [bandRight]; push_cast; module
  rw [hL_eq] at hL_I ⊢; rw [hR_eq] at hR_I ⊢
  rw [heval (-1) (by decide) hL_I, heval 1 (by decide) hR_I, ereal_min_coe, ← EReal.coe_zero]
  congr 1; simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]
  set A : ℝ := γ₀ * (antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ
    (ballPlasticIncrement ((2 * δ) • e₁) e₂ 1 δ) / (μ * volume.real (ball (0 : Plane) δ)) -
    ⟪dirichletUpdateGrad Ω hΩ δ hδ e₂ 0 ((2 * δ) • e₁), e₂⟫_ℝ)
  set B : ℝ := γ₀ * (antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ
    (ballPlasticIncrement ((-2 * δ) • e₁) e₂ 1 δ) / (μ * volume.real (ball (0 : Plane) δ)) -
    ⟪dirichletUpdateGrad Ω hΩ δ hδ e₂ 0 ((-2 * δ) • e₁), e₂⟫_ℝ)
  have hK : 0 < γ₀ * volume.real (ball (0 : Plane) δ) * μ := by positivity
  rw [show γ - σ_c / μ = min A B by rw [hγ_eq, add_sub_cancel_left]]
  rcases le_total A B with hAB | hBA
  · rw [min_eq_left hAB, sub_self, mul_zero]
    exact min_eq_right (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
  · rw [min_eq_right hBA, sub_self, mul_zero]
    exact min_eq_left (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))

private lemma endpoint_energy_neg_of_two_le (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (h0Ω : (0 : Plane) ∈ (Ω : Set Plane))
    (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hγ : γ₀ ≤ γ)
    (hα_le1 : α ≤ 1 / 32) (hγ_eq : γ = stabilityThreshold Ω hΩ μ σ_c γ₀ δ hδ)
    {I : Set (AntiPlanePlasticity Ω)} (hr2 : 2 ≤ r) (hm : m < r)
    (hrα : (r : ℝ) ≤ α * domainScale Ω δ)
    {x : Plane} (hx : x = bandLeft m δ ∨ x = bandRight r m δ)
    (hqI : ballPlasticIncrement (Ω := Ω) x e₂ γ₀ δ ∈ I) :
    bandEnergy hΩ μ σ_c γ I (boundedDirichletBand Ω γ₀ δ r m)
      (ballPlasticIncrement x e₂ γ₀ δ) < 0 := by
  obtain ⟨hL_pos, h32r, hrL⟩ := L_bounds_of_le_mul hΩ h0Ω hδ hα_le1 hrα
  have hr2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hL64 : (64 : ℝ) ≤ domainScale Ω δ := by linarith
  refine lt_of_le_of_lt
    (endpoint_energy_upper hΩ hΛ h0Ω hμ hγ₀ hδ hγ (by omega) hm (by linarith) hrL hx hqI) ?_
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
  have hstab := (abs_le.mp (stabilityinit_bounds hΩ hΛ h0Ω hμ hγ₀ hδ (by linarith) hγ_eq)).1
  have hsum_ge : (5 / 4 : ℝ) ≤ ∑ j ∈ Finset.range r, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range r := fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢; omega
    exact (by norm_num : (5 / 4 : ℝ) = ∑ j ∈ ({0, 1} : Finset ℕ), (1 : ℝ) / ((j : ℝ) + 1) ^ 2)
      |>.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
  obtain ⟨_, _, hnl, _⟩ :=
    fullSpaceStress_shiftedBand_endpoints hΛ hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ hδ (r := r) (by omega) m
  have hS_ge : μ * (γ + (5 / 32 : ℝ) * γ₀) ≤
      ‖fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) (bandLeft m δ)‖ := by
    rw [hnl]; nlinarith
  have hμγ : -(4 * μ * γ₀ / (domainScale Ω δ) ^ 2) ≤ μ * γ - σ_c - μ * γ₀ / 8 :=
    ((mul_le_mul_of_nonneg_left hstab hμ.le).trans_eq (by field_simp [hμ.ne'])).trans_eq' (by ring)
  have herr : (4 + 4 * ((r : ℝ) + 1)) / (domainScale Ω δ) ^ 2 ≤ 1 / 128 := by
    rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]; nlinarith [h32r, hL64]
  have h4 := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ μ * γ₀)
  have hrew : 4 * μ * γ₀ / (domainScale Ω δ) ^ 2 +
      4 * μ * γ₀ * ((r : ℝ) + 1) / (domainScale Ω δ) ^ 2 =
      μ * γ₀ * ((4 + 4 * ((r : ℝ) + 1)) / (domainScale Ω δ) ^ 2) := by ring
  exact mul_neg_of_neg_of_pos (by linarith [mul_pos hγ₀ (volume_real_ball_pos hδ)])
    (by linarith [mul_pos hμ hγ₀])

end PerturbativeEstimates

/-! ### 3. Shared cascade induction for unit-direction sets -/

section CascadeInduction

private def dirIncrements (Ω : Opens Plane) (Λ : Set Plane) (S : Set Plane) (γ₀ δ : ℝ) :
    Set (AntiPlanePlasticity Ω) :=
  {0} ∪ {q | ∃ ν ∈ S, ∃ y ∈ (δ • Λ) ∩ omegaDelta Ω δ, q = ballPlasticIncrement y ν γ₀ δ}

variable {Ω : Opens Plane} {Λ : Set Plane} {μ σ_c γ₀ γ δ α : ℝ}

private lemma boundedDirichletBand_ne_init (hΛ : Λ = squareLattice ∨ Λ = triLattice)
    (h0Ω : (0 : Plane) ∈ (Ω : Set Plane)) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) {k m : ℕ}
    (hk : 1 ≤ k) (hm : m ≤ k) (hL4 : (4 : ℝ) ≤ domainScale Ω δ) :
    boundedDirichletBand Ω γ₀ δ (k + 1) m ≠ ballPlasticIncrement 0 e₂ γ₀ δ := by
  let j₀ : ℕ := if m = 0 then 1 else m - 1
  have hj₀_mem : j₀ ∈ Finset.range (k + 1) := by
    rw [Finset.mem_range]; dsimp only [j₀]; split_ifs <;> omega
  have hj₀_abs : |(j₀ : ℤ) - (m : ℤ)| ≤ (1 : ℤ) := by
    dsimp only [j₀]; split_ifs <;> (rw [abs_le]; constructor <;> omega)
  have hj₀_ne : (j₀ : ℤ) - (m : ℤ) ≠ 0 := by dsimp only [j₀]; split_ifs <;> omega
  let y₀ : Plane := bandSite m j₀ δ
  have hax := axis_point_mem_and_infDist hΛ h0Ω hδ (by linarith) (by push_cast; linarith) hj₀_abs
  have hy₀_mem : y₀ ∈ (δ • Λ) ∩ omegaDelta Ω δ := by simpa only [y₀, Int.cast_sub] using hax.1
  have hball : ball y₀ δ ⊆ (Ω : Set Plane) := ball_subset_of_mem_omegaDelta hy₀_mem.2
  have h0_mem : (0 : Plane) ∈ δ • Λ := by
    simpa using two_mul_int_smul_e₁_mem_smul_lattice hΛ δ 0
  have hy₀_ne0 : y₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : Plane ↦ v 0) h
    simp only [y₀, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one, PiLp.zero_apply] at h0
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hj₀_ne)) hδ.ne' h0
  have hinner_disj : ∀ z : Plane, Disjoint (ball z δ) (ball y₀ δ) →
      ⟪ballPlasticIncrement (Ω := Ω) z e₂ γ₀ δ, ballPlasticIncrement y₀ e₂ 1 δ⟫_ℝ = 0 := by
    intro z hdisj; rw [inner_ballPlasticIncrement_eq hball, one_mul]
    have hae : (fun x ↦ ⟪(ballPlasticIncrement (Ω := Ω) z e₂ γ₀ δ) x, e₂⟫_ℝ)
        =ᵐ[volume.restrict (ball y₀ δ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hball
          (ballPlasticIncrement_coeFn (Ω := Ω) z e₂ γ₀ δ),
        ae_restrict_mem measurableSet_ball] with x hx1 hx2
      rw [hx1, indicator_of_notMem (Set.disjoint_right.mp hdisj hx2), inner_zero_left]
    rw [integral_congr_ae hae, integral_zero]
  intro heq
  have hin := congrArg (fun p : AntiPlanePlasticity Ω ↦ ⟪p, ballPlasticIncrement y₀ e₂ 1 δ⟫_ℝ) heq
  have hrhs := hinner_disj 0 (disjoint_ball_of_mem_smul_lattice hΛ hδ h0_mem hy₀_mem.1 hy₀_ne0.symm)
  have hlhs : ⟪boundedDirichletBand Ω γ₀ δ (k + 1) m, ballPlasticIncrement y₀ e₂ 1 δ⟫_ℝ =
      γ₀ * volume.real (ball (0 : Plane) δ) := by
    rw [boundedDirichletBand_def, sum_inner, ← Finset.add_sum_erase _ _ hj₀_mem]
    have hrest : ∑ j ∈ (Finset.range (k + 1)).erase j₀,
        ⟪ballPlasticIncrement (Ω := Ω) (bandSite m j δ) e₂ γ₀ δ,
          ballPlasticIncrement y₀ e₂ 1 δ⟫_ℝ = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_erase] at hj
      have hyj_mem : bandSite m j δ ∈ δ • Λ := by
        simpa only [bandSite, Int.cast_sub] using
          two_mul_int_smul_e₁_mem_smul_lattice hΛ δ ((j : ℤ) - (m : ℤ))
      have hne : bandSite m j δ ≠ y₀ := fun h ↦ by
        have h0 := congrArg (fun v : Plane ↦ v 0) h
        simp only [y₀, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one] at h0
        have heq_mul : (2 * δ) * ((j : ℝ) - (m : ℝ)) = (2 * δ) * ((j₀ : ℝ) - (m : ℝ)) := by
          push_cast at h0; linarith
        have hcancel := mul_left_cancel₀ (by positivity : 2 * δ ≠ 0) heq_mul
        have hjR : (j : ℝ) = (j₀ : ℝ) := by linarith
        exact hj.1 (Nat.cast_injective hjR)
      exact hinner_disj _ (disjoint_ball_of_mem_smul_lattice hΛ hδ hyj_mem hy₀_mem.1 hne)
    rw [hrest, add_zero, inner_ballPlasticIncrement_eq hball, one_mul]
    have hae : (fun x ↦ ⟪(ballPlasticIncrement (Ω := Ω) y₀ e₂ γ₀ δ) x, e₂⟫_ℝ)
        =ᵐ[volume.restrict (ball y₀ δ)] fun _ ↦ γ₀ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hball
          (ballPlasticIncrement_coeFn (Ω := Ω) y₀ e₂ γ₀ δ),
        ae_restrict_mem measurableSet_ball] with x hx1 hx2
      rw [hx1, indicator_of_mem hx2, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_e₂, one_pow, mul_one]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real_def,
      Measure.addHaar_ball_center volume y₀ δ, ← Measure.real_def, mul_comm]
  linarith [mul_pos hγ₀ (volume_real_ball_pos hδ), hlhs.symm.trans (hin.trans hrhs)]

private lemma argmin_band_core (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (h0Ω : (0 : Plane) ∈ (Ω : Set Plane))
    (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hγ : γ₀ ≤ γ)
    (hα_le1 : α ≤ 1 / 32) (hα_le2 : α ≤ universalStressGap / 16)
    (hγ_eq : γ = stabilityThreshold Ω hΩ μ σ_c γ₀ δ hδ)
    {S : Set Plane} (he₂S : e₂ ∈ S) (hS_unit : ∀ ν ∈ S, ‖ν‖ = 1)
    {r m : ℕ} (hr : 1 ≤ r) (hm : m < r) (hrα : (r : ℝ) ≤ α * domainScale Ω δ)
    (hdir_uniq : ∀ x, (x = bandLeft m δ ∨ x = bandRight r m δ) → ∀ ν ∈ S, ν ≠ e₂ →
      bandEnergy hΩ μ σ_c γ (dirIncrements Ω Λ S γ₀ δ) (boundedDirichletBand Ω γ₀ δ r m)
        (ballPlasticIncrement x e₂ γ₀ δ) <
      bandEnergy hΩ μ σ_c γ (dirIncrements Ω Λ S γ₀ δ) (boundedDirichletBand Ω γ₀ δ r m)
        (ballPlasticIncrement x ν γ₀ δ)) :
    let F := bandEnergy hΩ μ σ_c γ (dirIncrements Ω Λ S γ₀ δ) (boundedDirichletBand Ω γ₀ δ r m)
    let qL : AntiPlanePlasticity Ω := ballPlasticIncrement (bandLeft m δ) e₂ γ₀ δ
    let qR : AntiPlanePlasticity Ω := ballPlasticIncrement (bandRight r m δ) e₂ γ₀ δ
    (∃ q ∈ antiPlaneArgmin F, q ≠ 0) ∧ (∀ q ∈ antiPlaneArgmin F, q = 0 ∨ q = qL ∨ q = qR) ∧
      (r = 1 → (0 : AntiPlanePlasticity Ω) ∈ antiPlaneArgmin F) ∧
      (2 ≤ r → (0 : AntiPlanePlasticity Ω) ∉ antiPlaneArgmin F) := by
  intro F qL qR
  set I := dirIncrements Ω Λ S γ₀ δ
  obtain ⟨_, h32r, hrL⟩ := L_bounds_of_le_mul hΩ h0Ω hδ hα_le1 hrα
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hL4 : (4 : ℝ) ≤ domainScale Ω δ := by linarith
  have h0I : (0 : AntiPlanePlasticity Ω) ∈ I := Or.inl rfl
  have haxL := (endpoint_mem_and_infDist hΛ h0Ω hδ hm (by linarith) hrL (Or.inl rfl)).1
  have haxR := (endpoint_mem_and_infDist hΛ h0Ω hδ hm (by linarith) hrL (Or.inr rfl)).1
  have hqLI : qL ∈ I := Or.inr ⟨e₂, he₂S, bandLeft m δ, haxL, rfl⟩
  have hqRI : qR ∈ I := Or.inr ⟨e₂, he₂S, bandRight r m δ, haxR, rfl⟩
  have he₂_ne0 : (e₂ : Plane) ≠ 0 := fun h ↦ by have := congrArg norm h; simp at this
  have hqL_ne0 : qL ≠ 0 :=
    ballPlasticIncrement_ne_zero hδ (ball_subset_of_mem_omegaDelta haxL.2) hγ₀.ne' he₂_ne0
  have hqR_ne0 : qR ≠ 0 :=
    ballPlasticIncrement_ne_zero hδ (ball_subset_of_mem_omegaDelta haxR.2) hγ₀.ne' he₂_ne0
  obtain ⟨qStar, hqStar_eq, hqStar_min⟩ :
      ∃ qStar : AntiPlanePlasticity Ω, (qStar = qL ∨ qStar = qR) ∧ F qStar = min (F qL) (F qR) :=
    (le_total (F qL) (F qR)).elim (fun h ↦ ⟨qL, Or.inl rfl, (min_eq_left h).symm⟩)
      (fun h ↦ ⟨qR, Or.inr rfl, (min_eq_right h).symm⟩)
  have hqStar_le_nz : ∀ q ∈ I, q ≠ 0 → F qStar ≤ F q ∧ (q ≠ qL → q ≠ qR → F qStar < F q) := by
    intro q hq hq0
    rcases hq with rfl | ⟨ν, hνS, y, hy, rfl⟩
    · exact absurd rfl hq0
    · by_cases hEnd : y = bandLeft m δ ∨ y = bandRight r m δ
      · have hle : F qStar ≤ F (ballPlasticIncrement y e₂ γ₀ δ) :=
          hqStar_min ▸ hEnd.elim (· ▸ min_le_left _ _) (· ▸ min_le_right _ _)
        by_cases hνe : ν = e₂
        · subst hνe
          refine ⟨hle, fun hL hR ↦ ?_⟩
          rcases hEnd with rfl | rfl
          · exact absurd rfl hL
          · exact absurd rfl hR
        · have hlt := lt_of_le_of_lt hle (hdir_uniq y hEnd ν hνS hνe)
          exact ⟨hlt.le, fun _ _ ↦ hlt⟩
      · push Not at hEnd
        have hlt := lt_of_le_of_lt (hqStar_min ▸ min_le_left _ _)
          (off_endpoint_energy_gt hΩ hΛ h0Ω hμ hγ₀ hδ hγ hα_le1 hα_le2 hr hm hrα
            (Or.inl rfl) hy hEnd.1 hEnd.2 (hS_unit ν hνS) hqLI (Or.inr ⟨ν, hνS, y, hy, rfl⟩))
        exact ⟨hlt.le, fun _ _ ↦ hlt⟩
  have hF0 : F 0 = 0 := antiPlaneEnergyChange_zero μ σ_c (linearShearW1p Ω hΩ γ) h0I _
  have hqStar_le0 : F qStar ≤ 0 := by
    rcases eq_or_lt_of_le hr with rfl | hgt
    · have hm0 : m = 0 := by omega
      subst hm0
      exact (hqStar_min.trans
        (endpoint_energy_one_min_zero hΩ hΛ h0Ω hμ hγ₀ hδ hL4 hγ_eq hqLI hqRI)).le
    · exact (hqStar_min ▸ lt_of_le_of_lt (min_le_left _ _)
        (endpoint_energy_neg_of_two_le hΩ hΛ h0Ω hμ hγ₀ hδ hγ hα_le1 hγ_eq hgt hm hrα
          (Or.inl rfl) hqLI)).le
  have hqStar_min_all : qStar ∈ antiPlaneArgmin F := by
    rw [mem_antiPlaneArgmin_energyChange_iff μ σ_c (linearShearW1p Ω hΩ γ) h0I]
    intro q'
    by_cases hq'I : q' ∈ I
    · by_cases hq'0 : q' = 0
      · subst hq'0; exact hqStar_le0.trans_eq hF0.symm
      · exact (hqStar_le_nz q' hq'I hq'0).1
    · exact (antiPlaneEnergyChange_of_notMem μ σ_c (linearShearW1p Ω hΩ γ) hq'I) ▸ le_top
  refine ⟨⟨qStar, hqStar_min_all, hqStar_eq.elim (· ▸ hqL_ne0) (· ▸ hqR_ne0)⟩, ?_, ?_, ?_⟩
  · intro q hq
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · have hqI : q ∈ I := by
        by_contra hnot
        exact hq.1 (antiPlaneEnergyChange_of_notMem (D := DirichletSubspace.pureDirichlet hΩ)
          μ σ_c (linearShearW1p Ω hΩ γ) (p := boundedDirichletBand Ω γ₀ δ r m) hnot)
      by_cases hL' : q = qL
      · exact Or.inr (Or.inl hL')
      · by_cases hR' : q = qR
        · exact Or.inr (Or.inr hR')
        · exact absurd (hq.2 qStar) (not_le_of_gt ((hqStar_le_nz q hqI hq0).2 hL' hR'))
  · intro hr_eq
    subst hr_eq
    have hm0 : m = 0 := by omega
    subst hm0
    have hqStar_eq0 : F qStar = 0 :=
      hqStar_min.trans (endpoint_energy_one_min_zero hΩ hΛ h0Ω hμ hγ₀ hδ hL4 hγ_eq hqLI hqRI)
    exact ⟨by rw [hF0]; exact EReal.zero_ne_top, fun q' ↦ by
      rw [hF0, ← hqStar_eq0]; exact hqStar_min_all.2 q'⟩
  · intro hr2 h0min
    exact not_le_of_gt (endpoint_energy_neg_of_two_le hΩ hΛ h0Ω hμ hγ₀ hδ hγ hα_le1 hγ_eq
      hr2 hm hrα (Or.inl rfl) hqLI) (hF0 ▸ h0min.2 qL)

private lemma partialShearBand_of_dir_uniq (hΩ : Bornology.IsBounded (Ω : Set Plane))
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) (h0Ω : (0 : Plane) ∈ (Ω : Set Plane))
    (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hγ : γ₀ ≤ γ)
    (hα_le1 : α ≤ 1 / 32) (hα_le2 : α ≤ universalStressGap / 16)
    (hγ_eq : γ = stabilityThreshold Ω hΩ μ σ_c γ₀ δ hδ)
    {S : Set Plane} (he₂S : e₂ ∈ S) (hS_unit : ∀ ν ∈ S, ‖ν‖ = 1)
    (hdir_uniq : ∀ r m : ℕ, 1 ≤ r → m < r → (r : ℝ) ≤ α * domainScale Ω δ →
      ∀ x, (x = bandLeft m δ ∨ x = bandRight r m δ) → ∀ ν ∈ S, ν ≠ e₂ →
        bandEnergy hΩ μ σ_c γ (dirIncrements Ω Λ S γ₀ δ) (boundedDirichletBand Ω γ₀ δ r m)
          (ballPlasticIncrement x e₂ γ₀ δ) <
        bandEnergy hΩ μ σ_c γ (dirIncrements Ω Λ S γ₀ δ) (boundedDirichletBand Ω γ₀ δ r m)
          (ballPlasticIncrement x ν γ₀ δ)) :
    let I := dirIncrements Ω Λ S γ₀ δ
    let p := ballPlasticIncrement (Ω := Ω) 0 e₂ γ₀ δ
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ α * domainScale Ω δ →
      let A := antiPlaneAcal (DirichletSubspace.pureDirichlet hΩ) μ σ_c
        (linearShearW1p Ω hΩ γ) I p k
      {p} ⊂ A ∧ A ⊆ {p} ∪ { boundedDirichletBand Ω γ₀ δ (k + 1) m | m ≤ k } := by
  intro I p
  set D := DirichletSubspace.pureDirichlet hΩ
  set g := linearShearW1p Ω hΩ γ
  have hstep := fun r m hr hm hrα ↦ argmin_band_core hΩ hΛ h0Ω hμ hγ₀ hδ hγ hα_le1 hα_le2
    hγ_eq he₂S hS_unit hr hm hrα (hdir_uniq r m hr hm hrα)
  have hInd : ∀ k : ℕ, (k : ℝ) ≤ α * domainScale Ω δ →
      (antiPlaneBcal D μ σ_c g I p k).Nonempty ∧
        antiPlaneBcal D μ σ_c g I p k ⊆ { boundedDirichletBand Ω γ₀ δ (k + 1) m | m ≤ k } ∧
        p ∈ antiPlaneAcal D μ σ_c g I p k ∧
        antiPlaneAcal D μ σ_c g I p k ⊆
          {p} ∪ { boundedDirichletBand Ω γ₀ δ (k + 1) m | m ≤ k } := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⟨p, mem_antiPlaneBcal_zero.mpr rfl⟩, fun r' hr' ↦
        ⟨0, le_rfl,
          (boundedDirichletBand_one_zero Ω γ₀ δ).trans (mem_antiPlaneBcal_zero.mp hr').symm⟩,
        mem_antiPlaneAcal_zero.mpr rfl, fun r' hr' ↦ Or.inl (mem_antiPlaneAcal_zero.mp hr')⟩
    | succ k ih =>
      intro hk1α
      have hkα : (k : ℝ) ≤ α * domainScale Ω δ := le_trans (by exact_mod_cast Nat.le_succ k) hk1α
      have h1α : ((1 : ℕ) : ℝ) ≤ α * domainScale Ω δ :=
        le_trans (by exact_mod_cast Nat.succ_pos k) hk1α
      obtain ⟨⟨p', hp'⟩, hBsub_prev, hp_in, hAsub_prev⟩ := ih hkα
      have h0min : (0 : AntiPlanePlasticity Ω) ∈
          antiPlaneArgmin (antiPlaneEnergyChange D μ σ_c g I p) := by
        simpa only [boundedDirichletBand_one_zero] using
          (hstep 1 0 le_rfl Nat.zero_lt_one h1α).2.2.1 rfl
      have hBsub : antiPlaneBcal D μ σ_c g I p (k + 1) ⊆
          { boundedDirichletBand Ω γ₀ δ (k + 2) m | m ≤ k + 1 } := fun r' hr' ↦ by
        rcases mem_antiPlaneBcal_succ_iff.mp hr' with ⟨p₀, hp₀, q, hq_min, hq0, rfl⟩
        rcases hBsub_prev hp₀ with ⟨m, hm, rfl⟩
        rcases (hstep (k + 1) m (Nat.succ_pos k) (Nat.lt_succ_of_le hm) hk1α).2.1 q hq_min with
          rfl | rfl | rfl
        · exact absurd rfl hq0
        · exact ⟨m + 1, Nat.succ_le_succ hm, (boundedDirichletBand_add_left Ω γ₀ δ (k + 1) m).symm⟩
        · exact ⟨m, Nat.le_succ_of_le hm, (boundedDirichletBand_add_right Ω γ₀ δ (k + 1) m).symm⟩
      refine ⟨?_, hBsub, mem_antiPlaneAcal_succ_iff.mpr (Or.inr ⟨hp_in, h0min⟩), fun r' hr' ↦ ?_⟩
      · rcases hBsub_prev hp' with ⟨m, hm, rfl⟩
        rcases (hstep (k + 1) m (Nat.succ_pos k) (Nat.lt_succ_of_le hm) hk1α).1 with
          ⟨q, hq_min, hq0⟩
        exact ⟨_, mem_antiPlaneBcal_succ_iff.mpr ⟨_, hp', q, hq_min, hq0, rfl⟩⟩
      · rcases mem_antiPlaneAcal_succ_iff.mp hr' with hb | ⟨hr_prev, h0_r'⟩
        · exact Or.inr (hBsub hb)
        · rcases hAsub_prev hr_prev with hrp | ⟨m, hm, rfl⟩
          · exact Or.inl hrp
          · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · obtain rfl : m = 0 := Nat.le_zero.mp hm
              exact Or.inl (boundedDirichletBand_one_zero Ω γ₀ δ)
            · exact absurd h0_r'
                ((hstep (k + 1) m (by omega) (Nat.lt_succ_of_le hm) hk1α).2.2.2 (by omega))
  intro k hk hkα
  obtain ⟨⟨b, hb⟩, hBsub, hp_in, hAsub⟩ := hInd k hkα
  obtain ⟨_, h32k, _⟩ := L_bounds_of_le_mul hΩ h0Ω hδ hα_le1 hkα
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨⟨Set.singleton_subset_iff.mpr hp_in, fun hrev ↦ ?_⟩, hAsub⟩
  have hb_eq : b = p :=
    Set.mem_singleton_iff.mp (hrev (antiPlaneBcal_subset_antiPlaneAcal D μ σ_c g I p k hb))
  rcases hBsub hb with ⟨m, hm, hbm⟩
  exact boundedDirichletBand_ne_init hΛ h0Ω hγ₀ hδ hk hm (by linarith) (hbm.trans hb_eq)

end CascadeInduction

/-! ### 4. Theorem 6.2, non-symmetric discrete-angle remark, and ball witness -/

section MainTheorems

private lemma one_sub_coord_one_pos {ν : Plane} (hν : ‖ν‖ = 1) (hne : ν ≠ e₂) :
    0 < 1 - ν 1 := by
  have hsq : (ν 0) ^ 2 + (ν 1) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq ν
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hν, one_pow] at this; linarith
  rcases lt_or_eq_of_le (show ν 1 ≤ 1 by nlinarith [sq_nonneg (ν 0)]) with hlt | heq
  · linarith
  · exfalso; apply hne
    have h0 : ν 0 = 0 := by nlinarith [sq_nonneg (ν 0)]
    ext i; fin_cases i <;> simp [h0, heq]

private lemma endpoint_energy_lt_of_bracket_pos {Ω : Opens Plane}
    (hΩ : Bornology.IsBounded (Ω : Set Plane)) {Λ : Set Plane}
    (hΛ : Λ = squareLattice ∨ Λ = triLattice) {μ σ_c γ₀ γ δ : ℝ}
    (hγ₀ : 0 < γ₀) (hδ : 0 < δ) {I : Set (AntiPlanePlasticity Ω)} {r m : ℕ}
    {x ν : Plane} (hx : x ∈ (δ • Λ) ∩ omegaDelta Ω δ) (hν : ‖ν‖ = 1)
    (he₂I : ballPlasticIncrement (Ω := Ω) x e₂ γ₀ δ ∈ I)
    (hνI : ballPlasticIncrement (Ω := Ω) x ν γ₀ δ ∈ I)
    (hbr : 0 < (⟪boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m x, e₂⟫_ℝ -
        ⟪boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m x, ν⟫_ℝ) -
      (μ * γ₀ / 2) * (⟪dirichletCorrectorGrad Ω hΩ δ hδ ν x x, ν⟫_ℝ -
        ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ)) :
    bandEnergy hΩ μ σ_c γ I (boundedDirichletBand Ω γ₀ δ r m) (ballPlasticIncrement x e₂ γ₀ δ) <
      bandEnergy hΩ μ σ_c γ I (boundedDirichletBand Ω γ₀ δ r m)
        (ballPlasticIncrement x ν γ₀ δ) := by
  rw [bandEnergy, bandEnergy,
    antiPlaneEnergyChange_boundedDirichletBand_eq hΩ hΛ μ σ_c γ γ₀ δ hγ₀.le hδ I r m
      hx norm_e₂ he₂I,
    antiPlaneEnergyChange_boundedDirichletBand_eq hΩ hΛ μ σ_c γ γ₀ δ hγ₀.le hδ I r m
      hx hν hνI,
    antiPlaneJ0_pureDirichlet_eq hΩ μ hδ norm_e₂ hx.2,
    antiPlaneJ0_pureDirichlet_eq hΩ μ hδ hν hx.2, EReal.coe_lt_coe_iff]
  have hpos := mul_pos (mul_pos hγ₀ (volume_real_ball_pos hδ)) hbr
  set V := volume.real (ball (0 : Plane) δ)
  set σ := boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m x
  linarith [show (-γ₀ * V * (⟪σ, ν⟫_ℝ - σ_c) + γ₀ ^ 2 * ((μ / 4) * V -
      (μ / 2) * V * ⟪dirichletCorrectorGrad Ω hΩ δ hδ ν x x, ν⟫_ℝ)) -
    (-γ₀ * V * (⟪σ, e₂⟫_ℝ - σ_c) + γ₀ ^ 2 * ((μ / 4) * V -
      (μ / 2) * V * ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ)) =
    γ₀ * V * ((⟪σ, e₂⟫_ℝ - ⟪σ, ν⟫_ℝ) - (μ * γ₀ / 2) *
      (⟪dirichletCorrectorGrad Ω hΩ δ hδ ν x x, ν⟫_ℝ -
        ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ)) by ring]

private lemma endpoint_dir_prep {Ω : Opens Plane} (hΩ : Bornology.IsBounded (Ω : Set Plane))
    {Λ : Set Plane} (hΛ : Λ = squareLattice ∨ Λ = triLattice) (h0Ω : (0 : Plane) ∈ (Ω : Set Plane))
    {μ γ₀ γ δ α : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hγ : γ₀ ≤ γ)
    (hα_le1 : α ≤ 1 / 32) {r m : ℕ} (hr : 1 ≤ r) (hm : m < r)
    (hrα : (r : ℝ) ≤ α * domainScale Ω δ)
    {x : Plane} (hx : x = bandLeft m δ ∨ x = bandRight r m δ) :
    let sFull := μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range r, (1 : ℝ) / ((j : ℝ) + 1) ^ 2)
    0 < domainScale Ω δ ∧ 32 * (r : ℝ) ≤ domainScale Ω δ ∧ (32 : ℝ) ≤ domainScale Ω δ ∧
      (x ∈ (δ • Λ) ∩ omegaDelta Ω δ ∧
        (domainScale Ω δ / 2) * δ ≤ Metric.infDist x (frontier (Ω : Set Plane)) ∧ x 1 = 0) ∧
      fullSpaceStress Λ μ γ δ (fullSpaceShiftedBand γ₀ δ r m) x = sFull • e₂ ∧
      (9 / 8 : ℝ) * (μ * γ₀) ≤ sFull ∧
      ‖(μ * γ₀) • bandCorr Ω hΩ δ hδ r m x‖ ≤ 4 * μ * γ₀ * (r : ℝ) / (domainScale Ω δ) ^ 2 := by
  intro sFull
  obtain ⟨hL_pos, h32r, hrL⟩ := L_bounds_of_le_mul hΩ h0Ω hδ hα_le1 hrα
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hL32 : (32 : ℝ) ≤ domainScale Ω δ := by linarith
  have hL2 : (2 : ℝ) ≤ domainScale Ω δ := by linarith
  have hax := endpoint_mem_and_infDist hΛ h0Ω hδ hm hL2 hrL hx
  obtain ⟨hl, hr', _, hSge⟩ :=
    fullSpaceStress_shiftedBand_endpoints hΛ hμ (lt_of_lt_of_le hγ₀ hγ) hγ₀ hδ hr m
  have hsFull_ge : (9 / 8 : ℝ) * (μ * γ₀) ≤ sFull :=
    calc (9 / 8 : ℝ) * (μ * γ₀) = μ * (γ₀ + γ₀ / 8) := by ring
      _ ≤ μ * (γ + γ₀ / 8) := mul_le_mul_of_nonneg_left (by linarith) hμ.le
      _ ≤ sFull := hSge
  exact ⟨hL_pos, h32r, hL32, hax, hx.elim (· ▸ hl) (· ▸ hr'), hsFull_ge,
    endpoint_corrector_sum_le hΩ hΛ h0Ω hμ hγ₀ hδ hm hL2 hrL hax.1.2.1 hax.2.1⟩

/-- **Theorem 6.2 (`\label{th:partialshearband}`)**: On any bounded open planar domain `Ω`
containing `0` and symmetric across the `x₁`-axis (`reflX₂ ⁻¹' Ω = Ω`), with pure Dirichlet linear
shear boundary data `g(x) = γ x₂` satisfying `\eqref{eq:stabilityinit}` and `γ₀ ≤ γ`, there exists
a universal constant `α > 0` (independent of `Ω, Λ, μ, σ_c, γ₀, γ, δ`) such that for `1 ≤ k ≤ α L`
(`L = dist(0, ∂Ω) / δ`), the permissible cascade set `𝒜_k(p)` strictly contains `{p}` and is
contained in `{p}` together with the `(k + 1)`-zone horizontal shear bands extending
`p = γ₀ e₂ 1_{B_δ(0)}`. -/
theorem partialShearBand_boundedDirichlet :
    ∃ α : ℝ, 0 < α ∧
      ∀ (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane)),
        (0 : Plane) ∈ (Ω : Set Plane) →
        reflX₂ ⁻¹' (Ω : Set Plane) = (Ω : Set Plane) →
        ∀ (Λ : Set Plane), Λ = squareLattice ∨ Λ = triLattice →
        ∀ (μ σ_c γ₀ γ δ : ℝ), 0 < μ → 0 < σ_c → 0 < γ₀ → (hδ : 0 < δ) →
        γ = σ_c / μ + min
          (γ₀ * (antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ
              (ballPlasticIncrement ((2 * δ) • e₁) e₂ 1 δ) /
              (μ * volume.real (ball (0 : Plane) δ)) -
            ⟪dirichletUpdateGrad Ω hΩ δ hδ e₂ 0 ((2 * δ) • e₁), e₂⟫_ℝ))
          (γ₀ * (antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ
              (ballPlasticIncrement ((-2 * δ) • e₁) e₂ 1 δ) /
              (μ * volume.real (ball (0 : Plane) δ)) -
            ⟪dirichletUpdateGrad Ω hΩ δ hδ e₂ 0 ((-2 * δ) • e₁), e₂⟫_ℝ)) →
        γ₀ ≤ γ →
        let L := Metric.infDist (0 : Plane) (frontier (Ω : Set Plane)) / δ
        let p := ballPlasticIncrement (Ω := Ω) 0 e₂ γ₀ δ
        let I := antiPlaneIncrements Ω Λ γ₀ δ
        ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ α * L →
          {p} ⊂ antiPlaneAcal (DirichletSubspace.pureDirichlet hΩ) μ σ_c
              (linearShearW1p Ω hΩ γ) I p k ∧
            antiPlaneAcal (DirichletSubspace.pureDirichlet hΩ) μ σ_c
              (linearShearW1p Ω hΩ γ) I p k ⊆
              {p} ∪ { boundedDirichletBand Ω γ₀ δ (k + 1) m | m ≤ k } := by
  let α : ℝ := min (1 / 32 : ℝ) (universalStressGap / 16)
  refine ⟨α, lt_min (by norm_num) (div_pos universalStressGap_pos (by norm_num)), ?_⟩
  intro Ω hΩ h0Ω hΩ₂ Λ hΛ μ σ_c γ₀ γ δ hμ _ hγ₀ hδ hγ_eq hγ L p I
  refine partialShearBand_of_dir_uniq hΩ hΛ h0Ω hμ hγ₀ hδ hγ (min_le_left _ _) (min_le_right _ _)
    hγ_eq (S := Metric.sphere (0 : Plane) 1) (mem_sphere_zero_iff_norm.mpr norm_e₂)
    (fun _ hν ↦ mem_sphere_zero_iff_norm.mp hν) ?_
  intro r m hr hm hrα x hx ν hνS hν_ne
  have hν : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hνS
  obtain ⟨hL_pos, h32r, hL32, hax, hfull_x, hsFull_ge, hcorr_sum⟩ :=
    endpoint_dir_prep hΩ hΛ h0Ω hμ hγ₀ hδ hγ (min_le_left _ _) hr hm hrα hx
  refine endpoint_energy_lt_of_bracket_pos hΩ hΛ hγ₀ hδ hax.1 hν
    (Or.inr ⟨e₂, mem_sphere_zero_iff_norm.mpr norm_e₂, x, hax.1, rfl⟩)
    (Or.inr ⟨ν, hνS, x, hax.1, rfl⟩) ?_
  set sFull : ℝ := μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range r, (1 : ℝ) / ((j : ℝ) + 1) ^ 2)
  have hσ_smul : boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m x =
      ⟪boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m x, e₂⟫_ℝ • e₂ := by
    have hsum_smul : ∑ j ∈ Finset.range r,
        dirichletCorrectorGrad Ω hΩ δ hδ e₂ ((2 * ((j : ℤ) - (m : ℤ) : ℝ) * δ) • e₁) x =
        (∑ j ∈ Finset.range r,
          ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ (bandSite m j δ) x, e₂⟫_ℝ) • e₂ := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun _ _ ↦
        dirichletCorrectorGrad_e₂_eq_smul hΩ hΩ₂ hδ (by simp) hax.2.2 hax.1.2.1
    rw [boundedBandStressAt_def, hfull_x, hsum_smul, smul_smul, ← add_smul, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_e₂, one_pow, mul_one]
  set sX : ℝ := ⟪boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m x, e₂⟫_ℝ
  have hσ_diff : sX - ⟪boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m x, ν⟫_ℝ = sX * (1 - ν 1) := by
    conv_lhs => rw [hσ_smul]
    rw [real_inner_smul_left, inner_e₂_left]; ring
  have hsX_ge : (9 / 8 : ℝ) * (μ * γ₀) - 4 * μ * γ₀ * (r : ℝ) / (domainScale Ω δ) ^ 2 ≤ sX := by
    have hcs := abs_real_inner_le_norm ((μ * γ₀) • bandCorr Ω hΩ δ hδ r m x) e₂
    rw [norm_e₂, mul_one] at hcs
    have hsX_eq : sX = sFull + ⟪(μ * γ₀) • bandCorr Ω hΩ δ hδ r m x, e₂⟫_ℝ := by
      simp only [sX, boundedBandStressAt_def, hfull_x, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_e₂, one_pow, mul_one]
    linarith [hsFull_ge, (neg_le_abs _).trans (hcs.trans hcorr_sum)]
  have hdiag := inner_dirichletCorrectorGrad_diag hΩ hΩ₂ hδ ν hax.2.2 hax.2.2 hax.1.2.1
  have hA_diff : ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₁ x x, e₁⟫_ℝ -
      ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ ≤ 8 / (domainScale Ω δ) ^ 2 :=
    (diff_le_of_abs_le (abs_inner_corrector_diag_le hΩ hδ hax.1.2.1 norm_e₁ hL_pos hax.2.1)
      (abs_inner_corrector_diag_le hΩ hδ hax.1.2.1 norm_e₂ hL_pos hax.2.1)).trans_eq (by ring)
  have hν_sq : (ν 1) ^ 2 = 1 - (ν 0) ^ 2 := by
    have := EuclideanSpace.norm_sq_eq ν
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hν, one_pow] at this; linarith
  have h1mν : 0 < 1 - ν 1 := one_sub_coord_one_pos hν hν_ne
  have hν0_le : (ν 0) ^ 2 ≤ 2 * (1 - ν 1) := by nlinarith [sq_nonneg (ν 0), hν_sq]
  have hquad_le : (μ * γ₀ / 2) *
      (⟪dirichletCorrectorGrad Ω hΩ δ hδ ν x x, ν⟫_ℝ -
        ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ) ≤
      (8 * μ * γ₀ / (domainScale Ω δ) ^ 2) * (1 - ν 1) := by
    rw [show ⟪dirichletCorrectorGrad Ω hΩ δ hδ ν x x, ν⟫_ℝ -
        ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ =
        (⟪dirichletCorrectorGrad Ω hΩ δ hδ e₁ x x, e₁⟫_ℝ -
          ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ) * (ν 0) ^ 2 by rw [hdiag, hν_sq]; ring]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hA_diff (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hν0_le (by positivity))) (by positivity)).trans_eq (by ring)
  have hsX_pos : 0 < sX - 8 * μ * γ₀ / (domainScale Ω δ) ^ 2 := by
    have herr : (4 * (r : ℝ) + 8) / (domainScale Ω δ) ^ 2 < 1 / 8 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hL_pos)]; nlinarith [h32r, hL32]
    have h4 := mul_lt_mul_of_pos_left herr (mul_pos hμ hγ₀)
    have hrew : 4 * μ * γ₀ * (r : ℝ) / (domainScale Ω δ) ^ 2 + 8 * μ * γ₀ / (domainScale Ω δ) ^ 2 =
        μ * γ₀ * ((4 * (r : ℝ) + 8) / (domainScale Ω δ) ^ 2) := by ring
    linarith [mul_pos hμ hγ₀]
  have hprod_pos := mul_pos hsX_pos h1mν
  have hexp : (sX - 8 * μ * γ₀ / (domainScale Ω δ) ^ 2) * (1 - ν 1) =
      sX * (1 - ν 1) - (8 * μ * γ₀ / (domainScale Ω δ) ^ 2) * (1 - ν 1) := by ring
  rw [hσ_diff]; linarith

/-- Set of admissible localized plastic increments restricted to a finite set of unit shear
directions `F : Finset Plane`:
`ℐ_F := {0} ∪ { γ₀ 1_{B_δ(y)} ν | ν ∈ F, y ∈ δ Λ ∩ Ω_δ }`. -/
@[expose] def antiPlaneIncrementsAngles (Ω : Opens Plane) (Λ : Set Plane)
    (F : Finset Plane) (γ₀ δ : ℝ) : Set (AntiPlanePlasticity Ω) :=
  {0} ∪ {q : AntiPlanePlasticity Ω | ∃ ν ∈ F,
    ∃ y ∈ (δ • Λ) ∩ omegaDelta Ω δ, q = ballPlasticIncrement y ν γ₀ δ}

/-- Definitional unfolding of `antiPlaneIncrementsAngles`. -/
theorem antiPlaneIncrementsAngles_def (Ω : Opens Plane) (Λ : Set Plane)
    (F : Finset Plane) (γ₀ δ : ℝ) :
    antiPlaneIncrementsAngles Ω Λ F γ₀ δ =
      {0} ∪ {q : AntiPlanePlasticity Ω | ∃ ν ∈ F,
        ∃ y ∈ (δ • Λ) ∩ omegaDelta Ω δ, q = ballPlasticIncrement y ν γ₀ δ} := rfl

/-- Membership characterization for `antiPlaneIncrementsAngles`. -/
@[simp] theorem mem_antiPlaneIncrementsAngles_iff {Ω : Opens Plane} {Λ : Set Plane}
    {F : Finset Plane} {γ₀ δ : ℝ} {q : AntiPlanePlasticity Ω} :
    q ∈ antiPlaneIncrementsAngles Ω Λ F γ₀ δ ↔
      q = 0 ∨ ∃ ν ∈ F, ∃ y ∈ (δ • Λ) ∩ omegaDelta Ω δ,
        q = ballPlasticIncrement y ν γ₀ δ := Iff.rfl

/-- **Remark (Non-symmetric domains, lines 1755–1761)**: When admissible shear directions are
restricted to a finite set `F` of unit vectors containing `e₂`, the `reflX₂` domain-symmetry
assumption of Theorem 6.2 can be dropped completely: there exists `α > 0` (depending only on `F`,
independent of `Ω, Λ, μ, σ_c, γ₀, γ, δ`) such that for any bounded open domain `Ω` with `0 ∈ Ω`,
`{p} ⊂ 𝒜_k(p) ⊆ {p} ∪ {(k + 1)-zone bands}` whenever `1 ≤ k ≤ α L`. -/
theorem partialShearBand_boundedDirichlet_discreteAngles (F : Finset Plane)
    (he₂ : e₂ ∈ F) (hF : ∀ ν ∈ F, ‖ν‖ = 1) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (Ω : Opens Plane) (hΩ : Bornology.IsBounded (Ω : Set Plane)),
        (0 : Plane) ∈ (Ω : Set Plane) →
        ∀ (Λ : Set Plane), Λ = squareLattice ∨ Λ = triLattice →
        ∀ (μ σ_c γ₀ γ δ : ℝ), 0 < μ → 0 < σ_c → 0 < γ₀ → (hδ : 0 < δ) →
        γ = σ_c / μ + min
          (γ₀ * (antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ
              (ballPlasticIncrement ((2 * δ) • e₁) e₂ 1 δ) /
              (μ * volume.real (ball (0 : Plane) δ)) -
            ⟪dirichletUpdateGrad Ω hΩ δ hδ e₂ 0 ((2 * δ) • e₁), e₂⟫_ℝ))
          (γ₀ * (antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) μ
              (ballPlasticIncrement ((-2 * δ) • e₁) e₂ 1 δ) /
              (μ * volume.real (ball (0 : Plane) δ)) -
            ⟪dirichletUpdateGrad Ω hΩ δ hδ e₂ 0 ((-2 * δ) • e₁), e₂⟫_ℝ)) →
        γ₀ ≤ γ →
        let L := Metric.infDist (0 : Plane) (frontier (Ω : Set Plane)) / δ
        let p := ballPlasticIncrement (Ω := Ω) 0 e₂ γ₀ δ
        let I := antiPlaneIncrementsAngles Ω Λ F γ₀ δ
        ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ α * L →
          {p} ⊂ antiPlaneAcal (DirichletSubspace.pureDirichlet hΩ) μ σ_c
              (linearShearW1p Ω hΩ γ) I p k ∧
            antiPlaneAcal (DirichletSubspace.pureDirichlet hΩ) μ σ_c
              (linearShearW1p Ω hΩ γ) I p k ⊆
              {p} ∪ { boundedDirichletBand Ω γ₀ δ (k + 1) m | m ≤ k } := by
  classical
  let α₀ : ℝ := min (1 / 32 : ℝ) (universalStressGap / 16)
  have hα₀_pos : 0 < α₀ := lt_min (by norm_num) (div_pos universalStressGap_pos (by norm_num))
  have hex_α : ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 32 ∧ α ≤ universalStressGap / 16 ∧
      ∀ ν ∈ F, ν ≠ e₂ → α ≤ 1 - ν 1 := by
    by_cases hne : (F.erase e₂).Nonempty
    · let η : ℝ := (F.erase e₂).inf' hne (fun ν ↦ 1 - ν 1)
      have hη_pos : 0 < η := (Finset.lt_inf'_iff hne).mpr fun ν hν ↦
        one_sub_coord_one_pos (hF ν (Finset.mem_erase.mp hν).2) (Finset.mem_erase.mp hν).1
      exact ⟨min α₀ η, lt_min hα₀_pos hη_pos, (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), fun ν hνF hνne ↦ (min_le_right _ _).trans
          (Finset.inf'_le (f := fun w : Plane ↦ 1 - w 1) (Finset.mem_erase.mpr ⟨hνne, hνF⟩))⟩
    · exact ⟨α₀, hα₀_pos, min_le_left _ _, min_le_right _ _, fun ν hνF hνne ↦
        absurd ⟨ν, Finset.mem_erase.mpr ⟨hνne, hνF⟩⟩ hne⟩
  obtain ⟨α, hα_pos, hα_le1, hα_le2, hα_gap⟩ := hex_α
  refine ⟨α, hα_pos, ?_⟩
  intro Ω hΩ h0Ω Λ hΛ μ σ_c γ₀ γ δ hμ _ hγ₀ hδ hγ_eq hγ L p I
  refine partialShearBand_of_dir_uniq hΩ hΛ h0Ω hμ hγ₀ hδ hγ hα_le1 hα_le2 hγ_eq
    (S := (F : Set Plane)) he₂ hF ?_
  intro r m hr hm hrα x hx ν hνF hν_ne
  have hν : ‖ν‖ = 1 := hF ν hνF
  obtain ⟨hL_pos, _, hL32, hax, hfull_x, hsFull_ge, hC_norm⟩ :=
    endpoint_dir_prep hΩ hΛ h0Ω hμ hγ₀ hδ hγ hα_le1 hr hm hrα hx
  refine endpoint_energy_lt_of_bracket_pos hΩ hΛ hγ₀ hδ hax.1 hν
    (Or.inr ⟨e₂, he₂, x, hax.1, rfl⟩) (Or.inr ⟨ν, hνF, x, hax.1, rfl⟩) ?_
  set sFull : ℝ := μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range r, (1 : ℝ) / ((j : ℝ) + 1) ^ 2)
  have hC_in : |⟪(μ * γ₀) • bandCorr Ω hΩ δ hδ r m x, e₂ - ν⟫_ℝ| ≤
      8 * μ * γ₀ * (r : ℝ) / (domainScale Ω δ) ^ 2 := by
    have hsub : ‖e₂ - ν‖ ≤ 2 := (norm_sub_le e₂ ν).trans (by rw [norm_e₂, hν]; norm_num)
    exact ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hC_norm hsub (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hstress_diff : ⟪boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m x, e₂⟫_ℝ -
      ⟪boundedBandStressAt Ω hΩ Λ μ γ γ₀ δ hδ r m x, ν⟫_ℝ ≥
      sFull * (1 - ν 1) - 8 * μ * γ₀ * (r : ℝ) / (domainScale Ω δ) ^ 2 := by
    rw [← inner_sub_right, boundedBandStressAt_def, hfull_x, inner_add_left,
      real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, norm_e₂, one_pow,
      inner_e₂_left]
    linarith [(abs_le.mp hC_in).1]
  have hJ_diff : (μ * γ₀ / 2) *
      (⟪dirichletCorrectorGrad Ω hΩ δ hδ ν x x, ν⟫_ℝ -
        ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ) ≤
      4 * μ * γ₀ / (domainScale Ω δ) ^ 2 := by
    have h1 : ⟪dirichletCorrectorGrad Ω hΩ δ hδ ν x x, ν⟫_ℝ -
        ⟪dirichletCorrectorGrad Ω hΩ δ hδ e₂ x x, e₂⟫_ℝ ≤ 8 / (domainScale Ω δ) ^ 2 :=
      (diff_le_of_abs_le (abs_inner_corrector_diag_le hΩ hδ hax.1.2.1 hν hL_pos hax.2.1)
        (abs_inner_corrector_diag_le hΩ hδ hax.1.2.1 norm_e₂ hL_pos hax.2.1)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
  have hη : α ≤ 1 - ν 1 := hα_gap ν hνF hν_ne
  have h1mν : 0 < 1 - ν 1 := one_sub_coord_one_pos hν hν_ne
  have herr : (8 * (r : ℝ) + 4) / (domainScale Ω δ) ^ 2 < (9 / 8 : ℝ) * (1 - ν 1) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hprod := mul_le_mul ((div_le_iff₀ hL_pos).mpr hrα)
      (one_div_le_one_div_of_le (by norm_num) hL32) (by positivity) hα_pos.le
    have hrew : (8 * (r : ℝ) + 4) / (domainScale Ω δ) ^ 2 ≤
        12 * ((r : ℝ) / domainScale Ω δ * (1 / domainScale Ω δ)) := by
      rw [show 12 * ((r : ℝ) / domainScale Ω δ * (1 / domainScale Ω δ)) =
        (12 * (r : ℝ)) / (domainScale Ω δ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  have hmul1 := mul_le_mul_of_nonneg_right hsFull_ge h1mν.le
  have hmul2 := mul_lt_mul_of_pos_left herr (mul_pos hμ hγ₀)
  have hrew : 8 * μ * γ₀ * (r : ℝ) / (domainScale Ω δ) ^ 2 + 4 * μ * γ₀ / (domainScale Ω δ) ^ 2 =
      μ * γ₀ * ((8 * (r : ℝ) + 4) / (domainScale Ω δ) ^ 2) := by ring
  have hrew2 : μ * γ₀ * ((9 / 8 : ℝ) * (1 - ν 1)) = (9 / 8 : ℝ) * (μ * γ₀) * (1 - ν 1) := by ring
  linarith

/-- **Non-degenerate intended-domain witness for Theorem 6.2**: constructs an explicit large
Euclidean ball `Ω = B_R(0)` (`R ≥ 10`), verifies `IsBounded`, `0 ∈ Ω`, `reflX₂ ⁻¹' Ω = Ω`,
`dist(0, ∂Ω) = R`, and `1 ≤ γ` for the stability-threshold shear `\eqref{eq:stabilityinit}` on
`squareLattice` with `μ = σ_c = γ₀ = δ = 1`, and concludes `{p} ⊂ 𝒜_1(p) ⊆ {p} ∪ {2-zone bands}`.
-/
theorem partialShearBand_boundedDirichlet_witness_ball :
    ∃ R : ℝ, 10 ≤ R ∧
      let Ω : Opens Plane := ⟨ball (0 : Plane) R, isOpen_ball⟩
      let hΩ : Bornology.IsBounded (Ω : Set Plane) := isBounded_ball
      let γ : ℝ := 1 / 1 + min
        (1 * (antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) 1
            (ballPlasticIncrement ((2 * (1 : ℝ)) • e₁) e₂ 1 1) /
            (1 * volume.real (ball (0 : Plane) 1)) -
          ⟪dirichletUpdateGrad Ω hΩ 1 one_pos e₂ 0 ((2 * (1 : ℝ)) • e₁), e₂⟫_ℝ))
        (1 * (antiPlaneJ0 (DirichletSubspace.pureDirichlet hΩ) 1
            (ballPlasticIncrement ((-2 * (1 : ℝ)) • e₁) e₂ 1 1) /
            (1 * volume.real (ball (0 : Plane) 1)) -
          ⟪dirichletUpdateGrad Ω hΩ 1 one_pos e₂ 0 ((-2 * (1 : ℝ)) • e₁), e₂⟫_ℝ))
      let p : AntiPlanePlasticity Ω := ballPlasticIncrement 0 e₂ 1 1
      let I : Set (AntiPlanePlasticity Ω) := antiPlaneIncrements Ω squareLattice 1 1
      (0 : Plane) ∈ (Ω : Set Plane) ∧
        reflX₂ ⁻¹' (Ω : Set Plane) = (Ω : Set Plane) ∧
        Metric.infDist (0 : Plane) (frontier (Ω : Set Plane)) = R ∧
        1 ≤ γ ∧
        {p} ⊂ antiPlaneAcal (DirichletSubspace.pureDirichlet hΩ) 1 1
            (linearShearW1p Ω hΩ γ) I p 1 ∧
          antiPlaneAcal (DirichletSubspace.pureDirichlet hΩ) 1 1
            (linearShearW1p Ω hΩ γ) I p 1 ⊆
            {p} ∪ { boundedDirichletBand Ω 1 1 2 m | m ≤ 1 } := by
  obtain ⟨α, hα_pos, hthm⟩ := partialShearBand_boundedDirichlet
  let R : ℝ := max 10 (2 / α)
  have hR10 : 10 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  let Ω : Opens Plane := ⟨ball (0 : Plane) R, isOpen_ball⟩
  have hΩ : Bornology.IsBounded (Ω : Set Plane) := isBounded_ball
  have h0Ω : (0 : Plane) ∈ (Ω : Set Plane) := mem_ball_self hR_pos
  have hΩ₂ : reflX₂ ⁻¹' (Ω : Set Plane) = (Ω : Set Plane) := by
    ext x; simp only [Ω, Opens.coe_mk, mem_preimage, mem_ball_zero_iff, reflX₂.norm_map]
  have hinf : Metric.infDist (0 : Plane) (frontier (Ω : Set Plane)) = R := by
    change Metric.infDist (0 : Plane) (frontier (ball (0 : Plane) R)) = R
    rw [frontier_ball (0 : Plane) hR_pos.ne']
    have hmem : R • e₁ ∈ sphere (0 : Plane) R := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_e₁, mul_one, Real.norm_of_nonneg hR_pos.le]
    refine le_antisymm
      ((Metric.infDist_le_dist_of_mem hmem).trans_eq <| by
        rw [dist_zero_left, norm_smul, norm_e₁, mul_one, Real.norm_of_nonneg hR_pos.le]) ?_
    rw [Metric.le_infDist ⟨R • e₁, hmem⟩]
    intro z hz; rw [dist_zero_left, mem_sphere_zero_iff_norm.mp hz]
  let γ : ℝ := stabilityThreshold Ω hΩ 1 1 1 1 one_pos
  have hL4 : (4 : ℝ) ≤ domainScale Ω 1 := by rw [domainScale, hinf, div_one]; linarith
  have hstab := (abs_le.mp (stabilityinit_bounds hΩ (Or.inl rfl) h0Ω one_pos one_pos one_pos
    hL4 (γ := γ) (σ_c := 1) rfl)).1
  rw [domainScale, hinf, div_one, div_one] at hstab
  have hγ1 : 1 ≤ γ := by
    have h4R : 4 / R ^ 2 ≤ 4 / 100 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  have h1α : ((1 : ℕ) : ℝ) ≤ α * (Metric.infDist (0 : Plane) (frontier (Ω : Set Plane)) / 1) := by
    rw [hinf, div_one, Nat.cast_one]
    linarith [(div_le_iff₀ hα_pos).mp (le_max_right 10 (2 / α))]
  obtain ⟨hstrict, hsub⟩ := hthm Ω hΩ h0Ω hΩ₂ squareLattice (Or.inl rfl) 1 1 1 γ 1
    one_pos one_pos one_pos one_pos rfl hγ1 1 le_rfl h1α
  exact ⟨R, hR10, h0Ω, hΩ₂, hinf, hγ1, hstrict, hsub⟩

end MainTheorems

end Papers.arxiv_2609_37584.BoundedDomains
