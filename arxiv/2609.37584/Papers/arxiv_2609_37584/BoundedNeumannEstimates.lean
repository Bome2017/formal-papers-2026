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

public import Papers.arxiv_2609_37584.BoundedNeumannSetup

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Boundary-Initiated Shear-Band Stress, Energy, and Perturbative Estimates (Section 6.2)

This module develops the boundary-initiated horizontal shear band `boundedNeumannBand`, its smooth
stress unfolding `boundedNeumannBandStressAt` (`\eqref{eq:9}`), the uniform mean-value energy-change
formula, and the perturbative endpoint and off-endpoint argmin estimates used in Theorem 6.4
(`\label{thm:bounded_neumann}`) of Heiner Olbermann and Hidde Schönberger, *Formation of shear
bands through discrete localized plastic increments*, `arXiv:2609.37584v1` (2026-09-29), Section 6.2
(lines 1796--1975), under standard Lean axioms.

## Main declarations

* `BoundedDomains.boundedNeumannBand`: the `r`-zone boundary-initiated horizontal shear band
  `γ₀ ∑_{j=0}^{r-1} e₂ 1_{B_δ((2j + 1) δ e₁)}` on `Ω = O ∩ ℝ²₊`.
* `BoundedDomains.boundedNeumannBandStressAt`: smooth pointwise stress representative
  `\eqref{eq:9}` decomposing `σ(p')` into the half-space stress plus `2r` Dirichlet harmonic
  corrector gradients on `O`.
* `BoundedDomains.antiPlaneStress_boundedNeumannBand_ae_eq`,
  `BoundedDomains.antiPlaneEnergyChange_boundedNeumannBand_eq`: exact stress representation and
  uniform mean-value energy-change formula valid at every lattice site `y ∈ δ Λ₊ ∩ Ω_δ`.
* `BoundedDomains.boundedNeumannAlpha`, `BoundedDomains.boundedNeumannAlpha_pos`: explicit
  universal constant `α = min (1 / 64) (halfSpaceUniversalGap / 32) > 0`.
* `BoundedDomains.margin_of_le_alpha_boundedNeumann`,
  `BoundedDomains.loading_parameter_approx_boundedNeumann`,
  `BoundedDomains.argmin_boundedNeumannBand_eq_one`,
  `BoundedDomains.argmin_boundedNeumannBand_eq_ge_two`: perturbative margin, loading-threshold, and
  cascade argmin characterizations for `r = 1` and `2 ≤ r ≤ α L`.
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

/-! ### 1. Boundary-initiated band plasticity, stress unfolding, and uniform energy change -/

section BandStressAndEnergy

/-- The `r`-zone boundary-initiated horizontal shear band
`γ₀ ∑_{j=0}^{r-1} e₂ 1_{B_δ((2j + 1) δ e₁)}` on `Ω = halfBoundedOpen O`. -/
@[expose] def boundedNeumannBand (O : Opens Plane) (γ₀ δ : ℝ) (r : ℕ) :
    AntiPlanePlasticity (halfBoundedOpen O) :=
  ∑ j ∈ Finset.range r,
    ballPlasticIncrement (((2 * (j : ℝ) + 1) * δ) • e₁) e₂ γ₀ δ

/-- Definitional unfolding of `boundedNeumannBand`. -/
theorem boundedNeumannBand_def (O : Opens Plane) (γ₀ δ : ℝ) (r : ℕ) :
    boundedNeumannBand O γ₀ δ r =
      ∑ j ∈ Finset.range r,
        ballPlasticIncrement (((2 * (j : ℝ) + 1) * δ) • e₁) e₂ γ₀ δ := rfl

/-- Zero-length band vanishes. -/
@[simp] theorem boundedNeumannBand_zero (O : Opens Plane) (γ₀ δ : ℝ) :
    boundedNeumannBand O γ₀ δ 0 = 0 := by
  simp [boundedNeumannBand_def]

/-- Length-one band equals the initial boundary increment `γ₀ e₂ 1_{B_δ(δ e₁)}`. -/
@[simp] theorem boundedNeumannBand_one (O : Opens Plane) (γ₀ δ : ℝ) :
    boundedNeumannBand O γ₀ δ 1 = ballPlasticIncrement (δ • e₁) e₂ γ₀ δ := by
  simp [boundedNeumannBand_def]

/-- Inductive step for `boundedNeumannBand`. -/
theorem boundedNeumannBand_succ (O : Opens Plane) (γ₀ δ : ℝ) (r : ℕ) :
    boundedNeumannBand O γ₀ δ (r + 1) =
      boundedNeumannBand O γ₀ δ r +
        ballPlasticIncrement (((2 * (r : ℝ) + 1) * δ) • e₁) e₂ γ₀ δ := by
  rw [boundedNeumannBand_def, Finset.sum_range_succ, boundedNeumannBand_def]

/-- Pointwise stress field `\eqref{eq:9}` of `boundedNeumannBand O γ₀ δ r` on `Ω = O ∩ ℝ²₊`,
decomposed into the half-space band stress plus `2r` Dirichlet harmonic corrector gradients. -/
@[expose] def boundedNeumannBandStressAt (O : Opens Plane)
    (hO : Bornology.IsBounded (O : Set Plane)) (μ γ γ₀ δ : ℝ) (hδ : 0 < δ) (r : ℕ)
    (x : Plane) : Plane :=
  halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) x +
    (μ * γ₀) • ∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ),
      dirichletCorrectorGrad O hO δ hδ e₂ (((2 * (j : ℝ) + 1) * δ) • e₁) x

/-- Definitional unfolding of `boundedNeumannBandStressAt`. -/
theorem boundedNeumannBandStressAt_def (O : Opens Plane)
    (hO : Bornology.IsBounded (O : Set Plane)) (μ γ γ₀ δ : ℝ) (hδ : 0 < δ) (r : ℕ)
    (x : Plane) :
    boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ r x =
      halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) x +
        (μ * γ₀) • ∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ),
          dirichletCorrectorGrad O hO δ hδ e₂ (((2 * (j : ℝ) + 1) * δ) • e₁) x := rfl

private lemma odd_smul_e₁_mem_smul_halfSpaceLattice (δ : ℝ) (j : ℕ) :
    ((2 * (j : ℝ) + 1) * δ) • e₁ ∈ δ • halfSpaceLattice := by
  refine ⟨!₂[2 * (j : ℝ) + 1, 0], ⟨j, 0, by simp⟩, ?_⟩
  ext i; fin_cases i
  · simp [mul_comm]
  · simp

private lemma halfSpaceBandPlasticity_eq_shifted (r : ℕ) (γ₀ δ : ℝ) :
    halfSpaceBandPlasticity r γ₀ δ =
      ∑ j ∈ Finset.range r,
        ballIncHalfSpace (δ • !₂[1, 2 * ((0 : ℤ) : ℝ)] + (2 * (j : ℝ) * δ) • e₁) e₂ γ₀ δ := by
  rw [halfSpaceBandPlasticity_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; ext i; fin_cases i
  · simp; ring
  · simp

private lemma halfSpaceStress_band_zero_shift (μ γ γ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (r : ℕ)
    {x : Plane} (hx : x ∈ (halfSpaceOpen : Set Plane)) :
    halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) x =
      μ • (γ • e₂ +
        γ₀ • ∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ),
          (eshelbyGrad δ e₂ (x - ((2 * (j : ℝ) + 1) * δ) • e₁) -
            (ball (((2 * (j : ℝ) + 1) * δ) • e₁) δ).indicator (fun _ ↦ e₂) x)) := by
  rw [halfSpaceBandPlasticity_eq_shifted, halfSpaceStress_band_eq μ γ γ₀ hδ r hx]
  have h0 : δ • (!₂[0, 2 * ((0 : ℤ) : ℝ)] : Plane) = 0 := by ext i; fin_cases i <;> simp
  simp only [h0, zero_add]

private lemma sum_Ico_neg_succ_eq {M : Type*} [AddCommGroup M] (f : ℤ → M) (r : ℕ) :
    ∑ j ∈ Finset.Ico (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ), f j =
      (∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ), f j) + f (r : ℤ) + f (-((r : ℤ) + 1)) := by
  have h1 : Finset.Ico (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
      insert (-((r : ℤ) + 1)) (insert (r : ℤ) (Finset.Ico (-(r : ℤ)) (r : ℤ))) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot1 : -((r : ℤ) + 1) ∉ insert (r : ℤ) (Finset.Ico (-(r : ℤ)) (r : ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have hnot2 : (r : ℤ) ∉ Finset.Ico (-(r : ℤ)) (r : ℤ) := by simp
  rw [h1, Finset.sum_insert hnot1, Finset.sum_insert hnot2]; abel

private lemma reflX₁_odd_smul_e₁ (δ : ℝ) (r : ℕ) :
    reflX₁ (((2 * (r : ℝ) + 1) * δ) • e₁) = ((2 * ((-((r : ℤ) + 1) : ℤ) : ℝ) + 1) * δ) • e₁ := by
  rw [map_smul, reflX₁_e₁, smul_neg, ← neg_smul]; congr 1; push_cast; ring

private lemma boundedNeumannBandStressAt_succ {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane)) (μ γ γ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (r : ℕ)
    {x : Plane} (hx : x ∈ (halfSpaceOpen : Set Plane)) :
    boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ (r + 1) x =
      boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ r x +
        (γ₀ * μ) • (neumannUpdateGrad O hO δ hδ e₂ (((2 * (r : ℝ) + 1) * δ) • e₁) x -
          (ball (((2 * (r : ℝ) + 1) * δ) • e₁) δ).indicator (fun _ ↦ e₂) x) := by
  let y_r : Plane := ((2 * (r : ℝ) + 1) * δ) • e₁
  have hy_r_fst : δ ≤ y_r 0 :=
    le_fst_of_mem_smul_halfSpaceLattice hδ (odd_smul_e₁_mem_smul_halfSpaceLattice δ r)
  have hnot_refl : x ∉ ball (reflX₁ y_r) δ :=
    Set.disjoint_right.mp (disjoint_ball_reflX₁_halfSpaceOpen hy_r_fst) hx
  rw [boundedNeumannBandStressAt_def, boundedNeumannBandStressAt_def,
    halfSpaceStress_band_zero_shift μ γ γ₀ hδ (r + 1) hx,
    halfSpaceStress_band_zero_shift μ γ γ₀ hδ r hx,
    sum_Ico_neg_succ_eq _ r, sum_Ico_neg_succ_eq _ r]
  have hzr : ((2 * (((r : ℤ) : ℝ)) + 1) * δ) • e₁ = y_r := by simp [y_r]
  have hzneg : ((2 * (((-((r : ℤ) + 1) : ℤ) : ℝ)) + 1) * δ) • e₁ = reflX₁ y_r :=
    (reflX₁_odd_smul_e₁ δ r).symm
  rw [hzr, hzneg, indicator_of_notMem hnot_refl, sub_zero, neumannUpdateGrad_def, halfSpaceGrad_def,
    reflX₁_e₂]
  module

/-- Almost-everywhere stress representation `\eqref{eq:9}` of `boundedNeumannBand O γ₀ δ r`
on `Ω = halfBoundedOpen O` under mixed Dirichlet--Neumann boundary conditions. -/
theorem antiPlaneStress_boundedNeumannBand_ae_eq {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    (μ γ γ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (r : ℕ) :
    (antiPlaneStress (halfBoundedNeumann O hO hO₁) μ
        (linearShearW1p (halfBoundedOpen O) (isBounded_halfBoundedOpen hO) γ)
        (boundedNeumannBand O γ₀ δ r) : Plane → Plane)
      =ᵐ[volume.restrict (halfBoundedOpen O : Set Plane)]
      boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ r := by
  let Ω := halfBoundedOpen O
  let hΩ := isBounded_halfBoundedOpen hO
  let D := halfBoundedNeumann O hO hO₁
  let g := linearShearW1p Ω hΩ γ
  induction r with
  | zero =>
    rw [boundedNeumannBand_zero, antiPlaneStress_def,
      antiPlaneDisplacement_halfBoundedNeumann_linearShearW1p_zero O hO hO₁ γ, sub_zero]
    filter_upwards [Lp.coeFn_smul μ (W1p.gradient g), linearShearW1p_gradient_ae Ω hΩ γ]
      with x h1 h2
    rw [h1, Pi.smul_apply, h2, boundedNeumannBandStressAt_def, halfSpaceBandPlasticity_def,
      Finset.range_zero, Finset.sum_empty, halfSpaceStress_zero]
    simp
  | succ r ih =>
    let y_r : Plane := ((2 * (r : ℝ) + 1) * δ) • e₁
    have hy_r_fst : δ ≤ y_r 0 :=
      le_fst_of_mem_smul_halfSpaceLattice hδ (odd_smul_e₁_mem_smul_halfSpaceLattice δ r)
    rw [boundedNeumannBand_succ, antiPlaneStress_add_ballPlasticIncrement]
    filter_upwards [Lp.coeFn_add (antiPlaneStress D μ g (boundedNeumannBand O γ₀ δ r))
        ((γ₀ * μ) • (W1p.gradient (displacementUpdate D y_r e₂ δ) -
          ballPlasticIncrement y_r e₂ 1 δ)),
      Lp.coeFn_smul (γ₀ * μ) (W1p.gradient (displacementUpdate D y_r e₂ δ) -
        ballPlasticIncrement y_r e₂ 1 δ),
      Lp.coeFn_sub (W1p.gradient (displacementUpdate D y_r e₂ δ))
        (ballPlasticIncrement y_r e₂ 1 δ),
      ih, displacementUpdate_halfBoundedNeumann_gradient_ae_eq hO hO₁ hδ hy_r_fst e₂,
      ballPlasticIncrement_coeFn (Ω := Ω) y_r e₂ 1 δ,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hadd hsm hsub hih hgrad hq hxΩ
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hsub, Pi.sub_apply, hih, hgrad, hq, one_smul,
      boundedNeumannBandStressAt_succ hO μ γ γ₀ hδ r hxΩ.2]

private lemma harmonicOnNhd_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Plane → Plane)
    {U : Set Plane} (hf : ∀ i ∈ s, HarmonicOnNhd (f i) U) :
    HarmonicOnNhd (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact harmonicOnNhd_const (0 : Plane)
  | insert a t hat ih =>
    have ha : HarmonicOnNhd (f a) U := hf a (Finset.mem_insert_self a t)
    have ht : HarmonicOnNhd (fun x ↦ ∑ i ∈ t, f i x) U :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    intro x hx
    exact (harmonicAt_congr_nhds
      (Eventually.of_forall fun w ↦ by rw [Finset.sum_insert hat]; rfl)).mpr
      ((ha.add ht) x hx)

/-- On every lattice ball `ball y δ`
(`y ∈ δ • halfSpaceLattice ∩ omegaDelta (halfBoundedOpen O) δ`),
`boundedNeumannBandStressAt` is harmonic—uniformly for both unactivated and already-activated
sites! -/
theorem harmonicOnNhd_boundedNeumannBandStressAt_ball {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane)) (μ γ γ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (r : ℕ)
    {y : Plane} (hy : y ∈ (δ • halfSpaceLattice) ∩ omegaDelta (halfBoundedOpen O) δ) :
    HarmonicOnNhd (boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ r) (ball y δ) := by
  have hball_Ω : ball y δ ⊆ (halfBoundedOpen O : Set Plane) := ball_subset_of_mem_omegaDelta hy.2
  have hball_O : ball y δ ⊆ (O : Set Plane) := hball_Ω.trans (halfBoundedOpen_le O)
  have hball_H : ball y δ ⊆ (halfSpaceOpen : Set Plane) :=
    hball_Ω.trans (halfBoundedOpen_le_halfSpace O)
  let term : ℤ → Plane → Plane := fun j x ↦
    eshelbyGrad δ e₂ (x - ((2 * (j : ℝ) + 1) * δ) • e₁) -
      (ball (((2 * (j : ℝ) + 1) * δ) • e₁) δ).indicator (fun _ ↦ e₂) x +
      dirichletCorrectorGrad O hO δ hδ e₂ (((2 * (j : ℝ) + 1) * δ) • e₁) x
  have hterm_harm : ∀ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ), HarmonicOnNhd (term j) (ball y δ) := by
    intro j _
    let z : Plane := ((2 * (j : ℝ) + 1) * δ) • e₁
    by_cases hzy : z = y
    · have hconst : HarmonicOnNhd
          (fun x ↦ (-(1 / 2 : ℝ)) • e₂ + dirichletCorrectorGrad O hO δ hδ e₂ z x) (ball y δ) :=
        (harmonicOnNhd_const _).add ((dirichletCorrectorGrad_harmonicOnNhd O hO δ hδ e₂ z).mono
          hball_O)
      intro x hx
      refine (harmonicAt_congr_nhds ?_).mpr (hconst x hx)
      filter_upwards [isOpen_ball.mem_nhds hx] with w hw
      dsimp only [term]
      have hw_ball : w ∈ ball z δ := hzy.symm ▸ hw
      rw [indicator_of_mem hw_ball,
        eshelbyGrad_ball (by simpa [mem_ball, dist_eq_norm] using hw_ball)]
      module
    · have hdisj : Disjoint (ball y δ) (ball z δ) := by
        rcases lt_or_ge j 0 with hjneg | hjnn
        · let m : ℕ := (-1 - j).toNat
          have hz_refl : z = reflX₁ (((2 * (m : ℝ) + 1) * δ) • e₁) := by
            have hm : (m : ℤ) = -1 - j := Int.toNat_of_nonneg (by omega)
            have hmR : (m : ℝ) = -1 - (j : ℝ) := by exact_mod_cast hm
            ext i; fin_cases i
            · change ((2 * (j : ℝ) + 1) * δ) * e₁ 0 = -(((2 * (m : ℝ) + 1) * δ) * e₁ 0)
              rw [e₁_apply_zero, hmR]; ring
            · simp [z]
          rw [hz_refl]
          exact (disjoint_ball_reflX₁_halfSpaceOpen
            (le_fst_of_mem_smul_halfSpaceLattice hδ (odd_smul_e₁_mem_smul_halfSpaceLattice δ m))
            ).symm.mono_left hball_H
        · let m : ℕ := j.toNat
          have hz_pos : z = ((2 * (m : ℝ) + 1) * δ) • e₁ := by
            have hmR : (m : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hjnn
            simp [z, hmR]
          rw [hz_pos] at hzy ⊢
          exact disjoint_ball_of_mem_smul_halfSpaceLattice hδ hy.1
            (odd_smul_e₁_mem_smul_halfSpaceLattice δ m) (Ne.symm hzy)
      have hdisj_harm := harmonicOnNhd_eshelbyGrad_add_dirichletCorrectorGrad_of_disjoint hO hδ e₂
        hdisj hball_O
      intro x hx
      refine (harmonicAt_congr_nhds ?_).mpr (hdisj_harm x hx)
      filter_upwards [isOpen_ball.mem_nhds hx] with w hw
      have hnot : w ∉ ball z δ := Set.disjoint_left.mp hdisj hw
      simp only [term, z, indicator_of_notMem hnot, sub_zero]
  have hsum_harm : HarmonicOnNhd
      (fun x ↦ μ • (γ • e₂ + γ₀ • ∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ), term j x)) (ball y δ) :=
    ((harmonicOnNhd_const (γ • e₂)).add
      ((harmonicOnNhd_finset_sum _ _ hterm_harm).const_smul)).const_smul
  intro x hx
  refine (harmonicAt_congr_nhds ?_).mpr (hsum_harm x hx)
  filter_upwards [isOpen_ball.mem_nhds hx] with w hw
  have hwH : w ∈ (halfSpaceOpen : Set Plane) := hball_H hw
  rw [boundedNeumannBandStressAt_def, halfSpaceStress_band_zero_shift μ γ γ₀ hδ r hwH]
  dsimp only [term]
  rw [mul_smul, ← smul_add, add_assoc, ← smul_add, ← Finset.sum_add_distrib]

private lemma setIntegral_ball_eq_of_harmonicOnNhd {u : Plane → Plane} {y : Plane} {δ : ℝ}
    (hδ : 0 < δ) (hu : HarmonicOnNhd u (ball y δ)) (hi : IntegrableOn u (ball y δ) volume) :
    ∫ x in ball y δ, u x = volume.real (ball (0 : Plane) δ) • u y := by
  let r : ℕ → ℝ := fun n ↦ δ * (1 - 1 / ((n : ℝ) + 2))
  have hr_lt : ∀ n : ℕ, r n < δ := fun n ↦ by
    have hdiv : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hr_mono : Monotone r := fun m n hmn ↦
    mul_le_mul_of_nonneg_left
      (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by gcongr)) 1) hδ.le
  have hUnion : (⋃ n : ℕ, ball y (r n)) = ball y δ := by
    refine Subset.antisymm (iUnion_subset fun n ↦ ball_subset_ball (hr_lt n).le) fun x hx ↦ ?_
    rw [mem_ball] at hx
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hx) hδ)
    refine mem_iUnion.mpr ⟨N, mem_ball.mpr ?_⟩
    have hle : 1 / ((N : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hmul := (lt_div_iff₀ hδ).mp (lt_of_le_of_lt hle hN)
    nlinarith
  have hmean : ∀ n : ℕ, ∫ x in ball y (r n), u x = volume.real (ball y (r n)) • u y := fun n ↦
    (hu.mono (closedBall_subset_ball (hr_lt n))).setIntegral_ball_eq
  have hlhs : Tendsto (fun n : ℕ ↦ ∫ x in ball y (r n), u x) atTop (𝓝 (∫ x in ball y δ, u x)) := by
    simp_rw [← integral_indicator measurableSet_ball]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖(ball y δ).indicator u x‖)
      (fun n ↦ ((hi.mono_set (ball_subset_ball (hr_lt n).le)).integrable_indicator
        measurableSet_ball).aestronglyMeasurable)
      (hi.integrable_indicator measurableSet_ball).norm
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · by_cases hxn : x ∈ ball y (r n)
      · simp [hxn, ball_subset_ball (hr_lt n).le hxn]
      · simp [hxn, norm_nonneg]
    · by_cases hxδ : x ∈ ball y δ
      · obtain ⟨N, hN⟩ := mem_iUnion.mp (hUnion.symm ▸ hxδ)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        simp [ball_subset_ball (hr_mono hn) hN, hxδ]
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
        simp [show x ∉ ball y (r n) from fun h ↦ hxδ (ball_subset_ball (hr_lt n).le h), hxδ]
  have hmeas_tend : Tendsto (fun n : ℕ ↦ volume (ball y (r n))) atTop (𝓝 (volume (ball y δ))) := by
    rw [← hUnion]
    exact tendsto_measure_iUnion_atTop fun m n hmn ↦ ball_subset_ball (hr_mono hmn)
  have hrhs : Tendsto (fun n : ℕ ↦ volume.real (ball y (r n)) • u y) atTop
      (𝓝 (volume.real (ball (0 : Plane) δ) • u y)) := by
    rw [Measure.real_def, ← Measure.addHaar_ball_center volume y δ]
    exact ((ENNReal.tendsto_toReal measure_ball_lt_top.ne).comp hmeas_tend).smul_const (u y)
  exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (hmean n).symm)

/-- **Uniform mean-value energy-change formula** on `boundedNeumannBand O γ₀ δ r`: valid for EVERY
lattice site `y ∈ δ • halfSpaceLattice ∩ omegaDelta (halfBoundedOpen O) δ` (both unactivated and
already activated) and every unit shear direction `ν` (`‖ν‖ = 1`). -/
theorem antiPlaneEnergyChange_boundedNeumannBand_eq {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    (μ σ_c γ γ₀ : ℝ) {δ : ℝ} (hγ₀ : 0 ≤ γ₀) (hδ : 0 < δ) (r : ℕ)
    {y ν : Plane} (hν : ‖ν‖ = 1)
    (hy : y ∈ (δ • halfSpaceLattice) ∩ omegaDelta (halfBoundedOpen O) δ) :
    antiPlaneEnergyChange (halfBoundedNeumann O hO hO₁) μ σ_c
        (linearShearW1p (halfBoundedOpen O) (isBounded_halfBoundedOpen hO) γ)
        (antiPlaneIncrements (halfBoundedOpen O) halfSpaceLattice γ₀ δ)
        (boundedNeumannBand O γ₀ δ r) (ballPlasticIncrement y ν γ₀ δ) =
      ((-γ₀ * volume.real (ball (0 : Plane) δ) *
          (⟪boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ r y, ν⟫_ℝ - σ_c) +
        γ₀ ^ 2 * antiPlaneJ0 (halfBoundedNeumann O hO hO₁) μ
          (ballPlasticIncrement y ν 1 δ) : ℝ) : EReal) := by
  let Ω := halfBoundedOpen O
  let D := halfBoundedNeumann O hO hO₁
  let g := linearShearW1p Ω (isBounded_halfBoundedOpen hO) γ
  let I := antiPlaneIncrements Ω halfSpaceLattice γ₀ δ
  have hball : ball y δ ⊆ (Ω : Set Plane) := ball_subset_of_mem_omegaDelta hy.2
  have hν_sp : ν ∈ Metric.sphere (0 : Plane) 1 := mem_sphere_zero_iff_norm.mpr hν
  have hqI : ballPlasticIncrement (Ω := Ω) y ν γ₀ δ ∈ I :=
    ballPlasticIncrement_mem_antiPlaneIncrements hν_sp hy
  let H := boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ r
  have hae_ball : (antiPlaneStress D μ g (boundedNeumannBand O γ₀ δ r) : Plane → Plane)
      =ᵐ[volume.restrict (ball y δ)] H :=
    ae_restrict_of_ae_restrict_of_subset hball
      (antiPlaneStress_boundedNeumannBand_ae_eq hO hO₁ μ γ γ₀ hδ r)
  have hH_int : IntegrableOn H (ball y δ) volume := by
    have hne : (volume.restrict (Ω : Set Plane)) (ball y δ) ≠ ⊤ :=
      ((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne
    have hσ_int : IntegrableOn (antiPlaneStress D μ g (boundedNeumannBand O γ₀ δ r))
        (ball y δ) volume := by
      have hi := integrableOn_Lp_of_measure_ne_top
        (antiPlaneStress D μ g (boundedNeumannBand O γ₀ δ r)) one_le_two hne
      rwa [IntegrableOn, Measure.restrict_restrict_of_subset hball] at hi
    exact hσ_int.congr_fun_ae hae_ball
  have hmean := setIntegral_ball_eq_of_harmonicOnNhd hδ
    (harmonicOnNhd_boundedNeumannBandStressAt_ball hO μ γ γ₀ hδ r hy) hH_int
  have hpair : ⟪antiPlaneStress D μ g (boundedNeumannBand O γ₀ δ r),
      ballPlasticIncrement y ν γ₀ δ⟫_ℝ =
      γ₀ * volume.real (ball (0 : Plane) δ) * ⟪H y, ν⟫_ℝ := by
    rw [inner_ballPlasticIncrement_eq hball]
    have hin_ae : (fun x ↦ ⟪(antiPlaneStress D μ g (boundedNeumannBand O γ₀ δ r)) x, ν⟫_ℝ)
        =ᵐ[volume.restrict (ball y δ)] fun x ↦ ⟪H x, ν⟫_ℝ :=
      hae_ball.mono fun x hx ↦ by dsimp only; rw [hx]
    have hcomm : ∫ x in ball y δ, ⟪H x, ν⟫_ℝ = ⟪∫ x in ball y δ, H x, ν⟫_ℝ := by
      simpa only [innerSL_apply_apply, real_inner_comm ν] using
        (innerSL ℝ ν).integral_comp_comm hH_int
    rw [integral_congr_ae hin_ae, hcomm, hmean, inner_smul_left, RCLike.conj_to_real]; ring
  rw [antiPlaneEnergyChange_eq_inner_add_J0 μ σ_c g hqI, hpair,
    antiPlaneDissipation_ballPlasticIncrement σ_c hγ₀ hν_sp hball,
    ballPlasticIncrement_smul, antiPlaneJ0_smul, ← Measure.real_def]
  congr 1; ring

end BandStressAndEnergy

/-! ### 2. Perturbative stress & energy estimates and minimizer characterization -/

section EstimatesAndArgmin

/-- Universal positive constant for Theorem 6.4 (`\label{thm:bounded_neumann}`), independent of
`μ, σ_c, γ₀, γ, δ, O`. -/
@[expose] def boundedNeumannAlpha : ℝ :=
  min (1 / 64 : ℝ) (halfSpaceUniversalGap / 32)

/-- Positivity of `boundedNeumannAlpha`. -/
theorem boundedNeumannAlpha_pos : 0 < boundedNeumannAlpha :=
  lt_min (by norm_num) (by linarith [halfSpaceUniversalGap_pos])

private lemma eshelbyGrad_e₂_smul_e₁ {δ c : ℝ} (hδ : 0 < δ) (hc : δ ≤ |c|) :
    eshelbyGrad δ e₂ (c • e₁) = (δ ^ 2 / (2 * c ^ 2)) • e₂ := by
  have hc_ne : c ≠ 0 := fun h ↦ by rw [h, abs_zero] at hc; linarith
  have hnorm : ‖c • e₁‖ = |c| := by rw [norm_smul, Real.norm_eq_abs, norm_e₁, mul_one]
  have hnot : c • e₁ ∉ ball (0 : Plane) δ := by
    rw [mem_ball_zero_iff, hnorm, not_lt]; exact hc
  rw [eshelbyGrad_notMem_ball hnot, hnorm, real_inner_smul_right, inner_e₁_right, e₂_apply_zero,
    mul_zero, mul_zero, zero_smul, sub_zero, smul_smul, show |c| ^ 2 = c ^ 2 from sq_abs c,
    show |c| ^ 4 = c ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
  congr 1; field_simp [hc_ne]

private lemma halfSpaceStress_band_endpoint_scale (μ γ γ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (r : ℕ) :
    halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) (((2 * (r : ℝ) + 1) * δ) • e₁) =
      (μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range (2 * r), (1 : ℝ) / ((j : ℝ) + 1) ^ 2)) •
        e₂ := by
  have hx_open : (2 * (r : ℝ) + 1) • e₁ ∈ (halfSpaceOpen : Set Plane) := by
    rw [mem_halfSpaceOpen_iff, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one]; positivity
  have h0 : (!₂[0, 2 * ((0 : ℤ) : ℝ)] : Plane) = 0 := by ext i; fin_cases i <;> simp
  rw [halfSpaceBandPlasticity_eq_shifted,
    show ((2 * (r : ℝ) + 1) * δ) • e₁ = δ • ((2 * (r : ℝ) + 1) • e₁) by module,
    halfSpaceStress_band_translate_scale μ γ γ₀ hδ r 0 _ hx_open, h0, sub_zero,
    halfSpaceStress_band_endpoint_eq]

private lemma halfSpaceStress_band_gap_scale {μ γ γ₀ δ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀)
    (hδ : 0 < δ) (hγ : γ₀ ≤ γ) {r : ℕ} (hr : 1 ≤ r) {y : Plane}
    (hy : y ∈ δ • halfSpaceLattice) (hne : y ≠ ((2 * (r : ℝ) + 1) * δ) • e₁) :
    halfSpaceUniversalGap * (μ * γ₀) ≤
      ‖halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) (((2 * (r : ℝ) + 1) * δ) • e₁)‖ +
        μ * γ₀ * δ ^ 2 / (16 * (((2 * (r : ℝ) + 1) * δ) ^ 2)) -
      ‖halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) y‖ -
        μ * γ₀ * δ ^ 2 / (16 * (y 0) ^ 2) := by
  rcases Set.mem_smul_set.mp hy with ⟨y', hy', rfl⟩
  have hy'_open : y' ∈ (halfSpaceOpen : Set Plane) := halfSpaceLattice_subset_halfSpaceOpen hy'
  have hend_open : (2 * (r : ℝ) + 1) • e₁ ∈ (halfSpaceOpen : Set Plane) := by
    rw [mem_halfSpaceOpen_iff, PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one]; positivity
  have h0 : (!₂[0, 2 * ((0 : ℤ) : ℝ)] : Plane) = 0 := by ext i; fin_cases i <;> simp
  have h1 : halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ)
      (((2 * (r : ℝ) + 1) * δ) • e₁) =
      halfSpaceStress μ γ 1 (halfSpaceBandPlasticity r γ₀ 1) ((2 * (r : ℝ) + 1) • e₁) := by
    rw [halfSpaceBandPlasticity_eq_shifted,
      show ((2 * (r : ℝ) + 1) * δ) • e₁ = δ • ((2 * (r : ℝ) + 1) • e₁) by module,
      halfSpaceStress_band_translate_scale μ γ γ₀ hδ r 0 _ hend_open, h0, sub_zero]
  have h2 : halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) (δ • y') =
      halfSpaceStress μ γ 1 (halfSpaceBandPlasticity r γ₀ 1) y' := by
    rw [halfSpaceBandPlasticity_eq_shifted,
      halfSpaceStress_band_translate_scale μ γ γ₀ hδ r 0 y' hy'_open, h0, sub_zero]
  have hne' : y' ≠ (2 * (r : ℝ) + 1) • e₁ := fun h ↦ hne (by rw [h]; module)
  have hgap := halfSpaceStress_band_gap_unit hμ hγ₀ hγ hr hy' hne'
  have hmul := mul_le_mul_of_nonneg_left hgap hμ.le
  have hy'0_ne : y' 0 ≠ 0 := (mem_halfSpaceOpen_iff.mp hy'_open).ne'
  have h0y : (δ • y') 0 = δ * y' 0 := by simp
  have hb1 : μ * (γ₀ / (16 * (2 * (r : ℝ) + 1) ^ 2)) =
      μ * γ₀ * δ ^ 2 / (16 * ((2 * (r : ℝ) + 1) * δ) ^ 2) := by field_simp [hδ.ne']
  have hb2 : μ * (γ₀ / (16 * (y' 0) ^ 2)) =
      μ * γ₀ * δ ^ 2 / (16 * ((δ • y') 0) ^ 2) := by rw [h0y]; field_simp [hδ.ne', hy'0_ne]
  rw [h1, h2]
  have hrw : μ * (‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity r γ₀ 1)
        ((2 * (r : ℝ) + 1) • e₁)‖ / μ + γ₀ / (16 * (2 * (r : ℝ) + 1) ^ 2) -
      ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity r γ₀ 1) y'‖ / μ -
        γ₀ / (16 * (y' 0) ^ 2)) =
      ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity r γ₀ 1) ((2 * (r : ℝ) + 1) • e₁)‖ +
        μ * (γ₀ / (16 * (2 * (r : ℝ) + 1) ^ 2)) -
      ‖halfSpaceStress μ γ 1 (halfSpaceBandPlasticity r γ₀ 1) y'‖ -
        μ * (γ₀ / (16 * (y' 0) ^ 2)) := by
    rw [mul_sub, mul_sub, mul_add, mul_div_cancel₀ _ hμ.ne', mul_div_cancel₀ _ hμ.ne']
  rw [hrw, hb1, hb2] at hmul
  linarith

/-- Margin and domain-containment bounds for all lattice sites `((2j + 1) δ) e₁` (`-r ≤ j ≤ r`)
when `1 ≤ r ≤ boundedNeumannAlpha * L`. -/
theorem margin_of_le_alpha_boundedNeumann {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    {δ : ℝ} (hδ : 0 < δ) (hδe₁ : (δ • e₁ : Plane) ∈ (O : Set Plane))
    {r : ℕ} (hr : 1 ≤ r)
    (hrL : (r : ℝ) ≤
      boundedNeumannAlpha * (Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ)) :
    let L := Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ
    64 ≤ L ∧
      (∀ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ),
        ((2 * (j : ℝ) + 1) * δ) • e₁ ∈ (O : Set Plane) ∧
          (L / 2) * δ ≤ Metric.infDist (((2 * (j : ℝ) + 1) * δ) • e₁) (frontier (O : Set Plane))) ∧
      (((2 * (r : ℝ) + 1) * δ) • e₁ ∈ omegaDelta (halfBoundedOpen O) δ ∧
        (L / 2) * δ ≤
          Metric.infDist (((2 * (r : ℝ) + 1) * δ) • e₁) (frontier (O : Set Plane))) := by
  intro L
  have hd_pos : 0 < Metric.infDist (δ • e₁) (frontier (O : Set Plane)) :=
    infDist_frontier_pos hO hδe₁
  have hL_pos : 0 < L := div_pos hd_pos hδ
  have hd_eq : Metric.infDist (δ • e₁) (frontier (O : Set Plane)) = L * δ :=
    (div_mul_cancel₀ _ hδ.ne').symm
  have hα_le : boundedNeumannAlpha ≤ 1 / 64 := min_le_left _ _
  have hr_le : (r : ℝ) ≤ L / 64 := by nlinarith
  have hL64 : 64 ≤ L := by
    have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
    linarith
  have hpt : ∀ (m : ℤ), |(m : ℝ)| ≤ (r : ℝ) →
      ((2 * (m : ℝ) + 1) * δ) • e₁ ∈ omegaDelta O δ ∧
        (L / 2) * δ ≤ Metric.infDist (((2 * (m : ℝ) + 1) * δ) • e₁) (frontier (O : Set Plane)) := by
    intro m hm
    have hdiff : ((2 * (m : ℝ) + 1) * δ) • e₁ - δ • e₁ = (2 * (m : ℝ) * δ) • e₁ := by
      rw [← sub_smul]; congr 1; ring
    have hnorm : ‖((2 * (m : ℝ) + 1) * δ) • e₁ - δ • e₁‖ = 2 * |(m : ℝ)| * δ := by
      rw [hdiff, norm_smul, norm_e₁, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ]
    have hmem : ((2 * (m : ℝ) + 1) * δ) • e₁ ∈ omegaDelta O δ :=
      mem_omegaDelta_of_dist_lt hδ hδe₁ (by rw [hnorm, hd_eq]; nlinarith)
    have hdist : (L / 2) * δ ≤
        Metric.infDist (((2 * (m : ℝ) + 1) * δ) • e₁) (frontier (O : Set Plane)) := by
      have htri := infDist_frontier_sub_le O (δ • e₁) (((2 * (m : ℝ) + 1) * δ) • e₁)
      rw [hnorm, hd_eq] at htri; nlinarith
    exact ⟨hmem, hdist⟩
  refine ⟨hL64, fun j hj ↦ ?_, ?_⟩
  · rw [Finset.mem_Ico] at hj
    have hj_lo : -((r : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hj_hi : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hj.2.le
    have habs : |(j : ℝ)| ≤ r := abs_le.mpr ⟨hj_lo, hj_hi⟩
    exact ⟨(hpt j habs).1.1, (hpt j habs).2⟩
  · have hr_abs : |((r : ℤ) : ℝ)| ≤ (r : ℝ) := by
      simp only [Int.cast_natCast]
      exact abs_of_nonneg (Nat.cast_nonneg r) |>.le
    obtain ⟨hmemO, hdist⟩ := hpt (r : ℤ) hr_abs
    simp only [Int.cast_natCast] at hmemO hdist
    have hx_pos : 0 < (((2 * (r : ℝ) + 1) * δ) • e₁) 0 := by
      simp only [PiLp.smul_apply, e₁_apply_zero, smul_eq_mul, mul_one]; positivity
    have hx_fst : δ ≤ (((2 * (r : ℝ) + 1) * δ) • e₁) 0 :=
      le_fst_of_mem_smul_halfSpaceLattice hδ (odd_smul_e₁_mem_smul_halfSpaceLattice δ r)
    exact ⟨(mem_omegaDelta_halfBoundedOpen_iff hO ⟨hmemO.1, hx_pos⟩).mpr ⟨hx_fst, hmemO.2⟩, hdist⟩

private lemma endpoint_energy_estimates {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    (hO₂ : reflX₂ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {μ σ_c γ₀ γ δ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hγ : γ₀ ≤ γ)
    (hδe₁ : (δ • e₁ : Plane) ∈ (O : Set Plane)) {r : ℕ} (hr : 1 ≤ r)
    (hrL : (r : ℝ) ≤
      boundedNeumannAlpha * (Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ)) :
    let Ω := halfBoundedOpen O
    let D := halfBoundedNeumann O hO hO₁
    let g := linearShearW1p Ω (isBounded_halfBoundedOpen hO) γ
    let I := antiPlaneIncrements Ω halfSpaceLattice γ₀ δ
    let L := Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ
    let x_r := ((2 * (r : ℝ) + 1) * δ) • e₁
    let S_hs := μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range (2 * r), (1 : ℝ) / ((j : ℝ) + 1) ^ 2)
    (∀ ν : Plane, ‖ν‖ = 1 →
      antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ r)
          (ballPlasticIncrement x_r e₂ γ₀ δ) ≤
        antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ r)
          (ballPlasticIncrement x_r ν γ₀ δ) ∧
      (ν ≠ e₂ →
        antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ r)
          (ballPlasticIncrement x_r e₂ γ₀ δ) <
        antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ r)
          (ballPlasticIncrement x_r ν γ₀ δ))) ∧
    (antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ r)
        (ballPlasticIncrement x_r e₂ γ₀ δ) ≤
      ((-γ₀ * volume.real (ball (0 : Plane) δ) *
          (S_hs + μ * γ₀ * δ ^ 2 / (16 * (x_r 0) ^ 2) - σ_c - μ * γ₀ / 4 -
            (8 * (r : ℝ) + 4) * μ * γ₀ / L ^ 2) : ℝ) : EReal)) := by
  intro Ω D g I L x_r S_hs
  obtain ⟨hL64, hj_info, hx_r_mem, hx_r_dist⟩ :=
    margin_of_le_alpha_boundedNeumann hO hδ hδe₁ hr hrL
  have hL_pos : 0 < L := by linarith
  have hx_r_lat : x_r ∈ (δ • halfSpaceLattice) ∩ omegaDelta Ω δ :=
    ⟨odd_smul_e₁_mem_smul_halfSpaceLattice δ r, hx_r_mem⟩
  have hvol_pos : 0 < volume.real (ball (0 : Plane) δ) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 hδ).ne' measure_ball_lt_top.ne
  have hsum_ge1 : (1 : ℝ) ≤ ∑ j ∈ Finset.range (2 * r), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    have h0mem : (0 : ℕ) ∈ Finset.range (2 * r) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1) ^ 2)
      (fun j _ ↦ by positivity) h0mem
    exact (by norm_num : (1 : ℝ) ≤ 1 / (((0 : ℕ) : ℝ) + 1) ^ 2).trans hle
  have hShs_ge : (9 / 8 : ℝ) * (μ * γ₀) ≤ S_hs := by
    dsimp only [S_hs]
    have h1 : γ₀ ≤ γ := hγ
    have h2 : γ₀ / 8 ≤ (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range (2 * r), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hsum_ge1
    have h3 : (9 / 8 : ℝ) * γ₀ ≤
        γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range (2 * r), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left h3 hμ.le).trans_eq' (by ring)
  have hx_r_1 : x_r 1 = 0 := by simp [x_r]
  have hx_r_O : x_r ∈ (O : Set Plane) := hx_r_mem.1.1
  let C_end : ℝ := ∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ),
    ⟪dirichletCorrectorGrad O hO δ hδ e₂ (((2 * (j : ℝ) + 1) * δ) • e₁) x_r, e₂⟫_ℝ
  have hstress_eq : boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ r x_r =
      (S_hs + μ * γ₀ * C_end) • e₂ := by
    rw [boundedNeumannBandStressAt_def, halfSpaceStress_band_endpoint_scale μ γ γ₀ hδ r]
    have hsum_smul : ∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ),
        dirichletCorrectorGrad O hO δ hδ e₂ (((2 * (j : ℝ) + 1) * δ) • e₁) x_r = C_end • e₂ := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact dirichletCorrectorGrad_e₂_eq_smul hO hO₂ hδ (by simp) hx_r_1 hx_r_O
    rw [hsum_smul, smul_smul, ← add_smul]
  have hC_bound : |C_end| ≤ 8 * (r : ℝ) / L ^ 2 := by
    calc |C_end|
        ≤ ∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ),
            |⟪dirichletCorrectorGrad O hO δ hδ e₂ (((2 * (j : ℝ) + 1) * δ) • e₁) x_r, e₂⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ), (4 : ℝ) / L ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨hzO, hz_dist⟩ := hj_info j hj
          have h1 := abs_inner_dirichletCorrectorGrad_le hO hδ hzO norm_e₂ norm_e₂ hx_r_O
          have hden : ((L / 2) * δ) * ((L / 2) * δ) ≤
              Metric.infDist x_r (frontier (O : Set Plane)) *
                Metric.infDist (((2 * (j : ℝ) + 1) * δ) • e₁) (frontier (O : Set Plane)) :=
            mul_le_mul hx_r_dist hz_dist (by positivity)
              ((by positivity : (0 : ℝ) < (L / 2) * δ).le.trans hx_r_dist)
          refine h1.trans
            ((div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hden).trans_eq ?_)
          field_simp [hδ.ne', hL_pos.ne']; ring
      _ = ((Finset.Ico (-(r : ℤ)) (r : ℤ)).card : ℝ) * ((4 : ℝ) / L ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 8 * (r : ℝ) / L ^ 2 := by
          rw [Int.card_Ico, show (r : ℤ) - -(r : ℤ) = (2 * r : ℕ) by omega, Int.toNat_natCast,
            Nat.cast_mul, Nat.cast_ofNat]; ring
  let s_end : ℝ := S_hs + μ * γ₀ * C_end
  have hs_end_ge : S_hs - 8 * (r : ℝ) * (μ * γ₀) / L ^ 2 ≤ s_end := by
    have h1 := (neg_le_abs C_end).trans hC_bound
    have h2 : -(8 * (r : ℝ) / L ^ 2) * (μ * γ₀) ≤ C_end * (μ * γ₀) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_pos hμ hγ₀).le
    dsimp only [s_end]; linarith [show -(8 * (r : ℝ) / L ^ 2) * (μ * γ₀) =
      -(8 * (r : ℝ) * (μ * γ₀) / L ^ 2) by ring]
  have hRx_r_O : reflX₁ x_r ∈ (O : Set Plane) := by rw [← hO₁]; simpa using hx_r_O
  have hRx_r_1 : (reflX₁ x_r) 1 = 0 := by simp [hx_r_1]
  have hRx_r_dist : (L / 2) * δ ≤ Metric.infDist (reflX₁ x_r) (frontier (O : Set Plane)) := by
    rwa [infDist_frontier_comp_isometry reflX₁ hO₁ x_r]
  have hcorr_bd : ∀ (ξ η y' : Plane), y' ∈ (O : Set Plane) →
      (L / 2) * δ ≤ Metric.infDist y' (frontier (O : Set Plane)) → ‖ξ‖ = 1 → ‖η‖ = 1 →
      |⟪dirichletCorrectorGrad O hO δ hδ ξ y' x_r, η⟫_ℝ| ≤ 4 / L ^ 2 := by
    intro ξ η y' hy'O hy'd hξ hη
    have h1 := abs_inner_dirichletCorrectorGrad_le hO hδ hy'O hξ hη hx_r_O
    have hden : ((L / 2) * δ) * ((L / 2) * δ) ≤
        Metric.infDist x_r (frontier (O : Set Plane)) *
          Metric.infDist y' (frontier (O : Set Plane)) :=
      mul_le_mul hx_r_dist hy'd (by positivity)
        ((by positivity : (0 : ℝ) < (L / 2) * δ).le.trans hx_r_dist)
    refine h1.trans ((div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hden).trans_eq ?_)
    field_simp [hδ.ne', hL_pos.ne']; ring
  constructor
  · intro ν hν
    let a₁ := ⟪dirichletCorrectorGrad O hO δ hδ e₁ x_r x_r, e₁⟫_ℝ
    let a₂ := ⟪dirichletCorrectorGrad O hO δ hδ e₂ x_r x_r, e₂⟫_ℝ
    let b₁ := ⟪dirichletCorrectorGrad O hO δ hδ e₁ (reflX₁ x_r) x_r, e₁⟫_ℝ
    let b₂ := ⟪dirichletCorrectorGrad O hO δ hδ e₂ (reflX₁ x_r) x_r, e₂⟫_ℝ
    have ha₁ : |a₁| ≤ 4 / L ^ 2 := hcorr_bd e₁ e₁ x_r hx_r_O hx_r_dist norm_e₁ norm_e₁
    have ha₂ : |a₂| ≤ 4 / L ^ 2 := hcorr_bd e₂ e₂ x_r hx_r_O hx_r_dist norm_e₂ norm_e₂
    have hb₁ : |b₁| ≤ 4 / L ^ 2 := hcorr_bd e₁ e₁ (reflX₁ x_r) hRx_r_O hRx_r_dist norm_e₁ norm_e₁
    have hb₂ : |b₂| ≤ 4 / L ^ 2 := hcorr_bd e₂ e₂ (reflX₁ x_r) hRx_r_O hRx_r_dist norm_e₂ norm_e₂
    have hsq_unit : (ν 0) ^ 2 + (ν 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq ν
      rw [hν, one_pow, Fin.sum_univ_two] at h
      simpa only [Real.norm_eq_abs, sq_abs] using h.symm
    have hν1_abs : |ν 1| ≤ 1 := by
      have hsq1 : (ν 1) ^ 2 ≤ 1 := by linarith [sq_nonneg (ν 0)]
      exact abs_le.mpr
        ⟨by have := mul_self_nonneg (ν 1 + 1); linarith,
         by have := mul_self_nonneg (ν 1 - 1); linarith⟩
    have h1m_nn : 0 ≤ 1 - ν 1 := by linarith [(abs_le.mp hν1_abs).2]
    have hbr_pos : 0 < s_end + (γ₀ * μ / 2) * (1 + ν 1) * ((a₂ + b₂) - (a₁ - b₁)) := by
      have hα_le : boundedNeumannAlpha ≤ 1 / 64 := min_le_left _ _
      have hr_le : (r : ℝ) ≤ L / 64 :=
        hrL.trans (mul_le_mul_of_nonneg_right hα_le hL_pos.le) |>.trans_eq (by ring)
      have hterm1 : 8 * (r : ℝ) / L ^ 2 ≤ 1 / 512 := by
        calc 8 * (r : ℝ) / L ^ 2
            ≤ 8 * (L / 64) / L ^ 2 := by gcongr
          _ = 1 / (8 * L) := by field_simp [hL_pos.ne']; ring
          _ ≤ 1 / (8 * 64) := by gcongr
          _ = 1 / 512 := by norm_num
      have hterm2 : 16 / L ^ 2 ≤ 1 / 256 := by
        calc 16 / L ^ 2
            ≤ 16 / 64 ^ 2 := by gcongr
          _ = 1 / 256 := by norm_num
      have hcomb : |a₂ + b₂ - (a₁ - b₁)| ≤ 16 / L ^ 2 := by
        have htri : |a₂ + b₂ - (a₁ - b₁)| ≤ |a₂| + |b₂| + |a₁| + |b₁| := by
          linarith [abs_sub (a₂ + b₂) (a₁ - b₁), abs_add_le a₂ b₂, abs_sub a₁ b₁]
        have hsum4 : |a₂| + |b₂| + |a₁| + |b₁| ≤ 16 / L ^ 2 := by
          linarith [show 4 / L ^ 2 + 4 / L ^ 2 + 4 / L ^ 2 + 4 / L ^ 2 = 16 / L ^ 2 by ring]
        exact htri.trans hsum4
      have hprod : |(1 + ν 1) * ((a₂ + b₂) - (a₁ - b₁))| ≤ 32 / L ^ 2 := by
        rw [abs_mul]
        have h1p : |1 + ν 1| ≤ 2 := by
          have := abs_le.mp hν1_abs; rw [abs_le]; constructor <;> linarith
        calc |1 + ν 1| * |a₂ + b₂ - (a₁ - b₁)|
            ≤ 2 * (16 / L ^ 2) := mul_le_mul h1p hcomb (abs_nonneg _) (by norm_num)
          _ = 32 / L ^ 2 := by ring
      have hlo : -(32 / L ^ 2) ≤ (1 + ν 1) * ((a₂ + b₂) - (a₁ - b₁)) :=
        (neg_le_neg hprod).trans (neg_abs_le _)
      have hmul_lo : -(16 / L ^ 2) * (μ * γ₀) ≤
          (γ₀ * μ / 2) * (1 + ν 1) * ((a₂ + b₂) - (a₁ - b₁)) := by
        have h3 := mul_le_mul_of_nonneg_left hlo (show 0 ≤ γ₀ * μ / 2 by positivity)
        linarith [show γ₀ * μ / 2 * -(32 / L ^ 2) = -(16 / L ^ 2) * (μ * γ₀) by ring,
          show γ₀ * μ / 2 * ((1 + ν 1) * (a₂ + b₂ - (a₁ - b₁))) =
            (γ₀ * μ / 2) * (1 + ν 1) * (a₂ + b₂ - (a₁ - b₁)) by ring]
      have h8r : 8 * (r : ℝ) * (μ * γ₀) / L ^ 2 ≤ (1 / 512 : ℝ) * (μ * γ₀) := by
        rw [show 8 * (r : ℝ) * (μ * γ₀) / L ^ 2 = (8 * (r : ℝ) / L ^ 2) * (μ * γ₀) by ring]
        exact mul_le_mul_of_nonneg_right hterm1 (mul_pos hμ hγ₀).le
      have h16 : (16 / L ^ 2) * (μ * γ₀) ≤ (1 / 256 : ℝ) * (μ * γ₀) :=
        mul_le_mul_of_nonneg_right hterm2 (mul_pos hμ hγ₀).le
      have hμγ_pos : 0 < μ * γ₀ := mul_pos hμ hγ₀
      linarith
    have he2_sq : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_e₂, one_pow]
    rw [antiPlaneEnergyChange_boundedNeumannBand_eq hO hO₁ μ σ_c γ γ₀ hγ₀.le hδ r norm_e₂ hx_r_lat,
      antiPlaneEnergyChange_boundedNeumannBand_eq hO hO₁ μ σ_c γ γ₀ hγ₀.le hδ r hν hx_r_lat,
      EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff,
      antiPlaneJ0_halfBoundedNeumann_eq hO hO₁ μ hδ norm_e₂ hx_r_mem,
      antiPlaneJ0_halfBoundedNeumann_eq hO hO₁ μ hδ hν hx_r_mem,
      hstress_eq, real_inner_smul_left, real_inner_smul_left,
      he2_sq, inner_e₂_left, reflX₁_e₂,
      inner_dirichletCorrectorGrad_diag hO hO₂ hδ ν hx_r_1 hx_r_1 hx_r_O,
      inner_dirichletCorrectorGrad_reflX₁_diag hO hO₂ hδ ν hRx_r_1 hx_r_1 hx_r_O]
    have h0sq : (ν 0) ^ 2 = 1 - (ν 1) ^ 2 := by linarith
    have hdiff_eq :
        (-γ₀ * volume.real (ball (0 : Plane) δ) * (s_end * ν 1 - σ_c) +
          γ₀ ^ 2 * ((μ / 2) * volume.real (ball (0 : Plane) δ) *
            (1 / 2 - δ ^ 2 / (8 * (x_r 0) ^ 2) -
              ((ν 0) ^ 2 * a₁ + (ν 1) ^ 2 * a₂) -
              (-((ν 0) ^ 2) * b₁ + (ν 1) ^ 2 * b₂)))) -
        (-γ₀ * volume.real (ball (0 : Plane) δ) * (s_end * 1 - σ_c) +
          γ₀ ^ 2 * ((μ / 2) * volume.real (ball (0 : Plane) δ) *
            (1 / 2 - δ ^ 2 / (8 * (x_r 0) ^ 2) - a₂ - b₂))) =
        γ₀ * volume.real (ball (0 : Plane) δ) * (1 - ν 1) *
          (s_end + (γ₀ * μ / 2) * (1 + ν 1) * ((a₂ + b₂) - (a₁ - b₁))) := by
      rw [h0sq]; ring
    have hnonneg : 0 ≤ (-γ₀ * volume.real (ball (0 : Plane) δ) * (s_end * ν 1 - σ_c) +
          γ₀ ^ 2 * ((μ / 2) * volume.real (ball (0 : Plane) δ) *
            (1 / 2 - δ ^ 2 / (8 * (x_r 0) ^ 2) -
              ((ν 0) ^ 2 * a₁ + (ν 1) ^ 2 * a₂) -
              (-((ν 0) ^ 2) * b₁ + (ν 1) ^ 2 * b₂)))) -
        (-γ₀ * volume.real (ball (0 : Plane) δ) * (s_end * 1 - σ_c) +
          γ₀ ^ 2 * ((μ / 2) * volume.real (ball (0 : Plane) δ) *
            (1 / 2 - δ ^ 2 / (8 * (x_r 0) ^ 2) - a₂ - b₂))) := by
      rw [hdiff_eq]
      exact mul_nonneg (mul_nonneg (mul_nonneg hγ₀.le measureReal_nonneg) h1m_nn) hbr_pos.le
    refine ⟨by linarith, fun hne ↦ ?_⟩
    have h1m_pos : 0 < 1 - ν 1 := by
      rcases lt_or_eq_of_le h1m_nn with hlt | heq
      · exact hlt
      · exfalso; apply hne
        have h1 : ν 1 = 1 := by linarith
        have h0 : ν 0 = 0 := sq_eq_zero_iff.mp (by linear_combination hsq_unit - (ν 1 + 1) * h1)
        ext i; fin_cases i <;> simp [h0, h1]
    have hpos : 0 < (-γ₀ * volume.real (ball (0 : Plane) δ) * (s_end * ν 1 - σ_c) +
          γ₀ ^ 2 * ((μ / 2) * volume.real (ball (0 : Plane) δ) *
            (1 / 2 - δ ^ 2 / (8 * (x_r 0) ^ 2) -
              ((ν 0) ^ 2 * a₁ + (ν 1) ^ 2 * a₂) -
              (-((ν 0) ^ 2) * b₁ + (ν 1) ^ 2 * b₂)))) -
        (-γ₀ * volume.real (ball (0 : Plane) δ) * (s_end * 1 - σ_c) +
          γ₀ ^ 2 * ((μ / 2) * volume.real (ball (0 : Plane) δ) *
            (1 / 2 - δ ^ 2 / (8 * (x_r 0) ^ 2) - a₂ - b₂))) := by
      rw [hdiff_eq]
      exact mul_pos (mul_pos (mul_pos hγ₀ hvol_pos) h1m_pos) hbr_pos
    linarith
  · have he2_sq : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_e₂, one_pow]
    rw [antiPlaneEnergyChange_boundedNeumannBand_eq hO hO₁ μ σ_c γ γ₀ hγ₀.le hδ r norm_e₂ hx_r_lat,
      EReal.coe_le_coe_iff, hstress_eq, inner_smul_left, RCLike.conj_to_real, he2_sq, mul_one]
    have hJ0_ub := (antiPlaneJ0_halfBoundedNeumann_bounds hO hO₁ hμ.le hδ norm_e₂ hx_r_mem).2
    have hJ0_err : 2 * δ ^ 2 / Metric.infDist x_r (frontier (O : Set Plane)) ^ 2 ≤ 8 / L ^ 2 := by
      have hsq : ((L / 2) * δ) ^ 2 ≤ Metric.infDist x_r (frontier (O : Set Plane)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hx_r_dist 2
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq).trans_eq ?_
      field_simp [hδ.ne', hL_pos.ne']; ring
    have hJ0_le : antiPlaneJ0 D μ (ballPlasticIncrement x_r e₂ 1 δ) ≤
        (μ / 2) * volume.real (ball (0 : Plane) δ) *
          (1 / 2 - δ ^ 2 / (8 * (x_r 0) ^ 2) + 8 / L ^ 2) :=
      hJ0_ub.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h1 : -γ₀ * volume.real (ball (0 : Plane) δ) * (s_end - σ_c) +
          γ₀ ^ 2 * antiPlaneJ0 D μ (ballPlasticIncrement x_r e₂ 1 δ) ≤
        -γ₀ * volume.real (ball (0 : Plane) δ) * (s_end - σ_c) +
          γ₀ ^ 2 * ((μ / 2) * volume.real (ball (0 : Plane) δ) *
            (1 / 2 - δ ^ 2 / (8 * (x_r 0) ^ 2) + 8 / L ^ 2)) := by
      gcongr
    have h2 : -γ₀ * volume.real (ball (0 : Plane) δ) * (s_end - σ_c) ≤
        -γ₀ * volume.real (ball (0 : Plane) δ) *
          (S_hs - 8 * (r : ℝ) * (μ * γ₀) / L ^ 2 - σ_c) := by
      have hneg_fac : -γ₀ * volume.real (ball (0 : Plane) δ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ₀.le) measureReal_nonneg
      exact mul_le_mul_of_nonpos_left (sub_le_sub_right hs_end_ge σ_c) hneg_fac
    have halg : -γ₀ * volume.real (ball (0 : Plane) δ) *
          (S_hs - 8 * (r : ℝ) * (μ * γ₀) / L ^ 2 - σ_c) +
        γ₀ ^ 2 * ((μ / 2) * volume.real (ball (0 : Plane) δ) *
          (1 / 2 - δ ^ 2 / (8 * (x_r 0) ^ 2) + 8 / L ^ 2)) =
        -γ₀ * volume.real (ball (0 : Plane) δ) *
          (S_hs + μ * γ₀ * δ ^ 2 / (16 * (x_r 0) ^ 2) - σ_c - μ * γ₀ / 4 -
            (8 * (r : ℝ) + 4) * μ * γ₀ / L ^ 2) := by ring
    linarith

private lemma off_endpoint_strict_gt {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    (hO₂ : reflX₂ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {μ σ_c γ₀ γ δ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hγ : γ₀ ≤ γ)
    (hδe₁ : (δ • e₁ : Plane) ∈ (O : Set Plane)) {r : ℕ} (hr : 1 ≤ r)
    (hrL : (r : ℝ) ≤ boundedNeumannAlpha * (Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ))
    {y ν : Plane} (hν : ‖ν‖ = 1)
    (hy : y ∈ (δ • halfSpaceLattice) ∩ omegaDelta (halfBoundedOpen O) δ)
    (hne : y ≠ ((2 * (r : ℝ) + 1) * δ) • e₁) :
    let Ω := halfBoundedOpen O
    let D := halfBoundedNeumann O hO hO₁
    let g := linearShearW1p Ω (isBounded_halfBoundedOpen hO) γ
    let I := antiPlaneIncrements Ω halfSpaceLattice γ₀ δ
    antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ r)
        (ballPlasticIncrement (((2 * (r : ℝ) + 1) * δ) • e₁) e₂ γ₀ δ) <
      antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ r)
        (ballPlasticIncrement y ν γ₀ δ) := by
  intro Ω D g I
  let L := Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ
  let x_r : Plane := ((2 * (r : ℝ) + 1) * δ) • e₁
  let S_hs := μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range (2 * r), (1 : ℝ) / ((j : ℝ) + 1) ^ 2)
  obtain ⟨hL64, hj_info, _, _⟩ := margin_of_le_alpha_boundedNeumann hO hδ hδe₁ hr hrL
  have hL_pos : 0 < L := by linarith
  have hvol_pos : 0 < volume.real (ball (0 : Plane) δ) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 hδ).ne' measure_ball_lt_top.ne
  have hend_ub := (endpoint_energy_estimates (σ_c := σ_c) hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ hr hrL).2
  have hy_dist : δ ≤ Metric.infDist y (frontier (O : Set Plane)) :=
    ((mem_omegaDelta_halfBoundedOpen_iff hO hy.2.1).mp hy.2).2
  have hyO : y ∈ (O : Set Plane) := hy.2.1.1
  have hcorr_y : ‖(μ * γ₀) • ∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ),
      dirichletCorrectorGrad O hO δ hδ e₂ (((2 * (j : ℝ) + 1) * δ) • e₁) y‖ ≤
      4 * (r : ℝ) * (μ * γ₀) / L := by
    rw [norm_smul, Real.norm_of_nonneg (mul_pos hμ hγ₀).le]
    have hsum_le : ‖∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ),
        dirichletCorrectorGrad O hO δ hδ e₂ (((2 * (j : ℝ) + 1) * δ) • e₁) y‖ ≤
        4 * (r : ℝ) / L := by
      calc ‖∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ),
              dirichletCorrectorGrad O hO δ hδ e₂ (((2 * (j : ℝ) + 1) * δ) • e₁) y‖
          ≤ ∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ),
              ‖dirichletCorrectorGrad O hO δ hδ e₂ (((2 * (j : ℝ) + 1) * δ) • e₁) y‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ), (2 : ℝ) / L := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            obtain ⟨hzO, hz_dist⟩ := hj_info j hj
            have h1 := norm_dirichletCorrectorGrad_le hO hδ hzO norm_e₂ hyO
            have hden : δ * ((L / 2) * δ) ≤
                Metric.infDist y (frontier (O : Set Plane)) *
                  Metric.infDist (((2 * (j : ℝ) + 1) * δ) • e₁) (frontier (O : Set Plane)) :=
              mul_le_mul hy_dist hz_dist (by positivity) (hδ.le.trans hy_dist)
            refine h1.trans ((div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hden).trans_eq
              ?_)
            field_simp [hδ.ne', hL_pos.ne']
        _ = ((Finset.Ico (-(r : ℤ)) (r : ℤ)).card : ℝ) * ((2 : ℝ) / L) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 4 * (r : ℝ) / L := by
            rw [Int.card_Ico, show (r : ℤ) - -(r : ℤ) = (2 * r : ℕ) by omega, Int.toNat_natCast,
              Nat.cast_mul, Nat.cast_ofNat]; ring
    calc μ * γ₀ * ‖∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ),
            dirichletCorrectorGrad O hO δ hδ e₂ (((2 * (j : ℝ) + 1) * δ) • e₁) y‖
        ≤ μ * γ₀ * (4 * (r : ℝ) / L) := mul_le_mul_of_nonneg_left hsum_le (mul_pos hμ hγ₀).le
      _ = 4 * (r : ℝ) * (μ * γ₀) / L := by ring
  have hinner_y : ⟪boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ r y, ν⟫_ℝ ≤
      ‖halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) y‖ + 4 * (r : ℝ) * (μ * γ₀) / L := by
    calc ⟪boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ r y, ν⟫_ℝ
        ≤ ‖boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ r y‖ * ‖ν‖ := real_inner_le_norm _ _
      _ = ‖boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ r y‖ := by rw [hν, mul_one]
      _ ≤ ‖halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) y‖ +
            ‖(μ * γ₀) • ∑ j ∈ Finset.Ico (-(r : ℤ)) (r : ℤ),
              dirichletCorrectorGrad O hO δ hδ e₂ (((2 * (j : ℝ) + 1) * δ) • e₁) y‖ :=
          norm_add_le _ _
      _ ≤ ‖halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) y‖ +
            4 * (r : ℝ) * (μ * γ₀) / L := by linarith
  have hJ0_lb := antiPlaneJ0_halfBoundedNeumann_ge hO hO₁ hμ.le hδ hν hy.2
  have hgap := halfSpaceStress_band_gap_scale hμ hγ₀ hδ hγ hr hy.1 hne
  have hShs_norm : ‖halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) x_r‖ = S_hs := by
    rw [halfSpaceStress_band_endpoint_scale μ γ γ₀ hδ r, norm_smul, norm_e₂, mul_one,
      Real.norm_of_nonneg]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (2 * r), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hγ_pos : 0 < γ := lt_of_lt_of_le hγ₀ hγ
    positivity
  have hx_r0 : x_r 0 = (2 * (r : ℝ) + 1) * δ := by simp [x_r]
  rw [hShs_norm, ← hx_r0] at hgap
  have hα_le_gap : boundedNeumannAlpha ≤ halfSpaceUniversalGap / 32 := min_le_right _ _
  have hα_le_64 : boundedNeumannAlpha ≤ 1 / 64 := min_le_left _ _
  have hr_ge1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have herr_lt : 4 * (r : ℝ) / L + (8 * (r : ℝ) + 4) / L ^ 2 < halfSpaceUniversalGap := by
    have hr_gap : (r : ℝ) ≤ (halfSpaceUniversalGap / 32) * L :=
      hrL.trans (mul_le_mul_of_nonneg_right hα_le_gap hL_pos.le)
    have h1 : 4 * (r : ℝ) / L ≤ halfSpaceUniversalGap / 8 := by
      calc 4 * (r : ℝ) / L
          ≤ 4 * ((halfSpaceUniversalGap / 32) * L) / L := by gcongr
        _ = halfSpaceUniversalGap / 8 := by field_simp [hL_pos.ne']; ring
    have h2 : (8 * (r : ℝ) + 4) / L ^ 2 ≤ halfSpaceUniversalGap / 32 := by
      have h12 : 8 * (r : ℝ) + 4 ≤ 12 * (r : ℝ) := by linarith
      have hL12 : (12 : ℝ) ≤ L := by linarith
      calc (8 * (r : ℝ) + 4) / L ^ 2
          ≤ (12 * (r : ℝ)) / L ^ 2 := by gcongr
        _ ≤ (12 * ((halfSpaceUniversalGap / 32) * L)) / L ^ 2 := by gcongr
        _ = (12 / L) * (halfSpaceUniversalGap / 32) := by field_simp [hL_pos.ne']
        _ ≤ 1 * (halfSpaceUniversalGap / 32) :=
            mul_le_mul_of_nonneg_right ((div_le_one hL_pos).mpr hL12)
              (by linarith [halfSpaceUniversalGap_pos])
        _ = halfSpaceUniversalGap / 32 := one_mul _
    linarith [halfSpaceUniversalGap_pos]
  have herr_mul : 4 * (r : ℝ) * (μ * γ₀) / L + (8 * (r : ℝ) + 4) * μ * γ₀ / L ^ 2 <
      halfSpaceUniversalGap * (μ * γ₀) := by
    have := mul_lt_mul_of_pos_right herr_lt (mul_pos hμ hγ₀)
    linarith [show (4 * (r : ℝ) / L + (8 * (r : ℝ) + 4) / L ^ 2) * (μ * γ₀) =
      4 * (r : ℝ) * (μ * γ₀) / L + (8 * (r : ℝ) + 4) * μ * γ₀ / L ^ 2 by ring]
  refine lt_of_le_of_lt hend_ub ?_
  change ((-γ₀ * volume.real (ball (0 : Plane) δ) *
      (S_hs + μ * γ₀ * δ ^ 2 / (16 * (x_r 0) ^ 2) - σ_c - μ * γ₀ / 4 -
        (8 * (r : ℝ) + 4) * μ * γ₀ / L ^ 2) : ℝ) : EReal) < _
  rw [antiPlaneEnergyChange_boundedNeumannBand_eq hO hO₁ μ σ_c γ γ₀ hγ₀.le hδ r hν hy,
    EReal.coe_lt_coe_iff]
  have hy_lb : -γ₀ * volume.real (ball (0 : Plane) δ) *
        (‖halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) y‖ +
          4 * (r : ℝ) * (μ * γ₀) / L - σ_c) +
      γ₀ ^ 2 * ((μ / 2) * volume.real (ball (0 : Plane) δ) * (1 / 2 - δ ^ 2 / (8 * (y 0) ^ 2))) ≤
      -γ₀ * volume.real (ball (0 : Plane) δ) *
        (⟪boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ r y, ν⟫_ℝ - σ_c) +
      γ₀ ^ 2 * antiPlaneJ0 D μ (ballPlasticIncrement y ν 1 δ) := by
    have hneg_fac : -γ₀ * volume.real (ball (0 : Plane) δ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ₀.le) measureReal_nonneg
    have h1 := mul_le_mul_of_nonpos_left (sub_le_sub_right hinner_y σ_c) hneg_fac
    have h2 := mul_le_mul_of_nonneg_left hJ0_lb (sq_nonneg γ₀)
    linarith
  have halg_y : -γ₀ * volume.real (ball (0 : Plane) δ) *
        (‖halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) y‖ +
          4 * (r : ℝ) * (μ * γ₀) / L - σ_c) +
      γ₀ ^ 2 * ((μ / 2) * volume.real (ball (0 : Plane) δ) * (1 / 2 - δ ^ 2 / (8 * (y 0) ^ 2))) =
      -γ₀ * volume.real (ball (0 : Plane) δ) *
        (‖halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) y‖ +
          μ * γ₀ * δ ^ 2 / (16 * (y 0) ^ 2) - σ_c - μ * γ₀ / 4 + 4 * (r : ℝ) * (μ * γ₀) / L) := by
    ring
  rw [halg_y] at hy_lb
  have hpos_fac : 0 < γ₀ * volume.real (ball (0 : Plane) δ) := mul_pos hγ₀ hvol_pos
  have hlt1 := mul_lt_mul_of_pos_left (show
    ‖halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) y‖ +
      μ * γ₀ * δ ^ 2 / (16 * (y 0) ^ 2) - σ_c - μ * γ₀ / 4 + 4 * (r : ℝ) * (μ * γ₀) / L <
    S_hs + μ * γ₀ * δ ^ 2 / (16 * (x_r 0) ^ 2) - σ_c - μ * γ₀ / 4 -
      (8 * (r : ℝ) + 4) * μ * γ₀ / L ^ 2 by linarith) hpos_fac
  linarith [show -γ₀ * volume.real (ball (0 : Plane) δ) *
      (S_hs + μ * γ₀ * δ ^ 2 / (16 * (x_r 0) ^ 2) - σ_c - μ * γ₀ / 4 -
        (8 * (r : ℝ) + 4) * μ * γ₀ / L ^ 2) =
    -(γ₀ * volume.real (ball (0 : Plane) δ) *
      (S_hs + μ * γ₀ * δ ^ 2 / (16 * (x_r 0) ^ 2) - σ_c - μ * γ₀ / 4 -
        (8 * (r : ℝ) + 4) * μ * γ₀ / L ^ 2)) by ring,
    show -γ₀ * volume.real (ball (0 : Plane) δ) *
      (‖halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) y‖ +
        μ * γ₀ * δ ^ 2 / (16 * (y 0) ^ 2) - σ_c - μ * γ₀ / 4 + 4 * (r : ℝ) * (μ * γ₀) / L) =
    -(γ₀ * volume.real (ball (0 : Plane) δ) *
      (‖halfSpaceStress μ γ δ (halfSpaceBandPlasticity r γ₀ δ) y‖ +
        μ * γ₀ * δ ^ 2 / (16 * (y 0) ^ 2) - σ_c - μ * γ₀ / 4 + 4 * (r : ℝ) * (μ * γ₀) / L)) by ring]

private lemma energyChange_band_one_endpoint_eq_zero {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {μ σ_c γ₀ γ δ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hγ_eq : γ = σ_c / μ +
      γ₀ * (antiPlaneJ0 (halfBoundedNeumann O hO hO₁) μ
          (ballPlasticIncrement ((3 * δ) • e₁) e₂ 1 δ) /
          (μ * volume.real (ball (0 : Plane) δ)) -
        ⟪neumannUpdateGrad O hO δ hδ e₂ (δ • e₁) ((3 * δ) • e₁), e₂⟫_ℝ))
    (h3δ : ((3 * δ) • e₁ : Plane) ∈ omegaDelta (halfBoundedOpen O) δ) :
    let Ω := halfBoundedOpen O
    let D := halfBoundedNeumann O hO hO₁
    let g := linearShearW1p Ω (isBounded_halfBoundedOpen hO) γ
    let I := antiPlaneIncrements Ω halfSpaceLattice γ₀ δ
    antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ 1)
      (ballPlasticIncrement ((3 * δ) • e₁) e₂ γ₀ δ) = 0 := by
  intro Ω D g I
  have h3_lat : ((3 * δ) • e₁ : Plane) ∈ (δ • halfSpaceLattice) ∩ omegaDelta Ω δ := by
    have h3eq : ((2 * ((1 : ℕ) : ℝ) + 1) * δ) • e₁ = (3 * δ) • e₁ := by
      congr 1; norm_num
    exact ⟨h3eq ▸ odd_smul_e₁_mem_smul_halfSpaceLattice δ 1, h3δ⟩
  rw [antiPlaneEnergyChange_boundedNeumannBand_eq hO hO₁ μ σ_c γ γ₀ hγ₀.le hδ 1 norm_e₂ h3_lat]
  have hstress1 : boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ 1 ((3 * δ) • e₁) =
      μ • (γ • e₂) + (γ₀ * μ) • neumannUpdateGrad O hO δ hδ e₂ (δ • e₁) ((3 * δ) • e₁) := by
    have h0 := boundedNeumannBandStressAt_succ hO μ γ γ₀ hδ 0 h3δ.1.2
    have hbase : boundedNeumannBandStressAt O hO μ γ γ₀ δ hδ 0 ((3 * δ) • e₁) = μ • (γ • e₂) := by
      rw [boundedNeumannBandStressAt_def, halfSpaceBandPlasticity_def, Finset.range_zero,
        Finset.sum_empty, halfSpaceStress_zero]; simp
    have hnot : ((3 * δ) • e₁ : Plane) ∉ ball (δ • e₁) δ := by
      rw [mem_ball, dist_eq_norm, show (3 * δ) • e₁ - δ • e₁ = (2 * δ) • e₁ by module,
        norm_smul, norm_e₁, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul] at h0
    rw [h0, hbase, indicator_of_notMem hnot, sub_zero]
  have hvol_ne : volume.real (ball (0 : Plane) δ) ≠ 0 := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_pos (measure_ball_pos volume 0 hδ).ne' measure_ball_lt_top.ne).ne'
  have he2_sq : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_e₂, one_pow]
  rw [hstress1, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, RCLike.conj_to_real, he2_sq, mul_one, hγ_eq]
  rw [← EReal.coe_zero]; congr 1
  field_simp [hμ.ne', hvol_ne]; ring

/-- Quantitative approximation of the boundary-initiation loading parameter
`\eqref{eq:stabilityinit2}` by `σ_c / μ + 25 γ₀ / 288`. -/
theorem loading_parameter_approx_boundedNeumann {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {μ σ_c γ₀ γ δ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ)
    (hδe₁ : (δ • e₁ : Plane) ∈ (O : Set Plane))
    (hγ_eq : γ = σ_c / μ +
      γ₀ * (antiPlaneJ0 (halfBoundedNeumann O hO hO₁) μ
          (ballPlasticIncrement ((3 * δ) • e₁) e₂ 1 δ) /
          (μ * volume.real (ball (0 : Plane) δ)) -
        ⟪neumannUpdateGrad O hO δ hδ e₂ (δ • e₁) ((3 * δ) • e₁), e₂⟫_ℝ))
    {d₁ d₃ : ℝ} (hd₁_pos : 0 < d₁) (hd₃_pos : 0 < d₃)
    (h3δ_mem : ((3 * δ) • e₁ : Plane) ∈ omegaDelta (halfBoundedOpen O) δ)
    (hd₁ : d₁ ≤ Metric.infDist (δ • e₁) (frontier (O : Set Plane)))
    (hd₃ : d₃ ≤ Metric.infDist ((3 * δ) • e₁) (frontier (O : Set Plane))) :
    |γ - (σ_c / μ + 25 * γ₀ / 288)| ≤ γ₀ * (δ ^ 2 / d₃ ^ 2 + 2 * δ ^ 2 / (d₃ * d₁)) := by
  have hvol_ne : volume.real (ball (0 : Plane) δ) ≠ 0 := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_pos (measure_ball_pos volume 0 hδ).ne' measure_ball_lt_top.ne).ne'
  have h3O : ((3 * δ) • e₁ : Plane) ∈ (O : Set Plane) := h3δ_mem.1.1
  have hR3O : reflX₁ ((3 * δ) • e₁) ∈ (O : Set Plane) := by rw [← hO₁]; simpa using h3O
  have hR1O : reflX₁ (δ • e₁) ∈ (O : Set Plane) := by rw [← hO₁]; simpa using hδe₁
  have hJ0_eq := antiPlaneJ0_halfBoundedNeumann_eq hO hO₁ μ hδ norm_e₂ h3δ_mem
  have hJ0_div : antiPlaneJ0 (halfBoundedNeumann O hO hO₁) μ
        (ballPlasticIncrement ((3 * δ) • e₁) e₂ 1 δ) / (μ * volume.real (ball (0 : Plane) δ)) =
      35 / 144 - (1 / 2 : ℝ) *
        (⟪dirichletCorrectorGrad O hO δ hδ e₂ ((3 * δ) • e₁) ((3 * δ) • e₁), e₂⟫_ℝ +
          ⟪dirichletCorrectorGrad O hO δ hδ e₂ (reflX₁ ((3 * δ) • e₁)) ((3 * δ) • e₁), e₂⟫_ℝ) := by
    rw [hJ0_eq, reflX₁_e₂, show (((3 * δ) • e₁ : Plane) 0) = 3 * δ by simp]
    field_simp [hμ.ne', hvol_ne, hδ.ne']; ring
  have he2_sq : ⟪e₂, e₂⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norm_e₂, one_pow]
  have hgrad_eq : ⟪neumannUpdateGrad O hO δ hδ e₂ (δ • e₁) ((3 * δ) • e₁), e₂⟫_ℝ =
      5 / 32 +
        (⟪dirichletCorrectorGrad O hO δ hδ e₂ (δ • e₁) ((3 * δ) • e₁), e₂⟫_ℝ +
          ⟪dirichletCorrectorGrad O hO δ hδ e₂ (reflX₁ (δ • e₁)) ((3 * δ) • e₁), e₂⟫_ℝ) := by
    rw [neumannUpdateGrad_def, halfSpaceGrad_def, reflX₁_e₂,
      show (3 * δ) • e₁ - δ • e₁ = (2 * δ) • e₁ by module,
      show (3 * δ) • e₁ - reflX₁ (δ • e₁) = (4 * δ) • e₁ by rw [map_smul, reflX₁_e₁]; module,
      eshelbyGrad_e₂_smul_e₁ hδ (by rw [abs_of_pos (by positivity)]; linarith),
      eshelbyGrad_e₂_smul_e₁ hδ (by rw [abs_of_pos (by positivity)]; linarith),
      inner_add_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, he2_sq, mul_one, mul_one]
    field_simp [hδ.ne']; ring
  have hc1 : |⟪dirichletCorrectorGrad O hO δ hδ e₂ ((3 * δ) • e₁) ((3 * δ) • e₁), e₂⟫_ℝ| ≤
      δ ^ 2 / d₃ ^ 2 := by
    have h := abs_inner_dirichletCorrectorGrad_le hO hδ h3O norm_e₂ norm_e₂ h3O
    rw [← sq] at h
    exact h.trans (div_le_div_of_nonneg_left (sq_nonneg δ) (sq_pos_of_pos hd₃_pos)
      (sq_le_sq' (by linarith) hd₃))
  have hc2 : |⟪dirichletCorrectorGrad O hO δ hδ e₂ (reflX₁ ((3 * δ) • e₁)) ((3 * δ) • e₁), e₂⟫_ℝ| ≤
      δ ^ 2 / d₃ ^ 2 := by
    have h := abs_inner_dirichletCorrectorGrad_le hO hδ hR3O norm_e₂ norm_e₂ h3O
    rw [infDist_frontier_comp_isometry reflX₁ hO₁ _, ← sq] at h
    exact h.trans (div_le_div_of_nonneg_left (sq_nonneg δ) (sq_pos_of_pos hd₃_pos)
      (sq_le_sq' (by linarith) hd₃))
  have hd_bd1 : |⟪dirichletCorrectorGrad O hO δ hδ e₂ (δ • e₁) ((3 * δ) • e₁), e₂⟫_ℝ| ≤
      δ ^ 2 / (d₃ * d₁) := by
    have h := abs_inner_dirichletCorrectorGrad_le hO hδ hδe₁ norm_e₂ norm_e₂ h3O
    exact h.trans (div_le_div_of_nonneg_left (sq_nonneg δ) (mul_pos hd₃_pos hd₁_pos)
      (mul_le_mul hd₃ hd₁ hd₁_pos.le (hd₃_pos.le.trans hd₃)))
  have hd_bd2 : |⟪dirichletCorrectorGrad O hO δ hδ e₂ (reflX₁ (δ • e₁)) ((3 * δ) • e₁), e₂⟫_ℝ| ≤
      δ ^ 2 / (d₃ * d₁) := by
    have h := abs_inner_dirichletCorrectorGrad_le hO hδ hR1O norm_e₂ norm_e₂ h3O
    rw [infDist_frontier_comp_isometry reflX₁ hO₁ _] at h
    exact h.trans (div_le_div_of_nonneg_left (sq_nonneg δ) (mul_pos hd₃_pos hd₁_pos)
      (mul_le_mul hd₃ hd₁ hd₁_pos.le (hd₃_pos.le.trans hd₃)))
  set c₁ := ⟪dirichletCorrectorGrad O hO δ hδ e₂ ((3 * δ) • e₁) ((3 * δ) • e₁), e₂⟫_ℝ
  set c₂ := ⟪dirichletCorrectorGrad O hO δ hδ e₂ (reflX₁ ((3 * δ) • e₁)) ((3 * δ) • e₁), e₂⟫_ℝ
  set e₁' := ⟪dirichletCorrectorGrad O hO δ hδ e₂ (δ • e₁) ((3 * δ) • e₁), e₂⟫_ℝ
  set e₂' := ⟪dirichletCorrectorGrad O hO δ hδ e₂ (reflX₁ (δ • e₁)) ((3 * δ) • e₁), e₂⟫_ℝ
  have hsub : γ - (σ_c / μ + 25 * γ₀ / 288) =
      γ₀ * (-((1 / 2 : ℝ) * (c₁ + c₂)) - (e₁' + e₂')) := by
    rw [hγ_eq, hJ0_div, hgrad_eq]; ring
  rw [hsub, abs_mul, abs_of_pos hγ₀]
  refine mul_le_mul_of_nonneg_left ?_ hγ₀.le
  have htri : |-((1 / 2 : ℝ) * (c₁ + c₂)) - (e₁' + e₂')| ≤
      (1 / 2 : ℝ) * (|c₁| + |c₂|) + (|e₁'| + |e₂'|) := by
    calc |-((1 / 2 : ℝ) * (c₁ + c₂)) - (e₁' + e₂')|
        ≤ |-((1 / 2 : ℝ) * (c₁ + c₂))| + |e₁' + e₂'| := abs_sub _ _
      _ = (1 / 2 : ℝ) * |c₁ + c₂| + |e₁' + e₂'| := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (|c₁| + |c₂|) + (|e₁'| + |e₂'|) := by
          linarith [abs_add_le c₁ c₂, abs_add_le e₁' e₂']
  calc |-((1 / 2 : ℝ) * (c₁ + c₂)) - (e₁' + e₂')|
      ≤ (1 / 2 : ℝ) * (|c₁| + |c₂|) + (|e₁'| + |e₂'|) := htri
    _ ≤ (1 / 2 : ℝ) * (δ ^ 2 / d₃ ^ 2 + δ ^ 2 / d₃ ^ 2) +
          (δ ^ 2 / (d₃ * d₁) + δ ^ 2 / (d₃ * d₁)) := by gcongr
    _ = δ ^ 2 / d₃ ^ 2 + 2 * δ ^ 2 / (d₃ * d₁) := by ring

private lemma energyChange_band_ge_two_endpoint_lt_zero {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    (hO₂ : reflX₂ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {μ σ_c γ₀ γ δ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hγ : γ₀ ≤ γ)
    (hδe₁ : (δ • e₁ : Plane) ∈ (O : Set Plane))
    (hγ_eq : γ = σ_c / μ +
      γ₀ * (antiPlaneJ0 (halfBoundedNeumann O hO hO₁) μ
          (ballPlasticIncrement ((3 * δ) • e₁) e₂ 1 δ) /
          (μ * volume.real (ball (0 : Plane) δ)) -
        ⟪neumannUpdateGrad O hO δ hδ e₂ (δ • e₁) ((3 * δ) • e₁), e₂⟫_ℝ))
    {r : ℕ} (hr : 2 ≤ r)
    (hrL : (r : ℝ) ≤
      boundedNeumannAlpha * (Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ)) :
    let Ω := halfBoundedOpen O
    let D := halfBoundedNeumann O hO hO₁
    let g := linearShearW1p Ω (isBounded_halfBoundedOpen hO) γ
    let I := antiPlaneIncrements Ω halfSpaceLattice γ₀ δ
    antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ r)
      (ballPlasticIncrement (((2 * (r : ℝ) + 1) * δ) • e₁) e₂ γ₀ δ) < 0 := by
  intro Ω D g I
  let L := Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ
  let x_r : Plane := ((2 * (r : ℝ) + 1) * δ) • e₁
  let S_hs := μ * (γ + (γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range (2 * r), (1 : ℝ) / ((j : ℝ) + 1) ^ 2)
  have hr1 : 1 ≤ r := by omega
  obtain ⟨hL64, _, _, _⟩ := margin_of_le_alpha_boundedNeumann hO hδ hδe₁ hr1 hrL
  have h1L : ((1 : ℕ) : ℝ) ≤
      boundedNeumannAlpha * (Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ) := by
    rw [Nat.cast_one]
    exact le_trans (by exact_mod_cast hr1 : (1 : ℝ) ≤ r) hrL
  obtain ⟨_, _, h3δ_mem, h3δ_dist⟩ :=
    margin_of_le_alpha_boundedNeumann hO hδ hδe₁ le_rfl h1L
  have h3eq : ((2 * ((1 : ℕ) : ℝ) + 1) * δ) • e₁ = (3 * δ) • e₁ := by congr 1; norm_num
  rw [h3eq] at h3δ_mem h3δ_dist
  have hL_pos : 0 < L := by linarith
  have hvol_pos : 0 < volume.real (ball (0 : Plane) δ) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 hδ).ne' measure_ball_lt_top.ne
  have hd₁_eq : L * δ = Metric.infDist (δ • e₁) (frontier (O : Set Plane)) :=
    div_mul_cancel₀ _ hδ.ne'
  have hγ_approx := loading_parameter_approx_boundedNeumann hO hO₁ hμ hγ₀ hδ hδe₁ hγ_eq
    (by positivity : 0 < L * δ) (by positivity : 0 < (L / 2) * δ) h3δ_mem hd₁_eq.le h3δ_dist
  have hγ_err : δ ^ 2 / ((L / 2) * δ) ^ 2 + 2 * δ ^ 2 / ((L / 2) * δ * (L * δ)) = 8 / L ^ 2 := by
    field_simp [hδ.ne', hL_pos.ne']; ring
  rw [hγ_err] at hγ_approx
  have hγ_lb : σ_c / μ + 25 * γ₀ / 288 - 8 * γ₀ / L ^ 2 ≤ γ := by
    have h := (abs_le.mp hγ_approx).1; linarith [show γ₀ * (8 / L ^ 2) = 8 * γ₀ / L ^ 2 by ring]
  have hμγ_lb : σ_c + (25 / 288 : ℝ) * (μ * γ₀) - 8 * (μ * γ₀) / L ^ 2 ≤ μ * γ := by
    have h := mul_le_mul_of_nonneg_left hγ_lb hμ.le
    rw [mul_sub, mul_add, mul_div_cancel₀ _ hμ.ne'] at h
    linarith [show μ * (25 * γ₀ / 288) = (25 / 288 : ℝ) * (μ * γ₀) by ring,
      show μ * (8 * γ₀ / L ^ 2) = 8 * (μ * γ₀) / L ^ 2 by ring]
  have hsum_ge : (205 / 144 : ℝ) ≤ ∑ j ∈ Finset.range (2 * r), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
    have hsub : Finset.range 4 ⊆ Finset.range (2 * r) := Finset.range_mono (by omega)
    calc (205 / 144 : ℝ)
        = ∑ j ∈ Finset.range 4, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
          simp [Finset.sum_range_succ]; norm_num
      _ ≤ ∑ j ∈ Finset.range (2 * r), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hShs_lb : σ_c + (1 / 4 + 17 / 1152 : ℝ) * (μ * γ₀) - 8 * (μ * γ₀) / L ^ 2 ≤ S_hs := by
    have h1 : (205 / 1152 : ℝ) * (μ * γ₀) ≤
        μ * ((γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range (2 * r), (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
      calc (205 / 1152 : ℝ) * (μ * γ₀)
          = μ * ((γ₀ / 8 : ℝ) * (205 / 144)) := by ring
        _ ≤ μ * ((γ₀ / 8 : ℝ) * ∑ j ∈ Finset.range (2 * r), (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
            gcongr
    dsimp only [S_hs]; rw [mul_add]; linarith
  have hα_le : boundedNeumannAlpha ≤ 1 / 64 := min_le_left _ _
  have hr_le : (r : ℝ) ≤ L / 64 :=
    hrL.trans (mul_le_mul_of_nonneg_right hα_le hL_pos.le) |>.trans_eq (by ring)
  have herr_small : (8 * (r : ℝ) + 12) / L ^ 2 < 17 / 1152 := by
    have hnum : 8 * (r : ℝ) + 12 ≤ L / 8 + 12 := by linarith
    calc (8 * (r : ℝ) + 12) / L ^ 2
        ≤ (L / 8 + 12) / L ^ 2 := by gcongr
      _ = 1 / (8 * L) + 12 / L ^ 2 := by field_simp [hL_pos.ne']
      _ ≤ 1 / (8 * 64) + 12 / 64 ^ 2 := by gcongr
      _ < 17 / 1152 := by norm_num
  have hbd_nn : 0 ≤ μ * γ₀ * δ ^ 2 / (16 * (x_r 0) ^ 2) := by positivity
  have hbr_pos : 0 < S_hs + μ * γ₀ * δ ^ 2 / (16 * (x_r 0) ^ 2) - σ_c - μ * γ₀ / 4 -
      (8 * (r : ℝ) + 4) * μ * γ₀ / L ^ 2 := by
    have hmul := mul_lt_mul_of_pos_right herr_small (mul_pos hμ hγ₀)
    have heq : (8 * (r : ℝ) + 12) / L ^ 2 * (μ * γ₀) =
        8 * (μ * γ₀) / L ^ 2 + (8 * (r : ℝ) + 4) * μ * γ₀ / L ^ 2 := by ring
    linarith
  have hend_ub :=
    (endpoint_energy_estimates (σ_c := σ_c) hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ hr1 hrL).2
  refine lt_of_le_of_lt hend_ub ?_
  rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
  have hneg : -γ₀ * volume.real (ball (0 : Plane) δ) < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hγ₀) hvol_pos
  exact mul_neg_of_neg_of_pos hneg hbr_pos

/-- At band length `r = 1`, the incremental energy minimizers are exactly
`{0, γ₀ e₂ 1_{B_δ(3 δ e₁)}}`. -/
theorem argmin_boundedNeumannBand_eq_one {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    (hO₂ : reflX₂ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {μ σ_c γ₀ γ δ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hγ : γ₀ ≤ γ)
    (hδe₁ : (δ • e₁ : Plane) ∈ (O : Set Plane))
    (hγ_eq : γ = σ_c / μ +
      γ₀ * (antiPlaneJ0 (halfBoundedNeumann O hO hO₁) μ
          (ballPlasticIncrement ((3 * δ) • e₁) e₂ 1 δ) /
          (μ * volume.real (ball (0 : Plane) δ)) -
        ⟪neumannUpdateGrad O hO δ hδ e₂ (δ • e₁) ((3 * δ) • e₁), e₂⟫_ℝ))
    (h1L : ((1 : ℕ) : ℝ) ≤
      boundedNeumannAlpha * (Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ)) :
    let Ω := halfBoundedOpen O
    let D := halfBoundedNeumann O hO hO₁
    let g := linearShearW1p Ω (isBounded_halfBoundedOpen hO) γ
    let I := antiPlaneIncrements Ω halfSpaceLattice γ₀ δ
    antiPlaneArgmin (antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ 1)) =
      {0, ballPlasticIncrement ((3 * δ) • e₁) e₂ γ₀ δ} := by
  intro Ω D g I
  have h0I : (0 : AntiPlanePlasticity Ω) ∈ I :=
    zero_mem_antiPlaneIncrements Ω halfSpaceLattice γ₀ δ
  obtain ⟨_, _, h3δ_mem, _⟩ := margin_of_le_alpha_boundedNeumann hO hδ hδe₁ le_rfl h1L
  have h3eq : ((2 * ((1 : ℕ) : ℝ) + 1) * δ) • e₁ = (3 * δ) • e₁ := by congr 1; norm_num
  rw [h3eq] at h3δ_mem
  have hF3_zero := energyChange_band_one_endpoint_eq_zero hO hO₁ hμ hγ₀ hδ hγ_eq h3δ_mem
  have hdir := (endpoint_energy_estimates (σ_c := σ_c) hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ le_rfl h1L).1
  rw [h3eq] at hdir
  have hF_le_all : ∀ q' : AntiPlanePlasticity Ω,
      0 ≤ antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ 1) q' := by
    intro q'
    by_cases hq' : q' ∈ I
    · rcases (mem_antiPlaneIncrements_iff.mp hq') with rfl | ⟨ν, hν, y, hy, rfl⟩
      · rw [antiPlaneEnergyChange_zero μ σ_c g h0I]
      · have hν' : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hν
        by_cases hy3 : y = (3 * δ) • e₁
        · subst hy3; rw [← hF3_zero]; exact (hdir ν hν').1
        · rw [← hF3_zero]
          have hgt := off_endpoint_strict_gt (σ_c := σ_c) hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ le_rfl h1L
            hν' hy (h3eq.symm ▸ hy3)
          rw [h3eq] at hgt; exact hgt.le
    · rw [antiPlaneEnergyChange_of_notMem μ σ_c g hq']; exact le_top
  ext q
  simp only [mem_antiPlaneArgmin_energyChange_iff μ σ_c g h0I, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hmin
    have hq_le0 : antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ 1) q ≤ 0 := by
      simpa only [antiPlaneEnergyChange_zero μ σ_c g h0I] using hmin 0
    have hqI : q ∈ I := by
      by_contra hnot
      rw [antiPlaneEnergyChange_of_notMem μ σ_c g hnot] at hq_le0
      exact absurd (le_antisymm le_top hq_le0) EReal.zero_ne_top
    rcases mem_antiPlaneIncrements_iff.mp hqI with rfl | ⟨ν, hν, y, hy, rfl⟩
    · exact Or.inl rfl
    · have hν' : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hν
      by_cases hy3 : y = (3 * δ) • e₁
      · subst hy3
        by_cases hν2 : ν = e₂
        · subst hν2; exact Or.inr rfl
        · exfalso
          have hlt := (hdir ν hν').2 hν2
          rw [hF3_zero] at hlt; exact not_le_of_gt hlt hq_le0
      · exfalso
        have hlt := off_endpoint_strict_gt (σ_c := σ_c) hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ le_rfl h1L
          hν' hy (h3eq.symm ▸ hy3)
        rw [h3eq] at hlt
        change antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ 1)
          (ballPlasticIncrement ((3 * δ) • e₁) e₂ γ₀ δ) < _ at hlt
        rw [hF3_zero] at hlt; exact not_le_of_gt hlt hq_le0
  · rintro (rfl | rfl) q'
    · rw [antiPlaneEnergyChange_zero μ σ_c g h0I]; exact hF_le_all q'
    · rw [hF3_zero]; exact hF_le_all q'

/-- For `2 ≤ r ≤ boundedNeumannAlpha * L`, the unique incremental energy minimizer is the right
endpoint increment `γ₀ e₂ 1_{B_δ((2r + 1) δ e₁)}`. -/
theorem argmin_boundedNeumannBand_eq_ge_two {O : Opens Plane}
    (hO : Bornology.IsBounded (O : Set Plane))
    (hO₁ : reflX₁ ⁻¹' (O : Set Plane) = (O : Set Plane))
    (hO₂ : reflX₂ ⁻¹' (O : Set Plane) = (O : Set Plane))
    {μ σ_c γ₀ γ δ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) (hδ : 0 < δ) (hγ : γ₀ ≤ γ)
    (hδe₁ : (δ • e₁ : Plane) ∈ (O : Set Plane))
    (hγ_eq : γ = σ_c / μ +
      γ₀ * (antiPlaneJ0 (halfBoundedNeumann O hO hO₁) μ
          (ballPlasticIncrement ((3 * δ) • e₁) e₂ 1 δ) /
          (μ * volume.real (ball (0 : Plane) δ)) -
        ⟪neumannUpdateGrad O hO δ hδ e₂ (δ • e₁) ((3 * δ) • e₁), e₂⟫_ℝ))
    {r : ℕ} (hr : 2 ≤ r)
    (hrL : (r : ℝ) ≤
      boundedNeumannAlpha * (Metric.infDist (δ • e₁) (frontier (O : Set Plane)) / δ)) :
    let Ω := halfBoundedOpen O
    let D := halfBoundedNeumann O hO hO₁
    let g := linearShearW1p Ω (isBounded_halfBoundedOpen hO) γ
    let I := antiPlaneIncrements Ω halfSpaceLattice γ₀ δ
    antiPlaneArgmin (antiPlaneEnergyChange D μ σ_c g I (boundedNeumannBand O γ₀ δ r)) =
      {ballPlasticIncrement (((2 * (r : ℝ) + 1) * δ) • e₁) e₂ γ₀ δ} := by
  intro Ω D g I
  let x_r : Plane := ((2 * (r : ℝ) + 1) * δ) • e₁
  have h0I : (0 : AntiPlanePlasticity Ω) ∈ I :=
    zero_mem_antiPlaneIncrements Ω halfSpaceLattice γ₀ δ
  have hr1 : 1 ≤ r := by omega
  have hF_neg :=
    energyChange_band_ge_two_endpoint_lt_zero hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ hγ_eq hr hrL
  have hdir := (endpoint_energy_estimates (σ_c := σ_c) hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ hr1 hrL).1
  ext q
  simp only [mem_antiPlaneArgmin_energyChange_iff μ σ_c g h0I, mem_singleton_iff]
  constructor
  · intro hmin
    have hq_le := hmin (ballPlasticIncrement x_r e₂ γ₀ δ)
    have hqI : q ∈ I := by
      by_contra hnot
      rw [antiPlaneEnergyChange_of_notMem μ σ_c g hnot] at hq_le
      exact absurd (lt_of_le_of_lt hq_le hF_neg) (not_lt.mpr le_top)
    rcases mem_antiPlaneIncrements_iff.mp hqI with rfl | ⟨ν, hν, y, hy, rfl⟩
    · rw [antiPlaneEnergyChange_zero μ σ_c g h0I] at hq_le
      exact absurd hq_le (not_le_of_gt hF_neg)
    · have hν' : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hν
      by_cases hyr : y = x_r
      · subst hyr
        by_cases hν2 : ν = e₂
        · subst hν2; rfl
        · exact absurd hq_le (not_le_of_gt ((hdir ν hν').2 hν2))
      · exact absurd hq_le
          (not_le_of_gt (off_endpoint_strict_gt hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ hr1 hrL hν' hy hyr))
  · rintro rfl q'
    by_cases hq' : q' ∈ I
    · rcases mem_antiPlaneIncrements_iff.mp hq' with rfl | ⟨ν, hν, y, hy, rfl⟩
      · rw [antiPlaneEnergyChange_zero μ σ_c g h0I]; exact hF_neg.le
      · have hν' : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hν
        by_cases hyr : y = x_r
        · subst hyr; exact (hdir ν hν').1
        · exact (off_endpoint_strict_gt hO hO₁ hO₂ hμ hγ₀ hδ hγ hδe₁ hr1 hrL hν' hy hyr).le
    · rw [antiPlaneEnergyChange_of_notMem μ σ_c g hq']; exact le_top

end EstimatesAndArgmin

end Papers.arxiv_2609_37584.BoundedDomains

end
