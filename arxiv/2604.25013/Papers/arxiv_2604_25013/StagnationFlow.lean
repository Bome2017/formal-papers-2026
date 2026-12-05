module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Moreno-Insertis, E. R. Priest, D.
   Nóbrega-Siverio, "The Singular Behaviour of Ambipolar Diffusion Revealed by 1D Cartesian
   Solutions", arXiv:2604.25013 (v1), https://arxiv.org/abs/2604.25013v1, DOI:
   https://doi.org/10.1051/0004-6361/202659489. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.PDE.IncompressibleVorticity.Basic
public import PaperLib.Analysis.SpecialFunctions.Dawson
public import Papers.arxiv_2604_25013.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Steady Stagnation-Point Flow with Ambipolar and Ohmic Diffusion

Formalization of the steady stagnation-point current-sheet model in Section 2.2 of
`arXiv:2604.25013v1` (`ambipolar_diffusion_accepted.tex`, lines 553--723), proved under standard
Lean axioms (reusing `TauCeti.PDE.crossProduct3D` from
`PaperLib.Analysis.IncompressibleVorticity.Basic` and `Real.dawson` from
`PaperLib.Analysis.SpecialFunctions.Dawson`).

## Main declarations

- `Papers.arxiv_2604_25013.stagnationVelocity`,
  `Papers.arxiv_2604_25013.spatialDiv_stagnationVelocity`: incompressible 2D stagnation flow.
- `Papers.arxiv_2604_25013.IsStagnationODE`,
  `Papers.arxiv_2604_25013.crossProduct3D_stagnationVelocity_planarField3D`,
  `Papers.arxiv_2604_25013.steadyOhmsLaw_3D_iff_1D`,
  `Papers.arxiv_2604_25013.stagnation_uniform_flux_transfer`: 3D-to-1D steady Ohm's law
  equivalence and uniform flux transfer rate.
- `Papers.arxiv_2604_25013.stagnationDimlessField`,
  `Papers.arxiv_2604_25013.IsStagnationDimlessODE`,
  `Papers.arxiv_2604_25013.isStagnationODE_iff_isStagnationDimlessODE`: dimensionless reduction.
- `Papers.arxiv_2604_25013.stagnationIdeal`, `Papers.arxiv_2604_25013.stagnationAmbipolar`,
  `Papers.arxiv_2604_25013.stagnationOhmic`, `Papers.arxiv_2604_25013.stagnationLengthLa`,
  `Papers.arxiv_2604_25013.stagnationLengthLd`: asymptotic regimes, crossover scales, and
  separation-of-scales ordering criteria.
- `Papers.arxiv_2604_25013.stagnationDimless_pos_of_zero`,
  `Papers.arxiv_2604_25013.stagnationDimless_above_hyperbola_of_le`,
  `Papers.arxiv_2604_25013.stagnationDimless_hyperbola_crossing`,
  `Papers.arxiv_2604_25013.not_forall_lt_inv_of_isStagnationDimlessODE`,
  `Papers.arxiv_2604_25013.dawsonField`,
  `Papers.arxiv_2604_25013.dawsonField_eq_exp_integral`,
  `Papers.arxiv_2604_25013.exists_stagnationDimlessSolution`: global positivity on `(0, ∞)`,
  unique peak crossing of the ideal hyperbola `1 / x̃`, trapping above `1 / x̃` past the peak, and
  purely Ohmic (`r_a = 0`) Dawson witness.

## Source correspondence

- `ambipolar_diffusion_accepted.tex`, Section 2.2 (`sec:stagnation-point`, `arXiv:2604.25013v1`):
  Eqs. (20)--(29) and Fig. 3.

## Formalization Notes

None in Section 2.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_25013

open Real Filter Set
open IncompressibleNavierStokes EuclideanSpace
open scoped Topology

/-! ### Stagnation-point velocity and 3D-to-1D steady Ohm's law -/

/-- Planar stagnation-point velocity field `p ↦ (-v₀ * p₀ / L₀, v₀ * p₁ / L₀, 0)`. -/
def stagnationVelocity (v₀ L₀ : ℝ) (p : Vec3) : Vec3 :=
  WithLp.toLp 2 ![-v₀ * p 0 / L₀, v₀ * p 1 / L₀, 0]

/-- Definitional unfolding of `stagnationVelocity`. -/
theorem stagnationVelocity_def (v₀ L₀ : ℝ) (p : Vec3) :
    stagnationVelocity v₀ L₀ p = WithLp.toLp 2 ![-v₀ * p 0 / L₀, v₀ * p 1 / L₀, 0] := by rfl

/-- Zeroth coordinate of `stagnationVelocity`. -/
@[simp]
theorem stagnationVelocity_apply_zero (v₀ L₀ : ℝ) (p : Vec3) :
    stagnationVelocity v₀ L₀ p 0 = -v₀ * p 0 / L₀ := by rfl

/-- First coordinate of `stagnationVelocity`. -/
@[simp]
theorem stagnationVelocity_apply_one (v₀ L₀ : ℝ) (p : Vec3) :
    stagnationVelocity v₀ L₀ p 1 = v₀ * p 1 / L₀ := by rfl

/-- Second coordinate of `stagnationVelocity`. -/
@[simp]
theorem stagnationVelocity_apply_two (v₀ L₀ : ℝ) (p : Vec3) :
    stagnationVelocity v₀ L₀ p 2 = 0 := by rfl

/-- The stagnation-point velocity field is everywhere divergence-free. -/
theorem spatialDiv_stagnationVelocity (v₀ L₀ : ℝ) (p : Vec3) :
    spatialDiv (stagnationVelocity v₀ L₀) p = 0 := by
  rw [spatialDiv_apply, Fin.sum_univ_three]
  have h0 : HasFDerivAt (fun y : Vec3 ↦ stagnationVelocity v₀ L₀ y 0)
      ((-v₀ / L₀) • (proj 0 : Vec3 →L[ℝ] ℝ)) p := by
    have hfun : (fun y : Vec3 ↦ stagnationVelocity v₀ L₀ y 0) =
        fun y ↦ (-v₀ / L₀) * y 0 := by
      ext y; simp [div_eq_mul_inv]; ring
    rw [hfun]
    exact (proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul (-v₀ / L₀)
  have h1 : HasFDerivAt (fun y : Vec3 ↦ stagnationVelocity v₀ L₀ y 1)
      ((v₀ / L₀) • (proj 1 : Vec3 →L[ℝ] ℝ)) p := by
    have hfun : (fun y : Vec3 ↦ stagnationVelocity v₀ L₀ y 1) =
        fun y ↦ (v₀ / L₀) * y 1 := by
      ext y; simp [div_eq_mul_inv]; ring
    rw [hfun]
    exact (proj 1 : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul (v₀ / L₀)
  have h2 : (fun y : Vec3 ↦ stagnationVelocity v₀ L₀ y 2) = fun _ ↦ (0 : ℝ) :=
    funext fun _ ↦ rfl
  rw [h0.fderiv, h1.fderiv, h2]
  simp; ring

/-- Pointwise steady 1D stagnation-point Ohm's law ODE on a set `S : Set ℝ`. -/
def IsStagnationODE (E v₀ L₀ η χ_a : ℝ) (B : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∃ bx, HasDerivAt B bx x ∧ E - (v₀ * x / L₀) * B x = (η + χ_a * B x ^ 2) * bx

/-- Characterization of `IsStagnationODE`. -/
theorem isStagnationODE_iff (E v₀ L₀ η χ_a : ℝ) (B : ℝ → ℝ) (S : Set ℝ) :
    IsStagnationODE E v₀ L₀ η χ_a B S ↔
      ∀ x ∈ S, ∃ bx, HasDerivAt B bx x ∧ E - (v₀ * x / L₀) * B x = (η + χ_a * B x ^ 2) * bx := by
  exact Iff.rfl

/-- Cross product `v × B` of the stagnation velocity and a 1D planar magnetic field. -/
theorem crossProduct3D_stagnationVelocity_planarField3D (v₀ L₀ : ℝ) (B : ℝ → ℝ) (p : Vec3) :
    PaperLib.PDE.crossProduct3D (stagnationVelocity v₀ L₀ p) (planarField3D B p) =
      WithLp.toLp 2 ![0, 0, -(v₀ * p 0 / L₀) * B (p 0)] := by
  rw [PaperLib.PDE.crossProduct3D_def]
  ext m
  fin_cases m
  · simp [crossProduct]
  · simp [crossProduct]
  · simp [crossProduct, neg_div]

private lemma norm_sq_planarField3D (B : ℝ → ℝ) (p : Vec3) :
    ‖planarField3D B p‖ ^ 2 = B (p 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [planarField3D_apply_zero, planarField3D_apply_one, planarField3D_apply_two]

/-- Equivalence between the 3D steady Ohm's law for `Evec = (0, 0, E)`, `v = stagnationVelocity`,
and `Bvec = planarField3D B` and the scalar 1D stagnation-point ODE at `p`. -/
theorem steadyOhmsLaw_3D_iff_1D (E v₀ L₀ η χ_a : ℝ) {B : ℝ → ℝ} {p : Vec3}
    (hB : DifferentiableAt ℝ B (p 0)) :
    WithLp.toLp 2 ![0, 0, E] +
        PaperLib.PDE.crossProduct3D (stagnationVelocity v₀ L₀ p) (planarField3D B p) =
        η • vecCurl (planarField3D B) p +
          (χ_a * ‖planarField3D B p‖ ^ 2) • vecCurl (planarField3D B) p ↔
      E - (v₀ * p 0 / L₀) * B (p 0) = (η + χ_a * B (p 0) ^ 2) * deriv B (p 0) := by
  rw [crossProduct3D_stagnationVelocity_planarField3D, vecCurl_planarField3D hB,
    norm_sq_planarField3D]
  constructor
  · intro h
    have h2 := congrArg (fun v : Vec3 ↦ v 2) h
    simpa [sub_eq_add_neg, add_mul] using h2
  · intro h
    ext m
    fin_cases m
    · simp
    · simp
    · simpa [sub_eq_add_neg, add_mul] using h

/-- Uniform total flux transfer rate `(-v₀ x / L₀) B(x) + F_d(x) = -E` along solutions of the
steady stagnation-point ODE. -/
theorem stagnation_uniform_flux_transfer {E v₀ L₀ η χ_a : ℝ} {B : ℝ → ℝ} {S : Set ℝ}
    (h : IsStagnationODE E v₀ L₀ η χ_a B S) {x : ℝ} (hx : x ∈ S) :
    (-v₀ * x / L₀) * B x + stationaryFlux η χ_a B x = -E := by
  rcases (isStagnationODE_iff E v₀ L₀ η χ_a B S).mp h x hx with ⟨bx, hBx, heq⟩
  rw [stationaryFlux_def, hBx.deriv]
  have hmul : (-v₀ * x / L₀) * B x = -(v₀ * x / L₀ * B x) := by ring
  linarith

/-! ### Dimensionless reduction -/

/-- Dimensionless magnetic field `B̃(x̃) = B(L₀ x̃) (v₀ / E)` in the stagnation-point problem. -/
def stagnationDimlessField (E v₀ L₀ : ℝ) (B : ℝ → ℝ) (xt : ℝ) : ℝ :=
  B (L₀ * xt) * (v₀ / E)

/-- Definitional unfolding of `stagnationDimlessField`. -/
theorem stagnationDimlessField_def (E v₀ L₀ : ℝ) (B : ℝ → ℝ) (xt : ℝ) :
    stagnationDimlessField E v₀ L₀ B xt = B (L₀ * xt) * (v₀ / E) := by rfl

/-- Evaluation of `stagnationDimlessField`. -/
@[simp]
theorem stagnationDimlessField_apply (E v₀ L₀ : ℝ) (B : ℝ → ℝ) (xt : ℝ) :
    stagnationDimlessField E v₀ L₀ B xt = B (L₀ * xt) * (v₀ / E) := by rfl

/-- Pointwise dimensionless steady stagnation-point ODE `1 - x̃ B̃ = (r_d + r_a B̃²) B̃'`. -/
def IsStagnationDimlessODE (r_d r_a : ℝ) (Bt : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ xt ∈ S, ∃ bt', HasDerivAt Bt bt' xt ∧ 1 - xt * Bt xt = (r_d + r_a * Bt xt ^ 2) * bt'

/-- Characterization of `IsStagnationDimlessODE`. -/
theorem isStagnationDimlessODE_iff (r_d r_a : ℝ) (Bt : ℝ → ℝ) (S : Set ℝ) :
    IsStagnationDimlessODE r_d r_a Bt S ↔
      ∀ xt ∈ S, ∃ bt', HasDerivAt Bt bt' xt ∧ 1 - xt * Bt xt = (r_d + r_a * Bt xt ^ 2) * bt' := by
  exact Iff.rfl

private lemma ratio_tau0_taud {L₀ v₀ η : ℝ} (hL : L₀ ≠ 0) (hv : v₀ ≠ 0) :
    advectiveTimescale L₀ v₀ / ohmicTimescale L₀ η = η / (v₀ * L₀) := by
  rw [advectiveTimescale_def, ohmicTimescale_def]
  by_cases hη : η = 0
  · simp [hη]
  · field_simp [hL, hv, hη]

private lemma ratio_tau0_taua {E v₀ L₀ χ_a : ℝ} (hE : E ≠ 0) (hv : v₀ ≠ 0) (hL : L₀ ≠ 0) :
    advectiveTimescale L₀ v₀ / ambipolarTimescale L₀ χ_a (E / v₀) =
      χ_a * E ^ 2 / (v₀ ^ 3 * L₀) := by
  rw [advectiveTimescale_def, ambipolarTimescale_def]
  by_cases hχ : χ_a = 0
  · simp [hχ]
  · field_simp [hE, hv, hL, hχ]

/-- Equivalence between the dimensional steady stagnation-point ODE on `(0, ∞)` and its
dimensionless form with timescale ratios `τ₀ / τ_d` and `τ₀ / τ_a`. -/
theorem isStagnationODE_iff_isStagnationDimlessODE {E v₀ L₀ η χ_a : ℝ} {B : ℝ → ℝ}
    (hE : 0 < E) (hv : 0 < v₀) (hL : 0 < L₀) :
    IsStagnationODE E v₀ L₀ η χ_a B (Ioi 0) ↔
      IsStagnationDimlessODE (advectiveTimescale L₀ v₀ / ohmicTimescale L₀ η)
        (advectiveTimescale L₀ v₀ / ambipolarTimescale L₀ χ_a (E / v₀))
        (stagnationDimlessField E v₀ L₀ B) (Ioi 0) := by
  rw [isStagnationODE_iff, isStagnationDimlessODE_iff,
    ratio_tau0_taud hL.ne' hv.ne', ratio_tau0_taua hE.ne' hv.ne' hL.ne']
  constructor
  · intro h xt hxt
    have hx : L₀ * xt ∈ Ioi 0 := mul_pos hL hxt
    rcases h (L₀ * xt) hx with ⟨bx, hBx, heq⟩
    refine ⟨bx * L₀ * (v₀ / E), ?_, ?_⟩
    · have hlin : HasDerivAt (fun y ↦ L₀ * y) L₀ xt := by
        simpa using (hasDerivAt_id xt).const_mul L₀
      have hcomp := (hBx.comp xt hlin).mul_const (v₀ / E)
      refine (hcomp.congr_deriv (by simp)).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun _ ↦ rfl
    · simp only [stagnationDimlessField_apply]
      have h1 : 1 - xt * (B (L₀ * xt) * (v₀ / E)) =
          (E - (v₀ * (L₀ * xt) / L₀) * B (L₀ * xt)) / E := by
        field_simp [hE.ne', hL.ne']
      have h2 : (η / (v₀ * L₀) + χ_a * E ^ 2 / (v₀ ^ 3 * L₀) * (B (L₀ * xt) * (v₀ / E)) ^ 2) *
          (bx * L₀ * (v₀ / E)) = (η + χ_a * B (L₀ * xt) ^ 2) * bx / E := by
        field_simp [hE.ne', hv.ne', hL.ne']
      rw [h1, h2, heq]
  · intro h x hx
    have hxt : x / L₀ ∈ Ioi 0 := div_pos hx hL
    rcases h (x / L₀) hxt with ⟨bt', hBt, heq⟩
    refine ⟨bt' / L₀ * (E / v₀), ?_, ?_⟩
    · have hlin : HasDerivAt (fun y ↦ y / L₀) (1 / L₀) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const L₀⁻¹
      have hcomp := (hBt.comp x hlin).mul_const (E / v₀)
      refine (hcomp.congr_deriv (by simp [div_eq_mul_inv])).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun y ↦ by
        simp only [Function.comp_apply, stagnationDimlessField_apply]
        field_simp [hL.ne', hv.ne', hE.ne']
    · have hBt_eq : stagnationDimlessField E v₀ L₀ B (x / L₀) = B x * (v₀ / E) := by
        simp only [stagnationDimlessField_apply]
        rw [mul_div_cancel₀ _ hL.ne']
      rw [hBt_eq] at heq
      have heqE := congrArg (fun z ↦ E * z) heq
      have hl : E * (1 - (x / L₀) * (B x * (v₀ / E))) = E - (v₀ * x / L₀) * B x := by
        field_simp [hE.ne', hL.ne']
      have hr : E * ((η / (v₀ * L₀) + χ_a * E ^ 2 / (v₀ ^ 3 * L₀) * (B x * (v₀ / E)) ^ 2) * bt') =
          (η + χ_a * B x ^ 2) * (bt' / L₀ * (E / v₀)) := by
        field_simp [hE.ne', hv.ne', hL.ne']
      linarith

/-! ### Three asymptotic regimes and transition scales -/

/-- Outer ideal-MHD asymptotic profile `B₀ (L₀ / x)`. -/
def stagnationIdeal (B₀ L₀ x : ℝ) : ℝ := B₀ * (L₀ / x)

/-- Definitional unfolding of `stagnationIdeal`. -/
theorem stagnationIdeal_def (B₀ L₀ x : ℝ) :
    stagnationIdeal B₀ L₀ x = B₀ * (L₀ / x) := by rfl

/-- Equivalence between `stagnationIdeal (E / v₀)` and `E L₀ / (v₀ x)`. -/
theorem stagnationIdeal_eq_advective (E v₀ L₀ x : ℝ) :
    stagnationIdeal (E / v₀) L₀ x = E * L₀ / (v₀ * x) := by
  rw [stagnationIdeal_def]; ring

/-- The ideal profile solves `E - (v₀ x / L₀) B(x) = 0` for `x ≠ 0`. -/
theorem stagnationIdeal_solves {E v₀ L₀ x : ℝ} (hv : v₀ ≠ 0) (hL : L₀ ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (stagnationIdeal (E / v₀) L₀) (-(E * L₀ / (v₀ * x ^ 2))) x ∧
      E - (v₀ * x / L₀) * stagnationIdeal (E / v₀) L₀ x = 0 := by
  constructor
  · have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
    refine ((hinv.const_mul ((E / v₀) * L₀)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · field_simp [hv, hx]
    · exact Eventually.of_forall fun y ↦ by
        rw [stagnationIdeal_def]; simp [div_eq_mul_inv]; ring
  · rw [stagnationIdeal_def]
    field_simp [hv, hL, hx]
    ring

/-- Intermediate ambipolar-dominated asymptotic profile `B₀ (3 (τ_a / τ₀) (x / L₀))^(1/3)`. -/
def stagnationAmbipolar (B₀ L₀ τ_a τ₀ x : ℝ) : ℝ :=
  B₀ * (3 * (τ_a / τ₀) * (x / L₀)) ^ (1 / 3 : ℝ)

/-- Definitional unfolding of `stagnationAmbipolar`. -/
theorem stagnationAmbipolar_def (B₀ L₀ τ_a τ₀ x : ℝ) :
    stagnationAmbipolar B₀ L₀ τ_a τ₀ x = B₀ * (3 * (τ_a / τ₀) * (x / L₀)) ^ (1 / 3 : ℝ) := by
  rfl

/-- Parameter identity for `stagnationAmbipolar` in terms of `E`, `v₀`, `χ_a`. -/
theorem stagnationAmbipolar_eq {E v₀ L₀ χ_a x : ℝ}
    (hv : v₀ ≠ 0) (hL : L₀ ≠ 0) (hχ : χ_a ≠ 0) (hE : E ≠ 0) :
    stagnationAmbipolar (E / v₀) L₀ (ambipolarTimescale L₀ χ_a (E / v₀))
        (advectiveTimescale L₀ v₀) x =
      (E / v₀) * (3 * E * x / (χ_a * (E / v₀) ^ 3)) ^ (1 / 3 : ℝ) := by
  rw [stagnationAmbipolar_def, ambipolarTimescale_def, advectiveTimescale_def]
  congr 2
  field_simp [hv, hL, hχ, hE]

/-- On `x > 0`, the ambipolar asymptotic profile solves `χ_a B(x)² B'(x) = E`. -/
theorem stagnationAmbipolar_solves {E v₀ L₀ χ_a x : ℝ}
    (hE : 0 < E) (hv : 0 < v₀) (hL : 0 < L₀) (hχ : 0 < χ_a) (hx : 0 < x) :
    ∃ bx,
      HasDerivAt
        (stagnationAmbipolar (E / v₀) L₀ (ambipolarTimescale L₀ χ_a (E / v₀))
          (advectiveTimescale L₀ v₀)) bx x ∧
      χ_a * stagnationAmbipolar (E / v₀) L₀ (ambipolarTimescale L₀ χ_a (E / v₀))
        (advectiveTimescale L₀ v₀) x ^ 2 * bx = E := by
  set B₀ := E / v₀
  set τ_a := ambipolarTimescale L₀ χ_a B₀
  set τ₀ := advectiveTimescale L₀ v₀
  set a := 3 * (τ_a / τ₀) / L₀
  have hB₀ : 0 < B₀ := div_pos hE hv
  have hτ_a : 0 < τ_a := by dsimp [τ_a]; rw [ambipolarTimescale_def]; positivity
  have hτ₀ : 0 < τ₀ := by dsimp [τ₀]; rw [advectiveTimescale_def]; positivity
  have ha : 0 < a := by positivity
  have hax : 0 < a * x := mul_pos ha hx
  have hlin : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hrpow : HasDerivAt (fun y : ℝ ↦ (a * y) ^ (1 / 3 : ℝ))
      ((1 / 3 : ℝ) * (a * x) ^ ((1 / 3 : ℝ) - 1) * a) x := by
    have h0 := (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hax.ne')).comp x hlin
    exact (h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hd : HasDerivAt (stagnationAmbipolar B₀ L₀ τ_a τ₀)
      (B₀ * ((1 / 3 : ℝ) * (a * x) ^ ((1 / 3 : ℝ) - 1) * a)) x := by
    refine (hrpow.const_mul B₀).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    rw [stagnationAmbipolar_def]
    congr 2
    simp [a]; ring
  refine ⟨B₀ * ((1 / 3 : ℝ) * (a * x) ^ ((1 / 3 : ℝ) - 1) * a), hd, ?_⟩
  rw [stagnationAmbipolar_def]
  have hpow : ((a * x) ^ (1 / 3 : ℝ)) ^ 2 * (a * x) ^ ((1 / 3 : ℝ) - 1) = 1 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hax.le, ← Real.rpow_add hax]
    norm_num
  have harg : 3 * (τ_a / τ₀) * (x / L₀) = a * x := by simp [a]; ring
  have ha_eq : a = 3 * E / (χ_a * B₀ ^ 3) := by
    simp only [a, τ_a, τ₀, B₀, ambipolarTimescale_def, advectiveTimescale_def]
    field_simp [hE.ne', hv.ne', hL.ne', hχ.ne']
  rw [harg]
  calc
    χ_a * (B₀ * (a * x) ^ (1 / 3 : ℝ)) ^ 2 *
        (B₀ * ((1 / 3 : ℝ) * (a * x) ^ ((1 / 3 : ℝ) - 1) * a))
      = χ_a * B₀ ^ 3 * (1 / 3 : ℝ) * a *
          (((a * x) ^ (1 / 3 : ℝ)) ^ 2 * (a * x) ^ ((1 / 3 : ℝ) - 1)) := by ring
    _ = χ_a * B₀ ^ 3 * (1 / 3 : ℝ) * (3 * E / (χ_a * B₀ ^ 3)) * 1 := by rw [hpow, ha_eq]
    _ = E := by field_simp [hχ.ne', hB₀.ne']

/-- Inner Ohmic-dominated asymptotic profile `B₀ (τ_d / τ₀) (x / L₀)`. -/
def stagnationOhmic (B₀ L₀ τ_d τ₀ x : ℝ) : ℝ := B₀ * (τ_d / τ₀) * (x / L₀)

/-- Definitional unfolding of `stagnationOhmic`. -/
theorem stagnationOhmic_def (B₀ L₀ τ_d τ₀ x : ℝ) :
    stagnationOhmic B₀ L₀ τ_d τ₀ x = B₀ * (τ_d / τ₀) * (x / L₀) := by rfl

/-- Equivalence between `stagnationOhmic (E / v₀)` and `E x / η`. -/
theorem stagnationOhmic_eq {E v₀ L₀ η x : ℝ} (hv : v₀ ≠ 0) (hL : L₀ ≠ 0) :
    stagnationOhmic (E / v₀) L₀ (ohmicTimescale L₀ η) (advectiveTimescale L₀ v₀) x =
      E * x / η := by
  rw [stagnationOhmic_def, ohmicTimescale_def, advectiveTimescale_def]
  by_cases hη : η = 0
  · simp [hη]
  · field_simp [hv, hL, hη]

/-- On `ℝ`, the Ohmic asymptotic profile solves `η B'(x) = E`. -/
theorem stagnationOhmic_solves {E v₀ L₀ η x : ℝ} (hv : v₀ ≠ 0) (hL : L₀ ≠ 0) (hη : η ≠ 0) :
    ∃ bx,
      HasDerivAt
        (stagnationOhmic (E / v₀) L₀ (ohmicTimescale L₀ η) (advectiveTimescale L₀ v₀)) bx x ∧
      η * bx = E := by
  have heq : stagnationOhmic (E / v₀) L₀ (ohmicTimescale L₀ η) (advectiveTimescale L₀ v₀) =
      fun y ↦ (E / η) * y := by
    ext y
    rw [stagnationOhmic_eq hv hL]
    ring
  refine ⟨E / η, ?_, by field_simp [hη]⟩
  rw [heq]
  simpa using (hasDerivAt_id x).const_mul (E / η)

/-- Transition scale `l_a = L₀ ((1 / 3) (τ₀ / τ_a))^(1/4)` between ideal and ambipolar zones. -/
def stagnationLengthLa (L₀ τ₀ τ_a : ℝ) : ℝ := L₀ * ((1 / 3) * (τ₀ / τ_a)) ^ (1 / 4 : ℝ)

/-- Definitional unfolding of `stagnationLengthLa`. -/
theorem stagnationLengthLa_def (L₀ τ₀ τ_a : ℝ) :
    stagnationLengthLa L₀ τ₀ τ_a = L₀ * ((1 / 3) * (τ₀ / τ_a)) ^ (1 / 4 : ℝ) := by rfl

/-- Parameter identity for `stagnationLengthLa` in terms of `B₀`, `χ_a`, `v₀`, `L₀`. -/
theorem stagnationLengthLa_eq {B₀ L₀ v₀ χ_a : ℝ} (hv : v₀ ≠ 0) (hL : L₀ ≠ 0) :
    stagnationLengthLa L₀ (advectiveTimescale L₀ v₀) (ambipolarTimescale L₀ χ_a B₀) =
      L₀ * (B₀ ^ 2 * χ_a / (3 * v₀ * L₀)) ^ (1 / 4 : ℝ) := by
  rw [stagnationLengthLa_def, advectiveTimescale_def, ambipolarTimescale_def]
  by_cases hχ : χ_a = 0
  · simp [hχ]
  · by_cases hB : B₀ = 0
    · simp [hB]
    · congr 2; field_simp [hv, hL, hχ, hB]

/-- Positivity of `stagnationLengthLa` for positive scales. -/
theorem stagnationLengthLa_pos {L₀ τ₀ τ_a : ℝ} (hL : 0 < L₀) (hτ₀ : 0 < τ₀) (hτ_a : 0 < τ_a) :
    0 < stagnationLengthLa L₀ τ₀ τ_a := by
  rw [stagnationLengthLa_def]; positivity

private lemma rpow_inv_nat_eq_iff {n : ℕ} (hn : n ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ (1 / (n : ℝ)) = b ↔ a = b ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  constructor
  · intro heq
    have hpow := congrArg (fun z : ℝ ↦ z ^ n) heq
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul ha.le, one_div_mul_cancel hn0,
      Real.rpow_one] at hpow
    exact hpow
  · intro heq
    rw [heq, ← Real.rpow_natCast b n, ← Real.rpow_mul hb.le, mul_one_div_cancel hn0,
      Real.rpow_one]

/-- `l_a` is the unique `x > 0` equating the ideal and ambipolar asymptotic magnetic fields. -/
theorem stagnationIdeal_eq_stagnationAmbipolar_iff {B₀ L₀ τ_a τ₀ x : ℝ}
    (hB : B₀ ≠ 0) (hL : 0 < L₀) (hτ_a : 0 < τ_a) (hτ₀ : 0 < τ₀) (hx : 0 < x) :
    stagnationIdeal B₀ L₀ x = stagnationAmbipolar B₀ L₀ τ_a τ₀ x ↔
      x = stagnationLengthLa L₀ τ₀ τ_a := by
  rw [stagnationIdeal_def, stagnationAmbipolar_def, stagnationLengthLa_def]
  have h1 : B₀ * (L₀ / x) = B₀ * (3 * (τ_a / τ₀) * (x / L₀)) ^ (1 / 3 : ℝ) ↔
      L₀ / x = (3 * (τ_a / τ₀) * (x / L₀)) ^ (1 / 3 : ℝ) :=
    (mul_right_injective₀ hB).eq_iff
  have harg : 0 < 3 * (τ_a / τ₀) * (x / L₀) := by positivity
  have hdiv : 0 < L₀ / x := div_pos hL hx
  have h2 : L₀ / x = (3 * (τ_a / τ₀) * (x / L₀)) ^ (1 / 3 : ℝ) ↔
      (L₀ / x) ^ (3 : ℕ) = 3 * (τ_a / τ₀) * (x / L₀) := by
    rw [eq_comm, show (1 / 3 : ℝ) = 1 / ((3 : ℕ) : ℝ) by norm_num,
      rpow_inv_nat_eq_iff (by decide) harg hdiv, eq_comm]
  have h3 : (L₀ / x) ^ (3 : ℕ) = 3 * (τ_a / τ₀) * (x / L₀) ↔
      (x / L₀) ^ (4 : ℕ) = (1 / 3) * (τ₀ / τ_a) := by
    constructor <;> intro heq
    · field_simp [hx.ne', hL.ne', hτ_a.ne', hτ₀.ne'] at heq ⊢; linarith
    · field_simp [hx.ne', hL.ne', hτ_a.ne', hτ₀.ne'] at heq ⊢; linarith
  have hpos : 0 < (1 / 3 : ℝ) * (τ₀ / τ_a) := by positivity
  have hxL : 0 < x / L₀ := div_pos hx hL
  have h4 : (x / L₀) ^ (4 : ℕ) = (1 / 3) * (τ₀ / τ_a) ↔
      x / L₀ = ((1 / 3) * (τ₀ / τ_a)) ^ (1 / 4 : ℝ) := by
    rw [eq_comm, show (1 / 4 : ℝ) = 1 / ((4 : ℕ) : ℝ) by norm_num,
      ← rpow_inv_nat_eq_iff (by decide) hpos hxL, eq_comm]
  have h5 : x / L₀ = ((1 / 3) * (τ₀ / τ_a)) ^ (1 / 4 : ℝ) ↔
      x = L₀ * ((1 / 3) * (τ₀ / τ_a)) ^ (1 / 4 : ℝ) :=
    (div_eq_iff hL.ne').trans (by simp [mul_comm])
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Transition scale `l_d = L₀ (1/3) (3 τ_a / τ_d)^(3/2) (τ₀ / τ_a)` between ambipolar and Ohmic
zones. -/
def stagnationLengthLd (L₀ τ₀ τ_a τ_d : ℝ) : ℝ :=
  L₀ * (1 / 3) * (3 * τ_a / τ_d) ^ (3 / 2 : ℝ) * (τ₀ / τ_a)

/-- Definitional unfolding of `stagnationLengthLd`. -/
theorem stagnationLengthLd_def (L₀ τ₀ τ_a τ_d : ℝ) :
    stagnationLengthLd L₀ τ₀ τ_a τ_d =
      L₀ * (1 / 3) * (3 * τ_a / τ_d) ^ (3 / 2 : ℝ) * (τ₀ / τ_a) := by rfl

/-- Parameter identity for `stagnationLengthLd` in terms of `L₀`, `E`, `η`, `χ_a`. -/
theorem stagnationLengthLd_eq {E v₀ L₀ η χ_a : ℝ}
    (hE : 0 < E) (hv : 0 < v₀) (hL : 0 < L₀) (hη : 0 < η) (hχ : 0 < χ_a) :
    stagnationLengthLd L₀ (advectiveTimescale L₀ v₀) (ambipolarTimescale L₀ χ_a (E / v₀))
        (ohmicTimescale L₀ η) =
      L₀ * (3 * η ^ 3 / (L₀ ^ 2 * E ^ 2 * χ_a)) ^ (1 / 2 : ℝ) := by
  rw [stagnationLengthLd_def, advectiveTimescale_def, ambipolarTimescale_def, ohmicTimescale_def]
  set r := 3 * (L₀ ^ 2 / (χ_a * (E / v₀) ^ 2)) / (L₀ ^ 2 / η)
  have hr : 0 < r := by positivity
  have hr_sq : r ^ 3 = (3 * η * v₀ ^ 2 / (χ_a * E ^ 2)) ^ 3 := by
    congr 1; simp only [r]; field_simp [hE.ne', hv.ne', hL.ne', hη.ne', hχ.ne']
  have h12 : r ^ (3 / 2 : ℝ) = (r ^ (3 : ℕ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hr.le]; norm_num
  have hc : 0 < (1 / 3 : ℝ) * ((L₀ / v₀) / (L₀ ^ 2 / (χ_a * (E / v₀) ^ 2))) := by positivity
  have hcsq : ((1 / 3 : ℝ) * ((L₀ / v₀) / (L₀ ^ 2 / (χ_a * (E / v₀) ^ 2)))) =
      (((1 / 3 : ℝ) * ((L₀ / v₀) / (L₀ ^ 2 / (χ_a * (E / v₀) ^ 2)))) ^ (2 : ℕ)) ^
        (1 / 2 : ℝ) := by
    conv_rhs => rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc.le]; norm_num
  calc
    L₀ * (1 / 3) * r ^ (3 / 2 : ℝ) * ((L₀ / v₀) / (L₀ ^ 2 / (χ_a * (E / v₀) ^ 2)))
      = L₀ * (r ^ (3 : ℕ)) ^ (1 / 2 : ℝ) *
          ((1 / 3 : ℝ) * ((L₀ / v₀) / (L₀ ^ 2 / (χ_a * (E / v₀) ^ 2)))) := by rw [h12]; ring
    _ = L₀ * ((r ^ (3 : ℕ)) ^ (1 / 2 : ℝ) *
          (((1 / 3 : ℝ) * ((L₀ / v₀) / (L₀ ^ 2 / (χ_a * (E / v₀) ^ 2)))) ^ (2 : ℕ)) ^
            (1 / 2 : ℝ)) := by
          conv_lhs => rhs; rw [hcsq]
          ring
    _ = L₀ * (r ^ 3 * ((1 / 3 : ℝ) *
          ((L₀ / v₀) / (L₀ ^ 2 / (χ_a * (E / v₀) ^ 2)))) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.mul_rpow (pow_nonneg hr.le 3) (sq_nonneg _)]
    _ = L₀ * (3 * η ^ 3 / (L₀ ^ 2 * E ^ 2 * χ_a)) ^ (1 / 2 : ℝ) := by
          congr 2; rw [hr_sq]; field_simp [hE.ne', hv.ne', hL.ne', hη.ne', hχ.ne']

/-- Positivity of `stagnationLengthLd` for positive scales. -/
theorem stagnationLengthLd_pos {L₀ τ₀ τ_a τ_d : ℝ}
    (hL : 0 < L₀) (hτ₀ : 0 < τ₀) (hτ_a : 0 < τ_a) (hτ_d : 0 < τ_d) :
    0 < stagnationLengthLd L₀ τ₀ τ_a τ_d := by
  rw [stagnationLengthLd_def]; positivity

/-- `l_d` is the unique `x > 0` equating the ambipolar and Ohmic asymptotic magnetic fields. -/
theorem stagnationAmbipolar_eq_stagnationOhmic_iff {B₀ L₀ τ_a τ_d τ₀ x : ℝ}
    (hB : B₀ ≠ 0) (hL : 0 < L₀) (hτ_a : 0 < τ_a) (hτ_d : 0 < τ_d) (hτ₀ : 0 < τ₀) (hx : 0 < x) :
    stagnationAmbipolar B₀ L₀ τ_a τ₀ x = stagnationOhmic B₀ L₀ τ_d τ₀ x ↔
      x = stagnationLengthLd L₀ τ₀ τ_a τ_d := by
  rw [stagnationAmbipolar_def, stagnationOhmic_def, stagnationLengthLd_def]
  have h1 : B₀ * (3 * (τ_a / τ₀) * (x / L₀)) ^ (1 / 3 : ℝ) = B₀ * (τ_d / τ₀) * (x / L₀) ↔
      (3 * (τ_a / τ₀) * (x / L₀)) ^ (1 / 3 : ℝ) = (τ_d / τ₀) * (x / L₀) := by
    rw [mul_assoc B₀ (τ_d / τ₀)]
    exact (mul_right_injective₀ hB).eq_iff
  have harg : 0 < 3 * (τ_a / τ₀) * (x / L₀) := by positivity
  have hrhs : 0 < (τ_d / τ₀) * (x / L₀) := by positivity
  have h2 : (3 * (τ_a / τ₀) * (x / L₀)) ^ (1 / 3 : ℝ) = (τ_d / τ₀) * (x / L₀) ↔
      3 * (τ_a / τ₀) * (x / L₀) = ((τ_d / τ₀) * (x / L₀)) ^ (3 : ℕ) :=
    (by norm_num : (1 / 3 : ℝ) = 1 / ((3 : ℕ) : ℝ)) ▸
      rpow_inv_nat_eq_iff (by decide) harg hrhs
  have h3 : 3 * (τ_a / τ₀) * (x / L₀) = ((τ_d / τ₀) * (x / L₀)) ^ (3 : ℕ) ↔
      (x / L₀) ^ (2 : ℕ) = 3 * τ_a * τ₀ ^ 2 / τ_d ^ 3 := by
    constructor <;> intro heq
    · field_simp [hx.ne', hL.ne', hτ_a.ne', hτ_d.ne', hτ₀.ne'] at heq ⊢; nlinarith
    · field_simp [hx.ne', hL.ne', hτ_a.ne', hτ_d.ne', hτ₀.ne'] at heq ⊢; nlinarith
  have hbase : 0 < 3 * τ_a / τ_d := by positivity
  have hld : ((1 / 3 : ℝ) * (3 * τ_a / τ_d) ^ (3 / 2 : ℝ) * (τ₀ / τ_a)) ^ (2 : ℕ) =
      3 * τ_a * τ₀ ^ 2 / τ_d ^ 3 := by
    have hpow3 : ((3 * τ_a / τ_d) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (3 * τ_a / τ_d) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase.le, ← Real.rpow_natCast _ 3]
      norm_num
    rw [mul_pow, mul_pow, hpow3]
    field_simp [hτ_a.ne', hτ_d.ne', hτ₀.ne']
  have hxL : 0 < x / L₀ := div_pos hx hL
  have hld_pos : 0 < (1 / 3 : ℝ) * (3 * τ_a / τ_d) ^ (3 / 2 : ℝ) * (τ₀ / τ_a) := by positivity
  have h4 : (x / L₀) ^ (2 : ℕ) = 3 * τ_a * τ₀ ^ 2 / τ_d ^ 3 ↔
      x / L₀ = (1 / 3) * (3 * τ_a / τ_d) ^ (3 / 2 : ℝ) * (τ₀ / τ_a) := by
    rw [← hld]
    exact sq_eq_sq₀ hxL.le hld_pos.le
  have h5 : x / L₀ = (1 / 3) * (3 * τ_a / τ_d) ^ (3 / 2 : ℝ) * (τ₀ / τ_a) ↔
      x = L₀ * (1 / 3) * (3 * τ_a / τ_d) ^ (3 / 2 : ℝ) * (τ₀ / τ_a) :=
    (div_eq_iff hL.ne').trans (by constructor <;> intro heq <;> linarith)
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Ratio `l_d / l_a = 3^(3/4) (τ_a / τ_d)^(3/2) (τ₀ / τ_a)^(3/4)` of the two crossover
scales. -/
theorem stagnationLengthLd_div_stagnationLengthLa {L₀ τ₀ τ_a τ_d : ℝ}
    (hL : L₀ ≠ 0) (hτ₀ : 0 < τ₀) (hτ_a : 0 < τ_a) (hτ_d : 0 < τ_d) :
    stagnationLengthLd L₀ τ₀ τ_a τ_d / stagnationLengthLa L₀ τ₀ τ_a =
      3 ^ (3 / 4 : ℝ) * (τ_a / τ_d) ^ (3 / 2 : ℝ) * (τ₀ / τ_a) ^ (3 / 4 : ℝ) := by
  rw [stagnationLengthLd_def, stagnationLengthLa_def]
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h_ad : 0 < τ_a / τ_d := div_pos hτ_a hτ_d
  have h_0a : 0 < τ₀ / τ_a := div_pos hτ₀ hτ_a
  have hnum : (3 * (τ_a / τ_d)) ^ (3 / 2 : ℝ) =
      3 ^ (3 / 2 : ℝ) * (τ_a / τ_d) ^ (3 / 2 : ℝ) :=
    Real.mul_rpow h3.le h_ad.le
  have hden : ((1 / 3 : ℝ) * (τ₀ / τ_a)) ^ (1 / 4 : ℝ) =
      3 ^ (-(1 / 4 : ℝ)) * (τ₀ / τ_a) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) h_0a.le, one_div, Real.inv_rpow h3.le, ← Real.rpow_neg h3.le]
  rw [show 3 * τ_a / τ_d = 3 * (τ_a / τ_d) by ring, hnum, hden]
  have h3ne : (3 : ℝ) ^ (-(1 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h3 _).ne'
  have h0ane : (τ₀ / τ_a) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h_0a _).ne'
  have hpow3 : (1 / 3 : ℝ) * 3 ^ (3 / 2 : ℝ) / 3 ^ (-(1 / 4 : ℝ)) = 3 ^ (3 / 4 : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one 3, ← Real.rpow_add h3, div_eq_mul_inv,
      ← Real.rpow_neg h3.le, ← Real.rpow_add h3]
    norm_num
  have hpow0a : (τ₀ / τ_a) / (τ₀ / τ_a) ^ (1 / 4 : ℝ) = (τ₀ / τ_a) ^ (3 / 4 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one (τ₀ / τ_a)]
    rw [div_eq_mul_inv, ← Real.rpow_neg h_0a.le, ← Real.rpow_add h_0a]
    norm_num
  calc
    L₀ * (1 / 3) * (3 ^ (3 / 2 : ℝ) * (τ_a / τ_d) ^ (3 / 2 : ℝ)) * (τ₀ / τ_a) /
        (L₀ * (3 ^ (-(1 / 4 : ℝ)) * (τ₀ / τ_a) ^ (1 / 4 : ℝ)))
      = ((1 / 3 : ℝ) * 3 ^ (3 / 2 : ℝ) / 3 ^ (-(1 / 4 : ℝ))) * (τ_a / τ_d) ^ (3 / 2 : ℝ) *
          ((τ₀ / τ_a) / (τ₀ / τ_a) ^ (1 / 4 : ℝ)) := by
          field_simp [hL, h3ne, h0ane]
    _ = 3 ^ (3 / 4 : ℝ) * (τ_a / τ_d) ^ (3 / 2 : ℝ) * (τ₀ / τ_a) ^ (3 / 4 : ℝ) := by
          rw [hpow3, hpow0a]

/-- Scale ordering criterion `l_a < L₀ ↔ τ₀ / τ_a < 3`. -/
theorem stagnationLengthLa_lt_iff {L₀ τ₀ τ_a : ℝ} (hL : 0 < L₀) (hτ₀ : 0 < τ₀) (hτ_a : 0 < τ_a) :
    stagnationLengthLa L₀ τ₀ τ_a < L₀ ↔ τ₀ / τ_a < 3 := by
  rw [stagnationLengthLa_def]
  have h1 : L₀ * ((1 / 3) * (τ₀ / τ_a)) ^ (1 / 4 : ℝ) < L₀ ↔
      ((1 / 3) * (τ₀ / τ_a)) ^ (1 / 4 : ℝ) < 1 := by
    conv_lhs => rhs; rw [← mul_one L₀]
    exact mul_lt_mul_iff_right₀ hL
  have hbase : 0 < (1 / 3 : ℝ) * (τ₀ / τ_a) := by positivity
  have h2 : ((1 / 3) * (τ₀ / τ_a)) ^ (1 / 4 : ℝ) < 1 ↔ (1 / 3) * (τ₀ / τ_a) < 1 := by
    constructor <;> intro h
    · calc
        (1 / 3 : ℝ) * (τ₀ / τ_a) = (((1 / 3) * (τ₀ / τ_a)) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) := by
          rw [← Real.rpow_mul hbase.le]; norm_num
        _ < 1 ^ (4 : ℝ) := Real.rpow_lt_rpow (Real.rpow_nonneg hbase.le _) h (by norm_num)
        _ = 1 := Real.one_rpow 4
    · calc
        ((1 / 3 : ℝ) * (τ₀ / τ_a)) ^ (1 / 4 : ℝ) < 1 ^ (1 / 4 : ℝ) :=
          Real.rpow_lt_rpow hbase.le h (by norm_num)
        _ = 1 := Real.one_rpow _
  exact h1.trans (h2.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

/-- Scale ordering criterion `l_d < l_a`. -/
theorem stagnationLengthLd_lt_stagnationLengthLa_iff {L₀ τ₀ τ_a τ_d : ℝ}
    (hL : 0 < L₀) (hτ₀ : 0 < τ₀) (hτ_a : 0 < τ_a) (hτ_d : 0 < τ_d) :
    stagnationLengthLd L₀ τ₀ τ_a τ_d < stagnationLengthLa L₀ τ₀ τ_a ↔
      3 ^ (3 / 4 : ℝ) * (τ_a / τ_d) ^ (3 / 2 : ℝ) * (τ₀ / τ_a) ^ (3 / 4 : ℝ) < 1 := by
  have hla : 0 < stagnationLengthLa L₀ τ₀ τ_a := stagnationLengthLa_pos hL hτ₀ hτ_a
  rw [← div_lt_one hla, stagnationLengthLd_div_stagnationLengthLa hL.ne' hτ₀ hτ_a hτ_d]

/-! ### Qualitative profile, hyperbola crossing, and Dawson witness for the dimensionless ODE -/

/-- Explicit derivative identity for any solution of `IsStagnationDimlessODE` with `0 < r_d` and
`0 ≤ r_a`. -/
theorem hasDerivAt_of_isStagnationDimlessODE {r_d r_a : ℝ} {Bt : ℝ → ℝ} {S : Set ℝ}
    (hrd : 0 < r_d) (hra : 0 ≤ r_a) (hode : IsStagnationDimlessODE r_d r_a Bt S)
    {x : ℝ} (hx : x ∈ S) :
    HasDerivAt Bt ((1 - x * Bt x) / (r_d + r_a * Bt x ^ 2)) x := by
  rcases (isStagnationDimlessODE_iff r_d r_a Bt S).mp hode x hx with ⟨bt', hBt, heq⟩
  have hden : r_d + r_a * Bt x ^ 2 ≠ 0 := (by positivity : 0 < r_d + r_a * Bt x ^ 2).ne'
  have hbt : bt' = (1 - x * Bt x) / (r_d + r_a * Bt x ^ 2) := by
    field_simp [hden]; linarith
  exact hbt ▸ hBt

/-- Value of `deriv Bt x` along `IsStagnationDimlessODE`. -/
theorem deriv_of_isStagnationDimlessODE {r_d r_a : ℝ} {Bt : ℝ → ℝ} {S : Set ℝ}
    (hrd : 0 < r_d) (hra : 0 ≤ r_a) (hode : IsStagnationDimlessODE r_d r_a Bt S)
    {x : ℝ} (hx : x ∈ S) :
    deriv Bt x = (1 - x * Bt x) / (r_d + r_a * Bt x ^ 2) :=
  (hasDerivAt_of_isStagnationDimlessODE hrd hra hode hx).deriv

private lemma continuousOn_of_isStagnationDimlessODE {r_d r_a : ℝ} {Bt : ℝ → ℝ} {S : Set ℝ}
    (hrd : 0 < r_d) (hra : 0 ≤ r_a) (hode : IsStagnationDimlessODE r_d r_a Bt S) :
    ContinuousOn Bt S := fun _ hx ↦
  (hasDerivAt_of_isStagnationDimlessODE hrd hra hode hx).continuousAt.continuousWithinAt

private lemma exists_pos_right_of_hasDerivAt {f : ℝ → ℝ} {x₀ f' : ℝ}
    (hx₀ : f x₀ = 0) (hf' : 0 < f') (hd : HasDerivAt f f' x₀) :
    ∃ δ > 0, ∀ x ∈ Ioo x₀ (x₀ + δ), 0 < f x := by
  have hev : ∀ᶠ t in 𝓝[>] 0, 0 < t⁻¹ * (f (x₀ + t) - f x₀) :=
    hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds (by simpa [smul_eq_mul] using hf'))
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev) with ⟨δ, hδ, hmem⟩
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hdist : dist (x - x₀) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2]
  have hpos := hmem hdist (sub_pos.mpr hx.1)
  rw [add_sub_cancel, hx₀, sub_zero] at hpos
  exact pos_of_mul_pos_right hpos (inv_nonneg.mpr (sub_pos.mpr hx.1).le)

private lemma exists_neg_left_of_hasDerivAt {f : ℝ → ℝ} {x₀ f' : ℝ}
    (hx₀ : f x₀ = 0) (hf' : 0 < f') (hd : HasDerivAt f f' x₀) :
    ∃ ε > 0, ∀ x ∈ Ioo (x₀ - ε) x₀, f x < 0 := by
  have hev : ∀ᶠ t in 𝓝[≠] 0, 0 < t⁻¹ * (f (x₀ + t) - f x₀) :=
    hd.tendsto_slope_zero.eventually (Ioi_mem_nhds (by simpa [smul_eq_mul] using hf'))
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev) with ⟨ε, hε, hmem⟩
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  have hdist : dist (x - x₀) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_neg (sub_lt_zero.mpr hx.2)]; linarith [hx.1]
  have hpos := hmem hdist (sub_ne_zero.mpr hx.2.ne)
  rw [add_sub_cancel, hx₀, sub_zero] at hpos
  exact neg_of_mul_pos_right hpos (inv_lt_zero.mpr (sub_lt_zero.mpr hx.2)).le

private lemma pos_of_pos_right_and_deriv_pos_at_zero {a : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici a))
    (hnear : ∃ δ > 0, ∀ y ∈ Ioo a (a + δ), 0 < f y)
    (hcross : ∀ x > a, f x = 0 → ∃ f' > 0, HasDerivAt f f' x) :
    ∀ x > a, 0 < f x := by
  rcases hnear with ⟨δ, hδ, hpos_near⟩
  intro x hx
  by_contra hle
  push Not at hle
  have hδx : a + δ ≤ x := by
    by_contra hlt
    push Not at hlt
    exact (hpos_near x ⟨hx, hlt⟩).not_ge hle
  let T : Set ℝ := Icc (a + δ) x ∩ f ⁻¹' Iic 0
  have hT_ne : T.Nonempty := ⟨x, ⟨hδx, le_rfl⟩, hle⟩
  have hT_bdd : BddBelow T := ⟨a + δ, fun _ hy ↦ hy.1.1⟩
  have hcont_Icc : ContinuousOn f (Icc (a + δ) x) :=
    hf.mono (fun _ hy ↦ (le_add_of_nonneg_right hδ.le).trans hy.1)
  have hT_closed : IsClosed T := hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set xstar := sInf T
  have hxstar_mem : xstar ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
  have hxstar_gt : a < xstar := by linarith [hxstar_mem.1.1]
  have hpos_left : ∀ y ∈ Ioo a xstar, 0 < f y := by
    intro y hy
    rcases lt_or_ge y (a + δ) with hyδ | hyδ
    · exact hpos_near y ⟨hy.1, hyδ⟩
    · by_contra hyle
      push Not at hyle
      exact hy.2.not_ge (csInf_le hT_bdd ⟨⟨hyδ, hy.2.le.trans hxstar_mem.1.2⟩, hyle⟩)
  have hxstar_ge : 0 ≤ f xstar := by
    have hc := (hf xstar hxstar_gt.le).mono (fun _ hy ↦ hy.1.le : Ioo a xstar ⊆ Ici a)
    have hnhds : (𝓝[Ioo a xstar] xstar).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hxstar_gt]; infer_instance
    exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono fun y hy ↦ (hpos_left y hy).le)
  have hxstar_eq : f xstar = 0 := le_antisymm hxstar_mem.2 hxstar_ge
  rcases hcross xstar hxstar_gt hxstar_eq with ⟨f', hf', hdstar⟩
  rcases exists_neg_left_of_hasDerivAt hxstar_eq hf' hdstar with ⟨ε, hε, hneg⟩
  set y := max ((a + xstar) / 2) (xstar - ε / 2)
  have hy_lt : y < xstar := max_lt (by linarith) (by linarith)
  have hy_gt : a < y := lt_max_of_lt_left (by linarith)
  have hy_eps : xstar - ε < y := lt_max_of_lt_right (by linarith)
  exact (hneg y ⟨hy_eps, hy_lt⟩).not_gt (hpos_left y ⟨hy_gt, hy_lt⟩)

/-- Any solution of the dimensionless stagnation-point ODE with `B̃(0) = 0`, `r_d > 0`, and
`r_a ≥ 0` stays strictly positive for all `x̃ > 0`. -/
theorem stagnationDimless_pos_of_zero {r_d r_a : ℝ} {Bt : ℝ → ℝ}
    (hrd : 0 < r_d) (hra : 0 ≤ r_a) (hode : IsStagnationDimlessODE r_d r_a Bt (Ici 0))
    (h0 : Bt 0 = 0) {xt : ℝ} (hx : 0 < xt) : 0 < Bt xt := by
  have hd0 : HasDerivAt Bt (1 / r_d) 0 := by
    simpa [h0] using hasDerivAt_of_isStagnationDimlessODE hrd hra hode (mem_Ici.mpr le_rfl)
  refine pos_of_pos_right_and_deriv_pos_at_zero
    (continuousOn_of_isStagnationDimlessODE hrd hra hode)
    (by simpa [zero_add] using exists_pos_right_of_hasDerivAt h0 (one_div_pos.mpr hrd) hd0)
    (fun y hy hy0 ↦ ⟨1 / r_d, one_div_pos.mpr hrd, ?_⟩) xt hx
  simpa [hy0] using hasDerivAt_of_isStagnationDimlessODE hrd hra hode (mem_Ici.mpr hy.le)

/-- One-way hyperbola barrier: once `B̃(x₀) ≥ 1 / x₀` at `x₀ > 0`, every solution of the
dimensionless stagnation-point ODE remains strictly above `1 / x̃` and strictly decreasing for all
`x̃ > x₀`. -/
theorem stagnationDimless_above_hyperbola_of_le {r_d r_a : ℝ} {Bt : ℝ → ℝ}
    (hrd : 0 < r_d) (hra : 0 ≤ r_a) (hode : IsStagnationDimlessODE r_d r_a Bt (Ici 0))
    {x₀ : ℝ} (hx₀ : 0 < x₀) (hle : 1 / x₀ ≤ Bt x₀) {xt : ℝ} (hx : x₀ < xt) :
    1 / xt < Bt xt ∧ deriv Bt xt < 0 := by
  let g : ℝ → ℝ := fun y ↦ y * Bt y - 1
  have hg_deriv : ∀ y ≥ 0,
      HasDerivAt g (Bt y + y * ((1 - y * Bt y) / (r_d + r_a * Bt y ^ 2))) y := fun y hy ↦ by
    have hBt := hasDerivAt_of_isStagnationDimlessODE hrd hra hode (mem_Ici.mpr hy)
    simpa [g] using ((hasDerivAt_id y).mul hBt).sub_const 1
  have hg0 : 0 ≤ g x₀ := by
    have : 1 ≤ x₀ * Bt x₀ := (div_le_iff₀ hx₀).mp hle |>.trans_eq (mul_comm _ _)
    linarith [show g x₀ = x₀ * Bt x₀ - 1 from rfl]
  have hnear : ∃ δ > 0, ∀ y ∈ Ioo x₀ (x₀ + δ), 0 < g y := by
    rcases eq_or_lt_of_le hg0 with hgeq | hgpos
    · have hprod : x₀ * Bt x₀ = 1 := by linarith [show g x₀ = x₀ * Bt x₀ - 1 from rfl]
      have hd0 : HasDerivAt g (Bt x₀) x₀ := by simpa [hprod] using hg_deriv x₀ hx₀.le
      exact exists_pos_right_of_hasDerivAt hgeq.symm (by nlinarith) hd0
    · rcases Metric.eventually_nhds_iff.mp ((hg_deriv x₀ hx₀.le).continuousAt.eventually
        (Ioi_mem_nhds hgpos)) with ⟨δ, hδ, hmem⟩
      refine ⟨δ, hδ, fun y hy ↦ hmem ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]; linarith [hy.2]
  have hcont : ContinuousOn g (Ici x₀) :=
    fun y hy ↦ (hg_deriv y (hx₀.le.trans hy)).continuousAt.continuousWithinAt
  have hcross : ∀ y > x₀, g y = 0 → ∃ f' > 0, HasDerivAt g f' y := by
    intro y hy hgy
    have hprod : y * Bt y = 1 := by linarith [show g y = y * Bt y - 1 from rfl]
    have hy_pos : 0 < y := hx₀.trans hy
    exact ⟨Bt y, by nlinarith, by simpa [hprod] using hg_deriv y hy_pos.le⟩
  have hgt : 1 < xt * Bt xt := by
    have := pos_of_pos_right_and_deriv_pos_at_zero hcont hnear hcross xt hx
    linarith [show g xt = xt * Bt xt - 1 from rfl]
  have hx_pos : 0 < xt := hx₀.trans hx
  refine ⟨(div_lt_iff₀ hx_pos).mpr (by linarith), ?_⟩
  rw [deriv_of_isStagnationDimlessODE hrd hra hode (mem_Ici.mpr hx_pos.le)]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Global hyperbola-crossing dichotomy for solutions of the dimensionless stagnation-point ODE
with `B̃(0) = 0`, `r_d > 0`, `r_a ≥ 0`: `B̃` crosses the hyperbola `1 / x̃` at a unique peak
`x_c > 0`, increasing strictly below `1 / x̃` on `(0, x_c)` and decreasing strictly above `1 / x̃`
on `(x_c, ∞)`. -/
theorem stagnationDimless_hyperbola_crossing {r_d r_a : ℝ} {Bt : ℝ → ℝ}
    (hrd : 0 < r_d) (hra : 0 ≤ r_a) (hode : IsStagnationDimlessODE r_d r_a Bt (Ici 0))
    (h0 : Bt 0 = 0) :
    ∃ x_c > 0,
      Bt x_c = 1 / x_c ∧ deriv Bt x_c = 0 ∧
      (∀ y > 0, Bt y = 1 / y ↔ y = x_c) ∧
      (∀ xt ∈ Ioo 0 x_c, 0 < Bt xt ∧ Bt xt < 1 / xt ∧ 0 < deriv Bt xt) ∧
      (∀ xt ∈ Ioi x_c, 1 / xt < Bt xt ∧ deriv Bt xt < 0) ∧
      StrictMonoOn Bt (Icc 0 x_c) ∧ StrictAntiOn Bt (Ici x_c) := by
  have hcont_Ici : ContinuousOn Bt (Ici 0) := continuousOn_of_isStagnationDimlessODE hrd hra hode
  have hprod_cont : ContinuousOn (fun y : ℝ ↦ y * Bt y) (Ici 0) :=
    continuousOn_id.mul hcont_Ici
  let T : Set ℝ := Ici 0 ∩ (fun y : ℝ ↦ y * Bt y) ⁻¹' Ici 1
  have hT_ne : T.Nonempty := by
    by_contra hT_empty
    rw [Set.not_nonempty_iff_eq_empty] at hT_empty
    have hlt1 : ∀ y ≥ 0, y * Bt y < 1 := by
      intro y hy
      by_contra hge
      push Not at hge
      have hyT : y ∈ T := ⟨hy, hge⟩
      rw [hT_empty] at hyT
      exact hyT
    have hderiv_pos : ∀ y ∈ interior (Ici (0 : ℝ)), 0 < deriv Bt y := fun y hy ↦ by
      rw [interior_Ici] at hy
      rw [deriv_of_isStagnationDimlessODE hrd hra hode (mem_Ici.mpr hy.le)]
      exact div_pos (by linarith [hlt1 y hy.le]) (by positivity)
    have hmono : StrictMonoOn Bt (Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) hcont_Ici hderiv_pos
    have hBt1 : 0 < Bt 1 := stagnationDimless_pos_of_zero hrd hra hode h0 zero_lt_one
    set x₁ := max 2 (2 / Bt 1)
    have hx₁_gt : 1 < x₁ := by linarith [le_max_left (2 : ℝ) (2 / Bt 1)]
    have hBt_lt : Bt 1 < Bt x₁ :=
      hmono (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (by linarith)) hx₁_gt
    have h2 : 2 ≤ x₁ * Bt 1 := (div_le_iff₀ hBt1).mp (le_max_right 2 (2 / Bt 1))
    have hx₁_pos : 0 < x₁ := by linarith
    have hcontra : 2 < x₁ * Bt x₁ := lt_of_le_of_lt h2 (mul_lt_mul_of_pos_left hBt_lt hx₁_pos)
    linarith [hlt1 x₁ hx₁_pos.le]
  have hT_closed : IsClosed T :=
    hprod_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hT_bdd : BddBelow T := ⟨0, fun _ hy ↦ hy.1⟩
  set x_c := sInf T
  have hx_c_mem : x_c ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
  have hx_c_pos : 0 < x_c := by
    refine lt_of_le_of_ne hx_c_mem.1 fun heq ↦ ?_
    have h1 := hx_c_mem.2
    rw [mem_preimage, mem_Ici, ← heq, zero_mul] at h1
    linarith
  have hleft_prod : ∀ xt ∈ Ico 0 x_c, xt * Bt xt < 1 := by
    intro xt hxt
    by_contra hge
    push Not at hge
    exact hxt.2.not_ge (csInf_le hT_bdd ⟨hxt.1, hge⟩)
  have hx_c_prod_le : x_c * Bt x_c ≤ 1 := by
    have hc := (hprod_cont x_c hx_c_mem.1).mono (fun _ hy ↦ hy.1 : Ico 0 x_c ⊆ Ici 0)
    have hnhds : (𝓝[Ico 0 x_c] x_c).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hx_c_pos]; infer_instance
    exact le_of_tendsto hc (eventually_mem_nhdsWithin.mono fun y hy ↦ (hleft_prod y hy).le)
  have hx_c_prod : x_c * Bt x_c = 1 := le_antisymm hx_c_prod_le hx_c_mem.2
  have hx_c_eq : Bt x_c = 1 / x_c := (eq_div_iff hx_c_pos.ne').mpr (by linarith)
  have hx_c_deriv : deriv Bt x_c = 0 := by
    rw [deriv_of_isStagnationDimlessODE hrd hra hode hx_c_mem.1, hx_c_prod, sub_self, zero_div]
  have hbelow : ∀ xt ∈ Ioo 0 x_c, 0 < Bt xt ∧ Bt xt < 1 / xt ∧ 0 < deriv Bt xt := by
    intro xt hxt
    have hpos := stagnationDimless_pos_of_zero hrd hra hode h0 hxt.1
    have hprod := hleft_prod xt ⟨hxt.1.le, hxt.2⟩
    refine ⟨hpos, (lt_div_iff₀ hxt.1).mpr (by linarith), ?_⟩
    rw [deriv_of_isStagnationDimlessODE hrd hra hode (mem_Ici.mpr hxt.1.le)]
    exact div_pos (by linarith) (by positivity)
  have habove : ∀ xt ∈ Ioi x_c, 1 / xt < Bt xt ∧ deriv Bt xt < 0 :=
    fun xt hxt ↦ stagnationDimless_above_hyperbola_of_le hrd hra hode hx_c_pos hx_c_eq.ge hxt
  have huniq : ∀ y > 0, Bt y = 1 / y ↔ y = x_c := by
    intro y hy
    constructor
    · intro heq
      rcases lt_trichotomy y x_c with hlt | rfl | hgt
      · linarith [(hbelow y ⟨hy, hlt⟩).2.1]
      · rfl
      · linarith [(habove y hgt).1]
    · rintro rfl; exact hx_c_eq
  have hmono : StrictMonoOn Bt (Icc 0 x_c) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x_c) (hcont_Ici.mono Icc_subset_Ici_self) ?_
    intro y hy
    rw [interior_Icc] at hy
    exact (hbelow y hy).2.2
  have hanti : StrictAntiOn Bt (Ici x_c) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici x_c)
      (hcont_Ici.mono (Ici_subset_Ici.mpr hx_c_pos.le)) ?_
    intro y hy
    rw [interior_Ici] at hy
    exact (habove y hy).2
  exact ⟨x_c, hx_c_pos, hx_c_eq, hx_c_deriv, huniq, hbelow, habove, hmono, hanti⟩

/-- No global solution of the dimensionless stagnation-point ODE with `B̃(0) = 0` (`r_d > 0`,
`r_a ≥ 0`) stays strictly below the hyperbola `1 / x̃` for all `x̃ > 0`. -/
theorem not_forall_lt_inv_of_isStagnationDimlessODE {r_d r_a : ℝ} {Bt : ℝ → ℝ}
    (hrd : 0 < r_d) (hra : 0 ≤ r_a) (hode : IsStagnationDimlessODE r_d r_a Bt (Ici 0))
    (h0 : Bt 0 = 0) : ¬ (∀ xt > 0, Bt xt < 1 / xt) := by
  intro hall
  rcases stagnationDimless_hyperbola_crossing hrd hra hode h0 with ⟨x_c, hx_c, hEq, _⟩
  exact (hall x_c hx_c).ne hEq

/-- No global solution of the dimensionless stagnation-point ODE with `B̃(0) = 0` (`r_d > 0`,
`r_a ≥ 0`) remains strictly increasing on all of `(0, ∞)`. -/
theorem not_forall_deriv_pos_of_isStagnationDimlessODE {r_d r_a : ℝ} {Bt : ℝ → ℝ}
    (hrd : 0 < r_d) (hra : 0 ≤ r_a) (hode : IsStagnationDimlessODE r_d r_a Bt (Ici 0))
    (h0 : Bt 0 = 0) : ¬ (∀ xt > 0, 0 < deriv Bt xt) := by
  intro hall
  rcases stagnationDimless_hyperbola_crossing hrd hra hode h0 with ⟨x_c, hx_c, _, hd0, _⟩
  exact (hall x_c hx_c).ne' hd0

/-- Scaled Dawson integral `x ↦ √2 * Real.dawson (x / √2)` (from
`PaperLib.Analysis.SpecialFunctions.Dawson`), solving the purely Ohmic dimensionless
stagnation-point ODE (`r_d = 1, r_a = 0`). -/
def dawsonField (x : ℝ) : ℝ := √2 * Real.dawson (x / √2)

/-- Definitional unfolding of `dawsonField`. -/
theorem dawsonField_def (x : ℝ) : dawsonField x = √2 * Real.dawson (x / √2) := by rfl

/-- Integral representation `dawsonField x = exp(-x²/2) ∫₀ˣ exp(t²/2) dt`. -/
theorem dawsonField_eq_exp_integral (x : ℝ) :
    dawsonField x = Real.exp (-(x ^ 2 / 2)) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2 / 2) := by
  have hsq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [dawsonField_def, Real.dawson_def]
  have hexp : Real.exp (-(x / √2) ^ 2) = Real.exp (-(x ^ 2 / 2)) := by
    congr 1; rw [div_pow, hsq2]
  have hint : ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2 / 2) =
      √2 * ∫ u in (0 : ℝ)..(x / √2), Real.exp (u ^ 2) := by
    have hsub := intervalIntegral.integral_comp_div (fun u : ℝ ↦ Real.exp (u ^ 2)) hsqrt2
      (a := (0 : ℝ)) (b := x)
    rw [zero_div, smul_eq_mul] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [div_pow, hsq2]
  rw [hexp, hint]; ring

/-- Initial value `dawsonField 0 = 0`. -/
theorem dawsonField_zero : dawsonField 0 = 0 := by
  rw [dawsonField_def, zero_div, Real.dawson_zero, mul_zero]

/-- `dawsonField` solves `IsStagnationDimlessODE 1 0 dawsonField (Ici 0)` via
`Real.hasDerivAt_dawson`. -/
theorem isStagnationDimlessODE_dawsonField :
    IsStagnationDimlessODE 1 0 dawsonField (Ici 0) := by
  rw [isStagnationDimlessODE_iff]
  intro x _
  have hlin : HasDerivAt (fun y : ℝ ↦ y / √2) (√2)⁻¹ x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (√2 : ℝ)⁻¹
  have hcomp := ((Real.hasDerivAt_dawson (x / √2)).comp x hlin).const_mul √2
  have hsqrt2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hmul2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hprod : HasDerivAt dawsonField (1 - x * dawsonField x) x := by
    refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (dawsonField_def y).symm)
    rw [dawsonField_def]
    calc
      √2 * ((1 - 2 * (x / √2) * Real.dawson (x / √2)) * (√2)⁻¹)
        = (√2 * (√2)⁻¹) * (1 - 2 * (x / √2) * Real.dawson (x / √2)) := by ring
      _ = 1 - 2 * (x / √2) * Real.dawson (x / √2) := by rw [mul_inv_cancel₀ hsqrt2, one_mul]
      _ = 1 - x * ((2 / √2) * Real.dawson (x / √2)) := by ring
      _ = 1 - x * (√2 * Real.dawson (x / √2)) := by
            rw [show (2 : ℝ) / √2 = √2 from (div_eq_iff hsqrt2).mpr hmul2.symm]
  exact ⟨1 - x * dawsonField x, hprod, by ring⟩

/-- Purely Ohmic (`r_d = 1, r_a = 0`) global non-vacuity witness showing that solutions to
`IsStagnationDimlessODE` with `B̃(0) = 0` exist on `[0, ∞)` (general qualitative results above
apply to all `r_d > 0` and `r_a ≥ 0`). -/
theorem exists_stagnationDimlessSolution :
    ∃ Bt : ℝ → ℝ, Bt 0 = 0 ∧ IsStagnationDimlessODE 1 0 Bt (Ici 0) :=
  ⟨dawsonField, dawsonField_zero, isStagnationDimlessODE_dawsonField⟩

end Papers.arxiv_2604_25013
