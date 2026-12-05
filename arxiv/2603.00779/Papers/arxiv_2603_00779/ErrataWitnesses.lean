module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak-Dyka, Łukasz Płociniczak,
   "A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics",
   arXiv:2603.00779, https://arxiv.org/abs/2603.00779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00779.AveragedFlow
public import Papers.arxiv_2603_00779.OrbitBranches
public import Papers.arxiv_2603_00779.SwitchingManifold

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Errata Witnesses and Repaired Statements for `arXiv:2603.00779v1`

This module formalizes concrete counterexample witnesses and repaired analytical identities for the
mathematical discrepancies in Jaszczak-Dyka and Płociniczak (`arXiv:2603.00779v1`):

1. **Boussinesq shape factor, velocity profile BC, and averaged flow scaling (§§1, 2, 6)**:
   - `erratum_shapeFactor_poiseuille_witness` and `erratum_velocityProfile_boundary_witness`:
     exact `shapeFactor` (`4 / 3`, `(2 + γ) / (1 + γ)`) and normalized wall condition `ψ(1) = 0` vs.
     printed `ψ(R) = 0`.
   - `erratum_dimAveraged_and_areaFlux_witness` and `erratum_dimAveraged_laplace_witness`:
     smooth flow fields witnessing the missing `1 / R₀` and `π` scaling factors.
2. **Biochemical nondimensionalization and Table 1/2 `ζ` mismatch (§§7, 8)**:
   - `paperLiteralScaledCaRHS`, `paperLiteralScaledNORHS`, `repairedScaledCaRHS`,
     `repairedScaledNORHS`, `dimCaRHS_eq_repairedScaledCaRHS`, `dimNORHS_eq_repairedScaledNORHS`,
     `erratum_alternativeScaling_swapped_heaviside_witness`, and
     `erratum_table1_table2_zeta_mismatch`.
3. **Lie derivatives, tangency transversality, and `P_{st}^+` node condition (§§3, 4, 9)**:
   - `trueSecondLieMinus`, `paperSecondLieMinus`, `erratum_secondLie_S2_witness`,
     `erratum_oppositeField_tangency_witness`, and `erratum_eqPlus_degenerateNode_witness`.
4. **Upper-branch integral scaling, integrating-factor RHS, and Poincaré slope (§§5, 10, 11)**:
   - `paperLiteralUpperBranchC`, `repairedUpperBranchC`, `erratum_paperLiteralUpperBranchC_witness`,
     `lowerBranch_integratingFactor_hasDerivAt`, `erratum_integratingFactor_rhs_witness`, and
     `erratum_poincare_proof_choice_witness`.

## Source correspondence

- Specification source: `main.tex` (`arXiv:2603.00779v1`),
  Sections 2.4, 3.1, 3.2, and 3.3.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_00779

open Filter MeasureTheory Metric Set Topology
open scoped Interval

/-! ### 1. Boussinesq Shape Factor and Dimensional Averaged Flow Scaling -/

section ShapeFactorAndAveragedFlow

/-- Witness for the Boussinesq momentum shape factor on the normalized Poiseuille profile
`ψ = powerLawProfile 2`: the cross-sectional average of `(U * ψ(r / R))^2` equals `(4 / 3) * U^2`
rather than `(8 / 3) * U^2`, `4 * ∫_0^1 ψ(z)^2 z dz = 8 / 3 ≠ shapeFactor ψ`, and
`2 * (2 + γ) / (1 + γ) ≠ shapeFactor (powerLawProfile γ)` for all `γ > 0`. -/
theorem erratum_shapeFactor_poiseuille_witness {R U : ℝ} (hR : 0 < R) (hU : U ≠ 0) :
    let ψ : ℝ → ℝ := powerLawProfile 2
    IsNormalizedVelocityProfile ψ ∧
      crossSectionAvg R (fun r ↦ (U * ψ (r / R)) ^ 2) = (4 / 3) * U ^ 2 ∧
      crossSectionAvg R (fun r ↦ (U * ψ (r / R)) ^ 2) ≠ (8 / 3) * U ^ 2 ∧
      (4 * ∫ z in (0 : ℝ)..1, ψ z ^ 2 * z = 8 / 3 ∧
        4 * ∫ z in (0 : ℝ)..1, ψ z ^ 2 * z ≠ shapeFactor ψ) ∧
      (∀ γ : ℝ, 0 < γ → 2 * (2 + γ) / (1 + γ) ≠ shapeFactor (powerLawProfile γ)) := by
  intro ψ
  have hnorm : IsNormalizedVelocityProfile ψ :=
    powerLawProfile_isNormalized (by norm_num : (1 : ℝ) < 2)
  have havg : crossSectionAvg R (fun r ↦ (U * ψ (r / R)) ^ 2) = (4 / 3) * U ^ 2 := by
    rw [crossSectionAvg_sq_profile_eq hR ψ, shapeFactor_poiseuille]
  have havg_ne : crossSectionAvg R (fun r ↦ (U * ψ (r / R)) ^ 2) ≠ (8 / 3) * U ^ 2 := by
    rw [havg]
    intro heq
    have hU2 : U ^ 2 ≠ 0 := pow_ne_zero 2 hU
    exact absurd (mul_right_cancel₀ hU2 heq) (by norm_num)
  have hint4 : 4 * ∫ z in (0 : ℝ)..1, ψ z ^ 2 * z = 8 / 3 := by
    have hsf := shapeFactor_poiseuille
    rw [shapeFactor_apply] at hsf
    linarith
  have hint4_ne : 4 * ∫ z in (0 : ℝ)..1, ψ z ^ 2 * z ≠ shapeFactor ψ := by
    rw [hint4, shapeFactor_poiseuille]
    norm_num
  have hgen : ∀ γ : ℝ, 0 < γ → 2 * (2 + γ) / (1 + γ) ≠ shapeFactor (powerLawProfile γ) := by
    intro γ hγ
    rw [shapeFactor_powerLawProfile hγ]
    intro heq
    have h1 : (0 : ℝ) < 1 + γ := by linarith
    have h2 : (0 : ℝ) < 2 + γ := by linarith
    have hdiv : (2 + γ) / (1 + γ) ≠ 0 := div_ne_zero h2.ne' h1.ne'
    rw [mul_div_assoc] at heq
    nth_rw 2 [← one_mul ((2 + γ) / (1 + γ))] at heq
    exact absurd (mul_right_cancel₀ hdiv heq) (by norm_num)
  exact ⟨hnorm, havg, havg_ne, ⟨hint4, hint4_ne⟩, hgen⟩

private lemma deriv_powerLawProfile_two_at_one : deriv (powerLawProfile 2) 1 = -4 := by
  have hfun : powerLawProfile 2 = fun z : ℝ ↦ 2 * (1 - z ^ 2) := by
    ext z
    rw [powerLawProfile_apply, Real.rpow_two]
    norm_num
  rw [hfun]
  have hd : HasDerivAt (fun z : ℝ ↦ 2 * (1 - z ^ 2)) (2 * (0 - 2 * 1)) 1 := by
    simpa using ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_pow 2 1)).const_mul 2
  rw [hd.deriv]
  norm_num

private lemma witnessR_derivs (x t : ℝ) :
    dx2 (fun a _ : ℝ ↦ 2 - a) x t = -1 ∧
      dxx2 (fun a _ : ℝ ↦ 2 - a) x t = 0 ∧
      dxxx2 (fun a _ : ℝ ↦ 2 - a) x t = 0 := by
  have hdx : ∀ y, dx2 (fun a _ : ℝ ↦ 2 - a) y t = -1 := fun y ↦ by
    rw [dx2_apply]
    have hd : HasDerivAt (fun a : ℝ ↦ 2 - a) (0 - 1) y :=
      (hasDerivAt_const y (2 : ℝ)).fun_sub (hasDerivAt_id y)
    rw [hd.deriv]
    norm_num
  have hdxx : ∀ y, dxx2 (fun a _ : ℝ ↦ 2 - a) y t = 0 := fun y ↦ by
    have hfun : (fun a ↦ dx2 (fun s _ : ℝ ↦ 2 - s) a t) = fun _ ↦ (-1 : ℝ) := funext hdx
    rw [dxx2_apply, dx2_apply, hfun, deriv_const]
  have hdxxx : dxxx2 (fun a _ : ℝ ↦ 2 - a) x t = 0 := by
    have hfun : (fun a ↦ dxx2 (fun s _ : ℝ ↦ 2 - s) a t) = fun _ ↦ (0 : ℝ) := funext hdxx
    rw [dxxx2_apply, dx2_apply, hfun, deriv_const]
  exact ⟨hdx x, hdxx x, hdxxx⟩

private lemma witness_inv_sq_hasDerivAt {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun s : ℝ ↦ 1 / (2 - s) ^ 2) (2 / (2 - x) ^ 3) x := by
  have hne : 2 - x ≠ 0 := by linarith
  have hsub : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) x := by
    simpa using (hasDerivAt_const x (2 : ℝ)).fun_sub (hasDerivAt_id x)
  have hpow : HasDerivAt (fun s : ℝ ↦ (2 - s) ^ 2) (2 * (2 - x) ^ 1 * (-1)) x :=
    hsub.fun_pow 2
  have hinv := hpow.inv (pow_ne_zero 2 hne)
  convert hinv using 1
  · ext s
    simp [one_div]
  · field_simp

private lemma witnessPhi_hasDerivAt {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ 9 / 16 - 1 / (2 * w ^ 3) - 1 / (16 * w ^ 4))
      (3 / (2 * z ^ 4) + 1 / (4 * z ^ 5)) z := by
  have h1 : HasDerivAt (fun w : ℝ ↦ (2 * w ^ 3)⁻¹)
      (-(2 * (3 * z ^ 2)) / (2 * z ^ 3) ^ 2) z :=
    ((hasDerivAt_pow 3 z).const_mul 2).inv (mul_ne_zero (by norm_num) (pow_ne_zero 3 hz))
  have h2 : HasDerivAt (fun w : ℝ ↦ (16 * w ^ 4)⁻¹)
      (-(16 * (4 * z ^ 3)) / (16 * z ^ 4) ^ 2) z :=
    ((hasDerivAt_pow 4 z).const_mul 16).inv (mul_ne_zero (by norm_num) (pow_ne_zero 4 hz))
  convert ((hasDerivAt_const z (9 / 16 : ℝ)).fun_sub h1).fun_sub h2 using 1
  · ext w
    simp [one_div]
  · field_simp
    ring

private lemma witness_ur2_eventuallyEq {x : ℝ} (hx : x < 1) :
    (fun s : ℝ ↦ (1 / (2 - s) ^ 2) * (2 - s) ^ 2) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
  filter_upwards [Iio_mem_nhds hx] with s (hs : s < 1)
  have hne : 2 - s ≠ 0 := by linarith
  field_simp

private lemma witness_u2r2_eventuallyEq {x : ℝ} (hx : x < 1) :
    (fun s : ℝ ↦ (1 / (2 - s) ^ 2) ^ 2 * (2 - s) ^ 2) =ᶠ[𝓝 x] fun s : ℝ ↦ 1 / (2 - s) ^ 2 := by
  filter_upwards [Iio_mem_nhds hx] with s (hs : s < 1)
  have hne : 2 - s ≠ 0 := by linarith
  field_simp

private lemma dt2_const_snd {g : ℝ → ℝ → ℝ} (hg : ∀ x t, g x t = g x 0) (x t : ℝ) :
    dt2 g x t = 0 := by
  rw [dt2_apply, show (fun s ↦ g x s) = fun _ ↦ g x 0 from funext (hg x), deriv_const]

/-- Smooth open-domain flow witness on `Ω = {q : ℝ × ℝ | q.1 < 1}` with `R(x, t) = 2 - x > 0`
(`R_x = -1 ≠ 0`), `U(x, t) = 1 / (2 - x)^2`, Poiseuille profile `ψ = powerLawProfile 2`
(`shapeFactor ψ = 4 / 3`, `deriv ψ 1 = -4`), and `ρ = 1, ν = 1, G = 2 / 3, R₀ = 2, T = 1`:
both `SatisfiesDimAveragedFlowSystem` and `SatisfiesAreaFluxFlowSystem` hold on all of `Ω`, yet
at `(0, 0) ∈ Ω` omitting `1 / R₀` in the dimensional pressure gradient or omitting `π` in the
area–flux wall-shear term yields a strictly unequal momentum balance. -/
theorem erratum_dimAveraged_and_areaFlux_witness :
    let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 < 1}
    let R : ℝ → ℝ → ℝ := fun x _ ↦ 2 - x
    let U : ℝ → ℝ → ℝ := fun x _ ↦ 1 / (2 - x) ^ 2
    let ψ : ℝ → ℝ := powerLawProfile 2
    let φ : ℝ → ℝ := fun z ↦ 9 / 16 - 1 / (2 * z ^ 3) - 1 / (16 * z ^ 4)
    let A : ℝ → ℝ → ℝ := fun x t ↦ Real.pi * R x t ^ 2
    let Q : ℝ → ℝ → ℝ := fun x t ↦ U x t * A x t
    IsOpen Ω ∧ (0, (0 : ℝ)) ∈ Ω ∧
      (∀ x t, (x, t) ∈ Ω → 0 < R x t ∧ dx2 R x t = -1) ∧
      shapeFactor ψ = 4 / 3 ∧ deriv ψ 1 = -4 ∧
      φ 1 = 0 ∧ deriv φ 1 = 7 / 4 ∧
      SatisfiesDimAveragedFlowSystem 1 1 (2 / 3) 2 1 (4 / 3) (-4) φ Ω U R ∧
      SatisfiesAreaFluxFlowSystem 1 1 (2 / 3) 2 1 (4 / 3) (-4) φ Ω U R ∧
      (dt2 (fun a b ↦ U a b * R a b ^ 2) 0 0 +
          (4 / 3 : ℝ) * dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) 0 0 ≠
        -(R 0 0 ^ 2 / 1) *
          ((2 / 3 : ℝ) * deriv φ (R 0 0 / 2) * dx2 R 0 0 -
            1 * dx2 R 0 0 * dxx2 R 0 0 - 1 * R 0 0 * dxxx2 R 0 0) +
          2 * 1 * (-4) * U 0 0) ∧
      (dt2 Q 0 0 + (4 / 3 : ℝ) * dx2 (fun a b ↦ U a b * Q a b) 0 0 ≠
        -(1 / 1 : ℝ) * A 0 0 *
          (((2 / 3 : ℝ) / 2) * deriv φ (R 0 0 / 2) * dx2 R 0 0 -
            1 * dx2 R 0 0 * dxx2 R 0 0 - 1 * R 0 0 * dxxx2 R 0 0) +
          2 * 1 * (-4) * (Q 0 0 / A 0 0)) := by
  intro Ω R U ψ φ A Q
  have hΩ_open : IsOpen Ω := isOpen_Iio.preimage continuous_fst
  have h00_mem : (0, (0 : ℝ)) ∈ Ω := by simp [Ω]
  have hR_prop : ∀ x t, (x, t) ∈ Ω → 0 < R x t ∧ dx2 R x t = -1 := by
    intro x t hxt
    have hx : x < 1 := hxt
    exact ⟨by dsimp [R]; linarith, (witnessR_derivs x t).1⟩
  have hφ1 : φ 1 = 0 := by dsimp [φ]; norm_num
  have hdφ1 : deriv φ 1 = 7 / 4 := by
    rw [(witnessPhi_hasDerivAt (z := 1) one_ne_zero).deriv]
    norm_num
  have h_dim : SatisfiesDimAveragedFlowSystem 1 1 (2 / 3) 2 1 (4 / 3) (-4) φ Ω U R := by
    refine ⟨one_ne_zero, by norm_num, fun x t hxt ↦ ?_⟩
    have hx : x < 1 := hxt
    have hne : 2 - x ≠ 0 := by linarith
    have hz_ne : (2 - x) / 2 ≠ 0 := div_ne_zero hne (by norm_num)
    obtain ⟨hdx, hdxx, hdxxx⟩ := witnessR_derivs x t
    have hdt_R2 : dt2 (fun a b ↦ R a b ^ 2) x t = 0 :=
      dt2_const_snd (fun _ _ ↦ rfl) x t
    have hdx_UR2 : dx2 (fun a b ↦ U a b * R a b ^ 2) x t = 0 := by
      rw [dx2_apply, (witness_ur2_eventuallyEq hx).deriv_eq, deriv_const]
    have hdt_UR2 : dt2 (fun a b ↦ U a b * R a b ^ 2) x t = 0 :=
      dt2_const_snd (fun _ _ ↦ rfl) x t
    have hdx_U2R2 : dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) x t = 2 / (2 - x) ^ 3 := by
      rw [dx2_apply, (witness_u2r2_eventuallyEq hx).deriv_eq,
        (witness_inv_sq_hasDerivAt hx).deriv]
    have hdφ : deriv φ (R x t / 2) =
        3 / (2 * ((2 - x) / 2) ^ 4) + 1 / (4 * ((2 - x) / 2) ^ 5) := by
      dsimp [R, φ]
      exact (witnessPhi_hasDerivAt hz_ne).deriv
    have hdiff_R2_t : DifferentiableAt ℝ (fun b ↦ R x b ^ 2) t := by
      dsimp [R]; exact differentiableAt_const _
    have hdiff_UR2_x : DifferentiableAt ℝ (fun a ↦ U a t * R a t ^ 2) x :=
      (hasDerivAt_const x (1 : ℝ)).differentiableAt.congr_of_eventuallyEq
        (witness_ur2_eventuallyEq hx)
    have hdiff_UR2_t : DifferentiableAt ℝ (fun b ↦ U x b * R x b ^ 2) t := by
      dsimp [U, R]; exact differentiableAt_const _
    have hdiff_U2R2_x : DifferentiableAt ℝ (fun a ↦ U a t ^ 2 * R a t ^ 2) x :=
      (witness_inv_sq_hasDerivAt hx).differentiableAt.congr_of_eventuallyEq
        (witness_u2r2_eventuallyEq hx)
    have hdiff_dxR : DifferentiableAt ℝ (fun a ↦ dx2 R a t) x := by
      have hfun : (fun a ↦ dx2 R a t) = fun _ ↦ (-1 : ℝ) := funext fun a ↦ (witnessR_derivs a t).1
      rw [hfun]; exact differentiableAt_const _
    have hdiff_dxxR : DifferentiableAt ℝ (fun a ↦ dxx2 R a t) x := by
      have hfun : (fun a ↦ dxx2 R a t) = fun _ ↦ (0 : ℝ) :=
        funext fun a ↦ (witnessR_derivs a t).2.1
      rw [hfun]; exact differentiableAt_const _
    refine ⟨(hR_prop x t hxt).1, hdiff_R2_t, hdiff_UR2_x, hdiff_UR2_t, hdiff_U2R2_x,
      (witnessPhi_hasDerivAt hz_ne).differentiableAt,
      (differentiableAt_const _).sub differentiableAt_id, hdiff_dxR, hdiff_dxxR,
      by rw [hdt_R2, hdx_UR2, add_zero], ?_⟩
    rw [hdt_UR2, hdx_U2R2, hdφ, hdx, hdxx, hdxxx]
    dsimp [R, U]
    field_simp
    ring
  have h_area : SatisfiesAreaFluxFlowSystem 1 1 (2 / 3) 2 1 (4 / 3) (-4) φ Ω U R :=
    areaFluxFlowSystem_iff_dimAveraged.mpr h_dim
  obtain ⟨hdx0, hdxx0, hdxxx0⟩ := witnessR_derivs 0 0
  have hdt_UR2_0 : dt2 (fun a b ↦ U a b * R a b ^ 2) 0 0 = 0 :=
    dt2_const_snd (fun _ _ ↦ rfl) 0 0
  have hdx_U2R2_0 : dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) 0 0 = 1 / 4 := by
    rw [dx2_apply, (witness_u2r2_eventuallyEq (x := 0) zero_lt_one).deriv_eq,
      (witness_inv_sq_hasDerivAt (x := 0) zero_lt_one).deriv]
    norm_num
  have h_no_R0 :
      dt2 (fun a b ↦ U a b * R a b ^ 2) 0 0 +
          (4 / 3 : ℝ) * dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) 0 0 ≠
        -(R 0 0 ^ 2 / 1) *
          ((2 / 3 : ℝ) * deriv φ (R 0 0 / 2) * dx2 R 0 0 -
            1 * dx2 R 0 0 * dxx2 R 0 0 - 1 * R 0 0 * dxxx2 R 0 0) +
          2 * 1 * (-4) * U 0 0 := by
    have hR0 : R 0 0 = 2 := by dsimp [R]; norm_num
    have hU0 : U 0 0 = 1 / 4 := by dsimp [U]; norm_num
    rw [hdt_UR2_0, hdx_U2R2_0, hR0, hU0, show (2 : ℝ) / 2 = 1 by norm_num, hdφ1,
      hdx0, hdxx0, hdxxx0]
    norm_num
  have h_no_pi :
      dt2 Q 0 0 + (4 / 3 : ℝ) * dx2 (fun a b ↦ U a b * Q a b) 0 0 ≠
        -(1 / 1 : ℝ) * A 0 0 *
          (((2 / 3 : ℝ) / 2) * deriv φ (R 0 0 / 2) * dx2 R 0 0 -
            1 * dx2 R 0 0 * dxx2 R 0 0 - 1 * R 0 0 * dxxx2 R 0 0) +
          2 * 1 * (-4) * (Q 0 0 / A 0 0) := by
    have hdt_Q0 : dt2 Q 0 0 = 0 := dt2_const_snd (fun _ _ ↦ rfl) 0 0
    have h_ev_UQ : (fun a ↦ U a 0 * Q a 0) =ᶠ[𝓝 (0 : ℝ)]
        fun a ↦ Real.pi * (1 / (2 - a) ^ 2) := by
      filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with a (ha : a < 1)
      have hne : 2 - a ≠ 0 := by linarith
      dsimp [Q, A, U, R]
      field_simp
    have hdx_UQ0 : dx2 (fun a b ↦ U a b * Q a b) 0 0 = Real.pi * (1 / 4) := by
      rw [dx2_apply, h_ev_UQ.deriv_eq]
      have hd := (witness_inv_sq_hasDerivAt (x := 0) zero_lt_one).const_mul Real.pi
      rw [hd.deriv]
      norm_num
    have hA0 : A 0 0 = 4 * Real.pi := by dsimp [A, R]; ring
    have hQ0 : Q 0 0 = Real.pi := by dsimp [Q, A, U, R]; ring
    have hQA0 : Q 0 0 / A 0 0 = 1 / 4 := by
      rw [hQ0, hA0]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    have hR0 : R 0 0 = 2 := by dsimp [R]; norm_num
    rw [hdt_Q0, hdx_UQ0, hQA0, hA0, hR0, show (2 : ℝ) / 2 = 1 by norm_num, hdφ1,
      hdx0, hdxx0, hdxxx0]
    intro heq
    have hpi_eq : Real.pi = 1 := by linarith
    linarith [Real.two_le_pi]
  exact ⟨hΩ_open, h00_mem, hR_prop, shapeFactor_poiseuille, deriv_powerLawProfile_two_at_one,
    hφ1, hdφ1, h_dim, h_area, h_no_R0, h_no_pi⟩

/-- Pointwise Laplace-law witness (`φ₀ z = z - 1`) at `(0, 0)` with `G = 7 / 6`: the exact
dimensional momentum balance holds at `(0, 0)`, omitting `1 / R₀` or `π` breaks the respective
momentum equation at `(0, 0)`, and the steady profile `(R, U) = (2 - x, (2 - x)⁻²)` fails the
Laplace-law system off `x = 0` on `Ω = {q : ℝ × ℝ | q.1 < 1}` (witnessed at `(-1, 0) ∈ Ω`). -/
theorem erratum_dimAveraged_laplace_witness :
    let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 < 1}
    let R : ℝ → ℝ → ℝ := fun x _ ↦ 2 - x
    let U : ℝ → ℝ → ℝ := fun x _ ↦ 1 / (2 - x) ^ 2
    let φ₀ : ℝ → ℝ := fun z ↦ z - 1
    let A : ℝ → ℝ → ℝ := fun x t ↦ Real.pi * R x t ^ 2
    let Q : ℝ → ℝ → ℝ := fun x t ↦ U x t * A x t
    (dt2 (fun a b ↦ U a b * R a b ^ 2) 0 0 +
        (4 / 3 : ℝ) * dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) 0 0 =
      -(R 0 0 ^ 2 / 1) *
        (((7 / 6 : ℝ) / 2) * deriv φ₀ (R 0 0 / 2) * dx2 R 0 0 -
          1 * dx2 R 0 0 * dxx2 R 0 0 - 1 * R 0 0 * dxxx2 R 0 0) +
        2 * 1 * (-4) * U 0 0) ∧
    (dt2 (fun a b ↦ U a b * R a b ^ 2) 0 0 +
        (4 / 3 : ℝ) * dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) 0 0 ≠
      -(R 0 0 ^ 2 / 1) *
        ((7 / 6 : ℝ) * deriv φ₀ (R 0 0 / 2) * dx2 R 0 0 -
          1 * dx2 R 0 0 * dxx2 R 0 0 - 1 * R 0 0 * dxxx2 R 0 0) +
        2 * 1 * (-4) * U 0 0) ∧
    (dt2 Q 0 0 + (4 / 3 : ℝ) * dx2 (fun a b ↦ U a b * Q a b) 0 0 ≠
      -(1 / 1 : ℝ) * A 0 0 *
        (((7 / 6 : ℝ) / 2) * deriv φ₀ (R 0 0 / 2) * dx2 R 0 0 -
          1 * dx2 R 0 0 * dxx2 R 0 0 - 1 * R 0 0 * dxxx2 R 0 0) +
        2 * 1 * (-4) * (Q 0 0 / A 0 0)) ∧
    ¬ SatisfiesDimAveragedFlowSystem 1 1 (2 / 3) 2 1 (4 / 3) (-2) φ₀ Ω U R := by
  intro Ω R U φ₀ A Q
  obtain ⟨hdx0, hdxx0, hdxxx0⟩ := witnessR_derivs 0 0
  have hdφ0 : ∀ z, deriv φ₀ z = 1 := fun z ↦ by
    have hd : HasDerivAt (fun w : ℝ ↦ w - 1) 1 z := by
      simpa using (hasDerivAt_id z).sub_const (1 : ℝ)
    exact hd.deriv
  have hdt_UR2_0 : dt2 (fun a b ↦ U a b * R a b ^ 2) 0 0 = 0 :=
    dt2_const_snd (fun _ _ ↦ rfl) 0 0
  have hdx_U2R2_0 : dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) 0 0 = 1 / 4 := by
    rw [dx2_apply, (witness_u2r2_eventuallyEq (x := 0) zero_lt_one).deriv_eq,
      (witness_inv_sq_hasDerivAt (x := 0) zero_lt_one).deriv]
    norm_num
  have hR0 : R 0 0 = 2 := by dsimp [R]; norm_num
  have hU0 : U 0 0 = 1 / 4 := by dsimp [U]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdt_UR2_0, hdx_U2R2_0, hR0, hU0, hdφ0, hdx0, hdxx0, hdxxx0]
    norm_num
  · rw [hdt_UR2_0, hdx_U2R2_0, hR0, hU0, hdφ0, hdx0, hdxx0, hdxxx0]
    norm_num
  · have hdt_Q0 : dt2 Q 0 0 = 0 := dt2_const_snd (fun _ _ ↦ rfl) 0 0
    have h_ev_UQ : (fun a ↦ U a 0 * Q a 0) =ᶠ[𝓝 (0 : ℝ)]
        fun a ↦ Real.pi * (1 / (2 - a) ^ 2) := by
      filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with a (ha : a < 1)
      have hne : 2 - a ≠ 0 := by linarith
      dsimp [Q, A, U, R]
      field_simp
    have hdx_UQ0 : dx2 (fun a b ↦ U a b * Q a b) 0 0 = Real.pi * (1 / 4) := by
      rw [dx2_apply, h_ev_UQ.deriv_eq]
      have hd := (witness_inv_sq_hasDerivAt (x := 0) zero_lt_one).const_mul Real.pi
      rw [hd.deriv]
      norm_num
    have hA0 : A 0 0 = 4 * Real.pi := by dsimp [A, R]; ring
    have hQ0 : Q 0 0 = Real.pi := by dsimp [Q, A, U, R]; ring
    have hQA0 : Q 0 0 / A 0 0 = 1 / 4 := by
      rw [hQ0, hA0]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [hdt_Q0, hdx_UQ0, hQA0, hA0, hR0, hdφ0, hdx0, hdxx0, hdxxx0]
    intro heq
    have hpi_eq : Real.pi = 1 := by linarith
    linarith [Real.two_le_pi]
  · intro hsys
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hm⟩ := hsys.2.2 (-1) 0 (by simp [Ω])
    obtain ⟨hdx1, hdxx1, hdxxx1⟩ := witnessR_derivs (-1) 0
    have hdt_UR2_1 : dt2 (fun a b ↦ U a b * R a b ^ 2) (-1) 0 = 0 :=
      dt2_const_snd (fun _ _ ↦ rfl) (-1) 0
    have hdx_U2R2_1 : dx2 (fun a b ↦ U a b ^ 2 * R a b ^ 2) (-1) 0 = 2 / 27 := by
      rw [dx2_apply, (witness_u2r2_eventuallyEq (x := -1) (by norm_num)).deriv_eq,
        (witness_inv_sq_hasDerivAt (x := -1) (by norm_num)).deriv]
      norm_num
    have hR1 : R (-1) 0 = 3 := by dsimp [R]; norm_num
    have hU1 : U (-1) 0 = 1 / 9 := by dsimp [U]; norm_num
    rw [hdt_UR2_1, hdx_U2R2_1, hR1, hU1, hdφ0, hdx1, hdxx1, hdxxx1] at hm
    norm_num at hm

end ShapeFactorAndAveragedFlow

/-! ### 2. Second Lie Derivative at `S₂` -/

section SecondLieDerivativeS2

/-- Exact value `γ^2 + β * γ + γ + β - α` of the second Lie derivative `F₁² H` at the upper
tangency point `S₂ = ((β + γ) / α - 1, 1)`. -/
def trueSecondLieMinus (p : BiochemicalParams) : ℝ :=
  p.γ ^ 2 + p.β * p.γ + p.γ + p.β - p.α

theorem trueSecondLieMinus_def (p : BiochemicalParams) :
    trueSecondLieMinus p = p.γ ^ 2 + p.β * p.γ + p.γ + p.β - p.α := rfl

@[simp, grind =]
theorem trueSecondLieMinus_apply (p : BiochemicalParams) :
    trueSecondLieMinus p = p.γ ^ 2 + p.β * p.γ + p.γ + p.β - p.α := rfl

/-- Printed value `β^2 + β * γ + γ + β - α` for `F₁² H(S₂)` in the source text, replacing the
leading `γ^2` term by `β^2`. -/
def paperSecondLieMinus (p : BiochemicalParams) : ℝ :=
  p.β ^ 2 + p.β * p.γ + p.γ + p.β - p.α

theorem paperSecondLieMinus_def (p : BiochemicalParams) :
    paperSecondLieMinus p = p.β ^ 2 + p.β * p.γ + p.γ + p.β - p.α := rfl

@[simp, grind =]
theorem paperSecondLieMinus_apply (p : BiochemicalParams) :
    paperSecondLieMinus p = p.β ^ 2 + p.β * p.γ + p.γ + p.β - p.α := rfl

/-- First Lie derivative `F₁ H(N, C) = -α * (N + 1) * C + β` of `switchingFn` along
`fieldMinus p`. -/
theorem firstLieDeriv_fieldMinus_switchingFn (p : BiochemicalParams) (x : ℝ × ℝ) :
    fderiv ℝ switchingFn x (fieldMinus p x) = -p.α * (x.1 + 1) * x.2 + p.β := by
  have hfun : switchingFn = fun q : ℝ × ℝ ↦ q.2 - 1 := funext switchingFn_apply
  rw [hfun]
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 - 1) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    simpa using (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.sub_const (1 : ℝ)
  rw [hd.fderiv, ContinuousLinearMap.coe_snd', fieldMinus_apply]

/-- Second Lie derivative `F₁² H(N, C)` of `switchingFn` along `fieldMinus p`. -/
theorem secondLieDeriv_fieldMinus_switchingFn (p : BiochemicalParams) (x : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ fderiv ℝ switchingFn q (fieldMinus p q)) x (fieldMinus p x) =
      p.α ^ 2 * x.1 ^ 2 * x.2 + 2 * p.α ^ 2 * x.1 * x.2 + p.α * x.1 * x.2 +
        p.α ^ 2 * x.2 - p.α * p.β * x.1 - p.α * p.β := by
  have hfun : (fun q ↦ fderiv ℝ switchingFn q (fieldMinus p q)) =
      fun q : ℝ × ℝ ↦ -p.α * (q.1 + 1) * q.2 + p.β :=
    funext (firstLieDeriv_fieldMinus_switchingFn p)
  rw [hfun]
  let π₁ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₂ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ -p.α * (q.1 + 1)) ((-p.α) • π₁) x :=
    (π₁.hasFDerivAt.add_const (1 : ℝ)).const_mul (-p.α)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ -p.α * (q.1 + 1) * q.2 + p.β)
      ((-p.α * (x.1 + 1)) • π₂ + x.2 • ((-p.α) • π₁)) x :=
    (h1.mul π₂.hasFDerivAt).add_const p.β
  rw [h2.fderiv]
  simp only [π₁, π₂, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, fieldMinus_apply]
  ring

/-- Exact evaluation of `F₁² H` at `S₂ = ((β + γ) / α - 1, 1)` for arbitrary
`p : BiochemicalParams`. -/
theorem secondLieMinus_at_S2 (p : BiochemicalParams) :
    let S₂ : ℝ × ℝ := ((p.β + p.γ) / p.α - 1, (1 : ℝ))
    p.α ^ 2 * S₂.1 ^ 2 * S₂.2 + 2 * p.α ^ 2 * S₂.1 * S₂.2 + p.α * S₂.1 * S₂.2 +
      p.α ^ 2 * S₂.2 - p.α * p.β * S₂.1 - p.α * p.β = trueSecondLieMinus p := by
  intro S₂
  have hα : p.α ≠ 0 := p.α_ne_zero
  rw [trueSecondLieMinus_apply]
  dsimp only [S₂]
  field_simp [hα]
  ring

/-- In `OscillationRegime p`, `0 < trueSecondLieMinus p` holds universally, preserving invisibility
of `S₂` for `F₁`. -/
theorem trueSecondLieMinus_pos_of_oscillationRegime {p : BiochemicalParams}
    (hp : OscillationRegime p) : 0 < trueSecondLieMinus p := by
  obtain ⟨hαβ, _⟩ := oscillationRegime_iff_algebraic.mp hp
  rw [trueSecondLieMinus_apply]
  nlinarith [p.γ_pos, p.β_pos]

/-- Quantitative witness at `physiologicalParams`: `OscillationRegime physiologicalParams` holds,
`trueSecondLieMinus physiologicalParams = 36.3848` while
`paperSecondLieMinus physiologicalParams = 64.1088`, and
`0 < trueSecondLieMinus physiologicalParams`. -/
theorem erratum_secondLie_S2_witness :
    let p : BiochemicalParams := physiologicalParams
    OscillationRegime p ∧
      trueSecondLieMinus p = 36.3848 ∧
      paperSecondLieMinus p = 64.1088 ∧
      trueSecondLieMinus p ≠ paperSecondLieMinus p ∧
      0 < trueSecondLieMinus p := by
  intro p
  refine ⟨physiologicalParams_oscillationRegime, ?_, ?_, ?_,
    trueSecondLieMinus_pos_of_oscillationRegime physiologicalParams_oscillationRegime⟩
  · rw [trueSecondLieMinus_apply]
    simp only [p, physiologicalParams_α, physiologicalParams_β, physiologicalParams_γ]
    norm_num
  · rw [paperSecondLieMinus_apply]
    simp only [p, physiologicalParams_α, physiologicalParams_β, physiologicalParams_γ]
    norm_num
  · rw [trueSecondLieMinus_apply, paperSecondLieMinus_apply]
    simp only [p, physiologicalParams_α, physiologicalParams_β, physiologicalParams_γ]
    norm_num

end SecondLieDerivativeS2

/-! ### 3. Upper-Branch Orbit Integral Scaling -/

section UpperBranchOrbitScaling

/-- Literal upper-branch orbit formula printed in the paper, omitting the `1 / (ζ - N₀)` factor in
front of the integral. -/
noncomputable def paperLiteralUpperBranchC (p : BiochemicalParams) (N₀ N : ℝ) : ℝ :=
  Real.exp (p.α * (N - N₀)) * ((p.ζ - N) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1)) *
    (1 + (p.β + p.γ) * ∫ s in N₀..N,
      ((p.ζ - s) / (p.ζ - N₀)) ^ (-p.α * (p.ζ + 1) - 1) * Real.exp (-p.α * (s - N₀)))

theorem paperLiteralUpperBranchC_def (p : BiochemicalParams) (N₀ N : ℝ) :
    paperLiteralUpperBranchC p N₀ N =
      Real.exp (p.α * (N - N₀)) * ((p.ζ - N) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1)) *
        (1 + (p.β + p.γ) * ∫ s in N₀..N,
          ((p.ζ - s) / (p.ζ - N₀)) ^ (-p.α * (p.ζ + 1) - 1) *
            Real.exp (-p.α * (s - N₀))) := rfl

@[simp, grind =]
theorem paperLiteralUpperBranchC_apply (p : BiochemicalParams) (N₀ N : ℝ) :
    paperLiteralUpperBranchC p N₀ N =
      Real.exp (p.α * (N - N₀)) * ((p.ζ - N) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1)) *
        (1 + (p.β + p.γ) * ∫ s in N₀..N,
          ((p.ζ - s) / (p.ζ - N₀)) ^ (-p.α * (p.ζ + 1) - 1) *
            Real.exp (-p.α * (s - N₀))) := rfl

/-- Repaired upper-branch orbit formula solving the upper-branch ODE with initial value
`C(N₀) = 1`, including the `1 / (ζ - N₀)` factor in front of the integral. -/
noncomputable def repairedUpperBranchC (p : BiochemicalParams) (N₀ N : ℝ) : ℝ :=
  Real.exp (p.α * (N - N₀)) * ((p.ζ - N) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1)) *
    (1 + ((p.β + p.γ) / (p.ζ - N₀)) * ∫ s in N₀..N,
      ((p.ζ - s) / (p.ζ - N₀)) ^ (-p.α * (p.ζ + 1) - 1) * Real.exp (-p.α * (s - N₀)))

theorem repairedUpperBranchC_def (p : BiochemicalParams) (N₀ N : ℝ) :
    repairedUpperBranchC p N₀ N =
      Real.exp (p.α * (N - N₀)) * ((p.ζ - N) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1)) *
        (1 + ((p.β + p.γ) / (p.ζ - N₀)) * ∫ s in N₀..N,
          ((p.ζ - s) / (p.ζ - N₀)) ^ (-p.α * (p.ζ + 1) - 1) *
            Real.exp (-p.α * (s - N₀))) := rfl

@[simp, grind =]
theorem repairedUpperBranchC_apply (p : BiochemicalParams) (N₀ N : ℝ) :
    repairedUpperBranchC p N₀ N =
      Real.exp (p.α * (N - N₀)) * ((p.ζ - N) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1)) *
        (1 + ((p.β + p.γ) / (p.ζ - N₀)) * ∫ s in N₀..N,
          ((p.ζ - s) / (p.ζ - N₀)) ^ (-p.α * (p.ζ + 1) - 1) *
            Real.exp (-p.α * (s - N₀))) := rfl

/-- Initial condition `repairedUpperBranchC p N₀ N₀ = 1` for `N₀ < p.ζ`. -/
theorem repairedUpperBranchC_self (p : BiochemicalParams) {N₀ : ℝ} (hN₀ : N₀ < p.ζ) :
    repairedUpperBranchC p N₀ N₀ = 1 := by
  have hd : p.ζ - N₀ ≠ 0 := (sub_pos.mpr hN₀).ne'
  rw [repairedUpperBranchC_apply, sub_self, mul_zero, Real.exp_zero, div_self hd, Real.one_rpow,
    intervalIntegral.integral_same, mul_zero, add_zero, mul_one, mul_one]

private noncomputable def upperBranchKernel (p : BiochemicalParams) (N₀ s : ℝ) : ℝ :=
  ((p.ζ - s) / (p.ζ - N₀)) ^ (-p.α * (p.ζ + 1) - 1) * Real.exp (-p.α * (s - N₀))

private noncomputable def upperBranchWithC (p : BiochemicalParams) (c N₀ N : ℝ) : ℝ :=
  Real.exp (p.α * (N - N₀)) * ((p.ζ - N) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1)) *
    (1 + c * ∫ s in N₀..N, upperBranchKernel p N₀ s)

private lemma upperBranchRatio_pos {ζ N₀ s : ℝ} (hN₀ : N₀ < ζ) (hs : s < ζ) :
    0 < (ζ - s) / (ζ - N₀) :=
  div_pos (sub_pos.mpr hs) (sub_pos.mpr hN₀)

private lemma upperBranchRatio_continuous (ζ N₀ : ℝ) :
    Continuous (fun s : ℝ ↦ (ζ - s) / (ζ - N₀)) :=
  (continuous_const.sub continuous_id).div_const (ζ - N₀)

private lemma upperBranchKernel_continuousOn (p : BiochemicalParams) {N₀ : ℝ}
    (hN₀ : N₀ < p.ζ) : ContinuousOn (upperBranchKernel p N₀) (Set.Iio p.ζ) := by
  refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
  exact (upperBranchRatio_continuous p.ζ N₀).continuousOn.rpow_const
    (fun s hs ↦ Or.inl (upperBranchRatio_pos hN₀ hs).ne')

private lemma upperBranchKernel_intervalIntegrable (p : BiochemicalParams) {N₀ N : ℝ}
    (hN₀ : N₀ < p.ζ) (hN : N < p.ζ) :
    IntervalIntegrable (upperBranchKernel p N₀) volume N₀ N := by
  refine ((upperBranchKernel_continuousOn p hN₀).mono ?_).intervalIntegrable
  intro s hs
  exact lt_of_le_of_lt hs.2 (max_lt hN₀ hN)

private lemma upperBranchWithC_hasDerivAt (p : BiochemicalParams) (c : ℝ) {N₀ N : ℝ}
    (hN₀ : N₀ < p.ζ) (hN : N < p.ζ) :
    HasDerivAt (upperBranchWithC p c N₀)
      ((-p.α * (N + 1) * upperBranchWithC p c N₀ N + c * (p.ζ - N₀)) / (p.ζ - N)) N := by
  have hd_ne : p.ζ - N₀ ≠ 0 := (sub_pos.mpr hN₀).ne'
  have hN_ne : p.ζ - N ≠ 0 := (sub_pos.mpr hN).ne'
  have hu_pos : 0 < (p.ζ - N) / (p.ζ - N₀) := upperBranchRatio_pos hN₀ hN
  have hu : HasDerivAt (fun x : ℝ ↦ (p.ζ - x) / (p.ζ - N₀)) (-1 / (p.ζ - N₀)) N := by
    simpa [sub_eq_add_neg, div_eq_mul_inv] using
      ((hasDerivAt_const N p.ζ).fun_sub (hasDerivAt_id N)).div_const (p.ζ - N₀)
  have hpw := hu.rpow_const (p := p.α * (p.ζ + 1)) (Or.inl hu_pos.ne')
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (p.α * (x - N₀)))
      (Real.exp (p.α * (N - N₀)) * p.α) N := by
    simpa using (((hasDerivAt_id N).sub_const N₀).const_mul p.α).exp
  have hint : HasDerivAt (fun x ↦ ∫ s in N₀..x, upperBranchKernel p N₀ s)
      (upperBranchKernel p N₀ N) N :=
    intervalIntegral.integral_hasDerivAt_right
      (upperBranchKernel_intervalIntegrable p hN₀ hN)
      ((upperBranchKernel_continuousOn p hN₀).stronglyMeasurableAtFilter isOpen_Iio N hN)
      ((upperBranchKernel_continuousOn p hN₀).continuousAt (Iio_mem_nhds hN))
  have hprod := (hexp.mul hpw).mul ((hint.const_mul c).const_add 1)
  refine hprod.congr_deriv ?_
  have hrpow2 : ((p.ζ - N) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1)) *
      ((p.ζ - N) / (p.ζ - N₀)) ^ (-p.α * (p.ζ + 1) - 1) =
      ((p.ζ - N) / (p.ζ - N₀)) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hu_pos]
    ring_nf
  have hexp_inv : Real.exp (p.α * (N - N₀)) * Real.exp (-p.α * (N - N₀)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hrpow_neg1 : ((p.ζ - N) / (p.ζ - N₀)) ^ (-1 : ℝ) = (p.ζ - N₀) / (p.ζ - N) := by
    rw [Real.rpow_neg_one, inv_div]
  have h_term1 : ((p.ζ - N) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1) - 1) =
      ((p.ζ - N) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1)) * ((p.ζ - N₀) / (p.ζ - N)) := by
    rw [← hrpow_neg1, ← Real.rpow_add hu_pos, ← sub_eq_add_neg]
  have h_term2 :
      ((fun x : ℝ ↦ Real.exp (p.α * (x - N₀))) *
          fun y : ℝ ↦ ((p.ζ - y) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1))) N *
        (c * (((p.ζ - N) / (p.ζ - N₀)) ^ (-p.α * (p.ζ + 1) - 1) *
          Real.exp (-p.α * (N - N₀)))) = c * ((p.ζ - N₀) / (p.ζ - N)) := by
    calc ((fun x : ℝ ↦ Real.exp (p.α * (x - N₀))) *
            fun y : ℝ ↦ ((p.ζ - y) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1))) N *
          (c * (((p.ζ - N) / (p.ζ - N₀)) ^ (-p.α * (p.ζ + 1) - 1) *
            Real.exp (-p.α * (N - N₀))))
        = c * (Real.exp (p.α * (N - N₀)) * Real.exp (-p.α * (N - N₀))) *
            (((p.ζ - N) / (p.ζ - N₀)) ^ (p.α * (p.ζ + 1)) *
              ((p.ζ - N) / (p.ζ - N₀)) ^ (-p.α * (p.ζ + 1) - 1)) := by
          dsimp
          ring
      _ = c * ((p.ζ - N₀) / (p.ζ - N)) := by
          rw [hexp_inv, hrpow2, hrpow_neg1, mul_one]
  dsimp only [upperBranchWithC, upperBranchKernel]
  rw [h_term1, h_term2]
  field_simp [hd_ne, hN_ne]
  ring

/-- Derivative of the literal printed upper-branch formula `paperLiteralUpperBranchC` for
`N₀ < p.ζ` and `N < p.ζ`. -/
theorem paperLiteralUpperBranchC_hasDerivAt (p : BiochemicalParams) {N₀ N : ℝ}
    (hN₀ : N₀ < p.ζ) (hN : N < p.ζ) :
    HasDerivAt (paperLiteralUpperBranchC p N₀)
      ((-p.α * (N + 1) * paperLiteralUpperBranchC p N₀ N +
        (p.β + p.γ) * (p.ζ - N₀)) / (p.ζ - N)) N :=
  upperBranchWithC_hasDerivAt p (p.β + p.γ) hN₀ hN

/-- Derivative of the repaired upper-branch formula `repairedUpperBranchC` for `N₀ < p.ζ` and
`N < p.ζ`, showing it solves the upper-branch ODE. -/
theorem repairedUpperBranchC_hasDerivAt (p : BiochemicalParams) {N₀ N : ℝ}
    (hN₀ : N₀ < p.ζ) (hN : N < p.ζ) :
    HasDerivAt (repairedUpperBranchC p N₀)
      ((-p.α * (N + 1) * repairedUpperBranchC p N₀ N + p.β + p.γ) / (p.ζ - N)) N := by
  have hd : p.ζ - N₀ ≠ 0 := (sub_pos.mpr hN₀).ne'
  have h := upperBranchWithC_hasDerivAt p ((p.β + p.γ) / (p.ζ - N₀)) hN₀ hN
  refine h.congr_deriv ?_
  dsimp only [upperBranchWithC, upperBranchKernel]
  rw [← repairedUpperBranchC_apply]
  field_simp [hd]
  ring

private lemma integral_upperBranchRatio_rpow {ζ N₀ a b k : ℝ}
    (hN₀ : N₀ < ζ) (hk : 0 < k) (ha : a < ζ) (hb : b < ζ) :
    ∫ s in a..b, ((ζ - s) / (ζ - N₀)) ^ (-k - 1) =
      ((ζ - N₀) / k) * (((ζ - b) / (ζ - N₀)) ^ (-k) - ((ζ - a) / (ζ - N₀)) ^ (-k)) := by
  set d := ζ - N₀
  have hd_pos : 0 < d := sub_pos.mpr hN₀
  have h_deriv : ∀ s ∈ [[a, b]],
      HasDerivAt (fun x : ℝ ↦ (d / k) * ((ζ - x) / d) ^ (-k))
        (((ζ - s) / d) ^ (-k - 1)) s := by
    intro s hs
    have hs_lt : s < ζ := lt_of_le_of_lt hs.2 (max_lt ha hb)
    have hu_pos : 0 < (ζ - s) / d := upperBranchRatio_pos hN₀ hs_lt
    have hu : HasDerivAt (fun x : ℝ ↦ (ζ - x) / d) (-1 / d) s := by
      simpa [sub_eq_add_neg, div_eq_mul_inv] using
        ((hasDerivAt_const s ζ).fun_sub (hasDerivAt_id s)).div_const d
    have hpw := (hu.rpow_const (p := -k) (Or.inl hu_pos.ne')).const_mul (d / k)
    refine hpw.congr_deriv ?_
    have hd_ne : d ≠ 0 := hd_pos.ne'
    have hk_ne : k ≠ 0 := hk.ne'
    field_simp
  have hint : IntervalIntegrable (fun s : ℝ ↦ ((ζ - s) / d) ^ (-k - 1)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (upperBranchRatio_continuous ζ N₀).continuousOn.rpow_const
      (fun s hs ↦ Or.inl (upperBranchRatio_pos hN₀ (lt_of_le_of_lt hs.2 (max_lt ha hb))).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv hint]
  ring

private lemma upperBranchRatio_rpow_tendsto_zero {ζ N₀ k : ℝ} (hk : 0 < k) :
    Tendsto (fun N : ℝ ↦ ((ζ - N) / (ζ - N₀)) ^ k) (𝓝[<] ζ) (𝓝 0) := by
  have h_lim : Tendsto (fun N : ℝ ↦ (ζ - N) / (ζ - N₀)) (𝓝[<] ζ) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun s : ℝ ↦ (ζ - s) / (ζ - N₀)) (Set.Iio ζ) ζ :=
      (upperBranchRatio_continuous ζ N₀).continuousWithinAt
    rwa [ContinuousWithinAt, sub_self, zero_div] at hc
  have hrpow : ContinuousAt (fun x : ℝ ↦ x ^ k) 0 :=
    Real.continuousAt_rpow_const 0 k (Or.inr hk.le)
  simpa [Function.comp_def, Real.zero_rpow hk.ne'] using hrpow.tendsto.comp h_lim

private lemma upperBranchRemainder_tendsto_zero (p : BiochemicalParams) {N₀ : ℝ}
    (hN₀ : N₀ < p.ζ) :
    let k := p.α * (p.ζ + 1)
    let d := p.ζ - N₀
    let u : ℝ → ℝ := fun s ↦ (p.ζ - s) / d
    let h : ℝ → ℝ := fun s ↦ Real.exp (-p.α * (s - N₀)) - Real.exp (-p.α * d)
    Tendsto (fun N ↦ u N ^ k * ∫ s in N₀..N, u s ^ (-k - 1) * h s) (𝓝[<] p.ζ) (𝓝 0) := by
  intro k d u h
  have hk : 0 < k := p.α_mul_ζ_add_one_pos
  have hd : 0 < d := sub_pos.mpr hN₀
  have hu_tendsto : Tendsto (fun N ↦ u N ^ k) (𝓝[<] p.ζ) (𝓝 0) :=
    upperBranchRatio_rpow_tendsto_zero hk
  have hint_prod : ∀ a b, a < p.ζ → b < p.ζ →
      IntervalIntegrable (fun s ↦ u s ^ (-k - 1) * h s) volume a b := by
    intro a b ha hb
    refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_
      (Continuous.continuousOn (by fun_prop)))
    exact (upperBranchRatio_continuous p.ζ N₀).continuousOn.rpow_const
      (fun s hs ↦ Or.inl (upperBranchRatio_pos hN₀ (lt_of_le_of_lt hs.2 (max_lt ha hb))).ne')
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hh_cont : Continuous h := by fun_prop
  have hh_zeta : h p.ζ = 0 := by simp [h, d]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hh_cont.continuousAt
    (ε * k / (2 * d)) (by positivity)
  set N₁ := max N₀ (p.ζ - δ₁ / 2)
  have hN₀N₁ : N₀ ≤ N₁ := le_max_left _ _
  have hN₁_lt : N₁ < p.ζ := max_lt hN₀ (by linarith)
  set M := ‖∫ s in N₀..N₁, u s ^ (-k - 1) * h s‖
  have h_ball : {N : ℝ | dist (u N ^ k) 0 < ε / (2 * (M + 1))} ∈ 𝓝[<] p.ζ :=
    hu_tendsto (Metric.ball_mem_nhds 0 (by positivity))
  have h_inter : Set.Ioo N₁ p.ζ ∩
      {N : ℝ | dist (u N ^ k) 0 < ε / (2 * (M + 1))} ∈ 𝓝[<] p.ζ :=
    Filter.inter_mem (Ioo_mem_nhdsLT hN₁_lt) h_ball
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp h_inter
  refine ⟨δ, hδ_pos, fun N hN_lt hN_dist ↦ ?_⟩
  obtain ⟨⟨hN₁N, _⟩, huN_small⟩ := hδ ⟨hN_dist, hN_lt⟩
  have huN_pos : 0 < u N := upperBranchRatio_pos hN₀ hN_lt
  have huNk_pos : 0 < u N ^ k := Real.rpow_pos_of_pos huN_pos k
  have hadj : ∫ s in N₀..N, u s ^ (-k - 1) * h s =
      (∫ s in N₀..N₁, u s ^ (-k - 1) * h s) + (∫ s in N₁..N, u s ^ (-k - 1) * h s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_prod N₀ N₁ hN₀ hN₁_lt) (hint_prod N₁ N hN₁_lt hN_lt)).symm
  rw [hadj, mul_add, Real.dist_eq, sub_zero]
  have h_part1 : ‖u N ^ k * ∫ s in N₀..N₁, u s ^ (-k - 1) * h s‖ < ε / 2 := by
    rw [norm_mul, Real.norm_of_nonneg huNk_pos.le]
    have huNk_lt : u N ^ k < ε / (2 * (M + 1)) := by
      simpa [Real.dist_eq, abs_of_pos huNk_pos] using huN_small
    by_cases hM : 0 < M
    · calc u N ^ k * M
          < (ε / (2 * (M + 1))) * M := mul_lt_mul_of_pos_right huNk_lt hM
        _ ≤ ε / 2 := by
          have hM1 : 0 < M + 1 := by positivity
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    · have hM0 : M = 0 := le_antisymm (not_lt.mp hM) (norm_nonneg _)
      change u N ^ k * M < ε / 2
      rw [hM0, mul_zero]
      positivity
  have h_part2 : ‖u N ^ k * ∫ s in N₁..N, u s ^ (-k - 1) * h s‖ ≤ ε / 2 := by
    rw [norm_mul, Real.norm_of_nonneg huNk_pos.le]
    have hbound : ∀ s ∈ Set.Icc N₁ N,
        ‖u s ^ (-k - 1) * h s‖ ≤ (ε * k / (2 * d)) * u s ^ (-k - 1) := by
      intro s hs
      have hs_lt : s < p.ζ := lt_of_le_of_lt hs.2 hN_lt
      have hus_pos : 0 < u s := upperBranchRatio_pos hN₀ hs_lt
      have hus_pow_pos : 0 < u s ^ (-k - 1) := Real.rpow_pos_of_pos hus_pos _
      have hs_dist : dist s p.ζ < δ₁ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs_lt)]
        have hN₁_ge : p.ζ - δ₁ / 2 ≤ N₁ := le_max_right _ _
        linarith [hs.1]
      have hhs_le : ‖h s‖ ≤ ε * k / (2 * d) := by
        simpa [Real.dist_eq, hh_zeta] using (hδ₁ hs_dist).le
      rw [norm_mul, Real.norm_of_nonneg hus_pow_pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_right hhs_le hus_pow_pos.le
    have hint_rhs : IntervalIntegrable (fun s ↦ (ε * k / (2 * d)) * u s ^ (-k - 1))
        volume N₁ N := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.const_mul ?_ _)
      exact (upperBranchRatio_continuous p.ζ N₀).continuousOn.rpow_const
        (fun s hs ↦ Or.inl (upperBranchRatio_pos hN₀
          (lt_of_le_of_lt hs.2 (max_lt hN₁_lt hN_lt))).ne')
    have hint_le : ‖∫ s in N₁..N, u s ^ (-k - 1) * h s‖ ≤
        ∫ s in N₁..N, (ε * k / (2 * d)) * u s ^ (-k - 1) := by
      refine (intervalIntegral.norm_integral_le_integral_norm hN₁N.le).trans ?_
      exact intervalIntegral.integral_mono_on hN₁N.le
        (hint_prod N₁ N hN₁_lt hN_lt).norm hint_rhs hbound
    have hint_eval : ∫ s in N₁..N, (ε * k / (2 * d)) * u s ^ (-k - 1) =
        (ε / 2) * (u N ^ (-k) - u N₁ ^ (-k)) := by
      rw [intervalIntegral.integral_const_mul,
        integral_upperBranchRatio_rpow hN₀ hk hN₁_lt hN_lt]
      dsimp only [d, u]
      field_simp [hd.ne', hk.ne']
    have hN₁_pos : 0 < u N₁ := upperBranchRatio_pos hN₀ hN₁_lt
    have hN₁_nonneg : 0 ≤ u N₁ ^ (-k) := (Real.rpow_pos_of_pos hN₁_pos (-k)).le
    have hint_le' : ‖∫ s in N₁..N, u s ^ (-k - 1) * h s‖ ≤ (ε / 2) * u N ^ (-k) := by
      refine hint_le.trans ?_
      rw [hint_eval]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hN₁_nonneg) (by positivity)
    calc u N ^ k * ‖∫ s in N₁..N, u s ^ (-k - 1) * h s‖
        ≤ u N ^ k * ((ε / 2) * u N ^ (-k)) :=
          mul_le_mul_of_nonneg_left hint_le' huNk_pos.le
      _ = (ε / 2) * (u N ^ k * u N ^ (-k)) := by ring
      _ = ε / 2 := by rw [← Real.rpow_add huN_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  simpa [Real.norm_eq_abs, add_halves] using
    (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le h_part1 h_part2)

private lemma upperBranchWithC_tendsto_zeta (p : BiochemicalParams) (c : ℝ) {N₀ : ℝ}
    (hN₀ : N₀ < p.ζ) :
    Tendsto (upperBranchWithC p c N₀) (𝓝[<] p.ζ)
      (𝓝 (c * (p.ζ - N₀) / (p.α * (p.ζ + 1)))) := by
  set k := p.α * (p.ζ + 1)
  set d := p.ζ - N₀
  let u : ℝ → ℝ := fun s ↦ (p.ζ - s) / d
  let h : ℝ → ℝ := fun s ↦ Real.exp (-p.α * (s - N₀)) - Real.exp (-p.α * d)
  have hk : 0 < k := p.α_mul_ζ_add_one_pos
  have hd : 0 < d := sub_pos.mpr hN₀
  have h_eq : Set.EqOn (upperBranchWithC p c N₀)
      (fun N ↦ Real.exp (p.α * (N - N₀)) *
        (u N ^ k + c * (Real.exp (-p.α * d) * (d / k) * (1 - u N ^ k) +
          u N ^ k * ∫ s in N₀..N, u s ^ (-k - 1) * h s))) (Set.Iio p.ζ) := by
    intro N (hN : N < p.ζ)
    have huN_pos : 0 < u N := upperBranchRatio_pos hN₀ hN
    have hint1 : IntervalIntegrable (fun s ↦ Real.exp (-p.α * d) * u s ^ (-k - 1))
        volume N₀ N := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.const_mul ?_ _)
      exact (upperBranchRatio_continuous p.ζ N₀).continuousOn.rpow_const
        (fun s hs ↦ Or.inl (upperBranchRatio_pos hN₀ (lt_of_le_of_lt hs.2 (max_lt hN₀ hN))).ne')
    have hint2 : IntervalIntegrable (fun s ↦ u s ^ (-k - 1) * h s) volume N₀ N := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_
        (Continuous.continuousOn (by fun_prop)))
      exact (upperBranchRatio_continuous p.ζ N₀).continuousOn.rpow_const
        (fun s hs ↦ Or.inl (upperBranchRatio_pos hN₀ (lt_of_le_of_lt hs.2 (max_lt hN₀ hN))).ne')
    have h_split : ∫ s in N₀..N, upperBranchKernel p N₀ s =
        Real.exp (-p.α * d) * ((d / k) * (u N ^ (-k) - 1)) +
          ∫ s in N₀..N, u s ^ (-k - 1) * h s := by
      have hexp_k : -p.α * (p.ζ + 1) - 1 = -k - 1 := by ring
      have hcongr : ∫ s in N₀..N, upperBranchKernel p N₀ s =
          ∫ s in N₀..N, (Real.exp (-p.α * d) * u s ^ (-k - 1) + u s ^ (-k - 1) * h s) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [upperBranchKernel, u, h, d]
        rw [hexp_k]
        ring
      rw [hcongr, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
        integral_upperBranchRatio_rpow hN₀ hk hN₀ hN]
      have hu0 : (p.ζ - N₀) / (p.ζ - N₀) = 1 := div_self hd.ne'
      rw [show (p.ζ - N₀) / d = 1 from hu0, Real.one_rpow]
    dsimp only [upperBranchWithC]
    rw [h_split]
    have hpow_cancel : u N ^ k * u N ^ (-k) = 1 := by
      rw [← Real.rpow_add huN_pos, add_neg_cancel, Real.rpow_zero]
    calc Real.exp (p.α * (N - N₀)) * u N ^ k *
          (1 + c * (Real.exp (-p.α * d) * ((d / k) * (u N ^ (-k) - 1)) +
            ∫ s in N₀..N, u s ^ (-k - 1) * h s))
        = Real.exp (p.α * (N - N₀)) *
            (u N ^ k + c * (Real.exp (-p.α * d) * (d / k) * (u N ^ k * u N ^ (-k) - u N ^ k) +
              u N ^ k * ∫ s in N₀..N, u s ^ (-k - 1) * h s)) := by ring
      _ = _ := by rw [hpow_cancel]
  have hu_tendsto : Tendsto (fun N ↦ u N ^ k) (𝓝[<] p.ζ) (𝓝 0) :=
    upperBranchRatio_rpow_tendsto_zero hk
  have hexp_tendsto : Tendsto (fun N ↦ Real.exp (p.α * (N - N₀)))
      (𝓝[<] p.ζ) (𝓝 (Real.exp (p.α * d))) := by
    have hcont : Continuous (fun N : ℝ ↦ Real.exp (p.α * (N - N₀))) := by fun_prop
    exact hcont.continuousWithinAt
  have hrem_tendsto := upperBranchRemainder_tendsto_zero p hN₀
  have h_inner : Tendsto
      (fun N ↦ Real.exp (-p.α * d) * (d / k) * (1 - u N ^ k) +
        u N ^ k * ∫ s in N₀..N, u s ^ (-k - 1) * h s)
      (𝓝[<] p.ζ) (𝓝 (Real.exp (-p.α * d) * (d / k) * (1 - 0) + 0)) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub hu_tendsto)).add hrem_tendsto
  have h_prod := hexp_tendsto.mul (hu_tendsto.add (h_inner.const_mul c))
  change Tendsto (upperBranchWithC p c N₀) (𝓝[<] p.ζ) (𝓝 (c * d / k))
  refine (h_prod.congr' (eventuallyEq_nhdsWithin_of_eqOn fun N hN ↦ (h_eq hN).symm)).trans ?_
  have hexp_one : Real.exp (p.α * d) * Real.exp (-p.α * d) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have h_lim_eq :
      Real.exp (p.α * d) * (0 + c * (Real.exp (-p.α * d) * (d / k) * (1 - 0) + 0)) =
        c * d / k := by
    calc Real.exp (p.α * d) * (0 + c * (Real.exp (-p.α * d) * (d / k) * (1 - 0) + 0))
        = (Real.exp (p.α * d) * Real.exp (-p.α * d)) * (c * d / k) := by ring
      _ = c * d / k := by rw [hexp_one, one_mul]
  rw [h_lim_eq]

/-- Left-hand limit of `paperLiteralUpperBranchC p N₀` as `N → p.ζ⁻` equals
`(p.β + p.γ) * (p.ζ - N₀) / (p.α * (p.ζ + 1))`. -/
theorem paperLiteralUpperBranchC_tendsto_zeta (p : BiochemicalParams) {N₀ : ℝ}
    (hN₀ : N₀ < p.ζ) :
    Tendsto (paperLiteralUpperBranchC p N₀) (𝓝[<] p.ζ)
      (𝓝 ((p.β + p.γ) * (p.ζ - N₀) / (p.α * (p.ζ + 1)))) :=
  upperBranchWithC_tendsto_zeta p (p.β + p.γ) hN₀

/-- Left-hand limit of `repairedUpperBranchC p N₀` as `N → p.ζ⁻` equals the virtual equilibrium
coordinate `(p.β + p.γ) / (p.α * (p.ζ + 1))`. -/
theorem repairedUpperBranchC_tendsto_zeta (p : BiochemicalParams) {N₀ : ℝ}
    (hN₀ : N₀ < p.ζ) :
    Tendsto (repairedUpperBranchC p N₀) (𝓝[<] p.ζ)
      (𝓝 ((p.β + p.γ) / (p.α * (p.ζ + 1)))) := by
  have hd : p.ζ - N₀ ≠ 0 := (sub_pos.mpr hN₀).ne'
  have h := upperBranchWithC_tendsto_zeta p ((p.β + p.γ) / (p.ζ - N₀)) hN₀
  rwa [div_mul_cancel₀ (p.β + p.γ) hd] at h

/-- Quantitative witness at `physiologicalParams`, `N₀ = 0.5`, and `N = 0.8`:
`repairedUpperBranchC p N₀` solves the exact upper-branch ODE, `paperLiteralUpperBranchC p N₀`
fails that ODE, and their left-hand limits as `N → p.ζ⁻` differ by the factor `p.ζ - N₀ = 0.57`.
-/
theorem erratum_paperLiteralUpperBranchC_witness :
    let p : BiochemicalParams := physiologicalParams
    let N₀ : ℝ := 0.5
    let N : ℝ := 0.8
    OscillationRegime p ∧ N₀ < p.ζ ∧ N < p.ζ ∧
      HasDerivAt (repairedUpperBranchC p N₀)
        ((-p.α * (N + 1) * repairedUpperBranchC p N₀ N + p.β + p.γ) / (p.ζ - N)) N ∧
      ¬ HasDerivAt (paperLiteralUpperBranchC p N₀)
        ((-p.α * (N + 1) * paperLiteralUpperBranchC p N₀ N + p.β + p.γ) / (p.ζ - N)) N ∧
      Tendsto (paperLiteralUpperBranchC p N₀) (𝓝[<] p.ζ)
        (𝓝 ((p.β + p.γ) * (p.ζ - N₀) / (p.α * (p.ζ + 1)))) ∧
      ((p.β + p.γ) * (p.ζ - N₀) / (p.α * (p.ζ + 1)) ≠
        (p.β + p.γ) / (p.α * (p.ζ + 1))) ∧
      Tendsto (repairedUpperBranchC p N₀) (𝓝[<] p.ζ)
        (𝓝 ((p.β + p.γ) / (p.α * (p.ζ + 1)))) := by
  intro p N₀ N
  have hN₀ : N₀ < p.ζ := by simp [p, N₀]; norm_num
  have hN : N < p.ζ := by simp [p, N]; norm_num
  refine ⟨physiologicalParams_oscillationRegime, hN₀, hN,
    repairedUpperBranchC_hasDerivAt p hN₀ hN, ?_,
    paperLiteralUpperBranchC_tendsto_zeta p hN₀, ?_,
    repairedUpperBranchC_tendsto_zeta p hN₀⟩
  · intro h_wrong
    have h_right := paperLiteralUpperBranchC_hasDerivAt p hN₀ hN
    have heq := h_right.unique h_wrong
    have hζN : p.ζ - N ≠ 0 := by simp [p, N]; norm_num
    have hnum : -p.α * (N + 1) * paperLiteralUpperBranchC p N₀ N + (p.β + p.γ) * (p.ζ - N₀) =
        -p.α * (N + 1) * paperLiteralUpperBranchC p N₀ N + p.β + p.γ :=
      div_left_inj₀ hζN |>.mp heq
    have hfac : (p.β + p.γ) * (p.ζ - N₀) = p.β + p.γ := by linarith
    simp only [p, N₀, physiologicalParams_β, physiologicalParams_γ, physiologicalParams_ζ] at hfac
    norm_num at hfac
  · simp only [p, N₀, physiologicalParams_α, physiologicalParams_β, physiologicalParams_γ,
      physiologicalParams_ζ]
    norm_num

end UpperBranchOrbitScaling

/-! ### 4. Velocity Profile Boundary, Biochemical Scaling, and Table 1/2 Witnesses -/

section VelocityAndBiochemicalErrata

/-- Counterexample witness for `Eq. (eqn:VelocityProfile)` (`main.tex:328`), which prints
`ψ(R) = 0` rather than the dimensionless boundary condition `ψ(1) = 0`: on `ψ = powerLawProfile 2`,
normalization holds (`ψ(1) = 0`) and on `(0, ∞)` `ψ R = 0 ↔ R = 1`, failing e.g. at `R = 2`. -/
theorem erratum_velocityProfile_boundary_witness :
    let ψ : ℝ → ℝ := powerLawProfile 2
    IsNormalizedVelocityProfile ψ ∧ ψ 1 = 0 ∧
      (∀ R : ℝ, 0 < R → (ψ R = 0 ↔ R = 1)) ∧ ψ 2 = -6 ∧ ψ 2 ≠ 0 := by
  intro ψ
  refine ⟨powerLawProfile_isNormalized (by norm_num : (1 : ℝ) < 2),
    by simp [ψ, powerLawProfile_apply], fun R hR ↦ ?_,
    by norm_num [ψ, powerLawProfile_apply], by norm_num [ψ, powerLawProfile_apply]⟩
  have hψ : ψ R = 2 * (1 - R ^ 2) := by
    change powerLawProfile 2 R = _
    rw [powerLawProfile_apply, Real.rpow_two]
    norm_num
  rw [hψ]
  constructor
  · intro h0
    have hsq : R ^ 2 = 1 := by linarith
    have hfac : (R - 1) * (R + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  · rintro rfl
    norm_num

/-- Literal dimensionless $\mathrm{Ca}^{2+}$ right-hand side printed in `main.tex:418`, placing
`heavisideStep (C - 1)` instead of `heavisideStep (C - Ctresh / Cshear)`. -/
noncomputable def paperLiteralScaledCaRHS (p : BiochemicalParams) (N C : ℝ) : ℝ :=
  -p.α * (1 + N) * C + p.β + p.γ * heavisideStep (C - 1)

theorem paperLiteralScaledCaRHS_def (p : BiochemicalParams) (N C : ℝ) :
    paperLiteralScaledCaRHS p N C = -p.α * (1 + N) * C + p.β + p.γ * heavisideStep (C - 1) :=
  rfl

@[simp, grind =] theorem paperLiteralScaledCaRHS_apply (p : BiochemicalParams) (N C : ℝ) :
    paperLiteralScaledCaRHS p N C = -p.α * (1 + N) * C + p.β + p.γ * heavisideStep (C - 1) :=
  rfl

/-- Literal dimensionless $\mathrm{NO}$ right-hand side printed in `main.tex:419`, placing
`heavisideStep (C - Ctresh / Cshear)` instead of `heavisideStep (C - 1)`. -/
noncomputable def paperLiteralScaledNORHS (d : DimensionalBiochemParams) (N C : ℝ) : ℝ :=
  -N + (nondimensionalize d).ζ * heavisideStep (C - d.Ctresh / d.Cshear)

theorem paperLiteralScaledNORHS_def (d : DimensionalBiochemParams) (N C : ℝ) :
    paperLiteralScaledNORHS d N C =
      -N + (nondimensionalize d).ζ * heavisideStep (C - d.Ctresh / d.Cshear) := rfl

@[simp, grind =] theorem paperLiteralScaledNORHS_apply (d : DimensionalBiochemParams) (N C : ℝ) :
    paperLiteralScaledNORHS d N C =
      -N + (nondimensionalize d).ζ * heavisideStep (C - d.Ctresh / d.Cshear) := rfl

/-- Repaired dimensionless $\mathrm{Ca}^{2+}$ right-hand side keeping the threshold at
`d.Ctresh / d.Cshear` for general `d.Ctresh, d.Cshear`. -/
noncomputable def repairedScaledCaRHS (d : DimensionalBiochemParams) (N C : ℝ) : ℝ :=
  -(nondimensionalize d).α * (1 + N) * C + (nondimensionalize d).β +
    (nondimensionalize d).γ * heavisideStep (C - d.Ctresh / d.Cshear)

theorem repairedScaledCaRHS_def (d : DimensionalBiochemParams) (N C : ℝ) :
    repairedScaledCaRHS d N C =
      -(nondimensionalize d).α * (1 + N) * C + (nondimensionalize d).β +
        (nondimensionalize d).γ * heavisideStep (C - d.Ctresh / d.Cshear) := rfl

@[simp, grind =] theorem repairedScaledCaRHS_apply (d : DimensionalBiochemParams) (N C : ℝ) :
    repairedScaledCaRHS d N C =
      -(nondimensionalize d).α * (1 + N) * C + (nondimensionalize d).β +
        (nondimensionalize d).γ * heavisideStep (C - d.Ctresh / d.Cshear) := rfl

/-- Repaired dimensionless $\mathrm{NO}$ right-hand side keeping the shear threshold at `1`. -/
noncomputable def repairedScaledNORHS (p : BiochemicalParams) (N C : ℝ) : ℝ :=
  -N + p.ζ * heavisideStep (C - 1)

theorem repairedScaledNORHS_def (p : BiochemicalParams) (N C : ℝ) :
    repairedScaledNORHS p N C = -N + p.ζ * heavisideStep (C - 1) := rfl

@[simp, grind =] theorem repairedScaledNORHS_apply (p : BiochemicalParams) (N C : ℝ) :
    repairedScaledNORHS p N C = -N + p.ζ * heavisideStep (C - 1) := rfl

private lemma heavisideStep_pos_mul {a u : ℝ} (ha : 0 < a) :
    heavisideStep (a * u) = heavisideStep u := by
  by_cases hu : u < 0
  · rw [heavisideStep_of_neg hu, heavisideStep_of_neg (mul_neg_of_pos_of_neg ha hu)]
  · have hu' : 0 ≤ u := not_lt.mp hu
    rw [heavisideStep_of_nonneg hu', heavisideStep_of_nonneg (mul_nonneg ha.le hu')]

/-- Exact nondimensionalization identity for `dimCaRHS` and arbitrary `d.Ctresh, d.Cshear`. -/
theorem dimCaRHS_eq_repairedScaledCaRHS (d : DimensionalBiochemParams) (N C : ℝ) :
    dimCaRHS d (d.m⁻¹ * N) (d.Cshear * C) =
      d.Cshear * d.kNOMinus * repairedScaledCaRHS d N C := by
  have hkNO : d.kNOMinus ≠ 0 := d.hkNOMinus.ne'
  have hCs : d.Cshear ≠ 0 := d.hCshear.ne'
  have hm : d.m ≠ 0 := d.hm.ne'
  have hmul : d.Cshear * C - d.Ctresh = d.Cshear * (C - d.Ctresh / d.Cshear) := by
    rw [mul_sub, mul_div_cancel₀ _ hCs]
  have hH : heavisideStep (d.Cshear * C - d.Ctresh) = heavisideStep (C - d.Ctresh / d.Cshear) := by
    rw [hmul]
    exact heavisideStep_pos_mul d.hCshear
  rw [dimCaRHS_apply, hH, repairedScaledCaRHS_apply, nondimensionalize_α, nondimensionalize_β,
    nondimensionalize_γ]
  field_simp [hkNO, hCs, hm]; ring

/-- Exact nondimensionalization identity for `dimNORHS` (`repairedScaledNORHS`). -/
theorem dimNORHS_eq_repairedScaledNORHS (d : DimensionalBiochemParams) (N C : ℝ) :
    dimNORHS d (d.m⁻¹ * N) (d.Cshear * C) =
      d.m⁻¹ * d.kNOMinus * repairedScaledNORHS (nondimensionalize d) N C :=
  dimNORHS_eq_scaledNORHS d N C

/-- Concrete counterexample witnessing the swapped Heaviside thresholds in `main.tex:418–420` when
`Ctresh = 0.5 ≠ 0.2 = Cshear` at `N = 0, C̃ = 1.5` (`C = 0.3`): literal Eq. `(418–420)` disagrees
with both `dimCaRHS` and `dimNORHS`, whereas `repairedScaled{Ca,NO}RHS` matches identically. -/
theorem erratum_alternativeScaling_swapped_heaviside_witness :
    let d : DimensionalBiochemParams :=
      { kNOMinus := 1, kNOPlus := 1, kCaMinus := 1, kCaPlus := 1,
        m := 1, R := 1, Rcrit := 1, τxx := 1, τref := 1,
        Cshear := 0.2, Ctresh := 0.5, S := fun _ ↦ 0,
        hkNOMinus := by norm_num, hkNOPlus := by norm_num, hkCaMinus := by norm_num,
        hkCaPlus := by norm_num, hm := by norm_num, hR := by norm_num, hRcrit := by norm_num,
        hτxx := by norm_num, hτref := by norm_num, hCshear := by norm_num,
        hCtresh := by norm_num, hS := le_rfl }
    dimCaRHS d (d.m⁻¹ * 0) (d.Cshear * 1.5) =
        d.Cshear * d.kNOMinus * repairedScaledCaRHS d 0 1.5 ∧
      dimCaRHS d (d.m⁻¹ * 0) (d.Cshear * 1.5) ≠
        d.Cshear * d.kNOMinus * paperLiteralScaledCaRHS (nondimensionalize d) 0 1.5 ∧
      dimNORHS d (d.m⁻¹ * 0) (d.Cshear * 1.5) =
        d.m⁻¹ * d.kNOMinus * repairedScaledNORHS (nondimensionalize d) 0 1.5 ∧
      dimNORHS d (d.m⁻¹ * 0) (d.Cshear * 1.5) ≠
        d.m⁻¹ * d.kNOMinus * paperLiteralScaledNORHS d 0 1.5 := by
  intro d
  refine ⟨dimCaRHS_eq_repairedScaledCaRHS d 0 1.5, ?_,
    dimNORHS_eq_repairedScaledNORHS d 0 1.5, ?_⟩
  · simp only [d, dimCaRHS_apply, paperLiteralScaledCaRHS_apply, nondimensionalize_α,
      nondimensionalize_β, nondimensionalize_γ]
    rw [heavisideStep_of_neg (by norm_num), heavisideStep_of_nonneg (by norm_num)]
    norm_num
  · simp only [d, dimNORHS_apply, paperLiteralScaledNORHS_apply, nondimensionalize_ζ]
    rw [heavisideStep_of_nonneg (by norm_num), heavisideStep_of_neg (by norm_num)]
    norm_num

/-- Quantitative discrepancy between Table 1 and Table 2 (`main.tex:437–462`): substituting Table 1
constants into Eq. `(427)` gives `ζ = 100 / 75.1 ≠ 1.07` (Table 2), though both parameter sets lie
in `OscillationRegime`. -/
theorem erratum_table1_table2_zeta_mismatch :
    (nondimensionalize physiologicalDimensionalParams).ζ = 100 / 75.1 ∧
      (nondimensionalize physiologicalDimensionalParams).ζ ≠ physiologicalParams.ζ ∧
      OscillationRegime (nondimensionalize physiologicalDimensionalParams) ∧
      OscillationRegime physiologicalParams := by
  have hζ : (nondimensionalize physiologicalDimensionalParams).ζ = 100 / 75.1 := by
    simp only [nondimensionalize_ζ, physiologicalDimensionalParams_kNOPlus,
      physiologicalDimensionalParams_m, physiologicalDimensionalParams_τxx,
      physiologicalDimensionalParams_τref, physiologicalDimensionalParams_kNOMinus]
    norm_num
  refine ⟨hζ, ?_, physiologicalDimensionalParams_oscillationRegime,
    physiologicalParams_oscillationRegime⟩
  rw [hζ, physiologicalParams_ζ]
  norm_num

end VelocityAndBiochemicalErrata

/-! ### 5. `P_{st}^+` Node, Tangency Transversality, Integrating Factor, and Poincaré Slope -/

section NodeTangencyAndCycleErrata

/-- Witness for `main.tex:773`: at `α = ζ + 1 = 3, ζ = 2`, the eigenvalues `-1` and `-α(ζ + 1) = -9`
are distinct and `trace^2 - 4 * det = 64 > 0` (stable node, NOT degenerate), whereas degenerate
coincidence `-1 = -α(ζ + 1)` holds iff `α = 1 / (ζ + 1)` (`α = 1 / 3` for `ζ = 2`). -/
theorem erratum_eqPlus_degenerateNode_witness :
    let p_paper : BiochemicalParams :=
      { α := 3, β := 1, γ := 1, ζ := 2,
        hα := by norm_num, hβ := by norm_num, hγ := by norm_num, hζ := by norm_num }
    let p_deg : BiochemicalParams :=
      { α := 1 / 3, β := 1, γ := 1, ζ := 2,
        hα := by norm_num, hβ := by norm_num, hγ := by norm_num, hζ := by norm_num }
    (p_paper.α = p_paper.ζ + 1 ∧
      (jacobianPlus p_paper (eqPlus p_paper)).trace ^ 2 ≠
        4 * (jacobianPlus p_paper (eqPlus p_paper)).det ∧
      4 * (jacobianPlus p_paper (eqPlus p_paper)).det <
        (jacobianPlus p_paper (eqPlus p_paper)).trace ^ 2 ∧
      (-1 : ℝ) ≠ -(p_paper.α * (p_paper.ζ + 1))) ∧
    (p_deg.α = 1 / (p_deg.ζ + 1) ∧
      (jacobianPlus p_deg (eqPlus p_deg)).trace ^ 2 =
        4 * (jacobianPlus p_deg (eqPlus p_deg)).det ∧
      ∀ μ : ℂ, ((jacobianPlus p_deg (eqPlus p_deg)).map Complex.ofReal).charpoly.eval μ = 0 ↔
        μ = (-1 : ℂ)) := by
  intro p_paper p_deg
  have hdisc_paper : (jacobianPlus p_paper (eqPlus p_paper)).trace ^ 2 -
      4 * (jacobianPlus p_paper (eqPlus p_paper)).det = 64 := by
    rw [jacobianPlus_eqPlus_discriminant]
    norm_num [p_paper]
  have hdeg := jacobianPlus_eqPlus_degenerateStableNode (p := p_deg) (by norm_num [p_deg])
  refine ⟨⟨by norm_num [p_paper], fun h ↦ by linarith, by linarith, by norm_num [p_paper]⟩,
    ⟨by norm_num [p_deg], hdeg.1, hdeg.2.2.2⟩⟩

/-- Concrete witness at `physiologicalParams` for `main.tex:797–798`: `S₁` is an invisible
quadratic tangency of `fieldMinus` ONLY (`¬ IsInvisibleTangency (fieldPlus ...) true S₁`), and
`S₂` is an invisible quadratic tangency of `fieldPlus` ONLY
(`¬ IsInvisibleTangency (fieldMinus ...) false S₂`). -/
theorem erratum_oppositeField_tangency_witness :
    let p : BiochemicalParams := physiologicalParams
    OscillationRegime p ∧
      ODE.IsInvisibleTangency (fieldMinus p) switchingFn false (tangentPointMinus p) ∧
      ¬ ODE.IsInvisibleTangency (fieldPlus p) switchingFn true (tangentPointMinus p) ∧
      0 < ODE.lieDeriv (fieldPlus p) switchingFn (tangentPointMinus p) ∧
      ODE.IsInvisibleTangency (fieldPlus p) switchingFn true (tangentPointPlus p) ∧
      ¬ ODE.IsInvisibleTangency (fieldMinus p) switchingFn false (tangentPointPlus p) ∧
      ODE.lieDeriv (fieldMinus p) switchingFn (tangentPointPlus p) < 0 := by
  intro p
  have hp := physiologicalParams_oscillationRegime
  obtain ⟨hp1, _, hp3⟩ := hp.fieldPlus_transversal_at_tangentPointMinus
  obtain ⟨hm1, _, hm3⟩ := hp.fieldMinus_transversal_at_tangentPointPlus
  exact ⟨hp, hp.isInvisibleTangency_fieldMinus_tangentPointMinus, hp3, hp1,
    hp.isInvisibleTangency_fieldPlus_tangentPointPlus, hm3, hm1⟩

/-- Exact integrating-factor derivative identity for Eq. `(814)` (`main.tex:814`):
`(N^{-α} e^{-α N} C⁻(N))' = -β N^{-α - 1} e^{-α N}` for `0 < N₀, 0 < N`. -/
theorem lowerBranch_integratingFactor_hasDerivAt (p : BiochemicalParams)
    {N₀ N : ℝ} (hN₀ : 0 < N₀) (hN : 0 < N) :
    HasDerivAt (fun s ↦ s ^ (-p.α) * Real.exp (-p.α * s) * lowerBranchC p N₀ s)
      (-p.β * N ^ (-p.α - 1) * Real.exp (-p.α * N)) N := by
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (-p.α)) ((-p.α) * N ^ (-p.α - 1)) N :=
    Real.hasDerivAt_rpow_const (Or.inl hN.ne')
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-p.α * s)) (Real.exp (-p.α * N) * (-p.α)) N := by
    simpa using ((hasDerivAt_id N).const_mul (-p.α)).exp
  have hC := lowerBranchC_hasDerivAt (p := p) hN₀ hN
  refine ((hrpow.mul hexp).mul hC).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  have hpow : N ^ (-p.α) = N * N ^ (-p.α - 1) := by
    calc N ^ (-p.α) = N ^ ((1 : ℝ) + (-p.α - 1)) := by congr 1; ring
      _ = N ^ (1 : ℝ) * N ^ (-p.α - 1) := Real.rpow_add hN 1 (-p.α - 1)
      _ = N * N ^ (-p.α - 1) := by rw [Real.rpow_one]
  rw [hpow]
  field_simp [hN.ne']
  ring

/-- Concrete witness at `physiologicalParams`, `N₀ = 0.5`, `N = 1` for `main.tex:814`, where the
printed RHS `+β N^{-α - 1} e^{α N}` has both the wrong sign and the wrong exponential sign
compared to the true derivative `-β N^{-α - 1} e^{-α N}`. -/
theorem erratum_integratingFactor_rhs_witness :
    let p : BiochemicalParams := physiologicalParams
    let f : ℝ → ℝ := fun s ↦ s ^ (-p.α) * Real.exp (-p.α * s) * lowerBranchC p 0.5 s
    HasDerivAt f (-p.β * (1 : ℝ) ^ (-p.α - 1) * Real.exp (-p.α * 1)) 1 ∧
      ¬ HasDerivAt f (p.β * (1 : ℝ) ^ (-p.α - 1) * Real.exp (p.α * 1)) 1 ∧
      (-p.β * (1 : ℝ) ^ (-p.α - 1) * Real.exp (-p.α * 1) < 0 ∧
        0 < p.β * (1 : ℝ) ^ (-p.α - 1) * Real.exp (p.α * 1)) := by
  intro p f
  have h_true :
      HasDerivAt f (-p.β * (1 : ℝ) ^ (-p.α - 1) * Real.exp (-p.α * 1)) 1 :=
    lowerBranch_integratingFactor_hasDerivAt p (N₀ := 0.5) (N := 1) (by norm_num) one_pos
  have h_neg : -p.β * (1 : ℝ) ^ (-p.α - 1) * Real.exp (-p.α * 1) < 0 := by
    simp only [Real.one_rpow, mul_one, neg_mul]
    exact neg_neg_of_pos (mul_pos p.β_pos (Real.exp_pos _))
  have h_pos : 0 < p.β * (1 : ℝ) ^ (-p.α - 1) * Real.exp (p.α * 1) := by
    simp only [Real.one_rpow, mul_one]
    exact mul_pos p.β_pos (Real.exp_pos _)
  refine ⟨h_true, fun h_wrong ↦ ?_, h_neg, h_pos⟩
  have heq := h_true.unique h_wrong
  linarith

/-- Witness at `physiologicalParams` for two discrepancies in Theorem 1's proof (`main.tex:857`):
1. `Set.Icc ((p.β + p.γ)/p.α) p.ζ = ∅`, so no `N₀ ≥ (β + γ) / α` exists inside `[(β+γ)/α-1, ζ]`.
2. For all `N₀ > β / α - 1` (e.g. `N₀ = 0.5`), the phase-plane slope `dC⁻/dN` at `(N₀, 1)` is
   `(α (N₀ + 1) - β) / N₀ > 0` rather than `< 0` (`dC/dt < 0` in time because `dN/dt = -N₀ < 0`). -/
theorem erratum_poincare_proof_choice_witness :
    let p : BiochemicalParams := physiologicalParams
    OscillationRegime p ∧
      Set.Icc ((p.β + p.γ) / p.α) p.ζ = ∅ ∧
      (∀ N₀ : ℝ, 0 < N₀ → p.β / p.α - 1 < N₀ →
        HasDerivAt (lowerBranchC p N₀) ((p.α * (N₀ + 1) - p.β) / N₀) N₀ ∧
          0 < (p.α * (N₀ + 1) - p.β) / N₀ ∧
          (fieldMinus p (N₀, 1)).2 < 0) ∧
      HasDerivAt (lowerBranchC p 0.5) ((p.α * (0.5 + 1) - p.β) / 0.5) 0.5 ∧
      0 < (p.α * (0.5 + 1) - p.β) / 0.5 := by
  intro p
  have h_slope : ∀ N₀ : ℝ, 0 < N₀ → p.β / p.α - 1 < N₀ →
      HasDerivAt (lowerBranchC p N₀) ((p.α * (N₀ + 1) - p.β) / N₀) N₀ ∧
        0 < (p.α * (N₀ + 1) - p.β) / N₀ ∧
        (fieldMinus p (N₀, 1)).2 < 0 := by
    intro N₀ hN₀ hgt
    have hd := lowerBranchC_hasDerivAt (p := p) hN₀ hN₀
    rw [lowerBranchC_self (p := p) hN₀,
      show (-p.α * (N₀ + 1) * 1 + p.β) / (-N₀) = (p.α * (N₀ + 1) - p.β) / N₀ by ring] at hd
    have hnum : 0 < p.α * (N₀ + 1) - p.β := by
      have h1 : p.β / p.α < N₀ + 1 := by linarith
      have h2 := (div_lt_iff₀ p.α_pos).mp h1
      linarith
    refine ⟨hd, div_pos hnum hN₀, ?_⟩
    rw [fieldMinus_apply]
    linarith
  have h5 := h_slope 0.5 (by norm_num) (by simp [p]; norm_num)
  refine ⟨physiologicalParams_oscillationRegime,
    Set.Icc_eq_empty (not_le.mpr (by simp [p]; norm_num)),
    h_slope, h5.1, h5.2.1⟩

end NodeTangencyAndCycleErrata

end Papers.arxiv_2603_00779

end
