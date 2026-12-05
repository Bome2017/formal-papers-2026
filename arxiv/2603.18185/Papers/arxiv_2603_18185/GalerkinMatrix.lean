/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Critical coupling thresholds for tilted Kuramoto-Vicsek models with
   a confining potential", arXiv:2603.18185 (v1), https://arxiv.org/abs/2603.18185. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2603_18185.LinearisedPerturbation

import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Data.Matrix.Mul
import Papers.arxiv_2603_18185.CircleHarmonics
import Papers.arxiv_2603_18185.LinearisedOperator
import TauCeti.Analysis.Sobolev.Circle.Derivative
import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

/-!
# Fourier–Galerkin Discretisation and Tridiagonal Matrix Structure of `L_h^{pert}`

Formalization of the Fourier–Galerkin discretisation of the perturbative linearised Fokker–Planck
operator `L_h^{pert} = L_0 + h L_1` about the perturbative steady state
`ρ_h^{pert} = (2π)⁻¹ + h ρ₁` for Section 4.4 (`subsec:numerics-h`, lines 764–792) of Bertoli,
Goddard, and Pavliotis (`arXiv:2603.18185v1`), including Remark `rem:general-kappa` parameter `κ`,
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.18185».perturbRho`, `perturbQ`, `homogPerturbOp`: perturbative steady-state
  density `ρ_h^{pert}`, effective drift `q_h`, and linearised operator `L_h^{pert} = L_0 + h L_1`
  together with its weak multiplier-derivative PDE representation, mean-zero invariance, and
  nearest-neighbour Fourier selection rule.
* `Papers.«arxiv-2603.18185».galerkinMode`, `galerkinModeEquiv`, `galerkinEmbed`, `galerkinProj`:
  order-preserving bijection `Fin (2 * N) ≃ {n : ℤ // n ≠ 0 ∧ n.natAbs ≤ N}` on nonzero truncated
  Fourier modes `1 ≤ |n| ≤ N`, finite-dimensional embedding into `CircleSobolev 2 ℂ`, and Fourier
  projection left-inverse from `CircleSobolev 0 ℂ`.
* `Papers.«arxiv-2603.18185».galerkinLinearMap`, `galerkinMatrix`, `galerkinMatrix_zero_h`,
  `galerkinMatrix_isTridiagonal`, `galerkinMatrix_neg_one_pos_one_eq_zero`: complex `(2N) × (2N)`
  Fourier–Galerkin matrix `M_h`, diagonal reduction to `homogL0Eigenvalue` at `h = 0`, rigorous
  tridiagonal bandedness (`Matrix.IsTridiagonal`), vanishing of the `(-1, +1)` jump entry across
  mode `0`, and `N = 32` (`64 × 64`) benchmark specialization for `(F, Γ, κ) = (1/2, 1, 1)`.

## Source correspondence

* `main_draft.tex` (lines 764–792), `arXiv:2603.18185v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Filter TauCeti
open scoped Topology Matrix

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosGalerkin : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Perturbative steady-state operator `L_h^{pert} = L_0 + h L_1` -/

/-- Perturbative steady-state angular density `ρ_h^{pert}(θ) = (2π)⁻¹ + h ρ₁(θ)` in
`C(AddCircle (2 * π), ℂ)`. -/
def perturbRho (F Γ κ h γ : ℝ) : C(AddCircle (2 * π), ℂ) :=
  (2 * π : ℂ)⁻¹ • (1 : C(AddCircle (2 * π), ℂ)) + (h : ℂ) • branchRho1C F Γ κ γ

theorem perturbRho_def (F Γ κ h γ : ℝ) :
    perturbRho F Γ κ h γ =
      (2 * π : ℂ)⁻¹ • (1 : C(AddCircle (2 * π), ℂ)) + (h : ℂ) • branchRho1C F Γ κ γ := by
  rfl

@[simp]
theorem perturbRho_apply (F Γ κ h γ : ℝ) (θ : AddCircle (2 * π)) :
    perturbRho F Γ κ h γ θ = (2 * π : ℂ)⁻¹ + (h : ℂ) * branchRho1C F Γ κ γ θ := by
  simp [perturbRho]

/-- Angular derivative `∂_θ ρ_h^{pert}(θ) = h ∂_θ ρ₁(θ)` in `C(AddCircle (2 * π), ℂ)`. -/
def perturbRhoDeriv (F Γ κ h γ : ℝ) : C(AddCircle (2 * π), ℂ) :=
  (h : ℂ) • branchRho1DerivC F Γ κ γ

theorem perturbRhoDeriv_def (F Γ κ h γ : ℝ) :
    perturbRhoDeriv F Γ κ h γ = (h : ℂ) • branchRho1DerivC F Γ κ γ := by
  rfl

@[simp]
theorem perturbRhoDeriv_apply (F Γ κ h γ : ℝ) (θ : AddCircle (2 * π)) :
    perturbRhoDeriv F Γ κ h γ θ = (h : ℂ) * branchRho1DerivC F Γ κ γ θ := by
  rfl

/-- Angular derivative identity `∂_θ ρ_h^{pert}(θ) = perturbRhoDeriv` along
`ℝ → AddCircle (2 * π)`. -/
theorem hasDerivAt_perturbRho_theta (F Γ κ h γ θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ perturbRho F Γ κ h γ (φ : AddCircle (2 * π)))
      (perturbRhoDeriv F Γ κ h γ (θ : AddCircle (2 * π))) θ := by
  have hd := (hasDerivAt_const θ (2 * π : ℂ)⁻¹).add
    ((hasDerivAt_branchRho1C_theta F Γ κ γ θ).const_mul (h : ℂ))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun φ ↦ ?_)).congr_deriv ?_
  · rw [perturbRho_apply]; rfl
  · rw [zero_add, perturbRhoDeriv_apply]

/-- Explicit Fourier coefficients of `ρ_h^{pert}`. -/
theorem fourierCoeff_perturbRho (F Γ κ h γ : ℝ) (n : ℤ) :
    fourierCoeff (perturbRho F Γ κ h γ) n =
      (if n = 0 then (2 * π : ℂ)⁻¹ else 0) +
        (h : ℂ) * fourierCoeff (branchRho1C F Γ κ γ) n := by
  let fc : C(AddCircle (2 * π), ℂ) →L[ℂ] ℂ :=
    (CircleSobolev.coeffCLM n).comp (CircleSobolev.ofContinuousMap (2 * π))
  have hfc : ∀ f : C(AddCircle (2 * π), ℂ), fc f = fourierCoeff f n := fun f ↦
    (CircleSobolev.coeffCLM_apply n _).trans (CircleSobolev.coeff_ofContinuousMap (2 * π) f n)
  have h1 : fourierCoeff (1 : C(AddCircle (2 * π), ℂ)) n = if n = 0 then 1 else 0 := by
    rw [show (⇑(1 : C(AddCircle (2 * π), ℂ)) : AddCircle (2 * π) → ℂ) = fun _ ↦ (1 : ℂ) from rfl,
      fourierCoeff_const]
    simp [Pi.single_apply]
  rw [← hfc, perturbRho_def, map_add, map_smul, map_smul, hfc, hfc, h1]
  simp only [smul_eq_mul]
  split_ifs <;> ring

/-- Alignment operator `I[ρ_h^{pert}] = h I[ρ₁]` (the uniform term `(2π)⁻¹` is annihilated). -/
theorem homogAlignOp_perturbRho (F Γ κ h γ : ℝ) (t : ℝ) :
    homogAlignOp 0 t (CircleSobolev.ofContinuousMap (2 * π) (perturbRho F Γ κ h γ)) =
      (h : ℂ) • homogAlignOp 0 t
        (CircleSobolev.ofContinuousMap (2 * π) (branchRho1C F Γ κ γ)) := by
  refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
  simp only [CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, coeff_homogAlignOp,
    CircleSobolev.coeff_ofContinuousMap, fourierCoeff_perturbRho]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp; ring
  · rcases eq_or_ne n (-1) with rfl | hnn1
    · simp; ring
    · simp [hn1, hnn1]

/-- Perturbative steady-state angular drift `q_h(θ) = F + h q^{(1)}(θ)` in
`C(AddCircle (2 * π), ℂ)`. -/
def perturbQ (F Γ κ h γ : ℝ) : C(AddCircle (2 * π), ℂ) :=
  ContinuousMap.const (AddCircle (2 * π)) (F : ℂ) + (h : ℂ) • perturbQ1 F Γ κ γ

theorem perturbQ_def (F Γ κ h γ : ℝ) :
    perturbQ F Γ κ h γ =
      ContinuousMap.const (AddCircle (2 * π)) (F : ℂ) + (h : ℂ) • perturbQ1 F Γ κ γ := by
  rfl

@[simp]
theorem perturbQ_apply (F Γ κ h γ : ℝ) (θ : AddCircle (2 * π)) :
    perturbQ F Γ κ h γ θ = (F : ℂ) + (h : ℂ) * perturbQ1 F Γ κ γ θ := by
  simp [perturbQ]

/-- Angular derivative `∂_θ q_h(θ) = h ∂_θ q^{(1)}(θ)` in `C(AddCircle (2 * π), ℂ)`. -/
def perturbQDeriv (F Γ κ h γ : ℝ) : C(AddCircle (2 * π), ℂ) :=
  (h : ℂ) • perturbQ1Deriv F Γ κ γ

theorem perturbQDeriv_def (F Γ κ h γ : ℝ) :
    perturbQDeriv F Γ κ h γ = (h : ℂ) • perturbQ1Deriv F Γ κ γ := by
  rfl

@[simp]
theorem perturbQDeriv_apply (F Γ κ h γ : ℝ) (θ : AddCircle (2 * π)) :
    perturbQDeriv F Γ κ h γ θ = (h : ℂ) * perturbQ1Deriv F Γ κ γ θ := by
  simp [perturbQDeriv]

/-- Angular derivative identity `∂_θ q_h(θ) = perturbQDeriv` along `ℝ → AddCircle (2 * π)`. -/
theorem hasDerivAt_perturbQ_theta (F Γ κ h γ θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ perturbQ F Γ κ h γ (φ : AddCircle (2 * π)))
      (perturbQDeriv F Γ κ h γ (θ : AddCircle (2 * π))) θ := by
  have hd := (hasDerivAt_const θ (F : ℂ)).add
    ((hasDerivAt_perturbQ1_theta F Γ κ γ θ).const_mul (h : ℂ))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun φ ↦ ?_)).congr_deriv ?_
  · simp [perturbQ_apply]
  · simp [perturbQDeriv_apply]

/-- Identification `q_h(θ) = F - h sin θ - γ κ I[ρ_h^{pert}](θ)`. -/
theorem perturbQ_eq_drift (F Γ κ h γ : ℝ) :
    perturbQ F Γ κ h γ =
      ContinuousMap.const (AddCircle (2 * π)) (F : ℂ) - (h : ℂ) • circleSinℂ 1 -
        ((γ : ℂ) * (κ : ℂ)) •
          CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2)
            (homogAlignOp 0 2
              (CircleSobolev.ofContinuousMap (2 * π) (perturbRho F Γ κ h γ))) := by
  rw [homogAlignOp_perturbRho, map_smul]
  ext θ
  simp only [perturbQ_apply, perturbQ1_apply, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, ContinuousMap.smul_apply, smul_eq_mul]
  ring

/-- Integral form `q_h(θ) = F - h sin θ - γ κ ∫ sin(θ - θ') ρ_h^{pert}(θ') dθ'`. -/
theorem perturbQ_eq_integral (F Γ κ h γ : ℝ) (θ : AddCircle (2 * π)) :
    perturbQ F Γ κ h γ θ =
      (F : ℂ) - (h : ℂ) * circleSinℂ 1 θ -
        ((γ : ℂ) * (κ : ℂ)) *
          ∫ θ' : AddCircle (2 * π),
            (circleSin 1 (θ - θ') : ℂ) * perturbRho F Γ κ h γ θ' := by
  rw [perturbQ_eq_drift]
  simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
    smul_eq_mul, toContinuousMap_homogAlignOp_ofContinuousMap]

/-- Explicit Fourier coefficients of `q_h`. -/
theorem fourierCoeff_perturbQ (F Γ κ h γ : ℝ) (n : ℤ) :
    fourierCoeff (perturbQ F Γ κ h γ) n =
      (if n = 0 then (F : ℂ) else 0) + (h : ℂ) * fourierCoeff (perturbQ1 F Γ κ γ) n := by
  let fc : C(AddCircle (2 * π), ℂ) →L[ℂ] ℂ :=
    (CircleSobolev.coeffCLM n).comp (CircleSobolev.ofContinuousMap (2 * π))
  have hfc : ∀ f : C(AddCircle (2 * π), ℂ), fc f = fourierCoeff f n := fun f ↦
    (CircleSobolev.coeffCLM_apply n _).trans (CircleSobolev.coeff_ofContinuousMap (2 * π) f n)
  have hF : fourierCoeff (ContinuousMap.const (AddCircle (2 * π)) (F : ℂ)) n =
      if n = 0 then (F : ℂ) else 0 := by
    rw [show (ContinuousMap.const (AddCircle (2 * π)) (F : ℂ) : AddCircle (2 * π) → ℂ) =
      fun _ ↦ (F : ℂ) from rfl, fourierCoeff_const]
    simp [Pi.single_apply]
  rw [← hfc, perturbQ_def, map_add, map_smul, hfc, hfc, hF]
  simp only [smul_eq_mul]

/-- Perturbative steady-state linearised operator `L_h^{pert} = L_0 + h L_1` on
`CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ`. -/
def homogPerturbOp (F Γ κ h γ : ℝ) : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  homogL0 F Γ κ (γ : ℂ) + (h : ℂ) • homogL1 F Γ κ γ

theorem homogPerturbOp_def (F Γ κ h γ : ℝ) :
    homogPerturbOp F Γ κ h γ = homogL0 F Γ κ (γ : ℂ) + (h : ℂ) • homogL1 F Γ κ γ := by
  rfl

theorem homogPerturbOp_apply (F Γ κ h γ : ℝ) (η : CircleSobolev 2 ℂ) :
    homogPerturbOp F Γ κ h γ η = homogL0 F Γ κ (γ : ℂ) η + (h : ℂ) • homogL1 F Γ κ γ η := by
  rfl

@[simp]
theorem homogPerturbOp_zero_h (F Γ κ γ : ℝ) :
    homogPerturbOp F Γ κ 0 γ = homogL0 F Γ κ (γ : ℂ) := by
  simp [homogPerturbOp]

/-- Fourier coefficients of `L_h^{pert} η`. -/
theorem coeff_homogPerturbOp (F Γ κ h γ : ℝ) (η : CircleSobolev 2 ℂ) (n : ℤ) :
    (homogPerturbOp F Γ κ h γ η).coeff n =
      homogL0Eigenvalue F Γ κ (γ : ℂ) n * η.coeff n +
        (h : ℂ) * (homogL1 F Γ κ γ η).coeff n := by
  rw [homogPerturbOp_apply, CircleSobolev.coeff_add, CircleSobolev.coeff_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeff_homogL0]

/-- Explicit Fourier matrix element `(L_h^{pert} (c e_m)).coeff n` on a single Fourier mode. -/
theorem coeff_homogPerturbOp_single (F Γ κ h γ : ℝ) (m : ℤ) (c : ℂ) (n : ℤ) :
    (homogPerturbOp F Γ κ h γ (CircleSobolev.single m c)).coeff n =
      ((if n = m then homogL0Eigenvalue F Γ κ (γ : ℂ) n else 0) +
        (h : ℂ) * (-(Complex.I * (n : ℂ)) * fourierCoeff (perturbQ1 F Γ κ γ) (n - m) +
          ((γ : ℂ) * (κ : ℂ)) * (Complex.I * (n : ℂ)) *
            fourierCoeff (branchRho1C F Γ κ γ) (n - m) *
            (if m = 1 then -Complex.I * π else if m = -1 then Complex.I * π else 0))) * c := by
  rw [coeff_homogPerturbOp, CircleSobolev.coeff_single, Pi.single_apply, coeff_homogL1_single]
  split_ifs <;> ring

/-- Weak multiplier-derivative PDE formula
`L_h^{pert} η = -∂_θ(q_h η) + γ κ ∂_θ(ρ_h^{pert} I[η]) + Γ ∂_θ² η`. -/
theorem homogPerturbOp_eq_derivMul (F Γ κ h γ : ℝ) :
    homogPerturbOp F Γ κ h γ =
      -derivMulC1Op (perturbQ F Γ κ h γ) (perturbQDeriv F Γ κ h γ) +
        ((γ : ℂ) * (κ : ℂ)) •
          (derivMulC1Op (perturbRho F Γ κ h γ) (perturbRhoDeriv F Γ κ h γ)).comp
            (homogAlignOp 2 2) +
        (Γ : ℂ) • deriv2Circle20 := by
  refine CircleSobolev.continuousLinearMap_ext_single fun m c ↦
    CircleSobolev.coeff_injective (funext fun n ↦ ?_)
  rw [coeff_homogPerturbOp_single]
  simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    CircleSobolev.coeff_add, CircleSobolev.coeff_neg, CircleSobolev.coeff_smul,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    coeff_derivMulC1Op_single (hasDerivAt_perturbQ_theta F Γ κ h γ),
    coeff_deriv2Circle20, CircleSobolev.coeff_single, Pi.single_apply,
    homogAlignOp_single, fourierCoeff_perturbQ]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rcases eq_or_ne m 1 with rfl | hm1
  · simp only [↓reduceIte, map_smul, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
      coeff_derivMulC1Op_single (hasDerivAt_perturbRho_theta F Γ κ h γ),
      fourierCoeff_perturbRho]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp only [↓reduceIte, sub_self, Int.cast_one, mul_one, one_pow, homogL0Eigenvalue_one]
      field_simp [hpi]
      ring_nf
      rw [Complex.I_sq]
      ring
    · have hsub : n - 1 ≠ 0 := sub_ne_zero.mpr hn1
      simp only [hn1, ↓reduceIte, hsub]
      ring
  · rcases eq_or_ne m (-1) with rfl | hmn1
    · simp only [hm1, ↓reduceIte, map_smul, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
        coeff_derivMulC1Op_single (hasDerivAt_perturbRho_theta F Γ κ h γ),
        fourierCoeff_perturbRho]
      rcases eq_or_ne n (-1) with rfl | hnn1
      · simp only [↓reduceIte, sub_self, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
          even_two.neg_pow, one_pow, homogL0Eigenvalue_neg_one]
        field_simp [hpi]
        ring_nf
        rw [Complex.I_sq]
        ring
      · have hsub : n - (-1 : ℤ) ≠ 0 := sub_ne_zero.mpr hnn1
        simp only [hnn1, ↓reduceIte, hsub]
        ring
    · simp only [hm1, hmn1, ↓reduceIte, map_zero, CircleSobolev.coeff_zero, Pi.zero_apply]
      rcases eq_or_ne n m with rfl | hnm
      · rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · simp only [↓reduceIte, sub_self]
          rw [homogL0Eigenvalue_of_ne F Γ κ (γ : ℂ) hn0 hm1 hmn1]
          ring
      · have hsub : n - m ≠ 0 := sub_ne_zero.mpr hnm
        simp only [hnm, ↓reduceIte, hsub]
        ring

/-- Mean-zero invariance of `L_h^{pert}`: `(L_h^{pert} η).coeff 0 = 0`. -/
@[simp]
theorem coeff_zero_homogPerturbOp (F Γ κ h γ : ℝ) (η : CircleSobolev 2 ℂ) :
    (homogPerturbOp F Γ κ h γ η).coeff 0 = 0 := by
  rw [coeff_homogPerturbOp, homogL0Eigenvalue_zero, coeff_zero_homogL1, zero_mul, mul_zero,
    add_zero]

/-- Nearest-neighbour selection rule `(L_h^{pert} (c e_m)).coeff n = 0` whenever
`n ∉ {m - 1, m, m + 1}`. -/
theorem coeff_homogPerturbOp_single_of_ne (F Γ κ h γ : ℝ) {m n : ℤ}
    (h0 : n ≠ m) (h1 : n ≠ m + 1) (h2 : n ≠ m - 1) (c : ℂ) :
    (homogPerturbOp F Γ κ h γ (CircleSobolev.single m c)).coeff n = 0 := by
  rw [coeff_homogPerturbOp, CircleSobolev.coeff_single, Pi.single_eq_of_ne h0,
    coeff_homogL1_single_of_ne F Γ κ γ h1 h2 c, mul_zero, mul_zero, add_zero]

/-- Equivalent `natAbs` formulation of nearest-neighbour vanishing:
if `1 < (n - m).natAbs`, then `(L_h^{pert} (c e_m)).coeff n = 0`. -/
theorem coeff_homogPerturbOp_single_of_one_lt_natAbs (F Γ κ h γ : ℝ) {m n : ℤ}
    (hmn : 1 < (n - m).natAbs) (c : ℂ) :
    (homogPerturbOp F Γ κ h γ (CircleSobolev.single m c)).coeff n = 0 :=
  coeff_homogPerturbOp_single_of_ne F Γ κ h γ (by omega) (by omega) (by omega) c

/-! ### Part 2: Truncated nonzero Fourier basis `1 ≤ |n| ≤ N` and Galerkin subspaces -/

/-- Ordered nonzero Fourier mode index map `Fin (2 * N) → ℤ`, listing
`-N, ..., -1, 1, ..., N` in strictly increasing order. -/
def galerkinMode (N : ℕ) (i : Fin (2 * N)) : ℤ :=
  if (i : ℕ) < N then (i : ℤ) - N else (i : ℤ) - N + 1

theorem galerkinMode_def (N : ℕ) (i : Fin (2 * N)) :
    galerkinMode N i = if (i : ℕ) < N then (i : ℤ) - N else (i : ℤ) - N + 1 := by
  rfl

/-- `galerkinMode N` is strictly increasing on `Fin (2 * N)`. -/
theorem galerkinMode_strictMono (N : ℕ) : StrictMono (galerkinMode N) := by
  intro i j hij
  rw [galerkinMode_def, galerkinMode_def]
  have hij' : (i : ℕ) < (j : ℕ) := hij
  split_ifs <;> omega

/-- `galerkinMode N` is injective. -/
theorem galerkinMode_injective (N : ℕ) : Function.Injective (galerkinMode N) :=
  (galerkinMode_strictMono N).injective

/-- Every Galerkin Fourier mode is nonzero (`n ≠ 0`). -/
theorem galerkinMode_ne_zero (N : ℕ) (i : Fin (2 * N)) : galerkinMode N i ≠ 0 := by
  rw [galerkinMode_def]
  split_ifs <;> omega

/-- Upper bound `|galerkinMode N i| ≤ N`. -/
theorem galerkinMode_natAbs_le (N : ℕ) (i : Fin (2 * N)) : (galerkinMode N i).natAbs ≤ N := by
  rw [galerkinMode_def]
  split_ifs <;> omega

/-- Lower bound `1 ≤ |galerkinMode N i|`. -/
theorem one_le_natAbs_galerkinMode (N : ℕ) (i : Fin (2 * N)) :
    1 ≤ (galerkinMode N i).natAbs := by
  have h := galerkinMode_ne_zero N i
  omega

/-- Bijection between `Fin (2 * N)` and the truncated nonzero Fourier index set
`{n : ℤ // n ≠ 0 ∧ n.natAbs ≤ N}`. -/
def galerkinModeEquiv (N : ℕ) : Fin (2 * N) ≃ {n : ℤ // n ≠ 0 ∧ n.natAbs ≤ N} where
  toFun i := ⟨galerkinMode N i, galerkinMode_ne_zero N i, galerkinMode_natAbs_le N i⟩
  invFun n :=
    ⟨if n.1 < 0 then (n.1 + N).toNat else (n.1 + N - 1).toNat, by
      have hn0 : n.1 ≠ 0 := n.2.1
      have hnN : n.1.natAbs ≤ N := n.2.2
      split_ifs <;> omega⟩
  left_inv i := by
    ext
    dsimp only
    simp only [galerkinMode_def]
    split_ifs <;> omega
  right_inv n := by
    ext
    dsimp only
    have hn0 : n.1 ≠ 0 := n.2.1
    have hnN : n.1.natAbs ≤ N := n.2.2
    simp only [galerkinMode_def]
    split_ifs <;> omega

@[simp]
theorem galerkinModeEquiv_apply (N : ℕ) (i : Fin (2 * N)) :
    (galerkinModeEquiv N i : ℤ) = galerkinMode N i := by
  rfl

theorem galerkinModeEquiv_symm_apply (N : ℕ) (n : {n : ℤ // n ≠ 0 ∧ n.natAbs ≤ N}) :
    ((galerkinModeEquiv N).symm n : ℕ) =
      if n.1 < 0 then (n.1 + N).toNat else (n.1 + N - 1).toNat := by
  rfl

@[simp]
theorem galerkinMode_galerkinModeEquiv_symm (N : ℕ) (n : {n : ℤ // n ≠ 0 ∧ n.natAbs ≤ N}) :
    galerkinMode N ((galerkinModeEquiv N).symm n) = n.1 := by
  exact congrArg Subtype.val ((galerkinModeEquiv N).apply_symm_apply n)

/-- Embedding of the truncated Fourier coordinate space `Fin (2 * N) → ℂ` into
`CircleSobolev 2 ℂ`. -/
def galerkinEmbed (N : ℕ) : (Fin (2 * N) → ℂ) →ₗ[ℂ] CircleSobolev 2 ℂ where
  toFun v := ∑ j : Fin (2 * N), CircleSobolev.single (galerkinMode N j) (v j)
  map_add' u v := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem galerkinEmbed_apply (N : ℕ) (v : Fin (2 * N) → ℂ) :
    galerkinEmbed N v = ∑ j : Fin (2 * N), CircleSobolev.single (galerkinMode N j) (v j) := by
  rfl

/-- `galerkinEmbed N` sends standard basis vectors `Pi.single j c` to single Fourier modes
`CircleSobolev.single (galerkinMode N j) c`. -/
@[simp]
theorem galerkinEmbed_piSingle (N : ℕ) (j : Fin (2 * N)) (c : ℂ) :
    galerkinEmbed N (Pi.single j c) = CircleSobolev.single (galerkinMode N j) c := by
  rw [galerkinEmbed_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [Pi.single_eq_of_ne hkj, map_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- General Fourier coefficient formula for `galerkinEmbed N v`. -/
theorem coeff_galerkinEmbed (N : ℕ) (v : Fin (2 * N) → ℂ) (n : ℤ) :
    (galerkinEmbed N v).coeff n =
      ∑ j : Fin (2 * N), if n = galerkinMode N j then v j else 0 := by
  rw [galerkinEmbed_apply, CircleSobolev.coeff_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [CircleSobolev.coeff_single, Pi.single_apply]

/-- Fourier coefficient of `galerkinEmbed N v` at an active Galerkin mode `galerkinMode N i`. -/
@[simp]
theorem coeff_galerkinEmbed_mode (N : ℕ) (v : Fin (2 * N) → ℂ) (i : Fin (2 * N)) :
    (galerkinEmbed N v).coeff (galerkinMode N i) = v i := by
  rw [coeff_galerkinEmbed, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact ite_eq_right_iff.mpr fun h ↦ (hji (galerkinMode_injective N h).symm).elim
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Mean-zero property `(galerkinEmbed N v).coeff 0 = 0` of truncated perturbations. -/
@[simp]
theorem coeff_zero_galerkinEmbed (N : ℕ) (v : Fin (2 * N) → ℂ) :
    (galerkinEmbed N v).coeff 0 = 0 := by
  rw [coeff_galerkinEmbed]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact ite_eq_right_iff.mpr fun h ↦ (galerkinMode_ne_zero N j h.symm).elim

/-- Fourier projection from `CircleSobolev 0 ℂ` onto the truncated coordinate space
`Fin (2 * N) → ℂ`. -/
def galerkinProj (N : ℕ) : CircleSobolev 0 ℂ →ₗ[ℂ] (Fin (2 * N) → ℂ) where
  toFun ψ i := ψ.coeff (galerkinMode N i)
  map_add' ψ₁ ψ₂ := by
    ext i
    simp [CircleSobolev.coeff_add]
  map_smul' c ψ := by
    ext i
    simp [CircleSobolev.coeff_smul]

@[simp]
theorem galerkinProj_apply (N : ℕ) (ψ : CircleSobolev 0 ℂ) (i : Fin (2 * N)) :
    galerkinProj N ψ i = ψ.coeff (galerkinMode N i) := by
  rfl

/-- `galerkinProj N` is a left inverse to `galerkinEmbed N` (via the Sobolev inclusion
`H² → H⁰`). -/
@[simp]
theorem galerkinProj_galerkinEmbed (N : ℕ) (v : Fin (2 * N) → ℂ) :
    galerkinProj N (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) (galerkinEmbed N v)) =
      v := by
  ext i
  rw [galerkinProj_apply, CircleSobolev.coeff_inclusion, coeff_galerkinEmbed_mode]

/-! ### Part 3: Galerkin linear map, matrix `M_h`, and tridiagonal bandedness -/

/-- Truncated Fourier–Galerkin linear operator `galerkinProj N ∘ L_h^{pert} ∘ galerkinEmbed N` on
`Fin (2 * N) → ℂ`. -/
def galerkinLinearMap (F Γ κ h γ : ℝ) (N : ℕ) : (Fin (2 * N) → ℂ) →ₗ[ℂ] (Fin (2 * N) → ℂ) :=
  (galerkinProj N).comp ((homogPerturbOp F Γ κ h γ).toLinearMap.comp (galerkinEmbed N))

theorem galerkinLinearMap_def (F Γ κ h γ : ℝ) (N : ℕ) :
    galerkinLinearMap F Γ κ h γ N =
      (galerkinProj N).comp ((homogPerturbOp F Γ κ h γ).toLinearMap.comp (galerkinEmbed N)) := by
  rfl

@[simp]
theorem galerkinLinearMap_apply (F Γ κ h γ : ℝ) (N : ℕ) (v : Fin (2 * N) → ℂ)
    (i : Fin (2 * N)) :
    galerkinLinearMap F Γ κ h γ N v i =
      (homogPerturbOp F Γ κ h γ (galerkinEmbed N v)).coeff (galerkinMode N i) := by
  rfl

/-- Complex `(2N) × (2N)` Fourier–Galerkin matrix `M_h` representing `L_h^{pert}` on the
truncated nonzero Fourier basis `1 ≤ |n| ≤ N`. -/
def galerkinMatrix (F Γ κ h γ : ℝ) (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  LinearMap.toMatrix' (galerkinLinearMap F Γ κ h γ N)

theorem galerkinMatrix_def (F Γ κ h γ : ℝ) (N : ℕ) :
    galerkinMatrix F Γ κ h γ N = LinearMap.toMatrix' (galerkinLinearMap F Γ κ h γ N) := by
  rfl

/-- Equivalence `Matrix.toLin' (galerkinMatrix ...) = galerkinLinearMap ...` between matrix
multiplication and the Galerkin linear operator. -/
theorem galerkinMatrix_toLin' (F Γ κ h γ : ℝ) (N : ℕ) :
    Matrix.toLin' (galerkinMatrix F Γ κ h γ N) = galerkinLinearMap F Γ κ h γ N := by
  rw [galerkinMatrix_def, Matrix.toLin'_toMatrix']

/-- Entrywise formula `M_h(i, j) = (L_h^{pert} e_{n_j}).coeff n_i`. -/
@[simp]
theorem galerkinMatrix_apply (F Γ κ h γ : ℝ) (N : ℕ) (i j : Fin (2 * N)) :
    galerkinMatrix F Γ κ h γ N i j =
      (homogPerturbOp F Γ κ h γ (CircleSobolev.single (galerkinMode N j) 1)).coeff
        (galerkinMode N i) := by
  rw [galerkinMatrix_def, LinearMap.toMatrix'_apply, galerkinLinearMap_apply,
    galerkinEmbed_piSingle]

/-- At `h = 0`, the Galerkin matrix `M_0` is diagonal with entries given by the unperturbed
Fourier eigenvalues `μ_n = homogL0Eigenvalue F Γ κ γ n`. -/
theorem galerkinMatrix_zero_h (F Γ κ γ : ℝ) (N : ℕ) :
    galerkinMatrix F Γ κ 0 γ N =
      Matrix.diagonal (fun i ↦ homogL0Eigenvalue F Γ κ (γ : ℂ) (galerkinMode N i)) := by
  ext i j
  rw [galerkinMatrix_apply, homogPerturbOp_zero_h, coeff_homogL0, CircleSobolev.coeff_single,
    Pi.single_apply, Matrix.diagonal_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have hne : galerkinMode N i ≠ galerkinMode N j := (galerkinMode_injective N).ne hij
    simp [hij, hne]

/-- At `h = 0` and `1 ≤ N`, the `n = +1` basis vector `e_1` at index `i₊ = N` is an eigenvector
of `M_0` with eigenvalue `λ_0 = homogL0Eigenvalue F Γ κ γ 1 = lambda0Perturb F Γ κ γ`. -/
theorem galerkinMatrix_zero_h_mulVec_pos_one (F Γ κ γ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    galerkinMatrix F Γ κ 0 γ N *ᵥ Pi.single ⟨N, by omega⟩ 1 =
      lambda0Perturb F Γ κ γ • Pi.single ⟨N, by omega⟩ 1 := by
  have hm : galerkinMode N ⟨N, by omega⟩ = 1 := by
    rw [galerkinMode_def]
    simp
  rw [galerkinMatrix_zero_h, Matrix.diagonal_mulVec_single, hm, homogL0Eigenvalue_one_ofReal,
    mul_one]
  ext i
  simp [Pi.single_apply]

/-- Sparse tridiagonal bandedness of the Fourier–Galerkin matrix `M_h`:
`M_h(i, j) = 0` whenever `|i - j| > 1` (`Matrix.IsTridiagonal`). -/
theorem galerkinMatrix_isTridiagonal (F Γ κ h γ : ℝ) (N : ℕ) :
    (galerkinMatrix F Γ κ h γ N).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff_natAbs]
  intro i j hij
  have hord : (i : ℕ) + 1 < (j : ℕ) ∨ (j : ℕ) + 1 < (i : ℕ) := by omega
  have hgap : 1 < (galerkinMode N i - galerkinMode N j).natAbs := by
    rcases hord with hlt | hlt
    · let k : Fin (2 * N) := ⟨(i : ℕ) + 1, by omega⟩
      have h1 : galerkinMode N i < galerkinMode N k :=
        galerkinMode_strictMono N (Nat.lt_succ_self _)
      have h2 : galerkinMode N k < galerkinMode N j := galerkinMode_strictMono N hlt
      omega
    · let k : Fin (2 * N) := ⟨(j : ℕ) + 1, by omega⟩
      have h1 : galerkinMode N j < galerkinMode N k :=
        galerkinMode_strictMono N (Nat.lt_succ_self _)
      have h2 : galerkinMode N k < galerkinMode N i := galerkinMode_strictMono N hlt
      omega
  rw [galerkinMatrix_apply]
  exact coeff_homogPerturbOp_single_of_one_lt_natAbs F Γ κ h γ hgap 1

/-- Explicit vanishing of the `(-1, +1)` jump entry across mode `0`: even though indices
`N - 1` and `N` are adjacent in `Fin (2 * N)`, their Fourier modes `-1` and `+1` differ by `2`,
so `M_h(N - 1, N) = 0`. -/
theorem galerkinMatrix_neg_one_pos_one_eq_zero (F Γ κ h γ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    galerkinMatrix F Γ κ h γ N ⟨N - 1, by omega⟩ ⟨N, by omega⟩ = 0 := by
  have h1 : galerkinMode N ⟨N - 1, by omega⟩ = -1 := by
    rw [galerkinMode_def]
    have hlt : N - 1 < N := by omega
    simp only [hlt, ↓reduceIte]
    omega
  have h2 : galerkinMode N ⟨N, by omega⟩ = 1 := by
    rw [galerkinMode_def]
    simp
  rw [galerkinMatrix_apply, h1, h2]
  exact coeff_homogPerturbOp_single_of_ne F Γ κ h γ (by omega) (by omega) (by omega) 1

/-- Symmetric vanishing of the `(+1, -1)` jump entry `M_h(N, N - 1) = 0`. -/
theorem galerkinMatrix_pos_one_neg_one_eq_zero (F Γ κ h γ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    galerkinMatrix F Γ κ h γ N ⟨N, by omega⟩ ⟨N - 1, by omega⟩ = 0 := by
  have h1 : galerkinMode N ⟨N, by omega⟩ = 1 := by
    rw [galerkinMode_def]
    simp
  have h2 : galerkinMode N ⟨N - 1, by omega⟩ = -1 := by
    rw [galerkinMode_def]
    have hlt : N - 1 < N := by omega
    simp only [hlt, ↓reduceIte]
    omega
  rw [galerkinMatrix_apply, h1, h2]
  exact coeff_homogPerturbOp_single_of_ne F Γ κ h γ (by omega) (by omega) (by omega) 1

/-- Benchmark specialization from Section 4.4 (`N = 32`, `64 × 64` matrix,
`(F, Γ, κ) = (1/2, 1, 1)`): the Galerkin matrix is tridiagonal. -/
theorem galerkinMatrix_benchmark_isTridiagonal (h γ : ℝ) :
    (galerkinMatrix (1 / 2) 1 1 h γ 32).IsTridiagonal :=
  galerkinMatrix_isTridiagonal (1 / 2) 1 1 h γ 32

/-- Benchmark specialization at `h = 0` (`N = 32`, `(F, Γ, κ) = (1/2, 1, 1)`): diagonal matrix
with `n = +1` eigenvalue `λ_0 = (γ/2 - 1) - i/2`. -/
theorem galerkinMatrix_benchmark_zero_h (γ : ℝ) :
    galerkinMatrix (1 / 2) 1 1 0 γ 32 =
      Matrix.diagonal (fun i ↦ homogL0Eigenvalue (1 / 2) 1 1 (γ : ℂ) (galerkinMode 32 i)) :=
  galerkinMatrix_zero_h (1 / 2) 1 1 γ 32

/-- At `h = 0` and `N = 32`, the `(32, 32)` diagonal entry (mode `n = +1`) equals
`λ_0 = (γ / 2 - 1) - i / 2`. -/
theorem galerkinMatrix_benchmark_pos_one_entry (γ : ℝ) :
    galerkinMatrix (1 / 2) 1 1 0 γ 32 ⟨32, by decide⟩ ⟨32, by decide⟩ =
      ((γ : ℂ) / 2 - 1) - Complex.I * (1 / 2 : ℂ) := by
  have hm : galerkinMode 32 ⟨32, by decide⟩ = 1 := by
    rw [galerkinMode_def]
    simp
  rw [galerkinMatrix_benchmark_zero_h, Matrix.diagonal_apply_eq, hm, homogL0Eigenvalue_one]
  push_cast
  ring

end Papers.arxiv_2603_18185
