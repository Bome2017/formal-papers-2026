module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import PaperLib.NumericalAnalysis.SummationByParts.GaussLobattoSBP
public import Papers.arxiv_2610_34755.Model

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Elementwise Legendre Modal Expansion, Nodal-to-Modal Transform, and Modal Indicator

Formalizes the tensor-product Legendre modal expansion, the exact nodal-to-modal Legendre
projection on Legendre–Gauss–Lobatto (LGL) collocation arrays, and the elementwise
Persson–Peraire / Hennemann modal indicator for the Boscheri reduced GPR system in Yang
(`arXiv:2610.34755`) in Lean under standard Lean axioms.

## Main declarations

* `legendreNormSq`, `integral_legendre_mul`, `modalScalarEval`, `modalScalarCoeff_eq_integral`,
  `integral_modalScalarEval_sq`: 1D Legendre orthogonality, reference tensor-product modal
  expansion, projection formula, and 2D Parseval identity on `[-1, 1]²`.
* `nodalToLegendre1D`, `sum_nodalToLegendre1D_mul_legendre`, `nodalToLegendre1D_const`,
  `nodalToModalScalar`, `nodalToModalVec3`, `nodalToModalMat3`,
  `modalScalarEval_nodalToModalScalar_eq_nodalExpansion2D`, `nodalToModalScalar_integral_eq`,
  `integral_nodalExpansion2D_sq`, `nodalToModalScalar_const`, `nodalToModalVec3_const`,
  `nodalToModalMat3_const`: 1D and 2D LGL nodal-to-modal Legendre transforms, polynomial
  completeness, equivalence with `nodalExpansion2D`, 2D Parseval identity, and constant recovery.
* `rhoPressureSensor`, `deviatoricDistortionSensor`, `deviatoric_transpose_mul_self`,
  `modalRoundoffFloor`, `modalDirRatioX`, `modalDirRatioY`, `modalSensorFull`, `modalSensorTop`,
  `modalThreshold`, `hennemannLogistic`, `clippedLogistic`, `modalAlphaFull`, `modalAlphaTop`:
  sensor groups (with canonical `Elasticity.deviatoric`), scale-aware roundoff floors, directional
  modal energy ratios, and clipped Hennemann logistic activations.
* `nodalScalarModalEnergy`..`nodalMat3ModalFloor`, `elementNodalModalSensorTop`,
  `elementNodalModalSensorFull`, `elementNodalModalAlphaTop`, `elementNodalModalAlphaFull`,
  `elementNodalModalAlpha`, `elementNodalModalAlphaTop_const_eq_zero`,
  `elementNodalModalAlphaFull_const_eq_zero`, `elementNodalModalAlpha_const_eq_zero`,
  `stiffenedGas_equilibrium_modalAlpha_eq_zero`: end-to-end elementwise nodal-field modal
  indicators with `[0, 1]` bounds and exact constant-state vanishing.

## Source correspondence

* Section 5.2.1 (`\eqref{eq:SC-modal-expansion}`–`\eqref{eq:SC-indicator-clipping}`):
  `legendreNormSq`, `integral_legendre_mul`, `modalScalarEval`, `modalScalarCoeff_eq_integral`,
  `integral_modalScalarEval_sq`, `nodalToLegendre1D`, `sum_nodalToLegendre1D_mul_legendre`,
  `nodalToModalScalar`, `nodalToModalVec3`, `nodalToModalMat3`,
  `modalScalarEval_nodalToModalScalar_eq_nodalExpansion2D`, `nodalToModalScalar_integral_eq`,
  `rhoPressureSensor`, `modalRoundoffFloor`, `modalDirRatioX`, `modalDirRatioY`,
  `modalSensorFull`, `modalThreshold`, `hennemannLogistic`, `indicatorClip`, `clippedLogistic`,
  `modalAlphaFull`, `elementNodalModalSensorFull`, `elementNodalModalAlphaFull`.
* Section 5.2.2 (`\eqref{eq:SC-deviatoric-distortion-sensor}`):
  `deviatoricDistortionSensor`, `deviatoric_transpose_mul_self`.
* Section 5.2.3 & Remark 5.1 (`\label{rem:SC-degree-dependent-indicator}`,
  `\eqref{eq:SC-top-modal-channel}`, `\eqref{eq:SC-degree-dependent-indicator}`):
  `modalSensorTop`, `modalAlphaTop`, `elementNodalModalSensorTop`, `elementNodalModalAlphaTop`,
  `elementNodalModalAlpha`, `elementNodalModalAlphaTop_const_eq_zero`,
  `elementNodalModalAlphaFull_const_eq_zero`, `elementNodalModalAlpha_const_eq_zero`.

## Formalization Notes

None in the scope of this module (`arXiv:2610.34755`, Section 5.2).
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Elasticity Matrix NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts
open scoped Polynomial

/-! ### 1. Legendre Orthogonality, Parseval Identity, and Nodal-to-Modal Legendre Transform -/

section ModalExpansion

/-- Squared `L²([-1, 1])` norm `γ_r = 2 / (2r + 1)` of the Legendre polynomial `P_r`. -/
noncomputable def legendreNormSq (r : ℕ) : ℝ := 2 / (2 * (r : ℝ) + 1)
theorem legendreNormSq_def (r : ℕ) : legendreNormSq r = 2 / (2 * (r : ℝ) + 1) := rfl
theorem legendreNormSq_pos (r : ℕ) : 0 < legendreNormSq r := by rw [legendreNormSq_def]; positivity
theorem legendreNormSq_nonneg (r : ℕ) : 0 ≤ legendreNormSq r := (legendreNormSq_pos r).le
theorem legendreNormSq_ne_zero (r : ℕ) : legendreNormSq r ≠ 0 := (legendreNormSq_pos r).ne'
@[simp, grind =] theorem legendreNormSq_zero : legendreNormSq 0 = 2 := by
  norm_num [legendreNormSq_def]

private theorem poly_eval_cont (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt
private theorem cont_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x : ℝ ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem cont_mul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ f x * g x := hf.mul hg
private theorem integral_finset_sum_cont {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (a b : ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x :=
  intervalIntegral.integral_finsetSum (f := f) fun i hi ↦ (hf i hi).intervalIntegrable a b

/-- **1D Legendre orthogonality and squared norm on `[-1, 1]`**:
`∫_{-1}^1 P_r(ξ) P_s(ξ) dξ = γ_r δ_{rs}` with `γ_r = 2 / (2r + 1)`. -/
theorem integral_legendre_mul (r s : ℕ) :
    ∫ ξ in (-1 : ℝ)..1, (Polynomial.legendre r).eval ξ * (Polynomial.legendre s).eval ξ =
      if r = s then legendreNormSq r else 0 := by
  rw [Polynomial.integral_legendre_mul_legendre r s, legendreNormSq_def]

/-- Reference-element tensor-product Legendre modal expansion
`Z_h(ξ₁, ξ₂) = ∑_{r,s=0}^N \widehat Z_{rs} P_r(ξ₁) P_s(ξ₂)` on `[-1, 1]²`. -/
noncomputable def modalScalarEval (N : ℕ) (zHat : Fin (N + 1) → Fin (N + 1) → ℝ) (ξ₁ ξ₂ : ℝ) : ℝ :=
  ∑ r : Fin (N + 1), ∑ s : Fin (N + 1),
    zHat r s * (Polynomial.legendre r.1).eval ξ₁ * (Polynomial.legendre s.1).eval ξ₂
theorem modalScalarEval_def (N : ℕ) (zHat : Fin (N + 1) → Fin (N + 1) → ℝ) :
    modalScalarEval N zHat = fun ξ₁ ξ₂ ↦ ∑ r : Fin (N + 1), ∑ s : Fin (N + 1),
      zHat r s * (Polynomial.legendre r.1).eval ξ₁ * (Polynomial.legendre s.1).eval ξ₂ := rfl
@[simp, grind =]
theorem modalScalarEval_apply (N : ℕ) (zHat : Fin (N + 1) → Fin (N + 1) → ℝ) (ξ₁ ξ₂ : ℝ) :
    modalScalarEval N zHat ξ₁ ξ₂ = ∑ r : Fin (N + 1), ∑ s : Fin (N + 1),
      zHat r s * (Polynomial.legendre r.1).eval ξ₁ * (Polynomial.legendre s.1).eval ξ₂ := rfl

private theorem integral_1d_legendre_proj (N : ℕ) (a : Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    (∫ t in (-1 : ℝ)..1, (∑ k : Fin (N + 1), a k * (Polynomial.legendre k.1).eval t) *
        (Polynomial.legendre m.1).eval t) = legendreNormSq m.1 * a m := by
  have hfun : ∀ t : ℝ, (∑ k : Fin (N + 1), a k * (Polynomial.legendre k.1).eval t) *
      (Polynomial.legendre m.1).eval t = ∑ k : Fin (N + 1),
        a k * ((Polynomial.legendre k.1).eval t * (Polynomial.legendre m.1).eval t) := fun t ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _hk ↦ by ring
  simp_rw [hfun]; rw [integral_finset_sum_cont Finset.univ (-1) 1 fun k _hk ↦
    cont_mul continuous_const (cont_mul (poly_eval_cont _) (poly_eval_cont _))]
  have hterm : ∀ k : Fin (N + 1), (∫ t in (-1 : ℝ)..1,
      a k * ((Polynomial.legendre k.1).eval t * (Polynomial.legendre m.1).eval t)) =
      if k = m then a m * legendreNormSq m.1 else 0 := fun k ↦ by
    rw [intervalIntegral.integral_const_mul, integral_legendre_mul]
    by_cases hk : k = m
    · subst hk; simp
    · have hval : k.1 ≠ m.1 := fun hv ↦ hk (Fin.ext hv); simp [hk, hval]
  simp_rw [hterm]; simp [mul_comm]
private theorem integral_1d_legendre_sq (N : ℕ) (a : Fin (N + 1) → ℝ) :
    (∫ t in (-1 : ℝ)..1, (∑ k : Fin (N + 1), a k * (Polynomial.legendre k.1).eval t) ^ 2) =
      ∑ k : Fin (N + 1), legendreNormSq k.1 * (a k) ^ 2 := by
  have hfun : ∀ t : ℝ, (∑ k : Fin (N + 1), a k * (Polynomial.legendre k.1).eval t) ^ 2 =
      ∑ m : Fin (N + 1), a m * ((∑ k : Fin (N + 1), a k * (Polynomial.legendre k.1).eval t) *
        (Polynomial.legendre m.1).eval t) := fun t ↦ by
    rw [sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _hm ↦ by ring
  simp_rw [hfun]; rw [integral_finset_sum_cont Finset.univ (-1) 1 fun m _hm ↦
    cont_mul continuous_const (cont_mul
      (cont_finset_sum Finset.univ fun k _hk ↦ cont_mul continuous_const (poly_eval_cont _))
      (poly_eval_cont _))]
  refine Finset.sum_congr rfl fun m _hm ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_1d_legendre_proj]; ring
private theorem modalScalarEval_eq_sum_snd (N : ℕ) (zHat : Fin (N + 1) → Fin (N + 1) → ℝ)
    (ξ₁ ξ₂ : ℝ) : modalScalarEval N zHat ξ₁ ξ₂ = ∑ s : Fin (N + 1),
      (∑ r : Fin (N + 1), zHat r s * (Polynomial.legendre r.1).eval ξ₁) *
        (Polynomial.legendre s.1).eval ξ₂ := by
  rw [modalScalarEval_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _hs ↦ (Finset.sum_mul _ _ _).symm

/-- **2D Legendre modal projection formula** on `[-1, 1]²`: each coefficient `\widehat Z_{rs}` is
uniquely recovered by integrating `Z_h(ξ₁, ξ₂) P_r(ξ₁) P_s(ξ₂)` against `(γ_r γ_s)⁻¹`. -/
theorem modalScalarCoeff_eq_integral (N : ℕ) (zHat : Fin (N + 1) → Fin (N + 1) → ℝ)
    (r₀ s₀ : Fin (N + 1)) :
    (legendreNormSq r₀.1 * legendreNormSq s₀.1)⁻¹ *
      (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1, modalScalarEval N zHat ξ₁ ξ₂ *
        (Polynomial.legendre r₀.1).eval ξ₁ * (Polynomial.legendre s₀.1).eval ξ₂) = zHat r₀ s₀ := by
  have dinner : ∀ ξ₁ : ℝ, (∫ ξ₂ in (-1 : ℝ)..1, modalScalarEval N zHat ξ₁ ξ₂ *
      (Polynomial.legendre r₀.1).eval ξ₁ * (Polynomial.legendre s₀.1).eval ξ₂) =
      legendreNormSq s₀.1 * ((∑ r : Fin (N + 1), zHat r s₀ * (Polynomial.legendre r.1).eval ξ₁) *
        (Polynomial.legendre r₀.1).eval ξ₁) := fun ξ₁ ↦ by
    have hsw : ∀ ξ₂ : ℝ, modalScalarEval N zHat ξ₁ ξ₂ *
        (Polynomial.legendre r₀.1).eval ξ₁ * (Polynomial.legendre s₀.1).eval ξ₂ =
        (Polynomial.legendre r₀.1).eval ξ₁ *
          (modalScalarEval N zHat ξ₁ ξ₂ * (Polynomial.legendre s₀.1).eval ξ₂) := fun _ξ₂ ↦ by ring
    simp_rw [hsw, modalScalarEval_eq_sum_snd]
    rw [intervalIntegral.integral_const_mul, integral_1d_legendre_proj]; ring
  simp_rw [dinner]; rw [intervalIntegral.integral_const_mul, integral_1d_legendre_proj]
  have hne := mul_ne_zero (legendreNormSq_ne_zero r₀.1) (legendreNormSq_ne_zero s₀.1)
  calc (legendreNormSq r₀.1 * legendreNormSq s₀.1)⁻¹ *
        (legendreNormSq s₀.1 * (legendreNormSq r₀.1 * zHat r₀ s₀))
      = zHat r₀ s₀ * ((legendreNormSq r₀.1 * legendreNormSq s₀.1)⁻¹ *
          (legendreNormSq r₀.1 * legendreNormSq s₀.1)) := by ring
    _ = zHat r₀ s₀ := by rw [inv_mul_cancel₀ hne, mul_one]

/-- **2D Legendre Parseval identity** on `[-1, 1]²`:
`∫_{-1}^1 ∫_{-1}^1 Z_h(ξ₁, ξ₂)² dξ₂ dξ₁ = ∑_{r,s=0}^N γ_r γ_s \widehat Z_{rs}²`. -/
theorem integral_modalScalarEval_sq (N : ℕ) (zHat : Fin (N + 1) → Fin (N + 1) → ℝ) :
    (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1, (modalScalarEval N zHat ξ₁ ξ₂) ^ 2) =
      ∑ r : Fin (N + 1), ∑ s : Fin (N + 1),
        legendreNormSq r.1 * legendreNormSq s.1 * (zHat r s) ^ 2 := by
  simp_rw [modalScalarEval_eq_sum_snd, integral_1d_legendre_sq]
  have hsq : ∀ s : Fin (N + 1), Continuous fun ξ₁ : ℝ ↦
      (∑ r : Fin (N + 1), zHat r s * (Polynomial.legendre r.1).eval ξ₁) ^ 2 := fun s ↦ by
    simpa only [sq] using cont_mul
      (cont_finset_sum Finset.univ fun r _hr ↦ cont_mul continuous_const (poly_eval_cont _))
      (cont_finset_sum Finset.univ fun r _hr ↦ cont_mul continuous_const (poly_eval_cont _))
  rw [integral_finset_sum_cont Finset.univ (-1) 1 fun s _hs ↦ cont_mul continuous_const (hsq s)]
  have hterm : ∀ s : Fin (N + 1), (∫ ξ₁ in (-1 : ℝ)..1,
      legendreNormSq s.1 * (∑ r : Fin (N + 1), zHat r s * (Polynomial.legendre r.1).eval ξ₁) ^ 2)
      = ∑ r : Fin (N + 1), legendreNormSq r.1 * legendreNormSq s.1 * (zHat r s) ^ 2 := fun s ↦ by
    rw [intervalIntegral.integral_const_mul, integral_1d_legendre_sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _hr ↦ by ring
  simp_rw [hterm]; exact Finset.sum_comm

/-- Constant scalar modal coefficient array placing `c` in mode `(0, 0)` and `0` elsewhere. -/
def constModalCoeffs (N : ℕ) (c : ℝ) (r s : Fin (N + 1)) : ℝ := if r = 0 ∧ s = 0 then c else 0
theorem constModalCoeffs_def (N : ℕ) (c : ℝ) :
    constModalCoeffs N c = fun r s ↦ if r = 0 ∧ s = 0 then c else 0 := rfl
@[simp, grind =] theorem constModalCoeffs_apply (N : ℕ) (c : ℝ) (r s : Fin (N + 1)) :
    constModalCoeffs N c r s = if r = 0 ∧ s = 0 then c else 0 := rfl

/-- Evaluating `modalScalarEval` on `constModalCoeffs N c` produces the constant field `c`. -/
theorem modalScalarEval_constModalCoeffs (N : ℕ) (c ξ₁ ξ₂ : ℝ) :
    modalScalarEval N (constModalCoeffs N c) ξ₁ ξ₂ = c := by
  rw [modalScalarEval_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1)))]
  have hr0 : ∑ r ∈ Finset.univ.erase (0 : Fin (N + 1)), ∑ s : Fin (N + 1),
      constModalCoeffs N c r s *
        (Polynomial.legendre r.1).eval ξ₁ * (Polynomial.legendre s.1).eval ξ₂ = 0 :=
    Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun _s _hs ↦ by
      simp [(Finset.mem_erase.mp hr).1]
  rw [hr0, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1)))]
  have hs0 : ∑ s ∈ Finset.univ.erase (0 : Fin (N + 1)),
      constModalCoeffs N c 0 s * (Polynomial.legendre (0 : Fin (N + 1)).1).eval ξ₁ *
        (Polynomial.legendre s.1).eval ξ₂ = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by simp [(Finset.mem_erase.mp hs).1]
  rw [hs0, add_zero]; simp

/-- Constant `3`-vector modal coefficient array placing `v₀` in mode `(0, 0)` and `0` elsewhere. -/
def constVec3ModalCoeffs (N : ℕ) (v₀ : Fin 3 → ℝ) (r s : Fin (N + 1)) : Fin 3 → ℝ :=
  if r = 0 ∧ s = 0 then v₀ else 0
theorem constVec3ModalCoeffs_def (N : ℕ) (v₀ : Fin 3 → ℝ) :
    constVec3ModalCoeffs N v₀ = fun r s ↦ if r = 0 ∧ s = 0 then v₀ else 0 := rfl
@[simp, grind =] theorem constVec3ModalCoeffs_apply (N : ℕ) (v₀ : Fin 3 → ℝ) (r s : Fin (N + 1)) :
    constVec3ModalCoeffs N v₀ r s = if r = 0 ∧ s = 0 then v₀ else 0 := rfl

/-- Constant `3 × 3` matrix modal coefficient array placing `M₀` in mode `(0, 0)` only. -/
def constMat3ModalCoeffs (N : ℕ) (M₀ : Matrix (Fin 3) (Fin 3) ℝ) (r s : Fin (N + 1)) :
    Matrix (Fin 3) (Fin 3) ℝ := if r = 0 ∧ s = 0 then M₀ else 0
theorem constMat3ModalCoeffs_def (N : ℕ) (M₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    constMat3ModalCoeffs N M₀ = fun r s ↦ if r = 0 ∧ s = 0 then M₀ else 0 := rfl
@[simp, grind =] theorem constMat3ModalCoeffs_apply (N : ℕ) (M₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (r s : Fin (N + 1)) : constMat3ModalCoeffs N M₀ r s = if r = 0 ∧ s = 0 then M₀ else 0 := rfl

private theorem exists_eq_sum_legendre_of_natDegree_le :
    ∀ (N : ℕ) {p : ℝ[X]}, p.natDegree ≤ N →
      ∃ a : Fin (N + 1) → ℝ, p = ∑ r : Fin (N + 1), Polynomial.C (a r) * Polynomial.legendre r.1
  | 0, p, hp => by
    refine ⟨fun _r ↦ p.coeff 0, ?_⟩
    rw [Fin.sum_univ_one, Fin.val_zero, Polynomial.legendre_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  | N + 1, p, hp => by
    set L : ℝ[X] := Polynomial.legendre (N + 1)
    have hLdeg : L.natDegree = N + 1 := Polynomial.natDegree_legendre (N + 1)
    have hLcoeff : L.coeff (N + 1) ≠ 0 := by
      rw [← hLdeg, Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero (N + 1))
    set c : ℝ := p.coeff (N + 1) / L.coeff (N + 1)
    set q : ℝ[X] := p - Polynomial.C c * L
    have hqdeg : q.natDegree ≤ N := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
      simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
      · simp [c, div_mul_cancel₀ _ hLcoeff]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hLdeg.trans_lt hgt), mul_zero, sub_self]
    obtain ⟨a₀, ha₀⟩ := exists_eq_sum_legendre_of_natDegree_le N hqdeg
    refine ⟨Fin.snoc a₀ c, ?_⟩; rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
    rw [← ha₀]; dsimp only [q, L]; abel

/-- One-dimensional LGL Lagrange-to-Legendre modal coefficient transform
`\widehat u_r = γ_r⁻¹ ∫_{-1}^1 (I_N u)(ξ) P_r(ξ) dξ` on `(N + 1)` reference LGL nodes. -/
noncomputable def nodalToLegendre1D (N : ℕ) (u : Fin (N + 1) → ℝ) (r : Fin (N + 1)) : ℝ :=
  (legendreNormSq r.1)⁻¹ * ∫ ξ in (-1 : ℝ)..1,
    (Lagrange.interpolate Finset.univ (gllRefNodes N) u).eval ξ * (Polynomial.legendre r.1).eval ξ
theorem nodalToLegendre1D_def (N : ℕ) (u : Fin (N + 1) → ℝ) :
    nodalToLegendre1D N u = fun r ↦ (legendreNormSq r.1)⁻¹ * ∫ ξ in (-1 : ℝ)..1,
      (Lagrange.interpolate Finset.univ (gllRefNodes N) u).eval ξ *
        (Polynomial.legendre r.1).eval ξ := rfl
@[simp, grind =] theorem nodalToLegendre1D_apply (N : ℕ) (u : Fin (N + 1) → ℝ) (r : Fin (N + 1)) :
    nodalToLegendre1D N u r = (legendreNormSq r.1)⁻¹ * ∫ ξ in (-1 : ℝ)..1,
      (Lagrange.interpolate Finset.univ (gllRefNodes N) u).eval ξ *
        (Polynomial.legendre r.1).eval ξ := rfl

/-- **1D Legendre completeness on LGL nodal arrays**: expanding `nodalToLegendre1D N u` in the
Legendre basis `P_0, …, P_N` reproduces the Lagrange interpolant through `gllRefNodes N`. -/
theorem sum_nodalToLegendre1D_mul_legendre (N : ℕ) (u : Fin (N + 1) → ℝ) (ξ : ℝ) :
    ∑ r : Fin (N + 1), nodalToLegendre1D N u r * (Polynomial.legendre r.1).eval ξ =
      (Lagrange.interpolate Finset.univ (gllRefNodes N) u).eval ξ := by
  have hpdeg : (Lagrange.interpolate Finset.univ (gllRefNodes N) u).natDegree ≤ N := by
    rw [← gllInterp_def]; exact natDegree_gllInterp_le N u
  obtain ⟨a, ha⟩ := exists_eq_sum_legendre_of_natDegree_le N hpdeg
  have heval : ∀ t : ℝ, (Lagrange.interpolate Finset.univ (gllRefNodes N) u).eval t =
      ∑ k : Fin (N + 1), a k * (Polynomial.legendre k.1).eval t := fun t ↦ by
    rw [ha, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun k _hk ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hcoeff : ∀ r : Fin (N + 1), nodalToLegendre1D N u r = a r := fun r ↦ by
    rw [nodalToLegendre1D_apply]; simp_rw [heval]
    rw [integral_1d_legendre_proj, inv_mul_cancel_left₀ (legendreNormSq_ne_zero r.1)]
  simp_rw [hcoeff]; exact (heval ξ).symm

/-- Evaluating the 1D Legendre modal expansion of `nodalToLegendre1D N u` at `gllRefNodes N i`
recovers `u i`. -/
theorem sum_nodalToLegendre1D_mul_legendre_node (N : ℕ) (u : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : ∑ r : Fin (N + 1),
      nodalToLegendre1D N u r * (Polynomial.legendre r.1).eval (gllRefNodes N i) = u i := by
  rw [sum_nodalToLegendre1D_mul_legendre, ← gllInterp_def, eval_gllInterp_node]

/-- On any constant 1D nodal array `fun _ ↦ c`, `nodalToLegendre1D` places `c` in mode `0` and `0`
in all higher modes `r ≠ 0`. -/
theorem nodalToLegendre1D_const (N : ℕ) (c : ℝ) (r : Fin (N + 1)) :
    nodalToLegendre1D N (fun _i ↦ c) r = if r = 0 then c else 0 := by
  have hinterp : ∀ ξ : ℝ, (Lagrange.interpolate Finset.univ (gllRefNodes N) (fun _i ↦ c)).eval ξ =
      ∑ k : Fin (N + 1), (if k = 0 then c else 0) * (Polynomial.legendre k.1).eval ξ := fun ξ ↦ by
    have hconst : (Lagrange.interpolate Finset.univ (gllRefNodes N) (fun _i ↦ c)).eval ξ = c := by
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, ← Finset.mul_sum,
        ← Polynomial.eval_finsetSum,
        Lagrange.sum_basis (injective_gllRefNodes N).injOn Finset.univ_nonempty,
        Polynomial.eval_one, mul_one]
    rw [hconst, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (N + 1)))]
    have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin (N + 1)),
        (if k = 0 then c else 0) * (Polynomial.legendre k.1).eval ξ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
    rw [hrest, add_zero]; simp [Polynomial.legendre_zero]
  rw [nodalToLegendre1D_apply]; simp_rw [hinterp]
  rw [integral_1d_legendre_proj, inv_mul_cancel_left₀ (legendreNormSq_ne_zero r.1)]

/-- Two-dimensional tensor-product LGL nodal-to-modal Legendre transform mapping a scalar nodal
array `u : Fin (N + 1) → Fin (N + 1) → ℝ` to Legendre coefficients `\widehat u_{rs}`. -/
noncomputable def nodalToModalScalar (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (r s : Fin (N + 1)) : ℝ := nodalToLegendre1D N (fun i ↦ nodalToLegendre1D N (u i) s) r
theorem nodalToModalScalar_def (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) :
    nodalToModalScalar N u =
      fun r s ↦ nodalToLegendre1D N (fun i ↦ nodalToLegendre1D N (u i) s) r := rfl
@[simp, grind =] theorem nodalToModalScalar_apply (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ)
    (r s : Fin (N + 1)) :
    nodalToModalScalar N u r s = nodalToLegendre1D N (fun i ↦ nodalToLegendre1D N (u i) s) r := rfl

/-- Two-dimensional componentwise LGL nodal-to-modal Legendre transform for `ℝ³`-valued fields. -/
noncomputable def nodalToModalVec3 (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ))
    (r s : Fin (N + 1)) (c : Fin 3) : ℝ := nodalToModalScalar N (fun i j ↦ u i j c) r s
theorem nodalToModalVec3_def (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)) :
    nodalToModalVec3 N u = fun r s c ↦ nodalToModalScalar N (fun i j ↦ u i j c) r s := rfl
@[simp, grind =] theorem nodalToModalVec3_apply (N : ℕ)
    (u : Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)) (r s : Fin (N + 1)) (c : Fin 3) :
    nodalToModalVec3 N u r s c = nodalToModalScalar N (fun i j ↦ u i j c) r s := rfl

/-- Two-dimensional entrywise LGL nodal-to-modal Legendre transform for `3 × 3` matrix fields. -/
noncomputable def nodalToModalMat3 (N : ℕ)
    (u : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) (r s : Fin (N + 1)) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b ↦ nodalToModalScalar N (fun i j ↦ u i j a b) r s
theorem nodalToModalMat3_def (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) :
    nodalToModalMat3 N u =
      fun r s ↦ Matrix.of fun a b ↦ nodalToModalScalar N (fun i j ↦ u i j a b) r s := rfl
@[simp, grind =] theorem nodalToModalMat3_apply (N : ℕ)
    (u : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) (r s : Fin (N + 1)) (a b : Fin 3) :
    nodalToModalMat3 N u r s a b = nodalToModalScalar N (fun i j ↦ u i j a b) r s := rfl

/-- **Exact 2D nodal-to-modal completeness**: evaluating `modalScalarEval` on
`nodalToModalScalar N u` reproduces `nodalExpansion2D (gllRefNodes N) (gllRefNodes N)` on `ℝ²`. -/
theorem modalScalarEval_nodalToModalScalar_eq_nodalExpansion2D (N : ℕ)
    (u : Fin (N + 1) → Fin (N + 1) → ℝ) (ξ₁ ξ₂ : ℝ) :
    modalScalarEval N (nodalToModalScalar N u) ξ₁ ξ₂ =
      nodalExpansion2D (gllRefNodes N) (gllRefNodes N) (Function.uncurry u) ξ₁ ξ₂ := by
  have heval1D : ∀ (v : Fin (N + 1) → ℝ) (t : ℝ),
      (Lagrange.interpolate Finset.univ (gllRefNodes N) v).eval t =
        ∑ i : Fin (N + 1), v i * (Lagrange.basis Finset.univ (gllRefNodes N) i).eval t :=
    fun v t ↦ by
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun i _hi ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C]
  rw [modalScalarEval_eq_sum_snd]
  simp_rw [nodalToModalScalar_apply, sum_nodalToLegendre1D_mul_legendre, heval1D]
  calc (∑ s : Fin (N + 1), (∑ i : Fin (N + 1),
        nodalToLegendre1D N (u i) s * (Lagrange.basis Finset.univ (gllRefNodes N) i).eval ξ₁) *
        (Polynomial.legendre s.1).eval ξ₂)
      = ∑ s : Fin (N + 1), ∑ i : Fin (N + 1),
          (Lagrange.basis Finset.univ (gllRefNodes N) i).eval ξ₁ *
            (nodalToLegendre1D N (u i) s * (Polynomial.legendre s.1).eval ξ₂) :=
        Finset.sum_congr rfl fun s _hs ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _hi ↦ by ring
    _ = ∑ i : Fin (N + 1), (Lagrange.basis Finset.univ (gllRefNodes N) i).eval ξ₁ *
          ∑ s : Fin (N + 1), nodalToLegendre1D N (u i) s * (Polynomial.legendre s.1).eval ξ₂ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _hi ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin (N + 1), (Lagrange.basis Finset.univ (gllRefNodes N) i).eval ξ₁ *
          ∑ j : Fin (N + 1), u i j * (Lagrange.basis Finset.univ (gllRefNodes N) j).eval ξ₂ := by
        refine Finset.sum_congr rfl fun i _hi ↦ ?_
        rw [sum_nodalToLegendre1D_mul_legendre, heval1D]
    _ = nodalExpansion2D (gllRefNodes N) (gllRefNodes N) (Function.uncurry u) ξ₁ ξ₂ := by
        rw [nodalExpansion2D_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _hi ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _hj ↦ ?_
        rw [tensorLagrange2D_apply]; dsimp only [Function.uncurry]; ring

/-- Evaluating `modalScalarEval` on `nodalToModalScalar N u` at `(gllRefNodes N i, gllRefNodes N j)`
recovers the exact nodal value `u i j`. -/
theorem modalScalarEval_nodalToModalScalar_node (N : ℕ)
    (u : Fin (N + 1) → Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    modalScalarEval N (nodalToModalScalar N u) (gllRefNodes N i) (gllRefNodes N j) = u i j := by
  rw [modalScalarEval_nodalToModalScalar_eq_nodalExpansion2D]
  simpa using nodalExpansion2D_node (injective_gllRefNodes N) (injective_gllRefNodes N)
    (Function.uncurry u) (i, j)

/-- **2D integral characterization of `nodalToModalScalar`**: the tensor-product 1D transform
coincides with the normalized 2D `L²([-1, 1]²)` Legendre projection of `nodalExpansion2D`. -/
theorem nodalToModalScalar_integral_eq (N : ℕ)
    (u : Fin (N + 1) → Fin (N + 1) → ℝ) (r s : Fin (N + 1)) :
    nodalToModalScalar N u r s = (legendreNormSq r.1 * legendreNormSq s.1)⁻¹ *
      ∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
        nodalExpansion2D (gllRefNodes N) (gllRefNodes N) (Function.uncurry u) ξ₁ ξ₂ *
          (Polynomial.legendre r.1).eval ξ₁ * (Polynomial.legendre s.1).eval ξ₂ := by
  simp_rw [← modalScalarEval_nodalToModalScalar_eq_nodalExpansion2D]
  exact (modalScalarCoeff_eq_integral N (nodalToModalScalar N u) r s).symm

/-- **2D Parseval identity for LGL nodal arrays**: the `L²([-1, 1]²)` energy of `nodalExpansion2D`
equals the weighted modal energy sum `∑_{r,s} γ_r γ_s (\widehat u_{rs})²`. -/
theorem integral_nodalExpansion2D_sq (N : ℕ) (u : Fin (N + 1) → Fin (N + 1) → ℝ) :
    (∫ ξ₁ in (-1 : ℝ)..1, ∫ ξ₂ in (-1 : ℝ)..1,
        (nodalExpansion2D (gllRefNodes N) (gllRefNodes N) (Function.uncurry u) ξ₁ ξ₂) ^ 2) =
      ∑ r : Fin (N + 1), ∑ s : Fin (N + 1),
        legendreNormSq r.1 * legendreNormSq s.1 * (nodalToModalScalar N u r s) ^ 2 := by
  simp_rw [← modalScalarEval_nodalToModalScalar_eq_nodalExpansion2D]
  exact integral_modalScalarEval_sq N (nodalToModalScalar N u)

/-- Spatially constant scalar nodal fields map under `nodalToModalScalar` to `constModalCoeffs`. -/
@[simp] theorem nodalToModalScalar_const (N : ℕ) (c : ℝ) :
    nodalToModalScalar N (fun _i _j ↦ c) = constModalCoeffs N c := by
  ext r s; rw [nodalToModalScalar_apply]; simp_rw [nodalToLegendre1D_const]
  rw [constModalCoeffs_apply]; split_ifs with hrs hr hs <;> tauto
/-- Spatially constant `3`-vector nodal fields map to `constVec3ModalCoeffs`. -/
@[simp] theorem nodalToModalVec3_const (N : ℕ) (v₀ : Fin 3 → ℝ) :
    nodalToModalVec3 N (fun _i _j ↦ v₀) = constVec3ModalCoeffs N v₀ := by
  ext r s k; rw [nodalToModalVec3_apply,
    congrFun (congrFun (nodalToModalScalar_const N (v₀ k)) r) s,
    constModalCoeffs_apply, constVec3ModalCoeffs_apply]; split_ifs <;> rfl
/-- Spatially constant `3 × 3` matrix nodal fields map to `constMat3ModalCoeffs`. -/
@[simp] theorem nodalToModalMat3_const (N : ℕ) (M₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    nodalToModalMat3 N (fun _i _j ↦ M₀) = constMat3ModalCoeffs N M₀ := by
  ext r s a b; rw [nodalToModalMat3_apply,
    congrFun (congrFun (nodalToModalScalar_const N (M₀ a b)) r) s,
    constModalCoeffs_apply, constMat3ModalCoeffs_apply]; split_ifs <;> rfl

end ModalExpansion

/-! ### 2. Elementwise Modal Indicator, Roundoff Floor, and Clipped Logistic Map -/
section ElementModalIndicator

/-- Squared Euclidean norm `‖v‖₂² = ∑_{k=0}^2 v_k²` on `ℝ³`. -/
def vecNormSq3 (v : Fin 3 → ℝ) : ℝ := ∑ k : Fin 3, (v k) ^ 2
theorem vecNormSq3_def (v : Fin 3 → ℝ) : vecNormSq3 v = ∑ k : Fin 3, (v k) ^ 2 := rfl
theorem vecNormSq3_nonneg (v : Fin 3 → ℝ) : 0 ≤ vecNormSq3 v :=
  Finset.sum_nonneg fun k _hk ↦ sq_nonneg (v k)
@[simp, grind =] theorem vecNormSq3_zero : vecNormSq3 0 = 0 := by simp [vecNormSq3_def]
theorem vecNormSq3_eq_dotProduct (v : Fin 3 → ℝ) : vecNormSq3 v = v ⬝ᵥ v := by
  simp [vecNormSq3_def, dotProduct, sq]
/-- Thermodynamic scalar modal sensor `Z = ρ p` on a reduced GPR state `U`. -/
noncomputable def rhoPressureSensor (C : GPRClosure) (U : ReducedGPRState) : ℝ :=
  recoveredDensity C.ρ₀ U * C.pressure U
theorem rhoPressureSensor_def (C : GPRClosure) (U : ReducedGPRState) :
    rhoPressureSensor C U = recoveredDensity C.ρ₀ U * C.pressure U := rfl
/-- Trace-free distortional matrix sensor `\mathrm{dev}(Aᵀ A)` via `Elasticity.deviatoric`. -/
noncomputable def deviatoricDistortionSensor (U : ReducedGPRState) : Matrix (Fin 3) (Fin 3) ℝ :=
  deviatoric (U.Aᵀ * U.A)
theorem deviatoricDistortionSensor_def (U : ReducedGPRState) :
    deviatoricDistortionSensor U = deviatoric (U.Aᵀ * U.A) := rfl
/-- Exact equality `\mathrm{dev}(Aᵀ A) = D` linking `Elasticity.deviatoric` to `distortionDev`. -/
theorem deviatoric_transpose_mul_self (U : ReducedGPRState) :
    deviatoric (U.Aᵀ * U.A) = distortionDev U.A := by
  rw [← distortionMetric_def, ← distortionDev_def]
theorem deviatoricDistortionSensor_eq_distortionDev (U : ReducedGPRState) :
    deviatoricDistortionSensor U = distortionDev U.A := deviatoric_transpose_mul_self U

/-- Single-mode Legendre energy `e_{rs}^Z = γ_r γ_s ‖\widehat Z_{rs}‖_Z²`. -/
noncomputable def modalModeEnergy (r s : ℕ) (normSq : ℝ) : ℝ :=
  legendreNormSq r * legendreNormSq s * normSq
theorem modalModeEnergy_def (r s : ℕ) (normSq : ℝ) :
    modalModeEnergy r s normSq = legendreNormSq r * legendreNormSq s * normSq := rfl
theorem modalModeEnergy_nonneg (r s : ℕ) {normSq : ℝ} (h : 0 ≤ normSq) :
    0 ≤ modalModeEnergy r s normSq :=
  mul_nonneg (mul_nonneg (legendreNormSq_nonneg r) (legendreNormSq_nonneg s)) h
@[simp, grind =] theorem modalModeEnergy_zero (r s : ℕ) : modalModeEnergy r s 0 = 0 := by
  simp [modalModeEnergy_def]
/-- Scalar group modal energy `e_{rs}^Z = γ_r γ_s |\widehat Z_{rs}|²`. -/
noncomputable def scalarModalEnergy (N : ℕ) (zHat : Fin (N + 1) → Fin (N + 1) → ℝ)
    (r s : Fin (N + 1)) : ℝ := modalModeEnergy r.1 s.1 ((zHat r s) ^ 2)
theorem scalarModalEnergy_def (N : ℕ) (zHat : Fin (N + 1) → Fin (N + 1) → ℝ) (r s : Fin (N + 1)) :
    scalarModalEnergy N zHat r s = modalModeEnergy r.1 s.1 ((zHat r s) ^ 2) := rfl
theorem scalarModalEnergy_nonneg (N : ℕ) (zHat : Fin (N + 1) → Fin (N + 1) → ℝ)
    (r s : Fin (N + 1)) : 0 ≤ scalarModalEnergy N zHat r s :=
  modalModeEnergy_nonneg r.1 s.1 (sq_nonneg _)
theorem scalarModalEnergy_constModalCoeffs_of_ne (N : ℕ) (c : ℝ) {r s : Fin (N + 1)}
    (hne : (r, s) ≠ (0, 0)) : scalarModalEnergy N (constModalCoeffs N c) r s = 0 := by
  have hnot : ¬(r = 0 ∧ s = 0) := fun ⟨hr, hs⟩ ↦ hne (Prod.ext hr hs)
  simp [scalarModalEnergy_def, constModalCoeffs_apply, hnot]
/-- Euclidean `3`-vector group modal energy `e_{rs}^Z = γ_r γ_s ‖\widehat Z_{rs}‖₂²`. -/
noncomputable def vec3ModalEnergy (N : ℕ) (vHat : Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ))
    (r s : Fin (N + 1)) : ℝ := modalModeEnergy r.1 s.1 (vecNormSq3 (vHat r s))
theorem vec3ModalEnergy_def (N : ℕ) (vHat : Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ))
    (r s : Fin (N + 1)) :
    vec3ModalEnergy N vHat r s = modalModeEnergy r.1 s.1 (vecNormSq3 (vHat r s)) := rfl
theorem vec3ModalEnergy_nonneg (N : ℕ) (vHat : Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ))
    (r s : Fin (N + 1)) : 0 ≤ vec3ModalEnergy N vHat r s :=
  modalModeEnergy_nonneg r.1 s.1 (vecNormSq3_nonneg _)
theorem vec3ModalEnergy_constVec3ModalCoeffs_of_ne (N : ℕ) (v₀ : Fin 3 → ℝ) {r s : Fin (N + 1)}
    (hne : (r, s) ≠ (0, 0)) : vec3ModalEnergy N (constVec3ModalCoeffs N v₀) r s = 0 := by
  have hnot : ¬(r = 0 ∧ s = 0) := fun h ↦ hne (Prod.ext h.1 h.2)
  simp [vec3ModalEnergy_def, constVec3ModalCoeffs_apply, hnot]
/-- Frobenius `3 × 3` matrix group modal energy `e_{rs}^Z = γ_r γ_s ‖\widehat Z_{rs}‖_F²`. -/
noncomputable def mat3ModalEnergy (N : ℕ)
    (mHat : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) (r s : Fin (N + 1)) : ℝ :=
  modalModeEnergy r.1 s.1 (frobeniusNormSq (mHat r s))
theorem mat3ModalEnergy_def (N : ℕ)
    (mHat : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) (r s : Fin (N + 1)) :
    mat3ModalEnergy N mHat r s = modalModeEnergy r.1 s.1 (frobeniusNormSq (mHat r s)) := rfl
theorem mat3ModalEnergy_nonneg (N : ℕ)
    (mHat : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) (r s : Fin (N + 1)) :
    0 ≤ mat3ModalEnergy N mHat r s := modalModeEnergy_nonneg r.1 s.1 (frobeniusNormSq_nonneg _)
theorem mat3ModalEnergy_constMat3ModalCoeffs_of_ne (N : ℕ) (M₀ : Matrix (Fin 3) (Fin 3) ℝ)
    {r s : Fin (N + 1)} (hne : (r, s) ≠ (0, 0)) :
    mat3ModalEnergy N (constMat3ModalCoeffs N M₀) r s = 0 := by
  have hnot : ¬(r = 0 ∧ s = 0) := fun h ↦ hne (Prod.ext h.1 h.2)
  simp [mat3ModalEnergy_def, constMat3ModalCoeffs_apply, hnot]

/-- Fixed relative amplitude safeguard `ε_{\mathrm{rel}} = 10⁻⁶`. -/
noncomputable def relFloorTol : ℝ := (10 : ℝ)⁻¹ ^ 6
theorem relFloorTol_def : relFloorTol = (10 : ℝ)⁻¹ ^ 6 := rfl
theorem relFloorTol_pos : 0 < relFloorTol := by rw [relFloorTol_def]; positivity
/-- Element nodal group magnitude `\mathcal{A}_K^Z = \max_{0 ≤ i, j ≤ N} ‖Z_{ij}^K‖_Z`. -/
noncomputable def elemNodalAmplitude (N : ℕ) (nodalNorm : Fin (N + 1) → Fin (N + 1) → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).sup' Finset.univ_nonempty
    fun ij ↦ nodalNorm ij.1 ij.2
theorem elemNodalAmplitude_def (N : ℕ) (nodalNorm : Fin (N + 1) → Fin (N + 1) → ℝ) :
    elemNodalAmplitude N nodalNorm =
      (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).sup' Finset.univ_nonempty
        fun ij ↦ nodalNorm ij.1 ij.2 := rfl
theorem le_elemNodalAmplitude (N : ℕ) (nodalNorm : Fin (N + 1) → Fin (N + 1) → ℝ)
    (i j : Fin (N + 1)) : nodalNorm i j ≤ elemNodalAmplitude N nodalNorm := by
  rw [elemNodalAmplitude_def]; exact Finset.le_sup'
    (fun ij : Fin (N + 1) × Fin (N + 1) ↦ nodalNorm ij.1 ij.2) (Finset.mem_univ (i, j))
theorem elemNodalAmplitude_nonneg (N : ℕ) {nodalNorm : Fin (N + 1) → Fin (N + 1) → ℝ}
    (h : ∀ i j, 0 ≤ nodalNorm i j) : 0 ≤ elemNodalAmplitude N nodalNorm :=
  (h 0 0).trans (le_elemNodalAmplitude N nodalNorm 0 0)
/-- Scale-aware modal roundoff floor `(\max{100 ε_{\mathrm{mach}} s_Z, ε_{\mathrm{rel}} A})²`. -/
noncomputable def modalRoundoffFloor (epsMach sZ ampZ : ℝ) : ℝ :=
  (max (100 * epsMach * sZ) (relFloorTol * ampZ)) ^ 2
theorem modalRoundoffFloor_def (epsMach sZ ampZ : ℝ) :
    modalRoundoffFloor epsMach sZ ampZ = (max (100 * epsMach * sZ) (relFloorTol * ampZ)) ^ 2 := rfl
theorem modalRoundoffFloor_pos (epsMach sZ ampZ : ℝ) (heps : 0 < epsMach) (hs : 0 < sZ) :
    0 < modalRoundoffFloor epsMach sZ ampZ := by
  rw [modalRoundoffFloor_def]; exact sq_pos_of_pos (lt_of_lt_of_le (by positivity) (le_max_left ..))

/-- Highest `x`-band modal energy ratio `∑_s e_{Ns}^Z / \max{∑_{r,s} e_{rs}^Z, ε}`. -/
noncomputable def modalTopRatioX (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) (epsFloor : ℝ) : ℝ :=
  (∑ s : Fin (N + 1), e (Fin.last N) s) / max (∑ r : Fin (N + 1), ∑ s : Fin (N + 1), e r s) epsFloor
theorem modalTopRatioX_def (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) (epsFloor : ℝ) :
    modalTopRatioX N e epsFloor = (∑ s : Fin (N + 1), e (Fin.last N) s) /
      max (∑ r : Fin (N + 1), ∑ s : Fin (N + 1), e r s) epsFloor := rfl
/-- Highest `y`-band modal energy ratio `∑_r e_{rN}^Z / \max{∑_{r,s} e_{rs}^Z, ε}`. -/
noncomputable def modalTopRatioY (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) (epsFloor : ℝ) : ℝ :=
  (∑ r : Fin (N + 1), e r (Fin.last N)) / max (∑ r : Fin (N + 1), ∑ s : Fin (N + 1), e r s) epsFloor
theorem modalTopRatioY_def (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) (epsFloor : ℝ) :
    modalTopRatioY N e epsFloor = (∑ r : Fin (N + 1), e r (Fin.last N)) /
      max (∑ r : Fin (N + 1), ∑ s : Fin (N + 1), e r s) epsFloor := rfl
private theorem modalTopRatioY_eq_swap (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ)
    (epsFloor : ℝ) : modalTopRatioY N e epsFloor = modalTopRatioX N (fun s r ↦ e r s) epsFloor := by
  rw [modalTopRatioY_def, modalTopRatioX_def, Finset.sum_comm]
/-- Penultimate `x`-band modal energy ratio (vanishing at `N = 0`). -/
noncomputable def modalPenultRatioX (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ)
    (epsFloor : ℝ) : ℝ :=
  (∑ r ∈ Finset.univ.filter (fun r : Fin (N + 1) ↦ r.1 + 1 = N), ∑ s : Fin (N + 1), e r s) /
    max (∑ r ∈ Finset.univ.filter (fun r : Fin (N + 1) ↦ r.1 < N), ∑ s : Fin (N + 1), e r s)
      epsFloor
theorem modalPenultRatioX_def (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) (epsFloor : ℝ) :
    modalPenultRatioX N e epsFloor =
      (∑ r ∈ Finset.univ.filter (fun r : Fin (N + 1) ↦ r.1 + 1 = N), ∑ s : Fin (N + 1), e r s) /
        max (∑ r ∈ Finset.univ.filter (fun r : Fin (N + 1) ↦ r.1 < N), ∑ s : Fin (N + 1), e r s)
          epsFloor := rfl
theorem modalPenultRatioX_eq_of_one_le {N : ℕ} (hN : 1 ≤ N)
    (e : Fin (N + 1) → Fin (N + 1) → ℝ) (epsFloor : ℝ) :
    modalPenultRatioX N e epsFloor = (∑ s : Fin (N + 1), e ⟨N - 1, by omega⟩ s) /
      max (∑ r ∈ Finset.univ.filter (fun r : Fin (N + 1) ↦ r.1 ≤ N - 1), ∑ s : Fin (N + 1), e r s)
        epsFloor := by
  rw [modalPenultRatioX_def]
  have hsing : Finset.univ.filter (fun r : Fin (N + 1) ↦ r.1 + 1 = N) = {⟨N - 1, by omega⟩} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  have hlow : Finset.univ.filter (fun r : Fin (N + 1) ↦ r.1 < N) =
      Finset.univ.filter (fun r : Fin (N + 1) ↦ r.1 ≤ N - 1) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hsing, Finset.sum_singleton, hlow]
/-- Penultimate `y`-band modal energy ratio (vanishing at `N = 0`). -/
noncomputable def modalPenultRatioY (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ)
    (epsFloor : ℝ) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s : Fin (N + 1) ↦ s.1 + 1 = N), ∑ r : Fin (N + 1), e r s) /
    max (∑ s ∈ Finset.univ.filter (fun s : Fin (N + 1) ↦ s.1 < N), ∑ r : Fin (N + 1), e r s)
      epsFloor
theorem modalPenultRatioY_def (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) (epsFloor : ℝ) :
    modalPenultRatioY N e epsFloor =
      (∑ s ∈ Finset.univ.filter (fun s : Fin (N + 1) ↦ s.1 + 1 = N), ∑ r : Fin (N + 1), e r s) /
        max (∑ s ∈ Finset.univ.filter (fun s : Fin (N + 1) ↦ s.1 < N), ∑ r : Fin (N + 1), e r s)
          epsFloor := rfl
theorem modalPenultRatioY_eq_of_one_le {N : ℕ} (hN : 1 ≤ N)
    (e : Fin (N + 1) → Fin (N + 1) → ℝ) (epsFloor : ℝ) :
    modalPenultRatioY N e epsFloor = (∑ r : Fin (N + 1), e r ⟨N - 1, by omega⟩) /
      max (∑ s ∈ Finset.univ.filter (fun s : Fin (N + 1) ↦ s.1 ≤ N - 1), ∑ r : Fin (N + 1), e r s)
        epsFloor := modalPenultRatioX_eq_of_one_le hN (fun s r ↦ e r s) epsFloor
/-- Full directional `x`-modal ratio `E_{Z,K}^x = \max{E_{\mathrm{top}}^x, E_{\mathrm{pen}}^x}`. -/
noncomputable def modalDirRatioX (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) (epsFloor : ℝ) : ℝ :=
  max (modalTopRatioX N e epsFloor) (modalPenultRatioX N e epsFloor)
theorem modalDirRatioX_def (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) (epsFloor : ℝ) :
    modalDirRatioX N e epsFloor =
      max (modalTopRatioX N e epsFloor) (modalPenultRatioX N e epsFloor) := rfl
/-- Full directional `y`-modal ratio `E_{Z,K}^y = \max{E_{\mathrm{top}}^y, E_{\mathrm{pen}}^y}`. -/
noncomputable def modalDirRatioY (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) (epsFloor : ℝ) : ℝ :=
  max (modalTopRatioY N e epsFloor) (modalPenultRatioY N e epsFloor)
theorem modalDirRatioY_def (N : ℕ) (e : Fin (N + 1) → Fin (N + 1) → ℝ) (epsFloor : ℝ) :
    modalDirRatioY N e epsFloor =
      max (modalTopRatioY N e epsFloor) (modalPenultRatioY N e epsFloor) := rfl
private theorem div_max_floor_mem_Icc {num tot epsFloor : ℝ} (hnum0 : 0 ≤ num)
    (hle : num ≤ tot) (heps : 0 < epsFloor) : num / max tot epsFloor ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < max tot epsFloor := lt_of_lt_of_le heps (le_max_right _ _)
  exact ⟨div_nonneg hnum0 hden.le, (div_le_one hden).mpr (hle.trans (le_max_left _ _))⟩
theorem modalTopRatioX_mem_Icc (N : ℕ) {e : Fin (N + 1) → Fin (N + 1) → ℝ} {epsFloor : ℝ}
    (he : ∀ r s, 0 ≤ e r s) (heps : 0 < epsFloor) :
    modalTopRatioX N e epsFloor ∈ Set.Icc (0 : ℝ) 1 := by
  rw [modalTopRatioX_def]; exact div_max_floor_mem_Icc (Finset.sum_nonneg fun s _hs ↦ he _ s)
    (Finset.single_le_sum (fun r _hr ↦ Finset.sum_nonneg fun s _hs ↦ he r s)
      (Finset.mem_univ (Fin.last N))) heps
theorem modalTopRatioY_mem_Icc (N : ℕ) {e : Fin (N + 1) → Fin (N + 1) → ℝ} {epsFloor : ℝ}
    (he : ∀ r s, 0 ≤ e r s) (heps : 0 < epsFloor) :
    modalTopRatioY N e epsFloor ∈ Set.Icc (0 : ℝ) 1 := by
  rw [modalTopRatioY_eq_swap]; exact modalTopRatioX_mem_Icc N (fun s r ↦ he r s) heps
theorem modalPenultRatioX_mem_Icc (N : ℕ) {e : Fin (N + 1) → Fin (N + 1) → ℝ} {epsFloor : ℝ}
    (he : ∀ r s, 0 ≤ e r s) (heps : 0 < epsFloor) :
    modalPenultRatioX N e epsFloor ∈ Set.Icc (0 : ℝ) 1 := by
  rw [modalPenultRatioX_def]; refine div_max_floor_mem_Icc
    (Finset.sum_nonneg fun r _hr ↦ Finset.sum_nonneg fun s _hs ↦ he r s) ?_ heps
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun r _hr1 _hr2 ↦ Finset.sum_nonneg fun s _hs ↦ he r s
  intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
theorem modalPenultRatioY_mem_Icc (N : ℕ) {e : Fin (N + 1) → Fin (N + 1) → ℝ} {epsFloor : ℝ}
    (he : ∀ r s, 0 ≤ e r s) (heps : 0 < epsFloor) :
    modalPenultRatioY N e epsFloor ∈ Set.Icc (0 : ℝ) 1 :=
  modalPenultRatioX_mem_Icc N (fun s r ↦ he r s) heps
theorem modalDirRatioX_mem_Icc (N : ℕ) {e : Fin (N + 1) → Fin (N + 1) → ℝ} {epsFloor : ℝ}
    (he : ∀ r s, 0 ≤ e r s) (heps : 0 < epsFloor) :
    modalDirRatioX N e epsFloor ∈ Set.Icc (0 : ℝ) 1 := by
  rw [modalDirRatioX_def]; exact ⟨(modalTopRatioX_mem_Icc N he heps).1.trans (le_max_left _ _),
    max_le (modalTopRatioX_mem_Icc N he heps).2 (modalPenultRatioX_mem_Icc N he heps).2⟩
theorem modalDirRatioY_mem_Icc (N : ℕ) {e : Fin (N + 1) → Fin (N + 1) → ℝ} {epsFloor : ℝ}
    (he : ∀ r s, 0 ≤ e r s) (heps : 0 < epsFloor) :
    modalDirRatioY N e epsFloor ∈ Set.Icc (0 : ℝ) 1 := by
  rw [modalDirRatioY_def]; exact ⟨(modalTopRatioY_mem_Icc N he heps).1.trans (le_max_left _ _),
    max_le (modalTopRatioY_mem_Icc N he heps).2 (modalPenultRatioY_mem_Icc N he heps).2⟩

/-- Combined element modal ratio across `Z ∈ {ρ p, A, J}`, omitting `J` when `activeJ = false`. -/
def combineModalGroups (activeJ : Bool) (ratioRhoP ratioA ratioJ : ℝ) : ℝ :=
  if activeJ then max (max ratioRhoP ratioA) ratioJ else max ratioRhoP ratioA
theorem combineModalGroups_def (activeJ : Bool) (ratioRhoP ratioA ratioJ : ℝ) :
    combineModalGroups activeJ ratioRhoP ratioA ratioJ =
      if activeJ then max (max ratioRhoP ratioA) ratioJ else max ratioRhoP ratioA := rfl
@[simp] theorem combineModalGroups_zero (activeJ : Bool) :
    combineModalGroups activeJ 0 0 0 = 0 := by cases activeJ <;> simp [combineModalGroups_def]
/-- Full element modal sensor `E_K = \max_{Z ∈ {ρ p, A, J}} \max{E_{Z,K}^x, E_{Z,K}^y}`. -/
noncomputable def modalSensorFull (N : ℕ) (activeJ : Bool)
    (eRhoP eA eJ : Fin (N + 1) → Fin (N + 1) → ℝ) (floorRhoP floorA floorJ : ℝ) : ℝ :=
  combineModalGroups activeJ
    (max (modalDirRatioX N eRhoP floorRhoP) (modalDirRatioY N eRhoP floorRhoP))
    (max (modalDirRatioX N eA floorA) (modalDirRatioY N eA floorA))
    (max (modalDirRatioX N eJ floorJ) (modalDirRatioY N eJ floorJ))
theorem modalSensorFull_def (N : ℕ) (activeJ : Bool)
    (eRhoP eA eJ : Fin (N + 1) → Fin (N + 1) → ℝ) (floorRhoP floorA floorJ : ℝ) :
    modalSensorFull N activeJ eRhoP eA eJ floorRhoP floorA floorJ = combineModalGroups activeJ
      (max (modalDirRatioX N eRhoP floorRhoP) (modalDirRatioY N eRhoP floorRhoP))
      (max (modalDirRatioX N eA floorA) (modalDirRatioY N eA floorA))
      (max (modalDirRatioX N eJ floorJ) (modalDirRatioY N eJ floorJ)) := rfl
/-- Highest-band element modal sensor `E_K^{\mathrm{top}}` across `Z ∈ {ρ p, A, J}`. -/
noncomputable def modalSensorTop (N : ℕ) (activeJ : Bool)
    (eRhoP eA eJ : Fin (N + 1) → Fin (N + 1) → ℝ) (floorRhoP floorA floorJ : ℝ) : ℝ :=
  combineModalGroups activeJ
    (max (modalTopRatioX N eRhoP floorRhoP) (modalTopRatioY N eRhoP floorRhoP))
    (max (modalTopRatioX N eA floorA) (modalTopRatioY N eA floorA))
    (max (modalTopRatioX N eJ floorJ) (modalTopRatioY N eJ floorJ))
theorem modalSensorTop_def (N : ℕ) (activeJ : Bool)
    (eRhoP eA eJ : Fin (N + 1) → Fin (N + 1) → ℝ) (floorRhoP floorA floorJ : ℝ) :
    modalSensorTop N activeJ eRhoP eA eJ floorRhoP floorA floorJ = combineModalGroups activeJ
      (max (modalTopRatioX N eRhoP floorRhoP) (modalTopRatioY N eRhoP floorRhoP))
      (max (modalTopRatioX N eA floorA) (modalTopRatioY N eA floorA))
      (max (modalTopRatioX N eJ floorJ) (modalTopRatioY N eJ floorJ)) := rfl

/-- Degree-dependent modal threshold `Θ_N^{\mathrm{mod}} = 0.5 · 10^{-1.8 (N + 1)^{1/4}}`. -/
noncomputable def modalThreshold (N : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (10 : ℝ) ^ (-(9 / 5 : ℝ) * ((N : ℝ) + 1) ^ (1 / 4 : ℝ))
theorem modalThreshold_def (N : ℕ) : modalThreshold N =
    (1 / 2 : ℝ) * (10 : ℝ) ^ (-(9 / 5 : ℝ) * ((N : ℝ) + 1) ^ (1 / 4 : ℝ)) := rfl
theorem modalThreshold_pos (N : ℕ) : 0 < modalThreshold N := by
  rw [modalThreshold_def]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
/-- Sharpness slope `\log 9999` of Hennemann's logistic map. -/
noncomputable def hennemannSharpness : ℝ := Real.log 9999
theorem hennemannSharpness_def : hennemannSharpness = Real.log 9999 := rfl
theorem hennemannSharpness_pos : 0 < hennemannSharpness := Real.log_pos (by norm_num)
/-- Hennemann increasing logistic map `Λ(r) = 1 / (1 + \exp[-(\log 9999)(r - 1)])`. -/
noncomputable def hennemannLogistic (r : ℝ) : ℝ :=
  1 / (1 + Real.exp (-hennemannSharpness * (r - 1)))
theorem hennemannLogistic_def (r : ℝ) :
    hennemannLogistic r = 1 / (1 + Real.exp (-hennemannSharpness * (r - 1))) := rfl
@[simp] theorem hennemannLogistic_one : hennemannLogistic 1 = 1 / 2 := by
  norm_num [hennemannLogistic_def]
theorem hennemannLogistic_pos (r : ℝ) : 0 < hennemannLogistic r := by
  rw [hennemannLogistic_def]; have := Real.exp_pos (-hennemannSharpness * (r - 1)); positivity
theorem hennemannLogistic_lt_one (r : ℝ) : hennemannLogistic r < 1 := by
  rw [hennemannLogistic_def]; have := Real.exp_pos (-hennemannSharpness * (r - 1))
  exact (div_lt_one (by linarith)).mpr (by linarith)
theorem hennemannLogistic_zero : hennemannLogistic 0 = 1 / 10000 := by
  rw [hennemannLogistic_def, hennemannSharpness_def,
    show -Real.log 9999 * (0 - 1) = Real.log 9999 by ring, Real.exp_log (by norm_num)]; norm_num
theorem hennemannLogistic_two : hennemannLogistic 2 = 9999 / 10000 := by
  rw [hennemannLogistic_def, hennemannSharpness_def,
    show -Real.log 9999 * (2 - 1) = -Real.log 9999 by ring, Real.exp_neg,
    Real.exp_log (by norm_num)]; norm_num
/-- Strict monotonicity of `hennemannLogistic`. -/
theorem strictMono_hennemannLogistic : StrictMono hennemannLogistic := fun r₁ r₂ hr ↦ by
  rw [hennemannLogistic_def, hennemannLogistic_def]
  have hexp := Real.exp_lt_exp.mpr (show -hennemannSharpness * (r₂ - 1) <
    -hennemannSharpness * (r₁ - 1) by nlinarith [hennemannSharpness_pos])
  exact one_div_lt_one_div_of_lt (by linarith [Real.exp_pos (-hennemannSharpness * (r₂ - 1))])
    (by linarith)

/-- Default endpoint clipping tolerance `ε_{\mathrm{clip}} = 10⁻³`. -/
noncomputable def defaultClipTol : ℝ := (10 : ℝ)⁻¹ ^ 3
theorem defaultClipTol_def : defaultClipTol = (10 : ℝ)⁻¹ ^ 3 := rfl
/-- Endpoint clipping map `\mathcal{C}_{\mathrm{clip}}(a)` onto `[0, 1]`. -/
noncomputable def indicatorClip (epsClip a : ℝ) : ℝ :=
  if a < epsClip then 0 else if 1 - epsClip < a then 1 else a
theorem indicatorClip_def (epsClip a : ℝ) :
    indicatorClip epsClip a = if a < epsClip then 0 else if 1 - epsClip < a then 1 else a := rfl
theorem indicatorClip_mem_Icc (epsClip a : ℝ) (h0 : 0 ≤ epsClip) :
    indicatorClip epsClip a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [indicatorClip_def]; split_ifs with hlt hgt
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨h0.trans (not_lt.mp hlt), (not_lt.mp hgt).trans (by linarith)⟩
theorem monotone_indicatorClip (epsClip : ℝ) (h0 : 0 ≤ epsClip) (h12 : epsClip ≤ 1 / 2) :
    Monotone (indicatorClip epsClip) := fun a₁ a₂ ha ↦ by
  rw [indicatorClip_def, indicatorClip_def]; split_ifs <;> linarith
/-- Clipped Hennemann logistic map `Λ_{\mathrm{clip}} = \mathcal{C}_{\mathrm{clip}} ∘ Λ`. -/
noncomputable def clippedLogistic (r : ℝ) : ℝ :=
  indicatorClip defaultClipTol (hennemannLogistic r)
theorem clippedLogistic_def (r : ℝ) :
    clippedLogistic r = indicatorClip defaultClipTol (hennemannLogistic r) := rfl
theorem clippedLogistic_mem_Icc (r : ℝ) : clippedLogistic r ∈ Set.Icc (0 : ℝ) 1 :=
  indicatorClip_mem_Icc defaultClipTol (hennemannLogistic r) (by norm_num [defaultClipTol_def])
theorem monotone_clippedLogistic : Monotone clippedLogistic := fun r₁ r₂ hr ↦
  monotone_indicatorClip defaultClipTol (by norm_num [defaultClipTol_def])
    (by norm_num [defaultClipTol_def]) (strictMono_hennemannLogistic.monotone hr)
@[simp] theorem clippedLogistic_zero : clippedLogistic 0 = 0 := by
  rw [clippedLogistic_def, hennemannLogistic_zero, indicatorClip_def, defaultClipTol_def]; norm_num
theorem clippedLogistic_eq_zero_of_nonpos {r : ℝ} (hr : r ≤ 0) : clippedLogistic r = 0 :=
  le_antisymm ((monotone_clippedLogistic hr).trans_eq clippedLogistic_zero)
    (clippedLogistic_mem_Icc r).1
@[simp] theorem clippedLogistic_one : clippedLogistic 1 = 1 / 2 := by
  rw [clippedLogistic_def, hennemannLogistic_one, indicatorClip_def, defaultClipTol_def]; norm_num
@[simp] theorem clippedLogistic_two : clippedLogistic 2 = 1 := by
  rw [clippedLogistic_def, hennemannLogistic_two, indicatorClip_def, defaultClipTol_def]; norm_num
/-- Full modal indicator channel `α_{M,K} = Λ_{\mathrm{clip}}(E_K / Θ_N^{\mathrm{mod}})`. -/
noncomputable def modalAlphaFull (N : ℕ) (eK : ℝ) : ℝ := clippedLogistic (eK / modalThreshold N)
theorem modalAlphaFull_def (N : ℕ) (eK : ℝ) :
    modalAlphaFull N eK = clippedLogistic (eK / modalThreshold N) := rfl
/-- Highest-band modal indicator channel `α_{M,K}^{\mathrm{top}}`. -/
noncomputable def modalAlphaTop (N : ℕ) (eKTop : ℝ) : ℝ :=
  clippedLogistic (eKTop / modalThreshold N)
theorem modalAlphaTop_def (N : ℕ) (eKTop : ℝ) :
    modalAlphaTop N eKTop = clippedLogistic (eKTop / modalThreshold N) := rfl
theorem modalAlphaFull_mem_Icc (N : ℕ) (eK : ℝ) : modalAlphaFull N eK ∈ Set.Icc (0 : ℝ) 1 :=
  clippedLogistic_mem_Icc _
theorem modalAlphaTop_mem_Icc (N : ℕ) (eKTop : ℝ) : modalAlphaTop N eKTop ∈ Set.Icc (0 : ℝ) 1 :=
  clippedLogistic_mem_Icc _

end ElementModalIndicator

/-! ### 3. End-to-End LGL Nodal-Field Modal Energies, Floors, and Constant-State Vanishing -/
section NodalElementModalIndicator

/-- Legendre modal energy array `e_{rs}^Z` computed from a scalar LGL nodal array `z`. -/
noncomputable def nodalScalarModalEnergy (N : ℕ) (z : Fin (N + 1) → Fin (N + 1) → ℝ)
    (r s : Fin (N + 1)) : ℝ := scalarModalEnergy N (nodalToModalScalar N z) r s
theorem nodalScalarModalEnergy_def (N : ℕ) (z : Fin (N + 1) → Fin (N + 1) → ℝ) :
    nodalScalarModalEnergy N z = scalarModalEnergy N (nodalToModalScalar N z) := rfl
theorem nodalScalarModalEnergy_nonneg (N : ℕ) (z : Fin (N + 1) → Fin (N + 1) → ℝ)
    (r s : Fin (N + 1)) : 0 ≤ nodalScalarModalEnergy N z r s :=
  scalarModalEnergy_nonneg N (nodalToModalScalar N z) r s
theorem nodalScalarModalEnergy_const_of_ne (N : ℕ) (c : ℝ) {r s : Fin (N + 1)}
    (hne : (r, s) ≠ (0, 0)) : nodalScalarModalEnergy N (fun _i _j ↦ c) r s = 0 := by
  rw [nodalScalarModalEnergy_def, nodalToModalScalar_const]
  exact scalarModalEnergy_constModalCoeffs_of_ne N c hne

/-- Legendre modal energy array `e_{rs}^Z` computed from a `3`-vector LGL nodal array `v`. -/
noncomputable def nodalVec3ModalEnergy (N : ℕ) (v : Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ))
    (r s : Fin (N + 1)) : ℝ := vec3ModalEnergy N (nodalToModalVec3 N v) r s
theorem nodalVec3ModalEnergy_def (N : ℕ) (v : Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)) :
    nodalVec3ModalEnergy N v = vec3ModalEnergy N (nodalToModalVec3 N v) := rfl
theorem nodalVec3ModalEnergy_nonneg (N : ℕ) (v : Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ))
    (r s : Fin (N + 1)) : 0 ≤ nodalVec3ModalEnergy N v r s :=
  vec3ModalEnergy_nonneg N (nodalToModalVec3 N v) r s
theorem nodalVec3ModalEnergy_const_of_ne (N : ℕ) (v₀ : Fin 3 → ℝ) {r s : Fin (N + 1)}
    (hne : (r, s) ≠ (0, 0)) : nodalVec3ModalEnergy N (fun _i _j ↦ v₀) r s = 0 := by
  rw [nodalVec3ModalEnergy_def, nodalToModalVec3_const]
  exact vec3ModalEnergy_constVec3ModalCoeffs_of_ne N v₀ hne

/-- Legendre modal energy array `e_{rs}^Z` computed from a `3 × 3` matrix LGL nodal array `M`. -/
noncomputable def nodalMat3ModalEnergy (N : ℕ)
    (M : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) (r s : Fin (N + 1)) : ℝ :=
  mat3ModalEnergy N (nodalToModalMat3 N M) r s
theorem nodalMat3ModalEnergy_def (N : ℕ)
    (M : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) :
    nodalMat3ModalEnergy N M = mat3ModalEnergy N (nodalToModalMat3 N M) := rfl
theorem nodalMat3ModalEnergy_nonneg (N : ℕ)
    (M : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) (r s : Fin (N + 1)) :
    0 ≤ nodalMat3ModalEnergy N M r s := mat3ModalEnergy_nonneg N (nodalToModalMat3 N M) r s
theorem nodalMat3ModalEnergy_const_of_ne (N : ℕ) (M₀ : Matrix (Fin 3) (Fin 3) ℝ)
    {r s : Fin (N + 1)} (hne : (r, s) ≠ (0, 0)) :
    nodalMat3ModalEnergy N (fun _i _j ↦ M₀) r s = 0 := by
  rw [nodalMat3ModalEnergy_def, nodalToModalMat3_const]
  exact mat3ModalEnergy_constMat3ModalCoeffs_of_ne N M₀ hne

/-- Scale-aware modal roundoff floor `ε_{\mathrm{mod},K}^Z` of a scalar LGL nodal array `z`. -/
noncomputable def nodalScalarModalFloor (N : ℕ) (epsMach sZ : ℝ)
    (z : Fin (N + 1) → Fin (N + 1) → ℝ) : ℝ :=
  modalRoundoffFloor epsMach sZ (elemNodalAmplitude N (fun i j ↦ |z i j|))
theorem nodalScalarModalFloor_def (N : ℕ) (epsMach sZ : ℝ) (z : Fin (N + 1) → Fin (N + 1) → ℝ) :
    nodalScalarModalFloor N epsMach sZ z =
      modalRoundoffFloor epsMach sZ (elemNodalAmplitude N (fun i j ↦ |z i j|)) := rfl
theorem nodalScalarModalFloor_pos (N : ℕ) {epsMach sZ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ)
    (z : Fin (N + 1) → Fin (N + 1) → ℝ) : 0 < nodalScalarModalFloor N epsMach sZ z :=
  modalRoundoffFloor_pos epsMach sZ _ heps hs

/-- Scale-aware modal roundoff floor `ε_{\mathrm{mod},K}^Z` of a `3`-vector LGL nodal array `v`. -/
noncomputable def nodalVec3ModalFloor (N : ℕ) (epsMach sZ : ℝ)
    (v : Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)) : ℝ :=
  modalRoundoffFloor epsMach sZ (elemNodalAmplitude N (fun i j ↦ Real.sqrt (vecNormSq3 (v i j))))
theorem nodalVec3ModalFloor_def (N : ℕ) (epsMach sZ : ℝ)
    (v : Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)) : nodalVec3ModalFloor N epsMach sZ v =
      modalRoundoffFloor epsMach sZ
        (elemNodalAmplitude N (fun i j ↦ Real.sqrt (vecNormSq3 (v i j)))) := rfl
theorem nodalVec3ModalFloor_pos (N : ℕ) {epsMach sZ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ)
    (v : Fin (N + 1) → Fin (N + 1) → (Fin 3 → ℝ)) : 0 < nodalVec3ModalFloor N epsMach sZ v :=
  modalRoundoffFloor_pos epsMach sZ _ heps hs

/-- Scale-aware modal roundoff floor `ε_{\mathrm{mod},K}^Z` of a `3 × 3` matrix LGL array `M`. -/
noncomputable def nodalMat3ModalFloor (N : ℕ) (epsMach sZ : ℝ)
    (M : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  modalRoundoffFloor epsMach sZ
    (elemNodalAmplitude N (fun i j ↦ Real.sqrt (frobeniusNormSq (M i j))))
theorem nodalMat3ModalFloor_def (N : ℕ) (epsMach sZ : ℝ)
    (M : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) :
    nodalMat3ModalFloor N epsMach sZ M = modalRoundoffFloor epsMach sZ
      (elemNodalAmplitude N (fun i j ↦ Real.sqrt (frobeniusNormSq (M i j)))) := rfl
theorem nodalMat3ModalFloor_pos (N : ℕ) {epsMach sZ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ)
    (M : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 3) (Fin 3) ℝ) :
    0 < nodalMat3ModalFloor N epsMach sZ M := modalRoundoffFloor_pos epsMach sZ _ heps hs

/-- End-to-end highest-band element modal sensor `E_K^{\mathrm{top}}` on an LGL state array `U`. -/
noncomputable def elementNodalModalSensorTop (C : GPRClosure) (N : ℕ) (activeJ : Bool)
    (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) : ℝ :=
  modalSensorTop N activeJ
    (nodalScalarModalEnergy N (fun i j ↦ rhoPressureSensor C (U i j)))
    (nodalMat3ModalEnergy N (fun i j ↦ (U i j).A)) (nodalVec3ModalEnergy N (fun i j ↦ (U i j).J))
    (nodalScalarModalFloor N epsMach sZ (fun i j ↦ rhoPressureSensor C (U i j)))
    (nodalMat3ModalFloor N epsMach sZ (fun i j ↦ (U i j).A))
    (nodalVec3ModalFloor N epsMach sZ (fun i j ↦ (U i j).J))
theorem elementNodalModalSensorTop_def (C : GPRClosure) (N : ℕ) (activeJ : Bool)
    (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) :
    elementNodalModalSensorTop C N activeJ epsMach sZ U = modalSensorTop N activeJ
      (nodalScalarModalEnergy N (fun i j ↦ rhoPressureSensor C (U i j)))
      (nodalMat3ModalEnergy N (fun i j ↦ (U i j).A)) (nodalVec3ModalEnergy N (fun i j ↦ (U i j).J))
      (nodalScalarModalFloor N epsMach sZ (fun i j ↦ rhoPressureSensor C (U i j)))
      (nodalMat3ModalFloor N epsMach sZ (fun i j ↦ (U i j).A))
      (nodalVec3ModalFloor N epsMach sZ (fun i j ↦ (U i j).J)) := rfl

/-- End-to-end full element modal sensor `E_K` on an LGL nodal state array `U`. -/
noncomputable def elementNodalModalSensorFull (C : GPRClosure) (N : ℕ) (activeJ : Bool)
    (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) : ℝ :=
  modalSensorFull N activeJ
    (nodalScalarModalEnergy N (fun i j ↦ rhoPressureSensor C (U i j)))
    (nodalMat3ModalEnergy N (fun i j ↦ (U i j).A)) (nodalVec3ModalEnergy N (fun i j ↦ (U i j).J))
    (nodalScalarModalFloor N epsMach sZ (fun i j ↦ rhoPressureSensor C (U i j)))
    (nodalMat3ModalFloor N epsMach sZ (fun i j ↦ (U i j).A))
    (nodalVec3ModalFloor N epsMach sZ (fun i j ↦ (U i j).J))
theorem elementNodalModalSensorFull_def (C : GPRClosure) (N : ℕ) (activeJ : Bool)
    (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) :
    elementNodalModalSensorFull C N activeJ epsMach sZ U = modalSensorFull N activeJ
      (nodalScalarModalEnergy N (fun i j ↦ rhoPressureSensor C (U i j)))
      (nodalMat3ModalEnergy N (fun i j ↦ (U i j).A)) (nodalVec3ModalEnergy N (fun i j ↦ (U i j).J))
      (nodalScalarModalFloor N epsMach sZ (fun i j ↦ rhoPressureSensor C (U i j)))
      (nodalMat3ModalFloor N epsMach sZ (fun i j ↦ (U i j).A))
      (nodalVec3ModalFloor N epsMach sZ (fun i j ↦ (U i j).J)) := rfl

/-- End-to-end highest-band element modal activation `α_{M,K}^{\mathrm{top}}` on `U`. -/
noncomputable def elementNodalModalAlphaTop (C : GPRClosure) (N : ℕ) (activeJ : Bool)
    (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) : ℝ :=
  modalAlphaTop N (elementNodalModalSensorTop C N activeJ epsMach sZ U)
theorem elementNodalModalAlphaTop_def (C : GPRClosure) (N : ℕ) (activeJ : Bool)
    (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) :
    elementNodalModalAlphaTop C N activeJ epsMach sZ U =
      modalAlphaTop N (elementNodalModalSensorTop C N activeJ epsMach sZ U) := rfl
theorem elementNodalModalAlphaTop_mem_Icc (C : GPRClosure) (N : ℕ) (activeJ : Bool)
    (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) :
    elementNodalModalAlphaTop C N activeJ epsMach sZ U ∈ Set.Icc (0 : ℝ) 1 :=
  modalAlphaTop_mem_Icc N _

/-- End-to-end full element modal activation `α_{M,K}` on an LGL nodal state array `U`. -/
noncomputable def elementNodalModalAlphaFull (C : GPRClosure) (N : ℕ) (activeJ : Bool)
    (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) : ℝ :=
  modalAlphaFull N (elementNodalModalSensorFull C N activeJ epsMach sZ U)
theorem elementNodalModalAlphaFull_def (C : GPRClosure) (N : ℕ) (activeJ : Bool)
    (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) :
    elementNodalModalAlphaFull C N activeJ epsMach sZ U =
      modalAlphaFull N (elementNodalModalSensorFull C N activeJ epsMach sZ U) := rfl
theorem elementNodalModalAlphaFull_mem_Icc (C : GPRClosure) (N : ℕ) (activeJ : Bool)
    (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) :
    elementNodalModalAlphaFull C N activeJ epsMach sZ U ∈ Set.Icc (0 : ℝ) 1 :=
  modalAlphaFull_mem_Icc N _

/-- Degree-dependent elementwise modal activation channel on `U`: `0` for `N ≤ 1`,
`elementNodalModalAlphaTop` at `N = 2`, and `elementNodalModalAlphaFull` for `N ≥ 3`. -/
noncomputable def elementNodalModalAlpha (C : GPRClosure) (N : ℕ) (activeJ : Bool)
    (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) : ℝ :=
  if N ≤ 1 then 0 else if N = 2 then elementNodalModalAlphaTop C N activeJ epsMach sZ U
    else elementNodalModalAlphaFull C N activeJ epsMach sZ U
theorem elementNodalModalAlpha_def (C : GPRClosure) (N : ℕ) (activeJ : Bool)
    (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) :
    elementNodalModalAlpha C N activeJ epsMach sZ U =
      if N ≤ 1 then 0 else if N = 2 then elementNodalModalAlphaTop C N activeJ epsMach sZ U
        else elementNodalModalAlphaFull C N activeJ epsMach sZ U := rfl
@[simp] theorem elementNodalModalAlpha_one (C : GPRClosure) (activeJ : Bool) (epsMach sZ : ℝ)
    (U : Fin 2 → Fin 2 → ReducedGPRState) :
    elementNodalModalAlpha C 1 activeJ epsMach sZ U = 0 := rfl
@[simp] theorem elementNodalModalAlpha_two (C : GPRClosure) (activeJ : Bool) (epsMach sZ : ℝ)
    (U : Fin 3 → Fin 3 → ReducedGPRState) : elementNodalModalAlpha C 2 activeJ epsMach sZ U =
      elementNodalModalAlphaTop C 2 activeJ epsMach sZ U := rfl
theorem elementNodalModalAlpha_of_three_le {N : ℕ} (hN : 3 ≤ N) (C : GPRClosure)
    (activeJ : Bool) (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) :
    elementNodalModalAlpha C N activeJ epsMach sZ U =
      elementNodalModalAlphaFull C N activeJ epsMach sZ U := by
  rw [elementNodalModalAlpha_def]; split_ifs <;> [omega; omega; rfl]
theorem elementNodalModalAlpha_mem_Icc (C : GPRClosure) (N : ℕ) (activeJ : Bool)
    (epsMach sZ : ℝ) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) :
    elementNodalModalAlpha C N activeJ epsMach sZ U ∈ Set.Icc (0 : ℝ) 1 := by
  rw [elementNodalModalAlpha_def]; split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact elementNodalModalAlphaTop_mem_Icc C N activeJ epsMach sZ U
  · exact elementNodalModalAlphaFull_mem_Icc C N activeJ epsMach sZ U

private theorem modalTopRatioX_eq_zero_of_nonconst_zero {N : ℕ} (hN : 1 ≤ N)
    {e : Fin (N + 1) → Fin (N + 1) → ℝ} (he : ∀ r s, (r, s) ≠ (0, 0) → e r s = 0)
    {epsFloor : ℝ} (hfl : 0 < epsFloor) : modalTopRatioX N e epsFloor = 0 := by
  have hlast_ne : Fin.last N ≠ (0 : Fin (N + 1)) := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  have hX : ∑ s : Fin (N + 1), e (Fin.last N) s = 0 :=
    Finset.sum_eq_zero fun s _hs ↦ he _ s fun h ↦ hlast_ne (congrArg Prod.fst h)
  have hden : max (∑ r : Fin (N + 1), ∑ s : Fin (N + 1), e r s) epsFloor ≠ 0 :=
    (lt_of_lt_of_le hfl (le_max_right _ _)).ne'
  rw [modalTopRatioX_def]; exact (div_eq_iff hden).mpr (by rw [hX, zero_mul])
private theorem topRatios_eq_zero_of_nonconst_zero {N : ℕ} (hN : 1 ≤ N)
    {e : Fin (N + 1) → Fin (N + 1) → ℝ} (he : ∀ r s, (r, s) ≠ (0, 0) → e r s = 0)
    {epsFloor : ℝ} (hfl : 0 < epsFloor) :
    modalTopRatioX N e epsFloor = 0 ∧ modalTopRatioY N e epsFloor = 0 :=
  ⟨modalTopRatioX_eq_zero_of_nonconst_zero hN he hfl, by
    rw [modalTopRatioY_eq_swap]; exact modalTopRatioX_eq_zero_of_nonconst_zero hN
      (fun s r hne ↦ he r s fun h0 ↦ hne (Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0)))
      hfl⟩
private theorem modalPenultRatioX_eq_zero_of_nonconst_zero {N : ℕ} (hN : 2 ≤ N)
    {e : Fin (N + 1) → Fin (N + 1) → ℝ} (he : ∀ r s, (r, s) ≠ (0, 0) → e r s = 0)
    {epsFloor : ℝ} (hfl : 0 < epsFloor) : modalPenultRatioX N e epsFloor = 0 := by
  have hnum : ∑ r ∈ Finset.univ.filter (fun r : Fin (N + 1) ↦ r.1 + 1 = N),
      ∑ s : Fin (N + 1), e r s = 0 :=
    Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s _hs ↦ he r s fun h00 ↦ by
      have hr0 : r = 0 := congrArg Prod.fst h00; subst hr0
      have := (Finset.mem_filter.mp hr).2; simp only [Fin.val_zero] at this; omega
  have hden : max (∑ r ∈ Finset.univ.filter (fun r : Fin (N + 1) ↦ r.1 < N),
      ∑ s : Fin (N + 1), e r s) epsFloor ≠ 0 := (lt_of_lt_of_le hfl (le_max_right _ _)).ne'
  rw [modalPenultRatioX_def]; exact (div_eq_iff hden).mpr (by rw [hnum, zero_mul])
private theorem dirRatios_eq_zero_of_nonconst_zero {N : ℕ} (hN : 2 ≤ N)
    {e : Fin (N + 1) → Fin (N + 1) → ℝ} (he : ∀ r s, (r, s) ≠ (0, 0) → e r s = 0)
    {epsFloor : ℝ} (hfl : 0 < epsFloor) :
    modalDirRatioX N e epsFloor = 0 ∧ modalDirRatioY N e epsFloor = 0 := by
  obtain ⟨htX, htY⟩ := topRatios_eq_zero_of_nonconst_zero (by omega) he hfl
  have hpX := modalPenultRatioX_eq_zero_of_nonconst_zero hN he hfl
  have hpY : modalPenultRatioY N e epsFloor = 0 :=
    modalPenultRatioX_eq_zero_of_nonconst_zero hN
      (fun s r hne ↦ he r s fun h0 ↦ hne (Prod.ext (congrArg Prod.snd h0) (congrArg Prod.fst h0)))
      hfl
  simp [modalDirRatioX_def, modalDirRatioY_def, htX, htY, hpX, hpY]

/-- **Constant-state vanishing of `elementNodalModalAlphaTop`** for `1 ≤ N`, `0 < epsMach`,
`0 < sZ`. -/
theorem elementNodalModalAlphaTop_const_eq_zero (C : GPRClosure) (U₀ : ReducedGPRState)
    {N : ℕ} (hN : 1 ≤ N) (activeJ : Bool) {epsMach sZ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ) :
    elementNodalModalAlphaTop C N activeJ epsMach sZ (fun _i _j ↦ U₀) = 0 := by
  have htRhoP := topRatios_eq_zero_of_nonconst_zero hN
    (fun _r _s ↦ nodalScalarModalEnergy_const_of_ne N (rhoPressureSensor C U₀))
    (nodalScalarModalFloor_pos N heps hs (fun _i _j ↦ rhoPressureSensor C U₀))
  have htA := topRatios_eq_zero_of_nonconst_zero hN
    (fun _r _s ↦ nodalMat3ModalEnergy_const_of_ne N U₀.A)
    (nodalMat3ModalFloor_pos N heps hs (fun _i _j ↦ U₀.A))
  have htJ := topRatios_eq_zero_of_nonconst_zero hN
    (fun _r _s ↦ nodalVec3ModalEnergy_const_of_ne N U₀.J)
    (nodalVec3ModalFloor_pos N heps hs (fun _i _j ↦ U₀.J))
  have hE : elementNodalModalSensorTop C N activeJ epsMach sZ (fun _i _j ↦ U₀) = 0 := by
    rw [elementNodalModalSensorTop_def, modalSensorTop_def, htRhoP.1, htRhoP.2, htA.1, htA.2,
      htJ.1, htJ.2]; simp
  rw [elementNodalModalAlphaTop_def, hE, modalAlphaTop_def, zero_div, clippedLogistic_zero]

/-- **Constant-state vanishing of `elementNodalModalAlphaFull`** for `2 ≤ N`, `0 < epsMach`,
`0 < sZ`. -/
theorem elementNodalModalAlphaFull_const_eq_zero (C : GPRClosure) (U₀ : ReducedGPRState)
    {N : ℕ} (hN : 2 ≤ N) (activeJ : Bool) {epsMach sZ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ) :
    elementNodalModalAlphaFull C N activeJ epsMach sZ (fun _i _j ↦ U₀) = 0 := by
  have hdRhoP := dirRatios_eq_zero_of_nonconst_zero hN
    (fun _r _s ↦ nodalScalarModalEnergy_const_of_ne N (rhoPressureSensor C U₀))
    (nodalScalarModalFloor_pos N heps hs (fun _i _j ↦ rhoPressureSensor C U₀))
  have hdA := dirRatios_eq_zero_of_nonconst_zero hN
    (fun _r _s ↦ nodalMat3ModalEnergy_const_of_ne N U₀.A)
    (nodalMat3ModalFloor_pos N heps hs (fun _i _j ↦ U₀.A))
  have hdJ := dirRatios_eq_zero_of_nonconst_zero hN
    (fun _r _s ↦ nodalVec3ModalEnergy_const_of_ne N U₀.J)
    (nodalVec3ModalFloor_pos N heps hs (fun _i _j ↦ U₀.J))
  have hE : elementNodalModalSensorFull C N activeJ epsMach sZ (fun _i _j ↦ U₀) = 0 := by
    rw [elementNodalModalSensorFull_def, modalSensorFull_def, hdRhoP.1, hdRhoP.2, hdA.1, hdA.2,
      hdJ.1, hdJ.2]; simp
  rw [elementNodalModalAlphaFull_def, hE, modalAlphaFull_def, zero_div, clippedLogistic_zero]

/-- **Constant-state vanishing of `elementNodalModalAlpha`** across every degree `1 ≤ N`. -/
theorem elementNodalModalAlpha_const_eq_zero (C : GPRClosure) (U₀ : ReducedGPRState)
    {N : ℕ} (hN : 1 ≤ N) (activeJ : Bool) {epsMach sZ : ℝ} (heps : 0 < epsMach) (hs : 0 < sZ) :
    elementNodalModalAlpha C N activeJ epsMach sZ (fun _i _j ↦ U₀) = 0 := by
  rw [elementNodalModalAlpha_def]; split_ifs with h1 h2
  · rfl
  · exact elementNodalModalAlphaTop_const_eq_zero C U₀ hN activeJ heps hs
  · exact elementNodalModalAlphaFull_const_eq_zero C U₀ (by omega) activeJ heps hs

/-- Concrete physically admissible non-vacuity witness: on a stiffened-gas equilibrium state `Ueq`,
`Ueq` is admissible and all elementwise modal channels vanish on `fun _ _ ↦ Ueq`. -/
theorem stiffenedGas_equilibrium_modalAlpha_eq_zero (P : StiffenedGasEOS)
    (hρ₀ : 0 < P.ρ₀) (hT₀ : 0 < P.T₀) (hcv : 0 < P.c_v) {N : ℕ} (hN : 1 ≤ N) :
    let C := stiffenedGasGPRClosure P
    let Ueq : ReducedGPRState := ⟨⟨0, P.ρ₀ * P.c_v * P.T₀ + P.p_inf⟩, 1, 0⟩
    C.IsAdmissible Ueq ∧
      elementNodalModalAlphaTop C N true (10⁻¹ ^ 16) 1 (fun _i _j ↦ Ueq) = 0 ∧
      elementNodalModalAlpha C N true (10⁻¹ ^ 16) 1 (fun _i _j ↦ Ueq) = 0 ∧
      (2 ≤ N → elementNodalModalAlphaFull C N true (10⁻¹ ^ 16) 1 (fun _i _j ↦ Ueq) = 0) :=
  ⟨(isAdmissible_stiffenedGas_equilibrium P hρ₀ hT₀ hcv).1,
    elementNodalModalAlphaTop_const_eq_zero _ _ hN true (by positivity) one_pos,
    elementNodalModalAlpha_const_eq_zero _ _ hN true (by positivity) one_pos,
    fun hN2 ↦ elementNodalModalAlphaFull_const_eq_zero _ _ hN2 true (by positivity) one_pos⟩

end NodalElementModalIndicator
end Papers.arxiv_2610_34755
