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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_18185.CircleHarmonics
public import Papers.arxiv_2603_18185.HomogeneousBessel
public import Papers.arxiv_2603_18185.Model
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Multiplier
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Linearised Reference Spectrum, `F`-Invariance, and Spatial Homogeneity (`h = 0`)

Formalization of Sections 3.1d and 3.3 (`prop:F-invariance`, `subsec:spatial-homog`) of Bertoli,
Goddard, and Pavliotis (`arXiv:2603.18185v1`) under standard Lean axioms, building on
`Papers.«arxiv-2603.18185».HomogeneousBessel`:

* Corrected Fourier-space transport operator `transportOp` on `CircleSobolev s ℂ` and its
  skew-Hermitian quadratic identity (`re_inner_transport_eq_zero`).
* Full linearised reference operator `homogRefOperator : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ`
  and its exact real quadratic form (`re_inner_homogRefOperator`).
* Exact diagonal spectrum at `k = 0` (`homogRefOperator_zero_k_single`) and `v₀ = 0`
  (`homogRefOperator_zero_speed_single`), `F`-invariance of critical thresholds
  (`prop_F_invariance_spectral`, `re_inner_homogRefOperator_indep_F`), and co-rotating frame shift
  invariance for `fpOperator` (`fpOperator_corotating_shift`).
* Rigorous dominance of `k = 0` over all `k ≠ 0` modes (`eigenvalue_re_lt_max_zero_of_ne_zero`,
  `eigenvalue_re_lt_critical_of_ne_zero_unrestricted`, `eigenvalue_re_lt_bessel_of_ne_zero`,
  `subcritical_stable_of_ne_zero`, `eigenvalue_re_lt_of_zero_speed`), full threshold
  characterizations (`exists_unstable_eigenpair_homogRefOperator_iff`,
  `all_eigenpairs_stable_homogRefOperator_iff`), and the unrestricted `eq:growth-rate`
  counterexamples (`not_exists_eigenvalue_growthRate_pos_speed_unrestricted`,
  `counterexample_transport_fourier_sign`, `counterexample_eq_growth_rate_unrestricted`).

## Source correspondence

* `main_draft.tex` (lines 308–358, 420–473), `arXiv:2603.18185v1`.

## Formalization notes

* **Transport Fourier signs (lines 319–320)**: `main_draft.tex` writes the transport coupling as
  `-(i v₀ / 2)[(k_x + i k_y) φ̂_{m-1} + (k_x - i k_y) φ̂_{m+1}]`. Because `k_x cos θ + k_y sin θ =
  ((k_x - i k_y) e^{iθ} + (k_x + i k_y) e^{-iθ}) / 2`, the true action of `-v₀ (cos θ, sin θ) ·
  ∇_x` on `e^{i k·x} φ(θ)` is `-(i v₀ / 2)[(k_x - i k_y) φ̂_{m-1} + (k_x + i k_y) φ̂_{m+1}]` (the
  matrix remains skew-Hermitian).
* **Growth-rate formula `eq:growth-rate` (lines 349–357)**: `main_draft.tex` asserts that because
  transport is skew-Hermitian, the real parts of the eigenvalues at `(k, m)` equal `A S_R(|k|) - Γ`
  (`m = ±1`) and `-Γ m²` (`|m| ≥ 2`). For `v₀ > 0` and `k ≠ 0`, transport couples adjacent modes
  and does not commute with the diagonal part; whenever `0 ≤ A S_R(|k|) - Γ`, no nonzero
  `φ ∈ H²` (without mean-zero restriction) satisfies `L(k) φ = μ • φ` with
  `Re μ = A S_R(|k|) - Γ` (`not_exists_eigenvalue_growthRate_pos_speed_unrestricted`,
  `counterexample_eq_growth_rate_unrestricted`). Unconditionally for `v₀ ≠ 0, k ≠ 0, Γ > 0`,
  every nonzero eigenfunction satisfies `Re μ < max 0 (A S_R(|k|) - Γ)`
  (`eigenvalue_re_lt_max_zero_of_ne_zero`), yielding `Re μ < A - Γ` for `0 < Γ ≤ A` (`R > 0`,
  `eigenvalue_re_lt_critical_of_ne_zero_unrestricted`) and `Re μ < 0` for `0 ≤ A ≤ Γ`
  (`subcritical_stable_of_ne_zero`), preserving `subsec:spatial-homog`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter TauCeti
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosHomRef : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Section 3.1d & 3.3a: Transport coupling, linearised operator, and quadratic identity -/

/-- Corrected Fourier-space transport operator `T(v₀, k)` on `CircleSobolev s ℂ`:
`(T φ)_m = -(i v₀ / 2)[(k₀ - i k₁) φ̂_{m-1} + (k₀ + i k₁) φ̂_{m+1}]`, representing pointwise
multiplication by `-i v₀ (k₀ cos θ + k₁ sin θ)`. -/
def transportOp (s v₀ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    CircleSobolev s ℂ →L[ℂ] CircleSobolev s ℂ :=
  -(Complex.I * (v₀ : ℂ) / 2) •
    ((((k 0 : ℂ) - Complex.I * (k 1 : ℂ)) • CircleSobolev.shift 1) +
      (((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) • CircleSobolev.shift (-1)))

theorem transportOp_def (s v₀ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    transportOp s v₀ k =
      -(Complex.I * (v₀ : ℂ) / 2) •
        ((((k 0 : ℂ) - Complex.I * (k 1 : ℂ)) • CircleSobolev.shift 1) +
          (((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) • CircleSobolev.shift (-1))) := rfl

@[simp]
theorem coeff_transportOp (s v₀ : ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (φ : CircleSobolev s ℂ) (m : ℤ) :
    (transportOp s v₀ k φ).coeff m =
      -(Complex.I * (v₀ : ℂ) / 2) *
        (((k 0 : ℂ) - Complex.I * (k 1 : ℂ)) * φ.coeff (m - 1) +
          ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) * φ.coeff (m + 1)) := by
  rw [transportOp_def]; simp [sub_neg_eq_add]; ring

@[simp]
theorem transportOp_zero_speed (s : ℝ) (k : EuclideanSpace ℝ (Fin 2)) : transportOp s 0 k = 0 := by
  rw [transportOp_def]; simp

@[simp]
theorem transportOp_zero_k (s v₀ : ℝ) : transportOp s v₀ 0 = 0 := by rw [transportOp_def]; simp

theorem toContinuousMap_transportOp {s : ℝ} (hs : 1 / 2 < s) (v₀ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (φ : CircleSobolev s ℂ) (θ : AddCircle (2 * π)) :
    CircleSobolev.toContinuousMap (2 * π) hs (transportOp s v₀ k φ) θ =
      -Complex.I * (v₀ : ℂ) * ((k 0 : ℂ) * (circleCos 1 θ : ℂ) +
          (k 1 : ℂ) * (circleSin 1 θ : ℂ)) *
        CircleSobolev.toContinuousMap (2 * π) hs φ θ := by
  rw [transportOp_def]
  simp only [smul_apply, add_apply, map_smul, map_add, ContinuousMap.coe_smul,
    ContinuousMap.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    CircleSobolev.toContinuousMap_shift, fourier_two_pi_eq 1 θ, fourier_two_pi_eq (-1) θ]
  have hcos_neg : circleCos (-1) θ = circleCos 1 θ := by
    induction θ using QuotientAddGroup.induction_on with | H t => simp [circleCos_coe]
  have hsin_neg : circleSin (-1) θ = -circleSin 1 θ := by
    induction θ using QuotientAddGroup.induction_on with | H t => simp [circleSin_coe]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hcos_neg, hsin_neg, Complex.ofReal_neg]; ring_nf; rw [hI3]; ring

/-- Skew-Hermiticity of the transport operator on `H⁰ = L²`: `Re ⟪ψ, T(v₀, k) ψ⟫ = 0`. -/
theorem re_inner_transport_eq_zero (v₀ : ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (ψ : CircleSobolev 0 ℂ) :
    (inner ℂ ψ (transportOp 0 v₀ k ψ)).re = 0 := by
  have htsum := CircleSobolev.inner_eq_tsum ψ (transportOp 0 v₀ k ψ)
  simp only [mul_zero, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
    coeff_transportOp, RCLike.inner_apply'] at htsum
  set α : ℂ := (k 0 : ℂ) - Complex.I * (k 1 : ℂ)
  have hα_star : starRingEnd ℂ α = (k 0 : ℂ) + Complex.I * (k 1 : ℂ) := by
    simp [α, sub_eq_add_neg]
  have hℓ2 : Summable fun m : ℤ ↦ ‖ψ.coeff m‖ ^ 2 := by
    simpa only [mul_zero, CircleSobolev.weight_zero_left, one_mul] using
      (CircleSobolev.hasSum_norm_sq ψ).summable
  have hℓ2_shift : Summable fun m : ℤ ↦ ‖ψ.coeff (m - 1)‖ ^ 2 :=
    (Equiv.subRight (1 : ℤ)).summable_iff.2 hℓ2
  have hsum1 : Summable fun m : ℤ ↦ starRingEnd ℂ (ψ.coeff m) * (α * ψ.coeff (m - 1)) := by
    refine Summable.of_norm_bounded ((hℓ2.add hℓ2_shift).mul_left (‖α‖ / 2)) fun m ↦ ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have hsq : ‖ψ.coeff m‖ * ‖ψ.coeff (m - 1)‖ ≤
        (‖ψ.coeff m‖ ^ 2 + ‖ψ.coeff (m - 1)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖ψ.coeff m‖ - ‖ψ.coeff (m - 1)‖)]
    calc ‖ψ.coeff m‖ * (‖α‖ * ‖ψ.coeff (m - 1)‖)
        = ‖α‖ * (‖ψ.coeff m‖ * ‖ψ.coeff (m - 1)‖) := by ring
      _ ≤ ‖α‖ * ((‖ψ.coeff m‖ ^ 2 + ‖ψ.coeff (m - 1)‖ ^ 2) / 2) := by gcongr
      _ = _ := by ring
  have hconj := Complex.conjCLE.toContinuousLinearMap.hasSum hsum1.hasSum
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hconj
  have hsum2 : Summable fun m : ℤ ↦
      starRingEnd ℂ (ψ.coeff m) * (starRingEnd ℂ α * ψ.coeff (m + 1)) := by
    refine ((Equiv.addRight (1 : ℤ)).summable_iff.2 hconj.summable).congr fun m ↦ ?_
    dsimp only [Function.comp_apply, Equiv.coe_addRight]
    rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, add_sub_cancel_right]
    ring
  have hreindex :
      ∑' m : ℤ, starRingEnd ℂ (ψ.coeff m) * (starRingEnd ℂ α * ψ.coeff (m + 1)) =
        starRingEnd ℂ (∑' m : ℤ, starRingEnd ℂ (ψ.coeff m) * (α * ψ.coeff (m - 1))) := by
    calc ∑' m : ℤ, starRingEnd ℂ (ψ.coeff m) * (starRingEnd ℂ α * ψ.coeff (m + 1))
        = ∑' m : ℤ, starRingEnd ℂ (starRingEnd ℂ (ψ.coeff (m + 1)) *
            (α * ψ.coeff (m + 1 - 1))) := by
          refine tsum_congr fun m ↦ ?_
          rw [map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
            add_sub_cancel_right]
          ring
      _ = ∑' m : ℤ, starRingEnd ℂ (starRingEnd ℂ (ψ.coeff m) * (α * ψ.coeff (m - 1))) :=
          (Equiv.addRight (1 : ℤ)).tsum_eq
            (fun m ↦ starRingEnd ℂ (starRingEnd ℂ (ψ.coeff m) * (α * ψ.coeff (m - 1))))
      _ = starRingEnd ℂ (∑' m : ℤ, starRingEnd ℂ (ψ.coeff m) * (α * ψ.coeff (m - 1))) :=
          hconj.tsum_eq
  have hsplit :
      inner ℂ ψ (transportOp 0 v₀ k ψ) =
        -(Complex.I * (v₀ : ℂ) / 2) *
          ((∑' m : ℤ, starRingEnd ℂ (ψ.coeff m) * (α * ψ.coeff (m - 1))) +
            ∑' m : ℤ, starRingEnd ℂ (ψ.coeff m) * (starRingEnd ℂ α * ψ.coeff (m + 1))) := by
    rw [htsum, ← hsum1.tsum_add hsum2, ← (hsum1.add hsum2).tsum_mul_left]
    refine tsum_congr fun m ↦ by rw [← hα_star]; ring
  rw [hsplit, hreindex]
  set S : ℂ := ∑' m : ℤ, starRingEnd ℂ (ψ.coeff m) * (α * ψ.coeff (m - 1))
  have hreal : S + starRingEnd ℂ S = ((2 * S.re : ℝ) : ℂ) := by apply Complex.ext <;> simp; ring
  rw [hreal]; simp

/-- Linearised operator `L(k) : H² → H⁰` of `eq:linearised-h0` around `ρ₀` at spatial wavevector `k`
with alignment prefactor `A = A(γ)`. -/
def homogRefOperator (v₀ F Γ A R : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  (transportOp 0 v₀ k).comp (CircleSobolev.inclusion (by norm_num))
    + (Γ : ℂ) • ((CircleSobolev.derivative (2 * π) (show (0 : ℝ) + 1 ≤ 1 by norm_num)).comp
        (CircleSobolev.derivative (2 * π) (show (1 : ℝ) + 1 ≤ 2 by norm_num)))
    - (F : ℂ) • CircleSobolev.derivative (2 * π) (show (0 : ℝ) + 1 ≤ 2 by norm_num)
    + ((A * diskBesselFactor R k : ℂ)) •
        ((CircleSobolev.single (s := (0 : ℝ)) 1).comp (CircleSobolev.coeffCLM 1) +
          (CircleSobolev.single (s := (0 : ℝ)) (-1)).comp (CircleSobolev.coeffCLM (-1)))

theorem homogRefOperator_def (v₀ F Γ A R : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    homogRefOperator v₀ F Γ A R k =
      (transportOp 0 v₀ k).comp (CircleSobolev.inclusion (by norm_num))
        + (Γ : ℂ) • ((CircleSobolev.derivative (2 * π) (show (0 : ℝ) + 1 ≤ 1 by norm_num)).comp
            (CircleSobolev.derivative (2 * π) (show (1 : ℝ) + 1 ≤ 2 by norm_num)))
        - (F : ℂ) • CircleSobolev.derivative (2 * π) (show (0 : ℝ) + 1 ≤ 2 by norm_num)
        + ((A * diskBesselFactor R k : ℂ)) •
            ((CircleSobolev.single (s := (0 : ℝ)) 1).comp (CircleSobolev.coeffCLM 1) +
              (CircleSobolev.single (s := (0 : ℝ)) (-1)).comp (CircleSobolev.coeffCLM (-1))) :=
  rfl

theorem coeff_homogRefOperator (v₀ F Γ A R : ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (φ : CircleSobolev 2 ℂ) (m : ℤ) :
    (homogRefOperator v₀ F Γ A R k φ).coeff m =
      -(Complex.I * (v₀ : ℂ) / 2) *
          (((k 0 : ℂ) - Complex.I * (k 1 : ℂ)) * φ.coeff (m - 1) +
            ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) * φ.coeff (m + 1)) +
        (if m = 1 ∨ m = -1 then (A * diskBesselFactor R k : ℂ) else 0) * φ.coeff m -
        ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ)) * φ.coeff m := by
  rw [homogRefOperator_def]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    CircleSobolev.coeff_add, CircleSobolev.coeff_sub, CircleSobolev.coeff_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff_transportOp,
    CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative,
    CircleSobolev.coeff_single, CircleSobolev.coeffCLM_apply]
  have hfac : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (m : ℂ) := by push_cast; field_simp [hpi]
  rw [hfac, show (Complex.I * (m : ℂ)) * ((Complex.I * (m : ℂ)) * φ.coeff m) =
      -((m : ℂ) ^ 2) * φ.coeff m by ring_nf; rw [Complex.I_sq]; ring]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp; ring
  · rcases eq_or_ne m (-1) with rfl | hmn1
    · simp [sub_neg_eq_add]; ring
    · simp [hm1, hmn1]; ring

private theorem summable_norm_sq_inclusion (φ : CircleSobolev 2 ℂ) :
    Summable fun m : ℤ ↦ ‖φ.coeff m‖ ^ 2 := by
  simpa only [mul_zero, CircleSobolev.weight_zero_left, one_mul, CircleSobolev.coeff_inclusion]
    using (CircleSobolev.hasSum_norm_sq
      (CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ)).summable

private theorem summable_int_sq_mul_norm_sq (φ : CircleSobolev 2 ℂ) :
    Summable fun m : ℤ ↦ (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 := by
  refine (CircleSobolev.hasSum_norm_sq φ).summable.of_nonneg_of_le (fun m ↦ by positivity)
    fun m ↦ ?_
  have hm_le : (m : ℝ) ^ 2 ≤ CircleSobolev.weight (2 * 2) m := by
    have hsq : |(m : ℝ)| ^ 2 ≤ (1 + |(m : ℝ)|) ^ 2 := by nlinarith [abs_nonneg (m : ℝ)]
    have hpow : (1 + |(m : ℝ)|) ^ 2 ≤ (1 + |(m : ℝ)|) ^ (2 * 2 : ℕ) :=
      pow_le_pow_right₀ (by linarith [abs_nonneg (m : ℝ)]) (by norm_num)
    rw [sq_abs] at hsq; rw [CircleSobolev.weight_def]
    convert hsq.trans hpow using 1; norm_cast
  exact mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)

private def complZeroOneNegOneEquiv :
    {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1} ≃ {m : ℤ // m ∉ ({0, 1, -1} : Finset ℤ)} where
  toFun := fun ⟨m, hm⟩ ↦ ⟨m, by simp [hm.1, hm.2.1, hm.2.2]⟩
  invFun := fun ⟨m, hm⟩ ↦
    ⟨m, fun h ↦ hm (by simp [h]), fun h ↦ hm (by simp [h]), fun h ↦ hm (by simp [h])⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

/-- Exact real quadratic form identity for `homogRefOperator`:
`Re ⟪φ, L(k) φ⟫ = (A S_R(|k|) - Γ)(|φ̂₁|² + |φ̂_{-1}|²) - ∑_{m ∉ {0, ±1}} Γ m² |φ̂_m|²`. -/
theorem re_inner_homogRefOperator (v₀ F Γ A R : ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (φ : CircleSobolev 2 ℂ) :
    (inner ℂ (CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ)
        (homogRefOperator v₀ F Γ A R k φ)).re =
      (A * diskBesselFactor R k - Γ) * (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) -
        ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 := by
  let ψ : CircleSobolev 0 ℂ := CircleSobolev.inclusion (by norm_num) φ
  let D : CircleSobolev 0 ℂ :=
    (Γ : ℂ) • ((CircleSobolev.derivative (2 * π) (show (0 : ℝ) + 1 ≤ 1 by norm_num)).comp
        (CircleSobolev.derivative (2 * π) (show (1 : ℝ) + 1 ≤ 2 by norm_num))) φ
      - (F : ℂ) • CircleSobolev.derivative (2 * π) (show (0 : ℝ) + 1 ≤ 2 by norm_num) φ
      + ((A * diskBesselFactor R k : ℂ)) •
          (CircleSobolev.single (s := (0 : ℝ)) 1 (φ.coeff 1) +
            CircleSobolev.single (s := (0 : ℝ)) (-1) (φ.coeff (-1)))
  have hsplit : homogRefOperator v₀ F Γ A R k φ = transportOp 0 v₀ k ψ + D := by
    rw [homogRefOperator_def]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      CircleSobolev.coeffCLM_apply, ψ, D]
    abel
  rw [hsplit, inner_add_right, Complex.add_re, re_inner_transport_eq_zero, zero_add]
  have hcoeff_D (m : ℤ) :
      D.coeff m = ((if m = 1 ∨ m = -1 then (A * diskBesselFactor R k : ℂ) else 0) -
          ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) * φ.coeff m := by
    have hD := coeff_homogRefOperator v₀ F Γ A R k φ m
    rw [hsplit, CircleSobolev.coeff_add, Pi.add_apply, coeff_transportOp] at hD
    simp only [ψ, CircleSobolev.coeff_inclusion] at hD
    rw [add_sub_assoc] at hD
    rw [eq_sub_of_add_eq' hD]; ring
  have htsum := CircleSobolev.inner_eq_tsum ψ D
  simp only [mul_zero, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
    CircleSobolev.coeff_inclusion, hcoeff_D, RCLike.inner_apply', ψ] at htsum
  have hterm_re (m : ℤ) :
      (starRingEnd ℂ (φ.coeff m) * (((if m = 1 ∨ m = -1 then (A * diskBesselFactor R k : ℂ)
          else 0) - ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) *
          φ.coeff m)).re =
        ((if m = 1 ∨ m = -1 then A * diskBesselFactor R k else 0) - Γ * (m : ℝ) ^ 2) *
          ‖φ.coeff m‖ ^ 2 := by
    have hmul : starRingEnd ℂ (φ.coeff m) * φ.coeff m = ((‖φ.coeff m‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre1 : starRingEnd ℂ (φ.coeff m) *
        (((if m = 1 ∨ m = -1 then (A * diskBesselFactor R k : ℂ) else 0) -
            ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) * φ.coeff m) =
        (((if m = 1 ∨ m = -1 then A * diskBesselFactor R k else 0) - Γ * (m : ℝ) ^ 2 : ℝ) : ℂ) *
            ((‖φ.coeff m‖ ^ 2 : ℝ) : ℂ) -
          Complex.I * (((m : ℝ) * F * ‖φ.coeff m‖ ^ 2 : ℝ) : ℂ) := by
      rw [show starRingEnd ℂ (φ.coeff m) *
          (((if m = 1 ∨ m = -1 then (A * diskBesselFactor R k : ℂ) else 0) -
              ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) * φ.coeff m) =
          ((if m = 1 ∨ m = -1 then (A * diskBesselFactor R k : ℂ) else 0) -
              ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) *
            (starRingEnd ℂ (φ.coeff m) * φ.coeff m) by ring, hmul]
      split_ifs <;> push_cast <;> ring
    rw [hre1]; simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul]
  have hsum_c : Summable fun m : ℤ ↦
      starRingEnd ℂ (φ.coeff m) * (((if m = 1 ∨ m = -1 then (A * diskBesselFactor R k : ℂ)
          else 0) - ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) *
          φ.coeff m) := by
    have h2 : Summable fun m : ℤ ↦
        (|A * diskBesselFactor R k| + |Γ| * (m : ℝ) ^ 2 + |F| * |(m : ℝ)|) * ‖φ.coeff m‖ ^ 2 := by
      refine (((summable_norm_sq_inclusion φ).mul_left (|A * diskBesselFactor R k| + |F|)).add
        ((summable_int_sq_mul_norm_sq φ).mul_left (|Γ| + |F|))).of_nonneg_of_le
          (fun m ↦ by positivity) fun m ↦ ?_
      have hm_le : |(m : ℝ)| ≤ 1 + (m : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (|(m : ℝ)| - 1), sq_abs (m : ℝ)]
      calc (|A * diskBesselFactor R k| + |Γ| * (m : ℝ) ^ 2 + |F| * |(m : ℝ)|) * ‖φ.coeff m‖ ^ 2
          ≤ ((|A * diskBesselFactor R k| + |F|) + (|Γ| + |F|) * (m : ℝ) ^ 2) *
              ‖φ.coeff m‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg F]) (sq_nonneg _)
        _ = _ := by ring
    refine Summable.of_norm_bounded h2 fun m ↦ ?_
    rw [norm_mul, RCLike.norm_conj, norm_mul]
    have hnorm : ‖(if m = 1 ∨ m = -1 then (A * diskBesselFactor R k : ℂ) else 0) -
        ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))‖ ≤
        |A * diskBesselFactor R k| + |Γ| * (m : ℝ) ^ 2 + |F| * |(m : ℝ)| := by
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖if m = 1 ∨ m = -1 then (A * diskBesselFactor R k : ℂ) else 0‖ ≤
          |A * diskBesselFactor R k| := by
        split_ifs
        · rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
        · rw [norm_zero]; exact abs_nonneg _
      have h2' : ‖(Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ)‖ ≤
          |Γ| * (m : ℝ) ^ 2 + |F| * |(m : ℝ)| := by
        refine (norm_add_le _ _).trans (add_le_add (by simp [norm_pow, Real.norm_eq_abs]) ?_)
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_real,
          Real.norm_eq_abs, mul_comm |F|]
      linarith
    calc ‖φ.coeff m‖ * (‖_‖ * ‖φ.coeff m‖) = ‖_‖ * ‖φ.coeff m‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)
  have hre_tsum := (Complex.reCLM.hasSum hsum_c.hasSum).tsum_eq
  dsimp only [Complex.reCLM_apply] at hre_tsum
  rw [htsum, ← hre_tsum]
  have hsum_r : Summable fun m : ℤ ↦
      ((if m = 1 ∨ m = -1 then A * diskBesselFactor R k else 0) - Γ * (m : ℝ) ^ 2) *
        ‖φ.coeff m‖ ^ 2 :=
    (Complex.reCLM.hasSum hsum_c.hasSum).summable.congr fun m ↦ by
      simp only [Complex.reCLM_apply]; exact hterm_re m
  have hsplit_s := hsum_r.sum_add_tsum_subtype_compl ({0, 1, -1} : Finset ℤ)
  have hfin : ∑ m ∈ ({0, 1, -1} : Finset ℤ),
        ((if m = 1 ∨ m = -1 then A * diskBesselFactor R k else 0) -
            Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 =
      (A * diskBesselFactor R k - Γ) * (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) := by
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
    norm_num; ring
  have hcompl :
      ∑' m : {m : ℤ // m ∉ ({0, 1, -1} : Finset ℤ)},
          ((if (m : ℤ) = 1 ∨ (m : ℤ) = -1 then A * diskBesselFactor R k else 0) -
              Γ * ((m : ℤ) : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 =
        -(∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2) := by
    rw [← complZeroOneNegOneEquiv.tsum_eq, ← tsum_neg]
    exact tsum_congr fun ⟨m, _, hm1, hmn1⟩ ↦ by simp [complZeroOneNegOneEquiv, hm1, hmn1]
  calc ∑' m : ℤ, (starRingEnd ℂ (φ.coeff m) * (((if m = 1 ∨ m = -1 then
          (A * diskBesselFactor R k : ℂ) else 0) -
          ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ))) * φ.coeff m)).re
      = ∑' m : ℤ, ((if m = 1 ∨ m = -1 then A * diskBesselFactor R k else 0) -
          Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 := tsum_congr hterm_re
    _ = (∑ m ∈ ({0, 1, -1} : Finset ℤ), _) +
          (∑' m : {m : ℤ // m ∉ ({0, 1, -1} : Finset ℤ)}, _) := hsplit_s.symm
    _ = _ := by rw [hfin, hcompl]; ring

/-! ### Section 3.3b: `k = 0` spectrum, `prop:F-invariance`, and co-rotating shift -/

/-- Diagonal spectrum of `homogRefOperator` at `k = 0` (`eq:growth-rate` at `k = 0`). -/
theorem homogRefOperator_zero_k_single (v₀ F Γ A R : ℝ) (m : ℤ) (c : ℂ) :
    homogRefOperator v₀ F Γ A R 0 (CircleSobolev.single m c) =
      ((if m = 1 ∨ m = -1 then A - Γ else -(Γ * (m : ℝ) ^ 2) : ℝ) -
          Complex.I * (m : ℂ) * (F : ℂ)) • CircleSobolev.single (s := (0 : ℝ)) m c := by
  ext n
  rw [coeff_homogRefOperator, CircleSobolev.coeff_smul, CircleSobolev.coeff_single,
    CircleSobolev.coeff_single, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne n m with rfl | hnm
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp; ring
    · rcases eq_or_ne n (-1) with rfl | hnn1
      · simp; ring
      · simp [hn1, hnn1]; ring
  · simp [Pi.single_apply, hnm]

/-- Diagonal spectrum of `homogRefOperator` at zero propulsion speed `v₀ = 0` (`eq:growth-rate`). -/
theorem homogRefOperator_zero_speed_single (F Γ A R : ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (m : ℤ) (c : ℂ) :
    homogRefOperator 0 F Γ A R k (CircleSobolev.single m c) =
      ((if m = 1 ∨ m = -1 then A * diskBesselFactor R k - Γ else -(Γ * (m : ℝ) ^ 2) : ℝ) -
          Complex.I * (m : ℂ) * (F : ℂ)) • CircleSobolev.single (s := (0 : ℝ)) m c := by
  ext n
  rw [coeff_homogRefOperator, CircleSobolev.coeff_smul, CircleSobolev.coeff_single,
    CircleSobolev.coeff_single, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne n m with rfl | hnm
  · simp only [Pi.single_eq_same, Complex.ofReal_zero, mul_zero, zero_div, neg_zero, zero_mul,
      zero_add]
    rcases eq_or_ne n 1 with rfl | hn1
    · simp; ring
    · rcases eq_or_ne n (-1) with rfl | hnn1
      · simp; ring
      · simp [hn1, hnn1]; ring
  · simp [Pi.single_apply, hnm]

/-- Proposition `prop:F-invariance` (spectral part): at `k = 0`, the real part of the `m = ±1`
eigenvalue of `homogRefOperator` is `A - Γ`, independent of `F`, and vanishes iff
`γ = criticalCoupling2D norm R Γ`. -/
theorem prop_F_invariance_spectral (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R)
    (F₁ F₂ γ Γ : ℝ) :
    ((linearisedPrefactor norm R γ - Γ : ℝ) - Complex.I * (F₁ : ℂ)).re =
      ((linearisedPrefactor norm R γ - Γ : ℝ) - Complex.I * (F₂ : ℂ)).re ∧
    (((linearisedPrefactor norm R γ - Γ : ℝ) - Complex.I * (F₁ : ℂ)).re = 0 ↔
      γ = criticalCoupling2D norm R Γ) := by
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, sub_eq_zero]
  exact ⟨trivial, criticalCoupling2D_iff norm hR γ Γ⟩

/-- `F`-invariance of the linearised quadratic form at arbitrary `k` and `v₀`. -/
theorem re_inner_homogRefOperator_indep_F (v₀ F₁ F₂ Γ A R : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (φ : CircleSobolev 2 ℂ) :
    (inner ℂ (CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ)
        (homogRefOperator v₀ F₁ Γ A R k φ)).re =
      (inner ℂ (CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ)
        (homogRefOperator v₀ F₂ Γ A R k φ)).re := by
  rw [re_inner_homogRefOperator, re_inner_homogRefOperator]

/-- Angular shift equivariance of `alignmentInteraction` for all four normalisation variants. -/
theorem alignmentInteraction_add_angle (norm : AlignmentNormalisation) (R : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ) (c : AddCircle (2 * π))
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    alignmentInteraction norm R (fun x' θ' ↦ ρ x' (θ' + c)) x θ =
      alignmentInteraction norm R ρ x (θ + c) := by
  have hrot_sin (x' : EuclideanSpace ℝ (Fin 2)) :
      ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * ρ x' (θ' + c) =
        ∫ θ' : AddCircle (2 * π), circleSin 1 ((θ + c) - θ') * ρ x' θ' := by
    rw [← integral_add_right_eq_self (fun θ' ↦ circleSin 1 ((θ + c) - θ') * ρ x' θ') c]
    exact integral_congr_ae (Eventually.of_forall fun θ' ↦ by
      dsimp only; rw [show (θ + c) - (θ' + c) = θ - θ' by abel])
  have hnum : interactionNumerator R (fun x' θ' ↦ ρ x' (θ' + c)) x θ =
      interactionNumerator R ρ x (θ + c) := by
    rw [interactionNumerator_def, interactionNumerator_def]
    exact setIntegral_congr_fun measurableSet_closedBall fun x' _ ↦ hrot_sin x'
  have hden : normalisationFactor norm R (fun x' θ' ↦ ρ x' (θ' + c)) x θ =
      normalisationFactor norm R ρ x (θ + c) := by
    rw [normalisationFactor_def, normalisationFactor_def]
    cases norm
    · exact setIntegral_congr_fun measurableSet_closedBall fun x' _ ↦
        integral_add_right_eq_self (fun θ' ↦ ρ x' θ') c
    · rfl
    · exact integral_add_right_eq_self (fun θ' ↦ ρ x θ') c
    · rfl
  rw [alignmentInteraction_def, alignmentInteraction_def, hnum, hden]

/-- Co-rotating frame shift invariance (`prop:F-invariance` physical interpretation, lines
438–439) for `fpOperator` at `h = 0` when `v₀ = 0` or `ρ` is spatially homogeneous. -/
theorem fpOperator_corotating_shift (norm : AlignmentNormalisation) (R v₀ F γ Γ : ℝ)
    (ρ : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (hspatial : v₀ = 0 ∨ ∀ s y ψ, ρ s y ψ = ρ s x ψ)
    (hjoint : DifferentiableAt ℝ
      (fun p : ℝ × ℝ ↦ ρ p.1 x (p.2 : AddCircle (2 * π))) (t, θ + F * t))
    (hI_diff : DifferentiableAt ℝ
      (fun φ : ℝ ↦ alignmentInteraction norm R (ρ t) x (φ : AddCircle (2 * π))) (θ + F * t))
    (hθ2 : DifferentiableAt ℝ
      (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ ρ t x (ψ : AddCircle (2 * π))) φ) (θ + F * t)) :
    fpOperator v₀ 0 0 γ Γ (alignmentInteraction norm R)
        (fun s x' φ ↦ ρ s x' (φ + ((F * s : ℝ) : AddCircle (2 * π)))) t x θ =
      fpOperator v₀ F 0 γ Γ (alignmentInteraction norm R) ρ t x (θ + F * t) := by
  let g : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ :=
    fun s x' φ ↦ ρ s x' (φ + ((F * s : ℝ) : AddCircle (2 * π)))
  have hIop (φ : ℝ) :
      alignmentInteraction norm R (g t) x (φ : AddCircle (2 * π)) =
        alignmentInteraction norm R (ρ t) x ((φ + F * t : ℝ) : AddCircle (2 * π)) := by
    simpa [g, QuotientAddGroup.mk_add] using
      alignmentInteraction_add_angle norm R (ρ t) ((F * t : ℝ) : AddCircle (2 * π)) x
        (φ : AddCircle (2 * π))
  have hflux :
      (fun φ : ℝ ↦ (0 - 0 * Real.sin φ -
          γ * alignmentInteraction norm R (g t) x (φ : AddCircle (2 * π))) *
            g t x (φ : AddCircle (2 * π))) =
        fun φ : ℝ ↦ ((fun ψ : ℝ ↦ (-γ * alignmentInteraction norm R (ρ t) x
          (ψ : AddCircle (2 * π))) * ρ t x (ψ : AddCircle (2 * π))) (φ + F * t)) := by
    ext φ; simp [g, hIop φ, QuotientAddGroup.mk_add]
  let Φ : ℝ × ℝ → ℝ := fun p ↦ ρ p.1 x (p.2 : AddCircle (2 * π))
  let L := fderiv ℝ Φ (t, θ + F * t)
  have hL : HasFDerivAt Φ L (t, θ + F * t) := hjoint.hasFDerivAt
  have hc3 : HasDerivAt (fun ψ : ℝ ↦ (t, ψ)) ((0 : ℝ), (1 : ℝ)) (θ + F * t) :=
    (hasDerivAt_const (θ + F * t) t).prodMk (hasDerivAt_id' (θ + F * t))
  have hd_t :
      deriv (fun s ↦ g s x (θ : AddCircle (2 * π))) t =
        deriv (fun s ↦ ρ s x ((θ + F * t : ℝ) : AddCircle (2 * π))) t +
          F * deriv (fun ψ : ℝ ↦ ρ t x (ψ : AddCircle (2 * π))) (θ + F * t) := by
    have hc1 : HasDerivAt (fun s : ℝ ↦ (s, θ + F * s)) ((1 : ℝ), F) t :=
      (hasDerivAt_id' t).prodMk
        (((hasDerivAt_id' t).const_mul F).const_add θ |>.congr_deriv (by ring))
    have hc2 : HasDerivAt (fun s : ℝ ↦ (s, θ + F * t)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t (θ + F * t))
    have hd1 : HasDerivAt (fun s ↦ g s x (θ : AddCircle (2 * π))) (L ((1 : ℝ), F)) t := by
      convert (hL.comp_hasDerivAt t hc1) using 1; ext s; simp [Φ, g, QuotientAddGroup.mk_add]
    have hd2 : HasDerivAt (fun s ↦ Φ (s, θ + F * t)) (L ((1 : ℝ), (0 : ℝ))) t := by
      simpa only [Function.comp_def] using HasFDerivAt.comp_hasDerivAt t hL hc2
    have hd3 : HasDerivAt (fun ψ : ℝ ↦ Φ (t, ψ)) (L ((0 : ℝ), (1 : ℝ))) (θ + F * t) := by
      simpa only [Function.comp_def] using HasFDerivAt.comp_hasDerivAt (θ + F * t) hL hc3
    rw [hd1.deriv, hd2.deriv, hd3.deriv,
      show ((1 : ℝ), F) = ((1 : ℝ), (0 : ℝ)) + F • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, smul_eq_mul]
  have hd_space1 : fderiv ℝ (fun y ↦ g t y (θ : AddCircle (2 * π))) x (posDrift v₀ θ) = 0 := by
    rcases hspatial with rfl | hhom
    · simp [posDrift_def]
    · have hc : (fun y ↦ g t y (θ : AddCircle (2 * π))) = fun _ ↦ g t x (θ : AddCircle (2 * π)) :=
        funext fun y ↦ hhom t y _
      rw [hc, (hasFDerivAt_const _ _).fderiv, zero_apply]
  have hd_space2 :
      fderiv ℝ (fun y ↦ ρ t y ((θ + F * t : ℝ) : AddCircle (2 * π))) x
          (posDrift v₀ (θ + F * t)) = 0 := by
    rcases hspatial with rfl | hhom
    · simp [posDrift_def]
    · have hc : (fun y ↦ ρ t y ((θ + F * t : ℝ) : AddCircle (2 * π))) =
          fun _ ↦ ρ t x ((θ + F * t : ℝ) : AddCircle (2 * π)) := funext fun y ↦ hhom t y _
      rw [hc, (hasFDerivAt_const _ _).fderiv, zero_apply]
  have hd_θ_eq :
      (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ g t x (ψ : AddCircle (2 * π))) φ) =
        fun φ ↦ deriv (fun ψ : ℝ ↦ ρ t x (ψ : AddCircle (2 * π))) (φ + F * t) := by
    ext φ
    rw [show (fun ψ : ℝ ↦ g t x (ψ : AddCircle (2 * π))) =
        fun ψ ↦ ρ t x (((ψ + F * t : ℝ)) : AddCircle (2 * π)) from
      funext fun ψ ↦ by simp [g, QuotientAddGroup.mk_add]]
    exact deriv_comp_add_const (fun ψ : ℝ ↦ ρ t x (ψ : AddCircle (2 * π))) (F * t) φ
  have hρ_diff : DifferentiableAt ℝ (fun ψ : ℝ ↦ ρ t x (ψ : AddCircle (2 * π))) (θ + F * t) :=
    (hL.comp_hasDerivAt (θ + F * t) hc3).differentiableAt
  have hd2_diff : DifferentiableAt ℝ (fun φ : ℝ ↦
      (-γ * alignmentInteraction norm R (ρ t) x (φ : AddCircle (2 * π))) *
        ρ t x (φ : AddCircle (2 * π))) (θ + F * t) :=
    (hI_diff.const_mul (-γ)).mul hρ_diff
  have hd_flux1 :
      deriv (fun φ : ℝ ↦
          (-γ * alignmentInteraction norm R (ρ t) x ((φ + F * t : ℝ) : AddCircle (2 * π))) *
            ρ t x ((φ + F * t : ℝ) : AddCircle (2 * π))) θ =
        deriv (fun ψ : ℝ ↦ (-γ * alignmentInteraction norm R (ρ t) x (ψ : AddCircle (2 * π))) *
          ρ t x (ψ : AddCircle (2 * π))) (θ + F * t) := by
    simpa only [Function.comp_def, mul_one] using
      (hd2_diff.hasDerivAt.comp θ ((hasDerivAt_id' θ).add_const (F * t))).deriv
  have hd_flux2 :
      deriv (fun φ : ℝ ↦ (F - 0 * Real.sin φ -
            γ * alignmentInteraction norm R (ρ t) x (φ : AddCircle (2 * π))) *
          ρ t x (φ : AddCircle (2 * π))) (θ + F * t) =
        F * deriv (fun ψ : ℝ ↦ ρ t x (ψ : AddCircle (2 * π))) (θ + F * t) +
          deriv (fun ψ : ℝ ↦ (-γ * alignmentInteraction norm R (ρ t) x (ψ : AddCircle (2 * π))) *
            ρ t x (ψ : AddCircle (2 * π))) (θ + F * t) := by
    have hcongr : (fun φ : ℝ ↦ (F - 0 * Real.sin φ -
            γ * alignmentInteraction norm R (ρ t) x (φ : AddCircle (2 * π))) *
          ρ t x (φ : AddCircle (2 * π))) =
        (fun φ : ℝ ↦ F * ρ t x (φ : AddCircle (2 * π))) +
          fun φ : ℝ ↦ (-γ * alignmentInteraction norm R (ρ t) x (φ : AddCircle (2 * π))) *
            ρ t x (φ : AddCircle (2 * π)) := funext fun _ ↦ by simp only [Pi.add_apply]; ring
    have hd1_diff : DifferentiableAt ℝ (fun φ : ℝ ↦ F * ρ t x (φ : AddCircle (2 * π)))
        (θ + F * t) := hρ_diff.const_mul F
    rw [hcongr, deriv_add hd1_diff hd2_diff, deriv_const_mul _ hρ_diff]
  have hd_θ2 :
      deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ g t x (ψ : AddCircle (2 * π))) φ) θ =
        deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ ρ t x (ψ : AddCircle (2 * π))) φ) (θ + F * t) := by
    rw [hd_θ_eq]
    simpa only [Function.comp_def, mul_one] using
      (hθ2.hasDerivAt.comp θ ((hasDerivAt_id' θ).add_const (F * t))).deriv
  rw [fpOperator_def, fpOperator_def]
  change deriv (fun s ↦ g s x (θ : AddCircle (2 * π))) t +
      fderiv ℝ (fun y ↦ g t y (θ : AddCircle (2 * π))) x (posDrift v₀ θ) +
      deriv (fun φ ↦ (0 - 0 * Real.sin φ -
        γ * alignmentInteraction norm R (g t) x (φ : AddCircle (2 * π))) *
        g t x (φ : AddCircle (2 * π))) θ -
      Γ * deriv (fun φ ↦ deriv (fun ψ : ℝ ↦ g t x (ψ : AddCircle (2 * π))) φ) θ =
    deriv (fun s ↦ ρ s x ((θ + F * t : ℝ) : AddCircle (2 * π))) t +
      fderiv ℝ (fun y ↦ ρ t y ((θ + F * t : ℝ) : AddCircle (2 * π))) x
        (posDrift v₀ (θ + F * t)) +
      deriv (fun φ ↦ (F - 0 * Real.sin φ -
        γ * alignmentInteraction norm R (ρ t) x (φ : AddCircle (2 * π))) *
        ρ t x (φ : AddCircle (2 * π))) (θ + F * t) -
      Γ * deriv (fun φ ↦ deriv (fun ψ : ℝ ↦ ρ t x (ψ : AddCircle (2 * π))) φ) (θ + F * t)
  rw [hd_t, hd_space1, hd_space2, hflux, hd_flux1, hd_θ2, hd_flux2]
  ring

/-- Concrete non-vacuity witness instantiating `fpOperator_corotating_shift` on `norm = .full`,
`R = v₀ = F = γ = Γ = 1`, and the uniform density `ρ = fun _ _ _ ↦ uniformDensity`. -/
theorem nonvacuity_fpOperator_corotating_shift (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    let ρ : ℝ → EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ := fun _ _ _ ↦ uniformDensity
    fpOperator 1 0 0 1 1 (alignmentInteraction .full 1)
        (fun s x' φ ↦ ρ s x' (φ + ((1 * s : ℝ) : AddCircle (2 * π)))) t x θ =
      fpOperator 1 1 0 1 1 (alignmentInteraction .full 1) ρ t x (θ + 1 * t) := by
  refine fpOperator_corotating_shift .full 1 1 1 1 1 (fun _ _ _ ↦ uniformDensity) t x θ
    (Or.inr fun _ _ _ ↦ rfl) (differentiableAt_const _) ?_ ?_
  · have hcongr : (fun φ : ℝ ↦
        alignmentInteraction .full 1 (fun _ _ ↦ uniformDensity) x (φ : AddCircle (2 * π))) =
        fun _ ↦ 0 := funext fun φ ↦ alignmentInteraction_uniform .full 1 x (φ : AddCircle (2 * π))
    rw [hcongr]; exact differentiableAt_const _
  · simp only [deriv_const]; exact differentiableAt_const _

/-! ### Section 3.3c: Rigorous `subsec:spatial-homog` repair and `eq:growth-rate` counterexample -/

private theorem tridiag_cascade_zero {v₀ F Γ A R : ℝ} (hv₀ : v₀ ≠ 0)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) {φ : CircleSobolev 2 ℂ} {μ : ℂ}
    (heig : homogRefOperator v₀ F Γ A R k φ =
      μ • CircleSobolev.inclusion (by norm_num) φ)
    (htail : ∀ m : ℤ, 3 ≤ |m| → φ.coeff m = 0) : φ = 0 := by
  have hk_sq : (k 0) ^ 2 + (k 1) ^ 2 = ‖k‖ ^ 2 := by
    have := EuclideanSpace.norm_sq_eq k
    simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two] using this.symm
  have hk_norm_pos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
  have hα : (k 0 : ℂ) - Complex.I * (k 1 : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; have him := congrArg Complex.im h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.zero_re, Complex.sub_im,
      Complex.mul_im, one_mul, zero_sub, Complex.zero_im] at hre him
    nlinarith
  have hβ : (k 0 : ℂ) + Complex.I * (k 1 : ℂ) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.zero_re, Complex.add_im,
      Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre him
    nlinarith
  have hv₀c : -(Complex.I * (v₀ : ℂ) / 2) ≠ 0 := by
    simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hv₀]
  have hcoeff (m : ℤ) : (homogRefOperator v₀ F Γ A R k φ).coeff m = μ * φ.coeff m := by
    simpa [CircleSobolev.coeff_smul, CircleSobolev.coeff_inclusion] using
      congrArg (fun u : CircleSobolev 0 ℂ ↦ u.coeff m) heig
  have h2 : φ.coeff 2 = 0 := by
    have h3 := hcoeff 3; rw [coeff_homogRefOperator] at h3; norm_num at h3
    rw [htail 3 (by norm_num), htail 4 (by norm_num)] at h3
    simp only [mul_zero, sub_zero, add_zero, ← neg_mul] at h3
    exact ((mul_eq_zero.mp h3).resolve_left hv₀c |> mul_eq_zero.mp).resolve_left hα
  have hm2 : φ.coeff (-2) = 0 := by
    have hm3 := hcoeff (-3); rw [coeff_homogRefOperator] at hm3; norm_num at hm3
    rw [htail (-3) (by norm_num), htail (-4) (by norm_num)] at hm3
    simp only [mul_zero, sub_zero, zero_add, ← neg_mul] at hm3
    exact ((mul_eq_zero.mp hm3).resolve_left hv₀c |> mul_eq_zero.mp).resolve_left hβ
  have h1 : φ.coeff 1 = 0 := by
    have h2' := hcoeff 2; rw [coeff_homogRefOperator] at h2'; norm_num at h2'
    rw [h2, htail 3 (by norm_num)] at h2'
    simp only [mul_zero, sub_zero, add_zero, ← neg_mul] at h2'
    exact ((mul_eq_zero.mp h2').resolve_left hv₀c |> mul_eq_zero.mp).resolve_left hα
  have hm1 : φ.coeff (-1) = 0 := by
    have hm2' := hcoeff (-2); rw [coeff_homogRefOperator] at hm2'; norm_num at hm2'
    rw [hm2, htail (-3) (by norm_num)] at hm2'
    simp only [mul_zero, sub_zero, zero_add, ← neg_mul] at hm2'
    exact ((mul_eq_zero.mp hm2').resolve_left hv₀c |> mul_eq_zero.mp).resolve_left hβ
  have h0 : φ.coeff 0 = 0 := by
    have h1' := hcoeff 1; rw [coeff_homogRefOperator] at h1'; norm_num at h1'
    rw [h1, h2] at h1'
    simp only [mul_zero, sub_zero, add_zero, ← neg_mul] at h1'
    exact ((mul_eq_zero.mp h1').resolve_left hv₀c |> mul_eq_zero.mp).resolve_left hα
  ext m
  rcases le_or_gt 3 |m| with hm | hm
  · exact htail m hm
  · rcases abs_lt.mp hm with ⟨hm_gt, hm_lt⟩
    have : m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem l2_norm_sq_split (φ : CircleSobolev 2 ℂ) :
    ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ‖ ^ 2 =
      ‖φ.coeff 0‖ ^ 2 + (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) +
        ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, ‖φ.coeff m‖ ^ 2 := by
  let ψ : CircleSobolev 0 ℂ := CircleSobolev.inclusion (by norm_num) φ
  rw [(CircleSobolev.hasSum_norm_sq ψ).tsum_eq.symm]
  simp only [mul_zero, CircleSobolev.weight_zero_left, one_mul, CircleSobolev.coeff_inclusion, ψ]
  have hs := (summable_norm_sq_inclusion φ).sum_add_tsum_subtype_compl
    ({0, 1, -1} : Finset ℤ)
  have hfin : ∑ m ∈ ({0, 1, -1} : Finset ℤ), ‖φ.coeff m‖ ^ 2 =
      ‖φ.coeff 0‖ ^ 2 + (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) := by
    rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
  rw [← hs, hfin, ← complZeroOneNegOneEquiv.tsum_eq]; rfl

private theorem summable_compl_term (φ : CircleSobolev 2 ℂ) (M Γ : ℝ) :
    Summable fun m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1} ↦
      (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 := by
  have h1 := ((summable_norm_sq_inclusion φ).subtype
    (fun m : ℤ ↦ m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1)).mul_left M
  have h2 := ((summable_int_sq_mul_norm_sq φ).subtype
    (fun m : ℤ ↦ m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1)).mul_left Γ
  exact (h1.add h2).congr fun m ↦ by dsimp only [Function.comp_apply]; ring

private theorem tsum_compl_comb (φ : CircleSobolev 2 ℂ) (M Γ : ℝ) :
    M * (∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, ‖φ.coeff m‖ ^ 2) +
      ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 =
    ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 := by
  have h1 : Summable fun m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1} ↦ M * ‖φ.coeff m‖ ^ 2 :=
    ((summable_norm_sq_inclusion φ).subtype _).mul_left M
  have h2 : Summable fun m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1} ↦
      Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 :=
    (((summable_int_sq_mul_norm_sq φ).mul_left Γ).subtype
      (fun m : ℤ ↦ m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1)).congr fun m ↦ by
      dsimp only [Function.comp_apply]; ring
  rw [← tsum_mul_left, ← h1.tsum_add h2]
  exact tsum_congr fun m ↦ by ring

private theorem quad_diff_identity {v₀ F Γ A R : ℝ} {k : EuclideanSpace ℝ (Fin 2)}
    {φ : CircleSobolev 2 ℂ} {μ : ℂ}
    (heig : homogRefOperator v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ)
    (M : ℝ) :
    (M - μ.re) * ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ‖ ^ 2 =
      M * ‖φ.coeff 0‖ ^ 2 +
        (M - (A * diskBesselFactor R k - Γ)) * (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) +
        ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}, (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 := by
  let ψ : CircleSobolev 0 ℂ := CircleSobolev.inclusion (by norm_num) φ
  have hinner_lhs : (inner ℂ ψ (homogRefOperator v₀ F Γ A R k φ)).re = μ.re * ‖ψ‖ ^ 2 := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [pow_two]
  have hquad := re_inner_homogRefOperator v₀ F Γ A R k φ
  rw [hinner_lhs] at hquad
  rw [sub_mul, hquad, l2_norm_sq_split φ, mul_add, mul_add]
  linear_combination tsum_compl_comb φ M Γ

private theorem int_sq_ge_four_compl (m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}) :
    (4 : ℝ) ≤ (m.1 : ℝ) ^ 2 := by
  have ⟨h0, h1, hn1⟩ := m.2
  have hm2 : (2 : ℤ) ≤ |m.1| := by by_contra! h; rcases abs_lt.mp h with ⟨_, _⟩; omega
  have : (2 : ℝ) ≤ |(m.1 : ℝ)| := by exact_mod_cast hm2
  nlinarith [sq_abs (m.1 : ℝ)]

private theorem eigenvalue_re_le_max_of_mean_zero (F : ℝ) {Γ A R : ℝ} (hΓ : 0 < Γ)
    (k : EuclideanSpace ℝ (Fin 2)) {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) (hmean : φ.coeff 0 = 0)
    {μ : ℂ} (heig : homogRefOperator 0 F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re ≤ max (A * diskBesselFactor R k - Γ) (-4 * Γ) := by
  have hψ_pos : 0 < ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
      hφ (CircleSobolev.inclusion_injective (show (0 : ℝ) ≤ 2 by norm_num)
        (h.trans (map_zero _).symm)))
  let M : ℝ := max (A * diskBesselFactor R k - Γ) (-4 * Γ)
  have hdiff := quad_diff_identity heig M
  rw [hmean, norm_zero, zero_pow (by norm_num), mul_zero, zero_add] at hdiff
  have hM : -4 * Γ ≤ M := le_max_right _ _
  have htsum_nn : 0 ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1},
      (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 := tsum_nonneg fun m ↦ by
    have hsq4 := int_sq_ge_four_compl m; exact mul_nonneg (by nlinarith) (sq_nonneg _)
  have h1_nn : 0 ≤ (M - (A * diskBesselFactor R k - Γ)) *
      (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (by positivity)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith) hψ_pos)

/-- Rigorous `subsec:spatial-homog` spectral bound for `v₀ ≠ 0`, `k ≠ 0` without mean-zero
restriction: unconditionally for all `A` and `R`, `μ.re < max 0 (A S_R(|k|) - Γ)`. -/
theorem eigenvalue_re_lt_max_zero_of_ne_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (F : ℝ)
    {Γ A R : ℝ} (hΓ : 0 < Γ) (k : EuclideanSpace ℝ (Fin 2)) (hk : k ≠ 0)
    {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) {μ : ℂ}
    (heig : homogRefOperator v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re < max 0 (A * diskBesselFactor R k - Γ) := by
  have hψ_pos : 0 < ‖CircleSobolev.inclusion (show (0 : ℝ) ≤ 2 by norm_num) φ‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
      hφ (CircleSobolev.inclusion_injective (show (0 : ℝ) ≤ 2 by norm_num)
        (h.trans (map_zero _).symm)))
  let M : ℝ := max 0 (A * diskBesselFactor R k - Γ)
  have hdiff := quad_diff_identity heig M
  have hM0 : 0 ≤ M := le_max_left _ _
  have h0_nn : 0 ≤ M * ‖φ.coeff 0‖ ^ 2 := mul_nonneg hM0 (sq_nonneg _)
  have h1_nn : 0 ≤ (M - (A * diskBesselFactor R k - Γ)) *
      (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr (le_max_right _ _)) (by positivity)
  have hterm_nn (m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}) :
      0 ≤ (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 := by
    have hsq4 := int_sq_ge_four_compl m
    exact mul_nonneg (by nlinarith) (sq_nonneg _)
  have htsum_nn : 0 ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1},
      (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 := tsum_nonneg hterm_nn
  have hle : μ.re ≤ M :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith) hψ_pos)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [heq, sub_self, zero_mul] at hdiff
  have htsum_zero : ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1},
      (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 = 0 := by linarith
  have hsum_term := summable_compl_term φ M Γ
  refine hφ (tridiag_cascade_zero hv₀ hk heig fun m hm ↦ ?_)
  have hm_mem : m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1 := ⟨by intro h; subst h; norm_num at hm,
    by intro h; subst h; norm_num at hm, by intro h; subst h; norm_num at hm⟩
  have hz : (M + Γ * (m : ℝ) ^ 2) * ‖φ.coeff m‖ ^ 2 = 0 :=
    le_antisymm ((hsum_term.le_tsum ⟨m, hm_mem⟩ fun j _ ↦ hterm_nn j).trans htsum_zero.le)
      (hterm_nn ⟨m, hm_mem⟩)
  have hsq9 : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm
    nlinarith [sq_abs (m : ℝ)]
  have hpos : 0 < M + Γ * (m : ℝ) ^ 2 := by nlinarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hpos.ne'))

/-- Unconditional `subsec:spatial-homog` dominance for `k ≠ 0`, `v₀ ≠ 0`, `0 < Γ ≤ A`, `R > 0`
without mean-zero restriction: every nonzero eigenfunction has `Re μ < A - Γ`. -/
theorem eigenvalue_re_lt_critical_of_ne_zero_unrestricted {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (F : ℝ)
    {Γ A R : ℝ} (hΓ : 0 < Γ) (hΓA : Γ ≤ A) (hR : 0 < R)
    (k : EuclideanSpace ℝ (Fin 2)) (hk : k ≠ 0)
    {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) {μ : ℂ}
    (heig : homogRefOperator v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re < A - Γ := by
  have hlt := eigenvalue_re_lt_max_zero_of_ne_zero hv₀ F hΓ k hk hφ heig
  have hS := diskBesselFactor_lt_one R hR hk
  exact hlt.trans_le (max_le (by linarith) (by nlinarith))

/-- Strict dominance below the Bessel-attenuated rate `A S_R(|k|) - Γ` for `v₀ ≠ 0`, `k ≠ 0`
without mean-zero restriction whenever `0 ≤ A S_R(|k|) - Γ`. -/
theorem eigenvalue_re_lt_bessel_of_ne_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (F : ℝ)
    {Γ A R : ℝ} (hΓ : 0 < Γ) (k : EuclideanSpace ℝ (Fin 2)) (hk : k ≠ 0)
    (hA_lower : 0 ≤ A * diskBesselFactor R k - Γ)
    {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) {μ : ℂ}
    (heig : homogRefOperator v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re < A * diskBesselFactor R k - Γ := by
  have hlt := eigenvalue_re_lt_max_zero_of_ne_zero hv₀ F hΓ k hk hφ heig
  rwa [max_eq_right hA_lower] at hlt

/-- Stability of all `k ≠ 0` modes for `A ≤ Γ` (equivalently `γ ≤ criticalCoupling2D norm R Γ`),
valid even without assuming `φ.coeff 0 = 0` when `v₀ ≠ 0`. -/
theorem subcritical_stable_of_ne_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (F : ℝ)
    {Γ A R : ℝ} (hΓ : 0 < Γ) (hA0 : 0 ≤ A) (hAΓ : A ≤ Γ) (hR : 0 < R)
    (k : EuclideanSpace ℝ (Fin 2)) (hk : k ≠ 0)
    {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) {μ : ℂ}
    (heig : homogRefOperator v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re < 0 := by
  let ψ : CircleSobolev 0 ℂ := CircleSobolev.inclusion (by norm_num) φ
  have hψ_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
    hφ (CircleSobolev.inclusion_injective (show (0 : ℝ) ≤ 2 by norm_num)
      (h.trans (map_zero _).symm)))
  have hinner_lhs : (inner ℂ ψ (homogRefOperator v₀ F Γ A R k φ)).re = μ.re * ‖ψ‖ ^ 2 := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [pow_two]
  have hquad := re_inner_homogRefOperator v₀ F Γ A R k φ
  rw [hinner_lhs] at hquad
  have hS := diskBesselFactor_lt_one R hR hk
  have hAS_neg : A * diskBesselFactor R k - Γ < 0 := by
    rcases eq_or_lt_of_le hA0 with rfl | hA_pos
    · linarith
    · have : A * diskBesselFactor R k < A := mul_lt_of_lt_one_right hA_pos hS
      linarith
  have hterm_nn (m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1}) :
      0 ≤ Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 :=
    mul_nonneg (mul_nonneg hΓ.le (sq_nonneg _)) (sq_nonneg _)
  have h1_np : (A * diskBesselFactor R k - Γ) * (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hAS_neg.le (by positivity)
  have htsum_nn : 0 ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1},
      Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 := tsum_nonneg hterm_nn
  have hμ_le : μ.re ≤ 0 := nonpos_of_mul_nonpos_left (by linarith) hψ_pos
  refine lt_of_le_of_ne hμ_le fun h0 ↦ ?_
  rw [h0, zero_mul] at hquad
  have hsum_zero : ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1},
      Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 = 0 := by linarith
  have htail_sum : Summable fun m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1} ↦
      Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 :=
    (((summable_int_sq_mul_norm_sq φ).mul_left Γ).subtype _).congr fun m ↦ by
      dsimp only [Function.comp_apply]; ring
  refine hφ (tridiag_cascade_zero hv₀ hk heig fun m hm ↦ ?_)
  have hm_mem : m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1 := ⟨by intro h; subst h; norm_num at hm,
    by intro h; subst h; norm_num at hm, by intro h; subst h; norm_num at hm⟩
  have hz : Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 = 0 :=
    le_antisymm ((htail_sum.le_tsum ⟨m, hm_mem⟩ fun j _ ↦ hterm_nn j).trans hsum_zero.le)
      (hterm_nn ⟨m, hm_mem⟩)
  have hpos : 0 < Γ * (m : ℝ) ^ 2 := by
    have hsq9 : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm
      nlinarith [sq_abs (m : ℝ)]
    nlinarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hpos.ne'))

/-- Zero-speed (`v₀ = 0`) version of `subsec:spatial-homog`: for `k ≠ 0`, `A > 0`, `Γ > 0`,
`R > 0`, every nonzero mean-zero eigenfunction satisfies
`μ.re ≤ max (A S_R(|k|) - Γ) (-4Γ) < A - Γ`. -/
theorem eigenvalue_re_lt_of_zero_speed (F : ℝ) {Γ A R : ℝ} (hΓ : 0 < Γ) (hA : 0 < A) (hR : 0 < R)
    (k : EuclideanSpace ℝ (Fin 2)) (hk : k ≠ 0)
    {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) (hmean : φ.coeff 0 = 0) {μ : ℂ}
    (heig : homogRefOperator 0 F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re < A - Γ := by
  have hS := diskBesselFactor_lt_one R hR hk
  exact (eigenvalue_re_le_max_of_mean_zero F hΓ k hφ hmean heig).trans_lt
    (max_lt (by nlinarith) (by linarith))

/-- Concrete counterexample witness to the printed transport Fourier sign in `main_draft.tex`
(lines 319–320) at `v₀ = 1 > 0`, `k = (0, 1) ≠ 0`, `φ = single 0 1` (`φ(θ) = 1`), and `m = 1`:
the true `m = 1` Fourier coefficient of `-i v₀ (k₀ cos θ + k₁ sin θ) φ(θ)` is `-1 / 2`, whereas
the printed expression `-(i v₀ / 2)[(k₀ + i k₁) φ̂₀ + (k₀ - i k₁) φ̂₂]` evaluates to `+1 / 2`. -/
theorem counterexample_transport_fourier_sign :
    let v₀ : ℝ := 1
    let k : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let φ : CircleSobolev 0 ℂ := CircleSobolev.single 0 1
    (transportOp 0 v₀ k φ).coeff 1 ≠
      -(Complex.I * (v₀ : ℂ) / 2) *
        (((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) * φ.coeff 0 +
          ((k 0 : ℂ) - Complex.I * (k 1 : ℂ)) * φ.coeff 2) := by
  dsimp only
  intro h
  simp only [coeff_transportOp, CircleSobolev.coeff_single, sub_self, Pi.single_eq_same,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hp2 : (Pi.single (0 : ℤ) (1 : ℂ) : ℤ → ℂ) 2 = 0 := Pi.single_eq_of_ne (by decide) _
  have hp12 : (Pi.single (0 : ℤ) (1 : ℂ) : ℤ → ℂ) (1 + 1) = 0 := Pi.single_eq_of_ne (by decide) _
  rw [hp2, hp12] at h
  have hre := congrArg Complex.re h
  norm_num at hre

/-! ### Section 3.3d: General `k = 0` spectral characterization -/

/-- Every nonzero `H²` eigenfunction of `homogRefOperator` at `k = 0` has eigenvalue equal to
one of the diagonal Fourier eigenvalues. -/
theorem exists_mode_of_eigenpair_zero_k (v₀ F Γ A R : ℝ)
    {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) {μ : ℂ}
    (heig : homogRefOperator v₀ F Γ A R 0 φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    ∃ m : ℤ, φ.coeff m ≠ 0 ∧
      μ = ((if m = 1 ∨ m = -1 then A - Γ else -(Γ * (m : ℝ) ^ 2) : ℝ) -
        Complex.I * (m : ℂ) * (F : ℂ)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, φ.coeff m ≠ 0 := by
    by_contra! h
    exact hφ (CircleSobolev.ext (funext h))
  refine ⟨m, hm, ?_⟩
  have hcoeff := congrArg (fun u : CircleSobolev 0 ℂ ↦ u.coeff m) heig
  rw [coeff_homogRefOperator, CircleSobolev.coeff_smul, CircleSobolev.coeff_inclusion,
    Pi.smul_apply, smul_eq_mul, diskBesselFactor_zero, Complex.ofReal_one, mul_one] at hcoeff
  have h00 : ((0 : EuclideanSpace ℝ (Fin 2)) 0 : ℂ) = 0 := by simp
  have h01 : ((0 : EuclideanSpace ℝ (Fin 2)) 1 : ℂ) = 0 := by simp
  rw [h00, h01] at hcoeff
  have hdiag : ((if m = 1 ∨ m = -1 then A - Γ else -(Γ * (m : ℝ) ^ 2) : ℝ) : ℂ) -
      Complex.I * (m : ℂ) * (F : ℂ) = μ := by
    refine mul_right_cancel₀ hm ?_
    rcases eq_or_ne m 1 with rfl | hm1
    · simp only [↓reduceIte, true_or, Int.cast_one, mul_one, Complex.ofReal_sub]
      rw [← hcoeff]
      simp; ring
    · rcases eq_or_ne m (-1) with rfl | hmn1
      · simp only [hm1, ↓reduceIte, or_true, Int.cast_neg, Int.cast_one, Complex.ofReal_sub]
        rw [← hcoeff]
        simp; ring
      · simp only [hm1, hmn1, ↓reduceIte, or_self, Complex.ofReal_neg, Complex.ofReal_mul,
          Complex.ofReal_pow, Complex.ofReal_intCast]
        rw [← hcoeff]
        simp [hm1, hmn1]; ring
  exact hdiag.symm

/-- For any nonzero mean-zero `H²` eigenfunction of `homogRefOperator` at `k = 0` with `0 < Γ`,
the real part of the eigenvalue is bounded above by `max (A - Γ) (-4 * Γ)`. -/
theorem eigenvalue_re_le_max_of_zero_k (v₀ F : ℝ) {Γ A R : ℝ} (hΓ : 0 < Γ)
    {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) (hmean : φ.coeff 0 = 0) {μ : ℂ}
    (heig : homogRefOperator v₀ F Γ A R 0 φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re ≤ max (A - Γ) (-4 * Γ) := by
  obtain ⟨m, hm, rfl⟩ := exists_mode_of_eigenpair_zero_k v₀ F Γ A R hφ heig
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm hmean
  rw [← Complex.ofReal_intCast m]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
  split_ifs with hm1
  · exact le_max_left _ _
  · have hm_abs : (2 : ℤ) ≤ |m| := by
      by_contra! h
      rcases abs_lt.mp h with ⟨_, _⟩
      omega
    have hm_sq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm_abs
      nlinarith [sq_abs (m : ℝ)]
    exact le_trans (by nlinarith) (le_max_right _ _)

/-- For any nonzero mean-zero `H²` eigenfunction of `homogRefOperator` at `k = 0` with `0 < Γ`
and `0 ≤ A`, the real part of the eigenvalue is bounded above by `A - Γ`. -/
theorem eigenvalue_re_le_critical_of_zero_k (v₀ F : ℝ) {Γ A R : ℝ} (hΓ : 0 < Γ) (hA : 0 ≤ A)
    {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) (hmean : φ.coeff 0 = 0) {μ : ℂ}
    (heig : homogRefOperator v₀ F Γ A R 0 φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re ≤ A - Γ :=
  (eigenvalue_re_le_max_of_zero_k v₀ F hΓ hφ hmean heig).trans (max_le le_rfl (by linarith))

/-- At `k = 0`, the first Fourier mode `(CircleSobolev.single 1 1, (A - Γ) - i F)` is an explicit
nonzero mean-zero eigenpair of `homogRefOperator` attaining `Re μ = A - Γ`. -/
theorem exists_eigenpair_critical_zero_k (v₀ F Γ A R : ℝ) :
    ∃ (φ : CircleSobolev 2 ℂ) (μ : ℂ), φ ≠ 0 ∧ φ.coeff 0 = 0 ∧
      homogRefOperator v₀ F Γ A R 0 φ = μ • CircleSobolev.inclusion (by norm_num) φ ∧
      μ.re = A - Γ := by
  refine ⟨CircleSobolev.single 1 1, ((A - Γ : ℝ) : ℂ) - Complex.I * (F : ℂ), ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun u : CircleSobolev 2 ℂ ↦ u.coeff 1) h
    simp at h1
  · simp
  · rw [homogRefOperator_zero_k_single, CircleSobolev.inclusion_single]
    simp
  · simp

private theorem linearisedPrefactor_lt_iff (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R)
    (γ Γ : ℝ) : linearisedPrefactor norm R γ < Γ ↔ γ < criticalCoupling2D norm R Γ := by
  rw [linearisedPrefactor_def, criticalCoupling2D_def]
  have hpiR : 0 < π * R ^ 2 := by positivity
  cases norm
  · constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ hpiR]; constructor <;> intro h <;> nlinarith
  · rw [lt_div_iff₀ hpiR]; constructor <;> intro h <;> nlinarith
  · exact (lt_div_iff₀ Real.pi_pos).symm

private theorem eigenvalue_re_le_critical_all (v₀ F : ℝ) {Γ A R : ℝ} (hΓ : 0 < Γ) (hA : 0 ≤ A)
    (hR : 0 < R) (k : EuclideanSpace ℝ (Fin 2)) (hdeg : v₀ = 0 ∨ k = 0)
    {φ : CircleSobolev 2 ℂ} (hφ : φ ≠ 0) (hmean : φ.coeff 0 = 0) {μ : ℂ}
    (heig : homogRefOperator v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ) :
    μ.re ≤ A - Γ := by
  by_cases hk : k = 0
  · subst hk; exact eigenvalue_re_le_critical_of_zero_k v₀ F hΓ hA hφ hmean heig
  · have hv₀ : v₀ = 0 := hdeg.resolve_right hk
    subst hv₀
    have hle := eigenvalue_re_le_max_of_mean_zero F hΓ k hφ hmean heig
    have hS := (diskBesselFactor_lt_one R hR hk).le
    exact hle.trans (max_le (by nlinarith) (by linarith))

/-- Complete `subsec:spatial-homog` instability threshold across all wavenumbers `k ∈ ℝ²` and
propulsion speeds `v₀ ∈ ℝ`: an unstable `H²` eigenpair exists (without mean-zero restriction)
iff `γ > criticalCoupling2D norm R Γ`. -/
theorem exists_unstable_eigenpair_homogRefOperator_iff (norm : AlignmentNormalisation)
    (v₀ F : ℝ) {Γ R : ℝ} (hΓ : 0 < Γ) (hR : 0 < R) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∃ (k : EuclideanSpace ℝ (Fin 2)) (φ : CircleSobolev 2 ℂ) (μ : ℂ),
      φ ≠ 0 ∧
      homogRefOperator v₀ F Γ (linearisedPrefactor norm R γ) R k φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ ∧ 0 < μ.re) ↔
      criticalCoupling2D norm R Γ < γ := by
  have hA := linearisedPrefactor_nonneg norm R hγ
  refine ⟨fun ⟨k, φ, μ, hφ, heig, hμ⟩ ↦ (criticalCoupling2D_lt_iff norm hR γ Γ).mp ?_,
    fun hγc ↦ ?_⟩
  · by_contra! hAΓ
    let ψ : CircleSobolev 0 ℂ := CircleSobolev.inclusion (by norm_num) φ
    have hψ_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
      hφ (CircleSobolev.inclusion_injective (show (0 : ℝ) ≤ 2 by norm_num)
        (h.trans (map_zero _).symm)))
    have hinner_lhs : (inner ℂ ψ (homogRefOperator v₀ F Γ
        (linearisedPrefactor norm R γ) R k φ)).re = μ.re * ‖ψ‖ ^ 2 := by
      rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [pow_two]
    have hquad := re_inner_homogRefOperator v₀ F Γ (linearisedPrefactor norm R γ) R k φ
    rw [hinner_lhs] at hquad
    have hS := (abs_le.mp (abs_diskBesselFactor_le_one R hR k)).2
    have hAS_np : linearisedPrefactor norm R γ * diskBesselFactor R k - Γ ≤ 0 := by nlinarith
    have h1_np : (linearisedPrefactor norm R γ * diskBesselFactor R k - Γ) *
        (‖φ.coeff 1‖ ^ 2 + ‖φ.coeff (-1)‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hAS_np (by positivity)
    have htsum_nn : 0 ≤ ∑' m : {m : ℤ // m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1},
        Γ * (m : ℝ) ^ 2 * ‖φ.coeff m‖ ^ 2 :=
      tsum_nonneg fun m ↦ mul_nonneg (mul_nonneg hΓ.le (sq_nonneg _)) (sq_nonneg _)
    have hμ_le : μ.re ≤ 0 := nonpos_of_mul_nonpos_left (by linarith) hψ_pos
    linarith
  · have hΓA := (criticalCoupling2D_lt_iff norm hR γ Γ).mpr hγc
    obtain ⟨φ, μ, hφ, _, heig, hμ⟩ :=
      exists_eigenpair_critical_zero_k v₀ F Γ (linearisedPrefactor norm R γ) R
    exact ⟨0, φ, μ, hφ, heig, by linarith⟩

/-- Complete `subsec:spatial-homog` linear stability characterization across all wavenumbers
`k ∈ ℝ²` and propulsion speeds `v₀ ∈ ℝ`: every nonzero `H²` eigenpair (mean-zero only when
`v₀ = 0` or `k = 0`) has `Re μ < 0` iff `γ < criticalCoupling2D norm R Γ`. -/
theorem all_eigenpairs_stable_homogRefOperator_iff (norm : AlignmentNormalisation)
    (v₀ F : ℝ) {Γ R : ℝ} (hΓ : 0 < Γ) (hR : 0 < R) {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ (k : EuclideanSpace ℝ (Fin 2)) (φ : CircleSobolev 2 ℂ) (μ : ℂ),
      φ ≠ 0 → (v₀ = 0 ∨ k = 0 → φ.coeff 0 = 0) →
      homogRefOperator v₀ F Γ (linearisedPrefactor norm R γ) R k φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ → μ.re < 0) ↔
      γ < criticalCoupling2D norm R Γ := by
  have hA := linearisedPrefactor_nonneg norm R hγ
  refine ⟨fun hall ↦ (linearisedPrefactor_lt_iff norm hR γ Γ).mp ?_,
    fun hγc k φ μ hφ hmean heig ↦ ?_⟩
  · obtain ⟨φ, μ, hφ, hmean, heig, hμ⟩ :=
      exists_eigenpair_critical_zero_k v₀ F Γ (linearisedPrefactor norm R γ) R
    have hlt := hall 0 φ μ hφ (fun _ ↦ hmean) heig; linarith
  · have hAΓ := (linearisedPrefactor_lt_iff norm hR γ Γ).mpr hγc
    by_cases hdeg : v₀ = 0 ∨ k = 0
    · have hle := eigenvalue_re_le_critical_all v₀ F hΓ hA hR k hdeg hφ (hmean hdeg) heig
      linarith
    · push Not at hdeg
      exact subcritical_stable_of_ne_zero hdeg.1 F hΓ hA hAΓ.le hR k hdeg.2 hφ heig

/-! ### Section 3.3e: Unrestricted `eq:growth-rate` refutation -/

/-- Unrestricted refutation of the exact growth-rate formula for `v₀ > 0` and `k ≠ 0` whenever
`0 ≤ A * diskBesselFactor R k - Γ`: no nonzero `φ ∈ CircleSobolev 2 ℂ` (even without assuming
`φ.coeff 0 = 0`) solves `L(k) φ = μ • φ` with `Re μ = A * diskBesselFactor R k - Γ`. -/
theorem not_exists_eigenvalue_growthRate_pos_speed_unrestricted {v₀ : ℝ} (hv₀ : 0 < v₀) (F : ℝ)
    {Γ A R : ℝ} (hΓ : 0 < Γ) (k : EuclideanSpace ℝ (Fin 2)) (hk : k ≠ 0)
    (hA_lower : 0 ≤ A * diskBesselFactor R k - Γ) :
    ¬ ∃ (φ : CircleSobolev 2 ℂ) (μ : ℂ), φ ≠ 0 ∧
      homogRefOperator v₀ F Γ A R k φ = μ • CircleSobolev.inclusion (by norm_num) φ ∧
      μ.re = A * diskBesselFactor R k - Γ := by
  rintro ⟨φ, μ, hφ, heig, hre⟩
  have hlt := eigenvalue_re_lt_bessel_of_ne_zero hv₀.ne' F hΓ k hk hA_lower hφ heig
  linarith

/-- Unrestricted concrete counterexample witness under all standing positivity hypotheses
(`v₀ = 1`, `F = 1`, `Γ = 1`, `γ = 4` so `A = linearisedPrefactor .full 1 4 = 2`, `R = 1`,
`k = (1, 0)`): no nonzero `φ ∈ CircleSobolev 2 ℂ` (without mean-zero restriction) solves
`L(k) φ = μ • φ` with `Re μ = A * diskBesselFactor 1 !₂[1, 0] - 1`. -/
theorem counterexample_eq_growth_rate_unrestricted :
    let A := linearisedPrefactor .full 1 4
    ¬ ∃ (φ : CircleSobolev 2 ℂ) (μ : ℂ), φ ≠ 0 ∧
      homogRefOperator 1 1 1 A 1 !₂[1, 0] φ = μ • CircleSobolev.inclusion (by norm_num) φ ∧
      μ.re = A * diskBesselFactor 1 !₂[1, 0] - 1 := by
  let k : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hk : k ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [k] at h0
  have hk_norm : ‖k‖ = 1 := by
    have hsq : ‖k‖ ^ 2 = 1 := by
      simpa [k, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two] using EuclideanSpace.norm_sq_eq k
    nlinarith [norm_nonneg k]
  have hS_ge : (1 / 2 : ℝ) ≤ diskBesselFactor 1 k := by
    rw [diskBesselFactor_of_ne_zero 1 hk, hk_norm, mul_one,
      two_mul_besselJ_one_div_eq_integral zero_lt_one]
    have hpi3 : (1 : ℝ) ≤ π / 3 := by linarith [Real.pi_gt_three]
    have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        √(1 - t ^ 2) * (1 / 2 : ℝ) ≤ √(1 - t ^ 2) * Real.cos (1 * t) := by
      intro t ht
      have ht_abs : |t| ≤ 1 := abs_le.mpr ht
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (1 * t) := by
        rw [one_mul, ← Real.cos_abs t, ← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg t, by linarith⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (ht_abs.trans hpi3)
      exact mul_le_mul_of_nonneg_left hcos (Real.sqrt_nonneg _)
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ √(1 - t ^ 2) * (1 / 2 : ℝ)) volume (-1) 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ √(1 - t ^ 2) * (1 / 2 : ℝ)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ √(1 - t ^ 2) * Real.cos (1 * t)) volume (-1) 1 :=
      (by fun_prop :
        Continuous fun t : ℝ ↦ √(1 - t ^ 2) * Real.cos (1 * t)).intervalIntegrable _ _
    have hint := intervalIntegral.integral_mono_on (by norm_num) hi1 hi2 hpt
    rw [intervalIntegral.integral_mul_const, integral_sqrt_one_sub_sq] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ 2 / π)
    have hval : (2 / π) * ((π / 2) * (1 / 2)) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    linarith
  have hA : linearisedPrefactor .full 1 4 = 2 := by rw [linearisedPrefactor_def]; norm_num
  have hbnd : 0 ≤ linearisedPrefactor .full 1 4 * diskBesselFactor 1 k - 1 := by
    rw [hA]
    linarith
  exact not_exists_eigenvalue_growthRate_pos_speed_unrestricted
    zero_lt_one 1 zero_lt_one k hk hbnd

/-! ### Section 3.3f: Physical-space `h = 0` plane-wave PDE decoupling -/

private theorem integral_volume_fourier_neg_mul_circle (f : C(AddCircle (2 * π), ℂ)) (m : ℤ) :
    (∫ θ' : AddCircle (2 * π), fourier (T := 2 * π) (-m) θ' * f θ') =
      (2 * π : ℂ) * fourierCoeff f m := by
  rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, fourierCoeff_eq_intervalIntegral f m 0]
  simp only [zero_add, smul_eq_mul, Complex.real_smul, one_div]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

private theorem linearisedAlignmentC_planeWave (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R)
    (k : EuclideanSpace ℝ (Fin 2)) (u : C(AddCircle (2 * π), ℂ))
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    linearisedAlignmentC norm R
        (fun x' θ' ↦ Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) * u θ') x θ =
      Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) *
        ((π * R ^ 2 * diskBesselFactor R k /
          normalisationFactor norm R (fun _ _ ↦ uniformDensity) x 0 : ℝ) : ℂ) *
        (-Complex.I * π * fourierCoeff u 1 * fourier (T := 2 * π) 1 θ +
          Complex.I * π * fourierCoeff u (-1) * fourier (T := 2 * π) (-1) θ) := by
  rw [linearisedAlignmentC_def]
  have hinner : (fun x' : EuclideanSpace ℝ (Fin 2) ↦
        ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) *
          (Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) * u θ')) =
      fun x' ↦ Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) *
        ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * u θ' := by
    ext x'
    rw [← integral_const_mul]
    congr 1
    ext θ'
    ring
  have hsub : ∀ θ' : AddCircle (2 * π),
      (circleSin 1 (θ - θ') : ℂ) * u θ' =
        (fourier (T := 2 * π) 1 θ / (2 * Complex.I)) * (fourier (T := 2 * π) (-1) θ' * u θ') -
          (fourier (T := 2 * π) (-1) θ / (2 * Complex.I)) *
            (fourier (T := 2 * π) 1 θ' * u θ') := fun θ' ↦ by
    rw [circleSin_one_eq_fourier (θ - θ')]
    have hf1 : ∀ n : ℤ, fourier (T := 2 * π) n (θ - θ') =
        fourier (T := 2 * π) n θ * fourier (T := 2 * π) (-n) θ' := fun n ↦ by
      induction θ using QuotientAddGroup.induction_on with | H x₀ =>
      induction θ' using QuotientAddGroup.induction_on with | H y₀ =>
      rw [← QuotientAddGroup.mk_sub, fourier_two_pi_coe_apply, fourier_two_pi_coe_apply,
        fourier_two_pi_coe_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hf1 1, hf1 (-1), neg_neg]
    ring
  have hint1 : Integrable (fun θ' : AddCircle (2 * π) ↦
      (fourier (T := 2 * π) 1 θ / (2 * Complex.I)) *
        (fourier (T := 2 * π) (-1) θ' * u θ')) volume :=
    (((fourier (-1)).continuous.mul u.continuous).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun θ' : AddCircle (2 * π) ↦
      (fourier (T := 2 * π) (-1) θ / (2 * Complex.I)) *
        (fourier (T := 2 * π) 1 θ' * u θ')) volume :=
    (((fourier 1).continuous.mul u.continuous).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htheta : (∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * u θ') =
      -Complex.I * π * fourierCoeff u 1 * fourier (T := 2 * π) 1 θ +
        Complex.I * π * fourierCoeff u (-1) * fourier (T := 2 * π) (-1) θ := by
    simp_rw [hsub]
    rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
      integral_volume_fourier_neg_mul_circle u 1,
      show (fourier (T := 2 * π) 1 : AddCircle (2 * π) → ℂ) = fourier (T := 2 * π) (-(-1)) by
        rw [neg_neg],
      integral_volume_fourier_neg_mul_circle u (-1)]
    field_simp [Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hinner, integral_mul_const, integral_closedBall_cexp_inner_shift hR k x, htheta,
    normalisationFactor_uniform norm hR x θ, normalisationFactor_uniform norm hR x 0]
  push_cast
  ring

private theorem neg_fderiv_planeWave_posDrift_h0 (v₀ : ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (φ : CircleSobolev 1 ℂ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    -fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) *
          CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) φ
            (θ : AddCircle (2 * π)))
        x (posDrift v₀ θ) =
      Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) *
        CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (transportOp 1 v₀ k φ) (θ : AddCircle (2 * π)) := by
  let c : ℂ :=
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) φ (θ : AddCircle (2 * π))
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.I * (⟪k, y⟫ : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ k).hasFDerivAt).const_mul Complex.I
  have hexp : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) * c)
      (c • (Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))))) x :=
    (hlin.cexp.const_mul c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ c)
  rw [hexp.fderiv, toContinuousMap_transportOp (by norm_num : (1 : ℝ) / 2 < 1) v₀ k φ
    (θ : AddCircle (2 * π))]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, posDrift_def, inner_smul_right]
  have hinner_vec : ⟪k, !₂[Real.cos θ, Real.sin θ]⟫ =
      k 0 * Real.cos θ + k 1 * Real.sin θ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [hinner_vec, circleCos_coe, circleSin_coe, Int.cast_one, one_mul]
  dsimp only [c]
  push_cast
  ring

/-- Physical-space `h = 0` plane-wave PDE decoupling for all four `AlignmentNormalisation`
variants: on `η(x, θ) = exp(i ⟪k, x⟫) u(θ)` with `u` the continuous representative of
`φ : CircleSobolev 3 ℂ`, the physical-space linearised Fokker–Planck PDE operator decouples as
`exp(i ⟪k, x⟫) ψ(θ)` where `CircleSobolev.ofContinuousMap (2 * π) ψ` equals
`homogRefOperator v₀ F Γ (linearisedPrefactor norm R γ) R k (CircleSobolev.inclusion _ φ)`. -/
theorem linearisedPDE_h0_planeWave (norm : AlignmentNormalisation) (v₀ F γ Γ : ℝ)
    {R : ℝ} (hR : 0 < R) (k : EuclideanSpace ℝ (Fin 2)) (φ : CircleSobolev 3 ℂ) :
    let u : C(AddCircle (2 * π), ℂ) :=
      CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
    let η : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ :=
      fun x' θ' ↦ Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) * u θ'
    ∃ ψ : C(AddCircle (2 * π), ℂ),
      CircleSobolev.ofContinuousMap (2 * π) ψ =
        homogRefOperator v₀ F Γ (linearisedPrefactor norm R γ) R k
          (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ∧
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
        -fderiv ℝ (fun y ↦ η y (θ : AddCircle (2 * π))) x (posDrift v₀ θ) +
          (Γ : ℂ) * deriv (fun φ₀ : ℝ ↦
            deriv (fun ψ₀ : ℝ ↦ η x (ψ₀ : AddCircle (2 * π))) φ₀) θ +
          (γ * uniformDensity : ℂ) * deriv (fun φ₀ : ℝ ↦
            linearisedAlignmentC norm R η x (φ₀ : AddCircle (2 * π))) θ -
          (F : ℂ) * deriv (fun φ₀ : ℝ ↦ η x (φ₀ : AddCircle (2 * π))) θ =
          Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) * ψ (θ : AddCircle (2 * π)) := by
  dsimp only
  let A : ℝ := linearisedPrefactor norm R γ
  let φ₁ : CircleSobolev 1 ℂ := CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 3) φ
  let φ' : CircleSobolev 2 ℂ :=
    CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ
  let φ'' : CircleSobolev 1 ℂ :=
    CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) φ'
  let align₁ : CircleSobolev 1 ℂ :=
    CircleSobolev.single (s := (1 : ℝ)) 1 (φ.coeff 1) +
      CircleSobolev.single (s := (1 : ℝ)) (-1) (φ.coeff (-1))
  let ψ₁ : CircleSobolev 1 ℂ :=
    transportOp 1 v₀ k φ₁ + (Γ : ℂ) • φ'' -
      (F : ℂ) • CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 3) φ +
      ((A * diskBesselFactor R k : ℂ)) • align₁
  let ψ : C(AddCircle (2 * π), ℂ) :=
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) ψ₁
  refine ⟨ψ, ?_, fun x θ ↦ ?_⟩
  · rw [CircleSobolev.ofContinuousMap_toContinuousMap]
    refine CircleSobolev.coeff_injective (funext fun m ↦ ?_)
    rw [CircleSobolev.coeff_inclusion, coeff_homogRefOperator]
    simp only [ψ₁, align₁, φ₁, φ', φ'', CircleSobolev.coeff_add, CircleSobolev.coeff_sub,
      CircleSobolev.coeff_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      coeff_transportOp, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative,
      CircleSobolev.coeff_single]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfac : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (m : ℂ) := by push_cast; field_simp [hpi]
    rw [hfac, show (Complex.I * (m : ℂ)) * ((Complex.I * (m : ℂ)) * φ.coeff m) =
        -((m : ℂ) ^ 2) * φ.coeff m by ring_nf; rw [Complex.I_sq]; ring]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [A]; ring
    · rcases eq_or_ne m (-1) with rfl | hmn1
      · simp [A, sub_neg_eq_add]; ring
      · simp [hm1, hmn1]; ring
  · let u : C(AddCircle (2 * π), ℂ) :=
      CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ
    let η : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ :=
      fun x' θ' ↦ Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) * u θ'
    let Eₓ : ℂ := Complex.exp (Complex.I * (⟪k, x⟫ : ℂ))
    have hu1 : u = CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) φ₁ :=
      (CircleSobolev.toContinuousMap_inclusion (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
        (by norm_num : (1 : ℝ) ≤ 3) φ).symm
    have htr : -fderiv ℝ (fun y ↦ η y (θ : AddCircle (2 * π))) x (posDrift v₀ θ) =
        Eₓ * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (transportOp 1 v₀ k φ₁) (θ : AddCircle (2 * π)) := by
      simpa only [η, hu1, Eₓ] using neg_fderiv_planeWave_posDrift_h0 v₀ k φ₁ x θ
    have hu_der : ∀ φ₀ : ℝ, HasDerivAt (fun ψ₀ : ℝ ↦ u (ψ₀ : AddCircle (2 * π)))
        (CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) φ'
          (φ₀ : AddCircle (2 * π))) φ₀ :=
      CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π) (by norm_num : (1 : ℝ) / 2 < 2)
        (by norm_num : (2 : ℝ) + 1 ≤ 3) φ
    have hd1_fn : (fun φ₀ : ℝ ↦ deriv (fun ψ₀ : ℝ ↦ η x (ψ₀ : AddCircle (2 * π))) φ₀) =
        fun φ₀ : ℝ ↦ Eₓ * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) φ'
          (φ₀ : AddCircle (2 * π)) :=
      funext fun φ₀ ↦ ((hu_der φ₀).const_mul Eₓ).deriv
    have hd1_at : deriv (fun φ₀ : ℝ ↦ η x (φ₀ : AddCircle (2 * π))) θ =
        Eₓ * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 3) φ)
          (θ : AddCircle (2 * π)) := by
      have hinc : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) φ' =
          CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 3) φ := by
        refine CircleSobolev.coeff_injective (funext fun m ↦ ?_)
        simp [φ', CircleSobolev.coeff_derivative]
      have htc := CircleSobolev.toContinuousMap_inclusion (2 * π)
        (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) ≤ 2) φ'
      rw [hinc] at htc
      rw [congrFun hd1_fn θ, htc]
    have hd2_at : deriv (fun φ₀ : ℝ ↦
        deriv (fun ψ₀ : ℝ ↦ η x (ψ₀ : AddCircle (2 * π))) φ₀) θ =
        Eₓ * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) φ''
          (θ : AddCircle (2 * π)) := by
      rw [hd1_fn]
      have hu'_der : HasDerivAt
          (fun φ₀ : ℝ ↦ CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) φ'
            (φ₀ : AddCircle (2 * π)))
          (CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) φ''
            (θ : AddCircle (2 * π))) θ :=
        CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (by norm_num : (1 : ℝ) + 1 ≤ 2) φ' θ
      exact (hu'_der.const_mul Eₓ).deriv
    have hd_four (n : ℤ) :
        HasDerivAt (fun φ₀ : ℝ ↦ fourier (T := 2 * π) n (φ₀ : AddCircle (2 * π)))
          (Complex.I * (n : ℂ) * fourier (T := 2 * π) n (θ : AddCircle (2 * π))) θ := by
      refine (hasDerivAt_fourier (2 * π) n θ).congr_deriv ?_
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    let C₁ : ℂ := Eₓ * ((π * R ^ 2 * diskBesselFactor R k /
      normalisationFactor norm R (fun _ _ ↦ uniformDensity) x 0 : ℝ) : ℂ)
    have halign_der : HasDerivAt
        (fun φ₀ : ℝ ↦ linearisedAlignmentC norm R η x (φ₀ : AddCircle (2 * π)))
        (C₁ * π * (φ.coeff 1 * fourier (T := 2 * π) 1 (θ : AddCircle (2 * π)) +
          φ.coeff (-1) * fourier (T := 2 * π) (-1) (θ : AddCircle (2 * π)))) θ := by
      have hcongr : (fun φ₀ : ℝ ↦ linearisedAlignmentC norm R η x (φ₀ : AddCircle (2 * π))) =
          fun φ₀ : ℝ ↦ C₁ *
            (-Complex.I * π * φ.coeff 1 * fourier (T := 2 * π) 1 (φ₀ : AddCircle (2 * π)) +
              Complex.I * π * φ.coeff (-1) *
                fourier (T := 2 * π) (-1) (φ₀ : AddCircle (2 * π))) := by
        ext φ₀
        rw [linearisedAlignmentC_planeWave norm hR k u x (φ₀ : AddCircle (2 * π))]
        simp only [u, CircleSobolev.fourierCoeff_toContinuousMap, C₁, Eₓ]
      rw [hcongr]
      have ht1 : HasDerivAt
          (fun φ₀ : ℝ ↦ -Complex.I * π * φ.coeff 1 *
            fourier (T := 2 * π) 1 (φ₀ : AddCircle (2 * π)))
          (π * φ.coeff 1 * fourier (T := 2 * π) 1 (θ : AddCircle (2 * π))) θ := by
        refine ((hd_four 1).const_mul (-Complex.I * π * φ.coeff 1)).congr_deriv ?_
        have hI : -Complex.I * (Complex.I * ((1 : ℤ) : ℂ)) = 1 := by simp
        calc (-Complex.I * π * φ.coeff 1) *
              (Complex.I * ((1 : ℤ) : ℂ) * fourier (T := 2 * π) 1 (θ : AddCircle (2 * π)))
            = (-Complex.I * (Complex.I * ((1 : ℤ) : ℂ))) *
                (π * φ.coeff 1 * fourier (T := 2 * π) 1 (θ : AddCircle (2 * π))) := by ring
          _ = _ := by rw [hI, one_mul]
      have ht2 : HasDerivAt
          (fun φ₀ : ℝ ↦ Complex.I * π * φ.coeff (-1) *
            fourier (T := 2 * π) (-1) (φ₀ : AddCircle (2 * π)))
          (π * φ.coeff (-1) * fourier (T := 2 * π) (-1) (θ : AddCircle (2 * π))) θ := by
        refine ((hd_four (-1)).const_mul (Complex.I * π * φ.coeff (-1))).congr_deriv ?_
        have hI : Complex.I * (Complex.I * ((-1 : ℤ) : ℂ)) = 1 := by simp
        calc (Complex.I * π * φ.coeff (-1)) *
              (Complex.I * ((-1 : ℤ) : ℂ) * fourier (T := 2 * π) (-1) (θ : AddCircle (2 * π)))
            = (Complex.I * (Complex.I * ((-1 : ℤ) : ℂ))) *
                (π * φ.coeff (-1) * fourier (T := 2 * π) (-1) (θ : AddCircle (2 * π))) := by ring
          _ = _ := by rw [hI, one_mul]
      exact ((ht1.add ht2).const_mul C₁).congr_deriv (by ring)
    have hpref_eq : (γ * uniformDensity : ℂ) * (C₁ * π) =
        Eₓ * ((A * diskBesselFactor R k : ℂ)) := by
      dsimp only [C₁, A]
      rw [normalisationFactor_uniform norm hR x 0, uniformDensity_def, linearisedPrefactor_def]
      cases norm <;> push_cast <;> field_simp [Real.pi_ne_zero, hR.ne']
    have halign_term : (γ * uniformDensity : ℂ) *
        deriv (fun φ₀ : ℝ ↦ linearisedAlignmentC norm R η x (φ₀ : AddCircle (2 * π))) θ =
        Eₓ * ((A * diskBesselFactor R k : ℂ) *
          CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) align₁
            (θ : AddCircle (2 * π))) := by
      rw [halign_der.deriv]
      have halign_eval :
          CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) align₁
            (θ : AddCircle (2 * π)) =
          φ.coeff 1 * fourier (T := 2 * π) 1 (θ : AddCircle (2 * π)) +
            φ.coeff (-1) * fourier (T := 2 * π) (-1) (θ : AddCircle (2 * π)) := by
        simp only [align₁, map_add, CircleSobolev.toContinuousMap_single, ContinuousMap.add_apply,
          ContinuousMap.mul_apply, ContinuousMap.const_apply, smul_eq_mul]
        ring
      rw [halign_eval]
      calc (γ * uniformDensity : ℂ) *
            (C₁ * π * (φ.coeff 1 * fourier (T := 2 * π) 1 (θ : AddCircle (2 * π)) +
              φ.coeff (-1) * fourier (T := 2 * π) (-1) (θ : AddCircle (2 * π))))
          = ((γ * uniformDensity : ℂ) * (C₁ * π)) *
              (φ.coeff 1 * fourier (T := 2 * π) 1 (θ : AddCircle (2 * π)) +
                φ.coeff (-1) * fourier (T := 2 * π) (-1) (θ : AddCircle (2 * π))) := by ring
        _ = _ := by rw [hpref_eq]; ring
    have hψ_eval : ψ (θ : AddCircle (2 * π)) =
        CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (transportOp 1 v₀ k φ₁) (θ : AddCircle (2 * π)) +
        (Γ : ℂ) * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) φ''
          (θ : AddCircle (2 * π)) -
        (F : ℂ) * CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
          (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 3) φ)
          (θ : AddCircle (2 * π)) +
        (A * diskBesselFactor R k : ℂ) *
          CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1) align₁
            (θ : AddCircle (2 * π)) := by
      simp only [ψ, ψ₁, map_add, map_sub, map_smul, ContinuousMap.add_apply,
        ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [htr, hd2_at, halign_term, hd1_at, hψ_eval]
    dsimp only [Eₓ]
    ring

end Papers.arxiv_2603_18185
