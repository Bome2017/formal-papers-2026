module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Venturotti, Georgios Exarchakis,
   "Notes on Fourier-Bessel wavelets", arXiv:2609.26537 (v1), https://arxiv.org/abs/2609.26537.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.Bernstein
public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.DerivativeZeros
public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.Phase
public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.PhaseBound
public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.SoninLimit
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.Fourier.HankelTransform
import PaperLib.Analysis.Fourier.BesselHankel.Kernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Spatial Fourier–Bessel Wavelets, Low-Pass Filter, and Zero-Mean Correction

Formalization of Sections 4.1–4.2 of Venturotti and Exarchakis, *"Notes on Fourier-Bessel
wavelets"* (`arXiv:2609.26537v1`):

1. **Weber's first and second exponential integrals** (`weber_first_integral`,
   `weber_second_integral`), derived from the Gaussian Hankel formula and the unitary Hankel
   heat-kernel identity.
2. **Smooth spatial Fourier–Bessel wavelets** (`spatialWavelet`): globally smooth (`C^∞`)
   Cartesian realizations on `EuclideanSpace ℝ (Fin 2)` built from
   `Real.unitDiskBesselCosMode` and `Real.unitDiskBesselSinMode` at the Neumann eigenvalues
   `Real.besselJDerivNatZero m.natAbs (k - 1)`, together with polar evaluation
   (`spatialWavelet_polar`), smoothness (`contDiff_spatialWavelet`), `L¹` integrability
   (`integrable_spatialWavelet`), and `L²` membership (`memLp_two_spatialWavelet`).
3. **Gaussian low-pass filter** (`lowPassSpatial`, `lowPassFourier`): polar formula
   (`lowPassSpatial_polar`), integrability (`integrable_lowPassSpatial`), unit spatial integral
   (`integral_lowPassSpatial`), and exact 2D Fourier transform (`fourier_lowPassSpatial_eq`).
4. **Zero-mean correction** (`zeroMeanConst`): automatic zero mean for nonzero angular orders
   `m ≠ 0` (`integral_spatialWavelet_of_ne_zero`), exact integral formula for `m = 0`
   (`integral_spatialWavelet_zero_eq`), uniqueness of `K_{0,k}`
   (`integral_spatialWavelet_zero_iff`), and universal zero-mean vanishing
   (`integral_spatialWavelet_eq_zero`).

## Main declarations

* `Papers.arxiv_2609_26537.weber_first_integral`
* `Papers.arxiv_2609_26537.weber_second_integral`
* `Papers.arxiv_2609_26537.spatialWavelet`, `Papers.arxiv_2609_26537.spatialWavelet_polar`,
  `Papers.arxiv_2609_26537.spatialWavelet_polar_of_zero_or`,
  `Papers.arxiv_2609_26537.contDiff_spatialWavelet`,
  `Papers.arxiv_2609_26537.integrable_spatialWavelet`,
  `Papers.arxiv_2609_26537.memLp_two_spatialWavelet`
* `Papers.arxiv_2609_26537.lowPassSpatial`, `Papers.arxiv_2609_26537.lowPassFourier`,
  `Papers.arxiv_2609_26537.lowPassSpatial_polar`,
  `Papers.arxiv_2609_26537.integrable_lowPassSpatial`,
  `Papers.arxiv_2609_26537.integral_lowPassSpatial`,
  `Papers.arxiv_2609_26537.fourier_lowPassSpatial_eq`
* `Papers.arxiv_2609_26537.zeroMeanConst`,
  `Papers.arxiv_2609_26537.integral_spatialWavelet_of_ne_zero`,
  `Papers.arxiv_2609_26537.integral_spatialWavelet_zero_eq`,
  `Papers.arxiv_2609_26537.integral_spatialWavelet_zero_iff`,
  `Papers.arxiv_2609_26537.integral_spatialWavelet_eq_zero`,
  `Papers.arxiv_2609_26537.exists_nonzero_zeroMean_spatialWavelet`

## Source correspondence

* `fourer-bessel-wavelets.tex` (v1):
  - `\label{eq:weber-first}`: `weber_first_integral`
  - `\label{eq:weber-second}`: `weber_second_integral`
  - `\label{def:fb-wavelet}`, `\label{eq:fb-wavelet}`: `spatialWavelet`, `spatialWavelet_polar`,
    `spatialWavelet_polar_of_zero_or`, `contDiff_spatialWavelet`, `integrable_spatialWavelet`,
    `memLp_two_spatialWavelet`
  - `\label{eq:lowpass-spatial}`, `\label{eq:lowpass-fourier}`: `lowPassSpatial`,
    `lowPassFourier`, `lowPassSpatial_polar`, `integrable_lowPassSpatial`,
    `integral_lowPassSpatial`, `fourier_lowPassSpatial_eq`
  - `\label{prop:zero-mean}`, `\label{eq:zero-mean-K}`: `zeroMeanConst`,
    `integral_spatialWavelet_of_ne_zero`, `integral_spatialWavelet_zero_eq`,
    `integral_spatialWavelet_zero_iff`, `integral_spatialWavelet_eq_zero`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal InnerProductSpace ContDiff

namespace Papers.arxiv_2609_26537

/-! ### Section 1: Weber's First and Second Exponential Integrals -/

/-- **Weber's first exponential integral**: for `0 < t` and `0 ≤ lam`,
`∫ ρ in (0, ∞), exp (-t² ρ²) J₀(lam ρ) ρ = (2 t²)⁻¹ exp (-lam² / (4 t²))`. -/
theorem weber_first_integral {t lam : ℝ} (ht : 0 < t) (hlam : 0 ≤ lam) :
    ∫ rho in Set.Ioi (0 : ℝ),
        Real.exp (-t ^ 2 * rho ^ 2) * Real.besselJ 0 (lam * rho) * rho =
      (2 * t ^ 2)⁻¹ * Real.exp (-lam ^ 2 / (4 * t ^ 2)) := by
  have h := MeasureTheory.integral_exp_neg_mul_sq_mul_hankelKernel1D
    (α := (1 : ℝ)) (a := t ^ 2) (ξ := lam) (by norm_num) (sq_pos_of_pos ht) hlam
  have hlhs :
      (∫ rho in Set.Ioi (0 : ℝ),
        Real.exp (-t ^ 2 * rho ^ 2) * MeasureTheory.hankelKernel1D 1 (rho * lam) *
          rho ^ (1 : ℝ)) =
      ∫ rho in Set.Ioi (0 : ℝ),
        Real.exp (-t ^ 2 * rho ^ 2) * Real.besselJ 0 (lam * rho) * rho := by
    refine setIntegral_congr_fun measurableSet_Ioi fun rho _ ↦ ?_
    rw [Real.rpow_one, mul_comm rho lam]
    by_cases h0 : lam * rho = 0
    · simp [MeasureTheory.hankelKernel1D_zero, h0]
    · rw [MeasureTheory.hankelKernel1D_of_ne_zero 1 h0]
      simp
  rw [hlhs, show -((1 : ℝ) + 1) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one] at h
  exact h

private lemma weber_first_integral_gaussian {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 ≤ lam) :
    ∫ rho in Set.Ioi (0 : ℝ),
        Real.exp (-rho ^ 2 / (2 * σ ^ 2)) * Real.besselJ 0 (lam * rho) * rho =
      σ ^ 2 * Real.exp (-lam ^ 2 * σ ^ 2 / 2) := by
  set t : ℝ := (Real.sqrt 2 * σ)⁻¹
  have ht : 0 < t := by positivity
  have ht2 : t ^ 2 = (2 * σ ^ 2)⁻¹ := by
    dsimp only [t]
    rw [inv_pow, mul_pow, Real.sq_sqrt zero_le_two]
  have h := weber_first_integral ht hlam
  have heq1 : ∀ rho : ℝ, -t ^ 2 * rho ^ 2 = -rho ^ 2 / (2 * σ ^ 2) := fun rho ↦ by
    rw [ht2]; ring
  have heq2 : (2 * t ^ 2)⁻¹ = σ ^ 2 := by
    rw [ht2]; field_simp [hσ.ne']
  have heq3 : -lam ^ 2 / (4 * t ^ 2) = -lam ^ 2 * σ ^ 2 / 2 := by
    rw [ht2]; field_simp [hσ.ne']; ring
  simp_rw [heq1] at h
  rwa [heq2, heq3] at h

private lemma weber_second_integral_nat (n : ℕ) {t lam₁ lam₂ : ℝ} (ht : 0 < t)
    (h1 : 0 ≤ lam₁) (h2 : 0 ≤ lam₂) :
    ∫ rho in Set.Ioi (0 : ℝ),
        Real.exp (-t ^ 2 * rho ^ 2) * Real.besselJ n (lam₁ * rho) *
          Real.besselJ n (lam₂ * rho) * rho =
      (2 * t ^ 2)⁻¹ * Real.exp (-(lam₁ ^ 2 + lam₂ ^ 2) / (4 * t ^ 2)) *
        Real.besselI n (lam₁ * lam₂ / (2 * t ^ 2)) := by
  rcases h1.eq_or_lt with rfl | h1_pos
  · cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Real.besselJ_zero_zero, mul_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_div,
        Real.besselI_zero, ↓reduceIte]
      exact weber_first_integral ht h2
    | succ k =>
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      simp [Real.besselJ_zero, Real.besselI_zero, hne]
  rcases h2.eq_or_lt with rfl | h2_pos
  · cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Real.besselJ_zero_zero, mul_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero, zero_div,
        Real.besselI_zero, ↓reduceIte]
      exact weber_first_integral ht h1_pos.le
    | succ k =>
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      simp [Real.besselJ_zero, Real.besselI_zero, hne]
  set α : ℝ := 2 * (n : ℝ) + 1
  have hα : -1 < α := by dsimp [α]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := MeasureTheory.integral_exp_neg_mul_sq_mul_hankelKernel1D_mul hα
    (sq_pos_of_pos ht) h1_pos h2_pos
  have ha1 : (α - 1) / 2 = (n : ℝ) := by dsimp [α]; ring
  have ha2 : -(α - 1) / 2 = -(n : ℝ) := by dsimp [α]; ring
  have hpow_ne : (lam₁ * lam₂) ^ (-(n : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos h1_pos h2_pos) _).ne'
  have hlhs :
      (∫ rho in Set.Ioi (0 : ℝ),
        Real.exp (-t ^ 2 * rho ^ 2) * MeasureTheory.hankelKernel1D α (lam₁ * rho) *
          MeasureTheory.hankelKernel1D α (lam₂ * rho) * rho ^ α) =
      (lam₁ * lam₂) ^ (-(n : ℝ)) *
        ∫ rho in Set.Ioi (0 : ℝ),
          Real.exp (-t ^ 2 * rho ^ 2) * Real.besselJ n (lam₁ * rho) *
            Real.besselJ n (lam₂ * rho) * rho := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun rho hrho ↦ ?_
    have hrho_pos : 0 < rho := mem_Ioi.mp hrho
    rw [MeasureTheory.hankelKernel1D_of_ne_zero α (mul_pos h1_pos hrho_pos).ne',
      MeasureTheory.hankelKernel1D_of_ne_zero α (mul_pos h2_pos hrho_pos).ne',
      ha1, ha2, Real.mul_rpow h1_pos.le hrho_pos.le, Real.mul_rpow h2_pos.le hrho_pos.le,
      Real.mul_rpow h1_pos.le h2_pos.le]
    have hrho_pow : rho ^ (-(n : ℝ)) * rho ^ (-(n : ℝ)) * rho ^ α = rho := by
      rw [← Real.rpow_add hrho_pos, ← Real.rpow_add hrho_pos,
        show -(n : ℝ) + -(n : ℝ) + α = 1 by dsimp [α]; ring, Real.rpow_one]
    calc Real.exp (-t ^ 2 * rho ^ 2) *
          (lam₁ ^ (-(n : ℝ)) * rho ^ (-(n : ℝ)) * Real.besselJ n (lam₁ * rho)) *
          (lam₂ ^ (-(n : ℝ)) * rho ^ (-(n : ℝ)) * Real.besselJ n (lam₂ * rho)) * rho ^ α
        = lam₁ ^ (-(n : ℝ)) * lam₂ ^ (-(n : ℝ)) *
            (Real.exp (-t ^ 2 * rho ^ 2) * Real.besselJ n (lam₁ * rho) *
              Real.besselJ n (lam₂ * rho) * (rho ^ (-(n : ℝ)) * rho ^ (-(n : ℝ)) * rho ^ α)) := by
          ring
      _ = _ := by rw [hrho_pow]
  rw [hlhs, MeasureTheory.besselHeatKernel1D_def, ha1, ha2] at h
  refine mul_left_cancel₀ hpow_ne (h.trans ?_)
  ring

/-- **Weber's second exponential integral**: for integer order `m : ℤ`, `0 < t`, `0 ≤ lam₁`, and
`0 ≤ lam₂`,
`∫ ρ in (0, ∞), exp (-t² ρ²) J_m(lam₁ ρ) J_m(lam₂ ρ) ρ =
  (2 t²)⁻¹ exp (-(lam₁² + lam₂²) / (4 t²)) I_m(lam₁ lam₂ / (2 t²))`. -/
theorem weber_second_integral (m : ℤ) {t lam₁ lam₂ : ℝ} (ht : 0 < t)
    (h1 : 0 ≤ lam₁) (h2 : 0 ≤ lam₂) :
    ∫ rho in Set.Ioi (0 : ℝ),
        Real.exp (-t ^ 2 * rho ^ 2) * Real.besselJ m (lam₁ * rho) *
          Real.besselJ m (lam₂ * rho) * rho =
      (2 * t ^ 2)⁻¹ * Real.exp (-(lam₁ ^ 2 + lam₂ ^ 2) / (4 * t ^ 2)) *
        Real.besselI m (lam₁ * lam₂ / (2 * t ^ 2)) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact weber_second_integral_nat n ht h1 h2
  · have hI : Real.besselI ((-(n : ℤ) : ℤ) : ℝ) (lam₁ * lam₂ / (2 * t ^ 2)) =
        Real.besselI (n : ℝ) (lam₁ * lam₂ / (2 * t ^ 2)) := by
      simpa using Real.besselI_neg_int (n : ℤ) (lam₁ * lam₂ / (2 * t ^ 2))
    rw [hI]
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have hJ (x : ℝ) : Real.besselJ ((-(n : ℤ) : ℤ) : ℝ) x =
        (-1 : ℝ) ^ n * Real.besselJ (n : ℝ) x := by
      simpa using Real.besselJ_neg_int (n : ℤ) x
    have hlhs :
        (∫ rho in Set.Ioi (0 : ℝ),
          Real.exp (-t ^ 2 * rho ^ 2) * Real.besselJ ((-(n : ℤ) : ℤ) : ℝ) (lam₁ * rho) *
            Real.besselJ ((-(n : ℤ) : ℤ) : ℝ) (lam₂ * rho) * rho) =
        ∫ rho in Set.Ioi (0 : ℝ),
          Real.exp (-t ^ 2 * rho ^ 2) * Real.besselJ (n : ℝ) (lam₁ * rho) *
            Real.besselJ (n : ℝ) (lam₂ * rho) * rho := by
      refine setIntegral_congr_fun measurableSet_Ioi fun rho _ ↦ ?_
      rw [hJ (lam₁ * rho), hJ (lam₂ * rho)]
      calc Real.exp (-t ^ 2 * rho ^ 2) * ((-1 : ℝ) ^ n * Real.besselJ (n : ℝ) (lam₁ * rho)) *
            ((-1 : ℝ) ^ n * Real.besselJ (n : ℝ) (lam₂ * rho)) * rho
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Real.exp (-t ^ 2 * rho ^ 2) *
              Real.besselJ (n : ℝ) (lam₁ * rho) * Real.besselJ (n : ℝ) (lam₂ * rho) * rho) := by
            ring
        _ = _ := by rw [hsign, one_mul]
    rw [hlhs]
    exact weber_second_integral_nat n ht h1 h2

/-! ### Section 2: Smooth Spatial Fourier–Bessel Wavelets -/

/-- Smooth spatial Fourier–Bessel wavelet `ψ_{m,k}` on `ℝ² = EuclideanSpace ℝ (Fin 2)`:
`ψ_{m,k}(ρ, φ) = N exp (-ρ² / (2 σ²)) (J_m(λ_{m,k} ρ) - K) exp (i m φ)`,
where `λ_{m,k} = Real.besselJDerivNatZero m.natAbs (k - 1)` is the `k`-th positive zero of
`J_{|m|}'`. -/
def spatialWavelet (m : ℤ) (k : ℕ) (σ : ℝ) (K : ℂ) (N : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (N : ℂ) * (Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2)) : ℝ) *
    ((if 0 ≤ m then
        (Real.unitDiskBesselCosMode m.natAbs
          (Real.besselJDerivNatZero m.natAbs (k - 1)) p : ℂ) +
          Complex.I * (Real.unitDiskBesselSinMode m.natAbs
            (Real.besselJDerivNatZero m.natAbs (k - 1)) p : ℂ)
      else
        (-1 : ℂ) ^ m.natAbs *
          ((Real.unitDiskBesselCosMode m.natAbs
            (Real.besselJDerivNatZero m.natAbs (k - 1)) p : ℂ) -
            Complex.I * (Real.unitDiskBesselSinMode m.natAbs
              (Real.besselJDerivNatZero m.natAbs (k - 1)) p : ℂ))) -
      K * (if m = 0 then 1
           else if p = 0 then 0
           else (((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) / (‖p‖ : ℂ)) ^ m))

/-- Definitional unfolding of `spatialWavelet`. -/
theorem spatialWavelet_def (m : ℤ) (k : ℕ) (σ : ℝ) (K : ℂ) (N : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spatialWavelet m k σ K N p =
      (N : ℂ) * (Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2)) : ℝ) *
        ((if 0 ≤ m then
            (Real.unitDiskBesselCosMode m.natAbs
              (Real.besselJDerivNatZero m.natAbs (k - 1)) p : ℂ) +
              Complex.I * (Real.unitDiskBesselSinMode m.natAbs
                (Real.besselJDerivNatZero m.natAbs (k - 1)) p : ℂ)
          else
            (-1 : ℂ) ^ m.natAbs *
              ((Real.unitDiskBesselCosMode m.natAbs
                (Real.besselJDerivNatZero m.natAbs (k - 1)) p : ℂ) -
                Complex.I * (Real.unitDiskBesselSinMode m.natAbs
                  (Real.besselJDerivNatZero m.natAbs (k - 1)) p : ℂ))) -
          K * (if m = 0 then 1
               else if p = 0 then 0
               else (((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) / (‖p‖ : ℂ)) ^ m)) := rfl

private def besselAngularMode (m : ℤ) (lam : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if 0 ≤ m then
    (Real.unitDiskBesselCosMode m.natAbs lam p : ℂ) +
      Complex.I * (Real.unitDiskBesselSinMode m.natAbs lam p : ℂ)
  else
    (-1 : ℂ) ^ m.natAbs *
      ((Real.unitDiskBesselCosMode m.natAbs lam p : ℂ) -
        Complex.I * (Real.unitDiskBesselSinMode m.natAbs lam p : ℂ))

private def angularPhase (m : ℤ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if m = 0 then 1
  else if p = 0 then 0
  else (((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) / (‖p‖ : ℂ)) ^ m

private lemma spatialWavelet_eq_helpers (m : ℤ) (k : ℕ) (σ : ℝ) (K : ℂ) (N : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spatialWavelet m k σ K N p =
      (N : ℂ) * (Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2)) : ℝ) *
        (besselAngularMode m (Real.besselJDerivNatZero m.natAbs (k - 1)) p -
          K * angularPhase m p) := rfl

private lemma norm_polar_pair (ρ φ : ℝ) :
    ‖(WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ] : EuclideanSpace ℝ (Fin 2))‖ = |ρ| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  change Real.sqrt ((ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2) = |ρ|
  rw [show (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 =
      ρ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one,
    Real.sqrt_sq_eq_abs]

private lemma besselAngularMode_polar (m : ℤ) (lam ρ φ : ℝ) :
    besselAngularMode m lam (WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ]) =
      (Real.besselJ m (lam * ρ) : ℂ) * Complex.exp (Complex.I * m * φ) := by
  by_cases hm : 0 ≤ m
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simp only [besselAngularMode, Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast,
      Real.unitDiskBesselCosMode_polar, Real.unitDiskBesselSinMode_polar, Int.cast_natCast]
    rw [show Complex.I * (n : ℂ) * (φ : ℂ) = (((n : ℝ) * φ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    push_cast; ring
  · have hlt : m < 0 := not_le.mp hm
    lift -m to ℕ using (by omega) with n hn
    have hm_eq : m = -(n : ℤ) := by omega
    subst hm_eq
    have hnot : ¬ (0 ≤ -(n : ℤ)) := by omega
    simp only [besselAngularMode, hnot, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast,
      Real.unitDiskBesselCosMode_polar, Real.unitDiskBesselSinMode_polar]
    have hJ : Real.besselJ (-(n : ℝ)) (lam * ρ) =
        (-1 : ℝ) ^ n * Real.besselJ (n : ℝ) (lam * ρ) := by
      simpa using Real.besselJ_neg_int (n : ℤ) (lam * ρ)
    have hexp : Complex.exp (Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (φ : ℂ)) =
        (Real.cos (n * φ) : ℂ) - Complex.I * (Real.sin (n * φ) : ℂ) := by
      rw [show Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (φ : ℂ) =
          ((-(n : ℝ) * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        neg_mul, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hexp, Int.cast_neg, Int.cast_natCast, hJ]
    push_cast; ring

private lemma angularPhase_polar (m : ℤ) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    angularPhase m (WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ]) =
      Complex.exp (Complex.I * m * φ) := by
  by_cases hm : m = 0
  · subst hm; simp [angularPhase]
  · set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ]
    have hp_norm : ‖p‖ = ρ := (norm_polar_pair ρ φ).trans (abs_of_pos hρ)
    have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hp_norm; exact hρ.ne' hp_norm.symm
    simp only [angularPhase, hm, ↓reduceIte, hp_ne, hp_norm]
    have hp0 : p 0 = ρ * Real.cos φ := rfl
    have hp1 : p 1 = ρ * Real.sin φ := rfl
    have hdiv : ((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) / (ρ : ℂ) =
        Complex.exp (Complex.I * (φ : ℂ)) := by
      rw [hp0, hp1, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
      have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
      push_cast; field_simp [hρc]
    rw [hdiv, ← Complex.exp_int_mul]
    congr 1; ring

private lemma exists_polar_coords (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ φ : ℝ, p = WithLp.toLp 2 ![‖p‖ * Real.cos φ, ‖p‖ * Real.sin φ] := by
  by_cases hp : p = 0
  · refine ⟨0, ?_⟩
    subst hp
    ext i; fin_cases i <;> simp
  · let z : ℂ := ⟨p 0, p 1⟩
    have hnorm : ‖z‖ = ‖p‖ := by
      rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [z, sq]
    have hz : (‖p‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
      rw [← hnorm]; exact Complex.norm_mul_exp_arg_mul_I z
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.im_ofReal_mul, Complex.add_im, Complex.mul_I_im] at hre him
    refine ⟨z.arg, ?_⟩
    ext i; fin_cases i
    · simpa [z] using hre.symm
    · simpa [z] using him.symm

private lemma norm_besselAngularMode_le (m : ℤ) (lam : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖besselAngularMode m lam p‖ ≤ 1 := by
  obtain ⟨φ, hp_eq⟩ := exists_polar_coords p
  conv_lhs => rw [hp_eq]
  rw [besselAngularMode_polar, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show Complex.I * (m : ℂ) * (φ : ℂ) = (((m : ℝ) * φ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact Real.abs_besselJ_int_le_one m _

private lemma norm_angularPhase_le (m : ℤ) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖angularPhase m p‖ ≤ 1 := by
  by_cases hm : m = 0
  · subst hm; simp [angularPhase]
  · by_cases hp : p = 0
    · simp [angularPhase, hm, hp]
    · obtain ⟨φ, hp_eq⟩ := exists_polar_coords p
      have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
      conv_lhs => rw [hp_eq]
      rw [angularPhase_polar m hpos φ,
        show Complex.I * (m : ℂ) * (φ : ℂ) = (((m : ℝ) * φ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]

/-- Value of `spatialWavelet` at the origin `0 : EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem spatialWavelet_zero_point (m : ℤ) (k : ℕ) (σ : ℝ) (K : ℂ) (N : ℝ) :
    spatialWavelet m k σ K N 0 = if m = 0 then (N : ℂ) * (1 - K) else 0 := by
  rw [spatialWavelet_def]
  by_cases hm : m = 0
  · subst hm; simp
  · have hnat : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
    simp only [hm, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, mul_one,
      Real.unitDiskBesselCosMode_zero_point, hnat, Real.unitDiskBesselSinMode_zero_point, mul_zero]
    split_ifs <;> simp

/-- Polar evaluation of `spatialWavelet` at `(ρ cos φ, ρ sin φ)` for `0 < ρ`. -/
theorem spatialWavelet_polar (m : ℤ) (k : ℕ) (σ : ℝ) (K : ℂ) (N : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    spatialWavelet m k σ K N (WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ]) =
      (N : ℂ) * (Real.exp (-ρ ^ 2 / (2 * σ ^ 2)) : ℝ) *
        ((Real.besselJ m (Real.besselJDerivNatZero m.natAbs (k - 1) * ρ) : ℂ) - K) *
        Complex.exp (Complex.I * m * φ) := by
  set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ]
  have hp_norm : ‖p‖ = ρ := (norm_polar_pair ρ φ).trans (abs_of_pos hρ)
  rw [spatialWavelet_eq_helpers, hp_norm, besselAngularMode_polar, angularPhase_polar m hρ φ]
  ring

/-- Polar evaluation of `spatialWavelet` for all `0 ≤ ρ` when `m = 0` or `K = 0`. -/
theorem spatialWavelet_polar_of_zero_or {m : ℤ} {K : ℂ} (hmK : m = 0 ∨ K = 0)
    (k : ℕ) (σ : ℝ) (N : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) :
    spatialWavelet m k σ K N (WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ]) =
      (N : ℂ) * (Real.exp (-ρ ^ 2 / (2 * σ ^ 2)) : ℝ) *
        ((Real.besselJ m (Real.besselJDerivNatZero m.natAbs (k - 1) * ρ) : ℂ) - K) *
        Complex.exp (Complex.I * m * φ) := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · have hp0 : (WithLp.toLp 2 ![(0 : ℝ) * Real.cos φ, 0 * Real.sin φ] :
        EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i; fin_cases i <;> simp
    rw [hp0, spatialWavelet_zero_point]
    rcases hmK with rfl | rfl
    · simp
    · by_cases hm : m = 0
      · subst hm; simp
      · have hm_real : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
        simp [hm, Real.besselJ_zero, hm_real]
  · exact spatialWavelet_polar m k σ K N hρ_pos φ

/-- Global `C^∞` smoothness of `spatialWavelet m k σ K N` on `EuclideanSpace ℝ (Fin 2)` whenever
`m = 0` or `K = 0`. -/
@[fun_prop]
theorem contDiff_spatialWavelet {m : ℤ} {K : ℂ} (hmK : m = 0 ∨ K = 0)
    (k : ℕ) (σ N : ℝ) : ContDiff ℝ ∞ (spatialWavelet m k σ K N) := by
  set lam : ℝ := Real.besselJDerivNatZero m.natAbs (k - 1)
  have hfun : spatialWavelet m k σ K N = fun p : EuclideanSpace ℝ (Fin 2) ↦
      (N : ℂ) * (Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2)) : ℝ) *
        (besselAngularMode m lam p - K * angularPhase m p) :=
    funext (spatialWavelet_eq_helpers m k σ K N)
  rw [hfun]
  have hgauss : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (N : ℂ) * (Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2)) : ℝ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (((contDiff_norm_sq ℝ).neg.div_const (2 * σ ^ 2)).exp))
  have hcos : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (Real.unitDiskBesselCosMode m.natAbs lam p : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_unitDiskBesselCosMode m.natAbs lam)
  have hsin : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (Real.unitDiskBesselSinMode m.natAbs lam p : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_unitDiskBesselSinMode m.natAbs lam)
  have hmode : ContDiff ℝ ∞ (fun p ↦ besselAngularMode m lam p) := by
    by_cases hm : 0 ≤ m
    · simp only [besselAngularMode, hm, ↓reduceIte]
      exact hcos.add (contDiff_const.mul hsin)
    · simp only [besselAngularMode, hm, ↓reduceIte]
      exact contDiff_const.mul (hcos.sub (contDiff_const.mul hsin))
  have hcorr : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ K * angularPhase m p) := by
    rcases hmK with rfl | rfl
    · simp only [angularPhase, ↓reduceIte]
      exact contDiff_const
    · simp only [zero_mul]
      exact contDiff_const
  exact hgauss.mul (hmode.sub hcorr)

/-- Measurability of `spatialWavelet m k σ K N` on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
theorem measurable_spatialWavelet (m : ℤ) (k : ℕ) (σ : ℝ) (K : ℂ) (N : ℝ) :
    Measurable (spatialWavelet m k σ K N) := by
  set lam : ℝ := Real.besselJDerivNatZero m.natAbs (k - 1)
  have hfun : spatialWavelet m k σ K N = fun p : EuclideanSpace ℝ (Fin 2) ↦
      (N : ℂ) * (Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2)) : ℝ) *
        (besselAngularMode m lam p - K * angularPhase m p) :=
    funext (spatialWavelet_eq_helpers m k σ K N)
  rw [hfun]
  have hgauss : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (N : ℂ) * (Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2)) : ℝ)) := by fun_prop
  have hcos : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (Real.unitDiskBesselCosMode m.natAbs lam p : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.contDiff_unitDiskBesselCosMode m.natAbs lam).continuous.measurable
  have hsin : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦
      (Real.unitDiskBesselSinMode m.natAbs lam p : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.contDiff_unitDiskBesselSinMode m.natAbs lam).continuous.measurable
  have hmode : Measurable (fun p ↦ besselAngularMode m lam p) := by
    by_cases hm : 0 ≤ m
    · simp only [besselAngularMode, hm, ↓reduceIte]
      exact hcos.add (measurable_const.mul hsin)
    · simp only [besselAngularMode, hm, ↓reduceIte]
      exact measurable_const.mul (hcos.sub (measurable_const.mul hsin))
  have hphase : Measurable (fun p ↦ angularPhase m p) := by
    by_cases hm : m = 0
    · simp only [angularPhase, hm, ↓reduceIte]; exact measurable_const
    · simp only [angularPhase, hm, ↓reduceIte]
      refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
      rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
      · simpa only [zpow_natCast] using (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦
          (((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) / (‖p‖ : ℂ)) ^ n)
      · simpa only [zpow_neg, zpow_natCast] using
          (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin 2) ↦
            ((((p 0 : ℂ) + Complex.I * (p 1 : ℂ)) / (‖p‖ : ℂ)) ^ n)⁻¹)
  exact hgauss.mul (hmode.sub (measurable_const.mul hphase))

/-- Pointwise Gaussian envelope bound on `‖spatialWavelet m k σ K N p‖`. -/
theorem norm_spatialWavelet_le (m : ℤ) (k : ℕ) (σ : ℝ) (K : ℂ) (N : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ‖spatialWavelet m k σ K N p‖ ≤
      |N| * (1 + ‖K‖) * Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2)) := by
  set lam : ℝ := Real.besselJDerivNatZero m.natAbs (k - 1)
  rw [spatialWavelet_eq_helpers, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsub : ‖besselAngularMode m lam p - K * angularPhase m p‖ ≤ 1 + ‖K‖ := by
    calc ‖besselAngularMode m lam p - K * angularPhase m p‖
        ≤ ‖besselAngularMode m lam p‖ + ‖K * angularPhase m p‖ := norm_sub_le _ _
      _ ≤ 1 + ‖K‖ * 1 := by
          rw [norm_mul]
          exact add_le_add (norm_besselAngularMode_le m lam p)
            (mul_le_mul_of_nonneg_left (norm_angularPhase_le m p) (norm_nonneg K))
      _ = 1 + ‖K‖ := by ring
  calc |N| * Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2)) *
        ‖besselAngularMode m lam p - K * angularPhase m p‖
      ≤ |N| * Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2)) * (1 + ‖K‖) :=
        mul_le_mul_of_nonneg_left hsub (mul_nonneg (abs_nonneg N) (Real.exp_pos _).le)
    _ = |N| * (1 + ‖K‖) * Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2)) := by ring

private lemma integrable_gaussian_envelope {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2))) volume := by
  have hb : 0 < (((2 * σ ^ 2)⁻¹ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have hc := Complex.reCLM.integrable_comp
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : EuclideanSpace ℝ (Fin 2)))
  refine hc.congr (ae_of_all _ fun p ↦ ?_)
  simp only [Complex.reCLM_apply, zero_mul, add_zero]
  rw [show -(((2 * σ ^ 2)⁻¹ : ℝ) : ℂ) * (‖p‖ : ℂ) ^ 2 =
      ((-‖p‖ ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    Complex.ofReal_re]

/-- For `0 < σ`, `spatialWavelet m k σ K N` is integrable (`L¹`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_spatialWavelet (m : ℤ) (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (K : ℂ) (N : ℝ) :
    Integrable (spatialWavelet m k σ K N) volume := by
  refine Integrable.mono' ((integrable_gaussian_envelope hσ).const_mul (|N| * (1 + ‖K‖)))
    (measurable_spatialWavelet m k σ K N).aestronglyMeasurable
    (ae_of_all _ fun p ↦ norm_spatialWavelet_le m k σ K N p)

/-- For `0 < σ`, `spatialWavelet m k σ K N` belongs to `L²` (`MemLp _ 2 volume`) on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem memLp_two_spatialWavelet (m : ℤ) (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (K : ℂ) (N : ℝ) :
    MemLp (spatialWavelet m k σ K N) 2 volume := by
  have hmeas : AEStronglyMeasurable (spatialWavelet m k σ K N) volume :=
    (measurable_spatialWavelet m k σ K N).aestronglyMeasurable
  rw [← memLp_norm_rpow_iff hmeas two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top, memLp_one_iff_integrable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  set C : ℝ := (|N| * (1 + ‖K‖)) ^ 2
  have hσ' : 0 < σ / Real.sqrt 2 := by positivity
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
      C * Real.exp (-‖p‖ ^ 2 / (2 * (σ / Real.sqrt 2) ^ 2))) volume :=
    (integrable_gaussian_envelope hσ').const_mul C
  refine Integrable.mono' hdom (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_spatialWavelet_le m k σ K N p) 2
  have hexp : Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2)) ^ 2 =
      Real.exp (-‖p‖ ^ 2 / (2 * (σ / Real.sqrt 2) ^ 2)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [div_pow, Real.sq_sqrt zero_le_two]
    field_simp [hσ.ne']
    ring
  rw [mul_pow, hexp] at h1
  exact h1

/-! ### Section 3: Gaussian Low-Pass Filter -/

/-- Gaussian low-pass filter `φ(p) = (2π σ²)⁻¹ exp (-‖p‖² / (2 σ²))` on
`EuclideanSpace ℝ (Fin 2)`. -/
def lowPassSpatial (σ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * π * σ ^ 2)⁻¹ * Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `lowPassSpatial`. -/
theorem lowPassSpatial_def (σ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    lowPassSpatial σ p = (2 * π * σ ^ 2)⁻¹ * Real.exp (-‖p‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Frequency-domain representation `φ̂(q) = exp (-σ² q² / 2)` of the Gaussian low-pass
filter. -/
def lowPassFourier (σ q : ℝ) : ℝ :=
  Real.exp (-σ ^ 2 * q ^ 2 / 2)

/-- Definitional unfolding of `lowPassFourier`. -/
theorem lowPassFourier_def (σ q : ℝ) :
    lowPassFourier σ q = Real.exp (-σ ^ 2 * q ^ 2 / 2) := rfl

/-- Smoothness (`C^∞`) of `lowPassSpatial σ` on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
theorem contDiff_lowPassSpatial (σ : ℝ) : ContDiff ℝ ∞ (lowPassSpatial σ) :=
  contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const (2 * σ ^ 2)).exp)

/-- Smoothness (`C^∞`) of `lowPassFourier σ` on `ℝ`. -/
@[fun_prop]
theorem contDiff_lowPassFourier (σ : ℝ) : ContDiff ℝ ∞ (lowPassFourier σ) :=
  ((contDiff_const.mul (contDiff_id.pow 2)).div_const 2).exp

/-- Polar evaluation of `lowPassSpatial`. -/
theorem lowPassSpatial_polar (σ ρ φ : ℝ) :
    lowPassSpatial σ (WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ]) =
      (2 * π * σ ^ 2)⁻¹ * Real.exp (-ρ ^ 2 / (2 * σ ^ 2)) := by
  rw [lowPassSpatial, norm_polar_pair ρ φ, sq_abs]

/-- For `0 < σ`, `lowPassSpatial σ` is integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_lowPassSpatial {σ : ℝ} (hσ : 0 < σ) :
    Integrable (lowPassSpatial σ) volume :=
  (integrable_gaussian_envelope hσ).const_mul _

/-- Unit spatial integral `∫ x, lowPassSpatial σ x = 1` for `0 < σ`. -/
theorem integral_lowPassSpatial {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), lowPassSpatial σ x = 1 := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have hg := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin 2)) hb
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2 = 1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hrew : (fun x : EuclideanSpace ℝ (Fin 2) ↦ lowPassSpatial σ x) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (2 * π * σ ^ 2)⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * ‖x‖ ^ 2) := by
    ext x; rw [lowPassSpatial]; ring_nf
  rw [hrew, integral_const_mul, hg, hfin, Real.rpow_one]
  have hne : 2 * π * σ ^ 2 ≠ 0 := by positivity
  field_simp [hne]

/-- Two-dimensional Fourier transform of the Gaussian low-pass filter: for `0 < σ` and
`ξ : EuclideanSpace ℝ (Fin 2)`,
`∫ x, (lowPassSpatial σ x : ℂ) * exp (-i ⟪ξ, x⟫_ℝ) = lowPassFourier σ ‖ξ‖`. -/
theorem fourier_lowPassSpatial_eq {σ : ℝ} (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        (lowPassSpatial σ x : ℂ) * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) =
      lowPassFourier σ ‖ξ‖ := by
  have hb : 0 < (((2 * σ ^ 2)⁻¹ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have hg := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb (-Complex.I) ξ
  have hrew :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (lowPassSpatial σ x : ℂ) * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (((2 * π * σ ^ 2)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(((2 * σ ^ 2)⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 +
            (-Complex.I) * (⟪ξ, x⟫_ℝ : ℂ)) := by
    ext x
    rw [lowPassSpatial, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hrew, integral_const_mul, hg]
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℂ) / 2 = 1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hne : (2 * (π : ℂ) * (σ : ℂ) ^ 2) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (pow_ne_zero 2 hσc)
  have hpref : (((2 * π * σ ^ 2)⁻¹ : ℝ) : ℂ) *
      ((π : ℂ) / (((2 * σ ^ 2)⁻¹ : ℝ) : ℂ)) ^
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℂ) / 2) = 1 := by
    rw [hfin, Complex.cpow_one]
    push_cast
    field_simp [hne, hσc]
  have hexp : (-Complex.I) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * (((2 * σ ^ 2)⁻¹ : ℝ) : ℂ)) =
      ((-σ ^ 2 * ‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) := by
    rw [neg_sq, Complex.I_sq]
    push_cast
    field_simp [hσ.ne']
    ring
  rw [← mul_assoc, hpref, one_mul, hexp, ← Complex.ofReal_exp, lowPassFourier]

/-! ### Section 4: Zero-Mean Correction -/

/-- Zero-mean correction constant `K_{m,k}`: `exp (-λ_{0,k}² σ² / 2)` for `m = 0` and `0` for
`m ≠ 0`, where `λ_{0,k} = Real.besselJDerivNatZero 0 (k - 1)`. -/
def zeroMeanConst (m : ℤ) (k : ℕ) (σ : ℝ) : ℝ :=
  if m = 0 then Real.exp (-Real.besselJDerivNatZero 0 (k - 1) ^ 2 * σ ^ 2 / 2) else 0

/-- Definitional unfolding of `zeroMeanConst`. -/
theorem zeroMeanConst_def (m : ℤ) (k : ℕ) (σ : ℝ) :
    zeroMeanConst m k σ =
      if m = 0 then Real.exp (-Real.besselJDerivNatZero 0 (k - 1) ^ 2 * σ ^ 2 / 2) else 0 :=
  rfl

/-- Value of `zeroMeanConst` at `m = 0`. -/
@[simp, grind =]
theorem zeroMeanConst_zero (k : ℕ) (σ : ℝ) :
    zeroMeanConst 0 k σ = Real.exp (-Real.besselJDerivNatZero 0 (k - 1) ^ 2 * σ ^ 2 / 2) := by
  simp [zeroMeanConst]

/-- Vanishing of `zeroMeanConst` for `m ≠ 0`. -/
@[simp, grind =]
theorem zeroMeanConst_of_ne_zero {m : ℤ} (hm : m ≠ 0) (k : ℕ) (σ : ℝ) :
    zeroMeanConst m k σ = 0 := by
  simp [zeroMeanConst, hm]

private lemma integral_eq_fourierPhys2D_zero (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f x = MeasureTheory.fourierPhys2D f 0 := by
  rw [MeasureTheory.fourierPhys2D_def]
  congr 1 with y
  simp

/-- Automatic zero-mean property for nonzero angular orders `m ≠ 0`:
`∫ x, spatialWavelet m k σ K N x = 0` for `0 < σ`. -/
theorem integral_spatialWavelet_of_ne_zero {m : ℤ} (hm : m ≠ 0) (k : ℕ)
    {σ : ℝ} (hσ : 0 < σ) (K : ℂ) (N : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), spatialWavelet m k σ K N x = 0 := by
  set lam : ℝ := Real.besselJDerivNatZero m.natAbs (k - 1)
  set g : ℝ → ℂ := fun r ↦
    (N : ℂ) * (Real.exp (-r ^ 2 / (2 * σ ^ 2)) : ℝ) * ((Real.besselJ m (lam * r) : ℂ) - K)
  have hW : ∀ r > 0, ∀ φ,
      spatialWavelet m k σ K N (MeasureTheory.polarVec2D r φ) =
        g r * Complex.exp (Complex.I * m * φ) := fun r hr φ ↦ by
    rw [MeasureTheory.polarVec2D_def]
    exact spatialWavelet_polar m k σ K N hr φ
  rw [integral_eq_fourierPhys2D_zero, ← MeasureTheory.polarVec2D_zero 0,
    MeasureTheory.fourierPhys2D_angularMode hW (integrable_spatialWavelet m k hσ K N) 0 0,
    MeasureTheory.hankelTransform_zero_arg_of_ne_zero hm]
  simp

private lemma integrableOn_exp_neg_div_mul_radius {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-r ^ 2 / (2 * σ ^ 2)) * r) (Set.Ioi 0) volume := by
  have ha : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have h := _root_.integrableOn_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 1)
  refine h.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_one]
  ring_nf

private lemma integral_exp_neg_div_mul_radius {σ : ℝ} (hσ : 0 < σ) :
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / (2 * σ ^ 2)) * r = σ ^ 2 := by
  have ha : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have h := MeasureTheory.integral_rpow_mul_exp_neg_mul_sq_Ioi
    (γ := 1) (a := (2 * σ ^ 2)⁻¹) (by norm_num) ha
  have hlhs :
      (∫ r in Set.Ioi (0 : ℝ), r ^ (1 : ℝ) * Real.exp (-(2 * σ ^ 2)⁻¹ * r ^ 2)) =
      ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / (2 * σ ^ 2)) * r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [Real.rpow_one]
    ring_nf
  rw [hlhs, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
    show -((1 : ℝ) + 1) / 2 = (-1 : ℝ) by norm_num, Real.Gamma_one, mul_one,
    Real.rpow_neg_one] at h
  rw [h]
  field_simp [hσ.ne']

/-- Exact spatial integral of the zeroth-order wavelet `spatialWavelet 0 k σ K N` for `0 < σ`. -/
theorem integral_spatialWavelet_zero_eq (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (K : ℂ) (N : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), spatialWavelet 0 k σ K N x =
      2 * π * (N : ℂ) * (σ : ℂ) ^ 2 * ((zeroMeanConst 0 k σ : ℂ) - K) := by
  set lam : ℝ := Real.besselJDerivNatZero 0 (k - 1)
  have hlam : 0 ≤ lam := (Real.besselJDerivNatZero_pos 0 (k - 1)).le
  set g : ℝ → ℂ := fun r ↦
    (N : ℂ) * (Real.exp (-r ^ 2 / (2 * σ ^ 2)) : ℝ) *
      ((Real.besselJ (0 : ℤ) (lam * r) : ℂ) - K)
  have hW : ∀ r > 0, ∀ φ,
      spatialWavelet 0 k σ K N (MeasureTheory.polarVec2D r φ) =
        g r * Complex.exp (Complex.I * (0 : ℤ) * φ) := fun r hr φ ↦ by
    rw [MeasureTheory.polarVec2D_def]
    exact spatialWavelet_polar 0 k σ K N hr φ
  have hfour := MeasureTheory.fourierPhys2D_angularMode hW
    (integrable_spatialWavelet 0 k hσ K N) 0 0
  rw [MeasureTheory.polarVec2D_zero, ← integral_eq_fourierPhys2D_zero,
    MeasureTheory.hankelTransform_zero_zero] at hfour
  simp only [Int.cast_zero, zpow_zero, mul_one, mul_zero, Complex.ofReal_zero,
    Complex.exp_zero] at hfour
  set f₁ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / (2 * σ ^ 2)) * Real.besselJ 0 (lam * r) * r
  set f₂ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2 / (2 * σ ^ 2)) * r
  have hf₂_int : IntegrableOn f₂ (Set.Ioi 0) volume := integrableOn_exp_neg_div_mul_radius hσ
  have hexp_cont : Continuous (fun r : ℝ ↦ Real.exp (-r ^ 2 / (2 * σ ^ 2))) := by fun_prop
  have hJ_cont : Continuous (fun r : ℝ ↦ Real.besselJ 0 (lam * r)) := by
    rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num]
    exact (Real.continuous_besselJ_int 0).comp (continuous_const.mul continuous_id)
  have hf₁_cont : Continuous f₁ := (hexp_cont.mul hJ_cont).mul continuous_id
  have hf₁_int : IntegrableOn f₁ (Set.Ioi 0) volume := by
    refine Integrable.mono' hf₂_int hf₁_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    dsimp only [f₁, f₂]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hr0,
      mul_right_comm]
    have hJ_le : |Real.besselJ 0 (lam * r)| ≤ 1 := by
      simpa using Real.abs_besselJ_int_le_one 0 (lam * r)
    exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le hr0.le) hJ_le
  have hf₁_c : IntegrableOn (fun r : ℝ ↦ (f₁ r : ℂ)) (Set.Ioi 0) volume :=
    Complex.ofRealCLM.integrable_comp hf₁_int
  have hf₂_c : IntegrableOn (fun r : ℝ ↦ K * (f₂ r : ℂ)) (Set.Ioi 0) volume :=
    (Complex.ofRealCLM.integrable_comp hf₂_int).const_mul K
  have hsplit :
      (∫ r in Set.Ioi (0 : ℝ), g r * (r : ℂ)) =
      (N : ℂ) * (((∫ r in Set.Ioi (0 : ℝ), f₁ r : ℝ) : ℂ) -
        K * ((∫ r in Set.Ioi (0 : ℝ), f₂ r : ℝ) : ℂ)) := by
    have hfun : (fun r : ℝ ↦ g r * (r : ℂ)) =
        fun r : ℝ ↦ (N : ℂ) * ((f₁ r : ℂ) - K * (f₂ r : ℂ)) := by
      ext r
      dsimp only [g, f₁, f₂]
      simp only [Int.cast_zero]
      push_cast; ring
    have h1 : (∫ r in Set.Ioi (0 : ℝ), (f₁ r : ℂ)) =
        ((∫ r in Set.Ioi (0 : ℝ), f₁ r : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hf₁_int
    have h2 : (∫ r in Set.Ioi (0 : ℝ), (f₂ r : ℂ)) =
        ((∫ r in Set.Ioi (0 : ℝ), f₂ r : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hf₂_int
    rw [hfun, integral_const_mul, integral_sub hf₁_c hf₂_c, integral_const_mul, h1, h2]
  have hf₁_val : ∫ r in Set.Ioi (0 : ℝ), f₁ r = σ ^ 2 * zeroMeanConst 0 k σ := by
    dsimp only [f₁]
    rw [weber_first_integral_gaussian hσ hlam, zeroMeanConst_zero]
  have hf₂_val : ∫ r in Set.Ioi (0 : ℝ), f₂ r = σ ^ 2 :=
    integral_exp_neg_div_mul_radius hσ
  rw [hfour, hsplit, hf₁_val, hf₂_val]
  push_cast
  ring

/-- Uniqueness of the zero-mean correction constant for `m = 0` (when `0 < σ` and `N ≠ 0`):
`∫ x, spatialWavelet 0 k σ K N x = 0 ↔ K = (zeroMeanConst 0 k σ : ℂ)`. -/
theorem integral_spatialWavelet_zero_iff (k : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (K : ℂ) {N : ℝ} (hN : N ≠ 0) :
    ∫ x : EuclideanSpace ℝ (Fin 2), spatialWavelet 0 k σ K N x = 0 ↔
      K = (zeroMeanConst 0 k σ : ℂ) := by
  rw [integral_spatialWavelet_zero_eq k hσ K N]
  have hpref : (2 * (π : ℂ) * (N : ℂ) * (σ : ℂ) ^ 2) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Complex.ofReal_ne_zero.mpr hN))
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hσ.ne'))
  rw [mul_eq_zero, or_iff_right hpref, sub_eq_zero, eq_comm]

/-- Zero-mean condition for all angular orders `m : ℤ`: when `K = zeroMeanConst m k σ` and
`0 < σ`, `∫ x, spatialWavelet m k σ (zeroMeanConst m k σ) N x = 0`. -/
theorem integral_spatialWavelet_eq_zero (m : ℤ) (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (N : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), spatialWavelet m k σ (zeroMeanConst m k σ) N x = 0 := by
  by_cases hm : m = 0
  · subst hm
    rw [integral_spatialWavelet_zero_eq k hσ (zeroMeanConst 0 k σ) N, sub_self, mul_zero]
  · exact integral_spatialWavelet_of_ne_zero hm k hσ (zeroMeanConst m k σ) N

/-- Non-vacuity witness: for `m = 0, k = 1, σ = 1, N = 1`, the zero-mean corrected wavelet
`spatialWavelet 0 1 1 (zeroMeanConst 0 1 1) 1` is `C^∞`-smooth, `L¹`, `L²`, zero-mean, and
nonvanishing at the origin. -/
theorem exists_nonzero_zeroMean_spatialWavelet :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → ℂ,
      ContDiff ℝ ∞ ψ ∧ Integrable ψ volume ∧ MemLp ψ 2 volume ∧
        (∫ x, ψ x = 0) ∧ ψ 0 ≠ 0 := by
  refine ⟨spatialWavelet 0 1 1 (zeroMeanConst 0 1 1) 1,
    contDiff_spatialWavelet (Or.inl rfl) 1 1 1,
    integrable_spatialWavelet 0 1 zero_lt_one (zeroMeanConst 0 1 1) 1,
    memLp_two_spatialWavelet 0 1 zero_lt_one (zeroMeanConst 0 1 1) 1,
    integral_spatialWavelet_eq_zero 0 1 zero_lt_one 1, ?_⟩
  rw [spatialWavelet_zero_point]
  simp only [↓reduceIte, Complex.ofReal_one, one_mul, zeroMeanConst_zero, one_pow,
    mul_one, ne_eq, sub_eq_zero]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.one_re, Complex.ofReal_re] at hre
  have hpos : 0 < Real.besselJDerivNatZero 0 0 ^ 2 / 2 := by
    have := Real.besselJDerivNatZero_pos 0 0
    positivity
  linarith [Real.exp_lt_one_iff.mpr (by linarith : -(Real.besselJDerivNatZero 0 0 ^ 2) / 2 < 0)]

end Papers.arxiv_2609_26537

end
