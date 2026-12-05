module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BourgainSpace.PeriodicSobolev
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Periodic Sobolev Spaces, Bessel Operators, Space-Time Norms, and Stability Definitions

Foundational definitions and analytic APIs for the damped Benjamin–Bona–Mahony equation on the
unit torus $\mathbb{T} = \mathbb{R}/\mathbb{Z}$, built directly on the canonical shared carriers
`MeasureTheory.PeriodicSobolev` and `TauCeti.CircleSobolev` under standard Lean axioms.

## Main declarations

* `bbmScale`, `besselWeight`, `HPer`, `hPer_norm_sq_eq_tsum`, `hPer_inner_eq_tsum`,
  `hPer_norm_sq_split`, `evalPeriodic_bbmScale_apply`, `hPer_equivCircleSobolev`.
* `hPerZeroSubmodule`, `HPerZero`, `isClosed_hPerZeroSubmodule`, `HPerZero.IsReal`,
  `HPerZero.inclusion`, `HPerZero.deriv`, `hPerZero_norm_sq_split`, `poincare_l2_hPerZero`,
  `poincare_hPerZero`.
* `besselPow`, `invHelmholtz`, `invHelmholtzZero`, `invHelmholtz_deriv`,
  `invHelmholtzDerivToZero`.
* `supNormIcc`, `l2NormIcc`, `yNorm`, `YSpace` (`NormedAddCommGroup`, `NormedSpace`,
  `CompleteSpace`).
* `IsLocallyStable`, `IsGloballyStable`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology
open scoped Pointwise

/-! ### Unit-period scale, Bessel weights, and `HPer ℓ` -/

section ScaleAndHPer

/-- Scale parameter $L = (2\pi)^{-1}$ identifying $\mathbb{R}/(2\pi L\mathbb{Z})$ with
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$. -/
def bbmScale : ℝ := (2 * Real.pi)⁻¹

theorem bbmScale_def : bbmScale = (2 * Real.pi)⁻¹ := by rfl
theorem bbmScale_pos : 0 < bbmScale := by rw [bbmScale_def]; positivity
theorem bbmScale_nonneg : 0 ≤ bbmScale := bbmScale_pos.le

@[simp, grind =] theorem two_pi_mul_bbmScale : 2 * Real.pi * bbmScale = 1 := by
  rw [bbmScale_def, mul_inv_cancel₀ (by positivity)]
@[simp, grind =] theorem posScale_bbmScale : posScale bbmScale = bbmScale :=
  posScale_of_pos bbmScale_pos
@[simp, grind =] theorem scaledFreq_bbmScale (k : ℤ) :
    scaledFreq bbmScale k = 2 * Real.pi * (k : ℝ) := by
  rw [scaledFreq_apply, posScale_bbmScale, bbmScale_def, div_inv_eq_mul, mul_comm]

/-- The Bessel weight $1 + (2\pi k)^2$ associated to $I - \Delta$ on $\mathbb{T}$. -/
def besselWeight (k : ℤ) : ℝ := 1 + (2 * Real.pi * (k : ℝ)) ^ 2

theorem besselWeight_def : besselWeight = fun k : ℤ ↦ 1 + (2 * Real.pi * (k : ℝ)) ^ 2 := by rfl
@[grind =] theorem besselWeight_apply (k : ℤ) :
    besselWeight k = 1 + (2 * Real.pi * (k : ℝ)) ^ 2 := by rfl
theorem one_le_besselWeight (k : ℤ) : 1 ≤ besselWeight k := by
  rw [besselWeight_apply]; nlinarith [sq_nonneg (2 * Real.pi * (k : ℝ))]
theorem besselWeight_pos (k : ℤ) : 0 < besselWeight k :=
  zero_lt_one.trans_le (one_le_besselWeight k)
theorem besselWeight_nonneg (k : ℤ) : 0 ≤ besselWeight k := (besselWeight_pos k).le
@[simp, grind =] theorem besselWeight_zero : besselWeight 0 = 1 := by simp [besselWeight_apply]
@[simp, grind =] theorem besselWeight_neg (k : ℤ) : besselWeight (-k) = besselWeight k := by
  simp [besselWeight_apply]
theorem besselWeight_rpow_pos (k : ℤ) (s : ℝ) : 0 < besselWeight k ^ s :=
  Real.rpow_pos_of_pos (besselWeight_pos k) s
theorem besselWeight_rpow_nonneg (k : ℤ) (s : ℝ) : 0 ≤ besselWeight k ^ s :=
  (besselWeight_rpow_pos k s).le

private theorem besselWeight_rpow_half_sq (k : ℤ) (s : ℝ) :
    (besselWeight k ^ (s / 2)) ^ 2 = besselWeight k ^ s := by
  rw [← Real.rpow_natCast (besselWeight k ^ (s / 2)), ← Real.rpow_mul (besselWeight_nonneg k)]
  ring_nf

/-- Spectral gap of $-\Delta$ on nonzero modes: $4\pi^2 \le (2\pi k)^2$ for $k \neq 0$. -/
theorem four_pi_sq_le_besselWeight_sub_one {k : ℤ} (hk : k ≠ 0) :
    4 * Real.pi ^ 2 ≤ besselWeight k - 1 := by
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ)]
  rw [besselWeight_apply]
  nlinarith [sq_nonneg Real.pi]

theorem scaledFreqWeight_bbmScale (s : ℝ) (k : ℤ) :
    scaledFreqWeight bbmScale s k = Real.sqrt (1 + (2 * Real.pi * (k : ℝ)) ^ 2) ^ s := by
  rw [scaledFreqWeight_apply, japBracket_apply, scaledFreq_bbmScale]

theorem scaledFreqWeight_bbmScale_eq_besselWeight_half (s : ℝ) (k : ℤ) :
    scaledFreqWeight bbmScale s k = besselWeight k ^ (s / 2) := by
  rw [scaledFreqWeight_bbmScale, ← besselWeight_apply, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (besselWeight_nonneg k)]
  ring_nf

@[simp, grind =] theorem scaledFreqWeight_bbmScale_two_mul (s : ℝ) (k : ℤ) :
    scaledFreqWeight bbmScale (2 * s) k = besselWeight k ^ s := by
  rw [scaledFreqWeight_bbmScale_eq_besselWeight_half]; ring_nf

/-- The periodic Sobolev space $H^\ell_{\mathrm{per}}(\mathbb{T})$ on
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$, instantiated from `MeasureTheory.PeriodicSobolev`. -/
abbrev HPer (ℓ : ℝ) : Type := PeriodicSobolev bbmScale ℓ

/-- Squared-norm `HasSum` representation on `HPer ℓ`. -/
theorem hPer_hasSum_norm_sq {ℓ : ℝ} (u : HPer ℓ) :
    HasSum (fun k : ℤ ↦ (1 + (2 * Real.pi * (k : ℝ)) ^ 2) ^ ℓ * ‖u.coeff k‖ ^ 2) (‖u‖ ^ 2) := by
  have h := PeriodicSobolev.hasSum_norm_sq bbmScale_pos u
  simpa only [two_pi_mul_bbmScale, inv_one, one_mul, scaledFreqWeight_bbmScale_two_mul,
    besselWeight_apply] using h

theorem hPer_hasSum_norm_sq_bessel {ℓ : ℝ} (u : HPer ℓ) :
    HasSum (fun k : ℤ ↦ besselWeight k ^ ℓ * ‖u.coeff k‖ ^ 2) (‖u‖ ^ 2) :=
  hPer_hasSum_norm_sq u

/-- Exact squared-norm `tsum` identity on `HPer ℓ`. -/
theorem hPer_norm_sq_eq_tsum {ℓ : ℝ} (u : HPer ℓ) :
    ‖u‖ ^ 2 = ∑' k : ℤ, (1 + (2 * Real.pi * (k : ℝ)) ^ 2) ^ ℓ * ‖u.coeff k‖ ^ 2 :=
  (hPer_hasSum_norm_sq u).tsum_eq.symm

/-- Exact inner-product `tsum` identity on `HPer ℓ`. -/
theorem hPer_inner_eq_tsum {ℓ : ℝ} (u v : HPer ℓ) :
    inner ℂ u v = ∑' k : ℤ,
      (((1 + (2 * Real.pi * (k : ℝ)) ^ 2) ^ ℓ : ℝ) : ℂ) * inner ℂ (u.coeff k) (v.coeff k) := by
  have h := PeriodicSobolev.inner_eq_tsum bbmScale_pos u v
  have h1 : (2 * (Real.pi : ℂ) * (bbmScale : ℂ)) = 1 := by exact_mod_cast two_pi_mul_bbmScale
  rw [h1, inv_one, one_mul] at h
  simpa only [scaledFreqWeight_bbmScale_two_mul, besselWeight_apply] using h

/-- Exact Bessel-potential norm splitting
$\|u\|_{H^\ell}^2 = \|u\|_{H^{\ell-1}}^2 + \|u_x\|_{H^{\ell-1}}^2$ for every real $\ell$. -/
theorem hPer_norm_sq_split {ℓ : ℝ} (u : HPer ℓ) :
    ‖u‖ ^ 2 =
      ‖PeriodicSobolev.inclusion (by linarith : ℓ - 1 ≤ ℓ) u‖ ^ 2 +
        ‖PeriodicSobolev.deriv u‖ ^ 2 := by
  refine (hPer_hasSum_norm_sq_bessel u).unique ?_
  convert (hPer_hasSum_norm_sq_bessel (PeriodicSobolev.inclusion (by linarith : ℓ - 1 ≤ ℓ) u)).add
    (hPer_hasSum_norm_sq_bessel (PeriodicSobolev.deriv u)) using 2 with k
  simp only [PeriodicSobolev.coeff_inclusion, PeriodicSobolev.coeff_deriv, scaledFreq_bbmScale,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hpow : besselWeight k ^ ℓ = besselWeight k ^ (ℓ - 1) * besselWeight k := by
    rw [← Real.rpow_add_one (besselWeight_pos k).ne', sub_add_cancel]
  rw [hpow, besselWeight_apply]; ring

private theorem memℓ2_iff_summable_bessel {ℓ : ℝ} (c : ℤ → ℂ) :
    Memℓp (fun k : ℤ ↦
      ((2 * Real.pi * posScale bbmScale) ^ (-(1 / 2 : ℝ)) *
        scaledFreqWeight bbmScale ℓ k : ℝ) • c k) 2 ↔
      Summable (fun k : ℤ ↦ besselWeight k ^ ℓ * ‖c k‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, posScale_bbmScale, two_pi_mul_bbmScale,
    Real.one_rpow, one_mul, norm_smul, mul_pow, scaledFreqWeight_bbmScale_eq_besselWeight_half]
  refine summable_congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (besselWeight_rpow_nonneg k (ℓ / 2)), besselWeight_rpow_half_sq]

/-- Construct an element of `HPer ℓ` from a coefficient sequence with finite $H^\ell$ energy. -/
def HPer.mkOfCoeff {ℓ : ℝ} (c : ℤ → ℂ)
    (hs : Summable (fun k : ℤ ↦ besselWeight k ^ ℓ * ‖c k‖ ^ 2)) : HPer ℓ :=
  ⟨c, (memℓ2_iff_summable_bessel c).2 hs⟩

@[simp, grind =] theorem HPer.coeff_mkOfCoeff {ℓ : ℝ} (c : ℤ → ℂ)
    (hs : Summable (fun k : ℤ ↦ besselWeight k ^ ℓ * ‖c k‖ ^ 2)) (k : ℤ) :
    (HPer.mkOfCoeff c hs).coeff k = c k := by rfl

/-- Pointwise Fourier-coefficient norm bound on `HPer ℓ`. -/
theorem HPer.norm_coeff_le {ℓ : ℝ} (u : HPer ℓ) (k : ℤ) :
    ‖u.coeff k‖ ≤ besselWeight k ^ (-ℓ / 2) * ‖u‖ := by
  have hsum := hPer_hasSum_norm_sq_bessel u
  have hle : besselWeight k ^ ℓ * ‖u.coeff k‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.le_tsum k fun j _ ↦
      mul_nonneg (besselWeight_rpow_nonneg j ℓ) (sq_nonneg _)
  have h1 : ‖u.coeff k‖ ^ 2 ≤ besselWeight k ^ (-ℓ) * ‖u‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hle (besselWeight_rpow_nonneg k (-ℓ))
    rwa [← mul_assoc, ← Real.rpow_add (besselWeight_pos k), neg_add_cancel, Real.rpow_zero,
      one_mul] at hmul
  have hsq : (besselWeight k ^ (-ℓ / 2) * ‖u‖) ^ 2 = besselWeight k ^ (-ℓ) * ‖u‖ ^ 2 := by
    rw [mul_pow, besselWeight_rpow_half_sq]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (besselWeight_rpow_nonneg k (-ℓ / 2)) (norm_nonneg u)) two_ne_zero).1
    (h1.trans_eq hsq.symm)

/-- Continuous evaluation of the $k$-th Fourier coefficient on `HPer ℓ`. -/
def HPer.coeffCLM {ℓ : ℝ} (k : ℤ) : HPer ℓ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u.coeff k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (besselWeight k ^ (-ℓ / 2)) fun u ↦ HPer.norm_coeff_le u k

@[simp, grind =] theorem HPer.coeffCLM_apply {ℓ : ℝ} (k : ℤ) (u : HPer ℓ) :
    HPer.coeffCLM k u = u.coeff k := by rfl

theorem HPer.norm_single {ℓ : ℝ} (k : ℤ) (c : ℂ) :
    ‖PeriodicSobolev.single (L := bbmScale) (s := ℓ) k c‖ = besselWeight k ^ (ℓ / 2) * ‖c‖ := by
  rw [PeriodicSobolev.norm_single, posScale_bbmScale, two_pi_mul_bbmScale, Real.one_rpow, one_mul,
    scaledFreqWeight_bbmScale_eq_besselWeight_half]

/-- Spatial Fourier evaluation at `bbmScale` has unit normalization and frequencies $2\pi k$. -/
theorem evalPeriodic_bbmScale_apply {ℓ : ℝ} (f : HPer ℓ) (x : ℝ) :
    PeriodicSobolev.evalPeriodic bbmScale f x =
      ∑' k : ℤ, f.coeff k * Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ)) * x) := by
  rw [PeriodicSobolev.evalPeriodic_apply, posScale_bbmScale, two_pi_mul_bbmScale, inv_one,
    Complex.ofReal_one, one_mul]
  refine tsum_congr fun k ↦ ?_
  rw [scaledFreq_bbmScale]; push_cast; ring_nf

theorem evalPeriodic_bbmScale_add_one {ℓ : ℝ} (f : HPer ℓ) (x : ℝ) :
    PeriodicSobolev.evalPeriodic bbmScale f (x + 1) =
      PeriodicSobolev.evalPeriodic bbmScale f x := by
  simpa only [two_pi_mul_bbmScale] using PeriodicSobolev.evalPeriodic_add_period bbmScale_pos f x

theorem freqConv_bbmScale_apply (a b : ℤ → ℂ) (k : ℤ) :
    PeriodicSobolev.freqConv bbmScale a b k = ∑' k₁ : ℤ, a k₁ * b (k - k₁) := by
  rw [PeriodicSobolev.freqConv_apply, posScale_bbmScale, two_pi_mul_bbmScale, inv_one,
    Complex.ofReal_one, one_mul]

private theorem bessel_circleSobolev_weight_equiv (ℓ : ℝ) (k : ℤ) :
    TauCeti.CircleSobolev.weight ℓ k ≤ (2 * Real.pi) ^ |ℓ| * besselWeight k ^ (ℓ / 2) ∧
      besselWeight k ^ (ℓ / 2) ≤ (2 * Real.pi) ^ |ℓ| * TauCeti.CircleSobolev.weight ℓ k := by
  set a : ℝ := 1 + |(k : ℝ)|
  set b : ℝ := Real.sqrt (besselWeight k)
  set K : ℝ := 2 * Real.pi
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hK0 : 0 < K := by positivity
  have ha0 : 0 < a := by dsimp only [a]; positivity
  have hb0 : 0 < b := Real.sqrt_pos.2 (besselWeight_pos k)
  have hKsq : (2 : ℝ) ≤ K ^ 2 := by dsimp only [K]; nlinarith
  have hksq : |(k : ℝ)| ^ 2 ≤ (2 * Real.pi * (k : ℝ)) ^ 2 := by
    rw [sq_abs]; nlinarith [sq_nonneg (k : ℝ)]
  have hab : a ≤ K * b := by
    have hsq : a ^ 2 ≤ (K * b) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (besselWeight_nonneg k), besselWeight_apply]
      have h1 : a ^ 2 ≤ 2 * (1 + |(k : ℝ)| ^ 2) := by
        dsimp only [a]; nlinarith [sq_nonneg (1 - |(k : ℝ)|)]
      have h2 : 2 * (1 + |(k : ℝ)| ^ 2) ≤ K ^ 2 * (1 + (2 * Real.pi * (k : ℝ)) ^ 2) :=
        mul_le_mul hKsq (by linarith) (by positivity) (by positivity)
      exact h1.trans h2
    exact (pow_le_pow_iff_left₀ ha0.le (by positivity) two_ne_zero).1 hsq
  have hba : b ≤ K * a := by
    have hsq : b ^ 2 ≤ (K * a) ^ 2 := by
      rw [Real.sq_sqrt (besselWeight_nonneg k), mul_pow, besselWeight_apply]
      have h1 : 1 + (2 * Real.pi * (k : ℝ)) ^ 2 ≤ K ^ 2 * (1 + |(k : ℝ)| ^ 2) := by
        dsimp only [K]; rw [sq_abs]; nlinarith [sq_nonneg (k : ℝ)]
      have h2 : K ^ 2 * (1 + |(k : ℝ)| ^ 2) ≤ K ^ 2 * a ^ 2 := by
        dsimp only [a]; nlinarith [sq_nonneg K, abs_nonneg (k : ℝ)]
      exact h1.trans h2
    exact (pow_le_pow_iff_left₀ hb0.le (by positivity) two_ne_zero).1 hsq
  have hbw : besselWeight k ^ (ℓ / 2) = b ^ ℓ := by
    dsimp only [b]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (besselWeight_nonneg k)]; ring_nf
  rw [hbw, TauCeti.CircleSobolev.weight_def]
  rcases le_or_gt 0 ℓ with hℓ | hℓ
  · rw [abs_of_nonneg hℓ]
    refine ⟨?_, ?_⟩
    · rw [← Real.mul_rpow hK0.le hb0.le]; exact Real.rpow_le_rpow ha0.le hab hℓ
    · rw [← Real.mul_rpow hK0.le ha0.le]; exact Real.rpow_le_rpow hb0.le hba hℓ
  · rw [abs_of_neg hℓ]
    refine ⟨?_, ?_⟩
    · have h1 := Real.rpow_le_rpow_of_nonpos hb0 hba hℓ.le
      rw [Real.mul_rpow hK0.le ha0.le] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hK0.le (-ℓ))
      rwa [← mul_assoc, ← Real.rpow_add hK0, neg_add_cancel, Real.rpow_zero, one_mul] at h2
    · have h1 := Real.rpow_le_rpow_of_nonpos ha0 hab hℓ.le
      rw [Real.mul_rpow hK0.le hb0.le] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hK0.le (-ℓ))
      rwa [← mul_assoc, ← Real.rpow_add hK0, neg_add_cancel, Real.rpow_zero, one_mul] at h2

/-- Coefficient-preserving continuous linear equivalence identifying `HPer ℓ` with
`TauCeti.CircleSobolev ℓ ℂ`. -/
def hPer_equivCircleSobolev (ℓ : ℝ) : HPer ℓ ≃L[ℂ] TauCeti.CircleSobolev ℓ ℂ := by
  let C : ℝ := (2 * Real.pi) ^ |ℓ|
  have hC : 0 ≤ C := by positivity
  have hfwd_sq (f : HPer ℓ) (k : ℤ) :
      (TauCeti.CircleSobolev.weight ℓ k * ‖f.coeff k‖) ^ 2 ≤
        C ^ 2 * (besselWeight k ^ ℓ * ‖f.coeff k‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right (bessel_circleSobolev_weight_equiv ℓ k).1
      (norm_nonneg (f.coeff k))
    have h2 := pow_le_pow_left₀
      (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg ℓ k) (norm_nonneg _)) h1 2
    refine h2.trans_eq ?_
    rw [mul_pow, mul_pow, besselWeight_rpow_half_sq]; ring
  have hbwd_sq (g : TauCeti.CircleSobolev ℓ ℂ) (k : ℤ) :
      besselWeight k ^ ℓ * ‖g.coeff k‖ ^ 2 ≤
        C ^ 2 * (TauCeti.CircleSobolev.weight ℓ k * ‖g.coeff k‖) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (bessel_circleSobolev_weight_equiv ℓ k).2
      (norm_nonneg (g.coeff k))
    have h2 := pow_le_pow_left₀
      (mul_nonneg (besselWeight_rpow_nonneg k (ℓ / 2)) (norm_nonneg _)) h1 2
    rw [mul_pow, besselWeight_rpow_half_sq] at h2
    exact h2.trans_eq (by ring)
  let toL : HPer ℓ →ₗ[ℂ] TauCeti.CircleSobolev ℓ ℂ :=
    { toFun := fun f ↦ ⟨f.coeff, (TauCeti.CircleSobolev.memℓp_weight_smul_iff f.coeff).2 <|
        ((hPer_hasSum_norm_sq_bessel f).summable.mul_left (C ^ 2)).of_nonneg_of_le
          (fun _ ↦ sq_nonneg _) (hfwd_sq f)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let invL : TauCeti.CircleSobolev ℓ ℂ →ₗ[ℂ] HPer ℓ :=
    { toFun := fun g ↦ HPer.mkOfCoeff g.coeff <|
        ((TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff g).summable.mul_left
          (C ^ 2)).of_nonneg_of_le
          (fun k ↦ mul_nonneg (besselWeight_rpow_nonneg k ℓ) (sq_nonneg _)) (hbwd_sq g)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ContinuousLinearEquiv.equivOfInverse
    (toL.mkContinuous C fun f ↦ ?_) (invL.mkContinuous C fun g ↦ ?_)
    (fun _ ↦ PeriodicSobolev.ext rfl) (fun _ ↦ TauCeti.CircleSobolev.ext rfl)
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg f)) two_ne_zero).1 ?_
    rw [mul_pow]
    exact hasSum_le (hfwd_sq f) (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff (toL f))
      ((hPer_hasSum_norm_sq_bessel f).mul_left (C ^ 2))
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg g)) two_ne_zero).1 ?_
    rw [mul_pow]
    exact hasSum_le (hbwd_sq g) (hPer_hasSum_norm_sq_bessel (invL g))
      ((TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff g).mul_left (C ^ 2))

@[simp, grind =] theorem coeff_hPer_equivCircleSobolev (ℓ : ℝ) (f : HPer ℓ) :
    (hPer_equivCircleSobolev ℓ f).coeff = f.coeff := by rfl
@[simp, grind =] theorem coeff_hPer_equivCircleSobolev_symm (ℓ : ℝ)
    (g : TauCeti.CircleSobolev ℓ ℂ) :
    ((hPer_equivCircleSobolev ℓ).symm g).coeff = g.coeff := by rfl

end ScaleAndHPer

/-! ### Zero-mean subspace `HPerZero ℓ` and Poincaré inequalities -/

section HPerZeroSection

/-- The closed complex submodule of zero-mean elements in `HPer ℓ`. -/
def hPerZeroSubmodule (ℓ : ℝ) : Submodule ℂ (HPer ℓ) where
  carrier := {u : HPer ℓ | u.HasZeroMean}
  zero_mem' := by simp [PeriodicSobolev.hasZeroMean_iff]
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, PeriodicSobolev.hasZeroMean_iff, PeriodicSobolev.coeff_add,
      Pi.add_apply] at hu hv ⊢
    rw [hu, hv, add_zero]
  smul_mem' c {u} hu := by
    simp only [Set.mem_ofPred_eq, PeriodicSobolev.hasZeroMean_iff, PeriodicSobolev.coeff_smul,
      Pi.smul_apply, smul_eq_mul] at hu ⊢
    rw [hu, mul_zero]

@[simp, grind =] theorem mem_hPerZeroSubmodule_iff {ℓ : ℝ} (u : HPer ℓ) :
    u ∈ hPerZeroSubmodule ℓ ↔ u.coeff 0 = 0 := by
  change u.HasZeroMean ↔ u.coeff 0 = 0
  exact PeriodicSobolev.hasZeroMean_iff u

/-- The zero-mean periodic Sobolev space $H^\ell_{\mathrm{per},0}(\mathbb{T})$. -/
abbrev HPerZero (ℓ : ℝ) : Type := hPerZeroSubmodule ℓ

/-- The zero-mean subspace `hPerZeroSubmodule ℓ` is closed in `HPer ℓ`. -/
theorem isClosed_hPerZeroSubmodule (ℓ : ℝ) : IsClosed (hPerZeroSubmodule ℓ : Set (HPer ℓ)) := by
  have hset : (hPerZeroSubmodule ℓ : Set (HPer ℓ)) = (HPer.coeffCLM (ℓ := ℓ) 0) ⁻¹' {0} := by
    ext u; simp
  rw [hset]
  exact isClosed_singleton.preimage (HPer.coeffCLM (ℓ := ℓ) 0).continuous

/-- Completeness of the closed Hilbert subspace `HPerZero ℓ`. -/
instance instCompleteSpaceHPerZero (ℓ : ℝ) : CompleteSpace (HPerZero ℓ) :=
  (isClosed_hPerZeroSubmodule ℓ).completeSpace_coe

/-- Continuous inclusion `HPerZero ℓ →L[ℂ] HPer ℓ`. -/
def HPerZero.toHPer (ℓ : ℝ) : HPerZero ℓ →L[ℂ] HPer ℓ := (hPerZeroSubmodule ℓ).subtypeL

/-- The $k$-th Fourier coefficient of an element of `HPerZero ℓ`. -/
def HPerZero.coeff {ℓ : ℝ} (u : HPerZero ℓ) (k : ℤ) : ℂ := u.1.coeff k

theorem HPerZero.coeff_def {ℓ : ℝ} (u : HPerZero ℓ) : HPerZero.coeff u = u.1.coeff := by rfl
@[simp, grind =] theorem HPerZero.coeff_apply {ℓ : ℝ} (u : HPerZero ℓ) (k : ℤ) :
    u.coeff k = u.1.coeff k := by rfl
@[simp, grind =] theorem HPerZero.coeff_zero_mode {ℓ : ℝ} (u : HPerZero ℓ) : u.1.coeff 0 = 0 :=
  (mem_hPerZeroSubmodule_iff u.1).1 u.2
theorem HPerZero.ext {ℓ : ℝ} {u v : HPerZero ℓ} (h : ∀ k : ℤ, u.1.coeff k = v.1.coeff k) :
    u = v :=
  Subtype.ext (PeriodicSobolev.ext (funext h))
@[simp, grind =] theorem HPerZero.norm_eq {ℓ : ℝ} (u : HPerZero ℓ) : ‖u‖ = ‖u.1‖ := by rfl
@[simp, grind =] theorem HPerZero.inner_eq {ℓ : ℝ} (u v : HPerZero ℓ) :
    inner ℂ u v = inner ℂ u.1 v.1 := by rfl

/-- Construct an element of `HPerZero ℓ` from a zero-mean coefficient sequence with finite
$H^\ell$ energy. -/
def HPerZero.mkOfCoeff {ℓ : ℝ} (c : ℤ → ℂ) (h0 : c 0 = 0)
    (hs : Summable (fun k : ℤ ↦ besselWeight k ^ ℓ * ‖c k‖ ^ 2)) : HPerZero ℓ :=
  ⟨HPer.mkOfCoeff c hs, (mem_hPerZeroSubmodule_iff _).2 h0⟩

@[simp, grind =] theorem HPerZero.coeff_mkOfCoeff {ℓ : ℝ} (c : ℤ → ℂ) (h0 : c 0 = 0)
    (hs : Summable (fun k : ℤ ↦ besselWeight k ^ ℓ * ‖c k‖ ^ 2)) (k : ℤ) :
    (HPerZero.mkOfCoeff c h0 hs).1.coeff k = c k := by rfl

/-- The $k$-th Fourier monomial in `HPerZero ℓ` for a nonzero frequency $k \neq 0$. -/
def HPerZero.single {ℓ : ℝ} (k : ℤ) (hk : k ≠ 0) : ℂ →L[ℂ] HPerZero ℓ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨PeriodicSobolev.single (L := bbmScale) (s := ℓ) k c, by
        simp [Pi.single_eq_of_ne hk.symm]⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
      map_smul' := fun a x ↦ Subtype.ext (map_smul _ a x) }
    (besselWeight k ^ (ℓ / 2)) fun c ↦ by
      change ‖PeriodicSobolev.single (L := bbmScale) (s := ℓ) k c‖ ≤ _
      exact (HPer.norm_single k c).le

@[simp, grind =] theorem HPerZero.coe_single {ℓ : ℝ} (k : ℤ) (hk : k ≠ 0) (c : ℂ) :
    (HPerZero.single (ℓ := ℓ) k hk c).1 =
      PeriodicSobolev.single (L := bbmScale) (s := ℓ) k c := by rfl

theorem HPerZero.norm_single {ℓ : ℝ} (k : ℤ) (hk : k ≠ 0) (c : ℂ) :
    ‖HPerZero.single (ℓ := ℓ) k hk c‖ = besselWeight k ^ (ℓ / 2) * ‖c‖ :=
  HPer.norm_single k c

/-- Reality predicate on `HPerZero ℓ`: conjugate symmetry $\hat u(-k) = \overline{\hat u(k)}$. -/
def HPerZero.IsReal {ℓ : ℝ} (u : HPerZero ℓ) : Prop := u.1.IsRealValued

@[simp, grind =] theorem HPerZero.isReal_iff {ℓ : ℝ} (u : HPerZero ℓ) :
    u.IsReal ↔ ∀ k : ℤ, u.1.coeff (-k) = star (u.1.coeff k) := by
  change u.1.IsRealValued ↔ _; exact PeriodicSobolev.isRealValued_iff u.1

theorem HPerZero.isReal_zero {ℓ : ℝ} : (0 : HPerZero ℓ).IsReal := by
  rw [HPerZero.isReal_iff]; intro k; simp

theorem HPerZero.IsReal.add {ℓ : ℝ} {u v : HPerZero ℓ} (hu : u.IsReal) (hv : v.IsReal) :
    (u + v).IsReal := by
  rw [HPerZero.isReal_iff] at hu hv ⊢; intro k; simp [hu k, hv k]

theorem HPerZero.IsReal.neg {ℓ : ℝ} {u : HPerZero ℓ} (hu : u.IsReal) : (-u).IsReal := by
  rw [HPerZero.isReal_iff] at hu ⊢; intro k; simp [hu k]

theorem HPerZero.IsReal.sub {ℓ : ℝ} {u v : HPerZero ℓ} (hu : u.IsReal) (hv : v.IsReal) :
    (u - v).IsReal := by
  rw [HPerZero.isReal_iff] at hu hv ⊢; intro k; simp [hu k, hv k]

theorem HPerZero.IsReal.smul_real {ℓ : ℝ} (r : ℝ) {u : HPerZero ℓ} (hu : u.IsReal) :
    (r • u).IsReal := by
  rw [HPerZero.isReal_iff] at hu ⊢
  intro k
  have hsmul : (r • u).1 = (r : ℂ) • u.1 := rfl
  rw [hsmul]
  simp only [PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, map_mul, Complex.star_def,
    Complex.conj_ofReal]
  rw [hu k, Complex.star_def]

/-- Contractive inclusion $H^s_{\mathrm{per},0}(\mathbb{T}) \hookrightarrow
H^t_{\mathrm{per},0}(\mathbb{T})$ for $t \le s$. -/
def HPerZero.inclusion {s t : ℝ} (hts : t ≤ s) : HPerZero s →L[ℂ] HPerZero t :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨PeriodicSobolev.inclusion hts u.1,
        (mem_hPerZeroSubmodule_iff _).2 (by
          rw [PeriodicSobolev.coeff_inclusion]; exact u.coeff_zero_mode)⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (PeriodicSobolev.inclusion hts) u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul (PeriodicSobolev.inclusion hts) c u.1) }
    1 fun u ↦ by rw [one_mul]; exact PeriodicSobolev.norm_inclusion_le hts u.1

@[simp, grind =] theorem HPerZero.coe_inclusion {s t : ℝ} (hts : t ≤ s) (u : HPerZero s) :
    (HPerZero.inclusion hts u).1 = PeriodicSobolev.inclusion hts u.1 := by rfl

theorem HPerZero.norm_inclusion_le {s t : ℝ} (hts : t ≤ s) (u : HPerZero s) :
    ‖HPerZero.inclusion hts u‖ ≤ ‖u‖ := by
  rw [HPerZero.norm_eq, HPerZero.coe_inclusion, HPerZero.norm_eq]
  exact PeriodicSobolev.norm_inclusion_le hts u.1

theorem HPerZero.inclusion_isReal {s t : ℝ} (hts : t ≤ s) {u : HPerZero s} (hu : u.IsReal) :
    (HPerZero.inclusion hts u).IsReal := by
  rw [HPerZero.isReal_iff] at hu ⊢
  intro k; rw [HPerZero.coe_inclusion, PeriodicSobolev.coeff_inclusion]; exact hu k

/-- Spatial derivative $\partial_x : H^s_{\mathrm{per},0}(\mathbb{T}) \to
H^{s-1}_{\mathrm{per},0}(\mathbb{T})$. -/
def HPerZero.deriv {s : ℝ} : HPerZero s →L[ℂ] HPerZero (s - 1) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨PeriodicSobolev.deriv u.1, by simp [PeriodicSobolev.coeff_deriv]⟩
      map_add' := fun u v ↦ Subtype.ext (map_add PeriodicSobolev.deriv u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul PeriodicSobolev.deriv c u.1) }
    1 fun u ↦ by
      rw [one_mul]
      have hsplit := hPer_norm_sq_split u.1
      have hsq : ‖PeriodicSobolev.deriv u.1‖ ^ 2 ≤ ‖u.1‖ ^ 2 := by
        linarith [sq_nonneg ‖PeriodicSobolev.inclusion (by linarith : s - 1 ≤ s) u.1‖]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

@[simp, grind =] theorem HPerZero.coe_deriv {s : ℝ} (u : HPerZero s) :
    (HPerZero.deriv u).1 = PeriodicSobolev.deriv u.1 := by rfl

theorem HPerZero.coeff_deriv {s : ℝ} (u : HPerZero s) (k : ℤ) :
    (HPerZero.deriv u).1.coeff k = Complex.I * (2 * Real.pi * (k : ℝ) : ℂ) * u.1.coeff k := by
  simp [PeriodicSobolev.coeff_deriv]

theorem HPerZero.deriv_isReal {s : ℝ} {u : HPerZero s} (hu : u.IsReal) :
    (HPerZero.deriv u).IsReal := by
  rw [HPerZero.isReal_iff] at hu ⊢
  intro k
  rw [HPerZero.coeff_deriv, HPerZero.coeff_deriv, hu k]
  simp only [Int.cast_neg, Complex.ofReal_neg, map_mul, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, map_ofNat]
  ring

/-- Exact norm splitting on `HPerZero ℓ` for every real $\ell$. -/
theorem hPerZero_norm_sq_split {ℓ : ℝ} (u : HPerZero ℓ) :
    ‖u‖ ^ 2 =
      ‖HPerZero.inclusion (by linarith : ℓ - 1 ≤ ℓ) u‖ ^ 2 + ‖HPerZero.deriv u‖ ^ 2 := by
  simpa only [HPerZero.norm_eq, HPerZero.coe_inclusion, HPerZero.coe_deriv] using
    hPer_norm_sq_split u.1

/-- Sharp Poincaré inequality comparing $H^{\ell-1}$ and derivative $H^{\ell-1}$ norms on
`HPerZero ℓ`. -/
theorem poincare_l2_hPerZero {ℓ : ℝ} (u : HPerZero ℓ) :
    ‖HPerZero.inclusion (by linarith : ℓ - 1 ≤ ℓ) u‖ ^ 2 ≤
      (1 / (4 * Real.pi ^ 2)) * ‖HPerZero.deriv u‖ ^ 2 := by
  refine hasSum_le (fun k ↦ ?_)
    (hPer_hasSum_norm_sq_bessel (HPerZero.inclusion (by linarith : ℓ - 1 ≤ ℓ) u).1)
    ((hPer_hasSum_norm_sq_bessel (HPerZero.deriv u).1).mul_left (1 / (4 * Real.pi ^ 2)))
  by_cases hk : k = 0
  · subst hk; simp [PeriodicSobolev.coeff_inclusion, PeriodicSobolev.coeff_deriv]
  · simp only [HPerZero.coe_inclusion, PeriodicSobolev.coeff_inclusion, HPerZero.coe_deriv,
      PeriodicSobolev.coeff_deriv, scaledFreq_bbmScale]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hgap : 4 * Real.pi ^ 2 ≤ (2 * Real.pi * (k : ℝ)) ^ 2 := by
      have h := four_pi_sq_le_besselWeight_sub_one hk; rw [besselWeight_apply] at h; linarith
    have h1 : 1 ≤ (1 / (4 * Real.pi ^ 2)) * (2 * Real.pi * (k : ℝ)) ^ 2 := by
      rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact hgap
    have hcoeff : 0 ≤ besselWeight k ^ (ℓ - 1) * ‖u.1.coeff k‖ ^ 2 :=
      mul_nonneg (besselWeight_rpow_nonneg k (ℓ - 1)) (sq_nonneg _)
    calc besselWeight k ^ (ℓ - 1) * ‖u.1.coeff k‖ ^ 2
        = 1 * (besselWeight k ^ (ℓ - 1) * ‖u.1.coeff k‖ ^ 2) := (one_mul _).symm
      _ ≤ ((1 / (4 * Real.pi ^ 2)) * (2 * Real.pi * (k : ℝ)) ^ 2) *
            (besselWeight k ^ (ℓ - 1) * ‖u.1.coeff k‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1 hcoeff
      _ = 1 / (4 * Real.pi ^ 2) *
            (besselWeight k ^ (ℓ - 1) * ((2 * Real.pi * (k : ℝ)) ^ 2 * ‖u.1.coeff k‖ ^ 2)) := by
          ring

/-- Sharp Poincaré inequality on `HPerZero ℓ` controlling $\|u\|_{H^\ell}^2$ by
$\|u_x\|_{H^{\ell-1}}^2$. -/
theorem poincare_hPerZero {ℓ : ℝ} (u : HPerZero ℓ) :
    ‖u‖ ^ 2 ≤ ((1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2)) * ‖HPerZero.deriv u‖ ^ 2 := by
  have hsplit := hPerZero_norm_sq_split u
  have hpoin := poincare_l2_hPerZero u
  have hcomb : (1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) = 1 / (4 * Real.pi ^ 2) + 1 := by
    field_simp
  rw [hsplit, hcomb]; linarith

/-- Lower bound on the derivative norm in terms of the full `HPerZero ℓ` norm. -/
theorem hPerZero_deriv_norm_sq_ge {ℓ : ℝ} (u : HPerZero ℓ) :
    (4 * Real.pi ^ 2 / (1 + 4 * Real.pi ^ 2)) * ‖u‖ ^ 2 ≤ ‖HPerZero.deriv u‖ ^ 2 := by
  have h := poincare_hPerZero u
  have hnn : 0 ≤ 4 * Real.pi ^ 2 / (1 + 4 * Real.pi ^ 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hnn
  have hcancel : (4 * Real.pi ^ 2 / (1 + 4 * Real.pi ^ 2)) *
      ((1 + 4 * Real.pi ^ 2) / (4 * Real.pi ^ 2)) = 1 := by field_simp
  rwa [← mul_assoc, hcancel, one_mul] at hmul

end HPerZeroSection

/-! ### Bessel operators $(I - \Delta)^r$, $(I - \Delta)^{-1}$, and $(I-\Delta)^{-1}\partial_x$ -/

section BesselOperators

private theorem besselPow_energy_eq (s r : ℝ) (u : HPer s) (k : ℤ) :
    besselWeight k ^ (s - 2 * r) * ‖((besselWeight k ^ r : ℝ) : ℂ) * u.coeff k‖ ^ 2 =
      besselWeight k ^ s * ‖u.coeff k‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (besselWeight_rpow_nonneg k r), mul_pow,
    ← mul_assoc, ← Real.rpow_natCast (besselWeight k ^ r),
    ← Real.rpow_mul (besselWeight_nonneg k), ← Real.rpow_add (besselWeight_pos k)]
  ring_nf

/-- Isometric Bessel potential operator $(I - \Delta)^r : H^s_{\mathrm{per}} \xrightarrow{\sim}
H^{s - 2r}_{\mathrm{per}}$ multiplying the $k$-th mode by $(1 + (2\pi k)^2)^r$. -/
def besselPow (s r : ℝ) : HPer s ≃ₗᵢ[ℂ] HPer (s - 2 * r) :=
  { toFun := fun u ↦ HPer.mkOfCoeff (fun k ↦ ((besselWeight k ^ r : ℝ) : ℂ) * u.coeff k) <|
      (hPer_hasSum_norm_sq_bessel u).summable.congr fun k ↦ (besselPow_energy_eq s r u k).symm
    map_add' := fun u v ↦ PeriodicSobolev.ext (funext fun k ↦ by
      simp only [HPer.coeff_mkOfCoeff, PeriodicSobolev.coeff_add, Pi.add_apply]; ring)
    map_smul' := fun c u ↦ PeriodicSobolev.ext (funext fun k ↦ by
      simp only [HPer.coeff_mkOfCoeff, PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]; ring)
    invFun := fun v ↦ HPer.mkOfCoeff (fun k ↦ ((besselWeight k ^ (-r) : ℝ) : ℂ) * v.coeff k) <| by
      refine (hPer_hasSum_norm_sq_bessel v).summable.congr fun k ↦ ?_
      have h := besselPow_energy_eq (s - 2 * r) (-r) v k
      rw [show s - 2 * r - 2 * -r = s by ring] at h
      exact h.symm
    left_inv := fun u ↦ PeriodicSobolev.ext (funext fun k ↦ by
      simp only [HPer.coeff_mkOfCoeff, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.rpow_add (besselWeight_pos k), neg_add_cancel, Real.rpow_zero, Complex.ofReal_one,
        one_mul])
    right_inv := fun v ↦ PeriodicSobolev.ext (funext fun k ↦ by
      simp only [HPer.coeff_mkOfCoeff, ← mul_assoc, ← Complex.ofReal_mul,
        ← Real.rpow_add (besselWeight_pos k), add_neg_cancel, Real.rpow_zero, Complex.ofReal_one,
        one_mul])
    norm_map' := fun u ↦ by
      refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      refine (hPer_hasSum_norm_sq_bessel _).unique ?_
      convert hPer_hasSum_norm_sq_bessel u using 2 with k
      exact besselPow_energy_eq s r u k }

@[simp, grind =] theorem coeff_besselPow (s r : ℝ) (u : HPer s) (k : ℤ) :
    (besselPow s r u).coeff k = ((besselWeight k ^ r : ℝ) : ℂ) * u.coeff k := by rfl
@[simp, grind =] theorem coeff_besselPow_symm (s r : ℝ) (v : HPer (s - 2 * r)) (k : ℤ) :
    ((besselPow s r).symm v).coeff k = ((besselWeight k ^ (-r) : ℝ) : ℂ) * v.coeff k := by rfl
theorem norm_besselPow (s r : ℝ) (u : HPer s) : ‖besselPow s r u‖ = ‖u‖ :=
  (besselPow s r).norm_map u

theorem besselPow_hasZeroMean (s r : ℝ) {u : HPer s} (hu : u.HasZeroMean) :
    (besselPow s r u).HasZeroMean := by
  simp only [PeriodicSobolev.hasZeroMean_iff] at hu ⊢; simp [hu]

theorem besselPow_isReal (s r : ℝ) {u : HPer s} (hu : u.IsRealValued) :
    (besselPow s r u).IsRealValued := by
  rw [PeriodicSobolev.isRealValued_iff] at hu ⊢
  intro k
  simp only [coeff_besselPow, besselWeight_neg, hu k, map_mul, Complex.star_def,
    Complex.conj_ofReal]

private theorem invHelmholtz_energy_eq (s : ℝ) (u : HPer s) (k : ℤ) :
    besselWeight k ^ (s + 2) * ‖(besselWeight k : ℂ)⁻¹ * u.coeff k‖ ^ 2 =
      besselWeight k ^ s * ‖u.coeff k‖ ^ 2 := by
  have hne : besselWeight k ≠ 0 := (besselWeight_pos k).ne'
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (besselWeight_nonneg k), mul_pow,
    inv_pow, show s + 2 = s + (2 : ℕ) by norm_num, Real.rpow_add (besselWeight_pos k),
    Real.rpow_natCast]
  field_simp

private def invHelmholtzFun (s : ℝ) (u : HPer s) : HPer (s + 2) :=
  HPer.mkOfCoeff (fun k ↦ (besselWeight k : ℂ)⁻¹ * u.coeff k) <|
    (hPer_hasSum_norm_sq_bessel u).summable.congr fun k ↦ (invHelmholtz_energy_eq s u k).symm

private theorem norm_invHelmholtzFun (s : ℝ) (u : HPer s) : ‖invHelmholtzFun s u‖ = ‖u‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  refine (hPer_hasSum_norm_sq_bessel (invHelmholtzFun s u)).unique ?_
  convert hPer_hasSum_norm_sq_bessel u using 2 with k
  exact invHelmholtz_energy_eq s u k

/-- The inverse Helmholtz operator $(I - \Delta)^{-1} : H^s_{\mathrm{per}} \to
H^{s+2}_{\mathrm{per}}$, multiplying the $k$-th mode by $(1 + (2\pi k)^2)^{-1}$. -/
def invHelmholtz (s : ℝ) : HPer s →L[ℂ] HPer (s + 2) :=
  LinearMap.mkContinuous
    { toFun := invHelmholtzFun s
      map_add' := fun u v ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [PeriodicSobolev.coeff_add, Pi.add_apply]
        change (besselWeight k : ℂ)⁻¹ * (u.coeff k + v.coeff k) =
          (besselWeight k : ℂ)⁻¹ * u.coeff k + (besselWeight k : ℂ)⁻¹ * v.coeff k
        ring)
      map_smul' := fun c u ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        change (besselWeight k : ℂ)⁻¹ * (c * u.coeff k) = c * ((besselWeight k : ℂ)⁻¹ * u.coeff k)
        ring) }
    1 fun u ↦ by rw [one_mul]; exact (norm_invHelmholtzFun s u).le

@[simp, grind =] theorem coeff_invHelmholtz (s : ℝ) (u : HPer s) (k : ℤ) :
    (invHelmholtz s u).coeff k = (besselWeight k : ℂ)⁻¹ * u.coeff k := by rfl

@[simp] theorem norm_invHelmholtz (s : ℝ) (u : HPer s) : ‖invHelmholtz s u‖ = ‖u‖ :=
  norm_invHelmholtzFun s u

theorem invHelmholtz_hasZeroMean (s : ℝ) {u : HPer s} (hu : u.HasZeroMean) :
    (invHelmholtz s u).HasZeroMean := by
  simp only [PeriodicSobolev.hasZeroMean_iff] at hu ⊢; simp [hu]

theorem invHelmholtz_isReal (s : ℝ) {u : HPer s} (hu : u.IsRealValued) :
    (invHelmholtz s u).IsRealValued := by
  rw [PeriodicSobolev.isRealValued_iff] at hu ⊢
  intro k
  simp only [coeff_invHelmholtz, besselWeight_neg, hu k, map_mul, map_inv₀, Complex.star_def,
    Complex.conj_ofReal]

/-- Restriction of $(I - \Delta)^{-1}$ to `HPerZero s →L[ℂ] HPerZero (s + 2)`. -/
def invHelmholtzZero (s : ℝ) : HPerZero s →L[ℂ] HPerZero (s + 2) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨invHelmholtz s u.1, invHelmholtz_hasZeroMean s u.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (invHelmholtz s) u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul (invHelmholtz s) c u.1) }
    1 fun u ↦ by rw [one_mul]; exact (norm_invHelmholtz s u.1).le

@[simp, grind =] theorem coe_invHelmholtzZero (s : ℝ) (u : HPerZero s) :
    (invHelmholtzZero s u).1 = invHelmholtz s u.1 := by rfl
theorem coeff_invHelmholtzZero (s : ℝ) (u : HPerZero s) (k : ℤ) :
    (invHelmholtzZero s u).1.coeff k = (besselWeight k : ℂ)⁻¹ * u.1.coeff k := by rfl
theorem norm_invHelmholtzZero (s : ℝ) (u : HPerZero s) : ‖invHelmholtzZero s u‖ = ‖u‖ :=
  norm_invHelmholtz s u.1
theorem invHelmholtzZero_isReal (s : ℝ) {u : HPerZero s} (hu : u.IsReal) :
    (invHelmholtzZero s u).IsReal :=
  invHelmholtz_isReal s hu

private theorem invHelmholtz_deriv_energy_le (s : ℝ) (u : HPer s) (k : ℤ) :
    besselWeight k ^ (s + 1) *
        ‖(Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
          u.coeff k‖ ^ 2 ≤
      besselWeight k ^ s * ‖u.coeff k‖ ^ 2 := by
  have hbw : 0 < besselWeight k := besselWeight_pos k
  rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg hbw.le, mul_pow, div_pow, sq_abs]
  have hratio : (2 * Real.pi * (k : ℝ)) ^ 2 ≤ besselWeight k := by
    rw [besselWeight_apply]; linarith
  have h1 : besselWeight k ^ (s + 1) * ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k ^ 2) =
      besselWeight k ^ s * ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k) := by
    rw [Real.rpow_add_one hbw.ne']; field_simp
  rw [← mul_assoc, h1]
  have hle : (2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k ≤ 1 := (div_le_one hbw).2 hratio
  have hnn : 0 ≤ besselWeight k ^ s * ‖u.coeff k‖ ^ 2 :=
    mul_nonneg (besselWeight_rpow_nonneg k s) (sq_nonneg _)
  calc besselWeight k ^ s * ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k) * ‖u.coeff k‖ ^ 2
      = ((2 * Real.pi * (k : ℝ)) ^ 2 / besselWeight k) *
          (besselWeight k ^ s * ‖u.coeff k‖ ^ 2) := by ring
    _ ≤ 1 * (besselWeight k ^ s * ‖u.coeff k‖ ^ 2) := mul_le_mul_of_nonneg_right hle hnn
    _ = besselWeight k ^ s * ‖u.coeff k‖ ^ 2 := one_mul _

private def invHelmholtzDerivFun (s : ℝ) (u : HPer s) : HPer (s + 1) :=
  HPer.mkOfCoeff
    (fun k ↦ (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
      u.coeff k) <|
    (hPer_hasSum_norm_sq_bessel u).summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (besselWeight_rpow_nonneg k (s + 1)) (sq_nonneg _))
      (invHelmholtz_deriv_energy_le s u)

private theorem norm_invHelmholtzDerivFun_le (s : ℝ) (u : HPer s) :
    ‖invHelmholtzDerivFun s u‖ ≤ ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg u) two_ne_zero).1 ?_
  exact hasSum_le (invHelmholtz_deriv_energy_le s u)
    (hPer_hasSum_norm_sq_bessel (invHelmholtzDerivFun s u)) (hPer_hasSum_norm_sq_bessel u)

/-- The smoothing derivative operator $(I - \Delta)^{-1}\partial_x : H^s_{\mathrm{per}} \to
H^{s+1}_{\mathrm{per}}$ with Fourier symbol $(2\pi i k) / (1 + (2\pi k)^2)$. -/
def invHelmholtz_deriv (s : ℝ) : HPer s →L[ℂ] HPer (s + 1) :=
  LinearMap.mkContinuous
    { toFun := invHelmholtzDerivFun s
      map_add' := fun u v ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [PeriodicSobolev.coeff_add, Pi.add_apply]
        change (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
          (u.coeff k + v.coeff k) =
          (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) * u.coeff k +
          (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) * v.coeff k
        ring)
      map_smul' := fun c u ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        change (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) *
          (c * u.coeff k) =
          c * ((Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) * u.coeff k)
        ring) }
    1 fun u ↦ by rw [one_mul]; exact norm_invHelmholtzDerivFun_le s u

@[simp, grind =] theorem coeff_invHelmholtz_deriv (s : ℝ) (u : HPer s) (k : ℤ) :
    (invHelmholtz_deriv s u).coeff k =
      (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) * u.coeff k := by rfl

theorem norm_invHelmholtz_deriv_le (s : ℝ) (u : HPer s) : ‖invHelmholtz_deriv s u‖ ≤ ‖u‖ :=
  norm_invHelmholtzDerivFun_le s u

theorem invHelmholtz_deriv_hasZeroMean (s : ℝ) (u : HPer s) :
    (invHelmholtz_deriv s u).HasZeroMean := by
  rw [PeriodicSobolev.hasZeroMean_iff]; simp

theorem invHelmholtz_deriv_isReal (s : ℝ) {u : HPer s} (hu : u.IsRealValued) :
    (invHelmholtz_deriv s u).IsRealValued := by
  rw [PeriodicSobolev.isRealValued_iff] at hu ⊢
  intro k
  simp only [coeff_invHelmholtz_deriv, besselWeight_neg, hu k, Int.cast_neg, map_mul, map_div₀,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, mul_neg, Complex.ofReal_neg]
  ring

/-- The operator $(I - \Delta)^{-1}\partial_x$ viewed as a bounded map into `HPerZero (s + 1)`. -/
def invHelmholtzDerivToZero (s : ℝ) : HPer s →L[ℂ] HPerZero (s + 1) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨invHelmholtz_deriv s u, invHelmholtz_deriv_hasZeroMean s u⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (invHelmholtz_deriv s) u v)
      map_smul' := fun c u ↦ Subtype.ext (map_smul (invHelmholtz_deriv s) c u) }
    1 fun u ↦ by rw [one_mul]; exact norm_invHelmholtz_deriv_le s u

@[simp, grind =] theorem coe_invHelmholtzDerivToZero (s : ℝ) (u : HPer s) :
    (invHelmholtzDerivToZero s u).1 = invHelmholtz_deriv s u := by rfl
theorem coeff_invHelmholtzDerivToZero (s : ℝ) (u : HPer s) (k : ℤ) :
    (invHelmholtzDerivToZero s u).1.coeff k =
      (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) / (besselWeight k : ℂ)) * u.coeff k := by rfl
theorem norm_invHelmholtzDerivToZero_le (s : ℝ) (u : HPer s) :
    ‖invHelmholtzDerivToZero s u‖ ≤ ‖u‖ :=
  norm_invHelmholtz_deriv_le s u
theorem invHelmholtzDerivToZero_isReal (s : ℝ) {u : HPer s} (hu : u.IsRealValued) :
    (invHelmholtzDerivToZero s u).IsReal :=
  invHelmholtz_deriv_isReal s hu

end BesselOperators

/-! ### Space-time norms `supNormIcc`, `l2NormIcc`, `yNorm`, and Banach space `YSpace` -/

section SpaceTimeNorms

variable {E : Type*} [NormedAddCommGroup E]

/-- Supremum norm $\sup_{s \in [\tau, \tau + T]} \|u(s)\|_E$ on a closed time interval. -/
def supNormIcc (τ T : ℝ) (u : ℝ → E) : ℝ :=
  sSup ((fun s ↦ ‖u s‖) '' Set.Icc τ (τ + T))

theorem supNormIcc_def (τ T : ℝ) (u : ℝ → E) :
    supNormIcc τ T u = sSup ((fun s ↦ ‖u s‖) '' Set.Icc τ (τ + T)) := by rfl
theorem supNormIcc_nonneg (τ T : ℝ) (u : ℝ → E) : 0 ≤ supNormIcc τ T u :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
theorem norm_le_supNormIcc {τ T : ℝ} {u : ℝ → E} (hu : ContinuousOn u (Set.Icc τ (τ + T)))
    {s : ℝ} (hs : s ∈ Set.Icc τ (τ + T)) : ‖u s‖ ≤ supNormIcc τ T u :=
  le_csSup (isCompact_Icc.image_of_continuousOn hu.norm).bddAbove ⟨s, hs, rfl⟩
theorem supNormIcc_le {τ T M : ℝ} {u : ℝ → E} (hM : 0 ≤ M)
    (h : ∀ s ∈ Set.Icc τ (τ + T), ‖u s‖ ≤ M) : supNormIcc τ T u ≤ M :=
  Real.sSup_le (fun _ ⟨s, hs, hy⟩ ↦ hy ▸ h s hs) hM

theorem supNormIcc_congr {τ T : ℝ} {u v : ℝ → E}
    (h : ∀ s ∈ Set.Icc τ (τ + T), u s = v s) : supNormIcc τ T u = supNormIcc τ T v := by
  simp only [supNormIcc_def]
  congr 1; ext y; constructor <;> rintro ⟨s, hs, rfl⟩
  · exact ⟨s, hs, by dsimp only; rw [h s hs]⟩
  · exact ⟨s, hs, by dsimp only; rw [h s hs]⟩

@[simp, grind =] theorem supNormIcc_zero (τ T : ℝ) : supNormIcc τ T (0 : ℝ → E) = 0 :=
  le_antisymm (supNormIcc_le le_rfl fun _ _ ↦ by simp) (supNormIcc_nonneg τ T _)
@[simp, grind =] theorem supNormIcc_neg (τ T : ℝ) (u : ℝ → E) :
    supNormIcc τ T (-u) = supNormIcc τ T u := by
  simp only [supNormIcc_def, Pi.neg_apply, norm_neg]

theorem supNormIcc_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (τ T : ℝ) (c : 𝕜) (u : ℝ → E) :
    supNormIcc τ T (fun s ↦ c • u s) = ‖c‖ * supNormIcc τ T u := by
  simp only [supNormIcc_def, norm_smul]
  have hset : ((fun s ↦ ‖c‖ * ‖u s‖) '' Set.Icc τ (τ + T)) =
      ‖c‖ • ((fun s ↦ ‖u s‖) '' Set.Icc τ (τ + T)) := by
    ext y; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨‖u s‖, ⟨s, hs, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
  rw [hset, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]

theorem supNormIcc_add_le {τ T : ℝ} {u v : ℝ → E}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T))) :
    supNormIcc τ T (fun s ↦ u s + v s) ≤ supNormIcc τ T u + supNormIcc τ T v :=
  supNormIcc_le (add_nonneg (supNormIcc_nonneg τ T u) (supNormIcc_nonneg τ T v)) fun s hs ↦
    (norm_add_le (u s) (v s)).trans
      (add_le_add (norm_le_supNormIcc hu hs) (norm_le_supNormIcc hv hs))

theorem supNormIcc_sub_le {τ T : ℝ} {u v : ℝ → E}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T))) :
    supNormIcc τ T (fun s ↦ u s - v s) ≤ supNormIcc τ T u + supNormIcc τ T v := by
  simpa only [sub_eq_add_neg, ← Pi.neg_apply, supNormIcc_neg] using supNormIcc_add_le hu hv.neg

theorem supNormIcc_mono_right {τ T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) {u : ℝ → E}
    (hu : ContinuousOn u (Set.Icc τ (τ + T₂))) :
    supNormIcc τ T₁ u ≤ supNormIcc τ T₂ u :=
  supNormIcc_le (supNormIcc_nonneg τ T₂ u) fun s hs ↦
    norm_le_supNormIcc hu (Set.Icc_subset_Icc_right (by linarith) hs)

theorem supNormIcc_shift (τ T h : ℝ) (u : ℝ → E) :
    supNormIcc (τ + h) T u = supNormIcc τ T (fun s ↦ u (s + h)) := by
  simp only [supNormIcc_def]; congr 1; ext y; constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨s - h, ⟨by linarith, by linarith⟩, by simp⟩
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩; exact ⟨s + h, ⟨by linarith, by linarith⟩, rfl⟩

/-- Time-$L^2$ norm $(\int_{[\tau, \tau + T]} \|u(s)\|_E^2\,ds)^{1/2}$. -/
def l2NormIcc (τ T : ℝ) (u : ℝ → E) : ℝ :=
  Real.sqrt (∫ s in Set.Icc τ (τ + T), ‖u s‖ ^ 2)

theorem l2NormIcc_def (τ T : ℝ) (u : ℝ → E) :
    l2NormIcc τ T u = Real.sqrt (∫ s in Set.Icc τ (τ + T), ‖u s‖ ^ 2) := by rfl
theorem l2NormIcc_nonneg (τ T : ℝ) (u : ℝ → E) : 0 ≤ l2NormIcc τ T u := Real.sqrt_nonneg _
theorem l2NormIcc_sq (τ T : ℝ) (u : ℝ → E) :
    l2NormIcc τ T u ^ 2 = ∫ s in Set.Icc τ (τ + T), ‖u s‖ ^ 2 :=
  Real.sq_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)

theorem l2NormIcc_eq_intervalIntegral {τ T : ℝ} (hT : 0 ≤ T) (u : ℝ → E) :
    l2NormIcc τ T u = Real.sqrt (∫ s in τ..(τ + T), ‖u s‖ ^ 2) := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    l2NormIcc_def]

theorem l2NormIcc_sq_eq_intervalIntegral {τ T : ℝ} (hT : 0 ≤ T) (u : ℝ → E) :
    l2NormIcc τ T u ^ 2 = ∫ s in τ..(τ + T), ‖u s‖ ^ 2 := by
  rw [l2NormIcc_sq, intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

theorem l2NormIcc_of_neg {τ T : ℝ} (hT : T < 0) (u : ℝ → E) : l2NormIcc τ T u = 0 := by
  simp [l2NormIcc_def, Set.Icc_eq_empty (by linarith : ¬ τ ≤ τ + T)]

theorem l2NormIcc_congr {τ T : ℝ} {u v : ℝ → E}
    (h : ∀ s ∈ Set.Icc τ (τ + T), u s = v s) : l2NormIcc τ T u = l2NormIcc τ T v := by
  rw [l2NormIcc_def, l2NormIcc_def]; congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by rw [h s hs]

@[simp, grind =] theorem l2NormIcc_zero (τ T : ℝ) : l2NormIcc τ T (0 : ℝ → E) = 0 := by
  simp [l2NormIcc_def]
@[simp, grind =] theorem l2NormIcc_neg (τ T : ℝ) (u : ℝ → E) :
    l2NormIcc τ T (-u) = l2NormIcc τ T u := by
  simp [l2NormIcc_def]

theorem l2NormIcc_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (τ T : ℝ) (c : 𝕜) (u : ℝ → E) :
    l2NormIcc τ T (fun s ↦ c • u s) = ‖c‖ * l2NormIcc τ T u := by
  simp only [l2NormIcc_def, norm_smul, mul_pow, integral_const_mul,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

/-- Control of `l2NormIcc` by $\sqrt{T}$ times `supNormIcc` on continuous functions. -/
theorem l2NormIcc_le_sqrt_mul_supNormIcc {τ T : ℝ} {u : ℝ → E}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) :
    l2NormIcc τ T u ≤ Real.sqrt T * supNormIcc τ T u := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [l2NormIcc_of_neg hT, Real.sqrt_eq_zero_of_nonpos hT.le, zero_mul]
  · have hle : ∫ s in Set.Icc τ (τ + T), ‖u s‖ ^ 2 ≤
        ∫ _ in Set.Icc τ (τ + T), supNormIcc τ T u ^ 2 :=
      setIntegral_mono_on (hu.norm.pow 2).integrableOn_Icc continuousOn_const.integrableOn_Icc
        measurableSet_Icc fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_supNormIcc hu hs) 2
    have hconst : ∫ _ in Set.Icc τ (τ + T), supNormIcc τ T u ^ 2 = T * supNormIcc τ T u ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
    rw [l2NormIcc_def]
    calc Real.sqrt (∫ s in Set.Icc τ (τ + T), ‖u s‖ ^ 2)
        ≤ Real.sqrt (T * supNormIcc τ T u ^ 2) := Real.sqrt_le_sqrt (hle.trans_eq hconst)
      _ = Real.sqrt T * supNormIcc τ T u := by
          rw [Real.sqrt_mul hT, Real.sqrt_sq (supNormIcc_nonneg τ T u)]

private theorem cauchy_schwarz_continuousOn_Icc {τ T : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc τ (τ + T))) (hg : ContinuousOn g (Set.Icc τ (τ + T))) :
    (∫ s in Set.Icc τ (τ + T), f s * g s) ≤
      Real.sqrt (∫ s in Set.Icc τ (τ + T), f s ^ 2) *
        Real.sqrt (∫ s in Set.Icc τ (τ + T), g s ^ 2) := by
  set Iff := ∫ s in Set.Icc τ (τ + T), f s ^ 2
  set Igg := ∫ s in Set.Icc τ (τ + T), g s ^ 2
  set Ifg := ∫ s in Set.Icc τ (τ + T), f s * g s
  have hIff : 0 ≤ Iff := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hIgg : 0 ≤ Igg := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * Iff - 2 * t * Ifg + Igg := by
    have h1 : IntegrableOn (fun s ↦ t ^ 2 * f s ^ 2) (Set.Icc τ (τ + T)) :=
      ((hf.pow 2).const_mul (t ^ 2)).integrableOn_Icc
    have h2 : IntegrableOn (fun s ↦ 2 * t * (f s * g s)) (Set.Icc τ (τ + T)) :=
      ((hf.mul hg).const_mul (2 * t)).integrableOn_Icc
    have h12 : IntegrableOn (fun s ↦ t ^ 2 * f s ^ 2 - 2 * t * (f s * g s))
        (Set.Icc τ (τ + T)) :=
      (((hf.pow 2).const_mul (t ^ 2)).sub ((hf.mul hg).const_mul (2 * t))).integrableOn_Icc
    have h3 : IntegrableOn (fun s ↦ g s ^ 2) (Set.Icc τ (τ + T)) := (hg.pow 2).integrableOn_Icc
    have hnn : 0 ≤ ∫ s in Set.Icc τ (τ + T), (t * f s - g s) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    have hexp :
        ∫ s in Set.Icc τ (τ + T), (t * f s - g s) ^ 2 = t ^ 2 * Iff - 2 * t * Ifg + Igg := by
      calc ∫ s in Set.Icc τ (τ + T), (t * f s - g s) ^ 2
          = ∫ s in Set.Icc τ (τ + T),
              ((t ^ 2 * f s ^ 2 - 2 * t * (f s * g s)) + g s ^ 2) := by
            congr 1; funext s; ring
        _ = (∫ s in Set.Icc τ (τ + T), (t ^ 2 * f s ^ 2 - 2 * t * (f s * g s))) + Igg :=
            integral_add h12 h3
        _ = (∫ s in Set.Icc τ (τ + T), t ^ 2 * f s ^ 2) -
              (∫ s in Set.Icc τ (τ + T), 2 * t * (f s * g s)) + Igg := by
            rw [integral_sub h1 h2]
        _ = t ^ 2 * Iff - 2 * t * Ifg + Igg := by
            rw [integral_const_mul, integral_const_mul]
    linarith
  have hdisc : Ifg ^ 2 ≤ Iff * Igg := by
    rcases eq_or_lt_of_le hIff with h0 | hpos
    · have hzero : Ifg = 0 := by
        by_contra hne
        have hq := hquad ((Igg + 1) / (2 * Ifg))
        rw [← h0, mul_zero, zero_sub] at hq
        have hcalc : 2 * ((Igg + 1) / (2 * Ifg)) * Ifg = Igg + 1 := by field_simp
        linarith
      rw [hzero, sq, zero_mul]; exact mul_nonneg hIff hIgg
    · have hq := hquad (Ifg / Iff)
      have hcalc : (Ifg / Iff) ^ 2 * Iff - 2 * (Ifg / Iff) * Ifg + Igg =
          (Iff * Igg - Ifg ^ 2) / Iff := by field_simp; ring
      rw [hcalc] at hq
      have hnum : 0 ≤ Iff * Igg - Ifg ^ 2 :=
        (div_nonneg_iff.mp hq).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le.2 hpos))
      linarith
  calc Ifg ≤ Real.sqrt (Ifg ^ 2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self Ifg
    _ ≤ Real.sqrt (Iff * Igg) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt Iff * Real.sqrt Igg := Real.sqrt_mul hIff Igg

/-- Minkowski triangle inequality for `l2NormIcc` on continuous functions. -/
theorem l2NormIcc_add_le {τ T : ℝ} {u v : ℝ → E}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T))) :
    l2NormIcc τ T (fun s ↦ u s + v s) ≤ l2NormIcc τ T u + l2NormIcc τ T v := by
  have hint_u : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Set.Icc τ (τ + T)) :=
    (hu.norm.pow 2).integrableOn_Icc
  have hint_v : IntegrableOn (fun s ↦ ‖v s‖ ^ 2) (Set.Icc τ (τ + T)) :=
    (hv.norm.pow 2).integrableOn_Icc
  have hint_2uv : IntegrableOn (fun s ↦ 2 * (‖u s‖ * ‖v s‖)) (Set.Icc τ (τ + T)) :=
    ((hu.norm.mul hv.norm).const_mul 2).integrableOn_Icc
  have hint_u2uv : IntegrableOn (fun s ↦ ‖u s‖ ^ 2 + 2 * (‖u s‖ * ‖v s‖)) (Set.Icc τ (τ + T)) :=
    ((hu.norm.pow 2).add ((hu.norm.mul hv.norm).const_mul 2)).integrableOn_Icc
  have hmono : ∫ s in Set.Icc τ (τ + T), ‖u s + v s‖ ^ 2 ≤
      ∫ s in Set.Icc τ (τ + T), (‖u s‖ + ‖v s‖) ^ 2 :=
    setIntegral_mono_on ((hu.add hv).norm.pow 2).integrableOn_Icc
      ((hu.norm.add hv.norm).pow 2).integrableOn_Icc measurableSet_Icc fun s _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u s) (v s)) 2
  have hexp : ∫ s in Set.Icc τ (τ + T), (‖u s‖ + ‖v s‖) ^ 2 =
      (∫ s in Set.Icc τ (τ + T), ‖u s‖ ^ 2) +
        2 * (∫ s in Set.Icc τ (τ + T), ‖u s‖ * ‖v s‖) +
        (∫ s in Set.Icc τ (τ + T), ‖v s‖ ^ 2) := by
    calc ∫ s in Set.Icc τ (τ + T), (‖u s‖ + ‖v s‖) ^ 2
        = ∫ s in Set.Icc τ (τ + T), ((‖u s‖ ^ 2 + 2 * (‖u s‖ * ‖v s‖)) + ‖v s‖ ^ 2) := by
          congr 1; funext s; ring
      _ = (∫ s in Set.Icc τ (τ + T), (‖u s‖ ^ 2 + 2 * (‖u s‖ * ‖v s‖))) +
            (∫ s in Set.Icc τ (τ + T), ‖v s‖ ^ 2) := integral_add hint_u2uv hint_v
      _ = (∫ s in Set.Icc τ (τ + T), ‖u s‖ ^ 2) +
            (∫ s in Set.Icc τ (τ + T), 2 * (‖u s‖ * ‖v s‖)) +
            (∫ s in Set.Icc τ (τ + T), ‖v s‖ ^ 2) := by rw [integral_add hint_u hint_2uv]
      _ = _ := by rw [integral_const_mul]
  have hcs : (∫ s in Set.Icc τ (τ + T), ‖u s‖ * ‖v s‖) ≤ l2NormIcc τ T u * l2NormIcc τ T v := by
    simpa only [← l2NormIcc_def] using cauchy_schwarz_continuousOn_Icc hu.norm hv.norm
  have hsq : l2NormIcc τ T (fun s ↦ u s + v s) ^ 2 ≤ (l2NormIcc τ T u + l2NormIcc τ T v) ^ 2 := by
    rw [l2NormIcc_sq, add_sq, l2NormIcc_sq, l2NormIcc_sq]; linarith [hmono.trans_eq hexp]
  exact (pow_le_pow_iff_left₀ (l2NormIcc_nonneg _ _ _)
    (add_nonneg (l2NormIcc_nonneg _ _ _) (l2NormIcc_nonneg _ _ _)) two_ne_zero).1 hsq

theorem l2NormIcc_sub_le {τ T : ℝ} {u v : ℝ → E}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T))) :
    l2NormIcc τ T (fun s ↦ u s - v s) ≤ l2NormIcc τ T u + l2NormIcc τ T v := by
  simpa only [sub_eq_add_neg, ← Pi.neg_apply, l2NormIcc_neg] using l2NormIcc_add_le hu hv.neg

theorem l2NormIcc_mono_right {τ T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) {u : ℝ → E}
    (hu : ContinuousOn u (Set.Icc τ (τ + T₂))) :
    l2NormIcc τ T₁ u ≤ l2NormIcc τ T₂ u := by
  rw [l2NormIcc_def, l2NormIcc_def]
  exact Real.sqrt_le_sqrt <| setIntegral_mono_set (hu.norm.pow 2).integrableOn_Icc
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall (Set.Icc_subset_Icc_right (by linarith)))

theorem l2NormIcc_shift (τ T h : ℝ) (u : ℝ → E) :
    l2NormIcc (τ + h) T u = l2NormIcc τ T (fun s ↦ u (s + h)) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [l2NormIcc_of_neg hT, l2NormIcc_of_neg hT]
  · rw [l2NormIcc_eq_intervalIntegral hT, l2NormIcc_eq_intervalIntegral hT]
    congr 1; rw [show τ + h + T = (τ + T) + h by ring]
    exact (intervalIntegral.integral_comp_add_right (fun s ↦ ‖u s‖ ^ 2) h).symm

/-- Combined space-time norm $\|u\|_{Y_{\tau, T}} = \sup_{s \in [\tau, \tau + T]} \|u(s)\| +
(\int_{[\tau, \tau + T]} \|u(s)\|^2\,ds)^{1/2}$. -/
def yNorm (τ T : ℝ) (u : ℝ → E) : ℝ := supNormIcc τ T u + l2NormIcc τ T u

theorem yNorm_def (τ T : ℝ) (u : ℝ → E) :
    yNorm τ T u = supNormIcc τ T u + l2NormIcc τ T u := by rfl
theorem yNorm_nonneg (τ T : ℝ) (u : ℝ → E) : 0 ≤ yNorm τ T u :=
  add_nonneg (supNormIcc_nonneg τ T u) (l2NormIcc_nonneg τ T u)
theorem supNormIcc_le_yNorm (τ T : ℝ) (u : ℝ → E) : supNormIcc τ T u ≤ yNorm τ T u :=
  le_add_of_nonneg_right (l2NormIcc_nonneg τ T u)
theorem l2NormIcc_le_yNorm (τ T : ℝ) (u : ℝ → E) : l2NormIcc τ T u ≤ yNorm τ T u :=
  le_add_of_nonneg_left (supNormIcc_nonneg τ T u)
theorem norm_le_yNorm {τ T : ℝ} {u : ℝ → E} (hu : ContinuousOn u (Set.Icc τ (τ + T)))
    {s : ℝ} (hs : s ∈ Set.Icc τ (τ + T)) : ‖u s‖ ≤ yNorm τ T u :=
  (norm_le_supNormIcc hu hs).trans (supNormIcc_le_yNorm τ T u)

theorem yNorm_le_one_add_sqrt_mul_supNormIcc {τ T : ℝ} {u : ℝ → E}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) :
    yNorm τ T u ≤ (1 + Real.sqrt T) * supNormIcc τ T u := by
  rw [yNorm_def, add_mul, one_mul]
  exact add_le_add le_rfl (l2NormIcc_le_sqrt_mul_supNormIcc hu)

theorem yNorm_congr {τ T : ℝ} {u v : ℝ → E}
    (h : ∀ s ∈ Set.Icc τ (τ + T), u s = v s) : yNorm τ T u = yNorm τ T v := by
  rw [yNorm_def, yNorm_def, supNormIcc_congr h, l2NormIcc_congr h]
@[simp, grind =] theorem yNorm_zero (τ T : ℝ) : yNorm τ T (0 : ℝ → E) = 0 := by simp [yNorm_def]
@[simp, grind =] theorem yNorm_neg (τ T : ℝ) (u : ℝ → E) : yNorm τ T (-u) = yNorm τ T u := by
  simp [yNorm_def]

theorem yNorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (τ T : ℝ) (c : 𝕜) (u : ℝ → E) :
    yNorm τ T (fun s ↦ c • u s) = ‖c‖ * yNorm τ T u := by
  rw [yNorm_def, supNormIcc_smul, l2NormIcc_smul, ← mul_add, ← yNorm_def]

theorem yNorm_add_le {τ T : ℝ} {u v : ℝ → E}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T))) :
    yNorm τ T (fun s ↦ u s + v s) ≤ yNorm τ T u + yNorm τ T v := by
  rw [yNorm_def, yNorm_def, yNorm_def]
  linarith [supNormIcc_add_le hu hv, l2NormIcc_add_le hu hv]

theorem yNorm_sub_le {τ T : ℝ} {u v : ℝ → E}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (hv : ContinuousOn v (Set.Icc τ (τ + T))) :
    yNorm τ T (fun s ↦ u s - v s) ≤ yNorm τ T u + yNorm τ T v := by
  simpa only [sub_eq_add_neg, ← Pi.neg_apply, yNorm_neg] using yNorm_add_le hu hv.neg

theorem yNorm_shift (τ T h : ℝ) (u : ℝ → E) :
    yNorm (τ + h) T u = yNorm τ T (fun s ↦ u (s + h)) := by
  rw [yNorm_def, yNorm_def, supNormIcc_shift, l2NormIcc_shift]

theorem yNorm_mono_right {τ T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) {u : ℝ → E}
    (hu : ContinuousOn u (Set.Icc τ (τ + T₂))) :
    yNorm τ T₁ u ≤ yNorm τ T₂ u :=
  add_le_add (supNormIcc_mono_right hT hu) (l2NormIcc_mono_right hT hu)

end SpaceTimeNorms

/-- Continuous trajectories on $[\tau, \tau + T]$ valued in $E$, equipped with the exact
space-time norm `yNorm`. -/
@[ext]
structure YSpace (τ T : ℝ) (E : Type*) [NormedAddCommGroup E] where
  /-- The underlying continuous map on the compact interval $[\tau, \tau + T]$. -/
  toContinuousMap : C(Set.Icc τ (τ + T), E)

namespace YSpace

variable {τ T : ℝ} {E : Type*} [NormedAddCommGroup E]

/-- Zero-extension of a `YSpace τ T E` element from $[\tau, \tau + T]$ to $\mathbb{R}$. -/
def extend (u : YSpace τ T E) (s : ℝ) : E := by
  classical
  exact if hs : s ∈ Set.Icc τ (τ + T) then u.toContinuousMap ⟨s, hs⟩ else 0

@[simp, grind =] theorem extend_of_mem (u : YSpace τ T E) {s : ℝ} (hs : s ∈ Set.Icc τ (τ + T)) :
    u.extend s = u.toContinuousMap ⟨s, hs⟩ := by classical simp [extend, hs]
@[simp, grind =] theorem extend_of_not_mem (u : YSpace τ T E) {s : ℝ}
    (hs : s ∉ Set.Icc τ (τ + T)) : u.extend s = 0 := by classical simp [extend, hs]

theorem continuousOn_extend (u : YSpace τ T E) : ContinuousOn u.extend (Set.Icc τ (τ + T)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert u.toContinuousMap.continuous using 1
  funext s; exact extend_of_mem u s.2

/-- Construct a `YSpace τ T E` element from a function continuous on $[\tau, \tau + T]$. -/
def ofContinuousOn {u : ℝ → E} (hu : ContinuousOn u (Set.Icc τ (τ + T))) : YSpace τ T E :=
  ⟨⟨fun s ↦ u s.1, continuousOn_iff_continuous_domRestrict.1 hu⟩⟩

@[simp, grind =] theorem ofContinuousOn_apply {u : ℝ → E}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) (s : Set.Icc τ (τ + T)) :
    (ofContinuousOn hu).toContinuousMap s = u s.1 := by rfl

instance instZero : Zero (YSpace τ T E) := ⟨⟨0⟩⟩
instance instAdd : Add (YSpace τ T E) := ⟨fun u v ↦ ⟨u.toContinuousMap + v.toContinuousMap⟩⟩
instance instNeg : Neg (YSpace τ T E) := ⟨fun u ↦ ⟨-u.toContinuousMap⟩⟩
instance instSub : Sub (YSpace τ T E) := ⟨fun u v ↦ ⟨u.toContinuousMap - v.toContinuousMap⟩⟩
instance instSMulNat : SMul ℕ (YSpace τ T E) := ⟨fun n u ↦ ⟨n • u.toContinuousMap⟩⟩
instance instSMulInt : SMul ℤ (YSpace τ T E) := ⟨fun n u ↦ ⟨n • u.toContinuousMap⟩⟩

@[simp, grind =] theorem toContinuousMap_zero : (0 : YSpace τ T E).toContinuousMap = 0 := by rfl
@[simp, grind =] theorem toContinuousMap_add (u v : YSpace τ T E) :
    (u + v).toContinuousMap = u.toContinuousMap + v.toContinuousMap := by rfl
@[simp, grind =] theorem toContinuousMap_neg (u : YSpace τ T E) :
    (-u).toContinuousMap = -u.toContinuousMap := by rfl
@[simp, grind =] theorem toContinuousMap_sub (u v : YSpace τ T E) :
    (u - v).toContinuousMap = u.toContinuousMap - v.toContinuousMap := by rfl

instance instAddCommGroup : AddCommGroup (YSpace τ T E) :=
  Function.Injective.addCommGroup toContinuousMap (fun _ _ h ↦ YSpace.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instNorm : Norm (YSpace τ T E) := ⟨fun u ↦ yNorm τ T u.extend⟩

@[grind =] theorem norm_eq (u : YSpace τ T E) : ‖u‖ = yNorm τ T u.extend := by rfl
@[simp, grind =] theorem norm_ofContinuousOn {u : ℝ → E}
    (hu : ContinuousOn u (Set.Icc τ (τ + T))) :
    ‖ofContinuousOn hu‖ = yNorm τ T u :=
  yNorm_congr fun s hs ↦ by simp [extend_of_mem _ hs]

private theorem extend_add (u v : YSpace τ T E) (s : ℝ) :
    (u + v).extend s = u.extend s + v.extend s := by
  by_cases hs : s ∈ Set.Icc τ (τ + T) <;> simp [hs]
private theorem extend_neg (u : YSpace τ T E) (s : ℝ) :
    (-u).extend s = -u.extend s := by by_cases hs : s ∈ Set.Icc τ (τ + T) <;> simp [hs]
private theorem extend_zero (s : ℝ) :
    (0 : YSpace τ T E).extend s = 0 := by by_cases hs : s ∈ Set.Icc τ (τ + T) <;> simp [hs]

instance instNormedAddCommGroup : NormedAddCommGroup (YSpace τ T E) where
  dist u v := ‖-u + v‖
  dist_self u := by
    change yNorm τ T (-u + u).extend = 0
    rw [neg_add_cancel]
    exact (yNorm_congr fun s _ ↦ extend_zero s).trans (yNorm_zero τ T)
  dist_comm u v := by
    change yNorm τ T (-u + v).extend = yNorm τ T (-v + u).extend
    rw [show (-v + u : YSpace τ T E) = -(-u + v) by abel]
    exact (yNorm_neg τ T (-u + v).extend).symm.trans
      (yNorm_congr fun s _ ↦ (extend_neg (-u + v) s).symm)
  dist_triangle u v w := by
    change yNorm τ T (-u + w).extend ≤ yNorm τ T (-u + v).extend + yNorm τ T (-v + w).extend
    rw [show (-u + w : YSpace τ T E) = (-u + v) + (-v + w) by abel]
    exact (yNorm_congr fun s _ ↦ extend_add (-u + v) (-v + w) s).le.trans
      (yNorm_add_le (continuousOn_extend _) (continuousOn_extend _))
  eq_of_dist_eq_zero {u v} h := by
    change yNorm τ T (-u + v).extend = 0 at h
    ext s
    have hle : ‖(-u + v).toContinuousMap s‖ ≤ 0 := by
      calc ‖(-u + v).toContinuousMap s‖
          = ‖(-u + v).extend s.1‖ := by rw [extend_of_mem _ s.2]
        _ ≤ yNorm τ T (-u + v).extend := norm_le_yNorm (continuousOn_extend _) s.2
        _ = 0 := h
    have h0 := norm_le_zero_iff.1 hle
    simp only [toContinuousMap_add, toContinuousMap_neg, ContinuousMap.add_apply,
      ContinuousMap.neg_apply, neg_add_eq_zero] at h0
    exact h0
  dist_eq _ _ := rfl

section ScalarModule

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]

instance instSMul : SMul 𝕜 (YSpace τ T E) := ⟨fun c u ↦ ⟨c • u.toContinuousMap⟩⟩
@[simp, grind =] theorem toContinuousMap_smul (c : 𝕜) (u : YSpace τ T E) :
    (c • u).toContinuousMap = c • u.toContinuousMap := by rfl

instance instModule : Module 𝕜 (YSpace τ T E) :=
  Function.Injective.module 𝕜 ⟨⟨toContinuousMap, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ YSpace.ext h) (fun _ _ ↦ rfl)

instance instNormedSpace : NormedSpace 𝕜 (YSpace τ T E) where
  norm_smul_le c u := by
    change yNorm τ T (c • u).extend ≤ ‖c‖ * yNorm τ T u.extend
    have hext : ∀ s ∈ Set.Icc τ (τ + T), (c • u).extend s = c • u.extend s := fun s hs ↦ by
      simp [hs]
    rw [yNorm_congr hext, yNorm_smul]

end ScalarModule

theorem norm_toContinuousMap_eq_supNormIcc (u : YSpace τ T E) :
    ‖u.toContinuousMap‖ = supNormIcc τ T u.extend := by
  refine le_antisymm ?_ ?_
  · exact (ContinuousMap.norm_le _ (supNormIcc_nonneg τ T u.extend)).2 fun s ↦ by
      rw [← extend_of_mem u s.2]; exact norm_le_supNormIcc u.continuousOn_extend s.2
  · exact supNormIcc_le (norm_nonneg u.toContinuousMap) fun s hs ↦ by
      rw [extend_of_mem u hs]; exact u.toContinuousMap.norm_coe_le_norm ⟨s, hs⟩

theorem eval_norm_le (u : YSpace τ T E) (s : Set.Icc τ (τ + T)) :
    ‖u.toContinuousMap s‖ ≤ ‖u‖ := by
  rw [← extend_of_mem u s.2, norm_eq]; exact norm_le_yNorm u.continuousOn_extend s.2

theorem norm_le_one_add_sqrt_mul_sup (u : YSpace τ T E) :
    ‖u‖ ≤ (1 + Real.sqrt T) * ‖u.toContinuousMap‖ := by
  rw [norm_eq, norm_toContinuousMap_eq_supNormIcc]
  exact yNorm_le_one_add_sqrt_mul_supNormIcc u.continuousOn_extend

theorem norm_toContinuousMap_le_norm (u : YSpace τ T E) : ‖u.toContinuousMap‖ ≤ ‖u‖ := by
  rw [norm_toContinuousMap_eq_supNormIcc, norm_eq]; exact supNormIcc_le_yNorm τ T u.extend

/-- Uniform equivalence identifying `YSpace τ T E` with $C([\tau, \tau + T]; E)$. -/
def uniformEquivContinuousMap : YSpace τ T E ≃ᵤ C(Set.Icc τ (τ + T), E) where
  toFun := toContinuousMap
  invFun := YSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  uniformContinuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      simpa only [toContinuousMap_sub] using
        norm_toContinuousMap_le_norm (u - v)).uniformContinuous
  uniformContinuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (1 + Real.sqrt T)) fun f g ↦ by
      rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
      simpa only [toContinuousMap_sub] using
        norm_le_one_add_sqrt_mul_sup (YSpace.mk f - YSpace.mk g)).uniformContinuous

/-- Completeness of the Banach space `YSpace τ T E` whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (YSpace τ T E) :=
  (uniformEquivContinuousMap (τ := τ) (T := T) (E := E)).completeSpace_iff.2 inferInstance

end YSpace

/-! ### Local and global asymptotic stability predicates -/

section Stability

variable {X : Type*} [NormedAddCommGroup X]

/-- Local asymptotic stability of a trajectory $\tilde{u}$ with respect to a solution relation
`IsSol`: there exists $\delta > 0$ such that every solution $u$ starting within $\delta$ of
$\tilde{u}(0)$ converges to $\tilde{u}$ as $t \to \infty$. -/
def IsLocallyStable (IsSol : X → (ℝ → X) → Prop) (uTilde : ℝ → X) : Prop :=
  ∃ δ > 0, ∀ (u₀ : X) (u : ℝ → X),
    ‖u₀ - uTilde 0‖ ≤ δ → IsSol u₀ u →
      Tendsto (fun t ↦ ‖u t - uTilde t‖) atTop (nhds 0)

@[simp, grind =] theorem isLocallyStable_iff (IsSol : X → (ℝ → X) → Prop) (uTilde : ℝ → X) :
    IsLocallyStable IsSol uTilde ↔
      ∃ δ > 0, ∀ (u₀ : X) (u : ℝ → X),
        ‖u₀ - uTilde 0‖ ≤ δ → IsSol u₀ u →
          Tendsto (fun t ↦ ‖u t - uTilde t‖) atTop (nhds 0) := by rfl

/-- Strict-inequality formulation equivalent to `IsLocallyStable`. -/
theorem isLocallyStable_iff_exists_lt (IsSol : X → (ℝ → X) → Prop) (uTilde : ℝ → X) :
    IsLocallyStable IsSol uTilde ↔
      ∃ δ > 0, ∀ (u₀ : X) (u : ℝ → X),
        ‖u₀ - uTilde 0‖ < δ → IsSol u₀ u →
          Tendsto (fun t ↦ ‖u t - uTilde t‖) atTop (nhds 0) := by
  constructor
  · rintro ⟨δ, hδ, h⟩; exact ⟨δ, hδ, fun u₀ u hlt hsol ↦ h u₀ u hlt.le hsol⟩
  · rintro ⟨δ, hδ, h⟩; exact ⟨δ / 2, half_pos hδ, fun u₀ u hle hsol ↦ h u₀ u (by linarith) hsol⟩

/-- Construct `IsLocallyStable` from a strict-inequality neighborhood. -/
theorem isLocallyStable_of_exists_lt {IsSol : X → (ℝ → X) → Prop} {uTilde : ℝ → X}
    (h : ∃ δ > 0, ∀ (u₀ : X) (u : ℝ → X),
      ‖u₀ - uTilde 0‖ < δ → IsSol u₀ u →
        Tendsto (fun t ↦ ‖u t - uTilde t‖) atTop (nhds 0)) :
    IsLocallyStable IsSol uTilde :=
  (isLocallyStable_iff_exists_lt IsSol uTilde).2 h

/-- Global asymptotic stability of a trajectory $\tilde{u}$ with respect to a solution relation
`IsSol`: every solution $u$ generated by any initial datum $u_0 \in X$ converges to $\tilde{u}$
as $t \to \infty$. -/
def IsGloballyStable (IsSol : X → (ℝ → X) → Prop) (uTilde : ℝ → X) : Prop :=
  ∀ (u₀ : X) (u : ℝ → X),
    IsSol u₀ u → Tendsto (fun t ↦ ‖u t - uTilde t‖) atTop (nhds 0)

@[simp, grind =] theorem isGloballyStable_iff (IsSol : X → (ℝ → X) → Prop) (uTilde : ℝ → X) :
    IsGloballyStable IsSol uTilde ↔
      ∀ (u₀ : X) (u : ℝ → X),
        IsSol u₀ u → Tendsto (fun t ↦ ‖u t - uTilde t‖) atTop (nhds 0) := by rfl

/-- Every globally stable trajectory is locally stable. -/
theorem IsGloballyStable.isLocallyStable {IsSol : X → (ℝ → X) → Prop} {uTilde : ℝ → X}
    (h : IsGloballyStable IsSol uTilde) : IsLocallyStable IsSol uTilde :=
  ⟨1, zero_lt_one, fun u₀ u _ hsol ↦ h u₀ u hsol⟩

end Stability

end Papers.arxiv_2607_23431
