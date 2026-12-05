module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Pocrnic, Danial Motlagh, "Improved
   constant factors for qubitized Hamiltonian simulation", arXiv:2608.02734,
   https://arxiv.org/abs/2608.02734. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_02734.Defs

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Bessel Function Series, Jacobi--Anger Expansion, and Circle Integral

This module develops the power series, real-valuedness, Jacobi--Anger expansion, and shifted
circle integral representation of integer-order Bessel functions `Complex.besselJ`:

* `hasSum_besselJ_nat`, `besselJReal`, `ofReal_besselJReal`, `hasSum_besselJReal`;
* `norm_besselJ_nat_le_crude`, `summable_norm_besselJ_nat`, `summable_norm_besselJ_int`;
* `hasSum_jacobiAnger_cos`, `hasSum_jacobiAnger_chebyshev`, `jacobiAnger_tail_eq`,
  `jacobiAnger_neg_tail_eq`;
* `besselJ_eq_circleIntegral`, `norm_besselJ_nat_le_one`, `pi_mul_besselJReal_eq_re_integral`.
-/

public section

open Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Papers.arxiv_2608_02734

/-! ### Power Series and Real-Valuedness of $J_k$ -/

/-- The real value of $J_k(x)$ for $k \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
noncomputable def besselJReal (k : ℕ) (x : ℝ) : ℝ :=
  (Complex.besselJ (k : ℂ) (x : ℂ)).re

/-- Power series expansion of $J_k(z)$ for natural order $k \in \mathbb{N}$. -/
theorem hasSum_besselJ_nat (k : ℕ) (z : ℂ) :
    HasSum (fun m : ℕ => (-1 : ℂ) ^ m * (z / 2) ^ (2 * m + k) / ((m ! : ℂ) * ((m + k)! : ℂ)))
      (Complex.besselJ (k : ℂ) z) := by
  have h0 := Complex.hasSum_regularizedHGFun (a := (0 : Multiset ℂ)) (b := {(k : ℂ) + 1})
    (by simp) (-(z / 2) ^ 2)
  have h1 := h0.mul_left ((z / 2) ^ k)
  have hdef : Complex.besselJ (k : ℂ) z =
      (z / 2) ^ k * Complex.regularizedHGFun 0 {(k : ℂ) + 1} (-(z / 2) ^ 2) := by
    rw [Complex.besselJ_def]
    dsimp only
    rw [Complex.cpow_natCast]
  rw [hdef]
  refine h1.congr_fun fun m => ?_
  rw [Complex.regularizedHGFunCoeff_zero_singleton]
  have hgam : Complex.Gamma ((k : ℂ) + 1 + (m : ℂ)) = ((m + k)! : ℂ) := by
    have : (k : ℂ) + 1 + (m : ℂ) = ((m + k : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [this, Complex.Gamma_nat_eq_factorial]
  rw [hgam]
  have hpow : (-(z / 2) ^ 2) ^ m = (-1 : ℂ) ^ m * (z / 2) ^ (2 * m) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm 2 m]
  rw [hpow]
  have hpow2 : (z / 2) ^ (2 * m + k) = (z / 2) ^ k * (z / 2) ^ (2 * m) := by
    rw [← pow_add, add_comm]
  rw [hpow2]
  ring

/-- For natural order $k$ and real argument $x$, $J_k(x)$ is real. -/
theorem besselJ_nat_ofReal_im (k : ℕ) (x : ℝ) : (Complex.besselJ (k : ℂ) (x : ℂ)).im = 0 := by
  have h := Complex.imCLM.hasSum (hasSum_besselJ_nat k (x : ℂ))
  have hzero : (fun m : ℕ =>
      Complex.imCLM ((-1 : ℂ) ^ m * ((x : ℂ) / 2) ^ (2 * m + k) /
        ((m ! : ℂ) * ((m + k)! : ℂ)))) = fun _ => (0 : ℝ) := by
    funext m
    have hreal : ((-1 : ℂ) ^ m * ((x : ℂ) / 2) ^ (2 * m + k) / ((m ! : ℂ) * ((m + k)! : ℂ))) =
        (((-1 : ℝ) ^ m * (x / 2) ^ (2 * m + k) / ((m ! : ℝ) * ((m + k)! : ℝ)) : ℝ) : ℂ) := by
      push_cast
      rfl
    change (Complex.im _) = 0
    rw [hreal, Complex.ofReal_im]
  rw [hzero] at h
  exact h.unique hasSum_zero

/-- Casting `besselJReal k x` to `ℂ` recovers `Complex.besselJ k x`. -/
@[norm_cast]
theorem ofReal_besselJReal (k : ℕ) (x : ℝ) :
    (besselJReal k x : ℂ) = Complex.besselJ (k : ℂ) (x : ℂ) := by
  apply Complex.ext
  · simp [besselJReal]
  · simp [besselJ_nat_ofReal_im]

/-- Real power series for `besselJReal k x`. -/
theorem hasSum_besselJReal (k : ℕ) (x : ℝ) :
    HasSum (fun m : ℕ => (-1 : ℝ) ^ m * (x / 2) ^ (2 * m + k) / ((m ! : ℝ) * ((m + k)! : ℝ)))
      (besselJReal k x) := by
  have h := Complex.reCLM.hasSum (hasSum_besselJ_nat k (x : ℂ))
  refine h.congr_fun fun m => ?_
  have hreal : ((-1 : ℂ) ^ m * ((x : ℂ) / 2) ^ (2 * m + k) / ((m ! : ℂ) * ((m + k)! : ℂ))) =
      (((-1 : ℝ) ^ m * (x / 2) ^ (2 * m + k) / ((m ! : ℝ) * ((m + k)! : ℝ)) : ℝ) : ℂ) := by
    push_cast
    rfl
  change _ = Complex.re _
  rw [hreal, Complex.ofReal_re]

/-- Crude global bound $|J_k(x)| \le \frac{(|x|/2)^k}{k!} e^{(x/2)^2}$ from the power series. -/
theorem norm_besselJ_nat_le_crude (k : ℕ) (x : ℝ) :
    ‖Complex.besselJ (k : ℂ) (x : ℂ)‖ ≤ (|x| / 2) ^ k / (k ! : ℝ) * Real.exp ((x / 2) ^ 2) := by
  have hsum := hasSum_besselJ_nat k (x : ℂ)
  have hexp0 : HasSum (fun m : ℕ => ((x / 2) ^ 2) ^ m / (m ! : ℝ)) (Real.exp ((x / 2) ^ 2)) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ((x / 2) ^ 2))
  have hexp : HasSum (fun m : ℕ =>
      (|x| / 2) ^ k / (k ! : ℝ) * (((x / 2) ^ 2) ^ m / (m ! : ℝ)))
      ((|x| / 2) ^ k / (k ! : ℝ) * Real.exp ((x / 2) ^ 2)) :=
    hexp0.mul_left ((|x| / 2) ^ k / (k ! : ℝ))
  have hle : ∀ m : ℕ,
      ‖(-1 : ℂ) ^ m * ((x : ℂ) / 2) ^ (2 * m + k) / ((m ! : ℂ) * ((m + k)! : ℂ))‖ ≤
        (|x| / 2) ^ k / (k ! : ℝ) * (((x / 2) ^ 2) ^ m / (m ! : ℝ)) := by
    intro m
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
      Complex.norm_natCast, Complex.norm_natCast]
    have hfac : (k ! : ℝ) ≤ ((m + k)! : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_left k m)
    have hpow : (|x| / 2) ^ (2 * m + k) = (|x| / 2) ^ k * ((x / 2) ^ 2) ^ m := by
      rw [pow_add, mul_comm, pow_mul]
      congr 2
      rw [div_pow, div_pow, sq_abs]
    rw [hpow]
    have hpos1 : (0 : ℝ) < (m ! : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (k ! : ℝ) := by positivity
    calc
      (|x| / 2) ^ k * ((x / 2) ^ 2) ^ m / ((m ! : ℝ) * ((m + k)! : ℝ))
          ≤ (|x| / 2) ^ k * ((x / 2) ^ 2) ^ m / ((m ! : ℝ) * (k ! : ℝ)) := by
            gcongr
      _ = (|x| / 2) ^ k / (k ! : ℝ) * (((x / 2) ^ 2) ^ m / (m ! : ℝ)) := by
            ring
  have hnorm_sum : Summable (fun m : ℕ =>
      ‖(-1 : ℂ) ^ m * ((x : ℂ) / 2) ^ (2 * m + k) / ((m ! : ℂ) * ((m + k)! : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hexp.summable
  calc
    ‖Complex.besselJ (k : ℂ) (x : ℂ)‖ = ‖∑' m, (-1 : ℂ) ^ m * ((x : ℂ) / 2) ^ (2 * m + k) /
        ((m ! : ℂ) * ((m + k)! : ℂ))‖ := by rw [hsum.tsum_eq]
    _ ≤ ∑' m, ‖(-1 : ℂ) ^ m * ((x : ℂ) / 2) ^ (2 * m + k) / ((m ! : ℂ) * ((m + k)! : ℂ))‖ :=
      norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ _ := hasSum_le hle hnorm_sum.hasSum hexp

/-- Summability of $k \mapsto \|J_k(\tau)\|$ over $k \in \mathbb{N}$. -/
theorem summable_norm_besselJ_nat (τ : ℝ) :
    Summable (fun k : ℕ => ‖Complex.besselJ (k : ℂ) (τ : ℂ)‖) := by
  have hexp : Summable (fun k : ℕ => (|τ| / 2) ^ k / (k ! : ℝ) * Real.exp ((τ / 2) ^ 2)) :=
    (Real.summable_pow_div_factorial (|τ| / 2)).mul_right _
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_besselJ_nat_le_crude k τ)
    hexp

/-- Summability of $k \mapsto \|J_k(\tau)\|$ over $k \in \mathbb{Z}$. -/
theorem summable_norm_besselJ_int (τ : ℝ) :
    Summable (fun k : ℤ => ‖Complex.besselJ (k : ℂ) (τ : ℂ)‖) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa using summable_norm_besselJ_nat τ, ?_⟩
  refine (summable_norm_besselJ_nat τ).congr fun k => ?_
  have hneg := Complex.besselJ_neg_int (k : ℤ) (τ : ℂ)
  rw [Int.cast_natCast, zpow_natCast] at hneg
  simp only [Int.cast_neg, Int.cast_natCast]
  rw [hneg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-! ### Fourier Coefficients and the Jacobi--Anger Expansion -/

private theorem hasSum_integral_cexp_I_mul_cos_mul_cexp (τ : ℝ) (n : ℤ) :
    HasSum
      (fun k : ℕ => ((Complex.I * τ) ^ k / (k ! : ℂ)) *
        ∫ θ in -π..π, (Real.cos θ : ℂ) ^ k * Complex.exp (n * θ * Complex.I))
      (∫ θ in -π..π,
        Complex.exp (Complex.I * τ * Real.cos θ) * Complex.exp (n * θ * Complex.I)) := by
  have hF : ∀ k : ℕ, Continuous (fun θ : ℝ => ((Complex.I * τ) ^ k / (k ! : ℂ)) *
      ((Real.cos θ : ℂ) ^ k * Complex.exp (n * θ * Complex.I))) :=
    fun k => by fun_prop
  have hnorm : ∀ k : ℕ, ∀ θ ∈ Set.uIoc (-π) π,
      ‖((Complex.I * τ) ^ k / (k ! : ℂ)) *
        ((Real.cos θ : ℂ) ^ k * Complex.exp (n * θ * Complex.I))‖ ≤ |τ| ^ k / (k ! : ℝ) := by
    intro k θ _
    rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_natCast, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
    have hcexp : ‖Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have : (n : ℂ) * (θ : ℂ) * Complex.I = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hcexp, mul_one]
    have hcos : |Real.cos θ| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
    calc
      |τ| ^ k / (k ! : ℝ) * |Real.cos θ| ^ k ≤ |τ| ^ k / (k ! : ℝ) * 1 := by gcongr
      _ = |τ| ^ k / (k ! : ℝ) := mul_one _
  have hpt : ∀ θ ∈ Set.uIoc (-π) π,
      HasSum (fun k : ℕ => ((Complex.I * τ) ^ k / (k ! : ℂ)) *
        ((Real.cos θ : ℂ) ^ k * Complex.exp (n * θ * Complex.I)))
        (Complex.exp (Complex.I * τ * Real.cos θ) * Complex.exp (n * θ * Complex.I)) := by
    intro θ _
    have hexp : HasSum (fun k : ℕ => (Complex.I * τ * Real.cos θ) ^ k / (k ! : ℂ))
        (Complex.exp (Complex.I * τ * Real.cos θ)) := by
      simpa [Complex.exp_eq_exp_ℂ] using
        (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (Complex.I * τ * Real.cos θ))
    refine (hexp.mul_right _).congr_fun fun k => ?_
    rw [mul_pow]
    ring
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := -π) (b := π)
    (fun k _ => |τ| ^ k / (k ! : ℝ))
    (fun k => (hF k).aestronglyMeasurable)
    (fun k => ae_of_all _ fun θ hθ => hnorm k θ hθ)
    (ae_of_all _ fun _ _ => Real.summable_pow_div_factorial |τ|)
    intervalIntegrable_const
    (ae_of_all _ fun θ hθ => hpt θ hθ)
  refine hint.congr_fun fun k => ?_
  rw [intervalIntegral.integral_const_mul]

private theorem integral_cexp_I_mul_cos_mul_cexp_nat (τ : ℝ) (n : ℕ) :
    ∫ θ in -π..π, Complex.exp (Complex.I * τ * Real.cos θ) * Complex.exp ((n : ℂ) * θ * Complex.I) =
      2 * (π : ℂ) * Complex.I ^ n * Complex.besselJ (n : ℂ) (τ : ℂ) := by
  have h := hasSum_integral_cexp_I_mul_cos_mul_cexp τ (n : ℤ)
  have h' : HasSum (fun k : ℕ => ((Complex.I * τ) ^ k / (k ! : ℂ)) *
      ∑ m ∈ Finset.range (k + 1), (1 / 2 : ℂ) ^ k * (k.choose m : ℂ) *
        if 2 * (m : ℤ) - (k : ℤ) + (n : ℤ) = 0 then 2 * (π : ℂ) else 0)
      (∫ θ in -π..π, Complex.exp (Complex.I * τ * Real.cos θ) *
        Complex.exp ((n : ℂ) * θ * Complex.I)) := by
    have h1 := h.congr_fun fun k => by
      rw [TauCeti.integral_cos_pow_mul_cexp k (n : ℤ)]
    simpa only [Int.cast_natCast] using h1
  have hz : ∀ k ∉ Set.range (fun l : ℕ => 2 * l + n),
      ((Complex.I * τ) ^ k / (k ! : ℂ)) *
        (∑ m ∈ Finset.range (k + 1), (1 / 2 : ℂ) ^ k * (k.choose m : ℂ) *
          if 2 * (m : ℤ) - (k : ℤ) + (n : ℤ) = 0 then 2 * (π : ℂ) else 0) = 0 := by
    intro k hk
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => ?_)
    rw [ite_eq_right fun hm => hk ⟨m, by dsimp only; omega⟩, mul_zero]
  have hinj : Function.Injective (fun l : ℕ => 2 * l + n) := fun a b hab => by
    dsimp only at hab; omega
  rw [← hinj.hasSum_iff hz] at h'
  refine h'.unique ?_
  convert (hasSum_besselJ_nat n (τ : ℂ)).mul_left (2 * (π : ℂ) * Complex.I ^ n) using 2 with l
  dsimp only [Function.comp_apply]
  rw [Finset.sum_eq_single l
    (fun m _ hm => by rw [ite_eq_right (by omega), mul_zero])
    (fun hl => absurd (Finset.mem_range.mpr (by omega)) hl),
    ite_eq_left (by push_cast; ring)]
  have hfac := Nat.choose_mul_factorial_mul_factorial (show l ≤ 2 * l + n by omega)
  have hsub : 2 * l + n - l = l + n := by omega
  rw [hsub] at hfac
  have hc : ((2 * l + n).choose l : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hIpow : Complex.I ^ (2 * l + n) = (-1 : ℂ) ^ l * Complex.I ^ n := by
    rw [pow_add, pow_mul, Complex.I_sq]
  have hfacC : (((2 * l + n).choose l : ℂ) * (l ! : ℂ) * ((l + n)! : ℂ)) = ((2 * l + n)! : ℂ) := by
    exact_mod_cast hfac
  rw [mul_pow, hIpow, ← hfacC]
  have h1 : (l ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have h2 : ((l + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l + n))
  field_simp
  ring

private theorem integral_cexp_I_mul_cos_mul_cexp_neg (τ : ℝ) (k : ℤ) :
    ∫ θ in -π..π,
      Complex.exp (Complex.I * τ * Real.cos θ) * Complex.exp ((-k : ℤ) * θ * Complex.I) =
      2 * (π : ℂ) * Complex.I ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have h := intervalIntegral.integral_comp_neg (a := -π) (b := π)
      (fun θ : ℝ => Complex.exp (Complex.I * τ * Real.cos θ) *
        Complex.exp ((m : ℂ) * θ * Complex.I))
    rw [neg_neg, integral_cexp_I_mul_cos_mul_cexp_nat] at h
    simp only [Int.cast_neg, Int.cast_natCast, zpow_natCast]
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Real.cos_neg, Complex.ofReal_neg]
    ring_nf
  · simp only [neg_neg, Int.cast_neg, Int.cast_natCast]
    rw [integral_cexp_I_mul_cos_mul_cexp_nat]
    have hnegJ := Complex.besselJ_neg_int (m : ℤ) (τ : ℂ)
    rw [Int.cast_natCast, zpow_natCast] at hnegJ
    rw [hnegJ, zpow_neg, zpow_natCast]
    have hI : (Complex.I ^ m)⁻¹ * (-1 : ℂ) ^ m = Complex.I ^ m := by
      have h1 : Complex.I ^ m ≠ 0 := pow_ne_zero m Complex.I_ne_zero
      rw [inv_mul_eq_iff_eq_mul₀ h1, ← mul_pow, Complex.I_mul_I]
    calc
      2 * (π : ℂ) * Complex.I ^ m * Complex.besselJ (m : ℂ) (τ : ℂ)
          = 2 * (π : ℂ) * ((Complex.I ^ m)⁻¹ * (-1 : ℂ) ^ m) * Complex.besselJ (m : ℂ) (τ : ℂ) := by
            rw [hI]
      _ = _ := by ring

/-- **Jacobi--Anger expansion (exponential form)**:
$e^{i \tau \cos \theta} = \sum_{k \in \mathbb{Z}} i^k J_k(\tau) e^{i k \theta}$. -/
theorem hasSum_jacobiAnger_cos (τ θ : ℝ) :
    HasSum (fun k : ℤ => Complex.I ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) *
      Complex.exp ((k : ℂ) * θ * Complex.I))
      (Complex.exp (Complex.I * τ * Real.cos θ)) := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hper : Function.Periodic (fun t : ℝ => Complex.exp (Complex.I * τ * Real.cos t)) (2 * π) :=
    fun t => by simp [Real.cos_add_two_pi]
  have hcont_lift : Continuous hper.lift := by
    refine continuous_coinduced_dom.mpr ?_
    have hcomp : (fun t : ℝ => hper.lift (t : AddCircle (2 * π))) =
        fun t : ℝ => Complex.exp (Complex.I * τ * Real.cos t) :=
      funext fun t => Function.Periodic.lift_coe hper t
    change Continuous (fun t : ℝ => hper.lift (t : AddCircle (2 * π)))
    rw [hcomp]
    fun_prop
  let f : C(AddCircle (2 * π), ℂ) := ⟨hper.lift, hcont_lift⟩
  have hf_coe : ∀ t : ℝ, f (t : AddCircle (2 * π)) = Complex.exp (Complex.I * τ * Real.cos t) :=
    fun t => Function.Periodic.lift_coe hper t
  have hcoeff : ∀ k : ℤ, fourierCoeff f k = Complex.I ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral f k (-π)]
    have hadd : -π + 2 * π = π := by ring
    rw [hadd]
    have hInt : (∫ x in -π..π, fourier (-k) (x : AddCircle (2 * π)) • f (x : AddCircle (2 * π))) =
        ∫ x in -π..π, Complex.exp (Complex.I * τ * Real.cos x) *
          Complex.exp ((-k : ℤ) * x * Complex.I) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [hf_coe, smul_eq_mul, fourier_coe_apply, mul_comm]
      congr 2
      have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
      push_cast
      field_simp [h2pi]
    rw [hInt, integral_cexp_I_mul_cos_mul_cexp_neg]
    simp only [Complex.real_smul]
    have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
    push_cast
    field_simp [h2pi]
  have hsum_coeff : Summable (fourierCoeff f) := by
    refine Summable.of_norm ?_
    refine (summable_norm_besselJ_int τ).congr fun k => ?_
    rw [hcoeff k, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul]
  have hpt := has_pointwise_sum_fourier_series_of_summable (f := f) hsum_coeff
    (θ : AddCircle (2 * π))
  rw [hf_coe] at hpt
  refine hpt.congr_fun fun k => ?_
  rw [hcoeff k, smul_eq_mul, fourier_coe_apply]
  congr 1
  congr 1
  have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
  push_cast
  field_simp [h2pi]

private def natSumNatEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun n => (n : ℤ)) (fun n => -((n + 1 : ℕ) : ℤ))
  invFun k := if 0 ≤ k then Sum.inl k.toNat else Sum.inr ((-k - 1).toNat)
  left_inv x := by
    cases x with
    | inl n => simp
    | inr n =>
      dsimp only [Sum.elim_inr]
      have h : ¬ (0 ≤ -((n + 1 : ℕ) : ℤ)) := by omega
      rw [ite_eq_right (fun hc => absurd hc h)]
      congr 1
      omega
  right_inv k := by
    by_cases h : 0 ≤ k
    · simp only [h, ↓reduceIte, Sum.elim_inl]
      omega
    · simp only [h, ↓reduceIte, Sum.elim_inr]
      omega

/-- **Jacobi--Anger expansion (Chebyshev form)**: for $x \in [-1, 1]$,
$e^{i \tau x} = J_0(\tau) + 2 \sum_{k=1}^{\infty} i^k J_k(\tau) T_k(x)$. -/
theorem hasSum_jacobiAnger_chebyshev (τ : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum
      (fun k : ℕ => if k = 0 then Complex.besselJ 0 (τ : ℂ)
        else 2 * Complex.I ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) *
          (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ))
      (Complex.exp (Complex.I * τ * (x : ℂ))) := by
  set θ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hsum := hasSum_jacobiAnger_cos τ θ
  rw [hcos] at hsum
  let a : ℤ → ℂ := fun k =>
    Complex.I ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)
  have hsum' : HasSum (a ∘ natSumNatEquivInt) (Complex.exp (Complex.I * τ * (x : ℂ))) :=
    (natSumNatEquivInt.hasSum_iff).mpr hsum
  have hL : Summable (fun n : ℕ => a (n : ℤ)) :=
    hsum.summable.comp_injective Int.ofNat_injective
  have hR : Summable (fun n : ℕ => a (-((n + 1 : ℕ) : ℤ))) :=
    hsum.summable.comp_injective fun m n hmn => by omega
  have hsplit : (∑' n : ℕ, a (n : ℤ)) + (∑' n : ℕ, a (-((n + 1 : ℕ) : ℤ))) =
      Complex.exp (Complex.I * τ * (x : ℂ)) := by
    have h1 : HasSum (Sum.elim (fun n : ℕ => a (n : ℤ)) (fun _ : ℕ => (0 : ℂ)))
        (∑' n : ℕ, a (n : ℤ)) := by
      have hinj : Function.Injective (Sum.inl : ℕ → ℕ ⊕ ℕ) := Sum.inl_injective
      rw [← hinj.hasSum_iff (by rintro (n | n) h <;> simp at h ⊢)]
      exact hL.hasSum
    have h2 : HasSum (Sum.elim (fun _ : ℕ => (0 : ℂ)) (fun n : ℕ => a (-((n + 1 : ℕ) : ℤ))))
        (∑' n : ℕ, a (-((n + 1 : ℕ) : ℤ))) := by
      have hinj : Function.Injective (Sum.inr : ℕ → ℕ ⊕ ℕ) := Sum.inr_injective
      rw [← hinj.hasSum_iff (by rintro (n | n) h <;> simp at h ⊢)]
      exact hR.hasSum
    have h12 : HasSum (a ∘ natSumNatEquivInt)
        ((∑' n : ℕ, a (n : ℤ)) + (∑' n : ℕ, a (-((n + 1 : ℕ) : ℤ)))) := by
      refine (h1.add h2).congr_fun fun s => ?_
      cases s <;> simp [natSumNatEquivInt]
    exact h12.unique hsum'
  have hL1 : HasSum (fun n : ℕ => a ((n + 1 : ℕ) : ℤ))
      ((∑' n : ℕ, a (n : ℤ)) - a 0) := by
    have := (hasSum_nat_add_iff' (f := fun n : ℕ => a (n : ℤ)) 1).mpr hL.hasSum
    simpa [Finset.sum_range_one] using this
  have hpair : HasSum (fun n : ℕ => a ((n + 1 : ℕ) : ℤ) + a (-((n + 1 : ℕ) : ℤ)))
      (Complex.exp (Complex.I * τ * (x : ℂ)) - a 0) := by
    convert hL1.add hR.hasSum using 1
    rw [← hsplit]
    ring
  have hterm : ∀ k : ℕ, k ≠ 0 →
      a (k : ℤ) + a (-(k : ℤ)) =
        2 * Complex.I ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) *
          (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) := by
    intro k _
    dsimp only [a]
    rw [Int.cast_neg, Int.cast_natCast, zpow_natCast, zpow_neg, zpow_natCast]
    have hnegJ := Complex.besselJ_neg_int (k : ℤ) (τ : ℂ)
    rw [Int.cast_natCast, zpow_natCast] at hnegJ
    rw [hnegJ]
    have hI : (Complex.I ^ k)⁻¹ * (-1 : ℂ) ^ k = Complex.I ^ k := by
      have h1 : Complex.I ^ k ≠ 0 := pow_ne_zero k Complex.I_ne_zero
      rw [inv_mul_eq_iff_eq_mul₀ h1, ← mul_pow, Complex.I_mul_I]
    have hcheb : (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) =
        Complex.cos ((k : ℂ) * (θ : ℂ)) := by
      rw [← hcos, Complex.ofReal_cos, Polynomial.Chebyshev.T_complex_cos, Int.cast_natCast]
    rw [hcheb, Complex.cos]
    calc
      Complex.I ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I) +
          (Complex.I ^ k)⁻¹ * ((-1 : ℂ) ^ k * Complex.besselJ (k : ℂ) (τ : ℂ)) *
            Complex.exp (-(k : ℂ) * θ * Complex.I)
          = Complex.I ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) *
              (Complex.exp ((k : ℂ) * θ * Complex.I) +
                Complex.exp (-((k : ℂ) * θ * Complex.I))) := by
            have hstep : (Complex.I ^ k)⁻¹ * ((-1 : ℂ) ^ k * Complex.besselJ (k : ℂ) (τ : ℂ)) =
                Complex.I ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) := by
              rw [← mul_assoc, hI]
            rw [hstep, neg_mul, neg_mul]
            ring
      _ = 2 * Complex.I ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) *
            ((Complex.exp ((k : ℂ) * θ * Complex.I) +
              Complex.exp (-((k : ℂ) * θ) * Complex.I)) / 2) := by
            rw [neg_mul]
            ring
  have ha0 : a 0 = Complex.besselJ 0 (τ : ℂ) := by
    simp [a]
  have hfull : HasSum
      (fun k : ℕ => if k = 0 then Complex.besselJ 0 (τ : ℂ)
        else 2 * Complex.I ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) *
          (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ))
      (Complex.exp (Complex.I * τ * (x : ℂ))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [← ha0]
    refine hpair.congr_fun fun n => ?_
    exact (hterm (n + 1) (Nat.succ_ne_zero n)).symm
  exact hfull

/-- Tail series of the Jacobi--Anger expansion truncated at degree $d - 1$ (for $d \ge 1$). -/
theorem jacobiAnger_tail_eq (τ : ℝ) {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum
      (fun j : ℕ => 2 * Complex.I ^ (d + j) * Complex.besselJ ((d + j : ℕ) : ℂ) (τ : ℂ) *
        (Polynomial.Chebyshev.T ℂ ((d + j : ℕ) : ℤ)).eval (x : ℂ))
      (Complex.exp (Complex.I * τ * (x : ℂ)) - jacobiAngerApprox τ d x) := by
  have h := (hasSum_nat_add_iff' d).mpr (hasSum_jacobiAnger_chebyshev τ hx)
  have hsum : ∑ k ∈ Finset.range d,
      (if k = 0 then Complex.besselJ 0 (τ : ℂ)
        else 2 * Complex.I ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) *
          (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ)) =
      jacobiAngerApprox τ d x := by
    have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), jacobiAngerApprox_eq]
    simp only [↓reduceIte]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Ico.mp hk).1
      omega
    simp only [hk0, ↓reduceIte]
    ring
  rw [hsum] at h
  refine h.congr_fun fun j => ?_
  have hne : j + d ≠ 0 := by omega
  rw [ite_eq_right (fun hc => absurd hc hne), add_comm j d]

/-- Tail series of the conjugate Jacobi--Anger expansion for $e^{-i \tau x}$:
$e^{-i \tau x} - J_0(\tau) - 2 \sum_{k=1}^{d-1} (-i)^k J_k(\tau) T_k(x) =
2 \sum_{j=0}^{\infty} (-i)^{d+j} J_{d+j}(\tau) T_{d+j}(x)$. -/
theorem jacobiAnger_neg_tail_eq (τ : ℝ) {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum
      (fun j : ℕ => 2 * (-Complex.I) ^ (d + j) * Complex.besselJ ((d + j : ℕ) : ℂ) (τ : ℂ) *
        (Polynomial.Chebyshev.T ℂ ((d + j : ℕ) : ℤ)).eval (x : ℂ))
      (Complex.exp (-Complex.I * τ * (x : ℂ)) -
        (Complex.besselJ 0 (τ : ℂ) +
          2 * ∑ k ∈ Finset.Ico 1 d,
            (-Complex.I) ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) *
              (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ))) := by
  have hx' : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := jacobiAnger_tail_eq τ hd hx'
  have hcheb_neg : ∀ k : ℕ,
      (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval ((-x : ℝ) : ℂ) =
        (-1 : ℂ) ^ k * (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ) := by
    intro k
    set θ := Real.arccos x
    have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
    have hcos' : Real.cos (π - θ) = -x := by rw [Real.cos_pi_sub, hcos]
    rw [← hcos', Complex.ofReal_cos, Polynomial.Chebyshev.T_complex_cos,
      ← hcos, Complex.ofReal_cos, Polynomial.Chebyshev.T_complex_cos, Int.cast_natCast]
    have hmul : (k : ℂ) * ((π - θ : ℝ) : ℂ) = (((k : ℝ) * π - (k : ℝ) * θ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hmul, ← Complex.ofReal_cos, Real.cos_nat_mul_pi_sub, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_cos]
    push_cast
    rfl
  have heq_rhs :
      Complex.exp (Complex.I * τ * ((-x : ℝ) : ℂ)) - jacobiAngerApprox τ d (-x) =
        Complex.exp (-Complex.I * τ * (x : ℂ)) -
          (Complex.besselJ 0 (τ : ℂ) +
            2 * ∑ k ∈ Finset.Ico 1 d,
              (-Complex.I) ^ k * Complex.besselJ (k : ℂ) (τ : ℂ) *
                (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (x : ℂ)) := by
    congr 1
    · congr 1
      push_cast
      ring
    · rw [jacobiAngerApprox_eq]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcheb_neg k]
      have hI : (-Complex.I) ^ k = Complex.I ^ k * (-1 : ℂ) ^ k := by
        rw [← mul_pow, mul_neg_one]
      rw [hI]
      ring
  rw [heq_rhs] at h
  refine h.congr_fun fun j => ?_
  rw [hcheb_neg (d + j)]
  have hI : (-Complex.I) ^ (d + j) = Complex.I ^ (d + j) * (-1 : ℂ) ^ (d + j) := by
    rw [← mul_pow, mul_neg_one]
  rw [hI]
  ring

/-! ### Shifted Circle Integral Representation of $J_k(\tau)$ -/

private theorem hasSum_cexp_laurent_pointwise (k : ℕ) (a b : ℂ) (θ : ℝ) :
    HasSum
      (fun p : ℕ × ℕ => (a ^ p.1 / (p.1 ! : ℂ)) * (b ^ p.2 / (p.2 ! : ℂ)) *
        Complex.exp ((((p.1 : ℤ) - (p.2 : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
      (Complex.exp (a * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (b * Complex.exp (-((θ : ℂ) * Complex.I))) *
        Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
  have hbound_prod :
      Summable (fun p : ℕ × ℕ => (‖a‖ ^ p.1 / (p.1 ! : ℝ)) * (‖b‖ ^ p.2 / (p.2 ! : ℝ))) :=
    (Real.summable_pow_div_factorial ‖a‖).mul_of_nonneg
      (Real.summable_pow_div_factorial ‖b‖) (fun _ => by positivity) (fun _ => by positivity)
  have hA : HasSum (fun n : ℕ => (a * Complex.exp ((θ : ℂ) * Complex.I)) ^ n / (n ! : ℂ))
      (Complex.exp (a * Complex.exp ((θ : ℂ) * Complex.I))) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (a * Complex.exp ((θ : ℂ) * Complex.I))
    rwa [← Complex.exp_eq_exp_ℂ] at h
  have hB : HasSum (fun m : ℕ => (b * Complex.exp (-((θ : ℂ) * Complex.I))) ^ m / (m ! : ℂ))
      (Complex.exp (b * Complex.exp (-((θ : ℂ) * Complex.I)))) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (b * Complex.exp (-((θ : ℂ) * Complex.I)))
    rwa [← Complex.exp_eq_exp_ℂ] at h
  have hprod_sum : Summable (fun p : ℕ × ℕ =>
      ((a * Complex.exp ((θ : ℂ) * Complex.I)) ^ p.1 / (p.1 ! : ℂ)) *
      ((b * Complex.exp (-((θ : ℂ) * Complex.I))) ^ p.2 / (p.2 ! : ℂ))) := by
    refine Summable.of_norm_bounded hbound_prod fun p => ?_
    have h1 : ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
      rw [show -((θ : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_exp_ofReal_mul_I, h1, mul_one,
      Complex.norm_natCast, le_refl]
  have hprod := (hA.mul hB hprod_sum).mul_right
    (Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I))
  refine hprod.congr_fun fun p => ?_
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp3 : Complex.exp ((p.1 : ℂ) * ((θ : ℂ) * Complex.I)) *
      Complex.exp ((p.2 : ℂ) * (-((θ : ℂ) * Complex.I))) *
      Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      Complex.exp ((((p.1 : ℤ) - (p.2 : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hexp3]
  ring

private theorem hasSum_integral_cexp_laurent (k : ℕ) (a b : ℂ) :
    HasSum
      (fun m : ℕ => (a ^ (m + k) / ((m + k)! : ℂ)) * (b ^ m / (m ! : ℂ)) * (2 * (π : ℂ)))
      (∫ θ in -π..π,
        Complex.exp (a * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (b * Complex.exp (-((θ : ℂ) * Complex.I))) *
          Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  let F : ℕ × ℕ → ℝ → ℂ := fun p θ =>
    (a ^ p.1 / (p.1 ! : ℂ)) * (b ^ p.2 / (p.2 ! : ℂ)) *
      Complex.exp ((((p.1 : ℤ) - (p.2 : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
  let B : ℕ × ℕ → ℝ := fun p => (‖a‖ ^ p.1 / (p.1 ! : ℝ)) * (‖b‖ ^ p.2 / (p.2 ! : ℝ))
  have hbound_prod : Summable B :=
    (Real.summable_pow_div_factorial ‖a‖).mul_of_nonneg
      (Real.summable_pow_div_factorial ‖b‖) (fun _ => by positivity) (fun _ => by positivity)
  have hnorm_term : ∀ p : ℕ × ℕ, ∀ θ : ℝ, ‖F p θ‖ ≤ B p := by
    intro p θ
    dsimp only [F, B]
    rw [norm_mul, norm_mul, norm_div, norm_div, norm_pow, norm_pow,
      Complex.norm_natCast, Complex.norm_natCast]
    have hcexp :
        ‖Complex.exp ((((p.1 : ℤ) - (p.2 : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      have : ((((p.1 : ℤ) - (p.2 : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
          ((((((p.1 : ℤ) - (p.2 : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hcexp, mul_one]
  have hcont_term : ∀ p : ℕ × ℕ, Continuous (F p) := fun p => by
    dsimp only [F]
    exact continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hμ : IsFiniteMeasure (volume.restrict (Set.Ioc (-π) π)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hint_set : HasSum
      (fun p : ℕ × ℕ => ∫ θ in Set.Ioc (-π) π, F p θ)
      (∫ θ in Set.Ioc (-π) π,
        Complex.exp (a * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (b * Complex.exp (-((θ : ℂ) * Complex.I))) *
          Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) :=
    MeasureTheory.hasSum_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc (-π) π)) (F := F) (fun p _ => B p)
      (fun p => (hcont_term p).aestronglyMeasurable)
      (fun p => ae_of_all _ fun θ => hnorm_term p θ)
      (ae_of_all _ fun _ => hbound_prod)
      (integrable_const _)
      (ae_of_all _ fun θ => hasSum_cexp_laurent_pointwise k a b θ)
  have hint : HasSum
      (fun p : ℕ × ℕ => ∫ θ in -π..π, F p θ)
      (∫ θ in -π..π,
        Complex.exp (a * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (b * Complex.exp (-((θ : ℂ) * Complex.I))) *
          Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_of_le hle]
    exact hint_set.congr_fun fun p => intervalIntegral.integral_of_le hle
  have hint_eval : HasSum
      (fun p : ℕ × ℕ => (a ^ p.1 / (p.1 ! : ℂ)) * (b ^ p.2 / (p.2 ! : ℂ)) *
        (if (p.1 : ℤ) - (p.2 : ℤ) - (k : ℤ) = 0 then 2 * (π : ℂ) else 0))
      (∫ θ in -π..π,
        Complex.exp (a * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.exp (b * Complex.exp (-((θ : ℂ) * Complex.I))) *
          Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
    refine hint.congr_fun fun p => ?_
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I]
  let emb : ℕ → ℕ × ℕ := fun m => (m + k, m)
  have hemb_inj : Function.Injective emb := fun m₁ m₂ h => by simpa [emb] using congrArg Prod.snd h
  have hzero_off : ∀ p ∉ Set.range emb,
      (a ^ p.1 / (p.1 ! : ℂ)) * (b ^ p.2 / (p.2 ! : ℂ)) *
        (if (p.1 : ℤ) - (p.2 : ℤ) - (k : ℤ) = 0 then 2 * (π : ℂ) else 0) = 0 := by
    intro p hp
    rw [ite_eq_right (fun h => hp ⟨p.2, Prod.ext (by dsimp [emb]; omega) rfl⟩), mul_zero]
  rw [← hemb_inj.hasSum_iff hzero_off] at hint_eval
  refine hint_eval.congr_fun fun m => ?_
  dsimp only [Function.comp_apply, emb]
  rw [ite_eq_left (by push_cast; ring)]

/-- Shifted circle integral representation of $J_k(\tau)$: for every $k \in \mathbb{N}$ and
$\tau, \alpha \in \mathbb{R}$,
$J_k(\tau) = \frac{1}{2\pi} \int_{-\pi}^{\pi}
\exp(\tau \sinh(\alpha + i\theta) - k(\alpha + i\theta))\,d\theta$. -/
theorem besselJ_eq_circleIntegral (k : ℕ) (τ α : ℝ) :
    Complex.besselJ (k : ℂ) (τ : ℂ) =
      (2 * (π : ℂ))⁻¹ *
        (∫ θ in -π..π,
          Complex.exp ((τ : ℂ) * Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I) -
            (k : ℂ) * ((α : ℂ) + (θ : ℂ) * Complex.I))) := by
  set a : ℂ := (τ : ℂ) / 2 * Complex.exp (α : ℂ)
  set b : ℂ := -((τ : ℂ) / 2) * Complex.exp (-(α : ℂ))
  have hexp_split : ∀ θ : ℝ,
      Complex.exp ((τ : ℂ) * Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I) -
          (k : ℂ) * ((α : ℂ) + (θ : ℂ) * Complex.I)) =
        Complex.exp (-(k : ℂ) * (α : ℂ)) *
          (Complex.exp (a * Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp (b * Complex.exp (-((θ : ℂ) * Complex.I))) *
            Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
    intro θ
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [Complex.sinh]
    simp only [a, b, Int.cast_natCast]
    rw [Complex.exp_add, show -((α : ℂ) + (θ : ℂ) * Complex.I) = -(α : ℂ) + -((θ : ℂ) * Complex.I)
      by ring, Complex.exp_add]
    ring
  have hJsum : HasSum
      (fun m : ℕ => (a ^ (m + k) / ((m + k)! : ℂ)) * (b ^ m / (m ! : ℂ)) * (2 * (π : ℂ)))
      (2 * (π : ℂ) * Complex.exp ((k : ℂ) * (α : ℂ)) * Complex.besselJ (k : ℂ) (τ : ℂ)) := by
    refine ((hasSum_besselJ_nat k (τ : ℂ)).mul_left
      (2 * (π : ℂ) * Complex.exp ((k : ℂ) * (α : ℂ)))).congr_fun fun m => ?_
    dsimp only [a, b]
    rw [mul_pow, mul_pow, neg_eq_neg_one_mul, mul_pow]
    have he1 : Complex.exp (α : ℂ) ^ (m + k) * Complex.exp (-(α : ℂ)) ^ m =
        Complex.exp ((k : ℂ) * (α : ℂ)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hpow : ((τ : ℂ) / 2) ^ (2 * m + k) = ((τ : ℂ) / 2) ^ (m + k) * ((τ : ℂ) / 2) ^ m := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← he1]
    ring
  have hint_eq : ∫ θ in -π..π,
      Complex.exp (a * Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (b * Complex.exp (-((θ : ℂ) * Complex.I))) *
        Complex.exp ((-(k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      2 * (π : ℂ) * Complex.exp ((k : ℂ) * (α : ℂ)) * Complex.besselJ (k : ℂ) (τ : ℂ) :=
    (hasSum_integral_cexp_laurent k a b).unique hJsum
  simp_rw [hexp_split]
  rw [intervalIntegral.integral_const_mul, hint_eq]
  have h2pi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
  have hexp_cancel : Complex.exp (-(k : ℂ) * (α : ℂ)) * Complex.exp ((k : ℂ) * (α : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  calc
    Complex.besselJ (k : ℂ) (τ : ℂ)
        = (2 * (π : ℂ))⁻¹ * (2 * (π : ℂ)) *
            (Complex.exp (-(k : ℂ) * (α : ℂ)) * Complex.exp ((k : ℂ) * (α : ℂ))) *
            Complex.besselJ (k : ℂ) (τ : ℂ) := by rw [inv_mul_cancel₀ h2pi, hexp_cancel]; ring
    _ = _ := by ring

/-- Global bound $|J_k(\tau)| \le 1$ for all $k \in \mathbb{N}$ and $\tau \in \mathbb{R}$,
immediate from the circle integral at $\alpha = 0$. -/
theorem norm_besselJ_nat_le_one (k : ℕ) (τ : ℝ) :
    ‖Complex.besselJ (k : ℂ) (τ : ℂ)‖ ≤ 1 := by
  rw [besselJ_eq_circleIntegral k τ 0]
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hbound : ‖∫ θ in -π..π,
      Complex.exp ((τ : ℂ) * Complex.sinh ((0 : ℝ) + (θ : ℂ) * Complex.I) -
        (k : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I))‖ ≤ 2 * π := by
    have hnorm : ∀ θ ∈ Set.uIoc (-π) π,
        ‖Complex.exp ((τ : ℂ) * Complex.sinh ((0 : ℝ) + (θ : ℂ) * Complex.I) -
          (k : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I))‖ ≤ 1 := by
      intro θ _
      have hexp : (τ : ℂ) * Complex.sinh ((0 : ℝ) + (θ : ℂ) * Complex.I) -
          (k : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I) =
          (((τ * Real.sin θ - (k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        simp only [Complex.ofReal_zero, zero_add, Complex.sinh_mul_I]
        push_cast
        ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
      (C := 1) hnorm
    have habs : |π - -π| = 2 * π := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
    linarith [h1, habs]
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  calc
    (2 * π)⁻¹ * ‖∫ θ in -π..π,
        Complex.exp ((τ : ℂ) * Complex.sinh ((0 : ℝ) + (θ : ℂ) * Complex.I) -
          (k : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I))‖
        ≤ (2 * π)⁻¹ * (2 * π) := by gcongr
    _ = 1 := inv_mul_cancel₀ h2pi.ne'

/-- Half-interval real-part form of the circle integral:
$\pi J_k(\tau) = \mathrm{Re} \int_0^\pi
\exp(\tau \sinh(\alpha + i\theta) - k(\alpha + i\theta))\,d\theta$. -/
theorem pi_mul_besselJReal_eq_re_integral (k : ℕ) (τ α : ℝ) :
    π * besselJReal k τ =
      (∫ θ in (0 : ℝ)..π,
        Complex.exp ((τ : ℂ) * Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I) -
          (k : ℂ) * ((α : ℂ) + (θ : ℂ) * Complex.I))).re := by
  let g : ℝ → ℂ := fun θ =>
    Complex.exp ((τ : ℂ) * Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I) -
      (k : ℂ) * ((α : ℂ) + (θ : ℂ) * Complex.I))
  have hg_cont : Continuous g := by fun_prop
  have hconj : ∀ θ : ℝ, g (-θ) = starRingEnd ℂ (g θ) := by
    intro θ
    dsimp only [g]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
      map_add, map_natCast]
    have hsinh : starRingEnd ℂ (Complex.sinh ((α : ℂ) + (θ : ℂ) * Complex.I)) =
        Complex.sinh ((α : ℂ) + -(θ : ℂ) * Complex.I) := by
      rw [Complex.sinh, Complex.sinh, map_div₀, map_sub, ← Complex.exp_conj, ← Complex.exp_conj]
      simp only [map_neg, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I, map_ofNat]
      have harg : (α : ℂ) + (θ : ℂ) * -Complex.I = (α : ℂ) + -(θ : ℂ) * Complex.I := by ring
      rw [harg]
    rw [hsinh]
    ring
  have hsplit : ∫ θ in -π..π, g θ = (∫ θ in -π..0, g θ) + ∫ θ in (0 : ℝ)..π, g θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-π) 0) (hg_cont.intervalIntegrable 0 π)).symm
  have hneg : ∫ θ in -π..0, g θ = starRingEnd ℂ (∫ θ in (0 : ℝ)..π, g θ) := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π) g
    simp only [neg_zero] at h1
    rw [← h1]
    have h2 : ∫ θ in (0 : ℝ)..π, g (-θ) = ∫ θ in (0 : ℝ)..π, starRingEnd ℂ (g θ) :=
      intervalIntegral.integral_congr fun θ _ => hconj θ
    rw [h2]
    exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
      (hg_cont.intervalIntegrable 0 π)
  have hcirc := besselJ_eq_circleIntegral k τ α
  have h2pi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (show (2 * π : ℝ) ≠ 0 by positivity)
  have hmul : (2 * (π : ℂ)) * Complex.besselJ (k : ℂ) (τ : ℂ) = ∫ θ in -π..π, g θ := by
    rw [hcirc, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
  rw [hsplit, hneg] at hmul
  have hre := congrArg Complex.re hmul
  have hlhs : ((2 * (π : ℂ)) * Complex.besselJ (k : ℂ) (τ : ℂ)).re = 2 * π * besselJReal k τ := by
    rw [← ofReal_besselJReal]
    have : (2 * (π : ℂ)) * (besselJReal k τ : ℂ) = ((2 * π * besselJReal k τ : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hlhs, Complex.add_re, Complex.conj_re] at hre
  linarith

end Papers.arxiv_2608_02734
