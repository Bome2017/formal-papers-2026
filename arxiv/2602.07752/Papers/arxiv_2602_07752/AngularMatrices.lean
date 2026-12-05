module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runkai Feng, Jie Shen, Haijun Yu, "Fast
   Jacobi Spectral Methods and Closure Approximations for the Homogeneous FENE Model of Complex
   Fluids", arXiv:2602.07752, https://arxiv.org/abs/2602.07752. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2602_07752.Defs
public import Papers.arxiv_2602_07752.SpectralDiscretization

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Angular Interaction Matrices, Appendix A Assembly, and Sparsity Analysis

Formalizes the angular convection matrices $U_{ij}, V_{ij}, W_{ij}$ and the Galerkin convection
matrix $D_{ij}$ (Section 4.2), the ten azimuthal sub-matrices $E$ and seven polar sub-matrices $F$
together with all 27 Appendix A assembly identities, explicit counterexamples refuting
the blanket polar bandwidth-2 claim for $F_{00}, V_{ij}, W_{ij}$ (together with the exact
cancellation in $V + W$), and the true polar and azimuthal sparsity theorems (including the exact
polar bandwidth-2 bound for $U_{ij}$ and azimuthal bandwidth-2 bound for $U_{ij}, V_{ij}, W_{ij},
D_{ij}$) of Feng, Shen, and Yu (`arXiv:2602.07752`), using standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07752

open MeasureTheory Polynomial Set
open scoped Polynomial Real

/-! ### Azimuthal Sub-Matrices $E$ and Exact Azimuthal Sparsity -/

/-- Azimuthal overlap sub-matrix $(E_{00})_{\nu m}^{\nu' m'} = (e_m^\nu, e_{m'}^{\nu'})$. -/
def matE00 (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * azimuthalBasis m' v' φ

/-- Defining formula for `matE00`. -/
theorem matE00_def (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) :
    matE00 v m v' m' =
      ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * azimuthalBasis m' v' φ := by rfl

/-- Azimuthal cosine sub-matrix $(E_{01})_{\nu m}^{\nu' m'}$. -/
def matE01 (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * azimuthalBasis m' v' φ * Real.cos φ

/-- Defining formula for `matE01`. -/
theorem matE01_def (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) :
    matE01 v m v' m' = ∫ φ in (0 : ℝ)..(2 * π),
      azimuthalBasis m v φ * azimuthalBasis m' v' φ * Real.cos φ := by rfl

/-- Azimuthal sine sub-matrix $(E_{11})_{\nu m}^{\nu' m'}$. -/
def matE11 (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * azimuthalBasis m' v' φ * Real.sin φ

/-- Defining formula for `matE11`. -/
theorem matE11_def (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) :
    matE11 v m v' m' = ∫ φ in (0 : ℝ)..(2 * π),
      azimuthalBasis m v φ * azimuthalBasis m' v' φ * Real.sin φ := by rfl

/-- Azimuthal double-angle cosine sub-matrix $(E_{02})_{\nu m}^{\nu' m'}$. -/
def matE02 (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * azimuthalBasis m' v' φ * Real.cos (2 * φ)

/-- Defining formula for `matE02`. -/
theorem matE02_def (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) :
    matE02 v m v' m' = ∫ φ in (0 : ℝ)..(2 * π),
      azimuthalBasis m v φ * azimuthalBasis m' v' φ * Real.cos (2 * φ) := by rfl

/-- Azimuthal double-angle sine sub-matrix $(E_{12})_{\nu m}^{\nu' m'}$. -/
def matE12 (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * azimuthalBasis m' v' φ * Real.sin (2 * φ)

/-- Defining formula for `matE12`. -/
theorem matE12_def (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) :
    matE12 v m v' m' = ∫ φ in (0 : ℝ)..(2 * π),
      azimuthalBasis m v φ * azimuthalBasis m' v' φ * Real.sin (2 * φ) := by rfl

/-- Azimuthal derivative sub-matrix $(E_{00}')_{\nu m}^{\nu' m'}$. -/
def matE00Deriv (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ

/-- Defining formula for `matE00Deriv`. -/
theorem matE00Deriv_def (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) :
    matE00Deriv v m v' m' =
      ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ := by rfl

/-- Azimuthal cosine derivative sub-matrix $(E_{01}')_{\nu m}^{\nu' m'}$. -/
def matE01Deriv (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ * Real.cos φ

/-- Defining formula for `matE01Deriv`. -/
theorem matE01Deriv_def (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) :
    matE01Deriv v m v' m' = ∫ φ in (0 : ℝ)..(2 * π),
      azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ * Real.cos φ := by rfl

/-- Azimuthal sine derivative sub-matrix $(E_{11}')_{\nu m}^{\nu' m'}$. -/
def matE11Deriv (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ * Real.sin φ

/-- Defining formula for `matE11Deriv`. -/
theorem matE11Deriv_def (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) :
    matE11Deriv v m v' m' = ∫ φ in (0 : ℝ)..(2 * π),
      azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ * Real.sin φ := by rfl

/-- Azimuthal double-angle cosine derivative sub-matrix $(E_{02}')_{\nu m}^{\nu' m'}$. -/
def matE02Deriv (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * π),
    azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ * Real.cos (2 * φ)

/-- Defining formula for `matE02Deriv`. -/
theorem matE02Deriv_def (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) :
    matE02Deriv v m v' m' = ∫ φ in (0 : ℝ)..(2 * π),
      azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ * Real.cos (2 * φ) := by rfl

/-- Azimuthal double-angle sine derivative sub-matrix $(E_{12}')_{\nu m}^{\nu' m'}$. -/
def matE12Deriv (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * π),
    azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ * Real.sin (2 * φ)

/-- Defining formula for `matE12Deriv`. -/
theorem matE12Deriv_def (v : Fin 2) (m : ℕ) (v' : Fin 2) (m' : ℕ) :
    matE12Deriv v m v' m' = ∫ φ in (0 : ℝ)..(2 * π),
      azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ * Real.sin (2 * φ) := by rfl

/-- Orthonormality identity $(E_{00})_{\nu m}^{\nu' m'} = \delta_{\nu \nu'}\delta_{m m'}$
for valid azimuthal indices $m \ge \nu$ and $m' \ge \nu'$. -/
theorem matE00_eq_delta {v v' : Fin 2} {m m' : ℕ} (hv : v.val ≤ m) (hv' : v'.val ≤ m') :
    matE00 v m v' m' = if (v, m) = (v', m') then 1 else 0 :=
  azimuthalBasis_orthonormal hv hv'

private def azCoeff (m : ℕ) (v : Fin 2) : ℝ :=
  if v = 0 then (if m = 0 then 1 / Real.sqrt (2 * π) else 1 / Real.sqrt π) else 1 / Real.sqrt π

private def azTrig (m : ℕ) (v : Fin 2) (φ : ℝ) : ℝ :=
  if v = 0 then Real.cos ((m : ℝ) * φ) else Real.sin ((m : ℝ) * φ)

private lemma azimuthalBasis_eq_azCoeff_mul (m : ℕ) (v : Fin 2) (φ : ℝ) :
    azimuthalBasis m v φ = azCoeff m v * azTrig m v φ := by
  rw [azimuthalBasis_def, azCoeff, azTrig]
  match v with
  | 0 => simp only [↓reduceIte]; by_cases hm : m = 0 <;> simp [hm]
  | 1 => simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
         by_cases hm : m = 0 <;> simp [hm]

private lemma continuous_azimuthalBasis (m : ℕ) (v : Fin 2) : Continuous (azimuthalBasis m v) := by
  rw [show azimuthalBasis m v = fun φ ↦ azCoeff m v * azTrig m v φ by
      ext φ; exact azimuthalBasis_eq_azCoeff_mul m v φ]
  dsimp [azTrig]; split_ifs <;> fun_prop

private lemma deriv_azimuthalBasis_zero (m : ℕ) (φ : ℝ) :
    deriv (azimuthalBasis m 0) φ = -(m : ℝ) * azimuthalBasis m 1 φ := by
  have hd : HasDerivAt (fun t ↦ azCoeff m 0 * Real.cos ((m : ℝ) * t))
      (-(m : ℝ) * azCoeff m 0 * Real.sin ((m : ℝ) * φ)) φ :=
    (((Real.hasDerivAt_cos _).comp φ ((hasDerivAt_id φ).const_mul (m : ℝ))).const_mul
      (azCoeff m 0)).congr_deriv (by dsimp; ring)
  rw [show azimuthalBasis m 0 = fun t ↦ azCoeff m 0 * Real.cos ((m : ℝ) * t) by
      ext t; simp [azimuthalBasis_eq_azCoeff_mul, azTrig], hd.deriv, azimuthalBasis_eq_azCoeff_mul]
  simp only [azCoeff, azTrig, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  by_cases hm : m = 0 <;> simp [hm]; ring

private lemma deriv_azimuthalBasis_one (m : ℕ) (φ : ℝ) :
    deriv (azimuthalBasis m 1) φ = (m : ℝ) * azimuthalBasis m 0 φ := by
  have hd : HasDerivAt (fun t ↦ azCoeff m 1 * Real.sin ((m : ℝ) * t))
      ((m : ℝ) * azCoeff m 1 * Real.cos ((m : ℝ) * φ)) φ :=
    (((Real.hasDerivAt_sin _).comp φ ((hasDerivAt_id φ).const_mul (m : ℝ))).const_mul
      (azCoeff m 1)).congr_deriv (by dsimp; ring)
  rw [show azimuthalBasis m 1 = fun t ↦ azCoeff m 1 * Real.sin ((m : ℝ) * t) by
      ext t; simp [azimuthalBasis_eq_azCoeff_mul, azTrig], hd.deriv, azimuthalBasis_eq_azCoeff_mul]
  simp only [azCoeff, azTrig, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  by_cases hm : m = 0 <;> simp [hm]; ring

private lemma continuous_deriv_azimuthalBasis (m : ℕ) (v : Fin 2) :
    Continuous (deriv (azimuthalBasis m v)) := by
  match v with
  | 0 => exact (continuous_const.mul (continuous_azimuthalBasis m 1)).congr fun φ ↦
        (deriv_azimuthalBasis_zero m φ).symm
  | 1 => exact (continuous_const.mul (continuous_azimuthalBasis m 0)).congr fun φ ↦
        (deriv_azimuthalBasis_one m φ).symm

private lemma integral_cos_int_two_pi (k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * φ) = if k = 0 then 2 * π else 0 := by
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := π)
    (fun u ↦ Real.cos ((k : ℝ) * u)) (by norm_num : (2 : ℝ) ≠ 0)
  rw [show (fun φ : ℝ ↦ Real.cos ((k : ℝ) * (2 * φ))) =
      fun φ ↦ Real.cos (((2 * k : ℤ) : ℝ) * φ) by ext φ; push_cast; ring_nf,
    mul_zero, smul_eq_mul, TauCeti.integral_cos_int_mul (2 * k)] at h
  simp only [show (2 * k = (0 : ℤ)) ↔ k = 0 by omega] at h; split_ifs at h ⊢ <;> linarith

private lemma integral_sin_int_two_pi (k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * φ) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * π) Real.sin
      (Int.cast_ne_zero.mpr hk)
    rw [mul_zero, integral_sin, Real.cos_zero,
      show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring, Real.cos_int_mul_pi,
      show (-1 : ℝ) ^ (2 * k) = 1 by rw [zpow_mul]; norm_num, sub_self, smul_zero] at h
    exact h

private lemma integral_half_combo_eq_zero {f g : ℝ → ℝ} (s : ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hfi : ∫ φ in (0 : ℝ)..(2 * π), f φ = 0) (hgi : ∫ φ in (0 : ℝ)..(2 * π), g φ = 0) :
    ∫ φ in (0 : ℝ)..(2 * π), (f φ + s * g φ) / 2 = 0 := by
  have hsg : Continuous fun φ ↦ s * g φ := continuous_const.mul hg
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hsg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hfi, hgi]; ring

private lemma integral_cos_mul_cos_eq_zero {a b : ℤ} (h1 : a + b ≠ 0) (h2 : a - b ≠ 0) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos ((a : ℝ) * φ) * Real.cos ((b : ℝ) * φ) = 0 := by
  rw [show (fun φ : ℝ ↦ Real.cos ((a : ℝ) * φ) * Real.cos ((b : ℝ) * φ)) =
      fun φ ↦ (Real.cos (((a - b : ℤ) : ℝ) * φ) + 1 * Real.cos (((a + b : ℤ) : ℝ) * φ)) / 2 by
        ext φ; push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring]
  exact integral_half_combo_eq_zero 1 (by fun_prop) (by fun_prop)
    (by rw [integral_cos_int_two_pi, ite_eq_right_iff.mpr (fun h ↦ absurd h h2)])
    (by rw [integral_cos_int_two_pi, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)])

private lemma integral_cos_mul_sin_eq_zero (a b : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos ((a : ℝ) * φ) * Real.sin ((b : ℝ) * φ) = 0 := by
  rw [show (fun φ : ℝ ↦ Real.cos ((a : ℝ) * φ) * Real.sin ((b : ℝ) * φ)) =
      fun φ ↦ (Real.sin (((a + b : ℤ) : ℝ) * φ) + (-1) * Real.sin (((a - b : ℤ) : ℝ) * φ)) / 2 by
        ext φ; push_cast; rw [add_mul, sub_mul, Real.sin_add, Real.sin_sub]; ring]
  exact integral_half_combo_eq_zero (-1) (by fun_prop) (by fun_prop)
    (integral_sin_int_two_pi _) (integral_sin_int_two_pi _)

private lemma integral_azimuthal_mul_trig_eq_zero {v v' w : Fin 2} {m m' k : ℕ}
    (h1 : (m : ℤ) + m' + k ≠ 0) (h2 : (m : ℤ) + m' - k ≠ 0)
    (h3 : (m : ℤ) - m' + k ≠ 0) (h4 : (m : ℤ) - m' - k ≠ 0) :
    ∫ φ in (0 : ℝ)..(2 * π),
      azimuthalBasis m v φ * azimuthalBasis m' v' φ * azTrig k w φ = 0 := by
  rw [show (fun φ ↦ azimuthalBasis m v φ * azimuthalBasis m' v' φ * azTrig k w φ) =
      fun φ ↦ (azCoeff m v * azCoeff m' v') * (azTrig m v φ * azTrig m' v' φ * azTrig k w φ) by
        ext φ; rw [azimuthalBasis_eq_azCoeff_mul, azimuthalBasis_eq_azCoeff_mul]; ring,
    intervalIntegral.integral_const_mul]
  suffices h : ∫ φ in (0 : ℝ)..(2 * π), azTrig m v φ * azTrig m' v' φ * azTrig k w φ = 0 by
    rw [h, mul_zero]
  have hcc : ∀ (a b : ℤ) (g : ℝ → ℝ), Continuous g →
      ∫ φ in (0 : ℝ)..(2 * π), Real.cos (((a - b : ℤ) : ℝ) * φ) * g φ = 0 →
      ∫ φ in (0 : ℝ)..(2 * π), Real.cos (((a + b : ℤ) : ℝ) * φ) * g φ = 0 →
      ∫ φ in (0 : ℝ)..(2 * π), Real.cos (↑a * φ) * Real.cos (↑b * φ) * g φ = 0 :=
    fun a b g hg hsub hadd ↦ by
      rw [show (fun φ : ℝ ↦ Real.cos (↑a * φ) * Real.cos (↑b * φ) * g φ) =
          fun φ ↦ (Real.cos (((a - b : ℤ) : ℝ) * φ) * g φ +
            1 * (Real.cos (((a + b : ℤ) : ℝ) * φ) * g φ)) / 2 by
            ext φ; push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring]
      exact integral_half_combo_eq_zero 1 ((by fun_prop : Continuous _).mul hg)
        ((by fun_prop : Continuous _).mul hg) hsub hadd
  have hss : ∀ (a b : ℤ) (g : ℝ → ℝ), Continuous g →
      ∫ φ in (0 : ℝ)..(2 * π), Real.cos (((a - b : ℤ) : ℝ) * φ) * g φ = 0 →
      ∫ φ in (0 : ℝ)..(2 * π), Real.cos (((a + b : ℤ) : ℝ) * φ) * g φ = 0 →
      ∫ φ in (0 : ℝ)..(2 * π), Real.sin (↑a * φ) * Real.sin (↑b * φ) * g φ = 0 :=
    fun a b g hg hsub hadd ↦ by
      rw [show (fun φ : ℝ ↦ Real.sin (↑a * φ) * Real.sin (↑b * φ) * g φ) =
          fun φ ↦ (Real.cos (((a - b : ℤ) : ℝ) * φ) * g φ +
            (-1) * (Real.cos (((a + b : ℤ) : ℝ) * φ) * g φ)) / 2 by
            ext φ; push_cast; rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring]
      exact integral_half_combo_eq_zero (-1) ((by fun_prop : Continuous _).mul hg)
        ((by fun_prop : Continuous _).mul hg) hsub hadd
  have hcss : ∀ (a b c : ℤ), a + b + c ≠ 0 → a + b - c ≠ 0 → a - b + c ≠ 0 → a - b - c ≠ 0 →
      ∫ φ in (0 : ℝ)..(2 * π), Real.cos (↑a * φ) * Real.sin (↑b * φ) * Real.sin (↑c * φ) = 0 :=
    fun a b c _ _ _ _ ↦ by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hss b c (fun φ ↦ Real.cos (↑a * φ))
        (by fun_prop) (integral_cos_mul_cos_eq_zero (by omega) (by omega))
        (integral_cos_mul_cos_eq_zero (by omega) (by omega))
  have hccs : ∀ (a b c : ℤ), ∫ φ in (0 : ℝ)..(2 * π),
      Real.cos (↑a * φ) * Real.cos (↑b * φ) * Real.sin (↑c * φ) = 0 := fun a b c ↦
    hcc a b _ (by fun_prop) (integral_cos_mul_sin_eq_zero _ _) (integral_cos_mul_sin_eq_zero _ _)
  have hsss : ∀ (a b c : ℤ), ∫ φ in (0 : ℝ)..(2 * π),
      Real.sin (↑a * φ) * Real.sin (↑b * φ) * Real.sin (↑c * φ) = 0 := fun a b c ↦
    hss a b _ (by fun_prop) (integral_cos_mul_sin_eq_zero _ _) (integral_cos_mul_sin_eq_zero _ _)
  match v, v', w with
  | 0, 0, 0 =>
    simpa [azTrig] using hcc m m' (fun φ ↦ Real.cos (↑(k : ℤ) * φ)) (by fun_prop)
      (integral_cos_mul_cos_eq_zero h3 h4) (integral_cos_mul_cos_eq_zero h1 h2)
  | 0, 0, 1 => simpa [azTrig] using hccs m m' k
  | 0, 1, 0 => simpa [azTrig, mul_comm, mul_left_comm, mul_assoc] using hccs m k m'
  | 0, 1, 1 => simpa [azTrig] using hcss m m' k h1 h2 h3 h4
  | 1, 0, 0 => simpa [azTrig, mul_comm, mul_left_comm, mul_assoc] using hccs m' k m
  | 1, 0, 1 =>
    simpa [azTrig, mul_comm, mul_left_comm, mul_assoc] using
      hcss m' m k (by omega) (by omega) (by omega) (by omega)
  | 1, 1, 0 =>
    simpa [azTrig, mul_comm, mul_left_comm, mul_assoc] using
      hcss k m m' (by omega) (by omega) (by omega) (by omega)
  | 1, 1, 1 => simpa [azTrig] using hsss m m' k

private lemma integral_azimuthal_deriv_mul_eq (v v' : Fin 2) (m m' : ℕ) (w : ℝ → ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ * w φ =
      if v' = 0 then
        -(m' : ℝ) * ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * azimuthalBasis m' 1 φ * w φ
      else
        (m' : ℝ) * ∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * azimuthalBasis m' 0 φ * w φ := by
  match v' with
  | 0 => simp only [↓reduceIte]; rw [← intervalIntegral.integral_const_mul]
         congr 1; ext φ; rw [deriv_azimuthalBasis_zero]; ring
  | 1 => simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
         rw [← intervalIntegral.integral_const_mul]
         congr 1; ext φ; rw [deriv_azimuthalBasis_one]; ring

/-- Sparsity of $E_{00}$: $(E_{00})_{\nu m}^{\nu' m'} = 0$ whenever $m \ne m'$. -/
theorem matE00_eq_zero_of_ne {v v' : Fin 2} {m m' : ℕ} (h : m ≠ m') : matE00 v m v' m' = 0 := by
  simpa [matE00_def, azTrig] using integral_azimuthal_mul_trig_eq_zero (v := v) (v' := v') (w := 0)
    (m := m) (m' := m') (k := 0) (by omega) (by omega) (by omega) (by omega)

/-- Sparsity of $E_{00}'$: $(E_{00}')_{\nu m}^{\nu' m'} = 0$ whenever $m \ne m'$. -/
theorem matE00Deriv_eq_zero_of_ne {v v' : Fin 2} {m m' : ℕ} (h : m ≠ m') :
    matE00Deriv v m v' m' = 0 := by
  have h1 := integral_azimuthal_deriv_mul_eq v v' m m' (fun _ ↦ 1)
  simp only [mul_one] at h1; rw [matE00Deriv_def, h1]
  split_ifs <;> simp [← matE00_def, matE00_eq_zero_of_ne h]

/-- Exact sparsity of $E_{01}$: $(E_{01})_{\nu m}^{\nu' m'} = 0$ whenever $|m - m'| \ne 1$. -/
theorem matE01_eq_zero_of_dist_ne_one {v v' : Fin 2} {m m' : ℕ} (h : Nat.dist m m' ≠ 1) :
    matE01 v m v' m' = 0 := by
  rw [Nat.dist_eq_max_sub_min] at h
  simpa [matE01_def, azTrig] using integral_azimuthal_mul_trig_eq_zero (v := v) (v' := v') (w := 0)
    (m := m) (m' := m') (k := 1) (by omega) (by omega) (by omega) (by omega)

/-- Exact sparsity of $E_{11}$: $(E_{11})_{\nu m}^{\nu' m'} = 0$ whenever $|m - m'| \ne 1$. -/
theorem matE11_eq_zero_of_dist_ne_one {v v' : Fin 2} {m m' : ℕ} (h : Nat.dist m m' ≠ 1) :
    matE11 v m v' m' = 0 := by
  rw [Nat.dist_eq_max_sub_min] at h
  simpa [matE11_def, azTrig] using integral_azimuthal_mul_trig_eq_zero (v := v) (v' := v') (w := 1)
    (m := m) (m' := m') (k := 1) (by omega) (by omega) (by omega) (by omega)

/-- Exact sparsity of $E_{01}'$: $(E_{01}')_{\nu m}^{\nu' m'} = 0$ whenever $|m - m'| \ne 1$. -/
theorem matE01Deriv_eq_zero_of_dist_ne_one {v v' : Fin 2} {m m' : ℕ} (h : Nat.dist m m' ≠ 1) :
    matE01Deriv v m v' m' = 0 := by
  rw [matE01Deriv_def, integral_azimuthal_deriv_mul_eq]
  split_ifs <;> simp [← matE01_def, matE01_eq_zero_of_dist_ne_one h]

/-- Exact sparsity of $E_{11}'$: $(E_{11}')_{\nu m}^{\nu' m'} = 0$ whenever $|m - m'| \ne 1$. -/
theorem matE11Deriv_eq_zero_of_dist_ne_one {v v' : Fin 2} {m m' : ℕ} (h : Nat.dist m m' ≠ 1) :
    matE11Deriv v m v' m' = 0 := by
  rw [matE11Deriv_def, integral_azimuthal_deriv_mul_eq]
  split_ifs <;> simp [← matE11_def, matE11_eq_zero_of_dist_ne_one h]

/-- Exact sparsity of $E_{02}$: vanishes when $|m - m'| \ne 2$ and $(m, m') \ne (1, 1)$. -/
theorem matE02_eq_zero {v v' : Fin 2} {m m' : ℕ}
    (hdist : Nat.dist m m' ≠ 2) (h11 : ¬(m = 1 ∧ m' = 1)) : matE02 v m v' m' = 0 := by
  rw [Nat.dist_eq_max_sub_min] at hdist
  simpa [matE02_def, azTrig] using integral_azimuthal_mul_trig_eq_zero (v := v) (v' := v') (w := 0)
    (m := m) (m' := m') (k := 2) (by omega) (by omega) (by omega) (by omega)

/-- Exact sparsity of $E_{12}$: vanishes when $|m - m'| \ne 2$ and $(m, m') \ne (1, 1)$. -/
theorem matE12_eq_zero {v v' : Fin 2} {m m' : ℕ}
    (hdist : Nat.dist m m' ≠ 2) (h11 : ¬(m = 1 ∧ m' = 1)) : matE12 v m v' m' = 0 := by
  rw [Nat.dist_eq_max_sub_min] at hdist
  simpa [matE12_def, azTrig] using integral_azimuthal_mul_trig_eq_zero (v := v) (v' := v') (w := 1)
    (m := m) (m' := m') (k := 2) (by omega) (by omega) (by omega) (by omega)

/-- Exact sparsity of $E_{02}'$: vanishes when $|m - m'| \ne 2$ and $(m, m') \ne (1, 1)$. -/
theorem matE02Deriv_eq_zero {v v' : Fin 2} {m m' : ℕ}
    (hdist : Nat.dist m m' ≠ 2) (h11 : ¬(m = 1 ∧ m' = 1)) : matE02Deriv v m v' m' = 0 := by
  rw [matE02Deriv_def, integral_azimuthal_deriv_mul_eq]
  split_ifs <;> simp [← matE02_def, matE02_eq_zero hdist h11]

/-- Exact sparsity of $E_{12}'$: vanishes when $|m - m'| \ne 2$ and $(m, m') \ne (1, 1)$. -/
theorem matE12Deriv_eq_zero {v v' : Fin 2} {m m' : ℕ}
    (hdist : Nat.dist m m' ≠ 2) (h11 : ¬(m = 1 ∧ m' = 1)) : matE12Deriv v m v' m' = 0 := by
  rw [matE12Deriv_def, integral_azimuthal_deriv_mul_eq]
  split_ifs <;> simp [← matE12_def, matE12_eq_zero hdist h11]

/-- Corollary: $(E_{02})_{\nu m}^{\nu' m'} = 0$ whenever $m \ne m'$ and $|m - m'| \ne 2$. -/
theorem matE02_eq_zero_of_ne_of_dist_ne_two {v v' : Fin 2} {m m' : ℕ}
    (hne : m ≠ m') (hdist : Nat.dist m m' ≠ 2) : matE02 v m v' m' = 0 :=
  matE02_eq_zero hdist fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)

/-- Corollary: $(E_{12})_{\nu m}^{\nu' m'} = 0$ whenever $m \ne m'$ and $|m - m'| \ne 2$. -/
theorem matE12_eq_zero_of_ne_of_dist_ne_two {v v' : Fin 2} {m m' : ℕ}
    (hne : m ≠ m') (hdist : Nat.dist m m' ≠ 2) : matE12 v m v' m' = 0 :=
  matE12_eq_zero hdist fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)

/-- Corollary: $(E_{02}')_{\nu m}^{\nu' m'} = 0$ whenever $m \ne m'$ and $|m - m'| \ne 2$. -/
theorem matE02Deriv_eq_zero_of_ne_of_dist_ne_two {v v' : Fin 2} {m m' : ℕ}
    (hne : m ≠ m') (hdist : Nat.dist m m' ≠ 2) : matE02Deriv v m v' m' = 0 :=
  matE02Deriv_eq_zero hdist fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)

/-- Corollary: $(E_{12}')_{\nu m}^{\nu' m'} = 0$ whenever $m \ne m'$ and $|m - m'| \ne 2$. -/
theorem matE12Deriv_eq_zero_of_ne_of_dist_ne_two {v v' : Fin 2} {m m' : ℕ}
    (hne : m ≠ m') (hdist : Nat.dist m m' ≠ 2) : matE12Deriv v m v' m' = 0 :=
  matE12Deriv_eq_zero hdist fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)

/-! ### Polar Sub-Matrices $F$ and Smooth Representation Helpers -/

/-- Polar overlap sub-matrix $(F_{00})_{lm}^{l'm'}$. -/
def matF00 (l m l' m' : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π,
  normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) * Real.sin θ

/-- Defining formula for `matF00`. -/
theorem matF00_def (l m l' m' : ℕ) :
    matF00 l m l' m' = ∫ θ in (0 : ℝ)..π,
      normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) * Real.sin θ := by
  rfl

/-- Polar cotangent sub-matrix $(F_{01})_{lm}^{l'm'}$. -/
def matF01 (l m l' m' : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π,
  normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) *
    (Real.cos θ / Real.sin θ) * Real.sin θ

/-- Defining formula for `matF01`. -/
theorem matF01_def (l m l' m' : ℕ) :
    matF01 l m l' m' = ∫ θ in (0 : ℝ)..π,
      normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) *
        (Real.cos θ / Real.sin θ) * Real.sin θ := by rfl

/-- Polar double-angle cosine sub-matrix $(F_{02})_{lm}^{l'm'}$. -/
def matF02 (l m l' m' : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π,
  normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) *
    Real.cos (2 * θ) * Real.sin θ

/-- Defining formula for `matF02`. -/
theorem matF02_def (l m l' m' : ℕ) :
    matF02 l m l' m' = ∫ θ in (0 : ℝ)..π,
      normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) *
        Real.cos (2 * θ) * Real.sin θ := by rfl

/-- Polar double-angle sine sub-matrix $(F_{12})_{lm}^{l'm'}$. -/
def matF12 (l m l' m' : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π,
  normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) *
    Real.sin (2 * θ) * Real.sin θ

/-- Defining formula for `matF12`. -/
theorem matF12_def (l m l' m' : ℕ) :
    matF12 l m l' m' = ∫ θ in (0 : ℝ)..π,
      normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) *
        Real.sin (2 * θ) * Real.sin θ := by rfl

/-- Polar derivative sub-matrix $(F_{00}')_{lm}^{l'm'}$. -/
def matF00Deriv (l m l' m' : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π,
  normAssocLegendre l m (Real.cos θ) *
    deriv (fun t ↦ normAssocLegendre l' m' (Real.cos t)) θ * Real.sin θ

/-- Defining formula for `matF00Deriv`. -/
theorem matF00Deriv_def (l m l' m' : ℕ) :
    matF00Deriv l m l' m' = ∫ θ in (0 : ℝ)..π,
      normAssocLegendre l m (Real.cos θ) *
        deriv (fun t ↦ normAssocLegendre l' m' (Real.cos t)) θ * Real.sin θ := by rfl

/-- Polar double-angle cosine derivative sub-matrix $(F_{02}')_{lm}^{l'm'}$. -/
def matF02Deriv (l m l' m' : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π,
  normAssocLegendre l m (Real.cos θ) *
    deriv (fun t ↦ normAssocLegendre l' m' (Real.cos t)) θ * Real.cos (2 * θ) * Real.sin θ

/-- Defining formula for `matF02Deriv`. -/
theorem matF02Deriv_def (l m l' m' : ℕ) :
    matF02Deriv l m l' m' = ∫ θ in (0 : ℝ)..π, normAssocLegendre l m (Real.cos θ) *
      deriv (fun t ↦ normAssocLegendre l' m' (Real.cos t)) θ * Real.cos (2 * θ) * Real.sin θ := by
  rfl

/-- Polar double-angle sine derivative sub-matrix $(F_{12}')_{lm}^{l'm'}$. -/
def matF12Deriv (l m l' m' : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π,
  normAssocLegendre l m (Real.cos θ) *
    deriv (fun t ↦ normAssocLegendre l' m' (Real.cos t)) θ * Real.sin (2 * θ) * Real.sin θ

/-- Defining formula for `matF12Deriv`. -/
theorem matF12Deriv_def (l m l' m' : ℕ) :
    matF12Deriv l m l' m' = ∫ θ in (0 : ℝ)..π, normAssocLegendre l m (Real.cos θ) *
      deriv (fun t ↦ normAssocLegendre l' m' (Real.cos t)) θ * Real.sin (2 * θ) * Real.sin θ := by
  rfl

private lemma integral_Ioo_congr_pi {f g : ℝ → ℝ} (h : ∀ θ ∈ Ioo (0 : ℝ) π, f θ = g θ) :
    ∫ θ in (0 : ℝ)..π, f θ = ∫ θ in (0 : ℝ)..π, g θ := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- Cancellation of $\sin\theta$ in $(F_{01})_{lm}^{l'm'}$ on $(0, \pi)$. -/
theorem matF01_eq_cos (l m l' m' : ℕ) :
    matF01 l m l' m' = ∫ θ in (0 : ℝ)..π,
      normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) * Real.cos θ := by
  rw [matF01_def]
  refine integral_Ioo_congr_pi fun θ hθ ↦ ?_
  have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  field_simp [hs]

private abbrev iterDerivLeg (l m : ℕ) : ℝ[X] := (Polynomial.derivative^[m]) (Polynomial.legendre l)

private lemma continuous_normAssocLegendre (l m : ℕ) : Continuous (normAssocLegendre l m) := by
  rw [show normAssocLegendre l m = fun x ↦ sphNormCoeff l m *
      ((-1 : ℝ) ^ m * (1 - x ^ 2) ^ ((m : ℝ) / 2) * (iterDerivLeg l m).eval x) by
      ext x; rw [normAssocLegendre_def, Real.assocLegendre_natCast]]
  exact continuous_const.mul ((continuous_const.mul (Continuous.rpow_const
    (continuous_const.sub (continuous_id.pow 2)) fun _ ↦ Or.inr (by positivity))).mul
      (iterDerivLeg l m).continuous)

private def smoothNormAssocLegendre (l m : ℕ) (θ : ℝ) : ℝ :=
  sphNormCoeff l m * ((-1 : ℝ) ^ m * Real.sin θ ^ m * (iterDerivLeg l m).eval (Real.cos θ))

private def smoothNormAssocLegendreDeriv (l m : ℕ) (θ : ℝ) : ℝ :=
  sphNormCoeff l m * ((-1 : ℝ) ^ m *
    (((m : ℝ) * Real.sin θ ^ (m - 1) * Real.cos θ) * (iterDerivLeg l m).eval (Real.cos θ) +
      Real.sin θ ^ m * ((iterDerivLeg l m).derivative.eval (Real.cos θ) * (-Real.sin θ))))

private lemma hasDerivAt_smoothNormAssocLegendre (l m : ℕ) (θ : ℝ) :
    HasDerivAt (smoothNormAssocLegendre l m) (smoothNormAssocLegendreDeriv l m θ) θ := by
  have h1 := (Real.hasDerivAt_sin θ).pow m
  have h2 := ((iterDerivLeg l m).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  exact (((h1.fun_mul h2).const_mul ((-1 : ℝ) ^ m)).const_mul (sphNormCoeff l m)
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      dsimp [smoothNormAssocLegendre]; ring)

private lemma continuous_smoothNormAssocLegendreDeriv (l m : ℕ) :
    Continuous (smoothNormAssocLegendreDeriv l m) :=
  continuous_const.mul (continuous_const.mul
    ((((continuous_const.mul (Real.continuous_sin.pow (m - 1))).mul Real.continuous_cos).mul
      ((iterDerivLeg l m).continuous.comp Real.continuous_cos)).add
    ((Real.continuous_sin.pow m).mul
      (((iterDerivLeg l m).derivative.continuous.comp Real.continuous_cos).mul
        Real.continuous_sin.neg))))

private lemma normAssocLegendre_cos_eq_smooth (l m : ℕ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) π) :
    normAssocLegendre l m (Real.cos θ) = smoothNormAssocLegendre l m θ := by
  rw [normAssocLegendre_def, Real.assocLegendre_natCast, smoothNormAssocLegendre,
    show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
    ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul (Real.sin_nonneg_of_mem_Icc hθ),
    show ((2 : ℕ) : ℝ) * ((m : ℝ) / 2) = (m : ℝ) by push_cast; ring, Real.rpow_natCast]

private lemma deriv_normAssocLegendre_cos_eq_smooth (l m : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) :
    deriv (fun t ↦ normAssocLegendre l m (Real.cos t)) θ = smoothNormAssocLegendreDeriv l m θ := by
  have hev : (fun t ↦ normAssocLegendre l m (Real.cos t)) =ᶠ[nhds θ] smoothNormAssocLegendre l m :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hθ) fun t ht ↦
      normAssocLegendre_cos_eq_smooth l m (Ioo_subset_Icc_self ht)
  rw [hev.deriv_eq, (hasDerivAt_smoothNormAssocLegendre l m θ).deriv]

private lemma intervalIntegrable_polar_mul (l m l' m' : ℕ) {w : ℝ → ℝ} (hw : Continuous w) :
    IntervalIntegrable
      (fun θ ↦ normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) * w θ)
      volume 0 π :=
  ((((continuous_normAssocLegendre l m).comp Real.continuous_cos).mul
    ((continuous_normAssocLegendre l' m').comp Real.continuous_cos)).mul hw).intervalIntegrable _ _

private lemma intervalIntegrable_polar_deriv_mul (l m l' m' : ℕ) {w : ℝ → ℝ} (hw : Continuous w) :
    IntervalIntegrable
      (fun θ ↦ normAssocLegendre l m (Real.cos θ) *
        deriv (fun t ↦ normAssocLegendre l' m' (Real.cos t)) θ * w θ) volume 0 π := by
  have hg : IntervalIntegrable
      (fun θ ↦ normAssocLegendre l m (Real.cos θ) * smoothNormAssocLegendreDeriv l' m' θ * w θ)
      volume 0 π := ((((continuous_normAssocLegendre l m).comp Real.continuous_cos).mul
        (continuous_smoothNormAssocLegendreDeriv l' m')).mul hw).intervalIntegrable _ _
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mpr
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp hg).congr_fun
      (fun θ hθ ↦ by rw [deriv_normAssocLegendre_cos_eq_smooth l' m' hθ]) measurableSet_Ioo)

/-! ### Angular Interaction Matrices $U_{ij}, V_{ij}, W_{ij}$ and Galerkin Matrix $D_{ij}$ -/

/-- Geometric angular interaction matrix $(U_{ij})_{\nu l m}^{\nu' l' m'}$. -/
def angularU (i j : Fin 3) (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) : ℝ :=
  sphereInner (realSphericalHarmonic l m v)
    (fun θ φ ↦ realSphericalHarmonic l' m' v' θ φ * rHat θ φ i * rHat θ φ j)

/-- Defining formula for `angularU`. -/
theorem angularU_def (i j : Fin 3) (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularU i j v l m v' l' m' = sphereInner (realSphericalHarmonic l m v)
      (fun θ φ ↦ realSphericalHarmonic l' m' v' θ φ * rHat θ φ i * rHat θ φ j) := by rfl

/-- Polar-derivative angular interaction matrix $(V_{ij})_{\nu l m}^{\nu' l' m'}$. -/
def angularV (i j : Fin 3) (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) : ℝ :=
  sphereInner (realSphericalHarmonic l m v)
    (fun θ φ ↦ deriv (fun t ↦ realSphericalHarmonic l' m' v' t φ) θ *
      thetaHat θ φ i * rHat θ φ j)

/-- Defining formula for `angularV`. -/
theorem angularV_def (i j : Fin 3) (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularV i j v l m v' l' m' = sphereInner (realSphericalHarmonic l m v)
      (fun θ φ ↦ deriv (fun t ↦ realSphericalHarmonic l' m' v' t φ) θ *
        thetaHat θ φ i * rHat θ φ j) := by rfl

/-- Azimuthal-derivative angular interaction matrix $(W_{ij})_{\nu l m}^{\nu' l' m'}$. -/
def angularW (i j : Fin 3) (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) : ℝ :=
  sphereInner (realSphericalHarmonic l m v)
    (fun θ φ ↦ deriv (fun ψ ↦ realSphericalHarmonic l' m' v' θ ψ) φ *
      (phiHat φ i * rHat θ φ j / Real.sin θ))

/-- Defining formula for `angularW`. -/
theorem angularW_def (i j : Fin 3) (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularW i j v l m v' l' m' = sphereInner (realSphericalHarmonic l m v)
      (fun θ φ ↦ deriv (fun ψ ↦ realSphericalHarmonic l' m' v' θ ψ) φ *
        (phiHat φ i * rHat θ φ j / Real.sin θ)) := by rfl

/-- Galerkin convection matrix entry $(D_{ij})_{\nu l m n}^{\nu' l' m' n'}$. -/
def galerkinD (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (i j : Fin 3)
    (v : Fin 2) (l m n : ℕ) (v' : Fin 2) (l' m' n' : ℕ) : ℝ :=
  angularU i j v l m v' l' m' * (2 * radialConvS s Φ l l' n n') +
    (angularV i j v l m v' l' m' + angularW i j v l m v' l' m') * radialCrossO s Φ l l' n n'

/-- Defining formula for `galerkinD`. -/
theorem galerkinD_def (s : ℝ) (Φ : ℕ → ℕ → ℝ[X]) (i j : Fin 3)
    (v : Fin 2) (l m n : ℕ) (v' : Fin 2) (l' m' n' : ℕ) :
    galerkinD s Φ i j v l m n v' l' m' n' =
      angularU i j v l m v' l' m' * (2 * radialConvS s Φ l l' n n') +
        (angularV i j v l m v' l' m' + angularW i j v l m v' l' m') *
          radialCrossO s Φ l l' n n' := by rfl

/-! ### All 27 Appendix A Assembly Identities -/

private lemma rHat_zero (θ φ : ℝ) : rHat θ φ 0 = Real.sin θ * Real.cos φ := by simp [rHat_def]
private lemma rHat_one (θ φ : ℝ) : rHat θ φ 1 = Real.sin θ * Real.sin φ := by simp [rHat_def]
private lemma rHat_two (θ φ : ℝ) : rHat θ φ 2 = Real.cos θ := by simp [rHat_def]
private lemma thetaHat_zero (θ φ : ℝ) : thetaHat θ φ 0 = Real.cos θ * Real.cos φ := by
  simp [thetaHat_def]
private lemma thetaHat_one (θ φ : ℝ) : thetaHat θ φ 1 = Real.cos θ * Real.sin φ := by
  simp [thetaHat_def]
private lemma thetaHat_two (θ φ : ℝ) : thetaHat θ φ 2 = -Real.sin θ := by simp [thetaHat_def]
private lemma phiHat_zero (φ : ℝ) : phiHat φ 0 = -Real.sin φ := by simp [phiHat_def]
private lemma phiHat_one (φ : ℝ) : phiHat φ 1 = Real.cos φ := by simp [phiHat_def]
private lemma phiHat_two (φ : ℝ) : phiHat φ 2 = 0 := by simp [phiHat_def]

private lemma sin_sq_eq (θ : ℝ) : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
  rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ]
private lemma cos_sq_eq (θ : ℝ) : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
  rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq θ]
private lemma sin_mul_cos_eq (θ : ℝ) : Real.sin θ * Real.cos θ = Real.sin (2 * θ) / 2 := by
  rw [Real.sin_two_mul]; ring

private lemma sphereInner_sep_mul (c : ℝ) (P E : ℝ → ℝ) :
    ∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), (c * P θ) * E φ) * Real.sin θ =
      c * (∫ θ in (0 : ℝ)..π, P θ * Real.sin θ) * (∫ φ in (0 : ℝ)..(2 * π), E φ) := by
  simp_rw [intervalIntegral.integral_const_mul]
  rw [show (fun θ ↦ c * P θ * (∫ φ in (0 : ℝ)..(2 * π), E φ) * Real.sin θ) =
      fun θ ↦ c * (P θ * Real.sin θ) * (∫ φ in (0 : ℝ)..(2 * π), E φ) by ext θ; ring,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

private lemma integral_mul_lin {a b s : ℝ} {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b) :
    ∫ x in a..b, f x * (1 + s * g x) = (∫ x in a..b, f x) + s * ∫ x in a..b, f x * g x := by
  rw [show (fun x ↦ f x * (1 + s * g x)) = fun x ↦ f x + s * (f x * g x) by ext x; ring,
    intervalIntegral.integral_add hf (hfg.const_mul s), intervalIntegral.integral_const_mul]

private lemma angularU_sep (i j : Fin 3) (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ)
    (c : ℝ) (P E : ℝ → ℝ) (h : ∀ θ φ, rHat θ φ i * rHat θ φ j = c * P θ * E φ) :
    angularU i j v l m v' l' m' =
      c * (∫ θ in (0 : ℝ)..π, normAssocLegendre l m (Real.cos θ) *
            normAssocLegendre l' m' (Real.cos θ) * P θ * Real.sin θ) *
        (∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * azimuthalBasis m' v' φ * E φ) := by
  rw [angularU_def, sphereInner_def]
  simp_rw [realSphericalHarmonic_def, show ∀ θ φ, normAssocLegendre l m (Real.cos θ) *
        azimuthalBasis m v φ * (normAssocLegendre l' m' (Real.cos θ) * azimuthalBasis m' v' φ *
          rHat θ φ i * rHat θ φ j) =
      (c * (normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) * P θ)) *
        (azimuthalBasis m v φ * azimuthalBasis m' v' φ * E φ) by
      intro θ φ; linear_combination (normAssocLegendre l m (Real.cos θ) *
        normAssocLegendre l' m' (Real.cos θ) * azimuthalBasis m v φ * azimuthalBasis m' v' φ) *
        h θ φ]
  exact sphereInner_sep_mul c _ _

private lemma angularV_sep (i j : Fin 3) (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ)
    (c : ℝ) (P E : ℝ → ℝ) (h : ∀ θ φ, thetaHat θ φ i * rHat θ φ j = c * P θ * E φ) :
    angularV i j v l m v' l' m' =
      c * (∫ θ in (0 : ℝ)..π, normAssocLegendre l m (Real.cos θ) *
            deriv (fun t ↦ normAssocLegendre l' m' (Real.cos t)) θ * P θ * Real.sin θ) *
        (∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * azimuthalBasis m' v' φ * E φ) := by
  rw [angularV_def, sphereInner_def]
  have hd : ∀ θ φ, deriv (fun t ↦ realSphericalHarmonic l' m' v' t φ) θ =
      deriv (fun t ↦ normAssocLegendre l' m' (Real.cos t)) θ * azimuthalBasis m' v' φ := by
    intro θ φ
    rw [show (fun t ↦ realSphericalHarmonic l' m' v' t φ) =
        fun t ↦ azimuthalBasis m' v' φ * normAssocLegendre l' m' (Real.cos t) by
          ext t; rw [realSphericalHarmonic_def]; ring, deriv_const_mul_field]; ring
  simp_rw [hd, realSphericalHarmonic_def, show ∀ θ φ, normAssocLegendre l m (Real.cos θ) *
        azimuthalBasis m v φ * (deriv (fun t ↦ normAssocLegendre l' m' (Real.cos t)) θ *
          azimuthalBasis m' v' φ * thetaHat θ φ i * rHat θ φ j) =
      (c * (normAssocLegendre l m (Real.cos θ) *
          deriv (fun t ↦ normAssocLegendre l' m' (Real.cos t)) θ * P θ)) *
        (azimuthalBasis m v φ * azimuthalBasis m' v' φ * E φ) by
      intro θ φ; linear_combination (normAssocLegendre l m (Real.cos θ) *
        deriv (fun t ↦ normAssocLegendre l' m' (Real.cos t)) θ * azimuthalBasis m v φ *
        azimuthalBasis m' v' φ) * h θ φ]
  exact sphereInner_sep_mul c _ _

private lemma angularW_sep (i j : Fin 3) (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ)
    (c : ℝ) (P E : ℝ → ℝ)
    (h : ∀ θ ∈ Ioo (0 : ℝ) π, ∀ φ, phiHat φ i * rHat θ φ j / Real.sin θ = c * P θ * E φ) :
    angularW i j v l m v' l' m' =
      c * (∫ θ in (0 : ℝ)..π, normAssocLegendre l m (Real.cos θ) *
            normAssocLegendre l' m' (Real.cos θ) * P θ * Real.sin θ) *
        (∫ φ in (0 : ℝ)..(2 * π), azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ * E φ) := by
  rw [angularW_def, sphereInner_def]
  have hd : ∀ θ φ, deriv (fun ψ ↦ realSphericalHarmonic l' m' v' θ ψ) φ =
      normAssocLegendre l' m' (Real.cos θ) * deriv (azimuthalBasis m' v') φ := fun θ φ ↦ by
    rw [show (fun ψ ↦ realSphericalHarmonic l' m' v' θ ψ) =
        fun ψ ↦ normAssocLegendre l' m' (Real.cos θ) * azimuthalBasis m' v' ψ by
          ext ψ; exact realSphericalHarmonic_def l' m' v' θ ψ, deriv_const_mul_field]
  rw [show ∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π), realSphericalHarmonic l m v θ φ *
        (deriv (fun ψ ↦ realSphericalHarmonic l' m' v' θ ψ) φ *
          (phiHat φ i * rHat θ φ j / Real.sin θ))) * Real.sin θ =
      ∫ θ in (0 : ℝ)..π, (∫ φ in (0 : ℝ)..(2 * π),
        (c * (normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) * P θ)) *
          (azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ * E φ)) * Real.sin θ from
    integral_Ioo_congr_pi fun θ hθ ↦ by
      congr 1; congr 1; ext φ; rw [realSphericalHarmonic_def, hd, h θ hθ φ]; ring]
  exact sphereInner_sep_mul c _ _

private lemma integral_az_cos2 (s : ℝ) (v v' : Fin 2) (m m' : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * π),
      azimuthalBasis m v φ * azimuthalBasis m' v' φ * (1 + s * Real.cos (2 * φ)) =
      matE00 v m v' m' + s * matE02 v m v' m' := by
  have h1 : Continuous fun φ ↦ azimuthalBasis m v φ * azimuthalBasis m' v' φ :=
    (continuous_azimuthalBasis m v).mul (continuous_azimuthalBasis m' v')
  have h2 : Continuous fun φ ↦
      (azimuthalBasis m v φ * azimuthalBasis m' v' φ) * Real.cos (2 * φ) := h1.mul (by fun_prop)
  rw [integral_mul_lin (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _), matE00_def,
    matE02_def]

private lemma integral_azDeriv_cos2 (s : ℝ) (v v' : Fin 2) (m m' : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * π),
      azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ * (1 + s * Real.cos (2 * φ)) =
      matE00Deriv v m v' m' + s * matE02Deriv v m v' m' := by
  have h1 : Continuous fun φ ↦ azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ :=
    (continuous_azimuthalBasis m v).mul (continuous_deriv_azimuthalBasis m' v')
  have h2 : Continuous fun φ ↦
      (azimuthalBasis m v φ * deriv (azimuthalBasis m' v') φ) * Real.cos (2 * φ) :=
    h1.mul (by fun_prop)
  rw [integral_mul_lin (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _), matE00Deriv_def,
    matE02Deriv_def]

private lemma integral_mul_lin_sin {s : ℝ} {f : ℝ → ℝ}
    (h1 : IntervalIntegrable (fun θ ↦ f θ * Real.sin θ) volume 0 π)
    (h2 : IntervalIntegrable (fun θ ↦ f θ * (Real.cos (2 * θ) * Real.sin θ)) volume 0 π) :
    ∫ θ in (0 : ℝ)..π, f θ * (1 + s * Real.cos (2 * θ)) * Real.sin θ =
      (∫ θ in (0 : ℝ)..π, f θ * Real.sin θ) +
        s * ∫ θ in (0 : ℝ)..π, f θ * Real.cos (2 * θ) * Real.sin θ := by
  rw [show (fun θ ↦ f θ * (1 + s * Real.cos (2 * θ)) * Real.sin θ) =
      fun θ ↦ f θ * Real.sin θ + s * (f θ * (Real.cos (2 * θ) * Real.sin θ)) by ext θ; ring,
    intervalIntegral.integral_add h1 (h2.const_mul s), intervalIntegral.integral_const_mul]
  congr 1; congr 1; congr 1; ext θ; ring

private lemma integral_pol_cos2 (s : ℝ) (l m l' m' : ℕ) :
    ∫ θ in (0 : ℝ)..π, normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m' (Real.cos θ) *
      (1 + s * Real.cos (2 * θ)) * Real.sin θ = matF00 l m l' m' + s * matF02 l m l' m' := by
  rw [integral_mul_lin_sin (intervalIntegrable_polar_mul l m l' m' Real.continuous_sin)
    (intervalIntegrable_polar_mul l m l' m' (w := fun θ ↦ Real.cos (2 * θ) * Real.sin θ)
      (by fun_prop)), matF00_def, matF02_def]

private lemma integral_polDeriv_cos2 (s : ℝ) (l m l' m' : ℕ) :
    ∫ θ in (0 : ℝ)..π, normAssocLegendre l m (Real.cos θ) *
      deriv (fun t ↦ normAssocLegendre l' m' (Real.cos t)) θ *
      (1 + s * Real.cos (2 * θ)) * Real.sin θ =
      matF00Deriv l m l' m' + s * matF02Deriv l m l' m' := by
  rw [integral_mul_lin_sin (intervalIntegrable_polar_deriv_mul l m l' m' Real.continuous_sin)
    (intervalIntegrable_polar_deriv_mul l m l' m' (w := fun θ ↦ Real.cos (2 * θ) * Real.sin θ)
      (by fun_prop)), matF00Deriv_def, matF02Deriv_def]

/-- Symmetry $(U_{ij}) = (U_{ji})$. -/
theorem angularU_comm (i j : Fin 3) (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularU i j v l m v' l' m' = angularU j i v l m v' l' m' := by
  simp only [angularU_def, sphereInner_def]; congr 1; ext θ; congr 1; congr 1; ext φ; ring

/-- Assembly identity for $U_{11}$: $(U_{11}) = \frac{1}{4}(F_{00} - F_{02})(E_{00} + E_{02})$. -/
theorem angularU_zero_zero (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularU 0 0 v l m v' l' m' =
      (1 / 4 : ℝ) * (matF00 l m l' m' - matF02 l m l' m') *
        (matE00 v m v' m' + matE02 v m v' m') := by
  rw [angularU_sep 0 0 v l m v' l' m' (1 / 4) (fun θ ↦ 1 + (-1) * Real.cos (2 * θ))
      (fun φ ↦ 1 + 1 * Real.cos (2 * φ)) (fun θ φ ↦ by
        rw [rHat_zero]; linear_combination Real.cos φ ^ 2 * sin_sq_eq θ +
          ((1 - Real.cos (2 * θ)) / 2) * cos_sq_eq φ),
    integral_pol_cos2, integral_az_cos2]; ring

/-- Assembly identity for $U_{22}$: $(U_{22}) = \frac{1}{4}(F_{00} - F_{02})(E_{00} - E_{02})$. -/
theorem angularU_one_one (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularU 1 1 v l m v' l' m' =
      (1 / 4 : ℝ) * (matF00 l m l' m' - matF02 l m l' m') *
        (matE00 v m v' m' - matE02 v m v' m') := by
  rw [angularU_sep 1 1 v l m v' l' m' (1 / 4) (fun θ ↦ 1 + (-1) * Real.cos (2 * θ))
      (fun φ ↦ 1 + (-1) * Real.cos (2 * φ)) (fun θ φ ↦ by
        rw [rHat_one]; linear_combination Real.sin φ ^ 2 * sin_sq_eq θ +
          ((1 - Real.cos (2 * θ)) / 2) * sin_sq_eq φ),
    integral_pol_cos2, integral_az_cos2]; ring

/-- Assembly identity for $U_{33}$: $(U_{33}) = \frac{1}{2}(F_{00} + F_{02}) E_{00}$. -/
theorem angularU_two_two_eq_matE00 (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularU 2 2 v l m v' l' m' =
      (1 / 2 : ℝ) * (matF00 l m l' m' + matF02 l m l' m') * matE00 v m v' m' := by
  rw [angularU_sep 2 2 v l m v' l' m' (1 / 2) (fun θ ↦ 1 + 1 * Real.cos (2 * θ)) (fun _ ↦ 1)
      (fun θ φ ↦ by rw [rHat_two]; linear_combination cos_sq_eq θ), integral_pol_cos2]
  simp only [mul_one, one_mul, ← matE00_def]

/-- Assembly identity for $U_{33}$ with Kronecker delta $\delta_{\nu m}^{\nu' m'}$. -/
theorem angularU_two_two {v v' : Fin 2} {m m' : ℕ} (hv : v.val ≤ m) (hv' : v'.val ≤ m')
    (l l' : ℕ) :
    angularU 2 2 v l m v' l' m' = (1 / 2 : ℝ) * (matF00 l m l' m' + matF02 l m l' m') *
      (if (v, m) = (v', m') then 1 else 0) := by
  rw [angularU_two_two_eq_matE00, matE00_eq_delta hv hv']

/-- Assembly identity for $U_{12}$: $(U_{12}) = \frac{1}{4}(F_{00} - F_{02}) E_{12}$. -/
theorem angularU_zero_one (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularU 0 1 v l m v' l' m' =
      (1 / 4 : ℝ) * (matF00 l m l' m' - matF02 l m l' m') * matE12 v m v' m' := by
  rw [angularU_sep 0 1 v l m v' l' m' (1 / 4) (fun θ ↦ 1 + (-1) * Real.cos (2 * θ))
      (fun φ ↦ Real.sin (2 * φ)) (fun θ φ ↦ by
        rw [rHat_zero, rHat_one]; linear_combination Real.sin φ * Real.cos φ * sin_sq_eq θ +
          ((1 - Real.cos (2 * θ)) / 2) * sin_mul_cos_eq φ),
    integral_pol_cos2, ← matE12_def]; ring

/-- Assembly identity for $U_{21}$: $(U_{21}) = \frac{1}{4}(F_{00} - F_{02}) E_{12}$. -/
theorem angularU_one_zero (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularU 1 0 v l m v' l' m' =
      (1 / 4 : ℝ) * (matF00 l m l' m' - matF02 l m l' m') * matE12 v m v' m' :=
  (angularU_comm 1 0 v l m v' l' m').trans (angularU_zero_one v l m v' l' m')

/-- Assembly identity for $U_{13}$: $(U_{13}) = \frac{1}{2} F_{12} E_{01}$. -/
theorem angularU_zero_two (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularU 0 2 v l m v' l' m' = (1 / 2 : ℝ) * matF12 l m l' m' * matE01 v m v' m' := by
  rw [angularU_sep 0 2 v l m v' l' m' (1 / 2) (fun θ ↦ Real.sin (2 * θ)) Real.cos
      (fun θ φ ↦ by rw [rHat_zero, rHat_two]; linear_combination Real.cos φ * sin_mul_cos_eq θ),
    ← matF12_def, ← matE01_def]

/-- Assembly identity for $U_{31}$: $(U_{31}) = \frac{1}{2} F_{12} E_{01}$. -/
theorem angularU_two_zero (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularU 2 0 v l m v' l' m' = (1 / 2 : ℝ) * matF12 l m l' m' * matE01 v m v' m' :=
  (angularU_comm 2 0 v l m v' l' m').trans (angularU_zero_two v l m v' l' m')

/-- Assembly identity for $U_{23}$: $(U_{23}) = \frac{1}{2} F_{12} E_{11}$. -/
theorem angularU_one_two (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularU 1 2 v l m v' l' m' = (1 / 2 : ℝ) * matF12 l m l' m' * matE11 v m v' m' := by
  rw [angularU_sep 1 2 v l m v' l' m' (1 / 2) (fun θ ↦ Real.sin (2 * θ)) Real.sin
      (fun θ φ ↦ by rw [rHat_one, rHat_two]; linear_combination Real.sin φ * sin_mul_cos_eq θ),
    ← matF12_def, ← matE11_def]

/-- Assembly identity for $U_{32}$: $(U_{32}) = \frac{1}{2} F_{12} E_{11}$. -/
theorem angularU_two_one (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularU 2 1 v l m v' l' m' = (1 / 2 : ℝ) * matF12 l m l' m' * matE11 v m v' m' :=
  (angularU_comm 2 1 v l m v' l' m').trans (angularU_one_two v l m v' l' m')

/-- Assembly identity for $V_{11}$: $(V_{11}) = \frac{1}{4} F_{12}' (E_{00} + E_{02})$. -/
theorem angularV_zero_zero (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularV 0 0 v l m v' l' m' =
      (1 / 4 : ℝ) * matF12Deriv l m l' m' * (matE00 v m v' m' + matE02 v m v' m') := by
  rw [angularV_sep 0 0 v l m v' l' m' (1 / 4) (fun θ ↦ Real.sin (2 * θ))
      (fun φ ↦ 1 + 1 * Real.cos (2 * φ)) (fun θ φ ↦ by
        rw [thetaHat_zero, rHat_zero]; linear_combination Real.cos φ ^ 2 * sin_mul_cos_eq θ +
          (Real.sin (2 * θ) / 2) * cos_sq_eq φ),
    ← matF12Deriv_def, integral_az_cos2]; ring

/-- Assembly identity for $V_{22}$: $(V_{22}) = \frac{1}{4} F_{12}' (E_{00} - E_{02})$. -/
theorem angularV_one_one (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularV 1 1 v l m v' l' m' =
      (1 / 4 : ℝ) * matF12Deriv l m l' m' * (matE00 v m v' m' - matE02 v m v' m') := by
  rw [angularV_sep 1 1 v l m v' l' m' (1 / 4) (fun θ ↦ Real.sin (2 * θ))
      (fun φ ↦ 1 + (-1) * Real.cos (2 * φ)) (fun θ φ ↦ by
        rw [thetaHat_one, rHat_one]; linear_combination Real.sin φ ^ 2 * sin_mul_cos_eq θ +
          (Real.sin (2 * θ) / 2) * sin_sq_eq φ),
    ← matF12Deriv_def, integral_az_cos2]; ring

/-- Assembly identity for $V_{33}$: $(V_{33}) = -\frac{1}{2} F_{12}' E_{00}$. -/
theorem angularV_two_two_eq_matE00 (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularV 2 2 v l m v' l' m' = -(1 / 2 : ℝ) * matF12Deriv l m l' m' * matE00 v m v' m' := by
  rw [angularV_sep 2 2 v l m v' l' m' (-(1 / 2)) (fun θ ↦ Real.sin (2 * θ)) (fun _ ↦ 1)
      (fun θ φ ↦ by rw [thetaHat_two, rHat_two]; linear_combination -sin_mul_cos_eq θ),
    ← matF12Deriv_def]
  simp only [mul_one, ← matE00_def]

/-- Assembly identity for $V_{33}$ with Kronecker delta $\delta_{\nu m}^{\nu' m'}$. -/
theorem angularV_two_two {v v' : Fin 2} {m m' : ℕ} (hv : v.val ≤ m) (hv' : v'.val ≤ m')
    (l l' : ℕ) :
    angularV 2 2 v l m v' l' m' =
      -(1 / 2 : ℝ) * matF12Deriv l m l' m' * (if (v, m) = (v', m') then 1 else 0) := by
  rw [angularV_two_two_eq_matE00, matE00_eq_delta hv hv']

/-- Assembly identity for $V_{12}$: $(V_{12}) = \frac{1}{4} F_{12}' E_{12}$. -/
theorem angularV_zero_one (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularV 0 1 v l m v' l' m' = (1 / 4 : ℝ) * matF12Deriv l m l' m' * matE12 v m v' m' := by
  rw [angularV_sep 0 1 v l m v' l' m' (1 / 4) (fun θ ↦ Real.sin (2 * θ))
      (fun φ ↦ Real.sin (2 * φ)) (fun θ φ ↦ by
        rw [thetaHat_zero, rHat_one]
        linear_combination Real.sin φ * Real.cos φ * sin_mul_cos_eq θ +
          (Real.sin (2 * θ) / 2) * sin_mul_cos_eq φ),
    ← matF12Deriv_def, ← matE12_def]

/-- Assembly identity for $V_{21}$: $(V_{21}) = \frac{1}{4} F_{12}' E_{12}$. -/
theorem angularV_one_zero (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularV 1 0 v l m v' l' m' = (1 / 4 : ℝ) * matF12Deriv l m l' m' * matE12 v m v' m' := by
  rw [← angularV_zero_one, angularV_def, angularV_def, sphereInner_def, sphereInner_def]
  congr 1; ext θ; congr 1; congr 1; ext φ
  rw [thetaHat_one, thetaHat_zero, rHat_zero, rHat_one]; ring

/-- Assembly identity for $V_{13}$: $(V_{13}) = \frac{1}{2}(F_{00}' + F_{02}') E_{01}$. -/
theorem angularV_zero_two (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularV 0 2 v l m v' l' m' =
      (1 / 2 : ℝ) * (matF00Deriv l m l' m' + matF02Deriv l m l' m') * matE01 v m v' m' := by
  rw [angularV_sep 0 2 v l m v' l' m' (1 / 2) (fun θ ↦ 1 + 1 * Real.cos (2 * θ)) Real.cos
      (fun θ φ ↦ by rw [thetaHat_zero, rHat_two]; linear_combination Real.cos φ * cos_sq_eq θ),
    integral_polDeriv_cos2, ← matE01_def]; ring

/-- Assembly identity for $V_{23}$: $(V_{23}) = \frac{1}{2}(F_{00}' + F_{02}') E_{11}$. -/
theorem angularV_one_two (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularV 1 2 v l m v' l' m' =
      (1 / 2 : ℝ) * (matF00Deriv l m l' m' + matF02Deriv l m l' m') * matE11 v m v' m' := by
  rw [angularV_sep 1 2 v l m v' l' m' (1 / 2) (fun θ ↦ 1 + 1 * Real.cos (2 * θ)) Real.sin
      (fun θ φ ↦ by rw [thetaHat_one, rHat_two]; linear_combination Real.sin φ * cos_sq_eq θ),
    integral_polDeriv_cos2, ← matE11_def]; ring

/-- Assembly identity for $V_{31}$: $(V_{31}) = -\frac{1}{2}(F_{00}' - F_{02}') E_{01}$. -/
theorem angularV_two_zero (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularV 2 0 v l m v' l' m' =
      -(1 / 2 : ℝ) * (matF00Deriv l m l' m' - matF02Deriv l m l' m') * matE01 v m v' m' := by
  rw [angularV_sep 2 0 v l m v' l' m' (-(1 / 2)) (fun θ ↦ 1 + (-1) * Real.cos (2 * θ)) Real.cos
      (fun θ φ ↦ by rw [thetaHat_two, rHat_zero]; linear_combination -Real.cos φ * sin_sq_eq θ),
    integral_polDeriv_cos2, ← matE01_def]; ring

/-- Assembly identity for $V_{32}$: $(V_{32}) = -\frac{1}{2}(F_{00}' - F_{02}') E_{11}$. -/
theorem angularV_two_one (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularV 2 1 v l m v' l' m' =
      -(1 / 2 : ℝ) * (matF00Deriv l m l' m' - matF02Deriv l m l' m') * matE11 v m v' m' := by
  rw [angularV_sep 2 1 v l m v' l' m' (-(1 / 2)) (fun θ ↦ 1 + (-1) * Real.cos (2 * θ)) Real.sin
      (fun θ φ ↦ by rw [thetaHat_two, rHat_one]; linear_combination -Real.sin φ * sin_sq_eq θ),
    integral_polDeriv_cos2, ← matE11_def]; ring

private lemma div_sin_cancel {θ a b : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) :
    a * (Real.sin θ * b) / Real.sin θ = a * b := by
  have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'; field_simp [hs]

/-- Assembly identity for $W_{11}$: $(W_{11}) = -\frac{1}{2} F_{00} E_{12}'$. -/
theorem angularW_zero_zero (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularW 0 0 v l m v' l' m' = -(1 / 2 : ℝ) * matF00 l m l' m' * matE12Deriv v m v' m' := by
  rw [angularW_sep 0 0 v l m v' l' m' (-(1 / 2)) (fun _ ↦ 1) (fun φ ↦ Real.sin (2 * φ))
      (fun θ hθ φ ↦ by
        rw [phiHat_zero, rHat_zero, div_sin_cancel hθ]; linear_combination -sin_mul_cos_eq φ),
    ← matE12Deriv_def]; simp only [mul_one, ← matF00_def]

/-- Assembly identity for $W_{22}$: $(W_{22}) = -W_{11}$. -/
theorem angularW_one_one (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularW 1 1 v l m v' l' m' = -angularW 0 0 v l m v' l' m' := by
  rw [angularW_def, angularW_def, sphereInner_def, sphereInner_def, ← intervalIntegral.integral_neg]
  congr 1; ext θ; rw [← neg_mul, ← intervalIntegral.integral_neg]
  congr 1; congr 1; ext φ; rw [phiHat_one, phiHat_zero, rHat_one, rHat_zero]; ring

/-- Assembly identities for $W_{3j}$ ($j \in \{1, 2, 3\}$): $(W_{3j}) = 0$. -/
theorem angularW_two_left (j : Fin 3) (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularW 2 j v l m v' l' m' = 0 := by simp [angularW_def, sphereInner_def, phiHat_two]

/-- Assembly identity for $W_{12}$: $(W_{12}) = -\frac{1}{2} F_{00} (E_{00}' - E_{02}')$. -/
theorem angularW_zero_one (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularW 0 1 v l m v' l' m' =
      -(1 / 2 : ℝ) * matF00 l m l' m' * (matE00Deriv v m v' m' - matE02Deriv v m v' m') := by
  rw [angularW_sep 0 1 v l m v' l' m' (-(1 / 2)) (fun _ ↦ 1) (fun φ ↦ 1 + (-1) * Real.cos (2 * φ))
      (fun θ hθ φ ↦ by
        rw [phiHat_zero, rHat_one, div_sin_cancel hθ]; linear_combination -sin_sq_eq φ),
    integral_azDeriv_cos2]; simp only [mul_one, ← matF00_def]; ring

/-- Assembly identity for $W_{21}$: $(W_{21}) = \frac{1}{2} F_{00} (E_{00}' + E_{02}')$. -/
theorem angularW_one_zero (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularW 1 0 v l m v' l' m' =
      (1 / 2 : ℝ) * matF00 l m l' m' * (matE00Deriv v m v' m' + matE02Deriv v m v' m') := by
  rw [angularW_sep 1 0 v l m v' l' m' (1 / 2) (fun _ ↦ 1) (fun φ ↦ 1 + 1 * Real.cos (2 * φ))
      (fun θ hθ φ ↦ by
        rw [phiHat_one, rHat_zero, div_sin_cancel hθ]; linear_combination cos_sq_eq φ),
    integral_azDeriv_cos2]; simp only [mul_one, ← matF00_def]; ring

/-- Assembly identity for $W_{13}$: $(W_{13}) = -F_{01} E_{11}'$. -/
theorem angularW_zero_two (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularW 0 2 v l m v' l' m' = -matF01 l m l' m' * matE11Deriv v m v' m' := by
  rw [angularW_sep 0 2 v l m v' l' m' (-1) (fun θ ↦ Real.cos θ / Real.sin θ) Real.sin
      (fun θ _ φ ↦ by rw [phiHat_zero, rHat_two]; ring), ← matF01_def, ← matE11Deriv_def]; ring

/-- Assembly identity for $W_{23}$: $(W_{23}) = F_{01} E_{01}'$. -/
theorem angularW_one_two (v : Fin 2) (l m : ℕ) (v' : Fin 2) (l' m' : ℕ) :
    angularW 1 2 v l m v' l' m' = matF01 l m l' m' * matE01Deriv v m v' m' := by
  rw [angularW_sep 1 2 v l m v' l' m' 1 (fun θ ↦ Real.cos θ / Real.sin θ) Real.cos
      (fun θ _ φ ↦ by rw [phiHat_one, rHat_two]; ring), ← matF01_def, ← matE01Deriv_def]; ring

/-! ### Polar Bandwidth-2 Counterexamples and Cancellation in $V + W$ -/

private lemma integral_cos_mul_sin_eq_Icc {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ θ in (0 : ℝ)..π, f (Real.cos θ) * Real.sin θ = ∫ x in (-1 : ℝ)..1, f x := by
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := π)
    (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := f)
    (fun θ _ ↦ Real.hasDerivAt_cos θ) Real.continuous_sin.neg.continuousOn hf
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1,
    show (fun θ ↦ (f ∘ Real.cos) θ * -Real.sin θ) = fun θ ↦ -(f (Real.cos θ) * Real.sin θ) by
      ext θ; simp, intervalIntegral.integral_neg] at hsub
  linarith

private lemma deriv2_legendre_four :
    (Polynomial.derivative^[2]) (Polynomial.legendre 4) =
      C (105 / 2 : ℝ) * X ^ 2 - C (15 / 2 : ℝ) := by
  let P : ℝ[X] := C (35 / 8 : ℝ) * X ^ 4 - C (15 / 4 : ℝ) * X ^ 2 + C (3 / 8 : ℝ)
  have hreg : ∀ (k : ℕ), k < 4 → (k : ℝ) + (4 : ℕ) + 0 + 0 + 1 ≠ 0 := fun _ _ ↦ by positivity
  have hd1 : P.derivative = C (35 / 2 : ℝ) * X ^ 3 - C (15 / 2 : ℝ) * X := by
    refine Polynomial.funext fun x ↦ ?_; dsimp [P]; simp [derivative_add, derivative_sub]; ring
  have hd2 : P.derivative.derivative = C (105 / 2 : ℝ) * X ^ 2 - C (15 / 2 : ℝ) := by
    rw [hd1]; refine Polynomial.funext fun x ↦ ?_; simp [derivative_sub]; ring
  have hL := Polynomial.eq_C_mul_jacobiPoly_of_ode (K := ℝ) 0 0 4 hreg
    (le_of_eq (Polynomial.natDegree_legendre 4)) (by
      have h := Polynomial.legendre_ode 4
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h
      convert h using 1; simp only [sub_self, map_zero, zero_sub, zero_add]; norm_num; ring)
  have hPdeg : P.natDegree ≤ 4 := by
    dsimp [P]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans
      (Polynomial.natDegree_sub_le _ _) (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _)
        (by simp)) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))) (by simp))
  have hP := Polynomial.eq_C_mul_jacobiPoly_of_ode (K := ℝ) 0 0 4 hreg hPdeg
    (by rw [hd2, hd1]; refine Polynomial.funext fun x ↦ ?_; dsimp [P]; simp; ring)
  have hJ1 : (Polynomial.jacobiPoly ℝ 0 0 4).eval 1 = 1 := by
    rw [Polynomial.eval_one_jacobiPoly]; norm_num [Ring.choose]
  have hL1 := congrArg (Polynomial.eval 1) hL
  have hP1 := congrArg (Polynomial.eval 1) hP
  rw [Polynomial.legendre_eval_one, Polynomial.eval_mul, Polynomial.eval_C, hJ1, mul_one] at hL1
  rw [show P.eval 1 = 1 by dsimp [P]; norm_num, Polynomial.eval_mul, Polynomial.eval_C,
    hJ1, mul_one] at hP1
  rw [Function.iterate_succ_apply', Function.iterate_one,
    show Polynomial.legendre 4 = P by rw [hL, ← hL1, hP1, ← hP], hd2]

private lemma assocLegendre_four_two (x : ℝ) :
    Real.assocLegendre 4 2 x = (15 / 2 : ℝ) * (-7 * x ^ 4 + 8 * x ^ 2 - 1) := by
  have h := Real.assocLegendre_natCast 4 2 x; rw [deriv2_legendre_four] at h
  simp only [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
    eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h; rw [h]; ring

private lemma sphNormCoeff_pos {l m : ℕ} : 0 < sphNormCoeff l m := by
  rw [sphNormCoeff_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (by positivity)
    (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))))

private lemma matF00_zero_zero_four_two_eq :
    matF00 0 0 4 2 = 4 * sphNormCoeff 0 0 * sphNormCoeff 4 2 := by
  rw [matF00_def, show (fun θ ↦ normAssocLegendre 0 0 (Real.cos θ) *
        normAssocLegendre 4 2 (Real.cos θ) * Real.sin θ) =
      fun θ ↦ (sphNormCoeff 0 0 * sphNormCoeff 4 2) *
        (((15 / 2 : ℝ) * (-7 * Real.cos θ ^ 4 + 8 * Real.cos θ ^ 2 - 1)) * Real.sin θ) by
      ext θ; rw [normAssocLegendre_def, normAssocLegendre_def,
        show ((0 : ℕ) : ℤ) = (0 : ℤ) from rfl, Real.assocLegendre_zero_zero,
        show ((2 : ℕ) : ℤ) = (2 : ℤ) from rfl, assocLegendre_four_two]; ring,
    intervalIntegral.integral_const_mul,
    integral_cos_mul_sin_eq_Icc (f := fun x ↦ (15 / 2 : ℝ) * (-7 * x ^ 4 + 8 * x ^ 2 - 1))
      (by fun_prop)]
  let F : ℝ → ℝ := fun x ↦ (15 / 2 : ℝ) * (-(7 / 5 : ℝ) * x ^ 5 + (8 / 3 : ℝ) * x ^ 3 - x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ ↦
    (((((hasDerivAt_pow 5 x).const_mul (-(7 / 5 : ℝ))).add
      ((hasDerivAt_pow 3 x).const_mul (8 / 3 : ℝ))).sub (hasDerivAt_id x)).const_mul _
      ).congr_deriv (by norm_num; ring))
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]; dsimp [F]; ring

/-- Disproof: $(F_{00})_{0,0}^{4,2} \ne 0$ even though $|0 - 4| = 4 > 2$. -/
theorem matF00_zero_zero_four_two_ne_zero : matF00 0 0 4 2 ≠ 0 := by
  rw [matF00_zero_zero_four_two_eq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) sphNormCoeff_pos.ne') sphNormCoeff_pos.ne'

private lemma integral_az02_sq (s : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π), (1 / Real.sqrt (2 * π) * (1 / Real.sqrt π)) *
      ((1 + s * Real.cos (((4 : ℤ) : ℝ) * φ)) / 2) = 1 / Real.sqrt 2 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_cos_int_two_pi 4, Real.sqrt_mul (by norm_num) π]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, sub_zero, mul_one, mul_zero, add_zero]
  have hsp : Real.sqrt π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hp : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [hsp, hs2]; linarith

private lemma matE02_zero_zero_zero_two : matE02 0 0 0 2 = 1 / Real.sqrt 2 := by
  rw [matE02_def, ← integral_az02_sq 1]; congr 1; ext φ
  simp only [azimuthalBasis_def, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.cast_ofNat]
  have hcos : Real.cos (2 * φ) ^ 2 = (1 + Real.cos (4 * φ)) / 2 := by
    have := cos_sq_eq (2 * φ); rwa [show 2 * (2 * φ) = 4 * φ by ring] at this
  push_cast; linear_combination (1 / Real.sqrt (2 * π) * (1 / Real.sqrt π)) * hcos

private lemma matE12Deriv_zero_zero_zero_two : matE12Deriv 0 0 0 2 = -Real.sqrt 2 := by
  rw [matE12Deriv_def, integral_azimuthal_deriv_mul_eq]; simp only [↓reduceIte, Nat.cast_ofNat]
  rw [show ∫ φ in (0 : ℝ)..(2 * π),
      azimuthalBasis 0 0 φ * azimuthalBasis 2 1 φ * Real.sin (2 * φ) = 1 / Real.sqrt 2 by
      rw [← integral_az02_sq (-1)]; congr 1; ext φ
      simp only [azimuthalBasis_def, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        OfNat.ofNat_ne_zero, Nat.cast_ofNat]
      have hsin : Real.sin (2 * φ) ^ 2 = (1 - Real.cos (4 * φ)) / 2 := by
        have := sin_sq_eq (2 * φ); rwa [show 2 * (2 * φ) = 4 * φ by ring] at this
      push_cast; linear_combination (1 / Real.sqrt (2 * π) * (1 / Real.sqrt π)) * hsin]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hs2]; linarith

private lemma matF12Deriv_zero_zero_four_two_eq :
    matF12Deriv 0 0 4 2 = -4 * matF00 0 0 4 2 := by
  rw [matF12Deriv_def, matF00_zero_zero_four_two_eq]
  let u : ℝ → ℝ := fun θ ↦ Real.sin (2 * θ) * Real.sin θ
  let u' : ℝ → ℝ := fun θ ↦ (6 * Real.cos θ ^ 2 - 2) * Real.sin θ
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := π)
    (fun θ _ ↦ show HasDerivAt u (u' θ) θ by
      have hd1 : HasDerivAt (fun t ↦ Real.sin (2 * t)) (2 * Real.cos (2 * θ)) θ :=
        ((Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).congr_deriv (by ring)
      refine (hd1.mul (Real.hasDerivAt_sin θ)).congr_deriv ?_
      dsimp [u']; rw [Real.cos_two_mul, Real.sin_two_mul]; ring)
    (fun θ _ ↦ hasDerivAt_smoothNormAssocLegendre 4 2 θ)
    ((by fun_prop : Continuous u').intervalIntegrable 0 π)
    ((continuous_smoothNormAssocLegendreDeriv 4 2).intervalIntegrable 0 π)
  simp only [u, Real.sin_zero, Real.sin_pi, mul_zero, zero_mul, sub_zero, zero_sub] at hibp
  let G : ℝ → ℝ := fun x ↦
    (15 / 2 : ℝ) * (-6 * x ^ 7 + (62 / 5 : ℝ) * x ^ 5 - (22 / 3 : ℝ) * x ^ 3 + 2 * x)
  rw [show ∫ θ in (0 : ℝ)..π, normAssocLegendre 0 0 (Real.cos θ) *
        deriv (fun t ↦ normAssocLegendre 4 2 (Real.cos t)) θ * Real.sin (2 * θ) * Real.sin θ =
      sphNormCoeff 0 0 * ∫ θ in (0 : ℝ)..π, u θ * smoothNormAssocLegendreDeriv 4 2 θ by
      rw [← intervalIntegral.integral_const_mul]; refine integral_Ioo_congr_pi fun θ hθ ↦ ?_
      rw [deriv_normAssocLegendre_cos_eq_smooth 4 2 hθ, normAssocLegendre_def,
        show ((0 : ℕ) : ℤ) = (0 : ℤ) from rfl, Real.assocLegendre_zero_zero]; dsimp [u]; ring,
    hibp, show ∫ θ in (0 : ℝ)..π, u' θ * smoothNormAssocLegendre 4 2 θ =
      sphNormCoeff 4 2 * ∫ θ in (0 : ℝ)..π, ((6 * Real.cos θ ^ 2 - 2) *
        ((15 / 2 : ℝ) * (-7 * Real.cos θ ^ 4 + 8 * Real.cos θ ^ 2 - 1))) * Real.sin θ by
      rw [← intervalIntegral.integral_const_mul]; refine integral_Ioo_congr_pi fun θ hθ ↦ ?_
      rw [← normAssocLegendre_cos_eq_smooth 4 2 (Ioo_subset_Icc_self hθ), normAssocLegendre_def,
        show ((2 : ℕ) : ℤ) = (2 : ℤ) from rfl, assocLegendre_four_two]; dsimp [u']; ring,
    integral_cos_mul_sin_eq_Icc
      (f := fun x ↦ (6 * x ^ 2 - 2) * ((15 / 2 : ℝ) * (-7 * x ^ 4 + 8 * x ^ 2 - 1))) (by fun_prop),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (fun x _ ↦
      ((((((hasDerivAt_pow 7 x).const_mul (-6 : ℝ)).add
        ((hasDerivAt_pow 5 x).const_mul (62 / 5 : ℝ))).sub
        ((hasDerivAt_pow 3 x).const_mul (22 / 3 : ℝ))).add
        ((hasDerivAt_id x).const_mul 2)).const_mul _).congr_deriv (by ring))
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  dsimp [G]; ring

/-- Disproof: $(W_{11})_{0,0,0}^{0,4,2} \ne 0$ for valid even indices ($|0 - 4| > 2$). -/
theorem angularW_zero_zero_counterexample : angularW 0 0 0 0 0 0 4 2 ≠ 0 := by
  rw [angularW_zero_zero, matE12Deriv_zero_zero_zero_two]
  exact mul_ne_zero (mul_ne_zero (by norm_num) matF00_zero_zero_four_two_ne_zero)
    (neg_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))

/-- Disproof: $(V_{11})_{0,0,0}^{0,4,2} \ne 0$ for valid even indices ($|0 - 4| > 2$). -/
theorem angularV_zero_zero_counterexample : angularV 0 0 0 0 0 0 4 2 ≠ 0 := by
  rw [angularV_zero_zero, matF12Deriv_zero_zero_four_two_eq,
    matE00_eq_zero_of_ne (by decide : (0 : ℕ) ≠ 2), zero_add, matE02_zero_zero_zero_two]
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (mul_ne_zero (by norm_num) matF00_zero_zero_four_two_ne_zero))
    (one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))

/-- Cancellation in $V_{11} + W_{11}$: $(V_{11})_{0,0,0}^{0,4,2} + (W_{11})_{0,0,0}^{0,4,2} = 0$. -/
theorem angularV_add_angularW_zero_zero_cancel :
    angularV 0 0 0 0 0 0 4 2 + angularW 0 0 0 0 0 0 4 2 = 0 := by
  rw [angularV_zero_zero, angularW_zero_zero, matF12Deriv_zero_zero_four_two_eq,
    matE00_eq_zero_of_ne (by decide : (0 : ℕ) ≠ 2), zero_add, matE02_zero_zero_zero_two,
    matE12Deriv_zero_zero_zero_two]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs2]; rw [h2]; ring

/-! ### Repaired Polar and Azimuthal Sparsity Theorems -/

/-- Exact diagonal-order orthonormality: $(F_{00})_{lm}^{l'm} = \delta_{ll'}$ ($m \le l, l'$). -/
theorem matF00_diag_eq_delta {l l' m : ℕ} (hm : m ≤ l) (hm' : m ≤ l') :
    matF00 l m l' m = if l = l' then 1 else 0 := by
  have h := sphereInner_realSphericalHarmonic (v := 0) (v' := 0) (Nat.zero_le m) hm
    (Nat.zero_le m) hm'
  rw [show sphereInner (realSphericalHarmonic l m 0) (realSphericalHarmonic l' m 0) =
      matF00 l m l' m * matE00 0 m 0 m by
      rw [sphereInner_def, matF00_def, matE00_def]
      simp_rw [realSphericalHarmonic_def, show ∀ θ φ, normAssocLegendre l m (Real.cos θ) *
          azimuthalBasis m 0 φ * (normAssocLegendre l' m (Real.cos θ) * azimuthalBasis m 0 φ) =
        (1 * (normAssocLegendre l m (Real.cos θ) * normAssocLegendre l' m (Real.cos θ))) *
          (azimuthalBasis m 0 φ * azimuthalBasis m 0 φ) by intro θ φ; ring]
      simpa using sphereInner_sep_mul 1 _ _,
    matE00_eq_delta (Nat.zero_le m) (Nat.zero_le m)] at h; simpa using h

private lemma natDegree_iterate_derivative_le (p : ℝ[X]) (m : ℕ) :
    ((Polynomial.derivative^[m]) p).natDegree ≤ p.natDegree - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := Polynomial.natDegree_derivative_le ((Polynomial.derivative^[m]) p); omega

private lemma natDegree_iterDerivLeg_le (l m : ℕ) : (iterDerivLeg l m).natDegree ≤ l - m := by
  simpa [Polynomial.natDegree_legendre] using
    natDegree_iterate_derivative_le (Polynomial.legendre l) m

private lemma integral_one_sub_sq_pow_mul_poly_mul_iterDerivLeg_eq_zero
    {l m : ℕ} (hm : m ≤ l) {Q : ℝ[X]} (hQ : Q.natDegree < l - m) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * Q.eval x * (iterDerivLeg l m).eval x = 0 := by
  have hode : (1 - X ^ 2) * (iterDerivLeg l m).derivative.derivative +
      (C ((m : ℝ) - m) - C ((m : ℝ) + m + 2) * X) * (iterDerivLeg l m).derivative +
      C (↑(l - m) * (↑(l - m) + (m : ℝ) + m + 1)) * iterDerivLeg l m = 0 := by
    have hp1 : (iterDerivLeg l m).derivative = iterDerivLeg l (m + 1) :=
      (Function.iterate_succ_apply' Polynomial.derivative m _).symm
    have hp2 : (iterDerivLeg l m).derivative.derivative = iterDerivLeg l (m + 2) := by
      rw [hp1]; exact (Function.iterate_succ_apply' Polynomial.derivative (m + 1) _).symm
    rw [hp2, hp1, Nat.cast_sub hm]; convert Polynomial.iterate_derivative_legendre_ode l m using 1
    simp only [sub_self, map_zero, zero_sub]
    rw [show (m : ℝ) + m + 2 = 2 * ((m : ℝ) + 1) by ring,
      show ((l : ℝ) - m) * ((l : ℝ) - m + m + m + 1) = ((l : ℝ) - m) * ((l : ℝ) + m + 1) by ring]
    ring
  have hP := Polynomial.eq_C_mul_jacobiPoly_of_ode (K := ℝ) (m : ℝ) (m : ℝ) (l - m)
    (fun _ _ ↦ by positivity) (natDegree_iterDerivLeg_le l m) hode
  set c : ℝ := (iterDerivLeg l m).coeff (l - m) /
    (Polynomial.jacobiPoly ℝ (m : ℝ) (m : ℝ) (l - m)).coeff (l - m)
  rw [show ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m * Q.eval x * (iterDerivLeg l m).eval x =
      c * ∫ x in (-1 : ℝ)..1, (1 - x) ^ (m : ℝ) * (1 + x) ^ (m : ℝ) * Q.eval x *
        (Polynomial.jacobiPoly ℝ (m : ℝ) (m : ℝ) (l - m)).eval x by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      rw [hP, Polynomial.eval_mul, Polynomial.eval_C, Real.rpow_natCast, Real.rpow_natCast,
        ← mul_pow, show (1 - x) * (1 + x) = 1 - x ^ 2 by ring]; ring,
    Polynomial.integral_jacobiWeight_mul_poly_eq_zero (α := (m : ℝ)) (β := (m : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith [Nat.cast_nonneg (α := ℝ) m]) (l - m)
      (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hQ)), mul_zero]

private lemma integral_normAssocLegendre_weighted_eq_zero {a b k d : ℕ}
    (ha : k ≤ a) (hb : k + d ≤ b) (hdist : 2 < Nat.dist a b) {R : ℝ[X]}
    (hR : R.natDegree ≤ 2 - d) (hd : d ≤ 2) :
    ∫ θ in (0 : ℝ)..π, normAssocLegendre a k (Real.cos θ) *
      normAssocLegendre b (k + d) (Real.cos θ) * (Real.sin θ ^ d * R.eval (Real.cos θ)) *
      Real.sin θ = 0 := by
  rw [show ∫ θ in (0 : ℝ)..π, normAssocLegendre a k (Real.cos θ) *
        normAssocLegendre b (k + d) (Real.cos θ) * (Real.sin θ ^ d * R.eval (Real.cos θ)) *
        Real.sin θ =
      ((-1 : ℝ) ^ d * sphNormCoeff a k * sphNormCoeff b (k + d)) * ∫ θ in (0 : ℝ)..π,
        ((1 - Real.cos θ ^ 2) ^ (k + d) * R.eval (Real.cos θ) *
          (iterDerivLeg a k).eval (Real.cos θ) * (iterDerivLeg b (k + d)).eval (Real.cos θ)) *
          Real.sin θ by
      rw [← intervalIntegral.integral_const_mul]; refine integral_Ioo_congr_pi fun θ hθ ↦ ?_
      rw [normAssocLegendre_cos_eq_smooth a k (Ioo_subset_Icc_self hθ),
        normAssocLegendre_cos_eq_smooth b (k + d) (Ioo_subset_Icc_self hθ),
        smoothNormAssocLegendre, smoothNormAssocLegendre]
      have hspow : Real.sin θ ^ k * Real.sin θ ^ (k + d) * Real.sin θ ^ d =
          (1 - Real.cos θ ^ 2) ^ (k + d) := by
        rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
          ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + d) = (-1 : ℝ) ^ d := by
        rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
      linear_combination (sphNormCoeff a k * sphNormCoeff b (k + d) * R.eval (Real.cos θ) *
        (iterDerivLeg a k).eval (Real.cos θ) * (iterDerivLeg b (k + d)).eval (Real.cos θ) *
        Real.sin θ) * ((-1 : ℝ) ^ d * hspow +
          Real.sin θ ^ k * Real.sin θ ^ (k + d) * Real.sin θ ^ d * hsign),
    integral_cos_mul_sin_eq_Icc (f := fun x ↦ (1 - x ^ 2) ^ (k + d) * R.eval x *
      (iterDerivLeg a k).eval x * (iterDerivLeg b (k + d)).eval x)
      (((((continuous_const.sub (continuous_id.pow 2)).pow (k + d)).mul R.continuous).mul
        (iterDerivLeg a k).continuous).mul (iterDerivLeg b (k + d)).continuous)]
  have hda := natDegree_iterDerivLeg_le a k; have hdb := natDegree_iterDerivLeg_le b (k + d)
  rw [Nat.dist_eq_max_sub_min] at hdist
  rcases le_total a b with hle | hle
  · rw [max_eq_right hle, min_eq_left hle] at hdist
    let Q : ℝ[X] := R * iterDerivLeg a k
    have hQ : Q.natDegree < b - (k + d) := lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
    rw [show (fun x : ℝ ↦ (1 - x ^ 2) ^ (k + d) * R.eval x *
          (iterDerivLeg a k).eval x * (iterDerivLeg b (k + d)).eval x) =
        fun x ↦ (1 - x ^ 2) ^ (k + d) * Q.eval x * (iterDerivLeg b (k + d)).eval x by
          ext x; dsimp [Q]; simp only [eval_mul]; ring,
      integral_one_sub_sq_pow_mul_poly_mul_iterDerivLeg_eq_zero hb hQ, mul_zero]
  · rw [max_eq_left hle, min_eq_right hle] at hdist
    let Q : ℝ[X] := (1 - X ^ 2) ^ d * R * iterDerivLeg b (k + d)
    have h1x : ((1 - X ^ 2 : ℝ[X]) ^ d).natDegree ≤ 2 * d := by
      have hs : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
      exact le_trans Polynomial.natDegree_pow_le (by nlinarith)
    have hQ : Q.natDegree < a - k := by
      have h1 := Polynomial.natDegree_mul_le (p := (1 - X ^ 2 : ℝ[X]) ^ d * R)
        (q := iterDerivLeg b (k + d))
      have h2 := Polynomial.natDegree_mul_le (p := (1 - X ^ 2 : ℝ[X]) ^ d) (q := R)
      dsimp [Q]; omega
    rw [show (fun x : ℝ ↦ (1 - x ^ 2) ^ (k + d) * R.eval x *
          (iterDerivLeg a k).eval x * (iterDerivLeg b (k + d)).eval x) =
        fun x ↦ (1 - x ^ 2) ^ k * Q.eval x * (iterDerivLeg a k).eval x by
          ext x; dsimp [Q]
          simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, pow_add]; ring,
      integral_one_sub_sq_pow_mul_poly_mul_iterDerivLeg_eq_zero ha hQ, mul_zero]

/-- Repaired diagonal-order sparsity: $(F_{02})_{lm}^{l'm} = 0$ whenever $|l - l'| > 2$. -/
theorem matF02_diag_eq_zero_of_dist_gt_two {l l' m : ℕ}
    (hm : m ≤ l) (hm' : m ≤ l') (hdist : 2 < Nat.dist l l') : matF02 l m l' m = 0 := by
  let R : ℝ[X] := C (2 : ℝ) * X ^ 2 - 1
  have hR : R.natDegree ≤ 2 - 0 :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp))
  rw [matF02_def]
  convert integral_normAssocLegendre_weighted_eq_zero (d := 0) hm (by simpa using hm') hdist hR
    (by omega) using 1
  congr 1; ext θ; dsimp [R]
  simp only [pow_zero, one_mul, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one,
    Real.cos_two_mul]

private lemma matF00_sub_matF02_eq_zero_of_dist_two {l l' m m' : ℕ}
    (hm : m ≤ l) (hm' : m' ≤ l') (hmdist : Nat.dist m m' = 2) (hldist : 2 < Nat.dist l l') :
    matF00 l m l' m' - matF02 l m l' m' = 0 := by
  have hcore : ∀ {a b k : ℕ}, k ≤ a → k + 2 ≤ b → 2 < Nat.dist a b →
      matF00 a k b (k + 2) - matF02 a k b (k + 2) = 0 := fun {a b k} ha hb hab ↦ by
    have hpol := integral_pol_cos2 (-1) a k b (k + 2)
    have h := integral_normAssocLegendre_weighted_eq_zero (d := 2) (R := C (2 : ℝ)) ha hb hab
      (by simp) (by omega)
    have heq : ∫ θ in (0 : ℝ)..π, normAssocLegendre a k (Real.cos θ) *
        normAssocLegendre b (k + 2) (Real.cos θ) * (1 + (-1) * Real.cos (2 * θ)) * Real.sin θ =
        0 := by
      convert h using 1; congr 1; ext θ; simp only [eval_C]
      linear_combination (normAssocLegendre a k (Real.cos θ) *
        normAssocLegendre b (k + 2) (Real.cos θ) * Real.sin θ) * (2 * (sin_sq_eq θ).symm)
    linarith
  rw [Nat.dist_eq_max_sub_min] at hmdist
  rcases le_total m m' with hle | hle
  · rw [max_eq_right hle, min_eq_left hle] at hmdist; obtain rfl : m' = m + 2 := by omega
    exact hcore hm hm' hldist
  · rw [max_eq_left hle, min_eq_right hle] at hmdist; obtain rfl : m = m' + 2 := by omega
    rw [show matF00 l (m' + 2) l' m' - matF02 l (m' + 2) l' m' =
        matF00 l' m' l (m' + 2) - matF02 l' m' l (m' + 2) by
      simp only [matF00_def, matF02_def]; congr 1 <;> (congr 1; ext θ; ring)]
    exact hcore hm' hm (by rwa [Nat.dist_comm])

private lemma matF12_eq_zero_of_dist_one {l l' m m' : ℕ}
    (hm : m ≤ l) (hm' : m' ≤ l') (hmdist : Nat.dist m m' = 1) (hldist : 2 < Nat.dist l l') :
    matF12 l m l' m' = 0 := by
  have hcore : ∀ {a b k : ℕ}, k ≤ a → k + 1 ≤ b → 2 < Nat.dist a b →
      matF12 a k b (k + 1) = 0 := fun ha hb hab ↦ by
    rw [matF12_def]
    convert integral_normAssocLegendre_weighted_eq_zero (d := 1) (R := C (2 : ℝ) * X) ha hb hab
      (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by omega) using 1
    congr 1; ext θ; simp only [pow_one, eval_mul, eval_C, eval_X, Real.sin_two_mul]; ring
  rw [Nat.dist_eq_max_sub_min] at hmdist
  rcases le_total m m' with hle | hle
  · rw [max_eq_right hle, min_eq_left hle] at hmdist; obtain rfl : m' = m + 1 := by omega
    exact hcore hm hm' hldist
  · rw [max_eq_left hle, min_eq_right hle] at hmdist; obtain rfl : m = m' + 1 := by omega
    rw [show matF12 l (m' + 1) l' m' = matF12 l' m' l (m' + 1) by
      simp only [matF12_def]; congr 1; ext θ; ring]
    exact hcore hm' hm (by rwa [Nat.dist_comm])

/-- Exact polar bandwidth-2 theorem for $U_{ij}$: for all $i, j \in \{1, 2, 3\}$ and all valid
spherical harmonic indices $v \le m \le l$ and $v' \le m' \le l'$,
$(U_{ij})_{vlm}^{v'l'm'} = 0$ whenever $|l - l'| > 2$. -/
theorem angularU_eq_zero_of_dist_gt_two (i j : Fin 3) {v v' : Fin 2} {l l' m m' : ℕ}
    (hv : v.val ≤ m) (hm : m ≤ l) (hv' : v'.val ≤ m') (hm' : m' ≤ l')
    (hdist : 2 < Nat.dist l l') : angularU i j v l m v' l' m' = 0 := by
  have hlne : l ≠ l' := fun h ↦ by subst h; simp at hdist
  have hF00_F02_same : m = m' → matF00 l m l' m' = 0 ∧ matF02 l m l' m' = 0 := by
    rintro rfl
    exact ⟨by rw [matF00_diag_eq_delta hm hm', ite_eq_right_iff.mpr (fun h ↦ absurd h hlne)],
      matF02_diag_eq_zero_of_dist_gt_two hm hm' hdist⟩
  have hFdiff : m = m' ∨ Nat.dist m m' = 2 → matF00 l m l' m' - matF02 l m l' m' = 0 := by
    rintro (hmeq | hmd2)
    · rcases hF00_F02_same hmeq with ⟨h1, h2⟩; rw [h1, h2, sub_self]
    · exact matF00_sub_matF02_eq_zero_of_dist_two hm hm' hmd2 hdist
  have hdiag : ∀ s : ℝ, (1 / 4 : ℝ) * (matF00 l m l' m' - matF02 l m l' m') *
      (matE00 v m v' m' + s * matE02 v m v' m') = 0 := fun s ↦ by
    by_cases h : m = m' ∨ Nat.dist m m' = 2
    · rw [hFdiff h]; ring
    · push Not at h
      rw [matE00_eq_zero_of_ne h.1, matE02_eq_zero_of_ne_of_dist_ne_two h.1 h.2]; ring
  have h01 : angularU 0 1 v l m v' l' m' = 0 := by
    rw [angularU_zero_one]; by_cases h : m = m' ∨ Nat.dist m m' = 2
    · rw [hFdiff h]; ring
    · push Not at h; rw [matE12_eq_zero_of_ne_of_dist_ne_two h.1 h.2]; ring
  have h02 : angularU 0 2 v l m v' l' m' = 0 := by
    rw [angularU_zero_two]; by_cases h : Nat.dist m m' = 1
    · rw [matF12_eq_zero_of_dist_one hm hm' h hdist]; ring
    · rw [matE01_eq_zero_of_dist_ne_one h]; ring
  have h12 : angularU 1 2 v l m v' l' m' = 0 := by
    rw [angularU_one_two]; by_cases h : Nat.dist m m' = 1
    · rw [matF12_eq_zero_of_dist_one hm hm' h hdist]; ring
    · rw [matE11_eq_zero_of_dist_ne_one h]; ring
  match i, j with
  | 0, 0 => rw [angularU_zero_zero]; simpa using hdiag 1
  | 0, 1 => exact h01 | 0, 2 => exact h02 | 1, 0 => rw [angularU_comm]; exact h01
  | 1, 1 => rw [angularU_one_one]; simpa [sub_eq_add_neg] using hdiag (-1)
  | 1, 2 => exact h12 | 2, 0 => rw [angularU_comm]; exact h02
  | 2, 1 => rw [angularU_comm]; exact h12
  | 2, 2 =>
    rw [angularU_two_two hv hv']; by_cases hvm : (v, m) = (v', m')
    · rcases hF00_F02_same (Prod.mk.inj hvm).2 with ⟨h1, h2⟩; rw [h1, h2]; ring
    · simp [hvm]

private lemma matE_vanish_gt_two {v v' : Fin 2} {m m' : ℕ} (hdist : 2 < Nat.dist m m') :
    matE00 v m v' m' = 0 ∧ matE01 v m v' m' = 0 ∧ matE11 v m v' m' = 0 ∧
      matE02 v m v' m' = 0 ∧ matE12 v m v' m' = 0 := by
  have hne : m ≠ m' := fun h ↦ by subst h; simp at hdist
  exact ⟨matE00_eq_zero_of_ne hne, matE01_eq_zero_of_dist_ne_one (by omega),
    matE11_eq_zero_of_dist_ne_one (by omega), matE02_eq_zero_of_ne_of_dist_ne_two hne (by omega),
    matE12_eq_zero_of_ne_of_dist_ne_two hne (by omega)⟩

/-- Azimuthal bandwidth-2 sparsity: $(U_{ij})_{vlm}^{v'l'm'} = 0$ for $|m - m'| > 2$. -/
theorem angularU_eq_zero_of_azimuthal_dist_gt_two (i j : Fin 3) (v v' : Fin 2)
    (l l' m m' : ℕ) (hdist : 2 < Nat.dist m m') : angularU i j v l m v' l' m' = 0 := by
  obtain ⟨hE0, hE01, hE11, hE02, hE12⟩ := matE_vanish_gt_two (v := v) (v' := v') hdist
  match i, j with
  | 0, 0 => rw [angularU_zero_zero, hE0, hE02]; ring
  | 0, 1 => rw [angularU_zero_one, hE12]; ring
  | 0, 2 => rw [angularU_zero_two, hE01]; ring
  | 1, 0 => rw [angularU_one_zero, hE12]; ring
  | 1, 1 => rw [angularU_one_one, hE0, hE02]; ring
  | 1, 2 => rw [angularU_one_two, hE11]; ring
  | 2, 0 => rw [angularU_two_zero, hE01]; ring
  | 2, 1 => rw [angularU_two_one, hE11]; ring
  | 2, 2 => rw [angularU_two_two_eq_matE00, hE0]; ring

/-- Azimuthal bandwidth-2 sparsity: $(V_{ij})_{vlm}^{v'l'm'} = 0$ for $|m - m'| > 2$. -/
theorem angularV_eq_zero_of_azimuthal_dist_gt_two (i j : Fin 3) (v v' : Fin 2)
    (l l' m m' : ℕ) (hdist : 2 < Nat.dist m m') : angularV i j v l m v' l' m' = 0 := by
  obtain ⟨hE0, hE01, hE11, hE02, hE12⟩ := matE_vanish_gt_two (v := v) (v' := v') hdist
  match i, j with
  | 0, 0 => rw [angularV_zero_zero, hE0, hE02]; ring
  | 0, 1 => rw [angularV_zero_one, hE12]; ring
  | 0, 2 => rw [angularV_zero_two, hE01]; ring
  | 1, 0 => rw [angularV_one_zero, hE12]; ring
  | 1, 1 => rw [angularV_one_one, hE0, hE02]; ring
  | 1, 2 => rw [angularV_one_two, hE11]; ring
  | 2, 0 => rw [angularV_two_zero, hE01]; ring
  | 2, 1 => rw [angularV_two_one, hE11]; ring
  | 2, 2 => rw [angularV_two_two_eq_matE00, hE0]; ring

/-- Azimuthal bandwidth-2 sparsity: $(W_{ij})_{vlm}^{v'l'm'} = 0$ for $|m - m'| > 2$. -/
theorem angularW_eq_zero_of_azimuthal_dist_gt_two (i j : Fin 3) (v v' : Fin 2)
    (l l' m m' : ℕ) (hdist : 2 < Nat.dist m m') : angularW i j v l m v' l' m' = 0 := by
  have hne : m ≠ m' := fun h ↦ by subst h; simp at hdist
  have hE0 := matE00Deriv_eq_zero_of_ne (v := v) (v' := v') hne
  have hE01 := matE01Deriv_eq_zero_of_dist_ne_one (v := v) (v' := v') (m := m) (m' := m') (by omega)
  have hE11 := matE11Deriv_eq_zero_of_dist_ne_one (v := v) (v' := v') (m := m) (m' := m') (by omega)
  have hE02 := matE02Deriv_eq_zero_of_ne_of_dist_ne_two (v := v) (v' := v') hne (by omega)
  have hE12 := matE12Deriv_eq_zero_of_ne_of_dist_ne_two (v := v) (v' := v') hne (by omega)
  match i, j with
  | 0, 0 => rw [angularW_zero_zero, hE12]; ring
  | 0, 1 => rw [angularW_zero_one, hE0, hE02]; ring
  | 0, 2 => rw [angularW_zero_two, hE11]; ring
  | 1, 0 => rw [angularW_one_zero, hE0, hE02]; ring
  | 1, 1 => rw [angularW_one_one, angularW_zero_zero, hE12]; ring
  | 1, 2 => rw [angularW_one_two, hE01]; ring
  | 2, j => exact angularW_two_left j v l m v' l' m'

/-- Azimuthal bandwidth-2 sparsity: $(D_{ij})_{vlmn}^{v'l'm'n'} = 0$ for $|m - m'| > 2$. -/
theorem galerkinD_eq_zero_of_azimuthal_dist_gt_two (s : ℝ) (Φ : ℕ → ℕ → ℝ[X])
    (i j : Fin 3) (v v' : Fin 2) (l l' m m' n n' : ℕ) (hdist : 2 < Nat.dist m m') :
    galerkinD s Φ i j v l m n v' l' m' n' = 0 := by
  rw [galerkinD_def, angularU_eq_zero_of_azimuthal_dist_gt_two i j v v' l l' m m' hdist,
    angularV_eq_zero_of_azimuthal_dist_gt_two i j v v' l l' m m' hdist,
    angularW_eq_zero_of_azimuthal_dist_gt_two i j v v' l l' m m' hdist]; ring

end Papers.arxiv_2602_07752
end
end
