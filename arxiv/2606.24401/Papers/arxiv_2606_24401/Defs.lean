module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Vinet, Alexei Zhedanov, "Morse momentum
   wavefunctions and rational functions", arXiv:2606.24401 (v1),
   https://arxiv.org/abs/2606.24401. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric

import PaperLib.Analysis.OrthogonalPolynomials.MeixnerPollaczek

/-!
# Core Definitions for the Momentum-Space Morse Potential

This module defines the physical and special-function objects appearing in Vinet and Zhedanov's
analysis of the bound states of the Morse potential in the momentum representation, together with
unfolding, evaluation, linearity, finite-sum, and cleared-denominator API lemmas proved under
standard Lean axioms.

## Main declarations

* Potential, bound-state count, energies, and coordinate wavefunctions:
  `Papers.«arxiv-2606.24401».morsePotential`, `Papers.«arxiv-2606.24401».morseBoundCount`,
  `Papers.«arxiv-2606.24401».morseEnergy`, `Papers.«arxiv-2606.24401».morseCoordPsi`.
* Momentum-space shift operator, Hamiltonian, ground state, conjugated difference operator, and
  wavefunctions: `Papers.«arxiv-2606.24401».shiftOp`, `Papers.«arxiv-2606.24401».morseMomHam`,
  `Papers.«arxiv-2606.24401».morseMomPsiSD`, `Papers.«arxiv-2606.24401».morseGroundMomPsi`,
  `Papers.«arxiv-2606.24401».morseWOp`, `Papers.«arxiv-2606.24401».morseMomPsi`.
* Rational basis, expansion coefficients, rational factors, Koepf--Masjed-Jamei specialization,
  and orthogonality weight: `Papers.«arxiv-2606.24401».chiBasis`,
  `Papers.«arxiv-2606.24401».morseCoeffA`, `Papers.«arxiv-2606.24401».morseRationalR`,
  `Papers.«arxiv-2606.24401».morseRationalR_eq_sum_chiBasis`,
  `Papers.«arxiv-2606.24401».kmjRational`, `Papers.«arxiv-2606.24401».morseWeight`.
* Generalized eigenvalue problem (GEVP) coefficients and cleared-denominator versions:
  `Papers.«arxiv-2606.24401».gevpEta2`, `Papers.«arxiv-2606.24401».gevpEta1`,
  `Papers.«arxiv-2606.24401».gevpEta0`, `Papers.«arxiv-2606.24401».gevpXi2`,
  `Papers.«arxiv-2606.24401».gevpXi1`, `Papers.«arxiv-2606.24401».gevpXi0`,
  `Papers.«arxiv-2606.24401».gevpEta2Tilde`, `Papers.«arxiv-2606.24401».gevpEta1Tilde`,
  `Papers.«arxiv-2606.24401».gevpEta0Tilde`, `Papers.«arxiv-2606.24401».gevpXi2Tilde`,
  `Papers.«arxiv-2606.24401».gevpXi1Tilde`, `Papers.«arxiv-2606.24401».gevpXi0Tilde`.
* Polynomial factor $V_n(p)$ and its explicit polynomial `morsePolyVPoly`:
  `Papers.«arxiv-2606.24401».morsePolyV`, `Papers.«arxiv-2606.24401».morsePolyVPoly`,
  `Papers.«arxiv-2606.24401».eval_morsePolyVPoly`.
-/

public section

namespace Papers.arxiv_2606_24401

noncomputable section

open Finset Polynomial
open scoped Nat

/-! ### 1. Potential, Bound-State Count, Energies, and Coordinate Wavefunctions -/

/-- The Morse potential $U(x) = g^2(e^{-2x} - 2e^{-x})$ for parameter $g$ and position $x$. -/
@[nolint defsWithUnderscore]
def morsePotential (g x : ℝ) : ℝ :=
  g ^ 2 * (Real.exp (-2 * x) - 2 * Real.exp (-x))

/-- Function-level unfolding of `morsePotential`. -/
theorem morsePotential_def :
    morsePotential = fun g x : ℝ ↦ g ^ 2 * (Real.exp (-2 * x) - 2 * Real.exp (-x)) := by
  rfl

/-- Pointwise evaluation formula for `morsePotential`. -/
@[simp]
theorem morsePotential_apply (g x : ℝ) :
    morsePotential g x = g ^ 2 * (Real.exp (-2 * x) - 2 * Real.exp (-x)) := by
  rfl

/-- Value of the Morse potential at its minimum $x = 0$: $U(0) = -g^2$. -/
theorem morsePotential_zero (g : ℝ) : morsePotential g 0 = -(g ^ 2) := by
  simp only [morsePotential_apply, mul_zero, neg_zero, Real.exp_zero]
  ring

/-- Completed-square form of the Morse potential: $U(x) = (g(e^{-x} - 1))^2 - g^2$. -/
theorem morsePotential_eq_sq_sub (g x : ℝ) :
    morsePotential g x = (g * (Real.exp (-x) - 1)) ^ 2 - g ^ 2 := by
  have h : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [morsePotential_apply, h]
  ring

/-- The maximal bound-state index $N = \lfloor g - 1/2 \rfloor$ of the Morse potential
(equal to $0$ when $g < 1/2$). -/
@[nolint defsWithUnderscore]
def morseBoundCount (g : ℝ) : ℕ :=
  Int.toNat ⌊g - 1 / 2⌋

/-- Function-level unfolding of `morseBoundCount`. -/
theorem morseBoundCount_def :
    morseBoundCount = fun g : ℝ ↦ Int.toNat ⌊g - 1 / 2⌋ := by
  rfl

/-- Pointwise evaluation formula for `morseBoundCount`. -/
@[simp]
theorem morseBoundCount_apply (g : ℝ) :
    morseBoundCount g = Int.toNat ⌊g - 1 / 2⌋ := by
  rfl

/-- For $1/2 \le g$, the integer cast of `morseBoundCount g` equals $\lfloor g - 1/2 \rfloor$. -/
theorem natCast_morseBoundCount_of_half_le {g : ℝ} (hg : 1 / 2 ≤ g) :
    (morseBoundCount g : ℤ) = ⌊g - 1 / 2⌋ := by
  rw [morseBoundCount_apply, Int.ofNat_toNat]
  exact max_eq_left (Int.floor_nonneg.mpr (sub_nonneg.mpr hg))

/-- For $1/2 \le g$, the real cast of `morseBoundCount g` equals $\lfloor g - 1/2 \rfloor$. -/
theorem morseBoundCount_cast_real_of_half_le {g : ℝ} (hg : 1 / 2 ≤ g) :
    (morseBoundCount g : ℝ) = (⌊g - 1 / 2⌋ : ℝ) := by
  exact_mod_cast natCast_morseBoundCount_of_half_le hg

/-- For $g < 1/2$, `morseBoundCount g = 0`. -/
theorem morseBoundCount_eq_zero_of_lt_half {g : ℝ} (hg : g < 1 / 2) :
    morseBoundCount g = 0 := by
  rw [morseBoundCount_apply, Int.toNat_of_nonpos]
  exact le_of_lt (Int.floor_lt.mpr (by simpa using hg))

/-- Bound-state index characterization: for $1/2 \le g$, $n \le N$ iff $n \le g - 1/2$. -/
theorem le_morseBoundCount_iff {g : ℝ} (hg : 1 / 2 ≤ g) (n : ℕ) :
    n ≤ morseBoundCount g ↔ (n : ℝ) ≤ g - 1 / 2 := by
  rw [morseBoundCount_apply, Int.le_toNat (Int.floor_nonneg.mpr (sub_nonneg.mpr hg)),
    Int.le_floor]
  rfl

/-- Bound-state indices $n \le N$ satisfy $1/2 \le g - n$ whenever $1/2 \le g$. -/
theorem half_le_sub_of_le_morseBoundCount {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) : 1 / 2 ≤ g - (n : ℝ) := by
  have h := (le_morseBoundCount_iff hg n).mp hn
  linarith

/-- Bound-state indices $n \le N$ satisfy $n < g$ whenever $1/2 \le g$. -/
theorem lt_of_le_morseBoundCount {g : ℝ} (hg : 1 / 2 ≤ g) {n : ℕ}
    (hn : n ≤ morseBoundCount g) : (n : ℝ) < g := by
  have h := (le_morseBoundCount_iff hg n).mp hn
  linarith

/-- For $1/2 \le g$, the bound-state count satisfies $N \le g - 1/2$. -/
theorem morseBoundCount_le_sub_half {g : ℝ} (hg : 1 / 2 ≤ g) :
    (morseBoundCount g : ℝ) ≤ g - 1 / 2 :=
  (le_morseBoundCount_iff hg (morseBoundCount g)).mp le_rfl

/-- For $1/2 \le g$, $g - 1/2 < N + 1$. -/
theorem sub_half_lt_morseBoundCount_add_one {g : ℝ} (hg : 1 / 2 ≤ g) :
    g - 1 / 2 < (morseBoundCount g : ℝ) + 1 := by
  have h := Int.lt_floor_add_one (g - 1 / 2)
  rw [← morseBoundCount_cast_real_of_half_le hg] at h
  exact_mod_cast h

/-- Bound-state energy $E_n = -(g - n - 1/2)^2$ of the Morse potential. -/
@[nolint defsWithUnderscore]
def morseEnergy (g : ℝ) (n : ℕ) : ℝ :=
  -((g - (n : ℝ) - 1 / 2) ^ 2)

/-- Function-level unfolding of `morseEnergy`. -/
theorem morseEnergy_def :
    morseEnergy = fun (g : ℝ) (n : ℕ) ↦ -((g - (n : ℝ) - 1 / 2) ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `morseEnergy`. -/
@[simp]
theorem morseEnergy_apply (g : ℝ) (n : ℕ) :
    morseEnergy g n = -((g - (n : ℝ) - 1 / 2) ^ 2) := by
  rfl

/-- Ground-state energy $E_0 = -(g - 1/2)^2$. -/
theorem morseEnergy_zero (g : ℝ) : morseEnergy g 0 = -((g - 1 / 2) ^ 2) := by
  simp only [morseEnergy_apply, Nat.cast_zero, sub_zero]

/-- Coordinate-space bound-state wavefunction $\psi_n(x)$ of the Morse potential expressed
using the confluent hypergeometric function ${}_1\mathrm{F}_1$. -/
@[nolint defsWithUnderscore]
def morseCoordPsi (g G_n : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  G_n * Real.exp (-(g * Real.exp (-x))) * (2 * g * Real.exp (-x)) ^ (g - (n : ℝ) - 1 / 2) *
    SpecialFunctions.confluentHypergeometric (-(n : ℝ)) (2 * g - 2 * (n : ℝ))
      (2 * g * Real.exp (-x))

/-- Function-level unfolding of `morseCoordPsi`. -/
theorem morseCoordPsi_def :
    morseCoordPsi = fun (g G_n : ℝ) (n : ℕ) (x : ℝ) ↦
      G_n * Real.exp (-(g * Real.exp (-x))) * (2 * g * Real.exp (-x)) ^ (g - (n : ℝ) - 1 / 2) *
        SpecialFunctions.confluentHypergeometric (-(n : ℝ)) (2 * g - 2 * (n : ℝ))
          (2 * g * Real.exp (-x)) := by
  rfl

/-- Pointwise evaluation formula for `morseCoordPsi`. -/
@[simp]
theorem morseCoordPsi_apply (g G_n : ℝ) (n : ℕ) (x : ℝ) :
    morseCoordPsi g G_n n x =
      G_n * Real.exp (-(g * Real.exp (-x))) * (2 * g * Real.exp (-x)) ^ (g - (n : ℝ) - 1 / 2) *
        SpecialFunctions.confluentHypergeometric (-(n : ℝ)) (2 * g - 2 * (n : ℝ))
          (2 * g * Real.exp (-x)) := by
  rfl

/-! ### 2. Momentum-Space Shift Operator, Hamiltonians, and Wavefunctions -/

/-- Momentum-space imaginary shift operator $(T^j F)(p) = F(p - j\mathrm{i})$. -/
@[nolint defsWithUnderscore]
def shiftOp (j : ℤ) (F : ℂ → ℂ) (p : ℂ) : ℂ :=
  F (p - (j : ℂ) * Complex.I)

/-- Function-level unfolding of `shiftOp`. -/
theorem shiftOp_def :
    shiftOp = fun (j : ℤ) (F : ℂ → ℂ) (p : ℂ) ↦ F (p - (j : ℂ) * Complex.I) := by
  rfl

/-- Pointwise evaluation formula for `shiftOp`. -/
@[simp]
theorem shiftOp_apply (j : ℤ) (F : ℂ → ℂ) (p : ℂ) :
    shiftOp j F p = F (p - (j : ℂ) * Complex.I) := by
  rfl

/-- Zero shift acts as the identity operator: $T^0 F = F$. -/
theorem shiftOp_zero (F : ℂ → ℂ) : shiftOp 0 F = F := by
  funext p
  simp only [shiftOp_apply, Int.cast_zero, zero_mul, sub_zero]

/-- Pointwise evaluation of the zero shift: $T^0 F(p) = F(p)$. -/
theorem shiftOp_zero_apply (F : ℂ → ℂ) (p : ℂ) : shiftOp 0 F p = F p := by
  rw [shiftOp_zero]

/-- Composition law for imaginary shift operators: $T^i (T^j F) = T^{i+j} F$. -/
theorem shiftOp_add (i j : ℤ) (F : ℂ → ℂ) : shiftOp i (shiftOp j F) = shiftOp (i + j) F := by
  funext p
  simp only [shiftOp_apply, Int.cast_add]
  ring_nf

/-- Pointwise composition law for imaginary shift operators. -/
theorem shiftOp_add_apply (i j : ℤ) (F : ℂ → ℂ) (p : ℂ) :
    shiftOp i (shiftOp j F) p = shiftOp (i + j) F p := by
  rw [shiftOp_add]

/-- Homogeneity of `shiftOp` under left scalar multiplication. -/
theorem shiftOp_const_mul (j : ℤ) (c : ℂ) (F : ℂ → ℂ) (p : ℂ) :
    shiftOp j (fun q ↦ c * F q) p = c * shiftOp j F p := by
  rfl

/-- Homogeneity of `shiftOp` under right scalar multiplication. -/
theorem shiftOp_mul_const (j : ℤ) (F : ℂ → ℂ) (c p : ℂ) :
    shiftOp j (fun q ↦ F q * c) p = shiftOp j F p * c := by
  rfl

/-- Additivity of `shiftOp` on pointwise function sums. -/
theorem shiftOp_add_fun (j : ℤ) (F G : ℂ → ℂ) (p : ℂ) :
    shiftOp j (fun q ↦ F q + G q) p = shiftOp j F p + shiftOp j G p := by
  rfl

/-- Subtraction law for `shiftOp` on pointwise function differences. -/
theorem shiftOp_sub_fun (j : ℤ) (F G : ℂ → ℂ) (p : ℂ) :
    shiftOp j (fun q ↦ F q - G q) p = shiftOp j F p - shiftOp j G p := by
  rfl

/-- Negation law for `shiftOp` on negated functions. -/
theorem shiftOp_neg_fun (j : ℤ) (F : ℂ → ℂ) (p : ℂ) :
    shiftOp j (fun q ↦ -F q) p = -shiftOp j F p := by
  rfl

/-- Linearity of `shiftOp` over finite sums of functions. -/
theorem shiftOp_finset_sum {ι : Type*} (j : ℤ) (s : Finset ι) (f : ι → ℂ → ℂ) (p : ℂ) :
    shiftOp j (fun q ↦ ∑ k ∈ s, f k q) p = ∑ k ∈ s, shiftOp j (f k) p := by
  rfl

/-- Momentum-space Morse Hamiltonian $H = p^2 + g^2(T^2 - 2T)$. -/
@[nolint defsWithUnderscore]
def morseMomHam (g : ℂ) (F : ℂ → ℂ) (p : ℂ) : ℂ :=
  p ^ 2 * F p + g ^ 2 * (shiftOp 2 F p - 2 * shiftOp 1 F p)

/-- Function-level unfolding of `morseMomHam`. -/
theorem morseMomHam_def :
    morseMomHam = fun (g : ℂ) (F : ℂ → ℂ) (p : ℂ) ↦
      p ^ 2 * F p + g ^ 2 * (shiftOp 2 F p - 2 * shiftOp 1 F p) := by
  rfl

/-- Pointwise evaluation formula for `morseMomHam`. -/
@[simp]
theorem morseMomHam_apply (g : ℂ) (F : ℂ → ℂ) (p : ℂ) :
    morseMomHam g F p = p ^ 2 * F p + g ^ 2 * (shiftOp 2 F p - 2 * shiftOp 1 F p) := by
  rfl

/-- Homogeneity of `morseMomHam` under left scalar multiplication. -/
theorem morseMomHam_const_mul (g c : ℂ) (F : ℂ → ℂ) (p : ℂ) :
    morseMomHam g (fun q ↦ c * F q) p = c * morseMomHam g F p := by
  simp only [morseMomHam_apply, shiftOp_const_mul]
  ring

/-- Homogeneity of `morseMomHam` under right scalar multiplication. -/
theorem morseMomHam_mul_const (g : ℂ) (F : ℂ → ℂ) (c p : ℂ) :
    morseMomHam g (fun q ↦ F q * c) p = morseMomHam g F p * c := by
  simp only [morseMomHam_apply, shiftOp_mul_const]
  ring

/-- Additivity of `morseMomHam` on pointwise function sums. -/
theorem morseMomHam_add_fun (g : ℂ) (F G : ℂ → ℂ) (p : ℂ) :
    morseMomHam g (fun q ↦ F q + G q) p = morseMomHam g F p + morseMomHam g G p := by
  simp only [morseMomHam_apply, shiftOp_add_fun]
  ring

/-- Subtraction law for `morseMomHam` on pointwise function differences. -/
theorem morseMomHam_sub_fun (g : ℂ) (F G : ℂ → ℂ) (p : ℂ) :
    morseMomHam g (fun q ↦ F q - G q) p = morseMomHam g F p - morseMomHam g G p := by
  simp only [morseMomHam_apply, shiftOp_sub_fun]
  ring

/-- Negation law for `morseMomHam` on negated functions. -/
theorem morseMomHam_neg_fun (g : ℂ) (F : ℂ → ℂ) (p : ℂ) :
    morseMomHam g (fun q ↦ -F q) p = -morseMomHam g F p := by
  simp only [morseMomHam_apply, shiftOp_neg_fun]
  ring

/-- Linearity of `morseMomHam` over finite sums of functions. -/
theorem morseMomHam_finset_sum {ι : Type*} (g : ℂ) (s : Finset ι) (f : ι → ℂ → ℂ) (p : ℂ) :
    morseMomHam g (fun q ↦ ∑ k ∈ s, f k q) p = ∑ k ∈ s, morseMomHam g (f k) p := by
  simp only [morseMomHam_apply, shiftOp_finset_sum, mul_sub, Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Sun--Dong hypergeometric form of the momentum-space Morse wavefunction $\Psi_n(p)$. -/
@[nolint defsWithUnderscore]
def morseMomPsiSD (g K_n : ℂ) (n : ℕ) (p : ℂ) : ℂ :=
  K_n * Complex.Gamma (g - (n : ℂ) - 1 / 2 + Complex.I * p) * g ^ (-Complex.I * p) *
    ordinaryHypergeometric (-(n : ℂ)) (g - (n : ℂ) - 1 / 2 + Complex.I * p)
      (2 * g - 2 * (n : ℂ)) 2

/-- Function-level unfolding of `morseMomPsiSD`. -/
theorem morseMomPsiSD_def :
    morseMomPsiSD = fun (g K_n : ℂ) (n : ℕ) (p : ℂ) ↦
      K_n * Complex.Gamma (g - (n : ℂ) - 1 / 2 + Complex.I * p) * g ^ (-Complex.I * p) *
        ordinaryHypergeometric (-(n : ℂ)) (g - (n : ℂ) - 1 / 2 + Complex.I * p)
          (2 * g - 2 * (n : ℂ)) 2 := by
  rfl

/-- Pointwise evaluation formula for `morseMomPsiSD`. -/
@[simp]
theorem morseMomPsiSD_apply (g K_n : ℂ) (n : ℕ) (p : ℂ) :
    morseMomPsiSD g K_n n p =
      K_n * Complex.Gamma (g - (n : ℂ) - 1 / 2 + Complex.I * p) * g ^ (-Complex.I * p) *
        ordinaryHypergeometric (-(n : ℂ)) (g - (n : ℂ) - 1 / 2 + Complex.I * p)
          (2 * g - 2 * (n : ℂ)) 2 := by
  rfl

/-- Unnormalized ground-state momentum-space Morse wavefunction
$\Psi_0(p) = g^{-\mathrm{i}p}\Gamma(g - 1/2 + \mathrm{i}p)$. -/
@[nolint defsWithUnderscore]
def morseGroundMomPsi (g p : ℂ) : ℂ :=
  g ^ (-Complex.I * p) * Complex.Gamma (g - 1 / 2 + Complex.I * p)

/-- Function-level unfolding of `morseGroundMomPsi`. -/
theorem morseGroundMomPsi_def :
    morseGroundMomPsi = fun g p : ℂ ↦
      g ^ (-Complex.I * p) * Complex.Gamma (g - 1 / 2 + Complex.I * p) := by
  rfl

/-- Pointwise evaluation formula for `morseGroundMomPsi`. -/
@[simp]
theorem morseGroundMomPsi_apply (g p : ℂ) :
    morseGroundMomPsi g p = g ^ (-Complex.I * p) * Complex.Gamma (g - 1 / 2 + Complex.I * p) := by
  rfl

/-- Conjugated momentum-space difference operator
$W = p^2 I + ((g + \mathrm{i}p)^2 - 1/4)T^2 - 2g(g - 1/2 + \mathrm{i}p)T$. -/
@[nolint defsWithUnderscore]
def morseWOp (g : ℂ) (F : ℂ → ℂ) (p : ℂ) : ℂ :=
  p ^ 2 * F p + ((g + Complex.I * p) ^ 2 - 1 / 4) * shiftOp 2 F p -
    2 * g * (g - 1 / 2 + Complex.I * p) * shiftOp 1 F p

/-- Function-level unfolding of `morseWOp`. -/
theorem morseWOp_def :
    morseWOp = fun (g : ℂ) (F : ℂ → ℂ) (p : ℂ) ↦
      p ^ 2 * F p + ((g + Complex.I * p) ^ 2 - 1 / 4) * shiftOp 2 F p -
        2 * g * (g - 1 / 2 + Complex.I * p) * shiftOp 1 F p := by
  rfl

/-- Pointwise evaluation formula for `morseWOp`. -/
@[simp]
theorem morseWOp_apply (g : ℂ) (F : ℂ → ℂ) (p : ℂ) :
    morseWOp g F p =
      p ^ 2 * F p + ((g + Complex.I * p) ^ 2 - 1 / 4) * shiftOp 2 F p -
        2 * g * (g - 1 / 2 + Complex.I * p) * shiftOp 1 F p := by
  rfl

/-- Homogeneity of `morseWOp` under left scalar multiplication. -/
theorem morseWOp_const_mul (g c : ℂ) (F : ℂ → ℂ) (p : ℂ) :
    morseWOp g (fun q ↦ c * F q) p = c * morseWOp g F p := by
  simp only [morseWOp_apply, shiftOp_const_mul]
  ring

/-- Homogeneity of `morseWOp` under right scalar multiplication. -/
theorem morseWOp_mul_const (g : ℂ) (F : ℂ → ℂ) (c p : ℂ) :
    morseWOp g (fun q ↦ F q * c) p = morseWOp g F p * c := by
  simp only [morseWOp_apply, shiftOp_mul_const]
  ring

/-- Additivity of `morseWOp` on pointwise function sums. -/
theorem morseWOp_add_fun (g : ℂ) (F G : ℂ → ℂ) (p : ℂ) :
    morseWOp g (fun q ↦ F q + G q) p = morseWOp g F p + morseWOp g G p := by
  simp only [morseWOp_apply, shiftOp_add_fun]
  ring

/-- Subtraction law for `morseWOp` on pointwise function differences. -/
theorem morseWOp_sub_fun (g : ℂ) (F G : ℂ → ℂ) (p : ℂ) :
    morseWOp g (fun q ↦ F q - G q) p = morseWOp g F p - morseWOp g G p := by
  simp only [morseWOp_apply, shiftOp_sub_fun]
  ring

/-- Negation law for `morseWOp` on negated functions. -/
theorem morseWOp_neg_fun (g : ℂ) (F : ℂ → ℂ) (p : ℂ) :
    morseWOp g (fun q ↦ -F q) p = -morseWOp g F p := by
  simp only [morseWOp_apply, shiftOp_neg_fun]
  ring

/-- Linearity of `morseWOp` over finite sums of functions. -/
theorem morseWOp_finset_sum {ι : Type*} (g : ℂ) (s : Finset ι) (f : ι → ℂ → ℂ) (p : ℂ) :
    morseWOp g (fun q ↦ ∑ k ∈ s, f k q) p = ∑ k ∈ s, morseWOp g (f k) p := by
  simp only [morseWOp_apply, shiftOp_finset_sum, Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

/-! ### 3. Rational Basis, Expansion Coefficients, and KMJ Identification -/

/-- Rational basis function $\chi_k(p) = (-\mathrm{i} p - g + 3/2)_k^{-1}$. -/
@[nolint defsWithUnderscore]
def chiBasis (g : ℂ) (k : ℕ) (p : ℂ) : ℂ :=
  ((ascPochhammer ℂ k).eval (-Complex.I * p - g + 3 / 2))⁻¹

/-- Function-level unfolding of `chiBasis`. -/
theorem chiBasis_def :
    chiBasis = fun (g : ℂ) (k : ℕ) (p : ℂ) ↦
      ((ascPochhammer ℂ k).eval (-Complex.I * p - g + 3 / 2))⁻¹ := by
  rfl

/-- Pointwise evaluation formula for `chiBasis`. -/
@[simp]
theorem chiBasis_apply (g : ℂ) (k : ℕ) (p : ℂ) :
    chiBasis g k p = ((ascPochhammer ℂ k).eval (-Complex.I * p - g + 3 / 2))⁻¹ := by
  rfl

/-- Zero-th rational basis element equals $1$: $\chi_0(p) = 1$. -/
theorem chiBasis_zero (g p : ℂ) : chiBasis g 0 p = 1 := by
  simp only [chiBasis_apply, ascPochhammer_zero, eval_one, inv_one]

/-- Expansion coefficients $A_{n,k} = \frac{(-n)_k (n + 1 - 2g)_k}{k!} (1/2)^k$. -/
@[nolint defsWithUnderscore]
def morseCoeffA (g : ℂ) (n k : ℕ) : ℂ :=
  (ascPochhammer ℂ k).eval (-(n : ℂ)) *
    (ascPochhammer ℂ k).eval ((n : ℂ) + 1 - 2 * g) / (k ! : ℂ) * (1 / 2 : ℂ) ^ k

/-- Function-level unfolding of `morseCoeffA`. -/
theorem morseCoeffA_def :
    morseCoeffA = fun (g : ℂ) (n k : ℕ) ↦
      (ascPochhammer ℂ k).eval (-(n : ℂ)) *
        (ascPochhammer ℂ k).eval ((n : ℂ) + 1 - 2 * g) / (k ! : ℂ) * (1 / 2 : ℂ) ^ k := by
  rfl

/-- Pointwise evaluation formula for `morseCoeffA`. -/
@[simp]
theorem morseCoeffA_apply (g : ℂ) (n k : ℕ) :
    morseCoeffA g n k =
      (ascPochhammer ℂ k).eval (-(n : ℂ)) *
        (ascPochhammer ℂ k).eval ((n : ℂ) + 1 - 2 * g) / (k ! : ℂ) * (1 / 2 : ℂ) ^ k := by
  rfl

/-- Normalized initial expansion coefficient: $A_{n,0} = 1$. -/
theorem morseCoeffA_zero (g : ℂ) (n : ℕ) : morseCoeffA g n 0 = 1 := by
  simp only [morseCoeffA_apply, ascPochhammer_zero, eval_one, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_zero]

/-- Vanishing of expansion coefficients beyond degree $n$: $A_{n,k} = 0$ for $n < k$. -/
theorem morseCoeffA_eq_zero_of_lt (g : ℂ) {n k : ℕ} (hk : n < k) :
    morseCoeffA g n k = 0 := by
  simp only [morseCoeffA_apply, ascPochhammer_eval_neg_natCast_of_lt hk, zero_mul, zero_div]

/-- Rational eigenfunction
$R_n(p) = {}_2\mathrm{F}_1(-n, n + 1 - 2g; -\mathrm{i}p - g + 3/2; 1/2)$. -/
@[nolint defsWithUnderscore]
def morseRationalR (g : ℂ) (n : ℕ) (p : ℂ) : ℂ :=
  ordinaryHypergeometric (-(n : ℂ)) ((n : ℂ) + 1 - 2 * g) (-Complex.I * p - g + 3 / 2) (1 / 2)

/-- Function-level unfolding of `morseRationalR`. -/
theorem morseRationalR_def :
    morseRationalR = fun (g : ℂ) (n : ℕ) (p : ℂ) ↦
      ordinaryHypergeometric (-(n : ℂ)) ((n : ℂ) + 1 - 2 * g)
        (-Complex.I * p - g + 3 / 2) (1 / 2) := by
  rfl

/-- Pointwise evaluation formula for `morseRationalR`. -/
@[simp]
theorem morseRationalR_apply (g : ℂ) (n : ℕ) (p : ℂ) :
    morseRationalR g n p =
      ordinaryHypergeometric (-(n : ℂ)) ((n : ℂ) + 1 - 2 * g)
        (-Complex.I * p - g + 3 / 2) (1 / 2) := by
  rfl

/-- Ground-state rational factor equals $1$: $R_0(p) = 1$. -/
theorem morseRationalR_zero (g p : ℂ) : morseRationalR g 0 p = 1 := by
  rw [morseRationalR_apply, Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum]
  simp [ordinaryHypergeometricCoefficient]

/-- Finite rational-basis expansion $R_n(p) = \sum_{k=0}^n A_{n,k} \chi_k(p)$. -/
theorem morseRationalR_eq_sum_chiBasis (g : ℂ) (n : ℕ) (p : ℂ) :
    morseRationalR g n p = ∑ k ∈ Finset.range (n + 1), morseCoeffA g n k * chiBasis g k p := by
  rw [morseRationalR_apply,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [morseCoeffA_apply, chiBasis_apply, div_eq_mul_inv, mul_inv]
  ring

/-- Factored momentum-space Morse wavefunction $\Psi_n(p) = \kappa_n \Psi_0(p) R_n(p)$. -/
@[nolint defsWithUnderscore]
def morseMomPsi (g κ_n : ℂ) (n : ℕ) (p : ℂ) : ℂ :=
  κ_n * morseGroundMomPsi g p * morseRationalR g n p

/-- Function-level unfolding of `morseMomPsi`. -/
theorem morseMomPsi_def :
    morseMomPsi = fun (g κ_n : ℂ) (n : ℕ) (p : ℂ) ↦
      κ_n * morseGroundMomPsi g p * morseRationalR g n p := by
  rfl

/-- Pointwise evaluation formula for `morseMomPsi`. -/
@[simp]
theorem morseMomPsi_apply (g κ_n : ℂ) (n : ℕ) (p : ℂ) :
    morseMomPsi g κ_n n p = κ_n * morseGroundMomPsi g p * morseRationalR g n p := by
  rfl

/-- Koepf--Masjed-Jamei finite biorthogonal rational function
$B_n(x; a, b) = {}_2\mathrm{F}_1(-n, n - a - b; 1 - a - x; 1/2)$. -/
@[nolint defsWithUnderscore]
def kmjRational (n : ℕ) (x a b : ℂ) : ℂ :=
  ordinaryHypergeometric (-(n : ℂ)) ((n : ℂ) - a - b) (1 - a - x) (1 / 2)

/-- Function-level unfolding of `kmjRational`. -/
theorem kmjRational_def :
    kmjRational = fun (n : ℕ) (x a b : ℂ) ↦
      ordinaryHypergeometric (-(n : ℂ)) ((n : ℂ) - a - b) (1 - a - x) (1 / 2) := by
  rfl

/-- Pointwise evaluation formula for `kmjRational`. -/
@[simp]
theorem kmjRational_apply (n : ℕ) (x a b : ℂ) :
    kmjRational n x a b =
      ordinaryHypergeometric (-(n : ℂ)) ((n : ℂ) - a - b) (1 - a - x) (1 / 2) := by
  rfl

/-- Identification $R_n(p) = B_n(\mathrm{i} p; g - 1/2, g - 1/2)$ with the symmetric
Koepf--Masjed-Jamei rational functions. -/
theorem morseRationalR_eq_kmjRational (g : ℂ) (n : ℕ) (p : ℂ) :
    morseRationalR g n p = kmjRational n (Complex.I * p) (g - 1 / 2) (g - 1 / 2) := by
  simp only [morseRationalR_apply, kmjRational_apply]
  congr 1 <;> ring

/-- Orthogonality weight $w(p) = |\Gamma(g - 1/2 + \mathrm{i}p)|^2$ on the real momentum axis. -/
@[nolint defsWithUnderscore]
def morseWeight (g p : ℝ) : ℝ :=
  ‖Complex.Gamma ((g : ℂ) - 1 / 2 + Complex.I * (p : ℂ))‖ ^ 2

/-- Function-level unfolding of `morseWeight`. -/
theorem morseWeight_def :
    morseWeight = fun g p : ℝ ↦
      ‖Complex.Gamma ((g : ℂ) - 1 / 2 + Complex.I * (p : ℂ))‖ ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `morseWeight`. -/
@[simp]
theorem morseWeight_apply (g p : ℝ) :
    morseWeight g p = ‖Complex.Gamma ((g : ℂ) - 1 / 2 + Complex.I * (p : ℂ))‖ ^ 2 := by
  rfl

/-- Nonnegativity of the Morse orthogonality weight $w(p) \ge 0$. -/
theorem morseWeight_nonneg (g p : ℝ) : 0 ≤ morseWeight g p :=
  sq_nonneg _

/-! ### 4. GEVP Coefficients and Cleared-Denominator Variants -/

/-- GEVP pencil coefficient $\eta_{2,n} = n - g - 1/2$. -/
@[nolint defsWithUnderscore]
def gevpEta2 (g : ℂ) (n : ℕ) : ℂ :=
  (n : ℂ) - g - 1 / 2

/-- Function-level unfolding of `gevpEta2`. -/
theorem gevpEta2_def :
    gevpEta2 = fun (g : ℂ) (n : ℕ) ↦ (n : ℂ) - g - 1 / 2 := by
  rfl

/-- Pointwise evaluation formula for `gevpEta2`. -/
@[simp]
theorem gevpEta2_apply (g : ℂ) (n : ℕ) :
    gevpEta2 g n = (n : ℂ) - g - 1 / 2 := by
  rfl

/-- GEVP pencil coefficient $\eta_{1,n} = \frac{(g-n)(2g-n-1)(g-n-3/2)}{n(g-n-1)}$. -/
@[nolint defsWithUnderscore]
def gevpEta1 (g : ℂ) (n : ℕ) : ℂ :=
  (g - n) * (2 * g - n - 1) * (g - n - 3 / 2) / ((n : ℂ) * (g - n - 1))

/-- Function-level unfolding of `gevpEta1`. -/
theorem gevpEta1_def :
    gevpEta1 = fun (g : ℂ) (n : ℕ) ↦
      (g - n) * (2 * g - n - 1) * (g - n - 3 / 2) / ((n : ℂ) * (g - n - 1)) := by
  rfl

/-- Pointwise evaluation formula for `gevpEta1`. -/
@[simp]
theorem gevpEta1_apply (g : ℂ) (n : ℕ) :
    gevpEta1 g n = (g - n) * (2 * g - n - 1) * (g - n - 3 / 2) / ((n : ℂ) * (g - n - 1)) := by
  rfl

/-- GEVP pencil coefficient $\eta_{0,n} = \frac{g(g-n-1/2)}{n(g-n-1)}$. -/
@[nolint defsWithUnderscore]
def gevpEta0 (g : ℂ) (n : ℕ) : ℂ :=
  g * (g - n - 1 / 2) / ((n : ℂ) * (g - n - 1))

/-- Function-level unfolding of `gevpEta0`. -/
theorem gevpEta0_def :
    gevpEta0 = fun (g : ℂ) (n : ℕ) ↦ g * (g - n - 1 / 2) / ((n : ℂ) * (g - n - 1)) := by
  rfl

/-- Pointwise evaluation formula for `gevpEta0`. -/
@[simp]
theorem gevpEta0_apply (g : ℂ) (n : ℕ) :
    gevpEta0 g n = g * (g - n - 1 / 2) / ((n : ℂ) * (g - n - 1)) := by
  rfl

/-- GEVP pencil coefficient $\xi_{2,n} = 1$. -/
@[nolint defsWithUnderscore]
def gevpXi2 : ℂ :=
  1

/-- Evaluation formula for `gevpXi2`. -/
@[simp]
theorem gevpXi2_def : gevpXi2 = 1 := by
  rfl

/-- GEVP pencil coefficient $\xi_{1,n} = \frac{(g-n)(2g-n-1)}{n(g-n-1)}$. -/
@[nolint defsWithUnderscore]
def gevpXi1 (g : ℂ) (n : ℕ) : ℂ :=
  (g - n) * (2 * g - n - 1) / ((n : ℂ) * (g - n - 1))

/-- Function-level unfolding of `gevpXi1`. -/
theorem gevpXi1_def :
    gevpXi1 = fun (g : ℂ) (n : ℕ) ↦ (g - n) * (2 * g - n - 1) / ((n : ℂ) * (g - n - 1)) := by
  rfl

/-- Pointwise evaluation formula for `gevpXi1`. -/
@[simp]
theorem gevpXi1_apply (g : ℂ) (n : ℕ) :
    gevpXi1 g n = (g - n) * (2 * g - n - 1) / ((n : ℂ) * (g - n - 1)) := by
  rfl

/-- GEVP pencil coefficient $\xi_{0,n} = -\frac{g(2g-2n-1)}{n(g-n-1)}$. -/
@[nolint defsWithUnderscore]
def gevpXi0 (g : ℂ) (n : ℕ) : ℂ :=
  -(g * (2 * g - 2 * n - 1) / ((n : ℂ) * (g - n - 1)))

/-- Function-level unfolding of `gevpXi0`. -/
theorem gevpXi0_def :
    gevpXi0 = fun (g : ℂ) (n : ℕ) ↦ -(g * (2 * g - 2 * n - 1) / ((n : ℂ) * (g - n - 1))) := by
  rfl

/-- Pointwise evaluation formula for `gevpXi0`. -/
@[simp]
theorem gevpXi0_apply (g : ℂ) (n : ℕ) :
    gevpXi0 g n = -(g * (2 * g - 2 * n - 1) / ((n : ℂ) * (g - n - 1))) := by
  rfl

/-- Cleared-denominator GEVP coefficient $\tilde{\eta}_{2,n} = n(g-n-1)\eta_{2,n}$. -/
@[nolint defsWithUnderscore]
def gevpEta2Tilde (g : ℂ) (n : ℕ) : ℂ :=
  (n : ℂ) * (g - n - 1) * ((n : ℂ) - g - 1 / 2)

/-- Function-level unfolding of `gevpEta2Tilde`. -/
theorem gevpEta2Tilde_def :
    gevpEta2Tilde = fun (g : ℂ) (n : ℕ) ↦ (n : ℂ) * (g - n - 1) * ((n : ℂ) - g - 1 / 2) := by
  rfl

/-- Pointwise evaluation formula for `gevpEta2Tilde`. -/
@[simp]
theorem gevpEta2Tilde_apply (g : ℂ) (n : ℕ) :
    gevpEta2Tilde g n = (n : ℂ) * (g - n - 1) * ((n : ℂ) - g - 1 / 2) := by
  rfl

/-- Cleared-denominator GEVP coefficient
$\tilde{\eta}_{1,n} = (g-n)(2g-n-1)(g-n-3/2)$. -/
@[nolint defsWithUnderscore]
def gevpEta1Tilde (g : ℂ) (n : ℕ) : ℂ :=
  (g - n) * (2 * g - n - 1) * (g - n - 3 / 2)

/-- Function-level unfolding of `gevpEta1Tilde`. -/
theorem gevpEta1Tilde_def :
    gevpEta1Tilde = fun (g : ℂ) (n : ℕ) ↦ (g - n) * (2 * g - n - 1) * (g - n - 3 / 2) := by
  rfl

/-- Pointwise evaluation formula for `gevpEta1Tilde`. -/
@[simp]
theorem gevpEta1Tilde_apply (g : ℂ) (n : ℕ) :
    gevpEta1Tilde g n = (g - n) * (2 * g - n - 1) * (g - n - 3 / 2) := by
  rfl

/-- Cleared-denominator GEVP coefficient $\tilde{\eta}_{0,n} = g(g-n-1/2)$. -/
@[nolint defsWithUnderscore]
def gevpEta0Tilde (g : ℂ) (n : ℕ) : ℂ :=
  g * (g - n - 1 / 2)

/-- Function-level unfolding of `gevpEta0Tilde`. -/
theorem gevpEta0Tilde_def :
    gevpEta0Tilde = fun (g : ℂ) (n : ℕ) ↦ g * (g - n - 1 / 2) := by
  rfl

/-- Pointwise evaluation formula for `gevpEta0Tilde`. -/
@[simp]
theorem gevpEta0Tilde_apply (g : ℂ) (n : ℕ) :
    gevpEta0Tilde g n = g * (g - n - 1 / 2) := by
  rfl

/-- Cleared-denominator GEVP coefficient $\tilde{\xi}_{2,n} = n(g-n-1)$. -/
@[nolint defsWithUnderscore]
def gevpXi2Tilde (g : ℂ) (n : ℕ) : ℂ :=
  (n : ℂ) * (g - n - 1)

/-- Function-level unfolding of `gevpXi2Tilde`. -/
theorem gevpXi2Tilde_def :
    gevpXi2Tilde = fun (g : ℂ) (n : ℕ) ↦ (n : ℂ) * (g - n - 1) := by
  rfl

/-- Pointwise evaluation formula for `gevpXi2Tilde`. -/
@[simp]
theorem gevpXi2Tilde_apply (g : ℂ) (n : ℕ) :
    gevpXi2Tilde g n = (n : ℂ) * (g - n - 1) := by
  rfl

/-- Cleared-denominator GEVP coefficient $\tilde{\xi}_{1,n} = (g-n)(2g-n-1)$. -/
@[nolint defsWithUnderscore]
def gevpXi1Tilde (g : ℂ) (n : ℕ) : ℂ :=
  (g - n) * (2 * g - n - 1)

/-- Function-level unfolding of `gevpXi1Tilde`. -/
theorem gevpXi1Tilde_def :
    gevpXi1Tilde = fun (g : ℂ) (n : ℕ) ↦ (g - n) * (2 * g - n - 1) := by
  rfl

/-- Pointwise evaluation formula for `gevpXi1Tilde`. -/
@[simp]
theorem gevpXi1Tilde_apply (g : ℂ) (n : ℕ) :
    gevpXi1Tilde g n = (g - n) * (2 * g - n - 1) := by
  rfl

/-- Cleared-denominator GEVP coefficient $\tilde{\xi}_{0,n} = -g(2g-2n-1)$. -/
@[nolint defsWithUnderscore]
def gevpXi0Tilde (g : ℂ) (n : ℕ) : ℂ :=
  -(g * (2 * g - 2 * n - 1))

/-- Function-level unfolding of `gevpXi0Tilde`. -/
theorem gevpXi0Tilde_def :
    gevpXi0Tilde = fun (g : ℂ) (n : ℕ) ↦ -(g * (2 * g - 2 * n - 1)) := by
  rfl

/-- Pointwise evaluation formula for `gevpXi0Tilde`. -/
@[simp]
theorem gevpXi0Tilde_apply (g : ℂ) (n : ℕ) :
    gevpXi0Tilde g n = -(g * (2 * g - 2 * n - 1)) := by
  rfl

/-- Relation between `gevpEta2` and `gevpEta2Tilde`. -/
theorem mul_gevpEta2_eq_tilde (g : ℂ) (n : ℕ) :
    (n : ℂ) * (g - n - 1) * gevpEta2 g n = gevpEta2Tilde g n := by
  rfl

/-- Relation between `gevpEta1` and `gevpEta1Tilde` as a quotient. -/
theorem gevpEta1_eq_tilde_div (g : ℂ) (n : ℕ) :
    gevpEta1 g n = gevpEta1Tilde g n / ((n : ℂ) * (g - n - 1)) := by
  rfl

/-- Relation between `gevpEta0` and `gevpEta0Tilde` as a quotient. -/
theorem gevpEta0_eq_tilde_div (g : ℂ) (n : ℕ) :
    gevpEta0 g n = gevpEta0Tilde g n / ((n : ℂ) * (g - n - 1)) := by
  rfl

/-- Relation between `gevpXi2` and `gevpXi2Tilde`. -/
theorem mul_gevpXi2_eq_tilde (g : ℂ) (n : ℕ) :
    (n : ℂ) * (g - n - 1) * gevpXi2 = gevpXi2Tilde g n := by
  simp only [gevpXi2_def, mul_one, gevpXi2Tilde_apply]

/-- Relation between `gevpXi1` and `gevpXi1Tilde` as a quotient. -/
theorem gevpXi1_eq_tilde_div (g : ℂ) (n : ℕ) :
    gevpXi1 g n = gevpXi1Tilde g n / ((n : ℂ) * (g - n - 1)) := by
  rfl

/-- Relation between `gevpXi0` and `gevpXi0Tilde` as a quotient. -/
theorem gevpXi0_eq_tilde_div (g : ℂ) (n : ℕ) :
    gevpXi0 g n = gevpXi0Tilde g n / ((n : ℂ) * (g - n - 1)) := by
  simp only [gevpXi0_apply, gevpXi0Tilde_apply, neg_div]

/-- Clearing the denominator on `gevpEta1` when $n(g - n - 1) \ne 0$. -/
theorem mul_gevpEta1_eq_tilde {g : ℂ} {n : ℕ} (hden : (n : ℂ) * (g - n - 1) ≠ 0) :
    (n : ℂ) * (g - n - 1) * gevpEta1 g n = gevpEta1Tilde g n := by
  rw [gevpEta1_eq_tilde_div, mul_div_cancel₀ _ hden]

/-- Clearing the denominator on `gevpEta0` when $n(g - n - 1) \ne 0$. -/
theorem mul_gevpEta0_eq_tilde {g : ℂ} {n : ℕ} (hden : (n : ℂ) * (g - n - 1) ≠ 0) :
    (n : ℂ) * (g - n - 1) * gevpEta0 g n = gevpEta0Tilde g n := by
  rw [gevpEta0_eq_tilde_div, mul_div_cancel₀ _ hden]

/-- Clearing the denominator on `gevpXi1` when $n(g - n - 1) \ne 0$. -/
theorem mul_gevpXi1_eq_tilde {g : ℂ} {n : ℕ} (hden : (n : ℂ) * (g - n - 1) ≠ 0) :
    (n : ℂ) * (g - n - 1) * gevpXi1 g n = gevpXi1Tilde g n := by
  rw [gevpXi1_eq_tilde_div, mul_div_cancel₀ _ hden]

/-- Clearing the denominator on `gevpXi0` when $n(g - n - 1) \ne 0$. -/
theorem mul_gevpXi0_eq_tilde {g : ℂ} {n : ℕ} (hden : (n : ℂ) * (g - n - 1) ≠ 0) :
    (n : ℂ) * (g - n - 1) * gevpXi0 g n = gevpXi0Tilde g n := by
  rw [gevpXi0_eq_tilde_div, mul_div_cancel₀ _ hden]

/-- Quotient representation of `gevpEta2` when $n(g - n - 1) \ne 0$. -/
theorem gevpEta2_eq_tilde_div {g : ℂ} {n : ℕ} (hden : (n : ℂ) * (g - n - 1) ≠ 0) :
    gevpEta2 g n = gevpEta2Tilde g n / ((n : ℂ) * (g - n - 1)) := by
  rw [← mul_gevpEta2_eq_tilde, mul_div_cancel_left₀ _ hden]

/-- Quotient representation of `gevpXi2` when $n(g - n - 1) \ne 0$. -/
theorem gevpXi2_eq_tilde_div {g : ℂ} {n : ℕ} (hden : (n : ℂ) * (g - n - 1) ≠ 0) :
    gevpXi2 = gevpXi2Tilde g n / ((n : ℂ) * (g - n - 1)) := by
  rw [← mul_gevpXi2_eq_tilde, mul_div_cancel_left₀ _ hden]

/-! ### 5. Polynomial Factor $V_n(p)$ and Explicit Polynomial Representation -/

/-- Polynomial factor $V_n(p) = {}_2\mathrm{F}_1(-n, g - n + \mathrm{i} p - 1/2; 2g - 2n; 2)$
after extracting the poles of $R_n(p)$. -/
@[nolint defsWithUnderscore]
def morsePolyV (g : ℂ) (n : ℕ) (p : ℂ) : ℂ :=
  ordinaryHypergeometric (-(n : ℂ)) (g - (n : ℂ) + Complex.I * p - 1 / 2)
    (2 * g - 2 * (n : ℂ)) 2

/-- Function-level unfolding of `morsePolyV`. -/
theorem morsePolyV_def :
    morsePolyV = fun (g : ℂ) (n : ℕ) (p : ℂ) ↦
      ordinaryHypergeometric (-(n : ℂ)) (g - (n : ℂ) + Complex.I * p - 1 / 2)
        (2 * g - 2 * (n : ℂ)) 2 := by
  rfl

/-- Pointwise evaluation formula for `morsePolyV`. -/
@[simp]
theorem morsePolyV_apply (g : ℂ) (n : ℕ) (p : ℂ) :
    morsePolyV g n p =
      ordinaryHypergeometric (-(n : ℂ)) (g - (n : ℂ) + Complex.I * p - 1 / 2)
        (2 * g - 2 * (n : ℂ)) 2 := by
  rfl

/-- Ground-state polynomial factor equals $1$: $V_0(p) = 1$. -/
theorem morsePolyV_zero (g p : ℂ) : morsePolyV g 0 p = 1 := by
  rw [morsePolyV_apply, Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum]
  simp [ordinaryHypergeometricCoefficient]

/-- Relation between `morseMomPsiSD` and `morsePolyV`. -/
theorem morseMomPsiSD_eq_mul_morsePolyV (g K_n : ℂ) (n : ℕ) (p : ℂ) :
    morseMomPsiSD g K_n n p =
      K_n * Complex.Gamma (g - (n : ℂ) - 1 / 2 + Complex.I * p) * g ^ (-Complex.I * p) *
        morsePolyV g n p := by
  simp only [morseMomPsiSD_apply, morsePolyV_apply]
  congr 2
  ring

/-- Explicit polynomial in $\mathbb{C}[X]$ whose evaluation at $p$ is $V_n(p)$. -/
@[nolint defsWithUnderscore]
def morsePolyVPoly (g : ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C
      ((ascPochhammer ℂ k).eval (-(n : ℂ)) /
        ((k ! : ℂ) * (ascPochhammer ℂ k).eval (2 * g - 2 * (n : ℂ))) *
        (2 : ℂ) ^ k) *
      (ascPochhammer ℂ k).comp
        (Polynomial.C (g - (n : ℂ) - 1 / 2) + Polynomial.C Complex.I * Polynomial.X)

/-- Function-level unfolding of `morsePolyVPoly`. -/
theorem morsePolyVPoly_def :
    morsePolyVPoly = fun (g : ℂ) (n : ℕ) ↦
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) /
            ((k ! : ℂ) * (ascPochhammer ℂ k).eval (2 * g - 2 * (n : ℂ))) *
            (2 : ℂ) ^ k) *
          (ascPochhammer ℂ k).comp
            (Polynomial.C (g - (n : ℂ) - 1 / 2) + Polynomial.C Complex.I * Polynomial.X) := by
  rfl

/-- Pointwise evaluation formula for `morsePolyVPoly`. -/
@[simp]
theorem morsePolyVPoly_apply (g : ℂ) (n : ℕ) :
    morsePolyVPoly g n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C
          ((ascPochhammer ℂ k).eval (-(n : ℂ)) /
            ((k ! : ℂ) * (ascPochhammer ℂ k).eval (2 * g - 2 * (n : ℂ))) *
            (2 : ℂ) ^ k) *
          (ascPochhammer ℂ k).comp
            (Polynomial.C (g - (n : ℂ) - 1 / 2) + Polynomial.C Complex.I * Polynomial.X) := by
  rfl

/-- Evaluating `morsePolyVPoly g n` at $p \in \mathbb{C}$ recovers `morsePolyV g n p`. -/
theorem eval_morsePolyVPoly (g : ℂ) (n : ℕ) (p : ℂ) :
    (morsePolyVPoly g n).eval p = morsePolyV g n p := by
  rw [morsePolyVPoly_apply, morsePolyV_apply,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [show g - (n : ℂ) - 1 / 2 + Complex.I * p = g - (n : ℂ) + Complex.I * p - 1 / 2 by ring]
  ring

end

end Papers.arxiv_2606_24401
