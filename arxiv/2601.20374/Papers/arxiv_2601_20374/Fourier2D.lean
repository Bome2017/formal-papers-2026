module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sura Khalid Salsal, Eman Shaker Mahmood,
   Farah Tawfiq Abdul Hussien, Maryam Mahdi Alhusseini, Azhar Naji Alyahya, Nikolai Safiullin,
   "A High-Performance Fractal Encryption Framework and Modern Innovations for Secure Image
   Transmission", arXiv:2601.20374v1, https://arxiv.org/abs/2601.20374v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2D Discrete Fourier Transform, Linear Equivariance, and Radix-2 FFT Bridge

This module formalizes the two-dimensional Discrete Fourier Transform (DFT) and Inverse Discrete
Fourier Transform (IDFT) from Section 4.1(b), Equations (1)–(2), and the Fast Fourier Transform
(FFT) equivalence and complexity from Section 5(a), Equation (13), of `arXiv:2601.20374`.

## Main definitions

* `Papers.arxiv_2601_20374.fourierChar`: the additive character `a ↦ exp(2πi a.val / N)` on
  `ZMod N`.
* `Papers.arxiv_2601_20374.dft1D` / `idft1D`: 1D DFT and IDFT as `ℂ`-linear equivalences on
  `ZMod N → ℂ`.
* `Papers.arxiv_2601_20374.dft2D` / `idft2D`: 2D DFT (Equation (1)) and 2D IDFT (Equation (2))
  as `ℂ`-linear equivalences on `ZMod N × ZMod M → ℂ`.
* `Papers.arxiv_2601_20374.matApply`: linear action of a `2 × 2` matrix on `R × R`.
* `Papers.arxiv_2601_20374.fftRoot` / `fft2DEval`: radix-2 primitive root of unity and
  separable 2D FFT evaluation via `Cslib.Query.fft`.

## Main results

* `dft2D_apply_exp` / `idft2D_apply_exp`: exact agreement with Equations (1) and (2).
* `idft2D_dft2D` / `dft2D_idft2D`: exact 2D Fourier inversion.
* `idft2D_idft2D` / `dft2D_dft2D`: 2D Fourier duality and point reflection.
* `sum_norm_sq_dft2D` / `sum_norm_sq_idft2D`: 2D Parseval/Plancherel energy conservation.
* `dft2D_comp_matApply` / `idft2D_comp_dft2D_matApply`: Fourier equivariance of invertible `2 × 2`
  linear maps on `(ZMod b)²`, showing `IDFT ∘ T_A ∘ DFT` collapses to spatial permutation by
  `(A⁻¹)ᵀ` (and `A⁻¹` when `A` is symmetric).
* `cslibDft_fftRoot_eq_dft1D`, `eval_fft_eq_dft1D`, `fft2DEval_eq_dft2D`, and `fft_arith_cost`:
  exact equivalence and `O(N log N)` arithmetic complexity of radix-2 FFT (Equation (13)),
  directly reusing `CslibFrontier.Foundations.Algebra.DFT` and
  `CslibFrontier.Algorithms.Lean.Query.Arith.FFT.{Correctness,Cost}`.
-/

public section

namespace Papers.arxiv_2601_20374

open Finset Complex Matrix

section FourierChar

/-- Standard complex additive character `a ↦ exp(2πi · a.val / N)` on `ZMod N`. -/
noncomputable def fourierChar {N : ℕ} (a : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (N : ℂ))

/-- `fourierChar 0 = 1`. -/
@[simp]
theorem fourierChar_zero {N : ℕ} : fourierChar (0 : ZMod N) = 1 := by
  simp [fourierChar]

/-- Integer-cast evaluation `fourierChar (k : ZMod N) = exp(2πi k / N)`. -/
theorem fourierChar_intCast {N : ℕ} [NeZero N] (k : ℤ) :
    fourierChar (k : ZMod N) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
  unfold fourierChar
  have hdvd : (N : ℤ) ∣ (((k : ZMod N).val : ℤ) - k) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  rcases hdvd with ⟨m, hm⟩
  have hN : (N : ℂ) ≠ 0 := NeZero.ne (N : ℂ)
  have hval : (((k : ZMod N).val : ℕ) : ℂ) = (k : ℂ) + (m : ℂ) * (N : ℂ) := by
    have hm' : ((k : ZMod N).val : ℤ) = k + (N : ℤ) * m := by linarith
    have hc := congr_arg (Int.cast : ℤ → ℂ) hm'
    push_cast at hc
    linear_combination hc
  rw [hval]
  have hexp :
      2 * Real.pi * Complex.I * ((k : ℂ) + (m : ℂ) * (N : ℂ)) / (N : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp
  rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

/-- Multiplicativity of `fourierChar` with respect to addition in `ZMod N`. -/
theorem fourierChar_add {N : ℕ} [NeZero N] (a b : ZMod N) :
    fourierChar (a + b) = fourierChar a * fourierChar b := by
  have ha : (a : ZMod N) = ((a.val : ℤ) : ZMod N) := by simp
  have hb : (b : ZMod N) = ((b.val : ℤ) : ZMod N) := by simp
  conv_lhs => rw [ha, hb, ← Int.cast_add, fourierChar_intCast]
  rw [fourierChar, fourierChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Negation inverts `fourierChar`. -/
theorem fourierChar_neg {N : ℕ} [NeZero N] (a : ZMod N) :
    fourierChar (-a) = (fourierChar a)⁻¹ := by
  have ha : (a : ZMod N) = ((a.val : ℤ) : ZMod N) := by simp
  conv_lhs => rw [ha, ← Int.cast_neg, fourierChar_intCast]
  rw [fourierChar, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- Complex conjugation negates the argument of `fourierChar`. -/
theorem star_fourierChar {N : ℕ} [NeZero N] (a : ZMod N) :
    starRingEnd ℂ (fourierChar a) = fourierChar (-a) := by
  rw [fourierChar, ← Complex.exp_conj, fourierChar_neg, fourierChar, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

/-- `fourierChar t ≠ 1` for every nonzero `t : ZMod N`. -/
theorem fourierChar_ne_one_of_ne_zero {N : ℕ} [NeZero N] {t : ZMod N} (ht : t ≠ 0) :
    fourierChar t ≠ 1 := by
  intro h
  set θ : ℝ := 2 * Real.pi * (t.val : ℝ) / (N : ℝ)
  have hre : Real.cos θ = 1 := by
    have hexp : Complex.exp (↑θ * Complex.I) = 1 := by
      rw [← h, fourierChar]
      congr 1
      simp only [θ]
      push_cast
      ring
    have := congr_arg Complex.re hexp
    simpa only [Complex.exp_ofReal_mul_I_re, Complex.one_re] using this
  have hlt : (t.val : ℝ) < (N : ℝ) := by exact_mod_cast ZMod.val_lt t
  have hpos : (0 : ℝ) < (t.val : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h0 ↦ ht ((ZMod.val_eq_zero t).mp h0))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hθ_pos : 0 < θ := div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hpos) hNpos
  have hθ_lt : θ < 2 * Real.pi := by
    rw [div_lt_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos θ < 1 := by
    by_cases hle : θ ≤ Real.pi
    · have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ_pos.le, hle⟩ hθ_pos
      simpa only [Real.cos_zero] using this
    · push Not at hle
      have hsub_pos : 0 < 2 * Real.pi - θ := by linarith
      have hsub_le : 2 * Real.pi - θ ≤ Real.pi := by linarith
      have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hsub_pos.le, hsub_le⟩ hsub_pos
      simpa only [Real.cos_zero, Real.cos_two_pi_sub] using this
  linarith

/-- Character orthogonality on `ZMod N`: `∑ k, fourierChar (t * k) = if t = 0 then N else 0`. -/
theorem sum_fourierChar_mul {N : ℕ} [NeZero N] (t : ZMod N) :
    ∑ k : ZMod N, fourierChar (t * k) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with ht
  · simp only [ht, zero_mul, fourierChar_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · set S : ℂ := ∑ k : ZMod N, fourierChar (t * k)
    have hshift : fourierChar t * S = S := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun k ↦ ?_
      change fourierChar t * fourierChar (t * k) = fourierChar (t * (k + 1))
      rw [mul_add, mul_one, fourierChar_add, mul_comm]
    have hsub : (fourierChar t - 1) * S = 0 := by linear_combination hshift
    have hne : fourierChar t - 1 ≠ 0 := sub_ne_zero.mpr (fourierChar_ne_one_of_ne_zero ht)
    exact (mul_eq_zero.mp hsub).resolve_left hne

end FourierChar

section Fourier1D

variable {N : ℕ} [NeZero N]

private noncomputable def auxDFT1D (f : ZMod N → ℂ) (u : ZMod N) : ℂ :=
  ∑ x : ZMod N, f x * fourierChar (-(x * u))

private lemma auxDFT1D_neg (f : ZMod N → ℂ) :
    auxDFT1D (fun x ↦ f (-x)) = fun u ↦ auxDFT1D f (-u) := by
  ext u
  refine (Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun x ↦ ?_).symm
  simp only [Equiv.neg_apply, neg_mul, mul_neg, neg_neg]

private lemma auxDFT1D_auxDFT1D (f : ZMod N → ℂ) :
    auxDFT1D (auxDFT1D f) = fun x ↦ (N : ℂ) * f (-x) := by
  ext x
  simp only [auxDFT1D, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : ZMod N,
      ∑ u : ZMod N, f y * fourierChar (-(y * u)) * fourierChar (-(u * x)) =
        f y * ∑ u : ZMod N, fourierChar ((-(y + x)) * u) := fun y ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_assoc, ← fourierChar_add]
    congr 2
    ring
  simp_rw [hinner, sum_fourierChar_mul]
  have heq : ∀ y : ZMod N, (-(y + x) = 0) ↔ y = -x := fun y ↦ by
    constructor
    · intro h
      have h' : y + x = 0 := neg_eq_zero.mp h
      exact eq_neg_of_add_eq_zero_left h'
    · intro h
      rw [h, neg_add_cancel, neg_zero]
  simp_rw [heq]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]

/-- 1D Discrete Fourier Transform on `ZMod N → ℂ`, bundled as a `ℂ`-linear equivalence. -/
noncomputable def dft1D : (ZMod N → ℂ) ≃ₗ[ℂ] (ZMod N → ℂ) where
  toFun := auxDFT1D
  map_add' f₁ f₂ := by
    ext u
    simp only [auxDFT1D, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    ext u
    simp only [auxDFT1D, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]
  invFun F x := (N : ℂ)⁻¹ * auxDFT1D F (-x)
  left_inv f := by
    ext x
    have hN : (N : ℂ) ≠ 0 := NeZero.ne (N : ℂ)
    simp only [auxDFT1D_auxDFT1D, neg_neg, inv_mul_cancel_left₀ hN]
  right_inv F := by
    ext u
    have hN : (N : ℂ) ≠ 0 := NeZero.ne (N : ℂ)
    have hsmul : auxDFT1D (fun x ↦ (N : ℂ)⁻¹ * auxDFT1D F (-x)) u =
        (N : ℂ)⁻¹ * auxDFT1D (fun x ↦ auxDFT1D F (-x)) u := by
      change ∑ x : ZMod N, (N : ℂ)⁻¹ * auxDFT1D F (-x) * fourierChar (-(x * u)) =
        (N : ℂ)⁻¹ * ∑ x : ZMod N, auxDFT1D F (-x) * fourierChar (-(x * u))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsmul, auxDFT1D_neg, auxDFT1D_auxDFT1D]
    dsimp only
    rw [neg_neg, inv_mul_cancel_left₀ hN]

/-- 1D Inverse Discrete Fourier Transform on `ZMod N → ℂ`. -/
noncomputable def idft1D : (ZMod N → ℂ) ≃ₗ[ℂ] (ZMod N → ℂ) :=
  (dft1D (N := N)).symm

/-- Formula for 1D DFT evaluation. -/
theorem dft1D_apply (f : ZMod N → ℂ) (u : ZMod N) :
    dft1D f u = ∑ x : ZMod N, f x * fourierChar (-(x * u)) := by
  rfl

/-- Formula for 1D IDFT evaluation. -/
theorem idft1D_apply (F : ZMod N → ℂ) (x : ZMod N) :
    idft1D F x = (N : ℂ)⁻¹ * ∑ u : ZMod N, F u * fourierChar (u * x) := by
  change (N : ℂ)⁻¹ * auxDFT1D F (-x) = _
  simp only [auxDFT1D, mul_neg, neg_neg]

/-- Relation `idft1D F x = N⁻¹ * dft1D F (-x)`. -/
theorem idft1D_eq_inv_mul_dft1D_neg (F : ZMod N → ℂ) (x : ZMod N) :
    idft1D F x = (N : ℂ)⁻¹ * dft1D F (-x) := by
  rfl

/-- Exact 1D Fourier inversion `idft1D (dft1D f) = f`. -/
@[simp]
theorem idft1D_dft1D (f : ZMod N → ℂ) : idft1D (dft1D f) = f :=
  dft1D.symm_apply_apply f

/-- Exact 1D Fourier inversion `dft1D (idft1D F) = F`. -/
@[simp]
theorem dft1D_idft1D (F : ZMod N → ℂ) : dft1D (idft1D F) = F :=
  dft1D.apply_symm_apply F

/-- 1D Parseval identity: `∑ |dft1D f u|² = N ∑ |f x|²`. -/
theorem sum_norm_sq_dft1D (f : ZMod N → ℂ) :
    ∑ u : ZMod N, ‖dft1D f u‖ ^ 2 = (N : ℝ) * ∑ x : ZMod N, ‖f x‖ ^ 2 := by
  have hC :
      (∑ u : ZMod N, (‖dft1D f u‖ ^ 2 : ℂ)) =
        (N : ℂ) * ∑ x : ZMod N, (‖f x‖ ^ 2 : ℂ) := by
    have hnorm (z : ℂ) : (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp_rw [hnorm, dft1D_apply, map_sum, map_mul, star_fourierChar, neg_neg]
    calc
      ∑ u : ZMod N,
          (∑ x : ZMod N, f x * fourierChar (-(x * u))) *
            ∑ x' : ZMod N, starRingEnd ℂ (f x') * fourierChar (x' * u)
        = ∑ x : ZMod N, ∑ x' : ZMod N,
            (f x * starRingEnd ℂ (f x')) *
              ∑ u : ZMod N, fourierChar ((x' - x) * u) := by
          have hexpand : ∀ u : ZMod N,
              (∑ x : ZMod N, f x * fourierChar (-(x * u))) *
                ∑ x' : ZMod N, starRingEnd ℂ (f x') * fourierChar (x' * u) =
              ∑ x : ZMod N, ∑ x' : ZMod N,
                f x * fourierChar (-(x * u)) *
                  (starRingEnd ℂ (f x') * fourierChar (x' * u)) := fun u ↦ by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
          simp_rw [hexpand]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hchar :
              fourierChar (-(x * u)) * fourierChar (x' * u) =
                fourierChar ((x' - x) * u) := by
            rw [← fourierChar_add]
            congr 1
            ring
          calc
            f x * fourierChar (-(x * u)) * (starRingEnd ℂ (f x') * fourierChar (x' * u))
              = f x * starRingEnd ℂ (f x') *
                  (fourierChar (-(x * u)) * fourierChar (x' * u)) := by ring
            _ = f x * starRingEnd ℂ (f x') * fourierChar ((x' - x) * u) := by rw [hchar]
      _ = ∑ x : ZMod N, f x * starRingEnd ℂ (f x) * (N : ℂ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [sum_fourierChar_mul, sub_eq_zero]
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = (N : ℂ) * ∑ x : ZMod N, f x * starRingEnd ℂ (f x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hR := congr_arg Complex.re hC
  simpa only [map_sum, Complex.ofReal_re, Complex.natCast_re, Complex.mul_re,
    Complex.natCast_im, zero_mul, sub_zero, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_sum, ← Complex.ofReal_mul] using hR

end Fourier1D

section Fourier2DCore

variable {N M : ℕ} [NeZero N] [NeZero M]

/-- The 2D Discrete Fourier Transform on `ZMod N × ZMod M → ℂ`, built separably from `dft1D` as
a `ℂ`-linear equivalence. Matches Equation (1) of `arXiv:2601.20374` (Section 4.1(b)). -/
noncomputable def dft2D : (ZMod N × ZMod M → ℂ) ≃ₗ[ℂ] (ZMod N × ZMod M → ℂ) where
  toFun f q := dft1D (fun x ↦ dft1D (fun y ↦ f (x, y)) q.2) q.1
  map_add' f₁ f₂ := by
    ext ⟨u, v⟩
    have hrow : (fun x ↦ dft1D (fun y ↦ (f₁ + f₂) (x, y)) v) =
        (fun x ↦ dft1D (fun y ↦ f₁ (x, y)) v) + (fun x ↦ dft1D (fun y ↦ f₂ (x, y)) v) := by
      ext x
      exact congr_fun (map_add (dft1D (N := M)) (fun y ↦ f₁ (x, y)) (fun y ↦ f₂ (x, y))) v
    rw [hrow, map_add]
    rfl
  map_smul' c f := by
    ext ⟨u, v⟩
    have hrow : (fun x ↦ dft1D (fun y ↦ (c • f) (x, y)) v) =
        c • (fun x ↦ dft1D (fun y ↦ f (x, y)) v) := by
      ext x
      exact congr_fun (map_smul (dft1D (N := M)) c (fun y ↦ f (x, y))) v
    rw [hrow, map_smul]
    rfl
  invFun F p := idft1D (fun v ↦ idft1D (fun u ↦ F (u, v)) p.1) p.2
  left_inv f := by
    ext ⟨x, y⟩
    have h1 : ∀ v : ZMod M,
        idft1D (fun u ↦ dft1D (fun x' ↦ dft1D (fun y' ↦ f (x', y')) v) u) x =
          dft1D (fun y' ↦ f (x, y')) v := fun v ↦
      congr_fun (idft1D_dft1D (fun x' ↦ dft1D (fun y' ↦ f (x', y')) v)) x
    simp_rw [h1]
    exact congr_fun (idft1D_dft1D (fun y' ↦ f (x, y'))) y
  right_inv F := by
    ext ⟨u, v⟩
    have h1 : ∀ x : ZMod N,
        dft1D (fun y ↦ idft1D (fun v' ↦ idft1D (fun u' ↦ F (u', v')) x) y) v =
          idft1D (fun u' ↦ F (u', v)) x := fun x ↦
      congr_fun (dft1D_idft1D (fun v' ↦ idft1D (fun u' ↦ F (u', v')) x)) v
    simp_rw [h1]
    exact congr_fun (dft1D_idft1D (fun u' ↦ F (u', v))) u

/-- The 2D Inverse Discrete Fourier Transform on `ZMod N × ZMod M → ℂ`.
Matches Equation (2) of `arXiv:2601.20374` (Section 4.1(b)). -/
noncomputable def idft2D : (ZMod N × ZMod M → ℂ) ≃ₗ[ℂ] (ZMod N × ZMod M → ℂ) :=
  (dft2D (N := N) (M := M)).symm

/-- Exact left-inversion of the 2D DFT by the 2D IDFT (Equations (1)–(2)). -/
@[simp]
theorem idft2D_dft2D (f : ZMod N × ZMod M → ℂ) : idft2D (dft2D f) = f :=
  dft2D.symm_apply_apply f

/-- Exact right-inversion of the 2D IDFT by the 2D DFT (Equations (1)–(2)). -/
@[simp]
theorem dft2D_idft2D (F : ZMod N × ZMod M → ℂ) : dft2D (idft2D F) = F :=
  dft2D.apply_symm_apply F

/-- Expansion of `dft2D` as a double sum weighted by `fourierChar`. -/
theorem dft2D_apply (f : ZMod N × ZMod M → ℂ) (u : ZMod N) (v : ZMod M) :
    dft2D f (u, v) =
      ∑ x : ZMod N, ∑ y : ZMod M,
        f (x, y) * (fourierChar (-(x * u)) * fourierChar (-(y * v))) := by
  change dft1D (fun x ↦ dft1D (fun y ↦ f (x, y)) v) u = _
  simp only [dft1D_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Expansion of `idft2D` as a normalized double sum weighted by `fourierChar`. -/
theorem idft2D_apply (F : ZMod N × ZMod M → ℂ) (x : ZMod N) (y : ZMod M) :
    idft2D F (x, y) =
      ((N * M : ℂ))⁻¹ *
        ∑ u : ZMod N, ∑ v : ZMod M,
          F (u, v) * (fourierChar (u * x) * fourierChar (v * y)) := by
  change idft1D (fun v ↦ idft1D (fun u ↦ F (u, v)) x) y = _
  simp only [idft1D_apply, Finset.mul_sum, Finset.sum_mul, mul_inv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  ring

private lemma fourierChar_neg_mul_eq_exp {K : ℕ} [NeZero K] (a b : ZMod K) :
    fourierChar (-(a * b)) =
      Complex.exp (-(Complex.I * 2 * Real.pi * ((b.val : ℂ) * a.val / K))) := by
  have hcast : (-(a * b) : ZMod K) = ((-(a.val * b.val : ℤ) : ℤ) : ZMod K) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [hcast, fourierChar_intCast]
  congr 1
  push_cast
  ring

private lemma fourierChar_mul_eq_exp {K : ℕ} [NeZero K] (a b : ZMod K) :
    fourierChar (a * b) =
      Complex.exp (Complex.I * 2 * Real.pi * ((a.val : ℂ) * b.val / K)) := by
  have hcast : (a * b : ZMod K) = (((a.val * b.val : ℤ) : ℤ) : ZMod K) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [hcast, fourierChar_intCast]
  congr 1
  push_cast
  ring

/-- Literal exponential formula for Equation (1) of `arXiv:2601.20374` (Section 4.1(b)):
`DFT(f)(u, v) = ∑_x ∑_y f(x, y) exp(-i 2π (u x / N + v y / M))`. -/
theorem dft2D_apply_exp (f : ZMod N × ZMod M → ℂ) (u : ZMod N) (v : ZMod M) :
    dft2D f (u, v) =
      ∑ x : ZMod N, ∑ y : ZMod M,
        f (x, y) *
          Complex.exp
            (-(Complex.I * 2 * Real.pi *
              ((u.val : ℂ) * x.val / N + (v.val : ℂ) * y.val / M))) := by
  rw [dft2D_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [fourierChar_neg_mul_eq_exp, fourierChar_neg_mul_eq_exp, ← Complex.exp_add]
  congr 2
  ring

/-- Literal exponential formula for Equation (2) of `arXiv:2601.20374` (Section 4.1(b)):
`IDFT(F)(x, y) = (1 / (N M)) ∑_u ∑_v F(u, v) exp(i 2π (u x / N + v y / M))`. -/
theorem idft2D_apply_exp (F : ZMod N × ZMod M → ℂ) (x : ZMod N) (y : ZMod M) :
    idft2D F (x, y) =
      (1 / ((N : ℂ) * M)) *
        ∑ u : ZMod N, ∑ v : ZMod M,
          F (u, v) *
            Complex.exp
              (Complex.I * 2 * Real.pi *
                ((u.val : ℂ) * x.val / N + (v.val : ℂ) * y.val / M)) := by
  rw [idft2D_apply, one_div]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [fourierChar_mul_eq_exp, fourierChar_mul_eq_exp, ← Complex.exp_add]
  congr 2
  ring

/-- Relation between `idft2D` and point-reflected `dft2D`:
`idft2D F p = (N * M)⁻¹ * dft2D F (-p)`. -/
theorem idft2D_eq_inv_mul_dft2D_neg (F : ZMod N × ZMod M → ℂ) (p : ZMod N × ZMod M) :
    idft2D F p = ((N * M : ℂ))⁻¹ * dft2D F (-p) := by
  rcases p with ⟨x, y⟩
  rw [idft2D_apply, Prod.neg_mk, dft2D_apply]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [mul_neg, neg_neg]

/-- 2D DFT commutes with point reflection `p ↦ -p`. -/
theorem dft2D_comp_neg (f : ZMod N × ZMod M → ℂ) (q : ZMod N × ZMod M) :
    dft2D (fun p ↦ f (-p)) q = dft2D f (-q) := by
  rcases q with ⟨u, v⟩
  rw [dft2D_apply, Prod.neg_mk, dft2D_apply]
  refine (Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun x ↦ ?_).symm
  refine (Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ fun y ↦ ?_).symm
  simp only [Equiv.neg_apply, Prod.neg_mk, neg_mul, mul_neg, neg_neg]

/-- 2D IDFT commutes with point reflection `p ↦ -p`. -/
theorem idft2D_comp_neg (F : ZMod N × ZMod M → ℂ) (p : ZMod N × ZMod M) :
    idft2D (fun q ↦ F (-q)) p = idft2D F (-p) := by
  rw [idft2D_eq_inv_mul_dft2D_neg, dft2D_comp_neg, idft2D_eq_inv_mul_dft2D_neg]

/-- Applying `dft2D` twice reflects coordinates and multiplies by `N * M`. -/
theorem dft2D_dft2D (f : ZMod N × ZMod M → ℂ) (p : ZMod N × ZMod M) :
    dft2D (dft2D f) p = (N * M : ℂ) * f (-p) := by
  have hNM : (N * M : ℂ) ≠ 0 := mul_ne_zero (NeZero.ne (N : ℂ)) (NeZero.ne (M : ℂ))
  have h := idft2D_eq_inv_mul_dft2D_neg (dft2D f) (-p)
  rw [idft2D_dft2D, neg_neg] at h
  have h' := congr_arg ((N * M : ℂ) * ·) h
  simpa only [mul_inv_cancel_left₀ hNM] using h'.symm

/-- Applying `idft2D` twice reflects coordinates and divides by `N * M`. -/
theorem idft2D_idft2D (F : ZMod N × ZMod M → ℂ) (p : ZMod N × ZMod M) :
    idft2D (idft2D F) p = ((N * M : ℂ))⁻¹ * F (-p) := by
  rw [idft2D_eq_inv_mul_dft2D_neg, dft2D_idft2D]

/-- The DC coefficient `dft2D f (0, 0)` equals the sum of all pixel values. -/
theorem dft2D_apply_zero (f : ZMod N × ZMod M → ℂ) :
    dft2D f (0, 0) = ∑ p : ZMod N × ZMod M, f p := by
  rw [dft2D_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [mul_zero, neg_zero, fourierChar_zero, mul_one]

/-- The sum of all spatial pixel values of `idft2D F` equals the DC coefficient `F (0, 0)`. -/
theorem sum_idft2D (F : ZMod N × ZMod M → ℂ) :
    ∑ p : ZMod N × ZMod M, idft2D F p = F (0, 0) := by
  rw [← dft2D_apply_zero, dft2D_idft2D]

/-- 2D Parseval/Plancherel identity: `∑ |DFT(f)|² = N M ∑ |f|²`. -/
theorem sum_norm_sq_dft2D (f : ZMod N × ZMod M → ℂ) :
    ∑ q : ZMod N × ZMod M, ‖dft2D f q‖ ^ 2 =
      (N * M : ℝ) * ∑ p : ZMod N × ZMod M, ‖f p‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hcol : ∀ v : ZMod M,
      ∑ u : ZMod N, ‖dft2D f (u, v)‖ ^ 2 =
        (N : ℝ) * ∑ x : ZMod N, ‖dft1D (fun y ↦ f (x, y)) v‖ ^ 2 := fun v ↦
    sum_norm_sq_dft1D (fun x ↦ dft1D (fun y ↦ f (x, y)) v)
  rw [Finset.sum_comm]
  simp_rw [hcol, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_norm_sq_dft1D, ← Finset.mul_sum]
  ring

/-- 2D Parseval/Plancherel identity for the inverse transform:
`∑ |IDFT(F)|² = (N M)⁻¹ ∑ |F|²`. -/
theorem sum_norm_sq_idft2D (F : ZMod N × ZMod M → ℂ) :
    ∑ p : ZMod N × ZMod M, ‖idft2D F p‖ ^ 2 =
      ((N * M : ℝ))⁻¹ * ∑ q : ZMod N × ZMod M, ‖F q‖ ^ 2 := by
  have hNM : (N * M : ℝ) ≠ 0 := mul_ne_zero (NeZero.ne (N : ℝ)) (NeZero.ne (M : ℝ))
  have h := sum_norm_sq_dft2D (idft2D F)
  rw [dft2D_idft2D] at h
  rw [h, inv_mul_cancel_left₀ hNM]

/-- Conjugation symmetry of 2D DFT for real-valued images: `DFT(f)(-q) = conj(DFT(f)(q))`. -/
theorem dft2D_neg_of_isReal {f : ZMod N × ZMod M → ℂ}
    (hf : ∀ p, starRingEnd ℂ (f p) = f p) (q : ZMod N × ZMod M) :
    dft2D f (-q) = starRingEnd ℂ (dft2D f q) := by
  rcases q with ⟨u, v⟩
  rw [Prod.neg_mk, dft2D_apply, dft2D_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [map_mul, hf, star_fourierChar, mul_neg, neg_neg]

end Fourier2DCore

section LinearEquivariance

/-- Linear action of a `2 × 2` matrix `A` on a coordinate pair `(x, y) : R × R`. -/
def matApply {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (p : R × R) : R × R :=
  (A 0 0 * p.1 + A 0 1 * p.2, A 1 0 * p.1 + A 1 1 * p.2)

/-- First coordinate of `matApply A p`. -/
@[simp]
theorem matApply_fst {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (p : R × R) :
    (matApply A p).1 = A 0 0 * p.1 + A 0 1 * p.2 := by
  rfl

/-- Second coordinate of `matApply A p`. -/
@[simp]
theorem matApply_snd {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (p : R × R) :
    (matApply A p).2 = A 1 0 * p.1 + A 1 1 * p.2 := by
  rfl

/-- `matApply` respects the identity matrix. -/
@[simp]
theorem matApply_one {R : Type*} [CommRing R] (p : R × R) :
    matApply (1 : Matrix (Fin 2) (Fin 2) R) p = p := by
  ext <;> simp [matApply]

/-- `matApply` respects matrix multiplication. -/
theorem matApply_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) (p : R × R) :
    matApply (A * B) p = matApply A (matApply B p) := by
  ext <;> simp [matApply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `matApply` commutes with negation. -/
@[simp]
theorem matApply_neg {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (p : R × R) :
    matApply A (-p) = -(matApply A p) := by
  ext <;> simp [matApply] <;> ring

/-- `matApply` fixes the origin `(0, 0)`. -/
@[simp]
theorem matApply_zero {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    matApply A (0, 0) = (0, 0) := by
  ext <;> simp [matApply]

/-- `matApply` agrees with `Matrix.mulVec` on 2-vectors `![p.1, p.2]`. -/
theorem matApply_eq_mulVec {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (p : R × R) :
    matApply A p = (A.mulVec ![p.1, p.2] 0, A.mulVec ![p.1, p.2] 1) := by
  ext <;> simp [matApply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Adjointness of `matApply` with respect to the standard dot product on `R × R`. -/
theorem matApply_dot {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (p q : R × R) :
    (matApply A p).1 * q.1 + (matApply A p).2 * q.2 =
      p.1 * (matApply Aᵀ q).1 + p.2 * (matApply Aᵀ q).2 := by
  simp only [matApply_fst, matApply_snd, Matrix.transpose_apply]
  ring

/-- **2D Fourier Linear-Automorphism Equivariance**: for any invertible `2 × 2` matrix `A` over
`ZMod b` with inverse `Ainv`, precomposing with `matApply A` in the spatial domain equals
precomposing with `matApply Ainvᵀ` in the frequency domain. -/
theorem dft2D_comp_matApply {b : ℕ} [NeZero b]
    (A Ainv : Matrix (Fin 2) (Fin 2) (ZMod b))
    (hL : Ainv * A = 1) (hR : A * Ainv = 1)
    (f : ZMod b × ZMod b → ℂ) (q : ZMod b × ZMod b) :
    dft2D (fun p ↦ f (matApply A p)) q = dft2D f (matApply Ainvᵀ q) := by
  let e : Equiv.Perm (ZMod b × ZMod b) :=
    { toFun := matApply A
      invFun := matApply Ainv
      left_inv := fun p ↦ by rw [← matApply_mul, hL, matApply_one]
      right_inv := fun p ↦ by rw [← matApply_mul, hR, matApply_one] }
  have hsum : ∀ (g : ZMod b × ZMod b → ℂ) (w : ZMod b × ZMod b),
      dft2D g w =
        ∑ p : ZMod b × ZMod b, g p * fourierChar (-(p.1 * w.1 + p.2 * w.2)) := fun g w ↦ by
    rcases w with ⟨u, v⟩
    rw [dft2D_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← fourierChar_add, ← neg_add]
  rw [hsum, hsum]
  refine Fintype.sum_equiv e _ _ fun p ↦ ?_
  have hinv : matApply Ainv (e p) = p := e.left_inv p
  have hadj := matApply_dot Ainv (e p) q
  rw [hinv] at hadj
  rw [← hadj]
  rfl

/-- **Exact Spatial-Domain Collapse for Linear Frequency Permutations**:
conjugating a linear automorphism `A` of `(ZMod b)²` by the 2D DFT yields the spatial linear
automorphism `Ainvᵀ`:
`idft2D (fun q ↦ dft2D f (matApply A q)) p = f (matApply Ainvᵀ p)`. -/
theorem idft2D_comp_dft2D_matApply {b : ℕ} [NeZero b]
    (A Ainv : Matrix (Fin 2) (Fin 2) (ZMod b))
    (hL : Ainv * A = 1) (hR : A * Ainv = 1)
    (f : ZMod b × ZMod b → ℂ) (p : ZMod b × ZMod b) :
    idft2D (fun q ↦ dft2D f (matApply A q)) p = f (matApply Ainvᵀ p) := by
  have hL' : Aᵀ * Ainvᵀ = 1 := by rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
  have hR' : Ainvᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
  have hdft : (fun q ↦ dft2D f (matApply A q)) = dft2D (fun x ↦ f (matApply Ainvᵀ x)) := by
    ext q
    have h := dft2D_comp_matApply Ainvᵀ Aᵀ hL' hR' f q
    simpa only [Matrix.transpose_transpose] using h.symm
  rw [hdft, idft2D_dft2D]

/-- For a symmetric invertible matrix `A` (such as the Arnold Cat Map), `IDFT ∘ T_A ∘ DFT` equals
exact spatial precomposition by `Ainv`. -/
theorem idft2D_comp_dft2D_matApply_symm {b : ℕ} [NeZero b]
    (A Ainv : Matrix (Fin 2) (Fin 2) (ZMod b))
    (hL : Ainv * A = 1) (hR : A * Ainv = 1) (hsym : Ainvᵀ = Ainv)
    (f : ZMod b × ZMod b → ℂ) (p : ZMod b × ZMod b) :
    idft2D (fun q ↦ dft2D f (matApply A q)) p = f (matApply Ainv p) := by
  rw [idft2D_comp_dft2D_matApply A Ainv hL hR, hsym]

end LinearEquivariance

section FFTBridge

/-- The complex `2 ^ (k + 1)`-th root of unity `exp (-2πi / 2^(k+1))` matching the DFT convention
of Equation (1) (`arXiv:2601.20374`) for radix-2 Cooley–Tukey FFT (`Cslib.Query.fft`). -/
noncomputable def fftRoot (k : ℕ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ)))

/-- Half-power property `(fftRoot k) ^ (2 ^ k) = -1` required by `Cslib.Query.eval_fft`. -/
theorem fftRoot_pow_half (k : ℕ) : (fftRoot k) ^ (2 ^ k) = -1 := by
  rw [fftRoot, ← Complex.exp_nat_mul]
  have h2 : (2 ^ k : ℂ) ≠ 0 := pow_ne_zero k two_ne_zero
  have hexp :
      (2 ^ k : ℕ) * -(2 * Real.pi * Complex.I / (2 ^ (k + 1) : ℂ)) = -(Real.pi * Complex.I) := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [hexp, Complex.exp_neg_pi_mul_I]

private lemma finEquiv_apply_eq_natCast {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n) i = ((i : ℕ) : ZMod n) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    apply ZMod.val_injective
    rw [ZMod.val_cast_of_lt i.isLt]
    rfl

/-- Exact equality between `Cslib.dft (fftRoot k)` and `dft1D` on size `2 ^ (k + 1)`. -/
theorem cslibDft_fftRoot_eq_dft1D (k : ℕ) (f : ZMod (2 ^ (k + 1)) → ℂ)
    (j : Fin (2 ^ (k + 1))) :
    Cslib.dft (fftRoot k) (fun i : Fin (2 ^ (k + 1)) ↦ f (i : ZMod (2 ^ (k + 1)))) j =
      dft1D f (j : ZMod (2 ^ (k + 1))) := by
  rw [Cslib.dft, dft1D_apply]
  refine Fintype.sum_equiv (ZMod.finEquiv (2 ^ (k + 1))).toEquiv _ _ fun i ↦ ?_
  change f (i : ZMod (2 ^ (k + 1))) * (fftRoot k) ^ ((i : ℕ) * (j : ℕ)) =
    f ((ZMod.finEquiv (2 ^ (k + 1))) i) *
      fourierChar (-((ZMod.finEquiv (2 ^ (k + 1))) i * (j : ZMod (2 ^ (k + 1)))))
  rw [finEquiv_apply_eq_natCast i]
  congr 1
  rw [fftRoot, ← Complex.exp_nat_mul, fourierChar_neg_mul_eq_exp]
  have hval_i : ((i : ZMod (2 ^ (k + 1))).val : ℕ) = i.val :=
    ZMod.val_cast_of_lt i.isLt
  have hval_j : ((j : ZMod (2 ^ (k + 1))).val : ℕ) = j.val :=
    ZMod.val_cast_of_lt j.isLt
  rw [hval_i, hval_j]
  congr 1
  push_cast
  ring

/-- **Equation (13) (1D FFT = DFT)** (Section 5(a)): evaluating `Cslib.Query.fft` under the
honest arithmetic oracle computes `dft1D` identically on power-of-two lengths `2 ^ (k + 1)`. -/
theorem eval_fft_eq_dft1D (k : ℕ) (f : ZMod (2 ^ (k + 1)) → ℂ) (j : Fin (2 ^ (k + 1))) :
    (Cslib.Query.fft (k + 1) (fun r ↦ (fftRoot k) ^ r)
        (fun i : Fin (2 ^ (k + 1)) ↦ f (i : ZMod (2 ^ (k + 1))))).eval
        Cslib.Query.ArithQuery.honest j =
      dft1D f (j : ZMod (2 ^ (k + 1))) := by
  rw [Cslib.Query.eval_fft (fun _ _ ↦ rfl) (fftRoot_pow_half k), cslibDft_fftRoot_eq_dft1D]

/-- Evaluating `Cslib.Query.ifft` under the honest arithmetic oracle computes `idft1D`
identically on power-of-two lengths `2 ^ (k + 1)`. -/
theorem eval_ifft_eq_idft1D (k : ℕ) (F : ZMod (2 ^ (k + 1)) → ℂ) (j : Fin (2 ^ (k + 1))) :
    (Cslib.Query.ifft (k + 1) (fun r ↦ (fftRoot k) ^ r) ((2 ^ (k + 1) : ℂ)⁻¹)
        (fun i : Fin (2 ^ (k + 1)) ↦ F (i : ZMod (2 ^ (k + 1))))).eval
        Cslib.Query.ArithQuery.honest j =
      idft1D F (j : ZMod (2 ^ (k + 1))) := by
  rw [Cslib.Query.eval_ifft (fun _ _ ↦ rfl) (fftRoot_pow_half k)]
  dsimp only
  rw [cslibDft_fftRoot_eq_dft1D, idft1D_eq_inv_mul_dft1D_neg]
  have hneg : ((-j : Fin (2 ^ (k + 1))) : ZMod (2 ^ (k + 1))) = -(j : ZMod (2 ^ (k + 1))) := by
    have h0 : ((-j : Fin (2 ^ (k + 1))) + j : Fin (2 ^ (k + 1))) = 0 := neg_add_cancel j
    have h1 := congr_arg (fun a : Fin (2 ^ (k + 1)) ↦ (ZMod.finEquiv (2 ^ (k + 1))) a) h0
    rw [map_add, map_zero, finEquiv_apply_eq_natCast, finEquiv_apply_eq_natCast] at h1
    exact eq_neg_of_add_eq_zero_left h1
  rw [hneg]
  norm_cast

/-- Separable row-column 2D FFT evaluation on a `2 ^ (k₁ + 1) × 2 ^ (k₂ + 1)` grid, built from
two passes of `Cslib.Query.fft` (Section 5(a), Equation (13)). -/
noncomputable def fft2DEval (k₁ k₂ : ℕ)
    (f : ZMod (2 ^ (k₁ + 1)) × ZMod (2 ^ (k₂ + 1)) → ℂ)
    (u : Fin (2 ^ (k₁ + 1))) (v : Fin (2 ^ (k₂ + 1))) : ℂ :=
  let rowFFT : Fin (2 ^ (k₁ + 1)) → Fin (2 ^ (k₂ + 1)) → ℂ := fun x ↦
    (Cslib.Query.fft (k₂ + 1) (fun r ↦ (fftRoot k₂) ^ r)
      (fun y : Fin (2 ^ (k₂ + 1)) ↦
        f ((x : ZMod (2 ^ (k₁ + 1))), (y : ZMod (2 ^ (k₂ + 1)))))).eval
      Cslib.Query.ArithQuery.honest
  (Cslib.Query.fft (k₁ + 1) (fun r ↦ (fftRoot k₁) ^ r) (fun x ↦ rowFFT x v)).eval
    Cslib.Query.ArithQuery.honest u

/-- **Equation (13) (2D FFT = 2D DFT)** (Section 5(a)): the separable row-column 2D FFT
computes `dft2D` identically for every power-of-two image size `2 ^ (k₁ + 1) × 2 ^ (k₂ + 1)`. -/
theorem fft2DEval_eq_dft2D (k₁ k₂ : ℕ)
    (f : ZMod (2 ^ (k₁ + 1)) × ZMod (2 ^ (k₂ + 1)) → ℂ)
    (u : Fin (2 ^ (k₁ + 1))) (v : Fin (2 ^ (k₂ + 1))) :
    fft2DEval k₁ k₂ f u v =
      dft2D f ((u : ZMod (2 ^ (k₁ + 1))), (v : ZMod (2 ^ (k₂ + 1)))) := by
  unfold fft2DEval
  have hrow : ∀ x : Fin (2 ^ (k₁ + 1)),
      (Cslib.Query.fft (k₂ + 1) (fun r ↦ (fftRoot k₂) ^ r)
        (fun y : Fin (2 ^ (k₂ + 1)) ↦
          f ((x : ZMod (2 ^ (k₁ + 1))), (y : ZMod (2 ^ (k₂ + 1)))))).eval
        Cslib.Query.ArithQuery.honest v =
      dft1D (fun y ↦ f ((x : ZMod (2 ^ (k₁ + 1))), y)) (v : ZMod (2 ^ (k₂ + 1))) :=
    fun x ↦ eval_fft_eq_dft1D k₂ (fun y ↦ f ((x : ZMod (2 ^ (k₁ + 1))), y)) v
  simp_rw [hrow]
  exact eval_fft_eq_dft1D k₁
    (fun x ↦ dft1D (fun y ↦ f (x, y)) (v : ZMod (2 ^ (k₂ + 1)))) u

/-- Exact `O(N log N)` arithmetic query complexity of the 1D radix-2 FFT of length `2 ^ k`
(Section 5(a), recalling `Cslib.Query.cost_fft`). -/
theorem fft_arith_cost (oracle : {ι : Type} → Cslib.Query.ArithQuery ℂ ι → ι)
    (c_add c_mul k : ℕ) (w : ℕ → ℂ) (a : Fin (2 ^ k) → ℂ) :
    (Cslib.Query.fft k w a).cost oracle (Cslib.Query.ArithQuery.weight c_add c_mul) =
      c_mul * (2 ^ k / 2 * k) + c_add * (2 ^ k * k) :=
  Cslib.Query.cost_fft oracle c_add c_mul k w a

/-- Total arithmetic query cost of a separable 2D `b × b` FFT (`b = 2 ^ (k + 1)`), executing
`2 * b` 1D FFTs, yields `O(b² log b)` operations:
`c_mul * (b² * (k + 1)) + c_add * (2 * b² * (k + 1))`. -/
theorem fft2D_separable_arith_cost (oracle : {ι : Type} → Cslib.Query.ArithQuery ℂ ι → ι)
    (c_add c_mul k : ℕ) (w : ℕ → ℂ) (rows cols : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) → ℂ) :
    (∑ i : Fin (2 ^ (k + 1)),
        (Cslib.Query.fft (k + 1) w (rows i)).cost oracle
          (Cslib.Query.ArithQuery.weight c_add c_mul)) +
      (∑ j : Fin (2 ^ (k + 1)),
        (Cslib.Query.fft (k + 1) w (cols j)).cost oracle
          (Cslib.Query.ArithQuery.weight c_add c_mul)) =
      c_mul * ((2 ^ (k + 1)) ^ 2 * (k + 1)) +
        c_add * (2 * (2 ^ (k + 1)) ^ 2 * (k + 1)) := by
  simp_rw [Cslib.Query.cost_fft, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  have hhalf : 2 ^ (k + 1) / 2 = 2 ^ k := by
    rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
  rw [hhalf, pow_succ]
  ring

end FFTBridge

end Papers.arxiv_2601_20374
