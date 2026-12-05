module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Lewko, "A Fourier-Free
   Density-Increment Proof of Roth's Theorem", arXiv:2605.19310,
   https://arxiv.org/abs/2605.19310v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Papers.arxiv_2605_19310.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

/-!
# Fourier Remarks on Autocorrelation and Energy (arXiv:2605.19310)

This module formalizes the Fourier-analytic identities of the final remarks section, relating the
canonical discrete Fourier transform `ZMod.dft` on `ZMod m` and the Gowers `U^2`-norm
`AddCommGroup.gowersNorm 2` to the autocorrelation `corrFn`, the correlation energy `corrEnergy`,
and the dilated correlation inner products appearing in `sum_corrFn_mul_nonneg`. It is kept isolated
from the Fourier-free proof.

## Main declarations

* `dft_corrFn`: discrete Fourier transform of the autocorrelation
  `ZMod.dft (fun t ↦ (corrFn g t : ℂ)) ξ = ‖ZMod.dft (fun x ↦ (g x : ℂ)) ξ‖ ^ 2`.
* `corrEnergy_eq_sum_dft_norm_pow_four`: Parseval identity
  `corrEnergy g = (1 / m) * ∑ ξ, ‖ZMod.dft (fun x ↦ (g x : ℂ)) ξ‖ ^ 4`.
* `corrEnergy_eq_card_pow_three_mul_gowersNorm_two_pow_four`: `U^2`-norm identity
  `corrEnergy g = m ^ 3 * AddCommGroup.gowersNorm 2 (fun x ↦ (g x : ℂ)) ^ 4`.
* `sum_corrFn_mul_eq_dft`: Fourier formula `eq:fourier-positivity` for
  `∑ d, corrFn g (h * d) * corrFn g (k * d)`.

## Source correspondence

* Section 8 (`eq:fourier-positivity`, `main_3.tex:519-543`) of `arXiv:2605.19310`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_19310

open Finset
open scoped BigOperators InnerProductSpace

section FourierRemarks

private theorem starRingEnd_stdAddChar {m : ℕ} [NeZero m] (a : ZMod m) :
    starRingEnd ℂ (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, Circle.coe_inv, ← ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv]

private theorem dft_real_neg {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (ξ : ZMod m) :
    ZMod.dft (fun x ↦ (g x : ℂ)) (-ξ) = starRingEnd ℂ (ZMod.dft (fun x ↦ (g x : ℂ)) ξ) := by
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal, mul_neg]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [starRingEnd_stdAddChar, neg_neg]

/-- The discrete Fourier transform of the autocorrelation `corrFn g` equals
`‖ZMod.dft (fun x ↦ (g x : ℂ)) ξ‖ ^ 2`. -/
theorem dft_corrFn {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (ξ : ZMod m) :
    ZMod.dft (fun t ↦ (corrFn g t : ℂ)) ξ =
      ((‖ZMod.dft (fun x ↦ (g x : ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [ZMod.dft_apply]
  have h_expand :
      ∑ t : ZMod m, ZMod.stdAddChar (-(t * ξ)) • (corrFn g t : ℂ) =
        ∑ x : ZMod m, ((g x : ℂ) * ZMod.stdAddChar (x * ξ)) *
          ∑ y : ZMod m, (g y : ℂ) * ZMod.stdAddChar (-(y * ξ)) := by
    calc ∑ t : ZMod m, ZMod.stdAddChar (-(t * ξ)) • (corrFn g t : ℂ)
        = ∑ t : ZMod m, ∑ x : ZMod m,
            (g x : ℂ) * (g (x + t) : ℂ) * ZMod.stdAddChar (-(t * ξ)) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [smul_eq_mul, corrFn_apply]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x : ZMod m, ∑ t : ZMod m,
            (g x : ℂ) * (g (x + t) : ℂ) * ZMod.stdAddChar (-(t * ξ)) :=
          Finset.sum_comm
      _ = ∑ x : ZMod m, ((g x : ℂ) * ZMod.stdAddChar (x * ξ)) *
            ∑ t : ZMod m, (g (x + t) : ℂ) * ZMod.stdAddChar (-((x + t) * ξ)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have h_arg : -(t * ξ) = x * ξ + (-((x + t) * ξ)) := by ring
          rw [h_arg, AddChar.map_add_eq_mul]
          ring
      _ = ∑ x : ZMod m, ((g x : ℂ) * ZMod.stdAddChar (x * ξ)) *
            ∑ y : ZMod m, (g y : ℂ) * ZMod.stdAddChar (-(y * ξ)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 1
          exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
  rw [h_expand, ← Finset.sum_mul]
  have h_conj :
      ∑ x : ZMod m, (g x : ℂ) * ZMod.stdAddChar (x * ξ) =
        starRingEnd ℂ (ZMod.dft (fun x ↦ (g x : ℂ)) ξ) := by
    rw [← dft_real_neg, ZMod.dft_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_eq_mul, mul_neg, neg_neg, mul_comm]
  have h_dft :
      ∑ y : ZMod m, (g y : ℂ) * ZMod.stdAddChar (-(y * ξ)) =
        ZMod.dft (fun x ↦ (g x : ℂ)) ξ := by
    rw [ZMod.dft_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  rw [h_conj, h_dft, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- Parseval's identity for correlation energy:
`corrEnergy g = (1 / m) * ∑ ξ, ‖ZMod.dft (fun x ↦ (g x : ℂ)) ξ‖ ^ 4`. -/
theorem corrEnergy_eq_sum_dft_norm_pow_four {m : ℕ} [NeZero m] (g : ZMod m → ℝ) :
    corrEnergy g = (1 / (m : ℝ)) * ∑ ξ : ZMod m, ‖ZMod.dft (fun x ↦ (g x : ℂ)) ξ‖ ^ 4 := by
  have h_par := ZMod.sum_norm_dft_sq_eq (fun t : ZMod m ↦ (corrFn g t : ℂ))
  have h_lhs :
      ∑ ξ : ZMod m, ‖ZMod.dft (fun t : ZMod m ↦ (corrFn g t : ℂ)) ξ‖ ^ 2 =
        ∑ ξ : ZMod m, ‖ZMod.dft (fun x : ZMod m ↦ (g x : ℂ)) ξ‖ ^ 4 := by
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [dft_corrFn, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← pow_mul]
  have h_rhs :
      (m : ℝ) * ∑ t : ZMod m, ‖(corrFn g t : ℂ)‖ ^ 2 = (m : ℝ) * corrEnergy g := by
    rw [corrEnergy_apply]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h_lhs, h_rhs] at h_par
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  calc corrEnergy g = (1 / (m : ℝ)) * ((m : ℝ) * corrEnergy g) := by
        rw [← mul_assoc, one_div_mul_cancel hm, one_mul]
    _ = (1 / (m : ℝ)) * ∑ ξ : ZMod m, ‖ZMod.dft (fun x ↦ (g x : ℂ)) ξ‖ ^ 4 := by
        rw [← h_par]

/-- Up to the normalization `(m : ℝ) ^ 3`, `corrEnergy g` equals the fourth power of the Gowers
`U^2`-norm `AddCommGroup.gowersNorm 2 (fun x ↦ (g x : ℂ))`. -/
theorem corrEnergy_eq_card_pow_three_mul_gowersNorm_two_pow_four {m : ℕ} [NeZero m]
    (g : ZMod m → ℝ) :
    corrEnergy g =
      (m : ℝ) ^ 3 * AddCommGroup.gowersNorm 2 (fun x : ZMod m ↦ (g x : ℂ)) ^ 4 := by
  let Φ : ZMod m → ℂ := fun x ↦ (g x : ℂ)
  have hu2 := AddChar.gowersNorm_two_pow_four_eq_sum_charFourierCoeff Φ
  have hsum :
      ∑ χ : AddChar (ZMod m) ℂ, ‖AddChar.charFourierCoeff Φ χ‖ ^ 4 =
        ∑ ξ : ZMod m, (m : ℝ)⁻¹ ^ 4 * ‖ZMod.dft Φ ξ‖ ^ 4 := by
    refine (Fintype.sum_equiv (ZMod.stdAddCharEquiv m).toEquiv
      (fun ξ ↦ (m : ℝ)⁻¹ ^ 4 * ‖ZMod.dft Φ ξ‖ ^ 4)
      (fun χ ↦ ‖AddChar.charFourierCoeff Φ χ‖ ^ 4) fun ξ ↦ ?_).symm
    have hcoeff :
        AddChar.charFourierCoeff Φ (ZMod.stdAddCharEquiv m ξ) =
          ((m : ℂ)⁻¹) * ZMod.dft Φ ξ := by
      rw [AddChar.charFourierCoeff_apply, Finset.expect_univ, ZMod.card, NNRat.smul_def,
        NNRat.cast_inv, NNRat.cast_natCast, ZMod.dft_apply]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ZMod.stdAddCharEquiv_apply, ZMod.stdAddCharHom_apply, starRingEnd_stdAddChar,
        smul_eq_mul]
      ring
    change _ = ‖AddChar.charFourierCoeff Φ (ZMod.stdAddCharEquiv m ξ)‖ ^ 4
    rw [hcoeff, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  rw [hu2, hsum, ← Finset.mul_sum, corrEnergy_eq_sum_dft_norm_pow_four]
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [one_div]
  calc (m : ℝ)⁻¹ * ∑ ξ : ZMod m, ‖ZMod.dft Φ ξ‖ ^ 4
      = ((m : ℝ) ^ 3 * (m : ℝ)⁻¹ ^ 4) * ∑ ξ : ZMod m, ‖ZMod.dft Φ ξ‖ ^ 4 := by
        congr 1
        field_simp [hm]
    _ = (m : ℝ) ^ 3 * ((m : ℝ)⁻¹ ^ 4 * ∑ ξ : ZMod m, ‖ZMod.dft Φ ξ‖ ^ 4) := by ring

/-- Fourier representation of dilated correlation inner products (`eq:fourier-positivity`): for
prime `m` and nonzero `h, k ∈ ZMod m`, with `lam = k * h⁻¹`,
`∑ d, corrFn g (h * d) * corrFn g (k * d)` equals
`(1 / m) * ∑ ξ, ‖ZMod.dft (fun x ↦ (g x : ℂ)) ξ‖ ^ 2 *`
`‖ZMod.dft (fun x ↦ (g x : ℂ)) (-lam⁻¹ * ξ)‖ ^ 2`. -/
theorem sum_corrFn_mul_eq_dft {m : ℕ} [Fact m.Prime] (g : ZMod m → ℝ)
    {h k : ZMod m} (hh : h ≠ 0) (hk : k ≠ 0) :
    let lam : ZMod m := k * h⁻¹
    ∑ d : ZMod m, corrFn g (h * d) * corrFn g (k * d) =
      (1 / (m : ℝ)) *
        ∑ ξ : ZMod m,
          ‖ZMod.dft (fun x ↦ (g x : ℂ)) ξ‖ ^ 2 *
            ‖ZMod.dft (fun x ↦ (g x : ℂ)) (-lam⁻¹ * ξ)‖ ^ 2 := by
  intro lam
  have hlam : lam ≠ 0 := mul_ne_zero hk (inv_ne_zero hh)
  have h_bij : ∑ d : ZMod m, corrFn g (h * d) * corrFn g (k * d) =
      ∑ t : ZMod m, corrFn g t * corrFn g (lam * t) := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ h hh) _ _ fun d ↦ ?_
    simp only [Equiv.mulLeft₀_apply, lam]
    congr 2
    rw [mul_assoc, inv_mul_cancel_left₀ hh]
  let u : (ZMod m)ˣ := Units.mk0 lam hlam
  have h_par := ZMod.sum_inner_dft_eq
    (fun t : ZMod m ↦ (corrFn g t : ℂ))
    (fun t : ZMod m ↦ (corrFn g (u.val * t) : ℂ))
  have h_lhs :
      ∑ ξ : ZMod m,
          ⟪ZMod.dft (fun t : ZMod m ↦ (corrFn g t : ℂ)) ξ,
            ZMod.dft (fun t : ZMod m ↦ (corrFn g (u.val * t) : ℂ)) ξ⟫_ℂ =
        ((∑ ξ : ZMod m,
          ‖ZMod.dft (fun x ↦ (g x : ℂ)) ξ‖ ^ 2 *
            ‖ZMod.dft (fun x ↦ (g x : ℂ)) (-lam⁻¹ * ξ)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [ZMod.dft_comp_unitMul (fun t : ZMod m ↦ (corrFn g t : ℂ)) u ξ,
      dft_corrFn, dft_corrFn, RCLike.inner_apply, Complex.conj_ofReal]
    have hu_inv : u⁻¹.val = lam⁻¹ := Units.val_inv_eq_inv_val u ▸ rfl
    have h_norm :
        ‖ZMod.dft (fun x ↦ (g x : ℂ)) (-lam⁻¹ * ξ)‖ =
          ‖ZMod.dft (fun x ↦ (g x : ℂ)) (lam⁻¹ * ξ)‖ := by
      rw [neg_mul, dft_real_neg, Complex.norm_conj]
    rw [hu_inv, h_norm]
    push_cast
    ring
  have h_rhs :
      (m : ℂ) * ∑ t : ZMod m, ⟪(corrFn g t : ℂ), (corrFn g (u.val * t) : ℂ)⟫_ℂ =
        (((m : ℝ) * ∑ t : ZMod m, corrFn g t * corrFn g (lam * t) : ℝ) : ℂ) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hu_val : u.val = lam := rfl
    rw [RCLike.inner_apply, Complex.conj_ofReal, hu_val]
    ring
  rw [h_lhs, h_rhs, Complex.ofReal_inj] at h_par
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [h_bij]
  calc ∑ t : ZMod m, corrFn g t * corrFn g (lam * t)
      = (1 / (m : ℝ)) * ((m : ℝ) * ∑ t : ZMod m, corrFn g t * corrFn g (lam * t)) := by
        rw [← mul_assoc, one_div_mul_cancel hm, one_mul]
    _ = (1 / (m : ℝ)) *
          ∑ ξ : ZMod m,
            ‖ZMod.dft (fun x ↦ (g x : ℂ)) ξ‖ ^ 2 *
              ‖ZMod.dft (fun x ↦ (g x : ℂ)) (-lam⁻¹ * ξ)‖ ^ 2 := by
        rw [← h_par]

end FourierRemarks

end Papers.arxiv_2605_19310
