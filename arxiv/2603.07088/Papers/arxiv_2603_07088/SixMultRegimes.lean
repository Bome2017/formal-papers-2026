module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07088.SixMultPolygon
public import Papers.arxiv_2603_07088.SixMultDiameter

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact Telescoping and Squared-Norm Formulas for Regimes 1--3

This module derives the exact complex telescoping and squared Euclidean distance formulas for
pairs of vertices of $X$ and $Y$ in Regimes 1--3 (`lem:2ndregime`, `lem:3rdregime`,
`lem:4thregime`) from Section 4 of `arXiv:2603.07088`, including
the explicit difference $1 - \frac{|B_{k-i}B_{k+j}|^2 |B_{2k-i}B_{2k+j}|^2}{|A_{k-i}A_{k+j}|^2
|A_{2k-i}A_{2k+j}|^2}$ for Regime 1.

## Main declarations

- `Papers.arxiv_2603_07088.norm_sq_add_exp_mul_I`,
  `Papers.arxiv_2603_07088.k_mul_sixMultDelta`: basic complex chord identity and
  $k\delta = \pi/6$
- `Papers.arxiv_2603_07088.norm_sq_sixMultX_k_sub_add`,
  `Papers.arxiv_2603_07088.norm_sq_sixMultX_step2`,
  `Papers.arxiv_2603_07088.norm_sq_sixMultX_opp`: exact squared distances on $X$
- `Papers.arxiv_2603_07088.norm_sq_sixMultY_regime1_a`,
  `Papers.arxiv_2603_07088.norm_sq_sixMultY_regime1_b`,
  `Papers.arxiv_2603_07088.one_sub_regime1_ratio_eq`: exact Regime 1 squared distances and ratio
  deviation
- `Papers.arxiv_2603_07088.norm_sq_sixMultY_regime2_a`,
  `Papers.arxiv_2603_07088.norm_sq_sixMultY_regime2_b`: exact Regime 2 squared distances
- `Papers.arxiv_2603_07088.norm_sq_sixMultY_regime3`: exact Regime 3 squared distance

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Section 4: exact distance identities in `lem:2ndregime`,
    `lem:3rdregime`, and `lem:4thregime`

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### Exact Telescoping and Squared-Norm Formulas for Regimes 1--3 -/

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem norm_sq_add_exp_mul_I (a b α β : ℝ) :
    ‖(a : ℂ) * Complex.exp (Complex.I * α) + (b : ℂ) * Complex.exp (Complex.I * β)‖ ^ 2 =
      a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (α - β) := by
  have hfac : (a : ℂ) * Complex.exp (Complex.I * α) + (b : ℂ) * Complex.exp (Complex.I * β) =
      ((a : ℂ) * Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) + (b : ℂ)) *
        Complex.exp ((β : ℂ) * Complex.I) := by
    rw [add_mul, mul_assoc (a : ℂ), ← Complex.exp_add,
      show ((α - β : ℝ) : ℂ) * Complex.I + (β : ℂ) * Complex.I = Complex.I * (α : ℂ) by
        push_cast; ring,
      show Complex.I * (β : ℂ) = (β : ℂ) * Complex.I by ring]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_sq_eq_re_sq_add_im_sq,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_zero]
  linear_combination a ^ 2 * Real.cos_sq_add_sin_sq (α - β)

private lemma norm_sq_chord_plus_arms (a b θ₀ θ₁ θ₂ : ℝ) :
    ‖(a : ℂ) * Complex.exp (Complex.I * (θ₀ - θ₁)) + (1 / 2 : ℂ) * Complex.exp (Complex.I * θ₀) +
        (b : ℂ) * Complex.exp (Complex.I * (θ₀ + θ₂))‖ ^ 2 =
      (1 / 2 + Real.cos θ₁ * a + Real.cos θ₂ * b) ^ 2 +
        (Real.sin θ₁ * a - Real.sin θ₂ * b) ^ 2 := by
  set w : ℂ := (a : ℂ) * Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) + ((1 / 2 : ℝ) : ℂ) +
    (b : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)
  have hfac : (a : ℂ) * Complex.exp (Complex.I * (θ₀ - θ₁)) +
      (1 / 2 : ℂ) * Complex.exp (Complex.I * θ₀) +
      (b : ℂ) * Complex.exp (Complex.I * (θ₀ + θ₂)) = w * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
    dsimp [w]; rw [add_mul, add_mul, mul_assoc (a : ℂ), mul_assoc (b : ℂ), ← Complex.exp_add,
      ← Complex.exp_add, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num]
    rw [show (((-θ₁ : ℝ) : ℂ) * Complex.I + (θ₀ : ℂ) * Complex.I) = Complex.I * (θ₀ - θ₁) by
        push_cast; ring,
      show (θ₀ : ℂ) * Complex.I = Complex.I * θ₀ by ring,
      show (θ₂ : ℂ) * Complex.I + Complex.I * θ₀ = Complex.I * (θ₀ + θ₂) by ring]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_sq_eq_re_sq_add_im_sq]
  have hre : w.re = 1 / 2 + Real.cos θ₁ * a + Real.cos θ₂ * b := by
    dsimp [w]; simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
  have him : w.im = -(Real.sin θ₁ * a - Real.sin θ₂ * b) := by
    dsimp [w]; simp only [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
  rw [hre, him]; ring

theorem k_mul_sixMultDelta {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * sixMultDelta k = Real.pi / 6 := by linarith [six_mul_cast_mul_sixMultDelta hk]

private lemma norm_sq_sixMultXNat_sub {k a m : ℕ} (hk : 1 ≤ k) :
    ‖sixMultXNat k a - sixMultXNat k (a + m)‖ ^ 2 = Real.sin ((m : ℝ) * sixMultDelta k) ^ 2 := by
  rw [norm_sub_rev, sixMultXNat_sub_eq k a m hk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show Complex.I * ((2 * (a : ℝ) + (m : ℝ) - 1) * (sixMultDelta k : ℂ)) =
      (((2 * (a : ℝ) + (m : ℝ) - 1) * sixMultDelta k : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]

theorem norm_sq_sixMultXNat_k_sub_add {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) :
    ‖sixMultXNat k (k - i) - sixMultXNat k (k + j)‖ ^ 2 =
        Real.sin ((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k) ^ 2 ∧
      ‖sixMultXNat k (2 * k - i) - sixMultXNat k (2 * k + j)‖ ^ 2 =
        Real.sin ((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k) ^ 2 := by
  rw [show k + j = (k - i) + (i + j) by omega, show 2 * k + j = (2 * k - i) + (i + j) by omega,
    norm_sq_sixMultXNat_sub hk, norm_sq_sixMultXNat_sub hk,
    show ((i + j : ℕ) : ℝ) * sixMultDelta k = (i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k
      by push_cast; ring]
  exact ⟨rfl, rfl⟩

theorem norm_sq_sixMultX_k_sub_add {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultX k ⟨k - i, by omega⟩ - sixMultX k ⟨k + j, by omega⟩‖ ^ 2 =
        Real.sin ((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k) ^ 2 ∧
      ‖sixMultX k ⟨2 * k - i, by omega⟩ - sixMultX k ⟨2 * k + j, by omega⟩‖ ^ 2 =
        Real.sin ((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k) ^ 2 :=
  by simp only [sixMultX_def]; exact norm_sq_sixMultXNat_k_sub_add hk hi

theorem norm_sq_sixMultXNat_step2 {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) :
    ‖sixMultXNat k (k - i) - sixMultXNat k (2 * k + j)‖ ^ 2 =
        Real.sin (Real.pi / 6 + (i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k) ^ 2 ∧
      ‖sixMultXNat k (2 * k - i) - sixMultXNat k (3 * k + j)‖ ^ 2 =
        Real.sin (Real.pi / 6 + (i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k) ^ 2 := by
  rw [show 2 * k + j = (k - i) + (k + i + j) by omega,
    show 3 * k + j = (2 * k - i) + (k + i + j) by omega,
    norm_sq_sixMultXNat_sub hk, norm_sq_sixMultXNat_sub hk]
  have hkδ := k_mul_sixMultDelta hk
  rw [show ((k + i + j : ℕ) : ℝ) * sixMultDelta k =
      Real.pi / 6 + (i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k by push_cast; linarith]
  exact ⟨rfl, rfl⟩

theorem norm_sq_sixMultX_step2 {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultX k ⟨k - i, by omega⟩ - sixMultX k ⟨2 * k + j, by omega⟩‖ ^ 2 =
        Real.sin (Real.pi / 6 + (i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k) ^ 2 ∧
      ‖sixMultX k ⟨2 * k - i, by omega⟩ - sixMultX k ⟨3 * k + j, by omega⟩‖ ^ 2 =
        Real.sin (Real.pi / 6 + (i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k) ^ 2 :=
  by simp only [sixMultX_def]; exact norm_sq_sixMultXNat_step2 hk hi

theorem norm_sq_sixMultXNat_opp {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultXNat k (k - i) - sixMultXNat k (4 * k - j)‖ ^ 2 =
      Real.cos ((i : ℝ) * sixMultDelta k - (j : ℝ) * sixMultDelta k) ^ 2 := by
  have hkδ := k_mul_sixMultDelta hk
  rw [show 4 * k - j = (k - i) + (3 * k + i - j) by omega, norm_sq_sixMultXNat_sub hk,
    show ((3 * k + i - j : ℕ) : ℝ) * sixMultDelta k =
      Real.pi / 2 + ((i : ℝ) * sixMultDelta k - (j : ℝ) * sixMultDelta k) by
      rw [Nat.cast_sub (by omega : j ≤ 3 * k + i)]; push_cast; linarith,
    Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring_nf

theorem norm_sq_sixMultX_opp {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultX k ⟨k - i, by omega⟩ - sixMultX k ⟨4 * k - j, by omega⟩‖ ^ 2 =
      Real.cos ((i : ℝ) * sixMultDelta k - (j : ℝ) * sixMultDelta k) ^ 2 :=
  by simp only [sixMultX_def]; exact norm_sq_sixMultXNat_opp hk hi hj

private lemma sixMultYNat_junction_sub {k b i : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) (hi : i ≤ k) :
    sixMultYNat k (b * k) - sixMultYNat k (b * k - i) =
      (Real.sin ((i : ℝ) * sixMultDelta k) : ℂ) * Complex.exp (Complex.I *
        (((b : ℝ) * Real.pi / 3 - (i : ℝ) * sixMultDelta k -
          (if (b - 1) % 2 = 0 then (1 : ℝ) else 2) * sixMultDelta k : ℝ) : ℂ)) := by
  have ha : (b - 1) * k ≤ b * k - i := by rw [Nat.sub_mul, one_mul]; omega
  have hm : b * k - i + i ≤ (b - 1 + 1) * k := by
    rw [Nat.sub_add_cancel hb, Nat.sub_add_cancel (by nlinarith : i ≤ b * k)]
  have h := sixMultYNat_sub_block_eq hk ha hm
  rw [Nat.sub_add_cancel (by nlinarith : i ≤ b * k)] at h; rw [h]; congr 2
  have hkc : (k : ℂ) * sixMultDelta k = Real.pi / 6 := by exact_mod_cast k_mul_sixMultDelta hk
  have hcast : ((b * k - i : ℕ) : ℂ) = (b : ℂ) * (k : ℂ) - (i : ℂ) := by
    rw [Nat.cast_sub (by nlinarith : i ≤ b * k), Nat.cast_mul]
  split_ifs <;> push_cast <;> rw [hcast] <;> linear_combination 2 * (b : ℂ) * Complex.I * hkc

private lemma sixMultYNat_junction_add {k b j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) :
    sixMultYNat k (b * k + j) - sixMultYNat k (b * k) =
      (Real.sin ((j : ℝ) * sixMultDelta k) : ℂ) * Complex.exp (Complex.I *
        (((b : ℝ) * Real.pi / 3 + (j : ℝ) * sixMultDelta k -
          (if b % 2 = 0 then (1 : ℝ) else 2) * sixMultDelta k : ℝ) : ℂ)) := by
  rw [sixMultYNat_sub_block_eq hk (b := b) (a := b * k) (m := j) (le_refl _) (by nlinarith)]
  congr 2; have hkc : (k : ℂ) * sixMultDelta k = Real.pi / 6 := by
    exact_mod_cast k_mul_sixMultDelta hk
  split_ifs <;> push_cast <;> linear_combination 2 * (b : ℂ) * Complex.I * hkc

private lemma norm_sq_sixMultYNat_regime1_aux {k b i j : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b)
    (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultYNat k (b * k - i) - sixMultYNat k (b * k + j)‖ ^ 2 =
      Real.sin ((i : ℝ) * sixMultDelta k) ^ 2 + Real.sin ((j : ℝ) * sixMultDelta k) ^ 2 +
        2 * Real.sin ((i : ℝ) * sixMultDelta k) * Real.sin ((j : ℝ) * sixMultDelta k) *
          Real.cos ((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k +
            ((if (b - 1) % 2 = 0 then (1 : ℝ) else 2) -
              (if b % 2 = 0 then (1 : ℝ) else 2)) * sixMultDelta k) := by
  have h1 := sixMultYNat_junction_sub hk (b := b) hb hi
  have h2 := sixMultYNat_junction_add hk (b := b) hj
  have hsplit : sixMultYNat k (b * k - i) - sixMultYNat k (b * k + j) =
      -((sixMultYNat k (b * k) - sixMultYNat k (b * k - i)) +
        (sixMultYNat k (b * k + j) - sixMultYNat k (b * k))) := by ring
  rw [hsplit, norm_neg, h1, h2, norm_sq_add_exp_mul_I,
    show ((b : ℝ) * Real.pi / 3 - (i : ℝ) * sixMultDelta k -
          (if (b - 1) % 2 = 0 then (1 : ℝ) else 2) * sixMultDelta k) -
        ((b : ℝ) * Real.pi / 3 + (j : ℝ) * sixMultDelta k -
          (if b % 2 = 0 then (1 : ℝ) else 2) * sixMultDelta k) =
        -((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k +
          ((if (b - 1) % 2 = 0 then (1 : ℝ) else 2) -
            (if b % 2 = 0 then (1 : ℝ) else 2)) * sixMultDelta k) by ring, Real.cos_neg]

theorem norm_sq_sixMultYNat_regime1_a {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultYNat k (k - i) - sixMultYNat k (k + j)‖ ^ 2 =
      Real.sin ((i : ℝ) * sixMultDelta k) ^ 2 + Real.sin ((j : ℝ) * sixMultDelta k) ^ 2 +
        2 * Real.sin ((i : ℝ) * sixMultDelta k) * Real.sin ((j : ℝ) * sixMultDelta k) *
          Real.cos ((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k - sixMultDelta k) := by
  have h := norm_sq_sixMultYNat_regime1_aux hk (b := 1) (le_refl 1) hi hj
  simp only [one_mul, Nat.sub_self, Nat.zero_mod, ↓reduceIte, show (1 : ℕ) % 2 ≠ 0 by decide] at h
  rw [h]; congr 3; ring

theorem norm_sq_sixMultY_regime1_a {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultY k ⟨k - i, by omega⟩ - sixMultY k ⟨k + j, by omega⟩‖ ^ 2 =
      Real.sin ((i : ℝ) * sixMultDelta k) ^ 2 + Real.sin ((j : ℝ) * sixMultDelta k) ^ 2 +
        2 * Real.sin ((i : ℝ) * sixMultDelta k) * Real.sin ((j : ℝ) * sixMultDelta k) *
          Real.cos ((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k - sixMultDelta k) :=
  by simp only [sixMultY_def]; exact norm_sq_sixMultYNat_regime1_a hk hi hj

theorem norm_sq_sixMultYNat_regime1_b {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultYNat k (2 * k - i) - sixMultYNat k (2 * k + j)‖ ^ 2 =
      Real.sin ((i : ℝ) * sixMultDelta k) ^ 2 + Real.sin ((j : ℝ) * sixMultDelta k) ^ 2 +
        2 * Real.sin ((i : ℝ) * sixMultDelta k) * Real.sin ((j : ℝ) * sixMultDelta k) *
          Real.cos ((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k + sixMultDelta k) := by
  have h := norm_sq_sixMultYNat_regime1_aux hk (b := 2) (by omega) hi hj
  simp only [show (2 - 1) % 2 ≠ 0 by decide, ↓reduceIte, show (2 : ℕ) % 2 = 0 by decide] at h
  rw [h]; congr 3; ring

theorem norm_sq_sixMultY_regime1_b {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultY k ⟨2 * k - i, by omega⟩ - sixMultY k ⟨2 * k + j, by omega⟩‖ ^ 2 =
      Real.sin ((i : ℝ) * sixMultDelta k) ^ 2 + Real.sin ((j : ℝ) * sixMultDelta k) ^ 2 +
        2 * Real.sin ((i : ℝ) * sixMultDelta k) * Real.sin ((j : ℝ) * sixMultDelta k) *
          Real.cos ((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k + sixMultDelta k) :=
  by simp only [sixMultY_def]; exact norm_sq_sixMultYNat_regime1_b hk hi hj

theorem one_sub_regime1_ratio_eq {k i j : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    1 - (‖sixMultY k ⟨k - i, by omega⟩ - sixMultY k ⟨k + j, by omega⟩‖ ^ 2 *
          ‖sixMultY k ⟨2 * k - i, by omega⟩ - sixMultY k ⟨2 * k + j, by omega⟩‖ ^ 2) /
        (‖sixMultX k ⟨k - i, by omega⟩ - sixMultX k ⟨k + j, by omega⟩‖ ^ 2 *
          ‖sixMultX k ⟨2 * k - i, by omega⟩ - sixMultX k ⟨2 * k + j, by omega⟩‖ ^ 2) =
      (4 * (Real.sin ((i : ℝ) * sixMultDelta k) ^ 2 + Real.sin ((j : ℝ) * sixMultDelta k) ^ 2) *
          Real.sin ((i : ℝ) * sixMultDelta k) * Real.sin ((j : ℝ) * sixMultDelta k) *
          Real.cos ((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k) *
          (1 - Real.cos (sixMultDelta k)) +
        2 * Real.sin ((i : ℝ) * sixMultDelta k) ^ 2 * Real.sin ((j : ℝ) * sixMultDelta k) ^ 2 *
          (1 - Real.cos (2 * sixMultDelta k))) /
        Real.sin ((i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k) ^ 4 := by
  set δ := sixMultDelta k; set x := (i : ℝ) * δ; set y := (j : ℝ) * δ
  have hδ := sixMultDelta_pos hk; have hkδ := k_mul_sixMultDelta hk
  have hsin_pos : 0 < Real.sin (x + y) := Real.sin_pos_of_pos_of_lt_pi
    (by have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        nlinarith)
    (by have : (i : ℝ) ≤ k := by exact_mod_cast hik
        have : (j : ℝ) ≤ k := by exact_mod_cast hjk
        nlinarith [Real.pi_pos])
  rw [norm_sq_sixMultY_regime1_a hk hik hjk, norm_sq_sixMultY_regime1_b hk hik hjk,
    (norm_sq_sixMultX_k_sub_add hk hik hjk).1, (norm_sq_sixMultX_k_sub_add hk hik hjk).2]
  change 1 - _ / (Real.sin (x + y) ^ 2 * Real.sin (x + y) ^ 2) = _
  rw [show Real.sin (x + y) ^ 2 * Real.sin (x + y) ^ 2 = Real.sin (x + y) ^ 4 by ring,
    one_sub_div (pow_ne_zero 4 hsin_pos.ne')]
  congr 1
  have hsin2 : Real.sin (x + y) ^ 2 = Real.sin x ^ 2 + Real.sin y ^ 2 +
      2 * Real.sin x * Real.sin y * Real.cos (x + y) := by
    rw [Real.sin_add, Real.cos_add]; linear_combination (Real.sin x ^ 2) *
      Real.cos_sq_add_sin_sq y + (Real.sin y ^ 2) * Real.cos_sq_add_sin_sq x
  have hcos_sum : Real.cos (x + y - δ) + Real.cos (x + y + δ) =
      2 * Real.cos (x + y) * Real.cos δ := by
    rw [Real.cos_sub (x + y) δ, Real.cos_add (x + y) δ]; ring
  have hcos_prod : Real.cos (x + y - δ) * Real.cos (x + y + δ) =
      Real.cos (x + y) ^ 2 - (1 - Real.cos (2 * δ)) / 2 := by
    rw [Real.cos_sub (x + y) δ, Real.cos_add (x + y) δ, Real.cos_two_mul δ]
    linear_combination (Real.cos δ ^ 2 - 1) * Real.cos_sq_add_sin_sq (x + y) -
      Real.sin (x + y) ^ 2 * Real.cos_sq_add_sin_sq δ
  change Real.sin (x + y) ^ 4 -
      (Real.sin x ^ 2 + Real.sin y ^ 2 + 2 * Real.sin x * Real.sin y * Real.cos (x + y - δ)) *
      (Real.sin x ^ 2 + Real.sin y ^ 2 + 2 * Real.sin x * Real.sin y * Real.cos (x + y + δ)) = _
  rw [show Real.sin (x + y) ^ 4 = (Real.sin x ^ 2 + Real.sin y ^ 2 +
      2 * Real.sin x * Real.sin y * Real.cos (x + y)) ^ 2 by rw [← hsin2]; ring]
  linear_combination -(Real.sin x ^ 2 + Real.sin y ^ 2) * (2 * Real.sin x * Real.sin y) *
    hcos_sum - (2 * Real.sin x * Real.sin y) ^ 2 * hcos_prod

private lemma norm_sq_sixMultYNat_regime2_aux {k b i j : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b)
    (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultYNat k (b * k - i) - sixMultYNat k ((b + 1) * k + j)‖ ^ 2 =
      (1 / 2 + Real.cos (Real.pi / 6 + (i : ℝ) * sixMultDelta k +
            ((if (b - 1) % 2 = 0 then (1 : ℝ) else 2) -
              (if b % 2 = 0 then (1 : ℝ) else 2)) * sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) +
          Real.cos (Real.pi / 6 + (j : ℝ) * sixMultDelta k +
            ((if b % 2 = 0 then (1 : ℝ) else 2) -
              (if (b + 1) % 2 = 0 then (1 : ℝ) else 2)) * sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 +
        (Real.sin (Real.pi / 6 + (i : ℝ) * sixMultDelta k +
            ((if (b - 1) % 2 = 0 then (1 : ℝ) else 2) -
              (if b % 2 = 0 then (1 : ℝ) else 2)) * sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) -
          Real.sin (Real.pi / 6 + (j : ℝ) * sixMultDelta k +
            ((if b % 2 = 0 then (1 : ℝ) else 2) -
              (if (b + 1) % 2 = 0 then (1 : ℝ) else 2)) * sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 := by
  set δ := sixMultDelta k
  set s₀ : ℝ := if (b - 1) % 2 = 0 then 1 else 2
  set s₁ : ℝ := if b % 2 = 0 then 1 else 2
  set s₂ : ℝ := if (b + 1) % 2 = 0 then 1 else 2
  set θ₀ : ℝ := (2 * (b : ℝ) + 1) * Real.pi / 6 - s₁ * δ
  set θ₁ : ℝ := Real.pi / 6 + (i : ℝ) * δ + (s₀ - s₁) * δ
  set θ₂ : ℝ := Real.pi / 6 + (j : ℝ) * δ + (s₁ - s₂) * δ
  have h1 : sixMultYNat k (b * k) - sixMultYNat k (b * k - i) =
      (Real.sin ((i : ℝ) * δ) : ℂ) * Complex.exp (Complex.I * (θ₀ - θ₁)) := by
    rw [sixMultYNat_junction_sub hk hb hi]; congr 2; dsimp [θ₀, θ₁, s₀, s₁]
    split_ifs <;> push_cast <;> ring
  have h2 : sixMultYNat k ((b + 1) * k) - sixMultYNat k (b * k) =
      (1 / 2 : ℂ) * Complex.exp (Complex.I * θ₀) := by
    rw [sixMultYNat_block_chord hk b]; congr 2; dsimp [θ₀, s₁]; split_ifs <;> push_cast <;> ring
  have h3 : sixMultYNat k ((b + 1) * k + j) - sixMultYNat k ((b + 1) * k) =
      (Real.sin ((j : ℝ) * δ) : ℂ) * Complex.exp (Complex.I * (θ₀ + θ₂)) := by
    rw [sixMultYNat_junction_add hk (b := b + 1) hj]
    congr 2; dsimp [θ₀, θ₂, s₁, s₂]; split_ifs <;> push_cast <;> ring
  have hsplit : sixMultYNat k (b * k - i) - sixMultYNat k ((b + 1) * k + j) =
      -((sixMultYNat k (b * k) - sixMultYNat k (b * k - i)) +
        (sixMultYNat k ((b + 1) * k) - sixMultYNat k (b * k)) +
        (sixMultYNat k ((b + 1) * k + j) - sixMultYNat k ((b + 1) * k))) := by ring
  rw [hsplit, norm_neg, h1, h2, h3, norm_sq_chord_plus_arms]

theorem norm_sq_sixMultYNat_regime2_a {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultYNat k (k - i) - sixMultYNat k (2 * k + j)‖ ^ 2 =
      (1 / 2 + Real.cos (Real.pi / 6 + (i : ℝ) * sixMultDelta k - sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) +
          Real.cos (Real.pi / 6 + (j : ℝ) * sixMultDelta k + sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 +
        (Real.sin (Real.pi / 6 + (i : ℝ) * sixMultDelta k - sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) -
          Real.sin (Real.pi / 6 + (j : ℝ) * sixMultDelta k + sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 := by
  have h := norm_sq_sixMultYNat_regime2_aux hk (b := 1) (le_refl 1) hi hj
  simp only [one_mul, show (1 + 1) * k = 2 * k by ring, Nat.sub_self,
    show (1 : ℕ) % 2 ≠ 0 by decide, show (1 + 1) % 2 = 0 by decide, ↓reduceIte] at h
  rw [h, show Real.pi / 6 + (i : ℝ) * sixMultDelta k + ((1 : ℝ) - 2) * sixMultDelta k =
      Real.pi / 6 + (i : ℝ) * sixMultDelta k - sixMultDelta k by ring,
    show Real.pi / 6 + (j : ℝ) * sixMultDelta k + ((2 : ℝ) - 1) * sixMultDelta k =
      Real.pi / 6 + (j : ℝ) * sixMultDelta k + sixMultDelta k by ring]

theorem norm_sq_sixMultY_regime2_a {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultY k ⟨k - i, by omega⟩ - sixMultY k ⟨2 * k + j, by omega⟩‖ ^ 2 =
      (1 / 2 + Real.cos (Real.pi / 6 + (i : ℝ) * sixMultDelta k - sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) +
          Real.cos (Real.pi / 6 + (j : ℝ) * sixMultDelta k + sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 +
        (Real.sin (Real.pi / 6 + (i : ℝ) * sixMultDelta k - sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) -
          Real.sin (Real.pi / 6 + (j : ℝ) * sixMultDelta k + sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 :=
  by simp only [sixMultY_def]; exact norm_sq_sixMultYNat_regime2_a hk hi hj

theorem norm_sq_sixMultYNat_regime2_b {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultYNat k (2 * k - i) - sixMultYNat k (3 * k + j)‖ ^ 2 =
      (1 / 2 + Real.cos (Real.pi / 6 + (i : ℝ) * sixMultDelta k + sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) +
          Real.cos (Real.pi / 6 + (j : ℝ) * sixMultDelta k - sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 +
        (Real.sin (Real.pi / 6 + (i : ℝ) * sixMultDelta k + sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) -
          Real.sin (Real.pi / 6 + (j : ℝ) * sixMultDelta k - sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 := by
  have h := norm_sq_sixMultYNat_regime2_aux hk (b := 2) (by omega) hi hj
  simp only [show (2 + 1) * k = 3 * k by ring, show (2 - 1) % 2 ≠ 0 by decide,
    show (2 : ℕ) % 2 = 0 by decide, ↓reduceIte] at h
  rw [h, show Real.pi / 6 + (i : ℝ) * sixMultDelta k + ((2 : ℝ) - 1) * sixMultDelta k =
      Real.pi / 6 + (i : ℝ) * sixMultDelta k + sixMultDelta k by ring,
    show Real.pi / 6 + (j : ℝ) * sixMultDelta k + ((1 : ℝ) - 2) * sixMultDelta k =
      Real.pi / 6 + (j : ℝ) * sixMultDelta k - sixMultDelta k by ring]

theorem norm_sq_sixMultY_regime2_b {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultY k ⟨2 * k - i, by omega⟩ - sixMultY k ⟨3 * k + j, by omega⟩‖ ^ 2 =
      (1 / 2 + Real.cos (Real.pi / 6 + (i : ℝ) * sixMultDelta k + sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) +
          Real.cos (Real.pi / 6 + (j : ℝ) * sixMultDelta k - sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 +
        (Real.sin (Real.pi / 6 + (i : ℝ) * sixMultDelta k + sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) -
          Real.sin (Real.pi / 6 + (j : ℝ) * sixMultDelta k - sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 :=
  by simp only [sixMultY_def]; exact norm_sq_sixMultYNat_regime2_b hk hi hj

private lemma sin_mul_neg_I_exp (u v : ℝ) :
    (Real.sin u : ℂ) * (-Complex.I * Complex.exp (Complex.I * (v : ℂ))) =
      (Complex.exp (Complex.I * ((-u + v : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((u + v : ℝ) : ℂ))) / 2 := by
  rw [ofReal_sin_eq]; have hinv : (-Complex.I) / (2 * Complex.I) = -(1 / 2 : ℂ) := by field_simp
  rw [show (Complex.exp (Complex.I * u) - Complex.exp (-Complex.I * u)) / (2 * Complex.I) *
      (-Complex.I * Complex.exp (Complex.I * v)) = ((-Complex.I) / (2 * Complex.I)) *
      ((Complex.exp (Complex.I * u) - Complex.exp (-Complex.I * u)) *
        Complex.exp (Complex.I * v)) by ring,
    hinv, sub_mul, ← Complex.exp_add, ← Complex.exp_add,
    show Complex.I * (u : ℂ) + Complex.I * v = Complex.I * ((u + v : ℝ) : ℂ) by push_cast; ring,
    show -Complex.I * (u : ℂ) + Complex.I * v = Complex.I * ((-u + v : ℝ) : ℂ) by
      push_cast; ring]; ring

theorem norm_sq_sixMultYNat_regime3 {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultYNat k (k - i) - sixMultYNat k (4 * k - j)‖ ^ 2 =
      Real.cos ((i : ℝ) * sixMultDelta k - (j : ℝ) * sixMultDelta k - sixMultDelta k / 2) ^ 2 := by
  set δ := sixMultDelta k; set x := (i : ℝ) * δ; set y := (j : ℝ) * δ
  set θ₀ := 5 * Real.pi / 6 - 3 * δ / 2; set eθ := Complex.exp (Complex.I * θ₀)
  have h1 : sixMultYNat k k - sixMultYNat k (k - i) = eθ *
      ((Complex.exp (Complex.I * ((-2 * x + δ / 2 : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ))) / 2) := by
    have h := sixMultYNat_junction_sub hk (b := 1) (by omega) hi
    simp only [one_mul, Nat.sub_self, ↓reduceIte, Nat.cast_one] at h
    rw [h, show Complex.exp (Complex.I * ((Real.pi / 3 - (i : ℝ) * δ - δ : ℝ) : ℂ)) =
        eθ * (-Complex.I * Complex.exp (Complex.I * ((-x + δ / 2 : ℝ) : ℂ))) by
      rw [← exp_neg_I_pi_div_two, mul_left_comm eθ, ← Complex.exp_add, ← Complex.exp_add]
      exact congrArg Complex.exp (by dsimp [θ₀, x]; push_cast; ring),
      ← mul_assoc, mul_comm (Real.sin _ : ℂ) eθ, mul_assoc, show (i : ℝ) * δ = x from rfl,
      sin_mul_neg_I_exp, show -x + (-x + δ / 2) = -2 * x + δ / 2 by ring,
      show x + (-x + δ / 2) = δ / 2 by ring]
  have h2 : sixMultYNat k (4 * k) - sixMultYNat k k = eθ *
      ((Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((-(δ / 2) : ℝ) : ℂ))) / 2) := by
    rw [sixMultYNat_four_k_sub_k hk, Complex.ofReal_cos, Complex.cos, mul_comm]
    have ha : Complex.exp (Complex.I * (5 * Real.pi / 6 - 3 * (δ : ℂ) / 2)) = eθ :=
      congrArg Complex.exp (by dsimp [θ₀]; push_cast; ring)
    have hb : Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) :=
      congrArg Complex.exp (by push_cast; ring)
    have hc : Complex.exp (-((δ / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((-(δ / 2) : ℝ) : ℂ)) :=
      congrArg Complex.exp (by push_cast; ring)
    rw [ha, hb, hc]
  have h3 : -(sixMultYNat k (4 * k) - sixMultYNat k (4 * k - j)) = eθ *
      ((Complex.exp (Complex.I * ((-2 * y - δ / 2 : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((-(δ / 2) : ℝ) : ℂ))) / 2) := by
    have h := sixMultYNat_junction_sub hk (b := 4) (by omega) hj
    simp only [show (4 - 1) % 2 ≠ 0 by decide, ↓reduceIte, Nat.cast_ofNat] at h
    rw [h, ← mul_neg,
      show -Complex.exp (Complex.I * ((4 * Real.pi / 3 - (j : ℝ) * δ - 2 * δ : ℝ) : ℂ)) =
        eθ * (-Complex.I * Complex.exp (Complex.I * ((-y - δ / 2 : ℝ) : ℂ))) by
      rw [← exp_neg_I_pi_div_two, mul_left_comm eθ, ← neg_one_mul (Complex.exp _),
        show (-1 : ℂ) = Complex.exp (-(Real.pi * Complex.I)) by
          rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      exact congrArg Complex.exp (by dsimp [θ₀, y]; push_cast; ring),
      ← mul_assoc, mul_comm (Real.sin _ : ℂ) eθ, mul_assoc, show (j : ℝ) * δ = y from rfl,
      sin_mul_neg_I_exp, show -y + (-y - δ / 2) = -2 * y - δ / 2 by ring,
      show y + (-y - δ / 2) = -(δ / 2) by ring]
  have hcos_rhs : Complex.exp (Complex.I * ((-(x + y) : ℝ) : ℂ)) * (Real.cos (x - y - δ / 2) : ℂ) =
      (Complex.exp (Complex.I * ((-2 * x + δ / 2 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((-2 * y - δ / 2 : ℝ) : ℂ))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos,
      show ((x - y - δ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((x - y - δ / 2 : ℝ) : ℂ) by
        push_cast; ring,
      show -((x - y - δ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((-(x - y - δ / 2) : ℝ) : ℂ) by
        push_cast; ring,
      mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add, add_comm]
    congr 1; congr 1 <;> exact congrArg Complex.exp (by push_cast; ring)
  rw [show sixMultYNat k (k - i) - sixMultYNat k (4 * k - j) =
      -((sixMultYNat k k - sixMultYNat k (k - i)) + (sixMultYNat k (4 * k) - sixMultYNat k k) +
        (-(sixMultYNat k (4 * k) - sixMultYNat k (4 * k - j)))) by ring,
    h1, h2, h3, show ∀ a b c d e : ℂ,
      a * ((b - c) / 2) + a * ((c + d) / 2) + a * ((e - d) / 2) = a * ((b + e) / 2) from
      fun _ _ _ _ _ ↦ by ring, ← hcos_rhs, norm_neg, norm_mul, norm_mul]
  dsimp [eθ]
  rw [show Complex.I * (θ₀ : ℂ) = (θ₀ : ℂ) * Complex.I by ring,
    show Complex.I * ((-(x + y) : ℝ) : ℂ) = ((-(x + y) : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem norm_sq_sixMultY_regime3 {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    ‖sixMultY k ⟨k - i, by omega⟩ - sixMultY k ⟨4 * k - j, by omega⟩‖ ^ 2 =
      Real.cos ((i : ℝ) * sixMultDelta k - (j : ℝ) * sixMultDelta k - sixMultDelta k / 2) ^ 2 :=
  by simp only [sixMultY_def]; exact norm_sq_sixMultYNat_regime3 hk hi hj

end Papers.arxiv_2603_07088
