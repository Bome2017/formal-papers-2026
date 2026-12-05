/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "Gradient
   estimates and Liouville-type theorems for the semilinear elliptic equation involving the
   nonlinear gradient source", arXiv:2609.13738 (v1), https://arxiv.org/abs/2609.13738. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13738.DifferentialInequalities

import PaperLib.Analysis.StokesOseenExterior.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Orthogonal-Frame Differential Inequality `lem:e1` (`arXiv:2609.13738` v1)

This module formalizes Lemma `lem:e1` (TeX lines 677–687) from Section 2 of Liang–Zhang
(`arXiv:2609.13738` v1, `CC BY 4.0`) for every `γ ≥ 1` (`hγ : 1 ≤ γ`).

Note on the proof at `γ = 1` (TeX lines 748–752): the source proof absorbs `-2 γ ⟪∇w, ∇η⟫` using
`γ (γ - 1) / 4 * w⁻¹ ‖∇w‖² η`, which vanishes at `γ = 1` (see
`ErrataCounterexamples.erratum_lem_e1_gamma_one`). For `γ = 1`, `lem_e1` instead absorbs
`-2 ⟪∇w, ∇η⟫` directly into the off-diagonal Hessian terms `-2 ∑_{j ≥ 2} v_{j1}² η` from
`-2 ‖D²v‖² η` together with the extra `+2 / (N - 1) v_{11}² η` slack already present in the
statement's `v₁₁²` coefficient `2(4 - N)/(N - 1)`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2609_13738

section OrthogonalFrameInequality

private lemma two_mul_le_rpow_half_sq {γ a X : ℝ} (hγ : 0 < γ) :
    2 * a * X ≤ γ ^ (-((1 : ℝ) / 2)) * X ^ 2 + γ ^ ((1 : ℝ) / 2) * a ^ 2 := by
  have h0 : 0 ≤ (γ ^ (-((1 : ℝ) / 4)) * X - γ ^ ((1 : ℝ) / 4) * a) ^ 2 := sq_nonneg _
  have hmul1 : (γ ^ (-((1 : ℝ) / 4))) ^ 2 = γ ^ (-((1 : ℝ) / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le]; congr 1; push_cast; ring
  have hmul2 : (γ ^ ((1 : ℝ) / 4)) ^ 2 = γ ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le]; congr 1; push_cast; ring
  have hmul12 : γ ^ (-((1 : ℝ) / 4)) * γ ^ ((1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add hγ, neg_add_cancel, Real.rpow_zero]
  have hexp : (γ ^ (-((1 : ℝ) / 4)) * X - γ ^ ((1 : ℝ) / 4) * a) ^ 2 =
      (γ ^ (-((1 : ℝ) / 4))) ^ 2 * X ^ 2 -
        2 * a * X * (γ ^ (-((1 : ℝ) / 4)) * γ ^ ((1 : ℝ) / 4)) +
      (γ ^ ((1 : ℝ) / 4)) ^ 2 * a ^ 2 := by ring
  rw [hexp, hmul1, hmul2, hmul12] at h0
  linarith

private lemma young_grad_w_eta {γ w₀ η₀ g₁ g₂ : ℝ} (hγ : 1 < γ) (hw₀ : 0 < w₀)
    (hη₀ : 0 < η₀) (_hg₁ : 0 ≤ g₁) (_hg₂ : 0 ≤ g₂) :
    -γ * (γ - 1) / 2 * w₀⁻¹ * g₁ ^ 2 * η₀ + 2 * γ * g₁ * g₂ ≤
      w₀ ^ 2 * η₀ + (γ / (γ - 1)) ^ 2 * η₀ ^ (-3 : ℝ) * g₂ ^ 4 := by
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have hγ1_pos : 0 < γ - 1 := sub_pos.2 hγ
  have h1 : 2 * γ * g₁ * g₂ ≤
      γ * (γ - 1) / 2 * w₀⁻¹ * g₁ ^ 2 * η₀ + 2 * γ / (γ - 1) * w₀ * η₀⁻¹ * g₂ ^ 2 := by
    let s1 := √(γ * (γ - 1) / 2 * w₀⁻¹ * η₀)
    let s2 := √(2 * γ / (γ - 1) * w₀ * η₀⁻¹)
    have h0 : 0 ≤ (s1 * g₁ - s2 * g₂) ^ 2 := sq_nonneg _
    have hcross : s1 * s2 = γ := by
      dsimp only [s1, s2]
      rw [← Real.sqrt_mul (by positivity)]
      have hid : γ * (γ - 1) / 2 * w₀⁻¹ * η₀ * (2 * γ / (γ - 1) * w₀ * η₀⁻¹) = γ ^ 2 := by
        field_simp [hγ1_pos.ne', hw₀.ne', hη₀.ne']
      rw [hid, Real.sqrt_sq hγ_pos.le]
    have hs1 : s1 ^ 2 = γ * (γ - 1) / 2 * w₀⁻¹ * η₀ := Real.sq_sqrt (by positivity)
    have hs2 : s2 ^ 2 = 2 * γ / (γ - 1) * w₀ * η₀⁻¹ := Real.sq_sqrt (by positivity)
    have hexp : (s1 * g₁ - s2 * g₂) ^ 2 =
        s1 ^ 2 * g₁ ^ 2 - 2 * (s1 * s2) * g₁ * g₂ + s2 ^ 2 * g₂ ^ 2 := by ring
    rw [hexp, hcross, hs1, hs2] at h0
    linarith
  have h2 : 2 * γ / (γ - 1) * w₀ * η₀⁻¹ * g₂ ^ 2 ≤
      w₀ ^ 2 * η₀ + (γ / (γ - 1)) ^ 2 * η₀ ^ (-3 : ℝ) * g₂ ^ 4 := by
    have hη3 : η₀ ^ (-3 : ℝ) = η₀⁻¹ ^ 3 := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hη₀.le,
        Real.rpow_natCast, inv_pow]
    rw [hη3]
    have h0 : 0 ≤ (w₀ * √η₀ - (γ / (γ - 1)) * (√η₀)⁻¹ ^ 3 * g₂ ^ 2) ^ 2 := sq_nonneg _
    have hsq : (√η₀) ^ 2 = η₀ := Real.sq_sqrt hη₀.le
    have hpos_sq : √η₀ ≠ 0 := (Real.sqrt_pos.2 hη₀).ne'
    have hmul : w₀ * √η₀ * ((γ / (γ - 1)) * (√η₀)⁻¹ ^ 3 * g₂ ^ 2) =
        γ / (γ - 1) * w₀ * η₀⁻¹ * g₂ ^ 2 := by
      calc w₀ * √η₀ * ((γ / (γ - 1)) * (√η₀)⁻¹ ^ 3 * g₂ ^ 2)
          = γ / (γ - 1) * w₀ * ((√η₀) ^ 2)⁻¹ * g₂ ^ 2 := by
            field_simp [hpos_sq, hγ1_pos.ne']
        _ = _ := by rw [hsq]
    have hinv6 : ((√η₀)⁻¹ ^ 3) ^ 2 = η₀⁻¹ ^ 3 := by
      rw [← pow_mul, mul_comm 3 2, pow_mul, inv_pow, hsq]
    have hexp : (w₀ * √η₀ - (γ / (γ - 1)) * (√η₀)⁻¹ ^ 3 * g₂ ^ 2) ^ 2 =
        w₀ ^ 2 * (√η₀) ^ 2 - 2 * (w₀ * √η₀ * ((γ / (γ - 1)) * (√η₀)⁻¹ ^ 3 * g₂ ^ 2)) +
          (γ / (γ - 1)) ^ 2 * ((√η₀)⁻¹ ^ 3) ^ 2 * g₂ ^ 4 := by ring
    rw [hexp, hsq, hmul, hinv6] at h0
    have hrew : 2 * γ / (γ - 1) * w₀ * η₀⁻¹ * g₂ ^ 2 =
        2 * (γ / (γ - 1) * w₀ * η₀⁻¹ * g₂ ^ 2) := by ring
    linarith
  linarith

private lemma young_q_grad_eta {N : ℕ} (hN : 2 ≤ N) {M q γ f' w₀ η₀ g₂ : ℝ}
    (_hM : 0 ≤ M) (hγ : 0 < γ) (_hf' : f' ≠ 0) (hw₀ : 0 < w₀) (hη₀ : 0 < η₀) :
    w₀ * (|q| * M * |f'| ^ (q - 1) * w₀ ^ ((q - 1) / 2)) * g₂ ≤
      γ / ((N : ℝ) - 1) * M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q * η₀ +
      w₀ ^ 2 * η₀ +
      (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2 * η₀ ^ (-3 : ℝ) * g₂ ^ 4 := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  let A := M * |f'| ^ (q - 1) * w₀ ^ (q / 2) * √η₀
  let B := |q| * w₀ ^ ((1 : ℝ) / 2) * (√η₀)⁻¹ * g₂
  have hsqrt_η : √η₀ ≠ 0 := (Real.sqrt_pos.2 hη₀).ne'
  have hAB_eq : A * B = w₀ * (|q| * M * |f'| ^ (q - 1) * w₀ ^ ((q - 1) / 2)) * g₂ := by
    have hw_split : w₀ ^ (q / 2) * w₀ ^ ((1 : ℝ) / 2) = w₀ * w₀ ^ ((q - 1) / 2) := by
      rw [← Real.rpow_add hw₀, show q / 2 + 1 / 2 = 1 + (q - 1) / 2 by ring,
        Real.rpow_add hw₀, Real.rpow_one]
    calc A * B
        = |q| * M * |f'| ^ (q - 1) * (w₀ ^ (q / 2) * w₀ ^ ((1 : ℝ) / 2)) *
            (√η₀ * (√η₀)⁻¹) * g₂ := by dsimp only [A, B]; ring
      _ = _ := by rw [hw_split, mul_inv_cancel₀ hsqrt_η, mul_one]; ring
  have hA_sq : A ^ 2 = M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q * η₀ := by
    have hf_2q : (|f'| ^ (q - 1)) ^ 2 = |f'| ^ (2 * q - 2) := by
      rw [← Real.rpow_natCast (|f'| ^ (q - 1)) 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    have hw_q : (w₀ ^ (q / 2)) ^ 2 = w₀ ^ q := by
      rw [← Real.rpow_natCast (w₀ ^ (q / 2)) 2, ← Real.rpow_mul hw₀.le]
      congr 1; push_cast; ring
    dsimp only [A]
    calc (M * |f'| ^ (q - 1) * w₀ ^ (q / 2) * √η₀) ^ 2
        = M ^ 2 * (|f'| ^ (q - 1)) ^ 2 * (w₀ ^ (q / 2)) ^ 2 * (√η₀) ^ 2 := by ring
      _ = _ := by rw [hf_2q, hw_q, Real.sq_sqrt hη₀.le]
  have hB_sq : B ^ 2 = q ^ 2 * w₀ * η₀⁻¹ * g₂ ^ 2 := by
    have hw1 : (w₀ ^ ((1 : ℝ) / 2)) ^ 2 = w₀ := by
      rw [← Real.rpow_natCast (w₀ ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hw₀.le,
        show (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 from by push_cast; ring, Real.rpow_one]
    dsimp only [B]
    calc (|q| * w₀ ^ ((1 : ℝ) / 2) * (√η₀)⁻¹ * g₂) ^ 2
        = |q| ^ 2 * (w₀ ^ ((1 : ℝ) / 2)) ^ 2 * ((√η₀) ^ 2)⁻¹ * g₂ ^ 2 := by ring
      _ = _ := by rw [sq_abs, hw1, Real.sq_sqrt hη₀.le]
  have hy1 : A * B ≤ γ / ((N : ℝ) - 1) * A ^ 2 + ((N : ℝ) - 1) / (4 * γ) * B ^ 2 := by
    let s1 := √(γ / ((N : ℝ) - 1))
    let s2 := √(((N : ℝ) - 1) / (4 * γ))
    have h0 : 0 ≤ (s1 * A - s2 * B) ^ 2 := sq_nonneg _
    have hcross : s1 * s2 = 1 / 2 := by
      dsimp only [s1, s2]
      rw [← Real.sqrt_mul (by positivity)]
      have hid : γ / ((N : ℝ) - 1) * (((N : ℝ) - 1) / (4 * γ)) = (1 / 2) ^ 2 := by
        field_simp [hN1_pos.ne', hγ.ne']; ring
      rw [hid, Real.sqrt_sq (by norm_num)]
    have hs1 : s1 ^ 2 = γ / ((N : ℝ) - 1) := Real.sq_sqrt (by positivity)
    have hs2 : s2 ^ 2 = ((N : ℝ) - 1) / (4 * γ) := Real.sq_sqrt (by positivity)
    have hexp : (s1 * A - s2 * B) ^ 2 =
        s1 ^ 2 * A ^ 2 - 2 * (s1 * s2) * A * B + s2 ^ 2 * B ^ 2 := by
      ring
    rw [hexp, hcross, hs1, hs2] at h0
    linarith
  have hy2 : ((N : ℝ) - 1) / (4 * γ) * B ^ 2 ≤
      w₀ ^ 2 * η₀ + (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2 * η₀ ^ (-3 : ℝ) * g₂ ^ 4 := by
    rw [hB_sq]
    have hη3 : η₀ ^ (-3 : ℝ) = η₀⁻¹ ^ 3 := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hη₀.le,
        Real.rpow_natCast, inv_pow]
    rw [hη3]
    have h0 : 0 ≤ (w₀ * √η₀ - (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) * (√η₀)⁻¹ ^ 3 * g₂ ^ 2) ^ 2 :=
      sq_nonneg _
    have hsq : (√η₀) ^ 2 = η₀ := Real.sq_sqrt hη₀.le
    have hmul : w₀ * √η₀ * ((((N : ℝ) - 1) * q ^ 2 / (8 * γ)) * (√η₀)⁻¹ ^ 3 * g₂ ^ 2) =
        (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) * w₀ * η₀⁻¹ * g₂ ^ 2 := by
      calc w₀ * √η₀ * ((((N : ℝ) - 1) * q ^ 2 / (8 * γ)) * (√η₀)⁻¹ ^ 3 * g₂ ^ 2)
          = (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) * w₀ * ((√η₀) ^ 2)⁻¹ * g₂ ^ 2 := by
            field_simp [hsqrt_η, hγ.ne']
        _ = _ := by rw [hsq]
    have hinv6 : ((√η₀)⁻¹ ^ 3) ^ 2 = η₀⁻¹ ^ 3 := by
      rw [← pow_mul, mul_comm 3 2, pow_mul, inv_pow, hsq]
    have hexp : (w₀ * √η₀ - (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) * (√η₀)⁻¹ ^ 3 * g₂ ^ 2) ^ 2 =
        w₀ ^ 2 * (√η₀) ^ 2 -
          2 * (w₀ * √η₀ * ((((N : ℝ) - 1) * q ^ 2 / (8 * γ)) * (√η₀)⁻¹ ^ 3 * g₂ ^ 2)) +
          (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2 * ((√η₀)⁻¹ ^ 3) ^ 2 * g₂ ^ 4 := by ring
    rw [hexp, hsq, hmul, hinv6] at h0
    have hrew : ((N : ℝ) - 1) / (4 * γ) * (q ^ 2 * w₀ * η₀⁻¹ * g₂ ^ 2) =
        2 * ((((N : ℝ) - 1) * q ^ 2 / (8 * γ)) * w₀ * η₀⁻¹ * g₂ ^ 2) := by ring
    linarith
  rw [hAB_eq, hA_sq] at hy1
  linarith

private lemma young_hs_eta {N : ℕ} {w₀ η₀ hs : ℝ} (hη₀ : 0 < η₀) :
    √(N : ℝ) * w₀ * hs ≤ w₀ ^ 2 * η₀ + ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2 := by
  rw [Real.rpow_neg_one η₀]
  have h0 : 0 ≤ (w₀ * √η₀ - (√(N : ℝ) / 2) * (√η₀)⁻¹ * hs) ^ 2 := sq_nonneg _
  have hsq : (√η₀) ^ 2 = η₀ := Real.sq_sqrt hη₀.le
  have hsq_N : (√(N : ℝ)) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have hsqrt_η : √η₀ ≠ 0 := (Real.sqrt_pos.2 hη₀).ne'
  have hmul : w₀ * √η₀ * ((√(N : ℝ) / 2) * (√η₀)⁻¹ * hs) = (√(N : ℝ) / 2) * w₀ * hs := by
    field_simp [hsqrt_η]
  have hinv2 : ((√η₀)⁻¹) ^ 2 = η₀⁻¹ := by rw [inv_pow, hsq]
  have hexp : (w₀ * √η₀ - (√(N : ℝ) / 2) * (√η₀)⁻¹ * hs) ^ 2 =
      w₀ ^ 2 * (√η₀) ^ 2 - 2 * (w₀ * √η₀ * ((√(N : ℝ) / 2) * (√η₀)⁻¹ * hs)) +
        ((√(N : ℝ)) ^ 2 / 4) * ((√η₀)⁻¹) ^ 2 * hs ^ 2 := by ring
  rw [hexp, hsq, hmul, hsq_N, hinv2] at h0
  linarith

private lemma lem_e1_c_bound {N : ℕ} {q γ η₀ g₂ hs : ℝ} (hη₀ : 0 < η₀) :
    let C : ℝ := max ((γ / (γ - 1)) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2 + 1)
      ((N : ℝ) / 4 + 1);
    ((γ / (γ - 1)) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2) * η₀ ^ (-3 : ℝ) * g₂ ^ 4 +
      ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2 ≤
      C * (η₀ ^ (-3 : ℝ) * g₂ ^ 4 + η₀ ^ (-1 : ℝ) * hs ^ 2) := by
  intro C
  have h1 : (γ / (γ - 1)) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2 ≤ C :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have h2 : (N : ℝ) / 4 ≤ C := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  have ht1 : 0 ≤ η₀ ^ (-3 : ℝ) * g₂ ^ 4 := by positivity
  have ht2 : 0 ≤ η₀ ^ (-1 : ℝ) * hs ^ 2 := mul_nonneg (Real.rpow_nonneg hη₀.le _) (sq_nonneg _)
  calc ((γ / (γ - 1)) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2) * η₀ ^ (-3 : ℝ) * g₂ ^ 4 +
        ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2
      = ((γ / (γ - 1)) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2) * (η₀ ^ (-3 : ℝ) * g₂ ^ 4) +
        ((N : ℝ) / 4) * (η₀ ^ (-1 : ℝ) * hs ^ 2) := by ring
    _ ≤ C * (η₀ ^ (-3 : ℝ) * g₂ ^ 4) + C * (η₀ ^ (-1 : ℝ) * hs ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right h1 ht1) (mul_le_mul_of_nonneg_right h2 ht2)
    _ = C * (η₀ ^ (-3 : ℝ) * g₂ ^ 4 + η₀ ^ (-1 : ℝ) * hs ^ 2) := by ring

private lemma lem_e1_c_bound_one {N : ℕ} {q η₀ g₂ hs : ℝ} (hη₀ : 0 < η₀) :
    let C : ℝ := max (((N : ℝ) - 1) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / 8) ^ 2 + 1)
      ((N : ℝ) / 4 + 1);
    (((N : ℝ) - 1) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / 8) ^ 2) * η₀ ^ (-3 : ℝ) * g₂ ^ 4 +
      ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2 ≤
      C * (η₀ ^ (-3 : ℝ) * g₂ ^ 4 + η₀ ^ (-1 : ℝ) * hs ^ 2) := by
  intro C
  have h1 : ((N : ℝ) - 1) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / 8) ^ 2 ≤ C :=
    (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have h2 : (N : ℝ) / 4 ≤ C := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  have ht1 : 0 ≤ η₀ ^ (-3 : ℝ) * g₂ ^ 4 := by positivity
  have ht2 : 0 ≤ η₀ ^ (-1 : ℝ) * hs ^ 2 := mul_nonneg (Real.rpow_nonneg hη₀.le _) (sq_nonneg _)
  calc (((N : ℝ) - 1) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / 8) ^ 2) * η₀ ^ (-3 : ℝ) * g₂ ^ 4 +
        ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2
      = (((N : ℝ) - 1) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / 8) ^ 2) * (η₀ ^ (-3 : ℝ) * g₂ ^ 4) +
        ((N : ℝ) / 4) * (η₀ ^ (-1 : ℝ) * hs ^ 2) := by ring
    _ ≤ C * (η₀ ^ (-3 : ℝ) * g₂ ^ 4) + C * (η₀ ^ (-1 : ℝ) * hs ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right h1 ht1) (mul_le_mul_of_nonneg_right h2 ht2)
    _ = C * (η₀ ^ (-3 : ℝ) * g₂ ^ 4 + η₀ ^ (-1 : ℝ) * hs ^ 2) := by ring

private lemma young_grad_w_eta_one {N : ℕ} (hN : 2 ≤ N) {w₀ η₀ v₁₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hη₀ : 0 < η₀)
    {offdiag : Finset (Fin N)} {vij0 gη : Fin N → ℝ} {i₀ : Fin N}
    (hsum_gη : gη i₀ ^ 2 + ∑ j ∈ offdiag, gη j ^ 2 = ∑ j : Fin N, gη j ^ 2) :
    -2 * (∑ j ∈ offdiag, vij0 j ^ 2) * η₀ -
        2 * (2 * √w₀ * v₁₁ * gη i₀ + ∑ j ∈ offdiag, 2 * √w₀ * vij0 j * gη j) ≤
      2 * ((N : ℝ) - 1)⁻¹ * v₁₁ ^ 2 * η₀ + w₀ ^ 2 * η₀ +
        ((N : ℝ) - 1) ^ 2 * η₀ ^ (-3 : ℝ) * (∑ j : Fin N, gη j ^ 2) ^ 2 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_ge1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hi0 : -4 * √w₀ * v₁₁ * gη i₀ ≤
      2 * ((N : ℝ) - 1)⁻¹ * v₁₁ ^ 2 * η₀ + 2 * ((N : ℝ) - 1) * w₀ * η₀⁻¹ * gη i₀ ^ 2 := by
    let s1 := √(2 * ((N : ℝ) - 1)⁻¹ * η₀)
    let s2 := √(2 * ((N : ℝ) - 1) * w₀ * η₀⁻¹)
    have h0 : 0 ≤ (s1 * v₁₁ + s2 * gη i₀) ^ 2 := sq_nonneg _
    have hcross : s1 * s2 = 2 * √w₀ := by
      dsimp only [s1, s2]
      rw [← Real.sqrt_mul (by positivity)]
      have hid : 2 * ((N : ℝ) - 1)⁻¹ * η₀ * (2 * ((N : ℝ) - 1) * w₀ * η₀⁻¹) = 4 * w₀ := by
        field_simp [hN1_pos.ne', hη₀.ne']; ring
      rw [hid, show (4 : ℝ) * w₀ = 2 ^ 2 * w₀ by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have hs1 : s1 ^ 2 = 2 * ((N : ℝ) - 1)⁻¹ * η₀ := Real.sq_sqrt (by positivity)
    have hs2 : s2 ^ 2 = 2 * ((N : ℝ) - 1) * w₀ * η₀⁻¹ := Real.sq_sqrt (by positivity)
    have hexp : (s1 * v₁₁ + s2 * gη i₀) ^ 2 =
        s1 ^ 2 * v₁₁ ^ 2 + 2 * (s1 * s2) * v₁₁ * gη i₀ + s2 ^ 2 * gη i₀ ^ 2 := by ring
    rw [hexp, hcross, hs1, hs2] at h0
    linarith
  have hrest_pt : ∀ j : Fin N, -4 * √w₀ * vij0 j * gη j ≤
      2 * vij0 j ^ 2 * η₀ + 2 * w₀ * η₀⁻¹ * gη j ^ 2 := fun j ↦ by
    let t1 := √(2 * η₀)
    let t2 := √(2 * w₀ * η₀⁻¹)
    have h0 : 0 ≤ (t1 * vij0 j + t2 * gη j) ^ 2 := sq_nonneg _
    have hcross : t1 * t2 = 2 * √w₀ := by
      dsimp only [t1, t2]
      rw [← Real.sqrt_mul (by positivity)]
      have hid : 2 * η₀ * (2 * w₀ * η₀⁻¹) = 4 * w₀ := by
        field_simp [hη₀.ne']; ring
      rw [hid, show (4 : ℝ) * w₀ = 2 ^ 2 * w₀ by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
    have ht1 : t1 ^ 2 = 2 * η₀ := Real.sq_sqrt (by positivity)
    have ht2 : t2 ^ 2 = 2 * w₀ * η₀⁻¹ := Real.sq_sqrt (by positivity)
    have hexp : (t1 * vij0 j + t2 * gη j) ^ 2 =
        t1 ^ 2 * vij0 j ^ 2 + 2 * (t1 * t2) * vij0 j * gη j + t2 ^ 2 * gη j ^ 2 := by ring
    rw [hexp, hcross, ht1, ht2] at h0
    linarith
  have hrest : -2 * ∑ j ∈ offdiag, 2 * √w₀ * vij0 j * gη j ≤
      2 * (∑ j ∈ offdiag, vij0 j ^ 2) * η₀ +
        2 * ((N : ℝ) - 1) * w₀ * η₀⁻¹ * ∑ j ∈ offdiag, gη j ^ 2 := by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ offdiag) ↦ hrest_pt j
    have hsum_lhs : -2 * ∑ j ∈ offdiag, 2 * √w₀ * vij0 j * gη j =
        ∑ j ∈ offdiag, -4 * √w₀ * vij0 j * gη j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum_rhs : ∑ x ∈ offdiag, (2 * vij0 x ^ 2 * η₀ + 2 * w₀ * η₀⁻¹ * gη x ^ 2) =
        2 * (∑ j ∈ offdiag, vij0 j ^ 2) * η₀ + 2 * w₀ * η₀⁻¹ * ∑ j ∈ offdiag, gη j ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    have hscale : 2 * w₀ * η₀⁻¹ * ∑ j ∈ offdiag, gη j ^ 2 ≤
        2 * ((N : ℝ) - 1) * w₀ * η₀⁻¹ * ∑ j ∈ offdiag, gη j ^ 2 := by
      have hsum_nn : 0 ≤ ∑ j ∈ offdiag, gη j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hcoeff : 2 * w₀ * η₀⁻¹ ≤ 2 * ((N : ℝ) - 1) * w₀ * η₀⁻¹ := by
        nlinarith [mul_nonneg hw₀ (inv_nonneg.2 hη₀.le)]
      exact mul_le_mul_of_nonneg_right hcoeff hsum_nn
    linarith [hsum, hsum_lhs, hsum_rhs, hscale]
  let S : ℝ := ∑ j : Fin N, gη j ^ 2
  have hcomb : -2 * (∑ j ∈ offdiag, vij0 j ^ 2) * η₀ -
      2 * (2 * √w₀ * v₁₁ * gη i₀ + ∑ j ∈ offdiag, 2 * √w₀ * vij0 j * gη j) ≤
      2 * ((N : ℝ) - 1)⁻¹ * v₁₁ ^ 2 * η₀ + 2 * ((N : ℝ) - 1) * w₀ * η₀⁻¹ * S := by
    have hS : 2 * ((N : ℝ) - 1) * w₀ * η₀⁻¹ * gη i₀ ^ 2 +
        2 * ((N : ℝ) - 1) * w₀ * η₀⁻¹ * ∑ j ∈ offdiag, gη j ^ 2 =
        2 * ((N : ℝ) - 1) * w₀ * η₀⁻¹ * S := by
      dsimp only [S]; rw [← hsum_gη]; ring
    linarith [hi0, hrest, hS]
  have h2 : 2 * ((N : ℝ) - 1) * w₀ * η₀⁻¹ * S ≤
      w₀ ^ 2 * η₀ + ((N : ℝ) - 1) ^ 2 * η₀ ^ (-3 : ℝ) * S ^ 2 := by
    have hη3 : η₀ ^ (-3 : ℝ) = η₀⁻¹ ^ 3 := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hη₀.le,
        Real.rpow_natCast, inv_pow]
    rw [hη3]
    have h0 : 0 ≤ (w₀ * √η₀ - ((N : ℝ) - 1) * (√η₀)⁻¹ ^ 3 * S) ^ 2 := sq_nonneg _
    have hsq : (√η₀) ^ 2 = η₀ := Real.sq_sqrt hη₀.le
    have hpos_sq : √η₀ ≠ 0 := (Real.sqrt_pos.2 hη₀).ne'
    have hmul : w₀ * √η₀ * (((N : ℝ) - 1) * (√η₀)⁻¹ ^ 3 * S) =
        ((N : ℝ) - 1) * w₀ * η₀⁻¹ * S := by
      calc w₀ * √η₀ * (((N : ℝ) - 1) * (√η₀)⁻¹ ^ 3 * S)
          = ((N : ℝ) - 1) * w₀ * ((√η₀) ^ 2)⁻¹ * S := by field_simp [hpos_sq]
        _ = _ := by rw [hsq]
    have hinv6 : ((√η₀)⁻¹ ^ 3) ^ 2 = η₀⁻¹ ^ 3 := by
      rw [← pow_mul, mul_comm 3 2, pow_mul, inv_pow, hsq]
    have hexp : (w₀ * √η₀ - ((N : ℝ) - 1) * (√η₀)⁻¹ ^ 3 * S) ^ 2 =
        w₀ ^ 2 * (√η₀) ^ 2 - 2 * (w₀ * √η₀ * (((N : ℝ) - 1) * (√η₀)⁻¹ ^ 3 * S)) +
          ((N : ℝ) - 1) ^ 2 * ((√η₀)⁻¹ ^ 3) ^ 2 * S ^ 2 := by ring
    rw [hexp, hsq, hmul, hinv6] at h0
    linarith
  linarith

private lemma lem_e1_finish {N : ℕ} (hN : 2 ≤ N)
    {M p q γ L w₀ η₀ u₀ f' f'' negf v₁₁ negΔv hess ngw ngw_inner ngη hs df' A₀ B₀ C₀ C : ℝ}
    (hγ : 1 < γ) (hη₀ : 0 < η₀) (hN1_pos : 0 < (N : ℝ) - 1)
    (hL_div : L ≤ γ * (-((γ - 1) * w₀⁻¹ * ngw ^ 2) - 2 * hess ^ 2 +
        (2 * p + 2 * (f'' * u₀ / f' ^ 2)) * u₀ ^ (p - 1) * w₀ + 2 * df' * w₀ ^ 2) * η₀ -
      2 * γ * M * (q - 1) * |f'| ^ (q - 2) * f'' * w₀ ^ ((q + 2) / 2) * η₀ -
      2 * γ * ngw_inner +
      w₀ * (|q| * M * |f'| ^ (q - 1) * w₀ ^ ((q - 1) / 2)) * ngη +
      2 * |f'' / f'| * w₀ ^ ((3 : ℝ) / 2) * ngη +
      √(N : ℝ) * w₀ * hs)
    (hv₁₁_sq_le : 4 * v₁₁ ^ 2 ≤ w₀⁻¹ * ngw ^ 2)
    (hhess_ge : v₁₁ ^ 2 + ((N : ℝ) - 1)⁻¹ * negΔv ^ 2 ≤ hess ^ 2)
    (hnegΔv_sq : (1 - γ ^ (-((1 : ℝ) / 2))) * A₀ ^ 2 + (1 - γ ^ (-((1 : ℝ) / 2))) * B₀ ^ 2 +
        (1 - γ ^ (-((1 : ℝ) / 2))) * C₀ ^ 2 + 2 * A₀ * C₀ + 2 * B₀ * C₀ +
        (1 - 3 * γ ^ ((1 : ℝ) / 2)) * v₁₁ ^ 2 ≤ negΔv ^ 2)
    (hA₀_sq : A₀ ^ 2 = negf ^ (2 * p) / f' ^ 2)
    (hB₀_sq : B₀ ^ 2 = M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q)
    (hC₀_sq : C₀ ^ 2 = (f'' / f') ^ 2 * w₀ ^ 2)
    (hAC : 2 * A₀ * C₀ = -2 * (f'' * u₀ / f' ^ 2) * u₀ ^ (p - 1) * w₀)
    (hBC : 2 * B₀ * C₀ = -2 * M * |f'| ^ (q - 2) * f'' * w₀ ^ ((q + 2) / 2))
    (hy_gradw : -γ * (γ - 1) / 2 * w₀⁻¹ * ngw ^ 2 * η₀ - 2 * γ * ngw_inner ≤
        w₀ ^ 2 * η₀ + (γ / (γ - 1)) ^ 2 * η₀ ^ (-3 : ℝ) * ngη ^ 4)
    (hy_q : w₀ * (|q| * M * |f'| ^ (q - 1) * w₀ ^ ((q - 1) / 2)) * ngη ≤
        γ / ((N : ℝ) - 1) * M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q * η₀ + w₀ ^ 2 * η₀ +
          (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2 * η₀ ^ (-3 : ℝ) * ngη ^ 4)
    (hy_D2 : √(N : ℝ) * w₀ * hs ≤ w₀ ^ 2 * η₀ + ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2)
    (hC_bound : ((γ / (γ - 1)) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2) * η₀ ^ (-3 : ℝ) *
          ngη ^ 4 + ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2 ≤
        C * (η₀ ^ (-3 : ℝ) * ngη ^ 4 + η₀ ^ (-1 : ℝ) * hs ^ 2)) :
    L ≤
      γ * (-2 * (γ - 1) + 2 * (1 - (N : ℝ) + 3 * γ ^ ((1 : ℝ) / 2)) / ((N : ℝ) - 1)) *
          v₁₁ ^ 2 * η₀ +
        2 * γ * (p + ((N : ℝ) + 1) / ((N : ℝ) - 1) * (f'' * u₀ / f' ^ 2)) *
          u₀ ^ (p - 1) * w₀ * η₀ +
        2 * γ * df' * w₀ ^ 2 * η₀ -
        2 * γ * M * (q - ((N : ℝ) + 1) / ((N : ℝ) - 1)) * |f'| ^ (q - 2) * f'' *
          w₀ ^ ((q + 2) / 2) * η₀ -
        γ * (1 - 2 * γ ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1) *
          M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q * η₀ +
        (-(2 * γ * (1 - γ ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1)) * (f'' / f') ^ 2 + 3) *
          w₀ ^ 2 * η₀ -
        2 * γ * (1 - γ ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1) * (negf ^ (2 * p) / f' ^ 2) * η₀ +
        2 * |f'' / f'| * w₀ ^ ((3 : ℝ) / 2) * ngη +
        C * (η₀ ^ (-3 : ℝ) * ngη ^ 4 + η₀ ^ (-1 : ℝ) * hs ^ 2) := by
  have _ := hN
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have hfirst_w : -γ * (γ - 1) / 2 * w₀⁻¹ * ngw ^ 2 * η₀ ≤ -2 * γ * (γ - 1) * v₁₁ ^ 2 * η₀ := by
    have h1 := mul_le_mul_of_nonneg_left hv₁₁_sq_le (by positivity : 0 ≤ γ * (γ - 1) / 2 * η₀)
    linarith
  have hhess_full : -2 * γ * hess ^ 2 * η₀ ≤
      -2 * γ * (v₁₁ ^ 2 + ((N : ℝ) - 1)⁻¹ * negΔv ^ 2) * η₀ := by
    have h1 := mul_le_mul_of_nonneg_left hhess_ge (by positivity : 0 ≤ 2 * γ * η₀)
    linarith
  have hΔv_full : -2 * γ * ((N : ℝ) - 1)⁻¹ * negΔv ^ 2 * η₀ ≤
      -2 * γ * ((N : ℝ) - 1)⁻¹ *
        ((1 - γ ^ (-((1 : ℝ) / 2))) * A₀ ^ 2 + (1 - γ ^ (-((1 : ℝ) / 2))) * B₀ ^ 2 +
          (1 - γ ^ (-((1 : ℝ) / 2))) * C₀ ^ 2 +
          2 * A₀ * C₀ + 2 * B₀ * C₀ + (1 - 3 * γ ^ ((1 : ℝ) / 2)) * v₁₁ ^ 2) * η₀ := by
    have h1 := mul_le_mul_of_nonneg_left hnegΔv_sq
      (by positivity : 0 ≤ 2 * γ * ((N : ℝ) - 1)⁻¹ * η₀)
    linarith
  have hdrop_v11 : 0 ≤ 2 * γ * ((N : ℝ) - 1)⁻¹ * v₁₁ ^ 2 * η₀ := by positivity
  have hcomb : L ≤
      (-2 * γ * (γ - 1) * v₁₁ ^ 2 * η₀) +
      (w₀ ^ 2 * η₀ + (γ / (γ - 1)) ^ 2 * η₀ ^ (-3 : ℝ) * ngη ^ 4) +
      (-2 * γ * v₁₁ ^ 2 * η₀ +
        (-2 * γ * ((N : ℝ) - 1)⁻¹ *
          ((1 - γ ^ (-((1 : ℝ) / 2))) * A₀ ^ 2 + (1 - γ ^ (-((1 : ℝ) / 2))) * B₀ ^ 2 +
            (1 - γ ^ (-((1 : ℝ) / 2))) * C₀ ^ 2 +
            2 * A₀ * C₀ + 2 * B₀ * C₀ + (1 - 3 * γ ^ ((1 : ℝ) / 2)) * v₁₁ ^ 2) * η₀)) +
      (γ / ((N : ℝ) - 1) * M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q * η₀ + w₀ ^ 2 * η₀ +
        (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2 * η₀ ^ (-3 : ℝ) * ngη ^ 4) +
      (w₀ ^ 2 * η₀ + ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2) +
      2 * |f'' / f'| * w₀ ^ ((3 : ℝ) / 2) * ngη +
      γ * (2 * p + 2 * (f'' * u₀ / f' ^ 2)) * u₀ ^ (p - 1) * w₀ * η₀ +
      2 * γ * df' * w₀ ^ 2 * η₀ -
      2 * γ * M * (q - 1) * |f'| ^ (q - 2) * f'' * w₀ ^ ((q + 2) / 2) * η₀ := by
    linarith [hL_div, hfirst_w, hy_gradw, hhess_full, hΔv_full, hy_q, hy_D2]
  rw [hA₀_sq, hB₀_sq, hC₀_sq, hAC, hBC] at hcomb
  set R_rhs : ℝ :=
      γ * (-2 * (γ - 1) + 2 * (1 - (N : ℝ) + 3 * γ ^ ((1 : ℝ) / 2)) / ((N : ℝ) - 1)) *
          v₁₁ ^ 2 * η₀ +
        2 * γ * (p + ((N : ℝ) + 1) / ((N : ℝ) - 1) * (f'' * u₀ / f' ^ 2)) *
          u₀ ^ (p - 1) * w₀ * η₀ +
        2 * γ * df' * w₀ ^ 2 * η₀ -
        2 * γ * M * (q - ((N : ℝ) + 1) / ((N : ℝ) - 1)) * |f'| ^ (q - 2) * f'' *
          w₀ ^ ((q + 2) / 2) * η₀ -
        γ * (1 - 2 * γ ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1) *
          M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q * η₀ +
        (-(2 * γ * (1 - γ ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1)) * (f'' / f') ^ 2 + 3) *
          w₀ ^ 2 * η₀ -
        2 * γ * (1 - γ ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1) * (negf ^ (2 * p) / f' ^ 2) * η₀ +
        2 * |f'' / f'| * w₀ ^ ((3 : ℝ) / 2) * ngη +
        C * (η₀ ^ (-3 : ℝ) * ngη ^ 4 + η₀ ^ (-1 : ℝ) * hs ^ 2)
  set L_mid : ℝ :=
      (-2 * γ * (γ - 1) * v₁₁ ^ 2 * η₀) +
      (w₀ ^ 2 * η₀ + (γ / (γ - 1)) ^ 2 * η₀ ^ (-3 : ℝ) * ngη ^ 4) +
      (-2 * γ * v₁₁ ^ 2 * η₀ +
        (-2 * γ * ((N : ℝ) - 1)⁻¹ *
          ((1 - γ ^ (-((1 : ℝ) / 2))) * (negf ^ (2 * p) / f' ^ 2) +
            (1 - γ ^ (-((1 : ℝ) / 2))) * (M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q) +
            (1 - γ ^ (-((1 : ℝ) / 2))) * ((f'' / f') ^ 2 * w₀ ^ 2) +
            -2 * (f'' * u₀ / f' ^ 2) * u₀ ^ (p - 1) * w₀ +
            -2 * M * |f'| ^ (q - 2) * f'' * w₀ ^ ((q + 2) / 2) +
            (1 - 3 * γ ^ ((1 : ℝ) / 2)) * v₁₁ ^ 2) * η₀)) +
      (γ / ((N : ℝ) - 1) * M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q * η₀ + w₀ ^ 2 * η₀ +
        (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2 * η₀ ^ (-3 : ℝ) * ngη ^ 4) +
      (w₀ ^ 2 * η₀ + ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2) +
      2 * |f'' / f'| * w₀ ^ ((3 : ℝ) / 2) * ngη +
      γ * (2 * p + 2 * (f'' * u₀ / f' ^ 2)) * u₀ ^ (p - 1) * w₀ * η₀ +
      2 * γ * df' * w₀ ^ 2 * η₀ -
      2 * γ * M * (q - 1) * |f'| ^ (q - 2) * f'' * w₀ ^ ((q + 2) / 2) * η₀
  set C_lhs : ℝ :=
      ((γ / (γ - 1)) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2) * η₀ ^ (-3 : ℝ) * ngη ^ 4 +
        ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2
  set C_rhs : ℝ := C * (η₀ ^ (-3 : ℝ) * ngη ^ 4 + η₀ ^ (-1 : ℝ) * hs ^ 2)
  have hid : R_rhs = (L_mid - C_lhs + C_rhs) + 2 * γ * ((N : ℝ) - 1)⁻¹ * v₁₁ ^ 2 * η₀ := by
    dsimp only [R_rhs, L_mid, C_lhs, C_rhs]; field_simp [hN1_pos.ne']; ring
  have hL_le : L ≤ L_mid := hcomb
  have hC_le : C_lhs ≤ C_rhs := hC_bound
  linarith [hL_le, hC_le, hid, hdrop_v11]

private lemma lem_e1_finish_one {N : ℕ} (hN : 2 ≤ N)
    {M p q L w₀ η₀ u₀ f' f'' negf v₁₁ negΔv hess offdiag ngw_inner ngη hs df' A₀ C₀ B₀ C : ℝ}
    (hη₀ : 0 < η₀) (hN1_pos : 0 < (N : ℝ) - 1)
    (hL_div : L ≤ (-2 * hess ^ 2 +
        (2 * p + 2 * (f'' * u₀ / f' ^ 2)) * u₀ ^ (p - 1) * w₀ + 2 * df' * w₀ ^ 2) * η₀ -
      2 * M * (q - 1) * |f'| ^ (q - 2) * f'' * w₀ ^ ((q + 2) / 2) * η₀ -
      2 * ngw_inner +
      w₀ * (|q| * M * |f'| ^ (q - 1) * w₀ ^ ((q - 1) / 2)) * ngη +
      2 * |f'' / f'| * w₀ ^ ((3 : ℝ) / 2) * ngη +
      √(N : ℝ) * w₀ * hs)
    (hhess_ge : v₁₁ ^ 2 + ((N : ℝ) - 1)⁻¹ * negΔv ^ 2 + offdiag ≤ hess ^ 2)
    (hnegΔv_sq : 2 * A₀ * C₀ + 2 * B₀ * C₀ + (-2) * v₁₁ ^ 2 ≤ negΔv ^ 2)
    (hAC : 2 * A₀ * C₀ = -2 * (f'' * u₀ / f' ^ 2) * u₀ ^ (p - 1) * w₀)
    (hBC : 2 * B₀ * C₀ = -2 * M * |f'| ^ (q - 2) * f'' * w₀ ^ ((q + 2) / 2))
    (hy_gradw : -2 * offdiag * η₀ - 2 * ngw_inner ≤
        2 * ((N : ℝ) - 1)⁻¹ * v₁₁ ^ 2 * η₀ + w₀ ^ 2 * η₀ +
          ((N : ℝ) - 1) ^ 2 * η₀ ^ (-3 : ℝ) * ngη ^ 4)
    (hy_q : w₀ * (|q| * M * |f'| ^ (q - 1) * w₀ ^ ((q - 1) / 2)) * ngη ≤
        1 / ((N : ℝ) - 1) * M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q * η₀ + w₀ ^ 2 * η₀ +
          (((N : ℝ) - 1) * q ^ 2 / 8) ^ 2 * η₀ ^ (-3 : ℝ) * ngη ^ 4)
    (hy_D2 : √(N : ℝ) * w₀ * hs ≤ w₀ ^ 2 * η₀ + ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2)
    (hC_bound : (((N : ℝ) - 1) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / 8) ^ 2) * η₀ ^ (-3 : ℝ) * ngη ^ 4 +
          ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2 ≤
        C * (η₀ ^ (-3 : ℝ) * ngη ^ 4 + η₀ ^ (-1 : ℝ) * hs ^ 2)) :
    L ≤
      1 * (-2 * (1 - 1) + 2 * (1 - (N : ℝ) + 3 * (1 : ℝ) ^ ((1 : ℝ) / 2)) / ((N : ℝ) - 1)) *
          v₁₁ ^ 2 * η₀ +
        2 * 1 * (p + ((N : ℝ) + 1) / ((N : ℝ) - 1) * (f'' * u₀ / f' ^ 2)) *
          u₀ ^ (p - 1) * w₀ * η₀ +
        2 * 1 * df' * w₀ ^ 2 * η₀ -
        2 * 1 * M * (q - ((N : ℝ) + 1) / ((N : ℝ) - 1)) * |f'| ^ (q - 2) * f'' *
          w₀ ^ ((q + 2) / 2) * η₀ -
        1 * (1 - 2 * (1 : ℝ) ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1) *
          M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q * η₀ +
        (-(2 * 1 * (1 - (1 : ℝ) ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1)) * (f'' / f') ^ 2 + 3) *
          w₀ ^ 2 * η₀ -
        2 * 1 * (1 - (1 : ℝ) ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1) *
          (negf ^ (2 * p) / f' ^ 2) * η₀ +
        2 * |f'' / f'| * w₀ ^ ((3 : ℝ) / 2) * ngη +
        C * (η₀ ^ (-3 : ℝ) * ngη ^ 4 + η₀ ^ (-1 : ℝ) * hs ^ 2) := by
  have _ := hN
  have hhess_full : -2 * hess ^ 2 * η₀ ≤
      -2 * v₁₁ ^ 2 * η₀ - 2 * ((N : ℝ) - 1)⁻¹ * negΔv ^ 2 * η₀ - 2 * offdiag * η₀ := by
    have h1 := mul_le_mul_of_nonneg_left hhess_ge (by positivity : 0 ≤ 2 * η₀)
    linarith
  have hΔv_full : -2 * ((N : ℝ) - 1)⁻¹ * negΔv ^ 2 * η₀ ≤
      -2 * ((N : ℝ) - 1)⁻¹ * (2 * A₀ * C₀ + 2 * B₀ * C₀ + (-2) * v₁₁ ^ 2) * η₀ := by
    have h1 := mul_le_mul_of_nonneg_left hnegΔv_sq
      (by positivity : 0 ≤ 2 * ((N : ℝ) - 1)⁻¹ * η₀)
    linarith
  have hcomb : L ≤
      (2 * ((N : ℝ) - 1)⁻¹ * v₁₁ ^ 2 * η₀ + w₀ ^ 2 * η₀ +
        ((N : ℝ) - 1) ^ 2 * η₀ ^ (-3 : ℝ) * ngη ^ 4) +
      (-2 * v₁₁ ^ 2 * η₀ -
        2 * ((N : ℝ) - 1)⁻¹ * (2 * A₀ * C₀ + 2 * B₀ * C₀ + (-2) * v₁₁ ^ 2) * η₀) +
      (1 / ((N : ℝ) - 1) * M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q * η₀ + w₀ ^ 2 * η₀ +
        (((N : ℝ) - 1) * q ^ 2 / 8) ^ 2 * η₀ ^ (-3 : ℝ) * ngη ^ 4) +
      (w₀ ^ 2 * η₀ + ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2) +
      2 * |f'' / f'| * w₀ ^ ((3 : ℝ) / 2) * ngη +
      (2 * p + 2 * (f'' * u₀ / f' ^ 2)) * u₀ ^ (p - 1) * w₀ * η₀ +
      2 * df' * w₀ ^ 2 * η₀ -
      2 * M * (q - 1) * |f'| ^ (q - 2) * f'' * w₀ ^ ((q + 2) / 2) * η₀ := by
    linarith [hL_div, hhess_full, hΔv_full, hy_gradw, hy_q, hy_D2]
  rw [hAC, hBC] at hcomb
  simp only [Real.one_rpow]
  set R_rhs : ℝ :=
      1 * (-2 * (1 - 1) + 2 * (1 - (N : ℝ) + 3 * 1) / ((N : ℝ) - 1)) * v₁₁ ^ 2 * η₀ +
        2 * 1 * (p + ((N : ℝ) + 1) / ((N : ℝ) - 1) * (f'' * u₀ / f' ^ 2)) *
          u₀ ^ (p - 1) * w₀ * η₀ +
        2 * 1 * df' * w₀ ^ 2 * η₀ -
        2 * 1 * M * (q - ((N : ℝ) + 1) / ((N : ℝ) - 1)) * |f'| ^ (q - 2) * f'' *
          w₀ ^ ((q + 2) / 2) * η₀ -
        1 * (1 - 2 * 1) / ((N : ℝ) - 1) * M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q * η₀ +
        (-(2 * 1 * (1 - 1) / ((N : ℝ) - 1)) * (f'' / f') ^ 2 + 3) * w₀ ^ 2 * η₀ -
        2 * 1 * (1 - 1) / ((N : ℝ) - 1) * (negf ^ (2 * p) / f' ^ 2) * η₀ +
        2 * |f'' / f'| * w₀ ^ ((3 : ℝ) / 2) * ngη +
        C * (η₀ ^ (-3 : ℝ) * ngη ^ 4 + η₀ ^ (-1 : ℝ) * hs ^ 2)
  set L_mid : ℝ :=
      (2 * ((N : ℝ) - 1)⁻¹ * v₁₁ ^ 2 * η₀ + w₀ ^ 2 * η₀ +
        ((N : ℝ) - 1) ^ 2 * η₀ ^ (-3 : ℝ) * ngη ^ 4) +
      (-2 * v₁₁ ^ 2 * η₀ -
        2 * ((N : ℝ) - 1)⁻¹ * (-2 * (f'' * u₀ / f' ^ 2) * u₀ ^ (p - 1) * w₀ +
          -2 * M * |f'| ^ (q - 2) * f'' * w₀ ^ ((q + 2) / 2) + (-2) * v₁₁ ^ 2) * η₀) +
      (1 / ((N : ℝ) - 1) * M ^ 2 * |f'| ^ (2 * q - 2) * w₀ ^ q * η₀ + w₀ ^ 2 * η₀ +
        (((N : ℝ) - 1) * q ^ 2 / 8) ^ 2 * η₀ ^ (-3 : ℝ) * ngη ^ 4) +
      (w₀ ^ 2 * η₀ + ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2) +
      2 * |f'' / f'| * w₀ ^ ((3 : ℝ) / 2) * ngη +
      (2 * p + 2 * (f'' * u₀ / f' ^ 2)) * u₀ ^ (p - 1) * w₀ * η₀ +
      2 * df' * w₀ ^ 2 * η₀ -
      2 * M * (q - 1) * |f'| ^ (q - 2) * f'' * w₀ ^ ((q + 2) / 2) * η₀
  set C_lhs : ℝ :=
      (((N : ℝ) - 1) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / 8) ^ 2) * η₀ ^ (-3 : ℝ) * ngη ^ 4 +
        ((N : ℝ) / 4) * η₀ ^ (-1 : ℝ) * hs ^ 2
  set C_rhs : ℝ := C * (η₀ ^ (-3 : ℝ) * ngη ^ 4 + η₀ ^ (-1 : ℝ) * hs ^ 2)
  have hid : R_rhs = L_mid - C_lhs + C_rhs := by
    dsimp only [R_rhs, L_mid, C_lhs, C_rhs]; field_simp [hN1_pos.ne']; ring
  linarith [hcomb, hC_bound, hid]

private lemma lem_e1_prep {N : ℕ} (hN : 2 ≤ N) {M p q γ : ℝ} (hM : 0 ≤ M) (hγ : 1 ≤ γ)
    {f : ℝ → ℝ} {u v η : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu_pos : 0 < u x) (hf_c3 : ContDiffAt ℝ 3 f (v x)) (hf'_ne : deriv f (v x) ≠ 0)
    (hv_c3 : ContDiffAt ℝ 3 v x) (huv : u =ᶠ[𝓝 x] fun y ↦ -f (v y))
    (hpde : ∀ᶠ y in 𝓝 x, -Δ u y = u y ^ p + M * ‖∇ u y‖ ^ q)
    (hη_c2 : ContDiffAt ℝ 2 η x) (hη_pos : 0 < η x) (hw_pos : 0 < ‖∇ v x‖ ^ 2) :
    let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2;
    let f' := deriv f (v x);
    let f'' := deriv (deriv f) (v x);
    let v₁₁ := ⟪fderiv ℝ (∇ v) x (‖∇ v x‖⁻¹ • ∇ v x), ‖∇ v x‖⁻¹ • ∇ v x⟫_ℝ;
    let A₀ : ℝ := (-f (v x)) ^ p / f';
    let B₀ : ℝ := M * (|f'| ^ q / f') * w x ^ (q / 2);
    let C₀ : ℝ := -(f'' / f') * w x;
    (w x ^ (1 - γ) * ellipticOp (driftVec M q 0 f v) (fun y ↦ w y ^ γ * η y) x ≤
      γ * (-((γ - 1) * (w x)⁻¹ * ‖∇ w x‖ ^ 2) - 2 * hessNorm v x ^ 2 +
        (2 * p + 2 * (f'' * u x / f' ^ 2)) * u x ^ (p - 1) * w x +
        2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2) * η x -
      2 * γ * M * (q - 1) * |f'| ^ (q - 2) * f'' * w x ^ ((q + 2) / 2) * η x -
      2 * γ * ⟪∇ w x, ∇ η x⟫_ℝ +
      w x * (|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 1) / 2)) * ‖∇ η x‖ +
      2 * |f'' / f'| * w x ^ ((3 : ℝ) / 2) * ‖∇ η x‖ +
      √(N : ℝ) * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm) ∧
    (4 * v₁₁ ^ 2 ≤ (w x)⁻¹ * ‖∇ w x‖ ^ 2) ∧
    (∃ offdiag : ℝ, 0 ≤ offdiag ∧
      v₁₁ ^ 2 + ((N : ℝ) - 1)⁻¹ * ((-Δ v x) + v₁₁) ^ 2 + offdiag ≤ hessNorm v x ^ 2 ∧
      -2 * offdiag * η x - 2 * ⟪∇ w x, ∇ η x⟫_ℝ ≤
        2 * ((N : ℝ) - 1)⁻¹ * v₁₁ ^ 2 * η x + w x ^ 2 * η x +
          ((N : ℝ) - 1) ^ 2 * (η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4) ∧
    ((1 - γ ^ (-((1 : ℝ) / 2))) * A₀ ^ 2 + (1 - γ ^ (-((1 : ℝ) / 2))) * B₀ ^ 2 +
      (1 - γ ^ (-((1 : ℝ) / 2))) * C₀ ^ 2 + 2 * A₀ * C₀ + 2 * B₀ * C₀ +
      (1 - 3 * γ ^ ((1 : ℝ) / 2)) * v₁₁ ^ 2 ≤ ((-Δ v x) + v₁₁) ^ 2) ∧
    (A₀ ^ 2 = (-f (v x)) ^ (2 * p) / f' ^ 2) ∧
    (B₀ ^ 2 = M ^ 2 * |f'| ^ (2 * q - 2) * w x ^ q) ∧
    (C₀ ^ 2 = (f'' / f') ^ 2 * w x ^ 2) ∧
    (2 * A₀ * C₀ = -2 * (f'' * u x / f' ^ 2) * u x ^ (p - 1) * w x) ∧
    (2 * B₀ * C₀ = -2 * M * |f'| ^ (q - 2) * f'' * w x ^ ((q + 2) / 2)) ∧
    (w x * (|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 1) / 2)) * ‖∇ η x‖ ≤
      γ / ((N : ℝ) - 1) * M ^ 2 * |f'| ^ (2 * q - 2) * w x ^ q * η x +
      w x ^ 2 * η x +
      (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2 * (η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4) ∧
    (√(N : ℝ) * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm ≤
      w x ^ 2 * η x + ((N : ℝ) / 4) * (η x) ^ (-1 : ℝ) *
        (fderiv ℝ (∇ η) x).hilbertSchmidtNorm ^ 2) := by
  intro w f' f'' v₁₁ A₀ B₀ C₀
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hw_ne : w x ≠ 0 := hw_pos.ne'
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hL0 := lem_L_wueta hM hγ (α := 0) hu_pos hf_c3 hf'_ne hv_c3 huv hpde
    hη_c2 hη_pos.le hw_pos
  dsimp only at hL0
  have hu_pow0 : ∀ y, u y ^ (0 : ℝ) = 1 := fun y ↦ Real.rpow_zero (u y)
  have hu_pow1 : u x ^ ((1 : ℝ) - 0) = u x := by rw [sub_zero, Real.rpow_one]
  have hL_div : w x ^ (1 - γ) * ellipticOp (driftVec M q 0 f v) (fun y ↦ w y ^ γ * η y) x ≤
      γ * (-((γ - 1) * (w x)⁻¹ * ‖∇ w x‖ ^ 2) - 2 * hessNorm v x ^ 2 +
        (2 * p + 2 * (f'' * u x / f' ^ 2)) * u x ^ (p - 1) * w x +
        2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2) * η x -
      2 * γ * M * (q - 1) * |f'| ^ (q - 2) * f'' * w x ^ ((q + 2) / 2) * η x -
      2 * γ * ⟪∇ w x, ∇ η x⟫_ℝ +
      w x * (|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 1) / 2) +
        2 * |f'' / f'| * w x ^ ((1 : ℝ) / 2)) * ‖∇ η x‖ +
      √(N : ℝ) * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm := by
    simp only [hu_pow0, one_mul, hu_pow1, zero_div, add_zero, zero_mul, mul_zero, zero_add] at hL0
    have hL0' : u x * w x ^ (1 - γ) *
        ellipticOp (driftVec M q 0 f v) (fun y ↦ w y ^ γ * η y) x ≤
        γ * u x * (-((γ - 1) * (w x)⁻¹ * ‖∇ w x‖ ^ 2) - 2 * hessNorm v x ^ 2 +
          (2 * p + 2 * (f'' * u x / f' ^ 2)) * u x ^ (p - 1) * w x +
          2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2) * η x -
        γ * M * (q - 1) * (2 * |f'| ^ (q - 2) * f'' * u x) * w x ^ ((q + 2) / 2) * η x -
        2 * γ * u x * ⟪∇ w x, ∇ η x⟫_ℝ +
        u x * w x * (|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 1) / 2) +
          2 * |f'' / f'| * w x ^ ((1 : ℝ) / 2)) * ‖∇ η x‖ +
        √(N : ℝ) * u x * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm := by
      simpa only [mul_assoc] using hL0
    have hmul_le : u x * (w x ^ (1 - γ) *
        ellipticOp (driftVec M q 0 f v) (fun y ↦ w y ^ γ * η y) x) ≤
        u x * (γ * (-((γ - 1) * (w x)⁻¹ * ‖∇ w x‖ ^ 2) - 2 * hessNorm v x ^ 2 +
          (2 * p + 2 * (f'' * u x / f' ^ 2)) * u x ^ (p - 1) * w x +
          2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2) * η x -
        2 * γ * M * (q - 1) * |f'| ^ (q - 2) * f'' * w x ^ ((q + 2) / 2) * η x -
        2 * γ * ⟪∇ w x, ∇ η x⟫_ℝ +
        w x * (|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 1) / 2) +
          2 * |f'' / f'| * w x ^ ((1 : ℝ) / 2)) * ‖∇ η x‖ +
        √(N : ℝ) * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm) := by
      linarith [hL0']
    exact (mul_le_mul_iff_of_pos_left hu_pos).1 hmul_le
  have hgradv_ne : ∇ v x ≠ 0 := by
    intro h0; have : w x = 0 := by simp [w, h0]
    linarith
  let e₀ : EuclideanSpace ℝ (Fin N) := ‖∇ v x‖⁻¹ • ∇ v x
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hgradv_ne)]
  have hN_pos : 0 < N := by omega
  let s₀ : Set (Fin N) := {⟨0, hN_pos⟩}
  let vec0 : Fin N → EuclideanSpace ℝ (Fin N) := fun i ↦ if i = ⟨0, hN_pos⟩ then e₀ else 0
  have hs₀_orth : Orthonormal ℝ (s₀.domRestrict vec0) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [s₀, Set.mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp [vec0, he₀_norm]
  obtain ⟨e, he0⟩ := hs₀_orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have he₀_eq : e ⟨0, hN_pos⟩ = e₀ := he0 ⟨0, hN_pos⟩ (Set.mem_singleton _)
  let vij : Fin N → Fin N → ℝ := fun i j ↦ ⟪fderiv ℝ (∇ v) x (e i), e j⟫_ℝ
  have hv₁₁_eq : v₁₁ = vij ⟨0, hN_pos⟩ ⟨0, hN_pos⟩ := by
    dsimp only [v₁₁, vij]; rw [he₀_eq]
  let rest : Finset (Fin N) := Finset.univ.erase ⟨0, hN_pos⟩
  have hinner_wej : ∀ j : Fin N, ⟪∇ w x, e j⟫_ℝ = 2 * ‖∇ v x‖ * vij j ⟨0, hN_pos⟩ := fun j ↦ by
    have hgrad_diff : DifferentiableAt ℝ (∇ v) x :=
      (hv_c3.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hfd_w : fderiv ℝ w x (e j) = 2 * ⟪fderiv ℝ (∇ v) x (e j), ∇ v x⟫_ℝ := by
      have heq : w = fun y ↦ ‖∇ v y‖ ^ 2 := rfl
      rw [heq, (hgrad_diff.hasFDerivAt.norm_sq).fderiv]
      simp
    have hgradv_smul : ∇ v x = ‖∇ v x‖ • e ⟨0, hN_pos⟩ := by
      rw [he₀_eq]
      simp [e₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hgradv_ne)]
    rw [inner_gradient_left, hfd_w]
    conv_lhs => rw [hgradv_smul, real_inner_smul_right]
    dsimp only [vij]; ring
  have hv₁₁_sq_le : 4 * v₁₁ ^ 2 ≤ (w x)⁻¹ * ‖∇ w x‖ ^ 2 := by
    have hinner_we₀ : ⟪∇ w x, e₀⟫_ℝ = 2 * ‖∇ v x‖ * v₁₁ := by
      rw [← he₀_eq, hinner_wej ⟨0, hN_pos⟩, hv₁₁_eq]
    have hcs : |2 * ‖∇ v x‖ * v₁₁| ≤ ‖∇ w x‖ := by
      rw [← hinner_we₀]
      simpa [he₀_norm] using abs_real_inner_le_norm (∇ w x) e₀
    have hsq : 4 * w x * v₁₁ ^ 2 ≤ ‖∇ w x‖ ^ 2 := by
      calc 4 * w x * v₁₁ ^ 2 = (2 * ‖∇ v x‖ * v₁₁) ^ 2 := by simp [w]; ring
        _ = |2 * ‖∇ v x‖ * v₁₁| ^ 2 := (sq_abs _).symm
        _ ≤ ‖∇ w x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    calc 4 * v₁₁ ^ 2 = (w x)⁻¹ * (4 * w x * v₁₁ ^ 2) := by field_simp [hw_ne]
      _ ≤ (w x)⁻¹ * ‖∇ w x‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hw_pos.le)
  have hhess_ge_full : hessNorm v x ^ 2 ≥
      v₁₁ ^ 2 + ((N : ℝ) - 1)⁻¹ * ((-Δ v x) + v₁₁) ^ 2 +
        ∑ j ∈ rest, vij j ⟨0, hN_pos⟩ ^ 2 := by
    have hparseval : ∀ j : Fin N,
        ‖fderiv ℝ (∇ v) x (e j)‖ ^ 2 = ∑ i : Fin N, vij j i ^ 2 := fun j ↦ by
      rw [← e.sum_sq_inner_right (fderiv ℝ (∇ v) x (e j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm]
    have hdiag_and_off : v₁₁ ^ 2 + ∑ j ∈ rest, vij j ⟨0, hN_pos⟩ ^ 2 +
        ∑ j ∈ rest, vij j j ^ 2 ≤ hessNorm v x ^ 2 := by
      rw [hessNorm_sq_eq_sum_basis e]
      have hterm0 : v₁₁ ^ 2 ≤ ‖fderiv ℝ (∇ v) x (e ⟨0, hN_pos⟩)‖ ^ 2 := by
        rw [hparseval ⟨0, hN_pos⟩, hv₁₁_eq]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ _)
      have hterm_rest : ∀ j ∈ rest,
          vij j ⟨0, hN_pos⟩ ^ 2 + vij j j ^ 2 ≤ ‖fderiv ℝ (∇ v) x (e j)‖ ^ 2 := fun j hj ↦ by
        rw [hparseval j]
        have hj_ne : j ≠ ⟨0, hN_pos⟩ := Finset.ne_of_mem_erase hj
        have hsub_s : ({⟨0, hN_pos⟩, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
        calc vij j ⟨0, hN_pos⟩ ^ 2 + vij j j ^ 2
            = ∑ i ∈ ({⟨0, hN_pos⟩, j} : Finset (Fin N)), vij j i ^ 2 := by
                rw [Finset.sum_pair hj_ne.symm]
          _ ≤ ∑ i : Fin N, vij j i ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_s fun i _ _ ↦ sq_nonneg _
      have hsum_rest := Finset.sum_le_sum hterm_rest
      rw [Finset.sum_add_distrib] at hsum_rest
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hN_pos⟩)]
      linarith
    have hcard_rest : (rest.card : ℝ) = (N : ℝ) - 1 := by
      have : rest.card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      rw [this, Nat.cast_sub (by omega), Nat.cast_one]
    have hcheb : (∑ j ∈ rest, vij j j) ^ 2 ≤ ((N : ℝ) - 1) * ∑ j ∈ rest, vij j j ^ 2 := by
      simpa only [hcard_rest] using sq_sum_le_card_mul_sum_sq (s := rest) (f := fun j ↦ vij j j)
    have htrace_Δ : Δ v x = v₁₁ + ∑ j ∈ rest, vij j j := by
      have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ v) x :=
        (hv_c3.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hdiff_fd]
      have hterm_eq : ∀ j : Fin N, fderiv ℝ (fun y ↦ fderiv ℝ v y (e j)) x (e j) = vij j j :=
        fun j ↦ by
          have hc : fderiv ℝ (fun y ↦ fderiv ℝ v y (e j)) x (e j) =
              fderiv ℝ (fderiv ℝ v) x (e j) (e j) := by
            rw [fderiv_clm_apply hdiff_fd (differentiableAt_const (e j))]; simp
          rw [hc, ← TauCeti.PDE.inner_fderiv_gradient_eq]
      simp_rw [hterm_eq]
      rw [hv₁₁_eq, add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    have hrest_sq : (∑ j ∈ rest, vij j j) ^ 2 = ((-Δ v x) + v₁₁) ^ 2 := by
      have : ∑ j ∈ rest, vij j j = -((-Δ v x) + v₁₁) := by linarith [htrace_Δ]
      rw [this, neg_sq]
    have hrest_ge : ((N : ℝ) - 1)⁻¹ * ((-Δ v x) + v₁₁) ^ 2 ≤ ∑ j ∈ rest, vij j j ^ 2 := by
      rw [← hrest_sq]
      exact (inv_mul_le_iff₀ hN1_pos).2 hcheb
    linarith [hdiag_and_off, hrest_ge]
  have hy_gradw_one : -2 * (∑ j ∈ rest, vij j ⟨0, hN_pos⟩ ^ 2) * η x - 2 * ⟪∇ w x, ∇ η x⟫_ℝ ≤
      2 * ((N : ℝ) - 1)⁻¹ * v₁₁ ^ 2 * η x + w x ^ 2 * η x +
        ((N : ℝ) - 1) ^ 2 * (η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 := by
    have hsqrt_w : √(w x) = ‖∇ v x‖ := Real.sqrt_sq (norm_nonneg _)
    have hgw_inner : ⟪∇ w x, ∇ η x⟫_ℝ =
        2 * √(w x) * v₁₁ * ⟪∇ η x, e ⟨0, hN_pos⟩⟫_ℝ +
          ∑ j ∈ rest, 2 * √(w x) * vij j ⟨0, hN_pos⟩ * ⟪∇ η x, e j⟫_ℝ := by
      rw [← e.sum_inner_mul_inner (∇ w x) (∇ η x)]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hN_pos⟩)]
      have hterm_eq : ∀ j : Fin N, ⟪∇ w x, e j⟫_ℝ * ⟪e j, ∇ η x⟫_ℝ =
          2 * √(w x) * vij j ⟨0, hN_pos⟩ * ⟪∇ η x, e j⟫_ℝ := fun j ↦ by
        rw [hinner_wej j, ← hsqrt_w, real_inner_comm (e j) (∇ η x)]
      simp_rw [hterm_eq, ← hv₁₁_eq, rest]
    have hsum_gη : ⟪∇ η x, e ⟨0, hN_pos⟩⟫_ℝ ^ 2 + ∑ j ∈ rest, ⟪∇ η x, e j⟫_ℝ ^ 2 =
        ∑ j : Fin N, ⟪∇ η x, e j⟫_ℝ ^ 2 := by
      rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    have hparseval_η : ∑ j : Fin N, ⟪∇ η x, e j⟫_ℝ ^ 2 = ‖∇ η x‖ ^ 2 := by
      simpa only [real_inner_comm] using e.sum_sq_inner_right (∇ η x)
    have hy1 := young_grad_w_eta_one hN hw_pos.le hη_pos (w₀ := w x) (v₁₁ := v₁₁)
      (vij0 := fun j ↦ vij j ⟨0, hN_pos⟩) (gη := fun j ↦ ⟪∇ η x, e j⟫_ℝ) hsum_gη
    rw [hparseval_η, pow_two ‖∇ η x‖, ← pow_mul, show (2 * 2 : ℕ) = 4 by rfl] at hy1
    linarith [hy1, hgw_inner]
  have hnegΔv : -Δ v x = -((-f (v x)) ^ p / f') -
      M * (|f'| ^ q / f') * w x ^ (q / 2) + (f'' / f') * w x :=
    neg_laplacian_transformed_eq (hf_c3.of_le (by norm_num)) hf'_ne
      (hv_c3.of_le (by norm_num)) huv hpde.self_of_nhds
  have hnegΔv_sq : ((-Δ v x) + v₁₁) ^ 2 ≥
      (1 - γ ^ (-((1 : ℝ) / 2))) * A₀ ^ 2 + (1 - γ ^ (-((1 : ℝ) / 2))) * B₀ ^ 2 +
      (1 - γ ^ (-((1 : ℝ) / 2))) * C₀ ^ 2 +
      2 * A₀ * C₀ + 2 * B₀ * C₀ + (1 - 3 * γ ^ ((1 : ℝ) / 2)) * v₁₁ ^ 2 := by
    have hΔ_eq : (-Δ v x) + v₁₁ = -(A₀ + B₀ + C₀ - v₁₁) := by
      dsimp only [A₀, B₀, C₀]; linarith [hnegΔv]
    have hAB_nn : 0 ≤ 2 * A₀ * B₀ := by
      have hfp_nn : 0 ≤ (-f (v x)) ^ p := Real.rpow_nonneg (by linarith [huv.eq_of_nhds]) _
      have hf'2_nn : 0 ≤ f' ^ 2 := sq_nonneg _
      dsimp only [A₀, B₀]
      calc 0 ≤ 2 * M * (-f (v x)) ^ p * (|f'| ^ q / f' ^ 2) * w x ^ (q / 2) := by positivity
        _ = 2 * ((-f (v x)) ^ p / f') * (M * (|f'| ^ q / f') * w x ^ (q / 2)) := by
            field_simp [hf'_ne]
    have hyoung : ∀ X : ℝ,
        2 * v₁₁ * X ≤ γ ^ (-((1 : ℝ) / 2)) * X ^ 2 + γ ^ ((1 : ℝ) / 2) * v₁₁ ^ 2 :=
      fun X ↦ two_mul_le_rpow_half_sq hγ_pos
    rw [hΔ_eq, neg_sq]
    have hexp : (A₀ + B₀ + C₀ - v₁₁) ^ 2 =
        A₀ ^ 2 + B₀ ^ 2 + C₀ ^ 2 + 2 * A₀ * B₀ + 2 * A₀ * C₀ + 2 * B₀ * C₀ + v₁₁ ^ 2 -
        2 * v₁₁ * A₀ - 2 * v₁₁ * B₀ - 2 * v₁₁ * C₀ := by ring
    linarith [hyoung A₀, hyoung B₀, hyoung C₀, hAB_nn]
  have hA₀_sq : A₀ ^ 2 = (-f (v x)) ^ (2 * p) / f' ^ 2 := by
    dsimp only [A₀]
    rw [div_pow, ← Real.rpow_natCast ((-f (v x)) ^ p) 2,
      ← Real.rpow_mul (by linarith [huv.eq_of_nhds])]
    congr 1; ring_nf
  have hB₀_sq : B₀ ^ 2 = M ^ 2 * |f'| ^ (2 * q - 2) * w x ^ q := by
    dsimp only [B₀]
    have hq_f : (|f'| ^ q / f') ^ 2 = |f'| ^ (2 * q - 2) := by
      rw [div_pow, ← sq_abs f', ← Real.rpow_natCast (|f'| ^ q) 2,
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_natCast |f'| 2,
        div_eq_mul_inv, ← Real.rpow_neg (abs_nonneg _), ← Real.rpow_add (abs_pos.2 hf'_ne)]
      congr 1; push_cast; ring
    have hq_w : (w x ^ (q / 2)) ^ 2 = w x ^ q := by
      rw [← Real.rpow_natCast (w x ^ (q / 2)) 2, ← Real.rpow_mul hw_pos.le]
      congr 1; push_cast; ring
    calc (M * (|f'| ^ q / f') * w x ^ (q / 2)) ^ 2
        = M ^ 2 * (|f'| ^ q / f') ^ 2 * (w x ^ (q / 2)) ^ 2 := by ring
      _ = _ := by rw [hq_f, hq_w]
  have hC₀_sq : C₀ ^ 2 = (f'' / f') ^ 2 * w x ^ 2 := by dsimp only [C₀]; ring
  have hAC : 2 * A₀ * C₀ = -2 * (f'' * u x / f' ^ 2) * u x ^ (p - 1) * w x := by
    have hfp : (-f (v x)) ^ p = u x * u x ^ (p - 1) := by
      rw [← huv.eq_of_nhds]
      conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hu_pos, Real.rpow_one]
    dsimp only [A₀, C₀]
    rw [hfp]; field_simp [hf'_ne]
  have hBC : 2 * B₀ * C₀ = -2 * M * |f'| ^ (q - 2) * f'' * w x ^ ((q + 2) / 2) := by
    have hf'_div : |f'| ^ q / f' ^ 2 = |f'| ^ (q - 2) := by
      rw [← sq_abs f', ← Real.rpow_natCast |f'| 2, div_eq_mul_inv,
        ← Real.rpow_neg (abs_nonneg _), ← Real.rpow_add (abs_pos.2 hf'_ne)]
      congr 1
    have hw_q2 : w x ^ (q / 2) * w x = w x ^ ((q + 2) / 2) := by
      rw [show (q + 2) / 2 = q / 2 + 1 by ring, Real.rpow_add hw_pos, Real.rpow_one]
    dsimp only [B₀, C₀]
    calc 2 * (M * (|f'| ^ q / f') * w x ^ (q / 2)) * (-(f'' / f') * w x)
        = -2 * M * (|f'| ^ q / f' ^ 2) * f'' * (w x ^ (q / 2) * w x) := by ring
      _ = _ := by rw [hf'_div, hw_q2]
  have hy_q : w x * (|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 1) / 2)) * ‖∇ η x‖ ≤
      γ / ((N : ℝ) - 1) * M ^ 2 * |f'| ^ (2 * q - 2) * w x ^ q * η x +
      w x ^ 2 * η x +
      (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2 * (η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 :=
    young_q_grad_eta hN hM hγ_pos hf'_ne hw_pos hη_pos
  have hy_D2 : √(N : ℝ) * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm ≤
      w x ^ 2 * η x + ((N : ℝ) / 4) * (η x) ^ (-1 : ℝ) *
        (fderiv ℝ (∇ η) x).hilbertSchmidtNorm ^ 2 :=
    young_hs_eta hη_pos
  have hw_32 : w x * (2 * |f'' / f'| * w x ^ ((1 : ℝ) / 2)) * ‖∇ η x‖ =
      2 * |f'' / f'| * w x ^ ((3 : ℝ) / 2) * ‖∇ η x‖ := by
    have h32 : w x * w x ^ ((1 : ℝ) / 2) = w x ^ ((3 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by ring, Real.rpow_add hw_pos, Real.rpow_one]
    calc w x * (2 * |f'' / f'| * w x ^ ((1 : ℝ) / 2)) * ‖∇ η x‖
        = 2 * |f'' / f'| * (w x * w x ^ ((1 : ℝ) / 2)) * ‖∇ η x‖ := by ring
      _ = _ := by rw [h32]
  have hL_div' : w x ^ (1 - γ) * ellipticOp (driftVec M q 0 f v) (fun y ↦ w y ^ γ * η y) x ≤
      γ * (-((γ - 1) * (w x)⁻¹ * ‖∇ w x‖ ^ 2) - 2 * hessNorm v x ^ 2 +
        (2 * p + 2 * (f'' * u x / f' ^ 2)) * u x ^ (p - 1) * w x +
        2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2) * η x -
      2 * γ * M * (q - 1) * |f'| ^ (q - 2) * f'' * w x ^ ((q + 2) / 2) * η x -
      2 * γ * ⟪∇ w x, ∇ η x⟫_ℝ +
      w x * (|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 1) / 2)) * ‖∇ η x‖ +
      2 * |f'' / f'| * w x ^ ((3 : ℝ) / 2) * ‖∇ η x‖ +
      √(N : ℝ) * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm := by
    calc w x ^ (1 - γ) * ellipticOp (driftVec M q 0 f v) (fun y ↦ w y ^ γ * η y) x
        ≤ _ := hL_div
      _ = _ := by
          rw [mul_add (w x), add_mul _ _ ‖∇ η x‖, hw_32]
          ring
  refine ⟨hL_div', hv₁₁_sq_le, ⟨∑ j ∈ rest, vij j ⟨0, hN_pos⟩ ^ 2,
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, hhess_ge_full, hy_gradw_one⟩,
    hnegΔv_sq, hA₀_sq, hB₀_sq, hC₀_sq, hAC, hBC, hy_q, hy_D2⟩

private lemma lem_e1_gt_one {N : ℕ} (hN : 2 ≤ N) {q γ : ℝ} (hγ : 1 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M p : ℝ} (_ : 0 ≤ M) {f : ℝ → ℝ} {u v η : EuclideanSpace ℝ (Fin N) → ℝ}
        {x : EuclideanSpace ℝ (Fin N)},
        0 < u x → ContDiffAt ℝ 3 f (v x) → deriv f (v x) ≠ 0 → ContDiffAt ℝ 3 v x →
        (u =ᶠ[𝓝 x] fun y ↦ -f (v y)) →
        (∀ᶠ y in 𝓝 x, -Δ u y = u y ^ p + M * ‖∇ u y‖ ^ q) →
        ContDiffAt ℝ 2 η x → 0 < η x → 0 < ‖∇ v x‖ ^ 2 →
        let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2;
        let f' := deriv f (v x);
        let f'' := deriv (deriv f) (v x);
        let v₁₁ := ⟪fderiv ℝ (∇ v) x (‖∇ v x‖⁻¹ • ∇ v x), ‖∇ v x‖⁻¹ • ∇ v x⟫_ℝ;
        w x ^ (1 - γ) * ellipticOp (driftVec M q 0 f v) (fun y ↦ w y ^ γ * η y) x ≤
          γ * (-2 * (γ - 1) + 2 * (1 - (N : ℝ) + 3 * γ ^ ((1 : ℝ) / 2)) / ((N : ℝ) - 1)) *
              v₁₁ ^ 2 * η x +
            2 * γ * (p + ((N : ℝ) + 1) / ((N : ℝ) - 1) * (f'' * u x / f' ^ 2)) *
              u x ^ (p - 1) * w x * η x +
            2 * γ * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2 * η x -
            2 * γ * M * (q - ((N : ℝ) + 1) / ((N : ℝ) - 1)) * |f'| ^ (q - 2) * f'' *
              w x ^ ((q + 2) / 2) * η x -
            γ * (1 - 2 * γ ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1) *
              M ^ 2 * |f'| ^ (2 * q - 2) * w x ^ q * η x +
            (-(2 * γ * (1 - γ ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1)) * (f'' / f') ^ 2 + 3) *
              w x ^ 2 * η x -
            2 * γ * (1 - γ ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1) *
              ((-f (v x)) ^ (2 * p) / f' ^ 2) * η x +
            2 * |f'' / f'| * w x ^ ((3 : ℝ) / 2) * ‖∇ η x‖ +
            C * ((η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 +
              (η x) ^ (-1 : ℝ) * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm ^ 2) := by
  let C : ℝ := max ((γ / (γ - 1)) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / (8 * γ)) ^ 2 + 1)
    ((N : ℝ) / 4 + 1)
  refine ⟨C, by positivity, ?_⟩
  intro M p hM f u v η x hu_pos hf_c3 hf'_ne hv_c3 huv hpde hη_c2 hη_pos hw_pos
    w f' f'' v₁₁
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨hL_div', hv₁₁_sq_le, ⟨offdiag, hoff_nn, hhess_full, _⟩, hnegΔv_sq,
      hA₀_sq, hB₀_sq, hC₀_sq, hAC, hBC, hy_q, hy_D2⟩ :=
    lem_e1_prep hN hM hγ.le hu_pos hf_c3 hf'_ne hv_c3 huv hpde hη_c2 hη_pos hw_pos
  have hhess_ge : v₁₁ ^ 2 + ((N : ℝ) - 1)⁻¹ * ((-Δ v x) + v₁₁) ^ 2 ≤ hessNorm v x ^ 2 := by
    linarith [hhess_full, hoff_nn]
  have hy_gradw : -γ * (γ - 1) / 2 * (w x)⁻¹ * ‖∇ w x‖ ^ 2 * η x - 2 * γ * ⟪∇ w x, ∇ η x⟫_ℝ ≤
      w x ^ 2 * η x + (γ / (γ - 1)) ^ 2 * (η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 := by
    have hcs : -2 * γ * ⟪∇ w x, ∇ η x⟫_ℝ ≤ 2 * γ * ‖∇ w x‖ * ‖∇ η x‖ := by
      have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (⟪∇ w x, ∇ η x⟫_ℝ))
        (by positivity : 0 ≤ 2 * γ)
      have h2 := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (∇ w x) (∇ η x))
        (by positivity : 0 ≤ 2 * γ)
      linarith
    have hy := young_grad_w_eta hγ hw_pos hη_pos (norm_nonneg (∇ w x)) (norm_nonneg (∇ η x))
    linarith
  have hC_bound := lem_e1_c_bound (N := N) (q := q) (γ := γ)
    (g₂ := ‖∇ η x‖) (hs := (fderiv ℝ (∇ η) x).hilbertSchmidtNorm) hη_pos
  dsimp only at hC_bound
  exact lem_e1_finish hN hγ hη_pos hN1_pos hL_div' hv₁₁_sq_le hhess_ge hnegΔv_sq
    hA₀_sq hB₀_sq hC₀_sq hAC hBC hy_gradw hy_q hy_D2 hC_bound

private lemma lem_e1_eq_one {N : ℕ} (hN : 2 ≤ N) {q : ℝ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M p : ℝ} (_ : 0 ≤ M) {f : ℝ → ℝ} {u v η : EuclideanSpace ℝ (Fin N) → ℝ}
        {x : EuclideanSpace ℝ (Fin N)},
        0 < u x → ContDiffAt ℝ 3 f (v x) → deriv f (v x) ≠ 0 → ContDiffAt ℝ 3 v x →
        (u =ᶠ[𝓝 x] fun y ↦ -f (v y)) →
        (∀ᶠ y in 𝓝 x, -Δ u y = u y ^ p + M * ‖∇ u y‖ ^ q) →
        ContDiffAt ℝ 2 η x → 0 < η x → 0 < ‖∇ v x‖ ^ 2 →
        let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2;
        let f' := deriv f (v x);
        let f'' := deriv (deriv f) (v x);
        let v₁₁ := ⟪fderiv ℝ (∇ v) x (‖∇ v x‖⁻¹ • ∇ v x), ‖∇ v x‖⁻¹ • ∇ v x⟫_ℝ;
        w x ^ (1 - (1 : ℝ)) *
            ellipticOp (driftVec M q 0 f v) (fun y ↦ w y ^ (1 : ℝ) * η y) x ≤
          1 * (-2 * (1 - 1) + 2 * (1 - (N : ℝ) + 3 * (1 : ℝ) ^ ((1 : ℝ) / 2)) / ((N : ℝ) - 1)) *
              v₁₁ ^ 2 * η x +
            2 * 1 * (p + ((N : ℝ) + 1) / ((N : ℝ) - 1) * (f'' * u x / f' ^ 2)) *
              u x ^ (p - 1) * w x * η x +
            2 * 1 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2 * η x -
            2 * 1 * M * (q - ((N : ℝ) + 1) / ((N : ℝ) - 1)) * |f'| ^ (q - 2) * f'' *
              w x ^ ((q + 2) / 2) * η x -
            1 * (1 - 2 * (1 : ℝ) ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1) *
              M ^ 2 * |f'| ^ (2 * q - 2) * w x ^ q * η x +
            (-(2 * 1 * (1 - (1 : ℝ) ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1)) * (f'' / f') ^ 2 + 3) *
              w x ^ 2 * η x -
            2 * 1 * (1 - (1 : ℝ) ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1) *
              ((-f (v x)) ^ (2 * p) / f' ^ 2) * η x +
            2 * |f'' / f'| * w x ^ ((3 : ℝ) / 2) * ‖∇ η x‖ +
            C * ((η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 +
              (η x) ^ (-1 : ℝ) * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm ^ 2) := by
  let C : ℝ := max (((N : ℝ) - 1) ^ 2 + (((N : ℝ) - 1) * q ^ 2 / 8) ^ 2 + 1) ((N : ℝ) / 4 + 1)
  refine ⟨C, by positivity, ?_⟩
  intro M p hM f u v η x hu_pos hf_c3 hf'_ne hv_c3 huv hpde hη_c2 hη_pos hw_pos
    w f' f'' v₁₁
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  obtain ⟨hL_div', _, ⟨offdiag, _, hhess_full, hy_gradw_one⟩, hnegΔv_sq,
      _, _, _, hAC, hBC, hy_q, hy_D2⟩ :=
    lem_e1_prep hN hM le_rfl hu_pos hf_c3 hf'_ne hv_c3 huv hpde hη_c2 hη_pos hw_pos
  have hL_div1 : w x ^ (1 - (1 : ℝ)) * ellipticOp (driftVec M q 0 f v)
      (fun y ↦ w y ^ (1 : ℝ) * η y) x ≤
      (-2 * hessNorm v x ^ 2 +
        (2 * p + 2 * (f'' * u x / f' ^ 2)) * u x ^ (p - 1) * w x +
        2 * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2) * η x -
      2 * M * (q - 1) * |f'| ^ (q - 2) * f'' * w x ^ ((q + 2) / 2) * η x -
      2 * ⟪∇ w x, ∇ η x⟫_ℝ +
      w x * (|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 1) / 2)) * ‖∇ η x‖ +
      2 * |f'' / f'| * w x ^ ((3 : ℝ) / 2) * ‖∇ η x‖ +
      √(N : ℝ) * w x * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm :=
    hL_div'.trans_eq (by ring)
  have hnegΔv_sq1 : 2 * ((-f (v x)) ^ p / f') * (-(f'' / f') * w x) +
      2 * (M * (|f'| ^ q / f') * w x ^ (q / 2)) * (-(f'' / f') * w x) + (-2) * v₁₁ ^ 2 ≤
      ((-Δ v x) + v₁₁) ^ 2 := by
    simp only [Real.one_rpow, sub_self, zero_mul, zero_add] at hnegΔv_sq
    linarith [hnegΔv_sq]
  have hy_q1 : w x * (|q| * M * |f'| ^ (q - 1) * w x ^ ((q - 1) / 2)) * ‖∇ η x‖ ≤
      1 / ((N : ℝ) - 1) * M ^ 2 * |f'| ^ (2 * q - 2) * w x ^ q * η x +
      w x ^ 2 * η x +
      (((N : ℝ) - 1) * q ^ 2 / 8) ^ 2 * (η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 := by
    rw [mul_one] at hy_q
    exact hy_q
  have hC_bound_one := lem_e1_c_bound_one (N := N) (q := q)
    (g₂ := ‖∇ η x‖) (hs := (fderiv ℝ (∇ η) x).hilbertSchmidtNorm) hη_pos
  dsimp only at hC_bound_one
  exact lem_e1_finish_one hN hη_pos hN1_pos hL_div1 hhess_full hnegΔv_sq1 hAC hBC
    hy_gradw_one hy_q1 hy_D2 hC_bound_one

/-- **Lemma `lem:e1`** (TeX lines 677–687): orthogonal-frame differential inequality for
`w^{1-γ} L_0(w^γ η)` when `M ≥ 0`, `1 ≤ γ`, `2 ≤ N`, `η x > 0`, and `w x > 0`. -/
theorem lem_e1 {N : ℕ} (hN : 2 ≤ N) {q γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M p : ℝ} (_ : 0 ≤ M) {f : ℝ → ℝ} {u v η : EuclideanSpace ℝ (Fin N) → ℝ}
        {x : EuclideanSpace ℝ (Fin N)},
        0 < u x → ContDiffAt ℝ 3 f (v x) → deriv f (v x) ≠ 0 → ContDiffAt ℝ 3 v x →
        (u =ᶠ[𝓝 x] fun y ↦ -f (v y)) →
        (∀ᶠ y in 𝓝 x, -Δ u y = u y ^ p + M * ‖∇ u y‖ ^ q) →
        ContDiffAt ℝ 2 η x → 0 < η x → 0 < ‖∇ v x‖ ^ 2 →
        let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ‖∇ v y‖ ^ 2;
        let f' := deriv f (v x);
        let f'' := deriv (deriv f) (v x);
        let v₁₁ := ⟪fderiv ℝ (∇ v) x (‖∇ v x‖⁻¹ • ∇ v x), ‖∇ v x‖⁻¹ • ∇ v x⟫_ℝ;
        w x ^ (1 - γ) * ellipticOp (driftVec M q 0 f v) (fun y ↦ w y ^ γ * η y) x ≤
          γ * (-2 * (γ - 1) + 2 * (1 - (N : ℝ) + 3 * γ ^ ((1 : ℝ) / 2)) / ((N : ℝ) - 1)) *
              v₁₁ ^ 2 * η x +
            2 * γ * (p + ((N : ℝ) + 1) / ((N : ℝ) - 1) * (f'' * u x / f' ^ 2)) *
              u x ^ (p - 1) * w x * η x +
            2 * γ * deriv (fun s ↦ deriv (deriv f) s / deriv f s) (v x) * w x ^ 2 * η x -
            2 * γ * M * (q - ((N : ℝ) + 1) / ((N : ℝ) - 1)) * |f'| ^ (q - 2) * f'' *
              w x ^ ((q + 2) / 2) * η x -
            γ * (1 - 2 * γ ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1) *
              M ^ 2 * |f'| ^ (2 * q - 2) * w x ^ q * η x +
            (-(2 * γ * (1 - γ ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1)) * (f'' / f') ^ 2 + 3) *
              w x ^ 2 * η x -
            2 * γ * (1 - γ ^ (-((1 : ℝ) / 2))) / ((N : ℝ) - 1) *
              ((-f (v x)) ^ (2 * p) / f' ^ 2) * η x +
            2 * |f'' / f'| * w x ^ ((3 : ℝ) / 2) * ‖∇ η x‖ +
            C * ((η x) ^ (-3 : ℝ) * ‖∇ η x‖ ^ 4 +
              (η x) ^ (-1 : ℝ) * (fderiv ℝ (∇ η) x).hilbertSchmidtNorm ^ 2) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_gt
  · exact lem_e1_eq_one hN
  · exact lem_e1_gt_one hN hγ_gt

end OrthogonalFrameInequality

end Papers.arxiv_2609_13738
