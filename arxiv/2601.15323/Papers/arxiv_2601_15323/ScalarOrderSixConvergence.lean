module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos E. Cadenas R., Yorman J. Mendoza N,
   "A new iterative three-point method for solving systems of nonlinear equations",
   arXiv:2601.15323 (v1), https://arxiv.org/abs/2601.15323. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15323.ScalarOrderSixStages

import Mathlib.Tactic

/-!
# Scalar Order-6 Asymptotic Error Constant and Local Convergence on `ℝ`

Formalizes the 1D scalar order-6 error analysis of the Parhi--Gupta three-point iterative method
`scalarParhiGuptaStep` / `scalarParhiGuptaIter` around a simple root `α` (`f α = 0`,
`deriv f α ≠ 0`, `ContDiffOn ℝ 7 f (Metric.ball α r)` with `r > 0`).

In particular, we prove that the 5th-order error cancels identically in 1D and the exact
6th-order asymptotic error constant is `c₆ = a₂⁵ - 2 a₂³ a₃ - (5 / 4) a₂ a₃²`, where
`a_j = (j!)⁻¹ f^{(j)}(α) / f'(α)` are the normalized scalar Taylor coefficients.

## Main declarations

* `scalarParhiGuptaStep_sub_root_order6`:
  single-step remainder bound
  `|scalarParhiGuptaStep f x - α - scalarOrderSixCoeff f α * (x - α) ^ 6| ≤ C * |x - α| ^ 7`.
* `scalarParhiGuptaIter_hasErrorEquation_six`:
  local order-6 error equation
  `HasErrorEquation (scalarParhiGuptaIter f x₀) α 6 (scalarOrderSixOp f α)`.
* `scalarParhiGuptaIter_convergesOfOrder_six`:
  local order-6 convergence `ConvergesOfOrder (scalarParhiGuptaIter f x₀) α 6`.

## Source correspondence

* `ARTICULO_YORMAN__CARLOSARXIV.tex` (`arXiv:2601.15323v1`):
  - Section 1, eq. `\label{MetPG}` (lines 98–105): scalar order-6 Parhi--Gupta method.
  - Section 3, Theorem 1 (lines 166–350): order-6 convergence and 1D asymptotic error constant.

## Formalization notes

* See `Papers/arxiv_2601_15323/README.md` and `ScalarCounterexamples.lean`: in `arXiv:2601.15323v1`,
  Section 3, Theorem 1 (`ARTICULO_YORMAN__CARLOSARXIV.tex:169, 350`) prints
  `(9 A₃ A₂ + (4/3) A₂³ - (34/3) A₂ A₃ - (3/4) A₂³ A₃ - (2/3) A₄ - 6 A₃)(A₃ + (3/4) A₂² A₃)`
  as the 6th-order error-equation coefficient; in 1D (`paperStatedScalarCoeff6`) this simplifies to
  `(-(7/3) a₂ a₃ + (4/3) a₂³ - (3/4) a₂³ a₃ - (2/3) a₄ - 6 a₃)(a₃ + (3/4) a₂² a₃)`, whereas the
  true 1D coefficient proved here is `a₂⁵ - 2 a₂³ a₃ - (5 / 4) a₂ a₃²`.
-/

@[expose] public section

open scoped Topology Ring Nat
open Filter Set Metric Finset

namespace Papers.arxiv_2601_15323

section ScalarOrderSix

private lemma scalar_stage2_d1_order4_bound
    {a₂ a₃ a₄ a₅ K_d₁ C_d4 e d₁ : ℝ}
    (hKd1 : 0 ≤ K_d₁) (he1 : |e| ≤ 1)
    (hd1_sub6 : |d₁ - (1 + 2 * a₂ * (a₂ * e ^ 2 + (2 * a₃ - 2 * a₂ ^ 2) * e ^ 3 +
        (3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3) * e ^ 4 +
        (4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4) * e ^ 5) +
      3 * a₃ * (a₂ * e ^ 2 + (2 * a₃ - 2 * a₂ ^ 2) * e ^ 3) ^ 2)| ≤ K_d₁ * |e| ^ 6)
    (hCd4 : K_d₁ + 2 * |a₂| * (|3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3| +
        |4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4|) +
      3 * |a₃| * (|a₂| + |2 * a₃ - 2 * a₂ ^ 2|) ^ 2 ≤ C_d4) :
    |d₁ - (1 + 2 * a₂ ^ 2 * e ^ 2 + (4 * a₂ * a₃ - 4 * a₂ ^ 3) * e ^ 3)| ≤ C_d4 * |e| ^ 4 := by
  let Y₂ := a₂
  let Y₃ := 2 * a₃ - 2 * a₂ ^ 2
  let Y₄ := 3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3
  let Y₅ := 4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4
  let P_Y := Y₂ * e ^ 2 + Y₃ * e ^ 3 + Y₄ * e ^ 4 + Y₅ * e ^ 5
  have h0 : 0 ≤ |e| := abs_nonneg e
  have hp5_4 : |e| ^ 5 ≤ |e| ^ 4 := pow_le_pow_of_le_one h0 he1 (by decide)
  have hp6_5 : |e| ^ 6 ≤ |e| ^ 5 := pow_le_pow_of_le_one h0 he1 (by decide)
  have hd1_sub4 : |d₁ - (1 + 2 * a₂ * P_Y + 3 * a₃ * (Y₂ * e ^ 2 + Y₃ * e ^ 3) ^ 2)| ≤
      K_d₁ * |e| ^ 4 :=
    hd1_sub6.trans (mul_le_mul_of_nonneg_left (hp6_5.trans hp5_4) hKd1)
  have h45 : |Y₄ + Y₅ * e| ≤ |Y₄| + |Y₅| := by
    calc |Y₄ + Y₅ * e| ≤ |Y₄| + |Y₅| * |e| := by simpa [abs_mul] using abs_add_le Y₄ (Y₅ * e)
      _ ≤ |Y₄| + |Y₅| := by nlinarith only [he1, abs_nonneg Y₅]
  have h23 : |Y₂ + Y₃ * e| ≤ |Y₂| + |Y₃| := by
    calc |Y₂ + Y₃ * e| ≤ |Y₂| + |Y₃| * |e| := by simpa [abs_mul] using abs_add_le Y₂ (Y₃ * e)
      _ ≤ |Y₂| + |Y₃| := by nlinarith only [he1, abs_nonneg Y₃]
  have hsq23 : |Y₂ + Y₃ * e| ^ 2 ≤ (|Y₂| + |Y₃|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h23 2
  have ha : 2 * |a₂| * |Y₄ + Y₅ * e| ≤ 2 * |a₂| * (|Y₄| + |Y₅|) :=
    mul_le_mul_of_nonneg_left h45 (by positivity)
  have hb : 3 * |a₃| * |Y₂ + Y₃ * e| ^ 2 ≤ 3 * |a₃| * (|Y₂| + |Y₃|) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq23 (by positivity)
  have htr := abs_add_le (2 * a₂ * (Y₄ + Y₅ * e)) (3 * a₃ * (Y₂ + Y₃ * e) ^ 2)
  simp only [abs_mul, abs_pow, Nat.abs_ofNat] at htr
  have hmid : |2 * a₂ * (Y₄ + Y₅ * e) + 3 * a₃ * (Y₂ + Y₃ * e) ^ 2| ≤
      2 * |a₂| * (|Y₄| + |Y₅|) + 3 * |a₃| * (|Y₂| + |Y₃|) ^ 2 := by
    linarith only [htr, ha, hb]
  have htail : |e ^ 4 * (2 * a₂ * (Y₄ + Y₅ * e) + 3 * a₃ * (Y₂ + Y₃ * e) ^ 2)| ≤
      (2 * |a₂| * (|Y₄| + |Y₅|) + 3 * |a₃| * (|Y₂| + |Y₃|) ^ 2) * |e| ^ 4 := by
    rw [abs_mul, abs_pow]
    calc |e| ^ 4 * |2 * a₂ * (Y₄ + Y₅ * e) + 3 * a₃ * (Y₂ + Y₃ * e) ^ 2|
        ≤ |e| ^ 4 * (2 * |a₂| * (|Y₄| + |Y₅|) + 3 * |a₃| * (|Y₂| + |Y₃|) ^ 2) :=
          mul_le_mul_of_nonneg_left hmid (pow_nonneg h0 4)
      _ = _ := by ring
  have hsp : d₁ - (1 + 2 * a₂ ^ 2 * e ^ 2 + (4 * a₂ * a₃ - 4 * a₂ ^ 3) * e ^ 3) =
      (d₁ - (1 + 2 * a₂ * P_Y + 3 * a₃ * (Y₂ * e ^ 2 + Y₃ * e ^ 3) ^ 2)) +
      e ^ 4 * (2 * a₂ * (Y₄ + Y₅ * e) + 3 * a₃ * (Y₂ + Y₃ * e) ^ 2) := by
    dsimp only [P_Y, Y₂, Y₃]; ring
  rw [hsp]
  have htri := abs_add_le
    (d₁ - (1 + 2 * a₂ * P_Y + 3 * a₃ * (Y₂ * e ^ 2 + Y₃ * e ^ 3) ^ 2))
    (e ^ 4 * (2 * a₂ * (Y₄ + Y₅ * e) + 3 * a₃ * (Y₂ + Y₃ * e) ^ 2))
  calc |d₁ - (1 + 2 * a₂ * P_Y + 3 * a₃ * (Y₂ * e ^ 2 + Y₃ * e ^ 3) ^ 2) +
          e ^ 4 * (2 * a₂ * (Y₄ + Y₅ * e) + 3 * a₃ * (Y₂ + Y₃ * e) ^ 2)|
      ≤ (K_d₁ + 2 * |a₂| * (|Y₄| + |Y₅|) + 3 * |a₃| * (|Y₂| + |Y₃|) ^ 2) * |e| ^ 4 := by
          linarith only [hd1_sub4, htail, htri]
    _ ≤ C_d4 * |e| ^ 4 := mul_le_mul_of_nonneg_right hCd4 (pow_nonneg h0 4)

private lemma scalar_stage4_diff_half
    {C₁ C_y B_d e d₀ d₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hCy : 0 ≤ C_y) (he : 0 ≤ |e|)
    (hle : 3 * (C₁ * C_y) + C₁ ≤ 3 * B_d)
    (hBd_e : B_d * |e| ≤ 1 / 8)
    (hd0_1 : |d₀ - 1| ≤ C₁ * |e|)
    (hd1_1_e : |d₁ - 1| ≤ C₁ * C_y * |e|) :
    1 / 2 ≤ |3 * d₁ - d₀| := by
  have _ := hC₁; have _ := hCy
  have hsp : 3 * d₁ - d₀ = 2 + 3 * (d₁ - 1) - (d₀ - 1) := by ring
  have hc : (3 * (C₁ * C_y) + C₁) * |e| ≤ 1 / 2 := by
    calc (3 * (C₁ * C_y) + C₁) * |e|
        ≤ (3 * B_d) * |e| := mul_le_mul_of_nonneg_right hle he
      _ = 3 * (B_d * |e|) := mul_assoc 3 B_d |e|
      _ ≤ 3 * (1 / 8) := mul_le_mul_of_nonneg_left hBd_e (by norm_num : (0 : ℝ) ≤ 3)
      _ ≤ 1 / 2 := by norm_num
  have htri : |3 * (d₁ - 1) - (d₀ - 1)| ≤ 3 * |d₁ - 1| + |d₀ - 1| := by
    have h1 := abs_sub (3 * (d₁ - 1)) (d₀ - 1)
    rw [abs_mul, Nat.abs_ofNat] at h1
    exact h1
  have h2tri : |(2 : ℝ)| ≤ |3 * d₁ - d₀| + |3 * (d₁ - 1) - (d₀ - 1)| := by
    have h2eq : (2 : ℝ) = (3 * d₁ - d₀) + (-(3 * (d₁ - 1) - (d₀ - 1))) := by rw [hsp]; ring
    calc |(2 : ℝ)| = |(3 * d₁ - d₀) + (-(3 * (d₁ - 1) - (d₀ - 1)))| := by rw [← h2eq]
      _ ≤ |3 * d₁ - d₀| + |-(3 * (d₁ - 1) - (d₀ - 1))| := abs_add_le _ _
      _ = |3 * d₁ - d₀| + |3 * (d₁ - 1) - (d₀ - 1)| := by rw [abs_neg]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2tri
  have hlin : 3 * (C₁ * C_y * |e|) + C₁ * |e| = (3 * (C₁ * C_y) + C₁) * |e| := by ring
  linarith only [hc, hd0_1, hd1_1_e, htri, h2tri, hlin]

private lemma scalar_stage4_assemble
    {g : ℝ → ℝ} {a₂ a₃ a₄ a₅ a₆ C₁ C_y C_z K_d₁ K_z M_Z456 K_gz C_d4 K_4 B_d e y z : ℝ}
    (hC₁ : 0 ≤ C₁) (hCy : 0 ≤ C_y) (hKd1 : 0 ≤ K_d₁) (hKz : 0 ≤ K_z)
    (hKgz_nn : 0 ≤ K_gz) (hCd4_nn : 0 ≤ C_d4)
    (hMZ_def : M_Z456 = |a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3| +
      |(3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
        9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4| + |scalarStageZ6 a₂ a₃ a₄ a₅ a₆|)
    (hKgz_def : K_gz = (C₁ + |a₃| + |a₄| + |a₅|) * C_z ^ 3 + K_z +
      |a₂| * (K_z * (C_z + |(1 / 2 : ℝ) * a₃ + a₂ ^ 2| + M_Z456) +
        2 * |(1 / 2 : ℝ) * a₃ + a₂ ^ 2| * M_Z456 + M_Z456 ^ 2))
    (hCd4_def : C_d4 = C₁ + K_d₁ + 5 * |a₅| + 6 * |a₆| +
      2 * |a₂| * (|3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3| +
        |4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4|) +
      3 * |a₃| * (|a₂| + |2 * a₃ - 2 * a₂ ^ 2|) ^ 2)
    (hCz_def : C_z = |(1 / 2 : ℝ) * a₃ + a₂ ^ 2| +
      |a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3| +
      |(3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
        9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4| +
      |scalarStageZ6 a₂ a₃ a₄ a₅ a₆| + K_z + 1)
    (hK4_def : K_4 = scalarStage4Const a₂ a₃ a₄ a₅ (scalarStageZ6 a₂ a₃ a₄ a₅ a₆) C_d4 K_z K_gz)
    (he1 : |e| ≤ 1) (hd0_half : 1 / 2 ≤ |deriv g e|) (hBd_e : B_d * |e| ≤ 1 / 8)
    (hle_Bd : 3 * (C₁ * C_y) + C₁ ≤ 3 * B_d)
    (hd0_1 : |deriv g e - 1| ≤ C₁ * |e|)
    (hd0_4 : |deriv g e - (1 + 2 * a₂ * e + 3 * a₃ * e ^ 2 + 4 * a₄ * e ^ 3)| ≤ C₁ * |e| ^ 4)
    (hd1_1_e : |deriv g y - 1| ≤ C₁ * C_y * |e|)
    (hd1_sub6 : |deriv g y - (1 + 2 * a₂ * (a₂ * e ^ 2 + (2 * a₃ - 2 * a₂ ^ 2) * e ^ 3 +
        (3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3) * e ^ 4 +
        (4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4) * e ^ 5) +
      3 * a₃ * (a₂ * e ^ 2 + (2 * a₃ - 2 * a₂ ^ 2) * e ^ 3) ^ 2)| ≤ K_d₁ * |e| ^ 6)
    (hz_sub_raw : |z - (((1 / 2 : ℝ) * a₃ + a₂ ^ 2) * e ^ 3 +
      (a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3) * e ^ 4 +
      ((3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
        9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4) * e ^ 5 +
      scalarStageZ6 a₂ a₃ a₄ a₅ a₆ * e ^ 6)| ≤ K_z * |e| ^ 7)
    (hz_norm_raw : |z| ≤ C_z * |e| ^ 3)
    (hz1 : |z| ≤ 1)
    (hgz_6 : |g z - (z + a₂ * z ^ 2 + a₃ * z ^ 3 + a₄ * z ^ 4 + a₅ * z ^ 5)| ≤ C₁ * |z| ^ 6) :
    |z - (deriv g e + deriv g y) / (3 * deriv g y - deriv g e) * (g z / deriv g e) -
        (a₂ ^ 5 - 2 * a₂ ^ 3 * a₃ - (5 / 4 : ℝ) * a₂ * a₃ ^ 2) * e ^ 6| ≤
      K_4 * |e| ^ 7 := by
  have h0 : 0 ≤ |e| := abs_nonneg e
  have hz_norm_raw' : |z| ≤ (|(1 / 2 : ℝ) * a₃ + a₂ ^ 2| +
      |a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3| +
      |(3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
        9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4| +
      |scalarStageZ6 a₂ a₃ a₄ a₅ a₆| + K_z + 1) * |e| ^ 3 := by
    rwa [← hCz_def]
  have hgz_sub7 : |g z - (((1 / 2 : ℝ) * a₃ + a₂ ^ 2) * e ^ 3 +
      (a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3) * e ^ 4 +
      ((3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
        9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4) * e ^ 5 +
      (scalarStageZ6 a₂ a₃ a₄ a₅ a₆ + a₂ * ((1 / 2 : ℝ) * a₃ + a₂ ^ 2) ^ 2) * e ^ 6)| ≤
      K_gz * |e| ^ 7 := by
    rw [hKgz_def, hMZ_def, hCz_def]
    have h := scalar_stage4_gz_bound hC₁ hKz he1 hz1 hgz_6 hz_sub_raw hz_norm_raw'
    dsimp only at h
    exact h
  have hd0_4' : |deriv g e - (1 + 2 * a₂ * e + 3 * a₃ * e ^ 2 + 4 * a₄ * e ^ 3)| ≤
      C_d4 * |e| ^ 4 := by
    refine hd0_4.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0 4))
    rw [hCd4_def]
    have hrem : 0 ≤ K_d₁ + 5 * |a₅| + 6 * |a₆| +
        2 * |a₂| * (|3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3| +
          |4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4|) +
        3 * |a₃| * (|a₂| + |2 * a₃ - 2 * a₂ ^ 2|) ^ 2 := by positivity
    linarith only [hrem]
  have hd1_4' : |deriv g y - (1 + 2 * a₂ ^ 2 * e ^ 2 + (4 * a₂ * a₃ - 4 * a₂ ^ 3) * e ^ 3)| ≤
      C_d4 * |e| ^ 4 := by
    refine scalar_stage2_d1_order4_bound hKd1 he1 hd1_sub6 ?_
    rw [hCd4_def]
    have hrem : 0 ≤ C₁ + 5 * |a₅| + 6 * |a₆| := by positivity
    linarith only [hrem]
  have hdiff_half : 1 / 2 ≤ |3 * deriv g y - deriv g e| :=
    scalar_stage4_diff_half hC₁ hCy h0 hle_Bd hBd_e hd0_1 hd1_1_e
  rw [hK4_def]
  exact scalar_stage4_final_bound (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅)
    (Z₆ := scalarStageZ6 a₂ a₃ a₄ a₅ a₆) (e := e) (d₀ := deriv g e) (d₁ := deriv g y)
    (z := z) (g_z := g z) (C_d₁ := C_d4) (K_z := K_z) (K_gz := K_gz)
    hCd4_nn hKgz_nn he1 hd0_half hdiff_half hd0_4' hd1_4' hz_sub_raw hgz_sub7

private lemma scalarNormRes_step_sub_order6
    {g : ℝ → ℝ} {a₂ a₃ a₄ a₅ a₆ δ₁ C₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hC₁ : 0 ≤ C₁)
    (hb₁ : ∀ t ∈ Metric.ball (0 : ℝ) δ₁,
      |g t - t| ≤ C₁ * |t| ^ 2 ∧
      |g t - (t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5)| ≤ C₁ * |t| ^ 6 ∧
      |g t - (t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 + a₆ * t ^ 6)| ≤
        C₁ * |t| ^ 7 ∧
      |deriv g t - 1| ≤ C₁ * |t| ∧
      |deriv g t - (1 + 2 * a₂ * t + 3 * a₃ * t ^ 2 + 4 * a₄ * t ^ 3)| ≤ C₁ * |t| ^ 4 ∧
      |deriv g t - (1 + 2 * a₂ * t + 3 * a₃ * t ^ 2 + 4 * a₄ * t ^ 3 +
        5 * a₅ * t ^ 4 + 6 * a₆ * t ^ 5)| ≤ C₁ * |t| ^ 6) :
    ∃ δ > 0, δ ≤ δ₁ ∧ ∃ C ≥ 0,
      ∀ e ∈ Metric.ball (0 : ℝ) δ,
        e - g e / deriv g e ∈ Metric.ball (0 : ℝ) δ₁ ∧
        |scalarParhiGuptaStep g e -
          (a₂ ^ 5 - 2 * a₂ ^ 3 * a₃ - (5 / 4 : ℝ) * a₂ * a₃ ^ 2) * e ^ 6| ≤
          C * |e| ^ 7 := by
  let Y₂ := a₂
  let Y₃ := 2 * a₃ - 2 * a₂ ^ 2
  let Y₄ := 3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3
  let Y₅ := 4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4
  let Z₃ := (1 / 2 : ℝ) * a₃ + a₂ ^ 2
  let Z₄ := a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3
  let Z₅ := (3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
    9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4
  let Z₆ := scalarStageZ6 a₂ a₃ a₄ a₅ a₆
  obtain ⟨K_y, hKy, hKy_def⟩ :
      ∃ K_y, 0 ≤ K_y ∧ K_y = scalarStage1Const a₂ a₃ a₄ a₅ (C₁ + 6 * |a₆|) :=
    ⟨_, scalarStage1Const_nonneg (by positivity), rfl⟩
  let C_y := |Y₂| + |Y₃| + |Y₄| + |Y₅| + K_y + 1
  let M_Y := |Y₂| + |Y₃| + |Y₄| + |Y₅|
  let M_Y45 := |Y₄| + |Y₅|
  obtain ⟨K_d₁, hKd1, hKd1_def⟩ :
      ∃ K_d₁, 0 ≤ K_d₁ ∧
        K_d₁ = C₁ * C_y ^ 4 + 2 * |a₂| * K_y +
          3 * |a₃| * (K_y * (C_y + M_Y) + 2 * (|Y₂| + |Y₃|) * M_Y45 + M_Y45 ^ 2) +
          4 * |a₄| * C_y ^ 3 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K_z, hKz, hKz_def⟩ :
      ∃ K_z, 0 ≤ K_z ∧ K_z = scalarStage3Const a₂ a₃ a₄ a₅ a₆ (C₁ + |a₆| + K_d₁) :=
    ⟨_, scalarStage3Const_nonneg (by positivity), rfl⟩
  let C_z := |Z₃| + |Z₄| + |Z₅| + |Z₆| + K_z + 1
  obtain ⟨M_Z456, hMZ_nn, hMZ_def⟩ :
      ∃ M_Z456, 0 ≤ M_Z456 ∧
        M_Z456 = |a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3| +
          |(3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
            9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4| + |scalarStageZ6 a₂ a₃ a₄ a₅ a₆| :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K_gz, hKgz_nn, hKgz_def⟩ :
      ∃ K_gz, 0 ≤ K_gz ∧
        K_gz = (C₁ + |a₃| + |a₄| + |a₅|) * C_z ^ 3 + K_z +
          |a₂| * (K_z * (C_z + |(1 / 2 : ℝ) * a₃ + a₂ ^ 2| + M_Z456) +
            2 * |(1 / 2 : ℝ) * a₃ + a₂ ^ 2| * M_Z456 + M_Z456 ^ 2) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_d4, hCd4_nn, hCd4_def⟩ :
      ∃ C_d4, 0 ≤ C_d4 ∧
        C_d4 = C₁ + K_d₁ + 5 * |a₅| + 6 * |a₆| + 2 * |a₂| * M_Y45 +
          3 * |a₃| * (|a₂| + |2 * a₃ - 2 * a₂ ^ 2|) ^ 2 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K_4, hK4, hK4_def⟩ :
      ∃ K_4, 0 ≤ K_4 ∧ K_4 = scalarStage4Const a₂ a₃ a₄ a₅ Z₆ C_d4 K_z K_gz :=
    ⟨_, scalarStage4Const_nonneg hCd4_nn hKz hKgz_nn, rfl⟩
  let B_d := C₁ + C₁ * C_y + C_z + 2 * |a₂| + 3 * |a₃| + 4 * |a₄| + 5 * |a₅| + 6 * |a₆| + 1
  let δ : ℝ := min (min δ₁ 1) (min (1 / (8 * B_d)) (1 / ((C_y + C_z + 1) / δ₁ + 1)))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ zero_lt_one) (lt_min (by positivity) (by positivity))
  have hδ₁' : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨δ, hδ, hδ₁', K_4, hK4, fun e he ↦ ?_⟩
  have he_lt : |e| < δ := by simpa [mem_ball, dist_eq_norm] using he
  have he1 : |e| ≤ 1 := le_of_lt (lt_of_lt_of_le he_lt ((min_le_left _ _).trans (min_le_right _ _)))
  have he_δ₁ : e ∈ Metric.ball (0 : ℝ) δ₁ := Metric.ball_subset_ball hδ₁' he
  have h0 : 0 ≤ |e| := abs_nonneg e
  have hp2_e : |e| ^ 2 ≤ |e| := by rw [sq]; exact mul_le_of_le_one_right h0 he1
  have hp3_2 : |e| ^ 3 ≤ |e| ^ 2 := pow_le_pow_of_le_one h0 he1 (by decide)
  have hp4_3 : |e| ^ 4 ≤ |e| ^ 3 := pow_le_pow_of_le_one h0 he1 (by decide)
  have hp5_4 : |e| ^ 5 ≤ |e| ^ 4 := pow_le_pow_of_le_one h0 he1 (by decide)
  have hp6_5 : |e| ^ 6 ≤ |e| ^ 5 := pow_le_pow_of_le_one h0 he1 (by decide)
  have hp7_6 : |e| ^ 7 ≤ |e| ^ 6 := pow_le_pow_of_le_one h0 he1 (by decide)
  obtain ⟨_, _, hg₆, hd0_1, hd0_4, hd0_6⟩ := hb₁ e he_δ₁
  have hBd_e : B_d * |e| ≤ 1 / 8 := by
    have h1 : δ ≤ 1 / (8 * B_d) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith only [h1, he_lt, show 0 < B_d by positivity]
  have hd0_half : 1 / 2 ≤ |deriv g e| := by
    have hc : C₁ * |e| ≤ 1 / 8 := by
      have : C₁ ≤ B_d := by
        dsimp only [B_d]
        linarith only [abs_nonneg a₂, abs_nonneg a₃, abs_nonneg a₄, abs_nonneg a₅, abs_nonneg a₆,
          (show 0 ≤ C₁ * C_y by positivity), (show 0 ≤ C_z by positivity)]
      exact (mul_le_mul_of_nonneg_right this h0).trans hBd_e
    have hsub : |1 - deriv g e| ≤ C₁ * |e| := by rwa [abs_sub_comm]
    have h1tri : |(1 : ℝ)| ≤ |deriv g e| + |1 - deriv g e| := by
      have : (1 : ℝ) = deriv g e + (1 - deriv g e) := by ring
      calc |(1 : ℝ)| = |deriv g e + (1 - deriv g e)| := by rw [← this]
        _ ≤ |deriv g e| + |1 - deriv g e| := abs_add_le _ _
    rw [abs_one] at h1tri
    linarith only [hc, hsub, h1tri]
  -- Stage 1: `y = e - g e / deriv g e`
  let P_Y := Y₂ * e ^ 2 + Y₃ * e ^ 3 + Y₄ * e ^ 4 + Y₅ * e ^ 5
  have hg₅ : |g e - (e + a₂ * e ^ 2 + a₃ * e ^ 3 + a₄ * e ^ 4 + a₅ * e ^ 5)| ≤
      (C₁ + |a₆|) * |e| ^ 6 := by
    have hsp : g e - (e + a₂ * e ^ 2 + a₃ * e ^ 3 + a₄ * e ^ 4 + a₅ * e ^ 5) =
        (g e - (e + a₂ * e ^ 2 + a₃ * e ^ 3 + a₄ * e ^ 4 + a₅ * e ^ 5 + a₆ * e ^ 6)) +
          a₆ * e ^ 6 := by ring
    rw [hsp]
    calc _ ≤ C₁ * |e| ^ 7 + |a₆| * |e| ^ 6 :=
          (abs_add_le _ _).trans (add_le_add hg₆ (by rw [abs_mul, abs_pow]))
      _ ≤ (C₁ + |a₆|) * |e| ^ 6 := by nlinarith only [hp7_6, hC₁]
  have hd₅ : |deriv g e - (1 + 2 * a₂ * e + 3 * a₃ * e ^ 2 + 4 * a₄ * e ^ 3 + 5 * a₅ * e ^ 4)| ≤
      (C₁ + 6 * |a₆|) * |e| ^ 5 := by
    have hsp : deriv g e - (1 + 2 * a₂ * e + 3 * a₃ * e ^ 2 + 4 * a₄ * e ^ 3 + 5 * a₅ * e ^ 4) =
        (deriv g e - (1 + 2 * a₂ * e + 3 * a₃ * e ^ 2 + 4 * a₄ * e ^ 3 +
          5 * a₅ * e ^ 4 + 6 * a₆ * e ^ 5)) + 6 * a₆ * e ^ 5 := by ring
    rw [hsp]
    calc _ ≤ C₁ * |e| ^ 6 + 6 * |a₆| * |e| ^ 5 :=
          (abs_add_le _ _).trans (add_le_add hd0_6 (by simp [abs_mul, abs_pow]))
      _ ≤ (C₁ + 6 * |a₆|) * |e| ^ 5 := by nlinarith only [hp6_5, hC₁]
  have hy_sub := scalar_stage1_newton_bound (a₂ := a₂) (a₃ := a₃) (a₄ := a₄)
    (a₅ := a₅) (e := e) (g₀ := g e) (d₀ := deriv g e) (C := C₁ + 6 * |a₆|)
    (by positivity) he1 hd0_half
    (hg₅.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg a₆]) (by positivity))) hd₅
  set y : ℝ := e - g e / deriv g e
  have hPY_norm : |P_Y| ≤ M_Y * |e| ^ 2 := by
    dsimp only [P_Y, M_Y]
    have htri := (abs_add_le (Y₂ * e ^ 2 + Y₃ * e ^ 3 + Y₄ * e ^ 4) (Y₅ * e ^ 5)).trans
      (add_le_add ((abs_add_le (Y₂ * e ^ 2 + Y₃ * e ^ 3) (Y₄ * e ^ 4)).trans
        (add_le_add (abs_add_le (Y₂ * e ^ 2) (Y₃ * e ^ 3)) le_rfl)) le_rfl)
    simp only [abs_mul, abs_pow] at htri
    nlinarith only [htri, hp3_2, hp4_3, hp5_4, abs_nonneg Y₂, abs_nonneg Y₃, abs_nonneg Y₄,
      abs_nonneg Y₅]
  have hy_sub' : |y - P_Y| ≤ K_y * |e| ^ 6 := by
    rw [hKy_def]; dsimp only [P_Y, Y₂, Y₃, Y₄, Y₅]; exact hy_sub
  have hy_norm : |y| ≤ C_y * |e| ^ 2 := by
    calc |y| ≤ |y - P_Y| + |P_Y| := by simpa using abs_add_le (y - P_Y) P_Y
      _ ≤ K_y * |e| ^ 6 + M_Y * |e| ^ 2 := add_le_add hy_sub' hPY_norm
      _ ≤ C_y * |e| ^ 2 := by
          dsimp only [C_y, M_Y]
          nlinarith only [hp3_2, hp4_3, hp5_4, hp6_5, hKy, sq_nonneg |e|]
  have hball_bound : ∀ c : ℝ, 0 ≤ c → c ≤ C_y + C_z → c * |e| ^ 2 < δ₁ := by
    intro c hc hcle
    have h1 : δ ≤ 1 / ((C_y + C_z + 1) / δ₁ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have he2 : |e| ^ 2 ≤ δ := by nlinarith only [hp2_e, he_lt]
    have hmul : δ * ((C_y + C_z + 1) / δ₁ + 1) * δ₁ ≤ 1 * δ₁ :=
      mul_le_mul_of_nonneg_right h1 hδ₁.le
    have hdiv : δ * ((C_y + C_z + 1) / δ₁ + 1) * δ₁ = (C_y + C_z + 1 + δ₁) * δ := by
      field_simp [hδ₁.ne']
    rw [hdiv] at hmul
    nlinarith only [hmul, he2, hc, hcle, hδ₁, hδ, sq_nonneg |e|]
  have hy_δ₁ : y ∈ Metric.ball (0 : ℝ) δ₁ := by
    have hCy_le : C_y ≤ C_y + C_z := le_add_of_nonneg_right (by positivity)
    have hy_lt : |y| < δ₁ := lt_of_le_of_lt hy_norm (hball_bound C_y (by positivity) hCy_le)
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hy_lt
  refine ⟨hy_δ₁, ?_⟩
  -- Stage 2: `deriv g y`
  obtain ⟨_, _, _, hd1_1, hd1_4, _⟩ := hb₁ y hy_δ₁
  have hy_norm_raw : |y| ≤ (|a₂| + |2 * a₃ - 2 * a₂ ^ 2| + |3 * a₄ - 7 * a₂ * a₃ + 4 * a₂ ^ 3| +
      |4 * a₅ - 10 * a₂ * a₄ - 6 * a₃ ^ 2 + 20 * a₂ ^ 2 * a₃ - 8 * a₂ ^ 4| + K_y + 1) * |e| ^ 2 :=
    hy_norm
  have hd1_sub6 : |deriv g y - (1 + 2 * a₂ * P_Y + 3 * a₃ * (Y₂ * e ^ 2 + Y₃ * e ^ 3) ^ 2)| ≤
      K_d₁ * |e| ^ 6 := by
    rw [hKd1_def]
    exact scalar_stage2_d1_bound (by positivity) hKy he1 hd1_4 hy_sub' hy_norm_raw
  -- Stage 3: `z = e - 2 * g e / (deriv g e + deriv g y)`
  have hd1_1_e : |deriv g y - 1| ≤ C₁ * C_y * |e| := by
    calc |deriv g y - 1| ≤ C₁ * |y| := hd1_1
      _ ≤ C₁ * (C_y * |e| ^ 2) := by gcongr
      _ ≤ C₁ * C_y * |e| := by
        calc C₁ * (C_y * |e| ^ 2) = (C₁ * C_y) * |e| ^ 2 := by ring
          _ ≤ (C₁ * C_y) * |e| := mul_le_mul_of_nonneg_left hp2_e (by positivity)
  have hsum_one : 1 ≤ |deriv g e + deriv g y| := by
    have hsp : deriv g e + deriv g y = 2 + ((deriv g e - 1) + (deriv g y - 1)) := by ring
    have hc : (C₁ + C₁ * C_y) * |e| ≤ 1 / 8 := by
      have : C₁ + C₁ * C_y ≤ B_d := by
        dsimp only [B_d]
        linarith only [abs_nonneg a₂, abs_nonneg a₃, abs_nonneg a₄, abs_nonneg a₅, abs_nonneg a₆,
          (show 0 ≤ C_z by positivity)]
      exact (mul_le_mul_of_nonneg_right this h0).trans hBd_e
    have htri := abs_add_le (deriv g e - 1) (deriv g y - 1)
    have h2tri : |(2 : ℝ)| ≤ |deriv g e + deriv g y| + |(deriv g e - 1) + (deriv g y - 1)| := by
      have h2eq : (2 : ℝ) = (deriv g e + deriv g y) + (-((deriv g e - 1) + (deriv g y - 1))) := by
        rw [hsp]; ring
      calc |(2 : ℝ)| = |(deriv g e + deriv g y) + (-((deriv g e - 1) + (deriv g y - 1)))| := by
            rw [← h2eq]
        _ ≤ |deriv g e + deriv g y| + |-((deriv g e - 1) + (deriv g y - 1))| := abs_add_le _ _
        _ = |deriv g e + deriv g y| + |(deriv g e - 1) + (deriv g y - 1)| := by rw [abs_neg]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2tri
    linarith only [hc, hd0_1, hd1_1_e, htri, h2tri]
  have hz_sub := scalar_stage3_z_bound (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅)
    (a₆ := a₆) (e := e) (g₀ := g e) (d₀ := deriv g e) (d₁ := deriv g y)
    (C_d₁ := C₁ + |a₆| + K_d₁) (by positivity) he1 hsum_one
    (hg₆.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg a₆, hKd1]) (by positivity)))
    (hd0_6.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg a₆, hKd1]) (by positivity)))
    (hd1_sub6.trans
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg a₆, hKd1]) (by positivity)))
  set z : ℝ := e - 2 * g e / (deriv g e + deriv g y)
  let P_Z := Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5 + Z₆ * e ^ 6
  have hz_sub' : |z - P_Z| ≤ K_z * |e| ^ 7 := by
    rw [hKz_def]; dsimp only [P_Z, Z₃, Z₄, Z₅, Z₆]; exact hz_sub
  have hz_norm : |z| ≤ C_z * |e| ^ 3 := by
    have hPZ : |P_Z| ≤ (|Z₃| + |Z₄| + |Z₅| + |Z₆|) * |e| ^ 3 := by
      dsimp only [P_Z]
      have htri := (abs_add_le (Z₃ * e ^ 3 + Z₄ * e ^ 4 + Z₅ * e ^ 5) (Z₆ * e ^ 6)).trans
        (add_le_add ((abs_add_le (Z₃ * e ^ 3 + Z₄ * e ^ 4) (Z₅ * e ^ 5)).trans
          (add_le_add (abs_add_le (Z₃ * e ^ 3) (Z₄ * e ^ 4)) le_rfl)) le_rfl)
      simp only [abs_mul, abs_pow] at htri
      nlinarith only [htri, hp4_3, hp5_4, hp6_5, abs_nonneg Z₃, abs_nonneg Z₄, abs_nonneg Z₅,
        abs_nonneg Z₆]
    calc |z| ≤ |z - P_Z| + |P_Z| := by simpa using abs_add_le (z - P_Z) P_Z
      _ ≤ K_z * |e| ^ 7 + (|Z₃| + |Z₄| + |Z₅| + |Z₆|) * |e| ^ 3 := add_le_add hz_sub' hPZ
      _ ≤ C_z * |e| ^ 3 := by
          dsimp only [C_z]
          nlinarith only [hp4_3, hp5_4, hp6_5, hp7_6, hKz, pow_nonneg h0 3]
  have hz_δ₁ : z ∈ Metric.ball (0 : ℝ) δ₁ := by
    have hz2 : |z| ≤ C_z * |e| ^ 2 := by
      nlinarith only [hz_norm, hp3_2, show 0 ≤ C_z by positivity]
    have hCz_le : C_z ≤ C_y + C_z := le_add_of_nonneg_left (by positivity)
    have hz_lt : |z| < δ₁ := lt_of_le_of_lt hz2 (hball_bound C_z (by positivity) hCz_le)
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hz_lt
  -- Stage 4: `g z` and final quotient
  obtain ⟨_, hgz_6, _⟩ := hb₁ z hz_δ₁
  have hz1 : |z| ≤ 1 := by
    have hCz_le : C_z ≤ B_d := by
      dsimp only [B_d]
      linarith only [abs_nonneg a₂, abs_nonneg a₃, abs_nonneg a₄, abs_nonneg a₅, abs_nonneg a₆,
        (show 0 ≤ C₁ by positivity), (show 0 ≤ C₁ * C_y by positivity)]
    have hCz_e : C_z * |e| ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_right hCz_le h0).trans hBd_e
    calc |z| ≤ C_z * |e| ^ 3 := hz_norm
      _ = (C_z * |e|) * |e| ^ 2 := by ring
      _ ≤ (1 / 8) * 1 := mul_le_mul hCz_e (pow_le_one₀ h0 he1) (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  have hCy_nn : 0 ≤ C_y := by dsimp only [C_y]; positivity
  have hle_Bd : 3 * (C₁ * C_y) + C₁ ≤ 3 * B_d := by
    dsimp only [B_d]
    have hrem_nn : 0 ≤ C_z + 2 * |a₂| + 3 * |a₃| + 4 * |a₄| + 5 * |a₅| +
        6 * |a₆| + 1 := by positivity
    have hcy_nn : 0 ≤ C₁ * C_y := mul_nonneg hC₁ hCy_nn
    linarith only [hC₁, hrem_nn, hcy_nn]
  have hstep_eq : scalarParhiGuptaStep g e =
      z - (deriv g e + deriv g y) / (3 * deriv g y - deriv g e) * (g z / deriv g e) := by
    rw [scalarParhiGuptaStep_def]
    dsimp only
    change z - (g z / deriv g e) * ((deriv g e + deriv g y) / (3 * deriv g y - deriv g e)) = _
    rw [mul_comm (g z / deriv g e)]
  have hCz_def : C_z = |(1 / 2 : ℝ) * a₃ + a₂ ^ 2| +
      |a₄ + (3 / 2 : ℝ) * a₂ * a₃ - 3 * a₂ ^ 3| +
      |(3 / 2 : ℝ) * a₅ + 2 * a₂ * a₄ - (3 / 4 : ℝ) * a₃ ^ 2 -
        9 * a₂ ^ 2 * a₃ + 6 * a₂ ^ 4| +
      |scalarStageZ6 a₂ a₃ a₄ a₅ a₆| + K_z + 1 := rfl
  rw [hstep_eq]
  exact scalar_stage4_assemble hC₁ hCy_nn hKd1 hKz hKgz_nn hCd4_nn
    hMZ_def hKgz_def hCd4_def hCz_def hK4_def he1 hd0_half hBd_e
    hle_Bd hd0_1 hd0_4 hd1_1_e hd1_sub6 hz_sub' hz_norm hz1 hgz_6

/-- Single-step order-6 error bound for the scalar Parhi--Gupta three-point method around a
simple root `α` (`f α = 0`, `deriv f α ≠ 0`, `ContDiffOn ℝ 7 f (Metric.ball α r)`):
`|scalarParhiGuptaStep f x - α - scalarOrderSixCoeff f α * (x - α) ^ 6| ≤ C * |x - α| ^ 7`. -/
theorem scalarParhiGuptaStep_sub_root_order6
    {f : ℝ → ℝ} {α r : ℝ} (hr : 0 < r) (hα : f α = 0) (hdα : deriv f α ≠ 0)
    (hf : ContDiffOn ℝ 7 f (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧ ∃ C ≥ 0,
      ∀ x ∈ Metric.ball α δ,
        |scalarParhiGuptaStep f x - α - scalarOrderSixCoeff f α * (x - α) ^ 6| ≤
          C * |x - α| ^ 7 := by
  obtain ⟨δ₁, hδ₁, hδ₁r, C₁, hC₁, hb₁⟩ :=
    exists_ball_scalarNormRes_taylor hr hα hdα hf
  obtain ⟨δ, hδ, hδ_le, C, hC, hstep⟩ :=
    scalarNormRes_step_sub_order6 hδ₁ hC₁ hb₁
  refine ⟨δ, hδ, hδ_le.trans hδ₁r, C, hC, fun x hx ↦ ?_⟩
  set e : ℝ := x - α
  have hx_eq : x = α + e := by ring
  rw [hx_eq]
  have he_ball : e ∈ Metric.ball (0 : ℝ) δ := by
    simpa [e, mem_ball, dist_eq_norm] using hx
  obtain ⟨hy_δ₁, hbound⟩ := hstep e he_ball
  have hf₀ : DifferentiableAt ℝ f (α + e) := by
    have hx_r : α + e ∈ Metric.ball α r := by
      rw [← hx_eq]; exact Metric.ball_subset_ball (hδ_le.trans hδ₁r) hx
    exact (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hx_r)).differentiableAt (by norm_num)
  have hf₁ : DifferentiableAt ℝ f
      (α + (e - scalarNormRes f α e / deriv (scalarNormRes f α) e)) := by
    have hy_r : α + (e - scalarNormRes f α e / deriv (scalarNormRes f α) e) ∈ Metric.ball α r := by
      have hy_lt : |e - scalarNormRes f α e / deriv (scalarNormRes f α) e| < r :=
        lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hy_δ₁) hδ₁r
      simpa [mem_ball, dist_eq_norm] using hy_lt
    exact (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hy_r)).differentiableAt (by norm_num)
  rw [scalarParhiGuptaStep_add_root_sub_self hdα hf₀ hf₁]
  simpa only [scalarOrderSixCoeff_def, e] using hbound

/-- Local order-6 error equation for the scalar Parhi--Gupta three-point iteration near a simple
root `α` (`f α = 0`, `deriv f α ≠ 0`, `ContDiffOn ℝ 7 f (Metric.ball α r)`). -/
theorem scalarParhiGuptaIter_hasErrorEquation_six
    {f : ℝ → ℝ} {α r : ℝ} (hr : 0 < r) (hα : f α = 0) (hdα : deriv f α ≠ 0)
    (hf : ContDiffOn ℝ 7 f (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧
      ∀ x₀ ∈ Metric.ball α δ,
        HasErrorEquation (scalarParhiGuptaIter f x₀) α 6 (scalarOrderSixOp f α) := by
  obtain ⟨δ₀, hδ₀, hδ₀r, C, hC, hrem⟩ :=
    scalarParhiGuptaStep_sub_root_order6 hr hα hdα hf
  let δ₁ : ℝ := min δ₀ 1
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ zero_lt_one
  have hstep6 : ∀ x ∈ Metric.ball α δ₁,
      ‖scalarParhiGuptaStep f x - α‖ ≤ (|scalarOrderSixCoeff f α| + C) * ‖x - α‖ ^ 6 := by
    intro x hx
    have hx₀ : x ∈ Metric.ball α δ₀ := Metric.ball_subset_ball (min_le_left _ _) hx
    have hx_one : |x - α| ≤ 1 := by
      have : |x - α| < δ₁ := by simpa [mem_ball, dist_eq_norm] using hx
      linarith [min_le_right δ₀ 1]
    have hpow7 : |x - α| ^ 7 ≤ |x - α| ^ 6 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hx_one
    rw [Real.norm_eq_abs]
    calc |scalarParhiGuptaStep f x - α|
        = |(scalarParhiGuptaStep f x - α - scalarOrderSixCoeff f α * (x - α) ^ 6) +
            scalarOrderSixCoeff f α * (x - α) ^ 6| := by ring_nf
      _ ≤ |scalarParhiGuptaStep f x - α - scalarOrderSixCoeff f α * (x - α) ^ 6| +
            |scalarOrderSixCoeff f α * (x - α) ^ 6| := abs_add_le _ _
      _ ≤ C * |x - α| ^ 7 + |scalarOrderSixCoeff f α| * |x - α| ^ 6 := by
          rw [abs_mul, abs_pow]; exact add_le_add (hrem x hx₀) le_rfl
      _ ≤ C * |x - α| ^ 6 + |scalarOrderSixCoeff f α| * |x - α| ^ 6 :=
          add_le_add (mul_le_mul_of_nonneg_left hpow7 hC) le_rfl
      _ = (|scalarOrderSixCoeff f α| + C) * |x - α| ^ 6 := by ring
  obtain ⟨δ, hδ, hδ_le, hbasin⟩ :=
    exists_ball_fixedPointIter_tendsto_of_step_bound hδ₁ (by positivity) (by norm_num) hstep6
  refine ⟨δ, hδ, hδ_le.trans ((min_le_left _ _).trans hδ₀r), fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hmem, hlim⟩ := hbasin x₀ hx₀
  refine ⟨hlim, Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun k ↦ ?_)⟩
  have hk₀ : scalarParhiGuptaIter f x₀ k ∈ Metric.ball α δ₀ :=
    Metric.ball_subset_ball (hδ_le.trans (min_le_left _ _)) (hmem k)
  have hbound := hrem (scalarParhiGuptaIter f x₀ k) hk₀
  simp only [approxError_apply, scalarParhiGuptaIter_succ, scalarOrderSixOp_apply, Real.norm_eq_abs]
  convert hbound using 2
  rw [abs_of_nonneg (by positivity)]

/-- Local order-6 convergence of the scalar Parhi--Gupta three-point iteration near a simple root
`α` (`f α = 0`, `deriv f α ≠ 0`, `ContDiffOn ℝ 7 f (Metric.ball α r)`). -/
theorem scalarParhiGuptaIter_convergesOfOrder_six
    {f : ℝ → ℝ} {α r : ℝ} (hr : 0 < r) (hα : f α = 0) (hdα : deriv f α ≠ 0)
    (hf : ContDiffOn ℝ 7 f (Metric.ball α r)) :
    ∃ δ > 0, δ ≤ r ∧
      ∀ x₀ ∈ Metric.ball α δ,
        ConvergesOfOrder (scalarParhiGuptaIter f x₀) α 6 := by
  obtain ⟨δ, hδ, hδr, heq⟩ := scalarParhiGuptaIter_hasErrorEquation_six hr hα hdα hf
  exact ⟨δ, hδ, hδr, fun x₀ hx₀ ↦ (heq x₀ hx₀).convergesOfOrder⟩

end ScalarOrderSix

end Papers.arxiv_2601_15323
