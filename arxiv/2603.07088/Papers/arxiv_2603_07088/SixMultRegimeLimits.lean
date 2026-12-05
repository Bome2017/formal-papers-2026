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
public import Papers.arxiv_2603_07088.SixMultRegimes
public import Papers.arxiv_2603_07088.SixMultFactorization
public import Papers.arxiv_2603_07088.SixMultIntegrals
public import Papers.arxiv_2603_07088.SixMultRiemann

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Regime 1--3 Asymptotic Limits on Full and Modular Subgrids

This module establishes the Taylor deviation bounds and asymptotic product limits for Regimes 1--3,
the junction boundary factor `sixMultRegime2BdyProd`, and the $j = 0$ Regime 2 row on both the
full grid (`lem:2ndregime`, `lem:3rdregime`, `lem:4thregime`) and arbitrary step-$s$ modular
subgrids (for the subsampled theorem in `thr:6mult`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_07088.sixMultNatRatio`, `regime1ProdGrid`, `regime2ProdGrid`,
  `regime3ProdGrid`, `regime2Row0Prod`: grid-parametric ratio products
- `Papers.arxiv_2603_07088.tendsto_regime1ProdGrid_modGrid`,
  `Papers.arxiv_2603_07088.tendsto_regime1ProdGrid_modGridLt`,
  `Papers.arxiv_2603_07088.tendsto_sixMultRegime1Prod`: Regime 1 limit (`lem:2ndregime`)
- `Papers.arxiv_2603_07088.tendsto_regime2ProdGrid_modGrid`,
  `Papers.arxiv_2603_07088.tendsto_regime2ProdGrid_modGridLt`,
  `Papers.arxiv_2603_07088.tendsto_regime2Row0Prod`,
  `Papers.arxiv_2603_07088.tendsto_sixMultRegime2Prod`,
  `Papers.arxiv_2603_07088.tendsto_sixMultRegime2BdyProd`: Regime 2, $j = 0$ row, and boundary
  limits (`lem:3rdregime`)
- `Papers.arxiv_2603_07088.tendsto_regime3ProdGrid_modGrid`,
  `Papers.arxiv_2603_07088.tendsto_sixMultRegime3Prod_sq`: Regime 3 limit (`lem:4thregime`)

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Section 4: Regime 1--3 and subsampled modular-grid convergence

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. Grid-Parametric Ratio Products -/

/-- Pairwise squared Euclidean norm ratio $|B_r - B_s|^2 / |A_r - A_s|^2$ on `ℕ`-indexed
vertices. -/
noncomputable def sixMultNatRatio (k r s : ℕ) : ℝ :=
  ‖sixMultYNat k r - sixMultYNat k s‖ ^ 2 / ‖sixMultXNat k r - sixMultXNat k s‖ ^ 2

theorem sixMultNatRatio_def (k r s : ℕ) :
    sixMultNatRatio k r s =
      ‖sixMultYNat k r - sixMultYNat k s‖ ^ 2 / ‖sixMultXNat k r - sixMultXNat k s‖ ^ 2 := by
  rfl

/-- Grid-parametric Regime 1 product over $(i, j) \in S_1 \times S_2$. -/
noncomputable def regime1ProdGrid (S₁ S₂ : Finset ℕ) (k : ℕ) : ℝ :=
  ∏ i ∈ S₁, ∏ j ∈ S₂,
    sixMultNatRatio k (k - i) (k + j) * sixMultNatRatio k (2 * k - i) (2 * k + j)

theorem regime1ProdGrid_def (S₁ S₂ : Finset ℕ) (k : ℕ) :
    regime1ProdGrid S₁ S₂ k =
      ∏ i ∈ S₁, ∏ j ∈ S₂,
        sixMultNatRatio k (k - i) (k + j) * sixMultNatRatio k (2 * k - i) (2 * k + j) := by rfl

/-- Grid-parametric Regime 2 product over $(i, j) \in S_1 \times S_2$. -/
noncomputable def regime2ProdGrid (S₁ S₂ : Finset ℕ) (k : ℕ) : ℝ :=
  ∏ i ∈ S₁, ∏ j ∈ S₂,
    sixMultNatRatio k (k - i) (2 * k + j) * sixMultNatRatio k (2 * k - i) (3 * k + j)

theorem regime2ProdGrid_def (S₁ S₂ : Finset ℕ) (k : ℕ) :
    regime2ProdGrid S₁ S₂ k =
      ∏ i ∈ S₁, ∏ j ∈ S₂,
        sixMultNatRatio k (k - i) (2 * k + j) * sixMultNatRatio k (2 * k - i) (3 * k + j) := by rfl

/-- Grid-parametric Regime 3 product of squared-norm ratios over $(i, j) \in S \times S$. -/
noncomputable def regime3ProdGrid (S : Finset ℕ) (k : ℕ) : ℝ :=
  ∏ i ∈ S, ∏ j ∈ S, sixMultNatRatio k (k - i) (4 * k - j)

theorem regime3ProdGrid_def (S : Finset ℕ) (k : ℕ) :
    regime3ProdGrid S k = ∏ i ∈ S, ∏ j ∈ S, sixMultNatRatio k (k - i) (4 * k - j) := by rfl

/-- $j = 0$ boundary row of the Regime 2 block pair over $i \in S_1$. -/
noncomputable def regime2Row0Prod (S₁ : Finset ℕ) (k : ℕ) : ℝ :=
  ∏ i ∈ S₁, sixMultNatRatio k (k - i) (2 * k) * sixMultNatRatio k (2 * k - i) (3 * k)

theorem regime2Row0Prod_def (S₁ : Finset ℕ) (k : ℕ) :
    regime2Row0Prod S₁ k =
      ∏ i ∈ S₁, sixMultNatRatio k (k - i) (2 * k) * sixMultNatRatio k (2 * k - i) (3 * k) := by
  rfl

theorem modGrid_one (k c : ℕ) : modGrid k 1 c = Finset.Icc 1 k := by
  ext i; simp [modGrid_def, Nat.mod_one]

theorem regime1ProdGrid_Icc (k : ℕ) :
    regime1ProdGrid (Finset.Icc 1 k) (Finset.Icc 1 k) k = sixMultRegime1Prod k := by
  rw [regime1ProdGrid_def, sixMultRegime1Prod_def]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [sixMultNatRatio_def, sixMultNatRatio_def]; ring

theorem regime2ProdGrid_Icc (k : ℕ) :
    regime2ProdGrid (Finset.Icc 1 k) (Finset.Icc 1 k) k = sixMultRegime2Prod k := by
  rw [regime2ProdGrid_def, sixMultRegime2Prod_def]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [sixMultNatRatio_def, sixMultNatRatio_def]; ring

theorem regime3ProdGrid_Icc (k : ℕ) :
    regime3ProdGrid (Finset.Icc 1 k) k = sixMultRegime3Prod k := by
  rw [regime3ProdGrid_def, sixMultRegime3Prod_def]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [sixMultNatRatio_def]

private lemma exp_rpow_inv_sq {L : ℝ} {s : ℕ} :
    Real.exp (-(L / (s : ℝ) ^ 2)) = Real.exp (-L) ^ ((1 : ℝ) / (s : ℝ) ^ 2) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos (-L)), Real.log_exp]
  congr 1; ring

private lemma delta_sq_mul_inv_sq_tendsto {f : ℕ → ℝ} {I : ℝ} {s : ℕ} (hs : 1 ≤ s)
    (h : Tendsto (fun k : ℕ ↦ ((s : ℝ) * sixMultDelta k) ^ 2 * f k) atTop (𝓝 I)) :
    Tendsto (fun k : ℕ ↦ sixMultDelta k ^ 2 * f k) atTop (𝓝 (I / (s : ℝ) ^ 2)) := by
  have hs0 : (s : ℝ) ^ 2 ≠ 0 := by positivity
  have h1 := h.div_const ((s : ℝ) ^ 2)
  refine h1.congr fun k ↦ ?_
  field_simp [hs0]

private lemma card_sq_delta_pow_four_tendsto_zero {C : ℝ} :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * (C * sixMultDelta k ^ 4)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ ↦ C * (Real.pi / 6) ^ 4 * (1 / (k : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop) :
      Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 0))
    simpa using h0.const_mul (C * (Real.pi / 6) ^ 4)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sixMultDelta_def]; field_simp [hk0]

private lemma card_sq_delta_pow_three_tendsto_zero {C : ℝ} :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * (C * sixMultDelta k ^ 3)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ ↦ C * (Real.pi / 6) ^ 3 * (1 / (k : ℝ))) atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0))
    simpa using h0.const_mul (C * (Real.pi / 6) ^ 3)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sixMultDelta_def]; field_simp [hk0]

private lemma tendsto_sixMultDelta_zero : Tendsto sixMultDelta atTop (𝓝 0) := by
  have h0 : Tendsto (fun k : ℕ ↦ (Real.pi / 6) * (1 / (k : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0)).const_mul (Real.pi / 6)
  exact h0.congr fun k ↦ by rw [sixMultDelta_def]; ring

/-! ### 2. Regime 1 Limit (`lem:2ndregime`) -/

private noncomputable def reg1X (k i j : ℕ) : ℝ :=
  1 - sixMultNatRatio k (k - i) (k + j) * sixMultNatRatio k (2 * k - i) (2 * k + j)

private lemma reg1X_sub_bound {k i j : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    |reg1X k i j - sixMultDelta k ^ 2 * sixMultH1 ((i : ℝ) * sixMultDelta k)
      ((j : ℝ) * sixMultDelta k)| ≤ 78 * sixMultDelta k ^ 4 := by
  have hk1 : 1 ≤ k := by omega
  set δ := sixMultDelta k
  set x := (i : ℝ) * δ
  set y := (j : ℝ) * δ
  have hδpos : 0 < δ := sixMultDelta_pos hk1
  have hkδ := k_mul_sixMultDelta hk1
  have h2δ_le : 2 * δ ≤ 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : 2 * δ = Real.pi / (3 * (k : ℝ)) := by dsimp [δ]; rw [sixMultDelta_def]; ring
    rw [h2, div_le_one (by positivity)]
    linarith [Real.pi_le_four]
  have hδ_le : δ ≤ 1 := by linarith
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hδpos.le
  have hy0 : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) hδpos.le
  have hx_pos : 0 < x := mul_pos (Nat.cast_pos.mpr hi1) hδpos
  have hy_pos : 0 < y := mul_pos (Nat.cast_pos.mpr hj1) hδpos
  have hx1 : x ≤ Real.pi / 6 := hkδ ▸
    mul_le_mul_of_nonneg_right (by exact_mod_cast hik) hδpos.le
  have hy1 : y ≤ Real.pi / 6 := hkδ ▸
    mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hδpos.le
  have hsin_pos : 0 < Real.sin (x + y) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hXeq : reg1X k i j =
      (4 * (Real.sin x ^ 2 + Real.sin y ^ 2) * Real.sin x * Real.sin y * Real.cos (x + y) *
          (1 - Real.cos δ) +
        2 * Real.sin x ^ 2 * Real.sin y ^ 2 * (1 - Real.cos (2 * δ))) /
        Real.sin (x + y) ^ 4 := by
    have h := one_sub_regime1_ratio_eq hk1 hi1 hik hj1 hjk
    simp only [sixMultY_def, sixMultX_def] at h
    simpa [reg1X, sixMultNatRatio_def, mul_div_mul_comm] using h
  have hdiff_eq : reg1X k i j - δ ^ 2 * sixMultH1 x y =
      (4 * (Real.sin x ^ 2 + Real.sin y ^ 2) * Real.sin x * Real.sin y * Real.cos (x + y) *
          (1 - Real.cos δ - δ ^ 2 / 2) +
        2 * Real.sin x ^ 2 * Real.sin y ^ 2 * (1 - Real.cos (2 * δ) - (2 * δ) ^ 2 / 2)) /
        Real.sin (x + y) ^ 4 := by
    rw [hXeq, sixMultH1_def]
    field_simp [pow_ne_zero 4 hsin_pos.ne']
    ring
  have hrem1 : |1 - Real.cos δ - δ ^ 2 / 2| ≤ δ ^ 4 :=
    abs_one_sub_cos_sub_sq_div_two_le (by rwa [abs_of_nonneg hδpos.le])
  have hrem2 : |1 - Real.cos (2 * δ) - (2 * δ) ^ 2 / 2| ≤ 16 * δ ^ 4 := by
    have h := abs_one_sub_cos_sub_sq_div_two_le (x := 2 * δ)
      (by rwa [abs_of_nonneg (by positivity)])
    linarith [show (2 * δ) ^ 4 = 16 * δ ^ 4 by ring]
  have hsx_nn : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  have hsy_nn : 0 ≤ Real.sin y :=
    Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos])
  have hsx_le : Real.sin x ≤ x := Real.sin_le hx0
  have hsy_le : Real.sin y ≤ y := Real.sin_le hy0
  have hnum_bd :
      |4 * (Real.sin x ^ 2 + Real.sin y ^ 2) * Real.sin x * Real.sin y * Real.cos (x + y) *
          (1 - Real.cos δ - δ ^ 2 / 2) +
        2 * Real.sin x ^ 2 * Real.sin y ^ 2 * (1 - Real.cos (2 * δ) - (2 * δ) ^ 2 / 2)| ≤
      6 * (x + y) ^ 4 * δ ^ 4 := by
    have h1 : Real.sin x ^ 2 + Real.sin y ^ 2 ≤ x ^ 2 + y ^ 2 :=
      add_le_add (pow_le_pow_left₀ hsx_nn hsx_le 2) (pow_le_pow_left₀ hsy_nn hsy_le 2)
    have h2 : Real.sin x * Real.sin y ≤ x * y := mul_le_mul hsx_le hsy_le hsy_nn hx0
    have hterm1 : |4 * (Real.sin x ^ 2 + Real.sin y ^ 2) * Real.sin x * Real.sin y *
          Real.cos (x + y) * (1 - Real.cos δ - δ ^ 2 / 2)| ≤
        4 * (x ^ 2 + y ^ 2) * x * y * δ ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
        abs_of_nonneg (by positivity), abs_of_nonneg hsx_nn, abs_of_nonneg hsy_nn]
      have hcos : |Real.cos (x + y)| ≤ 1 := Real.abs_cos_le_one _
      have hcoeff : 4 * (Real.sin x ^ 2 + Real.sin y ^ 2) * Real.sin x * Real.sin y *
            |Real.cos (x + y)| ≤ 4 * (x ^ 2 + y ^ 2) * (x * y) * 1 := by
        have ha : 4 * (Real.sin x ^ 2 + Real.sin y ^ 2) ≤ 4 * (x ^ 2 + y ^ 2) := by linarith
        have hb : 4 * (Real.sin x ^ 2 + Real.sin y ^ 2) * (Real.sin x * Real.sin y) ≤
            4 * (x ^ 2 + y ^ 2) * (x * y) :=
          mul_le_mul ha h2 (by positivity) (by positivity)
        have hc := mul_le_mul hb hcos (abs_nonneg _) (by positivity)
        linarith
      calc 4 * (Real.sin x ^ 2 + Real.sin y ^ 2) * Real.sin x * Real.sin y *
            |Real.cos (x + y)| * |1 - Real.cos δ - δ ^ 2 / 2|
          ≤ (4 * (x ^ 2 + y ^ 2) * (x * y) * 1) * δ ^ 4 :=
            mul_le_mul hcoeff hrem1 (abs_nonneg _) (by positivity)
        _ = 4 * (x ^ 2 + y ^ 2) * x * y * δ ^ 4 := by ring
    have hterm2 : |2 * Real.sin x ^ 2 * Real.sin y ^ 2 *
          (1 - Real.cos (2 * δ) - (2 * δ) ^ 2 / 2)| ≤ 32 * x ^ 2 * y ^ 2 * δ ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
      have hsq1 : Real.sin x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hsx_nn hsx_le 2
      have hsq2 : Real.sin y ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hsy_nn hsy_le 2
      have hcoeff : 2 * Real.sin x ^ 2 * Real.sin y ^ 2 ≤ 2 * x ^ 2 * y ^ 2 := by
        have h1' : 2 * Real.sin x ^ 2 ≤ 2 * x ^ 2 := by linarith
        exact mul_le_mul h1' hsq2 (sq_nonneg _) (by positivity)
      calc 2 * Real.sin x ^ 2 * Real.sin y ^ 2 * |1 - Real.cos (2 * δ) - (2 * δ) ^ 2 / 2|
          ≤ (2 * x ^ 2 * y ^ 2) * (16 * δ ^ 4) :=
            mul_le_mul hcoeff hrem2 (abs_nonneg _) (by positivity)
        _ = 32 * x ^ 2 * y ^ 2 * δ ^ 4 := by ring
    have hpoly : 4 * (x ^ 2 + y ^ 2) * x * y + 32 * x ^ 2 * y ^ 2 ≤ 6 * (x + y) ^ 4 := by
      have hnn : 0 ≤ 6 * x ^ 4 + 20 * x ^ 3 * y + 4 * x ^ 2 * y ^ 2 +
          20 * x * y ^ 3 + 6 * y ^ 4 := by positivity
      linarith [show 6 * (x + y) ^ 4 - (4 * (x ^ 2 + y ^ 2) * x * y + 32 * x ^ 2 * y ^ 2) =
        6 * x ^ 4 + 20 * x ^ 3 * y + 4 * x ^ 2 * y ^ 2 + 20 * x * y ^ 3 + 6 * y ^ 4 by ring]
    calc |4 * (Real.sin x ^ 2 + Real.sin y ^ 2) * Real.sin x * Real.sin y * Real.cos (x + y) *
            (1 - Real.cos δ - δ ^ 2 / 2) +
          2 * Real.sin x ^ 2 * Real.sin y ^ 2 * (1 - Real.cos (2 * δ) - (2 * δ) ^ 2 / 2)|
        ≤ |4 * (Real.sin x ^ 2 + Real.sin y ^ 2) * Real.sin x * Real.sin y * Real.cos (x + y) *
            (1 - Real.cos δ - δ ^ 2 / 2)| +
          |2 * Real.sin x ^ 2 * Real.sin y ^ 2 * (1 - Real.cos (2 * δ) - (2 * δ) ^ 2 / 2)| :=
          abs_add_le _ _
      _ ≤ 4 * (x ^ 2 + y ^ 2) * x * y * δ ^ 4 + 32 * x ^ 2 * y ^ 2 * δ ^ 4 :=
          add_le_add hterm1 hterm2
      _ = (4 * (x ^ 2 + y ^ 2) * x * y + 32 * x ^ 2 * y ^ 2) * δ ^ 4 := by ring
      _ ≤ 6 * (x + y) ^ 4 * δ ^ 4 := mul_le_mul_of_nonneg_right hpoly (by positivity)
  have hsin_lo : (2 / Real.pi * (x + y)) ^ 4 ≤ Real.sin (x + y) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (Real.mul_le_sin (by linarith) (by linarith [Real.pi_pos])) 4
  have hpi_le : (Real.pi / 2) ^ 4 ≤ 13 := by
    have := Real.pi_lt_d2
    calc (Real.pi / 2) ^ 4 ≤ (1.575 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ ≤ 13 := by norm_num
  rw [hdiff_eq, abs_div, abs_of_pos (pow_pos hsin_pos 4), div_le_iff₀ (pow_pos hsin_pos 4)]
  calc |4 * (Real.sin x ^ 2 + Real.sin y ^ 2) * Real.sin x * Real.sin y * Real.cos (x + y) *
          (1 - Real.cos δ - δ ^ 2 / 2) +
        2 * Real.sin x ^ 2 * Real.sin y ^ 2 * (1 - Real.cos (2 * δ) - (2 * δ) ^ 2 / 2)|
      ≤ 6 * (x + y) ^ 4 * δ ^ 4 := hnum_bd
    _ = 6 * (Real.pi / 2) ^ 4 * δ ^ 4 * (2 / Real.pi * (x + y)) ^ 4 := by
        field_simp [Real.pi_ne_zero]
    _ ≤ 78 * δ ^ 4 * Real.sin (x + y) ^ 4 :=
        mul_le_mul (by nlinarith [pow_nonneg hδpos.le 4]) hsin_lo (by positivity) (by positivity)

private lemma tendsto_regime1ProdGrid_of_riemannSum {s : ℕ} (hs : 1 ≤ s) (S₁ S₂ : ℕ → Finset ℕ)
    (hS₁ : ∀ k, S₁ k ⊆ Finset.Icc 1 k) (hS₂ : ∀ k, S₂ k ⊆ Finset.Icc 1 k)
    (hriem : Tendsto (fun k : ℕ ↦ ((s : ℝ) * sixMultDelta k) ^ 2 *
        ∑ i ∈ S₁ k, ∑ j ∈ S₂ k,
          sixMultH1 ((i : ℝ) * sixMultDelta k) ((j : ℝ) * sixMultDelta k))
      atTop (𝓝 (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y))) :
    Tendsto (fun k : ℕ ↦ regime1ProdGrid (S₁ k) (S₂ k) k) atTop
      (𝓝 (sixMultC1 ^ ((1 : ℝ) / (s : ℝ) ^ 2))) := by
  set I₁ := ∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH1 x y
  set M₁ : ℕ → ℝ := fun k ↦ 13 * sixMultDelta k ^ 2 + 78 * sixMultDelta k ^ 4
  have hδ_zero : Tendsto sixMultDelta atTop (𝓝 0) := tendsto_sixMultDelta_zero
  have hM₁ : Tendsto M₁ atTop (𝓝 0) := by
    have h1 := (hδ_zero.pow 2).const_mul 13 |>.add ((hδ_zero.pow 4).const_mul 78)
    simpa [M₁] using h1
  have hX_bd : ∀ k : ℕ, 2 ≤ k → ∀ p ∈ S₁ k ×ˢ S₂ k, |reg1X k p.1 p.2| ≤ M₁ k := by
    intro k hk p hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp (hS₁ k hi)
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp (hS₂ k hj)
    have hk1 : 1 ≤ k := by omega
    have hδ := sixMultDelta_pos hk1
    have hx0 : 0 ≤ (p.1 : ℝ) * sixMultDelta k := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have hy0 : 0 ≤ (p.2 : ℝ) * sixMultDelta k := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have hx1 : (p.1 : ℝ) * sixMultDelta k ≤ Real.pi / 6 := k_mul_sixMultDelta hk1 ▸
      mul_le_mul_of_nonneg_right (by exact_mod_cast hik) hδ.le
    have hy1 : (p.2 : ℝ) * sixMultDelta k ≤ Real.pi / 6 := k_mul_sixMultDelta hk1 ▸
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hδ.le
    have hsub := reg1X_sub_bound hk hi1 hik hj1 hjk
    have hH1 : |sixMultH1 ((p.1 : ℝ) * sixMultDelta k) ((p.2 : ℝ) * sixMultDelta k)| ≤ 13 := by
      rw [abs_of_nonneg (sixMultH1_nonneg hx0 hx1 hy0 hy1)]
      exact sixMultH1_le hx0 hx1 hy0 hy1
    have htri := abs_sub_abs_le_abs_sub (reg1X k p.1 p.2)
      (sixMultDelta k ^ 2 * sixMultH1 ((p.1 : ℝ) * sixMultDelta k) ((p.2 : ℝ) * sixMultDelta k))
    rw [abs_mul, abs_of_nonneg (sq_nonneg (sixMultDelta k))] at htri
    dsimp [M₁]
    nlinarith [sq_nonneg (sixMultDelta k)]
  let X' : ℕ → ℕ × ℕ → ℝ := fun k p ↦ if 2 ≤ k then reg1X k p.1 p.2 else 0
  have hX'_bd : ∀ k, ∀ p ∈ S₁ k ×ˢ S₂ k, |X' k p| ≤ M₁ k := by
    intro k p hp; dsimp [X']; split_ifs with hk
    · exact hX_bd k hk p hp
    · rw [abs_zero]; exact add_nonneg (by positivity) (by positivity)
  have hsq : Tendsto (fun k : ℕ ↦ ∑ p ∈ S₁ k ×ˢ S₂ k, X' k p ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * M₁ k ^ 2) atTop (𝓝 0) := by
      have hkδ_sq : Tendsto (fun k : ℕ ↦ ((k : ℝ) * sixMultDelta k) ^ 2) atTop
          (𝓝 ((Real.pi / 6) ^ 2)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        rw [k_mul_sixMultDelta hk]
      have hmul := hkδ_sq.mul ((hδ_zero.pow 2).mul
        (((tendsto_const_nhds (x := (13 : ℝ))).add ((hδ_zero.pow 2).const_mul 78)).pow 2))
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, mul_zero] at hmul
      exact hmul.congr fun k ↦ by dsimp [M₁]; ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hcard : ((S₁ k ×ˢ S₂ k).card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hc1 : (S₁ k).card ≤ k := (Finset.card_le_card (hS₁ k)).trans (by simp)
      have hc2 : (S₂ k).card ≤ k := (Finset.card_le_card (hS₂ k)).trans (by simp)
      rw [Finset.card_product, Nat.cast_mul, sq]
      exact mul_le_mul (Nat.cast_le.mpr hc1) (Nat.cast_le.mpr hc2) (by positivity) (by positivity)
    calc ∑ p ∈ S₁ k ×ˢ S₂ k, X' k p ^ 2
        ≤ ∑ _p ∈ S₁ k ×ˢ S₂ k, M₁ k ^ 2 := Finset.sum_le_sum fun p hp ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hX'_bd k p hp) 2
      _ = ((S₁ k ×ˢ S₂ k).card : ℝ) * M₁ k ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ 2 * M₁ k ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hsum_main : Tendsto (fun k : ℕ ↦
      ∑ p ∈ S₁ k ×ˢ S₂ k,
        sixMultDelta k ^ 2 * sixMultH1 ((p.1 : ℝ) * sixMultDelta k) ((p.2 : ℝ) * sixMultDelta k))
      atTop (𝓝 (I₁ / (s : ℝ) ^ 2)) := by
    refine (delta_sq_mul_inv_sq_tendsto hs hriem).congr fun k ↦ ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  have hsum_err : Tendsto (fun k : ℕ ↦
      ∑ p ∈ S₁ k ×ˢ S₂ k, (X' k p - sixMultDelta k ^ 2 *
        sixMultH1 ((p.1 : ℝ) * sixMultDelta k) ((p.2 : ℝ) * sixMultDelta k)))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (card_sq_delta_pow_four_tendsto_zero (C := 78))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [Real.norm_eq_abs]
    have hcard : ((S₁ k ×ˢ S₂ k).card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hc1 : (S₁ k).card ≤ k := (Finset.card_le_card (hS₁ k)).trans (by simp)
      have hc2 : (S₂ k).card ≤ k := (Finset.card_le_card (hS₂ k)).trans (by simp)
      rw [Finset.card_product, Nat.cast_mul, sq]
      exact mul_le_mul (Nat.cast_le.mpr hc1) (Nat.cast_le.mpr hc2) (by positivity) (by positivity)
    calc |∑ p ∈ S₁ k ×ˢ S₂ k, _|
        ≤ ∑ p ∈ S₁ k ×ˢ S₂ k, |X' k p - sixMultDelta k ^ 2 *
            sixMultH1 ((p.1 : ℝ) * sixMultDelta k) ((p.2 : ℝ) * sixMultDelta k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S₁ k ×ˢ S₂ k, 78 * sixMultDelta k ^ 4 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
          obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp (hS₁ k hi)
          obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp (hS₂ k hj)
          dsimp [X']; simp only [hk, ↓reduceIte]
          exact reg1X_sub_bound hk hi1 hik hj1 hjk
      _ = ((S₁ k ×ˢ S₂ k).card : ℝ) * (78 * sixMultDelta k ^ 4) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ 2 * (78 * sixMultDelta k ^ 4) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsum : Tendsto (fun k : ℕ ↦ ∑ p ∈ S₁ k ×ˢ S₂ k, X' k p) atTop (𝓝 (I₁ / (s : ℝ) ^ 2)) := by
    have hadd := hsum_main.add hsum_err
    rw [add_zero] at hadd
    exact hadd.congr fun k ↦
      (Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun p _ ↦ by ring))
  have hprod := tendsto_prod_one_sub_of_order1 (fun k ↦ S₁ k ×ˢ S₂ k) X' M₁
    (I₁ / (s : ℝ) ^ 2) hX'_bd hM₁ hsq hsum
  have hC1_eq : Real.exp (-I₁) = sixMultC1 := by
    dsimp [I₁]
    rw [integral_sixMultH1, sixMultC1_def]
    congr 1; ring
  rw [exp_rpow_inv_sq, hC1_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  rw [regime1ProdGrid_def, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp [X', reg1X]; simp only [hk, ↓reduceIte]; ring

/-- Regime 1 limit on step-$s$ modular subgrids `modGrid k s (c₁ k) × modGrid k s (c₂ k)`. -/
theorem tendsto_regime1ProdGrid_modGrid {s : ℕ} (hs : 1 ≤ s) (c₁ c₂ : ℕ → ℕ) :
    Tendsto (fun k : ℕ ↦ regime1ProdGrid (modGrid k s (c₁ k)) (modGrid k s (c₂ k)) k)
      atTop (𝓝 (sixMultC1 ^ ((1 : ℝ) / (s : ℝ) ^ 2))) :=
  tendsto_regime1ProdGrid_of_riemannSum hs (fun k ↦ modGrid k s (c₁ k)) (fun k ↦ modGrid k s (c₂ k))
    (fun k _ h ↦ by simp only [modGrid_def, Finset.mem_filter] at h; exact h.1)
    (fun k _ h ↦ by simp only [modGrid_def, Finset.mem_filter] at h; exact h.1)
    (tendsto_riemannSum_sixMultH1_modGrid hs c₁ c₂)

/-- Regime 1 limit on `modGrid k s (c₁ k) × modGridLt k s (c₂ k)`. -/
theorem tendsto_regime1ProdGrid_modGridLt {s : ℕ} (hs : 1 ≤ s) (c₁ c₂ : ℕ → ℕ) :
    Tendsto (fun k : ℕ ↦ regime1ProdGrid (modGrid k s (c₁ k)) (modGridLt k s (c₂ k)) k)
      atTop (𝓝 (sixMultC1 ^ ((1 : ℝ) / (s : ℝ) ^ 2))) :=
  tendsto_regime1ProdGrid_of_riemannSum hs
    (fun k ↦ modGrid k s (c₁ k)) (fun k ↦ modGridLt k s (c₂ k))
    (fun k _ h ↦ by simp only [modGrid_def, Finset.mem_filter] at h; exact h.1)
    (fun k _ h ↦ by
      simp only [modGridLt_def, Finset.mem_filter, Finset.mem_Icc] at h ⊢
      exact ⟨h.1.1, h.1.2.trans (Nat.sub_le k 1)⟩)
    (tendsto_riemannSum_sixMultH1_modGridLt hs c₁ c₂)

/-- Lemma: convergence of the Regime 1 product to $C_1$. -/
theorem tendsto_sixMultRegime1Prod :
    Tendsto sixMultRegime1Prod atTop (𝓝 sixMultC1) := by
  have h := tendsto_regime1ProdGrid_modGrid (s := 1) (le_refl 1) (fun _ ↦ 0) (fun _ ↦ 0)
  simp only [Nat.cast_one, one_pow, div_one, Real.rpow_one, modGrid_one, regime1ProdGrid_Icc] at h
  exact h

/-! ### 3. Regime 2, Boundary, and $j = 0$ Row Limits (`lem:3rdregime`) -/

private noncomputable def reg2A (x y r : ℝ) : ℝ :=
  (1 / 2 + Real.cos (Real.pi / 6 + x - r) * Real.sin x +
      Real.cos (Real.pi / 6 + y + r) * Real.sin y) ^ 2 +
    (Real.sin (Real.pi / 6 + x - r) * Real.sin x -
      Real.sin (Real.pi / 6 + y + r) * Real.sin y) ^ 2

private lemma reg2_base_id (x y : ℝ) :
    (1 / 2 + sixMultK0 x y) ^ 2 + sixMultL0 x y ^ 2 = Real.sin (x + y + Real.pi / 6) ^ 2 := by
  set w : ℂ := ((1 / 2 : ℝ) : ℂ) +
      (Real.sin x : ℂ) * Complex.exp (Complex.I * ((Real.pi / 6 + x : ℝ) : ℂ)) +
      (Real.sin y : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 6 + y : ℝ) : ℂ))
  have hre : w.re = 1 / 2 + sixMultK0 x y := by
    dsimp [w]; rw [sixMultK0_def]
    simp only [Complex.re_ofReal_mul,
      show Complex.I * ((Real.pi / 6 + x : ℝ) : ℂ) = ((Real.pi / 6 + x : ℝ) : ℂ) * Complex.I by
        ring,
      show -Complex.I * ((Real.pi / 6 + y : ℝ) : ℂ) = ((-(Real.pi / 6 + y) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    ring
  have him : w.im = sixMultL0 x y := by
    dsimp [w]; rw [sixMultL0_def]
    simp only [Complex.im_ofReal_mul,
      show Complex.I * ((Real.pi / 6 + x : ℝ) : ℂ) = ((Real.pi / 6 + x : ℝ) : ℂ) * Complex.I by
        ring,
      show -Complex.I * ((Real.pi / 6 + y : ℝ) : ℂ) = ((-(Real.pi / 6 + y) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hhalf : ((1 / 2 : ℝ) : ℂ) =
      (Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) / (2 * Complex.I) := by
    rw [← ofReal_sin_eq, Real.sin_pi_div_six]
  have hwx : (Real.sin x : ℂ) * Complex.exp (Complex.I * ((Real.pi / 6 + x : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * (2 * (x : ℂ) + ((Real.pi / 6 : ℝ) : ℂ))) -
        Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ))) / (2 * Complex.I) := by
    rw [ofReal_sin_eq, div_mul_eq_mul_div, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have hwy : (Real.sin y : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 6 + y : ℝ) : ℂ)) =
      (Complex.exp (-Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * (2 * (y : ℂ) + ((Real.pi / 6 : ℝ) : ℂ)))) / (2 * Complex.I) := by
    rw [ofReal_sin_eq, div_mul_eq_mul_div, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have hw_fac : w =
      Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) * (Real.sin (x + y + Real.pi / 6) : ℂ) := by
    dsimp [w]
    rw [hhalf, hwx, hwy, ofReal_sin_eq]
    have h1 : ((x - y : ℝ) : ℂ) * Complex.I + Complex.I * ((x + y + Real.pi / 6 : ℝ) : ℂ) =
        Complex.I * (2 * (x : ℂ) + ((Real.pi / 6 : ℝ) : ℂ)) := by push_cast; ring
    have h2 : ((x - y : ℝ) : ℂ) * Complex.I + -Complex.I * ((x + y + Real.pi / 6 : ℝ) : ℂ) =
        -Complex.I * (2 * (y : ℂ) + ((Real.pi / 6 : ℝ) : ℂ)) := by push_cast; ring
    rw [show Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) *
          ((Complex.exp (Complex.I * ((x + y + Real.pi / 6 : ℝ) : ℂ)) -
            Complex.exp (-Complex.I * ((x + y + Real.pi / 6 : ℝ) : ℂ))) / (2 * Complex.I)) =
        (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I +
            Complex.I * ((x + y + Real.pi / 6 : ℝ) : ℂ)) -
          Complex.exp (((x - y : ℝ) : ℂ) * Complex.I +
            -Complex.I * ((x + y + Real.pi / 6 : ℝ) : ℂ))) / (2 * Complex.I) by
        rw [Complex.exp_add, Complex.exp_add]; ring,
      h1, h2]
    ring
  have hnorm_sq : ‖w‖ ^ 2 = Real.sin (x + y + Real.pi / 6) ^ 2 := by
    rw [hw_fac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him] at hnorm_sq
  linear_combination hnorm_sq

private lemma reg2A_eq (x y r : ℝ) :
    reg2A x y r = Real.sin (x + y + Real.pi / 6) ^ 2 -
      sixMultK0 x y * (1 - Real.cos r) + sixMultL0 x y * Real.sin r := by
  have hc : 1 / 2 + Real.cos (Real.pi / 6 + x - r) * Real.sin x +
        Real.cos (Real.pi / 6 + y + r) * Real.sin y =
      1 / 2 + sixMultK0 x y * Real.cos r + sixMultL0 x y * Real.sin r := by
    rw [sixMultK0_def, sixMultL0_def, Real.cos_sub (Real.pi / 6 + x) r,
      Real.cos_add (Real.pi / 6 + y) r]
    ring
  have hs : Real.sin (Real.pi / 6 + x - r) * Real.sin x -
        Real.sin (Real.pi / 6 + y + r) * Real.sin y =
      sixMultL0 x y * Real.cos r - sixMultK0 x y * Real.sin r := by
    rw [sixMultK0_def, sixMultL0_def, Real.sin_sub (Real.pi / 6 + x) r,
      Real.sin_add (Real.pi / 6 + y) r]
    ring
  rw [reg2A, hc, hs, ← reg2_base_id x y]
  linear_combination (sixMultK0 x y ^ 2 + sixMultL0 x y ^ 2) * Real.cos_sq_add_sin_sq r

private noncomputable def reg2X (k i j : ℕ) : ℝ :=
  1 - sixMultNatRatio k (k - i) (2 * k + j) * sixMultNatRatio k (2 * k - i) (3 * k + j)

private lemma reg2X_sub_bound {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    |reg2X k i j - sixMultDelta k ^ 2 * sixMultH2 ((i : ℝ) * sixMultDelta k)
      ((j : ℝ) * sixMultDelta k)| ≤ 208 * sixMultDelta k ^ 4 := by
  set δ := sixMultDelta k; set x := (i : ℝ) * δ; set y := (j : ℝ) * δ
  have hδpos : 0 < δ := sixMultDelta_pos hk
  have hδle : δ ≤ 1 := (sixMultDelta_le_pi_div_six hk).trans (by linarith [Real.pi_le_four])
  have hkδ := k_mul_sixMultDelta hk
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hδpos.le
  have hy0 : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) hδpos.le
  have hx1 : x ≤ Real.pi / 6 := hkδ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδpos.le
  have hy1 : y ≤ Real.pi / 6 := hkδ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδpos.le
  have hS_lo : 1 / 2 ≤ Real.sin (x + y + Real.pi / 6) :=
    sin_add_pi_div_six_ge_half hx0 hx1 hy0 hy1
  have hS_pos : 0 < Real.sin (x + y + Real.pi / 6) := by linarith
  have hS4_lo : (1 / 16 : ℝ) ≤ Real.sin (x + y + Real.pi / 6) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hS_lo 4; linarith
  have hXeq : reg2X k i j =
      (2 * Real.sin (x + y + Real.pi / 6) ^ 2 * sixMultK0 x y * (1 - Real.cos δ) +
        sixMultL0 x y ^ 2 * Real.sin δ ^ 2 - sixMultK0 x y ^ 2 * (1 - Real.cos δ) ^ 2) /
        Real.sin (x + y + Real.pi / 6) ^ 4 := by
    have ha : (1 / 2 + Real.cos (Real.pi / 6 + (i : ℝ) * sixMultDelta k - sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) +
          Real.cos (Real.pi / 6 + (j : ℝ) * sixMultDelta k + sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 +
        (Real.sin (Real.pi / 6 + (i : ℝ) * sixMultDelta k - sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) -
          Real.sin (Real.pi / 6 + (j : ℝ) * sixMultDelta k + sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 = reg2A x y δ := rfl
    have hb : (1 / 2 + Real.cos (Real.pi / 6 + (i : ℝ) * sixMultDelta k + sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) +
          Real.cos (Real.pi / 6 + (j : ℝ) * sixMultDelta k - sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 +
        (Real.sin (Real.pi / 6 + (i : ℝ) * sixMultDelta k + sixMultDelta k) *
            Real.sin ((i : ℝ) * sixMultDelta k) -
          Real.sin (Real.pi / 6 + (j : ℝ) * sixMultDelta k - sixMultDelta k) *
            Real.sin ((j : ℝ) * sixMultDelta k)) ^ 2 = reg2A x y (-δ) := by
      dsimp [reg2A, x, y, δ]; ring_nf
    have hsin_eq : Real.sin (Real.pi / 6 + (i : ℝ) * sixMultDelta k + (j : ℝ) * sixMultDelta k) =
        Real.sin (x + y + Real.pi / 6) := by
      dsimp [x, y, δ]; congr 1; ring
    rw [reg2X, sixMultNatRatio_def, sixMultNatRatio_def, norm_sq_sixMultYNat_regime2_a hk hi hj,
      norm_sq_sixMultYNat_regime2_b hk hi hj, (norm_sq_sixMultXNat_step2 hk hi).1,
      (norm_sq_sixMultXNat_step2 hk hi).2]
    rw [ha, hb, hsin_eq, reg2A_eq x y δ, reg2A_eq x y (-δ), Real.cos_neg, Real.sin_neg,
      div_mul_div_comm, show Real.sin (x + y + Real.pi / 6) ^ 2 *
          Real.sin (x + y + Real.pi / 6) ^ 2 = Real.sin (x + y + Real.pi / 6) ^ 4 by ring,
      one_sub_div (pow_ne_zero 4 hS_pos.ne')]
    congr 1; ring
  have hdiff_eq : reg2X k i j - δ ^ 2 * sixMultH2 x y =
      (2 * Real.sin (x + y + Real.pi / 6) ^ 2 * sixMultK0 x y * (1 - Real.cos δ - δ ^ 2 / 2) +
        sixMultL0 x y ^ 2 * (Real.sin δ ^ 2 - δ ^ 2) -
        sixMultK0 x y ^ 2 * (1 - Real.cos δ) ^ 2) /
        Real.sin (x + y + Real.pi / 6) ^ 4 := by
    rw [hXeq, sixMultH2_def, mul_div_assoc', div_sub_div_same]
    congr 1; ring
  have hk0 : |sixMultK0 x y| ≤ 2 := by
    rw [sixMultK0_def]
    calc |Real.cos (Real.pi / 6 + x) * Real.sin x + Real.cos (Real.pi / 6 + y) * Real.sin y|
        ≤ |Real.cos (Real.pi / 6 + x) * Real.sin x| +
            |Real.cos (Real.pi / 6 + y) * Real.sin y| := abs_add_le _ _
      _ ≤ 1 * 1 + 1 * 1 := by
          rw [abs_mul, abs_mul]; gcongr <;>
            first | exact Real.abs_cos_le_one _ | exact Real.abs_sin_le_one _
      _ = 2 := by norm_num
  have hl0 : |sixMultL0 x y| ≤ 2 := by
    rw [sixMultL0_def]
    calc |Real.sin (Real.pi / 6 + x) * Real.sin x - Real.sin (Real.pi / 6 + y) * Real.sin y|
        ≤ |Real.sin (Real.pi / 6 + x) * Real.sin x| +
            |Real.sin (Real.pi / 6 + y) * Real.sin y| := abs_sub _ _
      _ ≤ 1 * 1 + 1 * 1 := by
          rw [abs_mul, abs_mul]; gcongr <;> exact Real.abs_sin_le_one _
      _ = 2 := by norm_num
  have hrem_cos : |1 - Real.cos δ - δ ^ 2 / 2| ≤ δ ^ 4 :=
    abs_one_sub_cos_sub_sq_div_two_le (by rwa [abs_of_nonneg hδpos.le])
  have hrem_sin : |Real.sin δ ^ 2 - δ ^ 2| ≤ 2 * δ ^ 4 := by
    have h1 : |Real.sin δ - δ| ≤ δ ^ 3 :=
      (abs_sin_sub_le δ).trans_eq (by rw [abs_of_nonneg hδpos.le])
    have h2 : |Real.sin δ + δ| ≤ 2 * δ := by
      have hsin_nn : 0 ≤ Real.sin δ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hδpos.le (by linarith [Real.pi_gt_three, hδle])
      rw [abs_of_nonneg (by positivity)]
      linarith [Real.sin_le hδpos.le]
    rw [show Real.sin δ ^ 2 - δ ^ 2 = (Real.sin δ - δ) * (Real.sin δ + δ) by ring, abs_mul]
    calc |Real.sin δ - δ| * |Real.sin δ + δ| ≤ δ ^ 3 * (2 * δ) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 * δ ^ 4 := by ring
  have hrem_sq : (1 - Real.cos δ) ^ 2 ≤ δ ^ 4 / 4 := by
    have hnn : 0 ≤ 1 - Real.cos δ := sub_nonneg.mpr (Real.cos_le_one δ)
    have hle : 1 - Real.cos δ ≤ δ ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := δ)]
    calc (1 - Real.cos δ) ^ 2 ≤ (δ ^ 2 / 2) ^ 2 := pow_le_pow_left₀ hnn hle 2
      _ = δ ^ 4 / 4 := by ring
  have hnum : |2 * Real.sin (x + y + Real.pi / 6) ^ 2 * sixMultK0 x y *
        (1 - Real.cos δ - δ ^ 2 / 2) + sixMultL0 x y ^ 2 * (Real.sin δ ^ 2 - δ ^ 2) -
        sixMultK0 x y ^ 2 * (1 - Real.cos δ) ^ 2| ≤ 13 * δ ^ 4 := by
    have hS1 : Real.sin (x + y + Real.pi / 6) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one _) 2).trans_eq (one_pow 2)
    have ht1 : |2 * Real.sin (x + y + Real.pi / 6) ^ 2 * sixMultK0 x y *
          (1 - Real.cos δ - δ ^ 2 / 2)| ≤ 4 * δ ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg _)]
      calc 2 * Real.sin (x + y + Real.pi / 6) ^ 2 * |sixMultK0 x y| *
            |1 - Real.cos δ - δ ^ 2 / 2|
          ≤ 2 * 1 * 2 * δ ^ 4 := by gcongr
        _ = 4 * δ ^ 4 := by ring
    have ht2 : |sixMultL0 x y ^ 2 * (Real.sin δ ^ 2 - δ ^ 2)| ≤ 8 * δ ^ 4 := by
      rw [abs_mul, abs_pow]
      calc |sixMultL0 x y| ^ 2 * |Real.sin δ ^ 2 - δ ^ 2|
          ≤ 2 ^ 2 * (2 * δ ^ 4) := by gcongr
        _ = 8 * δ ^ 4 := by ring
    have ht3 : |sixMultK0 x y ^ 2 * (1 - Real.cos δ) ^ 2| ≤ δ ^ 4 := by
      rw [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (1 - Real.cos δ))]
      calc |sixMultK0 x y| ^ 2 * (1 - Real.cos δ) ^ 2
          ≤ 2 ^ 2 * (δ ^ 4 / 4) := by gcongr
        _ = δ ^ 4 := by ring
    calc |2 * Real.sin (x + y + Real.pi / 6) ^ 2 * sixMultK0 x y *
            (1 - Real.cos δ - δ ^ 2 / 2) + sixMultL0 x y ^ 2 * (Real.sin δ ^ 2 - δ ^ 2) -
            sixMultK0 x y ^ 2 * (1 - Real.cos δ) ^ 2|
        ≤ |2 * Real.sin (x + y + Real.pi / 6) ^ 2 * sixMultK0 x y *
            (1 - Real.cos δ - δ ^ 2 / 2) + sixMultL0 x y ^ 2 * (Real.sin δ ^ 2 - δ ^ 2)| +
          |sixMultK0 x y ^ 2 * (1 - Real.cos δ) ^ 2| := abs_sub _ _
      _ ≤ |2 * Real.sin (x + y + Real.pi / 6) ^ 2 * sixMultK0 x y *
            (1 - Real.cos δ - δ ^ 2 / 2)| +
          |sixMultL0 x y ^ 2 * (Real.sin δ ^ 2 - δ ^ 2)| +
          |sixMultK0 x y ^ 2 * (1 - Real.cos δ) ^ 2| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 4 * δ ^ 4 + 8 * δ ^ 4 + δ ^ 4 := add_le_add (add_le_add ht1 ht2) ht3
      _ = 13 * δ ^ 4 := by ring
  rw [hdiff_eq, abs_div, abs_of_pos (pow_pos hS_pos 4)]
  exact (div_le_div₀ (by positivity) hnum (by positivity) hS4_lo).trans_eq (by ring)

private lemma tendsto_regime2ProdGrid_of_riemannSum {s : ℕ} (hs : 1 ≤ s) (S₁ S₂ : ℕ → Finset ℕ)
    (hS₁ : ∀ k, S₁ k ⊆ Finset.Icc 1 k) (hS₂ : ∀ k, S₂ k ⊆ Finset.Icc 1 k)
    (hriem : Tendsto (fun k : ℕ ↦ ((s : ℝ) * sixMultDelta k) ^ 2 *
        ∑ i ∈ S₁ k, ∑ j ∈ S₂ k,
          sixMultH2 ((i : ℝ) * sixMultDelta k) ((j : ℝ) * sixMultDelta k))
      atTop (𝓝 (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH2 x y))) :
    Tendsto (fun k : ℕ ↦ regime2ProdGrid (S₁ k) (S₂ k) k) atTop
      (𝓝 (sixMultC2 ^ ((1 : ℝ) / (s : ℝ) ^ 2))) := by
  set I₂ := ∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH2 x y
  set M₂ : ℕ → ℝ := fun k ↦ 96 * sixMultDelta k ^ 2 + 208 * sixMultDelta k ^ 4
  have hδ_zero : Tendsto sixMultDelta atTop (𝓝 0) := tendsto_sixMultDelta_zero
  have hM₂ : Tendsto M₂ atTop (𝓝 0) := by
    have h1 := (hδ_zero.pow 2).const_mul 96 |>.add ((hδ_zero.pow 4).const_mul 208)
    simpa [M₂] using h1
  have hX_bd : ∀ k : ℕ, 1 ≤ k → ∀ p ∈ S₁ k ×ˢ S₂ k, |reg2X k p.1 p.2| ≤ M₂ k := by
    intro k hk p hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    have hik : p.1 ≤ k := (Finset.mem_Icc.mp (hS₁ k hi)).2
    have hjk : p.2 ≤ k := (Finset.mem_Icc.mp (hS₂ k hj)).2
    have hδ := sixMultDelta_pos hk
    have hx0 : 0 ≤ (p.1 : ℝ) * sixMultDelta k := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have hy0 : 0 ≤ (p.2 : ℝ) * sixMultDelta k := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have hx1 : (p.1 : ℝ) * sixMultDelta k ≤ Real.pi / 6 := k_mul_sixMultDelta hk ▸
      mul_le_mul_of_nonneg_right (by exact_mod_cast hik) hδ.le
    have hy1 : (p.2 : ℝ) * sixMultDelta k ≤ Real.pi / 6 := k_mul_sixMultDelta hk ▸
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hδ.le
    have hsub := reg2X_sub_bound hk hik hjk
    have hH2 := abs_sixMultH2_le hx0 hx1 hy0 hy1
    have htri := abs_sub_abs_le_abs_sub (reg2X k p.1 p.2)
      (sixMultDelta k ^ 2 * sixMultH2 ((p.1 : ℝ) * sixMultDelta k) ((p.2 : ℝ) * sixMultDelta k))
    rw [abs_mul, abs_of_nonneg (sq_nonneg (sixMultDelta k))] at htri
    dsimp [M₂]
    nlinarith [sq_nonneg (sixMultDelta k)]
  let X' : ℕ → ℕ × ℕ → ℝ := fun k p ↦ if 1 ≤ k then reg2X k p.1 p.2 else 0
  have hX'_bd : ∀ k, ∀ p ∈ S₁ k ×ˢ S₂ k, |X' k p| ≤ M₂ k := by
    intro k p hp; dsimp [X']; split_ifs with hk
    · exact hX_bd k hk p hp
    · rw [abs_zero]; exact add_nonneg (by positivity) (by positivity)
  have hsq : Tendsto (fun k : ℕ ↦ ∑ p ∈ S₁ k ×ˢ S₂ k, X' k p ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * M₂ k ^ 2) atTop (𝓝 0) := by
      have hkδ_sq : Tendsto (fun k : ℕ ↦ ((k : ℝ) * sixMultDelta k) ^ 2) atTop
          (𝓝 ((Real.pi / 6) ^ 2)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        rw [k_mul_sixMultDelta hk]
      have hmul := hkδ_sq.mul ((hδ_zero.pow 2).mul
        (((tendsto_const_nhds (x := (96 : ℝ))).add ((hδ_zero.pow 2).const_mul 208)).pow 2))
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, mul_zero] at hmul
      exact hmul.congr fun k ↦ by dsimp [M₂]; ring
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hcard : ((S₁ k ×ˢ S₂ k).card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hc1 : (S₁ k).card ≤ k := (Finset.card_le_card (hS₁ k)).trans (by simp)
      have hc2 : (S₂ k).card ≤ k := (Finset.card_le_card (hS₂ k)).trans (by simp)
      rw [Finset.card_product, Nat.cast_mul, sq]
      exact mul_le_mul (Nat.cast_le.mpr hc1) (Nat.cast_le.mpr hc2) (by positivity) (by positivity)
    calc ∑ p ∈ S₁ k ×ˢ S₂ k, X' k p ^ 2
        ≤ ∑ _p ∈ S₁ k ×ˢ S₂ k, M₂ k ^ 2 := Finset.sum_le_sum fun p hp ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hX'_bd k p hp) 2
      _ = ((S₁ k ×ˢ S₂ k).card : ℝ) * M₂ k ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ 2 * M₂ k ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hsum_main : Tendsto (fun k : ℕ ↦
      ∑ p ∈ S₁ k ×ˢ S₂ k,
        sixMultDelta k ^ 2 * sixMultH2 ((p.1 : ℝ) * sixMultDelta k) ((p.2 : ℝ) * sixMultDelta k))
      atTop (𝓝 (I₂ / (s : ℝ) ^ 2)) := by
    refine (delta_sq_mul_inv_sq_tendsto hs hriem).congr fun k ↦ ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
  have hsum_err : Tendsto (fun k : ℕ ↦
      ∑ p ∈ S₁ k ×ˢ S₂ k, (X' k p - sixMultDelta k ^ 2 *
        sixMultH2 ((p.1 : ℝ) * sixMultDelta k) ((p.2 : ℝ) * sixMultDelta k)))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (card_sq_delta_pow_four_tendsto_zero (C := 208))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_eq_abs]
    have hcard : ((S₁ k ×ˢ S₂ k).card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hc1 : (S₁ k).card ≤ k := (Finset.card_le_card (hS₁ k)).trans (by simp)
      have hc2 : (S₂ k).card ≤ k := (Finset.card_le_card (hS₂ k)).trans (by simp)
      rw [Finset.card_product, Nat.cast_mul, sq]
      exact mul_le_mul (Nat.cast_le.mpr hc1) (Nat.cast_le.mpr hc2) (by positivity) (by positivity)
    calc |∑ p ∈ S₁ k ×ˢ S₂ k, _|
        ≤ ∑ p ∈ S₁ k ×ˢ S₂ k, |X' k p - sixMultDelta k ^ 2 *
            sixMultH2 ((p.1 : ℝ) * sixMultDelta k) ((p.2 : ℝ) * sixMultDelta k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S₁ k ×ˢ S₂ k, 208 * sixMultDelta k ^ 4 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
          have hik : p.1 ≤ k := (Finset.mem_Icc.mp (hS₁ k hi)).2
          have hjk : p.2 ≤ k := (Finset.mem_Icc.mp (hS₂ k hj)).2
          dsimp [X']; simp only [hk, ↓reduceIte]
          exact reg2X_sub_bound hk hik hjk
      _ = ((S₁ k ×ˢ S₂ k).card : ℝ) * (208 * sixMultDelta k ^ 4) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ 2 * (208 * sixMultDelta k ^ 4) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsum : Tendsto (fun k : ℕ ↦ ∑ p ∈ S₁ k ×ˢ S₂ k, X' k p) atTop (𝓝 (I₂ / (s : ℝ) ^ 2)) := by
    have hadd := hsum_main.add hsum_err
    rw [add_zero] at hadd
    exact hadd.congr fun k ↦
      (Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun p _ ↦ by ring))
  have hprod := tendsto_prod_one_sub_of_order1 (fun k ↦ S₁ k ×ˢ S₂ k) X' M₂
    (I₂ / (s : ℝ) ^ 2) hX'_bd hM₂ hsq hsum
  have hC2_eq : Real.exp (-I₂) = sixMultC2 := by
    dsimp [I₂]
    rw [integral_sixMultH2, sixMultC2_def]
    congr 1; ring
  rw [exp_rpow_inv_sq, hC2_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [regime2ProdGrid_def, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp [X', reg2X]; simp only [hk, ↓reduceIte]; ring

/-- Regime 2 limit on step-$s$ modular subgrids `modGrid k s (c₁ k) × modGrid k s (c₂ k)`. -/
theorem tendsto_regime2ProdGrid_modGrid {s : ℕ} (hs : 1 ≤ s) (c₁ c₂ : ℕ → ℕ) :
    Tendsto (fun k : ℕ ↦ regime2ProdGrid (modGrid k s (c₁ k)) (modGrid k s (c₂ k)) k)
      atTop (𝓝 (sixMultC2 ^ ((1 : ℝ) / (s : ℝ) ^ 2))) :=
  tendsto_regime2ProdGrid_of_riemannSum hs (fun k ↦ modGrid k s (c₁ k)) (fun k ↦ modGrid k s (c₂ k))
    (fun k _ h ↦ by simp only [modGrid_def, Finset.mem_filter] at h; exact h.1)
    (fun k _ h ↦ by simp only [modGrid_def, Finset.mem_filter] at h; exact h.1)
    (tendsto_riemannSum_modGrid_continuous (g := fun p : ℝ × ℝ ↦ sixMultH2 p.1 p.2)
      hs c₁ c₂ continuousOn_sixMultH2)

/-- Regime 2 limit on `modGrid k s (c₁ k) × modGridLt k s (c₂ k)`. -/
theorem tendsto_regime2ProdGrid_modGridLt {s : ℕ} (hs : 1 ≤ s) (c₁ c₂ : ℕ → ℕ) :
    Tendsto (fun k : ℕ ↦ regime2ProdGrid (modGrid k s (c₁ k)) (modGridLt k s (c₂ k)) k)
      atTop (𝓝 (sixMultC2 ^ ((1 : ℝ) / (s : ℝ) ^ 2))) :=
  tendsto_regime2ProdGrid_of_riemannSum hs
    (fun k ↦ modGrid k s (c₁ k)) (fun k ↦ modGridLt k s (c₂ k))
    (fun k _ h ↦ by simp only [modGrid_def, Finset.mem_filter] at h; exact h.1)
    (fun k _ h ↦ by
      simp only [modGridLt_def, Finset.mem_filter, Finset.mem_Icc] at h ⊢
      exact ⟨h.1.1, h.1.2.trans (Nat.sub_le k 1)⟩)
    (tendsto_riemannSum_modGrid_lt_of_tendsto (g := fun p : ℝ × ℝ ↦ sixMultH2 p.1 p.2)
      (B := 96) hs c₁ c₂
      (fun _ hx _ hy ↦ abs_sixMultH2_le hx.1 hx.2 hy.1 hy.2)
      (tendsto_riemannSum_modGrid_continuous (g := fun p : ℝ × ℝ ↦ sixMultH2 p.1 p.2)
        hs c₁ c₂ continuousOn_sixMultH2))

/-- Lemma: convergence of the Regime 2 product to $C_2$. -/
theorem tendsto_sixMultRegime2Prod :
    Tendsto sixMultRegime2Prod atTop (𝓝 sixMultC2) := by
  have h := tendsto_regime2ProdGrid_modGrid (s := 1) (le_refl 1) (fun _ ↦ 0) (fun _ ↦ 0)
  simp only [Nat.cast_one, one_pow, div_one, Real.rpow_one, modGrid_one, regime2ProdGrid_Icc] at h
  exact h

/-- Convergence of any $j = 0$ Regime 2 row product `regime2Row0Prod (S k) k` to $1$ for
$S_k \subseteq [1, k]$. -/
theorem tendsto_regime2Row0Prod (S : ℕ → Finset ℕ) (hS : ∀ k, S k ⊆ Finset.Icc 1 k) :
    Tendsto (fun k : ℕ ↦ regime2Row0Prod (S k) k) atTop (𝓝 1) := by
  set M₂ : ℕ → ℝ := fun k ↦ 96 * sixMultDelta k ^ 2 + 208 * sixMultDelta k ^ 4
  have hδ_zero : Tendsto sixMultDelta atTop (𝓝 0) := tendsto_sixMultDelta_zero
  have hM₂ : Tendsto M₂ atTop (𝓝 0) := by
    have h1 := (hδ_zero.pow 2).const_mul 96 |>.add ((hδ_zero.pow 4).const_mul 208)
    simpa [M₂] using h1
  let X' : ℕ → ℕ → ℝ := fun k i ↦ if 1 ≤ k then reg2X k i 0 else 0
  have hX'_bd : ∀ k, ∀ i ∈ S k, |X' k i| ≤ M₂ k := by
    intro k i hi; dsimp [X']; split_ifs with hk
    · have hik : i ≤ k := (Finset.mem_Icc.mp (hS k hi)).2
      have hδ := sixMultDelta_pos hk
      have hx0 : 0 ≤ (i : ℝ) * sixMultDelta k := mul_nonneg (Nat.cast_nonneg _) hδ.le
      have hx1 : (i : ℝ) * sixMultDelta k ≤ Real.pi / 6 := k_mul_sixMultDelta hk ▸
        mul_le_mul_of_nonneg_right (by exact_mod_cast hik) hδ.le
      have hsub := reg2X_sub_bound hk hik (Nat.zero_le k)
      have hH2 := abs_sixMultH2_le hx0 hx1 le_rfl (by positivity [Real.pi_pos])
      have htri := abs_sub_abs_le_abs_sub (reg2X k i 0)
        (sixMultDelta k ^ 2 * sixMultH2 ((i : ℝ) * sixMultDelta k) ((0 : ℕ) * sixMultDelta k))
      rw [Nat.cast_zero, zero_mul] at htri hsub
      rw [abs_mul, abs_of_nonneg (sq_nonneg (sixMultDelta k))] at htri
      dsimp [M₂]; nlinarith [sq_nonneg (sixMultDelta k)]
    · rw [abs_zero]; exact add_nonneg (by positivity) (by positivity)
  have hlin_bd : Tendsto (fun k : ℕ ↦ (k : ℝ) * M₂ k) atTop (𝓝 0) := by
    have hkδ : Tendsto (fun k : ℕ ↦ (k : ℝ) * sixMultDelta k) atTop (𝓝 (Real.pi / 6)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact (k_mul_sixMultDelta hk).symm
    have hmul := hkδ.mul (hδ_zero.mul
      ((tendsto_const_nhds (x := (96 : ℝ))).add ((hδ_zero.pow 2).const_mul 208)))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero] at hmul
    exact hmul.congr fun k ↦ by dsimp [M₂]; ring
  have hsum : Tendsto (fun k : ℕ ↦ ∑ i ∈ S k, X' k i) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlin_bd (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with k _
    rw [Real.norm_eq_abs]
    have hcard : ((S k).card : ℝ) ≤ k :=
      Nat.cast_le.mpr ((Finset.card_le_card (hS k)).trans (by simp))
    calc |∑ i ∈ S k, X' k i| ≤ ∑ i ∈ S k, |X' k i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S k, M₂ k := Finset.sum_le_sum fun i hi ↦ hX'_bd k i hi
      _ = ((S k).card : ℝ) * M₂ k := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * M₂ k :=
          mul_le_mul_of_nonneg_right hcard (add_nonneg (by positivity) (by positivity))
  have hsq : Tendsto (fun k : ℕ ↦ ∑ i ∈ S k, X' k i ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦ ((k : ℝ) * M₂ k) * M₂ k) atTop (𝓝 0) := by
      simpa using hlin_bd.mul hM₂
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with k _
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hcard : ((S k).card : ℝ) ≤ k :=
      Nat.cast_le.mpr ((Finset.card_le_card (hS k)).trans (by simp))
    calc ∑ i ∈ S k, X' k i ^ 2 ≤ ∑ _i ∈ S k, M₂ k ^ 2 := Finset.sum_le_sum fun i hi ↦ by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hX'_bd k i hi) 2
      _ = ((S k).card : ℝ) * M₂ k ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * M₂ k ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = ((k : ℝ) * M₂ k) * M₂ k := by ring
  have hprod := tendsto_prod_one_sub_of_order1 S X' M₂ 0 hX'_bd hM₂ hsq hsum
  rw [neg_zero, Real.exp_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [regime2Row0Prod_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp [X', reg2X]; simp only [hk, ↓reduceIte]; ring

/-- Convergence of the junction boundary product `sixMultRegime2BdyProd k` to $1$. -/
theorem tendsto_sixMultRegime2BdyProd :
    Tendsto sixMultRegime2BdyProd atTop (𝓝 1) := by
  let bdyU : ℕ → ℕ → ℝ := fun k i ↦
    Real.sin (sixMultDelta k / 2) ^ 2 /
      Real.cos ((i : ℝ) * sixMultDelta k - Real.pi / 6) ^ 2
  let M : ℕ → ℝ := fun k ↦ sixMultDelta k ^ 2 / 3
  have hδ_zero : Tendsto sixMultDelta atTop (𝓝 0) := tendsto_sixMultDelta_zero
  have hM : Tendsto M atTop (𝓝 0) := by
    simpa [M] using ((hδ_zero.pow 2).div_const 3)
  have hbdy_bd : ∀ k : ℕ, 1 ≤ k → ∀ i ∈ Finset.Icc 1 k, |bdyU k i| ≤ M k := by
    intro k hk i hi
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
    have hδ := sixMultDelta_pos hk
    have hx0 : 0 ≤ (i : ℝ) * sixMultDelta k := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have hx1 : (i : ℝ) * sixMultDelta k ≤ Real.pi / 6 := k_mul_sixMultDelta hk ▸
      mul_le_mul_of_nonneg_right (by exact_mod_cast hik) hδ.le
    have hc : Real.sqrt 3 / 2 ≤ Real.cos ((i : ℝ) * sixMultDelta k - Real.pi / 6) :=
      cos_sub_ge_sqrt_three_div_two hx0 hx1 (by positivity [Real.pi_pos]) (le_refl _)
    have hc2 : 3 / 4 ≤ Real.cos ((i : ℝ) * sixMultDelta k - Real.pi / 6) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hc 2
      rwa [div_pow, Real.sq_sqrt (by norm_num), show (2 : ℝ) ^ 2 = 4 by norm_num] at this
    have hs : |Real.sin (sixMultDelta k / 2)| ≤ sixMultDelta k / 2 :=
      (Real.abs_sin_le_abs).trans_eq (abs_of_nonneg (by positivity))
    have hs2 : Real.sin (sixMultDelta k / 2) ^ 2 ≤ sixMultDelta k ^ 2 / 4 := by
      calc Real.sin (sixMultDelta k / 2) ^ 2
          = |Real.sin (sixMultDelta k / 2)| ^ 2 := (sq_abs _).symm
        _ ≤ (sixMultDelta k / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
        _ = sixMultDelta k ^ 2 / 4 := by ring
    have hnn : 0 ≤ bdyU k i := by dsimp [bdyU]; positivity
    rw [abs_of_nonneg hnn]; dsimp [bdyU, M]
    calc Real.sin (sixMultDelta k / 2) ^ 2 /
          Real.cos ((i : ℝ) * sixMultDelta k - Real.pi / 6) ^ 2
        ≤ (sixMultDelta k ^ 2 / 4) / (3 / 4) :=
          div_le_div₀ (by positivity) hs2 (by positivity) hc2
      _ = sixMultDelta k ^ 2 / 3 := by ring
  let bdyU' : ℕ → ℕ → ℝ := fun k i ↦ if 1 ≤ k then bdyU k i else 0
  have hbdy'_bd : ∀ k, ∀ i ∈ Finset.Icc 1 k, |bdyU' k i| ≤ M k := by
    intro k i hi; dsimp [bdyU']; split_ifs with hk
    · exact hbdy_bd k hk i hi
    · rw [abs_zero]; dsimp [M]; positivity
  have hkM : Tendsto (fun k : ℕ ↦ (k : ℝ) * M k) atTop (𝓝 0) := by
    have hkδ : Tendsto (fun k : ℕ ↦ (k : ℝ) * sixMultDelta k) atTop (𝓝 (Real.pi / 6)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact (k_mul_sixMultDelta hk).symm
    have hmul := (hkδ.mul hδ_zero).div_const 3
    rw [mul_zero, zero_div] at hmul
    exact hmul.congr fun k ↦ by dsimp [M]; ring
  have hsum : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, bdyU' k i) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hkM (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with k _
    rw [Real.norm_eq_abs]
    calc |∑ i ∈ Finset.Icc 1 k, bdyU' k i| ≤ ∑ i ∈ Finset.Icc 1 k, |bdyU' k i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Icc 1 k, M k := Finset.sum_le_sum fun i hi ↦ hbdy'_bd k i hi
      _ = (k : ℝ) * M k := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsq : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 k, bdyU' k i ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦ ((k : ℝ) * M k) * M k) atTop (𝓝 0) := by
      simpa using hkM.mul hM
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with k _
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ i ∈ Finset.Icc 1 k, bdyU' k i ^ 2 ≤ ∑ _i ∈ Finset.Icc 1 k, M k ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbdy'_bd k i hi) 2
      _ = (k : ℝ) * M k ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((k : ℝ) * M k) * M k := by ring
  have hprod := tendsto_prod_one_sub_of_order1 (fun k ↦ Finset.Icc 1 k) bdyU' M 0
    hbdy'_bd hM hsq hsum
  rw [neg_zero, Real.exp_zero] at hprod
  have hpow2 : Tendsto (fun k : ℕ ↦ (∏ i ∈ Finset.Icc 1 k, (1 - bdyU' k i)) ^ 2) atTop (𝓝 1) := by
    simpa using hprod.pow 2
  refine hpow2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [sixMultRegime2BdyProd_def, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [sixMultRegime2BdyProd_factor_eq hk (Finset.mem_Icc.mp hi).2]
  dsimp [bdyU', bdyU]; simp only [hk, ↓reduceIte]

/-! ### 4. Regime 3 Limit (`lem:4thregime`) -/

private noncomputable def reg3X (k i j : ℕ) : ℝ :=
  1 - sixMultNatRatio k (k - i) (4 * k - j)

private lemma reg3X_eq {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    let δ := sixMultDelta k
    let u := (i : ℝ) * δ - (j : ℝ) * δ
    reg3X k i j =
      Real.sin (δ / 2) ^ 2 * (1 - Real.tan u ^ 2) - Real.sin δ * Real.tan u := by
  intro δ u
  have hδ := sixMultDelta_pos hk
  have hkδ := k_mul_sixMultDelta hk
  have hx0 : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hy0 : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hx1 : (i : ℝ) * δ ≤ Real.pi / 6 :=
    hkδ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ.le
  have hy1 : (j : ℝ) * δ ≤ Real.pi / 6 :=
    hkδ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ.le
  have hcos_ge := cos_sub_ge_sqrt_three_div_two hx0 hx1 hy0 hy1
  have hcos_pos : 0 < Real.cos u := by
    have : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    linarith
  rw [reg3X, sixMultNatRatio_def, norm_sq_sixMultYNat_regime3 hk hi hj,
    norm_sq_sixMultXNat_opp hk hi hj]
  change 1 - Real.cos (u - δ / 2) ^ 2 / Real.cos u ^ 2 = _
  rw [Real.cos_sub, Real.tan_eq_sin_div_cos,
    show Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) by
      rw [← Real.sin_two_mul]; congr 1; ring]
  field_simp [hcos_pos.ne']
  linear_combination -Real.cos u ^ 2 * Real.cos_sq_add_sin_sq (δ / 2)

private lemma abs_tan_sub_le_one {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 6)
    (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 6) : |Real.tan (x - y)| ≤ 1 := by
  have hc := cos_sub_ge_sqrt_three_div_two hx0 hx1 hy0 hy1
  have hc_pos : 0 < Real.cos (x - y) := by
    have : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    linarith
  have hs_le : |Real.sin (x - y)| ≤ 1 / 2 := by
    have h3 : |Real.sin (x - y)| ≤ Real.sin (Real.pi / 6) := by
      rcases le_total 0 (x - y) with h | h
      · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]))]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) (by linarith)
      · rw [← abs_neg, ← Real.sin_neg, neg_sub]
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [Real.pi_pos]))]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) (by linarith)
    rwa [Real.sin_pi_div_six] at h3
  have hrt3 : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hc_pos, div_le_one hc_pos]
  exact hs_le.trans (hrt3.trans hc)

private lemma reg3X_abs_le {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    |reg3X k i j| ≤ 2 * sixMultDelta k := by
  set δ := sixMultDelta k
  set u := (i : ℝ) * δ - (j : ℝ) * δ
  have hδpos := sixMultDelta_pos hk
  have hδle : δ ≤ 1 := (sixMultDelta_le_pi_div_six hk).trans (by linarith [Real.pi_le_four])
  have hkδ := k_mul_sixMultDelta hk
  have hx0 : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδpos.le
  have hy0 : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδpos.le
  have hx1 : (i : ℝ) * δ ≤ Real.pi / 6 :=
    hkδ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδpos.le
  have hy1 : (j : ℝ) * δ ≤ Real.pi / 6 :=
    hkδ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδpos.le
  have htan_bd := abs_tan_sub_le_one hx0 hx1 hy0 hy1
  have htan_sq : Real.tan u ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) htan_bd 2).trans_eq (one_pow 2)
  have h1mt_bd : |1 - Real.tan u ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr htan_sq)]; linarith [sq_nonneg (Real.tan u)]
  have hs_half : |Real.sin (δ / 2)| ≤ δ / 2 :=
    (Real.abs_sin_le_abs).trans_eq (abs_of_nonneg (by positivity))
  have hs_full : |Real.sin δ| ≤ δ :=
    (Real.abs_sin_le_abs).trans_eq (abs_of_nonneg hδpos.le)
  have hXeq := reg3X_eq hk hi hj
  dsimp only at hXeq
  rw [hXeq]
  have ht1 : |Real.sin (δ / 2) ^ 2 * (1 - Real.tan u ^ 2)| ≤ δ ^ 2 / 4 := by
    rw [abs_mul, abs_pow]
    calc |Real.sin (δ / 2)| ^ 2 * |1 - Real.tan u ^ 2|
        ≤ (δ / 2) ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs_half 2)
          h1mt_bd (abs_nonneg _) (by positivity)
      _ = δ ^ 2 / 4 := by ring
  have ht2 : |Real.sin δ * Real.tan u| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_mul hs_full htan_bd (abs_nonneg _) hδpos.le).trans_eq (mul_one _)
  calc |Real.sin (δ / 2) ^ 2 * (1 - Real.tan u ^ 2) - Real.sin δ * Real.tan u|
      ≤ |Real.sin (δ / 2) ^ 2 * (1 - Real.tan u ^ 2)| + |Real.sin δ * Real.tan u| := abs_sub _ _
    _ ≤ δ ^ 2 / 4 + δ := add_le_add ht1 ht2
    _ ≤ 2 * δ := by nlinarith [hδpos.le, hδle]

private lemma reg3X_taylor_err {k i j : ℕ} (hk : 1 ≤ k) (hi : i ≤ k) (hj : j ≤ k) :
    |(reg3X k i j + reg3X k i j ^ 2 / 2) -
      (-Real.sin (sixMultDelta k) * Real.tan ((i : ℝ) * sixMultDelta k -
          (j : ℝ) * sixMultDelta k) +
        (sixMultDelta k ^ 2 / 4) *
          sixMultH3 ((i : ℝ) * sixMultDelta k) ((j : ℝ) * sixMultDelta k))| ≤
      3 * sixMultDelta k ^ 3 := by
  set δ := sixMultDelta k
  set u := (i : ℝ) * δ - (j : ℝ) * δ
  have hδpos := sixMultDelta_pos hk
  have hδle : δ ≤ 1 := (sixMultDelta_le_pi_div_six hk).trans (by linarith [Real.pi_le_four])
  have hkδ := k_mul_sixMultDelta hk
  have hx0 : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδpos.le
  have hy0 : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδpos.le
  have hx1 : (i : ℝ) * δ ≤ Real.pi / 6 :=
    hkδ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδpos.le
  have hy1 : (j : ℝ) * δ ≤ Real.pi / 6 :=
    hkδ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδpos.le
  have htan_bd := abs_tan_sub_le_one hx0 hx1 hy0 hy1
  have htan_sq : Real.tan u ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) htan_bd 2).trans_eq (one_pow 2)
  have h1mt_bd : |1 - Real.tan u ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr htan_sq)]; linarith [sq_nonneg (Real.tan u)]
  have hs_half : |Real.sin (δ / 2)| ≤ δ / 2 :=
    (Real.abs_sin_le_abs).trans_eq (abs_of_nonneg (by positivity))
  have hs_full : |Real.sin δ| ≤ δ :=
    (Real.abs_sin_le_abs).trans_eq (abs_of_nonneg hδpos.le)
  have hXeq := reg3X_eq hk hi hj
  dsimp only at hXeq
  have hcos_pos : 0 < Real.cos u := by
    have := cos_sub_ge_sqrt_three_div_two hx0 hx1 hy0 hy1
    have : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    linarith
  have hH3_eq : sixMultH3 ((i : ℝ) * δ) ((j : ℝ) * δ) = 1 + Real.tan u ^ 2 := by
    rw [sixMultH3_def, Real.tan_eq_sin_div_cos, div_pow,
      one_add_div (pow_ne_zero 2 hcos_pos.ne'), Real.cos_sq_add_sin_sq]
  set s₂ := Real.sin (δ / 2)
  set s₁ := Real.sin δ
  set T := Real.tan u
  have hdiff_id : (reg3X k i j + reg3X k i j ^ 2 / 2) -
      (-s₁ * T + (δ ^ 2 / 4) * sixMultH3 ((i : ℝ) * δ) ((j : ℝ) * δ)) =
      (s₂ ^ 2 - δ ^ 2 / 4) * (1 - T ^ 2) + (s₁ ^ 2 - δ ^ 2) * T ^ 2 / 2 +
        (s₂ ^ 4 * (1 - T ^ 2) ^ 2 - 2 * s₁ * T * s₂ ^ 2 * (1 - T ^ 2)) / 2 := by
    rw [hXeq, hH3_eq]; dsimp [s₂, s₁, T]; ring
  have hs2_err : |s₂ ^ 2 - δ ^ 2 / 4| ≤ δ ^ 4 / 8 := by
    have h1 : |s₂ - δ / 2| ≤ (δ / 2) ^ 3 :=
      (abs_sin_sub_le (δ / 2)).trans_eq (by rw [abs_of_nonneg (by positivity : 0 ≤ δ / 2)])
    have h2 : |s₂ + δ / 2| ≤ δ := by
      rw [abs_of_nonneg (add_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith only [Real.pi_gt_three, hδle, hδpos])) (by positivity))]
      have hsin_le := Real.sin_le (by positivity : 0 ≤ δ / 2)
      linarith only [hsin_le]
    rw [show s₂ ^ 2 - δ ^ 2 / 4 = (s₂ - δ / 2) * (s₂ + δ / 2) by ring, abs_mul]
    calc |s₂ - δ / 2| * |s₂ + δ / 2| ≤ (δ / 2) ^ 3 * δ :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = δ ^ 4 / 8 := by ring
  have hs1_err : |s₁ ^ 2 - δ ^ 2| ≤ 2 * δ ^ 4 := by
    have h1 : |s₁ - δ| ≤ δ ^ 3 :=
      (abs_sin_sub_le δ).trans_eq (by rw [abs_of_nonneg hδpos.le])
    have h2 : |s₁ + δ| ≤ 2 * δ := by
      rw [abs_of_nonneg (add_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hδpos.le
        (by linarith only [Real.pi_gt_three, hδle])) hδpos.le)]
      have hsin_le := Real.sin_le hδpos.le
      linarith only [hsin_le]
    rw [show s₁ ^ 2 - δ ^ 2 = (s₁ - δ) * (s₁ + δ) by ring, abs_mul]
    calc |s₁ - δ| * |s₁ + δ| ≤ δ ^ 3 * (2 * δ) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 * δ ^ 4 := by ring
  have hterm1 : |(s₂ ^ 2 - δ ^ 2 / 4) * (1 - T ^ 2)| ≤ δ ^ 4 / 8 := by
    rw [abs_mul]
    exact (mul_le_mul hs2_err h1mt_bd (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hterm2 : |(s₁ ^ 2 - δ ^ 2) * T ^ 2 / 2| ≤ δ ^ 4 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |s₁ ^ 2 - δ ^ 2| * |T ^ 2| / 2 ≤ (2 * δ ^ 4) * 1 / 2 := by
          gcongr; rw [abs_of_nonneg (sq_nonneg _)]; exact htan_sq
      _ = δ ^ 4 := by ring
  have hterm3 : |(s₂ ^ 4 * (1 - T ^ 2) ^ 2 - 2 * s₁ * T * s₂ ^ 2 * (1 - T ^ 2)) / 2| ≤
      δ ^ 3 := by
    have ha : |s₂ ^ 4 * (1 - T ^ 2) ^ 2| ≤ δ ^ 4 / 16 := by
      rw [abs_mul, abs_pow, abs_pow]
      calc |s₂| ^ 4 * |1 - T ^ 2| ^ 2 ≤ (δ / 2) ^ 4 * 1 ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs_half 4)
              (pow_le_pow_left₀ (abs_nonneg _) h1mt_bd 2) (by positivity) (by positivity)
        _ = δ ^ 4 / 16 := by ring
    have hb : |2 * s₁ * T * s₂ ^ 2 * (1 - T ^ 2)| ≤ δ ^ 3 / 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_pow]
      have h1 : 2 * |s₁| * |T| ≤ 2 * δ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs_full (by norm_num)) htan_bd
          (abs_nonneg _) (by positivity)
      have h2 : |s₂| ^ 2 ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs_half 2
      have h3 : (2 * |s₁| * |T|) * |s₂| ^ 2 ≤ (2 * δ * 1) * (δ / 2) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      calc 2 * |s₁| * |T| * |s₂| ^ 2 * |1 - T ^ 2|
          ≤ ((2 * δ * 1) * (δ / 2) ^ 2) * 1 := mul_le_mul h3 h1mt_bd (abs_nonneg _) (by positivity)
        _ = δ ^ 3 / 2 := by ring
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hab : |s₂ ^ 4 * (1 - T ^ 2) ^ 2 - 2 * s₁ * T * s₂ ^ 2 * (1 - T ^ 2)| ≤
        δ ^ 4 / 16 + δ ^ 3 / 2 := (abs_sub _ _).trans (add_le_add ha hb)
    have hδ4 : δ ^ 4 ≤ δ ^ 3 := by nlinarith only [pow_nonneg hδpos.le 3, hδle]
    linarith only [hab, hδ4, pow_nonneg hδpos.le 3]
  rw [hdiff_id]
  have hδ4 : δ ^ 4 ≤ δ ^ 3 := by nlinarith only [pow_nonneg hδpos.le 3, hδle]
  calc |(s₂ ^ 2 - δ ^ 2 / 4) * (1 - T ^ 2) + (s₁ ^ 2 - δ ^ 2) * T ^ 2 / 2 +
          (s₂ ^ 4 * (1 - T ^ 2) ^ 2 - 2 * s₁ * T * s₂ ^ 2 * (1 - T ^ 2)) / 2|
      ≤ |(s₂ ^ 2 - δ ^ 2 / 4) * (1 - T ^ 2) + (s₁ ^ 2 - δ ^ 2) * T ^ 2 / 2| +
          |(s₂ ^ 4 * (1 - T ^ 2) ^ 2 - 2 * s₁ * T * s₂ ^ 2 * (1 - T ^ 2)) / 2| := abs_add_le _ _
    _ ≤ |(s₂ ^ 2 - δ ^ 2 / 4) * (1 - T ^ 2)| + |(s₁ ^ 2 - δ ^ 2) * T ^ 2 / 2| +
          |(s₂ ^ 4 * (1 - T ^ 2) ^ 2 - 2 * s₁ * T * s₂ ^ 2 * (1 - T ^ 2)) / 2| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ δ ^ 4 / 8 + δ ^ 4 + δ ^ 3 := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ ≤ 3 * δ ^ 3 := by linarith only [hδ4, pow_nonneg hδpos.le 3]

private lemma sum_tan_sub_symm_eq_zero (S : Finset ℕ) (δ : ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, Real.tan ((i : ℝ) * δ - (j : ℝ) * δ) = 0 := by
  set A := ∑ i ∈ S, ∑ j ∈ S, Real.tan ((i : ℝ) * δ - (j : ℝ) * δ)
  have hneg : A = -A := by
    calc A = ∑ j ∈ S, ∑ i ∈ S, Real.tan ((i : ℝ) * δ - (j : ℝ) * δ) := Finset.sum_comm
      _ = ∑ i ∈ S, ∑ j ∈ S, Real.tan ((j : ℝ) * δ - (i : ℝ) * δ) := rfl
      _ = ∑ i ∈ S, ∑ j ∈ S, -Real.tan ((i : ℝ) * δ - (j : ℝ) * δ) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show (j : ℝ) * δ - (i : ℝ) * δ = -((i : ℝ) * δ - (j : ℝ) * δ) by ring, Real.tan_neg]
      _ = -A := by simp only [Finset.sum_neg_distrib, A]
  linarith

private lemma tendsto_regime3ProdGrid_of_riemannSum {s : ℕ} (hs : 1 ≤ s) (S : ℕ → Finset ℕ)
    (hS : ∀ k, S k ⊆ Finset.Icc 1 k)
    (hriem : Tendsto (fun k : ℕ ↦ ((s : ℝ) * sixMultDelta k) ^ 2 *
        ∑ i ∈ S k, ∑ j ∈ S k,
          sixMultH3 ((i : ℝ) * sixMultDelta k) ((j : ℝ) * sixMultDelta k))
      atTop (𝓝 (∫ y in (0 : ℝ)..(Real.pi / 6), ∫ x in (0 : ℝ)..(Real.pi / 6), sixMultH3 x y))) :
    Tendsto (fun k : ℕ ↦ regime3ProdGrid (S k) k) atTop
      (𝓝 (Real.exp (-Real.log (4 / 3) / 4) ^ ((1 : ℝ) / (s : ℝ) ^ 2))) := by
  set M₃ : ℕ → ℝ := fun k ↦ 2 * sixMultDelta k
  have hδ_zero : Tendsto sixMultDelta atTop (𝓝 0) := tendsto_sixMultDelta_zero
  have hM₃ : Tendsto M₃ atTop (𝓝 0) := by simpa [M₃] using hδ_zero.const_mul 2
  let X' : ℕ → ℕ × ℕ → ℝ := fun k p ↦ if 1 ≤ k then reg3X k p.1 p.2 else 0
  have hX'_bd : ∀ k, ∀ p ∈ S k ×ˢ S k, |X' k p| ≤ M₃ k := by
    intro k p hp; dsimp [X']; split_ifs with hk
    · obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
      exact reg3X_abs_le hk (Finset.mem_Icc.mp (hS k hi)).2
        (Finset.mem_Icc.mp (hS k hj)).2
    · rw [abs_zero]; dsimp [M₃]; rw [sixMultDelta_def]; positivity
  have hcube : Tendsto (fun k : ℕ ↦ ∑ p ∈ S k ×ˢ S k, |X' k p| ^ 3) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (card_sq_delta_pow_three_tendsto_zero (C := 8))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hcard : ((S k ×ˢ S k).card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hc : (S k).card ≤ k := (Finset.card_le_card (hS k)).trans (by simp)
      rw [Finset.card_product, Nat.cast_mul, sq]
      exact mul_le_mul (Nat.cast_le.mpr hc) (Nat.cast_le.mpr hc) (by positivity) (by positivity)
    calc ∑ p ∈ S k ×ˢ S k, |X' k p| ^ 3 ≤ ∑ _p ∈ S k ×ˢ S k, M₃ k ^ 3 :=
          Finset.sum_le_sum fun p hp ↦ pow_le_pow_left₀ (abs_nonneg _) (hX'_bd k p hp) 3
      _ = ((S k ×ˢ S k).card : ℝ) * (8 * sixMultDelta k ^ 3) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; dsimp [M₃]; ring
      _ ≤ (k : ℝ) ^ 2 * (8 * sixMultDelta k ^ 3) :=
          mul_le_mul_of_nonneg_right hcard (by have := (sixMultDelta_pos hk).le; positivity)
  have hsum_main : Tendsto (fun k : ℕ ↦
      ∑ p ∈ S k ×ˢ S k,
        (-Real.sin (sixMultDelta k) * Real.tan ((p.1 : ℝ) * sixMultDelta k -
            (p.2 : ℝ) * sixMultDelta k) +
          (sixMultDelta k ^ 2 / 4) *
            sixMultH3 ((p.1 : ℝ) * sixMultDelta k) ((p.2 : ℝ) * sixMultDelta k)))
      atTop (𝓝 (Real.log (4 / 3) / 4 / (s : ℝ) ^ 2)) := by
    have hH3 := ((delta_sq_mul_inv_sq_tendsto hs hriem).const_mul (1 / 4 : ℝ))
    rw [integral_sixMultH3, show 1 / 4 * (Real.log (4 / 3) / (s : ℝ) ^ 2) =
      Real.log (4 / 3) / 4 / (s : ℝ) ^ 2 by ring] at hH3
    refine hH3.congr fun k ↦ ?_
    rw [Finset.sum_product]
    have hodd_sum : ∑ i ∈ S k, ∑ j ∈ S k,
        (-Real.sin (sixMultDelta k) *
          Real.tan ((i : ℝ) * sixMultDelta k - (j : ℝ) * sixMultDelta k)) = 0 := by
      simp_rw [← Finset.mul_sum, sum_tan_sub_symm_eq_zero, mul_zero]
    rw [show (∑ x ∈ S k, ∑ y ∈ S k,
        (-Real.sin (sixMultDelta k) * Real.tan ((x : ℝ) * sixMultDelta k -
            (y : ℝ) * sixMultDelta k) +
          sixMultDelta k ^ 2 / 4 *
            sixMultH3 ((x : ℝ) * sixMultDelta k) ((y : ℝ) * sixMultDelta k))) =
        (∑ x ∈ S k, ∑ y ∈ S k, -Real.sin (sixMultDelta k) *
          Real.tan ((x : ℝ) * sixMultDelta k - (y : ℝ) * sixMultDelta k)) +
        ∑ x ∈ S k, ∑ y ∈ S k, sixMultDelta k ^ 2 / 4 *
          sixMultH3 ((x : ℝ) * sixMultDelta k) ((y : ℝ) * sixMultDelta k) from
        by simp_rw [Finset.sum_add_distrib], hodd_sum, zero_add]
    simp_rw [← Finset.mul_sum]; ring
  have hsum_err : Tendsto (fun k : ℕ ↦
      ∑ p ∈ S k ×ˢ S k,
        ((X' k p + X' k p ^ 2 / 2) -
          (-Real.sin (sixMultDelta k) * Real.tan ((p.1 : ℝ) * sixMultDelta k -
              (p.2 : ℝ) * sixMultDelta k) +
            (sixMultDelta k ^ 2 / 4) *
              sixMultH3 ((p.1 : ℝ) * sixMultDelta k) ((p.2 : ℝ) * sixMultDelta k))))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (card_sq_delta_pow_three_tendsto_zero (C := 3))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_eq_abs]
    have hcard : ((S k ×ˢ S k).card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hc : (S k).card ≤ k := (Finset.card_le_card (hS k)).trans (by simp)
      rw [Finset.card_product, Nat.cast_mul, sq]
      exact mul_le_mul (Nat.cast_le.mpr hc) (Nat.cast_le.mpr hc) (by positivity) (by positivity)
    calc |∑ p ∈ S k ×ˢ S k, _|
        ≤ ∑ p ∈ S k ×ˢ S k, |X' k p + X' k p ^ 2 / 2 - _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S k ×ˢ S k, 3 * sixMultDelta k ^ 3 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
          dsimp [X']; simp only [hk, ↓reduceIte]
          exact reg3X_taylor_err hk (Finset.mem_Icc.mp (hS k hi)).2
            (Finset.mem_Icc.mp (hS k hj)).2
      _ = ((S k ×ˢ S k).card : ℝ) * (3 * sixMultDelta k ^ 3) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ 2 * (3 * sixMultDelta k ^ 3) :=
          mul_le_mul_of_nonneg_right hcard (by have := (sixMultDelta_pos hk).le; positivity)
  have hsum : Tendsto (fun k : ℕ ↦ ∑ p ∈ S k ×ˢ S k, (X' k p + X' k p ^ 2 / 2)) atTop
      (𝓝 (Real.log (4 / 3) / 4 / (s : ℝ) ^ 2)) := by
    have hadd := hsum_main.add hsum_err
    rw [add_zero] at hadd
    exact hadd.congr fun k ↦
      (Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun p _ ↦ by ring))
  have hprod := tendsto_prod_one_sub_of_order2 (fun k ↦ S k ×ˢ S k) X' M₃
    (Real.log (4 / 3) / 4 / (s : ℝ) ^ 2) hX'_bd hM₃ hcube hsum
  rw [show -(Real.log (4 / 3) / 4 / (s : ℝ) ^ 2) = -((Real.log (4 / 3) / 4) / (s : ℝ) ^ 2) by
        ring, exp_rpow_inv_sq,
    show -(Real.log (4 / 3) / 4) = -Real.log (4 / 3) / 4 by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [regime3ProdGrid_def, Finset.prod_product]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp [X', reg3X]; simp only [hk, ↓reduceIte]; ring

/-- Regime 3 limit on step-$s$ modular subgrids `modGrid k s (c k) × modGrid k s (c k)`. -/
theorem tendsto_regime3ProdGrid_modGrid {s : ℕ} (hs : 1 ≤ s) (c : ℕ → ℕ) :
    Tendsto (fun k : ℕ ↦ regime3ProdGrid (modGrid k s (c k)) k) atTop
      (𝓝 (Real.exp (-Real.log (4 / 3) / 4) ^ ((1 : ℝ) / (s : ℝ) ^ 2))) :=
  tendsto_regime3ProdGrid_of_riemannSum hs (fun k ↦ modGrid k s (c k))
    (fun k _ h ↦ by simp only [modGrid_def, Finset.mem_filter] at h; exact h.1)
    (tendsto_riemannSum_modGrid_continuous (g := fun p : ℝ × ℝ ↦ sixMultH3 p.1 p.2)
      hs c c continuousOn_sixMultH3)

/-- Lemma: convergence of `sixMultRegime3Prod k ^ 2` to
$C_3 = \sqrt{3}/2$. -/
theorem tendsto_sixMultRegime3Prod_sq :
    Tendsto (fun k : ℕ ↦ sixMultRegime3Prod k ^ 2) atTop (𝓝 sixMultC3) := by
  have h := tendsto_regime3ProdGrid_modGrid (s := 1) (le_refl 1) (fun _ ↦ 0)
  simp only [Nat.cast_one, one_pow, div_one, Real.rpow_one, modGrid_one, regime3ProdGrid_Icc] at h
  have hsq := h.pow 2
  have hval : Real.exp (-Real.log (4 / 3) / 4) ^ 2 = sixMultC3 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-Real.log (4 / 3) / 4) =
        -(1 / 2 : ℝ) * Real.log (4 / 3) by push_cast; ring,
      show -(1 / 2 : ℝ) * Real.log (4 / 3) = Real.log (Real.sqrt 3 / 2) by
        rw [Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by positivity) (by norm_num),
          Real.log_sqrt (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring,
      Real.exp_log (by positivity), sixMultC3_def]
  rwa [hval] at hsq

end Papers.arxiv_2603_07088
