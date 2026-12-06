module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugal Zhanlav, Lkhamsuren Altangerel,
   Khuder Otgondorj, "Adaptation and Development of Super Schemes for Unconstrained Optimization
   Problems", arXiv:2604.21526, https://arxiv.org/abs/2604.21526. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2604_21526.LocalConvergence1D

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local Fourth- and Sixth-Order Convergence in One Dimension (Corollary 1)

Higher-order local convergence theorems in dimension `n = 1` for `SS2` (Eq. (4)) and
`SS3` (Eq. (5)) from `arXiv:2604.21526` (`Corollary 1`, `lines 236–238`), proved via
second-order cancellation `α_k T_k = 1 / g'(x^*) + O(|x_k - x^*|^2)`:

- `ss2Step_1d_quartic_local`: `SS2` (Eq. (4)) achieves local order `4` for `C^3` maps
  with `g(x^*) = 0` and `g'(x^*) ≠ 0`.
- `ss3Step_1d_sextic_local`: `SS3` (Eq. (5)) achieves local order `6` for `C^3` maps
  with `g(x^*) = 0` and `g'(x^*) ≠ 0`.
-/

public section

open scoped Topology
open Filter Metric Set

namespace Papers.arxiv_2604_21526

section OneDimensionalHigherOrderRates

private lemma taylor_quad_err {g : ℝ → ℝ} {xStar c₁ c₂ K u : ℝ}
    (hK : 0 ≤ K) (hu1 : |u - xStar| ≤ 1)
    (htay : |g u - (c₁ * (u - xStar) + c₂ * (u - xStar) ^ 2)| ≤ K * |u - xStar| ^ 3) :
    |g u - c₁ * (u - xStar)| ≤ (|c₂| + K) * |u - xStar| ^ 2 := by
  have ht : |g u - c₁ * (u - xStar) - c₂ * (u - xStar) ^ 2| ≤ K * |u - xStar| ^ 3 := by
    simpa [sub_add_eq_sub_sub] using htay
  have hu32 : |u - xStar| ^ 3 ≤ |u - xStar| ^ 2 :=
    pow_le_pow_of_le_one (abs_nonneg (u - xStar)) hu1 (by omega)
  have htri := abs_add_le (g u - (c₁ * (u - xStar) + c₂ * (u - xStar) ^ 2)) (c₂ * (u - xStar) ^ 2)
  simp only [sub_add_eq_sub_sub, sub_add_cancel, abs_mul, abs_pow] at htri
  calc
    |g u - c₁ * (u - xStar)|
        ≤ |g u - c₁ * (u - xStar) - c₂ * (u - xStar) ^ 2| + |c₂| * |u - xStar| ^ 2 := htri
    _ ≤ K * |u - xStar| ^ 3 + |c₂| * |u - xStar| ^ 2 := by linarith only [ht]
    _ ≤ K * |u - xStar| ^ 2 + |c₂| * |u - xStar| ^ 2 := by gcongr
    _ = (|c₂| + K) * |u - xStar| ^ 2 := by ring

private lemma alpha_second_order_bound
    {c₁ c₂ K Bw e gx gw dw Rx Rw κ Mα2 : ℝ}
    (hc₁ : c₁ ≠ 0) (hdw_ne : dw ≠ 0) (hK : 0 ≤ K) (hBw : 0 ≤ Bw) (he1 : |e| ≤ 1)
    (hκ : κ = c₂ * (2 + c₁) / c₁)
    (hdw : dw = gw - gx)
    (hgx : gx = c₁ * e + c₂ * e ^ 2 + Rx)
    (hgw : gw = c₁ * (e + gx) + c₂ * (e + gx) ^ 2 + Rw)
    (hgx_ub : |gx| ≤ (3 / 2 : ℝ) * |c₁| * |e|)
    (hgx_err : |gx - c₁ * e| ≤ (|c₂| + K) * |e| ^ 2)
    (hRx : |Rx| ≤ K * |e| ^ 3)
    (hRw : |Rw| ≤ K * Bw ^ 3 * |e| ^ 3)
    (hdw_lb : (c₁ ^ 2 / 4) * |e| ≤ |dw|)
    (hMα2 : Mα2 = 4 * ((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
      (3 / 2 : ℝ) * c₁ ^ 2 * |κ| * |c₂| * (2 + (3 / 2 : ℝ) * |c₁|) +
      |c₁| * (1 + |κ|) * (K * Bw ^ 3 + K)) / c₁ ^ 4) :
    |gx / dw - (1 - κ * e) / c₁| ≤ Mα2 * |e| ^ 2 := by
  have he_ne : e ≠ 0 := by
    rintro rfl
    simp at hgx_ub hRw
    simp [hdw, hgw, hgx_ub, hRw] at hdw_ne
  have he_pos : 0 < |e| := abs_pos.mpr he_ne
  have hc₁_pos : 0 < |c₁| := abs_pos.mpr hc₁
  have hdw_pos : 0 < |dw| := abs_pos.mpr hdw_ne
  have hid :
      c₁ ^ 2 * dw * (gx / dw - (1 - κ * e) / c₁) =
        -c₁ * c₂ * gx * (gx - c₁ * e) + c₁ * κ * c₂ * e * gx * (2 * e + gx) -
          c₁ * (1 - κ * e) * (Rw - Rx) := by
    have h1 : c₁ ^ 2 * dw * (gx / dw - (1 - κ * e) / c₁) =
        c₁ ^ 2 * gx - c₁ * (1 - κ * e) * dw := by
      field_simp [hc₁, hdw_ne]
    rw [h1, hκ, hdw, hgw, hgx]
    field_simp [hc₁]
    ring
  have ht1 : |-c₁ * c₂ * gx * (gx - c₁ * e)| ≤
      (3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) * |e| ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg]
    calc
      |c₁| * |c₂| * |gx| * |gx - c₁ * e|
          ≤ |c₁| * |c₂| * ((3 / 2 : ℝ) * |c₁| * |e|) * ((|c₂| + K) * |e| ^ 2) := by gcongr
      _ = (3 / 2 : ℝ) * |c₁| ^ 2 * |c₂| * (|c₂| + K) * |e| ^ 3 := by ring
      _ = (3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) * |e| ^ 3 := by rw [sq_abs]
  have h2egx : |2 * e + gx| ≤ (2 + (3 / 2 : ℝ) * |c₁|) * |e| := by
    calc
      |2 * e + gx| ≤ |2 * e| + |gx| := abs_add_le _ _
      _ = 2 * |e| + |gx| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |e| + (3 / 2 : ℝ) * |c₁| * |e| := by gcongr
      _ = (2 + (3 / 2 : ℝ) * |c₁|) * |e| := by ring
  have ht2 : |c₁ * κ * c₂ * e * gx * (2 * e + gx)| ≤
      (3 / 2 : ℝ) * c₁ ^ 2 * |κ| * |c₂| * (2 + (3 / 2 : ℝ) * |c₁|) * |e| ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
    calc
      |c₁| * |κ| * |c₂| * |e| * |gx| * |2 * e + gx|
          ≤ |c₁| * |κ| * |c₂| * |e| * ((3 / 2 : ℝ) * |c₁| * |e|) *
              ((2 + (3 / 2 : ℝ) * |c₁|) * |e|) := by gcongr
      _ = (3 / 2 : ℝ) * |c₁| ^ 2 * |κ| * |c₂| * (2 + (3 / 2 : ℝ) * |c₁|) * |e| ^ 3 := by ring
      _ = (3 / 2 : ℝ) * c₁ ^ 2 * |κ| * |c₂| * (2 + (3 / 2 : ℝ) * |c₁|) * |e| ^ 3 := by
          rw [sq_abs]
  have h1κe : |1 - κ * e| ≤ 1 + |κ| := by
    calc
      |1 - κ * e| ≤ |1| + |κ * e| := abs_sub _ _
      _ = 1 + |κ| * |e| := by rw [abs_one, abs_mul]
      _ ≤ 1 + |κ| * 1 := by gcongr
      _ = 1 + |κ| := by ring
  have hRwRx : |Rw - Rx| ≤ (K * Bw ^ 3 + K) * |e| ^ 3 := by
    calc
      |Rw - Rx| ≤ |Rw| + |Rx| := abs_sub _ _
      _ ≤ K * Bw ^ 3 * |e| ^ 3 + K * |e| ^ 3 := add_le_add hRw hRx
      _ = (K * Bw ^ 3 + K) * |e| ^ 3 := by ring
  have ht3 : |c₁ * (1 - κ * e) * (Rw - Rx)| ≤
      |c₁| * (1 + |κ|) * (K * Bw ^ 3 + K) * |e| ^ 3 := by
    rw [abs_mul, abs_mul]
    calc
      |c₁| * |1 - κ * e| * |Rw - Rx|
          ≤ |c₁| * (1 + |κ|) * ((K * Bw ^ 3 + K) * |e| ^ 3) := by gcongr
      _ = |c₁| * (1 + |κ|) * (K * Bw ^ 3 + K) * |e| ^ 3 := by ring
  have hnum : |c₁ ^ 2 * dw * (gx / dw - (1 - κ * e) / c₁)| ≤
      ((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
        (3 / 2 : ℝ) * c₁ ^ 2 * |κ| * |c₂| * (2 + (3 / 2 : ℝ) * |c₁|) +
        |c₁| * (1 + |κ|) * (K * Bw ^ 3 + K)) * |e| ^ 3 := by
    rw [hid]
    have htri1 := abs_sub (-c₁ * c₂ * gx * (gx - c₁ * e) + c₁ * κ * c₂ * e * gx * (2 * e + gx))
      (c₁ * (1 - κ * e) * (Rw - Rx))
    have htri2 := abs_add_le (-c₁ * c₂ * gx * (gx - c₁ * e))
      (c₁ * κ * c₂ * e * gx * (2 * e + gx))
    linarith only [htri1, htri2, ht1, ht2, ht3]
  rw [abs_mul, abs_mul, abs_pow, sq_abs] at hnum
  have hden_pos : 0 < c₁ ^ 2 * |dw| := by positivity
  rw [← le_div_iff₀' hden_pos] at hnum
  calc
    |gx / dw - (1 - κ * e) / c₁|
        ≤ (((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
            (3 / 2 : ℝ) * c₁ ^ 2 * |κ| * |c₂| * (2 + (3 / 2 : ℝ) * |c₁|) +
            |c₁| * (1 + |κ|) * (K * Bw ^ 3 + K)) * |e| ^ 3) / (c₁ ^ 2 * |dw|) := hnum
    _ ≤ (((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
            (3 / 2 : ℝ) * c₁ ^ 2 * |κ| * |c₂| * (2 + (3 / 2 : ℝ) * |c₁|) +
            |c₁| * (1 + |κ|) * (K * Bw ^ 3 + K)) * |e| ^ 3) /
          (c₁ ^ 2 * ((c₁ ^ 2 / 4) * |e|)) := by gcongr
    _ = Mα2 * |e| ^ 2 := by
        rw [hMα2]
        field_simp [hc₁, he_pos.ne']

private lemma ss1_second_order_bound
    {c₁ c₂ K Bw e gx gw dw dy Rx Rw My3 : ℝ}
    (hc₁ : c₁ ≠ 0) (hdw_ne : dw ≠ 0) (hK : 0 ≤ K) (hBw : 0 ≤ Bw) (he1 : |e| ≤ 1)
    (hdw : dw = gw - gx)
    (hdy : dy = e - gx ^ 2 / dw)
    (hgx : gx = c₁ * e + c₂ * e ^ 2 + Rx)
    (hgw : gw = c₁ * (e + gx) + c₂ * (e + gx) ^ 2 + Rw)
    (hgx_ub : |gx| ≤ (3 / 2 : ℝ) * |c₁| * |e|)
    (hgx_err : |gx - c₁ * e| ≤ (|c₂| + K) * |e| ^ 2)
    (hRx : |Rx| ≤ K * |e| ^ 3)
    (hRw : |Rw| ≤ K * Bw ^ 3 * |e| ^ 3)
    (hdw_lb : (c₁ ^ 2 / 4) * |e| ≤ |dw|)
    (hMy3 : My3 = 4 * ((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
      (3 / 2 : ℝ) * |c₁| * c₂ ^ 2 * |1 + c₁| * (2 + (3 / 2 : ℝ) * |c₁|) +
      |c₂| * |1 + c₁| * (K * Bw ^ 3 + K) +
      |c₁| * (K * Bw ^ 3 + K) +
      (3 / 2 : ℝ) * c₁ ^ 2 * K) / (|c₁| * c₁ ^ 2)) :
    |dy - (c₂ * (1 + c₁) / c₁) * e ^ 2| ≤ My3 * |e| ^ 3 := by
  by_cases he0 : e = 0
  · subst he0
    simp at hgx_ub
    simp [hdy, hgx_ub]
  · have he_pos : 0 < |e| := abs_pos.mpr he0
    have hc₁_pos : 0 < |c₁| := abs_pos.mpr hc₁
    have hdw_pos : 0 < |dw| := abs_pos.mpr hdw_ne
    have he54 : |e| ^ 5 ≤ |e| ^ 4 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
    have hid :
        c₁ * dw * (dy - (c₂ * (1 + c₁) / c₁) * e ^ 2) =
          c₁ * c₂ * e * gx * (gx - c₁ * e) -
            c₂ * (1 + c₁) * e ^ 2 * (c₂ * gx * (2 * e + gx) + (Rw - Rx)) +
            c₁ * e * (Rw - Rx) - c₁ * gx * Rx := by
      have h1 : c₁ * dw * (dy - (c₂ * (1 + c₁) / c₁) * e ^ 2) =
          c₁ * (e * dw - gx ^ 2) - c₂ * (1 + c₁) * e ^ 2 * dw := by
        rw [hdy]
        field_simp [hc₁, hdw_ne]
      rw [h1, hdw, hgw, hgx]
      ring
    have ht1 : |c₁ * c₂ * e * gx * (gx - c₁ * e)| ≤
        (3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) * |e| ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      calc
        |c₁| * |c₂| * |e| * |gx| * |gx - c₁ * e|
            ≤ |c₁| * |c₂| * |e| * ((3 / 2 : ℝ) * |c₁| * |e|) * ((|c₂| + K) * |e| ^ 2) := by
              gcongr
        _ = (3 / 2 : ℝ) * |c₁| ^ 2 * |c₂| * (|c₂| + K) * |e| ^ 4 := by ring
        _ = (3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) * |e| ^ 4 := by rw [sq_abs]
    have h2egx : |2 * e + gx| ≤ (2 + (3 / 2 : ℝ) * |c₁|) * |e| := by
      calc
        |2 * e + gx| ≤ |2 * e| + |gx| := abs_add_le _ _
        _ = 2 * |e| + |gx| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * |e| + (3 / 2 : ℝ) * |c₁| * |e| := by gcongr
        _ = (2 + (3 / 2 : ℝ) * |c₁|) * |e| := by ring
    have hRwRx : |Rw - Rx| ≤ (K * Bw ^ 3 + K) * |e| ^ 3 := by
      calc
        |Rw - Rx| ≤ |Rw| + |Rx| := abs_sub _ _
        _ ≤ K * Bw ^ 3 * |e| ^ 3 + K * |e| ^ 3 := add_le_add hRw hRx
        _ = (K * Bw ^ 3 + K) * |e| ^ 3 := by ring
    have hinner : |c₂ * gx * (2 * e + gx) + (Rw - Rx)| ≤
        (3 / 2 : ℝ) * |c₂| * |c₁| * (2 + (3 / 2 : ℝ) * |c₁|) * |e| ^ 2 +
          (K * Bw ^ 3 + K) * |e| ^ 3 := by
      have htri := abs_add_le (c₂ * gx * (2 * e + gx)) (Rw - Rx)
      rw [abs_mul, abs_mul] at htri
      calc
        |c₂ * gx * (2 * e + gx) + (Rw - Rx)|
            ≤ |c₂| * |gx| * |2 * e + gx| + |Rw - Rx| := htri
        _ ≤ |c₂| * ((3 / 2 : ℝ) * |c₁| * |e|) * ((2 + (3 / 2 : ℝ) * |c₁|) * |e|) +
              (K * Bw ^ 3 + K) * |e| ^ 3 := by gcongr
        _ = (3 / 2 : ℝ) * |c₂| * |c₁| * (2 + (3 / 2 : ℝ) * |c₁|) * |e| ^ 2 +
              (K * Bw ^ 3 + K) * |e| ^ 3 := by ring
    have ht2 : |c₂ * (1 + c₁) * e ^ 2 * (c₂ * gx * (2 * e + gx) + (Rw - Rx))| ≤
        ((3 / 2 : ℝ) * |c₁| * c₂ ^ 2 * |1 + c₁| * (2 + (3 / 2 : ℝ) * |c₁|) +
          |c₂| * |1 + c₁| * (K * Bw ^ 3 + K)) * |e| ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow]
      calc
        |c₂| * |1 + c₁| * |e| ^ 2 * |c₂ * gx * (2 * e + gx) + (Rw - Rx)|
            ≤ |c₂| * |1 + c₁| * |e| ^ 2 *
                ((3 / 2 : ℝ) * |c₂| * |c₁| * (2 + (3 / 2 : ℝ) * |c₁|) * |e| ^ 2 +
                  (K * Bw ^ 3 + K) * |e| ^ 3) := by gcongr
        _ = (3 / 2 : ℝ) * |c₁| * |c₂| ^ 2 * |1 + c₁| * (2 + (3 / 2 : ℝ) * |c₁|) * |e| ^ 4 +
              |c₂| * |1 + c₁| * (K * Bw ^ 3 + K) * |e| ^ 5 := by ring
        _ ≤ (3 / 2 : ℝ) * |c₁| * |c₂| ^ 2 * |1 + c₁| * (2 + (3 / 2 : ℝ) * |c₁|) * |e| ^ 4 +
              |c₂| * |1 + c₁| * (K * Bw ^ 3 + K) * |e| ^ 4 := by gcongr
        _ = ((3 / 2 : ℝ) * |c₁| * c₂ ^ 2 * |1 + c₁| * (2 + (3 / 2 : ℝ) * |c₁|) +
              |c₂| * |1 + c₁| * (K * Bw ^ 3 + K)) * |e| ^ 4 := by rw [sq_abs]; ring
    have ht3 : |c₁ * e * (Rw - Rx)| ≤ |c₁| * (K * Bw ^ 3 + K) * |e| ^ 4 := by
      rw [abs_mul, abs_mul]
      calc
        |c₁| * |e| * |Rw - Rx|
            ≤ |c₁| * |e| * ((K * Bw ^ 3 + K) * |e| ^ 3) := by gcongr
        _ = |c₁| * (K * Bw ^ 3 + K) * |e| ^ 4 := by ring
    have ht4 : |c₁ * gx * Rx| ≤ (3 / 2 : ℝ) * c₁ ^ 2 * K * |e| ^ 4 := by
      rw [abs_mul, abs_mul]
      calc
        |c₁| * |gx| * |Rx|
            ≤ |c₁| * ((3 / 2 : ℝ) * |c₁| * |e|) * (K * |e| ^ 3) := by gcongr
        _ = (3 / 2 : ℝ) * |c₁| ^ 2 * K * |e| ^ 4 := by ring
        _ = (3 / 2 : ℝ) * c₁ ^ 2 * K * |e| ^ 4 := by rw [sq_abs]
    have hnum : |c₁ * dw * (dy - (c₂ * (1 + c₁) / c₁) * e ^ 2)| ≤
        ((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
          (3 / 2 : ℝ) * |c₁| * c₂ ^ 2 * |1 + c₁| * (2 + (3 / 2 : ℝ) * |c₁|) +
          |c₂| * |1 + c₁| * (K * Bw ^ 3 + K) +
          |c₁| * (K * Bw ^ 3 + K) +
          (3 / 2 : ℝ) * c₁ ^ 2 * K) * |e| ^ 4 := by
      rw [hid]
      set A := c₁ * c₂ * e * gx * (gx - c₁ * e)
      set B := c₂ * (1 + c₁) * e ^ 2 * (c₂ * gx * (2 * e + gx) + (Rw - Rx))
      set C0 := c₁ * e * (Rw - Rx)
      set D := c₁ * gx * Rx
      have htri1 := abs_sub (A - B + C0) D
      have htri2 := abs_add_le (A - B) C0
      have htri3 := abs_sub A B
      linarith only [htri1, htri2, htri3, ht1, ht2, ht3, ht4]
    rw [abs_mul, abs_mul] at hnum
    have hden_pos : 0 < |c₁| * |dw| := by positivity
    rw [← le_div_iff₀' hden_pos] at hnum
    calc
      |dy - (c₂ * (1 + c₁) / c₁) * e ^ 2|
          ≤ (((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
              (3 / 2 : ℝ) * |c₁| * c₂ ^ 2 * |1 + c₁| * (2 + (3 / 2 : ℝ) * |c₁|) +
              |c₂| * |1 + c₁| * (K * Bw ^ 3 + K) +
              |c₁| * (K * Bw ^ 3 + K) +
              (3 / 2 : ℝ) * c₁ ^ 2 * K) * |e| ^ 4) / (|c₁| * |dw|) := hnum
      _ ≤ (((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
              (3 / 2 : ℝ) * |c₁| * c₂ ^ 2 * |1 + c₁| * (2 + (3 / 2 : ℝ) * |c₁|) +
              |c₂| * |1 + c₁| * (K * Bw ^ 3 + K) +
              |c₁| * (K * Bw ^ 3 + K) +
              (3 / 2 : ℝ) * c₁ ^ 2 * K) * |e| ^ 4) /
            (|c₁| * ((c₁ ^ 2 / 4) * |e|)) := by gcongr
      _ = My3 * |e| ^ 3 := by
          rw [hMy3]
          field_simp [hc₁, he_pos.ne']

private lemma accel_T_second_order_bound
    {c₁ c₂ K Bw Cy My3 e gx gw gy dy κ MT2 : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₁1 : 1 + c₁ ≠ 0) (hK : 0 ≤ K) (he1 : |e| ≤ 1)
    (hκ : κ = c₂ * (2 + c₁) / c₁)
    (hgx_lb : (|c₁| / 2) * |e| ≤ |gx|)
    (hgw_lb : (|c₁| * |1 + c₁| / 4) * |e| ≤ |gw|)
    (hgx_err : |gx - c₁ * e| ≤ (|c₂| + K) * |e| ^ 2)
    (hgw_err : |gw - c₁ * (e + gx)| ≤ (|c₂| + K) * Bw ^ 2 * |e| ^ 2)
    (hgy_err : |gy - c₁ * dy| ≤ (|c₂| + K) * Cy ^ 2 * |e| ^ 4)
    (hdy_err : |dy - (c₂ * (1 + c₁) / c₁) * e ^ 2| ≤ My3 * |e| ^ 3)
    (hMT2 : MT2 =
      2 * (|c₁| * ((|c₂| + K) * Cy ^ 2 + |c₁| * My3) +
        |c₂| * |1 + c₁| * (|c₂| + K)) / c₁ ^ 2 +
      4 * (|c₁| * ((|c₂| + K) * Cy ^ 2 + |c₁| * My3) +
        |c₂| * (|c₁| + Bw ^ 2) * (|c₂| + K)) / (c₁ ^ 2 * |1 + c₁|)) :
    |(1 + gy / gx + gy / gw) - (1 + κ * e)| ≤ MT2 * |e| ^ 2 := by
  by_cases he0 : e = 0
  · subst he0
    simp only [mul_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, abs_nonpos_iff] at hgy_err hdy_err
    have hdy0 : dy = 0 := sub_eq_zero.mp hdy_err
    have hgy0 : gy = 0 := by
      rw [hdy0, mul_zero, sub_zero] at hgy_err
      exact hgy_err
    simp [hgy0]
  · have he_pos : 0 < |e| := abs_pos.mpr he0
    have hc₁_pos : 0 < |c₁| := abs_pos.mpr hc₁
    have hc₁1_pos : 0 < |1 + c₁| := abs_pos.mpr hc₁1
    have hgx_pos : 0 < |gx| := lt_of_lt_of_le (mul_pos (half_pos hc₁_pos) he_pos) hgx_lb
    have hgw_pos : 0 < |gw| := lt_of_lt_of_le (mul_pos (by positivity) he_pos) hgw_lb
    have hgx_ne : gx ≠ 0 := abs_pos.mp hgx_pos
    have hgw_ne : gw ≠ 0 := abs_pos.mp hgw_pos
    have he43 : |e| ^ 4 ≤ |e| ^ 3 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
    set Mgy3 := (|c₂| + K) * Cy ^ 2 + |c₁| * My3
    have hgy2 : |gy - c₂ * (1 + c₁) * e ^ 2| ≤ Mgy3 * |e| ^ 3 := by
      have hid : gy - c₂ * (1 + c₁) * e ^ 2 =
          (gy - c₁ * dy) + c₁ * (dy - (c₂ * (1 + c₁) / c₁) * e ^ 2) := by
        field_simp [hc₁]; ring
      rw [hid]
      have htri := abs_add_le (gy - c₁ * dy) (c₁ * (dy - (c₂ * (1 + c₁) / c₁) * e ^ 2))
      rw [abs_mul] at htri
      calc
        |gy - c₁ * dy + c₁ * (dy - (c₂ * (1 + c₁) / c₁) * e ^ 2)|
            ≤ |gy - c₁ * dy| + |c₁| * |dy - (c₂ * (1 + c₁) / c₁) * e ^ 2| := htri
        _ ≤ (|c₂| + K) * Cy ^ 2 * |e| ^ 4 + |c₁| * (My3 * |e| ^ 3) := by gcongr
        _ ≤ (|c₂| + K) * Cy ^ 2 * |e| ^ 3 + |c₁| * (My3 * |e| ^ 3) := by gcongr
        _ = Mgy3 * |e| ^ 3 := by dsimp [Mgy3]; ring
    have hMgy3_nonneg : 0 ≤ Mgy3 :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hgy2) (by positivity)
    have hgw_lin : |gw - c₁ * (1 + c₁) * e| ≤ (|c₁| + Bw ^ 2) * (|c₂| + K) * |e| ^ 2 := by
      have hid : gw - c₁ * (1 + c₁) * e = (gw - c₁ * (e + gx)) + c₁ * (gx - c₁ * e) := by ring
      rw [hid]
      have htri := abs_add_le (gw - c₁ * (e + gx)) (c₁ * (gx - c₁ * e))
      rw [abs_mul] at htri
      calc
        |(gw - c₁ * (e + gx)) + c₁ * (gx - c₁ * e)|
            ≤ |gw - c₁ * (e + gx)| + |c₁| * |gx - c₁ * e| := htri
        _ ≤ (|c₂| + K) * Bw ^ 2 * |e| ^ 2 + |c₁| * ((|c₂| + K) * |e| ^ 2) := by gcongr
        _ = (|c₁| + Bw ^ 2) * (|c₂| + K) * |e| ^ 2 := by ring
    have hyx : |gy / gx - (c₂ * (1 + c₁) / c₁) * e| ≤
        (2 * (|c₁| * Mgy3 + |c₂| * |1 + c₁| * (|c₂| + K)) / c₁ ^ 2) * |e| ^ 2 := by
      have hid : c₁ * gx * (gy / gx - (c₂ * (1 + c₁) / c₁) * e) =
          c₁ * (gy - c₂ * (1 + c₁) * e ^ 2) - c₂ * (1 + c₁) * e * (gx - c₁ * e) := by
        field_simp [hc₁, hgx_ne]; ring
      have hnum : |c₁ * gx * (gy / gx - (c₂ * (1 + c₁) / c₁) * e)| ≤
          (|c₁| * Mgy3 + |c₂| * |1 + c₁| * (|c₂| + K)) * |e| ^ 3 := by
        rw [hid]
        have htri := abs_sub (c₁ * (gy - c₂ * (1 + c₁) * e ^ 2))
          (c₂ * (1 + c₁) * e * (gx - c₁ * e))
        rw [abs_mul, abs_mul, abs_mul, abs_mul] at htri
        calc
          |c₁ * (gy - c₂ * (1 + c₁) * e ^ 2) - c₂ * (1 + c₁) * e * (gx - c₁ * e)|
              ≤ |c₁| * |gy - c₂ * (1 + c₁) * e ^ 2| +
                  |c₂| * |1 + c₁| * |e| * |gx - c₁ * e| := htri
          _ ≤ |c₁| * (Mgy3 * |e| ^ 3) +
                |c₂| * |1 + c₁| * |e| * ((|c₂| + K) * |e| ^ 2) := by gcongr
          _ = (|c₁| * Mgy3 + |c₂| * |1 + c₁| * (|c₂| + K)) * |e| ^ 3 := by ring
      rw [abs_mul, abs_mul, mul_comm (|c₁| * |gx|)] at hnum
      have hdiv : |gy / gx - (c₂ * (1 + c₁) / c₁) * e| ≤
          ((|c₁| * Mgy3 + |c₂| * |1 + c₁| * (|c₂| + K)) * |e| ^ 3) / (|c₁| * |gx|) :=
        (le_div_iff₀ (by positivity)).mpr hnum
      have hnum_nonneg : 0 ≤ (|c₁| * Mgy3 + |c₂| * |1 + c₁| * (|c₂| + K)) * |e| ^ 3 := by
        positivity
      calc
        |gy / gx - (c₂ * (1 + c₁) / c₁) * e|
            ≤ ((|c₁| * Mgy3 + |c₂| * |1 + c₁| * (|c₂| + K)) * |e| ^ 3) / (|c₁| * |gx|) := hdiv
        _ ≤ ((|c₁| * Mgy3 + |c₂| * |1 + c₁| * (|c₂| + K)) * |e| ^ 3) /
              (|c₁| * ((|c₁| / 2) * |e|)) := by gcongr
        _ = (2 * (|c₁| * Mgy3 + |c₂| * |1 + c₁| * (|c₂| + K)) / c₁ ^ 2) * |e| ^ 2 := by
            rw [← sq_abs c₁]
            field_simp [hc₁_pos.ne', he_pos.ne']
    have hyw : |gy / gw - (c₂ / c₁) * e| ≤
        (4 * (|c₁| * Mgy3 + |c₂| * (|c₁| + Bw ^ 2) * (|c₂| + K)) /
          (c₁ ^ 2 * |1 + c₁|)) * |e| ^ 2 := by
      have hid : c₁ * gw * (gy / gw - (c₂ / c₁) * e) =
          c₁ * (gy - c₂ * (1 + c₁) * e ^ 2) - c₂ * e * (gw - c₁ * (1 + c₁) * e) := by
        field_simp [hc₁, hgw_ne]; ring
      have hnum : |c₁ * gw * (gy / gw - (c₂ / c₁) * e)| ≤
          (|c₁| * Mgy3 + |c₂| * (|c₁| + Bw ^ 2) * (|c₂| + K)) * |e| ^ 3 := by
        rw [hid]
        have htri := abs_sub (c₁ * (gy - c₂ * (1 + c₁) * e ^ 2))
          (c₂ * e * (gw - c₁ * (1 + c₁) * e))
        rw [abs_mul, abs_mul, abs_mul] at htri
        calc
          |c₁ * (gy - c₂ * (1 + c₁) * e ^ 2) - c₂ * e * (gw - c₁ * (1 + c₁) * e)|
              ≤ |c₁| * |gy - c₂ * (1 + c₁) * e ^ 2| +
                  |c₂| * |e| * |gw - c₁ * (1 + c₁) * e| := htri
          _ ≤ |c₁| * (Mgy3 * |e| ^ 3) +
                |c₂| * |e| * ((|c₁| + Bw ^ 2) * (|c₂| + K) * |e| ^ 2) := by gcongr
          _ = (|c₁| * Mgy3 + |c₂| * (|c₁| + Bw ^ 2) * (|c₂| + K)) * |e| ^ 3 := by ring
      rw [abs_mul, abs_mul, mul_comm (|c₁| * |gw|)] at hnum
      have hdiv : |gy / gw - (c₂ / c₁) * e| ≤
          ((|c₁| * Mgy3 + |c₂| * (|c₁| + Bw ^ 2) * (|c₂| + K)) * |e| ^ 3) / (|c₁| * |gw|) :=
        (le_div_iff₀ (by positivity)).mpr hnum
      have hnum_nonneg : 0 ≤ (|c₁| * Mgy3 + |c₂| * (|c₁| + Bw ^ 2) * (|c₂| + K)) * |e| ^ 3 := by
        positivity
      calc
        |gy / gw - (c₂ / c₁) * e|
            ≤ ((|c₁| * Mgy3 + |c₂| * (|c₁| + Bw ^ 2) * (|c₂| + K)) * |e| ^ 3) /
                (|c₁| * |gw|) := hdiv
        _ ≤ ((|c₁| * Mgy3 + |c₂| * (|c₁| + Bw ^ 2) * (|c₂| + K)) * |e| ^ 3) /
              (|c₁| * ((|c₁| * |1 + c₁| / 4) * |e|)) := by gcongr
        _ = (4 * (|c₁| * Mgy3 + |c₂| * (|c₁| + Bw ^ 2) * (|c₂| + K)) /
              (c₁ ^ 2 * |1 + c₁|)) * |e| ^ 2 := by
            rw [← sq_abs c₁]
            field_simp [hc₁_pos.ne', hc₁1_pos.ne', he_pos.ne']
    have hsplit : (1 + gy / gx + gy / gw) - (1 + κ * e) =
        (gy / gx - (c₂ * (1 + c₁) / c₁) * e) + (gy / gw - (c₂ / c₁) * e) := by
      rw [hκ]; field_simp [hc₁]; ring
    rw [hsplit]
    calc
      |(gy / gx - (c₂ * (1 + c₁) / c₁) * e) + (gy / gw - (c₂ / c₁) * e)|
          ≤ |gy / gx - (c₂ * (1 + c₁) / c₁) * e| + |gy / gw - (c₂ / c₁) * e| := abs_add_le _ _
      _ ≤ (2 * (|c₁| * Mgy3 + |c₂| * |1 + c₁| * (|c₂| + K)) / c₁ ^ 2) * |e| ^ 2 +
            (4 * (|c₁| * Mgy3 + |c₂| * (|c₁| + Bw ^ 2) * (|c₂| + K)) /
              (c₁ ^ 2 * |1 + c₁|)) * |e| ^ 2 := add_le_add hyx hyw
      _ = MT2 * |e| ^ 2 := by rw [hMT2]; dsimp [Mgy3]; ring

private lemma alpha_mul_T_second_order_bound
    {c₁ κ α T e Mα2 MT2 MTα : ℝ}
    (hc₁ : c₁ ≠ 0) (hMα2 : 0 ≤ Mα2) (he1 : |e| ≤ 1)
    (hα_diff : |α - (1 - κ * e) / c₁| ≤ Mα2 * |e| ^ 2)
    (hα_ub : |α| ≤ 6 / |c₁|)
    (hT_diff : |T - (1 + κ * e)| ≤ MT2 * |e| ^ 2)
    (hMTα : MTα = Mα2 * (1 + |κ|) + (6 / |c₁|) * MT2 + κ ^ 2 / |c₁|) :
    |α * T - 1 / c₁| ≤ MTα * |e| ^ 2 := by
  have hc₁_pos : 0 < |c₁| := abs_pos.mpr hc₁
  have hid : α * T - 1 / c₁ =
      (α - (1 - κ * e) / c₁) * (1 + κ * e) + α * (T - (1 + κ * e)) - (κ ^ 2 / c₁) * e ^ 2 := by
    field_simp [hc₁]; ring
  have h1κe : |1 + κ * e| ≤ 1 + |κ| := by
    calc
      |1 + κ * e| ≤ |1| + |κ * e| := abs_add_le _ _
      _ = 1 + |κ| * |e| := by rw [abs_one, abs_mul]
      _ ≤ 1 + |κ| * 1 := by gcongr
      _ = 1 + |κ| := by ring
  rw [hid]
  have htri1 := abs_sub ((α - (1 - κ * e) / c₁) * (1 + κ * e) + α * (T - (1 + κ * e)))
    ((κ ^ 2 / c₁) * e ^ 2)
  have htri2 := abs_add_le ((α - (1 - κ * e) / c₁) * (1 + κ * e)) (α * (T - (1 + κ * e)))
  rw [abs_mul, abs_div, abs_pow, abs_pow, sq_abs] at htri1
  rw [abs_mul, abs_mul] at htri2
  calc
    |(α - (1 - κ * e) / c₁) * (1 + κ * e) + α * (T - (1 + κ * e)) - (κ ^ 2 / c₁) * e ^ 2|
        ≤ |α - (1 - κ * e) / c₁| * |1 + κ * e| + |α| * |T - (1 + κ * e)| +
            κ ^ 2 / |c₁| * |e| ^ 2 := by linarith only [htri1, htri2]
    _ ≤ (Mα2 * |e| ^ 2) * (1 + |κ|) + (6 / |c₁|) * (MT2 * |e| ^ 2) +
          κ ^ 2 / |c₁| * |e| ^ 2 := by gcongr
    _ = MTα * |e| ^ 2 := by rw [hMTα]; ring

private lemma step_order_plus_two_of_alphaT_bound {g z : ℝ → ℝ} {xStar x K Cz αT MTα : ℝ}
    {p : ℕ} (hp : 2 ≤ p) (hK : 0 ≤ K) (hMTα : 0 ≤ MTα)
    (hc₁ : deriv g xStar ≠ 0) (he1 : |x - xStar| ≤ 1)
    (hz_le : |z x - xStar| ≤ Cz * |x - xStar| ^ p) (hz1 : |z x - xStar| ≤ 1)
    (hgz_ub : |g (z x)| ≤ (3 / 2 : ℝ) * |deriv g xStar| * |z x - xStar|)
    (htayz : |g (z x) - (deriv g xStar * (z x - xStar) +
      (deriv (deriv g) xStar / 2) * (z x - xStar) ^ 2)| ≤ K * |z x - xStar| ^ 3)
    (hαT : |αT - 1 / deriv g xStar| ≤ MTα * |x - xStar| ^ 2) :
    let c₁ := deriv g xStar
    let c₂ := deriv (deriv g) xStar / 2
    let C := ((|c₂| + K) / |c₁|) * Cz ^ 2 + (3 / 2 : ℝ) * |c₁| * MTα * Cz + 1
    |(z x - αT * g (z x)) - xStar| ≤ C * |x - xStar| ^ (p + 2) := by
  dsimp only
  set c₁ := deriv g xStar
  set c₂ := deriv (deriv g) xStar / 2
  set C := ((|c₂| + K) / |c₁|) * Cz ^ 2 + (3 / 2 : ℝ) * |c₁| * MTα * Cz + 1
  set e := x - xStar
  have hc₁_ne : c₁ ≠ 0 := hc₁
  have hC_ge : ((|c₂| + K) / |c₁|) * Cz ^ 2 + (3 / 2 : ℝ) * |c₁| * MTα * Cz ≤ C := by
    dsimp [C]; linarith only
  have hgz_err : |g (z x) - c₁ * (z x - xStar)| ≤ (|c₂| + K) * |z x - xStar| ^ 2 :=
    taylor_quad_err hK hz1 htayz
  have hgz_le_p : |g (z x)| ≤ (3 / 2 : ℝ) * |c₁| * (Cz * |e| ^ p) := by
    calc
      |g (z x)| ≤ (3 / 2 : ℝ) * |c₁| * |z x - xStar| := hgz_ub
      _ ≤ (3 / 2 : ℝ) * |c₁| * (Cz * |e| ^ p) := by gcongr
  have hstep_decomp :
      (z x - αT * g (z x)) - xStar =
        (1 / c₁) * (c₁ * (z x - xStar) - g (z x)) + (1 / c₁ - αT) * g (z x) := by
    generalize g (z x) = gz
    generalize z x = zz
    field_simp [hc₁_ne]
    ring
  have ha : |(1 / c₁) * (c₁ * (z x - xStar) - g (z x))| ≤
      ((|c₂| + K) / |c₁|) * Cz ^ 2 * |e| ^ (p + 2) := by
    rw [abs_mul, abs_div, abs_one, abs_sub_comm]
    have hz_sq : |z x - xStar| ^ 2 ≤ (Cz * |e| ^ p) ^ 2 := by gcongr
    have he2p : |e| ^ (2 * p) ≤ |e| ^ (p + 2) :=
      pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
    have ha_coeff : 0 ≤ ((|c₂| + K) / |c₁|) * Cz ^ 2 := by positivity
    calc
      1 / |c₁| * |g (z x) - c₁ * (z x - xStar)|
          ≤ 1 / |c₁| * ((|c₂| + K) * |z x - xStar| ^ 2) := by gcongr
      _ ≤ 1 / |c₁| * ((|c₂| + K) * (Cz * |e| ^ p) ^ 2) := by gcongr
      _ = ((|c₂| + K) / |c₁|) * Cz ^ 2 * |e| ^ (2 * p) := by ring
      _ ≤ ((|c₂| + K) / |c₁|) * Cz ^ 2 * |e| ^ (p + 2) :=
          mul_le_mul_of_nonneg_left he2p ha_coeff
  have hb : |(1 / c₁ - αT) * g (z x)| ≤ (3 / 2 : ℝ) * |c₁| * MTα * Cz * |e| ^ (p + 2) := by
    rw [abs_mul, abs_sub_comm]
    calc
      |αT - 1 / c₁| * |g (z x)|
          ≤ (MTα * |e| ^ 2) * ((3 / 2 : ℝ) * |c₁| * (Cz * |e| ^ p)) :=
            mul_le_mul hαT hgz_le_p (abs_nonneg _) (by positivity)
      _ = (3 / 2 : ℝ) * |c₁| * MTα * Cz * |e| ^ (p + 2) := by
          rw [show p + 2 = 2 + p by omega, pow_add]; ring
  rw [hstep_decomp]
  have hab := add_le_add ha hb
  calc
    |(1 / c₁) * (c₁ * (z x - xStar) - g (z x)) + (1 / c₁ - αT) * g (z x)|
        ≤ |(1 / c₁) * (c₁ * (z x - xStar) - g (z x))| + |(1 / c₁ - αT) * g (z x)| :=
          abs_add_le _ _
    _ ≤ (((|c₂| + K) / |c₁|) * Cz ^ 2 + (3 / 2 : ℝ) * |c₁| * MTα * Cz) * |e| ^ (p + 2) := by
        linarith only [hab]
    _ ≤ C * |e| ^ (p + 2) := by gcongr

private lemma neg_one_hy4_num_bound {c₂ K e W Rx Rw : ℝ} (hK : 0 ≤ K) (he1 : |e| ≤ 1)
    (hW : |W| ≤ (|c₂| + K) * |e| ^ 2) (hRx : |Rx| ≤ K * |e| ^ 3)
    (hRw : |Rw| ≤ K * (|c₂| + K) ^ 3 * |e| ^ 6) :
    |e * c₂ * W ^ 2 + e * Rw - 2 * c₂ * e ^ 2 * Rx - Rx ^ 2 +
        c₂ ^ 2 * e ^ 3 * (-2 * c₂ * e ^ 2 - 2 * Rx + c₂ * W ^ 2 + Rw)| ≤
      (|c₂| * (|c₂| + K) ^ 2 + K * (|c₂| + K) ^ 3 + 2 * |c₂| * K + K ^ 2 +
        2 * |c₂| ^ 3 + 2 * c₂ ^ 2 * K + |c₂| ^ 3 * (|c₂| + K) ^ 2 +
        c₂ ^ 2 * K * (|c₂| + K) ^ 3) * |e| ^ 5 := by
  have he65 : |e| ^ 6 ≤ |e| ^ 5 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
  have he75 : |e| ^ 7 ≤ |e| ^ 5 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
  have he95 : |e| ^ 9 ≤ |e| ^ 5 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
  have ht1 : |e * c₂ * W ^ 2| ≤ |c₂| * (|c₂| + K) ^ 2 * |e| ^ 5 := by
    rw [abs_mul, abs_mul, abs_pow]
    calc
      |e| * |c₂| * |W| ^ 2 ≤ |e| * |c₂| * ((|c₂| + K) * |e| ^ 2) ^ 2 := by gcongr
      _ = |c₂| * (|c₂| + K) ^ 2 * |e| ^ 5 := by ring
  have ht2 : |e * Rw| ≤ K * (|c₂| + K) ^ 3 * |e| ^ 5 := by
    rw [abs_mul]
    calc
      |e| * |Rw| ≤ |e| * (K * (|c₂| + K) ^ 3 * |e| ^ 6) := by gcongr
      _ = K * (|c₂| + K) ^ 3 * |e| ^ 7 := by ring
      _ ≤ K * (|c₂| + K) ^ 3 * |e| ^ 5 := by gcongr
  have ht3 : |2 * c₂ * e ^ 2 * Rx| ≤ 2 * |c₂| * K * |e| ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    calc
      2 * |c₂| * |e| ^ 2 * |Rx| ≤ 2 * |c₂| * |e| ^ 2 * (K * |e| ^ 3) := by gcongr
      _ = 2 * |c₂| * K * |e| ^ 5 := by ring
  have ht4 : |Rx ^ 2| ≤ K ^ 2 * |e| ^ 5 := by
    rw [abs_pow]
    calc
      |Rx| ^ 2 ≤ (K * |e| ^ 3) ^ 2 := by gcongr
      _ = K ^ 2 * |e| ^ 6 := by ring
      _ ≤ K ^ 2 * |e| ^ 5 := by gcongr
  have ht5 : |c₂ ^ 2 * e ^ 3 * (-2 * c₂ * e ^ 2)| ≤ 2 * |c₂| ^ 3 * |e| ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_pow, abs_pow]
    linarith only [show |c₂| ^ 2 * |e| ^ 3 * (2 * |c₂| * |e| ^ 2) = 2 * |c₂| ^ 3 * |e| ^ 5 by
      ring]
  have ht6 : |c₂ ^ 2 * e ^ 3 * (-2 * Rx)| ≤ 2 * c₂ ^ 2 * K * |e| ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_pow, sq_abs]
    calc
      c₂ ^ 2 * |e| ^ 3 * (2 * |Rx|) ≤ c₂ ^ 2 * |e| ^ 3 * (2 * (K * |e| ^ 3)) := by gcongr
      _ = 2 * c₂ ^ 2 * K * |e| ^ 6 := by ring
      _ ≤ 2 * c₂ ^ 2 * K * |e| ^ 5 := by gcongr
  have ht7 : |c₂ ^ 2 * e ^ 3 * (c₂ * W ^ 2)| ≤ |c₂| ^ 3 * (|c₂| + K) ^ 2 * |e| ^ 5 := by
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
    calc
      |c₂| ^ 2 * |e| ^ 3 * (|c₂| * |W| ^ 2)
          ≤ |c₂| ^ 2 * |e| ^ 3 * (|c₂| * ((|c₂| + K) * |e| ^ 2) ^ 2) := by gcongr
      _ = |c₂| ^ 3 * (|c₂| + K) ^ 2 * |e| ^ 7 := by ring
      _ ≤ |c₂| ^ 3 * (|c₂| + K) ^ 2 * |e| ^ 5 := by gcongr
  have ht8 : |c₂ ^ 2 * e ^ 3 * Rw| ≤ c₂ ^ 2 * K * (|c₂| + K) ^ 3 * |e| ^ 5 := by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, sq_abs]
    calc
      c₂ ^ 2 * |e| ^ 3 * |Rw| ≤ c₂ ^ 2 * |e| ^ 3 * (K * (|c₂| + K) ^ 3 * |e| ^ 6) := by gcongr
      _ = c₂ ^ 2 * K * (|c₂| + K) ^ 3 * |e| ^ 9 := by ring
      _ ≤ c₂ ^ 2 * K * (|c₂| + K) ^ 3 * |e| ^ 5 := by gcongr
  have hrew :
      e * c₂ * W ^ 2 + e * Rw - 2 * c₂ * e ^ 2 * Rx - Rx ^ 2 +
          c₂ ^ 2 * e ^ 3 * (-2 * c₂ * e ^ 2 - 2 * Rx + c₂ * W ^ 2 + Rw) =
        (e * c₂ * W ^ 2 + e * Rw - 2 * c₂ * e ^ 2 * Rx - Rx ^ 2) +
          (c₂ ^ 2 * e ^ 3 * (-2 * c₂ * e ^ 2) + c₂ ^ 2 * e ^ 3 * (-2 * Rx) +
            c₂ ^ 2 * e ^ 3 * (c₂ * W ^ 2) + c₂ ^ 2 * e ^ 3 * Rw) := by ring
  rw [hrew]
  set P1 := e * c₂ * W ^ 2
  set P2 := e * Rw
  set P3 := 2 * c₂ * e ^ 2 * Rx
  set P4 := Rx ^ 2
  set Q1 := c₂ ^ 2 * e ^ 3 * (-2 * c₂ * e ^ 2)
  set Q2 := c₂ ^ 2 * e ^ 3 * (-2 * Rx)
  set Q3 := c₂ ^ 2 * e ^ 3 * (c₂ * W ^ 2)
  set Q4 := c₂ ^ 2 * e ^ 3 * Rw
  have ha0 := abs_add_le (P1 + P2 - P3 - P4) (Q1 + Q2 + Q3 + Q4)
  have ha1 := abs_sub (P1 + P2 - P3) P4
  have ha2 := abs_sub (P1 + P2) P3
  have ha3 := abs_add_le P1 P2
  have hb1 := abs_add_le (Q1 + Q2 + Q3) Q4
  have hb2 := abs_add_le (Q1 + Q2) Q3
  have hb3 := abs_add_le Q1 Q2
  linarith only [ha0, ha1, ha2, ha3, hb1, hb2, hb3, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8]

private lemma ss_step_order_plus_two {g z : ℝ → ℝ} {xStar K Cz : ℝ} {p : ℕ}
    (hp : 2 ≤ p) (hK : 0 ≤ K) (hCz : 0 ≤ Cz) (hroot : g xStar = 0)
    (hc₁ : deriv g xStar ≠ 0) (hc₁_ne : 1 + deriv g xStar ≠ 0)
    (htay : ∀ u : ℝ, |u - xStar| ≤ 1 →
      |g u - (deriv g xStar * (u - xStar) +
        (deriv (deriv g) xStar / 2) * (u - xStar) ^ 2)| ≤ K * |u - xStar| ^ 3)
    (hz_bound : ∃ δ₂ > 0, ∀ x : ℝ, |x - xStar| < δ₂ → |z x - xStar| ≤ Cz * |x - xStar| ^ p) :
    ∃ δ > 0, ∃ C > 0, ∀ x : ℝ, |x - xStar| < δ →
      let y := ss1Step g x
      let w := x + g x
      |(z x - (g x / (g w - g x)) * (1 + g y / g x + g y / g w) * g (z x)) - xStar| ≤
        C * |x - xStar| ^ (p + 2) := by
  obtain ⟨δ₁, hδ₁_pos, Cy, hCy_pos, _, _, hest⟩ := step_one_estimates hK hc₁ htay
  obtain ⟨δ₂, hδ₂_pos, hz⟩ := hz_bound
  let c₁ := deriv g xStar
  let c₂ := deriv (deriv g) xStar / 2
  have hc₁_ne' : c₁ ≠ 0 := hc₁
  have hc₁_pos : 0 < |c₁| := abs_pos.mpr hc₁
  have hc₁1_pos : 0 < |1 + c₁| := abs_pos.mpr hc₁_ne
  let Bw := 1 + (3 / 2 : ℝ) * |c₁|
  have hBw_nonneg : 0 ≤ Bw := by dsimp [Bw]; positivity
  let κ := c₂ * (2 + c₁) / c₁
  let Mα2 := 4 * ((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
    (3 / 2 : ℝ) * c₁ ^ 2 * |κ| * |c₂| * (2 + (3 / 2 : ℝ) * |c₁|) +
    |c₁| * (1 + |κ|) * (K * Bw ^ 3 + K)) / c₁ ^ 4
  let My3 := 4 * ((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
    (3 / 2 : ℝ) * |c₁| * c₂ ^ 2 * |1 + c₁| * (2 + (3 / 2 : ℝ) * |c₁|) +
    |c₂| * |1 + c₁| * (K * Bw ^ 3 + K) +
    |c₁| * (K * Bw ^ 3 + K) +
    (3 / 2 : ℝ) * c₁ ^ 2 * K) / (|c₁| * c₁ ^ 2)
  let MT2 :=
    2 * (|c₁| * ((|c₂| + K) * Cy ^ 2 + |c₁| * My3) +
      |c₂| * |1 + c₁| * (|c₂| + K)) / c₁ ^ 2 +
    4 * (|c₁| * ((|c₂| + K) * Cy ^ 2 + |c₁| * My3) +
      |c₂| * (|c₁| + Bw ^ 2) * (|c₂| + K)) / (c₁ ^ 2 * |1 + c₁|)
  let MTα := Mα2 * (1 + |κ|) + (6 / |c₁|) * MT2 + κ ^ 2 / |c₁|
  let r₁ := min 1 (|c₁| / (2 * (|c₂| + K + 1)))
  have hr₁_pos : 0 < r₁ := lt_min zero_lt_one (by positivity)
  have hr₁_le1 : r₁ ≤ 1 := min_le_left _ _
  have hr₁_small : (|c₂| + K) * r₁ ≤ |c₁| / 2 := by
    have hmul := (le_div_iff₀ (by positivity)).mp (min_le_right 1 (|c₁| / (2 * (|c₂| + K + 1))))
    nlinarith [hr₁_pos]
  let δ := min (min δ₁ δ₂) (min (|1 + c₁| / (2 * (|c₂| + K + 1))) (r₁ / (Cz + 1)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min (by positivity) (by positivity))
  let C := ((|c₂| + K) / |c₁|) * Cz ^ 2 + (3 / 2 : ℝ) * |c₁| * MTα * Cz + 1
  have hMα2_nonneg : 0 ≤ Mα2 := by dsimp [Mα2]; positivity
  have hMy3_nonneg : 0 ≤ My3 := by dsimp [My3]; positivity
  have hMT2_nonneg : 0 ≤ MT2 := by dsimp [MT2]; positivity
  have hMTα_nonneg : 0 ≤ MTα := by dsimp [MTα]; positivity
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨δ, hδ_pos, C, hC_pos, fun x hx ↦ ?_⟩
  dsimp only
  by_cases hxeq : x = xStar
  · subst hxeq
    have hz0 : z x = x :=
      sub_eq_zero.mp (by simpa [zero_pow (by omega : p ≠ 0)] using hz x (by simpa using hδ₂_pos))
    simp [hroot, hz0]
  · have hx1 : |x - xStar| < δ₁ := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))
    have hx2 : |x - xStar| < δ₂ := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨⟨he1, hw1, hy1⟩, ⟨hgx_lb, hgx_ub⟩, ⟨hgw_lb, _⟩, ⟨_, _⟩,
      hdiff_lb, _, _, _⟩ := hest x hx1
    have hc₁_eq : c₁ = deriv g xStar := rfl
    have hc₂_eq : c₂ = deriv (deriv g) xStar / 2 := rfl
    have hBw_eq : Bw = 1 + (3 / 2 : ℝ) * |c₁| := rfl
    have hκ_eq : κ = c₂ * (2 + c₁) / c₁ := rfl
    have hMα2_eq : Mα2 = 4 * ((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
      (3 / 2 : ℝ) * c₁ ^ 2 * |κ| * |c₂| * (2 + (3 / 2 : ℝ) * |c₁|) +
      |c₁| * (1 + |κ|) * (K * Bw ^ 3 + K)) / c₁ ^ 4 := rfl
    have hMy3_eq : My3 = 4 * ((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
      (3 / 2 : ℝ) * |c₁| * c₂ ^ 2 * |1 + c₁| * (2 + (3 / 2 : ℝ) * |c₁|) +
      |c₂| * |1 + c₁| * (K * Bw ^ 3 + K) +
      |c₁| * (K * Bw ^ 3 + K) +
      (3 / 2 : ℝ) * c₁ ^ 2 * K) / (|c₁| * c₁ ^ 2) := rfl
    have hMT2_eq : MT2 =
      2 * (|c₁| * ((|c₂| + K) * Cy ^ 2 + |c₁| * My3) +
        |c₂| * |1 + c₁| * (|c₂| + K)) / c₁ ^ 2 +
      4 * (|c₁| * ((|c₂| + K) * Cy ^ 2 + |c₁| * My3) +
        |c₂| * (|c₁| + Bw ^ 2) * (|c₂| + K)) / (c₁ ^ 2 * |1 + c₁|) := rfl
    have hMTα_eq : MTα = Mα2 * (1 + |κ|) + (6 / |c₁|) * MT2 + κ ^ 2 / |c₁| := rfl
    have htay' : ∀ u : ℝ, |u - xStar| ≤ 1 →
        |g u - (c₁ * (u - xStar) + c₂ * (u - xStar) ^ 2)| ≤ K * |u - xStar| ^ 3 := by
      rw [hc₁_eq, hc₂_eq]; exact htay
    rw [← hc₁_eq] at hgx_ub hdiff_lb hgx_lb hgw_lb hc₁_ne
    have hz_le : |z x - xStar| ≤ Cz * |x - xStar| ^ p := hz x hx2
    set e := x - xStar
    set y := ss1Step g x
    set w := x + g x
    obtain ⟨hdiff_ne, hopt_ub⟩ := opt_ratio_bound hc₁_ne' hxeq hgx_ub hdiff_lb
    have hep1 : |e| ^ p ≤ |e| := by
      simpa using pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega : 1 ≤ p)
    have hz_lt_r₁ : |z x - xStar| ≤ r₁ := by
      have h1 : |e| < r₁ / (Cz + 1) :=
        lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := (lt_div_iff₀ (by positivity)).mp h1
      have h3 : 0 ≤ |e| := abs_nonneg e
      calc
        |z x - xStar| ≤ Cz * |e| ^ p := hz_le
        _ ≤ Cz * |e| := mul_le_mul_of_nonneg_left hep1 hCz
        _ ≤ r₁ := by linarith only [h2, h3]
    have hz1 : |z x - xStar| ≤ 1 := hz_lt_r₁.trans hr₁_le1
    obtain ⟨_, hgz_ub⟩ := local_g_bounds hK hr₁_le1 hr₁_small (htay' (z x) hz1) hz_lt_r₁
    have hsmall : (|c₂| + K) * |e| ≤ |1 + c₁| / 2 := by
      have h1 : |e| < |1 + c₁| / (2 * (|c₂| + K + 1)) :=
        lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := (lt_div_iff₀ (by positivity)).mp h1
      have h3 : 0 ≤ 2 * |e| := by positivity
      linarith only [h2, h3]
    have hgw_lb' : (|c₁| * |1 + c₁| / 4) * |e| ≤ |g w| :=
      step_gw_lower_bound hK he1 hsmall (htay' x he1) (by simpa [w] using hgw_lb)
    have hgx_err : |g x - c₁ * e| ≤ (|c₂| + K) * |e| ^ 2 := taylor_quad_err hK he1 (htay' x he1)
    have hgw_err : |g w - c₁ * (e + g x)| ≤ (|c₂| + K) * Bw ^ 2 * |e| ^ 2 := by
      have hwe : w - xStar = e + g x := by dsimp [w, e]; ring
      have hw_dist : |w - xStar| ≤ Bw * |e| := by
        rw [hwe]
        calc
          |e + g x| ≤ |e| + |g x| := abs_add_le _ _
          _ ≤ |e| + (3 / 2 : ℝ) * |c₁| * |e| := by gcongr
          _ = Bw * |e| := by rw [hBw_eq]; ring
      have hpow : |w - xStar| ^ 2 ≤ (Bw * |e|) ^ 2 := by gcongr
      calc
        |g w - c₁ * (e + g x)| = |g w - c₁ * (w - xStar)| := by rw [hwe]
        _ ≤ (|c₂| + K) * |w - xStar| ^ 2 := taylor_quad_err hK hw1 (htay' w hw1)
        _ ≤ (|c₂| + K) * (Bw * |e|) ^ 2 := by gcongr
        _ = (|c₂| + K) * Bw ^ 2 * |e| ^ 2 := by ring
    have hgy_err : |g y - c₁ * (y - xStar)| ≤ (|c₂| + K) * Cy ^ 2 * |e| ^ 4 := by
      have hy_le : |y - xStar| ≤ Cy * |e| ^ 2 := (hest x hx1).2.2.2.2.2.2.1
      have hpow : |y - xStar| ^ 2 ≤ (Cy * |e| ^ 2) ^ 2 := by gcongr
      calc
        |g y - c₁ * (y - xStar)| ≤ (|c₂| + K) * |y - xStar| ^ 2 :=
          taylor_quad_err hK hy1 (htay' y hy1)
        _ ≤ (|c₂| + K) * (Cy * |e| ^ 2) ^ 2 := by gcongr
        _ = (|c₂| + K) * Cy ^ 2 * |e| ^ 4 := by ring
    set Rx := g x - (c₁ * e + c₂ * e ^ 2)
    set Rw := g w - (c₁ * (w - xStar) + c₂ * (w - xStar) ^ 2)
    have hRx : |Rx| ≤ K * |e| ^ 3 := htay' x he1
    have hRw : |Rw| ≤ K * Bw ^ 3 * |e| ^ 3 := by
      have hw_dist : |w - xStar| ≤ Bw * |e| := by
        rw [show w - xStar = e + g x by dsimp [w, e]; ring]
        calc
          |e + g x| ≤ |e| + |g x| := abs_add_le _ _
          _ ≤ |e| + (3 / 2 : ℝ) * |c₁| * |e| := by gcongr
          _ = Bw * |e| := by rw [hBw_eq]; ring
      have hpow : |w - xStar| ^ 3 ≤ (Bw * |e|) ^ 3 := by gcongr
      calc
        |Rw| ≤ K * |w - xStar| ^ 3 := htay' w hw1
        _ ≤ K * (Bw * |e|) ^ 3 := mul_le_mul_of_nonneg_left hpow hK
        _ = K * Bw ^ 3 * |e| ^ 3 := by ring
    have hgx_eq : g x = c₁ * e + c₂ * e ^ 2 + Rx := by dsimp [Rx]; ring
    have hgw_eq : g w = c₁ * (e + g x) + c₂ * (e + g x) ^ 2 + Rw := by
      have hwe : w - xStar = e + g x := by dsimp [w, e]; ring
      dsimp [Rw]; rw [hwe]; ring
    have hdy_eq : y - xStar = e - g x ^ 2 / (g w - g x) := by
      dsimp [y, w, e]; rw [ss1Step_real]; ring
    have hα_bound : |g x / (g w - g x) - (1 - κ * e) / c₁| ≤ Mα2 * |e| ^ 2 :=
      alpha_second_order_bound hc₁_ne' hdiff_ne hK hBw_nonneg he1 hκ_eq rfl
        hgx_eq hgw_eq hgx_ub hgx_err hRx hRw hdiff_lb hMα2_eq
    have hdy_bound : |(y - xStar) - (c₂ * (1 + c₁) / c₁) * e ^ 2| ≤ My3 * |e| ^ 3 :=
      ss1_second_order_bound hc₁_ne' hdiff_ne hK hBw_nonneg he1 rfl hdy_eq
        hgx_eq hgw_eq hgx_ub hgx_err hRx hRw hdiff_lb hMy3_eq
    have hT_bound : |(1 + g y / g x + g y / g w) - (1 + κ * e)| ≤ MT2 * |e| ^ 2 :=
      accel_T_second_order_bound hc₁_ne' hc₁_ne hK he1 hκ_eq
        hgx_lb hgw_lb' hgx_err hgw_err hgy_err hdy_bound hMT2_eq
    have hαT : |(g x / (g w - g x)) * (1 + g y / g x + g y / g w) - 1 / c₁| ≤ MTα * |e| ^ 2 :=
      alpha_mul_T_second_order_bound hc₁_ne' hMα2_nonneg he1 hα_bound hopt_ub hT_bound hMTα_eq
    simpa only [C] using
      step_order_plus_two_of_alphaT_bound hp hK hMTα_nonneg hc₁ he1 hz_le hz1
        (by simpa [hc₁_eq] using hgz_ub) (htay (z x) hz1) (by simpa [hc₁_eq] using hαT)

private lemma ss_step_order_plus_two_neg_one {g z : ℝ → ℝ} {xStar K Cz : ℝ} {p : ℕ}
    (hp : 2 ≤ p) (hK : 0 ≤ K) (hCz : 0 ≤ Cz) (hroot : g xStar = 0)
    (hc₁_val : deriv g xStar = -1)
    (htay : ∀ u : ℝ, |u - xStar| ≤ 1 →
      |g u - (deriv g xStar * (u - xStar) +
        (deriv (deriv g) xStar / 2) * (u - xStar) ^ 2)| ≤ K * |u - xStar| ^ 3)
    (hz_bound : ∃ δ₂ > 0, ∀ x : ℝ, |x - xStar| < δ₂ → |z x - xStar| ≤ Cz * |x - xStar| ^ p) :
    ∃ δ > 0, ∃ C > 0, ∀ x : ℝ, |x - xStar| < δ →
      let y := ss1Step g x
      let w := x + g x
      |(z x - (g x / (g w - g x)) * (1 + g y / g x + g y / g w) * g (z x)) - xStar| ≤
        C * |x - xStar| ^ (p + 2) := by
  have hc₁ : deriv g xStar ≠ 0 := by rw [hc₁_val]; norm_num
  obtain ⟨δ₁, hδ₁_pos, Cy, hCy_pos, Cy0, hCy0_pos, hest⟩ := step_one_estimates hK hc₁ htay
  obtain ⟨δ₂, hδ₂_pos, hz⟩ := hz_bound
  let c₁ := deriv g xStar
  let c₂ := deriv (deriv g) xStar / 2
  have hc₁_eq : c₁ = -1 := hc₁_val
  have hc₁_abs : |c₁| = 1 := by rw [hc₁_eq]; norm_num
  have h1c1 : 1 + c₁ = 0 := by rw [hc₁_eq]; norm_num
  let r₁ := min 1 (|c₁| / (2 * (|c₂| + K + 1)))
  have hr₁_pos : 0 < r₁ := lt_min zero_lt_one (by positivity)
  have hr₁_le1 : r₁ ≤ 1 := min_le_left _ _
  have hr₁_small : (|c₂| + K) * r₁ ≤ |c₁| / 2 := by
    have hmul := (le_div_iff₀ (by positivity)).mp (min_le_right 1 (|c₁| / (2 * (|c₂| + K + 1))))
    nlinarith [hr₁_pos]
  by_cases hc₂ : c₂ = 0
  · let MTα := 6 * (3 * Cy0 + 12 * (K ^ 3 + K)) + 6 * K
    have hMTα_nonneg : 0 ≤ MTα := by dsimp [MTα]; positivity
    let δ := min (min δ₁ δ₂) (r₁ / (Cz + 1))
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) (by positivity)
    let C := ((|c₂| + K) / |c₁|) * Cz ^ 2 + (3 / 2 : ℝ) * |c₁| * MTα * Cz + 1
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨δ, hδ_pos, C, hC_pos, fun x hx ↦ ?_⟩
    dsimp only
    by_cases hxeq : x = xStar
    · subst hxeq
      have hz0 : z x = x :=
        sub_eq_zero.mp (by simpa [zero_pow (by omega : p ≠ 0)] using hz x (by simpa using hδ₂_pos))
      simp [hroot, hz0]
    · have hx1 : |x - xStar| < δ₁ := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))
      have hx2 : |x - xStar| < δ₂ := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))
      obtain ⟨⟨he1, hw1, hy1⟩, ⟨hgx_lb, hgx_ub⟩, ⟨hgw_lb, hgw_ub⟩, ⟨_, hgy_ub⟩,
        hdiff_lb, _, _, hy0_fn⟩ := hest x hx1
      set e := x - xStar
      set y := ss1Step g x
      set w := x + g x
      have he_ne : e ≠ 0 := sub_ne_zero.mpr hxeq
      have he_pos : 0 < |e| := abs_pos.mpr he_ne
      obtain ⟨hdiff_ne, hopt_ub⟩ := opt_ratio_bound hc₁ hxeq hgx_ub hdiff_lb
      have hdiff_ne' : g w - g x ≠ 0 := hdiff_ne
      have hdiff_lb' : (1 / 4 : ℝ) * |e| ≤ |g w - g x| := by
        rw [hc₁_val] at hdiff_lb
        norm_num at hdiff_lb
        exact hdiff_lb
      have hz_le : |z x - xStar| ≤ Cz * |e| ^ p := hz x hx2
      have hep1 : |e| ^ p ≤ |e| := by
        simpa using pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega : 1 ≤ p)
      have hz_lt_r₁ : |z x - xStar| ≤ r₁ := by
        have h1 : |e| < r₁ / (Cz + 1) := lt_of_lt_of_le hx (min_le_right _ _)
        have h2 := (lt_div_iff₀ (by positivity)).mp h1
        have h3 : 0 ≤ |e| := abs_nonneg e
        calc
          |z x - xStar| ≤ Cz * |e| ^ p := hz_le
          _ ≤ Cz * |e| := mul_le_mul_of_nonneg_left hep1 hCz
          _ ≤ r₁ := by linarith only [h2, h3]
      have hz1 : |z x - xStar| ≤ 1 := hz_lt_r₁.trans hr₁_le1
      obtain ⟨_, hgz_ub⟩ := local_g_bounds hK hr₁_le1 hr₁_small (htay (z x) hz1) hz_lt_r₁
      have htay0 : ∀ u : ℝ, |u - xStar| ≤ 1 → |g u - (-(u - xStar))| ≤ K * |u - xStar| ^ 3 :=
        fun u hu ↦ by simpa [c₂, hc₂, hc₁_val] using htay u hu
      have hw_err : |w - xStar| ≤ K * |e| ^ 3 := by
        have hwe : w - xStar = g x - (-e) := by dsimp [w, e]; ring
        rw [hwe]; exact htay0 x he1
      have hα_err : |g x / (g w - g x) - (-1)| ≤ 6 * K * |e| ^ 2 := by
        have hα_id : g x / (g w - g x) - (-1) = g w / (g w - g x) := by
          field_simp [hdiff_ne']; ring
        rw [hα_id, abs_div]
        have hgw_le3 : |g w| ≤ (3 / 2 : ℝ) * K * |e| ^ 3 := by
          calc
            |g w| ≤ (3 / 2 : ℝ) * |c₁| * |w - xStar| := hgw_ub
            _ = (3 / 2 : ℝ) * |w - xStar| := by rw [hc₁_abs, mul_one]
            _ ≤ (3 / 2 : ℝ) * (K * |e| ^ 3) := by gcongr
            _ = (3 / 2 : ℝ) * K * |e| ^ 3 := by ring
        rw [div_le_iff₀ (abs_pos.mpr hdiff_ne')]
        calc
          |g w| ≤ (3 / 2 : ℝ) * K * |e| ^ 3 := hgw_le3
          _ = (6 * K * |e| ^ 2) * ((1 / 4 : ℝ) * |e|) := by ring
          _ ≤ (6 * K * |e| ^ 2) * |g w - g x| := by gcongr
      have hy_le : |y - xStar| ≤ Cy0 * |e| ^ 3 := hy0_fn hc₂
      have hyx_err : |g y / g x| ≤ 3 * Cy0 * |e| ^ 2 := by
        have hgx_lb' : (1 / 2 : ℝ) * |e| ≤ |g x| := by
          rw [hc₁_abs] at hgx_lb; exact hgx_lb
        have hgx_pos : 0 < |g x| := lt_of_lt_of_le (by positivity) hgx_lb'
        rw [abs_div, div_le_iff₀ hgx_pos]
        calc
          |g y| ≤ (3 / 2 : ℝ) * |c₁| * |y - xStar| := hgy_ub
          _ = (3 / 2 : ℝ) * |y - xStar| := by rw [hc₁_abs, mul_one]
          _ ≤ (3 / 2 : ℝ) * (Cy0 * |e| ^ 3) := by gcongr
          _ = (3 * Cy0 * |e| ^ 2) * ((1 / 2 : ℝ) * |e|) := by ring
          _ ≤ (3 * Cy0 * |e| ^ 2) * |g x| := by gcongr
      have hyw_err : |g y / g w| ≤ 12 * (K ^ 3 + K) * |e| ^ 2 := by
        by_cases hgw0 : g w = 0
        · simp only [hgw0, div_zero, abs_zero]
          positivity
        · have hgw_pos : 0 < |g w| := abs_pos.mpr hgw0
          have hgw_lb' : (1 / 2 : ℝ) * |w - xStar| ≤ |g w| := by
            rw [hc₁_abs] at hgw_lb; exact hgw_lb
          have hN1_hw : |e * (g w - g x) - g x ^ 2| ≤ (K ^ 3 + K) * |e| ^ 3 * |w - xStar| := by
            have hwe : w - xStar = e + g x := by dsimp [w, e]; ring
            set Rx0 := g x - (-e)
            set Rw0 := g w - (-(w - xStar))
            have hRx0 : |Rx0| ≤ K * |e| ^ 3 := htay0 x he1
            have hRw0 : |Rw0| ≤ K * |w - xStar| ^ 3 := htay0 w hw1
            have hrew : e * (g w - g x) - g x ^ 2 = e * Rw0 - Rx0 * (w - xStar) := by
              have hgx_eq : g x = -e + Rx0 := by dsimp [Rx0]; ring
              have hgw_eq : g w = -(w - xStar) + Rw0 := by dsimp [Rw0]; ring
              rw [hgw_eq, hwe, hgx_eq]; ring
            rw [hrew]
            have hw_sq_le : |w - xStar| ^ 2 ≤ (K * |e| ^ 3) ^ 2 := by gcongr
            have he62 : |e| ^ 6 ≤ |e| ^ 2 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
            have hRw0' : |Rw0| ≤ K ^ 3 * |e| ^ 2 * |w - xStar| := by
              calc
                |Rw0| ≤ K * |w - xStar| ^ 3 := hRw0
                _ = K * |w - xStar| ^ 2 * |w - xStar| := by ring
                _ ≤ K * (K * |e| ^ 3) ^ 2 * |w - xStar| := by gcongr
                _ = K ^ 3 * |e| ^ 6 * |w - xStar| := by ring
                _ ≤ K ^ 3 * |e| ^ 2 * |w - xStar| := by gcongr
            calc
              |e * Rw0 - Rx0 * (w - xStar)|
                  ≤ |e * Rw0| + |Rx0 * (w - xStar)| := abs_sub _ _
              _ = |e| * |Rw0| + |Rx0| * |w - xStar| := by rw [abs_mul, abs_mul]
              _ ≤ |e| * (K ^ 3 * |e| ^ 2 * |w - xStar|) + (K * |e| ^ 3) * |w - xStar| := by gcongr
              _ = (K ^ 3 + K) * |e| ^ 3 * |w - xStar| := by ring
          have hy_hw : |y - xStar| ≤ 4 * (K ^ 3 + K) * |e| ^ 2 * |w - xStar| := by
            have hy_eq : y - xStar = (e * (g w - g x) - g x ^ 2) / (g w - g x) := by
              dsimp [y, e]; rw [ss1Step_real]
              change (x - g x ^ 2 / (g w - g x)) - xStar =
                ((x - xStar) * (g w - g x) - g x ^ 2) / (g w - g x)
              field_simp [hdiff_ne']; ring
            rw [hy_eq, abs_div, div_le_iff₀ (abs_pos.mpr hdiff_ne')]
            calc
              |e * (g w - g x) - g x ^ 2|
                  ≤ (K ^ 3 + K) * |e| ^ 3 * |w - xStar| := hN1_hw
              _ = (4 * (K ^ 3 + K) * |e| ^ 2 * |w - xStar|) * ((1 / 4 : ℝ) * |e|) := by ring
              _ ≤ (4 * (K ^ 3 + K) * |e| ^ 2 * |w - xStar|) * |g w - g x| := by gcongr
          rw [abs_div, div_le_iff₀ hgw_pos]
          calc
            |g y| ≤ (3 / 2 : ℝ) * |c₁| * |y - xStar| := hgy_ub
            _ = (3 / 2 : ℝ) * |y - xStar| := by rw [hc₁_abs, mul_one]
            _ ≤ (3 / 2 : ℝ) * (4 * (K ^ 3 + K) * |e| ^ 2 * |w - xStar|) := by gcongr
            _ = (12 * (K ^ 3 + K) * |e| ^ 2) * ((1 / 2 : ℝ) * |w - xStar|) := by ring
            _ ≤ (12 * (K ^ 3 + K) * |e| ^ 2) * |g w| := by gcongr
      have hT_err : |(1 + g y / g x + g y / g w) - 1| ≤
          (3 * Cy0 + 12 * (K ^ 3 + K)) * |e| ^ 2 := by
        have hsplit : (1 + g y / g x + g y / g w) - 1 = g y / g x + g y / g w := by ring
        rw [hsplit]
        calc
          |g y / g x + g y / g w| ≤ |g y / g x| + |g y / g w| := abs_add_le _ _
          _ ≤ 3 * Cy0 * |e| ^ 2 + 12 * (K ^ 3 + K) * |e| ^ 2 := add_le_add hyx_err hyw_err
          _ = (3 * Cy0 + 12 * (K ^ 3 + K)) * |e| ^ 2 := by ring
      have hα_ub' : |g x / (g w - g x)| ≤ 6 := by
        change |g x / (g (x + g x) - g x)| ≤ 6
        rw [hc₁_val] at hopt_ub
        norm_num at hopt_ub
        exact hopt_ub
      have hαT : |(g x / (g w - g x)) * (1 + g y / g x + g y / g w) - 1 / c₁| ≤ MTα * |e| ^ 2 := by
        have hc1_inv : 1 / c₁ = -1 := by rw [hc₁_eq]; norm_num
        have hsplit :
            (g x / (g w - g x)) * (1 + g y / g x + g y / g w) - 1 / c₁ =
              (g x / (g w - g x)) * ((1 + g y / g x + g y / g w) - 1) +
                (g x / (g w - g x) - (-1)) := by
          rw [hc1_inv]; ring
        rw [hsplit]
        have htri := abs_add_le ((g x / (g w - g x)) * ((1 + g y / g x + g y / g w) - 1))
          (g x / (g w - g x) - (-1))
        rw [abs_mul] at htri
        calc
          |(g x / (g w - g x)) * ((1 + g y / g x + g y / g w) - 1) +
              (g x / (g w - g x) - (-1))|
              ≤ |g x / (g w - g x)| * |(1 + g y / g x + g y / g w) - 1| +
                  |g x / (g w - g x) - (-1)| := htri
          _ ≤ 6 * ((3 * Cy0 + 12 * (K ^ 3 + K)) * |e| ^ 2) + 6 * K * |e| ^ 2 := by gcongr
          _ = MTα * |e| ^ 2 := by dsimp [MTα]; ring
      simpa only [C] using
        step_order_plus_two_of_alphaT_bound hp hK hMTα_nonneg hc₁ he1 hz_le hz1
          hgz_ub (htay (z x) hz1) hαT
  · have hc₂_pos : 0 < |c₂| := abs_pos.mpr hc₂
    let Bw := 1 + (3 / 2 : ℝ) * |c₁|
    have hBw_nonneg : 0 ≤ Bw := by dsimp [Bw]; positivity
    let κ := c₂ * (2 + c₁) / c₁
    let Mα2 := 4 * ((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
      (3 / 2 : ℝ) * c₁ ^ 2 * |κ| * |c₂| * (2 + (3 / 2 : ℝ) * |c₁|) +
      |c₁| * (1 + |κ|) * (K * Bw ^ 3 + K)) / c₁ ^ 4
    let My3 := 4 * ((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
      (3 / 2 : ℝ) * |c₁| * c₂ ^ 2 * |1 + c₁| * (2 + (3 / 2 : ℝ) * |c₁|) +
      |c₂| * |1 + c₁| * (K * Bw ^ 3 + K) +
      |c₁| * (K * Bw ^ 3 + K) +
      (3 / 2 : ℝ) * c₁ ^ 2 * K) / (|c₁| * c₁ ^ 2)
    let My4 := 4 * (|c₂| * (|c₂| + K) ^ 2 + K * (|c₂| + K) ^ 3 + 2 * |c₂| * K + K ^ 2 +
      2 * |c₂| ^ 3 + 2 * c₂ ^ 2 * K + |c₂| ^ 3 * (|c₂| + K) ^ 2 +
      c₂ ^ 2 * K * (|c₂| + K) ^ 3)
    let Mgy4 := My4 + (|c₂| + K) * Cy ^ 2
    let Mgw3 := K + |c₂| * (|c₂| + K) ^ 2 + K * (|c₂| + K) ^ 3
    let MT2 := 3 * My3 + 4 * (Mgy4 + |c₂| * Mgw3) / |c₂|
    let MTα := Mα2 * (1 + |κ|) + (6 / |c₁|) * MT2 + κ ^ 2 / |c₁|
    have hMα2_nonneg : 0 ≤ Mα2 := by dsimp [Mα2]; positivity
    have hMy3_nonneg : 0 ≤ My3 := by dsimp [My3]; positivity
    have hMy4_nonneg : 0 ≤ My4 := by dsimp [My4]; positivity
    have hMgy4_nonneg : 0 ≤ Mgy4 := by dsimp [Mgy4]; positivity
    have hMgw3_nonneg : 0 ≤ Mgw3 := by dsimp [Mgw3]; positivity
    have hMT2_nonneg : 0 ≤ MT2 := by dsimp [MT2]; positivity
    have hMTα_nonneg : 0 ≤ MTα := by dsimp [MTα]; positivity
    let δ := min (min δ₁ δ₂) (min (|c₂| / (2 * (K + 1))) (r₁ / (Cz + 1)))
    have hδ_pos : 0 < δ :=
      lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min (by positivity) (by positivity))
    let C := ((|c₂| + K) / |c₁|) * Cz ^ 2 + (3 / 2 : ℝ) * |c₁| * MTα * Cz + 1
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨δ, hδ_pos, C, hC_pos, fun x hx ↦ ?_⟩
    dsimp only
    by_cases hxeq : x = xStar
    · subst hxeq
      have hz0 : z x = x :=
        sub_eq_zero.mp (by simpa [zero_pow (by omega : p ≠ 0)] using hz x (by simpa using hδ₂_pos))
      simp [hroot, hz0]
    · have hx1 : |x - xStar| < δ₁ := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))
      have hx2 : |x - xStar| < δ₂ := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))
      obtain ⟨⟨he1, hw1, hy1⟩, ⟨hgx_lb, hgx_ub⟩, ⟨hgw_lb, _⟩, ⟨_, hgy_ub⟩,
        hdiff_lb, _, hy_le, _⟩ := hest x hx1
      have hc₁_eq' : c₁ = deriv g xStar := rfl
      have hc₂_eq' : c₂ = deriv (deriv g) xStar / 2 := rfl
      have hBw_eq : Bw = 1 + (3 / 2 : ℝ) * |c₁| := rfl
      have hκ_eq : κ = c₂ * (2 + c₁) / c₁ := rfl
      have hMα2_eq : Mα2 = 4 * ((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
        (3 / 2 : ℝ) * c₁ ^ 2 * |κ| * |c₂| * (2 + (3 / 2 : ℝ) * |c₁|) +
        |c₁| * (1 + |κ|) * (K * Bw ^ 3 + K)) / c₁ ^ 4 := rfl
      have hMy3_eq : My3 = 4 * ((3 / 2 : ℝ) * c₁ ^ 2 * |c₂| * (|c₂| + K) +
        (3 / 2 : ℝ) * |c₁| * c₂ ^ 2 * |1 + c₁| * (2 + (3 / 2 : ℝ) * |c₁|) +
        |c₂| * |1 + c₁| * (K * Bw ^ 3 + K) +
        |c₁| * (K * Bw ^ 3 + K) +
        (3 / 2 : ℝ) * c₁ ^ 2 * K) / (|c₁| * c₁ ^ 2) := rfl
      have hMy4_eq : My4 / 4 = |c₂| * (|c₂| + K) ^ 2 + K * (|c₂| + K) ^ 3 + 2 * |c₂| * K + K ^ 2 +
        2 * |c₂| ^ 3 + 2 * c₂ ^ 2 * K + |c₂| ^ 3 * (|c₂| + K) ^ 2 +
        c₂ ^ 2 * K * (|c₂| + K) ^ 3 := by dsimp [My4]; ring
      have hMgy4_eq : Mgy4 = My4 + (|c₂| + K) * Cy ^ 2 := rfl
      have hMgw3_eq : Mgw3 = K + |c₂| * (|c₂| + K) ^ 2 + K * (|c₂| + K) ^ 3 := rfl
      have hMT2_eq : MT2 = 3 * My3 + 4 * (Mgy4 + |c₂| * Mgw3) / |c₂| := rfl
      have hMTα_eq : MTα = Mα2 * (1 + |κ|) + (6 / |c₁|) * MT2 + κ ^ 2 / |c₁| := rfl
      have htay' : ∀ u : ℝ, |u - xStar| ≤ 1 →
          |g u - (c₁ * (u - xStar) + c₂ * (u - xStar) ^ 2)| ≤ K * |u - xStar| ^ 3 := by
        rw [hc₁_eq', hc₂_eq']; exact htay
      have hsmall_c2 : K * |x - xStar| ≤ |c₂| / 2 := by
        have h1 : |x - xStar| < |c₂| / (2 * (K + 1)) :=
          lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
        have h2 := (lt_div_iff₀ (by positivity)).mp h1
        have h3 : 0 ≤ 2 * |x - xStar| := by positivity
        linarith only [h2, h3]
      have hz_lt_r₁ : |z x - xStar| ≤ r₁ := by
        have h1 : |x - xStar| < r₁ / (Cz + 1) :=
          lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
        have h2 := (lt_div_iff₀ (by positivity)).mp h1
        have h3 : 0 ≤ |x - xStar| := abs_nonneg _
        have hz_le : |z x - xStar| ≤ Cz * |x - xStar| ^ p := hz x hx2
        have hep1 : |x - xStar| ^ p ≤ |x - xStar| := by
          simpa using pow_le_pow_of_le_one (abs_nonneg (x - xStar)) he1 (by omega : 1 ≤ p)
        calc
          |z x - xStar| ≤ Cz * |x - xStar| ^ p := hz_le
          _ ≤ Cz * |x - xStar| := mul_le_mul_of_nonneg_left hep1 hCz
          _ ≤ r₁ := by linarith only [h2, h3]
      have hC_eq : C = ((|c₂| + K) / |c₁|) * Cz ^ 2 + (3 / 2 : ℝ) * |c₁| * MTα * Cz + 1 := rfl
      clear_value C MTα MT2 Mgw3 Mgy4 My4 My3 Mα2 κ Bw
      set e := x - xStar
      set y := ss1Step g x
      set w := x + g x
      have he_ne : e ≠ 0 := sub_ne_zero.mpr hxeq
      have he_pos : 0 < |e| := abs_pos.mpr he_ne
      obtain ⟨hdiff_ne, hopt_ub⟩ := opt_ratio_bound hc₁ hxeq hgx_ub hdiff_lb
      have hdiff_ne' : g w - g x ≠ 0 := hdiff_ne
      have hdiff_lb' : (1 / 4 : ℝ) * |e| ≤ |g w - g x| := by
        rw [hc₁_val] at hdiff_lb
        norm_num at hdiff_lb
        exact hdiff_lb
      have hz_le : |z x - xStar| ≤ Cz * |e| ^ p := hz x hx2
      have hz1 : |z x - xStar| ≤ 1 := hz_lt_r₁.trans hr₁_le1
      obtain ⟨_, hgz_ub⟩ := local_g_bounds hK hr₁_le1 hr₁_small (htay' (z x) hz1) hz_lt_r₁
      have hgx_err : |g x - c₁ * e| ≤ (|c₂| + K) * |e| ^ 2 := taylor_quad_err hK he1 (htay' x he1)
      set Rx := g x - (c₁ * e + c₂ * e ^ 2)
      set Rw := g w - (c₁ * (w - xStar) + c₂ * (w - xStar) ^ 2)
      have hRx : |Rx| ≤ K * |e| ^ 3 := htay' x he1
      have hw_dist : |w - xStar| ≤ Bw * |e| := by
        rw [show w - xStar = e + g x by dsimp [w, e]; ring]
        calc
          |e + g x| ≤ |e| + |g x| := abs_add_le _ _
          _ ≤ |e| + (3 / 2 : ℝ) * |c₁| * |e| := by gcongr
          _ = Bw * |e| := by rw [hBw_eq]; ring
      have hRw : |Rw| ≤ K * Bw ^ 3 * |e| ^ 3 := by
        have hpow : |w - xStar| ^ 3 ≤ (Bw * |e|) ^ 3 := by gcongr
        calc
          |Rw| ≤ K * |w - xStar| ^ 3 := htay' w hw1
          _ ≤ K * (Bw * |e|) ^ 3 := mul_le_mul_of_nonneg_left hpow hK
          _ = K * Bw ^ 3 * |e| ^ 3 := by ring
      have hgx_eq : g x = c₁ * e + c₂ * e ^ 2 + Rx := by dsimp [Rx]; ring
      have hgw_eq : g w = c₁ * (e + g x) + c₂ * (e + g x) ^ 2 + Rw := by
        have hwe : w - xStar = e + g x := by dsimp [w, e]; ring
        dsimp [Rw]; rw [hwe]; ring
      have hdy_eq : y - xStar = e - g x ^ 2 / (g w - g x) := by
        dsimp [y, w, e]; rw [ss1Step_real]; ring
      have hα_bound : |g x / (g w - g x) - (1 - κ * e) / c₁| ≤ Mα2 * |e| ^ 2 :=
        alpha_second_order_bound hc₁ hdiff_ne' hK hBw_nonneg he1 hκ_eq rfl
          hgx_eq hgw_eq hgx_ub hgx_err hRx hRw hdiff_lb hMα2_eq
      have hdy_bound : |(y - xStar) - (c₂ * (1 + c₁) / c₁) * e ^ 2| ≤ My3 * |e| ^ 3 :=
        ss1_second_order_bound hc₁ hdiff_ne' hK hBw_nonneg he1 rfl hdy_eq
          hgx_eq hgw_eq hgx_ub hgx_err hRx hRw hdiff_lb hMy3_eq
      have hy_ub3 : |y - xStar| ≤ My3 * |e| ^ 3 := by
        simpa [h1c1] using hdy_bound
      have hyx_err : |g y / g x| ≤ 3 * My3 * |e| ^ 2 := by
        have hgx_lb' : (1 / 2 : ℝ) * |e| ≤ |g x| := by
          rw [hc₁_abs] at hgx_lb; exact hgx_lb
        have hgx_pos : 0 < |g x| := lt_of_lt_of_le (by positivity) hgx_lb'
        rw [abs_div, div_le_iff₀ hgx_pos]
        calc
          |g y| ≤ (3 / 2 : ℝ) * |c₁| * |y - xStar| := hgy_ub
          _ = (3 / 2 : ℝ) * |y - xStar| := by rw [hc₁_abs, mul_one]
          _ ≤ (3 / 2 : ℝ) * (My3 * |e| ^ 3) := by gcongr
          _ = (3 * My3 * |e| ^ 2) * ((1 / 2 : ℝ) * |e|) := by ring
          _ ≤ (3 * My3 * |e| ^ 2) * |g x| := by gcongr
      have hw_sub_eq : w - xStar = c₂ * e ^ 2 + Rx := by
        dsimp [w, e, Rx]; rw [hc₁_eq]; ring
      have hw_ub2 : |w - xStar| ≤ (|c₂| + K) * |e| ^ 2 := by
        have he32 : |e| ^ 3 ≤ |e| ^ 2 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
        calc
          |w - xStar| = |c₂ * e ^ 2 + Rx| := by rw [hw_sub_eq]
          _ ≤ |c₂ * e ^ 2| + |Rx| := abs_add_le _ _
          _ = |c₂| * |e| ^ 2 + |Rx| := by rw [abs_mul, abs_pow]
          _ ≤ |c₂| * |e| ^ 2 + K * |e| ^ 3 := by gcongr
          _ ≤ |c₂| * |e| ^ 2 + K * |e| ^ 2 := by gcongr
          _ = (|c₂| + K) * |e| ^ 2 := by ring
      have hw_lb2 : (|c₂| / 2) * |e| ^ 2 ≤ |w - xStar| := by
        have hRx2 : |Rx| ≤ (|c₂| / 2) * |e| ^ 2 := by
          calc
            |Rx| ≤ K * |e| ^ 3 := hRx
            _ = (K * |e|) * |e| ^ 2 := by ring
            _ ≤ (|c₂| / 2) * |e| ^ 2 := by gcongr
        have htri := abs_add_le (w - xStar) (-Rx)
        rw [abs_neg, show (w - xStar) + -Rx = c₂ * e ^ 2 by linarith only [hw_sub_eq],
          abs_mul, abs_pow] at htri
        linarith only [htri, hRx2]
      have hgw_lb2 : (|c₂| / 4) * |e| ^ 2 ≤ |g w| := by
        calc
          (|c₂| / 4) * |e| ^ 2 = (1 / 2 : ℝ) * ((|c₂| / 2) * |e| ^ 2) := by ring
          _ ≤ (1 / 2 : ℝ) * |w - xStar| := by gcongr
          _ = (|c₁| / 2) * |w - xStar| := by rw [hc₁_abs]
          _ ≤ |g w| := hgw_lb
      have hgw_pos : 0 < |g w| := lt_of_lt_of_le (by positivity) hgw_lb2
      have hRw_6 : |Rw| ≤ K * (|c₂| + K) ^ 3 * |e| ^ 6 := by
        have hpow : |w - xStar| ^ 3 ≤ ((|c₂| + K) * |e| ^ 2) ^ 3 := by gcongr
        calc
          |Rw| ≤ K * |w - xStar| ^ 3 := htay' w hw1
          _ ≤ K * ((|c₂| + K) * |e| ^ 2) ^ 3 := mul_le_mul_of_nonneg_left hpow hK
          _ = K * (|c₂| + K) ^ 3 * |e| ^ 6 := by ring
      have hy4_err : |(y - xStar) + c₂ ^ 2 * e ^ 3| ≤ My4 * |e| ^ 4 := by
        have hid :
            (g w - g x) * ((y - xStar) + c₂ ^ 2 * e ^ 3) =
              e * c₂ * (w - xStar) ^ 2 + e * Rw - 2 * c₂ * e ^ 2 * Rx - Rx ^ 2 +
                c₂ ^ 2 * e ^ 3 *
                  (-2 * c₂ * e ^ 2 - 2 * Rx + c₂ * (w - xStar) ^ 2 + Rw) := by
          have h1 : (g w - g x) * ((y - xStar) + c₂ ^ 2 * e ^ 3) =
              e * (g w - g x) - g x ^ 2 + c₂ ^ 2 * e ^ 3 * (g w - g x) := by
            rw [hdy_eq]; field_simp [hdiff_ne']
          have hgx_m : g x = -e + c₂ * e ^ 2 + Rx := by
            rw [hgx_eq, hc₁_eq]; ring
          have hgw_m : g w = -(c₂ * e ^ 2 + Rx) + c₂ * (w - xStar) ^ 2 + Rw := by
            dsimp [Rw]; rw [hc₁_eq, hw_sub_eq]; ring
          rw [h1, hgw_m, hgx_m]
          ring
        have hnum : |(g w - g x) * ((y - xStar) + c₂ ^ 2 * e ^ 3)| ≤ (My4 / 4) * |e| ^ 5 := by
          rw [hid, hMy4_eq]
          exact neg_one_hy4_num_bound hK he1 hw_ub2 hRx hRw_6
        rw [abs_mul] at hnum
        have hdiv : |(y - xStar) + c₂ ^ 2 * e ^ 3| ≤ ((My4 / 4) * |e| ^ 5) / |g w - g x| :=
          (le_div_iff₀' (abs_pos.mpr hdiff_ne')).mpr hnum
        calc
          |(y - xStar) + c₂ ^ 2 * e ^ 3|
              ≤ ((My4 / 4) * |e| ^ 5) / |g w - g x| := hdiv
          _ ≤ ((My4 / 4) * |e| ^ 5) / ((1 / 4 : ℝ) * |e|) := by gcongr
          _ = My4 * |e| ^ 4 := by field_simp [he_pos.ne']
      have hgy4_err : |g y - c₂ ^ 2 * e ^ 3| ≤ Mgy4 * |e| ^ 4 := by
        set Ry := g y - (c₁ * (y - xStar) + c₂ * (y - xStar) ^ 2)
        have hRy : |Ry| ≤ K * |y - xStar| ^ 3 := htay' y hy1
        have hgy_sub : g y - c₂ ^ 2 * e ^ 3 = -((y - xStar) + c₂ ^ 2 * e ^ 3) +
            (c₂ * (y - xStar) ^ 2 + Ry) := by
          dsimp [Ry]; rw [hc₁_eq]; ring
        have hquad_y : |c₂ * (y - xStar) ^ 2 + Ry| ≤ (|c₂| + K) * Cy ^ 2 * |e| ^ 4 := by
          have hy_err : |g y - c₁ * (y - xStar)| ≤ (|c₂| + K) * |y - xStar| ^ 2 :=
            taylor_quad_err hK hy1 (htay' y hy1)
          have hpow : |y - xStar| ^ 2 ≤ (Cy * |e| ^ 2) ^ 2 := by gcongr
          have hidy : c₂ * (y - xStar) ^ 2 + Ry = g y - c₁ * (y - xStar) := by
            dsimp [Ry]; ring
          rw [hidy]
          calc
            |g y - c₁ * (y - xStar)| ≤ (|c₂| + K) * |y - xStar| ^ 2 := hy_err
            _ ≤ (|c₂| + K) * (Cy * |e| ^ 2) ^ 2 := by gcongr
            _ = (|c₂| + K) * Cy ^ 2 * |e| ^ 4 := by ring
        rw [hgy_sub]
        have htri := abs_add_le (-((y - xStar) + c₂ ^ 2 * e ^ 3)) (c₂ * (y - xStar) ^ 2 + Ry)
        rw [abs_neg] at htri
        calc
          |-((y - xStar) + c₂ ^ 2 * e ^ 3) + (c₂ * (y - xStar) ^ 2 + Ry)|
              ≤ |(y - xStar) + c₂ ^ 2 * e ^ 3| + |c₂ * (y - xStar) ^ 2 + Ry| := htri
          _ ≤ My4 * |e| ^ 4 + (|c₂| + K) * Cy ^ 2 * |e| ^ 4 := add_le_add hy4_err hquad_y
          _ = Mgy4 * |e| ^ 4 := by rw [hMgy4_eq]; ring
      have hgw3_err : |g w + c₂ * e ^ 2| ≤ Mgw3 * |e| ^ 3 := by
        have hidw : g w + c₂ * e ^ 2 = -Rx + c₂ * (w - xStar) ^ 2 + Rw := by
          dsimp [Rw]; rw [hc₁_eq, hw_sub_eq]; ring
        have he43 : |e| ^ 4 ≤ |e| ^ 3 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
        have he63 : |e| ^ 6 ≤ |e| ^ 3 := pow_le_pow_of_le_one (abs_nonneg e) he1 (by omega)
        have ht_w2 : |c₂ * (w - xStar) ^ 2| ≤ |c₂| * (|c₂| + K) ^ 2 * |e| ^ 3 := by
          rw [abs_mul, abs_pow]
          calc
            |c₂| * |w - xStar| ^ 2 ≤ |c₂| * ((|c₂| + K) * |e| ^ 2) ^ 2 := by gcongr
            _ = |c₂| * (|c₂| + K) ^ 2 * |e| ^ 4 := by ring
            _ ≤ |c₂| * (|c₂| + K) ^ 2 * |e| ^ 3 := by gcongr
        have ht_Rw3 : |Rw| ≤ K * (|c₂| + K) ^ 3 * |e| ^ 3 := by
          calc
            |Rw| ≤ K * (|c₂| + K) ^ 3 * |e| ^ 6 := hRw_6
            _ ≤ K * (|c₂| + K) ^ 3 * |e| ^ 3 := by gcongr
        rw [hidw]
        have ha1 := abs_add_le (-Rx + c₂ * (w - xStar) ^ 2) Rw
        have ha2 := abs_add_le (-Rx) (c₂ * (w - xStar) ^ 2)
        rw [abs_neg] at ha2
        rw [hMgw3_eq]
        linarith only [ha1, ha2, hRx, ht_w2, ht_Rw3]
      have hyw_err : |g y / g w - (-c₂ * e)| ≤ (4 * (Mgy4 + |c₂| * Mgw3) / |c₂|) * |e| ^ 2 := by
        have hgw_ne : g w ≠ 0 := abs_pos.mp hgw_pos
        have hid_yw : g w * (g y / g w - (-c₂ * e)) =
            (g y - c₂ ^ 2 * e ^ 3) + c₂ * e * (g w + c₂ * e ^ 2) := by
          field_simp [hgw_ne]; ring
        have hnum : |g w * (g y / g w - (-c₂ * e))| ≤ (Mgy4 + |c₂| * Mgw3) * |e| ^ 4 := by
          rw [hid_yw]
          have htri := abs_add_le (g y - c₂ ^ 2 * e ^ 3) (c₂ * e * (g w + c₂ * e ^ 2))
          rw [abs_mul, abs_mul] at htri
          calc
            |(g y - c₂ ^ 2 * e ^ 3) + c₂ * e * (g w + c₂ * e ^ 2)|
                ≤ |g y - c₂ ^ 2 * e ^ 3| + |c₂| * |e| * |g w + c₂ * e ^ 2| := htri
            _ ≤ Mgy4 * |e| ^ 4 + |c₂| * |e| * (Mgw3 * |e| ^ 3) := by gcongr
            _ = (Mgy4 + |c₂| * Mgw3) * |e| ^ 4 := by ring
        rw [abs_mul] at hnum
        have hdiv : |g y / g w - (-c₂ * e)| ≤ ((Mgy4 + |c₂| * Mgw3) * |e| ^ 4) / |g w| :=
          (le_div_iff₀' hgw_pos).mpr hnum
        calc
          |g y / g w - (-c₂ * e)|
              ≤ ((Mgy4 + |c₂| * Mgw3) * |e| ^ 4) / |g w| := hdiv
          _ ≤ ((Mgy4 + |c₂| * Mgw3) * |e| ^ 4) / ((|c₂| / 4) * |e| ^ 2) := by gcongr
          _ = (4 * (Mgy4 + |c₂| * Mgw3) / |c₂|) * |e| ^ 2 := by
              field_simp [hc₂_pos.ne', he_pos.ne']
      have hT_bound : |(1 + g y / g x + g y / g w) - (1 + κ * e)| ≤ MT2 * |e| ^ 2 := by
        have hκ_neg : κ = -c₂ := by rw [hκ_eq, hc₁_eq]; ring
        have hsplit : (1 + g y / g x + g y / g w) - (1 + κ * e) =
            g y / g x + (g y / g w - (-c₂ * e)) := by
          rw [hκ_neg]; ring
        rw [hsplit]
        calc
          |g y / g x + (g y / g w - (-c₂ * e))|
              ≤ |g y / g x| + |g y / g w - (-c₂ * e)| := abs_add_le _ _
          _ ≤ 3 * My3 * |e| ^ 2 + (4 * (Mgy4 + |c₂| * Mgw3) / |c₂|) * |e| ^ 2 :=
              add_le_add hyx_err hyw_err
          _ = MT2 * |e| ^ 2 := by rw [hMT2_eq]; ring
      have hαT : |(g x / (g w - g x)) * (1 + g y / g x + g y / g w) - 1 / c₁| ≤ MTα * |e| ^ 2 :=
        alpha_mul_T_second_order_bound hc₁ hMα2_nonneg he1 hα_bound hopt_ub hT_bound hMTα_eq
      rw [hC_eq]
      simpa only [hc₁_eq', hc₂_eq'] using
        step_order_plus_two_of_alphaT_bound hp hK hMTα_nonneg hc₁ he1 hz_le hz1
          (by simpa [hc₁_eq'] using hgz_ub) (htay (z x) hz1) (by simpa [hc₁_eq'] using hαT)

/-- Local fourth-order convergence of `SS2` in 1D (`Corollary 1`): for `ContDiff ℝ 3 g` with
`g xStar = 0` and `deriv g xStar ≠ 0`, `|ss2Step g x - xStar| ≤ C * |x - xStar| ^ 4` near
`xStar`. -/
theorem ss2Step_1d_quartic_local {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {xStar : ℝ}
    (hroot : g xStar = 0) (hc₁ : deriv g xStar ≠ 0) :
    ∃ δ > 0, ∃ C > 0, ∀ x : ℝ, |x - xStar| < δ → |ss2Step g x - xStar| ≤ C * |x - xStar| ^ 4 := by
  obtain ⟨K, hK, htay0⟩ := taylor_cubic_bound_of_contDiff hg xStar
  have htay : ∀ u : ℝ, |u - xStar| ≤ 1 →
      |g u - (deriv g xStar * (u - xStar) +
        (deriv (deriv g) xStar / 2) * (u - xStar) ^ 2)| ≤ K * |u - xStar| ^ 3 := fun u hu ↦ by
    simpa [hroot] using htay0 u hu
  obtain ⟨δ₁, hδ₁_pos, Cy, hCy_pos, _, _, hest⟩ := step_one_estimates hK hc₁ htay
  by_cases hc₁_ne : 1 + deriv g xStar = 0
  · have hc₁_val : deriv g xStar = -1 := by linarith only [hc₁_ne]
    obtain ⟨δ, hδ_pos, C, hC_pos, hstep⟩ :=
      ss_step_order_plus_two_neg_one (by omega : 2 ≤ 2) hK hCy_pos.le hroot hc₁_val htay
        ⟨δ₁, hδ₁_pos, fun x hx ↦ (hest x hx).2.2.2.2.2.2.1⟩
    refine ⟨δ, hδ_pos, C, hC_pos, fun x hx ↦ ?_⟩
    rw [ss2Step_real]
    simpa using hstep x hx
  · obtain ⟨δ, hδ_pos, C, hC_pos, hstep⟩ :=
      ss_step_order_plus_two (by omega : 2 ≤ 2) hK hCy_pos.le hroot hc₁ hc₁_ne htay
        ⟨δ₁, hδ₁_pos, fun x hx ↦ (hest x hx).2.2.2.2.2.2.1⟩
    refine ⟨δ, hδ_pos, C, hC_pos, fun x hx ↦ ?_⟩
    rw [ss2Step_real]
    simpa using hstep x hx

/-- Local sixth-order convergence of `SS3` in 1D (`Corollary 1`): for `ContDiff ℝ 3 g` with
`g xStar = 0` and `deriv g xStar ≠ 0`, `|ss3Step g x - xStar| ≤ C * |x - xStar| ^ 6` near
`xStar`. -/
theorem ss3Step_1d_sextic_local {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {xStar : ℝ}
    (hroot : g xStar = 0) (hc₁ : deriv g xStar ≠ 0) :
    ∃ δ > 0, ∃ C > 0, ∀ x : ℝ, |x - xStar| < δ → |ss3Step g x - xStar| ≤ C * |x - xStar| ^ 6 := by
  obtain ⟨K, hK, htay0⟩ := taylor_cubic_bound_of_contDiff hg xStar
  have htay : ∀ u : ℝ, |u - xStar| ≤ 1 →
      |g u - (deriv g xStar * (u - xStar) +
        (deriv (deriv g) xStar / 2) * (u - xStar) ^ 2)| ≤ K * |u - xStar| ^ 3 := fun u hu ↦ by
    simpa [hroot] using htay0 u hu
  obtain ⟨δ₂, hδ₂_pos, Cz, hCz_pos, hss2⟩ := ss2Step_1d_quartic_local hg hroot hc₁
  by_cases hc₁_ne : 1 + deriv g xStar = 0
  · have hc₁_val : deriv g xStar = -1 := by linarith only [hc₁_ne]
    obtain ⟨δ, hδ_pos, C, hC_pos, hstep⟩ :=
      ss_step_order_plus_two_neg_one (by omega : 2 ≤ 4) hK hCz_pos.le hroot hc₁_val htay
        ⟨δ₂, hδ₂_pos, hss2⟩
    refine ⟨δ, hδ_pos, C, hC_pos, fun x hx ↦ ?_⟩
    rw [ss3Step_real]
    simpa using hstep x hx
  · obtain ⟨δ, hδ_pos, C, hC_pos, hstep⟩ :=
      ss_step_order_plus_two (by omega : 2 ≤ 4) hK hCz_pos.le hroot hc₁ hc₁_ne htay
        ⟨δ₂, hδ₂_pos, hss2⟩
    refine ⟨δ, hδ_pos, C, hC_pos, fun x hx ↦ ?_⟩
    rw [ss3Step_real]
    simpa using hstep x hx

end OneDimensionalHigherOrderRates

end Papers.arxiv_2604_21526
