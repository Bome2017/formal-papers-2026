module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Emmanuel N. Saridakis, Tapan Saha, Subenoy Chakraborty, "Accelerating scaling solutions from
   dark matter particle creation", arXiv:2604.21770 (v2), https://arxiv.org/abs/2604.21770, DOI:
   https://doi.org/10.1016/j.physletb.2026.140483. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21770.ModelESetup

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Model E Threshold Lyapunov Dissipativity Estimate at `E₄` (`δ = 3 * (1 + w)`)

Auxiliary algebraic and analytic dissipativity inequality for the explicit Lyapunov function
`V(x, z) = (1 - x) * exp (-K * (z - 3 / (3 + α))) + M * (z - 3 / (3 + α)) ^ 2` at the
non-hyperbolic threshold `δ = 3 * (1 + w)` (`0 < α`, `0 ≤ w`) of the equilibrium
`E₄(1, 3 / (3 + α))` for Model E (`vfE w α δ`) from Halder et al. (`arXiv:2604.21770v2`).

## Main declarations

* `vfE_ptE4_lyapunov_dissipative`

## Source correspondence

- `Matter_Creation+interaction.tex`:
  Sec. 3.3.1 (line 816) and Appendix Table 3 (`\label{tab:model3-positive-w}`, lines 1437–1440).
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

/-! ### Threshold Lyapunov Dissipativity Inequality for `E₄(1, 3 / (3 + α))` -/

/-- Dissipativity estimate along `vfE w α (3 * (1 + w))` on
`ball (ptE4 α) r₀ ∩ physicalDomain` for the threshold Lyapunov function
`V(x, z) = (1 - x) * exp (-K * (z - 3 / (3 + α))) + M * (z - 3 / (3 + α)) ^ 2`. -/
theorem vfE_ptE4_lyapunov_dissipative {w α K M P₀ a b c C₁ Du Dv r₀ : ℝ}
    (hα : 0 < α) (hw : 0 ≤ w)
    (hK : K = 2 * (3 + α) ^ 2 / (3 * α))
    (hM : M = 2 * (3 + α) ^ 4 / (9 * α ^ 2 * (1 + w)))
    (hP₀ : P₀ = 9 * α / (2 * (3 + α) ^ 2))
    (ha : a = 3 * α * (1 + w) / (3 + α))
    (hb : b = 2 * (3 + α))
    (hc : c = 2 * (3 + α) ^ 3 / (3 * α * (1 + w)))
    (hC₁ : C₁ = α * (1 + w) / (3 + α) + (3 + α) / 3 + α / 3 + w)
    (hDu : Du = 6 * (1 + w) + 6 * K * C₁)
    (hDv : Dv = 6 * K * C₁ + 2 * M * P₀ * (α / 3 + w) + 12 * M * C₁)
    (hK_pos : 0 < K) (hM_pos : 0 < M) (hP₀_pos : 0 < P₀) (ha_pos : 0 < a)
    (hC₁_pos : 0 < C₁) (hDu_pos : 0 < Du) (hDv_pos : 0 < Dv)
    (hr₀ : 0 < r₀) (hr₀_one : r₀ ≤ 1) (hr₀_K : r₀ ≤ 1 / (8 * K))
    (hr₀_u : r₀ ≤ a / (8 * Du)) (hr₀_v : r₀ ≤ c / (3 * Dv))
    {y : ℝ × ℝ} (hy : y ∈ ball (ptE4 α) r₀ ∩ physicalDomain) :
    (-Real.exp (-K * (y.2 - 3 / (3 + α)))) * (vfE w α (3 * (1 + w)) y).1 +
      (-K * (1 - y.1) * Real.exp (-K * (y.2 - 3 / (3 + α))) +
        2 * M * (y.2 - 3 / (3 + α))) * (vfE w α (3 * (1 + w)) y).2 ≤ 0 := by
  have h3α : 0 < 3 + α := by linarith only [hα]
  have h1w : 0 < 1 + w := by linarith only [hw]
  have hy_in := mem_physicalDomain_iff.mp hy.2
  have hball : max |y.1 - 1| |y.2 - 3 / (3 + α)| < r₀ := by
    simpa [ptE4_apply, Prod.norm_def] using mem_ball_iff_norm.mp hy.1
  let u : ℝ := 1 - y.1
  let v : ℝ := y.2 - 3 / (3 + α)
  let E : ℝ := Real.exp (-K * v)
  let L : ℝ := (α * (1 + w) / (3 + α)) * u - ((3 + α) / 3) * v
  let dP : ℝ := (3 / 2) * ((α - 3) / (3 + α) - v) * v
  have hu_nn : 0 ≤ u := sub_nonneg.mpr hy_in.1.2
  have hu_le1 : u ≤ 1 := by dsimp [u]; linarith only [hy_in.1.1]
  have hu_lt : u < r₀ := by
    have : |y.1 - 1| < r₀ := (le_max_left _ _).trans_lt hball
    rwa [abs_sub_comm, abs_of_nonneg hu_nn] at this
  have hv_lt : |v| < r₀ := (le_max_right _ _).trans_lt hball
  have hv_le1 : |v| ≤ 1 := hv_lt.le.trans hr₀_one
  have hKv : K * |v| ≤ 1 / 8 := by
    calc K * |v| ≤ K * r₀ := mul_le_mul_of_nonneg_left hv_lt.le hK_pos.le
      _ ≤ K * (1 / (8 * K)) := mul_le_mul_of_nonneg_left hr₀_K hK_pos.le
      _ = 1 / 8 := by field_simp [hK_pos.ne']
  have hE_ge : 7 / 8 ≤ E := by
    have h1 := Real.add_one_le_exp (-K * v)
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self v) hK_pos.le
    change 7 / 8 ≤ Real.exp (-K * v)
    linarith only [h1, h2, hKv]
  have hE_le : E ≤ 2 := by
    have hpos : 1 / 2 ≤ Real.exp (K * v) := by
      have h1 := Real.add_one_le_exp (K * v)
      have h2 := mul_le_mul_of_nonneg_left (neg_le_abs v) hK_pos.le
      linarith only [h1, h2, hKv]
    have hinv : (Real.exp (K * v))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (Real.exp_pos _) two_pos]
      linarith only [hpos]
    simpa [E, Real.exp_neg] using hinv
  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
  have hdP_bd : |dP| ≤ 3 * |v| := by
    have hrat : |(α - 3) / (3 + α)| ≤ 1 := by
      rw [abs_div, abs_of_pos h3α, div_le_one h3α, abs_le]
      constructor <;> linarith only [hα]
    have hfac : |(α - 3) / (3 + α) - v| ≤ 2 :=
      (abs_sub _ _).trans (by linarith only [hrat, hv_le1])
    calc |dP| = (3 / 2) * |(α - 3) / (3 + α) - v| * |v| := by
          dsimp [dP]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      _ ≤ (3 / 2) * 2 * |v| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (by norm_num)) (abs_nonneg v)
      _ = 3 * |v| := by ring
  have hL_bd : |L + (α / 3 - w) * u * v| ≤ C₁ * (u + |v|) := by
    have h1 : |L| ≤ (α * (1 + w) / (3 + α)) * u + ((3 + α) / 3) * |v| := by
      calc |L| ≤ |(α * (1 + w) / (3 + α)) * u| + |((3 + α) / 3) * v| := abs_sub _ _
        _ = (α * (1 + w) / (3 + α)) * u + ((3 + α) / 3) * |v| := by
            rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hu_nn,
              abs_mul, abs_of_nonneg (by positivity)]
    have h2 : |(α / 3 - w) * u * v| ≤ (α / 3 + w) * (u + |v|) := by
      have haw : |α / 3 - w| ≤ α / 3 + w := by
        rw [abs_le]; constructor <;> linarith only [hα, hw]
      calc |(α / 3 - w) * u * v| = |α / 3 - w| * u * |v| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hu_nn]
        _ ≤ (α / 3 + w) * 1 * |v| :=
            mul_le_mul_of_nonneg_right (mul_le_mul haw hu_le1 hu_nn (by positivity)) (abs_nonneg v)
        _ = (α / 3 + w) * |v| := by ring
        _ ≤ (α / 3 + w) * (u + |v|) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hu_nn) (by positivity)
    have h3 : (α * (1 + w) / (3 + α)) * u + ((3 + α) / 3) * |v| ≤
        (α * (1 + w) / (3 + α) + (3 + α) / 3) * (u + |v|) := by
      have hdiff : 0 ≤ (α * (1 + w) / (3 + α)) * |v| + ((3 + α) / 3) * u := by positivity
      linarith only [hdiff]
    calc |L + (α / 3 - w) * u * v| ≤ |L| + |(α / 3 - w) * u * v| := abs_add_le _ _
      _ ≤ (α * (1 + w) / (3 + α) + (3 + α) / 3) * (u + |v|) + (α / 3 + w) * (u + |v|) :=
          add_le_add (h1.trans h3) h2
      _ = C₁ * (u + |v|) := by rw [hC₁]; ring
  have hvf1 : (vfE w α (3 * (1 + w)) y).1 = (3 + α) * u * v - (3 + α) * u ^ 2 * v := by
    have hy1 : y.1 = 1 - u := by dsimp [u]; ring
    have hy2 : y.2 = 3 / (3 + α) + v := by dsimp [v]; ring
    simp only [vfE_apply]
    rw [hy1, hy2]
    field_simp [h3α.ne']
    ring
  have hpre : (3 / 2 : ℝ) * y.2 * (1 - y.2) = P₀ + dP := by
    have hy2 : y.2 = 3 / (3 + α) + v := by dsimp [v]; ring
    rw [hy2, hP₀]
    dsimp [dP]
    field_simp [h3α.ne']
    ring
  have hlin : (1 + w * (1 - y.1)) * (1 - y.2) - α * y.1 * y.2 / 3 =
      L + (α / 3 - w) * u * v := by
    have hy1 : y.1 = 1 - u := by dsimp [u]; ring
    have hy2 : y.2 = 3 / (3 + α) + v := by dsimp [v]; ring
    rw [hy1, hy2]
    dsimp [L]
    field_simp [h3α.ne']
    ring
  have hvf2 : (vfE w α (3 * (1 + w)) y).2 =
      (P₀ + dP) * (L + (α / 3 - w) * u * v) := by
    rw [vfE_apply, hpre, hlin]
  have hKP₀ : K * P₀ = 3 := by rw [hK, hP₀]; field_simp [h3α.ne', hα.ne']; norm_num
  have hKa : 3 * (α * (1 + w) / (3 + α)) = a := by rw [ha]; ring
  have hKb : 2 * M * P₀ * (α * (1 + w) / (3 + α)) = b := by
    rw [hM, hP₀, hb]; field_simp [h3α.ne', hα.ne', h1w.ne']
  have hKc : 2 * M * P₀ * ((3 + α) / 3) = c := by
    rw [hM, hP₀, hc]; field_simp [h3α.ne', hα.ne', h1w.ne']
  have hid : (-E) * (vfE w α (3 * (1 + w)) y).1 +
      (-K * u * E + 2 * M * v) * (vfE w α (3 * (1 + w)) y).2 =
      E * (-a * u ^ 2) + (b * u * v - c * v ^ 2) +
        E * (3 * (1 + w) * u ^ 2 * v) +
        E * (-K * u * dP * (L + (α / 3 - w) * u * v)) +
        2 * M * v * (P₀ * (α / 3 - w) * u * v) +
        2 * M * v * (dP * (L + (α / 3 - w) * u * v)) := by
    rw [hvf1, hvf2]
    have hL_def : L = (α * (1 + w) / (3 + α)) * u - ((3 + α) / 3) * v := rfl
    calc (-E) * ((3 + α) * u * v - (3 + α) * u ^ 2 * v) +
          (-K * u * E + 2 * M * v) * ((P₀ + dP) * (L + (α / 3 - w) * u * v))
        = E * (-(K * P₀) * u * L + (3 + α) * u ^ 2 * v - (3 + α) * u * v -
            (K * P₀) * (α / 3 - w) * u ^ 2 * v) +
          2 * M * P₀ * v * L +
          E * (-K * u * dP * (L + (α / 3 - w) * u * v)) +
          2 * M * v * (P₀ * (α / 3 - w) * u * v) +
          2 * M * v * (dP * (L + (α / 3 - w) * u * v)) := by ring
      _ = E * (-3 * u * L + (3 + α) * u ^ 2 * v - (3 + α) * u * v -
            3 * (α / 3 - w) * u ^ 2 * v) +
          2 * M * P₀ * v * L +
          E * (-K * u * dP * (L + (α / 3 - w) * u * v)) +
          2 * M * v * (P₀ * (α / 3 - w) * u * v) +
          2 * M * v * (dP * (L + (α / 3 - w) * u * v)) := by rw [hKP₀]
      _ = E * (-(3 * (α * (1 + w) / (3 + α))) * u ^ 2 +
            (3 * (1 + w)) * u ^ 2 * v) +
          (2 * M * P₀ * (α * (1 + w) / (3 + α)) * (u * v) -
            2 * M * P₀ * ((3 + α) / 3) * v ^ 2) +
          E * (-K * u * dP * (L + (α / 3 - w) * u * v)) +
          2 * M * v * (P₀ * (α / 3 - w) * u * v) +
          2 * M * v * (dP * (L + (α / 3 - w) * u * v)) := by rw [hL_def]; ring
      _ = _ := by rw [hKa, hKb, hKc]; ring
  have hquad_main :
      E * (-a * u ^ 2) + (b * u * v - c * v ^ 2) ≤ -(1 / 8) * a * u ^ 2 - (1 / 3) * c * v ^ 2 := by
    have hEa : E * (-a * u ^ 2) ≤ -(7 / 8) * a * u ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hE_ge (mul_nonneg ha_pos.le (sq_nonneg u))
      linarith only [hmul]
    have hsq_id :
        -(7 / 8) * a * u ^ 2 + b * u * v - c * v ^ 2 =
          -(1 / 8) * a * u ^ 2 - (1 / 3) * c * v ^ 2 -
            (3 / (4 * a)) * (a * u - (2 * b / 3) * v) ^ 2 := by
      rw [ha, hb, hc]
      field_simp [h3α.ne', hα.ne', h1w.ne']
      ring
    have hsq_nn : 0 ≤ (3 / (4 * a)) * (a * u - (2 * b / 3) * v) ^ 2 := by positivity
    linarith only [hEa, hsq_id, hsq_nn]
  have hrem1 : E * (3 * (1 + w) * u ^ 2 * v) ≤ 6 * (1 + w) * r₀ * u ^ 2 := by
    have hv_r0 : v ≤ r₀ := (le_abs_self v).trans hv_lt.le
    have h1 : 3 * (1 + w) * u ^ 2 * v ≤ 3 * (1 + w) * u ^ 2 * r₀ :=
      mul_le_mul_of_nonneg_left hv_r0 (by positivity)
    have h2 : E * (3 * (1 + w) * u ^ 2 * v) ≤ 2 * (3 * (1 + w) * u ^ 2 * r₀) := by
      by_cases hsign : 0 ≤ 3 * (1 + w) * u ^ 2 * v
      · exact mul_le_mul hE_le h1 hsign zero_le_two
      · exact (mul_nonpos_of_nonneg_of_nonpos hE_nn (le_of_not_ge hsign)).trans (by positivity)
    linarith only [h2]
  have hrem2 :
      E * (-K * u * dP * (L + (α / 3 - w) * u * v)) ≤ 6 * K * C₁ * r₀ * (u ^ 2 + v ^ 2) := by
    have huv_sq : u * |v| * (u + |v|) ≤ r₀ * (u ^ 2 + v ^ 2) := by
      have h1 : u ^ 2 * |v| ≤ u ^ 2 * r₀ := mul_le_mul_of_nonneg_left hv_lt.le (sq_nonneg u)
      have h2 : u * v ^ 2 ≤ r₀ * v ^ 2 := mul_le_mul_of_nonneg_right hu_lt.le (sq_nonneg _)
      have heq : u * |v| * (u + |v|) = u ^ 2 * |v| + u * v ^ 2 := by rw [← sq_abs v]; ring
      linarith only [h1, h2, heq]
    have hbd : |E * (-K * u * dP * (L + (α / 3 - w) * u * v))| ≤
        6 * K * C₁ * r₀ * (u ^ 2 + v ^ 2) := by
      simp only [abs_mul, abs_neg, abs_of_nonneg hE_nn, abs_of_pos hK_pos, abs_of_nonneg hu_nn]
      calc E * (K * u * |dP| * |L + (α / 3 - w) * u * v|)
          ≤ 2 * (K * u * (3 * |v|) * (C₁ * (u + |v|))) := by
            have h1 : K * u * |dP| ≤ K * u * (3 * |v|) :=
              mul_le_mul_of_nonneg_left hdP_bd (mul_nonneg hK_pos.le hu_nn)
            have h2 : K * u * |dP| * |L + (α / 3 - w) * u * v| ≤
                K * u * (3 * |v|) * (C₁ * (u + |v|)) :=
              mul_le_mul h1 hL_bd (abs_nonneg _) (by positivity)
            exact mul_le_mul hE_le h2 (by positivity) zero_le_two
        _ = 6 * K * C₁ * (u * |v| * (u + |v|)) := by ring
        _ ≤ 6 * K * C₁ * (r₀ * (u ^ 2 + v ^ 2)) :=
            mul_le_mul_of_nonneg_left huv_sq (by positivity)
        _ = 6 * K * C₁ * r₀ * (u ^ 2 + v ^ 2) := by ring
    exact (le_abs_self _).trans hbd
  have hrem3 :
      2 * M * v * (P₀ * (α / 3 - w) * u * v) ≤ 2 * M * P₀ * (α / 3 + w) * r₀ * v ^ 2 := by
    have haw : α / 3 - w ≤ α / 3 + w := by linarith only [hw]
    have h1 : (α / 3 - w) * u ≤ (α / 3 + w) * r₀ := by
      by_cases hs : 0 ≤ α / 3 - w
      · exact mul_le_mul haw hu_lt.le hu_nn (by positivity)
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) hu_nn).trans (by positivity)
    have h2 : 2 * M * P₀ * ((α / 3 - w) * u) ≤ 2 * M * P₀ * ((α / 3 + w) * r₀) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    calc 2 * M * v * (P₀ * (α / 3 - w) * u * v)
        = 2 * M * P₀ * ((α / 3 - w) * u) * v ^ 2 := by ring
      _ ≤ 2 * M * P₀ * ((α / 3 + w) * r₀) * v ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg v)
      _ = 2 * M * P₀ * (α / 3 + w) * r₀ * v ^ 2 := by ring
  have hrem4 :
      2 * M * v * (dP * (L + (α / 3 - w) * u * v)) ≤ 12 * M * C₁ * r₀ * v ^ 2 := by
    have hbd : |2 * M * v * (dP * (L + (α / 3 - w) * u * v))| ≤ 12 * M * C₁ * r₀ * v ^ 2 := by
      simp only [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hM_pos]
      calc 2 * M * |v| * (|dP| * |L + (α / 3 - w) * u * v|)
          ≤ 2 * M * |v| * ((3 * |v|) * (C₁ * (u + |v|))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hdP_bd hL_bd (abs_nonneg _) (by positivity)) (by positivity)
        _ ≤ 2 * M * |v| * ((3 * |v|) * (C₁ * (2 * r₀))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by linarith only [hu_lt, hv_lt]) hC₁_pos.le)
                (by positivity)) (by positivity)
        _ = 12 * M * C₁ * r₀ * |v| ^ 2 := by ring
        _ = 12 * M * C₁ * r₀ * v ^ 2 := by rw [sq_abs]
    exact (le_abs_self _).trans hbd
  have hDur : Du * r₀ ≤ a / 8 := by
    calc Du * r₀ ≤ Du * (a / (8 * Du)) := mul_le_mul_of_nonneg_left hr₀_u hDu_pos.le
      _ = (Du * a) / (Du * 8) := by ring
      _ = a / 8 := mul_div_mul_left a 8 hDu_pos.ne'
  have hDvr : Dv * r₀ ≤ c / 3 := by
    calc Dv * r₀ ≤ Dv * (c / (3 * Dv)) := mul_le_mul_of_nonneg_left hr₀_v hDv_pos.le
      _ = (Dv * c) / (Dv * 3) := by ring
      _ = c / 3 := mul_div_mul_left c 3 hDv_pos.ne'
  have hquad_rem : Du * r₀ * u ^ 2 + Dv * r₀ * v ^ 2 ≤ (a / 8) * u ^ 2 + (c / 3) * v ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_right hDur (sq_nonneg u))
      (mul_le_mul_of_nonneg_right hDvr (sq_nonneg v))
  have hDu_eq : Du * r₀ * u ^ 2 = 6 * (1 + w) * r₀ * u ^ 2 + 6 * K * C₁ * r₀ * u ^ 2 := by
    rw [hDu]; ring
  have hDv_eq : Dv * r₀ * v ^ 2 = 6 * K * C₁ * r₀ * v ^ 2 +
      2 * M * P₀ * (α / 3 + w) * r₀ * v ^ 2 + 12 * M * C₁ * r₀ * v ^ 2 := by
    rw [hDv]; ring
  change (-E) * (vfE w α (3 * (1 + w)) y).1 +
      (-K * u * E + 2 * M * v) * (vfE w α (3 * (1 + w)) y).2 ≤ 0
  linarith only [hid, hquad_main, hrem1, hrem2, hrem3, hrem4, hquad_rem, hDu_eq, hDv_eq]

end Papers.arxiv_2604_21770
