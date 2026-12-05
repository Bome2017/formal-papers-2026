module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Hay, Nir Sharon, "Anchor-Based Function
   Extrapolation with Proven Bounds and Projection Guarantees", arXiv:2603.09937 (v1),
   https://arxiv.org/abs/2603.09937v1. Original paper copyright (c) 2026 Guy Hay, Nir Sharon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import Papers.arxiv_2603_09937.FeasibleSet

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Metric Projection Guarantees on Single-Anchor Balls and Multi-Anchor Feasible Sets

Formalizes Section 3.2 and Appendix A.1 of Guy Hay and Nir Sharon, *Anchor-Based Function
Extrapolation with Proven Bounds and Projection Guarantees* (`arXiv:2603.09937v1`):

1. **Planar disk distance-reduction lemma (`\label{lemma:circle_point_circle_with_bounds}`,
   Appendix A.1)**: for $0 \le R < p$ and $B = (x, y)$ in the closed disk $x^2 + y^2 \le R^2$,
   $d(x, y) = \sqrt{(p - x)^2 + y^2} - \sqrt{(R - x)^2 + y^2}$ attains a global minimum and global
   maximum on the disk, satisfies the sharp bounds
   $\frac{(p - R)^{3/2}}{\sqrt{p}} \le d(x, y) \le p - R$, attains $p - R$ iff $y = 0$ (the
   horizontal diameter), and for $0 < R < p$ attains $\frac{(p - R)^{3/2}}{\sqrt{p}}$ iff
   $(x, y) = (x_\star, \pm y_\star)$ with $x_\star = \frac{R(p + R)}{2p}$ and
   $y_\star = \sqrt{R^2 - x_\star^2}$.
2. **Single-anchor ball projection guarantee (`\label{thm:gurantee1}` / `\label{theorem:5}`)**:
   in any real inner product space, `anchorFeasibleSet a δ` ($\delta \ge 0$) is a Chebyshev set
   with closed-form projection `anchorBallProj`, metric projection never increases $\|f - \cdot\|$,
   and whenever $g \notin \mathcal{S}(a, \delta)$, $\|f - h\| < \|f - g\|$ with quantitative
   improvement sandwich $\Delta \sqrt{\frac{\Delta}{\delta + \Delta}} \le \|f - g\| - \|f - h\|
   \le \Delta$ where $\Delta = \|g - h\| = \|g - a\| - \delta$.
3. **Multi-anchor convex feasible projection guarantee**:
   in any complete real inner product (Hilbert) space, every nonempty `minimalFeasibleSet a δ` is
   closed, convex, and Chebyshev, and its metric projection $h$ satisfies
   $\|f - h\|^2 + \|h - g\|^2 \le \|f - g\|^2$, hence $\|f - h\| \le \|f - g\|$ with strict
   inequality whenever $g \notin \mathcal{S}$.

## Main declarations

* `Papers.arxiv_2603_09937.diskImprovement`, `Papers.arxiv_2603_09937.diskMinX`,
  `Papers.arxiv_2603_09937.diskMinY`, `Papers.arxiv_2603_09937.diskImprovement_bounds`,
  `Papers.arxiv_2603_09937.diskImprovement_eq_upper_iff`,
  `Papers.arxiv_2603_09937.diskImprovement_eq_lower_iff`,
  `Papers.arxiv_2603_09937.diskImprovement_min_lt_max`,
  `Papers.arxiv_2603_09937.exists_isMinOn_and_isMaxOn_diskImprovement`: Lemma 3.4 and
  Appendix A.1.
* `Papers.arxiv_2603_09937.anchorBallProj`,
  `Papers.arxiv_2603_09937.isChebyshev_anchorFeasibleSet`,
  `Papers.arxiv_2603_09937.chebyshevProj_anchorFeasibleSet_eq`,
  `Papers.arxiv_2603_09937.norm_sub_le_of_mem_metricProjSet_anchorFeasibleSet`,
  `Papers.arxiv_2603_09937.anchorFeasibleSet_projection_improvement`,
  `Papers.arxiv_2603_09937.chebyshevProj_anchorFeasibleSet_guarantee`: Theorem 3.5
  (`thm:gurantee1` / `theorem:5`).
* `Papers.arxiv_2603_09937.isChebyshev_minimalFeasibleSet`,
  `Papers.arxiv_2603_09937.norm_sub_sq_add_le_of_mem_metricProjSet_convex`,
  `Papers.arxiv_2603_09937.minimalFeasibleSet_projection_guarantee`,
  `Papers.arxiv_2603_09937.chebyshevProj_minimalFeasibleSet_guarantee`: Theorem 3.6
  (`thm:convex_projection`).

## Source correspondence

* `arXiv_main.tex`:
  - `\label{lemma:circle_point_circle_with_bounds}`,
    `\label{appendix:lemma_circle_point_circle_with_bounds_proof}`:
    `Papers.arxiv_2603_09937.diskImprovement`, `Papers.arxiv_2603_09937.diskMinX`,
    `Papers.arxiv_2603_09937.diskMinY`, `Papers.arxiv_2603_09937.diskImprovement_bounds`,
    `Papers.arxiv_2603_09937.diskImprovement_eq_upper_iff`,
    `Papers.arxiv_2603_09937.diskImprovement_eq_lower_iff`,
    `Papers.arxiv_2603_09937.diskImprovement_min_lt_max`,
    `Papers.arxiv_2603_09937.exists_isMinOn_and_isMaxOn_diskImprovement`.
  - `\label{thm:gurantee1}` / `\label{theorem:5}`:
    `Papers.arxiv_2603_09937.isChebyshev_anchorFeasibleSet`,
    `Papers.arxiv_2603_09937.norm_sub_le_of_mem_metricProjSet_anchorFeasibleSet`,
    `Papers.arxiv_2603_09937.anchorFeasibleSet_projection_improvement`,
    `Papers.arxiv_2603_09937.chebyshevProj_anchorFeasibleSet_guarantee`.
  - `\label{thm:convex_projection}`:
    `Papers.arxiv_2603_09937.isChebyshev_minimalFeasibleSet`,
    `Papers.arxiv_2603_09937.minimalFeasibleSet_projection_guarantee`,
    `Papers.arxiv_2603_09937.chebyshevProj_minimalFeasibleSet_guarantee`.

## Formalization Notes

None in this section.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09937

open Metric NormedSpace Set
open scoped InnerProductSpace

/-! ### 1. Planar Disk Distance-Reduction Lemma (Lemma 3.4 & Appendix A.1) -/

section DiskLemma

/-- Planar projection distance-reduction functional
$d(x, y) = \sqrt{(p - x)^2 + y^2} - \sqrt{(R - x)^2 + y^2}$. -/
def diskImprovement (p R x y : ℝ) : ℝ :=
  Real.sqrt ((p - x) ^ 2 + y ^ 2) - Real.sqrt ((R - x) ^ 2 + y ^ 2)

/-- Definitional expansion of `Papers.arxiv_2603_09937.diskImprovement`. -/
theorem diskImprovement_def (p R x y : ℝ) :
    diskImprovement p R x y =
      Real.sqrt ((p - x) ^ 2 + y ^ 2) - Real.sqrt ((R - x) ^ 2 + y ^ 2) := by rfl

/-- Boundary $x$-coordinate $x_\star = \frac{R(p + R)}{2p}$ of the global minimizers of
`diskImprovement p R` on the closed disk of radius `R`. -/
def diskMinX (p R : ℝ) : ℝ := R * (p + R) / (2 * p)

/-- Definitional expansion of `Papers.arxiv_2603_09937.diskMinX`. -/
theorem diskMinX_def (p R : ℝ) : diskMinX p R = R * (p + R) / (2 * p) := by rfl

/-- Nonnegative boundary $y$-coordinate $y_\star = \sqrt{R^2 - x_\star^2}$ of the global
minimizers of `diskImprovement p R` on the closed disk of radius `R`. -/
def diskMinY (p R : ℝ) : ℝ := Real.sqrt (R ^ 2 - diskMinX p R ^ 2)

/-- Definitional expansion of `Papers.arxiv_2603_09937.diskMinY`. -/
theorem diskMinY_def (p R : ℝ) : diskMinY p R = Real.sqrt (R ^ 2 - diskMinX p R ^ 2) := by rfl

private lemma rpow_three_halves_div_sqrt_eq {p R : ℝ} (hR : 0 ≤ R) (hpR : R < p) :
    (p - R) ^ (3 / 2 : ℝ) / Real.sqrt p = (p - R) * Real.sqrt ((p - R) / p) := by
  have hsub : 0 < p - R := sub_pos.mpr hpR
  have hp : 0 < p := hR.trans_lt hpR
  have hrpow : (p - R) ^ (3 / 2 : ℝ) = (p - R) * Real.sqrt (p - R) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hsub, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hrpow, Real.sqrt_div hsub.le, mul_div_assoc]

private lemma lower_lt_upper_rpow {p R : ℝ} (hR : 0 < R) (hpR : R < p) :
    (p - R) ^ (3 / 2 : ℝ) / Real.sqrt p < p - R := by
  have hp : 0 < p := hR.trans hpR
  have hsub : 0 < p - R := sub_pos.mpr hpR
  rw [rpow_three_halves_div_sqrt_eq hR.le hpR]
  have hlt1 : Real.sqrt ((p - R) / p) < 1 :=
    (Real.sqrt_lt_sqrt (div_nonneg hsub.le hp.le)
      ((div_lt_one hp).mpr (by linarith))).trans_eq Real.sqrt_one
  nlinarith

/-- Geometric location of $(x_\star, \pm y_\star)$ on the boundary circle $x^2 + y^2 = R^2$ for
$0 < R < p$: $0 < x_\star < R$, $0 < y_\star$, and $x_\star^2 + (\pm y_\star)^2 = R^2$. -/
theorem diskMin_mem_circle {p R : ℝ} (hR : 0 < R) (hpR : R < p) :
    0 < diskMinX p R ∧ diskMinX p R < R ∧ 0 < diskMinY p R ∧
      diskMinX p R ^ 2 + diskMinY p R ^ 2 = R ^ 2 ∧
      diskMinX p R ^ 2 + (-diskMinY p R) ^ 2 = R ^ 2 := by
  have hp : 0 < p := hR.trans hpR
  have hx_pos : 0 < diskMinX p R := by
    rw [diskMinX_def]
    positivity
  have hx_lt : diskMinX p R < R := by
    rw [diskMinX_def, div_lt_iff₀ (by positivity)]
    nlinarith
  have hsq_lt : diskMinX p R ^ 2 < R ^ 2 :=
    pow_lt_pow_left₀ hx_lt hx_pos.le two_ne_zero
  have hy_pos : 0 < diskMinY p R := Real.sqrt_pos.mpr (sub_pos.mpr hsq_lt)
  have hsum : diskMinX p R ^ 2 + diskMinY p R ^ 2 = R ^ 2 := by
    rw [diskMinY_def, Real.sq_sqrt (sub_pos.mpr hsq_lt).le]
    ring
  exact ⟨hx_pos, hx_lt, hy_pos, hsum, by simpa using hsum⟩

private lemma abs_x_le_of_disk {R x y : ℝ} (hR : 0 ≤ R) (hdisk : x ^ 2 + y ^ 2 ≤ R ^ 2) :
    -R ≤ x ∧ x ≤ R := by
  have hx2 : x ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg y]
  have habs : |x| ≤ R := by
    simpa [abs_of_nonneg hR] using sq_le_sq.mp hx2
  exact abs_le.mp habs

private lemma diskImprovement_mul_sum_sqrt (p R x y : ℝ) :
    diskImprovement p R x y *
        (Real.sqrt ((p - x) ^ 2 + y ^ 2) + Real.sqrt ((R - x) ^ 2 + y ^ 2)) =
      (p - R) * (p + R - 2 * x) := by
  rw [diskImprovement_def]
  calc (Real.sqrt ((p - x) ^ 2 + y ^ 2) - Real.sqrt ((R - x) ^ 2 + y ^ 2)) *
          (Real.sqrt ((p - x) ^ 2 + y ^ 2) + Real.sqrt ((R - x) ^ 2 + y ^ 2))
      = Real.sqrt ((p - x) ^ 2 + y ^ 2) ^ 2 - Real.sqrt ((R - x) ^ 2 + y ^ 2) ^ 2 := by ring
    _ = ((p - x) ^ 2 + y ^ 2) - ((R - x) ^ 2 + y ^ 2) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    _ = (p - R) * (p + R - 2 * x) := by ring

private lemma boundary_algebra_sq {p R x : ℝ} (hR : 0 ≤ R) (hpR : R < p) (hxR : x ≤ R) :
    p * (p ^ 2 - 2 * p * x + R ^ 2) -
        p * ((p - R) * Real.sqrt ((p - R) / p) + Real.sqrt (2 * R * (R - x))) ^ 2 =
      (p - R) * (Real.sqrt (2 * p * (R - x)) - Real.sqrt (R * (p - R))) ^ 2 := by
  set L : ℝ := (p - R) * Real.sqrt ((p - R) / p)
  set B₀ : ℝ := Real.sqrt (2 * R * (R - x))
  set U : ℝ := Real.sqrt (2 * p * (R - x))
  set V : ℝ := Real.sqrt (R * (p - R))
  have hsub : 0 < p - R := sub_pos.mpr hpR
  have hp : 0 < p := hR.trans_lt hpR
  have hRx : 0 ≤ R - x := sub_nonneg.mpr hxR
  have hL_sq : p * L ^ 2 = (p - R) ^ 3 := by
    dsimp [L]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hsub.le hp.le)]
    field_simp [hp.ne']
  have hB₀_sq : B₀ ^ 2 = 2 * R * (R - x) := Real.sq_sqrt (by positivity)
  have hU_sq : U ^ 2 = 2 * p * (R - x) := Real.sq_sqrt (by positivity)
  have hV_sq : V ^ 2 = R * (p - R) := Real.sq_sqrt (by positivity)
  have hpL : p * L = (p - R) * Real.sqrt (p * (p - R)) := by
    dsimp [L]
    have hp_sqrt : p * Real.sqrt ((p - R) / p) = Real.sqrt (p * (p - R)) := by
      nth_rw 1 [← Real.sqrt_sq hp.le]
      rw [← Real.sqrt_mul (sq_nonneg p)]
      congr 1
      field_simp [hp.ne']
    calc p * ((p - R) * Real.sqrt ((p - R) / p))
        = (p - R) * (p * Real.sqrt ((p - R) / p)) := by ring
      _ = (p - R) * Real.sqrt (p * (p - R)) := by rw [hp_sqrt]
  have hprod : Real.sqrt (p * (p - R)) * B₀ = U * V := by
    dsimp [B₀, U, V]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hcross : p * (2 * L * B₀) = 2 * (p - R) * (U * V) := by
    calc p * (2 * L * B₀) = 2 * ((p * L) * B₀) := by ring
      _ = 2 * (((p - R) * Real.sqrt (p * (p - R))) * B₀) := by rw [hpL]
      _ = 2 * (p - R) * (Real.sqrt (p * (p - R)) * B₀) := by ring
      _ = 2 * (p - R) * (U * V) := by rw [hprod]
  calc p * (p ^ 2 - 2 * p * x + R ^ 2) - p * (L + B₀) ^ 2
      = p * (p ^ 2 - 2 * p * x + R ^ 2) - (p * L ^ 2 + p * (2 * L * B₀) + p * B₀ ^ 2) := by ring
    _ = p * (p ^ 2 - 2 * p * x + R ^ 2) -
          ((p - R) ^ 3 + 2 * (p - R) * (U * V) + p * (2 * R * (R - x))) := by
        rw [hL_sq, hcross, hB₀_sq]
    _ = (p - R) * (2 * p * (R - x) - 2 * (U * V) + R * (p - R)) := by ring
    _ = (p - R) * (U ^ 2 - 2 * (U * V) + V ^ 2) := by rw [hU_sq, hV_sq]
    _ = (p - R) * (U - V) ^ 2 := by ring

/-- Sharp closed-disk distance-reduction bounds: for $0 \le R < p$ and any $(x, y)$ in the closed
disk $x^2 + y^2 \le R^2$, $\frac{(p - R)^{3/2}}{\sqrt{p}} \le d(x, y) \le p - R$. -/
theorem diskImprovement_bounds {p R x y : ℝ} (hR : 0 ≤ R) (hpR : R < p)
    (hdisk : x ^ 2 + y ^ 2 ≤ R ^ 2) :
    (p - R) ^ (3 / 2 : ℝ) / Real.sqrt p ≤ diskImprovement p R x y ∧
      diskImprovement p R x y ≤ p - R := by
  obtain ⟨_, hxR⟩ := abs_x_le_of_disk hR hdisk
  have hsub : 0 < p - R := sub_pos.mpr hpR
  have hp : 0 < p := hR.trans_lt hpR
  have hpx : 0 < p - x := by linarith
  have hRx : 0 ≤ R - x := sub_nonneg.mpr hxR
  set A := Real.sqrt ((p - x) ^ 2 + y ^ 2)
  set B := Real.sqrt ((R - x) ^ 2 + y ^ 2)
  have hA_ge : p - x ≤ A :=
    calc p - x = Real.sqrt ((p - x) ^ 2) := (Real.sqrt_sq hpx.le).symm
      _ ≤ A := Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  have hB_ge : R - x ≤ B :=
    calc R - x = Real.sqrt ((R - x) ^ 2) := (Real.sqrt_sq hRx).symm
      _ ≤ B := Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  have hAB_pos : 0 < A + B := by linarith
  have hrat := diskImprovement_mul_sum_sqrt p R x y
  constructor
  · rw [rpow_three_halves_div_sqrt_eq hR hpR]
    set L : ℝ := (p - R) * Real.sqrt ((p - R) / p)
    set A₀ : ℝ := Real.sqrt (p ^ 2 - 2 * p * x + R ^ 2)
    set B₀ : ℝ := Real.sqrt (2 * R * (R - x))
    have hy_le : y ^ 2 ≤ R ^ 2 - x ^ 2 := by linarith
    have hA_le : A ≤ A₀ := Real.sqrt_le_sqrt (by linarith)
    have hB_le : B ≤ B₀ := Real.sqrt_le_sqrt (by linarith)
    have hA₀_sq_nn : 0 ≤ p ^ 2 - 2 * p * x + R ^ 2 := by
      have : (p - x) ^ 2 + (R ^ 2 - x ^ 2) = p ^ 2 - 2 * p * x + R ^ 2 := by ring
      linarith [sq_nonneg (p - x), hy_le, sq_nonneg y]
    have hA₀B₀_pos : 0 < A₀ + B₀ := by linarith
    have hbdry_id : (A₀ - B₀) * (A₀ + B₀) = (p - R) * (p + R - 2 * x) := by
      calc (A₀ - B₀) * (A₀ + B₀) = A₀ ^ 2 - B₀ ^ 2 := by ring
        _ = (p ^ 2 - 2 * p * x + R ^ 2) - 2 * R * (R - x) := by
              rw [Real.sq_sqrt hA₀_sq_nn, Real.sq_sqrt (by positivity)]
        _ = (p - R) * (p + R - 2 * x) := by ring
    have hsq_diff := boundary_algebra_sq hR hpR hxR
    have hp_le : p * (L + B₀) ^ 2 ≤ p * A₀ ^ 2 := by
      rw [Real.sq_sqrt hA₀_sq_nn]
      have hnn : 0 ≤ (p - R) * (Real.sqrt (2 * p * (R - x)) - Real.sqrt (R * (p - R))) ^ 2 := by
        positivity
      linarith
    have hLB_le_A₀ : L + B₀ ≤ A₀ :=
      le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
        (le_of_mul_le_mul_left hp_le hp)
    have hL_le_bdry : L ≤ A₀ - B₀ := by linarith
    have hbdry_le_disk : A₀ - B₀ ≤ diskImprovement p R x y := by
      have hmul : (A₀ - B₀) * (A + B) ≤ diskImprovement p R x y * (A + B) := by
        rw [hrat, ← hbdry_id]
        have hA₀_sub_nn : 0 ≤ A₀ - B₀ := by
          have hL_nn : 0 ≤ L := by positivity
          linarith
        exact mul_le_mul_of_nonneg_left (add_le_add hA_le hB_le) hA₀_sub_nn
      exact le_of_mul_le_mul_right hmul hAB_pos
    exact hL_le_bdry.trans hbdry_le_disk
  · have hmul : diskImprovement p R x y * (A + B) ≤ (p - R) * (A + B) := by
      rw [hrat]
      exact mul_le_mul_of_nonneg_left (by linarith) hsub.le
    exact le_of_mul_le_mul_right hmul hAB_pos

/-- Upper-bound attainment on the closed disk $x^2 + y^2 \le R^2$ ($0 \le R < p$):
$d(x, y) = p - R$ holds if and only if $y = 0$. -/
theorem diskImprovement_eq_upper_iff {p R x y : ℝ} (hR : 0 ≤ R) (hpR : R < p)
    (hdisk : x ^ 2 + y ^ 2 ≤ R ^ 2) :
    diskImprovement p R x y = p - R ↔ y = 0 := by
  obtain ⟨_, hxR⟩ := abs_x_le_of_disk hR hdisk
  have hsub : 0 < p - R := sub_pos.mpr hpR
  have hpx : 0 < p - x := by linarith
  have hRx : 0 ≤ R - x := sub_nonneg.mpr hxR
  constructor
  · intro heq
    have hrat := diskImprovement_mul_sum_sqrt p R x y
    rw [heq] at hrat
    have hsum : Real.sqrt ((p - x) ^ 2 + y ^ 2) + Real.sqrt ((R - x) ^ 2 + y ^ 2) =
        p + R - 2 * x := mul_left_cancel₀ hsub.ne' hrat
    have hA_ge : p - x ≤ Real.sqrt ((p - x) ^ 2 + y ^ 2) :=
      calc p - x = Real.sqrt ((p - x) ^ 2) := (Real.sqrt_sq hpx.le).symm
        _ ≤ Real.sqrt ((p - x) ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
    have hB_ge : R - x ≤ Real.sqrt ((R - x) ^ 2 + y ^ 2) :=
      calc R - x = Real.sqrt ((R - x) ^ 2) := (Real.sqrt_sq hRx).symm
        _ ≤ Real.sqrt ((R - x) ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
    have hA_eq : Real.sqrt ((p - x) ^ 2 + y ^ 2) = p - x := by linarith
    have hsq := congrArg (· ^ 2) hA_eq
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hy2 : y ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hy2
  · rintro rfl
    simp only [diskImprovement_def, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpx.le,
      Real.sqrt_sq hRx]
    ring

/-- Lower-bound attainment on the closed disk: for $0 < R < p$ and $x^2 + y^2 \le R^2$,
$d(x, y) = \frac{(p - R)^{3/2}}{\sqrt{p}}$ holds if and only if $x = x_\star$ and
$y = \pm y_\star$. -/
theorem diskImprovement_eq_lower_iff {p R x y : ℝ} (hR : 0 < R) (hpR : R < p)
    (hdisk : x ^ 2 + y ^ 2 ≤ R ^ 2) :
    diskImprovement p R x y = (p - R) ^ (3 / 2 : ℝ) / Real.sqrt p ↔
      x = diskMinX p R ∧ (y = diskMinY p R ∨ y = -diskMinY p R) := by
  obtain ⟨_, hxR⟩ := abs_x_le_of_disk hR.le hdisk
  have hsub : 0 < p - R := sub_pos.mpr hpR
  have hp : 0 < p := hR.trans hpR
  have hpx : 0 < p - x := by linarith
  have hRx : 0 ≤ R - x := sub_nonneg.mpr hxR
  rw [rpow_three_halves_div_sqrt_eq hR.le hpR]
  set L : ℝ := (p - R) * Real.sqrt ((p - R) / p)
  set A := Real.sqrt ((p - x) ^ 2 + y ^ 2)
  set B := Real.sqrt ((R - x) ^ 2 + y ^ 2)
  set A₀ := Real.sqrt (p ^ 2 - 2 * p * x + R ^ 2)
  set B₀ := Real.sqrt (2 * R * (R - x))
  have hy_le : y ^ 2 ≤ R ^ 2 - x ^ 2 := by linarith
  have hA_le : A ≤ A₀ := Real.sqrt_le_sqrt (by linarith)
  have hB_le : B ≤ B₀ := Real.sqrt_le_sqrt (by linarith)
  have hA₀_sq_nn : 0 ≤ p ^ 2 - 2 * p * x + R ^ 2 := by
    have : (p - x) ^ 2 + (R ^ 2 - x ^ 2) = p ^ 2 - 2 * p * x + R ^ 2 := by ring
    linarith [sq_nonneg (p - x), hy_le, sq_nonneg y]
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hAB_pos : 0 < A + B := by linarith [Real.sqrt_nonneg ((R - x) ^ 2 + y ^ 2)]
  have hrat := diskImprovement_mul_sum_sqrt p R x y
  have hbdry_id : (A₀ - B₀) * (A₀ + B₀) = (p - R) * (p + R - 2 * x) := by
    calc (A₀ - B₀) * (A₀ + B₀) = A₀ ^ 2 - B₀ ^ 2 := by ring
      _ = (p ^ 2 - 2 * p * x + R ^ 2) - 2 * R * (R - x) := by
            rw [Real.sq_sqrt hA₀_sq_nn, Real.sq_sqrt (by positivity)]
      _ = (p - R) * (p + R - 2 * x) := by ring
  have hsq_diff := boundary_algebra_sq hR.le hpR hxR
  have hL_pos : 0 < L := mul_pos hsub (Real.sqrt_pos.mpr (div_pos hsub hp))
  constructor
  · intro heq
    have hp_le : p * (L + B₀) ^ 2 ≤ p * A₀ ^ 2 := by
      rw [Real.sq_sqrt hA₀_sq_nn]
      have hnn : 0 ≤ (p - R) * (Real.sqrt (2 * p * (R - x)) - Real.sqrt (R * (p - R))) ^ 2 := by
        positivity
      linarith
    have hLB_le_A₀ : L + B₀ ≤ A₀ :=
      le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) (le_of_mul_le_mul_left hp_le hp)
    have hL_le_bdry : L ≤ A₀ - B₀ := by linarith
    have hA₀_sub_pos : 0 < A₀ - B₀ := hL_pos.trans_le hL_le_bdry
    have hbdry_le : (A₀ - B₀) * (A + B) ≤ (A₀ - B₀) * (A₀ + B₀) :=
      mul_le_mul_of_nonneg_left (add_le_add hA_le hB_le) hA₀_sub_pos.le
    rw [hbdry_id, ← hrat, heq] at hbdry_le
    have hL_ge : A₀ - B₀ ≤ L := le_of_mul_le_mul_right hbdry_le hAB_pos
    have hbdry_eq : A₀ - B₀ = L := le_antisymm hL_ge hL_le_bdry
    have hsum_eq : A + B = A₀ + B₀ := by
      apply mul_left_cancel₀ hL_pos.ne'
      calc L * (A + B) = diskImprovement p R x y * (A + B) := by rw [heq]
        _ = (A₀ - B₀) * (A₀ + B₀) := by rw [hrat, hbdry_id]
        _ = L * (A₀ + B₀) := by rw [hbdry_eq]
    have hA_eq : A = A₀ := by linarith
    have hA_sq := congrArg (· ^ 2) hA_eq
    dsimp only [A, A₀] at hA_sq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hA₀_sq_nn] at hA_sq
    have hy_circle : y ^ 2 = R ^ 2 - x ^ 2 := by linarith
    have hLB_eq : L + B₀ = A₀ := by linarith
    have hp_eq : p * (p ^ 2 - 2 * p * x + R ^ 2) - p * (L + B₀) ^ 2 = 0 := by
      rw [hLB_eq, Real.sq_sqrt hA₀_sq_nn, sub_self]
    rw [hsq_diff] at hp_eq
    have hUV_sq : (Real.sqrt (2 * p * (R - x)) - Real.sqrt (R * (p - R))) ^ 2 = 0 :=
      (mul_eq_zero.mp hp_eq).resolve_left hsub.ne'
    have hUV : Real.sqrt (2 * p * (R - x)) = Real.sqrt (R * (p - R)) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hUV_sq)
    have hUV2 := congrArg (· ^ 2) hUV
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hUV2
    have hx_val : x = diskMinX p R := by
      rw [diskMinX_def]
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hp.ne')
      have : 2 * p * (R * (p + R) / (2 * p)) = R * (p + R) := by
        field_simp [hp.ne']
      linarith
    subst hx_val
    refine ⟨rfl, ?_⟩
    have hy_sq_eq : y ^ 2 = diskMinY p R ^ 2 := by
      rw [diskMinY_def, Real.sq_sqrt (by linarith [sq_nonneg y]), hy_circle]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq_eq
  · rintro ⟨rfl, rfl | rfl⟩
    · obtain ⟨_, _, _, hcirc, _⟩ := diskMin_mem_circle hR hpR
      have hA_eq : A = A₀ := by
        dsimp only [A, A₀]
        congr 1
        linarith
      have hB_eq : B = B₀ := by
        dsimp only [B, B₀]
        congr 1
        linarith
      have hUV : Real.sqrt (2 * p * (R - diskMinX p R)) = Real.sqrt (R * (p - R)) := by
        congr 1
        rw [diskMinX_def]
        field_simp [hp.ne']
        ring
      rw [hUV, sub_self, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hsq_diff
      have hA₀_sq : A₀ ^ 2 = (L + B₀) ^ 2 := by
        rw [Real.sq_sqrt hA₀_sq_nn]
        exact mul_left_cancel₀ hp.ne' hsq_diff
      have hA₀_val : A₀ = L + B₀ := by
        have habs := sq_eq_sq_iff_eq_or_eq_neg.mp hA₀_sq
        rcases habs with h | h
        · exact h
        · exfalso
          have : 0 ≤ A₀ := Real.sqrt_nonneg _
          have : 0 ≤ B₀ := Real.sqrt_nonneg _
          linarith
      change A - B = L
      rw [hA_eq, hB_eq, hA₀_val]
      ring
    · obtain ⟨_, _, _, _, hcirc⟩ := diskMin_mem_circle hR hpR
      have hA_eq : A = A₀ := by
        dsimp only [A, A₀]
        congr 1
        linarith
      have hB_eq : B = B₀ := by
        dsimp only [B, B₀]
        congr 1
        linarith
      have hUV : Real.sqrt (2 * p * (R - diskMinX p R)) = Real.sqrt (R * (p - R)) := by
        congr 1
        rw [diskMinX_def]
        field_simp [hp.ne']
        ring
      rw [hUV, sub_self, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hsq_diff
      have hA₀_sq : A₀ ^ 2 = (L + B₀) ^ 2 := by
        rw [Real.sq_sqrt hA₀_sq_nn]
        exact mul_left_cancel₀ hp.ne' hsq_diff
      have hA₀_val : A₀ = L + B₀ := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hA₀_sq with h | h
        · exact h
        · exfalso
          have : 0 ≤ A₀ := Real.sqrt_nonneg _
          have : 0 ≤ B₀ := Real.sqrt_nonneg _
          linarith
      change A - B = L
      rw [hA_eq, hB_eq, hA₀_val]
      ring

/-- Strict separation between the global minimum and global maximum of `diskImprovement p R` on the
closed disk when $0 < R < p$:
$d(x_\star, y_\star) = \frac{(p - R)^{3/2}}{\sqrt{p}} < p - R = d(0, 0)$. -/
theorem diskImprovement_min_lt_max {p R : ℝ} (hR : 0 < R) (hpR : R < p) :
    diskImprovement p R (diskMinX p R) (diskMinY p R) < diskImprovement p R 0 0 := by
  have hmin : diskImprovement p R (diskMinX p R) (diskMinY p R) =
      (p - R) ^ (3 / 2 : ℝ) / Real.sqrt p :=
    (diskImprovement_eq_lower_iff hR hpR
      (diskMin_mem_circle hR hpR).2.2.2.1.le).mpr ⟨rfl, Or.inl rfl⟩
  have hmax : diskImprovement p R 0 0 = p - R :=
    (diskImprovement_eq_upper_iff hR.le hpR (by simp [sq_nonneg R])).mpr rfl
  rw [hmin, hmax]
  exact lower_lt_upper_rpow hR hpR

/-- Global extrema of `diskImprovement p R` on the closed disk: for $0 \le R < p$,
`diskImprovement p R` attains both a global minimum (at `(diskMinX p R, diskMinY p R)`) and a
global maximum (at `(0, 0)`) on $\{q \in \mathbb{R}^2 : q_1^2 + q_2^2 \le R^2\}$. -/
theorem exists_isMinOn_and_isMaxOn_diskImprovement {p R : ℝ} (hR : 0 ≤ R) (hpR : R < p) :
    (∃ qMin ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2},
      IsMinOn (fun q : ℝ × ℝ ↦ diskImprovement p R q.1 q.2)
        {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} qMin) ∧
    (∃ qMax ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2},
      IsMaxOn (fun q : ℝ × ℝ ↦ diskImprovement p R q.1 q.2)
        {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2} qMax) := by
  refine ⟨⟨(diskMinX p R, diskMinY p R), ?_, ?_⟩, ⟨(0, 0), ?_, ?_⟩⟩
  · rcases eq_or_lt_of_le hR with rfl | hR_pos
    · simp [diskMinX_def, diskMinY_def]
    · exact (diskMin_mem_circle hR_pos hpR).2.2.2.1.le
  · intro q hq
    rcases eq_or_lt_of_le hR with rfl | hR_pos
    · have h0 : q = (0, 0) := by
        ext <;> dsimp at hq ⊢ <;> nlinarith [sq_nonneg q.1, sq_nonneg q.2]
      subst h0
      simp [diskMinX_def, diskMinY_def]
    · have hmin_val : diskImprovement p R (diskMinX p R) (diskMinY p R) =
          (p - R) ^ (3 / 2 : ℝ) / Real.sqrt p :=
        (diskImprovement_eq_lower_iff hR_pos hpR
          (diskMin_mem_circle hR_pos hpR).2.2.2.1.le).mpr ⟨rfl, Or.inl rfl⟩
      change diskImprovement p R (diskMinX p R) (diskMinY p R) ≤ diskImprovement p R q.1 q.2
      rw [hmin_val]
      exact (diskImprovement_bounds hR_pos.le hpR hq).1
  · simp [sq_nonneg R]
  · intro q hq
    have hmax_val : diskImprovement p R 0 0 = p - R :=
      (diskImprovement_eq_upper_iff hR hpR (by simp [sq_nonneg R])).mpr rfl
    change diskImprovement p R q.1 q.2 ≤ diskImprovement p R 0 0
    rw [hmax_val]
    exact (diskImprovement_bounds hR hpR hq).2

end DiskLemma

/-! ### 2. Single-Anchor Ball Projection Guarantee -/

section SingleBallProjection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma subsingleton_metricProjSet_of_convex_inner {K : Set F} (hK : Convex ℝ K) (g : F) :
    (metricProjSet K g).Subsingleton := by
  rintro y₁ hy₁ y₂ hy₂
  have hne : K.Nonempty := ⟨y₁, hy₁.1⟩
  have hmin₁ : ‖g - y₁‖ = ⨅ w : K, ‖g - w‖ := by
    rw [← dist_eq_norm, hy₁.2, Metric.infDist_eq_iInf]
    simp [dist_eq_norm]
  have hmin₂ : ‖g - y₂‖ = ⨅ w : K, ‖g - w‖ := by
    rw [← dist_eq_norm, hy₂.2, Metric.infDist_eq_iInf]
    simp [dist_eq_norm]
  have hi₁ : ⟪g - y₁, y₂ - y₁⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK hy₁.1).mp hmin₁ y₂ hy₂.1
  have hi₂ : ⟪g - y₂, y₁ - y₂⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK hy₂.1).mp hmin₂ y₁ hy₁.1
  have hsum : ‖y₂ - y₁‖ ^ 2 ≤ 0 := by
    calc ‖y₂ - y₁‖ ^ 2 = ⟪y₂ - y₁, y₂ - y₁⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪g - y₁, y₂ - y₁⟫_ℝ + ⟪g - y₂, y₁ - y₂⟫_ℝ := by
            have h1 : y₂ - y₁ = (g - y₁) - (g - y₂) := by abel
            have h2 : y₁ - y₂ = -(y₂ - y₁) := by abel
            rw [h2, inner_neg_right]
            nth_rw 1 [h1]
            rw [inner_sub_left]
            ring
      _ ≤ 0 := add_nonpos hi₁ hi₂
  have h0 : ‖y₂ - y₁‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (y₂ - y₁)]) (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- Closed-form radial metric projection onto the single-anchor feasible ball
`anchorFeasibleSet a δ`: equal to `g` when `‖g - a‖ ≤ δ` and `a + (δ / ‖g - a‖) • (g - a)`
otherwise. -/
def anchorBallProj (a : F) (δ : ℝ) (g : F) : F :=
  if ‖g - a‖ ≤ δ then g else a + (δ / ‖g - a‖) • (g - a)

/-- Definitional expansion of `Papers.arxiv_2603_09937.anchorBallProj`. -/
theorem anchorBallProj_def (a : F) (δ : ℝ) (g : F) :
    anchorBallProj a δ g = if ‖g - a‖ ≤ δ then g else a + (δ / ‖g - a‖) • (g - a) := by rfl

@[simp, grind =]
theorem anchorBallProj_of_mem {a g : F} {δ : ℝ} (hg : g ∈ anchorFeasibleSet a δ) :
    anchorBallProj a δ g = g := by
  rw [mem_anchorFeasibleSet_iff] at hg
  rw [anchorBallProj_def, ite_eq_left_iff.mpr fun h ↦ absurd hg h]

/-- Exterior formula for `anchorBallProj`: when `g ∉ anchorFeasibleSet a δ`,
`anchorBallProj a δ g = a + (δ / ‖g - a‖) • (g - a)`. -/
theorem anchorBallProj_of_notMem {a g : F} {δ : ℝ} (hg : g ∉ anchorFeasibleSet a δ) :
    anchorBallProj a δ g = a + (δ / ‖g - a‖) • (g - a) := by
  rw [mem_anchorFeasibleSet_iff] at hg
  rw [anchorBallProj_def, ite_eq_right_iff.mpr fun h ↦ absurd h hg]

/-- For `0 ≤ δ`, `anchorBallProj a δ g` is a best approximation to `g` in
`anchorFeasibleSet a δ`. -/
theorem anchorBallProj_mem_metricProjSet (a : F) {δ : ℝ} (hδ : 0 ≤ δ) (g : F) :
    anchorBallProj a δ g ∈ metricProjSet (anchorFeasibleSet a δ) g := by
  by_cases hg : g ∈ anchorFeasibleSet a δ
  · rw [anchorBallProj_of_mem hg]
    exact self_mem_metricProjSet hg
  · rw [anchorBallProj_of_notMem hg]
    have hgt : δ < ‖g - a‖ := not_le.mp (mem_anchorFeasibleSet_iff.not.mp hg)
    have hp_pos : 0 < ‖g - a‖ := hδ.trans_lt hgt
    refine (mem_metricProjSet_iff_forall_norm_sub_le ⟨a, self_mem_anchorFeasibleSet a hδ⟩).mpr
      ⟨?_, fun z hz ↦ ?_⟩
    · rw [mem_anchorFeasibleSet_iff, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hδ hp_pos.le), div_mul_cancel₀ _ hp_pos.ne']
    · have hsub : g - (a + (δ / ‖g - a‖) • (g - a)) = (1 - δ / ‖g - a‖) • (g - a) := by
        rw [sub_smul, one_smul]
        abel
      have h1 : 0 ≤ 1 - δ / ‖g - a‖ := sub_nonneg.mpr ((div_le_one hp_pos).mpr hgt.le)
      rw [hsub, norm_smul, Real.norm_of_nonneg h1]
      have hnorm : (1 - δ / ‖g - a‖) * ‖g - a‖ = ‖g - a‖ - δ := by
        field_simp [hp_pos.ne']
      rw [hnorm]
      have htri : ‖g - a‖ ≤ ‖g - z‖ + ‖z - a‖ := by
        simpa only [← dist_eq_norm] using dist_triangle g z a
      have hz' : ‖z - a‖ ≤ δ := mem_anchorFeasibleSet_iff.mp hz
      linarith

/-- Every single-anchor feasible ball `anchorFeasibleSet a δ` ($\delta \ge 0$) in a real inner
product space is a Chebyshev set (admits a unique metric projection for every `g : F`, without
requiring completeness or finite dimensionality). -/
theorem isChebyshev_anchorFeasibleSet (a : F) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsChebyshev (anchorFeasibleSet a δ) :=
  isChebyshev_iff_isProximinal_and_subsingleton.mpr
    ⟨fun g ↦ ⟨anchorBallProj a δ g, anchorBallProj_mem_metricProjSet a hδ g⟩,
      subsingleton_metricProjSet_of_convex_inner (convex_anchorFeasibleSet a δ)⟩

/-- The Chebyshev metric projection onto `anchorFeasibleSet a δ` coincides with the closed-form
radial projection `anchorBallProj a δ`. -/
@[simp]
theorem chebyshevProj_anchorFeasibleSet_eq (a : F) {δ : ℝ} (hδ : 0 ≤ δ) (g : F) :
    chebyshevProj (isChebyshev_anchorFeasibleSet a hδ) g = anchorBallProj a δ g :=
  ((chebyshevProj_eq_iff (isChebyshev_anchorFeasibleSet a hδ)).mpr
    (anchorBallProj_mem_metricProjSet a hδ g))

/-- Exterior strict improvement and quantitative bounds for single-ball metric projection: if
`f ∈ anchorFeasibleSet a δ` ($\delta \ge 0$), `g ∉ anchorFeasibleSet a δ`, and
`h ∈ metricProjSet (anchorFeasibleSet a δ) g`, then setting `Δ := ‖g - h‖`:
1. `Δ = ‖g - a‖ - δ` and `0 < Δ`;
2. `‖f - h‖ < ‖f - g‖`;
3. `Δ * √(Δ / (δ + Δ)) ≤ ‖f - g‖ - ‖f - h‖ ≤ Δ`. -/
theorem anchorFeasibleSet_projection_improvement {a f g h : F} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : f ∈ anchorFeasibleSet a δ) (hg : g ∉ anchorFeasibleSet a δ)
    (hh : h ∈ metricProjSet (anchorFeasibleSet a δ) g) :
    ‖g - h‖ = ‖g - a‖ - δ ∧
      ‖f - h‖ < ‖f - g‖ ∧
      ‖g - h‖ * Real.sqrt (‖g - h‖ / (δ + ‖g - h‖)) ≤ ‖f - g‖ - ‖f - h‖ ∧
      ‖f - g‖ - ‖f - h‖ ≤ ‖g - h‖ := by
  have hh_eq : h = anchorBallProj a δ g :=
    subsingleton_metricProjSet_of_convex_inner (convex_anchorFeasibleSet a δ) g
      hh (anchorBallProj_mem_metricProjSet a hδ g)
  subst hh_eq
  rw [anchorBallProj_of_notMem hg]
  have hgt : δ < ‖g - a‖ := not_le.mp (mem_anchorFeasibleSet_iff.not.mp hg)
  have hp_pos : 0 < ‖g - a‖ := hδ.trans_lt hgt
  set h₀ : F := a + (δ / ‖g - a‖) • (g - a)
  have hΔ : ‖g - h₀‖ = ‖g - a‖ - δ := by
    have hsub : g - h₀ = (1 - δ / ‖g - a‖) • (g - a) := by
      dsimp [h₀]
      rw [sub_smul, one_smul]
      abel
    have h1 : 0 ≤ 1 - δ / ‖g - a‖ := sub_nonneg.mpr ((div_le_one hp_pos).mpr hgt.le)
    rw [hsub, norm_smul, Real.norm_of_nonneg h1]
    field_simp [hp_pos.ne']
  let e₁ : F := ‖g - a‖⁻¹ • (g - a)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp_pos.ne']
  have hga : g - a = ‖g - a‖ • e₁ := by
    dsimp [e₁]
    rw [smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
  have hha : h₀ - a = δ • e₁ := by
    dsimp [h₀, e₁]
    rw [add_sub_cancel_left, smul_smul, div_eq_mul_inv]
  let x : ℝ := ⟪f - a, e₁⟫_ℝ
  let v : F := (f - a) - x • e₁
  have horth : ⟪e₁, v⟫_ℝ = 0 := by
    dsimp [v, x]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm, one_pow,
      mul_one, real_inner_comm, sub_self]
  have hfa_decomp : f - a = x • e₁ + v := by simp [v]
  have hpyth (t : ℝ) : ‖t • e₁ + v‖ ^ 2 = t ^ 2 + ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₁_norm, one_pow,
      mul_one, inner_smul_left, horth, mul_zero, mul_zero, add_zero]
  have hdisk : x ^ 2 + ‖v‖ ^ 2 ≤ δ ^ 2 := by
    rw [← hpyth x, ← hfa_decomp]
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_anchorFeasibleSet_iff.mp hf) 2
  have hfg_eq : ‖f - g‖ = Real.sqrt ((‖g - a‖ - x) ^ 2 + ‖v‖ ^ 2) := by
    have hid : f - g = (x - ‖g - a‖) • e₁ + v := by
      calc f - g = (f - a) - (g - a) := by abel
        _ = (x • e₁ + v) - ‖g - a‖ • e₁ := congrArg₂ (· - ·) hfa_decomp hga
        _ = (x - ‖g - a‖) • e₁ + v := by rw [sub_smul]; abel
    rw [← Real.sqrt_sq (norm_nonneg (f - g)), hid, hpyth (x - ‖g - a‖)]
    congr 1
    ring
  have hfh_eq : ‖f - h₀‖ = Real.sqrt ((δ - x) ^ 2 + ‖v‖ ^ 2) := by
    have hid : f - h₀ = (x - δ) • e₁ + v := by
      calc f - h₀ = (f - a) - (h₀ - a) := by abel
        _ = (x • e₁ + v) - δ • e₁ := congrArg₂ (· - ·) hfa_decomp hha
        _ = (x - δ) • e₁ + v := by rw [sub_smul]; abel
    rw [← Real.sqrt_sq (norm_nonneg _), hid, hpyth (x - δ)]
    congr 1
    ring
  obtain ⟨hlo, hhi⟩ := diskImprovement_bounds hδ hgt hdisk
  rw [rpow_three_halves_div_sqrt_eq hδ hgt, diskImprovement_def, ← hfg_eq, ← hfh_eq] at hlo
  rw [diskImprovement_def, ← hfg_eq, ← hfh_eq] at hhi
  have hΔ_pos : 0 < ‖g - h₀‖ := by linarith
  have hsum_Δ : δ + ‖g - h₀‖ = ‖g - a‖ := by linarith
  have hlo' : ‖g - h₀‖ * Real.sqrt (‖g - h₀‖ / (δ + ‖g - h₀‖)) ≤ ‖f - g‖ - ‖f - h₀‖ := by
    rw [hsum_Δ, hΔ]
    exact hlo
  have hhi' : ‖f - g‖ - ‖f - h₀‖ ≤ ‖g - h₀‖ := by linarith
  have hpos_lo : 0 < ‖g - h₀‖ * Real.sqrt (‖g - h₀‖ / (δ + ‖g - h₀‖)) :=
    mul_pos hΔ_pos (Real.sqrt_pos.mpr (div_pos hΔ_pos (by linarith)))
  exact ⟨hΔ, by linarith, hlo', hhi'⟩

/-- Non-worsening guarantee for single-ball metric projection: if `f ∈ anchorFeasibleSet a δ`
($\delta \ge 0$) and `h ∈ metricProjSet (anchorFeasibleSet a δ) g`, then `‖f - h‖ ≤ ‖f - g‖`. -/
theorem norm_sub_le_of_mem_metricProjSet_anchorFeasibleSet {a f g h : F} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : f ∈ anchorFeasibleSet a δ) (hh : h ∈ metricProjSet (anchorFeasibleSet a δ) g) :
    ‖f - h‖ ≤ ‖f - g‖ := by
  by_cases hg : g ∈ anchorFeasibleSet a δ
  · have hh_eq : h = g :=
      subsingleton_metricProjSet_of_convex_inner (convex_anchorFeasibleSet a δ) g
        hh (self_mem_metricProjSet hg)
    rw [hh_eq]
  · exact (anchorFeasibleSet_projection_improvement hδ hf hg hh).2.1.le

/-- Complete single-anchor feasible ball projection guarantee for
`h = chebyshevProj (isChebyshev_anchorFeasibleSet a hδ) g`. -/
theorem chebyshevProj_anchorFeasibleSet_guarantee {a f : F} {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : f ∈ anchorFeasibleSet a δ) (g : F) :
    let h := chebyshevProj (isChebyshev_anchorFeasibleSet a hδ) g
    ‖f - h‖ ≤ ‖f - g‖ ∧
      (g ∉ anchorFeasibleSet a δ →
        ‖f - h‖ < ‖f - g‖ ∧
        ‖g - h‖ * Real.sqrt (‖g - h‖ / (δ + ‖g - h‖)) ≤ ‖f - g‖ - ‖f - h‖ ∧
        ‖f - g‖ - ‖f - h‖ ≤ ‖g - h‖) := by
  dsimp only
  set h := chebyshevProj (isChebyshev_anchorFeasibleSet a hδ) g
  have hh : h ∈ metricProjSet (anchorFeasibleSet a δ) g :=
    chebyshevProj_mem_metricProjSet (isChebyshev_anchorFeasibleSet a hδ) g
  refine ⟨norm_sub_le_of_mem_metricProjSet_anchorFeasibleSet hδ hf hh, fun hg ↦ ?_⟩
  obtain ⟨_, hlt, hlo, hhi⟩ := anchorFeasibleSet_projection_improvement hδ hf hg hh
  exact ⟨hlt, hlo, hhi⟩

end SingleBallProjection

/-! ### 3. Projection onto Multi-Anchor Convex Feasible Sets -/

section ConvexFeasibleProjection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Variational Pythagorean inequality for metric projections onto any convex set `K` in a real
inner product space: if `f ∈ K` and `h ∈ metricProjSet K g`, then
`‖f - h‖ ^ 2 + ‖h - g‖ ^ 2 ≤ ‖f - g‖ ^ 2`. -/
theorem norm_sub_sq_add_le_of_mem_metricProjSet_convex {K : Set F} (hK : Convex ℝ K)
    {f g h : F} (hf : f ∈ K) (hh : h ∈ metricProjSet K g) :
    ‖f - h‖ ^ 2 + ‖h - g‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by
  have hne : K.Nonempty := ⟨f, hf⟩
  have hmin : ‖g - h‖ = ⨅ w : K, ‖g - w‖ := by
    rw [← dist_eq_norm, hh.2, Metric.infDist_eq_iInf]
    simp [dist_eq_norm]
  have hvar : ⟪g - h, f - h⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hK hh.1).mp hmin f hf
  have hvar' : 0 ≤ ⟪f - h, h - g⟫_ℝ := by
    have : h - g = -(g - h) := by abel
    rw [this, inner_neg_right, real_inner_comm]
    linarith
  have hsplit : f - g = (f - h) + (h - g) := by abel
  rw [hsplit, norm_add_sq_real]
  linarith

/-- Existence and uniqueness of multi-anchor convex projection: in a complete real inner product
(Hilbert) space, every nonempty multi-anchor minimal feasible set `minimalFeasibleSet a δ` is a
Chebyshev set. -/
theorem isChebyshev_minimalFeasibleSet [CompleteSpace F] {ι : Type*} {a : ι → F} {δ : ι → ℝ}
    (hne : (minimalFeasibleSet a δ).Nonempty) :
    IsChebyshev (minimalFeasibleSet a δ) := by
  refine isChebyshev_iff_isProximinal_and_subsingleton.mpr
    ⟨fun g ↦ ?_, subsingleton_metricProjSet_of_convex_inner (convex_minimalFeasibleSet a δ)⟩
  obtain ⟨h, hhS, hhmin⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (isClosed_minimalFeasibleSet a δ).isComplete (convex_minimalFeasibleSet a δ) g
  refine ⟨h, hhS, ?_⟩
  rw [dist_eq_norm, hhmin, Metric.infDist_eq_iInf]
  simp [dist_eq_norm]

/-- Multi-anchor convex feasible projection guarantee (`metricProjSet` form): if
`f ∈ minimalFeasibleSet a δ` and `h ∈ metricProjSet (minimalFeasibleSet a δ) g`, then
`‖f - h‖ ^ 2 + ‖h - g‖ ^ 2 ≤ ‖f - g‖ ^ 2`, `‖f - h‖ ≤ ‖f - g‖`, and if
`g ∉ minimalFeasibleSet a δ` then `‖f - h‖ < ‖f - g‖`. -/
theorem minimalFeasibleSet_projection_guarantee {ι : Type*} {a : ι → F} {δ : ι → ℝ}
    {f g h : F} (hf : f ∈ minimalFeasibleSet a δ)
    (hh : h ∈ metricProjSet (minimalFeasibleSet a δ) g) :
    ‖f - h‖ ^ 2 + ‖h - g‖ ^ 2 ≤ ‖f - g‖ ^ 2 ∧
      ‖f - h‖ ≤ ‖f - g‖ ∧
      (g ∉ minimalFeasibleSet a δ → ‖f - h‖ < ‖f - g‖) := by
  have hpyth := norm_sub_sq_add_le_of_mem_metricProjSet_convex
    (convex_minimalFeasibleSet a δ) hf hh
  have hle : ‖f - h‖ ≤ ‖f - g‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by linarith [sq_nonneg ‖h - g‖])
  refine ⟨hpyth, hle, fun hg ↦ ?_⟩
  have hne : h ≠ g := fun h_eq ↦ hg (h_eq ▸ hh.1)
  have hpos : 0 < ‖h - g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-- Multi-anchor convex feasible projection guarantee (`chebyshevProj` form): in a Hilbert space,
projecting `g` onto `minimalFeasibleSet a δ` via `chebyshevProj` never increases the extrapolation
error `‖f - ·‖`, and strictly reduces it whenever `g ∉ minimalFeasibleSet a δ`. -/
theorem chebyshevProj_minimalFeasibleSet_guarantee [CompleteSpace F] {ι : Type*}
    {a : ι → F} {δ : ι → ℝ} {f : F} (hf : f ∈ minimalFeasibleSet a δ) (g : F) :
    let h := chebyshevProj (isChebyshev_minimalFeasibleSet ⟨f, hf⟩) g
    ‖f - h‖ ^ 2 + ‖h - g‖ ^ 2 ≤ ‖f - g‖ ^ 2 ∧
      ‖f - h‖ ≤ ‖f - g‖ ∧
      (g ∉ minimalFeasibleSet a δ → ‖f - h‖ < ‖f - g‖) :=
  minimalFeasibleSet_projection_guarantee hf
    (chebyshevProj_mem_metricProjSet (isChebyshev_minimalFeasibleSet ⟨f, hf⟩) g)

end ConvexFeasibleProjection

end Papers.arxiv_2603_09937
