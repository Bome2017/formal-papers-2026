module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Non-Archimedean
   Massera-Schaffer-Maligranda-Pecaric-Rajic Inequality", arXiv:2606.01740,
   https://arxiv.org/abs/2606.01740v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.AngularDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Normalize

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Archimedean Clarkson Angle Inequalities in Normed Linear Spaces

This module formalizes Section 1 (Introduction) of K. Mahesh Krishna, *Non-Archimedean
Massera-Schaffer-Maligranda-Pecaric-Rajic Inequality* (`arXiv:2606.01740`), in Lean with
standard axioms. For a normed linear space $\mathcal{X}$ over $\mathbb{R}$ (automatically
encompassing real and complex normed spaces via restriction of scalars), we define the classical
Clarkson angle $\alpha[x, y] = \|x / \|x\| - y / \|y\|\|$ (J. A. Clarkson, *Trans. Amer. Math.
Soc.* 40 (1936), 396–414), establish its algebraic and pseudometric properties together with its
bridges to `NormedSpace.normalize` and `NormedSpace.pAngularDist 0`, and prove the classical
hierarchy of upper bounds recalled in Section 1:

1. **Massera–Schäffer–Maligranda inequality**: for nonzero $x, y \in \mathcal{X}$,
   $$\alpha[x, y] \le \frac{\|x - y\| + |\|x\| - \|y\||}{\max\{\|x\|, \|y\|\}}
     \le \frac{2\|x - y\|}{\max\{\|x\|, \|y\|\}}$$
   (J. L. Massera and J. J. Schäffer, *Ann. of Math. (2)* 67 (1958), 517–573; L. Maligranda,
   *Amer. Math. Monthly* 113 (2006), 256–260; P. R. Mercer, *Internat. J. Math. Ed. Sci. Tech.*
   38 (2007), 839–843).
2. **Dunkl–Williams inequality and comparison**: for nonzero $x, y \in \mathcal{X}$,
   $$\frac{2\|x - y\|}{\max\{\|x\|, \|y\|\}} \le \frac{4\|x - y\|}{\|x\| + \|y\|}, \qquad
     \alpha[x, y] \le \frac{4\|x - y\|}{\|x\| + \|y\|}$$
   (C. F. Dunkl and K. S. Williams, *Amer. Math. Monthly* 71 (1964), 53–54).
3. **Massera–Schäffer–Maligranda–Pečarić–Rajić inequality**: for finitely many nonzero vectors
   $x_1, \dots, x_n \in \mathcal{X}$ ($n \ge 1$),
   $$\left\|\sum_{j=1}^{n} \frac{x_j}{\|x_j\|}\right\|
     \le \min_{1 \le k \le n} \frac{1}{\|x_k\|}
       \left(\left\|\sum_{j=1}^{n} x_j\right\| + \sum_{j=1}^{n} \big|\|x_j\| - \|x_k\|\big|\right)$$
   (J. Pečarić and R. Rajić, *Math. Inequal. Appl.* 10 (2007), 461–470), formalized over arbitrary
   nonempty `Finset`s, `Fin n` ($0 < n$), and `Finset.Icc 1 n` ($1 \le n$), together with the
   two-vector specialization $![x, -y]$ recovering Maligranda's bound.
4. **Domain-authentic witnesses**: collinear attainment vs. strict upper-bound gaps on
   `EuclideanSpace ℝ (Fin 2)`, strict separation across the entire four-term chain at the
   orthogonal $(3, 4, 5)$ pair $!_2[3, 0], !_2[0, 4]$ in `EuclideanSpace ℝ (Fin 2)`, and an
   infinite-dimensional three-vector instantiation on $\ell^2(\mathbb{N}, \mathbb{R})$.

## Main declarations

* `Papers.arxiv_2606_01740.clarksonAngle`: classical Clarkson angle
  $\alpha[x, y] = \|\|x\|^{-1} x - \|y\|^{-1} y\|$.
* `Papers.arxiv_2606_01740.clarksonAngle_eq_norm_normalize_sub`,
  `Papers.arxiv_2606_01740.clarksonAngle_eq_pAngularDist_zero`: bridges to
  `NormedSpace.normalize` and `NormedSpace.pAngularDist 0`.
* `Papers.arxiv_2606_01740.clarksonAngle_le_maligranda`,
  `Papers.arxiv_2606_01740.maligranda_bound_le_massera_schaffer`,
  `Papers.arxiv_2606_01740.clarksonAngle_le_massera_schaffer`,
  `Papers.arxiv_2606_01740.massera_schaffer_maligranda`: Massera–Schäffer and
  Massera–Schäffer–Maligranda inequalities.
* `Papers.arxiv_2606_01740.massera_schaffer_le_dunkl_williams`,
  `Papers.arxiv_2606_01740.clarksonAngle_le_dunkl_williams`: Dunkl–Williams inequality and
  comparison with the Massera–Schäffer bound.
* `Papers.arxiv_2606_01740.pecaric_rajic_bound_of_mem`,
  `Papers.arxiv_2606_01740.norm_sum_inv_norm_smul_le_pecaric_rajic_finset`,
  `Papers.arxiv_2606_01740.massera_schaffer_maligranda_pecaric_rajic`,
  `Papers.arxiv_2606_01740.massera_schaffer_maligranda_pecaric_rajic_Icc`,
  `Papers.arxiv_2606_01740.clarksonAngle_le_maligranda_of_two`: Pečarić–Rajić multi-vector
  inequality and two-vector specialization.
* `Papers.arxiv_2606_01740.exists_collinear_attainment_strict_bounds_euclidean_fin_two`,
  `Papers.arxiv_2606_01740.exists_strict_chain_euclidean_fin_two`,
  `Papers.arxiv_2606_01740.not_finiteDimensional_lp_real_two`,
  `Papers.arxiv_2606_01740.exists_pecaric_rajic_three_witness_lp_real_two`: finite- and
  infinite-dimensional non-vacuity and strictness witnesses.

## Source correspondence

Exposition in `MASSERA-SCHAFFER-MALIGRANDA.tex`, Section 1
(lines 91–126):
- Lines 94–97 (Clarkson angle $\alpha[x, y]$): `clarksonAngle`, `clarksonAngle_def`,
  `clarksonAngle_eq_norm_normalize_sub`, `clarksonAngle_eq_pAngularDist_zero`,
  `clarksonAngle_self`, `clarksonAngle_comm`, `clarksonAngle_nonneg`, `clarksonAngle_triangle`,
  `clarksonAngle_neg_neg`, `clarksonAngle_smul_pos`, `clarksonAngle_le_two`.
- Lines 98–101, Inequality `\label{MS}` (Massera–Schäffer inequality):
  `clarksonAngle_le_massera_schaffer`.
- Lines 103–108, `\label{DWMT}` and `\label{MI}` (Massera–Schäffer–Maligranda inequality):
  `clarksonAngle_le_maligranda`, `maligranda_bound_le_massera_schaffer`,
  `massera_schaffer_maligranda`.
- Lines 109–117, Inequality `\label{DW}` and comparison (Dunkl–Williams inequality):
  `massera_schaffer_le_dunkl_williams`, `clarksonAngle_le_dunkl_williams`.
- Lines 119–124, `\label{DWMPRT}` (Massera–Schäffer–Maligranda–Pečarić–Rajić inequality):
  `pecaric_rajic_bound_of_mem`, `norm_sum_inv_norm_smul_le_pecaric_rajic_finset`,
  `massera_schaffer_maligranda_pecaric_rajic`, `massera_schaffer_maligranda_pecaric_rajic_Icc`,
  `clarksonAngle_le_maligranda_of_two`.

## Formalization Notes

None in Section 1 (note only the standard convention $\mathbb{N} = \{1, 2, \dots\}$ in the
nonempty finite minimum $\min_{1 \le k \le n}$ of `\label{DWMPRT}`, made explicit via `0 < n` on
`Fin n` and `1 ≤ n` on `Finset.Icc 1 n`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2606_01740

/-! ### 1. Classical Clarkson Angle and Basic Properties -/

section ClarksonAngleSeminormed

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The classical Clarkson angle $\alpha[x, y] = \|\|x\|^{-1} x - \|y\|^{-1} y\|$ between vectors
$x$ and $y$ in a real seminormed space (J. A. Clarkson, *Trans. Amer. Math. Soc.* 40 (1936),
396–414). -/
noncomputable def clarksonAngle (x y : X) : ℝ :=
  ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖

/-- Defining formula for `clarksonAngle`. -/
theorem clarksonAngle_def (x y : X) :
    clarksonAngle x y = ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ :=
  rfl

/-- `clarksonAngle x y` agrees with Maligranda's $p$-angular distance `NormedSpace.pAngularDist`
at exponent $p = 0$. -/
theorem clarksonAngle_eq_pAngularDist_zero (x y : X) :
    clarksonAngle x y = NormedSpace.pAngularDist 0 x y := by
  simp only [clarksonAngle_def, NormedSpace.pAngularDist_def, NormedSpace.radialPow_def,
    zero_sub, Real.rpow_neg_one]

/-- Reflexivity of the Clarkson angle: `clarksonAngle x x = 0`. -/
@[simp, grind =]
theorem clarksonAngle_self (x : X) : clarksonAngle x x = 0 := by
  simp only [clarksonAngle, sub_self, norm_zero]

/-- Symmetry of the Clarkson angle: `clarksonAngle x y = clarksonAngle y x`. -/
theorem clarksonAngle_comm (x y : X) : clarksonAngle x y = clarksonAngle y x :=
  norm_sub_rev _ _

/-- Nonnegativity of the Clarkson angle: `0 ≤ clarksonAngle x y`. -/
theorem clarksonAngle_nonneg (x y : X) : 0 ≤ clarksonAngle x y :=
  norm_nonneg _

/-- Triangle inequality for the Clarkson angle. -/
theorem clarksonAngle_triangle (x y z : X) :
    clarksonAngle x z ≤ clarksonAngle x y + clarksonAngle y z :=
  norm_sub_le_norm_sub_add_norm_sub (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) (‖z‖⁻¹ • z)

/-- Simultaneous negation invariance of the Clarkson angle. -/
@[simp, grind =]
theorem clarksonAngle_neg_neg (x y : X) :
    clarksonAngle (-x) (-y) = clarksonAngle x y := by
  simp only [clarksonAngle, norm_neg, smul_neg, neg_sub_neg]
  exact norm_sub_rev _ _

/-- Positive scalar invariance of the Clarkson angle: scaling each argument by a positive real
scalar leaves `clarksonAngle` unchanged. -/
theorem clarksonAngle_smul_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : X) :
    clarksonAngle (a • x) (b • y) = clarksonAngle x y := by
  have hscale : ∀ {c : ℝ}, 0 < c → ∀ v : X, ‖c • v‖⁻¹ • (c • v) = ‖v‖⁻¹ • v := by
    intro c hc v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
    congr 1
    field_simp [hc.ne']
  simp only [clarksonAngle, hscale ha x, hscale hb y]

/-- Universal upper bound `clarksonAngle x y ≤ 2`, since each radially normalized term has norm
at most $1$. -/
theorem clarksonAngle_le_two (x y : X) : clarksonAngle x y ≤ 2 := by
  have hunit_le : ∀ v : X, ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    intro v
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
    · rw [← hv0, inv_zero, zero_mul]
      exact zero_le_one
    · rw [inv_mul_cancel₀ hv_pos.ne']
  calc
    clarksonAngle x y = ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ := rfl
    _ ≤ ‖‖x‖⁻¹ • x‖ + ‖‖y‖⁻¹ • y‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (hunit_le x) (hunit_le y)
    _ = 2 := one_add_one_eq_two

end ClarksonAngleSeminormed

section ClarksonAngleNormalize

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a normed space, `clarksonAngle x y` is the norm of the difference of radial normalizations
`NormedSpace.normalize x - NormedSpace.normalize y`. -/
@[simp, grind =]
theorem clarksonAngle_eq_norm_normalize_sub (x y : X) :
    clarksonAngle x y = ‖NormedSpace.normalize x - NormedSpace.normalize y‖ :=
  rfl

end ClarksonAngleNormalize

/-! ### 2. Massera–Schäffer, Maligranda, and Dunkl–Williams Bounds -/

section NormedGroupComparisons

variable {X : Type*} [NormedAddCommGroup X]

/-- By the reverse triangle inequality $|\|x\| - \|y\|| \le \|x - y\|$, Maligranda's upper bound
is at most the Massera–Schäffer upper bound $2 \|x - y\| / \max\{\|x\|, \|y\|\}$. -/
theorem maligranda_bound_le_massera_schaffer {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    (‖x - y‖ + |‖x‖ - ‖y‖|) / max ‖x‖ ‖y‖ ≤ 2 * ‖x - y‖ / max ‖x‖ ‖y‖ := by
  have hsum_pos : 0 < ‖x‖ + ‖y‖ := add_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  have hmax_pos : 0 < max ‖x‖ ‖y‖ := by
    linarith [le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]
  have hnum : ‖x - y‖ + |‖x‖ - ‖y‖| ≤ 2 * ‖x - y‖ := by
    linarith [abs_norm_sub_norm_le x y]
  exact div_le_div_of_nonneg_right hnum hmax_pos.le

/-- Comparison between the Massera–Schäffer bound and the Dunkl–Williams bound: for nonzero
$x, y \in X$,
$$\frac{2\|x - y\|}{\max\{\|x\|, \|y\|\}} \le \frac{4\|x - y\|}{\|x\| + \|y\|}.$$ -/
theorem massera_schaffer_le_dunkl_williams {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    2 * ‖x - y‖ / max ‖x‖ ‖y‖ ≤ 4 * ‖x - y‖ / (‖x‖ + ‖y‖) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hmax_pos : 0 < max ‖x‖ ‖y‖ := lt_max_of_lt_left hx_pos
  have hsum_pos : 0 < ‖x‖ + ‖y‖ := add_pos hx_pos hy_pos
  have hsum_le : ‖x‖ + ‖y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    linarith [le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖]
  rw [div_le_div_iff₀ hmax_pos hsum_pos]
  nlinarith [norm_nonneg (x - y), hsum_le]

end NormedGroupComparisons

section TwoVectorBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Single-anchor Clarkson angle estimate with denominator `‖y‖`: for nonzero $y \in X$,
$\alpha[x, y] \le (\|x - y\| + |\|x\| - \|y\||) / \|y\|$ for every nonzero $x \in X$. -/
private lemma clarksonAngle_le_div_right {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    clarksonAngle x y ≤ (‖x - y‖ + |‖x‖ - ‖y‖|) / ‖y‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hdecomp : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y =
      ‖y‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • x := by
    module
  have hnorm_first : ‖‖y‖⁻¹ • (x - y)‖ = ‖x - y‖ / ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_eq_div]
  have hnorm_second : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • x‖ = |‖x‖ - ‖y‖| / ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, inv_sub_inv hx_pos.ne' hy_pos.ne', abs_div,
      abs_of_pos (mul_pos hx_pos hy_pos), abs_sub_comm ‖y‖ ‖x‖]
    field_simp [hx_pos.ne', hy_pos.ne']
  calc
    clarksonAngle x y = ‖‖y‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • x‖ := by
      rw [clarksonAngle_def, hdecomp]
    _ ≤ ‖‖y‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • x‖ := norm_add_le _ _
    _ = ‖x - y‖ / ‖y‖ + |‖x‖ - ‖y‖| / ‖y‖ := by rw [hnorm_first, hnorm_second]
    _ = (‖x - y‖ + |‖x‖ - ‖y‖|) / ‖y‖ := (add_div _ _ _).symm

/-- Maligranda's upper bound for the Clarkson angle between nonzero vectors in a normed space:
$$\alpha[x, y] \le \frac{\|x - y\| + |\|x\| - \|y\||}{\max\{\|x\|, \|y\|\}}$$
(L. Maligranda, *Amer. Math. Monthly* 113 (2006), 256–260). -/
theorem clarksonAngle_le_maligranda {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    clarksonAngle x y ≤ (‖x - y‖ + |‖x‖ - ‖y‖|) / max ‖x‖ ‖y‖ := by
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · rw [max_eq_right hxy]
    exact clarksonAngle_le_div_right hx hy
  · rw [clarksonAngle_comm, norm_sub_rev, abs_sub_comm, max_eq_left hyx]
    exact clarksonAngle_le_div_right hy hx

/-- The Massera–Schäffer inequality for nonzero vectors in a normed space:
$$\alpha[x, y] \le \frac{2\|x - y\|}{\max\{\|x\|, \|y\|\}}$$
(J. L. Massera and J. J. Schäffer, *Ann. of Math. (2)* 67 (1958), 517–573). -/
theorem clarksonAngle_le_massera_schaffer {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    clarksonAngle x y ≤ 2 * ‖x - y‖ / max ‖x‖ ‖y‖ :=
  (clarksonAngle_le_maligranda hx hy).trans (maligranda_bound_le_massera_schaffer hx hy)

/-- The Massera–Schäffer–Maligranda two-step inequality chain for nonzero vectors $x, y \in X$:
$$\alpha[x, y] \le \frac{\|x - y\| + |\|x\| - \|y\||}{\max\{\|x\|, \|y\|\}}
  \le \frac{2\|x - y\|}{\max\{\|x\|, \|y\|\}}$$
(L. Maligranda, *Amer. Math. Monthly* 113 (2006), 256–260; P. R. Mercer, *Internat. J. Math. Ed.
Sci. Tech.* 38 (2007), 839–843). -/
theorem massera_schaffer_maligranda {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    clarksonAngle x y ≤ (‖x - y‖ + |‖x‖ - ‖y‖|) / max ‖x‖ ‖y‖ ∧
      (‖x - y‖ + |‖x‖ - ‖y‖|) / max ‖x‖ ‖y‖ ≤ 2 * ‖x - y‖ / max ‖x‖ ‖y‖ :=
  ⟨clarksonAngle_le_maligranda hx hy, maligranda_bound_le_massera_schaffer hx hy⟩

/-- The Dunkl–Williams inequality for nonzero vectors in a normed space:
$$\alpha[x, y] \le \frac{4\|x - y\|}{\|x\| + \|y\|}$$
(C. F. Dunkl and K. S. Williams, *Amer. Math. Monthly* 71 (1964), 53–54). -/
theorem clarksonAngle_le_dunkl_williams {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    clarksonAngle x y ≤ 4 * ‖x - y‖ / (‖x‖ + ‖y‖) :=
  (clarksonAngle_le_massera_schaffer hx hy).trans (massera_schaffer_le_dunkl_williams hx hy)

end TwoVectorBounds

/-! ### 3. Massera–Schäffer–Maligranda–Pečarić–Rajić Multi-Vector Inequality -/

section PecaricRajic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Single-index Pečarić–Rajić estimate over a `Finset`: if every $x_j$ ($j \in s$) is nonzero,
then for each anchor index $k \in s$,
$$\left\|\sum_{j \in s} \frac{x_j}{\|x_j\|}\right\|
  \le \frac{1}{\|x_k\|}
    \left(\left\|\sum_{j \in s} x_j\right\| + \sum_{j \in s} \big|\|x_j\| - \|x_k\|\big|\right).$$
-/
theorem pecaric_rajic_bound_of_mem {ι : Type*} {s : Finset ι} {x : ι → X}
    (hx : ∀ j ∈ s, x j ≠ 0) {k : ι} (hk : k ∈ s) :
    ‖∑ j ∈ s, ‖x j‖⁻¹ • x j‖ ≤
      (1 / ‖x k‖) * (‖∑ j ∈ s, x j‖ + ∑ j ∈ s, |‖x j‖ - ‖x k‖|) := by
  have hxk_pos : 0 < ‖x k‖ := norm_pos_iff.mpr (hx k hk)
  have hpointwise : ∀ j ∈ s,
      ‖x j‖⁻¹ • x j = ‖x k‖⁻¹ • x j + (‖x j‖⁻¹ - ‖x k‖⁻¹) • x j := by
    intro j _
    module
  have hsum_decomp :
      (∑ j ∈ s, ‖x j‖⁻¹ • x j) =
        ‖x k‖⁻¹ • (∑ j ∈ s, x j) + ∑ j ∈ s, (‖x j‖⁻¹ - ‖x k‖⁻¹) • x j := by
    rw [Finset.sum_congr rfl hpointwise, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hterm_norm : ∀ j ∈ s,
      ‖(‖x j‖⁻¹ - ‖x k‖⁻¹) • x j‖ = (1 / ‖x k‖) * |‖x j‖ - ‖x k‖| := by
    intro j hj
    have hxj_pos : 0 < ‖x j‖ := norm_pos_iff.mpr (hx j hj)
    rw [norm_smul, Real.norm_eq_abs, inv_sub_inv hxj_pos.ne' hxk_pos.ne', abs_div,
      abs_of_pos (mul_pos hxj_pos hxk_pos), abs_sub_comm ‖x k‖ ‖x j‖]
    field_simp [hxj_pos.ne', hxk_pos.ne']
  calc
    ‖∑ j ∈ s, ‖x j‖⁻¹ • x j‖
      = ‖‖x k‖⁻¹ • (∑ j ∈ s, x j) + ∑ j ∈ s, (‖x j‖⁻¹ - ‖x k‖⁻¹) • x j‖ := by
          rw [hsum_decomp]
    _ ≤ ‖‖x k‖⁻¹ • (∑ j ∈ s, x j)‖ + ‖∑ j ∈ s, (‖x j‖⁻¹ - ‖x k‖⁻¹) • x j‖ :=
          norm_add_le _ _
    _ ≤ (1 / ‖x k‖) * ‖∑ j ∈ s, x j‖ + ∑ j ∈ s, ‖(‖x j‖⁻¹ - ‖x k‖⁻¹) • x j‖ := by
          gcongr
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxk_pos), one_div]
          · exact norm_sum_le s _
    _ = (1 / ‖x k‖) * ‖∑ j ∈ s, x j‖ + ∑ j ∈ s, (1 / ‖x k‖) * |‖x j‖ - ‖x k‖| := by
          rw [Finset.sum_congr rfl hterm_norm]
    _ = (1 / ‖x k‖) * (‖∑ j ∈ s, x j‖ + ∑ j ∈ s, |‖x j‖ - ‖x k‖|) := by
          rw [← Finset.mul_sum, mul_add]

/-- General `Finset` form of the Massera–Schäffer–Maligranda–Pečarić–Rajić inequality using
`Finset.inf'` over a nonempty finite index set $s$. -/
theorem norm_sum_inv_norm_smul_le_pecaric_rajic_finset {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {x : ι → X} (hx : ∀ j ∈ s, x j ≠ 0) :
    ‖∑ j ∈ s, ‖x j‖⁻¹ • x j‖ ≤
      s.inf' hs fun k ↦ (1 / ‖x k‖) * (‖∑ j ∈ s, x j‖ + ∑ j ∈ s, |‖x j‖ - ‖x k‖|) := by
  rw [Finset.le_inf'_iff]
  exact fun _ hk ↦ pecaric_rajic_bound_of_mem hx hk

/-- Massera–Schäffer–Maligranda–Pečarić–Rajić inequality on `Fin n` ($n > 0$): for nonzero
vectors $x_0, \dots, x_{n-1} \in X$,
$$\left\|\sum_{j=0}^{n-1} \frac{x_j}{\|x_j\|}\right\|
  \le \min_{0 \le k < n} \frac{1}{\|x_k\|}
    \left(\left\|\sum_{j=0}^{n-1} x_j\right\|
      + \sum_{j=0}^{n-1} \big|\|x_j\| - \|x_k\|\big|\right)$$
(J. Pečarić and R. Rajić, *Math. Inequal. Appl.* 10 (2007), 461–470). -/
theorem massera_schaffer_maligranda_pecaric_rajic {n : ℕ} (hn : 0 < n) (x : Fin n → X)
    (hx : ∀ j, x j ≠ 0) :
    ‖∑ j : Fin n, ‖x j‖⁻¹ • x j‖ ≤
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) fun k ↦
        (1 / ‖x k‖) * (‖∑ j : Fin n, x j‖ + ∑ j : Fin n, |‖x j‖ - ‖x k‖|) :=
  norm_sum_inv_norm_smul_le_pecaric_rajic_finset _ fun j _ ↦ hx j

/-- Massera–Schäffer–Maligranda–Pečarić–Rajić inequality indexed literally over
$1 \le j \le n$ (`Finset.Icc 1 n`, $1 \le n$): for nonzero vectors $x_1, \dots, x_n \in X$,
$$\left\|\sum_{j=1}^{n} \frac{x_j}{\|x_j\|}\right\|
  \le \min_{1 \le k \le n} \frac{1}{\|x_k\|}
    \left(\left\|\sum_{j=1}^{n} x_j\right\| + \sum_{j=1}^{n} \big|\|x_j\| - \|x_k\|\big|\right)$$
(J. Pečarić and R. Rajić, *Math. Inequal. Appl.* 10 (2007), 461–470). -/
theorem massera_schaffer_maligranda_pecaric_rajic_Icc {n : ℕ} (hn : 1 ≤ n) (x : ℕ → X)
    (hx : ∀ j ∈ Finset.Icc 1 n, x j ≠ 0) :
    ‖∑ j ∈ Finset.Icc 1 n, ‖x j‖⁻¹ • x j‖ ≤
      (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) fun k ↦
        (1 / ‖x k‖) *
          (‖∑ j ∈ Finset.Icc 1 n, x j‖ + ∑ j ∈ Finset.Icc 1 n, |‖x j‖ - ‖x k‖|) :=
  norm_sum_inv_norm_smul_le_pecaric_rajic_finset (Finset.nonempty_Icc.mpr hn) hx

/-- Specializing `massera_schaffer_maligranda_pecaric_rajic` at $n = 2$ to the pair $![x, -y]$
recovers Maligranda's two-vector Clarkson angle bound
$\alpha[x, y] \le (\|x - y\| + |\|x\| - \|y\||) / \max\{\|x\|, \|y\|\}$. -/
theorem clarksonAngle_le_maligranda_of_two {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    clarksonAngle x y ≤ (‖x - y‖ + |‖x‖ - ‖y‖|) / max ‖x‖ ‖y‖ := by
  let v : Fin 2 → X := ![x, -y]
  have hv : ∀ j : Fin 2, v j ≠ 0 := by
    intro j
    fin_cases j
    · exact hx
    · exact neg_ne_zero.mpr hy
  have hpr := massera_schaffer_maligranda_pecaric_rajic zero_lt_two v hv
  have hlhs : ‖∑ j : Fin 2, ‖v j‖⁻¹ • v j‖ = clarksonAngle x y := by
    simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_neg, smul_neg, ← sub_eq_add_neg, clarksonAngle_def]
  rw [hlhs] at hpr
  let f : Fin 2 → ℝ := fun k ↦
    (1 / ‖v k‖) * (‖∑ j : Fin 2, v j‖ + ∑ j : Fin 2, |‖v j‖ - ‖v k‖|)
  have hf0 : f 0 = (‖x - y‖ + |‖x‖ - ‖y‖|) / ‖x‖ := by
    simp only [f, Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_neg, ← sub_eq_add_neg, sub_self, abs_zero, zero_add,
      abs_sub_comm ‖y‖ ‖x‖]
    ring
  have hf1 : f 1 = (‖x - y‖ + |‖x‖ - ‖y‖|) / ‖y‖ := by
    simp only [f, Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_neg, ← sub_eq_add_neg, sub_self, abs_zero, add_zero]
    ring
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · rw [max_eq_right hxy]
    exact hpr.trans ((Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq hf1)
  · rw [max_eq_left hyx]
    exact hpr.trans ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq hf0)

end PecaricRajic

/-! ### 4. Non-Vacuity and Strict Separation Witnesses -/

section Witnesses

/-- Norm evaluation helper for explicit $2$-vectors in `EuclideanSpace ℝ (Fin 2)`. -/
private lemma norm_pair_euclidean (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

/-- Collinear attainment and strict upper-bound comparison in `EuclideanSpace ℝ (Fin 2)`: for the
positively collinear nonzero pair $x = !_2[1, 0]$ and $y = !_2[2, 0]$, `clarksonAngle x y = 0`
is attained while the Massera–Schäffer bound ($1$) and Dunkl–Williams bound ($4/3$) satisfy
$0 < 2\|x - y\| / \max\{\|x\|, \|y\|\} < 4\|x - y\| / (\|x\| + \|y\|)$. -/
theorem exists_collinear_attainment_strict_bounds_euclidean_fin_two :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ≠ 0 ∧ y ≠ 0 ∧
      clarksonAngle x y = 0 ∧
      0 < 2 * ‖x - y‖ / max ‖x‖ ‖y‖ ∧
      2 * ‖x - y‖ / max ‖x‖ ‖y‖ < 4 * ‖x - y‖ / (‖x‖ + ‖y‖) := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  have hx_norm : ‖x‖ = 1 := by rw [norm_pair_euclidean]; norm_num
  have hy_norm : ‖y‖ = 2 := by
    rw [norm_pair_euclidean, show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hsub_eq : x - y = !₂[-1, 0] := by
    ext i; fin_cases i
    · simp [x, y]; norm_num
    · simp [x, y]
  have hsub_norm : ‖x - y‖ = 1 := by rw [hsub_eq, norm_pair_euclidean]; norm_num
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hy_ne : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have hy_eq : y = (2 : ℝ) • x := by ext i; fin_cases i <;> simp [x, y]
  have hangle : clarksonAngle x y = 0 := by
    have h1 := clarksonAngle_smul_pos one_pos zero_lt_two x x
    rwa [one_smul, ← hy_eq, clarksonAngle_self] at h1
  refine ⟨x, y, hx_ne, hy_ne, hangle, ?_, ?_⟩ <;>
    · rw [hx_norm, hy_norm, hsub_norm]; norm_num

/-- Non-collinear strict separation witness in `EuclideanSpace ℝ (Fin 2)`: at the orthogonal
$(3, 4, 5)$ Pythagorean pair $x = !_2[3, 0]$ and $y = !_2[0, 4]$, every inequality in the
Clarkson–Maligranda–Massera–Schäffer–Dunkl–Williams chain is strict:
$$\sqrt{2} = \alpha[x, y]
  < \frac{\|x - y\| + |\|x\| - \|y\||}{\max\{\|x\|, \|y\|\}} = \frac{3}{2}
  < \frac{2\|x - y\|}{\max\{\|x\|, \|y\|\}} = \frac{5}{2}
  < \frac{4\|x - y\|}{\|x\| + \|y\|} = \frac{20}{7}.$$ -/
theorem exists_strict_chain_euclidean_fin_two :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ≠ 0 ∧ y ≠ 0 ∧
      clarksonAngle x y = Real.sqrt 2 ∧
      clarksonAngle x y < (‖x - y‖ + |‖x‖ - ‖y‖|) / max ‖x‖ ‖y‖ ∧
      (‖x - y‖ + |‖x‖ - ‖y‖|) / max ‖x‖ ‖y‖ < 2 * ‖x - y‖ / max ‖x‖ ‖y‖ ∧
      2 * ‖x - y‖ / max ‖x‖ ‖y‖ < 4 * ‖x - y‖ / (‖x‖ + ‖y‖) := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 4]
  have hx_norm : ‖x‖ = 3 := by
    rw [norm_pair_euclidean, show (3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hy_norm : ‖y‖ = 4 := by
    rw [norm_pair_euclidean, show (0 : ℝ) ^ 2 + 4 ^ 2 = 4 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hsub_eq : x - y = !₂[3, -4] := by ext i; fin_cases i <;> simp [x, y]
  have hsub_norm : ‖x - y‖ = 5 := by
    rw [hsub_eq, norm_pair_euclidean, show (3 : ℝ) ^ 2 + (-4) ^ 2 = 5 ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hy_ne : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have hunit_diff : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = !₂[1, -1] := by
    rw [hx_norm, hy_norm]; ext i; fin_cases i <;> simp [x, y]
  have hangle : clarksonAngle x y = Real.sqrt 2 := by
    rw [clarksonAngle_def, hunit_diff, norm_pair_euclidean]; norm_num
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨x, y, hx_ne, hy_ne, hangle, ?_, ?_, ?_⟩
  · rw [hangle, hx_norm, hy_norm, hsub_norm]; exact hsqrt2_lt.trans_eq (by norm_num)
  · rw [hx_norm, hy_norm, hsub_norm]; norm_num
  · rw [hx_norm, hy_norm, hsub_norm]; norm_num

/-- The real Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_real_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfd
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  have hfin : Finite ℕ := b.orthonormal.linearIndependent.finite_of_isNoetherian
  exact hfin.false

/-- Infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ ℝ) 2`: there exist three
pairwise distinct nonzero vectors $v_0, v_1, v_2 \in \ell^2(\mathbb{N}, \mathbb{R})$ satisfying
the Pečarić–Rajić inequality on `Fin 3`, while the ambient normed space is not
finite-dimensional. -/
theorem exists_pecaric_rajic_three_witness_lp_real_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ v : Fin 3 → lp (fun _ : ℕ ↦ ℝ) 2,
      Function.Injective v ∧
      (∀ j : Fin 3, v j ≠ 0) ∧
      ‖∑ j : Fin 3, ‖v j‖⁻¹ • v j‖ ≤
        Finset.univ.inf' Finset.univ_nonempty fun k ↦
          (1 / ‖v k‖) * (‖∑ j : Fin 3, v j‖ + ∑ j : Fin 3, |‖v j‖ - ‖v k‖|) := by
  refine ⟨not_finiteDimensional_lp_real_two, ?_⟩
  let v : Fin 3 → lp (fun _ : ℕ ↦ ℝ) 2 := fun j ↦ lp.single 2 j.val ((j.val : ℝ) + 1)
  have hv_eval : ∀ j : Fin 3, v j j.val = (j.val : ℝ) + 1 :=
    fun j ↦ lp.single_apply_self 2 j.val _
  have hv_inj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have hval := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f i.val) hij
    rw [hv_eval i, lp.single_apply_ne 2 j.val _ (Fin.val_ne_of_ne hne)] at hval
    linarith
  have hv_ne : ∀ j : Fin 3, v j ≠ 0 := by
    intro j h0
    have hval := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f j.val) h0
    rw [hv_eval j, lp.coeFn_zero, Pi.zero_apply] at hval
    linarith
  exact ⟨v, hv_inj, hv_ne, massera_schaffer_maligranda_pecaric_rajic (by decide) v hv_ne⟩

end Witnesses

end Papers.arxiv_2606_01740

end
