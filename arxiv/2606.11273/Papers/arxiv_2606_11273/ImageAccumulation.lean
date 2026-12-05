module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Anna-Karin Tornberg, and Alex H.
   Barnett, "Preconditioning for near-contacts in large 2D Stokes flows: a locally compressed
   method of fundamental solutions", arXiv:2606.11273v1, https://arxiv.org/abs/2606.11273v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Planar Circle Inversion and Image Accumulation Radius

This module formalizes the circle inversion and image-accumulation geometry of Section 5 in
`arXiv:2606.11273v1` (proved under standard Lean axioms) directly on Mathlib's canonical
`EuclideanGeometry.inversion`:

1. The image accumulation radius
   $R_{\mathrm{acc}}(\delta) = 1 + \delta / 2 - \sqrt{\delta + \delta^2 / 4}$, its rationalized
   reciprocal, quadratic and fixed-point equations, strict antitonicity on $[0, \infty)$, and
   $\delta \to \infty$ decay to $0$.
2. The sequence `iteratedImageRadius` of alternating unit-circle inversions, its collinear
   inversion identity `inversion_unit_collinear` on `EuclideanGeometry.inversion`, strict
   monotonicity, quantitative geometric error bound $R_{\mathrm{acc}}(\delta)^{2n+1}$, and
   convergence to $R_{\mathrm{acc}}(\delta)$.

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `imageAccumulationRadius`, `imageAccumulationRadius_eq_inv`, `imageAccumulationRadius_pos`,
  `imageAccumulationRadius_lt_one`, `imageAccumulationRadius_sq_sub_mul_add_one`,
  `one_div_two_add_sub_imageAccumulationRadius`, `strictAntiOn_imageAccumulationRadius`,
  `tendsto_imageAccumulationRadius_atTop`.
* `iteratedImageRadius`, `inversion_unit_collinear`, `iteratedImageRadius_nonneg_and_lt`,
  `strictMono_iteratedImageRadius`, `imageAccumulationRadius_sub_iteratedImageRadius_le`,
  `tendsto_iteratedImageRadius`.

## Source correspondence

* Section 5 (`\label{sec:fine}`, Figure `\label{fine_disc}`, `main.tex:2426--2432`,
  `2434--2442`, `2456--2461`): `imageAccumulationRadius`, `iteratedImageRadius`,
  `inversion_unit_collinear`, and convergence theorems.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2606_11273

/-! ### 1. Image Accumulation Radius and Iterated Circle Inversion -/

/-- Image accumulation radius
$R_{\mathrm{acc}}(\delta) = 1 + \delta / 2 - \sqrt{\delta + \delta^2 / 4}$ for two unit-radius
disks separated by gap $\delta$. -/
noncomputable def imageAccumulationRadius (δ : ℝ) : ℝ :=
  1 + δ / 2 - Real.sqrt (δ + δ ^ 2 / 4)

theorem imageAccumulationRadius_def (δ : ℝ) :
    imageAccumulationRadius δ = 1 + δ / 2 - Real.sqrt (δ + δ ^ 2 / 4) := rfl

@[simp, grind =]
theorem imageAccumulationRadius_zero : imageAccumulationRadius 0 = 1 := by
  norm_num [imageAccumulationRadius_def]

private lemma mul_conjugate_imageAccumulationRadius {δ : ℝ} (hδ : 0 ≤ δ) :
    imageAccumulationRadius δ * (1 + δ / 2 + Real.sqrt (δ + δ ^ 2 / 4)) = 1 := by
  have hrad : 0 ≤ δ + δ ^ 2 / 4 := by positivity
  calc
    imageAccumulationRadius δ * (1 + δ / 2 + Real.sqrt (δ + δ ^ 2 / 4))
        = (1 + δ / 2) ^ 2 - (Real.sqrt (δ + δ ^ 2 / 4)) ^ 2 := by
          rw [imageAccumulationRadius_def]; ring
    _ = (1 + δ / 2) ^ 2 - (δ + δ ^ 2 / 4) := by rw [Real.sq_sqrt hrad]
    _ = 1 := by ring

/-- Rationalized reciprocal formula for `imageAccumulationRadius δ` when `0 ≤ δ`. -/
theorem imageAccumulationRadius_eq_inv {δ : ℝ} (hδ : 0 ≤ δ) :
    imageAccumulationRadius δ = 1 / (1 + δ / 2 + Real.sqrt (δ + δ ^ 2 / 4)) := by
  have hden : 0 < 1 + δ / 2 + Real.sqrt (δ + δ ^ 2 / 4) := by
    linarith [Real.sqrt_nonneg (δ + δ ^ 2 / 4)]
  exact (eq_div_iff hden.ne').mpr (mul_conjugate_imageAccumulationRadius hδ)

private lemma imageAccumulationRadius_pos_of_nonneg {δ : ℝ} (hδ : 0 ≤ δ) :
    0 < imageAccumulationRadius δ := by
  rw [imageAccumulationRadius_eq_inv hδ]
  exact one_div_pos.mpr (by linarith [Real.sqrt_nonneg (δ + δ ^ 2 / 4)])

/-- For `0 < δ`, the image accumulation radius is strictly positive. -/
theorem imageAccumulationRadius_pos {δ : ℝ} (hδ : 0 < δ) : 0 < imageAccumulationRadius δ :=
  imageAccumulationRadius_pos_of_nonneg hδ.le

/-- For `0 < δ`, the image accumulation radius lies strictly inside the unit circle (`< 1`). -/
theorem imageAccumulationRadius_lt_one {δ : ℝ} (hδ : 0 < δ) : imageAccumulationRadius δ < 1 := by
  rw [imageAccumulationRadius_eq_inv hδ.le]
  have hgt : 1 < 1 + δ / 2 + Real.sqrt (δ + δ ^ 2 / 4) := by
    linarith [Real.sqrt_nonneg (δ + δ ^ 2 / 4)]
  exact (div_lt_one (by linarith)).mpr hgt

/-- For `0 ≤ δ`, `imageAccumulationRadius δ` satisfies the characteristic quadratic equation
$r^2 - (2 + \delta) r + 1 = 0$. -/
theorem imageAccumulationRadius_sq_sub_mul_add_one {δ : ℝ} (hδ : 0 ≤ δ) :
    (imageAccumulationRadius δ) ^ 2 - (2 + δ) * imageAccumulationRadius δ + 1 = 0 := by
  have hmul := mul_conjugate_imageAccumulationRadius hδ
  have hsum : 2 + δ - imageAccumulationRadius δ = 1 + δ / 2 + Real.sqrt (δ + δ ^ 2 / 4) := by
    rw [imageAccumulationRadius_def]; ring
  calc
    (imageAccumulationRadius δ) ^ 2 - (2 + δ) * imageAccumulationRadius δ + 1
        = -(imageAccumulationRadius δ * (2 + δ - imageAccumulationRadius δ)) + 1 := by ring
    _ = -(imageAccumulationRadius δ * (1 + δ / 2 + Real.sqrt (δ + δ ^ 2 / 4))) + 1 := by rw [hsum]
    _ = 0 := by linarith

/-- Fixed-point equation $1 / (2 + \delta - R_{\mathrm{acc}}(\delta)) = R_{\mathrm{acc}}(\delta)$
under circle reflection across two unit disks at gap $\delta \ge 0$. -/
theorem one_div_two_add_sub_imageAccumulationRadius {δ : ℝ} (hδ : 0 ≤ δ) :
    1 / (2 + δ - imageAccumulationRadius δ) = imageAccumulationRadius δ := by
  have hsum : 2 + δ - imageAccumulationRadius δ = 1 + δ / 2 + Real.sqrt (δ + δ ^ 2 / 4) := by
    rw [imageAccumulationRadius_def]; ring
  rw [hsum, ← imageAccumulationRadius_eq_inv hδ]

/-- `imageAccumulationRadius` is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_imageAccumulationRadius : StrictAntiOn imageAccumulationRadius (Ici 0) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have hδ₁' : 0 ≤ δ₁ := hδ₁
  have hδ₂' : 0 ≤ δ₂ := hδ₂
  rw [imageAccumulationRadius_eq_inv hδ₁', imageAccumulationRadius_eq_inv hδ₂']
  have hsq : δ₁ ^ 2 ≤ δ₂ ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hδ₁', abs_of_nonneg hδ₂']; exact hlt.le
  have hsqrt_le : Real.sqrt (δ₁ + δ₁ ^ 2 / 4) ≤ Real.sqrt (δ₂ + δ₂ ^ 2 / 4) :=
    Real.sqrt_le_sqrt (by linarith)
  have hden1 : 0 < 1 + δ₁ / 2 + Real.sqrt (δ₁ + δ₁ ^ 2 / 4) := by
    linarith [Real.sqrt_nonneg (δ₁ + δ₁ ^ 2 / 4)]
  exact one_div_lt_one_div_of_lt hden1 (by linarith)

/-- As the inter-disk separation $\delta \to \infty$, `imageAccumulationRadius δ` tends to `0`. -/
theorem tendsto_imageAccumulationRadius_atTop :
    Tendsto imageAccumulationRadius atTop (𝓝 0) := by
  have h_upper : Tendsto (fun δ : ℝ ↦ 1 / (1 + δ / 2)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun δ : ℝ ↦ 1 + δ / 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (tendsto_id.atTop_mul_const (by norm_num))
    exact (tendsto_inv_atTop_zero.comp hlin).congr fun _ ↦ (one_div _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with δ hδ
    exact (imageAccumulationRadius_pos_of_nonneg hδ).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with δ hδ
    rw [imageAccumulationRadius_eq_inv hδ]
    exact one_div_le_one_div_of_le (by linarith)
      (by linarith [Real.sqrt_nonneg (δ + δ ^ 2 / 4)])

/-- Sequence of radii produced by alternating unit-circle inversions of the opposite disk center:
$r_0 = 0$ (the center itself) and $r_{n+1} = 1 / (2 + \delta - r_n)$. -/
noncomputable def iteratedImageRadius (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / (2 + δ - iteratedImageRadius δ n)

@[simp, grind =]
theorem iteratedImageRadius_zero (δ : ℝ) : iteratedImageRadius δ 0 = 0 := rfl

@[simp, grind =]
theorem iteratedImageRadius_succ (δ : ℝ) (n : ℕ) :
    iteratedImageRadius δ (n + 1) = 1 / (2 + δ - iteratedImageRadius δ n) := rfl

/-- Collinear circle inversion identity connecting `EuclideanGeometry.inversion` on
`EuclideanSpace ℝ (Fin 2)` to the scalar map `r ↦ 1 / (2 + δ - r)`: for unit circles centered at
`c₁` and `c₂ = c₁ + (2 + δ) • u` (`‖u‖ = 1`), inverting `c₂ - r • u` across the unit circle about
`c₁` yields `c₁ + (1 / (2 + δ - r)) • u`. -/
theorem inversion_unit_collinear (c₁ u : EuclideanSpace ℝ (Fin 2)) {δ r : ℝ}
    (hu : ‖u‖ = 1) (hr : r < 2 + δ) :
    EuclideanGeometry.inversion c₁ 1 ((c₁ + (2 + δ) • u) - r • u) =
      c₁ + (1 / (2 + δ - r)) • u := by
  have hpos : 0 < 2 + δ - r := sub_pos.mpr hr
  have hdiff : (c₁ + (2 + δ) • u) - r • u - c₁ = (2 + δ - r) • u := by rw [sub_smul]; abel
  rw [EuclideanGeometry.inversion_def]
  dsimp only
  rw [dist_eq_norm, vsub_eq_sub, vadd_eq_add, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
    hu, mul_one, smul_smul, add_comm]
  congr 2; field_simp

/-- For `0 < δ`, every iterate `iteratedImageRadius δ n` is nonnegative and strictly bounded above
by `imageAccumulationRadius δ`. -/
theorem iteratedImageRadius_nonneg_and_lt {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    0 ≤ iteratedImageRadius δ n ∧ iteratedImageRadius δ n < imageAccumulationRadius δ := by
  induction n with
  | zero => exact ⟨le_rfl, imageAccumulationRadius_pos hδ⟩
  | succ n ih =>
    rcases ih with ⟨_, hlt⟩
    have hr_lt_one := imageAccumulationRadius_lt_one hδ
    have hden_star : 0 < 2 + δ - imageAccumulationRadius δ := by linarith
    have hden_lt : 2 + δ - imageAccumulationRadius δ < 2 + δ - iteratedImageRadius δ n := by
      linarith
    rw [iteratedImageRadius_succ]
    exact ⟨(one_div_pos.mpr (hden_star.trans hden_lt)).le,
      (one_div_lt_one_div_of_lt hden_star hden_lt).trans_eq
        (one_div_two_add_sub_imageAccumulationRadius hδ.le)⟩

/-- For `0 < δ`, `iteratedImageRadius δ` is bounded above by `imageAccumulationRadius δ`. -/
theorem iteratedImageRadius_le_imageAccumulationRadius {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    iteratedImageRadius δ n ≤ imageAccumulationRadius δ :=
  (iteratedImageRadius_nonneg_and_lt hδ n).2.le

/-- For `0 < δ`, `iteratedImageRadius δ` is strictly increasing. -/
theorem strictMono_iteratedImageRadius {δ : ℝ} (hδ : 0 < δ) :
    StrictMono (iteratedImageRadius δ) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  induction n with
  | zero =>
    rw [iteratedImageRadius_zero, iteratedImageRadius_succ, iteratedImageRadius_zero, sub_zero]
    exact one_div_pos.mpr (by linarith)
  | succ n ih =>
    have hlt_star := (iteratedImageRadius_nonneg_and_lt hδ (n + 1)).2
    have hr_lt_one := imageAccumulationRadius_lt_one hδ
    have hden_pos : 0 < 2 + δ - iteratedImageRadius δ (n + 1) := by linarith
    have hden_lt : 2 + δ - iteratedImageRadius δ (n + 1) < 2 + δ - iteratedImageRadius δ n := by
      linarith
    rw [iteratedImageRadius_succ δ (n + 1), iteratedImageRadius_succ δ n]
    exact one_div_lt_one_div_of_lt hden_pos hden_lt

/-- Quantitative geometric contraction bound for successive circle-inversion image radii:
$0 \le R_{\mathrm{acc}}(\delta) - r_n \le R_{\mathrm{acc}}(\delta)^{2n + 1}$. -/
theorem imageAccumulationRadius_sub_iteratedImageRadius_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    imageAccumulationRadius δ - iteratedImageRadius δ n ≤
      (imageAccumulationRadius δ) ^ (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set r := imageAccumulationRadius δ
    have hr_pos : 0 < r := imageAccumulationRadius_pos hδ
    have hr_lt_one : r < 1 := imageAccumulationRadius_lt_one hδ
    have hn_lt : iteratedImageRadius δ n < r := (iteratedImageRadius_nonneg_and_lt hδ n).2
    have hn1_lt : iteratedImageRadius δ (n + 1) < r :=
      (iteratedImageRadius_nonneg_and_lt hδ (n + 1)).2
    have hA : 2 + δ - r ≠ 0 := by linarith
    have hB : 2 + δ - iteratedImageRadius δ n ≠ 0 := by linarith
    have hfix : r = 1 / (2 + δ - r) := (one_div_two_add_sub_imageAccumulationRadius hδ.le).symm
    have hdiff_eq :
        r - iteratedImageRadius δ (n + 1) =
          r * iteratedImageRadius δ (n + 1) * (r - iteratedImageRadius δ n) := by
      calc
        r - iteratedImageRadius δ (n + 1)
            = 1 / (2 + δ - r) - 1 / (2 + δ - iteratedImageRadius δ n) := by
              rw [← hfix, iteratedImageRadius_succ]
        _ = (1 / (2 + δ - r)) * (1 / (2 + δ - iteratedImageRadius δ n)) *
              (r - iteratedImageRadius δ n) := by field_simp [hA, hB]; ring
        _ = r * iteratedImageRadius δ (n + 1) * (r - iteratedImageRadius δ n) := by
              rw [← hfix, ← iteratedImageRadius_succ]
    have hdiff_nonneg : 0 ≤ r - iteratedImageRadius δ n := sub_nonneg.mpr hn_lt.le
    calc
      r - iteratedImageRadius δ (n + 1)
          = r * iteratedImageRadius δ (n + 1) * (r - iteratedImageRadius δ n) := hdiff_eq
      _ ≤ r * r * (r - iteratedImageRadius δ n) := by gcongr
      _ ≤ r * r * r ^ (2 * n + 1) := by gcongr
      _ = r ^ (2 * (n + 1) + 1) := by ring

/-- For `0 < δ`, the sequence of successive circle-inversion image radii `iteratedImageRadius δ`
converges to `imageAccumulationRadius δ`. -/
theorem tendsto_iteratedImageRadius {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (iteratedImageRadius δ) atTop (𝓝 (imageAccumulationRadius δ)) := by
  set r := imageAccumulationRadius δ
  have hr_pos : 0 < r := imageAccumulationRadius_pos hδ
  have hr_lt_one : r < 1 := imageAccumulationRadius_lt_one hδ
  have hpow : Tendsto (fun n : ℕ ↦ r ^ (2 * n + 1)) atTop (𝓝 0) := by
    have hsq_lt_one : r ^ 2 < 1 := by nlinarith
    have hgeom : Tendsto (fun n : ℕ ↦ (r ^ 2) ^ n * r) atTop (𝓝 (0 * r)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hsq_lt_one).mul_const r
    have heq_pow : (fun n : ℕ ↦ r ^ (2 * n + 1)) = fun n ↦ (r ^ 2) ^ n * r := by ext n; ring
    rw [heq_pow]; simpa only [zero_mul] using hgeom
  have hsub : Tendsto (fun n : ℕ ↦ r - iteratedImageRadius δ n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun n ↦ sub_nonneg.mpr (iteratedImageRadius_le_imageAccumulationRadius hδ n))
      (imageAccumulationRadius_sub_iteratedImageRadius_le hδ)
  have heq : iteratedImageRadius δ = fun n ↦ r - (r - iteratedImageRadius δ n) := by ext n; ring
  rw [heq]; simpa only [sub_zero] using tendsto_const_nhds.sub hsub


end Papers.arxiv_2606_11273
