module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Vassilev, "A note on an inequality
   involving the sides and medians in a triangle", arXiv:2602.15054 (v2),
   https://arxiv.org/abs/2602.15054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15054.Defs

import Mathlib.Analysis.MeanInequalities

/-!
# Side–Median Inequalities for Euclidean Triangles

This module formalizes Sections 1–3 of Peter Vassilev, *A note on an inequality involving the
sides and medians in a triangle* (`arXiv:2602.15054v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_15054.kuczma_andrica_median_ineq` and
  `Papers.arxiv_2602_15054.kee_wai_lau_median_ineq`: Kuczma–Andrica inequality
  $2 a_i m_i \le a_k m_j + a_j m_k$ and Kee-Wai Lau's inequality
  $(bc - a^2) m_a + (ac - b^2) m_b + (ab - c^2) m_c \ge 0$.
* `Papers.arxiv_2602_15054.medianLength_anti_mono`,
  `Papers.arxiv_2602_15054.medianLength_strictAnti_of_lt`, and
  `Papers.arxiv_2602_15054.medianLength_triangle`: order-reversing monotonicity and strict
  triangle inequality $m_k < m_i + m_j$ for medians.
* `Papers.arxiv_2602_15054.median_ineq_of_equilateral` and
  `Papers.arxiv_2602_15054.median_ineq_of_isIsosceles`: equilateral equality and isosceles
  inequality (Lemma 1).
* `Papers.arxiv_2602_15054.sqrt_sideLengths_triangle` and
  `Papers.arxiv_2602_15054.exists_triangle_sqrt_sideLengths`: strict triangle inequality and
  Euclidean realization for $(\sqrt{a}, \sqrt{b}, \sqrt{c})$ (Lemma 2).
* `Papers.arxiv_2602_15054.scalene_two_term_median_bound` and
  `Papers.arxiv_2602_15054.middle_side_mul_median_gt_max`: scalene two-term bound (Lemma 3) and
  product extremality $b m_b > \max(a m_a, c m_c)$ (Lemma 4).
* `Papers.arxiv_2602_15054.main_median_side_ineq`,
  `Papers.arxiv_2602_15054.sideLength_mul_medianLength_le`, and
  `Papers.arxiv_2602_15054.two_var_radical_ineq`: Vassilev's main theorem (Theorem 1) and
  two-variable radical specialization (Corollary 1).

## Source correspondence

* Kuczma–Andrica & Kee-Wai Lau inequalities (`mediansinequalityv2.tex`, lines 41–51):
  `kuczma_andrica_median_ineq`, `kee_wai_lau_median_ineq`.
* Median order & triangle inequality (`mediansinequalityv2.tex`, lines 111–119):
  `medianLength_anti_mono`, `medianLength_triangle`.
* Lemmas 1–4 (`mediansinequalityv2.tex`, lines 58–197): `median_ineq_of_equilateral`,
  `median_ineq_of_isIsosceles`, `sqrt_sideLengths_triangle`, `exists_triangle_sqrt_sideLengths`,
  `scalene_two_term_median_bound`, `middle_side_mul_median_gt_max`.
* Theorem 1 & Corollary 1 (`mediansinequalityv2.tex`, lines 202–252): `main_median_side_ineq`,
  `sideLength_mul_medianLength_le`, `two_var_radical_ineq`.
-/

public section

namespace Papers.arxiv_2602_15054

open EuclideanGeometry Affine

section Helpers

private lemma three_le_add_of_mul_eq_one {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxyz : x * y * z = 1) : 3 ≤ x + y + z := by
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
    (p₁ := x) (p₂ := y) (p₃ := z) (by norm_num) (by norm_num) (by norm_num)
    hx.le hy.le hz.le (by norm_num)
  have hmul : x ^ ((1 : ℝ) / 3) * y ^ ((1 : ℝ) / 3) * z ^ ((1 : ℝ) / 3) = 1 := by
    rw [← Real.mul_rpow hx.le hy.le, ← Real.mul_rpow (mul_nonneg hx.le hy.le) hz.le,
      hxyz, Real.one_rpow]
  linarith

private lemma kuczma_poly_identity (a b c : ℝ) :
    b ^ 2 * c ^ 2 * (2 * a ^ 2 + 2 * c ^ 2 - b ^ 2) * (2 * a ^ 2 + 2 * b ^ 2 - c ^ 2) -
      (3 * a ^ 2 * (b ^ 2 + c ^ 2) - 2 * a ^ 4 - b ^ 4 - c ^ 4 + b ^ 2 * c ^ 2) ^ 2 =
    (2 * a ^ 2 - b ^ 2 - c ^ 2) ^ 2 *
      ((a + b + c) * (b + c - a) * (a - b + c) * (a + b - c)) := by
  ring

private lemma median_triangle_poly_identity (a b c : ℝ) :
    4 * (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) * (2 * a ^ 2 + 2 * c ^ 2 - b ^ 2) -
      (a ^ 2 + b ^ 2 - 5 * c ^ 2) ^ 2 =
    9 * ((a + b + c) * (b + c - a) * (a - b + c) * (a + b - c)) := by
  ring

private lemma heron_factor_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a < b + c) (h2 : b < a + c) (h3 : c < a + b) :
    0 < (a + b + c) * (b + c - a) * (a - b + c) * (a + b - c) := by
  have f1 : 0 < a + b + c := by linarith
  have f2 : 0 < b + c - a := by linarith
  have f3 : 0 < a - b + c := by linarith
  have f4 : 0 < a + b - c := by linarith
  positivity

private lemma isosceles_case1_ineq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hx_half : 1 / 2 < x) :
    0 ≤ (2 * Real.sqrt x * Real.sqrt (2 + x ^ 2) + x * Real.sqrt (4 * x ^ 2 - 1) -
      2 * x * Real.sqrt (2 + x ^ 2) - Real.sqrt (4 * x ^ 2 - 1)) := by
  have hsx_lt : Real.sqrt x < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hx0.le hx1
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hprod_sqrt : Real.sqrt x * Real.sqrt (2 + x ^ 2) = Real.sqrt (2 * x + x ^ 3) := by
    rw [← Real.sqrt_mul hx0.le]; congr 1; ring
  have hfactor :
      2 * Real.sqrt x * Real.sqrt (2 + x ^ 2) + x * Real.sqrt (4 * x ^ 2 - 1) -
        2 * x * Real.sqrt (2 + x ^ 2) - Real.sqrt (4 * x ^ 2 - 1) =
      (1 - Real.sqrt x) *
        (2 * Real.sqrt (2 * x + x ^ 3) - (Real.sqrt x + 1) * Real.sqrt (4 * x ^ 2 - 1)) := by
    rw [← hprod_sqrt]
    nlinarith [hxx, Real.sqrt_nonneg (2 + x ^ 2), Real.sqrt_nonneg (4 * x ^ 2 - 1)]
  rw [hfactor]
  refine mul_nonneg (sub_nonneg.mpr hsx_lt.le) ?_
  have hpoly : 0 ≤ (2 * x + x ^ 3) - (4 * x ^ 2 - 1) := by
    have h1 : 0 < 1 - x := sub_pos.mpr hx1
    have h2 : 0 < -x ^ 2 + 3 * x + 1 := by nlinarith
    rw [show (2 * x + x ^ 3) - (4 * x ^ 2 - 1) = (1 - x) * (-x ^ 2 + 3 * x + 1) by ring]
    exact mul_nonneg h1.le h2.le
  have hsqrt_le : Real.sqrt (4 * x ^ 2 - 1) ≤ Real.sqrt (2 * x + x ^ 3) :=
    Real.sqrt_le_sqrt (by linarith)
  have hmul_le : (Real.sqrt x + 1) * Real.sqrt (4 * x ^ 2 - 1) ≤ 2 * Real.sqrt (4 * x ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  linarith

private lemma isosceles_case2_ineq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ (1 - x) * Real.sqrt (4 - x ^ 2) - 2 * Real.sqrt (1 + 2 * x ^ 2) * (1 - Real.sqrt x) := by
  have hrad1 : 0 ≤ 4 - x ^ 2 := by nlinarith
  have hrad2 : 0 ≤ 1 + 2 * x ^ 2 := by positivity
  have hsx_lt : Real.sqrt x < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hx0.le hx1
  have hsq_x : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hfactor :
      (1 - x) * Real.sqrt (4 - x ^ 2) - 2 * Real.sqrt (1 + 2 * x ^ 2) * (1 - Real.sqrt x) =
      (1 - Real.sqrt x) *
        ((1 + Real.sqrt x) * Real.sqrt (4 - x ^ 2) - 2 * Real.sqrt (1 + 2 * x ^ 2)) := by
    calc
      (1 - x) * Real.sqrt (4 - x ^ 2) - 2 * Real.sqrt (1 + 2 * x ^ 2) * (1 - Real.sqrt x)
        = (1 - Real.sqrt x ^ 2) * Real.sqrt (4 - x ^ 2) -
            2 * Real.sqrt (1 + 2 * x ^ 2) * (1 - Real.sqrt x) := by rw [hsq_x]
      _ = _ := by ring
  rw [hfactor]
  refine mul_nonneg (sub_nonneg.mpr hsx_lt.le) ?_
  have hx_le_sx : x ≤ Real.sqrt x :=
    (Real.sqrt_sq hx0.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have hstep1 : (1 + x) * Real.sqrt (4 - x ^ 2) ≤ (1 + Real.sqrt x) * Real.sqrt (4 - x ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hsq_cmp :
      (2 * Real.sqrt (1 + 2 * x ^ 2)) ^ 2 ≤ ((1 + x) * Real.sqrt (4 - x ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad2, Real.sq_sqrt hrad1]
    have hpoly : 0 ≤ x * (8 - 5 * x - 2 * x ^ 2 - x ^ 3) :=
      mul_nonneg hx0.le (by nlinarith)
    linarith [show (1 + x) ^ 2 * (4 - x ^ 2) - 4 * (1 + 2 * x ^ 2) =
      x * (8 - 5 * x - 2 * x ^ 2 - x ^ 3) by ring]
  have hstep2 : 2 * Real.sqrt (1 + 2 * x ^ 2) ≤ (1 + x) * Real.sqrt (4 - x ^ 2) :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_cmp
  linarith

private lemma sqrt_div_mul_self {u v w : ℝ} (hu : 0 < u) (hw : w ≠ 0) :
    (v / (Real.sqrt u * w) - 1) * (u * w) = Real.sqrt u * v - u * w := by
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
  calc
    (v / (Real.sqrt u * w) - 1) * (u * w)
      = (v / (Real.sqrt u * w) - 1) * (Real.sqrt u * (Real.sqrt u * w)) := by
          nth_rw 2 [← hsq]
          ring
    _ = Real.sqrt u * v - Real.sqrt u * (Real.sqrt u * w) := by
          field_simp [hsu.ne', hw]
    _ = Real.sqrt u * v - u * w := by
          rw [← mul_assoc, hsq]

end Helpers

section EuclideanTorsor

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-! ### Kuczma–Andrica and Kee-Wai Lau median inequalities -/

/-- Kuczma–Andrica inequality (Eq. (3)): for pairwise distinct indices `i, j, k : Fin 3`,
$2 a_i m_i \le a_k m_j + a_j m_k$. -/
theorem kuczma_andrica_median_ineq (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    2 * sideLength T i * medianLength T i ≤
      sideLength T k * medianLength T j + sideLength T j * medianLength T k := by
  set a := sideLength T i; set b := sideLength T j; set c := sideLength T k
  set ma := medianLength T i; set mb := medianLength T j; set mc := medianLength T k
  have ha : 0 < a := sideLength_pos T i; have hb : 0 < b := sideLength_pos T j
  have hc : 0 < c := sideLength_pos T k
  have hma : 0 ≤ ma := medianLength_nonneg T i; have hmb : 0 ≤ mb := medianLength_nonneg T j
  have hmc : 0 ≤ mc := medianLength_nonneg T k
  have hsq_a := four_mul_medianLength_sq T hij hjk hik
  have hsq_b := four_mul_medianLength_sq T hij.symm hik hjk
  have hsq_c := four_mul_medianLength_sq T hik.symm hij hjk.symm
  set D := 3 * a ^ 2 * (b ^ 2 + c ^ 2) - 2 * a ^ 4 - b ^ 4 - c ^ 4 + b ^ 2 * c ^ 2
  have hD_le : D ≤ b * c * (2 * mb) * (2 * mc) := by
    rcases le_or_gt D 0 with hD | hD
    · have hnonneg : 0 ≤ b * c * (2 * mb) * (2 * mc) := by positivity
      linarith
    · have hheron := heron_factor_pos ha hb hc
        (sideLength_lt_add T hjk hik.symm hij.symm)
        (sideLength_lt_add T hik hjk.symm hij)
        (sideLength_lt_add T hij hjk hik)
      have hid := kuczma_poly_identity a b c
      have hsq_rhs : (b * c * (2 * mb) * (2 * mc)) ^ 2 =
          b ^ 2 * c ^ 2 * (2 * a ^ 2 + 2 * c ^ 2 - b ^ 2) * (2 * a ^ 2 + 2 * b ^ 2 - c ^ 2) := by
        calc
          (b * c * (2 * mb) * (2 * mc)) ^ 2
            = b ^ 2 * c ^ 2 * (4 * mb ^ 2) * (4 * mc ^ 2) := by ring
          _ = _ := by rw [hsq_b, hsq_c]
      have hsq_le : D ^ 2 ≤ (b * c * (2 * mb) * (2 * mc)) ^ 2 := by
        rw [hsq_rhs]
        have hterm : 0 ≤ (2 * a ^ 2 - b ^ 2 - c ^ 2) ^ 2 *
            ((a + b + c) * (b + c - a) * (a - b + c) * (a + b - c)) :=
          mul_nonneg (sq_nonneg _) hheron.le
        linarith
      exact (sq_le_sq₀ hD.le (by positivity)).mp hsq_le
  have hsq_goal : (2 * a * ma) ^ 2 ≤ (c * mb + b * mc) ^ 2 := by
    have h4 : 4 * (2 * a * ma) ^ 2 ≤ 4 * (c * mb + b * mc) ^ 2 := by
      calc
        4 * (2 * a * ma) ^ 2 = 4 * a ^ 2 * (4 * ma ^ 2) := by ring
        _ = 4 * a ^ 2 * (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) := by rw [hsq_a]
        _ ≤ c ^ 2 * (2 * a ^ 2 + 2 * c ^ 2 - b ^ 2) + b ^ 2 * (2 * a ^ 2 + 2 * b ^ 2 - c ^ 2) +
              2 * (b * c * (2 * mb) * (2 * mc)) := by
            have hdiff :
                c ^ 2 * (2 * a ^ 2 + 2 * c ^ 2 - b ^ 2) + b ^ 2 * (2 * a ^ 2 + 2 * b ^ 2 - c ^ 2) -
                  4 * a ^ 2 * (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) = -2 * D := by dsimp [D]; ring
            linarith
        _ = c ^ 2 * (4 * mb ^ 2) + b ^ 2 * (4 * mc ^ 2) +
              2 * (b * c * (2 * mb) * (2 * mc)) := by rw [hsq_b, hsq_c]
        _ = 4 * (c * mb + b * mc) ^ 2 := by ring
    linarith
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq_goal

/-- Kee-Wai Lau's inequality (Eq. (2)):
$(bc - a^2) m_a + (ac - b^2) m_b + (ab - c^2) m_c \ge 0$. -/
theorem kee_wai_lau_median_ineq (T : Affine.Triangle ℝ P) :
    0 ≤ (sideLength T 1 * sideLength T 2 - sideLength T 0 ^ 2) * medianLength T 0 +
      (sideLength T 0 * sideLength T 2 - sideLength T 1 ^ 2) * medianLength T 1 +
      (sideLength T 0 * sideLength T 1 - sideLength T 2 ^ 2) * medianLength T 2 := by
  have h0 := kuczma_andrica_median_ineq T (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have h1 := kuczma_andrica_median_ineq T (i := 1) (j := 0) (k := 2)
    (by decide) (by decide) (by decide)
  have h2 := kuczma_andrica_median_ineq T (i := 2) (j := 0) (k := 1)
    (by decide) (by decide) (by decide)
  have ha := sideLength_nonneg T 0; have hb := sideLength_nonneg T 1
  have hc := sideLength_nonneg T 2
  nlinarith

/-! ### Order-reversing monotonicity and triangle inequality for medians -/

/-- Longer opposite sides correspond to shorter medians (`a_i ≤ a_j → m_j ≤ m_i`). -/
theorem medianLength_le_of_sideLength_le (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (hle : sideLength T i ≤ sideLength T j) :
    medianLength T j ≤ medianLength T i := by
  have hi := four_mul_medianLength_sq T hij hjk hik
  have hj := four_mul_medianLength_sq T hij.symm hik hjk
  have hsq : medianLength T j ^ 2 ≤ medianLength T i ^ 2 := by
    have : sideLength T i ^ 2 ≤ sideLength T j ^ 2 :=
      (sq_le_sq₀ (sideLength_nonneg T i) (sideLength_nonneg T j)).mpr hle
    linarith
  exact (sq_le_sq₀ (medianLength_nonneg T j) (medianLength_nonneg T i)).mp hsq

/-- Strictly longer opposite sides correspond to strictly shorter medians
(`a_i < a_j → m_j < m_i`). -/
theorem medianLength_lt_of_sideLength_lt (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (hlt : sideLength T i < sideLength T j) :
    medianLength T j < medianLength T i := by
  have hi := four_mul_medianLength_sq T hij hjk hik
  have hj := four_mul_medianLength_sq T hij.symm hik hjk
  have hsq : medianLength T j ^ 2 < medianLength T i ^ 2 := by
    have : sideLength T i ^ 2 < sideLength T j ^ 2 :=
      (sq_lt_sq₀ (sideLength_nonneg T i) (sideLength_nonneg T j)).mpr hlt
    linarith
  exact (sq_lt_sq₀ (medianLength_nonneg T j) (medianLength_nonneg T i)).mp hsq

/-- Order-reversing monotonicity of median lengths (Eq. (6)):
$a \le b \le c \implies m_c \le m_b \le m_a$. -/
theorem medianLength_anti_mono (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 ≤ sideLength T 1) (h12 : sideLength T 1 ≤ sideLength T 2) :
    medianLength T 2 ≤ medianLength T 1 ∧ medianLength T 1 ≤ medianLength T 0 :=
  ⟨medianLength_le_of_sideLength_le T (i := 1) (j := 2) (k := 0)
     (by decide) (by decide) (by decide) h12,
   medianLength_le_of_sideLength_le T (i := 0) (j := 1) (k := 2)
     (by decide) (by decide) (by decide) h01⟩

/-- Strict order-reversing monotonicity of median lengths:
$a < b < c \implies m_c < m_b < m_a$. -/
theorem medianLength_strictAnti_of_lt (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 < sideLength T 1) (h12 : sideLength T 1 < sideLength T 2) :
    medianLength T 2 < medianLength T 1 ∧ medianLength T 1 < medianLength T 0 :=
  ⟨medianLength_lt_of_sideLength_lt T (i := 1) (j := 2) (k := 0)
     (by decide) (by decide) (by decide) h12,
   medianLength_lt_of_sideLength_lt T (i := 0) (j := 1) (k := 2)
     (by decide) (by decide) (by decide) h01⟩

/-- Strict triangle inequality for the medians of a non-degenerate triangle
(Eq. (8)): $m_k < m_i + m_j$. -/
theorem medianLength_triangle (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    medianLength T k < medianLength T i + medianLength T j := by
  set a := sideLength T i; set b := sideLength T j; set c := sideLength T k
  set ma := medianLength T i; set mb := medianLength T j; set mc := medianLength T k
  have ha := sideLength_pos T i; have hb := sideLength_pos T j; have hc := sideLength_pos T k
  have hma := medianLength_pos T i; have hmb := medianLength_pos T j
  have hmc := medianLength_pos T k
  have hsq_a := four_mul_medianLength_sq T hij hjk hik
  have hsq_b := four_mul_medianLength_sq T hij.symm hik hjk
  have hsq_c := four_mul_medianLength_sq T hik.symm hij hjk.symm
  have hstrict : 0 < 5 * c ^ 2 - a ^ 2 - b ^ 2 + 8 * ma * mb := by
    have hheron := heron_factor_pos ha hb hc
      (sideLength_lt_add T hjk hik.symm hij.symm)
      (sideLength_lt_add T hik hjk.symm hij)
      (sideLength_lt_add T hij hjk hik)
    have hid := median_triangle_poly_identity a b c
    have hsq_lt : (a ^ 2 + b ^ 2 - 5 * c ^ 2) ^ 2 < (8 * ma * mb) ^ 2 := by
      calc
        (a ^ 2 + b ^ 2 - 5 * c ^ 2) ^ 2
          < 4 * (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) * (2 * a ^ 2 + 2 * c ^ 2 - b ^ 2) := by
              have : 0 < 9 * ((a + b + c) * (b + c - a) * (a - b + c) * (a + b - c)) := by
                positivity
              linarith
        _ = 4 * (4 * ma ^ 2) * (4 * mb ^ 2) := by rw [← hsq_a, ← hsq_b]
        _ = (8 * ma * mb) ^ 2 := by ring
    have habs : |a ^ 2 + b ^ 2 - 5 * c ^ 2| < |8 * ma * mb| := sq_lt_sq.mp hsq_lt
    have hpos8 : 0 < 8 * ma * mb := by positivity
    rw [abs_of_pos hpos8] at habs
    linarith [le_abs_self (a ^ 2 + b ^ 2 - 5 * c ^ 2)]
  have hsq_goal : mc ^ 2 < (ma + mb) ^ 2 := by
    have : 4 * mc ^ 2 < 4 * (ma + mb) ^ 2 := by
      calc
        4 * mc ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 - c ^ 2 := hsq_c
        _ < (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) + (2 * a ^ 2 + 2 * c ^ 2 - b ^ 2) +
              8 * ma * mb := by linarith
        _ = 4 * (ma + mb) ^ 2 := by rw [← hsq_a, ← hsq_b]; ring
    linarith
  exact (sq_lt_sq₀ hmc.le (by positivity)).mp hsq_goal

/-! ### Lemma 1: Equilateral equality and isosceles case -/

private lemma median_ineq_expr_reindex (T : Affine.Triangle ℝ P) (e : Fin 3 ≃ Fin 3) :
    (Real.sqrt (sideLength (T.reindex e) 1 * sideLength (T.reindex e) 2) -
        sideLength (T.reindex e) 0) * medianLength (T.reindex e) 0 +
      (Real.sqrt (sideLength (T.reindex e) 0 * sideLength (T.reindex e) 2) -
        sideLength (T.reindex e) 1) * medianLength (T.reindex e) 1 +
      (Real.sqrt (sideLength (T.reindex e) 0 * sideLength (T.reindex e) 1) -
        sideLength (T.reindex e) 2) * medianLength (T.reindex e) 2 =
    (Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * medianLength T 0 +
      (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * medianLength T 1 +
      (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * medianLength T 2 := by
  simp only [sideLength_reindex, medianLength_reindex, Real.sqrt_mul (sideLength_nonneg T _)]
  have h01 : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
  have h12 : e.symm 1 ≠ e.symm 2 := e.symm.injective.ne (by decide)
  have h02 : e.symm 0 ≠ e.symm 2 := e.symm.injective.ne (by decide)
  generalize e.symm 0 = i at h01 h02 ⊢
  generalize e.symm 1 = j at h01 h12 ⊢
  generalize e.symm 2 = k at h12 h02 ⊢
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals dsimp at h01 h12 h02 ⊢
  all_goals first | contradiction | ring

/-- For an equilateral triangle, Vassilev's side–median inequality holds with equality
(Lemma 1). -/
theorem median_ineq_of_equilateral {T : Affine.Triangle ℝ P} (h : T.Equilateral) :
    (Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * medianLength T 0 +
      (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * medianLength T 1 +
      (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * medianLength T 2 = 0 := by
  have h01 : sideLength T 0 = sideLength T 1 := by
    rw [sideLength_zero, sideLength_one]
    exact h.dist_eq (by decide) (by decide)
  have h12 : sideLength T 1 = sideLength T 2 := by
    rw [sideLength_one, sideLength_two]
    exact h.dist_eq (by decide) (by decide)
  have ha : 0 ≤ sideLength T 0 := sideLength_nonneg T 0
  rw [← h12, ← h01, ← sq, Real.sqrt_sq ha]
  ring

/-- Lemma 1: Vassilev's side–median inequality holds for every isosceles
triangle. -/
theorem median_ineq_of_isIsosceles {T : Affine.Triangle ℝ P} (h : IsIsosceles T) :
    0 ≤ (Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * medianLength T 0 +
      (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * medianLength T 1 +
      (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * medianLength T 2 := by
  obtain ⟨e, he01, he12⟩ := exists_reindex_sideLength_mono T
  rw [← median_ineq_expr_reindex T e]
  have hiso : IsIsosceles (T.reindex e) := (isIsosceles_reindex_iff T e).mpr h
  set T' := T.reindex e
  set a := sideLength T' 0
  set b := sideLength T' 1
  set c := sideLength T' 2
  have ha : 0 < a := sideLength_pos T' 0
  have hb : 0 < b := sideLength_pos T' 1
  have hc : 0 < c := sideLength_pos T' 2
  rcases eq_or_lt_of_le (he01.trans he12) with hac | hac
  · have hab : a = b := le_antisymm he01 (hac ▸ he12)
    have hbc : b = c := hab.symm.trans hac
    rw [← hbc, ← hab, ← sq, Real.sqrt_sq ha.le]
    linarith [show (a - a) * medianLength T' 0 + (a - a) * medianLength T' 1 +
      (a - a) * medianLength T' 2 = 0 by ring]
  · rw [isIsosceles_iff] at hiso
    rcases hiso with hab | hbc | hca
    · -- Case 1: `a = b < c`
      change a = b at hab
      set x := a / c
      have hx0 : 0 < x := div_pos ha hc
      have hx1 : x < 1 := (div_lt_one hc).mpr hac
      have hx_half : 1 / 2 < x := by
        have htri : c < a + b := sideLength_lt_add T' (i := 0) (j := 1) (k := 2)
          (by decide) (by decide) (by decide)
        rw [div_lt_div_iff₀ (by norm_num) hc]
        linarith
      have ha_eq : a = x * c := (div_mul_cancel₀ a hc.ne').symm
      have hb_eq : b = x * c := hab.symm.trans ha_eq
      have hma : medianLength T' 0 = c * Real.sqrt (2 + x ^ 2) / 2 := by
        rw [medianLength_eq_sqrt T' (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
          show 2 * b ^ 2 + 2 * c ^ 2 - a ^ 2 = c ^ 2 * (2 + x ^ 2) by rw [ha_eq, hb_eq]; ring,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      have hmb : medianLength T' 1 = c * Real.sqrt (2 + x ^ 2) / 2 := by
        rw [medianLength_eq_sqrt T' (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide),
          show 2 * a ^ 2 + 2 * c ^ 2 - b ^ 2 = c ^ 2 * (2 + x ^ 2) by rw [ha_eq, hb_eq]; ring,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      have hmc : medianLength T' 2 = c * Real.sqrt (4 * x ^ 2 - 1) / 2 := by
        rw [medianLength_eq_sqrt T' (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide),
          show 2 * a ^ 2 + 2 * b ^ 2 - c ^ 2 = c ^ 2 * (4 * x ^ 2 - 1) by rw [ha_eq, hb_eq]; ring,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      have hsqrt_ac : Real.sqrt (a * c) = c * Real.sqrt x := by
        rw [ha_eq, show x * c * c = c ^ 2 * x by ring, Real.sqrt_mul (sq_nonneg c),
          Real.sqrt_sq hc.le]
      have hsqrt_aa : Real.sqrt (a * a) = x * c := by
        rw [← sq, Real.sqrt_sq ha.le, ha_eq]
      have hexpr :
          (Real.sqrt (b * c) - a) * medianLength T' 0 +
            (Real.sqrt (a * c) - b) * medianLength T' 1 +
            (Real.sqrt (a * b) - c) * medianLength T' 2 =
          (c ^ 2 / 2) *
            (2 * Real.sqrt x * Real.sqrt (2 + x ^ 2) + x * Real.sqrt (4 * x ^ 2 - 1) -
              2 * x * Real.sqrt (2 + x ^ 2) - Real.sqrt (4 * x ^ 2 - 1)) := by
        rw [← hab, hsqrt_ac, hsqrt_aa, hma, hmb, hmc, ha_eq]; ring
      rw [hexpr]
      exact mul_nonneg (by positivity) (isosceles_case1_ineq hx0 hx1 hx_half)
    · -- Case 2: `a < b = c`
      change b = c at hbc
      set x := a / c
      have hx0 : 0 < x := div_pos ha hc
      have hx1 : x < 1 := (div_lt_one hc).mpr hac
      have ha_eq : a = x * c := (div_mul_cancel₀ a hc.ne').symm
      have hma : medianLength T' 0 = c * Real.sqrt (4 - x ^ 2) / 2 := by
        rw [medianLength_eq_sqrt T' (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
          show 2 * b ^ 2 + 2 * c ^ 2 - a ^ 2 = c ^ 2 * (4 - x ^ 2) by rw [ha_eq, ← hbc]; ring,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      have hmb : medianLength T' 1 = c * Real.sqrt (1 + 2 * x ^ 2) / 2 := by
        rw [medianLength_eq_sqrt T' (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide),
          show 2 * a ^ 2 + 2 * c ^ 2 - b ^ 2 = c ^ 2 * (1 + 2 * x ^ 2) by rw [ha_eq, ← hbc]; ring,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      have hmc : medianLength T' 2 = c * Real.sqrt (1 + 2 * x ^ 2) / 2 := by
        rw [medianLength_eq_sqrt T' (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide),
          show 2 * a ^ 2 + 2 * b ^ 2 - c ^ 2 = c ^ 2 * (1 + 2 * x ^ 2) by rw [ha_eq, ← hbc]; ring,
          Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      have hsqrt_ab : Real.sqrt (a * b) = b * Real.sqrt x := by
        rw [ha_eq, ← hbc, show x * b * b = b ^ 2 * x by ring, Real.sqrt_mul (sq_nonneg b),
          Real.sqrt_sq hb.le]
      have hsqrt_bb : Real.sqrt (b * b) = b := by rw [← sq, Real.sqrt_sq hb.le]
      have hexpr :
          (Real.sqrt (b * c) - a) * medianLength T' 0 +
            (Real.sqrt (a * c) - b) * medianLength T' 1 +
            (Real.sqrt (a * b) - c) * medianLength T' 2 =
          (c ^ 2 / 2) *
            ((1 - x) * Real.sqrt (4 - x ^ 2) -
              2 * Real.sqrt (1 + 2 * x ^ 2) * (1 - Real.sqrt x)) := by
        rw [← hbc, hsqrt_ab, hsqrt_bb, hma, hmb, hmc, ha_eq, ← hbc]; ring
      rw [hexpr]
      exact mul_nonneg (by positivity) (isosceles_case2_ineq hx0 hx1)
    · change c = a at hca
      exact absurd hca hac.ne'

/-! ### Lemma 2: Triangle inequality for square roots of side lengths -/

/-- Lemma 2: the square roots of the side lengths of a non-degenerate
triangle satisfy the strict triangle inequality $\sqrt{a_k} < \sqrt{a_i} + \sqrt{a_j}$. -/
theorem sqrt_sideLengths_triangle (T : Affine.Triangle ℝ P) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) :
    Real.sqrt (sideLength T k) < Real.sqrt (sideLength T i) + Real.sqrt (sideLength T j) := by
  set a := sideLength T i; set b := sideLength T j; set c := sideLength T k
  have ha : 0 < a := sideLength_pos T i; have hb : 0 < b := sideLength_pos T j
  have hc : 0 < c := sideLength_pos T k
  have hab : c < a + b := sideLength_lt_add T hij hjk hik
  set s := a + b
  have hs : 0 < s := add_pos ha hb
  have hsqrt_lt_self : ∀ {u : ℝ}, 0 < u → u < 1 → u < Real.sqrt u := fun {u} hu0 hu1 ↦
    (Real.sqrt_sq hu0.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg u) (by nlinarith))
  have h1 : a / s < Real.sqrt a / Real.sqrt s := by
    rw [← Real.sqrt_div ha.le]
    exact hsqrt_lt_self (div_pos ha hs) ((div_lt_one hs).mpr (by linarith))
  have h2 : b / s < Real.sqrt b / Real.sqrt s := by
    rw [← Real.sqrt_div hb.le]
    exact hsqrt_lt_self (div_pos hb hs) ((div_lt_one hs).mpr (by linarith))
  have hsum_one : a / s + b / s = 1 := by rw [← add_div, div_self hs.ne']
  have hgt_one : 1 < (Real.sqrt a + Real.sqrt b) / Real.sqrt s := by rw [add_div]; linarith
  have hsqrt_s : Real.sqrt s < Real.sqrt a + Real.sqrt b :=
    (one_lt_div (Real.sqrt_pos.mpr hs)).mp hgt_one
  have hsqrt_c : Real.sqrt c < Real.sqrt s := Real.sqrt_lt_sqrt hc.le hab
  linarith

/-- Euclidean realization of the square-root triangle from Lemma 2:
there exists a non-degenerate triangle in `EuclideanSpace ℝ (Fin 2)` with side lengths
$(\sqrt{a_0}, \sqrt{a_1}, \sqrt{a_2})$. -/
theorem exists_triangle_sqrt_sideLengths (T : Affine.Triangle ℝ P) :
    ∃ T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      ∀ i : Fin 3, sideLength T' i = Real.sqrt (sideLength T i) := by
  obtain ⟨T', h0, h1, h2⟩ := exists_triangle_of_side_lengths
    (Real.sqrt_pos.mpr (sideLength_pos T 0))
    (Real.sqrt_pos.mpr (sideLength_pos T 1))
    (Real.sqrt_pos.mpr (sideLength_pos T 2))
    (sqrt_sideLengths_triangle T (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide))
    (sqrt_sideLengths_triangle T (i := 1) (j := 2) (k := 0)
      (by decide) (by decide) (by decide))
    (sqrt_sideLengths_triangle T (i := 2) (j := 0) (k := 1)
      (by decide) (by decide) (by decide))
  refine ⟨T', fun i ↦ ?_⟩
  fin_cases i <;> simp [h0, h1, h2]

/-! ### Lemmas 3 and 4: Scalene two-term bound and middle-product extremality -/

/-- Lemma 3 (Eq. (9)): for a scalene triangle with
$a < b < c$, $b m_b + c m_c \le \sqrt{bc}\, m_a + \sqrt{ac}\, m_b$. -/
theorem scalene_two_term_median_bound (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 < sideLength T 1) (h12 : sideLength T 1 < sideLength T 2) :
    sideLength T 1 * medianLength T 1 + sideLength T 2 * medianLength T 2 ≤
      Real.sqrt (sideLength T 1 * sideLength T 2) * medianLength T 0 +
      Real.sqrt (sideLength T 0 * sideLength T 2) * medianLength T 1 := by
  set a := sideLength T 0; set b := sideLength T 1; set c := sideLength T 2
  set ma := medianLength T 0; set mb := medianLength T 1; set mc := medianLength T 2
  have ha : 0 < a := sideLength_pos T 0; have hb : 0 < b := sideLength_pos T 1
  have hc : 0 < c := sideLength_pos T 2
  have hma : 0 < ma := medianLength_pos T 0; have hmb : 0 < mb := medianLength_pos T 1
  have hmc : 0 < mc := medianLength_pos T 2
  obtain ⟨hmc_lt_mb, _⟩ := medianLength_strictAnti_of_lt T h01 h12
  have htri_med : ma < mb + mc :=
    medianLength_triangle T (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  have hsqrt_tri : Real.sqrt c < Real.sqrt a + Real.sqrt b :=
    sqrt_sideLengths_triangle T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have hsqrt_ab : Real.sqrt a < Real.sqrt b := Real.sqrt_lt_sqrt ha.le h01
  have hsqrt_bc : Real.sqrt b < Real.sqrt c := Real.sqrt_lt_sqrt hb.le h12
  have hdiff1 : 0 ≤ Real.sqrt c - Real.sqrt b := sub_nonneg.mpr hsqrt_bc.le
  have htwice : 2 * a * mb + (b + c) * ma ≤
      2 * Real.sqrt (a * c) * mb + 2 * Real.sqrt (b * c) * ma := by
    have hprod1 : ma * (Real.sqrt c - Real.sqrt b) ≤ (2 * mb) * Real.sqrt a :=
      mul_le_mul (by linarith) (by linarith) hdiff1 (by positivity)
    have hprod2 : ma * (Real.sqrt c - Real.sqrt b) ^ 2 ≤
        (2 * mb) * Real.sqrt a * (Real.sqrt c - Real.sqrt a) := by
      calc
        ma * (Real.sqrt c - Real.sqrt b) ^ 2
          = (ma * (Real.sqrt c - Real.sqrt b)) * (Real.sqrt c - Real.sqrt b) := by ring
        _ ≤ ((2 * mb) * Real.sqrt a) * (Real.sqrt c - Real.sqrt a) :=
            mul_le_mul hprod1 (by linarith) hdiff1 (by positivity)
    have hid : (2 * Real.sqrt (a * c) * mb + 2 * Real.sqrt (b * c) * ma) -
          (2 * a * mb + (b + c) * ma) =
        (2 * mb) * Real.sqrt a * (Real.sqrt c - Real.sqrt a) -
          ma * (Real.sqrt c - Real.sqrt b) ^ 2 := by
      have hsq_a := Real.sq_sqrt ha.le; have hsq_b := Real.sq_sqrt hb.le
      have hsq_c := Real.sq_sqrt hc.le
      rw [Real.sqrt_mul ha.le, Real.sqrt_mul hb.le]
      nlinarith [hsq_a, hsq_b, hsq_c]
    linarith
  have hk1 := kuczma_andrica_median_ineq T (i := 1) (j := 0) (k := 2)
    (by decide) (by decide) (by decide)
  have hk2 := kuczma_andrica_median_ineq T (i := 2) (j := 0) (k := 1)
    (by decide) (by decide) (by decide)
  have hamc : a * mc ≤ a * mb := mul_le_mul_of_nonneg_left hmc_lt_mb.le ha.le
  linarith

/-- Lemma 4: for a scalene triangle with $a < b < c$,
$b m_b > \max(a m_a, c m_c)$. -/
theorem middle_side_mul_median_gt_max (T : Affine.Triangle ℝ P)
    (h01 : sideLength T 0 < sideLength T 1) (h12 : sideLength T 1 < sideLength T 2) :
    max (sideLength T 0 * medianLength T 0) (sideLength T 2 * medianLength T 2) <
      sideLength T 1 * medianLength T 1 := by
  set a := sideLength T 0; set b := sideLength T 1; set c := sideLength T 2
  set ma := medianLength T 0; set mb := medianLength T 1; set mc := medianLength T 2
  have ha : 0 < a := sideLength_pos T 0; have hb : 0 < b := sideLength_pos T 1
  have hc : 0 < c := sideLength_pos T 2
  have hma := medianLength_nonneg T 0; have hmb := medianLength_nonneg T 1
  have hmc := medianLength_nonneg T 2
  have hsq_a := four_mul_medianLength_sq T (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  have hsq_b := four_mul_medianLength_sq T (i := 1) (j := 0) (k := 2)
    (by decide) (by decide) (by decide)
  have hsq_c := four_mul_medianLength_sq T (i := 2) (j := 0) (k := 1)
    (by decide) (by decide) (by decide)
  have ha2_lt_b2 : a ^ 2 < b ^ 2 := (sq_lt_sq₀ ha.le hb.le).mpr h01
  have hb2_lt_c2 : b ^ 2 < c ^ 2 := (sq_lt_sq₀ hb.le hc.le).mpr h12
  have hB_gt_C : c * mc < b * mb := by
    have h4 : 0 < 4 * ((b * mb) ^ 2 - (c * mc) ^ 2) := by
      have hid : 4 * ((b * mb) ^ 2 - (c * mc) ^ 2) =
          (c ^ 2 - b ^ 2) * (c ^ 2 + b ^ 2 - 2 * a ^ 2) := by
        calc
          4 * ((b * mb) ^ 2 - (c * mc) ^ 2) = b ^ 2 * (4 * mb ^ 2) - c ^ 2 * (4 * mc ^ 2) := by ring
          _ = (c ^ 2 - b ^ 2) * (c ^ 2 + b ^ 2 - 2 * a ^ 2) := by rw [hsq_b, hsq_c]; ring
      rw [hid]; exact mul_pos (by linarith) (by linarith)
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp (by linarith)
  have hB_gt_A : a * ma < b * mb := by
    have h4 : 0 < 4 * ((b * mb) ^ 2 - (a * ma) ^ 2) := by
      have hid : 4 * ((b * mb) ^ 2 - (a * ma) ^ 2) =
          (b ^ 2 - a ^ 2) * (2 * c ^ 2 - b ^ 2 - a ^ 2) := by
        calc
          4 * ((b * mb) ^ 2 - (a * ma) ^ 2) = b ^ 2 * (4 * mb ^ 2) - a ^ 2 * (4 * ma ^ 2) := by ring
          _ = (b ^ 2 - a ^ 2) * (2 * c ^ 2 - b ^ 2 - a ^ 2) := by rw [hsq_b, hsq_a]; ring
      rw [hid]; exact mul_pos (by linarith) (by linarith)
    exact (sq_lt_sq₀ (by positivity) (by positivity)).mp (by linarith)
  exact max_lt hB_gt_A hB_gt_C

/-! ### Theorem 1 and Corollary 1: Main side–median inequality -/

/-- Theorem 1 (Eq. (1)): for every non-degenerate Euclidean
triangle with sides $a, b, c$ and medians $m_a, m_b, m_c$,
$(\sqrt{bc} - a) m_a + (\sqrt{ac} - b) m_b + (\sqrt{ab} - c) m_c \ge 0$. -/
theorem main_median_side_ineq (T : Affine.Triangle ℝ P) :
    0 ≤ (Real.sqrt (sideLength T 1 * sideLength T 2) - sideLength T 0) * medianLength T 0 +
      (Real.sqrt (sideLength T 0 * sideLength T 2) - sideLength T 1) * medianLength T 1 +
      (Real.sqrt (sideLength T 0 * sideLength T 1) - sideLength T 2) * medianLength T 2 := by
  by_cases hiso : IsIsosceles T
  · exact median_ineq_of_isIsosceles hiso
  · obtain ⟨e, he01, he12⟩ := exists_reindex_sideLength_mono T
    rw [← median_ineq_expr_reindex T e]
    have hnot_iso : ¬ IsIsosceles (T.reindex e) := fun h ↦
      hiso ((isIsosceles_reindex_iff T e).mp h)
    set T' := T.reindex e
    set a := sideLength T' 0; set b := sideLength T' 1; set c := sideLength T' 2
    set ma := medianLength T' 0; set mb := medianLength T' 1; set mc := medianLength T' 2
    have h01 : a < b := lt_of_le_of_ne he01 fun h ↦
      hnot_iso ((isIsosceles_iff T').mpr (Or.inl h))
    have h12 : b < c := lt_of_le_of_ne he12 fun h ↦
      hnot_iso ((isIsosceles_iff T').mpr (Or.inr (Or.inl h)))
    have ha : 0 < a := sideLength_pos T' 0; have hb : 0 < b := sideLength_pos T' 1
    have hc : 0 < c := sideLength_pos T' 2
    have hma : 0 < ma := medianLength_pos T' 0; have hmb : 0 < mb := medianLength_pos T' 1
    have hmc : 0 < mc := medianLength_pos T' 2
    obtain ⟨hmc_lt_mb, hmb_lt_ma⟩ := medianLength_strictAnti_of_lt T' h01 h12
    set A := a * ma; set B := b * mb; set C := c * mc
    have hA_pos : 0 < A := mul_pos ha hma; have hC_pos : 0 < C := mul_pos hc hmc
    have hmax := middle_side_mul_median_gt_max T' h01 h12
    have hA_lt_B : A < B := (max_lt_iff.mp hmax).1
    have hC_lt_B : C < B := (max_lt_iff.mp hmax).2
    have hsa := Real.sqrt_pos.mpr ha; have hsb := Real.sqrt_pos.mpr hb
    have hsc := Real.sqrt_pos.mpr hc
    have hsq_sa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsq_sc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hcoef1_nonneg : 0 ≤ Real.sqrt c * ma / (Real.sqrt b * mb) - 1 := by
      have hnum : Real.sqrt b * mb ≤ Real.sqrt c * ma :=
        mul_le_mul (Real.sqrt_le_sqrt h12.le) hmb_lt_ma.le hmb.le hsc.le
      exact sub_nonneg.mpr ((one_le_div (mul_pos hsb hmb)).mpr hnum)
    have hcoef3_nonpos : Real.sqrt (a * b) / c - 1 ≤ 0 := by
      have hsqrt_le : Real.sqrt (a * b) ≤ c := Real.sqrt_le_iff.mpr ⟨hc.le, by nlinarith⟩
      exact sub_nonpos.mpr ((div_le_one hc).mpr hsqrt_le)
    have hid_AgeqC :
        (Real.sqrt (b * c) - a) * ma + (Real.sqrt (a * c) - b) * mb +
          (Real.sqrt (a * b) - c) * mc =
        (Real.sqrt c * ma / (Real.sqrt b * mb) - 1) * B +
          (Real.sqrt c * mb / (Real.sqrt a * ma) - 1) * A +
          (Real.sqrt (a * b) / c - 1) * C := by
      dsimp [A, B, C]
      rw [Real.sqrt_mul hb.le, Real.sqrt_mul ha.le,
        sqrt_div_mul_self hb hmb.ne', sqrt_div_mul_self ha hma.ne']
      have h3 : (Real.sqrt (a * b) / c - 1) * (c * mc) = Real.sqrt (a * b) * mc - c * mc := by
        field_simp [hc.ne']
      rw [h3]; ring
    have hid_CgeqA :
        (Real.sqrt (b * c) - a) * ma + (Real.sqrt (a * c) - b) * mb +
          (Real.sqrt (a * b) - c) * mc =
        (Real.sqrt c * ma / (Real.sqrt b * mb) - 1) * B +
          (Real.sqrt a * mb / (Real.sqrt c * mc) - 1) * C +
          (Real.sqrt b * mc / (Real.sqrt a * ma) - 1) * A := by
      dsimp [A, B, C]
      rw [Real.sqrt_mul hb.le, Real.sqrt_mul ha.le, Real.sqrt_mul ha.le,
        sqrt_div_mul_self hb hmb.ne', sqrt_div_mul_self hc hmc.ne', sqrt_div_mul_self ha hma.ne']
      ring
    rcases le_total C A with hCA | hAC
    · -- Case 1: `A ≥ C`
      rw [hid_AgeqC]
      have hB_term : (Real.sqrt c * ma / (Real.sqrt b * mb) - 1) * A ≤
          (Real.sqrt c * ma / (Real.sqrt b * mb) - 1) * B :=
        mul_le_mul_of_nonneg_left hA_lt_B.le hcoef1_nonneg
      have hC_term : (Real.sqrt (a * b) / c - 1) * A ≤ (Real.sqrt (a * b) / c - 1) * C :=
        mul_le_mul_of_nonpos_left hCA hcoef3_nonpos
      have hamgm : 3 ≤ Real.sqrt c * ma / (Real.sqrt b * mb) +
          Real.sqrt c * mb / (Real.sqrt a * ma) + Real.sqrt (a * b) / c := by
        refine three_le_add_of_mul_eq_one (by positivity) (by positivity)
          (div_pos (Real.sqrt_pos.mpr (mul_pos ha hb)) hc) ?_
        rw [Real.sqrt_mul ha.le]
        calc
          Real.sqrt c * ma / (Real.sqrt b * mb) * (Real.sqrt c * mb / (Real.sqrt a * ma)) *
              (Real.sqrt a * Real.sqrt b / c)
            = (Real.sqrt c ^ 2 / c) * (Real.sqrt a / Real.sqrt a) *
                (Real.sqrt b / Real.sqrt b) * (ma / ma) * (mb / mb) := by ring
          _ = 1 := by
                rw [hsq_sc, div_self hc.ne', div_self hsa.ne', div_self hsb.ne',
                  div_self hma.ne', div_self hmb.ne']
                ring
      have hA_sum : 0 ≤ (Real.sqrt c * ma / (Real.sqrt b * mb) +
          Real.sqrt c * mb / (Real.sqrt a * ma) + Real.sqrt (a * b) / c - 3) * A :=
        mul_nonneg (sub_nonneg.mpr hamgm) hA_pos.le
      linarith
    · -- Case 2: `C > A`
      rcases le_or_gt (Real.sqrt b * mc / (Real.sqrt a * ma) - 1) 0 with hsub | hsub
      · -- Subcase 2(i): `√b m_c / (√a m_a) ≤ 1`
        rw [hid_CgeqA]
        have hB_term : (Real.sqrt c * ma / (Real.sqrt b * mb) - 1) * C ≤
            (Real.sqrt c * ma / (Real.sqrt b * mb) - 1) * B :=
          mul_le_mul_of_nonneg_left hC_lt_B.le hcoef1_nonneg
        have hA_term : (Real.sqrt b * mc / (Real.sqrt a * ma) - 1) * C ≤
            (Real.sqrt b * mc / (Real.sqrt a * ma) - 1) * A :=
          mul_le_mul_of_nonpos_left hAC hsub
        have hamgm : 3 ≤ Real.sqrt c * ma / (Real.sqrt b * mb) +
            Real.sqrt a * mb / (Real.sqrt c * mc) + Real.sqrt b * mc / (Real.sqrt a * ma) := by
          refine three_le_add_of_mul_eq_one (by positivity) (by positivity) (by positivity) ?_
          field_simp [hsa.ne', hsb.ne', hsc.ne', hma.ne', hmb.ne', hmc.ne']
        have hC_sum : 0 ≤ (Real.sqrt c * ma / (Real.sqrt b * mb) +
            Real.sqrt a * mb / (Real.sqrt c * mc) +
            Real.sqrt b * mc / (Real.sqrt a * ma) - 3) * C :=
          mul_nonneg (sub_nonneg.mpr hamgm) hC_pos.le
        linarith
      · -- Subcase 2(ii): `√b m_c / (√a m_a) > 1`
        have h1 : 1 < Real.sqrt b * mc / (Real.sqrt a * ma) := sub_pos.mp hsub
        have h2 : Real.sqrt a * ma < Real.sqrt b * mc :=
          (one_lt_div (mul_pos hsa hma)).mp h1
        have h3 : a * ma < Real.sqrt (a * b) * mc := by
          have hmul := mul_lt_mul_of_pos_left h2 hsa
          rw [Real.sqrt_mul ha.le]
          calc
            a * ma = Real.sqrt a * (Real.sqrt a * ma) := by rw [← mul_assoc, ← sq, hsq_sa]
            _ < Real.sqrt a * (Real.sqrt b * mc) := hmul
            _ = Real.sqrt a * Real.sqrt b * mc := by ring
        have hlem3 := scalene_two_term_median_bound T' h01 h12
        linarith

/-- Sum form (Eq. (1)) of Vassilev's main theorem:
$a m_a + b m_b + c m_c \le \sqrt{bc}\, m_a + \sqrt{ac}\, m_b + \sqrt{ab}\, m_c$. -/
theorem sideLength_mul_medianLength_le (T : Affine.Triangle ℝ P) :
    sideLength T 0 * medianLength T 0 + sideLength T 1 * medianLength T 1 +
      sideLength T 2 * medianLength T 2 ≤
      Real.sqrt (sideLength T 1 * sideLength T 2) * medianLength T 0 +
      Real.sqrt (sideLength T 0 * sideLength T 2) * medianLength T 1 +
      Real.sqrt (sideLength T 0 * sideLength T 1) * medianLength T 2 := by
  linarith [main_median_side_ineq T]

end EuclideanTorsor

/-! ### Corollary 1: Two-variable radical inequality -/

/-- Corollary 1: for $0 < x \le y \le 1$ and $x + y > 1$,
$x\sqrt{2 + 2y^2 - x^2} + y\sqrt{2 + 2x^2 - y^2} + \sqrt{2x^2 + 2y^2 - 1} \le
\sqrt{y}\sqrt{2 + 2y^2 - x^2} + \sqrt{x}\sqrt{2 + 2x^2 - y^2} + \sqrt{xy}\sqrt{2x^2 + 2y^2 - 1}$. -/
theorem two_var_radical_ineq {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) (hsum : 1 < x + y) :
    x * Real.sqrt (2 + 2 * y ^ 2 - x ^ 2) + y * Real.sqrt (2 + 2 * x ^ 2 - y ^ 2) +
      Real.sqrt (2 * x ^ 2 + 2 * y ^ 2 - 1) ≤
      Real.sqrt y * Real.sqrt (2 + 2 * y ^ 2 - x ^ 2) +
      Real.sqrt x * Real.sqrt (2 + 2 * x ^ 2 - y ^ 2) +
      Real.sqrt (x * y) * Real.sqrt (2 * x ^ 2 + 2 * y ^ 2 - 1) := by
  have hy_pos : 0 < y := lt_of_lt_of_le hx hxy
  obtain ⟨T, h0, h1, h2⟩ := exists_triangle_of_side_lengths hx hy_pos zero_lt_one
    hsum (by linarith) (by linarith)
  have hm0 : medianLength T 0 = Real.sqrt (2 + 2 * y ^ 2 - x ^ 2) / 2 := by
    rw [medianLength_eq_sqrt T (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
      h0, h1, h2]
    congr 2; ring
  have hm1 : medianLength T 1 = Real.sqrt (2 + 2 * x ^ 2 - y ^ 2) / 2 := by
    rw [medianLength_eq_sqrt T (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide),
      h0, h1, h2]
    congr 2; ring
  have hm2 : medianLength T 2 = Real.sqrt (2 * x ^ 2 + 2 * y ^ 2 - 1) / 2 := by
    rw [medianLength_eq_sqrt T (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide),
      h0, h1, h2]
    congr 2; ring
  have hmain := sideLength_mul_medianLength_le T
  rw [h0, h1, h2, hm0, hm1, hm2, mul_one, mul_one, one_mul] at hmain
  linarith

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness for Case 1 (`a = b < c`) of Lemma 1 (`median_ineq_of_isIsosceles`):
there exists a non-equilateral isosceles triangle in `EuclideanSpace ℝ (Fin 2)` with side lengths
`(2, 2, 3)`. -/
theorem exists_isIsosceles_case1_triangle :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsIsosceles T ∧ ¬ T.Equilateral ∧
      sideLength T 0 = sideLength T 1 ∧ sideLength T 1 < sideLength T 2 := by
  obtain ⟨T, h0, h1, h2⟩ := exists_triangle_of_side_lengths (a := 2) (b := 2) (c := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨T, (isIsosceles_iff T).mpr (Or.inl (by linarith)), fun heq ↦ ?_, by linarith, by linarith⟩
  have h12 : sideLength T 1 = sideLength T 2 := by
    rw [sideLength_one, sideLength_two]
    exact heq.dist_eq (by decide) (by decide)
  linarith

/-- Non-vacuity witness for Case 2 (`a < b = c`) of Lemma 1 (`median_ineq_of_isIsosceles`):
there exists a non-equilateral isosceles triangle in `EuclideanSpace ℝ (Fin 2)` with side lengths
`(2, 3, 3)`. -/
theorem exists_isIsosceles_case2_triangle :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsIsosceles T ∧ ¬ T.Equilateral ∧
      sideLength T 0 < sideLength T 1 ∧ sideLength T 1 = sideLength T 2 := by
  obtain ⟨T, h0, h1, h2⟩ := exists_triangle_of_side_lengths (a := 2) (b := 3) (c := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨T, (isIsosceles_iff T).mpr (Or.inr (Or.inl (by linarith))), fun heq ↦ ?_,
    by linarith, by linarith⟩
  have h01 : sideLength T 0 = sideLength T 1 := by
    rw [sideLength_zero, sideLength_one]
    exact heq.dist_eq (by decide) (by decide)
  linarith

/-- Non-vacuity witness for Lemmas 3 and 4 (`scalene_two_term_median_bound` and
`middle_side_mul_median_gt_max`): there exists a non-isosceles triangle in
`EuclideanSpace ℝ (Fin 2)` with strictly ordered side lengths `(2, 5, 6)`. -/
theorem exists_scalene_ordered_triangle :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      ¬ IsIsosceles T ∧ sideLength T 0 < sideLength T 1 ∧ sideLength T 1 < sideLength T 2 := by
  obtain ⟨T, h0, h1, h2⟩ := exists_triangle_of_side_lengths (a := 2) (b := 5) (c := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨T, fun hiso ↦ ?_, by linarith, by linarith⟩
  rcases (isIsosceles_iff T).mp hiso with h | h | h <;> linarith

end Papers.arxiv_2602_15054
