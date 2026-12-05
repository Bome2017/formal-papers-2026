module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Citro, Davide Palitta, "Residual
   Recombination Methods as Anderson-like Acceleration: An Algebraic Interpretation of
   BoostConv", arXiv:2603.20749 (v2), https://arxiv.org/abs/2603.20749. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20749.Main

/-!
# Non-Vacuity Witness for Stabilized BoostConv Convergence (`arXiv:2603.20749v2`)

This module constructs a concrete, non-degenerate 2D nonlinear non-vacuity witness for
`Theorem_conv` (`theorem_conv`) and stabilized `BoostConv` (`robustBoostConvRun` from
`Papers.«arxiv-2603.20749».RobustBoostConv` and `Papers.«arxiv-2603.20749».Main`) of
`arXiv:2603.20749v2` under standard Lean axioms.

## Main declarations

- `theorem_conv_nonvacuous_example`: witnesses `IsBoostConvRegular`, bi-Lipschitz bounds,
  `IsStabilizedIterates` via the real `robustBoostConvRun` trajectory, active column
  acceptance `1 ≤ d 1`, `B ≠ jacInvMatrix F xStar`, `x 0 ≠ xStar`, and the strict `Theorem_conv`
  contraction condition on `F(x₀, x₁) = (x₀ + (1/4) x₁², 2 x₁ + (1/4) x₀²)`.
- `robustBoostConvRun_nonvacuous_contraction`: applies `theorem_conv` and
  `robustBoostConvRun_isUnit_B` to this 2D nonlinear instance, establishing `IsUnit B`,
  `activeCount = 1` at step `1`, invariance of `Metric.closedBall 0 (1 / 10000)`, and linear
  contraction with factor `1 / 2`.
-/

public section

namespace Papers.arxiv_2603_20749

open Matrix

private noncomputable def exampleMap
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + (1 / 4 : ℝ) * (x 1) ^ 2, 2 * x 1 + (1 / 4 : ℝ) * (x 0) ^ 2]

private noncomputable def exampleJacMat (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (1 : ℝ) else (1 / 2 : ℝ) * x 1)
    else (if j = 0 then (1 / 2 : ℝ) * x 0 else 2)

private lemma exampleMap_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt exampleMap
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (exampleJacMat x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ h : EuclideanSpace ℝ (Fin 2),
      ‖exampleMap (x + h) - exampleMap x -
          (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (exampleJacMat x)) h‖ ≤
        (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    intro h
    have hc0 : (exampleMap (x + h) - exampleMap x -
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (exampleJacMat x)) h) 0 =
        (1 / 4 : ℝ) * (h 1) ^ 2 := by
      simp [exampleMap, exampleJacMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
      ring
    have hc1 : (exampleMap (x + h) - exampleMap x -
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (exampleJacMat x)) h) 1 =
        (1 / 4 : ℝ) * (h 0) ^ 2 := by
      simp [exampleMap, exampleJacMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
      ring
    have hnorm_sq :
        ‖exampleMap (x + h) - exampleMap x -
            (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (exampleJacMat x)) h‖ ^ 2 ≤
          ((1 / 2 : ℝ) * ‖h‖ ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hc0, hc1]
      have hh_sq : ‖h‖ ^ 2 = (h 0) ^ 2 + (h 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hh_sq]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ((h 0) ^ 2), sq_nonneg ((h 1) ^ 2),
        sq_nonneg ((h 0) ^ 2 - (h 1) ^ 2)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨2 * c, by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  calc ‖exampleMap (x + h) - exampleMap x -
          (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (exampleJacMat x)) h‖
      ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := hbound h
    _ = ((1 / 2 : ℝ) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        have hhalf : (1 / 2 : ℝ) * ‖h‖ ≤ c := by linarith
        exact mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)

private lemma abs_coord_le_norm2 (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |v i| ≤ ‖v‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma two_dim_bilip_quad {a b u0 u1 : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1)
    (h0_low : a - (1 / 2 : ℝ) * b ≤ u0) (h1_low : 2 * b - (1 / 2 : ℝ) * a ≤ u1)
    (h0_up : u0 ≤ a + (1 / 2 : ℝ) * b) (h1_up : u1 ≤ 2 * b + (1 / 2 : ℝ) * a) :
    ((1 / 3 : ℝ) ^ 2) * (a ^ 2 + b ^ 2) ≤ u0 ^ 2 + u1 ^ 2 ∧
      u0 ^ 2 + u1 ^ 2 ≤ 3 ^ 2 * (a ^ 2 + b ^ 2) := by
  refine ⟨?_, ?_⟩
  · rcases le_total (a - (1 / 2 : ℝ) * b) 0 with hneg0 | hpos0 <;>
      rcases le_total (2 * b - (1 / 2 : ℝ) * a) 0 with hneg1 | hpos1
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [ha0, hb0]
      nlinarith [sq_nonneg u0, sq_nonneg u1]
    · have hsq1 : (2 * b - (1 / 2 : ℝ) * a) ^ 2 ≤ u1 ^ 2 :=
        (sq_le_sq₀ hpos1 hu1).mpr h1_low
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg u0]
    · have hsq0 : (a - (1 / 2 : ℝ) * b) ^ 2 ≤ u0 ^ 2 :=
        (sq_le_sq₀ hpos0 hu0).mpr h0_low
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg u1]
    · have hsq0 : (a - (1 / 2 : ℝ) * b) ^ 2 ≤ u0 ^ 2 :=
        (sq_le_sq₀ hpos0 hu0).mpr h0_low
      have hsq1 : (2 * b - (1 / 2 : ℝ) * a) ^ 2 ≤ u1 ^ 2 :=
        (sq_le_sq₀ hpos1 hu1).mpr h1_low
      nlinarith [sq_nonneg (41 * a - 54 * b), sq_nonneg b]
  · have hsq0 : u0 ^ 2 ≤ (a + (1 / 2 : ℝ) * b) ^ 2 :=
      (sq_le_sq₀ hu0 (by linarith)).mpr h0_up
    have hsq1 : u1 ^ 2 ≤ (2 * b + (1 / 2 : ℝ) * a) ^ 2 :=
      (sq_le_sq₀ hu1 (by linarith)).mpr h1_up
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b)]

private noncomputable def exampleB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (11 / 10 : ℝ) else 0) else (if j = 0 then 0 else 1 / 2)

private noncomputable def exampleJ0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (1 : ℝ) else 0) else (if j = 0 then 0 else 2)

private noncomputable def exampleJinv0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (1 : ℝ) else 0) else (if j = 0 then 0 else 1 / 2)

private noncomputable def exampleX0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 10000 : ℝ), 0]

private lemma exampleMap_fderiv (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ exampleMap y =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (exampleJacMat y) :=
  (exampleMap_hasFDerivAt y).fderiv

private lemma exampleMap_jacInv_eq : jacInvMatrix exampleMap 0 = exampleJinv0 := by
  have hJ0_eq : exampleJacMat 0 = exampleJ0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [exampleJacMat, exampleJ0]
  have hJ0_mul : exampleJ0 * exampleJinv0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleJ0, exampleJinv0, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
  have hJinv0_mul : exampleJinv0 * exampleJ0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleJ0, exampleJinv0, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
  have hJ_unit : IsUnit (fderiv ℝ exampleMap 0) := by
    rw [exampleMap_fderiv 0, hJ0_eq]
    exact ⟨⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) exampleJ0,
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) exampleJinv0,
      by rw [← map_mul, hJ0_mul, map_one],
      by rw [← map_mul, hJinv0_mul, map_one]⟩, rfl⟩
  have hclm : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix exampleMap 0) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) exampleJinv0 := by
    calc Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix exampleMap 0)
        = (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix exampleMap 0) *
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) exampleJ0) *
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) exampleJinv0 := by
            rw [mul_assoc, ← map_mul, hJ0_mul, map_one, mul_one]
      _ = 1 * Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) exampleJinv0 := by
            congr 1
            rw [← hJ0_eq, ← exampleMap_fderiv 0]
            exact jacInvMatrix_comp_fderiv hJ_unit
      _ = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) exampleJinv0 := one_mul _
  exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).injective hclm

private lemma exampleMap_regular : IsBoostConvRegular exampleMap Set.univ 0 1 := by
  have hJ0_eq : exampleJacMat 0 = exampleJ0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [exampleJacMat, exampleJ0]
  have hJ0_mul : exampleJ0 * exampleJinv0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleJ0, exampleJinv0, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
  have hJinv0_mul : exampleJinv0 * exampleJ0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exampleJ0, exampleJinv0, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
  have hJ_unit : IsUnit (fderiv ℝ exampleMap 0) := by
    rw [exampleMap_fderiv 0, hJ0_eq]
    exact ⟨⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) exampleJ0,
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) exampleJinv0,
      by rw [← map_mul, hJ0_mul, map_one],
      by rw [← map_mul, hJinv0_mul, map_one]⟩, rfl⟩
  refine (isBoostConvRegular_def exampleMap Set.univ 0 1).mpr
    ⟨isOpen_univ, convex_univ, Set.mem_univ 0, ?_,
      fun y _ ↦ (exampleMap_hasFDerivAt y).differentiableAt, hJ_unit, zero_le_one, ?_⟩
  · apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [exampleMap]
  · intro y _
    rw [exampleMap_fderiv y, exampleMap_fderiv 0, ← map_sub, sub_zero, one_mul]
    calc ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (exampleJacMat y - exampleJacMat 0)‖
        ≤ (exampleJacMat y - exampleJacMat 0).frobNorm := opNorm_toEuclideanCLM_le_frobNorm _
      _ ≤ ‖y‖ := by
          refine (sq_le_sq₀ (PaperLib.Matrix.frobNorm_nonneg _) (norm_nonneg _)).mp ?_
          rw [PaperLib.Matrix.frobNorm_sq_eq_sum_sq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp [exampleJacMat, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

private lemma exampleMap_bilip :
    ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (1 / 3 : ℝ) * ‖y - z‖ ≤ ‖exampleMap y - exampleMap z‖ ∧
        ‖exampleMap y - exampleMap z‖ ≤ 3 * ‖y - z‖ := by
  intro y hy z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hy hz
  have hy0 : |y 0| ≤ 1 := le_trans (abs_coord_le_norm2 y 0) hy
  have hy1 : |y 1| ≤ 1 := le_trans (abs_coord_le_norm2 y 1) hy
  have hz0 : |z 0| ≤ 1 := le_trans (abs_coord_le_norm2 z 0) hz
  have hz1 : |z 1| ≤ 1 := le_trans (abs_coord_le_norm2 z 1) hz
  have hs0 : |y 0 + z 0| ≤ 2 := le_trans (abs_add_le _ _) (by linarith)
  have hs1 : |y 1 + z 1| ≤ 2 := le_trans (abs_add_le _ _) (by linarith)
  let a : ℝ := |y 0 - z 0|
  let b : ℝ := |y 1 - z 1|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hdiff_sq : ‖y - z‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [a, b, Real.norm_eq_abs]
  have hc0 : |(exampleMap y - exampleMap z) 0| =
      |(y 0 - z 0) + (1 / 4 : ℝ) * (y 1 + z 1) * (y 1 - z 1)| := by
    congr 1
    simp [exampleMap]
    ring
  have hc1 : |(exampleMap y - exampleMap z) 1| =
      |2 * (y 1 - z 1) + (1 / 4 : ℝ) * (y 0 + z 0) * (y 0 - z 0)| := by
    congr 1
    simp [exampleMap]
    ring
  have hq_pos : (0 : ℝ) < 1 / 4 := by norm_num
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have h0_upper : |(exampleMap y - exampleMap z) 0| ≤ a + (1 / 2 : ℝ) * b := by
    rw [hc0]
    calc |(y 0 - z 0) + (1 / 4 : ℝ) * (y 1 + z 1) * (y 1 - z 1)|
        ≤ |y 0 - z 0| + |(1 / 4 : ℝ) * (y 1 + z 1) * (y 1 - z 1)| := abs_add_le _ _
      _ = a + (1 / 4 : ℝ) * |y 1 + z 1| * b := by
          rw [abs_mul, abs_mul, abs_of_pos hq_pos]
      _ ≤ a + (1 / 4 : ℝ) * 2 * b := by gcongr
      _ = a + (1 / 2 : ℝ) * b := by ring
  have h1_upper : |(exampleMap y - exampleMap z) 1| ≤ 2 * b + (1 / 2 : ℝ) * a := by
    rw [hc1]
    calc |2 * (y 1 - z 1) + (1 / 4 : ℝ) * (y 0 + z 0) * (y 0 - z 0)|
        ≤ |2 * (y 1 - z 1)| + |(1 / 4 : ℝ) * (y 0 + z 0) * (y 0 - z 0)| := abs_add_le _ _
      _ = 2 * b + (1 / 4 : ℝ) * |y 0 + z 0| * a := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos h2_pos, abs_of_pos hq_pos]
      _ ≤ 2 * b + (1 / 4 : ℝ) * 2 * a := by gcongr
      _ = 2 * b + (1 / 2 : ℝ) * a := by ring
  have h0_lower : a - (1 / 2 : ℝ) * b ≤ |(exampleMap y - exampleMap z) 0| := by
    rw [hc0]
    have htri : |y 0 - z 0| ≤ |(y 0 - z 0) + (1 / 4 : ℝ) * (y 1 + z 1) * (y 1 - z 1)| +
        |(1 / 4 : ℝ) * (y 1 + z 1) * (y 1 - z 1)| := by
      simpa using abs_sub_le ((y 0 - z 0) + (1 / 4 : ℝ) * (y 1 + z 1) * (y 1 - z 1)) 0
        ((1 / 4 : ℝ) * (y 1 + z 1) * (y 1 - z 1))
    have hprod : |(1 / 4 : ℝ) * (y 1 + z 1) * (y 1 - z 1)| ≤ (1 / 2 : ℝ) * b := by
      rw [abs_mul, abs_mul, abs_of_pos hq_pos]
      calc (1 / 4 : ℝ) * |y 1 + z 1| * b ≤ (1 / 4 : ℝ) * 2 * b := by gcongr
        _ = (1 / 2 : ℝ) * b := by ring
    linarith
  have h1_lower : 2 * b - (1 / 2 : ℝ) * a ≤ |(exampleMap y - exampleMap z) 1| := by
    rw [hc1]
    have htri : |2 * (y 1 - z 1)| ≤
        |2 * (y 1 - z 1) + (1 / 4 : ℝ) * (y 0 + z 0) * (y 0 - z 0)| +
          |(1 / 4 : ℝ) * (y 0 + z 0) * (y 0 - z 0)| := by
      simpa using abs_sub_le (2 * (y 1 - z 1) + (1 / 4 : ℝ) * (y 0 + z 0) * (y 0 - z 0)) 0
        ((1 / 4 : ℝ) * (y 0 + z 0) * (y 0 - z 0))
    have h2b : |2 * (y 1 - z 1)| = 2 * b := by
      rw [abs_mul, abs_of_pos h2_pos]
    have hprod : |(1 / 4 : ℝ) * (y 0 + z 0) * (y 0 - z 0)| ≤ (1 / 2 : ℝ) * a := by
      rw [abs_mul, abs_mul, abs_of_pos hq_pos]
      calc (1 / 4 : ℝ) * |y 0 + z 0| * a ≤ (1 / 4 : ℝ) * 2 * a := by gcongr
        _ = (1 / 2 : ℝ) * a := by ring
    linarith
  have hF_sq : ‖exampleMap y - exampleMap z‖ ^ 2 =
      |(exampleMap y - exampleMap z) 0| ^ 2 + |(exampleMap y - exampleMap z) 1| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hquad := two_dim_bilip_quad ha hb (abs_nonneg _) (abs_nonneg _)
    h0_lower h1_lower h0_upper h1_upper
  refine ⟨(sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_,
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  · rw [mul_pow, hdiff_sq, hF_sq]
    exact hquad.1
  · rw [mul_pow, hdiff_sq, hF_sq]
    exact hquad.2

private lemma exampleMap_jacInv_opNorm :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix exampleMap 0)‖ ≤ 1 := by
  rw [exampleMap_jacInv_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [exampleJinv0, Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, Matrix.of_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v 1)]

private lemma exampleB_sub_jacInv_opNorm :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (exampleB - jacInvMatrix exampleMap 0)‖ ≤
      1 / 10 := by
  rw [exampleMap_jacInv_eq]
  calc ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (exampleB - exampleJinv0)‖
      ≤ (exampleB - exampleJinv0).frobNorm := opNorm_toEuclideanCLM_le_frobNorm _
    _ ≤ 1 / 10 := by
        refine (sq_le_sq₀ (PaperLib.Matrix.frobNorm_nonneg _) (by positivity)).mp ?_
        rw [PaperLib.Matrix.frobNorm_sq_eq_sum_sq, Fin.sum_univ_two]
        simp [exampleB, exampleJinv0, Fin.sum_univ_two]
        norm_num

private lemma exampleB_ne_jacInv : exampleB ≠ jacInvMatrix exampleMap 0 := by
  intro hEq
  rw [exampleMap_jacInv_eq] at hEq
  have h00 := congrFun (congrFun hEq 0) 0
  simp [exampleB, exampleJinv0] at h00
  norm_num at h00

private lemma exampleX0_ne_zero : exampleX0 ≠ 0 := by
  intro h0
  have h00 := congrFun (congrArg (WithLp.ofLp (p := 2)) h0) 0
  simp [exampleX0] at h00

private lemma exampleX0_norm_le : ‖exampleX0‖ ≤ 1 / 10000 := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [exampleX0]

private lemma exampleRun_activeCount_one :
    (robustBoostConvRun exampleMap exampleB 2 (1 / 2) exampleX0 1).activeCount = 1 := by
  let x₁ := exampleX0 + exampleB.toEuclideanLin (residual exampleMap exampleX0)
  have hx₁0 : x₁ 0 = -1 / 100000 := by
    simp [x₁, exampleX0, exampleB, exampleMap, residual_def, toLpLin_apply,
      Matrix.vecHead, Matrix.vecTail, Fin.isValue]
    norm_num
  have hx₁1 : x₁ 1 = -1 / 800000000 := by
    simp [x₁, exampleX0, exampleB, exampleMap, residual_def, toLpLin_apply,
      Matrix.vecHead, Matrix.vecTail, Fin.isValue]
    norm_num
  have hx₁_ne : x₁ ≠ exampleX0 := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [hx₁0] at h0
    simp [exampleX0] at h0
    norm_num at h0
  have hx₀_ball : exampleX0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans exampleX0_norm_le (by norm_num)
  have hx₁_ball : x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx₁0, hx₁1]
    norm_num
  have hbilip_low := (exampleMap_bilip x₁ hx₁_ball exampleX0 hx₀_ball).1
  have hnorm_pos : 0 < ‖x₁ - exampleX0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₁_ne)
  have hF_pos : 0 < ‖exampleMap x₁ - exampleMap exampleX0‖ :=
    lt_of_lt_of_le (mul_pos (by norm_num) hnorm_pos) hbilip_low
  have hF_ne : exampleMap x₁ ≠ exampleMap exampleX0 :=
    sub_ne_zero.mp (norm_pos_iff.mp hF_pos)
  have hres_ne : residual exampleMap exampleX0 ≠ residual exampleMap x₁ := by
    intro heq
    apply hF_ne
    have hneg : -exampleMap exampleX0 = -exampleMap x₁ := heq
    exact (neg_inj.mp hneg).symm
  exact (robustBoostConvRun_one_of_ne exampleMap exampleB (by decide : 0 < 2)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) exampleX0 hres_ne).1

private lemma example_contraction_const_le :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix exampleMap 0)‖ * 1 * (1 / 10000) +
      (1 / 10 + (‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix exampleMap 0)‖ *
        1 * 3) * barKappa (1 / 2 : ℝ) 2 * (1 / 10000) * alphaConst 2) * 3 ≤
      3649 / 10000 := by
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hbar : barKappa (1 / 2 : ℝ) 2 ≤ 24 := by
    rw [barKappa_eq_mul_sqrt]
    calc (2 : ℝ) * Real.sqrt 2 * (1 / 2 : ℝ)⁻¹ * (1 + (1 / 2 : ℝ)⁻¹) ^ (2 - 1)
        ≤ (2 : ℝ) * 2 * (1 / 2 : ℝ)⁻¹ * (1 + (1 / 2 : ℝ)⁻¹) ^ (2 - 1) := by gcongr
      _ = 24 := by norm_num
  have halpha2 : alphaConst 2 ≤ 3 := by
    refine (sq_le_sq₀ (alphaConst_nonneg 2) (by positivity)).mp ?_
    rw [alphaConst_sq]
    norm_num
  have hJinv_norm := exampleMap_jacInv_opNorm
  have hbar_nonneg : 0 ≤ barKappa (1 / 2 : ℝ) 2 := barKappa_nonneg (by norm_num) 2
  have halpha_nonneg : 0 ≤ alphaConst 2 := alphaConst_nonneg 2
  calc ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix exampleMap 0)‖ * 1 * (1 / 10000) +
        (1 / 10 + (‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix exampleMap 0)‖ *
          1 * 3) * barKappa (1 / 2 : ℝ) 2 * (1 / 10000) * alphaConst 2) * 3
      ≤ 1 * 1 * (1 / 10000) + (1 / 10 + (1 * 1 * 3) * 24 * (1 / 10000) * 3) * 3 := by gcongr
    _ = 3649 / 10000 := by norm_num

/-- Concrete non-vacuity witness for `IsBoostConvRegular`, `IsStabilizedIterates`, and
`theorem_conv` using the real `robustBoostConvRun` trajectory on the 2D nonlinear
system `F(x₀, x₁) = (x₀ + (1/4) x₁², 2 x₁ + (1/4) x₀²)` with `xStar = 0`, `L = 1 > 0`,
`B = diag(11/10, 1/2) ≠ J_*⁻¹`, `x₀ = (1/10000, 0) ≠ 0`, `N = 2`, `τ = 1/2`, `ε = 1/10000`,
`δ = 1/10`, `κ = 1`, `ρ = 3`, and active column acceptance `1 ≤ d 1`. -/
theorem theorem_conv_nonvacuous_example :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (E : Set (EuclideanSpace ℝ (Fin 2))) (xStar : EuclideanSpace ℝ (Fin 2))
      (B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (d : ℕ → ℕ) (idx : ∀ m, Fin (d m) → ℕ)
      (Q : ∀ m, Matrix (Fin 2) (Fin (d m)) ℝ) (R : ∀ m, Matrix (Fin (d m)) (Fin (d m)) ℝ)
      (L κ ρ ε δ τ : ℝ) (N : ℕ),
      0 < N ∧ τ ∈ Set.Ioo (0 : ℝ) 1 ∧
        0 < L ∧ 0 < κ ∧ 0 < ρ ∧ 0 < ε ∧ 0 < δ ∧
        B ≠ jacInvMatrix F xStar ∧ x 0 ≠ xStar ∧ 1 ≤ d 1 ∧
        IsBoostConvRegular F E xStar L ∧
        Metric.closedBall xStar κ ⊆ E ∧
        (∀ y ∈ Metric.closedBall xStar κ, ∀ z ∈ Metric.closedBall xStar κ,
          (1 / ρ) * ‖y - z‖ ≤ ‖F y - F z‖ ∧ ‖F y - F z‖ ≤ ρ * ‖y - z‖) ∧
        IsStabilizedIterates F B N τ x d idx Q R ∧
        ε ≤ κ ∧ ‖x 0 - xStar‖ ≤ ε ∧
        ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (B - jacInvMatrix F xStar)‖ ≤ δ ∧
        ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ε +
          (δ + (‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix F xStar)‖ * L * ρ) *
            barKappa τ N * ε * alphaConst N) * ρ < 1 := by
  let s := robustBoostConvRun exampleMap exampleB 2 (1 / 2) exampleX0
  refine ⟨exampleMap, Set.univ, 0, exampleB,
    fun m ↦ (s m).x, fun m ↦ (s m).activeCount, fun m ↦ (s m).activeIdx,
    fun m ↦ (s m).Q, fun m ↦ (s m).R,
    1, 1, 3, 1 / 10000, 1 / 10, 1 / 2, 2,
    by decide, by norm_num, by positivity, by positivity, by positivity, by positivity,
      by positivity,
    exampleB_ne_jacInv, ?_, ?_, exampleMap_regular, Set.subset_univ _, exampleMap_bilip,
    robustBoostConvRun_isStabilizedIterates exampleMap exampleB
      (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 1 / 2) exampleX0,
    by norm_num, ?_, exampleB_sub_jacInv_opNorm,
    lt_of_le_of_lt example_contraction_const_le (by norm_num)⟩
  · simpa [s, robustBoostConvRun_zero] using exampleX0_ne_zero
  · exact le_of_eq exampleRun_activeCount_one.symm
  · simpa [s, robustBoostConvRun_zero] using exampleX0_norm_le

/-- Concrete contraction and nonsingularity theorem for stabilized `BoostConv`
(`robustBoostConvRun`) on the 2D nonlinear system from `theorem_conv_nonvacuous_example`:
applying `theorem_conv` and `robustBoostConvRun_isUnit_B` to
`s := robustBoostConvRun F B 2 (1 / 2) x₀` yields `IsUnit B`, `B ≠ J_*⁻¹`, `x₀ ≠ 0`,
`(s 1).activeCount = 1`, `‖I - B J_*‖ ≤ (1 / 10) * 3`, and linear contraction
`‖(s (m + 1)).x‖ ≤ (1 / 2) * ‖(s m).x‖` inside `Metric.closedBall 0 (1 / 10000)` for all `m`. -/
theorem robustBoostConvRun_nonvacuous_contraction :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0 + (1 / 4 : ℝ) * (x 1) ^ 2, 2 * x 1 + (1 / 4 : ℝ) * (x 0) ^ 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (11 / 10 : ℝ) else 0) else (if j = 0 then 0 else 1 / 2)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 10000 : ℝ), 0]
    let s := robustBoostConvRun F B 2 (1 / 2) x₀
    IsUnit B ∧ B ≠ jacInvMatrix F 0 ∧ (s 0).x ≠ 0 ∧ (s 1).activeCount = 1 ∧
      ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) B * fderiv ℝ F 0‖ ≤ (1 / 10 : ℝ) * 3 ∧
      ∀ m : ℕ,
        (s (m + 1)).x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 10000) ∧
          ‖(s (m + 1)).x‖ ≤ (1 / 2 : ℝ) * ‖(s m).x‖ ∧
          ‖(s (m + 1)).x‖ ≤ (1 / 2 : ℝ) ^ (m + 1) * ‖x₀‖ := by
  intro F B x₀ s
  have hcontr :
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix exampleMap 0)‖ * 1 *
          (1 / 10000) +
        (1 / 10 + (‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix exampleMap 0)‖ *
          1 * 3) * barKappa (1 / 2 : ℝ) 2 * (1 / 10000) * alphaConst 2) * 3 < 1 :=
    lt_of_le_of_lt example_contraction_const_le (by norm_num)
  have hJ_norm : ‖fderiv ℝ exampleMap 0‖ ≤ 3 :=
    opNorm_fderiv_le_of_bilipschitz exampleMap_regular zero_lt_one (by norm_num)
      fun y hy z hz ↦ (exampleMap_bilip y hy z hz).2
  have hunit := robustBoostConvRun_isUnit_B exampleMap_regular (by norm_num : (0 : ℝ) ≤ 3)
    hJ_norm (by norm_num : (0 : ℝ) < 1 / 10000) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exampleB_sub_jacInv_opNorm hcontr
  have hconv := theorem_conv exampleMap_regular (Set.subset_univ _) (by norm_num : (0 : ℝ) < 3)
    exampleMap_bilip (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (robustBoostConvRun_isStabilizedIterates exampleMap exampleB (by decide : 0 < 2)
      (by norm_num : (0 : ℝ) < 1 / 2) exampleX0)
    (by norm_num : (0 : ℝ) < 1 / 10000) (by norm_num : (1 / 10000 : ℝ) ≤ 1)
    (by simpa [robustBoostConvRun_zero] using exampleX0_norm_le)
    exampleB_sub_jacInv_opNorm hcontr
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ico
      (‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix exampleMap 0)‖ * 1 *
          (1 / 10000) +
        (1 / 10 + (‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (jacInvMatrix exampleMap 0)‖ *
          1 * 3) * barKappa (1 / 2 : ℝ) 2 * (1 / 10000) * alphaConst 2) * 3) 1 :=
    ⟨le_trans example_contraction_const_le (by norm_num), by norm_num⟩
  have hseq := hconv.2 (1 / 2) hhalf
  refine ⟨hunit.2, exampleB_ne_jacInv, ?_, exampleRun_activeCount_one, hunit.1, fun m ↦ ?_⟩
  · dsimp only [s]
    rw [robustBoostConvRun_zero]
    exact exampleX0_ne_zero
  · rcases hseq m with ⟨hm_ball, _, hm_step, hm_pow⟩
    refine ⟨hm_ball, ?_, ?_⟩
    · rw [sub_zero, sub_zero] at hm_step
      exact hm_step
    · rw [sub_zero, sub_zero, robustBoostConvRun_zero] at hm_pow
      exact hm_pow

end Papers.arxiv_2603_20749
