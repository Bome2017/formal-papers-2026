module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Budhraja, Aditya Gangrade, Alex
   Olshevsky, Venkatesh Saligrama, "Data Deletion Can Help in Adaptive RL", arXiv:2605.00298
   (v1), https://arxiv.org/abs/2605.00298v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00298.Counterexamples
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2605_00298.BeneficialDeletion
import Papers.arxiv_2605_00298.RidgeRegression

/-!
# Joint Non-Vacuity and Empirical Distribution-Mismatch Necessity (`arXiv:2605.00298v1`)

Concrete `d = 2, N = 2` intended-domain joint non-vacuity witnesses for Theorem 1
(`beneficial_deletion`) and Corollary 2 (`corollary_ridge_beneficial_deletion`), alongside formal
necessity of train-test distribution mismatch in Section VI of Budhraja, Gangrade, Olshevsky, and
Saligrama, *Data Deletion Can Help in Adaptive RL* (`arXiv:2605.00298v1`), formalized under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_00298.nonVacLoss`, `nonVacReg`, `nonVacSample`, `nonVacTestDist`:
  concrete `d = 2, N = 2` pseudo-Huber loss, squared-norm regularizer, distinct training sample,
  and two-point test probability measure on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2605_00298.smoothLoss_nonVacLoss`,
  `Papers.arxiv_2605_00298.smoothRegularizer_nonVacReg`,
  `Papers.arxiv_2605_00298.allSamplesStronglyConvex_nonVac`,
  `Papers.arxiv_2605_00298.nonVac_beneficial_condition`,
  `Papers.arxiv_2605_00298.nonVac_expectedDeletedTestLoss_lt`: joint satisfaction of all
  hypotheses of `beneficial_deletion` (`33 / 80000 < 3 / 2564`) and strict improvement in expected
  test risk upon single-example deletion.
* `Papers.arxiv_2605_00298.ridgeExample_expectedDeletedTestLoss_lt`,
  `Papers.arxiv_2605_00298.nonVacRidgeFeatures`,
  `Papers.arxiv_2605_00298.nonVacRidge_expectedDeletedTestLoss_lt`: joint satisfaction of all
  hypotheses of `corollary_ridge_beneficial_deletion` on `d = 2, N = 2` ridge-regression instances
  (including orthogonal distinct features with Gram matrix `I_2`).
* `Papers.arxiv_2605_00298.empiricalMeasure`, `testRisk_empiricalMeasure`,
  `deletionDescentScalar_nonpos_of_empiricalMeasure`,
  `deletionDescentScalar_neg_of_empiricalMeasure`,
  `deletionDescentScalar_neg_of_empirical_grad_close`: impossibility of positive deletion descent
  (`D ≤ 0` and `D < 0`) when the test distribution equals the empirical sample measure or when
  the test risk gradient is sufficiently close to the empirical loss gradient.

## Source correspondence

* Section VI Theorem `thm:main` (`root.tex:731-741`):
  `nonVacLoss`–`nonVac_expectedDeletedTestLoss_lt`.
* Section VI ridge Corollary 2 (`root.tex:797-806`):
  `ridgeExample_expectedDeletedTestLoss_lt`, `nonVacRidgeFeatures`,
  `nonVacRidge_expectedDeletedTestLoss_lt`.
* Section VI distribution-shift remark (`root.tex:769`): `empiricalMeasure`,
  `testRisk_empiricalMeasure`, `deletionDescentScalar_nonpos_of_empiricalMeasure`,
  `deletionDescentScalar_neg_of_empiricalMeasure`,
  `deletionDescentScalar_neg_of_empirical_grad_close`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_00298

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

/-! ### Concrete `d = 2, N = 2` Joint Non-Vacuity Witness for Theorem 1 -/

/-- Separable two-dimensional pseudo-Huber loss
`ℓ(w; z) := (1 / 20) (√(1 + (w_0 - z_0)²) + √(1 + (w_1 - z_1)²))` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nonVacLoss (w z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 20 : ℝ) * (√(1 + (w 0 - z 0) ^ 2) + √(1 + (w 1 - z 1) ^ 2))

theorem nonVacLoss_def :
    nonVacLoss = fun w z : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 20 : ℝ) * (√(1 + (w 0 - z 0) ^ 2) + √(1 + (w 1 - z 1) ^ 2)) := by rfl

@[simp]
theorem nonVacLoss_apply (w z : EuclideanSpace ℝ (Fin 2)) :
    nonVacLoss w z = (1 / 20 : ℝ) * (√(1 + (w 0 - z 0) ^ 2) + √(1 + (w 1 - z 1) ^ 2)) := by rfl

/-- Squared Euclidean norm regularizer `R(w) := ‖w‖²` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nonVacReg (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖w‖ ^ 2

theorem nonVacReg_def :
    nonVacReg = fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2 := by rfl

@[simp]
theorem nonVacReg_apply (w : EuclideanSpace ℝ (Fin 2)) :
    nonVacReg w = ‖w‖ ^ 2 := by rfl

/-- Non-degenerate two-point training sample `S(0) = (39/50, 1)`, `S(1) = (39/50, -1)` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nonVacSample : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => (39 / 50 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
      EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1
  | 1 => (39 / 50 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 -
      EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1

@[simp]
theorem nonVacSample_zero :
    nonVacSample 0 = (39 / 50 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
      EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1 := by rfl

@[simp]
theorem nonVacSample_one :
    nonVacSample 1 = (39 / 50 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 -
      EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1 := by rfl

/-- The two training points in `nonVacSample` are distinct (`S 0 ≠ S 1`). -/
theorem nonVacSample_zero_ne_one : nonVacSample 0 ≠ nonVacSample 1 := by
  intro h
  have h1 : (nonVacSample 0) 1 = (nonVacSample 1) 1 := congrArg (fun v ↦ v 1) h
  simp [nonVacSample_zero, nonVacSample_one] at h1
  norm_num at h1

private noncomputable def nonVacTestAtom0 : EuclideanSpace ℝ (Fin 2) :=
  (-391 / 300 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
    EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1

private noncomputable def nonVacTestAtom1 : EuclideanSpace ℝ (Fin 2) :=
  (-391 / 300 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 -
    EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1

/-- Two-point shifted test distribution
`P_test = (1 / 2) δ_{(-391/300, 1)} + (1 / 2) δ_{(-391/300, -1)}` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nonVacTestDist : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ENNReal) • Measure.dirac nonVacTestAtom0 +
    (1 / 2 : ENNReal) • Measure.dirac nonVacTestAtom1

theorem nonVacTestDist_def :
    nonVacTestDist =
      (1 / 2 : ENNReal) • Measure.dirac ((-391 / 300 : ℝ) •
          EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
          EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1) +
        (1 / 2 : ENNReal) • Measure.dirac ((-391 / 300 : ℝ) •
          EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 -
          EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1) := by rfl

@[simp]
theorem nonVacTestDist_apply (s : Set (EuclideanSpace ℝ (Fin 2))) :
    nonVacTestDist s =
      (1 / 2 : ENNReal) * Measure.dirac ((-391 / 300 : ℝ) •
          EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
          EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1) s +
        (1 / 2 : ENNReal) * Measure.dirac ((-391 / 300 : ℝ) •
          EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 -
          EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1) s := by
  simp [nonVacTestDist_def, smul_apply, smul_eq_mul]

/-- `nonVacTestDist` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsProbabilityMeasureNonVacTestDist : IsProbabilityMeasure nonVacTestDist where
  measure_univ := by
    simp only [nonVacTestDist_apply, measure_univ, mul_one]
    exact ENNReal.add_halves 1

private noncomputable def phi (x : ℝ) : ℝ := √(1 + x ^ 2)
private noncomputable def phi1 (x : ℝ) : ℝ := x / √(1 + x ^ 2)
private noncomputable def phi2 (x : ℝ) : ℝ := ((1 + x ^ 2) * √(1 + x ^ 2))⁻¹
private noncomputable def phi3 (x : ℝ) : ℝ := -(3 * x) / ((1 + x ^ 2) ^ 2 * √(1 + x ^ 2))

private theorem one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity
private theorem sqrt_one_add_sq_pos (x : ℝ) : 0 < √(1 + x ^ 2) :=
  Real.sqrt_pos.mpr (one_add_sq_pos x)

private theorem one_le_sqrt_one_add_sq (x : ℝ) : 1 ≤ √(1 + x ^ 2) := by
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ √(1 + x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)

private theorem abs_le_sqrt_one_add_sq (x : ℝ) : |x| ≤ √(1 + x ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)

private theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (phi1 x) x := by
  have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x) using 1; ring
  have hsq : HasDerivAt (fun y : ℝ ↦ √(1 + y ^ 2)) ((2 * x) / (2 * √(1 + x ^ 2))) x :=
    hpoly.sqrt (one_add_sq_pos x).ne'
  have heq : ((2 * x) / (2 * √(1 + x ^ 2))) = phi1 x := by
    have hne : √(1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
    dsimp [phi1]; field_simp
  exact heq ▸ hsq

private theorem hasDerivAt_phi1 (x : ℝ) : HasDerivAt phi1 (phi2 x) x := by
  have hne_s : √(1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  have hquot := (hasDerivAt_id x).div (hasDerivAt_phi x) hne_s
  have heq_f : id / phi = phi1 := by ext y; rfl
  have heq_d : (1 * phi x - id x * phi1 x) / phi x ^ 2 = phi2 x := by
    dsimp [phi2, phi1, phi]
    have hsq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (one_add_sq_pos x).le
    have hne_p : 1 + x ^ 2 ≠ 0 := (one_add_sq_pos x).ne'
    field_simp; nlinarith [hsq]
  rw [heq_f, heq_d] at hquot; exact hquot

private theorem hasDerivAt_phi2 (x : ℝ) : HasDerivAt phi2 (phi3 x) x := by
  have hne_s : √(1 + x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos x).ne'
  have hne_p : 1 + x ^ 2 ≠ 0 := (one_add_sq_pos x).ne'
  have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x) using 1; ring
  have hprod : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) * phi y)
      (2 * x * phi x + (1 + x ^ 2) * phi1 x) x := hpoly.mul (hasDerivAt_phi x)
  have hinv : HasDerivAt (fun y : ℝ ↦ ((1 + y ^ 2) * phi y)⁻¹)
      (-(2 * x * phi x + (1 + x ^ 2) * phi1 x) / ((1 + x ^ 2) * phi x) ^ 2) x :=
    hprod.inv (mul_ne_zero hne_p hne_s)
  have heq_f : (fun y : ℝ ↦ ((1 + y ^ 2) * phi y)⁻¹) = phi2 := rfl
  have heq_d : -(2 * x * phi x + (1 + x ^ 2) * phi1 x) /
      ((1 + x ^ 2) * phi x) ^ 2 = phi3 x := by
    dsimp [phi3, phi1, phi]
    have hsq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (one_add_sq_pos x).le
    field_simp
    calc -(x * (2 * √(1 + x ^ 2) ^ 2 + (1 + x ^ 2)))
        = -(x * (2 * (1 + x ^ 2) + (1 + x ^ 2))) := by rw [hsq]
      _ = -(x * (1 + x ^ 2) * 3) := by ring
      _ = -(x * √(1 + x ^ 2) ^ 2 * 3) := by rw [hsq]
  rw [heq_f, heq_d] at hinv; exact hinv

private theorem abs_phi1_le (x : ℝ) : |phi1 x| ≤ 1 := by
  rw [phi1, abs_div, abs_of_pos (sqrt_one_add_sq_pos x)]
  exact div_le_one_of_le₀ (abs_le_sqrt_one_add_sq x) (sqrt_one_add_sq_pos x).le

private theorem phi2_pos (x : ℝ) : 0 < phi2 x :=
  inv_pos.mpr (mul_pos (one_add_sq_pos x) (sqrt_one_add_sq_pos x))

private theorem phi2_le_one (x : ℝ) : phi2 x ≤ 1 :=
  inv_le_one_of_one_le₀
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_sqrt_one_add_sq x))

private theorem abs_phi3_le (x : ℝ) : |phi3 x| ≤ 3 := by
  rw [phi3, abs_div, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  have hden_pos : 0 < (1 + x ^ 2) ^ 2 * √(1 + x ^ 2) :=
    mul_pos (pow_pos (one_add_sq_pos x) 2) (sqrt_one_add_sq_pos x)
  rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have h1 : 1 ≤ (1 + x ^ 2) ^ 2 := one_le_pow₀ (by nlinarith)
  have h2 : |x| ≤ √(1 + x ^ 2) := abs_le_sqrt_one_add_sq x
  nlinarith

private theorem phi2_lipschitz (x y : ℝ) : |phi2 x - phi2 y| ≤ 3 * |x - y| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun r _ ↦ (hasDerivAt_phi2 r).differentiableAt)
    (fun r _ ↦ by rw [(hasDerivAt_phi2 r).deriv, Real.norm_eq_abs]; exact abs_phi3_le r)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

private theorem contDiff_phi : ContDiff ℝ 2 phi :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x ↦ (one_add_sq_pos x).ne'

private theorem hasFDerivAt_coord_sub (k : Fin 2) (z w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u k - z k)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k) w :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).hasFDerivAt.sub_const (z k)

private theorem gradient_nonVacLoss (w z : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun u ↦ nonVacLoss u z) w =
      ((1 / 20 : ℝ) * phi1 (w 0 - z 0)) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
        ((1 / 20 : ℝ) * phi1 (w 1 - z 1)) • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have h0 : HasFDerivAt (fun u ↦ phi (u 0 - z 0)) (phi1 (w 0 - z 0) • p0) w := by
    refine ((hasDerivAt_phi (w 0 - z 0)).comp_hasFDerivAt w
      (hasFDerivAt_coord_sub 0 z w)).congr_fderiv ?_
    ext v; simp [p0, smul_eq_mul]
  have h1 : HasFDerivAt (fun u ↦ phi (u 1 - z 1)) (phi1 (w 1 - z 1) • p1) w := by
    refine ((hasDerivAt_phi (w 1 - z 1)).comp_hasFDerivAt w
      (hasFDerivAt_coord_sub 1 z w)).congr_fderiv ?_
    ext v; simp [p1, smul_eq_mul]
  have htot : HasFDerivAt (fun u ↦ nonVacLoss u z)
      ((1 / 20 : ℝ) • (phi1 (w 0 - z 0) • p0 + phi1 (w 1 - z 1) • p1)) w := by
    simpa [nonVacLoss_def, phi] using (h0.add h1).const_mul (1 / 20 : ℝ)
  apply ext_inner_right ℝ
  intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, htot.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, EuclideanSpace.coe_proj, p0, p1,
    inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left, starRingEnd_apply,
    star_one]
  ring

private noncomputable def diagOp2 (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  a • ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight
      (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1)) +
    b • ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
      (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1))

@[simp]
private theorem diagOp2_apply (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    diagOp2 a b v = (a * v 0) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
      (b * v 1) • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1 := by
  simp [diagOp2, smul_smul]

private theorem inner_diagOp2 (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪diagOp2 a b v, v⟫ = a * (v 0) ^ 2 + b * (v 1) ^ 2 := by
  rw [diagOp2_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp only [starRingEnd_apply, star_one]; ring

private theorem opNorm_diagOp2_le (a b : ℝ) : ‖diagOp2 a b‖ ≤ max |a| |b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (abs_nonneg a)) fun v ↦ ?_
  have hsq : ‖diagOp2 a b v‖ ^ 2 ≤ (max |a| |b| * ‖v‖) ^ 2 := by
    have hlhs : ‖diagOp2 a b v‖ ^ 2 = (a * v 0) ^ 2 + (b * v 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [diagOp2_apply]
    have hrhs : (max |a| |b| * ‖v‖) ^ 2 = (max |a| |b|) ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have ha : (a * v 0) ^ 2 ≤ (max |a| |b|) ^ 2 * (v 0) ^ 2 := by
      rw [mul_pow, ← sq_abs a]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg a) (le_max_left _ _) 2) (sq_nonneg _)
    have hb : (b * v 1) ^ 2 ≤ (max |a| |b|) ^ 2 * (v 1) ^ 2 := by
      rw [mul_pow, ← sq_abs b]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg b) (le_max_right _ _) 2) (sq_nonneg _)
    rw [hlhs, hrhs]; nlinarith [ha, hb]
  exact le_of_sq_le_sq hsq (mul_nonneg (le_max_of_le_left (abs_nonneg a)) (norm_nonneg v))

private theorem diagOp2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    diagOp2 a₁ b₁ - diagOp2 a₂ b₂ = diagOp2 (a₁ - a₂) (b₁ - b₂) := by
  ext v j; fin_cases j <;> simp [diagOp2_apply] <;> ring

private theorem hessianOp_nonVacLoss (w z : EuclideanSpace ℝ (Fin 2)) :
    hessianOp (fun u ↦ nonVacLoss u z) w =
      diagOp2 ((1 / 20 : ℝ) * phi2 (w 0 - z 0)) ((1 / 20 : ℝ) * phi2 (w 1 - z 1)) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  have hgrad : gradient (fun u ↦ nonVacLoss u z) = fun u ↦
      ((1 / 20 : ℝ) * phi1 (u 0 - z 0)) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
        ((1 / 20 : ℝ) * phi1 (u 1 - z 1)) • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1 := by
    funext u; exact gradient_nonVacLoss u z
  have h0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦
        ((1 / 20 : ℝ) * phi1 (u 0 - z 0)) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1)
      (((1 / 20 : ℝ) * phi2 (w 0 - z 0)) •
        p0.smulRight (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1)) w := by
    have hsc : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 20 : ℝ) * phi1 (u 0 - z 0))
        (((1 / 20 : ℝ) * phi2 (w 0 - z 0)) • p0) w := by
      refine (((hasDerivAt_phi1 (w 0 - z 0)).const_mul (1 / 20 : ℝ)).comp_hasFDerivAt w
        (hasFDerivAt_coord_sub 0 z w)).congr_fderiv ?_
      ext v; simp [p0, smul_eq_mul]
    refine (hsc.smul_const (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    ext j; fin_cases j <;> simp [p0, smul_smul, mul_comm]
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦
        ((1 / 20 : ℝ) * phi1 (u 1 - z 1)) • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1)
      (((1 / 20 : ℝ) * phi2 (w 1 - z 1)) •
        p1.smulRight (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1)) w := by
    have hsc : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (1 / 20 : ℝ) * phi1 (u 1 - z 1))
        (((1 / 20 : ℝ) * phi2 (w 1 - z 1)) • p1) w := by
      refine (((hasDerivAt_phi1 (w 1 - z 1)).const_mul (1 / 20 : ℝ)).comp_hasFDerivAt w
        (hasFDerivAt_coord_sub 1 z w)).congr_fderiv ?_
      ext v; simp [p1, smul_eq_mul]
    refine (hsc.smul_const (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    ext j; fin_cases j <;> simp [p1, smul_smul, mul_comm]
  rw [hessianOp_apply_eq_fderiv, hgrad]
  change fderiv ℝ
      ((fun u : EuclideanSpace ℝ (Fin 2) ↦
          ((1 / 20 : ℝ) * phi1 (u 0 - z 0)) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1) +
        (fun u : EuclideanSpace ℝ (Fin 2) ↦
          ((1 / 20 : ℝ) * phi1 (u 1 - z 1)) • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1)) w =
    diagOp2 ((1 / 20 : ℝ) * phi2 (w 0 - z 0)) ((1 / 20 : ℝ) * phi2 (w 1 - z 1))
  rw [(h0.add h1).fderiv]; rfl

/-- `nonVacLoss` satisfies `SmoothLoss nonVacLoss (1 / 10) (1 / 20) (3 / 20)`. -/
theorem smoothLoss_nonVacLoss :
    SmoothLoss nonVacLoss (1 / 10) (1 / 20) (3 / 20) where
  contDiff z := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
    have h0 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ phi (w 0 - z 0)) :=
      contDiff_phi.comp (p0.contDiff.sub contDiff_const)
    have h1 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ phi (w 1 - z 1)) :=
      contDiff_phi.comp (p1.contDiff.sub contDiff_const)
    simpa [nonVacLoss_def, phi] using contDiff_const.mul (h0.add h1)
  grad_norm_le w z := by
    rw [gradient_nonVacLoss]
    have hsq : ‖((1 / 20 : ℝ) * phi1 (w 0 - z 0)) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 +
        ((1 / 20 : ℝ) * phi1 (w 1 - z 1)) • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1‖ ^ 2 ≤
          (1 / 10 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue,
        one_ne_zero, zero_ne_one, ite_false, mul_zero, add_zero, zero_add, ite_true, mul_one]
      have h0 : ((1 / 20 : ℝ) * phi1 (w 0 - z 0)) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
        rw [mul_pow, ← sq_abs (phi1 _)]
        nlinarith [pow_le_pow_left₀ (abs_nonneg _) (abs_phi1_le (w 0 - z 0)) 2]
      have h1 : ((1 / 20 : ℝ) * phi1 (w 1 - z 1)) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
        rw [mul_pow, ← sq_abs (phi1 _)]
        nlinarith [pow_le_pow_left₀ (abs_nonneg _) (abs_phi1_le (w 1 - z 1)) 2]
      nlinarith
    exact le_of_sq_le_sq hsq (by norm_num)
  hessian_norm_le w z := by
    rw [hessianOp_nonVacLoss]
    refine (opNorm_diagOp2_le _ _).trans (max_le ?_ ?_)
    · rw [abs_of_pos (mul_pos (by norm_num) (phi2_pos _))]; linarith [phi2_le_one (w 0 - z 0)]
    · rw [abs_of_pos (mul_pos (by norm_num) (phi2_pos _))]; linarith [phi2_le_one (w 1 - z 1)]
  hessian_lipschitz w v z := by
    rw [hessianOp_nonVacLoss, hessianOp_nonVacLoss, diagOp2_sub]
    refine (opNorm_diagOp2_le _ _).trans (max_le ?_ ?_)
    · have hc0 : |w 0 - v 0| ≤ ‖w - v‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (w - v) 0
      calc |(1 / 20 : ℝ) * phi2 (w 0 - z 0) - (1 / 20 : ℝ) * phi2 (v 0 - z 0)|
          = (1 / 20 : ℝ) * |phi2 (w 0 - z 0) - phi2 (v 0 - z 0)| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
        _ ≤ (1 / 20 : ℝ) * (3 * |(w 0 - z 0) - (v 0 - z 0)|) :=
            mul_le_mul_of_nonneg_left (phi2_lipschitz _ _) (by norm_num)
        _ = (3 / 20 : ℝ) * |w 0 - v 0| := by ring_nf
        _ ≤ (3 / 20 : ℝ) * ‖w - v‖ := mul_le_mul_of_nonneg_left hc0 (by norm_num)
    · have hc1 : |w 1 - v 1| ≤ ‖w - v‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (w - v) 1
      calc |(1 / 20 : ℝ) * phi2 (w 1 - z 1) - (1 / 20 : ℝ) * phi2 (v 1 - z 1)|
          = (1 / 20 : ℝ) * |phi2 (w 1 - z 1) - phi2 (v 1 - z 1)| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
        _ ≤ (1 / 20 : ℝ) * (3 * |(w 1 - z 1) - (v 1 - z 1)|) :=
            mul_le_mul_of_nonneg_left (phi2_lipschitz _ _) (by norm_num)
        _ = (3 / 20 : ℝ) * |w 1 - v 1| := by ring_nf
        _ ≤ (3 / 20 : ℝ) * ‖w - v‖ := mul_le_mul_of_nonneg_left hc1 (by norm_num)
  β_nonneg := by norm_num

private theorem contDiff_nonVacReg : ContDiff ℝ 2 nonVacReg := by
  have heq : nonVacReg = fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪w, w⟫ := by
    funext w; rw [nonVacReg_apply, real_inner_self_eq_norm_sq]
  rw [heq]; exact contDiff_id.inner ℝ contDiff_id

private theorem gradient_nonVacReg (w : EuclideanSpace ℝ (Fin 2)) :
    gradient nonVacReg w = (2 : ℝ) • w := by
  have h1 : nonVacReg = fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪u, u⟫ := by
    funext u; rw [nonVacReg_apply, real_inner_self_eq_norm_sq]
  have hfderiv : HasFDerivAt nonVacReg ((2 : ℝ) • innerSL ℝ w) w := by
    rw [h1]
    refine ((hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [innerSL_apply_apply, real_inner_comm, two_mul]
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply, hfderiv.fderiv]
  simp [innerSL_apply_apply, real_inner_smul_left]

private theorem hessianOp_nonVacReg (w : EuclideanSpace ℝ (Fin 2)) :
    hessianOp nonVacReg w = (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hgrad : gradient nonVacReg = fun u ↦ (2 : ℝ) • u := funext gradient_nonVacReg
  rw [hessianOp_apply_eq_fderiv, hgrad]
  exact ((hasFDerivAt_id w).const_smul (2 : ℝ)).fderiv

/-- `nonVacReg` satisfies `SmoothRegularizer nonVacReg 2 0`. -/
theorem smoothRegularizer_nonVacReg : SmoothRegularizer nonVacReg 2 0 where
  contDiff := contDiff_nonVacReg
  hessian_norm_le w := by
    rw [hessianOp_nonVacReg w, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    calc 2 * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖
        ≤ 2 * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)
      _ = 2 := mul_one 2
  hessian_lipschitz w v := by
    rw [hessianOp_nonVacReg w, hessianOp_nonVacReg v, sub_self, norm_zero, zero_mul]
  β_R_nonneg := le_rfl

/-- Every finite sample objective for `(nonVacLoss, nonVacReg, λ = 1)` is `2`-strongly convex. -/
theorem allSamplesStronglyConvex_nonVac :
    AllSamplesStronglyConvex nonVacLoss nonVacReg 1 2 := by
  rw [allSamplesStronglyConvex_iff]; intro m S'; rw [isStronglyConvexHessian_iff]; intro w v
  rw [hessianOp_empiricalObjective smoothLoss_nonVacLoss smoothRegularizer_nonVacReg 1 S' w,
    add_apply, sum_apply, smul_apply, one_smul, inner_add_left]
  have hloss_nn : 0 ≤ ⟪∑ i : Fin m, hessianOp (fun u ↦ nonVacLoss u (S' i)) w v, v⟫ := by
    rw [sum_inner]; refine Finset.sum_nonneg fun i _ ↦ ?_; rw [hessianOp_nonVacLoss, inner_diagOp2]
    have h0 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)
      (phi2_pos (w 0 - S' i 0)).le) (sq_nonneg (v 0))
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)
      (phi2_pos (w 1 - S' i 1)).le) (sq_nonneg (v 1))
    linarith
  have hreg : ⟪hessianOp nonVacReg w v, v⟫ = 2 * ‖v‖ ^ 2 := by
    rw [hessianOp_nonVacReg w, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  linarith

private noncomputable def nonVacW : EuclideanSpace ℝ (Fin 2) :=
  (3 / 100 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1

private theorem phi1_neg (x : ℝ) : phi1 (-x) = -phi1 x := by simp [phi1, neg_div]

private theorem phi1_neg_three_fourths : phi1 (-3 / 4) = -3 / 5 := by
  rw [phi1]
  have hsq : √(1 + (-3 / 4 : ℝ) ^ 2) = 5 / 4 := by
    rw [show (1 + (-3 / 4 : ℝ) ^ 2) = (5 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]; norm_num

private theorem phi1_four_thirds : phi1 (4 / 3) = 4 / 5 := by
  rw [phi1]
  have hsq : √(1 + (4 / 3 : ℝ) ^ 2) = 5 / 3 := by
    rw [show (1 + (4 / 3 : ℝ) ^ 2) = (5 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]; norm_num

private theorem phi2_neg_three_fourths : phi2 (-3 / 4) = 64 / 125 := by
  rw [phi2]
  have hsq : √(1 + (-3 / 4 : ℝ) ^ 2) = 5 / 4 := by
    rw [show (1 + (-3 / 4 : ℝ) ^ 2) = (5 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]; norm_num

/-- Exact full-sample ERM minimizer `ŵ = (3 / 100) e_0` for
`(nonVacLoss, nonVacReg, 1, nonVacSample)`. -/
theorem fullMinimizer_nonVac :
    fullMinimizer nonVacLoss nonVacReg 1 nonVacSample =
      (3 / 100 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 := by
  change fullMinimizer nonVacLoss nonVacReg 1 nonVacSample = nonVacW
  symm
  rw [fullMinimizer_def, eq_globalMinimizer_iff_gradient_eq_zero
    (contDiff_empiricalObjective smoothLoss_nonVacLoss smoothRegularizer_nonVacReg 1 nonVacSample)
    ((allSamplesStronglyConvex_iff _ _ _ _).mp allSamplesStronglyConvex_nonVac 2 nonVacSample)
    (by norm_num),
    gradient_empiricalObjective smoothLoss_nonVacLoss smoothRegularizer_nonVacReg 1 nonVacSample,
    Fin.sum_univ_two, gradient_nonVacLoss, gradient_nonVacLoss, gradient_nonVacReg]
  have h00 : nonVacW 0 - nonVacSample 0 0 = -3 / 4 := by simp [nonVacW, nonVacSample_zero]; norm_num
  have h01 : nonVacW 1 - nonVacSample 0 1 = -1 := by simp [nonVacW, nonVacSample_zero]
  have h10 : nonVacW 0 - nonVacSample 1 0 = -3 / 4 := by simp [nonVacW, nonVacSample_one]; norm_num
  have h11 : nonVacW 1 - nonVacSample 1 1 = 1 := by simp [nonVacW, nonVacSample_one]
  rw [h00, h01, h10, h11, phi1_neg_three_fourths, show (-1 : ℝ) = -(1 : ℝ) by ring, phi1_neg]
  ext j; fin_cases j
  · simp [nonVacW]; norm_num
  · simp [nonVacW]

private theorem integrable_nonVacTestDist (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Integrable g nonVacTestDist := by
  rw [nonVacTestDist_def]
  have h0 := (integrable_dirac (by simp) : Integrable g (Measure.dirac nonVacTestAtom0))
  have h1 := (integrable_dirac (by simp) : Integrable g (Measure.dirac nonVacTestAtom1))
  exact (h0.smul_measure (by norm_num)).add_measure (h1.smul_measure (by norm_num))

private theorem integral_nonVacTestDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ z, g z ∂nonVacTestDist =
      (1 / 2 : ℝ) • g nonVacTestAtom0 + (1 / 2 : ℝ) • g nonVacTestAtom1 := by
  have h0 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac nonVacTestAtom0) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h1 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac nonVacTestAtom1) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  change ∫ z, g z ∂((1 / 2 : ENNReal) • Measure.dirac nonVacTestAtom0 +
    (1 / 2 : ENNReal) • Measure.dirac nonVacTestAtom1) = _
  rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

/-- Every parameter `w` makes `nonVacLoss w ·` integrable under `nonVacTestDist`. -/
theorem integrable_nonVacLoss (w : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun z ↦ nonVacLoss w z) nonVacTestDist := integrable_nonVacTestDist _

private theorem gradient_testRisk_nonVac_at_w :
    gradient (testRisk nonVacLoss nonVacTestDist) nonVacW =
      (1 / 25 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 := by
  rw [gradient_testRisk smoothLoss_nonVacLoss integrable_nonVacLoss nonVacW,
    integral_nonVacTestDist, gradient_nonVacLoss, gradient_nonVacLoss]
  have h00 : nonVacW 0 - nonVacTestAtom0 0 = 4 / 3 := by simp [nonVacW, nonVacTestAtom0]; norm_num
  have h01 : nonVacW 1 - nonVacTestAtom0 1 = -1 := by simp [nonVacW, nonVacTestAtom0]
  have h10 : nonVacW 0 - nonVacTestAtom1 0 = 4 / 3 := by simp [nonVacW, nonVacTestAtom1]; norm_num
  have h11 : nonVacW 1 - nonVacTestAtom1 1 = 1 := by simp [nonVacW, nonVacTestAtom1]
  rw [h00, h01, h10, h11, phi1_four_thirds, show (-1 : ℝ) = -(1 : ℝ) by ring, phi1_neg]
  ext j; fin_cases j
  · simp; norm_num
  · simp

private theorem hessianOp_nonVac_at_w_single0 :
    hessianOp (empiricalObjective nonVacLoss nonVacReg 1 nonVacSample) nonVacW
        (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1) =
      (1282 / 625 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 := by
  rw [hessianOp_empiricalObjective smoothLoss_nonVacLoss smoothRegularizer_nonVacReg
    1 nonVacSample nonVacW, add_apply, sum_apply, Fin.sum_univ_two,
    hessianOp_nonVacLoss, hessianOp_nonVacLoss, hessianOp_nonVacReg, one_smul,
    smul_apply, ContinuousLinearMap.id_apply]
  have h00 : nonVacW 0 - nonVacSample 0 0 = -3 / 4 := by simp [nonVacW, nonVacSample_zero]; norm_num
  have h10 : nonVacW 0 - nonVacSample 1 0 = -3 / 4 := by simp [nonVacW, nonVacSample_one]; norm_num
  rw [h00, h10, phi2_neg_three_fourths]
  ext j; fin_cases j
  · simp [diagOp2_apply]; norm_num
  · simp [diagOp2_apply]

/-- Exact value `D = 3 / 2564` of the deletion descent scalar for the `d = 2, N = 2` instance. -/
theorem deletionDescentScalar_nonVac :
    deletionDescentScalar nonVacLoss nonVacReg nonVacTestDist 1 nonVacSample = 3 / 2564 := by
  rw [deletionDescentScalar_eq_inner_gradient_regularizer (by norm_num) (by norm_num)
    smoothLoss_nonVacLoss smoothRegularizer_nonVacReg allSamplesStronglyConvex_nonVac nonVacSample,
    fullMinimizer_nonVac]
  change ⟪gradient (testRisk nonVacLoss nonVacTestDist) nonVacW,
      hessianInv (empiricalObjective nonVacLoss nonVacReg 1 nonVacSample) nonVacW
        (gradient nonVacReg nonVacW)⟫ = 3 / 2564
  rw [gradient_testRisk_nonVac_at_w, gradient_nonVacReg]
  have hgradR : (2 : ℝ) • nonVacW =
      (3 / 50 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 := by
    simp [nonVacW, smul_smul]; norm_num
  have hH0 : hessianOp (empiricalObjective nonVacLoss nonVacReg 1 nonVacSample) nonVacW
      ((75 / 2564 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1) =
      (3 / 50 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 := by
    rw [map_smul, hessianOp_nonVac_at_w_single0, smul_smul]; norm_num
  have hSC := (allSamplesStronglyConvex_iff _ _ _ _).mp allSamplesStronglyConvex_nonVac 2
    nonVacSample
  have hinv : hessianInv (empiricalObjective nonVacLoss nonVacReg 1 nonVacSample) nonVacW
      ((2 : ℝ) • nonVacW) = (75 / 2564 : ℝ) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 := by
    rw [hgradR, ← hH0]; exact hessianInv_hessianOp hSC (by norm_num) nonVacW _
  rw [hinv, real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left]
  simp; norm_num

/-- Exact strict dominance inequality `C N / 2 < λ D` (`33 / 80000 < 3 / 2564`) for the concrete
`d = 2, N = 2` instance. -/
theorem nonVac_beneficial_condition :
    curvatureBoundConst 2 (1 / 10) (1 / 20) (3 / 20) 0 1 2 * (2 : ℝ) / 2 <
      1 * deletionDescentScalar nonVacLoss nonVacReg nonVacTestDist 1 nonVacSample := by
  rw [curvatureBoundConst_def, deletionDescentScalar_nonVac]; norm_num

/-- All hypotheses of `beneficial_deletion` (`thm:main`) hold jointly on the non-degenerate
`d = 2, N = 2` instance, yielding strict expected test-risk improvement upon deleting a random
training point. -/
theorem nonVac_expectedDeletedTestLoss_lt :
    expectedDeletedTestLoss nonVacLoss nonVacReg nonVacTestDist 1 nonVacSample <
      testRisk nonVacLoss nonVacTestDist (fullMinimizer nonVacLoss nonVacReg 1 nonVacSample) :=
  beneficial_deletion (by norm_num) (by norm_num) (by norm_num)
    smoothLoss_nonVacLoss smoothRegularizer_nonVacReg allSamplesStronglyConvex_nonVac
    integrable_nonVacLoss nonVac_beneficial_condition

/-! ### Empirical Measure and Necessity of Train-Test Distribution Mismatch -/

/-- Empirical probability measure `(1 / N) ∑_{i=1}^N δ_{z_i}` associated with a sample
`S : Fin N → Z`. -/
noncomputable def empiricalMeasure {N : ℕ} {Z : Type*} [MeasurableSpace Z] (S : Fin N → Z) :
    Measure Z :=
  (N : ENNReal)⁻¹ • ∑ i : Fin N, Measure.dirac (S i)

theorem empiricalMeasure_def {N : ℕ} {Z : Type*} [MeasurableSpace Z] (S : Fin N → Z) :
    empiricalMeasure S = (N : ENNReal)⁻¹ • ∑ i : Fin N, Measure.dirac (S i) := by rfl

@[simp]
theorem empiricalMeasure_apply {N : ℕ} {Z : Type*} [MeasurableSpace Z] (S : Fin N → Z)
    (s : Set Z) :
    empiricalMeasure S s = (N : ENNReal)⁻¹ * ∑ i : Fin N, Measure.dirac (S i) s := by
  simp [empiricalMeasure_def, smul_apply, sum_apply, smul_eq_mul]

/-- When `N > 0`, `empiricalMeasure S` is a genuine probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure {N : ℕ} {Z : Type*} [MeasurableSpace Z]
    (hN : 0 < N) (S : Fin N → Z) :
    IsProbabilityMeasure (empiricalMeasure S) := by
  refine ⟨?_⟩
  rw [empiricalMeasure_apply]
  have huniv : ∑ i : Fin N, Measure.dirac (S i) Set.univ = (N : ENNReal) := by simp
  rw [huniv, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN.ne') (ENNReal.natCast_ne_top N)]

/-- The test risk under the empirical measure `empiricalMeasure S` equals the sample average
`(1 / N) ∑_{i=1}^N ℓ(w; z_i)`. -/
theorem testRisk_empiricalMeasure {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (S : Fin N → Z)
    (w : EuclideanSpace ℝ (Fin d)) :
    testRisk ℓ (empiricalMeasure S) w = (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ w (S i) := by
  rw [testRisk_apply, empiricalMeasure_def, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun z ↦ ℓ w z) (Measure.dirac (S i)) := fun i _ ↦ integrable_dirac (by simp)
  rw [integral_finsetSum_measure hint]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_dirac (fun z ↦ ℓ w z) (S i)

private theorem inner_hessianInv_nonneg {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hSC : IsStronglyConvexHessian F α) (hα : 0 < α) (w v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪v, hessianInv F w v⟫ := by
  let u := hessianInv F w v
  have huv : hessianOp F w u = v := hessianOp_hessianInv hSC hα w v
  calc (0 : ℝ) ≤ α * ‖u‖ ^ 2 := mul_nonneg hα.le (sq_nonneg ‖u‖)
    _ ≤ ⟪hessianOp F w u, u⟫ := (isStronglyConvexHessian_iff _ _).mp hSC w u
    _ = ⟪v, hessianInv F w v⟫ := by rw [huv, real_inner_comm]

private theorem inner_hessianInv_pos {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hSC : IsStronglyConvexHessian F α) (hα : 0 < α)
    (w : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < ⟪v, hessianInv F w v⟫ := by
  let u := hessianInv F w v
  have huv : hessianOp F w u = v := hessianOp_hessianInv hSC hα w v
  have hu_ne : u ≠ 0 := by intro hu; rw [hu, map_zero] at huv; exact hv huv.symm
  calc 0 < α * ‖u‖ ^ 2 := mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))
    _ ≤ ⟪hessianOp F w u, u⟫ := (isStronglyConvexHessian_iff _ _).mp hSC w u
    _ = ⟪v, hessianInv F w v⟫ := by rw [huv, real_inner_comm]

private theorem gradient_testRisk_empiricalMeasure {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {G H β : ℝ}
    (hL : SmoothLoss ℓ G H β) (S : Fin N → Z) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (testRisk ℓ (empiricalMeasure S)) w =
      (N : ℝ)⁻¹ • ∑ i : Fin N, gradient (fun u ↦ ℓ u (S i)) w := by
  have heq : testRisk ℓ (empiricalMeasure S) =
      fun u ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ℓ u (S i) := funext (testRisk_empiricalMeasure ℓ S)
  rw [heq, gradient_const_mul_of_contDiff_two (N : ℝ)⁻¹
    (ContDiff.sum fun i _ ↦ hL.contDiff (S i)) w,
    gradient_finset_sum_of_contDiff_two Finset.univ (fun i _ ↦ hL.contDiff (S i)) w]

/-- If `P_test` equals the empirical measure `empiricalMeasure S`, then `D ≤ 0`, so the dominance
condition `C N / 2 < λ D` cannot hold for `C ≥ 0`. -/
theorem deletionDescentScalar_nonpos_of_empiricalMeasure {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {R : EuclideanSpace ℝ (Fin d) → ℝ} {G H β lam α : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hL : SmoothLoss ℓ G H β)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (S : Fin N → Z) :
    deletionDescentScalar ℓ R (empiricalMeasure S) lam S ≤ 0 := by
  let w_hat := fullMinimizer ℓ R lam S
  have hSC_emp : IsStronglyConvexHessian (empiricalObjective ℓ R lam S) α :=
    (allSamplesStronglyConvex_iff _ _ _ _).mp hSC N S
  let g := ∑ i : Fin N, gradient (fun u ↦ ℓ u (S i)) w_hat
  rw [deletionDescentScalar_def]
  change ⟪gradient (testRisk ℓ (empiricalMeasure S)) w_hat,
    hessianInv (empiricalObjective ℓ R lam S) w_hat ((-1 / lam) • g)⟫ ≤ 0
  rw [gradient_testRisk_empiricalMeasure hL S w_hat, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  have hquad : 0 ≤ ⟪g, hessianInv (empiricalObjective ℓ R lam S) w_hat g⟫ :=
    inner_hessianInv_nonneg hSC_emp hα w_hat g
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg N))
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num) hlam.le) hquad)

/-- If `P_test = empiricalMeasure S` and `∇L(ŵ) ≠ 0`, then `D < 0` strictly. -/
theorem deletionDescentScalar_neg_of_empiricalMeasure {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {R : EuclideanSpace ℝ (Fin d) → ℝ} {G H β lam α : ℝ}
    (hN : 0 < N) (hlam : 0 < lam) (hα : 0 < α) (hL : SmoothLoss ℓ G H β)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (S : Fin N → Z)
    (hgrad_ne : gradient (testRisk ℓ (empiricalMeasure S)) (fullMinimizer ℓ R lam S) ≠ 0) :
    deletionDescentScalar ℓ R (empiricalMeasure S) lam S < 0 := by
  let w_hat := fullMinimizer ℓ R lam S
  have hSC_emp : IsStronglyConvexHessian (empiricalObjective ℓ R lam S) α :=
    (allSamplesStronglyConvex_iff _ _ _ _).mp hSC N S
  have hgradL := gradient_testRisk_empiricalMeasure hL S w_hat
  let g := ∑ i : Fin N, gradient (fun u ↦ ℓ u (S i)) w_hat
  have hg_ne : g ≠ 0 := by
    intro hg0; apply hgrad_ne
    change gradient (testRisk ℓ (empiricalMeasure S)) w_hat = 0
    rw [hgradL]; change (N : ℝ)⁻¹ • g = 0; rw [hg0, smul_zero]
  rw [deletionDescentScalar_def]
  change ⟪gradient (testRisk ℓ (empiricalMeasure S)) w_hat,
    hessianInv (empiricalObjective ℓ R lam S) w_hat ((-1 / lam) • g)⟫ < 0
  rw [hgradL, map_smul, real_inner_smul_left, real_inner_smul_right]
  have hquad : 0 < ⟪g, hessianInv (empiricalObjective ℓ R lam S) w_hat g⟫ :=
    inner_hessianInv_pos hSC_emp hα w_hat hg_ne
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (Nat.cast_pos.mpr hN))
    (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hlam) hquad)

/-- Quantitative distribution-mismatch necessity: for any `P_test`, if the empirical sample gradient
`g_emp = (1 / N) ∑_i ∇ℓ(ŵ; z_i)` is sufficiently close to `g_pop = ∇L(ŵ)` in the sense that
`‖g_emp - g_pop‖ * ‖g_pop‖ < α * ⟪g_pop, H_0⁻¹ g_pop⟫`, then `D < 0` strictly. -/
theorem deletionDescentScalar_neg_of_empirical_grad_close {d N : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {P_test : Measure Z} {lam α : ℝ}
    (hN : 0 < N) (hlam : 0 < lam) (hα : 0 < α)
    (hSC : AllSamplesStronglyConvex ℓ R lam α) (S : Fin N → Z)
    (hclose :
      ‖(N : ℝ)⁻¹ • ∑ i : Fin N, gradient (fun u ↦ ℓ u (S i)) (fullMinimizer ℓ R lam S) -
          gradient (testRisk ℓ P_test) (fullMinimizer ℓ R lam S)‖ *
        ‖gradient (testRisk ℓ P_test) (fullMinimizer ℓ R lam S)‖ <
      α * ⟪gradient (testRisk ℓ P_test) (fullMinimizer ℓ R lam S),
        hessianInv (empiricalObjective ℓ R lam S) (fullMinimizer ℓ R lam S)
          (gradient (testRisk ℓ P_test) (fullMinimizer ℓ R lam S))⟫) :
    deletionDescentScalar ℓ R P_test lam S < 0 := by
  let w_hat := fullMinimizer ℓ R lam S
  let g_pop := gradient (testRisk ℓ P_test) w_hat
  let g_emp := (N : ℝ)⁻¹ • ∑ i : Fin N, gradient (fun u ↦ ℓ u (S i)) w_hat
  let H_inv := hessianInv (empiricalObjective ℓ R lam S) w_hat
  have hSC_emp : IsStronglyConvexHessian (empiricalObjective ℓ R lam S) α :=
    (allSamplesStronglyConvex_iff _ _ _ _).mp hSC N S
  have hnorm_inv : ‖H_inv‖ ≤ 1 / α := norm_hessianInv_le hSC_emp hα w_hat
  have hsum_eq : ∑ i : Fin N, gradient (fun u ↦ ℓ u (S i)) w_hat = (N : ℝ) • g_emp := by
    dsimp [g_emp]; rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]
  rw [deletionDescentScalar_def]
  change ⟪g_pop, H_inv ((-1 / lam) • ∑ i : Fin N, gradient (fun u ↦ ℓ u (S i)) w_hat)⟫ < 0
  rw [hsum_eq, map_smul, map_smul, real_inner_smul_right, real_inner_smul_right]
  have hpos_inner : 0 < ⟪g_pop, H_inv g_emp⟫ := by
    have hdiff : |⟪g_pop, H_inv (g_emp - g_pop)⟫| ≤
        (1 / α) * (‖g_emp - g_pop‖ * ‖g_pop‖) := by
      calc |⟪g_pop, H_inv (g_emp - g_pop)⟫|
          ≤ ‖g_pop‖ * ‖H_inv (g_emp - g_pop)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖g_pop‖ * (‖H_inv‖ * ‖g_emp - g_pop‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖g_pop‖ * ((1 / α) * ‖g_emp - g_pop‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hnorm_inv (norm_nonneg _)) (norm_nonneg _)
        _ = (1 / α) * (‖g_emp - g_pop‖ * ‖g_pop‖) := by ring
    have hlt_div : (1 / α) * (‖g_emp - g_pop‖ * ‖g_pop‖) < ⟪g_pop, H_inv g_pop⟫ := by
      rw [one_div_mul_eq_div, div_lt_iff₀ hα]
      simpa [mul_comm, g_emp, g_pop, H_inv, w_hat] using hclose
    have hdecomp : ⟪g_pop, H_inv g_emp⟫ =
        ⟪g_pop, H_inv g_pop⟫ + ⟪g_pop, H_inv (g_emp - g_pop)⟫ := by
      rw [← inner_add_right, ← map_add, add_sub_cancel]
    have habs_lo := (abs_le.mp hdiff).1
    linarith
  have hcoef : (-1 / lam) * (N : ℝ) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hlam) (Nat.cast_pos.mpr hN)
  rw [← mul_assoc]
  exact mul_neg_of_neg_of_pos hcoef hpos_inner

/-! ### Concrete `d = 2, N = 2` Joint Non-Vacuity Witnesses for Ridge Regression -/

/-- All hypotheses of `corollary_ridge_beneficial_deletion` hold jointly on the `d = 2, N = 2`
ridge-regression instance `(ridgeExampleFeatures, ridgeExampleTarget, ridgeExampleTestDist)`
with `R_feat = 1, k₁ = k₃ = 1 / 20, k₂ = 1 / 10, λ = 50, σ = 40`, yielding strict expected
improvement over `η ~ N(0, 40² I_2)` (in contrast to the deterministic increase at `η = 0`). -/
theorem ridgeExample_expectedDeletedTestLoss_lt :
    (∫ η : Fin 2 → ℝ,
        expectedDeletedTestLoss ridgeLoss ridgeRegularizer ridgeExampleTestDist 50
          (ridgeSample ridgeExampleFeatures ridgeExampleTarget η)
        ∂(ridgeNoiseMeasure 2 40)) <
      ∫ η : Fin 2 → ℝ,
        testRisk ridgeLoss ridgeExampleTestDist
          (fullMinimizer ridgeLoss ridgeRegularizer 50
            (ridgeSample ridgeExampleFeatures ridgeExampleTarget η))
        ∂(ridgeNoiseMeasure 2 40) := by
  have hcond := ridgeExample_parameter_conditions
  exact corollary_ridge_beneficial_deletion (by norm_num) ridgeExampleTarget_ne_zero
    isCleanIsotropicTestDist_ridgeExampleTestDist ridgeExampleFeatures
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcond.1
    norm_ridgeExampleFeatures hcond.2.1 hcond.2.2.1 hcond.2.2.2

/-- Distinct orthogonal unit-norm training features `x_0 = e_0`, `x_1 = e_1` in
`EuclideanSpace ℝ (Fin 2)` with full-rank Gram matrix `M = I_2`. -/
noncomputable def nonVacRidgeFeatures : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1
  | 1 => EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1

theorem nonVacRidgeFeatures_def :
    nonVacRidgeFeatures = fun i : Fin 2 ↦
      match i with
      | 0 => EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1
      | 1 => EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1 := by
  ext i j; fin_cases i <;> rfl

@[simp]
theorem nonVacRidgeFeatures_zero :
    nonVacRidgeFeatures 0 = EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 := by rfl

@[simp]
theorem nonVacRidgeFeatures_one :
    nonVacRidgeFeatures 1 = EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) 1 := by rfl

/-- The two feature vectors in `nonVacRidgeFeatures` are distinct (`x_0 ≠ x_1`). -/
theorem nonVacRidgeFeatures_zero_ne_one : nonVacRidgeFeatures 0 ≠ nonVacRidgeFeatures 1 := by
  intro h
  have h0 : (nonVacRidgeFeatures 0) 0 = (nonVacRidgeFeatures 1) 0 := congrArg (fun v ↦ v 0) h
  simp at h0

/-- Every feature vector in `nonVacRidgeFeatures` has unit Euclidean norm (`R_feat = 1`). -/
theorem norm_nonVacRidgeFeatures (i : Fin 2) : ‖nonVacRidgeFeatures i‖ = 1 := by
  fin_cases i <;> simp

/-- The Gram matrix of `nonVacRidgeFeatures` equals `I_2` and has maximum eigenvalue `1`. -/
theorem ridgeMaxEigenvalue_nonVacRidgeFeatures :
    ridgeMaxEigenvalue nonVacRidgeFeatures = 1 := by
  let hM := ridgeGramMatrix_isHermitian nonVacRidgeFeatures
  have hM_id : ∀ a b : Fin 2,
      ridgeGramMatrix nonVacRidgeFeatures a b = if a = b then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [ridgeGramMatrix_apply, Fin.sum_univ_two]
  have heig : ∀ j : Fin 2, hM.eigenvalues j = 1 := by
    intro j
    let u := hM.eigenvectorBasis j
    have hmv := hM.mulVec_eigenvectorBasis j
    have hu_ne : u ≠ 0 := hM.eigenvectorBasis.orthonormal.ne_zero j
    have hc : ∀ a : Fin 2, u a = hM.eigenvalues j * u a := fun a ↦ by
      have ha := congrFun hmv a
      fin_cases a
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM_id 0 0, hM_id 0 1] using ha
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM_id 1 0, hM_id 1 1] using ha
    by_cases hu0 : u 0 = 0
    · have hu1 : u 1 ≠ 0 := by
        intro hu1; apply hu_ne; ext k; fin_cases k <;> assumption
      have h := hc 1
      have h0 : (1 - hM.eigenvalues j) * u 1 = 0 := by linarith
      linarith [(mul_eq_zero.mp h0).resolve_right hu1]
    · have h := hc 0
      have h0 : (1 - hM.eigenvalues j) * u 0 = 0 := by linarith
      linarith [(mul_eq_zero.mp h0).resolve_right hu0]
  rw [ridgeMaxEigenvalue_def]
  simp_rw [show (ridgeGramMatrix_isHermitian nonVacRidgeFeatures).eigenvalues =
    fun _ : Fin 2 ↦ (1 : ℝ) from funext heig]
  exact Finset.sup'_const Finset.univ_nonempty (1 : ℝ)

/-- All hypotheses of `corollary_ridge_beneficial_deletion` hold jointly on the distinct-feature,
full-rank `d = 2, N = 2` ridge-regression instance (`x_0 = e_0 ≠ e_1 = x_1`, `M = I_2`,
`R_feat = 1, k₁ = k₃ = 1 / 20, k₂ = 1 / 10, λ = 50, σ = 40`). -/
theorem nonVacRidge_expectedDeletedTestLoss_lt :
    (∫ η : Fin 2 → ℝ,
        expectedDeletedTestLoss ridgeLoss ridgeRegularizer ridgeExampleTestDist 50
          (ridgeSample nonVacRidgeFeatures ridgeExampleTarget η)
        ∂(ridgeNoiseMeasure 2 40)) <
      ∫ η : Fin 2 → ℝ,
        testRisk ridgeLoss ridgeExampleTestDist
          (fullMinimizer ridgeLoss ridgeRegularizer 50
            (ridgeSample nonVacRidgeFeatures ridgeExampleTarget η))
        ∂(ridgeNoiseMeasure 2 40) := by
  have hcond := ridgeExample_parameter_conditions
  have hlo : max (ridgeMaxEigenvalue nonVacRidgeFeatures / ((1 / 20 : ℝ) * 1 ^ 2))
      (max (19 / (4 * (1 / 10 : ℝ))) √(3 / (4 * (1 / 10 : ℝ)))) < (50 : ℝ) / 1 ^ 2 := by
    rw [ridgeMaxEigenvalue_nonVacRidgeFeatures]
    simp only [max_lt_iff]
    refine ⟨by norm_num, by norm_num, ?_⟩
    have hsqrt : √(3 / (4 * (1 / 10 : ℝ))) < 50 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  exact corollary_ridge_beneficial_deletion (by norm_num) ridgeExampleTarget_ne_zero
    isCleanIsotropicTestDist_ridgeExampleTestDist nonVacRidgeFeatures
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcond.1
    norm_nonVacRidgeFeatures hlo hcond.2.2.1 hcond.2.2.2

end Papers.arxiv_2605_00298
