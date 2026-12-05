module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Zeyu Bian, Kaiyue Wen, Beining Wu,
   Siyu Chen, Tianhao Wang, Zhiyuan Li, "Towards Understanding Momentum Acceleration in
   River-Valley Loss Landscape", arXiv:2609.30957 (v1), https://arxiv.org/abs/2609.30957.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30957.Landscape3D
public import Papers.arxiv_2609_30957.RiverFlow

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# 3D Counterexample Vector-Field and Eigenvalue Estimates

This module establishes quantitative bounds on `loss3D`, `vd3D`, `hessianOp (loss3D μ)`, and
`projVecField (landscape3D μ hμ)` on `closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2`, along with
shared inequality helpers (`abs_sin_sub_le`, `abs_cos_sub_le`, `abs_sub_add`, `abs_sub_sub`),
supporting the Disproof #3 Jacobian-to-river counterexample in
`Papers/arxiv_2609_30957/Errata3DODE.lean` and `Papers/arxiv_2609_30957/Errata.lean`.
-/

public section

namespace Papers.arxiv_2609_30957

open Filter Metric Set
open scoped ContDiff RealInnerProductSpace Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Transverse Euclidean radius $\sqrt{w_0^2 + w_1^2}$ in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def rXY3D (w : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)

/-- Squared transverse radius `rXY3D w ^ 2 = w 0 ^ 2 + w 1 ^ 2`. -/
theorem rXY3D_sq (w : EuclideanSpace ℝ (Fin 3)) : rXY3D w ^ 2 = w 0 ^ 2 + w 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Basic nonnegativity and coordinate bounds for `rXY3D`. -/
theorem rXY3D_bounds (w : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ rXY3D w ∧ |w 0| ≤ rXY3D w ∧ |w 1| ≤ rXY3D w ∧ rXY3D w ≤ ‖w‖ := by
  have hsq : w 0 ^ 2 + w 1 ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; nlinarith [sq_nonneg (w 2)]
  have hc (x : ℝ) (hx : x ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2) : |x| ≤ rXY3D w :=
    (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp <| by
      rw [sq_abs, Real.sq_sqrt (by positivity)]; exact hx
  exact ⟨Real.sqrt_nonneg _, hc _ (le_add_of_nonneg_right (sq_nonneg _)),
    hc _ (le_add_of_nonneg_left (sq_nonneg _)), Real.sqrt_le_iff.mpr ⟨norm_nonneg w, hsq⟩⟩

/-- Coordinate absolute value is bounded by Euclidean norm in `EuclideanSpace ℝ (Fin 3)`. -/
theorem coord3D_abs_le_norm (w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |w i| ≤ ‖w‖ := by
  have hsq : w i ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    fin_cases i <;> dsimp <;> linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hsq)

/-- Any point in `closedBall (0 : Euc 3) 3` lies in `valley3D`. -/
theorem mem_valley3D_of_mem_closedBall3 {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3) : w ∈ valley3D := by
  rw [Metric.mem_closedBall, dist_zero_right] at hw; rw [mem_valley3D_iff]
  have hsq : w 0 ^ 2 + w 1 ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; linarith [sq_nonneg (w 2)]
  exact hsq.trans_lt (by nlinarith [norm_nonneg w])

/-- Numerical smallness `μ ≤ 1 / 1600000000` implied by `μ ≤ 200⁻¹ ^ 40`. -/
theorem mu3D_small {μ : ℝ} (hμ : μ ≤ (200 : ℝ)⁻¹ ^ 40) : μ ≤ 1 / 1600000000 :=
  hμ.trans ((pow_le_pow_of_le_one (by positivity) (by norm_num)
    (by norm_num : 4 ≤ 40)).trans (by norm_num))

/-- Sum of squares of coordinates of `vd3D μ w` equals `1`. -/
theorem vd3D_norm_sq (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    vd3D μ w 0 ^ 2 + vd3D μ w 1 ^ 2 + vd3D μ w 2 ^ 2 = 1 := by
  have h := congrArg (· ^ 2) (norm_vd3D μ w)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h; simpa using h

/-- Explicit coordinate formulas for `gradient (loss3D μ) w`. -/
theorem grad3D_coords (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    gradient (loss3D μ) w 0 = 4 * w 0 + μ * w 1 * Real.sin (w 2) ∧
    gradient (loss3D μ) w 1 = 2 * w 1 + μ * w 0 * Real.sin (w 2) ∧
    gradient (loss3D μ) w 2 = -1 + μ * w 0 * w 1 * Real.cos (w 2) := by
  have h := gradient_loss3D μ w; exact ⟨by rw [h]; rfl, by rw [h]; rfl, by rw [h]; rfl⟩

/-- Three-term subtraction triangle inequality. -/
theorem abs_tri3 (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| :=
  (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)

/-- Five-term alternating triangle inequality. -/
theorem abs_tri5 (a b c d e : ℝ) : |a + b - c - d - e| ≤ |a| + |b| + |c| + |d| + |e| :=
  (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)

/-- Three-term addition triangle inequality. -/
theorem abs_add3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

/-- 1-Lipschitz bound for `Real.sin`. -/
theorem abs_sin_sub_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y

/-- 1-Lipschitz bound for `Real.cos`. -/
theorem abs_cos_sub_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x y

/-- Product difference bound `|a' * b' - a * b| ≤ A * db + B * da`. -/
theorem abs_mul_sub_mul_le {a' a b' b A B da db : ℝ}
    (ha' : |a'| ≤ A) (hda : |a' - a| ≤ da) (hb : |b| ≤ B) (hdb : |b' - b| ≤ db) (hA : 0 ≤ A) :
    |a' * b' - a * b| ≤ A * db + B * da := by
  rw [show a' * b' - a * b = a' * (b' - b) + (a' - a) * b by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha' hdb (abs_nonneg _) hA)
    ((mul_le_mul hda hb (abs_nonneg _) ((abs_nonneg _).trans hda)).trans_eq (mul_comm da B))

/-- Triangle bound for `(a + b) - (c + d)`. -/
theorem abs_sub_add (a b c d : ℝ) : |(a + b) - (c + d)| ≤ |a - c| + |b - d| := by
  rw [show (a + b) - (c + d) = (a - c) + (b - d) by ring]; exact abs_add_le _ _

/-- Triangle bound for `(a - b) - (c - d)`. -/
theorem abs_sub_sub (a b c d : ℝ) : |(a - b) - (c - d)| ≤ |a - c| + |b - d| := by
  rw [show (a - b) - (c - d) = (a - c) - (b - d) by ring]; exact abs_sub _ _

/-- Coordinate product bound with `Real.sin (w 2)`. -/
theorem abs_x_sin_sub_le {w' w : EuclideanSpace ℝ (Fin 3)} {x' x rmax : ℝ}
    (hdx : |x' - x| ≤ rXY3D (w' - w)) (hx : |x| ≤ rmax) :
    |x' * Real.sin (w' 2) - x * Real.sin (w 2)| ≤ rXY3D (w' - w) + rmax * |w' 2 - w 2| := by
  rw [show x' * Real.sin (w' 2) - x * Real.sin (w 2) =
    Real.sin (w' 2) * x' - Real.sin (w 2) * x by ring]
  simpa [one_mul, mul_comm |w' 2 - w 2| rmax] using
    abs_mul_sub_mul_le (Real.abs_sin_le_one _) (abs_sin_sub_le _ _) hx hdx zero_le_one

/-- Coordinate product bound with `Real.cos (w 2)`. -/
theorem abs_x_cos_sub_le {w' w : EuclideanSpace ℝ (Fin 3)} {x' x rmax : ℝ}
    (hdx : |x' - x| ≤ rXY3D (w' - w)) (hx : |x| ≤ rmax) :
    |x' * Real.cos (w' 2) - x * Real.cos (w 2)| ≤ rXY3D (w' - w) + rmax * |w' 2 - w 2| := by
  rw [show x' * Real.cos (w' 2) - x * Real.cos (w 2) =
    Real.cos (w' 2) * x' - Real.cos (w 2) * x by ring]
  simpa [one_mul, mul_comm |w' 2 - w 2| rmax] using
    abs_mul_sub_mul_le (Real.abs_cos_le_one _) (abs_cos_sub_le _ _) hx hdx zero_le_one

/-- Mean-value integral bound against `C * exp (a * s)` on `[0, T]`. -/
theorem abs_sub_zero_le_exp_integral {f f' : ℝ → ℝ} {T C a : ℝ}
    (ha : a ≠ 0) (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hf' : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (f' s) (Ici s) s)
    (hbd : ∀ s ∈ Ico 0 T, |f' s| ≤ C * Real.exp (a * s)) :
    |f T - f 0| ≤ (C / a) * (Real.exp (a * T) - 1) := by
  let B : ℝ → ℝ := fun s ↦ (C / a) * (Real.exp (a * s) - 1)
  have hB : ∀ s : ℝ, HasDerivAt B (C * Real.exp (a * s)) s := fun s ↦ by
    have h1 := ((hasDerivAt_id' s).const_mul a).exp
    have h2 := (h1.sub (hasDerivAt_const s (1 : ℝ))).const_mul (C / a)
    refine h2.congr_deriv ?_
    simp only [mul_one, sub_zero]
    field_simp [ha]
  simpa [B, Real.norm_eq_abs] using
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (hf.sub continuousOn_const)
      (fun s hs ↦ (hf' s hs).sub_const (f 0)) (by simp [B]) hB
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using hbd s hs) ⟨hT, le_rfl⟩

private lemma toEucCLM_coord (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Euc 3) (i : Fin 3) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A v i = ∑ j, A i j * v j := by
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

/-- Diagonal `3 × 3` comparison matrix `diag(4, 2, 0)` on `EuclideanSpace ℝ (Fin 3)`. -/
private noncomputable def diag420 : Euc 3 →L[ℝ] Euc 3 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![4, 2, 0])

private lemma diag420_isSymmetric : (diag420 : Euc 3 →ₗ[ℝ] Euc 3).IsSymmetric := fun u v ↦ by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, ContinuousLinearMap.coe_coe, diag420,
    toEucCLM_coord, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma diag420_eigenvalues :
    diag420_isSymmetric.eigenvalues finrank_euclideanSpace_fin = ![4, 2, 0] :=
  diag420_isSymmetric.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin
    (EuclideanSpace.basisFun (Fin 3) ℝ)
    (fun i j hij ↦ by (fin_cases i <;> fin_cases j <;> simp_all); norm_num) fun i ↦ by
    ext j; fin_cases i <;> fin_cases j <;>
      simp [diag420, toEucCLM_coord, EuclideanSpace.basisFun_apply]

private lemma norm_toEucCLM_le_of_frob {A : Matrix (Fin 3) (Fin 3) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hF : ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2 ≤ B ^ 2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin 3, (Matrix.toEuclideanCLM (𝕜 := ℝ) A v i) ^ 2
      ≤ ∑ i : Fin 3, (∑ j : Fin 3, A i j ^ 2) * ∑ j : Fin 3, v j ^ 2 := Finset.sum_le_sum
        fun i _ ↦ by rw [toEucCLM_coord]; exact Finset.sum_mul_sq_le_sq_mul_sq _ (A i) (fun j ↦ v j)
    _ = (∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2) * ∑ j : Fin 3, v j ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ B ^ 2 * ∑ j : Fin 3, v j ^ 2 :=
        mul_le_mul_of_nonneg_right hF (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma norm_hessianOp_sub_diag420_closedBall2 {μ : ℝ} (hμ0 : 0 ≤ μ) {w : Euc 3}
    (hw : w ∈ Metric.closedBall (0 : Euc 3) 2) :
    ‖hessianOp (loss3D μ) w - diag420‖ ≤ 10 * μ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  have hsq (i : Fin 3) : w i ^ 2 ≤ 4 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) ((coord3D_abs_le_norm w i).trans hw) 2
    rw [sq_abs] at h1
    linarith
  have h1 : (μ * Real.sin (w 2)) ^ 2 ≤ μ ^ 2 := by
    rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one _)
  have hcos (x : ℝ) (hx : x ^ 2 ≤ 4) : (μ * x * Real.cos (w 2)) ^ 2 ≤ 4 * μ ^ 2 := by
    rw [mul_pow, mul_pow]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) (Real.cos_sq_le_one _)
      (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have h4 : (μ * w 0 * w 1 * Real.sin (w 2)) ^ 2 ≤ 16 * μ ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow]
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hsq 0) (sq_nonneg _)) (hsq 1)
      (sq_nonneg _) (by positivity)) (Real.sin_sq_le_one _) (sq_nonneg _)
      (by positivity)).trans_eq (by ring)
  rw [hessianOp_loss3D, diag420, ← map_sub]; refine norm_toEucCLM_le_of_frob (by positivity) ?_
  rw [Fin.sum_univ_three]; simp only [Fin.sum_univ_three, Matrix.sub_apply, hessMat3D_def,
    Matrix.of_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  norm_num; rw [mul_pow]
  linarith only [h1, hcos (w 1) (hsq 1), hcos (w 0) (hsq 0), h4, sq_nonneg μ]

/-- Magnitude bound `|hessianEigenvalue (loss3D μ) _ w 2| ≤ 10 * μ` on `closedBall 0 2`. -/
theorem abs_hessianEigenvalue2_le_closedBall2 {μ : ℝ} (hμ0 : 0 ≤ μ)
    {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) :
    |hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w 2| ≤ 10 * μ := by
  have h1 := LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le_norm
    (hessianOp_isSymmetric ((loss3D_contDiff μ).of_le (by simp)) w)
    diag420_isSymmetric finrank_euclideanSpace_fin 2
  rw [hessianEigenvalue_def]; rw [diag420_eigenvalues] at h1
  simpa using h1.trans (norm_hessianOp_sub_diag420_closedBall2 hμ0 hw)

/-- Third coordinate of `vd3D μ w` stays close to `-1` on `closedBall 0 2`. -/
theorem vd3D_coord2_le_closedBall2 {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) :
    vd3D μ w 2 ≤ -99 / 100 ∧ -1 ≤ vd3D μ w 2 := by
  let R := landscape3D μ hμ; let wR : Euc 3 := WithLp.toLp 2 ![0, 0, w 2]
  have hw_norm : ‖w‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hwR_norm : ‖wR‖ ≤ 2 := by
    have hsq : ‖wR‖ ^ 2 = w 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [wR]
    have h2 : w 2 ^ 2 ≤ 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) ((coord3D_abs_le_norm w 2).trans hw_norm) 2
      rw [sq_abs] at h1
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith only [hsq, h2])
  have hball3_U : Metric.ball (0 : Euc 3) 3 ⊆ valley3D := fun x hx ↦
    mem_valley3D_of_mem_closedBall3 (Metric.ball_subset_closedBall hx)
  have hmvt := (convex_ball (0 : Euc 3) 3).norm_image_sub_le_of_norm_fderivWithin_le
    (fun x hx ↦ (((vd3D_contDiffOn hμ).differentiableOn one_ne_zero) x (hball3_U hx)).mono
      hball3_U)
    (fun x hx ↦ by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
      have hxU : x ∈ R.U := by simpa [R, landscape3D_U] using hball3_U hx
      simpa [R, landscape3D_v_d, landscape3D_κ, landscape3D_γ, landscape3D_g_max] using
        (R.item3_spin x hxU).1)
    (by rw [Metric.mem_ball, dist_zero_right]; linarith only [hwR_norm])
    (by rw [Metric.mem_ball, dist_zero_right]; linarith only [hw_norm])
  have hdist : ‖w - wR‖ ≤ 2 := by
    have hsq : ‖w - wR‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [wR]
    have hsq2 : w 0 ^ 2 + w 1 ^ 2 ≤ 4 := by
      have h := pow_le_pow_left₀ (rXY3D_bounds w).1 ((rXY3D_bounds w).2.2.2.trans hw_norm) 2
      rw [rXY3D, Real.sq_sqrt (by positivity)] at h; linarith only [h]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith only [hsq, hsq2])
  have hpow : (200 : ℝ)⁻¹ ^ 32 ≤ 1 / 40000 :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (by norm_num : 2 ≤ 32)).trans
      (by norm_num)
  have hvd_wR : vd3D μ wR = WithLp.toLp 2 ![0, 0, -1] :=
    vd3D_eq_of_mem_river3D μ (by simp [mem_river3D_iff, wR])
  have hcoord : |vd3D μ w 2 + 1| ≤ 1 / 1000 := by
    have h0 := (coord3D_abs_le_norm (vd3D μ w - vd3D μ wR) 2).trans hmvt
    have h2eq : (vd3D μ w - vd3D μ wR) 2 = vd3D μ w 2 + 1 := by
      rw [PiLp.sub_apply, hvd_wR]
      change vd3D μ w 2 - (-1 : ℝ) = vd3D μ w 2 + 1; ring
    rw [h2eq] at h0
    have h1 : (200 : ℝ)⁻¹ ^ 32 * 1 / (2 * 4) * ‖w - wR‖ ≤ 1 / 1000 :=
      (mul_le_mul_of_nonneg_right (by linarith only [hpow]) (norm_nonneg _)).trans
        (by linarith only [hdist])
    linarith only [h0, h1]
  have hv_norm : |vd3D μ w 2| ≤ 1 := by
    have h1 := coord3D_abs_le_norm (vd3D μ w) 2; rwa [norm_vd3D] at h1
  exact ⟨by linarith only [(abs_le.mp hcoord).2], (abs_le.mp hv_norm).1⟩

/-- First two eigenvector coordinates for `vd3D μ w` on `closedBall 0 2`. -/
theorem vd3D_eig_coords {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) :
    let lam := hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w 2
    4 * vd3D μ w 0 + μ * Real.sin (w 2) * vd3D μ w 1 +
      μ * w 1 * Real.cos (w 2) * vd3D μ w 2 = lam * vd3D μ w 0 ∧
    μ * Real.sin (w 2) * vd3D μ w 0 + 2 * vd3D μ w 1 +
      μ * w 0 * Real.cos (w 2) * vd3D μ w 2 = lam * vd3D μ w 1 := by
  let R := landscape3D μ hμ
  have hwU : w ∈ R.U := by
    rw [landscape3D_U]
    exact mem_valley3D_of_mem_closedBall3 (Metric.closedBall_subset_closedBall (by norm_num) hw)
  have heig := R.v_d_eig w hwU; simp only [R, landscape3D_L, landscape3D_v_d] at heig
  have h0 := congrArg (fun y : Euc 3 ↦ y 0) heig; have h1 := congrArg (fun y : Euc 3 ↦ y 1) heig
  have hidx : (⟨3 - 1, by omega⟩ : Fin 3) = 2 := rfl
  rw [hessianOp_loss3D, hidx] at h0 h1
  rw [toEucCLM_coord, Fin.sum_univ_three] at h0 h1
  simp only [hessMat3D_def, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue] at h0 h1
  exact ⟨h0, h1⟩

/-- Asymptotic expansion of `vd3D μ w` on `closedBall 0 2`. -/
theorem vd3D_coords_approx {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) :
    |vd3D μ w 0| + |vd3D μ w 1| ≤ 2 * μ * rXY3D w ∧
      (0 ≤ vd3D μ w 2 + 1 ∧ vd3D μ w 2 + 1 ≤ 4 * μ ^ 2 * rXY3D w ^ 2) ∧
      |vd3D μ w 0 - (1 / 4 : ℝ) * μ * w 1 * Real.cos (w 2)| ≤ 20 * μ ^ 2 * rXY3D w ∧
      |vd3D μ w 1 - (1 / 2 : ℝ) * μ * w 0 * Real.cos (w 2)| ≤ 20 * μ ^ 2 * rXY3D w := by
  have hμ_abs : |μ| ≤ (200 : ℝ)⁻¹ ^ 40 := by rwa [abs_of_nonneg hμ0]
  have hμ_small := mu3D_small hμ; obtain ⟨heq0, heq1⟩ := vd3D_eig_coords hμ_abs hw
  let lam := hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w 2
  have hlam : |lam| ≤ 10 * μ := abs_hessianEigenvalue2_le_closedBall2 hμ0 hw
  obtain ⟨hr0, hrx, hry, hrw⟩ := rXY3D_bounds w
  have hr2 : rXY3D w ≤ 2 := hrw.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
  have hv2_bd := vd3D_coord2_le_closedBall2 hμ_abs hw
  have hv2_abs : |vd3D μ w 2| ≤ 1 := abs_le.mpr ⟨hv2_bd.2, by linarith only [hv2_bd.1]⟩
  have hrow (c vs vo x : ℝ) (hc : 0 ≤ c) (hx : |x| ≤ rXY3D w)
      (he : c * vs + μ * Real.sin (w 2) * vo + μ * x * Real.cos (w 2) * vd3D μ w 2 = lam * vs) :
      c * |vs| ≤ |lam| * |vs| + μ * |vo| + μ * rXY3D w := by
    have hid : c * vs = lam * vs - μ * Real.sin (w 2) * vo -
        μ * x * Real.cos (w 2) * vd3D μ w 2 := by linarith only [he]
    have h2 : |μ * Real.sin (w 2) * vo| ≤ μ * |vo| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hμ0]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hμ0)
        (abs_nonneg _)).trans_eq (by ring)
    have h3 : |μ * x * Real.cos (w 2) * vd3D μ w 2| ≤ μ * rXY3D w := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ0]
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx hμ0) (Real.abs_cos_le_one _)
        (abs_nonneg _) (by positivity)) hv2_abs (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    rw [← abs_of_nonneg hc, ← abs_mul, hid]
    have ht := abs_tri3 (lam * vs) (μ * Real.sin (w 2) * vo)
      (μ * x * Real.cos (w 2) * vd3D μ w 2)
    rw [abs_mul] at ht; linarith only [ht, h2, h3]
  have hrow0 := hrow 4 (vd3D μ w 0) (vd3D μ w 1) (w 1) (by norm_num) hry heq0
  have hrow1 := hrow 2 (vd3D μ w 1) (vd3D μ w 0) (w 0) (by norm_num) hrx (by linarith only [heq1])
  have hsum : |vd3D μ w 0| + |vd3D μ w 1| ≤ 2 * μ * rXY3D w := by
    set S := |vd3D μ w 0| + |vd3D μ w 1|
    have hcomb : 2 * S ≤ 11 * μ * S + 2 * μ * rXY3D w := by
      linarith only [hrow0, hrow1, mul_le_mul_of_nonneg_right hlam (abs_nonneg (vd3D μ w 0)),
        mul_le_mul_of_nonneg_right hlam (abs_nonneg (vd3D μ w 1)), abs_nonneg (vd3D μ w 0)]
    have h11 : 11 * μ * S ≤ S :=
      (mul_le_mul_of_nonneg_right (by linarith only [hμ_small]) (by positivity)).trans_eq
        (one_mul _)
    linarith only [hcomb, h11]
  have hv2_add : 0 ≤ vd3D μ w 2 + 1 ∧ vd3D μ w 2 + 1 ≤ 4 * μ ^ 2 * rXY3D w ^ 2 := by
    refine ⟨by linarith only [hv2_bd.2], ?_⟩
    have hsq12 : vd3D μ w 0 ^ 2 + vd3D μ w 1 ^ 2 ≤ 4 * μ ^ 2 * rXY3D w ^ 2 := by
      have h01 := mul_nonneg (abs_nonneg (vd3D μ w 0)) (abs_nonneg (vd3D μ w 1))
      linarith only [pow_le_pow_left₀ (by positivity) hsum 2, sq_abs (vd3D μ w 0),
        sq_abs (vd3D μ w 1), h01,
        show (|vd3D μ w 0| + |vd3D μ w 1|) ^ 2 =
          |vd3D μ w 0| ^ 2 + |vd3D μ w 1| ^ 2 + 2 * (|vd3D μ w 0| * |vd3D μ w 1|) by ring,
        show (2 * μ * rXY3D w) ^ 2 = 4 * μ ^ 2 * rXY3D w ^ 2 by ring]
    have h1_sub : vd3D μ w 2 + 1 ≤ (1 - vd3D μ w 2) * (vd3D μ w 2 + 1) :=
      le_mul_of_one_le_left (by linarith only [hv2_bd.2]) (by linarith only [hv2_bd.1])
    linarith only [h1_sub, vd3D_norm_sq μ w, hsq12,
      show (1 - vd3D μ w 2) * (vd3D μ w 2 + 1) = 1 - vd3D μ w 2 ^ 2 by ring]
  have hv_app (c vs vo x : ℝ) (hc2 : 2 ≤ c) (hx : |x| ≤ rXY3D w) (hvs : |vs| ≤ 2 * μ * rXY3D w)
      (hvo : |vo| ≤ 2 * μ * rXY3D w)
      (he : c * vs + μ * Real.sin (w 2) * vo + μ * x * Real.cos (w 2) * vd3D μ w 2 = lam * vs) :
      |vs - (1 / c) * μ * x * Real.cos (w 2)| ≤ 20 * μ ^ 2 * rXY3D w := by
    have hc0 : 0 < c := by linarith only [hc2]
    have hid : c * (vs - (1 / c) * μ * x * Real.cos (w 2)) =
        lam * vs - μ * Real.sin (w 2) * vo - μ * x * Real.cos (w 2) * (vd3D μ w 2 + 1) := by
      field_simp [hc0.ne']; linarith only [he]
    have ht1 : |lam * vs| ≤ 20 * μ ^ 2 * rXY3D w := by
      rw [abs_mul]; exact (mul_le_mul hlam hvs (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |μ * Real.sin (w 2) * vo| ≤ 2 * μ ^ 2 * rXY3D w := by
      rw [abs_mul, abs_mul, abs_of_nonneg hμ0]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hμ0) hvo (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have ht3 : |μ * x * Real.cos (w 2) * (vd3D μ w 2 + 1)| ≤ 16 * μ ^ 3 * rXY3D w := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ0, abs_of_nonneg hv2_add.1]
      have hr2_sq : rXY3D w ^ 2 ≤ 4 := by nlinarith only [hr0, hr2]
      have hv2_16 : vd3D μ w 2 + 1 ≤ 16 * μ ^ 2 :=
        hv2_add.2.trans ((mul_le_mul_of_nonneg_left hr2_sq (by positivity)).trans_eq (by ring))
      exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx hμ0) (Real.abs_cos_le_one _)
        (abs_nonneg _) (by positivity)) hv2_16 hv2_add.1 (by positivity)).trans_eq (by ring)
    have hμ3 : 16 * μ ^ 3 * rXY3D w ≤ μ ^ 2 * rXY3D w :=
      (show 16 * μ ^ 3 * rXY3D w = (16 * μ) * (μ ^ 2 * rXY3D w) by ring).trans_le
        ((mul_le_mul_of_nonneg_right (by linarith only [hμ_small]) (by positivity)).trans_eq
          (one_mul _))
    have hmul : c * |vs - (1 / c) * μ * x * Real.cos (w 2)| =
        |c * (vs - (1 / c) * μ * x * Real.cos (w 2))| := by
      rw [abs_mul, abs_of_pos hc0]
    have h40 : c * |vs - (1 / c) * μ * x * Real.cos (w 2)| ≤ 40 * μ ^ 2 * rXY3D w := by
      rw [hmul, hid]
      linarith only [abs_tri3 (lam * vs) (μ * Real.sin (w 2) * vo)
        (μ * x * Real.cos (w 2) * (vd3D μ w 2 + 1)), ht1, ht2, ht3, hμ3,
        mul_nonneg (sq_nonneg μ) hr0]
    linarith only [mul_le_mul_of_nonneg_right hc2
      (abs_nonneg (vs - (1 / c) * μ * x * Real.cos (w 2))), h40]
  have hv0_le : |vd3D μ w 0| ≤ 2 * μ * rXY3D w := by linarith only [hsum, abs_nonneg (vd3D μ w 1)]
  have hv1_le : |vd3D μ w 1| ≤ 2 * μ * rXY3D w := by linarith only [hsum, abs_nonneg (vd3D μ w 0)]
  exact ⟨hsum, hv2_add, hv_app 4 _ _ (w 1) (by norm_num) hry hv0_le hv1_le heq0,
    hv_app 2 _ _ (w 0) (by norm_num) hrx hv1_le hv0_le (by linarith only [heq1])⟩

private lemma abs_hessianEigenvalue2_sub_le {μ : ℝ} (hμ0 : 0 ≤ μ) {w' w : Euc 3}
    (hw' : w' ∈ Metric.closedBall (0 : Euc 3) 2) (hw : w ∈ Metric.closedBall (0 : Euc 3) 2) :
    |hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w' 2 -
      hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w 2| ≤
      10 * μ * (rXY3D (w' - w) + |w' 2 - w 2|) := by
  let dxy := rXY3D (w' - w); let dz := |w' 2 - w 2|
  have hdxy0 : 0 ≤ dxy := (rXY3D_bounds _).1; have hdz0 : 0 ≤ dz := abs_nonneg _
  have hdx := (rXY3D_bounds (w' - w)).2.1; have hdy := (rXY3D_bounds (w' - w)).2.2.1
  have hw'n : ‖w'‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw'
  have hwn : ‖w‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hx' := (coord3D_abs_le_norm w' 0).trans hw'n
  have hx := (coord3D_abs_le_norm w 0).trans hwn; have hy := (coord3D_abs_le_norm w 1).trans hwn
  rw [hessianEigenvalue_def, hessianEigenvalue_def]
  refine (LinearMap.IsSymmetric.abs_eigenvalue_sub_eigenvalue_le_norm
    (hessianOp_isSymmetric ((loss3D_contDiff μ).of_le (by simp)) w')
    (hessianOp_isSymmetric ((loss3D_contDiff μ).of_le (by simp)) w)
    finrank_euclideanSpace_fin 2).trans ?_
  rw [hessianOp_loss3D, hessianOp_loss3D, ← map_sub]
  refine norm_toEucCLM_le_of_frob (by positivity) ?_
  have hs_d := abs_sin_sub_le (w' 2) (w 2)
  have he01 : (μ * Real.sin (w' 2) - μ * Real.sin (w 2)) ^ 2 ≤ μ ^ 2 * dz ^ 2 := by
    rw [← sq_abs (_ - _), ← mul_sub, abs_mul, abs_of_nonneg hμ0, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs_d 2) (sq_nonneg _)
  have hcos_sq (x' x : ℝ) (hdx' : |x' - x| ≤ dxy) (hx2 : |x| ≤ 2) :
      (μ * x' * Real.cos (w' 2) - μ * x * Real.cos (w 2)) ^ 2 ≤ μ ^ 2 * (dxy + 2 * dz) ^ 2 := by
    rw [← sq_abs (_ - _), show μ * x' * Real.cos (w' 2) - μ * x * Real.cos (w 2) =
      μ * (x' * Real.cos (w' 2) - x * Real.cos (w 2)) by ring, abs_mul, abs_of_nonneg hμ0, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_x_cos_sub_le hdx' hx2).trans_eq (by ring)) 2) (sq_nonneg _)
  have he22 : (-μ * w' 0 * w' 1 * Real.sin (w' 2) - -μ * w 0 * w 1 * Real.sin (w 2)) ^ 2 ≤
      μ ^ 2 * (4 * dxy + 4 * dz) ^ 2 := by
    have hprod_b : |w 0 * w 1| ≤ 4 := by
      rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hprod_d : |w' 0 * w' 1 - w 0 * w 1| ≤ 2 * (dxy + dxy) :=
      (abs_mul_sub_mul_le hx' hdx hy hdy (by norm_num)).trans_eq (by ring)
    have htot := abs_mul_sub_mul_le (Real.abs_sin_le_one (w' 2)) hs_d hprod_b hprod_d zero_le_one
    rw [← sq_abs (_ - _), show -μ * w' 0 * w' 1 * Real.sin (w' 2) -
        -μ * w 0 * w 1 * Real.sin (w 2) =
      (-μ) * (Real.sin (w' 2) * (w' 0 * w' 1) - Real.sin (w 2) * (w 0 * w 1)) by ring,
      abs_mul, abs_neg, abs_of_nonneg hμ0, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by linarith only [htot]) 2)
      (sq_nonneg _)
  rw [Fin.sum_univ_three]; simp only [Fin.sum_univ_three, Matrix.sub_apply, hessMat3D_def,
    Matrix.of_apply]
  have hnorm_sum := mul_le_mul_of_nonneg_left (by nlinarith only [hdxy0, hdz0] :
    2 * dz ^ 2 + 4 * (dxy + 2 * dz) ^ 2 + (4 * dxy + 4 * dz) ^ 2 ≤ 100 * (dxy + dz) ^ 2)
    (sq_nonneg μ)
  norm_num; linarith only [he01, hcos_sq (w' 1) (w 1) hdy hy, hcos_sq (w' 0) (w 0) hdx hx, he22,
    hnorm_sum]

/-- First-order remainder of `vd3D μ w 0` around `(1/4) * μ * w 1 * cos(w 2)`. -/
noncomputable def delta0_3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  vd3D μ w 0 - (1 / 4 : ℝ) * μ * w 1 * Real.cos (w 2)

/-- Unfolding lemma for `delta0_3D`. -/
theorem delta0_3D_def (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    delta0_3D μ w = vd3D μ w 0 - (1 / 4 : ℝ) * μ * w 1 * Real.cos (w 2) := by rfl

/-- First-order remainder of `vd3D μ w 1` around `(1/2) * μ * w 0 * cos(w 2)`. -/
noncomputable def delta1_3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  vd3D μ w 1 - (1 / 2 : ℝ) * μ * w 0 * Real.cos (w 2)

/-- Unfolding lemma for `delta1_3D`. -/
theorem delta1_3D_def (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    delta1_3D μ w = vd3D μ w 1 - (1 / 2 : ℝ) * μ * w 0 * Real.cos (w 2) := by rfl

/-- Lipschitz estimate for `vd3D`, `delta0_3D`, and `delta1_3D` on `closedBall 0 2`. -/
theorem vd3D_lip {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ (200 : ℝ)⁻¹ ^ 40)
    {w' w : EuclideanSpace ℝ (Fin 3)}
    (hw' : w' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2)
    (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) :
    let dxy := rXY3D (w' - w); let dz := |w' 2 - w 2|; let rmax := max (rXY3D w') (rXY3D w)
    |vd3D μ w' 0 - vd3D μ w 0| + |vd3D μ w' 1 - vd3D μ w 1| ≤ 20 * μ * (dxy + rmax * dz) ∧
      |vd3D μ w' 2 - vd3D μ w 2| ≤ 100 * μ ^ 2 * rmax * (dxy + rmax * dz) ∧
      |delta0_3D μ w' - delta0_3D μ w| + |delta1_3D μ w' - delta1_3D μ w| ≤
        600 * μ ^ 2 * (dxy + rmax * dz) := by
  intro dxy dz rmax
  have hμ_abs : |μ| ≤ (200 : ℝ)⁻¹ ^ 40 := by rwa [abs_of_nonneg hμ0]
  have hμ_small := mu3D_small hμ
  have hdxy0 : 0 ≤ dxy := (rXY3D_bounds _).1; have hdz0 : 0 ≤ dz := abs_nonneg _
  have hdx := (rXY3D_bounds (w' - w)).2.1; have hdy := (rXY3D_bounds (w' - w)).2.2.1
  have hrmax0 : 0 ≤ rmax := le_max_of_le_left (rXY3D_bounds w').1
  have hrmax2 : rmax ≤ 2 := max_le
    ((rXY3D_bounds w').2.2.2.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hw'))
    ((rXY3D_bounds w).2.2.2.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hw))
  have hrw'_le : rXY3D w' ≤ rmax := le_max_left _ _
  have hrw_le : rXY3D w ≤ rmax := le_max_right _ _
  have hap' := vd3D_coords_approx hμ0 hμ hw'; have hap := vd3D_coords_approx hμ0 hμ hw
  have hv2'_bd := vd3D_coord2_le_closedBall2 hμ_abs hw'
  have hv2_bd := vd3D_coord2_le_closedBall2 hμ_abs hw
  obtain ⟨heq0', heq1'⟩ := vd3D_eig_coords hμ_abs hw'
  obtain ⟨heq0, heq1⟩ := vd3D_eig_coords hμ_abs hw
  let lam' := hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w' 2
  let lam := hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w 2
  have hlam : |lam| ≤ 10 * μ := abs_hessianEigenvalue2_le_closedBall2 hμ0 hw
  have hlam_diff : |lam' - lam| ≤ 10 * μ * (dxy + dz) := abs_hessianEigenvalue2_sub_le hμ0 hw' hw
  set dv0 := vd3D μ w' 0 - vd3D μ w 0; set dv1 := vd3D μ w' 1 - vd3D μ w 1
  set dv2 := vd3D μ w' 2 - vd3D μ w 2
  have hv0'_le : |vd3D μ w' 0| ≤ 2 * μ * rmax :=
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hap'.1).trans (by gcongr)
  have hv1'_le : |vd3D μ w' 1| ≤ 2 * μ * rmax :=
    ((le_add_of_nonneg_left (abs_nonneg _)).trans hap'.1).trans (by gcongr)
  have hv0_le : |vd3D μ w 0| ≤ 2 * μ * rmax :=
    ((le_add_of_nonneg_right (abs_nonneg _)).trans hap.1).trans (by gcongr)
  have hv1_le : |vd3D μ w 1| ≤ 2 * μ * rmax :=
    ((le_add_of_nonneg_left (abs_nonneg _)).trans hap.1).trans (by gcongr)
  have hdv2 : |dv2| ≤ 4 * μ * rmax * (|dv0| + |dv1|) := by
    have hid : -(vd3D μ w' 2 + vd3D μ w 2) * dv2 =
        (vd3D μ w' 0 + vd3D μ w 0) * dv0 + (vd3D μ w' 1 + vd3D μ w 1) * dv1 := by
      nlinarith only [vd3D_norm_sq μ w', vd3D_norm_sq μ w]
    have hden : (1 : ℝ) ≤ -(vd3D μ w' 2 + vd3D μ w 2) := by linarith only [hv2'_bd.1, hv2_bd.1]
    have habs_lhs : |-(vd3D μ w' 2 + vd3D μ w 2) * dv2| = -(vd3D μ w' 2 + vd3D μ w 2) * |dv2| := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hden])]
    have hs0 : |vd3D μ w' 0 + vd3D μ w 0| ≤ 4 * μ * rmax :=
      (abs_add_le _ _).trans (by linarith only [hv0'_le, hv0_le])
    have hs1 : |vd3D μ w' 1 + vd3D μ w 1| ≤ 4 * μ * rmax :=
      (abs_add_le _ _).trans (by linarith only [hv1'_le, hv1_le])
    have habs_rhs : |(vd3D μ w' 0 + vd3D μ w 0) * dv0 + (vd3D μ w' 1 + vd3D μ w 1) * dv1| ≤
        4 * μ * rmax * (|dv0| + |dv1|) := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      linarith only [mul_le_mul_of_nonneg_right hs0 (abs_nonneg dv0),
        mul_le_mul_of_nonneg_right hs1 (abs_nonneg dv1)]
    have h1 := mul_le_mul_of_nonneg_right hden (abs_nonneg dv2)
    rw [← habs_lhs, hid] at h1; linarith only [h1, habs_rhs]
  have hS : (0 : ℝ) ≤ dxy + rmax * dz := by positivity
  have hrmax_sq : rmax ^ 2 ≤ 4 := by nlinarith only [hrmax0, hrmax2]
  have ht_lam (v : ℝ) (hv : |v| ≤ 2 * μ * rmax) :
      |(lam' - lam) * v| ≤ 40 * μ ^ 2 * (dxy + rmax * dz) := by
    rw [abs_mul]
    have hprod : (dxy + dz) * rmax ≤ 2 * (dxy + rmax * dz) := by
      linarith only [mul_le_mul_of_nonneg_left hrmax2 hdxy0, mul_nonneg hrmax0 hdz0]
    exact (mul_le_mul hlam_diff hv (abs_nonneg _) (by positivity)).trans <|
      (show 10 * μ * (dxy + dz) * (2 * μ * rmax) = 20 * μ ^ 2 * ((dxy + dz) * rmax) by
        ring).trans_le ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring))
  have ht_sin (v : ℝ) (hv : |v| ≤ 2 * μ * rmax) :
      |μ * (Real.sin (w' 2) - Real.sin (w 2)) * v| ≤ 4 * μ ^ 2 * (dxy + rmax * dz) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hμ0]
    have h1 := (mul_le_mul (mul_le_mul_of_nonneg_left (abs_sin_sub_le (w' 2) (w 2)) hμ0) hv
      (abs_nonneg _) (by positivity)).trans_eq (by ring :
      μ * dz * (2 * μ * rmax) = 2 * μ ^ 2 * (rmax * dz))
    have hxy_nn : 0 ≤ μ ^ 2 * dxy := mul_nonneg (sq_nonneg μ) hdxy0
    have hrz_nn : 0 ≤ μ ^ 2 * (rmax * dz) := mul_nonneg (sq_nonneg μ) (mul_nonneg hrmax0 hdz0)
    linarith only [h1, hxy_nn, hrz_nn]
  have hx_rmax : |w 0| ≤ rmax := (rXY3D_bounds w).2.1.trans hrw_le
  have hy_rmax : |w 1| ≤ rmax := (rXY3D_bounds w).2.2.1.trans hrw_le
  have hx'_rmax : |w' 0| ≤ rmax := (rXY3D_bounds w').2.1.trans hrw'_le
  have hy'_rmax : |w' 1| ≤ rmax := (rXY3D_bounds w').2.2.1.trans hrw'_le
  have ht_cos_v2 (x' x : ℝ) (hx' : |x'| ≤ rmax) (hdx' : |x' - x| ≤ dxy) (hx_r : |x| ≤ rmax) :
      |μ * (x' * Real.cos (w' 2) * vd3D μ w' 2 - x * Real.cos (w 2) * vd3D μ w 2)| ≤
        μ * (dxy + rmax * dz) + 16 * μ ^ 2 * (|dv0| + |dv1|) := by
    rw [show x' * Real.cos (w' 2) * vd3D μ w' 2 - x * Real.cos (w 2) * vd3D μ w 2 =
      (x' * Real.cos (w' 2)) * vd3D μ w' 2 - (x * Real.cos (w 2)) * vd3D μ w 2 by ring,
      abs_mul, abs_of_nonneg hμ0]
    have hxc' : |x' * Real.cos (w' 2)| ≤ rmax := by
      rw [abs_mul]
      exact (mul_le_mul hx' (Real.abs_cos_le_one _) (abs_nonneg _) hrmax0).trans_eq (mul_one _)
    have hmul := mul_le_mul_of_nonneg_left (abs_mul_sub_mul_le hxc' (abs_x_cos_sub_le hdx' hx_r)
      (abs_le.mpr ⟨hv2_bd.2, by linarith only [hv2_bd.1]⟩) hdv2 hrmax0) hμ0
    have h16 : μ * (rmax * (4 * μ * rmax * (|dv0| + |dv1|))) ≤ 16 * μ ^ 2 * (|dv0| + |dv1|) :=
      (show μ * (rmax * (4 * μ * rmax * (|dv0| + |dv1|))) =
        4 * μ ^ 2 * rmax ^ 2 * (|dv0| + |dv1|) by ring).trans_le
        ((by gcongr : 4 * μ ^ 2 * rmax ^ 2 * (|dv0| + |dv1|) ≤
          4 * μ ^ 2 * 4 * (|dv0| + |dv1|)).trans_eq (by ring))
    linarith only [hmul, h16]
  have h_dv_step (c vs vo dvs dvo x' x : ℝ) (hc0 : 0 < c)
      (hid : c * dvs = (lam' - lam) * (vs + dvs) + lam * dvs -
        μ * (Real.sin (w' 2) - Real.sin (w 2)) * (vo + dvo) - μ * Real.sin (w 2) * dvo -
        μ * (x' * Real.cos (w' 2) * vd3D μ w' 2 - x * Real.cos (w 2) * vd3D μ w 2))
      (hvs_bd : |vs + dvs| ≤ 2 * μ * rmax) (hvo_bd : |vo + dvo| ≤ 2 * μ * rmax)
      (hx' : |x'| ≤ rmax) (hdx' : |x' - x| ≤ dxy) (hx_r : |x| ≤ rmax) :
      c * |dvs| ≤ 10 * μ * |dvs| + μ * |dvo| + 44 * μ ^ 2 * (dxy + rmax * dz) +
        μ * (dxy + rmax * dz) + 16 * μ ^ 2 * (|dv0| + |dv1|) := by
    have ht := abs_tri5 ((lam' - lam) * (vs + dvs)) (lam * dvs)
      (μ * (Real.sin (w' 2) - Real.sin (w 2)) * (vo + dvo)) (μ * Real.sin (w 2) * dvo)
      (μ * (x' * Real.cos (w' 2) * vd3D μ w' 2 - x * Real.cos (w 2) * vd3D μ w 2))
    have hlam_s : |lam * dvs| ≤ 10 * μ * |dvs| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hlam (abs_nonneg _)
    have hsin_o : |μ * Real.sin (w 2) * dvo| ≤ μ * |dvo| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hμ0]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hμ0)
        (abs_nonneg _)).trans_eq (by ring)
    rw [← abs_of_pos hc0, ← abs_mul, hid]
    linarith only [ht, ht_lam _ hvs_bd, hlam_s, ht_sin _ hvo_bd, hsin_o,
      ht_cos_v2 x' x hx' hdx' hx_r]
  have h4dv0 := h_dv_step 4 (vd3D μ w 0) (vd3D μ w 1) dv0 dv1 (w' 1) (w 1) (by norm_num)
    (by simp only [dv0, dv1]; linarith only [heq0', heq0])
    (by simpa only [dv0, add_sub_cancel] using hv0'_le)
    (by simpa only [dv1, add_sub_cancel] using hv1'_le) hy'_rmax hdy hy_rmax
  have h2dv1 := h_dv_step 2 (vd3D μ w 1) (vd3D μ w 0) dv1 dv0 (w' 0) (w 0) (by norm_num)
    (by simp only [dv0, dv1]; linarith only [heq1', heq1])
    (by simpa only [dv1, add_sub_cancel] using hv1'_le)
    (by simpa only [dv0, add_sub_cancel] using hv0'_le) hx'_rmax hdx hx_rmax
  have hdv01 : |dv0| + |dv1| ≤ 20 * μ * (dxy + rmax * dz) := by
    have hcomb : 2 * (|dv0| + |dv1|) ≤
        (11 * μ + 32 * μ ^ 2) * (|dv0| + |dv1|) + (2 * μ + 88 * μ ^ 2) * (dxy + rmax * dz) := by
      linarith only [h4dv0, h2dv1, abs_nonneg dv0]
    have hμ1 : 11 * μ + 32 * μ ^ 2 ≤ 1 := by nlinarith only [hμ0, hμ_small]
    have hμ2 : 2 * μ + 88 * μ ^ 2 ≤ 20 * μ := by nlinarith only [hμ0, hμ_small]
    linarith only [hcomb, mul_le_mul_of_nonneg_right hμ1 (by positivity : 0 ≤ |dv0| + |dv1|),
      mul_le_mul_of_nonneg_right hμ2 hS]
  have hdv2_final : |dv2| ≤ 100 * μ ^ 2 * rmax * (dxy + rmax * dz) := by
    have h1 := hdv2.trans (mul_le_mul_of_nonneg_left hdv01 (by positivity))
    linarith only [h1, show 0 ≤ μ ^ 2 * rmax * (dxy + rmax * dz) by positivity]
  have ht_delta_cos (x' x : ℝ) (hx' : |x'| ≤ rmax) (hdx' : |x' - x| ≤ dxy) (hx_r : |x| ≤ rmax) :
      |μ * (x' * Real.cos (w' 2) * (vd3D μ w' 2 + 1) -
        x * Real.cos (w 2) * (vd3D μ w 2 + 1))| ≤ 50 * μ ^ 2 * (dxy + rmax * dz) := by
    rw [show x' * Real.cos (w' 2) * (vd3D μ w' 2 + 1) - x * Real.cos (w 2) * (vd3D μ w 2 + 1) =
      (x' * Real.cos (w' 2)) * (vd3D μ w' 2 + 1) - (x * Real.cos (w 2)) * (vd3D μ w 2 + 1) by
        ring, abs_mul, abs_of_nonneg hμ0]
    have hv2_p1 : |vd3D μ w 2 + 1| ≤ 16 * μ ^ 2 := by
      rw [abs_of_nonneg hap.2.1.1]
      have hr2 : rXY3D w ^ 2 ≤ 4 := by nlinarith only [(rXY3D_bounds w).1, hrw_le, hrmax2]
      exact hap.2.1.2.trans ((mul_le_mul_of_nonneg_left hr2 (by positivity)).trans_eq (by ring))
    have hxc' : |x' * Real.cos (w' 2)| ≤ rmax := by
      rw [abs_mul]
      exact (mul_le_mul hx' (Real.abs_cos_le_one _) (abs_nonneg _) hrmax0).trans_eq (mul_one _)
    have hdv2_p1 : |(vd3D μ w' 2 + 1) - (vd3D μ w 2 + 1)| ≤
        100 * μ ^ 2 * rmax * (dxy + rmax * dz) := by
      rw [add_sub_add_right_eq_sub]; exact hdv2_final
    have hmul := mul_le_mul_of_nonneg_left (abs_mul_sub_mul_le hxc' (abs_x_cos_sub_le hdx' hx_r)
      hv2_p1 hdv2_p1 hrmax0) hμ0
    have hμ_sq : 416 * μ ^ 3 ≤ 50 * μ ^ 2 :=
      (show 416 * μ ^ 3 = (416 * μ) * μ ^ 2 by ring).trans_le
        (mul_le_mul_of_nonneg_right (by linarith only [hμ_small]) (sq_nonneg _))
    have hr_term : μ * (rmax * (100 * μ ^ 2 * rmax * (dxy + rmax * dz))) ≤
        100 * μ ^ 3 * 4 * (dxy + rmax * dz) :=
      (show μ * (rmax * (100 * μ ^ 2 * rmax * (dxy + rmax * dz))) =
        100 * μ ^ 3 * rmax ^ 2 * (dxy + rmax * dz) by ring).trans_le (by gcongr)
    linarith only [hmul, hr_term, mul_le_mul_of_nonneg_right hμ_sq hS,
      mul_nonneg (pow_nonneg hμ0 3) hS]
  have hd_step (c ds vs' vo' dvs dvo x' x : ℝ) (hc0 : 0 < c)
      (hds_eq : c * ds = (lam' - lam) * vs' + lam * dvs -
        μ * (Real.sin (w' 2) - Real.sin (w 2)) * vo' - μ * Real.sin (w 2) * dvo -
        μ * (x' * Real.cos (w' 2) * (vd3D μ w' 2 + 1) - x * Real.cos (w 2) * (vd3D μ w 2 + 1)))
      (hvs'_bd : |vs'| ≤ 2 * μ * rmax) (hvo'_bd : |vo'| ≤ 2 * μ * rmax)
      (hdvs_bd : |dvs| ≤ 20 * μ * (dxy + rmax * dz))
      (hdvo_bd : |dvo| ≤ 20 * μ * (dxy + rmax * dz))
      (hx' : |x'| ≤ rmax) (hdx' : |x' - x| ≤ dxy) (hx_r : |x| ≤ rmax) :
      c * |ds| ≤ 400 * μ ^ 2 * (dxy + rmax * dz) := by
    have ht := abs_tri5 ((lam' - lam) * vs') (lam * dvs)
      (μ * (Real.sin (w' 2) - Real.sin (w 2)) * vo') (μ * Real.sin (w 2) * dvo)
      (μ * (x' * Real.cos (w' 2) * (vd3D μ w' 2 + 1) - x * Real.cos (w 2) * (vd3D μ w 2 + 1)))
    have ht_lam_s : |lam * dvs| ≤ 200 * μ ^ 2 * (dxy + rmax * dz) := by
      rw [abs_mul]
      exact (mul_le_mul hlam hdvs_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht_sin_o : |μ * Real.sin (w 2) * dvo| ≤ 20 * μ ^ 2 * (dxy + rmax * dz) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hμ0]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hμ0) hdvo_bd
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [← abs_of_pos hc0, ← abs_mul, hds_eq]
    linarith only [ht, ht_lam _ hvs'_bd, ht_lam_s, ht_sin _ hvo'_bd, ht_sin_o,
      ht_delta_cos x' x hx' hdx' hx_r, mul_nonneg (sq_nonneg μ) hS]
  have hdv0_le : |dv0| ≤ 20 * μ * (dxy + rmax * dz) :=
    (le_add_of_nonneg_right (abs_nonneg dv1)).trans hdv01
  have hdv1_le : |dv1| ≤ 20 * μ * (dxy + rmax * dz) :=
    (le_add_of_nonneg_left (abs_nonneg dv0)).trans hdv01
  have hd0 := hd_step 4 (delta0_3D μ w' - delta0_3D μ w) (vd3D μ w' 0) (vd3D μ w' 1) dv0 dv1
    (w' 1) (w 1) (by norm_num) (by dsimp [delta0_3D, dv0, dv1]; linarith only [heq0', heq0])
    hv0'_le hv1'_le hdv0_le hdv1_le hy'_rmax hdy hy_rmax
  have hd1 := hd_step 2 (delta1_3D μ w' - delta1_3D μ w) (vd3D μ w' 1) (vd3D μ w' 0) dv1 dv0
    (w' 0) (w 0) (by norm_num) (by dsimp [delta1_3D, dv0, dv1]; linarith only [heq1', heq1])
    hv1'_le hv0'_le hdv1_le hdv0_le hx'_rmax hdx hx_rmax
  exact ⟨hdv01, hdv2_final, by linarith only [hd0, hd1, mul_nonneg (sq_nonneg μ) hS]⟩

/-- Second-order error term in the third coordinate of `projVecField` on `valley3D`. -/
noncomputable def vfE3D (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * μ * w 0 * w 1 * Real.cos (w 2) * (vd3D μ w 2 + 1) +
    vd3D μ w 2 * ((1 / 4 : ℝ) * μ ^ 2 * w 1 ^ 2 * Real.sin (w 2) * Real.cos (w 2) +
      (1 / 2 : ℝ) * μ ^ 2 * w 0 ^ 2 * Real.sin (w 2) * Real.cos (w 2) +
      delta0_3D μ w * gradient (loss3D μ) w 0 + delta1_3D μ w * gradient (loss3D μ) w 1) -
    (vd3D μ w 0 ^ 2 + vd3D μ w 1 ^ 2) * gradient (loss3D μ) w 2

/-- Unfolding lemma for `vfE3D`. -/
theorem vfE3D_def (μ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    vfE3D μ w = 2 * μ * w 0 * w 1 * Real.cos (w 2) * (vd3D μ w 2 + 1) +
      vd3D μ w 2 * ((1 / 4 : ℝ) * μ ^ 2 * w 1 ^ 2 * Real.sin (w 2) * Real.cos (w 2) +
        (1 / 2 : ℝ) * μ ^ 2 * w 0 ^ 2 * Real.sin (w 2) * Real.cos (w 2) +
        delta0_3D μ w * gradient (loss3D μ) w 0 + delta1_3D μ w * gradient (loss3D μ) w 1) -
      (vd3D μ w 0 ^ 2 + vd3D μ w 1 ^ 2) * gradient (loss3D μ) w 2 := by rfl

/-- Coordinate identities for `projVecField (landscape3D μ hμ) w`. -/
theorem projVecField3D_coords {μ : ℝ} (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    (w : EuclideanSpace ℝ (Fin 3)) :
    let R := landscape3D μ hμ; let g := gradient (loss3D μ) w; let v := vd3D μ w; let ip := ⟪v, g⟫
    projVecField R w 0 + 4 * w 0 = ip * v 0 - μ * w 1 * Real.sin (w 2) ∧
      projVecField R w 1 + 2 * w 1 = ip * v 1 - μ * w 0 * Real.sin (w 2) ∧
      projVecField R w 2 = (v 0 * g 0 + v 1 * g 1) * v 2 - (v 0 ^ 2 + v 1 ^ 2) * g 2 ∧
      projVecField R w 2 = -2 * μ * w 0 * w 1 * Real.cos (w 2) + vfE3D μ w := by
  intro R g v ip
  have hvf : projVecField R w = ip • v - g := by
    rw [projVecField_def, landscape3D_L, landscape3D_v_d,
      sharpProj_apply_of_norm_eq_one (norm_vd3D μ w)]; abel
  obtain ⟨hg0, hg1, hg2⟩ := grad3D_coords μ w
  have hc0 : projVecField R w 0 = ip * v 0 - g 0 := by rw [hvf]; rfl
  have hc1 : projVecField R w 1 = ip * v 1 - g 1 := by rw [hvf]; rfl
  have hc2 : projVecField R w 2 = ip * v 2 - g 2 := by rw [hvf]; rfl
  have hip : ip = v 0 * g 0 + v 1 * g 1 + v 2 * g 2 := by
    dsimp [ip]; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [RCLike.inner_apply]; ring
  have h2sq : v 2 ^ 2 - 1 = -(v 0 ^ 2 + v 1 ^ 2) := by linarith only [vd3D_norm_sq μ w]
  have h2_id : projVecField R w 2 = (v 0 * g 0 + v 1 * g 1) * v 2 - (v 0 ^ 2 + v 1 ^ 2) * g 2 := by
    calc projVecField R w 2
        = (v 0 * g 0 + v 1 * g 1 + v 2 * g 2) * v 2 - g 2 := by rw [hc2, hip]
      _ = (v 0 * g 0 + v 1 * g 1) * v 2 + (v 2 ^ 2 - 1) * g 2 := by ring
      _ = (v 0 * g 0 + v 1 * g 1) * v 2 - (v 0 ^ 2 + v 1 ^ 2) * g 2 := by rw [h2sq]; ring
  refine ⟨by rw [hc0, hg0]; ring, by rw [hc1, hg1]; ring, h2_id, ?_⟩
  rw [h2_id]; dsimp [v, g, delta0_3D, delta1_3D, vfE3D]; rw [hg0, hg1, hg2]; ring

/-- Coordinate gradient bounds on `loss3D` in a cylinder of radius `r ≤ 2`. -/
theorem grad3D_bounds {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)}
    {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hw0 : |w 0| ≤ r) (hw1 : |w 1| ≤ r) :
    |gradient (loss3D μ) w 0| ≤ 5 * r ∧ |gradient (loss3D μ) w 1| ≤ 3 * r ∧
      |gradient (loss3D μ) w 2| ≤ 1 + μ * r ^ 2 ∧ |gradient (loss3D μ) w 2| ≤ 2 := by
  have hμ_small := mu3D_small hμ; obtain ⟨hg0, hg1, hg2⟩ := grad3D_coords μ w
  have h01 (c x y : ℝ) (hc : 0 < c) (hx : |x| ≤ r) (hy : |y| ≤ r) :
      |c * x + μ * y * Real.sin (w 2)| ≤ (c + 1) * r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hμ0]
    have hs : μ * |y| * |Real.sin (w 2)| ≤ μ * r * 1 := by gcongr; exact Real.abs_sin_le_one _
    have hμr : μ * r ≤ r :=
      (mul_le_mul_of_nonneg_right (by linarith only [hμ_small]) hr0).trans_eq (one_mul _)
    linarith only [mul_le_mul_of_nonneg_left hx hc.le, hs, hμr]
  have h2t : |gradient (loss3D μ) w 2| ≤ 1 + μ * r ^ 2 := by
    rw [hg2]; refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_one, abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ0]
    have hc : μ * |w 0| * |w 1| * |Real.cos (w 2)| ≤ μ * r * r * 1 := by
      gcongr; exact Real.abs_cos_le_one _
    linarith only [hc, show μ * r * r * 1 = μ * r ^ 2 by ring]
  have hr_sq : r ^ 2 ≤ 4 := by nlinarith only [hr0, hr2]
  have hμr2 : μ * r ^ 2 ≤ 1 := by nlinarith only [hμ0, hμ_small, hr_sq, sq_nonneg r]
  exact ⟨by rw [hg0]; exact (h01 4 _ _ (by norm_num) hw0 hw1).trans_eq (by ring),
    by rw [hg1]; exact (h01 2 _ _ (by norm_num) hw1 hw0).trans_eq (by ring),
    h2t, by linarith only [h2t, hμr2]⟩

/-- Uniform bounds on `projVecField (landscape3D μ hμ) w` on `closedBall 0 2`. -/
theorem projVecField3D_closedBall2_bounds {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ (200 : ℝ)⁻¹ ^ 40)
    {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) :
    let R := landscape3D μ (by rwa [abs_of_nonneg hμ0] : |μ| ≤ (200 : ℝ)⁻¹ ^ 40)
    let r := rXY3D w
    |projVecField R w 0 + 4 * w 0| ≤ 5 * μ * r ∧ |projVecField R w 1 + 2 * w 1| ≤ 5 * μ * r ∧
      2 * w 0 * projVecField R w 0 + 2 * w 1 * projVecField R w 1 ≤ -3 * r ^ 2 ∧
      |projVecField R w 2| ≤ 11 * μ * r ^ 2 := by
  intro R r
  have hμ_abs : |μ| ≤ (200 : ℝ)⁻¹ ^ 40 := by rwa [abs_of_nonneg hμ0]
  have hμ_small := mu3D_small hμ; obtain ⟨hr0, hrx, hry, hrw⟩ := rXY3D_bounds w
  have hr2 : r ≤ 2 := hrw.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
  have hap := vd3D_coords_approx hμ0 hμ hw
  have hv0 : |vd3D μ w 0| ≤ 2 * μ * r := by linarith only [hap.1, abs_nonneg (vd3D μ w 1)]
  have hv1 : |vd3D μ w 1| ≤ 2 * μ * r := by linarith only [hap.1, abs_nonneg (vd3D μ w 0)]
  have hv2_bd := vd3D_coord2_le_closedBall2 hμ_abs hw
  have hv2 : |vd3D μ w 2| ≤ 1 := abs_le.mpr ⟨hv2_bd.2, by linarith only [hv2_bd.1]⟩
  obtain ⟨hg0, hg1, hg2_tight, hg2⟩ := grad3D_bounds hμ0 hμ hr0 hr2 hrx hry
  have hip : |⟪vd3D μ w, gradient (loss3D μ) w⟫| ≤ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm (gradient (loss3D μ) w _)]
    have htri := abs_add3 (vd3D μ w 0 * gradient (loss3D μ) w 0)
      (vd3D μ w 1 * gradient (loss3D μ) w 1) (vd3D μ w 2 * gradient (loss3D μ) w 2)
    rw [abs_mul, abs_mul, abs_mul] at htri
    have ha : |vd3D μ w 0| * |gradient (loss3D μ) w 0| ≤ (2 * μ * r) * (5 * r) := by gcongr
    have hb : |vd3D μ w 1| * |gradient (loss3D μ) w 1| ≤ (2 * μ * r) * (3 * r) := by gcongr
    have hc : |vd3D μ w 2| * |gradient (loss3D μ) w 2| ≤ 1 * (1 + μ * r ^ 2) := by gcongr
    have h17 : 17 * μ * r ^ 2 ≤ 1 := by nlinarith only [hr0, hr2, hμ0, hμ_small, sq_nonneg r]
    linarith only [htri, ha, hb, hc, h17, show (2 * μ * r) * (5 * r) + (2 * μ * r) * (3 * r) +
      1 * (1 + μ * r ^ 2) = 1 + 17 * μ * r ^ 2 by ring]
  obtain ⟨hc0, hc1, hc2, _⟩ := projVecField3D_coords hμ_abs w
  have hf_01 (v x : ℝ) (hv : |v| ≤ 2 * μ * r) (hx : |x| ≤ r) :
      |⟪vd3D μ w, gradient (loss3D μ) w⟫ * v - μ * x * Real.sin (w 2)| ≤ 5 * μ * r := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ0]
    have h1 : |⟪vd3D μ w, gradient (loss3D μ) w⟫| * |v| ≤ 2 * (2 * μ * r) := by gcongr
    have h2 : μ * |x| * |Real.sin (w 2)| ≤ μ * r * 1 := by gcongr; exact Real.abs_sin_le_one _
    linarith only [h1, h2]
  have hf0 : |projVecField R w 0 + 4 * w 0| ≤ 5 * μ * r := by rw [hc0]; exact hf_01 _ _ hv0 hry
  have hf1 : |projVecField R w 1 + 2 * w 1| ≤ 5 * μ * r := by rw [hc1]; exact hf_01 _ _ hv1 hrx
  have hr_sq : r ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hlyap : 2 * w 0 * projVecField R w 0 + 2 * w 1 * projVecField R w 1 ≤ -3 * r ^ 2 := by
    have hmul (x y : ℝ) (hx : |x| ≤ r) (hy : |y| ≤ 5 * μ * r) : 2 * x * y ≤ 10 * μ * r ^ 2 :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num)) hy (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
    have h20 : 20 * μ * r ^ 2 ≤ r ^ 2 :=
      (mul_le_mul_of_nonneg_right (by linarith only [hμ_small]) (sq_nonneg r)).trans_eq (one_mul _)
    nlinarith only [hmul (w 0) (projVecField R w 0 + 4 * w 0) hrx hf0,
      hmul (w 1) (projVecField R w 1 + 2 * w 1) hry hf1, h20, hr_sq, sq_nonneg (w 0)]
  have hf2 : |projVecField R w 2| ≤ 11 * μ * r ^ 2 := by
    rw [hc2]; refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
    have h1 : |vd3D μ w 0 * gradient (loss3D μ) w 0 + vd3D μ w 1 * gradient (loss3D μ) w 1| ≤
        10 * μ * r ^ 2 := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      have ha : |vd3D μ w 0| * |gradient (loss3D μ) w 0| ≤ |vd3D μ w 0| * (5 * r) := by gcongr
      have hb : |vd3D μ w 1| * |gradient (loss3D μ) w 1| ≤ |vd3D μ w 1| * (5 * r) := by
        gcongr; exact hg1.trans (by linarith only [hr0])
      linarith only [ha, hb, mul_le_mul_of_nonneg_right hap.1 (by positivity : 0 ≤ 5 * r),
        show (2 * μ * r) * (5 * r) = 10 * μ * r ^ 2 by ring]
    have hsq : |vd3D μ w 0 ^ 2 + vd3D μ w 1 ^ 2| ≤ 4 * μ ^ 2 * r ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have h01 := mul_nonneg (abs_nonneg (vd3D μ w 0)) (abs_nonneg (vd3D μ w 1))
      linarith only [pow_le_pow_left₀ (by positivity) hap.1 2, sq_abs (vd3D μ w 0),
        sq_abs (vd3D μ w 1), h01,
        show (|vd3D μ w 0| + |vd3D μ w 1|) ^ 2 =
          |vd3D μ w 0| ^ 2 + |vd3D μ w 1| ^ 2 + 2 * (|vd3D μ w 0| * |vd3D μ w 1|) by ring,
        show (2 * μ * r) ^ 2 = 4 * μ ^ 2 * r ^ 2 by ring]
    have h3 : 8 * μ ^ 2 * r ^ 2 ≤ μ * r ^ 2 :=
      (show 8 * μ ^ 2 * r ^ 2 = (8 * μ) * (μ * r ^ 2) by ring).trans_le
        ((mul_le_mul_of_nonneg_right (by linarith only [hμ_small]) (by positivity)).trans_eq
          (one_mul _))
    linarith only [mul_le_mul h1 hv2 (abs_nonneg _) (by positivity),
      mul_le_mul hsq hg2 (abs_nonneg _) (by positivity), h3]
  exact ⟨hf0, hf1, hlyap, hf2⟩

end Papers.arxiv_2609_30957
