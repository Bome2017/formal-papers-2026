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

public import Papers.arxiv_2609_30957.Errata3DTrap

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 3D Counterexample Flow Comparison for Disproof #3

This module proves the quantitative ODE comparison between `projFlow R w₀` and
`projFlow R (w₀ + ε • u)` in `landscape3D μ hμ` for `w₀ = (0, 1/10, 0)` and
`u = sharpProj R.v_d w₀ e₀`, yielding
`(riverProj R (w₀ + ε • u) - riverProj R w₀) 2 ≤ -(μ / 200) * ε`.
-/

public section

namespace Papers.arxiv_2609_30957

open Filter Metric Set
open scoped ContDiff RealInnerProductSpace Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem disproof3_riverProj_diff_coord2_le_of_mu {μ : ℝ} (hμ0_pos : 0 < μ)
    (hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40) :
    let R := landscape3D μ hμ
    let w₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), 1 / 10, 0]
    let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
    let u : EuclideanSpace ℝ (Fin 3) := sharpProj R.v_d w₀ e₀
    Metric.ball w₀ (2 * R.g_max / R.γ) ⊆ R.U ∧
      ‖sharpProj R.v_d w₀ (gradient R.L w₀)‖ < R.g_max ∧
      flatProj R.v_d w₀ u = 0 ∧ u ≠ 0 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 →
        (riverProj R (w₀ + ε • u) - riverProj R w₀) 2 ≤ -(μ / 200) * ε := by
  intro R w₀ e₀ u
  have hμ0 : 0 ≤ μ := hμ0_pos.le
  have hμ_le : μ ≤ (200 : ℝ)⁻¹ ^ 40 := (le_abs_self μ).trans hμ
  have hμ_small := mu3D_small hμ_le
  have hw₀0 : w₀ 0 = 0 := by simp [w₀]
  have hw₀1 : w₀ 1 = 1 / 10 := by simp [w₀]
  have hw₀2 : w₀ 2 = 0 := by simp [w₀]
  have hw₀_r : rXY3D w₀ ≤ 1 / 5 := by
    have hsq : rXY3D w₀ ^ 2 = 1 / 100 := by
      rw [rXY3D_sq, hw₀0, hw₀1]; norm_num
    nlinarith only [hsq, (rXY3D_bounds w₀).1]
  have hw₀_z : |w₀ 2| ≤ 1 / 2 := by rw [hw₀2]; norm_num
  have hw₀_c2 : w₀ ∈ Metric.closedBall (0 : Euc 3) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖w₀‖ ^ 2 = 1 / 100 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hw₀0, hw₀1, hw₀2]; norm_num
    nlinarith only [hsq, norm_nonneg w₀]
  have hw₀B : Metric.ball w₀ (2 * R.g_max / R.γ) ⊆ R.U := by
    dsimp only [R]; rw [landscape3D_g_max, landscape3D_γ, landscape3D_U]; norm_num
    exact ball8_subset_valley3D (by
      have hsq : ‖w₀‖ ^ 2 = 1 / 100 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hw₀0, hw₀1, hw₀2]; norm_num
      nlinarith only [hsq, norm_nonneg w₀])
  have hw₀s := sharpProj_grad_lt_four hμ0 hμ_le hw₀_r
  have hflat_u : flatProj R.v_d w₀ u = 0 := by
    dsimp [u]; exact DFunLike.congr_fun (flatProj_comp_sharpProj R.v_d w₀) e₀
  have hap0 := vd3D_coords_approx hμ0 hμ_le hw₀_c2
  have hv2_0_bd := vd3D_coord2_le_closedBall2 hμ hw₀_c2
  obtain ⟨heq0, heq1⟩ := vd3D_eig_coords hμ hw₀_c2
  let lam0 := hessianEigenvalue (loss3D μ) ((loss3D_contDiff μ).of_le (by simp)) w₀ 2
  have hlam0 : |lam0| ≤ 10 * μ := abs_hessianEigenvalue2_le_closedBall2 hμ0 hw₀_c2
  have hv1_0 : vd3D μ w₀ 1 = 0 := by
    have hsin0 : Real.sin (w₀ 2) = 0 := by rw [hw₀2, Real.sin_zero]
    rw [hw₀0, hsin0] at heq1
    have hmul : (2 - lam0) * vd3D μ w₀ 1 = 0 := by dsimp [lam0]; linarith only [heq1]
    have hne : 2 - lam0 ≠ 0 := by linarith only [(abs_le.mp hlam0).2, hμ_small]
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hr_eq : rXY3D w₀ = 1 / 10 := by
    have hsq : rXY3D w₀ ^ 2 = (1 / 10 : ℝ) ^ 2 := by rw [rXY3D_sq, hw₀0, hw₀1]; norm_num
    nlinarith only [hsq, (rXY3D_bounds w₀).1]
  have hv0_0 : |vd3D μ w₀ 0 - μ / 40| ≤ μ ^ 2 := by
    have hsum0 : 4 * vd3D μ w₀ 0 + μ * (1 / 10) * vd3D μ w₀ 2 = lam0 * vd3D μ w₀ 0 := by
      dsimp [lam0]; rw [hw₀1, hw₀2, Real.sin_zero, Real.cos_zero] at heq0
      linarith only [heq0]
    have hv0_le : |vd3D μ w₀ 0| ≤ 2 * μ * (1 / 10) := by
      have hsum := hap0.1; rw [hr_eq, hv1_0, abs_zero, add_zero] at hsum; exact hsum
    have hv2_p1 : |vd3D μ w₀ 2 + 1| ≤ 4 * μ ^ 2 * (1 / 100) := by
      have h2 := hap0.2.1.2; rw [hr_eq] at h2; rw [abs_of_nonneg hap0.2.1.1]
      linarith only [h2]
    have hid : 4 * (vd3D μ w₀ 0 - μ / 40) = lam0 * vd3D μ w₀ 0 - (μ / 10) * (vd3D μ w₀ 2 + 1) := by
      linarith only [hsum0]
    have ht1 : |lam0 * vd3D μ w₀ 0| ≤ 2 * μ ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hlam0 hv0_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |(μ / 10) * (vd3D μ w₀ 2 + 1)| ≤ μ ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ μ / 10)]
      exact (mul_le_mul_of_nonneg_left hv2_p1 (by positivity : 0 ≤ μ / 10)).trans
        (by nlinarith only [pow_nonneg hμ0 3])
    have h4 : 4 * |vd3D μ w₀ 0 - μ / 40| = |4 * (vd3D μ w₀ 0 - μ / 40)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h4_le : 4 * |vd3D μ w₀ 0 - μ / 40| ≤ 2 * μ ^ 2 + μ ^ 3 := by
      rw [h4, hid]; exact (abs_sub _ _).trans (add_le_add ht1 ht2)
    have hμ3 : μ ^ 3 ≤ μ ^ 2 := by nlinarith only [sq_nonneg μ, hμ0, hμ_small]
    linarith only [h4_le, hμ3, sq_nonneg μ]
  have hu_coords : u 0 = 1 - vd3D μ w₀ 0 ^ 2 ∧ u 1 = 0 ∧ u 2 = -(vd3D μ w₀ 0 * vd3D μ w₀ 2) := by
    have hue : u = e₀ - ⟪vd3D μ w₀, e₀⟫ • vd3D μ w₀ := by
      dsimp only [u, R]; rw [landscape3D_v_d]
      exact sharpProj_apply_of_norm_eq_one (norm_vd3D μ w₀) e₀
    have hip : ⟪vd3D μ w₀, e₀⟫ = vd3D μ w₀ 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [e₀, RCLike.inner_apply, conj_trivial]
    rw [hue, hip]
    refine ⟨?_, ?_, ?_⟩
    · simp [e₀, pow_two]
    · simp [e₀, hv1_0]
    · simp [e₀]
  have hμ_sq : μ ^ 2 ≤ μ / 40 := by nlinarith only [hμ0, hμ_small]
  have hv0_bd1 : |vd3D μ w₀ 0| ≤ μ := by
    have h := abs_le.mp hv0_0
    exact abs_le.mpr ⟨by linarith only [h.1, hμ_sq, hμ0], by linarith only [h.2, hμ_sq, hμ0]⟩
  have hu0_bd : 1 - μ ^ 2 ≤ u 0 ∧ u 0 ≤ 1 := by
    have hv0_sq : vd3D μ w₀ 0 ^ 2 ≤ μ ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hv0_bd1 2; rwa [sq_abs] at h2
    refine ⟨by linarith only [hu_coords.1, hv0_sq],
      by linarith only [hu_coords.1, sq_nonneg (vd3D μ w₀ 0)]⟩
  have hu2_bd : |u 2 - μ / 40| ≤ 2 * μ ^ 2 := by
    have hv2_p1 : |vd3D μ w₀ 2 + 1| ≤ μ ^ 2 := by
      have h2 := hap0.2.1.2; rw [hr_eq] at h2
      rw [abs_of_nonneg hap0.2.1.1]; linarith only [h2, sq_nonneg μ]
    rw [hu_coords.2.2, show -(vd3D μ w₀ 0 * vd3D μ w₀ 2) - μ / 40 =
      (vd3D μ w₀ 0 - μ / 40) - vd3D μ w₀ 0 * (vd3D μ w₀ 2 + 1) by ring]
    refine (abs_sub _ _).trans ?_; rw [abs_mul]
    have hmul := mul_le_mul hv0_bd1 hv2_p1 (abs_nonneg _) hμ0
    have hμ3 : μ ^ 3 ≤ μ ^ 2 := by nlinarith only [sq_nonneg μ, hμ0, hμ_small]
    linarith only [hv0_0, hmul, hμ3]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun x : Euc 3 ↦ x 0) h0
    simp only [PiLp.zero_apply] at h; nlinarith only [hu0_bd.1, h, hμ0, hμ_small]
  refine ⟨hw₀B, hw₀s, hflat_u, hu_ne, fun ε hε0 hε1 ↦ ?_⟩
  let w₀' := w₀ + ε • u
  have hw₀'_r : rXY3D w₀' ≤ 1 / 5 := by
    have hsq : rXY3D w₀' ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
      rw [rXY3D_sq]
      have hw'0 : w₀' 0 = ε * u 0 := by
        simp only [w₀', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw₀0, zero_add]
      have hw'1 : w₀' 1 = 1 / 10 := by
        simp only [w₀', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw₀1, hu_coords.2.1,
          mul_zero, add_zero]
      rw [hw'0, hw'1]
      have hu0_nn : 0 ≤ u 0 := by linarith only [hu0_bd.1, hμ_sq, hμ0, hμ_small]
      have hu0_sq : u 0 ^ 2 ≤ 1 := by nlinarith only [hu0_nn, hu0_bd.2]
      have hεu : (ε * u 0) ^ 2 ≤ (1 / 1000) ^ 2 := by
        nlinarith only [hε0, hε1, hu0_sq, sq_nonneg ε]
      nlinarith only [hεu]
    exact (sq_le_sq₀ (rXY3D_bounds _).1 (by norm_num)).mp hsq
  have hw₀'_z : |w₀' 2| ≤ 1 / 2 := by
    have hwz : w₀' 2 = ε * u 2 := by
      simp only [w₀', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw₀2, zero_add]
    rw [hwz, abs_mul, abs_of_pos hε0]
    have hμ_le1 : μ / 40 + 2 * μ ^ 2 ≤ 1 := by nlinarith only [hμ0, hμ_small]
    have hu2_le := abs_le.mp hu2_bd
    have hu2_abs : |u 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hu2_le.1, hμ_le1, hμ0, hμ_small],
        by linarith only [hu2_le.2, hμ_le1]⟩
    nlinarith only [hε0, hε1, hu2_abs]
  have hw₀'_n : ‖w₀'‖ ≤ 1 := by
    have hsq : ‖w₀'‖ ^ 2 = rXY3D w₀' ^ 2 + w₀' 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, rXY3D_sq]
    have hr2 := pow_le_pow_left₀ (rXY3D_bounds _).1 hw₀'_r 2
    have hz2 := pow_le_pow_left₀ (abs_nonneg _) hw₀'_z 2; rw [sq_abs] at hz2
    nlinarith only [hsq, hr2, hz2, norm_nonneg w₀']
  have hw₀'B : Metric.ball w₀' (2 * R.g_max / R.γ) ⊆ R.U := by
    dsimp only [R]; rw [landscape3D_g_max, landscape3D_γ, landscape3D_U]; norm_num
    exact ball8_subset_valley3D hw₀'_n
  have hw₀'s := sharpProj_grad_lt_four hμ0 hμ_le hw₀'_r
  let φ := projFlow R w₀; let φ' := projFlow R w₀'
  have htrap := projFlow3D_trap_decay hμ0 hμ_le hw₀_r hw₀_z
  have htrap' := projFlow3D_trap_decay hμ0 hμ_le hw₀'_r hw₀'_z
  have hφ_deriv (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
      HasDerivAt (fun s ↦ φ s i) (projVecField R (φ t) i) t :=
    ((EuclideanSpace.proj i : Euc 3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_projFlow R hw₀B hw₀s ht))
  have hφ'_deriv (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
      HasDerivAt (fun s ↦ φ' s i) (projVecField R (φ' t) i) t :=
    ((EuclideanSpace.proj i : Euc 3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_projFlow R hw₀'B hw₀'s ht))
  let δ0 : ℝ → ℝ := fun s ↦ φ' s 0 - φ s 0
  let δ1 : ℝ → ℝ := fun s ↦ φ' s 1 - φ s 1
  let δ2 : ℝ → ℝ := fun s ↦ φ' s 2 - φ s 2
  let dxy : ℝ → ℝ := fun s ↦ rXY3D (φ' s - φ s)
  have hdxy0 : dxy 0 ≤ ε := by
    have hsq : dxy 0 ^ 2 ≤ ε ^ 2 := by
      dsimp [dxy, φ', φ]; rw [projFlow_zero, projFlow_zero, rXY3D_sq]
      simp only [w₀', add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul, hu_coords.2.1, mul_zero]
      have hu0_nn : 0 ≤ u 0 := by linarith only [hu0_bd.1, hμ_sq, hμ0, hμ_small]
      have hu0_sq : u 0 ^ 2 ≤ 1 := by nlinarith only [hu0_nn, hu0_bd.2]
      have heq : (ε * u 0) ^ 2 + 0 ^ 2 = ε ^ 2 * u 0 ^ 2 := by ring
      rw [heq]; nlinarith only [hu0_sq, sq_nonneg ε]
    exact (sq_le_sq₀ (rXY3D_bounds _).1 hε0.le).mp hsq
  have hdz0 : |δ2 0| ≤ μ * ε := by
    have hδ2 : δ2 0 = ε * u 2 := by
      dsimp [δ2, φ', φ]; rw [projFlow_zero, projFlow_zero]; simp [w₀']
    rw [hδ2, abs_mul, abs_of_pos hε0]
    have hu2_abs : |u 2| ≤ μ := abs_le.mpr
      ⟨by linarith only [(abs_le.mp hu2_bd).1, hμ_sq, hμ0],
       by linarith only [(abs_le.mp hu2_bd).2, hμ_sq, hμ0]⟩
    exact (mul_le_mul_of_nonneg_left hu2_abs hε0.le).trans_eq (mul_comm ε μ)
  have hdiff_on_T : ∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, |δ2 s| ≤ ε) →
      ∀ s ∈ Icc (0 : ℝ) T, dxy s ≤ 2 * ε * Real.exp (-3 / 2 * s) ∧ |δ2 s| ≤ 2 * μ * ε := by
    intro T hT hdz_T
    let E : ℝ → ℝ := fun s ↦ Real.exp (3 * s) * (δ0 s ^ 2 + δ1 s ^ 2)
    have hE_cont : ContinuousOn E (Icc 0 T) := fun s hs ↦
      ContinuousAt.continuousWithinAt <|
        ContinuousAt.mul (ContinuousAt.rexp (continuousAt_id.const_mul 3))
          (ContinuousAt.add (((hφ'_deriv 0 hs.1).sub (hφ_deriv 0 hs.1)).continuousAt.pow 2)
            (((hφ'_deriv 1 hs.1).sub (hφ_deriv 1 hs.1)).continuousAt.pow 2))
    have hE_deriv : ∀ s ∈ Ico (0 : ℝ) T, HasDerivWithinAt E
        (Real.exp (3 * s) * (3 * (δ0 s ^ 2 + δ1 s ^ 2) +
          2 * δ0 s * (projVecField R (φ' s) 0 - projVecField R (φ s) 0) +
          2 * δ1 s * (projVecField R (φ' s) 1 - projVecField R (φ s) 1)))
        (Ici s) s := fun s hs ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (3 * r)) (Real.exp (3 * s) * 3) s :=
        ((hasDerivAt_id' s).const_mul 3).exp.congr_deriv (by simp [mul_comm])
      have h0d : HasDerivAt δ0 (projVecField R (φ' s) 0 - projVecField R (φ s) 0) s :=
        (hφ'_deriv 0 hs.1).fun_sub (hφ_deriv 0 hs.1)
      have h1d : HasDerivAt δ1 (projVecField R (φ' s) 1 - projVecField R (φ s) 1) s :=
        (hφ'_deriv 1 hs.1).fun_sub (hφ_deriv 1 hs.1)
      have h0sq : HasDerivAt (fun r ↦ δ0 r ^ 2)
          (2 * δ0 s * (projVecField R (φ' s) 0 - projVecField R (φ s) 0)) s := by
        simp_rw [sq]
        exact (h0d.fun_mul h0d).congr_deriv (by ring)
      have h1sq : HasDerivAt (fun r ↦ δ1 r ^ 2)
          (2 * δ1 s * (projVecField R (φ' s) 1 - projVecField R (φ s) 1)) s := by
        simp_rw [sq]
        exact (h1d.fun_mul h1d).congr_deriv (by ring)
      exact ((hexp.fun_mul (h0sq.fun_add h1sq)).congr_deriv (by ring)).hasDerivWithinAt
    have hE0 : E 0 ≤ 2 * ε ^ 2 := by
      dsimp [E]; simp only [mul_zero, Real.exp_zero, one_mul]
      have h1 : dxy 0 ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (rXY3D_bounds _).1 hdxy0 2
      dsimp [dxy, δ0, δ1] at h1 ⊢; rw [rXY3D_sq] at h1
      simp only [PiLp.sub_apply] at h1
      nlinarith only [h1, sq_nonneg ε]
    have hE_le_Ico : ∀ s ∈ Ico (0 : ℝ) T, E s ≤ 2 * ε ^ 2 :=
      ODE.le_of_hasDerivWithinAt_nonpos_of_gt (hE_cont.mono Ico_subset_Icc_self) hE_deriv hE0
        fun s hs hgt ↦ by
          have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.le⟩
          have hdiff := projVecField3D_closedBall2_diff hμ0 hμ_le
            (htrap' s hs.1).1 (htrap s hs.1).1
          set rmax := max (rXY3D (φ' s)) (rXY3D (φ s))
          have hrmax_bd : rmax ≤ (1 / 5) * Real.exp (-3 / 2 * s) :=
            max_le (htrap' s hs.1).2.1 (htrap s hs.1).2.1
          have hS_bd : dxy s + rmax * |δ2 s| ≤ dxy s + (1 / 5) * ε * Real.exp (-3 / 2 * s) := by
            have h1 : rmax * |δ2 s| ≤ ((1 / 5 : ℝ) * Real.exp (-3 / 2 * s)) * ε :=
              mul_le_mul hrmax_bd (hdz_T s hsI) (abs_nonneg _) (by positivity)
            linarith only [h1]
          have hdsq : δ0 s ^ 2 + δ1 s ^ 2 = dxy s ^ 2 := by
            dsimp [dxy, δ0, δ1]; rw [rXY3D_sq]; rfl
          have hd0_le : |δ0 s| ≤ dxy s := (rXY3D_bounds (φ' s - φ s)).2.1
          have hd1_le : |δ1 s| ≤ dxy s := (rXY3D_bounds (φ' s - φ s)).2.2.1
          have hdxy_nn : 0 ≤ dxy s := (rXY3D_bounds (φ' s - φ s)).1
          have hrem0 := hdiff.1; have hrem1 := hdiff.2.1
          have hcross : 2 * δ0 s * (projVecField R (φ' s) 0 - projVecField R (φ s) 0) +
              2 * δ1 s * (projVecField R (φ' s) 1 - projVecField R (φ s) 1) ≤
              -4 * dxy s ^ 2 + 180 * μ * dxy s * (dxy s + (1 / 5) * ε * Real.exp (-3 / 2 * s)) :=
            by
            have ha0 : 2 * δ0 s * ((projVecField R (φ' s) 0 + 4 * φ' s 0) -
                (projVecField R (φ s) 0 + 4 * φ s 0)) ≤ 90 * μ * dxy s *
                (dxy s + rmax * |δ2 s|) := (le_abs_self _).trans <| by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              exact (mul_le_mul (mul_le_mul_of_nonneg_left hd0_le (by norm_num)) hrem0
                (abs_nonneg _) (by positivity)).trans_eq (by ring)
            have ha1 : 2 * δ1 s * ((projVecField R (φ' s) 1 + 2 * φ' s 1) -
                (projVecField R (φ s) 1 + 2 * φ s 1)) ≤ 90 * μ * dxy s *
                (dxy s + rmax * |δ2 s|) := (le_abs_self _).trans <| by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              exact (mul_le_mul (mul_le_mul_of_nonneg_left hd1_le (by norm_num)) hrem1
                (abs_nonneg _) (by positivity)).trans_eq (by ring)
            have hsm : 180 * μ * dxy s * (dxy s + rmax * |δ2 s|) ≤
                180 * μ * dxy s * (dxy s + (1 / 5) * ε * Real.exp (-3 / 2 * s)) :=
              mul_le_mul_of_nonneg_left hS_bd (by positivity)
            nlinarith only [ha0, ha1, hsm, hdsq, sq_nonneg (δ0 s)]
          have ham : 36 * μ * ε * dxy s * Real.exp (-3 / 2 * s) ≤
              (1 / 2) * dxy s ^ 2 + 648 * μ ^ 2 * ε ^ 2 * Real.exp (-3 * s) := by
            have hhalf : Real.exp (-3 / 2 * s) ^ 2 = Real.exp (-3 * s) := by
              rw [← Real.exp_nat_mul]; ring_nf
            have hsq : (dxy s - 36 * μ * ε * Real.exp (-3 / 2 * s)) ^ 2 =
                dxy s ^ 2 - 72 * μ * ε * dxy s * Real.exp (-3 / 2 * s) +
                  1296 * μ ^ 2 * ε ^ 2 * Real.exp (-3 * s) := by
              rw [sub_sq, mul_pow, mul_pow, mul_pow, hhalf]; ring
            linarith only [hsq, sq_nonneg (dxy s - 36 * μ * ε * Real.exp (-3 / 2 * s))]
          have hE_gt : 2 * ε ^ 2 < Real.exp (3 * s) * dxy s ^ 2 := by
            dsimp [E] at hgt; rwa [hdsq] at hgt
          have h180 : 180 * μ ≤ 1 / 4 := by linarith only [hμ_small]
          have h648 : 648 * μ ^ 2 ≤ 1 / 4 := by nlinarith only [hμ0, hμ_small]
          have hexp_mul : Real.exp (3 * s) * Real.exp (-3 * s) = 1 := by
            rw [← Real.exp_add, show 3 * s + -3 * s = 0 by ring, Real.exp_zero]
          refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
          have hcomb : 3 * (δ0 s ^ 2 + δ1 s ^ 2) +
              2 * δ0 s * (projVecField R (φ' s) 0 - projVecField R (φ s) 0) +
              2 * δ1 s * (projVecField R (φ' s) 1 - projVecField R (φ s) 1) ≤
              -(1 / 4) * dxy s ^ 2 + 648 * μ ^ 2 * ε ^ 2 * Real.exp (-3 * s) := by
            have hmu_dxy : 180 * μ * dxy s ^ 2 ≤ (1 / 4) * dxy s ^ 2 :=
              mul_le_mul_of_nonneg_right h180 (sq_nonneg _)
            linarith only [hcross, ham, hdsq, hmu_dxy]
          have hdamp : Real.exp (3 * s) * (-(1 / 4) * dxy s ^ 2 +
              648 * μ ^ 2 * ε ^ 2 * Real.exp (-3 * s)) ≤ 0 := by
            calc Real.exp (3 * s) * (-(1 / 4) * dxy s ^ 2 +
                  648 * μ ^ 2 * ε ^ 2 * Real.exp (-3 * s))
                = -(1 / 4) * (Real.exp (3 * s) * dxy s ^ 2) +
                  648 * μ ^ 2 * ε ^ 2 * (Real.exp (3 * s) * Real.exp (-3 * s)) := by ring
              _ ≤ -(1 / 4) * (2 * ε ^ 2) + (1 / 4) * ε ^ 2 := by
                  rw [hexp_mul, mul_one]
                  linarith only [hE_gt, mul_le_mul_of_nonneg_right h648 (sq_nonneg ε)]
              _ ≤ 0 := by nlinarith only [sq_nonneg ε]
          exact hcomb.trans (nonpos_of_mul_nonpos_right hdamp (Real.exp_pos (3 * s)))
    have hE_le : ∀ s ∈ Icc (0 : ℝ) T, E s ≤ 2 * ε ^ 2 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with hsT | hlt
      · rcases eq_or_lt_of_le hT with hT0 | hT_pos
        · rw [hsT, ← hT0]; exact hE0
        · have h_nhds : 𝓝[<] T ≤ 𝓝[Icc 0 T] T := le_inf nhdsWithin_le_nhds
            (le_principal_iff.mpr (Eventually.mono (Ico_mem_nhdsLT hT_pos) Ico_subset_Icc_self))
          subst hsT
          exact le_of_tendsto ((hE_cont s ⟨hT, le_rfl⟩).mono_left h_nhds)
            (Eventually.mono (Ico_mem_nhdsLT hT_pos) hE_le_Ico)
      · exact hE_le_Ico s ⟨hs.1, hlt⟩
    have hdxy_bd : ∀ s ∈ Icc (0 : ℝ) T, dxy s ≤ 2 * ε * Real.exp (-3 / 2 * s) := fun s hs ↦ by
      have h1 := hE_le s hs; dsimp [E] at h1
      have hsq : dxy s ^ 2 ≤ (2 * ε * Real.exp (-3 / 2 * s)) ^ 2 := by
        have hdsq : δ0 s ^ 2 + δ1 s ^ 2 = dxy s ^ 2 := by
          dsimp [dxy, δ0, δ1]; rw [rXY3D_sq]; rfl
        have hhalf : Real.exp (-3 / 2 * s) ^ 2 = Real.exp (-3 * s) := by
          rw [← Real.exp_nat_mul]; ring_nf
        have hexp_mul : Real.exp (-3 * s) * Real.exp (3 * s) = 1 := by
          rw [← Real.exp_add, show -3 * s + 3 * s = 0 by ring, Real.exp_zero]
        have hm := mul_le_mul_of_nonneg_left (hdsq ▸ h1) (Real.exp_pos (-3 * s)).le
        nlinarith only [hm, hexp_mul, hhalf, sq_nonneg ε]
      exact (sq_le_sq₀ (rXY3D_bounds _).1 (by positivity)).mp hsq
    intro s hs
    refine ⟨hdxy_bd s hs, ?_⟩
    have h1 := abs_sub_zero_le_exp_integral (f := δ2)
      (f' := fun r ↦ projVecField R (φ' r) 2 - projVecField R (φ r) 2)
      (C := 3 * μ * ε) (by norm_num : (-3 : ℝ) ≠ 0) hs.1
      (fun r hr ↦ ((hφ'_deriv 2 hr.1).sub (hφ_deriv 2 hr.1)).continuousAt.continuousWithinAt)
      (fun r hr ↦ ((hφ'_deriv 2 hr.1).sub (hφ_deriv 2 hr.1)).hasDerivWithinAt) fun r hr ↦ by
        have hrI : r ∈ Icc (0 : ℝ) T := ⟨hr.1, hr.2.le.trans hs.2⟩
        have hdiff := (projVecField3D_closedBall2_diff hμ0 hμ_le
          (htrap' r hr.1).1 (htrap r hr.1).1).2.2.1
        have hrmax : max (rXY3D (φ' r)) (rXY3D (φ r)) ≤ (1 / 5) * Real.exp (-3 / 2 * r) :=
          max_le (htrap' r hr.1).2.1 (htrap r hr.1).2.1
        have hrmax_nn : 0 ≤ max (rXY3D (φ' r)) (rXY3D (φ r)) :=
          le_max_of_le_left (rXY3D_bounds _).1
        have hS_le : dxy r + max (rXY3D (φ' r)) (rXY3D (φ r)) * |δ2 r| ≤
            3 * ε * Real.exp (-3 / 2 * r) := by
          have h1 := hdxy_bd r hrI
          have h2 : max (rXY3D (φ' r)) (rXY3D (φ r)) * |δ2 r| ≤
              ((1 / 5 : ℝ) * Real.exp (-3 / 2 * r)) * ε :=
            mul_le_mul hrmax (hdz_T r hrI) (abs_nonneg _) (by positivity)
          have hpos : 0 ≤ ε * Real.exp (-3 / 2 * r) := by positivity
          linarith only [h1, h2, hpos]
        have hhalf : Real.exp (-3 / 2 * r) * Real.exp (-3 / 2 * r) = Real.exp (-3 * r) := by
          rw [← Real.exp_add]; ring_nf
        have hS_le' : rXY3D (φ' r - φ r) + max (rXY3D (φ' r)) (rXY3D (φ r)) * |φ' r 2 - φ r 2| ≤
            3 * ε * Real.exp (-3 / 2 * r) := hS_le
        have hS_nn : 0 ≤ rXY3D (φ' r - φ r) +
            max (rXY3D (φ' r)) (rXY3D (φ r)) * |φ' r 2 - φ r 2| :=
          add_nonneg (rXY3D_bounds _).1 (mul_nonneg hrmax_nn (abs_nonneg _))
        have h5 : 5 * μ * max (rXY3D (φ' r)) (rXY3D (φ r)) *
            (rXY3D (φ' r - φ r) + max (rXY3D (φ' r)) (rXY3D (φ r)) * |φ' r 2 - φ r 2|) ≤
            5 * μ * ((1 / 5 : ℝ) * Real.exp (-3 / 2 * r)) * (3 * ε * Real.exp (-3 / 2 * r)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrmax (by positivity)) hS_le'
            hS_nn (by positivity)
        refine hdiff.trans (h5.trans_eq ?_)
        rw [show 5 * μ * ((1 / 5 : ℝ) * Real.exp (-3 / 2 * r)) *
          (3 * ε * Real.exp (-3 / 2 * r)) =
          3 * μ * ε * (Real.exp (-3 / 2 * r) * Real.exp (-3 / 2 * r)) by ring, hhalf]
    have hneg : (3 * μ * ε / (-3)) * (Real.exp (-3 * s) - 1) ≤ μ * ε := by
      have h1 := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-3 * s) ≤ 1 by
        linarith only [Real.exp_pos (-3 * s)]) (mul_nonneg hμ0 hε0.le)
      linarith only [h1]
    have htri := abs_sub_le (δ2 s) (δ2 0) 0
    simp only [sub_zero] at htri
    linarith only [htri, h1, hdz0, hneg]
  have hglobal : ∀ t ≥ 0, dxy t ≤ 2 * ε * Real.exp (-3 / 2 * t) ∧ |δ2 t| ≤ 2 * μ * ε := by
    have hdz_global : ∀ t ≥ 0, |δ2 t| ≤ ε := by
      by_contra hnot; push Not at hnot
      let Bad : Set ℝ := {t : ℝ | 0 ≤ t ∧ ε ≤ |δ2 t|}
      have hBad_ne : Bad.Nonempty := by obtain ⟨t, ht0, hlt⟩ := hnot; exact ⟨t, ht0, hlt.le⟩
      have hδ2_cont : ContinuousOn δ2 (Ici 0) := fun t ht ↦
        ((hφ'_deriv 2 ht).sub (hφ_deriv 2 ht)).continuousAt.continuousWithinAt
      have hBad_closed : IsClosed (Subtype.val ⁻¹' Bad : Set (Ici (0 : ℝ))) := by
        have hsub : (Subtype.val ⁻¹' Bad : Set (Ici (0 : ℝ))) =
            (fun t : Ici (0 : ℝ) ↦ |δ2 t.1|) ⁻¹' Ici ε := by
          ext ⟨t, ht⟩; simp [Bad, show 0 ≤ t from ht]
        rw [hsub]
        exact isClosed_Ici.preimage ((continuousOn_iff_continuous_domRestrict.mp hδ2_cont).abs)
      have hBad_bdd : BddBelow Bad := ⟨0, fun _ h ↦ h.1⟩
      set tstar := sInf Bad
      have htstar_0 : 0 ≤ tstar := le_csInf hBad_ne fun _ h ↦ h.1
      have htstar_mem : tstar ∈ Bad := by
        have hcl : (⟨tstar, htstar_0⟩ : Ici (0 : ℝ)) ∈
            closure (Subtype.val ⁻¹' Bad : Set (Ici (0 : ℝ))) := by
          rw [Metric.mem_closure_iff]; intro η hη
          obtain ⟨b, hbBad, hlt⟩ := Real.lt_sInf_add_pos hBad_ne hη
          refine ⟨⟨b, hbBad.1⟩, hbBad, ?_⟩
          have hle : tstar ≤ b := csInf_le hBad_bdd hbBad
          have hlt' : b < tstar + η := hlt
          simp only [Subtype.dist_eq, Real.dist_eq, abs_sub_comm tstar b,
            abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith only [hlt']
        rw [hBad_closed.closure_eq] at hcl; exact hcl
      have hlt_dz : ∀ s ∈ Ico (0 : ℝ) tstar, |δ2 s| < ε := fun s hs ↦ by
        by_contra hge; exact absurd (csInf_le hBad_bdd ⟨hs.1, not_lt.mp hge⟩) hs.2.not_ge
      have h0_not : (0 : ℝ) ∉ Bad := fun h ↦ by
        have hμ_lt : μ < 1 := by linarith only [hμ_small]
        nlinarith only [hdz0, h.2, hε0, hμ_lt]
      have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_0 fun h ↦ h0_not (h ▸ htstar_mem)
      have hdz_star : ∀ s ∈ Icc (0 : ℝ) tstar, |δ2 s| ≤ ε := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hslt
        · have htend : Tendsto (fun r ↦ |δ2 r|) (𝓝[<] tstar) (𝓝 |δ2 tstar|) :=
            ((hδ2_cont tstar htstar_0).continuousAt
              (Ici_mem_nhds htstar_pos)).abs.mono_left nhdsWithin_le_nhds
          exact le_of_tendsto htend <|
            mem_of_superset (Ioo_mem_nhdsLT htstar_pos) fun r hr ↦ (hlt_dz r ⟨hr.1.le, hr.2⟩).le
        · exact (hlt_dz s ⟨hs.1, hslt⟩).le
      have h2mu := (hdiff_on_T tstar htstar_0 hdz_star tstar ⟨htstar_0, le_rfl⟩).2
      have h2mu_lt : 2 * μ < 1 := by linarith only [hμ_small]
      nlinarith only [htstar_mem.2, h2mu, hε0, h2mu_lt]
    intro t ht; exact hdiff_on_T t ht (fun s hs ↦ hdz_global s hs.1) t ⟨ht, le_rfl⟩
  have hφ0_bd : ∀ t ≥ 0, |φ t 0| ≤ μ * Real.exp (-3 / 2 * t) := fun t ht ↦ by
    have h1 := abs_sub_zero_le_exp_integral (f := fun s ↦ Real.exp (4 * s) * φ s 0)
      (f' := fun s ↦ Real.exp (4 * s) * (projVecField R (φ s) 0 + 4 * φ s 0))
      (C := μ) (by norm_num : (5 / 2 : ℝ) ≠ 0) ht
      (fun s hs ↦ ContinuousAt.continuousWithinAt <|
        ContinuousAt.mul (ContinuousAt.rexp (continuousAt_id.const_mul 4))
          (hφ_deriv 0 hs.1).continuousAt)
      (fun s hs ↦ by
        have hexp : HasDerivAt (fun r ↦ Real.exp (4 * r)) (Real.exp (4 * s) * 4) s :=
          ((hasDerivAt_id' s).const_mul 4).exp.congr_deriv (by simp [mul_comm])
        exact ((hexp.fun_mul (hφ_deriv 0 hs.1)).congr_deriv (by ring)).hasDerivWithinAt)
      fun s hs ↦ by
        have hf0 := (projVecField3D_closedBall2_bounds hμ0 hμ_le (htrap s hs.1).1).1
        have hrm := (htrap s hs.1).2.1
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (4 * s) * Real.exp (-3 / 2 * s) = Real.exp (5 / 2 * s) := by
          rw [← Real.exp_add]; ring_nf
        have h2 : 5 * μ * rXY3D (φ s) ≤ μ * Real.exp (-3 / 2 * s) := by
          exact (mul_le_mul_of_nonneg_left hrm (by positivity)).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left (hf0.trans h2) (Real.exp_pos _).le).trans_eq <| by
          rw [show Real.exp (4 * s) * (μ * Real.exp (-3 / 2 * s)) =
            μ * (Real.exp (4 * s) * Real.exp (-3 / 2 * s)) by ring, hexp]
    simp only [mul_zero, Real.exp_zero, φ, projFlow_zero, show w₀ 0 = 0 by simp [w₀],
      sub_zero] at h1
    have hle : Real.exp (4 * t) * |φ t 0| ≤ μ * Real.exp (5 / 2 * t) := by
      have hexp_pos : 0 < Real.exp (5 / 2 * t) := Real.exp_pos _
      rw [← abs_of_pos (Real.exp_pos (4 * t)), ← abs_mul]
      have h2 : μ / (5 / 2) * (Real.exp (5 / 2 * t) - 1) ≤ μ * Real.exp (5 / 2 * t) := by
        nlinarith only [hμ0, hexp_pos]
      exact h1.trans h2
    have hexp : Real.exp (-4 * t) * Real.exp (4 * t) = 1 := by
      rw [← Real.exp_add, show -4 * t + 4 * t = 0 by ring, Real.exp_zero]
    have hexp2 : Real.exp (-4 * t) * Real.exp (5 / 2 * t) = Real.exp (-3 / 2 * t) := by
      rw [← Real.exp_add]; ring_nf
    calc |φ t 0| = Real.exp (-4 * t) * (Real.exp (4 * t) * |φ t 0|) := by
          rw [← mul_assoc, hexp, one_mul]
      _ ≤ Real.exp (-4 * t) * (μ * Real.exp (5 / 2 * t)) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = μ * Real.exp (-3 / 2 * t) := by
          rw [show Real.exp (-4 * t) * (μ * Real.exp (5 / 2 * t)) =
            μ * (Real.exp (-4 * t) * Real.exp (5 / 2 * t)) by ring, hexp2]
  have hφ1_bd : ∀ t ≥ 0, |φ t 1 - (1 / 10) * Real.exp (-2 * t)| ≤ 2 * μ * Real.exp (-3 / 2 * t) :=
    fun t ht ↦ by
    have h1 := abs_sub_zero_le_exp_integral (f := fun s ↦ Real.exp (2 * s) * φ s 1)
      (f' := fun s ↦ Real.exp (2 * s) * (projVecField R (φ s) 1 + 2 * φ s 1))
      (C := μ) (by norm_num : (1 / 2 : ℝ) ≠ 0) ht
      (fun s hs ↦ ContinuousAt.continuousWithinAt <|
        ContinuousAt.mul (ContinuousAt.rexp (continuousAt_id.const_mul 2))
          (hφ_deriv 1 hs.1).continuousAt)
      (fun s hs ↦ by
        have hexp : HasDerivAt (fun r ↦ Real.exp (2 * r)) (Real.exp (2 * s) * 2) s :=
          ((hasDerivAt_id' s).const_mul 2).exp.congr_deriv (by simp [mul_comm])
        exact ((hexp.fun_mul (hφ_deriv 1 hs.1)).congr_deriv (by ring)).hasDerivWithinAt)
      fun s hs ↦ by
        have hf1 := (projVecField3D_closedBall2_bounds hμ0 hμ_le (htrap s hs.1).1).2.1
        have hrm := (htrap s hs.1).2.1
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (2 * s) * Real.exp (-3 / 2 * s) = Real.exp (1 / 2 * s) := by
          rw [← Real.exp_add]; ring_nf
        have h2 : 5 * μ * rXY3D (φ s) ≤ μ * Real.exp (-3 / 2 * s) :=
          (mul_le_mul_of_nonneg_left hrm (by positivity)).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left (hf1.trans h2) (Real.exp_pos _).le).trans_eq <| by
          rw [show Real.exp (2 * s) * (μ * Real.exp (-3 / 2 * s)) =
            μ * (Real.exp (2 * s) * Real.exp (-3 / 2 * s)) by ring, hexp]
    simp only [mul_zero, Real.exp_zero, one_mul, φ, projFlow_zero,
      show w₀ 1 = 1 / 10 by simp [w₀]] at h1
    have hle : |Real.exp (2 * t) * φ t 1 - 1 / 10| ≤ 2 * μ * Real.exp (1 / 2 * t) := by
      nlinarith only [h1, hμ0, Real.exp_pos (1 / 2 * t)]
    have hexp_inv : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero]
    have hexp_mul : Real.exp (-2 * t) * Real.exp (1 / 2 * t) = Real.exp (-3 / 2 * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [show φ t 1 - (1 / 10) * Real.exp (-2 * t) =
      Real.exp (-2 * t) * (Real.exp (2 * t) * φ t 1 - 1 / 10) by
        rw [mul_sub, ← mul_assoc, hexp_inv, one_mul, mul_comm (1 / 10)],
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * t)).le).trans_eq (by
      rw [← mul_assoc, mul_comm (Real.exp (-2 * t)), mul_assoc, hexp_mul])
  have hS_step : ∀ s ≥ 0, dxy s + max (rXY3D (φ' s)) (rXY3D (φ s)) * |δ2 s| ≤
      3 * ε * Real.exp (-3 / 2 * s) := fun s hs ↦ by
    have h1 := (hglobal s hs).1; have h2 := (hglobal s hs).2
    have hrm : max (rXY3D (φ' s)) (rXY3D (φ s)) ≤ (1 / 5) * Real.exp (-3 / 2 * s) :=
      max_le (htrap' s hs).2.1 (htrap s hs).2.1
    have h2mu : 2 * μ ≤ 1 := by linarith only [hμ_small]
    have hmul := mul_le_mul hrm h2 (abs_nonneg _) (by positivity)
    have hmul2 : (1 / 5 : ℝ) * Real.exp (-3 / 2 * s) * (2 * μ * ε) ≤
        ε * Real.exp (-3 / 2 * s) := by
      calc (1 / 5 : ℝ) * Real.exp (-3 / 2 * s) * (2 * μ * ε)
          = (2 * μ) * ((1 / 5 : ℝ) * (ε * Real.exp (-3 / 2 * s))) := by ring
        _ ≤ 1 * ((1 / 5 : ℝ) * (ε * Real.exp (-3 / 2 * s))) :=
            mul_le_mul_of_nonneg_right h2mu (by positivity)
        _ ≤ ε * Real.exp (-3 / 2 * s) := by
            have hpos : 0 ≤ ε * Real.exp (-3 / 2 * s) := by positivity
            linarith only [hpos]
    linarith only [h1, hmul, hmul2]
  have hδ0_bd : ∀ t ≥ 0, |δ0 t - ε * Real.exp (-4 * t)| ≤ 55 * μ * ε * Real.exp (-3 / 2 * t) :=
    fun t ht ↦ by
    have h1 := abs_sub_zero_le_exp_integral (f := fun s ↦ Real.exp (4 * s) * δ0 s)
      (f' := fun s ↦ Real.exp (4 * s) *
        ((projVecField R (φ' s) 0 + 4 * φ' s 0) - (projVecField R (φ s) 0 + 4 * φ s 0)))
      (C := 135 * μ * ε) (by norm_num : (5 / 2 : ℝ) ≠ 0) ht
      (fun s hs ↦ ContinuousAt.continuousWithinAt <|
        ContinuousAt.mul (ContinuousAt.rexp (continuousAt_id.const_mul 4))
          ((hφ'_deriv 0 hs.1).sub (hφ_deriv 0 hs.1)).continuousAt)
      (fun s hs ↦ by
        have hexp : HasDerivAt (fun r ↦ Real.exp (4 * r)) (Real.exp (4 * s) * 4) s :=
          ((hasDerivAt_id' s).const_mul 4).exp.congr_deriv (by simp [mul_comm])
        exact ((hexp.fun_mul ((hφ'_deriv 0 hs.1).sub (hφ_deriv 0 hs.1))).congr_deriv
          (by dsimp only [δ0, Pi.sub_apply]; ring)).hasDerivWithinAt)
      fun s hs ↦ by
        have hf0 := (projVecField3D_closedBall2_diff hμ0 hμ_le
          (htrap' s hs.1).1 (htrap s hs.1).1).1
        have hS := hS_step s hs.1
        dsimp only [dxy, δ2] at hS
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (4 * s) * Real.exp (-3 / 2 * s) = Real.exp (5 / 2 * s) := by
          rw [← Real.exp_add]; ring_nf
        have h2 : 45 * μ * (rXY3D (φ' s - φ s) +
            max (rXY3D (φ' s)) (rXY3D (φ s)) * |φ' s 2 - φ s 2|) ≤
            135 * μ * ε * Real.exp (-3 / 2 * s) :=
          (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left (hf0.trans h2) (Real.exp_pos _).le).trans_eq <| by
          rw [show Real.exp (4 * s) * (135 * μ * ε * Real.exp (-3 / 2 * s)) =
            135 * μ * ε * (Real.exp (4 * s) * Real.exp (-3 / 2 * s)) by ring, hexp]
    have hδ0_zero : δ0 0 = ε * u 0 := by
      dsimp [δ0, φ', φ]; rw [projFlow_zero, projFlow_zero]; simp [w₀']
    rw [mul_zero, Real.exp_zero, one_mul, hδ0_zero] at h1
    have hle : |Real.exp (4 * t) * δ0 t - ε * u 0| ≤ 54 * μ * ε * Real.exp (5 / 2 * t) := by
      nlinarith only [h1, hμ0, hε0, Real.exp_pos (5 / 2 * t)]
    have hexp_inv : Real.exp (-4 * t) * Real.exp (4 * t) = 1 := by
      rw [← Real.exp_add, show -4 * t + 4 * t = 0 by ring, Real.exp_zero]
    have hexp_mul : Real.exp (-4 * t) * Real.exp (5 / 2 * t) = Real.exp (-3 / 2 * t) := by
      rw [← Real.exp_add]; ring_nf
    have hpart1 : |δ0 t - ε * u 0 * Real.exp (-4 * t)| ≤ 54 * μ * ε * Real.exp (-3 / 2 * t) := by
      rw [show δ0 t - ε * u 0 * Real.exp (-4 * t) =
        Real.exp (-4 * t) * (Real.exp (4 * t) * δ0 t - ε * u 0) by
          rw [mul_sub, ← mul_assoc, hexp_inv, one_mul, mul_comm (ε * u 0)],
        abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos (-4 * t)).le).trans_eq (by
        rw [← mul_assoc, mul_comm (Real.exp (-4 * t)), mul_assoc, hexp_mul])
    have hpart2 : |ε * u 0 * Real.exp (-4 * t) - ε * Real.exp (-4 * t)| ≤
        μ * ε * Real.exp (-3 / 2 * t) := by
      rw [show ε * u 0 * Real.exp (-4 * t) - ε * Real.exp (-4 * t) =
        ε * Real.exp (-4 * t) * (u 0 - 1) by ring, abs_mul,
        abs_of_pos (mul_pos hε0 (Real.exp_pos _))]
      have hu_err : |u 0 - 1| ≤ μ := by
        have h1 : |u 0 - 1| ≤ μ ^ 2 := abs_le.mpr ⟨by linarith [hu0_bd.1], by linarith [hu0_bd.2]⟩
        exact h1.trans (by nlinarith only [hμ0, hμ_small])
      have hexp_le : Real.exp (-4 * t) ≤ Real.exp (-3 / 2 * t) :=
        Real.exp_le_exp.mpr (by linarith only [ht])
      exact (mul_le_mul_of_nonneg_left hu_err (by positivity)).trans (by
        rw [show ε * Real.exp (-4 * t) * μ = μ * ε * Real.exp (-4 * t) by ring]
        gcongr)
    rw [show δ0 t - ε * Real.exp (-4 * t) =
      (δ0 t - ε * u 0 * Real.exp (-4 * t)) + (ε * u 0 * Real.exp (-4 * t) - ε * Real.exp (-4 * t))
      by ring]
    exact (abs_add_le _ _).trans (by linarith only [hpart1, hpart2])
  have hδ1_bd : ∀ t ≥ 0, |δ1 t| ≤ 270 * μ * ε * Real.exp (-3 / 2 * t) := fun t ht ↦ by
    have h1 := abs_sub_zero_le_exp_integral (f := fun s ↦ Real.exp (2 * s) * δ1 s)
      (f' := fun s ↦ Real.exp (2 * s) *
        ((projVecField R (φ' s) 1 + 2 * φ' s 1) - (projVecField R (φ s) 1 + 2 * φ s 1)))
      (C := 135 * μ * ε) (by norm_num : (1 / 2 : ℝ) ≠ 0) ht
      (fun s hs ↦ ContinuousAt.continuousWithinAt <|
        ContinuousAt.mul (ContinuousAt.rexp (continuousAt_id.const_mul 2))
          ((hφ'_deriv 1 hs.1).sub (hφ_deriv 1 hs.1)).continuousAt)
      (fun s hs ↦ by
        have hexp : HasDerivAt (fun r ↦ Real.exp (2 * r)) (Real.exp (2 * s) * 2) s :=
          ((hasDerivAt_id' s).const_mul 2).exp.congr_deriv (by simp [mul_comm])
        exact ((hexp.fun_mul ((hφ'_deriv 1 hs.1).sub (hφ_deriv 1 hs.1))).congr_deriv
          (by dsimp only [δ1, Pi.sub_apply]; ring)).hasDerivWithinAt)
      fun s hs ↦ by
        have hf1 := (projVecField3D_closedBall2_diff hμ0 hμ_le
          (htrap' s hs.1).1 (htrap s hs.1).1).2.1
        have hS := hS_step s hs.1
        dsimp only [dxy, δ2] at hS
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (2 * s) * Real.exp (-3 / 2 * s) = Real.exp (1 / 2 * s) := by
          rw [← Real.exp_add]; ring_nf
        have h2 : 45 * μ * (rXY3D (φ' s - φ s) +
            max (rXY3D (φ' s)) (rXY3D (φ s)) * |φ' s 2 - φ s 2|) ≤
            135 * μ * ε * Real.exp (-3 / 2 * s) :=
          (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left (hf1.trans h2) (Real.exp_pos _).le).trans_eq <| by
          rw [show Real.exp (2 * s) * (135 * μ * ε * Real.exp (-3 / 2 * s)) =
            135 * μ * ε * (Real.exp (2 * s) * Real.exp (-3 / 2 * s)) by ring, hexp]
    have hδ1_zero : δ1 0 = 0 := by
      dsimp [δ1, φ', φ]; rw [projFlow_zero, projFlow_zero]
      simp [w₀', hu_coords.2.1]
    rw [mul_zero, Real.exp_zero, one_mul, hδ1_zero, sub_zero] at h1
    have hle : Real.exp (2 * t) * |δ1 t| ≤ 270 * μ * ε * Real.exp (1 / 2 * t) := by
      rw [← abs_of_pos (Real.exp_pos (2 * t)), ← abs_mul]
      have h2 : 135 * μ * ε / (1 / 2) * (Real.exp (1 / 2 * t) - 1) ≤
          270 * μ * ε * Real.exp (1 / 2 * t) := by
        have hexp_pos : 0 < Real.exp (1 / 2 * t) := Real.exp_pos _
        nlinarith only [hμ0, hε0, hexp_pos]
      exact h1.trans h2
    have hexp_inv : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero]
    have hexp_mul : Real.exp (-2 * t) * Real.exp (1 / 2 * t) = Real.exp (-3 / 2 * t) := by
      rw [← Real.exp_add]; ring_nf
    calc |δ1 t| = Real.exp (-2 * t) * (Real.exp (2 * t) * |δ1 t|) := by
          rw [← mul_assoc, hexp_inv, one_mul]
      _ ≤ Real.exp (-2 * t) * (270 * μ * ε * Real.exp (1 / 2 * t)) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = 270 * μ * ε * Real.exp (-3 / 2 * t) := by
          rw [show Real.exp (-2 * t) * (270 * μ * ε * Real.exp (1 / 2 * t)) =
            270 * μ * ε * (Real.exp (-2 * t) * Real.exp (1 / 2 * t)) by ring, hexp_mul]
  have hF_bd : ∀ T ≥ 0, |δ2 T - δ2 0 + (1 / 30 : ℝ) * μ * ε * (1 - Real.exp (-6 * T))| ≤
      2000 * μ ^ 2 * ε := fun T hT ↦ by
    let F : ℝ → ℝ := fun s ↦ δ2 s - δ2 0 + (1 / 30 : ℝ) * μ * ε * (1 - Real.exp (-6 * s))
    have hF_bd := abs_sub_zero_le_exp_integral (f := F)
      (f' := fun s ↦ projVecField R (φ' s) 2 - projVecField R (φ s) 2 +
        (1 / 5 : ℝ) * μ * ε * Real.exp (-6 * s))
      (C := 3700 * μ ^ 2 * ε) (by norm_num : (-3 : ℝ) ≠ 0) hT
      (fun s hs ↦ (((((hφ'_deriv 2 hs.1).sub (hφ_deriv 2 hs.1)).sub_const _).add
        (((hasDerivAt_const s 1).sub
          (((hasDerivAt_id' s).const_mul (-6)).exp)).const_mul _)).continuousAt).continuousWithinAt)
      (fun s hs ↦ by
        have h1 : HasDerivAt (fun r ↦ (1 / 30 : ℝ) * μ * ε * (1 - Real.exp (-6 * r)))
            ((1 / 5 : ℝ) * μ * ε * Real.exp (-6 * s)) s := by
          have hexp : HasDerivAt (fun r ↦ Real.exp (-6 * r)) (Real.exp (-6 * s) * (-6)) s :=
            ((hasDerivAt_id' s).const_mul (-6)).exp.congr_deriv (by simp [mul_comm])
          exact (((hasDerivAt_const s (1 : ℝ)).sub hexp).const_mul
            ((1 / 30 : ℝ) * μ * ε)).congr_deriv (by ring)
        exact (((hφ'_deriv 2 hs.1).sub (hφ_deriv 2 hs.1)).sub_const (δ2 0)).add h1
          |>.hasDerivWithinAt)
      fun s hs ↦ by
        have hs0 := hs.1
        obtain ⟨_, _, _, hc3'⟩ := projVecField3D_coords hμ (φ' s)
        obtain ⟨_, _, _, hc3⟩ := projVecField3D_coords hμ (φ s)
        have hE_diff := (projVecField3D_closedBall2_diff hμ0 hμ_le
          (htrap' s hs0).1 (htrap s hs0).1).2.2.2
        have hS := hS_step s hs0
        dsimp only [dxy, δ2] at hS
        have hrm : max (rXY3D (φ' s)) (rXY3D (φ s)) ≤ (1 / 5) * Real.exp (-3 / 2 * s) :=
          max_le (htrap' s hs0).2.1 (htrap s hs0).2.1
        have hrm_nn : 0 ≤ max (rXY3D (φ' s)) (rXY3D (φ s)) :=
          le_max_of_le_left (rXY3D_bounds _).1
        have hS_nn : 0 ≤ rXY3D (φ' s - φ s) +
            max (rXY3D (φ' s)) (rXY3D (φ s)) * |φ' s 2 - φ s 2| :=
          add_nonneg (rXY3D_bounds _).1 (mul_nonneg hrm_nn (abs_nonneg _))
        have hE_le : |vfE3D μ (φ' s) - vfE3D μ (φ s)| ≤ 3600 * μ ^ 2 * ε * Real.exp (-3 * s) := by
          have hhalf : Real.exp (-3 / 2 * s) * Real.exp (-3 / 2 * s) = Real.exp (-3 * s) := by
            rw [← Real.exp_add]; ring_nf
          have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hrm (by positivity : 0 ≤ 6000 * μ ^ 2))
            hS hS_nn (by positivity)
          exact hE_diff.trans (hmul.trans_eq <| by
            rw [show 6000 * μ ^ 2 * (1 / 5 * Real.exp (-3 / 2 * s)) *
                  (3 * ε * Real.exp (-3 / 2 * s)) =
                3600 * μ ^ 2 * ε *
                  (Real.exp (-3 / 2 * s) * Real.exp (-3 / 2 * s)) by ring, hhalf])
        have hφ0s := hφ0_bd s hs0; have hφ1s := hφ1_bd s hs0
        have hδ0s := hδ0_bd s hs0; have hδ1s := hδ1_bd s hs0
        have hφ1_le : |φ s 1| ≤ (1 / 5) * Real.exp (-3 / 2 * s) := by
          have hexp2 : Real.exp (-2 * s) ≤ Real.exp (-3 / 2 * s) :=
            Real.exp_le_exp.mpr (by linarith only [hs0])
          have htri := abs_sub_le (φ s 1) ((1 / 10) * Real.exp (-2 * s)) 0
          simp only [sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
            abs_of_pos (Real.exp_pos _)] at htri
          have h2mu : 2 * μ ≤ 1 / 10 := by linarith only [hμ_small]
          have h2mu_e : 2 * μ * Real.exp (-3 / 2 * s) ≤ (1 / 10) * Real.exp (-3 / 2 * s) :=
            mul_le_mul_of_nonneg_right h2mu (Real.exp_pos _).le
          linarith only [htri, hφ1s, hexp2, h2mu_e]
        have hφ'0_le : |φ' s 0| ≤ (1 / 100) * Real.exp (-3 / 2 * s) := by
          have hδ0_abs : |δ0 s| ≤ 2 * ε * Real.exp (-3 / 2 * s) := by
            simpa only [PiLp.sub_apply] using
              (rXY3D_bounds (φ' s - φ s)).2.1.trans (hglobal s hs0).1
          have h1 : |φ' s 0| ≤ |φ s 0| + |δ0 s| := by
            rw [show φ' s 0 = φ s 0 + δ0 s by dsimp [δ0]; ring]; exact abs_add_le _ _
          have hcoef : μ + 2 * ε ≤ 1 / 100 := by linarith only [hμ_small, hε0, hε1]
          have hmul := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos (-3 / 2 * s)).le
          linarith only [h1, hφ0s, hδ0_abs, hmul]
        have hφ'2_le : |φ' s 2| ≤ 2 * μ := by
          have hw'z : |w₀' 2| ≤ μ := by
            have hu2_abs : |u 2| ≤ μ := abs_le.mpr
              ⟨by linarith only [(abs_le.mp hu2_bd).1, hμ_sq, hμ0],
               by linarith only [(abs_le.mp hu2_bd).2, hμ_sq, hμ0]⟩
            rw [show w₀' 2 = ε * u 2 by simp [w₀', w₀], abs_mul, abs_of_pos hε0]
            nlinarith only [hu2_abs, hε0, hε1, hμ0]
          have ht := (htrap' s hs0).2.2
          have htri := abs_sub_le (φ' s 2) (w₀' 2) 0
          simp only [sub_zero] at htri
          linarith only [htri, ht, hw'z]
        have hsplit : φ' s 0 * φ' s 1 * Real.cos (φ' s 2) - φ s 0 * φ s 1 * Real.cos (φ s 2) -
            (1 / 10 : ℝ) * ε * Real.exp (-6 * s) =
            ((δ0 s - ε * Real.exp (-4 * s)) * φ s 1 +
              ε * Real.exp (-4 * s) * (φ s 1 - (1 / 10) * Real.exp (-2 * s)) +
              φ' s 0 * δ1 s) * Real.cos (φ' s 2) +
            (1 / 10 : ℝ) * ε * Real.exp (-6 * s) * (Real.cos (φ' s 2) - 1) +
            φ s 0 * φ s 1 * (Real.cos (φ' s 2) - Real.cos (φ s 2)) := by
          dsimp [δ0, δ1]
          have hexp6 : Real.exp (-4 * s) * Real.exp (-2 * s) = Real.exp (-6 * s) := by
            rw [← Real.exp_add]; ring_nf
          rw [← hexp6]; ring
        have hhalf : Real.exp (-3 / 2 * s) * Real.exp (-3 / 2 * s) = Real.exp (-3 * s) := by
          rw [← Real.exp_add]; ring_nf
        have hexp6_le3 : Real.exp (-6 * s) ≤ Real.exp (-3 * s) :=
          Real.exp_le_exp.mpr (by linarith only [hs0])
        have hexp4_le15 : Real.exp (-4 * s) ≤ Real.exp (-3 / 2 * s) :=
          Real.exp_le_exp.mpr (by linarith only [hs0])
        have ht1 : |(δ0 s - ε * Real.exp (-4 * s)) * φ s 1| ≤
            11 * μ * ε * Real.exp (-3 * s) := by
          rw [abs_mul]
          exact (mul_le_mul hδ0s hφ1_le (abs_nonneg _) (by positivity)).trans_eq
            (by rw [show 55 * μ * ε * Real.exp (-3 / 2 * s) * ((1 / 5) * Real.exp (-3 / 2 * s)) =
              11 * μ * ε * (Real.exp (-3 / 2 * s) * Real.exp (-3 / 2 * s)) by ring, hhalf])
        have ht2 : |ε * Real.exp (-4 * s) * (φ s 1 - (1 / 10) * Real.exp (-2 * s))| ≤
            2 * μ * ε * Real.exp (-3 * s) := by
          rw [abs_mul, abs_of_pos (mul_pos hε0 (Real.exp_pos _))]
          exact (mul_le_mul_of_nonneg_left hφ1s (by positivity)).trans <|
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp4_le15 hε0.le)
              (by positivity)).trans_eq (by
                rw [show ε * Real.exp (-3 / 2 * s) * (2 * μ * Real.exp (-3 / 2 * s)) =
                  2 * μ * ε * (Real.exp (-3 / 2 * s) * Real.exp (-3 / 2 * s)) by ring, hhalf])
        have ht3 : |φ' s 0 * δ1 s| ≤ 3 * μ * ε * Real.exp (-3 * s) := by
          rw [abs_mul]
          have hmul := mul_le_mul hφ'0_le hδ1s (abs_nonneg _) (by positivity)
          have hcoef : (270 : ℝ) / 100 ≤ 3 := by norm_num
          have hle3 :=
            mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ μ * ε * Real.exp (-3 * s))
          calc |φ' s 0| * |δ1 s|
              ≤ (1 / 100 * Real.exp (-3 / 2 * s)) * (270 * μ * ε * Real.exp (-3 / 2 * s)) := hmul
            _ = (270 / 100 : ℝ) * (μ * ε * Real.exp (-3 * s)) := by
                rw [show (1 / 100 * Real.exp (-3 / 2 * s)) * (270 * μ * ε * Real.exp (-3 / 2 * s)) =
                  (270 / 100 : ℝ) *
                    (μ * ε * (Real.exp (-3 / 2 * s) * Real.exp (-3 / 2 * s))) by ring, hhalf]
            _ ≤ 3 * μ * ε * Real.exp (-3 * s) := by linarith only [hle3]
        have ht4 : |(1 / 10 : ℝ) * ε * Real.exp (-6 * s) * (Real.cos (φ' s 2) - 1)| ≤
            μ * ε * Real.exp (-3 * s) := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / 10 : ℝ) * ε * Real.exp (-6 * s))]
          have hcos1 : |Real.cos (φ' s 2) - 1| ≤ 2 * μ := by
            simpa only [Real.cos_zero] using (abs_cos_sub_le (φ' s 2) 0).trans (by
              simpa only [sub_zero] using hφ'2_le)
          calc (1 / 10 : ℝ) * ε * Real.exp (-6 * s) * |Real.cos (φ' s 2) - 1|
              ≤ (1 / 10 : ℝ) * ε * Real.exp (-6 * s) * (2 * μ) :=
                mul_le_mul_of_nonneg_left hcos1 (by positivity)
            _ = (1 / 5 : ℝ) * μ * ε * Real.exp (-6 * s) := by ring
            _ ≤ (1 / 5 : ℝ) * μ * ε * Real.exp (-3 * s) :=
                mul_le_mul_of_nonneg_left hexp6_le3 (by positivity)
            _ ≤ μ * ε * Real.exp (-3 * s) := by
                have hpos : 0 ≤ μ * ε * Real.exp (-3 * s) := by positivity
                linarith only [hpos]
        have ht5 : |φ s 0 * φ s 1 * (Real.cos (φ' s 2) - Real.cos (φ s 2))| ≤
            μ * ε * Real.exp (-3 * s) := by
          rw [abs_mul, abs_mul]
          have hdz_bd : |Real.cos (φ' s 2) - Real.cos (φ s 2)| ≤ 2 * μ * ε :=
            (abs_cos_sub_le _ _).trans (hglobal s hs0).2
          have h12 : |φ s 0| * |φ s 1| ≤ μ * (1 / 5) * Real.exp (-3 * s) :=
            (mul_le_mul hφ0s hφ1_le (abs_nonneg _) (by positivity)).trans_eq <| by
              rw [show μ * Real.exp (-3 / 2 * s) * (1 / 5 * Real.exp (-3 / 2 * s)) =
                μ * (1 / 5) * (Real.exp (-3 / 2 * s) * Real.exp (-3 / 2 * s)) by ring, hhalf]
          have hμ_le1 : 2 * μ ≤ 5 := by linarith only [hμ_small]
          have hm := mul_le_mul h12 hdz_bd (abs_nonneg _) (by positivity)
          calc |φ s 0| * |φ s 1| * |Real.cos (φ' s 2) - Real.cos (φ s 2)|
              ≤ (μ * (1 / 5) * Real.exp (-3 * s)) * (2 * μ * ε) := hm
            _ = (2 * μ / 5) * (μ * ε * Real.exp (-3 * s)) := by ring
            _ ≤ 1 * (μ * ε * Real.exp (-3 * s)) :=
                mul_le_mul_of_nonneg_right (by linarith only [hμ_le1]) (by positivity)
            _ = μ * ε * Real.exp (-3 * s) := one_mul _
        have hcos_part : |((δ0 s - ε * Real.exp (-4 * s)) * φ s 1 +
              ε * Real.exp (-4 * s) * (φ s 1 - (1 / 10) * Real.exp (-2 * s)) +
              φ' s 0 * δ1 s) * Real.cos (φ' s 2)| ≤ 16 * μ * ε * Real.exp (-3 * s) := by
          rw [abs_mul]
          have htri := abs_add3 ((δ0 s - ε * Real.exp (-4 * s)) * φ s 1)
            (ε * Real.exp (-4 * s) * (φ s 1 - (1 / 10) * Real.exp (-2 * s))) (φ' s 0 * δ1 s)
          exact (mul_le_mul (by linarith only [ht1, ht2, ht3, htri]) (Real.abs_cos_le_one _)
            (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        have hbig : |φ' s 0 * φ' s 1 * Real.cos (φ' s 2) - φ s 0 * φ s 1 * Real.cos (φ s 2) -
            (1 / 10 : ℝ) * ε * Real.exp (-6 * s)| ≤ 18 * μ * ε * Real.exp (-3 * s) := by
          rw [hsplit]
          have htri := abs_add3
            (((δ0 s - ε * Real.exp (-4 * s)) * φ s 1 +
              ε * Real.exp (-4 * s) * (φ s 1 - (1 / 10) * Real.exp (-2 * s)) +
              φ' s 0 * δ1 s) * Real.cos (φ' s 2))
            ((1 / 10 : ℝ) * ε * Real.exp (-6 * s) * (Real.cos (φ' s 2) - 1))
            (φ s 0 * φ s 1 * (Real.cos (φ' s 2) - Real.cos (φ s 2)))
          linarith only [htri, hcos_part, ht4, ht5]
        have h2mu_prod : |-2 * μ * (φ' s 0 * φ' s 1 * Real.cos (φ' s 2) -
              φ s 0 * φ s 1 * Real.cos (φ s 2) - (1 / 10 : ℝ) * ε * Real.exp (-6 * s))| ≤
            36 * μ ^ 2 * ε * Real.exp (-3 * s) := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hμ0]
          exact (mul_le_mul_of_nonneg_left hbig (by positivity : 0 ≤ 2 * μ)).trans_eq (by ring)
        rw [hc3', hc3, show (-2 * μ * φ' s 0 * φ' s 1 * Real.cos (φ' s 2) + vfE3D μ (φ' s)) -
            (-2 * μ * φ s 0 * φ s 1 * Real.cos (φ s 2) + vfE3D μ (φ s)) +
            (1 / 5 : ℝ) * μ * ε * Real.exp (-6 * s) =
          (-2 * μ * (φ' s 0 * φ' s 1 * Real.cos (φ' s 2) -
            φ s 0 * φ s 1 * Real.cos (φ s 2) - (1 / 10 : ℝ) * ε * Real.exp (-6 * s))) +
            (vfE3D μ (φ' s) - vfE3D μ (φ s)) by ring]
        exact (abs_add_le _ _).trans (by
          linarith only [h2mu_prod, hE_le, show 0 ≤ μ ^ 2 * ε * Real.exp (-3 * s) by positivity])
    have hF0 : F 0 = 0 := by
      dsimp [F]; simp only [mul_zero, Real.exp_zero, sub_self]; ring
    rw [hF0, sub_zero] at hF_bd
    have hstep : 3700 * μ ^ 2 * ε / -3 * (Real.exp (-3 * T) - 1) =
        (3700 * μ ^ 2 * ε / 3) * (1 - Real.exp (-3 * T)) := by ring
    rw [hstep] at hF_bd
    have hle1 : (3700 * μ ^ 2 * ε / 3) * (1 - Real.exp (-3 * T)) ≤ 3700 * μ ^ 2 * ε / 3 := by
      nlinarith only [show 0 ≤ 3700 * μ ^ 2 * ε / 3 by positivity,
        show 0 ≤ Real.exp (-3 * T) from (Real.exp_pos _).le]
    linarith only [hF_bd, hle1, show 0 ≤ μ ^ 2 * ε by positivity]
  have hT_coord : ∀ T ≥ 0, δ2 T ≤ -(μ / 150) * ε + (1 / 30 : ℝ) * μ * ε * Real.exp (-6 * T) :=
    fun T hT ↦ by
    have hδ0_up : δ2 0 ≤ (μ / 40 + 2 * μ ^ 2) * ε := by
      have h1 : δ2 0 = ε * u 2 := by
        dsimp [δ2, φ', φ]; rw [projFlow_zero, projFlow_zero]; simp [w₀']
      rw [h1]; nlinarith only [(abs_le.mp hu2_bd).2, hε0]
    have hF_up := (abs_le.mp (hF_bd T hT)).2
    have h2002 : 2002 * μ ≤ 1 / 600 := by linarith only [hμ_small]
    have hm := mul_le_mul_of_nonneg_right h2002 (mul_nonneg hμ0 hε0.le)
    linarith only [hF_up, hδ0_up, hm]
  have htend : Tendsto (fun T : ℝ ↦ δ2 T) atTop (𝓝 ((riverProj R w₀' - riverProj R w₀) 2)) := by
    have hlim' := (lem_existence_of_projection_1_2_3 R hw₀'B hw₀'s).1.1
    have hlim := (lem_existence_of_projection_1_2_3 R hw₀B hw₀s).1.1
    exact ((EuclideanSpace.proj 2 : Euc 3 →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp
      (hlim'.sub hlim))
  have hrhs_tend : Tendsto (fun T : ℝ ↦ -(μ / 150) * ε + (1 / 30 : ℝ) * μ * ε * Real.exp (-6 * T))
      atTop (𝓝 (-(μ / 150) * ε)) := by
    have hexp : Tendsto (fun T : ℝ ↦ Real.exp (-6 * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hexp.const_mul _)
  have hlim_le : (riverProj R w₀' - riverProj R w₀) 2 ≤ -(μ / 150) * ε :=
    le_of_tendsto_of_tendsto htend hrhs_tend
      ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ hT_coord T hT)
  nlinarith only [hlim_le, hμ0, hε0]

/-- Sharp lower bound on `-(riverProj R (w₀ + ε • u) - riverProj R w₀) 2` for Disproof #3. -/
theorem disproof3_riverProj_diff_coord2_le :
    let μ : ℝ := (200 : ℝ)⁻¹ ^ 40
    have hμ : |μ| ≤ (200 : ℝ)⁻¹ ^ 40 := by rw [abs_of_nonneg (by positivity)]
    let R := landscape3D μ hμ
    let w₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), 1 / 10, 0]
    let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
    let u : EuclideanSpace ℝ (Fin 3) := sharpProj R.v_d w₀ e₀
    Metric.ball w₀ (2 * R.g_max / R.γ) ⊆ R.U ∧
      ‖sharpProj R.v_d w₀ (gradient R.L w₀)‖ < R.g_max ∧
      flatProj R.v_d w₀ u = 0 ∧ u ≠ 0 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 →
        (riverProj R (w₀ + ε • u) - riverProj R w₀) 2 ≤ -(μ / 200) * ε :=
  disproof3_riverProj_diff_coord2_le_of_mu (by positivity) _

end Papers.arxiv_2609_30957
