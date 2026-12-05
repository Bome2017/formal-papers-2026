module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12944.AnnulusDecayLowDim
public import Papers.arxiv_2601_12944.HighDimBallAverages

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# High-Dimensional Dyadic Poincaré Estimates ($d \ge 3$)

Dyadic gradient-mean estimates for $C^2$ positive functions $u : E \to (0, \infty)$ with
$D(\nabla u) \in L^2(E)$ when $\dim E \ge 3$:
- Dyadic convex Poincaré inequality with geometric rate $r = 2^{-(d-2)/2} < 1$;
- Geometric Cauchy convergence of the rescaled gradient means `dyadicGradMean u k`;
- Vanishing of the asymptotic limit `v_inf = 0` via positive radial ball averages.

## Main declarations

- `dyadicGradMean`, `dyadicGradMean_def`.
- `dyadic_poincare_bound`, `exists_dyadicGradMean_limit`, `dyadicGradMean_tendsto_zero`.

## Source correspondence

- `mm.tex`, Section 4:
  - Auxiliary high-dimensional Poincaré and gradient-mean decay estimates supporting
    `AnnulusDecayHighDim` and `GeneralBochner`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section HighDimDyadicPoincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Dyadic average of $\nabla u$ on the dilated ball $2^k \cdot \overline{B(0, 2)}$. -/
@[expose] def dyadicGradMean (u : E → ℝ) (k : ℕ) : E :=
  (volume.real (closedBall (0 : E) 2))⁻¹ •
    ∫ z in closedBall (0 : E) 2, ∇ u (((2 : ℝ) ^ k) • z)

/-- Definitional unfolding of `dyadicGradMean`. -/
theorem dyadicGradMean_def (u : E → ℝ) (k : ℕ) :
    dyadicGradMean u k = (volume.real (closedBall (0 : E) 2))⁻¹ •
      ∫ z in closedBall (0 : E) 2, ∇ u (((2 : ℝ) ^ k) • z) := rfl

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma dyadic_r_lt_one (hd : 3 ≤ finrank ℝ E) :
    let r : ℝ := (√((2 : ℝ) ^ (finrank ℝ E - 2)))⁻¹
    0 < r ∧ r ≤ (√2)⁻¹ ∧ r < 1 := by
  intro r
  have h2dm2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (finrank ℝ E - 2) := by
    have hpow : (2 : ℕ) ^ 1 ≤ 2 ^ (finrank ℝ E - 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hpow
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ (√2)⁻¹ := by
    dsimp only [r]
    rw [inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr zero_lt_two)]
    exact Real.sqrt_le_sqrt h2dm2_ge
  have hr_lt_one : r < 1 := by
    have h1_lt : 1 < √2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    exact hr_le.trans_lt (inv_lt_one_of_one_lt₀ h1_lt)
  exact ⟨hr_pos, hr_le, hr_lt_one⟩

/-- Dyadic convex Poincaré bound for `∇ u` in dimension $d \ge 3$ with decay factor
$r = 2^{-(d-2)/2}$. -/
theorem dyadic_poincare_bound (hd : 3 ≤ finrank ℝ E) {u : E → ℝ}
    (hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u z))
    (hfd_int : Integrable (fun x : E ↦ ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2) volume) (k : ℕ) :
    let d := finrank ℝ E
    let r : ℝ := (√((2 : ℝ) ^ (d - 2)))⁻¹
    let C_P : ℝ := 16 * (2 : ℝ) ^ d * ∫ x : E, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2
    ∫ z in closedBall (0 : E) 2, ‖∇ u (((2 : ℝ) ^ k) • z) - dyadicGradMean u k‖ ^ 2 ≤
      C_P * r ^ (2 * k) := by
  intro d r C_P
  set S : Set E := closedBall (0 : E) 2
  have hS_pos : 0 < volume S :=
    (Metric.measure_ball_pos volume 0 two_pos).trans_le (measure_mono Metric.ball_subset_closedBall)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hr_sq : r ^ 2 = ((2 : ℝ) ^ (d - 2))⁻¹ := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hr_pow_eq : ((2 : ℝ) ^ k) ^ 2 * (((2 : ℝ) ^ k) ^ d)⁻¹ = r ^ (2 * k) := by
    have hpow_d : ((2 : ℝ) ^ k) ^ d = ((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k) ^ (d - 2) := by
      rw [← pow_add, show 2 + (d - 2) = d by omega]
    have h2k_ne : ((2 : ℝ) ^ k) ^ 2 ≠ 0 := by positivity
    calc ((2 : ℝ) ^ k) ^ 2 * (((2 : ℝ) ^ k) ^ d)⁻¹
        = ((2 : ℝ) ^ k) ^ 2 * (((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k) ^ (d - 2))⁻¹ := by rw [hpow_d]
      _ = ((2 : ℝ) ^ k) ^ 2 * (((2 : ℝ) ^ k) ^ 2)⁻¹ * (((2 : ℝ) ^ k) ^ (d - 2))⁻¹ := by
          rw [mul_inv, mul_assoc]
      _ = (((2 : ℝ) ^ k) ^ (d - 2))⁻¹ := by rw [mul_inv_cancel₀ h2k_ne, one_mul]
      _ = ((2 : ℝ) ^ (k * (d - 2)))⁻¹ := by rw [← pow_mul]
      _ = (((2 : ℝ) ^ (d - 2)) ^ k)⁻¹ := by rw [mul_comm k (d - 2), pow_mul]
      _ = (((2 : ℝ) ^ (d - 2))⁻¹) ^ k := (inv_pow _ k).symm
      _ = (r ^ 2) ^ k := by rw [hr_sq]
      _ = r ^ (2 * k) := (pow_mul r 2 k).symm
  have hf_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u (((2 : ℝ) ^ k) • z)) :=
    hgrad_cd.comp (contDiff_const_smul ((2 : ℝ) ^ k : ℝ))
  have hpo := poincare_convex (isCompact_closedBall (0 : E) 2) (convex_closedBall (0 : E) 2)
    hS_pos (fun x hx y hy ↦ by
      have hx2 : ‖x‖ ≤ 2 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hx
      have hy2 : ‖y‖ ≤ 2 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hy
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 4 := by linarith) hf_cd
  have hfd_scale : ∀ z : E, ‖fderiv ℝ (fun w : E ↦ ∇ u (((2 : ℝ) ^ k) • w)) z‖ ^ 2 =
      ((2 : ℝ) ^ k) ^ 2 * ‖fderiv ℝ (fun w : E ↦ ∇ u w) (((2 : ℝ) ^ k) • z)‖ ^ 2 := fun z ↦ by
    have hfd_eq : fderiv ℝ (fun w : E ↦ ∇ u (((2 : ℝ) ^ k) • w)) z =
        ((2 : ℝ) ^ k) • fderiv ℝ (fun w : E ↦ ∇ u w) (((2 : ℝ) ^ k) • z) := by
      simpa using (fderiv_comp_smul (f := fun w : E ↦ ∇ u w) ((2 : ℝ) ^ k) (x := z))
    rw [hfd_eq, norm_smul, Real.norm_eq_abs, abs_of_pos h2k_pos, mul_pow]
  simp_rw [hfd_scale] at hpo
  have hconst_out : ∫ w in S, ((2 : ℝ) ^ k) ^ 2 *
        ‖fderiv ℝ (fun z : E ↦ ∇ u z) (((2 : ℝ) ^ k) • w)‖ ^ 2 =
      ((2 : ℝ) ^ k) ^ 2 * ∫ w in S,
        ‖fderiv ℝ (fun z : E ↦ ∇ u z) (((2 : ℝ) ^ k) • w)‖ ^ 2 := integral_const_mul _ _
  have hchg : ∫ w in S, ‖fderiv ℝ (fun z : E ↦ ∇ u z) (((2 : ℝ) ^ k) • w)‖ ^ 2 =
      (((2 : ℝ) ^ k) ^ d)⁻¹ * ∫ x in ((2 : ℝ) ^ k) • S,
        ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := by
    rw [Measure.setIntegral_comp_smul_of_pos volume
      (fun x ↦ ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2) S h2k_pos, smul_eq_mul]
  rw [hconst_out, hchg, show (4 : ℝ) ^ 2 * (2 : ℝ) ^ d * (((2 : ℝ) ^ k) ^ 2 *
      ((((2 : ℝ) ^ k) ^ d)⁻¹ * ∫ x in ((2 : ℝ) ^ k) • S,
        ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2)) =
    16 * (2 : ℝ) ^ d * (((2 : ℝ) ^ k) ^ 2 * (((2 : ℝ) ^ k) ^ d)⁻¹) *
      ∫ x in ((2 : ℝ) ^ k) • S, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 by ring,
    hr_pow_eq] at hpo
  have hle_Ig : ∫ x in ((2 : ℝ) ^ k) • S, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 ≤
      ∫ x : E, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 :=
    setIntegral_le_integral hfd_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
  calc ∫ z in S, ‖∇ u (((2 : ℝ) ^ k) • z) - dyadicGradMean u k‖ ^ 2
      ≤ 16 * (2 : ℝ) ^ d * r ^ (2 * k) *
          ∫ x in ((2 : ℝ) ^ k) • S, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 := hpo
    _ ≤ 16 * (2 : ℝ) ^ d * r ^ (2 * k) * ∫ x : E, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle_Ig (by positivity)
    _ = C_P * r ^ (2 * k) := by dsimp only [C_P]; ring

/-- Geometric Cauchy convergence of `dyadicGradMean u k` when $\dim E \ge 3$ and
$D(\nabla u) \in L^2(E)$. -/
theorem exists_dyadicGradMean_limit (hd : 3 ≤ finrank ℝ E) {u : E → ℝ}
    (hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u z))
    (hfd_int : Integrable (fun x : E ↦ ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2) volume) :
    let d := finrank ℝ E
    let r : ℝ := (√((2 : ℝ) ^ (d - 2)))⁻¹
    let C_P : ℝ := 16 * (2 : ℝ) ^ d * ∫ x : E, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2
    let M_step : ℝ := √((4 * C_P) / volume.real (closedBall (0 : E) 1))
    ∃ v_inf : E, Tendsto (dyadicGradMean u) atTop (𝓝 v_inf) ∧
      ∀ k : ℕ, ‖dyadicGradMean u k - v_inf‖ ≤ (M_step / (1 - r)) * r ^ k := by
  intro d r C_P M_step
  set S : Set E := closedBall (0 : E) 2
  set B₁ : Set E := closedBall (0 : E) 1
  set m : ℕ → E := dyadicGradMean u
  obtain ⟨hr_pos, _, hr_lt_one⟩ := dyadic_r_lt_one (E := E) hd
  have hC_P_nn : 0 ≤ C_P := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hM_step_nn : 0 ≤ M_step := Real.sqrt_nonneg _
  have hB₁_pos : 0 < volume B₁ :=
    (Metric.measure_ball_pos volume 0 one_pos).trans_le (measure_mono Metric.ball_subset_closedBall)
  have hB₁_real_pos : 0 < volume.real B₁ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hB₁_pos.ne' measure_closedBall_lt_top.ne
  have hB₁_sub : B₁ ⊆ S := Metric.closedBall_subset_closedBall (by norm_num)
  have h2B₁_eq : (2 : ℝ) • B₁ = S := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ two_ne_zero]
    simp only [B₁, S, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    constructor <;> intro h <;> linarith
  have hpoinc : ∀ k : ℕ, ∫ z in S, ‖∇ u (((2 : ℝ) ^ k) • z) - m k‖ ^ 2 ≤ C_P * r ^ (2 * k) :=
    dyadic_poincare_bound hd hgrad_cd hfd_int
  have hm_step : ∀ k : ℕ, ‖m (k + 1) - m k‖ ≤ M_step * r ^ k := by
    intro k
    have hpt : ∀ z ∈ B₁, ‖m (k + 1) - m k‖ ^ 2 ≤
        2 * ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m (k + 1)‖ ^ 2 +
          2 * ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m k‖ ^ 2 := fun z _ ↦ by
      have htri : ‖m (k + 1) - m k‖ ≤
          ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m (k + 1)‖ +
            ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m k‖ := by
        calc ‖m (k + 1) - m k‖
            = ‖(∇ u (((2 : ℝ) ^ (k + 1)) • z) - m k) -
                (∇ u (((2 : ℝ) ^ (k + 1)) • z) - m (k + 1))‖ := by congr 1; abel
          _ ≤ ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m k‖ +
                ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m (k + 1)‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      have hsq : ‖m (k + 1) - m k‖ ^ 2 ≤
          (‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m (k + 1)‖ +
            ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m (k + 1)‖ -
        ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m k‖)]
    have hint1_B : IntegrableOn
        (fun z : E ↦ ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m (k + 1)‖ ^ 2) B₁ volume :=
      (((hgrad_cd.continuous.comp (continuous_const_smul _)).sub continuous_const).norm.pow 2
        |>.continuousOn).integrableOn_compact (isCompact_closedBall (0 : E) 1)
    have hint2_B : IntegrableOn
        (fun z : E ↦ ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m k‖ ^ 2) B₁ volume :=
      (((hgrad_cd.continuous.comp (continuous_const_smul _)).sub continuous_const).norm.pow 2
        |>.continuousOn).integrableOn_compact (isCompact_closedBall (0 : E) 1)
    have hint_lhs := setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
      ((hint1_B.const_mul 2).add (hint2_B.const_mul 2)) measurableSet_closedBall hpt
    rw [setIntegral_const, smul_eq_mul,
      integral_add' (hint1_B.const_mul 2) (hint2_B.const_mul 2),
      integral_const_mul, integral_const_mul] at hint_lhs
    have hterm1 : ∫ z in B₁, ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m (k + 1)‖ ^ 2 ≤
        C_P * r ^ (2 * k) := by
      have hint_S : IntegrableOn
          (fun z : E ↦ ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m (k + 1)‖ ^ 2) S volume :=
        (((hgrad_cd.continuous.comp (continuous_const_smul _)).sub continuous_const).norm.pow 2
          |>.continuousOn).integrableOn_compact (isCompact_closedBall (0 : E) 2)
      have hr2_le : r ^ (2 * (k + 1)) ≤ r ^ (2 * k) :=
        pow_le_pow_of_le_one hr_pos.le hr_lt_one.le (by omega)
      calc ∫ z in B₁, ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m (k + 1)‖ ^ 2
          ≤ ∫ z in S, ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m (k + 1)‖ ^ 2 :=
            setIntegral_mono_set hint_S (ae_of_all _ fun _ ↦ sq_nonneg _)
              (Eventually.of_forall hB₁_sub)
        _ ≤ C_P * r ^ (2 * (k + 1)) := hpoinc (k + 1)
        _ ≤ C_P * r ^ (2 * k) := mul_le_mul_of_nonneg_left hr2_le hC_P_nn
    have hterm2 : ∫ z in B₁, ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m k‖ ^ 2 ≤
        C_P * r ^ (2 * k) := by
      have hrew : (fun z : E ↦ ‖∇ u (((2 : ℝ) ^ (k + 1)) • z) - m k‖ ^ 2) =
          fun z : E ↦ ‖∇ u (((2 : ℝ) ^ k) • ((2 : ℝ) • z)) - m k‖ ^ 2 := by
        ext z; rw [smul_smul, ← pow_succ]
      rw [hrew, Measure.setIntegral_comp_smul_of_pos volume
        (fun y : E ↦ ‖∇ u (((2 : ℝ) ^ k) • y) - m k‖ ^ 2) B₁ zero_lt_two, h2B₁_eq, smul_eq_mul]
      have hinv_le : ((2 : ℝ) ^ d)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      calc ((2 : ℝ) ^ d)⁻¹ * ∫ y in S, ‖∇ u (((2 : ℝ) ^ k) • y) - m k‖ ^ 2
          ≤ 1 * ∫ y in S, ‖∇ u (((2 : ℝ) ^ k) • y) - m k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hinv_le
              (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _)
        _ ≤ C_P * r ^ (2 * k) := by rw [one_mul]; exact hpoinc k
    have hsq_le : ‖m (k + 1) - m k‖ ^ 2 ≤ (M_step * r ^ k) ^ 2 := by
      have hdiv : ‖m (k + 1) - m k‖ ^ 2 ≤ (4 * C_P) / volume.real B₁ * r ^ (2 * k) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hB₁_real_pos]
        linarith
      calc ‖m (k + 1) - m k‖ ^ 2 ≤ (4 * C_P) / volume.real B₁ * r ^ (2 * k) := hdiv
        _ = M_step ^ 2 * (r ^ k) ^ 2 := by
            dsimp only [M_step]
            rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2]
        _ = (M_step * r ^ k) ^ 2 := (mul_pow _ _ _).symm
    nlinarith [norm_nonneg (m (k + 1) - m k), mul_nonneg hM_step_nn (pow_nonneg hr_pos.le k)]
  have hm_cauchy : CauchySeq m := cauchySeq_of_le_geometric r M_step hr_lt_one fun k ↦ by
    simpa [dist_eq_norm, norm_sub_rev] using hm_step k
  obtain ⟨v_inf, hv_lim⟩ := cauchySeq_tendsto_of_complete hm_cauchy
  refine ⟨v_inf, hv_lim, fun k ↦ ?_⟩
  have hbd_N : ∀ N : ℕ, k ≤ N → ‖m k - m N‖ ≤ (M_step / (1 - r)) * r ^ k := by
    intro N hkN
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkN
    clear * - hm_step hM_step_nn hr_pos hr_lt_one
    have hsum : ‖m k - m (k + j)‖ ≤ ∑ i ∈ Finset.range j, M_step * r ^ (k + i) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, show k + (j + 1) = (k + j) + 1 by ring]
        calc ‖m k - m (k + j + 1)‖
            = ‖(m k - m (k + j)) + (m (k + j) - m (k + j + 1))‖ := by congr 1; abel
          _ ≤ ‖m k - m (k + j)‖ + ‖m (k + j) - m (k + j + 1)‖ := norm_add_le _ _
          _ ≤ (∑ i ∈ Finset.range j, M_step * r ^ (k + i)) + M_step * r ^ (k + j) :=
              add_le_add ih (by simpa [norm_sub_rev] using hm_step (k + j))
    have hgeom : ∑ i ∈ Finset.range j, M_step * r ^ (k + i) ≤ (M_step / (1 - r)) * r ^ k := by
      have h1 : ∀ i, M_step * r ^ (k + i) = (M_step * r ^ k) * r ^ i := fun i ↦ by
        rw [pow_add]; ring
      simp_rw [h1, ← Finset.mul_sum]
      have hg : ∑ i ∈ Finset.range j, r ^ i ≤ (1 - r)⁻¹ := by
        have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt_one.ne
        have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt_one.ne'
        rw [geom_sum_eq hr_lt_one.ne, show (r ^ j - 1) / (r - 1) = (1 - r ^ j) / (1 - r) by
          field_simp; ring, inv_eq_one_div]
        exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le j))
          (sub_pos.mpr hr_lt_one).le
      calc (M_step * r ^ k) * ∑ i ∈ Finset.range j, r ^ i
          ≤ (M_step * r ^ k) * (1 - r)⁻¹ :=
            mul_le_mul_of_nonneg_left hg (mul_nonneg hM_step_nn (pow_nonneg hr_pos.le k))
        _ = (M_step / (1 - r)) * r ^ k := by ring
    exact hsum.trans hgeom
  have htend : Tendsto (fun N : ℕ ↦ ‖m k - m N‖) atTop (𝓝 ‖m k - v_inf‖) :=
    (tendsto_const_nhds.sub hv_lim).norm
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨k, fun N hN ↦ hbd_N N hN⟩)

private lemma dyadic_ball_avg_div_tendsto_zero (hd : 3 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) {v_inf : E} {C_P M_step : ℝ}
    (hC_P_nn : 0 ≤ C_P) (hM_step_nn : 0 ≤ M_step)
    (hpoinc : ∀ k : ℕ, ∫ z in closedBall (0 : E) 2,
      ‖∇ u (((2 : ℝ) ^ k) • z) - dyadicGradMean u k‖ ^ 2 ≤
      C_P * ((√((2 : ℝ) ^ (finrank ℝ E - 2)))⁻¹) ^ (2 * k))
    (hv_tail : ∀ k : ℕ, ‖dyadicGradMean u k - v_inf‖ ≤
      (M_step / (1 - (√((2 : ℝ) ^ (finrank ℝ E - 2)))⁻¹)) *
        ((√((2 : ℝ) ^ (finrank ℝ E - 2)))⁻¹) ^ k) :
    let a : ℕ → ℝ := fun k ↦ (volume.real (closedBall (0 : E) (1 / 4)))⁻¹ *
      ∫ z in closedBall (0 : E) (1 / 4), u (((2 : ℝ) ^ k) • z)
    Tendsto (fun k : ℕ ↦ a k / (2 : ℝ) ^ k) atTop (𝓝 0) := by
  intro a
  set d := finrank ℝ E
  set r : ℝ := (√((2 : ℝ) ^ (d - 2)))⁻¹
  set B_half : Set E := closedBall (0 : E) (1 / 2)
  set B_quart : Set E := closedBall (0 : E) (1 / 4)
  set m : ℕ → E := dyadicGradMean u
  obtain ⟨hr_pos, hr_le, hr_lt_one⟩ := dyadic_r_lt_one (E := E) hd
  have hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u z) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have hu_diff : Differentiable ℝ u := (hu.of_le (by norm_num)).differentiable one_ne_zero
  have hBh_pos : 0 < volume B_half :=
    (Metric.measure_ball_pos volume 0 (by norm_num)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hBq_pos : 0 < volume B_quart :=
    (Metric.measure_ball_pos volume 0 (by norm_num)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hBh_real_pos : 0 < volume.real B_half := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hBh_pos.ne' measure_closedBall_lt_top.ne
  have hBq_real_pos : 0 < volume.real B_quart := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hBq_pos.ne' measure_closedBall_lt_top.ne
  have h2Bq_eq : (2 : ℝ) • B_quart = B_half := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ two_ne_zero]
    simp only [B_quart, B_half, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    constructor <;> intro h <;> linarith
  have ha_succ : ∀ k : ℕ,
      a (k + 1) = (volume.real B_half)⁻¹ * ∫ y in B_half, u (((2 : ℝ) ^ k) • y) := fun k ↦ by
    have hrew : (fun z : E ↦ u (((2 : ℝ) ^ (k + 1)) • z)) =
        fun z : E ↦ u (((2 : ℝ) ^ k) • ((2 : ℝ) • z)) := funext fun z ↦ by
      rw [smul_smul, ← pow_succ]
    have hvol_Bh : volume.real B_half = (2 : ℝ) ^ d * volume.real B_quart := by
      rw [← h2Bq_eq, measureReal_def, Measure.addHaar_smul_of_nonneg volume zero_le_two B_quart,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]
    dsimp only [a]
    rw [hrew, Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ u (((2 : ℝ) ^ k) • y))
      B_quart zero_lt_two, h2Bq_eq, smul_eq_mul, hvol_Bh, mul_inv]
    ring
  set M_v := max (volume.real B_quart) (volume.real B_half)
  set C_err1 := √((M_v * (2 : ℝ) ^ d) / (volume.real B_half * volume.real B_quart) * C_P)
  set C_a := C_err1 + M_step / (1 - r)
  have hCa_nn : 0 ≤ C_a := by
    dsimp only [C_a]
    exact add_nonneg (Real.sqrt_nonneg _) (div_nonneg hM_step_nn (sub_pos.mpr hr_lt_one).le)
  have ha_step_bd : ∀ k : ℕ, |a (k + 1) - a k| ≤ C_a * (2 : ℝ) ^ k * r ^ k := by
    intro k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hu_Bh : IntegrableOn (fun y : E ↦ u (((2 : ℝ) ^ k) • y)) B_half volume :=
      (hu.continuous.comp (continuous_const_smul _)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) (1 / 2))
    have hu_Bq : IntegrableOn (fun z : E ↦ u (((2 : ℝ) ^ k) • z)) B_quart volume :=
      (hu.continuous.comp (continuous_const_smul _)).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) (1 / 4))
    have hprod_int : IntegrableOn (fun p : E × E ↦ u (((2 : ℝ) ^ k) • p.1) -
        u (((2 : ℝ) ^ k) • p.2) - (2 : ℝ) ^ k * ⟪v_inf, p.1 - p.2⟫_ℝ)
        (B_half ×ˢ B_quart) volume := by
      have hcont : Continuous (fun p : E × E ↦ u (((2 : ℝ) ^ k) • p.1) -
          u (((2 : ℝ) ^ k) • p.2) - (2 : ℝ) ^ k * ⟪v_inf, p.1 - p.2⟫_ℝ) :=
        ((hu.continuous.comp ((continuous_const_smul _).comp continuous_fst)).sub
          (hu.continuous.comp ((continuous_const_smul _).comp continuous_snd))).sub
          (continuous_const.mul (continuous_const.inner (continuous_fst.sub continuous_snd)))
      exact hcont.continuousOn.integrableOn_compact
        ((isCompact_closedBall (0 : E) (1 / 2)).prod (isCompact_closedBall (0 : E) (1 / 4)))
    have hdiff_eq : a (k + 1) - a k =
        (volume.real B_half * volume.real B_quart)⁻¹ *
          ∫ p in B_half ×ˢ B_quart, (u (((2 : ℝ) ^ k) • p.1) -
            u (((2 : ℝ) ^ k) • p.2) - (2 : ℝ) ^ k * ⟪v_inf, p.1 - p.2⟫_ℝ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hprod_fub := hprod_int
      rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hprod_fub
      rw [integral_prod _ hprod_fub]
      have hinner_z : ∀ y : E, ∫ z in B_quart, (u (((2 : ℝ) ^ k) • y) -
          u (((2 : ℝ) ^ k) • z) - (2 : ℝ) ^ k * ⟪v_inf, y - z⟫_ℝ) =
          volume.real B_quart * u (((2 : ℝ) ^ k) • y) -
            (∫ z in B_quart, u (((2 : ℝ) ^ k) • z)) -
            (2 : ℝ) ^ k * volume.real B_quart * ⟪v_inf, y⟫_ℝ := fun y ↦ by
        have hlin : (fun z : E ↦ (2 : ℝ) ^ k * ⟪v_inf, y - z⟫_ℝ) =
            fun z : E ↦ (2 : ℝ) ^ k * ⟪v_inf, y⟫_ℝ - (2 : ℝ) ^ k * ⟪v_inf, z⟫_ℝ :=
          funext fun z ↦ by rw [inner_sub_right]; ring
        have h1 : IntegrableOn (fun z : E ↦ u (((2 : ℝ) ^ k) • y) -
            u (((2 : ℝ) ^ k) • z)) B_quart volume :=
          (integrableOn_const measure_closedBall_lt_top.ne).sub hu_Bq
        have h2 : IntegrableOn (fun z : E ↦ (2 : ℝ) ^ k * ⟪v_inf, y⟫_ℝ -
            (2 : ℝ) ^ k * ⟪v_inf, z⟫_ℝ) B_quart volume :=
          (integrableOn_const measure_closedBall_lt_top.ne).sub
            ((continuous_const.mul (continuous_const.inner continuous_id)).continuousOn
              |>.integrableOn_compact (isCompact_closedBall (0 : E) (1 / 4)))
        rw [integral_sub h1 (by rw [hlin]; exact h2),
          integral_sub (integrableOn_const measure_closedBall_lt_top.ne) hu_Bq,
          setIntegral_const, smul_eq_mul, hlin,
          integral_sub (integrableOn_const measure_closedBall_lt_top.ne)
            ((continuous_const.mul (continuous_const.inner continuous_id)).continuousOn
              |>.integrableOn_compact (isCompact_closedBall (0 : E) (1 / 4))),
          setIntegral_const, smul_eq_mul, integral_const_mul,
          setIntegral_radial_inner_closedBall_zero v_inf, mul_zero, sub_zero]
        dsimp only [B_quart]
        ring
      simp_rw [hinner_z]
      have hi1 : IntegrableOn (fun y : E ↦ volume.real B_quart * u (((2 : ℝ) ^ k) • y) -
          (∫ z in B_quart, u (((2 : ℝ) ^ k) • z))) B_half volume :=
        (hu_Bh.const_mul _).sub (integrableOn_const measure_closedBall_lt_top.ne)
      have hi2 : IntegrableOn (fun y : E ↦
          (2 : ℝ) ^ k * volume.real B_quart * ⟪v_inf, y⟫_ℝ) B_half volume :=
        (continuous_const.mul (continuous_const.inner continuous_id)).continuousOn
          |>.integrableOn_compact (isCompact_closedBall (0 : E) (1 / 2))
      rw [integral_sub hi1 hi2,
        integral_sub (hu_Bh.const_mul _) (integrableOn_const measure_closedBall_lt_top.ne),
        integral_const_mul, setIntegral_const, smul_eq_mul, integral_const_mul,
        setIntegral_radial_inner_closedBall_zero v_inf, mul_zero, sub_zero, ha_succ k]
      dsimp only [a, B_half, B_quart] at hBh_real_pos hBq_real_pos ⊢
      field_simp [hBh_real_pos.ne', hBq_real_pos.ne']
    have hpt_ftc : ∀ y ∈ B_half, ∀ z ∈ B_quart,
        |u (((2 : ℝ) ^ k) • y) - u (((2 : ℝ) ^ k) • z) - (2 : ℝ) ^ k * ⟪v_inf, y - z⟫_ℝ| ≤
          (2 : ℝ) ^ k * ∫ t in (0 : ℝ)..1,
            ‖∇ u (((2 : ℝ) ^ k) • ((1 - t) • z + t • y)) - v_inf‖ := fun y hy z hz ↦ by
      let γ : ℝ → E := fun t ↦ ((2 : ℝ) ^ k) • ((1 - t) • z + t • y)
      have hγ_cont : Continuous γ := (continuous_const_smul _).comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
      have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (((2 : ℝ) ^ k) • (y - z)) t := fun t ↦ by
        have hlin : (fun s : ℝ ↦ ((2 : ℝ) ^ k) • z + s • (((2 : ℝ) ^ k) • (y - z))) = γ :=
          funext fun s ↦ by dsimp only [γ]; module
        have hd := ((hasDerivAt_id' t).smul_const (((2 : ℝ) ^ k) • (y - z))).const_add
          (((2 : ℝ) ^ k) • z)
        rw [one_smul] at hd
        rwa [hlin] at hd
      have hcomp_deriv : ∀ t : ℝ, HasDerivAt (u ∘ γ)
          (⟪∇ u (γ t), ((2 : ℝ) ^ k) • (y - z)⟫_ℝ) t := fun t ↦ by
        have h := (hu_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
        simpa [gradient, InnerProductSpace.toDual_symm_apply] using h
      have hcont_d : Continuous (fun t : ℝ ↦ ⟪∇ u (γ t), ((2 : ℝ) ^ k) • (y - z)⟫_ℝ) :=
        (hgrad_cd.continuous.comp hγ_cont).inner continuous_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcomp_deriv t)
        (hcont_d.intervalIntegrable 0 1)
      have h0 : (u ∘ γ) 0 = u (((2 : ℝ) ^ k) • z) := by simp [γ]
      have h1 : (u ∘ γ) 1 = u (((2 : ℝ) ^ k) • y) := by simp [γ]
      rw [h0, h1] at hftc
      have hlin_c : (2 : ℝ) ^ k * ⟪v_inf, y - z⟫_ℝ =
          ∫ _ in (0 : ℝ)..1, ⟪v_inf, ((2 : ℝ) ^ k) • (y - z)⟫_ℝ := by
        rw [intervalIntegral.integral_const, sub_zero, one_smul, real_inner_smul_right]
      have hcont_c : Continuous (fun _ : ℝ ↦ ⟪v_inf, ((2 : ℝ) ^ k) • (y - z)⟫_ℝ) :=
        continuous_const
      have hsub_ftc : u (((2 : ℝ) ^ k) • y) - u (((2 : ℝ) ^ k) • z) -
          (2 : ℝ) ^ k * ⟪v_inf, y - z⟫_ℝ =
          (2 : ℝ) ^ k * ∫ t in (0 : ℝ)..1, ⟪∇ u (γ t) - v_inf, y - z⟫_ℝ := by
        rw [← hftc, hlin_c, ← intervalIntegral.integral_sub (hcont_d.intervalIntegrable 0 1)
          (hcont_c.intervalIntegrable 0 1), ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [real_inner_smul_right, real_inner_smul_right, ← mul_sub, ← inner_sub_left]
      have hyz_le : ‖y - z‖ ≤ 1 := by
        have hy_norm : ‖y‖ ≤ 1 / 2 := by
          simpa [B_half, Metric.mem_closedBall, dist_zero_right] using hy
        have hz_norm : ‖z‖ ≤ 1 / 4 := by
          simpa [B_quart, Metric.mem_closedBall, dist_zero_right] using hz
        calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
          _ ≤ 1 := by linarith
      rw [hsub_ftc, abs_mul, abs_of_pos h2k_pos]
      refine mul_le_mul_of_nonneg_left ?_ h2k_pos.le
      calc |∫ t in (0 : ℝ)..1, ⟪∇ u (γ t) - v_inf, y - z⟫_ℝ|
          ≤ ∫ t in (0 : ℝ)..1, |⟪∇ u (γ t) - v_inf, y - z⟫_ℝ| := by
            simpa [Real.norm_eq_abs] using
              (intervalIntegral.norm_integral_le_integral_norm
                (f := fun t : ℝ ↦ ⟪∇ u (γ t) - v_inf, y - z⟫_ℝ) zero_le_one)
        _ ≤ ∫ t in (0 : ℝ)..1, ‖∇ u (γ t) - v_inf‖ := by
            refine intervalIntegral.integral_mono zero_le_one
              (((hgrad_cd.continuous.comp hγ_cont).sub continuous_const).inner
                continuous_const |>.abs.intervalIntegrable 0 1)
              (((hgrad_cd.continuous.comp hγ_cont).sub continuous_const).norm.intervalIntegrable
                0 1) fun t ↦ ?_
            calc |⟪∇ u (γ t) - v_inf, y - z⟫_ℝ|
                ≤ ‖∇ u (γ t) - v_inf‖ * ‖y - z‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖∇ u (γ t) - v_inf‖ * 1 := mul_le_mul_of_nonneg_left hyz_le (norm_nonneg _)
              _ = ‖∇ u (γ t) - v_inf‖ := mul_one _
    have htri_int := intervalIntegral_prod_closedBall_tri_le hgrad_cd.continuous ((2 : ℝ) ^ k)
      v_inf (m k)
    have hsq_m : ∫ p in B_half ×ˢ B_quart, ∫ t in (0 : ℝ)..1,
          ‖∇ u (((2 : ℝ) ^ k) • ((1 - t) • p.2 + t • p.1)) - m k‖ ≤
        volume.real B_half * volume.real B_quart * (C_err1 * r ^ k) := by
      have hcs := intervalIntegral_prod_closedBall_cs_le hgrad_cd.continuous ((2 : ℝ) ^ k) (m k)
        hBh_real_pos hBq_real_pos (hpoinc k)
      have hsqrt_eq : √((M_v * (2 : ℝ) ^ d) / (volume.real B_half * volume.real B_quart) *
          (C_P * r ^ (2 * k))) = C_err1 * r ^ k := by
        dsimp only [C_err1]
        rw [← mul_assoc, Real.sqrt_mul (by positivity), show r ^ (2 * k) = (r ^ k) ^ 2 by
          rw [← pow_mul, mul_comm k 2], Real.sqrt_sq (pow_nonneg hr_pos.le k)]
      exact hcs.trans_eq (by dsimp only [B_half, B_quart]; rw [hsqrt_eq])
    calc |a (k + 1) - a k|
        = (volume.real B_half * volume.real B_quart)⁻¹ *
            |∫ p in B_half ×ˢ B_quart, (u (((2 : ℝ) ^ k) • p.1) -
              u (((2 : ℝ) ^ k) • p.2) - (2 : ℝ) ^ k * ⟪v_inf, p.1 - p.2⟫_ℝ)| := by
          rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hBh_real_pos hBq_real_pos))]
      _ ≤ (volume.real B_half * volume.real B_quart)⁻¹ *
            ∫ p in B_half ×ˢ B_quart, |u (((2 : ℝ) ^ k) • p.1) -
              u (((2 : ℝ) ^ k) • p.2) - (2 : ℝ) ^ k * ⟪v_inf, p.1 - p.2⟫_ℝ| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun p : E × E ↦ u (((2 : ℝ) ^ k) • p.1) - u (((2 : ℝ) ^ k) • p.2) -
              (2 : ℝ) ^ k * ⟪v_inf, p.1 - p.2⟫_ℝ)
      _ ≤ (volume.real B_half * volume.real B_quart)⁻¹ *
            ∫ p in B_half ×ˢ B_quart, (2 : ℝ) ^ k * ∫ t in (0 : ℝ)..1,
              ‖∇ u (((2 : ℝ) ^ k) • ((1 - t) • p.2 + t • p.1)) - v_inf‖ := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hprod_int.abs ?_
            (measurableSet_closedBall.prod measurableSet_closedBall)
            fun p hp ↦ hpt_ftc p.1 hp.1 p.2 hp.2) (by positivity)
          have hc : Continuous (fun q : (E × E) × ℝ ↦
              ‖∇ u (((2 : ℝ) ^ k) • ((1 - q.2) • q.1.2 + q.2 • q.1.1)) - v_inf‖) :=
            ((hgrad_cd.continuous.comp ((continuous_const_smul _).comp
              (((continuous_const.sub continuous_snd).smul
                (continuous_snd.comp continuous_fst)).add
                (continuous_snd.smul (continuous_fst.comp continuous_fst))))).sub
              continuous_const).norm
          exact ((continuous_intervalIntegral_unit hc).const_mul _
            |>.continuousOn.integrableOn_compact
              ((isCompact_closedBall (0 : E) (1 / 2)).prod
                (isCompact_closedBall (0 : E) (1 / 4))))
      _ = (2 : ℝ) ^ k * ((volume.real B_half * volume.real B_quart)⁻¹ *
            ∫ p in B_half ×ˢ B_quart, ∫ t in (0 : ℝ)..1,
              ‖∇ u (((2 : ℝ) ^ k) • ((1 - t) • p.2 + t • p.1)) - v_inf‖) := by
          rw [integral_const_mul]; ring
      _ ≤ (2 : ℝ) ^ k * ((volume.real B_half * volume.real B_quart)⁻¹ *
            (volume.real B_half * volume.real B_quart * (C_err1 * r ^ k) +
              volume.real B_half * volume.real B_quart * ‖m k - v_inf‖)) := by
          gcongr
          linarith [htri_int, hsq_m]
      _ = (2 : ℝ) ^ k * (C_err1 * r ^ k + ‖m k - v_inf‖) := by
          field_simp [hBh_real_pos.ne', hBq_real_pos.ne']
      _ ≤ (2 : ℝ) ^ k * (C_err1 * r ^ k + (M_step / (1 - r)) * r ^ k) := by
          gcongr; exact hv_tail k
      _ = C_a * (2 : ℝ) ^ k * r ^ k := by dsimp only [C_a]; ring
  have ha_bd : ∀ k : ℕ, |a k| ≤ |a 0| + (C_a / (√2 - 1)) * (√2) ^ k := fun k ↦ by
    have htri : |a k - a 0| ≤ ∑ j ∈ Finset.range k, C_a * (√2) ^ j := by
      have h1 : |a k - a 0| ≤ ∑ j ∈ Finset.range k, |a (j + 1) - a j| := by
        clear * -
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          calc |a (k + 1) - a 0|
              = |(a k - a 0) + (a (k + 1) - a k)| := by congr 1; ring
            _ ≤ |a k - a 0| + |a (k + 1) - a k| := abs_add_le _ _
            _ ≤ (∑ j ∈ Finset.range k, |a (j + 1) - a j|) + |a (k + 1) - a k| :=
                add_le_add ih le_rfl
      refine h1.trans (Finset.sum_le_sum fun j _ ↦ (ha_step_bd j).trans ?_)
      have h2r_le : (2 : ℝ) * r ≤ √2 := by
        calc (2 : ℝ) * r ≤ 2 * (√2)⁻¹ := mul_le_mul_of_nonneg_left hr_le zero_le_two
          _ = (√2) ^ 2 * (√2)⁻¹ := by rw [Real.sq_sqrt zero_le_two]
          _ = √2 := by
              rw [sq, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', mul_one]
      calc C_a * (2 : ℝ) ^ j * r ^ j = C_a * ((2 : ℝ) * r) ^ j := by rw [mul_assoc, ← mul_pow]
        _ ≤ C_a * (√2) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2r_le j) hCa_nn
    have hgeom : ∑ j ∈ Finset.range k, C_a * (√2) ^ j ≤ (C_a / (√2 - 1)) * (√2) ^ k := by
      have h1_lt : 1 < √2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      rw [← Finset.mul_sum, geom_sum_eq h1_lt.ne']
      have hnum : (√2) ^ k - 1 ≤ (√2) ^ k := by linarith
      calc C_a * (((√2) ^ k - 1) / (√2 - 1))
          ≤ C_a * ((√2) ^ k / (√2 - 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (by linarith)) hCa_nn
        _ = (C_a / (√2 - 1)) * (√2) ^ k := by ring
    have h2 : |a k| ≤ |a 0| + |a k - a 0| := by
      have := abs_add_le (a 0) (a k - a 0)
      simpa using this
    linarith
  have hratio_lt : √2 / 2 < 1 := by
    have hlt : √2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  have ht_dom : Tendsto (fun k : ℕ ↦ |a 0| * ((2 : ℝ)⁻¹) ^ k +
      (C_a / (√2 - 1)) * (√2 / 2) ^ k) atTop (𝓝 0) := by
    have ht_geom := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt
    have ht_inv2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    simpa using (ht_inv2.const_mul |a 0|).add (ht_geom.const_mul (C_a / (√2 - 1)))
  refine squeeze_zero_norm (fun k ↦ ?_) ht_dom
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  calc |a k| / (2 : ℝ) ^ k
      ≤ (|a 0| + (C_a / (√2 - 1)) * (√2) ^ k) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (ha_bd k) (by positivity)
    _ = |a 0| * ((2 : ℝ)⁻¹) ^ k + (C_a / (√2 - 1)) * (√2 / 2) ^ k := by
        rw [div_pow, inv_pow]; ring

private lemma dyadic_shift_avg_sub_le (hd : 3 ≤ finrank ℝ E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    {v_inf e : E} (he_norm : ‖e‖ = 1) (hv_inner_e : ⟪v_inf, e⟫_ℝ = ‖v_inf‖)
    {C_P M_step : ℝ}
    (hpoinc : ∀ k : ℕ, ∫ z in closedBall (0 : E) 2,
      ‖∇ u (((2 : ℝ) ^ k) • z) - dyadicGradMean u k‖ ^ 2 ≤
      C_P * ((√((2 : ℝ) ^ (finrank ℝ E - 2)))⁻¹) ^ (2 * k))
    (hv_tail : ∀ k : ℕ, ‖dyadicGradMean u k - v_inf‖ ≤
      (M_step / (1 - (√((2 : ℝ) ^ (finrank ℝ E - 2)))⁻¹)) *
        ((√((2 : ℝ) ^ (finrank ℝ E - 2)))⁻¹) ^ k) (k : ℕ) :
    let r : ℝ := (√((2 : ℝ) ^ (finrank ℝ E - 2)))⁻¹
    let B_quart : Set E := closedBall (0 : E) (1 / 4)
    let a : ℕ → ℝ := fun j ↦ (volume.real B_quart)⁻¹ * ∫ z in B_quart, u (((2 : ℝ) ^ j) • z)
    let b : ℕ → ℝ := fun j ↦ (volume.real B_quart)⁻¹ *
      ∫ z in B_quart, u (((2 : ℝ) ^ j) • (z - e))
    let C_b : ℝ := √(C_P / volume.real B_quart) + M_step / (1 - r)
    b k / (2 : ℝ) ^ k ≤ a k / (2 : ℝ) ^ k - ‖v_inf‖ + C_b * r ^ k := by
  intro r B_quart a b C_b
  set m : ℕ → E := dyadicGradMean u
  obtain ⟨hr_pos, _, _⟩ := dyadic_r_lt_one (E := E) hd
  have hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u z) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have hu_diff : Differentiable ℝ u := (hu.of_le (by norm_num)).differentiable one_ne_zero
  have hBq_pos : 0 < volume B_quart :=
    (Metric.measure_ball_pos volume 0 (by norm_num)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hBq_real_pos : 0 < volume.real B_quart := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hBq_pos.ne' measure_closedBall_lt_top.ne
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hu_Bq : IntegrableOn (fun z : E ↦ u (((2 : ℝ) ^ k) • z)) B_quart volume :=
    (hu.continuous.comp (continuous_const_smul _)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) (1 / 4))
  have hu_Bq_sh : IntegrableOn (fun z : E ↦ u (((2 : ℝ) ^ k) • (z - e))) B_quart volume :=
    (hu.continuous.comp ((continuous_const_smul _).comp
      (continuous_id.sub continuous_const))).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) (1 / 4))
  have hpt_ftc : ∀ z ∈ B_quart,
      u (((2 : ℝ) ^ k) • (z - e)) - u (((2 : ℝ) ^ k) • z) + (2 : ℝ) ^ k * ‖v_inf‖ ≤
        ((2 : ℝ) ^ k * ∫ t in (0 : ℝ)..1,
          ‖∇ u (((2 : ℝ) ^ k) • (z - t • e)) - m k‖) + (2 : ℝ) ^ k * ‖m k - v_inf‖ := by
    intro z _
    let γ : ℝ → E := fun t ↦ ((2 : ℝ) ^ k) • (z - t • e)
    have hγ_cont : Continuous γ := (continuous_const_smul _).comp
      (continuous_const.sub (continuous_id.smul continuous_const))
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (((2 : ℝ) ^ k) • (-e)) t := fun t ↦ by
      have hlin : (fun s : ℝ ↦ ((2 : ℝ) ^ k) • z + s • (((2 : ℝ) ^ k) • (-e))) = γ :=
        funext fun s ↦ by dsimp only [γ]; module
      have hd' := ((hasDerivAt_id' t).smul_const (((2 : ℝ) ^ k) • (-e))).const_add
        (((2 : ℝ) ^ k) • z)
      rw [one_smul] at hd'
      rwa [hlin] at hd'
    have hcomp_deriv : ∀ t : ℝ, HasDerivAt (u ∘ γ)
        (⟪∇ u (γ t), ((2 : ℝ) ^ k) • (-e)⟫_ℝ) t := fun t ↦ by
      have h := (hu_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      simpa [gradient, InnerProductSpace.toDual_symm_apply] using h
    have hcont_d : Continuous (fun t : ℝ ↦ ⟪∇ u (γ t), ((2 : ℝ) ^ k) • (-e)⟫_ℝ) :=
      (hgrad_cd.continuous.comp hγ_cont).inner continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcomp_deriv t)
      (hcont_d.intervalIntegrable 0 1)
    have h0 : (u ∘ γ) 0 = u (((2 : ℝ) ^ k) • z) := by simp [γ]
    have h1 : (u ∘ γ) 1 = u (((2 : ℝ) ^ k) • (z - e)) := by simp [γ]
    rw [h0, h1] at hftc
    have hlin_c : (2 : ℝ) ^ k * ‖v_inf‖ =
        -(∫ _ in (0 : ℝ)..1, ⟪v_inf, ((2 : ℝ) ^ k) • (-e)⟫_ℝ) := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul, real_inner_smul_right,
        inner_neg_right, hv_inner_e]
      ring
    have hdiff_eq' : u (((2 : ℝ) ^ k) • (z - e)) - u (((2 : ℝ) ^ k) • z) +
        (2 : ℝ) ^ k * ‖v_inf‖ =
        (∫ t in (0 : ℝ)..1, ⟪∇ u (γ t), ((2 : ℝ) ^ k) • (-e)⟫_ℝ) -
          ∫ _ in (0 : ℝ)..1, ⟪v_inf, ((2 : ℝ) ^ k) • (-e)⟫_ℝ := by
      linarith [hftc, hlin_c]
    have hsub_ftc : u (((2 : ℝ) ^ k) • (z - e)) - u (((2 : ℝ) ^ k) • z) +
        (2 : ℝ) ^ k * ‖v_inf‖ =
        (2 : ℝ) ^ k * ∫ t in (0 : ℝ)..1, ⟪∇ u (γ t) - v_inf, -e⟫_ℝ := by
      rw [hdiff_eq',
        ← intervalIntegral.integral_sub (hcont_d.intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [real_inner_smul_right, real_inner_smul_right, ← mul_sub, ← inner_sub_left]
    have htri_t : ∫ t in (0 : ℝ)..1, ⟪∇ u (γ t) - v_inf, -e⟫_ℝ ≤
        (∫ t in (0 : ℝ)..1, ‖∇ u (γ t) - m k‖) + ‖m k - v_inf‖ := by
      have hc_mk : Continuous (fun t : ℝ ↦ ‖∇ u (γ t) - m k‖) :=
        ((hgrad_cd.continuous.comp hγ_cont).sub continuous_const).norm
      calc ∫ t in (0 : ℝ)..1, ⟪∇ u (γ t) - v_inf, -e⟫_ℝ
          ≤ ∫ t in (0 : ℝ)..1, (‖∇ u (γ t) - m k‖ + ‖m k - v_inf‖) := by
            refine intervalIntegral.integral_mono zero_le_one
              (((hgrad_cd.continuous.comp hγ_cont).sub continuous_const).inner
                continuous_const |>.intervalIntegrable 0 1)
              ((hc_mk.add continuous_const).intervalIntegrable 0 1) fun t ↦ ?_
            calc ⟪∇ u (γ t) - v_inf, -e⟫_ℝ
                ≤ |⟪∇ u (γ t) - v_inf, -e⟫_ℝ| := le_abs_self _
              _ ≤ ‖∇ u (γ t) - v_inf‖ * ‖-e‖ := abs_real_inner_le_norm _ _
              _ = ‖∇ u (γ t) - v_inf‖ := by rw [norm_neg, he_norm, mul_one]
              _ = ‖(∇ u (γ t) - m k) + (m k - v_inf)‖ := by congr 1; abel
              _ ≤ ‖∇ u (γ t) - m k‖ + ‖m k - v_inf‖ := norm_add_le _ _
        _ = (∫ t in (0 : ℝ)..1, ‖∇ u (γ t) - m k‖) + ‖m k - v_inf‖ := by
            rw [intervalIntegral.integral_add (hc_mk.intervalIntegrable 0 1)
              (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const,
              sub_zero, one_smul]
    rw [hsub_ftc]
    calc (2 : ℝ) ^ k * ∫ t in (0 : ℝ)..1, ⟪∇ u (γ t) - v_inf, -e⟫_ℝ
        ≤ (2 : ℝ) ^ k * ((∫ t in (0 : ℝ)..1, ‖∇ u (γ t) - m k‖) + ‖m k - v_inf‖) :=
          mul_le_mul_of_nonneg_left htri_t h2k_pos.le
      _ = ((2 : ℝ) ^ k * ∫ t in (0 : ℝ)..1, ‖∇ u (γ t) - m k‖) + (2 : ℝ) ^ k * ‖m k - v_inf‖ := by
          ring
  have hsq_b : ∫ z in B_quart, ∫ t in (0 : ℝ)..1,
        ‖∇ u (((2 : ℝ) ^ k) • (z - t • e)) - m k‖ ≤
      volume.real B_quart * (√(C_P / volume.real B_quart) * r ^ k) := by
    let φ_b : E → ℝ := fun z ↦ ∫ t in (0 : ℝ)..1,
      ‖∇ u (((2 : ℝ) ^ k) • (z - t • e)) - m k‖
    let ψ_b : E → ℝ := fun z ↦ ∫ t in (0 : ℝ)..1,
      ‖∇ u (((2 : ℝ) ^ k) • (z - t • e)) - m k‖ ^ 2
    have hcont_b : Continuous (fun p : E × ℝ ↦
        ‖∇ u (((2 : ℝ) ^ k) • (p.1 - p.2 • e)) - m k‖) :=
      ((hgrad_cd.continuous.comp ((continuous_const_smul _).comp
        (continuous_fst.sub (continuous_snd.smul continuous_const)))).sub
        continuous_const).norm
    have hφb_cont : Continuous φ_b := continuous_intervalIntegral_unit hcont_b
    have hψb_cont : Continuous ψ_b := continuous_intervalIntegral_unit (hcont_b.pow 2)
    have hφb_int : IntegrableOn φ_b B_quart volume :=
      hφb_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) (1 / 4))
    have hψb_int : IntegrableOn ψ_b B_quart volume :=
      hψb_cont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) (1 / 4))
    have hφ2_int : IntegrableOn (fun z : E ↦ (φ_b z) ^ 2) B_quart volume :=
      (hφb_cont.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) (1 / 4))
    have hpt_cs : ∀ z : E, (φ_b z) ^ 2 ≤ ψ_b z := fun z ↦ by
      have hc : Continuous (fun t : ℝ ↦ ‖∇ u (((2 : ℝ) ^ k) • (z - t • e)) - m k‖) :=
        hcont_b.comp (continuous_const.prodMk continuous_id)
      have hcs := (integrable_mul_of_sq_integrable (μ := volume.restrict (Ioc (0 : ℝ) 1))
        (f := fun _ : ℝ ↦ (1 : ℝ))
        (g := fun t : ℝ ↦ ‖∇ u (((2 : ℝ) ^ k) • (z - t • e)) - m k‖)
        (fun _ ↦ zero_le_one) (fun _ ↦ norm_nonneg _)
        aestronglyMeasurable_const hc.aestronglyMeasurable
        (integrableOn_const (by simp))
        ((hc.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).2
      have h1_t : ∫ _ in Set.Ioc (0 : ℝ) 1, ((1 : ℝ) ^ 2) = 1 := by simp
      have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, ‖∇ u (((2 : ℝ) ^ k) • (z - t • e)) - m k‖ ≤
          √(∫ t in Set.Ioc (0 : ℝ) 1, ‖∇ u (((2 : ℝ) ^ k) • (z - t • e)) - m k‖ ^ 2) := by
        simpa [h1_t] using hcs
      have hnn1 : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖∇ u (((2 : ℝ) ^ k) • (z - t • e)) - m k‖ :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
      have hnn2 : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) 1,
          ‖∇ u (((2 : ℝ) ^ k) • (z - t • e)) - m k‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
      dsimp only [φ_b, ψ_b]
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      exact (pow_le_pow_left₀ hnn1 h1 2).trans_eq (Real.sq_sqrt hnn2)
    have hψ_bd : ∫ z in B_quart, ψ_b z ≤ C_P * r ^ (2 * k) :=
      lintegral_shift_closedBall_sq_le hgrad_cd.continuous he_norm (hpoinc k)
    have hφ2_le_ψ : ∫ z in B_quart, (φ_b z) ^ 2 ≤ C_P * r ^ (2 * k) :=
      (setIntegral_mono_on hφ2_int hψb_int measurableSet_closedBall fun z _ ↦ hpt_cs z).trans
        hψ_bd
    have hcs_b := (integrable_mul_of_sq_integrable (μ := volume.restrict B_quart)
      (f := fun _ : E ↦ (1 : ℝ)) (g := φ_b)
      (fun _ ↦ zero_le_one) (fun z ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
        norm_nonneg _)
      aestronglyMeasurable_const hφb_int.aestronglyMeasurable
      (integrableOn_const measure_closedBall_lt_top.ne) hφ2_int).2
    have h1_bq : ∫ _ in B_quart, ((1 : ℝ) ^ 2) = volume.real B_quart := by simp [measureReal_def]
    have hC_P_nn : 0 ≤ C_P :=
      (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _).trans
        (by simpa using hpoinc 0)
    have hprod_le : (∫ z in B_quart, φ_b z) ^ 2 ≤
        (volume.real B_quart * (√(C_P / volume.real B_quart) * r ^ k)) ^ 2 := by
      have hcs1 : ∫ z in B_quart, φ_b z ≤
          √(volume.real B_quart) * √(∫ z in B_quart, (φ_b z) ^ 2) := by
        simpa [h1_bq] using hcs_b
      have hnn1 : 0 ≤ ∫ z in B_quart, φ_b z :=
        setIntegral_nonneg measurableSet_closedBall
          fun z _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
      have hnn2 : 0 ≤ ∫ z in B_quart, (φ_b z) ^ 2 :=
        setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _
      calc (∫ z in B_quart, φ_b z) ^ 2
          ≤ (√(volume.real B_quart) * √(∫ z in B_quart, (φ_b z) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ hnn1 hcs1 2
        _ = volume.real B_quart * ∫ z in B_quart, (φ_b z) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hBq_real_pos.le, Real.sq_sqrt hnn2]
        _ ≤ volume.real B_quart * (C_P * r ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left hφ2_le_ψ hBq_real_pos.le
        _ = (volume.real B_quart * (√(C_P / volume.real B_quart) * r ^ k)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2]
            field_simp [hBq_real_pos.ne']
    have hnn1 : 0 ≤ ∫ z in B_quart, φ_b z :=
      setIntegral_nonneg measurableSet_closedBall
        fun z _ ↦ intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
    have hnn_rhs : 0 ≤ volume.real B_quart * (√(C_P / volume.real B_quart) * r ^ k) :=
      mul_nonneg hBq_real_pos.le (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hr_pos.le k))
    calc ∫ z in B_quart, φ_b z
        = √((∫ z in B_quart, φ_b z) ^ 2) := (Real.sqrt_sq hnn1).symm
      _ ≤ √((volume.real B_quart * (√(C_P / volume.real B_quart) * r ^ k)) ^ 2) :=
          Real.sqrt_le_sqrt hprod_le
      _ = volume.real B_quart * (√(C_P / volume.real B_quart) * r ^ k) := Real.sqrt_sq hnn_rhs
  have hcomb_int : ∫ z in B_quart,
        (u (((2 : ℝ) ^ k) • (z - e)) - u (((2 : ℝ) ^ k) • z) + (2 : ℝ) ^ k * ‖v_inf‖) ≤
      (2 : ℝ) ^ k * volume.real B_quart * (√(C_P / volume.real B_quart) * r ^ k) +
        volume.real B_quart * ((2 : ℝ) ^ k * ‖m k - v_inf‖) := by
    have hc : Continuous (fun p : E × ℝ ↦
        ‖∇ u (((2 : ℝ) ^ k) • (p.1 - p.2 • e)) - m k‖) :=
      ((hgrad_cd.continuous.comp ((continuous_const_smul _).comp
        (continuous_fst.sub (continuous_snd.smul continuous_const)))).sub
        continuous_const).norm
    have hI1 : IntegrableOn (fun z : E ↦
        (2 : ℝ) ^ k * ∫ t in (0 : ℝ)..1,
          ‖∇ u (((2 : ℝ) ^ k) • (z - t • e)) - m k‖) B_quart volume :=
      ((continuous_intervalIntegral_unit hc).const_mul _
        |>.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) (1 / 4)))
    have hsub_bq : IntegrableOn (fun z : E ↦
        u (((2 : ℝ) ^ k) • (z - e)) - u (((2 : ℝ) ^ k) • z)) B_quart volume :=
      hu_Bq_sh.sub hu_Bq
    have hpt_add : IntegrableOn (fun z : E ↦
        u (((2 : ℝ) ^ k) • (z - e)) - u (((2 : ℝ) ^ k) • z) + (2 : ℝ) ^ k * ‖v_inf‖)
        B_quart volume :=
      hsub_bq.add (integrableOn_const measure_closedBall_lt_top.ne)
    have hpt_rhs : IntegrableOn (fun z : E ↦
        ((2 : ℝ) ^ k * ∫ t in (0 : ℝ)..1,
          ‖∇ u (((2 : ℝ) ^ k) • (z - t • e)) - m k‖) + (2 : ℝ) ^ k * ‖m k - v_inf‖)
        B_quart volume :=
      hI1.add (integrableOn_const measure_closedBall_lt_top.ne)
    have hmono := setIntegral_mono_on hpt_add hpt_rhs measurableSet_closedBall hpt_ftc
    rw [integral_add hI1 (integrableOn_const measure_closedBall_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hmono
    have h2k_sq_b : (2 : ℝ) ^ k * ∫ z in B_quart, ∫ t in (0 : ℝ)..1,
        ‖∇ u (((2 : ℝ) ^ k) • (z - t • e)) - m k‖ ≤
        (2 : ℝ) ^ k * (volume.real B_quart * (√(C_P / volume.real B_quart) * r ^ k)) :=
      mul_le_mul_of_nonneg_left hsq_b h2k_pos.le
    linarith
  have hLHS_eq : ∫ z in B_quart,
        (u (((2 : ℝ) ^ k) • (z - e)) - u (((2 : ℝ) ^ k) • z) + (2 : ℝ) ^ k * ‖v_inf‖) =
      volume.real B_quart * (b k - a k + (2 : ℝ) ^ k * ‖v_inf‖) := by
    have hsub_bq : IntegrableOn (fun z : E ↦
        u (((2 : ℝ) ^ k) • (z - e)) - u (((2 : ℝ) ^ k) • z)) B_quart volume :=
      hu_Bq_sh.sub hu_Bq
    rw [integral_add hsub_bq (integrableOn_const measure_closedBall_lt_top.ne),
      integral_sub hu_Bq_sh hu_Bq, setIntegral_const, smul_eq_mul]
    dsimp only [a, b]
    field_simp [hBq_real_pos.ne']
  rw [hLHS_eq] at hcomb_int
  have hdiv_vol : b k - a k + (2 : ℝ) ^ k * ‖v_inf‖ ≤
      (2 : ℝ) ^ k * (√(C_P / volume.real B_quart) * r ^ k) + (2 : ℝ) ^ k * ‖m k - v_inf‖ := by
    have h1 : b k - a k + (2 : ℝ) ^ k * ‖v_inf‖ ≤
        ((2 : ℝ) ^ k * volume.real B_quart * (√(C_P / volume.real B_quart) * r ^ k) +
          volume.real B_quart * ((2 : ℝ) ^ k * ‖m k - v_inf‖)) / volume.real B_quart :=
      (le_div_iff₀' hBq_real_pos).mpr hcomb_int
    have h2 : ((2 : ℝ) ^ k * volume.real B_quart * (√(C_P / volume.real B_quart) * r ^ k) +
          volume.real B_quart * ((2 : ℝ) ^ k * ‖m k - v_inf‖)) / volume.real B_quart =
        (2 : ℝ) ^ k * (√(C_P / volume.real B_quart) * r ^ k) + (2 : ℝ) ^ k * ‖m k - v_inf‖ := by
      field_simp [hBq_real_pos.ne']
    linarith
  have h2k_inv : b k / (2 : ℝ) ^ k - a k / (2 : ℝ) ^ k + ‖v_inf‖ ≤
      √(C_P / volume.real B_quart) * r ^ k + ‖m k - v_inf‖ := by
    have := div_le_div_of_nonneg_right hdiv_vol h2k_pos.le
    field_simp [h2k_pos.ne'] at this ⊢
    linarith
  have hm_bd := hv_tail k
  dsimp only [C_b]
  linarith

/-- For a $C^2$ positive function $u$ on $(E, \mathrm{volume})$ with $\dim E \ge 3$ and
$D(\nabla u) \in L^2(E)$, the dyadic gradient means `dyadicGradMean u k` converge geometrically to
$0$. -/
theorem dyadicGradMean_tendsto_zero (hd : 3 ≤ finrank ℝ E) {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_pos : ∀ x : E, 0 < u x)
    (hfd_int : Integrable (fun x : E ↦ ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2) volume) :
    let d := finrank ℝ E
    let r : ℝ := (√((2 : ℝ) ^ (d - 2)))⁻¹
    let C_P : ℝ := 16 * (2 : ℝ) ^ d * ∫ x : E, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2
    let M_step : ℝ := √((4 * C_P) / volume.real (closedBall (0 : E) 1))
    Tendsto (dyadicGradMean u) atTop (𝓝 0) ∧
      ∀ k : ℕ, ‖dyadicGradMean u k‖ ≤ (M_step / (1 - r)) * r ^ k := by
  intro d r C_P M_step
  have hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u z) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have hC_P_nn : 0 ≤ C_P := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hM_step_nn : 0 ≤ M_step := Real.sqrt_nonneg _
  have hpoinc : ∀ k : ℕ, ∫ z in closedBall (0 : E) 2,
      ‖∇ u (((2 : ℝ) ^ k) • z) - dyadicGradMean u k‖ ^ 2 ≤ C_P * r ^ (2 * k) :=
    dyadic_poincare_bound hd hgrad_cd hfd_int
  obtain ⟨v_inf, hv_lim, hv_tail⟩ := exists_dyadicGradMean_limit hd hgrad_cd hfd_int
  have hv_zero : v_inf = 0 := by
    by_contra hv_ne
    have hv_norm_pos : 0 < ‖v_inf‖ := norm_pos_iff.mpr hv_ne
    let e : E := ‖v_inf‖⁻¹ • v_inf
    have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hv_norm_pos.ne']
    have hv_inner_e : ⟪v_inf, e⟫_ℝ = ‖v_inf‖ := by
      dsimp only [e]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
        mul_div_cancel_left₀ _ hv_norm_pos.ne']
    set B_quart : Set E := closedBall (0 : E) (1 / 4)
    have hBq_pos : 0 < volume B_quart :=
      (Metric.measure_ball_pos volume 0 (by norm_num)).trans_le
        (measure_mono Metric.ball_subset_closedBall)
    have hBq_real_pos : 0 < volume.real B_quart := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hBq_pos.ne' measure_closedBall_lt_top.ne
    let a : ℕ → ℝ := fun k ↦ (volume.real B_quart)⁻¹ * ∫ z in B_quart, u (((2 : ℝ) ^ k) • z)
    let b : ℕ → ℝ := fun k ↦ (volume.real B_quart)⁻¹ *
      ∫ z in B_quart, u (((2 : ℝ) ^ k) • (z - e))
    have hb_pos : ∀ k : ℕ, 0 < b k := fun k ↦ by
      have hne : B_quart.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
      obtain ⟨z_min, _, hz_min⟩ := (isCompact_closedBall (0 : E) (1 / 4)).exists_isMinOn hne
        (hu.continuous.comp ((continuous_const_smul ((2 : ℝ) ^ k)).comp
          (continuous_id.sub continuous_const))).continuousOn
      set c_min := u (((2 : ℝ) ^ k) • (z_min - e))
      have hc_min_pos : 0 < c_min := hu_pos _
      have hint_b : IntegrableOn (fun z : E ↦ u (((2 : ℝ) ^ k) • (z - e))) B_quart volume :=
        ((hu.continuous.comp ((continuous_const_smul ((2 : ℝ) ^ k)).comp
          (continuous_id.sub continuous_const))).continuousOn).integrableOn_compact
          (isCompact_closedBall (0 : E) (1 / 4))
      have hge : volume.real B_quart * c_min ≤ ∫ z in B_quart, u (((2 : ℝ) ^ k) • (z - e)) := by
        calc volume.real B_quart * c_min
            = ∫ _ in B_quart, c_min := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ z in B_quart, u (((2 : ℝ) ^ k) • (z - e)) :=
              setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne) hint_b
                measurableSet_closedBall fun z hz ↦ hz_min hz
      have h1 : 0 < (volume.real B_quart)⁻¹ * (volume.real B_quart * c_min) := by
        rw [← mul_assoc, inv_mul_cancel₀ hBq_real_pos.ne', one_mul]
        exact hc_min_pos
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hBq_real_pos.le))
    have ha_div_zero : Tendsto (fun k : ℕ ↦ a k / (2 : ℝ) ^ k) atTop (𝓝 0) :=
      dyadic_ball_avg_div_tendsto_zero hd hu hC_P_nn hM_step_nn hpoinc hv_tail
    obtain ⟨hr_pos, _, hr_lt_one⟩ := dyadic_r_lt_one (E := E) hd
    set C_b : ℝ := √(C_P / volume.real B_quart) + M_step / (1 - r)
    have hb_step := dyadic_shift_avg_sub_le hd hu he_norm hv_inner_e hpoinc hv_tail
    have hr_zero : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one
    have hupper_lim : Tendsto (fun k : ℕ ↦ a k / (2 : ℝ) ^ k - ‖v_inf‖ + C_b * r ^ k)
        atTop (𝓝 (-‖v_inf‖)) := by
      simpa using ((ha_div_zero.sub tendsto_const_nhds).add (hr_zero.const_mul C_b))
    have hneg_ev : ∀ᶠ k : ℕ in atTop, b k / (2 : ℝ) ^ k < 0 := by
      have hlt : ∀ᶠ k : ℕ in atTop, a k / (2 : ℝ) ^ k - ‖v_inf‖ + C_b * r ^ k < 0 :=
        hupper_lim.eventually (Iio_mem_nhds (neg_lt_zero.mpr hv_norm_pos))
      filter_upwards [hlt] with k hk
      linarith [hb_step k]
    obtain ⟨k, hk⟩ := hneg_ev.exists
    have hb_nn : 0 < b k / (2 : ℝ) ^ k := div_pos (hb_pos k) (by positivity)
    linarith
  subst hv_zero
  exact ⟨hv_lim, fun k ↦ by simpa only [sub_zero] using hv_tail k⟩

end HighDimDyadicPoincare

end Papers.arxiv_2601_12944
