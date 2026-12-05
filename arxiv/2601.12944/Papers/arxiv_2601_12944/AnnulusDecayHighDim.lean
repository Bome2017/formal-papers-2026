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

public import Papers.arxiv_2601_12944.HighDimPoincare

import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# High-Dimensional Annulus Cutoff Decay ($d \ge 3$)

Proves that in dimension $d \ge 3$, for any $C^2$ positive function $u : E \to (0, \infty)$ on
$(E, \mathrm{volume})$ satisfying the three integrability hypotheses `hint1, hint3, hint4`,
the radial-cutoff Bochner error
$$\frac{1}{2^k}\int_{2^k \le \|x\| \le 2^{k+1}}
  \left(2\|D(\nabla u)(x)\| + 2|\Delta u(x)| + \frac{\|\nabla u(x)\|^2}{u(x)}\right)
  \|\nabla u(x)\|\,dx$$
tends to $0$ as $k \to \infty$ using the dyadic Poincaré bound (`dyadic_poincare_bound`) and
vanishing gradient-mean limit (`dyadicGradMean_tendsto_zero`).

## Main declarations

- `cutoff_bochner_error_tendsto_zero_finrank_ge_three`.

## Source correspondence

- `mm.tex`, Section 4:
  - Auxiliary Euclidean estimate supporting `GeneralBochner`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set TauCeti
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section HighDimAnnulusDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma integrable_cutoff_rhs_sq_gb {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (hu_pos : ∀ x : E, 0 < u x)
    (hint1 : Integrable (fun x : E ↦ (Δ u x) ^ 2) volume)
    (hint3 : Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume)
    (hint4 : Integrable (fun x : E ↦ u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) volume) :
    let G : E → ℝ := fun x ↦ 2 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ + 2 * |Δ u x| +
      ‖∇ u x‖ ^ 2 / u x
    Continuous G ∧ Integrable (fun x : E ↦ (G x) ^ 2) volume := by
  intro G
  have hnorm_fd := (integrable_hessianFrobNormSq_u_and_norm_fderiv_grad hu hu_pos hint3 hint4).2
  have hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u z) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have hG_cont : Continuous G :=
    (((hgrad_cd.continuous_fderiv one_ne_zero).norm.const_mul 2).add
      (hu.continuous_laplacian.abs.const_mul 2)).add
      ((hgrad_cd.continuous.norm.pow 2).div hu.continuous fun x ↦ (hu_pos x).ne')
  refine ⟨hG_cont, ?_⟩
  have hdom : Integrable (fun x : E ↦
      12 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2 + 12 * (Δ u x) ^ 2 +
        3 * (‖∇ u x‖ ^ 4 / (u x) ^ 2)) volume :=
    ((hnorm_fd.const_mul 12).add (hint1.const_mul 12)).add (hint3.const_mul 3)
  refine hdom.mono' (hG_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hpow4 : (‖∇ u x‖ ^ 2 / u x) ^ 2 = ‖∇ u x‖ ^ 4 / (u x) ^ 2 := by
    rw [div_pow, ← pow_mul]
  have hsq_abs : |Δ u x| ^ 2 = (Δ u x) ^ 2 := sq_abs _
  nlinarith [sq_nonneg (2 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ - 2 * |Δ u x|),
    sq_nonneg (2 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ - ‖∇ u x‖ ^ 2 / u x),
    sq_nonneg (2 * |Δ u x| - ‖∇ u x‖ ^ 2 / u x), hpow4, hsq_abs]

/-- In dimension $d \ge 3$, for $u \in C^2(E)$ positive satisfying `hint1, hint3, hint4`,
$$\frac{1}{2^k}\int_{2^k \le \|x\| \le 2^{k+1}} G(x)\,\|\nabla u(x)\|\,dx \to 0
\qquad (k \to \infty).$$ -/
theorem cutoff_bochner_error_tendsto_zero_finrank_ge_three (hd : 3 ≤ finrank ℝ E)
    {u : E → ℝ} (hu : ContDiff ℝ 2 u) (hu_pos : ∀ x : E, 0 < u x)
    (hint1 : Integrable (fun x : E ↦ (Δ u x) ^ 2) volume)
    (hint3 : Integrable (fun x : E ↦ ‖∇ u x‖ ^ 4 / (u x) ^ 2) volume)
    (hint4 : Integrable (fun x : E ↦ u x * hessianFrobNormSq (fun y : E ↦ √(u y)) x) volume) :
    let G : E → ℝ := fun x ↦ 2 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ + 2 * |Δ u x| +
      ‖∇ u x‖ ^ 2 / u x
    Tendsto (fun k : ℕ ↦ (1 / ((2 : ℝ) ^ k)) *
      ∫ x in closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k),
        G x * ‖∇ u x‖) atTop (𝓝 0) := by
  intro G
  obtain ⟨hG_cont, hG2_int⟩ := integrable_cutoff_rhs_sq_gb hu hu_pos hint1 hint3 hint4
  have hfd_int := (integrable_hessianFrobNormSq_u_and_norm_fderiv_grad hu hu_pos hint3 hint4).2
  have hgrad_cd : ContDiff ℝ 1 (fun z : E ↦ ∇ u z) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  set d := finrank ℝ E
  set S : Set E := closedBall (0 : E) 2
  set r : ℝ := (√((2 : ℝ) ^ (d - 2)))⁻¹
  set C_P : ℝ := 16 * (2 : ℝ) ^ d * ∫ x : E, ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ ^ 2
  set M_step : ℝ := √((4 * C_P) / volume.real (closedBall (0 : E) 1))
  set M_tot : ℝ := M_step / (1 - r)
  set m : ℕ → E := dyadicGradMean u
  have hS_pos : 0 < volume S :=
    (Metric.measure_ball_pos volume 0 two_pos).trans_le (measure_mono Metric.ball_subset_closedBall)
  have hS_real_pos : 0 < volume.real S := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hS_pos.ne' measure_closedBall_lt_top.ne
  have hr_sq : r ^ 2 = ((2 : ℝ) ^ (d - 2))⁻¹ := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hr_pow_eq : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ 2 * (((2 : ℝ) ^ k) ^ d)⁻¹ = r ^ (2 * k) := by
    intro k
    have hpow_d : ((2 : ℝ) ^ k) ^ d = ((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k) ^ (d - 2) := by
      rw [← pow_add, show 2 + (d - 2) = d by omega]
    have h2k_ne : ((2 : ℝ) ^ k) ^ 2 ≠ 0 := by positivity
    calc ((2 : ℝ) ^ k) ^ 2 * (((2 : ℝ) ^ k) ^ d)⁻¹
        = ((2 : ℝ) ^ k) ^ 2 * (((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k) ^ (d - 2))⁻¹ := by
          rw [hpow_d]
      _ = ((2 : ℝ) ^ k) ^ 2 * (((2 : ℝ) ^ k) ^ 2)⁻¹ * (((2 : ℝ) ^ k) ^ (d - 2))⁻¹ := by
          rw [mul_inv, mul_assoc]
      _ = (((2 : ℝ) ^ k) ^ (d - 2))⁻¹ := by rw [mul_inv_cancel₀ h2k_ne, one_mul]
      _ = ((2 : ℝ) ^ (k * (d - 2)))⁻¹ := by rw [← pow_mul]
      _ = (((2 : ℝ) ^ (d - 2)) ^ k)⁻¹ := by rw [mul_comm k (d - 2), pow_mul]
      _ = (((2 : ℝ) ^ (d - 2))⁻¹) ^ k := (inv_pow _ k).symm
      _ = (r ^ 2) ^ k := by rw [hr_sq]
      _ = r ^ (2 * k) := (pow_mul r 2 k).symm
  have hpoinc : ∀ k : ℕ, ∫ z in S, ‖∇ u (((2 : ℝ) ^ k) • z) - m k‖ ^ 2 ≤ C_P * r ^ (2 * k) :=
    dyadic_poincare_bound hd hgrad_cd hfd_int
  have hm_tail : ∀ k : ℕ, ‖m k‖ ≤ M_tot * r ^ k :=
    (dyadicGradMean_tendsto_zero hd hu hu_pos hfd_int).2
  have hm_norm_sq : ∀ k : ℕ, ‖m k‖ ^ 2 ≤ M_tot ^ 2 * r ^ (2 * k) := by
    intro k
    calc ‖m k‖ ^ 2 ≤ (M_tot * r ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hm_tail k) 2
      _ = M_tot ^ 2 * r ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
  set C_unif : ℝ := 2 * C_P + 2 * volume.real S * M_tot ^ 2
  have hgrad2_ann : ∀ k : ℕ,
      (1 / ((2 : ℝ) ^ k) ^ 2) *
        ∫ x in closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k),
          ‖∇ u x‖ ^ 2 ≤ C_unif := by
    intro k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    set A := closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k)
    have hA_sub : A ⊆ ((2 : ℝ) ^ k) • S := by
      intro x hx
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ h2k_pos.ne']
      simp only [S, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr h2k_pos)]
      have hx_le : ‖x‖ ≤ 2 * (2 : ℝ) ^ k := by
        simpa [A, Metric.mem_closedBall, dist_zero_right] using hx.1
      rw [inv_mul_le_iff₀ h2k_pos]
      linarith
    have hgrad2_S : IntegrableOn (fun x : E ↦ ‖∇ u x‖ ^ 2) (((2 : ℝ) ^ k) • S) volume :=
      (hgrad_cd.continuous.norm.pow 2).continuousOn.integrableOn_compact
        ((isCompact_closedBall (0 : E) 2).smul ((2 : ℝ) ^ k))
    have hmono := setIntegral_mono_set hgrad2_S (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hA_sub)
    have hchg : ∫ z in S, ‖∇ u (((2 : ℝ) ^ k) • z)‖ ^ 2 =
        (((2 : ℝ) ^ k) ^ d)⁻¹ * ∫ x in ((2 : ℝ) ^ k) • S, ‖∇ u x‖ ^ 2 := by
      rw [Measure.setIntegral_comp_smul_of_pos volume (fun x ↦ ‖∇ u x‖ ^ 2) S h2k_pos,
        smul_eq_mul]
    have hpt : ∀ z ∈ S, ‖∇ u (((2 : ℝ) ^ k) • z)‖ ^ 2 ≤
        2 * ‖∇ u (((2 : ℝ) ^ k) • z) - m k‖ ^ 2 + 2 * ‖m k‖ ^ 2 := by
      intro z _
      have h1 : ‖∇ u (((2 : ℝ) ^ k) • z)‖ ≤ ‖∇ u (((2 : ℝ) ^ k) • z) - m k‖ + ‖m k‖ := by
        calc ‖∇ u (((2 : ℝ) ^ k) • z)‖
            = ‖(∇ u (((2 : ℝ) ^ k) • z) - m k) + m k‖ := by congr 1; abel
          _ ≤ ‖∇ u (((2 : ℝ) ^ k) • z) - m k‖ + ‖m k‖ := norm_add_le _ _
      have h2 : ‖∇ u (((2 : ℝ) ^ k) • z)‖ ^ 2 ≤
          (‖∇ u (((2 : ℝ) ^ k) • z) - m k‖ + ‖m k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖∇ u (((2 : ℝ) ^ k) • z) - m k‖ - ‖m k‖)]
    have hint_z : IntegrableOn (fun z : E ↦ ‖∇ u (((2 : ℝ) ^ k) • z)‖ ^ 2) S volume :=
      ((hgrad_cd.continuous.comp (continuous_const_smul _)).norm.pow 2
        |>.continuousOn).integrableOn_compact (isCompact_closedBall (0 : E) 2)
    have hint_d : IntegrableOn (fun z : E ↦ ‖∇ u (((2 : ℝ) ^ k) • z) - m k‖ ^ 2) S volume :=
      (((hgrad_cd.continuous.comp (continuous_const_smul _)).sub continuous_const).norm.pow 2
        |>.continuousOn).integrableOn_compact (isCompact_closedBall (0 : E) 2)
    have hint_rhs : IntegrableOn (fun z : E ↦
        2 * ‖∇ u (((2 : ℝ) ^ k) • z) - m k‖ ^ 2 + 2 * ‖m k‖ ^ 2) S volume :=
      (hint_d.const_mul 2).add (integrableOn_const measure_closedBall_lt_top.ne)
    have hmono_z := setIntegral_mono_on hint_z hint_rhs measurableSet_closedBall hpt
    rw [integral_add (hint_d.const_mul 2) (integrableOn_const measure_closedBall_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hmono_z
    have hS_bd : ∫ z in S, ‖∇ u (((2 : ℝ) ^ k) • z)‖ ^ 2 ≤
        C_unif * r ^ (2 * k) := by
      calc ∫ z in S, ‖∇ u (((2 : ℝ) ^ k) • z)‖ ^ 2
          ≤ 2 * (C_P * r ^ (2 * k)) + volume.real S * (2 * (M_tot ^ 2 * r ^ (2 * k))) := by
            have hpo := hpoinc k
            have hmk := hm_norm_sq k
            nlinarith [hS_real_pos]
        _ = C_unif * r ^ (2 * k) := by dsimp only [C_unif]; ring
    have hcancel : (((2 : ℝ) ^ k) ^ d) * r ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by
      have hrp := hr_pow_eq k
      have hne : ((2 : ℝ) ^ k) ^ d ≠ 0 := by positivity
      calc (((2 : ℝ) ^ k) ^ d) * r ^ (2 * k)
          = (((2 : ℝ) ^ k) ^ d) * (((2 : ℝ) ^ k) ^ 2 * (((2 : ℝ) ^ k) ^ d)⁻¹) := by rw [hrp]
        _ = ((2 : ℝ) ^ k) ^ 2 := by field_simp [hne]
    calc (1 / ((2 : ℝ) ^ k) ^ 2) * ∫ x in A, ‖∇ u x‖ ^ 2
        ≤ (1 / ((2 : ℝ) ^ k) ^ 2) * ∫ x in ((2 : ℝ) ^ k) • S, ‖∇ u x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (1 / ((2 : ℝ) ^ k) ^ 2) * (((2 : ℝ) ^ k) ^ d *
            ∫ z in S, ‖∇ u (((2 : ℝ) ^ k) • z)‖ ^ 2) := by
          rw [hchg]
          have hne : ((2 : ℝ) ^ k) ^ d ≠ 0 := by positivity
          field_simp [hne]
      _ ≤ (1 / ((2 : ℝ) ^ k) ^ 2) * (((2 : ℝ) ^ k) ^ d * (C_unif * r ^ (2 * k))) := by
          gcongr
      _ = (1 / ((2 : ℝ) ^ k) ^ 2) * (C_unif * (((2 : ℝ) ^ k) ^ d * r ^ (2 * k))) := by ring
      _ = C_unif := by rw [hcancel]; field_simp [h2k_pos.ne']
  have hmain_bound : ∀ k : ℕ,
      (1 / ((2 : ℝ) ^ k)) *
        ∫ x in closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k),
          G x * ‖∇ u x‖ ≤
        √C_unif * √(∫ x in closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k),
          (G x) ^ 2) := by
    intro k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    set A := closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k)
    have hG2_A : IntegrableOn (fun x : E ↦ (G x) ^ 2) A volume := hG2_int.integrableOn
    have hgrad2_A : IntegrableOn (fun x : E ↦ ‖∇ u x‖ ^ 2) A volume :=
      ((hgrad_cd.continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : E) (2 * ((2 : ℝ) ^ k)))).mono_set Set.sdiff_subset
    have hG_nn : ∀ x : E, 0 ≤ G x := fun x ↦ by
      dsimp only [G]
      exact add_nonneg (add_nonneg (by positivity) (by positivity))
        (div_nonneg (sq_nonneg _) (hu_pos x).le)
    have hcs := (integrable_mul_of_sq_integrable (μ := volume.restrict A)
      (f := G) (g := fun x : E ↦ ‖∇ u x‖)
      hG_nn (fun _ ↦ norm_nonneg _)
      hG_cont.aestronglyMeasurable hgrad_cd.continuous.norm.aestronglyMeasurable
      hG2_A hgrad2_A).2
    have h1 : (1 / ((2 : ℝ) ^ k)) * ∫ x in A, G x * ‖∇ u x‖ ≤
        (1 / ((2 : ℝ) ^ k)) * (√(∫ x in A, (G x) ^ 2) * √(∫ x in A, ‖∇ u x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have h2 : (1 / ((2 : ℝ) ^ k)) * √(∫ x in A, ‖∇ u x‖ ^ 2) =
        √((1 / ((2 : ℝ) ^ k) ^ 2) * ∫ x in A, ‖∇ u x‖ ^ 2) := by
      rw [Real.sqrt_mul (by positivity), one_div, one_div, Real.sqrt_inv, Real.sqrt_sq h2k_pos.le]
    have h3 : √((1 / ((2 : ℝ) ^ k) ^ 2) * ∫ x in A, ‖∇ u x‖ ^ 2) ≤ √C_unif :=
      Real.sqrt_le_sqrt (hgrad2_ann k)
    calc (1 / ((2 : ℝ) ^ k)) * ∫ x in A, G x * ‖∇ u x‖
        ≤ √(∫ x in A, (G x) ^ 2) * ((1 / ((2 : ℝ) ^ k)) * √(∫ x in A, ‖∇ u x‖ ^ 2)) := by
          linarith
      _ = √(∫ x in A, (G x) ^ 2) * √((1 / ((2 : ℝ) ^ k) ^ 2) * ∫ x in A, ‖∇ u x‖ ^ 2) := by
          rw [h2]
      _ ≤ √(∫ x in A, (G x) ^ 2) * √C_unif := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
      _ = √C_unif * √(∫ x in A, (G x) ^ 2) := mul_comm _ _
  have htend_rhs : Tendsto (fun k : ℕ ↦ √C_unif *
      √(∫ x in closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k),
        (G x) ^ 2)) atTop (𝓝 0) := by
    have hpow_atTop : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hG2_zero := (tendsto_setIntegral_annulus_zero hG2_int (fun _ ↦ sq_nonneg _)).comp
      hpow_atTop
    have hsqrt_zero : Tendsto (fun k : ℕ ↦
        √(∫ x in closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k),
          (G x) ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦
          √(∫ x in closedBall (0 : E) (2 * ((2 : ℝ) ^ k)) \ ball (0 : E) ((2 : ℝ) ^ k),
            (fun x ↦ 2 * ‖fderiv ℝ (fun z : E ↦ ∇ u z) x‖ + 2 * |Δ u x| +
              ‖∇ u x‖ ^ 2 / u x) x ^ 2)) atTop (𝓝 (√0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hG2_zero
      rw [Real.sqrt_zero] at h0
      exact h0
    simpa using hsqrt_zero.const_mul (√C_unif)
  refine squeeze_zero ?_ hmain_bound htend_rhs
  intro k
  refine mul_nonneg (by positivity) (setIntegral_nonneg
    (measurableSet_closedBall.diff measurableSet_ball) fun x _ ↦
      mul_nonneg (by
        dsimp only [G]
        exact add_nonneg (add_nonneg (by positivity) (by positivity))
          (div_nonneg (sq_nonneg _) (hu_pos x).le)) (norm_nonneg _))

end HighDimAnnulusDecay

end Papers.arxiv_2601_12944
