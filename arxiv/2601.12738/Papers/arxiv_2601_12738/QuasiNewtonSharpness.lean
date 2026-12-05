module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Zakaria Mazgouri,
and Michel Théra, "Monotonicity of Pairs of Operators and Generalized Inertial
Proximal Method", arXiv:2601.12738 (v1), https://arxiv.org/abs/2601.12738.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2601_12738/README.md. -/

public import Papers.arxiv_2601_12738.LocalQuasiNewton

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sharpness Counterexamples for the Fixed-Derivative Quasi-Newton Method

This module establishes compiling Hilbert-space counterexamples documenting the two implicit
convergence conditions in the fixed-derivative quasi-Newton theorem of Section 3.2 of
`arXiv:2601.12738v1` (`Papers.arxiv_2601_12738.LocalQuasiNewton`):

1. **Oversize step-size counterexample (`quasiNewton_oversize_step_counterexample`)**: on
   $\mathcal{H} = \mathbb{R}$ with $f = \mathrm{id}$, $x^* = \tilde{x} = 0$, $\alpha = 1$,
   $L_f = 1$, $\varepsilon = 2$, $\varepsilon_1 = 1$, $x_0 = 1/2 \in W$, and $h = 2 > 0$, every
   iterate remains inside $W = (-1, 1)$ while $x_k = (-1)^k / 2$ oscillates without converging.
2. **Neighborhood-exit counterexample (`quasiNewton_exit_neighborhood_counterexample`)**: on
   `EuclideanSpace ℝ (Fin 2)` ($\mathbb{R}^2$), there exists a globally $C^1$ nonlinear operator
   $f : \mathbb{R}^2 \to \mathbb{R}^2$ with $x^* = 0$, $f'(0) = \mathrm{id}$, $\frac{1}{2}$-strong
   pair monotonicity and $2$-Lipschitz continuity on $B(0, 0.5001)$, $\varepsilon_1 = 1/2$,
   $\tilde{x} = (0.499, 0)^\top \in W$ with $f(\tilde{x}) = 0$, and $x_0 = (0.499, 0.031)^\top \in
   W$ such that at the proof's step size $h = \alpha / L_f^2 = 1/8$, the first iterate $x_1$ exits
   $W$ and remains stationary at $x_1 \ne \tilde{x}$ for all $k \ge 1$.

## Main declarations

All declarations in this module live in namespace `Papers.arxiv_2601_12738`:

- `quasiNewton_oversize_step_counterexample`
- `quasiNewton_exit_neighborhood_counterexample`

## Source correspondence

Anchored to `LMT_2026.tex` (`arXiv:2601.12738v1`, Section 3.2,
equations `\label{stm}`–`\label{quan}` and `\label{thm310}`, lines 736–802).

## Formalization Notes

Demonstrates on genuine Hilbert-space carriers that linear convergence in `\label{thm310}` requires
both an upper step-size bound $h < 2 \alpha / L_f^2$ and a centering margin ensuring $x_k \in W$
when $\tilde{x} \ne x^*$; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_12738

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-- Counterexample on $\mathbb{R}$ showing that unrestricted positive step sizes $h > 0$ fail to
give convergence of the quasi-Newton sequence even when $f = \mathrm{id}$, $x^* = \tilde{x} = 0$,
and every iterate remains inside $W$: at $h = 2$ and $x_0 = 1 / 2 \in (-1, 1)$, the sequence
oscillates as $x_k = (-1)^k / 2$ and does not converge to $0$. -/
theorem quasiNewton_oversize_step_counterexample :
    let f : ℝ → ℝ := id
    let dfStar := ContinuousLinearEquiv.refl ℝ ℝ
    ContDiff ℝ 1 f ∧
      fderiv ℝ f 0 = ContinuousLinearMap.id ℝ ℝ ∧
      IsStronglyMonotonePairOn 1 (ofFun f) (ofFun dfStar) (Metric.ball (0 : ℝ) 2) ∧
      LipschitzOnWith 1 f (Metric.ball (0 : ℝ) 2) ∧
      quasiNewtonNeighborhood dfStar 0 1 ⊆ Metric.ball (0 : ℝ) 2 ∧
      (0 : ℝ) ∈ quasiNewtonNeighborhood dfStar 0 1 ∧
      f 0 = 0 ∧
      (1 / 2 : ℝ) ∈ quasiNewtonNeighborhood dfStar 0 1 ∧
      (0 : ℝ) < 2 ∧
      (∀ k, quasiNewtonSeq f dfStar 2 (1 / 2) k ∈ quasiNewtonNeighborhood dfStar 0 1) ∧
      ¬ Tendsto (quasiNewtonSeq f dfStar 2 (1 / 2)) atTop (𝓝 (0 : ℝ)) := by
  dsimp only
  have hseq : ∀ k : ℕ,
      quasiNewtonSeq (id : ℝ → ℝ) (ContinuousLinearEquiv.refl ℝ ℝ) 2 (1 / 2) k =
        (-1 : ℝ) ^ k * (1 / 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [quasiNewtonSeq_succ, ih]
      simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply, id_eq,
        smul_eq_mul, pow_succ]
      ring
  have hnorm_half : ∀ k : ℕ,
      ‖quasiNewtonSeq (id : ℝ → ℝ) (ContinuousLinearEquiv.refl ℝ ℝ) 2 (1 / 2) k‖ = 1 / 2 := by
    intro k
    rw [hseq k, norm_mul, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul,
      Real.norm_of_nonneg (by norm_num)]
  refine ⟨contDiff_id, fderiv_id, ?_, LipschitzWith.id.lipschitzOnWith, ?_, ?_, rfl, ?_,
    zero_lt_two, ?_, ?_⟩
  · rw [isStronglyMonotonePairOn_ofFun_iff]
    refine ⟨zero_lt_one, fun x _ y _ ↦ ?_⟩
    simp only [id_eq, ContinuousLinearEquiv.refl_apply, real_inner_self_eq_norm_sq, one_mul, le_rfl]
  · intro x hx
    rw [mem_quasiNewtonNeighborhood_iff] at hx
    rw [Metric.mem_ball, dist_eq_norm]
    simpa using hx.trans (by norm_num)
  · rw [mem_quasiNewtonNeighborhood_iff]
    norm_num
  · rw [mem_quasiNewtonNeighborhood_iff]
    norm_num
  · intro k
    rw [mem_quasiNewtonNeighborhood_iff, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.refl_apply, sub_zero, hnorm_half k]
    norm_num
  · intro htend
    have hnorm0 : Tendsto
        (fun k ↦ ‖quasiNewtonSeq (id : ℝ → ℝ) (ContinuousLinearEquiv.refl ℝ ℝ) 2 (1 / 2) k‖)
        atTop (𝓝 ‖(0 : ℝ)‖) := htend.norm
    simp only [hnorm_half, norm_zero, tendsto_const_nhds_iff] at hnorm0
    norm_num at hnorm0

private noncomputable def hermiteClamp (t : ℝ) : ℝ :=
  max 0 (min 1 ((t - 25011 / 100000) * 100000))

private noncomputable def hermiteCutoff (t : ℝ) : ℝ :=
  1 - 3 * hermiteClamp t ^ 2 + 2 * hermiteClamp t ^ 3

private noncomputable def hermiteCutoffDeriv (t : ℝ) : ℝ :=
  -600000 * (hermiteClamp t * (1 - hermiteClamp t))

private lemma hermiteClamp_of_le {t : ℝ} (ht : t ≤ 25011 / 100000) : hermiteClamp t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma hermiteClamp_of_ge {t : ℝ} (ht : 25012 / 100000 ≤ t) : hermiteClamp t = 1 := by
  rw [hermiteClamp, min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma hermiteClamp_of_mem_Icc {t : ℝ} (ht₁ : 25011 / 100000 ≤ t)
    (ht₂ : t ≤ 25012 / 100000) :
    hermiteClamp t = (t - 25011 / 100000) * 100000 := by
  rw [hermiteClamp, min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma hermiteCutoff_of_le {t : ℝ} (ht : t ≤ 25011 / 100000) : hermiteCutoff t = 1 := by
  rw [hermiteCutoff, hermiteClamp_of_le ht]; norm_num

private lemma hermiteCutoff_of_ge {t : ℝ} (ht : 25012 / 100000 ≤ t) : hermiteCutoff t = 0 := by
  rw [hermiteCutoff, hermiteClamp_of_ge ht]; norm_num

private lemma hermiteCutoff_of_mem_Icc {t : ℝ} (ht₁ : 25011 / 100000 ≤ t)
    (ht₂ : t ≤ 25012 / 100000) :
    hermiteCutoff t = 1 - 3 * ((t - 25011 / 100000) * 100000) ^ 2 +
      2 * ((t - 25011 / 100000) * 100000) ^ 3 := by
  rw [hermiteCutoff, hermiteClamp_of_mem_Icc ht₁ ht₂]

private lemma hasDerivAt_hermiteCubic (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦
        1 - 3 * ((τ - 25011 / 100000) * 100000) ^ 2 +
          2 * ((τ - 25011 / 100000) * 100000) ^ 3)
      (-600000 * (((t - 25011 / 100000) * 100000) *
        (1 - (t - 25011 / 100000) * 100000))) t := by
  have hu : HasDerivAt (fun τ : ℝ ↦ (τ - 25011 / 100000) * 100000) 100000 t := by
    simpa using ((hasDerivAt_id t).sub_const (25011 / 100000 : ℝ)).mul_const (100000 : ℝ)
  have hp : HasDerivAt
      (fun τ : ℝ ↦
        1 - 3 * ((τ - 25011 / 100000) * 100000) ^ 2 +
          2 * ((τ - 25011 / 100000) * 100000) ^ 3)
      (0 - 3 * (2 * ((t - 25011 / 100000) * 100000) ^ 1 * 100000) +
        2 * (3 * ((t - 25011 / 100000) * 100000) ^ 2 * 100000)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hu.pow 2).const_mul 3)).add ((hu.pow 3).const_mul 2)
  convert hp using 1
  ring

private lemma hasDerivAt_hermiteCutoff (t : ℝ) :
    HasDerivAt hermiteCutoff (hermiteCutoffDeriv t) t := by
  rcases lt_trichotomy t (25011 / 100000) with hlt₁ | rfl | hgt₁
  · have hd0 : hermiteCutoffDeriv t = 0 := by
      rw [hermiteCutoffDeriv, hermiteClamp_of_le hlt₁.le]
      norm_num
    rw [hd0]
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt₁] with τ hτ
    exact hermiteCutoff_of_le hτ.le
  · have hd0 : hermiteCutoffDeriv (25011 / 100000) = 0 := by
      rw [hermiteCutoffDeriv, hermiteClamp_of_le le_rfl]
      norm_num
    rw [hd0, ← hasDerivWithinAt_univ, ← @Iic_union_Ici _ _ (25011 / 100000 : ℝ)]
    refine HasDerivWithinAt.union ?_ ?_
    · exact ((hasDerivAt_const (25011 / 100000 : ℝ) (1 : ℝ)).hasDerivWithinAt).congr
        (fun τ hτ ↦ hermiteCutoff_of_le hτ) (hermiteCutoff_of_le le_rfl)
    · have hcub : HasDerivWithinAt
          (fun τ : ℝ ↦
            1 - 3 * ((τ - 25011 / 100000) * 100000) ^ 2 +
              2 * ((τ - 25011 / 100000) * 100000) ^ 3)
          0 (Ici (25011 / 100000)) (25011 / 100000) := by
        have h := (hasDerivAt_hermiteCubic (25011 / 100000)).hasDerivWithinAt
          (s := Ici (25011 / 100000))
        simpa using h
      have hev : hermiteCutoff =ᶠ[𝓝[Ici (25011 / 100000)] (25011 / 100000)]
          fun τ : ℝ ↦
            1 - 3 * ((τ - 25011 / 100000) * 100000) ^ 2 +
              2 * ((τ - 25011 / 100000) * 100000) ^ 3 := by
        have hlt12 : (25011 / 100000 : ℝ) < 25012 / 100000 := by norm_num
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (gt_mem_nhds hlt12)] with τ hτ₁ hτ₂
        exact hermiteCutoff_of_mem_Icc hτ₁ hτ₂.le
      exact hcub.congr_of_eventuallyEq hev (by rw [hermiteCutoff_of_le le_rfl]; norm_num)
  · rcases lt_trichotomy t (25012 / 100000) with hlt₂ | rfl | hgt₂
    · have hd_eq : hermiteCutoffDeriv t =
          -600000 * (((t - 25011 / 100000) * 100000) *
            (1 - (t - 25011 / 100000) * 100000)) := by
        rw [hermiteCutoffDeriv, hermiteClamp_of_mem_Icc hgt₁.le hlt₂.le]
      rw [hd_eq]
      refine (hasDerivAt_hermiteCubic t).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt₁, gt_mem_nhds hlt₂] with τ hτ₁ hτ₂
      exact hermiteCutoff_of_mem_Icc hτ₁.le hτ₂.le
    · have hd0 : hermiteCutoffDeriv (25012 / 100000) = 0 := by
        rw [hermiteCutoffDeriv, hermiteClamp_of_ge le_rfl]
        norm_num
      rw [hd0, ← hasDerivWithinAt_univ, ← @Iic_union_Ici _ _ (25012 / 100000 : ℝ)]
      refine HasDerivWithinAt.union ?_ ?_
      · have hcub : HasDerivWithinAt
            (fun τ : ℝ ↦
              1 - 3 * ((τ - 25011 / 100000) * 100000) ^ 2 +
                2 * ((τ - 25011 / 100000) * 100000) ^ 3)
            0 (Iic (25012 / 100000)) (25012 / 100000) := by
          have h := (hasDerivAt_hermiteCubic (25012 / 100000)).hasDerivWithinAt
            (s := Iic (25012 / 100000))
          have hval : ((25012 / 100000 : ℝ) - 25011 / 100000) * 100000 = 1 := by norm_num
          simpa [hval] using h
        have hev : hermiteCutoff =ᶠ[𝓝[Iic (25012 / 100000)] (25012 / 100000)]
            fun τ : ℝ ↦
              1 - 3 * ((τ - 25011 / 100000) * 100000) ^ 2 +
                2 * ((τ - 25011 / 100000) * 100000) ^ 3 := by
          have hlt12 : (25011 / 100000 : ℝ) < 25012 / 100000 := by norm_num
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (lt_mem_nhds hlt12)] with τ hτ₂ hτ₁
          exact hermiteCutoff_of_mem_Icc hτ₁.le hτ₂
        exact hcub.congr_of_eventuallyEq hev (by rw [hermiteCutoff_of_ge le_rfl]; norm_num)
      · exact ((hasDerivAt_const (25012 / 100000 : ℝ) (0 : ℝ)).hasDerivWithinAt).congr
          (fun τ hτ ↦ hermiteCutoff_of_ge hτ) (hermiteCutoff_of_ge le_rfl)
    · have hd0 : hermiteCutoffDeriv t = 0 := by
        rw [hermiteCutoffDeriv, hermiteClamp_of_ge hgt₂.le]
        norm_num
      rw [hd0]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt₂] with τ hτ
      exact hermiteCutoff_of_ge hτ.le

private lemma contDiff_hermiteCutoff : ContDiff ℝ 1 hermiteCutoff := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_hermiteCutoff t).differentiableAt, ?_⟩
  have hderiv : deriv hermiteCutoff = hermiteCutoffDeriv :=
    funext fun t ↦ (hasDerivAt_hermiteCutoff t).deriv
  rw [hderiv]
  unfold hermiteCutoffDeriv hermiteClamp
  fun_prop

private noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ)

@[simp]
private lemma vec2_apply_zero (a b : ℝ) : vec2 a b 0 = a := by simp [vec2]

@[simp]
private lemma vec2_apply_one (a b : ℝ) : vec2 a b 1 = b := by simp [vec2]

private lemma norm_sq_euclid2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma inner_euclid2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private noncomputable def exitCoreOp (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (x 0 - 499 / 1000 - (1 / 5) * x 0 * x 1)
    (x 1 + (1 / 5) * (x 0 ^ 2 - (499 / 1000) ^ 2))

private noncomputable def exitWitnessOp (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  hermiteCutoff (‖x‖ ^ 2) • exitCoreOp x

private lemma contDiff_exitWitnessOp : ContDiff ℝ 1 exitWitnessOp := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))).contDiff
  have hc0 : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 - 499 / 1000 - (1 / 5) * x 0 * x 1) :=
    (hp0.sub contDiff_const).sub ((contDiff_const.mul hp0).mul hp1)
  have hc1 : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 + (1 / 5) * (x 0 ^ 2 - (499 / 1000) ^ 2)) :=
    hp1.add (contDiff_const.mul ((hp0.pow 2).sub contDiff_const))
  have hcore : ContDiff ℝ 1 exitCoreOp :=
    (hc0.smul contDiff_const).add (hc1.smul contDiff_const)
  exact (contDiff_hermiteCutoff.comp (contDiff_norm_sq ℝ)).smul hcore

private lemma exitWitnessOp_eq_core_of_norm_sq_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ^ 2 ≤ 25011 / 100000) :
    exitWitnessOp x = exitCoreOp x := by
  simp [exitWitnessOp, hermiteCutoff_of_le hx]

private lemma hasFDerivAt_exitWitnessOp_zero :
    HasFDerivAt exitWitnessOp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
  have hcore : HasFDerivAt exitCoreOp
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
    rw [hasFDerivAt_iff_tendsto]
    have hle : ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖x - 0‖⁻¹ * ‖exitCoreOp x - exitCoreOp 0 -
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (x - 0)‖ ≤
          (1 / 5) * ‖x‖ := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        set r := exitCoreOp x - exitCoreOp 0 - x
        have hr0 : r 0 = -(1 / 5) * x 0 * x 1 := by
          simp [r, exitCoreOp]
          ring
        have hr1 : r 1 = (1 / 5) * x 0 ^ 2 := by
          simp [r, exitCoreOp]
          ring
        have hr_sq : ‖r‖ ^ 2 ≤ ((1 / 5) * ‖x‖ ^ 2) ^ 2 := by
          rw [norm_sq_euclid2, hr0, hr1, norm_sq_euclid2]
          nlinarith [sq_nonneg (x 1)]
        have hr_le : ‖r‖ ≤ (1 / 5) * ‖x‖ ^ 2 :=
          (sq_le_sq₀ (norm_nonneg r) (by positivity)).mp hr_sq
        calc ‖x - 0‖⁻¹ * ‖exitCoreOp x - exitCoreOp 0 -
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (x - 0)‖
            = ‖x‖⁻¹ * ‖r‖ := by simp [r]
          _ ≤ ‖x‖⁻¹ * ((1 / 5) * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hr_le (inv_nonneg.mpr hnorm_pos.le)
          _ = (1 / 5) * ‖x‖ := by
              have hne : ‖x‖ ≠ 0 := hnorm_pos.ne'
              field_simp
    have ht0 : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 5 : ℝ) * ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 2))).const_mul (1 / 5 : ℝ)
    exact squeeze_zero (fun _ ↦ by positivity) hle ht0
  refine hcore.congr_of_eventuallyEq ?_
  have hr1_pos : (0 : ℝ) < Real.sqrt (25011 / 100000) :=
    Real.sqrt_pos.mpr (by norm_num)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) hr1_pos] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hsq : ‖x‖ ^ 2 ≤ 25011 / 100000 := by
    calc ‖x‖ ^ 2 ≤ Real.sqrt (25011 / 100000) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx.le 2
      _ = 25011 / 100000 := Real.sq_sqrt (by norm_num)
  exact exitWitnessOp_eq_core_of_norm_sq_le hsq

private lemma exitBall_bounds {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5001 / 10000)) :
    ‖z‖ ^ 2 ≤ 25011 / 100000 ∧ ‖z‖ ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz_sq : ‖z‖ ^ 2 < (5001 / 10000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hz (norm_nonneg z) two_ne_zero
  exact ⟨by norm_num at hz_sq ⊢; linarith, hz_sq.trans (by norm_num)⟩

private lemma isStronglyMonotonePairOn_exitWitnessOp :
    IsStronglyMonotonePairOn (1 / 2) (ofFun exitWitnessOp)
      (ofFun (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))))
      (Metric.ball 0 (5001 / 10000)) := by
  rw [isStronglyMonotonePairOn_ofFun_iff]
  refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
  have hx_eq := exitWitnessOp_eq_core_of_norm_sq_le (exitBall_bounds hx).1
  have hy_eq := exitWitnessOp_eq_core_of_norm_sq_le (exitBall_bounds hy).1
  have hx_lt1 : x 0 ^ 2 + x 1 ^ 2 < 1 := by rw [← norm_sq_euclid2]; exact (exitBall_bounds hx).2
  rw [hx_eq, hy_eq]
  simp only [ContinuousLinearEquiv.refl_apply, norm_sq_euclid2, inner_euclid2,
    PiLp.sub_apply, exitCoreOp, vec2_apply_zero, vec2_apply_one]
  have hx1_le : x 1 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - 1)]
  set d0 : ℝ := x 0 - y 0
  set d1 : ℝ := x 1 - y 1
  have hid : ((x 0 - 499 / 1000 - 1 / 5 * x 0 * x 1 -
        (y 0 - 499 / 1000 - 1 / 5 * y 0 * y 1)) * d0 +
      (x 1 + 1 / 5 * (x 0 ^ 2 - (499 / 1000) ^ 2) -
        (y 1 + 1 / 5 * (y 0 ^ 2 - (499 / 1000) ^ 2))) * d1) -
      1 / 2 * (d0 ^ 2 + d1 ^ 2) =
      (2 / 5 - 1 / 5 * x 1) * d0 ^ 2 + 1 / 10 * (d0 + x 0 * d1) ^ 2 +
        1 / 10 * (5 - x 0 ^ 2) * d1 ^ 2 := by
    simp only [d0, d1]; ring
  have hnn1 : 0 ≤ (2 / 5 - 1 / 5 * x 1) * d0 ^ 2 := mul_nonneg (by linarith) (sq_nonneg d0)
  have hnn2 : 0 ≤ 1 / 10 * (d0 + x 0 * d1) ^ 2 := by positivity
  have hnn3 : 0 ≤ 1 / 10 * (5 - x 0 ^ 2) * d1 ^ 2 :=
    mul_nonneg (by nlinarith [sq_nonneg (x 1)]) (sq_nonneg d1)
  linarith

private lemma lipschitzOnWith_exitWitnessOp :
    LipschitzOnWith 2 exitWitnessOp (Metric.ball 0 (5001 / 10000)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm, exitWitnessOp_eq_core_of_norm_sq_le (exitBall_bounds hx).1,
    exitWitnessOp_eq_core_of_norm_sq_le (exitBall_bounds hy).1]
  have hx_lt1 : x 0 ^ 2 + x 1 ^ 2 < 1 := by rw [← norm_sq_euclid2]; exact (exitBall_bounds hx).2
  have hy_lt1 : y 0 ^ 2 + y 1 ^ 2 < 1 := by rw [← norm_sq_euclid2]; exact (exitBall_bounds hy).2
  set d0 : ℝ := x 0 - y 0
  set d1 : ℝ := x 1 - y 1
  have hsq0 : (exitCoreOp x 0 - exitCoreOp y 0) ^ 2 ≤ (37 / 25) * (d0 ^ 2 + d1 ^ 2) := by
    have heq0 : exitCoreOp x 0 - exitCoreOp y 0 = (1 - 1 / 5 * x 1) * d0 - 1 / 5 * y 0 * d1 := by
      simp only [exitCoreOp, vec2_apply_zero, d0, d1]; ring
    have hcs0 : ((1 - 1 / 5 * x 1) * d0 - 1 / 5 * y 0 * d1) ^ 2 ≤
        ((1 - 1 / 5 * x 1) ^ 2 + (1 / 5 * y 0) ^ 2) * (d0 ^ 2 + d1 ^ 2) := by
      nlinarith [sq_nonneg ((1 - 1 / 5 * x 1) * d1 + (1 / 5 * y 0) * d0)]
    have hcoef0 : (1 - 1 / 5 * x 1) ^ 2 + (1 / 5 * y 0) ^ 2 ≤ 37 / 25 := by
      have hx1_ge : -1 ≤ x 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 + 1)]
      have hx1_le : x 1 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - 1)]
      nlinarith [sq_nonneg (x 0), sq_nonneg (y 1)]
    rw [heq0]
    exact hcs0.trans (mul_le_mul_of_nonneg_right hcoef0 (by positivity))
  have hsq1 : (exitCoreOp x 1 - exitCoreOp y 1) ^ 2 ≤ (29 / 25) * (d0 ^ 2 + d1 ^ 2) := by
    have heq1 : exitCoreOp x 1 - exitCoreOp y 1 = d1 + 1 / 5 * (x 0 + y 0) * d0 := by
      simp only [exitCoreOp, vec2_apply_one, d0, d1]; ring
    have hcs1 : (d1 + 1 / 5 * (x 0 + y 0) * d0) ^ 2 ≤
        (1 + (1 / 5 * (x 0 + y 0)) ^ 2) * (d0 ^ 2 + d1 ^ 2) := by
      nlinarith [sq_nonneg (d0 - 1 / 5 * (x 0 + y 0) * d1)]
    have hcoef1 : 1 + (1 / 5 * (x 0 + y 0)) ^ 2 ≤ 29 / 25 := by
      have hsum_sq : (x 0 + y 0) ^ 2 ≤ 4 := by
        nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1), sq_nonneg (y 1)]
      nlinarith
    rw [heq1]
    exact hcs1.trans (mul_le_mul_of_nonneg_right hcoef1 (by positivity))
  have htot : ‖exitCoreOp x - exitCoreOp y‖ ^ 2 ≤ ((2 : ℝ≥0) * ‖x - y‖) ^ 2 := by
    rw [norm_sq_euclid2, mul_pow, norm_sq_euclid2]
    simp only [PiLp.sub_apply, NNReal.coe_ofNat]
    change (exitCoreOp x 0 - exitCoreOp y 0) ^ 2 + (exitCoreOp x 1 - exitCoreOp y 1) ^ 2 ≤
      2 ^ 2 * (d0 ^ 2 + d1 ^ 2)
    linarith [sq_nonneg d0, sq_nonneg d1]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp htot

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that even at the proof's step size
$h = \alpha / L_f^2$, when $\tilde{x} \ne x^*$ the quasi-Newton sequence can exit the preimage
neighborhood $W = v^{-1}(B(v(x^*), \varepsilon_1))$ in a single step and fail to converge to
$\tilde{x}$. -/
theorem quasiNewton_exit_neighborhood_counterexample :
    let dfStar := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
    let ε : ℝ := 5001 / 10000
    let ε₁ : ℝ := 1 / 2
    let α : ℝ := 1 / 2
    let Lf : ℝ≥0 := 2
    let h : ℝ := α / (Lf : ℝ) ^ 2
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xTilde xInit : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 f ∧
      fderiv ℝ f 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      IsStronglyMonotonePairOn α (ofFun f) (ofFun dfStar) (Metric.ball 0 ε) ∧
      LipschitzOnWith Lf f (Metric.ball 0 ε) ∧
      quasiNewtonNeighborhood dfStar 0 ε₁ ⊆ Metric.ball 0 ε ∧
      xTilde ≠ 0 ∧
      xTilde ∈ quasiNewtonNeighborhood dfStar 0 ε₁ ∧
      f xTilde = 0 ∧
      xInit ∈ quasiNewtonNeighborhood dfStar 0 ε₁ ∧
      ε₁ ^ 2 < 25012 / 100000 ∧
      (25012 / 100000 : ℝ) < ‖quasiNewtonSeq f dfStar h xInit 1‖ ^ 2 ∧
      quasiNewtonSeq f dfStar h xInit 1 ∉ quasiNewtonNeighborhood dfStar 0 ε₁ ∧
      f (quasiNewtonSeq f dfStar h xInit 1) = 0 ∧
      (∀ k ≥ 1, quasiNewtonSeq f dfStar h xInit k = quasiNewtonSeq f dfStar h xInit 1) ∧
      ¬ Tendsto (quasiNewtonSeq f dfStar h xInit) atTop (𝓝 xTilde) := by
  dsimp only
  set dfStar := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
  set ε : ℝ := 5001 / 10000
  set ε₁ : ℝ := 1 / 2
  set α : ℝ := 1 / 2
  set Lf : ℝ≥0 := 2
  set h : ℝ := α / (Lf : ℝ) ^ 2
  set xTilde : EuclideanSpace ℝ (Fin 2) := vec2 (499 / 1000) 0
  set xInit : EuclideanSpace ℝ (Fin 2) := vec2 (499 / 1000) (31 / 1000)
  have hW : quasiNewtonNeighborhood dfStar 0 ε₁ ⊆ Metric.ball 0 ε := by
    intro x hx
    rw [mem_quasiNewtonNeighborhood_iff] at hx
    rw [Metric.mem_ball, dist_zero_right]
    have hx' : ‖x‖ < ε₁ := by simpa [dfStar] using hx
    exact hx'.trans (by norm_num [ε₁, ε])
  have hxTilde_ne : xTilde ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [xTilde] at hcoord
  have hxTilde_sq : ‖xTilde‖ ^ 2 = 249001 / 1000000 := by
    rw [norm_sq_euclid2]
    norm_num [xTilde]
  have hxTilde_W : xTilde ∈ quasiNewtonNeighborhood dfStar 0 ε₁ := by
    rw [mem_quasiNewtonNeighborhood_iff]
    simp only [dfStar, ContinuousLinearEquiv.refl_apply, map_zero, sub_zero]
    have hlt : ‖xTilde‖ ^ 2 < ε₁ ^ 2 := by norm_num [hxTilde_sq, ε₁]
    exact (sq_lt_sq₀ (norm_nonneg xTilde) (by norm_num [ε₁])).mp hlt
  have hfxTilde : exitWitnessOp xTilde = 0 := by
    rw [exitWitnessOp_eq_core_of_norm_sq_le (by norm_num [hxTilde_sq])]
    ext i
    fin_cases i <;> norm_num [exitCoreOp, xTilde]
  have hxInit_sq : ‖xInit‖ ^ 2 = 249962 / 1000000 := by
    rw [norm_sq_euclid2]
    norm_num [xInit]
  have hxInit_W : xInit ∈ quasiNewtonNeighborhood dfStar 0 ε₁ := by
    rw [mem_quasiNewtonNeighborhood_iff]
    simp only [dfStar, ContinuousLinearEquiv.refl_apply, map_zero, sub_zero]
    have hlt : ‖xInit‖ ^ 2 < ε₁ ^ 2 := by norm_num [hxInit_sq, ε₁]
    exact (sq_lt_sq₀ (norm_nonneg xInit) (by norm_num [ε₁])).mp hlt
  set x₁ := quasiNewtonSeq exitWitnessOp dfStar h xInit 1
  have hfxInit : exitWitnessOp xInit = exitCoreOp xInit :=
    exitWitnessOp_eq_core_of_norm_sq_le (by norm_num [hxInit_sq])
  have hx₁_0 : x₁ 0 = 19975469 / 40000000 := by
    simp only [x₁, quasiNewtonSeq_succ, quasiNewtonSeq_zero, hfxInit, dfStar,
      ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, exitCoreOp, xInit, vec2_apply_zero, vec2_apply_one, h, α, Lf,
      NNReal.coe_ofNat]
    norm_num
  have hx₁_1 : x₁ 1 = 217 / 8000 := by
    simp only [x₁, quasiNewtonSeq_succ, quasiNewtonSeq_zero, hfxInit, dfStar,
      ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, exitCoreOp, xInit, vec2_apply_zero, vec2_apply_one, h, α, Lf,
      NNReal.coe_ofNat]
    norm_num
  have hx₁_sq : (25012 / 100000 : ℝ) < ‖x₁‖ ^ 2 := by
    rw [norm_sq_euclid2, hx₁_0, hx₁_1]
    norm_num
  have hx₁_not_W : x₁ ∉ quasiNewtonNeighborhood dfStar 0 ε₁ := by
    rw [mem_quasiNewtonNeighborhood_iff]
    simp only [dfStar, ContinuousLinearEquiv.refl_apply, map_zero, sub_zero, not_lt]
    have hgt : ε₁ ^ 2 < ‖x₁‖ ^ 2 := by norm_num [ε₁] at hx₁_sq ⊢; linarith
    exact (sq_le_sq₀ (by norm_num [ε₁]) (norm_nonneg x₁)).mp hgt.le
  have hfx₁ : exitWitnessOp x₁ = 0 := by
    have h0 : hermiteCutoff (‖x₁‖ ^ 2) = 0 := hermiteCutoff_of_ge hx₁_sq.le
    simp [exitWitnessOp, h0]
  have hconst : ∀ k ≥ 1, quasiNewtonSeq exitWitnessOp dfStar h xInit k = x₁ := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction m with
    | zero => rfl
    | succ m ih =>
      have h1m : 1 + (m + 1) = (1 + m) + 1 := by omega
      rw [h1m, quasiNewtonSeq_succ, ih, hfx₁, map_zero, smul_zero, sub_zero]
  have hnot_tend : ¬ Tendsto (quasiNewtonSeq exitWitnessOp dfStar h xInit) atTop (𝓝 xTilde) := by
    intro htend
    have htend_x₁ : Tendsto (quasiNewtonSeq exitWitnessOp dfStar h xInit) atTop (𝓝 x₁) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact (hconst k hk).symm
    have heq : x₁ = xTilde := tendsto_nhds_unique htend_x₁ htend
    exact hx₁_not_W (heq ▸ hxTilde_W)
  exact ⟨exitWitnessOp, xTilde, xInit, contDiff_exitWitnessOp,
    hasFDerivAt_exitWitnessOp_zero.fderiv, isStronglyMonotonePairOn_exitWitnessOp,
    lipschitzOnWith_exitWitnessOp, hW, hxTilde_ne, hxTilde_W, hfxTilde, hxInit_W,
    by norm_num [ε₁], hx₁_sq, hx₁_not_W, hfx₁, hconst, hnot_tend⟩

end Papers.arxiv_2601_12738
