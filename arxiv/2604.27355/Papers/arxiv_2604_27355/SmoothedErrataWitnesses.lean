module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendan Gould, Chih-Yuan Chiu, Antoine P.
   Leeman, Kyriakos G. Vamvoudakis, Samuel Coogan, Glen Chou, "Over-Approximating Minimizer Sets
   of Constrained Convex Programs with Parametric Uncertainty via Reachability Analysis",
   arXiv:2604.27355v1, https://arxiv.org/abs/2604.27355v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27355.ProblemAndPGD
public import Papers.arxiv_2604_27355.SLSErrorSystem
public import Papers.arxiv_2604_27355.SmoothLinearization
public import Papers.arxiv_2604_27355.SmoothReachability
public import Papers.arxiv_2604_27355.SmoothedDynamics
public import Papers.arxiv_2604_27355.SmoothedReachability

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Ball.Basic

/-!
# Smoothed PGD Errata Counterexamples and Non-Smooth Half-Line Joint Witness

Formalization under standard Lean axioms of compiled-source counterexamples for Section 5.3 of
`5_Methods.tex`, together with a genuine non-smooth half-line
joint non-vacuity witness exercising `smoothed_minimizerSet_overApproximation`.

## Main declarations (`namespace Papers.«arxiv-2604.27355»`)

* **Compiled-source discrepancy counterexamples**:
  `erratum_prop6_ball_vs_sphere_gradient_counterexample`,
  `erratum_prop6_boundary_delta_eq_counterexample`,
  `erratum_smoothed_missing_delta_func_counterexample`,
  `erratum_smoothed_tube_missing_delta_counterexample`,
  `erratum_smoothed_tube_index_zero_counterexample`,
  `erratum_smoothed_tube_stray_ap_counterexample`.
* **Non-smooth joint witness**: `nonsmooth_halfline_joint_witness`.

## Formalization notes

* In Section V-C:
  1. Item (2) of `\ref{Prop: Properties of Smoothed Functions}` integrates over
     `\mathrm{Unif}(\mathbb{B}_2^m)` rather than `\mathrm{Unif}(\partial \mathbb{B}_2^m)`,
     failing on the 1D identity map (`1/3 ≠ 1`). Moreover, items (2)–(3) fail at the boundary
     `\delta = C_\delta` when `h` is only Lipschitz on `S_h \oplus C_\delta I_m \mathbb{B}_2^m`
     without neighborhood continuity (`erratum_prop6_boundary_delta_eq_counterexample`).
  2. `\eqref{Eqn: Disturbance Bound, Stacked, with Smoothed Dynamics}` omits the sampling radius
     `\delta` from `2 \ell_{\tilde f}` (giving `5/2 > 2` on `vecBallSmooth 5 |·|`).
  3. `\eqref{Eqn: Inequality for Robust Constraint Satisfaction, with Smoothed Dynamics}` and
     `\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds, with Smoothed Dynamics}`
     propagate the missing `\delta` factor, write `(Φ)_{k,0}` instead of `(Φ)_{k,j}`, and
     `\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds, with Smoothed Dynamics}`
     prepends a stray unquantified `a_p^\top` inside the initial-error `‖·‖_\infty` term.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2604_27355

section SmoothedErrataAndNonSmoothWitness

private lemma toDual_eq_innerSL_sr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) : InnerProductSpace.toDual ℝ E x = innerSL ℝ x := by
  ext v; simp

private lemma integral_euclid1_coord_uniformBallMeasure_zero :
    Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0)
      (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
    ∫ u : EuclideanSpace ℝ (Fin 1), u.ofLp 0 ∂uniformBallMeasure 0 1 = 0 := by
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : EuclideanSpace ℝ (Fin 1)))
    zero_le_one
  have hid_int : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u)
      (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    (memLp_id_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 1).integrable le_rfl
  have hu0_int : Integrable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0)
      (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).integrable_comp hid_int
  refine ⟨hu0_int, ?_⟩
  have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).integral_comp_comm hid_int
  rw [integral_id_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) zero_le_one,
    map_zero] at hcomp
  change ∫ u : EuclideanSpace ℝ (Fin 1),
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) u ∂uniformBallMeasure 0 1 = 0
  exact hcomp

/-- **Compiled-source erratum counterexample (Prop. 6(2) ball vs. sphere expectation)**:
for `E = ℝ¹`, `h = id` (globally `1`-Lipschitz), and `δ = 1`, the exact gradient of
`vecBallSmooth 1 h` at `0` has `0`-th coordinate `1`, whereas integrating over
`uniformBallMeasure 0 1` yields `1 / 3 ≠ 1`. -/
theorem erratum_prop6_ball_vs_sphere_gradient_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let h : E → E := id
    Continuous h ∧
    (∀ x y : E, vecLInfNorm (h x - h y).ofLp ≤ 1 * vecLInfNorm (x - y).ofLp) ∧
    (gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) 0).ofLp 0 = 1 ∧
    (((Fintype.card (Fin 1) : ℝ) / 1) •
      ∫ u : E, (h (0 + (1 : ℝ) • u)).ofLp 0 • u ∂uniformBallMeasure 0 1).ofLp 0 = 1 / 3 ∧
    ((Fintype.card (Fin 1) : ℝ) / 1) •
        ∫ u : E, (h (0 + (1 : ℝ) • u)).ofLp 0 • u ∂uniformBallMeasure 0 1 ≠
      gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) 0 := by
  intro E h
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  have hlip : ∀ x y : E, vecLInfNorm (h x - h y).ofLp ≤ 1 * vecLInfNorm (x - y).ofLp :=
    fun x y ↦ by simp [h]
  obtain ⟨hu0_int, hu0_zero⟩ := integral_euclid1_coord_uniformBallMeasure_zero
  have hsmooth_eq : (fun w : E ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) =
      fun w ↦ w.ofLp 0 := by
    ext w
    rw [NonsmoothOptimization.euclideanSpace_vecBallSmooth_apply continuous_id 1 w 0,
      NonsmoothOptimization.ballSmoothedFun_def]
    have hpt : ∀ u : E, (h (w + (1 : ℝ) • u)).ofLp 0 = w.ofLp 0 + u.ofLp 0 := fun u ↦ by
      dsimp only [h]
      rw [id_eq, PiLp.add_apply, one_smul]
    have hfun : (fun u : E ↦ (h (w + (1 : ℝ) • u)).ofLp 0) = fun u ↦ w.ofLp 0 + u.ofLp 0 :=
      funext hpt
    rw [hfun, integral_add (integrable_const (w.ofLp 0)) hu0_int, hu0_zero, add_zero,
      integral_const, probReal_univ, one_smul]
  have hgrad0 :
      gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) 0 =
        EuclideanSpace.single 0 (1 : ℝ) := by
    rw [hsmooth_eq]
    have hfd : HasFDerivAt (fun w : E ↦ w.ofLp 0)
        (innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))) 0 := by
      have hp : HasFDerivAt (fun w : E ↦ w.ofLp 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) 0 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
      refine hp.congr_fderiv ?_
      ext v
      simp [PiLp.inner_apply]
    rw [← toDual_eq_innerSL_sr, ← hasGradientAt_iff_hasFDerivAt] at hfd
    exact hfd.gradient
  have hgrad_coord : (gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0)
      0).ofLp 0 = 1 := by
    rw [hgrad0]
    simp [EuclideanSpace.single]
  have hφ_cont : Continuous (fun u : E ↦ u.ofLp 0 • u) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.smul continuous_id
  have hφ_int : Integrable (fun u : E ↦ u.ofLp 0 • u) (uniformBallMeasure (0 : E) 1) := by
    refine Integrable.of_bound hφ_cont.aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu
    have hu1 : ‖u‖ ≤ 1 := by simpa using hu
    have h01 : |u.ofLp 0| ≤ 1 := (vecLInfNorm_le_euclidNorm u).trans hu1 |>
      (abs_apply_le_vecLInfNorm u.ofLp 0).trans
    rw [norm_smul, Real.norm_eq_abs]
    calc |u.ofLp 0| * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right h01 (norm_nonneg u)
      _ ≤ 1 := by linarith
  have hball_coord :
      (((Fintype.card (Fin 1) : ℝ) / 1) •
        ∫ u : E, (h (0 + (1 : ℝ) • u)).ofLp 0 • u ∂uniformBallMeasure 0 1).ofLp 0 = 1 / 3 := by
    have hpre : (fun u : E ↦ (h (0 + (1 : ℝ) • u)).ofLp 0 • u) = fun u : E ↦ u.ofLp 0 • u := by
      ext u i; simp [h]
    rw [hpre, Fintype.card_fin, Nat.cast_one, div_one, one_smul]
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).integral_comp_comm hφ_int
    change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)
        (∫ u : E, u.ofLp 0 • u ∂uniformBallMeasure 0 1) = 1 / 3
    rw [← hcomm]
    have hsq_eq : (fun u : E ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) (u.ofLp 0 • u)) =
        fun u : E ↦ ‖u - 0‖ ^ 2 := by
      ext u
      rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp [sq]
    rw [hsq_eq, integral_norm_sub_sq_uniformBallMeasure (0 : E) zero_le_one,
      finrank_euclideanSpace_fin]
    norm_num
  have hne : ((Fintype.card (Fin 1) : ℝ) / 1) •
      ∫ u : E, (h (0 + (1 : ℝ) • u)).ofLp 0 • u ∂uniformBallMeasure 0 1 ≠
      gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) 0 := by
    intro heq
    have h0 := congrArg (fun x : E ↦ x.ofLp 0) heq
    rw [hball_coord, hgrad_coord] at h0
    norm_num at h0
  exact ⟨continuous_id, hlip, hgrad_coord, hball_coord, hne⟩

/-- **Compiled-source erratum counterexample (Prop. 6(2)-(3) boundary `\delta = C_\delta`)**:
with `S_h = [0, 1]`, `C_\delta = \delta = 1`, and `h(x) = x` on `[-1, 2]` jumped by `100` for
`x > 2`, `h` is `1`-Lipschitz on `thickenedBallSet S_h 1` (no continuity outside), yet
`vecBallSmooth 1 h` is non-differentiable at `z₁ = 1 ∈ S_h`, violating both Prop. 6(2)
(`gradient = 0 ≠ e₀`) and Prop. 6(3) (`1 > 1/2` between `z₀ = 1/2` and `z₁ = 1`). -/
theorem erratum_prop6_boundary_delta_eq_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let S_h : Set E := {z | z.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
    let h : E → E := fun x ↦ if x.ofLp 0 ≤ 2 then x else x + WithLp.toLp 2 ![100]
    let z₀ : E := WithLp.toLp 2 ![1 / 2]
    let z₁ : E := WithLp.toLp 2 ![1]
    z₀ ∈ S_h ∧ z₁ ∈ S_h ∧
    (∀ x ∈ thickenedBallSet S_h 1, ∀ y ∈ thickenedBallSet S_h 1,
      vecLInfNorm (h x - h y).ofLp ≤ 1 * vecLInfNorm (x - y).ofLp) ∧
    ¬ DifferentiableAt ℝ (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) z₁ ∧
    gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) z₁ ≠
      ((Fintype.card (Fin 1) : ℝ) / 1) •
        ∫ u : sphere (0 : E) 1, (h (z₁ + (1 : ℝ) • (u : E))).ofLp 0 • (u : E)
          ∂uniformSphereMeasure E ∧
    ((Fintype.card (Fin 1) : ℝ) ^ ((3 : ℝ) / 2) / 1 * 1) * vecLInfNorm (z₀ - z₁).ofLp <
      vecL1Norm (gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) z₀ -
        gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) z₁).ofLp := by
  intro E S_h h z₀ z₁
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  have hz₀_mem : z₀ ∈ S_h := by norm_num [S_h, z₀]
  have hz₁_mem : z₁ ∈ S_h := by norm_num [S_h, z₁]
  have hthick_le_two : ∀ x ∈ thickenedBallSet S_h 1, x.ofLp 0 ≤ 2 := by
    rintro x ⟨z, hz, hx⟩
    have hxz : |x.ofLp 0 - z.ofLp 0| ≤ 1 :=
      (abs_apply_le_vecLInfNorm (x - z).ofLp 0).trans
        ((vecLInfNorm_le_euclidNorm (x - z)).trans
          (by simpa [mem_closedBall, dist_eq_norm] using hx))
    linarith [(abs_le.1 hxz).2, hz.2]
  have h_eq_id_thick : ∀ x ∈ thickenedBallSet S_h 1, h x = x := fun x hx ↦ by
    dsimp only [h]; simp only [hthick_le_two x hx, ↓reduceIte]
  have hlip : ∀ x ∈ thickenedBallSet S_h 1, ∀ y ∈ thickenedBallSet S_h 1,
      vecLInfNorm (h x - h y).ofLp ≤ 1 * vecLInfNorm (x - y).ofLp := by
    intro x hx y hy
    rw [h_eq_id_thick x hx, h_eq_id_thick y hy, one_mul]
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have hsmooth_id : ∀ w : E, (NonsmoothOptimization.vecBallSmooth 1 (id : E → E) w).ofLp 0 =
      w.ofLp 0 := by
    intro w
    obtain ⟨hu0_int, hu0_zero⟩ := integral_euclid1_coord_uniformBallMeasure_zero
    rw [NonsmoothOptimization.euclideanSpace_vecBallSmooth_apply continuous_id 1 w 0,
      NonsmoothOptimization.ballSmoothedFun_def]
    have hfun : (fun u : E ↦ ((id : E → E) (w + (1 : ℝ) • u)).ofLp 0) =
        fun u : E ↦ w.ofLp 0 + u.ofLp 0 :=
      funext fun u ↦ by dsimp only [id]; rw [one_smul]; rfl
    rw [hfun, integral_add (integrable_const (w.ofLp 0)) hu0_int, hu0_zero, add_zero,
      integral_const, probReal_univ, one_smul]
  have hgrad_id : ∀ w : E,
      gradient (fun y ↦ (NonsmoothOptimization.vecBallSmooth 1 (id : E → E) y).ofLp 0) w = e₀ := by
    intro w
    have heq : (fun y : E ↦ (NonsmoothOptimization.vecBallSmooth 1 (id : E → E) y).ofLp 0) =
        fun y ↦ y.ofLp 0 := funext hsmooth_id
    rw [heq]
    have hfd : HasFDerivAt (fun y : E ↦ y.ofLp 0) (innerSL ℝ e₀) w := by
      have hp : HasFDerivAt (fun y : E ↦ y.ofLp 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
      refine hp.congr_fderiv ?_
      ext v
      simp [e₀, PiLp.inner_apply]
    rw [← toDual_eq_innerSL_sr, ← hasGradientAt_iff_hasFDerivAt] at hfd
    exact hfd.gradient
  have hball_eq_id : ∀ {w : E}, w.ofLp 0 ≤ 1 →
      NonsmoothOptimization.vecBallSmooth 1 h w = NonsmoothOptimization.vecBallSmooth 1 id w := by
    intro w hw
    rw [NonsmoothOptimization.vecBallSmooth_def, NonsmoothOptimization.vecBallSmooth_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu
    have hu1 : |u.ofLp 0| ≤ 1 :=
      (abs_apply_le_vecLInfNorm u.ofLp 0).trans
        ((vecLInfNorm_le_euclidNorm u).trans (by simpa using hu))
    have hle : (w + (1 : ℝ) • u).ofLp 0 ≤ 2 := by
      rw [PiLp.add_apply, one_smul]
      linarith [(abs_le.1 hu1).2]
    dsimp only [h]
    simp only [hle, ↓reduceIte, id_eq]
  have hgrad_z₀ :
      gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) z₀ = e₀ := by
    have hev : (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) =ᶠ[𝓝 z₀]
        fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 (id : E → E) w).ofLp 0 := by
      refine Filter.Eventually.mono (Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 2))
        fun w hw ↦ ?_
      have hdist : |w.ofLp 0 - z₀.ofLp 0| < 1 / 2 :=
        (abs_apply_le_vecLInfNorm (w - z₀).ofLp 0).trans_lt
          ((vecLInfNorm_le_euclidNorm (w - z₀)).trans_lt
            (by simpa [mem_ball, dist_eq_norm] using hw))
      have hw1 : w.ofLp 0 ≤ 1 := by
        have hz0 : z₀.ofLp 0 = 1 / 2 := rfl
        linarith [(abs_lt.1 hdist).2]
      dsimp only
      rw [hball_eq_id hw1]
    rw [hev.gradient_eq, hgrad_id z₀]
  have hf_z₁ : (NonsmoothOptimization.vecBallSmooth 1 h z₁).ofLp 0 = 1 := by
    rw [hball_eq_id (by norm_num [z₁]), hsmooth_id]; rfl
  have hf_left : ∀ {t : ℝ}, 0 ≤ t →
      (NonsmoothOptimization.vecBallSmooth 1 h (z₁ - t • e₀)).ofLp 0 = 1 - t := by
    intro t ht
    have hw1 : (z₁ - t • e₀).ofLp 0 ≤ 1 := by
      have hz1 : z₁.ofLp 0 = 1 := rfl
      have he0 : e₀.ofLp 0 = 1 := by simp [e₀]
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hz1, he0, mul_one]
      linarith
    rw [hball_eq_id hw1, hsmooth_id, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    simp [z₁, e₀]
  let e1 : E ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x ↦ x.ofLp 0
      invFun := fun r ↦ WithLp.toLp 2 ![r]
      left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun x ↦ by
        have hsq : ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
        exact ((sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq).symm }
  have hf_right : ∀ {t : ℝ}, 0 < t → t < 1 →
      (NonsmoothOptimization.vecBallSmooth 1 h (z₁ + t • e₀)).ofLp 0 = 1 + 51 * t := by
    intro t ht0 ht1
    let w := z₁ + t • e₀
    let jump : E → E := fun y ↦ if y.ofLp 0 ≤ 2 then 0 else WithLp.toLp 2 ![100]
    have hsplit_fn : (fun u : E ↦ h (w + (1 : ℝ) • u)) =
        fun u : E ↦ (w + u) + jump (w + u) := by
      ext u i
      rw [one_smul]
      dsimp only [h, jump]
      split_ifs <;> simp
    have hid_int : Integrable (fun u : E ↦ w + u) (uniformBallMeasure (0 : E) 1) :=
      (integrable_const w).add ((memLp_id_uniformBallMeasure (0 : E) 1 1).integrable le_rfl)
    have hjump_meas : AEStronglyMeasurable (fun u : E ↦ jump (w + u))
        (uniformBallMeasure (0 : E) 1) := by
      have hm : Measurable (fun u : E ↦ jump (w + u)) :=
        Measurable.ite (measurableSet_le
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.comp
            (continuous_const.add continuous_id)).measurable measurable_const)
          measurable_const measurable_const
      exact hm.aestronglyMeasurable
    have hjump_int : Integrable (fun u : E ↦ jump (w + u)) (uniformBallMeasure (0 : E) 1) := by
      refine Integrable.of_bound hjump_meas 100 (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [jump]
      split_ifs
      · norm_num
      · have hsq : ‖(WithLp.toLp 2 ![100] : E)‖ ^ 2 = (100 : ℝ) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; norm_num
        exact ((sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 hsq).le
    have hvb_split : NonsmoothOptimization.vecBallSmooth 1 h w =
        NonsmoothOptimization.vecBallSmooth 1 id w +
          ∫ u : E, jump (w + u) ∂uniformBallMeasure (0 : E) 1 := by
      rw [NonsmoothOptimization.vecBallSmooth_def, NonsmoothOptimization.vecBallSmooth_def,
        hsplit_fn, integral_add hid_int hjump_int]
      congr 1
      simp [id]
    have hw0 : w.ofLp 0 = 1 + t := by
      change (z₁ + t • e₀).ofLp 0 = 1 + t
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        show z₁.ofLp 0 = 1 from rfl, show e₀.ofLp 0 = 1 from by simp [e₀], mul_one]
    have hjump0 : (∫ u : E, jump (w + u) ∂uniformBallMeasure (0 : E) 1).ofLp 0 = 50 * t := by
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).integral_comp_comm hjump_int
      change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)
          (∫ u : E, jump (w + u) ∂uniformBallMeasure (0 : E) 1) = 50 * t
      rw [← hcomm]
      have h_ind : (fun u : E ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) (jump (w + u))) =
          fun u : E ↦ (Set.Ioi (1 - t)).indicator (fun _ ↦ (100 : ℝ)) (e1 u) := by
        ext u
        have hiff : ¬ (w + u).ofLp 0 ≤ 2 ↔ e1 u ∈ Set.Ioi (1 - t) := by
          rw [Set.mem_Ioi, PiLp.add_apply, hw0, not_le]
          change 2 < 1 + t + e1 u ↔ 1 - t < e1 u
          constructor <;> intro hlt <;> linarith
        dsimp only [jump]
        split_ifs with hle
        · rw [Set.indicator_of_notMem (fun hmem ↦ (hiff.2 hmem) hle)]
          rfl
        · rw [Set.indicator_of_mem (hiff.1 hle)]
          rfl
      rw [h_ind, ← integral_map e1.continuous.measurable.aemeasurable
        ((measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable)]
      rw [e1.map_uniformBallMeasure 0 1, map_zero,
        MeasureTheory.integral_indicator_const (100 : ℝ) measurableSet_Ioi]
      have hmeas : (uniformBallMeasure (0 : ℝ) 1 (Set.Ioi (1 - t))).toReal = t / 2 := by
        rw [uniformBallMeasure_apply one_ne_zero, Real.ball_zero_eq_Ioo,
          show Set.Ioo (-1 : ℝ) 1 ∩ Set.Ioi (1 - t) = Set.Ioo (1 - t) 1 by
            ext r; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]; constructor
            · rintro ⟨⟨_, hr2⟩, hr1⟩; exact ⟨hr1, hr2⟩
            · rintro ⟨hr1, hr2⟩; exact ⟨⟨by linarith, hr2⟩, hr1⟩,
          Real.volume_Ioo, Real.volume_Ioo]
        rw [show (1 : ℝ) - (1 - t) = t by ring, show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num,
          ENNReal.toReal_div, ENNReal.toReal_ofReal ht0.le, ENNReal.toReal_ofReal (by norm_num)]
      rw [measureReal_def, hmeas, smul_eq_mul]
      ring
    rw [hvb_split, PiLp.add_apply, hsmooth_id, hjump0, hw0]
    ring
  have hnot_diff :
      ¬ DifferentiableAt ℝ (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) z₁ := by
    intro hdiff
    let g : ℝ → ℝ := fun s ↦ (NonsmoothOptimization.vecBallSmooth 1 h (z₁ + s • e₀)).ofLp 0
    have hline : HasDerivAt (fun s : ℝ ↦ z₁ + s • e₀) e₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add z₁
    have hfd_z₁ : HasFDerivAt
        (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0)
        (fderiv ℝ (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) z₁)
        (z₁ + (0 : ℝ) • e₀) := by
      simpa using hdiff.hasFDerivAt
    have hg_deriv : HasDerivAt g (fderiv ℝ
        (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) z₁ e₀) 0 := by
      change HasDerivAt
        ((fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) ∘ (fun s : ℝ ↦ z₁ + s • e₀))
        _ 0
      exact hfd_z₁.comp_hasDerivAt 0 hline
    have htend : Filter.Tendsto (slope g 0) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) z₁ e₀)) :=
      hasDerivAt_iff_tendsto_slope.1 hg_deriv
    have hseq : Filter.Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
      · exact Filter.Eventually.of_forall fun k ↦ ne_of_gt (by positivity)
    have hneg_seq : Filter.Tendsto (fun k : ℕ ↦ -((k + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)) :
          Filter.Tendsto (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)⁻¹) Filter.atTop (𝓝 0))).neg
      · exact Filter.Eventually.of_forall fun k ↦ ne_of_lt (neg_lt_zero.mpr (by positivity))
    have h51 : Filter.Tendsto (fun k : ℕ ↦ slope g 0 ((k + 2 : ℕ) : ℝ)⁻¹) Filter.atTop
        (𝓝 (51 : ℝ)) := by
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
      let t : ℝ := ((k + 2 : ℕ) : ℝ)⁻¹
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := inv_lt_one_of_one_lt₀ (by norm_cast; omega)
      have hgt : g t = 1 + 51 * t := hf_right ht0 ht1
      have hg0 : g 0 = 1 := by simp [g, hf_z₁]
      dsimp only
      rw [slope_def_field, hgt, hg0]
      dsimp only [t]
      field_simp
      ring
    have h1 : Filter.Tendsto (fun k : ℕ ↦ slope g 0 (-((k + 2 : ℕ) : ℝ)⁻¹)) Filter.atTop
        (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
      let t : ℝ := ((k + 2 : ℕ) : ℝ)⁻¹
      have ht0 : 0 < t := by positivity
      have hgt : g (-t) = 1 - t := by
        simpa [g, sub_eq_add_neg, neg_smul] using hf_left ht0.le
      have hg0 : g 0 = 1 := by simp [g, hf_z₁]
      dsimp only
      rw [slope_def_field, hgt, hg0]
      dsimp only [t]
      field_simp
      ring
    have heq51 : fderiv ℝ (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) z₁ e₀ = 51 :=
      tendsto_nhds_unique (htend.comp hseq) h51
    have heq1 : fderiv ℝ (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) z₁ e₀ = 1 :=
      tendsto_nhds_unique (htend.comp hneg_seq) h1
    linarith
  have hgrad_z₁ :
      gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth 1 h w).ofLp 0) z₁ = 0 :=
    gradient_eq_zero_of_not_differentiableAt hnot_diff
  have hsphere_eq :
      ((Fintype.card (Fin 1) : ℝ) / 1) •
          ∫ u : sphere (0 : E) 1, (h (z₁ + (1 : ℝ) • (u : E))).ofLp 0 • (u : E)
            ∂uniformSphereMeasure E = e₀ := by
    have hcongr : (fun u : sphere (0 : E) 1 ↦
          (h (z₁ + (1 : ℝ) • (u : E))).ofLp 0 • (u : E)) =
        fun u : sphere (0 : E) 1 ↦
          ((id : E → E) (z₁ + (1 : ℝ) • (u : E))).ofLp 0 • (u : E) := by
      ext u i
      have hu1 : |(u : E).ofLp 0| ≤ 1 :=
        (abs_apply_le_vecLInfNorm (u : E).ofLp 0).trans
          ((vecLInfNorm_le_euclidNorm (u : E)).trans (norm_eq_of_mem_sphere u).le)
      have hle : (z₁ + (1 : ℝ) • (u : E)).ofLp 0 ≤ 2 := by
        rw [PiLp.add_apply, one_smul]
        have hz1 : z₁.ofLp 0 = 1 := rfl
        linarith [(abs_le.1 hu1).2]
      dsimp only [h]
      simp only [hle, ↓reduceIte, id_eq]
    rw [hcongr]
    have hprop_id := prop6_gradient_coord_eq_sphere (S_h := Set.univ) (C_δ := 2) (δ := 1) (ℓ := 1)
      zero_lt_one (by norm_num) (h := id) (fun x _ y _ ↦ by simp) 0 (mem_univ z₁)
    rw [← hprop_id, hgrad_id z₁]
  refine ⟨hz₀_mem, hz₁_mem, hlip, hnot_diff, ?_, ?_⟩
  · rw [hgrad_z₁, hsphere_eq]
    intro heq
    have h0 := congrArg (fun v : E ↦ v.ofLp 0) heq
    simp [e₀] at h0
  · rw [hgrad_z₀, hgrad_z₁, sub_zero]
    have hl1 : vecL1Norm e₀.ofLp = 1 := by
      rw [vecL1Norm_def, Fin.sum_univ_one]
      simp [e₀]
    have hdist : vecLInfNorm (z₀ - z₁).ofLp = 1 / 2 := by
      have hsub : (z₀ - z₁).ofLp 0 = -(1 / 2 : ℝ) := by
        change z₀.ofLp 0 - z₁.ofLp 0 = -(1 / 2 : ℝ)
        norm_num [z₀, z₁]
      rw [vecLInfNorm_def]
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i; fin_cases i
        change |(z₀ - z₁).ofLp 0| ≤ 1 / 2
        rw [hsub]
        norm_num
      · have h0 := abs_apply_le_vecLInfNorm (z₀ - z₁).ofLp 0
        rw [vecLInfNorm_def, hsub] at h0
        norm_num at h0 ⊢
        exact h0
    rw [hl1, hdist]
    norm_num

/-- **Compiled-source erratum counterexample (missing `δ` in `\eqref{Eqn: Disturbance Bound,
Stacked, with Smoothed Dynamics}`)**: on `E = ℝ¹` with `1`-Lipschitz `h(x) = |x₀|` and radius
`δ = 5`, `vecBallSmooth 5 h 0 - h 0 = 5 / 2` while `vecBallSmooth 5 h 6 - h 6 = 0`, giving two-point
smoothing discrepancy `5 / 2 > 2 = 2 * ℓ`. -/
theorem erratum_smoothed_missing_delta_func_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let h : E → E := fun x ↦ WithLp.toLp 2 (fun _ ↦ |x.ofLp 0|)
    let x6 : E := WithLp.toLp 2 (fun _ ↦ (6 : ℝ))
    Continuous h ∧
    (∀ x y : E, vecLInfNorm (h x - h y).ofLp ≤ 1 * vecLInfNorm (x - y).ofLp) ∧
    (NonsmoothOptimization.vecBallSmooth 5 h 0).ofLp 0 - (h 0).ofLp 0 = 5 / 2 ∧
    (NonsmoothOptimization.vecBallSmooth 5 h x6).ofLp 0 - (h x6).ofLp 0 = 0 ∧
    2 * (1 : ℝ) <
      |((h 0).ofLp 0 - (NonsmoothOptimization.vecBallSmooth 5 h 0).ofLp 0) +
        ((NonsmoothOptimization.vecBallSmooth 5 h x6).ofLp 0 - (h x6).ofLp 0)| := by
  intro E h x6
  have := isProbabilityMeasure_uniformBallMeasure (c := (0 : E)) zero_le_one
  have hh_cont : Continuous h := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.abs)
  have hh_lip : ∀ x y : E, vecLInfNorm (h x - h y).ofLp ≤ 1 * vecLInfNorm (x - y).ofLp := by
    intro x y
    rw [one_mul, vecLInfNorm_le_iff (vecLInfNorm_nonneg _)]
    intro i
    fin_cases i
    exact (abs_abs_sub_abs_le _ _).trans (abs_apply_le_vecLInfNorm (x - y).ofLp 0)
  have h0_eq : (NonsmoothOptimization.vecBallSmooth 5 h 0).ofLp 0 - (h 0).ofLp 0 = 5 / 2 := by
    rw [NonsmoothOptimization.euclideanSpace_vecBallSmooth_apply hh_cont 5 0 0,
      NonsmoothOptimization.ballSmoothedFun_def]
    have hsub : (h 0).ofLp 0 = 0 := by simp [h]
    rw [hsub, sub_zero]
    have hpt : (fun u : E ↦ (h (0 + (5 : ℝ) • u)).ofLp 0) =
        fun u : E ↦ 5 * (‖u - 0‖ / 1) := by
      ext u
      have hnu : ‖u‖ = |u.ofLp 0| := by
        have hsq : ‖u‖ ^ 2 = |u.ofLp 0| ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
        exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq
      dsimp only [h]
      rw [zero_add, PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), sub_zero, div_one, hnu]
    rw [hpt, integral_const_mul]
    have hint_map : ∫ u : E, ‖u - 0‖ / 1 ∂uniformBallMeasure (0 : E) 1 =
        ∫ t : ℝ, t ∂((uniformBallMeasure (0 : E) 1).map (fun u ↦ ‖u - 0‖ / 1)) :=
      (integral_map (by fun_prop) aestronglyMeasurable_id).symm
    rw [hint_map, map_norm_sub_div_uniformBallMeasure (0 : E) zero_lt_one,
      finrank_euclideanSpace_fin, Nat.cast_one,
      integral_id_betaMeasure zero_lt_one zero_lt_one]
    norm_num
  have h6_eq : (NonsmoothOptimization.vecBallSmooth 5 h x6).ofLp 0 - (h x6).ofLp 0 = 0 := by
    rw [NonsmoothOptimization.euclideanSpace_vecBallSmooth_apply hh_cont 5 x6 0,
      NonsmoothOptimization.ballSmoothedFun_def]
    have hx6 : (h x6).ofLp 0 = 6 := by simp [h, x6]
    rw [hx6]
    obtain ⟨hu0_int, hu0_zero⟩ := integral_euclid1_coord_uniformBallMeasure_zero
    have hae : (fun u : E ↦ (h (x6 + (5 : ℝ) • u)).ofLp 0) =ᵐ[uniformBallMeasure 0 1]
        fun u : E ↦ 6 + 5 * u.ofLp 0 := by
      filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu
      have hu1 : ‖u‖ ≤ 1 := by simpa using hu
      have h01 : |u.ofLp 0| ≤ 1 :=
        (abs_apply_le_vecLInfNorm u.ofLp 0).trans (vecLInfNorm_le_euclidNorm u |>.trans hu1)
      have hpos : 0 ≤ 6 + 5 * u.ofLp 0 := by linarith [(abs_le.1 h01).1]
      change |x6.ofLp 0 + 5 * u.ofLp 0| = 6 + 5 * u.ofLp 0
      rw [show x6.ofLp 0 = 6 from rfl, abs_of_nonneg hpos]
    rw [integral_congr_ae hae, integral_add (integrable_const (6 : ℝ)) (hu0_int.const_mul 5),
      integral_const, probReal_univ, one_smul, integral_const_mul, hu0_zero]
    norm_num
  refine ⟨hh_cont, hh_lip, h0_eq, h6_eq, ?_⟩
  rw [show (h 0).ofLp 0 - (NonsmoothOptimization.vecBallSmooth 5 h 0).ofLp 0 = -(5 / 2) by
    linarith [h0_eq], h6_eq]
  norm_num

/-- **Compiled-source erratum counterexample (missing `δ` in smoothed Eqs. (49)–(50))**:
with `δ = 5`, `ℓ = 1`, `μ̃ = 0`, `diam(Θ) = 0`, admissible `Φ`, and valid smoothed disturbance
`d̃₀ = 2 ℓ δ = 10`, the un-scaled formula (omitting `δ`, including printed `a_p^\top` in
`\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds, with Smoothed Dynamics}`) gives
`τ₁ = 2`, whereas `‖(Δζ₁, Δα₁)‖_∞ = 10 > 2 = τ₁`. -/
theorem erratum_smoothed_tube_missing_delta_counterexample :
    ∃ (Φ : SystemResponse 2 (StateIdx 1 1) Unit (Fin 1) ℝ) (τ : Fin 2 → ℝ)
      (dTilde₀ Δζ₁ : StateIdx 1 1 → ℝ) (Δα₁ : ℝ),
      Φ.IsSLSSystemResponse (downshiftZ 2 (StateIdx 1 1) ℝ) 0 0 (stackedOutputMatrix 1 1 1) ∧
      (∀ i, |dTilde₀ i| ≤ 2 * (1 : ℝ) * 5) ∧
      (∀ p : Fin 2, vecL1Norm (constraintBlockRow Φ p 0 0) * 0 ≤ τ 0) ∧
      (∀ p : Fin 2, vecL1Norm (constraintBlockRow Φ p 1 0) * 0 +
        matLInfOpNorm (stateControlBlockAt Φ 1 1 *
          Matrix.diagonal (fun _ : StateIdx 1 1 ↦ 2 * (1 : ℝ))) ≤ τ 1) ∧
      Sum.elim Δζ₁ (fun _ : Unit ↦ Δα₁) =
        stateControlBlockAt Φ 1 0 *ᵥ (0 : StateIdx 1 1 → ℝ) +
          stateControlBlockAt Φ 1 1 *ᵥ dTilde₀ ∧
      τ 1 < vecLInfNorm (Sum.elim Δζ₁ (fun _ : Unit ↦ Δα₁)) := by
  let Z := downshiftZ 2 (StateIdx 1 1) ℝ
  let C := stackedOutputMatrix 1 1 1
  let K : Matrix (Fin 2 × Unit) (Fin 2 × Fin 1) ℝ := 0
  let Φ := sysRespFromGain Z 0 0 C K
  have hZ := isStrictBlockLowerTriangular_downshiftZ 2 (StateIdx 1 1) ℝ
  have hC := isBlockLowerTriangular_stackedC 1 (outputMatrix 1 1)
  have hslp := slp_forward hZ isBlockLowerTriangular_zero isBlockLowerTriangular_zero hC
    (isBlockLowerTriangular_zero : K.IsBlockLowerTriangular)
  have hdenom : sysRespClosedLoopDenom Z 0 0 C K = 1 := by
    rw [sysRespClosedLoopDenom_def]
    simp [Z, K]
  have hΦ11 : stateControlBlockAt Φ 1 1 =
      Matrix.fromRows (1 : Matrix (StateIdx 1 1) (StateIdx 1 1) ℝ) 0 := by
    ext (i | u) l
    · rw [stateControlBlockAt_apply_inl, sysRespFromGain_zd, hdenom, inv_one]
      simp only [Matrix.fromRows_apply_inl, Matrix.one_apply, Prod.mk.injEq, true_and]
    · rw [stateControlBlockAt_apply_inr, sysRespFromGain_ad]
      simp [K]
  let dTilde₀ : StateIdx 1 1 → ℝ := fun _ ↦ 10
  have hnorm_op : matLInfOpNorm (stateControlBlockAt Φ 1 1 *
      Matrix.diagonal (fun _ : StateIdx 1 1 ↦ (2 : ℝ))) = 2 := by
    rw [matLInfOpNorm_def, hΦ11]
    have hmul : Matrix.fromRows (1 : Matrix (StateIdx 1 1) (StateIdx 1 1) ℝ)
          (0 : Matrix Unit (StateIdx 1 1) ℝ) *
        Matrix.diagonal (fun _ : StateIdx 1 1 ↦ (2 : ℝ)) =
        Matrix.fromRows (Matrix.diagonal (fun _ : StateIdx 1 1 ↦ (2 : ℝ)))
          (0 : Matrix Unit (StateIdx 1 1) ℝ) := by
      ext (i | u) l
      · simp [Matrix.mul_apply, Matrix.one_apply]
      · simp [Matrix.mul_apply]
    rw [hmul]
    have hrow : ∀ r : StateIdx 1 1 ⊕ Unit,
        (∑ l : StateIdx 1 1,
          ‖Matrix.fromRows (Matrix.diagonal (fun _ : StateIdx 1 1 ↦ (2 : ℝ)))
            (0 : Matrix Unit (StateIdx 1 1) ℝ) r l‖₊) =
          match r with | Sum.inl _ => (2 : ℝ≥0) | Sum.inr _ => 0 := fun r ↦ by
      rcases r with i | u
      · simp only [Matrix.fromRows_apply_inl, Matrix.diagonal_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · simp
    have hsup : (Finset.univ.sup fun r : StateIdx 1 1 ⊕ Unit ↦
        ∑ l : StateIdx 1 1, ‖Matrix.fromRows
          (Matrix.diagonal (fun _ : StateIdx 1 1 ↦ (2 : ℝ)))
          (0 : Matrix Unit (StateIdx 1 1) ℝ) r l‖₊) = (2 : ℝ≥0) := by
      refine le_antisymm (Finset.sup_le fun r _ ↦ ?_) ?_
      · rw [hrow r]; cases r <;> simp
      · have hle := Finset.le_sup (f := fun r : StateIdx 1 1 ⊕ Unit ↦
            ∑ l : StateIdx 1 1, ‖Matrix.fromRows
              (Matrix.diagonal (fun _ : StateIdx 1 1 ↦ (2 : ℝ)))
              (0 : Matrix Unit (StateIdx 1 1) ℝ) r l‖₊)
          (Finset.mem_univ (Sum.inl (Sum.inl 0)))
        rw [hrow (Sum.inl (Sum.inl 0))] at hle
        exact hle
    rw [hsup]
    norm_num
  refine ⟨Φ, fun k ↦ if k = 0 then 0 else 2, dTilde₀, dTilde₀, 0, hslp.1,
    fun _ ↦ by norm_num [dTilde₀], ?_, ?_, ?_, ?_⟩
  · intro _; simp
  · intro _
    dsimp only
    rw [ite_eq_right (by decide), mul_zero, zero_add]
    simpa [mul_one] using hnorm_op.le
  · rw [hΦ11]
    ext (i | u)
    · simp [dTilde₀]
    · simp
  · rw [vecLInfNorm_sum_elim]
    have h1 : vecLInfNorm dTilde₀ = 10 := by
      refine le_antisymm ?_ ?_
      · rw [vecLInfNorm_le_iff (by norm_num)]; intro i; norm_num [dTilde₀]
      · simpa [dTilde₀] using abs_apply_le_vecLInfNorm dTilde₀ (Sum.inl 0)
    have h0' : vecLInfNorm (fun _ : Unit ↦ (0 : ℝ)) = 0 := norm_zero
    rw [h1, h0']
    norm_num

/-- **Compiled-source erratum counterexample (`(k, 0)` block index in smoothed Eqs. (49)–(50))**:
using `(Φ)_{1,0}` instead of `(Φ)_{1,1}` as printed (including printed `a_p^\top` in
`\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds, with Smoothed Dynamics}`) yields
`τ₁ = 0` when `Φ_{1,0} = 0`, whereas `‖(Δζ₁, Δα₁)‖_∞ = 2 > 0 = τ₁` for `d̃₀ = 2 ℓ δ = 2`. -/
theorem erratum_smoothed_tube_index_zero_counterexample :
    ∃ (Φ : SystemResponse 2 (StateIdx 1 1) Unit (Fin 1) ℝ) (τ : Fin 2 → ℝ)
      (μTilde dTilde₀ Δζ₁ : StateIdx 1 1 → ℝ) (Δα₁ : ℝ),
      Φ.IsSLSSystemResponse (downshiftZ 2 (StateIdx 1 1) ℝ) 0 0 (stackedOutputMatrix 1 1 1) ∧
      (∀ i, |dTilde₀ i| ≤ 2 * (1 : ℝ) * 1 + μTilde i * (τ 0) ^ 2) ∧
      (∀ p : Fin 2, vecL1Norm (constraintBlockRow Φ p 0 0) * 0 ≤ τ 0) ∧
      (∀ p : Fin 2, vecL1Norm (constraintBlockRow Φ p 1 0) * 0 +
        matLInfOpNorm (stateControlBlockAt Φ 1 0 *
          Matrix.diagonal (fun l ↦ 2 * (1 : ℝ) * 1 + (τ 0) ^ 2 * μTilde l)) ≤ τ 1) ∧
      Sum.elim Δζ₁ (fun _ : Unit ↦ Δα₁) =
        stateControlBlockAt Φ 1 0 *ᵥ (0 : StateIdx 1 1 → ℝ) +
          stateControlBlockAt Φ 1 1 *ᵥ dTilde₀ ∧
      τ 1 < vecLInfNorm (Sum.elim Δζ₁ (fun _ : Unit ↦ Δα₁)) := by
  let Z := downshiftZ 2 (StateIdx 1 1) ℝ
  let C := stackedOutputMatrix 1 1 1
  let K : Matrix (Fin 2 × Unit) (Fin 2 × Fin 1) ℝ := 0
  let Φ := sysRespFromGain Z 0 0 C K
  have hZ := isStrictBlockLowerTriangular_downshiftZ 2 (StateIdx 1 1) ℝ
  have hC := isBlockLowerTriangular_stackedC 1 (outputMatrix 1 1)
  have hslp := slp_forward hZ isBlockLowerTriangular_zero isBlockLowerTriangular_zero hC
    (isBlockLowerTriangular_zero : K.IsBlockLowerTriangular)
  have hdenom : sysRespClosedLoopDenom Z 0 0 C K = 1 := by
    rw [sysRespClosedLoopDenom_def]
    simp [Z, K]
  have hΦ10 : stateControlBlockAt Φ 1 0 = 0 := by
    ext (i | u) l
    · rw [stateControlBlockAt_apply_inl, sysRespFromGain_zd, hdenom, inv_one]; simp
    · rw [stateControlBlockAt_apply_inr, sysRespFromGain_ad]; simp [K]
  have hΦ11 : stateControlBlockAt Φ 1 1 =
      Matrix.fromRows (1 : Matrix (StateIdx 1 1) (StateIdx 1 1) ℝ) 0 := by
    ext (i | u) l
    · rw [stateControlBlockAt_apply_inl, sysRespFromGain_zd, hdenom, inv_one]
      simp only [Matrix.fromRows_apply_inl, Matrix.one_apply, Prod.mk.injEq, true_and]
    · rw [stateControlBlockAt_apply_inr, sysRespFromGain_ad]; simp [K]
  let dTilde₀ : StateIdx 1 1 → ℝ := fun _ ↦ 2
  refine ⟨Φ, fun _ ↦ 0, fun _ ↦ 1, dTilde₀, dTilde₀, 0, hslp.1,
    fun _ ↦ by norm_num [dTilde₀], ?_, ?_, ?_, ?_⟩
  · intro _; simp
  · intro _
    rw [hΦ10, mul_zero, Matrix.zero_mul, zero_add]
    have h0 : matLInfOpNorm (0 : Matrix (StateIdx 1 1 ⊕ Unit) (StateIdx 1 1) ℝ) = 0 := by
      rw [matLInfOpNorm_def]; simp
    rw [h0]
  · rw [hΦ10, zero_mulVec, zero_add, hΦ11]
    ext (i | u)
    · simp [dTilde₀]
    · simp
  · rw [vecLInfNorm_sum_elim]
    have h1 : vecLInfNorm dTilde₀ = 2 := by
      refine le_antisymm ?_ ?_
      · rw [vecLInfNorm_le_iff (by norm_num)]; intro i; norm_num [dTilde₀]
      · simpa [dTilde₀] using abs_apply_le_vecLInfNorm dTilde₀ (Sum.inl 0)
    have h0' : vecLInfNorm (fun _ : Unit ↦ (0 : ℝ)) = 0 := norm_zero
    rw [h1, h0']
    norm_num

/-- **Compiled-source erratum counterexample (stray `a_p^\top` in smoothed Eq. (50))**:
as in `\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds}`, multiplying the initial-error
term of `\eqref{Eqn: Inequality for Propagating Recursive Tube Bounds, with Smoothed Dynamics}` by
`a_p^\top` annihilates state errors `Δζ₀`, yielding `τ₀ = 0` even when `Δζ₀ = (0, 1)` has
`‖(Δζ₀, Δα₀)‖_∞ = 1 > 0 = τ₀`. -/
theorem erratum_smoothed_tube_stray_ap_counterexample :
    ∃ (Φ : SystemResponse 2 (StateIdx 1 1) Unit (Fin 1) ℝ) (Δζ₀ : StateIdx 1 1 → ℝ),
      Φ.IsSLSSystemResponse (downshiftZ 2 (StateIdx 1 1) ℝ) 0 0 (stackedOutputMatrix 1 1 1) ∧
      vecLInfNorm Δζ₀ = 1 ∧
      (∀ p : Fin 2, vecL1Norm (constraintBlockRow Φ p 0 0) * 1 = 0) ∧
      (0 : ℝ) < vecLInfNorm (stateControlBlockAt Φ 0 0 *ᵥ Δζ₀) :=
  erratum_tube_stray_ap_counterexample

/-- **Genuine non-smooth constrained joint witness (`n = 1`, `d = 1`, `N = 1`)**:
`J(ξ, θ) = (ξ₀ - θ₀)^2` over the non-affine half-line `C = {ξ | 0 ≤ ξ₀}` (`¬ IsAffineConstraint C`)
with `Θ = [-1/2, 1/2]`, `S₀ = {1}`, `c_α = 1/4`, `C_α = 1/2`, and smoothing radius `δ = 1/8`
satisfies `ObjAssumptions`, `ConstraintAssumptions`, `ParamAssumptions`, `InitialAssumptions`,
`SmoothedTubeSynthesisFeasible`, and `smoothed_minimizerSet_overApproximation`. -/
theorem nonsmooth_halfline_joint_witness :
    let J : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun ξ θ ↦ (ξ 0 - θ 0) ^ 2
    let C : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | 0 ≤ ξ 0}
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := {θ | θ 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
    let S₀ : Set (EuclideanSpace ℝ (Fin 1)) := {WithLp.toLp 2 (fun _ ↦ (1 : ℝ))}
    ¬ IsAffineConstraint C ∧
    ObjAssumptions J Θ 2 2 ∧
    ConstraintAssumptions C ∧
    ParamAssumptions Θ ∧
    InitialAssumptions C S₀ ∧
    ∃ (ℓ : ℝ) (μTilde : StateIdx 1 1 → ℝ) (ζHat : Fin 2 → StateIdx 1 1 → ℝ)
      (αHat : Fin 2 → ℝ) (Φ : SystemResponse 2 (StateIdx 1 1) Unit (Fin 1) ℝ)
      (τ : Fin 2 → ℝ),
      0 < ℓ ∧ (∀ i, 0 < μTilde i) ∧
      SmoothedTubeSynthesisFeasible J C Θ (WithLp.toLp 2 (fun _ ↦ 1))
        (1 / 4) (1 / 2) (1 / 8) ℓ μTilde ζHat αHat Φ τ ∧
      minimizerSet J C Θ ⊆
        {ξ | ‖ξ - (pairOfStateVec (ζHat (Fin.last 1))).1‖ ≤
          Real.sqrt 1 * τ (Fin.last 1) +
            convergenceRadius J C Θ 2 2 (1 / 4) (1 / 2) 1 (WithLp.toLp 2 (fun _ ↦ 1))} := by
  intro J C Θ S₀
  have hNotAff : ¬ IsAffineConstraint C := by
    rintro ⟨S, hS⟩
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ S := by
      rw [SetLike.mem_coe.symm, hS]; simp [C]
    have h1 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∈ S := by
      rw [SetLike.mem_coe.symm, hS]; simp [C]
    have hdir : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) - (0 : EuclideanSpace ℝ (Fin 1)) ∈
        S.direction := S.vsub_mem_direction h1 h0
    have hneg_dir : (-1 : ℝ) •
        ((WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) - (0 : EuclideanSpace ℝ (Fin 1))) ∈
        S.direction := S.direction.smul_mem (-1 : ℝ) hdir
    have hm1 : (-1 : ℝ) •
        ((WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) - (0 : EuclideanSpace ℝ (Fin 1))) +ᵥ
        (0 : EuclideanSpace ℝ (Fin 1)) ∈ S := S.vadd_mem_of_mem_direction hneg_dir h0
    rw [SetLike.mem_coe.symm, hS] at hm1
    simp [C] at hm1
    norm_num at hm1
  have hGrad : ∀ ξ θ : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun z ↦ J z θ) ((2 * (ξ 0 - θ 0)) • EuclideanSpace.single 0 (1 : ℝ)) ξ := by
    intro ξ θ
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL_sr]
    have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 - θ 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) ξ := by
      simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt.sub_const (θ 0))
    refine (hp.pow 2).congr_fderiv ?_
    ext1 v
    simp [PiLp.inner_apply, smul_eq_mul]
  have hGradEq : ∀ ξ θ, gradXi J ξ θ =
      (2 * (ξ 0 - θ 0)) • EuclideanSpace.single 0 (1 : ℝ) := fun ξ θ ↦ by
    rw [gradXi_def]; exact (hGrad ξ θ).gradient
  have hC2 : ContDiff ℝ 2 (Function.uncurry J) := by
    have h1 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        p.1 0 - p.2 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_fst).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_snd)
    exact h1.pow 2
  have hLip2 : ∃ L₂ : ℝ≥0, LipschitzWith L₂ (fderiv ℝ (fderiv ℝ (Function.uncurry J))) := by
    let E₁ := EuclideanSpace ℝ (Fin 1)
    let pDiff : (E₁ × E₁) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp (ContinuousLinearMap.fst ℝ E₁ E₁) -
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp (ContinuousLinearMap.snd ℝ E₁ E₁)
    let B : (E₁ × E₁) →L[ℝ] ((E₁ × E₁) →L[ℝ] ℝ) := (2 : ℝ) • pDiff.smulRight pDiff
    have hfd : fderiv ℝ (Function.uncurry J) = fun p ↦ B p := by
      ext1 p
      have h1 : HasFDerivAt (Function.uncurry J) (B p) p := by
        have hpDiff : HasFDerivAt (fun q : E₁ × E₁ ↦ q.1 0 - q.2 0) pDiff p := pDiff.hasFDerivAt
        refine (hpDiff.pow 2).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro q; simp [B, pDiff]; ring
      exact h1.fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ (Function.uncurry J)) = fun _ ↦ B := by
      ext1 p; rw [hfd]; exact B.hasFDerivAt.fderiv
    rw [hfd2]; exact ⟨0, LipschitzWith.const _⟩
  have hObj : ObjAssumptions J Θ 2 2 := by
    refine ObjAssumptions.of_strongConvexOn_hasLipschitzGrad
      (by norm_num) le_rfl hC2 hLip2 ?_ ?_
    · intro θ _; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [J, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      have hnorm : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; rfl
      rw [hnorm]; obtain rfl : a = 1 - b := eq_sub_of_add_eq hab; ring_nf; rfl
    · intro θ _; refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
      · simpa [hGradEq x θ, ← toDual_eq_innerSL_sr] using (hGrad x θ).hasFDerivAt
      · dsimp only
        rw [hGradEq x θ, hGradEq y θ, ← sub_smul, norm_smul, Real.norm_eq_abs,
          show ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 by simp]
        have hxy : ‖x - y‖ = |x 0 - y 0| := by
          have hsq : ‖x - y‖ ^ 2 = |x 0 - y 0| ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]; rfl
          nlinarith [norm_nonneg (x - y), abs_nonneg (x 0 - y 0)]
        rw [mul_one, hxy, show (2 : ℝ) * (x 0 - θ 0) - 2 * (y 0 - θ 0) = 2 * (x 0 - y 0) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hC : ConstraintAssumptions C := by
    refine ⟨⟨0, by simp [C]⟩, fun x hx y hy a b ha hb _ ↦ ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    · exact isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
  have hΘ : ParamAssumptions Θ := by
    have hclosed : IsClosed Θ :=
      isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
    have hbdd : Bornology.IsBounded Θ := by
      refine isBounded_iff_forall_norm_le.mpr ⟨1 / 2, fun θ hθ ↦ ?_⟩
      have hsq : ‖θ‖ ^ 2 = (θ 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      have h1 : (θ 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [hθ.1]) (by linarith [hθ.2])
      exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (by linarith)
    refine ⟨⟨0, by norm_num [Θ]⟩, fun x hx y hy a b ha hb hab ↦
      convex_Icc (-1 / 2 : ℝ) (1 / 2) hx hy ha hb hab,
      Metric.isCompact_of_isClosed_isBounded hclosed hbdd⟩
  have hS₀ : InitialAssumptions C S₀ :=
    ⟨⟨WithLp.toLp 2 (fun _ ↦ 1), rfl⟩,
      fun ξ hξ ↦ by rw [mem_singleton_iff] at hξ; rw [hξ]; simp [C],
      Bornology.isBounded_singleton⟩
  have hdiam : Metric.diam Θ = 1 := by
    refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_) ?_
    · rw [dist_eq_norm]
      have hsq : ‖x - y‖ ^ 2 = |x 0 - y 0| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]; rfl
      have habs : |x 0 - y 0| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
        (by rw [hsq]; nlinarith [abs_nonneg (x 0 - y 0), habs])
    · have hp : WithLp.toLp 2 ![(1 / 2 : ℝ)] ∈ Θ := by norm_num [Θ]
      have hm : WithLp.toLp 2 ![(-1 / 2 : ℝ)] ∈ Θ := by norm_num [Θ]
      have hdist := Metric.dist_le_diam_of_mem hΘ.isCompact.isBounded hm hp
      have hnorm : dist (WithLp.toLp 2 ![(-1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1))
          (WithLp.toLp 2 ![(1 / 2 : ℝ)]) = 1 := by
        rw [dist_eq_norm]
        have hsq : ‖(WithLp.toLp 2 ![(-1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1)) -
            WithLp.toLp 2 ![(1 / 2 : ℝ)]‖ ^ 2 = 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; norm_num
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq
      linarith
  obtain ⟨ℓ, hℓ_pos, hprop⟩ := exists_smoothedFullPgd_bounds hObj hC hΘ hS₀
    (cAlpha := 1 / 4) (CAlpha := 1 / 2) (1 / 4 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨μTilde, hμ_pos, hℓ_bd, hμ_lip⟩ := hprop (1 / 8 : ℝ) ⟨by norm_num, by norm_num⟩
  let ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let θHat : EuclideanSpace ℝ (Fin 1) := 0
  let αHat : Fin 2 → ℝ := fun _ ↦ 3 / 8
  let ζHat₀ : StateIdx 1 1 → ℝ := stateVecOfPair ξ₀ θHat
  let ζHat : Fin 2 → StateIdx 1 1 → ℝ :=
    Fin.cases ζHat₀ (fun _ ↦ fullPgdStep (pgdStep J C) ζHat₀ (3 / 8))
  have hζHat_roll : IsNominalRollout (pgdStep J C) 1 ζHat αHat := fun k ↦ by fin_cases k; rfl
  let K : Matrix (Fin 2 × Unit) (Fin 2 × Fin 1) ℝ := 0
  let Z := downshiftZ 2 (StateIdx 1 1) ℝ
  let A := stackedJacobianState (fullPgdStep (smoothedPgdFun J C (1 / 8))) ζHat αHat
  let B := stackedJacobianControl (fullPgdStep (smoothedPgdFun J C (1 / 8))) ζHat αHat
  let Cmat := stackedOutputMatrix 1 1 1
  let Φ := sysRespFromGain Z A B Cmat K
  have hslp := slp_forward (isStrictBlockLowerTriangular_downshiftZ 2 (StateIdx 1 1) ℝ)
    (isBlockLowerTriangular_stackedA fun k ↦
      jacobianState (fullPgdStep (smoothedPgdFun J C (1 / 8))) (ζHat k.castSucc) (αHat k.castSucc))
    (isBlockLowerTriangular_stackedB fun k ↦ jacobianControl
      (fullPgdStep (smoothedPgdFun J C (1 / 8))) (ζHat k.castSucc) (αHat k.castSucc))
    (isBlockLowerTriangular_stackedC 1 (outputMatrix 1 1))
    (isBlockLowerTriangular_zero : K.IsBlockLowerTriangular)
  let τ0 : ℝ := matLInfOpNorm (stateControlBlockAt Φ 0 0) * 1
  let τ1 : ℝ := matLInfOpNorm (stateControlBlockAt Φ 1 0) * 1 +
    matLInfOpNorm (stateControlBlockAt Φ 1 1 *
      Matrix.diagonal (fun l ↦ 2 * ℓ * (1 / 8 : ℝ) + τ0 ^ 2 * μTilde l))
  let τ : Fin 2 → ℝ := fun k ↦ if k = 0 then τ0 else τ1
  have hΦ_row : ∀ k j p, constraintBlockRow Φ p k j = 0 := fun k j p ↦ by
    ext l
    rw [constraintBlockRow_apply, Fintype.sum_sum_type]
    have hinl : ∑ i : StateIdx 1 1, steplengthSlope 1 1 p (Sum.inl i) *
        stateControlBlockAt Φ k j (Sum.inl i) l = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [steplengthSlope_inl, zero_mul]
    have hinr : ∑ u : Unit, steplengthSlope 1 1 p (Sum.inr u) *
        stateControlBlockAt Φ k j (Sum.inr u) l = 0 := by
      rw [Fintype.sum_unique, stateControlBlockAt_apply_inr, sysRespFromGain_ad]; simp [K]
    rw [hinl, hinr, add_zero]; rfl
  have hRC : SmoothedRobustConstraintCond Φ ζHat αHat
      (1 / 4) (1 / 2) (Metric.diam Θ) (1 / 8) ℓ μTilde τ := by
    intro k p; rw [hdiam]
    have hdot : ∀ k' : Fin 2, steplengthSlope 1 1 p ⬝ᵥ Sum.elim (ζHat k')
        (fun _ : Unit ↦ αHat k') + steplengthOffset (1 / 4) (1 / 2) p ≤ 0 := fun k' ↦ by
      rw [dotProduct, Fintype.sum_sum_type]
      have hsum : ∑ i : StateIdx 1 1, steplengthSlope 1 1 p (Sum.inl i) *
          Sum.elim (ζHat k') (fun _ : Unit ↦ αHat k') (Sum.inl i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [steplengthSlope_inl, zero_mul]
      rw [hsum, zero_add, Fintype.sum_unique, Sum.elim_inr]
      have hp_cases : p = 0 ∨ p = 1 := by
        obtain ⟨v, hv⟩ := p; match v with | 0 => left; rfl | 1 => right; rfl
      rcases hp_cases with rfl | rfl
      · simp only [steplengthOffset_zero, αHat]; norm_num
      · simp only [steplengthOffset_one, αHat]; norm_num
    have hk_cases : k = 0 ∨ k = 1 := by
      obtain ⟨v, hv⟩ := k; match v with | 0 => left; rfl | 1 => right; rfl
    rcases hk_cases with rfl | rfl
    · have h0 : ∑ j : Fin (0 : Fin 2).val, vecL1Norm (fun l ↦
          constraintBlockRow Φ p 0 ⟨j.val + 1, by omega⟩ l *
            (2 * ℓ * (1 / 8 : ℝ) + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) = 0 := by simp
      rw [h0, hΦ_row 0 0 p, show vecL1Norm (0 : StateIdx 1 1 → ℝ) = 0 by simp [vecL1Norm_def],
        zero_mul, add_zero, add_zero]
      exact hdot 0
    · have h1 : ∑ j : Fin (1 : Fin 2).val, vecL1Norm (fun l ↦
          constraintBlockRow Φ p 1 ⟨j.val + 1, by omega⟩ l *
            (2 * ℓ * (1 / 8 : ℝ) + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) = 0 := by
        refine (Fin.sum_univ_one (fun j : Fin 1 ↦ vecL1Norm (fun l ↦
          constraintBlockRow Φ p 1 ⟨j.val + 1, by omega⟩ l *
            (2 * ℓ * (1 / 8 : ℝ) + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)))).trans ?_
        have heq1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
        rw [heq1, hΦ_row 1 1 p]
        simp [vecL1Norm_def]
      rw [h1, hΦ_row 1 0 p, show vecL1Norm (0 : StateIdx 1 1 → ℝ) = 0 by simp [vecL1Norm_def],
        zero_mul, add_zero, add_zero]
      exact hdot 1
  have hRT : SmoothedRecursiveTubeCond Φ (Metric.diam Θ) (1 / 8) ℓ μTilde τ := by
    intro k; rw [hdiam]
    have hk_cases : k = 0 ∨ k = 1 := by
      obtain ⟨v, hv⟩ := k; match v with | 0 => left; rfl | 1 => right; rfl
    rcases hk_cases with rfl | rfl
    · have h0 : ∑ j : Fin (0 : Fin 2).val,
          matLInfOpNorm (stateControlBlockAt Φ 0 ⟨j.val + 1, by omega⟩ *
            Matrix.diagonal (fun l ↦
              2 * ℓ * (1 / 8 : ℝ) + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) = 0 := by simp
      rw [h0, add_zero]; simp [τ, τ0]
    · have h1 : ∑ j : Fin (1 : Fin 2).val,
          matLInfOpNorm (stateControlBlockAt Φ 1 ⟨j.val + 1, by omega⟩ *
            Matrix.diagonal (fun l ↦
              2 * ℓ * (1 / 8 : ℝ) + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) =
          matLInfOpNorm (stateControlBlockAt Φ 1 1 *
            Matrix.diagonal (fun l ↦ 2 * ℓ * (1 / 8 : ℝ) + τ0 ^ 2 * μTilde l)) := by
        refine (Fin.sum_univ_one (fun j : Fin 1 ↦
          matLInfOpNorm (stateControlBlockAt Φ 1 ⟨j.val + 1, by omega⟩ *
            Matrix.diagonal (fun l ↦
              2 * ℓ * (1 / 8 : ℝ) + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)))).trans ?_
        have heq0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := rfl
        have heq1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
        rw [heq0, heq1]; simp [τ]
      rw [h1]; simp [τ, τ1]
  have hfeas : SmoothedTubeSynthesisFeasible J C Θ ξ₀ (1 / 4) (1 / 2) (1 / 8) ℓ μTilde
      ζHat αHat Φ τ :=
    ⟨⟨θHat, by norm_num [Θ, θHat], rfl⟩, hζHat_roll, hslp.1, hRC, hRT⟩
  have hover := smoothed_minimizerSet_overApproximation hObj hC hΘ (by norm_num) (by norm_num)
    (by norm_num) hℓ_bd (fun i ↦ (hμ_pos i).le) hμ_lip (rfl : ξ₀ ∈ S₀)
    (by norm_num [Θ, θHat] : θHat ∈ Θ) rfl hζHat_roll hslp.1 hRC hRT
  exact ⟨hNotAff, hObj, hC, hΘ, hS₀, ℓ, μTilde, ζHat, αHat, Φ, τ, hℓ_pos, hμ_pos, hfeas,
    by simpa [C] using hover⟩

end SmoothedErrataAndNonSmoothWitness

end Papers.arxiv_2604_27355

end
