module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbo Ma, Luhao Xue, Zhiwen Zhang,
   "Parametric Sensitivity of POD Reduced-Order Models for Semilinear Evolution Equations with
   Applications to G-Equations", arXiv:2607.23212, https://arxiv.org/abs/2607.23212. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23212.Sensitivity
public import Papers.arxiv_2607_23212.ViscousGEquation

import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Reference POD Error Estimate, Main Parametric POD Error Bound, and Joint PDE Instantiation

This module completes the error analysis in Section 3 of `arXiv:2607.23212` under standard Lean
axioms and constructs a concrete non-degenerate joint instantiation on infinite-dimensional
periodic Sobolev spaces:

1. **Coercivity bridge and reference POD error constant**:
   `Papers.arxiv_2607_23212.IsBilinearCoercive.isCoercive`,
   `Papers.arxiv_2607_23212.referencePodErrorConst`,
   `Papers.arxiv_2607_23212.referencePodErrorConst_def`, and
   `Papers.arxiv_2607_23212.referencePodErrorConst_pos`.
2. **Reference-parameter POD error analysis**:
   `Papers.arxiv_2607_23212.pod_reference_error_explicit` and
   `Papers.arxiv_2607_23212.pod_reference_error`, proving the dimension-independent and
   step-independent POD error bound at $\mu_0 \in \mathcal{P}$ by absorbing
   $\kappa(\mu_0)\|\vartheta_k\|_V^2$ via coercivity rather than inverse estimates.
3. **Main parametric POD reduced-order model error estimate**:
   `Papers.arxiv_2607_23212.pod_parametric_error_explicit` and
   `Papers.arxiv_2607_23212.pod_parametric_error`, combining parametric sensitivity with the
   reference POD error bound so that $\widehat{C}$ is independent of $\mu_0, \mu_1, m, \ell$ and
   $\widetilde{C}$ depends on $\mu_0, u_0$ while remaining independent of $\mu_1, m, \ell$.
4. **Concrete joint infinite-dimensional PDE instantiation**:
   `Papers.arxiv_2607_23212.exists_joint_main_theorem_witness`, simultaneously inhabiting all
   hypotheses of `pod_parametric_error` on $\dot{H}^1_{\mathrm{per}}([0, 1]^2) \hookrightarrow
   L_0^2([0, 1]^2)$ with $\varphi(x, y) = \cos(2\pi x) \ne 0$, $\mu_0 = 1 \ne \mu_1 = 2$ in
   $\mathcal{P} = [1, 2]$, exact solutions $u_\mu(t) = e^{-4\pi^2 \mu t}\varphi$, $m = 2$,
   Sirovich eigensystem, $1 \le \ell \le \dim\mathrm{span}$, and `podGalerkinSol` trajectories.

## Source correspondence

- `ex_article_V5_26pages.tex` (`arXiv:2607.23212`, Section 3):
  - `\label{thm:POD error analysis}` (`\eqref{eqn:reference_pod_error}`, lines 1361–1684):
    reference-parameter POD approximation error analysis (`referencePodErrorConst`,
    `pod_reference_error_explicit`, `pod_reference_error`).
  - `\label{thm:main theorem}` (`\eqref{finalerror}`, lines 1693–1729): main parametric POD
    reduced-order model error estimate (`pod_parametric_error_explicit`, `pod_parametric_error`,
    `exists_joint_main_theorem_witness`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23212

open PaperLib
open MeasureTheory Filter Set TopologicalSpace intervalIntegral
open scoped Topology InnerProductSpace BigOperators

/-! ### Coercivity Bridge and Reference POD Error Constant -/

section ReferenceErrorConstant

/-- Pointwise coercivity `IsCoercive (a μ)` derived from `IsBilinearCoercive P a κ` at any
admissible parameter $\mu \in \mathcal{P}$, avoiding extra coercivity binders when forming Ritz
projections. -/
theorem IsBilinearCoercive.isCoercive {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Set ℝ} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {κ : ℝ → ℝ}
    (h : IsBilinearCoercive P a κ) {μ : ℝ} (hμ : μ ∈ P) : IsCoercive (a μ) :=
  ⟨κ μ, h.pos hμ, fun v ↦ (by ring : κ μ * ‖v‖ * ‖v‖ = κ μ * ‖v‖ ^ 2) ▸ h.coercive hμ v⟩

/-- Explicit dimension-independent and step-independent constant $\widetilde{C} > 0$ in the
reference-parameter POD error estimate, depending only on $\beta(\mu_0)$, $\kappa(\mu_0)$,
$L_F(\mu_0)$, $\alpha$, $T$, and $\partial_{tt} u_0$. -/
def referencePodErrorConst {H : Type*} [SeminormedAddCommGroup H]
    (β κ L_F : ℝ → ℝ) (μ₀ α T : ℝ) (utt₀ : ℝ → H) : ℝ :=
  let C₃ := 2 * (1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀))
  max (2 * Real.exp (C₃ * T))
    (max (6 * (β μ₀ / κ μ₀) ^ 2 * (α + Real.exp (C₃ * T) * T * (2 * α + L_F μ₀)))
      ((4 / 3 : ℝ) * Real.exp (C₃ * T) * ∫ t in (0 : ℝ)..T, ‖utt₀ t‖ ^ 2))

/-- Defining formula for `Papers.arxiv_2607_23212.referencePodErrorConst`. -/
theorem referencePodErrorConst_def {H : Type*} [SeminormedAddCommGroup H]
    (β κ L_F : ℝ → ℝ) (μ₀ α T : ℝ) (utt₀ : ℝ → H) :
    referencePodErrorConst β κ L_F μ₀ α T utt₀ =
      max (2 * Real.exp (2 * (1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀)) * T))
        (max (6 * (β μ₀ / κ μ₀) ^ 2 *
            (α + Real.exp (2 * (1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀)) * T) * T *
              (2 * α + L_F μ₀)))
          ((4 / 3 : ℝ) * Real.exp (2 * (1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀)) * T) *
            ∫ t in (0 : ℝ)..T, ‖utt₀ t‖ ^ 2)) := by rfl

/-- Strict positivity of `Papers.arxiv_2607_23212.referencePodErrorConst`. -/
theorem referencePodErrorConst_pos {H : Type*} [SeminormedAddCommGroup H]
    (β κ L_F : ℝ → ℝ) (μ₀ α T : ℝ) (utt₀ : ℝ → H) :
    0 < referencePodErrorConst β κ L_F μ₀ α T utt₀ := by
  rw [referencePodErrorConst_def]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

end ReferenceErrorConstant

/-! ### Reference-Parameter POD Approximation Error -/

section ReferencePodError

private lemma norm_add_sq_le_two_mul_sq_add {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma discrete_gronwall_uniform {a b : ℕ → ℝ} {R : ℝ} {m : ℕ}
    (hR1 : 1 ≤ R) (ha0 : 0 ≤ a 0) (hb : ∀ j ∈ Finset.Icc 1 m, 0 ≤ b j)
    (hrec : ∀ k ∈ Finset.Icc 1 m, a k ≤ R * (a (k - 1) + b k)) :
    ∀ k ≤ m, a k ≤ R ^ m * (a 0 + ∑ j ∈ Finset.Icc 1 m, b j) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hpow : ∀ k ≤ m, a k ≤ R ^ k * (a 0 + ∑ j ∈ Finset.Icc 1 k, b j) := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_mem : k + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
      have hstep := hrec (k + 1) hk_mem; simp only [Nat.add_sub_cancel] at hstep
      have hbk : b (k + 1) ≤ R ^ k * b (k + 1) :=
        le_mul_of_one_le_left (hb (k + 1) hk_mem) (one_le_pow₀ hR1)
      calc a (k + 1) ≤ R * (a k + b (k + 1)) := hstep
        _ ≤ R * (R ^ k * (a 0 + ∑ j ∈ Finset.Icc 1 k, b j) + R ^ k * b (k + 1)) :=
            mul_le_mul_of_nonneg_left (add_le_add (ih (Nat.le_of_succ_le hk)) hbk) hR0
        _ = R ^ (k + 1) * (a 0 + ∑ j ∈ Finset.Icc 1 (k + 1), b j) := by
            rw [Finset.sum_Icc_succ_top (Nat.succ_pos k) b, pow_succ']; ring
  intro k hk
  have hsub : ∑ j ∈ Finset.Icc 1 k, b j ≤ ∑ j ∈ Finset.Icc 1 m, b j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hk) fun j hj _ ↦ hb j hj
  calc a k ≤ R ^ k * (a 0 + ∑ j ∈ Finset.Icc 1 k, b j) := hpow k hk
    _ ≤ R ^ k * (a 0 + ∑ j ∈ Finset.Icc 1 m, b j) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hsub) (pow_nonneg hR0 k)
    _ ≤ R ^ m * (a 0 + ∑ j ∈ Finset.Icc 1 m, b j) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 hk)
          (add_nonneg ha0 (Finset.sum_nonneg hb))

private lemma theta_step_recursion {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Set ℝ} {ι : V →L[ℝ] H}
    {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H} {f : ℝ → H} {φ : V} {T : ℝ} {κ L_F : ℝ → ℝ}
    (ha2 : IsBilinearCoercive P a κ) (hF1 : IsCrossSpaceLipschitz P F L_F)
    (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T)) {μ₀ : ℝ} (hμ₀ : μ₀ ∈ P)
    {u₀ : ℝ → V} {ut₀ utt₀ : ℝ → H} (hu₀ : IsRegularPdeSol ι (a μ₀) (F μ₀) f φ T u₀ ut₀ utt₀)
    {m : ℕ} (hm : 0 < m) (hstab : IsPodErrorStepStable κ L_F μ₀ T m)
    (W : Submodule ℝ V) [CompleteSpace W] {U₀ : ℕ → V}
    (hU₀ : IsPodGalerkinScheme ι (a μ₀) (F μ₀) f φ T m W U₀) {k : ℕ} (hk : k ∈ Finset.Icc 1 m) :
    let P_ℓ := ritzProj (ha2.isCoercive hμ₀) W
    let u_grid : ℕ → V := fun i ↦ u₀ (timeNode T m i)
    let ϱ : ℕ → V := fun i ↦ u_grid i - P_ℓ (u_grid i)
    let ϑ : ℕ → V := fun i ↦ P_ℓ (u_grid i) - U₀ i
    let v_err : H := ut₀ (timeNode T m k) - ι (P_ℓ (discreteBackwardDiff (timeStep T m) u_grid k))
    let C₃ : ℝ := 2 * (1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀))
    ‖ι (ϑ k)‖ ^ 2 ≤ (1 + C₃ * timeStep T m) *
      (‖ι (ϑ (k - 1))‖ ^ 2 + timeStep T m * (‖v_err‖ ^ 2 + L_F μ₀ * ‖ϱ k‖ ^ 2)) := by
  intro P_ℓ u_grid ϱ ϑ v_err C₃
  let Δt : ℝ := timeStep T m; let κ₀ : ℝ := κ μ₀; let L₀ : ℝ := L_F μ₀
  let C₂ : ℝ := L₀ + L₀ ^ 2 / (2 * κ₀)
  have hΔt_pos : 0 < Δt := timeStep_pos hT hm
  have hκ₀_pos : 0 < κ₀ := ha2.pos hμ₀
  have hL₀_nn : 0 ≤ L₀ := hF1.nonneg hμ₀
  have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
  have hϑ_mem : ϑ k ∈ W :=
    Submodule.sub_mem W (ritzProj_mem (ha2.isCoercive hμ₀) W (u_grid k)) (hU₀.mem hk_le)
  have hpde := hu₀.pde_eq_everywhere_of_lip hT hf (hF1.bound hμ₀)
    (timeNode_mem_Icc hT.le hm hk_le) (ϑ k)
  have hscheme := hU₀.step_eq hk hϑ_mem
  have ha_eq : a μ₀ (ϑ k) (ϑ k) = a μ₀ (u_grid k) (ϑ k) - a μ₀ (U₀ k) (ϑ k) := by
    rw [show a μ₀ (ϑ k) = a μ₀ (P_ℓ (u_grid k)) - a μ₀ (U₀ k) from map_sub (a μ₀) _ _,
      sub_apply, apply_ritzProj_eq (ha2.isCoercive hμ₀) W (u_grid k) hϑ_mem]
  have hdiff_ϑ : discreteBackwardDiff Δt ϑ k =
      P_ℓ (discreteBackwardDiff Δt u_grid k) - discreteBackwardDiff Δt U₀ k := by
    change discreteBackwardDiff Δt (fun i ↦ P_ℓ (u_grid i) - U₀ i) k = _
    rw [discreteBackwardDiff_sub, map_discreteBackwardDiff]
  have herr_eq : ⟪ι (discreteBackwardDiff Δt ϑ k), ι (ϑ k)⟫_ℝ + a μ₀ (ϑ k) (ϑ k) =
      -⟪v_err, ι (ϑ k)⟫_ℝ - ⟪F μ₀ (u_grid k) - F μ₀ (U₀ k), ι (ϑ k)⟫_ℝ := by
    have hv_eq : ⟪ι (discreteBackwardDiff Δt ϑ k), ι (ϑ k)⟫_ℝ + ⟪v_err, ι (ϑ k)⟫_ℝ =
        ⟪ut₀ (timeNode T m k), ι (ϑ k)⟫_ℝ - ⟪ι (discreteBackwardDiff Δt U₀ k), ι (ϑ k)⟫_ℝ := by
      rw [hdiff_ϑ, map_sub, inner_sub_left]; dsimp only [v_err, Δt]; rw [inner_sub_left]; ring
    dsimp only [u_grid, Δt] at ha_eq hv_eq ⊢
    rw [ha_eq, inner_sub_left (F μ₀ (u₀ (timeNode T m k))) (F μ₀ (U₀ k)) (ι (ϑ k))]
    linarith [hpde, hscheme, hv_eq]
  have hback_inner : ⟪ι (discreteBackwardDiff Δt ϑ k), ι (ϑ k)⟫_ℝ =
      Δt⁻¹ * (‖ι (ϑ k)‖ ^ 2 - ⟪ι (ϑ k), ι (ϑ (k - 1))⟫_ℝ) := by
    rw [discreteBackwardDiff_def, map_smul, map_sub, real_inner_smul_left, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm (ι (ϑ (k - 1))) (ι (ϑ k))]
  have hcoer : κ₀ * ‖ϑ k‖ ^ 2 ≤ a μ₀ (ϑ k) (ϑ k) := ha2.coercive hμ₀ (ϑ k)
  have hv_cs : -⟪v_err, ι (ϑ k)⟫_ℝ ≤ ‖ι (ϑ k)‖ * ‖v_err‖ :=
    ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans_eq (mul_comm _ _)
  have hF_cs : -⟪F μ₀ (u_grid k) - F μ₀ (U₀ k), ι (ϑ k)⟫_ℝ ≤
      ‖F μ₀ (u_grid k) - F μ₀ (U₀ k)‖ * ‖ι (ϑ k)‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hF_nonlin : ‖F μ₀ (u_grid k) - F μ₀ (U₀ k)‖ * ‖ι (ϑ k)‖ ≤
      (L₀ / 2) * ‖ϱ k‖ ^ 2 + κ₀ * ‖ϑ k‖ ^ 2 + (C₂ / 2) * ‖ι (ϑ k)‖ ^ 2 := by
    have hsplit_u : u_grid k - U₀ k = ϱ k + ϑ k := by dsimp only [ϱ, ϑ]; abel
    have h1 : ‖F μ₀ (u_grid k) - F μ₀ (U₀ k)‖ ≤ L₀ * (‖ϑ k‖ + ‖ϱ k‖) :=
      (hF1.bound hμ₀ (u_grid k) (U₀ k)).trans (by
        rw [hsplit_u]
        exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) hL₀_nn).trans_eq (by ring))
    have h1_mul : ‖F μ₀ (u_grid k) - F μ₀ (U₀ k)‖ * ‖ι (ϑ k)‖ ≤
        L₀ * ‖ϱ k‖ * ‖ι (ϑ k)‖ + L₀ * ‖ϑ k‖ * ‖ι (ϑ k)‖ :=
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring)
    have hy_rho : L₀ * ‖ϱ k‖ * ‖ι (ϑ k)‖ ≤ (L₀ / 2) * ‖ϱ k‖ ^ 2 + (L₀ / 2) * ‖ι (ϑ k)‖ ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ L₀ / 2 by linarith) (sq_nonneg (‖ϱ k‖ - ‖ι (ϑ k)‖))]
    have hy_theta : L₀ * ‖ϑ k‖ * ‖ι (ϑ k)‖ ≤
        κ₀ * ‖ϑ k‖ ^ 2 + (L₀ ^ 2 / (4 * κ₀)) * ‖ι (ϑ k)‖ ^ 2 := by
      have hsq : 0 ≤ κ₀ * (‖ϑ k‖ - (L₀ / (2 * κ₀)) * ‖ι (ϑ k)‖) ^ 2 :=
        mul_nonneg hκ₀_pos.le (sq_nonneg _)
      have hexp : κ₀ * (‖ϑ k‖ - (L₀ / (2 * κ₀)) * ‖ι (ϑ k)‖) ^ 2 =
          κ₀ * ‖ϑ k‖ ^ 2 - L₀ * ‖ϑ k‖ * ‖ι (ϑ k)‖ + (L₀ ^ 2 / (4 * κ₀)) * ‖ι (ϑ k)‖ ^ 2 := by
        field_simp [hκ₀_pos.ne']; ring
      linarith
    have hC2_eq : (L₀ / 2) * ‖ι (ϑ k)‖ ^ 2 + (L₀ ^ 2 / (4 * κ₀)) * ‖ι (ϑ k)‖ ^ 2 =
        (C₂ / 2) * ‖ι (ϑ k)‖ ^ 2 := by dsimp only [C₂]; ring
    linarith
  have hbefore_rec : ‖ι (ϑ k)‖ ^ 2 - ⟪ι (ϑ k), ι (ϑ (k - 1))⟫_ℝ ≤
      Δt * (‖ι (ϑ k)‖ * ‖v_err‖ + (L₀ / 2) * ‖ϱ k‖ ^ 2 + (C₂ / 2) * ‖ι (ϑ k)‖ ^ 2) := by
    have hcancel : Δt⁻¹ * (‖ι (ϑ k)‖ ^ 2 - ⟪ι (ϑ k), ι (ϑ (k - 1))⟫_ℝ) ≤
        ‖ι (ϑ k)‖ * ‖v_err‖ + (L₀ / 2) * ‖ϱ k‖ ^ 2 + (C₂ / 2) * ‖ι (ϑ k)‖ ^ 2 := by
      linarith [herr_eq, hback_inner, hcoer, hv_cs, hF_cs, hF_nonlin]
    have hmul := mul_le_mul_of_nonneg_left hcancel hΔt_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hΔt_pos.ne', one_mul] at hmul
  have hy_prev : ⟪ι (ϑ k), ι (ϑ (k - 1))⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖ι (ϑ k)‖ ^ 2 + (1 / 2 : ℝ) * ‖ι (ϑ (k - 1))‖ ^ 2 := by
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (ι (ϑ k)) (ι (ϑ (k - 1))))
    nlinarith [sq_nonneg (‖ι (ϑ k)‖ - ‖ι (ϑ (k - 1))‖)]
  have hy_verr : ‖ι (ϑ k)‖ * ‖v_err‖ ≤
      (1 / 2 : ℝ) * ‖ι (ϑ k)‖ ^ 2 + (1 / 2 : ℝ) * ‖v_err‖ ^ 2 := by
    nlinarith [sq_nonneg (‖ι (ϑ k)‖ - ‖v_err‖)]
  have hraw : (1 - (1 + C₂) * Δt) * ‖ι (ϑ k)‖ ^ 2 ≤
      ‖ι (ϑ (k - 1))‖ ^ 2 + Δt * (‖v_err‖ ^ 2 + L₀ * ‖ϱ k‖ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hy_verr hΔt_pos.le]
  have hstab_iff : (1 / 2 : ℝ) ≤ 1 - (1 + C₂) * Δt := by
    simpa only [C₂, L₀, κ₀, Δt, add_assoc] using (isPodErrorStepStable_iff κ L_F μ₀ T m).mp hstab
  have hfac_pos : 0 < 1 - (1 + C₂) * Δt := by linarith
  have hinv_le : (1 - (1 + C₂) * Δt)⁻¹ ≤ 1 + C₃ * Δt := by
    simpa only [C₂, C₃, L₀, κ₀, Δt, add_assoc] using hstab.step_inv_le hT.le hL₀_nn hκ₀_pos.le
  have hdiv : ‖ι (ϑ k)‖ ^ 2 ≤
      (1 - (1 + C₂) * Δt)⁻¹ * (‖ι (ϑ (k - 1))‖ ^ 2 + Δt * (‖v_err‖ ^ 2 + L₀ * ‖ϱ k‖ ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hfac_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul] at hmul
  exact hdiv.trans (mul_le_mul_of_nonneg_right hinv_le (by positivity))

private lemma initial_theta_bound {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ}
    {F : V → H} {f : ℝ → H} {φ : V} {T : ℝ} {m : ℕ} (hB : IsCoercive a) (W : Submodule ℝ V)
    [CompleteSpace W] {u₀ : ℝ → V} {ut₀ utt₀ : ℝ → H}
    (hu₀ : IsRegularPdeSol ι a F f φ T u₀ ut₀ utt₀)
    {U₀ : ℕ → V} (hU₀ : IsPodGalerkinScheme ι a F f φ T m W U₀) :
    ‖ι (ritzProj hB W (u₀ (timeNode T m 0)) - U₀ 0)‖ ^ 2 ≤ ‖ι (φ - ritzProj hB W φ)‖ ^ 2 := by
  let P_ℓ := ritzProj hB W
  rw [timeNode_zero, hu₀.init]
  have hinit_orth := hU₀.init_eq (ritzProj_mem hB W φ)
  have hinit_norm : ‖ι (U₀ 0)‖ ^ 2 ≤ ‖ι φ‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_init_le_of_isPodGalerkinScheme hU₀) 2
  have hexp1 : ‖ι (P_ℓ φ - U₀ 0)‖ ^ 2 =
      ‖ι (U₀ 0)‖ ^ 2 + ‖ι (P_ℓ φ)‖ ^ 2 - 2 * ⟪ι (U₀ 0), ι (P_ℓ φ)⟫_ℝ := by
    rw [map_sub, norm_sub_rev, norm_sub_sq_real]; ring
  have hexp2 : ‖ι (φ - P_ℓ φ)‖ ^ 2 = ‖ι φ‖ ^ 2 + ‖ι (P_ℓ φ)‖ ^ 2 - 2 * ⟪ι φ, ι (P_ℓ φ)⟫_ℝ := by
    rw [map_sub, norm_sub_sq_real]; ring
  linarith

private lemma sum_time_discretization_error_le {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {a : V →L[ℝ] V →L[ℝ] ℝ} {F : V → H} {f : ℝ → H} {φ : V} {T : ℝ}
    (hT : 0 < T) {m : ℕ} (hm : 0 < m)
    {u₀ : ℝ → V} {ut₀ utt₀ : ℝ → H} (hu₀ : IsRegularPdeSol ι a F f φ T u₀ ut₀ utt₀) :
    ∑ j ∈ Finset.Icc 1 m,
        ‖ut₀ (timeNode T m j) -
          ι (discreteBackwardDiff (timeStep T m) (fun i ↦ u₀ (timeNode T m i)) j)‖ ^ 2 ≤
      (timeStep T m / 3) * ∫ t in (0 : ℝ)..T, ‖utt₀ t‖ ^ 2 := by
  have hint_Ioo : IntegrableOn (fun t ↦ ‖utt₀ t‖ ^ 2) (Ioo 0 T) volume :=
    hu₀.memLp_sndDeriv.integrable_norm_pow two_ne_zero
  have h_iv_int : ∀ k < m, IntervalIntegrable (fun t ↦ ‖utt₀ t‖ ^ 2) volume
      (timeNode T m k) (timeNode T m (k + 1)) := fun k hk ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (timeNode_lt_succ hT hm k).le]
    change Integrable (fun t ↦ ‖utt₀ t‖ ^ 2) (volume.restrict (Ioc _ _))
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact hint_Ioo.mono_set
      (Ioo_subset_Ioo (timeNode_mem_Icc hT.le hm hk.le).1 (timeNode_mem_Icc hT.le hm hk).2)
  have hreindex : ∑ j ∈ Finset.Icc 1 m,
        ‖ut₀ (timeNode T m j) -
          ι (discreteBackwardDiff (timeStep T m) (fun i ↦ u₀ (timeNode T m i)) j)‖ ^ 2 =
      ∑ k ∈ Finset.range m, ‖ut₀ (timeNode T m (k + 1)) -
          (timeStep T m)⁻¹ • ι (u₀ (timeNode T m (k + 1)) - u₀ (timeNode T m k))‖ ^ 2 :=
    (Finset.sum_nbij (· + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
        by have := Finset.mem_Icc.mp hj; dsimp; omega⟩)
      (fun k _ ↦ by rw [discreteBackwardDiff_def, Nat.add_sub_cancel, map_smul])).symm
  have hstep_le : ∑ k ∈ Finset.range m, ‖ut₀ (timeNode T m (k + 1)) -
          (timeStep T m)⁻¹ • ι (u₀ (timeNode T m (k + 1)) - u₀ (timeNode T m k))‖ ^ 2 ≤
      ∑ k ∈ Finset.range m,
        (timeStep T m / 3) * ∫ t in timeNode T m k..timeNode T m (k + 1), ‖utt₀ t‖ ^ 2 :=
    Finset.sum_le_sum fun k hk ↦ by
      have hk_lt : k < m := Finset.mem_range.mp hk
      simpa only [timeNode_sub_prev] using hu₀.norm_sub_backward_diff_sq_le
        (timeNode_mem_Icc hT.le hm hk_lt.le).1 (timeNode_lt_succ hT hm k)
        (timeNode_mem_Icc hT.le hm hk_lt).2
  rw [hreindex]
  refine hstep_le.trans_eq ?_
  rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals h_iv_int,
    timeNode_zero, timeNode_self hm]

/-- Explicit-constant reference-parameter POD error bound, controlling the time-averaged squared
$H$-error of the Backward Euler–Galerkin POD scheme at $\mu_0 \in \mathcal{P}$ by
`referencePodErrorConst` times the initial Ritz projection error, POD eigenvalue tail sum, and
squared time step. -/
theorem pod_reference_error_explicit {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Set ℝ} {ι : V →L[ℝ] H}
    {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H} {f : ℝ → H} {φ : V} {T : ℝ} {β κ L_F : ℝ → ℝ}
    {α : ℝ} (ha1 : IsBilinearCont P a β) (ha2 : IsBilinearCoercive P a κ)
    (hF1 : IsCrossSpaceLipschitz P F L_F) (hα : 0 < α) (h_emb : ∀ v : V, ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2)
    (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T)) {μ₀ : ℝ} (hμ₀ : μ₀ ∈ P)
    {u₀ : ℝ → V} {ut₀ utt₀ : ℝ → H} (hu₀ : IsRegularPdeSol ι (a μ₀) (F μ₀) f φ T u₀ ut₀ utt₀)
    {m : ℕ} (hm : 0 < m) (hstab : IsPodErrorStepStable κ L_F μ₀ T m)
    {σ : Fin (2 * m + 1) → ℝ} {a_eig : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem (podSnapshot T m u₀) σ a_eig)
    (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim (podSnapshot T m u₀)) {U₀ : ℕ → V}
    (hU₀ : IsPodGalerkinScheme ι (a μ₀) (F μ₀) f φ T m
      (podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ) U₀) :
    (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (u₀ (timeNode T m k) - U₀ k)‖ ^ 2 ≤
      referencePodErrorConst β κ L_F μ₀ α T utt₀ *
        (‖ι (φ - ritzProj (ha2.isCoercive hμ₀)
            (podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ) φ)‖ ^ 2 +
          podTailEnergy (podSnapshot T m u₀) σ ℓ + timeStep T m ^ 2) := by
  let y := podSnapshot T m u₀; let W := podSpace y σ a_eig ℓ hℓ
  let P_ℓ := ritzProj (ha2.isCoercive hμ₀) W
  let Δt : ℝ := timeStep T m; let β₀ : ℝ := β μ₀; let κ₀ : ℝ := κ μ₀; let L₀ : ℝ := L_F μ₀
  let C₃ : ℝ := 2 * (1 + L₀ + L₀ ^ 2 / (2 * κ₀))
  let u_grid : ℕ → V := fun i ↦ u₀ (timeNode T m i)
  let ϱ : ℕ → V := fun i ↦ u_grid i - P_ℓ (u_grid i)
  let ϑ : ℕ → V := fun i ↦ P_ℓ (u_grid i) - U₀ i
  let w_err : ℕ → H := fun j ↦ ut₀ (timeNode T m j) - ι (discreteBackwardDiff Δt u_grid j)
  let η_err : ℕ → V := fun j ↦
    discreteBackwardDiff Δt u_grid j - P_ℓ (discreteBackwardDiff Δt u_grid j)
  let v_err : ℕ → H := fun j ↦ ut₀ (timeNode T m j) - ι (P_ℓ (discreteBackwardDiff Δt u_grid j))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hΔt_pos : 0 < Δt := timeStep_pos hT hm
  have hβ₀_pos : 0 < β₀ := ha1.pos hμ₀
  have hκ₀_pos : 0 < κ₀ := ha2.pos hμ₀
  have hL₀_nn : 0 ≤ L₀ := hF1.nonneg hμ₀
  have hC₃_nn : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  have hsplit_avg : (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (u_grid k - U₀ k)‖ ^ 2 ≤
      2 * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (ϑ k)‖ ^ 2) +
        2 * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (ϱ k)‖ ^ 2) := by
    have hsum : ∑ k ∈ Finset.Icc 1 m, ‖ι (u_grid k - U₀ k)‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 m, (2 * ‖ι (ϑ k)‖ ^ 2 + 2 * ‖ι (ϱ k)‖ ^ 2) :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [show ι (u_grid k - U₀ k) = ι (ϑ k) + ι (ϱ k) by
          rw [← map_add]; congr 1; dsimp only [ϑ, ϱ]; abel]
        exact norm_add_sq_le_two_mul_sq_add _ _
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hmul; linarith
  have hϱ_V_avg : (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ϱ k‖ ^ 2 ≤
      3 * (β₀ / κ₀) ^ 2 * podTailEnergy y σ ℓ := by
    have hsub : Finset.Icc 1 m ⊆ Finset.range (m + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
    have hsum_le : ∑ k ∈ Finset.Icc 1 m, ‖ϱ k‖ ^ 2 ≤ ∑ k ∈ Finset.range (m + 1), ‖ϱ k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hm_pos.le)).trans
      (pod_ritz_solution_error (ha2.isCoercive hμ₀) hβ₀_pos.le hκ₀_pos (ha1.bound hμ₀)
        (ha2.coercive hμ₀) T hm u₀ heig ℓ hℓ)
  have hϱ_H_bound : 2 * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (ϱ k)‖ ^ 2) ≤
      6 * α * (β₀ / κ₀) ^ 2 * podTailEnergy y σ ℓ := by
    have hemb_sum : ∑ k ∈ Finset.Icc 1 m, ‖ι (ϱ k)‖ ^ 2 ≤
        α * ∑ k ∈ Finset.Icc 1 m, ‖ϱ k‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ h_emb (ϱ k)
    calc 2 * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (ϱ k)‖ ^ 2)
        ≤ 2 * ((m : ℝ)⁻¹ * (α * ∑ k ∈ Finset.Icc 1 m, ‖ϱ k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hemb_sum (inv_nonneg.mpr hm_pos.le)) zero_le_two
      _ = 2 * α * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ϱ k‖ ^ 2) := by ring
      _ ≤ 2 * α * (3 * (β₀ / κ₀) ^ 2 * podTailEnergy y σ ℓ) :=
          mul_le_mul_of_nonneg_left hϱ_V_avg (by positivity)
      _ = 6 * α * (β₀ / κ₀) ^ 2 * podTailEnergy y σ ℓ := by ring
  have hη_V_avg : (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, ‖η_err j‖ ^ 2 ≤
      3 * (β₀ / κ₀) ^ 2 * podTailEnergy y σ ℓ :=
    pod_ritz_derivative_error (ha2.isCoercive hμ₀) hβ₀_pos.le hκ₀_pos (ha1.bound hμ₀)
      (ha2.coercive hμ₀) T hm u₀ heig ℓ hℓ
  let R : ℝ := 1 + C₃ * Δt
  let b_seq : ℕ → ℝ := fun j ↦ Δt * (‖v_err j‖ ^ 2 + L₀ * ‖ϱ j‖ ^ 2)
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [mul_nonneg hC₃_nn hΔt_pos.le]
  have hRm_exp : R ^ m ≤ Real.exp (C₃ * T) := by
    have hle_exp : R ≤ Real.exp (C₃ * Δt) := by
      dsimp only [R]; linarith [Real.add_one_le_exp (C₃ * Δt)]
    calc R ^ m ≤ (Real.exp (C₃ * Δt)) ^ m := pow_le_pow_left₀ (zero_le_one.trans hR1) hle_exp m
      _ = Real.exp ((m : ℝ) * (C₃ * Δt)) := (Real.exp_nat_mul (C₃ * Δt) m).symm
      _ = Real.exp (C₃ * T) := by
          rw [show (m : ℝ) * (C₃ * Δt) = C₃ * ((m : ℝ) * Δt) by ring, natCast_mul_timeStep hm]
  have hϑ_init : ‖ι (ϑ 0)‖ ^ 2 ≤ ‖ι (φ - P_ℓ φ)‖ ^ 2 :=
    initial_theta_bound (ha2.isCoercive hμ₀) W hu₀ hU₀
  have hϑ_pointwise : ∀ k ∈ Finset.Icc 1 m, ‖ι (ϑ k)‖ ^ 2 ≤ Real.exp (C₃ * T) *
      (‖ι (φ - P_ℓ φ)‖ ^ 2 + Δt * ∑ j ∈ Finset.Icc 1 m, (‖v_err j‖ ^ 2 + L₀ * ‖ϱ j‖ ^ 2)) := by
    have hgron := discrete_gronwall_uniform (a := fun i ↦ ‖ι (ϑ i)‖ ^ 2) (b := b_seq) hR1
      (sq_nonneg _) (fun j _ ↦ by dsimp only [b_seq]; positivity)
      (fun k hk ↦ theta_step_recursion ha2 hF1 hT hf hμ₀ hu₀ hm hstab W hU₀ hk)
    intro k hk
    have htot_nn : 0 ≤ ‖ι (φ - P_ℓ φ)‖ ^ 2 + ∑ j ∈ Finset.Icc 1 m, b_seq j :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ ↦ by dsimp only [b_seq]; positivity)
    calc ‖ι (ϑ k)‖ ^ 2
        ≤ R ^ m * (‖ι (ϑ 0)‖ ^ 2 + ∑ j ∈ Finset.Icc 1 m, b_seq j) :=
          hgron k (Finset.mem_Icc.mp hk).2
      _ ≤ R ^ m * (‖ι (φ - P_ℓ φ)‖ ^ 2 + ∑ j ∈ Finset.Icc 1 m, b_seq j) :=
          mul_le_mul_of_nonneg_left (add_le_add hϑ_init le_rfl)
            (pow_nonneg (zero_le_one.trans hR1) m)
      _ ≤ Real.exp (C₃ * T) * (‖ι (φ - P_ℓ φ)‖ ^ 2 + ∑ j ∈ Finset.Icc 1 m, b_seq j) :=
          mul_le_mul_of_nonneg_right hRm_exp htot_nn
      _ = Real.exp (C₃ * T) * (‖ι (φ - P_ℓ φ)‖ ^ 2 +
            Δt * ∑ j ∈ Finset.Icc 1 m, (‖v_err j‖ ^ 2 + L₀ * ‖ϱ j‖ ^ 2)) := by
          dsimp only [b_seq]; rw [← Finset.mul_sum]
  have hv_sum_le : Δt * ∑ j ∈ Finset.Icc 1 m, (‖v_err j‖ ^ 2 + L₀ * ‖ϱ j‖ ^ 2) ≤
      ((2 / 3 : ℝ) * ∫ t in (0 : ℝ)..T, ‖utt₀ t‖ ^ 2) * Δt ^ 2 +
        3 * (β₀ / κ₀) ^ 2 * T * (2 * α + L₀) * podTailEnergy y σ ℓ := by
    have hv_split : ∀ j ∈ Finset.Icc 1 m, ‖v_err j‖ ^ 2 + L₀ * ‖ϱ j‖ ^ 2 ≤
        2 * ‖w_err j‖ ^ 2 + 2 * α * ‖η_err j‖ ^ 2 + L₀ * ‖ϱ j‖ ^ 2 := fun j _ ↦ by
      have hv_eq : v_err j = w_err j + ι (η_err j) := by
        dsimp only [v_err, w_err, η_err]; rw [map_sub]; abel
      have h1 : ‖v_err j‖ ^ 2 ≤ 2 * ‖w_err j‖ ^ 2 + 2 * ‖ι (η_err j)‖ ^ 2 := by
        rw [hv_eq]; exact norm_add_sq_le_two_mul_sq_add _ _
      linarith [h_emb (η_err j)]
    have hsum1 : Δt * ∑ j ∈ Finset.Icc 1 m, (‖v_err j‖ ^ 2 + L₀ * ‖ϱ j‖ ^ 2) ≤
        Δt * (2 * ∑ j ∈ Finset.Icc 1 m, ‖w_err j‖ ^ 2 +
          2 * α * ∑ j ∈ Finset.Icc 1 m, ‖η_err j‖ ^ 2 +
          L₀ * ∑ j ∈ Finset.Icc 1 m, ‖ϱ j‖ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hv_split).trans_eq ?_) hΔt_pos.le
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
    have hΔt_eq : Δt = T * (m : ℝ)⁻¹ := by
      have hm_dt := natCast_mul_timeStep (T := T) hm
      calc Δt = (m : ℝ)⁻¹ * ((m : ℝ) * Δt) := by
            rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
        _ = T * (m : ℝ)⁻¹ := by rw [hm_dt, mul_comm]
    have hw_term : Δt * (2 * ∑ j ∈ Finset.Icc 1 m, ‖w_err j‖ ^ 2) ≤
        ((2 / 3 : ℝ) * ∫ t in (0 : ℝ)..T, ‖utt₀ t‖ ^ 2) * Δt ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (sum_time_discretization_error_le hT hm hu₀)
        (by positivity : 0 ≤ 2 * Δt)]
    have hη_term : Δt * (2 * α * ∑ j ∈ Finset.Icc 1 m, ‖η_err j‖ ^ 2) ≤
        6 * α * T * (β₀ / κ₀) ^ 2 * podTailEnergy y σ ℓ := by
      rw [show Δt * (2 * α * ∑ j ∈ Finset.Icc 1 m, ‖η_err j‖ ^ 2) =
        2 * α * T * ((m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, ‖η_err j‖ ^ 2) by rw [hΔt_eq]; ring]
      exact (mul_le_mul_of_nonneg_left hη_V_avg (by positivity)).trans_eq (by ring)
    have hϱ_term : Δt * (L₀ * ∑ j ∈ Finset.Icc 1 m, ‖ϱ j‖ ^ 2) ≤
        3 * L₀ * T * (β₀ / κ₀) ^ 2 * podTailEnergy y σ ℓ := by
      rw [show Δt * (L₀ * ∑ j ∈ Finset.Icc 1 m, ‖ϱ j‖ ^ 2) =
        L₀ * T * ((m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, ‖ϱ j‖ ^ 2) by rw [hΔt_eq]; ring]
      exact (mul_le_mul_of_nonneg_left hϱ_V_avg (by positivity)).trans_eq (by ring)
    linarith
  have hϑ_avg : (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (ϑ k)‖ ^ 2 ≤
      Real.exp (C₃ * T) * (‖ι (φ - P_ℓ φ)‖ ^ 2 +
        ((2 / 3 : ℝ) * ∫ t in (0 : ℝ)..T, ‖utt₀ t‖ ^ 2) * Δt ^ 2 +
        3 * (β₀ / κ₀) ^ 2 * T * (2 * α + L₀) * podTailEnergy y σ ℓ) := by
    let B_const : ℝ := Real.exp (C₃ * T) *
      (‖ι (φ - P_ℓ φ)‖ ^ 2 + Δt * ∑ j ∈ Finset.Icc 1 m, (‖v_err j‖ ^ 2 + L₀ * ‖ϱ j‖ ^ 2))
    have hs : ∑ k ∈ Finset.Icc 1 m, ‖ι (ϑ k)‖ ^ 2 ≤ (m : ℝ) * B_const := by
      refine (Finset.sum_le_sum hϑ_pointwise).trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hsum_const : (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (ϑ k)‖ ^ 2 ≤ B_const :=
      (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hm_pos.le)).trans_eq
        (by rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul])
    exact hsum_const.trans (by
      dsimp only [B_const]
      linarith [mul_le_mul_of_nonneg_left hv_sum_le (Real.exp_pos (C₃ * T)).le])
  let c₁ : ℝ := 2 * Real.exp (C₃ * T)
  let c₂ : ℝ := 6 * (β₀ / κ₀) ^ 2 * (α + Real.exp (C₃ * T) * T * (2 * α + L₀))
  let c₃ : ℝ := (4 / 3 : ℝ) * Real.exp (C₃ * T) * ∫ t in (0 : ℝ)..T, ‖utt₀ t‖ ^ 2
  let C_tilde : ℝ := referencePodErrorConst β κ L_F μ₀ α T utt₀
  have hcombined : (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (u_grid k - U₀ k)‖ ^ 2 ≤
      c₁ * ‖ι (φ - P_ℓ φ)‖ ^ 2 + c₂ * podTailEnergy y σ ℓ + c₃ * Δt ^ 2 := by
    dsimp only [c₁, c₂, c₃]; linarith
  have hc₁_le : c₁ ≤ C_tilde := le_max_left c₁ (max c₂ c₃)
  have hc₂_le : c₂ ≤ C_tilde := (le_max_left c₂ c₃).trans (le_max_right c₁ _)
  have hc₃_le : c₃ ≤ C_tilde := (le_max_right c₂ c₃).trans (le_max_right c₁ _)
  have hσ_nonneg := ((ReducedOrder.isCorrelationEigenSystem_def _ _ _).mp heig).2.1
  have htail_nn : 0 ≤ podTailEnergy y σ ℓ := podTailEnergy_nonneg y hσ_nonneg ℓ
  calc (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (u_grid k - U₀ k)‖ ^ 2
      ≤ c₁ * ‖ι (φ - P_ℓ φ)‖ ^ 2 + c₂ * podTailEnergy y σ ℓ + c₃ * Δt ^ 2 := hcombined
    _ ≤ C_tilde * ‖ι (φ - P_ℓ φ)‖ ^ 2 + C_tilde * podTailEnergy y σ ℓ + C_tilde * Δt ^ 2 :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc₁_le (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hc₂_le htail_nn))
          (mul_le_mul_of_nonneg_right hc₃_le (sq_nonneg _))
    _ = C_tilde * (‖ι (φ - P_ℓ φ)‖ ^ 2 + podTailEnergy y σ ℓ + Δt ^ 2) := by ring

/-- Reference-parameter POD approximation error estimate: for any reference parameter
$\mu_0 \in \mathcal{P}$ and regular reference solution $u_0$, there exists $\widetilde{C} > 0$,
independent of the temporal step count $m$ and the POD dimension $\ell$, controlling the
time-averaged squared $H$-error of the reference POD Backward Euler–Galerkin scheme. -/
theorem pod_reference_error {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Set ℝ} {ι : V →L[ℝ] H}
    {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H} {f : ℝ → H} {φ : V} {T : ℝ} {β κ L_F : ℝ → ℝ}
    {α : ℝ} (ha1 : IsBilinearCont P a β) (ha2 : IsBilinearCoercive P a κ)
    (hF1 : IsCrossSpaceLipschitz P F L_F) (hα : 0 < α) (h_emb : ∀ v : V, ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2)
    (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T)) {μ₀ : ℝ} (hμ₀ : μ₀ ∈ P)
    {u₀ : ℝ → V} {ut₀ utt₀ : ℝ → H} (hu₀ : IsRegularPdeSol ι (a μ₀) (F μ₀) f φ T u₀ ut₀ utt₀) :
    ∃ C_tilde > 0, ∀ (m : ℕ), 0 < m → IsPodErrorStepStable κ L_F μ₀ T m →
      ∀ (σ : Fin (2 * m + 1) → ℝ) (a_eig : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ),
        ReducedOrder.IsCorrelationEigenSystem (podSnapshot T m u₀) σ a_eig →
      ∀ (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim (podSnapshot T m u₀)) (U₀ : ℕ → V),
        IsPodGalerkinScheme ι (a μ₀) (F μ₀) f φ T m
          (podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ) U₀ →
        (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (u₀ (timeNode T m k) - U₀ k)‖ ^ 2 ≤
          C_tilde * (‖ι (φ - ritzProj (ha2.isCoercive hμ₀)
              (podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ) φ)‖ ^ 2 +
            podTailEnergy (podSnapshot T m u₀) σ ℓ + timeStep T m ^ 2) :=
  ⟨referencePodErrorConst β κ L_F μ₀ α T utt₀, referencePodErrorConst_pos β κ L_F μ₀ α T utt₀,
    fun _ hm hstab _ _ heig ℓ hℓ _ hU₀ ↦
      pod_reference_error_explicit ha1 ha2 hF1 hα h_emb hT hf hμ₀ hu₀ hm hstab heig ℓ hℓ hU₀⟩

end ReferencePodError

/-! ### Main Parametric POD Reduced-Order Model Error Bound -/

section MainParametricError

/-- Explicit-constant parametric POD reduced-order model error estimate, bounding the root-mean-
square $H$-error at any query parameter $\mu_1 \in \mathcal{P}$ computed in the POD space
constructed at $\mu_0 \in \mathcal{P}$ via `referencePodErrorConst` and `sensitivityConst`. -/
theorem pod_parametric_error_explicit {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Set ℝ} {ι : V →L[ℝ] H}
    {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H} {f : ℝ → H} {φ : V} {T : ℝ}
    {β κ L_F ωa ωF : ℝ → ℝ} {α : ℝ} (hP_cpt : IsCompact P) (ha1 : IsBilinearCont P a β)
    (ha2 : IsBilinearCoercive P a κ) (ha3 : IsBilinearParamCont P a ωa)
    (hF1 : IsCrossSpaceLipschitz P F L_F) (hF2 : IsNonlinearParamCont P F ωF)
    (hα : 0 < α) (h_emb : ∀ v : V, ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2)
    (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T)) {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ P) (hμ₁ : μ₁ ∈ P)
    {u₀ u₁ : ℝ → V} {ut₀ ut₁ utt₀ utt₁ : ℝ → H}
    (hu₀ : IsRegularPdeSol ι (a μ₀) (F μ₀) f φ T u₀ ut₀ utt₀)
    (hu₁ : IsRegularPdeSol ι (a μ₁) (F μ₁) f φ T u₁ ut₁ utt₁)
    {m : ℕ} (hm : 0 < m) (hstab : IsTimeStepStable P κ L_F μ₀ T m)
    {σ : Fin (2 * m + 1) → ℝ} {a_eig : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ}
    (heig : ReducedOrder.IsCorrelationEigenSystem (podSnapshot T m u₀) σ a_eig)
    (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim (podSnapshot T m u₀)) {U₀ U₁ : ℕ → V}
    (hU₀ : IsPodGalerkinScheme ι (a μ₀) (F μ₀) f φ T m
      (podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ) U₀)
    (hU₁ : IsPodGalerkinScheme ι (a μ₁) (F μ₁) f φ T m
      (podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ) U₁) :
    Real.sqrt ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (u₁ (timeNode T m k) - U₁ k)‖ ^ 2) ≤
      Real.sqrt (referencePodErrorConst β κ L_F μ₀ α T utt₀) *
          Real.sqrt (‖ι (φ - ritzProj (ha2.isCoercive hμ₀)
              (podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ) φ)‖ ^ 2 +
            podTailEnergy (podSnapshot T m u₀) σ ℓ + timeStep T m ^ 2) +
        sensitivityConst P ι F f φ T κ L_F α * combinedModulus ωa ωF |μ₁ - μ₀| := by
  let W := podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ
  have hsens := pod_parametric_sensitivity_explicit hP_cpt ha2 ha3 hF1 hF2 hα h_emb hT hf
    hm hstab.sensitivity W hμ₀ hμ₁ hu₀ hu₁ hU₀ hU₁
  have href := pod_reference_error_explicit ha1 ha2 hF1 hα h_emb hT hf hμ₀ hu₀
    hm hstab.podError heig ℓ hℓ hU₀
  have hC_nn : 0 ≤ referencePodErrorConst β κ L_F μ₀ α T utt₀ :=
    (referencePodErrorConst_pos β κ L_F μ₀ α T utt₀).le
  have hsqrt_ref :
      Real.sqrt ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (u₀ (timeNode T m k) - U₀ k)‖ ^ 2) ≤
        Real.sqrt (referencePodErrorConst β κ L_F μ₀ α T utt₀) *
          Real.sqrt (‖ι (φ - ritzProj (ha2.isCoercive hμ₀) W φ)‖ ^ 2 +
            podTailEnergy (podSnapshot T m u₀) σ ℓ + timeStep T m ^ 2) :=
    (Real.sqrt_le_sqrt href).trans_eq (Real.sqrt_mul hC_nn _)
  linarith

/-- Total parametric POD reduced-order model error estimate, with $\widehat{C} > 0$ independent of
$\mu_0, \mu_1, m, \ell$ and $\widetilde{C} > 0$ depending on $\mu_0$ and the reference trajectory
$u_0$ while independent of $\mu_1, m, \ell$. -/
theorem pod_parametric_error {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Set ℝ} {ι : V →L[ℝ] H}
    {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H} {f : ℝ → H} {φ : V} {T : ℝ}
    {β κ L_F ωa ωF : ℝ → ℝ} {α : ℝ} (hP_cpt : IsCompact P) (hP_ne : P.Nonempty)
    (ha1 : IsBilinearCont P a β) (ha2 : IsBilinearCoercive P a κ)
    (ha3 : IsBilinearParamCont P a ωa) (hF1 : IsCrossSpaceLipschitz P F L_F)
    (hF2 : IsNonlinearParamCont P F ωF) (hα : 0 < α) (h_emb : ∀ v : V, ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2)
    (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T)) :
    ∃ C_hat > 0, ∀ (μ₀ : ℝ) (hμ₀ : μ₀ ∈ P) (u₀ : ℝ → V) (ut₀ utt₀ : ℝ → H),
      IsRegularPdeSol ι (a μ₀) (F μ₀) f φ T u₀ ut₀ utt₀ →
      ∃ C_tilde > 0, ∀ (μ₁ : ℝ), μ₁ ∈ P → ∀ (u₁ : ℝ → V) (ut₁ utt₁ : ℝ → H),
        IsRegularPdeSol ι (a μ₁) (F μ₁) f φ T u₁ ut₁ utt₁ →
        ∀ (m : ℕ), 0 < m → IsTimeStepStable P κ L_F μ₀ T m →
        ∀ (σ : Fin (2 * m + 1) → ℝ) (a_eig : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ),
          ReducedOrder.IsCorrelationEigenSystem (podSnapshot T m u₀) σ a_eig →
        ∀ (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim (podSnapshot T m u₀)) (U₀ U₁ : ℕ → V),
          IsPodGalerkinScheme ι (a μ₀) (F μ₀) f φ T m
            (podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ) U₀ →
          IsPodGalerkinScheme ι (a μ₁) (F μ₁) f φ T m
            (podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ) U₁ →
          Real.sqrt ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (u₁ (timeNode T m k) - U₁ k)‖ ^ 2) ≤
            Real.sqrt C_tilde * Real.sqrt (‖ι (φ - ritzProj (ha2.isCoercive hμ₀)
                (podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ) φ)‖ ^ 2 +
              podTailEnergy (podSnapshot T m u₀) σ ℓ + timeStep T m ^ 2) +
            C_hat * combinedModulus ωa ωF |μ₁ - μ₀| :=
  ⟨sensitivityConst P ι F f φ T κ L_F α,
    sensitivityConst_pos ι F f φ L_F hP_cpt hP_ne ha2.continuousOn (fun _ h ↦ ha2.pos h) hα.le hT,
    fun μ₀ hμ₀ _ _ utt₀ hu₀ ↦ ⟨referencePodErrorConst β κ L_F μ₀ α T utt₀,
      referencePodErrorConst_pos β κ L_F μ₀ α T utt₀,
      fun _ hμ₁ _ _ _ hu₁ _ hm hstab _ _ heig ℓ hℓ _ _ hU₀ hU₁ ↦
        pod_parametric_error_explicit hP_cpt ha1 ha2 ha3 hF1 hF2 hα h_emb hT hf
          hμ₀ hμ₁ hu₀ hu₁ hm hstab heig ℓ hℓ hU₀ hU₁⟩⟩

end MainParametricError

/-! ### Concrete Joint Instantiation on Infinite-Dimensional Periodic Sobolev Spaces -/

section JointSobolevWitness

local instance instFactOnePosMainError : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def wavevec10 : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0

private lemma zero_ne_wavevec10 : (0 : Fin 2 → ℤ) ≠ wavevec10 := fun h ↦ by
  have h0 := congrFun h 0; simp [wavevec10] at h0

private def cosCoeffs10 : (Fin 2 → ℤ) → ℝ :=
  fun k ↦ if k = wavevec10 ∨ k = -wavevec10 then 1 / 2 else 0

private lemma cosCoeffs10_even (k : Fin 2 → ℤ) : cosCoeffs10 (-k) = cosCoeffs10 k := by
  have h1 : -k = wavevec10 ↔ k = -wavevec10 :=
    ⟨fun h ↦ by rw [← h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
  simp only [cosCoeffs10, h1, neg_inj, or_comm]

private lemma summable_cosCoeffs10_one : Summable fun k : Fin 2 → ℤ ↦
    (1 + UnitAddTorus.periodicFreqSq 1 k) ^ 1 * (cosCoeffs10 k ^ 2 + (0 : ℝ) ^ 2) := by
  refine summable_of_ne_finset_zero (s := {wavevec10, -wavevec10}) fun k hk ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk; simp [cosCoeffs10, hk]

private def periodicCosMode10Raw : UnitAddTorus.PeriodicSobolev 2 1 1 :=
  UnitAddTorus.PeriodicSobolev.ofRealFourierCoeffs cosCoeffs10 (fun _ ↦ 0)
    cosCoeffs10_even (fun _ ↦ by simp) summable_cosCoeffs10_one

private lemma isPeriodicZeroMean_periodicCosMode10Raw :
    UnitAddTorus.IsPeriodicZeroMean
      (UnitAddTorus.PeriodicSobolev.toL2 periodicCosMode10Raw) := by
  rw [UnitAddTorus.isPeriodicZeroMean_iff, UnitAddTorus.PeriodicSobolev.toL2_apply]
  change UnitAddTorus.torusCosCoeff
    (UnitAddTorus.PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val 0 = 0
  rw [UnitAddTorus.PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
  have hneg : (0 : Fin 2 → ℤ) ≠ -wavevec10 := fun h ↦
    zero_ne_wavevec10 (by simpa using congrArg Neg.neg h)
  simp [cosCoeffs10, zero_ne_wavevec10, hneg]

private def periodicCosMode10 : PeriodicZeroMeanH1 :=
  ⟨periodicCosMode10Raw,
    (UnitAddTorus.mem_periodicZeroMeanSubspace_iff periodicCosMode10Raw).mpr
      isPeriodicZeroMean_periodicCosMode10Raw⟩

private lemma periodicCosMode10_ne_zero : periodicCosMode10 ≠ 0 := fun h0 ↦ by
  have hc := congrArg
    (fun w : PeriodicZeroMeanH1 ↦ UnitAddTorus.torusCosCoeff w.1.val wavevec10) h0
  have hval : UnitAddTorus.torusCosCoeff periodicCosMode10.1.val wavevec10 = 1 / 2 := by
    change UnitAddTorus.torusCosCoeff
      (UnitAddTorus.PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val wavevec10 = 1 / 2
    rw [UnitAddTorus.PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]; simp [cosCoeffs10]
  have hzero : UnitAddTorus.torusCosCoeff (0 : PeriodicZeroMeanH1).1.val wavevec10 = 0 := by
    rw [Submodule.coe_zero, UnitAddTorus.PeriodicSobolev.val_zero,
      UnitAddTorus.torusCosCoeff_zero_periodic zero_lt_one]
  linarith

private lemma inner_periodicGradL2_periodicCosMode10 (ψ : PeriodicZeroMeanH1) :
    ⟪UnitAddTorus.periodicGradL2 2 1 periodicCosMode10.1,
        UnitAddTorus.periodicGradL2 2 1 ψ.1⟫_ℝ =
      4 * Real.pi ^ 2 *
        ⟪periodicZeroMeanEmbedding periodicCosMode10, periodicZeroMeanEmbedding ψ⟫_ℝ := by
  rw [UnitAddTorus.inner_periodicGradL2_eq_periodicGradInner]
  have hinner_eq :
      ⟪periodicZeroMeanEmbedding periodicCosMode10, periodicZeroMeanEmbedding ψ⟫_ℝ =
        ⟪periodicCosMode10.1.val, ψ.1.val⟫_ℝ := by
    change ⟪(periodicZeroMeanEmbedding periodicCosMode10 :
        Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)),
      (periodicZeroMeanEmbedding ψ : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1))⟫_ℝ = _
    rw [coe_periodicZeroMeanEmbedding, coe_periodicZeroMeanEmbedding,
      UnitAddTorus.PeriodicSobolev.toL2_apply, UnitAddTorus.PeriodicSobolev.toL2_apply]
  rw [hinner_eq]
  have h1 := UnitAddTorus.hasSum_periodicGradInner periodicCosMode10.1 ψ.1
  have h2 := (UnitAddTorus.hasSum_inner_periodicBoxMeasure zero_lt_one
    periodicCosMode10.1.val ψ.1.val).mul_left (4 * Real.pi ^ 2)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  have hc : UnitAddTorus.torusCosCoeff periodicCosMode10.1.val k = cosCoeffs10 k := by
    change UnitAddTorus.torusCosCoeff
      (UnitAddTorus.PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k = cosCoeffs10 k
    rw [UnitAddTorus.PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
  have hs : UnitAddTorus.torusSinCoeff periodicCosMode10.1.val k = 0 := by
    change UnitAddTorus.torusSinCoeff
      (UnitAddTorus.PeriodicSobolev.ofRealFourierCoeffs _ _ _ _ _).val k = 0
    rw [UnitAddTorus.PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]
  have hfreq10 : UnitAddTorus.periodicFreqSq 1 wavevec10 = 4 * Real.pi ^ 2 := by
    rw [UnitAddTorus.periodicFreqSq_def, Fin.sum_univ_two]; simp [wavevec10]; ring
  rw [hc, hs]
  by_cases hk : k = wavevec10 ∨ k = -wavevec10
  · rcases hk with rfl | rfl
    · rw [hfreq10]; ring
    · rw [UnitAddTorus.periodicFreqSq_neg, hfreq10]; ring
  · simp [cosCoeffs10, hk]

private def periodicHeatBilin (μ : ℝ) : PeriodicZeroMeanH1 →L[ℝ] PeriodicZeroMeanH1 →L[ℝ] ℝ :=
  periodicAdvDiffBilin (fun _ _ ↦ 0) (fun _ ↦ continuous_const) id μ

private lemma periodicHeatBilin_apply (μ : ℝ) (φ ψ : PeriodicZeroMeanH1) :
    periodicHeatBilin μ φ ψ =
      μ * ⟪UnitAddTorus.periodicGradL2 2 1 φ.1, UnitAddTorus.periodicGradL2 2 1 ψ.1⟫_ℝ := by
  change periodicAdvDiffBilin (fun _ _ ↦ 0) (fun _ ↦ continuous_const) id μ φ ψ = _
  rw [periodicAdvDiffBilin_apply, id_eq]
  have hle := UnitAddTorus.norm_periodicTransportCLM_le
    (b := fun _ : UnitAddTorus (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2)))
    continuous_const (M := 0) (fun _ ↦ by simp) φ.1
  rw [zero_mul] at hle; rw [norm_le_zero_iff.mp hle, inner_zero_left, zero_add]

private def periodicHeatSol (μ t : ℝ) : PeriodicZeroMeanH1 :=
  Real.exp (-4 * Real.pi ^ 2 * μ * t) • periodicCosMode10

private lemma hasWeakLineDerivOn_smul_exp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (a b c r : ℝ) (v : F) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t : ℝ ↦ (c * Real.exp (r * t)) • v)
      (fun t : ℝ ↦ (c * r * Real.exp (r * t)) • v) 1 := by
  have hcont_u : Continuous (fun t : ℝ ↦ (c * Real.exp (r * t)) • v) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul
      continuous_const
  have hcont_du : Continuous (fun t : ℝ ↦ (c * r * Real.exp (r * t)) • v) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul
      continuous_const
  refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hcont_u.locallyIntegrable.locallyIntegrableOn (Ioo a b))
    (hcont_du.locallyIntegrable.locallyIntegrableOn (Ioo a b)) fun t _ ↦ ?_
  have hlin : HasDerivAt (fun s : ℝ ↦ r * s) r t := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul r
  have hd_scalar : HasDerivAt (fun s : ℝ ↦ c * Real.exp (r * s))
      (c * r * Real.exp (r * t)) t := by
    simpa only [mul_assoc, mul_comm r (Real.exp (r * t))] using hlin.exp.const_mul c
  simpa using (hd_scalar.smul_const v).hasFDerivAt.hasLineDerivAt (1 : ℝ)

private lemma isRegularPdeSol_periodicHeatSol (μ T : ℝ) :
    let r : ℝ := -4 * Real.pi ^ 2 * μ
    let ut : ℝ → PeriodicZeroMeanL2 :=
      fun t ↦ (r * Real.exp (r * t)) • periodicZeroMeanEmbedding periodicCosMode10
    let utt : ℝ → PeriodicZeroMeanL2 :=
      fun t ↦ (r ^ 2 * Real.exp (r * t)) • periodicZeroMeanEmbedding periodicCosMode10
    IsRegularPdeSol periodicZeroMeanEmbedding (periodicHeatBilin μ) (fun _ ↦ 0) (fun _ ↦ 0)
      periodicCosMode10 T (periodicHeatSol μ) ut utt := by
  intro r ut utt
  rw [isRegularPdeSol_iff]
  have hu_cont : Continuous (periodicHeatSol μ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
  have hut_cont : Continuous ut :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul
      continuous_const
  have hutt_cont : Continuous utt :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul
      continuous_const
  refine ⟨hu_cont.continuousOn, by simp [periodicHeatSol], hut_cont.continuousOn,
    continuousOn_memLp_two_Ioo hutt_cont.continuousOn, ?_, ?_, ?_⟩
  · have hw := hasWeakLineDerivOn_smul_exp 0 T 1 r (periodicZeroMeanEmbedding periodicCosMode10)
    have hfn1 : (fun t : ℝ ↦ (1 * Real.exp (r * t)) •
        periodicZeroMeanEmbedding periodicCosMode10) =
        fun t ↦ periodicZeroMeanEmbedding (periodicHeatSol μ t) := by
      funext t; simp [periodicHeatSol, r, map_smul]
    have hfn2 : (fun t : ℝ ↦ (1 * r * Real.exp (r * t)) •
        periodicZeroMeanEmbedding periodicCosMode10) = ut := by funext t; simp [ut]
    rwa [hfn1, hfn2] at hw
  · have hw := hasWeakLineDerivOn_smul_exp 0 T r r (periodicZeroMeanEmbedding periodicCosMode10)
    have hfn : (fun t : ℝ ↦ (r * r * Real.exp (r * t)) •
        periodicZeroMeanEmbedding periodicCosMode10) = utt := by
      funext t; dsimp only [utt]; rw [sq]
    rwa [hfn] at hw
  · intro ψ
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [ut, periodicHeatSol, real_inner_smul_left, map_smul, smul_apply, smul_eq_mul,
      periodicHeatBilin_apply, inner_periodicGradL2_periodicCosMode10, inner_zero_left, add_zero]
    dsimp only [r]; ring

/-- Concrete non-degenerate PDE instantiation simultaneously inhabiting all hypotheses of
`pod_parametric_error` on the infinite-dimensional periodic Sobolev spaces
$V = \dot{H}^1_{\mathrm{per}}([0, 1]^2)$ and $H = L_0^2([0, 1]^2)$ with distinct parameters
$\mu_0 = 1 \ne \mu_1 = 2$ in $\mathcal{P} = [1, 2]$, non-zero initial datum
$\varphi(x, y) = \cos(2\pi x) \ne 0$, non-stationary parameter-dependent exact regular PDE
solutions $u_\mu(t) = e^{-4\pi^2 \mu t}\varphi$, stable discretization $m = 2$, Sirovich
correlation eigensystem, positive reduced dimension $1 \le \ell \le \dim\mathrm{span}$, and
Backward Euler–Galerkin reduced trajectories $U_0, U_1$ constructed via `podGalerkinSol`. -/
theorem exists_joint_main_theorem_witness :
    ∃ (P : Set ℝ) (a : ℝ → PeriodicZeroMeanH1 →L[ℝ] PeriodicZeroMeanH1 →L[ℝ] ℝ)
      (F : ℝ → PeriodicZeroMeanH1 → PeriodicZeroMeanL2) (f : ℝ → PeriodicZeroMeanL2)
      (φ : PeriodicZeroMeanH1) (T : ℝ) (β κ L_F ωa ωF : ℝ → ℝ) (α : ℝ)
      (ha2 : IsBilinearCoercive P a κ) (μ₀ μ₁ : ℝ) (hμ₀ : μ₀ ∈ P)
      (u₀ u₁ : ℝ → PeriodicZeroMeanH1) (ut₀ ut₁ utt₀ utt₁ : ℝ → PeriodicZeroMeanL2)
      (m : ℕ) (σ : Fin (2 * m + 1) → ℝ) (a_eig : Fin (2 * m + 1) → Fin (2 * m + 1) → ℝ)
      (ℓ : ℕ) (hℓ : ℓ ≤ snapshotSpanDim (podSnapshot T m u₀)) (U₀ U₁ : ℕ → PeriodicZeroMeanH1),
      IsCompact P ∧ P.Nonempty ∧ IsBilinearCont P a β ∧ IsBilinearParamCont P a ωa ∧
      IsCrossSpaceLipschitz P F L_F ∧ IsNonlinearParamCont P F ωF ∧
      0 < α ∧ (∀ v : PeriodicZeroMeanH1, ‖periodicZeroMeanEmbedding v‖ ^ 2 ≤ α * ‖v‖ ^ 2) ∧
      0 < T ∧ ContinuousOn f (Icc 0 T) ∧
      μ₁ ∈ P ∧ μ₀ ≠ μ₁ ∧ φ ≠ 0 ∧ u₀ T ≠ u₀ 0 ∧ u₀ T ≠ u₁ T ∧
      IsRegularPdeSol periodicZeroMeanEmbedding (a μ₀) (F μ₀) f φ T u₀ ut₀ utt₀ ∧
      IsRegularPdeSol periodicZeroMeanEmbedding (a μ₁) (F μ₁) f φ T u₁ ut₁ utt₁ ∧
      2 ≤ m ∧ IsTimeStepStable P κ L_F μ₀ T m ∧
      ReducedOrder.IsCorrelationEigenSystem (podSnapshot T m u₀) σ a_eig ∧ 1 ≤ ℓ ∧
      IsPodGalerkinScheme periodicZeroMeanEmbedding (a μ₀) (F μ₀) f φ T m
        (podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ) U₀ ∧
      IsPodGalerkinScheme periodicZeroMeanEmbedding (a μ₁) (F μ₁) f φ T m
        (podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ) U₁ ∧
      Real.sqrt ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m,
          ‖periodicZeroMeanEmbedding (u₁ (timeNode T m k) - U₁ k)‖ ^ 2) ≤
        Real.sqrt (referencePodErrorConst β κ L_F μ₀ α T utt₀) *
            Real.sqrt (‖periodicZeroMeanEmbedding (φ - ritzProj (ha2.isCoercive hμ₀)
                (podSpace (podSnapshot T m u₀) σ a_eig ℓ hℓ) φ)‖ ^ 2 +
              podTailEnergy (podSnapshot T m u₀) σ ℓ + timeStep T m ^ 2) +
          sensitivityConst P periodicZeroMeanEmbedding F f φ T κ L_F α *
            combinedModulus ωa ωF |μ₁ - μ₀| := by
  let P : Set ℝ := Icc (1 : ℝ) 2
  let a : ℝ → PeriodicZeroMeanH1 →L[ℝ] PeriodicZeroMeanH1 →L[ℝ] ℝ := periodicHeatBilin
  let F : ℝ → PeriodicZeroMeanH1 → PeriodicZeroMeanL2 := fun _ _ ↦ 0
  let f : ℝ → PeriodicZeroMeanL2 := fun _ ↦ 0
  let φ : PeriodicZeroMeanH1 := periodicCosMode10
  let T : ℝ := 1
  let β : ℝ → ℝ := fun μ ↦ 0 + μ
  let κ : ℝ → ℝ := fun μ ↦ μ / ((2 * Real.pi) ^ (-2 : ℤ) + 1)
  let L_F : ℝ → ℝ := fun _ ↦ 0
  let ωa : ℝ → ℝ := lipschitzModulus 1
  let ωF : ℝ → ℝ := fun _ ↦ 0
  let α : ℝ := 1
  have hP_cpt : IsCompact P := isCompact_Icc
  have hP_ne : P.Nonempty := ⟨1, by norm_num [P]⟩
  have hμ₀ : (1 : ℝ) ∈ P := by norm_num [P]
  have hμ₁ : (2 : ℝ) ∈ P := by norm_num [P]
  have ha1 : IsBilinearCont P a β :=
    isBilinearCont_periodicAdvDiffBilin (fun _ ↦ continuous_const) continuousOn_const
      continuousOn_id (fun _ _ _ ↦ by simp) (fun _ hμ ↦ lt_of_lt_of_le zero_lt_one hμ.1)
  have ha2 : IsBilinearCoercive P a κ :=
    isBilinearCoercive_periodicAdvDiffBilin (fun _ ↦ continuous_const)
      (fun _ _ ↦ contDiff_const) (fun _ _ x ↦ by simp [fderiv_const_apply])
      continuousOn_id (fun _ hμ ↦ lt_of_lt_of_le zero_lt_one hμ.1)
  have ha3 : IsBilinearParamCont P a ωa :=
    isBilinearParamCont_periodicAdvDiffBilin (fun _ ↦ continuous_const)
      (isContinuityModulus_lipschitzModulus zero_le_one)
      (fun _ _ _ _ _ ↦ by simp [ωa, lipschitzModulus_apply])
  have hF1 : IsCrossSpaceLipschitz P F L_F :=
    (isCrossSpaceLipschitz_iff P F L_F).mpr
      ⟨continuousOn_const, fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ by simp [F, L_F]⟩
  have hF2 : IsNonlinearParamCont P F ωF :=
    (isNonlinearParamCont_iff P F ωF).mpr
      ⟨isContinuityModulus_zero, fun _ _ _ _ _ ↦ by simp [F, ωF]⟩
  have hα : 0 < α := zero_lt_one
  have h_emb : ∀ v : PeriodicZeroMeanH1, ‖periodicZeroMeanEmbedding v‖ ^ 2 ≤ α * ‖v‖ ^ 2 :=
    norm_sq_periodicZeroMeanEmbedding_le
  have hT : 0 < T := zero_lt_one
  have hf : ContinuousOn f (Icc 0 T) := continuousOn_const
  let r₀ : ℝ := -4 * Real.pi ^ 2 * 1
  let r₁ : ℝ := -4 * Real.pi ^ 2 * 2
  let u₀ : ℝ → PeriodicZeroMeanH1 := periodicHeatSol 1
  let u₁ : ℝ → PeriodicZeroMeanH1 := periodicHeatSol 2
  let ut₀ : ℝ → PeriodicZeroMeanL2 :=
    fun t ↦ (r₀ * Real.exp (r₀ * t)) • periodicZeroMeanEmbedding φ
  let ut₁ : ℝ → PeriodicZeroMeanL2 :=
    fun t ↦ (r₁ * Real.exp (r₁ * t)) • periodicZeroMeanEmbedding φ
  let utt₀ : ℝ → PeriodicZeroMeanL2 :=
    fun t ↦ (r₀ ^ 2 * Real.exp (r₀ * t)) • periodicZeroMeanEmbedding φ
  let utt₁ : ℝ → PeriodicZeroMeanL2 :=
    fun t ↦ (r₁ ^ 2 * Real.exp (r₁ * t)) • periodicZeroMeanEmbedding φ
  have hu₀ : IsRegularPdeSol periodicZeroMeanEmbedding (a 1) (F 1) f φ T u₀ ut₀ utt₀ :=
    isRegularPdeSol_periodicHeatSol 1 T
  have hu₁ : IsRegularPdeSol periodicZeroMeanEmbedding (a 2) (F 2) f φ T u₁ ut₁ utt₁ :=
    isRegularPdeSol_periodicHeatSol 2 T
  let m : ℕ := 2
  have hm_pos : 0 < m := by decide
  have hdt_eq : timeStep T m = 1 / 2 := by
    have hm_dt := natCast_mul_timeStep (T := T) hm_pos
    change (2 : ℝ) * timeStep T m = 1 at hm_dt; linarith
  have hstab : IsTimeStepStable P κ L_F 1 T m := by
    rw [isTimeStepStable_iff, isSensitivityStepStable_iff, isPodErrorStepStable_iff]
    have hLmax : lipschitzMax P L_F = 0 :=
      le_antisymm (by
          rw [lipschitzMax_def]
          exact csSup_le (hP_ne.image _) (by rintro _ ⟨_, _, rfl⟩; rfl))
        hF1.lipschitzMax_nonneg
    have hexp0 : expRate P κ L_F = 0 := by rw [expRate_def, hLmax, zero_pow two_ne_zero, zero_div]
    rw [hexp0, hdt_eq]; constructor <;> norm_num [L_F]
  obtain ⟨σ, a_eig, heig⟩ := ReducedOrder.exists_isCorrelationEigenSystem (podSnapshot T m u₀)
  have hspan_ge : 1 ≤ snapshotSpanDim (podSnapshot T m u₀) := by
    rw [snapshotSpanDim_def]
    have hφ_mem : φ ∈ Submodule.span ℝ (Set.range (podSnapshot T m u₀)) := by
      refine Submodule.subset_span ⟨(0 : Fin (2 * m + 1)), ?_⟩
      rw [podSnapshot_le T m u₀ (Nat.zero_le m)]; simp [u₀, φ, periodicHeatSol]
    have hsub : (ℝ ∙ φ) ≤ Submodule.span ℝ (Set.range (podSnapshot T m u₀)) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hφ_mem
    have hfin : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (podSnapshot T m u₀))) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    calc 1 = Module.finrank ℝ (ℝ ∙ φ) := (finrank_span_singleton periodicCosMode10_ne_zero).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range (podSnapshot T m u₀))) :=
          Submodule.finrank_mono hsub
  let W := podSpace (podSnapshot T m u₀) σ a_eig 1 hspan_ge
  have hclosed : IsClosed ((Submodule.map periodicZeroMeanEmbedding.toLinearMap W :
      Submodule ℝ PeriodicZeroMeanL2) : Set PeriodicZeroMeanL2) :=
    isClosed_map_of_finiteDimensional periodicZeroMeanEmbedding W
  have hstep₀ : timeStep T m * (L_F 1 ^ 2 / (2 * κ 1)) < 1 := by norm_num [L_F]
  have hstep₁ : timeStep T m * (L_F 2 ^ 2 / (2 * κ 2)) < 1 := by norm_num [L_F]
  let U₀ : ℕ → PeriodicZeroMeanH1 :=
    podGalerkinSol periodicZeroMeanEmbedding (a 1) (F 1) f φ hT hm_pos
      (ha1.pos hμ₀).le (ha2.pos hμ₀) (hF1.nonneg hμ₀) hstep₀
      (ha1.bound hμ₀) (ha2.coercive hμ₀) (hF1.bound hμ₀) W hclosed
  let U₁ : ℕ → PeriodicZeroMeanH1 :=
    podGalerkinSol periodicZeroMeanEmbedding (a 2) (F 2) f φ hT hm_pos
      (ha1.pos hμ₁).le (ha2.pos hμ₁) (hF1.nonneg hμ₁) hstep₁
      (ha1.bound hμ₁) (ha2.coercive hμ₁) (hF1.bound hμ₁) W hclosed
  have hU₀ : IsPodGalerkinScheme periodicZeroMeanEmbedding (a 1) (F 1) f φ T m W U₀ :=
    podGalerkinSol_spec periodicZeroMeanEmbedding (a 1) (F 1) f φ hT hm_pos
      (ha1.pos hμ₀).le (ha2.pos hμ₀) (hF1.nonneg hμ₀) hstep₀
      (ha1.bound hμ₀) (ha2.coercive hμ₀) (hF1.bound hμ₀) W hclosed
  have hU₁ : IsPodGalerkinScheme periodicZeroMeanEmbedding (a 2) (F 2) f φ T m W U₁ :=
    podGalerkinSol_spec periodicZeroMeanEmbedding (a 2) (F 2) f φ hT hm_pos
      (ha1.pos hμ₁).le (ha2.pos hμ₁) (hF1.nonneg hμ₁) hstep₁
      (ha1.bound hμ₁) (ha2.coercive hμ₁) (hF1.bound hμ₁) W hclosed
  have hu₀_nonstat : u₀ T ≠ u₀ 0 := fun heq ↦ by
    have hsmul : (Real.exp (-4 * Real.pi ^ 2) - 1) • φ = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]; simpa [u₀, T, φ, periodicHeatSol] using heq
    rcases smul_eq_zero.mp hsmul with hexp | hφ0
    · linarith [Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos Real.pi_pos] :
        -4 * Real.pi ^ 2 < 0)]
    · exact periodicCosMode10_ne_zero hφ0
  have hu_param_distinct : u₀ T ≠ u₁ T := fun heq ↦ by
    have hsmul : (Real.exp (-4 * Real.pi ^ 2) - Real.exp (-4 * Real.pi ^ 2 * 2)) • φ = 0 := by
      rw [sub_smul, sub_eq_zero]; simpa [u₀, u₁, T, φ, periodicHeatSol] using heq
    rcases smul_eq_zero.mp hsmul with hexp | hφ0
    · linarith [Real.exp_lt_exp.mpr (by nlinarith [sq_pos_of_pos Real.pi_pos] :
        -4 * Real.pi ^ 2 * 2 < -4 * Real.pi ^ 2)]
    · exact periodicCosMode10_ne_zero hφ0
  exact ⟨P, a, F, f, φ, T, β, κ, L_F, ωa, ωF, α, ha2, 1, 2, hμ₀, u₀, u₁, ut₀, ut₁, utt₀, utt₁,
    m, σ, a_eig, 1, hspan_ge, U₀, U₁, hP_cpt, hP_ne, ha1, ha3, hF1, hF2, hα, h_emb, hT, hf,
    hμ₁, by norm_num, periodicCosMode10_ne_zero, hu₀_nonstat, hu_param_distinct, hu₀, hu₁,
    le_rfl, hstab, heig, le_rfl, hU₀, hU₁,
    pod_parametric_error_explicit hP_cpt ha1 ha2 ha3 hF1 hF2 hα h_emb hT hf
      hμ₀ hμ₁ hu₀ hu₁ hm_pos hstab heig 1 hspan_ge hU₀ hU₁⟩

end JointSobolevWitness

end Papers.arxiv_2607_23212

end
