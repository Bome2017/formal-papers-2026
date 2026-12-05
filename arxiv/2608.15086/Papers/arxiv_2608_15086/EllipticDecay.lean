module

/- Source paper attribution (adapted work):
   Adapted from: Christian Klein, Svetlana Roudenko, and Nikola Stoilov,
   "The 3D critical Zakharov--Kuznetsov equation: blow-up and soliton dynamics",
   arXiv:2608.15086 (v1), https://arxiv.org/abs/2608.15086v1.
   Copyright (c) 2026 Christian Klein, Svetlana Roudenko, and Nikola Stoilov;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: adapted into an AI-generated Lean 4
   formalization; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.SemilinearEllipticSplitting.KwongEllipticReg
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import PaperLib.Analysis.SemilinearEllipticSplitting.WeinsteinGagliardoNirenberg
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.Hessian.Classical

/-!
# Smoothness, All-Order Exponential Decay, and Linearized Identities for Ground States

For the nonlinear elliptic ground-state equation $-\Delta Q + Q = Q^p$ governing solitary waves of
the critical Zakharov--Kuznetsov equation in dimension $d \ge 1$, this module establishes:
1. Global $C^\infty$ smoothness (`ContDiff ℝ ∞`) of every positive classical $C^2$ solution via an
   inductive interior Schauder $C^{2, 1/2}$ bootstrap on weak directional derivatives;
2. All-order radial ratio bounds $|q_{\mathrm{rad}}^{(m)}(r)| \le K_m q_{\mathrm{rad}}(r)$ on
   $[1, \infty)$, global exponential decay of iterated Fréchet derivatives of $Q$ and $|Q|^{p-1} Q$,
   and canonical promotion of exponentially decaying smooth maps into `𝓢(E, F)`;
3. Pointwise identities for the linearized operator $L_d = -\Delta + 1 - p Q^{p-1}$ on directional
   derivatives $\partial_v Q$ and on the $L^2$-scaling generator $\Lambda_d Q = \frac{d}{2} Q + x
   \cdot \nabla Q$, instantiated concretely on the 1D quintic hyperbolic-secant soliton.

## Main declarations

* `Papers.arxiv_2608_15086.contDiff_infty_of_pos_semilinearElliptic`: every positive classical
  $C^2$
  solution of $-\Delta g + g = g^p$ on $\mathbb{R}^d$ ($d \ge 1$) belongs to $C^\infty$.
* `Papers.arxiv_2608_15086.schwartzOfExpDecay`: packages a smooth map $f : E \to F$ with
  exponentially
  decaying iterated Fréchet derivatives into `𝓢(E, F)`.
* `Papers.arxiv_2608_15086.exists_iteratedFDeriv_exp_decay_of_pos_radial_yukawa`: all-order
  smoothness,
  radial derivative ratio bounds, and global exponential decay of iterated Fréchet derivatives of
  $g(x) = q_{\mathrm{rad}}(\|x\|)$ and $|g|^{p-1} g$ from Yukawa tail asymptotics.
* `Papers.arxiv_2608_15086.linearizedScaling_apply`,
  `Papers.arxiv_2608_15086.linearizedScaling_eq_neg_two`,
  `Papers.arxiv_2608_15086.linearizedScaling_critExp_eq_neg_two`: pointwise action of
  $-\Delta + 1 - p g^{p-1}$ on $\Lambda_d g = \frac{d}{2} g + x \cdot \nabla g$, specializing to
  $-2 g$ at $(p - 1) d = 4$.
* `Papers.arxiv_2608_15086.linearizedDirectionalDeriv_eq_zero`: translational kernel identity
  $(-\Delta + 1 - p g^{p-1})(\partial_v g) = 0$.
* `Papers.arxiv_2608_15086.contDiff_infty_kwongSechProfile_norm_dim_one`,
  `Papers.arxiv_2608_15086.linearizedScaling_kwongSechProfile_norm_dim_one_eq_neg_two`: concrete
  $d = 1$,
  $p = 5$ hyperbolic-secant ground-state witnesses.

## Source correspondence

From `ZK3crit-August2026.tex` (`arXiv:2608.15086v1`):
* `\label{E:Q}`, `\label{prop-Q}` (Section 1, lines 165--172) —
  `Papers.arxiv_2608_15086.contDiff_infty_of_pos_semilinearElliptic`,
  `Papers.arxiv_2608_15086.exists_iteratedFDeriv_exp_decay_of_pos_radial_yukawa`,
  `Papers.arxiv_2608_15086.schwartzOfExpDecay`.
* `\label{E:P-equation}` (Section 2.5, lines 485--528) —
  `Papers.arxiv_2608_15086.linearizedScaling_apply`,
  `Papers.arxiv_2608_15086.linearizedScaling_eq_neg_two`,
  `Papers.arxiv_2608_15086.linearizedScaling_critExp_eq_neg_two`,
  `Papers.arxiv_2608_15086.linearizedDirectionalDeriv_eq_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_15086

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ContDiff Gradient InnerProductSpace NNReal SchwartzMap Topology

/-! ### 1. Global $C^\infty$ bootstrap for positive classical solutions -/

section SmoothBootstrap

open scoped Distributions

private lemma locally_holderOnWith_half_of_contDiff_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h : E → ℝ} (hh : ContDiff ℝ 1 h) (x : E) :
    ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K (1 / 2 : ℝ≥0) h T := by
  let T : Set E := closedBall x 1
  have hT_comp : IsCompact T := isCompact_closedBall x 1
  obtain ⟨L, hL⟩ := hT_comp.exists_bound_of_continuousOn
    (hh.continuous_fderiv one_ne_zero).norm.continuousOn
  obtain ⟨M, hM⟩ := hT_comp.exists_bound_of_continuousOn hh.continuous.continuousOn
  let Lnn : ℝ≥0 := (max L 0).toNNReal
  let Mnn : ℝ≥0 := (max M 0).toNNReal
  have hlip : LipschitzOnWith Lnn h T := by
    refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y _ ↦ (hh.differentiable one_ne_zero) y) (fun y hy ↦ ?_) (convex_closedBall x 1)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right L 0)]
    simpa only [norm_norm] using (hL y hy).trans (le_max_left L 0)
  have hbd : ∀ y ∈ T, ‖h y‖ ≤ Mnn := fun y hy ↦ by
    rw [Real.coe_toNNReal _ (le_max_right M 0)]
    exact (hM y hy).trans (le_max_left M 0)
  exact ⟨T, closedBall_mem_nhds x zero_lt_one, Lnn + 2 * Mnn,
    hlip.holderOnWith_of_norm_le hbd (by norm_num)⟩

private lemma contDiff_two_fderiv_and_neg_laplacian_eq {n : ℕ}
    {u f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 2 f)
    (hpde : ∀ x, -Δ u x = f x) (e : EuclideanSpace ℝ (Fin (n + 1))) :
    ContDiff ℝ 2 (fun x ↦ fderiv ℝ u x e) ∧
      ∀ x, -Δ (fun y ↦ fderiv ℝ u y e) x = fderiv ℝ f x e := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let w : E → ℝ := fun x ↦ fderiv ℝ u x e
  let h : E → ℝ := fun x ↦ fderiv ℝ f x e
  have hw_c1 : ContDiff ℝ 1 w := (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hh_c1 : ContDiff ℝ 1 h := (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hloc : ∀ x₀ : E, ContDiffAt ℝ 2 w x₀ ∧ -Δ w x₀ = h x₀ := fun x₀ ↦ by
    let Omega : Opens E := ⟨ball x₀ 2, isOpen_ball⟩
    let K : Set E := closedBall x₀ 2
    have hK : IsCompact K := isCompact_closedBall x₀ 2
    have hΩK : (Omega : Set E) ⊆ K := ball_subset_closedBall
    obtain ⟨U, hU_val, hU_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Omega) (p := 2) isOpen_univ (hu.of_le one_le_two).contDiffOn
      hK hΩK (subset_univ _)
    obtain ⟨W, hW_val, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Omega) (p := 2) isOpen_univ hw_c1.contDiffOn hK hΩK (subset_univ _)
    obtain ⟨F, hF_val, hF_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Omega) (p := 2) isOpen_univ (hf.of_le one_le_two).contDiffOn
      hK hΩK (subset_univ _)
    have hh_lp : MemLp h 2 (volume.restrict Omega) :=
      hh_c1.continuous.continuousOn.memLp_restrict_of_subset_isCompact hK
        Omega.isOpen.measurableSet hΩK 2
    have hd_U : HasWeakLineDerivOn volume Omega (W1p.value U) (W1p.value W) e :=
      ((W1p.hasWeakFDerivOn U).hasWeakLineDerivOn e).congr_ae_deriv
        ((hU_grad.and hW_val).mono fun y ⟨hyg, hyv⟩ ↦ by
          dsimp only; rw [innerSL_apply_apply, hyg, inner_gradient_left, hyv])
    have hd_F : HasWeakLineDerivOn volume Omega (W1p.value F) (hh_lp.toLp h) e :=
      ((W1p.hasWeakFDerivOn F).hasWeakLineDerivOn e).congr_ae_deriv
        ((hF_grad.and hh_lp.coeFn_toLp).mono fun y ⟨hyg, hyv⟩ ↦ by
          dsimp only; rw [innerSL_apply_apply, hyg, inner_gradient_left, hyv])
    let A1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := 1
    have hcoeff : MemLp (fun x : E ↦ energyIntegrand ((fun _ ↦ A1) x)
        ((0 : E → E) x) ((0 : E → ℝ) x)) ⊤ (volume.restrict (Omega : Set E)) := by
      simpa using memLp_top_const (μ := volume.restrict (Omega : Set E)) (energyIntegrand A1 0 0)
    have hu_weak : ∀ v : W1p0 volume Omega 2,
        energyFormH1 (fun _ ↦ A1) 0 0 U (v : W1p volume Omega 2) =
          ∫ y in Omega, W1p.value F y * W1p.value (v : W1p volume Omega 2) y := by
      refine (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff
        (W1p.value F) U).2 fun φ ↦ ?_
      rw [energyFormH1_ofTestFunctionₗ_eq_neg_setIntegral_divMatrixGradient
        (A := A1) hu.contDiffOn hU_val φ, ← integral_neg]
      have hdiv : ∀ y ∈ Omega, divMatrixGradient (fun _ ↦ A1) u y = -f y := fun y hy ↦ by
        have hΔ : Δ u y = divMatrixGradient (fun _ ↦ A1) u y := by
          rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply hu.contDiffOn hy,
            laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
              ((hu.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero y)]
          simp [A1, Matrix.one_apply]
        linarith [hpde y, hΔ]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet, hF_val] with y hyO hyF
      rw [hdiv y hyO, hyF]; ring
    have hw_weak : ∀ v : W1p0 volume Omega 2,
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0 W
          (v : W1p volume Omega 2) =
          ∫ y in Omega, h y * W1p.value (v : W1p volume Omega 2) y := fun v ↦
      (energyFormH1_eq_setIntegral_of_hasWeakLineDerivOn hu_weak hd_U hd_F v).trans
        (integral_congr_ae (hh_lp.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy]))
    obtain ⟨w₂, hw₂_cd, hw₂_ae, hw₂_pde⟩ :=
      exists_contDiffOn_two_ae_eq_and_neg_laplacian_eq_of_locally_holderOnWith
        (α := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num) hh_lp
        (fun y _ ↦ locally_holderOnWith_half_of_contDiff_one hh_c1 y) hw_weak
    have heq : EqOn w w₂ Omega := Measure.eqOn_open_of_ae_eq (hW_val.symm.trans hw₂_ae)
      Omega.isOpen hw_c1.continuous.continuousOn hw₂_cd.continuousOn
    have hx₀_mem : x₀ ∈ (Omega : Set E) := mem_ball_self zero_lt_two
    have hev : w =ᶠ[𝓝 x₀] w₂ :=
      Filter.eventually_of_mem (Omega.isOpen.mem_nhds hx₀_mem) fun y hy ↦ heq hy
    exact ⟨(hw₂_cd.congr heq).contDiffAt (Omega.isOpen.mem_nhds hx₀_mem),
      by rw [(laplacian_congr_nhds hev).self_of_nhds, hw₂_pde x₀ hx₀_mem]⟩
  exact ⟨contDiff_iff_contDiffAt.mpr fun x ↦ (hloc x).1, fun x ↦ (hloc x).2⟩

private lemma contDiff_succ_of_neg_laplacian_eq {n : ℕ} :
    ∀ (k : ℕ) {u f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ},
      ContDiff ℝ (k + 2 : ℕ) u → ContDiff ℝ (k + 2 : ℕ) f → (∀ x, -Δ u x = f x) →
      ContDiff ℝ (k + 3 : ℕ) u
  | 0, u, f, hu, hf, hpde => by
      change ContDiff ℝ ((2 : ℕ∞ω) + 1) u
      rw [contDiff_succ_iff_fderiv_apply]
      exact ⟨hu.differentiable (by norm_num), by simp,
        fun e ↦ (contDiff_two_fderiv_and_neg_laplacian_eq hu hf hpde e).1⟩
  | k + 1, u, f, hu, hf, hpde => by
      change ContDiff ℝ (((k + 3 : ℕ) : ℕ∞ω) + 1) u
      rw [contDiff_succ_iff_fderiv_apply]
      refine ⟨hu.differentiable (by positivity), by simp, fun e ↦ ?_⟩
      have hu2 : ContDiff ℝ 2 u := hu.of_le (by exact_mod_cast (show 2 ≤ k + 1 + 2 by omega))
      have hf2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast (show 2 ≤ k + 1 + 2 by omega))
      have hpde_e := (contDiff_two_fderiv_and_neg_laplacian_eq hu2 hf2 hpde e).2
      have hwe : ContDiff ℝ (k + 2 : ℕ) (fun x ↦ fderiv ℝ u x e) :=
        (hu.fderiv_right (m := (k + 2 : ℕ))
          (by exact_mod_cast (le_refl (k + 3)))).clm_apply contDiff_const
      have hfe : ContDiff ℝ (k + 2 : ℕ) (fun x ↦ fderiv ℝ f x e) :=
        (hf.fderiv_right (m := (k + 2 : ℕ))
          (by exact_mod_cast (le_refl (k + 3)))).clm_apply contDiff_const
      exact contDiff_succ_of_neg_laplacian_eq k hwe hfe hpde_e

/-- Every strictly positive classical $C^2$ solution of the semilinear elliptic equation
$-\Delta g + g = g^p$ on $\mathbb{R}^d$ ($d \ge 1$) is globally smooth ($C^\infty$). -/
theorem contDiff_infty_of_pos_semilinearElliptic {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_c2 : ContDiff ℝ 2 g)
    (hg_pos : ∀ x, 0 < g x) (hg_pde : ∀ x, -Δ g x + g x = (g x) ^ p) :
    ContDiff ℝ ∞ g := by
  cases d with
  | zero => exact absurd hd (by omega)
  | succ n =>
    have hpde' : ∀ x, -Δ g x = (g x) ^ p - g x := fun x ↦ by linarith [hg_pde x]
    have hboot : ∀ k : ℕ, ContDiff ℝ (k + 2 : ℕ) g := fun k ↦ by
      induction k with
      | zero => simpa using hg_c2
      | succ k ih =>
        exact contDiff_succ_of_neg_laplacian_eq k ih
          ((ih.rpow_const_of_ne fun x ↦ (hg_pos x).ne').sub ih) hpde'
    exact contDiff_infty.mpr fun m ↦ (hboot m).of_le (by exact_mod_cast Nat.le_add_right m 2)

end SmoothBootstrap

/-! ### 2. All-order exponential decay and `SchwartzMap` construction -/

section ExponentialDecay

/-- Packages a smooth map $f : E \to F$ whose iterated Fréchet derivatives satisfy global
exponential decay bounds into an element of the Schwartz space `𝓢(E, F)`. -/
def schwartzOfExpDecay {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hf : ContDiff ℝ ∞ f)
    (hdec : ∀ m : ℕ, ∃ C > 0, ∃ γ > 0, ∀ x : E,
      ‖iteratedFDeriv ℝ m f x‖ ≤ C * Real.exp (-γ * ‖x‖)) :
    𝓢(E, F) where
  toFun := f
  smooth' := hf
  decay' k m := by
    obtain ⟨C, hC_pos, γ, hγ_pos, hm⟩ := hdec m
    refine ⟨C * ((k.factorial : ℝ) / γ ^ k), fun x ↦ ?_⟩
    have htaylor : (γ * ‖x‖) ^ k / (k.factorial : ℝ) ≤ Real.exp (γ * ‖x‖) :=
      Real.pow_div_factorial_le_exp (x := γ * ‖x‖) (by positivity) k
    have hexp_prod : Real.exp (γ * ‖x‖) * Real.exp (-γ * ‖x‖) = 1 := by rw [← Real.exp_add]; simp
    have hpoly_exp : ‖x‖ ^ k * Real.exp (-γ * ‖x‖) ≤ (k.factorial : ℝ) / γ ^ k := by
      have h1 : (γ * ‖x‖) ^ k / (k.factorial : ℝ) * Real.exp (-γ * ‖x‖) ≤ 1 :=
        (mul_le_mul_of_nonneg_right htaylor (Real.exp_pos _).le).trans_eq hexp_prod
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [mul_pow] at h1
      have h3 := mul_le_mul_of_nonneg_right h1 hfac_pos.le
      rw [one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hfac_pos.ne', mul_assoc] at h3
      exact (le_div_iff₀' (pow_pos hγ_pos k)).mpr h3
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m f x‖
        ≤ C * (‖x‖ ^ k * Real.exp (-γ * ‖x‖)) := by
          simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hm x) (by positivity)
      _ ≤ C * ((k.factorial : ℝ) / γ ^ k) := mul_le_mul_of_nonneg_left hpoly_exp hC_pos.le

section SchwartzAPI

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coercing `schwartzOfExpDecay` to a function recovers the underlying map. -/
theorem schwartzOfExpDecay_def (f : E → F) (hf : ContDiff ℝ ∞ f)
    (hdec : ∀ m : ℕ, ∃ C > 0, ∃ γ > 0, ∀ x : E,
      ‖iteratedFDeriv ℝ m f x‖ ≤ C * Real.exp (-γ * ‖x‖)) :
    (schwartzOfExpDecay f hf hdec : E → F) = f := by rfl

/-- Evaluating `schwartzOfExpDecay` at a point `x` returns `f x`. -/
@[simp, grind =]
theorem schwartzOfExpDecay_apply (f : E → F) (hf : ContDiff ℝ ∞ f)
    (hdec : ∀ m : ℕ, ∃ C > 0, ∃ γ > 0, ∀ x : E,
      ‖iteratedFDeriv ℝ m f x‖ ≤ C * Real.exp (-γ * ‖x‖)) (x : E) :
    schwartzOfExpDecay f hf hdec x = f x := by rfl
end SchwartzAPI

private lemma iteratedDeriv_rpow_ratio_bound {u : ℝ → ℝ} (hu_smooth : ContDiffOn ℝ ∞ u (Ioi 0))
    (hu_pos : ∀ r, 0 < r → 0 < u r) :
    ∀ k : ℕ, (∀ j ≤ k, ∃ C > 0, ∀ r : ℝ, 1 ≤ r → |iteratedDeriv j u r| ≤ C * u r) →
      ∀ a : ℝ, ∃ D > 0, ∀ r : ℝ, 1 ≤ r →
        |iteratedDeriv k (fun s ↦ (u s) ^ a) r| ≤ D * (u r) ^ a := fun k ↦ by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      refine fun _ a ↦ ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
      rw [iteratedDeriv_zero, abs_of_pos (Real.rpow_pos_of_pos (hu_pos r (by linarith)) a), one_mul]
    | succ m =>
      intro hu_bd a
      have hm_sub : ∀ i ≤ m, ∃ D > 0, ∀ r : ℝ, 1 ≤ r →
          |iteratedDeriv i (fun s ↦ (u s) ^ (a - 1)) r| ≤ D * (u r) ^ (a - 1) :=
        fun i hi ↦ ih i (Nat.lt_succ_of_le hi) (fun j hj ↦ hu_bd j (hj.trans (hi.trans m.le_succ)))
          (a - 1)
      choose Di hDi_pos hDi using fun i : Fin (m + 1) ↦ hm_sub i.1 (Nat.lt_succ_iff.mp i.2)
      choose Cj hCj_pos hCj using fun j : Fin (m + 2) ↦ hu_bd j.1 (Nat.lt_succ_iff.mp j.2)
      let S : ℝ := ∑ i : Fin (m + 1), (m.choose i.1 : ℝ) * Di i * Cj ⟨m - i.1 + 1, by omega⟩
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ by
        have h1 := hDi_pos i; have h2 := hCj_pos ⟨m - i.1 + 1, by omega⟩; positivity
      refine ⟨|a| * S + 1, by positivity, fun r hr ↦ ?_⟩
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
      have hur : 0 < u r := hu_pos r hr0
      have hu_at : ∀ s : ℝ, 0 < s → ContDiffAt ℝ ∞ u s :=
        fun s hs ↦ hu_smooth.contDiffAt (isOpen_Ioi.mem_nhds hs)
      have hderiv_eq : deriv (fun s ↦ (u s) ^ a) =ᶠ[𝓝 r]
          fun s ↦ a * ((u s) ^ (a - 1) * deriv u s) := by
        filter_upwards [Ioi_mem_nhds hr0] with s hs
        have hd := ((hu_at s hs).differentiableAt (by simp)).hasDerivAt
        rw [(hd.rpow_const (p := a) (Or.inl (hu_pos s hs).ne')).deriv]; ring
      have hf1 : ContDiffAt ℝ m (fun s ↦ (u s) ^ (a - 1)) r :=
        ((hu_at r hr0).of_le (by simp)).rpow_const_of_ne hur.ne'
      have hf2 : ContDiffAt ℝ m (deriv u) r :=
        ((hu_smooth.deriv_of_isOpen isOpen_Ioi (by simp) : ContDiffOn ℝ ∞ (deriv u) (Ioi 0))
          |>.contDiffAt (isOpen_Ioi.mem_nhds hr0)).of_le (by simp)
      rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_mul hf1 hf2]
      have hsum_le : |∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * iteratedDeriv i (fun s ↦ (u s) ^ (a - 1)) r *
            iteratedDeriv (m - i) (deriv u) r| ≤ S * (u r) ^ a := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        dsimp only [S]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← iteratedDeriv_succ']
        have h1 := hDi i r hr; have h1_pos := hDi_pos i
        have h2 := hCj ⟨m - i.1 + 1, by omega⟩ r hr
        have hprod : ((u r) ^ (a - 1)) * u r = (u r) ^ a := by
          rw [← Real.rpow_add_one hur.ne', sub_add_cancel]
        calc (m.choose i.1 : ℝ) * |iteratedDeriv i.1 (fun s ↦ (u s) ^ (a - 1)) r| *
              |iteratedDeriv (m - i.1 + 1) u r|
            ≤ (m.choose i.1 : ℝ) * (Di i * (u r) ^ (a - 1)) *
                (Cj ⟨m - i.1 + 1, by omega⟩ * u r) := by gcongr
          _ = (m.choose i.1 : ℝ) * Di i * Cj ⟨m - i.1 + 1, by omega⟩ * (u r) ^ a := by
              rw [← hprod]; ring
      rw [abs_mul]
      have hur_a : 0 < (u r) ^ a := Real.rpow_pos_of_pos hur a
      have hmul := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg a)
      nlinarith

private lemma norm_iteratedFDeriv_norm_le_on_one_le {d : ℕ} (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x : EuclideanSpace ℝ (Fin d), 1 ≤ ‖x‖ →
      ∀ i : ℕ, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i norm x‖ ≤ D ^ i := by
  let E := EuclideanSpace ℝ (Fin d)
  have hU_open : IsOpen {y : E | y ≠ 0} := isOpen_ne
  have hnorm_smooth : ContDiffOn ℝ ∞ (norm : E → ℝ) {y : E | y ≠ 0} :=
    fun y hy ↦ (contDiffAt_norm ℝ hy).contDiffWithinAt
  have hsphere_sub : Metric.sphere (0 : E) 1 ⊆ {y : E | y ≠ 0} := fun y hy h0 ↦ by
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hy; exact zero_ne_one hy
  have hbi : ∀ i : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ u ∈ Metric.sphere (0 : E) 1,
      ‖iteratedFDeriv ℝ i (norm : E → ℝ) u‖ ≤ B := fun i ↦ by
    have hcont : ContinuousOn (fun y : E ↦ ‖iteratedFDeriv ℝ i (norm : E → ℝ) y‖)
        {y : E | y ≠ 0} :=
      (ContinuousOn.continuousOn_iteratedFDeriv hnorm_smooth hU_open
        (by simp : ((i : ℕ) : ℕ∞ω) ≤ ∞)).norm
    obtain ⟨B, hB⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
      (hcont.mono hsphere_sub)
    refine ⟨max B 1, le_max_right B 1, fun u hu ↦ ?_⟩
    simpa only [norm_norm] using (hB u hu).trans (le_max_left B 1)
  choose Bi hBi_one hBi using hbi
  let D : ℝ := (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ Bi
  have hD_one : 1 ≤ D := (hBi_one 0).trans
    (Finset.le_sup' Bi (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
  refine ⟨D, hD_one, fun x hx i hi1 him ↦ ?_⟩
  let r : ℝ := ‖x‖
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hx
  let u : E := r⁻¹ • x
  have hu_sphere : u ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]; dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  let l : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr_pos.ne'))
  let L : E →L[ℝ] E := (l : E →L[ℝ] E)
  have hl_apply : ∀ y : E, l y = r⁻¹ • y := fun _ ↦ rfl
  have hLx : l x = u := hl_apply x
  have hhom : (norm : E → ℝ) = r • fun y : E ↦ norm (l y) := funext fun y ↦ by
    rw [Pi.smul_apply, hl_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
  have hcd_comp : ContDiffAt ℝ i (fun y : E ↦ norm (l y)) x :=
    (contDiffAt_norm ℝ (hLx ▸ hsphere_sub hu_sphere)).comp x l.contDiff.contDiffAt
  have heq1 : iteratedFDeriv ℝ i (norm : E → ℝ) x =
      r • iteratedFDeriv ℝ i (fun y : E ↦ norm (l y)) x := by
    conv_lhs => rw [hhom]
    exact iteratedFDeriv_const_smul_apply hcd_comp
  have heq2 : iteratedFDeriv ℝ i (fun y : E ↦ norm (l y)) x =
      (iteratedFDeriv ℝ i (norm : E → ℝ) u).compContinuousLinearMap fun _ ↦ L := by
    simpa only [Function.comp_def, ← iteratedFDerivWithin_univ, Set.preimage_univ, hLx, L] using
      l.iteratedFDerivWithin_comp_right (norm : E → ℝ) uniqueDiffOn_univ (Set.mem_univ (l x)) i
  rw [heq1, heq2, norm_smul, Real.norm_of_nonneg hr_pos.le]
  have hcomp_le :
      ‖(iteratedFDeriv ℝ i (norm : E → ℝ) u).compContinuousLinearMap fun _ ↦ L‖ ≤
        ‖iteratedFDeriv ℝ i (norm : E → ℝ) u‖ * (r⁻¹) ^ i := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; gcongr
    refine ContinuousLinearMap.opNorm_le_bound L (inv_nonneg.mpr hr_pos.le) fun y ↦ ?_
    change ‖l y‖ ≤ r⁻¹ * ‖y‖
    rw [hl_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
  have hrinv_le : r * (r⁻¹) ^ i ≤ 1 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    exact pow_le_one₀ (inv_nonneg.mpr hr_pos.le) (inv_le_one_of_one_le₀ hx)
  have hBi_le_D : Bi i ≤ D := Finset.le_sup' Bi (Finset.mem_range.mpr (Nat.lt_succ_of_le him))
  calc r * ‖(iteratedFDeriv ℝ i (norm : E → ℝ) u).compContinuousLinearMap fun _ ↦ L‖
      ≤ r * (‖iteratedFDeriv ℝ i (norm : E → ℝ) u‖ * (r⁻¹) ^ i) :=
        mul_le_mul_of_nonneg_left hcomp_le hr_pos.le
    _ = ‖iteratedFDeriv ℝ i (norm : E → ℝ) u‖ * (r * (r⁻¹) ^ i) := by ring
    _ ≤ Bi i * 1 := mul_le_mul (hBi i u hu_sphere) hrinv_le (by positivity)
        (le_trans zero_le_one (hBi_one i))
    _ ≤ D ^ i := by rw [mul_one]; exact hBi_le_D.trans (le_self_pow₀ hD_one (by omega))

private lemma exists_iteratedFDeriv_exp_decay_of_radial {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {ψ : ℝ → ℝ}
    (hF_smooth : ContDiff ℝ ∞ F) (hψ_smooth : ContDiffOn ℝ ∞ ψ (Ioi 0))
    (hF_rad : ∀ x : EuclideanSpace ℝ (Fin d), 1 / 2 < ‖x‖ → F x = ψ ‖x‖)
    (hψ_dec : ∀ m : ℕ, ∃ K > 0, ∀ r : ℝ, 1 ≤ r →
      |iteratedDeriv m ψ r| ≤ K * Real.exp (-(1 / 2 : ℝ) * r)) :
    ∀ m : ℕ, ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ m F x‖ ≤ C * Real.exp (-(1 / 2 : ℝ) * ‖x‖) := fun m ↦ by
  let E := EuclideanSpace ℝ (Fin d)
  let s : Set E := {x : E | 1 / 2 < ‖x‖}
  let t : Set ℝ := Ioi (1 / 2 : ℝ)
  have hs_open : IsOpen s := isOpen_lt continuous_const continuous_norm
  have ht_open : IsOpen t := isOpen_Ioi
  have hψ_t : ContDiffOn ℝ ∞ ψ t := hψ_smooth.mono fun r hr ↦ by
    change (1 / 2 : ℝ) < r at hr; exact mem_Ioi.mpr (by linarith)
  have hnorm_s : ContDiffOn ℝ ∞ (norm : E → ℝ) s := fun x hx ↦
    (contDiffAt_norm ℝ (by intro h0; change 1 / 2 < ‖x‖ at hx; rw [h0, norm_zero] at hx; linarith)
      |>.contDiffWithinAt)
  obtain ⟨D, hD_one, hD⟩ := norm_iteratedFDeriv_norm_le_on_one_le (d := d) m
  choose Ki hKi_pos hKi using hψ_dec
  let Kmax : ℝ := (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ Ki
  have hKmax_pos : 0 < Kmax := (hKi_pos 0).trans_le
    (Finset.le_sup' Ki (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hF_smooth.continuous_iteratedFDeriv (by simp : ((m : ℕ) : ℕ∞ω) ≤ ∞)).norm.continuousOn
  let C1 : ℝ := (max M0 1) * Real.exp (1 / 2)
  let C2 : ℝ := (m.factorial : ℝ) * Kmax * D ^ m
  refine ⟨max C1 C2, lt_of_lt_of_le (by positivity) (le_max_left C1 C2), fun x ↦ ?_⟩
  rcases lt_or_ge ‖x‖ 1 with hx_lt | hx_ge
  · have hb1 : ‖iteratedFDeriv ℝ m F x‖ ≤ max M0 1 := by
      simpa only [norm_norm] using
        (hM0 x (mem_closedBall_zero_iff.mpr hx_lt.le)).trans (le_max_left M0 1)
    have hb2 : (1 : ℝ) ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * ‖x‖) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖iteratedFDeriv ℝ m F x‖ ≤ (max M0 1) * 1 := by linarith
      _ ≤ (max M0 1) * (Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ) * ‖x‖)) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = C1 * Real.exp (-(1 / 2 : ℝ) * ‖x‖) := by dsimp only [C1]; ring
      _ ≤ max C1 C2 * Real.exp (-(1 / 2 : ℝ) * ‖x‖) :=
          mul_le_mul_of_nonneg_right (le_max_left C1 C2) (Real.exp_pos _).le
  · have hx_s : x ∈ s := by change 1 / 2 < ‖x‖; linarith
    rw [← iteratedFDerivWithin_of_isOpen m hs_open hx_s,
      iteratedFDerivWithin_congr (fun y hy ↦ hF_rad y hy) hx_s m]
    have hcomp := norm_iteratedFDerivWithin_comp_le hψ_t hnorm_s
      (by simp : ((m : ℕ) : ℕ∞ω) ≤ ∞) ht_open.uniqueDiffOn hs_open.uniqueDiffOn
      (fun y hy ↦ hy) hx_s (C := Kmax * Real.exp (-(1 / 2 : ℝ) * ‖x‖)) (D := D)
      (fun i hi ↦ by
        rw [iteratedFDerivWithin_of_isOpen i ht_open hx_s,
          norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        exact (hKi i ‖x‖ hx_ge).trans (mul_le_mul_of_nonneg_right
          (Finset.le_sup' Ki (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) (Real.exp_pos _).le))
      (fun i hi1 him ↦ by
        rw [iteratedFDerivWithin_of_isOpen i hs_open hx_s]; exact hD x hx_ge i hi1 him)
    calc ‖iteratedFDerivWithin ℝ m (ψ ∘ norm) s x‖
        ≤ C2 * Real.exp (-(1 / 2 : ℝ) * ‖x‖) := hcomp.trans_eq (by dsimp only [C2]; ring)
      _ ≤ max C1 C2 * Real.exp (-(1 / 2 : ℝ) * ‖x‖) :=
          mul_le_mul_of_nonneg_right (le_max_right C1 C2) (Real.exp_pos _).le

/-- All-order smoothness, radial derivative ratio bounds, and global exponential decay of iterated
Fréchet derivatives for any positive radial solution $g(x) = q_{\mathrm{rad}}(\|x\|)$ of
$-\Delta g + g = g^p$ ($d \ge 1$, $p > 1$) satisfying Yukawa tail asymptotics, together with the
same smoothness and exponential decay for the power nonlinearity $|g|^{p-1} g$. -/
theorem exists_iteratedFDeriv_exp_decay_of_pos_radial_yukawa {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp : 1 < p) {g : EuclideanSpace ℝ (Fin d) → ℝ} {q_rad : ℝ → ℝ} {c₁ : ℝ}
    (hg_rad : ∀ x, g x = q_rad ‖x‖) (hg_c2 : ContDiff ℝ 2 g) (hq_c2 : ContDiff ℝ 2 q_rad)
    (hq_pos : ∀ r, 0 ≤ r → 0 < q_rad r) (hg_pde : ∀ x, -Δ g x + g x = (g x) ^ p)
    (hq_ode : ∀ r, 0 < r →
      deriv (deriv q_rad) r + (((d : ℝ) - 1) / r) * deriv q_rad r - q_rad r +
        (q_rad r) ^ p = 0)
    (hyuk : Tendsto (fun r ↦ q_rad r * Real.exp r * r ^ (((d : ℝ) - 1) / 2)) atTop (𝓝 c₁))
    (hyuk' : Tendsto (fun r ↦ deriv q_rad r * Real.exp r * r ^ (((d : ℝ) - 1) / 2))
      atTop (𝓝 (-c₁)))
    (hc₁ : 0 < c₁) :
    ContDiff ℝ ∞ g ∧
    ContDiffOn ℝ ∞ q_rad (Set.Ioi 0) ∧
    (∀ m : ℕ, ∃ K > 0, ∀ r : ℝ, 1 ≤ r → |iteratedDeriv m q_rad r| ≤ K * q_rad r) ∧
    (∀ m : ℕ, ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ m g x‖ ≤ C * Real.exp (-(1 / 2 : ℝ) * ‖x‖)) ∧
    ContDiff ℝ ∞ (fun y ↦ |g y| ^ (p - 1) * g y) ∧
    (∀ m : ℕ, ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ m (fun y ↦ |g y| ^ (p - 1) * g y) x‖ ≤
        C * Real.exp (-(1 / 2 : ℝ) * ‖x‖)) := by
  have hg_pos : ∀ x, 0 < g x := fun x ↦ hg_rad x ▸ hq_pos ‖x‖ (norm_nonneg x)
  have hg_smooth : ContDiff ℝ ∞ g :=
    contDiff_infty_of_pos_semilinearElliptic hd hg_c2 hg_pos hg_pde
  -- Smoothness of `q_rad` on `(0, ∞)` by restricting `g` along the first coordinate ray.
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hq_smooth : ContDiffOn ℝ ∞ q_rad (Ioi 0) :=
    (hg_smooth.comp (contDiff_id.smul (contDiff_const (c := e₀)))).contDiffOn.congr fun r hr ↦ by
      change 0 < r at hr; change q_rad r = g (r • e₀)
      rw [hg_rad (r • e₀), norm_smul, Real.norm_of_nonneg hr.le, he₀_norm, mul_one]
  -- Upper bound `q_rad r ≤ Myuk * exp (-r)` on `[1, ∞)` from the Yukawa limit.
  have hd_exp_nn : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨Ry, hRy⟩ := eventually_atTop.mp
    (hyuk.eventually (Iio_mem_nhds (by linarith : c₁ < c₁ + 1)))
  let R0 : ℝ := max Ry 1
  obtain ⟨B0, hB0⟩ := (isCompact_Icc (a := 1) (b := R0)).exists_bound_of_continuousOn
    (hq_c2.continuous.mul Real.continuous_exp).continuousOn
  let Myuk : ℝ := max (max B0 1) (c₁ + 1)
  have hMyuk_pos : 0 < Myuk := by positivity
  have hq_exp_le : ∀ r : ℝ, 1 ≤ r → q_rad r ≤ Myuk * Real.exp (-r) := fun r hr ↦ by
    have hprod_le : q_rad r * Real.exp r ≤ Myuk := by
      rcases le_or_gt r R0 with hr_le | hr_gt
      · have h1 := hB0 r ⟨hr, hr_le⟩; dsimp only [Pi.mul_apply] at h1
        rw [Real.norm_of_nonneg (mul_nonneg (hq_pos r (by linarith)).le (Real.exp_pos r).le)] at h1
        exact h1.trans ((le_max_left B0 1).trans (le_max_left _ _))
      · have hy : q_rad r * Real.exp r * r ^ (((d : ℝ) - 1) / 2) < c₁ + 1 :=
          hRy r ((le_max_left Ry 1).trans hr_gt.le)
        have h2 := le_mul_of_one_le_right
          (mul_nonneg (hq_pos r (by linarith)).le (Real.exp_pos r).le)
          (Real.one_le_rpow hr hd_exp_nn)
        exact (h2.trans hy.le).trans (le_max_right _ _)
    calc q_rad r = (q_rad r * Real.exp r) * Real.exp (-r) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ Myuk * Real.exp (-r) := mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
  have hq_bdd : ∀ r : ℝ, 1 ≤ r → q_rad r ≤ Myuk := fun r hr ↦
    (hq_exp_le r hr).trans
      (mul_le_of_le_one_right hMyuk_pos.le (Real.exp_le_one_iff.mpr (by linarith)))
  -- Base ratio bound `m = 1`: `|deriv q_rad r| ≤ K₁ * q_rad r` on `[1, ∞)`.
  have hratio_m1 : ∃ K₁ > 0, ∀ r : ℝ, 1 ≤ r → |deriv q_rad r| ≤ K₁ * q_rad r := by
    have hdiv_lim : Tendsto (fun r ↦ deriv q_rad r / q_rad r) atTop (𝓝 (-1)) := by
      have hquot := hyuk'.div hyuk hc₁.ne'
      rw [neg_div_self hc₁.ne'] at hquot
      refine hquot.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hw_ne : Real.exp r * r ^ (((d : ℝ) - 1) / 2) ≠ 0 :=
        mul_ne_zero (Real.exp_ne_zero r) (Real.rpow_pos_of_pos hr _).ne'
      dsimp only [Pi.div_apply]; rw [mul_assoc (deriv q_rad r), mul_assoc (q_rad r)]
      exact mul_div_mul_right (deriv q_rad r) (q_rad r) hw_ne
    obtain ⟨R1, hR1⟩ := eventually_atTop.mp
      ((by simpa using hdiv_lim.abs : Tendsto (fun r ↦ |deriv q_rad r / q_rad r|) atTop (𝓝 1))
        |>.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
    let R1' : ℝ := max R1 1
    have hcont_dq : Continuous (deriv q_rad) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hq_c2).2.2.continuous
    obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := 1) (b := R1')).exists_bound_of_continuousOn
      (hcont_dq.abs.continuousOn.div hq_c2.continuous.continuousOn
        fun r hr ↦ (hq_pos r (by linarith [hr.1])).ne')
    let K₁ : ℝ := max (max B1 0) 2
    refine ⟨K₁, by positivity, fun r hr ↦ ?_⟩
    have hqr_pos : 0 < q_rad r := hq_pos r (by linarith)
    rcases le_or_gt r R1' with hr_le | hr_gt
    · have hb := hB1 r ⟨hr, hr_le⟩; dsimp only [Pi.div_apply] at hb
      rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) hqr_pos.le)] at hb
      exact (div_le_iff₀ hqr_pos).mp (hb.trans ((le_max_left B1 0).trans (le_max_left _ 2)))
    · have hlt2 : |deriv q_rad r / q_rad r| < 2 := hR1 r ((le_max_left R1 1).trans hr_gt.le)
      rw [abs_div, abs_of_pos hqr_pos] at hlt2
      exact (div_le_iff₀ hqr_pos).mp (hlt2.le.trans (le_max_right _ 2))
  -- Inductive radial derivative ratio bound for all `m : ℕ`.
  have hrad_ratio : ∀ m : ℕ, ∃ K > 0, ∀ r : ℝ, 1 ≤ r →
      |iteratedDeriv m q_rad r| ≤ K * q_rad r := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | k
      · refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
        rw [iteratedDeriv_zero, abs_of_pos (hq_pos r (by linarith)), one_mul]
      · simpa only [zero_add, iteratedDeriv_one] using hratio_m1
      · have hle_k1 : ∀ j ≤ k + 1, ∃ C > 0, ∀ r : ℝ, 1 ≤ r →
            |iteratedDeriv j q_rad r| ≤ C * q_rad r :=
          fun j hj ↦ ih j (Nat.lt_succ_of_le hj)
        have hle_k : ∀ j ≤ k, ∃ C > 0, ∀ r : ℝ, 1 ≤ r →
            |iteratedDeriv j q_rad r| ≤ C * q_rad r :=
          fun j hj ↦ hle_k1 j (hj.trans k.le_succ)
        obtain ⟨Dp, hDp_pos, hDp⟩ := iteratedDeriv_rpow_ratio_bound hq_smooth
          (fun r hr ↦ hq_pos r hr.le) k hle_k p
        choose Cj hCj_pos hCj using fun j : Fin (k + 2) ↦ hle_k1 j.1 (Nat.lt_succ_iff.mp j.2)
        let S_inv : ℝ := ∑ i : Fin (k + 1),
          (k.choose i.1 : ℝ) * (i.1.factorial : ℝ) * Cj ⟨k - i.1 + 1, by omega⟩
        have hS_inv_nn : 0 ≤ S_inv := Finset.sum_nonneg fun i _ ↦ by
          have h1 := hCj_pos ⟨k - i.1 + 1, by omega⟩; positivity
        have hCk_pos := hCj_pos ⟨k, by omega⟩
        let K_step : ℝ := |(d : ℝ) - 1| * S_inv + Cj ⟨k, by omega⟩ + Dp * Myuk ^ (p - 1) + 1
        refine ⟨K_step, by positivity, fun r hr ↦ ?_⟩
        have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
        have hqr_pos : 0 < q_rad r := hq_pos r hr0.le
        have hode_ev : deriv (deriv q_rad) =ᶠ[𝓝 r]
            fun s ↦ -(((d : ℝ) - 1) * ((1 / s) * deriv q_rad s)) + (q_rad s - (q_rad s) ^ p) := by
          filter_upwards [Ioi_mem_nhds hr0] with s hs
          have h := hq_ode s hs
          have hdiv : (((d : ℝ) - 1) / s) * deriv q_rad s =
              ((d : ℝ) - 1) * ((1 / s) * deriv q_rad s) := by ring
          linarith
        have hq_at : ContDiffAt ℝ ∞ q_rad r := hq_smooth.contDiffAt (isOpen_Ioi.mem_nhds hr0)
        have hdq_on : ContDiffOn ℝ ∞ (deriv q_rad) (Ioi 0) :=
          hq_smooth.deriv_of_isOpen isOpen_Ioi (by simp)
        have hdq_at : ContDiffAt ℝ k (deriv q_rad) r :=
          (hdq_on.contDiffAt (isOpen_Ioi.mem_nhds hr0)).of_le (by simp)
        have hinv_at : ContDiffAt ℝ k (fun s : ℝ ↦ 1 / s) r :=
          contDiffAt_const.div contDiffAt_id hr0.ne'
        have hqp_at : ContDiffAt ℝ k (fun s : ℝ ↦ (q_rad s) ^ p) r :=
          (hq_at.of_le (by simp)).rpow_const_of_ne hqr_pos.ne'
        have ht1_at : ContDiffAt ℝ k (fun s : ℝ ↦ -(((d : ℝ) - 1) * ((1 / s) * deriv q_rad s))) r :=
          (contDiffAt_const.mul (hinv_at.mul hdq_at)).neg
        have ht2_at : ContDiffAt ℝ k (q_rad - fun s ↦ (q_rad s) ^ p) r :=
          (hq_at.of_le (by simp)).sub hqp_at
        rw [iteratedDeriv_succ', iteratedDeriv_succ', hode_ev.iteratedDeriv_eq]
        have hadd_eq : iteratedDeriv k
            (fun s ↦ -(((d : ℝ) - 1) * ((1 / s) * deriv q_rad s)) +
              (q_rad s - (q_rad s) ^ p)) r =
            iteratedDeriv k (fun s ↦ -(((d : ℝ) - 1) * ((1 / s) * deriv q_rad s))) r +
              (iteratedDeriv k q_rad r - iteratedDeriv k (fun s ↦ (q_rad s) ^ p) r) := by
          simp only [← iteratedDerivWithin_univ]
          change iteratedDerivWithin k
              ((fun s ↦ -(((d : ℝ) - 1) * ((1 / s) * deriv q_rad s))) +
                (q_rad - fun s ↦ (q_rad s) ^ p)) univ r = _
          rw [iteratedDerivWithin_add (mem_univ r) uniqueDiffOn_univ
            ht1_at.contDiffWithinAt ht2_at.contDiffWithinAt,
            iteratedDerivWithin_sub (mem_univ r) uniqueDiffOn_univ
              (hq_at.of_le (by simp)).contDiffWithinAt hqp_at.contDiffWithinAt]
        rw [hadd_eq]
        have hneg_eq : iteratedDeriv k
            (fun s ↦ -(((d : ℝ) - 1) * ((1 / s) * deriv q_rad s))) r =
            -((d : ℝ) - 1) * iteratedDeriv k (fun s ↦ (1 / s) * deriv q_rad s) r := by
          have hfn : (fun s ↦ -(((d : ℝ) - 1) * ((1 / s) * deriv q_rad s))) =
              fun s ↦ (-((d : ℝ) - 1)) * ((1 / s) * deriv q_rad s) := funext fun _ ↦ by ring
          rw [hfn, iteratedDeriv_const_mul_field]
        rw [hneg_eq, iteratedDeriv_fun_mul hinv_at hdq_at]
        have hinv_sum : |∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * iteratedDeriv i (fun s : ℝ ↦ 1 / s) r *
              iteratedDeriv (k - i) (deriv q_rad) r| ≤ S_inv * q_rad r := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          dsimp only [S_inv]; rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← iteratedDeriv_succ']
          have hinv_i : |iteratedDeriv i.1 (fun s : ℝ ↦ 1 / s) r| ≤ (i.1.factorial : ℝ) := by
            have heq_w := iteratedDerivWithin_one_div i.1 (s := Ioi (0 : ℝ)) isOpen_Ioi hr0
            rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hr0] at heq_w
            rw [heq_w, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (zpow_pos hr0 _)]
            exact mul_le_of_le_one_right (Nat.cast_nonneg _)
              (zpow_le_one_of_nonpos₀ hr (by omega))
          have h2 := hCj ⟨k - i.1 + 1, by omega⟩ r hr
          calc (k.choose i.1 : ℝ) * |iteratedDeriv i.1 (fun s : ℝ ↦ 1 / s) r| *
                |iteratedDeriv (k - i.1 + 1) q_rad r|
              ≤ (k.choose i.1 : ℝ) * (i.1.factorial : ℝ) *
                  (Cj ⟨k - i.1 + 1, by omega⟩ * q_rad r) := by gcongr
            _ = (k.choose i.1 : ℝ) * (i.1.factorial : ℝ) *
                  Cj ⟨k - i.1 + 1, by omega⟩ * q_rad r := by ring
        have hqp_le : |iteratedDeriv k (fun s ↦ (q_rad s) ^ p) r| ≤
            Dp * Myuk ^ (p - 1) * q_rad r := by
          have hp_split : (q_rad r) ^ p = (q_rad r) ^ (p - 1) * q_rad r := by
            rw [← Real.rpow_add_one hqr_pos.ne', sub_add_cancel]
          have hp_mono : (q_rad r) ^ (p - 1) ≤ Myuk ^ (p - 1) :=
            Real.rpow_le_rpow hqr_pos.le (hq_bdd r hr) (by linarith)
          calc |iteratedDeriv k (fun s ↦ (q_rad s) ^ p) r|
              ≤ Dp * ((q_rad r) ^ (p - 1) * q_rad r) := hp_split ▸ hDp r hr
            _ ≤ Dp * (Myuk ^ (p - 1) * q_rad r) := by gcongr
            _ = Dp * Myuk ^ (p - 1) * q_rad r := by ring
        have hqk_le := hCj ⟨k, by omega⟩ r hr
        have htri := (abs_add_le
          (-((d : ℝ) - 1) * ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * iteratedDeriv i (fun s : ℝ ↦ 1 / s) r *
              iteratedDeriv (k - i) (deriv q_rad) r)
          (iteratedDeriv k q_rad r - iteratedDeriv k (fun s ↦ (q_rad s) ^ p) r)).trans
          (add_le_add (by rw [abs_mul, abs_neg]) (abs_sub _ _))
        have hterm1 := mul_le_mul_of_nonneg_left hinv_sum (abs_nonneg ((d : ℝ) - 1))
        dsimp only [K_step]; nlinarith
  -- Exponential decay of `q_rad` and its derivatives on `[1, ∞)`.
  have hq_exp_half : ∀ r : ℝ, 1 ≤ r → q_rad r ≤ Myuk * Real.exp (-(1 / 2 : ℝ) * r) :=
    fun r hr ↦ (hq_exp_le r hr).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hMyuk_pos.le)
  have hg_dec := exists_iteratedFDeriv_exp_decay_of_radial hg_smooth hq_smooth
    (fun x _ ↦ hg_rad x) fun m ↦ by
      obtain ⟨Km, hKm_pos, hKm⟩ := hrad_ratio m
      refine ⟨Km * Myuk, by positivity, fun r hr ↦ (hKm r hr).trans ?_⟩
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hq_exp_half r hr) hKm_pos.le
  -- Smoothness and exponential decay of `y ↦ |g y| ^ (p - 1) * g y = (g y) ^ p`.
  have hnonlin_eq : (fun y ↦ |g y| ^ (p - 1) * g y) = fun y ↦ (g y) ^ p := funext fun y ↦ by
    rw [abs_of_pos (hg_pos y), ← Real.rpow_add_one (hg_pos y).ne', sub_add_cancel]
  have hnonlin_smooth : ContDiff ℝ ∞ (fun y ↦ |g y| ^ (p - 1) * g y) :=
    hnonlin_eq ▸ hg_smooth.rpow_const_of_ne fun y ↦ (hg_pos y).ne'
  have hqp_smooth : ContDiffOn ℝ ∞ (fun r ↦ (q_rad r) ^ p) (Ioi 0) :=
    hq_smooth.rpow_const_of_ne fun r hr ↦ (hq_pos r (mem_Ioi.mp hr).le).ne'
  have hnonlin_dec := exists_iteratedFDeriv_exp_decay_of_radial hnonlin_smooth hqp_smooth
    (fun x _ ↦ by rw [congrFun hnonlin_eq x, hg_rad x]) fun m ↦ by
      obtain ⟨Dm, hDm_pos, hDm⟩ := iteratedDeriv_rpow_ratio_bound hq_smooth
        (fun r hr ↦ hq_pos r hr.le) m (fun j _ ↦ hrad_ratio j) p
      refine ⟨Dm * Myuk ^ p, by positivity, fun r hr ↦ ?_⟩
      have hqr_pos : 0 < q_rad r := hq_pos r (by linarith)
      have hp_split : (q_rad r) ^ p = (q_rad r) ^ (p - 1) * q_rad r := by
        rw [← Real.rpow_add_one hqr_pos.ne', sub_add_cancel]
      have hMyuk_split : Myuk ^ p = Myuk ^ (p - 1) * Myuk := by
        rw [← Real.rpow_add_one hMyuk_pos.ne', sub_add_cancel]
      calc |iteratedDeriv m (fun s ↦ (q_rad s) ^ p) r|
          ≤ Dm * ((q_rad r) ^ (p - 1) * q_rad r) := hp_split ▸ hDm r hr
        _ ≤ Dm * (Myuk ^ (p - 1) * (Myuk * Real.exp (-(1 / 2 : ℝ) * r))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul
              (Real.rpow_le_rpow hqr_pos.le (hq_bdd r hr) (by linarith))
              (hq_exp_half r hr) hqr_pos.le (by positivity)) hDm_pos.le
        _ = Dm * Myuk ^ p * Real.exp (-(1 / 2 : ℝ) * r) := by rw [hMyuk_split]; ring
  exact ⟨hg_smooth, hq_smooth, hrad_ratio, hg_dec, hnonlin_smooth, hnonlin_dec⟩

end ExponentialDecay

/-! ### 3. Pointwise linearized operator identities -/

section LinearizedIdentities

private lemma laplacian_fderiv_apply_eq_fderiv_laplacian {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiff ℝ 3 g) (v x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ fderiv ℝ g y v) x = fderiv ℝ (Δ g) x v := by
  let E := EuclideanSpace ℝ (Fin d)
  let b := stdOrthonormalBasis ℝ E
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hfg2 : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (m := 2) le_rfl
  have hfg_diff : ∀ y : E, DifferentiableAt ℝ (fderiv ℝ g) y :=
    fun y ↦ (hfg2.of_le one_le_two).differentiable one_ne_zero y
  have hfg2_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) x :=
    (hfg2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hf_fst : fderiv ℝ (fun y ↦ fderiv ℝ g y v) = fun y ↦ fderiv ℝ (fderiv ℝ g) y v := by
    funext y; ext w; rw [fderiv_clm_apply (hfg_diff y) (differentiableAt_const v)]
    simpa using (hg2.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v
  have hΔ_lhs : Δ (fun y ↦ fderiv ℝ g y v) x =
      ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x (b i) v (b i) := by
    rw [laplacian_eq_traceL, traceL_apply, hf_fst]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_clm_apply hfg2_diff (differentiableAt_const v)]; simp [b, E]
  have hΔ_rhs : fderiv ℝ (Δ g) x v = ∑ i, fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x v (b i) (b i) := by
    have htr : Δ g = fun y ↦ ∑ i, fderiv ℝ (fderiv ℝ g) y (b i) (b i) :=
      funext fun y ↦ by rw [laplacian_eq_traceL, traceL_apply]
    have hsum_diff : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
        DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ g) y (b i) (b i)) x := fun i _ ↦
      (hfg2_diff.clm_apply (differentiableAt_const (b i))).clm_apply (differentiableAt_const (b i))
    rw [htr, fderiv_fun_sum hsum_diff, _root_.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_clm_apply (hfg2_diff.clm_apply (differentiableAt_const (b i)))
      (differentiableAt_const (b i)), fderiv_clm_apply hfg2_diff (differentiableAt_const (b i))]
    simp
  rw [hΔ_lhs, hΔ_rhs]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact DFunLike.congr_fun ((hfg2.contDiffAt.isSymmSndFDerivAt (by simp)).eq (b i) v) (b i)

private lemma laplacian_inner_gradient_eq {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ 3 g) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ ⟪y, ∇ g y⟫_ℝ) x = 2 * Δ g x + fderiv ℝ (Δ g) x x := by
  let E := EuclideanSpace ℝ (Fin d)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hfg2 : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (m := 2) le_rfl
  have hdecomp : (fun y : E ↦ ⟪y, ∇ g y⟫_ℝ) =
      fun y : E ↦ ∑ i, (innerSL ℝ (b i) y) * (fderiv ℝ g y (b i)) := by
    funext y; rw [← b.sum_inner_mul_inner y (∇ g y)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (b i) y, innerSL_apply_apply, real_inner_comm (∇ g y) (b i),
      inner_gradient_left]
  have hterm_cd : ∀ i, ContDiff ℝ 2 (fun y : E ↦ (innerSL ℝ (b i) y) * (fderiv ℝ g y (b i))) :=
    fun i ↦ (innerSL ℝ (b i)).contDiff.mul (hfg2.clm_apply contDiff_const)
  have hΔ_sum : ∀ (s : Finset (Fin d)),
      Δ (fun y : E ↦ ∑ i ∈ s, (innerSL ℝ (b i) y) * (fderiv ℝ g y (b i))) x =
        ∑ i ∈ s, Δ (fun y : E ↦ (innerSL ℝ (b i) y) * (fderiv ℝ g y (b i))) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 := (hterm_cd a).contDiffAt (x := x)
      have h2 := (ContDiff.sum fun i (_ : i ∈ s) ↦ hterm_cd i).contDiffAt (x := x)
      simp_rw [Finset.sum_insert ha]
      change Δ ((fun y : E ↦ (innerSL ℝ (b a) y) * (fderiv ℝ g y (b a))) +
          (fun y : E ↦ ∑ i ∈ s, (innerSL ℝ (b i) y) * (fderiv ℝ g y (b i)))) x = _
      rw [h1.laplacian_add h2, ih]
  rw [hdecomp, hΔ_sum Finset.univ]
  have hterm_eq : ∀ i, Δ (fun y : E ↦ (innerSL ℝ (b i) y) * (fderiv ℝ g y (b i))) x =
      2 * fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) +
        ⟪x, b i⟫_ℝ * fderiv ℝ (Δ g) x (b i) := fun i ↦ by
    let fi : E → ℝ := innerSL ℝ (b i)
    let hi : E → ℝ := fun y ↦ fderiv ℝ g y (b i)
    have hfi_cd : ContDiffAt ℝ 2 fi x := (innerSL ℝ (b i)).contDiff.contDiffAt
    have hhi_cd : ContDiffAt ℝ 2 hi x := (hfg2.clm_apply contDiff_const).contDiffAt
    rw [hfi_cd.laplacian_fun_mul hhi_cd]
    have hΔ_fi : Δ fi x = 0 := by
      have hdf : fderiv ℝ fi = fun _ ↦ innerSL ℝ (b i) := funext fun _ ↦ (innerSL ℝ (b i)).fderiv
      rw [laplacian_eq_traceL, hdf, fderiv_const_apply, map_zero]
    have hgrad_fi : ∇ fi x = b i := (InnerProductSpace.toDual ℝ E).injective <| by
      rw [gradient, LinearIsometryEquiv.apply_symm_apply, (innerSL ℝ (b i)).fderiv]; rfl
    have hinner_grad : ⟪∇ fi x, ∇ hi x⟫_ℝ = fderiv ℝ hi x (b i) := by
      rw [hgrad_fi, real_inner_comm, inner_gradient_left]
    have hfi_x : fi x = ⟪x, b i⟫_ℝ := by simp [fi, real_inner_comm]
    rw [hΔ_fi, hinner_grad, laplacian_fderiv_apply_eq_fderiv_laplacian hg (b i) x, hfi_x]; ring
  simp_rw [hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum1 : ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) = Δ g x :=
    (laplacian_eq_sum_fderiv_fderiv_apply b
      ((hfg2.of_le one_le_two).differentiable one_ne_zero x)).symm
  have hsum2 : ∑ i, ⟪x, b i⟫_ℝ * fderiv ℝ (Δ g) x (b i) = fderiv ℝ (Δ g) x x := by
    have hx_repr : ∑ i, ⟪x, b i⟫_ℝ • b i = x := by
      simpa only [b.repr_apply_apply, real_inner_comm] using b.sum_repr x
    let Lx : E →L[ℝ] ℝ := fderiv ℝ (Δ g) x
    calc ∑ i, ⟪x, b i⟫_ℝ * Lx (b i)
        = ∑ i, Lx (⟪x, b i⟫_ℝ • b i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      _ = Lx (∑ i, ⟪x, b i⟫_ℝ • b i) := (map_sum Lx _ _).symm
      _ = Lx x := congrArg Lx hx_repr
  rw [hsum1, hsum2]

private lemma fderiv_laplacian_of_semilinearElliptic {d : ℕ} {p : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_c3 : ContDiff ℝ 3 g) (hg_pos : ∀ x, 0 < g x)
    (hg_pde : ∀ x, -Δ g x + g x = (g x) ^ p) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (Δ g) x v = fderiv ℝ g x v - p * (g x) ^ (p - 1) * fderiv ℝ g x v := by
  have hΔ_eq : Δ g = fun y ↦ g y - (g y) ^ p := funext fun y ↦ by linarith [hg_pde y]
  have hg_diff : HasFDerivAt g (fderiv ℝ g x) x :=
    (hg_c3.differentiable (by norm_num) x).hasFDerivAt
  have hpow_diff : HasFDerivAt (fun y ↦ (g y) ^ p) ((p * (g x) ^ (p - 1)) • fderiv ℝ g x) x :=
    (Real.hasStrictDerivAt_rpow_const_of_ne (hg_pos x).ne' (p := p)).hasDerivAt.comp_hasFDerivAt
      x hg_diff
  rw [hΔ_eq, (hg_diff.fun_sub hpow_diff).fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul]

/-- Translational kernel identity: for every positive $C^3$ solution of $-\Delta g + g = g^p$ on
$\mathbb{R}^d$ and every direction $v \in \mathbb{R}^d$, the directional derivative
$\partial_v g(y) = Dg(y)(v)$ lies in the kernel of $-\Delta + 1 - p g^{p-1}$. -/
theorem linearizedDirectionalDeriv_eq_zero {d : ℕ} {p : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_c3 : ContDiff ℝ 3 g)
    (hg_pos : ∀ x, 0 < g x) (hg_pde : ∀ x, -Δ g x + g x = (g x) ^ p)
    (v x : EuclideanSpace ℝ (Fin d)) :
    let dvg := fun y ↦ fderiv ℝ g y v;
    -Δ dvg x + dvg x - p * (g x) ^ (p - 1) * dvg x = 0 := by
  intro dvg
  rw [laplacian_fderiv_apply_eq_fderiv_laplacian hg_c3 v x,
    fderiv_laplacian_of_semilinearElliptic hg_c3 hg_pos hg_pde x v]
  dsimp only [dvg]; ring

/-- General-exponent pointwise formula for the linearized operator $-\Delta + 1 - p g^{p-1}$
applied to the $L^2$-scaling generator $\Lambda_d g(y) = \frac{d}{2} g(y) + \langle y, \nabla g(y)
\rangle_{\mathbb{R}}$ of a positive $C^3$ solution of $-\Delta g + g = g^p$. -/
theorem linearizedScaling_apply {d : ℕ} {p : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_c3 : ContDiff ℝ 3 g)
    (hg_pos : ∀ x, 0 < g x) (hg_pde : ∀ x, -Δ g x + g x = (g x) ^ p)
    (x : EuclideanSpace ℝ (Fin d)) :
    let Λg := fun y ↦ ((d : ℝ) / 2) * g y + ⟪y, ∇ g y⟫_ℝ;
    -Δ Λg x + Λg x - p * (g x) ^ (p - 1) * Λg x =
      -2 * g x + (2 - (p - 1) * ((d : ℝ) / 2)) * (g x) ^ p := by
  intro Λg
  have hg2 : ContDiff ℝ 2 g := hg_c3.of_le (by norm_num)
  have h1_cd : ContDiffAt ℝ 2 (fun y ↦ ((d : ℝ) / 2) * g y) x := (contDiff_const.mul hg2).contDiffAt
  have h2_cd : ContDiffAt ℝ 2 (fun y ↦ ⟪y, ∇ g y⟫_ℝ) x :=
    (contDiff_id.inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
      (hg_c3.fderiv_right (m := 2) le_rfl))).contDiffAt
  have hΔ_Λ : Δ Λg x = ((d : ℝ) / 2) * Δ g x + (2 * Δ g x + fderiv ℝ (Δ g) x x) := by
    change Δ ((fun y ↦ ((d : ℝ) / 2) * g y) + (fun y ↦ ⟪y, ∇ g y⟫_ℝ)) x = _
    rw [h1_cd.laplacian_add h2_cd, laplacian_inner_gradient_eq hg_c3 x]
    have hsmul : (fun y ↦ ((d : ℝ) / 2) * g y) = ((d : ℝ) / 2) • g := rfl
    rw [hsmul, laplacian_smul ((d : ℝ) / 2) hg2.contDiffAt, smul_eq_mul]
  have hΔ_gx : Δ g x = g x - (g x) ^ p := by linarith [hg_pde x]
  have hfd_gx : fderiv ℝ g x x = ⟪x, ∇ g x⟫_ℝ := by rw [real_inner_comm, inner_gradient_left]
  have hp_pow : (g x) ^ (p - 1) * g x = (g x) ^ p := by
    rw [← Real.rpow_add_one (hg_pos x).ne', sub_add_cancel]
  rw [hΔ_Λ, fderiv_laplacian_of_semilinearElliptic hg_c3 hg_pos hg_pde x x, hΔ_gx, hfd_gx]
  dsimp only [Λg]
  calc -(((d : ℝ) / 2) * (g x - (g x) ^ p) +
          (2 * (g x - (g x) ^ p) + (⟪x, ∇ g x⟫_ℝ - p * (g x) ^ (p - 1) * ⟪x, ∇ g x⟫_ℝ))) +
        (((d : ℝ) / 2) * g x + ⟪x, ∇ g x⟫_ℝ) -
        p * (g x) ^ (p - 1) * (((d : ℝ) / 2) * g x + ⟪x, ∇ g x⟫_ℝ)
      = -2 * g x + (((d : ℝ) / 2) + 2) * (g x) ^ p -
          p * ((d : ℝ) / 2) * ((g x) ^ (p - 1) * g x) := by ring
    _ = -2 * g x + (2 - (p - 1) * ((d : ℝ) / 2)) * (g x) ^ p := by rw [hp_pow]; ring

/-- Pointwise linearized scaling identity $L_d \Lambda_d g = -2 g$ at the $L^2$-critical exponent
$(p - 1) d = 4$: for every positive $C^3$ solution of $-\Delta g + g = g^p$ on $\mathbb{R}^d$,
applying $-\Delta + 1 - p g^{p-1}$ to $\Lambda_d g(y) = \frac{d}{2} g(y) + \langle y, \nabla g(y)
\rangle_{\mathbb{R}}$ yields $-2 g$. -/
theorem linearizedScaling_eq_neg_two {d : ℕ} {p : ℝ} (hp_crit : (p - 1) * (d : ℝ) = 4)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_c3 : ContDiff ℝ 3 g)
    (hg_pos : ∀ x, 0 < g x) (hg_pde : ∀ x, -Δ g x + g x = (g x) ^ p)
    (x : EuclideanSpace ℝ (Fin d)) :
    let Λg := fun y ↦ ((d : ℝ) / 2) * g y + ⟪y, ∇ g y⟫_ℝ;
    -Δ Λg x + Λg x - p * (g x) ^ (p - 1) * Λg x = -2 * g x := by
  intro Λg
  have h := linearizedScaling_apply hg_c3 hg_pos hg_pde x
  have hzero : 2 - (p - 1) * ((d : ℝ) / 2) = 0 := by linarith
  dsimp only [Λg] at h ⊢
  rw [h, hzero, zero_mul, add_zero]

/-- Direct $L^2$-critical specialization of `linearizedScaling_eq_neg_two` at $p = 1 + 4 / d$ for
$d \ge 1$: $(-\Delta + 1 - (1 + 4 / d) g^{4 / d})(\Lambda_d g) = -2 g$. -/
theorem linearizedScaling_critExp_eq_neg_two {d : ℕ} (hd : 1 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_c3 : ContDiff ℝ 3 g)
    (hg_pos : ∀ x, 0 < g x)
    (hg_pde : ∀ x, -Δ g x + g x = (g x) ^ (1 + 4 / (d : ℝ)))
    (x : EuclideanSpace ℝ (Fin d)) :
    let Λg := fun y ↦ ((d : ℝ) / 2) * g y + ⟪y, ∇ g y⟫_ℝ;
    -Δ Λg x + Λg x - (1 + 4 / (d : ℝ)) * (g x) ^ (4 / (d : ℝ)) * Λg x = -2 * g x := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hp_crit : ((1 + 4 / (d : ℝ)) - 1) * (d : ℝ) = 4 := by
    rw [add_sub_cancel_left, div_mul_cancel₀ 4 hd_pos.ne']
  simpa only [add_sub_cancel_left] using linearizedScaling_eq_neg_two hp_crit hg_c3 hg_pos hg_pde x

end LinearizedIdentities

/-! ### 4. Concrete one-dimensional quintic hyperbolic-secant soliton benchmark -/

section ConcreteSolitonBenchmark

private lemma kwongSechProfile_six_classical_pde :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ kwongSechProfile 6 ‖x‖) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), 0 < kwongSechProfile 6 ‖x‖) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1),
      -Δ (fun z : EuclideanSpace ℝ (Fin 1) ↦ kwongSechProfile 6 ‖z‖) x +
        kwongSechProfile 6 ‖x‖ = (kwongSechProfile 6 ‖x‖) ^ (5 : ℝ)) := by
  have hp : IsEnergySubcritical 1 6 :=
    isEnergySubcritical_iff.mpr ⟨le_rfl, by norm_num, fun h3 ↦ absurd h3 (by omega)⟩
  have hw₁_sol : IsAutonomousLimitSol 6 1 (weinsteinGroundState 1 le_rfl) := by
    simpa only [Nat.cast_one, div_one, show (2 : ℝ) + 4 = 6 by norm_num] using
      weinsteinGroundState_isAutonomousLimitSol (N := 1) le_rfl
  obtain ⟨g₁, hg₁_c2, -, hg₁_pos, hg₁_pde, hg₁_lim, -⟩ :=
    kwong_classical_regularity_one hp (weinsteinGroundState_ne_zero le_rfl)
      (weinsteinGroundState_ae_nonneg le_rfl) hw₁_sol
  obtain ⟨y₁, hy₁⟩ := kwong_unique_one_dim (by norm_num : (2 : ℝ) < 6)
    hg₁_c2 hg₁_pos hg₁_pde hg₁_lim
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 1), kwongSechProfile 6 ‖x‖ = g₁ (x + y₁) :=
    fun x ↦ by rw [hy₁ (x + y₁), add_sub_cancel_right]
  have htrans_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ kwongSechProfile 6 ‖x‖) =
      fun x ↦ g₁ (x + y₁) := funext hpt
  rw [htrans_eq]
  refine ⟨hg₁_c2.comp (contDiff_id.add contDiff_const), fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hpt x]; exact hg₁_pos (x + y₁)
  · rw [hpt x, congrFun (laplacian_comp_add_right g₁ y₁) x]
    simpa only [show (6 : ℝ) - 1 = 5 by norm_num] using hg₁_pde (x + y₁)

/-- Concrete $d = 1$ ground-state benchmark: the quintic hyperbolic-secant soliton
$x \mapsto \mathrm{kwongSechProfile}(6, \|x\|)$ on $\mathbb{R}^1$ solves $-\Delta g + g = g^5$ and
belongs to $C^\infty(\mathbb{R}^1)$ via `contDiff_infty_of_pos_semilinearElliptic`. -/
theorem contDiff_infty_kwongSechProfile_norm_dim_one :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ kwongSechProfile 6 ‖x‖) := by
  obtain ⟨hg_c2, hg_pos, hg_pde⟩ := kwongSechProfile_six_classical_pde
  exact contDiff_infty_of_pos_semilinearElliptic le_rfl hg_c2 hg_pos hg_pde

/-- Concrete $d = 1$, $p = 5$ ($L^2$-critical generalized KdV) instantiation of
`linearizedScaling_eq_neg_two` on the explicit hyperbolic-secant ground-state profile
$x \mapsto \mathrm{kwongSechProfile}(6, \|x\|)$. -/
theorem linearizedScaling_kwongSechProfile_norm_dim_one_eq_neg_two
    (x : EuclideanSpace ℝ (Fin 1)) :
    let g := fun z : EuclideanSpace ℝ (Fin 1) ↦ kwongSechProfile 6 ‖z‖;
    let Λg := fun y ↦ ((1 : ℝ) / 2) * g y + ⟪y, ∇ g y⟫_ℝ;
    -Δ Λg x + Λg x - 5 * (g x) ^ (4 : ℝ) * Λg x = -2 * g x := by
  obtain ⟨_, hg_pos, hg_pde⟩ := kwongSechProfile_six_classical_pde
  have hg_c3 : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin 1) ↦ kwongSechProfile 6 ‖z‖) :=
    contDiff_infty_kwongSechProfile_norm_dim_one.of_le (by simp)
  simpa only [Nat.cast_one, show (5 : ℝ) - 1 = 4 by norm_num] using
    linearizedScaling_eq_neg_two (d := 1) (p := 5) (by norm_num) hg_c3 hg_pos hg_pde x

end ConcreteSolitonBenchmark
end Papers.arxiv_2608_15086
end
end
