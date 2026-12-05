module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. M. Mallikarjunaiah,
"An HHT-alpha-based finite element framework for wave propagation in constitutively
nonlinear elastic materials", arXiv:2601.04628v1 (2026), https://arxiv.org/abs/2601.04628.
Original paper copyright (c) 2026 S. M. Mallikarjunaiah, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import Papers.arxiv_2601_04628.ScalarConstitutive
public import Papers.arxiv_2601_04628.TensorConstitutive

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-Dimensional Pure-Stress Nonlinear Wave PDE, Sobolev Weak Formulation, and Blow-Up

This module formalizes the dimensional reduction, governing pure-stress nonlinear hyperbolic partial
differential equation, boundary conditions, continuous Sobolev variational formulation, dynamic
Dirichlet lift coset decomposition, and finite-time smooth inertial blow-up from Sections 2.3–3.2
of `arXiv:2601.04628v1`:

* **1D constitutive reduction bridge** (`symMatrixOneEquiv`,
  `symMatrixOneEquiv_strainLimitingOp_id`, `limitingStrainBeta_id_symMatrixOne`,
  `iSup_abs_strainLimiting1D_eq`): canonical linear isometry equivalence between
  `SymMatrix 1` and `ℝ`, exact reduction of the multi-dimensional compliance-based
  operator `strainLimitingOp` under identity compliance to `strainLimiting1D`,
  and exact limiting-strain threshold reduction $\sup_{\sigma \in \mathbb{R}} |\mathfrak{f}(\sigma)|
  = 1 / b$.
* **1D pure-stress wave PDE and clamped-end Neumann stress condition**
  (`SatisfiesMomentumBalance1D`, `stress_wave_pde_of_momentum_balance`,
  `stress_wave_pde_of_zero_bodyForce`, `hasDerivAt_strainLimiting1D_comp`,
  `deriv_strainLimiting1D_comp`, `hasDerivAt_second_strainLimiting1D_comp`,
  `deriv2_strainLimiting1D_comp`, `quasilinear_stress_wave_pde`,
  `quasilinear_stress_wave_pde_zero_bodyForce`,
  `neumann_stress_iff_zero_accel`, `neumann_stress_eq_zero_of_clamped_end`):
  spatial differentiation of 1D linear momentum balance via Schwarz commutation of mixed partials
  $\partial_x \partial_{tt} u = \partial_{tt} \partial_x u$, temporal chain-rule expansion
  $\partial_{tt}[\mathfrak{f}(\sigma)] = \mathfrak{f}'(\sigma)\ddot{\sigma} +
  \mathfrak{f}''(\sigma)\dot{\sigma}^2$, the expanded quasilinear strong form, and equivalence
  between zero boundary particle acceleration and homogeneous Neumann stress gradient.
* **Sobolev trial/test spaces, dynamic Dirichlet lift, and continuous weak formulation**
  (`IsInH1Real`, `stressTestSubmodule`, `stressTrialSet`,
  `dirichletStressLift`, `dirichletStressLift_mem_stressTrialSet`,
  `mem_stressTrialSet_iff_sub_mem_test`, `existsUnique_trial_decomp`,
  `stressWeakResidual`, `stressWeakResidual_eq_integral_of_strong`,
  `stressWeakResidual_eq_zero_of_strong`, `stressWeakResidual_eq_zero_iff`):
  real $H^1(0, L)$ and $H_0^1(0, L)$ spaces built over `TauCeti.IsInH1Interval`, piecewise-$C^1$
  mesh subdivision membership covering conforming Lagrange finite element spaces, affine lift
  decomposition $\mathcal{S}_t = \mathcal{V} + \bar{\sigma}(\cdot, t)$ for oscillatory traction
  loading $\sigma(L, t) = A \sin(\omega t)$, distributional integration by parts over all
  $w \in \mathcal{V}$, and equivalence with the $L^2$-pairing convective-source form.
* **Finite-time saturation obstruction for global smooth inertial evolutions**
  (`not_exists_global_smooth_inertial_ode`,
  `exists_global_smooth_inertial_ode_zero_b`,
  `exists_global_smooth_inertial_ode_zero_rate`): non-existence of globally $C^2$
  solutions on $[0, \infty)$ to the nonlinear inertial ODE
  $\mathfrak{f}'(s)\ddot{s} + \mathfrak{f}''(s)\dot{s}^2 = 0$ whenever $a > 1$, $b > 0$, and
  $\dot{s}(0) \ne 0$, contrasted with global smooth existence at $b = 0$ or $\dot{s}(0) = 0$.

## Main declarations

* `symMatrixOneEquiv`, `symMatrixOneEquiv_def`,
  `symMatrixOneEquiv_apply`, `coe_symMatrixOneEquiv_symm_apply`,
  `symMatrixOneEquiv_symm_apply_entry`, `isSymmetric_id_symMatrixOne`,
  `symMatrixOneEquiv_strainLimitingOp_id`,
  `limitingStrainBeta_id_symMatrixOne`, `iSup_abs_strainLimiting1D_eq`
* `SatisfiesMomentumBalance1D`, `satisfiesMomentumBalance1D_def`,
  `satisfiesMomentumBalance1D_iff`, `stress_wave_pde_of_momentum_balance`,
  `stress_wave_pde_of_zero_bodyForce`, `hasDerivAt_strainLimiting1D_comp`,
  `deriv_strainLimiting1D_comp`, `hasDerivAt_second_strainLimiting1D_comp`,
  `deriv2_strainLimiting1D_comp`, `deriv2_strainLimiting1D_comp_of_contDiff`,
  `quasilinear_stress_wave_pde`, `quasilinear_stress_wave_pde_zero_bodyForce`,
  `neumann_stress_iff_zero_accel`, `neumann_stress_eq_zero_of_clamped_end`
* `IsInH1Real`, `isInH1Real_def`, `isInH1Real_iff`,
  `isInH1Real_of_contDiffOn`, `isInH1Real_of_contDiff`,
  `isInH1Real_of_subdivision`, `stressTestSubmodule`,
  `stressTestSubmodule_def`, `mem_stressTestSubmodule_iff`,
  `mem_stressTestSubmodule_of_contDiff`,
  `mem_stressTestSubmodule_of_subdivision`, `stressTrialSet`,
  `stressTrialSet_def`, `mem_stressTrialSet_iff`,
  `dirichletStressLift`, `dirichletStressLift_def`,
  `dirichletStressLift_apply`, `dirichletStressLift_mem_stressTrialSet`,
  `mem_stressTrialSet_iff_sub_mem_test`, `existsUnique_trial_decomp`
* `stressWeakResidual`, `stressWeakResidual_def`,
  `stressWeakResidual_apply`, `integral_deriv_mul_of_mem_stressTestSubmodule`,
  `stressWeakResidual_eq_integral_of_strong`,
  `stressWeakResidual_eq_zero_of_strong`,
  `stressWeakResidual_eq_integral_of_subdivision`,
  `stressWeakResidual_eq_zero_iff`
* `not_exists_global_smooth_inertial_ode`,
  `exists_global_smooth_inertial_ode_zero_b`,
  `exists_global_smooth_inertial_ode_zero_rate`,
  `exists_nonlinear_stress_wave_pde_witness`

## Source correspondence

* `WaveSLM-draft.tex` (`arXiv:2601.04628v1`):
  * Section 2.3–2.4 (`\label{eq:specific_F}`, Eq. (5),
    lines 253–279): `symMatrixOneEquiv`,
    `symMatrixOneEquiv_strainLimitingOp_id`,
    `limitingStrainBeta_id_symMatrixOne`, `iSup_abs_strainLimiting1D_eq`.
  * Section 2.5–2.6 (`\label{1Dmodel}`, Remark 3, lines 305–405):
    `SatisfiesMomentumBalance1D`, `stress_wave_pde_of_momentum_balance`,
    `stress_wave_pde_of_zero_bodyForce`,
    `hasDerivAt_second_strainLimiting1D_comp`, `deriv2_strainLimiting1D_comp`,
    `quasilinear_stress_wave_pde`, `quasilinear_stress_wave_pde_zero_bodyForce`,
    `neumann_stress_iff_zero_accel`, `neumann_stress_eq_zero_of_clamped_end`.
  * Section 3.1–3.2 (`\label{weak_form}`, Eq. (28), Section 3.2.2, lines 420–462):
    `IsInH1Real`, `stressTestSubmodule`, `stressTrialSet`,
    `dirichletStressLift`, `dirichletStressLift_mem_stressTrialSet`,
    `mem_stressTrialSet_iff_sub_mem_test`, `existsUnique_trial_decomp`,
    `stressWeakResidual`, `stressWeakResidual_eq_integral_of_strong`,
    `stressWeakResidual_eq_zero_of_strong`, `stressWeakResidual_eq_zero_iff`,
    `not_exists_global_smooth_inertial_ode`.

## Formalization Notes

* In Section 2.6.1 (Eq. (18), line 371), the source term $f(x, t)$
  on the right-hand side of $\rho \partial_{tt}\epsilon - \partial_{xx}\sigma = f(x, t)$ equals
  $\rho \partial_x b(x, t)$ in terms of the specific body force $b(x, t)$ of Section 2.5 (line 328),
  not $b(x, t)$ itself when $\rho \ne 1$.
-/

public section

namespace Papers.arxiv_2601_04628

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Multi-Dimensional (`SymMatrix 1`) to One-Dimensional (`ℝ`) Constitutive Bridge -/

section OneDimBridge

local instance instNontrivialSymMatrixOne : Nontrivial (SymMatrix 1) :=
  SymMatrix.nontrivial_of_pos zero_lt_one

private lemma isSelfAdjoint_matrixOf_fin_one (σ : ℝ) :
    IsSelfAdjoint (Matrix.of fun (_ _ : Fin 1) ↦ σ) := by
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp

/-- Canonical linear isometry equivalence identifying the space `SymMatrix 1` of `1 × 1` real
symmetric tensors with `ℝ` via evaluation at the `(0, 0)` matrix entry. -/
noncomputable def symMatrixOneEquiv : SymMatrix 1 ≃ₗᵢ[ℝ] ℝ where
  toFun T := T.1 0 0
  map_add' S T := rfl
  map_smul' c T := rfl
  invFun σ := ⟨Matrix.of fun _ _ ↦ σ, isSelfAdjoint_matrixOf_fin_one σ⟩
  left_inv T := by
    apply Subtype.ext
    ext i j
    fin_cases i
    fin_cases j
    simp
  right_inv σ := rfl
  norm_map' T := by
    have hsq : ‖T‖ ^ 2 = ‖T.1 0 0‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, SymMatrix.inner_eq_trace_mul]
      simp [Matrix.trace, Matrix.mul_apply, sq, Real.norm_eq_abs]
    exact ((sq_eq_sq₀ (norm_nonneg T) (norm_nonneg (T.1 0 0))).mp hsq).symm

/-- Function-level unfolding of `symMatrixOneEquiv`. -/
theorem symMatrixOneEquiv_def :
    (symMatrixOneEquiv : SymMatrix 1 → ℝ) = fun T ↦ T.1 0 0 := by rfl

/-- Evaluation of `symMatrixOneEquiv` at the `(0, 0)` tensor component. -/
@[simp, grind =]
theorem symMatrixOneEquiv_apply (T : SymMatrix 1) :
    symMatrixOneEquiv T = T.1 0 0 := by rfl

/-- Underlying `1 × 1` matrix of `symMatrixOneEquiv.symm σ`. -/
@[simp, grind =]
theorem coe_symMatrixOneEquiv_symm_apply (σ : ℝ) :
    ((symMatrixOneEquiv.symm σ : SymMatrix 1) : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of fun _ _ ↦ σ := by rfl

/-- Entrywise evaluation of `symMatrixOneEquiv.symm σ`. -/
@[simp, grind =]
theorem symMatrixOneEquiv_symm_apply_entry (σ : ℝ) (i j : Fin 1) :
    (symMatrixOneEquiv.symm σ).1 i j = σ := by rfl

/-- Symmetry of the identity linear compliance operator on `SymMatrix 1`. -/
theorem isSymmetric_id_symMatrixOne :
    (ContinuousLinearMap.id ℝ (SymMatrix 1)).toLinearMap.IsSymmetric :=
  fun _ _ ↦ rfl

private lemma inner_id_symMatrixOne_pos {T : SymMatrix 1} (hT : T ≠ 0) :
    0 < ⟪ContinuousLinearMap.id ℝ (SymMatrix 1) T, T⟫_ℝ := by
  rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hT)

/-- Exact dimensional reduction of the Rajagopal compliance-based strain-limiting operator from
`SymMatrix 1` (with unit linear compliance) to the scalar response `strainLimiting1D` for
`0 ≤ b`. -/
theorem symMatrixOneEquiv_strainLimitingOp_id
    (hsym : (ContinuousLinearMap.id ℝ (SymMatrix 1)).toLinearMap.IsSymmetric)
    {a b : ℝ} (hb : 0 ≤ b) (σ : ℝ) :
    symMatrixOneEquiv
        (strainLimitingOp (ContinuousLinearMap.id ℝ (SymMatrix 1)) hsym a b
          (symMatrixOneEquiv.symm σ)) =
      strainLimiting1D a b σ := by
  let idCLM := ContinuousLinearMap.id ℝ (SymMatrix 1)
  let T := symMatrixOneEquiv.symm σ
  have hnorm_sq : ‖idCLM.posPow hsym (1 / 2) T‖ ^ 2 = ‖T‖ ^ 2 := by
    rw [idCLM.norm_posPow_half_sq hsym (fun _ hv ↦ inner_id_symMatrixOne_pos hv) T,
      ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hnorm : ‖idCLM.posPow hsym (1 / 2) T‖ = |σ| := by
    have h1 : ‖idCLM.posPow hsym (1 / 2) T‖ = ‖T‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg T)).mp hnorm_sq
    rw [h1, symMatrixOneEquiv.symm.norm_map σ, Real.norm_eq_abs]
  have hbase_nn : 0 ≤ 1 + (b * |σ|) ^ a :=
    add_nonneg zero_le_one (Real.rpow_nonneg (mul_nonneg hb (abs_nonneg σ)) a)
  rw [strainLimitingOp_def, hnorm, ContinuousLinearMap.id_apply, map_smul,
    symMatrixOneEquiv.apply_symm_apply, smul_eq_mul, Real.rpow_neg hbase_nn, inv_mul_eq_div,
    strainLimiting1D_apply]

/-- For unit linear compliance on `SymMatrix 1`, the multi-dimensional limiting-strain parameter
`limitingStrainBeta` coincides identically with the scalar parameter `b`. -/
theorem limitingStrainBeta_id_symMatrixOne
    (hsym : (ContinuousLinearMap.id ℝ (SymMatrix 1)).toLinearMap.IsSymmetric) (b : ℝ) :
    limitingStrainBeta (ContinuousLinearMap.id ℝ (SymMatrix 1)) hsym b = b := by
  let idCLM := ContinuousLinearMap.id ℝ (SymMatrix 1)
  have hsq : ‖idCLM.posPow hsym (1 / 2)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_posPow_half_sq_eq_norm idCLM hsym (fun _ hv ↦ inner_id_symMatrixOne_pos hv),
      ContinuousLinearMap.norm_id, one_pow]
  have hnorm : ‖idCLM.posPow hsym (1 / 2)‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  rw [limitingStrainBeta_def, hnorm, div_one]

/-- Exact scalar strain supremum `⨆ σ : ℝ, |strainLimiting1D a b σ| = 1 / b` for `0 < a` and
`0 < b`, deduced from the multi-dimensional supremum theorem via `symMatrixOneEquiv`. -/
theorem iSup_abs_strainLimiting1D_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (⨆ σ : ℝ, |strainLimiting1D a b σ|) = 1 / b := by
  let idCLM := ContinuousLinearMap.id ℝ (SymMatrix 1)
  have hfun : (fun σ : ℝ ↦ |strainLimiting1D a b σ|) =
      fun σ : ℝ ↦
        ‖strainLimitingOp idCLM isSymmetric_id_symMatrixOne a b (symMatrixOneEquiv.symm σ)‖ := by
    ext σ
    rw [← symMatrixOneEquiv_strainLimitingOp_id isSymmetric_id_symMatrixOne hb.le σ,
      ← Real.norm_eq_abs, symMatrixOneEquiv.norm_map]
  rw [hfun]
  exact (symMatrixOneEquiv.symm.toEquiv.iSup_comp
    (g := fun T ↦ ‖strainLimitingOp idCLM isSymmetric_id_symMatrixOne a b T‖)).trans <| by
    rw [iSup_norm_strainLimitingOp_eq idCLM isSymmetric_id_symMatrixOne
        (fun _ hv ↦ inner_id_symMatrixOne_pos hv) ha hb,
      limitingStrainBeta_id_symMatrixOne]

end OneDimBridge

/-! ### 2. Pure-Stress Nonlinear Wave PDE, Chain Rule, and Boundary Conditions -/

section PureStressPDE

/-- One-dimensional balance of linear momentum `∂_x σ + ρ b = ρ ∂_{tt} u` across `(x, t) : ℝ × ℝ`
for constant mass density `ρ`, displacement field `u : ℝ × ℝ → ℝ`, Cauchy stress `σ : ℝ → ℝ → ℝ`,
and specific body force `bForce : ℝ → ℝ → ℝ`. -/
def SatisfiesMomentumBalance1D (ρ : ℝ) (u : ℝ × ℝ → ℝ) (σ bForce : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    deriv (fun y ↦ σ y t) x + ρ * bForce x t = ρ * deriv (deriv (fun τ ↦ u (x, τ))) t

/-- Proposition-level unfolding of `SatisfiesMomentumBalance1D`. -/
theorem satisfiesMomentumBalance1D_def (ρ : ℝ) (u : ℝ × ℝ → ℝ) (σ bForce : ℝ → ℝ → ℝ) :
    SatisfiesMomentumBalance1D ρ u σ bForce =
      ∀ x t : ℝ,
        deriv (fun y ↦ σ y t) x + ρ * bForce x t = ρ * deriv (deriv (fun τ ↦ u (x, τ))) t := by rfl

@[simp, grind =]
theorem satisfiesMomentumBalance1D_iff {ρ : ℝ} {u : ℝ × ℝ → ℝ} {σ bForce : ℝ → ℝ → ℝ} :
    SatisfiesMomentumBalance1D ρ u σ bForce ↔
      ∀ x t : ℝ,
        deriv (fun y ↦ σ y t) x + ρ * bForce x t = ρ * deriv (deriv (fun τ ↦ u (x, τ))) t := by rfl

private lemma hasDerivAt_prod_left (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x := by
  have hinl : HasDerivAt (ContinuousLinearMap.inl ℝ ℝ ℝ) (1, 0) x := by
    simpa using (ContinuousLinearMap.inl ℝ ℝ ℝ).hasDerivAt (x := x)
  have hfn : (fun y : ℝ ↦ (y, t)) = fun y : ℝ ↦ (0, t) + ContinuousLinearMap.inl ℝ ℝ ℝ y :=
    funext fun y ↦ Prod.ext (zero_add y).symm (add_zero t).symm
  rw [hfn]
  exact hinl.const_add (0, t)

private lemma hasDerivAt_prod_right (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t := by
  have hinr : HasDerivAt (ContinuousLinearMap.inr ℝ ℝ ℝ) (0, 1) t := by
    simpa using (ContinuousLinearMap.inr ℝ ℝ ℝ).hasDerivAt (x := t)
  have hfn : (fun s : ℝ ↦ (x, s)) = fun s : ℝ ↦ (x, 0) + ContinuousLinearMap.inr ℝ ℝ ℝ s :=
    funext fun s ↦ Prod.ext (add_zero x).symm (zero_add s).symm
  rw [hfn]
  exact hinr.const_add (x, 0)

private lemma hasDerivAt_fst_of_differentiable {v : ℝ × ℝ → ℝ} (hv : Differentiable ℝ v)
    (x t : ℝ) :
    HasDerivAt (fun y ↦ v (y, t)) (fderiv ℝ v (x, t) (1, 0)) x :=
  hv.differentiableAt.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_left x t)

private lemma hasDerivAt_snd_of_differentiable {v : ℝ × ℝ → ℝ} (hv : Differentiable ℝ v)
    (x t : ℝ) :
    HasDerivAt (fun s ↦ v (x, s)) (fderiv ℝ v (x, t) (0, 1)) t :=
  hv.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_prod_right x t)

private lemma hasDerivAt_comm_snd_fst_of_contDiff_two {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 2 v)
    (x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun s ↦ v (y, s)) t)
      (deriv (fun s ↦ deriv (fun y ↦ v (y, s)) x) t) x := by
  have hv_diff : Differentiable ℝ v := hv.differentiable (by decide)
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (m := 1) (by norm_num)
  have hfd_diff : Differentiable ℝ (fderiv ℝ v) := hfd_c1.differentiable one_ne_zero
  have h_snd_eq : (fun y ↦ deriv (fun s ↦ v (y, s)) t) =
      fun y ↦ fderiv ℝ v (y, t) (0, 1) :=
    funext fun y ↦ (hasDerivAt_snd_of_differentiable hv_diff y t).deriv
  have h_fst_eq : (fun s ↦ deriv (fun y ↦ v (y, s)) x) =
      fun s ↦ fderiv ℝ v (x, s) (1, 0) :=
    funext fun s ↦ (hasDerivAt_fst_of_differentiable hv_diff x s).deriv
  let eval01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let eval10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hd_xy : HasDerivAt (fun y ↦ fderiv ℝ v (y, t) (0, 1))
      (fderiv ℝ (fderiv ℝ v) (x, t) (1, 0) (0, 1)) x := by
    have hcomp := (eval01.hasFDerivAt.comp (x, t)
      hfd_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt x (hasDerivAt_prod_left x t)
    simpa [eval01, Function.comp_def] using hcomp
  have hd_yx : HasDerivAt (fun s ↦ fderiv ℝ v (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ v) (x, t) (0, 1) (1, 0)) t := by
    have hcomp := (eval10.hasFDerivAt.comp (x, t)
      hfd_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt t (hasDerivAt_prod_right x t)
    simpa [eval10, Function.comp_def] using hcomp
  have hsymm : fderiv ℝ (fderiv ℝ v) (x, t) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ v) (x, t) (0, 1) (1, 0) :=
    second_derivative_symmetric (fun q ↦ hv_diff.differentiableAt.hasFDerivAt)
      hfd_diff.differentiableAt.hasFDerivAt (1, 0) (0, 1)
  rw [h_snd_eq, h_fst_eq, hd_yx.deriv, ← hsymm]
  exact hd_xy

private lemma hasDerivAt_deriv2_snd_fst_of_contDiff_three {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (x t : ℝ) :
    HasDerivAt (fun y ↦ deriv (deriv (fun τ ↦ u (y, τ))) t)
      (deriv (deriv (fun s ↦ deriv (fun y ↦ u (y, s)) x)) t) x := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu_diff : Differentiable ℝ u := hu2.differentiable (by decide)
  let ut : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ u p (0, 1)
  have hut_c2 : ContDiff ℝ 2 ut :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hu.fderiv_right (m := 2) (by norm_num))
  have hut_eq (y s : ℝ) : deriv (fun τ ↦ u (y, τ)) s = ut (y, s) :=
    (hasDerivAt_snd_of_differentiable hu_diff y s).deriv
  have hfn1 : (fun y ↦ deriv (deriv (fun τ ↦ u (y, τ))) t) =
      fun y ↦ deriv (fun s ↦ ut (y, s)) t :=
    funext fun y ↦ congrArg (fun g ↦ deriv g t) (funext fun s ↦ hut_eq y s)
  have hfn2 : (fun s ↦ deriv (fun y ↦ ut (y, s)) x) =
      deriv (fun s ↦ deriv (fun y ↦ u (y, s)) x) := by
    ext s
    rw [← (hasDerivAt_comm_snd_fst_of_contDiff_two hu2 x s).deriv]
    exact congrArg (fun g ↦ deriv g x) (funext fun y ↦ (hut_eq y s).symm)
  rw [hfn1, ← hfn2]
  exact hasDerivAt_comm_snd_fst_of_contDiff_two hut_c2 x t

/-- **Pure-stress nonlinear wave PDE derivation.**
If `u : ℝ × ℝ → ℝ` is `C^3`, the body force `bForce` is spatially differentiable at each time `t`,
`(u, σ, bForce)` satisfies 1D linear momentum balance, and the linearized strain `∂_x u` obeys the
1D strain-limiting constitutive law `strainLimiting1D a b (σ x t)`, then `σ` satisfies
`∂_{xx} σ + ρ ∂_x bForce = ρ ∂_{tt} [strainLimiting1D a b σ]`. -/
theorem stress_wave_pde_of_momentum_balance {ρ a b : ℝ} {u : ℝ × ℝ → ℝ}
    {σ bForce : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hbForce : ∀ t, Differentiable ℝ (fun y ↦ bForce y t))
    (hmom : SatisfiesMomentumBalance1D ρ u σ bForce)
    (hconst : ∀ x t, deriv (fun y ↦ u (y, t)) x = strainLimiting1D a b (σ x t))
    (x t : ℝ) :
    deriv (deriv (fun y ↦ σ y t)) x + ρ * deriv (fun y ↦ bForce y t) x =
      ρ * deriv (deriv (fun s ↦ strainLimiting1D a b (σ x s))) t := by
  have hschwarz := (hasDerivAt_deriv2_snd_fst_of_contDiff_three hu x t).const_mul ρ
  have hb_deriv : HasDerivAt (fun y ↦ ρ * bForce y t) (ρ * deriv (fun y ↦ bForce y t) x) x :=
    ((hbForce t x).hasDerivAt).const_mul ρ
  have hσ_eq : deriv (fun y ↦ σ y t) =
      fun y ↦ ρ * deriv (deriv (fun τ ↦ u (y, τ))) t - ρ * bForce y t := by
    ext y
    exact eq_sub_of_add_eq (satisfiesMomentumBalance1D_iff.mp hmom y t)
  have hσ_deriv : HasDerivAt (deriv (fun y ↦ σ y t))
      (ρ * deriv (deriv (fun s ↦ deriv (fun y ↦ u (y, s)) x)) t -
        ρ * deriv (fun y ↦ bForce y t) x) x := by
    rw [hσ_eq]
    exact hschwarz.sub hb_deriv
  have hconst_fn : (fun s ↦ deriv (fun y ↦ u (y, s)) x) =
      fun s ↦ strainLimiting1D a b (σ x s) :=
    funext fun s ↦ hconst x s
  rw [hσ_deriv.deriv, hconst_fn]
  ring

/-- Homogeneous pure-stress nonlinear wave equation `∂_{xx} σ = ρ ∂_{tt} [strainLimiting1D a b σ]`
when the body force vanishes (`bForce = 0`). -/
theorem stress_wave_pde_of_zero_bodyForce {ρ a b : ℝ} {u : ℝ × ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hmom : SatisfiesMomentumBalance1D ρ u σ 0)
    (hconst : ∀ x t, deriv (fun y ↦ u (y, t)) x = strainLimiting1D a b (σ x t))
    (x t : ℝ) :
    deriv (deriv (fun y ↦ σ y t)) x =
      ρ * deriv (deriv (fun s ↦ strainLimiting1D a b (σ x s))) t := by
  have h := stress_wave_pde_of_momentum_balance hu (fun _ ↦ differentiable_const (0 : ℝ))
    hmom hconst x t
  simpa using h

/-- First-order temporal chain rule for `τ ↦ strainLimiting1D a b (s τ)` when `0 < a` and
`0 ≤ b`. -/
theorem hasDerivAt_strainLimiting1D_comp {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {s : ℝ → ℝ} {ds t : ℝ} (hs : HasDerivAt s ds t) :
    HasDerivAt (fun τ ↦ strainLimiting1D a b (s τ))
      (tangentCompliance1D a b (s t) * ds) t :=
  (hasDerivAt_strainLimiting1D ha hb (s t)).comp t hs

/-- Pointwise first derivative formula `∂_t [strainLimiting1D a b (s t)] =
tangentCompliance1D a b (s t) * deriv s t` for `0 < a`, `0 ≤ b`, and `DifferentiableAt ℝ s t`. -/
theorem deriv_strainLimiting1D_comp {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {s : ℝ → ℝ} {t : ℝ} (hs : DifferentiableAt ℝ s t) :
    deriv (fun τ ↦ strainLimiting1D a b (s τ)) t =
      tangentCompliance1D a b (s t) * deriv s t :=
  (hasDerivAt_strainLimiting1D_comp ha hb hs.hasDerivAt).deriv

/-- Second-order temporal chain rule (`HasDerivAt` form) expanding the derivative of
`deriv (fun τ ↦ strainLimiting1D a b (s τ))` into state-dependent mass and quadratic stress-rate
terms for `1 < a` and `0 ≤ b`. -/
theorem hasDerivAt_second_strainLimiting1D_comp {a b : ℝ} (ha : 1 < a) (hb : 0 ≤ b)
    {s : ℝ → ℝ} {t : ℝ} (hs : Differentiable ℝ s) (hds : DifferentiableAt ℝ (deriv s) t) :
    HasDerivAt (deriv (fun τ ↦ strainLimiting1D a b (s τ)))
      (tangentCompliance1D a b (s t) * deriv (deriv s) t +
        secondCompliance1D a b (s t) * (deriv s t) ^ 2) t := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hfn : deriv (fun τ ↦ strainLimiting1D a b (s τ)) =
      fun τ ↦ tangentCompliance1D a b (s τ) * deriv s τ :=
    funext fun τ ↦ deriv_strainLimiting1D_comp ha0 hb (hs τ)
  rw [hfn]
  have h1 : HasDerivAt (fun τ ↦ tangentCompliance1D a b (s τ))
      (secondCompliance1D a b (s t) * deriv s t) t :=
    (hasDerivAt_tangentCompliance1D ha hb (s t)).comp t (hs t).hasDerivAt
  refine (h1.mul hds.hasDerivAt).congr_deriv ?_
  ring

/-- Second-order temporal chain-rule identity `∂_{tt} [strainLimiting1D a b (s t)] =
tangentCompliance1D a b (s t) * ∂_{tt} s t + secondCompliance1D a b (s t) * (∂_t s t) ^ 2` for
`1 < a`, `0 ≤ b`, `Differentiable ℝ s`, and `DifferentiableAt ℝ (deriv s) t`. -/
theorem deriv2_strainLimiting1D_comp {a b : ℝ} (ha : 1 < a) (hb : 0 ≤ b)
    {s : ℝ → ℝ} {t : ℝ} (hs : Differentiable ℝ s) (hds : DifferentiableAt ℝ (deriv s) t) :
    deriv (deriv (fun τ ↦ strainLimiting1D a b (s τ))) t =
      tangentCompliance1D a b (s t) * deriv (deriv s) t +
        secondCompliance1D a b (s t) * (deriv s t) ^ 2 :=
  (hasDerivAt_second_strainLimiting1D_comp ha hb hs hds).deriv

/-- Specialization of `deriv2_strainLimiting1D_comp` to `ContDiff ℝ 2 s`. -/
theorem deriv2_strainLimiting1D_comp_of_contDiff {a b : ℝ} (ha : 1 < a) (hb : 0 ≤ b)
    {s : ℝ → ℝ} (hs : ContDiff ℝ 2 s) (t : ℝ) :
    deriv (deriv (fun τ ↦ strainLimiting1D a b (s τ))) t =
      tangentCompliance1D a b (s t) * deriv (deriv s) t +
        secondCompliance1D a b (s t) * (deriv s t) ^ 2 := by
  have hs_c1 : ContDiff ℝ 1 (deriv s) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) s from hs)).2.2
  exact deriv2_strainLimiting1D_comp ha hb (hs.differentiable (by decide))
    (hs_c1.differentiable one_ne_zero t)

/-- **Expanded quasilinear strong form of the 1D stress wave PDE.**
For `1 < a`, `0 ≤ b`, `C^3` displacement `u`, temporally `C^2` stress `σ`, and spatially
differentiable body force `bForce` obeying 1D momentum balance and the strain-limiting constitutive
law, `ρ (f'(σ) ∂_{tt} σ + f''(σ) (∂_t σ)^2) - ∂_{xx} σ = ρ ∂_x bForce`. -/
theorem quasilinear_stress_wave_pde {ρ a b : ℝ} (ha : 1 < a) (hb : 0 ≤ b)
    {u : ℝ × ℝ → ℝ} {σ bForce : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hσ : ∀ x, ContDiff ℝ 2 (fun s ↦ σ x s))
    (hbForce : ∀ t, Differentiable ℝ (fun y ↦ bForce y t))
    (hmom : SatisfiesMomentumBalance1D ρ u σ bForce)
    (hconst : ∀ x t, deriv (fun y ↦ u (y, t)) x = strainLimiting1D a b (σ x t))
    (x t : ℝ) :
    ρ * (tangentCompliance1D a b (σ x t) * deriv (deriv (fun s ↦ σ x s)) t +
        secondCompliance1D a b (σ x t) * (deriv (fun s ↦ σ x s) t) ^ 2) -
      deriv (deriv (fun y ↦ σ y t)) x =
      ρ * deriv (fun y ↦ bForce y t) x := by
  have hpde := stress_wave_pde_of_momentum_balance hu hbForce hmom hconst x t
  rw [deriv2_strainLimiting1D_comp_of_contDiff ha hb (hσ x) t] at hpde
  linarith

/-- Homogeneous expanded quasilinear stress wave equation when `bForce = 0`:
`∂_{xx} σ = ρ f'(σ) ∂_{tt} σ + ρ f''(σ) (∂_t σ)^2`. -/
theorem quasilinear_stress_wave_pde_zero_bodyForce {ρ a b : ℝ} (ha : 1 < a) (hb : 0 ≤ b)
    {u : ℝ × ℝ → ℝ} {σ : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hσ : ∀ x, ContDiff ℝ 2 (fun s ↦ σ x s))
    (hmom : SatisfiesMomentumBalance1D ρ u σ 0)
    (hconst : ∀ x t, deriv (fun y ↦ u (y, t)) x = strainLimiting1D a b (σ x t))
    (x t : ℝ) :
    deriv (deriv (fun y ↦ σ y t)) x =
      ρ * tangentCompliance1D a b (σ x t) * deriv (deriv (fun s ↦ σ x s)) t +
        ρ * secondCompliance1D a b (σ x t) * (deriv (fun s ↦ σ x s) t) ^ 2 := by
  have h := quasilinear_stress_wave_pde ha hb hu hσ
    (fun _ ↦ differentiable_const (0 : ℝ)) hmom hconst x t
  have h0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := deriv_const x (0 : ℝ)
  change _ = ρ * deriv (fun _ : ℝ ↦ (0 : ℝ)) x at h
  rw [h0, mul_zero] at h
  linarith

/-- Under 1D momentum balance at `(x₀, t)` with zero body force `bForce x₀ t = 0` and nonzero mass
density `ρ ≠ 0`, the homogeneous Neumann stress condition `∂_x σ(x₀, t) = 0` holds if and only if
the particle acceleration `∂_{tt} u(x₀, t)` vanishes. -/
theorem neumann_stress_iff_zero_accel {ρ x₀ t : ℝ} {u : ℝ × ℝ → ℝ}
    {σ bForce : ℝ → ℝ → ℝ} (hρ : ρ ≠ 0) (hb₀ : bForce x₀ t = 0)
    (hmom : deriv (fun y ↦ σ y t) x₀ + ρ * bForce x₀ t =
      ρ * deriv (deriv (fun s ↦ u (x₀, s))) t) :
    deriv (fun y ↦ σ y t) x₀ = 0 ↔ deriv (deriv (fun s ↦ u (x₀, s))) t = 0 := by
  rw [hb₀, mul_zero, add_zero] at hmom
  rw [hmom, mul_eq_zero, or_iff_right hρ]

/-- Clamped-end boundary corollary: if `u(x₀, s) = 0` for all times `s` and `bForce x₀ t = 0`, then
1D momentum balance at `(x₀, t)` implies the homogeneous Neumann stress condition
`∂_x σ(x₀, t) = 0`. -/
theorem neumann_stress_eq_zero_of_clamped_end {ρ x₀ t : ℝ} {u : ℝ × ℝ → ℝ}
    {σ bForce : ℝ → ℝ → ℝ} (hb₀ : bForce x₀ t = 0)
    (hmom : deriv (fun y ↦ σ y t) x₀ + ρ * bForce x₀ t =
      ρ * deriv (deriv (fun s ↦ u (x₀, s))) t)
    (hclamp : ∀ s, u (x₀, s) = 0) :
    deriv (fun y ↦ σ y t) x₀ = 0 := by
  have hu0 : (fun s ↦ u (x₀, s)) = fun _ ↦ 0 := funext hclamp
  rw [hb₀, mul_zero, add_zero, hu0] at hmom
  simpa using hmom

end PureStressPDE

/-! ### 3. Sobolev Trial/Test Spaces, Dynamic Dirichlet Lift, and Weak Formulation -/

section WeakFormulation

private lemma deriv_ofReal_comp (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y : ℝ ↦ (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun y : ℝ ↦ (f y : ℂ)) x := fun hc ↦
      hf (by
        have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc.hasDerivAt).differentiableAt
        simpa [Function.comp_def] using hre)
    rw [deriv_zero_of_not_differentiableAt hnc, deriv_zero_of_not_differentiableAt hf,
      Complex.ofReal_zero]

/-- Membership predicate for the real first-order Sobolev space `H^1(0, L)`, defined via complex
scalar embedding into `TauCeti.IsInH1Interval 0 L`. -/
def IsInH1Real (L : ℝ) (w : ℝ → ℝ) : Prop :=
  TauCeti.IsInH1Interval 0 L (fun x ↦ (w x : ℂ))

/-- Proposition-level unfolding of `IsInH1Real`. -/
theorem isInH1Real_def (L : ℝ) (w : ℝ → ℝ) :
    IsInH1Real L w = TauCeti.IsInH1Interval 0 L (fun x ↦ (w x : ℂ)) := by rfl

@[simp, grind =]
theorem isInH1Real_iff {L : ℝ} {w : ℝ → ℝ} :
    IsInH1Real L w ↔ TauCeti.IsInH1Interval 0 L (fun x ↦ (w x : ℂ)) := by rfl

/-- Every `w` satisfying `IsInH1Real L w` is continuous on the closed interval `Icc 0 L`. -/
theorem IsInH1Real.continuousOn {L : ℝ} {w : ℝ → ℝ} (hw : IsInH1Real L w) :
    ContinuousOn w (Icc 0 L) := by
  simpa [Function.comp_def] using
    Complex.continuous_re.comp_continuousOn (isInH1Real_iff.mp hw).continuousOn

/-- The zero function belongs to `IsInH1Real L`. -/
theorem isInH1Real_zero (L : ℝ) : IsInH1Real L 0 := by
  have h0 : (fun x : ℝ ↦ (((0 : ℝ → ℝ) x : ℝ) : ℂ)) = 0 := by ext; simp
  rw [isInH1Real_iff, h0]
  exact TauCeti.isInH1Interval_zero 0 L

/-- Every constant function belongs to `IsInH1Real L`. -/
theorem isInH1Real_const (L c : ℝ) : IsInH1Real L (fun _ ↦ c) := by
  rw [isInH1Real_iff]
  exact TauCeti.isInH1Interval_const 0 L (c : ℂ)

/-- Closure of `IsInH1Real L` under addition. -/
theorem IsInH1Real.add {L : ℝ} {u v : ℝ → ℝ} (hu : IsInH1Real L u) (hv : IsInH1Real L v) :
    IsInH1Real L (u + v) := by
  rw [isInH1Real_iff] at hu hv ⊢
  simpa [Pi.add_def] using hu.add hv

/-- Closure of `IsInH1Real L` under negation. -/
theorem IsInH1Real.neg {L : ℝ} {u : ℝ → ℝ} (hu : IsInH1Real L u) :
    IsInH1Real L (-u) := by
  rw [isInH1Real_iff] at hu ⊢
  simpa [Pi.neg_def] using hu.neg

/-- Closure of `IsInH1Real L` under subtraction. -/
theorem IsInH1Real.sub {L : ℝ} {u v : ℝ → ℝ} (hu : IsInH1Real L u) (hv : IsInH1Real L v) :
    IsInH1Real L (u - v) := by
  rw [isInH1Real_iff] at hu hv ⊢
  simpa [Pi.sub_def] using hu.sub hv

/-- Closure of `IsInH1Real L` under real scalar multiplication. -/
theorem IsInH1Real.const_smul {L : ℝ} {u : ℝ → ℝ} (hu : IsInH1Real L u) (c : ℝ) :
    IsInH1Real L (c • u) := by
  rw [isInH1Real_iff] at hu ⊢
  simpa [Pi.smul_def, smul_eq_mul] using hu.const_smul (c : ℂ)

/-- Every `C^1` function on `Icc 0 L` belongs to `IsInH1Real L`. -/
theorem isInH1Real_of_contDiffOn {L : ℝ} {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 L)) :
    IsInH1Real L w :=
  isInH1Real_iff.mpr
    (TauCeti.isInH1Interval_of_contDiffOn (Complex.ofRealCLM.contDiff.comp_contDiffOn hw))

/-- Every globally `C^1` function `w : ℝ → ℝ` belongs to `IsInH1Real L`. -/
theorem isInH1Real_of_contDiff {L : ℝ} {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    IsInH1Real L w :=
  isInH1Real_of_contDiffOn hw.contDiffOn

/-- Piecewise-`C^1` gluing into `IsInH1Real L` across a strict interval subdivision of `[0, L]`. -/
theorem isInH1Real_of_subdivision {N : ℕ} {L : ℝ} {y : Fin (N + 1) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y 0 L) {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 L))
    (hd : ∀ j : Fin N, ∀ x ∈ Ioo (y j.castSucc) (y j.succ), HasDerivAt w (g x) x)
    (hg : ∀ j : Fin N, ContinuousOn g (Icc (y j.castSucc) (y j.succ))) :
    IsInH1Real L w := by
  rw [isInH1Real_iff]
  refine TauCeti.isInH1Interval_of_subdivision_continuousOn (g := fun x ↦ (g x : ℂ)) hy
    (Complex.continuous_ofReal.comp_continuousOn hw)
    (fun j x hx ↦ ?_)
    (fun j ↦ Complex.continuous_ofReal.comp_continuousOn (hg j))
  simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hd j x hx)

/-- Homogeneous Dirichlet Sobolev test space `𝒱 = H_0^1(0, L)` consisting of functions in
`IsInH1Real L` that vanish at `x = 0` and `x = L`. -/
def stressTestSubmodule (L : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {w : ℝ → ℝ | IsInH1Real L w ∧ w 0 = 0 ∧ w L = 0}
  zero_mem' := ⟨isInH1Real_zero L, rfl, rfl⟩
  add_mem' hu hv := ⟨hu.1.add hv.1, by simp [hu.2.1, hv.2.1], by simp [hu.2.2, hv.2.2]⟩
  smul_mem' c _ hu := ⟨hu.1.const_smul c, by simp [hu.2.1], by simp [hu.2.2]⟩

/-- Carrier-set unfolding of `stressTestSubmodule`. -/
theorem stressTestSubmodule_def (L : ℝ) :
    (stressTestSubmodule L : Set (ℝ → ℝ)) =
      {w : ℝ → ℝ | IsInH1Real L w ∧ w 0 = 0 ∧ w L = 0} := by rfl

@[simp, grind =]
theorem mem_stressTestSubmodule_iff {L : ℝ} {w : ℝ → ℝ} :
    w ∈ stressTestSubmodule L ↔ IsInH1Real L w ∧ w 0 = 0 ∧ w L = 0 := by rfl

/-- Equivalence between `stressTestSubmodule L` and `TauCeti.IsInH1ZeroInterval 0 L` under real-to-ℂ
coercion. -/
theorem mem_stressTestSubmodule_iff_isInH1ZeroInterval {L : ℝ} {w : ℝ → ℝ} :
    w ∈ stressTestSubmodule L ↔ TauCeti.IsInH1ZeroInterval 0 L (fun x ↦ (w x : ℂ)) := by
  rw [mem_stressTestSubmodule_iff, TauCeti.isInH1ZeroInterval_iff, isInH1Real_iff,
    Complex.ofReal_eq_zero, Complex.ofReal_eq_zero]

/-- Every `C^1` function `w : ℝ → ℝ` with `w 0 = 0` and `w L = 0` belongs to
`stressTestSubmodule L`. -/
theorem mem_stressTestSubmodule_of_contDiff {L : ℝ} {w : ℝ → ℝ}
    (hw : ContDiff ℝ 1 w) (h0 : w 0 = 0) (hL : w L = 0) :
    w ∈ stressTestSubmodule L :=
  ⟨isInH1Real_of_contDiff hw, h0, hL⟩

/-- Every continuous function on `[0, L]` with `w 0 = 0`, `w L = 0` that is piecewise `C^1` along a
strict interval subdivision of `[0, L]` belongs to `stressTestSubmodule L` (covering smooth test
functions and all conforming Lagrange finite element test functions). -/
theorem mem_stressTestSubmodule_of_subdivision {N : ℕ} {L : ℝ} {y : Fin (N + 1) → ℝ}
    (hy : Order.IsStrictIntervalSubdivision y 0 L) {w g : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 L)) (h0 : w 0 = 0) (hL : w L = 0)
    (hd : ∀ j : Fin N, ∀ x ∈ Ioo (y j.castSucc) (y j.succ), HasDerivAt w (g x) x)
    (hg : ∀ j : Fin N, ContinuousOn g (Icc (y j.castSucc) (y j.succ))) :
    w ∈ stressTestSubmodule L :=
  ⟨isInH1Real_of_subdivision hy hw hd hg, h0, hL⟩

/-- Time-dependent Sobolev trial set `𝒮_t` for the 1D stress wave IBVP with stress-free left end
`σ 0 = 0` and oscillatory traction `σ L = A * sin(ω * t)` at `x = L`. -/
def stressTrialSet (L A ω t : ℝ) : Set (ℝ → ℝ) :=
  {σ : ℝ → ℝ | IsInH1Real L σ ∧ σ 0 = 0 ∧ σ L = A * Real.sin (ω * t)}

/-- Set unfolding of `stressTrialSet`. -/
theorem stressTrialSet_def (L A ω t : ℝ) :
    stressTrialSet L A ω t =
      {σ : ℝ → ℝ | IsInH1Real L σ ∧ σ 0 = 0 ∧ σ L = A * Real.sin (ω * t)} := by rfl

@[simp, grind =]
theorem mem_stressTrialSet_iff {L A ω t : ℝ} {σ : ℝ → ℝ} :
    σ ∈ stressTrialSet L A ω t ↔
      IsInH1Real L σ ∧ σ 0 = 0 ∧ σ L = A * Real.sin (ω * t) := by rfl

/-- Explicit affine Dirichlet lift `(x / L) * (A * sin(ω * t))` interpolating the instantaneous
boundary stress values `0` at `x = 0` and `A * sin(ω * t)` at `x = L`. -/
noncomputable def dirichletStressLift (L A ω t x : ℝ) : ℝ :=
  (x / L) * (A * Real.sin (ω * t))

/-- Function-level unfolding of `dirichletStressLift`. -/
theorem dirichletStressLift_def (L A ω t : ℝ) :
    dirichletStressLift L A ω t = fun x ↦ (x / L) * (A * Real.sin (ω * t)) := by rfl

@[simp, grind =]
theorem dirichletStressLift_apply (L A ω t x : ℝ) :
    dirichletStressLift L A ω t x = (x / L) * (A * Real.sin (ω * t)) := by rfl

/-- Smooth (`C^∞`) spatial regularity of `dirichletStressLift L A ω t`. -/
theorem contDiff_dirichletStressLift (L A ω t : ℝ) :
    ContDiff ℝ ⊤ (dirichletStressLift L A ω t) := by
  rw [dirichletStressLift_def]
  exact (contDiff_id.div_const L).mul contDiff_const

/-- For `0 < L`, `dirichletStressLift L A ω t` belongs to the trial set `stressTrialSet L A ω t`. -/
theorem dirichletStressLift_mem_stressTrialSet {L : ℝ} (hL : 0 < L) (A ω t : ℝ) :
    dirichletStressLift L A ω t ∈ stressTrialSet L A ω t := by
  rw [mem_stressTrialSet_iff]
  refine ⟨isInH1Real_of_contDiff ((contDiff_dirichletStressLift L A ω t).of_le le_top), ?_, ?_⟩
  · simp
  · rw [dirichletStressLift_apply, div_self hL.ne', one_mul]

/-- Affine coset characterization of the trial space for `0 < L`: a function `σ` belongs to
`stressTrialSet L A ω t` if and only if `σ - dirichletStressLift L A ω t` belongs to
`stressTestSubmodule L`. -/
theorem mem_stressTrialSet_iff_sub_mem_test {L : ℝ} (hL : 0 < L) {A ω t : ℝ} {σ : ℝ → ℝ} :
    σ ∈ stressTrialSet L A ω t ↔
      σ - dirichletStressLift L A ω t ∈ stressTestSubmodule L := by
  have hlift := mem_stressTrialSet_iff.mp (dirichletStressLift_mem_stressTrialSet hL A ω t)
  rw [mem_stressTrialSet_iff, mem_stressTestSubmodule_iff]
  refine ⟨fun hσ ↦ ⟨hσ.1.sub hlift.1, ?_, ?_⟩, fun hv ↦ ?_⟩
  · rw [Pi.sub_apply, hσ.2.1, hlift.2.1, sub_self]
  · rw [Pi.sub_apply, hσ.2.2, hlift.2.2, sub_self]
  · have hsum : σ = (σ - dirichletStressLift L A ω t) + dirichletStressLift L A ω t :=
      (sub_add_cancel σ _).symm
    refine ⟨hsum ▸ hv.1.add hlift.1, ?_, ?_⟩
    · calc
        σ 0 = (σ - dirichletStressLift L A ω t) 0 + dirichletStressLift L A ω t 0 := by simp
        _ = 0 := by rw [hv.2.1, hlift.2.1, add_zero]
    · calc
        σ L = (σ - dirichletStressLift L A ω t) L + dirichletStressLift L A ω t L := by simp
        _ = A * Real.sin (ω * t) := by rw [hv.2.2, hlift.2.2, zero_add]

/-- Existence and uniqueness of the homogeneous-plus-lift trial decomposition `σ = v + σ̄` with
`v ∈ stressTestSubmodule L` for any `σ ∈ stressTrialSet L A ω t` when `0 < L`. -/
theorem existsUnique_trial_decomp {L : ℝ} (hL : 0 < L) {A ω t : ℝ} {σ : ℝ → ℝ}
    (hσ : σ ∈ stressTrialSet L A ω t) :
    ∃! v : ℝ → ℝ, v ∈ stressTestSubmodule L ∧ σ = v + dirichletStressLift L A ω t := by
  refine ⟨σ - dirichletStressLift L A ω t,
    ⟨(mem_stressTrialSet_iff_sub_mem_test hL).mp hσ, (sub_add_cancel σ _).symm⟩, ?_⟩
  rintro v ⟨-, rfl⟩
  exact (add_sub_cancel_right v _).symm

/-- Continuous Galerkin weak residual functional on `(0, L)` pairing `(σ, dσ, ddσ)` against a test
function `w`:
`(∫ x in 0..L, w x * ρ * (f'(σ x) * ddσ x + f''(σ x) * (dσ x)^2)) + ∫ x in 0..L, w' x * σ' x`. -/
noncomputable def stressWeakResidual (L ρ a b : ℝ) (σ dσ ddσ w : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L,
      w x * ρ * (tangentCompliance1D a b (σ x) * ddσ x + secondCompliance1D a b (σ x) * (dσ x) ^ 2))
    + ∫ x in (0 : ℝ)..L, deriv w x * deriv σ x

/-- Unfolding of `stressWeakResidual`. -/
theorem stressWeakResidual_def (L ρ a b : ℝ) (σ dσ ddσ w : ℝ → ℝ) :
    stressWeakResidual L ρ a b σ dσ ddσ w =
      (∫ x in (0 : ℝ)..L,
          w x * ρ *
            (tangentCompliance1D a b (σ x) * ddσ x +
              secondCompliance1D a b (σ x) * (dσ x) ^ 2)) +
        ∫ x in (0 : ℝ)..L, deriv w x * deriv σ x := by rfl

@[simp, grind =]
theorem stressWeakResidual_apply (L ρ a b : ℝ) (σ dσ ddσ w : ℝ → ℝ) :
    stressWeakResidual L ρ a b σ dσ ddσ w =
      (∫ x in (0 : ℝ)..L,
          w x * ρ *
            (tangentCompliance1D a b (σ x) * ddσ x +
              secondCompliance1D a b (σ x) * (dσ x) ^ 2)) +
        ∫ x in (0 : ℝ)..L, deriv w x * deriv σ x := by rfl

/-- Real Sobolev integration by parts on `[0, L]`: for `0 ≤ L`, `u` in `IsInH1Real L`, and
`w ∈ stressTestSubmodule L`, `∫ x in 0..L, deriv u x * w x = -∫ x in 0..L, u x * deriv w x`. -/
theorem integral_deriv_mul_of_mem_stressTestSubmodule {L : ℝ} (hL : 0 ≤ L)
    {u w : ℝ → ℝ} (hu : IsInH1Real L u) (hw : w ∈ stressTestSubmodule L) :
    (∫ x in (0 : ℝ)..L, deriv u x * w x) = -∫ x in (0 : ℝ)..L, u x * deriv w x := by
  have hc := TauCeti.integral_deriv_mul_star_of_h1Zero hL (isInH1Real_iff.mp hu)
    (mem_stressTestSubmodule_iff_isInH1ZeroInterval.mp hw)
  have h1 : (∫ x in (0 : ℝ)..L,
      deriv (fun y : ℝ ↦ (u y : ℂ)) x * star ((w x : ℂ))) =
      ((∫ x in (0 : ℝ)..L, deriv u x * w x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    congr 1
    ext x
    rw [deriv_ofReal_comp, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  have h2 : (∫ x in (0 : ℝ)..L,
      (u x : ℂ) * star (deriv (fun y : ℝ ↦ (w y : ℂ)) x)) =
      ((∫ x in (0 : ℝ)..L, u x * deriv w x : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    congr 1
    ext x
    rw [deriv_ofReal_comp, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [h1, h2, ← Complex.ofReal_neg] at hc
  exact Complex.ofReal_injective hc

private lemma ae_uIoc_mem_Ioo {L : ℝ} (hL : 0 < L) :
    ∀ᵐ x ∂volume, x ∈ uIoc 0 L → x ∈ Ioo 0 L := by
  rw [uIoc_of_le hL.le, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton L)
  simp only [Set.mem_ofPred_eq, not_imp, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hx
  exact le_antisymm hx.1.2 (hx.2.resolve_left (not_le_of_gt hx.1.1))

/-- **Continuous weak formulation via Sobolev integration by parts.**
For `0 < L`, `ContDiffOn ℝ 2 σ (Icc 0 L)`, continuous source `f` on `Icc 0 L` satisfying the strong
PDE `ρ (f'(σ) ddσ + f''(σ) dσ^2) - ∂_{xx} σ = f` on `Icc 0 L`, and **any** test function
`w ∈ stressTestSubmodule L`, `stressWeakResidual L ρ a b σ dσ ddσ w = ∫ x in 0..L, w x * f x`. -/
theorem stressWeakResidual_eq_integral_of_strong {L ρ a b : ℝ} (hL : 0 < L)
    {σ dσ ddσ f w : ℝ → ℝ} (hσ : ContDiffOn ℝ 2 σ (Icc 0 L))
    (hf : ContinuousOn f (Icc 0 L))
    (hpde : ∀ x ∈ Icc 0 L,
      ρ * (tangentCompliance1D a b (σ x) * ddσ x + secondCompliance1D a b (σ x) * (dσ x) ^ 2) -
        deriv (deriv σ) x = f x)
    (hw : w ∈ stressTestSubmodule L) :
    stressWeakResidual L ρ a b σ dσ ddσ w = ∫ x in (0 : ℝ)..L, w x * f x := by
  have huniq : UniqueDiffOn ℝ (Icc 0 L) := uniqueDiffOn_Icc hL
  let g₁ : ℝ → ℝ := derivWithin σ (Icc 0 L)
  let g₂ : ℝ → ℝ := derivWithin g₁ (Icc 0 L)
  have hg₁_c1 : ContDiffOn ℝ 1 g₁ (Icc 0 L) := hσ.derivWithin huniq (by norm_num)
  have hg₂_cont : ContinuousOn g₂ (Icc 0 L) := hg₁_c1.continuousOn_derivWithin huniq le_rfl
  have hg₁_h1 : IsInH1Real L g₁ := isInH1Real_of_contDiffOn hg₁_c1
  have hw_cont : ContinuousOn w (Icc 0 L) := (mem_stressTestSubmodule_iff.mp hw).1.continuousOn
  have hg₁_eq_Ioo : ∀ x ∈ Ioo 0 L, g₁ x = deriv σ x := fun x hx ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hg₁_deriv_Ioo : ∀ x ∈ Ioo 0 L, deriv g₁ x = deriv (deriv σ) x := fun x hx ↦ by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hg₁_eq_Ioo y hy
  have hg₂_eq_Ioo : ∀ x ∈ Ioo 0 L, g₂ x = deriv g₁ x := fun x hx ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hae_Ioo := ae_uIoc_mem_Ioo hL
  have h_inert_eq :
      (∫ x in (0 : ℝ)..L,
        w x * ρ * (tangentCompliance1D a b (σ x) * ddσ x +
          secondCompliance1D a b (σ x) * (dσ x) ^ 2)) =
        ∫ x in (0 : ℝ)..L, (w x * f x + deriv g₁ x * w x) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_Ioo] with x hx hmem
    have hx_ioo := hx hmem
    have hp := hpde x (Ioo_subset_Icc_self hx_ioo)
    rw [hg₁_deriv_Ioo x hx_ioo]
    linarith [congrArg (w x * ·) hp]
  have hint_wf : IntervalIntegrable (fun x ↦ w x * f x) volume 0 L :=
    (hw_cont.mul hf).intervalIntegrable_of_Icc hL.le
  have hint_wg₂ : IntervalIntegrable (fun x ↦ g₂ x * w x) volume 0 L :=
    (hg₂_cont.mul hw_cont).intervalIntegrable_of_Icc hL.le
  have hae_g₂ : (fun x ↦ g₂ x * w x) =ᵐ[volume.restrict (uIoc 0 L)]
      fun x ↦ deriv g₁ x * w x := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_Ioo] with x hx hmem
    rw [hg₂_eq_Ioo x (hx hmem)]
  have hint_dg₁w : IntervalIntegrable (fun x ↦ deriv g₁ x * w x) volume 0 L :=
    hint_wg₂.congr_ae hae_g₂
  have h_stiff_eq :
      (∫ x in (0 : ℝ)..L, deriv w x * deriv σ x) = ∫ x in (0 : ℝ)..L, g₁ x * deriv w x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_Ioo] with x hx hmem
    rw [hg₁_eq_Ioo x (hx hmem), mul_comm]
  rw [stressWeakResidual_apply, h_inert_eq, intervalIntegral.integral_add hint_wf hint_dg₁w,
    integral_deriv_mul_of_mem_stressTestSubmodule hL.le hg₁_h1 hw, h_stiff_eq]
  ring

/-- Homogeneous weak form (`f = 0`): any `C^2` strong solution on `[0, L]` with `0 < L` satisfies
`stressWeakResidual L ρ a b σ dσ ddσ w = 0` for every `w ∈ stressTestSubmodule L`. -/
theorem stressWeakResidual_eq_zero_of_strong {L ρ a b : ℝ} (hL : 0 < L)
    {σ dσ ddσ w : ℝ → ℝ} (hσ : ContDiffOn ℝ 2 σ (Icc 0 L))
    (hpde : ∀ x ∈ Icc 0 L,
      ρ * (tangentCompliance1D a b (σ x) * ddσ x + secondCompliance1D a b (σ x) * (dσ x) ^ 2) -
        deriv (deriv σ) x = 0)
    (hw : w ∈ stressTestSubmodule L) :
    stressWeakResidual L ρ a b σ dσ ddσ w = 0 := by
  simpa using stressWeakResidual_eq_integral_of_strong hL hσ continuousOn_const hpde hw

/-- Piecewise-`C^1` mesh-subdivision corollary of
`stressWeakResidual_eq_integral_of_strong`, applicable directly to smooth test functions
and conforming `P₁` / `P₂` finite element test functions on any strict subdivision of `[0, L]`. -/
theorem stressWeakResidual_eq_integral_of_subdivision {N : ℕ} {L ρ a b : ℝ} (hL : 0 < L)
    {y : Fin (N + 1) → ℝ} (hy : Order.IsStrictIntervalSubdivision y 0 L)
    {σ dσ ddσ f w g : ℝ → ℝ} (hσ : ContDiffOn ℝ 2 σ (Icc 0 L))
    (hf : ContinuousOn f (Icc 0 L))
    (hpde : ∀ x ∈ Icc 0 L,
      ρ * (tangentCompliance1D a b (σ x) * ddσ x + secondCompliance1D a b (σ x) * (dσ x) ^ 2) -
        deriv (deriv σ) x = f x)
    (hw : ContinuousOn w (Icc 0 L)) (h0 : w 0 = 0) (hwL : w L = 0)
    (hd : ∀ j : Fin N, ∀ x ∈ Ioo (y j.castSucc) (y j.succ), HasDerivAt w (g x) x)
    (hg : ∀ j : Fin N, ContinuousOn g (Icc (y j.castSucc) (y j.succ))) :
    stressWeakResidual L ρ a b σ dσ ddσ w = ∫ x in (0 : ℝ)..L, w x * f x :=
  stressWeakResidual_eq_integral_of_strong hL hσ hf hpde
    (mem_stressTestSubmodule_of_subdivision hy hw h0 hwL hd hg)

/-- Equivalence between `stressWeakResidual L ρ a b σ dσ ddσ w = 0` and the `L^2`-inner-product
nonlinear-source formulation `(∫ ρ f'(σ) ddσ w) + (∫ σ' w') = -(∫ ρ f''(σ) dσ^2 w)` for `0 ≤ L`,
`1 < a`, `0 ≤ b`, and continuous `σ, dσ, ddσ, w` on `[0, L]`. -/
theorem stressWeakResidual_eq_zero_iff {L ρ a b : ℝ} (hL : 0 ≤ L) (ha : 1 < a) (hb : 0 ≤ b)
    {σ dσ ddσ w : ℝ → ℝ} (hσ : ContinuousOn σ (Icc 0 L))
    (hdσ : ContinuousOn dσ (Icc 0 L)) (hddσ : ContinuousOn ddσ (Icc 0 L))
    (hw : ContinuousOn w (Icc 0 L)) :
    stressWeakResidual L ρ a b σ dσ ddσ w = 0 ↔
      (∫ x in (0 : ℝ)..L, ρ * tangentCompliance1D a b (σ x) * ddσ x * w x) +
          (∫ x in (0 : ℝ)..L, deriv σ x * deriv w x) =
        -(∫ x in (0 : ℝ)..L, ρ * secondCompliance1D a b (σ x) * (dσ x) ^ 2 * w x) := by
  have h1_cont : ContinuousOn
      (fun x ↦ ρ * tangentCompliance1D a b (σ x) * ddσ x * w x) (Icc 0 L) :=
    ((continuousOn_const.mul
      ((continuous_tangentCompliance1D (zero_lt_one.trans ha) hb).comp_continuousOn hσ)).mul
        hddσ).mul hw
  have h2_cont : ContinuousOn
      (fun x ↦ ρ * secondCompliance1D a b (σ x) * (dσ x) ^ 2 * w x) (Icc 0 L) :=
    ((continuousOn_const.mul
      ((continuous_secondCompliance1D ha hb).comp_continuousOn hσ)).mul (hdσ.pow 2)).mul hw
  have hsplit :
      (∫ x in (0 : ℝ)..L,
        w x * ρ * (tangentCompliance1D a b (σ x) * ddσ x +
          secondCompliance1D a b (σ x) * (dσ x) ^ 2)) =
        (∫ x in (0 : ℝ)..L, ρ * tangentCompliance1D a b (σ x) * ddσ x * w x) +
          (∫ x in (0 : ℝ)..L, ρ * secondCompliance1D a b (σ x) * (dσ x) ^ 2 * w x) := by
    rw [← intervalIntegral.integral_add (h1_cont.intervalIntegrable_of_Icc hL)
      (h2_cont.intervalIntegrable_of_Icc hL)]
    congr 1
    ext x
    ring
  have hcomm :
      (∫ x in (0 : ℝ)..L, deriv w x * deriv σ x) = ∫ x in (0 : ℝ)..L, deriv σ x * deriv w x := by
    congr 1
    ext x
    exact mul_comm _ _
  rw [stressWeakResidual_apply, hsplit, hcomm]
  constructor <;> intro h <;> linarith

end WeakFormulation

/-! ### 4. Finite-Time Saturation / Blow-Up of Smooth Global Inertial Solutions -/

section FiniteTimeBlowUp

private lemma eq_on_Ici_of_hasDerivAt_zero {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t ≥ t₀, HasDerivAt f 0 t) {t : ℝ} (ht : t₀ ≤ t) :
    f t = f t₀ := by
  rcases ht.eq_or_lt with rfl | hlt
  · rfl
  · obtain ⟨c, -, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
      (fun u hu ↦ (hf u hu.1).continuousAt.continuousWithinAt)
      (fun u hu ↦ hf u hu.1.le)
    have hdiff : t - t₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub : f t - f t₀ = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hdiff
    exact sub_eq_zero.mp hsub

/-- **Finite-time strain-saturation obstruction to global smooth inertial solutions.**
For `1 < a`, `0 < b`, any initial stress `σ₀ : ℝ`, and any nonzero initial stress rate `v₀ ≠ 0`,
there does **not** exist a globally `C^2` function `s : ℝ → ℝ` satisfying `s 0 = σ₀`,
`deriv s 0 = v₀`, and `f'(s t) * ∂_{tt} s t + f''(s t) * (∂_t s t) ^ 2 = 0` for all `t ≥ 0`. -/
theorem not_exists_global_smooth_inertial_ode {a b : ℝ} (ha : 1 < a) (hb : 0 < b)
    (σ₀ : ℝ) {v₀ : ℝ} (hv₀ : v₀ ≠ 0) :
    ¬ ∃ s : ℝ → ℝ, ContDiff ℝ 2 s ∧ s 0 = σ₀ ∧ deriv s 0 = v₀ ∧
      ∀ t ≥ 0,
        tangentCompliance1D a b (s t) * deriv (deriv s) t +
          secondCompliance1D a b (s t) * (deriv s t) ^ 2 = 0 := by
  rintro ⟨s, hs, hs0, hds0, hode⟩
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hs_diff : Differentiable ℝ s := hs.differentiable (by decide)
  have hds_c1 : ContDiff ℝ 1 (deriv s) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) s from hs)).2.2
  have hds_diff : Differentiable ℝ (deriv s) := hds_c1.differentiable one_ne_zero
  let g : ℝ → ℝ := fun t ↦ strainLimiting1D a b (s t)
  let g' : ℝ → ℝ := fun t ↦ tangentCompliance1D a b (s t) * deriv s t
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t :=
    hasDerivAt_strainLimiting1D_comp ha0 hb.le (hs_diff t).hasDerivAt
  have hg'_eq : g' = deriv g := funext fun t ↦ (hg_deriv t).deriv.symm
  have hg'0 : g' 0 = tangentCompliance1D a b σ₀ * v₀ := by
    dsimp only [g']
    rw [hs0, hds0]
  have hg'_const : ∀ t ≥ 0, g' t = g' 0 := fun t ht ↦
    eq_on_Ici_of_hasDerivAt_zero (fun u hu ↦ by
      rw [hg'_eq]
      have hd2 := hasDerivAt_second_strainLimiting1D_comp ha hb.le hs_diff (hds_diff u)
      rw [hode u hu] at hd2
      exact hd2) ht
  have hg_aff : ∀ t ≥ 0, g t = g 0 + g' 0 * t := fun t ht ↦ by
    have hzero := eq_on_Ici_of_hasDerivAt_zero (f := fun τ ↦ g τ - (g 0 + g' 0 * τ))
      (t₀ := 0) (fun τ hτ ↦ by
        have hlin : HasDerivAt (fun u ↦ g 0 + g' 0 * u) (g' 0) τ := by
          simpa using ((hasDerivAt_id τ).const_mul (g' 0)).const_add (g 0)
        refine ((hg_deriv τ).sub hlin).congr_deriv ?_
        rw [hg'_const τ hτ, sub_self]) ht
    linarith
  have hg'0_ne : g' 0 ≠ 0 := by
    rw [hg'0]
    exact mul_ne_zero (tangentCompliance1D_pos ha0 hb.le σ₀).ne' hv₀
  have hg'0_abs_pos : 0 < |g' 0| := abs_pos.mpr hg'0_ne
  let T : ℝ := (2 / b) / |g' 0|
  have hT_nonneg : 0 ≤ T := by positivity
  have hdiff_eq : g' 0 * T = g T - g 0 := by linarith [hg_aff T hT_nonneg]
  have habs_eq : |g' 0 * T| = 2 / b := by
    rw [abs_mul, abs_of_nonneg hT_nonneg]
    dsimp only [T]
    field_simp [hg'0_abs_pos.ne']
  have habs_lt : |g T - g 0| < 2 / b := by
    calc
      |g T - g 0| ≤ |g T| + |g 0| := abs_sub _ _
      _ < 1 / b + 1 / b :=
          add_lt_add (abs_strainLimiting1D_lt ha0 hb (s T)) (abs_strainLimiting1D_lt ha0 hb (s 0))
      _ = 2 / b := by ring
  rw [← hdiff_eq, habs_eq] at habs_lt
  exact lt_irrefl _ habs_lt

/-- Sharpness of `0 < b` in `not_exists_global_smooth_inertial_ode`: in the linear limit
`b = 0` (`0 < a`), the affine stress trajectory `s t = σ₀ + v₀ * t` is globally `C^∞` and solves the
inertial ODE on all of `ℝ` for arbitrary `σ₀, v₀ : ℝ`. -/
theorem exists_global_smooth_inertial_ode_zero_b {a : ℝ} (ha : 0 < a) (σ₀ v₀ : ℝ) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ⊤ s ∧ s 0 = σ₀ ∧ deriv s 0 = v₀ ∧
      ∀ t : ℝ,
        tangentCompliance1D a 0 (s t) * deriv (deriv s) t +
          secondCompliance1D a 0 (s t) * (deriv s t) ^ 2 = 0 := by
  refine ⟨fun t ↦ σ₀ + v₀ * t, contDiff_const.add (contDiff_const.mul contDiff_id), by simp, ?_,
    fun t ↦ ?_⟩
  · have hd : HasDerivAt (fun u : ℝ ↦ σ₀ + v₀ * u) v₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul v₀).const_add σ₀
    exact hd.deriv
  · have hd1 : deriv (fun u : ℝ ↦ σ₀ + v₀ * u) = fun _ ↦ v₀ := by
      ext u
      have hd : HasDerivAt (fun τ : ℝ ↦ σ₀ + v₀ * τ) v₀ u := by
        simpa using ((hasDerivAt_id u).const_mul v₀).const_add σ₀
      exact hd.deriv
    rw [tangentCompliance1D_zero_b ha, secondCompliance1D_zero_b ha, hd1, deriv_const]
    ring

/-- Sharpness of `v₀ ≠ 0` in `not_exists_global_smooth_inertial_ode`: when `v₀ = 0`, the
constant stress state `s t = σ₀` is globally `C^∞` and solves the inertial ODE on all of `ℝ`. -/
theorem exists_global_smooth_inertial_ode_zero_rate (a b σ₀ : ℝ) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ⊤ s ∧ s 0 = σ₀ ∧ deriv s 0 = 0 ∧
      ∀ t : ℝ,
        tangentCompliance1D a b (s t) * deriv (deriv s) t +
          secondCompliance1D a b (s t) * (deriv s t) ^ 2 = 0 := by
  refine ⟨fun _ ↦ σ₀, contDiff_const, rfl, deriv_const 0 σ₀, fun t ↦ ?_⟩
  have hd : deriv (fun _ : ℝ ↦ σ₀) = fun _ : ℝ ↦ 0 := funext fun u ↦ deriv_const u σ₀
  rw [hd, deriv_const]
  ring

private noncomputable def witnessStrain (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * Real.sin (Real.pi * p.1) * Real.sin p.2

private noncomputable def witnessDisp (p : ℝ × ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) * Real.cos (Real.pi * p.1) * Real.sin p.2

private noncomputable def witnessStress (x t : ℝ) : ℝ :=
  witnessStrain (x, t) * (1 - (witnessStrain (x, t)) ^ 2) ^ (-(1 / 2 : ℝ))

private noncomputable def witnessBodyForce (x t : ℝ) : ℝ :=
  deriv (deriv (fun τ ↦ witnessDisp (x, τ))) t - deriv (fun y ↦ witnessStress y t) x

private lemma witnessStrain_denom_pos (p : ℝ × ℝ) : 0 < 1 - (witnessStrain p) ^ 2 := by
  have habs : |witnessStrain p| ≤ 1 / 2 := by
    have hs1 := Real.abs_sin_le_one (Real.pi * p.1)
    have hs2 := Real.abs_sin_le_one p.2
    rw [witnessStrain, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith [abs_nonneg (Real.sin (Real.pi * p.1)), abs_nonneg (Real.sin p.2)]
  have hsq : (witnessStrain p) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  linarith

private lemma contDiff_witnessDisp : ContDiff ℝ ⊤ witnessDisp :=
  (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))).mul
    (Real.contDiff_sin.comp contDiff_snd)

private lemma contDiff_witnessStress_prod :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ witnessStress p.1 p.2) := by
  have hε : ContDiff ℝ ⊤ witnessStrain :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))).mul
      (Real.contDiff_sin.comp contDiff_snd)
  exact hε.mul ((contDiff_const.sub (hε.pow 2)).rpow_const_of_ne
    fun p ↦ (witnessStrain_denom_pos p).ne')

private lemma witnessDisp_constitutive (x t : ℝ) :
    deriv (fun y ↦ witnessDisp (y, t)) x = strainLimiting1D 2 1 (witnessStress x t) := by
  have hdu : deriv (fun y ↦ witnessDisp (y, t)) x = witnessStrain (x, t) := by
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * y))
        (-Real.sin (Real.pi * x) * Real.pi) x := hlin.cos
    have hu_d : HasDerivAt (fun y ↦ witnessDisp (y, t))
        (-(1 / (2 * Real.pi)) * (-Real.sin (Real.pi * x) * Real.pi) * Real.sin t) x := by
      simpa [witnessDisp, mul_assoc] using
        (hcos.const_mul (-(1 / (2 * Real.pi)))).mul_const (Real.sin t)
    rw [hu_d.deriv, witnessStrain]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  rw [hdu, strainLimiting1D_two_eq zero_le_one]
  set e := witnessStrain (x, t)
  set q := 1 - e ^ 2
  have hq : 0 < q := witnessStrain_denom_pos (x, t)
  have hσ_eq : witnessStress x t = e / Real.sqrt q := by
    rw [witnessStress, Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [hσ_eq]
  have hrad : 1 + 1 ^ 2 * (e / Real.sqrt q) ^ 2 = 1 / q := by
    have hqe : q + e ^ 2 = 1 := sub_add_cancel 1 (e ^ 2)
    rw [one_pow, one_mul, div_pow, Real.sq_sqrt hq.le]
    field_simp [hq.ne']
    exact hqe
  rw [hrad, Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp [(Real.sqrt_pos_of_pos hq).ne']

private lemma contDiff_two_witnessBodyForce (t : ℝ) :
    ContDiff ℝ 2 (fun y ↦ witnessBodyForce y t) := by
  have hσ_x : ContDiff ℝ (2 + 1) (fun y ↦ witnessStress y t) :=
    (contDiff_witnessStress_prod.comp (contDiff_id.prodMk contDiff_const)).of_le le_top
  have h1 : ContDiff ℝ 2 (deriv (fun y ↦ witnessStress y t)) :=
    (contDiff_succ_iff_deriv.mp hσ_x).2.2
  have h_u_sep (y s : ℝ) : deriv (deriv (fun τ ↦ witnessDisp (y, τ))) s = -witnessDisp (y, s) := by
    have hd1 : deriv (fun τ ↦ witnessDisp (y, τ)) =
        fun τ ↦ -(1 / (2 * Real.pi)) * Real.cos (Real.pi * y) * Real.cos τ := by
      ext τ
      have hfn : (fun u ↦ witnessDisp (y, u)) =
          fun u ↦ (-(1 / (2 * Real.pi)) * Real.cos (Real.pi * y)) * Real.sin u := rfl
      rw [hfn]
      exact ((Real.hasDerivAt_sin τ).const_mul _).deriv
    have hc := ((Real.hasDerivAt_cos s).const_mul
      (-(1 / (2 * Real.pi)) * Real.cos (Real.pi * y))).deriv
    rw [hd1, hc, witnessDisp]
    ring
  have hbf_eq : (fun y ↦ witnessBodyForce y t) =
      fun y ↦ -witnessDisp (y, t) - deriv (fun z ↦ witnessStress z t) y :=
    funext fun y ↦ by rw [witnessBodyForce, h_u_sep]
  rw [hbf_eq]
  exact ((contDiff_witnessDisp.comp (contDiff_id.prodMk contDiff_const)).neg.of_le le_top).sub h1

/-- Concrete nonlinear (`a = 2`, `b = 1`, `ρ = 1`, `L = 1`) non-vacuity witness simultaneously
inhabiting `SatisfiesMomentumBalance1D`, `quasilinear_stress_wave_pde`, `stressTestSubmodule`, and
`stressWeakResidual_eq_integral_of_strong` with a non-zero smooth spatiotemporal wave `(u, σ)`. -/
theorem exists_nonlinear_stress_wave_pde_witness :
    ∃ (u : ℝ × ℝ → ℝ) (σ bForce : ℝ → ℝ → ℝ),
      ContDiff ℝ 3 u ∧
      (∀ x, ContDiff ℝ 2 (fun s ↦ σ x s)) ∧
      (∀ t, ContDiff ℝ 2 (fun x ↦ σ x t)) ∧
      (∀ t, Differentiable ℝ (fun y ↦ bForce y t)) ∧
      SatisfiesMomentumBalance1D 1 u σ bForce ∧
      (∀ x t, deriv (fun y ↦ u (y, t)) x = strainLimiting1D 2 1 (σ x t)) ∧
      σ (1 / 2) (Real.pi / 2) ≠ 0 ∧
      (∀ t, (fun x ↦ σ x t) ∈ stressTestSubmodule 1) ∧
      ∀ t w, w ∈ stressTestSubmodule 1 →
        stressWeakResidual 1 1 2 1 (fun x ↦ σ x t)
          (fun x ↦ deriv (fun s ↦ σ x s) t)
          (fun x ↦ deriv (deriv (fun s ↦ σ x s)) t) w =
          ∫ x in (0 : ℝ)..1, w x * deriv (fun y ↦ bForce y t) x := by
  have hu3 : ContDiff ℝ 3 witnessDisp := contDiff_witnessDisp.of_le le_top
  have hσ_t (x : ℝ) : ContDiff ℝ 2 (fun s ↦ witnessStress x s) :=
    (contDiff_witnessStress_prod.comp (contDiff_const.prodMk contDiff_id)).of_le le_top
  have hσ_x (t : ℝ) : ContDiff ℝ 2 (fun y ↦ witnessStress y t) :=
    (contDiff_witnessStress_prod.comp (contDiff_id.prodMk contDiff_const)).of_le le_top
  have hbForce_diff (t : ℝ) : Differentiable ℝ (fun y ↦ witnessBodyForce y t) :=
    (contDiff_two_witnessBodyForce t).differentiable (by decide)
  have hmom : SatisfiesMomentumBalance1D 1 witnessDisp witnessStress witnessBodyForce :=
    satisfiesMomentumBalance1D_iff.mpr fun x t ↦ by rw [witnessBodyForce]; ring
  have hne : witnessStress (1 / 2) (Real.pi / 2) ≠ 0 := by
    have he : witnessStrain (1 / 2, Real.pi / 2) = 1 / 2 := by
      rw [witnessStrain, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num
    rw [witnessStress, he]
    exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have htest (t : ℝ) : (fun x ↦ witnessStress x t) ∈ stressTestSubmodule 1 := by
    refine mem_stressTestSubmodule_of_contDiff ((hσ_x t).of_le one_le_two) ?_ ?_
    · rw [witnessStress, witnessStrain, mul_zero, Real.sin_zero, mul_zero, zero_mul, zero_mul]
    · rw [witnessStress, witnessStrain, mul_one, Real.sin_pi, mul_zero, zero_mul, zero_mul]
  refine ⟨witnessDisp, witnessStress, witnessBodyForce, hu3, hσ_t, hσ_x, hbForce_diff, hmom,
    witnessDisp_constitutive, hne, htest, fun t w hw ↦ ?_⟩
  have hbForce_cont : Continuous (deriv (fun z ↦ witnessBodyForce z t)) :=
    ((contDiff_succ_iff_deriv.mp
      (show ContDiff ℝ (1 + 1) _ from contDiff_two_witnessBodyForce t)).2.2).continuous
  have hpde (x : ℝ) (_ : x ∈ Icc (0 : ℝ) 1) :
      (1 : ℝ) * (tangentCompliance1D 2 1 (witnessStress x t) *
            deriv (deriv (fun s ↦ witnessStress x s)) t +
          secondCompliance1D 2 1 (witnessStress x t) *
            (deriv (fun s ↦ witnessStress x s) t) ^ 2) -
        deriv (deriv (fun y ↦ witnessStress y t)) x =
        deriv (fun y ↦ witnessBodyForce y t) x := by
    simpa only [one_mul] using quasilinear_stress_wave_pde (by norm_num : (1 : ℝ) < 2) zero_le_one
      hu3 hσ_t hbForce_diff hmom witnessDisp_constitutive x t
  exact stressWeakResidual_eq_integral_of_strong zero_lt_one (hσ_x t).contDiffOn
    hbForce_cont.continuousOn hpde hw

end FiniteTimeBlowUp

end Papers.arxiv_2601_04628
