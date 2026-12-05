module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2609_35466.LegendreCurvature

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Fourier Critic and Second-Order Convex Analysis Bridges

Remark 1 and second-order Hessian-to-convexity/cocoercivity
bridges for
*An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`):

* `fourierBasis` $\xi_j(s, a) = \phi_j(s) \cos \langle \omega_j, a \rangle$,
  `fourierCritic`, `euclMatrixOpNorm_legendreDiffOp_fourierBasis_le`,
  `euclMatrixOpNorm_legendreDiffOp_fourierCritic_le`, `hasBoundedCriticCurvature_fourierCritic`,
  `criticCurvatureSup_fourierCritic_le`, `fourierCritic_curvature_condition`.
* `strongConvexOn_of_hessian_lower_bound`, `hasLipschitzGrad_of_hessian_bounds`, and
  `cocoercive_on_convex_of_hessian_bounds`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Appendix D (`\label{rem:linear_fourier_critic}`, Eq. (1280)–(1308)).
  * Appendix F.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Matrix Topology

/-! ### Remark 1: Linear Fourier Critic (`rem:linear_fourier_critic`, L1280–1308) -/

/-- Fourier critic basis feature $\xi_j(s, a) = \phi_j(s) \cos(\langle \omega_j, a \rangle)$
(`main_arxiv.tex` L1281). -/
def fourierBasis {S : Type*} [MeasurableSpace S] {M K : ℕ}
    (φ : Fin K → BoundedBorelMap S ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin M)) (j : Fin K) :
    BoundedBorelMap (S × ActionSpace M) ℝ :=
  BoundedBorelMap.ofFunction (fun sa ↦ φ j sa.1 * Real.cos ⟪ω j, sa.2.1⟫)
    (((φ j).measurable.comp measurable_fst).mul
      ((Real.continuous_cos.comp
        (continuous_const.inner continuous_subtype_val)).measurable.comp measurable_snd))
    ⟨‖φ j‖, norm_nonneg _, fun sa ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |φ j sa.1| * |Real.cos ⟪ω j, sa.2.1⟫|
          ≤ ‖φ j‖ * 1 := mul_le_mul ((φ j).norm_coe_le_norm sa.1) (Real.abs_cos_le_one _)
            (abs_nonneg _) (norm_nonneg _)
        _ = ‖φ j‖ := mul_one _⟩

@[simp]
theorem fourierBasis_apply {S : Type*} [MeasurableSpace S] {M K : ℕ}
    (φ : Fin K → BoundedBorelMap S ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin M)) (j : Fin K)
    (sa : S × ActionSpace M) :
    fourierBasis φ ω j sa = φ j sa.1 * Real.cos ⟪ω j, sa.2.1⟫ := by
  simp [fourierBasis]

/-- Linear Fourier critic $\widehat{Q}^n(s, a) = \sum_{j=1}^K \theta_j^n \xi_j(s, a)$. -/
def fourierCritic {S : Type*} [MeasurableSpace S] {M K : ℕ}
    (φ : Fin K → BoundedBorelMap S ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin M))
    (θ : ℕ → EuclideanSpace ℝ (Fin K)) (n : ℕ) :
    BoundedBorelMap (S × ActionSpace M) ℝ :=
  ∑ j : Fin K, ((θ n).ofLp j) • fourierBasis φ ω j

theorem fourierCritic_apply {S : Type*} [MeasurableSpace S] {M K : ℕ}
    (φ : Fin K → BoundedBorelMap S ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin M))
    (θ : ℕ → EuclideanSpace ℝ (Fin K)) (n : ℕ) (sa : S × ActionSpace M) :
    fourierCritic φ ω θ n sa =
      ∑ j : Fin K, (θ n).ofLp j * (φ j sa.1 * Real.cos ⟪ω j, sa.2.1⟫) := by
  have hsum : ∀ (t : Finset (Fin K)) (g : Fin K → BoundedBorelMap (S × ActionSpace M) ℝ),
      (∑ j ∈ t, g j) sa = ∑ j ∈ t, g j sa := by
    intro t g
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => simp [Finset.sum_insert hj, ih]
  rw [fourierCritic, hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [smul_eq_mul]

/-- Smoothness $a \mapsto \xi_j(s, a) \in C^2(A)$ of each Fourier basis function. -/
theorem isC2OnAction_fourierBasis {S : Type*} [MeasurableSpace S] {M K : ℕ}
    (φ : Fin K → BoundedBorelMap S ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin M))
    (j : Fin K) (s : S) :
    IsC2OnAction (fun a ↦ fourierBasis φ ω j (s, a)) := by
  have heq : (fun a : ActionSpace M ↦ fourierBasis φ ω j (s, a)) =
      fun a ↦ φ j s * Real.cos ⟪ω j, a.1⟫ := by
    ext a; exact fourierBasis_apply φ ω j (s, a)
  rw [heq]
  refine isC2OnAction_of_contDiffOn (G := fun x ↦ φ j s * Real.cos ⟪ω j, x⟫) ?_
  exact (contDiff_const.mul (Real.contDiff_cos.comp
    (innerSL ℝ (ω j)).contDiff)).contDiffOn

/-- Smoothness $a \mapsto \widehat{Q}^n(s, a) \in C^2(A)$ of the linear Fourier critic. -/
theorem isC2OnAction_fourierCritic {S : Type*} [MeasurableSpace S] {M K : ℕ}
    (φ : Fin K → BoundedBorelMap S ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin M))
    (θ : ℕ → EuclideanSpace ℝ (Fin K)) (n : ℕ) (s : S) :
    IsC2OnAction (fun a ↦ fourierCritic φ ω θ n (s, a)) := by
  have heq : (fun a : ActionSpace M ↦ fourierCritic φ ω θ n (s, a)) =
      fun a ↦ ∑ j : Fin K, (θ n).ofLp j * (φ j s * Real.cos ⟪ω j, a.1⟫) := by
    ext a; exact fourierCritic_apply φ ω θ n (s, a)
  rw [heq]
  refine isC2OnAction_of_contDiffOn
    (G := fun x ↦ ∑ j : Fin K, (θ n).ofLp j * (φ j s * Real.cos ⟪ω j, x⟫)) ?_
  exact (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_const.mul
    (Real.contDiff_cos.comp (innerSL ℝ (ω j)).contDiff))).contDiffOn

/-- **Remark 1 basis bound** (`main_arxiv.tex` Eq. (1283)–(1287)):
$|\mathcal{T}(\xi_j(s, \cdot))(a)|_{\mathrm{op}} \le |\omega_j|_2^2 + 2 |\omega_j|_2$
whenever $|\phi_j(s)| \le 1$. -/
theorem euclMatrixOpNorm_legendreDiffOp_fourierBasis_le {S : Type*} [MeasurableSpace S] {M K : ℕ}
    {φ : Fin K → BoundedBorelMap S ℝ} (hφ : ∀ j s, |φ j s| ≤ 1)
    (ω : Fin K → EuclideanSpace ℝ (Fin M)) (j : Fin K) (s : S) (a : ActionSpace M) :
    euclMatrixOpNorm (legendreDiffOp (fun a' ↦ fourierBasis φ ω j (s, a')) a) ≤
      ‖ω j‖ ^ 2 + 2 * ‖ω j‖ := by
  let G : EuclideanSpace ℝ (Fin M) → ℝ := fun x ↦ φ j s * Real.cos ⟪ω j, x⟫
  have heq_nhds : extendActionFn (fun a' ↦ fourierBasis φ ω j (s, a')) =ᶠ[𝓝 a.1] G := by
    filter_upwards [(isOpen_actionBox M).mem_nhds a.2] with x hx
    rw [extendActionFn_coe (fun a' ↦ fourierBasis φ ω j (s, a')) ⟨x, hx⟩, fourierBasis_apply]
  have hG1 : ∀ x, HasFDerivAt G ((-(φ j s * Real.sin ⟪ω j, x⟫)) • innerSL ℝ (ω j)) x := by
    intro x
    have hcos := HasDerivAt.comp_hasFDerivAt (h₂ := Real.cos) x
      (Real.hasDerivAt_cos ⟪ω j, x⟫) (innerSL ℝ (ω j)).hasFDerivAt
    have hmul := hcos.const_mul (φ j s)
    refine hmul.congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  have hpart : ∀ i : Fin M,
      actionPartial (fun a' ↦ fourierBasis φ ω j (s, a')) a i =
        -(φ j s * Real.sin ⟪ω j, a.1⟫) * (ω j).ofLp i := by
    intro i
    rw [actionPartial_def, heq_nhds.fderiv_eq, (hG1 a.1).fderiv]
    simp [smul_eq_mul, EuclideanSpace.inner_single_right]
  have hhess : ∀ i k : Fin M,
      actionHessian (fun a' ↦ fourierBasis φ ω j (s, a')) a i k =
        -(φ j s * Real.cos ⟪ω j, a.1⟫) * (ω j).ofLp i * (ω j).ofLp k := by
    intro i k
    have hf1_nhds :
        (fun x ↦ fderiv ℝ (extendActionFn (fun a' ↦ fourierBasis φ ω j (s, a'))) x
            (EuclideanSpace.single k 1)) =ᶠ[𝓝 a.1]
          fun x ↦ -(φ j s * Real.sin ⟪ω j, x⟫) * (ω j).ofLp k := by
      filter_upwards [(isOpen_actionBox M).mem_nhds a.2] with x hx
      have heqx : extendActionFn (fun a' ↦ fourierBasis φ ω j (s, a')) =ᶠ[𝓝 x] G := by
        filter_upwards [(isOpen_actionBox M).mem_nhds hx] with y hy
        rw [extendActionFn_coe (fun a' ↦ fourierBasis φ ω j (s, a')) ⟨y, hy⟩, fourierBasis_apply]
      rw [heqx.fderiv_eq, (hG1 x).fderiv]
      simp [smul_eq_mul, EuclideanSpace.inner_single_right]
    rw [actionHessian_apply, hf1_nhds.fderiv_eq]
    have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin M) ↦ Real.sin ⟪ω j, x⟫)
        (Real.cos ⟪ω j, a.1⟫ • innerSL ℝ (ω j)) a.1 :=
      HasDerivAt.comp_hasFDerivAt (h₂ := Real.sin) a.1
        (Real.hasDerivAt_sin ⟪ω j, a.1⟫) (innerSL ℝ (ω j)).hasFDerivAt
    have hd : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin M) ↦ -(φ j s * Real.sin ⟪ω j, x⟫) * (ω j).ofLp k)
        (((ω j).ofLp k) • (-((φ j s) • (Real.cos ⟪ω j, a.1⟫ • innerSL ℝ (ω j))))) a.1 :=
      ((hsin.const_mul (φ j s)).fun_neg).mul_const ((ω j).ofLp k)
    rw [hd.fderiv]
    simp only [smul_apply, neg_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, smul_eq_mul]
    ring
  have hD_le : euclMatrixOpNorm (actionSqrtDiagMatrix a) ≤ 1 := by
    rw [actionSqrtDiagMatrix_def]
    refine euclMatrixOpNorm_diagonal_le _ zero_le_one fun i ↦ ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (one_sub_coord_sq_le_one a i)
  have hH_le : euclMatrixOpNorm (actionHessian (fun a' ↦ fourierBasis φ ω j (s, a')) a) ≤
      ‖ω j‖ ^ 2 := by
    rw [euclMatrixOpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ ?_
    have hvec : (Matrix.toEuclideanLin
        (actionHessian (fun a' ↦ fourierBasis φ ω j (s, a')) a)).toContinuousLinearMap v =
        (-(φ j s * Real.cos ⟪ω j, a.1⟫) * ⟪ω j, v⟫) • ω j := by
      ext i
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul]
      simp_rw [hhess]
      have hinner_eq : ⟪ω j, v⟫ = ∑ k : Fin M, (ω j).ofLp k * v.ofLp k := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [mul_comm]
      rw [hinner_eq, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul]
    have hc1 : |φ j s| * |Real.cos ⟪ω j, a.1⟫| ≤ 1 := by
      calc |φ j s| * |Real.cos ⟪ω j, a.1⟫| ≤ 1 * 1 :=
            mul_le_mul (hφ j s) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc |φ j s| * |Real.cos ⟪ω j, a.1⟫| * |⟪ω j, v⟫| * ‖ω j‖
        ≤ 1 * (‖ω j‖ * ‖v‖) * ‖ω j‖ := by
          gcongr
          exact abs_real_inner_le_norm (ω j) v
      _ = ‖ω j‖ ^ 2 * ‖v‖ := by ring
  have hdiag_le :
      euclMatrixOpNorm ((2 : ℝ) • Matrix.diagonal fun i ↦
        a.1.ofLp i * actionPartial (fun a' ↦ fourierBasis φ ω j (s, a')) a i) ≤
      2 * ‖ω j‖ := by
    have hsmul : (2 : ℝ) • Matrix.diagonal (fun i ↦
        a.1.ofLp i * actionPartial (fun a' ↦ fourierBasis φ ω j (s, a')) a i) =
        Matrix.diagonal fun i ↦
          2 * (a.1.ofLp i * actionPartial (fun a' ↦ fourierBasis φ ω j (s, a')) a i) := by
      ext i k; by_cases hik : i = k <;> simp [hik]
    rw [hsmul]
    refine euclMatrixOpNorm_diagonal_le _ (by positivity) fun i ↦ ?_
    rw [hpart i, abs_mul, abs_of_pos two_pos, abs_mul, abs_mul, abs_neg, abs_mul]
    have ha1 : |a.1.ofLp i| ≤ 1 := (abs_coord_lt_one a i).le
    have hfs : |φ j s| * |Real.sin ⟪ω j, a.1⟫| ≤ 1 := by
      calc |φ j s| * |Real.sin ⟪ω j, a.1⟫| ≤ 1 * 1 :=
            mul_le_mul (hφ j s) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hwi : |(ω j).ofLp i| ≤ ‖ω j‖ := PiLp.norm_apply_le (ω j) i
    calc 2 * (|a.1.ofLp i| * (|φ j s| * |Real.sin ⟪ω j, a.1⟫| * |(ω j).ofLp i|))
        ≤ 2 * (1 * (1 * ‖ω j‖)) := by gcongr
      _ = 2 * ‖ω j‖ := by ring
  rw [legendreDiffOp_def]
  set A₁ := actionSqrtDiagMatrix a * actionHessian (fun a' ↦ fourierBasis φ ω j (s, a')) a *
    actionSqrtDiagMatrix a
  set A₂ := (2 : ℝ) • Matrix.diagonal fun i ↦
    a.1.ofLp i * actionPartial (fun a' ↦ fourierBasis φ ω j (s, a')) a i
  have hsub : euclMatrixOpNorm (A₁ - A₂) ≤ euclMatrixOpNorm A₁ + euclMatrixOpNorm A₂ := by
    rw [euclMatrixOpNorm_def, euclMatrixOpNorm_def, euclMatrixOpNorm_def]
    have hlin : (Matrix.toEuclideanLin (A₁ - A₂)).toContinuousLinearMap =
        (Matrix.toEuclideanLin A₁).toContinuousLinearMap -
          (Matrix.toEuclideanLin A₂).toContinuousLinearMap := by
      ext v i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hlin]
    exact norm_sub_le _ _
  have hD_nn : 0 ≤ euclMatrixOpNorm (actionSqrtDiagMatrix a) := euclMatrixOpNorm_nonneg _
  have hH_nn : 0 ≤ euclMatrixOpNorm (actionHessian (fun a' ↦ fourierBasis φ ω j (s, a')) a) :=
    euclMatrixOpNorm_nonneg _
  have hprod : euclMatrixOpNorm
      (actionSqrtDiagMatrix a * actionHessian (fun a' ↦ fourierBasis φ ω j (s, a')) a *
        actionSqrtDiagMatrix a) ≤ ‖ω j‖ ^ 2 := by
    calc euclMatrixOpNorm
          (actionSqrtDiagMatrix a * actionHessian (fun a' ↦ fourierBasis φ ω j (s, a')) a *
            actionSqrtDiagMatrix a)
        ≤ euclMatrixOpNorm
            (actionSqrtDiagMatrix a * actionHessian (fun a' ↦ fourierBasis φ ω j (s, a')) a) *
          euclMatrixOpNorm (actionSqrtDiagMatrix a) := euclMatrixOpNorm_mul_le _ _
      _ ≤ (euclMatrixOpNorm (actionSqrtDiagMatrix a) *
            euclMatrixOpNorm (actionHessian (fun a' ↦ fourierBasis φ ω j (s, a')) a)) *
          euclMatrixOpNorm (actionSqrtDiagMatrix a) :=
          mul_le_mul_of_nonneg_right (euclMatrixOpNorm_mul_le _ _) hD_nn
      _ ≤ (1 * ‖ω j‖ ^ 2) * 1 :=
          mul_le_mul (mul_le_mul hD_le hH_le hH_nn zero_le_one) hD_le hD_nn (by positivity)
      _ = ‖ω j‖ ^ 2 := by ring
  exact hsub.trans (add_le_add hprod hdiag_le)

private lemma legendreDiffOp_fourierCritic_eq_sum {S : Type*} [MeasurableSpace S] {M K : ℕ}
    (φ : Fin K → BoundedBorelMap S ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin M))
    (θ : ℕ → EuclideanSpace ℝ (Fin K)) (n : ℕ) (s : S) (a : ActionSpace M) :
    legendreDiffOp (fun a' ↦ fourierCritic φ ω θ n (s, a')) a =
      ∑ j : Fin K, ((θ n).ofLp j) • legendreDiffOp (fun a' ↦ fourierBasis φ ω j (s, a')) a := by
  have heq : extendActionFn (fun a' ↦ fourierCritic φ ω θ n (s, a')) =ᶠ[𝓝 a.1]
      fun x ↦ ∑ j : Fin K, (θ n).ofLp j *
        extendActionFn (fun a' ↦ fourierBasis φ ω j (s, a')) x := by
    filter_upwards [(isOpen_actionBox M).mem_nhds a.2] with x hx
    rw [extendActionFn_coe (fun a' ↦ fourierCritic φ ω θ n (s, a')) ⟨x, hx⟩,
      fourierCritic_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [extendActionFn_coe (fun a' ↦ fourierBasis φ ω j (s, a')) ⟨x, hx⟩, fourierBasis_apply]
  have hpart : ∀ i : Fin M,
      actionPartial (fun a' ↦ fourierCritic φ ω θ n (s, a')) a i =
        ∑ j : Fin K, (θ n).ofLp j * actionPartial (fun a' ↦ fourierBasis φ ω j (s, a')) a i := by
    intro i
    rw [actionPartial_def, heq.fderiv_eq]
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((contDiffAt_extendActionFn (isC2OnAction_fourierBasis φ ω j s) a).differentiableAt
        two_ne_zero).hasFDerivAt.const_mul ((θ n).ofLp j)
    rw [hsum.fderiv]
    simp [sum_apply, smul_apply, smul_eq_mul, actionPartial_def]
  have hhess : ∀ i k : Fin M,
      actionHessian (fun a' ↦ fourierCritic φ ω θ n (s, a')) a i k =
        ∑ j : Fin K, (θ n).ofLp j *
          actionHessian (fun a' ↦ fourierBasis φ ω j (s, a')) a i k := by
    intro i k
    have hf1 : (fun x ↦ fderiv ℝ (extendActionFn (fun a' ↦ fourierCritic φ ω θ n (s, a'))) x
          (EuclideanSpace.single k 1)) =ᶠ[𝓝 a.1]
        fun x ↦ ∑ j : Fin K, (θ n).ofLp j *
          fderiv ℝ (extendActionFn (fun a' ↦ fourierBasis φ ω j (s, a'))) x
            (EuclideanSpace.single k 1) := by
      filter_upwards [(isOpen_actionBox M).mem_nhds a.2] with x hx
      have heqx : extendActionFn (fun a' ↦ fourierCritic φ ω θ n (s, a')) =ᶠ[𝓝 x]
          fun y ↦ ∑ j : Fin K, (θ n).ofLp j *
            extendActionFn (fun a' ↦ fourierBasis φ ω j (s, a')) y := by
        filter_upwards [(isOpen_actionBox M).mem_nhds hx] with y hy
        rw [extendActionFn_coe (fun a' ↦ fourierCritic φ ω θ n (s, a')) ⟨y, hy⟩,
          fourierCritic_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [extendActionFn_coe (fun a' ↦ fourierBasis φ ω j (s, a')) ⟨y, hy⟩, fourierBasis_apply]
      rw [heqx.fderiv_eq]
      have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        ((contDiffAt_extendActionFn (isC2OnAction_fourierBasis φ ω j s) ⟨x, hx⟩).differentiableAt
          two_ne_zero).hasFDerivAt.const_mul ((θ n).ofLp j)
      rw [hsum.fderiv]
      simp [sum_apply, smul_apply, smul_eq_mul]
    rw [actionHessian_apply, hf1.fderiv_eq]
    have hdiff : ∀ j : Fin K, DifferentiableAt ℝ
        (fun x ↦ fderiv ℝ (extendActionFn (fun a' ↦ fourierBasis φ ω j (s, a'))) x
          (EuclideanSpace.single k 1)) a.1 := by
      intro j
      have h1 := ((contDiffAt_extendActionFn (isC2OnAction_fourierBasis φ ω j s) a).fderiv_right
        (m := 1) le_rfl).differentiableAt one_ne_zero
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).hasFDerivAt.comp a.1
        h1.hasFDerivAt).differentiableAt
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hdiff j).hasFDerivAt.const_mul ((θ n).ofLp j)
    rw [hsum.fderiv]
    simp [sum_apply, smul_apply, smul_eq_mul, actionHessian_apply]
  ext i k
  rw [legendreDiffOp_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, legendreDiffOp_apply]
  split_ifs with hik
  · subst hik
    rw [hhess i i, hpart i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · rw [hhess i k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- **Remark 1 pointwise curvature bound** (`main_arxiv.tex` Eq. (1291)–(1302)):
$|\mathcal{T}(\widehat{Q}^n(s, \cdot))(a)|_{\mathrm{op}} \le
C \bigl(\sum_{j=1}^K (|\omega_j|_2^2 + 2 |\omega_j|_2)^2\bigr)^{1/2}$. -/
theorem euclMatrixOpNorm_legendreDiffOp_fourierCritic_le {S : Type*} [MeasurableSpace S] {M K : ℕ}
    {φ : Fin K → BoundedBorelMap S ℝ} (hφ : ∀ j s, |φ j s| ≤ 1)
    (ω : Fin K → EuclideanSpace ℝ (Fin M)) {θ : ℕ → EuclideanSpace ℝ (Fin K)}
    {C : ℝ} (hθ : ∀ n, ‖θ n‖ ≤ C) (n : ℕ) (s : S) (a : ActionSpace M) :
    euclMatrixOpNorm (legendreDiffOp (fun a' ↦ fourierCritic φ ω θ n (s, a')) a) ≤
      C * √(∑ j : Fin K, (‖ω j‖ ^ 2 + 2 * ‖ω j‖) ^ 2) := by
  rw [legendreDiffOp_fourierCritic_eq_sum]
  have hlin : (Matrix.toEuclideanLin (∑ j : Fin K,
      ((θ n).ofLp j) •
        legendreDiffOp (fun a' ↦ fourierBasis φ ω j (s, a')) a)).toContinuousLinearMap =
      ∑ j : Fin K, ((θ n).ofLp j) •
        (Matrix.toEuclideanLin
          (legendreDiffOp (fun a' ↦ fourierBasis φ ω j (s, a')) a)).toContinuousLinearMap := by
    ext v i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      smul_eq_mul, Finset.mul_sum]
  rw [euclMatrixOpNorm_def, hlin]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin K))
    (fun j ↦ |(θ n).ofLp j|) (fun j ↦ ‖ω j‖ ^ 2 + 2 * ‖ω j‖)
  have hθnorm : √(∑ j : Fin K, |(θ n).ofLp j| ^ 2) = ‖θ n‖ := by
    have hsq : ∑ j : Fin K, |(θ n).ofLp j| ^ 2 = ‖θ n‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ sq_abs _
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]
  calc ‖∑ j : Fin K, ((θ n).ofLp j) •
          (Matrix.toEuclideanLin
            (legendreDiffOp (fun a' ↦ fourierBasis φ ω j (s, a')) a)).toContinuousLinearMap‖
      ≤ ∑ j : Fin K, ‖((θ n).ofLp j) •
          (Matrix.toEuclideanLin
            (legendreDiffOp (fun a' ↦ fourierBasis φ ω j (s, a')) a)).toContinuousLinearMap‖ :=
        norm_sum_le _ _
    _ = ∑ j : Fin K, |(θ n).ofLp j| *
          euclMatrixOpNorm (legendreDiffOp (fun a' ↦ fourierBasis φ ω j (s, a')) a) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, euclMatrixOpNorm_def]
    _ ≤ ∑ j : Fin K, |(θ n).ofLp j| * (‖ω j‖ ^ 2 + 2 * ‖ω j‖) := by
        gcongr with j
        exact euclMatrixOpNorm_legendreDiffOp_fourierBasis_le hφ ω j s a
    _ ≤ √(∑ j : Fin K, |(θ n).ofLp j| ^ 2) * √(∑ j : Fin K, (‖ω j‖ ^ 2 + 2 * ‖ω j‖) ^ 2) := hcs
    _ = ‖θ n‖ * √(∑ j : Fin K, (‖ω j‖ ^ 2 + 2 * ‖ω j‖) ^ 2) := by rw [hθnorm]
    _ ≤ C * √(∑ j : Fin K, (‖ω j‖ ^ 2 + 2 * ‖ω j‖) ^ 2) := by gcongr; exact hθ n

/-- `HasBoundedCriticCurvature` for the linear Fourier critic. -/
theorem hasBoundedCriticCurvature_fourierCritic {S : Type*} [MeasurableSpace S] {M K : ℕ}
    {φ : Fin K → BoundedBorelMap S ℝ} (hφ : ∀ j s, |φ j s| ≤ 1)
    (ω : Fin K → EuclideanSpace ℝ (Fin M)) {θ : ℕ → EuclideanSpace ℝ (Fin K)}
    {C : ℝ} (hθ : ∀ n, ‖θ n‖ ≤ C) :
    HasBoundedCriticCurvature (fourierCritic φ ω θ) := by
  rw [hasBoundedCriticCurvature_iff]
  refine ⟨C * √(∑ j : Fin K, (‖ω j‖ ^ 2 + 2 * ‖ω j‖) ^ 2), ?_⟩
  rintro _ ⟨⟨n, s, a⟩, rfl⟩
  exact euclMatrixOpNorm_legendreDiffOp_fourierCritic_le hφ ω hθ n s a

/-- **Remark 1 global curvature supremum bound** (`main_arxiv.tex` Eq. (1291)–(1302)). -/
theorem criticCurvatureSup_fourierCritic_le {S : Type*} [MeasurableSpace S] {M K : ℕ}
    {φ : Fin K → BoundedBorelMap S ℝ} (hφ : ∀ j s, |φ j s| ≤ 1)
    (ω : Fin K → EuclideanSpace ℝ (Fin M)) {θ : ℕ → EuclideanSpace ℝ (Fin K)}
    {C : ℝ} (hC : 0 ≤ C) (hθ : ∀ n, ‖θ n‖ ≤ C) :
    criticCurvatureSup (fourierCritic φ ω θ) ≤
      C * √(∑ j : Fin K, (‖ω j‖ ^ 2 + 2 * ‖ω j‖) ^ 2) :=
  criticCurvatureSup_le_of_forall (by positivity) fun n s a ↦
    euclMatrixOpNorm_legendreDiffOp_fourierCritic_le hφ ω hθ n s a

/-- **Remark 1 sufficient curvature condition** (`main_arxiv.tex` Eq. (1306)):
if $\bigl(\sum_{j=1}^K (|\omega_j|_2^2 + 2 |\omega_j|_2)^2\bigr)^{1/2} < \frac{2\tau}{C}$ for
$C > 0$, then $R_{\widehat{Q}} / 2 < \tau$. -/
theorem fourierCritic_curvature_condition {S : Type*} [MeasurableSpace S] {M K : ℕ}
    (mdp : EntropyRegMDP S M) {φ : Fin K → BoundedBorelMap S ℝ} (hφ : ∀ j s, |φ j s| ≤ 1)
    (ω : Fin K → EuclideanSpace ℝ (Fin M)) {θ : ℕ → EuclideanSpace ℝ (Fin K)}
    {C : ℝ} (hC : 0 < C) (hθ : ∀ n, ‖θ n‖ ≤ C)
    (hfreq : √(∑ j : Fin K, (‖ω j‖ ^ 2 + 2 * ‖ω j‖) ^ 2) < 2 * mdp.tau / C) :
    criticCurvatureSup (fourierCritic φ ω θ) / 2 < mdp.tau := by
  have hR := criticCurvatureSup_fourierCritic_le hφ ω hC.le hθ
  have hmul : C * √(∑ j : Fin K, (‖ω j‖ ^ 2 + 2 * ‖ω j‖) ^ 2) < 2 * mdp.tau := by
    calc C * √(∑ j : Fin K, (‖ω j‖ ^ 2 + 2 * ‖ω j‖) ^ 2)
        < C * (2 * mdp.tau / C) := mul_lt_mul_of_pos_left hfreq hC
      _ = 2 * mdp.tau := mul_div_cancel₀ _ hC.ne'
  linarith

/-! ### Second-order convex analysis bridges from Hessian bounds (`eq:strong_smooth_cocoercive`) -/

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  have heq : (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by ext t; simp
  rw [heq]
  exact IntervalIntegrable.sum s hf

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      have hg : IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b :=
        intervalIntegrable_finset_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j s)) hg,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Strong convexity on a convex set from a Hessian lower bound**: if $f \in C^2(\mathbb{R}^d)$
satisfies $\kappa \|v\|_2^2 \le D^2 f(w)[v, v]$ for all $w \in s$ (convex) and $v \in \mathbb{R}^d$,
then `StrongConvexOn s κ f`. -/
theorem strongConvexOn_of_hessian_lower_bound {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : Convex ℝ s) {κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hlow : ∀ w ∈ s, ∀ v : EuclideanSpace ℝ (Fin d),
      κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) w v v) :
    StrongConvexOn s κ f := by
  rw [strongConvexOn_iff_convex]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ f w - κ / 2 * ‖w‖ ^ 2
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (y - x)
  let h : ℝ → ℝ := fun t ↦ g (γ t)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦ by
    have : γ t = (1 - t) • x + t • y := by simp [γ]; module
    rw [this]
    exact hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have hsm : HasDerivAt (fun r : ℝ ↦ r • (y - x)) ((1 : ℝ) • (y - x)) t :=
      (hasDerivAt_id t).smul_const (y - x)
    exact (hsm.congr_deriv (one_smul ℝ (y - x))).const_add x
  have hnorm_d1 : ∀ w : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ κ / 2 * ‖z‖ ^ 2)
        (κ • innerSL ℝ w) w := by
    intro w
    have h1 := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_mul (κ / 2)
    refine h1.congr_fderiv ?_
    ext v; simp [smul_eq_mul, nsmul_eq_mul]; ring
  have hg1 : ∀ w : EuclideanSpace ℝ (Fin d),
      HasFDerivAt g (fderiv ℝ f w - κ • innerSL ℝ w) w := fun w ↦
    (hf.differentiable two_ne_zero w).hasFDerivAt.fun_sub (hnorm_d1 w)
  have hh1 : ∀ t : ℝ, HasDerivAt h (fderiv ℝ f (γ t) (y - x) - κ * ⟪γ t, y - x⟫) t := by
    intro t
    have hc := (hg1 (γ t)).comp_hasDerivAt t (hγ_deriv t)
    refine hc.congr_deriv ?_
    simp [sub_apply, smul_apply, smul_eq_mul]
  have hf_diff1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hh2 : ∀ t : ℝ,
      HasDerivAt (fun r ↦ fderiv ℝ f (γ r) (y - x) - κ * ⟪γ r, y - x⟫)
        (fderiv ℝ (fderiv ℝ f) (γ t) (y - x) (y - x) - κ * ‖y - x‖ ^ 2) t := by
    intro t
    have hd1 : HasDerivAt (fun r ↦ fderiv ℝ f (γ r))
        (fderiv ℝ (fderiv ℝ f) (γ t) (y - x)) t :=
      (hf_diff1 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hf_d : HasDerivAt (fun r ↦ fderiv ℝ f (γ r) (y - x))
        (fderiv ℝ (fderiv ℝ f) (γ t) (y - x) (y - x)) t :=
      (ContinuousLinearMap.apply ℝ ℝ (y - x)).hasFDerivAt.comp_hasDerivAt t hd1
    have hin_d : HasDerivAt (fun r ↦ κ * ⟪γ r, y - x⟫) (κ * ‖y - x‖ ^ 2) t := by
      have hcomm : (fun r ↦ ⟪γ r, y - x⟫) = fun r ↦ innerSL ℝ (y - x) (γ r) := by
        ext r; exact real_inner_comm (y - x) (γ r)
      have h0 : HasDerivAt (fun r ↦ ⟪γ r, y - x⟫) (‖y - x‖ ^ 2) t := by
        rw [hcomm]
        have h1 : HasDerivAt ((innerSL ℝ (y - x)) ∘ γ) (innerSL ℝ (y - x) (y - x)) t :=
          (innerSL ℝ (y - x)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
        exact h1.congr_deriv (by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq])
      exact h0.const_mul κ
    exact hf_d.fun_sub hin_d
  have hh_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) h := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t ↦ (hh1 t).continuousAt).continuousOn
      (fun t _ ↦ (hh1 t).hasDerivWithinAt) (fun t _ ↦ (hh2 t).hasDerivWithinAt) ?_
    intro t ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    linarith [hlow (γ t) (hγ_mem t ht_icc) (y - x)]
  have hb_eq : a • x + b • y = γ b := by
    have ha' : a = 1 - b := by linarith
    rw [ha']; simp [γ]; module
  have hconv_eval := hh_conv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    ha hb hab
  have harg : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
  rw [harg] at hconv_eval
  have h0 : h 0 = g x := by simp [h, γ]
  have h1 : h 1 = g y := by simp [h, γ]
  rw [h0, h1] at hconv_eval
  simpa only [hb_eq, smul_eq_mul, h] using hconv_eval

/-- **Global $L$-smoothness from a Hessian sandwich**: if $f \in C^2(\mathbb{R}^d)$ satisfies
$0 \le D^2 f(w)[v, v] \le L \|v\|_2^2$ for all $w, v \in \mathbb{R}^d$ ($0 \le L$), then
`TauCeti.HasLipschitzGrad L f (gradient f)`. -/
theorem hasLipschitzGrad_of_hessian_bounds {d : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hlow : ∀ w v : EuclideanSpace ℝ (Fin d), 0 ≤ fderiv ℝ (fderiv ℝ f) w v v)
    (hupp : ∀ w v : EuclideanSpace ℝ (Fin d), fderiv ℝ (fderiv ℝ f) w v v ≤ L * ‖v‖ ^ 2) :
    TauCeti.HasLipschitzGrad L f (gradient f) := by
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hL, fun w ↦ ?_, fun x y ↦ ?_⟩
  · have hg := (hf.differentiable two_ne_zero w).hasGradientAt.hasFDerivAt
    refine hg.congr_fderiv ?_
    ext v; simp
  · have hop : ∀ w : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ L := by
      intro w
      refine ContinuousLinearMap.opNorm_le_bound _ hL fun u ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL (norm_nonneg u)) fun v ↦ ?_
      set B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
        fderiv ℝ (fderiv ℝ f) w
      have hsym : ∀ a b, B a b = B b a :=
        ((hf.contDiffAt (x := w)).isSymmSndFDerivAt (by simp)).eq
      by_cases hu : u = 0
      · simp [hu]
      by_cases hv : v = 0
      · simp [hv]
      have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set u' := (‖u‖⁻¹) • u
      set v' := (‖v‖⁻¹) • v
      have hu' : ‖u'‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hun), inv_mul_cancel₀ hun.ne']
      have hv' : ‖v'‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
      have hpol : 4 * B u' v' = B (u' + v') (u' + v') - B (u' - v') (u' - v') := by
        simp only [map_add, map_sub, add_apply, sub_apply, hsym v' u']
        ring
      have hpar : ‖u' + v'‖ ^ 2 + ‖u' - v'‖ ^ 2 = 2 * ‖u'‖ ^ 2 + 2 * ‖v'‖ ^ 2 := by
        linarith [parallelogram_law_with_norm ℝ u' v']
      have habs_uv' : |B u' v'| ≤ L := by
        have hlo1 : 0 ≤ B (u' + v') (u' + v') := hlow w _
        have hlo2 : 0 ≤ B (u' - v') (u' - v') := hlow w _
        have hhi1 : B (u' + v') (u' + v') ≤ L * ‖u' + v'‖ ^ 2 := hupp w _
        have hhi2 : B (u' - v') (u' - v') ≤ L * ‖u' - v'‖ ^ 2 := hupp w _
        have hsum4 : ‖u' + v'‖ ^ 2 + ‖u' - v'‖ ^ 2 = 4 := by rw [hpar, hu', hv']; ring
        have hle4 : 4 * B u' v' ≤ 4 * L := by nlinarith [sq_nonneg ‖u' - v'‖]
        have hge4 : -(4 * L) ≤ 4 * B u' v' := by nlinarith [sq_nonneg ‖u' + v'‖]
        rw [abs_le]; constructor <;> linarith
      have hscale : B u v = (‖u‖ * ‖v‖) * B u' v' := by
        simp only [u', v', map_smul, smul_apply, smul_eq_mul]
        field_simp [hun.ne', hvn.ne']
      rw [Real.norm_eq_abs, hscale, abs_mul, abs_of_pos (mul_pos hun hvn)]
      calc ‖u‖ * ‖v‖ * |B u' v'| ≤ ‖u‖ * ‖v‖ * L := by gcongr
        _ = L * ‖u‖ * ‖v‖ := by ring
    have hmvt : ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖ := by
      have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) le_rfl
      exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
        (fun w _ ↦ h1.differentiable one_ne_zero w) (fun w _ ↦ hop w) convex_univ
        (mem_univ y) (mem_univ x)
    have hgrad_norm : ‖gradient f x - gradient f y‖ = ‖fderiv ℝ f x - fderiv ℝ f y‖ := by
      rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [hgrad_norm]
    exact hmvt

/-- **Nesterov cocoercivity on any convex set from a Hessian sandwich**
(`\label{eq:strong_smooth_cocoercive}`, Eq. (1640)): if $f \in C^2(\mathbb{R}^d)$ satisfies
$\kappa \|v\|_2^2 \le D^2 f(w)[v, v] \le L \|v\|_2^2$ for all $w \in s$ (convex) and
$v \in \mathbb{R}^d$, with $0 < \kappa \le L$, then for all $w_1, w_2 \in s$,
$$\langle \nabla f(w_1) - \nabla f(w_2), w_1 - w_2 \rangle
  \ge \frac{\kappa L}{\kappa + L} \|w_1 - w_2\|_2^2
    + \frac{1}{\kappa + L} \|\nabla f(w_1) - \nabla f(w_2)\|_2^2.$$
Proved via the averaged symmetric Hessian operator
$A = \int_0^1 \nabla^2 f(w_2 + t(w_1 - w_2)) \, dt$. -/
theorem cocoercive_on_convex_of_hessian_bounds {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : Convex ℝ s) {κ L : ℝ} (hκ : 0 < κ) (hκL : κ ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (hlow : ∀ w ∈ s, ∀ v : EuclideanSpace ℝ (Fin d),
      κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) w v v)
    (hupp : ∀ w ∈ s, ∀ v : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fderiv ℝ f) w v v ≤ L * ‖v‖ ^ 2)
    {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hw₁ : w₁ ∈ s) (hw₂ : w₂ ∈ s) :
    (κ * L / (κ + L)) * ‖w₁ - w₂‖ ^ 2 +
        (1 / (κ + L)) * ‖gradient f w₁ - gradient f w₂‖ ^ 2 ≤
      ⟪gradient f w₁ - gradient f w₂, w₁ - w₂⟫ := by
  let δ : EuclideanSpace ℝ (Fin d) := w₁ - w₂
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ w₂ + t • δ
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦ by
    have : γ t = (1 - t) • w₂ + t • w₁ := by simp [γ, δ]; module
    rw [this]
    exact hs hw₂ hw₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ δ t := fun t ↦ by
    have hsm : HasDerivAt (fun r : ℝ ↦ r • δ) ((1 : ℝ) • δ) t :=
      (hasDerivAt_id t).smul_const δ
    exact (hsm.congr_deriv (one_smul ℝ δ)).const_add w₂
  have hf_diff1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h2c : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  let H : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun t ↦ fderiv ℝ (fderiv ℝ f) (γ t)
  have hH_cont : Continuous H := h2c.comp hγ_cont
  let M_avg : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦
      ∫ t in (0 : ℝ)..1, H t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hM_quad : ∀ u v : EuclideanSpace ℝ (Fin d),
      ⟪u, Matrix.toEuclideanLin M_avg v⟫ = ∫ t in (0 : ℝ)..1, H t u v := by
    intro u v
    have hH_int : ∀ i j : Fin d,
        IntervalIntegrable (fun t ↦ H t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          volume 0 1 := fun i j ↦
      (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
        ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous.comp
          hH_cont)).intervalIntegrable 0 1)
    have hu_eq : u = ∑ i : Fin d, (u.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    have hv_eq : v = ∑ j : Fin d, (v.ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    have hpt : ∀ t : ℝ, H t u v =
        ∑ i : Fin d, ∑ j : Fin d,
          (u.ofLp i * v.ofLp j) * H t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      intro t
      conv_lhs => rw [hu_eq, hv_eq]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hpt]
    rw [intervalIntegral_finset_sum Finset.univ
        (fun i t ↦ ∑ j : Fin d, (u.ofLp i * v.ofLp j) *
          H t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (fun i _ ↦ intervalIntegrable_finset_sum Finset.univ _ fun j _ ↦
          (hH_int i j).const_mul _)]
    have hinner :
        ⟪u, Matrix.toEuclideanLin M_avg v⟫ =
          ∑ i : Fin d, ∑ j : Fin d, u.ofLp i * v.ofLp j * M_avg i j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, Matrix.mulVec, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral_finset_sum Finset.univ
        (fun j t ↦ (u.ofLp i * v.ofLp j) *
          H t (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (fun j _ ↦ (hH_int i j).const_mul _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    rfl
  have hM_herm : M_avg.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, M_avg, Matrix.of_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact ((hf.contDiffAt (x := γ t)).isSymmSndFDerivAt (by simp)).eq _ _
  have hM_δ : Matrix.toEuclideanLin M_avg δ = gradient f w₁ - gradient f w₂ := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [hM_quad u δ, inner_sub_right, inner_gradient_right, inner_gradient_right]
    simp only [starRingEnd_apply, star_trivial]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r ↦ fderiv ℝ f (γ r) u) (H t δ u) t := by
      intro t _
      have hd1 : HasDerivAt (fun r ↦ fderiv ℝ f (γ r)) (H t δ) t :=
        (hf_diff1 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt t hd1
    have hsym_eq : ∀ t ∈ uIcc (0 : ℝ) 1, H t u δ = H t δ u := fun t _ ↦
      ((hf.contDiffAt (x := γ t)).isSymmSndFDerivAt (by simp)).eq u δ
    rw [intervalIntegral.integral_congr hsym_eq]
    have hint : IntervalIntegrable (fun t ↦ H t δ u) volume 0 1 :=
      (((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
        ((ContinuousLinearMap.apply ℝ _ δ).continuous.comp hH_cont)).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [γ, δ]
  have hspec : ∀ i : Fin d, κ ≤ hM_herm.eigenvalues i ∧ hM_herm.eigenvalues i ≤ L := by
    intro i
    let e := hM_herm.eigenvectorBasis i
    have he_norm : ‖e‖ = 1 := hM_herm.eigenvectorBasis.orthonormal.1 i
    have hval : hM_herm.eigenvalues i = ⟪e, Matrix.toEuclideanLin M_avg e⟫ := by
      have hmul : Matrix.toEuclideanLin M_avg e = (hM_herm.eigenvalues i) • e := by
        ext k
        have hm := congrFun (hM_herm.mulVec_eigenvectorBasis i) k
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, smul_eq_mul] using hm
      rw [hmul, real_inner_smul_right, real_inner_self_eq_norm_sq, he_norm]
      ring
    rw [hval, hM_quad e e]
    have hint_e : IntervalIntegrable (fun t ↦ H t e e) volume 0 1 :=
      (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
        ((ContinuousLinearMap.apply ℝ _ e).continuous.comp hH_cont)).intervalIntegrable 0 1)
    constructor
    · calc κ = ∫ _ in (0 : ℝ)..1, κ * ‖e‖ ^ 2 := by simp [he_norm]
        _ ≤ ∫ t in (0 : ℝ)..1, H t e e :=
          intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_e
            fun t ht ↦ hlow (γ t) (hγ_mem t ht) e
    · calc ∫ t in (0 : ℝ)..1, H t e e
          ≤ ∫ _ in (0 : ℝ)..1, L * ‖e‖ ^ 2 :=
            intervalIntegral.integral_mono_on zero_le_one hint_e intervalIntegrable_const
              fun t ht ↦ hupp (γ t) (hγ_mem t ht) e
        _ = L := by simp [he_norm]
  let b := hM_herm.eigenvectorBasis
  have hc_norm : ∑ i : Fin d, ⟪b i, δ⟫ ^ 2 = ‖δ‖ ^ 2 := by
    have h := b.sum_sq_inner_right δ
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hAδ_coord : ∀ i : Fin d, ⟪b i, Matrix.toEuclideanLin M_avg δ⟫ =
      hM_herm.eigenvalues i * ⟪b i, δ⟫ := by
    intro i
    have hadj : (Matrix.toEuclideanLin M_avg).adjoint = Matrix.toEuclideanLin M_avg := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM_herm.eq]
    rw [← LinearMap.adjoint_inner_left, hadj]
    have hmul : Matrix.toEuclideanLin M_avg (b i) = (hM_herm.eigenvalues i) • b i := by
      ext k
      have hm := congrFun (hM_herm.mulVec_eigenvectorBasis i) k
      simpa [b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, smul_eq_mul] using hm
    rw [hmul, real_inner_smul_left]
  have hAδ_norm : ∑ i : Fin d, (hM_herm.eigenvalues i) ^ 2 * ⟪b i, δ⟫ ^ 2 =
      ‖Matrix.toEuclideanLin M_avg δ‖ ^ 2 := by
    have h : ∑ i : Fin d, ⟪b i, Matrix.toEuclideanLin M_avg δ⟫ ^ 2 =
        ‖Matrix.toEuclideanLin M_avg δ‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_inner_right (Matrix.toEuclideanLin M_avg δ)
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hAδ_coord i, mul_pow]
  have hAδ_inner : ∑ i : Fin d, hM_herm.eigenvalues i * ⟪b i, δ⟫ ^ 2 =
      ⟪Matrix.toEuclideanLin M_avg δ, δ⟫ := by
    set y := Matrix.toEuclideanLin M_avg δ
    have hδ_exp : δ = ∑ i : Fin d, ⟪b i, δ⟫ • b i := (b.sum_repr' δ).symm
    calc ∑ i : Fin d, hM_herm.eigenvalues i * ⟪b i, δ⟫ ^ 2
        = ∑ i : Fin d, ⟪b i, δ⟫ * ⟪b i, y⟫ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hAδ_coord i]; ring
      _ = ∑ i : Fin d, ⟪⟪b i, δ⟫ • b i, y⟫ := by
          refine Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      _ = ⟪∑ i : Fin d, ⟪b i, δ⟫ • b i, y⟫ := (sum_inner _ _ _).symm
      _ = ⟪δ, y⟫ := by rw [← hδ_exp]
      _ = ⟪y, δ⟫ := real_inner_comm y δ
  have hnonneg : 0 ≤ ∑ i : Fin d,
      (hM_herm.eigenvalues i - κ) * (L - hM_herm.eigenvalues i) * ⟪b i, δ⟫ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (hspec i).1) (sub_nonneg.mpr (hspec i).2))
        (sq_nonneg _)
  have hexpand :
      ∑ i : Fin d, (hM_herm.eigenvalues i - κ) * (L - hM_herm.eigenvalues i) * ⟪b i, δ⟫ ^ 2 =
        (κ + L) * ⟪Matrix.toEuclideanLin M_avg δ, δ⟫ - κ * L * ‖δ‖ ^ 2 -
          ‖Matrix.toEuclideanLin M_avg δ‖ ^ 2 := by
    rw [← hAδ_inner, ← hc_norm, ← hAδ_norm, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hkey : κ * L * ‖δ‖ ^ 2 + ‖Matrix.toEuclideanLin M_avg δ‖ ^ 2 ≤
      (κ + L) * ⟪Matrix.toEuclideanLin M_avg δ, δ⟫ := by linarith
  have hκL_pos : 0 < κ + L := by linarith
  rw [hM_δ] at hkey
  have hdiv := div_le_div_of_nonneg_right hkey hκL_pos.le
  rw [mul_div_cancel_left₀ _ hκL_pos.ne'] at hdiv
  calc (κ * L / (κ + L)) * ‖w₁ - w₂‖ ^ 2 +
          (1 / (κ + L)) * ‖gradient f w₁ - gradient f w₂‖ ^ 2
      = (κ * L * ‖δ‖ ^ 2 + ‖gradient f w₁ - gradient f w₂‖ ^ 2) / (κ + L) := by
        simp only [δ]; ring
    _ ≤ ⟪gradient f w₁ - gradient f w₂, w₁ - w₂⟫ := hdiv

end Papers.arxiv_2609_35466
