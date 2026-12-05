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
public import Papers.arxiv_2604_27355.SmoothedDynamics
public import Papers.arxiv_2604_27355.SmoothedReachability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-!
# Sections 6.1 & 6.3: Unconstrained and Constrained Scalar Quadratic Experiments

Formalization under standard Lean axioms of the scalar quadratic optimization experiments in
Sections 6.1 and 6.3 of `6_Experiments.tex`:

1. **Section 6.1 (`subsec: ex_quadratic_optim`)**: `quadObj`, `quadTheta`, `objAssumptions_quadObj`,
   `paramAssumptions_quadTheta`, `pgdContractRate_quad` ($\gamma = 0.2$), `pgdStep_quadObj`,
   `xiStar_quadObj` ($\xi^\star(\theta) = -\theta/2$), `minimizerSet_quadObj`,
   `quad_init_dist_le_of_box_bound`, `quad_init_dist_twenty`, sharp curvature bounds
   `quadObj_hessianBound_valid` ($\mu_1 = 6$, $\mu_2 = 0$), and counterexamples
   `erratum_quad_mu1_prop4_counterexample` and `erratum_quad_mu1_prop5_counterexample` showing
   that the source paper's $\mu_1 = 2$ violates both Propositions 4 and 5.
2. **Section 6.3 (`subsec:ex_constrained_quadratic`)**: `sqcObj`, `sqcConstraint`,
   `not_isAffineConstraint_sqcConstraint`, `objAssumptions_sqcObj` ($m = L = 2 c_1$),
   `metricProj_sqcConstraint_apply`, `pgdStep_sqcObj_apply`, `sqcGdDyn`,
   `pgdStep_sqcObj_eq_max_sqcGdDyn`, explicit box Lipschitz bounds `sqcLipschitzBound` /
   `abs_sqcGdDyn_sub_le` / `abs_pgdStep_sqcObj_sub_le` / `sqcBoxLipschitzBound`, Proposition 6 box
   bounds `sqc_smoothed_bounds_of_box`, contraction rate `pgdContractRate_sqcConcrete`, and the
   concrete smoothed SLS reachability instantiation `sqc_concrete_smoothed_reachability`
   ($c_1 = 0.0521$, $c_2 = 0.0054$, $\alpha \in [9.54, 9.56]$, $\delta = 0.1$, horizon $N = 1$).

## Source correspondence

Read against `6_Experiments.tex`:

* `\label{subsec: ex_quadratic_optim}`, `\eqref{eq:scalar_quadratic_cost}`,
  `\eqref{eq:scalar_quadratic_pgd}`: `quadObj`, `quadTheta`, `pgdStep_quadObj`,
  `pgdContractRate_quad`, `xiStar_quadObj`, `minimizerSet_quadObj`,
  `quad_init_dist_le_of_box_bound`, `quad_init_dist_twenty`.
* `\label{subsec:ex_constrained_quadratic}`, `\eqref{eq:scalar_quadratic_constrained_cost}`:
  `sqcObj`, `sqcConstraint`, `not_isAffineConstraint_sqcConstraint`, `objAssumptions_sqcObj`,
  `pgdStep_sqcObj_apply`, `pgdStep_sqcObj_eq_max_sqcGdDyn`, `sqcLipschitzBound`,
  `abs_sqcGdDyn_sub_le`, `abs_pgdStep_sqcObj_sub_le`, `sqcBoxLipschitzBound`,
  `sqc_smoothed_bounds_of_box`, `pgdContractRate_sqcConcrete`,
  `sqc_concrete_smoothed_reachability`.

## Formalization notes

* In Section VI-A, the preprint claims curvature bound
  $\mu_1 = 2, \mu_2 = 0$ for $f_{\mathrm{PGD,sq}}(\xi, \theta, \alpha) = \xi - \alpha(2\xi +
  \theta)$. Because $\partial^2 f_1 / \partial\xi\partial\alpha = -2$ and
  $\partial^2 f_1 / \partial\theta\partial\alpha = -1$, the true $(\ell_\infty \to \ell_1)$
  Lipschitz constant of $\nabla f_1$ is $\mu_1 = 6$ (and the quadratic Taylor constant in
  Prop. 5 is $3$). Witnessed by `erratum_quad_mu1_prop4_counterexample` and
  `erratum_quad_mu1_prop5_counterexample`.
-/

@[expose] public section

noncomputable section

open Matrix Metric Set TauCeti
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2604_27355

private lemma toDual_eq_innerSL_qe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) : InnerProductSpace.toDual ℝ E x = innerSL ℝ x := by
  ext v; simp

private lemma euclid1_norm_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq

private lemma euclid1_vecLInfNorm_eq_norm (x : EuclideanSpace ℝ (Fin 1)) :
    vecLInfNorm x.ofLp = ‖x‖ := by
  refine le_antisymm (vecLInfNorm_le_euclidNorm x) ?_
  have h1 := euclidNorm_le_sqrt_mul_vecLInfNorm x
  rw [Fintype.card_fin, Nat.cast_one, Real.sqrt_one, one_mul] at h1
  exact h1

/-! ### Section 6.1: Unconstrained Scalar Quadratic Optimization -/

section ScalarQuadratic

/-- Scalar quadratic objective $J_{\mathrm{sq}}(\xi, \theta) := \xi_0^2 + \theta_0 \xi_0$
`\eqref{eq:scalar_quadratic_cost}`. -/
def quadObj (ξ : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (ξ 0) ^ 2 + θ 0 * ξ 0

/-- Definitional formula for `quadObj`. -/
theorem quadObj_def (ξ θ : EuclideanSpace ℝ (Fin 1)) :
    quadObj ξ θ = (ξ 0) ^ 2 + θ 0 * ξ 0 :=
  rfl

/-- Parameter uncertainty set $\Theta_{\mathrm{sq}} := [-0.1, 0.1] \subset \mathbb{R}^1$. -/
def quadTheta : Set (EuclideanSpace ℝ (Fin 1)) :=
  {θ | θ 0 ∈ Set.Icc (-0.1 : ℝ) 0.1}

/-- Definitional formula for `quadTheta`. -/
theorem quadTheta_def :
    quadTheta = {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ Set.Icc (-0.1 : ℝ) 0.1} :=
  rfl

private lemma quadObj_hasGradientAt (ξ θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z ↦ quadObj z θ)
      ((2 * ξ 0 + θ 0) • EuclideanSpace.single 0 (1 : ℝ)) ξ := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL_qe]
  have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) ξ := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
  refine ((hp.pow 2).add (hp.const_mul (θ 0))).congr_fderiv ?_
  ext1 v
  simp [PiLp.inner_apply, smul_eq_mul]
  ring

/-- Gradient of `quadObj`: $\nabla_\xi J_{\mathrm{sq}}(\xi, \theta) = 2 \xi_0 + \theta_0$. -/
theorem gradXi_quadObj (ξ θ : EuclideanSpace ℝ (Fin 1)) :
    gradXi quadObj ξ θ = (2 * ξ 0 + θ 0) • EuclideanSpace.single 0 (1 : ℝ) := by
  rw [gradXi_def]; exact (quadObj_hasGradientAt ξ θ).gradient

/-- `quadObj` satisfies `ObjAssumptions` over any parameter set $\Theta$ with $m = L = 2$. -/
theorem objAssumptions_quadObj (Θ : Set (EuclideanSpace ℝ (Fin 1))) :
    ObjAssumptions quadObj Θ 2 2 := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  have hC2 : ContDiff ℝ 2 (Function.uncurry quadObj) := by
    have hξ : ContDiff ℝ 2 (fun p : E₁ × E₁ ↦ p.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_fst
    have hθ : ContDiff ℝ 2 (fun p : E₁ × E₁ ↦ p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_snd
    exact (hξ.pow 2).add (hθ.mul hξ)
  have hLip2 : ∃ L₂ : ℝ≥0, LipschitzWith L₂ (fderiv ℝ (fderiv ℝ (Function.uncurry quadObj))) := by
    let p1 : (E₁ × E₁) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp (ContinuousLinearMap.fst ℝ E₁ E₁)
    let p2 : (E₁ × E₁) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp (ContinuousLinearMap.snd ℝ E₁ E₁)
    let B : (E₁ × E₁) →L[ℝ] ((E₁ × E₁) →L[ℝ] ℝ) :=
      (2 : ℝ) • p1.smulRight p1 + p2.smulRight p1 + p1.smulRight p2
    have hfd : fderiv ℝ (Function.uncurry quadObj) = fun p ↦ B p := by
      ext1 p
      have h1 : HasFDerivAt (Function.uncurry quadObj) (B p) p := by
        refine ((p1.hasFDerivAt.pow 2).add (p2.hasFDerivAt.mul p1.hasFDerivAt)).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro q; simp [B, p1, p2]; ring
      exact h1.fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ (Function.uncurry quadObj)) = fun _ ↦ B := by
      ext1 p; rw [hfd]; exact B.hasFDerivAt.fderiv
    rw [hfd2]; exact ⟨0, LipschitzWith.const _⟩
  refine ObjAssumptions.of_strongConvexOn_hasLipschitzGrad
    (by norm_num) le_rfl hC2 hLip2 ?_ ?_
  · intro θ _; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [quadObj, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    have hnorm : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; rfl
    rw [hnorm]; obtain rfl : a = 1 - b := eq_sub_of_add_eq hab; ring_nf; rfl
  · intro θ _; refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · simpa [gradXi_quadObj x θ, ← toDual_eq_innerSL_qe] using
        (quadObj_hasGradientAt x θ).hasFDerivAt
    · dsimp only
      rw [gradXi_quadObj x θ, gradXi_quadObj y θ, ← sub_smul, norm_smul, Real.norm_eq_abs,
        show ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 by simp, mul_one,
        euclid1_norm_eq_abs (x - y)]
      have hsub : (x - y) 0 = x 0 - y 0 := rfl
      rw [hsub, show (2 * x 0 + θ 0) - (2 * y 0 + θ 0) = 2 * (x 0 - y 0) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- `quadTheta` is nonempty, convex, and compact. -/
theorem paramAssumptions_quadTheta : ParamAssumptions quadTheta := by
  have hclosed : IsClosed quadTheta :=
    isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous
  have hbdd : Bornology.IsBounded quadTheta := by
    refine isBounded_iff_forall_norm_le.mpr ⟨0.1, fun θ hθ ↦ ?_⟩
    rw [euclid1_norm_eq_abs]
    exact abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨⟨0, by norm_num [quadTheta]⟩, fun x hx y hy a b ha hb hab ↦
    convex_Icc (-0.1 : ℝ) 0.1 hx hy ha hb hab,
    Metric.isCompact_of_isClosed_isBounded hclosed hbdd⟩

/-- $\mathrm{diam}(\Theta_{\mathrm{sq}}) = 0.2$. -/
theorem diam_quadTheta : Metric.diam quadTheta = 0.2 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy ↦ ?_) ?_
  · rw [dist_eq_norm, euclid1_norm_eq_abs]
    have hsub : (x - y) 0 = x 0 - y 0 := rfl
    rw [hsub]
    exact abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · have hp : WithLp.toLp 2 ![(0.1 : ℝ)] ∈ quadTheta := by norm_num [quadTheta]
    have hm : WithLp.toLp 2 ![(-0.1 : ℝ)] ∈ quadTheta := by norm_num [quadTheta]
    have hdist := Metric.dist_le_diam_of_mem paramAssumptions_quadTheta.isCompact.isBounded hm hp
    have hnorm : dist (WithLp.toLp 2 ![(-0.1 : ℝ)] : EuclideanSpace ℝ (Fin 1))
        (WithLp.toLp 2 ![(0.1 : ℝ)]) = 0.2 := by
      rw [dist_eq_norm, euclid1_norm_eq_abs]
      norm_num
    linarith

/-- PGD contraction rate for $m = L = 2$, $c_\alpha = 0.4$, $C_\alpha = 0.6$ is $\gamma = 0.2$. -/
theorem pgdContractRate_quad : pgdContractRate 2 2 0.4 0.6 = 0.2 := by
  rw [pgdContractRate_def]
  norm_num

/-- Unconstrained PGD dynamics `\eqref{eq:scalar_quadratic_pgd}`:
$f_{\mathrm{PGD,sq}}(\xi, \theta, \alpha) = \xi_0 - \alpha (2 \xi_0 + \theta_0)$. -/
theorem pgdStep_quadObj (ξ θ : EuclideanSpace ℝ (Fin 1)) (α : ℝ) :
    (pgdStep quadObj Set.univ ξ θ α) 0 = ξ 0 - α * (2 * ξ 0 + θ 0) := by
  rw [pgdStep_def, Optimization.metricProj_eq_self (Set.mem_univ _), gradXi_quadObj]
  simp [EuclideanSpace.single]

/-- Unique unconstrained minimizer $\xi^\star(\theta) = -\theta_0 / 2$ of `quadObj`. -/
theorem xiStar_quadObj (θ : EuclideanSpace ℝ (Fin 1)) :
    (xiStar quadObj Set.univ θ) 0 = -θ 0 / 2 := by
  have hmem : θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := Set.mem_univ θ
  have huniq : xiStar quadObj Set.univ θ = WithLp.toLp 2 ![-θ 0 / 2] := by
    refine (xiStar_eq_iff (objAssumptions_quadObj Set.univ)
      ⟨Set.univ_nonempty, convex_univ, isClosed_univ⟩ hmem _).2 ⟨Set.mem_univ _, fun z _ ↦ ?_⟩
    change quadObj (WithLp.toLp 2 ![-θ 0 / 2]) θ ≤ quadObj z θ
    simp only [quadObj_def, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (z 0 + θ 0 / 2)]
  rw [huniq]
  rfl

/-- Explicit minimizer set $\mathcal{S}_\xi^\star = [-0.05, 0.05]$ for `quadObj` over
`quadTheta`. -/
theorem minimizerSet_quadObj :
    minimizerSet quadObj Set.univ quadTheta =
      {ξ : EuclideanSpace ℝ (Fin 1) | ξ 0 ∈ Set.Icc (-0.05 : ℝ) 0.05} := by
  ext ξ
  rw [minimizerSet_eq_image (objAssumptions_quadObj quadTheta)
    ⟨Set.univ_nonempty, convex_univ, isClosed_univ⟩]
  simp only [mem_image, Set.mem_ofPred_eq, mem_Icc, quadTheta]
  constructor
  · rintro ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩
    rw [xiStar_quadObj]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨WithLp.toLp 2 ![-2 * ξ 0], ⟨by norm_num; linarith, by norm_num; linarith⟩, ?_⟩
    ext i
    fin_cases i
    change (xiStar quadObj Set.univ (WithLp.toLp 2 ![-2 * ξ 0])).ofLp 0 = ξ.ofLp 0
    rw [xiStar_quadObj]
    simp only [Matrix.cons_val_fin_one]
    ring

/-- **Section 6.1 initial-distance bound from iterate box bounds**:
if every PGD iterate $\xi_N = \phi_N(\xi_0, \theta, \alpha_{0:N-1})$ satisfies
$\underline{\xi} \le \xi_N \le \overline{\xi}$ coordinatewise and $1 \le N$, then
$\|\xi_0 - \xi^\star(\theta)\|_2 \le \|\overline{\xi} - \underline{\xi}\|_2 / (1 - \gamma^N)$. -/
theorem quad_init_dist_le_of_box_bound
    {ξ₀ ξLo ξHi : EuclideanSpace ℝ (Fin 1)} (hξ₀ : ∀ i, ξLo i ≤ ξ₀ i ∧ ξ₀ i ≤ ξHi i)
    {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ quadTheta)
    {N : ℕ} (hN : 1 ≤ N) {α : Fin N → ℝ} (hα : ∀ j : Fin N, α j ∈ Set.Icc (0.4 : ℝ) 0.6)
    (hboxN : ∀ i, ξLo i ≤ pgdIterate quadObj Set.univ ξ₀ θ N α i ∧
      pgdIterate quadObj Set.univ ξ₀ θ N α i ≤ ξHi i) :
    ‖ξ₀ - xiStar quadObj Set.univ θ‖ ≤
      ‖ξHi - ξLo‖ / (1 - (0.2 : ℝ) ^ N) := by
  have hObj := objAssumptions_quadObj quadTheta
  have hC : ConstraintAssumptions (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
    ⟨Set.univ_nonempty, convex_univ, isClosed_univ⟩
  have hconv := pgdIterate_norm_sub_xiStar_le hObj hC (by norm_num) (by norm_num) ξ₀ hθ N hα
  rw [pgdContractRate_quad] at hconv
  have h0_mem := hξ₀ 0
  have hN_mem := hboxN 0
  have hdiffN : ‖ξ₀ - pgdIterate quadObj Set.univ ξ₀ θ N α‖ ≤ ‖ξHi - ξLo‖ := by
    rw [euclid1_norm_eq_abs, euclid1_norm_eq_abs]
    have hsub1 : (ξ₀ - pgdIterate quadObj Set.univ ξ₀ θ N α) 0 =
        ξ₀ 0 - pgdIterate quadObj Set.univ ξ₀ θ N α 0 := rfl
    have hsub2 : (ξHi - ξLo) 0 = ξHi 0 - ξLo 0 := rfl
    rw [hsub1, hsub2, abs_of_nonneg (by linarith [h0_mem.1, h0_mem.2] : 0 ≤ ξHi 0 - ξLo 0)]
    exact abs_le.2 ⟨by linarith [h0_mem.1, hN_mem.2], by linarith [h0_mem.2, hN_mem.1]⟩
  have htri : ‖ξ₀ - xiStar quadObj Set.univ θ‖ ≤
      ‖ξ₀ - pgdIterate quadObj Set.univ ξ₀ θ N α‖ +
        ‖pgdIterate quadObj Set.univ ξ₀ θ N α - xiStar quadObj Set.univ θ‖ := by
    rw [norm_sub_rev (pgdIterate quadObj Set.univ ξ₀ θ N α)]
    simpa [sub_add_sub_cancel] using
      norm_sub_le (ξ₀ - pgdIterate quadObj Set.univ ξ₀ θ N α)
        (xiStar quadObj Set.univ θ - pgdIterate quadObj Set.univ ξ₀ θ N α)
  have hpow_lt : (0.2 : ℝ) ^ N < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  refine (le_div_iff₀ (sub_pos.2 hpow_lt)).2 ?_
  linarith

/-- Concrete Section 6.1 instantiation with $\xi_0 = 1$, $\overline{\xi} = 10$,
$\underline{\xi} = -10$, and $N = 20$. -/
theorem quad_init_dist_twenty
    {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ quadTheta)
    {α : Fin 20 → ℝ} (hα : ∀ j : Fin 20, α j ∈ Set.Icc (0.4 : ℝ) 0.6)
    (hbox20 :
      let ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
      ∀ i, (-10 : ℝ) ≤ pgdIterate quadObj Set.univ ξ₀ θ 20 α i ∧
        pgdIterate quadObj Set.univ ξ₀ θ 20 α i ≤ 10) :
    let ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ‖ξ₀ - xiStar quadObj Set.univ θ‖ ≤ 20 / (1 - (0.2 : ℝ) ^ 20) := by
  intro ξ₀
  let ξLo : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-10]
  let ξHi : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10]
  have hnorm : ‖ξHi - ξLo‖ = 20 := by
    rw [euclid1_norm_eq_abs]
    have hsub : (ξHi - ξLo) 0 = 20 := by
      change ξHi 0 - ξLo 0 = 20
      simp only [ξHi, ξLo, Matrix.cons_val_fin_one]
      norm_num
    rw [hsub]
    exact abs_of_pos (by norm_num)
  have hbd := quad_init_dist_le_of_box_bound (ξ₀ := ξ₀) (ξLo := ξLo) (ξHi := ξHi)
    (fun i ↦ by
      fin_cases i
      simp only [ξ₀, ξLo, ξHi, Matrix.cons_val_fin_one]
      constructor <;> norm_num)
    hθ (by omega) hα (fun i ↦ by fin_cases i; exact hbox20 0)
  calc ‖ξ₀ - xiStar quadObj Set.univ θ‖
      ≤ ‖ξHi - ξLo‖ / (1 - (0.2 : ℝ) ^ 20) := hbd
    _ = 20 / (1 - (0.2 : ℝ) ^ 20) := congrArg (fun x : ℝ ↦ x / (1 - (0.2 : ℝ) ^ 20)) hnorm

/-- Explicit coordinate formula for `fullPgdStep (pgdStep quadObj Set.univ)`. -/
theorem fullPgdStep_quadObj_apply (ζ : StateIdx 1 1 → ℝ) (α : ℝ) :
    fullPgdStep (pgdStep quadObj Set.univ) ζ α =
      Sum.elim (fun _ : Fin 1 ↦ ζ (Sum.inl 0) - α * (2 * ζ (Sum.inl 0) + ζ (Sum.inr 0)))
        (fun _ : Fin 1 ↦ ζ (Sum.inr 0)) := by
  ext (i | j)
  · fin_cases i
    rw [fullPgdStep_inl]
    simpa [pairOfStateVec_fst_apply, pairOfStateVec_snd_apply] using
      pgdStep_quadObj (pairOfStateVec ζ).1 (pairOfStateVec ζ).2 α
  · fin_cases j
    rw [fullPgdStep_inr]
    rfl

private def quadFullPgdCoord0 (p : (StateIdx 1 1 → ℝ) × ℝ) : ℝ :=
  p.1 (Sum.inl 0) - p.2 * (2 * p.1 (Sum.inl 0) + p.1 (Sum.inr 0))

private lemma quadFullPgdCoord0_hasFDerivAt (p : (StateIdx 1 1 → ℝ) × ℝ) :
    HasFDerivAt quadFullPgdCoord0
      ((1 - 2 * p.2) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx 1 1 ↦ ℝ) (Sum.inl 0)).comp
            (ContinuousLinearMap.fst ℝ (StateIdx 1 1 → ℝ) ℝ)) +
        (-p.2) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx 1 1 ↦ ℝ) (Sum.inr 0)).comp
            (ContinuousLinearMap.fst ℝ (StateIdx 1 1 → ℝ) ℝ)) +
        (-(2 * p.1 (Sum.inl 0) + p.1 (Sum.inr 0))) •
          (ContinuousLinearMap.snd ℝ (StateIdx 1 1 → ℝ) ℝ)) p := by
  let pξ : ((StateIdx 1 1 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx 1 1 ↦ ℝ) (Sum.inl 0)).comp
      (ContinuousLinearMap.fst ℝ (StateIdx 1 1 → ℝ) ℝ)
  let pθ : ((StateIdx 1 1 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx 1 1 ↦ ℝ) (Sum.inr 0)).comp
      (ContinuousLinearMap.fst ℝ (StateIdx 1 1 → ℝ) ℝ)
  let pα : ((StateIdx 1 1 → ℝ) × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (StateIdx 1 1 → ℝ) ℝ
  have h1 : HasFDerivAt (fun q : (StateIdx 1 1 → ℝ) × ℝ ↦
      pξ q - pα q * (2 * pξ q + pθ q))
      (pξ - (pα p • ((2 : ℝ) • pξ + pθ) + (2 * pξ p + pθ p) • pα)) p :=
    pξ.hasFDerivAt.sub (pα.hasFDerivAt.mul ((pξ.hasFDerivAt.const_mul 2).add pθ.hasFDerivAt))
  refine h1.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Function.comp_apply, smul_eq_mul, pξ, pθ, pα]
  ring

/-- Exact gradient of the first component of `fullPgdStep (pgdStep quadObj Set.univ)`:
$\nabla f_1(\xi, \theta, \alpha) = (1 - 2\alpha, -\alpha, -(2\xi + \theta))$. -/
theorem gradFullPgdCoord_quadObj_inl (ζ : StateIdx 1 1 → ℝ) (α : ℝ) :
    gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ)) (Sum.inl 0) ζ α =
      Sum.elim (Sum.elim (fun _ : Fin 1 ↦ 1 - 2 * α) (fun _ : Fin 1 ↦ -α))
        (fun _ : Unit ↦ -(2 * ζ (Sum.inl 0) + ζ (Sum.inr 0))) := by
  have heq : (fun p : (StateIdx 1 1 → ℝ) × ℝ ↦
      fullPgdStep (pgdStep quadObj Set.univ) p.1 p.2 (Sum.inl 0)) = quadFullPgdCoord0 := by
    ext p; rw [fullPgdStep_quadObj_apply]; rfl
  have hfd := (quadFullPgdCoord0_hasFDerivAt (ζ, α)).fderiv
  ext idx
  rcases idx with (i | j) | u
  · fin_cases i
    rw [gradFullPgdCoord_inl, heq, hfd]
    simp
  · fin_cases j
    rw [gradFullPgdCoord_inl, heq, hfd]
    simp
  · cases u
    rw [gradFullPgdCoord_inr, heq, hfd]
    simp

/-- Exact gradient of the second component of `fullPgdStep (pgdStep quadObj Set.univ)`:
$\nabla f_2(\xi, \theta, \alpha) = (0, 1, 0)$. -/
theorem gradFullPgdCoord_quadObj_inr (ζ : StateIdx 1 1 → ℝ) (α : ℝ) :
    gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ)) (Sum.inr 0) ζ α =
      Sum.elim (Sum.elim (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)) (fun _ : Unit ↦ 0) := by
  let pθ : ((StateIdx 1 1 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx 1 1 ↦ ℝ) (Sum.inr 0)).comp
      (ContinuousLinearMap.fst ℝ (StateIdx 1 1 → ℝ) ℝ)
  have heq : (fun p : (StateIdx 1 1 → ℝ) × ℝ ↦
      fullPgdStep (pgdStep quadObj Set.univ) p.1 p.2 (Sum.inr 0)) = pθ := by
    ext p; rw [fullPgdStep_quadObj_apply]; rfl
  ext idx
  rcases idx with (i | j) | u
  · fin_cases i; rw [gradFullPgdCoord_inl, heq, pθ.hasFDerivAt.fderiv]; simp [pθ]
  · fin_cases j; rw [gradFullPgdCoord_inl, heq, pθ.hasFDerivAt.fderiv]; simp [pθ]
  · cases u; rw [gradFullPgdCoord_inr, heq, pθ.hasFDerivAt.fderiv]; simp [pθ]

/-- **Repaired Section 6.1 curvature bounds**: $\mu_1 = 6$ and $\mu_2 = 0$ are globally
valid $(\ell_\infty \to \ell_1)$ gradient Lipschitz constants for
`fullPgdStep (pgdStep quadObj Set.univ)`. -/
theorem quadObj_hessianBound_valid (ζ ζ' : StateIdx 1 1 → ℝ) (α α' : ℝ) :
    vecL1Norm (gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ)) (Sum.inl 0) ζ α -
      gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ)) (Sum.inl 0) ζ' α') ≤
      6 * vecLInfNorm (Sum.elim (ζ - ζ') (fun _ : Unit ↦ α - α')) ∧
    vecL1Norm (gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ)) (Sum.inr 0) ζ α -
      gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ)) (Sum.inr 0) ζ' α') ≤
      0 * vecLInfNorm (Sum.elim (ζ - ζ') (fun _ : Unit ↦ α - α')) := by
  let Δ := Sum.elim (ζ - ζ') (fun _ : Unit ↦ α - α')
  have hξ : |ζ (Sum.inl 0) - ζ' (Sum.inl 0)| ≤ vecLInfNorm Δ :=
    abs_apply_le_vecLInfNorm Δ (Sum.inl (Sum.inl 0))
  have hθ : |ζ (Sum.inr 0) - ζ' (Sum.inr 0)| ≤ vecLInfNorm Δ :=
    abs_apply_le_vecLInfNorm Δ (Sum.inl (Sum.inr 0))
  have hα : |α - α'| ≤ vecLInfNorm Δ :=
    abs_apply_le_vecLInfNorm Δ (Sum.inr ())
  refine ⟨?_, ?_⟩
  · rw [gradFullPgdCoord_quadObj_inl, gradFullPgdCoord_quadObj_inl, vecL1Norm_def,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
      Fintype.sum_unique]
    simp only [Pi.sub_apply, Sum.elim_inl, Sum.elim_inr]
    have ht1 : |(1 - 2 * α) - (1 - 2 * α')| ≤ 2 * vecLInfNorm Δ := by
      rw [show (1 - 2 * α) - (1 - 2 * α') = -2 * (α - α') by ring, abs_mul]
      norm_num; linarith
    have ht2 : |-α - -α'| ≤ vecLInfNorm Δ := by
      rw [show -α - -α' = -(α - α') by ring, abs_neg]; exact hα
    have ht3 : |-(2 * ζ (Sum.inl 0) + ζ (Sum.inr 0)) -
        -(2 * ζ' (Sum.inl 0) + ζ' (Sum.inr 0))| ≤ 3 * vecLInfNorm Δ := by
      have hrew : -(2 * ζ (Sum.inl 0) + ζ (Sum.inr 0)) -
          -(2 * ζ' (Sum.inl 0) + ζ' (Sum.inr 0)) =
          (-2) * (ζ (Sum.inl 0) - ζ' (Sum.inl 0)) + -(ζ (Sum.inr 0) - ζ' (Sum.inr 0)) := by
        ring
      rw [hrew]
      calc |(-2) * (ζ (Sum.inl 0) - ζ' (Sum.inl 0)) + -(ζ (Sum.inr 0) - ζ' (Sum.inr 0))|
          ≤ |(-2) * (ζ (Sum.inl 0) - ζ' (Sum.inl 0))| +
              |-(ζ (Sum.inr 0) - ζ' (Sum.inr 0))| := abs_add_le _ _
        _ = 2 * |ζ (Sum.inl 0) - ζ' (Sum.inl 0)| + |ζ (Sum.inr 0) - ζ' (Sum.inr 0)| := by
            rw [abs_mul, abs_neg (ζ (Sum.inr 0) - ζ' (Sum.inr 0))]; norm_num
        _ ≤ 2 * vecLInfNorm Δ + vecLInfNorm Δ := by linarith
        _ = 3 * vecLInfNorm Δ := by ring
    linarith
  · rw [gradFullPgdCoord_quadObj_inr, gradFullPgdCoord_quadObj_inr, sub_self,
      show vecL1Norm (0 : StateIdx 1 1 ⊕ Unit → ℝ) = 0 by simp [vecL1Norm_def], zero_mul]

/-- **Compiled-source erratum counterexample (Section 6.1, Prop. 4 with $\mu_1 = 2$)**:
evaluating `gradFullPgdCoord` at $(\xi, \theta, \alpha) = (1, 0, 0.4)$ and
$(\xi', \theta', \alpha') = (1, 0, 0.6)$ gives
$\|\nabla f_1 - \nabla f_1'\|_1 = 0.6 > 0.4 = 2 \|(\Delta\zeta, \Delta\alpha)\|_\infty$. -/
theorem erratum_quad_mu1_prop4_counterexample :
    let ζ : StateIdx 1 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    let ζ' : StateIdx 1 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    vecLInfNorm (Sum.elim (ζ - ζ') (fun _ : Unit ↦ (0.4 : ℝ) - 0.6)) = 0.2 ∧
    vecL1Norm (gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ)) (Sum.inl 0) ζ 0.4 -
      gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ)) (Sum.inl 0) ζ' 0.6) = 0.6 ∧
    2 * vecLInfNorm (Sum.elim (ζ - ζ') (fun _ : Unit ↦ (0.4 : ℝ) - 0.6)) <
      vecL1Norm (gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ)) (Sum.inl 0) ζ 0.4 -
        gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ)) (Sum.inl 0) ζ' 0.6) := by
  intro ζ ζ'
  have hΔ : vecLInfNorm (Sum.elim (ζ - ζ') (fun _ : Unit ↦ (0.4 : ℝ) - 0.6)) = 0.2 := by
    rw [vecLInfNorm_sum_elim, show ζ - ζ' = 0 from sub_self ζ,
      show vecLInfNorm (0 : StateIdx 1 1 → ℝ) = 0 from norm_zero,
      max_eq_right (vecLInfNorm_nonneg _)]
    refine le_antisymm ?_ ?_
    · rw [vecLInfNorm_le_iff (by norm_num)]; intro _; norm_num
    · have h := abs_apply_le_vecLInfNorm (fun _ : Unit ↦ (0.4 : ℝ) - 0.6) ()
      linarith
  have hg : vecL1Norm
      (gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ)) (Sum.inl 0) ζ 0.4 -
        gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ)) (Sum.inl 0) ζ' 0.6) = 0.6 := by
    rw [gradFullPgdCoord_quadObj_inl, gradFullPgdCoord_quadObj_inl, vecL1Norm_def,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one,
      Fintype.sum_unique]
    simp only [Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, ζ, ζ']
    norm_num
  refine ⟨hΔ, hg, ?_⟩
  linarith

/-- **Compiled-source erratum counterexample (Section 6.1, Prop. 5 with $\mu_1 = 2$)**:
at $(\xi, \theta, \alpha) = (0.8, -0.1, 0.6)$ and $(\xi', \theta', \alpha') = (1, 0.1, 0.4)$,
$|r_{k,1}| = 0.12 > 0.08 = 2 \|(\Delta\zeta, \Delta\alpha)\|_\infty^2$. -/
theorem erratum_quad_mu1_prop5_counterexample :
    let ζ : StateIdx 1 1 → ℝ := Sum.elim (fun _ ↦ 0.8) (fun _ ↦ -0.1)
    let ζ' : StateIdx 1 1 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0.1)
    vecLInfNorm (Sum.elim (ζ - ζ') (fun _ : Unit ↦ (0.6 : ℝ) - 0.4)) = 0.2 ∧
    |linearizationError (fullPgdStep (pgdStep quadObj Set.univ)) ζ 0.6 ζ' 0.4 (Sum.inl 0)| = 0.12 ∧
    2 * (vecLInfNorm (Sum.elim (ζ - ζ') (fun _ : Unit ↦ (0.6 : ℝ) - 0.4))) ^ 2 <
      |linearizationError (fullPgdStep (pgdStep quadObj Set.univ)) ζ 0.6 ζ' 0.4 (Sum.inl 0)| := by
  intro ζ ζ'
  have hΔ : vecLInfNorm (Sum.elim (ζ - ζ') (fun _ : Unit ↦ (0.6 : ℝ) - 0.4)) = 0.2 := by
    refine le_antisymm ?_ ?_
    · rw [vecLInfNorm_le_iff (by norm_num)]
      rintro ((i | j) | u)
      · fin_cases i; norm_num [ζ, ζ']
      · fin_cases j; norm_num [ζ, ζ']
      · norm_num
    · have h := abs_apply_le_vecLInfNorm
        (Sum.elim (ζ - ζ') (fun _ : Unit ↦ (0.6 : ℝ) - 0.4)) (Sum.inl (Sum.inl 0))
      have hval : |(Sum.elim (ζ - ζ') (fun _ : Unit ↦ (0.6 : ℝ) - 0.4))
          (Sum.inl (Sum.inl 0))| = 0.2 := by
        simp only [Sum.elim_inl, Pi.sub_apply, ζ, ζ']
        norm_num
      linarith
  have hlin :
      |linearizationError (fullPgdStep (pgdStep quadObj Set.univ)) ζ 0.6 ζ' 0.4 (Sum.inl 0)| =
        0.12 := by
    rw [linearizationError_def]
    simp only [Pi.sub_apply, fullPgdStep_quadObj_apply, Sum.elim_inl]
    have hjacS : (jacobianState (fullPgdStep (pgdStep quadObj Set.univ)) ζ' 0.4 *ᵥ (ζ - ζ'))
        (Sum.inl 0) = (1 - 2 * (0.4 : ℝ)) * (ζ (Sum.inl 0) - ζ' (Sum.inl 0)) +
          (-(0.4 : ℝ)) * (ζ (Sum.inr 0) - ζ' (Sum.inr 0)) := by
      have hdot := dotProduct_gradFullPgdCoord_eq_fderiv
        (((contDiff_fullPgdStep_of_isAffine (objAssumptions_quadObj Set.univ) Set.univ_nonempty
          (isAffineConstraint_univ 1)).differentiable one_ne_zero) (ζ', 0.4))
        (Sum.inl 0) (ζ - ζ') 0
      have hf := fderiv_prod_eq_jacobianState_add_jacobianControl
        (((contDiff_fullPgdStep_of_isAffine (objAssumptions_quadObj Set.univ) Set.univ_nonempty
          (isAffineConstraint_univ 1)).differentiable one_ne_zero) (ζ', 0.4)) (ζ - ζ') 0
      have h0 : (jacobianControl (fullPgdStep (pgdStep quadObj Set.univ)) ζ' 0.4 *ᵥ
          (fun _ : Unit ↦ (0 : ℝ))) (Sum.inl 0) = 0 := by
        simp [mulVec, dotProduct]
      have hval : (jacobianState (fullPgdStep (pgdStep quadObj Set.univ)) ζ' 0.4 *ᵥ (ζ - ζ'))
          (Sum.inl 0) = gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ))
            (Sum.inl 0) ζ' 0.4 ⬝ᵥ Sum.elim (ζ - ζ') (fun _ : Unit ↦ (0 : ℝ)) := by
        rw [hdot, hf, Pi.add_apply, h0, add_zero]
      rw [hval, gradFullPgdCoord_quadObj_inl, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one, Fintype.sum_unique]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, add_zero, Pi.sub_apply]
    have hjacC : (jacobianControl (fullPgdStep (pgdStep quadObj Set.univ)) ζ' 0.4 *ᵥ
        (fun _ : Unit ↦ (0.6 : ℝ) - 0.4)) (Sum.inl 0) =
        (-(2 * ζ' (Sum.inl 0) + ζ' (Sum.inr 0))) * ((0.6 : ℝ) - 0.4) := by
      have hdot := dotProduct_gradFullPgdCoord_eq_fderiv
        (((contDiff_fullPgdStep_of_isAffine (objAssumptions_quadObj Set.univ) Set.univ_nonempty
          (isAffineConstraint_univ 1)).differentiable one_ne_zero) (ζ', 0.4))
        (Sum.inl 0) 0 (0.6 - 0.4)
      have hf := fderiv_prod_eq_jacobianState_add_jacobianControl
        (((contDiff_fullPgdStep_of_isAffine (objAssumptions_quadObj Set.univ) Set.univ_nonempty
          (isAffineConstraint_univ 1)).differentiable one_ne_zero) (ζ', 0.4)) 0 (0.6 - 0.4)
      have h0 : (jacobianState (fullPgdStep (pgdStep quadObj Set.univ)) ζ' 0.4 *ᵥ
          (0 : StateIdx 1 1 → ℝ)) (Sum.inl 0) = 0 := by
        simp [mulVec, dotProduct]
      have hval : (jacobianControl (fullPgdStep (pgdStep quadObj Set.univ)) ζ' 0.4 *ᵥ
          (fun _ : Unit ↦ (0.6 : ℝ) - 0.4)) (Sum.inl 0) =
          gradFullPgdCoord (fullPgdStep (pgdStep quadObj Set.univ))
            (Sum.inl 0) ζ' 0.4 ⬝ᵥ Sum.elim (0 : StateIdx 1 1 → ℝ) (fun _ : Unit ↦ 0.6 - 0.4) := by
        rw [hdot, hf, Pi.add_apply, h0, zero_add]
      rw [hval, gradFullPgdCoord_quadObj_inl, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one, Fintype.sum_unique]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero, zero_add]
    rw [hjacS, hjacC]
    norm_num [ζ, ζ']
  refine ⟨hΔ, hlin, ?_⟩
  rw [hΔ, hlin]
  norm_num

end ScalarQuadratic

/-! ### Section 6.3: Constrained Scalar Quadratic Optimization -/

section ConstrainedScalarQuadratic

/-- Constrained scalar quadratic objective
$J_{\mathrm{sqc}}(\xi, \theta) := c_1 \xi_0^2 + c_2 \theta_0 \xi_0$
`\eqref{eq:scalar_quadratic_constrained_cost}`. -/
def sqcObj (c₁ c₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 1)) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  c₁ * (ξ 0) ^ 2 + c₂ * θ 0 * ξ 0

/-- Definitional formula for `sqcObj`. -/
theorem sqcObj_def (c₁ c₂ : ℝ) (ξ θ : EuclideanSpace ℝ (Fin 1)) :
    sqcObj c₁ c₂ ξ θ = c₁ * (ξ 0) ^ 2 + c₂ * θ 0 * ξ 0 :=
  rfl

/-- Half-line constraint set $\mathcal{S}_C := \{\xi \in \mathbb{R}^1 : \xi_0 \ge c_3\}$. -/
def sqcConstraint (c₃ : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {ξ | c₃ ≤ ξ 0}

/-- Definitional formula for `sqcConstraint`. -/
theorem sqcConstraint_def (c₃ : ℝ) :
    sqcConstraint c₃ = {ξ : EuclideanSpace ℝ (Fin 1) | c₃ ≤ ξ 0} :=
  rfl

/-- The half-line `sqcConstraint c₃` is never an affine subspace. -/
theorem not_isAffineConstraint_sqcConstraint (c₃ : ℝ) :
    ¬ IsAffineConstraint (sqcConstraint c₃) := by
  rintro ⟨S, hS⟩
  let p₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![c₃]
  let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![c₃ + 1]
  have hp₀ : p₀ ∈ S := by rw [SetLike.mem_coe.symm, hS]; simp [sqcConstraint, p₀]
  have hp₁ : p₁ ∈ S := by rw [SetLike.mem_coe.symm, hS]; simp [sqcConstraint, p₁]
  have hdir : p₁ - p₀ ∈ S.direction := S.vsub_mem_direction hp₁ hp₀
  have hneg : (-1 : ℝ) • (p₁ - p₀) ∈ S.direction := S.direction.smul_mem (-1 : ℝ) hdir
  have hm1 : (-1 : ℝ) • (p₁ - p₀) +ᵥ p₀ ∈ S := S.vadd_mem_of_mem_direction hneg hp₀
  rw [SetLike.mem_coe.symm, hS] at hm1
  simp only [sqcConstraint, Set.mem_ofPred_eq, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, p₀, p₁, Matrix.cons_val_fin_one] at hm1
  linarith

/-- `sqcConstraint c₃` is nonempty, convex, and closed. -/
theorem constraintAssumptions_sqcConstraint (c₃ : ℝ) :
    ConstraintAssumptions (sqcConstraint c₃) := by
  refine ⟨⟨WithLp.toLp 2 ![c₃], by simp [sqcConstraint]⟩, fun x hx y hy a b ha hb hab ↦ ?_,
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous⟩
  simp only [sqcConstraint, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  have h1 : a * c₃ ≤ a * x 0 := mul_le_mul_of_nonneg_left hx ha
  have h2 : b * c₃ ≤ b * y 0 := mul_le_mul_of_nonneg_left hy hb
  have h3 : a * c₃ + b * c₃ = c₃ := by linear_combination c₃ * hab
  linarith

private lemma sqcObj_hasGradientAt (c₁ c₂ : ℝ) (ξ θ : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z ↦ sqcObj c₁ c₂ z θ)
      ((2 * c₁ * ξ 0 + c₂ * θ 0) • EuclideanSpace.single 0 (1 : ℝ)) ξ := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL_qe]
  have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) ξ := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
  refine (((hp.pow 2).const_mul c₁).add (hp.const_mul (c₂ * θ 0))).congr_fderiv ?_
  ext1 v
  simp [PiLp.inner_apply, smul_eq_mul]
  ring

/-- Gradient of `sqcObj`:
$\nabla_\xi J_{\mathrm{sqc}}(\xi, \theta) = 2 c_1 \xi_0 + c_2 \theta_0$. -/
theorem gradXi_sqcObj (c₁ c₂ : ℝ) (ξ θ : EuclideanSpace ℝ (Fin 1)) :
    gradXi (sqcObj c₁ c₂) ξ θ =
      (2 * c₁ * ξ 0 + c₂ * θ 0) • EuclideanSpace.single 0 (1 : ℝ) := by
  rw [gradXi_def]; exact (sqcObj_hasGradientAt c₁ c₂ ξ θ).gradient

/-- For $c_1 > 0$, `sqcObj c₁ c₂` satisfies `ObjAssumptions` with $m = L = 2 c_1$. -/
theorem objAssumptions_sqcObj {c₁ : ℝ} (hc₁ : 0 < c₁) (c₂ : ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin 1))) :
    ObjAssumptions (sqcObj c₁ c₂) Θ (2 * c₁) (2 * c₁) := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  have hC2 : ContDiff ℝ 2 (Function.uncurry (sqcObj c₁ c₂)) := by
    have hξ : ContDiff ℝ 2 (fun p : E₁ × E₁ ↦ p.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_fst
    have hθ : ContDiff ℝ 2 (fun p : E₁ × E₁ ↦ p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_snd
    exact (contDiff_const.mul (hξ.pow 2)).add ((contDiff_const.mul hθ).mul hξ)
  have hLip2 : ∃ L₂ : ℝ≥0,
      LipschitzWith L₂ (fderiv ℝ (fderiv ℝ (Function.uncurry (sqcObj c₁ c₂)))) := by
    let p1 : (E₁ × E₁) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp (ContinuousLinearMap.fst ℝ E₁ E₁)
    let p2 : (E₁ × E₁) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp (ContinuousLinearMap.snd ℝ E₁ E₁)
    let B : (E₁ × E₁) →L[ℝ] ((E₁ × E₁) →L[ℝ] ℝ) :=
      (2 * c₁) • p1.smulRight p1 + c₂ • (p2.smulRight p1 + p1.smulRight p2)
    have hfd : fderiv ℝ (Function.uncurry (sqcObj c₁ c₂)) = fun p ↦ B p := by
      ext1 p
      have h1 : HasFDerivAt (Function.uncurry (sqcObj c₁ c₂)) (B p) p := by
        refine (((p1.hasFDerivAt.pow 2).const_mul c₁).add
          ((p2.hasFDerivAt.const_mul c₂).mul p1.hasFDerivAt)).congr_fderiv ?_
        apply ContinuousLinearMap.ext; intro q; simp [B, p1, p2]; ring
      exact h1.fderiv
    have hfd2 : fderiv ℝ (fderiv ℝ (Function.uncurry (sqcObj c₁ c₂))) = fun _ ↦ B := by
      ext1 p; rw [hfd]; exact B.hasFDerivAt.fderiv
    rw [hfd2]; exact ⟨0, LipschitzWith.const _⟩
  refine ObjAssumptions.of_strongConvexOn_hasLipschitzGrad
    (by positivity) le_rfl hC2 hLip2 ?_ ?_
  · intro θ _; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [sqcObj, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    have hnorm : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; rfl
    rw [hnorm]; obtain rfl : a = 1 - b := eq_sub_of_add_eq hab; ring_nf; rfl
  · intro θ _; refine ⟨by positivity, fun x ↦ ?_, fun x y ↦ ?_⟩
    · simpa [gradXi_sqcObj c₁ c₂ x θ, ← toDual_eq_innerSL_qe] using
        (sqcObj_hasGradientAt c₁ c₂ x θ).hasFDerivAt
    · dsimp only
      rw [gradXi_sqcObj c₁ c₂ x θ, gradXi_sqcObj c₁ c₂ y θ, ← sub_smul, norm_smul,
        Real.norm_eq_abs, show ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 by simp, mul_one,
        euclid1_norm_eq_abs (x - y)]
      have hsub : (x - y) 0 = x 0 - y 0 := rfl
      rw [hsub, show (2 * c₁ * x 0 + c₂ * θ 0) - (2 * c₁ * y 0 + c₂ * θ 0) =
        (2 * c₁) * (x 0 - y 0) by ring, abs_mul, abs_of_pos (by positivity)]

/-- Exact Euclidean projection onto the half-line `sqcConstraint c₃`:
$\mathrm{proj}_{\mathcal{S}_C}(\xi)_0 = \max(c_3, \xi_0)$. -/
theorem metricProj_sqcConstraint_apply (c₃ : ℝ) (ξ : EuclideanSpace ℝ (Fin 1)) :
    (Optimization.metricProj (sqcConstraint c₃) ξ) 0 = max c₃ (ξ 0) := by
  have hC := constraintAssumptions_sqcConstraint c₃
  let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![max c₃ (ξ 0)]
  have hp_mem : p ∈ sqcConstraint c₃ := by
    change c₃ ≤ max c₃ (ξ 0)
    exact le_max_left _ _
  have hvar : ∀ y ∈ sqcConstraint c₃, ⟪ξ - p, y - p⟫_ℝ ≤ 0 := fun y hy ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_one, PiLp.sub_apply, star_trivial, p,
      Matrix.cons_val_fin_one]
    rcases le_total c₃ (ξ 0) with hle | hge
    · rw [max_eq_right hle]; ring_nf; rfl
    · rw [max_eq_left hge]
      have hy0 : c₃ ≤ y 0 := hy
      nlinarith
  have heq : Optimization.metricProj (sqcConstraint c₃) ξ = p :=
    ((Optimization.eq_metricProj_iff hC.nonempty hC.isClosed hC.convex).2 ⟨hp_mem, hvar⟩).symm
  rw [heq]
  rfl

/-- Exact constrained PGD update for `sqcObj` over `sqcConstraint c₃`:
$f_{\mathrm{PGD,sqc}}(\xi, \theta, \alpha)_0 =
\max(c_3, \xi_0 - \alpha(2 c_1 \xi_0 + c_2 \theta_0))$. -/
theorem pgdStep_sqcObj_apply (c₁ c₂ c₃ : ℝ) (ξ θ : EuclideanSpace ℝ (Fin 1)) (α : ℝ) :
    (pgdStep (sqcObj c₁ c₂) (sqcConstraint c₃) ξ θ α) 0 =
      max c₃ (ξ 0 - α * (2 * c₁ * ξ 0 + c₂ * θ 0)) := by
  rw [pgdStep_def, metricProj_sqcConstraint_apply, gradXi_sqcObj]
  simp [EuclideanSpace.single]

/-- Unprojected scalar gradient-descent map
$g_{\mathrm{sqc}}(\xi, \theta, \alpha) := \xi - \alpha(2 c_1 \xi + c_2 \theta)$. -/
def sqcGdDyn (c₁ c₂ ξ θ α : ℝ) : ℝ :=
  ξ - α * (2 * c₁ * ξ + c₂ * θ)

/-- Definitional formula for `sqcGdDyn`. -/
theorem sqcGdDyn_def (c₁ c₂ ξ θ α : ℝ) :
    sqcGdDyn c₁ c₂ ξ θ α = ξ - α * (2 * c₁ * ξ + c₂ * θ) :=
  rfl

/-- Projected PGD update for `sqcObj` over `sqcConstraint c₃` expressed via `sqcGdDyn`. -/
theorem pgdStep_sqcObj_eq_max_sqcGdDyn (c₁ c₂ c₃ : ℝ)
    (ξ θ : EuclideanSpace ℝ (Fin 1)) (α : ℝ) :
    (pgdStep (sqcObj c₁ c₂) (sqcConstraint c₃) ξ θ α) 0 =
      max c₃ (sqcGdDyn c₁ c₂ (ξ 0) (θ 0) α) := by
  rw [pgdStep_sqcObj_apply, sqcGdDyn_def]

/-- Box Lipschitz bound formula from Section 6.3:
$\ell_{\mathrm{sqc}} := |1 - 2 c_1 \alpha| + |c_2 \alpha| + |2 c_1 \xi + c_2 \theta|$. -/
def sqcLipschitzBound (c₁ c₂ ξ θ α : ℝ) : ℝ :=
  |1 - 2 * c₁ * α| + |c₂ * α| + |2 * c₁ * ξ + c₂ * θ|

/-- Definitional formula for `sqcLipschitzBound`. -/
theorem sqcLipschitzBound_def (c₁ c₂ ξ θ α : ℝ) :
    sqcLipschitzBound c₁ c₂ ξ θ α =
      |1 - 2 * c₁ * α| + |c₂ * α| + |2 * c₁ * ξ + c₂ * θ| :=
  rfl

/-- Point-pair Lipschitz inequality for `sqcGdDyn`:
`|sqcGdDyn c₁ c₂ ξ θ α - sqcGdDyn c₁ c₂ ξ' θ' α'| ≤
sqcLipschitzBound c₁ c₂ ξ' θ' α * max (max |ξ - ξ'| |θ - θ'|) |α - α'|`. -/
theorem abs_sqcGdDyn_sub_le (c₁ c₂ ξ ξ' θ θ' α α' : ℝ) :
    |sqcGdDyn c₁ c₂ ξ θ α - sqcGdDyn c₁ c₂ ξ' θ' α'| ≤
      sqcLipschitzBound c₁ c₂ ξ' θ' α *
        max (max |ξ - ξ'| |θ - θ'|) |α - α'| := by
  rw [sqcGdDyn_def, sqcGdDyn_def, sqcLipschitzBound_def]
  have hsplit : (ξ - α * (2 * c₁ * ξ + c₂ * θ)) -
      (ξ' - α' * (2 * c₁ * ξ' + c₂ * θ')) =
      (1 - 2 * c₁ * α) * (ξ - ξ') +
      (-c₂ * α) * (θ - θ') +
      (-(2 * c₁ * ξ' + c₂ * θ')) * (α - α') := by ring
  let r : ℝ := max (max |ξ - ξ'| |θ - θ'|) |α - α'|
  have hr₁ : |ξ - ξ'| ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hr₂ : |θ - θ'| ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have hr₃ : |α - α'| ≤ r := le_max_right _ _
  rw [hsplit]
  calc |(1 - 2 * c₁ * α) * (ξ - ξ') + (-c₂ * α) * (θ - θ') +
        (-(2 * c₁ * ξ' + c₂ * θ')) * (α - α')|
      ≤ |(1 - 2 * c₁ * α) * (ξ - ξ') + (-c₂ * α) * (θ - θ')| +
          |(-(2 * c₁ * ξ' + c₂ * θ')) * (α - α')| := abs_add_le _ _
    _ ≤ |(1 - 2 * c₁ * α) * (ξ - ξ')| + |(-c₂ * α) * (θ - θ')| +
          |(-(2 * c₁ * ξ' + c₂ * θ')) * (α - α')| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ = |1 - 2 * c₁ * α| * |ξ - ξ'| + |c₂ * α| * |θ - θ'| +
          |2 * c₁ * ξ' + c₂ * θ'| * |α - α'| := by
        rw [abs_mul (1 - 2 * c₁ * α), abs_mul (-(2 * c₁ * ξ' + c₂ * θ')),
          abs_neg (2 * c₁ * ξ' + c₂ * θ'), neg_mul, neg_mul, abs_neg, abs_mul (c₂ * α)]
    _ ≤ |1 - 2 * c₁ * α| * r + |c₂ * α| * r + |2 * c₁ * ξ' + c₂ * θ'| * r :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hr₁ (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hr₂ (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left hr₃ (abs_nonneg _))
    _ = (|1 - 2 * c₁ * α| + |c₂ * α| + |2 * c₁ * ξ' + c₂ * θ'|) * r := by ring

/-- Non-expansiveness of scalar half-line projection combined with `abs_sqcGdDyn_sub_le`:
`pgdStep (sqcObj c₁ c₂) (sqcConstraint c₃)` inherits the Lipschitz bound
`sqcLipschitzBound c₁ c₂ (ξ' 0) (θ' 0) α`. -/
theorem abs_pgdStep_sqcObj_sub_le (c₁ c₂ c₃ : ℝ)
    (ξ ξ' θ θ' : EuclideanSpace ℝ (Fin 1)) (α α' : ℝ) :
    |(pgdStep (sqcObj c₁ c₂) (sqcConstraint c₃) ξ θ α) 0 -
      (pgdStep (sqcObj c₁ c₂) (sqcConstraint c₃) ξ' θ' α') 0| ≤
      sqcLipschitzBound c₁ c₂ (ξ' 0) (θ' 0) α *
        max (max |ξ 0 - ξ' 0| |θ 0 - θ' 0|) |α - α'| := by
  rw [pgdStep_sqcObj_eq_max_sqcGdDyn, pgdStep_sqcObj_eq_max_sqcGdDyn]
  have hmax : |max c₃ (sqcGdDyn c₁ c₂ (ξ 0) (θ 0) α) -
      max c₃ (sqcGdDyn c₁ c₂ (ξ' 0) (θ' 0) α')| ≤
      |sqcGdDyn c₁ c₂ (ξ 0) (θ 0) α - sqcGdDyn c₁ c₂ (ξ' 0) (θ' 0) α'| := by
    rcases le_total c₃ (sqcGdDyn c₁ c₂ (ξ 0) (θ 0) α) with h1 | h1 <;>
    rcases le_total c₃ (sqcGdDyn c₁ c₂ (ξ' 0) (θ' 0) α') with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (sub_nonneg.2 h1)]
      exact (by linarith : sqcGdDyn c₁ c₂ (ξ 0) (θ 0) α - c₃ ≤
        sqcGdDyn c₁ c₂ (ξ 0) (θ 0) α - sqcGdDyn c₁ c₂ (ξ' 0) (θ' 0) α').trans (le_abs_self _)
    · rw [max_eq_left h1, max_eq_right h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2)]
      rw [abs_sub_comm]
      exact (by linarith : sqcGdDyn c₁ c₂ (ξ' 0) (θ' 0) α' - c₃ ≤
        sqcGdDyn c₁ c₂ (ξ' 0) (θ' 0) α' - sqcGdDyn c₁ c₂ (ξ 0) (θ 0) α).trans (le_abs_self _)
    · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]
      exact abs_nonneg _
  exact hmax.trans (abs_sqcGdDyn_sub_le c₁ c₂ (ξ 0) (ξ' 0) (θ 0) (θ' 0) α α')

/-- Uniform coordinate-box upper bound on `sqcLipschitzBound` over
$|ξ| \le B_ξ$, $|θ| \le B_θ$, and $α \in [α_{\mathrm{lo}}, α_{\mathrm{hi}}]$. -/
def sqcBoxLipschitzBound (c₁ c₂ B_ξ B_θ α_lo α_hi : ℝ) : ℝ :=
  max |1 - 2 * c₁ * α_lo| |1 - 2 * c₁ * α_hi| +
    max |c₂ * α_lo| |c₂ * α_hi| +
    (2 * |c₁| * B_ξ + |c₂| * B_θ)

/-- Definitional formula for `sqcBoxLipschitzBound`. -/
theorem sqcBoxLipschitzBound_def (c₁ c₂ B_ξ B_θ α_lo α_hi : ℝ) :
    sqcBoxLipschitzBound c₁ c₂ B_ξ B_θ α_lo α_hi =
      max |1 - 2 * c₁ * α_lo| |1 - 2 * c₁ * α_hi| +
        max |c₂ * α_lo| |c₂ * α_hi| +
        (2 * |c₁| * B_ξ + |c₂| * B_θ) :=
  rfl

private lemma abs_affine_le_max_endpoints (a b α_lo α_hi α : ℝ)
    (hα : α ∈ Set.Icc α_lo α_hi) :
    |a * α + b| ≤ max |a * α_lo + b| |a * α_hi + b| := by
  rcases le_total 0 a with ha | ha
  · have h1 : a * α_lo + b ≤ a * α + b := by nlinarith [hα.1]
    have h2 : a * α + b ≤ a * α_hi + b := by nlinarith [hα.2]
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans (by linarith [neg_abs_le (a * α_lo + b)]),
      h2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  · have h1 : a * α_hi + b ≤ a * α + b := by nlinarith [hα.2]
    have h2 : a * α + b ≤ a * α_lo + b := by nlinarith [hα.1]
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_right _ _)).trans (by linarith [neg_abs_le (a * α_hi + b)]),
      h2.trans ((le_abs_self _).trans (le_max_left _ _))⟩

/-- Uniform box domination of `sqcLipschitzBound` by `sqcBoxLipschitzBound`. -/
theorem sqcLipschitzBound_le_sqcBoxLipschitzBound
    {c₁ c₂ ξ θ α B_ξ B_θ α_lo α_hi : ℝ}
    (hξ : |ξ| ≤ B_ξ) (hθ : |θ| ≤ B_θ) (hα : α ∈ Set.Icc α_lo α_hi) :
    sqcLipschitzBound c₁ c₂ ξ θ α ≤ sqcBoxLipschitzBound c₁ c₂ B_ξ B_θ α_lo α_hi := by
  rw [sqcLipschitzBound_def, sqcBoxLipschitzBound_def]
  have ht1 : |1 - 2 * c₁ * α| ≤ max |1 - 2 * c₁ * α_lo| |1 - 2 * c₁ * α_hi| := by
    have h := abs_affine_le_max_endpoints (-2 * c₁) 1 α_lo α_hi α hα
    simpa [sub_eq_add_neg, mul_assoc, add_comm] using h
  have ht2 : |c₂ * α| ≤ max |c₂ * α_lo| |c₂ * α_hi| := by
    simpa using abs_affine_le_max_endpoints c₂ 0 α_lo α_hi α hα
  have ht3 : |2 * c₁ * ξ + c₂ * θ| ≤ 2 * |c₁| * B_ξ + |c₂| * B_θ := by
    calc |2 * c₁ * ξ + c₂ * θ|
        ≤ |2 * c₁ * ξ| + |c₂ * θ| := abs_add_le _ _
      _ = 2 * |c₁| * |ξ| + |c₂| * |θ| := by
          rw [abs_mul (2 * c₁) ξ, abs_mul 2 c₁,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul c₂ θ]
      _ ≤ 2 * |c₁| * B_ξ + |c₂| * B_θ :=
          add_le_add (mul_le_mul_of_nonneg_left hξ (by positivity))
            (mul_le_mul_of_nonneg_left hθ (abs_nonneg _))
  exact add_le_add (add_le_add ht1 ht2) ht3

/-- Nonnegativity of `sqcBoxLipschitzBound` for nonnegative state/parameter box radii. -/
theorem sqcBoxLipschitzBound_nonneg {c₁ c₂ B_ξ B_θ α_lo α_hi : ℝ}
    (hB_ξ : 0 ≤ B_ξ) (hB_θ : 0 ≤ B_θ) :
    0 ≤ sqcBoxLipschitzBound c₁ c₂ B_ξ B_θ α_lo α_hi := by
  rw [sqcBoxLipschitzBound_def]
  have h1 : 0 ≤ max |1 - 2 * c₁ * α_lo| |1 - 2 * c₁ * α_hi| :=
    le_max_of_le_left (abs_nonneg _)
  have h2 : 0 ≤ max |c₂ * α_lo| |c₂ * α_hi| := le_max_of_le_left (abs_nonneg _)
  have h3 : 0 ≤ 2 * |c₁| * B_ξ + |c₂| * B_θ := by positivity
  linarith

private lemma continuous_pgdStepOnEuc_sqc (c₁ c₂ c₃ : ℝ) :
    Continuous (pgdStepOnEuc (sqcObj c₁ c₂) (sqcConstraint c₃)) := by
  have heq : pgdStepOnEuc (sqcObj c₁ c₂) (sqcConstraint c₃) =
      fun x ↦ WithLp.toLp 2 ![max c₃ (x.ofLp (Sum.inl (Sum.inl 0)) -
        x.ofLp (Sum.inr ()) * (2 * c₁ * x.ofLp (Sum.inl (Sum.inl 0)) +
          c₂ * x.ofLp (Sum.inl (Sum.inr 0))))] := by
    ext x i
    fin_cases i
    rw [pgdStepOnEuc_def]
    change (pgdStep (sqcObj c₁ c₂) (sqcConstraint c₃) _ _ _).ofLp 0 = _
    rw [pgdStep_sqcObj_apply]
    rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  exact continuous_const.max (by fun_prop)

private lemma gradFullPgdCoord_smoothed_inl_sqc_eq (c₁ c₂ c₃ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (ζ : StateIdx 1 1 → ℝ) (α : ℝ) :
    gradFullPgdCoord (fullPgdStep (smoothedPgdFun (sqcObj c₁ c₂) (sqcConstraint c₃) δ))
        (Sum.inl 0) ζ α =
      (gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ
          (pgdStepOnEuc (sqcObj c₁ c₂) (sqcConstraint c₃)) w).ofLp 0)
        (stateControlEucCLE 1 1 (ζ, α))).ofLp := by
  let J := sqcObj c₁ c₂
  let C := sqcConstraint c₃
  let g : EuclideanSpace ℝ (StateIdx 1 1 ⊕ Unit) → ℝ :=
    fun w ↦ (NonsmoothOptimization.vecBallSmooth δ (pgdStepOnEuc J C) w).ofLp 0
  have hg_c1 : ContDiff ℝ 1 g := by
    change ContDiff ℝ 1
      ((EuclideanSpace.proj (0 : Fin 1)) ∘
        NonsmoothOptimization.vecBallSmooth δ (pgdStepOnEuc J C))
    exact (EuclideanSpace.proj (0 : Fin 1)).contDiff.comp
      (NonsmoothOptimization.contDiff_vecBallSmooth (continuous_pgdStepOnEuc_sqc c₁ c₂ c₃) hδ)
  have hg_diff : Differentiable ℝ g := hg_c1.differentiable one_ne_zero
  have hcomp_eq : (fun p : (StateIdx 1 1 → ℝ) × ℝ ↦
        fullPgdStep (smoothedPgdFun J C δ) p.1 p.2 (Sum.inl 0)) =
      fun p ↦ g (stateControlEucCLE 1 1 p) := by
    ext p
    rw [fullPgdStep_smoothedPgdFun_apply]
    simp [g]
  have hf_eq : fderiv ℝ (fun p : (StateIdx 1 1 → ℝ) × ℝ ↦
        fullPgdStep (smoothedPgdFun J C δ) p.1 p.2 (Sum.inl 0)) (ζ, α) =
      (fderiv ℝ g (stateControlEucCLE 1 1 (ζ, α))).comp
        (stateControlEucCLE 1 1).toContinuousLinearMap := by
    rw [hcomp_eq]
    exact ((hg_diff _).hasFDerivAt.comp (ζ, α)
      (stateControlEucCLE 1 1).toContinuousLinearMap.hasFDerivAt).fderiv
  have hgrad_inner : ∀ v, fderiv ℝ g (stateControlEucCLE 1 1 (ζ, α)) v =
      ⟪gradient g (stateControlEucCLE 1 1 (ζ, α)), v⟫_ℝ := fun v ↦ by
    rw [(hg_diff _).hasGradientAt.hasFDerivAt.fderiv]
    simp
  ext idx
  rcases idx with j | u
  · rw [gradFullPgdCoord_inl, hf_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      stateControlEucCLE_single_inl, hgrad_inner, EuclideanSpace.inner_single_right, one_mul]
    rfl
  · cases u
    rw [gradFullPgdCoord_inr, hf_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      stateControlEucCLE_single_inr, hgrad_inner, EuclideanSpace.inner_single_right, one_mul]
    rfl

private lemma gradFullPgdCoord_smoothed_inr_sqc_eq (c₁ c₂ c₃ δ : ℝ) (ζ : StateIdx 1 1 → ℝ)
    (α : ℝ) :
    gradFullPgdCoord (fullPgdStep (smoothedPgdFun (sqcObj c₁ c₂) (sqcConstraint c₃) δ))
        (Sum.inr 0) ζ α =
      Sum.elim (fun l ↦ if l = Sum.inr 0 then 1 else 0) (fun _ ↦ 0) := by
  let pJ : ((StateIdx 1 1 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : StateIdx 1 1 ↦ ℝ) (Sum.inr 0)).comp
      (ContinuousLinearMap.fst ℝ (StateIdx 1 1 → ℝ) ℝ)
  have heq : (fun p : (StateIdx 1 1 → ℝ) × ℝ ↦
        fullPgdStep (smoothedPgdFun (sqcObj c₁ c₂) (sqcConstraint c₃) δ)
          p.1 p.2 (Sum.inr 0)) = pJ := by
    ext p; simp [pJ, fullPgdStep_inr]
  have hfd : fderiv ℝ (fun p : (StateIdx 1 1 → ℝ) × ℝ ↦
        fullPgdStep (smoothedPgdFun (sqcObj c₁ c₂) (sqcConstraint c₃) δ)
          p.1 p.2 (Sum.inr 0)) (ζ, α) = pJ := by
    rw [heq]; exact pJ.hasFDerivAt.fderiv
  ext (l | u)
  · rw [gradFullPgdCoord_inl, hfd]
    simp [pJ, Pi.single_apply, eq_comm]
  · rw [gradFullPgdCoord_inr, hfd]
    simp [pJ]

/-- **Concrete Proposition 6 box smoothing and gradient-Lipschitz bounds for Section 6.3**:
given coordinate box bounds $|x_\xi| \le B_\xi$, $|x_\theta| \le B_\theta$, and
$x_\alpha \in [\alpha_{\mathrm{lo}}, \alpha_{\mathrm{hi}}]$ on the $C_\delta$-thickening of
`trajStateControlDomain`, `ℓ = sqcBoxLipschitzBound c₁ c₂ B_ξ B_θ α_lo α_hi` and
`μ̃ = (3^{3/2} / δ · ℓ, 0)` satisfy Proposition 6(1) and 6(3) for `0 < δ < C_δ`. -/
theorem sqc_smoothed_bounds_of_box
    {c₁ c₂ c₃ : ℝ} {S₀ Θ : Set (EuclideanSpace ℝ (Fin 1))}
    {cAlpha CAlpha B_ξ B_θ α_lo α_hi C_δ δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < C_δ) (hB_ξ : 0 ≤ B_ξ) (hB_θ : 0 ≤ B_θ)
    (hbox : ∀ x ∈ thickenedBallSet
        (stateControlEucCLE 1 1 ''
          trajStateControlDomain (sqcObj c₁ c₂) (sqcConstraint c₃) S₀ Θ cAlpha CAlpha) C_δ,
      |x.ofLp (Sum.inl (Sum.inl 0))| ≤ B_ξ ∧
      |x.ofLp (Sum.inl (Sum.inr 0))| ≤ B_θ ∧
      x.ofLp (Sum.inr ()) ∈ Set.Icc α_lo α_hi) :
    let J := sqcObj c₁ c₂
    let C := sqcConstraint c₃
    let ℓ := sqcBoxLipschitzBound c₁ c₂ B_ξ B_θ α_lo α_hi
    let μTilde : StateIdx 1 1 → ℝ := fun idx ↦ match idx with
      | Sum.inl _ => (3 : ℝ) ^ ((3 : ℝ) / 2) / δ * ℓ
      | Sum.inr _ => 0
    (∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      vecLInfNorm (fullPgdStep (smoothedPgdFun J C δ) p.1 p.2 -
        fullPgdStep (pgdStep J C) p.1 p.2) ≤ ℓ * δ) ∧
    (∀ p ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
      ∀ q ∈ trajStateControlDomain J C S₀ Θ cAlpha CAlpha,
        ∀ i : StateIdx 1 1,
          vecL1Norm (gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) i p.1 p.2 -
            gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C δ)) i q.1 q.2) ≤
            μTilde i * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2))) := by
  intro J C ℓ μTilde
  let S_h : Set (EuclideanSpace ℝ (StateIdx 1 1 ⊕ Unit)) :=
    stateControlEucCLE 1 1 '' trajStateControlDomain J C S₀ Θ cAlpha CAlpha
  have hℓ_nn : 0 ≤ ℓ := sqcBoxLipschitzBound_nonneg hB_ξ hB_θ
  have hlip : ∀ x ∈ thickenedBallSet S_h C_δ, ∀ y ∈ thickenedBallSet S_h C_δ,
      vecLInfNorm (pgdStepOnEuc J C x - pgdStepOnEuc J C y).ofLp ≤
        ℓ * vecLInfNorm (x - y).ofLp := by
    intro x hx y hy
    have hbx := hbox x hx
    have hby := hbox y hy
    let px := (stateControlEucCLE 1 1).symm x
    let py := (stateControlEucCLE 1 1).symm y
    let ξx := (pairOfStateVec px.1).1
    let θx := (pairOfStateVec px.1).2
    let ξy := (pairOfStateVec py.1).1
    let θy := (pairOfStateVec py.1).2
    have hpt := abs_pgdStep_sqcObj_sub_le c₁ c₂ c₃ ξx ξy θx θy px.2 py.2
    have hbox_le : sqcLipschitzBound c₁ c₂ (ξy 0) (θy 0) px.2 ≤ ℓ :=
      sqcLipschitzBound_le_sqcBoxLipschitzBound hby.1 hby.2.1 hbx.2.2
    have hr_le : max (max |ξx 0 - ξy 0| |θx 0 - θy 0|) |px.2 - py.2| ≤
        vecLInfNorm (x - y).ofLp := by
      refine max_le (max_le ?_ ?_) ?_
      · simpa [ξx, ξy, px, py] using abs_apply_le_vecLInfNorm (x - y).ofLp (Sum.inl (Sum.inl 0))
      · simpa [θx, θy, px, py] using abs_apply_le_vecLInfNorm (x - y).ofLp (Sum.inl (Sum.inr 0))
      · simpa [px, py] using abs_apply_le_vecLInfNorm (x - y).ofLp (Sum.inr ())
    rw [vecLInfNorm_le_iff (mul_nonneg hℓ_nn (vecLInfNorm_nonneg _))]
    intro i
    fin_cases i
    change |(pgdStepOnEuc J C x).ofLp 0 - (pgdStepOnEuc J C y).ofLp 0| ≤
      ℓ * vecLInfNorm (x - y).ofLp
    rw [pgdStepOnEuc_def, pgdStepOnEuc_def]
    refine hpt.trans ?_
    exact mul_le_mul hbox_le hr_le (by positivity) hℓ_nn
  refine ⟨fun p hp ↦ ?_, fun p hp q hq idx ↦ ?_⟩
  · have hp_mem : stateControlEucCLE 1 1 p ∈ S_h := ⟨p, hp, rfl⟩
    have hprop := prop6_vecLInfNorm_vecBallSmooth_sub_le hδ_pos hδ_lt.le hℓ_nn hlip hp_mem
    have hdiff_eq :
        fullPgdStep (smoothedPgdFun J C δ) p.1 p.2 - fullPgdStep (pgdStep J C) p.1 p.2 =
          Sum.elim
            (NonsmoothOptimization.vecBallSmooth δ (pgdStepOnEuc J C)
                (stateControlEucCLE 1 1 p) -
              pgdStepOnEuc J C (stateControlEucCLE 1 1 p)).ofLp
            (0 : Fin 1 → ℝ) := by
      ext (i | j)
      · rw [Pi.sub_apply, fullPgdStep_smoothedPgdFun_apply, stateVecOfPair_inl, fullPgdStep_inl,
          Sum.elim_inl, PiLp.sub_apply, pgdStepOnEuc_def,
          ContinuousLinearEquiv.symm_apply_apply]
      · rw [Pi.sub_apply, fullPgdStep_smoothedPgdFun_apply, stateVecOfPair_inr, fullPgdStep_inr,
          pairOfStateVec_snd_apply, sub_self, Sum.elim_inr]
        rfl
    rw [hdiff_eq, vecLInfNorm_sum_elim, show vecLInfNorm (0 : Fin 1 → ℝ) = 0 from norm_zero,
      max_eq_left (vecLInfNorm_nonneg _)]
    exact hprop
  · rcases idx with i | j
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      have hp_mem : stateControlEucCLE 1 1 p ∈ S_h := ⟨p, hp, rfl⟩
      have hq_mem : stateControlEucCLE 1 1 q ∈ S_h := ⟨q, hq, rfl⟩
      have hprop := prop6_vecL1Norm_gradient_sub_le hδ_pos hδ_lt hℓ_nn hlip hp_mem hq_mem 0
      have hcard3 : (Fintype.card (StateIdx 1 1 ⊕ Unit) : ℝ) = 3 := by norm_num
      rw [hcard3] at hprop
      rw [gradFullPgdCoord_smoothed_inl_sqc_eq c₁ c₂ c₃ hδ_pos p.1 p.2,
        gradFullPgdCoord_smoothed_inl_sqc_eq c₁ c₂ c₃ hδ_pos q.1 q.2]
      have hsub_ofLp :
          (gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ
              (pgdStepOnEuc J C) w).ofLp 0) (stateControlEucCLE 1 1 p)).ofLp -
            (gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ
              (pgdStepOnEuc J C) w).ofLp 0) (stateControlEucCLE 1 1 q)).ofLp =
          (gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ
              (pgdStepOnEuc J C) w).ofLp 0) (stateControlEucCLE 1 1 p) -
            gradient (fun w ↦ (NonsmoothOptimization.vecBallSmooth δ
              (pgdStepOnEuc J C) w).ofLp 0) (stateControlEucCLE 1 1 q)).ofLp := rfl
      rw [hsub_ofLp, ← vecLInfNorm_stateControlEucCLE_sub p q]
      exact hprop
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [gradFullPgdCoord_smoothed_inr_sqc_eq c₁ c₂ c₃ δ p.1 p.2,
        gradFullPgdCoord_smoothed_inr_sqc_eq c₁ c₂ c₃ δ q.1 q.2, sub_self,
        show vecL1Norm (0 : StateIdx 1 1 ⊕ Unit → ℝ) = 0 by simp [vecL1Norm_def]]
      dsimp only [μTilde]
      rw [zero_mul]

/-- Concrete Section 6.3 parameter set $\Theta_{\mathrm{sqc}} := [-0.1, 0.1]$. -/
def sqcConcreteTheta : Set (EuclideanSpace ℝ (Fin 1)) := quadTheta

/-- Concrete Section 6.3 contraction rate for $c_1 = 0.0521$ ($m = L = 2 c_1 = 0.1042$),
$c_\alpha = 9.54$, $C_\alpha = 9.56$: since $2 c_1 C_\alpha - 1 = 0.996152 - 1 < 0$,
$\gamma = 1 - 2 c_1 c_\alpha = 1 - 0.1042 \cdot 9.54 = 0.005932 < 1$. -/
theorem pgdContractRate_sqcConcrete :
    pgdContractRate (2 * 0.0521) (2 * 0.0521) 9.54 9.56 = 1 - 2 * 0.0521 * 9.54 ∧
    pgdContractRate (2 * 0.0521) (2 * 0.0521) 9.54 9.56 < 1 := by
  rw [pgdContractRate_def]
  norm_num

/-- **Concrete Section 6.3 smoothed reachability instantiation**:
for $c_1 = 0.0521$, $c_2 = 0.0054$, arbitrary threshold $c_3 \le 0.5$, $\Theta = [-0.1, 0.1]$,
$\xi_0 = 0.5$, $c_\alpha = 9.54$, $C_\alpha = 9.56$, and smoothing radius $\delta = 0.1$, verifies
non-affineness of `sqcConstraint c₃`, Assumptions 1–4, contraction rate $\gamma < 1$ from
`pgdContractRate_sqcConcrete`, explicit Proposition 6 smoothing/curvature bounds `ℓ` and `μTilde`
from `sqc_smoothed_bounds_of_box`, and a horizon $N = 1$ nominal rollout `(ζHat, αHat, Φ, τ)`
witnessing `SmoothedTubeSynthesisFeasible` and `smoothed_minimizerSet_overApproximation`. -/
theorem sqc_concrete_smoothed_reachability (c₃ : ℝ) (hc₃ : c₃ ≤ 0.5) :
    let J := sqcObj 0.0521 0.0054
    let C := sqcConstraint c₃
    let Θ := sqcConcreteTheta
    let ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![0.5]
    let S₀ : Set (EuclideanSpace ℝ (Fin 1)) := {ξ₀}
    let ℓ := sqcBoxLipschitzBound 0.0521 0.0054 3 1 9.34 9.76
    let μTilde : StateIdx 1 1 → ℝ := fun idx ↦ match idx with
      | Sum.inl _ => (3 : ℝ) ^ ((3 : ℝ) / 2) / 0.1 * ℓ
      | Sum.inr _ => 0
    ¬ IsAffineConstraint C ∧
    ObjAssumptions J Θ (2 * 0.0521) (2 * 0.0521) ∧
    ConstraintAssumptions C ∧
    ParamAssumptions Θ ∧
    InitialAssumptions C S₀ ∧
    pgdContractRate (2 * 0.0521) (2 * 0.0521) 9.54 9.56 < 1 ∧
    0 < ℓ ∧ (∀ i, 0 ≤ μTilde i) ∧ 0 < μTilde (Sum.inl 0) ∧
    (∀ p ∈ trajStateControlDomain J C S₀ Θ 9.54 9.56,
      vecLInfNorm (fullPgdStep (smoothedPgdFun J C 0.1) p.1 p.2 -
        fullPgdStep (pgdStep J C) p.1 p.2) ≤ ℓ * 0.1) ∧
    (∀ p ∈ trajStateControlDomain J C S₀ Θ 9.54 9.56,
      ∀ q ∈ trajStateControlDomain J C S₀ Θ 9.54 9.56,
        ∀ i : StateIdx 1 1,
          vecL1Norm (gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C 0.1)) i p.1 p.2 -
            gradFullPgdCoord (fullPgdStep (smoothedPgdFun J C 0.1)) i q.1 q.2) ≤
            μTilde i * vecLInfNorm (Sum.elim (p.1 - q.1) (fun _ : Unit ↦ p.2 - q.2))) ∧
    ∃ (ζHat : Fin 2 → StateIdx 1 1 → ℝ) (αHat : Fin 2 → ℝ)
      (Φ : SystemResponse 2 (StateIdx 1 1) Unit (Fin 1) ℝ) (τ : Fin 2 → ℝ),
      SmoothedTubeSynthesisFeasible J C Θ ξ₀ 9.54 9.56 0.1 ℓ μTilde ζHat αHat Φ τ ∧
      minimizerSet J C Θ ⊆
        {ξ | ‖ξ - (pairOfStateVec (ζHat (Fin.last 1))).1‖ ≤
          Real.sqrt 1 * τ (Fin.last 1) +
            convergenceRadius J C Θ (2 * 0.0521) (2 * 0.0521) 9.54 9.56 1 ξ₀} := by
  intro J C Θ ξ₀ S₀ ℓ μTilde
  have hObj := objAssumptions_sqcObj (by norm_num : (0 : ℝ) < 0.0521) 0.0054 Θ
  have hC := constraintAssumptions_sqcConstraint c₃
  have hΘ := paramAssumptions_quadTheta
  have hξ₀_C : ξ₀ ∈ C := by simpa [C, sqcConstraint, ξ₀] using hc₃
  have hS₀ : InitialAssumptions C S₀ :=
    ⟨⟨ξ₀, rfl⟩, fun ξ hξ ↦ by rw [mem_singleton_iff] at hξ; rw [hξ]; exact hξ₀_C,
      Bornology.isBounded_singleton⟩
  have hrate := pgdContractRate_sqcConcrete
  have hconv := convergence_of_pgd hObj hC ξ₀
    (by norm_num : (0 : ℝ) < 9.54) (by norm_num : (9.54 : ℝ) ≤ 9.56) (by norm_num)
  have hstar_bd : ∀ θ ∈ Θ, |(xiStar J C θ) 0| ≤ 1 := fun θ hθ ↦ by
    have hmin := isMinOn_xiStar hObj hC hθ hξ₀_C
    change J (xiStar J C θ) θ ≤ J ξ₀ θ at hmin
    have hJ0 : J ξ₀ θ ≤ 0.013295 := by
      dsimp only [J, sqcObj, ξ₀]
      simp only [Matrix.cons_val_fin_one]
      have hθ1 : (-0.1 : ℝ) ≤ θ 0 := hθ.1
      have hθ2 : θ 0 ≤ 0.1 := hθ.2
      nlinarith
    have hJstar : J (xiStar J C θ) θ =
        0.0521 * ((xiStar J C θ) 0) ^ 2 + 0.0054 * θ 0 * (xiStar J C θ) 0 := rfl
    have hθ1 : (-0.1 : ℝ) ≤ θ 0 := hθ.1
    have hθ2 : θ 0 ≤ 0.1 := hθ.2
    rw [abs_le]
    constructor
    · by_contra! hlt
      have hsq : 0 ≤ ((xiStar J C θ) 0 + 1) ^ 2 := sq_nonneg _
      nlinarith
    · by_contra! hlt
      have hsq : 0 ≤ ((xiStar J C θ) 0 - 1) ^ 2 := sq_nonneg _
      nlinarith
  have hhull_bd : ∀ ξ ∈ trajConvexHull J C S₀ Θ 9.54 9.56, |ξ 0| ≤ 2.5 := by
    have hsub : trajConvexHull J C S₀ Θ 9.54 9.56 ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2.5 := by
      rw [trajConvexHull_def]
      refine convexHull_min ?_ (convex_closedBall 0 2.5)
      rintro y hy
      simp only [mem_iUnion, exists_prop] at hy
      rcases hy with ⟨k, ξ', hξ', α, hα, θ, hθ, rfl⟩
      rw [mem_singleton_iff] at hξ'
      subst hξ'
      have hiter := hconv.2 k α hα θ hθ
      have hpow_le : (pgdContractRate (2 * 0.0521) (2 * 0.0521) 9.54 9.56) ^ k ≤ 1 :=
        pow_le_one₀ (pgdContractRate_nonneg (by positivity) le_rfl (by norm_num) (by norm_num))
          hrate.2.le
      have hξ₀_norm : ‖ξ₀‖ = 0.5 := by
        rw [euclid1_norm_eq_abs]; norm_num [ξ₀]
      have hstar_norm : ‖xiStar J C θ‖ ≤ 1 := by
        rw [euclid1_norm_eq_abs]; exact hstar_bd θ hθ
      have hinit_diff : ‖ξ₀ - xiStar J C θ‖ ≤ 1.5 :=
        (norm_sub_le ξ₀ (xiStar J C θ)).trans (by linarith)
      have hpow_nn : 0 ≤ (pgdContractRate (2 * 0.0521) (2 * 0.0521) 9.54 9.56) ^ k :=
        pow_nonneg (pgdContractRate_nonneg (by positivity) le_rfl (by norm_num) (by norm_num)) k
      have hy_dist : ‖pgdIterate J C ξ₀ θ k α - xiStar J C θ‖ ≤ 1.5 :=
        (hiter.trans (mul_le_mul_of_nonneg_left hinit_diff hpow_nn)).trans
          ((mul_le_mul_of_nonneg_right hpow_le (by norm_num)).trans_eq (one_mul 1.5))
      have hy_norm : ‖pgdIterate J C ξ₀ θ k α‖ ≤ 2.5 :=
        calc ‖pgdIterate J C ξ₀ θ k α‖
            = ‖(pgdIterate J C ξ₀ θ k α - xiStar J C θ) + xiStar J C θ‖ := by
              congr 1; abel
          _ ≤ ‖pgdIterate J C ξ₀ θ k α - xiStar J C θ‖ + ‖xiStar J C θ‖ := norm_add_le _ _
          _ ≤ 1.5 + 1 := add_le_add hy_dist hstar_norm
          _ = 2.5 := by norm_num
      simpa [mem_closedBall, dist_zero_right] using hy_norm
    intro ξ hξ
    have hnorm : ‖ξ‖ ≤ 2.5 := by simpa [mem_closedBall, dist_zero_right] using hsub hξ
    rwa [← euclid1_norm_eq_abs]
  have hbox : ∀ x ∈ thickenedBallSet
      (stateControlEucCLE 1 1 '' trajStateControlDomain J C S₀ Θ 9.54 9.56) 0.2,
      |x.ofLp (Sum.inl (Sum.inl 0))| ≤ 3 ∧
      |x.ofLp (Sum.inl (Sum.inr 0))| ≤ 1 ∧
      x.ofLp (Sum.inr ()) ∈ Set.Icc (9.34 : ℝ) 9.76 := by
    rintro x ⟨z, ⟨p, hp, rfl⟩, hz⟩
    have hdiff : vecLInfNorm (x - stateControlEucCLE 1 1 p).ofLp ≤ 0.2 :=
      (vecLInfNorm_le_euclidNorm _).trans (by simpa [mem_closedBall, dist_eq_norm] using hz)
    have hξp : |(pairOfStateVec p.1).1 0| ≤ 2.5 := hhull_bd _ hp.1
    have hθp1 : (-0.1 : ℝ) ≤ (pairOfStateVec p.1).2 0 := hp.2.1.1
    have hθp2 : (pairOfStateVec p.1).2 0 ≤ 0.1 := hp.2.1.2
    have hαp1 : (9.54 : ℝ) ≤ p.2 := hp.2.2.1
    have hαp2 : p.2 ≤ 9.56 := hp.2.2.2
    have h1 := (abs_apply_le_vecLInfNorm (x - stateControlEucCLE 1 1 p).ofLp
      (Sum.inl (Sum.inl 0))).trans hdiff
    have h2 := (abs_apply_le_vecLInfNorm (x - stateControlEucCLE 1 1 p).ofLp
      (Sum.inl (Sum.inr 0))).trans hdiff
    have h3 := (abs_apply_le_vecLInfNorm (x - stateControlEucCLE 1 1 p).ofLp
      (Sum.inr ())).trans hdiff
    change |x.ofLp (Sum.inl (Sum.inl 0)) - (pairOfStateVec p.1).1 0| ≤ 0.2 at h1
    change |x.ofLp (Sum.inl (Sum.inr 0)) - (pairOfStateVec p.1).2 0| ≤ 0.2 at h2
    change |x.ofLp (Sum.inr ()) - p.2| ≤ 0.2 at h3
    rcases abs_le.1 h1 with ⟨h1l, h1r⟩
    rcases abs_le.1 h2 with ⟨h2l, h2r⟩
    rcases abs_le.1 h3 with ⟨h3l, h3r⟩
    rcases abs_le.1 hξp with ⟨hξl, hξr⟩
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩
  obtain ⟨hℓ_bd, hμ_lip⟩ := sqc_smoothed_bounds_of_box (by norm_num : (0 : ℝ) < 0.1)
    (by norm_num : (0.1 : ℝ) < 0.2) (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 1) hbox
  have hℓ_pos : 0 < ℓ := by dsimp only [ℓ, sqcBoxLipschitzBound]; norm_num
  have hμ_nn : ∀ i, 0 ≤ μTilde i := fun i ↦ by
    rcases i with i | j <;> dsimp only [μTilde]
    · positivity
    · exact le_rfl
  have hμ0_pos : 0 < μTilde (Sum.inl 0) := by dsimp only [μTilde]; positivity
  let θHat : EuclideanSpace ℝ (Fin 1) := 0
  let αHat : Fin 2 → ℝ := fun _ ↦ 9.55
  let ζHat₀ : StateIdx 1 1 → ℝ := stateVecOfPair ξ₀ θHat
  let ζHat : Fin 2 → StateIdx 1 1 → ℝ :=
    Fin.cases ζHat₀ (fun _ ↦ fullPgdStep (pgdStep J C) ζHat₀ 9.55)
  have hζHat_roll : IsNominalRollout (pgdStep J C) 1 ζHat αHat := fun k ↦ by fin_cases k; rfl
  let Z := downshiftZ 2 (StateIdx 1 1) ℝ
  let A := stackedJacobianState (fullPgdStep (smoothedPgdFun J C 0.1)) ζHat αHat
  let B := stackedJacobianControl (fullPgdStep (smoothedPgdFun J C 0.1)) ζHat αHat
  let Cmat := stackedOutputMatrix 1 1 1
  let K : Matrix (Fin 2 × Unit) (Fin 2 × Fin 1) ℝ := 0
  let Φ := sysRespFromGain Z A B Cmat K
  have hslp := slp_forward (isStrictBlockLowerTriangular_downshiftZ 2 (StateIdx 1 1) ℝ)
    (isBlockLowerTriangular_stackedA fun k ↦
      jacobianState (fullPgdStep (smoothedPgdFun J C 0.1)) (ζHat k.castSucc) (αHat k.castSucc))
    (isBlockLowerTriangular_stackedB fun k ↦ jacobianControl
      (fullPgdStep (smoothedPgdFun J C 0.1)) (ζHat k.castSucc) (αHat k.castSucc))
    (isBlockLowerTriangular_stackedC 1 (outputMatrix 1 1))
    (isBlockLowerTriangular_zero : K.IsBlockLowerTriangular)
  let τ0 : ℝ := matLInfOpNorm (stateControlBlockAt Φ 0 0) * 0.2
  let τ1 : ℝ := matLInfOpNorm (stateControlBlockAt Φ 1 0) * 0.2 +
    matLInfOpNorm (stateControlBlockAt Φ 1 1 *
      Matrix.diagonal (fun l ↦ 2 * ℓ * 0.1 + τ0 ^ 2 * μTilde l))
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
      9.54 9.56 (Metric.diam Θ) 0.1 ℓ μTilde τ := by
    intro k p
    rw [show Θ = quadTheta from rfl, diam_quadTheta]
    have hdot : ∀ k' : Fin 2, steplengthSlope 1 1 p ⬝ᵥ Sum.elim (ζHat k')
        (fun _ : Unit ↦ αHat k') + steplengthOffset 9.54 9.56 p ≤ 0 := fun k' ↦ by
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
            (2 * ℓ * 0.1 + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) = 0 := by simp
      rw [h0, hΦ_row 0 0 p, show vecL1Norm (0 : StateIdx 1 1 → ℝ) = 0 by simp [vecL1Norm_def],
        zero_mul, add_zero, add_zero]
      exact hdot 0
    · have h1 : ∑ j : Fin (1 : Fin 2).val, vecL1Norm (fun l ↦
          constraintBlockRow Φ p 1 ⟨j.val + 1, by omega⟩ l *
            (2 * ℓ * 0.1 + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) = 0 := by
        refine (Fin.sum_univ_one (fun j : Fin 1 ↦ vecL1Norm (fun l ↦
          constraintBlockRow Φ p 1 ⟨j.val + 1, by omega⟩ l *
            (2 * ℓ * 0.1 + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)))).trans ?_
        have heq1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
        rw [heq1, hΦ_row 1 1 p]
        simp [vecL1Norm_def]
      rw [h1, hΦ_row 1 0 p, show vecL1Norm (0 : StateIdx 1 1 → ℝ) = 0 by simp [vecL1Norm_def],
        zero_mul, add_zero, add_zero]
      exact hdot 1
  have hRT : SmoothedRecursiveTubeCond Φ (Metric.diam Θ) 0.1 ℓ μTilde τ := by
    intro k
    rw [show Θ = quadTheta from rfl, diam_quadTheta]
    have hk_cases : k = 0 ∨ k = 1 := by
      obtain ⟨v, hv⟩ := k; match v with | 0 => left; rfl | 1 => right; rfl
    rcases hk_cases with rfl | rfl
    · have h0 : ∑ j : Fin (0 : Fin 2).val,
          matLInfOpNorm (stateControlBlockAt Φ 0 ⟨j.val + 1, by omega⟩ *
            Matrix.diagonal (fun l ↦
              2 * ℓ * 0.1 + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) = 0 := by simp
      rw [h0, add_zero]; simp [τ, τ0]
    · have h1 : ∑ j : Fin (1 : Fin 2).val,
          matLInfOpNorm (stateControlBlockAt Φ 1 ⟨j.val + 1, by omega⟩ *
            Matrix.diagonal (fun l ↦
              2 * ℓ * 0.1 + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)) =
          matLInfOpNorm (stateControlBlockAt Φ 1 1 *
            Matrix.diagonal (fun l ↦ 2 * ℓ * 0.1 + τ0 ^ 2 * μTilde l)) := by
        refine (Fin.sum_univ_one (fun j : Fin 1 ↦
          matLInfOpNorm (stateControlBlockAt Φ 1 ⟨j.val + 1, by omega⟩ *
            Matrix.diagonal (fun l ↦
              2 * ℓ * 0.1 + (τ ⟨j.val, by omega⟩) ^ 2 * μTilde l)))).trans ?_
        have heq0 : (⟨(0 : Fin 1).val, by omega⟩ : Fin 2) = 0 := rfl
        have heq1 : (⟨(0 : Fin 1).val + 1, by omega⟩ : Fin 2) = 1 := rfl
        rw [heq0, heq1]; simp [τ]
      rw [h1]; simp [τ, τ1]
  have hfeas : SmoothedTubeSynthesisFeasible J C Θ ξ₀ 9.54 9.56 0.1 ℓ μTilde
      ζHat αHat Φ τ :=
    ⟨⟨θHat, by norm_num [Θ, sqcConcreteTheta, quadTheta, θHat], rfl⟩,
      hζHat_roll, hslp.1, hRC, hRT⟩
  have hover := smoothed_minimizerSet_overApproximation hObj hC hΘ (by norm_num) (by norm_num)
    (by norm_num) hℓ_bd hμ_nn hμ_lip (rfl : ξ₀ ∈ S₀)
    (by norm_num [Θ, sqcConcreteTheta, quadTheta, θHat] : θHat ∈ Θ)
    rfl hζHat_roll hslp.1 hRC hRT
  exact ⟨not_isAffineConstraint_sqcConstraint c₃, hObj, hC, hΘ, hS₀, hrate.2,
    hℓ_pos, hμ_nn, hμ0_pos, hℓ_bd, hμ_lip, ζHat, αHat, Φ, τ, hfeas,
    by simpa only [Nat.cast_one] using hover⟩

end ConstrainedScalarQuadratic

end Papers.arxiv_2604_27355

end
