module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Badia, Kishore Nori, "Adaptive
   anisotropic composite quadratures for residual minimisation in neural PDE approximations",
   arXiv:2605.00308, https://arxiv.org/abs/2605.00308. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Trace
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import Papers.arxiv_2605_00308.AbstractFormulation
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Basic
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Poisson Residual Settings in `H¹(Ω)` and `H²(Ω)`

Formalization of the Section 2 Poisson PDE residual formulations (`analysis.tex:76–103`) of
`arXiv:2605.00308`:

* `weightedProdResidualOp`, `residualLoss_weightedProdResidualOp_pow_two_div`,
  `isWellPosedResidualOp_of_bijective`: weighted $\ell^2$-product residual operators
  $v \mapsto (A v, \sqrt{\gamma}\, B v)$ and Banach bijectivity criterion for
  `IsWellPosedResidualOp`.
* `weakNegLaplacianH1L`, `poissonH1Op`, `residualLoss_poissonH1Op_pow_two_div`,
  `poissonH1Op_bijective`, `exists_isWellPosed_poissonH1Op`, `poissonH1Op_unitBall_nontrivial`,
  `poissonH1LiteralOp`, `poissonH1LiteralOp_not_surjective`,
  `poissonH1LiteralOp_unitBall_not_wellPosed`:
  the $H^1(\Omega)$ Poisson residual operator $T u = (-\Delta u, u|_{\partial\Omega})$ into
  $H^{-1}(\Omega) \times H^{1/2}(\partial\Omega)$ (modeling $H^{-1}(\Omega) = (W^{1,2}_0(\Omega))'$,
  repaired from the printed dual space $H^1(\Omega)'$ in `analysis.tex:85, 90`), proved
  unconditionally well-posed on every bounded open domain $\Omega \subseteq \mathbb{R}^d$ ($d > 0$),
  together with the compiling counterexample proving that the literal $H^1(\Omega)'$-valued
  operator fails surjectivity and `IsWellPosedResidualOp`.
* `H2ZeroTraceSubmodule`, `H32TraceSpace`, `h32ToQuotₗᵢ`, `h32TraceQuotL`, `poissonH2Op`,
  `residualLoss_poissonH2Op_pow_two_div`, `inner_neg_wkpWeakLaplacian_eq_dirichletEnergyForm`,
  `poissonH2Op_injective`, `poissonH2Op_bijective`, `exists_isWellPosed_poissonH2Op`,
  `unitIntervalOpens`, `realToFin1LIE`: the smoother $H^2(\Omega)$ Poisson residual operator into
  $L^2(\Omega) \times H^{3/2}(\partial\Omega)$, weak-strong Green compatibility, unconditional
  injectivity, and well-posedness under Dirichlet $H^2$ elliptic regularity (`analysis.tex:92`).

## Source correspondence

* `analysis.tex`, Section 2 (`lines 76–103`):
  - Poisson $H^1(\Omega)$ residual formulation (`lines 81–91`, equation (90)):
    `weakNegLaplacianH1L`, `poissonH1Op`, `residualLoss_poissonH1Op_pow_two_div`,
    `poissonH1Op_bijective`, `exists_isWellPosed_poissonH1Op`, `poissonH1Op_unitBall_nontrivial`,
    `poissonH1LiteralOp`, `poissonH1LiteralOp_not_surjective`,
    `poissonH1LiteralOp_unitBall_not_wellPosed`.
  - Poisson $H^2(\Omega)$ residual formulation under elliptic regularity (`lines 92–100`,
    equation (98)): `H2ZeroTraceSubmodule`, `H32TraceSpace`, `h32TraceQuotL`, `poissonH2Op`,
    `residualLoss_poissonH2Op_pow_two_div`, `inner_neg_wkpWeakLaplacian_eq_dirichletEnergyForm`,
    `poissonH2Op_injective`, `poissonH2Op_bijective`, `exists_isWellPosed_poissonH2Op`,
    `unitIntervalOpens`.

## Formalization Notes

* `analysis.tex:85, 90` (`arXiv:2605.00308`): writes
  $H^1(\Omega)'$ for the weak Laplacian dual space in the $H^1(\Omega)$ Dirichlet Poisson
  setting; `poissonH1LiteralOp_not_surjective` and `poissonH1LiteralOp_unitBall_not_wellPosed`
  show that $u \mapsto (\langle \nabla u, \nabla \cdot \rangle, u|_{\partial\Omega})$ fails
  surjectivity into $H^1(\Omega)' \times H^{1/2}(\partial\Omega)$ (constant test function `1`),
  and `poissonH1Op` repairs this using $H^{-1}(\Omega) = (W^{1,2}_0(\Omega))'$.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2605_00308
open Bornology Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian NNReal

private abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section WeightedProd
variable {X Y₁ Y₂ : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y₁]
  [NormedSpace ℝ Y₁] [SeminormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] (A : X →L[ℝ] Y₁)
  (B : X →L[ℝ] Y₂)

/-- Product residual operator `v ↦ (A v, √γ • B v)` in `WithLp 2 (Y₁ × Y₂)`. -/
def weightedProdResidualOp (γ : ℝ) : X →L[ℝ] WithLp 2 (Y₁ × Y₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Y₁ Y₂).symm.toContinuousLinearMap.comp
    (A.prod (Real.sqrt γ • B))

/-- Definitional unfolding of `weightedProdResidualOp`. -/
theorem weightedProdResidualOp_def (γ : ℝ) :
    weightedProdResidualOp A B γ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ Y₁ Y₂).symm.toContinuousLinearMap.comp
        (A.prod (Real.sqrt γ • B)) := rfl

/-- Pointwise evaluation of `weightedProdResidualOp`. -/
@[simp, grind =] theorem weightedProdResidualOp_apply (γ : ℝ) (v : X) :
    weightedProdResidualOp A B γ v = WithLp.toLp 2 (A v, Real.sqrt γ • B v) := rfl

/-- Exact `ℓ²`-product power identity matching `analysis.tex` equations (90), (98), (116). -/
theorem residualLoss_weightedProdResidualOp_pow_two_div {γ : ℝ} (hγ : 0 ≤ γ) (f₁ : Y₁) (f₂ : Y₂)
    {p : ℝ} (hp : 0 < p) (v : X) :
    residualLoss (weightedProdResidualOp A B γ) (WithLp.toLp 2 (f₁, Real.sqrt γ • f₂)) p v ^
      (2 / p) = ‖A v - f₁‖ ^ 2 + γ * ‖B v - f₂‖ ^ 2 := by
  rw [residualLoss_pow_two_div _ _ hp, weightedProdResidualOp_apply, WithLp.prod_norm_sq_eq_of_L2]
  have h1 : (WithLp.toLp 2 (A v, Real.sqrt γ • B v) -
      WithLp.toLp 2 (f₁, Real.sqrt γ • f₂)).fst = A v - f₁ := rfl
  have h2 : (WithLp.toLp 2 (A v, Real.sqrt γ • B v) -
      WithLp.toLp 2 (f₁, Real.sqrt γ • f₂)).snd = Real.sqrt γ • (B v - f₂) := by
    change Real.sqrt γ • B v - Real.sqrt γ • f₂ = Real.sqrt γ • (B v - f₂); rw [smul_sub]
  rw [h1, h2, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg γ), mul_pow, Real.sq_sqrt hγ]
end WeightedProd

private lemma residualLoss_pair_sq {X Y₁ Y₂ : Type*} [SeminormedAddCommGroup Y₁]
    [SeminormedAddCommGroup Y₂] (T : X → WithLp 2 (Y₁ × Y₂)) (f₁ : Y₁) (f₂ : Y₂) {p : ℝ}
    (hp : 0 < p) (v : X) (a₁ : Y₁) (a₂ : Y₂) (hT : T v = WithLp.toLp 2 (a₁, a₂)) :
    residualLoss T (WithLp.toLp 2 (f₁, f₂)) p v ^ (2 / p) = ‖a₁ - f₁‖ ^ 2 + ‖a₂ - f₂‖ ^ 2 := by
  rw [residualLoss_pow_two_div _ _ hp, hT, show WithLp.toLp 2 (a₁, a₂) - WithLp.toLp 2 (f₁, f₂) =
    WithLp.toLp 2 (a₁ - f₁, a₂ - f₂) from rfl, WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Squared `L²(μ)` norm identity for `u - v` given `u =ᵐ[μ] f`. -/
theorem lp_sub_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℝ 2 μ) {f : α → ℝ} (hu : (u : α → ℝ) =ᵐ[μ] f) :
    ‖u - v‖ ^ 2 = ∫ x, (f x - v x) ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u v, hu] with x hs hx
  rw [hs, Pi.sub_apply, hx, Real.norm_eq_abs, sq_abs]

private lemma pair_sq_normed {Y₁ Y₂ : Type*} [NormedAddCommGroup Y₁] [NormedAddCommGroup Y₂]
    (a : Y₁) (b : Y₂) : ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Bijective continuous linear maps between Banach spaces satisfy `IsWellPosedResidualOp`. -/
theorem isWellPosedResidualOp_of_bijective {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : X →L[ℝ] Y)
    (hbij : Function.Bijective T) : ∃ C_T α : ℝ, IsWellPosedResidualOp T C_T α := by
  let E := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2)
  have hinv : 0 < max ‖(E.symm : Y →L[ℝ] X)‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max ‖T‖ 1, (max ‖(E.symm : Y →L[ℝ] X)‖ 1)⁻¹, lt_of_lt_of_le zero_lt_one (le_max_right _
    _), fun u ↦ (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg
    u)), inv_pos.mpr hinv, fun u ↦ (inv_mul_le_iff₀ hinv).mpr (((congrArg norm (E.symm_apply_apply
    u)).symm.trans_le ((E.symm : Y →L[ℝ] X).le_opNorm (T u))).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (norm_nonneg (T u)))), fun g₁ g₂ hg ↦ ContinuousLinearMap.ext fun y ↦ (hbij.2
    y).elim fun u hu ↦ ((congrArg g₁ hu).symm.trans (congrArg (fun ℓ ↦ ℓ u) hg)).trans (congrArg g₂
    hu)⟩

section PoissonH1
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
private noncomputable local instance instNormedAddCommGroupW1pLocal {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : NormedAddCommGroup (W1p volume Ω 2) := inferInstance
private noncomputable local instance instInnerProductSpaceW1pLocal {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} : InnerProductSpace ℝ (W1p volume Ω 2) :=
  inferInstance
section
variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- Weak negative Laplacian pairing `W^{1,2}(Ω) →L[ℝ] (W^{1,2}_0(Ω))'` (`analysis.tex:85, 90`
writes $H^1(\Omega)'$ for $H^{-1}(\Omega)$). -/
def weakNegLaplacianH1L : W1p volume Ω 2 →L[ℝ] StrongDual ℝ (W1p0 volume Ω 2) :=
  (ContinuousLinearMap.precomp ℝ (w1p0Submodule volume Ω 2).toSubmodule.subtypeL).comp
    (dirichletEnergyForm Ω)

/-- Definitional unfolding of `weakNegLaplacianH1L`. -/
theorem weakNegLaplacianH1L_def :
    weakNegLaplacianH1L Ω = (ContinuousLinearMap.precomp ℝ
      (w1p0Submodule volume Ω 2).toSubmodule.subtypeL).comp (dirichletEnergyForm Ω) := rfl

/-- Pointwise pairing evaluation of `weakNegLaplacianH1L`. -/
@[simp, grind =] theorem weakNegLaplacianH1L_apply (u : W1p volume Ω 2) (φ : W1p0 volume Ω 2) :
    weakNegLaplacianH1L Ω u φ = ⟪W1p.gradient u, W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ := by
  change dirichletEnergyForm Ω u (φ : W1p volume Ω 2) = _; rw [dirichletEnergyForm_apply]

/-- Residual operator `T u = (-Δ u, u|_{∂Ω})` for the Poisson problem in `H¹(Ω)`. -/
def poissonH1Op : W1p volume Ω 2 →L[ℝ]
    WithLp 2 (StrongDual ℝ (W1p0 volume Ω 2) × BoundaryTraceSpace Ω) :=
  { toFun := fun u ↦ WithLp.toLp 2 (weakNegLaplacianH1L Ω u, boundaryTraceQuotL Ω u)
    map_add' := fun u v ↦ (WithLp.ext_iff _).mpr (Prod.ext (map_add _ u v) (map_add _ u v))
    map_smul' := fun r u ↦ (WithLp.ext_iff _).mpr (Prod.ext (map_smul _ r u) (map_smul _ r u))
    cont := (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.continuous.comp
      ((weakNegLaplacianH1L Ω).continuous.prodMk (boundaryTraceQuotL Ω).continuous) }

/-- Definitional unfolding of `poissonH1Op`. -/
theorem poissonH1Op_def : poissonH1Op Ω = (WithLp.prodContinuousLinearEquiv 2 ℝ (StrongDual ℝ (W1p0
    volume Ω 2)) (BoundaryTraceSpace Ω)).symm.toContinuousLinearMap.comp ((weakNegLaplacianH1L
    Ω).prod (boundaryTraceQuotL Ω)) := ContinuousLinearMap.ext fun _ ↦ (WithLp.ext_iff _).mpr
    (Prod.ext rfl rfl)

/-- Pointwise evaluation of `poissonH1Op`. -/
@[simp, grind =] theorem poissonH1Op_apply (u : W1p volume Ω 2) :
    poissonH1Op Ω u = WithLp.toLp 2 (weakNegLaplacianH1L Ω u, boundaryTraceQuotL Ω u) := rfl

/-- Exact squared-residual loss formula matching `analysis.tex` equation (90). -/
theorem residualLoss_poissonH1Op_pow_two_div (fΩ : StrongDual ℝ (W1p0 volume Ω 2))
    (g : BoundaryTraceSpace Ω) {p : ℝ} (hp : 0 < p) (v : W1p volume Ω 2) :
    residualLoss (poissonH1Op Ω) (WithLp.toLp 2 (fΩ, g)) p v ^ (2 / p) =
      ‖weakNegLaplacianH1L Ω v - fΩ‖ ^ 2 + ‖boundaryTraceQuotL Ω v - g‖ ^ 2 :=
  residualLoss_pair_sq (poissonH1Op Ω) fΩ g hp v _ _ (poissonH1Op_apply Ω v)
end

private lemma norm_poissonH1Op_le {d : ℕ} (Ω : Opens (Ed d)) (u : W1p volume Ω 2) :
    ‖poissonH1Op Ω u‖ ≤ 2 * ‖u‖ := by
  let f := weakNegLaplacianH1L Ω u; let g := boundaryTraceQuotL Ω u
  have h1 : ‖f‖ ≤ ‖u‖ := f.opNorm_le_bound (norm_nonneg u) fun φ ↦ by
    rw [weakNegLaplacianH1L_apply, Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (W1p.norm_gradient_le u) (W1p.norm_gradient_le _) (norm_nonneg _) (norm_nonneg u))
  have h2 : ‖g‖ ≤ ‖u‖ := Submodule.Quotient.norm_mk_le (w1p0Submodule volume Ω 2).toSubmodule u
  have hsq : ‖f‖ ^ 2 + ‖g‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 := by nlinarith [norm_nonneg f, norm_nonneg g]
  exact le_of_sq_le_sq (((congrArg (· ^ 2) (congrArg norm (poissonH1Op_apply Ω u))).trans
    (pair_sq_normed f g)).trans_le hsq) (mul_nonneg zero_le_two (norm_nonneg u))

private lemma exists_poincare_const_w1p0_succ {n : ℕ} {Ω : Opens (Ed (n + 1))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Ed (n + 1)))) :
    ∃ K : ℝ, 0 < K ∧ ∀ u ∈ w1p0Submodule volume Ω 2, ‖u‖ ≤ K * ‖W1p.gradient u‖ := by
  rcases hΩ_bdd.subset_ball (0 : Ed (n + 1)) with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 1; refine ⟨Real.sqrt ((2 * R) ^ 2 + 1), by positivity, fun u hu ↦ ?_⟩
  have hpoinc := W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    (hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))) hu
  have hsq : ‖W1p.value u‖ ^ 2 ≤ (2 * R) ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
    nlinarith [norm_nonneg (W1p.value u), norm_nonneg (W1p.gradient u)]
  have hnorm : ‖u‖ ^ 2 ≤ ((2 * R) ^ 2 + 1) * ‖W1p.gradient u‖ ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; linarith
  exact le_of_sq_le_sq
    (hnorm.trans_eq (by rw [mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)])) (by positivity)

private def w1p0DirichletForm {d : ℕ} (Ω : Opens (Ed d)) :
    W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (W1p.gradientL.comp (w1p0Submodule volume Ω 2).toSubmodule.subtypeL)
    (W1p.gradientL.comp (w1p0Submodule volume Ω 2).toSubmodule.subtypeL)

private lemma w1p0DirichletForm_apply {d : ℕ} (Ω : Opens (Ed d)) (u v : W1p0 volume Ω 2) :
    w1p0DirichletForm Ω u v =
      ⟪W1p.gradient (u : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ := by
  simp [w1p0DirichletForm, W1p.gradientL_apply]

private lemma isCoercive_w1p0DirichletForm_succ {n : ℕ} {Ω : Opens (Ed (n + 1))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Ed (n + 1)))) :
    IsCoercive (w1p0DirichletForm Ω) := by
  rcases exists_poincare_const_w1p0_succ hΩ_bdd with ⟨K, hK, hpoinc⟩
  refine ⟨(K ^ 2)⁻¹, by positivity, fun u ↦ ?_⟩; have h1 := hpoinc _ u.2
  have h2 : (K ^ 2)⁻¹ * ‖(u : W1p volume Ω 2)‖ * ‖(u : W1p volume Ω 2)‖ ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
    rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (u : W1p volume Ω 2)]
  exact h2.trans_eq ((w1p0DirichletForm_apply Ω u u).trans (real_inner_self_eq_norm_sq _)).symm

private def w1p0DirichletCLE {n : ℕ} {Ω : Opens (Ed (n + 1))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Ed (n + 1)))) :
    W1p0 volume Ω 2 ≃L[ℝ] StrongDual ℝ (W1p0 volume Ω 2) :=
  (isCoercive_w1p0DirichletForm_succ hΩ_bdd).continuousLinearEquivOfBilin.trans
    (InnerProductSpace.toDual ℝ (W1p0 volume Ω 2)).toContinuousLinearEquiv

private lemma w1p0DirichletCLE_apply {n : ℕ} {Ω : Opens (Ed (n + 1))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Ed (n + 1)))) (u φ : W1p0 volume Ω 2) :
    w1p0DirichletCLE hΩ_bdd u φ =
      ⟪W1p.gradient (u : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ :=
  InnerProductSpace.toDual_apply_apply.trans
    (((isCoercive_w1p0DirichletForm_succ hΩ_bdd).continuousLinearEquivOfBilin_apply u φ).trans
      (w1p0DirichletForm_apply Ω u φ))

private lemma poissonH1Op_bijective_succ {n : ℕ} {Ω : Opens (Ed (n + 1))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Ed (n + 1)))) :
    Function.Bijective (poissonH1Op Ω) := by
  refine (Function.bijective_iff_existsUnique _).mpr fun y ↦ ?_
  have hsurj := boundaryTraceQuotL_surjective Ω y.snd; rcases hsurj with ⟨ug, hug⟩
  let E := w1p0DirichletCLE hΩ_bdd; let rhs := y.fst - weakNegLaplacianH1L Ω ug
  let u₀ : W1p0 volume Ω 2 := E.symm rhs
  have hu₀ : ∀ φ : W1p0 volume Ω 2,
      ⟪W1p.gradient (u₀ : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ = rhs φ :=
    fun φ ↦ (w1p0DirichletCLE_apply hΩ_bdd u₀ φ).symm.trans
      (congrArg (fun ℓ : StrongDual ℝ _ ↦ ℓ φ) (E.apply_symm_apply rhs))
  refine ⟨ug + (u₀ : W1p volume Ω 2), ?_, fun w hw ↦ ?_⟩
  · have hlap : weakNegLaplacianH1L Ω (ug + (u₀ : W1p volume Ω 2)) = y.fst :=
      ContinuousLinearMap.ext fun φ ↦ (weakNegLaplacianH1L_apply Ω _ φ).trans <| by
        calc ⟪W1p.gradient (ug + (u₀ : W1p volume Ω 2)), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ
          _ = ⟪W1p.gradient ug + W1p.gradient (u₀ : W1p volume Ω 2),
                W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ :=
              congrArg (fun g ↦ ⟪g, W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ) (W1p.gradient_add _ _)
          _ = weakNegLaplacianH1L Ω ug φ + (y.fst φ - weakNegLaplacianH1L Ω ug φ) :=
              (inner_add_left _ _ _).trans
                (congrArg₂ (· + ·) (weakNegLaplacianH1L_apply Ω ug φ).symm (hu₀ φ))
          _ = y.fst φ := add_sub_cancel _ _
    have htr : boundaryTraceQuotL Ω (ug + (u₀ : W1p volume Ω 2)) = y.snd :=
      (map_add (boundaryTraceQuotL Ω) ug _).trans ((congrArg₂ (· + ·) hug
        ((boundaryTraceQuotL_eq_zero_iff Ω (u₀ : W1p volume Ω 2)).mpr u₀.2)).trans (add_zero _))
    exact (poissonH1Op_apply Ω _).trans (congrArg (WithLp.toLp 2) (Prod.ext hlap htr))
  · have hw_tr : boundaryTraceQuotL Ω w = y.snd := congrArg WithLp.snd hw
    have hw_lap : weakNegLaplacianH1L Ω w = y.fst := congrArg WithLp.fst hw
    have hdiff : w - ug ∈ w1p0Submodule volume Ω 2 := (boundaryTraceQuotL_eq_zero_iff Ω _).mp
      ((map_sub (boundaryTraceQuotL Ω) w ug).trans ((congrArg₂ (· - ·) hw_tr hug).trans
        (sub_self _)))
    let w₀ : W1p0 volume Ω 2 := ⟨w - ug, hdiff⟩
    have hw₀ : w₀ = u₀ := E.injective ((ContinuousLinearMap.ext fun φ ↦
      (w1p0DirichletCLE_apply hΩ_bdd w₀ φ).trans <| by
        calc ⟪W1p.gradient (w₀ : W1p volume Ω 2), W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ
          _ = ⟪W1p.gradient w - W1p.gradient ug, W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ :=
              congrArg (fun g ↦ ⟪g, W1p.gradient (φ : W1p volume Ω 2)⟫_ℝ) (W1p.gradient_sub _ _)
          _ = weakNegLaplacianH1L Ω w φ - weakNegLaplacianH1L Ω ug φ :=
              (inner_sub_left _ _ _).trans (congrArg₂ (· - ·)
                (weakNegLaplacianH1L_apply Ω w φ).symm (weakNegLaplacianH1L_apply Ω ug φ).symm)
          _ = rhs φ := congrArg (fun ℓ ↦ ℓ φ - _) hw_lap).trans (E.apply_symm_apply rhs).symm)
    exact eq_add_of_sub_eq' (congrArg Subtype.val hw₀)

/-- Bijectivity of `poissonH1Op Ω` on any bounded open domain `Ω ⊆ ℝ^d` (`0 < d`). -/
theorem poissonH1Op_bijective {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Function.Bijective (poissonH1Op Ω) :=
  match d, hd, Ω, hΩ_bdd with | _ + 1, _, _, h => poissonH1Op_bijective_succ h

private lemma exists_boundary_lift_bound {d : ℕ} (Ω : Opens (Ed d)) (u : W1p volume Ω 2) :
    ∃ v : W1p volume Ω 2,
      boundaryTraceQuotL Ω v = boundaryTraceQuotL Ω u ∧ ‖v‖ ≤ 2 * ‖boundaryTraceQuotL Ω u‖ := by
  by_cases hq0 : boundaryTraceQuotL Ω u = 0
  · exact ⟨0, by rw [map_zero, hq0], by
      rw [norm_zero]; exact mul_nonneg zero_le_two (norm_nonneg (boundaryTraceQuotL Ω u))⟩
  · have hq_pos : 0 < ‖boundaryTraceQuotL Ω u‖ := lt_of_le_of_ne
      (norm_nonneg (boundaryTraceQuotL Ω u)) fun h ↦
        hq0 ((@norm_eq_zero (BoundaryTraceSpace Ω) _ _).mp h.symm)
    have hmk := Submodule.Quotient.norm_mk_lt (S := (w1p0Submodule volume Ω 2).toSubmodule)
      (boundaryTraceQuotL Ω u) hq_pos
    rcases hmk with ⟨v, hv_mk, hv_lt⟩; exact ⟨v, hv_mk, hv_lt.le.trans_eq (two_mul _).symm⟩

private lemma coercivity_alg_step {K nu nu0 ng0 nv nf nq nT : ℝ} (hK : 0 < K) (h0 : 0 ≤ ng0)
    (hnv : 0 ≤ nv) (hnf : 0 ≤ nf) (hpoinc : nu0 ≤ K * ng0) (hgrad : ng0 ^ 2 ≤ nf * nu0 + nv * ng0)
    (huv : nu ≤ nu0 + nv) (hv : nv ≤ 2 * nq) (hf : nf ^ 2 + nq ^ 2 = nT ^ 2) (hT : 0 ≤ nT) :
    nu ≤ (K ^ 2 + 2 * K + 2) * nT := by
  have hng0 : ng0 ≤ K * nf + nv := by
    by_cases hg0 : ng0 = 0; · rw [hg0]; positivity
    exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne h0 (Ne.symm hg0))).mp (by nlinarith)
  have hfn : nf ≤ nT := by nlinarith [sq_nonneg nq]
  nlinarith [sq_nonneg K, (by nlinarith [sq_nonneg nf] : nq ≤ nT)]

/-- Well-posedness of `poissonH1Op Ω` on any bounded open domain `Ω ⊆ ℝ^d` (`0 < d`). -/
theorem exists_isWellPosed_poissonH1Op {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) : ∃ C_T α : ℝ,
    IsWellPosedResidualOp (X := W1p volume Ω 2) (Y := WithLp 2 (StrongDual ℝ (W1p0 volume Ω 2) ×
    BoundaryTraceSpace Ω)) (poissonH1Op Ω) C_T α := by
  rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨n, rfl⟩
  have hpoinc_ex := exists_poincare_const_w1p0_succ hΩ_bdd; rcases hpoinc_ex with ⟨K, hK, hpoinc⟩
  let M : ℝ := K ^ 2 + 2 * K + 2; have hM_pos : 0 < M := by positivity
  refine ⟨2, M⁻¹, by norm_num, norm_poissonH1Op_le Ω, inv_pos.mpr hM_pos, fun u ↦ ?_,
    fun g₁ g₂ hg ↦ ContinuousLinearMap.ext fun y ↦ ((poissonH1Op_bijective_succ hΩ_bdd).2 y).elim
      fun u hu ↦ ((congrArg g₁ hu).symm.trans (congrArg (fun ℓ ↦ ℓ u) hg)).trans (congrArg g₂ hu)⟩
  rw [inv_mul_le_iff₀ hM_pos]
  have hv_ex := exists_boundary_lift_bound Ω u; rcases hv_ex with ⟨v, hv_tr, hv_norm⟩
  have hdiff : u - v ∈ w1p0Submodule volume Ω 2 := (boundaryTraceQuotL_eq_zero_iff Ω _).mp
    ((map_sub (boundaryTraceQuotL Ω) u v).trans
      ((congrArg (· - boundaryTraceQuotL Ω v) hv_tr.symm).trans (sub_self _)))
  let u₀ : W1p0 volume Ω 2 := ⟨u - v, hdiff⟩; let g₀ := W1p.gradient (u₀ : W1p volume Ω 2)
  let f := weakNegLaplacianH1L Ω u; let q := boundaryTraceQuotL Ω u
  have h_id : ‖g₀‖ ^ 2 = f u₀ - ⟪W1p.gradient v, g₀⟫_ℝ :=
    (real_inner_self_eq_norm_sq _).symm.trans ((congrArg (fun g ↦ ⟪g, g₀⟫_ℝ)
      (W1p.gradient_sub u v)).trans ((inner_sub_left _ _ _).trans
        (congrArg (· - _) (weakNegLaplacianH1L_apply Ω u u₀).symm)))
  have hgrad_sq : ‖g₀‖ ^ 2 ≤ ‖f‖ * ‖(u₀ : W1p volume Ω 2)‖ + ‖v‖ * ‖g₀‖ :=
    h_id.trans_le ((sub_eq_add_neg _ _).trans_le (add_le_add ((Real.le_norm_self _).trans
      (f.le_opNorm u₀)) (((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_right (W1p.norm_gradient_le v) (norm_nonneg g₀)))))
  exact coercivity_alg_step hK (norm_nonneg g₀) (norm_nonneg v) (norm_nonneg f) (hpoinc _ hdiff)
    hgrad_sq ((congrArg norm (sub_add_cancel u v).symm).trans_le (norm_add_le _ _)) hv_norm
    ((pair_sq_normed f q).symm.trans (congrArg (· ^ 2) (congrArg norm
      (poissonH1Op_apply Ω u))).symm) (norm_nonneg (poissonH1Op Ω u))

/-- Non-vacuity on the 2D open unit disk: `poissonH1Op` is well-posed, kills the weak Laplacian on
constant `1` with nonzero trace, and kills the trace on a nonzero `W^{1,2}_0` function. -/
theorem poissonH1Op_unitBall_nontrivial :
    let Ω := unitBallOpens (EuclideanSpace ℝ (Fin 2))
    (∃ C_T α : ℝ, IsWellPosedResidualOp (X := W1p volume Ω 2)
      (Y := WithLp 2 (StrongDual ℝ (W1p0 volume Ω 2) × BoundaryTraceSpace Ω))
      (poissonH1Op Ω) C_T α) ∧
      (∃ u₁ : W1p volume Ω 2, weakNegLaplacianH1L Ω u₁ = 0 ∧ boundaryTraceQuotL Ω u₁ ≠ 0) ∧
      (∃ u₀ : W1p volume Ω 2, boundaryTraceQuotL Ω u₀ = 0 ∧ weakNegLaplacianH1L Ω u₀ ≠ 0) := by
  intro Ω; have hbdd : Bornology.IsBounded (Ω : Set E2) := coe_unitBallOpens E2 ▸ isBounded_ball
  have hfin : volume (Ω : Set E2) < ⊤ := coe_unitBallOpens E2 ▸ measure_ball_lt_top
  have hLip : IsBoundedLipschitzDomain (Ω : Set E2) :=
    coe_unitBallOpens E2 ▸ MeasureTheory.isBoundedLipschitzDomain_ball zero_lt_two 0 one_pos
  refine ⟨exists_isWellPosed_poissonH1Op zero_lt_two hbdd, ⟨constW1p hfin 1, ?_, ?_⟩, ?_⟩
  · exact ContinuousLinearMap.ext fun φ ↦ (weakNegLaplacianH1L_apply Ω _ φ).trans
      ((congrArg (⟪·, _⟫_ℝ) (gradient_constW1p (Ω := Ω) hfin 1)).trans (inner_zero_left _))
  · rw [ne_eq, boundaryTraceQuotL_eq_zero_iff]
    exact const_one_not_mem_w1p0Submodule_of_isBoundedLipschitzDomain zero_lt_two
      hLip ⟨0, zero_mem_unitBallOpens _⟩ hfin
  · have hw_ex := W1p0.exists_value_ne_zero (mu := volume) (Omega := Ω) (p := 2)
      ⟨0, zero_mem_unitBallOpens _⟩; rcases hw_ex with ⟨w₀, hw₀⟩
    refine ⟨(w₀ : W1p volume Ω 2), (boundaryTraceQuotL_eq_zero_iff Ω _).mpr w₀.2, fun h0 ↦ hw₀ ?_⟩
    have hgrad_sq : ‖W1p.gradient (w₀ : W1p volume Ω 2)‖ ^ 2 = 0 :=
      (real_inner_self_eq_norm_sq _).symm.trans ((weakNegLaplacianH1L_apply Ω
        (w₀ : W1p volume Ω 2) w₀).symm.trans (congrArg (fun ℓ : StrongDual ℝ _ ↦ ℓ w₀) h0))
    have hR_ex := hbdd.subset_ball (0 : E2); rcases hR_ex with ⟨R, hR⟩
    have hval := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR w₀.2
    rw [sq_eq_zero_iff.mp hgrad_sq, mul_zero] at hval; exact norm_le_zero_iff.mp hval
end PoissonH1

section PoissonH1Literal

/-- Literal printed $H^1(\Omega)'$-valued Poisson operator from `analysis.tex:85, 90`:
`u ↦ (dirichletEnergyForm Ω u, boundaryTraceQuotL Ω u)` into `StrongDual ℝ (W1p volume Ω 2) ×
BoundaryTraceSpace Ω`. -/
def poissonH1LiteralOp {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    W1p volume Ω 2 →L[ℝ] WithLp 2 (StrongDual ℝ (W1p volume Ω 2) × BoundaryTraceSpace Ω) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (StrongDual ℝ (W1p volume Ω 2))
    (BoundaryTraceSpace Ω)).symm.toContinuousLinearMap.comp
    ((dirichletEnergyForm Ω).prod (boundaryTraceQuotL Ω))

/-- Definitional unfolding of `poissonH1LiteralOp`. -/
theorem poissonH1LiteralOp_def {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    poissonH1LiteralOp Ω = (WithLp.prodContinuousLinearEquiv 2 ℝ (StrongDual ℝ (W1p volume Ω 2))
      (BoundaryTraceSpace Ω)).symm.toContinuousLinearMap.comp
      ((dirichletEnergyForm Ω).prod (boundaryTraceQuotL Ω)) := rfl

/-- Pointwise evaluation of `poissonH1LiteralOp`. -/
@[simp, grind =] theorem poissonH1LiteralOp_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω 2) :
    poissonH1LiteralOp Ω u = WithLp.toLp 2 (dirichletEnergyForm Ω u, boundaryTraceQuotL Ω u) := rfl

private lemma poissonH1LiteralOp_exists_not_mem {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ y : WithLp 2 (StrongDual ℝ (W1p volume Ω 2) × BoundaryTraceSpace Ω),
      y ∉ Set.range (poissonH1LiteralOp Ω) := by
  rcases hΩ_bdd.subset_ball (0 : Ed d) with ⟨R, hR⟩
  have hfin : volume (Ω : Set (Ed d)) < ⊤ := (measure_mono hR).trans_lt measure_ball_lt_top
  let c1 : W1p volume Ω 2 := constW1p hfin 1
  let f_const : StrongDual ℝ (W1p volume Ω 2) := (innerSL ℝ (W1p.value c1)).comp W1p.valueL
  let y : WithLp 2 (StrongDual ℝ (W1p volume Ω 2) × BoundaryTraceSpace Ω) :=
    WithLp.toLp 2 (f_const, 0)
  have hc1_norm : f_const c1 = (volume (Ω : Set (Ed d))).toReal := by
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.valueL_apply,
      real_inner_self_eq_norm_sq, ← W1p.integral_value_sq_eq_norm_value_sq]
    have hsq_ae : (fun x ↦ (W1p.value c1 x) ^ 2) =ᵐ[volume.restrict (Ω : Set (Ed d))]
        fun _ ↦ (1 : ℝ) := (value_constW1p_ae hfin 1).mono fun x hx ↦ by
      dsimp only; rw [hx, one_pow]
    rw [integral_congr_ae hsq_ae, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hvol_pos : 0 < (volume (Ω : Set (Ed d))).toReal :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne
  refine ⟨y, ?_⟩
  rintro ⟨u, hu⟩
  have hfst : dirichletEnergyForm Ω u = f_const := congrArg WithLp.fst hu
  have hzero : dirichletEnergyForm Ω u c1 = 0 := by
    rw [dirichletEnergyForm_apply, gradient_constW1p, inner_zero_right]
  have hval : dirichletEnergyForm Ω u c1 = (volume (Ω : Set (Ed d))).toReal := by
    rw [hfst, hc1_norm]
  linarith

/-- **Counterexample refuting the printed $H^1(\Omega)'$ codomain (`analysis.tex:85, 90`)**:
on any bounded nonempty open domain `Ω ⊆ ℝ^d`, testing against constant `1 ∈ W^{1,2}(Ω)` annihilates
`dirichletEnergyForm Ω u 1`, while `φ ↦ ∫_Ω φ` evaluates to `volume Ω > 0`.
Hence `poissonH1LiteralOp Ω` is neither surjective nor `IsWellPosedResidualOp`. -/
theorem poissonH1LiteralOp_not_surjective {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    (∃ y : WithLp 2 (StrongDual ℝ (W1p volume Ω 2) × BoundaryTraceSpace Ω),
        y ∉ Set.range (poissonH1LiteralOp Ω)) ∧
      ¬ Function.Surjective (poissonH1LiteralOp Ω) ∧
      ¬ ∃ C_T α : ℝ, IsWellPosedResidualOp (X := W1p volume Ω 2)
        (Y := WithLp 2 (StrongDual ℝ (W1p volume Ω 2) × BoundaryTraceSpace Ω))
        (poissonH1LiteralOp Ω) C_T α := by
  have hy := poissonH1LiteralOp_exists_not_mem hΩ_bdd hne
  have hnsurj : ¬ Function.Surjective (poissonH1LiteralOp Ω) := by
    rcases hy with ⟨y, hy_not_mem⟩
    exact fun hsurj ↦ hy_not_mem (hsurj y)
  refine ⟨hy, hnsurj, ?_⟩
  rintro ⟨C_T, α, hwp⟩
  exact hnsurj (bijective_of_isWellPosedResidualOp (X := W1p volume Ω 2)
    (Y := WithLp 2 (StrongDual ℝ (W1p volume Ω 2) × BoundaryTraceSpace Ω))
    (poissonH1LiteralOp Ω) C_T α).2

/-- Concrete 2D open unit disk specialization proving that `poissonH1LiteralOp` on `unitBallOpens`
is neither surjective nor `IsWellPosedResidualOp`. -/
theorem poissonH1LiteralOp_unitBall_not_wellPosed :
    let Ω := unitBallOpens (EuclideanSpace ℝ (Fin 2))
    ¬ Function.Surjective (poissonH1LiteralOp Ω) ∧
      ¬ ∃ C_T α : ℝ, IsWellPosedResidualOp (X := W1p volume Ω 2)
        (Y := WithLp 2 (StrongDual ℝ (W1p volume Ω 2) × BoundaryTraceSpace Ω))
        (poissonH1LiteralOp Ω) C_T α := by
  intro Ω
  have hnot := poissonH1LiteralOp_not_surjective (d := 2) (Ω := Ω)
    (coe_unitBallOpens E2 ▸ isBounded_ball) ⟨0, zero_mem_unitBallOpens E2⟩
  exact ⟨hnot.2.1, hnot.2.2⟩
end PoissonH1Literal

section PoissonH2
section
variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- Closed zero-trace subspace `W^{2,2}(Ω) ∩ W^{1,2}_0(Ω)` inside `W^{2,2}(Ω)`. -/
irreducible_def H2ZeroTraceSubmodule : Submodule ℝ (Wkp volume Ω 2 2) :=
  (w1p0Submodule volume Ω 2).toSubmodule.comap
    (Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1).toLinearMap

/-- Unconditional membership characterization for `H2ZeroTraceSubmodule`. -/
@[grind =] theorem mem_H2ZeroTraceSubmodule_iff (u : Wkp volume Ω 2 2) :
    u ∈ H2ZeroTraceSubmodule Ω ↔
      Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1 u ∈ w1p0Submodule volume Ω 2 := by
  rw [H2ZeroTraceSubmodule_def]; rfl

/-- `H2ZeroTraceSubmodule Ω` is norm-closed in `W^{2,2}(Ω)`. -/
instance isClosed_H2ZeroTraceSubmodule :
    IsClosed (H2ZeroTraceSubmodule Ω : Set (Wkp volume Ω 2 2)) := by
  rw [H2ZeroTraceSubmodule_def]
  exact (w1p0Submodule volume Ω 2).isClosed.preimage (Wkp.firstOrderL 1).continuous

/-- `H2ZeroTraceSubmodule Ω` equals `ker ((boundaryTraceQuotL Ω).comp (firstOrderL 1))`. -/
theorem H2ZeroTraceSubmodule_eq_ker :
    H2ZeroTraceSubmodule Ω =
      ((boundaryTraceQuotL Ω).comp
        (Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1)).ker :=
  SetLike.ext fun u ↦
    (mem_H2ZeroTraceSubmodule_iff Ω u).trans (boundaryTraceQuotL_eq_zero_iff Ω _).symm

/-- Canonical trace quotient Banach space `H^{3/2}(∂Ω) := W^{2,2}(Ω) ⧸ (W^{2,2}(Ω) ∩ W^{1,2}_0(Ω))`
packaged as an extensional wrapper around the normed quotient. -/
@[ext]
structure H32TraceSpace : Type where
  /-- Underlying quotient coset in `W^{2,2}(Ω) ⧸ H2ZeroTraceSubmodule Ω`. -/
  toQuot : Wkp volume Ω 2 2 ⧸ H2ZeroTraceSubmodule Ω

/-- Zero element of `H32TraceSpace Ω`. -/
instance instZeroH32TraceSpace : Zero (H32TraceSpace Ω) := ⟨⟨0⟩⟩
/-- Addition on `H32TraceSpace Ω`. -/
instance instAddH32TraceSpace : Add (H32TraceSpace Ω) := ⟨fun x y ↦ ⟨x.toQuot + y.toQuot⟩⟩
/-- Negation on `H32TraceSpace Ω`. -/
instance instNegH32TraceSpace : Neg (H32TraceSpace Ω) := ⟨fun x ↦ ⟨-x.toQuot⟩⟩
/-- Subtraction on `H32TraceSpace Ω`. -/
instance instSubH32TraceSpace : Sub (H32TraceSpace Ω) := ⟨fun x y ↦ ⟨x.toQuot - y.toQuot⟩⟩
/-- Natural-number scalar action on `H32TraceSpace Ω`. -/
instance instSMulNatH32TraceSpace : SMul ℕ (H32TraceSpace Ω) := ⟨fun n x ↦ ⟨n • x.toQuot⟩⟩
/-- Integer scalar action on `H32TraceSpace Ω`. -/
instance instSMulIntH32TraceSpace : SMul ℤ (H32TraceSpace Ω) := ⟨fun n x ↦ ⟨n • x.toQuot⟩⟩
/-- Real scalar action on `H32TraceSpace Ω`. -/
instance instSMulRealH32TraceSpace : SMul ℝ (H32TraceSpace Ω) := ⟨fun r x ↦ ⟨r • x.toQuot⟩⟩

@[simp, grind =] theorem H32TraceSpace.toQuot_zero : (0 : H32TraceSpace Ω).toQuot = 0 := rfl
@[simp, grind =] theorem H32TraceSpace.toQuot_add (x y : H32TraceSpace Ω) :
    (x + y).toQuot = x.toQuot + y.toQuot := rfl
@[simp, grind =] theorem H32TraceSpace.toQuot_neg (x : H32TraceSpace Ω) :
    (-x).toQuot = -x.toQuot := rfl
@[simp, grind =] theorem H32TraceSpace.toQuot_sub (x y : H32TraceSpace Ω) :
    (x - y).toQuot = x.toQuot - y.toQuot := rfl
@[simp, grind =] theorem H32TraceSpace.toQuot_smul (r : ℝ) (x : H32TraceSpace Ω) :
    (r • x).toQuot = r • x.toQuot := rfl

/-- Injectivity of `H32TraceSpace.toQuot`. -/
theorem H32TraceSpace.toQuot_injective :
    Function.Injective (H32TraceSpace.toQuot (Ω := Ω)) :=
  fun _ _ h ↦ H32TraceSpace.ext h

/-- `AddCommGroup` structure on `H32TraceSpace Ω`. -/
instance instAddCommGroupH32TraceSpace : AddCommGroup (H32TraceSpace Ω) :=
  fast_instance% (H32TraceSpace.toQuot_injective Ω).addCommGroup _ rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive homomorphism unwrapping `H32TraceSpace Ω` to the underlying quotient. -/
def h32ToQuotAddMonoidHom : H32TraceSpace Ω →+ (Wkp volume Ω 2 2 ⧸ H2ZeroTraceSubmodule Ω) where
  toFun := H32TraceSpace.toQuot
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `Module ℝ` structure on `H32TraceSpace Ω`. -/
instance instModuleH32TraceSpace : Module ℝ (H32TraceSpace Ω) :=
  fast_instance% Function.Injective.module ℝ (h32ToQuotAddMonoidHom Ω)
    (H32TraceSpace.toQuot_injective Ω) (fun _ _ ↦ rfl)

/-- Linear map unwrapping `H32TraceSpace Ω` to the underlying quotient. -/
def h32ToQuotₗ : H32TraceSpace Ω →ₗ[ℝ] (Wkp volume Ω 2 2 ⧸ H2ZeroTraceSubmodule Ω) where
  toFun := H32TraceSpace.toQuot
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `NormedAddCommGroup` structure on `H32TraceSpace Ω` induced from the Banach quotient norm. -/
instance instNormedAddCommGroupH32TraceSpace : NormedAddCommGroup (H32TraceSpace Ω) :=
  fast_instance% NormedAddCommGroup.induced (H32TraceSpace Ω)
    (Wkp volume Ω 2 2 ⧸ H2ZeroTraceSubmodule Ω) (h32ToQuotₗ Ω) (H32TraceSpace.toQuot_injective Ω)

@[grind =] theorem H32TraceSpace.norm_toQuot (x : H32TraceSpace Ω) : ‖x.toQuot‖ = ‖x‖ := rfl

/-- `NormedSpace ℝ` structure on `H32TraceSpace Ω`. -/
instance instNormedSpaceH32TraceSpace : NormedSpace ℝ (H32TraceSpace Ω) where
  norm_smul_le c x := by
    rw [← H32TraceSpace.norm_toQuot, ← H32TraceSpace.norm_toQuot, H32TraceSpace.toQuot_smul]
    exact norm_smul_le c x.toQuot

/-- Linear isometric equivalence between `H32TraceSpace Ω` and
`Wkp volume Ω 2 2 ⧸ H2ZeroTraceSubmodule Ω`. -/
def h32ToQuotₗᵢ : H32TraceSpace Ω ≃ₗᵢ[ℝ] (Wkp volume Ω 2 2 ⧸ H2ZeroTraceSubmodule Ω) where
  toLinearMap := h32ToQuotₗ Ω
  invFun := H32TraceSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[grind =] theorem h32ToQuotₗᵢ_apply (x : H32TraceSpace Ω) :
    h32ToQuotₗᵢ Ω x = x.toQuot := rfl

@[grind =] theorem h32ToQuotₗᵢ_symm_apply (q : Wkp volume Ω 2 2 ⧸ H2ZeroTraceSubmodule Ω) :
    (h32ToQuotₗᵢ Ω).symm q = ⟨q⟩ := rfl

/-- Banach completeness of `H32TraceSpace Ω`. -/
instance instCompleteSpaceH32TraceSpace : CompleteSpace (H32TraceSpace Ω) :=
  (h32ToQuotₗᵢ Ω).toIsometryEquiv.completeSpace

/-- Surjective canonical trace quotient map `W^{2,2}(Ω) →L[ℝ] H^{3/2}(∂Ω)`. -/
def h32TraceQuotL : Wkp volume Ω 2 2 →L[ℝ] H32TraceSpace Ω :=
  (h32ToQuotₗᵢ Ω).symm.toLinearIsometry.toContinuousLinearMap.comp (H2ZeroTraceSubmodule Ω).mkQL

/-- Definitional unfolding of `h32TraceQuotL`. -/
theorem h32TraceQuotL_def :
    h32TraceQuotL Ω =
      (h32ToQuotₗᵢ Ω).symm.toLinearIsometry.toContinuousLinearMap.comp
        (H2ZeroTraceSubmodule Ω).mkQL := rfl

/-- Pointwise evaluation of `h32TraceQuotL`. -/
@[grind =] theorem h32TraceQuotL_toQuot (u : Wkp volume Ω 2 2) :
    (h32TraceQuotL Ω u).toQuot = Submodule.Quotient.mk u := rfl

/-- Surjectivity of `h32TraceQuotL`. -/
theorem h32TraceQuotL_surjective : Function.Surjective (h32TraceQuotL Ω) :=
  (h32ToQuotₗᵢ Ω).symm.surjective.comp (H2ZeroTraceSubmodule Ω).mkQ_surjective

/-- Zero characterization for `h32TraceQuotL`. -/
@[grind =] theorem h32TraceQuotL_eq_zero_iff (u : Wkp volume Ω 2 2) :
    h32TraceQuotL Ω u = 0 ↔ u ∈ H2ZeroTraceSubmodule Ω := by
  rw [H32TraceSpace.ext_iff, h32TraceQuotL_toQuot, H32TraceSpace.toQuot_zero,
    Submodule.Quotient.mk_eq_zero]

/-- Kernel of `h32TraceQuotL`. -/
theorem ker_h32TraceQuotL : (h32TraceQuotL Ω).ker = H2ZeroTraceSubmodule Ω :=
  SetLike.ext fun u ↦ h32TraceQuotL_eq_zero_iff Ω u

/-- Weighted residual operator `v ↦ (-Δ_w v, √γ • γ_{3/2} v)` for Poisson in `H²(Ω)`. -/
def poissonH2Op (γ : ℝ) : Wkp volume Ω 2 2 →L[ℝ]
    WithLp 2 (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) × H32TraceSpace Ω) :=
  weightedProdResidualOp (-wkpWeakLaplacianL Ω 2) (h32TraceQuotL Ω) γ

/-- Definitional unfolding of `poissonH2Op`. -/
theorem poissonH2Op_def (γ : ℝ) :
    poissonH2Op Ω γ = weightedProdResidualOp (-wkpWeakLaplacianL Ω 2) (h32TraceQuotL Ω) γ := rfl

/-- Pointwise evaluation of `poissonH2Op`. -/
@[grind =] theorem poissonH2Op_apply (γ : ℝ) (v : Wkp volume Ω 2 2) :
    poissonH2Op Ω γ v = WithLp.toLp 2 (-wkpWeakLaplacianL Ω 2 v, Real.sqrt γ • h32TraceQuotL Ω v) :=
  rfl

/-- Exact squared-residual loss formula matching `analysis.tex` equation (98). -/
theorem residualLoss_poissonH2Op_pow_two_div {γ : ℝ} (hγ : 0 ≤ γ)
    (fΩ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (g : H32TraceSpace Ω)
    {p : ℝ} (hp : 0 < p) (v : Wkp volume Ω 2 2) :
    residualLoss (poissonH2Op Ω γ) (WithLp.toLp 2 (fΩ, Real.sqrt γ • g)) p v ^ (2 / p) =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (-wkpWeakLaplacian v x - fΩ x) ^ 2) +
        γ * ‖h32TraceQuotL Ω v - g‖ ^ 2 := by
  rw [poissonH2Op_def, residualLoss_weightedProdResidualOp_pow_two_div _ _ hγ fΩ g hp v]; congr 1
  refine lp_sub_norm_sq_eq_integral (-wkpWeakLaplacianL Ω 2 v) fΩ ?_
  filter_upwards [Lp.coeFn_neg (wkpWeakLaplacianL Ω 2 v)] with x hx
  rw [hx, Pi.neg_apply, wkpWeakLaplacianL_apply]
end

section PoissonH2Inner
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Green weak-strong compatibility: `⟪-Δ_w u, v₀⟫_{L²(Ω)} = ⟪∇u, ∇v₀⟫_{L²(Ω)}`. -/
theorem inner_neg_wkpWeakLaplacian_eq_dirichletEnergyForm {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : Wkp volume Ω 2 2) (v₀ : W1p0 volume Ω 2) :
    ⟪(-wkpWeakLaplacianL Ω 2 u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      W1p.value (v₀ : W1p volume Ω 2)⟫_ℝ =
      dirichletEnergyForm Ω (Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1 u)
        (v₀ : W1p volume Ω 2) := by
  let S := (Ω : Set (Ed d)); let u₁ := Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1 u
  let L₁ : W1p volume Ω 2 →L[ℝ] ℝ := (innerSL ℝ (-wkpWeakLaplacianL Ω 2 u)).comp W1p.valueL
  let L₂ : W1p volume Ω 2 →L[ℝ] ℝ := dirichletEnergyForm Ω u₁
  simpa only [L₁, L₂, u₁, ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.valueL_apply,
    Set.mem_ofPred_eq] using w1p0Submodule_subset_of_isClosed (isClosed_eq L₁.continuous
    L₂.continuous) (fun φ ↦ by
      let φW := W1p.ofTestFunctionₗ volume Ω 2 φ; change L₁ φW = L₂ φW
      have hL₁ : L₁ φW = -∫ x, (φ : Ed d → ℝ) x • LinearMap.trace ℝ (Ed d) (Wkp.iteratedGradient 1
          u x) := by
        simp only [L₁, φW, ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.valueL_apply,
          inner_neg_left, L2.inner_def, neg_inj]
        rw [show ∫ x in S, ⟪wkpWeakLaplacianL Ω 2 u x, W1p.value φW x⟫_ℝ = ∫ x in S, (φ : Ed d → ℝ)
          x • LinearMap.trace ℝ (Ed d) (Wkp.iteratedGradient 1 u x)
            from integral_congr_ae (by
              filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ,
                wkpWeakLaplacian_apply_ae u] with x hφx hux
              rw [RCLike.inner_apply, conj_trivial, hφx, wkpWeakLaplacianL_apply, hux, smul_eq_mul,
                mul_comm])]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)]
      have hL₂ : L₂ φW = ∫ x, ⟪∇ (φ : Ed d → ℝ) x, W1p.gradient u₁ x⟫_ℝ := by
        simp only [L₂, φW, dirichletEnergyForm_apply, L2.inner_def]
        rw [show ∫ x in S, ⟪W1p.gradient u₁ x, W1p.gradient φW x⟫_ℝ =
            ∫ x in S, ⟪∇ (φ : Ed d → ℝ) x, W1p.gradient u₁ x⟫_ℝ from integral_congr_ae (by
              filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
              rw [W1p.gradient_ofTestFunctionₗ, hx, real_inner_comm])]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have hf0 : fderiv ℝ (φ : Ed d → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx
            (φ.tsupport_subset (tsupport_fderiv_subset ℝ hm))
          rw [gradient_eq_zero_iff.mpr hf0, inner_zero_left]
      have hweak : HasWeakFDerivOn volume Ω (Wkp.value 2 u)
          (fun x ↦ innerSL ℝ (W1p.gradient u₁ x)) := by
        dsimp [u₁]; rw [Wkp.firstOrderL_apply, ← Wkp.value_firstOrder 1 u]
        exact W1p.hasWeakFDerivOn _
      rw [hL₁, hL₂, ← Wkp.integral_laplacian_smul_value_eq u φ,
        hweak.integral_laplacian_smul_eq_neg_integral_inner φ, neg_neg]) v₀.2

/-- Unconditional injectivity of `poissonH2Op Ω γ` on bounded `Ω ⊆ ℝ^d` (`0 < d`, `0 < γ`). -/
theorem poissonH2Op_injective {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {γ : ℝ} (hγ : 0 < γ) :
    Function.Injective (poissonH2Op Ω γ) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hzero_neg : -wkpWeakLaplacianL Ω 2 u = 0 := congrArg WithLp.fst hu
  have hu_mem := (mem_H2ZeroTraceSubmodule_iff Ω u).mp ((h32TraceQuotL_eq_zero_iff Ω u).mp
    ((smul_eq_zero.mp (congrArg WithLp.snd hu)).resolve_left (Real.sqrt_pos.mpr hγ).ne'))
  have hlap1 : weakNegLaplacianH1L Ω (Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1 u) = 0
    := ContinuousLinearMap.ext fun φ ↦ (weakNegLaplacianH1L_apply Ω _ φ).trans
    (((dirichletEnergyForm_apply Ω (Wkp.firstOrderL 1 u) (φ : W1p volume Ω 2)).symm.trans
    (inner_neg_wkpWeakLaplacian_eq_dirichletEnergyForm Ω u φ).symm).trans ((congrArg (fun f ↦ ⟪f,
    W1p.value (φ : W1p volume Ω 2)⟫_ℝ) hzero_neg).trans ((inner_zero_left _).trans (zero_apply
      _).symm)))
  have hu1_zero := (poissonH1Op_bijective hd hΩ_bdd).1 (((poissonH1Op_apply Ω _).trans
    (congrArg (WithLp.toLp 2) (Prod.ext hlap1
    ((boundaryTraceQuotL_eq_zero_iff Ω _).mpr hu_mem)))).trans (map_zero (poissonH1Op Ω)).symm)
  refine Wkp.ext 2 ?_; rw [← Wkp.value_firstOrder 1 u, ← Wkp.firstOrderL_apply, hu1_zero, ←
    W1p.valueL_apply, map_zero, ← Wkp.valueL_apply, map_zero]
end PoissonH2Inner

/-- Bijectivity of `poissonH2Op Ω γ` under Dirichlet elliptic regularity (`analysis.tex:92`). -/
theorem poissonH2Op_bijective {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {γ : ℝ} (hγ : 0 < γ)
    (hreg : ∀ f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∃ u : Wkp volume Ω 2 2, -wkpWeakLaplacianL Ω 2 u = f ∧
        Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1 u ∈ w1p0Submodule volume Ω 2) :
    Function.Bijective (poissonH2Op Ω γ) := by
  refine ⟨poissonH2Op_injective hd hΩ_bdd hγ, fun y ↦ ?_⟩
  rcases h32TraceQuotL_surjective Ω ((Real.sqrt γ)⁻¹ • y.snd) with ⟨u_g, hu_g⟩
  rcases hreg (y.fst - (-wkpWeakLaplacianL Ω 2 u_g)) with ⟨u₀, hu₀_lap, hu₀_mem⟩
  have hu₀_tr := (h32TraceQuotL_eq_zero_iff Ω u₀).mpr ((mem_H2ZeroTraceSubmodule_iff Ω u₀).mpr
    hu₀_mem)
  have h1 : -wkpWeakLaplacianL Ω 2 (u₀ + u_g) = y.fst := by
    rw [map_add, neg_add, hu₀_lap, sub_add_cancel]
  have h2 : Real.sqrt γ • h32TraceQuotL Ω (u₀ + u_g) = y.snd := by
    rw [map_add, hu₀_tr, zero_add, hu_g, smul_inv_smul₀ (Real.sqrt_pos.mpr hγ).ne']
  exact ⟨u₀ + u_g, (poissonH2Op_apply Ω γ (u₀ + u_g)).trans ((WithLp.ext_iff 2).mpr (Prod.ext h1
    h2))⟩

/-- Conditional well-posedness of `poissonH2Op Ω γ` under Dirichlet elliptic regularity. -/
theorem exists_isWellPosed_poissonH2Op {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {γ : ℝ} (hγ : 0 < γ)
    (hreg : ∀ f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∃ u : Wkp volume Ω 2 2, -wkpWeakLaplacianL Ω 2 u = f ∧
        Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1 u ∈ w1p0Submodule volume Ω 2) :
    ∃ C_T α : ℝ, IsWellPosedResidualOp (poissonH2Op Ω γ) C_T α :=
  isWellPosedResidualOp_of_bijective (poissonH2Op Ω γ) (poissonH2Op_bijective hd hΩ_bdd hγ hreg)

/-- The 1D open interval `(-1, 1)` realized as `ball 0 1` in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalOpens : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, isOpen_ball⟩

/-- Definitional unfolding of `unitIntervalOpens`. -/
theorem unitIntervalOpens_def :
    (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1))) = Metric.ball 0 1 := rfl

/-- Linear isometric identification `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
def realToFin1LIE : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ ↦ t); invFun x := x 0; left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' _ := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]; rfl

@[simp, grind =] theorem realToFin1LIE_apply (t : ℝ) (i : Fin 1) : realToFin1LIE t i = t := rfl

@[simp, grind =] theorem realToFin1LIE_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    realToFin1LIE.symm x = x 0 := rfl

/-- On `frontier unitIntervalOpens = {-1, 1}`, every boundary point satisfies `|x 0| = 1`. -/
theorem unitInterval_abs_zero_of_mem_frontier {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ frontier (unitIntervalOpens : Set (EuclideanSpace ℝ (Fin 1)))) : |x 0| = 1 := by
  rw [unitIntervalOpens_def, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hx
  exact (Real.norm_eq_abs (realToFin1LIE.symm x)).symm.trans ((realToFin1LIE.symm.norm_map x).trans
    hx)
end PoissonH2

end Papers.arxiv_2605_00308
